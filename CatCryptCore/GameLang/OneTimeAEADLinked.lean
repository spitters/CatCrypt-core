/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.TLSSquareGDH
public import CatCryptCore.Crypto.AKE.X3DHSquareGDH
public import CatCryptCore.Crypto.HPKE.BaseCCA
public import CatCryptCore.Crypto.UCRoundHybrid
public import CatCryptCore.Crypto.SDistTelescope
public import CatCryptCore.GameLang.Link
public import CatCryptCore.GameLang.Lib.AEADKeys
public import CatCryptCore.Crypto.OracleAdversaryStateMap

/-!
# One-time AEAD games linked into protocols

Games over a one-time AEAD, and facts about runs of oracle adversaries, used to link a protocol
over the sessions of a multi-key game: the one-time left-or-right game and its hybrid, the
one-time INT-CTXT game with the confounder drawn at the seal, ideal decryption with the key drawn
at the seal and the seals as left-or-right queries, runs of coupled oracles and runs of bounded
length, and programs whose queries and results satisfy predicates.

## Main definitions

* `otLorGame`, `LorPos`, `lorStage₁`, `lorQuery`, `lorRest`, `otLorRed`: the one-time
  left-or-right game and the reduction to `otcpaAdvantage`.
* `ctxtGameLz`, `ctxtLzRed`: the one-time INT-CTXT game with the confounder drawn at the seal and
  the reduction to one-time INT-CTXT at a session of its hybrid.
* `ctxtGameId`, `sealProt`: ideal decryption with the key drawn at the seal, and the protocol
  that asks the seals as left-or-right queries.
* `ProgSat`: a program whose queries and results satisfy predicates.

## Main results

* `otLorGame_accept_eq`, `otLorGame_advantage_eq`: the left-or-right game is the one-time
  IND-CPA experiment of the reduction.
* `otLor_hybrid_le`: the left-or-right hybrid over the sessions.
* `accept_ctxtGameLz`, `ctxtLz_hyb_le`: one-time INT-CTXT with the confounder drawn at the seal,
  and its hybrid over the sessions.
* `map_fst_run_true_eq_of_coupled`: coupled oracles give equal acceptance probabilities.
* `flag_false_of_isQueryBound`, `map_fst_run_true_eq_of_coupled_bounded`: runs of bounded length.
* `accept_over_multiGame_eq_of_agree`: multi-session games whose sessions agree below `q`, seen
  through a protocol whose steps query sessions at most a counter, accept equally.
* `accept_ctxtGameLz_ideal`, `accept_ctxtGameId_sealProt`, `ctxtHyb_accept_eq_lor`: ideal
  decryption with the key drawn at the seal, and as the seals `sealProt` over the left world of
  the left-or-right hybrid.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.PKINIT

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.GameLang.Lib (CtxtQ ctxtOracle ctxtGame ctxtOneRed ctxt_le_otctxt)
open CatCrypt.Crypto.HPKE.BaseCCA (OTAEAD OTCPAAdversary otcpaGame otcpaAdvantage otctxtAdvantage)
open CatCrypt.Crypto.AKE.TLSSquareGDH (Coupled coupled_indep absDiff_le_of_coupled coupled_pure
  coupled_same coupled_bind coupled_map)
open scoped ENNReal

/-! ## The one-time left-or-right game -/

section Lor

variable {Kd AD M CT : Type} [Fintype Kd] [Nonempty Kd] (E : OTAEAD Kd AD M CT)

/-- The oracle of the one-time left-or-right game with key `kd`: the first query `(ad, m₀, m₁)`
is answered by the seal of `m₀` when `b` and of `m₁` otherwise, later queries by `none`. -/
noncomputable def lorOracle (b : Bool) (kd : Kd) (used : Bool) (q : AD × M × M) :
    PMF (Option CT × Bool) :=
  if used then PMF.pure (none, true) else
    PMF.pure (some (E.enc kd q.1 (if b then q.2.1 else q.2.2)), true)

/-- **The one-time left-or-right game** of one key: the oracle `lorOracle`, whose state records
that the key was used. -/
noncomputable def otLorGame (b : Bool) : KeyedGame (AD × M × M) (Option CT) where
  Key := Kd
  State := Bool
  keyDist := PMF.uniformFintype Kd
  oracle := lorOracle E b
  init := false

variable (AD M CT) in
/-- The paths of an adversary to its first query: at a sampling node the sampled value, at a
query the end of the path. The type of paths is in `Type`. -/
def LorPos : OracleAdv (AD × M × M) (Option CT) Bool → Type
  | .ret _ => Empty
  | .rand (β := β) _ k => (x : β) × LorPos (k x)
  | .query _ _ => Unit

/-- The first stage of an adversary: its output when it ends without a query, or the path to
its first query. -/
noncomputable def lorStage₁ :
    (B : OracleAdv (AD × M × M) (Option CT) Bool) → PMF (Bool ⊕ LorPos AD M CT B)
  | .ret b => PMF.pure (.inl b)
  | .rand p k => p.bind fun x => (lorStage₁ (k x)).map (Sum.map id fun y => ⟨x, y⟩)
  | .query _ _ => PMF.pure (.inr ())

/-- The first query at the end of a path and the continuation of the adversary on its answer. -/
def lorQuery : (B : OracleAdv (AD × M × M) (Option CT) Bool) → LorPos AD M CT B →
    (AD × M × M) × (Option CT → OracleAdv (AD × M × M) (Option CT) Bool)
  | .ret _, p => p.elim
  | .rand _ k, ⟨x, p⟩ => lorQuery (k x) p
  | .query q k, _ => (q, k)

/-- The rest of a run after the first query: every later query is answered by `none`. -/
noncomputable def lorRest (B : OracleAdv (AD × M × M) (Option CT) Bool) : PMF Bool :=
  (OracleAdv.run (fun (_ : Unit) (_ : AD × M × M) => PMF.pure ((none : Option CT), ())) B
    ()).map Prod.fst

/-- The second stage on a ciphertext: the output of an adversary that ended before its first
query, or the rest of the run continued on the ciphertext. -/
noncomputable def lorStage₂ (B : OracleAdv (AD × M × M) (Option CT) Bool) (ct : CT) :
    Bool ⊕ LorPos AD M CT B → PMF Bool
  | .inl b => PMF.pure b
  | .inr p => lorRest ((lorQuery B p).2 (some ct))

/-- **The reduction to one-time IND-CPA.** The first stage runs `B` up to its first query
`(ad, m₀, m₁)` and outputs the two messages and the associated data; the second stage continues
`B` on the challenge ciphertext, answering every later query by `none`. An adversary that ends
before querying outputs default messages and its output bit. -/
noncomputable def otLorRed [Inhabited AD] [Inhabited M]
    (B : OracleAdv (AD × M × M) (Option CT) Bool) : OTCPAAdversary AD M CT where
  St := Bool ⊕ LorPos AD M CT B
  choose := (lorStage₁ B).map fun
    | .inl b => (default, default, default, .inl b)
    | .inr p => ((lorQuery B p).1.2.1, (lorQuery B p).1.2.2, (lorQuery B p).1.1, .inr p)
  guess st ct := lorStage₂ B ct st

omit [Fintype Kd] [Nonempty Kd] in
/-- A run of the left-or-right oracle from a used key answers every query by `none`. -/
theorem run_otLor_used (b : Bool) (kd : Kd) (B : OracleAdv (AD × M × M) (Option CT) Bool) :
    (OracleAdv.run (lorOracle E b kd) B true).map Prod.fst = lorRest B := by
  induction B with
  | ret a => simp [lorRest, PMF.pure_map]
  | rand p k ih =>
    simp only [lorRest] at ih ⊢
    simp only [OracleAdv.run_rand, PMF.map_bind, ih]
  | query q k ih =>
    simp only [lorRest] at ih ⊢
    simp [OracleAdv.run_query, lorOracle, ih]

omit [Fintype Kd] [Nonempty Kd] in
/-- The run of `B` from an unused key is the first stage of `B` followed by the second stage on
the seal of the chosen message. -/
theorem run_otLor_stage (b : Bool) (kd : Kd) (B : OracleAdv (AD × M × M) (Option CT) Bool) :
    (OracleAdv.run (lorOracle E b kd) B false).map Prod.fst =
      (lorStage₁ B).bind fun s => match s with
        | .inl c => PMF.pure c
        | .inr p => lorRest ((lorQuery B p).2 (some (E.enc kd (lorQuery B p).1.1
            (if b then (lorQuery B p).1.2.1 else (lorQuery B p).1.2.2)))) := by
  induction B with
  | ret a => simp [lorStage₁, PMF.pure_map]
  | rand p k ih =>
    simp only [OracleAdv.run_rand, PMF.map_bind, ih, lorStage₁, PMF.bind_bind, PMF.bind_map]
    refine congrArg _ (funext fun x => congrArg _ (funext fun s => ?_))
    rcases s with c | y <;> rfl
  | query q k _ =>
    simp [OracleAdv.run_query, lorOracle, lorStage₁, lorQuery, run_otLor_used]

omit [Fintype Kd] [Nonempty Kd] in
/-- **The left-or-right game is the one-time IND-CPA experiment of the reduction**, at each key:
the run of `B` from an unused key is the first stage of `otLorRed B` followed by its second
stage on the seal of the chosen message. -/
theorem run_otLor_eq [Inhabited AD] [Inhabited M] (b : Bool) (kd : Kd)
    (B : OracleAdv (AD × M × M) (Option CT) Bool) :
    (OracleAdv.run (lorOracle E b kd) B false).map Prod.fst =
      (otLorRed B).choose.bind fun x =>
        (otLorRed B).guess x.2.2.2 (E.enc kd x.2.2.1 (if b then x.1 else x.2.1)) := by
  rw [run_otLor_stage]
  simp only [otLorRed, PMF.bind_map]
  congr 1
  funext s
  rcases s with c | p <;> rfl

/-- The acceptance probability of the left-or-right game is that of the one-time IND-CPA
experiment of `otLorRed B`. -/
theorem otLorGame_accept_eq [Inhabited AD] [Inhabited M] (b : Bool)
    (B : OracleAdv (AD × M × M) (Option CT) Bool) :
    (otLorGame E b).accept B = otcpaGame E (otLorRed B) b true := by
  simp only [KeyedGame.accept, otcpaGame]
  congr 2
  funext kd
  exact run_otLor_eq E b kd B

/-- **The advantage in the left-or-right game is the one-time IND-CPA advantage** of
`otLorRed B`. -/
theorem otLorGame_advantage_eq [Inhabited AD] [Inhabited M]
    (B : OracleAdv (AD × M × M) (Option CT) Bool) :
    KeyedGame.advantage (otLorGame E true) (otLorGame E false) B =
      otcpaAdvantage E (otLorRed B) := by
  simp only [KeyedGame.advantage, otcpaAdvantage, Advantage, prTrue_liftPMF,
    otLorGame_accept_eq, absDiff]

/-- **The one-time left-or-right hybrid over the sessions.** The advantage of `B` between the
hybrid worlds `0` (every session seals its left message) and `n` (the sessions `j < n` seal their
right message) is at most the sum over `j < n` of the one-time IND-CPA advantages of `otLorRed`
at the session reductions. -/
theorem otLor_hybrid_le [Inhabited AD] [Inhabited M] (n : ℕ)
    (B : OracleAdv (ℕ × (AD × M × M)) (Option CT) Bool) :
    KeyedGame.advantage (KeyedGame.hybGame (otLorGame E true) (otLorGame E false) 0)
        (KeyedGame.hybGame (otLorGame E true) (otLorGame E false) n) B ≤
      ∑ j ∈ Finset.range n, otcpaAdvantage E
        (otLorRed (KeyedGame.sessReduction (otLorGame E true) (otLorGame E false) j B)) := by
  refine (absDiff_le_sum_range (fun i =>
    (KeyedGame.hybGame (otLorGame E true) (otLorGame E false) i).accept B) n).trans
    (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [← otLorGame_advantage_eq]
  exact KeyedGame.advantage_hybGame _ _ j B

end Lor

/-! ## One-time INT-CTXT with the confounder drawn at the seal -/

section CtxtLz

variable {K C AD M CT : Type} [DecidableEq AD] [DecidableEq CT] [Fintype K] [Nonempty K]
  [Fintype C] [Nonempty C] (E : OTAEAD (K × C) AD M CT) (dec' : K → AD → CT → Option M)

/-- The oracle of the one-time INT-CTXT game whose key is `(k, c)` with the confounder `c` drawn
at the seal: the first encryption draws `c` and seals under `(k, c)`; decryption is `dec' k`
when `ideal` is false and accepts only the sealed ciphertext when `ideal` is true. -/
noncomputable def ctxtOracleLz (ideal : Bool) (k : K) (s : Option (AD × M × CT)) :
    CtxtQ AD M CT → PMF (Option (CT ⊕ M) × Option (AD × M × CT))
  | .enc ad m => match s with
    | none => (PMF.uniformFintype C).map fun c =>
        (some (.inl (E.enc (k, c) ad m)), some (ad, m, E.enc (k, c) ad m))
    | some _ => PMF.pure (none, s)
  | .dec ad ct =>
    if ideal then
      match s with
      | some (a, m, c) =>
        if a = ad ∧ c = ct then PMF.pure (some (.inr m), s) else PMF.pure (none, s)
      | none => PMF.pure (none, s)
    else PMF.pure ((dec' k ad ct).map .inr, s)

/-- **The one-time INT-CTXT game with the confounder drawn at the seal**: the key `k` is uniform
and the confounder is drawn by the first encryption. -/
noncomputable def ctxtGameLz (ideal : Bool) :
    KeyedGame (CtxtQ AD M CT) (Option (CT ⊕ M)) where
  Key := K
  State := Option (AD × M × CT)
  keyDist := PMF.uniformFintype K
  oracle := ctxtOracleLz E dec' ideal
  init := none

/-- Whether a query of the INT-CTXT game is an encryption. -/
def ctxtIsEnc : CtxtQ AD M CT → Bool
  | .enc _ _ => true
  | .dec _ _ => false

/-- The oracle of `ctxtGameLz` with the confounder kept in the state once drawn. -/
noncomputable def ctxtOracleCf (ideal : Bool) (k : K) (u : Option C × Option (AD × M × CT))
    (d : CtxtQ AD M CT) : PMF (Option (CT ⊕ M) × (Option C × Option (AD × M × CT))) :=
  match u.1 with
  | some c => (ctxtOracle E ideal (k, c) u.2 d).map fun x => (x.1, (some c, x.2))
  | none =>
    if ctxtIsEnc d ∧ u.2.isNone then
      (PMF.uniformFintype C).bind fun c =>
        (ctxtOracle E ideal (k, c) u.2 d).map fun x => (x.1, (some c, x.2))
    else (ctxtOracleLz E dec' ideal k u.2 d).map fun x => (x.1, (none, x.2))

variable {E dec'}

omit [Fintype K] [Nonempty K] in
/-- Off the first encryption, the oracle with confounder `c` answers as `ctxtOracleLz`. -/
theorem ctxtOracle_eq_lz (hdec : ∀ k c ad ct, E.dec (k, c) ad ct = dec' k ad ct)
    (ideal : Bool) (k : K) (c : C) (s : Option (AD × M × CT)) (d : CtxtQ AD M CT)
    (hd : ¬ (ctxtIsEnc d ∧ s.isNone)) :
    ctxtOracle E ideal (k, c) s d = ctxtOracleLz E dec' ideal k s d := by
  cases d with
  | enc ad m =>
    cases s with
    | none => simp [ctxtIsEnc] at hd
    | some _ => rfl
  | dec ad ct =>
    cases ideal
    · simp [ctxtOracle, ctxtOracleLz, hdec]
    · rfl

/-- **The confounder drawn at the seal.** For an AEAD whose decryption does not read the
confounder, the game `ctxtGameLz` accepts as the one-time INT-CTXT game `ctxtGame`. -/
theorem accept_ctxtGameLz (hdec : ∀ k c ad ct, E.dec (k, c) ad ct = dec' k ad ct)
    (ideal : Bool) (B : OracleAdv (CtxtQ AD M CT) (Option (CT ⊕ M)) Bool) :
    (ctxtGameLz E dec' ideal).accept B = (ctxtGame E ideal).accept B := by
  have h1 : ∀ k, (OracleAdv.run (ctxtOracleLz E dec' ideal k) B none).map Prod.fst =
      (OracleAdv.run (ctxtOracleCf E dec' ideal k) B (none, none)).map Prod.fst := by
    intro k
    have hInv : ∀ (u : Option C × Option (AD × M × CT)) d, (u.1.isSome → u.2.isSome) →
        ∀ x ∈ (ctxtOracleCf E dec' ideal k u d).support, x.2.1.isSome → x.2.2.isSome := by
      rintro ⟨_ | c, s⟩ d hu x hx
      · unfold ctxtOracleCf at hx
        split_ifs at hx with h
        · cases d <;> cases s <;> simp_all [ctxtIsEnc, ctxtOracle]
          grind
        · simp only [PMF.support_map, Set.mem_image] at hx
          obtain ⟨y, -, rfl⟩ := hx
          simp
      · simp only [ctxtOracleCf, PMF.support_map, Set.mem_image] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        intro _
        cases d <;> cases s <;> cases ideal <;> simp_all [ctxtOracle]
        split_ifs at hy <;> simp_all
    have hO : ∀ (u : Option C × Option (AD × M × CT)) d, (u.1.isSome → u.2.isSome) →
        (ctxtOracleCf E dec' ideal k u d).map (Prod.map id Prod.snd) =
          ctxtOracleLz E dec' ideal k u.2 d := by
      rintro ⟨_ | c, s⟩ d hu
      · unfold ctxtOracleCf
        split_ifs with h
        · cases d <;> cases s <;> simp_all [ctxtIsEnc, ctxtOracle, ctxtOracleLz, PMF.map_bind]
          simp only [PMF.pure_map, Prod.map_apply, id_eq]
          rfl
        · simp only [PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
          exact PMF.map_id _
      · have hs : s.isSome := hu rfl
        simp only [ctxtOracleCf, PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
        rw [← ctxtOracle_eq_lz hdec ideal k c s d (by simp [Option.isSome_iff_ne_none.1 hs])]
        exact PMF.map_id _
    have := OracleAdv.run_map_state_of_inv (ctxtOracleCf E dec' ideal k)
      (ctxtOracleLz E dec' ideal k) Prod.snd (fun u => u.1.isSome → u.2.isSome)
      hInv hO B (none, none) (by simp)
    rw [← this, PMF.map_comp]
    rfl
  have h2 : ∀ k, (OracleAdv.run (ctxtOracleCf E dec' ideal k) B (none, none)).map Prod.fst =
      (PMF.uniformFintype C).bind fun c =>
        (OracleAdv.run (ctxtOracleCf E dec' ideal k) B (some c, none)).map Prod.fst := by
    intro k
    refine OracleAdv.run_map_fst_eq_bind_run_set_of_trigger _ _ (fun c u => (some c, u.2))
      (fun u => u.1 = none) (fun u d => ctxtIsEnc d ∧ u.2.isNone) ?_ ?_ ?_ B (none, none) rfl
    · rintro ⟨u1, s⟩ d hu hc
      simp only at hu
      subst hu
      simp only [ctxtOracleCf, hc, and_self, ↓reduceIte]
    · rintro c ⟨u1, s⟩ d hu hc
      simp only at hu
      subst hu
      simp only [ctxtOracleCf, hc, ↓reduceIte, PMF.map_comp, Function.comp_def, Prod.map_apply,
        id_eq]
      rw [ctxtOracle_eq_lz hdec ideal k c s d hc]
    · rintro ⟨u1, s⟩ d hu hc x hx
      simp only at hu
      subst hu
      simp only [ctxtOracleCf, hc, ↓reduceIte, PMF.support_map, Set.mem_image] at hx
      obtain ⟨y, -, rfl⟩ := hx
      rfl
  have h3 : ∀ k c, (OracleAdv.run (ctxtOracleCf E dec' ideal k) B (some c, none)).map
      Prod.fst = (OracleAdv.run (ctxtOracle E ideal (k, c)) B none).map Prod.fst := by
    intro k c
    have := OracleAdv.run_map_state (ctxtOracle E ideal (k, c)) (ctxtOracleCf E dec' ideal k)
      (fun s => (some c, s)) (fun s d => rfl) B none
    rw [← this, PMF.map_comp]
    rfl
  simp only [KeyedGame.accept, ctxtGameLz, ctxtGame, PMF.uniform_prod_eq_bind, PMF.bind_bind,
    PMF.bind_map, Function.comp_def, h1, h2, h3]

/-- The reduction to one-time INT-CTXT at the session `j` of the hybrid over `ctxtGameLz`. -/
noncomputable def ctxtLzRed [Inhabited AD] [Inhabited M] (q j : ℕ)
    (B : OracleAdv (ℕ × CtxtQ AD M CT) (Option (CT ⊕ M)) Bool) (hB : B.IsQueryBound q) :
    CatCrypt.Crypto.HPKE.BaseCCA.OTCTXTAdversary AD M CT q :=
  ctxtOneRed q (KeyedGame.sessReduction (ctxtGameLz E dec' false) (ctxtGameLz E dec' true) j B)
    (CatCrypt.Crypto.CryptoVerifLogic.isQueryBound_sessReduction _ _ j hB)

/-- **Multi-key INT-CTXT with the confounder drawn at the seal.** For a correct AEAD whose
decryption does not read the confounder and a `q`-query adversary `B`, the advantage between the
hybrid world `0` (real decryption at every session) and the hybrid world `n` (ideal decryption
at the sessions `j < n`) is at most the sum over `j < n` of the one-time INT-CTXT advantages of
`ctxtLzRed`. -/
theorem ctxtLz_hyb_le [Inhabited AD] [Inhabited M]
    (hc : ∀ kd ad m, E.dec kd ad (E.enc kd ad m) = some m)
    (hdec : ∀ k c ad ct, E.dec (k, c) ad ct = dec' k ad ct) (q n : ℕ)
    (B : OracleAdv (ℕ × CtxtQ AD M CT) (Option (CT ⊕ M)) Bool) (hB : B.IsQueryBound q) :
    KeyedGame.advantage (KeyedGame.hybGame (ctxtGameLz E dec' false) (ctxtGameLz E dec' true) 0)
        (KeyedGame.hybGame (ctxtGameLz E dec' false) (ctxtGameLz E dec' true) n) B ≤
      ∑ j ∈ Finset.range n, otctxtAdvantage E (ctxtLzRed (E := E) (dec' := dec') q j B hB) := by
  refine (absDiff_le_sum_range (fun i => (KeyedGame.hybGame (ctxtGameLz E dec' false)
    (ctxtGameLz E dec' true) i).accept B) n).trans (Finset.sum_le_sum fun j _ => ?_)
  have h := KeyedGame.advantage_hybGame (ctxtGameLz E dec' false) (ctxtGameLz E dec' true) j B
  simp only [KeyedGame.advantage] at h ⊢
  rw [h, accept_ctxtGameLz hdec, accept_ctxtGameLz hdec]
  exact ctxt_le_otctxt E hc q _ _

end CtxtLz

/-- The acceptance probability of a game whose key is a point mass is the output of the run at
that key. -/
theorem accept_eq_run {Q R : Type} (G : KeyedGame Q R) (B : OracleAdv Q R Bool) (k : G.Key)
    (hk : G.keyDist = PMF.pure k) :
    G.accept B = ((OracleAdv.run (G.oracle k) B G.init).map Prod.fst) true := by
  unfold KeyedGame.accept
  rw [hk, PMF.pure_bind]

/-! ## Runs of coupled oracles -/

section ExactCoupling

/-- A coupling for `R` is a coupling for `R` and a property of the support of the right side. -/
theorem coupled_and_right {α β : Type} {p : PMF α} {q : PMF β} {R : α → β → Prop}
    (P : β → Prop) (h : Coupled p q R) (hq : ∀ b ∈ q.support, P b) :
    Coupled p q fun a b => R a b ∧ P b := by
  obtain ⟨J, h1, h2, h3⟩ := h
  refine ⟨J, h1, h2, fun z hz => ⟨h3 z hz, hq _ ?_⟩⟩
  rw [← h2, PMF.support_map]
  exact ⟨z, hz, rfl⟩

variable {D R σ₁ σ₂ : Type}

/-- **Runs of coupled oracles.** If every call of `O₁` from `s₁` and of `O₂` from `s₂` with
`I s₁ s₂` is coupled so that the answers agree and `I` holds after, then an adversary outputs
`true` against `O₁` from `s₁` with the probability it does against `O₂` from `s₂`. -/
theorem map_fst_run_true_eq_of_coupled (O₁ : σ₁ → D → PMF (R × σ₁))
    (O₂ : σ₂ → D → PMF (R × σ₂)) (I : σ₁ → σ₂ → Prop)
    (hc : ∀ s₁ s₂ d, I s₁ s₂ → Coupled (O₁ s₁ d) (O₂ s₂ d)
      fun z₁ z₂ => z₁.1 = z₂.1 ∧ I z₁.2 z₂.2)
    (B : OracleAdv D R Bool) (s₁ : σ₁) (s₂ : σ₂) (hs : I s₁ s₂) :
    ((OracleAdv.run O₁ B s₁).map Prod.fst) true = ((OracleAdv.run O₂ B s₂).map Prod.fst) true := by
  classical
  have h := absDiff_le_of_coupled O₁ O₂ (fun _ _ _ => False) I
    (fun a b d h => (hc a b d h).mono fun _ _ hz => Or.inr hz) B s₁ s₂ hs
  obtain ⟨x, hx, hx0⟩ : ∃ x, absDiff ((PMF.map Prod.fst (OracleAdv.run O₁ B s₁)) true)
      ((PMF.map Prod.fst (OracleAdv.run O₂ B s₂)) true) ≤ x ∧ x = 0 := by
    refine ⟨_, h, ?_⟩
    rw [PMF.toOuterMeasure_apply_eq_zero_iff]
    refine Set.disjoint_left.mpr fun y hy hy' => ?_
    have := OracleAdv.run_support_inv _ (fun t => t.2 = false) (fun t d z ht hz => by
      simp only [OracleAdv.flagWhen, PMF.support_map, Set.mem_image] at hz
      obtain ⟨w, -, rfl⟩ := hz
      simp [ht]) B (s₂, false) rfl y hy
    simp_all
  subst hx0
  simp only [absDiff, nonpos_iff_eq_zero] at hx
  exact le_antisymm (tsub_eq_zero_iff_le.1 (le_antisymm (hx ▸ le_max_left _ _) zero_le))
    (tsub_eq_zero_iff_le.1 (le_antisymm (hx ▸ le_max_right _ _) zero_le))

end ExactCoupling

/-! ## Runs of bounded length -/

section Bounded

variable {D R α σ σ₂ : Type}

/-- **The flag of a bounded run.** Let every transition that `bad` marks start from a state whose
potential `f` is at least `q`, and let every call raise `f` by at most one. A run of an adversary
with at most `n` queries from a state of potential `f s` with `f s + n ≤ q` and the flag unset
ends with the flag unset. -/
theorem flag_false_of_isQueryBound (O : σ → D → PMF (R × σ)) (bad : σ → D → R × σ → Prop)
    [∀ s d x, Decidable (bad s d x)] (f : σ → ℕ) (q : ℕ)
    (hbad : ∀ s d z, bad s d z → q ≤ f s)
    (hf : ∀ s d, ∀ z ∈ (O s d).support, f z.2 ≤ f s + 1) :
    ∀ (A : OracleAdv D R α) (n : ℕ) (s : σ), A.IsQueryBound n → f s + n ≤ q →
      ∀ y ∈ (OracleAdv.run (OracleAdv.flagWhen bad O) A (s, false)).support, y.2.2 = false := by
  intro A
  induction A with
  | ret a =>
    intro n s _ _ y hy
    simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    rfl
  | rand p k ih =>
    intro n s hA hn y hy
    simp only [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hy
    obtain ⟨b, -, hy⟩ := hy
    exact ih b n s (hA b) hn y hy
  | query d k ih =>
    intro n s hA hn y hy
    cases n with
    | zero => exact hA.elim
    | succ n =>
      simp only [OracleAdv.run_query, PMF.mem_support_bind_iff, OracleAdv.flagWhen,
        PMF.support_map, Set.mem_image] at hy
      obtain ⟨x, ⟨z, hz, rfl⟩, hy⟩ := hy
      have hnb : ¬ bad s d z := fun h => by
        have := hbad s d z h
        omega
      simp only [Bool.false_or, decide_eq_false hnb] at hy
      exact ih z.1 n z.2 (hA z.1) (by have := hf s d z hz; omega) y hy

/-- **Runs of oracles coupled below a bound.** If every call of `O₁` from `s₁` and of `O₂` from
`s₂` with `I s₁ s₂` and `f s₂ < q` is coupled so that the answers agree and `I` holds after, and
every call of `O₂` raises `f` by at most one, then an adversary with at most `n` queries, run from
states with `I s₁ s₂` and `f s₂ + n ≤ q`, outputs `true` against `O₁` with the probability it does
against `O₂`. -/
theorem map_fst_run_true_eq_of_coupled_bounded (O₁ : σ → D → PMF (R × σ))
    (O₂ : σ₂ → D → PMF (R × σ₂)) (I : σ → σ₂ → Prop) (f : σ₂ → ℕ) (q : ℕ)
    (hc : ∀ s₁ s₂ d, I s₁ s₂ → f s₂ < q → Coupled (O₁ s₁ d) (O₂ s₂ d)
      fun z₁ z₂ => z₁.1 = z₂.1 ∧ I z₁.2 z₂.2)
    (hf : ∀ s d, ∀ z ∈ (O₂ s d).support, f z.2 ≤ f s + 1)
    (B : OracleAdv D R Bool) (n : ℕ) (hB : B.IsQueryBound n) (s₁ : σ) (s₂ : σ₂)
    (hs : I s₁ s₂) (hn : f s₂ + n ≤ q) :
    ((OracleAdv.run O₁ B s₁).map Prod.fst) true = ((OracleAdv.run O₂ B s₂).map Prod.fst) true := by
  classical
  have h := absDiff_le_of_coupled O₁ O₂ (fun s _ _ => q ≤ f s) I
    (fun a b d hI => by
      by_cases hq : f b < q
      · exact (hc a b d hI hq).mono fun _ _ hz => Or.inr hz
      · exact (coupled_indep _ _).mono fun _ _ _ => Or.inl (by omega)) B s₁ s₂ hs
  obtain ⟨x, hx, hx0⟩ : ∃ x, absDiff ((PMF.map Prod.fst (OracleAdv.run O₁ B s₁)) true)
      ((PMF.map Prod.fst (OracleAdv.run O₂ B s₂)) true) ≤ x ∧ x = 0 := by
    refine ⟨_, h, ?_⟩
    rw [PMF.toOuterMeasure_apply_eq_zero_iff]
    refine Set.disjoint_left.mpr fun y hy hy' => ?_
    have := @flag_false_of_isQueryBound D R Bool σ₂ O₂ (fun s _ _ => q ≤ f s)
      (fun _ _ _ => Classical.propDecidable _) f q (fun _ _ _ h => h) hf B n s₂ hB hn y hy
    simp_all
  subst hx0
  simp only [absDiff, nonpos_iff_eq_zero] at hx
  exact le_antisymm (tsub_eq_zero_iff_le.1 (le_antisymm (hx ▸ le_max_left _ _) zero_le))
    (tsub_eq_zero_iff_le.1 (le_antisymm (hx ▸ le_max_right _ _) zero_le))

end Bounded

/-! ## Programs whose queries and results satisfy predicates -/

section ProgSat

variable {D R : Type}

/-- **A program within predicates**: every query of the program satisfies `P`, and every result
satisfies `Q`, along the paths through the supports of its samplings. -/
def ProgSat {α : Type} (P : D → Prop) (Q : α → Prop) : OracleAdv D R α → Prop
  | .ret a => Q a
  | .rand p k => ∀ x ∈ p.support, ProgSat P Q (k x)
  | .query d k => P d ∧ ∀ r, ProgSat P Q (k r)

/-- A bind of programs within the predicates is within the predicates. -/
theorem ProgSat.bind {α β : Type} {P : D → Prop} {Q' : α → Prop} {Q : β → Prop}
    {A : OracleAdv D R α} {f : α → OracleAdv D R β} (hA : ProgSat P Q' A)
    (hf : ∀ a, Q' a → ProgSat P Q (f a)) : ProgSat P Q (A.bind f) := by
  induction A with
  | ret a => exact hf a hA
  | rand p k ih => exact fun x hx => ih x (hA x hx)
  | query d k ih => exact ⟨hA.1, fun r => ih r (hA.2 r)⟩

/-- The results of a run of a program within `Q` satisfy `Q`. -/
theorem ProgSat.mem_support {α σ : Type} {P : D → Prop} {Q : α → Prop} {A : OracleAdv D R α}
    (h : ProgSat P Q A) (O : σ → D → PMF (R × σ)) (s : σ) :
    ∀ z ∈ (OracleAdv.run O A s).support, Q z.1 := by
  induction A generalizing s with
  | ret a =>
    intro z hz
    simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact h
  | rand p k ih =>
    intro z hz
    simp only [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hz
    obtain ⟨b, hb, hz⟩ := hz
    exact ih b (h b hb) s z hz
  | query d k ih =>
    intro z hz
    simp only [OracleAdv.run_query, PMF.mem_support_bind_iff] at hz
    obtain ⟨x, -, hz⟩ := hz
    exact ih x.1 (h.2 x.1) x.2 z hz

/-- **Runs against oracles that agree on the queries of a program**, up to a map `f` of the
oracle states: the run against `O₂` from `f s` is the image of the run against `O₁` from `s`. -/
theorem ProgSat.run_map {α σ₁ σ₂ : Type} {P : D → Prop} {Q : α → Prop} {A : OracleAdv D R α}
    (h : ProgSat P Q A) (O₁ : σ₁ → D → PMF (R × σ₁)) (O₂ : σ₂ → D → PMF (R × σ₂))
    (f : σ₁ → σ₂) (hO : ∀ s d, P d → O₂ (f s) d = (O₁ s d).map (Prod.map id f)) (s : σ₁) :
    OracleAdv.run O₂ A (f s) = (OracleAdv.run O₁ A s).map (Prod.map id f) := by
  induction A generalizing s with
  | ret a => simp [PMF.pure_map]
  | rand p k ih =>
    simp only [OracleAdv.run_rand, PMF.map_bind]
    exact PMF.bind_congr_support _ _ _ fun b hb => ih b (h b hb) s
  | query d k ih =>
    simp only [OracleAdv.run_query, hO s d h.1, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun x => ih x.1 (h.2 x.1) x.2)

/-- **Multi-session games that agree below a bound, seen through a protocol.** Let every step
of the protocol `R` from a state `u` of the invariant `Inv` query only sessions `j ≤ c u`, keep
`Inv` and raise `c` by at most one, with `c` zero at the start. If the session oracles `orc₁`
and `orc₂` agree below `q` up to the map `f` of the session states, then an adversary with at
most `q` queries accepts in the two multi-session games seen through `R` with equal
probability. -/
theorem accept_over_multiGame_eq_of_agree {υ E O Q A S₁ S₂ : Type}
    (R : OProt υ E O (ℕ × Q) A) (c : υ → ℕ) (Inv : υ → Prop)
    (hR : ∀ u e, Inv u → ProgSat (fun d : ℕ × Q => d.1 ≤ c u)
      (fun x : O × υ => Inv x.2 ∧ c x.2 ≤ c u + 1) (R.impl u e))
    (hinit : Inv R.init) (hc0 : c R.init = 0)
    (orc₁ : ℕ → S₁ → Q → PMF (A × S₁)) (orc₂ : ℕ → S₂ → Q → PMF (A × S₂)) (f : S₁ → S₂)
    (q : ℕ) (hf : ∀ j, j < q → ∀ s d, orc₂ j (f s) d = (orc₁ j s d).map (Prod.map id f))
    (s₀ : S₁) (B : OracleAdv E O Bool) (hB : B.IsQueryBound q) :
    ((KeyedGame.multiGame orc₁ s₀).over R).accept B =
      ((KeyedGame.multiGame orc₂ (f s₀)).over R).accept B := by
  classical
  rw [accept_eq_run _ B () rfl, accept_eq_run _ B () rfl]
  have hO : ∀ u, ∀ (s : ℕ → S₁) (d : ℕ × Q), c u < q → d.1 ≤ c u →
      KeyedGame.multiOracle orc₂ (fun j => f (s j)) d =
        (KeyedGame.multiOracle orc₁ s d).map (Prod.map id fun m j => f (m j)) := by
    intro u s d hq hd
    simp only [KeyedGame.multiOracle, hf d.1 (by omega), PMF.map_comp]
    congr 1
    funext x
    simp only [Function.comp_apply, Prod.map_apply, id_eq, Prod.mk.injEq]
    grind
  refine map_fst_run_true_eq_of_coupled_bounded _ _
    (fun z₁ z₂ => z₂ = (z₁.1, fun j => f (z₁.2 j)) ∧ Inv z₁.1)
    (fun z => if Inv z.1 then min (c z.1) q else q) q ?_ ?_ B q hB _ _ ⟨rfl, hinit⟩
    (by simp [KeyedGame.over, hinit, hc0])
  · rintro ⟨u, m⟩ z₂ e ⟨rfl, hu⟩ hq
    simp only [hu, ↓reduceIte] at hq
    have hcq : c u < q := by omega
    have hrun := (hR u e hu).run_map (KeyedGame.multiOracle orc₁) (KeyedGame.multiOracle orc₂)
      (fun m j => f (m j)) (fun s d hd => hO u s d hcq hd) m
    change Coupled ((OracleAdv.run (KeyedGame.multiOracle orc₁) (R.impl u e) m).map
        fun x : (O × υ) × (ℕ → S₁) => (x.1.1, (x.1.2, x.2)))
      ((OracleAdv.run (KeyedGame.multiOracle orc₂) (R.impl u e) (fun j => f (m j))).map
        fun x : (O × υ) × (ℕ → S₂) => (x.1.1, (x.1.2, x.2))) _
    rw [hrun, PMF.map_comp]
    refine coupled_map _ _ ((CatCrypt.Crypto.AKE.TLSSquareGDH.coupled_same_supp _).mono
      fun a b hab => ?_)
    obtain ⟨rfl, hb⟩ := hab
    exact ⟨rfl, rfl, ((hR u e hu).mem_support _ m a hb).1⟩
  · rintro ⟨u, m⟩ e z hz
    by_cases hu : Inv u
    · change z ∈ ((OracleAdv.run (KeyedGame.multiOracle orc₂) (R.impl u e) m).map
        fun x => (x.1.1, (x.1.2, x.2))).support at hz
      rw [PMF.mem_support_map_iff] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      have h := (hR u e hu).mem_support _ m y hy
      simp only [hu, h.1, ↓reduceIte]
      omega
    · simp only [hu, ↓reduceIte]
      split_ifs <;> omega

/-- **Hybrids over sessions of indistinguishable games.** If no adversary distinguishes `G₀`
from `G₁`, the hybrid worlds `0` and `n` of the sessions accept with equal probability. -/
theorem accept_hybGame_eq_of_advantage_eq_zero {Q A : Type} (G₀ G₁ : KeyedGame Q A)
    (h : ∀ B, KeyedGame.advantage G₀ G₁ B = 0) (n : ℕ) (B : OracleAdv (ℕ × Q) A Bool) :
    (KeyedGame.hybGame G₀ G₁ 0).accept B = (KeyedGame.hybGame G₀ G₁ n).accept B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hx := KeyedGame.advantage_hybGame G₀ G₁ n B
    rw [h] at hx
    simp only [KeyedGame.advantage, absDiff] at hx
    rw [ih]
    exact le_antisymm (tsub_eq_zero_iff_le.1 (le_antisymm (hx ▸ le_max_left _ _) zero_le))
      (tsub_eq_zero_iff_le.1 (le_antisymm (hx ▸ le_max_right _ _) zero_le))

/-- **Shifting a hybrid.** Below `q`, the sessions of the hybrid world `q` of `G₀, G₁` act as
the sessions of the hybrid world `0` of `G₁, G₂` on the states moved to the first component. -/
theorem hybOrc_shift {Q A : Type} (G₀ G₁ G₂ : KeyedGame Q A) (q j : ℕ) (hj : j < q)
    (s : KeyedGame.SessSt G₀ G₁) (d : Q) :
    KeyedGame.hybOrc G₁ G₂ 0 j (s.2, none) d =
      (KeyedGame.hybOrc G₀ G₁ q j s d).map (Prod.map id fun t => (t.2, none)) := by
  simp [KeyedGame.hybOrc, hj, KeyedGame.idealSess, KeyedGame.realSess, PMF.map_comp,
    Function.comp_def]

end ProgSat

/-! ## Ideal decryption with the key drawn at the seal, and the seals as LOR queries -/

section SealLor

variable {K C AD M CT : Type} [DecidableEq AD] [DecidableEq CT] [Fintype K] [Nonempty K]
  [Fintype C] [Nonempty C] (E : OTAEAD (K × C) AD M CT)

/-- The oracle of the one-time INT-CTXT game with ideal decryption whose key and confounder are
drawn at the first encryption. -/
noncomputable def ctxtOracleId (s : Option (AD × M × CT)) :
    CtxtQ AD M CT → PMF (Option (CT ⊕ M) × Option (AD × M × CT))
  | .enc ad m => match s with
    | none => (PMF.uniformFintype (K × C)).map fun kc =>
        (some (.inl (E.enc kc ad m)), some (ad, m, E.enc kc ad m))
    | some _ => PMF.pure (none, s)
  | .dec ad ct =>
    match s with
    | some (a, m, c) =>
      if a = ad ∧ c = ct then PMF.pure (some (.inr m), s) else PMF.pure (none, s)
    | none => PMF.pure (none, s)

/-- **The one-time INT-CTXT game with ideal decryption and the key drawn at the seal.** -/
noncomputable def ctxtGameId : KeyedGame (CtxtQ AD M CT) (Option (CT ⊕ M)) where
  Key := Unit
  State := Option (AD × M × CT)
  keyDist := PMF.pure ()
  oracle _ := ctxtOracleId E
  init := none

/-- **The key of the ideal game drawn at the seal.** With ideal decryption, the game
`ctxtGameLz` and the game `ctxtGameId` accept with equal probability. -/
theorem accept_ctxtGameLz_ideal (dec' : K → AD → CT → Option M)
    (B : OracleAdv (CtxtQ AD M CT) (Option (CT ⊕ M)) Bool) :
    (ctxtGameLz E dec' true).accept B = (ctxtGameId E).accept B := by
  classical
  have hsame : ∀ k s d, ¬ (ctxtIsEnc d ∧ s.isNone) →
      ctxtOracleLz E dec' true k s d = ctxtOracleId E s d := by
    intro k s d hd
    cases d with
    | enc ad m =>
      cases s with
      | none => simp [ctxtIsEnc] at hd
      | some _ => rfl
    | dec ad ct => rfl
  let O : Option K × Option (AD × M × CT) → CtxtQ AD M CT →
      PMF (Option (CT ⊕ M) × (Option K × Option (AD × M × CT))) := fun u d =>
    match u.1 with
    | some k => (ctxtOracleLz E dec' true k u.2 d).map fun x => (x.1, (some k, x.2))
    | none =>
      if ctxtIsEnc d ∧ u.2.isNone then
        (PMF.uniformFintype K).bind fun k =>
          (ctxtOracleLz E dec' true k u.2 d).map fun x => (x.1, (some k, x.2))
      else (ctxtOracleId E u.2 d).map fun x => (x.1, (none, x.2))
  have hA : ∀ k, (OracleAdv.run (ctxtOracleLz E dec' true k) B none).map Prod.fst =
      (OracleAdv.run O B (some k, none)).map Prod.fst := by
    intro k
    have := OracleAdv.run_map_state (ctxtOracleLz E dec' true k) O (fun s => (some k, s))
      (fun s d => rfl) B none
    rw [← this, PMF.map_comp]
    rfl
  have hB': (OracleAdv.run O B (none, none)).map Prod.fst =
      (PMF.uniformFintype K).bind fun k => (OracleAdv.run O B (some k, none)).map Prod.fst := by
    refine OracleAdv.run_map_fst_eq_bind_run_set_of_trigger _ _ (fun k u => (some k, u.2))
      (fun u => u.1 = none) (fun u d => ctxtIsEnc d ∧ u.2.isNone) ?_ ?_ ?_ B (none, none) rfl
    · rintro ⟨u1, s⟩ d hu hc
      simp only at hu
      subst hu
      simp only [O, hc, and_self, ↓reduceIte]
    · rintro k ⟨u1, s⟩ d hu hc
      simp only at hu
      subst hu
      simp only [O, hc, ↓reduceIte, PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
      rw [hsame k s d hc]
    · rintro ⟨u1, s⟩ d hu hc x hx
      simp only at hu
      subst hu
      simp only [O, hc, ↓reduceIte, PMF.support_map, Set.mem_image] at hx
      obtain ⟨y, -, rfl⟩ := hx
      rfl
  have hC : (OracleAdv.run (ctxtOracleId E) B none).map Prod.fst =
      (OracleAdv.run O B (none, none)).map Prod.fst := by
    have hInv : ∀ (u : Option K × Option (AD × M × CT)) d, (u.1.isSome → u.2.isSome) →
        ∀ x ∈ (O u d).support, x.2.1.isSome → x.2.2.isSome := by
      rintro ⟨_ | k, s⟩ d hu x hx
      · simp only [O] at hx
        split_ifs at hx with h
        · cases d <;> cases s <;> simp_all [ctxtIsEnc, ctxtOracleLz]
          obtain ⟨i, a, rfl⟩ := hx
          simp
        · simp only [PMF.support_map, Set.mem_image] at hx
          obtain ⟨y, -, rfl⟩ := hx
          simp
      · simp only [O, PMF.support_map, Set.mem_image] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        intro _
        cases d <;> cases s <;> simp_all [ctxtOracleLz]
        split_ifs at hy <;> simp_all
    have hO : ∀ (u : Option K × Option (AD × M × CT)) d, (u.1.isSome → u.2.isSome) →
        (O u d).map (Prod.map id Prod.snd) = ctxtOracleId E u.2 d := by
      rintro ⟨_ | k, s⟩ d hu
      · simp only [O]
        split_ifs with h
        · cases d <;> cases s <;> simp_all [ctxtIsEnc, ctxtOracleLz, ctxtOracleId, PMF.map_bind,
            PMF.uniform_prod_eq_bind]
          simp only [PMF.map_comp]
          rfl
        · simp only [PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
          exact PMF.map_id _
      · have hs : s.isSome := hu rfl
        simp only [O, PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
        rw [hsame k s d (by simp [Option.isSome_iff_ne_none.1 hs])]
        exact PMF.map_id _
    have := OracleAdv.run_map_state_of_inv O (ctxtOracleId E) Prod.snd
      (fun u => u.1.isSome → u.2.isSome) hInv hO B (none, none) (by simp)
    rw [← this, PMF.map_comp]
    rfl
  simp only [KeyedGame.accept, ctxtGameLz, ctxtGameId, PMF.pure_bind, hA, ← hB', ← hC]

omit [DecidableEq AD] [DecidableEq CT] [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] in
variable (AD M CT) in
/-- **The seals as left-or-right queries.** A protocol over the multi-key left-or-right game:
the first encryption of a session asks its session for the seal of the message against the
default message and records the seal; decryption accepts the recorded seal only and asks
nothing. -/
def sealProt [Inhabited M] :
    OProt (ℕ → Option (AD × M × CT)) (ℕ × CtxtQ AD M CT) (Option (CT ⊕ M))
      (ℕ × (AD × M × M)) (Option CT) where
  init _ := none
  step t d := match d with
    | (j, .enc ad m) => match t j with
      | none => .query (j, (ad, m, default)) fun r => match r with
        | some ct => .ret (Function.update t j (some (ad, m, ct)), some (.inl ct))
        | none => .ret (t, none)
      | some _ => .ret (t, none)
    | (j, .dec ad ct) => .ret (t, match t j with
      | some (a, m, c) => if a = ad ∧ c = ct then some (.inr m) else none
      | none => none)

/-- **Ideal decryption as seals over the left world.** The sessions of `ctxtGameId` accept as
`sealProt` over the left world of the left-or-right hybrid. -/
theorem accept_ctxtGameId_sealProt [Inhabited M]
    (B : OracleAdv (ℕ × CtxtQ AD M CT) (Option (CT ⊕ M)) Bool) :
    (KeyedGame.hybGame (ctxtGameId E) (ctxtGameId E) 0).accept B =
      ((KeyedGame.hybGame (otLorGame E true) (otLorGame E false) 0).over
        (sealProt AD M CT)).accept B := by
  classical
  rw [accept_eq_run _ B () rfl, accept_eq_run _ B () rfl]
  refine map_fst_run_true_eq_of_coupled _ _ (fun m z => ∀ j, ((m j).1.bind Prod.snd) = z.1 j ∧
    (m j).2 = none ∧ (z.2 j).2 = none ∧ ((z.2 j).1.isSome = (z.1 j).isSome) ∧
    ∀ x, (z.2 j).1 = some x → x.2 = true) ?_ B _ _ (fun j => by
      simp [KeyedGame.over, KeyedGame.hybGame, KeyedGame.multiGame, sealProt]
      grind)
  rintro m ⟨t, m'⟩ ⟨j, d⟩ hI
  change ℕ → KeyedGame.SessSt (ctxtGameId E) (ctxtGameId E) at m
  change ℕ → KeyedGame.SessSt (otLorGame E true) (otLorGame E false) at m'
  obtain ⟨h1, h2, h3, h4, h5⟩ := hI j
  have hL : (KeyedGame.hybGame (ctxtGameId E) (ctxtGameId E) 0).oracle () m (j, d) =
      (ctxtOracleId E (t j) d).map fun x => (x.1, Function.update m j (some ((), x.2), none)) := by
    simp only [KeyedGame.hybGame, KeyedGame.multiGame, KeyedGame.multiOracle, KeyedGame.hybOrc,
      Nat.not_lt_zero, ↓reduceIte, KeyedGame.realSess]
    rw [show t j = (m j).1.bind Prod.snd from h1.symm, h2]
    rcases (m j).1 with _ | ⟨⟨⟩, s⟩ <;>
      simp [KeyedGame.lazyOracle, ctxtGameId, PMF.map_comp, Function.comp_def]
  change Coupled _ ((OracleAdv.run (KeyedGame.multiOracle (KeyedGame.hybOrc (otLorGame E true)
    (otLorGame E false) 0)) ((sealProt AD M CT).impl t (j, d))
      (m' : ℕ → KeyedGame.SessSt (otLorGame E true) (otLorGame E false))).map
      fun x : ((Option (CT ⊕ M)) × (ℕ → Option (AD × M × CT))) ×
        (ℕ → KeyedGame.SessSt (otLorGame E true) (otLorGame E false)) =>
          (x.1.1, (x.1.2, x.2))) _
  rw [hL]
  cases d with
  | enc ad msg =>
    cases ht : t j with
    | none =>
      have hm' : (m' j).1 = none := by simpa [ht] using h4
      simp only [OProt.impl, sealProt, ht, ctxtOracleId]
      simp only [OracleAdv.bind, OracleAdv.run_query, KeyedGame.multiOracle,
        KeyedGame.hybOrc, Nat.not_lt_zero, ↓reduceIte, KeyedGame.realSess, hm',
        KeyedGame.lazyOracle, PMF.map_bind, PMF.map_comp, Function.comp_def]
      rw [← PMF.bind_pure_comp, PMF.bind_bind]
      refine coupled_bind (coupled_same _) fun a b hab => ?_
      subst hab
      have hlor : (otLorGame E true).oracle a (otLorGame E true).init (ad, msg, default) =
          PMF.pure (some (E.enc a ad msg), true) := rfl
      simp only [Function.comp_apply, hlor]
      erw [PMF.pure_map, PMF.pure_bind]
      simp only [OracleAdv.bind, OracleAdv.run_ret, PMF.pure_map]
      refine coupled_pure ⟨rfl, fun i => ?_⟩
      dsimp only
      by_cases hi : i = j
      · subst hi
        simp only [Function.update_self]
        grind
      · simp only [Function.update_of_ne hi]
        exact hI i
    | some v =>
      simp only [OProt.impl, sealProt, ht, ctxtOracleId, OracleAdv.bind, OracleAdv.run_ret,
        PMF.pure_map]
      refine coupled_pure ⟨rfl, fun i => ?_⟩
      dsimp only
      by_cases hi : i = j
      · subst hi
        simp only [Function.update_self]
        grind
      · simp only [Function.update_of_ne hi]
        exact hI i
  | dec ad ct =>
    simp only [OProt.impl, sealProt, OracleAdv.bind, OracleAdv.run_ret, PMF.pure_map]
    rcases ht : t j with _ | ⟨a, v, c⟩
    · simp only [ctxtOracleId, PMF.pure_map]
      refine coupled_pure ⟨rfl, fun i => ?_⟩
      dsimp only
      by_cases hi : i = j
      · subst hi
        simp only [Function.update_self]
        grind
      · simp only [Function.update_of_ne hi]
        exact hI i
    · simp only [ctxtOracleId]
      split_ifs <;>
      · simp only [PMF.pure_map]
        refine coupled_pure ⟨rfl, fun i => ?_⟩
        dsimp only
        by_cases hi : i = j
        · subst hi
          simp only [Function.update_self]
          grind
        · simp only [Function.update_of_ne hi]
          exact hI i

/-- **Ideal decryption below a bound as seals over the left world.** Let every step of the
protocol `R` query only sessions at most `c u`, keep `Inv` and raise `c` by at most one. Then an
adversary with at most `q` queries accepts in the hybrid world `q` of `ctxtGameLz` seen through
`R` as in the left world of the left-or-right hybrid seen through `sealProt` and then
through `R`. -/
theorem ctxtHyb_accept_eq_lor [Inhabited M] (dec' : K → AD → CT → Option M) {υ Ev Ou : Type}
    (R : OProt υ Ev Ou (ℕ × CtxtQ AD M CT) (Option (CT ⊕ M))) (c : υ → ℕ) (Inv : υ → Prop)
    (hR : ∀ u e, Inv u → ProgSat (fun d : ℕ × CtxtQ AD M CT => d.1 ≤ c u)
      (fun x : Ou × υ => Inv x.2 ∧ c x.2 ≤ c u + 1) (R.impl u e))
    (hinit : Inv R.init) (hc0 : c R.init = 0) (q : ℕ) (B : OracleAdv Ev Ou Bool)
    (hB : B.IsQueryBound q) :
    ((KeyedGame.hybGame (ctxtGameLz E dec' false) (ctxtGameLz E dec' true) q).over R).accept B =
      (((KeyedGame.hybGame (otLorGame E true) (otLorGame E false) 0).over
        (sealProt AD M CT)).over R).accept B := by
  have h1 := accept_over_multiGame_eq_of_agree R c Inv hR hinit hc0
    (KeyedGame.hybOrc (ctxtGameLz E dec' false) (ctxtGameLz E dec' true) q)
    (KeyedGame.hybOrc (ctxtGameLz E dec' true) (ctxtGameId E) 0) (fun t => (t.2, none)) q
    (fun j hj s d => hybOrc_shift _ _ _ q j hj s d) (none, none) B hB
  have h2 := accept_over_multiGame_eq_of_agree R c Inv hR hinit hc0
    (KeyedGame.hybOrc (ctxtGameLz E dec' true) (ctxtGameId E) q)
    (KeyedGame.hybOrc (ctxtGameId E) (ctxtGameId E) 0) (fun t => (t.2, none)) q
    (fun j hj s d => hybOrc_shift _ _ _ q j hj s d) (none, none) B hB
  have h0 : ∀ B', KeyedGame.advantage (ctxtGameLz E dec' true) (ctxtGameId E) B' = 0 :=
    fun B' => by
      simp only [KeyedGame.advantage, accept_ctxtGameLz_ideal, absDiff, tsub_self, max_self]
  have hmid := accept_hybGame_eq_of_advantage_eq_zero _ _ h0 q (R.simRed B)
  refine h1.trans ((KeyedGame.accept_over _ R B).trans (hmid.trans
    ((KeyedGame.accept_over _ R B).symm.trans (h2.trans ?_))))
  rw [KeyedGame.accept_over]
  refine (accept_ctxtGameId_sealProt E (R.simRed B)).trans ?_
  rw [← KeyedGame.accept_over]

end SealLor

end CatCrypt.Crypto.PKINIT
