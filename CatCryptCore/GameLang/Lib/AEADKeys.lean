/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.Equiv
public import CatCryptCore.GameLang.Lib.MultiKey
public import CatCryptCore.GameLang.Lib.SideRelabel
public import CatCryptCore.Crypto.SymScheme
public import CatCryptCore.Crypto.HPKE.BaseCCA
import CatCryptCore.Tactics.DeriveTimed
import CatCryptCore.Tactics.DeriveTimeBound
/-!
# CryptoVerif's `int_ctxt` and `ind_cpa` of a one-time AEAD as equivalences of the library

Both equivalences are built by `CvEquiv.ofReuse` from one-shot games. The one-shot game of
`int_ctxt` (`ctxtOne`) has the key table, the cell of the log and the oracles of one call; the
one-shot game of `ind_cpa` is the one-shot game of a stateless side (`Side.game`).

The INT-CTXT equivalence of a one-time AEAD `E` with `n` keys: the keys are one table of `n`
uniform keys, the key variable `vk`, read at the slot `j` by `at(vk, j)`, and the seals are
recorded in a log, the value of the cell `cl`, a function from the slots to an optional sealed
triple. The key variable and the log cell are parameters, so that a context can keep its own
cells and variables apart from those of the side (`Pkg.plugSepOk`). `enc(j, ad, m)` seals
`m` at the slot `j` when the log has no entry there, recording the triple, and is refused
otherwise; `dec(j, ad, ct)` decrypts really on the left side and, on the right side, returns the
sealed message only on the sealed associated data and ciphertext of the slot. Both sides read the
log, which is the state of the one-time game `ctxtGame` at every slot.

The replication of each side, within the grade, accepts every adversary as the eager sessions of
`ctxtGame E ideal`, hence as `aeadCtxtL` or `aeadCtxtR`, against the relabelled adversary
(`accept_ctxtPkg`). The bound of the equivalence is the advantage between `aeadCtxtL` and
`aeadCtxtR` at the relabelled adversary, which `aeadCtxt_adv_le` bounds, for a correct AEAD and a
query-bounded adversary, by one-time INT-CTXT advantages.

The IND-CPA equivalence of a one-time AEAD `E` with `n` keys reads the keys from one table `kT`
at the slot `j` by `at(kT, j)`. The left side answers `enc(j, ad, m)` by `E.enc(at(kT, j), ad, m)`,
the right side by `E.enc(at(kT, j), ad₀, m₀)` for the fixed pair `(ad₀, m₀)`. Both sides are
stateless, and the keyed game of each accepts as the eager sessions of `cpaGame (otScheme E) m₀`,
hence as `aeadCpaL` or `aeadCpaR`, against the relabelled adversary. The bound of the equivalence
is the advantage between them at the relabelled adversary, which `aeadCpaBound_le` bounds by the
real-or-zero CPA advantages of `cpaKeyRed`.

## Main results

* `CtxtQ`, `ctxtOracle`, `ctxtGame` — the single-key INT-CTXT games.
* `CtxtPos`, `ctxtSeal`, `ctxtStage₁`, `ctxtStage₂`, `ctxtOneRed` — the path of the first stage,
  and the reduction to `otctxtAdvantage`.
* `ctxt_le_otctxt` — the single-key bound by `otctxtAdvantage` of `ctxtOneRed`.
* `aeadCtxtL`, `aeadCtxtR`, `aeadCtxt_adv_le` — the multi-key INT-CTXT pair and its bound by a
  hybrid over the keys.
* `aeadCpaL`, `aeadCpaR`, `aeadCpa_adv_le` — the multi-key real-or-zero IND-CPA pair and its
  bound.
* `otScheme`, `otcpa_le_cpa` — the one-time AEAD as a symmetric scheme, and the left-or-right
  one-time advantage bounded by two real-or-zero advantages.
* `otcpaRed.timed`, `otcpaRed.timeBound_timed`, `cpaKeyRed.timed`, `ctxtStage₂.timed` — costed
  forms of the reductions, and the time of `otcpaRed`.
* `CtxtSyms` — a one-time AEAD, its key tables and its logs in a signature.
* `CtxtOp`, `ctxtOne`, `ctxtPkg`, `ctxtPkg_sideB` — the operations, the one-shot game and the
  side packages of `int_ctxt`.
* `ctxtDec`, `ctxtEncA` — the relabelling of queries and answers to those of the eager sessions.
* `accept_ctxtPkg` — the replication of a side accepts as the eager sessions of `ctxtGame`.
* `aeadCtxtEquiv`, `aeadCtxtBound_le` — `int_ctxt` as an equivalence of the library, and its
  bound by one-time INT-CTXT advantages.
* `CpaSyms` — a one-time AEAD, its key tables and the zero pair in a signature.
* `CpaOp`, `cpaSide`, `cpaSide_toPkgOk` — the operation, the sides and their side conditions.
* `accept_cpaSide_left`, `accept_cpaSide_right` — the keyed games of the sides accept as
  `aeadCpaL` and `aeadCpaR` against the relabelled adversary.
* `aeadCpaEquiv`, `aeadCpaBound_le` — `ind_cpa` as an equivalence of the library, and its
  bound by the single-key CPA advantages.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.HPKE.BaseCCA CatCrypt.Experimental.Viaduct.IPDL.CPA
open CatCrypt.Crypto.PRPPRF CatCrypt.Crypto.CryptoVerifLogic
open scoped ENNReal

section Ctxt

variable {Kd AD M CT : Type}

/-- Queries of the one-time INT-CTXT games: encrypt a message, or decrypt a ciphertext. -/
inductive CtxtQ (AD M CT : Type)
  /-- Encrypt `m` under the associated data `ad`. -/
  | enc (ad : AD) (m : M)
  /-- Decrypt `ct` under the associated data `ad`. -/
  | dec (ad : AD) (ct : CT)

/-- An adversary of the one-time INT-CTXT game. -/
abbrev CtxtAdv (AD M CT : Type) := OracleAdv (CtxtQ AD M CT) (Option (CT ⊕ M)) Bool

variable [DecidableEq AD] [DecidableEq CT]

/-- The oracle of the one-time INT-CTXT game with key `kd`, from the sealed triple. The first
encryption seals; later ones are refused. Decryption is real when `ideal` is false; when
`ideal` is true it returns the sealed message on the sealed ciphertext and rejects otherwise. -/
noncomputable def ctxtOracle (E : OTAEAD Kd AD M CT) (ideal : Bool) (kd : Kd)
    (s : Option (AD × M × CT)) : CtxtQ AD M CT → PMF (Option (CT ⊕ M) × Option (AD × M × CT))
  | .enc ad m => match s with
    | none => PMF.pure (some (.inl (E.enc kd ad m)), some (ad, m, E.enc kd ad m))
    | some _ => PMF.pure (none, s)
  | .dec ad ct =>
    if ideal then
      match s with
      | some (a, m, c) =>
        if a = ad ∧ c = ct then PMF.pure (some (.inr m), s) else PMF.pure (none, s)
      | none => PMF.pure (none, s)
    else PMF.pure ((E.dec kd ad ct).map .inr, s)

/-- The second stage of the reduction: a run after the seal of `(ad, m, ct)`. Encryptions are
refused; a decryption of the sealed ciphertext is answered with the sealed message, and any
other decryption is forwarded. -/
def ctxtStage₂ (ad : AD) (m : M) (ct : CT) :
    CtxtAdv AD M CT → OracleAdv (AD × CT) (Option M) Unit
  | .ret _ => .ret ()
  | .rand p k => .rand p fun x => ctxtStage₂ ad m ct (k x)
  | .query (.enc _ _) k => ctxtStage₂ ad m ct (k none)
  | .query (.dec a c) k =>
    if a = ad ∧ c = ct then ctxtStage₂ ad m ct (k (some (.inr m)))
    else .query (a, c) fun r => ctxtStage₂ ad m ct (k (r.map .inr))

omit [DecidableEq AD] [DecidableEq CT] in
variable (AD M CT) in
/-- The paths of an adversary to an encryption query: at a sampling node the sampled value, at a
decryption query its answer, and at an encryption query the end of the path. The type of paths
is in `Type`. -/
def CtxtPos : CtxtAdv AD M CT → Type
  | .ret _ => Empty
  | .rand (β := β) _ k => (x : β) × CtxtPos (k x)
  | .query (.enc _ _) _ => Unit
  | .query (.dec _ _) k => (r : Option M) × CtxtPos (k (r.map .inr))

omit [DecidableEq AD] [DecidableEq CT] in
/-- The associated data and message at the end of a path, and the continuation of the adversary
on the ciphertext. -/
def ctxtSeal : (B : CtxtAdv AD M CT) → CtxtPos AD M CT B → AD × M × (CT → CtxtAdv AD M CT)
  | .ret _, p => p.elim
  | .rand _ k, ⟨x, p⟩ => ctxtSeal (k x) p
  | .query (.enc ad m) k, _ => (ad, m, fun ct => k (some (.inl ct)))
  | .query (.dec _ _) k, ⟨r, p⟩ => ctxtSeal (k (r.map .inr)) p

omit [DecidableEq AD] [DecidableEq CT] in
/-- The first stage of the reduction: a run until the first encryption, decryptions forwarded;
the path reached is passed to the second stage through `w`. An adversary that ends before
encrypting returns the default pair and no path. -/
def ctxtStage₁ [Inhabited AD] [Inhabited M] {T : Type} :
    (B : CtxtAdv AD M CT) → (CtxtPos AD M CT B → T) →
      OracleAdv (AD × CT) (Option M) (AD × M × Option T)
  | .ret _, _ => .ret (default, default, none)
  | .rand p k, w => .rand p fun x => ctxtStage₁ (k x) fun y => w ⟨x, y⟩
  | .query (.enc ad m) _, w => .ret (ad, m, some (w ()))
  | .query (.dec a c) k, w => .query (a, c) fun r => ctxtStage₁ (k (r.map .inr)) fun y => w ⟨r, y⟩

omit [DecidableEq AD] [DecidableEq CT] in
/-- The continuation at the end of a path of a `q`-query adversary asks at most `q` queries. -/
theorem isQueryBound_ctxtSeal (B : CtxtAdv AD M CT) (p : CtxtPos AD M CT B) (ct : CT) :
    ∀ q, B.IsQueryBound q → ((ctxtSeal B p).2.2 ct).IsQueryBound q := by
  induction B with
  | ret _ => exact p.elim
  | rand _ k ih => intro q h; exact ih _ p.2 q (h p.1)
  | query d k ih =>
    intro q h
    cases d with
    | enc ad m =>
      cases q with
      | zero => exact h.elim
      | succ q => exact (h _).mono (Nat.le_succ q)
    | dec a c =>
      cases q with
      | zero => exact h.elim
      | succ q => exact (ih _ p.2 q (h _)).mono (Nat.le_succ q)

omit [DecidableEq AD] [DecidableEq CT] in
/-- The first stage of a `q`-query adversary asks at most `q` queries. -/
theorem isQueryBound_ctxtStage₁ [Inhabited AD] [Inhabited M] {T : Type} (B : CtxtAdv AD M CT) :
    ∀ (w : CtxtPos AD M CT B → T) (q : ℕ), B.IsQueryBound q →
      (ctxtStage₁ B w).IsQueryBound q := by
  induction B with
  | ret _ => intro _ _ _; trivial
  | rand _ k ih => intro w q h; exact fun x => ih x _ q (h x)
  | query d k ih =>
    intro w q h
    cases d with
    | enc ad m => trivial
    | dec a c =>
      cases q with
      | zero => exact h.elim
      | succ q => exact fun r => ih _ _ q (h _)

/-- The second stage of a `q`-query adversary asks at most `q` queries. -/
theorem isQueryBound_ctxtStage₂ (ad : AD) (m : M) (ct : CT) (B : CtxtAdv AD M CT) :
    ∀ q, B.IsQueryBound q → (ctxtStage₂ ad m ct B).IsQueryBound q := by
  induction B with
  | ret _ => intro _ _; trivial
  | rand _ k ih => intro q h; exact fun x => ih x q (h x)
  | query d k ih =>
    intro q h
    cases d with
    | enc a m' =>
      cases q with
      | zero => exact h.elim
      | succ q => exact (ih _ q (h _)).mono (Nat.le_succ q)
    | dec a c =>
      cases q with
      | zero => exact h.elim
      | succ q =>
        simp only [ctxtStage₂]
        split_ifs
        · exact (ih _ q (h _)).mono (Nat.le_succ q)
        · exact fun r => ih _ q (h _)

/-- **The reduction to one-time INT-CTXT.** The first stage runs `B` until its first encryption,
forwarding decryptions; the path reached is the state of the adversary of core. The second
stage continues `B` from the path, with the sealed triple in hand. -/
def ctxtOneRed [Inhabited AD] [Inhabited M] (q : ℕ) (B : CtxtAdv AD M CT)
    (hB : B.IsQueryBound q) : OTCTXTAdversary AD M CT q where
  St := Option (CtxtPos AD M CT B)
  choose := ctxtStage₁ B id
  guess := fun st ct => match st with
    | none => .ret ()
    | some p => ctxtStage₂ (ctxtSeal B p).1 (ctxtSeal B p).2.1 ct ((ctxtSeal B p).2.2 ct)
  isQueryBound₁ := isQueryBound_ctxtStage₁ B id q hB
  isQueryBound₂ := fun st ct => by
    rcases st with _ | p
    · trivial
    · exact isQueryBound_ctxtStage₂ _ _ _ _ _ (isQueryBound_ctxtSeal B p ct q hB)

/-- A run of the oracle of the one-time experiment from a set flag keeps the flag. -/
theorem run_otDecOracle_flag {α : Type} (E : OTAEAD Kd AD M CT) (kd : Kd)
    (chal : Option (AD × CT)) (A : OracleAdv (AD × CT) (Option M) α) :
    (OracleAdv.run (otDecOracle E kd chal) A true).map Prod.snd = PMF.pure true := by
  induction A with
  | ret a => simp [PMF.pure_map]
  | rand p k ih => simp only [OracleAdv.run_rand, PMF.map_bind, ih, PMF.bind_const]
  | query d k ih =>
    simp only [OracleAdv.run_query, otDecOracle, Bool.true_or]
    split_ifs <;> simp only [PMF.pure_bind, ih]

variable (E : OTAEAD Kd AD M CT)

/-- The probability that `B` outputs `true` against the oracle with key `kd` from `s`. -/
noncomputable def ctxtAcc (ideal : Bool) (kd : Kd) (B : CtxtAdv AD M CT)
    (s : Option (AD × M × CT)) : ℝ≥0∞ :=
  (OracleAdv.run (ctxtOracle E ideal kd) B s).map Prod.fst true

/-- After the seal of `(ad, m, ct)`, with `ct` the encryption of `m`, two runs with ideal flags
of opposite values accept with probabilities differing by at most the probability that the
second stage forges. -/
theorem ctxtAcc_stage₂_le (hc : ∀ kd ad m, E.dec kd ad (E.enc kd ad m) = some m) (kd : Kd)
    (ad : AD) (m : M) (ct : CT) (hct : ct = E.enc kd ad m) (b : Bool) (B : CtxtAdv AD M CT) :
    ∀ fl, ctxtAcc E b kd B (some (ad, m, ct)) ≤ ctxtAcc E (!b) kd B (some (ad, m, ct)) +
      ((OracleAdv.run (otDecOracle E kd (some (ad, ct))) (ctxtStage₂ ad m ct B) fl).map
        Prod.snd) true := by
  have hle1 : ∀ c s, ctxtAcc E b kd c s ≤ 1 := fun _ _ => PMF.coe_le_one _ _
  induction B with
  | ret r => intro fl; simp [ctxtAcc]
  | rand p k ih =>
    intro fl
    simp only [ctxtAcc, ctxtStage₂, OracleAdv.run_rand, PMF.map_bind, PMF.bind_apply] at ih ⊢
    rw [← tsum_add]
    refine tsum_le_tsum fun x => ?_
    rw [← mul_add]
    gcongr
    exact ih x fl
  | query d k ih =>
    intro fl
    cases d with
    | enc a m' =>
      simp only [ctxtAcc, ctxtStage₂, OracleAdv.run_query, ctxtOracle, PMF.pure_bind]
      exact ih none fl
    | dec a c =>
      by_cases hd : a = ad ∧ c = ct
      · obtain ⟨rfl, rfl⟩ := hd
        have hans : ∀ i : Bool, ctxtAcc E i kd (.query (.dec a c) k) (some (a, m, c)) =
            ctxtAcc E i kd (k (some (.inr m))) (some (a, m, c)) := by
          intro i
          cases i <;> simp [ctxtAcc, OracleAdv.run_query, ctxtOracle, hct, hc]
        rw [hans, hans]
        simp only [ctxtStage₂, and_self, ↓reduceIte]
        exact ih _ fl
      · have hne : ((ad, ct) : AD × CT) ≠ (a, c) := fun h =>
          hd ⟨(Prod.ext_iff.1 h).1.symm, (Prod.ext_iff.1 h).2.symm⟩
        have hd' : ¬ (ad = a ∧ ct = c) := fun h => hne (Prod.ext h.1 h.2)
        have hans : ∀ i : Bool, ctxtAcc E i kd (.query (.dec a c) k) (some (ad, m, ct)) =
            ctxtAcc E i kd (k (if i then none else (E.dec kd a c).map .inr))
              (some (ad, m, ct)) := by
          intro i
          cases i <;> simp [ctxtAcc, OracleAdv.run_query, ctxtOracle, hd']
        have hotd : OracleAdv.run (otDecOracle E kd (some (ad, ct)))
            (ctxtStage₂ ad m ct (.query (.dec a c) k)) fl =
            OracleAdv.run (otDecOracle E kd (some (ad, ct)))
              (ctxtStage₂ ad m ct (k ((E.dec kd a c).map .inr)))
              (fl || (E.dec kd a c).isSome) := by
          simp [ctxtStage₂, hd, OracleAdv.run_query, otDecOracle, hne]
        rw [hans, hans, hotd]
        cases hr : E.dec kd a c with
        | none =>
          simp only [Option.map_none, ite_self, Option.isSome_none, Bool.or_false]
          exact ih none fl
        | some m' =>
          simp only [Option.isSome_some, Bool.or_true, Option.map_some]
          rw [run_otDecOracle_flag]
          simp only [PMF.pure_apply, ↓reduceIte]
          exact (hle1 _ _).trans le_add_self

/-- From the set flag, the first stage followed by any continuation keeps the flag. -/
theorem bind_otDecOracle_flag {α β : Type} (kd : Kd) (chal₁ : Option (AD × CT))
    (A : OracleAdv (AD × CT) (Option M) α) (c : α → Option (AD × CT))
    (post : α → OracleAdv (AD × CT) (Option M) β) :
    ((OracleAdv.run (otDecOracle E kd chal₁) A true).bind fun x =>
      (OracleAdv.run (otDecOracle E kd (c x.1)) (post x.1) x.2).map Prod.snd) =
      PMF.pure true := by
  have hsupp := OracleAdv.run_support_inv (otDecOracle E kd chal₁) (fun fl => fl = true)
    (fun fl d x hfl hx => by
      subst hfl
      simp only [otDecOracle, Bool.true_or] at hx
      split_ifs at hx <;> (rw [PMF.mem_support_pure_iff] at hx; subst hx; rfl)) A true rfl
  rw [PMF.bind_congr_support _ _ (fun _ => PMF.pure true) fun x hx => by
    rw [hsupp x hx]; exact run_otDecOracle_flag E kd _ _]
  exact PMF.bind_const _ _

/-- Before the seal, two runs with ideal flags of opposite values accept with probabilities
differing by at most the probability that the first stage or its continuation forges. -/
theorem ctxtAcc_stage₁_le [Inhabited AD] [Inhabited M] {T : Type}
    (hc : ∀ kd ad m, E.dec kd ad (E.enc kd ad m) = some m) (kd : Kd) (b : Bool)
    (g : Option T → CT → OracleAdv (AD × CT) (Option M) Unit) (B : CtxtAdv AD M CT) :
    ∀ (w : CtxtPos AD M CT B → T), (∀ y ct, g (some (w y)) ct =
        ctxtStage₂ (ctxtSeal B y).1 (ctxtSeal B y).2.1 ct ((ctxtSeal B y).2.2 ct)) → ∀ fl,
      ctxtAcc E b kd B none ≤ ctxtAcc E (!b) kd B none +
        ((OracleAdv.run (otDecOracle E kd none) (ctxtStage₁ B w) fl).bind fun x =>
          (OracleAdv.run (otDecOracle E kd (some (x.1.1, E.enc kd x.1.1 x.1.2.1)))
            (g x.1.2.2 (E.enc kd x.1.1 x.1.2.1)) x.2).map Prod.snd) true := by
  have hle1 : ∀ c s, ctxtAcc E b kd c s ≤ 1 := fun _ _ => PMF.coe_le_one _ _
  induction B with
  | ret r => intro _ _ fl; simp [ctxtAcc]
  | rand p k ih =>
    intro w hg fl
    simp only [ctxtAcc, ctxtStage₁, OracleAdv.run_rand, PMF.map_bind, PMF.bind_bind,
      PMF.bind_apply] at ih ⊢
    rw [← tsum_add]
    refine tsum_le_tsum fun x => ?_
    rw [← mul_add]
    gcongr
    exact ih x (fun y => w ⟨x, y⟩) (fun y ct => hg ⟨x, y⟩ ct) fl
  | query d k ih =>
    intro w hg fl
    cases d with
    | enc ad m =>
      have hacc : ∀ i : Bool, ctxtAcc E i kd (.query (.enc ad m) k) none =
          ctxtAcc E i kd (k (some (.inl (E.enc kd ad m)))) (some (ad, m, E.enc kd ad m)) := by
        intro i
        simp [ctxtAcc, OracleAdv.run_query, ctxtOracle]
      rw [hacc, hacc]
      simp only [ctxtStage₁, OracleAdv.run_ret, PMF.pure_bind]
      rw [hg () (E.enc kd ad m)]
      exact ctxtAcc_stage₂_le E hc kd ad m _ rfl b _ fl
    | dec a c =>
      have hans : ∀ i : Bool, ctxtAcc E i kd (.query (.dec a c) k) none =
          ctxtAcc E i kd (k (if i then none else (E.dec kd a c).map .inr)) none := by
        intro i
        cases i <;> simp [ctxtAcc, OracleAdv.run_query, ctxtOracle]
      rw [hans, hans]
      simp only [ctxtStage₁, OracleAdv.run_query, otDecOracle, PMF.pure_bind, reduceCtorEq,
        ↓reduceIte]
      cases hr : E.dec kd a c with
      | none =>
        simp only [Option.map_none, ite_self, Option.isSome_none, Bool.or_false]
        exact ih none (fun y => w ⟨none, y⟩) (fun y ct => hg ⟨none, y⟩ ct) fl
      | some m' =>
        simp only [Option.isSome_some, Bool.or_true, Option.map_some]
        rw [bind_otDecOracle_flag (α := AD × M × Option T) (β := Unit) E kd none _
          (fun a => some (a.1, E.enc kd a.1 a.2.1)) (fun a => g a.2.2 (E.enc kd a.1 a.2.1))]
        simp only [PMF.pure_apply, ↓reduceIte]
        exact (hle1 _ _).trans le_add_self

variable [Fintype Kd] [Nonempty Kd]

/-- The one-time INT-CTXT game: real decryption when `ideal` is false, and decryption that
accepts only the sealed ciphertext when `ideal` is true. -/
noncomputable def ctxtGame (ideal : Bool) :
    KeyedGame (CtxtQ AD M CT) (Option (CT ⊕ M)) where
  Key := Kd
  State := Option (AD × M × CT)
  keyDist := PMF.uniformFintype Kd
  oracle := ctxtOracle E ideal
  init := none

/-- **Single-key INT-CTXT.** For a correct AEAD and a `q`-query adversary `B`, the advantage
between the real and ideal decryption games is at most the one-time INT-CTXT advantage of the
reduction `ctxtOneRed q B hB`. -/
theorem ctxt_le_otctxt [Inhabited AD] [Inhabited M]
    (hc : ∀ kd ad m, E.dec kd ad (E.enc kd ad m) = some m) (q : ℕ) (B : CtxtAdv AD M CT)
    (hB : B.IsQueryBound q) :
    KeyedGame.advantage (ctxtGame E false) (ctxtGame E true) B ≤
      otctxtAdvantage E (ctxtOneRed q B hB) := by
  have hac : ∀ i, (ctxtGame E i).accept B =
      ∑' kd, PMF.uniformFintype Kd kd * ctxtAcc E i kd B none := fun i => by
    simp [KeyedGame.accept, ctxtGame, ctxtAcc, PMF.bind_apply]
  have hadv : otctxtAdvantage E (ctxtOneRed q B hB) = ∑' kd, PMF.uniformFintype Kd kd *
      ((OracleAdv.run (otDecOracle E kd none) (ctxtStage₁ B id) false).bind fun x =>
        (OracleAdv.run (otDecOracle E kd (some (x.1.1, E.enc kd x.1.1 x.1.2.1)))
          ((ctxtOneRed q B hB).guess x.1.2.2 (E.enc kd x.1.1 x.1.2.1)) x.2).map Prod.snd) true := by
    simp [otctxtAdvantage, otctxtGame, prTrue_liftPMF, ctxtOneRed, PMF.bind_apply]
  have hle : ∀ i, (ctxtGame E i).accept B ≤ (ctxtGame E (!i)).accept B +
      otctxtAdvantage E (ctxtOneRed q B hB) := by
    intro i
    rw [hac, hac, hadv, ← tsum_add]
    refine tsum_le_tsum fun kd => ?_
    rw [← mul_add]
    gcongr
    exact ctxtAcc_stage₁_le E hc kd i (ctxtOneRed q B hB).guess B id (fun _ _ => rfl) false
  exact max_le (tsub_le_iff_left.2 (hle false)) (tsub_le_iff_left.2 (hle true))

end Ctxt

/-! ## The multi-key pairs -/

section MultiCtxt

variable {Kd AD M CT : Type} [DecidableEq AD] [DecidableEq CT] [Fintype Kd] [Nonempty Kd]
  [Inhabited AD] [Inhabited M] (E : OTAEAD Kd AD M CT)

/-- The left game of multi-key INT-CTXT: `n` keys, real decryption. -/
noncomputable def aeadCtxtL (n : ℕ) : KeyedGame (Fin n × CtxtQ AD M CT) (Option (CT ⊕ M)) :=
  instL (ctxtGame E false) (ctxtGame E true) n

/-- The right game of multi-key INT-CTXT: `n` keys, decryption accepting only sealed
ciphertexts. -/
noncomputable def aeadCtxtR (n : ℕ) : KeyedGame (Fin n × CtxtQ AD M CT) (Option (CT ⊕ M)) :=
  instR (ctxtGame E false) (ctxtGame E true) n

/-- The reduction to one-time INT-CTXT at the key `j`: the session reduction of the adversary at
`j`, then the reduction of `ctxt_le_otctxt`. -/
noncomputable def ctxtKeyRed (q j : ℕ) {n : ℕ}
    (B : OracleAdv (Fin n × CtxtQ AD M CT) (Option (CT ⊕ M)) Bool) (hB : B.IsQueryBound q) :
    OTCTXTAdversary AD M CT q :=
  ctxtOneRed q (KeyedGame.sessReduction (ctxtGame E false) (ctxtGame E true) j (embedQ B))
    (isQueryBound_sessReduction _ _ j (isQueryBound_embedQ hB))

/-- **Multi-key INT-CTXT.** For a correct AEAD and a `q`-query adversary `B`, the advantage
between the multi-key real and ideal games is at most the sum over the keys of the one-time
INT-CTXT advantages of `ctxtKeyRed`. -/
theorem aeadCtxt_adv_le (hc : ∀ kd ad m, E.dec kd ad (E.enc kd ad m) = some m) (q n : ℕ)
    (B : OracleAdv (Fin n × CtxtQ AD M CT) (Option (CT ⊕ M)) Bool) (hB : B.IsQueryBound q) :
    KeyedGame.advantage (aeadCtxtL E n) (aeadCtxtR E n) B ≤
      ∑ j ∈ Finset.range n, otctxtAdvantage E (ctxtKeyRed E q j B hB) :=
  (advantage_inst_le _ _ n B).trans
    (Finset.sum_le_sum fun _ _ => ctxt_le_otctxt E hc q _ _)

end MultiCtxt

section MultiCpa

variable {K M C Rc : Type} [Fintype Rc] [Nonempty Rc] (E : SymScheme K M C Rc) (m₀ : M)

/-- The left game of multi-key real-or-zero IND-CPA: `n` keys, real encryptions. -/
noncomputable def aeadCpaL (n : ℕ) : KeyedGame (Fin n × M) C :=
  instL (cpaGame E m₀ true) (cpaGame E m₀ false) n

/-- The right game of multi-key real-or-zero IND-CPA: `n` keys, encryptions of `m₀`. -/
noncomputable def aeadCpaR (n : ℕ) : KeyedGame (Fin n × M) C :=
  instR (cpaGame E m₀ true) (cpaGame E m₀ false) n

/-- The reduction to `cpaAdvantage` at the key `j`. -/
noncomputable def cpaKeyRed (j : ℕ) {n : ℕ} (B : OracleAdv (Fin n × M) C Bool) :
    OracleAdv M C Bool :=
  KeyedGame.sessReduction (cpaGame E m₀ true) (cpaGame E m₀ false) j (embedQ B)

/-- **Multi-key real-or-zero IND-CPA.** The advantage of `B` is at most the sum over the keys of
the real-or-zero CPA advantages of `cpaKeyRed`. -/
theorem aeadCpa_adv_le (n : ℕ) (B : OracleAdv (Fin n × M) C Bool) :
    KeyedGame.advantage (aeadCpaL E m₀ n) (aeadCpaR E m₀ n) B ≤
      ∑ j ∈ Finset.range n, cpaAdvantage E m₀ (cpaKeyRed E m₀ j B) :=
  advantage_inst_le _ _ n B

end MultiCpa

/-! ## Real-or-zero and left-or-right -/

section Otcpa

variable {Kd AD M CT : Type} [Fintype Kd] [Nonempty Kd]

/-- The one-time AEAD as a symmetric scheme on pairs of associated data and a message; the
real-or-zero CPA game does not use decryption. -/
noncomputable def otScheme (E : OTAEAD Kd AD M CT) : SymScheme Kd (AD × M) CT Unit where
  keygen := PMF.uniformFintype Kd
  enc k m _ := E.enc k m.1 m.2
  dec _ _ := none

/-- The reduction from one-time left-or-right IND-CPA to real-or-zero CPA: run the first stage,
ask the encryption of the message selected by `b`, run the second stage on the answer. -/
noncomputable def otcpaRed (A : OTCPAAdversary AD M CT) (b : Bool) :
    OracleAdv (AD × M) CT Bool :=
  .rand A.choose fun x => .query (x.2.2.1, if b then x.1 else x.2.1) fun c =>
    .rand (A.guess x.2.2.2 c) .ret

variable (E : OTAEAD Kd AD M CT) (m₀ : AD × M)

/-- The uniform draw on the unit coins of `otScheme` is deterministic. -/
theorem otScheme_encDist (k : Kd) (m : AD × M) :
    (otScheme E).encDist k m = PMF.pure (E.enc k m.1 m.2) := by
  have hu : PMF.uniformFintype Unit = PMF.pure () :=
    PMF.ext fun x => by cases x; simp [PMF.uniformFintype_apply, PMF.pure_apply]
  simp only [SymScheme.encDist, hu, PMF.pure_map, otScheme]

/-- Against real encryption, the reduction accepts as the left-or-right game at `b`. -/
theorem accept_cpaReal_otcpaRed (A : OTCPAAdversary AD M CT) (b : Bool) :
    (cpaGame (otScheme E) m₀ true).accept (otcpaRed A b) = otcpaGame E A b true := by
  simp only [KeyedGame.accept, cpaGame, otcpaRed, otcpaGame, otScheme_encDist, ↓reduceIte,
    OracleAdv.run_rand, OracleAdv.run_query, OracleAdv.run_ret, PMF.pure_map, PMF.pure_bind,
    PMF.map_bind, PMF.bind_pure]
  rfl

/-- Against encryptions of `m₀`, the acceptance of the reduction does not depend on `b`. -/
theorem accept_cpaZero_otcpaRed (A : OTCPAAdversary AD M CT) (b : Bool) :
    (cpaGame (otScheme E) m₀ false).accept (otcpaRed A b) =
      ((PMF.uniformFintype Kd).bind fun kd => A.choose.bind fun x =>
        A.guess x.2.2.2 (E.enc kd m₀.1 m₀.2)) true := by
  simp only [KeyedGame.accept, cpaGame, otcpaRed, otScheme_encDist, Bool.false_eq_true,
    ↓reduceIte, OracleAdv.run_rand, OracleAdv.run_query, OracleAdv.run_ret, PMF.pure_map,
    PMF.pure_bind, PMF.map_bind, PMF.bind_pure]
  rfl

/-- **One-time left-or-right IND-CPA from real-or-zero CPA.** The one-time left-or-right
advantage of `A` is at most the sum of two real-or-zero CPA advantages of `otcpaRed`, one for
each message of the left-or-right challenge. -/
theorem otcpa_le_cpa (A : OTCPAAdversary AD M CT) :
    otcpaAdvantage E A ≤ cpaAdvantage (otScheme E) m₀ (otcpaRed A true) +
      cpaAdvantage (otScheme E) m₀ (otcpaRed A false) := by
  have hA : otcpaAdvantage E A = absDiff (otcpaGame E A true true) (otcpaGame E A false true) := by
    simp only [otcpaAdvantage, Advantage, prTrue_liftPMF]
    rfl
  have hC : ∀ b, cpaAdvantage (otScheme E) m₀ (otcpaRed A b) =
      absDiff (otcpaGame E A b true) (((PMF.uniformFintype Kd).bind fun kd => A.choose.bind fun x =>
        A.guess x.2.2.2 (E.enc kd m₀.1 m₀.2)) true) := fun b => by
    simp only [cpaAdvantage, KeyedGame.advantage, accept_cpaReal_otcpaRed,
      accept_cpaZero_otcpaRed]
  rw [hA, hC, hC, absDiff_comm (otcpaGame E A false true)]
  exact absDiff_triangle _ _ _

end Otcpa

/-! ## Running time -/

derive_timed otcpaRed
derive_time_bound otcpaRed
derive_timed cpaKeyRed
derive_timed ctxtStage₂

end CatCrypt.GameLang.Lib

namespace CatCrypt.GameLang.Lib

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.CryptoVerifLogic.Deep
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.HPKE.BaseCCA
open scoped ENNReal

section Shallow

variable {Kd AD M CT : Type} [DecidableEq AD] [DecidableEq CT]

/-- The answer of the ideal decryption of `(ad, ct)` from the sealed triple `s`: the sealed
message on the sealed associated data and ciphertext, `none` otherwise. -/
def ctxtLookup (s : Option (AD × M × CT)) (ad : AD) (ct : CT) : Option (CT ⊕ M) :=
  match s with
  | some (a, m, c) => if a = ad ∧ c = ct then some (.inr m) else none
  | none => none

/-- The answer of the one-time INT-CTXT oracle with key `kd` and sealed triple `s`. -/
def ctxtAns (E : OTAEAD Kd AD M CT) (ideal : Bool) (kd : Kd) (s : Option (AD × M × CT)) :
    CtxtQ AD M CT → Option (CT ⊕ M)
  | .enc ad m => match s with
    | none => some (.inl (E.enc kd ad m))
    | some _ => none
  | .dec ad ct => if ideal then ctxtLookup s ad ct else (E.dec kd ad ct).map .inr

/-- The sealed triple after a query of the one-time INT-CTXT oracle with key `kd`. -/
def ctxtNext (E : OTAEAD Kd AD M CT) (kd : Kd) (s : Option (AD × M × CT)) :
    CtxtQ AD M CT → Option (AD × M × CT)
  | .enc ad m => match s with
    | none => some (ad, m, E.enc kd ad m)
    | some _ => s
  | .dec _ _ => s

/-- The one-time INT-CTXT oracle is the point mass at `ctxtAns` and `ctxtNext`. -/
theorem ctxtOracle_eq (E : OTAEAD Kd AD M CT) (ideal : Bool) (kd : Kd)
    (s : Option (AD × M × CT)) (q : CtxtQ AD M CT) :
    ctxtOracle E ideal kd s q = PMF.pure (ctxtAns E ideal kd s q, ctxtNext E kd s q) := by
  cases q <;> rcases s with _ | ⟨a, m, c⟩ <;> cases ideal <;>
    simp only [ctxtOracle, ctxtAns, ctxtNext, ctxtLookup] <;> split_ifs <;> rfl

end Shallow

/-! ## `int_ctxt` in a signature -/

/-- **A one-time AEAD `E` with tables of `n` keys and logs of seals, in the signature `S`.** Type
codes of key tables, logs, slots, associated data, messages, ciphertexts and answers; the
decodings of key tables, logs, slots, associated data, messages and ciphertexts, and the
encodings of keys, ciphertexts and answers; the function symbols `at(kT, j)`, `enc(k, ad, m)`,
`dec(k, ad, ct)`, `used(l, j)`, `seal(l, j, ad, m, ct)`, `lookup(l, j, ad, ct)`, the answers
`none` and `sealed(ct)`, and the empty log, with their interpretations. Key tables are drawn
uniformly, and the Boolean values are distinct. -/
structure CtxtSyms (S : CvSig) {Kd AD M CT : Type} [Fintype Kd] [Nonempty Kd] [DecidableEq AD]
    [DecidableEq CT] (E : OTAEAD Kd AD M CT) (n : ℕ) where
  /-- The type of key tables. -/
  tabTy : S.Ty
  /-- The type of logs. -/
  logTy : S.Ty
  /-- The type of slots. -/
  slotTy : S.Ty
  /-- The type of associated data. -/
  adTy : S.Ty
  /-- The type of messages. -/
  mTy : S.Ty
  /-- The type of ciphertexts. -/
  ctTy : S.Ty
  /-- The type of answers. -/
  ansTy : S.Ty
  /-- The key table of a value. -/
  tabOf : Val S → Fin n → Kd
  /-- The log of a value. -/
  logOf : Val S → Fin n → Option (AD × M × CT)
  /-- The slot of a value. -/
  slotOf : Val S → Fin n
  /-- The associated data of a value. -/
  adOf : Val S → AD
  /-- The message of a value. -/
  mOf : Val S → M
  /-- The ciphertext of a value. -/
  ctOf : Val S → CT
  /-- The encoding of keys. -/
  kdVal : Kd → Val S
  /-- The encoding of ciphertexts. -/
  ctVal : CT → Val S
  /-- The encoding of answers. -/
  ansVal : Option (CT ⊕ M) → Val S
  /-- Key tables are drawn uniformly. -/
  dist_tab :
    (S.dist tabTy).map (fun v => tabOf ⟨tabTy, v⟩) = PMF.uniformFintype (Fin n → Kd)
  /-- The Boolean values are distinct. -/
  bool_ne : S.boolVal false ≠ S.boolVal true
  /-- The key of a table at a slot. -/
  atFn : S.Fn
  /-- The encryption. -/
  encFn : S.Fn
  /-- The real decryption, as an answer. -/
  decFn : S.Fn
  /-- Whether a log has an entry at a slot. -/
  usedFn : S.Fn
  /-- The log with a sealed triple entered at a slot. -/
  sealFn : S.Fn
  /-- The ideal decryption from the entry of a log at a slot, as an answer. -/
  lookupFn : S.Fn
  /-- The refusal. -/
  noneFn : S.Fn
  /-- The answer of a seal. -/
  sealedFn : S.Fn
  /-- The empty log. -/
  emptyFn : S.Fn
  /-- `at(kT, j)` is the key of the table of `kT` at the slot of `j`. -/
  interp_at : ∀ v j, S.interp atFn [v, j] = kdVal (tabOf v (slotOf j))
  /-- `enc(k, ad, m)` is the encryption under `k`. -/
  interp_enc : ∀ k a m, S.interp encFn [kdVal k, a, m] = ctVal (E.enc k (adOf a) (mOf m))
  /-- `dec(k, ad, ct)` is the real decryption under `k`. -/
  interp_dec : ∀ k a c,
    S.interp decFn [kdVal k, a, c] = ansVal ((E.dec k (adOf a) (ctOf c)).map .inr)
  /-- `used(l, j)` is whether the log of `l` has an entry at the slot of `j`. -/
  interp_used : ∀ l j, S.interp usedFn [l, j] = S.boolVal (logOf l (slotOf j)).isSome
  /-- `seal(l, j, ad, m, ct)` enters the triple at the slot of `j`. -/
  interp_seal : ∀ l j a m c, logOf (S.interp sealFn [l, j, a, m, c]) =
    Function.update (logOf l) (slotOf j) (some (adOf a, mOf m, ctOf c))
  /-- `lookup(l, j, ad, ct)` is the ideal decryption from the entry at the slot of `j`. -/
  interp_lookup : ∀ l j a c,
    S.interp lookupFn [l, j, a, c] = ansVal (ctxtLookup (logOf l (slotOf j)) (adOf a) (ctOf c))
  /-- `none` is the refusal. -/
  interp_none : S.interp noneFn [] = ansVal none
  /-- `sealed(ct)` is the answer of a seal. -/
  interp_sealed : ∀ c, S.interp sealedFn [c] = ansVal (some (.inl (ctOf c)))
  /-- The ciphertext of an encoded ciphertext. -/
  ctOf_ctVal : ∀ c, ctOf (ctVal c) = c
  /-- The empty log has no entry. -/
  logOf_empty : logOf (S.interp emptyFn []) = fun _ => none

/-- The operations of `int_ctxt`: the seal and the decryption at a slot. -/
inductive CtxtOp
  /-- `enc(j, ad, m)`. -/
  | enc
  /-- `dec(j, ad, ct)`. -/
  | dec
  deriving DecidableEq

/-- All operations of `int_ctxt`. -/
def ctxtOps : List CtxtOp := [.enc, .dec]

/-- Every operation of `int_ctxt` is in `ctxtOps`. -/
theorem mem_ctxtOps (o : CtxtOp) : o ∈ ctxtOps := by
  cases o <;> simp [ctxtOps]

/-- The argument variables of the operations of `int_ctxt`, distinct across operations. -/
def ctxtVars : CtxtOp → List Var
  | .enc => [1, 2, 3]
  | .dec => [4, 5, 6]

/-- The argument variables of two distinct operations are disjoint. -/
theorem ctxtVars_disjoint {o o' : CtxtOp} (h : o ≠ o') {b : Var} (hb : b ∈ ctxtVars o) :
    b ∉ ctxtVars o' := by
  cases o <;> cases o' <;> simp_all [ctxtVars] <;> grind

variable {S : CvSig} {Kd AD M CT : Type} [Fintype Kd] [Nonempty Kd] [DecidableEq AD]
  [DecidableEq CT] {E : OTAEAD Kd AD M CT} {n : ℕ} (Y : CtxtSyms S E n) (vk : Var) (cl : CellId)

/-- The argument types of the operations of `int_ctxt`. -/
def ctxtArgTy : CtxtOp → List S.Ty
  | .enc => [Y.slotTy, Y.adTy, Y.mTy]
  | .dec => [Y.slotTy, Y.adTy, Y.ctTy]

/-- The argument declarations of an operation of `int_ctxt`. -/
def ctxtArgs (o : CtxtOp) : List (Var × S.Ty) := (ctxtVars o).zip (ctxtArgTy Y o)

/-- The argument variable `a` read at the call index. -/
def ctxtArg (a : Var) : Exp S := .var a [.idx 0]

/-- The term `at(vk, j)` of the key at the slot argument `j`. -/
def ctxtKeyAt (j : Var) : Exp S := .app Y.atFn [.var vk [], ctxtArg j]

/-- The term `enc(at(vk, j), ad, m)` of the seal at the arguments `1`, `2`, `3`. -/
def ctxtSealCt : Exp S := .app Y.encFn [ctxtKeyAt Y vk 1, ctxtArg 2, ctxtArg 3]

/-- **The bodies of `int_ctxt`.** `enc(j, ad, m)` returns `none` when the log of the cell `cl` has
an entry at `j`, and otherwise enters `(ad, m, enc(at(vk, j), ad, m))` at `j` and returns that
ciphertext; `dec(j, ad, ct)` returns `dec(at(vk, j), ad, ct)` on the left side and
`lookup(cell cl, j, ad, ct)` on the right side (`ideal`). -/
def ctxtBody (ideal : Bool) : CtxtOp → Body S (ImpSig.empty S)
  | .enc => .ite (.app Y.usedFn [.cell cl, ctxtArg 1]) (.ret [.app Y.noneFn []] 0)
      (.setCell cl (.app Y.sealFn [.cell cl, ctxtArg 1, ctxtArg 2, ctxtArg 3, ctxtSealCt Y vk])
        (.ret [.app Y.sealedFn [ctxtSealCt Y vk]] 0))
  | .dec => if ideal then .ret [.app Y.lookupFn [.cell cl, ctxtArg 4, ctxtArg 5, ctxtArg 6]] 0
      else .ret [.app Y.decFn [ctxtKeyAt Y vk 4, ctxtArg 5, ctxtArg 6]] 0

/-- The one-shot oracle set of `int_ctxt` over the operations `ops`: a declaration per
operation. -/
def ctxtOSet1 (ideal : Bool) :
    List CtxtOp → OSet S (ImpSig.empty S) (slotIface S CtxtOp fun _ => 1)
  | [] => .nil
  | o :: os => .par (.decl o (ctxtArgs Y o) (ctxtBody Y vk cl ideal o)) (ctxtOSet1 ideal os)

/-- The oracle set of `int_ctxt` over the operations `ops`: each a declaration under the
replication `0` bounded by the parameter `nq o`, the replication of `ctxtOSet1`. -/
def ctxtOset (ideal : Bool) (nq : CtxtOp → ParamId) (q : CtxtOp → ℕ) (ops : List CtxtOp) :
    OSet S (ImpSig.empty S) (slotIface S CtxtOp q) :=
  (ctxtOSet1 Y vk cl ideal ops).reuse q 0 nq

/-- Unfolding lemma of `ctxtOset`: the oracle set of no operation. -/
theorem ctxtOset_nil (ideal : Bool) (nq : CtxtOp → ParamId) (q : CtxtOp → ℕ) :
    ctxtOset Y vk cl ideal nq q [] = .nil := rfl

/-- Unfolding lemma of `ctxtOset`: the oracle set of an operation followed by `os`. -/
theorem ctxtOset_cons (ideal : Bool) (nq : CtxtOp → ParamId) (q : CtxtOp → ℕ) (o : CtxtOp)
    (os : List CtxtOp) : ctxtOset Y vk cl ideal nq q (o :: os) =
      .par (.repl 0 (nq o) (.decl o (ctxtArgs Y o) (ctxtBody Y vk cl ideal o)))
        (ctxtOset Y vk cl ideal nq q os) := rfl

/-- The key of `int_ctxt`: the key table `vk`. -/
abbrev ctxtInit : List (Var × S.Ty) := [(vk, Y.tabTy)]

/-- **The one-shot game of `int_ctxt`.** The key `ctxtInit`, the cell `cl` of the log, initially
empty, and the one-shot oracle set `ctxtOSet1` over both operations. -/
def ctxtOne (ideal : Bool) : Game S (slotIface S CtxtOp fun _ => 1) where
  init := ctxtInit Y vk
  cells := [(cl, Y.logTy, .app Y.emptyFn [])]
  oracles := ctxtOSet1 Y vk cl ideal ctxtOps
  sites := []

/-- **The side packages of `int_ctxt`**: the replication of the one-shot game `ctxtOne`. -/
def ctxtPkg (ideal : Bool) (nq : CtxtOp → ParamId) (q : CtxtOp → ℕ) :
    Game S (slotIface S CtxtOp q) :=
  (ctxtOne Y vk cl ideal).reuse q 0 nq

/-- Unfolding lemma of `ctxtPkg`: the key of the package of `int_ctxt`. -/
@[simp] theorem ctxtPkg_init (ideal : Bool) (nq : CtxtOp → ParamId) (q : CtxtOp → ℕ) :
    (ctxtPkg Y vk cl ideal nq q).init = ctxtInit Y vk := rfl

/-- Unfolding lemma of `ctxtPkg`: the cell of the log of the package of `int_ctxt`. -/
@[simp] theorem ctxtPkg_cells (ideal : Bool) (nq : CtxtOp → ParamId) (q : CtxtOp → ℕ) :
    (ctxtPkg Y vk cl ideal nq q).cells = [(cl, Y.logTy, .app Y.emptyFn [])] := rfl

/-- Unfolding lemma of `ctxtPkg`: the oracle set of the package of `int_ctxt`. -/
@[simp] theorem ctxtPkg_oracles (ideal : Bool) (nq : CtxtOp → ParamId) (q : CtxtOp → ℕ) :
    (ctxtPkg Y vk cl ideal nq q).oracles = ctxtOset Y vk cl ideal nq q ctxtOps := rfl

/-- Unfolding lemma of `ctxtPkg`: the package of `int_ctxt` has no sites. -/
@[simp] theorem ctxtPkg_sites (ideal : Bool) (nq : CtxtOp → ParamId) (q : CtxtOp → ℕ) :
    (ctxtPkg Y vk cl ideal nq q).sites = [] := rfl

variable {vk} in
/-- The packages of `int_ctxt` are side packages when the key variable is not an argument
variable. -/
theorem ctxtPkg_sideB (hk : ∀ o, vk ∉ ctxtVars o) (ideal : Bool) (nq : CtxtOp → ParamId)
    (q : CtxtOp → ℕ) : (ctxtPkg Y vk cl ideal nq q).SideB = true := by
  have h := hk .enc
  have h' := hk .dec
  simp only [ctxtVars, List.mem_cons, List.not_mem_nil, or_false, not_or] at h h'
  cases ideal <;> simp [Pkg.SideB, ctxtPkg, ctxtOne, Pkg.reuse, ctxtOSet1, OSet.reuse, ctxtOps,
    ctxtBody, ctxtArgs, ctxtVars,
    ctxtArgTy, OSet.sideB, Body.sideB, Pkg.locB, OSet.locB, Body.locB, Exp.locOk, Exp.locOkList,
    locRd, OSet.temps, Body.defs, ctxtSealCt, ctxtKeyAt, ctxtArg, Exp.simpleIn, Exp.simpleInList,
    h, h'] <;> grind

/-! ## Relabelling to the eager sessions -/

/-- The query of the eager INT-CTXT sessions asked by an operation on argument values. -/
def ctxtDec : CtxtOp × List (Val S) → Fin n × CtxtQ AD M CT
  | (.enc, vs) => (Y.slotOf (vs.getD 0 S.dfltVal),
      .enc (Y.adOf (vs.getD 1 S.dfltVal)) (Y.mOf (vs.getD 2 S.dfltVal)))
  | (.dec, vs) => (Y.slotOf (vs.getD 0 S.dfltVal),
      .dec (Y.adOf (vs.getD 1 S.dfltVal)) (Y.ctOf (vs.getD 2 S.dfltVal)))

/-- The answer of the eager INT-CTXT sessions as a list of values. -/
def ctxtEncA (a : Option (CT ⊕ M)) : List (Val S) := [Y.ansVal a]

/-- The key table of a key of the package. -/
def ctxtKey (k : TKey S (ctxtInit Y vk)) : Fin n → Kd := Y.tabOf ⟨Y.tabTy, k.1⟩

/-- The key tables of the packages of `int_ctxt` are uniform. -/
theorem tkeyDist_ctxtInit_map :
    (tkeyDist (ctxtInit Y vk)).map (ctxtKey Y vk) = PMF.uniformFintype (Fin n → Kd) := by
  rw [← Y.dist_tab]
  simp only [tkeyDist, PMF.map_bind]
  exact (congrArg _ (funext fun a => (PMF.map_comp _ _ _).trans (PMF.pure_map _ _))).trans
    (PMF.bind_pure_comp _ _)

/-! ## A call of the replicated packages -/

section Step

variable (ideal : Bool) (nq : CtxtOp → ParamId) (q : CtxtOp → ℕ) (ρ : ParamVal)

/-- The instance of an operation of the oracle set of `int_ctxt` at a call index below its
bound. -/
theorem ctxtOset_inst? (ι : IdxEnv) (o : CtxtOp) (v : ℕ) (hv : v < ρ (nq o)) :
    ∀ ops : List CtxtOp, o ∈ ops →
      (ctxtOset Y vk cl ideal nq q ops).inst? ρ ι o [v] =
        some (ι ++ [(0, v)], ctxtArgs Y o, ctxtBody Y vk cl ideal o)
  | [], h => by simp at h
  | o' :: os, h => by
    by_cases ho : o' = o
    · subst ho
      simp [ctxtOset_cons, OSet.inst?, hv]
    · have h' : o ∈ os := by grind
      simp [ctxtOset_cons, OSet.inst?, ho, ctxtOset_inst? ι o v hv os h']

/-- The guard of an operation of the oracle set of `int_ctxt` at a call index below its bound is
empty. -/
theorem ctxtOset_guard? (ι : IdxEnv) (o : CtxtOp) (v : ℕ) (hv : v < ρ (nq o)) :
    ∀ ops : List CtxtOp, o ∈ ops →
      (ctxtOset Y vk cl ideal nq q ops).guard? ρ ι o [v] = some (ι ++ [(0, v)], [])
  | [], h => by simp at h
  | o' :: os, h => by
    by_cases ho : o' = o
    · subst ho
      simp [ctxtOset_cons, OSet.guard?, hv]
    · have h' : o ∈ os := by grind
      simp [ctxtOset_cons, OSet.guard?, ho, ctxtOset_guard? ι o v hv os h']

/-- The log of a configuration of a package of `int_ctxt`: the decoding of its cell `cl`. -/
def ctxtLog (c : CvConf ((ctxtPkg Y vk cl ideal nq q).game ρ (slotEnc S CtxtOp q))) :
    Fin n → Option (AD × M × CT) :=
  Y.logOf (c.st.1.mem.cell cl)

/-- **The invariant of the replicated package of `int_ctxt`** with the key `k` and the counts
`cnt`: the game has not aborted, the used instances of an operation are those below its count,
the initial oracle set is available, and the memory with the key fixed holds the key at the empty
index list and no argument of an operation at an index from its count on. -/
def CtxtInv (k : TKey S (ctxtInit Y vk)) (cnt : CtxtOp → ℕ)
    (c : CvConf ((ctxtPkg Y vk cl ideal nq q).game ρ (slotEnc S CtxtOp q))) : Prop :=
  c.stopped = false ∧ (∀ o j, c.used o j = decide (j.val < cnt o)) ∧
    c.st.1.avail none [] = some [] ∧
    (c.st.1.fixKey (ctxtInit Y vk) k.toList).mem.arr vk [] = some ⟨Y.tabTy, k.1⟩ ∧
    ∀ o, ∀ a ∈ ctxtVars o, ∀ n', cnt o ≤ n' →
      (c.st.1.fixKey (ctxtInit Y vk) k.toList).mem.arr a [n'] = none

/-- The invariant holds at the initial configuration with the counts `0`, whose log is empty. -/
theorem ctxtInv_init (k : TKey S (ctxtInit Y vk)) :
    CtxtInv Y vk cl ideal nq q ρ k (fun _ => 0)
        ((ctxtPkg Y vk cl ideal nq q).game ρ (slotEnc S CtxtOp q)).sys.init ∧
      ctxtLog Y vk cl ideal nq q ρ
          ((ctxtPkg Y vk cl ideal nq q).game ρ (slotEnc S CtxtOp q)).sys.init = fun _ => none := by
  refine ⟨⟨rfl, fun _ _ => by simp [CvGame.sys], rfl, ?_, ?_⟩, ?_⟩
  · simp [DenSt.fixKey, CvGame.sys, Pkg.den, Pkg.initSt, keyBinds, Mem.write,
      TKey.toList]
  · intro o a ha n' _
    cases o <;> simp only [ctxtVars, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
      rcases ha with rfl | rfl | rfl <;>
      simp [DenSt.fixKey, CvGame.sys, Pkg.den, Pkg.initSt, Pkg.initMem, keyBinds, Mem.write,
        TKey.toList, Function.update] <;>
      split <;> simp [Function.update]
  · simp [ctxtLog, CvGame.sys, Pkg.den, Pkg.initSt, Pkg.initMem, Exp.eval,
      Exp.evalList, Y.logOf_empty]

/-- The argument variables of the declaration of an operation of `int_ctxt` are `ctxtVars`. -/
theorem ctxtArgs_fst (o : CtxtOp) : (ctxtArgs Y o).map Prod.fst = ctxtVars o := by
  cases o <;> rfl

/-- **The run of a body of `int_ctxt`** from a memory holding the key `u₀` of the key table `κ`
at the empty index list and no argument of the operation at the call index `m`, with the
arguments `vs` written there: it returns the encoded answer of the one-time game at the decoded
slot, from the log of the cell `cl`, and moves the log at that slot as the one-time game moves its
state, keeping the arrays. -/
theorem ctxtBody_run (κ : Fin n → Kd) (M₀ : Mem S) (m : ℕ) (o : CtxtOp) (vs : List (Val S))
    (u₀ : Val S) (hk0 : M₀.arr vk [] = some u₀) (htab : Y.tabOf u₀ = κ)
    (hfresh : ∀ a ∈ ctxtVars o, M₀.arr a [m] = none) :
    ∃ vals M', runL ρ ((ctxtBody Y vk cl ideal o).lower ρ [(0, m)])
        (M₀.write [m] (((ctxtArgs Y o).map Prod.fst).zip vs), []) =
          PMF.pure (((.ret vals, some 0), (M', [])), ()) ∧
      M'.arr = (M₀.write [m] (((ctxtArgs Y o).map Prod.fst).zip vs)).arr ∧
      vals = ctxtEncA Y (ctxtAns E ideal (κ (ctxtDec Y (o, vs)).1)
        (Y.logOf (M₀.cell cl) (ctxtDec Y (o, vs)).1) (ctxtDec Y (o, vs)).2) ∧
      Y.logOf (M'.cell cl) = Function.update (Y.logOf (M₀.cell cl)) (ctxtDec Y (o, vs)).1
        (ctxtNext E (κ (ctxtDec Y (o, vs)).1) (Y.logOf (M₀.cell cl) (ctxtDec Y (o, vs)).1)
          (ctxtDec Y (o, vs)).2) := by
  rw [ctxtArgs_fst]
  have hcell : (M₀.write [m] ((ctxtVars o).zip vs)).cell cl = M₀.cell cl := by
    simp
  have hkw : (M₀.write [m] ((ctxtVars o).zip vs)).arr vk [] = some u₀ :=
    (Mem.write_arr_of_ne vk [m] [] (by simp) _ _).trans hk0
  cases o
  · have h1 := hfresh 1 (by simp [ctxtVars])
    have h2 := hfresh 2 (by simp [ctxtVars])
    have h3 := hfresh 3 (by simp [ctxtVars])
    have hcond : Exp.eval ((M₀.write [m] ((ctxtVars .enc).zip vs)).env [(0, m)])
        (.app Y.usedFn [.cell cl, ctxtArg 1]) =
          S.boolVal (Y.logOf (M₀.cell cl) (ctxtDec Y (.enc, vs)).1).isSome := by
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vs⟩⟩⟩ <;>
        simp [Exp.evalList, Exp.eval, ctxtArg, Mem.env, Mem.write, Function.update_apply, h1,
          Y.interp_used, ctxtDec, IdxEnv.get, ctxtVars]
    cases hl : Y.logOf (M₀.cell cl) (ctxtDec Y (.enc, vs)).1 with
    | some s =>
      have hpos : Exp.eval ((M₀.write [m] ((ctxtVars .enc).zip vs)).env [(0, m)])
          (.app Y.usedFn [.cell cl, ctxtArg 1]) = S.boolVal true := by
        rw [hcond, hl]
        rfl
      refine ⟨_, _, (Body.runL_lower_ite _ _ _ _ _ _).trans ((ite_eq_left hpos).trans
        (Body.runL_lower_ret _ _ _ _ _)), rfl, ?_, ?_⟩
      · simp [Exp.evalList, Exp.eval, Y.interp_none, ctxtEncA, ctxtAns, ctxtDec]
      · simp only [ctxtNext, hcell]
        grind [ctxtNext, ctxtDec]
    | none =>
      have hneg : ¬Exp.eval ((M₀.write [m] ((ctxtVars .enc).zip vs)).env [(0, m)])
          (.app Y.usedFn [.cell cl, ctxtArg 1]) = S.boolVal true := by
        rw [hcond, hl]
        exact Y.bool_ne
      refine ⟨_, _, (Body.runL_lower_ite _ _ _ _ _ _).trans ((ite_eq_right hneg).trans
        ((Body.runL_lower_setCell _ _ _ _ _ _).trans (Body.runL_lower_ret _ _ _ _ _))), rfl, ?_,
        ?_⟩
      · rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vs⟩⟩⟩ <;>
          simp [Exp.evalList, Exp.eval, ctxtArg, ctxtKeyAt, ctxtSealCt, Mem.env, Mem.write,
            Function.update_apply, hk0, htab, h1, h2, h3, Y.interp_at, Y.interp_enc,
            Y.interp_sealed, Y.ctOf_ctVal, ctxtEncA, ctxtAns, ctxtDec, IdxEnv.get, ctxtVars] <;>
          grind
      · rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vs⟩⟩⟩ <;>
          simp [Exp.evalList, Exp.eval, ctxtArg, ctxtKeyAt, ctxtSealCt, Mem.env, Mem.write,
            Function.update_apply, hk0, htab, h1, h2, h3, Y.interp_at, Y.interp_enc,
            Y.interp_seal, Y.ctOf_ctVal, ctxtNext, ctxtDec, IdxEnv.get, ctxtVars] <;>
          grind
  · have h4 := hfresh 4 (by simp [ctxtVars])
    have h5 := hfresh 5 (by simp [ctxtVars])
    have h6 := hfresh 6 (by simp [ctxtVars])
    cases ideal
    · refine ⟨_, _, Body.runL_lower_ret _ _ _ _ _, rfl, ?_, ?_⟩
      · rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vs⟩⟩⟩ <;>
          simp [Exp.evalList, Exp.eval, ctxtArg, ctxtKeyAt, Mem.env, Mem.write,
            Function.update_apply, hk0, htab, h4, h5, h6, Y.interp_at, Y.interp_dec, ctxtEncA,
            ctxtAns, ctxtDec, IdxEnv.get, ctxtVars] <;>
          grind
      · simp [ctxtNext, ctxtDec, hcell]
    · refine ⟨_, _, Body.runL_lower_ret _ _ _ _ _, rfl, ?_, ?_⟩
      · rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vs⟩⟩⟩ <;>
          simp [Exp.evalList, Exp.eval, ctxtArg, Mem.env, Mem.write, Function.update_apply,
            h4, h5, h6, Y.interp_lookup, ctxtEncA, ctxtAns, ctxtDec, IdxEnv.get, ctxtVars]
      · simp [ctxtNext, ctxtDec, hcell]

/-- The oracle of the replication of a package of `int_ctxt`, on its states as pairs of counts
and configurations of the game. -/
noncomputable def ctxtReplOracle (dflt : List (Val S)) (k : TKey S (ctxtInit Y vk)) :
    (CtxtOp → ℕ) × CvConf ((ctxtPkg Y vk cl ideal nq q).game ρ (slotEnc S CtxtOp q)) →
      CtxtOp × List (Val S) → PMF (List (Val S) ×
        ((CtxtOp → ℕ) × CvConf ((ctxtPkg Y vk cl ideal nq q).game ρ (slotEnc S CtxtOp q)))) :=
  ((ctxtPkg Y vk cl ideal nq q).repl ρ dflt).oracle k

/-- **One call of the replicated package of `int_ctxt`** within the grade: the point mass at the
encoded answer of the one-time game at the decoded slot, with the count of the operation
incremented; the log moves at that slot as the one-time state, and the invariant is kept. -/
theorem ctxtPkg_repl_oracle {nq : CtxtOp → ParamId} {q : CtxtOp → ℕ} {ρ : ParamVal}
    (hρ : ∀ o, q o ≤ ρ (nq o)) (dflt : List (Val S)) (k : TKey S (ctxtInit Y vk))
    (cnt : CtxtOp → ℕ) (c : CvConf ((ctxtPkg Y vk cl ideal nq q).game ρ (slotEnc S CtxtOp q)))
    (hinv : CtxtInv Y vk cl ideal nq q ρ k cnt c) (e : CtxtOp × List (Val S))
    (he : cnt e.1 < q e.1) :
    ∃ c' : CvConf ((ctxtPkg Y vk cl ideal nq q).game ρ (slotEnc S CtxtOp q)),
      ctxtReplOracle Y vk cl ideal nq q ρ dflt k (cnt, c) e =
        PMF.pure (ctxtEncA Y (ctxtAns E ideal (ctxtKey Y vk k (ctxtDec Y e).1)
            (ctxtLog Y vk cl ideal nq q ρ c (ctxtDec Y e).1) (ctxtDec Y e).2),
          (Function.update cnt e.1 (cnt e.1 + 1), c')) ∧
      ctxtLog Y vk cl ideal nq q ρ c' =
        Function.update (ctxtLog Y vk cl ideal nq q ρ c) (ctxtDec Y e).1
          (ctxtNext E (ctxtKey Y vk k (ctxtDec Y e).1)
            (ctxtLog Y vk cl ideal nq q ρ c (ctxtDec Y e).1) (ctxtDec Y e).2) ∧
      CtxtInv Y vk cl ideal nq q ρ k (Function.update cnt e.1 (cnt e.1 + 1)) c' := by
  obtain ⟨hst, hused, hav, hk0, hfresh⟩ := hinv
  have hv : cnt e.1 < ρ (nq e.1) := lt_of_lt_of_le he (hρ e.1)
  let a : CvCall (slotIface S CtxtOp q) := ⟨e.1, ⟨cnt e.1, he⟩, e.2⟩
  have hi : (ctxtPkg Y vk cl ideal nq q).inst? ρ c.st.1.avail a.1
      ((slotEnc S CtxtOp q).idx a.1 a.2.1) =
      some ([(0, cnt e.1)], ctxtArgs Y e.1, ctxtBody Y vk cl ideal e.1) := by
    simp [Pkg.inst?, Pkg.siteList, Pkg.oset?, hav, a, slotEnc,
      ctxtOset_inst? Y vk cl ideal nq q ρ [] e.1 _ hv ctxtOps (mem_ctxtOps _)]
  have hb : ((ctxtPkg Y vk cl ideal nq q).game ρ (slotEnc S CtxtOp q)).blocked c a = false := by
    have hg : (ctxtPkg Y vk cl ideal nq q).guardOk ρ c.st.1.mem c.st.1.avail a.1
        ((slotEnc S CtxtOp q).idx a.1 a.2.1) ((slotEnc S CtxtOp q).arg a.1 a.2.2) = true := by
      simp [Pkg.guardOk, Pkg.guard?, Pkg.siteList, Pkg.oset?, hav, a, slotEnc,
        ctxtOset_guard? Y vk cl ideal nq q ρ [] e.1 _ hv ctxtOps (mem_ctxtOps _), Mem.guardHolds]
    simp [CvGame.blocked, Pkg.den, hst, hused, a, hi, hg]
  have hrepl : ctxtReplOracle Y vk cl ideal nq q ρ dflt k (cnt, c) e =
      (((ctxtPkg Y vk cl ideal nq q).keyedGame ρ (slotEnc S CtxtOp q)).oracle k c a).map fun z =>
        (numDecode dflt z.1, (Function.update cnt e.1 (cnt e.1 + 1), z.2)) := by
    simp only [ctxtReplOracle, Pkg.repl, KeyedGame.over, OracleAdv.simOracle, OProt.impl,
      OProt.number, he, ↓reduceDIte, OracleAdv.bind]
    exact (PMF.bind_bind _ _ _).trans
      ((congrArg _ (funext fun z => PMF.pure_bind _ _)).trans rfl)
  have hcell : Y.logOf ((c.st.1.fixKey (ctxtInit Y vk) k.toList).mem.cell cl) =
      ctxtLog Y vk cl ideal nq q ρ c := by
    unfold DenSt.fixKey ctxtLog
    by_cases h : c.st.1.started <;> simp [h]
  obtain ⟨vals, M', hrun, harr, hvals, hnext⟩ := ctxtBody_run Y vk cl ideal ρ (ctxtKey Y vk k)
    (c.st.1.fixKey (ctxtInit Y vk) k.toList).mem (cnt e.1) e.1 e.2 _ hk0 rfl
    (fun b hb => hfresh e.1 b hb _ le_rfl)
  rw [hcell] at hvals hnext
  rw [hrepl, Pkg.keyedOracle_unblocked ρ _ _ k c a hb hi]
  erw [hrun]
  refine ⟨_, Eq.trans (PMF.map_comp _ _ _) (Eq.trans (PMF.pure_map _ _)
    (congrArg PMF.pure (Prod.ext ?_ rfl))), ?_, ?_⟩
  · simp only [Pkg.ansOf, CvGame.ans, CvGame.out, Prod.swap, numDecode,
      CvRet.map, a, slotEnc]
    exact hvals
  · simpa only [ctxtLog, Pkg.ansOf, CvGame.ans, CvGame.next, Prod.swap, DenSt.after] using hnext
  · rw [ctxtArgs_fst] at harr
    simp only [CtxtInv, Pkg.ansOf, CvGame.ans, CvGame.next, Prod.swap, List.map_nil, a, slotEnc]
    have hfix : ∀ st : DenSt S, st.started = true → st.fixKey (ctxtInit Y vk) k.toList = st :=
      fun st h => by simp [DenSt.fixKey, h]
    have hup : ∀ o, cnt o ≤ Function.update cnt e.1 (cnt e.1 + 1) o := fun o => by
      by_cases ho : o = e.1
      · subst ho
        simp
      · simp [Function.update_of_ne ho]
    refine ⟨by simp [hst, CvRet.map, CvRet.isAbort], fun o j => ?_, ?_, ?_,
      fun o b hb n' hn => ?_⟩
    · by_cases ho : o = e.1
      · subst ho
        by_cases hj : j = ⟨cnt e.1, he⟩
        · subst hj
          simp
        · have hj' : j.val ≠ cnt e.1 := fun h => hj (Fin.ext h)
          simp only [Function.update_self, Function.update_of_ne hj, hused]
          grind
      · simp [Function.update_of_ne ho, hused]
    · simp only [DenSt.after, ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne]
      exact (congrFun (congrFun (DenSt.fixKey_avail _ _ _) none) []).trans hav
    · rw [hfix _ rfl]
      simp only [DenSt.after]
      rw [harr, Mem.write_arr_of_ne vk [cnt e.1] [] (by simp), hk0]
    · rw [hfix _ rfl]
      simp only [DenSt.after]
      rw [harr]
      by_cases hn' : n' = cnt e.1
      · subst hn'
        have ho : o ≠ e.1 := by
          rintro rfl
          simp at hn
        rw [Mem.write_arr_eq_of_not_mem _ b _ _ (fun h => ctxtVars_disjoint ho hb (by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
          exact (List.of_mem_zip hp).1))]
        exact hfresh o b hb _ (by simpa [Function.update_of_ne ho] using hn)
      · rw [Mem.write_arr_of_ne b [cnt e.1] [n'] (by simpa using hn')]
        exact hfresh o b hb n' ((hup o).trans hn)

end Step

/-! ## `int_ctxt` as an equivalence of side packages -/

/-- **The replication of a side of `int_ctxt` is the eager sessions of `ctxtGame`.** At a grade
`q` within the replication parameters, the replication of the package of `int_ctxt` accepts every
adversary within the grade as the eager sessions of `ctxtGame E ideal` accept the adversary with
its queries decoded by `ctxtDec` and its answers encoded by `ctxtEncA`. -/
theorem accept_ctxtPkg (ideal : Bool) {nq : CtxtOp → ParamId} {q : CtxtOp → ℕ}
    {ρ : ParamVal} (hρ : ∀ o, q o ≤ ρ (nq o)) (dflt : List (Val S))
    (B : OracleAdv (CtxtOp × List (Val S)) (List (Val S)) Bool)
    (hB : B.IsSlotBound Prod.fst q) :
    ((ctxtPkg Y vk cl ideal nq q).repl ρ dflt).accept B =
      (eagerSess (ctxtGame E ideal) n).accept
        (OracleAdv.mapQueryAnswer (ctxtDec Y) (ctxtEncA Y) B) := by
  have hR : (eagerSess (ctxtGame E ideal) n).accept
      (OracleAdv.mapQueryAnswer (ctxtDec Y) (ctxtEncA Y) B) =
      ((PMF.uniformFintype (Fin n → Kd)).bind fun κ => (OracleAdv.run
        (fun (s : Fin n → Option (AD × M × CT)) (d : Fin n × CtxtQ AD M CT) =>
          (ctxtOracle E ideal (κ d.1) (s d.1) d.2).map fun x => (x.1, Function.update s d.1 x.2))
        (OracleAdv.mapQueryAnswer (ctxtDec Y) (ctxtEncA Y) B) (fun _ => none)).map Prod.fst)
        true := by
    simp only [KeyedGame.accept, ctxtGame, piFin_uniform]
  rw [hR]
  unfold KeyedGame.accept
  change ((tkeyDist (ctxtInit Y vk)).bind fun k => (OracleAdv.run
      (ctxtReplOracle Y vk cl ideal nq q ρ dflt k) B
      ((fun _ => 0), ((ctxtPkg Y vk cl ideal nq q).game ρ (slotEnc S CtxtOp q)).sys.init)).map
        Prod.fst) true = _
  rw [← tkeyDist_ctxtInit_map Y vk, PMF.bind_map]
  congr 2
  funext k
  rw [Function.comp_apply, OracleAdv.run_mapQueryAnswer,
    ← (ctxtInv_init Y vk cl ideal nq q ρ k).2]
  have h := OracleAdv.run_map_state_budget Prod.fst
    (ctxtReplOracle Y vk cl ideal nq q ρ dflt k)
    (fun (s : Fin n → Option (AD × M × CT)) d =>
      ((ctxtOracle E ideal (ctxtKey Y vk k (ctxtDec Y d).1) (s (ctxtDec Y d).1)
        (ctxtDec Y d).2).map fun x => (x.1, Function.update s (ctxtDec Y d).1 x.2)).map
          fun x => (ctxtEncA Y x.1, x.2))
    (fun p => ctxtLog Y vk cl ideal nq q ρ p.2)
    (fun r p => (∀ o, p.1 o + r o ≤ q o) ∧ CtxtInv Y vk cl ideal nq q ρ k p.1 p.2)
    ?hstep ?hpres B q
    ((fun _ => 0), ((ctxtPkg Y vk cl ideal nq q).game ρ (slotEnc S CtxtOp q)).sys.init)
    hB ⟨by simp, (ctxtInv_init Y vk cl ideal nq q ρ k).1⟩
  · refine Eq.trans ?_ (congrArg (PMF.map Prod.fst) h)
    rw [PMF.map_comp]
    rfl
  case hstep =>
    rintro r ⟨cnt, c⟩ e ⟨hr, hinv⟩ hpos
    obtain ⟨c', heq, hop, -⟩ := ctxtPkg_repl_oracle Y vk cl ideal hρ dflt k cnt c hinv e
      (by have := hr e.1; simp only at this; omega)
    rw [heq, PMF.pure_map]
    simp [ctxtOracle_eq, hop, PMF.pure_map]
  case hpres =>
    rintro r ⟨cnt, c⟩ e ⟨hr, hinv⟩ hpos z hz
    obtain ⟨c', heq, -, hinv'⟩ := ctxtPkg_repl_oracle Y vk cl ideal hρ dflt k cnt c hinv e
      (by have := hr e.1; simp only at this; omega)
    rw [heq, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨fun o => ?_, hinv'⟩
    have := hr o
    by_cases ho : o = e.1
    · subst ho
      simp only [Function.update_self] at this ⊢
      omega
    · simp only [Function.update_of_ne ho] at this ⊢
      omega

/-- The bound of `int_ctxt` at an adversary of the packages: the advantage between `aeadCtxtL`
and `aeadCtxtR` at the relabelled adversary. -/
noncomputable def aeadCtxtBound [Inhabited AD] [Inhabited M]
    (B : OracleAdv (CtxtOp × List (Val S)) (List (Val S)) Bool) : ℝ≥0∞ :=
  KeyedGame.advantage (aeadCtxtL E n) (aeadCtxtR E n)
    (OracleAdv.mapQueryAnswer (ctxtDec Y) (ctxtEncA Y) B)

/-- **The `int_ctxt` equivalence of side packages.** At a grade `q` equal to the replication
parameters, the advantage of an adversary within the grade between the replications of the left
and right packages of `int_ctxt` is at most `aeadCtxtBound`. -/
theorem aeadCtxtEquiv_adv_le [Inhabited AD] [Inhabited M] (nq : CtxtOp → ParamId)
    (q : CtxtOp → ℕ) (ρ : ParamVal) (hρ : ∀ o, ρ (nq o) = q o) (dflt : List (Val S))
    (B : OracleAdv (CtxtOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    KeyedGame.advantage ((ctxtPkg Y vk cl false nq q).repl ρ dflt)
        ((ctxtPkg Y vk cl true nq q).repl ρ dflt) B ≤ aeadCtxtBound Y B := by
  have hρ' : ∀ o, q o ≤ ρ (nq o) := fun o => (hρ o).ge
  simp only [KeyedGame.advantage]
  rw [accept_ctxtPkg Y vk cl false hρ' dflt B hB, accept_ctxtPkg Y vk cl true hρ' dflt B hB,
    ← accept_instL_eq (ctxtGame E false) (ctxtGame E true), ← accept_instR_eq (ctxtGame E false)]
  exact le_rfl

variable {vk} in
/-- **CryptoVerif's `int_ctxt` of a one-time AEAD as an equivalence of side packages**, with the
key table `vk`, which is not an argument variable, the log cell `cl`, the distinct replication
parameters `nq o` of the operations and the answer `dflt` past the grade; the bound is
`aeadCtxtBound`. -/
noncomputable def aeadCtxtEquiv [Inhabited AD] [Inhabited M] (hk : ∀ o, vk ∉ ctxtVars o)
    (nq : CtxtOp → ParamId) (hnq : Function.Injective nq) (dflt : List (Val S)) : CvEquiv S :=
  CvEquiv.ofReuse (ctxtArgTy Y) (fun _ => [Y.ansTy]) (ctxtOne Y vk cl false)
    (ctxtOne Y vk cl true) 0 nq hnq dflt (fun q => ctxtPkg_sideB Y cl hk false nq q)
    (fun o => by cases o <;> rfl) (fun q => ctxtPkg_sideB Y cl hk true nq q)
    (fun o => by cases o <;> rfl) (fun _ B => aeadCtxtBound Y B) (fun _ => monotone_const)
    fun q ρ hρ B hB => aeadCtxtEquiv_adv_le Y vk cl nq q ρ hρ dflt B hB

/-- **The bound of `int_ctxt` by one-time INT-CTXT advantages**: for a correct AEAD and a
`qb`-query adversary, the sum over the keys of the one-time INT-CTXT advantages of `ctxtKeyRed`
at the relabelled adversary. -/
theorem aeadCtxtBound_le [Inhabited AD] [Inhabited M]
    (hc : ∀ kd ad m, E.dec kd ad (E.enc kd ad m) = some m) (qb : ℕ)
    (B : OracleAdv (CtxtOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsQueryBound qb) :
    aeadCtxtBound Y B ≤ ∑ j ∈ Finset.range n, otctxtAdvantage E
      (ctxtKeyRed E qb j (OracleAdv.mapQueryAnswer (ctxtDec Y) (ctxtEncA Y) B)
        (OracleAdv.isQueryBound_mapQueryAnswer _ _ hB)) :=
  aeadCtxt_adv_le E hc qb n _ _

section Cpa

open CatCrypt.Experimental.Viaduct.IPDL.CPA

/-- **A one-time AEAD `E`, tables of `n` keys and the zero pair `m₀`, in the signature `S`.**
Type codes of key tables, slots, associated data, messages and ciphertexts; the encodings of key
tables, keys and ciphertexts, and the decodings of slots, associated data and messages; the
function symbols `at(kT, j)`, `enc(k, ad, m)` and the constants `ad₀`, `m₀`. Key tables are drawn
uniformly. -/
structure CpaSyms (S : CvSig) {Kd AD M CT : Type} [Fintype Kd] [Nonempty Kd]
    (E : OTAEAD Kd AD M CT) (m₀ : AD × M) (n : ℕ) where
  /-- The type of key tables. -/
  tabTy : S.Ty
  /-- The type of slots. -/
  slotTy : S.Ty
  /-- The type of associated data. -/
  adTy : S.Ty
  /-- The type of messages. -/
  mTy : S.Ty
  /-- The type of ciphertexts. -/
  ctTy : S.Ty
  /-- The encoding of key tables. -/
  tabVal : (Fin n → Kd) → Val S
  /-- The encoding of keys. -/
  kdVal : Kd → Val S
  /-- The encoding of ciphertexts. -/
  ctVal : CT → Val S
  /-- The slot of a value. -/
  slotOf : Val S → Fin n
  /-- The associated data of a value. -/
  adOf : Val S → AD
  /-- The message of a value. -/
  mOf : Val S → M
  /-- Key tables are drawn uniformly. -/
  dist_tab :
    (S.dist tabTy).map (Sigma.mk tabTy) = (PMF.uniformFintype (Fin n → Kd)).map tabVal
  /-- The key of a table at a slot. -/
  atFn : S.Fn
  /-- The encryption. -/
  encFn : S.Fn
  /-- The associated data of the zero pair. -/
  adZFn : S.Fn
  /-- The message of the zero pair. -/
  mZFn : S.Fn
  /-- `at(kT, j)` is the key of `kT` at the slot of `j`. -/
  interp_at : ∀ t v, S.interp atFn [tabVal t, v] = kdVal (t (slotOf v))
  /-- `enc(k, ad, m)` is the encryption of the message of `m` under the associated data of
  `ad`. -/
  interp_enc : ∀ k a m, S.interp encFn [kdVal k, a, m] = ctVal (E.enc k (adOf a) (mOf m))
  /-- `ad₀` is the associated data of the zero pair. -/
  adOf_adZ : adOf (S.interp adZFn []) = m₀.1
  /-- `m₀` is the message of the zero pair. -/
  mOf_mZ : mOf (S.interp mZFn []) = m₀.2

/-- The operation of `ind_cpa`: the encryption at a slot. -/
inductive CpaOp
  /-- `enc(j, ad, m)`. -/
  | enc
  deriving DecidableEq

variable {S : CvSig} {Kd AD M CT : Type} [Fintype Kd] [Nonempty Kd] {E : OTAEAD Kd AD M CT}
  {m₀ : AD × M} {n : ℕ} (Y : CpaSyms S E m₀ n) (vk vj va vm : Var)

/-- **The sides of `ind_cpa`.** The key is the table `vk`; the arguments of `enc` are the slot
`vj`, the associated data `va` and the message `vm`. The left side (`ideal = false`) returns
`enc(at(vk, vj), va, vm)`, the right side `enc(at(vk, vj), ad₀, m₀)`. -/
def cpaSide (ideal : Bool) : Side S CpaOp where
  keys := [(vk, Y.tabTy)]
  args _ := [vj, va, vm]
  res _ := if ideal
    then [.app Y.encFn [.app Y.atFn [.var vk [], .var vj []], .app Y.adZFn [], .app Y.mZFn []]]
    else [.app Y.encFn [.app Y.atFn [.var vk [], .var vj []], .var va [], .var vm []]]

/-- The query of the multi-key CPA games asked by `enc` on argument values. -/
def cpaQ : CpaOp × List (Val S) → Fin n × (AD × M)
  | (_, vs) => (Y.slotOf (vs.getD 0 S.dfltVal),
      (Y.adOf (vs.getD 1 S.dfltVal), Y.mOf (vs.getD 2 S.dfltVal)))

/-- The answer of the multi-key CPA games as a list of values. -/
def cpaA (c : CT) : List (Val S) := [Y.ctVal c]

/-- The key values of a key table. -/
def cpaKeys (t : Fin n → Kd) : List (Val S) := [Y.tabVal t]

/-- The keys of a side of `ind_cpa` are distributed as those of the eager sessions of a CPA
game. -/
theorem keyListDist_cpaSide (ideal b : Bool) :
    keyListDist (cpaSide Y vk vj va vm ideal).keys =
      (eagerSess (cpaGame (otScheme E) m₀ b) n).keyDist.map (cpaKeys Y) := by
  simp only [cpaSide, keyListDist, PMF.pure_map, cpaGame, otScheme, piFin_uniform]
  exact (dist_bind_of_map Y.dist_tab (fun a => PMF.pure [a])).trans (PMF.bind_pure_comp _ _)

/-- The eager sessions of a CPA game of `otScheme E` answer without changing their state. -/
theorem eagerSess_cpaGame_oracle (b : Bool) (t : Fin n → Kd) (st : Fin n → Unit)
    (q : Fin n × (AD × M)) :
    (eagerSess (cpaGame (otScheme E) m₀ b) n).oracle t st q =
      PMF.pure (E.enc (t q.1) (if b then q.2 else m₀).1 (if b then q.2 else m₀).2, st) := by
  simp only [eagerSess, cpaGame, otScheme_encDist, PMF.pure_map]
  congr 2

variable {vk vj va vm}

/-- The answers of a side of `ind_cpa` are those of the eager CPA sessions, read through
`cpaA`. -/
theorem answer_cpaSide (ideal : Bool) (hkj : vk ≠ vj) (hka : vk ≠ va) (hkm : vk ≠ vm)
    (hja : vj ≠ va) (hjm : vj ≠ vm) (ham : va ≠ vm) (t : Fin n → Kd)
    (q : CpaOp × List (Val S)) :
    (cpaSide Y vk vj va vm ideal).answer (cpaKeys Y t) q.1 q.2 =
      cpaA Y (E.enc (t (cpaQ Y q).1) (if !ideal then (cpaQ Y q).2 else m₀).1
        (if !ideal then (cpaQ Y q).2 else m₀).2) := by
  obtain ⟨op, vs⟩ := q
  cases op
  cases ideal <;> rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, vs⟩⟩⟩ <;>
    simp [Side.answer, Side.keyMem, Side.keyVars, cpaSide, cpaKeys, cpaQ, cpaA, Exp.evalList,
      Exp.eval, Mem.env, Mem.write, Mem.empty, Function.update_of_ne, hkj, hka, hkm, hja, hjm,
      ham, hkj.symm, hka.symm, hkm.symm, hja.symm, hjm.symm, ham.symm, Y.interp_at,
      Y.interp_enc, Y.adOf_adZ, Y.mOf_mZ]

/-- The left side of `ind_cpa` accepts as `aeadCpaL` against the relabelled adversary. -/
theorem accept_cpaSide_left (hkj : vk ≠ vj) (hka : vk ≠ va) (hkm : vk ≠ vm)
    (hja : vj ≠ va) (hjm : vj ≠ vm) (ham : va ≠ vm)
    (B : OracleAdv (CpaOp × List (Val S)) (List (Val S)) Bool) :
    (cpaSide Y vk vj va vm false).keyed.accept B =
      (aeadCpaL (otScheme E) m₀ n).accept (OracleAdv.mapQueryAnswer (cpaQ Y) (cpaA Y) B) :=
  (side_accept_eq_mapQueryAnswer _ (eagerSess (cpaGame (otScheme E) m₀ true) n) _
    (keyListDist_cpaSide Y vk vj va vm false true)
    (fun t q => E.enc (t q.1) q.2.1 q.2.2)
    (fun t st q => eagerSess_cpaGame_oracle (E := E) (m₀ := m₀) true t st q) _ _
    (fun t q => by simpa using answer_cpaSide Y false hkj hka hkm hja hjm ham t q) B).trans
    (accept_instL_eq _ _ _ _).symm

/-- The right side of `ind_cpa` accepts as `aeadCpaR` against the relabelled adversary. -/
theorem accept_cpaSide_right (hkj : vk ≠ vj) (hka : vk ≠ va) (hkm : vk ≠ vm)
    (hja : vj ≠ va) (hjm : vj ≠ vm) (ham : va ≠ vm)
    (B : OracleAdv (CpaOp × List (Val S)) (List (Val S)) Bool) :
    (cpaSide Y vk vj va vm true).keyed.accept B =
      (aeadCpaR (otScheme E) m₀ n).accept (OracleAdv.mapQueryAnswer (cpaQ Y) (cpaA Y) B) :=
  (side_accept_eq_mapQueryAnswer _ (eagerSess (cpaGame (otScheme E) m₀ false) n) _
    (keyListDist_cpaSide Y vk vj va vm true false)
    (fun t q => E.enc (t q.1) m₀.1 m₀.2)
    (fun t st q => eagerSess_cpaGame_oracle (E := E) (m₀ := m₀) false t st q) _ _
    (fun t q => by simpa using answer_cpaSide Y true hkj hka hkm hja hjm ham t q) B).trans
    (accept_instR_eq _ _ _ _).symm

/-- The side conditions of the package of a side of `ind_cpa`. -/
theorem cpaSide_toPkgOk (ideal : Bool) (hkj : vk ≠ vj) (hka : vk ≠ va) (hkm : vk ≠ vm)
    (hja : vj ≠ va) (hjm : vj ≠ vm) (ham : va ≠ vm) :
    (cpaSide Y vk vj va vm ideal).toPkgOk [.enc] = true := by
  cases ideal <;>
    simp [Side.toPkgOk, cpaSide, Side.keyVars, Exp.simpleInList, Exp.simpleIn, hkj, hka, hkm,
      hja, hjm, ham, hkj.symm, hka.symm, hkm.symm, hja.symm, hjm.symm, ham.symm]

/-- The bound of `ind_cpa` at an adversary of the sides: the advantage between `aeadCpaL` and
`aeadCpaR` at the relabelled adversary. -/
noncomputable def aeadCpaBound (B : OracleAdv (CpaOp × List (Val S)) (List (Val S)) Bool) :
    ℝ≥0∞ :=
  KeyedGame.advantage (aeadCpaL (otScheme E) m₀ n) (aeadCpaR (otScheme E) m₀ n)
    (OracleAdv.mapQueryAnswer (cpaQ Y) (cpaA Y) B)

/-- The argument types of the operation of `ind_cpa`. -/
def cpaArgTy : CpaOp → List S.Ty := fun _ => [Y.slotTy, Y.adTy, Y.mTy]

variable (vk vj va vm) in
/-- **The one-shot games of `ind_cpa`**: the one-shot games of the sides `cpaSide`. -/
def aeadCpaOne (ideal : Bool) : Game S (slotIface S CpaOp fun _ => 1) :=
  (cpaSide Y vk vj va vm ideal).game [.enc] (cpaArgTy Y)

/-- The replications of the one-shot games of `ind_cpa` are side packages. -/
theorem aeadCpaOne_sideB (ideal : Bool) (hkj : vk ≠ vj) (hka : vk ≠ va) (hkm : vk ≠ vm)
    (hja : vj ≠ va) (hjm : vj ≠ vm) (ham : va ≠ vm) (p : ParamId) (q : CpaOp → ℕ) :
    ((aeadCpaOne Y vk vj va vm ideal).reuse q 0 fun _ => p).SideB = true := by
  rw [aeadCpaOne, Side.reuse_game]
  exact Side.sideB_toPkg _ _ _ _ _ (cpaSide_toPkgOk Y ideal hkj hka hkm hja hjm ham)

/-- The replications of the one-shot games of `ind_cpa` declare the operation. -/
theorem aeadCpaOne_sideDecl (ideal : Bool) (p : ParamId) (o : CpaOp) :
    (OSet.sideDecl? o ((aeadCpaOne Y vk vj va vm ideal).reuse 0 0 fun _ => p).oracles).isSome =
      true := by
  rw [aeadCpaOne, Side.reuse_game]
  change (OSet.sideDecl? o ((cpaSide Y vk vj va vm ideal).oset (cpaArgTy Y) (fun _ => p) 0
    [.enc])).isSome = true
  rw [Side.sideDecl?_oset _ _ _ 0 o [.enc] (by cases o; simp)]

/-- **The advantage of `ind_cpa` between the replications**: at a grade equal to the replication
parameter, the advantage of an adversary within the grade between the replications of the
one-shot games is at most `aeadCpaBound`. -/
theorem aeadCpaEquiv_adv_le (hkj : vk ≠ vj) (hka : vk ≠ va) (hkm : vk ≠ vm)
    (hja : vj ≠ va) (hjm : vj ≠ vm) (ham : va ≠ vm) (p : ParamId) (dflt : List (Val S))
    (q : CpaOp → ℕ) (ρ : ParamVal) (hρ : ∀ o, ρ ((fun _ : CpaOp => p) o) = q o)
    (B : OracleAdv (CpaOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    KeyedGame.advantage (((aeadCpaOne Y vk vj va vm false).reuse q 0 fun _ => p).repl ρ dflt)
      (((aeadCpaOne Y vk vj va vm true).reuse q 0 fun _ => p).repl ρ dflt) B ≤
        aeadCpaBound Y B := by
  have hρ' : ∀ o, q o ≤ ρ ((fun _ : CpaOp => p) o) := fun o => (hρ o).ge
  simp only [KeyedGame.advantage, aeadCpaOne, Side.reuse_game]
  rw [Side.accept_toPkg _ [.enc] (cpaArgTy Y) _ q ρ hρ' (fun o => by cases o; simp)
      (cpaSide_toPkgOk Y false hkj hka hkm hja hjm ham) dflt B hB,
    Side.accept_toPkg _ [.enc] (cpaArgTy Y) _ q ρ hρ' (fun o => by cases o; simp)
      (cpaSide_toPkgOk Y true hkj hka hkm hja hjm ham) dflt B hB,
    accept_cpaSide_left Y hkj hka hkm hja hjm ham, accept_cpaSide_right Y hkj hka hkm hja hjm ham]
  exact le_rfl

/-- **CryptoVerif's `ind_cpa` of a one-time AEAD as an equivalence of the library**: the key
table `vk` and the arguments `vj`, `va`, `vm` are distinct variables, `p` is the replication
parameter of `enc` and `dflt` the answer past the grade; the bound is `aeadCpaBound`. -/
noncomputable def aeadCpaEquiv (hkj : vk ≠ vj) (hka : vk ≠ va) (hkm : vk ≠ vm)
    (hja : vj ≠ va) (hjm : vj ≠ vm) (ham : va ≠ vm) (p : ParamId) (dflt : List (Val S)) :
    CvEquiv S :=
  CvEquiv.ofReuse (cpaArgTy Y) (fun _ => [Y.ctTy]) (aeadCpaOne Y vk vj va vm false)
    (aeadCpaOne Y vk vj va vm true) 0 (fun _ => p) (fun a b _ => by cases a; cases b; rfl) dflt
    (aeadCpaOne_sideB Y false hkj hka hkm hja hjm ham p)
    (aeadCpaOne_sideDecl Y false p) (aeadCpaOne_sideB Y true hkj hka hkm hja hjm ham p)
    (aeadCpaOne_sideDecl Y true p) (fun _ B => aeadCpaBound Y B) (fun _ => monotone_const)
    fun q ρ hρ B hB => aeadCpaEquiv_adv_le Y hkj hka hkm hja hjm ham p dflt q ρ hρ B hB

/-- **The bound of `ind_cpa` by single-key CPA advantages**: the sum over the keys of the
real-or-zero CPA advantages of `cpaKeyRed` at the relabelled adversary. -/
theorem aeadCpaBound_le (B : OracleAdv (CpaOp × List (Val S)) (List (Val S)) Bool) :
    aeadCpaBound Y B ≤ ∑ j ∈ Finset.range n, cpaAdvantage (otScheme E) m₀
      (cpaKeyRed (otScheme E) m₀ j (OracleAdv.mapQueryAnswer (cpaQ Y) (cpaA Y) B)) :=
  aeadCpa_adv_le _ _ _ _

end Cpa

end CatCrypt.GameLang.Lib
