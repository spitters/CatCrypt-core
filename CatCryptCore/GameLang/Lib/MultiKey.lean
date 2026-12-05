/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeyedGames.PRF
public import CatCryptCore.Crypto.UCRoundHybrid
public import CatCryptCore.Crypto.SDistTelescope
public import CatCryptCore.Crypto.EagerLazyRF
public import CatCryptCore.ForMathlib.PMFPi
/-!
# Multi-instance keyed games and eager keys

CryptoVerif's equivalences have many keys, each under a replication; CatCrypt's games have one
key. For a pair of keyed games `G₀`, `G₁`, the multi-instance pair `instL G₀ G₁ n`,
`instR G₀ G₁ n` asks a query `(j, q)` of the session `j : Fin n`, whose key is drawn at its
first query: on the left all sessions run `G₀`, on the right `G₁`. Their advantage is at most
the sum over the sessions of the advantages between `G₀` and `G₁` of the session reductions of
core (`KeyedGame.sessReduction`). The same pair accepts as the sessions with all keys drawn at
the start (`eagerSess`).

## Main results

* `restrictGame`, `instL`, `instR`, `embedQ` — the multi-instance pair and the embedding of the
  queries of an adversary on `Fin n × Q` into `ℕ × Q`.
* `advantage_inst_le` — the advantage of `B` between `instL` and `instR` is at most
  `∑ j ∈ range n, advantage G₀ G₁ (sessReduction G₀ G₁ j (embedQ B))`.
* `eagerSess`, `accept_instL_eq`, `accept_instR_eq` — the multi-instance games accept as the
  sessions with all keys drawn at the start.
* `piFin_bind`, `piFin_pure`, `piFin_uniform`, `piFin_uniform_map` — products of independent
  draws.
* `romL`, `romEager`, `rom_eager_adv` — for a finite message space, the eager hash has advantage 0
  against the lazily sampled random function.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.PRPPRF CatCrypt.Crypto.SquirrelLogic
open scoped ENNReal

variable {Q A : Type}

/-- The game `G` with its session indices restricted to `Fin n`. -/
noncomputable def restrictGame (G : KeyedGame (ℕ × Q) A) (n : ℕ) :
    KeyedGame (Fin n × Q) A where
  Key := G.Key
  State := G.State
  keyDist := G.keyDist
  oracle k s d := G.oracle k s (d.1.val, d.2)
  init := G.init

/-- The left game of the multi-instance pair: all `n` sessions run `G₀`. -/
noncomputable def instL (G₀ G₁ : KeyedGame Q A) (n : ℕ) : KeyedGame (Fin n × Q) A :=
  restrictGame (KeyedGame.hybGame G₀ G₁ 0) n

/-- The right game of the multi-instance pair: all `n` sessions run `G₁`. -/
noncomputable def instR (G₀ G₁ : KeyedGame Q A) (n : ℕ) : KeyedGame (Fin n × Q) A :=
  restrictGame (KeyedGame.hybGame G₀ G₁ n) n

/-- An adversary on `Fin n × Q` as an adversary on `ℕ × Q`. -/
def embedQ {n : ℕ} (B : OracleAdv (Fin n × Q) A Bool) : OracleAdv (ℕ × Q) A Bool :=
  B.mapQuery fun d => (d.1.val, d.2)

/-- The acceptance probability in a restricted game is that of the embedded adversary. -/
theorem accept_restrictGame (G : KeyedGame (ℕ × Q) A) (n : ℕ)
    (B : OracleAdv (Fin n × Q) A Bool) : (restrictGame G n).accept B = G.accept (embedQ B) := by
  simp only [KeyedGame.accept, restrictGame, embedQ, OracleAdv.run_mapQuery]

/-- **Hybrid over the sessions.** The advantage of `B` between the left and right multi-instance
games is at most the sum over the sessions `j < n` of the advantages between `G₀` and `G₁` of
the session reductions. -/
theorem advantage_inst_le (G₀ G₁ : KeyedGame Q A) (n : ℕ) (B : OracleAdv (Fin n × Q) A Bool) :
    KeyedGame.advantage (instL G₀ G₁ n) (instR G₀ G₁ n) B ≤
      ∑ j ∈ Finset.range n,
        KeyedGame.advantage G₀ G₁ (KeyedGame.sessReduction G₀ G₁ j (embedQ B)) := by
  simp only [KeyedGame.advantage, instL, instR, accept_restrictGame]
  refine (absDiff_le_sum_range
    (fun i => (KeyedGame.hybGame G₀ G₁ i).accept (embedQ B)) n).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun j _ => KeyedGame.advantage_hybGame G₀ G₁ j (embedQ B)

/-! ## Replacing one coordinate of independent draws -/

section PiFin

variable {α : Type}

/-- Replacing one coordinate of independent identically distributed draws by a fresh draw does
not change the distribution. -/
theorem piFin_constUpdate (d : PMF α) : ∀ {m : ℕ} (i : Fin m),
    (PMF.piFin fun _ : Fin m => d).bind
        (fun v => d.bind fun a => PMF.pure (Function.update v i a)) =
      PMF.piFin fun _ : Fin m => d
  | 0, i => i.elim0
  | m + 1, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [PMF.piFin, PMF.bind_bind, PMF.pure_bind, Fin.update_cons_zero]
      rw [PMF.bind_const]
      exact PMF.bind_comm _ _ _
    · simp only [PMF.piFin, PMF.bind_bind, PMF.pure_bind, ← Fin.cons_update]
      rw [show (Fin.tail fun _ : Fin (m + 1) => d) = fun _ : Fin m => d from rfl]
      congr 1
      funext a
      conv_rhs => rw [← piFin_constUpdate d j]
      simp only [PMF.bind_bind, PMF.pure_bind]

/-- A bind over independent draws may resample one coordinate. -/
theorem bind_piFin_update {β : Type} (d : PMF α) {m : ℕ} (i : Fin m)
    (g : (Fin m → α) → PMF β) :
    (PMF.piFin fun _ : Fin m => d).bind g =
      (PMF.piFin fun _ : Fin m => d).bind fun v => d.bind fun a => g (Function.update v i a) := by
  conv_lhs => rw [← piFin_constUpdate d i]
  simp only [PMF.bind_bind, PMF.pure_bind]

/-- Every coordinate of a tuple in the support of independent draws is in the support of its
draw. -/
theorem mem_support_piFin {n : ℕ} {p : Fin n → PMF α} {v : Fin n → α}
    (h : v ∈ (PMF.piFin p).support) (i : Fin n) : v i ∈ (p i).support := by
  rw [PMF.mem_support_iff, PMF.piFin_apply] at h
  rw [PMF.mem_support_iff]
  exact fun h0 => h (Finset.prod_eq_zero (Finset.mem_univ i) h0)

end PiFin

/-- An embedded adversary asks as many queries as the adversary. -/
theorem isQueryBound_embedQ {n : ℕ} {B : OracleAdv (Fin n × Q) A Bool} {q : ℕ}
    (hB : B.IsQueryBound q) : (embedQ B).IsQueryBound q :=
  OracleAdv.isQueryBound_mapQuery _ hB

/-- A session reduction asks at most as many queries as the adversary. -/
theorem isQueryBound_sessReduction (G₀ G₁ : KeyedGame Q A) (j : ℕ) {B : OracleAdv (ℕ × Q) A Bool}
    {q : ℕ} (hB : B.IsQueryBound q) : (KeyedGame.sessReduction G₀ G₁ j B).IsQueryBound q := by
  have himpl : ∀ (s : ℕ → KeyedGame.SessSt G₀ G₁) (d : ℕ × Q),
      (KeyedGame.sessImpl (KeyedGame.hybOrc G₀ G₁ j) j s d).IsQueryBound 1 := by
    intro s d
    simp only [KeyedGame.sessImpl]
    split_ifs
    · exact fun _ => trivial
    · exact fun _ => trivial
  have h := OracleAdv.isQueryBound_simulate_mul himpl hB (fun _ => (none, none))
  rw [Nat.mul_one] at h
  have hb := OracleAdv.isQueryBound_bind h (f := fun x => OracleAdv.ret x.1) (n := 0)
    (fun _ => trivial)
  simpa [KeyedGame.sessReduction, KeyedGame.sessRed] using hb

/-! ## Multi-instance games with all keys drawn at the start -/

section Eager

/-- The sessions of `G` with their keys drawn at the start. -/
noncomputable abbrev eagerSess (G : KeyedGame Q A) (n : ℕ) : KeyedGame (Fin n × Q) A where
  Key := Fin n → G.Key
  State := Fin n → G.State
  keyDist := PMF.piFin fun _ => G.keyDist
  oracle κ s d := (G.oracle (κ d.1) (s d.1) d.2).map fun x => (x.1, Function.update s d.1 x.2)
  init _ := G.init

/-- The key of session `i`: the sampled one when the session has a key, the draw `κ i` otherwise. -/
def mergeK {S : Type} {G : KeyedGame Q A} {n : ℕ} (view : S → Option (G.Key × G.State))
    (κ : Fin n → G.Key) (s : ℕ → S) (i : Fin n) : G.Key :=
  match view (s i.val) with
  | some x => x.1
  | none => κ i

/-- The state of session `i`: the state of the session when it has one, the initial one
otherwise. -/
def mergeS {S : Type} {G : KeyedGame Q A} {n : ℕ} (view : S → Option (G.Key × G.State))
    (s : ℕ → S) (i : Fin n) : G.State :=
  match view (s i.val) with
  | some x => x.2
  | none => G.init

/-- **Lazy and eager keys of sessions.** The run of the session oracle with lazily drawn keys
from a state is the average over independent keys of the run of the eager oracle, with the keys
already drawn in place. -/
theorem run_restrict_eager {S : Type} (G : KeyedGame Q A) (n : ℕ)
    (orc : ℕ → S → Q → PMF (A × S)) (view : S → Option (G.Key × G.State))
    (put : S → G.Key × G.State → S) (hview : ∀ s x, view (put s x) = some x)
    (horc : ∀ j, j < n → ∀ s q,
      orc j s q = (G.lazyOracle (view s) q).map fun x => (x.1, put s x.2))
    (B : OracleAdv (Fin n × Q) A Bool) (s : ℕ → S) :
    (OracleAdv.run (fun m (d : Fin n × Q) => KeyedGame.multiOracle orc m (d.1.val, d.2)) B s).map
        Prod.fst =
      (PMF.piFin fun _ : Fin n => G.keyDist).bind fun κ =>
        (OracleAdv.run ((eagerSess G n).oracle (mergeK view κ s)) B (mergeS view s)).map
          Prod.fst := by
  induction B generalizing s with
  | ret a =>
    simp only [OracleAdv.run_ret, PMF.pure_map]
    exact (PMF.bind_const _ _).symm
  | rand p k ih =>
    simp only [OracleAdv.run_rand, PMF.map_bind, ih]
    exact PMF.bind_comm _ _ _
  | query d k ih =>
    rcases d with ⟨j, q⟩
    cases hv : view (s j.val) with
    | some x =>
      obtain ⟨k₀, t⟩ := x
      have hO : KeyedGame.multiOracle orc s (j.val, q) =
          (G.oracle k₀ t q).map fun y =>
            (y.1, Function.update s j.val (put (s j.val) (k₀, y.2))) := by
        simp [KeyedGame.multiOracle, horc j.val j.isLt, hv, KeyedGame.lazyOracle, PMF.map_comp,
          Function.comp_def]
      have hk : ∀ (κ : Fin n → G.Key) (y : G.State),
          mergeK view κ (Function.update s j.val (put (s j.val) (k₀, y))) = mergeK view κ s := by
        intro κ y
        funext i
        by_cases hi : i.val = j.val
        · have hij : i = j := Fin.ext hi
          subst hij
          simp [mergeK, hview, hv]
        · simp [mergeK, Function.update_of_ne hi]
      have hst : ∀ y : G.State,
          (mergeS view (Function.update s j.val (put (s j.val) (k₀, y))) : Fin n → G.State) =
            Function.update (mergeS view s) j y := by
        intro y
        funext i
        by_cases hi : i.val = j.val
        · have hij : i = j := Fin.ext hi
          subst hij
          simp [mergeS, hview]
        · have hij : i ≠ j := fun h => hi (congrArg _ h)
          simp [mergeS, Function.update_of_ne hi, Function.update_of_ne hij]
      have hKj : ∀ κ : Fin n → G.Key, mergeK view κ s j = k₀ := fun κ => by simp [mergeK, hv]
      have hSj : (mergeS view s j : G.State) = t := by simp [mergeS, hv]
      simp only [OracleAdv.run_query, hO, PMF.map_bind, PMF.bind_map, Function.comp_def, hKj, hSj]
      simp only [ih, hk, hst]
      exact PMF.bind_comm _ _ _
    | none =>
      have hO : KeyedGame.multiOracle orc s (j.val, q) =
          G.keyDist.bind fun k₀ => (G.oracle k₀ G.init q).map fun y =>
            (y.1, Function.update s j.val (put (s j.val) (k₀, y.2))) := by
        simp [KeyedGame.multiOracle, horc j.val j.isLt, hv, KeyedGame.lazyOracle, PMF.map_bind,
          PMF.map_comp, Function.comp_def]
      have hk : ∀ (κ : Fin n → G.Key) (a : G.Key) (y : G.State),
          mergeK view κ (Function.update s j.val (put (s j.val) (a, y))) =
            Function.update (mergeK view κ s) j a := by
        intro κ a y
        funext i
        by_cases hi : i.val = j.val
        · have hij : i = j := Fin.ext hi
          subst hij
          simp [mergeK, hview]
        · have hij : i ≠ j := fun h => hi (congrArg _ h)
          simp [mergeK, Function.update_of_ne hi, Function.update_of_ne hij]
      have hk' : ∀ (κ : Fin n → G.Key) (a : G.Key),
          mergeK view (Function.update κ j a) s = Function.update (mergeK view κ s) j a := by
        intro κ a
        funext i
        by_cases hij : i = j
        · subst hij
          simp [mergeK, hv]
        · simp [mergeK, Function.update_of_ne hij]
      have hst : ∀ (a : G.Key) (y : G.State),
          (mergeS view (Function.update s j.val (put (s j.val) (a, y))) : Fin n → G.State) =
            Function.update (mergeS view s) j y := by
        intro a y
        funext i
        by_cases hi : i.val = j.val
        · have hij : i = j := Fin.ext hi
          subst hij
          simp [mergeS, hview]
        · have hij : i ≠ j := fun h => hi (congrArg _ h)
          simp [mergeS, Function.update_of_ne hi, Function.update_of_ne hij]
      have hinit : mergeS view s j = (G.init : G.State) := by simp [mergeS, hv]
      rw [bind_piFin_update G.keyDist j]
      simp only [OracleAdv.run_query, hO, PMF.bind_bind, PMF.map_bind, PMF.bind_map,
        Function.comp_def, hk', ih, hk, hst, eagerSess, Function.update_self, hinit]
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun a => ?_)
      rw [PMF.bind_comm]

variable (G₀ G₁ : KeyedGame Q A) (n : ℕ) (B : OracleAdv (Fin n × Q) A Bool)

/-- The left multi-instance game accepts as the eager sessions of `G₀`. -/
theorem accept_instL_eq : (instL G₀ G₁ n).accept B = (eagerSess G₀ n).accept B := by
  have h := run_restrict_eager G₀ n (KeyedGame.hybOrc G₀ G₁ 0) Prod.fst
    (fun s x => (some x, s.2)) (fun _ _ => rfl)
    (fun j _ s q => by simp [KeyedGame.hybOrc, KeyedGame.realSess]) B (fun _ => (none, none))
  simp only [KeyedGame.accept, instL, restrictGame, KeyedGame.hybGame, KeyedGame.multiGame,
    PMF.pure_bind, h]
  refine congrFun (congrArg DFunLike.coe (congrArg _ (funext fun κ => ?_))) true
  have hm : mergeK Prod.fst κ (fun _ : ℕ => ((none, none) : KeyedGame.SessSt G₀ G₁)) = κ := by
    funext i; rfl
  have hs : (mergeS Prod.fst (fun _ : ℕ => ((none, none) : KeyedGame.SessSt G₀ G₁)) :
      Fin n → G₀.State) = fun _ => G₀.init := by funext i; rfl
  rw [hm, hs]

/-- The right multi-instance game accepts as the eager sessions of `G₁`. -/
theorem accept_instR_eq : (instR G₀ G₁ n).accept B = (eagerSess G₁ n).accept B := by
  have h := run_restrict_eager G₁ n (KeyedGame.hybOrc G₀ G₁ n) Prod.snd
    (fun s x => (s.1, some x)) (fun _ _ => rfl)
    (fun j hj s q => by simp [KeyedGame.hybOrc, KeyedGame.idealSess, hj]) B (fun _ => (none, none))
  simp only [KeyedGame.accept, instR, restrictGame, KeyedGame.hybGame, KeyedGame.multiGame,
    PMF.pure_bind, h]
  refine congrFun (congrArg DFunLike.coe (congrArg _ (funext fun κ => ?_))) true
  have hm : mergeK Prod.snd κ (fun _ : ℕ => ((none, none) : KeyedGame.SessSt G₀ G₁)) = κ := by
    funext i; rfl
  have hs : (mergeS Prod.snd (fun _ : ℕ => ((none, none) : KeyedGame.SessSt G₀ G₁)) :
      Fin n → G₁.State) = fun _ => G₁.init := by funext i; rfl
  rw [hm, hs]

end Eager

/-! ## Products of draws -/

section PiFinProd

variable {α β : Type}

/-- Independent binds are a bind of independent draws. -/
theorem piFin_bind : ∀ {n : ℕ} (p : Fin n → PMF α) (q : Fin n → α → PMF β),
    PMF.piFin (fun i => (p i).bind (q i)) =
      (PMF.piFin p).bind fun w => PMF.piFin fun i => q i (w i)
  | 0, p, q => by simp [PMF.piFin]
  | n + 1, p, q => by
    have ih := piFin_bind (Fin.tail p) (fun i => q i.succ)
    have htl : (Fin.tail fun i => (p i).bind (q i)) =
        fun i => (Fin.tail p i).bind (q i.succ) := rfl
    simp only [PMF.piFin, PMF.bind_bind, PMF.pure_bind, htl, ih, Fin.cons_zero]
    refine congrArg _ (funext fun a => ?_)
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun w => ?_)
    have htl' : (Fin.tail fun i => q i ((Fin.cons a w : Fin (n + 1) → α) i)) =
        fun i => q i.succ (w i) := rfl
    rw [htl']

/-- Independent point masses are the point mass of the tuple. -/
theorem piFin_pure : ∀ {n : ℕ} (v : Fin n → α), PMF.piFin (fun i => PMF.pure (v i)) = PMF.pure v
  | 0, v => by simp only [PMF.piFin]; congr 1; funext i; exact i.elim0
  | n + 1, v => by
    have ih := piFin_pure (Fin.tail v)
    have htl : (Fin.tail fun i => PMF.pure (v i)) = fun i => PMF.pure (Fin.tail v i) := rfl
    simp only [PMF.piFin, PMF.pure_bind, htl, ih]
    congr 1
    exact Fin.cons_self_tail v

/-- Independent uniform draws are the uniform draw of the tuple. -/
theorem piFin_uniform [Fintype α] [Nonempty α] (n : ℕ) :
    (PMF.piFin fun _ : Fin n => PMF.uniformFintype α) = PMF.uniformFintype (Fin n → α) := by
  ext v
  rw [PMF.piFin_apply]
  simp only [PMF.uniformFintype_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_pi, Finset.prod_const]
  rw [Nat.cast_pow, ENNReal.inv_pow]

/-- Independent images of uniform draws are the image of the uniform tuple. -/
theorem piFin_uniform_map [Fintype α] [Nonempty α] {n : ℕ} (h : Fin n → α → β) :
    (PMF.piFin fun i => (PMF.uniformFintype α).map (h i)) =
      (PMF.uniformFintype (Fin n → α)).map fun r i => h i (r i) := by
  have h1 : (PMF.piFin fun i => (PMF.uniformFintype α).map (h i)) =
      PMF.piFin fun i => (PMF.uniformFintype α).bind fun a => PMF.pure (h i a) := rfl
  rw [h1, piFin_bind, piFin_uniform]
  simp only [piFin_pure]
  rfl

end PiFinProd

/-- Two reals at absolute difference 0 are equal. -/
theorem accept_eq_of_absDiff_zero {a b : ℝ≥0∞} (h : absDiff a b = 0) : a = b := by
  rw [absDiff] at h
  exact le_antisymm (tsub_eq_zero_iff_le.1 (nonpos_iff_eq_zero.1 (le_sup_left.trans h.le)))
    (tsub_eq_zero_iff_le.1 (nonpos_iff_eq_zero.1 (le_sup_right.trans h.le)))

/-! ## The random function with an eager table -/

section RomEager

variable (M D : Type) [DecidableEq M] [Fintype D] [Nonempty D]

/-- The left side of `rom`: the lazily sampled random function of core. -/
noncomputable abbrev romL : KeyedGame M D :=
  rfKeyedGame M D

variable {M D}

/-- The hash of CryptoVerif over a finite message space: an eagerly sampled function. -/
noncomputable abbrev romEager (M D : Type) [Fintype M] [DecidableEq M] [Fintype D] [Nonempty D] :
    KeyedGame M D :=
  prfKeyedGame fun (f : M → D) d => f d

/-- For a finite message space, the eager hash is equivalent to the lazily sampled one. -/
theorem rom_eager_adv [Fintype M] (B : OracleAdv M D Bool) :
    KeyedGame.advantage (romEager M D) (romL M D) B = 0 := by
  classical
  rw [advantage_prfKeyedGame]
  simp [PRF_q_Advantage, Advantage, CatCrypt.Crypto.Constructions.ECBCPRF.realGame_apply_eq_rfGame]

end RomEager

end CatCrypt.Crypto.CryptoVerifLogic
