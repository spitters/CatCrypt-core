/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.MPCitHTreeGgm
public import CatCryptCore.Crypto.FiatShamirROM.SignerHybridHiddenFlag

/-!
# The hops from the signer with a seed tree to the ideal sampler

The samplers between the real signer of the signature with a seed tree and its ideal sampler
`treeIdeal`. Each repetition of each sampler draws per-repetition data
`V.Open × V.Leaf × S.Share` (the opening, the leaf of the hidden party and the share of the
hidden party) from its own tape, and the views and messages are computed from that data by
`idViews` and `idShares`.

* `treeGgm` draws a uniform opening and a uniform hidden leaf, and expands the hidden leaf.
* `treeMid` draws a uniform opening and two uniform leaves: the view of the hidden party holds
  the second leaf and the share is the expansion of the first one.

The samplers `treeGgm` and `treeMid` differ only at the views of the hidden parties, so they are
coupled up to hidden points, and the hybrid term between them is at most two flag
probabilities, each at most the key terms of the signer.

## Main definitions

* `Protocol.ChalDist` — the distinguishers of the challenge game
* `slotSampler`, `slotRed`, `slotRedW` — the sampler with the data of one slot, and the
  reductions of a slot
* `slotWt`, `slotCond` — the law of the slot of uniform values, and the uniform values of a slot
* `repSampler` — the sampler with per-repetition data computed from a tape
* `repWt` — the law of the hidden party of a repetition
* `treeGgm`, `treeMid` — the intermediate samplers
* `realRep` — the per-repetition data of the real signer
* `hopRed`, `ggmHopDist`, `midHopDist` — the reductions of the hops at one slot

## Main statements

* `Params5.attemptOf_hidAgreeAt` — attempts whose views differ only at the hidden parties agree
  up to hidden points
* `treeGgm_hidCoupledAt_treeMid` — the coupling of `treeGgm` and `treeMid`
* `hybFlagProb_le_keyTerm` — the flag probability of a hybrid game at a tape sampler
* `chalGame_witSampler_eq_repSampler` — the real signer has the challenge games of a sampler of
  per-repetition data
* `advantage_chalGame_slotSampler_le` — the hybrid over the slots
* `advantage_chalGame_slotSampler_le_wt` — the slot hybrid weighted by the law of the slot, when
  the slot depends on the values only
* `advantage_chalGame_repSampler_le` — the hybrid over the repetitions of two samplers, weighted
  by the law `repWt` of the hidden party of each repetition
* `tree_eufcma_le_ggm` — EUF-CMA of the signature with a GGM seed tree, as advantages of
  explicit reductions plus statistical and key terms
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM.MPCitH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.FiatShamirROM
open scoped ENNReal

namespace Params5

variable (P : Params5) (M : Type) [DecidableEq M]

/-- Attempts with equal views, messages and encoded openings are equal. -/
theorem attemptOf_congr {y : P.D.Y} {m : M}
    {vf vf' : Fin P.T → Fin (P.D.K + 1) → P.Salt × P.D.View}
    {mf mf' : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.Msg}
    {oe oe' : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.OpenEnc}
    (h₁ : vf = vf') (h₂ : mf = mf') (h₃ : oe = oe') :
    P.attemptOf M y m vf mf oe = P.attemptOf M y m vf' mf' oe' := by
  subst h₁ h₂ h₃
  rfl

/-- **Attempts with views that differ only at the hidden parties agree up to hidden points.**
The entries are all programmed, so the values of the attempts are `e`; the signature and the
public points read only the views of the opened parties. -/
theorem attemptOf_hidAgreeAt (y : P.D.Y) (m : M)
    (vf₁ vf₂ : Fin P.T → Fin (P.D.K + 1) → P.Salt × P.D.View)
    (mf : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.Msg)
    (oe : (Fin P.T → P.D.Chal) → Fin P.T → Fin (P.D.K + 1) → P.D.OpenEnc) (e : P.Vals)
    (h : ∀ j p, p ≠ P.hidOf e j → vf₁ j p = vf₂ j p) :
    (P.attemptOf M y m vf₁ mf oe).HidAgreeAt e (P.attemptOf M y m vf₂ mf oe) := by
  refine ⟨fun v i hi => ?_, fun look => ?_⟩
  · simp at hi
  · rw [attemptOf_vals]
    refine ⟨rfl, ?_, fun i hi => ?_⟩
    · simp only [attemptOf, sigOf]
      grind [Fin.succAbove_ne]
    · simp only [attemptOf] at hi ⊢
      unfold pubOf at hi
      unfold keyOf
      split
      · grind
      · rfl

end Params5

/-! ## Mixtures of oracles against one query -/

/-- A run of an adversary that asks no query does not depend on the oracle. -/
theorem run_congr_of_isQueryBound_zero {D R α St : Type} (O O' : St → D → PMF (R × St))
    {A : OracleAdv D R α} (hA : A.IsQueryBound 0) (s : St) :
    OracleAdv.run O A s = OracleAdv.run O' A s := by
  induction A generalizing s with
  | ret a => rfl
  | rand p k ih => simp only [OracleAdv.run_rand, fun b => ih b (hA b)]
  | query d k ih => exact hA.elim

/-- **A run against a mixture of oracles with at most one query** is the mixture of the runs:
an oracle whose answer distribution is `μ.bind (fun z => Oz z s d)` at every state and query
can draw `z` before the run. -/
theorem run_mix_of_isQueryBound_one {D R α St Z : Type} (μ : PMF Z) (O : St → D → PMF (R × St))
    (Oz : Z → St → D → PMF (R × St)) (hO : ∀ s d, O s d = μ.bind fun z => Oz z s d)
    {A : OracleAdv D R α} (hA : A.IsQueryBound 1) (s : St) :
    OracleAdv.run O A s = μ.bind fun z => OracleAdv.run (Oz z) A s := by
  induction A generalizing s with
  | ret a => simp
  | rand p k ih =>
    simp only [OracleAdv.run_rand, fun b => ih b (hA b)]
    exact PMF.bind_comm _ _ _
  | query d k ih =>
    simp only [OracleAdv.run_query, hO, PMF.bind_bind]
    grind only [OracleAdv.IsQueryBound.eq_def, PMF.bind_congr_support,
      run_congr_of_isQueryBound_zero, #3ba6]

section ChalMix

variable {G : Protocol}

/-- **The challenge game at a mixture of samplers** is the mixture of the challenge games, for a
distinguisher that asks the challenge oracle at most once. -/
theorem chalGame_mix {Z : Type} (μ : PMF Z) (D : G.Sampler) (Dz : Z → G.Sampler)
    (hD : ∀ xw m e, D xw m e = μ.bind fun z => Dz z xw m e)
    (B : G.Stmt × G.Wit → OracleAdv (G.Msg × (G.Tables × Bool)) (G.Answer × (G.Tables × Bool))
      Bool)
    (hB : ∀ xw, (B xw).IsQueryBound 1) :
    chalGame D B = (liftPMF μ).bind fun z => chalGame (Dz z) B := by
  unfold chalGame
  rw [liftPMF_bind_liftPMF]
  congr 1
  have hO : ∀ xw s q, chalOracle D xw s q = μ.bind fun z => chalOracle (Dz z) xw s q := by
    intro xw s q
    simp only [chalOracle, attSign, hD, PMF.map_bind]
    exact PMF.bind_comm _ _ _
  simp only [run_mix_of_isQueryBound_one μ _ _ (hO _) (hB _), PMF.map_bind]
  exact PMF.bind_comm _ _ _

/-- The advantage between the challenge games of two mixtures of one sampler family is the
advantage of the reduction `z ↦ chalGame (Dz z) B` between the two mixing laws. -/
theorem advantage_chalGame_mix {Z : Type} (μ₁ μ₂ : PMF Z) (D₁ D₂ : G.Sampler)
    (Dz : Z → G.Sampler) (h₁ : ∀ xw m e, D₁ xw m e = μ₁.bind fun z => Dz z xw m e)
    (h₂ : ∀ xw m e, D₂ xw m e = μ₂.bind fun z => Dz z xw m e)
    (B : G.Stmt × G.Wit → OracleAdv (G.Msg × (G.Tables × Bool)) (G.Answer × (G.Tables × Bool))
      Bool)
    (hB : ∀ xw, (B xw).IsQueryBound 1) :
    Advantage (chalGame D₁ B) (chalGame D₂ B) =
      AdvantageA (liftPMF μ₁) (liftPMF μ₂) fun z => chalGame (Dz z) B := by
  rw [chalGame_mix μ₁ D₁ Dz h₁ B hB, chalGame_mix μ₂ D₂ Dz h₂ B hB]
  rfl

end ChalMix

/-- **Splitting one coordinate of a uniform tape.** A map of a uniform tape that reads the
coordinate `i` only through its first argument is the mixture over that coordinate. -/
theorem uniform_map_split {ι Y Sg β : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [Nonempty Y]
    [Fintype Sg] [Nonempty Sg] (i : ι) (Φ : Y → (ι → Y) × Sg → β)
    (hΦ : ∀ y a y' s, Φ y (Function.update a i y', s) = Φ y (a, s)) :
    (PMF.uniformFintype ((ι → Y) × Sg)).map (fun r => Φ (r.1 i) r) =
      (PMF.uniformFintype Y).bind fun y => (PMF.uniformFintype ((ι → Y) × Sg)).map (Φ y) := by
  rw [PMF.uniform_prod_eq_bind, PMF.map_bind]
  conv_lhs => rw [← CatCrypt.Crypto.Constructions.ECBCPRF.uniform_bind_update i]
  simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def,
    Function.update_self, hΦ]
  exact PMF.bind_comm _ _ _

end CatCrypt.Crypto.FiatShamirROM.MPCitH

namespace CatCrypt.Crypto.FiatShamirROM

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open scoped ENNReal

/-- The distinguishers of the challenge game of `G`. -/
abbrev Protocol.ChalDist (G : Protocol) : Type 1 :=
  G.Stmt × G.Wit → OracleAdv (G.Msg × (G.Tables × Bool)) (G.Answer × (G.Tables × Bool)) Bool

/-! ## The hybrid over the slots -/

section Slot

variable {G : Protocol} {ι Dat : Type} [Fintype ι] [DecidableEq ι]

/-- The sampler that draws the data of an attempt from the law `Λ` of the slot `sl` of the
message and the values, and the attempt from `att`. -/
noncomputable def slotSampler (sl : G.Stmt × G.Wit → G.Msg → (Fin G.μ → G.Ch) → ι)
    (att : G.Stmt × G.Wit → G.Msg → (Fin G.μ → G.Ch) → Dat → PMF G.Attempt)
    (Λ : ι → PMF Dat) : G.Sampler :=
  fun xw m e => (Λ (sl xw m e)).bind (att xw m e)

/-- The laws of the `n`-th hybrid: `Λ₂` at the slots of index below `n`, `Λ₁` elsewhere. -/
noncomputable def hybLaw (Λ₁ Λ₂ : ι → PMF Dat) (n : ℕ) : ι → PMF Dat :=
  fun i => if (Fintype.equivFin ι i).val < n then Λ₂ i else Λ₁ i

/-- **The reduction of the slot `i`.** On the data `z` it runs the challenge game of `B` at
the hybrid sampler whose slot `i` holds `z`. -/
noncomputable def slotRed (sl : G.Stmt × G.Wit → G.Msg → (Fin G.μ → G.Ch) → ι)
    (att : G.Stmt × G.Wit → G.Msg → (Fin G.μ → G.Ch) → Dat → PMF G.Attempt)
    (Λ₁ Λ₂ : ι → PMF Dat) (B : G.ChalDist) (i : ι) (z : Dat) : SPComp Bool :=
  chalGame (slotSampler sl att
    (Function.update (hybLaw Λ₁ Λ₂ (Fintype.equivFin ι i).val) i (PMF.pure z))) B

/-- **One step of the hybrid over the slots** is the advantage of `slotRed` between the laws
of the slot. -/
theorem advantage_slotSampler_step (sl : G.Stmt × G.Wit → G.Msg → (Fin G.μ → G.Ch) → ι)
    (att : G.Stmt × G.Wit → G.Msg → (Fin G.μ → G.Ch) → Dat → PMF G.Attempt)
    (Λ₁ Λ₂ : ι → PMF Dat) (B : G.ChalDist) (hB : ∀ xw, (B xw).IsQueryBound 1) (i : ι) :
    Advantage (chalGame (slotSampler sl att (hybLaw Λ₁ Λ₂ (Fintype.equivFin ι i).val)) B)
        (chalGame (slotSampler sl att (hybLaw Λ₁ Λ₂ ((Fintype.equivFin ι i).val + 1))) B) =
      AdvantageA (liftPMF (Λ₁ i)) (liftPMF (Λ₂ i)) (slotRed sl att Λ₁ Λ₂ B i) := by
  refine MPCitH.advantage_chalGame_mix _ _ _ _ _ (fun xw m e => ?_) (fun xw m e => ?_) B hB
  · by_cases hs : sl xw m e = i
    · subst hs
      simp [slotSampler, hybLaw]
    · simp [slotSampler, hybLaw, hs]
  · by_cases hs : sl xw m e = i
    · subst hs
      simp [slotSampler, hybLaw]
    · have hne : (Fintype.equivFin ι (sl xw m e)).val ≠ (Fintype.equivFin ι i).val :=
        fun h => hs ((Fintype.equivFin ι).injective (Fin.ext h))
      simp only [slotSampler, hybLaw, Function.update_of_ne hs]
      have hiff : (Fintype.equivFin ι (sl xw m e)).val < (Fintype.equivFin ι i).val + 1 ↔
          (Fintype.equivFin ι (sl xw m e)).val < (Fintype.equivFin ι i).val := by omega
      simp only [hiff]
      exact (PMF.bind_const _ _).symm

/-- **The hybrid over the slots.** The advantage between the challenge games of two slot
samplers is at most the sum over the slots of the advantages of `slotRed` between the laws. -/
theorem advantage_chalGame_slotSampler_le (sl : G.Stmt × G.Wit → G.Msg → (Fin G.μ → G.Ch) → ι)
    (att : G.Stmt × G.Wit → G.Msg → (Fin G.μ → G.Ch) → Dat → PMF G.Attempt)
    (Λ₁ Λ₂ : ι → PMF Dat) (B : G.ChalDist) (hB : ∀ xw, (B xw).IsQueryBound 1) :
    Advantage (chalGame (slotSampler sl att Λ₁) B) (chalGame (slotSampler sl att Λ₂) B) ≤
      ∑ i, AdvantageA (liftPMF (Λ₁ i)) (liftPMF (Λ₂ i)) (slotRed sl att Λ₁ Λ₂ B i) := by
  have h0 : hybLaw Λ₁ Λ₂ 0 = Λ₁ := by
    funext i
    simp [hybLaw]
  have hN : hybLaw Λ₁ Λ₂ (Fintype.card ι) = Λ₂ := by
    funext i
    simp [hybLaw]
  have htel : ∀ N, Advantage (chalGame (slotSampler sl att (hybLaw Λ₁ Λ₂ 0)) B)
      (chalGame (slotSampler sl att (hybLaw Λ₁ Λ₂ N)) B) ≤
      ∑ n ∈ Finset.range N, Advantage (chalGame (slotSampler sl att (hybLaw Λ₁ Λ₂ n)) B)
        (chalGame (slotSampler sl att (hybLaw Λ₁ Λ₂ (n + 1))) B) := by
    intro N
    induction N with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty]
      exact le_of_eq (Advantage_self _)
    | succ N ih =>
      rw [Finset.sum_range_succ]
      exact (advantage_triangle _ _ _).trans (add_le_add_left ih _)
  have hsum : ∑ n ∈ Finset.range (Fintype.card ι),
      Advantage (chalGame (slotSampler sl att (hybLaw Λ₁ Λ₂ n)) B)
        (chalGame (slotSampler sl att (hybLaw Λ₁ Λ₂ (n + 1))) B) =
      ∑ i, AdvantageA (liftPMF (Λ₁ i)) (liftPMF (Λ₂ i)) (slotRed sl att Λ₁ Λ₂ B i) := by
    rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp (Fintype.equivFin ι).symm]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h := advantage_slotSampler_step sl att Λ₁ Λ₂ B hB ((Fintype.equivFin ι).symm n)
    simpa only [Equiv.apply_symm_apply] using h
  calc _ = Advantage (chalGame (slotSampler sl att (hybLaw Λ₁ Λ₂ 0)) B)
        (chalGame (slotSampler sl att (hybLaw Λ₁ Λ₂ (Fintype.card ι))) B) := by rw [h0, hN]
    _ ≤ _ := htel _
    _ = _ := hsum

/-! ### The slot hybrid weighted by the law of the slot -/

/-- The law of the slot `sl e` of uniform values `e`. -/
noncomputable def slotWt {E : Type} [Fintype E] [Nonempty E] (sl : E → ι) : PMF ι :=
  (PMF.uniformFintype E).map sl

/-- The uniform law on the values of the slot `i`, and the uniform law on all values when no
value has the slot `i`. -/
noncomputable def slotCond {E : Type} [Fintype E] [Nonempty E] (sl : E → ι) (i : ι) : PMF E :=
  if h : ∃ e, sl e = i then
    (PMF.uniformFintype E).filter {e | sl e = i} (by
      obtain ⟨e, he⟩ := h
      exact ⟨e, he, by simp⟩)
  else PMF.uniformFintype E

omit [Fintype ι] in
/-- The law `slotCond` at a slot that some value has (unfolding lemma of `slotCond`). -/
theorem slotCond_of_exists {E : Type} [Fintype E] [Nonempty E] (sl : E → ι) {i : ι}
    (h : ∃ e, sl e = i) :
    slotCond sl i = (PMF.uniformFintype E).filter {e | sl e = i} (by
      obtain ⟨e, he⟩ := h
      exact ⟨e, he, by simp⟩) := by
  simp [slotCond, h]

omit [Fintype ι] in
/-- Uniform values are a slot drawn from `slotWt` and then uniform values of that slot. -/
theorem uniformFintype_eq_bind_slotCond {E : Type} [Fintype E] [Nonempty E] (sl : E → ι) :
    PMF.uniformFintype E = (slotWt sl).bind (slotCond sl) := by
  ext e
  have hS : slotWt sl (sl e) = ∑' a, {a | sl a = sl e}.indicator (PMF.uniformFintype E) a := by
    simp [slotWt, PMF.map_apply, Set.indicator, eq_comm]
  have hS0 : slotWt sl (sl e) ≠ 0 := by
    simp [slotWt]
  rw [PMF.bind_apply, tsum_eq_single (sl e)]
  · rw [slotCond_of_exists sl ⟨e, rfl⟩, PMF.filter_apply, ← hS,
      Set.indicator_of_mem (by simp), mul_left_comm,
      ENNReal.mul_inv_cancel hS0 (PMF.apply_ne_top _ _), mul_one]
  · intro i hi
    by_cases hf : ∃ e', sl e' = i
    · rw [slotCond_of_exists sl hf, PMF.filter_apply,
        Set.indicator_of_notMem (by simpa using Ne.symm hi), zero_mul, mul_zero]
    · have h0 : slotWt sl i = 0 := by
        rw [PMF.apply_eq_zero_iff, slotWt, PMF.support_map]
        rintro ⟨e', -, rfl⟩
        exact hf ⟨e', rfl⟩
      rw [h0, zero_mul]

omit [Fintype ι] in
/-- Values drawn uniformly at a slot of positive weight have that slot. -/
theorem eq_of_mem_support_slotCond {E : Type} [Fintype E] [Nonempty E] (sl : E → ι) {i : ι}
    {e : E} (hi : i ∈ (slotWt sl).support) (he : e ∈ (slotCond sl i).support) : sl e = i := by
  have hne : ∃ e', sl e' = i := by simpa [slotWt, PMF.support_map] using hi
  rw [slotCond_of_exists sl hne, PMF.mem_support_filter_iff] at he
  exact he.1

/-- The one-query oracle of the slot `i` with the data `z`: uniform values of the slot `i`,
then an attempt from `att` on the data `z`. -/
noncomputable def slotOracle (sl : (Fin G.μ → G.Ch) → ι)
    (att : G.Stmt × G.Wit → G.Msg → (Fin G.μ → G.Ch) → Dat → PMF G.Attempt) (i : ι) (z : Dat)
    (xw : G.Stmt × G.Wit) :
    Unit → G.Msg × (G.Tables × Bool) → PMF ((G.Answer × (G.Tables × Bool)) × Unit) :=
  fun _ q => ((slotCond sl i).bind fun e =>
    (att xw q.1 e z).map (attSignOut q.2.1 q.2.2 q.1 e)).map fun o => (o, ())

/-- **The reduction of the slot `i`, weighted form.** On the data `z` it runs `B` against the
oracle that answers from uniform values of the slot `i` and the data `z`. -/
noncomputable def slotRedW (sl : (Fin G.μ → G.Ch) → ι)
    (att : G.Stmt × G.Wit → G.Msg → (Fin G.μ → G.Ch) → Dat → PMF G.Attempt) (B : G.ChalDist)
    (i : ι) (z : Dat) : SPComp Bool :=
  liftPMF (G.gen.bind fun xw => (OracleAdv.run (slotOracle sl att i z xw) (B xw) ()).map Prod.fst)

omit [Fintype ι] in
/-- The challenge oracle of a slot sampler whose slot depends on the values only draws the slot
from `slotWt`, the data from the law of the slot, and then answers as `slotOracle`. -/
theorem chalOracle_slotSampler (sl : (Fin G.μ → G.Ch) → ι)
    (att : G.Stmt × G.Wit → G.Msg → (Fin G.μ → G.Ch) → Dat → PMF G.Attempt) (Λ : ι → PMF Dat)
    (xw : G.Stmt × G.Wit) (u : Unit) (q : G.Msg × (G.Tables × Bool)) :
    chalOracle (slotSampler (fun _ _ e => sl e) att Λ) xw u q =
      ((slotWt sl).bind fun i => (Λ i).map (Prod.mk i)).bind fun p =>
        slotOracle sl att p.1 p.2 xw u q := by
  simp only [chalOracle, attSign, slotSampler, slotOracle]
  rw [uniformFintype_eq_bind_slotCond sl]
  simp only [PMF.bind_bind, PMF.map_bind, PMF.bind_map, Function.comp_def]
  refine PMF.bind_congr_support _ _ _ fun i hi => ?_
  have h : ∀ e ∈ (slotCond sl i).support, ((Λ (sl e)).bind fun z =>
      PMF.map (fun o => (o, ())) (PMF.map (attSignOut q.2.1 q.2.2 q.1 e) (att xw q.1 e z))) =
      (Λ i).bind fun z =>
        PMF.map (fun o => (o, ())) (PMF.map (attSignOut q.2.1 q.2.2 q.1 e) (att xw q.1 e z)) :=
    fun e he => by rw [eq_of_mem_support_slotCond sl hi he]
  rw [PMF.bind_congr_support _ _ _ h]
  exact PMF.bind_comm _ _ _

/-- The advantage between two mixtures over one law is at most the expectation of the
advantages of the components. -/
private theorem advantage_liftPMF_bind_le {Z : Type} (w : PMF Z) (g₁ g₀ : Z → PMF Bool) :
    Advantage (liftPMF (w.bind g₁)) (liftPMF (w.bind g₀)) ≤
      ∑' i, w i * Advantage (liftPMF (g₁ i)) (liftPMF (g₀ i)) := by
  simp only [Advantage, prTrue_liftPMF, PMF.bind_apply]
  have key : ∀ (a b : Z → ℝ≥0∞), ∑' i, w i * a i - ∑' i, w i * b i ≤
      ∑' i, w i * ((a i - b i) ⊔ (b i - a i)) := by
    intro a b
    rw [tsub_le_iff_left, ← tsum_add]
    refine tsum_le_tsum fun i => ?_
    rw [← mul_add]
    gcongr
    calc a i ≤ (a i - b i) + b i := le_tsub_add
      _ ≤ _ := by rw [add_comm]; gcongr; exact le_sup_left
  exact max_le (key _ _) ((key _ _).trans (le_of_eq (tsum_congr fun i => by rw [max_comm])))

/-- **The weighted slot hybrid.** When the slot depends on the values only, the advantage between
the challenge games of two slot samplers is at most the sum over the slots `i` of the weight
`slotWt sl i` times the advantage of `slotRedW` between the laws of the slot `i`. -/
theorem advantage_chalGame_slotSampler_le_wt (sl : (Fin G.μ → G.Ch) → ι)
    (att : G.Stmt × G.Wit → G.Msg → (Fin G.μ → G.Ch) → Dat → PMF G.Attempt)
    (Λ₁ Λ₂ : ι → PMF Dat) (B : G.ChalDist) (hB : ∀ xw, (B xw).IsQueryBound 1) :
    Advantage (chalGame (slotSampler (fun _ _ e => sl e) att Λ₁) B)
        (chalGame (slotSampler (fun _ _ e => sl e) att Λ₂) B) ≤
      ∑ i, slotWt sl i * AdvantageA (liftPMF (Λ₁ i)) (liftPMF (Λ₂ i)) (slotRedW sl att B i) := by
  have hG : ∀ Λ : ι → PMF Dat, chalGame (slotSampler (fun _ _ e => sl e) att Λ) B =
      liftPMF ((slotWt sl).bind fun i => (Λ i).bind fun z => G.gen.bind fun xw =>
        (OracleAdv.run (slotOracle sl att i z xw) (B xw) ()).map Prod.fst) := by
    intro Λ
    unfold chalGame
    congr 1
    have hx : ∀ xw, (OracleAdv.run (chalOracle (slotSampler (fun _ _ e => sl e) att Λ) xw)
        (B xw) ()).map Prod.fst = ((slotWt sl).bind fun i => (Λ i).map (Prod.mk i)).bind
          fun p => (OracleAdv.run (slotOracle sl att p.1 p.2 xw) (B xw) ()).map Prod.fst := by
      intro xw
      rw [MPCitH.run_mix_of_isQueryBound_one _ _ _
        (fun u q => chalOracle_slotSampler sl att Λ xw u q) (hB xw), PMF.map_bind]
    simp only [hx]
    rw [PMF.bind_comm G.gen]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [hG Λ₁, hG Λ₂]
  refine (advantage_liftPMF_bind_le _ _ _).trans (le_of_eq ?_)
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold AdvantageA slotRedW
  rw [liftPMF_bind_liftPMF, liftPMF_bind_liftPMF]

end Slot

time_cert_try derive_reduction slotRed
time_cert_try derive_reduction slotRedW

end CatCrypt.Crypto.FiatShamirROM

namespace CatCrypt.Crypto.FiatShamirROM.MPCitH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.FiatShamirROM
open scoped ENNReal

section Tree

variable (S : SDecomp) (V : AboVC (S.k + 1)) (expand : V.Leaf → S.Share)
  (T : ℕ) (Salt Dig : Type) [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Dig] [Nonempty Dig] [DecidableEq Dig] (M : Type) [DecidableEq M]

/-- The sampler whose repetition `j` with hidden party `c` has the per-repetition data
`g j c (a j)` from the tape `a : Fin T → Y`: the views are `idViews` and the messages are those
of `idShares` of the data. -/
noncomputable def repSampler (Y : Type) [Fintype Y] [Nonempty Y]
    (g : Fin T → Fin (S.k + 2) → Y → V.Open × V.Leaf × S.Share) :
    ((treeParams5 S V expand T Salt Dig).protocol M).Sampler :=
  (treeParams5 S V expand T Salt Dig).tapeSampler M (Fin T → Y)
    (fun w c a j p => idViews expand w (c j) (g j (c j) (a j)) p)
    (fun w c a chs j _ => S.msg w (idShares expand (c j) (g j (c j) (a j))) (chs j))
    (fun w c a _ j _ => ((g j (c j) (a j)).1, S.aux w (idShares expand (c j) (g j (c j) (a j)))))

/-- The encoded openings of `repSampler` decode to its opened views. -/
theorem repSampler_dec (Y : Type)
    (g : Fin T → Fin (S.k + 2) → Y → V.Open × V.Leaf × S.Share) :
    (treeParams5 S V expand T Salt Dig).TapeDec (Fin T → Y)
      (fun w c a j p => idViews expand w (c j) (g j (c j) (a j)) p)
      (fun w c a _ j _ => ((g j (c j) (a j)).1,
        S.aux w (idShares expand (c j) (g j (c j) (a j))))) := by
  intro w c a chs j i
  exact Prod.ext (Fin.insertNth_apply_succAbove (α := fun _ => V.Leaf) _ _ _ _) rfl

/-- The per-repetition data of `treeGgm`: the hidden leaf `q.2.1` and its expansion. -/
def ggmRep (q : V.Open × V.Leaf × V.Leaf) : V.Open × V.Leaf × S.Share :=
  (q.1, q.2.1, expand q.2.1)

/-- The per-repetition data of `treeMid`: the hidden leaf `q.2.2` and the expansion of
`q.2.1`. -/
def midRep (q : V.Open × V.Leaf × V.Leaf) : V.Open × V.Leaf × S.Share :=
  (q.1, q.2.2, expand q.2.1)

/-- The sampler with a uniform opening and a uniform hidden leaf whose expansion is the share
of the hidden party. -/
noncomputable def treeGgm : ((treeParams5 S V expand T Salt Dig).protocol M).Sampler :=
  repSampler S V expand T Salt Dig M (V.Open × V.Leaf × V.Leaf) fun _ _ => ggmRep S V expand

/-- The sampler with a uniform opening and two uniform leaves: the view of the hidden party
holds the second leaf and the share of the hidden party is the expansion of the first. -/
noncomputable def treeMid : ((treeParams5 S V expand T Salt Dig).protocol M).Sampler :=
  repSampler S V expand T Salt Dig M (V.Open × V.Leaf × V.Leaf) fun _ _ => midRep S V expand

/-- The views of `ggmRep` and `midRep` agree at the opened parties. -/
theorem idViews_ggmRep_midRep (x : S.X) (c : Fin (S.k + 2)) (q : V.Open × V.Leaf × V.Leaf)
    (p : Fin (S.k + 2)) (hp : p ≠ c) :
    idViews expand x c (ggmRep S V expand q) p = idViews expand x c (midRep S V expand q) p := by
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hp
  simp [idViews, idShares, ggmRep, midRep, Fin.insertNth_apply_succAbove]

/-- **`treeGgm` and `treeMid` are coupled up to hidden points**, by the joint distribution of
the two attempts of one tape. -/
theorem treeGgm_hidCoupledAt_treeMid
    (xw : ((treeParams5 S V expand T Salt Dig).protocol M).Stmt ×
      ((treeParams5 S V expand T Salt Dig).protocol M).Wit) :
    ((treeParams5 S V expand T Salt Dig).protocol M).HidCoupledAt
      (treeGgm S V expand T Salt Dig M) (treeMid S V expand T Salt Dig M) xw := by
  intro m e
  refine ⟨(PMF.uniformFintype ((Fin T → V.Open × V.Leaf × V.Leaf) ×
      (Fin T × Fin (S.k + 2) → Salt))).map fun r =>
      ((treeParams5 S V expand T Salt Dig).attemptOf M xw.1 m
        (fun j p => (r.2 (j, p), idViews expand xw.2
          ((treeParams5 S V expand T Salt Dig).hidOf e j) (ggmRep S V expand (r.1 j)) p))
        (fun chs j _ => S.msg xw.2 (idShares expand
          ((treeParams5 S V expand T Salt Dig).hidOf e j) (ggmRep S V expand (r.1 j))) (chs j))
        (fun _ j _ => ((ggmRep S V expand (r.1 j)).1, S.aux xw.2 (idShares expand
          ((treeParams5 S V expand T Salt Dig).hidOf e j) (ggmRep S V expand (r.1 j))))),
      (treeParams5 S V expand T Salt Dig).attemptOf M xw.1 m
        (fun j p => (r.2 (j, p), idViews expand xw.2
          ((treeParams5 S V expand T Salt Dig).hidOf e j) (midRep S V expand (r.1 j)) p))
        (fun chs j _ => S.msg xw.2 (idShares expand
          ((treeParams5 S V expand T Salt Dig).hidOf e j) (midRep S V expand (r.1 j))) (chs j))
        (fun _ j _ => ((midRep S V expand (r.1 j)).1, S.aux xw.2 (idShares expand
          ((treeParams5 S V expand T Salt Dig).hidOf e j) (midRep S V expand (r.1 j)))))),
    by rw [PMF.map_comp]; rfl, by rw [PMF.map_comp]; rfl, fun p hp => ?_⟩
  simp only [PMF.support_map, Set.mem_image] at hp
  obtain ⟨r, -, rfl⟩ := hp
  exact (treeParams5 S V expand T Salt Dig).attemptOf_hidAgreeAt M _ _ _ _ _ _ e
    fun j p hp => Prod.ext rfl (idViews_ggmRep_midRep S V expand _ _ _ _ hp)

/-- **The flag probability of a hybrid game between the signer and the ideal sampler at a tape
sampler** is at most the key terms of the signer. -/
theorem hybFlagProb_le_keyTerm (hT : 0 < T) (Y : Type) [Fintype Y] [Nonempty Y]
    (g : Fin T → Fin (S.k + 2) → Y → V.Open × V.Leaf × S.Share) (k : ℕ) {qH qS : ℕ}
    (A : ((treeParams5 S V expand T Salt Dig).protocol M).Adversary qH qS) :
    hybFlagProb ((treeParams5 S V expand T Salt Dig).protocol M).witSampler
        (treeIdeal S V expand T Salt Dig M) (repSampler S V expand T Salt Dig M Y g) k A ≤
      (treeParams5 S V expand T Salt Dig).keyTerm qH qS := by
  have hcl := fun xw => Params5.tapeSampler_classes (treeParams5 S V expand T Salt Dig) M
    (Fin T → Y) (fun w c a j p => idViews expand w (c j) (g j (c j) (a j)) p)
    (fun w c a chs j _ => S.msg w (idShares expand (c j) (g j (c j) (a j))) (chs j))
    (fun w c a _ j _ => ((g j (c j) (a j)).1, S.aux w (idShares expand (c j) (g j (c j) (a j)))))
    xw
  have hkb := fun xw => Params5.tapeSampler_keyBound (treeParams5 S V expand T Salt Dig) M
    (Fin T → Y) (fun w c a j p => idViews expand w (c j) (g j (c j) (a j)) p)
    (fun w c a chs j _ => S.msg w (idShares expand (c j) (g j (c j) (a j))) (chs j))
    (fun w c a _ j _ => ((g j (c j) (a j)).1, S.aux w (idShares expand (c j) (g j (c j) (a j)))))
    (repSampler_dec S V expand T Salt Dig Y g) xw
  have hcl' := fun xw => Params5.tapeSampler_classes (treeParams5 S V expand T Salt Dig) M
    (Fin T → V.Open × V.Leaf × S.Share) (fun w c a j p => idViews expand w (c j) (a j) p)
    (fun w c a chs j _ => S.msg w (idShares expand (c j) (a j)) (chs j))
    (fun w c a _ j _ => ((a j).1, S.aux w (idShares expand (c j) (a j)))) xw
  have hkb' := fun xw => Params5.tapeSampler_keyBound (treeParams5 S V expand T Salt Dig) M
    (Fin T → V.Open × V.Leaf × S.Share) (fun w c a j p => idViews expand w (c j) (a j) p)
    (fun w c a chs j _ => S.msg w (idShares expand (c j) (a j)) (chs j))
    (fun w c a _ j _ => ((a j).1, S.aux w (idShares expand (c j) (a j))))
    (treeIdeal_dec S V expand T Salt Dig) xw
  refine (hybFlagProb_le_cls_qH ((treeParams5 S V expand T Salt Dig).classes M) _ _ _ k
    (Γ := fun _ => (treeParams5 S V expand T Salt Dig).gammaCls)
    (fun xw _ => ⟨Protocol.Classes.attClassesAt_wit _ xw, hcl' xw, hcl xw⟩)
    (fun xw _ => ⟨((treeParams5 S V expand T Salt Dig).keyBoundClsAt M hT xw.1
        xw.2).attKeyBoundClsAt_wit,
hkb' xw, hkb xw⟩)
    A).trans ?_
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  exact (treeParams5 S V expand T Salt Dig).keySum_le_keyTerm M qH qS

/-! ## Changing the tape of a sampler -/

/-- A sampler that reads its tape through a map `π` with a uniform image is the sampler of the
image tape. -/
theorem repSampler_congr_tape (Y Y' : Type) [Fintype Y] [Nonempty Y] [Fintype Y'] [Nonempty Y']
    (π : Y' → Y) (hπ : (PMF.uniformFintype Y').map π = PMF.uniformFintype Y)
    (g : Fin T → Fin (S.k + 2) → Y → V.Open × V.Leaf × S.Share) :
    repSampler S V expand T Salt Dig M Y' (fun j c y => g j c (π y)) =
      repSampler S V expand T Salt Dig M Y g := by
  classical
  funext xw m e
  have h0 : PMF.map π (PMF.uniformFintype Y') = PMF.map (fun y => y) (PMF.uniformFintype Y) :=
    hπ.trans (PMF.map_id _).symm
  have h1 : (PMF.uniformFintype (Fin T → Y')).map (fun a j => π (a j)) =
      (PMF.uniformFintype (Fin T → Y)).map (fun a => a) :=
    PMF.map_uniform_pi_congr (ι := Fin T) (fun _ => π) (fun _ => fun y => y) (fun _ => h0)
  have h2 := PMF.map_uniform_prod_fst_congr (S := Fin T × Fin (S.k + 2) → Salt) h1
  have key : ∀ {X : Type} (F : (Fin T → Y) × (Fin T × Fin (S.k + 2) → Salt) → X),
      PMF.map (fun ρ => F (fun j => π (ρ.1 j), ρ.2))
        (PMF.uniformFintype ((Fin T → Y') × (Fin T × Fin (S.k + 2) → Salt))) =
      PMF.map F (PMF.uniformFintype ((Fin T → Y) × (Fin T × Fin (S.k + 2) → Salt))) := by
    intro X F
    calc _ = PMF.map F (PMF.map (fun ρ => (fun j => π (ρ.1 j), ρ.2))
          (PMF.uniformFintype ((Fin T → Y') × (Fin T × Fin (S.k + 2) → Salt)))) :=
          (PMF.map_comp _ _ _).symm
      _ = _ := by rw [h2]; exact congrArg (PMF.map F) (PMF.map_id _)
  unfold repSampler Params5.tapeSampler
  exact key fun r => (treeParams5 S V expand T Salt Dig).attemptOf M xw.1 m
    (fun j p => (r.2 (j, p), idViews expand xw.2
      ((treeParams5 S V expand T Salt Dig).hidOf e j)
      (g j ((treeParams5 S V expand T Salt Dig).hidOf e j) (r.1 j)) p))
    (fun chs j _ => S.msg xw.2 (idShares expand ((treeParams5 S V expand T Salt Dig).hidOf e j)
      (g j ((treeParams5 S V expand T Salt Dig).hidOf e j) (r.1 j))) (chs j))
    (fun _ j _ => ((g j ((treeParams5 S V expand T Salt Dig).hidOf e j) (r.1 j)).1,
      S.aux xw.2 (idShares expand ((treeParams5 S V expand T Salt Dig).hidOf e j)
        (g j ((treeParams5 S V expand T Salt Dig).hidOf e j) (r.1 j)))))

/-- **Splitting the slot `(i, c₀)` of a sampler.** The sampler is the mixture, over the data of
repetition `i` with hidden party `c₀`, of the sampler with that data fixed. -/
theorem repSampler_split (Y : Type) [Fintype Y] [Nonempty Y]
    (g : Fin T → Fin (S.k + 2) → Y → V.Open × V.Leaf × S.Share) (i : Fin T) (c₀ : Fin (S.k + 2))
    (xw : ((treeParams5 S V expand T Salt Dig).protocol M).Stmt ×
      ((treeParams5 S V expand T Salt Dig).protocol M).Wit)
    (m : ((treeParams5 S V expand T Salt Dig).protocol M).Msg)
    (e : Fin ((treeParams5 S V expand T Salt Dig).protocol M).μ →
      ((treeParams5 S V expand T Salt Dig).protocol M).Ch) :
    repSampler S V expand T Salt Dig M Y g xw m e =
      ((PMF.uniformFintype Y).map (g i c₀)).bind fun z =>
        repSampler S V expand T Salt Dig M Y (fun j c y => if j = i ∧ c = c₀ then z else g j c y)
          xw m e := by
  set H := (treeParams5 S V expand T Salt Dig).hidOf e with hH
  by_cases hc : H i = c₀
  · subst hc
    rw [PMF.bind_map]
    let D : Fin T → Y → (Fin T → Y) × (Fin T × Fin (S.k + 2) → Salt) →
        V.Open × V.Leaf × S.Share :=
      fun j y r => if j = i then g i (H i) y else g j (H j) (r.1 j)
    let Φ := fun (y : Y) (r : (Fin T → Y) × (Fin T × Fin (S.k + 2) → Salt)) =>
      (treeParams5 S V expand T Salt Dig).attemptOf M xw.1 m
        (fun j p => (r.2 (j, p), idViews expand xw.2 (H j) (D j y r) p))
        (fun chs j _ => S.msg xw.2 (idShares expand (H j) (D j y r)) (chs j))
        (fun _ j _ => ((D j y r).1, S.aux xw.2 (idShares expand (H j) (D j y r))))
    have hΦ : ∀ y a y' s, Φ y (Function.update a i y', s) = Φ y (a, s) := by
      intro y a y' s
      have hD : ∀ j, D j y (Function.update a i y', s) = D j y (a, s) := by
        intro j
        by_cases h : j = i
        · simp only [D, h, ite_true]
        · simp only [D, h, ite_false, Function.update_of_ne h]
      exact Params5.attemptOf_congr _ M
        (funext fun j => funext fun p => by simp only [hD j])
        (funext fun chs => funext fun j => funext fun _ => by simp only [hD j])
        (funext fun chs => funext fun j => funext fun _ => by simp only [hD j])
    have hsplit := uniform_map_split (ι := Fin T) (Y := Y)
      (Sg := Fin T × Fin (S.k + 2) → Salt) i Φ hΦ
    have hDr : ∀ j r, D j (r.1 i) r = g j (H j) (r.1 j) := by
      intro j r
      by_cases h : j = i
      · subst h; simp only [D, ite_true]
      · simp only [D, h, ite_false]
    have hDz : ∀ j y r, D j y r = (fun j' c' y' =>
        if j' = i ∧ c' = H i then g i (H i) y else g j' c' y')
          j (H j) (r.1 j) := by
      intro j y r
      by_cases h : j = i
      · subst h; simp only [D, ite_true, and_self]
      · simp only [D, h, ite_false, false_and]
    refine Eq.trans ?_ (hsplit.trans ?_)
    · unfold repSampler Params5.tapeSampler
      refine congrArg (fun F => PMF.map F _) (funext fun r => Params5.attemptOf_congr _ M
        (funext fun j => funext fun p => ?_) (funext fun chs => funext fun j => funext fun _ => ?_)
        (funext fun chs => funext fun j => funext fun _ => ?_))
      · exact congrArg (fun d => (r.2 (j, p), idViews expand xw.2 (H j) d p))
          (hDr j r).symm
      · exact congrArg (fun d => S.msg xw.2 (idShares expand (H j) d) (chs j))
          (hDr j r).symm
      · exact congrArg (fun d => (d.1, S.aux xw.2 (idShares expand (H j) d))) (hDr j r).symm
    · refine congrArg (PMF.bind _) (funext fun y => ?_)
      unfold repSampler Params5.tapeSampler
      refine congrArg (fun F => PMF.map F _) (funext fun r => Params5.attemptOf_congr _ M
        (funext fun j => funext fun p => ?_) (funext fun chs => funext fun j => funext fun _ => ?_)
        (funext fun chs => funext fun j => funext fun _ => ?_))
      · exact congrArg (fun d => (r.2 (j, p), idViews expand xw.2 (H j) d p))
          (hDz j y r)
      · exact congrArg (fun d => S.msg xw.2 (idShares expand (H j) d) (chs j))
          (hDz j y r)
      · exact congrArg (fun d => (d.1, S.aux xw.2 (idShares expand (H j) d))) (hDz j y r)
  · have hne : ∀ j, ¬ (j = i ∧ H j = c₀) := fun j h => hc (h.1 ▸ h.2)
    have hcongr : ∀ g' : Fin T → Fin (S.k + 2) → Y → V.Open × V.Leaf × S.Share,
        (∀ j y, g' j (H j) y = g j (H j) y) →
        repSampler S V expand T Salt Dig M Y g' xw m e =
          repSampler S V expand T Salt Dig M Y g xw m e := by
      intro g' h
      unfold repSampler Params5.tapeSampler
      refine congrArg (fun F => PMF.map F _) (funext fun r => Params5.attemptOf_congr _ M
        (funext fun j => funext fun p => ?_) (funext fun chs => funext fun j => funext fun _ => ?_)
        (funext fun chs => funext fun j => funext fun _ => ?_))
      · exact congrArg (fun d => (r.2 (j, p), idViews expand xw.2 (H j) d p)) (h j _)
      · exact congrArg (fun d => S.msg xw.2 (idShares expand (H j) d) (chs j)) (h j _)
      · exact congrArg (fun d => (d.1, S.aux xw.2 (idShares expand (H j) d))) (h j _)
    rw [← PMF.bind_const (PMF.map (g i c₀) (PMF.uniformFintype Y))
      (repSampler S V expand T Salt Dig M Y g xw m e)]
    exact congrArg _ (funext fun z =>
      (hcongr (fun j c y => if j = i ∧ c = c₀ then z else g j c y) fun j y =>
        by split_ifs with hh <;> first | exact absurd hh (hne j) | rfl).symm)

/-! ## The hybrid over the repetitions -/

/-- **A sampler of per-repetition data reads its data map only at the hidden parties**: data
maps that agree at the hidden party of every repetition give the same sampler. -/
theorem repSampler_congr_hid (Y : Type) [Fintype Y] [Nonempty Y]
    (g g' : Fin T → Fin (S.k + 2) → Y → V.Open × V.Leaf × S.Share)
    (xw : ((treeParams5 S V expand T Salt Dig).protocol M).Stmt ×
      ((treeParams5 S V expand T Salt Dig).protocol M).Wit)
    (m : ((treeParams5 S V expand T Salt Dig).protocol M).Msg)
    (e : Fin ((treeParams5 S V expand T Salt Dig).protocol M).μ →
      ((treeParams5 S V expand T Salt Dig).protocol M).Ch)
    (h : ∀ j y, g' j ((treeParams5 S V expand T Salt Dig).hidOf e j) y =
      g j ((treeParams5 S V expand T Salt Dig).hidOf e j) y) :
    repSampler S V expand T Salt Dig M Y g' xw m e =
      repSampler S V expand T Salt Dig M Y g xw m e := by
  unfold repSampler Params5.tapeSampler
  refine congrArg (fun F => PMF.map F _) (funext fun r =>
    Params5.attemptOf_congr _ M
    (funext fun j => funext fun p => ?_) (funext fun chs => funext fun j => funext fun _ => ?_)
    (funext fun chs => funext fun j => funext fun _ => ?_))
  · exact congrArg (fun d => (r.2 (j, p), idViews expand xw.2
      ((treeParams5 S V expand T Salt Dig).hidOf e j) d p)) (h j _)
  · exact congrArg (fun d => S.msg xw.2 (idShares expand
      ((treeParams5 S V expand T Salt Dig).hidOf e j) d) (chs j)) (h j _)
  · exact congrArg (fun d => (d.1, S.aux xw.2 (idShares expand
      ((treeParams5 S V expand T Salt Dig).hidOf e j) d))) (h j _)

variable {Y₁ Y₂ : Type} [Fintype Y₁] [Nonempty Y₁] [Fintype Y₂] [Nonempty Y₂]

/-- The data of the `n`-th hybrid over the repetitions: the repetitions of index below `n` read
`g₂` from the second component of the tape, the others read `g₁` from the first. -/
def hybRep (g₁ : Fin (S.k + 2) → Y₁ → V.Open × V.Leaf × S.Share)
    (g₂ : Fin (S.k + 2) → Y₂ → V.Open × V.Leaf × S.Share) (n : ℕ) :
    Fin T → Fin (S.k + 2) → Y₁ × Y₂ → V.Open × V.Leaf × S.Share :=
  fun j c y => if j.val < n then g₂ c y.2 else g₁ c y.1

/-- The attempt of the `i`-th hybrid whose repetition `i` holds the data `z`. -/
noncomputable def repAtt (g₁ : Fin (S.k + 2) → Y₁ → V.Open × V.Leaf × S.Share)
    (g₂ : Fin (S.k + 2) → Y₂ → V.Open × V.Leaf × S.Share) (i : Fin T)
    (xw : ((treeParams5 S V expand T Salt Dig).protocol M).Stmt ×
      ((treeParams5 S V expand T Salt Dig).protocol M).Wit)
    (m : ((treeParams5 S V expand T Salt Dig).protocol M).Msg)
    (e : Fin ((treeParams5 S V expand T Salt Dig).protocol M).μ →
      ((treeParams5 S V expand T Salt Dig).protocol M).Ch) (z : V.Open × V.Leaf × S.Share) :
    PMF ((treeParams5 S V expand T Salt Dig).protocol M).Attempt :=
  repSampler S V expand T Salt Dig M (Y₁ × Y₂)
    (fun j c y => if j = i then z else hybRep S V T g₁ g₂ i.val j c y) xw m e

/-- The law of the hidden party of the repetition `i` of uniform values: `repWt i c` is the
probability that the challenge hides the party `c` in the repetition `i`. -/
noncomputable def repWt (i : Fin T) : PMF (Fin (S.k + 2)) :=
  slotWt fun e : Fin ((treeParams5 S V expand T Salt Dig).protocol M).μ →
      ((treeParams5 S V expand T Salt Dig).protocol M).Ch =>
    (treeParams5 S V expand T Salt Dig).hidOf e i

/-- **The reduction of the repetition `i` at the hidden party `c`.** On the data `z` it runs
`slotRedW` with the hidden party of the repetition `i` as the slot and the attempt `repAtt`. -/
noncomputable def hopRed (g₁ : Fin (S.k + 2) → Y₁ → V.Open × V.Leaf × S.Share)
    (g₂ : Fin (S.k + 2) → Y₂ → V.Open × V.Leaf × S.Share)
    (B : ((treeParams5 S V expand T Salt Dig).protocol M).ChalDist)
    (i : Fin T) (c : Fin (S.k + 2)) (z : V.Open × V.Leaf × S.Share) : SPComp Bool :=
  slotRedW (G := ((treeParams5 S V expand T Salt Dig).protocol M))
    (fun e => (treeParams5 S V expand T Salt Dig).hidOf e i)
    (repAtt S V expand T Salt Dig M g₁ g₂ i) B c z

/-- A sampler of per-repetition data that agrees with the `i`-th hybrid off the repetition `i`
is the slot sampler of the hidden party of the repetition `i`, with the law of its data at the
repetition `i`. -/
theorem repSampler_eq_slotSampler (g₁ : Fin (S.k + 2) → Y₁ → V.Open × V.Leaf × S.Share)
    (g₂ : Fin (S.k + 2) → Y₂ → V.Open × V.Leaf × S.Share)
    (g : Fin T → Fin (S.k + 2) → Y₁ × Y₂ → V.Open × V.Leaf × S.Share) (i : Fin T)
    (hg : ∀ j, j ≠ i → g j = hybRep S V T g₁ g₂ i.val j)
    (L : Fin (S.k + 2) → PMF (V.Open × V.Leaf × S.Share))
    (hL : ∀ c, (PMF.uniformFintype (Y₁ × Y₂)).map (g i c) = L c) :
    repSampler S V expand T Salt Dig M (Y₁ × Y₂) g =
      slotSampler (fun _ _ e => (treeParams5 S V expand T Salt Dig).hidOf e i)
        (repAtt S V expand T Salt Dig M g₁ g₂ i) L := by
  funext xw m e
  rw [repSampler_split S V expand T Salt Dig M (Y₁ × Y₂) g i
    ((treeParams5 S V expand T Salt Dig).hidOf e i) xw m e]
  unfold slotSampler
  refine (congrArg (fun μ => PMF.bind μ _) (hL _)).trans
    (congrArg (PMF.bind _) (funext fun z => ?_))
  unfold repAtt
  refine repSampler_congr_hid S V expand T Salt Dig M (Y₁ × Y₂) _ _ xw m e fun j y => ?_
  by_cases hj : j = i
  · subst hj
    split_ifs <;> first | rfl | (exfalso; tauto)
  · simp [hj, hg j hj]

/-- **One step of the hybrid over the repetitions.** The advantage between the `i`-th and the
`(i + 1)`-th hybrid is at most the sum over the hidden parties `c` of the weight `repWt i c` times
the advantage of `hopRed` between the laws of the data at `c`. -/
theorem advantage_hybRep_step_le (g₁ : Fin (S.k + 2) → Y₁ → V.Open × V.Leaf × S.Share)
    (g₂ : Fin (S.k + 2) → Y₂ → V.Open × V.Leaf × S.Share)
    (B : ((treeParams5 S V expand T Salt Dig).protocol M).ChalDist)
    (hB : ∀ xw, (B xw).IsQueryBound 1) (i : Fin T) :
    Advantage
        (chalGame (repSampler S V expand T Salt Dig M (Y₁ × Y₂) (hybRep S V T g₁ g₂ i.val)) B)
        (chalGame (repSampler S V expand T Salt Dig M (Y₁ × Y₂)
          (hybRep S V T g₁ g₂ (i.val + 1))) B) ≤
      ∑ c : Fin (S.k + 2), repWt S V expand T Salt Dig M i c *
        AdvantageA (liftPMF ((PMF.uniformFintype Y₁).map (g₁ c)))
          (liftPMF ((PMF.uniformFintype Y₂).map (g₂ c)))
          (hopRed S V expand T Salt Dig M g₁ g₂ B i c) := by
  have h₁ : ∀ c, (PMF.uniformFintype (Y₁ × Y₂)).map (hybRep S V T g₁ g₂ i.val i c) =
      (PMF.uniformFintype Y₁).map (g₁ c) := by
    intro c
    rw [← PMF.map_uniform_prod_fst (B := Y₂) (g₁ c)]
    congr 1
    funext y
    simp [hybRep]
  have h₂ : ∀ c, (PMF.uniformFintype (Y₁ × Y₂)).map (hybRep S V T g₁ g₂ (i.val + 1) i c) =
      (PMF.uniformFintype Y₂).map (g₂ c) := by
    intro c
    rw [← PMF.map_uniform_prod_snd (A := Y₁) (g₂ c)]
    congr 1
    funext y
    simp [hybRep]
  have hg : ∀ j, j ≠ i → hybRep S V T g₁ g₂ (i.val + 1) j = hybRep S V T g₁ g₂ i.val j := by
    intro j hj
    have hv : j.val ≠ i.val := fun h => hj (Fin.ext h)
    funext c y
    simp only [hybRep]
    split_ifs <;> first | rfl | omega
  rw [repSampler_eq_slotSampler S V expand T Salt Dig M g₁ g₂ _ i (fun _ _ => rfl) _ h₁,
    repSampler_eq_slotSampler S V expand T Salt Dig M g₁ g₂ _ i hg _ h₂]
  exact advantage_chalGame_slotSampler_le_wt _ _ _ _ B hB

/-- **The hybrid over the repetitions, weighted by the hidden parties.** The advantage between
the challenge games of two samplers of per-repetition data is at most the sum over the
repetitions `i` and the hidden parties `c` of the probability `repWt i c` that the challenge
hides `c` in the repetition `i`, times the advantage of `hopRed` between the laws of the data. -/
theorem advantage_chalGame_repSampler_le (g₁ : Fin (S.k + 2) → Y₁ → V.Open × V.Leaf × S.Share)
    (g₂ : Fin (S.k + 2) → Y₂ → V.Open × V.Leaf × S.Share)
    (B : ((treeParams5 S V expand T Salt Dig).protocol M).ChalDist)
    (hB : ∀ xw, (B xw).IsQueryBound 1) :
    Advantage (chalGame (repSampler S V expand T Salt Dig M Y₁ fun _ => g₁) B)
        (chalGame (repSampler S V expand T Salt Dig M Y₂ fun _ => g₂) B) ≤
      ∑ i : Fin T, ∑ c : Fin (S.k + 2), repWt S V expand T Salt Dig M i c *
        AdvantageA (liftPMF ((PMF.uniformFintype Y₁).map (g₁ c)))
          (liftPMF ((PMF.uniformFintype Y₂).map (g₂ c)))
          (hopRed S V expand T Salt Dig M g₁ g₂ B i c) := by
  have h0 : repSampler S V expand T Salt Dig M Y₁ (fun _ => g₁) =
      repSampler S V expand T Salt Dig M (Y₁ × Y₂) (hybRep S V T g₁ g₂ 0) := by
    refine (repSampler_congr_tape S V expand T Salt Dig M Y₁ (Y₁ × Y₂) Prod.fst
      (PMF.map_uniform_fst) (fun _ => g₁)).symm.trans ?_
    congr 1
  have hN : repSampler S V expand T Salt Dig M Y₂ (fun _ => g₂) =
      repSampler S V expand T Salt Dig M (Y₁ × Y₂) (hybRep S V T g₁ g₂ T) := by
    refine (repSampler_congr_tape S V expand T Salt Dig M Y₂ (Y₁ × Y₂) Prod.snd
      ((PMF.map_uniform_prod_snd (A := Y₁) (fun y => y)).trans (PMF.map_id _))
      (fun _ => g₂)).symm.trans ?_
    congr 1
    funext j c y
    simp [hybRep, j.isLt]
  have htel : ∀ N, Advantage
      (chalGame (repSampler S V expand T Salt Dig M (Y₁ × Y₂) (hybRep S V T g₁ g₂ 0)) B)
      (chalGame (repSampler S V expand T Salt Dig M (Y₁ × Y₂) (hybRep S V T g₁ g₂ N)) B) ≤
      ∑ n ∈ Finset.range N, Advantage
        (chalGame (repSampler S V expand T Salt Dig M (Y₁ × Y₂) (hybRep S V T g₁ g₂ n)) B)
        (chalGame (repSampler S V expand T Salt Dig M (Y₁ × Y₂)
          (hybRep S V T g₁ g₂ (n + 1))) B) := by
    intro N
    induction N with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty]
      exact le_of_eq (Advantage_self _)
    | succ N ih =>
      rw [Finset.sum_range_succ]
      exact (advantage_triangle _ _ _).trans (add_le_add_left ih _)
  rw [h0, hN]
  refine (htel T).trans ?_
  rw [← Fin.sum_univ_eq_sum_range (fun n => Advantage
    (chalGame (repSampler S V expand T Salt Dig M (Y₁ × Y₂) (hybRep S V T g₁ g₂ n)) B)
    (chalGame (repSampler S V expand T Salt Dig M (Y₁ × Y₂) (hybRep S V T g₁ g₂ (n + 1))) B)) T]
  exact Finset.sum_le_sum fun i _ => advantage_hybRep_step_le S V expand T Salt Dig M g₁ g₂ B hB i

/-! ## The real signer and the hops at the data of one slot -/

/-- The per-repetition data of the real signer for the hidden party `c` at the root `r`: the
opening at `c`, the leaf `c` and its expansion. -/
def realRep (c : Fin (S.k + 2)) (r : V.Root) : V.Open × V.Leaf × S.Share :=
  (V.openAt r c, V.leaf r c, expand (V.leaf r c))

/-- The shares of the data of the real signer are the expansions of the leaves of the root. -/
theorem idShares_realRep (c : Fin (S.k + 2)) (r : V.Root) :
    idShares expand c (realRep S V expand c r) = fun j => expand (V.leaf r j) := by
  funext p
  refine Fin.succAboveCases c ?_ (fun i => ?_) p
  · simp [idShares, realRep]
  · simp [idShares, realRep, V.recon_openAt]

/-- The views of the data of the real signer are the views of the root. -/
theorem idViews_realRep (x : S.X) (c : Fin (S.k + 2)) (r : V.Root) :
    idViews expand x c (realRep S V expand c r) = (treeDecomp S V expand).views x r := by
  funext p
  refine Fin.succAboveCases c ?_ (fun i => ?_) p
  · simp only [idViews, idShares_realRep]
    simp [realRep, treeDecomp]
  · simp only [idViews, idShares_realRep]
    simp [realRep, treeDecomp, V.recon_openAt]

/-- The attempt `a` frozen at the values `e`: at all values, its points, public marks and
answer at `e`. -/
def _root_.CatCrypt.Crypto.FiatShamirROM.Protocol.Attempt.freezeTree
    {G : Protocol} (e : Fin G.μ → G.Ch) (a : G.Attempt) :
    G.Attempt where
  key _ := a.key e
  key_causal _ _ _ _ := rfl
  key_inj _ i j h := a.key_inj e i j h
  pub _ := a.pub e
  sign _ := a.sign e

/-- Attempts with the same points, public marks and answer at `e` have the same frozen
attempt at `e`. -/
theorem _root_.CatCrypt.Crypto.FiatShamirROM.Protocol.Attempt.freezeTree_congr
    {G : Protocol} {e : Fin G.μ → G.Ch}
    {a₁ a₂ : G.Attempt} (hk : a₁.key e = a₂.key e) (hp : a₁.pub e = a₂.pub e)
    (hs : a₁.sign e = a₂.sign e) : a₁.freezeTree e = a₂.freezeTree e := by
  unfold Protocol.Attempt.freezeTree
  congr 1 <;> simp only [hk, hp, hs]

/-- When all entries are programmed, the values of an attempt are the given values. -/
theorem _root_.CatCrypt.Crypto.FiatShamirROM.Protocol.Attempt.vals_of_programmedTree
    {G : Protocol} (hev : ∀ i, G.ev i = false)
    (a : G.Attempt) (look : G.Key → Option G.Ch) (e : Fin G.μ → G.Ch) : a.vals look e = e := by
  unfold Protocol.Attempt.vals
  exact effVec_of_none _ _ a.key_causal e fun i => by simp [hev i]

/-- When all entries are programmed, the signing answer of an attempt is the answer of the
attempt frozen at its values. -/
theorem attSignOut_freezeTree {G : Protocol} (hev : ∀ i, G.ev i = false) (t : G.Tables)
    (b : Bool) (m : G.Msg) (e : Fin G.μ → G.Ch) (a : G.Attempt) :
    attSignOut t b m e (a.freezeTree e) = attSignOut t b m e a := by
  simp only [attSignOut, Protocol.Attempt.vals_of_programmedTree hev]
  rfl

/-- **Samplers with the same frozen attempts have the same challenge games**, when all entries
are programmed. -/
theorem chalGame_congr_freezeTree {G : Protocol} (hev : ∀ i, G.ev i = false)
    {C₁ C₂ : G.Sampler}
    (h : ∀ xw m e, (C₁ xw m e).map (Protocol.Attempt.freezeTree e) =
      (C₂ xw m e).map (Protocol.Attempt.freezeTree e))
    (B : G.ChalDist) : chalGame C₁ B = chalGame C₂ B := by
  have hO : ∀ xw, chalOracle C₁ xw = chalOracle C₂ xw := by
    intro xw
    funext u q
    have hA : ∀ e, (C₁ xw q.1 e).map (attSignOut q.2.1 q.2.2 q.1 e) =
        (C₂ xw q.1 e).map (attSignOut q.2.1 q.2.2 q.1 e) := by
      intro e
      have hf : attSignOut q.2.1 q.2.2 q.1 e =
          attSignOut q.2.1 q.2.2 q.1 e ∘ Protocol.Attempt.freezeTree e :=
        funext fun a => (attSignOut_freezeTree hev _ _ _ _ a).symm
      rw [hf, ← PMF.map_comp, ← PMF.map_comp, h]
    simp only [chalOracle, attSign, hA]
  unfold chalGame
  simp only [hO]

/-- **The real signer has the challenge games of a sampler of per-repetition data**: the data
of a repetition with hidden party `c` is `realRep c` of a uniform root. The signatures of the
two samplers differ at values other than the programmed ones, which the game does not read. -/
theorem chalGame_witSampler_eq_repSampler
    (B : ((treeParams5 S V expand T Salt Dig).protocol M).ChalDist) :
    chalGame ((treeParams5 S V expand T Salt Dig).protocol M).witSampler B =
      chalGame (repSampler S V expand T Salt Dig M V.Root fun _ => realRep S V expand) B := by
  refine chalGame_congr_freezeTree (fun _ => rfl) (fun xw m e => ?_) B
  unfold Protocol.witSampler repSampler Params5.tapeSampler
  rw [PMF.map_comp, PMF.map_comp]
  congr 1
  funext r
  change Protocol.Attempt.freezeTree e (Params5.attemptOf _ M xw.1 m (Params5.vfR _ xw.2 r)
    (Params5.mfR _ xw.2 r) (Params5.oeR _ xw.2 r)) = _
  refine (congrArg (Protocol.Attempt.freezeTree e) (Params5.attemptOf_congr _ M
    (vf' := fun j p => (r.2 (j, p), idViews expand xw.2
      ((treeParams5 S V expand T Salt Dig).hidOf e j) (realRep S V expand
        ((treeParams5 S V expand T Salt Dig).hidOf e j) (r.1 j)) p))
    (mf' := fun chs j _ => S.msg xw.2 (idShares expand
      ((treeParams5 S V expand T Salt Dig).hidOf e j) (realRep S V expand
        ((treeParams5 S V expand T Salt Dig).hidOf e j) (r.1 j))) (chs j))
    (oe' := Params5.oeR _ xw.2 r)
    (funext fun j => funext fun p =>
      congrArg (Prod.mk _) (congrFun (idViews_realRep S V expand xw.2 _ (r.1 j)) p).symm)
    (funext fun chs => funext fun j => funext fun p =>
      congrArg (fun s => S.msg xw.2 s (chs j)) (idShares_realRep S V expand _ (r.1 j)).symm)
    rfl)).trans ?_
  refine Protocol.Attempt.freezeTree_congr rfl rfl ?_
  simp only [Params5.attemptOf, Params5.sigOf, Params5.oeR]
  congr 3
  funext j
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
  exact congrArg (S.aux xw.2) (idShares_realRep S V expand _ (r.1 j)).symm

/-- **The hop from the real data to the GGM data** is the hiding advantage of `V` at the
hidden leaf `c` with the identity expansion. -/
theorem advantageA_realRep_ggmRep (c : Fin (S.k + 2))
    (D : V.Open × V.Leaf × S.Share → SPComp Bool) :
    AdvantageA (liftPMF ((PMF.uniformFintype V.Root).map (realRep S V expand c)))
        (liftPMF ((PMF.uniformFintype (V.Open × V.Leaf × V.Leaf)).map (ggmRep S V expand))) D =
      V.hideAdv id c (fun q => D (q.1, q.2, expand q.2)) := by
  have h1 : liftPMF ((PMF.uniformFintype V.Root).map (realRep S V expand c)) =
      (liftPMF ((PMF.uniformFintype V.Root).map fun r => (V.openAt r c, id (V.leaf r c)))).bind
        fun q => SPComp.pure (q.1, q.2, expand q.2) := by
    rw [liftPMF_bind_pure, PMF.map_comp]
    rfl
  have h2 : liftPMF ((PMF.uniformFintype (V.Open × V.Leaf × V.Leaf)).map (ggmRep S V expand)) =
      (liftPMF (PMF.uniformFintype (V.Open × V.Leaf))).bind
        fun q => SPComp.pure (q.1, q.2, expand q.2) := by
    rw [liftPMF_bind_pure]
    congr 1
    exact PMF.map_uniform_prod_dep_congr (fun o l => (o, l, expand l))
      (f := fun _ (l : V.Leaf × V.Leaf) => l.1) (f' := fun _ (l : V.Leaf) => l)
      (fun _ => PMF.map_uniform_prod_fst (fun l => l))
  rw [h1, h2, CatCrypt.Relational.advantage_factorization]
  unfold AboVC.hideAdv
  simp only [SPComp.pure_bind]

/-- **The hop from the data with two leaves to the ideal data** is the PRG advantage of
`expand` of the reduction `expandRed`. -/
theorem advantageA_midRep_id (D : V.Open × V.Leaf × S.Share → SPComp Bool) :
    AdvantageA
        (liftPMF ((PMF.uniformFintype (V.Open × V.Leaf × V.Leaf)).map (midRep S V expand)))
        (liftPMF ((PMF.uniformFintype (V.Open × V.Leaf × S.Share)).map fun q => q)) D =
      CatCrypt.Examples.PRG.PRG_Adv (expandScheme expand)
        (expandRed (O := V.Open × V.Leaf) fun p => D (p.1.1, p.1.2, p.2)) := by
  let E : (V.Open × V.Leaf) × V.Leaf ≃ V.Open × V.Leaf × V.Leaf :=
    ⟨fun y => (y.1.1, y.2, y.1.2), fun q => ((q.1, q.2.2), q.2.1), fun _ => rfl, fun _ => rfl⟩
  have hX : liftPMF ((PMF.uniformFintype (V.Open × V.Leaf × V.Leaf)).map (midRep S V expand)) =
      ((SPComp.sample ((V.Open × V.Leaf) × V.Leaf)).bind
        fun y => SPComp.pure (y.1, expand y.2)).bind
        fun p => SPComp.pure (p.1.1, p.1.2, p.2) := by
    rw [SPComp.bind_assoc]
    simp only [SPComp.pure_bind]
    rw [sample_eq_liftPMF, liftPMF_bind_pure, ← PMF.uniformFintype_map_equiv E, PMF.map_comp]
    rfl
  have hY : liftPMF ((PMF.uniformFintype (V.Open × V.Leaf × S.Share)).map fun q => q) =
      (liftPMF (PMF.uniformFintype ((V.Open × V.Leaf) × S.Share))).bind
        fun p => SPComp.pure (p.1.1, p.1.2, p.2) := by
    rw [liftPMF_bind_pure, ← PMF.uniformFintype_map_equiv (Equiv.prodAssoc V.Open V.Leaf S.Share),
      PMF.map_comp]
    rfl
  rw [hX, hY, CatCrypt.Relational.advantage_factorization, ← advantageA_sample_expand]
  simp only [SPComp.pure_bind]

/-- **The reduction to the hiding of `V` at the slot `(i, c)`.** On an opening and a leaf it
runs `hopRed` between the real data and the GGM data at the data of that opening, that leaf
and its expansion. -/
noncomputable def ggmHopDist (B : ((treeParams5 S V expand T Salt Dig).protocol M).Stmt ×
      ((treeParams5 S V expand T Salt Dig).protocol M).Wit →
      OracleAdv (((treeParams5 S V expand T Salt Dig).protocol M).Msg ×
        (((treeParams5 S V expand T Salt Dig).protocol M).Tables × Bool))
        (((treeParams5 S V expand T Salt Dig).protocol M).Answer ×
          (((treeParams5 S V expand T Salt Dig).protocol M).Tables × Bool)) Bool)
    (i : Fin T) (c : Fin (S.k + 2)) : V.Open × V.Leaf → SPComp Bool :=
  fun q => hopRed S V expand T Salt Dig M (realRep S V expand) (fun _ => ggmRep S V expand) B i c
    (q.1, q.2, expand q.2)

/-- **The reduction to the PRG `expand` at the slot `(i, c)`.** On an opening, a leaf and a
share it runs `hopRed` between the data with two leaves and the ideal data at that data. -/
noncomputable def midHopDist (B : ((treeParams5 S V expand T Salt Dig).protocol M).Stmt ×
      ((treeParams5 S V expand T Salt Dig).protocol M).Wit →
      OracleAdv (((treeParams5 S V expand T Salt Dig).protocol M).Msg ×
        (((treeParams5 S V expand T Salt Dig).protocol M).Tables × Bool))
        (((treeParams5 S V expand T Salt Dig).protocol M).Answer ×
          (((treeParams5 S V expand T Salt Dig).protocol M).Tables × Bool)) Bool)
    (i : Fin T) (c : Fin (S.k + 2)) : (V.Open × V.Leaf) × S.Share → SPComp Bool :=
  fun p => hopRed S V expand T Salt Dig M (fun _ => midRep S V expand) (fun _ q => q) B i c
    (p.1.1, p.1.2, p.2)

/-- **The hops from the real signer to `treeGgm`.** The advantage between their challenge games
is at most the sum over the repetitions `i` and the hidden parties `c` of the weight `repWt i c`
times the hiding advantage of `V` of the reduction `ggmHopDist`. -/
theorem advantage_chalGame_witSampler_treeGgm_le
    (B : ((treeParams5 S V expand T Salt Dig).protocol M).Stmt ×
      ((treeParams5 S V expand T Salt Dig).protocol M).Wit →
      OracleAdv (((treeParams5 S V expand T Salt Dig).protocol M).Msg ×
        (((treeParams5 S V expand T Salt Dig).protocol M).Tables × Bool))
        (((treeParams5 S V expand T Salt Dig).protocol M).Answer ×
          (((treeParams5 S V expand T Salt Dig).protocol M).Tables × Bool)) Bool)
    (hB : ∀ xw, (B xw).IsQueryBound 1) :
    Advantage (chalGame ((treeParams5 S V expand T Salt Dig).protocol M).witSampler B)
        (chalGame (treeGgm S V expand T Salt Dig M) B) ≤
      ∑ i : Fin T, ∑ c : Fin (S.k + 2), repWt S V expand T Salt Dig M i c *
        V.hideAdv id c (ggmHopDist S V expand T Salt Dig M B i c) := by
  rw [chalGame_witSampler_eq_repSampler]
  refine (advantage_chalGame_repSampler_le S V expand T Salt Dig M (realRep S V expand)
    (fun _ => ggmRep S V expand) B hB).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ =>
    congrArg (repWt S V expand T Salt Dig M i c * ·) (advantageA_realRep_ggmRep S V expand c _)

/-- **The hops from `treeMid` to the ideal sampler.** The advantage between their challenge
games is at most the sum over the repetitions `i` and the hidden parties `c` of the weight
`repWt i c` times the PRG advantage of `expand` of the reduction `expandRed` of `midHopDist`. -/
theorem advantage_chalGame_treeMid_treeIdeal_le
    (B : ((treeParams5 S V expand T Salt Dig).protocol M).Stmt ×
      ((treeParams5 S V expand T Salt Dig).protocol M).Wit →
      OracleAdv (((treeParams5 S V expand T Salt Dig).protocol M).Msg ×
        (((treeParams5 S V expand T Salt Dig).protocol M).Tables × Bool))
        (((treeParams5 S V expand T Salt Dig).protocol M).Answer ×
          (((treeParams5 S V expand T Salt Dig).protocol M).Tables × Bool)) Bool)
    (hB : ∀ xw, (B xw).IsQueryBound 1) :
    Advantage (chalGame (treeMid S V expand T Salt Dig M) B)
        (chalGame (treeIdeal S V expand T Salt Dig M) B) ≤
      ∑ i : Fin T, ∑ c : Fin (S.k + 2), repWt S V expand T Salt Dig M i c *
        CatCrypt.Examples.PRG.PRG_Adv (expandScheme expand)
          (expandRed (midHopDist S V expand T Salt Dig M B i c)) := by
  refine (advantage_chalGame_repSampler_le S V expand T Salt Dig M (fun _ => midRep S V expand)
    (fun _ q => q) B hB).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ =>
    congrArg (repWt S V expand T Salt Dig M i c * ·) (advantageA_midRep_id S V expand _)

/-- **The hybrid term between `treeGgm` and `treeMid`** at the `k`-th hybrid distinguisher
between the real signer and the ideal sampler is at most twice the key terms of the signer. -/
theorem advantage_chalGame_treeGgm_treeMid_le (hT : 0 < T) (k : ℕ) {qH qS : ℕ}
    (A : ((treeParams5 S V expand T Salt Dig).protocol M).Adversary qH qS) :
    Advantage (chalGame (treeGgm S V expand T Salt Dig M)
          (hybDistBy winsOrFlag ((treeParams5 S V expand T Salt Dig).protocol M).witSampler
            (treeIdeal S V expand T Salt Dig M) k A))
        (chalGame (treeMid S V expand T Salt Dig M)
          (hybDistBy winsOrFlag ((treeParams5 S V expand T Salt Dig).protocol M).witSampler
            (treeIdeal S V expand T Salt Dig M) k A)) ≤
      2 * (treeParams5 S V expand T Salt Dig).keyTerm qH qS := by
  refine (Protocol.advantage_chalGame_hidCoupled _ _ _ _ k A
    fun xw _ => treeGgm_hidCoupledAt_treeMid S V expand T Salt Dig M xw).trans ?_
  rw [two_mul]
  exact add_le_add (hybFlagProb_le_keyTerm S V expand T Salt Dig M hT _ _ k A)
    (hybFlagProb_le_keyTerm S V expand T Salt Dig M hT _ _ k A)

end Tree

section Ggm

open CatCrypt.Crypto.FAEST.GgmTreeV3

variable (S : SDecomp) (P : GgmPrg) (iv : P.Iv) (d a : ℕ) (e : Fin (S.k + 2) ≃ (Fin d → Bool))
  (expand : P.Sd × P.X1 → S.Share)
  (T : ℕ) (Salt Dig : Type) [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Dig] [Nonempty Dig] [DecidableEq Dig] (M : Type) [DecidableEq M]

/-- **EUF-CMA of the signature with a GGM seed tree.** For a sound and conditionally private
share-level decomposition, the EUF-CMA advantage is at most the relation advantage of the
inverter, the statistical terms and the key terms of the signer, and, for each signing query
`k`: the node-PRG and leaf-PRG advantages of the GGM reductions of `ggmHopDist`, twice the key
terms, and the PRG advantages of `expand` of the reductions of `midHopDist`. The advantages at
the repetition `i` and the hidden party `c` carry the weight `repWt i c`, the probability that
the challenge hides `c` in the repetition `i`. -/
theorem tree_eufcma_le_ggm {p : ℝ≥0∞} {t : ℕ} (hS : S.toDecomp5.Sound p t) (hP : S.Private)
    (ht : 0 < t) (hT : 0 < T) {τ : ℕ} (hτ : 0 < τ) (hτT : τ ≤ T) {qH qS : ℕ}
    (A : ((treeParams5 S (ggmAboVC P iv d a e) expand T Salt Dig).protocol M).Adversary qH qS) :
    eufcmaAdvantage A ≤
      ((treeParams5 S (ggmAboVC P iv d a e) expand T Salt Dig).protocol M).relAdvantage
          (fun y w => S.F w = y)
          ((treeParams5 S (ggmAboVC P iv d a e) expand T Salt Dig).inverter M τ A) +
        ((treeParams5 S (ggmAboVC P iv d a e) expand T Salt Dig).statTerm p t τ qH qS +
          (treeParams5 S (ggmAboVC P iv d a e) expand T Salt Dig).keyTerm qH qS) +
        ∑ k ∈ Finset.range qS,
          ((∑ i : Fin T, ∑ c : Fin (S.k + 2),
              repWt S (ggmAboVC P iv d a e) expand T Salt Dig M i c *
              (∑ l ∈ Finset.range d,
                  FAEST.PRG_Adv (nodeScheme P iv (pathIdx d a (e c) l))
                    (ggmNodeRed P iv d a e id c l (ggmHopDist
                      S (ggmAboVC P iv d a e) expand T Salt Dig M (hybDistBy winsOrFlag
                  ((treeParams5 S (ggmAboVC P iv d a e) expand T Salt Dig).protocol M).witSampler
                  (treeIdeal S (ggmAboVC P iv d a e) expand T Salt Dig M) k A) i c)) +
                CatCrypt.Examples.PRG.PRG_Adv (leafScheme P iv (leafIdx d a (e c)))
                  (ggmLeafRed P iv d a e id c (ggmHopDist
                    S (ggmAboVC P iv d a e) expand T Salt Dig M (hybDistBy winsOrFlag
                  ((treeParams5 S (ggmAboVC P iv d a e) expand T Salt Dig).protocol M).witSampler
                  (treeIdeal S (ggmAboVC P iv d a e) expand T Salt Dig M) k A) i c)))) +
            (2 * (treeParams5 S (ggmAboVC P iv d a e) expand T Salt Dig).keyTerm qH qS +
              ∑ i : Fin T, ∑ c : Fin (S.k + 2),
                repWt S (ggmAboVC P iv d a e) expand T Salt Dig M i c *
                CatCrypt.Examples.PRG.PRG_Adv (expandScheme expand)
                  (expandRed (midHopDist S (ggmAboVC P iv d a e) expand T Salt Dig M
                    (hybDistBy winsOrFlag
                  ((treeParams5 S (ggmAboVC P iv d a e) expand T Salt Dig).protocol M).witSampler
                  (treeIdeal S (ggmAboVC P iv d a e) expand T Salt Dig M) k A) i c)))) := by
  refine (tree_eufcma_le S (ggmAboVC P iv d a e) expand T Salt Dig M hS hP ht hT hτ hτT A).trans ?_
  gcongr with k hk
  have hBq := isQueryBound_hybDistBy winsOrFlag
    ((treeParams5 S (ggmAboVC P iv d a e) expand T Salt Dig).protocol M).witSampler
    (treeIdeal S (ggmAboVC P iv d a e) expand T Salt Dig M) k A
  generalize hBe : hybDistBy winsOrFlag
    ((treeParams5 S (ggmAboVC P iv d a e) expand T Salt Dig).protocol M).witSampler
    (treeIdeal S (ggmAboVC P iv d a e) expand T Salt Dig M) k A = B at hBq ⊢
  have hz : ∀ D', CatCrypt.Examples.PRG.PRG_Adv
      (expandScheme (id : P.Sd × P.X1 → P.Sd × P.X1)) D' = 0 := by
    intro D'
    simp [CatCrypt.Examples.PRG.PRG_Adv, AdvantageA, CatCrypt.Examples.PRG.PRG_Real,
      CatCrypt.Examples.PRG.PRG_Ideal, Advantage]
  refine (advantage_triangle _
      (chalGame (treeGgm S (ggmAboVC P iv d a e) expand T Salt Dig M) B) _).trans
    (add_le_add ?_ ((advantage_triangle _
      (chalGame (treeMid S (ggmAboVC P iv d a e) expand T Salt Dig M) B) _).trans
        (add_le_add ?_ ?_)))
  · refine (advantage_chalGame_witSampler_treeGgm_le S (ggmAboVC P iv d a e) expand T Salt Dig M _
      hBq).trans
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c _ => ?_)
    gcongr _ * ?_
    refine (ggmAboVC_hiding P iv d a e id c _).trans ?_
    rw [hz, add_zero]
  · rw [← hBe]
    exact advantage_chalGame_treeGgm_treeMid_le S (ggmAboVC P iv d a e) expand T Salt Dig M hT k A
  · exact advantage_chalGame_treeMid_treeIdeal_le S (ggmAboVC P iv d a e) expand T Salt Dig M _ hBq

end Ggm

/-! ## Time certificates -/

time_cert_try derive_reduction hopRed
time_cert_try derive_reduction ggmHopDist
time_cert_try derive_reduction midHopDist

end CatCrypt.Crypto.FiatShamirROM.MPCitH
