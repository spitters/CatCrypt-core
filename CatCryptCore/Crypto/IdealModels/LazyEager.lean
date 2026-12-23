/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PRPPRFSwitching
public import CatCryptCore.Crypto.OracleSimulation
public import CatCryptCore.ForMathlib.PMFSupport

/-!
# Lazy and eager oracles

An eager oracle samples a random object `a` once and answers every query `d`
with `ans a d`. A lazy oracle keeps a table and samples answers when they are
first needed. The criterion `run_lazy_eq_eager` states when the two produce the
same output distribution for every adaptive adversary; the uniform distributions
on finite sets below state it for random permutations.

## Main definitions

* `uniformOn S` — the uniform distribution on a finset `S`, and on the whole type
  when `S` is empty
* `eagerOracle ans a` — the stateless oracle answering `d` with `ans a d`

## Main results

* `freshDist_eq_uniformOn` — `freshDist u = uniformOn uᶜ`
* `uniformOn_eq_bind_fibre` — a uniform distribution on `S` is the uniform
  distribution on the image `U` of `f` followed by the uniform distribution on the
  fibre, when every fibre over `U` injects into every other
* `freshDist_map_equiv` — `freshDist` commutes with an equivalence
* `freshDist_bind_resample` — sampling from `freshDist u` and resampling from
  `freshDist (u ∪ w)` when the sample lies in `w \ u` is sampling from `freshDist (u ∪ w)`
* `run_lazy_eq_eager` — a lazy oracle whose single steps agree with an eager
  oracle under a distribution `μ` on the random object gives, for every adversary,
  the output distribution of the eager oracle averaged over `μ`
* `run_support_measure_le` — cost-bounded measures of oracle states along a run
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.IdealModels

open CatCrypt.Crypto CatCrypt.Crypto.PRPPRF
open scoped ENNReal

/-! ## Probability mass functions -/

section PMF

variable {α β : Type}

variable [Fintype α] [Nonempty α]

/-- The uniform distribution on `S`, and on all of `α` when `S` is empty. -/
noncomputable def uniformOn (S : Finset α) : PMF α :=
  if h : S.Nonempty then PMF.uniformFinset S h else PMF.uniformFintype α

theorem uniformOn_of_nonempty {S : Finset α} (h : S.Nonempty) :
    uniformOn S = PMF.uniformFinset S h := dite_eq_left h

theorem uniformOn_univ : uniformOn (Finset.univ : Finset α) = PMF.uniformFintype α := by
  rw [uniformOn_of_nonempty Finset.univ_nonempty]
  ext a
  simp [PMF.uniformFinset_apply, PMF.uniformFintype_apply, Finset.card_univ]

theorem uniformOn_apply_of_nonempty [DecidableEq α] {S : Finset α} (h : S.Nonempty) (a : α) :
    uniformOn S a = if a ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0 := by
  rw [uniformOn_of_nonempty h, PMF.uniformFinset_apply]
  congr

theorem support_uniformOn_subset {S : Finset α} (h : S.Nonempty) :
    (uniformOn S).support ⊆ S := by
  intro a ha
  rw [uniformOn_of_nonempty h, PMF.support_uniformFinset] at ha
  exact ha

theorem freshDist_eq_uniformOn [DecidableEq α] (u : Finset α) : freshDist u = uniformOn uᶜ := rfl

theorem mem_support_freshDist [DecidableEq α] {u : Finset α} (h : uᶜ.Nonempty) {a : α}
    (ha : a ∈ (freshDist u).support) : a ∉ u := by
  rw [freshDist_eq_uniformOn] at ha
  simpa using support_uniformOn_subset h ha

variable [DecidableEq β] [Fintype β] [Nonempty β]

/-- **Fibre decomposition of a uniform distribution.** Let `f` map the nonempty
finset `S` into `U`, and let every fibre of `f` over a point of `U` inject into the
fibre over every other point of `U`. Then the uniform distribution on `S` is the
uniform distribution on `U` followed by the uniform distribution on the fibre. -/
theorem uniformOn_eq_bind_fibre [DecidableEq α] (S : Finset α) (f : α → β) (U : Finset β)
    (hS : S.Nonempty) (hmaps : ∀ a ∈ S, f a ∈ U)
    (hinj : ∀ b ∈ U, ∀ b' ∈ U, ∃ g : α → α, Function.Injective g ∧
      ∀ a ∈ S, f a = b → g a ∈ S ∧ f (g a) = b') :
    uniformOn S = (uniformOn U).bind fun b => uniformOn (S.filter fun a => f a = b) := by
  classical
  set F : β → Finset α := fun b => S.filter fun a => f a = b with hF
  have hcard_le : ∀ b ∈ U, ∀ b' ∈ U, (F b).card ≤ (F b').card := by
    intro b hb b' hb'
    obtain ⟨g, hg, hgm⟩ := hinj b hb b' hb'
    refine Finset.card_le_card_of_injOn g (fun a ha => ?_) hg.injOn
    simp only [hF, Finset.coe_filter, Set.mem_ofPred_eq] at ha ⊢
    exact hgm a ha.1 ha.2
  obtain ⟨a₀, ha₀⟩ := hS
  have hU : U.Nonempty := ⟨f a₀, hmaps a₀ ha₀⟩
  have hfib : ∀ b ∈ U, (F b).card = (F (f a₀)).card := fun b hb =>
    le_antisymm (hcard_le b hb _ (hmaps a₀ ha₀)) (hcard_le _ (hmaps a₀ ha₀) b hb)
  have hc0 : (F (f a₀)).card ≠ 0 := by
    rw [Finset.card_ne_zero]
    exact ⟨a₀, by simp [hF, ha₀]⟩
  have hFne : ∀ b ∈ U, (F b).Nonempty := fun b hb => by
    rw [← Finset.card_ne_zero, hfib b hb]; exact hc0
  have hSc : S.card = U.card * (F (f a₀)).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib, Finset.sum_const,
      smul_eq_mul]
  ext a
  rw [uniformOn_apply_of_nonempty ⟨a₀, ha₀⟩, PMF.bind_apply]
  by_cases haS : a ∈ S
  · rw [ite_eq_left haS, tsum_eq_single (f a)]
    · rw [uniformOn_apply_of_nonempty hU, ite_eq_left (hmaps a haS),
        uniformOn_apply_of_nonempty (hFne _ (hmaps a haS)), ite_eq_left (by simp [hF, haS]),
        hfib _ (hmaps a haS), hSc, Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp)]
    · intro b hb
      by_cases hbU : b ∈ U
      · rw [uniformOn_apply_of_nonempty (hFne b hbU), ite_eq_right (by simp [hF, Ne.symm hb]),
          mul_zero]
      · rw [uniformOn_apply_of_nonempty hU, ite_eq_right hbU, zero_mul]
  · rw [ite_eq_right haS]
    refine (ENNReal.tsum_eq_zero.mpr fun b => ?_).symm
    by_cases hbU : b ∈ U
    · rw [uniformOn_apply_of_nonempty (hFne b hbU), ite_eq_right (by simp [hF, haS]), mul_zero]
    · rw [uniformOn_apply_of_nonempty hU, ite_eq_right hbU, zero_mul]

omit [DecidableEq β] [Fintype β] [Nonempty β] in
/-- `uniformOn` commutes with an equivalence. -/
theorem uniformOn_map_equiv [DecidableEq α] (e : α ≃ α) (S : Finset α) :
    (uniformOn S).map e = uniformOn (S.map e.toEmbedding) := by
  by_cases hS : S.Nonempty
  · rw [uniformOn_of_nonempty hS, uniformOn_of_nonempty (hS.map)]
    ext a
    rw [PMF.map_apply, PMF.uniformFinset_apply, Finset.card_map]
    rw [tsum_eq_single (e.symm a)]
    · simp only [Equiv.apply_symm_apply, ite_true, PMF.uniformFinset_apply]
      congr 1
      simp [Finset.mem_map_equiv]
    · intro b hb
      rw [ite_eq_right (by rintro rfl; exact hb (by simp))]
  · have hS' : ¬ (S.map e.toEmbedding).Nonempty := by simpa using hS
    rw [uniformOn, dite_eq_right hS, uniformOn, dite_eq_right hS']
    ext a
    rw [PMF.map_apply, tsum_eq_single (e.symm a)]
    · simp [PMF.uniformFintype_apply]
    · intro b hb
      rw [ite_eq_right (by rintro rfl; exact hb (by simp))]

omit [DecidableEq β] [Fintype β] [Nonempty β] in
/-- `freshDist` commutes with an equivalence. -/
theorem freshDist_map_equiv [DecidableEq α] (e : α ≃ α) (u : Finset α) :
    (freshDist u).map e = freshDist (u.map e.toEmbedding) := by
  rw [freshDist_eq_uniformOn, freshDist_eq_uniformOn, uniformOn_map_equiv]
  congr 1
  ext a
  simp [Finset.mem_map_equiv]

omit [DecidableEq β] [Fintype β] [Nonempty β] in
/-- Sampling from `freshDist u` and, when the sample lies in `w`, resampling from
`freshDist (u ∪ w)` is sampling from `freshDist (u ∪ w)`, provided some element
lies outside `u ∪ w`. -/
theorem freshDist_bind_resample_of_nonempty [DecidableEq α] (u w : Finset α)
    (h : (u ∪ w)ᶜ.Nonempty) :
    (freshDist u).bind (fun r => if r ∈ w then freshDist (u ∪ w) else PMF.pure r) =
      freshDist (u ∪ w) := by
  have hu : uᶜ.Nonempty := h.mono (Finset.compl_subset_compl.mpr Finset.subset_union_left)
  ext x
  rw [PMF.bind_apply, freshDist_eq_uniformOn (u ∪ w), uniformOn_apply_of_nonempty h]
  simp only [freshDist_eq_uniformOn u, uniformOn_apply_of_nonempty hu,
    apply_ite (fun p : PMF α => p x), uniformOn_apply_of_nonempty h, PMF.pure_apply]
  rw [tsum_fintype]
  by_cases hx : x ∈ (u ∪ w)ᶜ
  · have hxu : x ∈ uᶜ := by simp only [Finset.mem_compl, Finset.mem_union] at hx ⊢; tauto
    have hxw : x ∉ w := by simp only [Finset.mem_compl, Finset.mem_union] at hx; tauto
    rw [ite_eq_left hx]
    have hsplit : ∀ r : α, (if r ∈ uᶜ then (uᶜ.card : ℝ≥0∞)⁻¹ else 0) *
        (if r ∈ w then ((u ∪ w)ᶜ.card : ℝ≥0∞)⁻¹ else if x = r then 1 else 0) =
        (if r ∈ uᶜ ∩ w then (uᶜ.card : ℝ≥0∞)⁻¹ * ((u ∪ w)ᶜ.card : ℝ≥0∞)⁻¹ else 0) +
        (if r = x then (uᶜ.card : ℝ≥0∞)⁻¹ else 0) := by
      intro r
      by_cases hrw : r ∈ w
      · have hrx : r ≠ x := fun e => hxw (e ▸ hrw)
        by_cases hru : r ∈ uᶜ <;> simp [hru, hrw, hrx, Finset.mem_inter]
      · by_cases hrx : r = x
        · subst hrx; simp [hxu, hrw]
        · by_cases hru : r ∈ uᶜ <;> simp [hru, hrw, hrx, Ne.symm hrx, Finset.mem_inter]
    refine (Finset.sum_congr rfl fun r _ => by convert hsplit r).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    have hcard : (uᶜ ∩ w).card + (u ∪ w)ᶜ.card = uᶜ.card := by
      have h1 : uᶜ ∩ w ∪ (u ∪ w)ᶜ = uᶜ := by
        ext y; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
      have h2 : Disjoint (uᶜ ∩ w) (u ∪ w)ᶜ := by
        rw [Finset.disjoint_left]; intro y hy hy'
        simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_union] at hy hy'; tauto
      rw [← Finset.card_union_of_disjoint h2, h1]
    have hc0 : ((u ∪ w)ᶜ.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast h.card_pos.ne'
    have hu0 : (uᶜ.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hu.card_pos.ne'
    calc ((uᶜ ∩ w).card : ℝ≥0∞) * ((uᶜ.card : ℝ≥0∞)⁻¹ * ((u ∪ w)ᶜ.card : ℝ≥0∞)⁻¹) +
          (uᶜ.card : ℝ≥0∞)⁻¹
        = (uᶜ.card : ℝ≥0∞)⁻¹ * ((((uᶜ ∩ w).card : ℝ≥0∞) + (u ∪ w)ᶜ.card) *
            ((u ∪ w)ᶜ.card : ℝ≥0∞)⁻¹) := by
          rw [add_mul, ENNReal.mul_inv_cancel hc0 (ENNReal.natCast_ne_top _)]; ring
      _ = _ := by
          rw [← Nat.cast_add, hcard, ← mul_assoc,
            ENNReal.inv_mul_cancel hu0 (ENNReal.natCast_ne_top _), one_mul]
  · rw [ite_eq_right hx]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hrw : r ∈ w
    · simp [hrw]
    · by_cases hru : r ∈ uᶜ
      · have hrx : x ≠ r := by
          rintro rfl
          exact hx (by simp only [Finset.mem_compl, Finset.mem_union] at hru ⊢; tauto)
        simp [hrw, hrx]
      · simp [hru]

omit [DecidableEq β] [Fintype β] [Nonempty β] in
/-- **Resampling.** Sampling from `freshDist u` and, when the sample lies in
`w \ u`, resampling from `freshDist (u ∪ w)` is sampling from `freshDist (u ∪ w)`. -/
theorem freshDist_bind_resample [DecidableEq α] (u w : Finset α) :
    (freshDist u).bind (fun r => if r ∈ w \ u then freshDist (u ∪ w) else PMF.pure r) =
      freshDist (u ∪ w) := by
  by_cases hu : uᶜ.Nonempty
  · have hsupp : ∀ r ∈ (freshDist u).support, r ∉ u := fun r hr => mem_support_freshDist hu hr
    by_cases h : (u ∪ w)ᶜ.Nonempty
    · refine (PMF.bind_congr_support _ _ _ fun r hr => ?_).trans
        (freshDist_bind_resample_of_nonempty u w h)
      simp [Finset.mem_sdiff, hsupp r hr]
    · have hall : ∀ r ∈ (freshDist u).support, r ∈ w \ u := by
        intro r hr
        refine Finset.mem_sdiff.mpr ⟨?_, hsupp r hr⟩
        by_contra hw
        exact h ⟨r, by simp [hsupp r hr, hw]⟩
      rw [PMF.bind_congr_support _ _ (fun _ => freshDist (u ∪ w)) fun r hr => ite_eq_left (hall r hr),
        PMF.bind_const]
  · have hu' : ¬ (u ∪ w)ᶜ.Nonempty := fun h =>
      hu (h.mono (Finset.compl_subset_compl.mpr Finset.subset_union_left))
    have hin : ∀ r, r ∈ u := fun r => by
      by_contra hr; exact hu ⟨r, Finset.mem_compl.mpr hr⟩
    simp only [Finset.mem_sdiff, hin, not_true_eq_false, and_false, ite_false, PMF.bind_pure]
    rw [freshDist, dite_eq_right hu, freshDist, dite_eq_right hu']

end PMF

/-! ## Lazy and eager runs -/

section Run

variable {D R S α β : Type}

/-- The stateless oracle answering `d` with `ans a d`. -/
noncomputable def eagerOracle (ans : α → D → R) (a : α) : Unit → D → PMF (R × Unit) :=
  fun _ d => PMF.pure (ans a d, ())

theorem run_eagerOracle_query (ans : α → D → R) (a : α) (d : D) (k : R → OracleAdv D R β) :
    OracleAdv.run (eagerOracle ans a) (OracleAdv.query d k) () =
      OracleAdv.run (eagerOracle ans a) (k (ans a d)) () := by
  simp [eagerOracle, OracleAdv.run_query]

/-- **Lazy equals eager.** Let `μ s` be a distribution on random objects `a` for
every oracle state `s` satisfying `V`. If one query `d` to the lazy oracle `O`
from such a state produces the same joint distribution of answer and random
object as answering with `ans a d` for `a ← μ s`, and `O` keeps `V` on its support,
then running any adversary against `O` from `s` has the output distribution of
running it against `eagerOracle ans a` for `a ← μ s`. -/
theorem run_lazy_eq_eager (O : S → D → PMF (R × S)) (ans : α → D → R) (μ : S → PMF α)
    (V : S → Prop)
    (hstep : ∀ s d, V s → ((μ s).bind fun a => PMF.pure (ans a d, a)) =
      (O s d).bind fun x => (μ x.2).map fun a => (x.1, a))
    (hinv : ∀ s d, V s → ∀ x ∈ (O s d).support, V x.2)
    (A : OracleAdv D R β) (s : S) (hs : V s) :
    (OracleAdv.run O A s).map Prod.fst =
      (μ s).bind fun a => (OracleAdv.run (eagerOracle ans a) A ()).map Prod.fst := by
  induction A generalizing s with
  | ret b => simp [PMF.pure_map]
  | rand p k ih =>
    simp only [OracleAdv.run_rand, PMF.map_bind]
    rw [PMF.bind_congr_support p _ _ fun b _ => ih b s hs, PMF.bind_comm]
  | query d k ih =>
    simp only [OracleAdv.run_query, PMF.map_bind, eagerOracle, PMF.pure_bind]
    rw [PMF.bind_congr_support (O s d) _ _ fun x hx => ih x.1 x.2 (hinv s d hs x hx)]
    have h := congrArg (fun p : PMF (R × α) => p.bind fun y =>
      (OracleAdv.run (eagerOracle ans y.2) (k y.1) ()).map Prod.fst) (hstep s d hs)
    simp only [PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def] at h
    exact h.symm

/-- A measure of oracle states that grows by at most `cost d` on a query `d` grows
by at most `n` along a run of an adversary with total query cost at most `n`. -/
theorem run_support_measure_le (O : S → D → PMF (R × S)) (m : S → ℕ) (cost : D → ℕ)
    (hstep : ∀ s d, ∀ x ∈ (O s d).support, m x.2 ≤ m s + cost d) (A : OracleAdv D R β)
    (n : ℕ) (hA : A.IsQueryBoundBy cost n) (s : S) :
    ∀ x ∈ (OracleAdv.run O A s).support, m x.2 ≤ m s + n := by
  induction A generalizing s n with
  | ret b =>
    intro x hx
    simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx; exact Nat.le_add_right _ _
  | rand p k ih =>
    intro x hx
    simp only [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hx
    obtain ⟨b, -, hb⟩ := hx
    exact ih b n (hA b) s x hb
  | query d k ih =>
    intro x hx
    simp only [OracleAdv.run_query, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    have h1 := hstep s d y hy
    have h2 := ih y.1 (n - cost d) (hA.2 y.1) y.2 x hxy
    have := hA.1
    omega

end Run

end CatCrypt.Crypto.IdealModels
