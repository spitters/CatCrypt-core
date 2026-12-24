/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Finset.Powerset
public import CatCryptCore.ForMathlib.PMFUniformDefs
public import Mathlib.Tactic.Module

/-!
# The KOS consistency check

The linear consistency check of FAEST v3 (specification v3.0, Lemma 10.26 and
Corollary 10.27), stated over an arbitrary field `F`. Each index `i : ι` carries a field
element `Δ i` (injective in `i`) and a vector `q i : Fin N → F`; a check matrix
`H : Matrix (Fin k) (Fin N) F` is accepted at `i` against the claimed values `(ũ, D)` when
`H *ᵥ q i = D + Δ i • ũ`. The vectors `q i` lie on a line when there are `u, v` with
`q i = v + Δ i • u`.

For three indices `a b c` the vector
`kosZ a b c = (Δ b - Δ a) • (q c - q a) - (Δ c - Δ a) • (q b - q a)` is alternating in
`a b c` and vanishes for all triples of a set exactly when the set lies on a line.

## Main results

* `hasLine_of_kosZ`: if `kosZ a b c = 0` for all `a b c ∈ A`, the vectors `q i` for
  `i ∈ A` lie on a line.
* `mulVec_kosZ`: for `a b c` in the accepted set `passSet H q Δ ũ D`,
  `H *ᵥ kosZ a b c = 0`.
* `badKOS_le` (Lemma 10.26, Corollary 10.27): if for every `z ≠ 0` a uniform challenge
  `c` gives `H c *ᵥ z = 0` with probability at most `ε`, then the probability that some
  claim `(ũ, D)` is accepted on a set of indices not lying on a line is at most
  `(|ι| choose 3) · ε`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FAEST.KosCheck

open scoped ENNReal Matrix

variable {F : Type} [Field F] {ι : Type} {N k : ℕ}

/-! ## Lines and the accepted set -/

/-- The vectors `q i` for `i ∈ A` lie on a line `i ↦ l.2 + Δ i • l.1`. -/
def HasLine (q : ι → Fin N → F) (Δ : ι → F) (A : Finset ι) : Prop :=
  ∃ l : (Fin N → F) × (Fin N → F), ∀ i ∈ A, q i = l.2 + Δ i • l.1

/-- A line through the vectors `q i` for `i ∈ A`, or `0` when there is none. -/
noncomputable def kosLine (q : ι → Fin N → F) (Δ : ι → F) (A : Finset ι) :
    (Fin N → F) × (Fin N → F) :=
  open Classical in
  if h : HasLine q Δ A then Classical.choose h else 0

/-- When the vectors of `A` lie on a line, `kosLine` is such a line. -/
theorem kosLine_spec (q : ι → Fin N → F) (Δ : ι → F) (A : Finset ι)
    (h : HasLine q Δ A) : ∀ i ∈ A, q i = (kosLine q Δ A).2 + Δ i • (kosLine q Δ A).1 := by
  unfold kosLine
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- The indices at which the check matrix `H` accepts the claim `(ũ, D)`. -/
def passSet [Fintype ι] [DecidableEq F] (H : Matrix (Fin k) (Fin N) F)
    (q : ι → Fin N → F) (Δ : ι → F) (ũ D : Fin k → F) : Finset ι :=
  Finset.univ.filter fun i => H *ᵥ q i = D + Δ i • ũ

/-! ## The triple vector -/

/-- The alternating triple vector `(Δ b - Δ a) • (q c - q a) - (Δ c - Δ a) • (q b - q a)`. -/
def kosZ (q : ι → Fin N → F) (Δ : ι → F) (a b c : ι) : Fin N → F :=
  (Δ b - Δ a) • (q c - q a) - (Δ c - Δ a) • (q b - q a)

variable (q : ι → Fin N → F) (Δ : ι → F)

/-- The triple vector vanishes when its first two indices agree. -/
theorem kosZ_self12 (a c : ι) : kosZ q Δ a a c = 0 := by
  simp [kosZ]

/-- The triple vector vanishes when its first and third indices agree. -/
theorem kosZ_self13 (a b : ι) : kosZ q Δ a b a = 0 := by
  simp [kosZ]

/-- The triple vector vanishes when its last two indices agree. -/
theorem kosZ_self23 (a b : ι) : kosZ q Δ a b b = 0 := by
  simp [kosZ]

/-- Exchanging the first two indices negates the triple vector. -/
theorem kosZ_swap12 (a b c : ι) : kosZ q Δ b a c = -kosZ q Δ a b c := by
  unfold kosZ; module

/-- Exchanging the last two indices negates the triple vector. -/
theorem kosZ_swap23 (a b c : ι) : kosZ q Δ a c b = -kosZ q Δ a b c := by
  unfold kosZ; module

/-- Exchanging the first and third indices negates the triple vector. -/
theorem kosZ_swap13 (a b c : ι) : kosZ q Δ c b a = -kosZ q Δ a b c := by
  unfold kosZ; module

/-- The triple vector is invariant under the cyclic shift `(a, b, c) ↦ (b, c, a)`. -/
theorem kosZ_cycle (a b c : ι) : kosZ q Δ b c a = kosZ q Δ a b c := by
  unfold kosZ; module

/-- The triple vector is invariant under the cyclic shift `(a, b, c) ↦ (c, a, b)`. -/
theorem kosZ_cycle2 (a b c : ι) : kosZ q Δ c a b = kosZ q Δ a b c := by
  unfold kosZ; module

/-- The triple vector of a triple drawn from `{x, y, z}` is `± kosZ x y z` or `0`. -/
theorem kosZ_mem_triple {x y z a b c : ι} (ha : a ∈ ({x, y, z} : Set ι))
    (hb : b ∈ ({x, y, z} : Set ι)) (hc : c ∈ ({x, y, z} : Set ι)) :
    kosZ q Δ a b c = kosZ q Δ x y z ∨ kosZ q Δ a b c = -kosZ q Δ x y z ∨
      kosZ q Δ a b c = 0 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    rcases hc with hc | hc | hc <;>
    simp only [ha, hb, hc, kosZ_self12, kosZ_self13, kosZ_self23, kosZ_swap12 q Δ x y z,
      kosZ_swap23 q Δ x y z, kosZ_swap13 q Δ x y z, kosZ_cycle q Δ x y z,
      kosZ_cycle2 q Δ x y z, true_or, or_true]

/-- A nonzero triple vector has three distinct indices. -/
theorem ne_of_kosZ_ne_zero {a b c : ι} (h : kosZ q Δ a b c ≠ 0) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · exact h (kosZ_self12 q Δ _ _)
  · exact h (kosZ_self13 q Δ _ _)
  · exact h (kosZ_self23 q Δ _ _)

/-! ## Lemma 10.26: vanishing triple vectors give a line -/

/-- If every triple vector of `A` vanishes, the vectors `q i` for `i ∈ A` lie on a line. -/
theorem hasLine_of_kosZ (hΔ : Function.Injective Δ) (A : Finset ι)
    (h : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, kosZ q Δ a b c = 0) : HasLine q Δ A := by
  by_cases hex : ∃ a ∈ A, ∃ b ∈ A, a ≠ b
  · obtain ⟨a, ha, b, hb, hab⟩ := hex
    have hd : Δ b - Δ a ≠ 0 := sub_ne_zero.mpr fun e => hab (hΔ e).symm
    refine ⟨((Δ b - Δ a)⁻¹ • (q b - q a),
      q a - Δ a • (Δ b - Δ a)⁻¹ • (q b - q a)), fun c hc => ?_⟩
    have e := h a ha b hb c hc
    unfold kosZ at e
    rw [sub_eq_zero] at e
    have hc' : q c - q a = (Δ c - Δ a) • (Δ b - Δ a)⁻¹ • (q b - q a) := by
      rw [smul_comm, ← e, smul_smul, inv_mul_cancel₀ hd, one_smul]
    rw [sub_eq_iff_eq_add] at hc'
    rw [hc']
    module
  · push Not at hex
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨0, by simp⟩
    · refine ⟨(0, q a), fun i hi => ?_⟩
      rw [hex i hi a ha]
      simp

/-- Off a line, `A` contains a triple with nonzero triple vector. -/
theorem exists_kosZ_ne_zero (hΔ : Function.Injective Δ) {A : Finset ι}
    (h : ¬ HasLine q Δ A) : ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, kosZ q Δ a b c ≠ 0 := by
  by_contra hn
  push Not at hn
  exact h (hasLine_of_kosZ q Δ hΔ A hn)

/-! ## Accepted triples annihilate their triple vector -/

/-- On three accepted indices the check matrix annihilates the triple vector. -/
theorem mulVec_kosZ [Fintype ι] [DecidableEq F] (H : Matrix (Fin k) (Fin N) F)
    (ũ D : Fin k → F) {a b c : ι} (ha : a ∈ passSet H q Δ ũ D)
    (hb : b ∈ passSet H q Δ ũ D) (hc : c ∈ passSet H q Δ ũ D) :
    H *ᵥ kosZ q Δ a b c = 0 := by
  simp only [kosZ, Matrix.mulVec_sub, Matrix.mulVec_smul, (Finset.mem_filter.mp ha).2,
    (Finset.mem_filter.mp hb).2, (Finset.mem_filter.mp hc).2]
  module

/-! ## Corollary 10.27: the probability bound -/

/-- Some claim `(ũ, D)` is accepted on a set of indices that does not lie on a line. -/
def BadKOS [Fintype ι] [DecidableEq F] (H : Matrix (Fin k) (Fin N) F)
    (q : ι → Fin N → F) (Δ : ι → F) : Prop :=
  ∃ ũ D : Fin k → F, ¬ HasLine q Δ (passSet H q Δ ũ D)

/-- A bad check matrix annihilates a nonzero triple vector. -/
theorem exists_mulVec_kosZ_of_badKOS [Fintype ι] [DecidableEq F] (hΔ : Function.Injective Δ)
    {H : Matrix (Fin k) (Fin N) F} (h : BadKOS H q Δ) :
    ∃ a b c : ι, kosZ q Δ a b c ≠ 0 ∧ H *ᵥ kosZ q Δ a b c = 0 := by
  obtain ⟨ũ, D, hl⟩ := h
  obtain ⟨a, ha, b, hb, c, hc, hz⟩ := exists_kosZ_ne_zero q Δ hΔ hl
  exact ⟨a, b, c, hz, mulVec_kosZ q Δ H ũ D ha hb hc⟩

/-- If every nonzero vector is annihilated by the check matrix of a uniform challenge with
probability at most `ε`, the check is bad with probability at most `(|ι| choose 3) · ε`. -/
theorem badKOS_le [Fintype ι] [DecidableEq ι] [DecidableEq F] {C : Type} [Fintype C]
    [Nonempty C] (H : C → Matrix (Fin k) (Fin N) F) (hΔ : Function.Injective Δ) (ε : ℝ≥0∞)
    (hH : ∀ z : Fin N → F, z ≠ 0 →
      (PMF.uniformFintype C).toOuterMeasure {c | H c *ᵥ z = 0} ≤ ε) :
    (PMF.uniformFintype C).toOuterMeasure {c | BadKOS (H c) q Δ} ≤
      (Fintype.card ι).choose 3 * ε := by
  set μ := (PMF.uniformFintype C).toOuterMeasure
  let E : Finset ι → Set C := fun s =>
    {c | ∃ a ∈ s, ∃ b ∈ s, ∃ d ∈ s, kosZ q Δ a b d ≠ 0 ∧ H c *ᵥ kosZ q Δ a b d = 0}
  have hsub : {c | BadKOS (H c) q Δ} ⊆
      ⋃ s ∈ (Finset.univ : Finset ι).powersetCard 3, E s := by
    intro c hc
    obtain ⟨a, b, d, hz, hm⟩ := exists_mulVec_kosZ_of_badKOS q Δ hΔ hc
    obtain ⟨hab, had, hbd⟩ := ne_of_kosZ_ne_zero q Δ hz
    refine Set.mem_biUnion (x := {a, b, d}) ?_ ?_
    · rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      exact Finset.card_eq_three.mpr ⟨a, b, d, hab, had, hbd, rfl⟩
    · exact ⟨a, by simp, b, by simp, d, by simp, hz, hm⟩
  have hE : ∀ s ∈ (Finset.univ : Finset ι).powersetCard 3, μ (E s) ≤ ε := by
    intro s hs
    obtain ⟨x, y, z, -, -, -, rfl⟩ := Finset.card_eq_three.mp (Finset.mem_powersetCard.mp hs).2
    by_cases h0 : kosZ q Δ x y z = 0
    · have : E {x, y, z} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun c ⟨a, ha, b, hb, d, hd, hz, _⟩ => hz ?_
        have hm := kosZ_mem_triple q Δ (x := x) (y := y) (z := z) (a := a) (b := b) (c := d)
          (by simpa using ha) (by simpa using hb) (by simpa using hd)
        rw [h0, neg_zero] at hm
        rcases hm with h | h | h <;> exact h
      rw [this, MeasureTheory.measure_empty]
      exact bot_le
    · refine le_trans (μ.mono ?_) (hH _ h0)
      rintro c ⟨a, ha, b, hb, d, hd, hz, hm⟩
      have hk := kosZ_mem_triple q Δ (x := x) (y := y) (z := z) (a := a) (b := b) (c := d)
        (by simpa using ha) (by simpa using hb) (by simpa using hd)
      show H c *ᵥ kosZ q Δ x y z = 0
      rcases hk with h | h | h
      · rwa [h] at hm
      · rw [h, Matrix.mulVec_neg, neg_eq_zero] at hm
        exact hm
      · exact absurd h hz
  calc μ {c | BadKOS (H c) q Δ}
      ≤ μ (⋃ s ∈ (Finset.univ : Finset ι).powersetCard 3, E s) := μ.mono hsub
    _ ≤ ∑ s ∈ (Finset.univ : Finset ι).powersetCard 3, μ (E s) :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ _s ∈ (Finset.univ : Finset ι).powersetCard 3, ε := Finset.sum_le_sum hE
    _ = (Fintype.card ι).choose 3 * ε := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]

end CatCrypt.Crypto.FAEST.KosCheck
