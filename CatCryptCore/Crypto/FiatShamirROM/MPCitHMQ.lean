/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.MPCitHShare
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The multivariate quadratic relation as an MPC-in-the-head signature

The MQOM signature (Feneuil, Rivain et al.) is the signature of the multivariate quadratic
relation `(s, w) ↦ (s, s(w))`, a polynomial relation `mqRel` of degree `2` with polynomial
sharing, batched by a uniform vector of `K^m`. Its EUF-CMA bound `mq_eufcma_le` is
`tc_eufcma_le` at false-positive rate `1/|K|` and threshold `2`.

Simplifications against the MQOM v2 specification: the vector commitments are ideal (no seed
tree, no hash layer of the commitment), the parties' shares are uniform rather than expanded
from seeds, the hash and salt domain separation of the specification is replaced by the
`Params5` salt and digest types, and the field and system dimensions are parameters. The seed
trees and the specification details are separate developments.

## Main definitions

* `MQSys`, `mqEval` — systems of quadratic polynomials and their value
* `mqRel` — the multivariate quadratic relation as a `PolyRel`

## Main statements

* `mq_complete`, `mq_arithSound`, `mq_batchErr` — the three properties of the relation
* `mq_eufcma_le` — EUF-CMA of the signature of the multivariate quadratic relation

## References

* T. Feneuil, M. Rivain, *Threshold computation in the head: improved framework for
  post-quantum signatures and zero-knowledge arguments*, ePrint 2023/1573.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM.MPCitH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.FiatShamirROM
open scoped ENNReal

section MQ

variable (F K : Type) [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K]
  [DecidableEq K] [Algebra F K] (n m : ℕ)

/-- A system of `m` quadratic polynomials in `n` variables: quadratic and linear parts. -/
abbrev MQSys := (Fin m → Fin n → Fin n → F) × (Fin m → Fin n → F)

variable {F n m} in
/-- The value of a system at `w`. -/
def mqEval (s : MQSys F n m) (w : Fin n → F) : Fin m → F :=
  fun l => ∑ i, ∑ j, s.1 l i j * w i * w j + ∑ i, s.2 l i * w i

omit [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] in
/-- A uniform `κ ∈ 𝔽ᵗ` lies on a hyperplane `Σ_j κ_j a_j = b`, `a_{j₀} ≠ 0`, with
probability at most `1/|𝔽|`. -/
theorem hyperplane_le' {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] {t : ℕ} (a : Fin t → 𝔽) (b : 𝔽)
    (j₀ : Fin t) (ha : a j₀ ≠ 0) :
    (PMF.uniformFintype (Fin t → 𝔽)).toOuterMeasure {κ | ∑ j, κ j * a j = b} ≤
      1 / Fintype.card 𝔽 := by
  classical
  let S : Finset (Fin t → 𝔽) := Finset.univ.filter fun κ => ∑ j, κ j * a j = b
  have hf : ∀ (κ : Fin t → 𝔽) (z : 𝔽),
      ∑ j, (κ + Pi.single j₀ z : Fin t → 𝔽) j * a j = ∑ j, κ j * a j + z * a j₀ := by
    intro κ z
    simp [add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul]
  have hinj : Function.Injective fun p : S × 𝔽 => (p.1 : Fin t → 𝔽) + Pi.single j₀ p.2 := by
    rintro ⟨⟨κ₁, h₁⟩, z₁⟩ ⟨⟨κ₂, h₂⟩, z₂⟩ he
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    have hs := congrArg (fun κ => ∑ j, κ j * a j) he
    simp only [hf, h₁, h₂, add_right_inj] at hs
    have hz : z₁ = z₂ := mul_right_cancel₀ ha hs
    subst hz
    simp only [add_left_inj] at he
    subst he
    rfl
  have hcard : S.card * Fintype.card 𝔽 ≤ Fintype.card (Fin t → 𝔽) := by
    simpa [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective _ hinj
  have hS : {κ | ∑ j, κ j * a j = b} = (S : Set (Fin t → 𝔽)) := by
    ext κ
    simp [S]
  rw [hS, PMF.toOuterMeasure_uniformFintype_apply]
  simp only [Finset.coe_sort_coe, Fintype.card_coe]
  rw [ENNReal.div_le_iff (by simp) (by simp), one_div, ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  exact_mod_cast hcard

/-- The multivariate quadratic relation `(s, w) ↦ (s, s(w))` as a polynomial relation of
degree `2`, batched by a uniform vector of `K^m`. -/
noncomputable def mqRel (gen : PMF (MQSys F n m × (Fin n → F))) : PolyRel F K where
  X := MQSys F n m × (Fin n → F)
  Y := MQSys F n m × (Fin m → F)
  neX := ⟨((fun _ _ _ => 0, fun _ _ => 0), fun _ => 0)⟩
  decY := Classical.decEq _
  gen := gen
  stmt x := (x.1, mqEval x.1 x.2)
  n := n
  m := m
  d := 2
  enc x := x.2
  dec y w := (y.1, w)
  cons y l :=
    ∑ i, ∑ j, MvPolynomial.C (algebraMap F K (y.1.1 l i j)) * MvPolynomial.X (some i) *
        MvPolynomial.X (some j) +
      ∑ i, MvPolynomial.C (algebraMap F K (y.1.2 l i)) * MvPolynomial.X (some i) *
        MvPolynomial.X none -
      MvPolynomial.C (algebraMap F K (y.2 l)) * MvPolynomial.X none ^ 2
  cons_hom y l := by
    have h1 : ∀ (a : K) (o : Option (Fin n)),
        (MvPolynomial.C a * MvPolynomial.X o : MvPolynomial (Option (Fin n)) K).IsHomogeneous 1 :=
      fun a o => MvPolynomial.isHomogeneous_C_mul_X a o
    have hX : ∀ o : Option (Fin n),
        (MvPolynomial.X o : MvPolynomial (Option (Fin n)) K).IsHomogeneous 1 :=
      fun o => MvPolynomial.isHomogeneous_X K o
    refine MvPolynomial.IsHomogeneous.sub (MvPolynomial.IsHomogeneous.add ?_ ?_) ?_
    · exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
        MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => (h1 _ _).mul (hX _)
    · exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => (h1 _ _).mul (hX _)
    · simpa using (MvPolynomial.isHomogeneous_C_mul_X_pow (R := K) (σ := Option (Fin n))
        (algebraMap F K (y.2 l)) none 2)
  Chal := Fin m → K
  coef ch := ch

/-- The constraint values of the quadratic relation at a witness over `F` are the
differences of the system value and the image. -/
theorem mq_resid (gen : PMF (MQSys F n m × (Fin n → F))) (y : (mqRel F K n m gen).Y)
    (w : Fin n → F) (l : Fin m) :
    (mqRel F K n m gen).resid y (fun i => algebraMap F K (w i)) l =
      algebraMap F K (mqEval y.1 w l - y.2 l) := by
  have hp : (mqRel F K n m gen).homPt 1 (fun i => algebraMap F K (w i)) =
      fun o : Option (Fin n) => o.elim 1 (fun i => algebraMap F K (w i)) := rfl
  simp only [PolyRel.resid]
  rw [hp]
  simp [mqRel, mqEval, map_sum, mul_assoc]
  change MvPolynomial.eval (σ := Option (Fin n)) (fun o => o.elim 1 fun i => algebraMap F K (w i))
    _ = _
  simp [map_sum, mul_assoc]

/-- The quadratic relation is complete. -/
theorem mq_complete (gen : PMF (MQSys F n m × (Fin n → F))) : (mqRel F K n m gen).Complete := by
  intro x
  funext l
  exact (mq_resid F K n m gen (x.1, mqEval x.1 x.2) x.2 l).trans (by simp [mqEval])

/-- The quadratic relation is arithmetically sound. -/
theorem mq_arithSound (gen : PMF (MQSys F n m × (Fin n → F))) :
    (mqRel F K n m gen).ArithSound := by
  intro y w h
  refine Prod.ext rfl (funext fun l => ?_)
  have h1 := congrFun h l
  have h2 := (mq_resid F K n m gen y w l).symm.trans h1
  have h3 : algebraMap F K (mqEval y.1 w l - y.2 l) = 0 := h2
  have h4 := (FaithfulSMul.algebraMap_injective F K) (h3.trans (map_zero _).symm)
  exact sub_eq_zero.mp h4

/-- A uniform vector of `K^m` batches with error `1/|K|`. -/
theorem mq_batchErr (gen : PMF (MQSys F n m × (Fin n → F))) :
    (mqRel F K n m gen).BatchErr (Fintype.card K : ℝ≥0∞)⁻¹ := by
  intro v hv
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  have := hyperplane_le' (𝔽 := K) v 0 j hj
  rw [one_div] at this
  exact this

/-- **EUF-CMA of the signature of the multivariate quadratic relation** with polynomial
sharing among `k + 2 ≥ 3` parties and `T` repetitions: the bound of `tc_eufcma_le` with
false-positive rate `1/|K|` and threshold `2`. -/
theorem mq_eufcma_le (gen : PMF (MQSys F n m × (Fin n → F))) (E : TCParams K) (hk : 1 ≤ E.k)
    (M : Type) [DecidableEq M] {T : ℕ} (hT : 0 < T) (Salt Dig : Type) [Fintype Salt]
    [Nonempty Salt] [DecidableEq Salt] [Fintype Dig] [Nonempty Dig] [DecidableEq Dig] {τ : ℕ}
    (hτ : 0 < τ) (hτT : τ ≤ T) {qH qS : ℕ}
    (A : ((tcParams5 (mqRel F K n m gen) E T Salt Dig).protocol M).Adversary qH qS) :
    eufcmaAdvantage A ≤
      ((tcParams5 (mqRel F K n m gen) E T Salt Dig).protocol M).relAdvantage
        (fun y w => (mqRel F K n m gen).stmt w = y)
        ((tcParams5 (mqRel F K n m gen) E T Salt Dig).inverter M τ A) +
      (tcParams5 (mqRel F K n m gen) E T Salt Dig).statTerm (Fintype.card K : ℝ≥0∞)⁻¹ 2 τ
        qH qS :=
  tc_eufcma_le (mqRel F K n m gen) E M (mq_complete F K n m gen) (mq_arithSound F K n m gen)
    (mq_batchErr F K n m gen) (show 0 < 2 by omega) (show 2 < E.k + 2 by omega) hk hT Salt Dig
    hτ hτT A

end MQ

end CatCrypt.Crypto.FiatShamirROM.MPCitH
