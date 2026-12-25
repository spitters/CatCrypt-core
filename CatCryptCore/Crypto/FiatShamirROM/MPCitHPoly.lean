/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.ForMathlib.PMFUniformDefs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Polynomial relations for MPC-in-the-head signatures

A polynomial relation `PolyRel` is given by homogenised constraints of degree `d` over an
extension field `K` on a witness over `F`, batched by challenge coefficients. The batched
constraint polynomial `PolyRel.checkPoly` is the batched constraints evaluated on the line
`w·X + r`.

## Main definitions

* `PolyRel` — a polynomial relation
* `PolyRel.Complete`, `PolyRel.ArithSound`, `PolyRel.BatchErr` — completeness, arithmetic
  soundness and batching error
* `PolyRel.checkPoly` — the batched constraint polynomial on a line

## Main statements

* `PolyRel.natDegree_checkPoly_le`, `PolyRel.coeff_checkPoly`, `PolyRel.eval_checkPoly`,
  `PolyRel.checkPoly_eq_of_agree` — degree, leading coefficient, evaluation and interpolation

## References

* T. Feneuil, M. Rivain, *Threshold computation in the head: improved framework for
  post-quantum signatures and zero-knowledge arguments*, ePrint 2023/1573.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM.MPCitH

open scoped ENNReal

section Poly

variable (F K : Type) [Field F] [Fintype F] [DecidableEq F] [Field K] [Fintype K]
  [DecidableEq K] [Algebra F K]

/-- A relation `stmt x = y` given by `m` constraints of degree `d` on a witness of `n`
coordinates over `F`. The constraints are homogeneous polynomials over the extension `K` in
the witness variables `some i` and the homogenising variable `none`, and an MPC challenge
batches them with coefficients in `K`. -/
structure PolyRel : Type 1 where
  /-- Preimages. -/
  X : Type
  /-- Images. -/
  Y : Type
  [neX : Nonempty X]
  [decY : DecidableEq Y]
  /-- The key distribution. -/
  gen : PMF X
  /-- The map. -/
  stmt : X → Y
  /-- The length of the witness. -/
  n : ℕ
  /-- The number of constraints. -/
  m : ℕ
  /-- The degree of the constraints. -/
  d : ℕ
  /-- The witness of a preimage. -/
  enc : X → Fin n → F
  /-- The preimage of a witness. -/
  dec : Y → (Fin n → F) → X
  /-- The homogenised constraints. -/
  cons : Y → Fin m → MvPolynomial (Option (Fin n)) K
  /-- The constraints are homogeneous of degree `d`. -/
  cons_hom : ∀ y l, (cons y l).IsHomogeneous d
  /-- Batching challenges. -/
  Chal : Type
  [finChal : Fintype Chal]
  [neChal : Nonempty Chal]
  [decChal : DecidableEq Chal]
  /-- The batching coefficients of a challenge. -/
  coef : Chal → Fin m → K

attribute [instance] PolyRel.neX PolyRel.decY PolyRel.finChal PolyRel.neChal PolyRel.decChal

namespace PolyRel

variable {F K} (R : PolyRel F K)

/-- The point with homogenising coordinate `e` and witness coordinates `p`. -/
def homPt (e : K) (p : Fin R.n → K) : Option (Fin R.n) → K := fun o => o.elim e p

/-- The values of the constraints at a witness over `K`. -/
def resid (y : R.Y) (w : Fin R.n → K) : Fin R.m → K :=
  fun l => MvPolynomial.eval (R.homPt 1 w) (R.cons y l)

/-- The batched value of the constraints at the point `p` with homogenising coordinate `e`. -/
def resAt (y : R.Y) (ch : R.Chal) (e : K) (p : Fin R.n → K) : K :=
  ∑ l, R.coef ch l * MvPolynomial.eval (R.homPt e p) (R.cons y l)

/-- The witness of every preimage satisfies the constraints of its image. -/
def Complete : Prop :=
  ∀ x, R.resid (R.stmt x) (fun i => algebraMap F K (R.enc x i)) = 0

/-- A witness over `F` that satisfies the constraints of `y` decodes to a preimage of `y`. -/
def ArithSound : Prop :=
  ∀ y (w : Fin R.n → F), R.resid y (fun i => algebraMap F K (w i)) = 0 → R.stmt (R.dec y w) = y

/-- Batching error `p`: a nonzero vector of constraint values has batched value zero with
probability at most `p` over the challenge. -/
def BatchErr (p : ℝ≥0∞) : Prop :=
  ∀ v : Fin R.m → K, v ≠ 0 →
    (PMF.uniformFintype R.Chal).toOuterMeasure {ch | ∑ l, R.coef ch l * v l = 0} ≤ p

/-- The line `w·X + r` with homogenising coordinate `X`. -/
noncomputable def line (w r : Fin R.n → K) : Option (Fin R.n) → Polynomial K :=
  fun o => o.elim Polynomial.X fun i => Polynomial.C (w i) * Polynomial.X + Polynomial.C (r i)

/-- The batched constraint polynomial on the line `w·X + r`. -/
noncomputable def checkPoly (y : R.Y) (ch : R.Chal) (w r : Fin R.n → K) : Polynomial K :=
  ∑ l, Polynomial.C (R.coef ch l) * MvPolynomial.aeval (R.line w r) (R.cons y l)

omit [Field F] [Algebra F K] [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] in
/-- The coordinates of the line have degree at most one. -/
theorem line_natDegree (w r : Fin R.n → K) : ∀ o, (R.line w r o).natDegree ≤ 1 := by
  intro o
  cases o with
  | none => simp [line]
  | some i => simpa [line] using (Polynomial.natDegree_linear_le (a := w i) (b := r i))

omit [Field F] [Algebra F K] [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] in
/-- The degree of a product is at most the sum of bounds on the factors, and its coefficient
there is the product of the coefficients. -/
private theorem coeff_prod_aux {ι : Type} (t : Finset ι) (f : ι → Polynomial K) (n : ι → ℕ)
    (h : ∀ i ∈ t, (f i).natDegree ≤ n i) :
    (∏ i ∈ t, f i).natDegree ≤ ∑ i ∈ t, n i ∧
      (∏ i ∈ t, f i).coeff (∑ i ∈ t, n i) = ∏ i ∈ t, (f i).coeff (n i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have ih := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ha' := h a (Finset.mem_insert_self a t)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    exact ⟨(Polynomial.natDegree_mul_le).trans (add_le_add ha' ih.1),
      by rw [Polynomial.coeff_mul_add_eq_of_natDegree_le ha' ih.1, ih.2]⟩

omit [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] in
/-- A product of powers of polynomials of degree at most one has degree at most the total
exponent, and its coefficient there is the product of the powers of the linear coefficients. -/
private theorem prod_pow_aux {σ : Type} (l : σ → Polynomial K)
    (hl : ∀ i, (l i).natDegree ≤ 1) (s : σ →₀ ℕ) :
    (∏ i ∈ s.support, l i ^ s i).natDegree ≤ s.degree ∧
      (∏ i ∈ s.support, l i ^ s i).coeff s.degree = ∏ i ∈ s.support, ((l i).coeff 1) ^ s i := by
  have hdeg : ∀ i, (l i ^ s i).natDegree ≤ s i := fun i =>
    (Polynomial.natDegree_pow_le).trans (by have := hl i; nlinarith)
  have h := coeff_prod_aux s.support (fun i => l i ^ s i) (fun i => s i) (fun i _ => hdeg i)
  refine ⟨h.1, ?_⟩
  have hdg : s.degree = ∑ i ∈ s.support, s i := rfl
  rw [hdg, h.2]
  refine Finset.prod_congr rfl fun i _ => ?_
  have := Polynomial.coeff_pow_of_natDegree_le (hl i) (m := s i)
  simpa using this

omit [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] in
/-- A homogeneous polynomial of degree `d` on a line has degree at most `d`. -/
private theorem natDegree_aeval_le {σ : Type} (l : σ → Polynomial K)
    (hl : ∀ i, (l i).natDegree ≤ 1) {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d) :
    (MvPolynomial.aeval l p).natDegree ≤ d := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  have hd : s.degree = d := by
    have := hp (MvPolynomial.mem_support_iff.mp hs)
    grind only [= MvPolynomial.mem_support_iff, MvPolynomial.IsHomogeneous.coeff_eq_zero]
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h0 : (algebraMap K (Polynomial K) (p.coeff s)).natDegree = 0 := Polynomial.natDegree_C _
  rw [h0, zero_add, ← hd]
  exact (prod_pow_aux l hl s).1

omit [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] in
/-- The coefficient of degree `d` of a homogeneous polynomial on a line is its value at the
linear coefficients. -/
private theorem coeff_aeval_eq {σ : Type} (l : σ → Polynomial K)
    (hl : ∀ i, (l i).natDegree ≤ 1) {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d) :
    (MvPolynomial.aeval l p).coeff d = MvPolynomial.eval (fun i => (l i).coeff 1) p := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval_eq,
    Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : s.degree = d := by
    have := hp (MvPolynomial.mem_support_iff.mp hs)
    grind only [= MvPolynomial.mem_support_iff, MvPolynomial.IsHomogeneous.coeff_eq_zero]
  rw [← Polynomial.C_eq_algebraMap, Polynomial.coeff_C_mul, ← hd, (prod_pow_aux l hl s).2]

omit [Field F] [Algebra F K] [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] in
/-- The batched constraint polynomial has degree at most `d`. -/
theorem natDegree_checkPoly_le (y : R.Y) (ch : R.Chal) (w r : Fin R.n → K) :
    (R.checkPoly y ch w r).natDegree ≤ R.d := by
  -- R.cons_hom, Polynomial.natDegree_sum_le, MvPolynomial.aeval on monomials of degree d
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  exact natDegree_aeval_le _ (R.line_natDegree w r) (R.cons_hom y l)

omit [Field F] [Algebra F K] [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] in
/-- Its coefficient of degree `d` is the batched value of the constraints at `w`. -/
theorem coeff_checkPoly (y : R.Y) (ch : R.Chal) (w r : Fin R.n → K) :
    (R.checkPoly y ch w r).coeff R.d = ∑ l, R.coef ch l * R.resid y w l := by
  -- R.cons_hom: each monomial of degree d contributes its value at (1, w) in degree d
  rw [checkPoly, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Polynomial.coeff_C_mul, coeff_aeval_eq _ (R.line_natDegree w r) (R.cons_hom y l)]
  have hf : (fun i => (R.line w r i).coeff 1) = R.homPt 1 w :=
    funext fun o => by cases o <;> simp [line, homPt]
  rw [hf]
  rfl

omit [Field F] [Algebra F K] [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] in
/-- Its value at `e` is the batched value at the point `w·e + r` of the line. -/
theorem eval_checkPoly (y : R.Y) (ch : R.Chal) (w r : Fin R.n → K) (e : K) :
    (R.checkPoly y ch w r).eval e = R.resAt y ch e (fun i => w i * e + r i) := by
  -- Polynomial.eval_finsetSum, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left
  rw [checkPoly, Polynomial.eval_finsetSum, resAt]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C]
  refine congrArg _ ?_
  have := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom e)
    (algebraMap K (Polynomial K)) (R.line w r) (R.cons y l)
  simp only [Polynomial.coe_evalRingHom] at this
  rw [MvPolynomial.aeval_def, this, MvPolynomial.eval]
  have h1 : (Polynomial.evalRingHom e).comp (algebraMap K (Polynomial K)) = RingHom.id K := by
    ext x; simp
  rw [h1]
  have h2 : (Polynomial.eval e ∘ R.line w r) = R.homPt e (fun i => w i * e + r i) :=
    funext fun o => by cases o <;> simp [line, homPt]
  rw [h2]
  rfl

omit [Field F] [Algebra F K] [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] in
/-- A polynomial of degree below `d` that agrees with the batched constraint polynomial at
more than `d` points is equal to it, and the batched value of the constraints at `w` is
zero. -/
theorem checkPoly_eq_of_agree (y : R.Y) (ch : R.Chal) (w r : Fin R.n → K) {Q : Polynomial K}
    (hQ : Q.natDegree < R.d) (s : Finset K) (hs : R.d < s.card)
    (h : ∀ e ∈ s, Q.eval e = (R.checkPoly y ch w r).eval e) :
    Q = R.checkPoly y ch w r ∧ ∑ l, R.coef ch l * R.resid y w l = 0 := by
  -- Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq, then coeff_checkPoly and hQ
  have hQc : Q = R.checkPoly y ch w r := by
    refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq s ?_ h
    have h1 : (Q - R.checkPoly y ch w r).natDegree ≤ R.d :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le hQ.le (R.natDegree_checkPoly_le y ch w r))
    exact (Polynomial.degree_le_of_natDegree_le h1).trans_lt (by exact_mod_cast hs)
  refine ⟨hQc, ?_⟩
  rw [← R.coeff_checkPoly y ch w r, ← hQc]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt hQ

end PolyRel

end Poly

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

end CatCrypt.Crypto.FiatShamirROM.MPCitH
