/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.RelationalWP

@[expose] public section

set_option autoImplicit false

/-!
# The Multiplicative (⊗) Rule for Quantum Couplings

The tensor rule of the exact quantum relational layer
(`CatCryptCore/Quantum/RelationalWP.lean`): couplings multiply.

## Main results

* `middleSwap`, `tensorProj` — the reindexing of a product of two product systems and the product of two
  projectors along it;
* `qCoupling_tensor` — a coupling of states over `P` and a coupling over `Q` give a coupling of the tensor
  products over `tensorProj P Q`;
* `qCoupling_frame` — the frame rule for couplings.

## State level (proved here, in full generality)

`qCoupling_tensor`: if `σ` witnesses a `P`-coupling of `ρ₁, ρ₂` (systems
`d₁, d₂`) and `τ` witnesses a `Q`-coupling of `σ₁, σ₂` (systems `e₁, e₂`),
then `σ ⊗ τ` — transported along the **middle-swap** reindexing

```
(d₁ · d₂) · (e₁ · e₂)  ≅  (d₁ · e₁) · (d₂ · e₂)
```

(`middleSwap`, built from `Equiv.prodProdProdComm` between `finProdEquiv`s) —
witnesses a coupling of `ρ₁ ⊗ σ₁` and `ρ₂ ⊗ σ₂` over the transported
predicate `P ⊗ Q` (`tensorProj`). The three obligations transport
structurally: PSD by `Matrix.PosSemidef.kronecker` + `submatrix`, support by
the mixed-product property through `submatrix_mul_equiv`, and the marginals
by the factorization `tr₂((σ ⊗ τ) ∘ middleSwap) = tr₂ σ ⊗ tr₂ τ`
(`partialTrace₂_kronecker_middleSwap`), a Fubini-style sum split.

This is the **general** multiplicative rule (both couplings arbitrary); the
frame rule — tensoring with an uncoupled spectator pair, `qCoupling_frame` —
is the corollary at `Q = ⊤`, via the self-coupling `qCoupling_top_self` of
any PSD state with itself over the full space.

## Judgment level (the honest gap)

The corresponding `qRHoare` rule — `qRHoare P C₁ C₂ Q` and
`qRHoare P' D₁ D₂ Q'` entail a judgment for the programs acting on disjoint
tensor factors — needs a **tensor of instruments**
`C ⊗ D : QComp (d * e) (α × β)` with
`(C ⊗ D).branch (a, b) = C.branch a ⊗ D.branch b`. `QComp` currently has no
such constructor: `TensorProduct.localOp₁`/`localOp₂` act with one
instrument on one factor of a single joint system (and the **unary** frame
rule for that shape is `QHL.qhl_frame`), but the joint two-program
instrument is not yet formed. Once it exists, the judgment-level rule is
exactly `qCoupling_tensor` applied branchwise. Until then the state-level
rule above is the deliverable.

## No contraction (the impossibility, as a fact)

`tensor_diag_not_additive`: the diagonal `ρ ↦ ρ ⊗ ρ` is **not additive** —
already in dimension 1 there are density matrices with
`(ρ + σ) ⊗ (ρ + σ) ≠ ρ ⊗ ρ + σ ⊗ σ`. This is the algebraic form of
**no-cloning**: a linear (completely positive) map cannot implement
state duplication, since the diagonal is quadratic. It is also the reason
the relational logic has no contraction rule: a coupling witness `σ` on
`H₁ ⊗ H₂` is consumed once per use — there is no map sending a `P`-coupling
of `(ρ₁, ρ₂)` to a `P ⊗ P`-coupling of `(ρ₁ ⊗ ρ₁, ρ₂ ⊗ ρ₂)` naturally in
the witness, because on states the required diagonal fails to be linear.
In effect-algebra terms, a predicate can be added to itself only below half
the identity.

## References

* Unruh, D. — *Quantum relational Hoare logic*, POPL 2019 (the ⊗-rule for
  quantum equality predicates; couplings as tensor-product witnesses).
* Barthe, G., Hsu, J., Ying, M., Yu, N., Zhou, L. — *Relational proofs for
  quantum programs*, POPL 2020.
* Wootters, W. & Zurek, W. — *A single quantum cannot be cloned*, Nature
  299, 1982 (no-cloning; here in its "the diagonal is not linear" form).
-/

open scoped Matrix ComplexOrder
open Matrix Classical

noncomputable section

namespace CatCrypt.Quantum.TensorRule

open CatCrypt.Quantum.PartialTrace
open CatCrypt.Quantum.TensorProduct
open CatCrypt.Quantum.RelationalWP

variable {d₁ d₂ e₁ e₂ : ℕ}

/-! ## The middle-swap reindexing

The Kronecker product of the two coupling witnesses lives on
`(d₁·d₂)·(e₁·e₂)` with register order (left₁, left₂, right₁, right₂); the
coupling of the tensored states needs register order
(left₁, right₁, left₂, right₂), i.e. `(d₁·e₁)·(d₂·e₂)`. The middle swap is
the permutation of flattened indices realizing this regrouping. -/

/-- The middle-swap index equivalence
    `(d₁·e₁)·(d₂·e₂) ≃ (d₁·d₂)·(e₁·e₂)`. -/
def middleSwap (d₁ e₁ d₂ e₂ : ℕ) :
    Fin ((d₁ * e₁) * (d₂ * e₂)) ≃ Fin ((d₁ * d₂) * (e₁ * e₂)) :=
  (finProdEquiv (d₁ * e₁) (d₂ * e₂)).symm.trans
    (((finProdEquiv d₁ e₁).symm.prodCongr (finProdEquiv d₂ e₂).symm).trans
      ((Equiv.prodProdProdComm (Fin d₁) (Fin e₁) (Fin d₂) (Fin e₂)).trans
        (((finProdEquiv d₁ d₂).prodCongr (finProdEquiv e₁ e₂)).trans
          (finProdEquiv (d₁ * d₂) (e₁ * e₂)))))

/-- Action of the middle swap on composite indices. -/
theorem middleSwap_apply (i₁ : Fin d₁) (i₂ : Fin e₁) (k₁ : Fin d₂)
    (k₂ : Fin e₂) :
    middleSwap d₁ e₁ d₂ e₂
        (finProdEquiv (d₁ * e₁) (d₂ * e₂)
          (finProdEquiv d₁ e₁ (i₁, i₂), finProdEquiv d₂ e₂ (k₁, k₂)))
      = finProdEquiv (d₁ * d₂) (e₁ * e₂)
          (finProdEquiv d₁ d₂ (i₁, k₁), finProdEquiv e₁ e₂ (i₂, k₂)) := by
  simp [middleSwap, Equiv.prodProdProdComm_apply, Prod.map]

/-! ## The tensored predicate -/

/-- The tensor of two subspace predicates, transported along the middle
    swap: the quantum relational predicate "`P` on the pair of left
    registers and `Q` on the pair of right registers". -/
def tensorProj (P : Proj (d₁ * d₂)) (Q : Proj (e₁ * e₂)) :
    Proj ((d₁ * e₁) * (d₂ * e₂)) where
  val := (P.val ⊗ₖ Q.val).submatrix (middleSwap d₁ e₁ d₂ e₂)
    (middleSwap d₁ e₁ d₂ e₂)
  herm := by
    have h : (P.val ⊗ₖ Q.val).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_kronecker, P.herm, Q.herm]
    exact h.submatrix _
  idem := by
    rw [Matrix.submatrix_mul_equiv, kronecker_mul_kronecker, P.idem, Q.idem]

@[simp] theorem tensorProj_val (P : Proj (d₁ * d₂)) (Q : Proj (e₁ * e₂)) :
    (tensorProj P Q).val = (P.val ⊗ₖ Q.val).submatrix
      (middleSwap d₁ e₁ d₂ e₂) (middleSwap d₁ e₁ d₂ e₂) := rfl

/-! ## Marginals of the transported Kronecker witness

The Fubini step: partial traces of the middle-swapped tensor witness
factor into Kronecker products of partial traces. -/

/-- `tr₂((σ ⊗ τ) ∘ middleSwap) = tr₂ σ ⊗ tr₂ τ`. -/
theorem partialTrace₂_kronecker_middleSwap
    (σ : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ)
    (τ : Matrix (Fin (e₁ * e₂)) (Fin (e₁ * e₂)) ℂ) :
    partialTrace₂ ((σ ⊗ₖ τ).submatrix (middleSwap d₁ e₁ d₂ e₂)
        (middleSwap d₁ e₁ d₂ e₂))
      = partialTrace₂ σ ⊗ₖ partialTrace₂ τ := by
  refine Matrix.ext fun i j => ?_
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ : ∃ p : Fin d₁ × Fin e₁, finProdEquiv d₁ e₁ p = i :=
    ⟨_, (finProdEquiv d₁ e₁).apply_symm_apply i⟩
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ : ∃ p : Fin d₁ × Fin e₁, finProdEquiv d₁ e₁ p = j :=
    ⟨_, (finProdEquiv d₁ e₁).apply_symm_apply j⟩
  rw [partialTrace₂_apply, kronecker_apply]
  simp only [Equiv.symm_apply_apply]
  rw [partialTrace₂_apply, partialTrace₂_apply, Fintype.sum_mul_sum]
  rw [← Equiv.sum_comp (finProdEquiv d₂ e₂) (fun k =>
    ((σ ⊗ₖ τ).submatrix (middleSwap d₁ e₁ d₂ e₂) (middleSwap d₁ e₁ d₂ e₂))
      (finProdEquiv (d₁ * e₁) (d₂ * e₂) (finProdEquiv d₁ e₁ (i₁, i₂), k))
      (finProdEquiv (d₁ * e₁) (d₂ * e₂) (finProdEquiv d₁ e₁ (j₁, j₂), k)))]
  rw [Fintype.sum_prod_type]
  simp only [Matrix.submatrix_apply, middleSwap_apply, kronecker_apply,
    Equiv.symm_apply_apply]

/-- `tr₁((σ ⊗ τ) ∘ middleSwap) = tr₁ σ ⊗ tr₁ τ`. -/
theorem partialTrace₁_kronecker_middleSwap
    (σ : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ)
    (τ : Matrix (Fin (e₁ * e₂)) (Fin (e₁ * e₂)) ℂ) :
    partialTrace₁ ((σ ⊗ₖ τ).submatrix (middleSwap d₁ e₁ d₂ e₂)
        (middleSwap d₁ e₁ d₂ e₂))
      = partialTrace₁ σ ⊗ₖ partialTrace₁ τ := by
  refine Matrix.ext fun i j => ?_
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ : ∃ p : Fin d₂ × Fin e₂, finProdEquiv d₂ e₂ p = i :=
    ⟨_, (finProdEquiv d₂ e₂).apply_symm_apply i⟩
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ : ∃ p : Fin d₂ × Fin e₂, finProdEquiv d₂ e₂ p = j :=
    ⟨_, (finProdEquiv d₂ e₂).apply_symm_apply j⟩
  rw [partialTrace₁_apply, kronecker_apply]
  simp only [Equiv.symm_apply_apply]
  rw [partialTrace₁_apply, partialTrace₁_apply, Fintype.sum_mul_sum]
  rw [← Equiv.sum_comp (finProdEquiv d₁ e₁) (fun k =>
    ((σ ⊗ₖ τ).submatrix (middleSwap d₁ e₁ d₂ e₂) (middleSwap d₁ e₁ d₂ e₂))
      (finProdEquiv (d₁ * e₁) (d₂ * e₂) (k, finProdEquiv d₂ e₂ (i₁, i₂)))
      (finProdEquiv (d₁ * e₁) (d₂ * e₂) (k, finProdEquiv d₂ e₂ (j₁, j₂))))]
  rw [Fintype.sum_prod_type]
  simp only [Matrix.submatrix_apply, middleSwap_apply, kronecker_apply,
    Equiv.symm_apply_apply]

/-! ## The tensor rule (state level, full generality) -/

/-- **The multiplicative rule for quantum couplings**: couplings tensor.
    The witness is the middle-swapped Kronecker product of the two
    witnesses; PSD, support, and both marginals transport structurally. -/
theorem qCoupling_tensor {P : Proj (d₁ * d₂)} {Q : Proj (e₁ * e₂)}
    {ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    {σ₁ : Matrix (Fin e₁) (Fin e₁) ℂ} {σ₂ : Matrix (Fin e₂) (Fin e₂) ℂ}
    (h : QCoupling P ρ₁ ρ₂) (h' : QCoupling Q σ₁ σ₂) :
    QCoupling (tensorProj P Q) (ρ₁ ⊗ₖ σ₁) (ρ₂ ⊗ₖ σ₂) := by
  obtain ⟨κ, hκ⟩ := h
  obtain ⟨ω, hω⟩ := h'
  refine ⟨(κ ⊗ₖ ω).submatrix (middleSwap d₁ e₁ d₂ e₂)
    (middleSwap d₁ e₁ d₂ e₂), ?_, ?_, ?_, ?_⟩
  · exact (QHL.kronecker_posSemidef hκ.psd hω.psd).submatrix _
  · have hP : P.val * κ * P.val = κ := hκ.supp
    have hQ : Q.val * ω * Q.val = ω := hω.supp
    show ((P.val ⊗ₖ Q.val).submatrix (middleSwap d₁ e₁ d₂ e₂)
          (middleSwap d₁ e₁ d₂ e₂))
        * ((κ ⊗ₖ ω).submatrix (middleSwap d₁ e₁ d₂ e₂)
          (middleSwap d₁ e₁ d₂ e₂))
        * ((P.val ⊗ₖ Q.val).submatrix (middleSwap d₁ e₁ d₂ e₂)
          (middleSwap d₁ e₁ d₂ e₂))
      = (κ ⊗ₖ ω).submatrix (middleSwap d₁ e₁ d₂ e₂) (middleSwap d₁ e₁ d₂ e₂)
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      kronecker_mul_kronecker, kronecker_mul_kronecker, hP, hQ]
  · rw [partialTrace₂_kronecker_middleSwap, hκ.marg_fst, hω.marg_fst]
  · rw [partialTrace₁_kronecker_middleSwap, hκ.marg_snd, hω.marg_snd]

/-! ## The frame rule (uncoupled spectator) -/

/-- Every PSD state couples with itself over the trivial predicate, via the
    normalized Kronecker square `tr(σ)⁻¹ • (σ ⊗ σ)` (and the zero witness
    when `σ = 0`). -/
theorem qCoupling_top_self {n : ℕ} {σ : Matrix (Fin n) (Fin n) ℂ}
    (hσ : σ.PosSemidef) : QCoupling (Proj.top (n * n)) σ σ := by
  by_cases h0 : σ = 0
  · subst h0
    exact QCoupling.zero _
  · set t : ℝ := σ.trace.re with ht
    have hnn := hσ.trace_nonneg
    have him : σ.trace.im = 0 := (Complex.nonneg_iff.mp hnn).2.symm
    have hre : 0 ≤ t := (Complex.nonneg_iff.mp hnn).1
    have htr : σ.trace = (t : ℂ) := Complex.ext rfl him
    have hpos : 0 < t := by
      rcases lt_or_eq_of_le hre with h | h
      · exact h
      · exact absurd (hσ.trace_eq_zero_iff.mp (by rw [htr, ← h]; norm_num)) h0
    refine ⟨((t⁻¹ : ℝ) : ℂ) • (σ ⊗ₖ σ), ?_, ?_, ?_, ?_⟩
    · exact (QHL.kronecker_posSemidef hσ hσ).smul
        (Complex.zero_le_real.mpr (inv_nonneg.mpr hre))
    · show (Proj.top (n * n)).val * _ * (Proj.top (n * n)).val = _
      rw [show (Proj.top (n * n)).val = 1 from rfl, one_mul, mul_one]
    · rw [map_smul, partialTrace₂_kronecker, smul_smul, htr,
        ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hpos),
        Complex.ofReal_one, one_smul]
    · rw [map_smul, partialTrace₁_kronecker, smul_smul, htr,
        ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt hpos),
        Complex.ofReal_one, one_smul]

/-- **Frame rule** (state level): tensoring both sides of a coupling with
    the same uncoupled PSD spectator preserves the coupling, at the
    predicate `P ⊗ ⊤`. The special case of `qCoupling_tensor` most useful
    in practice. -/
theorem qCoupling_frame {P : Proj (d₁ * d₂)}
    {ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (h : QCoupling P ρ₁ ρ₂) {n : ℕ} {σ : Matrix (Fin n) (Fin n) ℂ}
    (hσ : σ.PosSemidef) :
    QCoupling (tensorProj P (Proj.top (n * n))) (ρ₁ ⊗ₖ σ) (ρ₂ ⊗ₖ σ) :=
  qCoupling_tensor h (qCoupling_top_self hσ)

/-! ## No contraction: the diagonal is not linear

The impossibility behind the missing contraction rule, as a formal fact
(in the impossibility-as-fact style of `ApproxRelational`'s honest
limitations): `ρ ↦ ρ ⊗ ρ` fails additivity already on 1-dimensional density
matrices, where `⊗ₖ` is literally multiplication of scalars and the failure
is `(a+b)² ≠ a² + b²`. This is no-cloning in algebraic form, and it is why
each coupling witness in the relational logic is consumed exactly once:
no linear operation can turn one `P`-coupling witness into a
`P ⊗ P`-coupling witness of the duplicated states. -/

/-- Concrete witnesses: 1-dimensional density matrices on which the
    diagonal `ρ ↦ ρ ⊗ ρ` fails additivity. -/
theorem exists_tensor_diag_not_additive :
    ∃ ρ σ : Matrix (Fin 1) (Fin 1) ℂ, ρ.PosSemidef ∧ σ.PosSemidef ∧
      ρ.trace = 1 ∧ σ.trace = 1 ∧
      (ρ + σ) ⊗ₖ (ρ + σ) ≠ ρ ⊗ₖ ρ + σ ⊗ₖ σ := by
  refine ⟨1, 1, Matrix.PosSemidef.one, Matrix.PosSemidef.one, ?_, ?_, ?_⟩
  · simp [Matrix.trace_one]
  · simp [Matrix.trace_one]
  · intro hcontra
    have h := congr_fun₂ hcontra 0 0
    simp only [kronecker_apply, Matrix.add_apply, Matrix.one_apply_eq] at h
    norm_num at h

/-- **The diagonal `ρ ↦ ρ ⊗ ρ` is not additive** — the algebraic form of
    no-cloning, and the reason the relational logic has no contraction
    rule. -/
theorem tensor_diag_not_additive :
    ¬ ∀ ρ σ : Matrix (Fin 1) (Fin 1) ℂ,
      (ρ + σ) ⊗ₖ (ρ + σ) = ρ ⊗ₖ ρ + σ ⊗ₖ σ := by
  intro hall
  obtain ⟨ρ, σ, -, -, -, -, hne⟩ := exists_tensor_diag_not_additive
  exact hne (hall ρ σ)

end CatCrypt.Quantum.TensorRule
