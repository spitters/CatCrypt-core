/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.InstrumentTensor
import Mathlib.Tactic.Linter.Style

@[expose] public section

set_option autoImplicit false

/-!
# The quantum product-`∗`: separation logic over density operators

The quantum face of the `IrisBridge` separation-logic program: `qSep`
(`⊛q`, scoped) splits a state on a composite register into a Kronecker
product of PSD states on the factors — the **product-`∗`** of quantum
separation logic (Zhou–Barthe–Hsu–Ying–Yu, LICS 2021), built directly on
`CatCrypt.Quantum`'s instrument tensor (`QComp.tensor`, `localOp₁/₂`).

## Design notes (what quantizes, and how)

* The components are existentially quantified PSD factors, the design of the
  classical independence conjunction. A formulation through marginals states the
  same assertion: a unit-trace positive semidefinite `ρ` is a Kronecker
  product of PSD factors exactly when `ρ = tr₂ ρ ⊗ₖ tr₁ ρ`, and an
  unnormalised one exactly when `tr ρ • ρ = tr₂ ρ ⊗ₖ tr₁ ρ`
  A Bell state has maximally mixed marginals and satisfies neither form.
* Register disjointness is **type-level** (the dimension split `d * e`), so
  no register-disjointness or component-losslessness condition is needed: associativity
  and commutativity are unconditional, at the price of explicit dimension
  reindexing (`qReindex` along `swapDims`/`assocDims` — Kronecker is
  commutative/associative only up to these index equivalences).
* The `⊗ₖ`-factorization hypothesis in the laws below is the same
  separability side condition `qRHoare_frame`/`qRHoare_tensor` take
  (`InstrumentTensor.lean`): on entangled inputs, none of this is available
  from black-box per-factor data — measuring half an entangled pair
  *steers* the other half, which is exactly the failure of
  `qSep_measure_collapse` without the product hypothesis.

## Main results

* `measureBasis` — the computational-basis measurement instrument, via
  `QComp.ofKraus`; branch action `measureBasis_branch_apply`
* `qSep_comm` / `qSep_assoc` / `qSep_assoc'` — the commutative-monoid laws
  of `⊛q`, through explicit dimension reindexing
* `qSep_localOp₁` / `qSep_localOp₂` / `qSep_tensor_branch` — **frame
  preservation**: local instruments update their component and pass the
  other through untouched (the unary SL reading of `qRHoare_frame`)
* `qSep_prepare` — *preparation allocates*: tensoring with a freshly
  prepared register is the quantum form of sampling into a fresh cell, and here it
  is definitional
* `measure_prepared_collapse` / `qSep_measure_collapse` /
  `measure_prepared_born` — **observation collapses the measured factor and
  disturbs nothing else**: the quantum form of conditioning. Measuring an
  independently prepared register in the computational basis yields
  `σ x x • (ρ ⊗ₖ |x⟩⟨x|)`: Born weight, collapsed cell, first factor
  *exactly* `ρ`. The normalized conditional satisfies
  `P ⊛q (· = |x⟩⟨x|)`.

## References

* Zhou, Barthe, Hsu, Ying, Yu, *A Quantum Interpretation of Bunched Logic &
  Quantum Separation Logic*, LICS 2021 (the product-`∗` and frame rule)
* Barthe–Hsu–Liao POPL 2020 (PSL — the classical independence-`∗` this
  mirrors)
-/

namespace CatCrypt.Crypto.IrisBridge

open CatCrypt.Quantum CatCrypt.Quantum.TensorProduct CatCrypt.Quantum.QRHL
open Matrix
open scoped ComplexOrder

/-! ## The computational-basis measurement instrument -/

/-- The diagonal projector is self-adjoint. -/
theorem single_diag_conjTranspose {n : ℕ} (x : Fin n) :
    (Matrix.single x x (1 : ℂ))ᴴ = Matrix.single x x 1 := by
  ext i j
  by_cases hxi : x = i <;> by_cases hxj : x = j <;>
    simp [Matrix.conjTranspose_apply, Matrix.single_apply, hxi, hxj]

/-- Diagonal rank-one projectors resolve the identity. -/
theorem sum_single_diag_eq_one (n : ℕ) :
    ∑ x : Fin n, Matrix.single x x (1 : ℂ) = 1 := by
  ext i j
  rw [Matrix.sum_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, Finset.sum_eq_single i]
    · simp
    · intro x _ hxi
      simp [hxi]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · rw [Matrix.one_apply_ne hij]
    refine Finset.sum_eq_zero fun x _ => ?_
    simp only [Matrix.single_apply]
    rw [ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact hij rfl

/-- The computational-basis measurement: Kraus operators `|x⟩⟨x|`. -/
noncomputable def measureBasis (n : ℕ) : QComp n (Fin n) :=
  QComp.ofKraus (fun x => Matrix.single x x 1)
    (by
      calc ∑ x : Fin n, (Matrix.single x x (1 : ℂ))ᴴ * Matrix.single x x 1
          = ∑ x : Fin n, Matrix.single x x (1 : ℂ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [single_diag_conjTranspose, Matrix.single_mul_single_same,
              one_mul]
        _ = 1 := sum_single_diag_eq_one n)

set_option linter.unusedSimpArgs false in
/-- The branch action of the basis measurement: project and weight by the
diagonal entry. -/
theorem measureBasis_branch_apply {n : ℕ} (x : Fin n)
    (ρ : Matrix (Fin n) (Fin n) ℂ) :
    (measureBasis n).branch x ρ = ρ x x • Matrix.single x x 1 := by
  show Matrix.single x x 1 * ρ * (Matrix.single x x (1 : ℂ))ᴴ = _
  rw [single_diag_conjTranspose]
  have hleft : Matrix.single x x (1 : ℂ) * ρ =
      Matrix.of fun i k => if x = i then ρ x k else 0 := by
    ext i k
    by_cases hxi : x = i <;>
      simp [Matrix.mul_apply, Matrix.single_apply, hxi, ite_and, ite_mul,
        mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  rw [hleft]
  ext i j
  by_cases hxi : x = i <;> by_cases hxj : x = j <;>
    simp [Matrix.mul_apply, Matrix.single_apply, Matrix.smul_apply, hxi, hxj,
      ite_and, ite_mul, mul_ite, smul_eq_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq']


/-- Each measurement branch is completely positive. -/
theorem measureBasis_branch_isCPMap {n : ℕ} :
    ∀ x : Fin n, IsCPMap ((measureBasis n).branch x) := fun x =>
  isCPMap_conj (Matrix.single x x 1) _ (fun _ => rfl)

/-- `|x⟩⟨x|` is PSD. -/
theorem single_diag_posSemidef {n : ℕ} (x : Fin n) :
    (Matrix.single x x (1 : ℂ)).PosSemidef := by
  have hsq : Matrix.single x x (1 : ℂ) * Matrix.single x x 1 =
      Matrix.single x x 1 := by
    rw [Matrix.single_mul_single_same, one_mul]
  have h := Matrix.posSemidef_conjTranspose_mul_self (Matrix.single x x (1 : ℂ))
  rwa [single_diag_conjTranspose, hsq] at h

/-! ## The quantum product-`∗` -/

/-- Assertions on (unnormalized) states of an `n`-dimensional register. -/
abbrev QAssn (n : ℕ) := Matrix (Fin n) (Fin n) ℂ → Prop

/-- **The quantum product-`∗`**: the joint state factors as a Kronecker
product of PSD states on the two registers, with `P` and `Q` on the
factors. Existential components (a design that carries over from the
classical independence conjunction); the split is type-level, so no disjointness or
losslessness side conditions arise. -/
def qSep {d e : ℕ} (P : QAssn d) (Q : QAssn e) : QAssn (d * e) := fun ρ =>
  ∃ ρ₁ ρ₂, ρ₁.PosSemidef ∧ ρ₂.PosSemidef ∧ ρ = ρ₁ ⊗ₖ ρ₂ ∧ P ρ₁ ∧ Q ρ₂

@[inherit_doc] scoped infixr:55 " ⊛q " => qSep

theorem qSep_mono {d e : ℕ} {P P' : QAssn d} {Q Q' : QAssn e}
    (hP : ∀ ρ, P ρ → P' ρ) (hQ : ∀ ρ, Q ρ → Q' ρ)
    {ρ : Matrix (Fin (d * e)) (Fin (d * e)) ℂ}
    (h : (P ⊛q Q) ρ) : (P' ⊛q Q') ρ := by
  obtain ⟨ρ₁, ρ₂, h₁, h₂, hfac, hPm, hQm⟩ := h
  exact ⟨ρ₁, ρ₂, h₁, h₂, hfac, hP _ hPm, hQ _ hQm⟩

/-! ## Dimension reindexing and the monoid laws -/

/-- Reindex a matrix along a dimension equivalence. -/
def qReindex {m n : ℕ} (σ : Fin m ≃ Fin n)
    (ρ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  ρ.submatrix σ σ

/-- The register swap `e * d ≃ d * e`. -/
def swapDims (d e : ℕ) : Fin (e * d) ≃ Fin (d * e) :=
  (finProdEquiv e d).symm.trans
    ((Equiv.prodComm (Fin e) (Fin d)).trans (finProdEquiv d e))

/-- The register reassociation `d * (e * f) ≃ d * e * f`. -/
def assocDims (d e f : ℕ) : Fin (d * (e * f)) ≃ Fin (d * e * f) :=
  (finProdEquiv d (e * f)).symm.trans
    (((Equiv.refl (Fin d)).prodCongr (finProdEquiv e f).symm).trans
      (((Equiv.prodAssoc (Fin d) (Fin e) (Fin f)).symm).trans
        (((finProdEquiv d e).prodCongr (Equiv.refl (Fin f))).trans
          (finProdEquiv (d * e) f))))

/-- Kronecker products commute up to the register swap. -/
theorem kronecker_swap {d e : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (B : Matrix (Fin e) (Fin e) ℂ) :
    qReindex (swapDims d e) (A ⊗ₖ B) = B ⊗ₖ A := by
  ext i j
  obtain ⟨⟨bi, ai⟩, rfl⟩ := (finProdEquiv e d).surjective i
  obtain ⟨⟨bj, aj⟩, rfl⟩ := (finProdEquiv e d).surjective j
  simp only [qReindex, Matrix.submatrix_apply, swapDims, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
    kronecker_apply]
  ring

/-- Kronecker products reassociate up to the register reassociation. -/
theorem kronecker_reassoc {d e f : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (B : Matrix (Fin e) (Fin e) ℂ) (C : Matrix (Fin f) (Fin f) ℂ) :
    qReindex (assocDims d e f) (A ⊗ₖ B ⊗ₖ C) = A ⊗ₖ (B ⊗ₖ C) := by
  ext i j
  obtain ⟨⟨ai, bci⟩, rfl⟩ := (finProdEquiv d (e * f)).surjective i
  obtain ⟨⟨bi, ci⟩, rfl⟩ := (finProdEquiv e f).surjective bci
  obtain ⟨⟨aj, bcj⟩, rfl⟩ := (finProdEquiv d (e * f)).surjective j
  obtain ⟨⟨bj, cj⟩, rfl⟩ := (finProdEquiv e f).surjective bcj
  simp only [qReindex, Matrix.submatrix_apply, assocDims, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
    Prod.map_apply, id_eq, Equiv.prodAssoc_symm_apply, kronecker_apply]
  ring

/-- PSD survives reindexing. -/
theorem qReindex_posSemidef {m n : ℕ} (σ : Fin m ≃ Fin n)
    {ρ : Matrix (Fin n) (Fin n) ℂ} (h : ρ.PosSemidef) :
    (qReindex σ ρ).PosSemidef :=
  h.submatrix σ

/-- Reindexing along an equivalence and its inverse cancels. -/
theorem qReindex_symm {m n : ℕ} (σ : Fin m ≃ Fin n)
    (ρ : Matrix (Fin n) (Fin n) ℂ) :
    qReindex σ.symm (qReindex σ ρ) = ρ := by
  unfold qReindex
  rw [Matrix.submatrix_submatrix]
  simp [Equiv.self_comp_symm]

/-- **Commutativity of `⊛q`**, up to the register swap. -/
theorem qSep_comm {d e : ℕ} {P : QAssn d} {Q : QAssn e}
    {ρ : Matrix (Fin (d * e)) (Fin (d * e)) ℂ}
    (h : (P ⊛q Q) ρ) : (Q ⊛q P) (qReindex (swapDims d e) ρ) := by
  obtain ⟨ρ₁, ρ₂, h₁, h₂, rfl, hPm, hQm⟩ := h
  exact ⟨ρ₂, ρ₁, h₂, h₁, kronecker_swap ρ₁ ρ₂, hQm, hPm⟩

/-- **Associativity of `⊛q`** (forward), up to the register
reassociation. -/
theorem qSep_assoc {d e f : ℕ} {P : QAssn d} {Q : QAssn e} {R : QAssn f}
    {ρ : Matrix (Fin (d * e * f)) (Fin (d * e * f)) ℂ}
    (h : ((P ⊛q Q) ⊛q R) ρ) :
    (P ⊛q (Q ⊛q R)) (qReindex (assocDims d e f) ρ) := by
  obtain ⟨ρ₁₂, ρ₃, h₁₂, h₃, rfl, hPQ, hR⟩ := h
  obtain ⟨ρ₁, ρ₂, h₁, h₂, rfl, hP, hQ⟩ := hPQ
  exact ⟨ρ₁, ρ₂ ⊗ₖ ρ₃, h₁, QHL.kronecker_posSemidef h₂ h₃,
    kronecker_reassoc ρ₁ ρ₂ ρ₃, hP,
    ρ₂, ρ₃, h₂, h₃, rfl, hQ, hR⟩

/-- Associativity, backward: reindexing along the inverse reassociation. -/
theorem qSep_assoc' {d e f : ℕ} {P : QAssn d} {Q : QAssn e} {R : QAssn f}
    {ρ : Matrix (Fin (d * (e * f))) (Fin (d * (e * f))) ℂ}
    (h : (P ⊛q (Q ⊛q R)) ρ) :
    ((P ⊛q Q) ⊛q R) (qReindex (assocDims d e f).symm ρ) := by
  obtain ⟨ρ₁, ρ₂₃, h₁, h₂₃, rfl, hP, hQR⟩ := h
  obtain ⟨ρ₂, ρ₃, h₂, h₃, rfl, hQ, hR⟩ := hQR
  refine ⟨ρ₁ ⊗ₖ ρ₂, ρ₃, QHL.kronecker_posSemidef h₁ h₂, h₃, ?_,
    ⟨ρ₁, ρ₂, h₁, h₂, rfl, hP, hQ⟩, hR⟩
  rw [← kronecker_reassoc ρ₁ ρ₂ ρ₃, qReindex_symm]

/-! ## Frame preservation: local instruments respect `⊛q` -/

/-- A local instrument on the first register updates its `⊛q` component
and passes the second through **untouched** — the unary separation-logic
reading of `qRHoare_frame`. -/
@[deprecated "qSep_localOp₁_cp states it over CPComp without the CP hypothesis"
  (since := "2026-12-02")]
theorem qSep_localOp₁ {d e : ℕ} {α : Type} {P : QAssn d} {Q : QAssn e}
    (C : QComp d α) (hC : ∀ a, IsCPMap (C.branch a)) (a : α)
    {ρ : Matrix (Fin (d * e)) (Fin (d * e)) ℂ}
    (h : (P ⊛q Q) ρ) :
    ((fun ρ₁' => ∃ ρ₁, ρ₁.PosSemidef ∧ P ρ₁ ∧ ρ₁' = C.branch a ρ₁) ⊛q Q)
      ((localOp₁ (d₂ := e) C hC).branch a ρ) := by
  obtain ⟨ρ₁, ρ₂, h₁, h₂, rfl, hPm, hQm⟩ := h
  rw [localOp₁_kronecker]
  exact ⟨C.branch a ρ₁, ρ₂, C.branch_psd a ρ₁ h₁, h₂, rfl,
    ⟨ρ₁, h₁, hPm, rfl⟩, hQm⟩

/-- A local instrument on the second register: mirror. -/
@[deprecated "qSep_localOp₂_cp states it over CPComp without the CP hypothesis"
  (since := "2026-12-02")]
theorem qSep_localOp₂ {d e : ℕ} {β : Type} {P : QAssn d} {Q : QAssn e}
    (D : QComp e β) (hD : ∀ b, IsCPMap (D.branch b)) (b : β)
    {ρ : Matrix (Fin (d * e)) (Fin (d * e)) ℂ}
    (h : (P ⊛q Q) ρ) :
    (P ⊛q (fun ρ₂' => ∃ ρ₂, ρ₂.PosSemidef ∧ Q ρ₂ ∧ ρ₂' = D.branch b ρ₂))
      ((localOp₂ (d₁ := d) D hD).branch b ρ) := by
  obtain ⟨ρ₁, ρ₂, h₁, h₂, rfl, hPm, hQm⟩ := h
  rw [localOp₂_kronecker]
  exact ⟨ρ₁, D.branch b ρ₂, h₁, D.branch_psd b ρ₂ h₂, rfl, hPm,
    ⟨ρ₂, h₂, hQm, rfl⟩⟩

/-- The tensor of instruments updates both `⊛q` components in parallel
(the unary reading of `qRHoare_tensor`). -/
@[deprecated "qSep_tensor_branch_cp states it over CPComp without the CP hypothesis"
  (since := "2026-12-02")]
theorem qSep_tensor_branch {d e : ℕ} {α β : Type} {P : QAssn d} {Q : QAssn e}
    (C : QComp d α) (D : QComp e β)
    (hC : ∀ a, IsCPMap (C.branch a)) (hD : ∀ b, IsCPMap (D.branch b))
    (a : α) (b : β)
    {ρ : Matrix (Fin (d * e)) (Fin (d * e)) ℂ}
    (h : (P ⊛q Q) ρ) :
    ((fun ρ₁' => ∃ ρ₁, ρ₁.PosSemidef ∧ P ρ₁ ∧ ρ₁' = C.branch a ρ₁) ⊛q
     (fun ρ₂' => ∃ ρ₂, ρ₂.PosSemidef ∧ Q ρ₂ ∧ ρ₂' = D.branch b ρ₂))
      ((C.tensor D hC hD).branch (a, b) ρ) := by
  obtain ⟨ρ₁, ρ₂, h₁, h₂, rfl, hPm, hQm⟩ := h
  rw [QComp.tensor_branch_kronecker]
  exact ⟨C.branch a ρ₁, D.branch b ρ₂, C.branch_psd a ρ₁ h₁,
    D.branch_psd b ρ₂ h₂, rfl, ⟨ρ₁, h₁, hPm, rfl⟩, ⟨ρ₂, h₂, hQm, rfl⟩⟩

/-! ## Preparation allocates -/

/-- **Preparation allocates**: extending the system by a freshly prepared
register is `⊛q`-extension, here
definitional because preparation *is* tensoring. -/
theorem qSep_prepare {d e : ℕ} {P : QAssn d}
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef)
    (σ : Matrix (Fin e) (Fin e) ℂ) (hσ : σ.PosSemidef) (hP : P ρ) :
    (P ⊛q (· = σ)) (ρ ⊗ₖ σ) :=
  ⟨ρ, σ, hρ, hσ, rfl, hP, rfl⟩

/-! ## Observation collapses the measured factor (quantum conditioning) -/

/-- **Quantum conditioning**: measuring an independently prepared
register in the computational basis yields the Born weight times the
collapsed product — the first factor is *exactly* `ρ`, untouched by the
observation. On entangled inputs this fails (steering); the `⊗ₖ` shape is
the quantum content of the independence hypothesis. -/
theorem measure_prepared_collapse {d e : ℕ}
    (ρ : Matrix (Fin d) (Fin d) ℂ) (σ : Matrix (Fin e) (Fin e) ℂ)
    (x : Fin e) :
    (localOp₂ (d₁ := d) (measureBasis e) measureBasis_branch_isCPMap).branch
        x (ρ ⊗ₖ σ) =
      σ x x • (ρ ⊗ₖ Matrix.single x x 1) := by
  rw [localOp₂_kronecker, measureBasis_branch_apply]
  ext i j
  simp only [kronecker_apply, Matrix.smul_apply, Matrix.single_apply,
    smul_eq_mul]
  ring

/-- Born statistics of the prepared-register measurement. -/
theorem measure_prepared_born {d e : ℕ}
    (ρ : Matrix (Fin d) (Fin d) ℂ) (σ : Matrix (Fin e) (Fin e) ℂ)
    (x : Fin e) :
    ((localOp₂ (d₁ := d) (measureBasis e)
        measureBasis_branch_isCPMap).branch x (ρ ⊗ₖ σ)).trace =
      ρ.trace * σ x x := by
  rw [measure_prepared_collapse, Matrix.trace_smul, trace_kronecker]
  have htr : (Matrix.single x x (1 : ℂ)).trace = 1 := by
    rw [Matrix.trace]
    rw [Finset.sum_eq_single x]
    · simp [Matrix.diag]
    · intro y _ hyx
      simp [Matrix.diag, Ne.symm hyx]
    · intro h; exact absurd (Finset.mem_univ x) h
  rw [htr, mul_one, smul_eq_mul]
  ring

/-- **Observation yields deterministic ownership, `⊛q`-separated**: the
normalized post-measurement state given outcome `x` satisfies
`P ⊛q (· = |x⟩⟨x|)` — the measured cell is collapsed and deterministically
owned, the unmeasured component still satisfies `P` *with the same state*. -/
theorem qSep_measure_collapse {d e : ℕ} {P : QAssn d}
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef)
    (σ : Matrix (Fin e) (Fin e) ℂ) (x : Fin e) (hx : σ x x ≠ 0)
    (hP : P ρ) :
    (P ⊛q (· = Matrix.single x x 1))
      ((σ x x)⁻¹ •
        (localOp₂ (d₁ := d) (measureBasis e)
          measureBasis_branch_isCPMap).branch x (ρ ⊗ₖ σ)) := by
  rw [measure_prepared_collapse, smul_smul, inv_mul_cancel₀ hx, one_smul]
  exact ⟨ρ, Matrix.single x x 1, hρ, single_diag_posSemidef x, rfl, hP, rfl⟩

end CatCrypt.Crypto.IrisBridge
