/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QOTPInsecure

/-!
# BB84 preparation of a bit in a basis

The amplitude `1 / √2`, the Hadamard operator, the basis change of a BB84 basis and the Kraus
operators that prepare a bit in a basis, with their completeness relation, and two zero-branch
lemmas for composite and deterministic subinstruments.

## Main definitions

* `BB84.amp`, `BB84.hadM`: the amplitude and the Hadamard operator.
* `BB84.basisM`: the basis change of a basis.
* `BB84.bitOf`, `BB84.prepK`: the encoded bit and the preparation operators.

## Main results

* `BB84.basisM_mul_self`, `BB84.conjTranspose_basisM`: the basis change is a self-adjoint
  involution.
* `BB84.prepK_complete`: the completeness relation of the preparation.
* `branch_bind_eq_zero`, `pure_branch_apply_eq_zero`: zero branches of composites and of
  deterministic outcomes.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Quantum

open Matrix

namespace BB84

open CatCrypt.Quantum.QOTPInsecure (eprAmp eprAmp_mul_self)

/-- The amplitude `1 / √2`. -/
noncomputable abbrev amp : ℂ := (eprAmp 1 : ℂ)

/-- `amp ^ 2 = 1 / 2`. -/
theorem amp_mul_amp : amp * amp = 2⁻¹ := by
  simpa using eprAmp_mul_self (n := 1)

/-- The amplitude is real. -/
theorem star_amp : star amp = amp := by
  simp [amp, Complex.conj_ofReal]

/-- The Hadamard operator. -/
noncomputable def hadM : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => amp * (-1) ^ (i.val * j.val)

/-- The Hadamard operator is self-inverse. -/
theorem hadM_mul_self : hadM * hadM = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadM, Matrix.mul_apply, Fin.sum_univ_two, amp_mul_amp]
  norm_num

/-- The Hadamard operator is self-adjoint. -/
theorem conjTranspose_hadM : hadMᴴ = hadM := by
  ext i j
  simp [hadM, conjTranspose_apply, star_amp, mul_comm i.val]

/-- The basis change of basis `θ`: the identity for `θ = 0`, the Hadamard operator otherwise. -/
noncomputable def basisM (θ : ℕ) : Matrix (Fin 2) (Fin 2) ℂ := if θ = 0 then 1 else hadM

/-- The basis change is self-inverse. -/
theorem basisM_mul_self (θ : ℕ) : basisM θ * basisM θ = 1 := by
  unfold basisM
  split_ifs
  · exact Matrix.one_mul 1
  · exact hadM_mul_self

/-- The basis change is self-adjoint. -/
theorem conjTranspose_basisM (θ : ℕ) : (basisM θ)ᴴ = basisM θ := by
  unfold basisM
  split_ifs
  · exact conjTranspose_one
  · exact conjTranspose_hadM

/-- The bit encoded by a natural number. -/
def bitOf (x : ℕ) : Fin 2 := if x = 0 then 0 else 1

/-- The Kraus operators `|v⟩⟨c|` of the preparation of `v = B_θ |x⟩`. -/
noncomputable def prepK (x θ : ℕ) (c : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun y z => if z = c then basisM θ y (bitOf x) else 0

/-- The preparation operators satisfy the completeness relation. -/
theorem prepK_complete (x θ : ℕ) : ∑ c, (prepK x θ c)ᴴ * prepK x θ c = 1 := by
  have hU : (basisM θ)ᴴ * basisM θ = 1 := by rw [conjTranspose_basisM, basisM_mul_self]
  have hcol := congrFun (congrFun hU (bitOf x)) (bitOf x)
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at hcol
  ext z z'
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, prepK, of_apply,
    Matrix.one_apply]
  fin_cases z <;> fin_cases z' <;> simp [Fin.sum_univ_two] at hcol ⊢ <;> linear_combination hcol

end BB84

section ZeroBranch

open _root_.Quantum CatCrypt.Quantum.ReactiveUC

/-- A composite has a zero branch at `r` when every continuation reached from the finitely many
nonzero branches of the first stage has a zero branch at `r`. -/
theorem branch_bind_eq_zero {A B C α β : Type} [Fintype A] [Fintype B] [Fintype C]
    (p : SubInstrument A B α) (k : α → SubInstrument B C β) (s : Finset α)
    (hs : ∀ a ∉ s, p.branch a = 0) (r : β) (h : ∀ a ∈ s, (k a).branch r = 0) :
    (p.bind k).branch r = 0 := by
  rw [SubInstrument.bind, DSubInstrument.branch_bind_apply_of_forall_notMem _ _ hs]
  exact Finset.sum_eq_zero fun a ha => by rw [h a ha, LinearMap.zero_comp]

/-- The branch at `r` of a deterministic outcome `x` vanishes on a state that vanishes when
`r = x`. -/
theorem pure_branch_apply_eq_zero {A α : Type} [Fintype A] (x r : α) (v : Matrix A A ℂ)
    (h : r = x → v = 0) : (SubInstrument.pure x : SubInstrument A A α).branch r v = 0 := by
  by_cases hr : r = x
  · subst hr
    rw [SubInstrument.branch_pure_self, LinearMap.id_apply, h rfl]
  · rw [SubInstrument.branch_pure_of_ne hr, LinearMap.zero_apply]

end ZeroBranch

end CatCrypt.Crypto.Choreography.Quantum
