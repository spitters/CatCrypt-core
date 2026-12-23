/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Bridges.IrisBridge.QuantumSep

@[expose] public section

set_option autoImplicit false

/-!
# A Hoare Triple over Separating-Conjunction Assertions

A triple whose assertions are predicates on (subnormalised) states,
`QAssn n = Matrix (Fin n) (Fin n) ℂ → Prop`, the assertion language of the
product separating conjunction `qSep` (`⊛q`) of Zhou–Barthe–Hsu–Ying–Yu
(LICS 2021).

The triple `sepTriple A C B` holds when every positive semidefinite input `ρ`
satisfying `A` is sent, for every outcome `a`, to a branch output `Cₐ(ρ)`
satisfying `B a`. It is the state-transformer reading of the instrument: the
postcondition is outcome-indexed, as for `QHLTotal.qTotal`, and is asserted of
the unnormalised branch output, so the outcome probability `tr Cₐ(ρ)` is part
of the state the postcondition sees. This reading is chosen because the
locality of local instruments on product states (`qSep_localOp₁`,
`qSep_localOp₂`, `qSep_tensor_branch`) is a statement about branch outputs, and
the frame rule then holds without any closure condition on the frame
assertion.

## Main definitions

* `sepTriple` — the triple `{A} C {B}` over state predicates.

## Main results

* `sepTriple_conseq` — consequence.
* `sepTriple_qpure` — return.
* `sepTriple_frame` — from `{A} C {B}` conclude `{A ⊛q R} C ⊗ id {B ⊛q R}`.
* `sepTriple_frame_right` — from `{A} D {B}` conclude `{R ⊛q A} id ⊗ D {R ⊛q B}`.
* `sepTriple_tensor` — from `{A} C {B}` and `{A'} D {B'}` conclude
  `{A ⊛q A'} C ⊗ D {B ⊛q B'}`.

## References

* Zhou, L., Barthe, G., Hsu, J., Ying, M., Yu, N. — *A Quantum
  Interpretation of Bunched Logic & Quantum Separation Logic*, LICS 2021.
-/

open scoped Matrix ComplexOrder

namespace CatCrypt.Quantum.SepTriple

open CatCrypt.Quantum CatCrypt.Quantum.TensorProduct
open CatCrypt.Crypto.IrisBridge

variable {d e : ℕ} {α β : Type}

/-- The triple `{A} C {B}` over state predicates: every positive semidefinite
input satisfying `A` is sent, for each outcome `a`, to a branch output
`Cₐ(ρ)` satisfying `B a`. -/
def sepTriple (A : QAssn d) (C : QComp d α) (B : α → QAssn d) : Prop :=
  ∀ ρ : Matrix (Fin d) (Fin d) ℂ, ρ.PosSemidef → A ρ → ∀ a, B a (C.branch a ρ)

/-- **Consequence**: strengthen the precondition and weaken the
postcondition. -/
theorem sepTriple_conseq {A A' : QAssn d} {C : QComp d α} {B B' : α → QAssn d}
    (h : sepTriple A C B) (hA : ∀ ρ, A' ρ → A ρ) (hB : ∀ a ρ, B a ρ → B' a ρ) :
    sepTriple A' C B' :=
  fun ρ hρ hA' a => hB a _ (h ρ hρ (hA ρ hA') a)

/-- **Return**: `{A} return a₀ {B}` when `A` entails `B a₀` and every other
postcondition holds of the zero state. -/
theorem sepTriple_qpure {A : QAssn d} {B : α → QAssn d} (a₀ : α)
    (h₀ : ∀ ρ, A ρ → B a₀ ρ) (hne : ∀ a, a ≠ a₀ → B a 0) :
    sepTriple A (QComp.qpure a₀) B := by
  intro ρ _ hA a
  by_cases ha : a = a₀
  · subst ha
    simpa [QComp.qpure] using h₀ ρ hA
  · simpa [QComp.qpure, ha] using hne a ha

/-- **Frame rule**: from `{A} C {B}` conclude `{A ⊛q R} C ⊗ id {B ⊛q R}`, for
`C` with completely positive branches acting on the first register. -/
@[deprecated "sepTriple_frame_cp states it over CPComp without the CP hypothesis"
  (since := "2026-12-02")]
theorem sepTriple_frame {A : QAssn d} {C : QComp d α} {B : α → QAssn d}
    (hC : ∀ a, IsCPMap (C.branch a)) (R : QAssn e) (h : sepTriple A C B) :
    sepTriple (A ⊛q R) (localOp₁ (d₂ := e) C hC) (fun a => B a ⊛q R) := by
  rintro _ _ ⟨ρ₁, ρ₂, h₁, h₂, rfl, hA, hR⟩ a
  rw [localOp₁_kronecker]
  exact ⟨C.branch a ρ₁, ρ₂, C.branch_psd a ρ₁ h₁, h₂, rfl, h ρ₁ h₁ hA a, hR⟩

/-- **Frame rule** on the second register: from `{A} D {B}` conclude
`{R ⊛q A} id ⊗ D {R ⊛q B}`. -/
@[deprecated "sepTriple_frame_right_cp states it over CPComp without the CP hypothesis"
  (since := "2026-12-02")]
theorem sepTriple_frame_right {A : QAssn e} {D : QComp e β} {B : β → QAssn e}
    (hD : ∀ b, IsCPMap (D.branch b)) (R : QAssn d) (h : sepTriple A D B) :
    sepTriple (R ⊛q A) (localOp₂ (d₁ := d) D hD) (fun b => R ⊛q B b) := by
  rintro _ _ ⟨ρ₁, ρ₂, h₁, h₂, rfl, hR, hA⟩ b
  rw [localOp₂_kronecker]
  exact ⟨ρ₁, D.branch b ρ₂, h₁, D.branch_psd b ρ₂ h₂, rfl, hR, h ρ₂ h₂ hA b⟩

/-- **Tensor rule**: from `{A} C {B}` and `{A'} D {B'}` conclude
`{A ⊛q A'} C ⊗ D {B ⊛q B'}`, with the joint outcome `(a, b)`. -/
@[deprecated "sepTriple_tensor_cp states it over CPComp without the CP hypothesis"
  (since := "2026-12-02")]
theorem sepTriple_tensor {A : QAssn d} {C : QComp d α} {B : α → QAssn d}
    {A' : QAssn e} {D : QComp e β} {B' : β → QAssn e}
    (hC : ∀ a, IsCPMap (C.branch a)) (hD : ∀ b, IsCPMap (D.branch b))
    (h : sepTriple A C B) (h' : sepTriple A' D B') :
    sepTriple (A ⊛q A') (C.tensor D hC hD) (fun ab => B ab.1 ⊛q B' ab.2) := by
  rintro _ _ ⟨ρ₁, ρ₂, h₁, h₂, rfl, hA, hA'⟩ ⟨a, b⟩
  rw [QComp.tensor_branch_kronecker]
  exact ⟨C.branch a ρ₁, D.branch b ρ₂, C.branch_psd a ρ₁ h₁,
    D.branch_psd b ρ₂ h₂, rfl, h ρ₁ h₁ hA a, h' ρ₂ h₂ hA' b⟩

end CatCrypt.Quantum.SepTriple
