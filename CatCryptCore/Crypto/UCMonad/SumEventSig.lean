/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCMonad.ITreeNMetric
public import CatCryptCore.Crypto.CompilerSecurity.EventSum

/-!
# Cross-Protocol Composition via Sum EventSig

Defines `sumEventSig`, combining two event signatures into one via coproduct,
and lifting operations that embed `ITreeN n E₁` into `ITreeN n (sumEventSig E₁ E₂)`.

## Main definitions

* `sumEventSig` — coproduct of two event signatures
* `sumHandler` — combine two handlers into a handler for the sum
* `liftEventLeft` — embed `ITreeN n E₁ α` into `ITreeN n (sumEventSig E₁ E₂) α`
* `liftEventRight` — embed `ITreeN n E₂ α` into `ITreeN n (sumEventSig E₁ E₂) α`

## Main theorems

* `flattenAll_liftEventLeft` — flattening commutes with left lifting
* `flattenAll_liftEventRight` — flattening commutes with right lifting
* `sdistITreeN_liftEventLeft` — sdist preserved under left lifting
* `sdistITreeN_liftEventRight` — sdist preserved under right lifting
* `sdistITreeN_sum_par` — parallel composition across different EventSigs

## Axiom status

**0 axioms**, **0 sorries**. All proofs complete.
-/

@[expose] public section

namespace UCMonad.SumEventSig

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open UCMonad.ITreeNUC
open scoped ENNReal

attribute [local implicit_reducible] UCMonad.ITreeGNUC.ITreeGN

/-! ## Definitions -/

/-- Coproduct of two event signatures: the sum `E₁ +ₑ E₂` of `CompilerSecurity/EventSum`. -/
@[implicit_reducible]
def sumEventSig (E₁ E₂ : EventSig) : EventSig := E₁ +ₑ E₂

/-- Combine two handlers into a handler for the sum EventSig: the `sumHandler` of
`CompilerSecurity/EventSum`. -/
noncomputable def sumHandler {E₁ E₂ : EventSig}
    (h₁ : ∀ e : E₁.Event, SPComp (E₁.Resp e))
    (h₂ : ∀ e : E₂.Event, SPComp (E₂.Resp e)) :
    ∀ e : (sumEventSig E₁ E₂).Event, SPComp ((sumEventSig E₁ E₂).Resp e) :=
  CatCrypt.Crypto.SecureCompilation.sumHandler h₁ h₂

/-- The sum handler answers a left event with the left handler. -/
@[simp] theorem sumHandler_inl {E₁ E₂ : EventSig}
    (h₁ : ∀ e : E₁.Event, SPComp (E₁.Resp e))
    (h₂ : ∀ e : E₂.Event, SPComp (E₂.Resp e))
    (e₁ : E₁.Event) : sumHandler h₁ h₂ (.inl e₁) = h₁ e₁ := rfl

/-- The sum handler answers a right event with the right handler. -/
@[simp] theorem sumHandler_inr {E₁ E₂ : EventSig}
    (h₁ : ∀ e : E₁.Event, SPComp (E₁.Resp e))
    (h₂ : ∀ e : E₂.Event, SPComp (E₂.Resp e))
    (e₂ : E₂.Event) : sumHandler h₁ h₂ (.inr e₂) = h₂ e₂ := rfl

/-! ## Lifting operations -/

/-- Lift `ITreeN n E₁ α` into `ITreeN n (sumEventSig E₁ E₂) α`. -/
noncomputable def liftEventLeft {α : Type} (E₁ E₂ : EventSig) :
    (n : Nat) → ITreeN n E₁ α → ITreeN n (sumEventSig E₁ E₂) α
  | 0, c => c
  | _ + 1, c => SPComp.bind c (fun
    | .inl a => SPComp.pure (.inl a)
    | .inr (.inl k) => SPComp.pure (.inr (.inl (liftEventLeft E₁ E₂ _ k)))
    | .inr (.inr ⟨e, k⟩) =>
        SPComp.pure (.inr (.inr ⟨.inl e, fun r => liftEventLeft E₁ E₂ _ (k r)⟩)))

/-- Lift `ITreeN n E₂ α` into `ITreeN n (sumEventSig E₁ E₂) α`. -/
noncomputable def liftEventRight {α : Type} (E₁ E₂ : EventSig) :
    (n : Nat) → ITreeN n E₂ α → ITreeN n (sumEventSig E₁ E₂) α
  | 0, c => c
  | _ + 1, c => SPComp.bind c (fun
    | .inl a => SPComp.pure (.inl a)
    | .inr (.inl k) => SPComp.pure (.inr (.inl (liftEventRight E₁ E₂ _ k)))
    | .inr (.inr ⟨e, k⟩) =>
        SPComp.pure (.inr (.inr ⟨.inr e, fun r => liftEventRight E₁ E₂ _ (k r)⟩)))

/-- Left lifting of a computation with zero rounds is the identity. -/
@[simp] theorem liftEventLeft_zero {α : Type} (E₁ E₂ : EventSig)
    (c : ITreeN 0 E₁ α) : liftEventLeft E₁ E₂ 0 c = c := rfl

/-- Left lifting of an `n + 1`-round computation runs its first layer and lifts events and
continuation into the sum signature. -/
theorem liftEventLeft_succ {α : Type} (E₁ E₂ : EventSig) (n : Nat)
    (c : ITreeN (n + 1) E₁ α) : liftEventLeft E₁ E₂ (n + 1) c = SPComp.bind c (fun
    | .inl a => SPComp.pure (.inl a)
    | .inr (.inl k) => SPComp.pure (.inr (.inl (liftEventLeft E₁ E₂ n k)))
    | .inr (.inr ⟨e, k⟩) =>
        SPComp.pure (.inr (.inr ⟨.inl e, fun r => liftEventLeft E₁ E₂ n (k r)⟩))) := rfl

/-- Right lifting of a computation with zero rounds is the identity. -/
@[simp] theorem liftEventRight_zero {α : Type} (E₁ E₂ : EventSig)
    (c : ITreeN 0 E₂ α) : liftEventRight E₁ E₂ 0 c = c := rfl

/-- Right lifting of an `n + 1`-round computation runs its first layer and lifts events and
continuation into the sum signature. -/
theorem liftEventRight_succ {α : Type} (E₁ E₂ : EventSig) (n : Nat)
    (c : ITreeN (n + 1) E₂ α) : liftEventRight E₁ E₂ (n + 1) c = SPComp.bind c (fun
    | .inl a => SPComp.pure (.inl a)
    | .inr (.inl k) => SPComp.pure (.inr (.inl (liftEventRight E₁ E₂ n k)))
    | .inr (.inr ⟨e, k⟩) =>
        SPComp.pure (.inr (.inr ⟨.inr e, fun r => liftEventRight E₁ E₂ n (k r)⟩))) := rfl

/-! ## Flattening commutation -/

/-- Flattening commutes with left lifting (single level). -/
theorem flatten_liftEventLeft {α : Type} (E₁ E₂ : EventSig)
    (h₁ : ∀ e : E₁.Event, SPComp (E₁.Resp e))
    (h₂ : ∀ e : E₂.Event, SPComp (E₂.Resp e)) :
    ∀ (n : Nat) (c : ITreeN (n + 1) E₁ α),
    ITreeN.flatten (sumHandler h₁ h₂) n (liftEventLeft E₁ E₂ (n + 1) c) =
    liftEventLeft E₁ E₂ n (ITreeN.flatten h₁ n c) := by
  intro n c
  cases n with
  | zero =>
    change SPComp (ITreeNStep 0 E₁ α) at c
    dsimp only [ITreeN.flatten_zero, ITreeN.flatten_succ, liftEventLeft]
    rw [SPComp.bind_assoc]
    congr 1; funext step
    rcases step with a | k | ⟨e, k⟩ <;> simp only [SPComp.pure_bind, sumHandler_inl]
    all_goals rfl
  | succ m =>
    change SPComp (ITreeNStep (m + 1) E₁ α) at c
    dsimp only [ITreeN.flatten_zero, ITreeN.flatten_succ, liftEventLeft]
    rw [SPComp.bind_assoc, SPComp.bind_assoc]
    congr 1; funext step
    rcases step with a | k | ⟨e, k⟩ <;> simp only [SPComp.pure_bind, sumHandler_inl]
    exact (SPComp.bind_assoc _ _ _).symm

/-- Flattening commutes with right lifting (single level). -/
theorem flatten_liftEventRight {α : Type} (E₁ E₂ : EventSig)
    (h₁ : ∀ e : E₁.Event, SPComp (E₁.Resp e))
    (h₂ : ∀ e : E₂.Event, SPComp (E₂.Resp e)) :
    ∀ (n : Nat) (c : ITreeN (n + 1) E₂ α),
    ITreeN.flatten (sumHandler h₁ h₂) n (liftEventRight E₁ E₂ (n + 1) c) =
    liftEventRight E₁ E₂ n (ITreeN.flatten h₂ n c) := by
  intro n c
  cases n with
  | zero =>
    change SPComp (ITreeNStep 0 E₂ α) at c
    dsimp only [ITreeN.flatten_zero, ITreeN.flatten_succ, liftEventRight]
    rw [SPComp.bind_assoc]
    congr 1; funext step
    rcases step with a | k | ⟨e, k⟩ <;> simp only [SPComp.pure_bind, sumHandler_inr]
    all_goals rfl
  | succ m =>
    change SPComp (ITreeNStep (m + 1) E₂ α) at c
    dsimp only [ITreeN.flatten_zero, ITreeN.flatten_succ, liftEventRight]
    rw [SPComp.bind_assoc, SPComp.bind_assoc]
    congr 1; funext step
    rcases step with a | k | ⟨e, k⟩ <;> simp only [SPComp.pure_bind, sumHandler_inr]
    exact (SPComp.bind_assoc _ _ _).symm

/-! ## FlattenAll commutation -/

/-- FlattenAll commutes with left lifting. -/
theorem flattenAll_liftEventLeft {α : Type} (E₁ E₂ : EventSig)
    (h₁ : ∀ e : E₁.Event, SPComp (E₁.Resp e))
    (h₂ : ∀ e : E₂.Event, SPComp (E₂.Resp e)) :
    ∀ (n : Nat) (c : ITreeN n E₁ α),
    ITreeN.flattenAll (sumHandler h₁ h₂) n (liftEventLeft E₁ E₂ n c) =
    ITreeN.flattenAll h₁ n c := by
  intro n; induction n with
  | zero => intro c; rfl
  | succ n ih =>
    intro c; simp only [ITreeN.flattenAll_zero, ITreeN.flattenAll_succ]
    rw [flatten_liftEventLeft E₁ E₂ h₁ h₂ n c]
    exact ih (ITreeN.flatten h₁ n c)

/-- FlattenAll commutes with right lifting. -/
theorem flattenAll_liftEventRight {α : Type} (E₁ E₂ : EventSig)
    (h₁ : ∀ e : E₁.Event, SPComp (E₁.Resp e))
    (h₂ : ∀ e : E₂.Event, SPComp (E₂.Resp e)) :
    ∀ (n : Nat) (c : ITreeN n E₂ α),
    ITreeN.flattenAll (sumHandler h₁ h₂) n (liftEventRight E₁ E₂ n c) =
    ITreeN.flattenAll h₂ n c := by
  intro n; induction n with
  | zero => intro c; rfl
  | succ n ih =>
    intro c; simp only [ITreeN.flattenAll_zero, ITreeN.flattenAll_succ]
    rw [flatten_liftEventRight E₁ E₂ h₁ h₂ n c]
    exact ih (ITreeN.flatten h₂ n c)

/-! ## sdist preservation -/

/-- Statistical distance is preserved when lifting to the left summand. -/
theorem sdistITreeN_liftEventLeft {β : Type} (E₁ E₂ : EventSig)
    (h₁ : ∀ e : E₁.Event, SPComp (E₁.Resp e))
    (h₂ : ∀ e : E₂.Event, SPComp (E₂.Resp e))
    (n : Nat) {α : Type} (f g : α → ITreeN n E₁ β) :
    sdistITreeN n (sumEventSig E₁ E₂) (sumHandler h₁ h₂)
      (fun a => liftEventLeft E₁ E₂ n (f a))
      (fun a => liftEventLeft E₁ E₂ n (g a)) =
    sdistITreeN n E₁ h₁ f g := by
  simp only [sdistITreeN, sdist, flattenAll_liftEventLeft E₁ E₂ h₁ h₂]

/-- Statistical distance is preserved when lifting to the right summand. -/
theorem sdistITreeN_liftEventRight {β : Type} (E₁ E₂ : EventSig)
    (h₁ : ∀ e : E₁.Event, SPComp (E₁.Resp e))
    (h₂ : ∀ e : E₂.Event, SPComp (E₂.Resp e))
    (n : Nat) {α : Type} (f g : α → ITreeN n E₂ β) :
    sdistITreeN n (sumEventSig E₁ E₂) (sumHandler h₁ h₂)
      (fun a => liftEventRight E₁ E₂ n (f a))
      (fun a => liftEventRight E₁ E₂ n (g a)) =
    sdistITreeN n E₂ h₂ f g := by
  simp only [sdistITreeN, sdist, flattenAll_liftEventRight E₁ E₂ h₁ h₂]

/-- Parallel composition across different EventSigs: max bound. -/
theorem sdistITreeN_sum_par {E₁ E₂ : EventSig}
    (h₁ : ∀ e : E₁.Event, SPComp (E₁.Resp e))
    (h₂ : ∀ e : E₂.Event, SPComp (E₂.Resp e))
    (n : Nat) {α₁ α₂ β : Type} {ε₁ ε₂ : ℝ≥0∞}
    (f₁ g₁ : α₁ → ITreeN n E₁ β) (f₂ g₂ : α₂ → ITreeN n E₂ β)
    (hf₁ : sdistITreeN n E₁ h₁ f₁ g₁ ≤ ε₁)
    (hf₂ : sdistITreeN n E₂ h₂ f₂ g₂ ≤ ε₂) :
    sdistITreeN n (sumEventSig E₁ E₂) (sumHandler h₁ h₂)
      (fun x : α₁ ⊕ α₂ => match x with
        | .inl a₁ => liftEventLeft E₁ E₂ n (f₁ a₁)
        | .inr a₂ => liftEventRight E₁ E₂ n (f₂ a₂))
      (fun x : α₁ ⊕ α₂ => match x with
        | .inl a₁ => liftEventLeft E₁ E₂ n (g₁ a₁)
        | .inr a₂ => liftEventRight E₁ E₂ n (g₂ a₂)) ≤ ε₁ ⊔ ε₂ := by
  unfold sdistITreeN sdist
  apply iSup_le; intro D; apply iSup_le; intro x; apply iSup_le; intro h₀
  cases x with
  | inl a₁ =>
    simp only [flattenAll_liftEventLeft E₁ E₂ h₁ h₂]
    calc _ ≤ sdistITreeN n E₁ h₁ f₁ g₁ :=
            le_iSup₂_of_le D a₁ (le_iSup_of_le h₀ le_rfl)
      _ ≤ ε₁ := hf₁
      _ ≤ ε₁ ⊔ ε₂ := le_sup_left
  | inr a₂ =>
    simp only [flattenAll_liftEventRight E₁ E₂ h₁ h₂]
    calc _ ≤ sdistITreeN n E₂ h₂ f₂ g₂ :=
            le_iSup₂_of_le D a₂ (le_iSup_of_le h₀ le_rfl)
      _ ≤ ε₂ := hf₂
      _ ≤ ε₁ ⊔ ε₂ := le_sup_right

end UCMonad.SumEventSig
