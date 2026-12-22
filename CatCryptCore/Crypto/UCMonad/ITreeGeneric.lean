/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCMonad.ITreeN
public import CatCryptCore.Crypto.UCMonad.Transformers

/-!
# Bounded ITree as a Monad Transformer over an Arbitrary Base

`ITreeGN M n E α` (`CatCrypt.Crypto.UCMonad.ITreeN`) is the bounded interaction tree
with visible events over an **arbitrary base monad** `M`; `ITreeN` is its
`M := SPComp` instance.

```
ITreeGN M 0 E α       = M α
ITreeGN M (n+1) E α   = M (α ⊕ ITreeGN M n E α ⊕ (Σ e : E.Event, E.Resp e → ITreeGN M n E α))
```

The type, its operations and its monad laws are in `CatCrypt.Crypto.UCMonad.ITreeN`.
This file shows that bounded interaction trees form a **monad transformer**: for every
lawful base monad `M`, every handler, and every depth `n`, `ITreeGN M n E` is a lawful
monad (Section 7b) with the coproduct structure of a `UCMonadBase` (Sections 9–9b), a
statistical distance through `flattenAll` (Section 10) and a monad morphism from the
base (Section 12).
-/

@[expose] public section

namespace UCMonad.ITreeGNUC

open UCMonad
open UCMonad.ITreeNUC (EventSig emptyEvSig ITreeN)
open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto

/-! ## Section 7b: Monad + LawfulMonad Instances -/

/-- Monad instance parameterized by handler. -/
@[reducible] noncomputable def instMonadITreeGN {M : Type → Type} [Monad M] (n : Nat)
    (E : EventSig) (handler : ∀ e : E.Event, M (E.Resp e)) : Monad (ITreeGN M n E) where
  pure := ITreeGN.done n
  bind := ITreeGN.bind' handler n

set_option maxHeartbeats 400000 in
/-- The monad laws of `ITreeGN M n E` for the handler `handler`. -/
@[reducible] noncomputable def instLawfulMonadITreeGN {M : Type → Type} [Monad M] [LawfulMonad M]
    (n : Nat) (E : EventSig) (handler : ∀ e : E.Event, M (E.Resp e)) :
    @LawfulMonad (ITreeGN M n E) (instMonadITreeGN n E handler) := by
  letI : Monad (ITreeGN M n E) := instMonadITreeGN n E handler
  exact LawfulMonad.mk'
    (id_map := itreeGN_bind_done handler n)
    (pure_bind := itreeGN_pure_bind handler n)
    (bind_assoc := itreeGN_bind_assoc handler n)

/-! ## Section 9: Parallel Composition on Sum -/

noncomputable def mapSumITreeGN {M : Type → Type} [Monad M] {α β γ δ : Type} {E : EventSig}
    (handler : ∀ e : E.Event, M (E.Resp e))
    (n : Nat) (f : α → ITreeGN M n E β) (g : γ → ITreeGN M n E δ) :
    (α ⊕ γ) → ITreeGN M n E (β ⊕ δ)
  | .inl a => ITreeGN.bind' handler n (f a) (fun b => ITreeGN.done n (Sum.inl b))
  | .inr c => ITreeGN.bind' handler n (g c) (fun d => ITreeGN.done n (Sum.inr d))

theorem mapSumITreeGN_pure_pure {M : Type → Type} [Monad M] [LawfulMonad M] {α β : Type}
    {E : EventSig} (handler : ∀ e : E.Event, M (E.Resp e)) (n : Nat) :
    mapSumITreeGN handler n (ITreeGN.done (E := E) n : α → ITreeGN M n E α)
      (ITreeGN.done n : β → ITreeGN M n E β) = ITreeGN.done n := by
  funext x; cases x with
  | inl a => exact itreeGN_pure_bind handler n a _
  | inr b => exact itreeGN_pure_bind handler n b _

set_option maxHeartbeats 800000 in
theorem mapSumITreeGN_pure_kleisli {M : Type → Type} [Monad M] [LawfulMonad M]
    {α β γ δ : Type} {E : EventSig} (handler : ∀ e : E.Event, M (E.Resp e)) (n : Nat)
    (f : β → ITreeGN M n E γ) (g : γ → ITreeGN M n E δ) :
    (fun x : α ⊕ β =>
      ITreeGN.bind' handler n
        (mapSumITreeGN handler n (ITreeGN.done n) f x)
        (mapSumITreeGN handler n (ITreeGN.done n) g))
    = mapSumITreeGN handler n (ITreeGN.done n) (fun b => ITreeGN.bind' handler n (f b) g) := by
  funext x; cases x with
  | inl a =>
    change ITreeGN.bind' handler n
      (ITreeGN.bind' handler n (ITreeGN.done n a) (fun b => ITreeGN.done n (Sum.inl b)))
      (mapSumITreeGN handler n (ITreeGN.done n) g) =
      ITreeGN.bind' handler n (ITreeGN.done n a) (fun b => ITreeGN.done n (Sum.inl b))
    rw [itreeGN_pure_bind, itreeGN_pure_bind]
    unfold mapSumITreeGN; dsimp only []
  | inr b =>
    change ITreeGN.bind' handler n
      (ITreeGN.bind' handler n (f b) (fun c => ITreeGN.done n (Sum.inr c)))
      (mapSumITreeGN handler n (ITreeGN.done n) g) =
      ITreeGN.bind' handler n (ITreeGN.bind' handler n (f b) g)
        (fun d => ITreeGN.done n (Sum.inr d))
    rw [itreeGN_bind_assoc, itreeGN_bind_assoc]
    congr 1; funext c
    rw [itreeGN_pure_bind]
    rfl

/-! ## Section 9b: UCMonadBase Instance -/

/-- The coproduct (`UCMonadBase`) structure of the bounded ITree transformer,
parameterized by handler. This is the monad-transformer core: it needs only
`[Monad M] [LawfulMonad M]`, not any metric. -/
@[reducible] noncomputable def instUCMonadBaseITreeGN {M : Type → Type} [Monad M] [LawfulMonad M]
    (n : Nat) (E : EventSig) (handler : ∀ e : E.Event, M (E.Resp e)) :
    UCMonadBase (ITreeGN M n E) := by
  letI : Monad (ITreeGN M n E) := instMonadITreeGN n E handler
  letI : LawfulMonad (ITreeGN M n E) := instLawfulMonadITreeGN n E handler
  exact {
    ucMapSum := mapSumITreeGN handler n
    ucMapSum_inl := fun _f _g _a => rfl
    ucMapSum_inr := fun _f _g _c => rfl
    ucMapSum_pure_pure := mapSumITreeGN_pure_pure handler n
    ucMapSum_pure_kleisli := fun f g => mapSumITreeGN_pure_kleisli handler n f g
  }

open scoped ENNReal

/-! ## Section 10: Flattening Statistical Distance

Port of `ITreeN` §10, with `sdist → UCMonadMetric.ucSdist` over the base `M`.
The metric is the **degenerate flattening** distance: fully flatten both Kleisli
maps to the base monad, then measure them there. -/

noncomputable def sdistITreeGN {M : Type → Type} [UCMonadMetric M] {α β : Type} (n : Nat)
    (E : EventSig) (handler : ∀ e : E.Event, M (E.Resp e))
    (f g : α → ITreeGN M n E β) : ℝ≥0∞ :=
  UCMonadMetric.ucSdist (fun a => ITreeGN.flattenAll handler n (f a))
        (fun a => ITreeGN.flattenAll handler n (g a))

@[simp] theorem sdistITreeGN_self {M : Type → Type} [UCMonadMetric M] {α β : Type} (n : Nat)
    (E : EventSig) (handler : ∀ e : E.Event, M (E.Resp e))
    (f : α → ITreeGN M n E β) : sdistITreeGN n E handler f f = 0 :=
  UCMonadMetric.ucSdist_self _

theorem sdistITreeGN_sym {M : Type → Type} [UCMonadMetric M] {α β : Type} (n : Nat)
    (E : EventSig) (handler : ∀ e : E.Event, M (E.Resp e))
    (f g : α → ITreeGN M n E β) :
    sdistITreeGN n E handler f g = sdistITreeGN n E handler g f :=
  UCMonadMetric.ucSdist_sym _ _

theorem sdistITreeGN_triangle {M : Type → Type} [UCMonadMetric M] {α β : Type} (n : Nat)
    (E : EventSig) (handler : ∀ e : E.Event, M (E.Resp e))
    (f g h : α → ITreeGN M n E β) :
    sdistITreeGN n E handler f h ≤
    sdistITreeGN n E handler f g + sdistITreeGN n E handler g h :=
  UCMonadMetric.ucSdist_triangle _ _ _

/-! ### Game Hop Lemmas for sdistITreeGN (pure ℝ≥0∞ algebra) -/

/-- 2-step sdistITreeGN game hop. -/
theorem sdistITreeGN_game_hop₂ {M : Type → Type} [UCMonadMetric M] {α β : Type} {n : Nat}
    {E : EventSig} {handler : ∀ e : E.Event, M (E.Resp e)}
    {ε₁ ε₂ : ℝ≥0∞} {f₀ f₁ f₂ : α → ITreeGN M n E β}
    (h₁ : sdistITreeGN n E handler f₀ f₁ ≤ ε₁)
    (h₂ : sdistITreeGN n E handler f₁ f₂ ≤ ε₂) :
    sdistITreeGN n E handler f₀ f₂ ≤ ε₁ + ε₂ :=
  le_trans (sdistITreeGN_triangle n E handler f₀ f₁ f₂) (add_le_add h₁ h₂)

/-- 3-step sdistITreeGN game hop. -/
theorem sdistITreeGN_game_hop₃ {M : Type → Type} [UCMonadMetric M] {α β : Type} {n : Nat}
    {E : EventSig} {handler : ∀ e : E.Event, M (E.Resp e)}
    {ε₁ ε₂ ε₃ : ℝ≥0∞} {f₀ f₁ f₂ f₃ : α → ITreeGN M n E β}
    (h₁ : sdistITreeGN n E handler f₀ f₁ ≤ ε₁)
    (h₂ : sdistITreeGN n E handler f₁ f₂ ≤ ε₂)
    (h₃ : sdistITreeGN n E handler f₂ f₃ ≤ ε₃) :
    sdistITreeGN n E handler f₀ f₃ ≤ ε₁ + ε₂ + ε₃ := by
  solve_by_elim [sdistITreeGN_game_hop₂, sdistITreeGN_triangle]

/-- 4-step sdistITreeGN game hop. -/
theorem sdistITreeGN_game_hop₄ {M : Type → Type} [UCMonadMetric M] {α β : Type} {n : Nat}
    {E : EventSig} {handler : ∀ e : E.Event, M (E.Resp e)}
    {ε₁ ε₂ ε₃ ε₄ : ℝ≥0∞} {f₀ f₁ f₂ f₃ f₄ : α → ITreeGN M n E β}
    (h₁ : sdistITreeGN n E handler f₀ f₁ ≤ ε₁)
    (h₂ : sdistITreeGN n E handler f₁ f₂ ≤ ε₂)
    (h₃ : sdistITreeGN n E handler f₂ f₃ ≤ ε₃)
    (h₄ : sdistITreeGN n E handler f₃ f₄ ≤ ε₄) :
    sdistITreeGN n E handler f₀ f₄ ≤ ε₁ + ε₂ + ε₃ + ε₄ := by
  exact le_trans (sdistITreeGN_triangle n E handler f₀ f₃ f₄)
    (add_le_add (sdistITreeGN_game_hop₃ h₁ h₂ h₃) h₄)

/-- 5-step sdistITreeGN game hop. -/
theorem sdistITreeGN_game_hop₅ {M : Type → Type} [UCMonadMetric M] {α β : Type} {n : Nat}
    {E : EventSig} {handler : ∀ e : E.Event, M (E.Resp e)}
    {ε₁ ε₂ ε₃ ε₄ ε₅ : ℝ≥0∞} {f₀ f₁ f₂ f₃ f₄ f₅ : α → ITreeGN M n E β}
    (h₁ : sdistITreeGN n E handler f₀ f₁ ≤ ε₁)
    (h₂ : sdistITreeGN n E handler f₁ f₂ ≤ ε₂)
    (h₃ : sdistITreeGN n E handler f₂ f₃ ≤ ε₃)
    (h₄ : sdistITreeGN n E handler f₃ f₄ ≤ ε₄)
    (h₅ : sdistITreeGN n E handler f₄ f₅ ≤ ε₅) :
    sdistITreeGN n E handler f₀ f₅ ≤ ε₁ + ε₂ + ε₃ + ε₄ + ε₅ := by
  exact le_trans (sdistITreeGN_triangle n E handler f₀ f₄ f₅)
    (add_le_add (sdistITreeGN_game_hop₄ h₁ h₂ h₃ h₄) h₅)

/-- 6-step sdistITreeGN game hop. -/
theorem sdistITreeGN_game_hop₆ {M : Type → Type} [UCMonadMetric M] {α β : Type} {n : Nat}
    {E : EventSig} {handler : ∀ e : E.Event, M (E.Resp e)}
    {ε₁ ε₂ ε₃ ε₄ ε₅ ε₆ : ℝ≥0∞} {f₀ f₁ f₂ f₃ f₄ f₅ f₆ : α → ITreeGN M n E β}
    (h₁ : sdistITreeGN n E handler f₀ f₁ ≤ ε₁)
    (h₂ : sdistITreeGN n E handler f₁ f₂ ≤ ε₂)
    (h₃ : sdistITreeGN n E handler f₂ f₃ ≤ ε₃)
    (h₄ : sdistITreeGN n E handler f₃ f₄ ≤ ε₄)
    (h₅ : sdistITreeGN n E handler f₄ f₅ ≤ ε₅)
    (h₆ : sdistITreeGN n E handler f₅ f₆ ≤ ε₆) :
    sdistITreeGN n E handler f₀ f₆ ≤ ε₁ + ε₂ + ε₃ + ε₄ + ε₅ + ε₆ := by
  exact le_trans (sdistITreeGN_triangle n E handler f₀ f₅ f₆)
    (add_le_add (sdistITreeGN_game_hop₅ h₁ h₂ h₃ h₄ h₅) h₆)

/-- 7-step sdistITreeGN game hop. -/
theorem sdistITreeGN_game_hop₇ {M : Type → Type} [UCMonadMetric M] {α β : Type} {n : Nat}
    {E : EventSig} {handler : ∀ e : E.Event, M (E.Resp e)}
    {ε₁ ε₂ ε₃ ε₄ ε₅ ε₆ ε₇ : ℝ≥0∞} {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ : α → ITreeGN M n E β}
    (h₁ : sdistITreeGN n E handler f₀ f₁ ≤ ε₁)
    (h₂ : sdistITreeGN n E handler f₁ f₂ ≤ ε₂)
    (h₃ : sdistITreeGN n E handler f₂ f₃ ≤ ε₃)
    (h₄ : sdistITreeGN n E handler f₃ f₄ ≤ ε₄)
    (h₅ : sdistITreeGN n E handler f₄ f₅ ≤ ε₅)
    (h₆ : sdistITreeGN n E handler f₅ f₆ ≤ ε₆)
    (h₇ : sdistITreeGN n E handler f₆ f₇ ≤ ε₇) :
    sdistITreeGN n E handler f₀ f₇ ≤ ε₁ + ε₂ + ε₃ + ε₄ + ε₅ + ε₆ + ε₇ := by
  exact le_trans (sdistITreeGN_triangle n E handler f₀ f₆ f₇)
    (add_le_add (sdistITreeGN_game_hop₆ h₁ h₂ h₃ h₄ h₅ h₆) h₇)

/-- 8-step sdistITreeGN game hop. -/
theorem sdistITreeGN_game_hop₈ {M : Type → Type} [UCMonadMetric M] {α β : Type} {n : Nat}
    {E : EventSig} {handler : ∀ e : E.Event, M (E.Resp e)}
    {ε₁ ε₂ ε₃ ε₄ ε₅ ε₆ ε₇ ε₈ : ℝ≥0∞} {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : α → ITreeGN M n E β}
    (h₁ : sdistITreeGN n E handler f₀ f₁ ≤ ε₁)
    (h₂ : sdistITreeGN n E handler f₁ f₂ ≤ ε₂)
    (h₃ : sdistITreeGN n E handler f₂ f₃ ≤ ε₃)
    (h₄ : sdistITreeGN n E handler f₃ f₄ ≤ ε₄)
    (h₅ : sdistITreeGN n E handler f₄ f₅ ≤ ε₅)
    (h₆ : sdistITreeGN n E handler f₅ f₆ ≤ ε₆)
    (h₇ : sdistITreeGN n E handler f₆ f₇ ≤ ε₇)
    (h₈ : sdistITreeGN n E handler f₇ f₈ ≤ ε₈) :
    sdistITreeGN n E handler f₀ f₈ ≤ ε₁ + ε₂ + ε₃ + ε₄ + ε₅ + ε₆ + ε₇ + ε₈ := by
  exact le_trans (sdistITreeGN_triangle n E handler f₀ f₇ f₈)
    (add_le_add (sdistITreeGN_game_hop₇ h₁ h₂ h₃ h₄ h₅ h₆ h₇) h₈)

/-- 9-step sdistITreeGN game hop. -/
theorem sdistITreeGN_game_hop₉ {M : Type → Type} [UCMonadMetric M] {α β : Type} {n : Nat}
    {E : EventSig} {handler : ∀ e : E.Event, M (E.Resp e)}
    {ε₁ ε₂ ε₃ ε₄ ε₅ ε₆ ε₇ ε₈ ε₉ : ℝ≥0∞} {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ : α → ITreeGN M n E β}
    (h₁ : sdistITreeGN n E handler f₀ f₁ ≤ ε₁)
    (h₂ : sdistITreeGN n E handler f₁ f₂ ≤ ε₂)
    (h₃ : sdistITreeGN n E handler f₂ f₃ ≤ ε₃)
    (h₄ : sdistITreeGN n E handler f₃ f₄ ≤ ε₄)
    (h₅ : sdistITreeGN n E handler f₄ f₅ ≤ ε₅)
    (h₆ : sdistITreeGN n E handler f₅ f₆ ≤ ε₆)
    (h₇ : sdistITreeGN n E handler f₆ f₇ ≤ ε₇)
    (h₈ : sdistITreeGN n E handler f₇ f₈ ≤ ε₈)
    (h₉ : sdistITreeGN n E handler f₈ f₉ ≤ ε₉) :
    sdistITreeGN n E handler f₀ f₉ ≤ ε₁ + ε₂ + ε₃ + ε₄ + ε₅ + ε₆ + ε₇ + ε₈ + ε₉ := by
  exact le_trans (sdistITreeGN_triangle n E handler f₀ f₈ f₉)
    (add_le_add (sdistITreeGN_game_hop₈ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈) h₉)

/-- 10-step sdistITreeGN game hop. -/
theorem sdistITreeGN_game_hop₁₀ {M : Type → Type} [UCMonadMetric M] {α β : Type} {n : Nat}
    {E : EventSig} {handler : ∀ e : E.Event, M (E.Resp e)}
    {ε₁ ε₂ ε₃ ε₄ ε₅ ε₆ ε₇ ε₈ ε₉ ε₁₀ : ℝ≥0∞}
    {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ f₁₀ : α → ITreeGN M n E β}
    (h₁ : sdistITreeGN n E handler f₀ f₁ ≤ ε₁)
    (h₂ : sdistITreeGN n E handler f₁ f₂ ≤ ε₂)
    (h₃ : sdistITreeGN n E handler f₂ f₃ ≤ ε₃)
    (h₄ : sdistITreeGN n E handler f₃ f₄ ≤ ε₄)
    (h₅ : sdistITreeGN n E handler f₄ f₅ ≤ ε₅)
    (h₆ : sdistITreeGN n E handler f₅ f₆ ≤ ε₆)
    (h₇ : sdistITreeGN n E handler f₆ f₇ ≤ ε₇)
    (h₈ : sdistITreeGN n E handler f₇ f₈ ≤ ε₈)
    (h₉ : sdistITreeGN n E handler f₈ f₉ ≤ ε₉)
    (h₁₀ : sdistITreeGN n E handler f₉ f₁₀ ≤ ε₁₀) :
    sdistITreeGN n E handler f₀ f₁₀ ≤
      ε₁ + ε₂ + ε₃ + ε₄ + ε₅ + ε₆ + ε₇ + ε₈ + ε₉ + ε₁₀ := by
  exact le_trans (sdistITreeGN_triangle n E handler f₀ f₉ f₁₀)
    (add_le_add (sdistITreeGN_game_hop₉ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉) h₁₀)

/-! ### PPL Lemmas for sdistITreeGN -/

theorem sdistITreeGN_comp_right {M : Type → Type} [UCMonadMetric M] {α β γ : Type} (n : Nat)
    (E : EventSig) (handler : ∀ e : E.Event, M (E.Resp e))
    (f g : α → ITreeGN M n E β) (k : β → ITreeGN M n E γ) :
    sdistITreeGN n E handler (fun a => ITreeGN.bind' handler n (f a) k)
      (fun a => ITreeGN.bind' handler n (g a) k) ≤ sdistITreeGN n E handler f g := by
  (unfold UCMonad.ITreeGNUC.sdistITreeGN;
    simp_all [flattenAll_bind, UCMonadMetric.ucSdist_comp_right])

theorem sdistITreeGN_comp_left {M : Type → Type} [UCMonadMetric M] {α β γ : Type} (n : Nat)
    (E : EventSig) (handler : ∀ e : E.Event, M (E.Resp e))
    (f : α → ITreeGN M n E β) (g₁ g₂ : β → ITreeGN M n E γ) :
    sdistITreeGN n E handler (fun a => ITreeGN.bind' handler n (f a) g₁)
      (fun a => ITreeGN.bind' handler n (f a) g₂) ≤ sdistITreeGN n E handler g₁ g₂ := by
  unfold sdistITreeGN
  simp only [flattenAll_bind]
  exact UCMonadMetric.ucSdist_comp_left _ _ _

/-! ## Section 10b: UCMonadMetric Instance -/

/-- The **flattening** `UCMonadMetric` structure of the bounded ITree transformer,
over an arbitrary base `M` carrying a `UCMonadMetric`. -/
@[reducible] noncomputable def instUCMonadMetricITreeGN {M : Type → Type} [UCMonadMetric M]
    (n : Nat) (E : EventSig) (handler : ∀ e : E.Event, M (E.Resp e)) :
    UCMonadMetric (ITreeGN M n E) := by
  letI : Monad (ITreeGN M n E) := instMonadITreeGN n E handler
  letI : LawfulMonad (ITreeGN M n E) := instLawfulMonadITreeGN n E handler
  exact {
    ucMapSum := mapSumITreeGN handler n
    ucMapSum_inl := fun _f _g _a => rfl
    ucMapSum_inr := fun _f _g _c => rfl
    ucMapSum_pure_pure := mapSumITreeGN_pure_pure handler n
    ucMapSum_pure_kleisli := fun f g => mapSumITreeGN_pure_kleisli handler n f g
    ucSdist := sdistITreeGN n E handler
    ucSdist_self := sdistITreeGN_self n E handler
    ucSdist_sym := sdistITreeGN_sym n E handler
    ucSdist_triangle := sdistITreeGN_triangle n E handler
    ucSdist_comp_right := sdistITreeGN_comp_right n E handler
    ucSdist_comp_left := sdistITreeGN_comp_left n E handler
  }

/-! ## Section 12: Base → ITree Monad Morphism

The headline of the transformer story: `M` embeds into `ITreeGN M n E` via a
`UCMonadMorphism`. A base computation `c : M α` becomes the depth-`n` tree that
runs `c` and immediately returns, doing no interaction; `flattenAll` collapses it
back to `c`, which makes the embedding non-expansive. -/

/-- Embed a base computation as a non-interacting depth-`n` tree. -/
noncomputable def ITreeGN.embedBase {M : Type → Type} [Monad M] {α : Type} {E : EventSig} :
    (n : Nat) → M α → ITreeGN M n E α
  | 0, c => c
  | n + 1, c => ((c : M α) >>= (fun a => (pure (Sum.inl a) : M (ITreeGNStep M n E α))) :
      M (ITreeGNStep M n E α))

theorem embedBase_pure {M : Type → Type} [Monad M] [LawfulMonad M] {α : Type} {E : EventSig}
    (_handler : ∀ e : E.Event, M (E.Resp e)) (n : Nat) (a : α) :
    ITreeGN.embedBase (E := E) n (pure a : M α) = ITreeGN.done n a := by
  cases n with
  | zero => rfl
  | succ n => simp only [ITreeGN.embedBase, pure_bind, ITreeGN.done]; rfl

set_option maxHeartbeats 400000 in
theorem embedBase_bind {M : Type → Type} [Monad M] [LawfulMonad M] {α β : Type} {E : EventSig}
    (handler : ∀ e : E.Event, M (E.Resp e)) (n : Nat) (m : M α) (f : α → M β) :
    ITreeGN.embedBase (E := E) n (m >>= f) =
    ITreeGN.bind' handler n (ITreeGN.embedBase n m) (fun a => ITreeGN.embedBase n (f a)) := by
  cases n with
  | zero => rfl
  | succ n =>
    dsimp only [ITreeGN.embedBase, ITreeGN.bind']
    simp only [bind_assoc, pure_bind]
    rfl

set_option maxHeartbeats 400000 in
theorem flatten_embedBase {M : Type → Type} [Monad M] [LawfulMonad M] {α : Type} {E : EventSig}
    (handler : ∀ e : E.Event, M (E.Resp e)) (n : Nat) (c : M α) :
    ITreeGN.flatten handler n (ITreeGN.embedBase (n + 1) c) = ITreeGN.embedBase n c := by
  cases n with
  | zero =>
    dsimp only [ITreeGN.embedBase, ITreeGN.flatten]
    simp only [bind_assoc, pure_bind, bind_pure]
    rfl
  | succ m =>
    dsimp only [ITreeGN.embedBase, ITreeGN.flatten]
    simp only [bind_assoc, pure_bind]
    rfl

theorem flattenAll_embedBase {M : Type → Type} [Monad M] [LawfulMonad M] {α : Type}
    {E : EventSig} (handler : ∀ e : E.Event, M (E.Resp e)) (n : Nat) (c : M α) :
    ITreeGN.flattenAll handler n (ITreeGN.embedBase n c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ITreeGN.flattenAll_succ, flatten_embedBase handler n c, ih]

theorem embedBase_ucMapSum {M : Type → Type} [UCMonadMetric M] {α β γ δ : Type} {E : EventSig}
    (handler : ∀ e : E.Event, M (E.Resp e)) (n : Nat)
    (f : α → M β) (g : γ → M δ) (x : α ⊕ γ) :
    ITreeGN.embedBase (E := E) n (UCMonadBase.ucMapSum f g x) =
      mapSumITreeGN handler n (fun a => ITreeGN.embedBase n (f a))
        (fun c => ITreeGN.embedBase n (g c)) x := by
  cases x with
  | inl a =>
    rw [UCMonadBase.ucMapSum_inl, embedBase_bind handler n (f a) (fun b => pure (Sum.inl b))]
    show ITreeGN.bind' handler n (ITreeGN.embedBase n (f a))
        (fun b => ITreeGN.embedBase n (pure (Sum.inl b)))
      = ITreeGN.bind' handler n (ITreeGN.embedBase n (f a))
        (fun b => ITreeGN.done n (Sum.inl b))
    congr 1; funext b; exact embedBase_pure handler n (Sum.inl b)
  | inr c =>
    rw [UCMonadBase.ucMapSum_inr, embedBase_bind handler n (g c) (fun d => pure (Sum.inr d))]
    show ITreeGN.bind' handler n (ITreeGN.embedBase n (g c))
        (fun d => ITreeGN.embedBase n (pure (Sum.inr d)))
      = ITreeGN.bind' handler n (ITreeGN.embedBase n (g c))
        (fun d => ITreeGN.done n (Sum.inr d))
    congr 1; funext d; exact embedBase_pure handler n (Sum.inr d)

/-- The base→ITree `UCMonadMorphism`: `ITreeGN M n E` is a monad transformer over
`M`, and the unit of the transformer is a non-expansive UC monad morphism. -/
@[reducible] noncomputable def embedMorphism {M : Type → Type} [UCMonadMetric M]
    (n : Nat) (E : EventSig) (handler : ∀ e : E.Event, M (E.Resp e)) :
    letI : UCMonadMetric (ITreeGN M n E) := instUCMonadMetricITreeGN n E handler
    UCMonadMorphism M (ITreeGN M n E) := by
  letI : UCMonadMetric (ITreeGN M n E) := instUCMonadMetricITreeGN n E handler
  exact {
    lift := fun {α} c => ITreeGN.embedBase (E := E) n c
    lift_pure := fun {α} a => embedBase_pure handler n a
    lift_bind := fun {α β} m f => embedBase_bind handler n m f
    lift_ucMapSum := fun {α β γ δ} f g x => embedBase_ucMapSum handler n f g x
    lift_nonexpansive := fun {α β} f g => by
      have hf : (fun a => ITreeGN.flattenAll handler n (ITreeGN.embedBase n (f a))) = f := by
        funext a; exact flattenAll_embedBase handler n (f a)
      have hg : (fun a => ITreeGN.flattenAll handler n (ITreeGN.embedBase n (g a))) = g := by
        funext a; exact flattenAll_embedBase handler n (g a)
      show UCMonadMetric.ucSdist (T := M)
          (fun a => ITreeGN.flattenAll handler n (ITreeGN.embedBase n (f a)))
          (fun a => ITreeGN.flattenAll handler n (ITreeGN.embedBase n (g a)))
        ≤ UCMonadMetric.ucSdist f g
      exact le_of_eq (by rw [hf, hg])
  }

end UCMonad.ITreeGNUC
