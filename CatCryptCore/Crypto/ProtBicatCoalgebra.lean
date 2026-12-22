/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

import all Init.Data.Repr
public import CatCryptCore.Crypto.ProtBicatFramed
public import CatCryptCore.Crypto.UCMonad.ITreeN

/-!
# Coalgebraic Connection: T-Coalgebras and Framing

This file connects the framed bicategory to the coalgebraic view of
probabilistic computation.

## Key ideas

* **T-coalgebra**: A pair `(S, δ : S → T (A ⊕ S ⊕ ...))` — an automaton
  whose transitions are T-valued.
* **Coalgebra map**: A function `f : S₁ → S₂` such that `δ₂ ∘ f = T(f) ∘ δ₁`.
  These are step-preserving maps between automata.
* **Bisimulation**: A span in the category of T-coalgebras corresponds to
  a loose morphism in the coPara bicategory.
* **Strong bisimulation**: A representable coPara morphism (= companion).

## Main definitions

* `IsCoalgMap` — predicate for coalgebra morphisms
* `coalg_companion` — coalgebra maps give companions
* `Bisimulation` — bisimulation as span
* `bisim_to_protMor` — bisimulation gives a ProtMor
-/

@[expose] public section

set_option autoImplicit true

namespace UCMonad

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open scoped ENNReal
open Classical

/-! ## T-Coalgebras -/

/-- A T-coalgebra: a state space with a transition map into T. -/
structure TCoalg (T : Type → Type) [Monad T] (A : Type) where
  /-- State space -/
  State : Type
  /-- Transition: from state, produce output or next state -/
  step : State → T (A ⊕ State)

/-- A coalgebra map between T-coalgebras: a state function that commutes
    with transitions. -/
structure IsCoalgMap {T : Type → Type} [Monad T] {A : Type}
    (C₁ C₂ : TCoalg T A) (f : C₁.State → C₂.State) : Prop where
  /-- Commutativity: stepping after mapping = mapping after stepping -/
  comm : ∀ s, C₂.step (f s) = C₁.step s >>= fun x => match x with
    | .inl a => pure (.inl a)
    | .inr s' => pure (.inr (f s'))

/-- Identity is always a coalgebra map. -/
theorem isCoalgMap_id {T : Type → Type} [Monad T] [LawfulMonad T] {A : Type}
    (C : TCoalg T A) : IsCoalgMap C C id where
  comm s := by
    simp only [id]
    have : ∀ x : A ⊕ C.State, (match x with
      | Sum.inl a => pure (Sum.inl a) | Sum.inr s' => pure (Sum.inr s'))
      = (pure x : T (A ⊕ C.State)) := by intro x; cases x <;> rfl
    simp only [this, bind_pure]

/-- Composition of coalgebra maps is a coalgebra map. -/
theorem isCoalgMap_comp {T : Type → Type} [Monad T] [LawfulMonad T] {A : Type}
    {C₁ C₂ C₃ : TCoalg T A} {f : C₁.State → C₂.State} {g : C₂.State → C₃.State}
    (hf : IsCoalgMap C₁ C₂ f) (hg : IsCoalgMap C₂ C₃ g) :
    IsCoalgMap C₁ C₃ (g ∘ f) where
  comm := by
    intro s
    rw [Function.comp_apply, hg.comm (f s), hf.comm s, bind_assoc]
    congr 1; funext x; cases x with
    | inl a => simp [pure_bind]
    | inr s' => simp [pure_bind]

/-! ## Coalgebra Maps Give Companions -/

/-- A T-coalgebra gives a ProtObj with a given input type and initialization. -/
noncomputable def TCoalg.toProtObjWith {T : Type → Type} [UCMonadBase T]
    (C : TCoalg T A) (I : Type) (init : I → C.State) : ProtObj T I A where
  iface := C.State
  prot := fun i => C.step (init i)

/-- A coalgebra map `f : C₁.State → C₂.State` gives a companion-like structure:
    it maps C₁'s interface to C₂'s interface while preserving the protocol.

    Both coalgebras are viewed as `ProtObj T C₁.State A`, where C₁ uses `id`
    as initialization and C₂ uses `f` as initialization. -/
noncomputable def coalg_companion {T : Type → Type} [UCMonadBase T]
    {A : Type} {C₁ C₂ : TCoalg T A}
    {f : C₁.State → C₂.State} (hf : IsCoalgMap C₁ C₂ f) :
    ProtMor (C₁.toProtObjWith C₁.State id) (C₂.toProtObjWith C₁.State f) where
  sim := fun s => pure (f s)
  comm := by
    intro s
    -- Goal: C₁.step s >>= UCMonadBase.ucMapSum pure (fun s => pure (f s)) = C₂.step (f s)
    show C₁.step s >>= UCMonadBase.ucMapSum pure (fun s => pure (f s)) = C₂.step (f s)
    rw [hf.comm s]
    -- Now both sides have C₁.step s >>= _, need to show the functions agree
    congr 1; funext x; cases x with
    | inl a => rw [UCMonadBase.ucMapSum_inl]; simp
    | inr s' => rw [UCMonadBase.ucMapSum_inr]; simp

/-! ## Bisimulation -/

/-- A bisimulation between two T-coalgebras is a span:
    a witness coalgebra R with coalgebra maps into both C₁ and C₂. -/
structure Bisimulation {T : Type → Type} [Monad T] {A : Type}
    (C₁ C₂ : TCoalg T A) where
  /-- The witness (relation) coalgebra -/
  witness : TCoalg T A
  /-- Left projection -/
  left : witness.State → C₁.State
  /-- Right projection -/
  right : witness.State → C₂.State
  /-- Left projection is a coalgebra map -/
  left_coalg : IsCoalgMap witness C₁ left
  /-- Right projection is a coalgebra map -/
  right_coalg : IsCoalgMap witness C₂ right

/-- A bisimulation with surjective left leg gives a function `C₁.State → C₂.State`
    that can be used to build a ProtMor. -/
noncomputable def Bisimulation.toFun {T : Type → Type} [Monad T] {A : Type}
    {C₁ C₂ : TCoalg T A} (R : Bisimulation C₁ C₂)
    (hsurj : Function.Surjective R.left) : C₁.State → C₂.State :=
  fun s₁ => R.right (Classical.choose (hsurj s₁))

/-- A bisimulation with bijective left leg gives rise to a ProtMor.

    The left leg must be injective (in addition to surjective) so that the
    induced function `toFun` is well-defined up to the right projection:
    different witnesses for the same `C₁`-state must map to the same
    `C₂`-state. -/
noncomputable def bisim_to_protMor {T : Type → Type} [UCMonadBase T] {A : Type}
    {C₁ C₂ : TCoalg T A} (R : Bisimulation C₁ C₂)
    (hsurj : Function.Surjective R.left)
    (hinj : Function.Injective R.left) :
    let g := R.toFun hsurj
    ProtMor (C₁.toProtObjWith C₁.State id) (C₂.toProtObjWith C₁.State g) where
  sim := fun s₁ => pure (R.toFun hsurj s₁)
  comm := by
    intro s
    -- Let w be the chosen witness for s
    set w := Classical.choose (hsurj s) with hw_def
    have hleft : R.left w = s := Classical.choose_spec (hsurj s)
    -- Unfold toFun on the RHS
    show C₁.step s >>= UCMonadBase.ucMapSum pure (fun s₁ => pure (R.toFun hsurj s₁))
       = C₂.step (R.right w)
    -- Use the coalgebra map conditions to rewrite both sides via witness.step w
    rw [R.right_coalg.comm w]
    rw [← hleft, R.left_coalg.comm w]
    rw [bind_assoc]
    congr 1; funext x; cases x with
    | inl a =>
      simp only [pure_bind]
      rw [UCMonadBase.ucMapSum_inl]; simp
    | inr s' =>
      simp only [pure_bind]
      rw [UCMonadBase.ucMapSum_inr]; simp [Bisimulation.toFun]
      -- Need: R.right (choose (hsurj (R.left s'))) = R.right s'
      -- By injectivity: choose (hsurj (R.left s')) = s'
      have : Classical.choose (hsurj (R.left s')) = s' :=
        hinj (Classical.choose_spec (hsurj (R.left s')))
      rw [this]

/-- Strong bisimulation: a bisimulation where the left projection is bijective
    and both projections are coalgebra maps. This corresponds to a "representable"
    loose morphism — i.e., one that factors through a companion. -/
structure StrongBisimulation {T : Type → Type} [Monad T] {A : Type}
    (C₁ C₂ : TCoalg T A) extends Bisimulation C₁ C₂ where
  /-- Left projection is surjective -/
  left_surj : Function.Surjective left
  /-- Left projection is injective -/
  left_inj : Function.Injective left

/-- A strong bisimulation gives rise to a ProtMor. -/
noncomputable def strongBisim_to_protMor {T : Type → Type} [UCMonadBase T] {A : Type}
    {C₁ C₂ : TCoalg T A} (R : StrongBisimulation C₁ C₂) :
    let g := R.toBisimulation.toFun R.left_surj
    ProtMor (C₁.toProtObjWith C₁.State id) (C₂.toProtObjWith C₁.State g) :=
  bisim_to_protMor R.toBisimulation R.left_surj R.left_inj

/-- A function `g : C₁.State → C₂.State` that is a coalgebra map gives a
    strong bisimulation via the graph. -/
noncomputable def strongBisim_of_coalgMap {T : Type → Type} [Monad T]
    [LawfulMonad T] {A : Type}
    {C₁ C₂ : TCoalg T A} {g : C₁.State → C₂.State}
    (hg : IsCoalgMap C₁ C₂ g) : StrongBisimulation C₁ C₂ where
  witness := C₁
  left := id
  right := g
  left_coalg := ⟨by
    intro s; simp only [id]
    have : ∀ x : A ⊕ C₁.State, (match x with
      | Sum.inl a => pure (Sum.inl a) | Sum.inr s' => pure (Sum.inr s'))
      = (pure x : T (A ⊕ C₁.State)) := by intro x; cases x <;> rfl
    simp only [this, bind_pure]⟩
  right_coalg := hg
  left_surj := Function.surjective_id
  left_inj := Function.injective_id

end UCMonad
