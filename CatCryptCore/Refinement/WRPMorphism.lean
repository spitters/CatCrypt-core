/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Refinement.RRelWRPXDijkstra
public import CatCryptCore.Category.XCategoricalModelExt
public import RefinementWP.Leaf
public import Mathlib.Tactic.ApplyWith

/-!
# Refinement by the image under a monad morphism as arms of `wrp_leaf`

A monad morphism `h : m → n` pulls the weakest preconditions of `n` back to `m`, and at the
pulled-back structure a program `c` and its image `h c` refine each other along the identity at
the equality relation (`refines_pullback_image_wpMonad`, `refines_image_pullback_wpMonad`). This
module adds the arm of `wrp_leaf` at the goals of these two shapes. The morphism and the laws of
the observation of `n` are read off the `WPMonad` instances of the goal, which are those that
`XCoreWP.toWPMonadOfLe` builds for the observation of `n` and its pull-back. The proof
`IsMonadMorphism m n h` is a registered instance of `MonadMorphism` or a hypothesis.

## Main definitions

* `MonadMorphism m n h`: a registered monad morphism, with instances at the identity, at
  composites and at `idToStateM`.

## Main results

* The `wrp_leaf` arm at the refinement of a program by its image under a monad morphism, and of
  the image by the program.

The examples restate `refines_idToStateM` and apply the arm at a composite morphism and at a
morphism given as a hypothesis.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Refinement.WRPMorphism

open CatCrypt.XDijkstra CatCrypt.Refinement.WRP

universe x y y' z

/-- A registered monad morphism: instance search finds the proof that `h` preserves `pure` and
`bind`. -/
class MonadMorphism (m : Type x → Type y) (n : Type x → Type z) [Monad m] [Monad n]
    (h : {α : Type x} → m α → n α) : Prop where
  /-- `h` is a monad morphism. -/
  isMonadMorphism : IsMonadMorphism m n @h

/-- The identity family is a registered monad morphism. -/
instance MonadMorphism.id (m : Type x → Type y) [Monad m] : MonadMorphism m m (fun c => c) :=
  ⟨IsMonadMorphism.id m⟩

/-- The composite of two registered monad morphisms is registered. -/
instance MonadMorphism.comp {l : Type x → Type y'} {m : Type x → Type y} {n : Type x → Type z}
    [Monad l] [Monad m] [Monad n] {k : {α : Type x} → l α → m α}
    {h : {α : Type x} → m α → n α} [hk : MonadMorphism l m @k] [hh : MonadMorphism m n @h] :
    MonadMorphism l n (fun c => h (k c)) :=
  ⟨hk.isMonadMorphism.comp hh.isMonadMorphism⟩

/-- The embedding `Id → StateM σ` by `pure` is a registered monad morphism. -/
instance MonadMorphism.idToStateM (σ : Type) : MonadMorphism Id (StateM σ) (@idToStateM σ) :=
  ⟨isMonadMorphism_idToStateM σ⟩

end CatCrypt.Refinement.WRPMorphism

/-- The arm of `wrp_leaf` at a refinement of a program by its image under a monad morphism, or
of the image by the program, at the `WPMonad` structure pulled back along the morphism. The
proof that the family is a monad morphism is a registered instance of `MonadMorphism` or a
hypothesis. -/
macro_rules
  | `(tactic| wrp_leaf) =>
    `(tactic| first
        | ((with_reducible
              apply -synthAssignedInstances CatCrypt.Refinement.WRP.refines_pullback_image_wpMonad)
           <;> first
             | exact CatCrypt.Refinement.WRPMorphism.MonadMorphism.isMonadMorphism
             | assumption)
        | ((with_reducible
              apply -synthAssignedInstances CatCrypt.Refinement.WRP.refines_image_pullback_wpMonad)
           <;> first
             | exact CatCrypt.Refinement.WRPMorphism.MonadMorphism.isMonadMorphism
             | assumption))

namespace CatCrypt.Refinement.WRPMorphism.Example

open RefinementWP Lean.Order Std.WP CatCrypt.XDijkstra CatCrypt.StdWPBridge
  CatCrypt.Refinement.WRP

/-- The order `≤ := ⊑` on the empty exception postcondition. -/
local instance : LE EStack⟨⟩ := relLE EStack⟨⟩

local instance : LERelCompat EStack⟨⟩ := relLE_compat EStack⟨⟩

/-- `refines_idToStateM`, proved by `wrp_leaf`. -/
example (σ α : Type) (P : σ → Prop) (c : Id α) :
    letI : XCoreWP (StateM σ) (σ → Prop) EStack⟨⟩ Unit := XCoreWP.ofWPMonad (StateM σ)
    letI instN := XCoreWP.toWPMonadOfLe (StateM σ) lowerLaws_ofWPMonad
    letI instM := @XCoreWP.toWPMonadOfLe Id (σ → Prop) EStack⟨⟩ Unit _ _ _ _ _ _ _ _
      (XCoreWP.pullback (@idToStateM σ))
      (lowerLaws_pullback (@idToStateM σ) (isMonadMorphism_idToStateM σ)
        (@lowerLaws_ofWPMonad (StateM σ) (σ → Prop) EStack⟨⟩ _ _ _ _ _ _ _ StateT.instWPMonad))
    @Refines (Id α) (StateM σ α) α α (σ → Prop) (σ → Prop) EStack⟨⟩ EStack⟨⟩ _ _ _ _
      (instM.toWP α) (instN.toWP α)
      P Concretization.id (fun e => e) c (idToStateM σ c) (eqRel (CPred := σ → Prop)) := by
  wrp_leaf

/-- The composite of the identity morphism of `Id` and `idToStateM`: the image refines the
program, by `wrp_leaf`. -/
example (σ α : Type) (P : σ → Prop) (c : Id α) :
    letI : XCoreWP (StateM σ) (σ → Prop) EStack⟨⟩ Unit := XCoreWP.ofWPMonad (StateM σ)
    letI instN := XCoreWP.toWPMonadOfLe (StateM σ) lowerLaws_ofWPMonad
    letI instM := @XCoreWP.toWPMonadOfLe Id (σ → Prop) EStack⟨⟩ Unit _ _ _ _ _ _ _ _
      (XCoreWP.pullback (fun c => idToStateM σ ((fun c => c) c)))
      (lowerLaws_pullback _ ((IsMonadMorphism.id Id).comp (isMonadMorphism_idToStateM σ))
        (@lowerLaws_ofWPMonad (StateM σ) (σ → Prop) EStack⟨⟩ _ _ _ _ _ _ _ StateT.instWPMonad))
    @Refines (StateM σ α) (Id α) α α (σ → Prop) (σ → Prop) EStack⟨⟩ EStack⟨⟩ _ _ _ _
      (instN.toWP α) (instM.toWP α)
      P Concretization.id (fun e => e) (idToStateM σ c) c (eqRel (CPred := σ → Prop)) := by
  wrp_leaf

/-- At a monad morphism given as a hypothesis, the program refines its image, by `wrp_leaf`. -/
example {σ : Type} {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m]
    [WPMonad n (σ → Prop) EStack⟨⟩] (h : {α : Type} → m α → n α)
    (hh : IsMonadMorphism m n @h) {α : Type} (P : σ → Prop) (c : m α) :
    letI : XCoreWP n (σ → Prop) EStack⟨⟩ Unit := XCoreWP.ofWPMonad n
    letI instM := @XCoreWP.toWPMonadOfLe m (σ → Prop) EStack⟨⟩ Unit _ _ _ _ _ _ _ _
      (XCoreWP.pullback @h) (lowerLaws_pullback @h hh lowerLaws_ofWPMonad)
    letI instN := XCoreWP.toWPMonadOfLe n lowerLaws_ofWPMonad
    @Refines (m α) (n α) α α (σ → Prop) (σ → Prop) EStack⟨⟩ EStack⟨⟩ _ _ _ _
      (instM.toWP α) (instN.toWP α)
      P Concretization.id (fun e => e) c (h c) (eqRel (CPred := σ → Prop)) := by
  wrp_leaf

end CatCrypt.Refinement.WRPMorphism.Example

end
