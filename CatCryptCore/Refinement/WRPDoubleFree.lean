/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Refinement.WRPRelLift
public import CatCryptCore.Refinement.WRPDouble

/-!
# Interpretation of free programs acts on refinement squares

Programs `X → P.FreeM Y` over a container `P` are interpreted in a level of the double category
of refinement squares (`CatCrypt.Refinement.WRPDouble`) by a handler of `P`, through
`FreeM.liftM`. For an abstract level `L i` and a concrete level `L j`, handlers related by
refinement along a signature relation `S` interpret programs related pointwise by the
heterogeneous lift `HFreeRel S` to a square of `WRPDouble`, along vertical arrows whose return
relations are bounded by the input and output relations of the programs. The proof is
`WRPRelLift.liftM_refines` composed with `WRPDouble.sq_iff_refines`.

## Main results

* `sq_liftM`: related handlers send `HFreeRel`-related programs to a refinement square between
  their interpretations.

## Search words

double functor, interpretation, handler, free monad, container, signature relation, square,
refinement, wrp, parametricity, relational handler
-/

@[expose] public section

set_option autoImplicit false

open Std.WP Lean.Order

universe u v w w' t u₁ u₂

namespace CatCrypt.Refinement.WRPDoubleFree

open RefinementWP PFunctor CatCrypt.Refinement.WRPDouble
  CatCrypt.Refinement.WRPRelLift

variable {I : Type t} (L : I → Level.{u, v, w, w'})

/-- **Interpretation acts on squares.** Let `f` and `g` be vertical arrows from the abstract
level `i` to the concrete level `j` with the same concretization and exception map, the return
relation of `f` below the input relation `Rx` and that of `g` above the output relation `Ry`.
Handlers `hc` of `P` and `ha` of `Q` such that `hc a` refines `ha a'` at the direction relation for
`S`-related positions interpret programs `tc`, `ta` that are `HFreeRel S Ry`-related at
`Rx`-related inputs to a square with top `ta` interpreted by `ha` and bottom `tc` interpreted
by `hc`. -/
theorem sq_liftM {i j : I} {X Y X' Y' : Type v} (f : VHom L ⟨i, X⟩ ⟨j, X'⟩)
    (g : VHom L ⟨i, Y⟩ ⟨j, Y'⟩) (hγ : f.γ = g.γ) (heps : f.eps = g.eps)
    {Rx : X' → X → Prop} {Ry : Y' → Y → Prop}
    (hf : ∀ xc xa, f.R xc xa ⊑ CompleteLattice.ofProp (Rx xc xa))
    (hg : ∀ yc ya, CompleteLattice.ofProp (Ry yc ya) ⊑ g.R yc ya)
    {P : PFunctor.{u₁, v}} {Q : PFunctor.{u₂, v}} {S : SigRel P Q}
    {hc : (a : P.A) → (L j).m (P.B a)} {ha : (a' : Q.A) → (L i).m (Q.B a')}
    (hh : ∀ a a', S.pos a a' → Refines top f.γ f.eps (hc a) (ha a')
      (fun d d' => CompleteLattice.ofProp (S.dir a a' d d')))
    {tc : X' → P.FreeM Y'} {ta : X → Q.FreeM Y}
    (ht : ∀ xc xa, Rx xc xa → HFreeRel S Ry (tc xc) (ta xa)) :
    Sq L (.mk fun x => (ta x).liftM ha) f g (.mk fun x => (tc x).liftM hc) := by
  refine (sq_iff_refines L _ f g _).2 ⟨hγ, heps, fun xc xa => ?_⟩
  refine Refines.mono (hf xc xa) hg ?_
  exact Refines.of_pure fun hr => liftM_refines (hH := (L j).instHeyting)
    (hX := (L i).instExact) f.γ f.eps hh (ht xc xa hr)

end CatCrypt.Refinement.WRPDoubleFree
