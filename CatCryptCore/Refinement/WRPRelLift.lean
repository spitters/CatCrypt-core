/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import PolyFun.PFunctor.Free.QuotientRel
public import RefinementWP.Step

/-!
# Refinement as a relational lifting of monads

Refinement of an abstract program by a concrete program, at a concretization `γ` and an exception
map `eps`, under the trivial precondition and at the return relation of a relation of results
embedded as assertions, is a relational lifting `PFunctor.RelLift mc ma` of the concrete
monad `mc` and the abstract monad `ma` when the weakest precondition of `ma` is exact. Its `pure`
rule uses exactness at `pure`; its bind rule is `RefinementWP.Refines.seq`.

Related handlers then interpret programs related by the heterogeneous lift `HFreeRel S R` of
free monads over two containers to a refinement at the return relation of `R`
(`liftM_refines`), an instance of `HFreeRel.liftM_rel`. The concrete program is the first
argument of the lifting, as in `Refines`.

## Main definitions

* `Refines.relLift`: refinement under `⊤` at the return relation `ofProp ∘ R`, as a relational
  lifting.

## Main results

* `refines_pure_pure`: `pure` refines `pure` at related values.
* `liftM_refines`: handlers related by refinement along a signature relation interpret
  `HFreeRel`-related programs to a refinement.

## Search words

relational lifting, refinement, weakest refinement precondition, wrp, free monad, container,
handler, interpretation, parametricity, signature relation, relational handler
-/

@[expose] public section

set_option autoImplicit false

open Std.WP Lean.Order

universe u v w w' u₁ u₂

namespace CatCrypt.Refinement.WRPRelLift

open RefinementWP PFunctor

variable {mc ma : Type v → Type u} [Monad mc] [Monad ma] {CPred APred : Type w}
  {CE AE : Type w'} [Assertion CPred] [Assertion APred] [Assertion CE] [Assertion AE]
  [WPMonad mc CPred CE] [WPMonad ma APred AE]

/-- `pure a` refines `pure b` under `⊤` at the return relation `ofProp ∘ R` when `R a b` holds
and the abstract weakest precondition is exact. -/
theorem refines_pure_pure [Heyting CPred] [WPMonadExact ma] (γ : Concretization CPred APred)
    (eps : AE → CE) {α β : Type v} {R : α → β → Prop} {a : α} {b : β} (hab : R a b) :
    Refines top γ eps (pure a : mc α) (pure b : ma β)
      (fun x y => CompleteLattice.ofProp (R x y)) := by
  refine refines_top_iff.2 fun Qa Ea => ?_
  rw [WPMonadExact.wp_pure_eq]
  refine PartialOrder.rel_trans ?_ (WPMonad.pure_le_wp_pure a _ _)
  exact le_iSup_of_le b (le_meet _ _ _ (CompleteLattice.le_ofProp _ _ hab) PartialOrder.rel_refl)

/-- **Refinement as a relational lifting.** For a concretization `γ` and an exception map `eps`,
the computations `c : mc α` and `a : ma β` are related along `R : α → β → Prop` when `c`
refines `a` under `⊤` at the return relation `ofProp ∘ R`. -/
def Refines.relLift [Heyting CPred] [WPMonadExact ma] (γ : Concretization CPred APred)
    (eps : AE → CE) : RelLift mc ma where
  rel R c a := Refines top γ eps c a (fun x y => CompleteLattice.ofProp (R x y))
  rel_pure hab := refines_pure_pure γ eps hab
  rel_bind hc hk := Refines.seq _ hc fun cv av => Refines.of_pure fun h => hk cv av h

/-- **Interpretation by related handlers is a refinement.** Handlers `h` of `P` in `mc` and `h'`
of `Q` in `ma` such that `h a` refines `h' a'` at the direction relation for `S`-related
positions interpret `HFreeRel S R`-related programs to a refinement at `R`. -/
theorem liftM_refines [hH : Heyting CPred] [hX : WPMonadExact ma] (γ : Concretization CPred APred)
    (eps : AE → CE) {P : PFunctor.{u₁, v}} {Q : PFunctor.{u₂, v}} {S : SigRel P Q}
    {h : (a : P.A) → mc (P.B a)} {h' : (a' : Q.A) → ma (Q.B a')}
    (hh : ∀ a a', S.pos a a' →
      Refines top γ eps (h a) (h' a') (fun d d' => CompleteLattice.ofProp (S.dir a a' d d')))
    {α β : Type v} {R : α → β → Prop} {x : P.FreeM α} {y : Q.FreeM β}
    (hxy : HFreeRel S R x y) :
    Refines top γ eps (x.liftM h) (y.liftM h') (fun c a => CompleteLattice.ofProp (R c a)) :=
  HFreeRel.liftM_rel (Refines.relLift γ eps) hh hxy

end CatCrypt.Refinement.WRPRelLift
