/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import PolyFun.PFunctor.Free.QuotientRel

/-!
# The state transformer of relational liftings and related handlers

A relational lifting `PFunctor.RelLift m m'` of two monads sends a relation of results to a
relation of computations, with a rule for `pure` and a rule for `bind`. This module gives the
lifting of `Id`, the image of a lifting under the state transformer, and the relation of two
handlers along a signature relation, which is the hypothesis of `PFunctor.HFreeRel.liftM_rel`.

## Main definitions

* `PFunctor.RelLift.id`: the relational lifting of `Id` by the relation itself.
* `PFunctor.RelLift.stateT`: the state transformer of a relational lifting along a relation of
  states.
* `PFunctor.RelLift.HandlerRel`: handlers related along a signature relation by a lifting.

References: Xia et al., *Interaction trees*, POPL 2020 (interpretation of state events into the
state transformer; related handlers in the interpretation theorem).

Search words: relational lifting, relator, state monad transformer, related handlers,
interpretation, signature relation.
-/

set_option autoImplicit false

@[expose] public section

universe u v u' v' x x'

namespace PFunctor

namespace RelLift

variable {m : Type v → Type x} {m' : Type v' → Type x'} [Monad m] [Monad m']

/-- The relational lifting of `Id` by the relation itself. -/
def id : RelLift (Id : Type v → Type v) (Id : Type v' → Type v') where
  rel R a b := R a b
  rel_pure h := h
  rel_bind hc hf := hf _ _ hc

/-- **The state transformer of relational liftings.** Along a relation `R` of states, two
state-passing computations are related when, from related states, their runs are related by the
lifting of: related results and related final states. -/
def stateT (L : RelLift m m') {S₁ : Type v} {S₂ : Type v'} (R : S₁ → S₂ → Prop) :
    RelLift (StateT S₁ m) (StateT S₂ m') where
  rel {α β} Rv c c' := ∀ s₁ s₂, R s₁ s₂ →
    L.rel (fun (p : α × S₁) (q : β × S₂) => Rv p.1 q.1 ∧ R p.2 q.2) (c s₁) (c' s₂)
  rel_pure hab := fun _ _ h => L.rel_pure ⟨hab, h⟩
  rel_bind hc hf := fun s₁ s₂ h =>
    L.rel_bind (hc s₁ s₂ h) fun p q hpq => hf p.1 q.1 hpq.1 p.2 q.2 hpq.2

/-- Handlers of `P` in `m` and of `Q` in `m'` related along the signature relation `S` by the
lifting `L`: positions related by `S` are sent to computations related by the lifting of the
direction relation. -/
def HandlerRel {P : PFunctor.{u, v}} {Q : PFunctor.{u', v'}} (L : RelLift m m') (S : SigRel P Q)
    (h : (a : P.A) → m (P.B a)) (h' : (a' : Q.A) → m' (Q.B a')) : Prop :=
  ∀ a a', S.pos a a' → L.rel (S.dir a a') (h a) (h' a')

end RelLift

end PFunctor

end
