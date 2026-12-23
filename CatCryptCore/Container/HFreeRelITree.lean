/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import PolyFun.ITree.Bisim.CrossSignature
public import PolyFun.ITree.Free
public import PolyFun.PFunctor.Free.CodeRel

/-!
# The heterogeneous lift of free monads as weak bisimulation of interaction trees

A free-monad program over a polynomial functor embeds in the interaction trees over the same
functor by `PFunctor.FreeM.toITree`, without silent steps. On the images of two programs over
two signatures, the cross-signature weak bisimulation `ITree.CrossSignatureWeakBisim` (the
relation up to tau of Silver et al., over the interaction trees of Xia et al.) is the inductive
heterogeneous lift `PFunctor.HFreeRel`: both relate leaves with related results and nodes with
related positions whose continuations are related at related directions.

## Main definitions

* `PFunctor.SigRel.toEventSignatureRel`: a signature relation as a relation of event signatures.

## Main results

* `ITree.CrossSignatureWeakBisim.pure_pure_iff`, `query_query_iff`, `not_pure_query`,
  `not_query_pure`: inversion of the weak bisimulation at observable heads.
* `PFunctor.hFreeRel_iff_crossSignatureWeakBisim_toITree`: the heterogeneous lift of two programs
  is the weak bisimulation of their interaction trees.

Search words: rutt, eutt, relation up to tau, interaction tree, free monad, heterogeneous
relational lift, signature relation, weak bisimulation, embedding.
-/

set_option autoImplicit false

@[expose] public section

universe u v u' v' w w'

namespace ITree.CrossSignatureWeakBisim

variable {E : PFunctor.{u, v}} {F : PFunctor.{u', v'}} {α : Type w} {β : Type w'}
  {eventRel : EventSignatureRel E F} {resultRel : α → β → Prop}

/-- Two `pure` trees are weakly bisimilar exactly when their results are related. -/
theorem pure_pure_iff {a : α} {b : β} :
    CrossSignatureWeakBisim eventRel resultRel (ITree.pure a) (ITree.pure b) ↔
      resultRel a b := by
  refine ⟨fun h => ?_, fun h => .pure h⟩
  obtain ⟨t', s', ht, hs, hm⟩ := h.dest
  obtain rfl := TauSteps.rigid_of_pure a (shape'_pure a) ht
  obtain rfl := TauSteps.rigid_of_pure b (shape'_pure b) hs
  cases hm with
  | pure x y hxy ht' hs' =>
    rw [shape'_pure] at ht' hs'
    cases ht'
    cases hs'
    exact hxy
  | query _ _ _ _ _ ht' _ _ => rw [shape'_pure] at ht'; cases ht'
  | tau _ _ ht' _ _ => rw [shape'_pure] at ht'; cases ht'

/-- A `pure` tree is not weakly bisimilar to a `query` tree. -/
theorem not_pure_query {a : α} {b : F.A} {l : F.B b → ITree F β} :
    ¬ CrossSignatureWeakBisim eventRel resultRel (ITree.pure a) (ITree.query b l) := by
  intro h
  obtain ⟨t', s', ht, hs, hm⟩ := h.dest
  obtain rfl := TauSteps.rigid_of_pure a (shape'_pure a) ht
  obtain rfl := TauSteps.rigid_of_query b l (shape'_query b l) hs
  cases hm with
  | pure _ _ _ _ hs' => rw [shape'_query] at hs'; cases hs'
  | query _ _ _ _ _ ht' _ _ => rw [shape'_pure] at ht'; cases ht'
  | tau _ _ ht' _ _ => rw [shape'_pure] at ht'; cases ht'

/-- A `query` tree is not weakly bisimilar to a `pure` tree. -/
theorem not_query_pure {a : E.A} {k : E.B a → ITree E α} {b : β} :
    ¬ CrossSignatureWeakBisim eventRel resultRel (ITree.query a k) (ITree.pure b) := by
  intro h
  obtain ⟨t', s', ht, hs, hm⟩ := h.dest
  obtain rfl := TauSteps.rigid_of_query a k (shape'_query a k) ht
  obtain rfl := TauSteps.rigid_of_pure b (shape'_pure b) hs
  cases hm with
  | pure _ _ _ ht' _ => rw [shape'_query] at ht'; cases ht'
  | query _ _ _ _ _ _ hs' _ => rw [shape'_pure] at hs'; cases hs'
  | tau _ _ ht' _ _ => rw [shape'_query] at ht'; cases ht'

/-- Two `query` trees are weakly bisimilar exactly when their events are related and their
continuations are weakly bisimilar at related replies. -/
theorem query_query_iff {a : E.A} {k : E.B a → ITree E α} {b : F.A} {l : F.B b → ITree F β} :
    CrossSignatureWeakBisim eventRel resultRel (ITree.query a k) (ITree.query b l) ↔
      ∃ hab : eventRel.event a b, ∀ x y, eventRel.reply a b hab x y →
        CrossSignatureWeakBisim eventRel resultRel (k x) (l y) := by
  refine ⟨fun h => ?_, fun ⟨hab, hc⟩ => .query a b hab k l hc⟩
  obtain ⟨t', s', ht, hs, hm⟩ := h.dest
  obtain rfl := TauSteps.rigid_of_query a k (shape'_query a k) ht
  obtain rfl := TauSteps.rigid_of_query b l (shape'_query b l) hs
  cases hm with
  | pure _ _ _ ht' _ => rw [shape'_query] at ht'; cases ht'
  | query a' b' hab ct cs ht' hs' hc =>
    rw [shape'_query] at ht' hs'
    cases ht'
    cases hs'
    exact ⟨hab, hc⟩
  | tau _ _ ht' _ _ => rw [shape'_query] at ht'; cases ht'

end ITree.CrossSignatureWeakBisim

namespace PFunctor

variable {P : PFunctor.{u, v}} {Q : PFunctor.{u', v'}} {α : Type w} {β : Type w'}

/-- A signature relation as a relation of event signatures: positions are the events and
directions are the replies. -/
def SigRel.toEventSignatureRel (S : SigRel P Q) : ITree.EventSignatureRel P Q where
  event := S.pos
  reply := fun a a' _ d d' => S.dir a a' d d'

variable {S : SigRel P Q} {R : α → β → Prop}

/-- The interaction tree of a leaf, stated at the constructor `FreeM.pure`. -/
private theorem toITree_pureCtor (a : α) :
    (FreeM.pure a : P.FreeM α).toITree = ITree.pure a :=
  FreeM.toITree_pure a

/-- The heterogeneous lift of two programs gives the weak bisimulation of their interaction
trees. -/
theorem HFreeRel.crossSignatureWeakBisim_toITree {x : P.FreeM α} {y : Q.FreeM β}
    (h : HFreeRel S R x y) :
    ITree.CrossSignatureWeakBisim S.toEventSignatureRel R x.toITree y.toITree := by
  induction h with
  | pure h =>
    rw [toITree_pureCtor, toITree_pureCtor]
    exact ITree.CrossSignatureWeakBisim.pure_pure_iff.mpr h
  | liftBind hpos _ ih =>
    rw [FreeM.toITree_liftBind, FreeM.toITree_liftBind]
    exact ITree.CrossSignatureWeakBisim.query_query_iff.mpr ⟨hpos, ih⟩

/-- The weak bisimulation of the interaction trees of two programs gives their heterogeneous
lift. -/
theorem HFreeRel.of_crossSignatureWeakBisim_toITree {x : P.FreeM α} {y : Q.FreeM β}
    (h : ITree.CrossSignatureWeakBisim S.toEventSignatureRel R x.toITree y.toITree) :
    HFreeRel S R x y := by
  induction x generalizing y with
  | pure a =>
    rw [FreeM.toITree_pure] at h
    cases y with
    | pure b =>
      rw [toITree_pureCtor] at h
      exact .pure (ITree.CrossSignatureWeakBisim.pure_pure_iff.mp h)
    | liftBind a' k' =>
      rw [FreeM.toITree_liftBind] at h
      exact (ITree.CrossSignatureWeakBisim.not_pure_query h).elim
  | lift_bind a k ih =>
    change ITree.CrossSignatureWeakBisim _ R (FreeM.liftBind a k).toITree y.toITree at h
    change HFreeRel S R (FreeM.liftBind a k) y
    cases y with
    | pure b =>
      rw [FreeM.toITree_liftBind, toITree_pureCtor] at h
      exact (ITree.CrossSignatureWeakBisim.not_query_pure h).elim
    | liftBind a' k' =>
      rw [FreeM.toITree_liftBind, FreeM.toITree_liftBind] at h
      obtain ⟨hpos, hk⟩ := ITree.CrossSignatureWeakBisim.query_query_iff.mp h
      exact .liftBind hpos fun d d' hd => ih d (hk d d' hd)

/-- **The heterogeneous lift of two free-monad programs is the cross-signature weak bisimulation
of their interaction trees**, at the same signature and leaf relations. -/
theorem hFreeRel_iff_crossSignatureWeakBisim_toITree {x : P.FreeM α} {y : Q.FreeM β} :
    HFreeRel S R x y ↔
      ITree.CrossSignatureWeakBisim S.toEventSignatureRel R x.toITree y.toITree :=
  ⟨HFreeRel.crossSignatureWeakBisim_toITree, HFreeRel.of_crossSignatureWeakBisim_toITree⟩

end PFunctor

end
