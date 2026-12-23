/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Container.HFreeRelITree
public import CatCryptCore.Container.RelLiftStateT

/-!
# Signature relations and relations of event signatures

The signature relation `PFunctor.SigRel` is a relation of positions and a relation of directions
at two positions, the pair `(REv, RAns)` of the relation `rutt` of interaction trees. The
relation of event signatures `ITree.EventSignatureRel` has a reply relation that depends on a
witness of the event relation. Every relation of event signatures is the image of a signature
relation under `SigRel.toEventSignatureRel`, with section `SigRel.ofEventSignatureRel`, and the
heterogeneous lift `PFunctor.HFreeRel` along the section is the cross-signature weak bisimulation
of the interaction trees.

## Main definitions

* `PFunctor.SigRel.Hom`: a map of signature relations, positions forward and directions backward.
* `PFunctor.SigRel.ofEventSignatureRel`: a relation of event signatures as a signature relation.

## Main results

* `PFunctor.HFreeRel.mono_sigRel`: the heterogeneous lift is monotone along maps.
* `PFunctor.SigRel.toEventSignatureRel_ofEventSignatureRel`: the section equation.
* `PFunctor.hFreeRel_ofEventSignatureRel_iff`: the lift along a relation of event signatures is
  the weak bisimulation of the interaction trees.
* `PFunctor.RelLift.handlerRel_ofEventSignatureRel_iff`: related handlers along a relation of
  event signatures, in terms of the replies at each witness.
* `PFunctor.RelLift.HandlerRel.liftM_of_crossSignatureWeakBisim`: related handlers interpret
  weakly bisimilar finite trees to related computations.

References: Xia et al., *Interaction trees*, POPL 2020 (`eutt`, the interpretation theorem);
the relation `rutt` of the InteractionTrees library (`Eq/Rutt.v`).

Search words: rutt, eutt, signature relation, event signature relation, monotone, related
handlers, interpretation, weak bisimulation, free monad.
-/

set_option autoImplicit false

@[expose] public section

universe u v u' v' w w' x x'

/-! ## Maps of signature relations -/

namespace PFunctor

variable {P : PFunctor.{u, v}} {Q : PFunctor.{u', v'}} {α : Type w} {β : Type w'}

/-- A map of signature relations: positions map forward, and directions map backward at positions
related by the source. The orientation of `ITree.EventSignatureRel.Hom`. -/
structure SigRel.Hom (S T : SigRel P Q) : Prop where
  /-- Positions related by the source are related by the target. -/
  pos : ∀ {a b}, S.pos a b → T.pos a b
  /-- At positions related by the source, directions related by the target are related by the
  source. -/
  dir : ∀ {a b}, S.pos a b → ∀ {d e}, T.dir a b d e → S.dir a b d e

/-- The heterogeneous lift is monotone along maps of signature relations. -/
theorem HFreeRel.mono_sigRel {S T : SigRel P Q} (h : S.Hom T) {R : α → β → Prop}
    {x : P.FreeM α} {y : Q.FreeM β} (hxy : HFreeRel S R x y) : HFreeRel T R x y := by
  induction hxy with
  | pure hab => exact .pure hab
  | liftBind hpos _ ih => exact .liftBind (h.pos hpos) fun d e hd => ih d e (h.dir hpos hd)

/-- A map of signature relations is a map of the relations of event signatures. -/
theorem SigRel.hom_iff_toEventSignatureRel {S T : SigRel P Q} :
    S.Hom T ↔ ITree.EventSignatureRel.Hom S.toEventSignatureRel T.toEventSignatureRel := by
  constructor
  · intro h
    exact ⟨h.pos, fun hab _ _ hd => h.dir hab hd⟩
  · intro h
    exact ⟨h.event, fun hab _ _ hd => h.reply hab hd⟩

/-! ## Relations of event signatures as signature relations -/

/-- A relation of event signatures as a signature relation: events are the positions, and two
directions are related when the replies are related at every witness of the event relation. -/
def SigRel.ofEventSignatureRel (r : ITree.EventSignatureRel P Q) : SigRel P Q where
  pos := r.event
  dir := fun a b d e => ∀ h, r.reply a b h d e

/-- **Every relation of event signatures is the image of a signature relation.** -/
theorem SigRel.toEventSignatureRel_ofEventSignatureRel (r : ITree.EventSignatureRel P Q) :
    (SigRel.ofEventSignatureRel r).toEventSignatureRel = r := by
  obtain ⟨ev, rp⟩ := r
  have h : (fun a b (_ : ev a b) d e => ∀ h', rp a b h' d e) = rp := by
    funext a b h d e
    grind
  exact congrArg (ITree.EventSignatureRel.mk ev) h

/-- A signature relation maps to its round trip through the relations of event signatures. -/
theorem SigRel.hom_ofEventSignatureRel_toEventSignatureRel (S : SigRel P Q) :
    S.Hom (SigRel.ofEventSignatureRel S.toEventSignatureRel) :=
  ⟨fun h => h, fun h _ _ hd => hd h⟩

/-- The round trip of a signature relation through the relations of event signatures maps to
it. -/
theorem SigRel.ofEventSignatureRel_toEventSignatureRel_hom (S : SigRel P Q) :
    (SigRel.ofEventSignatureRel S.toEventSignatureRel).Hom S :=
  ⟨fun h => h, fun _ _ _ hd _ => hd⟩

/-- The heterogeneous lift does not see the directions at unrelated positions: it is the same at
a signature relation and at its round trip through the relations of event signatures. -/
theorem hFreeRel_ofEventSignatureRel_toEventSignatureRel_iff {S : SigRel P Q} {R : α → β → Prop}
    {x : P.FreeM α} {y : Q.FreeM β} :
    HFreeRel (SigRel.ofEventSignatureRel S.toEventSignatureRel) R x y ↔ HFreeRel S R x y :=
  ⟨HFreeRel.mono_sigRel S.ofEventSignatureRel_toEventSignatureRel_hom,
    HFreeRel.mono_sigRel S.hom_ofEventSignatureRel_toEventSignatureRel⟩

/-- **The heterogeneous lift along a relation of event signatures is the weak bisimulation of the
interaction trees** at that relation. -/
theorem hFreeRel_ofEventSignatureRel_iff {r : ITree.EventSignatureRel P Q} {R : α → β → Prop}
    {x : P.FreeM α} {y : Q.FreeM β} :
    HFreeRel (SigRel.ofEventSignatureRel r) R x y ↔
      ITree.CrossSignatureWeakBisim r R x.toITree y.toITree := by
  rw [hFreeRel_iff_crossSignatureWeakBisim_toITree, SigRel.toEventSignatureRel_ofEventSignatureRel]

/-- The identity relation of event signatures is an identity signature relation. -/
theorem SigRel.ofEventSignatureRel_eq_isId (E : PFunctor.{u, v}) :
    (SigRel.ofEventSignatureRel (ITree.EventSignatureRel.eq E)).IsId where
  pos_iff _ _ := Iff.rfl
  dir_iff a d d' := by
    simp [SigRel.ofEventSignatureRel, ITree.EventSignatureRel.eq]

end PFunctor
/-! ## Related handlers along a relation of event signatures -/

namespace PFunctor

namespace RelLift

variable {m : Type v → Type x} {m' : Type v' → Type x'} [Monad m] [Monad m']

/-- **Interpretation of weakly bisimilar finite trees** by handlers related along a relation of
event signatures (the interpretation theorem of `eutt` and `rutt` at finite trees). -/
theorem HandlerRel.liftM_of_crossSignatureWeakBisim {P : PFunctor.{u, v}}
    {Q : PFunctor.{u', v'}} {L : RelLift m m'} {r : ITree.EventSignatureRel P Q}
    {h : (a : P.A) → m (P.B a)} {h' : (a' : Q.A) → m' (Q.B a')}
    (hh : L.HandlerRel (SigRel.ofEventSignatureRel r) h h')
    {α : Type v} {β : Type v'} {R : α → β → Prop} {x : P.FreeM α} {y : Q.FreeM β}
    (hxy : ITree.CrossSignatureWeakBisim r R x.toITree y.toITree) :
    L.rel R (x.liftM h) (y.liftM h') :=
  HFreeRel.liftM_rel L hh (hFreeRel_ofEventSignatureRel_iff.2 hxy)

/-- **Handlers related along a relation of event signatures**: the relation at
`SigRel.ofEventSignatureRel` is the relation of the replies at each witness of the event
relation. -/
theorem handlerRel_ofEventSignatureRel_iff {P : PFunctor.{u, v}} {Q : PFunctor.{u', v'}}
    {L : RelLift m m'} {r : ITree.EventSignatureRel P Q}
    {h : (a : P.A) → m (P.B a)} {h' : (a' : Q.A) → m' (Q.B a')} :
    L.HandlerRel (SigRel.ofEventSignatureRel r) h h' ↔
      ∀ a b (hab : r.event a b), L.rel (r.reply a b hab) (h a) (h' b) := by
  have key : ∀ a b (hab : r.event a b),
      (SigRel.ofEventSignatureRel r).dir a b = r.reply a b hab := by
    intro a b hab
    funext d e
    grind [SigRel.ofEventSignatureRel]
  constructor
  · intro H a b hab
    have hr := H a b hab
    rw [key a b hab] at hr
    exact hr
  · intro H a b hab
    rw [key a b hab]
    exact H a b hab
end RelLift

end PFunctor

end
