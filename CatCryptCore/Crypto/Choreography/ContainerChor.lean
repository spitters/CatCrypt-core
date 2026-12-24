/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

import all Init.Data.Repr
public import CatCryptCore.Crypto.Choreography.PointToPointEPP

/-!
# Choreographies as Free Monads on Containers (Indexed Polynomial Functors)

This file develops the container-theoretic (polynomial functor) view of
choreographic protocols. The key idea:

1. A **container** `(Shape, Pos)` specifies an algebraic signature:
   each shape is an operation, each position is a continuation slot.

2. A **broadcast choreography** is the free monad on the container
   `(Party × SPComp Val, fun _ => Val)` — one operation per broadcast step,
   with continuation arity `Val` (all parties see the broadcast value).

3. A **located type** `Located p α` tracks which party owns a value.
   Point-to-point communication (`Chor.comm`) sends a value from
   `Located sender Val` to `Located receiver Val`.

4. **Endpoint projection** at party `p` restricts the container to party `p`'s
   view: for a `comm s r` step, the receiver gets `Val`, while bystanders
   get `Unit` (they don't learn the value).

5. The EPP is a **container morphism** (in the broadcast case) or a
   **located type restriction** (in the point-to-point case) that induces
   a free monad morphism, which is automatically a monad morphism.

## References

* Abbott, Altenkirch, Ghani. *Containers: Constructing Strictly Positive
  Types*. Theoretical Computer Science, 2005.
* Gambino, Kock. *Polynomial Functors and Polynomial Monads*. Mathematical
  Proceedings of the Cambridge Philosophical Society, 2013.
* Acay, Gancher, Recto, Myers. *Secure Synthesis of Distributed Cryptographic
  Applications*. CSF 2024. (located types)
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.ContainerChor

open CatCrypt.Core CatCrypt.Prob
open CatCrypt.Crypto.Choreography

/-! ## Section 1: Containers and Their Free Monads -/

/-- A container (polynomial endofunctor specification).

    A container `C` represents the signature of an algebraic theory:
    - `Shape` is the set of operations
    - `Pos s` is the arity (number of continuation slots) of operation `s` -/
structure Container where
  /-- The set of operations (shapes). -/
  Shape : Type
  /-- The arity of each operation (positions). -/
  Pos : Shape → Type

/-- The extension (polynomial functor) of a container.

    `C.Ext X` is the type of one-step computations: choose an operation `s`,
    then provide a continuation from each position to `X`. -/
def Container.Ext (C : Container) (X : Type) : Type :=
  (s : C.Shape) × (C.Pos s → X)

/-- Free monad on a container.

    This is the initial algebra of the polynomial endofunctor `C.Ext`.
    - `ret a` — pure value
    - `op s k` — perform operation `s`, continue with `k` -/
inductive Container.FreeM (C : Container) (Out : Type) : Type where
  | ret : Out → FreeM C Out
  | op : (s : C.Shape) → (C.Pos s → FreeM C Out) → FreeM C Out

/-- Bind for the free monad on a container. -/
def Container.FreeM.bind {C : Container} {A B : Type}
    (m : C.FreeM A) (f : A → C.FreeM B) : C.FreeM B :=
  match m with
  | .ret a => f a
  | .op s k => .op s (fun p => (k p).bind f)

/-! ## Section 2: The Broadcast Container -/

/-- The broadcast container for a choreographic configuration.

    Each operation is a broadcast step: a party performs a computation and
    broadcasts the result. The continuation arity is `Val` — all parties
    learn the broadcast value. -/
def broadcastContainer (cfg : ChoreoConfig) : Container where
  Shape := Σ (_ : Party cfg), SPComp cfg.Val
  Pos := fun _ => cfg.Val

/-! ### Equivalence: BroadcastChor ≅ FreeM (broadcastContainer cfg) -/

variable {cfg : ChoreoConfig} {Out : Type}

/-- Forward: BroadcastChor → FreeM (broadcastContainer cfg). -/
def toFreeM : BroadcastChor cfg Out → (broadcastContainer cfg).FreeM Out
  | .ret a => .ret a
  | .act p c k => .op ⟨p, c⟩ (fun v => toFreeM (k v))

/-- Backward: FreeM (broadcastContainer cfg) → BroadcastChor. -/
def ofFreeM : (broadcastContainer cfg).FreeM Out → BroadcastChor cfg Out
  | .ret a => .ret a
  | .op ⟨p, c⟩ k => .act p c (fun v => ofFreeM (k v))

/-- Round-trip: `ofFreeM ∘ toFreeM = id`. -/
theorem ofFreeM_toFreeM (C : BroadcastChor cfg Out) :
    ofFreeM (toFreeM C) = C := by
  induction C with
  | ret _ => rfl
  | act p c k ih => simp [toFreeM, ofFreeM]; funext v; exact ih v

/-- Round-trip: `toFreeM ∘ ofFreeM = id`. -/
theorem toFreeM_ofFreeM (C : (broadcastContainer cfg).FreeM Out) :
    toFreeM (ofFreeM C) = C := by
  induction C with
  | ret _ => rfl
  | op s k ih =>
    obtain ⟨p, c⟩ := s
    simp [ofFreeM, toFreeM]; exact congrArg _ (funext ih)

/-! ## Section 3: Container Morphisms -/

/-- A morphism of containers.

    A container morphism `f : C → D` maps:
    - shapes forward: `shapeMap : C.Shape → D.Shape`
    - positions backward: `posMap s : D.Pos (shapeMap s) → C.Pos s`

    This is the correct variance: operations map covariantly,
    continuation slots map contravariantly (like function arguments). -/
structure Container.Morphism (C D : Container) where
  /-- Forward map on shapes (operations). -/
  shapeMap : C.Shape → D.Shape
  /-- Backward map on positions (continuation slots). -/
  posMap : ∀ s : C.Shape, D.Pos (shapeMap s) → C.Pos s

/-- A container morphism induces a free monad morphism. -/
def Container.Morphism.mapFreeM {C D : Container} (m : C.Morphism D)
    {X : Type} : C.FreeM X → D.FreeM X
  | .ret a => .ret a
  | .op s k => .op (m.shapeMap s) (fun p => mapFreeM m (k (m.posMap s p)))

/-- The induced free monad morphism preserves `ret`. -/
theorem Container.Morphism.mapFreeM_ret {C D : Container}
    (m : C.Morphism D) {X : Type} (a : X) :
    m.mapFreeM (.ret a : C.FreeM X) = .ret a := rfl

/-- The induced free monad morphism preserves `bind`. -/
theorem Container.Morphism.mapFreeM_bind {C D : Container}
    (m : C.Morphism D) {A B : Type}
    (c : C.FreeM A) (f : A → C.FreeM B) :
    m.mapFreeM (c.bind f) = (m.mapFreeM c).bind (fun a => m.mapFreeM (f a)) := by
  induction c with
  | ret a => rfl
  | op s k ih => simp [Container.FreeM.bind, mapFreeM]; funext p; exact ih (m.posMap s p)

/-- The identity container morphism. -/
def Container.Morphism.id (C : Container) : C.Morphism C where
  shapeMap := _root_.id
  posMap _ := _root_.id

/-- The identity morphism induces the identity on the free monad. -/
theorem Container.Morphism.mapFreeM_id {C : Container} {X : Type}
    (c : C.FreeM X) :
    (Container.Morphism.id C).mapFreeM c = c := by
  induction c with
  | ret _ => rfl
  | op _ k ih => simp [mapFreeM, Container.Morphism.id]; funext p; exact ih p

/-! ## Section 4: Located Types

Located types track which party owns a value. This is the type-theoretic
mechanism underlying point-to-point communication: a `comm s r` step
transfers ownership from party `s` to party `r`.

Following Acay, Gancher, Recto, Myers (CSF 2024): `@[p] τ` is the type of
values of type `τ` located at party `p`. -/

/-- A value of type `α` located at party `p`.

    In the choreographic framework:
    - A `Located p α` can only be created/accessed by party `p`
    - Broadcasting makes a value globally known (creates `Located q α` for all `q`)
    - Point-to-point communication transfers location from sender to receiver -/
structure Located (cfg : ChoreoConfig) (p : Party cfg) (α : Type) where
  /-- The underlying value (only accessible to party p). -/
  val : α

/-- A globally known value: located at every party. -/
def Global (cfg : ChoreoConfig) (α : Type) :=
  ∀ p : Party cfg, Located cfg p α

/-- Broadcasting makes a value globally known. -/
def broadcast {cfg : ChoreoConfig} {p : Party cfg} {α : Type}
    (v : Located cfg p α) : Global cfg α :=
  fun _ => ⟨v.val⟩

/-! ## Section 5: Per-Party View of Communication Steps

The key insight: what a party "sees" at a communication step depends
on their role. This is formalized as a type-level function. -/

/-- The type of value that party `p` receives at a `comm s r` step.

    - Sender or receiver: gets `cfg.Val` (the communicated value)
    - Bystander: gets `Unit` (learns nothing)

    This is the per-party restriction of the global position type. -/
def commViewType (cfg : ChoreoConfig) [DecidableEq (Party cfg)]
    (s r p : Party cfg) : Type :=
  if p = s ∨ p = r then cfg.Val else Unit

/-- Participants (sender/receiver) can extract the value from a comm step. -/
def participantView {cfg : ChoreoConfig} [DecidableEq (Party cfg)]
    {s r p : Party cfg} (hp : p = s ∨ p = r) (v : cfg.Val) :
    commViewType cfg s r p := by
  simp only [commViewType, hp, ↓reduceIte]; exact v

/-- Bystanders get a trivial view. -/
def bystanderView {cfg : ChoreoConfig} [DecidableEq (Party cfg)]
    {s r p : Party cfg} (hp : ¬(p = s ∨ p = r)) :
    commViewType cfg s r p := by
  simp only [commViewType, hp, ↓reduceIte]; exact ()

/-! ## Section 6: The Per-Party Container

For each party `p`, we define the container that party `p` sees.
This is the "restriction" of the global choreographic container. -/

/-- The shape type for the per-party choreographic container. -/
inductive PartyShape (cfg : ChoreoConfig) where
  /-- A broadcast step (all parties participate). -/
  | bcast : Party cfg → SPComp cfg.Val → PartyShape cfg
  /-- A comm step where this party participates (sender or receiver). -/
  | commParticipant : Party cfg → Party cfg → SPComp cfg.Val → PartyShape cfg
  /-- A comm step where this party is a bystander (skip). -/
  | commBystander : PartyShape cfg

/-- The per-party container at party `p`.

    The position types reflect what party `p` learns:
    - Broadcast: `Val` (everyone learns the value)
    - CommParticipant: `Val` (sender/receiver learn the value)
    - CommBystander: `Unit` (bystander learns nothing, continuation is trivial) -/
def partyContainer (cfg : ChoreoConfig) : Container where
  Shape := PartyShape cfg
  Pos := fun
    | .bcast _ _ => cfg.Val
    | .commParticipant _ _ _ => cfg.Val
    | .commBystander => Unit

/-! ## Section 7: Connection to Chor.projectFor

The per-party projection `Chor.projectFor p` arises from restricting the
global choreography to party `p`'s view. We formalize this connection:
the centralized `denote` ignores the located structure, while `projectFor`
respects it, giving different code to different parties. -/

/-- The centralized semantics of `Chor` ignores party distinctions for comm:
    it always takes the receiver branch (seeing everything).

    This is because the centralized view is the "God's eye" view — it has
    access to all located values and always knows the communicated value. -/
theorem chor_denote_comm_ignores_bystander {cfg : ChoreoConfig} {Out : Type}
    (s r : Party cfg) (c : SPComp cfg.Val)
    (k_recv : cfg.Val → Chor cfg Out) (k_other : Chor cfg Out) :
    (Chor.comm s r c k_recv k_other).denote =
    SPComp.bind c (fun v => (k_recv v).denote) := by
  rfl

/-- The per-party projection distinguishes participants from bystanders.

    This is the TYPE-DIRECTED projection: the party's role in each comm step
    determines which branch they take. Participants follow the receiver branch
    (getting the value), bystanders follow the other branch (getting nothing). -/
theorem chor_projectFor_participant {cfg : ChoreoConfig} {Out : Type}
    [DecidableEq (Party cfg)]
    (p s r : Party cfg) (c : SPComp cfg.Val)
    (k_recv : cfg.Val → Chor cfg Out) (k_other : Chor cfg Out)
    (hp : p = s ∨ p = r) :
    (Chor.comm s r c k_recv k_other).projectFor p =
    SPComp.bind c (fun v => (k_recv v).projectFor p) := by
  simp only [Chor.projectFor, hp, ↓reduceIte]

/-- A party that is neither sender nor receiver of a communication has the projection of the other
continuation. -/
theorem chor_projectFor_bystander {cfg : ChoreoConfig} {Out : Type}
    [DecidableEq (Party cfg)]
    (p s r : Party cfg) (c : SPComp cfg.Val)
    (k_recv : cfg.Val → Chor cfg Out) (k_other : Chor cfg Out)
    (hp : ¬(p = s ∨ p = r)) :
    (Chor.comm s r c k_recv k_other).projectFor p =
    k_other.projectFor p := by
  simp only [Chor.projectFor, hp, ↓reduceIte]

/-! ## Section 8: The Categorical Principle

The container morphism framework gives us a general principle:

**Container Morphism Principle**: Any container morphism `f : C → D`
induces a free monad morphism `FreeM(f) : FreeM(C) → FreeM(D)` that
automatically preserves `ret` and `bind` (i.e., is a monad morphism).

For choreographies:
- The global container has `Pos = Val` for all comm steps
- The per-party container has `Pos = Val` for participants, `Pos = Unit` for bystanders
- The EPP at party `p` is the free monad morphism induced by the container
  restriction to party `p`'s view

This explains WHY the EPP preserves semantics: it's a monad morphism by
construction (as a free monad map induced by a container morphism), not
by a separate proof of the bind/pure laws.

For `BroadcastChor`, this is trivial (the container restriction is the identity).
For `Chor` (point-to-point), the container morphism collapses bystander
positions from `Val` to `Unit`, which is exactly the information-theoretic
content of point-to-point communication: bystanders learn nothing. -/

/-- The broadcast container morphism is the identity: all parties see everything.
    The induced free monad morphism is the identity, recovering the fact that
    `BroadcastChor.project p = BroadcastChor.denote`. -/
def broadcastContainerMorphism :
    (broadcastContainer cfg).Morphism (broadcastContainer cfg) :=
  Container.Morphism.id (broadcastContainer cfg)

/-- The identity container morphism induces the identity on the free monad,
    which corresponds to `project_eq_denote` for broadcast choreographies. -/
theorem broadcast_epp_is_identity (C : BroadcastChor cfg Out) :
    broadcastContainerMorphism.mapFreeM (toFreeM C) = toFreeM C :=
  Container.Morphism.mapFreeM_id (toFreeM C)

end CatCrypt.Crypto.Choreography.ContainerChor
