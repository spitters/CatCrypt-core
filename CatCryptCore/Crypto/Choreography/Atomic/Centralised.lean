/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Atomic.Op

/-!
# Centralised Handler for Atomic Choreographies

A choreographic program `c : ChoreoProg cfg Out` over the atomic
container `chorContainer cfg` is interpreted into a target monad `M`
by giving:

* a per-party local handler `localH p o : M ((cfg.LocalSig p).Pos o)`
  for every local operation `o : (cfg.LocalSig p).Shape`;
* channel operations `chSend`, `chRecv`, `chBroadcast` modelling the
  message-passing layer.

The free-monad fold defined here is the universal centralised handler:
it discharges the choreographic effect signature into `M` by case-split
on `ChoreoOp` shapes.  Concrete handlers are obtained by choosing `M`
and instantiating the channel/local handlers; one such concrete
instance is the heap-based encoding used by the existing $\SPComp$
choreography catalogue, derivable from this file in a downstream
module.

## Status

Phase 2 of the atomic-container refactor.  Builds on Phase 1
(`Atomic/Op.lean`); does not yet provide projections (Phase 3) or
correctness theorems (Phase 4).

## References

The handler-as-fold pattern is standard in algebraic-effects work
(Plotkin–Pretnar 2009, *Handlers of algebraic effects*).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Atomic

open CatCrypt.Crypto.Choreography.ContainerChor (Container)

variable {cfg : ChoreoConfig'}

/-! ## Section 1: Handler bundle

Bundle the per-party local handlers and the channel operations into a
single record.  This is the universal data needed to interpret an
atomic choreography in `M`. -/

/-- Bundle of handlers required to interpret an atomic choreography
    `ChoreoProg cfg Out` into a target monad `M`. -/
structure CentralisedHandlerBundle (cfg : ChoreoConfig') (M : Type → Type) where
  /-- Channel send: party `s` puts message `m` on the channel to `r`. -/
  chSend      : Party' cfg → Party' cfg → cfg.Msg → M Unit
  /-- Channel receive: party `r` reads a message from the channel
      from `s`; the response is the message received. -/
  chRecv      : Party' cfg → Party' cfg → M cfg.Msg
  /-- Channel broadcast: party `s` puts message `m` on every channel
      from `s`. -/
  chBroadcast : Party' cfg → cfg.Msg → M Unit
  /-- Per-party local handler: party `p` performs local operation
      `o` and produces its response. -/
  localH      : ∀ p : Party' cfg, ∀ o : (cfg.LocalSig p).Shape,
                  M ((cfg.LocalSig p).Pos o)

/-! ## Section 2: One-step centralised interpretation

The fundamental case-split.  Given a handler bundle and an atomic
operation, produce the corresponding `M`-action whose return type is
the operation's response. -/

/-- Centralised interpretation of a single atomic operation. -/
def opHandler {M : Type → Type} (H : CentralisedHandlerBundle cfg M)
    (op : ChoreoOp cfg) : M (op.Pos) :=
  match op with
  | .send s r m       => H.chSend s r m
  | .receive s r      => H.chRecv s r
  | .broadcast s m    => H.chBroadcast s m
  | .localOp p o      => H.localH p o

/-! ## Section 3: Free-monad fold

The centralised handler interprets the entire `ChoreoProg`-tree by
unfolding `op`-nodes via `opHandler` and threading the continuations
through `M.bind`. -/

/-- Centralised interpretation of an atomic choreography
    `c : ChoreoProg cfg Out` against a handler bundle `H`. -/
def centralisedHandler {M : Type → Type} [Monad M]
    (H : CentralisedHandlerBundle cfg M) {Out : Type} :
    ChoreoProg cfg Out → M Out
  | .ret a   => pure a
  | .op s k  => Bind.bind (opHandler H s) (fun r => centralisedHandler H (k r))

/-! ## Section 4: Equational properties

The centralised handler preserves `ret` and `bind` definitionally /
by induction; these are the universal-property facts that the free
monad fold satisfies. -/

/-- Centralised handler preserves `ret`. -/
@[simp]
theorem centralisedHandler_ret {M : Type → Type} [Monad M]
    (H : CentralisedHandlerBundle cfg M) {Out : Type} (a : Out) :
    centralisedHandler H (.ret a : ChoreoProg cfg Out) = pure a := by
  rfl

/-- Centralised handler unfolds an operation node. -/
@[simp]
theorem centralisedHandler_op {M : Type → Type} [Monad M]
    (H : CentralisedHandlerBundle cfg M)
    {Out : Type} (s : (chorContainer cfg).Shape)
    (k : (chorContainer cfg).Pos s → ChoreoProg cfg Out) :
    centralisedHandler H (.op s k) =
      Bind.bind (opHandler H s) (fun r => centralisedHandler H (k r)) := by
  rfl

/-- Centralised handler preserves the free-monad bind.  This is the
    monad-morphism property of `centralisedHandler`. -/
theorem centralisedHandler_bind {M : Type → Type} [Monad M] [LawfulMonad M]
    (H : CentralisedHandlerBundle cfg M) {A B : Type}
    (c : ChoreoProg cfg A) (f : A → ChoreoProg cfg B) :
    centralisedHandler H (c.bind f) =
      Bind.bind (centralisedHandler H c)
        (fun a => centralisedHandler H (f a)) := by
  induction c with
  | ret a =>
    show centralisedHandler H (f a) = _
    rw [centralisedHandler_ret, pure_bind]
  | op s k ih =>
    show centralisedHandler H (.op s (fun p => (k p).bind f)) =
      Bind.bind (centralisedHandler H (.op s k))
        (fun a => centralisedHandler H (f a))
    rw [centralisedHandler_op, centralisedHandler_op, bind_assoc]
    apply congrArg (Bind.bind (opHandler H s))
    funext r
    exact ih r

end CatCrypt.Crypto.Choreography.Atomic
