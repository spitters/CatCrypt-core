/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.ContainerChor

/-!
# Atomic Choreographic Operations

This file replaces the degenerate `broadcastContainer` (whose shapes are
`(party, SPComp)` pairs that smuggle the entire $\SPComp$ operation set
into the shape index) with a genuine atomic-operation container whose
shapes are the named choreographic primitives `send`, `receive`,
`broadcast`, and `localOp`.

The motivation is that the existing `broadcastContainer` does not match
the algebraic-effects intuition the catalogue advertises: a "shape" is
not an atomic operation symbol but an arbitrary probabilistic program.
This file provides the missing atomic signature.

## Key types

* `ChoreoConfig'` — extended configuration adding a per-party local
  effect signature `LocalSig` and a message type `Msg`
* `ChoreoOp` — atomic choreographic operations with named shapes
* `chorContainer` — the polynomial-functor container whose shapes are
  `ChoreoOp` and whose positions are the per-shape response types

## Status

Phase 1 of a multi-phase atomic-container refactor (see the eprint's
§sec:choreography for context).  This file is purely additive: it does
not touch the legacy `BroadcastChor`, `Chor`, or `broadcastContainer`
definitions, which continue to work for existing protocols.

## References

* Honda, Yoshida, Carbone. *Multiparty Asynchronous Session Types.*
  POPL 2008. (Atomic communication primitives.)
* Cruz-Filipe, Montesi. *A Core Model for Choreographic Programming.*
  TCS 2020. (Send/receive/broadcast/local as first-class operations.)
* Mödersheim, Lund, Bruni, Carbone, Giustolisi. *Cryptographic
  Choreographies.* arXiv:2602.12967, 2026. (Atomic Alice-and-Bob style
  for cryptographic protocols.)
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Atomic

open CatCrypt.Crypto.Choreography.ContainerChor (Container)

/-! ## Section 1: Extended Configuration

The legacy `ChoreoConfig` is parametric only in the number of parties
and a single value type `Val`.  For an atomic-operation container we
need (i) a separate message type `Msg`, since messages can be richer
than the local computation values, and (ii) a per-party local effect
signature `LocalSig p` exposing what local operations party `p` can
perform.  Each party may have its own local signature, allowing for
heterogeneous protocols (e.g.\ classical/quantum mixtures). -/

/-- Configuration for an atomic-operation choreographic protocol.

    Compared to the legacy `ChoreoConfig`, this carries a separate
    message type and a per-party local-effect container. -/
structure ChoreoConfig' where
  /-- Number of parties. -/
  numParties : Nat
  /-- The type of messages sent over the network. -/
  Msg : Type
  /-- Per-party local effect signature: the operations party `p` may
      perform locally (sampling, state, primitive crypto, etc.). -/
  LocalSig : Fin numParties → Container

/-- A party in an atomic choreographic protocol. -/
abbrev Party' (cfg : ChoreoConfig') := Fin cfg.numParties

/-! ## Section 2: Atomic Choreographic Operations

A `ChoreoOp cfg` is an atomic operation in the choreography signature.
Each constructor is a named, finitely-described shape — there are no
embedded $\SPComp$ payloads. -/

/-- Atomic operations of the choreographic effect signature.

    * `send s r m` — party `s` sends message `m` to party `r`.
    * `receive s r` — party `r` receives a message from party `s`;
      the response (continuation argument) is the received message.
    * `broadcast s m` — party `s` broadcasts message `m` to all parties.
    * `localOp p o` — party `p` performs local operation `o` from its
      own local effect signature `cfg.LocalSig p`; the response is the
      operation's response in `LocalSig p`. -/
inductive ChoreoOp (cfg : ChoreoConfig') : Type where
  /-- Send a message: sender → receiver, with payload. -/
  | send (sender receiver : Party' cfg) (m : cfg.Msg) : ChoreoOp cfg
  /-- Receive a message: sender → receiver. -/
  | receive (sender receiver : Party' cfg) : ChoreoOp cfg
  /-- Broadcast a message: party → all, with payload. -/
  | broadcast (sender : Party' cfg) (m : cfg.Msg) : ChoreoOp cfg
  /-- A local operation by party `p`, drawn from its local signature. -/
  | localOp (p : Party' cfg) (o : (cfg.LocalSig p).Shape) : ChoreoOp cfg

/-- Position type for an atomic choreographic operation: what response
    the operation produces (which the continuation consumes).

    * `send`, `broadcast` — emit-only, no response data, response is `Unit`.
    * `receive` — produces the received message, response is `cfg.Msg`.
    * `localOp p o` — response is the local operation's response in
      `cfg.LocalSig p`. -/
def ChoreoOp.Pos {cfg : ChoreoConfig'} : ChoreoOp cfg → Type
  | .send _ _ _      => Unit
  | .receive _ _     => cfg.Msg
  | .broadcast _ _   => Unit
  | .localOp p o     => (cfg.LocalSig p).Pos o

/-! ## Section 3: The Atomic Choreographic Container

Wrap `ChoreoOp` and `ChoreoOp.Pos` as a `Container`.  The free monad
`Container.FreeM (chorContainer cfg)` is the type of (finite) atomic
choreographies. -/

/-- The atomic choreographic container.  Shapes are `ChoreoOp cfg`,
    positions are determined by the operation. -/
def chorContainer (cfg : ChoreoConfig') : Container where
  Shape := ChoreoOp cfg
  Pos   := ChoreoOp.Pos

/-- Atomic choreographic programs: free monad on `chorContainer`.

    A term is a finite tree whose internal nodes are atomic
    operations and whose leaves are return values of type `Out`. -/
abbrev ChoreoProg (cfg : ChoreoConfig') (Out : Type) : Type :=
  Container.FreeM (chorContainer cfg) Out

/-! ## Section 4: Smart constructors

Convenience wrappers that produce single-step `ChoreoProg` values for
each atomic operation.  These hide the `Container.FreeM.op` boilerplate
and make subsequent denotation/projection definitions read naturally. -/

/-- `send s r m`: a one-step program performing the atomic send. -/
def send {cfg : ChoreoConfig'} (s r : Party' cfg) (m : cfg.Msg) :
    ChoreoProg cfg Unit :=
  .op (.send s r m) (fun _ => .ret ())

/-- `receive s r`: a one-step program receiving a message; result is
    the received message of type `cfg.Msg`. -/
def receive {cfg : ChoreoConfig'} (s r : Party' cfg) :
    ChoreoProg cfg cfg.Msg :=
  .op (.receive s r) (fun m => .ret m)

/-- `broadcast s m`: a one-step program broadcasting `m` from `s`. -/
def broadcast {cfg : ChoreoConfig'} (s : Party' cfg) (m : cfg.Msg) :
    ChoreoProg cfg Unit :=
  .op (.broadcast s m) (fun _ => .ret ())

/-- `localOp p o`: a one-step program in which party `p` performs the
    local operation `o`; result is the local operation's response. -/
def localOp {cfg : ChoreoConfig'} (p : Party' cfg)
    (o : (cfg.LocalSig p).Shape) : ChoreoProg cfg ((cfg.LocalSig p).Pos o) :=
  .op (.localOp p o) (fun r => .ret r)

end CatCrypt.Crypto.Choreography.Atomic
