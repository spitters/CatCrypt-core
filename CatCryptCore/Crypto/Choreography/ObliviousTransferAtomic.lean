/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Atomic
public import CatCryptCore.Crypto.OT.FOT

/-!
# Oblivious Transfer as an Atomic Choreography

Native atomic-container version of the 1-out-of-2 oblivious transfer
choreography.  This is the migration of the legacy point-to-point
`Chor`-based `Choreography/ObliviousTransfer.lean` to the atomic
`ChoreoProg cfg'` infrastructure.

## Atomic version of the protocol

1-out-of-2 OT is a 2-party (sender + receiver) interactive protocol
with inherent asymmetry:

* **Sender** (party 0) holds the message pair `(m₀, m₁)`.
* **Receiver** (party 1) holds the choice bit `σ`.
* The receiver should learn `m_σ` and nothing else.
* The sender should learn nothing about `σ`.

At the level of the ideal functionality `F_OT` the protocol decomposes
into a single asymmetric local step plus a directed delivery:

1. **Send choice.**  The receiver sends its choice bit `σ` to the
   sender.  (At the ideal level this models the receiver committing
   to a choice; in real protocols the bit is hidden inside an OT
   transcript.)
2. **Server-side ideal evaluation.**  The sender runs the *ideal*
   OT computation on `(m₀, m₁, σ)`, captured by the local-effect
   shape `Eval` whose response is the chosen message `m_σ`.
3. **Send result.**  The sender sends `m_σ` back to the receiver as
   a directed message.
4. **Receive.**  The receiver receives and returns `m_σ` as the
   choreography's output.

In the legacy `ObliviousTransfer` this whole pipeline was hidden in
a single `Chor.comm` step.  The atomic version exposes the genuine
2-party message flow:

* the sender's ideal evaluation is named via the sender's
  local-effect signature `otSenderSig`, with shape `OTInput W` and
  response `W`;
* the choice and the chosen message are now two *directed*
  `send`/`receive` exchanges over a sum message type `Bool ⊕ W`.

The legacy `Choreography/ObliviousTransfer.lean` continues to work
unchanged.  This file complements it as a demonstration of the
native atomic pattern.

## References

* Peikert, Vaikuntanathan, Waters --- *A Framework for Efficient and
  Composable OT*, CRYPTO 2008.
* Chou, Orlandi --- *The Simplest Protocol for OT*, LatinCrypt 2015.
* `Atomic/Op.lean` --- atomic ChoreoOp signature
* `Atomic/Centralised.lean` --- centralised handler
* `Atomic/Morphism.lean` --- chorEPP packaging
* `Atomic/RunOutput.lean` --- channel-state extraction
* `ObliviousTransfer.lean` --- legacy point-to-point `Chor` version
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.ObliviousTransferAtomic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Choreography.Atomic
open CatCrypt.Crypto.Choreography.ContainerChor (Container)
open CatCrypt.Crypto.OT.FOT
open scoped ENNReal

/-! ## Section 1: Local-effect signatures for OT

OT has two parties with *different* local capabilities:

* The receiver has no local capability beyond packaging its choice
  bit into a wire message.  We model this as a one-shape container
  whose single `localOp` takes `Unit` and returns `Unit` (a vacuous
  hook reserved for refinements such as randomised choice).
* The sender's only local capability is "evaluate the ideal OT given
  an `OTInput W`".  We model this as a one-shape container whose
  single `localOp` takes an `OTInput W` and returns the chosen
  message `W`.

Per-party heterogeneous local signatures are exactly the use case the
`ChoreoConfig'.LocalSig` field was designed for. -/

/-- Local-effect signature for the OT sender: a single `eval`
    operation taking an `OTInput W` and returning the chosen
    message `W`. -/
def otSenderSig (W : Type) : Container where
  Shape := OTInput W
  Pos   := fun _ => W

/-- Local-effect signature for the OT receiver: a vacuous one-shape
    container.  The receiver does no local computation in the ideal
    model. -/
def otReceiverSig : Container where
  Shape := Unit
  Pos   := fun _ => Unit

/-! ## Section 2: Atomic configuration

Two parties (sender = 0, receiver = 1).  The wire-message type is the
disjoint union `Bool ⊕ W`: the receiver→sender flight carries the
choice bit (`inl`); the sender→receiver flight carries the chosen
message (`inr`). -/

/-- Per-party local-effect dispatch for OT: party 0 (the sender) gets
    `otSenderSig`, party 1 (the receiver) gets `otReceiverSig`.
    Defined by `Fin 2` `match` so that the per-party `LocalSig`
    reduces definitionally on the literal party indices. -/
def otLocalSig (W : Type) (p : Fin 2) : Container :=
  match p with
  | ⟨0, _⟩ => otSenderSig W
  | ⟨1, _⟩ => otReceiverSig

/-- Two-party atomic configuration for OT: sender and receiver
    exchanging `Bool ⊕ W` messages, each with its own local-effect
    signature. -/
@[reducible] def cfgAtomic (W : Type) : ChoreoConfig' where
  numParties := 2
  Msg        := Bool ⊕ W
  LocalSig   := otLocalSig W

/-- The sender (party 0) --- holds `(m₀, m₁)` and runs the ideal OT
    evaluation. -/
def sender (W : Type) : Party' (cfgAtomic W) := ⟨0, by show 0 < 2; omega⟩

/-- The receiver (party 1) --- holds the choice bit `σ` and learns
    `m_σ`. -/
def receiver (W : Type) : Party' (cfgAtomic W) := ⟨1, by show 1 < 2; omega⟩

/-! ## Section 3: Local-op smart constructors

The `LocalSig` is defined by a `Fin 2` case-split, so to invoke
`localOp (sender W)` cleanly we expose a small wrapper that selects
the appropriate shape/response type without forcing call sites to
unfold the `match`. -/

/-- The sender's atomic `eval` step.  Equivalent to
    `localOp (sender W) input` once the `LocalSig` `match` is
    reduced. -/
noncomputable def senderEval {W : Type} (input : OTInput W) :
    ChoreoProg (cfgAtomic W) W :=
  localOp (cfg := cfgAtomic W) (sender W) input

/-! ## Section 4: The atomic choreography

The full ideal-OT flow:

1. The receiver sends its choice bit to the sender (`inl` tag).
2. The sender receives the choice bit, packages it with its own
   message pair `(m₀, m₁)` into an `OTInput`, and locally runs the
   ideal OT evaluation.
3. The sender sends the chosen message back to the receiver (`inr`
   tag).
4. The receiver receives, unpacks, and returns the chosen message. -/

/-- Ideal 1-out-of-2 OT as an atomic choreography parameterised by
    the sender's message pair and the receiver's choice bit.  The
    output is the chosen message `m_σ : W`. -/
noncomputable def chorAtomic {W : Type} (input : OTInput W) :
    ChoreoProg (cfgAtomic W) W :=
  -- 1. Receiver sends its choice bit to the sender.
  Container.FreeM.bind
      (send (cfg := cfgAtomic W) (receiver W) (sender W) (.inl input.choice))
      fun _ =>
  -- 2. Sender receives the choice bit.
  Container.FreeM.bind
      (receive (cfg := cfgAtomic W) (receiver W) (sender W)) fun msgIn =>
    let σ : Bool :=
      match msgIn with
      | .inl b => b
      | .inr _ => input.choice
  -- 2a. Sender locally runs the ideal OT evaluation on its messages
  --     and the received choice bit.
    let serverInput : OTInput W :=
      { m₀ := input.m₀, m₁ := input.m₁, choice := σ }
    Container.FreeM.bind (senderEval serverInput) fun chosen =>
  -- 3. Sender sends the chosen message back to the receiver.
    Container.FreeM.bind
        (send (cfg := cfgAtomic W) (sender W) (receiver W) (.inr chosen))
        fun _ =>
  -- 4. Receiver receives and returns the chosen message.
    Container.FreeM.bind
        (receive (cfg := cfgAtomic W) (sender W) (receiver W)) fun msgOut =>
      let result : W :=
        match msgOut with
        | .inr w => w
        | .inl _ => chosen
      Container.FreeM.ret result

/-! ## Section 5: Defaults and global handler

The defaults supply placeholders for non-active parties.  The global
handler dispatches to `ot_ideal` for the sender and to a vacuous
`SPComp.pure ()` for the receiver, based on the `Fin 2` case-split
that defines the `LocalSig`. -/

/-- Per-party default local response for OT.  Defined by `Fin 2`
    `match` so the response type reduces definitionally on the
    literal party indices, matching how `otLocalSig` is defined. -/
noncomputable def otLocalRespDefault (W : Type) [Nonempty W] :
    ∀ p : Fin 2, ∀ o : (otLocalSig W p).Shape, (otLocalSig W p).Pos o
  | ⟨0, _⟩, _ => Classical.arbitrary W
  | ⟨1, _⟩, _ => ()

/-- Default placeholder bundle for atomic OT.  The default message
    is the right-injection of an arbitrary `W`; the default local
    response is dispatched per-party via `otLocalRespDefault`.

    Because the protocol is well-projected (every `localOp p` is
    only consumed in `p`'s continuation, every directed `send` is
    consumed only by its addressed `receive`), correctness theorems
    about this choreography do not depend on the particular
    placeholder values. -/
noncomputable def defaults (W : Type) [Nonempty W] :
    Defaults (cfgAtomic W) where
  msg        := .inr (Classical.arbitrary W)
  local_resp := otLocalRespDefault W

/-- Per-party global local handler for OT, defined by `Fin 2` `match`
    so the shape/response types reduce definitionally on the literal
    party indices.  The sender's local op runs the ideal OT
    `ot_ideal`; the receiver's vacuous local op returns `()`. -/
noncomputable def otGlobalLocalH (W : Type) :
    ∀ p : Fin 2, ∀ o : (otLocalSig W p).Shape,
      SPComp ((otLocalSig W p).Pos o)
  | ⟨0, _⟩, input => SPComp.pure (ot_ideal input)
  | ⟨1, _⟩, _     => SPComp.pure ()

/-- Global per-party local handler for atomic OT: the sender's local
    op runs `ot_ideal`, the receiver's is vacuous. -/
noncomputable def globalH (W : Type) :
    ∀ q : Party' (cfgAtomic W),
      ∀ o : ((cfgAtomic W).LocalSig q).Shape,
        SPComp (((cfgAtomic W).LocalSig q).Pos o) :=
  otGlobalLocalH W

/-! ## Section 6: Centralised execution

`chorEPP_runOutput` runs the atomic choreography from the empty
channel state and projects out the output.  The result is a plain
`SPComp W` that can compose with the F_OT UC infrastructure
(`fot_uc_from_advantage`). -/

/-- Centralised execution of the atomic OT choreography. -/
noncomputable def realAtomic {W : Type} [Nonempty W] (input : OTInput W) :
    SPComp W :=
  chorEPP_runOutput (cfg := cfgAtomic W)
    (defaults W) (globalH W) (chorAtomic input)

end CatCrypt.Crypto.Choreography.ObliviousTransferAtomic
