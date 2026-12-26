/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.EPPCorrectness
public import CatCryptCore.Crypto.Symbolic.Attacker

/-!
# Symbolic choreographies

Choreographies whose actions are the symbolic trace actions: generation of a
random value with a usage and a label, a message on the network, and a protocol
event. They are interpreted in the `Traceful` monad, so a choreography denotes
the trace of its run.

## Main definitions

* `SymBroadcastChor` — broadcast choreography with `sample`, `send` and
  `event` actions.
* `SymChor` — the same with point-to-point communication.
* `SymBroadcastChor.denoteTraceful`, `SymChor.denoteTraceful` — the
  interpretation in `Traceful`; `traceOf`, `resultOf`, `runFrom` its components.

## References

* Cruz-Filipe, Montesi, Peressotti. *A Formal Theory of Choreographic
  Programming*. JAR 2023.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.SymbolicBridge

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Choreography
open CatCrypt.Crypto.Symbolic
open UCMonad.ITreeNUC UCMonad.StateTITreeN
open scoped ENNReal

/-! ## Section 2: Symbolic Broadcast Choreography

A `SymBroadcastChor` makes the symbolic structure of a protocol explicit:
each step is either fresh randomness, a network message, or a protocol
event. This type is interpreted in the `Traceful` monad to produce
execution traces for symbolic reasoning. -/

/-- A symbolic broadcast choreography with explicit protocol actions.

Unlike `BroadcastChor` (which uses opaque `SPComp` computations), each
action here has visible symbolic structure:
- `sample`: generate fresh randomness with usage and label annotations
- `send`: place a message on the network (visible to attacker)
- `event`: trigger a protocol event (for correspondence properties)

The `Party` parameter identifies which party performs each action.
All values are broadcast (every party learns every value). -/
inductive SymBroadcastChor (cfg : ChoreoConfig) (Out : Type) : Type where
  /-- Return a final value. -/
  | ret : Out → SymBroadcastChor cfg Out
  /-- Party `p` generates fresh randomness with the given usage, label,
      and length. The continuation receives the symbolic `Bytes.rand` value. -/
  | sample : Party cfg → Usage → Label → Nat →
      (Bytes → SymBroadcastChor cfg Out) → SymBroadcastChor cfg Out
  /-- Party `p` sends a message on the network. The attacker can observe it. -/
  | send : Party cfg → Bytes →
      SymBroadcastChor cfg Out → SymBroadcastChor cfg Out
  /-- Party `p` triggers a protocol event with the given tag and content.
      Used for authentication (correspondence) properties. -/
  | event : Party cfg → String → Bytes →
      SymBroadcastChor cfg Out → SymBroadcastChor cfg Out

variable {cfg : ChoreoConfig} {Out : Type}

/-- Run a symbolic broadcast choreography in the `Traceful` monad,
producing trace entries for each action. -/
def SymBroadcastChor.denoteTraceful : SymBroadcastChor cfg Out → Traceful Out
  | .ret a => pure a
  | .sample _p usage label len k => do
    let v ← mkRand usage label len
    (k v).denoteTraceful
  | .send _p msg rest => do
    sendMsg msg
    rest.denoteTraceful
  | .event _p tag content rest => do
    triggerEvent "" tag content
    rest.denoteTraceful

/-! ## Section 3: Symbolic Point-to-Point Choreography

Extends `SymBroadcastChor` with directed communication: a `comm`
constructor where only the sender and receiver learn the value. -/

/-- A symbolic choreography with both broadcast and point-to-point
communication. Mirrors `Chor` but with explicit symbolic actions.

The `comm` constructor models directed communication: the sender
computes a value and sends it to a specific receiver. Only the
sender and receiver continue with the value; bystanders take the
alternative branch `k_other`. -/
inductive SymChor (cfg : ChoreoConfig) (Out : Type) : Type where
  /-- Return a final value. -/
  | ret : Out → SymChor cfg Out
  /-- Fresh randomness generation. -/
  | sample : Party cfg → Usage → Label → Nat →
      (Bytes → SymChor cfg Out) → SymChor cfg Out
  /-- Broadcast: all parties learn the message. -/
  | bcast : Party cfg → Bytes →
      SymChor cfg Out → SymChor cfg Out
  /-- Directed communication: sender sends `msg` to receiver.
      Receiver continues with `k_recv`, bystanders with `k_other`. -/
  | comm : (sender receiver : Party cfg) → Bytes →
      (Bytes → SymChor cfg Out) → SymChor cfg Out → SymChor cfg Out
  /-- Protocol event for correspondence properties. -/
  | event : Party cfg → String → Bytes →
      SymChor cfg Out → SymChor cfg Out

/-- Run a symbolic point-to-point choreography in the `Traceful` monad.

For `comm`, the centralized semantics always takes the receiver branch
(matching `Chor.denote`), and the message is recorded via `sendMsg`. -/
def SymChor.denoteTraceful : SymChor cfg Out → Traceful Out
  | .ret a => pure a
  | .sample _p usage label len k => do
    let v ← mkRand usage label len
    (k v).denoteTraceful
  | .bcast _p msg rest => do
    sendMsg msg
    rest.denoteTraceful
  | .comm _s _r msg k_recv _k_other => do
    sendMsg msg
    (k_recv msg).denoteTraceful
  | .event _p tag content rest => do
    triggerEvent "" tag content
    rest.denoteTraceful

/-! ## Section 4: Trace Extraction Helpers -/

/-- Extract the execution trace from a symbolic broadcast choreography,
starting from the empty trace. -/
def SymBroadcastChor.traceOf (C : SymBroadcastChor cfg Out) : Trace :=
  (C.denoteTraceful .nil).2

/-- Extract the result value from a symbolic broadcast choreography,
starting from the empty trace. -/
def SymBroadcastChor.resultOf (C : SymBroadcastChor cfg Out) : Out :=
  (C.denoteTraceful .nil).1

/-- Extract the execution trace from a symbolic choreography,
starting from the empty trace. -/
def SymChor.traceOf (C : SymChor cfg Out) : Trace :=
  (C.denoteTraceful .nil).2

/-- Extract the result value from a symbolic choreography,
starting from the empty trace. -/
def SymChor.resultOf (C : SymChor cfg Out) : Out :=
  (C.denoteTraceful .nil).1

/-- Run a symbolic broadcast choreography from an arbitrary initial trace. -/
def SymBroadcastChor.runFrom (C : SymBroadcastChor cfg Out)
    (tr₀ : Trace) : Out × Trace :=
  C.denoteTraceful tr₀

/-- Run a symbolic choreography from an arbitrary initial trace. -/
def SymChor.runFrom (C : SymChor cfg Out)
    (tr₀ : Trace) : Out × Trace :=
  C.denoteTraceful tr₀

end CatCrypt.Crypto.Choreography.SymbolicBridge
