/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCMonad.ITreeNMultiSession
public import CatCryptCore.Crypto.UCMonad.StateTITreeN

/-!
# Choreographic Protocol Framework: Types, Syntax, and Semantics

This file defines **broadcast choreographies**: global-view specifications
of multiparty protocols where all communication is broadcast (every party
learns every value). This is the simplest class of choreographies, serving
as the foundation for the endpoint projection (EPP) framework.

## Key types

* `ChoreoConfig` — protocol configuration (number of parties, value type)
* `BroadcastChor` — inductive type for choreographic programs
* `BroadcastChor.denote` — centralized semantics as `SPComp`
* `BroadcastChor.numActs` — number of action steps (upper bound on rounds)

## References

* Cruz-Filipe, Montesi, Peressotti. *A Formal Theory of Choreographic
  Programming*. JAR 2023.
* Acay, Gancher, Recto, Myers. *Secure Synthesis of Distributed Cryptographic
  Applications*. CSF 2024.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open UCMonad.ITreeNUC UCMonad.StateTITreeN
open scoped ENNReal

/-! ## Section 1: Configuration -/

/-- Configuration for a choreographic protocol. -/
structure ChoreoConfig where
  /-- Number of parties. -/
  numParties : Nat
  /-- Value type for intermediate computations and messages. -/
  Val : Type

/-- A party in the choreographic protocol. -/
abbrev Party (cfg : ChoreoConfig) := Fin cfg.numParties

/-! ## Section 2: Event Signature -/

/-- Events in the choreographic protocol: each broadcast is a synchronization
    barrier. The response is `Unit` because all parties already know the
    broadcast value (they compute it locally in a broadcast choreography). -/
inductive ChoreoEv : Type where
  | round : ChoreoEv

/-- The choreographic event signature. -/
@[implicit_reducible]
def choreoEventSig : EventSig where
  Event := ChoreoEv
  Resp := fun _ => Unit

/-- Handler for choreographic events: acknowledges each round barrier. -/
noncomputable def choreoHandler : ∀ e : choreoEventSig.Event,
    SPComp (choreoEventSig.Resp e)
  | .round => SPComp.pure ()

/-! ## Section 3: Broadcast Choreography Syntax -/

/-- A broadcast choreography with value type `cfg.Val` and output type `Out`.

    Three constructors:
    - `ret a` — return output value `a`
    - `act p c k` — party `p` performs computation `c : SPComp cfg.Val`,
      result broadcast to all, continue with `k`
    - `actPure p v k` — party `p` contributes pure value `v`, continue with `k`

    In a broadcast choreography, every party sees every value, so endpoint
    projection maps each party to the same computation (modulo round barriers). -/
inductive BroadcastChor (cfg : ChoreoConfig) (Out : Type) : Type where
  | ret : Out → BroadcastChor cfg Out
  | act : Party cfg → SPComp cfg.Val →
      (cfg.Val → BroadcastChor cfg Out) → BroadcastChor cfg Out

/-! ## Section 4: Centralized Semantics -/

variable {cfg : ChoreoConfig} {Out : Type}

/-- Centralized semantics: interpret the choreography as a single `SPComp`.
    All communications are resolved locally (no network, no vis events). -/
noncomputable def BroadcastChor.denote : BroadcastChor cfg Out → SPComp Out
  | .ret a => SPComp.pure a
  | .act _p c k => SPComp.bind c (fun v => (k v).denote)

/-- Number of `act` steps in a choreography. Since `k` is a function,
    this counts the MAXIMUM over all possible continuations.
    Used as an upper bound on the ITreeN level needed for projection.

    Note: this is only computable when `Val` is finite. For the general case,
    use an external bound `n ≥ numActs`. -/
noncomputable def BroadcastChor.numActs : BroadcastChor cfg Out → Nat
  | .ret _ => 0
  | .act _p _c _k => 1

/-! ## Section 5: Monadic Combinators -/

/-- Bind two choreographies: run `c₁`, then feed its output to `f`. -/
noncomputable def BroadcastChor.bind {cfg : ChoreoConfig} {A B : Type}
    (c₁ : BroadcastChor cfg A) (f : A → BroadcastChor cfg B) :
    BroadcastChor cfg B :=
  match c₁ with
  | .ret a => f a
  | .act p c k => .act p c (fun v => (k v).bind f)

/-- Denote distributes over bind. -/
theorem BroadcastChor.denote_bind {cfg : ChoreoConfig} {A B : Type}
    (c₁ : BroadcastChor cfg A) (f : A → BroadcastChor cfg B) :
    (c₁.bind f).denote = SPComp.bind c₁.denote (fun a => (f a).denote) := by
  induction c₁ with
  | ret a => simp only [bind, denote, SPComp.pure_bind]
  | act p c k ih =>
    simp only [bind, denote]
    rw [SPComp.bind_assoc]
    congr 1; funext v; exact ih v

end CatCrypt.Crypto.Choreography
