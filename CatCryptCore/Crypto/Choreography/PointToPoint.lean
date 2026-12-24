/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Basic

/-!
# Point-to-Point Choreographies

This file extends the broadcast choreography framework with point-to-point
communication: a `comm` constructor where one party sends a value to a
specific recipient. Only the recipient learns the value; other parties
continue without it.

## Key types

* `Chor` — choreography with both broadcast and point-to-point communication
* `Chor.denote` — centralized semantics (resolves all communications)
* `Chor.projectFor` — per-party SPComp projection (different for sender, receiver, bystander)

## Design

The key difference from `BroadcastChor`:
- In `BroadcastChor.act`, ALL parties learn the value → one continuation `k : Val → Chor`
- In `Chor.comm`, only sender and receiver learn → continuation has TWO branches:
  the recipient branch gets the value, bystanders get `Unit`

For the centralized semantics, this distinction vanishes: `denote` resolves all
communications locally. But endpoint projection yields DIFFERENT code per party:
- **Sender**: computes the value
- **Receiver**: receives via vis event
- **Bystander**: skips (pure ())

## References

* Acay, Gancher, Recto, Myers. *Secure Synthesis of Distributed Cryptographic
  Applications*. CSF 2024. (located types, @p τ)
* Cruz-Filipe, Montesi, Peressotti. *A Formal Theory of Choreographic
  Programming*. JAR 2023.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open UCMonad.ITreeNUC UCMonad.StateTITreeN
open scoped ENNReal

/-! ## Point-to-Point Choreography -/

/-- A choreography with both broadcast and point-to-point communication.

    Three constructors:
    - `ret a` — return output value `a`
    - `bcast p c k` — party `p` broadcasts computation result to all;
      all parties learn the value and continue with `k`
    - `comm sender receiver c k_recv k_other` — `sender` sends computed value
      to `receiver` only; receiver continues with `k_recv`, bystanders with `k_other` -/
inductive Chor (cfg : ChoreoConfig) (Out : Type) : Type where
  | ret : Out → Chor cfg Out
  | bcast : Party cfg → SPComp cfg.Val →
      (cfg.Val → Chor cfg Out) → Chor cfg Out
  | comm : (sender receiver : Party cfg) → SPComp cfg.Val →
      (cfg.Val → Chor cfg Out) → Chor cfg Out → Chor cfg Out

variable {cfg : ChoreoConfig} {Out : Type}

/-! ## Centralized Semantics -/

/-- Centralized semantics: all communications resolved locally.
    For `comm`, the bystander branch is dead code — only the receiver
    branch executes (since the centralized view sees everything). -/
noncomputable def Chor.denote : Chor cfg Out → SPComp Out
  | .ret a => SPComp.pure a
  | .bcast _p c k => SPComp.bind c (fun v => (k v).denote)
  | .comm _s _r c k_recv _k_other => SPComp.bind c (fun v => (k_recv v).denote)

/-! ## Per-Party Projection -/

/-- Per-party projection at the SPComp level.

    Unlike `BroadcastChor.project` (where all parties get the same code),
    `Chor.projectFor` gives different code depending on the party's role:
    - **bcast**: all parties execute `c` and get the result
    - **comm sender → receiver**: sender executes `c` and gets result;
      receiver gets result; bystanders skip and continue with `k_other` -/
noncomputable def Chor.projectFor (p : Party cfg) [DecidableEq (Party cfg)] :
    Chor cfg Out → SPComp Out
  | .ret a => SPComp.pure a
  | .bcast _q c k => SPComp.bind c (fun v => (k v).projectFor p)
  | .comm sender receiver c k_recv k_other =>
    if p = sender ∨ p = receiver then
      SPComp.bind c (fun v => (k_recv v).projectFor p)
    else
      k_other.projectFor p

/-! ## Lifting from BroadcastChor -/

/-- Every broadcast choreography is a (point-to-point) choreography.
    This is the canonical embedding. -/
def BroadcastChor.toChor : BroadcastChor cfg Out → Chor cfg Out
  | .ret a => .ret a
  | .act p c k => .bcast p c (fun v => (k v).toChor)

/-- The embedding preserves centralized semantics. -/
theorem BroadcastChor.toChor_denote (C : BroadcastChor cfg Out) :
    C.toChor.denote = C.denote := by
  induction C with
  | ret _ => rfl
  | act _p c k ih =>
    simp only [toChor, Chor.denote, BroadcastChor.denote]
    congr 1; funext v; exact ih v

end CatCrypt.Crypto.Choreography
