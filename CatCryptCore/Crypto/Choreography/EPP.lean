/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Basic

/-!
# Endpoint Projection (EPP) for Broadcast Choreographies

This file defines the endpoint projection that compiles a global choreography
into per-party `ITreeN` programs with visible events at broadcast barriers.

## Main definitions

* `BroadcastChor.project` — per-party projection as `SPComp` (no vis events)
* `BroadcastChor.projectITreeN` — per-party projection as `ITreeN` with vis events

## Main results

* `project_eq_denote` — projection equals centralized semantics (broadcast case)
* `flattenAll_projectITreeN_eq_denote` — resolving vis events recovers `denote`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open UCMonad.ITreeNUC UCMonad.StateTITreeN
open scoped ENNReal

variable {cfg : ChoreoConfig} {Out : Type}

/-! ## Section 1: SPComp-level Projection -/

/-- Per-party projection at the `SPComp` level.

    In a broadcast choreography, all parties know all values, so the
    projection for every party is identical to the centralized semantics.
    The party parameter `p` is unused but included for uniformity with
    the non-broadcast extension. -/
noncomputable def BroadcastChor.project (_p : Party cfg) :
    BroadcastChor cfg Out → SPComp Out
  | .ret a => SPComp.pure a
  | .act _q c k => SPComp.bind c (fun v => (k v).project _p)

/-- Projection equals centralized semantics for broadcast choreographies. -/
theorem BroadcastChor.project_eq_denote (p : Party cfg)
    (C : BroadcastChor cfg Out) :
    C.project p = C.denote := by
  induction C with
  | ret _ => rfl
  | act _q c k ih =>
    simp only [project, denote]
    congr 1; funext v; exact ih v

/-! ## Section 2: ITreeN-level Projection with Round Barriers -/

/-- Per-party projection as `ITreeN` with visible events at broadcast points.

    Each `act` step produces:
    1. An embedded `SPComp` computation (the local work)
    2. A `vis` event marking the broadcast barrier

    If `n` (the ITreeN budget) is exhausted before the choreography finishes,
    the remaining computation is embedded as a single `SPComp` step. -/
noncomputable def BroadcastChor.projectITreeN (_p : Party cfg)
    (n : Nat) : BroadcastChor cfg Out → ITreeN n choreoEventSig Out
  | .ret a => ITreeN.done n a
  | .act _q c k =>
    match n with
    | 0 => (BroadcastChor.act _q c k).denote
    | n' + 1 =>
      ITreeN.bind' choreoHandler (n' + 1)
        (embedSPComp (n' + 1) c)
        (fun v => ITreeN.vis n' .round (fun () => (k v).projectITreeN _p n'))

/-- Resolving all vis events in the ITreeN projection recovers the centralized
    semantics. This is the core EPP correctness theorem.

    Proof by recursion on `n`, using:
    - `flattenAll_embedSPComp` — embedding then flattening is identity
    - `flattenAll_bind` — flattenAll is a monad morphism
    - `flattenAll_vis` — vis events resolved by handler -/
theorem BroadcastChor.flattenAll_projectITreeN_eq_denote (p : Party cfg)
    (n : Nat) (C : BroadcastChor cfg Out) :
    ITreeN.flattenAll choreoHandler n (C.projectITreeN p n) = C.denote := by
  induction n generalizing C with
  | zero =>
    cases C with
    | ret a => simp [projectITreeN, ITreeN.done_zero, ITreeN.done_succ, denote]
    | act q c k => simp [projectITreeN, denote]
  | succ n' ih =>
    cases C with
    | ret a =>
      simp only [projectITreeN]
      exact flattenAll_done choreoHandler (n' + 1) a
    | act q c k =>
      simp only [projectITreeN]
      rw [flattenAll_bind choreoHandler (n' + 1)
        (embedSPComp (n' + 1) c)
        (fun v => ITreeN.vis n' .round (fun () => (k v).projectITreeN p n'))]
      rw [flattenAll_embedSPComp choreoHandler (n' + 1) c]
      simp only [denote]
      congr 1; funext v
      rw [flattenAll_vis choreoHandler n' .round
        (fun () => (k v).projectITreeN p n')]
      simp only [choreoHandler]
      refine (SPComp.pure_bind _ _).trans ?_
      exact ih (k v)

end CatCrypt.Crypto.Choreography
