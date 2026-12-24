/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.PointToPoint

/-!
# Endpoint Projection for Point-to-Point Choreographies

This file defines ITreeN-level endpoint projection for the `Chor` type
(with both broadcast and point-to-point communication) and proves
EPP correctness theorems.

## Key difference from `BroadcastChor.projectITreeN`

For broadcast choreographies, all parties get identical code (up to vis events).
For point-to-point choreographies, each party gets DIFFERENT code:
- **Sender/Receiver in `comm`**: execute the computation, get a vis barrier
- **Bystander in `comm`**: skip to the `k_other` branch

## Main results

* `Chor.projectITreeN` — per-party ITreeN projection
* `Chor.flattenAll_bcastOnly_eq_denote` — EPP correctness for broadcast-only part
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open UCMonad.ITreeNUC UCMonad.StateTITreeN
open scoped ENNReal

variable {cfg : ChoreoConfig} {Out : Type}

/-! ## ITreeN-level Projection -/

/-- Per-party ITreeN projection of a point-to-point choreography.

    For `bcast`: all parties execute the computation and get a vis barrier.

    For `comm sender receiver`:
    - If the projecting party is the sender or receiver: execute computation,
      get vis barrier, continue with `k_recv`
    - Otherwise (bystander): skip to `k_other` -/
noncomputable def Chor.projectITreeN [DecidableEq (Party cfg)]
    (p : Party cfg) (n : Nat) : Chor cfg Out → ITreeN n choreoEventSig Out
  | .ret a => ITreeN.done n a
  | .bcast _q c k =>
    match n with
    | 0 => (Chor.bcast _q c k).denote
    | n' + 1 =>
      ITreeN.bind' choreoHandler (n' + 1)
        (embedSPComp (n' + 1) c)
        (fun v => ITreeN.vis n' .round (fun () => (k v).projectITreeN p n'))
  | .comm s r c k_recv k_other =>
    if p = s ∨ p = r then
      match n with
      | 0 => (Chor.comm s r c k_recv k_other).denote
      | n' + 1 =>
        ITreeN.bind' choreoHandler (n' + 1)
          (embedSPComp (n' + 1) c)
          (fun v => ITreeN.vis n' .round (fun () => (k_recv v).projectITreeN p n'))
    else
      k_other.projectITreeN p n

/-! ## Broadcast-Only Choreographies -/

/-- A choreography is broadcast-only if it uses no `comm` steps. -/
inductive Chor.IsBcastOnly : Chor cfg Out → Prop where
  | ret : ∀ a, IsBcastOnly (.ret a)
  | bcast : ∀ p c k, (∀ v, IsBcastOnly (k v)) → IsBcastOnly (.bcast p c k)

/-- For broadcast-only choreographies, flattening the ITreeN projection
    recovers the centralized semantics (for any party). -/
theorem Chor.flattenAll_bcastOnly_eq_denote
    [DecidableEq (Party cfg)]
    (p : Party cfg) (n : Nat) (C : Chor cfg Out)
    (hB : C.IsBcastOnly) :
    ITreeN.flattenAll choreoHandler n (C.projectITreeN p n) = C.denote := by
  induction n generalizing C with
  | zero =>
    cases hB with
    | ret a => simp [projectITreeN, ITreeN.done_zero, ITreeN.done_succ, denote]
    | bcast q c k _ => simp [projectITreeN, denote]
  | succ n' ih =>
    cases hB with
    | ret a =>
      simp only [projectITreeN]
      exact flattenAll_done choreoHandler (n' + 1) a
    | bcast q c k hk =>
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
      exact (SPComp.pure_bind _ _).trans (ih (k v) (hk v))

/-! ## Projection Lemmas for Participants -/

/-- Sender/receiver projection of `comm` follows the receiver branch. -/
theorem Chor.projectFor_comm_participant [DecidableEq (Party cfg)]
    (p : Party cfg) (s r : Party cfg) (c : SPComp cfg.Val)
    (k_recv : cfg.Val → Chor cfg Out) (k_other : Chor cfg Out)
    (hp : p = s ∨ p = r) :
    (Chor.comm s r c k_recv k_other).projectFor p =
    SPComp.bind c (fun v => (k_recv v).projectFor p) := by
  simp only [Chor.projectFor, hp, ↓reduceIte]

/-- Bystander projection of `comm` follows the other branch. -/
theorem Chor.projectFor_comm_bystander [DecidableEq (Party cfg)]
    (p : Party cfg) (s r : Party cfg) (c : SPComp cfg.Val)
    (k_recv : cfg.Val → Chor cfg Out) (k_other : Chor cfg Out)
    (hp : ¬(p = s ∨ p = r)) :
    (Chor.comm s r c k_recv k_other).projectFor p =
    k_other.projectFor p := by
  simp only [Chor.projectFor, hp, ↓reduceIte]

end CatCrypt.Crypto.Choreography
