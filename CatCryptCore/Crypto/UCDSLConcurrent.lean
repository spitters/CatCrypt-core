/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCMonad.StateTITreeN
public import CatCryptCore.Crypto.UCMonad.StateTITreeNCompose
public import CatCryptCore.Crypto.UCDSL

/-!
# UC DSL for Concurrent / StatefulITreeN Proofs

A Level-2 analogue of `UCDSL`. The existing DSL compresses boilerplate
for the game-level `UCEmulates` pattern (simulator = adversary, leak =
sim_if). This module does the same for the **concurrent** / interactive
layer, where protocols live in `StatefulITreeN S n E` and security is
`UCEmulatesConcurrentStateful`.

## What this replaces

A concurrent UC proof that starts from a game pair repeats the same five-step pattern:

1. Define `foo_real_wrapped : hon → SPComp (Unit ⊕ leak)`
   via `bind (real_game x) (fun o => pure (.inr o))`.
2. Define `foo_ideal_wrapped` similarly.
3. Prove SPComp-level `sdist foo_real_wrapped foo_ideal_wrapped ≤ ε`
   via `sdist_isPure_le` + `bind_isPure (.isPure) (fun _ => pure_isPure _)`.
4. Define `foo_real_L2 := fun () => liftSPComp (foo_real_wrapped ())`
   and same for ideal.
5. Prove `foo_sdistITreeN_bound` via
   `le_trans (sdistITreeN_liftSPComp_le handler _ _) foo_wrapped_sdist`,
   then `UCEmulatesConcurrentStateful_of_sdistITreeN`.

That's ~40 LOC per protocol, most of it mechanical plumbing. This file
collapses it to one call.

## Provided combinators

* `UCProtocol.ofGameConcurrent` — wrap an SPComp game into
  `StatefulITreeN Unit n E (Unit ⊕ leak)` via `liftSPComp ∘ bind_inr`.
* `UCEmulatesConcurrentStateful_of_isPure_advantage` — UC from IsPure +
  advantage bound in one call.
* `UCEmulatesConcurrentStateful_of_game_sdist` — UC from SPComp-level sdist
  bound (no IsPure needed).
* `UCEmulatesConcurrentStateful_of_game_eq` — perfect UC from program
  equality.
* `sdistITreeN_game_hop₂` / `_game_hop₃` — triangle-inequality chaining
  at the ITreeN level.
* `UCEmulatesConcurrentStateful_game_hop₂` / `_game_hop₃` — same at UC.

## Before / after (F_FSAEAD shape)

**Before** — 4 wrapped / L2 definitions + an sdist lemma + UC theorem
(≈ 45 LOC). **After** — one `ofGameConcurrent` + one
`UCEmulatesConcurrentStateful_of_isPure_advantage` (≈ 6 LOC).

## Design notes

* The DSL is specialised to `S = Unit`. Every current consumer of
  `StatefulITreeN` in the Signal pipeline uses `Unit` state (the state
  is carried by the embedded SPComp, not the transformer). A more
  general `S` version is straightforward but unused; skipped to keep
  the API narrow.
* The `handler` is always passed as an explicit argument — it determines
  the ambient event signature's semantics and varies per protocol.

## Scope — when this DSL does NOT help

Protocols that produce their `sdistITreeN` / `kdistITreeN` bound
**directly at the ITreeN level** (via template/hybrid-chain patterns
with per-round `ITreeN.vis` events) do not benefit from this DSL.
Their UC closure is already the one-liner
`UCEmulatesConcurrentStateful_of_sdistITreeN handler n (...)`.

This DSL targets the complementary pattern: **SPComp game →
`liftSPComp` → UC**. Use it when your starting point is
an SPComp-level game pair whose sdist you already bound. Do not use
it when you are already working in the ITreeN/StatefulITreeN monad
with vis-node interactivity.
-/

@[expose] public section

namespace CatCrypt.Crypto.UCDSLConcurrent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCDSL
open UCMonad UCMonad.ITreeNUC UCMonad.StateTITreeN UCMonad.StateTITreeNCompose
open scoped ENNReal

/-! ## Protocol Definition -/

/-- Wrap an SPComp game into a `StatefulITreeN` UC protocol.

    Composition of three mechanical steps that every concurrent-UC
    proof performs by hand:
    1. Tag the output with `.inr` so `leak` goes through the
       adversary channel (`UCProtocol.ofGame` pattern).
    2. Lift the SPComp into `ITreeN n E` via `embedSPComp`.
    3. Wrap in `StateT Unit` via `liftSPComp`.

    The result is a function `hon → StatefulITreeN Unit n E (Unit ⊕ leak)`,
    exactly the shape `UCEmulatesConcurrentStateful` expects. -/
noncomputable def UCProtocol.ofGameConcurrent {hon leak : Type}
    {E : EventSig} (n : Nat) (G : hon → SPComp leak) :
    hon → StatefulITreeN Unit n E (Unit ⊕ leak) :=
  fun x => liftSPComp (UCDSL.UCProtocol.ofGame G x)

/-- Unfolding lemma: `ofGameConcurrent` is `liftSPComp` of the
    `.inr`-wrapped game. -/
theorem UCProtocol.ofGameConcurrent_def {hon leak : Type}
    {E : EventSig} (n : Nat) (G : hon → SPComp leak) (x : hon) :
    UCProtocol.ofGameConcurrent (E := E) n G x
      = liftSPComp (UCDSL.UCProtocol.ofGame G x) := rfl

/-! ## Core Combinator: UC from SPComp sdist -/

/-- **UC from SPComp-level sdist bound.**

    Given a statistical-distance bound on the unwrapped SPComp games,
    derives concurrent UC emulation at the same bound. This is the
    most common one-call use: the user produces the SPComp-level sdist
    and the DSL handles all lifting.

    Combines `UCDSL.UCProtocol.ofGame` (the `.inr` tagging) with
    `sdistITreeN_liftSPComp_le` (the lift) and
    `UCEmulatesConcurrentStateful_of_sdistITreeN` (the UC closure). -/
theorem UCEmulatesConcurrentStateful_of_game_sdist
    {hon leak : Type} {E : EventSig} {n : Nat} {ε : ℝ≥0∞}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    {G_real G_ideal : hon → SPComp leak}
    (h : sdist (UCDSL.UCProtocol.ofGame G_real)
              (UCDSL.UCProtocol.ofGame G_ideal) ≤ ε) :
    UCEmulatesConcurrentStateful handler n ε
      (UCProtocol.ofGameConcurrent (E := E) n G_real)
      (UCProtocol.ofGameConcurrent (E := E) n G_ideal) :=
  UCEmulatesConcurrentStateful_of_sdistITreeN handler n
    (le_trans
      (sdistITreeN_liftSPComp_le handler
        (UCDSL.UCProtocol.ofGame G_real)
        (UCDSL.UCProtocol.ofGame G_ideal))
      h)

/-! ## IsPure + Advantage Combinators -/

/-- **UC from IsPure + raw `absDiff` advantage bound.**

    The full "game-to-concurrent-UC" shortcut. Replaces the 5-step
    pattern in a single call:

    ```
    exact UCEmulatesConcurrentStateful_of_isPure_advantage handler
            hPure_r hPure_i hAdv
    ``` -/
theorem UCEmulatesConcurrentStateful_of_isPure_advantage
    {hon leak : Type} {E : EventSig} {n : Nat} {ε : ℝ≥0∞}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    {G_real G_ideal : hon → SPComp leak}
    (hPure_r : ∀ x, SPComp.IsPure (G_real x))
    (hPure_i : ∀ x, SPComp.IsPure (G_ideal x))
    (hAdv : ∀ (D : leak → SPComp Bool) (x : hon),
      absDiff (prTrue (SPComp.bind (G_real x) D) Heap.empty)
              (prTrue (SPComp.bind (G_ideal x) D) Heap.empty) ≤ ε) :
    UCEmulatesConcurrentStateful handler n ε
      (UCProtocol.ofGameConcurrent (E := E) n G_real)
      (UCProtocol.ofGameConcurrent (E := E) n G_ideal) := by
  apply UCEmulatesConcurrentStateful_of_game_sdist handler
  apply le_trans (sdist_comp_right _ _ _)
  exact sdist_isPure_le hPure_r hPure_i hAdv

/-! ## Perfect UC -/

/-- **Perfect concurrent UC from program equality.**

    When the two SPComp games are extensionally equal, concurrent UC
    holds at `ε = 0`. -/
theorem UCEmulatesConcurrentStateful_of_game_eq
    {hon leak : Type} {E : EventSig} {n : Nat}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    {G_real G_ideal : hon → SPComp leak}
    (h : G_real = G_ideal) :
    UCEmulatesConcurrentStateful handler n 0
      (UCProtocol.ofGameConcurrent (E := E) n G_real)
      (UCProtocol.ofGameConcurrent (E := E) n G_ideal) := by
  apply UCEmulatesConcurrentStateful_of_game_sdist handler
  unfold UCDSL.UCProtocol.ofGame
  rw [h]
  bound

/-! ## ITreeN-Level Game Hops -/

/-- 2-step game hop at the ITreeN level (triangle inequality). -/
theorem sdistITreeN_game_hop₂
    {α β : Type} {E : EventSig} {n : Nat} {ε₁ ε₂ : ℝ≥0∞}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    {π₀ π₁ π₂ : α → ITreeN n E β}
    (h₁ : sdistITreeN n E handler π₀ π₁ ≤ ε₁)
    (h₂ : sdistITreeN n E handler π₁ π₂ ≤ ε₂) :
    sdistITreeN n E handler π₀ π₂ ≤ ε₁ + ε₂ :=
  le_trans (sdistITreeN_triangle n E handler π₀ π₁ π₂) (add_le_add h₁ h₂)

/-- 3-step game hop at the ITreeN level. -/
theorem sdistITreeN_game_hop₃
    {α β : Type} {E : EventSig} {n : Nat} {ε₁ ε₂ ε₃ : ℝ≥0∞}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    {π₀ π₁ π₂ π₃ : α → ITreeN n E β}
    (h₁ : sdistITreeN n E handler π₀ π₁ ≤ ε₁)
    (h₂ : sdistITreeN n E handler π₁ π₂ ≤ ε₂)
    (h₃ : sdistITreeN n E handler π₂ π₃ ≤ ε₃) :
    sdistITreeN n E handler π₀ π₃ ≤ ε₁ + ε₂ + ε₃ := by
  exact le_trans (sdistITreeN_triangle n E handler π₀ π₂ π₃)
    (add_le_add (sdistITreeN_game_hop₂ handler h₁ h₂) h₃)

/-! ## UC-Level Game Hops

    These chain at `UCEmulatesConcurrentStateful` rather than at
    `sdistITreeN`, using the built-in
    `UCEmulatesConcurrentStateful_trans` from `StateTITreeNCompose.lean`. -/

/-- 2-step concurrent UC game hop. -/
theorem UCEmulatesConcurrentStateful_game_hop₂
    {hon S out leak₁ leak₂ view₂ : Type} {E : EventSig} {n : Nat}
    {ε₁ ε₂ : ℝ≥0∞}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    {π : hon → StatefulITreeN S n E (out ⊕ leak₁)}
    {Q : hon → StatefulITreeN S n E (out ⊕ leak₂)}
    {F : hon → StatefulITreeN S n E (out ⊕ view₂)}
    (h₁ : UCEmulatesConcurrentStateful handler n ε₁ π Q)
    (h₂ : UCEmulatesConcurrentStateful handler n ε₂ Q F) :
    UCEmulatesConcurrentStateful handler n (ε₁ + ε₂) π F :=
  UCEmulatesConcurrentStateful_trans handler n h₁ h₂

/-- 3-step concurrent UC game hop. -/
theorem UCEmulatesConcurrentStateful_game_hop₃
    {hon S out leak₁ leak₂ leak₃ view₃ : Type} {E : EventSig} {n : Nat}
    {ε₁ ε₂ ε₃ : ℝ≥0∞}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    {π : hon → StatefulITreeN S n E (out ⊕ leak₁)}
    {Q₁ : hon → StatefulITreeN S n E (out ⊕ leak₂)}
    {Q₂ : hon → StatefulITreeN S n E (out ⊕ leak₃)}
    {F : hon → StatefulITreeN S n E (out ⊕ view₃)}
    (h₁ : UCEmulatesConcurrentStateful handler n ε₁ π Q₁)
    (h₂ : UCEmulatesConcurrentStateful handler n ε₂ Q₁ Q₂)
    (h₃ : UCEmulatesConcurrentStateful handler n ε₃ Q₂ F) :
    UCEmulatesConcurrentStateful handler n (ε₁ + ε₂ + ε₃) π F :=
  UCEmulatesConcurrentStateful_trans handler n
    (UCEmulatesConcurrentStateful_trans handler n h₁ h₂) h₃

/-! ## Reflexivity (ε = 0 self-emulation) -/

/-- Any protocol concurrent-UC-emulates itself with `ε = 0`. -/
theorem UCEmulatesConcurrentStateful_self
    {hon S out leak : Type} {E : EventSig} {n : Nat}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (π : hon → StatefulITreeN S n E (out ⊕ leak)) :
    UCEmulatesConcurrentStateful handler n 0 π π :=
  UCEmulatesConcurrentStateful_refl handler n π

end CatCrypt.Crypto.UCDSLConcurrent
