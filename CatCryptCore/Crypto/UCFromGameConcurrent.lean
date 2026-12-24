/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCFromGame
public import CatCryptCore.Crypto.UCMonad.StateTITreeNCompose

/-!
# `UCFromGameConcurrent`: concurrent/stateful UC by instance search

Concurrent sibling of `UCFromGame` (`CatCrypt.Crypto.UCFromGame`).  Where
`UCFromGame` derives the *single-shot* UC statement `UCEmulates` of a
game-to-game reduction by instance resolution, `UCFromGameConcurrent` derives
the *concurrent/stateful* statement `UCEmulatesConcurrentStateful` (from
`UCMonad.StateTITreeNCompose`) — UC emulation against an adversary that
interacts with the protocol as a `StatefulITreeN S n E` computation and
receives `(out ⊕ leak) × S`.

## The concurrent conclusion needs more data than a game family carries

`UCEmulatesConcurrentStateful handler n ε π F` is stated for
`π F : hon → StatefulITreeN S n E (out ⊕ leak)`, i.e. it needs

* an **event signature** `E : EventSig` and a **handler**
  `∀ e, SPComp (E.Resp e)` (the concurrent interaction interface),
* a **round budget** `n : Nat`,
* a **state type** `S`,
* the protocols expressed as **stateful ITreeN computations**, not plain
  `SPComp` games.

A plain game family `G : hon → SPComp (out ⊕ leak)` supplies none of `E`,
`handler`, `n`, `S`.  These are captured as *explicit indices* of the class
(pinned by the goal, never synthesised) and the game is transported into the
`StatefulITreeN` world by `liftSPCompK` (embed the `SPComp` computation, thread
the state, take zero visible events).  The distance is preserved by
`sdistITreeN_liftSPComp_le` / `kdistITreeN_liftSPComp_le`.

## Instances

* `ucFromGameConcurrent_of_sdist` — from the marker `GameSdistBound` that
  `UCFromGame` uses, via `sdistITreeN_liftSPComp_le` →
  `UCEmulatesConcurrentStateful_of_sdistITreeN`.
* `ucFromGameConcurrentK_of_sdist` — Kantorovich variant of the above via
  `kdistITreeN_liftSPComp_le` → `UCEmulatesConcurrentStatefulK_of_kdistITreeN`.
* `ucFromGameConcurrent_of_sdistITreeN` — from a `ConcurrentSdistBound` marker,
  for protocols that *already* live in `StatefulITreeN` (nothing to lift).
* `ucFromGameConcurrentK_of_kdistITreeN` — Kantorovich analogue from a
  `ConcurrentKdistBound` marker.

## Register once, get both siblings

`ucFromGameConcurrent_of_sdist` depends on the marker
`GameSdistBound G_real G_ideal ε` that `UCFromGame`'s canonical instance
`ucFromGame_of_sdist` depends on, so a protocol that registers it obtains both
its single-shot `UCFromGame` and its concurrent `UCFromGameConcurrent` by
`inferInstance`.

## No lift from `UCFromGame`

There is no instance `[UCFromGame G_real G_ideal V ε] → UCFromGameConcurrent …`.
`UCFromGame.uc` is a `UCEmulates` statement, `∀ A, ∃ Sim, sdist … ≤ ε`, whose
simulator is existentially bound, so the same-interface bound
`sdist G_real G_ideal ≤ ε` that the ITreeN metric needs is not recoverable
from it; the concurrent statement is derived from the shared marker instead.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCGame

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open UCMonad UCMonad.ITreeNUC UCMonad.StateTITreeN UCMonad.StateTITreeNCompose
open scoped ENNReal

/-! ## The concurrent/stateful UC statement as a class -/

/-- Emulation of the depth-`n` truncations of `π` and `F` (stateful, `StatefulITreeN S n E`) under
    the fixed handler with error `ε`, against an adversary receiving `(out ⊕ leak) × S`, with a
    simulator of depth `n` as well. The event signature `E`, handler, round budget `n` and state
    `S` are explicit indices fixed by the goal. This compares the two worlds at equal step
    counts, so it is a bounded-depth relation, not UC emulation in Canetti's sense
    (ePrint 2000/067, §3.3.4). -/
class UCFromGameConcurrent {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat) (ε : ℝ≥0∞)
    {hon S out leak : Type}
    (π F : hon → StatefulITreeN S n E (out ⊕ leak)) : Prop where
  uc : UCEmulatesConcurrentStateful handler n ε π F

/-- Kantorovich-bisimulation variant of emulation of depth-`n` truncations (a bounded-depth
    relation at equal step counts, not UC emulation in Canetti's sense, ePrint 2000/067,
    §3.3.4): the per-round metric `kdistITreeN` strictly refines the flattened `sdistITreeN`. -/
class UCFromGameConcurrentK {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat) (ε : ℝ≥0∞)
    {hon S out leak : Type}
    (π F : hon → StatefulITreeN S n E (out ⊕ leak)) : Prop where
  uc : UCEmulatesConcurrentStatefulK handler n ε π F

/-- Every `UCFromGameConcurrentK` (per-round) instance yields a
    `UCFromGameConcurrent` (flattened) one. -/
instance ucFromGameConcurrent_of_K {E : EventSig}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)} {n : Nat} {ε : ℝ≥0∞}
    {hon S out leak : Type} {π F : hon → StatefulITreeN S n E (out ⊕ leak)}
    [UCFromGameConcurrentK handler n ε π F] :
    UCFromGameConcurrent handler n ε π F :=
  ⟨UCEmulatesConcurrentStatefulK_implies_flat handler n UCFromGameConcurrentK.uc⟩

/-! ## Markers for protocols already living in `StatefulITreeN`

For protocols that are *already* `StatefulITreeN` computations (no `SPComp` game
to lift), the concurrent bound is captured directly. -/

/-- Same-interface `sdistITreeN` bound, as a marker so the numeric `ε` flows
    through instance search. -/
class ConcurrentSdistBound {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat) (ε : ℝ≥0∞)
    {hon S out leak : Type}
    (π F : hon → StatefulITreeN S n E (out ⊕ leak)) : Prop where
  bound : sdistITreeN n E handler
    (fun ps : hon × S => π ps.1 ps.2) (fun ps : hon × S => F ps.1 ps.2) ≤ ε

/-- Same-interface `kdistITreeN` (Kantorovich) bound marker. -/
class ConcurrentKdistBound {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat) (ε : ℝ≥0∞)
    {hon S out leak : Type}
    (π F : hon → StatefulITreeN S n E (out ⊕ leak)) : Prop where
  bound : kdistITreeN n E handler
    (fun ps : hon × S => π ps.1 ps.2) (fun ps : hon × S => F ps.1 ps.2) ≤ ε

/-- From an `sdistITreeN` marker, via `UCEmulatesConcurrentStateful_of_sdistITreeN`. -/
instance ucFromGameConcurrent_of_sdistITreeN {E : EventSig}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)} {n : Nat} {ε : ℝ≥0∞}
    {hon S out leak : Type} {π F : hon → StatefulITreeN S n E (out ⊕ leak)}
    [ConcurrentSdistBound handler n ε π F] :
    UCFromGameConcurrent handler n ε π F :=
  ⟨UCEmulatesConcurrentStateful_of_sdistITreeN handler n ConcurrentSdistBound.bound⟩

/-- From a `kdistITreeN` marker, via `UCEmulatesConcurrentStatefulK_of_kdistITreeN`. -/
instance ucFromGameConcurrentK_of_kdistITreeN {E : EventSig}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)} {n : Nat} {ε : ℝ≥0∞}
    {hon S out leak : Type} {π F : hon → StatefulITreeN S n E (out ⊕ leak)}
    [ConcurrentKdistBound handler n ε π F] :
    UCFromGameConcurrentK handler n ε π F :=
  ⟨UCEmulatesConcurrentStatefulK_of_kdistITreeN handler n ConcurrentKdistBound.bound⟩

/-! ## The game reduction ⇒ concurrent UC lift

Reuse `UCFromGame`'s marker `GameSdistBound`.  Transport the `SPComp` games
into `StatefulITreeN` via `liftSPCompK`; the embedding preserves the `sdist`
bound as an `sdistITreeN` / `kdistITreeN` bound. -/

/-- Concurrent UC of the lifted games, from the marker that produces the
    single-shot `UCFromGame`.  Chain: `sdistITreeN_liftSPComp_le` (`sdist` ⇒
    `sdistITreeN` of the lift) → `UCEmulatesConcurrentStateful_of_sdistITreeN`. -/
instance ucFromGameConcurrent_of_sdist {E : EventSig}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)} {n : Nat} {S : Type} {ε : ℝ≥0∞}
    {hon out leak : Type} {G_real G_ideal : hon → SPComp (out ⊕ leak)}
    [GameSdistBound G_real G_ideal ε] :
    UCFromGameConcurrent handler n ε
      (liftSPCompK (S := S) (n := n) (E := E) G_real)
      (liftSPCompK (S := S) (n := n) (E := E) G_ideal) :=
  ⟨UCEmulatesConcurrentStateful_of_sdistITreeN handler n
    (le_trans (sdistITreeN_liftSPComp_le (S := S) handler G_real G_ideal)
      GameSdistBound.bound)⟩

/-- Kantorovich variant of `ucFromGameConcurrent_of_sdist`.  Chain:
    `kdistITreeN_liftSPComp_le` → `UCEmulatesConcurrentStatefulK_of_kdistITreeN`. -/
instance ucFromGameConcurrentK_of_sdist {E : EventSig}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)} {n : Nat} {S : Type} {ε : ℝ≥0∞}
    {hon out leak : Type} {G_real G_ideal : hon → SPComp (out ⊕ leak)}
    [GameSdistBound G_real G_ideal ε] :
    UCFromGameConcurrentK handler n ε
      (liftSPCompK (S := S) (n := n) (E := E) G_real)
      (liftSPCompK (S := S) (n := n) (E := E) G_ideal) :=
  ⟨UCEmulatesConcurrentStatefulK_of_kdistITreeN handler n
    (le_trans (kdistITreeN_liftSPComp_le (S := S) handler G_real G_ideal)
      GameSdistBound.bound)⟩

/-! ## Extraction helpers -/

/-- Extract the concurrent UC statement for a protocol with a
    `UCFromGameConcurrent` instance. -/
theorem ucEmulatesConcurrent_of_UCFromGameConcurrent {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat) {ε : ℝ≥0∞}
    {hon S out leak : Type} (π F : hon → StatefulITreeN S n E (out ⊕ leak))
    [UCFromGameConcurrent handler n ε π F] :
    UCEmulatesConcurrentStateful handler n ε π F :=
  UCFromGameConcurrent.uc

/-- Extract the Kantorovich concurrent UC statement. -/
theorem ucEmulatesConcurrentK_of_UCFromGameConcurrentK {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat) {ε : ℝ≥0∞}
    {hon S out leak : Type} (π F : hon → StatefulITreeN S n E (out ⊕ leak))
    [UCFromGameConcurrentK handler n ε π F] :
    UCEmulatesConcurrentStatefulK handler n ε π F :=
  UCFromGameConcurrentK.uc

/-! ## Validation: one registration ⇒ single-shot and concurrent UC

Given the marker a protocol registers (`GameSdistBound`), both notions are
obtained by `inferInstance`. -/

section Validation

variable {E : EventSig} (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat)
  (S : Type) {hon out leak : Type} {ε : ℝ≥0∞}
  (G_real G_ideal : hon → SPComp (out ⊕ leak))
  [GameSdistBound G_real G_ideal ε]

/-- The concurrent UC statement of the lifted game, by instance search. -/
example :
    UCEmulatesConcurrentStateful handler n ε
      (liftSPCompK (S := S) (n := n) (E := E) G_real)
      (liftSPCompK (S := S) (n := n) (E := E) G_ideal) :=
  (inferInstance : UCFromGameConcurrent handler n ε
    (liftSPCompK (S := S) (n := n) (E := E) G_real)
    (liftSPCompK (S := S) (n := n) (E := E) G_ideal)).uc

/-- Same statement via the extraction helper. -/
example :
    UCEmulatesConcurrentStateful handler n ε
      (liftSPCompK (S := S) (n := n) (E := E) G_real)
      (liftSPCompK (S := S) (n := n) (E := E) G_ideal) :=
  ucEmulatesConcurrent_of_UCFromGameConcurrent handler n _ _

/-- The Kantorovich concurrent statement, by instance search. -/
example :
    UCEmulatesConcurrentStatefulK handler n ε
      (liftSPCompK (S := S) (n := n) (E := E) G_real)
      (liftSPCompK (S := S) (n := n) (E := E) G_ideal) :=
  (inferInstance : UCFromGameConcurrentK handler n ε
    (liftSPCompK (S := S) (n := n) (E := E) G_real)
    (liftSPCompK (S := S) (n := n) (E := E) G_ideal)).uc

/-- The instance context that resolves the single-shot `UCFromGame` (via
    `ucFromGame_of_sdist`) also resolves the concurrent `UCFromGameConcurrent`
    (via `ucFromGameConcurrent_of_sdist`). -/
example (V : Type) :
    UCFromGame G_real G_ideal V ε ∧
    UCFromGameConcurrent handler n ε
      (liftSPCompK (S := S) (n := n) (E := E) G_real)
      (liftSPCompK (S := S) (n := n) (E := E) G_ideal) :=
  ⟨inferInstance, inferInstance⟩

end Validation

end CatCrypt.Crypto.UCGame
