/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.XDijkstra.XCostMonadModelWP

/-!
# Tests for `XCostMonadModelWP`

The `CostM` programs `bump`, `bumpDo` and `readThenTick` of `XDijkstra/Demo.lean` as `TickM`
programs, and a loop with one tick per element of `Fin n`, each specified by a counter triple
that `vcgen` reduces to arithmetic. The triple of the loop gives its cost bound and its
program of the grade `CostM σ n` through `TickM.costBounded_iff_triple` and `TickM.toCostM`.
-/

@[expose] public section
set_option autoImplicit false

namespace CatCrypt.XDijkstra.TickMWPTest

open Std.WP

set_option experimental.vcgen true

/-- Two ticks around an increment of the state, as a chain of binds. -/
def bump : TickM ℕ Unit :=
  TickM.tick 1 >>= fun _ => (TickM.get >>= fun s => TickM.set (s + 1)) >>= fun _ => TickM.tick 2

/-- `bump` in `do` notation. -/
def bumpDo : TickM ℕ Unit := do
  TickM.tick 1
  let s ← TickM.get
  TickM.set (s + 1)
  TickM.tick 2

/-- Read the state, count one tick, return the successor of the state. -/
def readThenTick : TickM ℕ ℕ := do
  let s ← TickM.get
  TickM.tick 1
  let r := s + 1
  return r

/-- One tick per element of `Fin n`. -/
def tickLoop {σ : Type} (n : ℕ) : TickM σ Unit := do
  for _ in List.finRange n do
    TickM.tick 1

/-- `bump` takes the state `n` to `n + 1` and counts at most three ticks. -/
theorem bump_triple (n c₀ : ℕ) :
    ⦃ fun s c => s = n ∧ c = c₀ ⦄ bump ⦃ fun _ s c => s = n + 1 ∧ c ≤ c₀ + 3 ⦄ := by
  vcgen [bump]
  all_goals grind

/-- `bumpDo` takes the state `n` to `n + 1` and counts at most three ticks. -/
theorem bumpDo_triple (n c₀ : ℕ) :
    ⦃ fun s c => s = n ∧ c = c₀ ⦄ bumpDo ⦃ fun _ s c => s = n + 1 ∧ c ≤ c₀ + 3 ⦄ := by
  vcgen [bumpDo]
  all_goals grind

/-- `readThenTick` returns the successor of the state, keeps the state and counts at most
one tick. -/
theorem readThenTick_triple (n c₀ : ℕ) :
    ⦃ fun s c => s = n ∧ c = c₀ ⦄ readThenTick
      ⦃ fun r s c => r = n + 1 ∧ s = n ∧ c ≤ c₀ + 1 ⦄ := by
  vcgen [readThenTick]
  all_goals grind

/-- `tickLoop n` counts at most `n` ticks. -/
theorem tickLoop_triple {σ : Type} (n c₀ : ℕ) :
    ⦃ fun _ c => c = c₀ ⦄ (tickLoop n : TickM σ Unit) ⦃ fun _ _ c => c ≤ c₀ + n ⦄ := by
  vcgen [tickLoop] invariants
  · fun pref _ _ _ c => c = c₀ + pref.length
  all_goals grind

/-- `tickLoop n` has cost at most `n`, from its counter triple. -/
theorem tickLoop_costBounded {σ : Type} (n : ℕ) :
    UCMonad.costBounded n (fun (_ : Unit) => (tickLoop n : TickM σ Unit)) :=
  (TickM.costBounded_iff_triple _).mpr fun _ c₀ => tickLoop_triple n c₀

/-- `tickLoop n` as a program of the grade `CostM σ n`. -/
def tickLoopCost {σ : Type} (n : ℕ) : CostM σ n Unit :=
  TickM.toCostM (fun (_ : Unit) => (tickLoop n : TickM σ Unit))
    (fun _ c₀ => tickLoop_triple n c₀) ()

end CatCrypt.XDijkstra.TickMWPTest
