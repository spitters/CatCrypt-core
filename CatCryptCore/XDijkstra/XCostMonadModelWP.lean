/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.XDijkstra.XCostMonadModel
public import Std.WP

/-!
# `TickM` as a `WPMonad` of the toolchain's program logic

`TickM σ` is observed by the toolchain's program logic `Std.WP` with assertions
`σ → ℕ → Prop` over the state and a tick counter, and no exception postconditions
(`EStack⟨⟩`). The weakest precondition of `x` at a postcondition `post` holds at the state
`s` and the counter `c` when `post` holds at the value and the final state of the run of
`x` from `s`, with the counter advanced by the ticks of that run. The laws of `pure` and
`bind` hold with equality, and `vcgen` computes the weakest precondition of a `TickM`
program from the `@[spec]` triples of `TickM.tick`, `TickM.get` and `TickM.set`.

A triple `⦃ fun _ c => c = c₀ ⦄ f a ⦃ fun _ _ c => c ≤ c₀ + q ⦄` for all `a` and `c₀` states
that every run of `f` counts at most `q` ticks: it is equivalent to `costBounded q f`
(`costBounded_iff_triple`), and through `costBoundedEquiv` it gives the Kleisli arrow into
the grade `CostM σ q` that forgets to `f` (`toCostM`, `toTickM_toCostM`).

## Main definitions

* `TickM.instWP`, `TickM.instWPMonad`: the observation of `TickM σ` in `Std.WP`.
* `TickM.toCostM`: the arrow into `CostM σ q` of an arrow whose counter triple bounds the
  ticks by `q`.

## Main statements

* `TickM.wp_apply`: the weakest precondition in terms of the run.
* `TickM.Spec.tick`, `TickM.Spec.get`, `TickM.Spec.set`: the `@[spec]` triples.
* `TickM.costBounded_iff_triple`: the counter triple is the cost bound.
* `TickM.toTickM_toCostM`: `toCostM` forgets to the arrow it is built from.
-/

@[expose] public section
set_option autoImplicit false

namespace CatCrypt.XDijkstra

namespace TickM

open Std.WP Lean.Order

variable {σ α β : Type}

/-- The weakest precondition of a `TickM` program over the state and a tick counter: `post`
at the value and final state of the run, with the counter advanced by its ticks. -/
instance instWP : WP (TickM σ α) α (σ → ℕ → Prop) EStack⟨⟩ where
  trans x := PredTrans.mk (fun post _ s c => post (x.run s).1.1 (x.run s).1.2 (c + (x.run s).2))
    fun hpost _ _ _ => hpost _ _ _

/-- The weakest precondition of a `TickM` program, in terms of its run. -/
@[simp] theorem wp_apply (x : TickM σ α) (post : α → σ → ℕ → Prop) (e : EStack⟨⟩)
    (s : σ) (c : ℕ) :
    wp x post e s c = post (x.run s).1.1 (x.run s).1.2 (c + (x.run s).2) := by
  show (PredTrans.mk _ _).apply post e s c = _
  rw [PredTrans.apply_mk]

/-- `TickM σ` is a `WPMonad` over assertions on the state and the tick counter. -/
instance instWPMonad : WPMonad (TickM σ) (σ → ℕ → Prop) EStack⟨⟩ where
  toWP _ := inferInstance
  pure_le_wp_pure _ _ _ := fun _ _ h => by rw [wp_apply]; exact h
  bind_le_wp_bind _ _ _ _ := fun _ _ h => by
    simpa only [wp_apply, run_bind, Nat.add_assoc] using h

/-- `TickM.tick k` advances the counter by `k`. -/
@[spec] theorem Spec.tick (k : ℕ) (post : Unit → σ → ℕ → Prop) (e : EStack⟨⟩) :
    Triple (TickM.tick k : TickM σ Unit) (fun s c => post () s (c + k)) post e :=
  ⟨fun _ _ h => by rw [wp_apply]; exact h⟩

/-- `TickM.get` returns the state and counts no tick. -/
@[spec] theorem Spec.get (post : σ → σ → ℕ → Prop) (e : EStack⟨⟩) :
    Triple (TickM.get : TickM σ σ) (fun s c => post s s c) post e :=
  ⟨fun _ _ h => by rw [wp_apply]; exact h⟩

/-- `TickM.set s'` replaces the state and counts no tick. -/
@[spec] theorem Spec.set (s' : σ) (post : Unit → σ → ℕ → Prop) (e : EStack⟨⟩) :
    Triple (TickM.set s' : TickM σ Unit) (fun _ c => post () s' c) post e :=
  ⟨fun _ _ h => by rw [wp_apply]; exact h⟩

/-- A counter triple of `x` with bound `q` bounds the ticks of every run of `x` by `q`. -/
theorem run_le_of_triple {q : ℕ} {x : TickM σ α}
    (h : ∀ c₀ : ℕ, ⦃ fun _ c => c = c₀ ⦄ x ⦃ fun _ _ c => c ≤ c₀ + q ⦄) (s : σ) :
    (x.run s).2 ≤ q := by
  have := (h 0).le_wp s 0 rfl
  simpa using this

/-- An arrow of `TickM σ` has cost at most `q` iff it satisfies the counter triple with
bound `q` at every input and every initial counter. -/
theorem costBounded_iff_triple {q : ℕ} (f : α → TickM σ β) :
    UCMonad.costBounded q f ↔
      ∀ a c₀, ⦃ fun _ c => c = c₀ ⦄ f a ⦃ fun _ _ c => c ≤ c₀ + q ⦄ := by
  rw [costBounded_iff_run]
  constructor
  · intro h a c₀
    exact ⟨fun s c hc => by subst hc; simpa using h a s⟩
  · intro h a s
    exact run_le_of_triple (h a) s

/-- The Kleisli arrow into `CostM σ q` of an arrow of `TickM σ` whose counter triple bounds
its ticks by `q`, through `costBoundedEquiv`. -/
def toCostM {q : ℕ} (f : α → TickM σ β)
    (h : ∀ a c₀, ⦃ fun _ c => c = c₀ ⦄ f a ⦃ fun _ _ c => c ≤ c₀ + q ⦄) :
    α → CostM σ q β :=
  costBoundedEquiv ⟨f, (costBounded_iff_triple f).mpr h⟩

/-- `toCostM f h` forgets the bound to `f`. -/
@[simp] theorem toTickM_toCostM {q : ℕ} (f : α → TickM σ β)
    (h : ∀ a c₀, ⦃ fun _ c => c = c₀ ⦄ f a ⦃ fun _ _ c => c ≤ c₀ + q ⦄) (a : α) :
    (toCostM f h a).toTickM = f a := rfl

end TickM

end CatCrypt.XDijkstra
