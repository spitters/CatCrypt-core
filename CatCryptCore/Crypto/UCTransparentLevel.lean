/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Refinement.WRPGradedLevel
public import CatCryptCore.Crypto.UCTransparentMulti

/-!
# The graded level of reactive systems

Reactive systems `Sys τ E O` over a fixed interface `(E, O)`, of any state type, with realization
`Realizes R I b` as squares form a graded level: the square of grade `b` has the system `R` on
top and the system `I` at the bottom. Grades are bounds depending on the state type `ζ` of the
environment and on the environment, `(ζ : Type) → Env (Strat ζ E O) ζ → ℝ≥0∞`, under pointwise
addition and the pointwise order. A chain of game hops `R₀, R₁, …, Rₙ` is a vertical chain of
this level.

## Main definitions

* `realizesLevel E O`: the graded level of systems with interface `(E, O)`.

## Main results

* `realizes_self`: a system realizes itself at bound `0`.

## Search words

graded level, realization, reactive system, game hop, hybrid argument, transitivity of
realization, environment bound
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
  CatCrypt.Refinement.WRPGradedLevel
open scoped ENNReal

/-- A system realizes itself at distance `0`. -/
theorem realizes_self {τ E O : Type} (X : Sys τ E O) : Realizes X X (fun _ _ => 0) :=
  fun _ => DistC.refl _

/-- The graded level of reactive systems with interface `(E, O)` on a single object: a program is
a system of some state type, and the square of grade `b` with top `R` and bottom `I` is
`Realizes R I b`. -/
def realizesLevel (E O : Type) :
    GradedLevel (fun _ _ : Unit => Σ τ : Type, Sys τ E O)
      ((ζ : Type) → Env (Strat ζ E O) ζ → ℝ≥0∞) where
  Sq b R I := Realizes R.2 I.2 b
  id R := realizes_self R.2
  mono h hb := fun ζ => (h ζ).mono (hb ζ)
  vcomp h₁ h₂ := Realizes.trans h₁ h₂

end CatCrypt.Crypto.UCTransparent
