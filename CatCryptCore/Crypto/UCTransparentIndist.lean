/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCTransparent

@[expose] public section
set_option autoImplicit false

/-!
# `Indist`: the game-language name of `UCTransparent.Realizes`

`CatCrypt.Crypto.UCTransparent.Realizes R I bound` states that for every environment state type
`ζ` the view maps of the systems `R` and `I` are at concrete distance `bound ζ`. In the game
language, in the model of CryptoVerif games and in Squirrel logic the same statement reads as
indistinguishability of two systems at a bound; `Indist` is that reading. It is a reducible
abbreviation, so a statement written with `Indist` and a statement written with `Realizes` are
the same term up to reducible unfolding, and every lemma about `Realizes` applies to `Indist`
without a bridge.
-/

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Crypto.UCConcrete
open scoped ENNReal

variable {τ υ E O : Type}

/-- Indistinguishability of the systems `R` and `I` at the bound `bound`: `Realizes R I bound`. -/
abbrev Indist (R : Sys τ E O) (I : Sys υ E O)
    (bound : (ζ : Type) → Env (Strat ζ E O) ζ → ℝ≥0∞) : Prop :=
  Realizes R I bound

end CatCrypt.Crypto.UCTransparent
