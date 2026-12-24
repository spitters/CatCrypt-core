/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Core.Code
public import CatCryptCore.Crypto.Advantage
public import CatCryptCore.Crypto.HybridArgument
public import CatCryptCore.Crypto.ForkingLemma
import CatCryptCore.Tactics.AutoDispatchExt
import CatCryptCore.Tactics.VC

/-!
# Doubling pseudorandom generators

A doubling PRG expands one seed into two seeds; its security game compares the expansion of a
uniform seed with two independent uniform seeds. The node PRG of a GGM tree is an instance.

## Main definitions

* `PRGScheme` — a doubling PRG over a finite seed type.
* `PRG_Real`, `PRG_Ideal`, `PRG_Adv` — the real and ideal games and the distinguishing
  advantage.

## Main results

* `PRG_Real_isPure`, `PRG_Ideal_isPure` — both games are pure.

## References

* [Goldreich, Goldwasser, Micali — How to Construct Random Functions, JACM 1986]
-/

@[expose] public section

namespace CatCrypt.Crypto.FAEST

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open scoped ENNReal

/-! ## PRG Scheme -/

/-- Abstract pseudorandom generator (doubling PRG).
    Expands one seed into two child seeds. -/
structure PRGScheme where
  /-- Seed type -/
  Seed : Type
  [instFin : Fintype Seed]
  [instNe : Nonempty Seed]
  [instDecEq : DecidableEq Seed]
  /-- Expansion function: one seed → two children (left, right) -/
  expand : Seed → Seed × Seed

attribute [instance] PRGScheme.instFin PRGScheme.instNe PRGScheme.instDecEq

/-! ## PRG Security Game -/

/-- PRG real game: expand a random seed. -/
noncomputable def PRG_Real (prg : PRGScheme) : SPComp (prg.Seed × prg.Seed) := do
  let s ← SPComp.sample prg.Seed
  SPComp.pure (prg.expand s)

/-- PRG ideal game: two independent random seeds. -/
noncomputable def PRG_Ideal (prg : PRGScheme) : SPComp (prg.Seed × prg.Seed) := do
  let s₀ ← SPComp.sample prg.Seed
  let s₁ ← SPComp.sample prg.Seed
  SPComp.pure (s₀, s₁)

/-- PRG distinguishing advantage. -/
noncomputable def PRG_Adv (prg : PRGScheme) (A : prg.Seed × prg.Seed → SPComp Bool) : ℝ≥0∞ :=
  AdvantageA (PRG_Real prg) (PRG_Ideal prg) A

/-- PRG real game is pure. -/
theorem PRG_Real_isPure (prg : PRGScheme) : SPComp.IsPure (PRG_Real prg) := by
  ssprove_ispure [PRG_Real]

/-- PRG ideal game is pure. -/
theorem PRG_Ideal_isPure (prg : PRGScheme) : SPComp.IsPure (PRG_Ideal prg) := by
  ssprove_ispure [PRG_Ideal]

end CatCrypt.Crypto.FAEST
