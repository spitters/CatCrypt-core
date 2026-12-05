/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.SplitDraw
public import CatCryptCore.GameLang.Seq

/-!
# The step `splitDraw`

The certified pass and the step of the checker for `splitDraw Y x xs` (`GameLang/Pass/SplitDraw`):
every draw `x <-R T` of the type of tuples of the split `Y` becomes the draws of the components
`xs` followed by `x <- tuple(xs[ĩ])`. The hypothesis is that the encoding gives every declaration
its arguments, and the bound is `0` (`splitDraw_sound`).

## Main definitions

* `PassCert.splitDraw` — the certified pass.
* `Step.splitDraw` — the step, CryptoVerif's `random_split_n` at the draws of `x`.

## Main results

* `Step.splitDraw_run`, `Step.splitDraw_bound` — the checker and the bound at the step.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent

variable {S : CvSig} {I : CvIface}

/-- The certified pass of `splitDraw Y x xs`: hypothesis the sized encoded arguments, bound `0`
(`splitDraw_sound`). -/
def PassCert.splitDraw (Y : Lib.SplitSyms S) (x : Var) (xs : List Var) : PassCert S I where
  pass := GameLang.splitDraw Y x xs
  Hyp _ enc G := enc.ArgsSized G
  bound _ _ _ _ _ := 0
  sound ρ enc _ _ hG hH hs := splitDraw_sound ρ enc Y hG hH hs

namespace Step

variable {Sd : Exp S → Exp S → PathFacts S → Prop}

/-- **The step `splitDraw Y x xs`**: CryptoVerif's `random_split_n` at the draws of `x`, the
components drawn into `xs`. -/
def splitDraw (Y : Lib.SplitSyms S) (x : Var) (xs : List Var) : Step S I Sd :=
  .cert (.splitDraw Y x xs)

/-- The checker at the step `splitDraw`: the unfolding of `Step.run` at the step. -/
theorem splitDraw_run (Y : Lib.SplitSyms S) (x : Var) (xs : List Var) (G : Game S I) :
    (splitDraw (Sd := Sd) Y x xs).run G =
      (GameLang.splitDraw Y x xs G).bind fun G' => if G'.wfB then some G' else none :=
  rfl

/-- The bound of the step `splitDraw` is `0`: the unfolding of `Step.bound` at the step. -/
theorem splitDraw_bound (ρ : ParamVal) (enc : ExportEnc S I) (Y : Lib.SplitSyms S) (x : Var)
    (xs : List Var) (G : Game S I) :
    (splitDraw (Sd := Sd) Y x xs).bound ρ enc G = fun _ _ => 0 :=
  rfl

end Step

end CatCrypt.GameLang
