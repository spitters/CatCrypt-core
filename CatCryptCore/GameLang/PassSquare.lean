/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Refinement.WRPUpToStep
public import CatCryptCore.Crypto.UCTransparentLevel
public import CatCryptCore.GameLang.Seq

/-!
# Passes of the game language as squares of the level of realization

The level of realization `realizesLevel E O` (core `Crypto/UCTransparentLevel.lean`) has the
systems of interface `(E, O)` as programs and `Realizes R I b` as the square of grade `b` from `R`
down to `I`; its grades are bounds `(ζ : Type) → Env … ζ → ℝ≥0∞` under pointwise addition and
order. The level `gameRealizesLevel S I ρ enc` has the games of the game language as programs
and the square of `realizesLevel` between their systems as squares. It is registered with
`@[graded_level]`, so that the generic graded tactics `wrp_upto_vcomp`, `wrp_steps_upto` and
`wrp_hybrid_upto` (core `Refinement/WRPUpToStep.lean`) apply at a goal
`Realizes (G.game ρ enc).sys (G'.game ρ enc).sys b`, with games as the intermediate programs of a
hybrid. The comparison of grades `wrp_upto_arith` is extended to bounds by the pointwise order
and the pointwise sum and zero.

A certified pass (`PassCert`, core `GameLang/Seq.lean`) gives the square of this level from the
real game down to the game the pass returns, at the bound of the pass (`PassCert.sq`); a chain of
passes is a vertical chain of such squares.

## Main definitions

* `gameRealizesLevel S I ρ enc`: the level of realization at the games.

## Main results

* `PassCert.sq`: a certified pass gives a square of `gameRealizesLevel` at the bound of the pass.

Examples, including two chains of the game-language tests replayed by the generic tactics, are in
`CatCrypt.GameLang.PassSquareTest`.

## Search words

graded level, realization, game hop, pass soundness, certified pass, square, hybrid argument,
pointwise bound, environment bound, game sequence
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
  CatCrypt.Refinement.WRPGradedLevel
open scoped ENNReal

/-- **The level of realization at the games** of signature `S` and interface `I`, at the
valuation `ρ` and the encoding `enc`: a program is a game, and the square of grade `b` from `G`
down to `G'` is `Realizes (G.game ρ enc).sys (G'.game ρ enc).sys b`, the square of
`realizesLevel` between the systems of the two games. The laws are those of `realizesLevel`. -/
def gameRealizesLevel (S : CvSig) (I : CvIface) (ρ : ParamVal) (enc : ExportEnc S I) :
    GradedLevel (fun _ _ : Unit => Game S I) (CvBound I) where
  Sq b G G' := Realizes (G.game ρ enc).sys (G'.game ρ enc).sys b
  id G := realizes_self (G.game ρ enc).sys
  mono h hb := h.mono fun ζ => hb ζ
  vcomp h₁ h₂ := h₁.trans h₂

attribute [graded_level] gameRealizesLevel

variable {S : CvSig} {I : CvIface}

/-- **A certified pass is a square of the level of realization**: from a well-formed game down
to the game the pass returns, at the bound of the pass, under its hypothesis. -/
theorem PassCert.sq (c : PassCert S I) (ρ : ParamVal) (enc : ExportEnc S I) {G G' : Game S I}
    (hG : G.WF) (hH : c.Hyp ρ enc G) (h : c.pass G = some G') :
    (gameRealizesLevel S I ρ enc).Sq (a := ()) (b := ()) (c.bound ρ enc G) G G' :=
  c.sound ρ enc hG hH h

end CatCrypt.GameLang

end

/-! ## Comparison of pointwise bounds -/

public meta section

/-- The comparison `e ≤ ε` of bounds, functions into an ordered monoid: by the pointwise order
and the pointwise sum and zero, at each state type and environment, closed by the comparison of
the values. It fails when it does not close the goal, so that the comparison of the values
applies to a goal that is not a comparison of functions. -/
macro_rules
  | `(tactic| wrp_upto_arith) =>
    `(tactic| (
      refine Pi.le_def.2 fun _ => Pi.le_def.2 fun _ => ?_
      try simp only [Pi.add_apply, Pi.zero_apply]
      wrp_upto_arith
      done))

end
