/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.PRF
public import CatCryptCore.GameLang.Lib.DDH
public import CatCryptCore.GameLang.Lib.AEAD
public import CatCryptCore.GameLang.Lib.KEMCPA
public import CatCryptCore.GameLang.Lib.XOR
/-!
# Tests of the games of the library

The equivalences of the library are equivalences of side packages, so they enter the `crypto`
step: each realizes its replications at its bound in the theory of keyed games
(`CvEquiv.realizes`). The tests state that realization for the PRF and DDH equivalences, read
the sides of an equivalence as replications of one-shot games, read the replication of the
one-shot DDH game as the package of its side, and evaluate the bound of the one-time pad past
one call.

## Main results

* `t_prfLib_realizes`, `t_ddhLib_realizes` — the PRF and DDH equivalences realize their
  replications at the PRF and DDH advantages of the reductions of the cut adversaries.
* `t_prfLib_lhs`, `t_ddhReal_reuse` — the sides as replications.
* `t_xorLib_bound_two` — the bound of the one-time pad at two calls is `1`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.LibTest

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.SquirrelLogic
open CatCrypt.Crypto.Assumptions CatCrypt.Crypto.PRPPRF CatCrypt.GameLang.Lib
open scoped ENNReal

variable {S : CvSig}

/-- **The PRF equivalence realizes its replications** at the PRF advantage of the reduction of
the cut adversary, at every grade admitted by the replication parameter. -/
theorem t_prfLib_realizes {Off D R K : Type} [DecidableEq Off] [DecidableEq D] [Fintype R]
    [Nonempty R] [Fintype K] [Nonempty K] {F : K → Off × D → R} (Y : PrfSyms S Off D R K F)
    (nq : ParamId) (dflt : List (Val S)) (q : Unit → ℕ) (ρ : ParamVal) (hρ : ∀ o, ρ nq = q o) :
    (gameTheory _ _).Realizes (((prfLib Y nq dflt).lhs q).repl ρ dflt)
      (((prfLib Y nq dflt).rhs q).repl ρ dflt)
      fun B => PRF_q_Advantage F (prfRed Y (B.cap q Prod.fst dflt)) :=
  (prfLib Y nq dflt).realizes q ρ hρ

/-- **The DDH equivalence realizes its replications** at the DDH advantage of the reduction of
the cut adversary. -/
theorem t_ddhLib_realizes {X W : Type} [Fintype X] [Nonempty X] [SampleableType W]
    {priv pub : X → W} {ecdh : W → W → W} (Y : DdhSyms S X W priv pub ecdh)
    (nq : DHVar → ParamId) (hnq : Function.Injective nq) (dflt : List (Val S))
    (q : DHVar → ℕ) (ρ : ParamVal) (hρ : ∀ o, ρ (nq o) = q o) :
    (gameTheory _ _).Realizes (((ddhLib Y nq hnq dflt).lhs q).repl ρ dflt)
      (((ddhLib Y nq hnq dflt).rhs q).repl ρ dflt)
      fun B => DDH_Advantage (expDDH X priv pub ecdh)
        (ddhOfOracle (ddhRed Y (B.cap q Prod.fst dflt))) :=
  (ddhLib Y nq hnq dflt).realizes q ρ hρ

/-- The left side of the PRF equivalence at a grade is the replication of the one-shot real
game. -/
theorem t_prfLib_lhs {Off D R K : Type} [DecidableEq Off] [DecidableEq D] [Fintype R]
    [Nonempty R] [Fintype K] [Nonempty K] {F : K → Off × D → R} (Y : PrfSyms S Off D R K F)
    (nq : ParamId) (dflt : List (Val S)) (q : Unit → ℕ) :
    (prfLib Y nq dflt).lhs q = (prfReal Y).reuse q 0 fun _ => nq :=
  rfl

/-- The replication of the one-shot real DDH game is the package of the real DDH side. -/
theorem t_ddhReal_reuse {X W : Type} [Fintype X] [Nonempty X] [SampleableType W]
    {priv pub : X → W} {ecdh : W → W → W} (Y : DdhSyms S X W priv pub ecdh)
    (nq : DHVar → ParamId) (q : DHVar → ℕ) :
    (ddhReal Y).reuse q 0 nq = (ddhRealSide Y).toPkg ddhOps ddhArgTy nq q :=
  Side.reuse_game _ _ _ q nq

/-- The bound of the one-time pad at the grade of two calls is `1`: with two calls the sums of
the answers tell the sides apart. -/
theorem t_xorLib_bound_two {X : Type} [Fintype X] [Nonempty X] [AddGroup X] (Y : XorSyms S X)
    (nq : ParamId) (dflt : List (Val S))
    (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool) :
    (xorLib Y nq dflt).bound (fun _ => 2) B = 1 := by
  show (if (2 : ℕ) ≤ 1 then (0 : ℝ≥0∞) else 1) = 1
  simp

end CatCrypt.GameLang.LibTest
