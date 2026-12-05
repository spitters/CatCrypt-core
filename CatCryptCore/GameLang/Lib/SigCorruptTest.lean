/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.SigCorrupt
/-!
# Tests of the signature games with corruption of the library

The corruption equivalence of the library is an equivalence of side packages, so it enters the
`crypto` step: it realizes its replications at its bound in the theory of keyed games
(`CvEquiv.realizes`). The tests state that realization, read the left side as the replication of
the one-shot real game, read the bound at `strong = false` as the EUF-CMA advantage, state
`suf_cma` as the instance at `strong = true` and the grade `0` of `corrupt`, where the replication
has no instance of `corrupt`, and state that after corruption the conditional check is the
verification.

## Main results

* `t_sigCorruptLib_realizes` — the equivalence realizes its replications at the unforgeability
  advantage of the reduction of the cut adversary.
* `t_sigCorruptLib_lhs` — the left side at a grade is the replication of the one-shot real game.
* `t_ufcmaCorrupt_bound` — at `strong = false` the bound is the EUF-CMA advantage.
* `t_sufcma_realizes` — at `strong = true` and the grade `0` of `corrupt`: no instance of
  `corrupt`, and the realization at the SUF-CMA advantage.
* `t_ccheck_corrupted` — after corruption the conditional check is the verification.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.SigCorruptTest

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.Signatures
open CatCrypt.GameLang.Lib
open scoped ENNReal

variable {S : CvSig} {Msg PK SK Sig : Type} [DecidableEq Msg] [DecidableEq Sig] [Inhabited Msg]
  [Inhabited Sig] {P : PSigScheme Msg PK SK Sig} [P.Deterministic]

/-- **The corruption equivalence realizes its replications** at the unforgeability advantage of
the reduction of the cut adversary, at every grade equal to the replication parameters. -/
theorem t_sigCorruptLib_realizes {strong : Bool} (Y : SigCorruptSyms S P strong)
    (nq : SigCorruptOp → ParamId) (hnq : Function.Injective nq) (dflt : List (Val S))
    (q : SigCorruptOp → ℕ) (ρ : ParamVal) (hρ : ∀ o, ρ (nq o) = q o) :
    (gameTheory _ _).Realizes (((sigCorruptLib Y nq hnq dflt).lhs q).repl ρ dflt)
      (((sigCorruptLib Y nq hnq dflt).rhs q).repl ρ dflt)
      fun B => sigCmaAdvantage P strong (sigCorruptLibRed Y (B.cap q Prod.fst dflt)) :=
  (sigCorruptLib Y nq hnq dflt).realizes q ρ hρ

/-- The left side of the corruption equivalence at a grade is the replication of the one-shot
real game. -/
theorem t_sigCorruptLib_lhs {strong : Bool} (Y : SigCorruptSyms S P strong)
    (nq : SigCorruptOp → ParamId) (hnq : Function.Injective nq) (dflt : List (Val S))
    (q : SigCorruptOp → ℕ) :
    (sigCorruptLib Y nq hnq dflt).lhs q = (sigCorruptReal Y).reuse q 0 nq :=
  rfl

/-- At `strong = false` (`uf_cma_corrupt`) the bound of the corruption equivalence is the EUF-CMA
advantage of the reduction. -/
theorem t_ufcmaCorrupt_bound (Y : SigCorruptSyms S P false) (nq : SigCorruptOp → ParamId)
    (hnq : Function.Injective nq) (dflt : List (Val S)) (q : SigCorruptOp → ℕ)
    (B : OracleAdv (SigCorruptOp × List (Val S)) (List (Val S)) Bool) :
    (sigCorruptLib Y nq hnq dflt).bound q B =
      eufcmaAdvantage P.toSigScheme (toEUFAdversary (sigCorruptLibRed Y B)) :=
  rfl

/-- **`suf_cma` as an instance.** At `strong = true` and a grade with no call of `corrupt`, the
replication has no instance of `corrupt`, and the corruption equivalence realizes its
replications at the SUF-CMA advantage of the reduction of the cut adversary. -/
theorem t_sufcma_realizes (Y : SigCorruptSyms S P true) (nq : SigCorruptOp → ParamId)
    (hnq : Function.Injective nq) (dflt : List (Val S)) (q : SigCorruptOp → ℕ) (ρ : ParamVal)
    (hρ : ∀ o, ρ (nq o) = q o) (hq : q .corrupt = 0) (av : AvailMap) (j : ℕ) :
    ((sigCorruptLib Y nq hnq dflt).lhs q).inst? ρ av .corrupt [j] = none ∧
      (gameTheory _ _).Realizes (((sigCorruptLib Y nq hnq dflt).lhs q).repl ρ dflt)
        (((sigCorruptLib Y nq hnq dflt).rhs q).repl ρ dflt)
        fun B => sufcmaAdvantage P.toSigScheme
          (sufcma_of_eufcma (toEUFAdversary (sigCorruptLibRed Y (B.cap q Prod.fst dflt)))) :=
  ⟨sigCorrupt_inst?_corrupt Y false q nq ρ ((hρ _).trans hq) av j,
    (sigCorruptLib Y nq hnq dflt).realizes q ρ hρ⟩

omit [Inhabited Msg] [Inhabited Sig] in
/-- After corruption the conditional check is the verification. -/
theorem t_ccheck_corrupted {strong : Bool} (Y : SigCorruptSyms S P strong) (f l m s : Val S)
    (hf : Y.flagOf f = true) (p : PK) :
    S.interp Y.ccheckFn [f, l, Y.pkVal p, m, s] = S.interp Y.verifyFn [Y.pkVal p, m, s] := by
  rw [Y.interp_ccheck, Y.interp_verify, hf, sigCheckAns_corrupted]

end CatCrypt.GameLang.SigCorruptTest
