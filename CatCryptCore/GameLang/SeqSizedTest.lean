/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.SeqSized

/-!
# Tests of `Seq.hyp_of_sized`

The hypotheses of a sequence of `dropDead`, `inlineLocal`, `liftIf` and `insertTest` steps follow
from the argument bound of the encoding at its first game.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.SeqSizedTest

open CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig} {I : CvIface} (ρ : ParamVal) (enc : ExportEnc S I)

/-- A sequence of `dropDead`, `inlineLocal`, `liftIf` and `insertTest` steps has its hypotheses
under the argument bound at its first game. -/
example (F : IfSym S) (p : Path) (c : Exp S) {G : Game S I} (hS : enc.ArgsSized G) :
    Seq.Hyp (Sd := Rule.Valid) ρ enc
      [.dropDead [9], .inlineLocal 9, .liftIf F p, .insertTest none p c] G :=
  Seq.hyp_of_sized ρ enc (by simp [Step.keepsSized]) hS

end CatCrypt.GameLang.SeqSizedTest
