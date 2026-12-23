/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public meta import CatCryptCore.GameLang.Pass.RemoveAssignArg
public meta import CatCryptCore.Crypto.CryptoVerifLogic.Import.HPKEBase.Games_1_9
public import CatCryptCore.GameLang.Pass.RemoveAssignArg
public import CatCryptCore.Crypto.CryptoVerifLogic.Import.HPKEBase.Games_1_9

/-!
# `removeAssignArg` on HPKE Base game 3

The 20-step list from game 3 to game 4 of the HPKE Base trace, apart from the other tests of
`removeAssignArg` because its kernel check exceeds the memory of one Lean worker (3.4-4.4 GB).
The check is therefore compiled evaluation (`native_decide`); no security theorem depends on this hop.

## Main results

* `hpkeCvRmSteps₃_run`: the checker accepts HPKE Base 3 → 4 at the closed instance.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.HPKEBase

open CatCrypt.GameLang

/-- `remove assignments` from game 3 to game 4 of the HPKE Base trace: the local definitions
inlined, and the definitions `45` to `49`, read at the indices found by `find`s, replaced by their
terms. -/
def hpkeCvRmSteps₃ (P : HpkeCvPrims) (N Qdperuser Qcperuser : ℕ) :
    List (Step (hpkeCvSig P) (hpkeCvIface P N Qdperuser Qcperuser)) :=
  [.inlineLocal 28, .inlineLocal 36, .inlineLocal 42, .inlineLocal 37, .inlineLocal 40,
   .inlineLocal 26, .inlineLocal 25, .removeAssignArg 47 none, .removeAssignArg 49 none,
   .removeAssignArg 48 none, .removeAssignArg 46 none, .removeAssignArg 45 none,
   .inlineLocal 7, .inlineLocal 14, .inlineLocal 15, .inlineLocal 18, .inlineLocal 20,
   .inlineLocal 34, .inlineLocal 13, .exactHop (hpkeCvG₄ P N Qdperuser Qcperuser)]

/-- **The checker accepts `remove assignments` from HPKE Base game 3 to game 4**, evaluated by
compiled code at the closed instance. -/
theorem hpkeCvRmSteps₃_run :
    Seq.run (hpkeCvRmSteps₃ hpkeCvPrims₀ 0 0 0) (hpkeCvG₃ hpkeCvPrims₀ 0 0 0) =
      some (hpkeCvG₄ hpkeCvPrims₀ 0 0 0) := by
  native_decide

end CatCrypt.Crypto.CryptoVerifLogic.Import.HPKEBase
