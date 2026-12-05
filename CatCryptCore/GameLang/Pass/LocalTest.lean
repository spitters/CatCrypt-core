/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Local
public import CatCryptCore.GameLang.Pass.ExactTest

/-!
# Tests of insertion, local inlining and use of a variable on the FDH fixture

`insertAssign` of `X <- hash(hk, m')` before the forgery test, `useVar` of `X` in the condition
of the test, `inlineLocal` of `X` back into the condition, and refused cases.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.LocalTest

open CatCrypt.GameLang.SyntaxTest CatCrypt.GameLang.ExactTest

/-- The forgery test with `X <- hash(hk, m')` (`X = 9`) and `X` read in its condition. -/
noncomputable def fdhOTU : Body fdhSig (ImpSig.empty fdhSig) :=
  .assign 9 (.app FdhFn.hash [.var 0 [], .var 6 []]) <|
  .ite (.app FdhFn.eq [.app FdhFn.f [.var 3 [], .var 7 []], .var 9 []])
    (.find (.cons [(8, 1)] [(5, [.var 8 []])] (.app FdhFn.eq [.var 6 [], .var 5 [.var 8 []]])
      .yield .nil) (.abort FdhEvName.forge))
    .yield

/-- `insertAssign` places `X <- hash(hk, m')` before the forgery test. -/
example : insertAssign (some 1) [1] 9 (.app FdhFn.hash [.var 0 [], .var 6 []])
    (fdhGameT fdhOT) = some (fdhGameT fdhOTX) := by decide

/-- `insertAssign` refuses a variable that the body already defines. -/
example : insertAssign none [1] 3 (.app FdhFn.pkgen [.var 2 []]) fdhGame = none := by decide

/-- `useVar` replaces `hash(hk, m')` in the condition by `X`. -/
example : useVar 9 (.app FdhFn.hash [.var 0 [], .var 6 []]) (fdhGameT fdhOTX) =
    some (fdhGameT fdhOTU) := by decide

/-- `inlineLocal` replaces the read of `X` by its definition and removes the definition. -/
example : inlineLocal 9 (fdhGameT fdhOTU) = some (fdhGameT fdhOT) := by decide

/-- `inlineLocal` refuses `sk`, which another oracle reads. -/
example : inlineLocal 4 fdhGame = none := by decide

end CatCrypt.GameLang.LocalTest
