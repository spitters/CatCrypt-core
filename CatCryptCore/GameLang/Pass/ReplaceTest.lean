/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Replace
public import CatCryptCore.GameLang.Pass.SimplifyTest

/-!
# Tests of `replace` on the FDH fixture

The step 10→11 of CryptoVerif's FDH sequence as a `replace`: the test `X = f(pkgen(r), m[u])` of
the `find` branch of the forgery test is replaced by `s = m[u]` under the premise
`X = f(pkgen(r), s)`, the fact of the dominating test. The replacement is checked by the rule set
of the fixture (the injectivity of `f`): both terms rewrite to `s = m[u]` under the premise.

## Main results

* `tRepl`, `mRepl`, `premRepl` — the replaced term, its replacement and the premise.
* `t_replace`, `t_replace_sound` — the pass and its soundness.
* Examples: a replacement whose terms have different normal forms is refused.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.ReplaceTest

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang.SyntaxTest CatCrypt.GameLang.ExactTest CatCrypt.GameLang.SimplifyTest

/-- The replaced term `X = f(pkgen(r), m[u])`. -/
noncomputable def tRepl : Exp fdhSig :=
  .app FdhFn.eq [.var 9 [], .app FdhFn.f [.app FdhFn.pkgen [.var 2 []], .var 5 [.var 8 []]]]

/-- The replacement `s = m[u]`. -/
noncomputable def mRepl : Exp fdhSig := .app FdhFn.eq [.var 7 [], .var 5 [.var 8 []]]

/-- The premise `X = f(pkgen(r), s)`, true. -/
noncomputable def premRepl : PathFacts fdhSig := [(cX, true)]

/-- **Test of `replace`.** The replacement turns the forgery test of game 10 into that of
game 11. -/
theorem t_replace :
    replace fdhRules 2 tRepl mRepl premRepl { fuel := 2 } (fdhGameT fdhOT10) =
      some (fdhGameT fdhOT11) := by
  decide

/-- **Test of `replace_sound`.** Games 10 and 11 realize each other at distance `0`. -/
theorem t_replace_sound (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface) :
    Realizes ((fdhGameT fdhOT10).game ρ enc).sys ((fdhGameT fdhOT11).game ρ enc).sys
      fun _ _ => 0 :=
  replace_sound ρ enc t_replace

/-- A replacement whose terms have different normal forms under the premise is refused: without
the premise, the injectivity of `f` does not apply. -/
example : replace fdhRules 2 tRepl mRepl [] { fuel := 2 } (fdhGameT fdhOT10) = none := by
  decide

end CatCrypt.GameLang.ReplaceTest
