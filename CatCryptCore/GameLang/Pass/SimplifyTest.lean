/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Simplify
public import CatCryptCore.GameLang.Pass.ExactTest

/-!
# Tests of `simplify` on the FDH fixture

The step 10→11 of CryptoVerif's FDH sequence: under the fact `X = f(pkgen(r), s)`, the test
`X = f(pkgen(r), m[u])` of a `find` branch becomes `s = m[u]`, by the injectivity of `f` as a rule
with a premise. Pruning of tests the facts decide, and a refused case.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.SimplifyTest

open CatCrypt.GameLang.SyntaxTest CatCrypt.GameLang.ExactTest

/-- The metavariable `v` of a rule. -/
noncomputable abbrev mv (v : Var) : Exp fdhSig := .var v []

/-- Injectivity of `f` in its second argument, as a rule with a premise:
`x = f(k, b) → a = b` when `x = f(k, a)`. The fixture interprets every function symbol by a
constant, so both sides have the same value there. -/
noncomputable def fInjRule : Rule fdhSig where
  lhs := .app FdhFn.eq [mv 100, .app FdhFn.f [mv 101, mv 103]]
  rhs := .app FdhFn.eq [mv 102, mv 103]
  prem := [(.app FdhFn.eq [mv 100, .app FdhFn.f [mv 101, mv 102]], true)]
  sound _ _ := rfl

/-- The rule set of the tests: the injectivity of `f`. -/
noncomputable def fdhRules : RuleSet fdhSig where
  rules := [fInjRule]
  known := []
  known_sound _ h := by cases h

/-- The rule set without rules: pruning by the facts only. -/
noncomputable def noRules : RuleSet fdhSig where
  rules := []
  known := []
  known_sound _ h := by cases h

/-- `X = f(pkgen(r), s)`, with `X = 9`. -/
noncomputable def cX : Exp fdhSig :=
  .app FdhFn.eq [.var 9 [], .app FdhFn.f [.app FdhFn.pkgen [.var 2 []], .var 7 []]]

/-- The forgery test with the test `X = f(pkgen(r), m[u])` in its `find` branch. -/
noncomputable def fdhOT10 : Body fdhSig (ImpSig.empty fdhSig) :=
  .assign 9 (.app FdhFn.hash [.var 0 [], .var 6 []]) <|
  .ite cX
    (.find (.cons [(8, 1)] [(5, [.var 8 []])] (.app FdhFn.eq [.var 6 [], .var 5 [.var 8 []]])
        (.ite (.app FdhFn.eq [.var 9 [], .app FdhFn.f [.app FdhFn.pkgen [.var 2 []],
            .var 5 [.var 8 []]]])
          (.abort FdhEvName.forge) .yield) .nil)
      (.abort FdhEvName.forge))
    .yield

/-- The forgery test with the test of the branch simplified to `s = m[u]`. -/
noncomputable def fdhOT11 : Body fdhSig (ImpSig.empty fdhSig) :=
  .assign 9 (.app FdhFn.hash [.var 0 [], .var 6 []]) <|
  .ite cX
    (.find (.cons [(8, 1)] [(5, [.var 8 []])] (.app FdhFn.eq [.var 6 [], .var 5 [.var 8 []]])
        (.ite (.app FdhFn.eq [.var 7 [], .var 5 [.var 8 []]]) (.abort FdhEvName.forge) .yield)
        .nil)
      (.abort FdhEvName.forge))
    .yield

/-- The step 10→11: injectivity of `f` under the fact of the dominating test. -/
example : simplify fdhRules { fuel := 2 } (fdhGameT fdhOT10) = some (fdhGameT fdhOT11) := by
  decide

/-- A test decided true by the dominating test is replaced by its first branch. -/
example : Body.simp noRules 2 []
    (.ite cX (.ite cX (.abort FdhEvName.forge) .yield) .yield : Body fdhSig (ImpSig.empty fdhSig)) =
    .ite cX (.abort FdhEvName.forge) .yield := by
  decide

/-- A test decided false by the dominating test is replaced by its second branch. -/
example : Body.simp noRules 2 []
    (.ite cX .yield (.ite cX (.abort FdhEvName.forge) .yield) : Body fdhSig (ImpSig.empty fdhSig)) =
    .ite cX .yield .yield := by
  decide

/-- A write of `X` drops the facts about it: the second test is kept. -/
example : Body.simp noRules 2 []
    (.ite cX (.assign 9 (.var 7 []) (.ite cX (.abort FdhEvName.forge) .yield)) .yield :
      Body fdhSig (ImpSig.empty fdhSig)) =
    .ite cX (.assign 9 (.var 7 []) (.ite cX (.abort FdhEvName.forge) .yield)) .yield := by
  decide

/-- `simplify` refuses the initial FDH game: no rule applies and no test is decided. -/
example : simplify fdhRules { fuel := 2 } fdhGame = none := by decide

/-- A rule with a false premise: `f(a, b) → f(b, a)` when `a = b` is false. The fixture
interprets every function symbol by a constant, so both sides have the same value there. -/
noncomputable def fSwapRule : Rule fdhSig where
  lhs := .app FdhFn.f [mv 100, mv 101]
  rhs := .app FdhFn.f [mv 101, mv 100]
  prem := [(.app FdhFn.eq [mv 100, mv 101], false)]
  sound _ _ := rfl

/-- The rule set with the rule with a false premise. -/
noncomputable def swapRules : RuleSet fdhSig where
  rules := [fSwapRule]
  known := []
  known_sound _ h := by cases h

/-- The test `s = m` of the tests of a false premise. -/
noncomputable def cSM : Exp fdhSig := .app FdhFn.eq [.var 7 [], .var 6 []]

/-- A rule whose premise is false fires in the else branch of the test of the premise, and not
in its then branch. -/
example : Body.simp swapRules 2 []
    (.ite cSM (.ret [.app FdhFn.f [.var 7 [], .var 6 []]] 0)
      (.ret [.app FdhFn.f [.var 7 [], .var 6 []]] 0) : Body fdhSig (ImpSig.empty fdhSig)) =
    .ite cSM (.ret [.app FdhFn.f [.var 7 [], .var 6 []]] 0)
      (.ret [.app FdhFn.f [.var 6 [], .var 7 []]] 0) := by
  decide

/-- A test reading the cell `0`. -/
noncomputable def cCell : Exp fdhSig := .app FdhFn.eq [.cell 0, .var 7 []]

/-- A write of a cell keeps the facts that do not read it: the second test is decided. -/
example : Body.simp noRules 2 []
    (.ite cX (.setCell 0 (.var 7 []) (.ite cX (.abort FdhEvName.forge) .yield)) .yield :
      Body fdhSig (ImpSig.empty fdhSig)) =
    .ite cX (.setCell 0 (.var 7 []) (.abort FdhEvName.forge)) .yield := by
  decide

/-- A write of a cell drops the facts that read it: the second test is kept. -/
example : Body.simp noRules 2 []
    (.ite cCell (.setCell 0 (.var 6 []) (.ite cCell (.abort FdhEvName.forge) .yield)) .yield :
      Body fdhSig (ImpSig.empty fdhSig)) =
    .ite cCell (.setCell 0 (.var 6 []) (.ite cCell (.abort FdhEvName.forge) .yield)) .yield := by
  decide

end CatCrypt.GameLang.SimplifyTest
