/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.SimplifyElse
public import CatCryptCore.GameLang.Pass.SimplifyTest

/-!
# Tests of `simplifyElse` on the FDH fixture

The test oracle of the FDH fixture with two `find`s over the signed messages `m[u]`: when no signed
message is `m'`, a signed message equal to `s` is not `m'` either, so the test `m' = m[u]` in the
branch of the second `find` is false and is pruned. `simplify` without elsefind facts keeps it.

```
OT(m', s) := find u <= qS suchthat defined(m[u]) && m' = m[u] then yield
             else find u <= qS suchthat defined(m[u]) && s = m[u] then
                    (if m' = m[u] then event_abort forge else yield)
                  else yield
```

## Main results

* `otElse`, `otElse'` — the test oracle and its simplification.
* `t_simplifyElse`, `t_simplify_none` — `simplifyElse` prunes the test, `simplify` does not.
* `t_simplifyElse_sound` — the soundness of that step.
* Examples: the condition of a branch without index variables in the else branch, a write that
  drops an elsefind fact, and a branch with other bounds that does not take it.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.SimplifyElseTest

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang.SyntaxTest CatCrypt.GameLang.ExactTest CatCrypt.GameLang.SimplifyTest

/-- The condition `m' = m[u]`. -/
noncomputable def cM : Exp fdhSig := .app FdhFn.eq [.var 6 [], .var 5 [.var 8 []]]

/-- The condition `s = m[u]`. -/
noncomputable def cS : Exp fdhSig := .app FdhFn.eq [.var 7 [], .var 5 [.var 8 []]]

/-- The branch `u <= qS suchthat defined(m[u]) && c then k`. -/
noncomputable def brU (c : Exp fdhSig) (k : Body fdhSig (ImpSig.empty fdhSig)) :
    Branches fdhSig (ImpSig.empty fdhSig) :=
  .cons [(8, 1)] [(5, [.var 8 []])] c k .nil

/-- The test oracle with the test `m' = m[u]` in the branch of the second `find`. -/
noncomputable def otElse : Body fdhSig (ImpSig.empty fdhSig) :=
  .find (brU cM .yield) (.find (brU cS (.ite cM (.abort FdhEvName.forge) .yield)) .yield)

/-- The test oracle with the test pruned. -/
noncomputable def otElse' : Body fdhSig (ImpSig.empty fdhSig) :=
  .find (brU cM .yield) (.find (brU cS .yield) .yield)

/-- **Test of `simplifyElse`.** The elsefind fact of the first `find` decides the test in the
branch of the second. -/
theorem t_simplifyElse :
    simplifyElse noRules { fuel := 2 } (fdhGameT otElse) = some (fdhGameT otElse') := by
  decide

/-- **`simplify` without elsefind facts keeps the test.** -/
theorem t_simplify_none : simplify noRules { fuel := 2 } (fdhGameT otElse) = none := by
  decide

/-- **Test of `simplifyElse_sound`.** The game realizes the game with the test pruned at
distance `0`. -/
theorem t_simplifyElse_sound (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface) :
    Realizes ((fdhGameT otElse).game ρ enc).sys ((fdhGameT otElse').game ρ enc).sys
      fun _ _ => 0 :=
  simplifyElse_sound ρ noRules enc { fuel := 2 } t_simplifyElse

/-- In the else branch of a `find`, the condition of a branch without index variables and
required arrays is false. -/
example : Body.simpElse noRules 2 [] []
    (.find (.cons [] [] cS .yield .nil) (.ite cS (.abort FdhEvName.forge) .yield) :
      Body fdhSig (ImpSig.empty fdhSig)) =
    .find (.cons [] [] cS .yield .nil) .yield := by
  decide

/-- A write of `m'` drops the elsefind fact that mentions it: the test is kept. -/
example : Body.simpElse noRules 2 [] []
    (.find (brU cM .yield)
      (.assign 6 (.var 7 []) (.find (brU cS (.ite cM (.abort FdhEvName.forge) .yield)) .yield)) :
      Body fdhSig (ImpSig.empty fdhSig)) =
    .find (brU cM .yield)
      (.assign 6 (.var 7 []) (.find (brU cS (.ite cM (.abort FdhEvName.forge) .yield)) .yield)) := by
  decide

/-- A branch with another bound for `u` does not take the elsefind fact: the test is kept. -/
example : Body.simpElse noRules 2 [] []
    (.find (brU cM .yield)
      (.find (.cons [(8, 0)] [(5, [.var 8 []])] cS (.ite cM (.abort FdhEvName.forge) .yield) .nil)
        .yield) : Body fdhSig (ImpSig.empty fdhSig)) =
    .find (brU cM .yield)
      (.find (.cons [(8, 0)] [(5, [.var 8 []])] cS (.ite cM (.abort FdhEvName.forge) .yield) .nil)
        .yield) := by
  decide

end CatCrypt.GameLang.SimplifyElseTest
