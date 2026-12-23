/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.SimplifyDef
public import CatCryptCore.GameLang.Pass.SimplifyTest

/-!
# Tests of `simplifyDef` on the FDH fixture

The signing oracle defines `y = 10` at its index `iS` only where the test `m[iS] = m[iS]` is false;
the test oracle has a `find` over `u` requiring `y[u]` with the condition `m[u] = m[u]`. The fact
at the definition of `y` refutes the condition, so `simplifyDef` replaces the `find` by its else
body; `simplifyElse`, which knows only the facts of the path of the test oracle, changes nothing.

```
OS[iS](m) := if m = m then yield else y <- m; return(invf(sk, hash(hk, m)))
OT(m', s) := find u <= qS suchthat defined(y[u], m[u]) && m[u] = m[u] then event_abort forge
             else yield
```

## Main results

* `factY`, `t_defFactOk` — the fact at the definition of `y` and its check.
* `t_simplifyDef`, `t_simplifyElse_none`, `t_run` — the pass, `simplifyElse`, and the step in
  the checker.
* `t_simplifyDef_sound` — the soundness of that step.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.SimplifyDefTest

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang.SyntaxTest CatCrypt.GameLang.SimplifyTest

/-- The test `m[iS] = m[iS]` of the signing oracle. -/
noncomputable def cS : Exp fdhSig := .app FdhFn.eq [.var 5 [.idx 1], .var 5 [.idx 1]]

/-- The condition `m[u] = m[u]` of the `find` of the test oracle. -/
noncomputable def cU : Exp fdhSig := .app FdhFn.eq [.var 5 [.var 8 []], .var 5 [.var 8 []]]

/-- The signing oracle: `if m = m then yield else y <- m; return(invf(sk, hash(hk, m)))`, with
`y = 10`. -/
noncomputable def signD : Body fdhSig (ImpSig.empty fdhSig) :=
  .ite cS .yield (.assign 10 (.var 5 [.idx 1]) fdhOS)

/-- The test oracle: `find u <= qS suchthat defined(y[u], m[u]) && m[u] = m[u] then
event_abort forge else yield`. -/
noncomputable def testD : Body fdhSig (ImpSig.empty fdhSig) :=
  .find (.cons [(8, 1)] [(10, [.var 8 []]), (5, [.var 8 []])] cU (.abort FdhEvName.forge) .nil)
    .yield

/-- The FDH fixture with the signing oracle `s` and the test oracle `t`. -/
noncomputable def gameD (s t : Body fdhSig (ImpSig.empty fdhSig)) : Game fdhSig fdhIface where
  init := [(0, FdhTy.key), (2, FdhTy.seed)]
  cells := []
  oracles := .par (.repl 0 0 (.decl FdhOrcName.hash [(1, FdhTy.dom)] fdhOH))
    (.decl FdhOrcName.gen [] fdhOgen)
  sites := [(1, .par (.repl 1 1 (.decl FdhOrcName.sign [(5, FdhTy.dom)] s))
    (.decl FdhOrcName.test [(6, FdhTy.dom), (7, FdhTy.dom)] t))]

/-- The fact at the definition of `y`: `m[iS]` is defined and `m[iS] = m[iS]` is false. -/
noncomputable def factY : DefFact fdhSig where
  y := 10
  is := [1]
  defd := [(5, [.idx 1])]
  facts := [(cS, false)]

/-- The fact passes its check. -/
theorem t_defFactOk : (gameD signD testD).defFactOk factY = true := by
  decide +kernel

/-- The pass replaces the `find` of the test oracle by its else body. -/
theorem t_simplifyDef :
    simplifyDef [factY] noRules { fuel := 2 } (gameD signD testD) = some (gameD signD .yield) := by
  decide +kernel

/-- `simplifyElse` changes nothing. -/
theorem t_simplifyElse_none : simplifyElse noRules { fuel := 2 } (gameD signD testD) = none := by
  decide +kernel

/-- The step in the checker. -/
theorem t_run :
    Seq.run [(Step.simplifyDef [factY] noRules { fuel := 2 } : Step fdhSig fdhIface)]
      (gameD signD testD) =
      some (gameD signD .yield) := by
  decide +kernel

/-- Without the fact the pass changes nothing. -/
example : simplifyDef [] noRules { fuel := 2 } (gameD signD testD) = none := by
  decide +kernel

/-- The check refuses the fact when `y` is defined off the path of the test. -/
example : (gameD (.assign 10 (.var 5 [.idx 1]) fdhOS) testD).defFactOk factY = false := by
  decide +kernel

/-- The check refuses the fact at other replication indices. -/
example : (gameD signD testD).defFactOk
    ⟨10, [0], [(5, [.idx 0])], [(.app FdhFn.eq [.var 5 [.idx 0], .var 5 [.idx 0]], false)]⟩ =
      false := by
  decide +kernel

/-- **Test of `simplifyDef_sound`.** -/
theorem t_simplifyDef_sound (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface)
    (henc : enc.ArgsSized (gameD signD testD)) (hpf : enc.IdxPrefixFree) :
    Indist ((gameD signD testD).game ρ enc).sys ((gameD signD .yield).game ρ enc).sys
      fun _ _ => 0 :=
  simplifyDef_sound ρ enc (Pkg.wfB_sound _ (by decide +kernel)) henc hpf t_simplifyDef

end CatCrypt.GameLang.SimplifyDefTest
