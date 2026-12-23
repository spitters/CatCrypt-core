/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.SimplifyDef
public import CatCryptCore.GameLang.Pass.SimplifyDefTest

/-!
# Tests of `simplifyDef` over imports

A package over the FDH fixture signature with one imported operation `get()`, whose result the
signing oracle binds. `simplifyDef` accepts the package and replaces the `find` of the test oracle
by its else body; the check of the facts refuses a fact at the result variable of the call; and
`simplifyDef_sound_over` applies to the pass at that package.

## Main results

* `simplifyDef_pkgI` — `simplifyDef` accepts the package with one import.
* `fImp_wellSized` — the import signature of the test is well sized.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.SimplifyDefOverTest

open CatCrypt.Crypto CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang.SyntaxTest CatCrypt.GameLang.SimplifyTest
open CatCrypt.GameLang.SimplifyDefTest

/-- One imported operation `get()` with one result of the type of messages. -/
noncomputable def fImp : ImpSig fdhSig where
  Op := Unit
  argTy _ := []
  resTy _ := [FdhTy.dom]
  Q := Unit
  A := Unit
  query _ _ := ()
  answer _ _ := [⟨FdhTy.dom, (0 : ℕ)⟩]

/-- The answers of `get()` have as many values as its result types. -/
theorem fImp_wellSized : fImp.WellSized := fun _ _ => rfl

/-- The signing oracle of `SimplifyDefTest` after a call of the import:
`r₁₁ <- call get(); if m = m then yield else y <- m; yield`. -/
noncomputable def signI : Body fdhSig fImp :=
  .call [11] () [] (.ite cS .yield (.assign 10 (.var 5 [.idx 1]) .yield))

/-- The test oracle of `SimplifyDefTest`:
`find u <= qS suchthat defined(y[u], m[u]) && m[u] = m[u] then event_abort forge else yield`. -/
noncomputable def testI : Body fdhSig fImp :=
  .find (.cons [(8, 1)] [(10, [.var 8 []]), (5, [.var 8 []])] cU (.abort FdhEvName.forge) .nil)
    .yield

/-- The package with the signing oracle `s` under a replication and the test oracle `t`. -/
noncomputable def pkgI (s t : Body fdhSig fImp) : Pkg fdhSig fImp fdhIface where
  init := []
  cells := []
  oracles := .par (.repl 1 1 (.decl FdhOrcName.sign [(5, FdhTy.dom)] s))
    (.decl FdhOrcName.test [(6, FdhTy.dom), (7, FdhTy.dom)] t)
  sites := []

/-- `simplifyDef` accepts the package with the import and replaces the `find` of the test oracle
by its else body. -/
theorem simplifyDef_pkgI : simplifyDef [factY] noRules { fuel := 2 } (pkgI signI testI) =
    some (pkgI signI .yield) := by
  decide +kernel

/-- The check refuses a fact at the result variable of the call. -/
example : (pkgI signI testI).defFactOk ⟨11, [1], [], []⟩ = false := by
  decide +kernel

/-- Soundness over imports at the package with the import: the package and the package with the
`find` of the test oracle pruned realize each other at distance `0` over every keyed game of the
import. -/
example (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface) (hP : (pkgI signI testI).WF)
    (henc : enc.ArgsSized (pkgI signI testI)) (hpf : enc.IdxPrefixFree)
    (K : KeyedGame fImp.Q fImp.A) :
    Indist ((pkgI signI testI).sysOver ρ enc K) ((pkgI signI .yield).sysOver ρ enc K)
      fun _ _ => 0 :=
  simplifyDef_sound_over ρ enc hP fImp_wellSized henc hpf simplifyDef_pkgI K

end CatCrypt.GameLang.SimplifyDefOverTest
