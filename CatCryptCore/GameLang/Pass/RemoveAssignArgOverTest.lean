/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.DropImplied
public import CatCryptCore.GameLang.Pass.RemoveAssignArg
public import CatCryptCore.GameLang.Pass.SimplifyDefTest

/-!
# `removeAssignArg` over imports on a package with an import

A package over the FDH fixture signature with one imported operation `get()`, whose test oracle
calls the import before the definition `9 <- m'` that `removeAssignArg 9 (some c)` keeps with a
closed term `c` and whose read in a `find` it replaces by `m'`. The pass returns the expected
package, and `removeAssignArg_sound_over` applies to it. `removeAssignArg 9 none`, which removes
the definition, accepts the package, and `removeAssignArg_sound_over_all` and
`dropImplied_sound_over` apply to it.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.RemoveAssignArgOverTest

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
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

/-- The signing oracle after a call of the import:
`r₁₁ <- call get(); if m = m then yield else y <- m; yield`. -/
noncomputable def signI : Body fdhSig fImp :=
  .call [11] () [] (.ite cS .yield (.assign 10 (.var 5 [.idx 1]) .yield))

/-- The closed term kept at the definition. -/
noncomputable def cK : Exp fdhSig := .app FdhFn.eq []

/-- The test oracle with `9 <- m'` after a call of the import, the `find` over the signed
messages comparing `9` with them. -/
noncomputable def testA : Body fdhSig fImp :=
  .call [12] () [] <| .assign 9 (.var 6 []) <|
    .find (.cons [(8, 1)] [(5, [.var 8 []])] (.app FdhFn.eq [.var 9 [], .var 5 [.var 8 []]])
      .yield .nil) (.abort FdhEvName.forge)

/-- The test oracle after the pass: `9 <- cK`, and `m'` in place of `9` in the `find`. -/
noncomputable def testK : Body fdhSig fImp :=
  .call [12] () [] <| .assign 9 cK <|
    .find (.cons [(8, 1)] [(5, [.var 8 []])] (.app FdhFn.eq [.var 6 [], .var 5 [.var 8 []]])
      .yield .nil) (.abort FdhEvName.forge)

/-- The package with the signing oracle `s` under a replication and the test oracle `t`. -/
noncomputable def pkgI (s t : Body fdhSig fImp) : Pkg fdhSig fImp fdhIface where
  init := []
  cells := []
  oracles := .par (.repl 1 1 (.decl FdhOrcName.sign [(5, FdhTy.dom)] s))
    (.decl FdhOrcName.test [(6, FdhTy.dom), (7, FdhTy.dom)] t)
  sites := []

/-- `removeAssignArg` with a kept definition accepts the package with the import. -/
theorem removeAssignArg_pkgI :
    removeAssignArg 9 (some cK) (pkgI signI testA) = some (pkgI signI testK) := by
  decide +kernel

/-- `removeAssignArg_sound_over` at the package with the import. -/
example (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface) (hP : (pkgI signI testA).WF)
    (hImp : fImp.WellSized) (henc : enc.ArgsSized (pkgI signI testA))
    (hpf : enc.IdxPrefixFree) (K : KeyedGame fImp.Q fImp.A) :
    Indist ((pkgI signI testA).sysOver ρ enc K) ((pkgI signI testK).sysOver ρ enc K)
      fun _ _ => 0 :=
  removeAssignArg_sound_over ρ enc hP hImp henc hpf rfl removeAssignArg_pkgI K

/-- `removeAssignArg` with the definition removed accepts the package with the import. -/
theorem removeAssignArg_none_pkgI_isSome :
    (removeAssignArg 9 none (pkgI signI testA)).isSome = true := by
  decide +kernel

/-- `removeAssignArg_sound_over_all` at the package with the import, the definition removed. -/
example (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface) (hP : (pkgI signI testA).WF)
    (hImp : fImp.WellSized) (henc : enc.ArgsSized (pkgI signI testA))
    (hpf : enc.IdxPrefixFree) (K : KeyedGame fImp.Q fImp.A) :
    Indist ((pkgI signI testA).sysOver ρ enc K)
      (((removeAssignArg 9 none (pkgI signI testA)).get removeAssignArg_none_pkgI_isSome).sysOver
        ρ enc K) fun _ _ => 0 :=
  removeAssignArg_sound_over_all ρ enc K hP hImp henc hpf (Option.some_get _).symm

/-- `dropImplied_sound_over` at the package with the import. -/
example (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface) (hP : (pkgI signI testA).WF)
    (hImp : fImp.WellSized) (henc : enc.ArgsSized (pkgI signI testA))
    (hpf : enc.IdxPrefixFree) (K : KeyedGame fImp.Q fImp.A) :
    Indist ((pkgI signI testA).sysOver ρ enc K)
      ((dropImplied 9 (pkgI signI testA)).sysOver ρ enc K) fun _ _ => 0 :=
  dropImplied_sound_over ρ enc K 9 hP hImp henc hpf

end CatCrypt.GameLang.RemoveAssignArgOverTest
