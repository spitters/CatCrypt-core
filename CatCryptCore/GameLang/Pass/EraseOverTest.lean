/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.SplitDrawOver
public import CatCryptCore.GameLang.SyntaxTest

/-!
# `dropDead` and `splitDraw` over imports on a package with an import

A package over the FDH fixture signature with one imported operation `get()`, whose hash oracle
calls the import, defines `13 <- x` that nothing reads, and draws `9` of the domain type:
`r₁₂ <- call get(); 13 <- x; 9 <-R dom; return(hash(hk, 9))`. `dropDead [13]` removes the
definition of `13`, and `splitDrawWith` splits the draw of `9` into the draws of a key `10` and a
domain value `11` followed by `9 <- hash(10, 11)`. `dropDead_sound_over` and
`splitDraw_sound_over` apply to the results.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.EraseOverTest

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang.SyntaxTest

/-- One imported operation `get()` with one result of the type of messages. -/
noncomputable def eImp : ImpSig fdhSig where
  Op := Unit
  argTy _ := []
  resTy _ := [FdhTy.dom]
  Q := Unit
  A := Unit
  query _ _ := ()
  answer _ _ := [⟨FdhTy.dom, (0 : ℕ)⟩]

/-- The hash oracle after a call of the import, with the dead definition `13 <- x`:
`r₁₂ <- call get(); 13 <- x; 9 <-R dom; return(hash(hk, 9))`. -/
noncomputable def hashDead : Body fdhSig eImp :=
  .call [12] () [] <| .assign 13 (.var 1 []) <| .sample 9 FdhTy.dom <|
    .ret [.app FdhFn.hash [.var 0 [], .var 9 []]] 0

/-- The hash oracle without the dead definition:
`r₁₂ <- call get(); 9 <-R dom; return(hash(hk, 9))`. -/
noncomputable def hashDraw : Body fdhSig eImp :=
  .call [12] () [] <| .sample 9 FdhTy.dom <| .ret [.app FdhFn.hash [.var 0 [], .var 9 []]] 0

/-- The hash oracle with the draw of `9` split:
`r₁₂ <- call get(); 10 <-R key; 11 <-R dom; 9 <- hash(10, 11); return(hash(hk, 9))`. -/
noncomputable def hashSplit : Body fdhSig eImp :=
  .call [12] () [] <| .sample 10 FdhTy.key <| .sample 11 FdhTy.dom <|
    .assign 9 (.app FdhFn.hash [.var 10 [], .var 11 []]) <|
    .ret [.app FdhFn.hash [.var 0 [], .var 9 []]] 0

/-- The package with the hash key drawn first and the hash oracle `h`. -/
noncomputable def pkgE (h : Body fdhSig eImp) : Pkg fdhSig eImp fdhIface where
  init := [(0, FdhTy.key)]
  cells := []
  oracles := .decl FdhOrcName.hash [(1, FdhTy.dom)] h
  sites := []

/-- `dropDead [13]` removes the dead definition from the package with the import. -/
theorem dropDead_pkgE : dropDead [13] (pkgE hashDead) = some (pkgE hashDraw) := by
  decide +kernel

/-- `splitDrawWith` splits the draw of `9` in the package with the import. -/
theorem splitDrawWith_pkgE :
    splitDrawWith FdhTy.dom [FdhTy.key, FdhTy.dom] FdhFn.hash 9 [10, 11] (pkgE hashDraw) =
      some (pkgE hashSplit) := by
  decide +kernel

/-- `dropDead_sound_over` at the package with the import. -/
example (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface) (hImp : eImp.WellSized)
    (henc : enc.ArgsSized (pkgE hashDead)) (K : KeyedGame eImp.Q eImp.A) :
    Indist ((pkgE hashDead).sysOver ρ enc K) ((pkgE hashDraw).sysOver ρ enc K)
      fun _ _ => 0 :=
  dropDead_sound_over ρ enc K [13] hImp henc dropDead_pkgE

/-- `splitDraw_sound_over` at the package with the import, for a split of the domain type into a
key and a domain value by `hash`. -/
example (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface) (Y : Lib.SplitSyms fdhSig)
    (hT : Y.tupTy = FdhTy.dom) (hts : Y.ts = [FdhTy.key, FdhTy.dom])
    (hf : Y.tupleFn = FdhFn.hash) (hP : (pkgE hashDraw).WF) (hImp : eImp.WellSized)
    (henc : enc.ArgsSized (pkgE hashDraw)) (K : KeyedGame eImp.Q eImp.A) :
    Indist ((pkgE hashDraw).sysOver ρ enc K) ((pkgE hashSplit).sysOver ρ enc K)
      fun _ _ => 0 :=
  splitDraw_sound_over ρ enc K Y hP hImp henc (by
    rw [splitDraw, hT, hts, hf]
    exact splitDrawWith_pkgE)

end CatCrypt.GameLang.EraseOverTest
