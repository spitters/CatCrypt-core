/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.ParLaws
public import CatCryptCore.GameLang.Pass.InlineTest

/-!
# Tests of the laws of the parallel composition

Over the FDH fixture with the one imported operation of `InlineTest`: the package `callPkg false`
whose hash oracle calls the import, a package `signPkg` whose signing oracle returns a value drawn
at the first activation, and a package `drawPkg` that only draws.

```
callPkg false:  hash(x) := y <- call h(x); return(y)
signPkg:        draw v; sign(m') := return(v)
drawPkg:        draw z
```

## Main results

* `t_den_par_assoc` — the two bracketings of the three packages in parallel.
* `t_disj_call_sign`, `t_disj_sign_draw` — disjointness of the fixtures.
* `t_den_par_comm_call_sign`, `t_den_par_comm_sign_draw` — commutativity, the second with draws
  on both sides.
* `t_inline_draw`, `t_den_interchange` — the stateless import `hSide` of `InlineTest` linked with
  `callPkg false` in parallel with `drawPkg`, against the two inlined packages in parallel.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.ParLawsTest

open CatCrypt.Crypto CatCrypt.Crypto.UCTransparent CatCrypt.GameLang.SyntaxTest
open CatCrypt.GameLang.InlineTest

/-- The package whose signing oracle returns the value `v = 21` drawn at the first activation. -/
noncomputable def signPkg : Pkg fdhSig oneImp fdhIface where
  init := [(21, FdhTy.dom)]
  cells := []
  oracles := .decl FdhOrcName.sign [(6, FdhTy.dom)] (.ret [.var 21 []] 1)
  sites := []

/-- The package that draws `z = 20` at its first activation and declares no oracle. -/
noncomputable def drawPkg : Pkg fdhSig oneImp fdhIface where
  init := [(20, FdhTy.dom)]
  cells := []
  oracles := .nil
  sites := []

/-- `drawPkg` over the imports without the operation of `oneImp`. -/
noncomputable def drawPkgE : Pkg fdhSig (oneImp.erase ()) fdhIface where
  init := [(20, FdhTy.dom)]
  cells := []
  oracles := .nil
  sites := []

variable (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface) (K : KeyedGame oneImp.Q oneImp.A)

/-- **Test of `Pkg.den_par_assoc`.** -/
theorem t_den_par_assoc :
    Sys.TraceEq ((((callPkg false).par signPkg).par drawPkg).sysOver ρ enc K)
      (((callPkg false).par (signPkg.par drawPkg)).sysOver ρ enc K) :=
  Pkg.den_par_assoc ρ enc _ _ _ K

/-- The hash package and the signing package are disjoint. -/
theorem t_disj_call_sign : (callPkg false).ParDisjoint signPkg where
  orc := by simp [Pkg.decls, OSet.decls, callPkg, signPkg]; decide
  site := by simp [callPkg]
  cell := by simp [callPkg]
  init := by simp [callPkg]

/-- The signing package and the drawing package are disjoint: they draw distinct variables. -/
theorem t_disj_sign_draw : signPkg.ParDisjoint drawPkg where
  orc := by simp [Pkg.decls, OSet.decls, drawPkg]
  site := by simp [signPkg]
  cell := by simp [signPkg]
  init := by simp [signPkg, drawPkg]

/-- **Test of `Pkg.den_par_comm`.** -/
theorem t_den_par_comm_call_sign :
    Sys.TraceEq (((callPkg false).par signPkg).sysOver ρ enc K)
      ((signPkg.par (callPkg false)).sysOver ρ enc K) :=
  Pkg.den_par_comm ρ enc t_disj_call_sign K

/-- **Test of `Pkg.den_par_comm`** with draws of the first activation on both sides. -/
theorem t_den_par_comm_sign_draw :
    Sys.TraceEq ((signPkg.par drawPkg).sysOver ρ enc K) ((drawPkg.par signPkg).sysOver ρ enc K) :=
  Pkg.den_par_comm ρ enc t_disj_sign_draw K

/-- `inline` keeps the drawing package. -/
theorem t_inline_draw : inline () hSide drawPkg = some drawPkgE := by decide

/-- `inline` replaces the call of `h` by the assignment of `f(x)`. -/
theorem t_inline_call : inline () hSide (callPkg false) = some inlinedPkg := by decide

/-- **Test of `Pkg.den_interchange`.** The hash package in parallel with the drawing package,
linked with the stateless import `hSide`, against the two inlined packages in parallel. -/
theorem t_den_interchange (K' : KeyedGame (oneImp.erase ()).Q (oneImp.erase ()).A) :
    Sys.TraceEq (((((callPkg false).par drawPkg).den ρ enc).prot.link
        (OProt.ofImpl (oneDec.impl hSide))).sys K')
      ((inlinedPkg.par drawPkgE).sysOver ρ enc K') :=
  Pkg.den_interchange hSide ρ enc oneDec t_inline_call t_inline_draw K'

end CatCrypt.GameLang.ParLawsTest
