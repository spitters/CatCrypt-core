/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Inline
public import CatCryptCore.GameLang.SyntaxTest

/-!
# Tests of `inline` on a package with one import

The package has one import `h(x) : dom`, called by the hash oracle as `y <- call h(x);
return(y)`. Inlining the stateless import `h(a) := f(a)` gives `y <- f(x); return(y)` over the
imports without `h`; a call whose result variable occurs in its argument is refused.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.InlineTest

open CatCrypt.GameLang.SyntaxTest

/-- One imported operation on the FDH signature, called and answered on lists of values. -/
noncomputable def oneImp : ImpSig fdhSig where
  Op := Unit
  argTy _ := [FdhTy.dom]
  resTy _ := [FdhTy.dom]
  Q := List (Val fdhSig)
  A := List (Val fdhSig)
  query _ vs := vs
  answer _ a := a

/-- The queries of the one operation of `oneImp` are recognised by their arguments. -/
noncomputable def oneDec : CallDec oneImp () where
  dec vs := some vs
  ans ws := ws
  dec_query _ := rfl
  dec_other o h := absurd rfl h
  answer_ans _ := rfl

/-- The stateless import `h(a) := f(a)`, with the argument variable `a = 10`. -/
noncomputable def hSide : Side fdhSig oneImp.Op :=
  ⟨[], fun _ => [10], fun _ => [.app FdhFn.f [.var 10 []]]⟩

/-- The package whose hash oracle is `y <- call h(x); return(y)` (`x = 1`, `y = 5`), or
`x <- call h(x); return(x)` when `self` holds. -/
noncomputable def callPkg (self : Bool) : Pkg fdhSig oneImp fdhIface where
  init := []
  cells := []
  oracles := .decl FdhOrcName.hash [(1, FdhTy.dom)]
    (.call [if self then 1 else 5] () [.var 1 []] (.ret [.var (if self then 1 else 5) []] 1))
  sites := []

/-- The inlined package: `y <- f(x); return(y)`. -/
noncomputable def inlinedPkg : Pkg fdhSig (oneImp.erase ()) fdhIface where
  init := []
  cells := []
  oracles := .decl FdhOrcName.hash [(1, FdhTy.dom)]
    (.assign 5 (.app FdhFn.f [.var 1 []]) (.ret [.var 5 []] 1))
  sites := []

/-- `inline` replaces the call of `h` by the assignment of `f(x)`. -/
example : inline () hSide (callPkg false) = some inlinedPkg := by decide

/-- `inline` refuses a call whose result variable occurs in its argument. -/
example : inline () hSide (callPkg true) = none := by decide

end CatCrypt.GameLang.InlineTest
