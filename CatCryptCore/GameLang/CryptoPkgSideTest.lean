/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.CryptoPkgSide
public import CatCryptCore.GameLang.CryptoPkgTest

/-!
# Tests of the side game of side packages

Three side packages, each passing the side conditions `Pkg.sideOk`, whose replications accept
every adversary within the grade as their side games (`Pkg.accept_repl_sideKeyed`):

* the package of the two-operation side `twoSide` of `CryptoPkgTest` (`Side.toPkg`);
* `cellPkg`, of the shape of `owPkg`: one operation `open(a)` records `a` in the cell `0` and
  returns a function of the key and `a`;
* `drawPkg`, a side drawing inside a call: `draw(a)` draws `y` and returns `y`.

```
cellPkg:  keys k <-R kTy;  cell 0 := f()
          open(a) := cell 0 := f(cell 0, a); return g(k, a)
drawPkg:  draw(a) := y <-R t; return y
```
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.CryptoPkgSideTest

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.GameLang.CryptoPkgTest

variable {S : CvSig}

/-- The package of `twoSide` passes the side conditions. -/
theorem twoSide_sideOk (t : S.Ty) (argTy : Bool → List S.Ty) (nq : Bool → ParamId)
    (q : Bool → ℕ) : ((twoSide t).toPkg [true, false] argTy nq q).sideOk nq = true := by
  simp [Pkg.sideOk, Side.toPkg, Side.oset, OSet.sideOk, OSet.sideDecls, twoSide, Side.retTerms,
    Side.argDecl, argSubst, Body.idxCur, Body.readsIn, Body.cellsIn, Body.cellIds, Body.defs,
    Exp.substList, Exp.subst, Exp.idxCurList, Exp.idxCur, Exp.readsInList, Exp.readsIn,
    Exp.cellIdsList, Exp.cellIds]
  cases argTy false <;> simp

/-- Every operation of the package of `twoSide` has a declaration. -/
theorem twoSide_decl (t : S.Ty) (argTy : Bool → List S.Ty) (nq : Bool → ParamId)
    (q : Bool → ℕ) (o : Bool) :
    (((twoSide t).toPkg [true, false] argTy nq q).oracles.sideDecl? o).isSome = true := by
  cases o <;> simp [Side.toPkg, Side.oset, OSet.sideDecl?]

/-- **The replication of the package of `twoSide` accepts as its side game.** -/
theorem twoSide_accept_sideKeyed (t : S.Ty) (argTy : Bool → List S.Ty) (nq : Bool → ParamId)
    (q : Bool → ℕ) (ρ : ParamVal) (hρ : ∀ o, ρ (nq o) = q o) (dflt : List (Val S))
    (B : OracleAdv (Bool × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    (((twoSide t).toPkg [true, false] argTy nq q).repl ρ dflt).accept B =
      (((twoSide t).toPkg [true, false] argTy nq q).sideKeyed ρ dflt).accept B :=
  Pkg.accept_repl_sideKeyed ρ _ nq (twoSide_sideOk t argTy nq q) (twoSide_sideB t argTy nq q)
    hρ (twoSide_decl t argTy nq q) dflt B hB

/-- The side game of `twoSide` and the keyed game of the side accept every adversary within the
grade equally. -/
example (t : S.Ty) (argTy : Bool → List S.Ty) (nq : Bool → ParamId) (q : Bool → ℕ)
    (ρ : ParamVal) (hρ : ∀ o, ρ (nq o) = q o) (dflt : List (Val S))
    (B : OracleAdv (Bool × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    (((twoSide t).toPkg [true, false] argTy nq q).sideKeyed ρ dflt).accept B =
      (twoSide t).keyed.accept B := by
  rw [← twoSide_accept_sideKeyed t argTy nq q ρ hρ dflt B hB]
  exact twoSide_accept t argTy nq q ρ (fun o => (hρ o).ge) dflt B hB

/-- A side package of the shape of `owPkg`: the key `0`, the cell `0` initially `f()`, and one
operation `open(a)` that writes `f(cell 0, a)` to the cell `0` and returns `g(k, a)`. -/
def cellPkg (kTy aTy : S.Ty) (f g : S.Fn) (nq : Unit → ParamId) (q : Unit → ℕ) :
    Game S (slotIface S Unit q) where
  init := [(0, kTy)]
  cells := [(0, aTy, .app f [])]
  oracles := .par (.repl 0 (nq ()) (.decl () [(1, aTy)]
    (.setCell 0 (.app f [.cell 0, .var 1 [.idx 0]])
      (.ret [.app g [.var 0 [], .var 1 [.idx 0]]] 0))))
    .nil
  sites := []

/-- `cellPkg` is a side package (a test, by evaluation of the check). -/
theorem cellPkg_sideB (kTy aTy : S.Ty) (f g : S.Fn) (nq : Unit → ParamId) (q : Unit → ℕ) :
    (cellPkg kTy aTy f g nq q).SideB = true := rfl

/-- `cellPkg` passes the side conditions. -/
theorem cellPkg_sideOk (kTy aTy : S.Ty) (f g : S.Fn) (nq : Unit → ParamId) (q : Unit → ℕ) :
    (cellPkg kTy aTy f g nq q).sideOk nq = true := by
  simp [Pkg.sideOk, cellPkg, OSet.sideOk, OSet.sideDecls, Body.idxCur, Body.readsIn,
    Body.cellsIn, Body.cellIds, Body.defs, Exp.idxCurList, Exp.idxCur, Exp.readsInList,
    Exp.readsIn, Exp.cellIdsList, Exp.cellIds]

/-- **The replication of `cellPkg` accepts as its side game.** -/
theorem cellPkg_accept_sideKeyed (kTy aTy : S.Ty) (f g : S.Fn) (nq : Unit → ParamId)
    (q : Unit → ℕ) (ρ : ParamVal) (hρ : ∀ o, ρ (nq o) = q o) (dflt : List (Val S))
    (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    ((cellPkg kTy aTy f g nq q).repl ρ dflt).accept B =
      ((cellPkg kTy aTy f g nq q).sideKeyed ρ dflt).accept B :=
  Pkg.accept_repl_sideKeyed ρ _ nq (cellPkg_sideOk kTy aTy f g nq q)
    (cellPkg_sideB kTy aTy f g nq q) hρ (fun _ => rfl) dflt B hB

/-- A side package drawing inside a call: one operation `draw(a)` that draws `y` of type `t` and
returns it. -/
def drawPkg (t aTy : S.Ty) (nq : Unit → ParamId) (q : Unit → ℕ) :
    Game S (slotIface S Unit q) where
  init := []
  cells := []
  oracles := .par (.repl 0 (nq ()) (.decl () [(1, aTy)]
    (.sample 2 t (.ret [.var 2 [.idx 0]] 0)))) .nil
  sites := []

/-- `drawPkg` is a side package (a test, by evaluation of the check). -/
theorem drawPkg_sideB (t aTy : S.Ty) (nq : Unit → ParamId) (q : Unit → ℕ) :
    (drawPkg t aTy nq q).SideB = true := rfl

/-- `drawPkg` passes the side conditions. -/
theorem drawPkg_sideOk (t aTy : S.Ty) (nq : Unit → ParamId) (q : Unit → ℕ) :
    (drawPkg t aTy nq q).sideOk nq = true := by
  simp [Pkg.sideOk, drawPkg, OSet.sideOk, OSet.sideDecls, Body.idxCur, Body.readsIn,
    Body.cellsIn, Body.cellIds, Body.defs, Exp.idxCurList, Exp.idxCur, Exp.readsInList,
    Exp.readsIn, Exp.cellIdsList, Exp.cellIds]

/-- **The replication of `drawPkg` accepts as its side game.** -/
theorem drawPkg_accept_sideKeyed (t aTy : S.Ty) (nq : Unit → ParamId) (q : Unit → ℕ)
    (ρ : ParamVal) (hρ : ∀ o, ρ (nq o) = q o) (dflt : List (Val S))
    (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    ((drawPkg t aTy nq q).repl ρ dflt).accept B =
      ((drawPkg t aTy nq q).sideKeyed ρ dflt).accept B :=
  Pkg.accept_repl_sideKeyed ρ _ nq (drawPkg_sideOk t aTy nq q) (drawPkg_sideB t aTy nq q) hρ
    (fun _ => rfl) dflt B hB

/-- The instance of `open` of `cellPkg` at a call index within the grade. -/
example (kTy aTy : S.Ty) (f g : S.Fn) (nq : Unit → ParamId) (q : Unit → ℕ) (ρ : ParamVal)
    (hρ : ρ (nq ()) = q ()) (j : ℕ) (hj : j < q ()) (av : AvailMap) (hav : av none [] = some []) :
    (cellPkg kTy aTy f g nq q).inst? ρ av () [j] =
      some ([(0, j)], [(1, aTy)],
        .setCell 0 (.app f [.cell 0, .var 1 [.idx 0]])
          (.ret [.app g [.var 0 [], .var 1 [.idx 0]]] 0)) :=
  Pkg.inst?_sideOk (cellPkg_sideOk kTy aTy f g nq q) ρ hρ hj hav rfl

end CatCrypt.GameLang.CryptoPkgSideTest
