/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.CryptoPkgRealize

/-!
# Tests of the inlining theorem

Test T38: the inlining theorem `Pkg.plugPkg_realizes` at a context with two call sites of one
operation, with the grade the call bound of the context, for a side package with a counter cell
and for a side package whose body draws a temporary and returns it.

```
cells: c0 := f()
tick(1) := 5 <- c0; c0 := f(5); return 5
draw(1) := 2 <-R t; return 2

context: 7 <- tick(g()); 8 <- tick(g()); return(7, 8)
```

## Main results

* `counterU`, `drawU`, `twoCallsU` — the two side packages and the context with two call sites;
  the context passes the site check (`twoCallsU_siteCurOk`).
* `t38_counter`, `t38_draw` — the inlining theorem at the two side packages.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.CryptoPkgSoundTest

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent

variable {S : CvSig}

/-- The import signature of the tests: the operation `()` without typed arguments or results. -/
abbrev unitImp : ImpSig S := slotImp S Unit (fun _ => []) (fun _ => [])

/-- A side package drawing inside a call: the operation `()` on the argument `1` draws `2` of
type `t` and returns it. -/
def drawU (t aTy : S.Ty) (nq : Unit → ParamId) (q : Unit → ℕ) :
    Game S (slotIface S Unit q) where
  init := []
  cells := []
  oracles := .par (.repl 0 (nq ()) (.decl () [(1, aTy)]
    (.sample 2 t (.ret [.var 2 [.idx 0]] 0)))) .nil
  sites := []

/-- `drawU` is a side package (a test, by evaluation of the check). -/
theorem drawU_sideB (t aTy : S.Ty) (nq : Unit → ParamId) (q : Unit → ℕ) :
    (drawU t aTy nq q).SideB = true := rfl

/-- `drawU` passes the side conditions. -/
theorem drawU_sideOk (t aTy : S.Ty) (nq : Unit → ParamId) (q : Unit → ℕ) :
    (drawU t aTy nq q).sideOk nq = true := by
  simp [Pkg.sideOk, drawU, OSet.sideOk, OSet.sideDecls, Body.idxCur, Body.readsIn,
    Body.cellsIn, Body.cellIds, Body.defs, Exp.idxCurList, Exp.idxCur, Exp.readsInList,
    Exp.readsIn, Exp.cellIdsList, Exp.cellIds]

/-- A side package with a counter cell `0` of type `t` started at `f()`: the operation `()` reads
the cell into the temporary `5`, writes `f(5)` to the cell and returns `5`. -/
def counterU (t : S.Ty) (f : S.Fn) (nq : Unit → ParamId) (q : Unit → ℕ) :
    Game S (slotIface S Unit q) where
  init := []
  cells := [(0, t, .app f [])]
  oracles := .par (.repl 0 (nq ()) (.decl () []
    (.assign 5 (.cell 0) (.setCell 0 (.app f [.var 5 [.idx 0]]) (.ret [.var 5 [.idx 0]] 0)))))
    .nil
  sites := []

/-- A context with two call sites of `()` on the term `g()`:
`7 <- tick(g()); 8 <- tick(g()); return(7, 8)`. -/
def twoCallsU {I : CvIface} (o : I.Orc) (g : S.Fn) : Pkg S (unitImp (S := S)) I where
  init := []
  cells := []
  oracles := .decl o [] (.call [7] () [.app g []] (.call [8] () [.app g []]
    (.ret [.var 7 [], .var 8 []] 0)))
  sites := []

/-- The context passes the site check (a test, by evaluation of the check). -/
theorem twoCallsU_siteCurOk {I : CvIface} (o : I.Orc) (g : S.Fn) :
    (twoCallsU (S := S) o g).siteCurOk = true := by
  rfl

/-- The counter package is a side package (a test, by evaluation of the check). -/
theorem counterU_sideB (t : S.Ty) (f : S.Fn) (nq : Unit → ParamId) (q : Unit → ℕ) :
    (counterU t f nq q).SideB = true := by
  rfl

/-- The counter package passes the side conditions. -/
theorem counterU_sideOk (t : S.Ty) (f : S.Fn) (nq : Unit → ParamId) (q : Unit → ℕ) :
    (counterU t f nq q).sideOk nq = true := by
  simp [Pkg.sideOk, counterU, OSet.sideOk, OSet.sideDecls, Body.idxCur, Body.readsIn,
    Body.cellsIn, Body.cellIds, Body.defs, Exp.idxCurList, Exp.idxCur, Exp.readsInList,
    Exp.readsIn, Exp.cellIdsList, Exp.cellIds]

/-- **Test T38, counter side.** At the grade the call bound of the context, the context with the
counter package plugged and the context over the replication of the counter package realize one
another at distance `0`. -/
theorem t38_counter {I : CvIface} [Fintype I.Orc] (ρ : ParamVal) (enc : ExportEnc S I)
    (o : I.Orc) (g : S.Fn) (t : S.Ty) (f : S.Fn) (n : ParamId) (dflt : List (Val S)) :
    let C := twoCallsU (S := S) o g
    let q : Unit → ℕ := fun u => C.callBound ρ enc u
    let L := counterU t f (fun _ => n) q
    Realizes ((C.plugPkg L).game ρ enc).sys
        (C.sysOver ρ enc (L.repl (fun _ => q ()) dflt)) (fun _ _ => 0) ∧
      Realizes (C.sysOver ρ enc (L.repl (fun _ => q ()) dflt)) ((C.plugPkg L).game ρ enc).sys
        (fun _ _ => 0) :=
  Pkg.plugPkg_realizes _ dflt (nq := fun _ => n) rfl rfl (counterU_sideB _ _ _ _)
    (counterU_sideOk _ _ _ _) (twoCallsU_siteCurOk o g) (fun _ => rfl) (fun _ => rfl)
    (fun _ => le_rfl)

/-- **Test T38, side with a draw.** At the grade the call bound of the context, the context with
`drawU` plugged and the context over the replication of `drawU` realize one another at
distance `0`. -/
theorem t38_draw {I : CvIface} [Fintype I.Orc] (ρ : ParamVal) (enc : ExportEnc S I)
    (o : I.Orc) (g : S.Fn) (t aTy : S.Ty) (n : ParamId) (dflt : List (Val S)) :
    let C := twoCallsU (S := S) o g
    let q : Unit → ℕ := fun u => C.callBound ρ enc u
    let L := drawU t aTy (fun _ => n) q
    Realizes ((C.plugPkg L).game ρ enc).sys
        (C.sysOver ρ enc (L.repl (fun _ => q ()) dflt)) (fun _ _ => 0) ∧
      Realizes (C.sysOver ρ enc (L.repl (fun _ => q ()) dflt)) ((C.plugPkg L).game ρ enc).sys
        (fun _ _ => 0) :=
  Pkg.plugPkg_realizes _ dflt (nq := fun _ => n) rfl rfl (drawU_sideB _ _ _ _)
    (drawU_sideOk _ _ _ _) (twoCallsU_siteCurOk o g) (fun _ => rfl) (fun _ => rfl)
    (fun _ => le_rfl)

end CatCrypt.GameLang.CryptoPkgSoundTest
