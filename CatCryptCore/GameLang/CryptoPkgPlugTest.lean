/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.CryptoPkgPlug

/-!
# Tests of the plug of a side package

A side package with a counter cell, plugged into a context with two call sites of its operation:
the context takes it, and the plugged syntax runs the body of the operation at each site with its
temporary tagged by the site. The package of a stateless side plugs as the assignments of its
returned terms.

```
cells: c0 := z
tick() := 5 <- c0; c0 := f(5); return 5

context: 7 <- tick(); 8 <- tick(); return(7, 8)
```

## Main results

* `boolImp`, `counterPkg`, `twoCalls` — the counter package and the context with two call
  sites.
* `echoSide`, `oneCall` — a stateless side and a context with one call site.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.CryptoPkgPlugTest

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig}

/-- The import signature of the tests: the operations `Bool`, called on lists of values. -/
def boolImp : ImpSig S where
  Op := Bool
  argTy _ := []
  resTy _ := []
  Q := Bool × List (Val S)
  A := List (Val S)
  query := Prod.mk
  answer _ a := a

/-- A side package with a counter cell `0` of type `t` started at `z`: `tick()` reads the cell
into the temporary `5`, writes `f(5)` to the cell and returns `5`. -/
def counterPkg (t : S.Ty) (z : Exp S) (f : S.Fn) (n : ParamId) (q : Bool → ℕ) :
    Game S (slotIface S (boolImp (S := S)).Op q) where
  init := []
  cells := [(0, t, z)]
  oracles := .repl 0 n (.decl true []
    (.assign 5 (.cell 0) (.setCell 0 (.app f [.var 5 [.idx 0]]) (.ret [.var 5 [.idx 0]] 0))))
  sites := []

/-- A context with two call sites of `tick`: `7 <- tick(); 8 <- tick(); return(7, 8)`. -/
def twoCalls {I : CvIface} (o : I.Orc) : Pkg S (boolImp (S := S)) I where
  init := []
  cells := []
  oracles := .decl o [] (.call [7] true [] (.call [8] true [] (.ret [.var 7 [], .var 8 []] 0)))
  sites := []

/-- The context with two call sites takes the counter package. -/
example (t : S.Ty) (z : Exp S) (f : S.Fn) (n : ParamId) (q : Bool → ℕ) {I : CvIface}
    (o : I.Orc) : (twoCalls (S := S) o).plugPkgOk (counterPkg t z f n q) = true := by
  rfl

/-- **Test T37.** The counter package plugged at two call sites: each site runs the body of
`tick` with its temporary tagged by the site, read at the empty replication indices of the
context, and assigns the returned value to the variable of the call. -/
example (t : S.Ty) (z : Exp S) (f : S.Fn) (n : ParamId) (q : Bool → ℕ) {I : CvIface}
    (o : I.Orc) :
    (twoCalls (S := S) o).plugPkg (counterPkg t z f n q) =
      { init := []
        cells := [(0, t, z)]
        oracles := .decl o []
          (.assign (plugTag [7] 5) (.cell 0)
            (.setCell 0 (.app f [.var (plugTag [7] 5) []])
              (.assign 7 (.var (plugTag [7] 5) [])
                (.assign (plugTag [8] 5) (.cell 0)
                  (.setCell 0 (.app f [.var (plugTag [8] 5) []])
                    (.assign 8 (.var (plugTag [8] 5) [])
                      (.ret [.var 7 [], .var 8 []] 0)))))))
        sites := [] } := by
  rfl

/-- A stateless side: `echo(x)` with the argument `1` returns `g(1, k)` for the key `0`. -/
def echoSide (t : S.Ty) (g : S.Fn) : Side S Bool where
  keys := [(0, t)]
  args _ := [1]
  res _ := [.app g [.var 1 [], .var 0 []]]

/-- A context calling `echo` once on the term `m`: `7 <- echo(m); return(7)`. -/
def oneCall {I : CvIface} (o : I.Orc) (m : Exp S) : Pkg S (boolImp (S := S)) I where
  init := []
  cells := []
  oracles := .decl o [] (.call [7] false [m] (.ret [.var 7 []] 0))
  sites := []

/-- **Test T37, stateless side.** The package of a stateless side plugs as the assignment of its
returned term, with the argument term `m` for the argument variable, after the draw of its key. -/
example (t : S.Ty) (g : S.Fn) (m : Exp S) (nq : Bool → ParamId) (q : Bool → ℕ)
    {I : CvIface} (o : I.Orc) :
    (oneCall (S := S) o m).plugPkg ((echoSide t g).toPkg [true, false] (fun _ => [t]) nq q) =
      { init := [(0, t)]
        cells := []
        oracles := .decl o [] (.assign 7 (.app g [m, .var 0 []]) (.ret [.var 7 []] 0))
        sites := [] } := by
  rfl

end CatCrypt.GameLang.CryptoPkgPlugTest
