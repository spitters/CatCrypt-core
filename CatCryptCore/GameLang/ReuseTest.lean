/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Reuse

/-!
# Tests of the replication of one-shot games

A one-shot game `tick` with one oracle `open(a)` that keeps a cell and returns a function of its
key and its argument, written as the body of a replicated oracle at the call index `0`:

```
tick:  keys k <-R kTy;  cell 0 := f()
       open(a) := cell 0 := f(cell 0, a); return g(k, a)
```

Its replication `tick.reuse q 0 nq` passes the side conditions, so the numbering protocol over
its denotation realizes the reusable reading at distance `0` (`t_realizes_reuse`), and its
replication accepts every adversary as the reading accepts the cut of the adversary
(`t_accept_reuse`). An adversary that calls `open` twice is cut at the grade `1` after its first
call (`t_cap_twice`).

## Main results

* `tick`, `tick_reuse_sideB`, `tick_reuse_sideOk`, `tick_reuse_decl` — the one-shot game and the
  side conditions of its replication.
* `t_accept_reuse`, `t_realizes_reuse` — `Pkg.accept_reuse` and `Pkg.realizes_reuse` at `tick`.
* `twice`, `t_cap_twice`, `t_accept_twice` — an adversary with two calls, its cut at grade `1`,
  and the acceptance of the replication at grade `1`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.ReuseTest

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent

variable {S : CvSig}

/-- The one-shot game `tick`: the key `0`, the cell `0` initially `f()`, and one oracle
`open(a)` that writes `f(cell 0, a)` to the cell `0` and returns `g(k, a)`, its argument read at
the call index `0`. -/
def tick (kTy aTy : S.Ty) (f g : S.Fn) : Game S (slotIface S Unit fun _ => 1) where
  init := [(0, kTy)]
  cells := [(0, aTy, .app f [])]
  oracles := .par (.decl () [(1, aTy)]
    (.setCell 0 (.app f [.cell 0, .var 1 [.idx 0]])
      (.ret [.app g [.var 0 [], .var 1 [.idx 0]]] 0))) .nil
  sites := []

/-- The replication of `tick` is a side package (a test, by evaluation of the check). -/
theorem tick_reuse_sideB (kTy aTy : S.Ty) (f g : S.Fn) (q : Unit → ℕ) (nq : Unit → ParamId) :
    ((tick kTy aTy f g).reuse q 0 nq).SideB = true := rfl

/-- The replication of `tick` passes the side conditions. -/
theorem tick_reuse_sideOk (kTy aTy : S.Ty) (f g : S.Fn) (q : Unit → ℕ)
    (nq : Unit → ParamId) : ((tick kTy aTy f g).reuse q 0 nq).sideOk nq = true := by
  simp [Pkg.sideOk, Pkg.reuse, OSet.reuse, tick, OSet.sideOk, OSet.sideDecls, Body.idxCur,
    Body.readsIn, Body.cellsIn, Body.cellIds, Body.defs, Exp.idxCurList, Exp.idxCur,
    Exp.readsInList, Exp.readsIn, Exp.cellIdsList, Exp.cellIds]

/-- The replication of `tick` declares its oracle. -/
theorem tick_reuse_decl (kTy aTy : S.Ty) (f g : S.Fn) (q : Unit → ℕ) (nq : Unit → ParamId)
    (o : Unit) : (((tick kTy aTy f g).reuse q 0 nq).oracles.sideDecl? o).isSome = true := by
  simp [Pkg.reuse, OSet.reuse, tick, OSet.sideDecl?]

/-- **Test of `Pkg.accept_reuse`.** -/
theorem t_accept_reuse (kTy aTy : S.Ty) (f g : S.Fn) (q : Unit → ℕ) (nq : Unit → ParamId)
    (ρ : ParamVal) (hρ : ∀ o, ρ (nq o) = q o) (dflt : List (Val S))
    (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool) :
    (((tick kTy aTy f g).reuse q 0 nq).repl ρ dflt).accept B =
      (((tick kTy aTy f g).reuse q 0 nq).sideKeyed ρ dflt).accept (B.cap q Prod.fst dflt) := by
  rw [Pkg.accept_reuse ρ dflt q 0 nq (tick kTy aTy f g) (tick_reuse_sideOk kTy aTy f g q nq)
    (tick_reuse_sideB kTy aTy f g q nq) hρ (tick_reuse_decl kTy aTy f g q nq) B]

/-- **Test of `Pkg.realizes_reuse`.** -/
theorem t_realizes_reuse (kTy aTy : S.Ty) (f g : S.Fn) (q : Unit → ℕ) (nq : Unit → ParamId)
    (ρ : ParamVal) (hρ : ∀ o, ρ (nq o) = q o) (dflt : List (Val S)) :
    Realizes ((OProt.number q dflt).sys
        (((tick kTy aTy f g).reuse q 0 nq).keyedGame ρ (slotEnc S Unit q)))
      (OProt.oracle.sys ((((tick kTy aTy f g).reuse q 0 nq).sideKeyed ρ dflt).over
        (OProt.cut Prod.fst q dflt))) fun _ _ => 0 := by
  convert Pkg.realizes_reuse ρ dflt q 0 nq (tick kTy aTy f g)
    (tick_reuse_sideOk kTy aTy f g q nq) (tick_reuse_sideB kTy aTy f g q nq) hρ
    (tick_reuse_decl kTy aTy f g q nq) using 0

/-- An adversary that calls `open(v)` twice and outputs whether the second answer is `d`. -/
def twice (v : Val S) (d : List (Val S)) : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool :=
  .query ((), [v]) fun _ => .query ((), [v]) fun r => .ret (r == d)

/-- At the grade `1` the second call of `twice` is cut: it is answered `d` without a query. -/
theorem t_cap_twice (v : Val S) (d : List (Val S)) :
    (twice v d).cap (fun _ => 1) Prod.fst d = .query ((), [v]) fun _ => .ret (d == d) := by
  simp [twice, OracleAdv.cap]

/-- At the grade `1`, the replication of `tick` accepts `twice` as the reusable reading accepts
the adversary with one call whose output is `true`. -/
theorem t_accept_twice (kTy aTy : S.Ty) (f g : S.Fn) (nq : Unit → ParamId) (ρ : ParamVal)
    (hρ : ∀ o, ρ (nq o) = 1) (v : Val S) (d : List (Val S)) :
    (((tick kTy aTy f g).reuse (fun _ => 1) 0 nq).repl ρ d).accept (twice v d) =
      (((tick kTy aTy f g).reuse (fun _ => 1) 0 nq).sideKeyed ρ d).accept
        (.query ((), [v]) fun _ => .ret (d == d)) := by
  rw [t_accept_reuse kTy aTy f g (fun _ => 1) nq ρ hρ d, t_cap_twice]

end CatCrypt.GameLang.ReuseTest
