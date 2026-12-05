/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.WF
public import CatCryptCore.GameLang.SyntaxTest

/-!
# Tests of the well-formedness check on the FDH game

The check `Pkg.wfB` accepts the initial FDH game of `SyntaxTest`, and refuses four variants of
it: a read of an array not known defined, a read at the index of a `find` without its `defined`
condition, two definitions of one array cell on a path, and an ill-typed term. It accepts a game
whose `get` and `let` patterns bind variables typed only by their patterns, and a game whose
oracles are copied to the sites of the two branches of a test, but not copies in parallel. Each
test closes by `decide`.

## Main results

* `fdhUndef`, `fdhNoDefined`, `fdhTwice`, `fdhIllTyped` — the refused variants.
* `tblSig`, `tblGame` — a signature with a table, and the game with pattern-bound variables.
* `fdhSplit`, `fdhDup` — copies of the oracles of a site at the sites of two branches of one
  body, accepted, and in parallel, refused.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.WFTest

open SyntaxTest

/-- The initial FDH game is well-formed. -/
example : fdhGame.wfB = true := by decide

/-- The context of the site of `Ogen`'s return: no replication index, and the hash key, the
seed and the two keys known defined. -/
example : (fdhGame.siteCtx 1).map (fun c => (c.cur, c.facts.map Prod.fst)) =
    some ([], [4, 3, 0, 2]) := by decide

/-- The variables the test oracle defines: its `find` index. -/
example : fdhOT.defs = [8] := by decide

/-- The FDH game with the signing oracle reading the argument `m'` of the test oracle, which is
not known defined there. -/
noncomputable def fdhUndef : Game fdhSig fdhIface :=
  { fdhGame with sites := [(1, .par (.repl 1 1 (.decl FdhOrcName.sign [(5, FdhTy.dom)]
      (.ret [.var 6 []] 2))) (.decl FdhOrcName.test [(6, FdhTy.dom), (7, FdhTy.dom)] fdhOT))] }

/-- A read of an array not known defined is refused. -/
example : fdhUndef.wfB = false := by decide

/-- The FDH game with the test oracle reading `m[u]` without the condition `defined(m[u])`. -/
noncomputable def fdhNoDefined : Game fdhSig fdhIface :=
  { fdhGame with sites := [(1, .par (.repl 1 1 (.decl FdhOrcName.sign [(5, FdhTy.dom)] fdhOS))
      (.decl FdhOrcName.test [(6, FdhTy.dom), (7, FdhTy.dom)]
        (.find (.cons [(8, 1)] [] (.app FdhFn.eq [.var 6 [], .var 5 [.var 8 []]]) .yield .nil)
          .yield)))] }

/-- A read at the indices of a `find` without its `defined` condition is refused. -/
example : fdhNoDefined.wfB = false := by decide

/-- The FDH game whose key generation defines `pk` twice. -/
noncomputable def fdhTwice : Game fdhSig fdhIface :=
  { fdhGame with oracles := (.par (.repl 0 0 (.decl FdhOrcName.hash [(1, FdhTy.dom)] fdhOH))
      (.decl FdhOrcName.gen [] (.assign 3 (.app FdhFn.pkgen [.var 2 []]) fdhOgen))) }

/-- Two definitions of one array cell on a path are refused. -/
example : fdhTwice.wfB = false := by decide

/-- The FDH game whose hash oracle applies the hash to its arguments in the wrong order. -/
noncomputable def fdhIllTyped : Game fdhSig fdhIface :=
  { fdhGame with oracles := (.par (.repl 0 0 (.decl FdhOrcName.hash [(1, FdhTy.dom)]
      (.ret [.app FdhFn.hash [.var 1 [.idx 0], .var 0 []]] 0)))
      (.decl FdhOrcName.gen [] fdhOgen)) }

/-- An ill-typed term is refused. -/
example : fdhIllTyped.wfB = false := by decide

/-- The FDH signature with one table of domain elements. -/
noncomputable def tblSig : CvSig where
  Ty := FdhTy
  Car := fdhCar
  dist := fun _ => PMF.pure default
  Fn := FdhFn
  dom := fdhDom
  cod := fdhCod
  interp := fun g _ => ⟨fdhCod g, default⟩
  boolTy := .bool
  ofBool := fun b => (b : Bool)
  idxTy := .idx
  ofIdx := fun n => (n : ℕ)
  toIdx := fun n => (n : ℕ)
  toIdx_ofIdx := fun _ => rfl
  EvName := FdhEvName
  TblName := Unit
  tblTy := fun _ => [FdhTy.dom]

/-- A game whose oracle `hash(x)` inserts `x` into the table, then looks up an entry `y` equal
to `x` and inserts it again, and otherwise binds `a` and `b` by the pattern `eq(a, b)` against
`eq(x, x)`. -/
noncomputable def tblGame : Game tblSig fdhIface where
  init := []
  cells := []
  oracles := .decl FdhOrcName.hash [(1, FdhTy.dom)]
    (.insert () [.var 1 []] <|
      .get () [.var 9 FdhTy.dom] (.app FdhFn.eq [.var 9 [], .var 1 []])
        (.insert () [.var 9 []] .yield) <|
      .letPat (.app FdhFn.eq [.var 10 FdhTy.dom, .var 11 FdhTy.dom])
        (.app FdhFn.eq [.var 1 [], .var 1 []])
        (.insert () [.var 10 []] .yield) .yield)
  sites := []

/-- A variable bound by the pattern of a `get`, or nested in the pattern of a `let`, has its
declared type: the game is well-formed. -/
example : tblGame.wfB = true := by decide

/-- The oracle set of site `1` of the FDH game: the signing and the test oracle. -/
noncomputable def fdhSignTest : OSet fdhSig (ImpSig.empty fdhSig) fdhIface :=
  .par (.repl 1 1 (.decl FdhOrcName.sign [(5, FdhTy.dom)] fdhOS))
    (.decl FdhOrcName.test [(6, FdhTy.dom), (7, FdhTy.dom)] fdhOT)

/-- The FDH game whose key generation tests whether `pk` is defined and returns to site `1` or
site `3`, each making a copy of the signing and the test oracle available, as an `expand` of
CryptoVerif copies the continuation of a test into both branches. -/
noncomputable def fdhSplit : Game fdhSig fdhIface :=
  { fdhGame with
    oracles := .par (.repl 0 0 (.decl FdhOrcName.hash [(1, FdhTy.dom)] fdhOH))
      (.decl FdhOrcName.gen []
        (.assign 3 (.app FdhFn.pkgen [.var 2 []]) <|
          .assign 4 (.app FdhFn.skgen [.var 2 []]) <|
          .ite (.isDef 3 []) (.ret [.var 3 []] 1) (.ret [.var 3 []] 3)))
    sites := [(1, fdhSignTest), (3, fdhSignTest)] }

/-- Two copies of an oracle at the sites of the two branches of one body define the same
variables at exclusive sites: the game is well-formed. -/
example : fdhSplit.wfB = true := by decide

/-- The paths of the two signing oracles of `fdhSplit` fork at the key generation, the
declaration at position `1`. -/
example : (fdhSplit.declPath 2, fdhSplit.declPath 4) = ([(1, 1)], [(1, 3)]) := by decide

/-- The FDH game with two copies of the oracles of site `1` in parallel. -/
noncomputable def fdhDup : Game fdhSig fdhIface :=
  { fdhGame with sites := [(1, .par fdhSignTest fdhSignTest)] }

/-- Two declarations defining the same variables that are available together are refused. -/
example : fdhDup.wfB = false := by decide

end CatCrypt.GameLang.WFTest
