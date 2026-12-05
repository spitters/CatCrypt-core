/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Reflect
public import CatCryptCore.GameLang.SyntaxTest

/-!
# Tests of `gameBody%`

The four oracle bodies of the FDH fixture of `CatCrypt.GameLang.SyntaxTest`, written as Lean
`do` blocks, read by `gameBody%` to the hand-written bodies; draws, calls of imported oracles,
cell writes, events and the continuation of an `if`; and terms, bodies and expected types
outside the fragment, rejected with their error messages.

## Main results

* `fdhOHDo`, `fdhOgenDo`, `fdhOSDo`, `fdhOTDo` — the FDH bodies as `do` blocks.
* `domImp`, `oq` — an import signature with one oracle, and that oracle.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.ReflectTest

open CatCrypt.GameLang CatCrypt.GameLang.SyntaxTest

/-! ### Names of the FDH fixture -/

/-- The hash key. -/
abbrev hk : Var := 0
/-- The argument of the hash oracle. -/
abbrev x : Var := 1
/-- The seed. -/
abbrev r : Var := 2
/-- The public key. -/
abbrev pk : Var := 3
/-- The secret key. -/
abbrev sk : Var := 4
/-- The signed messages. -/
abbrev m : Var := 5
/-- The message of a forgery. -/
abbrev m' : Var := 6
/-- The signature of a forgery. -/
abbrev s : Var := 7
/-- The index variable of the `find`. -/
abbrev u : Var := 8
/-- The replication index of the hash oracle. -/
abbrev iH : RepIdx := 0
/-- The replication index of the signing oracle. -/
abbrev iS : RepIdx := 1
/-- The number of signing queries. -/
abbrev qS : ParamId := 1

/-! ### The FDH bodies as `do` blocks -/

/-- `OH(x) := return(hash(hk, x[iH]))`. -/
noncomputable def fdhOHDo : Body fdhSig (ImpSig.empty fdhSig) := gameBody% do
  return FdhFn.hash hk x[iH]

example : fdhOHDo = fdhOH := rfl

/-- `Ogen() := pk <- pkgen(r); sk <- skgen(r); return(pk)`. -/
noncomputable def fdhOgenDo : Body fdhSig (ImpSig.empty fdhSig) := gameBody% do
  let pk := FdhFn.pkgen r
  let sk := FdhFn.skgen r
  returnAt 1 pk

example : fdhOgenDo = fdhOgen := rfl

/-- `OS(m) := return(invf(sk, hash(hk, m[iS])))`. -/
noncomputable def fdhOSDo : Body fdhSig (ImpSig.empty fdhSig) := gameBody% do
  returnAt 2 (FdhFn.invf sk (FdhFn.hash hk m[iS]))

example : fdhOSDo = fdhOS := rfl

/-- The forgery test `OT(m', s)`. -/
noncomputable def fdhOTDo : Body fdhSig (ImpSig.empty fdhSig) := gameBody% do
  if FdhFn.eq (FdhFn.f pk s) (FdhFn.hash hk m') then
    if let some u := find qS (defined m[u] && FdhFn.eq m' m[u]) then
      yield
    else
      abort FdhEvName.forge
  else
    yield

example : fdhOTDo = fdhOT := rfl

/-! ### Draws, calls, cells, events and the continuation of an `if` -/

/-- An import signature with one oracle of type `dom → dom`. -/
def domImp : ImpSig fdhSig where
  Op := Unit
  argTy := fun _ => [FdhTy.dom]
  resTy := fun _ => [FdhTy.dom]
  Q := Unit
  A := Unit
  query := fun _ _ => ()
  answer := fun _ _ => []

/-- The imported oracle of `domImp`. -/
abbrev oq : domImp.Op := ()

/-- A cell. -/
abbrev ctr : CellId := 0

/-- A draw, a call with one result, a call whose results are discarded, and a cell write. -/
example : (gameBody% do
      let s ← sample FdhTy.dom
      let x ← oq s
      oq x
      ctr := x
      return (x, ctr) : Body fdhSig domImp) =
    .sample 7 FdhTy.dom (.call [1] () [.var 7 []] (.call [] () [.var 1 []]
      (.setCell 0 (.var 1 []) (.ret [.var 1 [], .cell 0] 0)))) := rfl

/-- A call with two results. -/
example : (gameBody% do
      let (x, s) ← oq hk
      yield : Body fdhSig domImp) =
    .call [1, 7] () [.var 0 []] .yield := rfl

/-- An `if` without `else`: its continuation is copied into both branches. -/
example : (gameBody% do
      if FdhFn.eq x m[iS] then
        event FdhEvName.forge x
      return () : Body fdhSig (ImpSig.empty fdhSig)) =
    .ite (.app FdhFn.eq [.var 1 [], .var 5 [.idx 1]])
      (.event FdhEvName.forge [.var 1 []] (.ret [] 0)) (.ret [] 0) := rfl

/-! ### Rejections -/

/--
error: gameBody%: this term is outside the fragment (names, array reads `x[m]`, `defined x[m]`, applications of function symbols)
-/
#guard_msgs in
example : Body fdhSig (ImpSig.empty fdhSig) := gameBody% do
  return x + hk

/--
error: gameBody%: the body ends without `return`, `returnAt`, `yield`, `abort` or a branch
-/
#guard_msgs in
example : Body fdhSig (ImpSig.empty fdhSig) := gameBody% do
  let x := FdhFn.hash hk x

/-- error: gameBody%: `iH` is not a variable -/
#guard_msgs in
example : Body fdhSig (ImpSig.empty fdhSig) := gameBody% do
  let x ← sample FdhTy.dom
  return iH[x]

/-- error: gameBody%: the expected type
  ℕ
is not `Body S Imp` -/
#guard_msgs in
example : ℕ := gameBody% do
  yield

end CatCrypt.GameLang.ReflectTest
