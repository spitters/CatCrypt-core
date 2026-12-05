/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Syntax

/-!
# Tests of the game-language syntax: the initial FDH game

The initial game of CryptoVerif's proof of full-domain hash, written in the syntax of
`CatCrypt.GameLang`: the hash key `hk` and the seed `r` are drawn at the first activation, the
hash oracle `OH` is replicated `qH` times, key generation `Ogen` returns the public key and makes
the signing oracle `OS` (replicated `qS` times) and the forgery test `OT` available.

```
foreach iH <= qH do OH(x : D) := return(hash(hk, x))
| Ogen() := pk <- pkgen(r); sk <- skgen(r); return(pk);
    (foreach iS <= qS do OS(m : D) := return(invf(sk, hash(hk, m[iS])))
     | OT(m' : D, s : D) := if eq(f(pk, s), hash(hk, m')) then
         find u <= qS suchthat defined(m[u]) && eq(m', m[u]) then yield else event_abort forge
       else yield)
```

The interpretations of the function symbols are placeholders; the tests concern the syntax only.

## Main results

* `fdhSig`, `fdhIface` — the signature and the interface of the fixture.
* `fdhOH`, `fdhOgen`, `fdhOS`, `fdhOT`, `fdhGame` — the oracle bodies and the game.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.SyntaxTest

open CatCrypt.Crypto.CryptoVerifLogic (CvIface)

/-- Type codes of the FDH fixture. -/
inductive FdhTy
  /-- Hash keys. -/
  | key
  /-- Seeds of key generation. -/
  | seed
  /-- Public keys. -/
  | pk
  /-- Secret keys. -/
  | sk
  /-- The domain of the permutation. -/
  | dom
  /-- Booleans. -/
  | bool
  /-- Replication indices. -/
  | idx
  deriving DecidableEq

/-- Carriers of the FDH fixture: Booleans, and natural numbers for every other type. -/
def fdhCar : FdhTy → Type
  | .bool => Bool
  | _ => ℕ

instance (t : FdhTy) : DecidableEq (fdhCar t) := by
  cases t <;> unfold fdhCar <;> infer_instance

instance (t : FdhTy) : Inhabited (fdhCar t) := by
  cases t <;> unfold fdhCar <;> infer_instance

/-- Function symbols of the FDH fixture. -/
inductive FdhFn
  /-- The keyed hash. -/
  | hash
  /-- Public key from a seed. -/
  | pkgen
  /-- Secret key from a seed. -/
  | skgen
  /-- The trapdoor permutation. -/
  | f
  /-- Its inverse. -/
  | invf
  /-- Equality on the domain. -/
  | eq
  /-- Conjunction. -/
  | and
  deriving DecidableEq

/-- Argument types of the function symbols. -/
def fdhDom : FdhFn → List FdhTy
  | .hash => [.key, .dom]
  | .pkgen | .skgen => [.seed]
  | .f => [.pk, .dom]
  | .invf => [.sk, .dom]
  | .eq => [.dom, .dom]
  | .and => [.bool, .bool]

/-- Result types of the function symbols. -/
def fdhCod : FdhFn → FdhTy
  | .hash | .f | .invf => .dom
  | .pkgen => .pk
  | .skgen => .sk
  | .eq | .and => .bool

/-- Events of the FDH fixture. -/
inductive FdhEvName
  /-- A forgery. -/
  | forge
  deriving DecidableEq

/-- The signature of the FDH fixture. -/
noncomputable def fdhSig : CvSig where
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
  TblName := Empty
  tblTy := Empty.elim

/-- Oracles of the FDH fixture. -/
inductive FdhOrcName
  /-- Key generation. -/
  | gen
  /-- The hash. -/
  | hash
  /-- Signing. -/
  | sign
  /-- The forgery test. -/
  | test
  deriving DecidableEq

/-- The interface of the FDH fixture, with trivial indices, arguments and results. -/
def fdhIface : CvIface where
  Orc := FdhOrcName
  Idx := fun _ => Unit
  fin := fun _ => inferInstance
  decOrc := inferInstance
  decIdx := fun _ => inferInstance
  Arg := fun _ => Unit
  Res := fun _ => Unit
  Ev := Unit
  decEv := inferInstance

/-! Variables: `hk = 0`, `x = 1`, `r = 2`, `pk = 3`, `sk = 4`, `m = 5`, `m' = 6`, `s = 7`,
`u = 8`; replication indices `iH = 0`, `iS = 1`; parameters `qH = 0`, `qS = 1`. -/

/-- `OH(x) := return(hash(hk, x[iH]))`. -/
noncomputable def fdhOH : Body fdhSig (ImpSig.empty fdhSig) :=
  .ret [.app FdhFn.hash [.var 0 [], .var 1 [.idx 0]]] 0

/-- `Ogen() := pk <- pkgen(r); sk <- skgen(r); return(pk)`, making the oracles of site `1`
available. -/
noncomputable def fdhOgen : Body fdhSig (ImpSig.empty fdhSig) :=
  .assign 3 (.app FdhFn.pkgen [.var 2 []]) <|
  .assign 4 (.app FdhFn.skgen [.var 2 []]) <|
  .ret [.var 3 []] 1

/-- `OS(m) := return(invf(sk, hash(hk, m[iS])))`. -/
noncomputable def fdhOS : Body fdhSig (ImpSig.empty fdhSig) :=
  .ret [.app FdhFn.invf [.var 4 [], .app FdhFn.hash [.var 0 [], .var 5 [.idx 1]]]] 2

/-- `OT(m', s)`: when `s` is a valid signature of `m'`, a `find` over the signed messages; the
event `forge` when `m'` was not signed. -/
noncomputable def fdhOT : Body fdhSig (ImpSig.empty fdhSig) :=
  .ite (.app FdhFn.eq [.app FdhFn.f [.var 3 [], .var 7 []],
      .app FdhFn.hash [.var 0 [], .var 6 []]])
    (.find (.cons [(8, 1)] [(5, [.var 8 []])] (.app FdhFn.eq [.var 6 [], .var 5 [.var 8 []]])
        .yield .nil)
      (.abort FdhEvName.forge))
    .yield

/-- The initial FDH game. -/
noncomputable def fdhGame : Game fdhSig fdhIface where
  init := [(0, FdhTy.key), (2, FdhTy.seed)]
  cells := []
  oracles := .par (.repl 0 0 (.decl FdhOrcName.hash [(1, FdhTy.dom)] fdhOH))
    (.decl FdhOrcName.gen [] fdhOgen)
  sites := [(1, .par (.repl 1 1 (.decl FdhOrcName.sign [(5, FdhTy.dom)] fdhOS))
    (.decl FdhOrcName.test [(6, FdhTy.dom), (7, FdhTy.dom)] fdhOT))]

/-! ## Tests -/

/-- The game draws only in `init`: no body of its oracle sets samples. -/
example : fdhGame.oracles.hasSample = false ∧
    fdhGame.sites.all (fun e => !e.2.hasSample) = true := by decide

/-- No body of the game calls an imported oracle. -/
example : fdhOT.hasCall = false := by decide

/-- The test oracle reads `m`, and the signing oracle does not read `m'`. -/
example : fdhOT.occurs 5 = true ∧ fdhOS.occurs 6 = false := by decide

/-- Decidable equality of bodies distinguishes the hash and signing oracles. -/
example : fdhOH ≠ fdhOS := by decide

/-- The path `[0, 0]` of the test oracle leads to the `yield` of its `find` branch. -/
example : fdhOT.at? [0, 0] = some .yield := by decide

/-- The path `[0, 1]` of the test oracle leads to the `event_abort forge` after its `find`. -/
example : fdhOT.at? [0, 1] = some (.abort FdhEvName.forge) := by decide

/-- Replacing the abort by `yield` and reading it back. -/
example : (fdhOT.replace [0, 1] .yield).at? [0, 1] = some .yield := by decide

/-- The body at a path of the oracle set of site `1`: the signing oracle under `par` and
`repl`. -/
example : fdhGame.at? (some 1) [0, 0] = some fdhOS := by decide

/-- Substituting `hk` for the reads of `x[iH]` in the hash oracle. -/
example : fdhOH.subst (fun y ix => if y = 1 then .var 0 [] else .var y ix) .idx =
    .ret [.app FdhFn.hash [.var 0 [], .var 0 []]] 0 := by decide

end CatCrypt.GameLang.SyntaxTest
