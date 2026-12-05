/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.CryptoPkg
public import CatCryptCore.GameLang.Pass.Coll

/-!
# Tests of side packages

A stateless side with two operations, over any signature with a type `t`: the key `k` is drawn
at the first activation, `get()` returns `k` and `echo(x)` returns `x`. Its package is a side
package, and its replication accepts every adversary within the grade as its keyed game. The
collision equivalence is an equivalence of side packages by `CvEquiv.ofSides` at any replication
parameter, with the bound of `collEquiv`.

```
keys:  k <-R t
get()   := return k
echo(x) := return x
```

## Main results

* `twoSide`, `twoSide_toPkgOk` — the two-operation side and its side conditions.
* `twoSide_sideB`, `twoSide_accept` — its package is a side package with the acceptance of its
  keyed game.
* `collL_toPkgOk`, `collR_toPkgOk`, `collEquivP` — the collision equivalence of side packages.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.CryptoPkgTest

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open scoped ENNReal

variable {S : CvSig}

/-- A stateless side with two operations: `true` is `get()`, returning the key `0`, and `false`
is `echo(x)`, returning its argument `1`. -/
def twoSide (t : S.Ty) : Side S Bool where
  keys := [(0, t)]
  args b := if b then [] else [1]
  res b := if b then [.var 0 []] else [.var 1 []]

/-- The side conditions of the package of `twoSide`. -/
theorem twoSide_toPkgOk (t : S.Ty) : (twoSide t).toPkgOk [true, false] = true := by
  simp [Side.toPkgOk, twoSide, Side.keyVars, Exp.simpleInList, Exp.simpleIn]

/-- The package of `twoSide` is a side package. -/
theorem twoSide_sideB (t : S.Ty) (argTy : Bool → List S.Ty) (nq : Bool → ParamId)
    (q : Bool → ℕ) : ((twoSide t).toPkg [true, false] argTy nq q).SideB = true :=
  (twoSide t).sideB_toPkg _ argTy nq q (twoSide_toPkgOk t)

/-- **The replication of the package of `twoSide`** accepts every adversary within the grade as
the keyed game of the side. -/
theorem twoSide_accept (t : S.Ty) (argTy : Bool → List S.Ty) (nq : Bool → ParamId)
    (q : Bool → ℕ) (ρ : ParamVal) (hρ : ∀ o, q o ≤ ρ (nq o)) (dflt : List (Val S))
    (B : OracleAdv (Bool × List (Val S)) (List (Val S)) Bool)
    (hB : B.IsSlotBound Prod.fst q) :
    (((twoSide t).toPkg [true, false] argTy nq q).repl ρ dflt).accept B =
      (twoSide t).keyed.accept B :=
  (twoSide t).accept_toPkg _ argTy nq q ρ hρ (fun o => by cases o <;> simp)
    (twoSide_toPkgOk t) dflt B hB

/-- The side conditions of the package of the left side of the collision equivalence. -/
theorem collL_toPkgOk (c : CollCert S) : c.collL.toPkgOk [()] = true := by
  simp [Side.toPkgOk, CollCert.collL, CollCert.y, Side.keyVars, Exp.simpleInList, Exp.simpleIn]

/-- The side conditions of the package of the right side of the collision equivalence. -/
theorem collR_toPkgOk (c : CollCert S) : c.collR.toPkgOk [()] = true := by
  simp [Side.toPkgOk, CollCert.collR, Side.keyVars, Exp.simpleInList, Exp.simpleIn]

/-- **The collision equivalence of side packages**, with the replication parameter `nq` and the
answer `dflt`. -/
noncomputable def collEquivP (c : CollCert S) (nq : Unit → ParamId) (dflt : List (Val S)) :
    CvEquiv S :=
  CvEquiv.ofSides (fun _ => [c.t]) (fun _ => [S.boolTy]) c.collL c.collR [()]
    (fun _ => List.mem_singleton_self _) nq (fun _ _ _ => rfl) dflt (collL_toPkgOk c)
    (collR_toPkgOk c)
    (fun B => ⨅ (q : ℕ) (_ : B.IsQueryBound q),
      (q : ℝ≥0∞) * collProb (S.dist c.t) fun v => (⟨c.t, v⟩ : Val S))
    fun B => le_iInf₂ fun q hq => c.advantage_coll_le B q hq

/-- The collision equivalence of side packages has the bound of `collEquiv` at every grade. -/
example (c : CollCert S) (nq : Unit → ParamId) (dflt : List (Val S)) (q : Unit → ℕ)
    (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool) :
    (collEquivP c nq dflt).bound q B = c.collEquiv.bound q B :=
  rfl

end CatCrypt.GameLang.CryptoPkgTest
