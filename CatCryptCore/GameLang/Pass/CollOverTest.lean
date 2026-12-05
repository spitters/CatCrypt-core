/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.CollOver
public import CatCryptCore.GameLang.Pass.CollTest

/-!
# Tests of collision elimination over imports

A package over one imported operation `get()`, returning a block, that compares a block drawn at
the first activation with its argument:

```
package:  r₀ <-R blk;  O(x₅ : blk) := y₇ <- call get(); z₆ <- eq(r₀, x₅); return z₆
context:               O(x₅ : blk) := y₇ <- call inl get(); z₆ <- call inr test(x₅); return z₆
```

## Main results

* `tImp`, `tPkg`, `tCtx` — the imports, the package and its context over the imports and the test.
* `t_collCtxOver` — the context keeps the call of the import and turns the test into a call of the
  test, by `decide`.
* `t_realizes_sum_coll` — the middle step over every keyed game of the imports.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.CollOverTest

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang.CollTest
open scoped ENNReal

/-- The imports of the test: one operation `get()` answering a block. -/
def tImp : ImpSig tSig where
  Op := Unit
  argTy _ := []
  resTy _ := [TTy.blk]
  Q := Unit
  A := Bool
  query _ _ := ()
  answer _ b := [⟨TTy.blk, (b : Bool)⟩]

/-- The package: `r₀ <-R blk; O(x₅) := y₇ <- call get(); z₆ <- eq(r₀, x₅); return z₆`. -/
def tPkg : Pkg tSig tImp tIface where
  init := [(0, TTy.blk)]
  cells := []
  oracles := .decl () [(5, TTy.blk)]
    (.call [7] () [] (.assign 6 (.app TFn.eq [.var 0 [], .var 5 []]) (.ret [.var 6 []] 0)))
  sites := []

/-- The context: `O(x₅) := y₇ <- call inl get(); z₆ <- call inr test(x₅); return z₆`. -/
def tCtx : Pkg tSig (tImp.sum (collImp tSig)) tIface where
  init := []
  cells := []
  oracles := .decl () [(5, TTy.blk)]
    (.call [7] (.inl ()) [] (.call [6] (.inr ()) [.var 5 []] (.ret [.var 6 []] 0)))
  sites := []

/-- **Test of `collCtxOver`.** The call of the import stays a call of the left operations, and
the test becomes a call of the test. -/
theorem t_collCtxOver : collCtxOver tCert tPkg = tCtx := by decide

/-- **Test of the middle step over imports**, at every keyed game of the imports: the context
over the test game realizes it over the failing test game with the number of tests times the
collision probability of a block. -/
theorem t_realizes_sum_coll (ρ : ParamVal) (K : KeyedGame tImp.Q tImp.A)
    (m : (ζ : Type) → Env (Strat ζ (CvCall tIface) (CvOut tIface)) ζ → ℕ)
    (hm : ∀ ζ Z, ((tCtx.den ρ tEnc).prot.reduction Z).IsQueryBound (m ζ Z)) :
    Realizes (tCtx.sysOver ρ tEnc (K.sum (collReal (tSig.dist TTy.blk)
        fun v => (⟨TTy.blk, v⟩ : Val tSig))))
      (tCtx.sysOver ρ tEnc (K.sum (collIdeal (Val tSig))))
      fun ζ Z => (m ζ Z : ℝ≥0∞) * collProb (tSig.dist TTy.blk) fun v => (⟨TTy.blk, v⟩ : Val tSig) :=
  Pkg.realizes_sysOver_sum_coll ρ tEnc tCtx K _ _ m hm

end CatCrypt.GameLang.CollOverTest
