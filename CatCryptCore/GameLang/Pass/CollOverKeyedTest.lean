/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.CollOverKeyed
public import CatCryptCore.GameLang.Pass.CollOverTest

/-!
# Tests of collision elimination over imports

The package of `CollOverTest`, over one imported operation `get()`, comparing a block drawn at
the first activation with its argument:

```
package:            r₀ <-R blk;  O(x₅ : blk) := y₇ <- call get(); z₆ <- eq(r₀, x₅); return z₆
eliminated:                      O(x₅ : blk) := y₇ <- call get(); z₆ <- false();     return z₆
```

## Main results

* `tFalse` — the package with the test replaced by `false()` and the draw removed.
* `t_simplifyCollOver` — the pass gives it, by `decide`.
* `t_simplifyColl_sound_over` — over every keyed game of the imports, the package realizes it
  with bound the number of tests times the collision probability of a block.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.CollOverKeyedTest

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang.CollTest CatCrypt.GameLang.CollOverTest
open scoped ENNReal

/-- The package with the test replaced by `false()` and the draw removed. -/
def tFalse : Pkg tSig tImp tIface where
  init := []
  cells := []
  oracles := .decl () [(5, TTy.blk)]
    (.call [7] () [] (.assign 6 (.app TFn.ff []) (.ret [.var 6 []] 0)))
  sites := []

/-- **Test of `simplifyCollOver`.** The test becomes `false()` and the draw is removed. -/
theorem t_simplifyCollOver : simplifyCollOver tCert tPkg = some tFalse := by decide

/-- **Test of collision elimination over imports**, at every keyed game of the imports. -/
theorem t_simplifyColl_sound_over (ρ : ParamVal) (K : KeyedGame tImp.Q tImp.A)
    (m : (ζ : Type) → Env (Strat ζ (CvCall tIface) (CvOut tIface)) ζ → ℕ)
    (hm : ∀ ζ Z, ((tCtx.den ρ tEnc).prot.reduction Z).IsQueryBound (m ζ Z)) :
    Realizes (tPkg.sysOver ρ tEnc K) (tFalse.sysOver ρ tEnc K)
      fun ζ Z => (m ζ Z : ℝ≥0∞) * collProb (tSig.dist TTy.blk) fun v => (⟨TTy.blk, v⟩ : Val tSig) :=
  simplifyColl_sound_over tCert ρ tEnc K t_simplifyCollOver m (t_collCtxOver ▸ hm)

end CatCrypt.GameLang.CollOverKeyedTest
