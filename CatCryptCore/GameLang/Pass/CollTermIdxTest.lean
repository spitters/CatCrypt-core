/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.CollTermIdx
public import CatCryptCore.GameLang.Pass.CollTermTest

/-!
# Tests of collision laws over replicated draws

On the fixture of `CollTermTest`, a replicated oracle draws a block `x₁` in each instance and
tests the law `eq(x₁, x₁) = false()` twice, once at the indices of the instance and once at an
index read from its argument:

```
game:    foreach i₀ <= n₀ do O(x₅ : blk) :=
           x₁ <-R blk; z₆ <- eq(eq(x₁[i₀], x₁[i₀]), false());
           z₇ <- eq(eq(x₁[x₅[i₀]], x₁[x₅[i₀]]), false()); return z₆
result:  foreach i₀ <= n₀ do O(x₅ : blk) :=
           x₁ <-R blk; z₆ <- false(); z₇ <- false(); return z₆
```

The statement of the law holds with probability `0`, also at the default values. The variant
that assigns `x₁` after its draw is refused. On the HPKE Base import, the indexed law over the
draw `69` of `keys_t` in the oracle `Ochall` of game 20 passes the check and replaces no test:
game 20 has no equality test reading `69`, and the step does not produce game 21.

## Main results

* `iXs`, `iLhs`, `iRhs`, `iGame`, `iGame'`, `iGameBad` — the fixture.
* `t_idx_valid` — the indexed statement of the law.
* `t_idx_simplify`, `t_idx_refusal` — the pass accepts the fixture and refuses the variant.
* `t_idx_sound` — soundness on the fixture.
* `t_hpke_lawIdx`, `t_hpke_lawIdx_ne` — the HPKE Base game 20 instance.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.CollTermIdxTest

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang.CollTermTest
open scoped ENNReal

/-- The draws of the law: the block `x₁`. -/
def iXs : List (Var × tSig.Ty) := [(1, TTy.blk)]

/-- The left side of the law, `eq(x₁, x₁)`. -/
def iLhs : Exp tSig := .app TFn.eq [.var 1 [], .var 1 []]

/-- The right side of the law, `false()`. -/
def iRhs : Exp tSig := .app TFn.ff []

/-- The test of the law at the index list `ix`. -/
def iTest (ix : List (Exp tSig)) : Exp tSig :=
  .app TFn.eq [.app TFn.eq [.var 1 ix, .var 1 ix], .app TFn.ff []]

/-- The game: a replicated draw of `x₁`, tested at the indices of the instance and at an index
read from the argument. -/
def iGame : Game tSig tIface where
  init := []
  cells := []
  oracles := .repl 0 0 (.decl () [(5, TTy.blk)]
    (.sample 1 TTy.blk (.assign 6 (iTest [.idx 0])
      (.assign 7 (iTest [.var 5 [.idx 0]]) (.ret [.var 6 [.idx 0]] 0)))))
  sites := []

/-- The game with both tests replaced by `false()`. -/
def iGame' : Game tSig tIface where
  init := []
  cells := []
  oracles := .repl 0 0 (.decl () [(5, TTy.blk)]
    (.sample 1 TTy.blk (.assign 6 (.app TFn.ff [])
      (.assign 7 (.app TFn.ff []) (.ret [.var 6 [.idx 0]] 0)))))
  sites := []

/-- The game that assigns `x₁` after its draw. -/
def iGameBad : Game tSig tIface where
  init := []
  cells := []
  oracles := .repl 0 0 (.decl () [(5, TTy.blk)]
    (.sample 1 TTy.blk (.assign 6 (iTest [.idx 0])
      (.assign 1 (.app TFn.ff []) (.ret [.var 6 [.idx 0]] 0)))))
  sites := []

/-- **The indexed statement of the law holds** with probability `0`: `eq(x, x)` is `true()` at
every value, the default value included. -/
theorem t_idx_valid : CollTerm.LawIdxValid iXs iLhs iRhs 0 := by
  refine CollTerm.LawIdxValid.of_lawValid (fun e => le_of_eq
    ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun vs _ heq => ?_))) ?_
  · simp only [iLhs, iRhs, Exp.eval, Exp.evalList, tSig, tInterp] at heq
    exact absurd heq (by intro h; cases h)
  · intro h
    cases h

/-- **The pass accepts the fixture** and replaces both tests. -/
theorem t_idx_simplify :
    simplifyLawIdx tSyms iXs iLhs iRhs [()] iGame = some iGame' := by
  decide +kernel

/-- **The pass refuses a later assignment of a draw of the law.** -/
theorem t_idx_refusal : simplifyLawIdx tSyms iXs iLhs iRhs [()] iGameBad = none := by
  decide +kernel

/-- **Soundness on the fixture**, with bound `0` times the number of instances. -/
theorem t_idx_sound (ρ : ParamVal) :
    Indist (iGame.game ρ tEnc).sys (iGame'.game ρ tEnc).sys fun _ _ => 0 := by
  simpa using simplifyLawIdx_sound ρ tEnc tSyms t_syms_valid (fun _ => t_syms_eqAt _ _)
    t_idx_valid t_idx_simplify

section HPKE

open CatCrypt.Crypto.CryptoVerifLogic.Import.HPKEBase

/-- **The HPKE Base game 20 instance.** The indexed law over the draw `69` of `keys_t`, drawn by
`Ochall` and read at an index found by a `find` in `Oadec`, passes the check and leaves game 20
unchanged: no equality test of the game reads `69`. -/
theorem t_hpke_lawIdx :
    simplifyLawIdx hpkeSyms [(69, HpkeCvTy.keys_t)] (.var 69 []) (.app HpkeCvFn.mode_base [])
      [HpkeCvOrc.Ochall] (hpkeCvG₂₀ hpkeCvPrims₀ 0 0 0) = some (hpkeCvG₂₀ hpkeCvPrims₀ 0 0 0) := by
  decide +kernel

/-- Game 20 is not game 21: the step of the trace is not a replacement of tests of `69`. -/
theorem t_hpke_lawIdx_ne : hpkeCvG₂₀ hpkeCvPrims₀ 0 0 0 ≠ hpkeCvG₂₁ hpkeCvPrims₀ 0 0 0 := by
  decide +kernel

end HPKE

end CatCrypt.GameLang.CollTermIdxTest
