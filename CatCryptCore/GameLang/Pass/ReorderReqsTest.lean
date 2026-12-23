/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.ReorderReqs
public import CatCryptCore.GameLang.Pass.InsertFind
public import CatCryptCore.GameLang.Pass.ExactTest

/-!
# Tests of `reorderReqs` on the FDH fixture

The forgery test `OT(m', s)` of the FDH fixture, preceded by a `find` over the signed messages
that requires `m[u']` (`5`) and `h[u']` (`4`) in this order,

```
find u' <= qS suchthat defined(m[u'], h[u']) && m' = m[u'] then OT else OT
```

The pass at the order `[4, 5]` exchanges the two required arrays of this branch; the branch of
the `find` of the test, whose required variables are not a permutation of `[4, 5]`, is kept.

## Main results

* `t_reorderReqs` — the pass returns the game with the requirements exchanged.
* `t_reorderReqs_sound` — the two games realize each other at distance `0`.
* An example of `reorderReqs_sound_over` on the fixture.
* `t_hopTo_run` — the checker accepts `Seq.hopTo` between the two games, with an example of
  `Seq.hopTo_sound`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.ReorderReqsTest

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete
open CatCrypt.GameLang.SyntaxTest CatCrypt.GameLang.ExactTest

/-- The branch condition `u' <= qS suchthat defined(m[u'], h[u']) && m' = m[u']`. -/
def qMH : FindQ fdhSig :=
  [([(9, 1)], [(5, [.var 9 []]), (4, [.var 9 []])],
    .app FdhFn.eq [.var 6 [], .var 5 [.var 9 []]])]

/-- The same branch condition with the required arrays in the order `h[u'], m[u']`. -/
def qHM : FindQ fdhSig :=
  [([(9, 1)], [(4, [.var 9 []]), (5, [.var 9 []])],
    .app FdhFn.eq [.var 6 [], .var 5 [.var 9 []]])]

/-- **Test of `reorderReqs`.** At the order `[4, 5]` the required arrays of the inserted `find`
are exchanged. -/
theorem t_reorderReqs :
    reorderReqs [[4, 5]] (fdhGameT (insFind qMH fdhOT)) = fdhGameT (insFind qHM fdhOT) := by
  decide +kernel

/-- **Test of `reorderReqs_sound`.** The two games realize each other at distance `0`. -/
theorem t_reorderReqs_sound (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface) :
    Indist ((fdhGameT (insFind qMH fdhOT)).game ρ enc).sys
      ((fdhGameT (insFind qHM fdhOT)).game ρ enc).sys fun _ _ => 0 := by
  rw [← t_reorderReqs]
  exact reorderReqs_sound ρ enc _ _

/-- `reorderReqs_sound_over` on the fixture, over every keyed game of its (empty) imports. -/
example (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface)
    (K : KeyedGame (ImpSig.empty fdhSig).Q (ImpSig.empty fdhSig).A) :
    Indist ((fdhGameT (insFind qMH fdhOT)).sysOver ρ enc K)
      ((fdhGameT (insFind qHM fdhOT)).sysOver ρ enc K) fun _ _ => 0 := by
  rw [← t_reorderReqs]
  exact reorderReqs_sound_over ρ enc _ _ K

/-- **Test of `Seq.hopTo`.** The hop from the game with the requirements `m[u'], h[u']` to the
game with `h[u'], m[u']` is accepted by the checker. -/
theorem t_hopTo_run :
    Seq.run (Seq.hopTo (Sd := Rule.Valid) (fdhGameT (insFind qHM fdhOT)))
      (fdhGameT (insFind qMH fdhOT)) = some (fdhGameT (insFind qHM fdhOT)) := by
  decide +kernel

/-- `Seq.hopTo_sound` on the fixture, under the hypotheses of its two steps. -/
example (ρ : ParamVal) (enc : ExportEnc fdhSig fdhIface)
    (hG : (fdhGameT (insFind qMH fdhOT)).WF)
    (hH : Seq.Hyp ρ enc (Seq.hopTo (Sd := Rule.Valid) (fdhGameT (insFind qHM fdhOT)))
      (fdhGameT (insFind qMH fdhOT))) :
    Indist ((fdhGameT (insFind qMH fdhOT)).game ρ enc).sys
      ((fdhGameT (insFind qHM fdhOT)).game ρ enc).sys fun _ _ => 0 :=
  Seq.hopTo_sound ρ enc hG hH t_hopTo_run

end CatCrypt.GameLang.ReorderReqsTest
