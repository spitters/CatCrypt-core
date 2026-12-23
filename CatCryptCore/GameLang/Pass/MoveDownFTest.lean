/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.MoveDownF
public import CatCryptCore.GameLang.FDHRunAll
public import CatCryptCore.GameLang.Pass.ExactTest
public import CatCryptCore.Crypto.CryptoVerifLogic.Import.HPKEBase.Games_1_9
public import CatCryptCore.Crypto.CryptoVerifLogic.Import.HPKEBase.Games_17_22
public import CatCryptCore.Crypto.CryptoVerifLogic.Import.HPKEBase.Games_23_29

/-!
# Tests of `moveDownF`

* On the FDH fixture of the syntax tests: an assignment moved below an assignment and into the
  branch and the else body of a `find`, the copy in the else body removed by `dropDead`, and a
  refusal at a `find` whose condition reads the moved variable.
* On the FDH trace import: `move all binders` from game 5 to game 6 as
  `[dropDead [9, 11], moveDownF [18], dropDead [18], exactHop G₆]`, accepted at the closed
  instance and at every instance.
* On the HPKE Base trace import: `move all binders` from game 6 to game 7 (the assignment
  `s <- nonce_zero`, variable `16`, below an assignment and into both branches of a `let` with an
  else body) and from game 22 to game 23 (the assignment `x#1 <- cst_mode_t`, variable `65`, into
  the branches of a `find`), each as `[moveDownF [x], dropDead [x], exactHop]`.

## Main results

* `fdhCvMoveSteps₅_run`, `fdhCvMoveSteps₅_run_all`: the checker accepts FDH 5 → 6 at the closed
  instance and at every instance (`fdhCvMoveSteps₅_mapsTo`).
* `hpkeCvMoveSteps₆_run`, `hpkeCvMoveSteps₂₂_run`: the checker accepts HPKE Base 6 → 7 and
  22 → 23 at the closed instance.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.MoveDownFTest

open CatCrypt.GameLang.SyntaxTest CatCrypt.GameLang.ExactTest

/-- The forgery test with `9 <- hash(hk, m')` before `10 <- f(pk, s)` and a `find` over the signed
messages whose branch compares `10` and `9`. -/
noncomputable def fdhOTF : Body fdhSig (ImpSig.empty fdhSig) :=
  .assign 9 (.app FdhFn.hash [.var 0 [], .var 6 []]) <|
  .assign 10 (.app FdhFn.f [.var 3 [], .var 7 []]) <|
  .find (.cons [(8, 1)] [(5, [.var 8 []])] (.app FdhFn.eq [.var 6 [], .var 5 [.var 8 []]])
      (.ite (.app FdhFn.eq [.var 10 [], .var 9 []]) .yield (.abort FdhEvName.forge)) .nil)
    .yield

/-- The forgery test with `9 <- hash(hk, m')` moved below `10 <- f(pk, s)` and into the branch
and the else body of the `find`. -/
noncomputable def fdhOTF' : Body fdhSig (ImpSig.empty fdhSig) :=
  .assign 10 (.app FdhFn.f [.var 3 [], .var 7 []]) <|
  .find (.cons [(8, 1)] [(5, [.var 8 []])] (.app FdhFn.eq [.var 6 [], .var 5 [.var 8 []]])
      (.assign 9 (.app FdhFn.hash [.var 0 [], .var 6 []])
        (.ite (.app FdhFn.eq [.var 10 [], .var 9 []]) .yield (.abort FdhEvName.forge))) .nil)
    (.assign 9 (.app FdhFn.hash [.var 0 [], .var 6 []]) .yield)

/-- The forgery test after the move, with the copy in the else body removed. -/
noncomputable def fdhOTF'' : Body fdhSig (ImpSig.empty fdhSig) :=
  .assign 10 (.app FdhFn.f [.var 3 [], .var 7 []]) <|
  .find (.cons [(8, 1)] [(5, [.var 8 []])] (.app FdhFn.eq [.var 6 [], .var 5 [.var 8 []]])
      (.assign 9 (.app FdhFn.hash [.var 0 [], .var 6 []])
        (.ite (.app FdhFn.eq [.var 10 [], .var 9 []]) .yield (.abort FdhEvName.forge))) .nil)
    .yield

/-- `moveDownF [9]` moves the assignment below the assignment and into the `find`. -/
example : moveDownF [9] (fdhGameT fdhOTF) = some (fdhGameT fdhOTF') := by decide +kernel

/-- The checker accepts `moveDownF [9]` followed by `dropDead [9]`. -/
example : Seq.run ([.moveDownF [9], .dropDead [9]] : List (Step fdhSig fdhIface))
    (fdhGameT fdhOTF) =
    some (fdhGameT fdhOTF'') := by
  decide +kernel

/-- The forgery test with `9 <- hash(hk, m')` before a `find` whose condition reads `9`. -/
noncomputable def fdhOTR : Body fdhSig (ImpSig.empty fdhSig) :=
  .assign 9 (.app FdhFn.hash [.var 0 [], .var 6 []]) <|
  .find (.cons [(8, 1)] [(5, [.var 8 []])] (.app FdhFn.eq [.var 9 [], .var 5 [.var 8 []]])
      .yield .nil)
    .yield

/-- `moveDownF` refuses to move an assignment into a `find` whose condition reads it. -/
example : moveDownF [9] (fdhGameT fdhOTR) = none := by decide +kernel

end CatCrypt.GameLang.MoveDownFTest

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang

/-- `move all binders` from game 5 to game 6 of the FDH trace: the dead assignments `9` and `11`
removed, `18 <- f(pk, s)` moved into the `find` of `OT`, its unread copies removed. -/
noncomputable def fdhCvMoveSteps₅ (P : FdhCvPrims) (qH qS : ℕ) :
    List (Step (fdhCvSig P) (fdhCvIface P qH qS)) :=
  [.dropDead [9, 11], .moveDownF [18], .dropDead [18], .exactHop (fdhCvG₆ P qH qS)]

/-- **The checker accepts `move all binders` from FDH game 5 to game 6**, evaluated by the kernel
at the closed instance. -/
theorem fdhCvMoveSteps₅_run :
    Seq.run (fdhCvMoveSteps₅ fdhCvPrims₀ 0 0) (fdhCvG₅ fdhCvPrims₀ 0 0) =
      some (fdhCvG₆ fdhCvPrims₀ 0 0) := by
  decide +kernel

/-- The steps from game 5 at an instance are the images of those at the closed instance. -/
theorem fdhCvMoveSteps₅_mapsTo (P : FdhCvPrims) (qH qS : ℕ) :
    List.Forall₂ (Step.MapsTo (fdhCvSigMap P) (fdhCvOrcMap P qH qS))
      (fdhCvMoveSteps₅ fdhCvPrims₀ 0 0) (fdhCvMoveSteps₅ P qH qS) :=
  .cons (Step.mapsTo_dropDead _ _ (fdhCvSigMap_injective P qH qS) [9, 11])
    (.cons (Step.mapsTo_moveDownF _ _ (fdhCvSigMap_injective P qH qS) [18])
      (.cons (Step.mapsTo_dropDead _ _ (fdhCvSigMap_injective P qH qS) [18])
        (.cons (Step.mapsTo_exactHop _ _ rfl) .nil)))

/-- **The checker accepts `move all binders` from FDH game 5 to game 6 at every instance.** -/
theorem fdhCvMoveSteps₅_run_all (P : FdhCvPrims) (qH qS : ℕ) :
    Seq.run (fdhCvMoveSteps₅ P qH qS) (fdhCvG₅ P qH qS) = some (fdhCvG₆ P qH qS) :=
  Seq.run_of_mapSig_eq _ _ (fdhCvMoveSteps₅_mapsTo P qH qS) fdhCvMoveSteps₅_run rfl rfl

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.HPKEBase

open CatCrypt.GameLang

/-- `move all binders` from game 6 to game 7 of the HPKE Base trace: `s <- nonce_zero` (`16`)
moved below `17 <- 12` and into both branches of the `let` of `Oadec`, its unread copies
removed. -/
noncomputable def hpkeCvMoveSteps₆ (P : HpkeCvPrims) (N Qdperuser Qcperuser : ℕ) :
    List (Step (hpkeCvSig P) (hpkeCvIface P N Qdperuser Qcperuser)) :=
  [.moveDownF [16], .dropDead [16], .exactHop (hpkeCvG₇ P N Qdperuser Qcperuser)]

/-- **The checker accepts `move all binders` from HPKE Base game 6 to game 7**, evaluated by the
kernel at the closed instance. -/
theorem hpkeCvMoveSteps₆_run :
    Seq.run (hpkeCvMoveSteps₆ hpkeCvPrims₀ 0 0 0) (hpkeCvG₆ hpkeCvPrims₀ 0 0 0) =
      some (hpkeCvG₇ hpkeCvPrims₀ 0 0 0) := by
  decide +kernel

/-- `move all binders` from game 22 to game 23 of the HPKE Base trace: `x#1 <- cst_mode_t` (`65`)
moved into the `find` of `Oadec`, its unread copies removed. -/
noncomputable def hpkeCvMoveSteps₂₂ (P : HpkeCvPrims) (N Qdperuser Qcperuser : ℕ) :
    List (Step (hpkeCvSig P) (hpkeCvIface P N Qdperuser Qcperuser)) :=
  [.moveDownF [65], .dropDead [65], .exactHop (hpkeCvG₂₃ P N Qdperuser Qcperuser)]

/-- **The checker accepts `move all binders` from HPKE Base game 22 to game 23**, evaluated by the
kernel at the closed instance. -/
theorem hpkeCvMoveSteps₂₂_run :
    Seq.run (hpkeCvMoveSteps₂₂ hpkeCvPrims₀ 0 0 0) (hpkeCvG₂₂ hpkeCvPrims₀ 0 0 0) =
      some (hpkeCvG₂₃ hpkeCvPrims₀ 0 0 0) := by
  decide +kernel

end CatCrypt.Crypto.CryptoVerifLogic.Import.HPKEBase
