/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.RemoveAssignArg
public import CatCryptCore.GameLang.FDHRunAll
public import CatCryptCore.GameLang.Pass.ExactTest
public import CatCryptCore.Crypto.CryptoVerifLogic.Import.HPKEBase.Games_1_9
public import CatCryptCore.Crypto.CryptoVerifLogic.Import.HPKEBase.Games_10_16
public import CatCryptCore.Crypto.CryptoVerifLogic.Import.HPKEBase.Games_23_29
public import CatCryptCore.Crypto.CryptoVerifLogic.Import.HPKEBase.Games_30_37

/-!
# Tests of `removeAssignArg`

* On the FDH fixture of the syntax tests: an assignment `9 <- m'` of the forgery test whose read
  in the condition of a `find` is replaced by the argument `m'`, the definition removed; and a
  refusal at a read of `9` in a condition before its definition.
* On the FDH trace import: `remove assignments of findcond` from game 3 to game 4 as
  `[removeAssignArg 17 none, removeAssignArg 9 (some cst), removeAssignArg 11 (some cst),
  exactHop G₄]`, accepted at the closed instance: `17 <- m` of `OT` removed, and the reads
  `9[u]` and `11[u]` of the finds replaced by the arguments `2[u]` and `3[u]` they copy, with
  `2[u]` and `3[u]` required, the definitions of `9` and `11` kept at the constant.
* On the HPKE Base trace import: `remove assignments of binder the_sk` from game 8 to game 9 and
  `remove assignments of binder the_pk` from game 9 to game 10, each as
  `[removeAssignArg x none, exactHop]`: `the_sk` (`8`) and `the_pk` (`6`), defined in `Osetup` and
  read in the other oracles at the index of `Osetup`, replaced by their terms.

* On the HPKE Base trace import, `remove assignments` from games 3, 15 and 34 to the next game:
  the local definitions inlined (`inlineLocal`) and the other definitions replaced by their terms
  and removed, the required arrays of the removed variable dropped where another required
  variable implies them (`dropT`). From games 29 and 12 the first steps are accepted and the step
  at a definition whose term reads an array at indices found by a `find` is refused.

## Main results

* `fdhCvRmSteps₃_run`, `fdhCvRmSteps₃_run_all`: the checker accepts FDH 3 → 4 at the closed
  instance and at every instance (`fdhCvRmSteps₃_mapsTo`).
* `hpkeCvRmSteps₈_run`, `hpkeCvRmSteps₉_run`: the checker accepts HPKE Base 8 → 9 and 9 → 10 at
  the closed instance.
* `hpkeCvRmSteps₁₅_run`, `hpkeCvRmSteps₃₄_run`: the checker accepts HPKE Base 15 → 16 and
  34 → 35 at the closed instance. HPKE Base 3 → 4 is in `RemoveAssignArgHpke3Test`, whose kernel
  check exceeds the memory of one worker.
* `hpkeCvRmSteps₂₉_refuse`, `hpkeCvRmSteps₁₂_refuse`: the first refusing steps from HPKE Base
  games 29 and 12, after the accepted steps (`hpkeCvRmSteps₂₉_isSome`, `hpkeCvRmSteps₁₂_isSome`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.RemoveAssignArgTest

open CatCrypt.GameLang.SyntaxTest CatCrypt.GameLang.ExactTest

/-- The forgery test with `9 <- m'` before its `if`, the `find` over the signed messages comparing
`9` with them. -/
noncomputable def fdhOTA : Body fdhSig (ImpSig.empty fdhSig) :=
  .assign 9 (.var 6 []) <|
  .ite (.app FdhFn.eq [.app FdhFn.f [.var 3 [], .var 7 []],
      .app FdhFn.hash [.var 0 [], .var 6 []]])
    (.find (.cons [(8, 1)] [(5, [.var 8 []])] (.app FdhFn.eq [.var 9 [], .var 5 [.var 8 []]])
      .yield .nil) (.abort FdhEvName.forge))
    .yield

/-- The checker accepts `removeAssignArg 9 none`: the read of `9` in the condition of the `find`
becomes `m'`, and the definition is removed. -/
example : Seq.run ([.removeAssignArg 9 none] : List (Step fdhSig fdhIface)) (fdhGameT fdhOTA) =
    some (fdhGameT fdhOT) := by
  decide +kernel

/-- The forgery test with a `find` whose condition reads `9` before `9 <- m'`. -/
noncomputable def fdhOTB : Body fdhSig (ImpSig.empty fdhSig) :=
  .find (.cons [(8, 1)] [(5, [.var 8 []])] (.app FdhFn.eq [.var 9 [], .var 5 [.var 8 []]])
      (.assign 9 (.var 6 []) .yield) .nil)
    .yield

/-- `removeAssignArg` refuses a read of `9` in a condition that no required array and no earlier
definition covers. -/
example : removeAssignArg 9 none (fdhGameT fdhOTB) = none := by decide +kernel

end CatCrypt.GameLang.RemoveAssignArgTest

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang

/-- `remove assignments of findcond` from game 3 to game 4 of the FDH trace: `17 <- m` removed,
the reads of `9` and `11` replaced by the arguments they copy, their definitions kept at the
constant. -/
noncomputable def fdhCvRmSteps₃ (P : FdhCvPrims) (qH qS : ℕ) :
    List (Step (fdhCvSig P) (fdhCvIface P qH qS)) :=
  [.removeAssignArg 17 none, .removeAssignArg 9 (some (.app FdhCvFn.cst_bitstring [])),
   .removeAssignArg 11 (some (.app FdhCvFn.cst_bitstring [])), .exactHop (fdhCvG₄ P qH qS)]

/-- **The checker accepts `remove assignments of findcond` from FDH game 3 to game 4**, evaluated
by the kernel at the closed instance. -/
theorem fdhCvRmSteps₃_run :
    Seq.run (fdhCvRmSteps₃ fdhCvPrims₀ 0 0) (fdhCvG₃ fdhCvPrims₀ 0 0) =
      some (fdhCvG₄ fdhCvPrims₀ 0 0) := by
  decide +kernel

/-- The steps from game 3 at an instance are the images of those at the closed instance. -/
theorem fdhCvRmSteps₃_mapsTo (P : FdhCvPrims) (qH qS : ℕ) :
    List.Forall₂ (Step.MapsTo (fdhCvSigMap P) (fdhCvOrcMap P qH qS))
      (fdhCvRmSteps₃ fdhCvPrims₀ 0 0) (fdhCvRmSteps₃ P qH qS) :=
  .cons (Step.mapsTo_removeAssignArg _ _ (fdhCvSigMap_injective P qH qS) 17 none)
    (.cons (Step.mapsTo_removeAssignArg _ _ (fdhCvSigMap_injective P qH qS) 9 _)
      (.cons (Step.mapsTo_removeAssignArg _ _ (fdhCvSigMap_injective P qH qS) 11 _)
        (.cons (Step.mapsTo_exactHop _ _ rfl) .nil)))

/-- **The checker accepts `remove assignments of findcond` from FDH game 3 to game 4 at every
instance.** -/
theorem fdhCvRmSteps₃_run_all (P : FdhCvPrims) (qH qS : ℕ) :
    Seq.run (fdhCvRmSteps₃ P qH qS) (fdhCvG₃ P qH qS) = some (fdhCvG₄ P qH qS) :=
  Seq.run_of_mapSig_eq _ _ (fdhCvRmSteps₃_mapsTo P qH qS) fdhCvRmSteps₃_run rfl rfl

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.HPKEBase

open CatCrypt.GameLang

/-- `remove assignments of binder the_sk` from game 8 to game 9 of the HPKE Base trace:
`the_sk <- skgen(keypairseed[i])` (`8`) removed, its reads replaced by its term. -/
noncomputable def hpkeCvRmSteps₈ (P : HpkeCvPrims) (N Qdperuser Qcperuser : ℕ) :
    List (Step (hpkeCvSig P) (hpkeCvIface P N Qdperuser Qcperuser)) :=
  [.removeAssignArg 8 none, .exactHop (hpkeCvG₉ P N Qdperuser Qcperuser)]

/-- **The checker accepts `remove assignments of binder the_sk` from HPKE Base game 8 to game 9**,
evaluated by the kernel at the closed instance. -/
theorem hpkeCvRmSteps₈_run :
    Seq.run (hpkeCvRmSteps₈ hpkeCvPrims₀ 0 0 0) (hpkeCvG₈ hpkeCvPrims₀ 0 0 0) =
      some (hpkeCvG₉ hpkeCvPrims₀ 0 0 0) := by
  decide +kernel

/-- `remove assignments of binder the_pk` from game 9 to game 10 of the HPKE Base trace:
`the_pk <- pkgen(keypairseed[i])` (`6`) removed, its reads replaced by its term. -/
noncomputable def hpkeCvRmSteps₉ (P : HpkeCvPrims) (N Qdperuser Qcperuser : ℕ) :
    List (Step (hpkeCvSig P) (hpkeCvIface P N Qdperuser Qcperuser)) :=
  [.removeAssignArg 6 none, .exactHop (hpkeCvG₁₀ P N Qdperuser Qcperuser)]

/-- **The checker accepts `remove assignments of binder the_pk` from HPKE Base game 9 to game
10**, evaluated by the kernel at the closed instance. -/
theorem hpkeCvRmSteps₉_run :
    Seq.run (hpkeCvRmSteps₉ hpkeCvPrims₀ 0 0 0) (hpkeCvG₉ hpkeCvPrims₀ 0 0 0) =
      some (hpkeCvG₁₀ hpkeCvPrims₀ 0 0 0) := by
  decide +kernel

/-- `remove assignments` from game 15 to game 16 of the HPKE Base trace: the local definitions
inlined and `35` replaced by its term. -/
noncomputable def hpkeCvRmSteps₁₅ (P : HpkeCvPrims) (N Qdperuser Qcperuser : ℕ) :
    List (Step (hpkeCvSig P) (hpkeCvIface P N Qdperuser Qcperuser)) :=
  [.inlineLocal 63, .inlineLocal 58, .inlineLocal 52, .removeAssignArg 35 none, .inlineLocal 31,
   .inlineLocal 56, .exactHop (hpkeCvG₁₆ P N Qdperuser Qcperuser)]

/-- **The checker accepts `remove assignments` from HPKE Base game 15 to game 16**, evaluated by
the kernel at the closed instance. -/
theorem hpkeCvRmSteps₁₅_run :
    Seq.run (hpkeCvRmSteps₁₅ hpkeCvPrims₀ 0 0 0) (hpkeCvG₁₅ hpkeCvPrims₀ 0 0 0) =
      some (hpkeCvG₁₆ hpkeCvPrims₀ 0 0 0) := by
  decide +kernel

/-- `remove assignments` from game 34 to game 35 of the HPKE Base trace: `86` and `87` inlined
and `83` replaced by its term, the requirements of `83` dropped where a variable defined only
with `83` is required. -/
noncomputable def hpkeCvRmSteps₃₄ (P : HpkeCvPrims) (N Qdperuser Qcperuser : ℕ) :
    List (Step (hpkeCvSig P) (hpkeCvIface P N Qdperuser Qcperuser)) :=
  [.inlineLocal 86, .inlineLocal 87, .removeAssignArg 83 none,
   .exactHop (hpkeCvG₃₅ P N Qdperuser Qcperuser)]

/-- **The checker accepts `remove assignments` from HPKE Base game 34 to game 35**, evaluated by
the kernel at the closed instance. -/
theorem hpkeCvRmSteps₃₄_run :
    Seq.run (hpkeCvRmSteps₃₄ hpkeCvPrims₀ 0 0 0) (hpkeCvG₃₄ hpkeCvPrims₀ 0 0 0) =
      some (hpkeCvG₃₅ hpkeCvPrims₀ 0 0 0) := by
  decide +kernel

/-- The steps of `remove assignments` from game 29 of the HPKE Base trace that the checker
accepts: `81`, `82`, `41`, `79` and `80` replaced by their terms. -/
noncomputable def hpkeCvRmSteps₂₉ (P : HpkeCvPrims) (N Qdperuser Qcperuser : ℕ) :
    List (Step (hpkeCvSig P) (hpkeCvIface P N Qdperuser Qcperuser)) :=
  [.removeAssignArg 81 none, .removeAssignArg 82 none, .removeAssignArg 41 none,
   .removeAssignArg 79 none, .removeAssignArg 80 none]

/-- The checker accepts the first steps from HPKE Base game 29. -/
theorem hpkeCvRmSteps₂₉_isSome :
    (Seq.run (hpkeCvRmSteps₂₉ hpkeCvPrims₀ 0 0 0) (hpkeCvG₂₉ hpkeCvPrims₀ 0 0 0)).isSome =
      true := by
  decide +kernel

/-- **The first refusing step from HPKE Base game 29**: `removeAssignArg 19`, whose term reads
an array at indices found by a `find` (`readIx`). -/
theorem hpkeCvRmSteps₂₉_refuse :
    Seq.run (hpkeCvRmSteps₂₉ hpkeCvPrims₀ 0 0 0 ++ [.removeAssignArg 19 none])
      (hpkeCvG₂₉ hpkeCvPrims₀ 0 0 0) = none := by
  decide +kernel

/-- The steps of `remove assignments` from game 12 of the HPKE Base trace that the checker
accepts: `57` and `54` replaced by their terms. -/
noncomputable def hpkeCvRmSteps₁₂ (P : HpkeCvPrims) (N Qdperuser Qcperuser : ℕ) :
    List (Step (hpkeCvSig P) (hpkeCvIface P N Qdperuser Qcperuser)) :=
  [.removeAssignArg 57 none, .removeAssignArg 54 none]

/-- The checker accepts the first steps from HPKE Base game 12. -/
theorem hpkeCvRmSteps₁₂_isSome :
    (Seq.run (hpkeCvRmSteps₁₂ hpkeCvPrims₀ 0 0 0) (hpkeCvG₁₂ hpkeCvPrims₀ 0 0 0)).isSome =
      true := by
  decide +kernel

/-- **The first refusing step from HPKE Base game 12**: `removeAssignArg 9`, whose term reads an
array at indices found by a `find` (`readIx`). -/
theorem hpkeCvRmSteps₁₂_refuse :
    Seq.run (hpkeCvRmSteps₁₂ hpkeCvPrims₀ 0 0 0 ++ [.removeAssignArg 9 none])
      (hpkeCvG₁₂ hpkeCvPrims₀ 0 0 0) = none := by
  decide +kernel

end CatCrypt.Crypto.CryptoVerifLogic.Import.HPKEBase
