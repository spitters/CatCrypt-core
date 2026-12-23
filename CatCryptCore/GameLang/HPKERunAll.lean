/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.SigMapPass
public import CatCryptCore.Crypto.CryptoVerifLogic.Import.HPKEBase.Steps

/-!
# HPKE Base: the accepted step lists at every instance

The checker accepts the step lists of the HPKE Base trace at the closed instance of the
primitives, evaluated by the kernel (`hpkeCvSteps₇_run`, `hpkeCvSteps₂₃_run`,
`hpkeCvSteps₃₆_run`). The games and the step lists at an instance of the primitives and of the
replication bounds are the images of those at the closed instance along the signature map
`hpkeCvSigMap`, and each step commutes with that map (`Step.MapsTo`), so each list is accepted at
every instance (`Seq.run_of_mapSig_eq`).

## Main results

* `hpkeCvSteps₇_run_all`, `hpkeCvSteps₂₃_run_all`, `hpkeCvSteps₃₆_run_all` — the step lists
  accepted at every instance.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.HPKEBase

open CatCrypt.GameLang

variable (P : HpkeCvPrims)

/-- The map of oracle names from the interface of the closed instance. -/
abbrev hpkeCvOrcMap (N Qdperuser Qcperuser : ℕ) :
    (hpkeCvIface hpkeCvPrims₀ 0 0 0).Orc → (hpkeCvIface P N Qdperuser Qcperuser).Orc :=
  fun o : HpkeCvOrc => o

/-- The steps of game 7 at an instance are the images of those at the closed instance. -/
theorem hpkeCvSteps₇_mapsTo (N Qdperuser Qcperuser : ℕ) :
    List.Forall₂ (Step.MapsTo (hpkeCvSigMap P) (hpkeCvOrcMap P N Qdperuser Qcperuser))
      (hpkeCvSteps₇ hpkeCvPrims₀ 0 0 0) (hpkeCvSteps₇ P N Qdperuser Qcperuser) :=
  .cons (Step.mapsTo_inlineLocal _ _ 38) (.cons (Step.mapsTo_inlineLocal _ _ 39)
    (.cons (Step.mapsTo_inlineLocal _ _ 17) (.cons (Step.mapsTo_inlineLocal _ _ 44)
      (.cons (Step.mapsTo_exactHop _ _ rfl) .nil))))

/-- The steps of game 23 at an instance are the images of those at the closed instance. -/
theorem hpkeCvSteps₂₃_mapsTo (N Qdperuser Qcperuser : ℕ) :
    List.Forall₂ (Step.MapsTo (hpkeCvSigMap P) (hpkeCvOrcMap P N Qdperuser Qcperuser))
      (hpkeCvSteps₂₃ hpkeCvPrims₀ 0 0 0) (hpkeCvSteps₂₃ P N Qdperuser Qcperuser) :=
  .cons (Step.mapsTo_inlineLocal _ _ 30) (.cons (Step.mapsTo_inlineLocal _ _ 71)
    (.cons (Step.mapsTo_exactHop _ _ rfl) .nil))

/-- The steps of game 36 at an instance are the images of those at the closed instance. -/
theorem hpkeCvSteps₃₆_mapsTo (N Qdperuser Qcperuser : ℕ) :
    List.Forall₂ (Step.MapsTo (hpkeCvSigMap P) (hpkeCvOrcMap P N Qdperuser Qcperuser))
      (hpkeCvSteps₃₆ hpkeCvPrims₀ 0 0 0) (hpkeCvSteps₃₆ P N Qdperuser Qcperuser) :=
  .cons (Step.mapsTo_inlineLocal _ _ 27) (.cons (Step.mapsTo_exactHop _ _ rfl) .nil)

/-- **The checker accepts `SA rename new without array accesses and remove assignments of
findcond`** from game 7 to game 8 at every instance. -/
theorem hpkeCvSteps₇_run_all (N Qdperuser Qcperuser : ℕ) :
    Seq.run (hpkeCvSteps₇ P N Qdperuser Qcperuser) (hpkeCvG₇ P N Qdperuser Qcperuser) =
      some (hpkeCvG₈ P N Qdperuser Qcperuser) :=
  Seq.run_of_mapSig_eq _ _ (hpkeCvSteps₇_mapsTo P N Qdperuser Qcperuser) hpkeCvSteps₇_run rfl rfl

/-- **The checker accepts `SA rename new without array accesses and remove assignments of
findcond`** from game 23 to game 24 at every instance. -/
theorem hpkeCvSteps₂₃_run_all (N Qdperuser Qcperuser : ℕ) :
    Seq.run (hpkeCvSteps₂₃ P N Qdperuser Qcperuser) (hpkeCvG₂₃ P N Qdperuser Qcperuser) =
      some (hpkeCvG₂₄ P N Qdperuser Qcperuser) :=
  Seq.run_of_mapSig_eq _ _ (hpkeCvSteps₂₃_mapsTo P N Qdperuser Qcperuser) hpkeCvSteps₂₃_run
    rfl rfl

/-- **The checker accepts `SA rename new without array accesses and remove assignments of
findcond`** from game 36 to game 37 at every instance. -/
theorem hpkeCvSteps₃₆_run_all (N Qdperuser Qcperuser : ℕ) :
    Seq.run (hpkeCvSteps₃₆ P N Qdperuser Qcperuser) (hpkeCvG₃₆ P N Qdperuser Qcperuser) =
      some (hpkeCvG₃₇ P N Qdperuser Qcperuser) :=
  Seq.run_of_mapSig_eq _ _ (hpkeCvSteps₃₆_mapsTo P N Qdperuser Qcperuser) hpkeCvSteps₃₆_run
    rfl rfl

end CatCrypt.Crypto.CryptoVerifLogic.Import.HPKEBase
