/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.ClassicalLiftReflect

/-!
# Witness of the reflection of realizations by the classical lift

`quc_liftQSys_iff_realizes` at the forwarding system of the unit type.

## Main results

* `quc_liftQSys_iff_indist_witness` — the forwarding system `Sys.ofFun id` on `Unit` is
  heap-independent, so the diamond-distance bound `0` between the quantum views of its lift and
  itself holds against every heap-independent environment, and `0 < 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ClassicalLiftSys

open CatCrypt.Core CatCrypt.Prob
open CatCrypt.Crypto.UCTransparent CatCrypt.Quantum.ReactiveUC
open CatCrypt.Crypto.UCMonad.DiamondNorm UCMonad.SDistrUC
open scoped ENNReal

/-- **`quc_liftQSys_iff_realizes` at the forwarding system of `Unit`, on both sides, at the bound
`0`.** -/
theorem quc_liftQSys_iff_indist_witness :
    (∀ ζ : Type, QUCEmulatesDiamond (0 : ℝ≥0∞)
      (fun Z : {Z : Strat ζ Unit Unit // StratPure Z} =>
        (qview (liftQSys (d := 1) (Sys.ofFun (id : Unit → Unit))) (liftStrat Z.1)).toQComp)
      (fun Z => (qview (liftQSys (d := 1) (Sys.ofFun (id : Unit → Unit))) (liftStrat Z.1)).toQComp)
      (fun Z => CPComp.branch_cp
        (qview (liftQSys (d := 1) (Sys.ofFun (id : Unit → Unit))) (liftStrat Z.1)))
      (fun Z => CPComp.branch_cp
        (qview (liftQSys (d := 1) (Sys.ofFun (id : Unit → Unit))) (liftStrat Z.1)))) ∧
      (0 : ℝ≥0∞) < 1 := by
  refine ⟨(quc_liftQSys_iff_realizes (d := 1) (heapPure_ofFun id) (heapPure_ofFun id)).1 ?_,
    zero_lt_one⟩
  intro ζ
  unfold CatCrypt.Crypto.UCConcrete.DistC
  intro Z
  unfold CatCrypt.Crypto.UCConcrete.Env.gap
  bound

end CatCrypt.Quantum.ClassicalLiftSys
