/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Tactics.DeriveReductionPMF
public import CatCryptCore.Crypto.SPCompPMF
public import CatCryptCore.Tactics.TimeCertTry

/-!
# Tests for `derive_reduction` on reductions that lift a sampling program

The rule of `CatCryptCore.Tactics.DeriveReductionPMF`: a computation whose body is `liftPMF p` is
derived by the rule of `CatCryptCore.Tactics.DerivePMF`, and any other computation by the rule
of `CatCryptCore.Tactics.DeriveReduction`. The erasure theorems are pinned by `example`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Tactics.DerivePMFReductionTest

open CatCrypt.Crypto CatCrypt.Core

/-- The lift of a shifted uniform sample. -/
noncomputable def liftShift (n : ℕ) : SPComp ℕ :=
  liftPMF ((PMF.uniformFintype (Fin 8)).map fun i => i.val + n)

derive_reduction liftShift

/-- The erasure theorem of the costed sampling program. -/
example (n : ℕ) : liftPMF (liftShift.timed n).2.erase.dist = liftShift n :=
  liftShift.erase_timed n

/-- A computation that is not a lift. -/
noncomputable def plainSample : SPComp Bool := SPComp.sample Bool

derive_reduction plainSample

/-- It is derived by the rule of `DeriveReduction`, as a computation tree. -/
example : (plainSample.tree.timed).2.erase.compile = plainSample :=
  (congrArg SPTree.compile plainSample.tree.erase_timed).trans plainSample.compile_tree

/-- The lift is a certified callee: its tree compiles to it. -/
example (n : ℕ) : (liftShift.tree n).compile = liftShift n := liftShift.compile_tree n

/-- A named lift called under a bind of a reduction. -/
noncomputable def thenShift (A : Unit → SPComp ℕ) : SPComp ℕ := do
  let x ← A ()
  liftShift x

time_cert_try derive_reduction thenShift

/-- The call of the lift is the call of its tree. -/
example (A : Unit → SPTree ℕ) :
    thenShift.tree A = (A ()).bind fun x => liftShift.tree x := rfl

/-- The erasure theorem of the costed tree. -/
example (A : Unit → SPTree.Timed ℕ) (ACost : Unit → ℕ) :
    (thenShift.tree.timed A ACost).2.erase = thenShift.tree fun a => (A a).erase :=
  thenShift.tree.erase_timed A ACost

/-- A lift written under a bind of the reduction. -/
noncomputable def nestedLift (A : Unit → SPComp ℕ) : SPComp ℕ := do
  let x ← A ()
  liftPMF ((PMF.uniformFintype (Fin 8)).map fun i => i.val + x)

time_cert_try derive_reduction nestedLift

/-- The lift is the call of the tree of its auxiliary computation. -/
example (A : Unit → SPTree ℕ) :
    nestedLift.tree A = (A ()).bind fun x => nestedLift.tree.pmf_1.tree x := rfl

/-- The compile equation and the erasure theorem. -/
example (A : Unit → SPTree.Timed ℕ) (ACost : Unit → ℕ) :
    ((nestedLift.tree.timed A ACost).2.erase).compile = nestedLift fun a => (A a).erase.compile :=
  (congrArg SPTree.compile (nestedLift.tree.erase_timed A ACost)).trans
    (nestedLift.compile_tree _)

/-- Two lifts under binds: a sample, then a sample shifted by it. -/
noncomputable def twoLifts (A : Unit → SPComp ℕ) : SPComp ℕ := do
  let x ← A ()
  let y ← liftPMF ((PMF.uniformFintype (Fin 4)).map fun i => i.val * x)
  liftPMF ((PMF.uniformFintype (Fin 8)).map fun i => i.val + y)

time_cert_try derive_reduction twoLifts

/-- Each lift is the call of its own auxiliary computation. -/
example (A : Unit → SPTree ℕ) :
    twoLifts.tree A = (A ()).bind fun x =>
      (twoLifts.tree.pmf_1.tree x).bind fun y => twoLifts.tree.pmf_2.tree y := rfl

end CatCrypt.Tactics.DerivePMFReductionTest
