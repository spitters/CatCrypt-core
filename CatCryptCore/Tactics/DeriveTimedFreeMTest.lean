/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Tactics.DeriveTimedFreeM

/-!
# Tests of the free-monad tree kind of `derive_timed`

Programs over the signature `BitSig`, whose operation `i : ℕ` is answered by a Boolean, with
their derived costed forms, erasure theorems and time bounds: a single call (`ask`), two calls
sequenced by `FreeProg.liftBind` (`askTwo`), two calls of `ask` sequenced by `FreeProg.bind`
(`askBoth`), a second call made only when the first answer is `true` (`askIf`), and a call whose
answer is negated by `FreeProg.map` (`askNot`). The tree kind is registered in
`CatCryptCore.Tactics.DeriveTimedFreeM`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Tactics.DeriveTimedFreeMTest

open CatCrypt.Core

/-- The signature with an operation for each natural number, answered by a Boolean. -/
abbrev BitSig : PFunctor.{0, 0} := ⟨ℕ, fun _ => Bool⟩

/-- Call the operation `i` and return its answer. -/
def ask (i : ℕ) : FreeProg BitSig Bool :=
  FreeProg.liftBind (P := BitSig) i fun b => FreeProg.pure b

derive_timed ask

/-- Call `i`, then `j`, and return both answers. -/
def askTwo (i j : ℕ) : FreeProg BitSig (Bool × Bool) :=
  FreeProg.liftBind (P := BitSig) i fun a =>
    FreeProg.liftBind (P := BitSig) j fun b => FreeProg.pure (a, b)

derive_timed askTwo

/-- Run `ask i`, then `ask j`, and return both answers. -/
def askBoth (i j : ℕ) : FreeProg BitSig (Bool × Bool) :=
  (ask i).bind fun a => (ask j).bind fun b => FreeProg.pure (a, b)

derive_timed askBoth

/-- Call `i`, and call `j` when the answer is `true`. -/
def askIf (i j : ℕ) : FreeProg BitSig Bool :=
  FreeProg.liftBind (P := BitSig) i fun a =>
    if a = true then FreeProg.liftBind (P := BitSig) j fun b => FreeProg.pure b
    else FreeProg.pure false

derive_timed askIf

/-- Run `ask i` and negate its answer. -/
def askNot (i : ℕ) : FreeProg BitSig Bool :=
  (ask i).map fun b => !b

derive_timed askNot

open FreeProg.Timed

/-- A single call takes one unit. -/
theorem ask.stepTimeBound_timed (i : ℕ) : StepTimeBound (ask.timed i) 1 := by
  simp [ask.timed, stepTimeBound_liftBind_iff, stepTimeBound_pure_iff]

/-- Two calls take two units. -/
theorem askTwo.stepTimeBound_timed (i j : ℕ) : StepTimeBound (askTwo.timed i j) 2 := by
  simp [askTwo.timed, stepTimeBound_liftBind_iff, stepTimeBound_pure_iff]

/-- Two calls of `ask`, each at one unit for the call of the definition, take four units. -/
theorem askBoth.stepTimeBound_timed (i j : ℕ) : StepTimeBound (askBoth.timed i j) 4 :=
  (stepTimeBound_delay (stepTimeBound_bind (ask.stepTimeBound_timed i) fun _ =>
    stepTimeBound_delay (stepTimeBound_bind (ask.stepTimeBound_timed j) fun _ =>
      (stepTimeBound_pure_iff 0 _ 0).2 le_rfl))).mono le_rfl

/-- The call, the test of its answer and the second call take three units. -/
theorem askIf.stepTimeBound_timed (i j : ℕ) : StepTimeBound (askIf.timed i j) 3 := by
  simp [askIf.timed, stepTimeBound_liftBind_iff, stepTimeBound_pure_iff]

/-- A call of `ask`, at one unit for the call of the definition, and the negation at two units
take four units. -/
theorem askNot.stepTimeBound_timed (i : ℕ) : StepTimeBound (askNot.timed i) 4 :=
  (stepTimeBound_delay (stepTimeBound_map _ (ask.stepTimeBound_timed i) fun _ => le_rfl)).mono
    le_rfl

end CatCrypt.Tactics.DeriveTimedFreeMTest
