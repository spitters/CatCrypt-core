/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Hax.HaxTransfer

/-!
# Tests of the transfer squares for extracted code

A model over natural numbers is related to an implementation over integers along
`Int.ofNat`. A hom record `OpsHom` relates three model operations to three implementation
operations, one of them under a hypothesis; `hom_squares` and `hax_transfer` close equations
through its fields. A counting loop, written as a `Hax.whileFold` over integers, is related to
the model loop `Hax.iterWhile` by `hax_loop` and by the loop rule of `param_guard` with a
registered body square.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.HaxTransferTest

open Transfer Hax CatCrypt.HaxTransfer

/-! ## A hom record -/

/-- The model operations. -/
structure ModelOps where
  /-- Doubling. -/
  dbl : ℕ → ℕ
  /-- Addition. -/
  add : ℕ → ℕ → ℕ
  /-- Subtraction. -/
  sub : ℕ → ℕ → ℕ

/-- The implementation operations. -/
structure ImplOps where
  /-- Doubling. -/
  dbl : ℤ → ℤ
  /-- Addition. -/
  add : ℤ → ℤ → ℤ
  /-- Subtraction. -/
  sub : ℤ → ℤ → ℤ

/-- The hom record: each implementation operation realizes the model operation along
    `Int.ofNat`, subtraction when the result is a natural number. The last field has
    another form. -/
structure OpsHom (M : ModelOps) (I : ImplOps) : Prop where
  /-- Doubling. -/
  dbl_eq : ∀ a, I.dbl (Int.ofNat a) = Int.ofNat (M.dbl a)
  /-- Addition. -/
  add_eq : ∀ a b, I.add (Int.ofNat a) (Int.ofNat b) = Int.ofNat (M.add a b)
  /-- Subtraction, under `b ≤ a`. -/
  sub_eq : ∀ a b, b ≤ a → I.sub (Int.ofNat a) (Int.ofNat b) = Int.ofNat (M.sub a b)
  /-- Doubling of zero. -/
  dbl_zero : I.dbl 0 = 0

/-- The squares of the fields, then the descent with a guard closed by the discharger. -/
example (M : ModelOps) (I : ImplOps) (hH : OpsHom M I) (a b : ℕ) (hb : b ≤ a) :
    Int.ofNat (M.add (M.dbl a) (M.sub a b)) =
      I.add (I.dbl (Int.ofNat a)) (I.sub (Int.ofNat a) (Int.ofNat b)) := by
  hom_squares hH
  param_guard

/-- A model function. -/
def modelF (M : ModelOps) (a b : ℕ) : ℕ := M.add (M.dbl a) b

/-- An implementation function with a `let`. -/
def implF (I : ImplOps) (a b : ℤ) : ℤ :=
  let d := I.dbl a
  I.add d b

/-- `hax_transfer` unfolds both functions and descends through the squares of `hH`. -/
example (M : ModelOps) (I : ImplOps) (hH : OpsHom M I) (a b : ℕ) :
    Int.ofNat (modelF M a b) = implF I (Int.ofNat a) (Int.ofNat b) := by
  hax_transfer [hH] unfolding modelF implF

/-! ## A loop -/

/-- The model loop condition. -/
def lt10 (n : ℕ) : Bool := decide (n < 10)

/-- The implementation loop condition. -/
def lt10W (z : ℤ) : Bool := decide (z < 10)

/-- The implementation step. -/
def succW (z : ℤ) : ℤ := z + 1

/-- The measure of the loop. -/
def gap (n : ℕ) : ℕ := 10 - n

/-- The square of the loop condition. -/
instance lt10Square : RelatedFun Int.ofNat (id : Bool → Bool) lt10 lt10W where
  comm n := by simp [lt10, lt10W]

/-- The square of the loop step. -/
instance succSquare : RelatedFun Int.ofNat Int.ofNat Nat.succ succW where
  comm n := by simp [succW]

/-- The extracted body of the counting loop. -/
def bodyW (w : ℤ) : ControlFlow ℤ ℤ := if lt10W w then .Continue (succW w) else .Break w

/-- The extracted counting loop. -/
def countW (z : ℤ) : ℤ := (whileFold z (fun _ => true) bodyW).merge

/-- The decrease of the measure along the model step. -/
theorem gap_dec : ∀ y, True → lt10 y = true → True ∧ gap (Nat.succ y) < gap y := by
  intro y _ h
  simp only [lt10, decide_eq_true_eq] at h
  exact ⟨trivial, by simp only [gap]; omega⟩

/-- `hax_loop` with the body square descended in place; the decrease is left. -/
example (n : ℕ) :
    Int.ofNat (iterWhile lt10 Nat.succ (gap n + 1) n) = countW (Int.ofNat n) := by
  unfold countW bodyW
  hax_loop (step := Nat.succ) (guard := lt10) (measure := gap)
  exact gap_dec

/-- The registered body square of the counting loop, proved by the descent. -/
instance bodySquare :
    RelatedFunOn Int.ofNat (cfMap Int.ofNat Int.ofNat) (fun _ => True) (stepCF lt10 Nat.succ)
      bodyW where
  comm y _ := by
    simp only [stepCF, bodyW]
    param_guard

/-- The loop rule of `param_guard` with the registered body square; the guard is left. -/
example (n : ℕ) :
    Int.ofNat (iterWhile lt10 Nat.succ (gap n + 1) n) =
      (whileFold (Int.ofNat n) (fun _ => true) bodyW).merge := by
  param_guard
  exact ⟨trivial, gap_dec⟩

/-- The loop rule at the while-fold itself, along `cfMap`. -/
example (n : ℕ) :
    Related (cfMap Int.ofNat Int.ofNat) (.Break (iterWhile lt10 Nat.succ (gap n + 1) n))
      (whileFold (Int.ofNat n) (fun _ => true) bodyW) := by
  param_guard
  exact ⟨trivial, gap_dec⟩

/-- `hax_loop` at the while-fold itself, with the body written in place. -/
example (n : ℕ) :
    Related (cfMap Int.ofNat Int.ofNat) (.Break (iterWhile lt10 Nat.succ (gap n + 1) n))
      (whileFold (Int.ofNat n) (fun _ => true) fun w =>
        if lt10W w then .Continue (succW w) else .Break w) := by
  hax_loop (step := Nat.succ) (guard := lt10) (measure := gap)
  exact gap_dec

end CatCrypt.HaxTransferTest
