/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CostDemandRun
public import CatCryptCore.ForMathlib.CategoryTheory.ThinDoubleCategory
import all CatCryptCore.Core.SPTreeTimed
import all CatCryptCore.Core.SPTreeTimedOps

/-!
# The double category of runs and clocks

The grades of demands form a thin double category with one object, the runs `(length, cost)` as
horizontal arrows and the clocks `(uses, cost)` as vertical arrows. A square states that the
subroutine runs `uses` times as many steps and that the cost of the user's run is its own cost
per step plus the cost of the subroutine's run.

## Main definitions

* `Pt`, `DSq`: the object and the squares; the `ThinDoubleCategory` instance on `Pt`.

## Main results

* `DSq.hcomp`, `DSq.vcomp`, `DSq.vid`, `DSq.hid`: the laws of the double category.
* `sq_run`, `sq_wrap`, `sq_clock_grade`, `sq_prf`: instances.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCCostSys CatCrypt.Container PFunctor
open CatCrypt.Crypto.CostCoreMachine CategoryTheory

namespace CatCrypt.Crypto.CostDemandDouble
noncomputable section

universe u

variable {P Q R : PFunctor.{u, u}}

/-- Composition of lenses, written so that it does not overlap the notation of linear maps. -/
local infixr:75 " ⊚ " => PFunctor.Lens.comp

/-! ## 4. The double category of runs and clocks -/

/-- The one object of the double category of grades. -/
inductive Pt : Type
  | pt

/-- The vertical category: clocks `(uses, cost)` under `Clocked.comp`, where uses multiply. -/
instance : Category Pt where
  Hom _ _ := Clocked Unit Unit
  id _ := Clocked.id Unit
  comp f g := Clocked.comp f g
  id_comp f := by ext <;> simp [Clocked.comp, Clocked.id]
  comp_id f := by ext <;> simp [Clocked.comp, Clocked.id]
  assoc f g h := by ext <;> simp [Clocked.comp, mul_assoc, mul_add, add_assoc]

/-- The horizontal category: runs `(length, cost)` under concatenation, where both add. -/
instance : Category (Hor Pt) where
  Hom _ _ := ℕ × ℕ
  id _ := (0, 0)
  comp x y := (x.1 + y.1, x.2 + y.2)
  id_comp _ := Prod.ext (Nat.zero_add _) (Nat.zero_add _)
  comp_id _ := Prod.ext (Nat.add_zero _) (Nat.add_zero _)
  assoc _ _ _ := Prod.ext (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)

/-- The square over a run `x` of a user and a run `z` of its subroutine, with the clock of the
user on both sides: the subroutine runs `uses` times as many steps, and the cost of the run of
the user is its own cost per step plus the cost of the run of the subroutine. -/
def DSq (x : ℕ × ℕ) (f g : Clocked Unit Unit) (z : ℕ × ℕ) : Prop :=
  f = g ∧ z.1 = f.uses () * x.1 ∧ x.2 = x.1 * f.cost () + z.2

/-- Horizontal pasting: runs concatenate, by distributivity. -/
theorem DSq.hcomp {x x' z z' : ℕ × ℕ} {f g h : Clocked Unit Unit} (s : DSq x f g z)
    (s' : DSq x' g h z') : DSq (x.1 + x'.1, x.2 + x'.2) f h (z.1 + z'.1, z.2 + z'.2) := by
  grind [DSq]

/-- Vertical pasting: demands compose, by associativity of the product of uses. -/
theorem DSq.vcomp {x y z : ℕ × ℕ} {f g f' g' : Clocked Unit Unit} (s : DSq x f g y)
    (s' : DSq y f' g' z) : DSq x (f.comp f') (g.comp g') z := by
  grind [DSq, Clocked.comp]

/-- The identity square of a run. -/
theorem DSq.vid (x : ℕ × ℕ) : DSq x (Clocked.id Unit) (Clocked.id Unit) x := by
  simp [DSq, Clocked.id]

/-- The identity square of a clock. -/
theorem DSq.hid (f : Clocked Unit Unit) : DSq (0, 0) f f (0, 0) := by
  simp [DSq]

/-- **The double category of runs and clocks.** Horizontal composition adds step counts and
costs along runs; vertical composition multiplies uses along the use of subroutines. -/
instance : ThinDoubleCategory Pt where
  Sq x f g z := DSq x f g z
  vcomp s t := DSq.vcomp s t
  hcomp s t := DSq.hcomp s t
  vid x := DSq.vid x
  hid f := DSq.hid f

/-- **The interchange law, on grades.** A run of `l` steps of a user with the clock `f` over a
run of the subroutine: the subroutine runs `uses * l` steps. -/
theorem sq_run (f : Clocked Unit Unit) (l s : ℕ) :
    DSq (l, l * f.cost () + s) f f (f.uses () * l, s) :=
  ⟨rfl, rfl, rfl⟩

/-- The square of one activation of a multi-call machine over `k` steps of its subroutine at
cost `t` each: the cost of the activation is the cost of the composite clock. -/
theorem sq_wrap (k a c t : ℕ) :
    DSq (1, ((wrapClock k a c).comp (stepClock t)).cost ()) (wrapClock k a c) (wrapClock k a c)
      (k, k * t) := by
  simp [DSq, Clocked.comp, wrapClock, stepClock]

/-- The square of `clock_grade`: the grade of `CostCert.withSubMulti` at the activation `i`
over `fuel + 1` subroutine steps, each bounded at the last subroutine activation of the
block. -/
theorem sq_clock_grade (fuel a a' b' c i : ℕ) :
    DSq (1, (a + 2 + (fuel + 1) * (a' + b' * fuel + c + 4)) + b' * (fuel + 1) ^ 2 * i)
      (wrapClock (fuel + 1) a c) (wrapClock (fuel + 1) a c)
      (fuel + 1, (fuel + 1) * (a' + b' * ((fuel + 1) * i + fuel))) := by
  rw [← clock_grade]
  exact sq_wrap _ _ _ _

variable {σ E O EG OG : Type}

/-- The grade of `prfExample` as the cost of the composite clock at a subroutine step of cost
`1`. -/
def prfExampleClock (F : EG → OG) (π : MultiHybrid σ E O EG OG)
    {πT : MultiHybrid.Timed σ E O EG OG} {a r c : ℕ} (hE : πT.Erases π)
    (hT : πT.TimeBound a r c) (hTb : πT.TimeBdd) :
    CostCert (π.withSub (Sys.ofFun F))
      (((wrapClock (π.fuel + 1) a (max r c)).comp (stepClock 1)).cost ()) 0 :=
  (prfExample F π hE hT hTb).mono
    (le_of_eq (by simp [Clocked.comp, wrapClock, stepClock]; ring)) le_rfl

/-- The square of `prfExample`, for `l` activations: `l` activations of the simulator are
`(fuel + 1) * l` calls of the keyed function, each at cost `1`. -/
theorem sq_prf (fuel a c l : ℕ) :
    DSq (l, l * ((wrapClock (fuel + 1) a c).comp (stepClock 1)).cost ())
      (wrapClock (fuel + 1) a c) (wrapClock (fuel + 1) a c)
      ((fuel + 1) * l, (fuel + 1) * l * 1) := by
  simp [DSq, Clocked.comp, wrapClock, stepClock]
  ring

end
end CatCrypt.Crypto.CostDemandDouble
