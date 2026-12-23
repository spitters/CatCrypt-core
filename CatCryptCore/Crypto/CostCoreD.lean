/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CostCore
public import CatCryptCore.Complexity.D.Asymptotic
public import CatCryptCore.Complexity.D.Link
public import CatCryptCore.XDijkstra.XTimedMonad
import all CatCryptCore.Core.SPTreeTimed
import all CatCryptCore.Core.SPTreeTimedOps

/-!
# The time classes of D as cost gradings

The time admissibility `TimeAdm O n` of the deep language D grades the Kleisli arrows of
`SPComp` between the values of first-order D types: identities at time `1` (`timeAdm_pure`),
composites at the sum of the times plus `3` (`timeAdm_bind`), coproducts at the maximum of the
times plus `2` (`timeAdm_mapSum`). The polynomial-time families `PolyTimeFam` grade the
security-parameter families of such arrows by polynomial bounds. Both are cost gradings in the
sense of `CatCrypt.Crypto.CostGrading`.

A D time bound gives a time bound of costed trees: a realizer at time `n`, with the oracle
answered by costed trees of time at most `OT.time`, compiles to costed trees of time at most
`n + OT.time * n` with bounded families of continuation times. The converse fails at equal
bounds: D charges the evaluation of pure terms, the costed trees of `SPKleisliTime` charge only
effect nodes and the step costs written in them.

## Main definitions

* `CatCrypt.Crypto.FOTy`: the first-order D types; `CatCrypt.Crypto.DKleisli`: the category
  induced on them by `KleisliCat SPComp` along `Val`.
* `CatCrypt.Crypto.timeAdmGrading`: the grading of `DKleisli` by `TimeAdm`, unit `1`, overhead
  `3`.
* `CatCrypt.Crypto.polyBounds`: the additive submonoid of polynomially bounded functions.
* `CatCrypt.Crypto.polyTimeGrading`: the grading of the families `ℕ → DKleisli` by
  `SizedTimeAdm` at polynomial bounds, unit `2`, overhead `10`.

## Main results

* `CatCrypt.Crypto.timeAdmGrading_mapSum`: the coproduct of costed arrows is costed at the
  maximum of the grades plus `2`.
* `CatCrypt.Crypto.polyTimeGrading_wide_iff`: the costed families of `polyTimeGrading` are the
  polynomial-time families.
* `CatCrypt.Complexity.D.CTree.timeBdd_toTimed`: the costed tree of a D tree has bounded
  families of continuation times.
* `CatCrypt.Complexity.D.TimeAdm.spKleisliTime`: a D time bound `n` gives the time bound
  `n + OT.time * n` of `SPKleisliTime`; `CatCrypt.Crypto.timeAdmGrading_costed_costModel`
  states it between the gradings.
* `CatCrypt.Crypto.not_timeAdm_zero`: the identity has `SPKleisliTime` bound `0` and no D time
  bound `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Complexity.D

open CatCrypt.Core

namespace CTree

variable {α : Type} {O : Oracle}

/-- The costed tree of a D tree has bounded families of continuation times. -/
theorem timeBdd_toTimed (OT : CostedOracle O) (t : CTree α) : (t.toTimed OT).2.TimeBdd := by
  induction t with
  | ret a => trivial
  | tick t ih => exact ih
  | sample f k ih => exact fun x => ih x
  | get n f k ih => exact fun x => ih x
  | set n f v k ih => exact ih
  | query d r x k ih =>
    exact SPTree.Timed.TimeBdd.bind (OT.timeBdd d r x) ih fun y =>
      (stepTime_toTimed_le OT (k y)).trans
        (Nat.mul_le_mul_left _ (Finset.le_sup (f := fun y => (k y).cost) (Finset.mem_univ y)))
  | fail => trivial

end CTree

/-- A D time bound gives a time bound of costed trees: a realizer at time `n` compiles, with the
oracle answered by costed trees of time at most `OT.time`, to costed trees of time at most
`n + OT.time * n` with bounded families of continuation times. -/
theorem TimeAdm.spKleisliTime {O : CTree.Oracle} (OT : CostedOracle O) {a b : Ty} {n : ℕ}
    {f : Val a → SPComp (Val b)} (h : TimeAdm O n f) : SPKleisliTime f (n + OT.time * n) := by
  obtain ⟨-, -, ⟨r⟩⟩ := h
  refine ⟨r.toTimed OT, r.compile_erase_toTimed OT, fun x => ?_, fun x =>
    CTree.timeBdd_toTimed OT (r.closure x)⟩
  have h1 := r.stepTime_toTimed_le OT x
  have h2 := r.time_le
  have h3 : OT.time * r.callCost ≤ OT.time * n := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

end CatCrypt.Complexity.D

namespace CatCrypt.Crypto

open CategoryTheory CatCrypt.Core CatCrypt.Complexity.D UCMonad

/-- The first-order D types. -/
abbrev FOTy : Type := {τ : Ty // τ.FO}

/-- The Kleisli arrows of `SPComp` between the values of first-order D types: the category
induced by `KleisliCat SPComp` along `Val`. -/
abbrev DKleisli : Type :=
  InducedCategory (KleisliCat SPComp) fun τ : FOTy => KleisliCat.mk SPComp (Val τ.1)

/-- The grading of `DKleisli` by the D time admissibility at the oracle `O`: identities at
time `1`, composites at the sum of the times plus `3`. -/
def timeAdmGrading (O : CTree.Oracle) : CostGrading DKleisli ℕ where
  Costed f n := TimeAdm O n f.hom
  unit := 1
  overhead := 3
  mono h hle := h.mono hle
  id_mem X := timeAdm_pure O X.2
  comp_mem hf hg := timeAdm_bind hf hg

/-- The coproduct of costed arrows is costed at the maximum of the grades plus `2`. -/
theorem timeAdmGrading_mapSum (O : CTree.Oracle) {X Y Z W : DKleisli} {f : X ⟶ Y}
    {g : Z ⟶ W} {n m : ℕ} (hf : (timeAdmGrading O).Costed f n)
    (hg : (timeAdmGrading O).Costed g m) :
    (timeAdmGrading O).Costed
      (X := (⟨.sum X.1 Z.1, X.2, Z.2⟩ : FOTy)) (Y := (⟨.sum Y.1 W.1, Y.2, W.2⟩ : FOTy))
      (InducedCategory.homMk (mapSum f.hom g.hom)) (max n m + 2) :=
  timeAdm_mapSum hf hg

/-- A D time bound gives a time bound of costed trees: the arrows costed at `n` by
`timeAdmGrading` are costed at `n + OT.time * n` by the grading `costModelGrading SPComp`, through
`SPKleisliTime` (`spKleisliTime_iff_costBounded`). -/
theorem timeAdmGrading_costed_costModel {O : CTree.Oracle} (OT : CostedOracle O)
    {X Y : DKleisli} {f : X ⟶ Y} {n : ℕ} (h : (timeAdmGrading O).Costed f n) :
    (costModelGrading SPComp).Costed (X := Val X.1) (Y := Val Y.1) f.hom
      (n + OT.time * n) :=
  (spKleisliTime_iff_costBounded _ _).1 (h.spKleisliTime OT)

/-- The converse of `timeAdmGrading_costed_costModel` fails at equal bounds: the identity has
`SPKleisliTime` bound `0`, and no arrow has D time bound `0`, since the application of a
realizer takes a β-step. -/
theorem not_timeAdm_zero (O : CTree.Oracle) (a : Ty) :
    SPKleisliTime (fun x : Val a => SPComp.pure x) 0 ∧
      ¬ TimeAdm O 0 (fun x : Val a => SPComp.pure x) := by
  refine ⟨SPKleisliTime.pureMap id, fun ⟨_, _, ⟨r⟩⟩ => ?_⟩
  have := r.time_le
  omega

/-- The polynomially bounded functions `ℕ → ℕ`, an additive submonoid. -/
def polyBounds : AddSubmonoid (ℕ → ℕ) where
  carrier := {p | IsPolyBound p}
  zero_mem' := isPolyBound_const 0
  add_mem' hp hq := hp.add hq

/-- The grading of the security-parameter families of arrows of `DKleisli` by polynomial bounds:
the family has grade `p` when each member is realized at time `p n` by a term of size `p n`;
identities at the constant `2`, composites at the sum of the bounds plus `10`. -/
def polyTimeGrading (O : CTree.Oracle) : CostGrading (ℕ → DKleisli) polyBounds where
  Costed f p := ∀ n, SizedTimeAdm O (p.1 n) (p.1 n) (f n).hom
  unit := ⟨fun _ => 2, isPolyBound_const 2⟩
  overhead := ⟨fun _ => 10, isPolyBound_const 10⟩
  mono h hle n := (h n).mono (hle n) (hle n)
  id_mem X n := (sizedTimeAdm_pure O (X n).2).mono one_le_two le_rfl
  comp_mem hf hg n := (sizedTimeAdm_bind (hf n) (hg n)).mono (by simp) (by simp)

/-- The costed families of `polyTimeGrading` are the polynomial-time families. -/
theorem polyTimeGrading_wide_iff (O : CTree.Oracle) {X Y : ℕ → DKleisli} (f : X ⟶ Y) :
    (polyTimeGrading O).wide f ↔
      PolyTimeFam O (a := fun n => (X n).1) (b := fun n => (Y n).1) fun n => (f n).hom :=
  ⟨fun ⟨p, hp⟩ => ⟨p.1, p.2, hp⟩, fun ⟨p, hp, h⟩ => ⟨⟨p, hp⟩, h⟩⟩

end CatCrypt.Crypto
