/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.QAdvOverTimed
public import CatCryptCore.Crypto.UCRealizesComp

/-!
# Uniform families of circuits over a reference gate set

A family `A : Val a → QAdv m n w q` of circuits indexed by the values of a first-order type of D
is uniform over the reference gate set `S₀` (`QAdv.FamTimeOver`) when, with the gates of `S₀`
coded by a finite ground type, one closed D-term of time `c` and size `s` computes from the
index the words of a costed circuit over `S₀` that erases to the member and has time at most
`T`, and the initial state and the final projector do not depend on the index. The input then
enters only through the words, and the choice of the words is charged by the D-term. A uniform
family is a family of step times at step cost `c` (`QAdv.FamTimeOver.stepTimeOver`). Every
bound is relative to the oracle of D, the reference set and the code of its gates.

The class is that of D. Unruh, *Universally Composable Quantum Multi-Party Computation*
(EUROCRYPT 2010, arXiv 0910.2912), Definition 4, for families of circuits.

## Main definitions

* `QAdv.Timed.ofWords`: the costed circuit with given words of codes of gates.
* `QAdv.FamTimeOver`: a uniform family of circuits over a reference gate set.

## Main results

* `QAdv.FamTimeOver.stepTimeOver`: a uniform family is a family of step times.
* `QAdv.FamTimeOver.one_le_step`: no family is uniform at step cost zero.
* `QAdv.FamTimeOver.final_eq`, `QAdv.FamTimeOver.init_eq`: the final projector and the initial
  state of a uniform family do not depend on the index.
* `QAdvFamRuns.gateFam_famTimeOver`: a family that depends on its index is uniform.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CatCrypt.Quantum CatCrypt.Complexity.HandlerCost Matrix
open CatCrypt.Complexity.D CatCrypt.Core CatCrypt.Crypto

namespace CatCrypt.Quantum.QROM

variable {m n w q : ℕ}

/-- The costed circuit over `S₀` whose words are the lists of codes of gates of `W`. -/
def QAdv.Timed.ofWords {S₀ : GateSet (m * n * w)} {g : FTy} (code : g.den → S₀.G)
    (W : List (List g.den)) (ρ : DensityMatrix (m * n * w))
    (P : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) : QAdv.Timed S₀ q where
  gates j := (W.getD j []).map code
  init := ρ
  final := P

/-- **The time of a uniform family of circuits over the reference gate set `S₀`.** With the
gates of `S₀` coded by the finite ground type `g`, one closed D-term of time `c` and size `s`
computes from the index `x` the words of a costed circuit over `S₀` that erases to `A x` and has
time at most `T`; the initial state and the final projector do not depend on `x`. -/
def QAdv.FamTimeOver (Orc : CTree.Oracle) (S₀ : GateSet (m * n * w)) {g : FTy}
    (code : g.den → S₀.G) {a : Ty} (c s T : ℕ) (A : Val a → QAdv m n w q) : Prop :=
  ∃ (W : Val a → Val (.list (.list (.base g)))) (ρ : DensityMatrix (m * n * w))
    (P : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ),
    SizedTimeAdm Orc c s (fun x => SPComp.pure (W x)) ∧
      ∀ x, (QAdv.Timed.ofWords code (W x) ρ P : QAdv.Timed S₀ q).Erases (A x) ∧
        (QAdv.Timed.ofWords code (W x) ρ P : QAdv.Timed S₀ q).time 0 ≤ T

variable {Orc : CTree.Oracle} {S₀ : GateSet (m * n * w)} {g : FTy} {code : g.den → S₀.G}
  {a : Ty} {c s T : ℕ} {A : Val a → QAdv m n w q}

/-- **A uniform family is a family of step times.** Every circuit of a uniform family has the
step time `c + T` over `S₀` at the step cost `c`. -/
theorem QAdv.FamTimeOver.stepTimeOver (h : QAdv.FamTimeOver Orc S₀ code c s T A) (x : Val a) :
    QAdv.StepTimeOver S₀ c (A x) (c + T) := by
  obtain ⟨W, ρ, P, -, hW⟩ := h
  exact ⟨T, le_rfl, _, (hW x).1, (hW x).2⟩

/-- **No family is uniform at step cost zero.** -/
theorem QAdv.FamTimeOver.one_le_step (h : QAdv.FamTimeOver Orc S₀ code c s T A) : 1 ≤ c := by
  obtain ⟨W, ρ, P, ⟨-, -, r, -⟩, -⟩ := h
  have := r.time_le
  omega

/-- The final projector of a uniform family does not depend on the index. -/
theorem QAdv.FamTimeOver.final_eq (h : QAdv.FamTimeOver Orc S₀ code c s T A) (x y : Val a) :
    (A x).final = (A y).final := by
  obtain ⟨W, ρ, P, -, hW⟩ := h
  exact ((hW x).1.2.2).symm.trans (hW y).1.2.2

/-- The initial state of a uniform family does not depend on the index. -/
theorem QAdv.FamTimeOver.init_eq (h : QAdv.FamTimeOver Orc S₀ code c s T A) (x y : Val a) :
    (A x).init = (A y).init := by
  obtain ⟨W, ρ, P, -, hW⟩ := h
  exact ((hW x).1.2.1).symm.trans (hW y).1.2.1

end CatCrypt.Quantum.QROM

/-! ## Small runs

An input-dependent family of circuits without gates is uniform over no reference set; a family
that decides by a gate is refused over a set without the gate and charged over a set with it. -/

namespace CatCrypt.Quantum.QROM.QAdvFamRuns

open scoped ComplexOrder in
/-- The state of the one-dimensional register. -/
def ρ₁ : DensityMatrix (1 * 1 * 1) := ⟨1, Matrix.PosSemidef.one, by simp⟩

/-- The reference gate set with the gate `1` at weight one. -/
def idSet : GateSet (1 * 1 * 1) := ⟨Unit, fun _ => 1, fun _ => 1⟩

/-- The reference gate set with the gate `-1` at weight one. -/
def negSet : GateSet (1 * 1 * 1) := ⟨Unit, fun _ => -1, fun _ => 1⟩

/-- The unitary `-1` of the one-dimensional register is not the identity. -/
theorem neg_ne_one : (-1 : Matrix.unitaryGroup (Fin (1 * 1 * 1)) ℂ) ≠ 1 := by
  intro h
  have h' := congrArg (fun u : Matrix.unitaryGroup (Fin (1 * 1 * 1)) ℂ =>
    (u : Matrix (Fin (1 * 1 * 1)) (Fin (1 * 1 * 1)) ℂ) 0 0) h
  norm_num [Unitary.coe_neg] at h'

/-- The tabulating family at the booleans: no gate, and the final projector `1` at `true` and
`0` at `false`. -/
def tabFam : Bool → QAdv 1 1 1 0 := fun x =>
  { U := fun _ => 1, init := ρ₁, final := if x = true then 1 else 0,
    final_conjTranspose := by split <;> simp,
    final_mul_self := by split <;> simp }

/-- The family that decides by a gate: the unitary `-1` at `true`, no gate at `false`, and the
final projector `0`. -/
def gateFam : Bool → QAdv 1 1 1 0 := fun x =>
  { U := fun _ => if x = true then -1 else 1, init := ρ₁, final := 0,
    final_conjTranspose := by simp,
    final_mul_self := by simp }

/-- In the step time over a reference set, every circuit of the family has step
time `0` at step cost zero, over every reference set. -/
example (S₀ : GateSet (1 * 1 * 1)) (x : Bool) :
    QAdv.StepTimeOver S₀ 0 (tabFam x) 0 :=
  ⟨0, le_rfl, ⟨fun _ => [], ρ₁, if x = true then 1 else 0⟩,
    ⟨fun _ => by simp [GateSet.eval, tabFam], rfl, rfl⟩,
    by simp [QAdv.Timed.time, QAdv.Timed.gateTime, GateSet.cost]⟩

/-- **The tabulating family is refused.** The family is uniform over no reference set, at no step
cost, size and time: its final projector depends on the index. -/
example (Orc : CTree.Oracle) (S₀ : GateSet (1 * 1 * 1)) {g : FTy} (code : g.den → S₀.G)
    (c s T : ℕ) : ¬ QAdv.FamTimeOver Orc S₀ code (a := .base .bool) c s T tabFam := fun h => by
  have h' := congrFun (congrFun (h.final_eq true false) 0) 0
  simp [tabFam] at h'

/-- **No family of circuits is uniform at step cost zero.** -/
example (Orc : CTree.Oracle) (S₀ : GateSet (1 * 1 * 1)) {g : FTy} (code : g.den → S₀.G)
    {a : Ty} (A : Val a → QAdv 1 1 1 0) (s T : ℕ) : ¬ QAdv.FamTimeOver Orc S₀ code 0 s T A :=
  fun h => absurd h.one_le_step (by omega)

/-- **The decision by a gate is refused over a reference set without the gate.** -/
example (Orc : CTree.Oracle) {g : FTy} (code : g.den → idSet.G) (c s T : ℕ) :
    ¬ QAdv.FamTimeOver Orc idSet code (a := .base .bool) c s T gateFam := by
  rintro ⟨W, ρ, P, -, hW⟩
  have h1 : ∀ l : List idSet.G, idSet.eval l = 1 := fun l => by
    induction l with
    | nil => simp [GateSet.eval]
    | cons g l ih => rw [GateSet.eval_cons, ih]; simp [idSet]
  have h2 := ((hW true).1.1 0).symm.trans (h1 _)
  exact neg_ne_one (by simpa [gateFam] using h2)

/-- **The decision by a gate is charged over a reference set with the gate.** A uniform family
has step cost at least one, for the D-term that chooses the word, and time at least one, for
the gate. -/
example (Orc : CTree.Oracle) {g : FTy} (code : g.den → negSet.G) (c s T : ℕ)
    (h : QAdv.FamTimeOver Orc negSet code (a := .base .bool) c s T gateFam) : 1 ≤ c ∧ 1 ≤ T := by
  refine ⟨h.one_le_step, ?_⟩
  obtain ⟨W, ρ, P, -, hW⟩ := h
  have hA : QAdv.TimeOver negSet (gateFam true) T := ⟨_, (hW true).1, (hW true).2⟩
  have hcard := hA.card_le (fun _ => le_rfl)
  have hu : (Finset.univ.filter fun j : Fin (0 + 1) => (gateFam true).U j ≠ 1) = Finset.univ :=
    Finset.filter_true_of_mem fun _ _ => by simpa [gateFam] using neg_ne_one
  rw [hu] at hcard
  simpa using hcard

/-- **The decision by a gate is uniform over the reference set with the gate**, at time one:
the class of uniform families holds a family that depends on its index. -/
theorem gateFam_famTimeOver (Orc : CTree.Oracle) :
    ∃ c s : ℕ, QAdv.FamTimeOver Orc negSet (g := .unit) (a := .base .bool) (fun _ => ()) c s 1
      gateFam := by
  have hW := sizedTimeAdm_ofBody (O := Orc) (a := .base .bool)
    (b := .list (.list (.base .unit))) trivial trivial
    (.ite (.var .here) (.cons (.cons (.lit .unit ()) .nil) .nil) (.cons .nil .nil)) 8
    (fun v => by cases v <;> decide)
    (fun x : Bool => SPComp.pure (if x = true then [[()]] else [[]]))
    (fun x => by cases x <;> rfl)
  refine ⟨_, _, _, ρ₁, 0, hW, fun x => ⟨⟨fun j => ?_, rfl, rfl⟩, ?_⟩⟩
  · cases x <;>
      simp only [Nat.reduceMul, GateSet.eval, negSet, QAdv.Timed.ofWords, Nat.reduceAdd,
        Bool.false_eq_true, ↓reduceIte, Fin.val_eq_zero, List.map_const', List.map_replicate,
        List.prod_replicate, gateFam] <;>
      first | exact pow_zero _ | exact pow_one _
  · cases x <;>
      simp only [QAdv.Timed.time, QAdv.Timed.gateTime, Nat.reduceAdd, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, GateSet.cost, Nat.reduceMul, negSet,
        QAdv.Timed.ofWords, Bool.false_eq_true, ↓reduceIte, Fin.val_eq_zero, List.map_const',
        List.map_replicate, List.sum_replicate, smul_eq_mul, mul_one, Finset.sum_const,
        Finset.card_singleton, one_mul, add_zero] <;>
      decide

end CatCrypt.Quantum.QROM.QAdvFamRuns
