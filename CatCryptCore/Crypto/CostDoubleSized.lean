/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CostDoubleInst
public import CatCryptCore.Crypto.CostDoubleSize
import all CatCryptCore.Core.SPTreeTimed
import all CatCryptCore.Core.SPTreeTimedOps

/-!
# Size-relative grades at D

The grading `timeAdmGrading` of the D arrows has constant grades: a realizer at time `n` calls its
closure within `n` steps at every input. This module grades the D arrows between first-order types
with a size of their values by `SizeGrade`: one closed term realizes the arrow, its call at an
input of size `m` costs at most `g.time m` steps, and every leaf of the call has size at most
`g.size m`. The size of a value here is a function chosen with the type; it is unrelated to the
size of a term in `SizedTimeAdm`.

On the types whose values have size at most `B` the two gradings agree: evaluation at `B`
sends the grade `g` to the constant grade `g.time B`, and the constant grade `n` gives the
size-relative grade with time `n` and size `B`. Without the bound on the target there is no
such change of model: the constants `fun _ => K` into the natural numbers have one constant time
grade and no common bound on the size of the output.

The size-relative grading of the D arrows reaches the existing gradings through
`timeAdmGrading`: `dEvalAt`, then `dToCert`.

## Main definitions

* `SizedFOTy`, `DSized`: first-order D types with a size of their values, and the D arrows
  between them.
* `SizedRealizer`: a realizer at a size-relative grade.
* `dSizeGrading`: the grading of `DSized` by `SizeGrade`, unit `(1, id)`, overhead `(3, id)`.
* `dBdd`: the types whose values have size at most `B`.
* `dEvalAt`, `dConstAt`: evaluation at `B` and its converse on those types.
* `dBddSizeModel`, `dBddTimeModel`: the bounded models as objects of the double category.

## Main results

* `dSize_bdd_iff`: on the types of size at most `B`, a size-relative grade with time at most
  `n` at `B` exists exactly when the constant grade `n` holds.
* `sq_dEvalAt`, `sq_dConstAt`: the squares of the two changes of model.
* `costed_cert_of_dSize`: a size-relative grade gives a time certificate on bounded types.
* `allRet_of_isOutcome`: a possible outcome of a tree is one of its leaves.
* `no_constToSize`, `no_timeToSize`: without a bound on the sizes, no grade map sends the
  constant grades to size-relative grades.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto

open CategoryTheory CatCrypt.Core CatCrypt.Complexity.D UCMonad UCTransparent

/-- A first-order D type with a size of its values. -/
structure SizedFOTy where
  /-- The first-order type. -/
  ty : FOTy
  /-- The size of a value. -/
  size : Val ty.1 → ℕ

/-- The D arrows between sized first-order types: the category induced by `DKleisli`. -/
abbrev DSized : Type := InducedCategory DKleisli SizedFOTy.ty

/-- Forgetting the sizes. -/
noncomputable abbrev dForget : DSized ⥤ DKleisli := inducedFunctor _

/-- The size-relative grade of a step of constant time `k` that keeps the size. -/
def sizeStep (k : ℕ) : SizeGrade := ⟨fun _ => k, _root_.id, monotone_const, monotone_id⟩

/-- The size-relative grade of constant time `n` and constant output size `B`. -/
def sizeConst (n B : ℕ) : SizeGrade := ⟨fun _ => n, fun _ => B, monotone_const, monotone_const⟩

/-- A realizer of `f` at the size-relative grade `g`: a closed D-term evaluating in `evalCost`
steps to a closure whose call at an input `x` costs at most `g.time (sa x)` steps together with
the evaluation and the β-step, whose leaves have size at most `g.size (sa x)`, and which means
`f` in `SPComp`. -/
structure SizedRealizer (O : CTree.Oracle) {a b : Ty} (sa : Val a → ℕ) (sb : Val b → ℕ)
    (g : SizeGrade) (f : Val a → SPComp (Val b)) : Type where
  /-- The closed term. -/
  term : Tm [] (.arr a b)
  /-- The steps of evaluating the term to a closure. -/
  evalCost : ℕ
  /-- The closure. -/
  closure : Val (.arr a b)
  evals : term.EvalsTo evalCost closure
  eval_le : evalCost + 1 ≤ g.time 0
  cost_le : ∀ x, evalCost + 1 + (closure x).cost ≤ g.time (sa x)
  size_le : ∀ x, (closure x).AllRet fun y => sb y ≤ g.size (sa x)
  run_eq : ∀ x, (closure x).run O = f x

namespace SizedRealizer

variable {O : CTree.Oracle} {a b c : Ty} {sa : Val a → ℕ} {sb : Val b → ℕ} {sc : Val c → ℕ}

/-- A realizer at a grade is one at every larger grade. -/
def relax {g g' : SizeGrade} {f : Val a → SPComp (Val b)} (r : SizedRealizer O sa sb g f)
    (h : g ≤ g') : SizedRealizer O sa sb g' f :=
  { r with
    eval_le := r.eval_le.trans (h.1 0)
    cost_le := fun x => (r.cost_le x).trans (h.1 _)
    size_le := fun x => (r.size_le x).mono fun _ hy => hy.trans (h.2 _) }

/-- The realizer `λx. x` of `pure`, at the grade `sizeStep 1`. -/
def pure (O : CTree.Oracle) (sa : Val a → ℕ) :
    SizedRealizer O sa sa (sizeStep 1) (fun x => SPComp.pure x) where
  term := .lam (.var .here)
  evalCost := 0
  closure := fun v => .ret v
  evals := rfl
  eval_le := le_rfl
  cost_le := fun _ => le_rfl
  size_le := fun _ => le_rfl
  run_eq := fun _ => rfl

/-- The realizer `Tm.compose` of the Kleisli composite: the time of the second arrow is read at
the output size of the first. -/
def bind {g g' : SizeGrade} {f : Val a → SPComp (Val b)} {k : Val b → SPComp (Val c)}
    (rf : SizedRealizer O sa sb g f) (rk : SizedRealizer O sb sc g' k) :
    SizedRealizer O sa sc (g + g' + sizeStep 3) (fun x => f x >>= k) where
  term := Tm.compose rk.term rf.term
  evalCost := rk.evalCost + rf.evalCost + 2
  closure := composeClosure rk.closure rf.closure
  evals := evalsTo_compose rk.evals rf.evals
  eval_le := by
    have h1 := rf.eval_le
    have h2 := rk.eval_le
    have h3 := g'.time_mono (Nat.zero_le (g.size 0))
    change _ ≤ g.time 0 + g'.time (g.size 0) + 3
    omega
  cost_le x := by
    have hB : (rf.closure x).AllRet fun v =>
        (CTree.tick (rk.closure v)).cost ≤ g'.time (g.size (sa x)) - rk.evalCost := by
      refine (rf.size_le x).mono fun v hv => ?_
      have := rk.cost_le v
      have := g'.time_mono hv
      rw [CTree.cost_tick]
      omega
    have h := CTree.cost_bind_le _ _ _ hB
    have h1 := rf.cost_le x
    have h2 := rk.eval_le
    have h3 := g'.time_mono (Nat.zero_le (g.size (sa x)))
    change _ + 1 + (CTree.tick ((rf.closure x).bind fun v => CTree.tick (rk.closure v))).cost ≤
      g.time (sa x) + g'.time (g.size (sa x)) + 3
    rw [CTree.cost_tick]
    omega
  size_le x := by
    change ((CTree.tick (rf.closure x)).bind fun v => CTree.tick (rk.closure v)).AllRet
      fun y => sc y ≤ g'.size (g.size (sa x))
    refine CTree.allRet_bind _ _ ?_
    exact (rf.size_le x).mono fun v hv =>
      (rk.size_le v).mono fun y hy => hy.trans (g'.size_mono hv)
  run_eq x := by
    rw [composeClosure_run, rf.run_eq]
    exact congrArg _ (funext rk.run_eq)

end SizedRealizer

/-- **The size-relative grading of the D arrows.** An arrow between sized first-order types has
the grade `g` when one closed term realizes it with the call at an input of size `m` within
`g.time m` steps and the leaves of the call of size at most `g.size m`; identities at
`sizeStep 1`, composites at the sum of the grades plus `sizeStep 3`. -/
def dSizeGrading (O : CTree.Oracle) : CostGrading DSized SizeGrade where
  Costed {X Y} f g := Nonempty (SizedRealizer O X.size Y.size g f.hom.hom)
  unit := sizeStep 1
  overhead := sizeStep 3
  mono h hle := h.elim fun r => ⟨r.relax hle⟩
  id_mem X := ⟨SizedRealizer.pure O X.size⟩
  comp_mem hf hg := hf.elim fun rf => hg.elim fun rg => ⟨rf.bind rg⟩

/-- The sized first-order types whose values have size at most `B`. -/
def dBdd (B : ℕ) : ObjectProperty DSized := fun X => ∀ x, X.size x ≤ B

/-- **Evaluation at a bound on the sizes.** On the types of size at most `B`, a size-relative
grade `g` gives the constant grade `g.time B`. -/
noncomputable def dEvalAt (O : CTree.Oracle) (B : ℕ) :
    GradingHom ((dSizeGrading O).comap (dBdd B).ι) (timeAdmGrading O) where
  F := (dBdd B).ι ⋙ dForget
  φ g := g.time B
  mono _ _ h := h.1 B
  map_costed {X Y f g} h := h.elim fun r => ⟨X.obj.ty.2, Y.obj.ty.2, ⟨{
    term := r.term
    evalCost := r.evalCost
    callCost := g.time B - r.evalCost - 1
    closure := r.closure
    evals := r.evals
    call_le := fun v => by
      have h1 := r.cost_le v
      have h2 : g.time (X.obj.size v) ≤ g.time B := g.time_mono (X.property v)
      change r.evalCost + 1 + (r.closure v).cost ≤ g.time (X.obj.size v) at h1
      omega
    time_le := by
      have := r.eval_le
      have := g.time_mono (Nat.zero_le B)
      omega
    run_eq := r.run_eq }⟩⟩

/-- **The constant grades on bounded types.** On the types of size at most `B`, the constant
grade `n` gives the size-relative grade of time `n` and size `B`. -/
noncomputable def dConstAt (O : CTree.Oracle) (B : ℕ) :
    GradingHom ((timeAdmGrading O).comap ((dBdd B).ι ⋙ dForget))
      ((dSizeGrading O).comap (dBdd B).ι) where
  F := 𝟭 _
  φ n := sizeConst n B
  mono _ _ h := ⟨fun _ => h, fun _ => le_rfl⟩
  map_costed {X Y f n} h := h.2.2.elim fun r => ⟨{
    term := r.term
    evalCost := r.evalCost
    closure := r.closure
    evals := r.evals
    eval_le := by
      have := r.time_le
      change _ ≤ n
      omega
    cost_le := fun x => by
      have := r.call_le x
      have := r.time_le
      change _ ≤ n
      omega
    size_le := fun _ => CTree.AllRet.of_forall (fun y => Y.property y) _
    run_eq := r.run_eq }⟩

/-- Evaluation at `B` after the constant grades is the identity of grades. -/
example (O : CTree.Oracle) (B : ℕ) : ((dConstAt O B).comp (dEvalAt O B)).φ = _root_.id := rfl

/-- **Agreement on bounded types.** On the types of size at most `B`, an arrow has a
size-relative grade with time at most `n` at `B` exactly when it has the constant grade `n`. -/
theorem dSize_bdd_iff (O : CTree.Oracle) (B n : ℕ) {X Y : (dBdd B).FullSubcategory}
    (f : X ⟶ Y) :
    (∃ g : SizeGrade, g.time B ≤ n ∧ ((dSizeGrading O).comap (dBdd B).ι).Costed f g) ↔
      ((timeAdmGrading O).comap ((dBdd B).ι ⋙ dForget)).Costed f n := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact (timeAdmGrading O).mono ((dEvalAt O B).map_costed h) hg
  · intro h
    exact ⟨sizeConst n B, le_rfl, (dConstAt O B).map_costed h⟩

/-- On the types of size at most `B`, an arrow of size-relative grade `g` has the time
certificate `g.time B + OT.time * g.time B`. -/
theorem costed_cert_of_dSize {O : CTree.Oracle} (OT : CostedOracle O) (B : ℕ)
    {X Y : (dBdd B).FullSubcategory} {f : X ⟶ Y} {g : SizeGrade}
    (h : ((dSizeGrading O).comap (dBdd B).ι).Costed f g) :
    spKleisliTimeGrading.Costed (((dEvalAt O B).comp (dToCert OT)).F.map f)
      (g.time B + OT.time * g.time B) :=
  ((dEvalAt O B).comp (dToCert OT)).map_costed h

/-! ### The bounded models as objects of the double category -/

/-- The size-relative model on the types of size at most `B`. -/
noncomputable def dBddSizeModel (O : CTree.Oracle) (B : ℕ) : GradedCat.{1, 1, 0} :=
  GradedCat.asSmall.{1} ⟨(dBdd B).FullSubcategory, SizeGrade, (dSizeGrading O).comap (dBdd B).ι⟩

/-- The constant-time model on the types of size at most `B`. -/
noncomputable def dBddTimeModel (O : CTree.Oracle) (B : ℕ) : GradedCat.{1, 1, 0} :=
  GradedCat.asSmall.{1}
    ⟨(dBdd B).FullSubcategory, ℕ, (timeAdmGrading O).comap ((dBdd B).ι ⋙ dForget)⟩

/-- **The square of evaluation at `B`**: a path of size-graded arrows on bounded types over the
path of their constant grades in D. -/
theorem sq_dEvalAt (O : CTree.Oracle) (B : ℕ) {X Y : GQuiv (dBddSizeModel O B).C SizeGrade}
    (p : Quiver.Path X Y) :
    ThinDoubleCategory.Sq (C := GradedCat.Obj.{1, 1, 0}) (a := ⟨dBddSizeModel O B, X⟩)
      (b := ⟨dBddSizeModel O B, Y⟩) (c := ⟨dModel O, (dEvalAt O B).asSmall.edge.obj X⟩)
      (d := ⟨dModel O, (dEvalAt O B).asSmall.edge.obj Y⟩) (GradedCat.HHom.mk p)
      (GradedCat.VHom.mk (dEvalAt O B).asSmall rfl) (GradedCat.VHom.mk (dEvalAt O B).asSmall rfl)
      (GradedCat.HHom.mk ((dEvalAt O B).asSmall.edge.mapPath p)) :=
  GradedCat.Sq.ofMap (𝒞 := dBddSizeModel O B) (𝒟 := dModel O) (dEvalAt O B).asSmall p

/-- **The square of the constant grades on bounded types**: a path of constant-time arrows on
bounded types over the path of their size-relative grades. -/
theorem sq_dConstAt (O : CTree.Oracle) (B : ℕ) {X Y : GQuiv (dBddTimeModel O B).C ℕ}
    (p : Quiver.Path X Y) :
    ThinDoubleCategory.Sq (C := GradedCat.Obj.{1, 1, 0}) (a := ⟨dBddTimeModel O B, X⟩)
      (b := ⟨dBddTimeModel O B, Y⟩) (c := ⟨dBddSizeModel O B, (dConstAt O B).asSmall.edge.obj X⟩)
      (d := ⟨dBddSizeModel O B, (dConstAt O B).asSmall.edge.obj Y⟩) (GradedCat.HHom.mk p)
      (GradedCat.VHom.mk (dConstAt O B).asSmall rfl)
      (GradedCat.VHom.mk (dConstAt O B).asSmall rfl)
      (GradedCat.HHom.mk ((dConstAt O B).asSmall.edge.mapPath p)) :=
  GradedCat.Sq.ofMap (𝒞 := dBddTimeModel O B) (𝒟 := dBddSizeModel O B) (dConstAt O B).asSmall p

/-! ### No size bound from constant grades on unbounded types -/

/-- A possible outcome of the denotation of a tree is a leaf of the tree: a predicate at every
leaf holds at every possible outcome. -/
theorem allRet_of_isOutcome (O : CTree.Oracle) {α : Type} {P : α → Prop} {t : CTree α}
    (ht : t.AllRet P) {b : α} (hb : IsOutcome (t.run O) b) : P b := by
  induction t with
  | ret a => exact isOutcome_pure hb ▸ ht
  | tick t ih => exact ih ht hb
  | sample f k ih =>
    obtain ⟨a, -, ha⟩ := isOutcome_bind hb
    exact ih a (ht a) ha
  | get n f k ih =>
    obtain ⟨a, -, ha⟩ := isOutcome_bind hb
    exact ih a (ht a) ha
  | set n f v k ih =>
    obtain ⟨a, -, ha⟩ := isOutcome_bind hb
    exact ih ht ha
  | query d r x k ih =>
    obtain ⟨a, -, ha⟩ := isOutcome_bind hb
    exact ih a (ht a) ha
  | fail =>
    obtain ⟨hp, hp', h⟩ := hb
    simp [CTree.run, SPComp.fail] at h

/-- The unit type of D, every value of size `0`. -/
def unitSized : DSized := ⟨⟨.unit, trivial⟩, fun _ => 0⟩

/-- The natural numbers of D, a number of size itself. -/
def natSized : DSized := (⟨⟨.nat, trivial⟩, fun n => (show ℕ from n)⟩ : SizedFOTy)

/-- The constant arrow with value `K` from the unit type to the natural numbers. -/
noncomputable def dConstNat (K : ℕ) : unitSized ⟶ natSized :=
  InducedCategory.homMk (InducedCategory.homMk fun _ => SPComp.pure (show Val Ty.nat from K))

/-- Every constant arrow `dConstNat K` has the constant grade `1`. -/
theorem timeAdm_dConstNat (O : CTree.Oracle) (K : ℕ) :
    (timeAdmGrading O).Costed (dForget.map (dConstNat K)) 1 :=
  (sizedTimeAdm_ofBody (O := O) (a := .unit) (b := .nat) trivial trivial (.natLit K) 0
    (fun _ => le_refl _) _ (fun _ => rfl)).timeAdm

/-- A size-relative grade of `dConstNat K` bounds `K` by its output size at `0`. -/
theorem le_size_of_dConstNat (O : CTree.Oracle) (K : ℕ) {g : SizeGrade}
    (h : (dSizeGrading O).Costed (dConstNat K) g) : K ≤ g.size 0 := by
  obtain ⟨r⟩ := h
  have h1 := r.size_le (Val.default _)
  exact allRet_of_isOutcome O h1 (by rw [r.run_eq]; exact isOutcome_pure_iff.2 rfl)

/-- **No size-relative grade from a constant grade.** No map of grades sends the constant grade
of every D arrow between sized types to a size-relative grade of the arrow: the constants
`dConstNat K` share the constant grade `1` and their outputs have no common size bound. -/
theorem no_constToSize (O : CTree.Oracle) (φ : ℕ → SizeGrade) :
    ¬ ∀ {X Y : DSized} (f : X ⟶ Y) (n : ℕ),
      (timeAdmGrading O).Costed (dForget.map f) n → (dSizeGrading O).Costed f (φ n) := by
  intro h
  have := le_size_of_dConstNat O _ (h (dConstNat ((φ 1).size 0 + 1)) 1 (timeAdm_dConstNat O _))
  omega

/-- No change of model over the identity functor goes from the constant grading of the sized D
arrows to the size-relative grading. -/
theorem no_timeToSize (O : CTree.Oracle)
    (Φ : GradingHom ((timeAdmGrading O).comap dForget) (dSizeGrading O)) : Φ.F ≠ 𝟭 DSized := by
  intro hF
  refine no_constToSize O Φ.φ fun f n hf => ?_
  have h1 := Φ.map_costed (f := f) hf
  rw [hF] at h1
  exact h1

end CatCrypt.Crypto
