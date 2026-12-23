/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CostDemandMachine
import all CatCryptCore.Core.SPTreeTimed
import all CatCryptCore.Core.SPTreeTimedOps

/-!
# The double category of machines and demand arrows

A machine is a polynomial with a dynamical system on it, its state type carried along (`Mach`).
An arrow from a machine `M` to a machine `N` is a demand of the interface of `M` on the
interface of `N` with a map from the states of `N` to the states of `M`; the map is a map of
machines (`IsSysHom`) from `N` run through the demand to `M`. Arrows compose by the composite
demand and the composite map of states, along `use_comp`. Squares are the squares of grades of
`DPoly` between the clocks of the two demands, together with the run equation of `run_demand`
on both sides: the run of the user is the image of the regrouped run of the subroutine. The run
equation follows from the arrow and the ratio of the lengths, so the square laws are those of
`DPoly`. A square is therefore equivalent to its square of grades (`msq_iff`): with runs
`(length, cost)` as horizontal arrows the run content is carried by the arrows. Squares are
propositions and vertical arrows are data: an arrow carries its demand lens and its map of
states, and two arrows with the same demand and different maps of states are different.

The forgetful double functor to `DPoly` is surjective on objects (every polynomial carries the
machine with no state), on vertical arrows (a demand is the image of the arrow from the machine run
through it) and full on squares, so `DPoly` is its image.

On demands from `Q` to `P`, with `Q` having a position, every clock is the clock of a demand
exactly when `Q` has a position with no direction or every position of `P` has a direction
(`exists_demand_iff`). At grade one a demand needs, at the position of `P ◃^ 1` rooted at a
position with no direction, a position of `Q` with no direction, which gives the counterexample
`no_demand_of_empty`. For `Q = P` the condition holds whenever `P` has a position, so every
clock and every square of grades lifts on every polynomial with a position.

## Main definitions

* `IsSysHom`: maps of machines on one interface.
* `somePath`, `clockOf`: a path through a power, and the clock of given uses and cost.
* `Mach`, `MArrow`, `MArrow.RunSq`, `MSq`: machines, demand arrows, the run equation and the
  squares; the thin double category of machines.
* `Mach.forget`: the thin double functor to `DPoly`.

## Main results

* `IsSysHom.comp`, `IsSysHom.lens`, `IsSysHom.nStep`: maps of machines compose and are
  preserved by lenses and by runs.
* `exists_demand_iff`, `no_demand_of_empty`: the exact condition for every clock to be the clock of
  a demand.
* `clock_surjective_iff_nonempty`, `clock_surjective_of_nonempty`, `sq_lift_of_cond`,
  `sq_lift_of_nonempty`: clocks and squares of grades lift on every polynomial with a
  position, and only there.
* `MArrow.runSq_of_eq`, `MSq.of_dSq`, `msq_iff`: a square of grades between arrows carries
  the run equation, and a square of machines is its square of grades.
* `Mach.forget_obj_surjective`, `Mach.forget_mapV_surjective`, `Mach.forget_sq_full`: `DPoly`
  is the image of the double category of machines.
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

/-! ## 1. Maps of machines -/

/-- A map of states `h` is a map of machines from `A` to `B` on the same interface when it
commutes with the exposed positions and the updates. -/
def IsSysHom {S T : Type u} (h : S → T) (A : DynSystem S Q) (B : DynSystem T Q) : Prop :=
  ∀ s, (⟨A.expose s, fun d => h (A.update s d)⟩ : Q.Obj T) = ⟨B.expose (h s), B.update (h s)⟩

/-- The identity of states is a map of machines. -/
theorem IsSysHom.id {S : Type u} (A : DynSystem S Q) : IsSysHom (fun s => s) A A :=
  fun _ => rfl

/-- Maps of machines compose. -/
theorem IsSysHom.comp {S T V : Type u} {h : S → T} {h' : T → V} {A : DynSystem S Q}
    {B : DynSystem T Q} {C : DynSystem V Q} (hh : IsSysHom h A B) (hh' : IsSysHom h' B C) :
    IsSysHom (h' ∘ h) A C := by
  intro s
  calc (⟨A.expose s, fun d => h' (h (A.update s d))⟩ : Q.Obj V)
      = Q.map h' ⟨A.expose s, fun d => h (A.update s d)⟩ := rfl
    _ = Q.map h' ⟨B.expose (h s), B.update (h s)⟩ := by rw [hh s]
    _ = _ := hh' (h s)

/-- A map of machines is a map of the machines seen through a lens. -/
theorem IsSysHom.lens {S T : Type u} {h : S → T} {A : DynSystem S Q} {B : DynSystem T Q}
    (hh : IsSysHom h A B) (w : Lens Q R) : IsSysHom h (w ⊚ A) (w ⊚ B) :=
  fun s => congrArg w.mapObj (hh s)

/-- A map of machines is a map of their `n`-step systems. -/
theorem IsSysHom.nStep {S T : Type u} {h : S → T} {A : DynSystem S Q} {B : DynSystem T Q}
    (hh : IsSysHom h A B) (n : ℕ) : IsSysHom h (nStepL A n) (nStepL B n) := by
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    refine (congrArg (fun Z : (d : Q.B (A.expose s)) → (Q ◃^ n).Obj T =>
      (⟨⟨A.expose s, fun d => (Z d).1⟩, fun q => (Z q.1).2 q.2⟩ : (Q ◃^ (n + 1)).Obj T))
      (funext fun d => ih (A.update s d))).trans ?_
    exact congrArg (fun Z : Q.Obj T => (⟨⟨Z.1, fun d => (nStepL B n).expose (Z.2 d)⟩,
      fun q => (nStepL B n).update (Z.2 q.1) q.2⟩ : (Q ◃^ (n + 1)).Obj T)) (hh s)

/-! ## 2. Demands on the polynomials of every machine -/

/-- A path through every position of a power of a polynomial whose positions all have a
direction. -/
def somePath (hP : ∀ a, Nonempty (P.B a)) : (n : ℕ) → (t : (P ◃^ n).A) → (P ◃^ n).B t
  | 0, _ => PUnit.unit
  | n + 1, ⟨a, f⟩ => ⟨Classical.choice (hP a), somePath hP n (f (Classical.choice (hP a)))⟩

/-- The clock with `n` uses at cost `c`. -/
def clockOf (n c : ℕ) : Clocked Unit Unit := ⟨fun _ => (), fun _ => n, fun _ => c⟩

/-- At grade one there is no demand of an interface whose positions all have a direction on an
interface with a position with no direction. -/
theorem no_demand_of_empty (hQ : ∀ q, Nonempty (Q.B q)) {a : P.A} (ha : IsEmpty (P.B a)) :
    ¬∃ f : Demand Q P, f.clock = clockOf 1 0 := by
  rintro ⟨⟨k, c, w⟩, hf⟩
  have hk : k = 1 := congrArg (fun c => c.uses ()) hf
  subst hk
  obtain ⟨y⟩ := hQ (w.toFunA ⟨a, fun _ => PUnit.unit⟩)
  exact ha.false (w.toFunB _ y).1

/-- **The exact condition for clock surjectivity.** When `Q` has a position, every clock is the
clock of a demand of `Q` on `P` exactly when `Q` has a position with no direction or every
position of `P` has a direction. -/
theorem exists_demand_iff [Nonempty Q.A] :
    (∀ c : Clocked Unit Unit, ∃ f : Demand Q P, f.clock = c) ↔
      (∃ q, IsEmpty (Q.B q)) ∨ ∀ a, Nonempty (P.B a) := by
  constructor
  · intro hc
    by_contra hne
    push Not at hne
    obtain ⟨hq, a, ha⟩ := hne
    exact no_demand_of_empty hq ha (hc (clockOf 1 0))
  · rintro (⟨q, hq⟩ | hP) c
    · exact ⟨⟨c.uses (), c.cost (), (fun _ => q) ⇆ fun _ e => isEmptyElim e⟩, by ext <;> rfl⟩
    · obtain ⟨q⟩ := ‹Nonempty Q.A›
      exact ⟨⟨c.uses (), c.cost (), (fun _ => q) ⇆ fun t _ => somePath hP _ t⟩,
        by ext <;> rfl⟩

/-- **Every clock is the clock of a demand on every polynomial with a position.** -/
theorem clock_surjective_of_nonempty (hP : Nonempty P.A) (c : Clocked Unit Unit) :
    ∃ f : Demand P P, f.clock = c := by
  have := hP
  refine exists_demand_iff.mpr ?_ c
  by_cases h : ∃ a, IsEmpty (P.B a)
  · exact Or.inl h
  · simp only [not_exists, not_isEmpty_iff] at h
    exact Or.inr h

/-- **Clock surjectivity on endo-demands holds exactly on polynomials with a position.** A
demand of grade zero gives a position. -/
theorem clock_surjective_iff_nonempty :
    (∀ c : Clocked Unit Unit, ∃ f : Demand P P, f.clock = c) ↔ Nonempty P.A := by
  refine ⟨fun h => ?_, clock_surjective_of_nonempty⟩
  obtain ⟨⟨k, c, w⟩, hf⟩ := h (clockOf 0 0)
  have hk : k = 0 := congrArg (fun c => c.uses ()) hf
  subst hk
  exact ⟨w.toFunA PUnit.unit⟩

/-- **Every square of grades lifts** to a square of demands from `Q` to `P`, when `Q` has a
position and `Q` has a position with no direction or every position of `P` has a
direction. -/
theorem sq_lift_of_cond [Nonempty Q.A] (hc : (∃ q, IsEmpty (Q.B q)) ∨ ∀ a, Nonempty (P.B a))
    {x z : ℕ × ℕ} {f g : Clocked Unit Unit} (s : DSq x f g z) :
    ∃ f' g' : Demand Q P, f'.clock = f ∧ g'.clock = g ∧
      ThinDoubleCategory.Sq (C := DPoly.{u}) (a := Q) (b := Q) (c := P) (d := P) x f' g' z := by
  obtain ⟨f', hf⟩ := exists_demand_iff.mpr hc f
  obtain ⟨g', hg⟩ := exists_demand_iff.mpr hc g
  refine ⟨f', g', hf, hg, ?_⟩
  change DSq x f'.clock g'.clock z
  rw [hf, hg]
  exact s

/-- **Every square of grades lifts** to a square of demands on every polynomial with a
position. -/
theorem sq_lift_of_nonempty (hP : Nonempty P.A) {x z : ℕ × ℕ} {f g : Clocked Unit Unit}
    (s : DSq x f g z) :
    ∃ f' g' : Demand P P, f'.clock = f ∧ g'.clock = g ∧
      ThinDoubleCategory.Sq (C := DPoly.{u}) (a := P) (b := P) (c := P) (d := P) x f' g' z := by
  obtain ⟨f', hf⟩ := clock_surjective_of_nonempty hP f
  obtain ⟨g', hg⟩ := clock_surjective_of_nonempty hP g
  refine ⟨f', g', hf, hg, ?_⟩
  change DSq x f'.clock g'.clock z
  rw [hf, hg]
  exact s

/-! ## 3. The double category of machines -/

/-- A machine: a polynomial with a dynamical system on it, the state type carried along. -/
structure Mach : Type (u + 1) where
  /-- The interface of the machine. -/
  poly : PFunctor.{u, u}
  /-- The state type of the machine. -/
  State : Type u
  /-- The dynamical system. -/
  sys : DynSystem State poly

/-- An arrow from the machine `M` to the machine `N`: a demand of the interface of `M` on the
interface of `N`, and a map from the states of `N` to the states of `M` that is a map of
machines from `N` run through the demand to `M`. -/
@[ext] structure MArrow (M N : Mach.{u}) where
  /-- The demand of the user `M` on the subroutine `N`. -/
  demand : Demand M.poly N.poly
  /-- The map of states. -/
  st : N.State → M.State
  /-- The machine `N` run through the demand maps to `M`. -/
  run : IsSysHom st (demand.lens ⊚ nStepL N.sys demand.grade) M.sys

/-- The identity arrow: the unit demand and the identity of states. -/
def MArrow.id (M : Mach.{u}) : MArrow M M :=
  ⟨Demand.id M.poly, fun s => s, IsSysHom.id M.sys⟩

/-- The composite arrow: the composite demand and the composite map of states. -/
def MArrow.comp {M N K : Mach.{u}} (f : MArrow M N) (g : MArrow N K) : MArrow M K where
  demand := Demand.comp f.demand g.demand
  st := f.st ∘ g.st
  run := by
    have h := ((g.run.nStep f.demand.grade).lens f.demand.lens).comp f.run
    change IsSysHom _ (demandComp f.demand.lens g.demand.lens ⊚
      nStepL K.sys (g.demand.grade * f.demand.grade)) M.sys
    rwa [← use_comp]

/-- The vertical category of machines and demand arrows. -/
instance : Category Mach.{u} where
  Hom M N := MArrow M N
  id M := MArrow.id M
  comp f g := MArrow.comp f g
  id_comp f := MArrow.ext (Demand.id_comp f.demand) rfl
  comp_id f := MArrow.ext (Demand.comp_id f.demand) rfl
  assoc f g h := MArrow.ext (Demand.assoc f.demand g.demand h.demand) rfl

/-- The horizontal category: runs `(length, cost)` under concatenation. -/
instance : Category (Hor Mach.{u}) where
  Hom _ _ := ℕ × ℕ
  id _ := (0, 0)
  comp x y := (x.1 + y.1, x.2 + y.2)
  id_comp _ := Prod.ext (Nat.zero_add _) (Nat.zero_add _)
  comp_id _ := Prod.ext (Nat.add_zero _) (Nat.add_zero _)
  assoc _ _ _ := Prod.ext (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)

/-- The run equation of an arrow over a run `x` of the user and a run `z` of the subroutine:
`z` has `grade * x.1` steps, and the map of states is a map of machines from the run of `z.1`
steps of the subroutine, regrouped and seen through the power of the demand lens, to the run of
`x.1` steps of the user. -/
def MArrow.RunSq {M N : Mach.{u}} (f : MArrow M N) (x z : ℕ × ℕ) : Prop :=
  ∃ h : z.1 = f.demand.grade * x.1, IsSysHom f.st
    (Lens.compNthMap f.demand.lens x.1 ⊚ (mulIso N.poly f.demand.grade x.1).toLens ⊚
      powCast N.poly h ⊚ nStepL N.sys z.1) (nStepL M.sys x.1)

/-- **The run equation of an arrow.** Over runs whose lengths stand in the ratio of the grade,
the arrow carries the run equation of `run_demand`. -/
theorem MArrow.runSq_of_eq {M N : Mach.{u}} (f : MArrow M N) {x z : ℕ × ℕ}
    (h : z.1 = f.demand.grade * x.1) : f.RunSq x z := by
  refine ⟨h, ?_⟩
  rw [powCast_comp_nStepL, ← run_demand]
  exact f.run.nStep x.1

/-- A square of machines: a square of grades between the clocks of the two demands, with the
run equation on both sides. -/
def MSq {a b c d : Mach.{u}} (x : ℕ × ℕ) (f : MArrow a c) (g : MArrow b d) (z : ℕ × ℕ) : Prop :=
  DSq x f.demand.clock g.demand.clock z ∧ f.RunSq x z ∧ g.RunSq x z

/-- A square of grades between the clocks of two arrows is a square of machines. -/
theorem MSq.of_dSq {a b c d : Mach.{u}} {x z : ℕ × ℕ} {f : MArrow a c} {g : MArrow b d}
    (s : DSq x f.demand.clock g.demand.clock z) : MSq x f g z := by
  refine ⟨s, f.runSq_of_eq s.2.1, g.runSq_of_eq ?_⟩
  obtain ⟨h1, h2, -⟩ := s
  rw [h1] at h2
  exact h2

/-- **A square of machines is its square of grades.** The run equations follow from the arrows. -/
theorem msq_iff {a b c d : Mach.{u}} {x z : ℕ × ℕ} {f : MArrow a c} {g : MArrow b d} :
    MSq x f g z ↔ DSq x f.demand.clock g.demand.clock z :=
  ⟨fun s => s.1, MSq.of_dSq⟩

/-- **The double category of machines.** Vertical arrows are demand arrows, horizontal arrows
are runs, and a square is a square of grades together with the run equation of both sides. -/
instance : ThinDoubleCategory Mach.{u} where
  Sq x f g z := MSq x f g z
  vcomp s t := MSq.of_dSq (Demand.dSq_clock_comp s.1 t.1)
  hcomp s t := MSq.of_dSq (DSq.hcomp s.1 t.1)
  vid x := MSq.of_dSq (Demand.dSq_clock_id _ _ x)
  hid _ := MSq.of_dSq (DSq.hid _)

/-- **The forgetful double functor** to the double category of runs and demands: it forgets the
machine of every object and the map of states of every arrow. -/
def Mach.forget : ThinDoubleFunctor Mach.{u} DPoly.{u} where
  obj M := M.poly
  mapV f := f.demand
  mapH x := x
  mapV_id _ := rfl
  mapV_comp _ _ := rfl
  mapH_id _ := rfl
  mapH_comp _ _ := rfl
  map_sq s := s.1

/-- **The image on objects is every polynomial**: each carries the machine with no state. -/
theorem Mach.forget_obj_surjective (P : DPoly.{u}) : ∃ M : Mach.{u}, Mach.forget.obj M = P :=
  ⟨⟨P, PEmpty.{u + 1}, (fun e => PEmpty.elim e) ⇆ fun s _ => s⟩, rfl⟩

/-- **The image on arrows is every demand**: a demand on a machine is the image of the arrow from
the machine run through the demand, with the identity map of states. -/
theorem Mach.forget_mapV_surjective (f : Demand Q P) {S : Type u} (D : DynSystem S P) :
    ∃ g : MArrow ⟨Q, S, f.lens ⊚ nStepL D f.grade⟩ ⟨P, S, D⟩, g.demand = f :=
  ⟨⟨f, fun s => s, IsSysHom.id _⟩, rfl⟩

/-- **The image is full on squares**: a square of runs and demands between the images of two
arrows of machines is the image of a square of machines. -/
theorem Mach.forget_sq_full {a b c d : Mach.{u}} {x z : ℕ × ℕ} {f : a ⟶ c} {g : b ⟶ d}
    (s : ThinDoubleCategory.Sq (C := DPoly.{u}) x (Mach.forget.mapV f) (Mach.forget.mapV g) z) :
    ThinDoubleCategory.Sq (C := Mach.{u}) x f g z :=
  MSq.of_dSq s

end
end CatCrypt.Crypto.CostDemandDouble
