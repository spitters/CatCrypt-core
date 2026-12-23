/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCTransparent
public import CatCryptCore.Crypto.UCTransparentMulti
public import CatCryptCore.Prob.Support

/-!
# Possible outcomes of a computation

The value `a` is a possible outcome of `c : SPComp α` (`IsOutcome c a`) when, from some initial
heap, `c` returns `a` with some final heap with nonzero probability. The invariants of reactive
systems are stated over the possible outcomes of their steps. The possible outcomes of a point
mass, a map and a bind with a pure head are computed by `isOutcome_pure_iff`, `isOutcome_map_iff`,
`isOutcome_bind_pure_iff` and `isOutcome_bind_iff_of_isPure` (a uniform draw:
`isOutcome_bind_sample_iff`), and the universal statements over them by `forall_isOutcome_pure`,
`forall_isOutcome_map` and `forall_isOutcome_bind_of_forall`.

Two systems related by a state map that commutes with steps from the states of an invariant
realize one another at distance `0` (`realizes_zero_of_stepMap_on`, through the restriction
`restrictInv` of a system to the states of the invariant); so do two systems with the same state,
initial state and steps (`realizes_zero_of_step_eq`).

## Main definitions

* `IsOutcome`: the possible outcomes of a computation.
* `liftInv`, `restrictInv`: a system restricted to the states of an invariant.

## Main results

* `isOutcome_pure_iff`, `isOutcome_map_iff`, `isOutcome_bind_pure_iff`,
  `isOutcome_bind_iff_of_isPure`, `isOutcome_bind_sample_iff`: the possible outcomes of the
  basic computations.
* `bind_congr_isOutcome`, `exists_bind_pure_of_isOutcome`: binds and factorizations over the
  possible outcomes.
* `realizes_zero_of_stepMap_on`: distance-`0` realization from a state map on an invariant.
* `realizes_zero_of_step_eq`: distance-`0` realization from equal steps.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open scoped ENNReal

/-! ## Possible outcomes of a computation -/

/-- The value `a` is a possible outcome of `c`: from some initial heap, `c` returns `a` with
some final heap with nonzero probability. -/
def IsOutcome {α : Type} (c : SPComp α) (a : α) : Prop :=
  ∃ hp hp', c hp (some (a, hp')) ≠ 0

section Outcome

variable {α β : Type}

/-- The possible outcomes of a pure computation. -/
theorem isOutcome_pure {a b : α} (h : IsOutcome (SPComp.pure a) b) : a = b := by
  obtain ⟨hp, hp', h⟩ := h
  have := (SDistr.mem_support_pure_iff _ _).mp h
  grind

/-- A possible outcome of a bind is a possible outcome of the continuation at a possible
outcome of the head. -/
@[grind →] theorem isOutcome_bind {c : SPComp α} {f : α → SPComp β} {b : β}
    (h : IsOutcome (SPComp.bind c f) b) : ∃ a, IsOutcome c a ∧ IsOutcome (f a) b := by
  obtain ⟨hp, hp', h⟩ := h
  obtain ⟨⟨a, h₁⟩, ha, hb⟩ := SDistr.bind_support_witness h
  exact ⟨a, ⟨hp, h₁, ha⟩, ⟨h₁, hp', hb⟩⟩

/-- The image of a possible outcome is a possible outcome of the map. -/
theorem isOutcome_map {c : SPComp α} {a : α} (f : α → β) (h : IsOutcome c a) :
    IsOutcome (SPComp.map f c) (f a) := by
  obtain ⟨hp, hp', h⟩ := h
  refine ⟨hp, hp', fun h0 => h ?_⟩
  simp only [SPComp.map, SPComp.bind_def, SPComp.pure_def, SDistr.bind, PMF.bind_apply,
    tsum_eq_zero_iff] at h0
  have := h0 (some (a, hp'))
  classical
  simpa using this

/-- Two continuations that agree at the possible outcomes of `c` give equal binds. -/
theorem bind_congr_isOutcome {c : SPComp α} {f g : α → SPComp β}
    (h : ∀ a, IsOutcome c a → f a = g a) : SPComp.bind c f = SPComp.bind c g := by
  funext hp
  refine SDistr.bind_congr_support fun p hp₂ => ?_
  obtain ⟨a, h₁⟩ := p
  dsimp only
  rw [h a ⟨hp, h₁, hp₂⟩]

/-- A computation whose possible outcomes satisfy `P` factors through the subtype of `P`. -/
theorem exists_bind_pure_of_isOutcome (c : SPComp α) (P : α → Prop)
    (h : ∀ a, IsOutcome c a → P a) :
    ∃ (γ : Type) (c' : SPComp γ) (g : γ → α),
      c = SPComp.bind c' (fun b => SPComp.pure (g b)) ∧ ∀ b, P (g b) := by
  classical
  refine ⟨{a // P a}, fun hp => (c hp).bind fun p =>
    if hP : P p.1 then SDistr.pure (⟨p.1, hP⟩, p.2) else SDistr.fail, Subtype.val, ?_,
    fun b => b.2⟩
  funext hp
  change c hp = (((c hp).bind fun p => if hP : P p.1 then
    SDistr.pure ((⟨p.1, hP⟩ : {a // P a}), p.2) else SDistr.fail).bind fun q =>
      SDistr.pure ((q.1 : α), q.2))
  rw [SDistr.bind_assoc]
  refine (SDistr.bind_pure (c hp)).symm.trans (SDistr.bind_congr_support fun p hp₂ => ?_)
  obtain ⟨a, h₁⟩ := p
  have ha : P a := h a ⟨hp, h₁, hp₂⟩
  grind

/-- The possible outcomes of a point mass: its value. -/
@[simp, grind =] theorem isOutcome_pure_iff {a b : α} : IsOutcome (SPComp.pure a) b ↔ a = b := by
  refine ⟨isOutcome_pure, fun h => ⟨Heap.empty, Heap.empty, ?_⟩⟩
  subst h
  simp [SPComp.pure_def, SDistr.pure, PMF.pure_apply]

/-- The possible outcomes of a map: the images of the possible outcomes. -/
@[simp, grind =] theorem isOutcome_map_iff {c : SPComp α} {f : α → β} {b : β} :
    IsOutcome (SPComp.map f c) b ↔ ∃ a, IsOutcome c a ∧ f a = b := by
  refine ⟨fun h => ?_, fun ⟨a, ha, hb⟩ => hb ▸ isOutcome_map f ha⟩
  obtain ⟨a, ha, hb⟩ := isOutcome_bind h
  exact ⟨a, ha, isOutcome_pure hb⟩

/-- A possible outcome of a map is the image of a possible outcome. -/
@[deprecated isOutcome_map_iff +typeChanged (since := "2026-11-04")]
theorem exists_of_isOutcome_map {c : SPComp α} {h : α → β} {b : β}
    (hb : IsOutcome (SPComp.map h c) b) : ∃ a, IsOutcome c a ∧ h a = b :=
  isOutcome_map_iff.mp hb

/-- The possible outcomes of a bind with a point-mass continuation. -/
@[simp] theorem isOutcome_bind_pure_iff {c : SPComp α} {f : α → β} {b : β} :
    IsOutcome (SPComp.bind c fun a => SPComp.pure (f a)) b ↔ ∃ a, IsOutcome c a ∧ f a = b :=
  isOutcome_map_iff

/-- **The possible outcomes of a bind with a pure head**: the possible outcomes of the
continuation at the possible outcomes of the head. A pure head returns each of its values from
every heap, so the continuation runs from every heap. -/
theorem isOutcome_bind_iff_of_isPure {c : SPComp α} {f : α → SPComp β} {b : β}
    (hc : SPComp.IsPure c) :
    IsOutcome (SPComp.bind c f) b ↔ ∃ a, IsOutcome c a ∧ IsOutcome (f a) b := by
  refine ⟨isOutcome_bind, fun ⟨a, ⟨h₀, h₀', ha⟩, ⟨h₁, h₁', hb⟩⟩ => ⟨h₁, h₁', ?_⟩⟩
  obtain ⟨d, hd⟩ := hc
  have hne : ∀ {γ δ : Type} {e : SDistr γ} {g : γ → SDistr δ} {x : γ} {y : δ},
      e (some x) ≠ 0 → g x (some y) ≠ 0 → (e.bind g) (some y) ≠ 0 := by
    intro γ δ e g x y hx hy
    unfold SDistr.bind
    rw [PMF.bind_apply, ne_eq, tsum_eq_zero_iff]
    push Not
    exact ⟨some x, mul_ne_zero hx hy⟩
  rw [hd] at ha
  obtain ⟨a', hda, hp⟩ := SDistr.bind_support_witness ha
  obtain ⟨rfl, -⟩ := Prod.mk.inj ((SDistr.mem_support_pure_iff _ _).mp hp)
  have hc₁ : c h₁ (some (a', h₁)) ≠ 0 := by
    rw [hd]
    exact hne hda ((SDistr.mem_support_pure_iff _ _).mpr rfl)
  exact hne (g := fun p : α × Heap => f p.1 p.2) hc₁ hb

/-- The possible outcomes of a bind with a uniform draw: the possible outcomes of the
continuation at any value. -/
theorem isOutcome_bind_sample_iff {γ : Type} [Fintype γ] [Nonempty γ] {f : γ → SPComp β}
    {b : β} : IsOutcome (SPComp.bind (SPComp.sample γ) f) b ↔ ∃ a, IsOutcome (f a) b := by
  rw [isOutcome_bind_iff_of_isPure (SPComp.sample_isPure γ)]
  refine ⟨fun ⟨a, _, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, ⟨Heap.empty, Heap.empty, ?_⟩, h⟩⟩
  simp only [SPComp.sample, SDistr.uniform]
  unfold SDistr.bind
  rw [PMF.bind_apply, ne_eq, tsum_eq_zero_iff]
  push Not
  refine ⟨some a, mul_ne_zero ?_ ((SDistr.mem_support_pure_iff _ _).mpr rfl)⟩
  simp [PMF.map_apply]

/-- A property of every possible outcome of a point mass is a property of its value. -/
theorem forall_isOutcome_pure {P : α → Prop} {a : α} :
    (∀ b, IsOutcome (SPComp.pure a) b → P b) ↔ P a := by
  simp

/-- A property of every possible outcome of a map is a property of the image of every possible
outcome. -/
theorem forall_isOutcome_map {P : β → Prop} {c : SPComp α} {f : α → β} :
    (∀ b, IsOutcome (SPComp.map f c) b → P b) ↔ ∀ a, IsOutcome c a → P (f a) := by
  simp

/-- A property of the possible outcomes of every continuation is a property of the possible
outcomes of the bind. The converse fails: a continuation may run from a heap the head never
reaches. -/
theorem forall_isOutcome_bind_of_forall {P : β → Prop} {c : SPComp α} {f : α → SPComp β}
    (h : ∀ a, IsOutcome c a → ∀ b, IsOutcome (f a) b → P b) :
    ∀ b, IsOutcome (SPComp.bind c f) b → P b := fun _ hb => by
  obtain ⟨a, ha, hab⟩ := isOutcome_bind hb
  exact h a ha _ hab

@[deprecated (since := "2026-11-04")] alias forall_isOutcome_bind := forall_isOutcome_bind_of_forall

end Outcome

/-! ## Distance-zero realization from state maps -/

section StepMap

variable {τ υ ζ E O : Type}

/-- The state `x` with its proof of `Inv` if `Inv x` holds, and `d` otherwise. -/
noncomputable def liftInv (Inv : τ → Prop) (d : {t // Inv t}) (x : τ) :
    {t // Inv t} := by
  classical exact if h : Inv x then ⟨x, h⟩ else d

/-- The system `R` on the states satisfying `Inv`: each new state that fails `Inv` is replaced by
the initial state. -/
noncomputable def restrictInv (R : Sys τ E O) (Inv : τ → Prop) (h : Inv R.init) :
    Sys {t // Inv t} E O where
  init := ⟨R.init, h⟩
  step t e := SPComp.map (fun p => (liftInv Inv ⟨R.init, h⟩ p.1, p.2)) (R.step t.1 e)

/-- Two systems related by a state map `f` realize one another at distance `0` when `f` sends
the initial state to the initial state and commutes with single steps from the states satisfying
an invariant `Inv`, which holds initially and at every state a step from a state satisfying it
reaches. -/
theorem realizes_zero_of_stepMap_on (R : Sys τ E O) (I : Sys υ E O) (Inv : τ → Prop)
    (f : τ → υ) (hInv : Inv R.init) (hinit : f R.init = I.init)
    (hpres : ∀ t e, Inv t → ∃ (α : Type) (c : SPComp α) (g : α → τ × O),
      R.step t e = SPComp.bind c (fun a => SPComp.pure (g a)) ∧ ∀ a, Inv (g a).1)
    (hstep : ∀ t e, Inv t → SPComp.map (fun p => (f p.1, p.2)) (R.step t e) = I.step (f t) e) :
    Realizes R I (fun _ _ => 0) := by
  have hnorm : ∀ (t : {t // Inv t}) e,
      SPComp.map (fun p => ((liftInv Inv ⟨R.init, hInv⟩ p.1).1, p.2)) (R.step t.1 e) =
        R.step t.1 e := by
    intro t e
    obtain ⟨α, c, g, hc, hg⟩ := hpres t.1 e t.2
    rw [hc]
    simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind, liftInv, dite_eq_left (hg _)]
  have h₁ : Realizes (restrictInv R Inv hInv) R (fun _ _ => 0) :=
    realizes_zero_of_stepMap _ _ Subtype.val rfl fun t e => by
      have h := hnorm t e
      simp only [restrictInv, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind] at h ⊢
      exact h
  have h₂ : Realizes (restrictInv R Inv hInv) I (fun _ _ => 0) :=
    realizes_zero_of_stepMap _ _ (fun t : {t // Inv t} => f t.1) hinit fun t e => by
      rw [← hstep t.1 e t.2]
      conv => rhs; rw [← hnorm t e]
      simp only [restrictInv, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
  exact fun ζ => ((h₁ ζ).symm.triangle (h₂ ζ)).mono fun _ => by simp

end StepMap

/-! ## Distance-zero realization from equal steps -/

/-- Two systems with the same state, the same initial state and the same steps realize one
another at distance `0`. -/
theorem realizes_zero_of_step_eq {τ E O : Type} (R I : Sys τ E O) (hinit : R.init = I.init)
    (hstep : ∀ t e, R.step t e = I.step t e) :
    Realizes R I (fun _ _ => 0) ∧ Realizes I R (fun _ _ => 0) :=
  ⟨realizes_zero_of_stepMap R I _root_.id hinit fun t e => by
      simp [hstep, SPComp.map, SPComp.bind_pure],
    realizes_zero_of_stepMap I R _root_.id hinit.symm fun t e => by
      simp [hstep, SPComp.map, SPComp.bind_pure]⟩

end CatCrypt.Crypto.UCTransparent
