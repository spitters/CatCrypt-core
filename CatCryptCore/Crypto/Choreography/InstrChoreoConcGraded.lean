/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.InstrChoreoConcInst
public import CatCryptCore.Crypto.Bridges.XDijkstra.XRelQ0ITreeN
public import CatCryptCore.XDijkstra.Rel.RelationalGraded

/-!
# A graded step relation over a monad with a graded relational lifting

A step relation at grade `ε` between two reactive systems over a monad `T` with a graded
relational lifting (`RelQ0Lift`) gives views related at grade `n * ε` after `n` activations.
The exact step relation `StepRelH` is the case `ε = 0`. At `SPComp` the relation of the views
gives realization at `rounds * ε`.

## Main definitions

* `RelQ0LiftRefl`: the lifting at grade `0` relates every computation to itself along
  equality.
* `StepRelG`: a step relation at grade `ε`.
* `EnvH.Diag`: the diagonal law at the computations of one environment.
* `ObsWithin`: every environment has views of the two systems related at a grade that depends
  on the number of activations.

## Main results

* `stepRelG_of_stepRelH`: an exact step relation is a step relation at grade `0`.
* `viewH_liftR_of_stepRelG_of_diag`: a step relation at grade `ε` gives views related at grade
  `n * ε` for every environment whose computations have the diagonal law.
* `viewH_liftR_of_stepRelG`, `obsWithin_of_stepRelG`: the same for every environment, under
  the diagonal law of the lifting.
* `realizes_of_stepRelG`: at `SPComp` a step relation at grade `ε` gives
  `UCTransparent.Realizes` at `rounds * ε`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Instr.Conc

open CatCrypt CatCrypt.Core CatCrypt.Crypto CatCrypt.Prob CatCrypt.Relational
open CatCrypt.Crypto.VCVioBridge.XDijkstra (RelQ0MonadCompat)
open scoped ENNReal

/-- The diagonal law of a graded relational lifting: at grade `0` every computation is related
to itself along equality. -/
class RelQ0LiftRefl (T : Type → Type) [RelQ0Lift T] : Prop where
  /-- The diagonal coupling. -/
  liftR_refl : ∀ {α : Type} (m : T α), RelQ0Lift.liftR 0 Eq m m

variable {T : Type → Type} [Monad T] [RelQ0Lift T] [RelQ0MonadCompat T] {τ υ ζ E O : Type}

/-- The bind rule of the lifting at the monad operations of `T`. -/
theorem liftR_bind_m {α β α' β' : Type} {ε δ : ℝ≥0∞} {R : α → β → Prop} {S : α' → β' → Prop}
    {m₁ : T α} {m₂ : T β} {k₁ : α → T α'} {k₂ : β → T β'}
    (h : RelQ0Lift.liftR ε R m₁ m₂) (hk : ∀ a b, R a b → RelQ0Lift.liftR δ S (k₁ a) (k₂ b)) :
    RelQ0Lift.liftR (ε + δ) S (m₁ >>= k₁) (m₂ >>= k₂) := by
  rw [RelQ0MonadCompat.bind_eq, RelQ0MonadCompat.bind_eq]
  exact RelQ0Lift.liftR_bind h hk

/-- The pure rule of the lifting at the monad operations of `T`. -/
theorem liftR_pure_m {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    RelQ0Lift.liftR 0 R (pure a : T α) (pure b : T β) := by
  rw [RelQ0MonadCompat.pure_eq, RelQ0MonadCompat.pure_eq]
  exact RelQ0Lift.liftR_pure h

/-- A step relation at grade `ε`: from related states the two steps are related at grade `ε`
along equal outputs and related states. -/
def StepRelG (ε : ℝ≥0∞) (X : SysH T τ E O) (Y : SysH T υ E O) (rel : τ → υ → Prop) : Prop :=
  ∀ t u e, rel t u →
    RelQ0Lift.liftR ε (fun (a : O × τ) (b : O × υ) => a.1 = b.1 ∧ rel a.2 b.2)
      ((X.step e).run t) ((Y.step e).run u)

/-- Observational closeness: every environment over `T` has views of the two systems related
at grade `δ n` after `n` activations. -/
def ObsWithin (δ : ℕ → ℝ≥0∞) (X : SysH T τ E O) (Y : SysH T υ E O) : Prop :=
  ∀ (ζ : Type) (Z : EnvH T ζ E O) (n : ℕ) (z : ζ),
    RelQ0Lift.liftR (δ n) Eq (viewH X Z n z X.init) (viewH Y Z n z Y.init)

/-- The diagonal law at the computations of an environment: each choice of an event and each
observation is related to itself at grade `0` along equality. -/
def EnvH.Diag (Z : EnvH T ζ E O) : Prop :=
  (∀ z, RelQ0Lift.liftR 0 Eq (Z.next z) (Z.next z)) ∧
    ∀ z o, RelQ0Lift.liftR 0 Eq (Z.obs z o) (Z.obs z o)

/-- Views of an environment with the diagonal law from related states are related at grade
`n * ε` along equality. The diagonal law is used at the computations of the environment
only. -/
theorem viewH_liftR_of_stepRelG_of_diag {ε : ℝ≥0∞} {X : SysH T τ E O} {Y : SysH T υ E O}
    {rel : τ → υ → Prop} (h : StepRelG ε X Y rel) (Z : EnvH T ζ E O) (hZ : Z.Diag) :
    ∀ (n : ℕ) z t u, rel t u →
      RelQ0Lift.liftR (n * ε) Eq (viewH X Z n z t) (viewH Y Z n z u) := by
  intro n
  induction n with
  | zero =>
    intro z t u _
    simpa [viewH] using liftR_pure_m (T := T) (R := Eq) (rfl : z = z)
  | succ n ih =>
    intro z t u hr
    simp only [viewH]
    have key := liftR_bind_m (δ := ε + (0 + n * ε)) (S := Eq) (hZ.1 z)
      (k₁ := fun a => (X.step a.2).run t >>= fun b =>
        Z.obs a.1 b.1 >>= fun z' => viewH X Z n z' b.2)
      (k₂ := fun a => (Y.step a.2).run u >>= fun b =>
        Z.obs a.1 b.1 >>= fun z' => viewH Y Z n z' b.2)
      (fun a b hab => by
        subst hab
        refine liftR_bind_m (h t u a.2 hr) fun p q hpq => ?_
        rw [hpq.1]
        exact liftR_bind_m (hZ.2 _ _) fun z1 z2 hz => by
          subst hz
          exact ih _ _ _ hpq.2)
    refine RelQ0Lift.liftR_mono_eps (le_of_eq ?_) key
    push_cast
    ring

variable [RelQ0LiftRefl T]

omit [Monad T] [RelQ0MonadCompat T] in
/-- Under the diagonal law of the lifting every environment has the diagonal law. -/
theorem EnvH.diag_of_refl (Z : EnvH T ζ E O) : Z.Diag :=
  ⟨fun _ => RelQ0LiftRefl.liftR_refl _, fun _ _ => RelQ0LiftRefl.liftR_refl _⟩

/-- An exact step relation is a step relation at grade `0`. -/
theorem stepRelG_of_stepRelH {X : SysH T τ E O} {Y : SysH T υ E O} {rel : τ → υ → Prop}
    (h : StepRelH X Y rel) : StepRelG 0 X Y rel := by
  intro t u e hr
  obtain ⟨ι, m, o, t', u', h1, h2, h3⟩ := h t u e hr
  rw [h1, h2]
  have key := liftR_bind_m (δ := 0) (RelQ0LiftRefl.liftR_refl m)
    (S := fun (a : O × τ) (b : O × υ) => a.1 = b.1 ∧ rel a.2 b.2)
    (k₁ := fun i => pure (o i, t' i)) (k₂ := fun i => pure (o i, u' i))
    (fun a b hab => by subst hab; exact liftR_pure_m ⟨rfl, h3 a⟩)
  simpa using key

/-- Views from related states are related at grade `n * ε` along equality. -/
theorem viewH_liftR_of_stepRelG {ε : ℝ≥0∞} {X : SysH T τ E O} {Y : SysH T υ E O}
    {rel : τ → υ → Prop} (h : StepRelG ε X Y rel) (Z : EnvH T ζ E O) :
    ∀ (n : ℕ) z t u, rel t u →
      RelQ0Lift.liftR (n * ε) Eq (viewH X Z n z t) (viewH Y Z n z u) :=
  viewH_liftR_of_stepRelG_of_diag h Z Z.diag_of_refl

/-- **A step relation at grade `ε` gives observational closeness at `n * ε`.** -/
theorem obsWithin_of_stepRelG {ε : ℝ≥0∞} {X : SysH T τ E O} {Y : SysH T υ E O}
    {rel : τ → υ → Prop} (h0 : rel X.init Y.init) (h : StepRelG ε X Y rel) :
    ObsWithin (fun n => n * ε) X Y :=
  fun _ Z n z => viewH_liftR_of_stepRelG h Z n z _ _ h0

/-! ## The instance at `SPComp` -/

/-- The monad structure of `SPComp` is the one of its coupling lifting. -/
instance : RelQ0MonadCompat SPComp where
  pure_eq _ := rfl
  bind_eq _ _ := rfl

/-- At `SPComp` every computation is coupled with itself at grade `0`, heap by heap. -/
instance : RelQ0LiftRefl SPComp where
  liftR_refl m := fun h =>
    liftRApprox_mono_rel (fun _ _ hpq => ⟨congrArg Prod.fst hpq, congrArg Prod.snd hpq⟩)
      (liftRApprox_of_liftR (liftR_refl (m h)))

/-- The generic statement at `SPComp`. -/
example {ε : ℝ≥0∞} {X : SysH SPComp τ E O} {Y : SysH SPComp υ E O} {rel : τ → υ → Prop}
    (h0 : rel X.init Y.init) (h : StepRelG ε X Y rel) : ObsWithin (fun n => n * ε) X Y :=
  obsWithin_of_stepRelG h0 h

/-- The environment over `SPComp` with the choices and observations of a strategy. -/
def envOfStrat (Z : UCTransparent.Strat ζ E O) : EnvH SPComp ζ E O := ⟨Z.next, Z.obs⟩

/-- The view of a run of `UCTransparent` against a system over `SPComp` is the view of the
environment of the strategy. -/
theorem map_fst_loop_eq_viewH (X : SysH SPComp τ E O) (bad : τ → Bool)
    (Z : UCTransparent.Strat ζ E O) :
    ∀ n z t b, SPComp.map Prod.fst (UCTransparent.loop X.toSys bad Z n (z, t, b)) =
      viewH X (envOfStrat Z) n z t := by
  intro n
  induction n with
  | zero => intro z t b; simp [UCTransparent.loop, SPComp.map, viewH]
  | succ n ih =>
    intro z t b
    simp only [UCTransparent.loop, SPComp.map, SPComp.bind_assoc, viewH] at ih ⊢
    change SPComp.bind (Z.next z) _ = SPComp.bind (Z.next z) _
    congr 1; funext a
    change SPComp.bind (SPComp.bind ((X.step a.2).run t) fun q => SPComp.pure q.swap) _ =
      SPComp.bind ((X.step a.2).run t) _
    simp only [SPComp.bind_assoc, SPComp.pure_bind]
    congr 1; funext p
    change SPComp.bind (Z.obs a.1 p.1) _ = SPComp.bind (Z.obs a.1 p.1) _
    congr 1; funext z'
    exact ih _ _ _

/-- **Realization at `rounds * ε` from a graded step relation at `SPComp`.** -/
theorem realizes_of_stepRelG {ε : ℝ≥0∞} {X : SysH SPComp τ E O} {Y : SysH SPComp υ E O}
    {rel : τ → υ → Prop} (h0 : rel X.init Y.init) (h : StepRelG ε X Y rel) :
    UCTransparent.Realizes X.toSys Y.toSys (fun _ Z => Z.input.rounds * ε) := by
  intro ζ Z
  have hv := viewH_liftR_of_stepRelG h (envOfStrat Z.input) Z.input.rounds Z.input.init _ _ h0
  have hX : UCTransparent.view X.toSys Z.input =
      viewH X (envOfStrat Z.input) Z.input.rounds Z.input.init X.init := by
    unfold UCTransparent.view UCTransparent.run
    exact map_fst_loop_eq_viewH X _ Z.input _ _ _ _
  have hY : UCTransparent.view Y.toSys Z.input =
      viewH Y (envOfStrat Z.input) Z.input.rounds Z.input.init Y.init := by
    unfold UCTransparent.view UCTransparent.run
    exact map_fst_loop_eq_viewH Y _ Z.input _ _ _ _
  unfold UCConcrete.Env.gap
  rw [hX, hY]
  exact absDiff_prTrue_le_of_liftRApprox
    (liftRApprox_mono_rel (by grind [eqPost]) (hv Z.heap)) Z.dist

end CatCrypt.Crypto.Choreography.Instr.Conc
