/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.StratLazy
public import CatCryptCore.Quantum.QRHLReactive
public import CatCryptCore.Quantum.QROM.StopPotential

/-!
# Lazy sampling against environments with memory

Two systems with the same interface: `R` draws a coin late, `N` draws it early. The
intertwiner `drawT μ f` from the states of `R` to the states of `N` draws a coin `ω` from
`μ` and moves the state `t` to `f ω t`; at a state of `R` that already holds its coin, `f`
does not depend on `ω` and the draw is discarded. Exact squares of the steps along `drawT`
give the step judgement `QStepSim` at potential `0`, and so equal views for every
environment with a quantum memory. A flag of `R` that is the flag of `N` along `f` has the
same mass in the stopped runs.

This is the exchange of a draw between two activations of a challenger, at a fixed function
of the oracle (`rndSys H` is an instance: its private register is `Unit`). It extends the
presample lemma `cloop_presample` of strategies without memory to environments with memory
(`qloopQ`) and to the flag of the stopped run (`qstopQ`).

## Main definitions

* `drawT` — the intertwiner that draws a coin and moves the state along `f`

## Main results

* `drawT_square_of_fixed` — the square of a step that commutes with `f ω` at each coin
* `qStepSim_drawT` — exact squares along `drawT` give `QStepSim` at potential `0`
* `qloopQ_intertwine`, `qstopQ_intertwine` — exact squares carry the joint runs, plain and
  stopped at a flag, along an intertwiner
* `qviewQ_eq_of_intertwine` — equal views against every environment with memory
* `qFlagQ_eq_of_intertwine`, `flagMass_eq_of_intertwine` — the flag and its mass carried along
  the intertwiner
* `qviewQ_drawT_eq`, `flagMass_drawT_eq` — the two instances at `drawT`
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Core CatCrypt.Prob
open CatCrypt.Quantum.ReactiveUC
open _root_.Quantum

noncomputable section

namespace CatCrypt.Quantum.QROM

/-! ## The drawing intertwiner -/

section Draw

variable {H : Type} [Fintype H] [DecidableEq H] {W : Type} [Fintype W] {τ γ E O : Type} {d : ℕ}

/-- The intertwiner that draws a coin `ω` from `μ` and moves the state `t` to `f ω t`, with
the private register unchanged. -/
def drawT (μ : W → ℝ≥0) (hμ : ∑ w, μ w = 1) (f : W → τ → γ) : QIntertwiner H H τ γ d where
  map t := (sampleLaw μ hμ).bind fun ω => SubInstrument.pure (f ω t)
  comm_env K _ α w t := by
    classical
    simp only [SubInstrument.frame_bind, sampleLaw_frame, SubInstrument.frame_pure,
      SubInstrument.bind_assoc, SubInstrument.pure_bind]
    exact (sampleLaw_bind_comm μ hμ _ _).symm
  total t := by
    simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind]
    exact sampleLaw_bind_const μ hμ _

/-- Unfolding lemma of `drawT`: the map at `t` draws `ω` and returns `f ω t`. -/
@[simp, grind =]
theorem drawT_map (μ : W → ℝ≥0) (hμ : ∑ w, μ w = 1) (f : W → τ → γ) (t : τ) :
    ((drawT μ hμ f).map t : SubInstrument (Fin d × H) (Fin d × H) γ) =
      (sampleLaw μ hμ).bind fun ω => SubInstrument.pure (f ω t) :=
  rfl

/-- **A step that keeps the coin.** If the step of `R` at `t` and `e`, carried by `f ω`, is
the step of `N` at `f ω t` for every coin `ω`, the square along `drawT` holds at `t` and
`e`. -/
theorem drawT_square_of_fixed {R : QSys H τ E O d} {N : QSys H γ E O d} (μ : W → ℝ≥0)
    (hμ : ∑ w, μ w = 1) (f : W → τ → γ) (t : τ) (e : E)
    (h : ∀ ω, (R.step t e).bind (fun p => SubInstrument.pure (f ω p.1, p.2)) =
      N.step (f ω t) e) :
    ((R.step t e).bind fun p => ((drawT μ hμ f).map p.1).bind fun u =>
        SubInstrument.pure (u, p.2)) =
      ((drawT μ hμ f).map t).bind fun u => N.step u e := by
  simp only [drawT, SubInstrument.bind_assoc, SubInstrument.pure_bind]
  refine (sampleLaw_bind_comm μ hμ (R.step t e) fun ω p =>
    SubInstrument.pure (f ω p.1, p.2)).symm.trans ?_
  exact congrArg _ (funext h)

/-- **The exchange as a step judgement.** If the initial states correspond along `f` at
every coin and the steps form exact squares along `drawT`, then `R` is simulated by `N`
along `drawT` at potential `0`. -/
theorem qStepSim_drawT {R : QSys H τ E O d} {N : QSys H γ E O d} (μ : W → ℝ≥0)
    (hμ : ∑ w, μ w = 1) (f : W → τ → γ) (hinit : ∀ ω, f ω R.init = N.init)
    (hreg : R.initReg = N.initReg)
    (hstep : ∀ t e, ((R.step t e).bind fun p => ((drawT μ hμ f).map p.1).bind fun u =>
        SubInstrument.pure (u, p.2)) = ((drawT μ hμ f).map t).bind fun u => N.step u e) :
    QStepSim R N (drawT μ hμ f) (fun _ => Set.univ) fun _ => 0 :=
  QStepSim.of_eq (by simp only [drawT, hinit, sampleLaw_bind_const, hreg]) hstep

end Draw

/-! ## Exact squares along an intertwiner -/

section Intertwine

variable {H C K : Type} [Fintype H] [DecidableEq H] [Fintype C] [DecidableEq C] [Fintype K]
  [DecidableEq K] {τ γ ζ E O : Type} {d : ℕ}

omit [DecidableEq K] in
/-- **Joint runs along an intertwiner.** If the steps of `R` and `N` form exact squares along
`T`, the joint run of an environment with memory against `R` followed by `T` is `T`
followed by the joint run against `N`. -/
theorem qloopQ_intertwine (T : QIntertwiner H C τ γ d) {R : QSys H τ E O d}
    {N : QSys C γ E O d}
    (hstep : ∀ t e, ((R.step t e).bind fun p => (T.map p.1).bind fun u =>
      SubInstrument.pure (u, p.2)) = (T.map t).bind fun u => N.step u e)
    (Z : QStratQ K ζ E O d) : ∀ (n : ℕ) (c : ζ × τ),
      (qloopQ R Z n c).bind (fun c' => ((T.map c'.2).frame K).bind fun u =>
        SubInstrument.pure (c'.1, u)) =
      ((T.map c.2).frame K).bind fun u => qloopQ N Z n (c.1, u) := by
  intro n
  induction n with
  | zero =>
    intro c
    simp only [qloopQ, SubInstrument.pure_bind]
  | succ n ih =>
    rintro ⟨z, t⟩
    have hs : ∀ a : ζ × E, (((R.step t a.2).frame K).bind fun p =>
        (envPlace H (Z.obs a.1 p.2)).bind fun z' =>
          (qloopQ R Z n (z', p.1)).bind fun c' => ((T.map c'.2).frame K).bind fun u =>
            SubInstrument.pure (c'.1, u)) =
        ((T.map t).frame K).bind fun u => ((N.step u a.2).frame K).bind fun p =>
          (envPlace C (Z.obs a.1 p.2)).bind fun z' => qloopQ N Z n (z', p.1) := by
      intro a
      have hf := congrArg (fun X => (X.frame K).bind fun q =>
        (envPlace C (Z.obs a.1 q.2)).bind fun z' => qloopQ N Z n (z', q.1)) (hstep t a.2)
      simp only [SubInstrument.frame_bind, SubInstrument.frame_pure, SubInstrument.bind_assoc,
        SubInstrument.pure_bind] at hf
      simp only [ih, T.comm_env_bind]
      exact hf
    simp only [qloopQ, SubInstrument.bind_assoc, hs]
    rw [T.comm_env_bind]

/-- **Views along an intertwiner.** If the initial states correspond along `T` and the steps
form exact squares, the views of every environment with memory against `R` and `N` are
equal. -/
theorem qviewQ_eq_of_intertwine (T : QIntertwiner H C τ γ d) {R : QSys H τ E O d}
    {N : QSys C γ E O d}
    (hinit : (appendBasis R.initReg : SubInstrument (Fin d) (Fin d × H) Unit).bind
      (fun _ => T.map R.init) = (appendBasis N.initReg).bind fun _ => SubInstrument.pure N.init)
    (hstep : ∀ t e, ((R.step t e).bind fun p => (T.map p.1).bind fun u =>
      SubInstrument.pure (u, p.2)) = (T.map t).bind fun u => N.step u e)
    (Z : QStratQ K ζ E O d) : qviewQ R Z = qviewQ N Z := by
  have hR : qviewQ R Z = (appendBasis R.initReg).bind fun _ =>
      (appendBasis Z.initReg).bind fun _ =>
        ((qloopQ R Z Z.rounds (Z.init, R.init)).bind fun c =>
          ((T.map c.2).frame K).bind fun u => SubInstrument.pure (c.1, u)).bind fun c =>
            discardRight.bind fun _ => discardRight.bind fun _ => SubInstrument.pure c.1 := by
    simp only [qviewQ, SubInstrument.bind_assoc, SubInstrument.pure_bind,
      frame_bind_discardRight, T.total_bind]
  have hN : qviewQ N Z = (appendBasis R.initReg).bind fun _ =>
      (appendBasis Z.initReg).bind fun _ =>
        (((T.map R.init).frame K).bind fun u => qloopQ N Z Z.rounds (Z.init, u)).bind fun c =>
            discardRight.bind fun _ => discardRight.bind fun _ => SubInstrument.pure c.1 := by
    have hi := congrArg (fun X => SubInstrument.bind X fun u =>
      (appendBasis Z.initReg).bind fun _ =>
        (qloopQ N Z Z.rounds (Z.init, u)).bind fun c =>
          (discardRight : SubInstrument ((Fin d × C) × K) (Fin d × C) K).bind fun _ =>
            (discardRight : SubInstrument (Fin d × C) (Fin d) C).bind fun _ =>
              SubInstrument.pure c.1) hinit
    simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind] at hi
    simp only [qviewQ, SubInstrument.bind_assoc, appendBasis_bind_frame_comm]
    exact hi.symm
  rw [hR, hN, qloopQ_intertwine T hstep Z]

omit [DecidableEq H] [DecidableEq K] in
/-- Unfolding lemma of `qstopQ` at one activation: the environment chooses an event, the
system steps, and the run stops at a flagged state or the environment observes the output and
continues. -/
theorem qstopQ_succ (S : QSys H τ E O d) (bad : τ → Bool) (Z : QStratQ K ζ E O d) (n : ℕ)
    (z : ζ) (t : τ) :
    qstopQ S bad Z (n + 1) (z, t) = (envPlace H (Z.next z)).bind fun a =>
      ((S.step t a.2).frame K).bind fun p =>
        if bad p.1 then SubInstrument.pure (a.1, p.1) else
          (envPlace H (Z.obs a.1 p.2)).bind fun z' => qstopQ S bad Z n (z', p.1) :=
  rfl

omit [DecidableEq K] in
/-- **Stopped runs along an intertwiner.** If the steps form exact squares along `T` and the
flag `badN` at the outcomes of `T` at `t` is the flag `badR t`, the joint run against `R`
stopped at `badR`, followed by `T` and the flag, is `T` followed by the joint run against
`N` stopped at `badN` and its flag. -/
theorem qstopQ_intertwine (T : QIntertwiner H C τ γ d) {R : QSys H τ E O d}
    {N : QSys C γ E O d} (badR : τ → Bool) (badN : γ → Bool)
    (hstep : ∀ t e, ((R.step t e).bind fun p => (T.map p.1).bind fun u =>
      SubInstrument.pure (u, p.2)) = (T.map t).bind fun u => N.step u e)
    (hbad : ∀ t {β : Type} (k : γ → Bool → SubInstrument ((Fin d × C) × K) ((Fin d × C) × K) β),
      ((T.map t).frame K).bind (fun u => k u (badN u)) =
        ((T.map t).frame K).bind fun u => k u (badR t))
    (Z : QStratQ K ζ E O d) : ∀ (n : ℕ) (c : ζ × τ),
      (qstopQ R badR Z n c).bind (fun c' => ((T.map c'.2).frame K).bind fun u =>
        SubInstrument.pure ((c'.1, u), badR c'.2)) =
      ((T.map c.2).frame K).bind fun u => (qstopQ N badN Z n (c.1, u)).bind fun c' =>
        SubInstrument.pure (c', badN c'.2) := by
  intro n
  induction n with
  | zero =>
    intro c
    simp only [qstopQ, gstop, SubInstrument.pure_bind]
    exact (hbad c.2 fun u b => SubInstrument.pure ((c.1, u), b)).symm
  | succ n ih =>
    rintro ⟨z, t⟩
    have hs : ∀ a : ζ × E, (((R.step t a.2).frame K).bind fun p =>
        (if badR p.1 then SubInstrument.pure (a.1, p.1) else
          (envPlace H (Z.obs a.1 p.2)).bind fun z' => qstopQ R badR Z n (z', p.1)).bind
          fun c' => ((T.map c'.2).frame K).bind fun u =>
            SubInstrument.pure ((c'.1, u), badR c'.2)) =
        ((T.map t).frame K).bind fun u => ((N.step u a.2).frame K).bind fun q =>
          (if badN q.1 then SubInstrument.pure (a.1, q.1) else
            (envPlace C (Z.obs a.1 q.2)).bind fun z' => qstopQ N badN Z n (z', q.1)).bind
            fun c' => SubInstrument.pure (c', badN c'.2) := by
      intro a
      have hp : ∀ p : τ × O,
          ((if badR p.1 then SubInstrument.pure (a.1, p.1) else
            (envPlace H (Z.obs a.1 p.2)).bind fun z' => qstopQ R badR Z n (z', p.1)).bind
            fun c' => ((T.map c'.2).frame K).bind fun u =>
              SubInstrument.pure ((c'.1, u), badR c'.2)) =
          ((T.map p.1).frame K).bind fun u =>
            if badN u then SubInstrument.pure ((a.1, u), true) else
              (envPlace C (Z.obs a.1 p.2)).bind fun z' =>
                (qstopQ N badN Z n (z', u)).bind fun c' => SubInstrument.pure (c', badN c'.2) := by
        intro p
        have h1 := hbad p.1 fun u b =>
          if b then SubInstrument.pure ((a.1, u), true) else
            (envPlace C (Z.obs a.1 p.2)).bind fun z' =>
              (qstopQ N badN Z n (z', u)).bind fun c' => SubInstrument.pure (c', badN c'.2)
        cases hb : badR p.1
        · simp only [hb, Bool.false_eq_true, ite_false, SubInstrument.bind_assoc, ih,
            T.comm_env_bind] at h1 ⊢
          exact h1.symm
        · simp only [hb, ite_true, SubInstrument.pure_bind] at h1 ⊢
          exact h1.symm
      have hf := congrArg (fun X => (X.frame K).bind fun q =>
        if badN q.1 then SubInstrument.pure ((a.1, q.1), true) else
          (envPlace C (Z.obs a.1 q.2)).bind fun z' =>
            (qstopQ N badN Z n (z', q.1)).bind fun c' => SubInstrument.pure (c', badN c'.2))
        (hstep t a.2)
      simp only [SubInstrument.frame_bind, SubInstrument.frame_pure, SubInstrument.bind_assoc,
        SubInstrument.pure_bind] at hf
      simp only [hp]
      rw [hf]
      refine congrArg _ (funext fun u => congrArg _ (funext fun q => ?_))
      cases h : badN q.1 <;> simp [h, SubInstrument.bind_assoc]
    simp only [qstopQ_succ, SubInstrument.bind_assoc, hs]
    rw [T.comm_env_bind]

/-- **Flags along an intertwiner.** Under the hypotheses of `qviewQ_eq_of_intertwine` and a
flag carried by `T`, the flags at the end of the stopped runs against `R` and `N` are
equal. -/
theorem qFlagQ_eq_of_intertwine (T : QIntertwiner H C τ γ d) {R : QSys H τ E O d}
    {N : QSys C γ E O d} (badR : τ → Bool) (badN : γ → Bool)
    (hinit : (appendBasis R.initReg : SubInstrument (Fin d) (Fin d × H) Unit).bind
      (fun _ => T.map R.init) = (appendBasis N.initReg).bind fun _ => SubInstrument.pure N.init)
    (hstep : ∀ t e, ((R.step t e).bind fun p => (T.map p.1).bind fun u =>
      SubInstrument.pure (u, p.2)) = (T.map t).bind fun u => N.step u e)
    (hbad : ∀ t {β : Type} (k : γ → Bool → SubInstrument ((Fin d × C) × K) ((Fin d × C) × K) β),
      ((T.map t).frame K).bind (fun u => k u (badN u)) =
        ((T.map t).frame K).bind fun u => k u (badR t))
    (Z : QStratQ K ζ E O d) : qFlagQ R badR Z = qFlagQ N badN Z := by
  have hR : qFlagQ R badR Z = (appendBasis R.initReg).bind fun _ =>
      (appendBasis Z.initReg).bind fun _ =>
        ((qstopQ R badR Z Z.rounds (Z.init, R.init)).bind fun c =>
          ((T.map c.2).frame K).bind fun u => SubInstrument.pure ((c.1, u), badR c.2)).bind
          fun c => discardRight.bind fun _ => discardRight.bind fun _ =>
            SubInstrument.pure c.2 := by
    simp only [qFlagQ, SubInstrument.bind_assoc, SubInstrument.pure_bind,
      frame_bind_discardRight, T.total_bind]
  have hN : qFlagQ N badN Z = (appendBasis R.initReg).bind fun _ =>
      (appendBasis Z.initReg).bind fun _ =>
        (((T.map R.init).frame K).bind fun u =>
          (qstopQ N badN Z Z.rounds (Z.init, u)).bind fun c =>
            SubInstrument.pure (c, badN c.2)).bind fun c =>
            discardRight.bind fun _ => discardRight.bind fun _ => SubInstrument.pure c.2 := by
    have hi := congrArg (fun X => SubInstrument.bind X fun u =>
      (appendBasis Z.initReg).bind fun _ =>
        (qstopQ N badN Z Z.rounds (Z.init, u)).bind fun c =>
          (discardRight : SubInstrument ((Fin d × C) × K) (Fin d × C) K).bind fun _ =>
            (discardRight : SubInstrument (Fin d × C) (Fin d) C).bind fun _ =>
              SubInstrument.pure (badN c.2)) hinit
    simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind] at hi
    simp only [qFlagQ, SubInstrument.bind_assoc, SubInstrument.pure_bind,
      appendBasis_bind_frame_comm]
    exact hi.symm
  rw [hR, hN, qstopQ_intertwine T badR badN hstep hbad Z]

/-- **Flag mass along an intertwiner.** The flag mass of the stopped run is carried along an
intertwiner with exact squares. -/
theorem flagMass_eq_of_intertwine (T : QIntertwiner H C τ γ d) {R : QSys H τ E O d}
    {N : QSys C γ E O d} (badR : τ → Bool) (badN : γ → Bool)
    (hinit : (appendBasis R.initReg : SubInstrument (Fin d) (Fin d × H) Unit).bind
      (fun _ => T.map R.init) = (appendBasis N.initReg).bind fun _ => SubInstrument.pure N.init)
    (hstep : ∀ t e, ((R.step t e).bind fun p => (T.map p.1).bind fun u =>
      SubInstrument.pure (u, p.2)) = (T.map t).bind fun u => N.step u e)
    (hbad : ∀ t {β : Type} (k : γ → Bool → SubInstrument ((Fin d × C) × K) ((Fin d × C) × K) β),
      ((T.map t).frame K).bind (fun u => k u (badN u)) =
        ((T.map t).frame K).bind fun u => k u (badR t))
    (Z : QStratQ K ζ E O d) : flagMass (qFlagQ R badR Z) = flagMass (qFlagQ N badN Z) := by
  rw [qFlagQ_eq_of_intertwine T badR badN hinit hstep hbad Z]

end Intertwine

/-! ## The exchange of a draw -/

section Exchange

variable {H K W : Type} [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K] [Fintype W]
  {τ γ ζ E O : Type} {d : ℕ}

omit [DecidableEq K] in
/-- A flag of `N` that is the flag of `R` along `f` at every coin is carried by `drawT`. -/
theorem drawT_bad (μ : W → ℝ≥0) (hμ : ∑ w, μ w = 1) (f : W → τ → γ) (badR : τ → Bool)
    (badN : γ → Bool) (hf : ∀ ω t, badN (f ω t) = badR t) (t : τ) {β : Type}
    (k : γ → Bool → SubInstrument ((Fin d × H) × K) ((Fin d × H) × K) β) :
    ((((drawT μ hμ f).map t : SubInstrument (Fin d × H) (Fin d × H) γ).frame K).bind
      fun u => k u (badN u)) =
      (((drawT μ hμ f).map t : SubInstrument (Fin d × H) (Fin d × H) γ).frame K).bind
        fun u => k u (badR t) := by
  simp only [drawT, SubInstrument.frame_bind, SubInstrument.frame_pure, SubInstrument.bind_assoc,
    SubInstrument.pure_bind, hf]

/-- **Lazy sampling, views.** A system `R` that draws a coin late and a system `N` that draws
it early, with initial states corresponding along `f` and exact squares along `drawT`, have
equal views for every environment with memory. -/
theorem qviewQ_drawT_eq {R : QSys H τ E O d} {N : QSys H γ E O d} (μ : W → ℝ≥0)
    (hμ : ∑ w, μ w = 1) (f : W → τ → γ) (hinit : ∀ ω, f ω R.init = N.init)
    (hreg : R.initReg = N.initReg)
    (hstep : ∀ t e, ((R.step t e).bind fun p => ((drawT μ hμ f).map p.1).bind fun u =>
        SubInstrument.pure (u, p.2)) = ((drawT μ hμ f).map t).bind fun u => N.step u e)
    (Z : QStratQ K ζ E O d) : qviewQ R Z = qviewQ N Z :=
  qviewQ_eq_of_intertwine (drawT μ hμ f) (qStepSim_drawT μ hμ f hinit hreg hstep).init hstep Z

/-- **Lazy sampling, flag mass.** Under the hypotheses of `qviewQ_drawT_eq`, a flag of `N`
that is the flag of `R` along `f` at every coin has the same mass in the stopped runs of
every environment with memory. -/
theorem flagMass_drawT_eq {R : QSys H τ E O d} {N : QSys H γ E O d} (μ : W → ℝ≥0)
    (hμ : ∑ w, μ w = 1) (f : W → τ → γ) (hinit : ∀ ω, f ω R.init = N.init)
    (hreg : R.initReg = N.initReg)
    (hstep : ∀ t e, ((R.step t e).bind fun p => ((drawT μ hμ f).map p.1).bind fun u =>
        SubInstrument.pure (u, p.2)) = ((drawT μ hμ f).map t).bind fun u => N.step u e)
    (badR : τ → Bool) (badN : γ → Bool) (hf : ∀ ω t, badN (f ω t) = badR t)
    (Z : QStratQ K ζ E O d) : flagMass (qFlagQ R badR Z) = flagMass (qFlagQ N badN Z) :=
  flagMass_eq_of_intertwine (drawT μ hμ f) badR badN
    (qStepSim_drawT μ hμ f hinit hreg hstep).init hstep
    (fun t _ k => drawT_bad μ hμ f badR badN hf t k) Z

end Exchange

end CatCrypt.Quantum.QROM
