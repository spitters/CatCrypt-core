/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QRHLReactive
public import CatCryptCore.Quantum.QRealizesInvariant
public import CatCryptCore.Quantum.QRealizesMem
public import CatCryptCore.Quantum.QSysIndep
public import CatCryptCore.Quantum.QROM.LazyExchangeMem

/-!
# Exact squares under a fuel predicate, and views as averages over drawn coins

The joint run of an environment with memory against a system `Rs` and against a system `Ns`
agree when their steps form exact squares along an intertwiner at the states that carry fuel
for one more activation, and a step with a nonzero branch spends one unit of fuel. A system
whose steps form exact squares along a drawing map with a system that keeps its coin has the
view of an average over the coins.

## Main results

* `sidistOn_qloopQ_fuel` — the joint runs of `n` activations from a state with fuel `n` are at
  distance `0` relative to the invariant
* `sidist_qviewQ_fuel` — equal views against every environment with memory under a fuel
  predicate
* `qviewQ_eq_sampleLaw_bind` — a view as a draw of the coins followed by the view against the
  system of the coins
* `accept_qviewQ_eq_sum_of_drawT` — the acceptance of a view as an average over the coins
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Quantum.QROM

open CatCrypt.Core CatCrypt.Quantum CatCrypt.Quantum.ReactiveUC
open _root_.Quantum (SubInstrument)
open scoped NNReal ENNReal ComplexOrder Matrix

/-! ## Exact squares under a fuel predicate -/

section Fuel

variable {Hr Hc τ γ ζ Ev Ob Km : Type} [Fintype Hr] [DecidableEq Hr] [Fintype Hc]
  [DecidableEq Hc] [Fintype Km] [DecidableEq Km] {d : ℕ}

omit [DecidableEq Km] in
/-- **Hybrid over activations with a fuel predicate.** If the step squares of `Rs` and `Ns`
along `Tm` hold exactly, relative to `Inv`, at every state with fuel for one more activation,
and a step with a nonzero branch uses one unit of fuel, then the joint runs of `n` activations
from a state with fuel `n` are at distance `0` relative to the invariant. -/
theorem sidistOn_qloopQ_fuel {Rs : QSys Hr τ Ev Ob d} {Ns : QSys Hc γ Ev Ob d}
    {Tm : QIntertwiner Hr Hc τ γ d} {Inv : τ → Set Hr} (B : τ → ℕ → Prop)
    (hpres : Rs.Preserves Inv)
    (hB : ∀ t k e (p : τ × Ob), B t (k + 1) → (Rs.step t e).branch p ≠ 0 → B p.1 k)
    (hstep : ∀ t k e, B t (k + 1) → sidistOn (Prod.snd ⁻¹' Inv t)
        ((Rs.step t e).bind fun p => (Tm.map p.1).bind fun u => SubInstrument.pure (u, p.2))
        ((Tm.map t).bind fun u => Ns.step u e) = 0)
    (Z : QStratQ Km ζ Ev Ob d) :
    ∀ (n : ℕ) (c : ζ × τ), B c.2 n →
      sidistOn (Prod.fst ⁻¹' (Prod.snd ⁻¹' Inv c.2))
        ((qloopQ Rs Z n c).bind fun c' =>
          ((Tm.map c'.2).frame Km).bind fun u => SubInstrument.pure (c'.1, u))
        (((Tm.map c.2).frame Km).bind fun u => qloopQ Ns Z n (c.1, u)) = 0 := by
  intro n
  induction n with
  | zero =>
    intro c _
    simp only [qloopQ, SubInstrument.pure_bind, sidistOn_self]
  | succ n ih =>
    rintro ⟨z, t⟩ hc
    refine le_antisymm ?_ bot_le
    simp only [qloopQ, SubInstrument.bind_assoc]
    rw [← Tm.comm_env_bind]
    refine (sidistOn_bind_left_of_support _ _ _ (mapsSupp_envPlace Hr (Inv t) _)).trans
      (iSup₂_le fun a _ => ?_)
    refine (sidistOn_triangle _ _ (((Rs.step t a.2).frame Km).bind fun p =>
      (envPlace Hr (Z.obs a.1 p.2)).bind fun z' =>
        ((Tm.map p.1).frame Km).bind fun u => qloopQ Ns Z n (z', u)) _).trans ?_
    rw [add_comm]
    refine le_trans (add_le_add ?_ ?_) (add_zero (0 : ℝ≥0∞)).le
    · have hM : (((Rs.step t a.2).frame Km).bind fun p =>
          (envPlace Hr (Z.obs a.1 p.2)).bind fun z' =>
            ((Tm.map p.1).frame Km).bind fun u => qloopQ Ns Z n (z', u)) =
          ((((Rs.step t a.2).bind fun p =>
            (Tm.map p.1).bind fun u => SubInstrument.pure (u, p.2))).frame Km).bind fun q =>
              (envPlace Hc (Z.obs a.1 q.2)).bind fun z' => qloopQ Ns Z n (z', q.1) := by
        simp only [SubInstrument.frame_bind, SubInstrument.frame_pure, SubInstrument.bind_assoc,
          SubInstrument.pure_bind, Tm.comm_env_bind]
      have hR : (((Tm.map t).frame Km).bind fun u => ((Ns.step u a.2).frame Km).bind fun p =>
          (envPlace Hc (Z.obs a.1 p.2)).bind fun z' => qloopQ Ns Z n (z', p.1)) =
          (((Tm.map t).bind fun u => Ns.step u a.2).frame Km).bind fun q =>
            (envPlace Hc (Z.obs a.1 q.2)).bind fun z' => qloopQ Ns Z n (z', q.1) := by
        simp only [SubInstrument.frame_bind, SubInstrument.bind_assoc]
      rw [hM, hR]
      exact ((sidistOn_bind_right _ _ _ _).trans (sidistOn_frame _ _ _ Km)).trans
        (hstep t n a.2 hc).le
    · refine (sidistOn_bind_left_of_support _ _ _ ((hpres t a.2).frame Km)).trans
        (iSup₂_le fun p hp => ?_)
      have hp' : (Rs.step t a.2).branch p ≠ 0 := fun h0 =>
        hp (by rw [_root_.Quantum.DSubInstrument.branch_frame_apply, h0,
          _root_.Quantum.MatrixMap.amplify_zero])
      exact (sidistOn_bind_left_of_support _ _ _ (mapsSupp_envPlace Hr (Inv p.1) _)).trans
        (iSup₂_le fun z' _ => (ih (z', p.1) (hB t n a.2 p hc hp')).le)

/-- **Soundness, views, with a fuel predicate.** Under the hypotheses of
`sidistOn_qloopQ_fuel`, corresponding initial states in the invariant, and fuel for the
activations of `Z` at the initial state, the views of `Z` against `Rs` and `Ns` are at
distance `0`. -/
theorem sidist_qviewQ_fuel {Rs : QSys Hr τ Ev Ob d} {Ns : QSys Hc γ Ev Ob d}
    {Tm : QIntertwiner Hr Hc τ γ d} {Inv : τ → Set Hr} (B : τ → ℕ → Prop)
    (hinit : (appendBasis Rs.initReg : SubInstrument (Fin d) (Fin d × Hr) Unit).bind
      (fun _ => Tm.map Rs.init) = (appendBasis Ns.initReg).bind fun _ => SubInstrument.pure Ns.init)
    (hmem : Rs.initReg ∈ Inv Rs.init) (hpres : Rs.Preserves Inv)
    (hB : ∀ t k e (p : τ × Ob), B t (k + 1) → (Rs.step t e).branch p ≠ 0 → B p.1 k)
    (hstep : ∀ t k e, B t (k + 1) → sidistOn (Prod.snd ⁻¹' Inv t)
        ((Rs.step t e).bind fun p => (Tm.map p.1).bind fun u => SubInstrument.pure (u, p.2))
        ((Tm.map t).bind fun u => Ns.step u e) = 0)
    (Z : QStratQ Km ζ Ev Ob d) (hZ : B Rs.init Z.rounds) :
    sidist (qviewQ Rs Z) (qviewQ Ns Z) = 0 := by
  have hR : qviewQ Rs Z = (appendBasis Rs.initReg).bind fun _ =>
      (appendBasis Z.initReg).bind fun _ =>
        ((qloopQ Rs Z Z.rounds (Z.init, Rs.init)).bind fun c =>
          ((Tm.map c.2).frame Km).bind fun u => SubInstrument.pure (c.1, u)).bind fun c =>
            discardRight.bind fun _ => discardRight.bind fun _ => SubInstrument.pure c.1 := by
    simp only [qviewQ, SubInstrument.bind_assoc, SubInstrument.pure_bind,
      frame_bind_discardRight, Tm.total_bind]
  have hN : qviewQ Ns Z = (appendBasis Rs.initReg).bind fun _ =>
      (appendBasis Z.initReg).bind fun _ =>
        (((Tm.map Rs.init).frame Km).bind fun u => qloopQ Ns Z Z.rounds (Z.init, u)).bind
          fun c => discardRight.bind fun _ => discardRight.bind fun _ =>
            SubInstrument.pure c.1 := by
    have hi := congrArg (fun X => SubInstrument.bind X fun u =>
      (appendBasis Z.initReg).bind fun _ =>
        (qloopQ Ns Z Z.rounds (Z.init, u)).bind fun c =>
          (discardRight : SubInstrument ((Fin d × Hc) × Km) (Fin d × Hc) Km).bind fun _ =>
            (discardRight : SubInstrument (Fin d × Hc) (Fin d) Hc).bind fun _ =>
              SubInstrument.pure c.1) hinit
    simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind] at hi
    simp only [qviewQ, SubInstrument.bind_assoc, appendBasis_bind_frame_comm]
    exact hi.symm
  refine le_antisymm ?_ bot_le
  rw [hR, hN]
  refine (sidist_le_sidistOn_univ _ _).trans ?_
  refine (sidistOn_bind_left_of_support _ _ _ (mapsSupp_appendBasis Rs.initReg _)).trans
    (iSup₂_le fun _ _ => ?_)
  refine (sidistOn_bind_left_of_support _ _ _ (mapsSupp_appendBasis Z.initReg _)).trans
    (iSup₂_le fun _ _ => ?_)
  refine (sidistOn_bind_right _ _ _ _).trans ?_
  refine (sidistOn_mono ?_ _ _).trans
    (sidistOn_qloopQ_fuel B hpres hB hstep Z _ (Z.init, Rs.init) hZ).le
  rintro x ⟨⟨-, hx⟩, -⟩
  change x.1.2 ∈ Inv Rs.init
  rw [hx]
  exact hmem

end Fuel

/-! ## A view as an average over drawn coins -/

section Mix

variable {Hr τ γ σ ζ Ev Ob Km W : Type} [Fintype Hr] [DecidableEq Hr] [Fintype Km]
  [DecidableEq Km] [Fintype W] {d : ℕ}

/-- **A view as an average over the coins.** Let the system `R` and the system `N`, which
keeps a coin in its state, form exact squares along `drawT μ f`, and let each system `S ω` map
onto `N` by `g ω`, from its initial state to `f ω R.init`. Then the view of every
environment with memory against `R` draws `ω` from `μ` and is the view against `S ω`. -/
theorem qviewQ_eq_sampleLaw_bind {R : QSys Hr τ Ev Ob d} {N : QSys Hr γ Ev Ob d}
    (S : W → QSys Hr σ Ev Ob d) (g : W → σ → γ) (μ : W → ℝ≥0) (hμ : ∑ ω, μ ω = 1)
    (f : W → τ → γ) (hreg : ∀ ω, (S ω).initReg = R.initReg)
    (hinit : ∀ ω, g ω (S ω).init = f ω R.init)
    (hstep : ∀ t e, ((R.step t e).bind fun p => ((drawT μ hμ f).map p.1).bind fun u =>
        SubInstrument.pure (u, p.2)) = ((drawT μ hμ f).map t).bind fun u => N.step u e)
    (hS : ∀ ω t e, ((S ω).step t e).bind (fun p => SubInstrument.pure (g ω p.1, p.2)) =
        N.step (g ω t) e)
    (Z : QStratQ Km ζ Ev Ob d) :
    qviewQ R Z = (sampleLaw μ hμ).bind fun ω => qviewQ (S ω) Z := by
  have hR : qviewQ R Z = (appendBasis R.initReg).bind fun _ =>
      (appendBasis Z.initReg).bind fun _ =>
        ((qloopQ R Z Z.rounds (Z.init, R.init)).bind fun c =>
          (((drawT μ hμ f).map c.2).frame Km).bind fun u => SubInstrument.pure (c.1, u)).bind
            fun c => discardRight.bind fun _ => discardRight.bind fun _ =>
              SubInstrument.pure c.1 := by
    simp only [qviewQ, SubInstrument.bind_assoc, SubInstrument.pure_bind,
      frame_bind_discardRight, (drawT μ hμ f).total_bind]
  have hSω : ∀ ω, qviewQ (S ω) Z = (appendBasis R.initReg).bind fun _ =>
      (appendBasis Z.initReg).bind fun _ =>
        (qloopQ N Z Z.rounds (Z.init, f ω R.init)).bind fun c =>
          discardRight.bind fun _ => discardRight.bind fun _ => SubInstrument.pure c.1 := by
    intro ω
    rw [← hinit ω, ← qloopQ_stepMap (hS ω) Z, ← hreg ω]
    simp only [qviewQ, SubInstrument.bind_assoc, SubInstrument.pure_bind]
  rw [hR, qloopQ_intertwine (drawT μ hμ f) hstep Z]
  simp only [hSω, drawT_map, SubInstrument.frame_bind, sampleLaw_frame, SubInstrument.frame_pure,
    SubInstrument.bind_assoc, SubInstrument.pure_bind, sampleLaw_bind_comm]

/-- **The acceptance as an average over the coins.** Under the hypotheses of
`qviewQ_eq_sampleLaw_bind`, the acceptance of a test on the view against `R`, beside a
reference register, is the `μ`-average of the acceptances on the views against `S ω`. -/
theorem accept_qviewQ_eq_sum_of_drawT {R : QSys Hr τ Ev Ob d} {N : QSys Hr γ Ev Ob d}
    (S : W → QSys Hr σ Ev Ob d) (g : W → σ → γ) (μ : W → ℝ≥0) (hμ : ∑ ω, μ ω = 1)
    (f : W → τ → γ) (hreg : ∀ ω, (S ω).initReg = R.initReg)
    (hinit : ∀ ω, g ω (S ω).init = f ω R.init)
    (hstep : ∀ t e, ((R.step t e).bind fun p => ((drawT μ hμ f).map p.1).bind fun u =>
        SubInstrument.pure (u, p.2)) = ((drawT μ hμ f).map t).bind fun u => N.step u e)
    (hS : ∀ ω t e, ((S ω).step t e).bind (fun p => SubInstrument.pure (g ω p.1, p.2)) =
        N.step (g ω t) e)
    (Z : QStratQ Km ζ Ev Ob d) {r : ℕ} (ψ : ζ → QTest (Fin d × Fin r))
    {ρ : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ} (hρ : ρ.PosSemidef) :
    accept ((qviewQ R Z).frame (Fin r)) ψ ρ =
      ∑ ω, (μ ω : ℝ≥0∞) * accept ((qviewQ (S ω) Z).frame (Fin r)) ψ ρ := by
  rw [qviewQ_eq_sampleLaw_bind S g μ hμ f hreg hinit hstep hS Z, SubInstrument.frame_bind,
    sampleLaw_frame, accept_bind _ _ _ hρ, accept_sampleLaw _ _ _ hρ]
  rfl

end Mix

end CatCrypt.Quantum.QROM
