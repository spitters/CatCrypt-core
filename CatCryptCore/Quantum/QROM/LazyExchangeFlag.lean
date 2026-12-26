/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.LazyExchangeInv
public import CatCryptCore.Quantum.QROM.ProtocolAdaptiveMem
public import CatCryptCore.Quantum.QROM.SignProgSplit
public import CatCryptCore.Quantum.QROM.StopPotential
public import CatCryptCore.Quantum.QRealizesUpToBad

/-!
# The flag of an early draw against a late draw

A late challenger draws its coins when a step needs them; an early challenger draws them at the
start and raises a flag when a step would have used a coin that the late challenger had not yet
drawn. When the steps of the two challengers form exact squares along the draw, the mass of the
flag in the run of an environment with memory, stopped at the flag, is bounded by a potential of
the late states. Against the compressed drawing challenger `signDrawSys` the flag mass is at most
its average over uniform functions against the classical drawing challenger.

## Main definitions

* `drawMass` — the mass under the coin law of the coins at which a state carries the flag

## Main results

* `relabel_drawT_square` — a square along a drawing map survives a relabelling of the steps
* `accept_gstop_drawT_le` — the stopped flag of an early draw, by a potential of the late
  states, for one run
* `flagMass_qFlagQ_drawT_le_pot` — the flag mass of the early system against every environment
  with memory is at most the potential of the initial late state
* `flagMass_qFlagQ_signDrawSys_le` — the flag mass against the compressed drawing challenger is
  at most its average over uniform functions against the classical drawing challenger
* `sidist_qviewQ_late_early_le` — a late challenger against an early challenger that agrees
  with a third system off its flag: the views are at distance at most the potential
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Quantum.QROM

open CatCrypt.Core CatCrypt.Quantum CatCrypt.Quantum.ReactiveUC
open _root_.Quantum (SubInstrument)
open scoped NNReal ENNReal ComplexOrder

variable {n w : ℕ} [NeZero n]

/-! ## Squares under relabelling -/

/-- A square along a drawing map for relabelled steps follows from the square of the steps
before the relabelling. -/
theorem relabel_drawT_square {A B W σ γ O : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype W] (e : A ≃ B) (μ : W → ℝ≥0) (hμ : ∑ w, μ w = 1)
    (f : W → σ → γ) (X : SubInstrument A A (σ × O)) (t : σ)
    (Y : γ → SubInstrument A A (γ × O))
    (h : (X.bind fun p => (sampleLaw μ hμ).bind fun ω => SubInstrument.pure (f ω p.1, p.2)) =
      (sampleLaw μ hμ).bind fun ω => Y (f ω t)) :
    ((relabel e X).bind fun p => ((sampleLaw μ hμ : SubInstrument B B W).bind fun ω =>
        SubInstrument.pure (f ω p.1)).bind fun u => SubInstrument.pure (u, p.2)) =
      ((sampleLaw μ hμ : SubInstrument B B W).bind fun ω => SubInstrument.pure (f ω t)).bind
        fun u => relabel e (Y u) := by
  have hr := congrArg (relabel e) h
  simp only [relabel_bind, relabel_sampleLaw, relabel_pure] at hr
  simpa only [SubInstrument.bind_assoc, SubInstrument.pure_bind] using hr

/-! ## The stopped flag of an early draw against a late draw -/

/-- The mass under the coin law `μ` of the coins at which the state of `t` carried by `f` has
the flag `bad`. -/
def drawMass {W τ' γ' : Type} [Fintype W] (μ : W → ℝ≥0) (f : W → τ' → γ') (bad : γ' → Bool)
    (t : τ') : ℝ≥0∞ :=
  ∑ ω, (μ ω : ℝ≥0∞) * if bad (f ω t) then 1 else 0

/-- **The stopped flag of an early draw, by a potential of the late states.** Let the steps of
a late system `stL` and of an early system `stN` form exact squares along the draw of `μ`
carried by `f`, at the states of an invariant that `stL` keeps, and let the flag `bad` of the
early states be kept by lossless steps. If a potential `Ψ` of the late states, added to the
mass `drawMass` of the flagged coins, bounds its expectation after every late step, then the
average over the coins of the mass of the early run stopped at the flag, from the coins without
the flag, is at most `Ψ` times the trace. -/
theorem accept_gstop_drawT_le {Yr ζ' τ' γ' E' O' W : Type} [Fintype Yr] [DecidableEq Yr]
    [Fintype W] (nx : ζ' → SubInstrument Yr Yr (ζ' × E'))
    (stL : τ' → E' → SubInstrument Yr Yr (τ' × O')) (stN : γ' → E' → SubInstrument Yr Yr (γ' × O'))
    (ob : ζ' → O' → SubInstrument Yr Yr ζ') (μ : W → ℝ≥0) (hμ : ∑ ω, μ ω = 1)
    (f : W → τ' → γ') (bad : γ' → Bool) (Inv : τ' → Prop) (Ψ : ℕ → τ' → ℝ≥0∞)
    (hkeep : ∀ t e p, Inv t → ¬ Inv p.1 → (stL t e).branch p = 0)
    (hsq : ∀ t e, Inv t → ((stL t e).bind fun p => (sampleLaw μ hμ).bind fun ω =>
      SubInstrument.pure (f ω p.1, p.2)) = (sampleLaw μ hμ).bind fun ω => stN (f ω t) e)
    (hmono : ∀ u e p, bad u = true → (stN u e).branch p ≠ 0 → bad p.1 = true)
    (hloss : ∀ u e, bad u = true → (stN u e).Lossless)
    (hpot : ∀ k t e, Inv t → ∀ X : Matrix Yr Yr ℂ, X.PosSemidef →
      ∑' p, (drawMass μ f bad p.1 + Ψ k p.1) * ENNReal.ofReal ((stL t e).branch p X).trace.re ≤
        (drawMass μ f bad t + Ψ (k + 1) t) * ENNReal.ofReal X.trace.re) :
    ∀ (k : ℕ) (z : ζ') (t : τ'), Inv t → ∀ ρ : Matrix Yr Yr ℂ, ρ.PosSemidef →
      ∑ ω, (μ ω : ℝ≥0∞) * (if bad (f ω t) then 0 else
        accept (gstop nx stN ob bad k (z, f ω t)) (badT bad) ρ) ≤
        Ψ k t * ENNReal.ofReal ρ.trace.re := by
  classical
  intro k
  induction k with
  | zero =>
    intro z t _ ρ _
    refine (Finset.sum_eq_zero fun ω _ => ?_).le.trans zero_le
    by_cases hb : bad (f ω t) = true
    · simp [hb]
    · simp [gstop, accept_pure, badT, hb, QTest.zero]
  | succ k ih =>
    intro z t ht ρ hρ
    set T : ζ' × E' → γ' × O' → QTest Yr := fun a p => QTest.comp (if bad p.1 then
      SubInstrument.pure (a.1, p.1) else (ob a.1 p.2).bind fun z' =>
        gstop nx stN ob bad k (z', p.1)) (badT bad) with hT
    have hU : ∀ a, ∑ ω, (μ ω : ℝ≥0∞) * (if bad (f ω t) then 0 else
        accept (stN (f ω t) a.2) (T a) ((nx z).branch a ρ)) ≤
        Ψ (k + 1) t * ENNReal.ofReal ((nx z).branch a ρ).trace.re := by
      intro a
      have hYa := (nx z).posSemidef_branch_apply a hρ
      set Y := (nx z).branch a ρ
      have hflag : ∀ ω, bad (f ω t) = true →
          accept (stN (f ω t) a.2) (T a) Y = ENNReal.ofReal Y.trace.re := by
        intro ω hb
        rw [show ENNReal.ofReal Y.trace.re = (QTest.trace Yr).toFun Y from rfl,
          ← accept_trace_of_lossless (hloss _ a.2 hb) hYa]
        unfold accept
        refine tsum_congr fun p => ?_
        by_cases h0 : (stN (f ω t) a.2).branch p Y = 0
        · rw [h0, QTest.map_zero, QTest.map_zero]
        · have hp : bad p.1 = true :=
            hmono _ _ _ hb fun h => h0 (by rw [h]; rfl)
          simp only [hT, hp, ↓reduceIte]
          change accept _ _ _ = _
          rw [accept_pure]
          simp [badT, hp]
      have hstepP : ∀ p : τ' × O', accept ((sampleLaw μ hμ).bind fun ω =>
          SubInstrument.pure (f ω p.1, p.2)) (T a) ((stL t a.2).branch p Y) ≤
          (drawMass μ f bad p.1 + Ψ k p.1) *
            ENNReal.ofReal ((stL t a.2).branch p Y).trace.re := by
        intro p
        have hX := (stL t a.2).posSemidef_branch_apply p hYa
        set X := (stL t a.2).branch p Y
        by_cases hI : Inv p.1
        · rw [accept_sampleLaw_bind μ hμ _ _ hX]
          simp only [accept_pure]
          have hω : ∀ ω, (μ ω : ℝ≥0∞) * (T a (f ω p.1, p.2)).toFun X =
              (μ ω : ℝ≥0∞) * (if bad (f ω p.1) then 1 else 0) * ENNReal.ofReal X.trace.re +
                ∑' z', (μ ω : ℝ≥0∞) * (if bad (f ω p.1) then 0 else
                  accept (gstop nx stN ob bad k (z', f ω p.1)) (badT bad)
                    ((ob a.1 p.2).branch z' X)) := by
            intro ω
            by_cases hb : bad (f ω p.1) = true
            · simp only [hT, hb, ↓reduceIte]
              change _ * accept _ _ _ = _
              rw [accept_pure]
              simp [badT, hb, QTest.trace]
            · simp only [hT, hb, Bool.false_eq_true, ↓reduceIte]
              change _ * accept _ _ _ = _
              rw [accept_bind_eq_tsum _ _ _ hX, ENNReal.tsum_mul_left]
              simp
          calc ∑ ω, (μ ω : ℝ≥0∞) * (T a (f ω p.1, p.2)).toFun X
              = drawMass μ f bad p.1 * ENNReal.ofReal X.trace.re + ∑' z', ∑ ω,
                  (μ ω : ℝ≥0∞) * (if bad (f ω p.1) then 0 else
                    accept (gstop nx stN ob bad k (z', f ω p.1)) (badT bad)
                      ((ob a.1 p.2).branch z' X)) := by
                rw [Finset.sum_congr rfl fun ω _ => hω ω, Finset.sum_add_distrib, drawMass,
                  Finset.sum_mul, Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
            _ ≤ drawMass μ f bad p.1 * ENNReal.ofReal X.trace.re +
                ∑' z', Ψ k p.1 * ENNReal.ofReal ((ob a.1 p.2).branch z' X).trace.re :=
                add_le_add le_rfl (tsum_le_tsum fun z' =>
                  ih z' p.1 hI _ ((ob a.1 p.2).posSemidef_branch_apply z' hX))
            _ ≤ drawMass μ f bad p.1 * ENNReal.ofReal X.trace.re +
                Ψ k p.1 * ENNReal.ofReal X.trace.re := by
                rw [ENNReal.tsum_mul_left]
                gcongr
                exact tsum_ofReal_trace_le _ hX
            _ = _ := (add_mul _ _ _).symm
        · have h0 : X = 0 := by
            change (stL t a.2).branch p Y = 0
            rw [hkeep t a.2 p ht hI, LinearMap.zero_apply]
          rw [h0]
          simp [accept, QTest.map_zero]
      have hfull : ∑ ω, (μ ω : ℝ≥0∞) * accept (stN (f ω t) a.2) (T a) Y ≤
          (drawMass μ f bad t + Ψ (k + 1) t) * ENNReal.ofReal Y.trace.re := by
        rw [← accept_sampleLaw_bind μ hμ (fun ω => stN (f ω t) a.2) (T a) hYa, ← hsq t a.2 ht,
          accept_bind_eq_tsum _ _ _ hYa]
        exact (tsum_le_tsum hstepP).trans (hpot k t a.2 ht Y hYa)
      have hsplit : ∑ ω, (μ ω : ℝ≥0∞) * accept (stN (f ω t) a.2) (T a) Y =
          ∑ ω, (μ ω : ℝ≥0∞) * (if bad (f ω t) then 0 else accept (stN (f ω t) a.2) (T a) Y) +
            drawMass μ f bad t * ENNReal.ofReal Y.trace.re := by
        rw [drawMass, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hb : bad (f ω t) = true
        · simp [hb, hflag ω hb]
        · simp [hb]
      have hfin : drawMass μ f bad t * ENNReal.ofReal Y.trace.re ≠ ⊤ := by
        refine ENNReal.mul_ne_top (ENNReal.sum_ne_top.2 fun ω _ =>
          ENNReal.mul_ne_top ENNReal.coe_ne_top (by split_ifs <;> simp)) ENNReal.ofReal_ne_top
      rw [hsplit, add_mul, add_comm (drawMass μ f bad t * _)] at hfull
      exact (ENNReal.add_le_add_iff_right hfin).1 hfull
    calc ∑ ω, (μ ω : ℝ≥0∞) * (if bad (f ω t) then 0 else
          accept (gstop nx stN ob bad (k + 1) (z, f ω t)) (badT bad) ρ)
        = ∑' a, ∑ ω, (μ ω : ℝ≥0∞) * (if bad (f ω t) then 0 else
            accept (stN (f ω t) a.2) (T a) ((nx z).branch a ρ)) := by
          rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases hb : bad (f ω t) = true
          · simp [hb]
          · simp only [hb, Bool.false_eq_true, ↓reduceIte]
            rw [accept_gstop_succ nx stN ob bad _ k _ hρ, ← ENNReal.tsum_mul_left]
      _ ≤ ∑' a, Ψ (k + 1) t * ENNReal.ofReal ((nx z).branch a ρ).trace.re :=
          tsum_le_tsum hU
      _ = Ψ (k + 1) t * ∑' a, ENNReal.ofReal ((nx z).branch a ρ).trace.re := ENNReal.tsum_mul_left
      _ ≤ _ := by gcongr; exact tsum_ofReal_trace_le _ hρ

/-- **The stopped flag of an early draw against a late draw.** Under the squares of
`accept_gstop_drawT_le` between the steps of the late system `R` and the early system `N`
along `drawT`, the mass of the flag of `N` in the run of every environment, stopped at the
flag, is at most the potential of the initial state of `R` at the number of activations. -/
theorem flagMass_qFlagQ_drawT_le_pot {Hr Kr τ' γ' ζ' E' O' W : Type} [Fintype Hr]
    [DecidableEq Hr] [Fintype Kr] [DecidableEq Kr] [Fintype W] {d : ℕ} (R : QSys Hr τ' E' O' d)
    (N : QSys Hr γ' E' O' d) (μ : W → ℝ≥0) (hμ : ∑ ω, μ ω = 1) (f : W → τ' → γ')
    (hinit : ∀ ω, f ω R.init = N.init) (bad : γ' → Bool) (hbad0 : bad N.init = false)
    (Inv : τ' → Prop) (h0 : Inv R.init)
    (hkeep : ∀ t e p, Inv t → ¬ Inv p.1 → (R.step t e).branch p = 0)
    (hstep : ∀ t e, Inv t → ((R.step t e).bind fun p => ((drawT μ hμ f).map p.1).bind fun u =>
        SubInstrument.pure (u, p.2)) = ((drawT μ hμ f).map t).bind fun u => N.step u e)
    (hmono : ∀ u e p, bad u = true → (N.step u e).branch p ≠ 0 → bad p.1 = true)
    (hloss : ∀ u e, bad u = true → (N.step u e).Lossless) (Ψ : ℕ → τ' → ℝ≥0∞)
    (hpot : ∀ (r k : ℕ) t e, Inv t →
      ∀ X : Matrix (((Fin d × Hr) × Kr) × Fin r) (((Fin d × Hr) × Kr) × Fin r) ℂ,
        X.PosSemidef →
        ∑' p, (drawMass μ f bad p.1 + Ψ k p.1) *
            ENNReal.ofReal ((((R.step t e).frame Kr).frame (Fin r)).branch p X).trace.re ≤
          (drawMass μ f bad t + Ψ (k + 1) t) * ENNReal.ofReal X.trace.re)
    (Z : QStratQ Kr ζ' E' O' d) : flagMass (qFlagQ N bad Z) ≤ Ψ Z.rounds R.init := by
  classical
  refine flagMass_le _ fun r ρ hρ htr => ?_
  have hρ₀ := ((appendBasis N.initReg).frame (Fin r)).posSemidef_branch_apply () hρ
  have hρ₁ := ((appendBasis Z.initReg).frame (Fin r)).posSemidef_branch_apply () hρ₀
  rw [ofReal_flag_eq N bad Z (Fin r) hρ]
  simp only [qstopQ, gstop_frame]
  have hsq : ∀ t e, Inv t → ((((R.step t e).frame Kr).frame (Fin r)).bind fun p =>
      (sampleLaw μ hμ).bind fun ω => SubInstrument.pure (f ω p.1, p.2)) =
      (sampleLaw μ hμ).bind fun ω => ((N.step (f ω t) e).frame Kr).frame (Fin r) := by
    intro t e ht
    have h := hstep t e ht
    simp only [drawT_map, SubInstrument.bind_assoc, SubInstrument.pure_bind] at h
    have h2 := congrArg (fun q => (q.frame Kr).frame (Fin r)) h
    simpa only [SubInstrument.frame_bind, sampleLaw_frame, SubInstrument.frame_pure] using h2
  have hmain := accept_gstop_drawT_le (fun z => (envPlace Hr (Z.next z)).frame (Fin r))
    (fun t e => ((R.step t e).frame Kr).frame (Fin r))
    (fun u e => ((N.step u e).frame Kr).frame (Fin r))
    (fun z o => (envPlace Hr (Z.obs z o)).frame (Fin r)) μ hμ f bad Inv Ψ
    (fun t e p ht hI => by
      by_contra h0
      exact branch_ne_of_frame Kr _ p (branch_ne_of_frame (Fin r) _ p h0) (hkeep t e p ht hI))
    hsq
    (fun u e p hu h0 =>
      hmono u e p hu (branch_ne_of_frame Kr _ p (branch_ne_of_frame (Fin r) _ p h0)))
    (fun u e hu => ((hloss u e hu).frame Kr).frame (Fin r)) (hpot r) Z.rounds Z.init R.init h0 _
    hρ₁
  simp only [hinit, hbad0, Bool.false_eq_true, ↓reduceIte, ← Finset.sum_mul] at hmain
  rw [show (∑ ω, (μ ω : ℝ≥0∞)) = 1 by exact_mod_cast hμ,
    one_mul] at hmain
  refine hmain.trans ?_
  have htr₁ := (ofReal_trace_branch_unit_le ((appendBasis Z.initReg).frame (Fin r)) hρ₀).trans
    (ofReal_trace_branch_unit_le ((appendBasis N.initReg).frame (Fin r)) hρ)
  calc _ ≤ Ψ Z.rounds R.init * ENNReal.ofReal ρ.trace.re := by gcongr
    _ ≤ Ψ Z.rounds R.init * 1 := by gcongr; exact ENNReal.ofReal_le_one.2 htr
    _ = _ := mul_one _

/-- For a signer without `write`, the mass of the flag at the end of the stopped run against the
drawing challenger is at most its average over uniform functions `H` against the classical
drawing challenger of `H`. -/
theorem flagMass_qFlagQ_signDrawSys_le {σ Ω β Δ Kr ζ' : Type} [Fintype Ω] [Fintype Δ]
    [Fintype Kr] [DecidableEq Kr] {m c a : ℕ} (s₀ : σ)
    (sig : σ → Fin c → SignProg m n Ω β) (μ : β → Δ → ℝ≥0) (hμ : ∀ b, ∑ δ, μ b δ = 1)
    (out : β → Δ → σ × Fin a) (hro : ∀ s y, (sig s y).ReadOnly) (bad : σ → Bool)
    (Z : QStratQ Kr ζ' (QROMEvent c) (QROMOut a) (m * n * w)) :
    flagMass (qFlagQ (signDrawSys (w := w) s₀ sig μ hμ out) bad Z) ≤
      ∑ H : Fin m → Fin n, ((n : ℝ≥0∞) ^ m)⁻¹ *
        flagMass (qFlagQ (rndDrawSys (w := w) H s₀ sig μ hμ out) bad Z) := by
  classical
  refine flagMass_le _ fun r ρ hρ htr => ?_
  have hb : ((qFlagQ (signDrawSys (w := w) s₀ sig μ hμ out) bad Z).frame (Fin r)).branch true ρ =
      ∑ H : Fin m → Fin n, (((((n : ℝ≥0∞) ^ m)⁻¹).toReal : ℝ) : ℂ) •
        ((qFlagQ (rndDrawSys (w := w) H s₀ sig μ hμ out) bad Z).frame (Fin r)).branch true ρ := by
    rw [qFlagQ_signDrawSys_eq_sample s₀ sig μ hμ out hro, SubInstrument.frame_bind,
      bind_branch_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun H _ => ?_
    have hs : ((CPComp.sample (CatCrypt.Prob.SDistr.uniform (Fin m → Fin n))).frame
        (Fin r)).branch H ρ = (((((n : ℝ≥0∞) ^ m)⁻¹).toReal : ℝ) : ℂ) • ρ := by
      ext p q
      rw [_root_.Quantum.DSubInstrument.branch_frame_apply, _root_.Quantum.MatrixMap.amplify_apply,
        sample_branch_apply]
      simp [CatCrypt.Prob.SDistr.uniform_apply_some]
    rw [hs, map_smul]
  rw [hb, Matrix.trace_sum, Complex.re_sum]
  refine (Finset.le_sum_of_subadditive _ ENNReal.ofReal_zero.le
    (fun _ _ => ENNReal.ofReal_add_le) _ _).trans ?_
  refine Finset.sum_le_sum fun H _ => ?_
  rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (by simp [NeZero.ne n])]
  gcongr
  exact ofReal_le_flagMass _ r hρ htr

/-! ## A late challenger against an early challenger -/

/-- **A late challenger against an early challenger.** Let the steps of a late system `R` and
of an early system `N` with the flag `bad` form exact squares along the draw of `μ` carried by
`f`, at the states of an invariant `Inv` of `R`; let `N` keep the flag, be lossless at flagged
states and agree with `U` off the flag along `π`; and let a potential `Ψ` of the late states
bound the flag as in `flagMass_qFlagQ_drawT_le_pot`. Then the views of every environment with
memory against `R` and against `U` are at diamond distance at most `Ψ` at the number of
activations and the initial state of `R`. -/
theorem sidist_qviewQ_late_early_le {Hr Kr τ' γ' υ ζ' E' O' W : Type} [Fintype Hr]
    [DecidableEq Hr] [Fintype Kr] [DecidableEq Kr] [Fintype W] {d : ℕ} (R : QSys Hr τ' E' O' d)
    (N : QSys Hr γ' E' O' d) (U : QSys Hr υ E' O' d) (μ : W → ℝ≥0) (hμ : ∑ ω, μ ω = 1)
    (f : W → τ' → γ') (hinit : ∀ ω, f ω R.init = N.init) (hreg : R.initReg = N.initReg)
    (π : γ' → υ) (hinitU : π N.init = U.init) (hregU : N.initReg = U.initReg)
    (bad : γ' → Bool) (hbad0 : bad N.init = false) (Inv : τ' → Prop) (h0 : Inv R.init)
    (hkeep : ∀ t e p, Inv t → ¬ Inv p.1 → (R.step t e).branch p = 0)
    (hstep : ∀ t e, Inv t → ((R.step t e).bind fun p => ((drawT μ hμ f).map p.1).bind fun u =>
        SubInstrument.pure (u, p.2)) = ((drawT μ hμ f).map t).bind fun u => N.step u e)
    (hmono : ∀ u e p, bad u = true → (N.step u e).branch p ≠ 0 → bad p.1 = true)
    (hloss : ∀ u e, bad u = true → (N.step u e).Lossless)
    (hagree : AgreesOffBad N U π bad) (Ψ : ℕ → τ' → ℝ≥0∞)
    (hpot : ∀ (r k : ℕ) t e, Inv t →
      ∀ X : Matrix (((Fin d × Hr) × Kr) × Fin r) (((Fin d × Hr) × Kr) × Fin r) ℂ,
        X.PosSemidef →
        ∑' p, (drawMass μ f bad p.1 + Ψ k p.1) *
            ENNReal.ofReal ((((R.step t e).frame Kr).frame (Fin r)).branch p X).trace.re ≤
          (drawMass μ f bad t + Ψ (k + 1) t) * ENNReal.ofReal X.trace.re)
    (Z : QStratQ Kr ζ' E' O' d) :
    sidist (qviewQ R Z) (qviewQ U Z) ≤ Ψ Z.rounds R.init := by
  rw [qviewQ_drawT_eq_on μ hμ f hinit hreg Inv h0 hkeep hstep Z]
  exact (sidist_qviewQ_le_flagMass N U π bad hinitU hregU hbad0 hmono hagree Z).trans
    (flagMass_qFlagQ_drawT_le_pot R N μ hμ f hinit bad hbad0 Inv h0 hkeep hstep hmono hloss Ψ
      hpot Z)

end CatCrypt.Quantum.QROM
