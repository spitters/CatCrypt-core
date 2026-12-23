/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.AdaptiveReprogram

/-!
# Quantum-list unpredictability

The quantum-list unpredictability game of a challenger `B` against an adversary `A`
(FAEST v3.0 specification, Definition 10.47) runs in three stages on one joint register `R`,
which holds the adversary's state and, in the random-oracle model, the database of the
compressed oracle. The first stage of `A` leaves a state `A.init` whose basis states each
carry a list of guesses. The challenger is a subinstrument `B` on `R` with classical outcome
`e : C`, so it may query the oracle whose database is part of `R`. In the game with `b = 1`
the membership of `e` in the list is measured, by the projector onto the basis states
`A.found e` whose list holds `e`, and the run rejects when the challenge is found; in the
game with `b = 0` no measurement is made. In both games the second stage of `A` is the test
`A.fin e`. The challenger is `(γ, ε)`-quantum-list unpredictable against `A` when the
acceptance of the game with `b = 0` is at most `γ` times that of the game with `b = 1`,
plus `ε` (`QListUnpred`).

**The abort step.** The membership measurement changes the acceptance by at most twice the
square root of the probability `p` that it finds the challenge (`qUnpredPr_false_le`). On
each challenge `e` the gentle measurement lemma, in the form sharp in the trace of the
branch, bounds the gap by `2 √(tr σₑ · pₑ)`; Cauchy–Schwarz over the challenges, with the
traces of the branches summing to at most `1`, gives `2 √p`. The specification's proof of
Lemma 10.52 passes through the game that measures and ignores the outcome and obtains
`3 √p`.

**The abort hybrid.** In the proof of Theorem 10.53 the measure-and-abort step is inserted at
the signing queries one at a time; a chain of games with `gᵢ ≤ γ gᵢ₊₁ + εᵢ` gives
`g₀ ≤ γ^Q g_Q + ∑ᵢ γ^i εᵢ` (`abort_hybrid_le`), at most `γ^Q (g_Q + ∑ᵢ εᵢ)` for `1 ≤ γ`.

A challenger that draws its challenge from a classical law `μ`, independently of the joint
state, finds a basis state's list with probability at most `δ` when each basis state lies in
`A.found e` with `μ`-probability at most `δ`; it is then `(1, 2 √δ)`-quantum-list
unpredictable (`qListUnpred_sampleLaw`), for a uniform challenge and lists of at most `L`
entries with `δ = L / n` (`qListUnpred_unifLaw`).

## Main definitions

* `QListAdv` — an adversary of the quantum-list unpredictability game
* `qUnpredPr` — the acceptance of the game with and without the membership measurement
* `qHitPr` — the probability that the membership measurement finds the challenge
* `QListUnpred` — `(γ, ε)`-quantum-list unpredictability (Definition 10.47)

## Main results

* `absDiff_test_compress_le` — gentle measurement for a test, sharp in the trace
* `qUnpredPr_false_le` — the abort step: the games differ by at most `2 √p`
* `qListUnpred_one_of_hitPr_le` — a hit bound gives `(1, 2 √p)`-unpredictability
* `qListUnpred_sampleLaw`, `qListUnpred_unifLaw` — challengers drawn from a classical law
* `abort_hybrid_le`, `abort_hybrid_le_of_one_le` — the hybrid over the aborts

## References

* FAEST v3.0 specification, Section 10.11: Definition 10.47, Lemma 10.52, Theorem 10.53
* [Winter — Coding Theorem and Strong Converse for Quantum Channels, 1999], gentle measurement
* [Grilo, Hövelmanns, Hülsing, Majenz — Tight Adaptive Reprogramming in the QROM,
  ASIACRYPT 2021]
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Quantum.ReactiveUC
open _root_.Quantum

noncomputable section

namespace CatCrypt.Quantum.QROM

/-! ## Gentle measurement for a test -/

section Gentle

variable {R : Type} [Fintype R] [DecidableEq R]

omit [DecidableEq R] in
/-- A test differs at `ρ` and at `σ` by at most `tr P + tr N` when `ρ + N = σ + P` with
`P` and `N` positive semidefinite. -/
theorem absDiff_test_le_of_add_eq_same (φ : QTest R) {ρ σ P N : Matrix R R ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hP : P.PosSemidef) (hN : N.PosSemidef)
    (h : ρ + N = σ + P) :
    absDiff (φ.toFun ρ) (φ.toFun σ) ≤
      ENNReal.ofReal P.trace.re + ENNReal.ofReal N.trace.re := by
  have key : φ.toFun ρ + φ.toFun N = φ.toFun σ + φ.toFun P := by
    rw [← φ.map_add hρ hN, ← φ.map_add hσ hP, h]
  refine absDiff_le_iff.mpr ⟨?_, ?_⟩
  · calc φ.toFun ρ ≤ φ.toFun ρ + φ.toFun N := le_add_right le_rfl
      _ = φ.toFun σ + φ.toFun P := key
      _ ≤ φ.toFun σ + (ENNReal.ofReal P.trace.re + ENNReal.ofReal N.trace.re) := by
          gcongr
          exact (φ.le_trace P hP).trans le_self_add
  · calc φ.toFun σ ≤ φ.toFun σ + φ.toFun P := le_add_right le_rfl
      _ = φ.toFun ρ + φ.toFun N := key.symm
      _ ≤ φ.toFun ρ + (ENNReal.ofReal P.trace.re + ENNReal.ofReal N.trace.re) := by
          gcongr
          exact (φ.le_trace N hN).trans le_add_self

/-- Gentle measurement for a test at a state of trace at most `1`: compressing `σ` by the
projector `P` changes the test by at most `2 √(tr((1 − P) σ))`. -/
theorem absDiff_test_compress_le_of_tr (φ : QTest R) (P : Matrix R R ℂ) (hPh : Pᴴ = P)
    (hPP : P * P = P) {σ : Matrix R R ℂ} (hσ : σ.PosSemidef) (htr : σ.trace.re ≤ 1) :
    absDiff (φ.toFun σ) (φ.toFun (P * σ * P)) ≤
      ENNReal.ofReal (2 * √(((1 - P) * σ).trace.re)) := by
  obtain ⟨Pp, Nn, hPp, hNn, hdec, hle⟩ := exists_compress_decomp P hPh hPP hσ htr
  have hc : (P * σ * P).PosSemidef := by
    have h := hσ.conjTranspose_mul_mul_same P
    rwa [hPh] at h
  refine (absDiff_test_le_of_add_eq_same φ hσ hc hPp hNn hdec).trans ?_
  rw [← ENNReal.ofReal_add hPp.trace_re_nonneg hNn.trace_re_nonneg]
  exact ENNReal.ofReal_le_ofReal hle

/-- **Gentle measurement for a test, sharp in the trace.** Compressing a positive semidefinite
`σ` by the projector `P` changes a test by at most `2 √(tr σ · tr((1 − P) σ))`. -/
theorem absDiff_test_compress_le (φ : QTest R) (P : Matrix R R ℂ) (hPh : Pᴴ = P)
    (hPP : P * P = P) {σ : Matrix R R ℂ} (hσ : σ.PosSemidef) :
    absDiff (φ.toFun σ) (φ.toFun (P * σ * P)) ≤
      ENNReal.ofReal (2 * √(σ.trace.re * ((1 - P) * σ).trace.re)) := by
  rcases hσ.trace_re_nonneg.eq_or_lt with h0 | hpos
  · have hσ0 : σ = 0 := hσ.trace_eq_zero_iff.mp
      (Complex.ext (by simpa using h0.symm) (trace_im_zero_of_psd hσ))
    subst hσ0
    simp [QTest.map_zero, absDiff_self]
  · set t := σ.trace.re with ht
    set T : ℝ≥0 := t.toNNReal with hTdef
    have hTt : (T : ℝ) = t := Real.coe_toNNReal t hpos.le
    set σ₁ : Matrix R R ℂ := ((t⁻¹ : ℝ) : ℂ) • σ with hσ₁def
    have hσ₁ : σ₁.PosSemidef := hσ.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hpos.le))
    have htr₁ : σ₁.trace.re ≤ 1 := by
      simp [σ₁, Matrix.trace_smul, ← ht, inv_mul_cancel₀ hpos.ne']
    have hT : ((T : ℝ) : ℂ) • σ₁ = σ := by
      rw [hTt, hσ₁def, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne',
        Complex.ofReal_one, one_smul]
    have hc₁ : (P * σ₁ * P).PosSemidef := by
      have h := hσ₁.conjTranspose_mul_mul_same P
      rwa [hPh] at h
    have hP1 : P * σ * P = ((T : ℝ) : ℂ) • (P * σ₁ * P) := by
      rw [← hT, Matrix.mul_smul, Matrix.smul_mul]
    have hε₁ : ((1 - P) * σ₁).trace.re = t⁻¹ * ((1 - P) * σ).trace.re := by
      simp [σ₁, Matrix.trace_smul]
    have harith : ∀ ε : ℝ, t * √(t⁻¹ * ε) = √(t * ε) := by
      intro ε
      rw [show t * √(t⁻¹ * ε) = √(t ^ 2) * √(t⁻¹ * ε) by rw [Real.sqrt_sq hpos.le],
        ← Real.sqrt_mul (sq_nonneg t)]
      congr 1
      rw [sq, mul_assoc, mul_inv_cancel_left₀ hpos.ne']
    calc absDiff (φ.toFun σ) (φ.toFun (P * σ * P))
        = absDiff (T * φ.toFun σ₁) (T * φ.toFun (P * σ₁ * P)) := by
          rw [hP1, φ.map_smul T _ hc₁, ← φ.map_smul T _ hσ₁, hT]
      _ ≤ T * absDiff (φ.toFun σ₁) (φ.toFun (P * σ₁ * P)) :=
          absDiff_mul_le _ _ _ ENNReal.coe_ne_top
      _ ≤ T * ENNReal.ofReal (2 * √(((1 - P) * σ₁).trace.re)) := by
          gcongr
          exact absDiff_test_compress_le_of_tr φ P hPh hPP hσ₁ htr₁
      _ = ENNReal.ofReal (2 * √(σ.trace.re * ((1 - P) * σ).trace.re)) := by
          rw [hε₁, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg T)]
          congr 1
          rw [hTt, ← harith]
          ring

open Classical in
/-- The weight that `1 − P`, for the projector `P` onto the basis states outside `T`, gives a
matrix is the sum of its diagonal entries over the basis states in `T`. -/
theorem trace_re_one_sub_projOff_mul (T : Set R) (M : Matrix R R ℂ) :
    ((1 - projOff T) * M).trace.re = ∑ y, if y ∈ T then (M y y).re else 0 := by
  simp only [projOff, Matrix.trace, Matrix.diag, Matrix.sub_mul, Matrix.one_mul,
    Matrix.sub_apply, Complex.re_sum, Complex.sub_re]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with h <;> simp [Matrix.diagonal_mul, h]

/-- The weight that `1 − P`, for a projector `P` onto the basis states outside a set, gives a
positive semidefinite matrix is nonnegative. -/
theorem trace_re_one_sub_projOff_mul_nonneg (T : Set R) {M : Matrix R R ℂ} (hM : M.PosSemidef) :
    0 ≤ ((1 - projOff T) * M).trace.re := by
  classical
  rw [trace_re_one_sub_projOff_mul]
  refine Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact (Complex.nonneg_iff.mp (hM.diag_nonneg (i := y))).1
  · exact le_rfl

end Gentle

/-! ## The game -/

section Game

variable {R C : Type} [Fintype R] [DecidableEq R] [Fintype C]

/-- An adversary of the quantum-list unpredictability game with challenges in `C` on the joint
register `R`: the state after the first stage, the basis states whose list of guesses holds a
challenge, and the second stage, which is a test on the joint register at each challenge. -/
structure QListAdv (R C : Type) [Fintype R] where
  /-- The state of the joint register after the first stage. -/
  init : Matrix R R ℂ
  /-- The state is positive semidefinite. -/
  init_psd : init.PosSemidef
  /-- The state has trace at most `1`. -/
  init_tr : init.trace.re ≤ 1
  /-- The basis states whose list holds the challenge `e`. -/
  found : C → Set R
  /-- The second stage, which is a test on the joint register at the challenge `e`. -/
  fin : C → QTest R

/-- The acceptance probability of the quantum-list unpredictability game: the challenger `B`
draws `e` on the joint register; for `b = true` the membership of `e` in the list is
measured and the run rejects when it is found, which leaves the branch compressed by the
projector onto the basis states outside `A.found e`; the second stage then runs. -/
def qUnpredPr (b : Bool) (B : SubInstrument R R C) (A : QListAdv R C) : ℝ≥0∞ :=
  ∑ e, (A.fin e).toFun (if b then projOff (A.found e) * B.branch e A.init * projOff (A.found e)
    else B.branch e A.init)

/-- The probability that the membership measurement finds the challenge. -/
def qHitPr (B : SubInstrument R R C) (A : QListAdv R C) : ℝ≥0∞ :=
  ∑ e, ENNReal.ofReal ((1 - projOff (A.found e)) * B.branch e A.init).trace.re

/-- The challenger `B` is `(γ, ε)`-**quantum-list unpredictable** against `A` (FAEST v3.0
specification, Definition 10.47). -/
def QListUnpred (B : SubInstrument R R C) (A : QListAdv R C) (γ ε : ℝ≥0∞) : Prop :=
  qUnpredPr false B A ≤ γ * qUnpredPr true B A + ε

/-- **The abort step.** Measuring the membership of the challenge and rejecting when it is
found lowers the acceptance by at most `2 √p`, with `p` the probability of finding it. -/
theorem qUnpredPr_false_le (B : SubInstrument R R C) (A : QListAdv R C) :
    qUnpredPr false B A ≤ qUnpredPr true B A + 2 * qHitPr B A ^ (1 / 2 : ℝ) := by
  set σ : C → Matrix R R ℂ := fun e => B.branch e A.init with hσdef
  set t : C → ℝ := fun e => (σ e).trace.re with htdef
  set x : C → ℝ := fun e => ((1 - projOff (A.found e)) * σ e).trace.re with hxdef
  have hσ : ∀ e, (σ e).PosSemidef := fun e => B.posSemidef_branch_apply e A.init_psd
  have hx0 : ∀ e, 0 ≤ x e := fun e => trace_re_one_sub_projOff_mul_nonneg _ (hσ e)
  have ht0 : ∀ e, 0 ≤ t e := fun e => (hσ e).trace_re_nonneg
  have htsum : ∑ e, t e ≤ 1 := by
    have h := B.tsum_trace_re_le A.init_psd
    rw [tsum_fintype] at h
    exact h.trans A.init_tr
  have hstep : ∀ e, (A.fin e).toFun (σ e) ≤
      (A.fin e).toFun (projOff (A.found e) * σ e * projOff (A.found e)) +
        ENNReal.ofReal (2 * √(t e * x e)) := fun e =>
    (absDiff_le_iff.mp (absDiff_test_compress_le (A.fin e) _ (projOff_conjTranspose _)
      (projOff_mul_self _) (hσ e))).1
  have hcs : ∑ e, √(t e * x e) ≤ √(∑ e, x e) := by
    calc ∑ e, √(t e * x e) = ∑ e, √(t e) * √(x e) :=
          Finset.sum_congr rfl fun e _ => Real.sqrt_mul (ht0 e) _
      _ ≤ √(∑ e, √(t e) ^ 2) * √(∑ e, √(x e) ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = √(∑ e, t e) * √(∑ e, x e) := by
          simp only [Real.sq_sqrt (ht0 _), Real.sq_sqrt (hx0 _)]
      _ ≤ 1 * √(∑ e, x e) := by
          gcongr
          exact Real.sqrt_le_one.mpr htsum
      _ = √(∑ e, x e) := one_mul _
  have hhit : qHitPr B A = ENNReal.ofReal (∑ e, x e) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun e _ => hx0 e]
    rfl
  calc qUnpredPr false B A = ∑ e, (A.fin e).toFun (σ e) := by simp [qUnpredPr, σ]
    _ ≤ ∑ e, ((A.fin e).toFun (projOff (A.found e) * σ e * projOff (A.found e)) +
        ENNReal.ofReal (2 * √(t e * x e))) := Finset.sum_le_sum fun e _ => hstep e
    _ = qUnpredPr true B A + ENNReal.ofReal (2 * ∑ e, √(t e * x e)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum,
          ENNReal.ofReal_sum_of_nonneg fun e _ => by positivity]
        simp [qUnpredPr, σ]
    _ ≤ qUnpredPr true B A + 2 * qHitPr B A ^ (1 / 2 : ℝ) := by
        gcongr ?_ + ?_
        · exact le_rfl
        rw [hhit, ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun e _ => hx0 e)
          (by norm_num), ← Real.sqrt_eq_rpow, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
          ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-- A bound `p` on the probability of finding the challenge makes the challenger
`(1, 2 √p)`-quantum-list unpredictable. -/
theorem qListUnpred_one_of_hitPr_le (B : SubInstrument R R C) (A : QListAdv R C) {p : ℝ≥0∞}
    (h : qHitPr B A ≤ p) : QListUnpred B A 1 (2 * p ^ (1 / 2 : ℝ)) := by
  unfold QListUnpred
  rw [one_mul]
  exact (qUnpredPr_false_le B A).trans (by gcongr)

end Game

/-! ## Challengers drawn from a classical law -/

section Sample

variable {R C : Type} [Fintype R] [DecidableEq R] [Fintype C]

open Classical in
/-- A challenge drawn from `μ` independently of the joint state is found with probability at
most `δ` when each basis state lies in `A.found e` with `μ`-probability at most `δ`. -/
theorem qHitPr_sampleLaw_le (μ : C → ℝ≥0) (hμ : ∑ e, μ e = 1) (A : QListAdv R C) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ : ∀ y, ∑ e, (μ e : ℝ) * (if y ∈ A.found e then 1 else 0) ≤ δ) :
    qHitPr (sampleLaw μ hμ) A ≤ ENNReal.ofReal δ := by
  have hdiag : ∀ y, 0 ≤ (A.init y y).re := fun y =>
    (Complex.nonneg_iff.mp (A.init_psd.diag_nonneg (i := y))).1
  have hterm : ∀ e, ((1 - projOff (A.found e)) * (sampleLaw μ hμ).branch e A.init).trace.re =
      (μ e : ℝ) * ∑ y, if y ∈ A.found e then (A.init y y).re else 0 := by
    intro e
    rw [trace_re_one_sub_projOff_mul, sampleLaw_branch, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  have hreal : ∑ e, (μ e : ℝ) * (∑ y, if y ∈ A.found e then (A.init y y).re else 0) ≤ δ := by
    calc _ = ∑ y, (∑ e, (μ e : ℝ) * (if y ∈ A.found e then 1 else 0)) * (A.init y y).re := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun e _ => ?_
            split_ifs <;> simp
      _ ≤ ∑ y, δ * (A.init y y).re :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hδ y) (hdiag y)
      _ = δ * A.init.trace.re := by
          rw [← Finset.mul_sum, Matrix.trace, Complex.re_sum]
          rfl
      _ ≤ δ := mul_le_of_le_one_right hδ0 A.init_tr
  unfold qHitPr
  rw [← ENNReal.ofReal_sum_of_nonneg fun e _ =>
    trace_re_one_sub_projOff_mul_nonneg _ ((sampleLaw μ hμ).posSemidef_branch_apply e A.init_psd)]
  exact ENNReal.ofReal_le_ofReal (by simpa only [hterm] using hreal)

open Classical in
/-- A challenger drawn from a classical law that puts mass at most `δ` on the challenges in
each list is `(1, 2 √δ)`-quantum-list unpredictable. -/
theorem qListUnpred_sampleLaw (μ : C → ℝ≥0) (hμ : ∑ e, μ e = 1) (A : QListAdv R C) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ : ∀ y, ∑ e, (μ e : ℝ) * (if y ∈ A.found e then 1 else 0) ≤ δ) :
    QListUnpred (sampleLaw μ hμ) A 1 (2 * ENNReal.ofReal δ ^ (1 / 2 : ℝ)) :=
  qListUnpred_one_of_hitPr_le _ A (qHitPr_sampleLaw_le μ hμ A δ hδ0 hδ)

open Classical in
/-- A uniform challenge in `Fin n` against lists of at most `L` entries is
`(1, 2 √(L / n))`-quantum-list unpredictable. -/
theorem qListUnpred_unifLaw {n : ℕ} [NeZero n] (A : QListAdv R (Fin n)) (L : ℕ)
    (hL : ∀ y, (Finset.univ.filter fun e => y ∈ A.found e).card ≤ L) :
    QListUnpred (sampleLaw (unifLaw n) unifLaw_sum) A 1
      (2 * ENNReal.ofReal ((L : ℝ) / n) ^ (1 / 2 : ℝ)) := by
  refine qListUnpred_sampleLaw _ _ A _ (by positivity) fun y => ?_
  have h : ∑ e : Fin n, ((unifLaw n e : ℝ≥0) : ℝ) * (if y ∈ A.found e then 1 else 0) =
      (n : ℝ)⁻¹ * ((Finset.univ.filter fun e => y ∈ A.found e).card : ℝ) := by
    simp only [unifLaw, NNReal.coe_inv, NNReal.coe_natCast, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_comm]
  rw [h, div_eq_inv_mul]
  gcongr
  exact_mod_cast hL y

end Sample

/-! ## The hybrid over the aborts -/

section Hybrid

/-- **The abort hybrid.** A chain of games whose consecutive acceptances satisfy
`gᵢ ≤ γ gᵢ₊₁ + εᵢ`, as for the games that insert the measure-and-abort step at one more
signing query, gives `g₀ ≤ γ^Q g_Q + ∑_{i < Q} γ^i εᵢ`. -/
theorem abort_hybrid_le (g ε : ℕ → ℝ≥0∞) (γ : ℝ≥0∞) (Q : ℕ)
    (h : ∀ i < Q, g i ≤ γ * g (i + 1) + ε i) :
    g 0 ≤ γ ^ Q * g Q + ∑ i ∈ Finset.range Q, γ ^ i * ε i := by
  induction Q generalizing g ε with
  | zero => simp
  | succ Q ih =>
    have h1 := ih (fun i => g (i + 1)) (fun i => ε (i + 1)) fun i hi => h (i + 1) (by omega)
    calc g 0 ≤ γ * g 1 + ε 0 := h 0 (by omega)
      _ ≤ γ * (γ ^ Q * g (Q + 1) + ∑ i ∈ Finset.range Q, γ ^ i * ε (i + 1)) + ε 0 := by
          gcongr
      _ = γ ^ (Q + 1) * g (Q + 1) + ∑ i ∈ Finset.range (Q + 1), γ ^ i * ε i := by
          have hs : ∀ i, γ * (γ ^ i * ε (i + 1)) = γ ^ (i + 1) * ε (i + 1) := fun i => by ring
          rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
          simp only [hs]
          ring

/-- The abort hybrid for `1 ≤ γ`: `g₀ ≤ γ^Q (g_Q + ∑_{i < Q} εᵢ)`. -/
theorem abort_hybrid_le_of_one_le (g ε : ℕ → ℝ≥0∞) {γ : ℝ≥0∞} (hγ : 1 ≤ γ) (Q : ℕ)
    (h : ∀ i < Q, g i ≤ γ * g (i + 1) + ε i) :
    g 0 ≤ γ ^ Q * (g Q + ∑ i ∈ Finset.range Q, ε i) := by
  calc g 0 ≤ γ ^ Q * g Q + ∑ i ∈ Finset.range Q, γ ^ i * ε i := abort_hybrid_le g ε γ Q h
    _ ≤ γ ^ Q * g Q + ∑ i ∈ Finset.range Q, γ ^ Q * ε i := by
        gcongr with i hi
        exact (Finset.mem_range.mp hi).le
    _ = γ ^ Q * (g Q + ∑ i ∈ Finset.range Q, ε i) := by rw [mul_add, Finset.mul_sum]

end Hybrid

end CatCrypt.Quantum.QROM
