/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.ListUnpred

/-!
# Hit probabilities of the quantum-list unpredictability game

The probability that the membership measurement of the quantum-list unpredictability game finds
the challenge (`qHitPr`) is the value at the adversary's state of `hitAt`, which is defined at
every positive semidefinite input. This file collects the facts about it that a proof of
unpredictability by game hops uses.

* A coarser membership test finds the challenge at least as often
  (`qHitPr_le_of_found_subset`): the specification's proof of Lemma 10.52 replaces the test of
  the whole challenge by the test of one of its components.
* A challenger that first draws classical coins `w` from a law `μ` and then runs `K w` has
  the `μ`-average of the hit probabilities of the `K w` (`hitAt_bind_sampleLaw`). A hop
  that changes the law of the coins is therefore a classical hop with the distinguisher that
  outputs `1` with the hit probability of `K w`.
* The hit probability at an input of trace at most `1` is at most `1` (`hitAt_le_one`).
* A chain of challengers, each `(γ, εᵢ)`-quantum-list unpredictable, in which the game with the
  membership measurement at step `i` is the game without it at step `i + 1`, satisfies the
  bound of the abort hybrid (`qUnpredPr_le_of_qListUnpred_chain`).

## Main definitions

* `hitAt` — the probability that the membership measurement finds the challenge, at an input
* `QListAdv.withFound` — the adversary with another membership test
* `pmfLaw` — a probability mass function on a finite type as a law of total mass `1`

## Main results

* `qHitPr_le_of_found_subset`, `hitAt_bind_sampleLaw`, `hitAt_le_one`
* `qUnpredPr_le_of_qListUnpred_chain`

## References

* FAEST v3.0 specification, Section 10.11: Definition 10.47, Lemma 10.52, Theorem 10.53
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Quantum.ReactiveUC
open _root_.Quantum

noncomputable section

namespace CatCrypt.Quantum.QROM

/-! ## Laws from probability mass functions -/

section Law

variable {W : Type} [Fintype W]

/-- A probability mass function on a finite type as a law of total mass `1`. -/
def pmfLaw (p : PMF W) : W → ℝ≥0 := fun w => (p w).toNNReal

omit [Fintype W] in
/-- The law `pmfLaw p` at `w` is `p w`. -/
theorem coe_pmfLaw (p : PMF W) (w : W) : (pmfLaw p w : ℝ≥0∞) = p w := by
  simp [pmfLaw, ENNReal.coe_toNNReal (p.apply_ne_top w)]

theorem pmfLaw_sum (p : PMF W) : ∑ w, pmfLaw p w = 1 := by
  apply ENNReal.coe_injective
  push_cast
  simp only [coe_pmfLaw]
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  exact h

end Law

/-! ## The hit probability at an input -/

section Hit

variable {R C W : Type} [Fintype R] [DecidableEq R] [Fintype C] [Fintype W]

/-- The probability that the membership measurement, with the basis states `found e` holding
the challenge `e`, finds the challenge drawn by `B` at the input `ρ`. -/
def hitAt (B : SubInstrument R R C) (found : C → Set R) (ρ : Matrix R R ℂ) : ℝ≥0∞ :=
  ∑ e, ENNReal.ofReal ((1 - projOff (found e)) * B.branch e ρ).trace.re

/-- The adversary `A` with the membership test `found` in place of its own. -/
def QListAdv.withFound (A : QListAdv R C) (found : C → Set R) : QListAdv R C :=
  { A with found := found }

/-- The weight that `1 − P`, for the projector `P` onto the basis states outside `T`, gives a
positive semidefinite matrix is monotone in `T`. -/
theorem trace_re_one_sub_projOff_mul_mono {T T' : Set R} (h : T ⊆ T') {M : Matrix R R ℂ}
    (hM : M.PosSemidef) :
    ((1 - projOff T) * M).trace.re ≤ ((1 - projOff T') * M).trace.re := by
  classical
  rw [trace_re_one_sub_projOff_mul, trace_re_one_sub_projOff_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  have hd : 0 ≤ (M y y).re := (Complex.nonneg_iff.mp (hM.diag_nonneg (i := y))).1
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h h1) h2
  · exact hd
  · exact le_rfl

/-- A coarser membership test finds the challenge at least as often. -/
theorem hitAt_le_of_found_subset (B : SubInstrument R R C) {found found' : C → Set R}
    (h : ∀ e, found e ⊆ found' e) {ρ : Matrix R R ℂ} (hρ : ρ.PosSemidef) :
    hitAt B found ρ ≤ hitAt B found' ρ := by
  unfold hitAt
  refine Finset.sum_le_sum fun e _ => ENNReal.ofReal_le_ofReal ?_
  exact trace_re_one_sub_projOff_mul_mono (h e) (B.posSemidef_branch_apply e hρ)

/-- **The coarse membership test.** Replacing the membership test of the adversary by a coarser
one does not lower the probability of finding the challenge. -/
theorem qHitPr_le_of_found_subset (B : SubInstrument R R C) (A : QListAdv R C)
    {found' : C → Set R} (h : ∀ e, A.found e ⊆ found' e) :
    qHitPr B A ≤ qHitPr B (A.withFound found') :=
  hitAt_le_of_found_subset B h A.init_psd

/-- The hit probability of a challenger that draws coins `w` from the law `μ` and then runs
`K w` is the `μ`-average of the hit probabilities of the `K w`. -/
theorem hitAt_bind_sampleLaw (μ : W → ℝ≥0) (hμ : ∑ w, μ w = 1) (K : W → SubInstrument R R C)
    (found : C → Set R) {ρ : Matrix R R ℂ} (hρ : ρ.PosSemidef) :
    hitAt ((sampleLaw μ hμ).bind K) found ρ = ∑ w, (μ w : ℝ≥0∞) * hitAt (K w) found ρ := by
  classical
  have hterm : ∀ e, ((1 - projOff (found e)) * ((sampleLaw μ hμ).bind K).branch e ρ).trace.re =
      ∑ w, (μ w : ℝ) * ((1 - projOff (found e)) * (K w).branch e ρ).trace.re := by
    intro e
    simp only [SubInstrument.bind, DSubInstrument.branch_bind_apply, tsum_fintype,
      sampleLaw_branch, map_smul, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hnn : ∀ e w, 0 ≤ (μ w : ℝ) * ((1 - projOff (found e)) * (K w).branch e ρ).trace.re :=
    fun e w => mul_nonneg (NNReal.coe_nonneg _)
      (trace_re_one_sub_projOff_mul_nonneg _ ((K w).posSemidef_branch_apply e hρ))
  unfold hitAt
  simp only [hterm]
  rw [Finset.sum_congr rfl fun e _ => ENNReal.ofReal_sum_of_nonneg fun w _ => hnn e w]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  

/-- The hit probability at an input of trace at most `1` is at most `1`. -/
theorem hitAt_le_one (B : SubInstrument R R C) (found : C → Set R) {ρ : Matrix R R ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace.re ≤ 1) : hitAt B found ρ ≤ 1 := by
  classical
  have hle : ∀ e, ((1 - projOff (found e)) * B.branch e ρ).trace.re ≤ (B.branch e ρ).trace.re := by
    intro e
    have h := trace_re_one_sub_projOff_mul_mono (T := found e) (T' := Set.univ)
      (Set.subset_univ _) (B.posSemidef_branch_apply e hρ)
    refine h.trans ?_
    rw [trace_re_one_sub_projOff_mul]
    simp [Matrix.trace]
  have hsum : ∑ e, (B.branch e ρ).trace.re ≤ 1 := by
    have := B.tsum_trace_re_le hρ
    rw [tsum_fintype] at this
    exact this.trans htr
  calc hitAt B found ρ ≤ ∑ e, ENNReal.ofReal (B.branch e ρ).trace.re :=
        Finset.sum_le_sum fun e _ => ENNReal.ofReal_le_ofReal (hle e)
    _ = ENNReal.ofReal (∑ e, (B.branch e ρ).trace.re) :=
        (ENNReal.ofReal_sum_of_nonneg fun e _ =>
          B.trace_re_branch_apply_nonneg e hρ).symm
    _ ≤ 1 := by simpa using hsum

end Hit

/-! ## Chains of unpredictable challengers -/

section Chain

variable {R C : Type} [Fintype R] [DecidableEq R] [Fintype C]

/-- **The abort hybrid over unpredictable challengers.** If the challenger `B i` is
`(γ, ε i)`-quantum-list unpredictable against `A i` for `i < Q`, and the game with the
membership measurement at step `i` accepts as the game without it at step `i + 1`, then the
first game accepts with probability at most `γ^Q` times the last plus `∑_{i < Q} γ^i εᵢ`. -/
theorem qUnpredPr_le_of_qListUnpred_chain (B : ℕ → SubInstrument R R C) (A : ℕ → QListAdv R C)
    (γ : ℝ≥0∞) (ε : ℕ → ℝ≥0∞) (Q : ℕ) (hU : ∀ i < Q, QListUnpred (B i) (A i) γ (ε i))
    (hlink : ∀ i < Q, qUnpredPr true (B i) (A i) = qUnpredPr false (B (i + 1)) (A (i + 1))) :
    qUnpredPr false (B 0) (A 0) ≤
      γ ^ Q * qUnpredPr false (B Q) (A Q) + ∑ i ∈ Finset.range Q, γ ^ i * ε i :=
  abort_hybrid_le (fun i => qUnpredPr false (B i) (A i)) ε γ Q fun i hi =>
    (hU i hi).trans_eq (by rw [hlink i hi])

end Chain

end CatCrypt.Quantum.QROM
