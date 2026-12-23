/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.BehavioralLift
public import CatCryptCore.Quantum.QROM.QSearch

/-!
# A classical hop under a quantum test

A quantum test consumes classical data `x : X` and accepts with a Born probability
`acc x ≤ 1`. When the data is drawn from `D₀` or from `D₁`, the gap between the two
expected acceptance probabilities is the advantage of a classical distinguisher between `D₀`
and `D₁`: the Bernoulli guess `accGuess acc`, which outputs `true` with probability `acc x`
on input `x`. A classical indistinguishability bound for this guess therefore bounds the
change of the acceptance probability of the quantum test.

## Main definitions

* `cDistAdv D₀ D₁ g` — the advantage of the classical distinguisher `g` between `D₀` and
  `D₁`
* `accGuess acc hacc` — the Bernoulli guess with acceptance probability `acc`
* `accGuessC acc hacc` — the Bernoulli guess as a computation that leaves the heap unchanged
* `sampleTestTree D` — the one-call game tree that samples `x` from `D` and outputs the
  answer of the adversary to `x`

## Main results

* `absDiff_sdExp_eq_cDistAdv` — the gap of the expected acceptance probabilities is the
  advantage of the Bernoulli guess
* `absDiff_sdExp_le_of_cDistAdv_le` — the classical hop under a quantum test
* `absDiff_sdExp_eq_advantageA` — the same identity with `AdvantageA` of two games that sample
  their output and leave the heap unchanged
* `qDistAdv_eq_cDistAdv` — the advantage of a quantum distinguisher without oracle access
  is the advantage of its Bernoulli guess
* `qGap_sampleTestTree_eq` — for an instrument family `T : X → CPComp d Bool` run from `ρ`,
  the quantum gap of the two sampling trees is the advantage of the Bernoulli guess with the
  Born acceptance probabilities of `T`
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

noncomputable section

namespace CatCrypt.Quantum.QROM

open CatCrypt.Core CatCrypt.Quantum CatCrypt.Prob CatCrypt.Crypto

variable {X : Type}

/-! ## The Bernoulli guess -/

/-- The advantage of the classical distinguisher `g` between the sub-distributions `D₀` and
`D₁`: `|Pr[g(x) = 1 | x ← D₀] - Pr[g(x) = 1 | x ← D₁]|`. -/
def cDistAdv (D₀ D₁ : SDistr X) (g : X → SDistr Bool) : ℝ≥0∞ :=
  absDiff (D₀.bind g (some true)) (D₁.bind g (some true))

/-- The Bernoulli guess with acceptance probability `acc`: on input `x` it outputs `true`
with probability `acc x` and `false` with probability `1 - acc x`. -/
def accGuess (acc : X → ℝ≥0∞) (hacc : ∀ x, acc x ≤ 1) : X → SDistr Bool :=
  fun x => subDistr (fun b => if b then acc x else 1 - acc x) (by
    rw [tsum_bool]
    simp [tsub_add_cancel_of_le (hacc x)])

/-- The Bernoulli guess outputs `true` on `x` with probability `acc x`. -/
@[simp, grind =]
theorem accGuess_true (acc : X → ℝ≥0∞) (hacc : ∀ x, acc x ≤ 1) (x : X) :
    accGuess acc hacc x (some true) = acc x := by
  simp [accGuess, subDistr_some]

/-- Running the Bernoulli guess on a sample of `D` outputs `true` with the expected
acceptance probability `sdExp D acc`. -/
@[simp, grind =]
theorem bind_accGuess_true (D : SDistr X) (acc : X → ℝ≥0∞) (hacc : ∀ x, acc x ≤ 1) :
    D.bind (accGuess acc hacc) (some true) = sdExp D acc := by
  rw [sdistr_bind_apply_some]
  simp [sdExp]

/-- The gap between the expected acceptance probabilities under `D₀` and `D₁` is the
advantage of the Bernoulli guess between `D₀` and `D₁`. -/
theorem absDiff_sdExp_eq_cDistAdv (D₀ D₁ : SDistr X) (acc : X → ℝ≥0∞)
    (hacc : ∀ x, acc x ≤ 1) :
    absDiff (sdExp D₀ acc) (sdExp D₁ acc) = cDistAdv D₀ D₁ (accGuess acc hacc) := by
  simp [cDistAdv]

/-- **Classical hop under a quantum test.** A bound `ε` on the advantage of the Bernoulli
guess between `D₀` and `D₁` bounds the change of the expected acceptance probability of the
test when its input is drawn from `D₁` in place of `D₀`. -/
theorem absDiff_sdExp_le_of_cDistAdv_le {D₀ D₁ : SDistr X} {acc : X → ℝ≥0∞}
    (hacc : ∀ x, acc x ≤ 1) {ε : ℝ≥0∞} (h : cDistAdv D₀ D₁ (accGuess acc hacc) ≤ ε) :
    absDiff (sdExp D₀ acc) (sdExp D₁ acc) ≤ ε := by
  rwa [absDiff_sdExp_eq_cDistAdv D₀ D₁ acc hacc]

/-! ## The Bernoulli guess as a computation -/

/-- The Bernoulli guess as a computation that samples its output from `accGuess acc hacc` and
leaves the heap unchanged. -/
def accGuessC (acc : X → ℝ≥0∞) (hacc : ∀ x, acc x ≤ 1) : X → SPComp Bool :=
  ofSDistrAdv (accGuess acc hacc)

/-- A computation that samples its Boolean output from `g x` outputs `true` with the mass of
`g x` at `true`. -/
theorem prTrue_ofSDistrAdv (g : X → SDistr Bool) (x : X) (h : CatCrypt.Core.Heap) :
    CatCrypt.Crypto.prTrue (ofSDistrAdv g x) h = g x (some true) := by
  simp [CatCrypt.Crypto.prTrue, ofSDistrAdv, sdistr_bind_apply_some, SDistr.pure_apply_some]

/-- A computation that samples `a` from `μ` and leaves the heap unchanged, followed by the
Bernoulli guess, outputs `true` with the expected acceptance probability `sdExp μ acc`. -/
theorem prTrue_bind_accGuessC {c : SPComp X} {μ : SDistr X}
    (hc : ∀ h, c h = μ.bind fun a => SDistr.pure (a, h)) (acc : X → ℝ≥0∞)
    (hacc : ∀ x, acc x ≤ 1) (h : CatCrypt.Core.Heap) :
    CatCrypt.Crypto.prTrue (c.bind (accGuessC acc hacc)) h = sdExp μ acc := by
  rw [prTrue_bind_of_eq_bind hc]
  simp [sdExp, accGuessC, prTrue_ofSDistrAdv]

/-- **Classical hop under a quantum test, game form.** For games `G₀`, `G₁` that sample their
output from `μ₀`, `μ₁` and leave the heap unchanged, the gap between the expected acceptance
probabilities is the advantage of the Bernoulli guess between the two games. -/
theorem absDiff_sdExp_eq_advantageA {G₀ G₁ : SPComp X} {μ₀ μ₁ : SDistr X}
    (h₀ : ∀ h, G₀ h = μ₀.bind fun a => SDistr.pure (a, h))
    (h₁ : ∀ h, G₁ h = μ₁.bind fun a => SDistr.pure (a, h)) (acc : X → ℝ≥0∞)
    (hacc : ∀ x, acc x ≤ 1) :
    absDiff (sdExp μ₀ acc) (sdExp μ₁ acc) = AdvantageA G₀ G₁ (accGuessC acc hacc) := by
  rw [AdvantageA, Advantage, prTrue_bind_accGuessC h₀, prTrue_bind_accGuessC h₁]
  rfl

/-! ## Quantum distinguishers without oracle access -/

section Std

variable {m n w : ℕ} [NeZero n] {ι : Type} [Fintype ι]

/-- A quantum distinguisher without oracle access accepts each input with probability at most
one. -/
theorem qStdAcc_le_one (E : QStdDist ι X m n w) (x : X) : qStdAcc E x ≤ 1 :=
  (Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right' (prTrue_Q_le_one _ _)).trans
    (by simp [ENNReal.mul_inv_le_one])

/-- The advantage of a quantum distinguisher without oracle access is the advantage of the
Bernoulli guess with its acceptance probabilities. -/
theorem qDistAdv_eq_cDistAdv (D₀ D₁ : SDistr X) (E : QStdDist ι X m n w) :
    qDistAdv D₀ D₁ E = cDistAdv D₀ D₁ (accGuess (qStdAcc E) (qStdAcc_le_one E)) :=
  absDiff_sdExp_eq_cDistAdv D₀ D₁ _ _

end Std

/-! ## Instrument families with a classical interface -/

section CP

variable {d : ℕ}

/-- The one-call game tree that samples `x` from `D` and outputs the answer of the adversary
to `x`; it outputs `false` when `D` fails. -/
def sampleTestTree (D : SDistr X) : OracleAdv X Bool Bool :=
  bindD D fun x => .query x .ret

/-- The sampling tree calls the adversary at most once. -/
theorem sampleTestTree_isQueryBound_one (D : SDistr X) : (sampleTestTree D).IsQueryBound 1 := by
  unfold sampleTestTree
  query_bound

/-- The Born acceptance probability of an instrument is at most one. -/
theorem outProb_true_le_one (C : CPComp d Bool) (ρ : DensityMatrix d) :
    C.outProb ρ true ≤ 1 :=
  (le_tsum (C.outProb ρ) true).trans (C.tsum_outProb_le ρ)

/-- Run with the instrument family `T` from `ρ`, the sampling tree accepts with the
`D`-expectation of the Born acceptance probabilities of the `T x`. -/
theorem outProb_interpQ_sampleTestTree (T : X → CPComp d Bool) (ρ : DensityMatrix d)
    (D : SDistr X) :
    (interpQ T (sampleTestTree D)).outProb ρ true = sdExp D fun x => (T x).outProb ρ true := by
  rw [← CPComp.outD_some, outD_interpQ_of_isQueryBound_one T (sampleTestTree_isQueryBound_one D),
    sampleTestTree, outRunD_bindD_true]
  simp [sdExp, outRunD_statelessOracle_query, OracleAdv.outRunD_ret, SDistr.pure_apply_some,
    CPComp.behav, CPComp.outD_some]

/-- **Classical hop under a quantum test, instrument form.** The quantum gap of the sampling
trees of `D₀` and `D₁`, run with `T` from `ρ`, is the advantage of the Bernoulli guess
with the Born acceptance probabilities of `T`. -/
theorem qGap_sampleTestTree_eq (T : X → CPComp d Bool) (ρ : DensityMatrix d)
    (D₀ D₁ : SDistr X) :
    qGap T ρ (sampleTestTree D₀) (sampleTestTree D₁) =
      cDistAdv D₀ D₁ (accGuess (fun x => (T x).outProb ρ true)
        (fun x => outProb_true_le_one (T x) ρ)) := by
  rw [qGap, outProb_interpQ_sampleTestTree, outProb_interpQ_sampleTestTree]
  exact absDiff_sdExp_eq_cDistAdv D₀ D₁ _ _

end CP

end CatCrypt.Quantum.QROM
