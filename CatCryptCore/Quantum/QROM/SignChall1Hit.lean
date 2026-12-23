/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.ListUnpredHit

/-!
# Hit probability of a measurement after a prefix instrument

The hit probability of a membership measurement run after a prefix instrument is additive over
the outcomes of the prefix: the weight `preMass` of an outcome, the hit probability of the
measurement as the acceptance probability of a test, and the sum over the outcomes
(`hitAt_bind`). A subprobability on any type is a law on `Option` (`restPMFT`).

## Main definitions

* `restPMFT` — a subprobability on any type as a law on `Option`
* `preMass` — the weight of an outcome of the prefix
* `hitTest` — the membership test of a set

## Main results

* `hitAt_eq_accept` — the hit probability as an acceptance probability
* `hitAt_bind` — the hit probability after a prefix is the sum over its outcomes
* `hitAt_le_preMass` — the hit probability is at most the weight of the outcome

## References

* FAEST v3.0 specification, Section 10.11: Lemma 10.52
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Quantum.ReactiveUC CatCrypt.Quantum.QROM
open _root_.Quantum
open CatCrypt.Core CatCrypt.Prob

noncomputable section

namespace CatCrypt.Quantum.QROM.SignChall1Hit

/-- The sum over `Option E` of `Option.elim a p` is `a` plus the sum of `p`. -/
theorem tsum_option_elim {E : Type} (a : ℝ≥0∞) (p : E → ℝ≥0∞) :
    ∑' o : Option E, o.elim a p = a + ∑' e, p e := by
  rw [tsum_eq_add_tsum_ite none]
  congr 1
  have h := (Option.some_injective E).tsum_eq
    (f := fun o : Option E => if o = none then 0 else o.elim a p) (by
      intro o ho
      cases o with
      | none => simp at ho
      | some e => exact ⟨e, rfl⟩)
  grind

/-- A subprobability on a type `E` as a law on `Option E`, with the missing mass at `none`. -/
def restPMFT {E : Type} (p : E → ℝ≥0∞) (hp : ∑' e, p e ≤ 1) : PMF (Option E) :=
  ⟨fun o => o.elim (1 - ∑' e, p e) p, by
    refine CompleteLattice.summable.hasSum_iff.mpr ?_
    rw [tsum_option_elim]
    exact tsub_add_cancel_of_le hp⟩

/-- The law `restPMFT` at `some e` is the weight of `e`. -/
@[simp]
theorem restPMFT_some {E : Type} (p : E → ℝ≥0∞) (hp : ∑' e, p e ≤ 1) (e : E) :
    restPMFT p hp (some e) = p e :=
  rfl

section Hit

variable {R C E : Type} [Fintype R] [DecidableEq R] [Fintype C]

/-- The weight of the outcome `e` of the prefix `Pre` at the input `ρ`. -/
def preMass (Pre : SubInstrument R R E) (ρ : Matrix R R ℂ) (e : E) : ℝ≥0∞ :=
  ENNReal.ofReal (Pre.branch e ρ).trace.re

omit [DecidableEq R] in
/-- The weights of the outcomes of a prefix at an input of trace at most `1` sum to at most
`1`. -/
theorem tsum_preMass_le (Pre : SubInstrument R R E) {ρ : Matrix R R ℂ} (hρ : ρ.PosSemidef)
    (htr : ρ.trace.re ≤ 1) : ∑' e, preMass Pre ρ e ≤ 1 :=
  (tsum_ofReal_trace_le Pre hρ).trans (ENNReal.ofReal_le_one.mpr htr)

/-- The membership measurement of the set `T` as a test: the weight of the basis states in `T`. -/
def hitTest (T : Set R) : QTest R where
  toFun M := ENNReal.ofReal ((1 - projOff T) * M).trace.re
  map_tsum M hM hs := by
    let L : Matrix R R ℂ →ₗ[ℂ] ℂ :=
      (Matrix.traceLinearMap R ℂ ℂ).comp (LinearMap.mulLeft ℂ (1 - projOff T))
    have hsum := linearMap_summable L hs
    have hre := Complex.reCLM.map_tsum hsum
    have h := linearMap_map_tsum L hs
    simp only [Complex.reCLM_apply, L, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      Matrix.traceLinearMap_apply] at h hre
    rw [h, hre]
    exact ENNReal.ofReal_tsum_of_nonneg (fun i => trace_re_one_sub_projOff_mul_nonneg _ (hM i))
      (Complex.reCLM.summable hsum)
  map_smul t M hM := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      ENNReal.ofReal_mul (NNReal.coe_nonneg t), ENNReal.ofReal_coe_nnreal]
  le_trace M hM := by
    refine ENNReal.ofReal_le_ofReal
      ((trace_re_one_sub_projOff_mul_mono (Set.subset_univ T) hM).trans ?_)
    rw [trace_re_one_sub_projOff_mul]
    simp [Matrix.trace]

/-- The hit probability is the acceptance of the membership tests. -/
theorem hitAt_eq_accept (B : SubInstrument R R C) (found : C → Set R) (ρ : Matrix R R ℂ) :
    hitAt B found ρ = accept B (fun c => hitTest (found c)) ρ := by
  rw [hitAt, accept, tsum_fintype]
  rfl

/-- **The hit probability after a prefix** is the sum over the outcomes of the prefix of the hit
probabilities at the branches. -/
theorem hitAt_bind (Pre : SubInstrument R R E) (K : E → SubInstrument R R C)
    (found : C → Set R) {ρ : Matrix R R ℂ} (hρ : ρ.PosSemidef) :
    hitAt (Pre.bind K) found ρ = ∑' e, hitAt (K e) found (Pre.branch e ρ) := by
  rw [hitAt_eq_accept, accept_bind _ _ _ hρ, accept]
  simp only [hitAt_eq_accept]
  rfl

/-- The hit probability at a branch of the prefix is at most the weight of the branch. -/
theorem hitAt_le_preMass (Pre : SubInstrument R R E) (K : SubInstrument R R C)
    (found : C → Set R) {ρ : Matrix R R ℂ} (hρ : ρ.PosSemidef) (e : E) :
    hitAt K found (Pre.branch e ρ) ≤ preMass Pre ρ e := by
  rw [hitAt_eq_accept, accept]
  exact (tsum_le_tsum fun c => (hitTest (found c)).le_trace _
    (K.posSemidef_branch_apply c (Pre.posSemidef_branch_apply e hρ))).trans
    (tsum_ofReal_trace_le K (Pre.posSemidef_branch_apply e hρ))

end Hit

end CatCrypt.Quantum.QROM.SignChall1Hit
