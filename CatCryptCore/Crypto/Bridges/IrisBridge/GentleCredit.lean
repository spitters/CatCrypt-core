/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Bridges.IrisBridge.QuantumSep
public import CatCryptCore.Crypto.Bridges.IrisBridge.ErrorCredit
public import CatCryptCore.Quantum.QFBridge
public import QuantumFoundations.GentleMeasurement

/-!
# Gentle observation, paid in error credits

The graded quantum conditioning law: a projective observation whose
outcome is `(1-ε)`-certain discards at most `ε` of the state's mass, and
the discarded mass is **paid for from the error-credit supply** of
`ErrorCredit.lean` — Eris's "spend `↯ε` to exclude an `ε`-probability
event", with the event being the unlikely measurement branch.

## The grade is the trace deficit

`obsDeficit P ρ` — the trace mass lost by conditioning `ρ` on the likely
branch of the projective measurement `P` — is exactly the deficit
functional that `CatCrypt.Quantum.ApproxRelational` grades quantum
sub-couplings by (the quantum counterpart of the classical summed
pointwise deficit). The proved facts:

* `obsDeficit_eq_complement` — the deficit is the complement mass
  `tr((1-P)ρ)`, hence nonnegative (`obsDeficit_nonneg`)
* `obsDeficit_le` — a `(1-ε)`-certain observation has deficit `≤ ε`
  (`Projector.complement_trace_le`)
* `measureProj_false_trace_le` — the discarded branch carries mass `≤ ε`
  (`complement_sandwich_trace_le`)
* `obsDeficit_seq` — sequential observations **add** their deficits
  (telescoping; the grade arithmetic that matches `↯`-credit splitting
  along `ec_split`)
* `gentle_local_frame` / `gentle_local_deficit` — observing the *local*
  component of a `⊗ₖ`-product leaves the frame **exactly** intact and
  charges only the local deficit: gentleness composes with the `⊛q` frame
  discipline of `QuantumSep.lean`
* `ec_pay_observation` — the credit rule: `ec_supply (ε + εs) ∗ ↯ε`
  updates to `ec_supply εs` carrying the pure fact that the observation's
  deficit is at most `ε`. Spent credits cover discarded quantum mass.

## Main results

* `obsDeficit_eq_complement`, `obsDeficit_le`, `obsDeficit_seq`: the deficit of an observation is
  the complement mass, is at most `ε` for a `(1-ε)`-certain observation, and adds under sequencing.
* `gentle_local_frame`, `gentle_local_deficit`: observing one factor of a product leaves the
  frame intact and charges only the local deficit.
* `ec_pay_observation`: error credits pay for the discarded mass of an observation.

## Deficit and disturbance

The credits pay for **discarded mass** (the trace deficit). The trace-*norm*
disturbance bound of the gentle measurement lemma (`‖ρ - PρP‖₁ ≤ 2√ε`,
Winter 1999 / Wilde Lemma 9.4.1) is
`Quantum.GentleMeasurement.gentle_measurement` of QuantumFoundations; the results here
use only the trace deficit.

## References

* Aguirre, Haselwarter, de Medeiros, Li, Gregersen, Tassarotti, Birkedal, *Error
  Credits* (Eris), ICFP 2024, doi:10.1145/3674635 (credits spent on excluded
  outcomes; here on discarded quantum mass)
* Winter 1999; Wilde, *Quantum Information Theory*, Lemma 9.4.1 (gentle
  measurement); Zhou et al., LICS 2021 (the frame discipline)
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.IrisBridge

open CatCrypt.Quantum CatCrypt.Quantum.TensorProduct
open CatCrypt.Quantum.GentleMeasurement
open Matrix
open Iris
open scoped ComplexOrder

/-! ## The two-outcome projective instrument -/

/-! ## The deficit functional (the grade) -/

/-- The trace mass lost by conditioning on the likely branch — the
quantum grade, matching `ApproxRelational`'s deficit functional. -/
noncomputable def obsDeficit {d : ℕ} (P : Projector d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ρ.trace.re - (P.val * ρ * P.val).trace.re

/-- The deficit is the complement mass. -/
theorem obsDeficit_eq_complement {d : ℕ} (P : Projector d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    obsDeficit P ρ = ((1 - P.val) * ρ).trace.re := by
  unfold obsDeficit
  have h := P.toQF.trace_PρP_eq ρ
  rw [Projector.toQF_val] at h
  rw [h, Matrix.sub_mul, one_mul, Matrix.trace_sub, Complex.sub_re]

/-- Conditioning never gains mass. -/
theorem obsDeficit_nonneg {d : ℕ} (P : Projector d)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ obsDeficit P ρ := by
  rw [obsDeficit_eq_complement]
  have h := P.toQF.trace_QρQ_eq ρ
  rw [Projector.toQF_val] at h
  rw [← h]
  exact trace_re_nonneg_of_psd (P.toQF.QρQ_psd ρ hρ)

/-- **The graded conditioning bound**: a `(1-ε)`-certain observation has
deficit at most `ε`. -/
theorem obsDeficit_le {d : ℕ} (P : Projector d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (htr : ρ.trace = 1) (ε : ℝ)
    (h_meas : (P.val * ρ).trace.re ≥ 1 - ε) :
    obsDeficit P ρ ≤ ε := by
  rw [obsDeficit_eq_complement]
  exact P.toQF.complement_trace_le ρ htr ε h_meas

/-- The discarded branch carries mass at most `ε`. -/
theorem measureProj_false_trace_le {d : ℕ} (P : Projector d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (htr : ρ.trace = 1) (ε : ℝ)
    (h_meas : (P.val * ρ).trace.re ≥ 1 - ε) :
    ((measureProj P).branch false ρ).trace.re ≤ ε := by
  rw [measureProj_branch_false]
  exact _root_.Quantum.GentleMeasurement.complement_sandwich_trace_le P.toQF ρ htr ε h_meas

/-- **Grade additivity**: sequential observations add their deficits
(telescoping) — the arithmetic that matches credit splitting `ec_split`. -/
theorem obsDeficit_seq {d : ℕ} (P₁ P₂ : Projector d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ρ.trace.re -
        (P₂.val * (P₁.val * ρ * P₁.val) * P₂.val).trace.re =
      obsDeficit P₁ ρ + obsDeficit P₂ (P₁.val * ρ * P₁.val) := by
  unfold obsDeficit
  ring

/-! ## Gentleness composes with the `⊛q` frame -/

/-- Observing the local component of a product leaves the frame **exactly**
intact — even when the observation is not certain. -/
theorem gentle_local_frame {d e : ℕ} (P : Projector d)
    (ρ₁ : Matrix (Fin d) (Fin d) ℂ) (ρ₂ : Matrix (Fin e) (Fin e) ℂ) :
    (localOp₁ (d₂ := e) (measureProj P)
        (measureProj_branch_isCPMap P)).branch true
        (CatCrypt.Quantum.TensorProduct.kronecker ρ₁ ρ₂) =
      CatCrypt.Quantum.TensorProduct.kronecker (P.val * ρ₁ * P.val) ρ₂ := by
  rw [localOp₁_kronecker, measureProj_branch_true]

/-- Observing the local component charges only the **local** deficit: the
frame contributes none. -/
theorem gentle_local_deficit {d e : ℕ} (P : Projector d)
    (ρ₁ : Matrix (Fin d) (Fin d) ℂ) (ρ₂ : Matrix (Fin e) (Fin e) ℂ)
    (htr₂ : ρ₂.trace = 1) :
    (CatCrypt.Quantum.TensorProduct.kronecker ρ₁ ρ₂).trace.re -
        ((localOp₁ (d₂ := e) (measureProj P)
          (measureProj_branch_isCPMap P)).branch true
            (CatCrypt.Quantum.TensorProduct.kronecker ρ₁ ρ₂)).trace.re =
      obsDeficit P ρ₁ := by
  rw [gentle_local_frame, TensorProduct.trace_kronecker,
    TensorProduct.trace_kronecker, htr₂, mul_one,
    mul_one]
  rfl

/-- The `⊛q`-form: gentle local observation preserves the split, with the
conditioned local component and the *same* frame state. -/
theorem qSep_gentle_local {d e : ℕ} {Pa : QAssn d} {Q : QAssn e}
    (P : Projector d)
    {ρ : Matrix (Fin (d * e)) (Fin (d * e)) ℂ}
    (h : (Pa ⊛q Q) ρ) :
    ((fun ρ₁' => ∃ ρ₁, ρ₁.PosSemidef ∧ Pa ρ₁ ∧
        ρ₁' = P.val * ρ₁ * P.val) ⊛q Q)
      ((localOp₁ (d₂ := e) (measureProj P)
        (measureProj_branch_isCPMap P)).branch true ρ) := by
  obtain ⟨ρ₁, ρ₂, h₁, h₂, rfl, hPm, hQm⟩ := h
  rw [gentle_local_frame]
  have hpsd : (P.val * ρ₁ * P.val).PosSemidef := by
    have h := h₁.mul_mul_conjTranspose_same P.val
    rwa [P.self_adjoint] at h
  exact ⟨P.val * ρ₁ * P.val, ρ₂, hpsd, h₂, rfl, ⟨ρ₁, h₁, hPm, rfl⟩, hQm⟩

/-! ## The credit rule -/

/-- **Gentle observation, paid in credits**: spending `↯ε` from the supply
covers an observation whose deficit is at most `ε` — the discarded quantum
mass is accounted against the credit supply, Eris-style. -/
theorem ec_pay_observation {GF : BundledGFunctors} [ErrGS GF] {d : ℕ}
    (P : Projector d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (htr : ρ.trace = 1) (ε εs : ErrCredit)
    (h_meas : (P.val * ρ).trace.re ≥ 1 - (ε : ℝ)) :
    ec_supply (ε + εs) ∗ ↯ ε ⊢@{IProp GF}
      |==> (ec_supply εs ∗ ⌜obsDeficit P ρ ≤ (ε : ℝ)⌝) := by
  iintro ⟨H1, H2⟩
  ihave H := ec_decrease_supply (GF := GF) (ε := ε) (εs := εs) $$ H1
  ispecialize H $$ H2
  imod H with H
  imodintro
  isplitl [H]
  · iexact H
  · ipureintro
    exact obsDeficit_le P ρ htr (ε : ℝ) h_meas

end CatCrypt.Crypto.IrisBridge
