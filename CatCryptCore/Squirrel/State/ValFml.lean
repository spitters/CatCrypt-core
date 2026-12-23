/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.Semantics

/-!
# Formulas of the valuation

A local formula that reads only the valuation of the names, `fun ν _ _ => b ν`, fails in a run
only when the valuation drawn at the start fails `b`. It holds except with the fraction of the
valuations at which `b` is false.

## Main results

* `valFailFrac` — the fraction of the valuations at which a condition fails.
* `SqHoldsHS.of_val` — a formula of the valuation holds except with the fraction of the
  valuations that fail it.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig}

/-- The fraction of the valuations of the names at which `b` is false. -/
noncomputable def valFailFrac (b : NameVal N → Bool) : ℝ≥0∞ :=
  ((Finset.univ.filter fun ν => b ν = false).card : ℝ≥0∞) / Fintype.card (NameVal N)

/-- **A formula of the valuation.** The local formula `fun ν _ _ => b ν` holds at every entry of
the run of a protocol with cells, except with the fraction of the valuations at which `b` is
false. -/
theorem SqHoldsHS.of_val (P : SqProtoS N F A C) (b : NameVal N → Bool) :
    SqHoldsHS P (fun ν _ _ => b ν) fun _ _ => valFailFrac b := by
  intro ζ Z
  rw [P.prBad_sysS_eq (fun s => locBadH (fun ν _ _ => b ν) (s.1, s.2.1))
    (fun o => by cases o <;> rfl) Z]
  have hν : ∀ ν : NameVal N, prBad (P.stepSys ν)
      (fun t => locBadH (fun ν _ _ => b ν) (some ν, t.1)) Z ≤ if b ν = false then 1 else 0 := by
    intro ν
    cases hb : b ν
    · simp only [ite_true]
      unfold prBad
      exact prTrue_le_one _ _
    · have hf : ∀ h : SqHist F A, locBadH (fun ν _ _ => b ν) (some ν, h) = false := by
        intro h
        simp [locBadH, hb]
      simp only [hf, prBad_false]
      simp
  calc ∑ ν : NameVal N, (Fintype.card (NameVal N) : ℝ≥0∞)⁻¹ *
        prBad (P.stepSys ν) (fun t => locBadH (fun ν _ _ => b ν) (some ν, t.1)) Z
      ≤ ∑ ν : NameVal N, (Fintype.card (NameVal N) : ℝ≥0∞)⁻¹ *
        (if b ν = false then 1 else 0) :=
        Finset.sum_le_sum fun ν _ => mul_le_mul_right (hν ν) _
    _ = _ := by
      rw [valFailFrac, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_one, div_eq_mul_inv, mul_comm]

end CatCrypt.Crypto.SquirrelLogic
