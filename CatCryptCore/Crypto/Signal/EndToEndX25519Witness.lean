/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Signal.EndToEndX25519

/-!
# Witness of the Signal stack at the X25519 specification

`signal_extracted_e2e_x25519_spec₁` for the empty set of parties, a schedule that returns at once
and one challenge (`t = 0`, `n = 1`). The hypotheses of the theorem are discharged by its
statement. The terms of `signalExtractedBound₁` that are not the advantage of a reduction are the
sampler distance `4 · Δ25519` of the single challenge and `rounds / |RK|`; at an environment of at
most `2^64` activations their sum is below `1`.

## Main results

* `signal_extracted_e2e_x25519_spec₁_witness` — the statement at this instance, with the
  numeric remainder `4 · signedClampCert.δ + 2^64 / 2^256 < 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Signal.EndToEndX25519

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Messaging
open CatCrypt.Crypto.ECC CatCrypt.Crypto.Signal.DoubleRatchet.ExtractedScheme
open scoped ENNReal NNReal

/-- **`signal_extracted_e2e_x25519_spec₁` at `P = ∅`, `V = Unit`, the schedule that returns at
once, `t = 0` and `n = 1`**, with the numeric remainder of `signalExtractedBound₁` below `1`: the
sampler distance `4 · signedClampCert.δ` of the challenge and `2^64` activations over the `2^256`
chain keys. -/
theorem signal_extracted_e2e_x25519_spec₁_witness :
    type_of% (signal_extracted_e2e_x25519_spec₁ (V := Unit) ∅
      (fun _ => OracleAdv.ret ()) 0 1) ∧
    4 * signedClampCert.δ +
      (2 ^ 64 : ℝ≥0∞) * (Fintype.card (Vector UInt8 32) : ℝ≥0∞)⁻¹ < 1 := by
  refine ⟨signal_extracted_e2e_x25519_spec₁ (V := Unit) ∅ (fun _ => OracleAdv.ret ()) 0 1, ?_⟩
  have h : signedClampCert.δ ≤ (2 ^ 126 : ℝ≥0∞)⁻¹ := Δ25519_le
  rw [card_bytes]
  have h1 : 4 * signedClampCert.δ + (2 ^ 64 : ℝ≥0∞) * ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ ≤
      4 * (2 ^ 126 : ℝ≥0∞)⁻¹ + (2 ^ 64 : ℝ≥0∞) * ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ := by gcongr
  refine h1.trans_lt ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, mul_comm (4 : ℝ≥0∞), mul_comm (2 ^ 64 : ℝ≥0∞),
    ← ENNReal.div_eq_inv_mul, ← ENNReal.div_eq_inv_mul]
  have e : (4 : ℝ≥0∞) / 2 ^ 126 + 2 ^ 64 / 2 ^ 256 =
      ((4 / 2 ^ 126 + 2 ^ 64 / 2 ^ 256 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_div (by norm_num), ENNReal.coe_div (by norm_num)]
    simp
  rw [e, ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_coe]
  push_cast
  norm_num

end CatCrypt.Crypto.Signal.EndToEndX25519
