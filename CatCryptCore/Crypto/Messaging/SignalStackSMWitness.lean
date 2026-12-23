/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Signal.EndToEndX25519

/-!
# Witness of the Signal stack over a scheme with a keyed initialisation

`signal_stack_realizes_FSM₁` at the extracted double ratchet at the X25519 specification
(`drSpecSM`, `drSpecIni`), the empty set of parties, a schedule that returns at once, `t = 0`,
`n = 1` and the delays `ΔFS = ΔPCS = 2`. The initialisation hypothesis is
`drExtractedSM_init_eq` and the purity hypothesis is `drExtractedIni_pureNF`. The term of
`fsmBound₁` that is not the advantage of a reduction is `rounds / |K|`; at an environment of at
most `2^64` activations it is `2^64 / 2^256 < 1`.

## Main results

* `signal_stack_realizes_FSM₁_witness` — the statement at this instance, with the remainder
  `2^64 / 2^256 < 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging.SignalStackSM

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Messaging
open CatCrypt.Crypto.ECC CatCrypt.Crypto.Signal.EndToEndX25519
open CatCrypt.Crypto.Signal.DoubleRatchet.ExtractedCorrespondence CatCrypt.Crypto.Signal.EndToEnd
open CatCrypt.Crypto.Signal.DoubleRatchet.SurfaceDeps
open CatCrypt.Crypto.AKE.X3DHSquareGDH CatCrypt.Hax.ReprBridge
open scoped ENNReal NNReal

/-- **`signal_stack_realizes_FSM₁` at `g25519DHGroup B9`, `drSpecSM`, `P = ∅`, `V = Unit`, the
schedule that returns at once, `t = 0`, `n = 1` and `ΔFS = ΔPCS = 2`**, with the remainder
`2^64 / |K|` of `fsmBound₁` below `1`. -/
theorem signal_stack_realizes_FSM₁_witness :
    type_of% (signal_stack_realizes_FSM₁ (V := Unit) (g25519DHGroup B9) ∅ drSpecSM drSpecIni
      (drExtractedSM_init_eq DrSpec 32 vecToArrayInt (vecToArrayInt ∘ encU (B := B9))
        (vecToArrayInt ∘ Prod.fst) signedE vecToArrayInt (vecToArrayInt (n := 32)) vecToArrayInt
        (id : Vector UInt8 32 → Vector UInt8 32))
      (drExtractedIni_pureNF (vecToArrayInt (n := 32)) (vecToArrayInt ∘ encU (B := B9))
        (vecToArrayInt ∘ Prod.fst) signedE)
      (fun _ => OracleAdv.ret ()) 0 1 2 2) ∧
    (2 ^ 64 : ℝ≥0∞) * (Fintype.card (Vector UInt8 32) : ℝ≥0∞)⁻¹ < 1 := by
  refine ⟨signal_stack_realizes_FSM₁ (V := Unit) (g25519DHGroup B9) ∅ drSpecSM drSpecIni
      (drExtractedSM_init_eq DrSpec 32 vecToArrayInt (vecToArrayInt ∘ encU (B := B9))
        (vecToArrayInt ∘ Prod.fst) signedE vecToArrayInt (vecToArrayInt (n := 32)) vecToArrayInt
        (id : Vector UInt8 32 → Vector UInt8 32))
      (drExtractedIni_pureNF (vecToArrayInt (n := 32)) (vecToArrayInt ∘ encU (B := B9))
        (vecToArrayInt ∘ Prod.fst) signedE)
      (fun _ => OracleAdv.ret ()) 0 1 2 2, ?_⟩
  rw [card_bytes, Nat.cast_pow, Nat.cast_ofNat, mul_comm, ← ENNReal.div_eq_inv_mul]
  have e : (2 ^ 64 : ℝ≥0∞) / 2 ^ 256 = ((2 ^ 64 / 2 ^ 256 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]
    simp
  rw [e, ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_coe]
  push_cast
  norm_num

end CatCrypt.Crypto.Messaging.SignalStackSM
