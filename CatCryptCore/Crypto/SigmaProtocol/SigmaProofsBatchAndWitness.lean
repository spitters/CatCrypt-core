/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.SigmaProtocol.SigmaProofsBatchAnd

/-!
# A witness of the soundness of batching of the extracted verifier

`batch_accept_prob_le` bounds the probability that the batched extracted verifier accepts a
proof rejected by the per-equation verifier by `(m − 1)/|Scalar|`. The theorem here applies
it to ristretto255 with the encodings `ristrettoEncoding`, the well-formed instance without
elements, equations and scalars, and the commitment array `#[#[]]` of one entry, which the
extracted verifier rejects since the instance has no equation. The remainder
`(m − 1)/|Scalar|` is `0 < 1`.

## Main definitions

* `batchEmptyInst` — the extracted instance without elements, equations and scalars

## Main results

* `wellFormed_batchEmptyInst` — the instance is well formed for no scalars and equations
* `batch_rejects_batchEmptyInst` — the extracted verifier rejects the commitment `#[#[]]`
* `batch_accept_prob_le_witness` — `batch_accept_prob_le` at that instance with the
  remainder below `1`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SigmaProtocol.SurfaceDeps.BatchAnd

open CatCrypt.Examples CatCrypt.Crypto.FiatShamirROM CatCrypt.Crypto.Ristretto255
open scoped ENNReal

/-- The extracted instance without elements, equations, image and scalars. -/
def batchEmptyInst : SigmaProofs.Instance_T := (#[], #[], #[], 0)

/-- The challenge `0` of ristretto255. -/
def batchZeroChallenge : RistrettoParam.Scalar := (0 : ZMod curve25519_l)

theorem wellFormed_batchEmptyInst : WellFormed ristrettoEncoding 0 0 batchEmptyInst :=
  ⟨rfl, rfl, fun i => i.elim0⟩

theorem elemsInRange_batchEmptyInst : ElemsInRange 0 batchEmptyInst := by
  grind [ElemsInRange]

theorem batch_rejects_batchEmptyInst :
    @SigmaProofs.Instance_verifier (groupSigmaProofsDeps ristrettoEncoding) batchEmptyInst
      #[#[]] (ristrettoEncoding.encS batchZeroChallenge) (encVec ristrettoEncoding Fin.elim0) ≠
        .ok () := by
  intro h
  have h' := (Instance_verifier_ok_iff wellFormed_batchEmptyInst #[#[]] batchZeroChallenge
    Fin.elim0).mp h
  simp at h'

/-- `batch_accept_prob_le` at ristretto255, the instance `batchEmptyInst`, the commitment
array `#[#[]]`, the challenge `0` and the empty response, with the remainder
`(m − 1)/|Scalar|` below `1`. -/
theorem batch_accept_prob_le_witness :
    (PMF.uniformFintype RistrettoParam.Scalar).toOuterMeasure {ρ |
      @SigmaProofs.Instance_verifier_with_randomness (groupSigmaProofsDeps ristrettoEncoding)
        batchEmptyInst #[#[]] (ristrettoEncoding.encS batchZeroChallenge)
        (encVec ristrettoEncoding Fin.elim0) (ristrettoEncoding.encS ρ) = .ok ()} ≤
      ((0 - 1 : ℕ) : ℝ≥0∞) / Fintype.card RistrettoParam.Scalar ∧
    ((0 - 1 : ℕ) : ℝ≥0∞) / Fintype.card RistrettoParam.Scalar < 1 :=
  ⟨batch_accept_prob_le wellFormed_batchEmptyInst elemsInRange_batchEmptyInst
    (fun i => i.elim0) #[#[]] batchZeroChallenge Fin.elim0 batch_rejects_batchEmptyInst,
   by rw [Nat.zero_sub, Nat.cast_zero, ENNReal.zero_div]; exact zero_lt_one⟩

end CatCrypt.Crypto.SigmaProtocol.SurfaceDeps.BatchAnd
