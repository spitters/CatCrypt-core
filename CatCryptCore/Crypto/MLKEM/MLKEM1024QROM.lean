/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.MLKEM.MLKEM1024Collision

/-!
# The QROM IND-CCA bound of ML-KEM-1024

The parameter-set bound `qindcca_rank_le` of `MLKEMQROMParamSet` at ML-KEM-1024,
`(k, η₁, η₂, d_u, d_v) = (4, 2, 2, 11, 5)`, with the correctness bound `2⁻¹⁰⁹` and the coin
condition of `MLKEM1024Bounds` and the collision weight `2⁻⁶⁹⁴` of `MLKEM1024Collision`.
The shared key, the hash `H(ek)` and the implicit-rejection seed are 32-byte strings, so the
term `|Z|⁻¹` is `2⁻²⁵⁶`. The polynomial-oracle data `PG`, `PJ`, `PH`, `PT` are arguments;
`PolyData.nonempty_galois` supplies them over `GaloisField 2 N` once `N` bounds the bit length
of every table domain (`N ≥ 12800` for the 12544-bit ciphertext with a 256-bit seed).

## Main results

* `mlkem1024_qindcca_fips_two_pow` — the FIPS 203 IND-CCA bound of ML-KEM-1024 at the
  correctness term `2⁻¹⁰⁹`, the collision term `2⁻⁶⁹⁴` and `|Z|⁻¹ = 2⁻²⁵⁶`
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

noncomputable section

namespace CatCrypt.Crypto.MLKEM.MLKEM1024QROM

open CatCrypt.Quantum CatCrypt.Quantum.QROM
open MLWE_PKE_Basic (PK)
open MLKEMRankInstance (paramsOfRankEta mlkem1024CompressedScheme mlkem1024_corrWorst_le_two_pow
  mlkem1024_hcoin mlkem1024_collWeight_le_two_pow)
open CompressedPKE (CompressedCT compressCT decompressCT)
open MLKEMQROMParamSet (qindcca_rank_le qindccaBound qMLWEParamBound)
open MLKEM512QROMFinal (Bytes32 card_bytes32)

variable {m₁ m₂ n w q k c a : ℕ}

open scoped Classical in
/-- **The FIPS 203 Fujisaki–Okamoto KEM ML-KEM-1024 in the quantum random-oracle model.**
For every quantum adversary `A` with `k` decapsulation rounds and `q` oracle queries, and
all polynomial-oracle data `PG`, `PJ`, `PH`, `PT` (`PH` at the classical decidable
equality on `Bytes32` that the statements of `PolyOracle` use for a generic key type), the
IND-CCA advantage is at most
`qindccaBound q k W_true W_false 2⁻¹⁰⁹ 2⁻⁶⁹⁴ 2⁻²⁵⁶` written out, with the module-LWE terms
`W_b = qMLWEParamBound … (nfKEM A) b 2⁻¹⁰⁹` of the reductions, the correctness error `2⁻¹⁰⁹`,
the coin-collision weight `2⁻⁶⁹⁴` and the term `2⁻²⁵⁶` of the 32-byte rejection seed. -/
theorem mlkem1024_qindcca_fips_two_pow (hpk : PK (paramsOfRankEta 4 2 2).toBasic → Bytes32)
    (eG : ((paramsOfRankEta 4 2 2).PT × Bytes32) ≃ Fin m₁)
    (eJ : (Bytes32 × CompressedCT 4 11 5) ≃ Fin m₂)
    (eKR : (Bytes32 × (paramsOfRankEta 4 2 2).Seed) ≃ Fin n)
    (eC : CompressedCT 4 11 5 ≃ Fin c) (eKa : Bytes32 ≃ Fin a)
    [NeZero n] [NeZero c] [NeZero a] [NeZero (flatQ q k q)] [NeZero (m₁ + m₂)]
    (PG : PolyData (Fin m₁) (Fin n)) (PJ : PolyData (Fin m₂) (Fin n))
    (PH : @PolyData (CompressedCT 4 11 5) Bytes32 _ fun a b => Classical.propDecidable (a = b))
    (PT : PolyData (CompressedCT 4 11 5) (Fin n))
    (A : KEMQAdv m₁ m₂ n w q k c a (PK (paramsOfRankEta 4 2 2).toBasic)
      (CompressedCT 4 11 5) Bytes32) :
    qINDCCAAdvantage mlkem1024CompressedScheme hpk eG eJ eKR eC eKa A ≤
      (4 * ((flatQ q k q : ℝ≥0∞) * (4 * (flatQ q k q : ℝ≥0∞) *
          (qMLWEParamBound (paramsOfRankEta 4 2 2) (compressCT 4 11 5) (decompressCT 4 11 5)
              hpk eG eJ eKR eC eKa PG PJ PH PT (nfKEM A) true (2 ^ 109)⁻¹ +
            (2 ^ 109 : ℝ≥0∞)⁻¹))) ^ (1 / 2 : ℝ) +
        (8 * (flatQ q k q : ℝ≥0∞) * ((2 ^ 109 : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ) +
          ((2 ^ 109 : ℝ≥0∞)⁻¹ + (2 ^ 694 : ℝ≥0∞)⁻¹) +
          8 * (flatQ q k q : ℝ≥0∞) * ((2 ^ 109 : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ)) +
        4 * ((flatQ q k q : ℝ≥0∞) * (4 * (flatQ q k q : ℝ≥0∞) *
          (qMLWEParamBound (paramsOfRankEta 4 2 2) (compressCT 4 11 5) (decompressCT 4 11 5)
              hpk eG eJ eKR eC eKa PG PJ PH PT (nfKEM A) false (2 ^ 109)⁻¹ +
            (2 ^ 109 : ℝ≥0∞)⁻¹))) ^ (1 / 2 : ℝ)) +
      2 * (8 * (flatQ q k q : ℝ≥0∞) * ((2 ^ 256 : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ) +
        (8 * (flatQ (q + 4) k q : ℝ≥0∞) * ((2 ^ 109 : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ) +
          (2 ^ 109 : ℝ≥0∞)⁻¹ +
          8 * (flatQ q k q : ℝ≥0∞) * ((2 ^ 109 : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ))) := by
  have h := qindcca_rank_le 4 2 2 11 5 hpk eG eJ eKR eC eKa PG PJ PH PT A _ _
    mlkem1024_corrWorst_le_two_pow mlkem1024_hcoin mlkem1024_collWeight_le_two_pow
  unfold qindccaBound at h
  rwa [card_bytes32, Nat.cast_pow, Nat.cast_ofNat] at h

end CatCrypt.Crypto.MLKEM.MLKEM1024QROM

end

end
