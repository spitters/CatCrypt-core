/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.MLKEM.CollisionSpreadIdeal
public import CatCryptCore.Crypto.MLKEM.CorrectnessCompressed512
public import CatCryptCore.Quantum.QROM.PRFChainSplit

/-!
# Witness of the IND-CCA bound of ML-KEM-512 with `PRF_η` a random oracle

`mlkem512_qindcca_prf_two_pow` bounds the quantum IND-CCA advantage of the FIPS 203 KEM over
ML-KEM-512, averaged over the `PRF_η` table, by `chainBound` at the failure term
`6 · corrWorst + 514 / 2^256 + 2^256 · 2^-512` of the scheme with uniform noise rows, the
collision term `3 / 2^256 + (2 ^ 137)⁻¹ + xofHop`, the seed term `(2 ^ 256)⁻¹` and the
one-wayness terms `owTermStd b + 2 · xofHop`. The theorem here applies it at `q = 2 ^ 30` queries
per round and `k = 1` decapsulation round. The correctness error of the scheme with uniform noise
rows is at most `2⁻⁸⁰ + 2⁻¹⁷⁰`, from `mlkem512Compressed_corrWorst_le_two_pow`,
`corrWorst_ideal_kgX_le` and `xofHop_le_two_pow`. Each square root that holds the four
module-LWE advantages `qMLWEPrfBound` together with numeric terms is split by
`√(x + y) ≤ √x + √y`. The bound is the two square-root terms of the advantages plus the numeric
remainder `prfRemainder`, and `prfRemainder < 1`.

## Main results

* `prfHop_le` — the `PRF_η` hop at `2 ^ 30` queries and one round is at most `2⁻²⁵⁶ + 4 · 2⁻⁹⁵`
* `prfRemainder`, `prfRemainder_lt_one` — the numeric remainder and its bound
* `mlkem512_qindcca_prf_two_pow_witness` — the bound with the remainder below `1`
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

noncomputable section

namespace CatCrypt.Crypto.MLKEM.CollisionSpreadIdealWitness

open CatCrypt.Quantum CatCrypt.Quantum.QROM
open CatCrypt.Crypto.MLKEM.PRFOracle (avg)
open CatCrypt.Crypto.MLKEM.PRFAuxHop (prfScheme)
open CatCrypt.Crypto.MLKEM.PRFKEMChain (qINDCCAAdvantageF prfHop)
open CatCrypt.Crypto.MLKEM.PRFMLWE (owTermStd qMLWEPrfBound)
open CatCrypt.Quantum.QROM.PRFChain (chainBound chainBound_mono_all chainBound_add_le
  chainBound_lt_one rpow_half_le_of_le_sq)
open CatCrypt.Crypto.MLKEM.PRFBadTableKeyed (idealScheme)
open MLKEM512Instance (mlkem512Params mlkem512_message_card)
open CompressedPKE (MLKEM512CT mlkem512Compress mlkem512Decompress mlkem512CompressedScheme)
open MLWE_PKE_Basic (PK)
open CatCrypt.Crypto.MLKEM.PRFInstance512 (prfN prfM eD512 eKR512 eK enc512 B512)
open CatCrypt.Crypto.MLKEM.MLKEM512QROMFinal (Bytes32 card_bytes32)
open CatCrypt.Crypto.MLKEM.MLKEM512QROMPrf (kgX xofHop polyGp polyJp polyHp polyTp polyFp
  corrWorst_ideal_kgX_le avg_corrErr_prfScheme_le)
open CatCrypt.Crypto.MLKEM.CollisionSpreadIdeal (mlkem512_qindcca_prf_two_pow xofHop_le_two_pow
  prfCollTerm_le_two_pow)
open MLKEMRankInstance (mlkem512Compressed_corrWorst_le_two_pow)

/-- The `PRF_η` hop at `2 ^ 30` queries per round and one round is at most
`2⁻²⁵⁶ + 4 · 2⁻⁹⁵`. -/
theorem prfHop_le : prfHop Bytes32 (2 ^ 30) 1 ≤ (2 ^ 256)⁻¹ + 4 * (2 ^ 95)⁻¹ := by
  have hq : flatQ (2 ^ 30) 1 (2 ^ 30) = 2 ^ 31 := by norm_num [flatQ]
  unfold prfHop
  rw [card_bytes32, hq]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  gcongr
  refine rpow_half_le_of_le_sq ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  norm_num

/-- The numeric remainder of `mlkem512_qindcca_prf_two_pow` at `q = 2 ^ 30` and `k = 1`:
`chainBound` at `2 ^ 31` and `2 ^ 31 + 4` queries, the failure term
`6 (2⁻⁸⁰ + 2⁻¹⁷⁰) + 514 / 2^256 + 2^256 · 2^-512`, the collision term `2⁻¹³⁶`, the seed term
`2⁻²⁵⁶` and the one-wayness terms collecting the message term `2⁻²⁵⁶`, twice the bound of
`prfHop_le`, the averaged decryption error `2⁻⁸⁰ + 2⁻¹⁷⁰ + 2⁻²⁵⁶` and `2 · 2⁻¹⁷⁰` for
`2 · xofHop`. -/
def prfRemainder : ℝ≥0∞ :=
  chainBound (2 ^ 31) (2 ^ 31 + 4)
    (6 * ((2 ^ 80)⁻¹ + (2 ^ 170)⁻¹) + 514 / 2 ^ 256 + 2 ^ 256 * 2⁻¹ ^ 512) (2 ^ 136)⁻¹
    (2 ^ 256)⁻¹
    ((2 ^ 256)⁻¹ + 2 * ((2 ^ 256)⁻¹ + 4 * (2 ^ 95)⁻¹) + ((2 ^ 80)⁻¹ + (2 ^ 170)⁻¹ + (2 ^ 256)⁻¹) +
      2 * (2 ^ 170)⁻¹)
    ((2 ^ 256)⁻¹ + 2 * ((2 ^ 256)⁻¹ + 4 * (2 ^ 95)⁻¹) + ((2 ^ 80)⁻¹ + (2 ^ 170)⁻¹ + (2 ^ 256)⁻¹) +
      2 * (2 ^ 170)⁻¹)

/-- `prfRemainder < 1`. -/
theorem prfRemainder_lt_one : prfRemainder < 1 := by
  have h₁ : ((2 ^ 31 : ℕ) : ℝ≥0∞) ≤ 2 ^ 31 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have h₂ : ((2 ^ 31 + 4 : ℕ) : ℝ≥0∞) ≤ 2 ^ 32 := by
    rw [show (2 ^ 32 : ℝ≥0∞) = ((2 ^ 32 : ℕ) : ℝ≥0∞) by norm_num]
    exact_mod_cast (by norm_num : 2 ^ 31 + 4 ≤ 2 ^ 32)
  have h76 : ∀ m : ℕ, 76 ≤ m → ((2 : ℝ≥0∞) ^ m)⁻¹ ≤ (2 ^ 76)⁻¹ := fun m hm =>
    ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two hm)
  have h512 : (2 : ℝ≥0∞) ^ 256 * 2⁻¹ ^ 512 = (2 ^ 256)⁻¹ := by
    rw [show 512 = 256 + 256 from rfl, pow_add, ← mul_assoc, ← mul_pow,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul, ENNReal.inv_pow]
  have hΛ : 6 * (((2 : ℝ≥0∞) ^ 80)⁻¹ + (2 ^ 170)⁻¹) + 514 / 2 ^ 256 + 2 ^ 256 * 2⁻¹ ^ 512 ≤
      (2 ^ 76)⁻¹ := by
    rw [h512, ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.div_eq_top_iff,
      ENNReal.mul_eq_top, div_pow]
  have hy : ((2 : ℝ≥0∞) ^ 256)⁻¹ + 2 * ((2 ^ 256)⁻¹ + 4 * (2 ^ 95)⁻¹) +
      ((2 ^ 80)⁻¹ + (2 ^ 170)⁻¹ + (2 ^ 256)⁻¹) + 2 * (2 ^ 170)⁻¹ +
      (6 * ((2 ^ 80)⁻¹ + (2 ^ 170)⁻¹) + 514 / 2 ^ 256 + 2 ^ 256 * 2⁻¹ ^ 512) ≤ (2 ^ 74)⁻¹ := by
    rw [h512, ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.div_eq_top_iff,
      ENNReal.mul_eq_top, div_pow]
  exact chainBound_lt_one h₁ h₂ hΛ (h76 136 (by norm_num)) (h76 256 (by norm_num)) hy

section Witness

variable {m₁ m₂ w c a : ℕ}

open scoped Classical in
/-- **Witness of `mlkem512_qindcca_prf_two_pow`.** At `2 ^ 30` queries per round and one
decapsulation round, the quantum IND-CCA advantage of `A` against the FIPS 203 KEM over
ML-KEM-512, averaged over the `PRF_η` table, is at most the square-root terms
`4 √(2 ^ 31 (4 · 2 ^ 31 · qMLWEPrfBound b))` of the four module-LWE advantages of the
reductions at `b = true` and `b = false`, plus the numeric remainder `prfRemainder`, and
`prfRemainder < 1`. -/
theorem mlkem512_qindcca_prf_two_pow_witness (e : XOFMatrix.Mat 2 ≃ B512.Mat)
    (hpk : PK mlkem512Params.toBasic → Bytes32)
    (eG : (mlkem512Params.PT × Bytes32) ≃ Fin m₁) (eJ : (Bytes32 × MLKEM512CT) ≃ Fin m₂)
    (eC : MLKEM512CT ≃ Fin c) (eKa : Bytes32 ≃ Fin a) [NeZero c] [NeZero a]
    [NeZero (m₁ + m₂)] :
    (∀ A : KEMQAdv (m₁ + m₂) prfM prfN w (2 ^ 30) 1 c a (PK mlkem512Params.toBasic) MLKEM512CT
        Bytes32,
      (avg fun F : Fin prfM → Fin prfN =>
        qINDCCAAdvantageF (prfScheme eD512 (kgX e) enc512 mlkem512CompressedScheme.dec eK id F)
          hpk eG eJ eKR512 eC eKa F A) ≤
        4 * ((2 ^ 31 : ℝ≥0∞) * (4 * 2 ^ 31 *
            qMLWEPrfBound mlkem512Params mlkem512Compress mlkem512Decompress eD512 (kgX e) enc512
              mlkem512CompressedScheme.dec eK hpk eG eJ eKR512 eC eKa (polyGp eG) (polyJp eJ)
              polyHp polyTp polyFp true A)) ^ (1 / 2 : ℝ) +
          4 * ((2 ^ 31 : ℝ≥0∞) * (4 * 2 ^ 31 *
            qMLWEPrfBound mlkem512Params mlkem512Compress mlkem512Decompress eD512 (kgX e) enc512
              mlkem512CompressedScheme.dec eK hpk eG eJ eKR512 eC eKa (polyGp eG) (polyJp eJ)
              polyHp polyTp polyFp false A)) ^ (1 / 2 : ℝ) +
          prfRemainder) ∧
      prfRemainder < 1 := by
  refine ⟨fun A => ?_, prfRemainder_lt_one⟩
  have : NeZero (flatQ (2 ^ 30) 1 (2 ^ 30)) := NeZero.mk (by norm_num [flatQ])
  have hq₁ : flatQ (2 ^ 30) 1 (2 ^ 30) = 2 ^ 31 := by norm_num [flatQ]
  have hq₂ : flatQ (2 ^ 30 + 4) 1 (2 ^ 30) = 2 ^ 31 + 4 := by norm_num [flatQ]
  have hC := mlkem512Compressed_corrWorst_le_two_pow
  have hI := (corrWorst_ideal_kgX_le e).trans (add_le_add hC xofHop_le_two_pow)
  have hPT : ((Fintype.card mlkem512Params.PT : ℕ) : ℝ≥0∞)⁻¹ ≤ (2 ^ 256)⁻¹ := by
    rw [mlkem512_message_card, Nat.cast_pow, Nat.cast_ofNat]
  have hav := (avg_corrErr_prfScheme_le eD512 (kgX e) enc512 mlkem512CompressedScheme.dec
    eK).trans (add_le_add hI (le_of_eq (by rw [card_bytes32, Nat.cast_pow, Nat.cast_ofNat])))
  have hX : ∀ b, owTermStd mlkem512Params mlkem512Compress mlkem512Decompress eD512 (kgX e)
      enc512 mlkem512CompressedScheme.dec eK hpk eG eJ eKR512 eC eKa (polyGp eG) (polyJp eJ)
      polyHp polyTp polyFp b A + 2 * xofHop ≤
      qMLWEPrfBound mlkem512Params mlkem512Compress mlkem512Decompress eD512 (kgX e) enc512
          mlkem512CompressedScheme.dec eK hpk eG eJ eKR512 eC eKa (polyGp eG) (polyJp eJ)
          polyHp polyTp polyFp b A +
        ((2 ^ 256)⁻¹ + 2 * ((2 ^ 256)⁻¹ + 4 * (2 ^ 95)⁻¹) +
          ((2 ^ 80)⁻¹ + (2 ^ 170)⁻¹ + (2 ^ 256)⁻¹) + 2 * (2 ^ 170)⁻¹) := fun b => by
    unfold owTermStd
    refine (add_le_add (add_le_add (add_le_add (add_le_add le_rfl hPT)
      (mul_le_mul_right prfHop_le 2)) hav) (mul_le_mul_right xofHop_le_two_pow 2)).trans
      (le_of_eq ?_)
    ring
  have hΛ : 6 * (idealScheme (kgX e) enc512 mlkem512CompressedScheme.dec eK).corrWorst +
      514 / 2 ^ 256 + 2 ^ 256 * 2⁻¹ ^ 512 ≤
      6 * ((2 ^ 80)⁻¹ + (2 ^ 170)⁻¹) + 514 / 2 ^ 256 + 2 ^ 256 * 2⁻¹ ^ 512 := by
    gcongr
  refine (mlkem512_qindcca_prf_two_pow (q := 2 ^ 30) (k := 1) e hpk eG eJ eC eKa A).trans ?_
  refine (chainBound_mono_all _ _ _ hΛ prfCollTerm_le_two_pow (hX true) (hX false)).trans ?_
  refine (chainBound_add_le _ _ _ _ _ _ _ _).trans (le_of_eq ?_)
  rw [hq₁, hq₂, prfRemainder, Nat.cast_pow, Nat.cast_ofNat]

end Witness

end CatCrypt.Crypto.MLKEM.CollisionSpreadIdealWitness

end

end
