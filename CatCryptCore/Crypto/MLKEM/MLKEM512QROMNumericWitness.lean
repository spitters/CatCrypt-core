/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.MLKEM.MLKEM512QROMNumeric
public import CatCryptCore.Crypto.MLKEM.CorrectnessCompressed512
public import CatCryptCore.Quantum.QROM.PRFChainSplit

/-!
# Witness of the FIPS 203 IND-CCA bound of ML-KEM-512

`mlkem512_qindcca_fips_two_pow` bounds the quantum IND-CCA advantage of the FIPS 203 KEM over
compressed ML-KEM-512 by `chainBound` at the failure term `corrWorst`, the collision term
`(2 ^ 137)⁻¹`, the seed term `(2 ^ 256)⁻¹` and the one-wayness terms `qMLWEWorstBound`. The
theorem here applies it at `q = 2 ^ 30` queries per round and `k = 1` decapsulation round, with
`corrWorst ≤ 2⁻⁸⁰` from `mlkem512Compressed_corrWorst_le_two_pow`. Each square root that holds
the advantages of the module-LWE reductions together with numeric terms is split by
`√(x + y) ≤ √x + √y`. The bound is the two square-root terms of the four module-LWE advantages
plus the numeric remainder `fipsRemainder`, and `fipsRemainder < 1`.

## Main results

* `fipsAdv` — the two module-LWE and two extended module-LWE advantages of the reductions
* `fipsRemainder`, `fipsRemainder_lt_one` — the numeric remainder and its bound
* `mlkem512_qindcca_fips_two_pow_witness` — the bound with the remainder below `1`
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

noncomputable section

namespace CatCrypt.Crypto.MLKEM.MLKEM512QROMNumericWitness

open CatCrypt.Quantum CatCrypt.Quantum.QROM
open CatCrypt.Crypto.MLKEM.FIPS203QROMQuantumMLWE
open MLKEM512Instance (mlkem512Params mlkem512_message_card)
open CompressedPKE (MLKEM512CT mlkem512Compress mlkem512CompressedScheme)
open MLWE_PKE_Basic (PK)
open MLKEM512QROMFinal (qMLWEWorstBound Bytes32 polyG polyJ polyH polyT)
open MLKEM512QROMNumeric (mlkem512_qindcca_fips_two_pow)
open CatCrypt.Quantum.QROM.PRFChain (chainBound chainBound_mono_all chainBound_add_le
  chainBound_lt_one)
open MLKEMRankInstance (mlkem512Compressed_corrWorst_le_two_pow)

/-- The numeric remainder of `mlkem512_qindcca_fips_two_pow` at `q = 2 ^ 30` and `k = 1`:
`chainBound` at `2 ^ 31` and `2 ^ 31 + 4` queries, the failure term `2⁻⁸⁰`, the collision term
`2⁻¹³⁷`, the seed term `2⁻²⁵⁶` and the one-wayness terms `2⁻²⁵⁶ + 2⁻⁸⁰`, the message term and
the failure term of `qMLWEWorstBound`. -/
def fipsRemainder : ℝ≥0∞ :=
  chainBound (2 ^ 31) (2 ^ 31 + 4) (2 ^ 80)⁻¹ (2 ^ 137)⁻¹ (2 ^ 256)⁻¹
    ((2 ^ 256)⁻¹ + (2 ^ 80)⁻¹) ((2 ^ 256)⁻¹ + (2 ^ 80)⁻¹)

/-- `fipsRemainder < 1`. -/
theorem fipsRemainder_lt_one : fipsRemainder < 1 := by
  have h₁ : ((2 ^ 31 : ℕ) : ℝ≥0∞) ≤ 2 ^ 31 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have h₂ : ((2 ^ 31 + 4 : ℕ) : ℝ≥0∞) ≤ 2 ^ 32 := by
    rw [show (2 ^ 32 : ℝ≥0∞) = ((2 ^ 32 : ℕ) : ℝ≥0∞) by norm_num]
    exact_mod_cast (by norm_num : 2 ^ 31 + 4 ≤ 2 ^ 32)
  have h76 : ∀ m : ℕ, 76 ≤ m → ((2 : ℝ≥0∞) ^ m)⁻¹ ≤ (2 ^ 76)⁻¹ := fun m hm =>
    ENNReal.inv_le_inv.2 (pow_le_pow_right₀ one_le_two hm)
  have hy : ((2 : ℝ≥0∞) ^ 256)⁻¹ + (2 ^ 80)⁻¹ + (2 ^ 80)⁻¹ ≤ (2 ^ 74)⁻¹ := by
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_add, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, ne_eq, ENNReal.add_eq_top, ENNReal.inv_eq_top,
      pow_eq_zero_iff, OfNat.ofNat_ne_zero, or_self, not_false_eq_true]
    norm_num
  exact chainBound_lt_one h₁ h₂ (h76 80 (by norm_num)) (h76 137 (by norm_num))
    (h76 256 (by norm_num)) hy

section Adv

variable {m₁ m₂ n w q k c a : ℕ} {K Hash Z : Type} [Fintype Z] [Nonempty Z] [DecidableEq Z]
  [Fintype K] [Nonempty K] [DecidableEq Hash]
  (hpk : PK mlkem512Params.toBasic → Hash) (eG : (mlkem512Params.PT × Hash) ≃ Fin m₁)
  (eJ : (Z × MLKEM512CT) ≃ Fin m₂) (eKR : (K × mlkem512Params.Seed) ≃ Fin n)
  (eC : MLKEM512CT ≃ Fin c) (eKa : K ≃ Fin a) [NeZero n] [NeZero c]

open scoped Classical in
/-- The two module-LWE and two extended module-LWE advantages of the reductions `qRedPoly` from
the one-wayness adversary of `A` at bit `b`: `qMLWEWorstBound` without the message term and the
failure term. -/
def fipsAdv (PG : PolyData (Fin m₁) (Fin n)) (PJ : PolyData (Fin m₂) (Fin n))
    (PH : PolyData MLKEM512CT K) (PT : PolyData MLKEM512CT (Fin n))
    (A : KEMQAdv m₁ m₂ n w q k c a (PK mlkem512Params.toBasic) MLKEM512CT K) (b : Bool) :
    ℝ≥0∞ :=
  qMLWE mlkem512Params.toBasic (qRedPoly mlkem512Params.toBasic mlkem512CompressedScheme hpk eG
      eJ eKR eC eKa PG PJ PH PT id
      (qRedEnc mlkem512CompressedScheme (indRed eG (owRedQuery A b)) true)) +
    qMLWEExt mlkem512Params.toBasic (qRedPoly mlkem512Params.toBasic mlkem512CompressedScheme
      hpk eG eJ eKR eC eKa PG PJ PH PT (fun x => (x.1, x.2.1))
      (qRedExt mlkem512Params.toBasic mlkem512Compress (indRed eG (owRedQuery A b)) true)) +
    qMLWEExt mlkem512Params.toBasic (qRedPoly mlkem512Params.toBasic mlkem512CompressedScheme
      hpk eG eJ eKR eC eKa PG PJ PH PT (fun x => (x.1, x.2.1))
      (qRedExt mlkem512Params.toBasic mlkem512Compress (indRed eG (owRedQuery A b)) false)) +
    qMLWE mlkem512Params.toBasic (qRedPoly mlkem512Params.toBasic mlkem512CompressedScheme hpk eG
      eJ eKR eC eKa PG PJ PH PT id
      (qRedEnc mlkem512CompressedScheme (indRed eG (owRedQuery A b)) false))

end Adv

section Witness

variable {m₁ m₂ n w c a : ℕ}

open scoped Classical in
/-- **Witness of `mlkem512_qindcca_fips_two_pow`.** At `2 ^ 30` queries per round and one
decapsulation round, the quantum IND-CCA advantage of `A` against the FIPS 203 KEM over
compressed ML-KEM-512 is at most the square-root terms `4 √(2 ^ 31 (4 · 2 ^ 31 · fipsAdv b))`
of the module-LWE advantages of the reductions at `b = true` and `b = false`, plus the numeric
remainder `fipsRemainder`, and `fipsRemainder < 1`. -/
theorem mlkem512_qindcca_fips_two_pow_witness (hpk : PK mlkem512Params.toBasic → Bytes32)
    (eG : (mlkem512Params.PT × Bytes32) ≃ Fin m₁) (eJ : (Bytes32 × MLKEM512CT) ≃ Fin m₂)
    (eKR : (Bytes32 × mlkem512Params.Seed) ≃ Fin n) (eC : MLKEM512CT ≃ Fin c)
    (eKa : Bytes32 ≃ Fin a) [NeZero n] [NeZero c] [NeZero a] [NeZero (m₁ + m₂)] :
    (∀ A : KEMQAdv m₁ m₂ n w (2 ^ 30) 1 c a (PK mlkem512Params.toBasic) MLKEM512CT Bytes32,
      haveI : NeZero (flatQ (2 ^ 30) 1 (2 ^ 30)) := NeZero.mk (by norm_num [flatQ])
      qINDCCAAdvantage mlkem512CompressedScheme hpk eG eJ eKR eC eKa A ≤
        4 * ((2 ^ 31 : ℝ≥0∞) * (4 * 2 ^ 31 * fipsAdv hpk eG eJ eKR eC eKa (polyG eG eKR)
            (polyJ eJ eKR) polyH (polyT eKR) (nfKEM A) true)) ^ (1 / 2 : ℝ) +
          4 * ((2 ^ 31 : ℝ≥0∞) * (4 * 2 ^ 31 * fipsAdv hpk eG eJ eKR eC eKa (polyG eG eKR)
            (polyJ eJ eKR) polyH (polyT eKR) (nfKEM A) false)) ^ (1 / 2 : ℝ) +
          fipsRemainder) ∧
      fipsRemainder < 1 := by
  refine ⟨fun A => ?_, fipsRemainder_lt_one⟩
  have : NeZero (flatQ (2 ^ 30) 1 (2 ^ 30)) := NeZero.mk (by norm_num [flatQ])
  have hq₁ : flatQ (2 ^ 30) 1 (2 ^ 30) = 2 ^ 31 := by norm_num [flatQ]
  have hq₂ : flatQ (2 ^ 30 + 4) 1 (2 ^ 30) = 2 ^ 31 + 4 := by norm_num [flatQ]
  have hC := mlkem512Compressed_corrWorst_le_two_pow
  have hW : ∀ b, qMLWEWorstBound hpk eG eJ eKR eC eKa (polyG eG eKR) (polyJ eJ eKR) polyH
      (polyT eKR) (nfKEM A) b ≤ fipsAdv hpk eG eJ eKR eC eKa (polyG eG eKR) (polyJ eJ eKR)
        polyH (polyT eKR) (nfKEM A) b + ((2 ^ 256)⁻¹ + (2 ^ 80)⁻¹) :=
    fun b => by
      unfold qMLWEWorstBound fipsAdv
      rw [mlkem512_message_card, Nat.cast_pow, Nat.cast_ofNat, add_assoc _ (_ : ℝ≥0∞)⁻¹]
      gcongr
  have hH := mlkem512_qindcca_fips_two_pow (q := 2 ^ 30) (k := 1) hpk eG eJ eKR eC eKa A
  refine hH.trans ?_
  change chainBound (flatQ (2 ^ 30) 1 (2 ^ 30)) (flatQ (2 ^ 30 + 4) 1 (2 ^ 30))
    mlkem512CompressedScheme.corrWorst (2 ^ 137)⁻¹ (2 ^ 256)⁻¹ _ _ ≤ _
  refine (chainBound_mono_all _ _ _ hC le_rfl (hW true) (hW false)).trans ?_
  refine (chainBound_add_le _ _ _ _ _ _ _ _).trans (le_of_eq ?_)
  rw [hq₁, hq₂, fipsRemainder, Nat.cast_pow, Nat.cast_ofNat]

end Witness

end CatCrypt.Crypto.MLKEM.MLKEM512QROMNumericWitness

end

end
