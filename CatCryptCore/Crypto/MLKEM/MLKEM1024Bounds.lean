/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.MLKEM.MLKEMQROMParamSet
public import CatCryptCore.Crypto.MLKEM.CorrectnessCompressed
public import CatCryptCore.Crypto.MLKEM.MLKEM512Hypotheses

/-!
# Bounds of ML-KEM-1024

The per-set facts of ML-KEM-1024 (rank 4, η₁ = η₂ = 2, d_u = 11, d_v = 5) that the parameter-set
bound of `MLKEMQROMParamSet` takes as hypotheses.

## Main definitions

* `mlkem1024CompressedScheme` — the ML-KEM-1024 K-PKE, `compScheme 4 2 2 11 5`
* `roundErrElevenNat`, `roundPatternElevenOk` — the rounding error of `Compress_{11}` over
  `ℕ` and `ℤ`, and the admissible rounding pattern at `w`

## Main results

* `roundMgf_eleven_six_fifths_le` — `roundMgf 11 (6/5) w ≤ 21621841 / 20736000` for every `w`
* `mlkem1024_coeff_tail_le` — one coefficient of the compressed noise reaches `780` with
  probability at most `2⁻¹¹⁷`
* `mlkem1024_corrWorst_le_two_pow` — the correctness error of the scheme is at most `2⁻¹⁰⁹`
* `mlkem1024_hcoin` — under every key pair, every message decrypts correctly when encrypted
  with the all-zero seed

## Proof of the correctness bound

The bound is the Chernoff bound of `compNoise_tail_le` at base `t = 6/5` and threshold
`832 − errorBound 5 = 780`, with the bound on `roundMgf 11 (6/5)` checked over the 3329
residues, followed by the union bound `compScheme_corrWorst_le` over the 256 coefficients.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Crypto.MLKEM.MLKEMRankInstance

open CatCrypt.Prob CatCrypt.NonUniform CatCrypt.Util
open CatCrypt.Crypto.PKE.Games
open MLKEM512Instance (Rq Msg PrfBlock samplePoly msgEncode msgDecode ringAdd ringSub)
open CatCrypt.Crypto.MLKEM.Compress (centeredAbs errorBound)
open CatCrypt.Crypto.MLKEM.CompressedPKE (compressPoly decompressPoly compressCT decompressCT
  mapCiphertext)
open scoped ENNReal NNReal

/-! ## The scheme -/

/-- The ML-KEM-1024 K-PKE: the base MLWE PKE at `paramsOfRankEta 4 2 2` with the ciphertext
compressed at `d_u = 11`, `d_v = 5`. -/
noncomputable abbrev mlkem1024CompressedScheme := compScheme 4 2 2 11 5

/-! ## The rounding pattern of `Compress_{11}` -/

/-- `roundErr 11` on the residue `y` of `ℕ`, computed with natural and integer division:
`Compress_{11}`, `Decompress_{11}` and the centred residue of their difference. -/
def roundErrElevenNat (y : ℕ) : ℤ :=
  let c : ℕ := (2048 * y + 1664) / 3329 % 2048
  let x' : ℕ := (3329 * c + 1024) / 2048 % 3329
  let r : ℕ := (((x' : ℤ) - y) % 3329).toNat
  if r ≤ 1664 then r else (r : ℤ) - 3329

/-- `roundErr 11 y` is `roundErrElevenNat` of the representative of `y`. -/
theorem roundErr_eleven_eq (y : Zq3329) : roundErr 11 y = roundErrElevenNat y.val := by
  have hc : (Compress.compress_d 11 y).val = (2048 * y.val + 1664) / 3329 % 2048 := by
    simp [Compress.compress_d, ZMod.val_natCast, Compress.q]
  have hd : (Compress.decompress_d 11 (Compress.compress_d 11 y)).val =
      (3329 * ((2048 * y.val + 1664) / 3329 % 2048) + 1024) / 2048 % 3329 := by
    simp [Compress.decompress_d, ZMod.val_natCast, hc]
  have hr : (Compress.decompress_d 11 (Compress.compress_d 11 y) - y).val =
      ((((Compress.decompress_d 11 (Compress.compress_d 11 y)).val : ℤ) - y.val) %
        3329).toNat := by
    have e : Compress.decompress_d 11 (Compress.compress_d 11 y) - y =
        ((((Compress.decompress_d 11 (Compress.compress_d 11 y)).val : ℤ) - y.val : ℤ) :
          ZMod 3329) := by
      simp
    rw [e]
    have h := ZMod.val_intCast (n := 3329)
      (((Compress.decompress_d 11 (Compress.compress_d 11 y)).val : ℤ) - y.val)
    omega
  rw [roundErr, ZMod.valMinAbs_def_pos, hr, hd]
  simp only [roundErrElevenNat, Compress.q]
  split_ifs <;> omega

/-- The rounding pattern of `Compress_{11}` at `w`: the five values `x + c(w + x)` for
`x ∈ [-2, 2]` lie in `[-4, 4]`, and their weighted `cbdTwoMgfNat` sum is at most
`256 · 30 ^ 8 · 21621841 / 20736000`. -/
def roundPatternElevenOk (w : Zq3329) : Bool :=
  let p : ℤ → ℤ := fun x => x + roundErr 11 (w + Zq3329.fromInt x)
  decide (-4 ≤ p (-2) ∧ p (-2) ≤ 4 ∧ -4 ≤ p (-1) ∧ p (-1) ≤ 4 ∧ -4 ≤ p 0 ∧ p 0 ≤ 4 ∧
    -4 ≤ p 1 ∧ p 1 ≤ 4 ∧ -4 ≤ p 2 ∧ p 2 ≤ 4) &&
  decide (cbdTwoMgfNat (p (-2)) + 4 * cbdTwoMgfNat (p (-1)) + 6 * cbdTwoMgfNat (p 0) +
    4 * cbdTwoMgfNat (p 1) + cbdTwoMgfNat (p 2) ≤ 175136912100000)

/-- `roundPatternElevenOk` on the representative `v` of `w`, over `ℕ` and `ℤ`. -/
def roundPatternElevenOkNat (v : ℕ) : Bool :=
  let p : ℤ → ℤ := fun x => x + roundErrElevenNat ((((v : ℤ) + x) % 3329).toNat)
  decide (-4 ≤ p (-2) ∧ p (-2) ≤ 4 ∧ -4 ≤ p (-1) ∧ p (-1) ≤ 4 ∧ -4 ≤ p 0 ∧ p 0 ≤ 4 ∧
    -4 ≤ p 1 ∧ p 1 ≤ 4 ∧ -4 ≤ p 2 ∧ p 2 ≤ 4) &&
  decide (cbdTwoMgfNat (p (-2)) + 4 * cbdTwoMgfNat (p (-1)) + 6 * cbdTwoMgfNat (p 0) +
    4 * cbdTwoMgfNat (p 1) + cbdTwoMgfNat (p 2) ≤ 175136912100000)

/-- `roundPatternElevenOk w` is `roundPatternElevenOkNat` of the representative of `w`. -/
theorem roundPatternElevenOk_eq (w : Zq3329) :
    roundPatternElevenOk w = roundPatternElevenOkNat w.val := by
  simp only [roundPatternElevenOk, roundPatternElevenOkNat, roundErr_eleven_eq, val_add_fromInt]

/-- Every representative `v < 3329` has an admissible rounding pattern of `Compress_{11}`.
The check runs in the kernel: `native_decide` finds no compiled code for the imported
`cbdTwoMgfNat` in a build. -/
theorem roundPatternElevenOkNat_all :
    (List.range 3329).all roundPatternElevenOkNat = true := by
  decide +kernel

/-- Every `w` has an admissible rounding pattern of `Compress_{11}`. -/
theorem roundPatternElevenOk_all : ∀ w : Zq3329, roundPatternElevenOk w = true := by
  intro w
  rw [roundPatternElevenOk_eq]
  have h := roundPatternElevenOkNat_all
  rw [List.all_eq_true] at h
  exact h _ (List.mem_range.2 (ZMod.val_lt w))

/-- `roundMgf 11 (6/5) w` is at most `21621841 / 20736000` for every `w`. -/
theorem roundMgf_eleven_six_fifths_le (w : Zq3329) :
    roundMgf 11 (6 / 5) w ≤ 21621841 / 20736000 := by
  have h := roundPatternElevenOk_all w
  simp only [roundPatternElevenOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, hN⟩ := h
  calc roundMgf 11 (6 / 5) w = ((cbdTwoMgfNat (-2 + roundErr 11 (w + Zq3329.fromInt (-2))) +
        4 * cbdTwoMgfNat (-1 + roundErr 11 (w + Zq3329.fromInt (-1))) +
        6 * cbdTwoMgfNat (0 + roundErr 11 (w + Zq3329.fromInt 0)) +
        4 * cbdTwoMgfNat (1 + roundErr 11 (w + Zq3329.fromInt 1)) +
        cbdTwoMgfNat (2 + roundErr 11 (w + Zq3329.fromInt 2)) : ℕ) : ℝ≥0) /
          (256 * 30 ^ 8) := by
        simp only [roundMgf, cbdTwoMgf_six_fifths _ h1 h2, cbdTwoMgf_six_fifths _ h3 h4,
          cbdTwoMgf_six_fifths _ h5 h6, cbdTwoMgf_six_fifths _ h7 h8,
          cbdTwoMgf_six_fifths _ h9 h10]
        push_cast
        ring
    _ ≤ ((175136912100000 : ℕ) : ℝ≥0) / (256 * 30 ^ 8) := by
        gcongr
    _ = 21621841 / 20736000 := by
        rw [← NNReal.coe_inj]
        norm_num

/-! ## The Chernoff value at `t = 6/5` -/

/-- The rational inequality behind `mlkem1024_chernoff_value`, with numerators,
denominators and exponents as natural-number variables. -/
theorem chernoff_of_nat {np dp nc dc nf df a b m e T : ℕ} (hdp : 0 < dp) (hdc : 0 < dc)
    (hdf : 0 < df) (hb : 0 < b) (hm : 0 < m)
    (h : 2 * np ^ e * nc * nf ^ e * a ^ T * m ≤ dp ^ e * dc * df ^ e * b ^ T) :
    2 * (((np : ℝ) / dp) ^ e * (nc / dc) * ((nf : ℝ) / df) ^ e) * ((a : ℝ) / b) ^ T ≤
      (m : ℝ)⁻¹ := by
  have hY : (0 : ℝ) < dp ^ e * dc * df ^ e * b ^ T := by positivity
  have hEq : 2 * (((np : ℝ) / dp) ^ e * (nc / dc) * ((nf : ℝ) / df) ^ e) * ((a : ℝ) / b) ^ T =
      (2 * np ^ e * nc * nf ^ e * a ^ T : ℝ) / (dp ^ e * dc * df ^ e * b ^ T) := by
    rw [div_pow, div_pow, div_pow]
    field_simp
  rw [hEq, div_le_iff₀ hY, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact_mod_cast h

set_option exponentiation.threshold 2000 in
/-- The cleared-denominator form of the ML-KEM-1024 Chernoff value at `t = 6/5`. -/
theorem mlkem1024_chernoff_nat :
    2 * 105433441 ^ 1024 * 14641 * 21621841 ^ 1024 * 5 ^ 780 * 2 ^ 117 ≤
      103680000 ^ 1024 * 14400 * 20736000 ^ 1024 * 6 ^ 780 :=
  Nat.le_of_ble_eq_true rfl

set_option exponentiation.threshold 2000 in
/-- The per-coefficient Chernoff value of ML-KEM-1024 at `t = 6/5` and threshold `780` is at
most `2⁻¹¹⁷`. -/
theorem mlkem1024_chernoff_value :
    2 * (cbdProdTwoMgf (6 / 5) ^ (4 * 256) * cbdTwoMgf (6 / 5) *
        (21621841 / 20736000 : ℝ≥0) ^ (4 * 256)) * (6 / 5 : ℝ≥0)⁻¹ ^ 780 ≤ (2 ^ 117)⁻¹ := by
  rw [cbdProdTwoMgf_six_fifths, cbdTwoMgf_six_fifths', ← NNReal.coe_le_coe]
  have key := chernoff_of_nat (np := 105433441) (dp := 103680000) (nc := 14641)
    (dc := 14400) (nf := 21621841) (df := 20736000) (a := 5) (b := 6) (m := 2 ^ 117)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity)
    mlkem1024_chernoff_nat
  push_cast at key ⊢
  norm_num at key ⊢

/-! ## The correctness bound -/

/-- **Tail bound for ML-KEM-1024.** For every matrix, one coefficient of the compressed noise
of ML-KEM-1024 has centred absolute value at least `780` with probability at most `2⁻¹¹⁷`. -/
theorem mlkem1024_coeff_tail_le (A : Mat 4) (i : Fin 256) :
    (PMF.uniformFintype (Coins 4 2 2)).toOuterMeasure
        {c | 780 ≤ centeredAbs (compNoise 11 A c i)} ≤ ((2 : ℝ≥0∞) ^ 117)⁻¹ := by
  have ht : (1 : ℝ≥0) ≤ 6 / 5 := by
    rw [← NNReal.coe_le_coe]
    norm_num
  refine (compNoise_tail_le 11 A i 780 ht _ roundMgf_eleven_six_fifths_le).trans ?_
  have h := ENNReal.coe_le_coe.2 mlkem1024_chernoff_value
  push_cast at h
  push_cast
  exact h

/-- The correctness error of `mlkem1024CompressedScheme` is at most `256 · 2⁻¹¹⁷`. -/
theorem mlkem1024_corrWorst_le :
    mlkem1024CompressedScheme.corrWorst ≤ 256 * ((2 : ℝ≥0∞) ^ 117)⁻¹ := by
  have hT : 832 - errorBound 5 = 780 := by
    norm_num [errorBound, Compress.q]
  refine compScheme_corrWorst_le 4 2 2 11 5 (by norm_num) (by norm_num) _ fun A i => ?_
  rw [hT]
  exact mlkem1024_coeff_tail_le A i

/-- **The correctness bound of ML-KEM-1024.** The correctness error of
`mlkem1024CompressedScheme` is at most `2⁻¹⁰⁹`. -/
theorem mlkem1024_corrWorst_le_two_pow :
    mlkem1024CompressedScheme.corrWorst ≤ ((2 : ℝ≥0∞) ^ 109)⁻¹ := by
  refine mlkem1024_corrWorst_le.trans (le_of_eq ?_)
  rw [show (256 : ℝ≥0∞) = 2 ^ 8 by norm_num,
    show (2 : ℝ≥0∞) ^ 117 = 2 ^ 8 * 2 ^ 109 by rw [← pow_add],
    ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

/-! ## The coin hypothesis -/

/-- The all-zero PRF output blocks of one ML-KEM-1024 encryption. -/
def zeroSeed1024 : PrfVecBlock 4 2 × PrfVecBlock 4 2 × PrfBlock 2 :=
  (fun _ _ => 0, fun _ _ => 0, fun _ => 0)

/-- The centered-binomial sampler maps the all-zero blocks to the zero vector. -/
theorem sampleVec_zero (k η : ℕ) : sampleVec k η (fun _ _ => 0) = 0 := by
  funext i
  exact MLKEM512Hypotheses.samplePoly_zero η

/-- **The coin hypothesis of ML-KEM-1024.** Under every key pair, encryption of `m` with the
all-zero seed decrypts to `m`: the ciphertext is `(Compress_{11} 0, Compress_5 (Encode m))`,
and `Compress₁ ∘ Decompress_5 ∘ Compress_5 ∘ Decompress₁` is the identity. -/
theorem mlkem1024_hcoin : ∀ pk sk, mlkem1024CompressedScheme.keygen (pk, sk) ≠ 0 → ∀ m, ∃ ρ,
    mlkem1024CompressedScheme.dec sk (mlkem1024CompressedScheme.enc pk m ρ) = some m := by
  intro (pk : Mat 4 × Vec 4) (sk : Vec 4) _ (m : Msg)
  refine ⟨zeroSeed1024, ?_⟩
  change some (msgDecode (ringSub (decompressPoly 5 (compressPoly 5 (ringAdd (ringAdd
      (vecDot pk.2 (sampleVec 4 2 fun _ _ => 0)) (samplePoly 2 fun _ => 0)) (msgEncode m))))
    (vecDot sk fun j => decompressPoly 11 (compressPoly 11 (vecAdd (matVecMul (matTranspose pk.1)
      (sampleVec 4 2 fun _ _ => 0)) (sampleVec 4 2 fun _ _ => 0) j))))) = some m
  have hdot : ∀ v : Vec 4, vecDot v 0 = 0 := by
    intro v
    simp [vecDot, MLKEM512Hypotheses.ringMul_zero]
  have hu : vecAdd (matVecMul (matTranspose pk.1) 0) (0 : Vec 4) = 0 := by
    funext j
    simp [vecAdd, matVecMul, MLKEM512Hypotheses.ringMul_zero]
  have h0 : Compress.decompress_d 11 (Compress.compress_d 11 0) = 0 := by decide
  have hz : (fun j => decompressPoly 11 (compressPoly 11 ((0 : Vec 4) j))) = (0 : Vec 4) := by
    funext j i
    simp only [decompressPoly, compressPoly, Pi.zero_apply]
    exact h0
  have hrt : ∀ b : Bool, MLKEM512Instance.compress1
      (Compress.decompress_d 5 (Compress.compress_d 5 (MLKEM512Instance.decompress1 b))) = b := by
    decide
  have hmsg : msgDecode (ringSub (decompressPoly 5 (compressPoly 5 (msgEncode m))) 0) = m := by
    funext i
    simp only [msgDecode, ringSub, decompressPoly, compressPoly, sub_zero, msgEncode]
    exact hrt (m i)
  have hv : ringAdd (ringAdd (vecDot pk.2 0) 0) (msgEncode m) = msgEncode m := by
    simp [ringAdd, hdot pk.2]
  rw [sampleVec_zero, MLKEM512Hypotheses.samplePoly_zero, hu, hv, hz, hdot, hmsg]

end CatCrypt.Crypto.MLKEM.MLKEMRankInstance
