/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.MLKEM.MLKEM1024Collision
public import CatCryptCore.Crypto.MLKEM.MLKEMQROMParamSet

/-!
# The QROM IND-CCA bound of ML-KEM-768

The parameter-set bound `qindcca_rank_le` of `MLKEMQROMParamSet` at ML-KEM-768,
`(k, η₁, η₂, d_u, d_v) = (3, 2, 2, 10, 4)`, with the correctness bound `2⁻⁹⁰` of
`CorrectnessCompressed`, the coin condition and the collision weight `2⁻⁷¹`.
At `d_u = 10` a `Compress_{10}` fibre holds at most four consecutive residues, since
`4 · 1024 > 3329`, and at `η₂ = 2` at most `15` of the `16` bit windows of one coefficient
of `e₁` put it in a given fibre. Two seeds that encrypt a message to the same ciphertext agree
on the compressed `u = Aᵀ r + e₁`, so for fixed `r` and `e₂` at most `15^768` of the
`16^768` blocks of `e₁` give the target ciphertext.

## Main results

* `mlkem768_hcoin` — the coin condition: encryption with the all-zero seed decrypts
* `card_compress10_fiber_le` — at most `15` windows at `η = 2` put a coefficient in a given
  `Compress_{10}` fibre
* `mlkem768_collProb_le` — two uniform seeds collide with probability at most
  `15^768 / 2^3072` at every key and message
* `mlkem768_collWeight_le_two_pow` — the coin-collision weight is at most `2⁻⁷¹`
* `mlkem768_qindcca_fips_two_pow` — the FIPS 203 IND-CCA bound of ML-KEM-768
  at the correctness term `2⁻⁹⁰`, the collision term `2⁻⁷¹` and `|Z|⁻¹ = 2⁻²⁵⁶`
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Crypto.MLKEM.MLKEMRankInstance

open Finset
open CatCrypt.Util
open CatCrypt.Crypto.MLKEM.MLKEM512Instance (Msg PrfBlock)
open CatCrypt.Crypto.MLKEM.SamplerCbd (Win windowVal windowMap)
open CatCrypt.Quantum.QROM (collProb collWeight)
open CatCrypt.Crypto.MLKEM.PRFOracle (avg avg_mono avg_const)
open CatCrypt.Crypto.MLKEM.CollisionSpread (avg_ite_eq_card collWeight_mapCiphertext_toScheme_eq
  windowVal_bounds)
open CatCrypt.Crypto.MLKEM.MLKEM512Instance (samplePoly msgEncode msgDecode ringAdd ringSub)
open CatCrypt.Crypto.MLKEM.CompressedPKE (compressPoly decompressPoly)
open scoped ENNReal

/-! ## The coin hypothesis -/

/-- The all-zero PRF output blocks of one ML-KEM-768 encryption. -/
def zeroSeed768 : PrfVecBlock 3 2 × PrfVecBlock 3 2 × PrfBlock 2 :=
  (fun _ _ => 0, fun _ _ => 0, fun _ => 0)

/-- **The coin hypothesis of ML-KEM-768.** Under every key pair, encryption of `m` with the
all-zero seed decrypts to `m`: the ciphertext is `(Compress_{10} 0, Compress_4 (Encode m))`,
and `Compress₁ ∘ Decompress_4 ∘ Compress_4 ∘ Decompress₁` is the identity. -/
theorem mlkem768_hcoin : ∀ pk sk, (compScheme 3 2 2 10 4).keygen (pk, sk) ≠ 0 → ∀ m, ∃ ρ,
    (compScheme 3 2 2 10 4).dec sk ((compScheme 3 2 2 10 4).enc pk m ρ) = some m := by
  intro (pk : Mat 3 × Vec 3) (sk : Vec 3) _ (m : Msg)
  refine ⟨zeroSeed768, ?_⟩
  have hdot : ∀ v : Vec 3, vecDot v 0 = 0 := by
    intro v
    simp [vecDot, MLKEM512Hypotheses.ringMul_zero]
  have hu : vecAdd (matVecMul (matTranspose pk.1) 0) (0 : Vec 3) = 0 := by
    funext j
    simp [vecAdd, matVecMul, MLKEM512Hypotheses.ringMul_zero]
  have h0 : Compress.decompress_d 10 (Compress.compress_d 10 0) = 0 := by decide
  have hz : (fun j => decompressPoly 10 (compressPoly 10 ((0 : Vec 3) j))) = (0 : Vec 3) := by
    funext j i
    simp only [decompressPoly, compressPoly, Pi.zero_apply]
    exact h0
  have hrt : ∀ b : Bool, MLKEM512Instance.compress1
      (Compress.decompress_d 4 (Compress.compress_d 4 (MLKEM512Instance.decompress1 b))) = b := by
    decide
  have hmsg : msgDecode (ringSub (decompressPoly 4 (compressPoly 4 (msgEncode m))) 0) = m := by
    funext i
    simp only [msgDecode, ringSub, decompressPoly, compressPoly, sub_zero, msgEncode]
    exact hrt (m i)
  have hv : ringAdd (ringAdd (vecDot pk.2 0) 0) (msgEncode m) = msgEncode m := by
    simp [ringAdd, hdot pk.2]
  change some (msgDecode (ringSub (decompressPoly 4 (compressPoly 4 (ringAdd (ringAdd
      (vecDot pk.2 (sampleVec 3 2 fun _ _ => 0)) (samplePoly 2 fun _ => 0)) (msgEncode m))))
    (vecDot sk fun j => decompressPoly 10 (compressPoly 10 (vecAdd (matVecMul (matTranspose pk.1)
      (sampleVec 3 2 fun _ _ => 0)) (sampleVec 3 2 fun _ _ => 0) j))))) = some m
  rw [sampleVec_zero, MLKEM512Hypotheses.samplePoly_zero, hu, hv, hz, hdot, hmsg]

/-! ## The fibres of `Compress_{10}` -/

/-- The representative of `Compress_{10} y` over `ℕ`. -/
theorem compress10_val (y : ZMod 3329) :
    (Compress.compress_d 10 y).val = (1024 * y.val + 1664) / 3329 % 1024 := by
  simp [Compress.compress_d, ZMod.val_natCast, Compress.q]

/-- Two shifts `a`, `b ∈ [-2, 2]` of a residue with the same `Compress_{10}` image differ by
at most three. -/
theorem compress10_shift_close (w : Zq3329) (a b : ℤ) (ha : -2 ≤ a ∧ a ≤ 2) (hb : -2 ≤ b ∧ b ≤ 2)
    (h : Compress.compress_d 10 (w + Zq3329.fromInt a) =
      Compress.compress_d 10 (w + Zq3329.fromInt b)) :
    a ≤ b + 3 ∧ b ≤ a + 3 := by
  have h' := congrArg ZMod.val h
  rw [compress10_val, compress10_val, val_add_fromInt, val_add_fromInt] at h'
  have := ZMod.val_lt w
  grind

/-- At most `15` of the `16` windows at `η = 2` have value in `[j, j + 3]`. -/
theorem card_win2_quad_le (j : ℤ) :
    (univ.filter fun w : Win 2 => j ≤ windowVal w ∧ windowVal w ≤ j + 3).card ≤ 15 := by
  by_cases hj : -5 ≤ j ∧ j ≤ 2
  · obtain ⟨hj₁, hj₂⟩ := hj
    interval_cases j <;> decide
  · have hemp : (univ.filter fun w : Win 2 => j ≤ windowVal w ∧ windowVal w ≤ j + 3) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w _ hw
      have := windowVal_bounds w
      omega
    rw [hemp, card_empty]
    exact Nat.zero_le _

/-- **The point mass of a `Compress_{10}` fibre at `η = 2`.** At most `15` of the `16` windows
at `η = 2` put `a` plus their centered-binomial value in a given `Compress_{10}` fibre. -/
theorem card_compress10_fiber_le (a : Zq3329) (y : ZMod (2 ^ 10)) :
    (univ.filter fun w : Win 2 =>
      Compress.compress_d 10 (a + Zq3329.fromInt (windowVal w)) = y).card ≤ 15 := by
  set S := univ.filter fun w : Win 2 =>
    Compress.compress_d 10 (a + Zq3329.fromInt (windowVal w)) = y with hS
  rcases S.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, card_empty]
    exact Nat.zero_le _
  · obtain ⟨w₀, hw₀, hmin⟩ := S.exists_min_image windowVal hne
    refine (card_le_card ?_).trans (card_win2_quad_le (windowVal w₀))
    intro w hw
    rw [mem_filter]
    have h1 := hmin w hw
    rw [hS, mem_filter] at hw hw₀
    have h2 := (compress10_shift_close a _ _ (windowVal_bounds w) (windowVal_bounds w₀)
      (hw.2.trans hw₀.2.symm)).1
    exact ⟨mem_univ _, h1, h2⟩

/-! ## The `e₁` blocks with a given compressed `u` -/

/-- The `768` bit windows of a rank-3 block at `η = 2`, indexed by component and
coefficient. -/
def blockWindows2Rank3 : PrfVecBlock 3 2 ≃ (Fin 3 → Fin 256 → Win 2) :=
  Equiv.piCongrRight fun _ =>
    Equiv.ofBijective _ (SamplerCbd.windowMap_bijective 2 (by norm_num))

/-- **At most `15^768` blocks `e` put `a + e` in a given `Compress_{10}` image.** -/
theorem card_block_fiber768_le (a : Vec 3) (y : Fin 3 → Fin 256 → ZMod (2 ^ 10)) :
    (univ.filter fun e : PrfVecBlock 3 2 =>
      ∀ j i, Compress.compress_d 10 (a j i + sampleVec 3 2 e j i) = y j i).card ≤ 15 ^ 768 := by
  have hset : (univ.filter fun e : PrfVecBlock 3 2 =>
      ∀ j i, Compress.compress_d 10 (a j i + sampleVec 3 2 e j i) = y j i) =
      (Fintype.piFinset fun j => Fintype.piFinset fun i => univ.filter fun w : Win 2 =>
        Compress.compress_d 10 (a j i + Zq3329.fromInt (windowVal w)) = y j i).map
          blockWindows2Rank3.symm.toEmbedding := by
    ext e
    simp [mem_map_equiv, Fintype.mem_piFinset, blockWindows2Rank3, sampleVec,
      SamplerCbd.samplePoly_eq]
  rw [hset, card_map, Fintype.card_piFinset]
  calc ∏ j : Fin 3, (Fintype.piFinset fun i => univ.filter fun w : Win 2 =>
        Compress.compress_d 10 (a j i + Zq3329.fromInt (windowVal w)) = y j i).card
      ≤ ∏ _j : Fin 3, 15 ^ 256 := by
        gcongr with j
        rw [Fintype.card_piFinset]
        exact (Finset.prod_le_pow_card _ _ 15 fun i _ => card_compress10_fiber_le _ _).trans
          (by simp)
    _ = 15 ^ 768 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

set_option linter.constructorNameAsVariable false in
/-- **At most `|r| · |e₂| · 15^768` seeds satisfy a predicate that fixes the compressed `u`.**
A predicate on seeds under which every coefficient of `Compress_{10} (Aᵀ r + e₁)` takes a given
value holds on at most `|r| · |e₂| · 15^768` seeds. -/
theorem card_filter_compress_u768_le (A : Mat 3) (y : Fin 3 → Fin 256 → ZMod (2 ^ 10))
    (p : PrfVecBlock 3 2 × PrfVecBlock 3 2 × PrfBlock 2 → Prop) [DecidablePred p]
    (hp : ∀ sd, p sd → ∀ j i, Compress.compress_d 10
      (matVecMul (matTranspose A) (sampleVec 3 2 sd.1) j i + sampleVec 3 2 sd.2.1 j i) = y j i) :
    (univ.filter p).card ≤
      Fintype.card (PrfVecBlock 3 2) * Fintype.card (PrfBlock 2) * 15 ^ 768 := by
  rw [card_eq_sum_card_fiberwise (f := fun sd : PrfVecBlock 3 2 × PrfVecBlock 3 2 × PrfBlock 2 =>
    (sd.1, sd.2.2)) (t := univ) (fun _ _ => by simp)]
  calc ∑ b : PrfVecBlock 3 2 × PrfBlock 2,
        ((univ.filter p).filter fun sd => (sd.1, sd.2.2) = b).card
      ≤ ∑ _b : PrfVecBlock 3 2 × PrfBlock 2, 15 ^ 768 := by
        refine sum_le_sum fun b _ => ?_
        refine (card_le_card_of_injOn (fun sd => sd.2.1) ?_ ?_).trans
          (card_block_fiber768_le (matVecMul (matTranspose A) (sampleVec 3 2 b.1)) y)
        · intro sd hsd
          simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hsd ⊢
          obtain ⟨hpsd, hb⟩ := hsd
          rw [← hb]
          exact hp sd hpsd
        · intro sd₁ h₁ sd₂ h₂ heq
          simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h₁ h₂
          grind
    _ = Fintype.card (PrfVecBlock 3 2) * Fintype.card (PrfBlock 2) * 15 ^ 768 := by
        generalize (15 : ℕ) ^ 768 = X
        rw [Finset.sum_const_nat fun _ _ => rfl, card_univ, Fintype.card_prod]

/-- `PrfVecBlock 3 2` has `2 ^ 3072` elements. -/
theorem card_prfVecBlock_three_two : Fintype.card (PrfVecBlock 3 2) = 2 ^ 3072 := by
  rw [Fintype.card_fun, card_prfBlock_two, Fintype.card_fin, ← pow_mul]

/-- **The collision probability at every key and message.** Two uniform seeds give the same
ML-KEM-768 ciphertext with probability at most `15^768 / 2^3072`. -/
theorem mlkem768_collProb_le (pk : Mat 3 × Vec 3) (m : Msg) :
    collProb (compScheme 3 2 2 10 4) pk m ≤ (15 ^ 768 : ℝ≥0∞) / 2 ^ 3072 := by
  change avg (fun r : PrfVecBlock 3 2 × PrfVecBlock 3 2 × PrfBlock 2 =>
    avg fun r' : PrfVecBlock 3 2 × PrfVecBlock 3 2 × PrfBlock 2 =>
      if (compScheme 3 2 2 10 4).enc pk m r' = (compScheme 3 2 2 10 4).enc pk m r then
        (1 : ℝ≥0∞) else 0) ≤ _
  refine (avg_mono fun r => ?_).trans (avg_const _).le
  classical
  calc _ = ((univ.filter fun r' : PrfVecBlock 3 2 × PrfVecBlock 3 2 × PrfBlock 2 =>
          (compScheme 3 2 2 10 4).enc pk m r' = (compScheme 3 2 2 10 4).enc pk m r).card :
            ℝ≥0∞) * (Fintype.card (PrfVecBlock 3 2 × PrfVecBlock 3 2 × PrfBlock 2) : ℝ≥0∞)⁻¹ := by
        convert avg_ite_eq_card fun r' : PrfVecBlock 3 2 × PrfVecBlock 3 2 × PrfBlock 2 =>
          (compScheme 3 2 2 10 4).enc pk m r' = (compScheme 3 2 2 10 4).enc pk m r
    _ ≤ _ := ?_
  have hc := card_filter_compress_u768_le pk.1
    (fun j i => ((compScheme 3 2 2 10 4).enc pk m r).1 j i)
    (fun r' => (compScheme 3 2 2 10 4).enc pk m r' = (compScheme 3 2 2 10 4).enc pk m r)
    (fun sd h j i => congrArg (fun c' : CompressedPKE.CompressedCT 3 10 4 => c'.1 j i) h)
  have hN : Fintype.card (PrfVecBlock 3 2 × PrfVecBlock 3 2 × PrfBlock 2) =
      Fintype.card (PrfVecBlock 3 2) * Fintype.card (PrfBlock 2) * 2 ^ 3072 := by
    rw [Fintype.card_prod, Fintype.card_prod, card_prfVecBlock_three_two]
    generalize (2 : ℕ) ^ 3072 = a
    ring
  have hc' := (Nat.cast_le (α := ℝ≥0∞)).mpr hc
  rw [hN, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc'
  have hY : (2 : ℝ≥0∞) ^ 3072 ≠ 0 := pow_ne_zero _ two_ne_zero
  have hY' : (2 : ℝ≥0∞) ^ 3072 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hN0 : ((Fintype.card (PrfVecBlock 3 2) : ℝ≥0∞) * Fintype.card (PrfBlock 2)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Fintype.card_ne_zero) (by exact_mod_cast Fintype.card_ne_zero)
  have hNt : ((Fintype.card (PrfVecBlock 3 2) : ℝ≥0∞) * Fintype.card (PrfBlock 2)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  generalize (15 : ℝ≥0∞) ^ 768 = X at hc' ⊢
  generalize (2 : ℝ≥0∞) ^ 3072 = Y at hY hY' ⊢
  generalize ((Fintype.card (PrfVecBlock 3 2) : ℝ≥0∞) * Fintype.card (PrfBlock 2)) = N
    at hc' hN0 hNt ⊢
  calc _ ≤ N * X * (N * Y)⁻¹ := mul_le_mul_left hc' _
    _ = X / Y := by
        rw [← div_eq_mul_inv]
        exact ENNReal.mul_div_mul_left _ _ hN0 hNt

/-- **The coin-collision weight of ML-KEM-768** is at most `15^768 / 2^3072`. -/
theorem mlkem768_collWeight_le :
    collWeight (compScheme 3 2 2 10 4) ≤ (15 ^ 768 : ℝ≥0∞) / 2 ^ 3072 := by
  refine (collWeight_mapCiphertext_toScheme_eq (paramsOfRankEta 3 2 2) _ _).trans_le ?_
  exact (avg_mono fun A => (avg_mono fun ks => (avg_mono fun m' =>
    mlkem768_collProb_le _ m').trans (avg_const _).le).trans (avg_const _).le).trans
      (avg_const _).le

set_option exponentiation.threshold 5000 in
/-- `15^768 · 2^71 ≤ 2^3072`. -/
theorem fifteen_pow_mul_two_pow_le : 15 ^ 768 * 2 ^ 71 ≤ 2 ^ 3072 :=
  Nat.le_of_ble_eq_true rfl

/-- **The coin-collision weight of ML-KEM-768** is at most `2⁻⁷¹`. -/
theorem mlkem768_collWeight_le_two_pow :
    collWeight (compScheme 3 2 2 10 4) ≤ ((2 : ℝ≥0∞) ^ 71)⁻¹ := by
  refine mlkem768_collWeight_le.trans ?_
  rw [ENNReal.le_inv_iff_mul_le, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]
  exact_mod_cast fifteen_pow_mul_two_pow_le

end CatCrypt.Crypto.MLKEM.MLKEMRankInstance

open scoped ENNReal

namespace CatCrypt.Crypto.MLKEM.MLKEM768QROM

open CatCrypt.Quantum CatCrypt.Quantum.QROM
open MLWE_PKE_Basic (PK)
open MLKEMRankInstance (paramsOfRankEta compScheme mlkem768Compressed_corrWorst_le_two_pow
  mlkem768_hcoin mlkem768_collWeight_le_two_pow)
open CompressedPKE (CompressedCT compressCT decompressCT)
open MLKEMQROMParamSet (qindcca_rank_le qindccaBound qMLWEParamBound)
open MLKEM512QROMFinal (Bytes32 card_bytes32)

variable {m₁ m₂ n w q k c a : ℕ}

open scoped Classical in
/-- **The FIPS 203 Fujisaki–Okamoto KEM ML-KEM-768 in the quantum random-oracle model.**
For every quantum adversary `A` with `k` decapsulation rounds and `q` oracle queries, and
all polynomial-oracle data `PG`, `PJ`, `PH`, `PT` (`PH` at the classical decidable
equality on `Bytes32` that the statements of `PolyOracle` use for a generic key type), the
IND-CCA advantage is at most
`qindccaBound q k W_true W_false 2⁻⁹⁰ 2⁻⁷¹ 2⁻²⁵⁶` written out, with the module-LWE terms
`W_b = qMLWEParamBound … (nfKEM A) b 2⁻⁹⁰` of the reductions, the correctness error `2⁻⁹⁰`,
the coin-collision weight `2⁻⁷¹` and the term `2⁻²⁵⁶` of the 32-byte rejection seed. -/
theorem mlkem768_qindcca_fips_two_pow (hpk : PK (paramsOfRankEta 3 2 2).toBasic → Bytes32)
    (eG : ((paramsOfRankEta 3 2 2).PT × Bytes32) ≃ Fin m₁)
    (eJ : (Bytes32 × CompressedCT 3 10 4) ≃ Fin m₂)
    (eKR : (Bytes32 × (paramsOfRankEta 3 2 2).Seed) ≃ Fin n)
    (eC : CompressedCT 3 10 4 ≃ Fin c) (eKa : Bytes32 ≃ Fin a)
    [NeZero n] [NeZero c] [NeZero a] [NeZero (flatQ q k q)] [NeZero (m₁ + m₂)]
    (PG : PolyData (Fin m₁) (Fin n)) (PJ : PolyData (Fin m₂) (Fin n))
    (PH : @PolyData (CompressedCT 3 10 4) Bytes32 _ fun a b => Classical.propDecidable (a = b))
    (PT : PolyData (CompressedCT 3 10 4) (Fin n))
    (A : KEMQAdv m₁ m₂ n w q k c a (PK (paramsOfRankEta 3 2 2).toBasic)
      (CompressedCT 3 10 4) Bytes32) :
    qINDCCAAdvantage (compScheme 3 2 2 10 4) hpk eG eJ eKR eC eKa A ≤
      (4 * ((flatQ q k q : ℝ≥0∞) * (4 * (flatQ q k q : ℝ≥0∞) *
          (qMLWEParamBound (paramsOfRankEta 3 2 2) (compressCT 3 10 4) (decompressCT 3 10 4)
              hpk eG eJ eKR eC eKa PG PJ PH PT (nfKEM A) true (2 ^ 90)⁻¹ +
            (2 ^ 90 : ℝ≥0∞)⁻¹))) ^ (1 / 2 : ℝ) +
        (8 * (flatQ q k q : ℝ≥0∞) * ((2 ^ 90 : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ) +
          ((2 ^ 90 : ℝ≥0∞)⁻¹ + (2 ^ 71 : ℝ≥0∞)⁻¹) +
          8 * (flatQ q k q : ℝ≥0∞) * ((2 ^ 90 : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ)) +
        4 * ((flatQ q k q : ℝ≥0∞) * (4 * (flatQ q k q : ℝ≥0∞) *
          (qMLWEParamBound (paramsOfRankEta 3 2 2) (compressCT 3 10 4) (decompressCT 3 10 4)
              hpk eG eJ eKR eC eKa PG PJ PH PT (nfKEM A) false (2 ^ 90)⁻¹ +
            (2 ^ 90 : ℝ≥0∞)⁻¹))) ^ (1 / 2 : ℝ)) +
      2 * (8 * (flatQ q k q : ℝ≥0∞) * ((2 ^ 256 : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ) +
        (8 * (flatQ (q + 4) k q : ℝ≥0∞) * ((2 ^ 90 : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ) +
          (2 ^ 90 : ℝ≥0∞)⁻¹ +
          8 * (flatQ q k q : ℝ≥0∞) * ((2 ^ 90 : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ))) := by
  have h := qindcca_rank_le 3 2 2 10 4 hpk eG eJ eKR eC eKa PG PJ PH PT A _ _
    mlkem768Compressed_corrWorst_le_two_pow mlkem768_hcoin mlkem768_collWeight_le_two_pow
  unfold qindccaBound at h
  rwa [card_bytes32, Nat.cast_pow, Nat.cast_ofNat] at h

end CatCrypt.Crypto.MLKEM.MLKEM768QROM

end
