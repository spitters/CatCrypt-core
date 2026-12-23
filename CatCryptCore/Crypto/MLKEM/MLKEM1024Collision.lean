/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.MLKEM.MLKEM1024Bounds
public import CatCryptCore.Crypto.MLKEM.CollisionSpreadBound

/-!
# The collision weight of ML-KEM-1024

The collision weight of the ML-KEM-1024 K-PKE, the third per-set fact that the parameter-set
bound of `MLKEMQROMParamSet` takes.

At `d_u = 11` the bound holds at every key and message. A `Compress_{11}` fibre holds at most
two consecutive residues, since `2 · 2048 > 3329`, and at `η₂ = 2` at most `6 + 4 = 10` of the
`16` bit windows of one coefficient of `e₁` put it in a given fibre. Two seeds that encrypt
a message to the same ciphertext agree on the compressed `u = Aᵀ r + e₁`, so for fixed `r`
and `e₂` at most `10^1024` of the `16^1024` blocks of `e₁` give the target ciphertext.

## Main results

* `card_compress11_fiber_le` — at most `10` windows at `η = 2` put a coefficient in a given
  `Compress_{11}` fibre
* `card_filter_compress_u_le` — at most `|r| · |e₂| · 10^1024` seeds give a given compressed `u`
* `mlkem1024_collProb_le` — at every key and message, two uniform seeds collide with probability
  at most `10^1024 / 2^4096`
* `mlkem1024_collWeight_le` — the coin-collision weight is at most `10^1024 / 2^4096`
* `mlkem1024_collWeight_le_two_pow` — the coin-collision weight is at most `2⁻⁶⁹⁴`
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
open scoped ENNReal

/-! ## The fibres of `Compress_{11}` -/

/-- The representative of `Compress_{11} y` over `ℕ`. -/
theorem compress11_val (y : ZMod 3329) :
    (Compress.compress_d 11 y).val = (2048 * y.val + 1664) / 3329 % 2048 := by
  simp [Compress.compress_d, ZMod.val_natCast, Compress.q]

/-- Two shifts `a`, `b ∈ [-2, 2]` of a residue with the same `Compress_{11}` image differ by
at most one. -/
theorem compress11_shift_close (w : Zq3329) (a b : ℤ) (ha : -2 ≤ a ∧ a ≤ 2) (hb : -2 ≤ b ∧ b ≤ 2)
    (h : Compress.compress_d 11 (w + Zq3329.fromInt a) =
      Compress.compress_d 11 (w + Zq3329.fromInt b)) :
    a ≤ b + 1 ∧ b ≤ a + 1 := by
  have h' := congrArg ZMod.val h
  rw [compress11_val, compress11_val, val_add_fromInt, val_add_fromInt] at h'
  have := ZMod.val_lt w
  grind

/-- At most `10` of the `16` windows at `η = 2` have value `j` or `j + 1`. -/
theorem card_win2_pair_le (j : ℤ) :
    (univ.filter fun w : Win 2 => windowVal w = j ∨ windowVal w = j + 1).card ≤ 10 := by
  by_cases hj : -3 ≤ j ∧ j ≤ 2
  · obtain ⟨hj₁, hj₂⟩ := hj
    interval_cases j <;> decide
  · have hemp : (univ.filter fun w : Win 2 => windowVal w = j ∨ windowVal w = j + 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w _ hw
      have := windowVal_bounds w
      omega
    rw [hemp, card_empty]
    exact Nat.zero_le _

/-- **The point mass of a `Compress_{11}` fibre at `η = 2`.** At most `10` of the `16` windows
at `η = 2` put `a` plus their centered-binomial value in a given `Compress_{11}` fibre. -/
theorem card_compress11_fiber_le (a : Zq3329) (y : ZMod (2 ^ 11)) :
    (univ.filter fun w : Win 2 =>
      Compress.compress_d 11 (a + Zq3329.fromInt (windowVal w)) = y).card ≤ 10 := by
  set S := univ.filter fun w : Win 2 =>
    Compress.compress_d 11 (a + Zq3329.fromInt (windowVal w)) = y with hS
  rcases S.eq_empty_or_nonempty with hemp | ⟨w₀, hw₀⟩
  · rw [hemp, card_empty]
    exact Nat.zero_le _
  · have hclose : ∀ w ∈ S, ∀ w' ∈ S, windowVal w ≤ windowVal w' + 1 := by
      intro w hw w' hw'
      rw [hS, mem_filter] at hw hw'
      exact (compress11_shift_close a _ _ (windowVal_bounds w) (windowVal_bounds w')
        (hw.2.trans hw'.2.symm)).1
    by_cases hlow : ∃ w ∈ S, windowVal w = windowVal w₀ - 1
    · obtain ⟨w₁, hw₁, hv₁⟩ := hlow
      refine (card_le_card ?_).trans (card_win2_pair_le (windowVal w₀ - 1))
      intro w hw
      rw [mem_filter]
      have := hclose w hw w₁ hw₁
      have := hclose w₀ hw₀ w hw
      exact ⟨mem_univ _, by omega⟩
    · refine (card_le_card ?_).trans (card_win2_pair_le (windowVal w₀))
      intro w hw
      rw [mem_filter]
      have := hclose w hw w₀ hw₀
      have := hclose w₀ hw₀ w hw
      refine ⟨mem_univ _, ?_⟩
      by_contra hne
      exact hlow ⟨w, hw, by omega⟩

/-! ## The `e₁` blocks with a given compressed `u` -/

/-- The `1024` bit windows of a rank-4 block at `η = 2`, indexed by component and
coefficient. -/
def blockWindows2 : PrfVecBlock 4 2 ≃ (Fin 4 → Fin 256 → Win 2) :=
  Equiv.piCongrRight fun _ =>
    Equiv.ofBijective _ (SamplerCbd.windowMap_bijective 2 (by norm_num))

/-- **At most `10^1024` blocks `e` put `a + e` in a given `Compress_{11}` image.** -/
theorem card_block_fiber_le (a : Vec 4) (y : Fin 4 → Fin 256 → ZMod (2 ^ 11)) :
    (univ.filter fun e : PrfVecBlock 4 2 =>
      ∀ j i, Compress.compress_d 11 (a j i + sampleVec 4 2 e j i) = y j i).card ≤ 10 ^ 1024 := by
  have hset : (univ.filter fun e : PrfVecBlock 4 2 =>
      ∀ j i, Compress.compress_d 11 (a j i + sampleVec 4 2 e j i) = y j i) =
      (Fintype.piFinset fun j => Fintype.piFinset fun i => univ.filter fun w : Win 2 =>
        Compress.compress_d 11 (a j i + Zq3329.fromInt (windowVal w)) = y j i).map
          blockWindows2.symm.toEmbedding := by
    ext e
    simp [mem_map_equiv, Fintype.mem_piFinset, blockWindows2, sampleVec, SamplerCbd.samplePoly_eq]
  rw [hset, card_map, Fintype.card_piFinset]
  calc ∏ j : Fin 4, (Fintype.piFinset fun i => univ.filter fun w : Win 2 =>
        Compress.compress_d 11 (a j i + Zq3329.fromInt (windowVal w)) = y j i).card
      ≤ ∏ _j : Fin 4, 10 ^ 256 := by
        gcongr with j
        rw [Fintype.card_piFinset]
        exact (Finset.prod_le_pow_card _ _ 10 fun i _ => card_compress11_fiber_le _ _).trans
          (by simp)
    _ = 10 ^ 1024 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

/-! ## The seeds with a given ciphertext -/

set_option linter.constructorNameAsVariable false in
/-- **At most `|r| · |e₂| · 10^1024` seeds satisfy a predicate that fixes the compressed `u`.**
A predicate on seeds under which every coefficient of `Compress_{11} (Aᵀ r + e₁)` takes a given
value holds on at most `|r| · |e₂| · 10^1024` seeds. -/
theorem card_filter_compress_u_le (A : Mat 4) (y : Fin 4 → Fin 256 → ZMod (2 ^ 11))
    (p : PrfVecBlock 4 2 × PrfVecBlock 4 2 × PrfBlock 2 → Prop) [DecidablePred p]
    (hp : ∀ sd, p sd → ∀ j i, Compress.compress_d 11
      (matVecMul (matTranspose A) (sampleVec 4 2 sd.1) j i + sampleVec 4 2 sd.2.1 j i) = y j i) :
    (univ.filter p).card ≤
      Fintype.card (PrfVecBlock 4 2) * Fintype.card (PrfBlock 2) * 10 ^ 1024 := by
  rw [card_eq_sum_card_fiberwise (f := fun sd : PrfVecBlock 4 2 × PrfVecBlock 4 2 × PrfBlock 2 =>
    (sd.1, sd.2.2)) (t := univ) (fun _ _ => by simp)]
  calc ∑ b : PrfVecBlock 4 2 × PrfBlock 2,
        ((univ.filter p).filter fun sd => (sd.1, sd.2.2) = b).card
      ≤ ∑ _b : PrfVecBlock 4 2 × PrfBlock 2, 10 ^ 1024 := by
        refine sum_le_sum fun b _ => ?_
        refine (card_le_card_of_injOn (fun sd => sd.2.1) ?_ ?_).trans
          (card_block_fiber_le (matVecMul (matTranspose A) (sampleVec 4 2 b.1)) y)
        · intro sd hsd
          simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hsd ⊢
          obtain ⟨hpsd, hb⟩ := hsd
          rw [← hb]
          exact hp sd hpsd
        · intro sd₁ h₁ sd₂ h₂ heq
          simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h₁ h₂
          grind
    _ = Fintype.card (PrfVecBlock 4 2) * Fintype.card (PrfBlock 2) * 10 ^ 1024 := by
        generalize (10 : ℕ) ^ 1024 = X
        rw [Finset.sum_const_nat fun _ _ => rfl, card_univ, Fintype.card_prod]

/-- `PrfBlock 2` has `2 ^ 1024` elements. -/
theorem card_prfBlock_two : Fintype.card (PrfBlock 2) = 2 ^ 1024 := by
  rw [Fintype.card_fun, SamplerCbd.card_uint8, Fintype.card_fin, show (256 : ℕ) = 2 ^ 8 from rfl,
    ← pow_mul]

/-- `PrfVecBlock 4 2` has `2 ^ 4096` elements. -/
theorem card_prfVecBlock_four_two : Fintype.card (PrfVecBlock 4 2) = 2 ^ 4096 := by
  rw [Fintype.card_fun, card_prfBlock_two, Fintype.card_fin, ← pow_mul]

/-- **The collision probability at every key and message.** Two uniform seeds give the same
ML-KEM-1024 ciphertext with probability at most `10^1024 / 2^4096`. -/
theorem mlkem1024_collProb_le (pk : Mat 4 × Vec 4) (m : Msg) :
    collProb mlkem1024CompressedScheme pk m ≤ (10 ^ 1024 : ℝ≥0∞) / 2 ^ 4096 := by
  change avg (fun r : PrfVecBlock 4 2 × PrfVecBlock 4 2 × PrfBlock 2 =>
    avg fun r' : PrfVecBlock 4 2 × PrfVecBlock 4 2 × PrfBlock 2 =>
      if mlkem1024CompressedScheme.enc pk m r' = mlkem1024CompressedScheme.enc pk m r then
        (1 : ℝ≥0∞) else 0) ≤ _
  refine (avg_mono fun r => ?_).trans (avg_const _).le
  classical
  calc _ = ((univ.filter fun r' : PrfVecBlock 4 2 × PrfVecBlock 4 2 × PrfBlock 2 =>
          mlkem1024CompressedScheme.enc pk m r' = mlkem1024CompressedScheme.enc pk m r).card :
            ℝ≥0∞) * (Fintype.card (PrfVecBlock 4 2 × PrfVecBlock 4 2 × PrfBlock 2) : ℝ≥0∞)⁻¹ := by
        convert avg_ite_eq_card fun r' : PrfVecBlock 4 2 × PrfVecBlock 4 2 × PrfBlock 2 =>
          mlkem1024CompressedScheme.enc pk m r' = mlkem1024CompressedScheme.enc pk m r
    _ ≤ _ := ?_
  have hc := card_filter_compress_u_le pk.1
    (fun j i => (mlkem1024CompressedScheme.enc pk m r).1 j i)
    (fun r' => mlkem1024CompressedScheme.enc pk m r' = mlkem1024CompressedScheme.enc pk m r)
    (fun sd h j i => congrArg (fun c' : CompressedPKE.CompressedCT 4 11 5 => c'.1 j i) h)
  have hN : Fintype.card (PrfVecBlock 4 2 × PrfVecBlock 4 2 × PrfBlock 2) =
      Fintype.card (PrfVecBlock 4 2) * Fintype.card (PrfBlock 2) * 2 ^ 4096 := by
    rw [Fintype.card_prod, Fintype.card_prod, card_prfVecBlock_four_two]
    generalize (2 : ℕ) ^ 4096 = a
    ring
  have hc' := (Nat.cast_le (α := ℝ≥0∞)).mpr hc
  rw [hN, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc'
  have hY : (2 : ℝ≥0∞) ^ 4096 ≠ 0 := pow_ne_zero _ two_ne_zero
  have hY' : (2 : ℝ≥0∞) ^ 4096 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hN0 : ((Fintype.card (PrfVecBlock 4 2) : ℝ≥0∞) * Fintype.card (PrfBlock 2)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Fintype.card_ne_zero) (by exact_mod_cast Fintype.card_ne_zero)
  have hNt : ((Fintype.card (PrfVecBlock 4 2) : ℝ≥0∞) * Fintype.card (PrfBlock 2)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  generalize (10 : ℝ≥0∞) ^ 1024 = X at hc' ⊢
  generalize (2 : ℝ≥0∞) ^ 4096 = Y at hY hY' ⊢
  generalize ((Fintype.card (PrfVecBlock 4 2) : ℝ≥0∞) * Fintype.card (PrfBlock 2)) = N
    at hc' hN0 hNt ⊢
  calc _ ≤ N * X * (N * Y)⁻¹ := mul_le_mul_left hc' _
    _ = X / Y := by
        rw [← div_eq_mul_inv]
        exact ENNReal.mul_div_mul_left _ _ hN0 hNt

/-- **The coin-collision weight of ML-KEM-1024** is at most `10^1024 / 2^4096`. -/
theorem mlkem1024_collWeight_le :
    collWeight mlkem1024CompressedScheme ≤ (10 ^ 1024 : ℝ≥0∞) / 2 ^ 4096 := by
  refine (collWeight_mapCiphertext_toScheme_eq (paramsOfRankEta 4 2 2) _ _).trans_le ?_
  exact (avg_mono fun A => (avg_mono fun ks => (avg_mono fun m' =>
    mlkem1024_collProb_le _ m').trans (avg_const _).le).trans (avg_const _).le).trans
      (avg_const _).le

set_option exponentiation.threshold 5000 in
/-- `10^1024 · 2^694 ≤ 2^4096`. -/
theorem ten_pow_mul_two_pow_le : 10 ^ 1024 * 2 ^ 694 ≤ 2 ^ 4096 :=
  Nat.le_of_ble_eq_true rfl

/-- **The coin-collision weight of ML-KEM-1024** is at most `2⁻⁶⁹⁴`. -/
theorem mlkem1024_collWeight_le_two_pow :
    collWeight mlkem1024CompressedScheme ≤ ((2 : ℝ≥0∞) ^ 694)⁻¹ := by
  refine mlkem1024_collWeight_le.trans ?_
  rw [ENNReal.le_inv_iff_mul_le, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]
  exact_mod_cast ten_pow_mul_two_pow_le

end CatCrypt.Crypto.MLKEM.MLKEMRankInstance
