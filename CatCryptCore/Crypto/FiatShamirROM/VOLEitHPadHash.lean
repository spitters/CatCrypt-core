/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.VOLEitHOneTree

/-!
# Universality of the padded consistency hash

The consistency hash of the VOLE-in-the-head instances is `[H₀ | I]`: a block `H₀` on the
witness and mask rows and the identity on the pad rows (FAEST specification v2.0, Proposition
4.6). If `H₀ c1 u` takes each value with probability at most `εH` over the first challenge, for
each nonzero `u` over the unpadded rows, then `[H₀ | I] z` vanishes with probability at most
`εH` for each nonzero `z`. The EUF-CMA bounds at the one-tree commitment follow with the
hypothesis on `H₀`.

## Main definitions

* `baumPadHash` — the padded hash `[H₀ | I]` embedded in `K`.

## Main statements

* `baumPadHash_univ` — the universality of the padded hash from that of the block.
* `sdith_eufcma_le_oneTree'`, `PERKSig.Spec.perk_eufcma_le_oneTree'` — the one-tree bounds
  with the hypothesis on the block.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM.VOLEitH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.FiatShamirROM
open CatCrypt.Crypto.FAEST.GgmTreeV3 (GgmPrg)
open CatCrypt.Crypto.FAEST.BavcTreeV3 (BavcShape)
open scoped ENNReal Matrix

section PadHash

variable {F K : Type} [Field F] [Field K] [Algebra F K] {N₀ p : ℕ}

/-- The padded consistency hash `[H₀ | I]` of a block `H₀` on the unpadded rows, embedded
in `K`. -/
noncomputable def baumPadHash (H₀ : Matrix (Fin p) (Fin N₀) F) :
    Matrix (Fin p) (Fin (N₀ + p)) K :=
  ((Matrix.fromCols H₀ 1).submatrix id finSumFinEquiv.symm).map (algebraMap F K)

/-- The padded hash applied to a vector is the block applied to the unpadded part plus the
pad part. -/
theorem baumPadHash_mulVec (H₀ : Matrix (Fin p) (Fin N₀) F) (z : Fin (N₀ + p) → K) :
    baumPadHash (K := K) H₀ *ᵥ z =
      (H₀.map (algebraMap F K)) *ᵥ (fun i => z (Fin.castAdd p i)) +
        fun j => z (Fin.natAdd N₀ j) := by
  ext j
  simp only [baumPadHash, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply,
    id_eq, Pi.add_apply]
  rw [Fin.sum_univ_add]
  simp [Matrix.fromCols, Matrix.one_apply]

/-- **Universality of the padded hash.** If the block `H₀` takes each value at each nonzero
vector over the unpadded rows with probability at most `εH`, the padded hash `[H₀ | I]` is
`εH`-almost universal. -/
theorem baumPadHash_univ {C1 : Type} [Fintype C1] [Nonempty C1]
    (H₀ : C1 → Matrix (Fin p) (Fin N₀) F) {εH : ℝ≥0∞}
    (h : ∀ u : Fin N₀ → K, u ≠ 0 → ∀ w : Fin p → K,
      (PMF.uniformFintype C1).toOuterMeasure {c1 | (H₀ c1).map (algebraMap F K) *ᵥ u = w} ≤ εH) :
    ∀ z : Fin (N₀ + p) → K, z ≠ 0 →
      (PMF.uniformFintype C1).toOuterMeasure
        {c1 | baumPadHash (K := K) (H₀ c1) *ᵥ z = 0} ≤ εH := by
  intro z hz
  by_cases h0 : (fun i => z (Fin.castAdd p i)) = 0
  · have : {c1 | baumPadHash (K := K) (H₀ c1) *ᵥ z = 0} = ∅ := by
      ext c1
      simp only [baumPadHash_mulVec, h0, Matrix.mulVec_zero, zero_add, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false]
      intro h1
      apply hz
      ext k
      obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
      · exact congrFun h0 i
      · exact congrFun h1 j
    simp [this]
  · refine le_trans (MeasureTheory.OuterMeasure.mono _ ?_)
      (h _ h0 (fun j => - z (Fin.natAdd N₀ j)))
    intro c1 hc1
    simp only [Set.mem_ofPred_eq, baumPadHash_mulVec] at hc1 ⊢
    exact eq_neg_of_add_eq_zero_left hc1

end PadHash

open CatCrypt.Crypto.FiatShamirROM.MPCitH in
/-- **EUF-CMA of the SDitH signature at the one-tree commitment with the hypothesis on the
block of the consistency hash** (`sdith_eufcma_le_oneTree`, `baumPadHash_univ`). -/
theorem sdith_eufcma_le_oneTree' {F K : Type} [Field F] [Field K] [Algebra F K] {m W D b : ℕ}
    [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K] [NeZero D]
    (Q : SDitHVoleParams F K m W D b) (M : Type) [DecidableEq M]
    (P : GgmPrg) [DecidableEq P.Sd] [DecidableEq P.X1] (iv : P.Iv) (zero : P.Seed)
    (S : BavcShape (Q.t + 1) Q.X) (hB : Q.B = oneTreeBAVC P iv zero S)
    {εH εΔ : ℝ≥0∞}
    (hH₀ : ∀ u : Fin (W * (D * b) + (D - 1) * Q.lam) → K, u ≠ 0 → ∀ w : Fin Q.kc → K,
      (PMF.uniformFintype Q.C1).toOuterMeasure
        {c1 | (Q.hash₀ c1).map (algebraMap F K) *ᵥ u = w} ≤ εH)
    (hAcc : ∀ c3, Q.acc c3 = true → FAEST.BavcTreeV3.openOk S (Q.decode c3) = true)
    (hΔ : ∀ δ : K, (PMF.uniformFintype Q.C3).toOuterMeasure
      {c3 | FAEST.BavcTreeV3.openOk S (Q.decode c3) = true ∧
        baumDelta Q.X Q.e Q.bv (Q.decode c3) = δ} ≤ εΔ)
    (hβ : Submodule.span F (Set.range Q.β) = ⊤)
    {N qH qS : ℕ}
    (hN : qH + (Q.toParams7.protocol M).V + (Q.toParams7.protocol M).μ * qS ≤ N)
    (A : (Q.toParams7.protocol M).Adversary qH qS) :
    eufcmaAdvantage A ≤
      (Q.toParams7.protocol M).relAdvantage (fun y w => Q.toParams7.R.stmt w = y)
        (slReductionCls (Q.toParams7.logExtractor M Q.slopes
          (sdith_arithSound F K m W D b Q.gen)
          (Q.laws (baumPadHash_univ Q.hash₀ hH₀) (acc_bound_of_openOk S Q.acc Q.decode _ hAcc hΔ))
          N) A) +
      (Q.toParams7.extTerm M εH (Fintype.card K : ℝ≥0∞)⁻¹ εΔ N qH qS +
        Q.toParams7.keyTerm M qH qS) +
      ∑ k ∈ Finset.range qS, Q.toParams7.hybTermNF M k A :=
  sdith_eufcma_le_oneTree Q M P iv zero S hB (baumPadHash_univ Q.hash₀ hH₀) hAcc hΔ hβ hN A

namespace PERKSig.Spec

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [DecidableEq F]
  [Fintype K] [DecidableEq K] {D b r t : ℕ} [NeZero b] (S : Spec F K D b r t)

/-- **EUF-CMA of PERK at the one-tree commitment with the hypothesis on the block of the
consistency hash** (`perk_eufcma_le_oneTree`, `baumPadHash_univ`). -/
theorem perk_eufcma_le_oneTree' (M : Type) [DecidableEq M]
    (P : GgmPrg) [DecidableEq P.Sd] [DecidableEq P.X1] (iv : P.Iv) (zero : P.Seed)
    (T : BavcShape (S.τ₁ + 1) S.X) (hB : S.B = oneTreeBAVC P iv zero T)
    {εH εΔ : ℝ≥0∞}
    (hH₀ : ∀ u : Fin (S.rel.n + (S.rel.d - 1) * S.lam) → K, u ≠ 0 → ∀ w : Fin S.kc → K,
      (PMF.uniformFintype S.C1).toOuterMeasure
        {c1 | (S.hash₀ c1).map (algebraMap F K) *ᵥ u = w} ≤ εH)
    (hAcc : ∀ c3, S.acc c3 = true → FAEST.BavcTreeV3.openOk T (S.decode c3) = true)
    (hΔ : ∀ δ : K, (PMF.uniformFintype S.C3).toOuterMeasure
      {c3 | FAEST.BavcTreeV3.openOk T (S.decode c3) = true ∧
        baumDelta S.X S.e S.basis (S.decode c3) = δ} ≤ εΔ)
    (hβ : Submodule.span F (Set.range S.β) = ⊤)
    {N qH qS : ℕ}
    (hN : qH + (S.params.protocol M).V + (S.params.protocol M).μ * qS ≤ N)
    (A : (S.params.protocol M).Adversary qH qS) :
    eufcmaAdvantage A ≤
      (S.params.protocol M).relAdvantage (fun y w => S.params.R.stmt w = y)
        (slReductionCls (S.params.logExtractor M S.slopes
          (MPCitH.perk_arithSound K S.gen)
          (S.perk_laws (baumPadHash_univ S.hash₀ hH₀)
          (acc_bound_of_openOk T S.acc S.decode _ hAcc hΔ))
          N) A) +
      (S.params.extTerm M εH (Fintype.card K : ℝ≥0∞)⁻¹ εΔ N qH qS + S.params.keyTerm M qH qS) +
      ∑ k ∈ Finset.range qS, S.params.hybTermNF M k A :=
  S.perk_eufcma_le_oneTree M P iv zero T hB (baumPadHash_univ S.hash₀ hH₀) hAcc hΔ hβ hN A

end PERKSig.Spec

end CatCrypt.Crypto.FiatShamirROM.VOLEitH
