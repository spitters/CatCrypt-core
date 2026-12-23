/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Constructions.SIVMRAENonce
public import CatCryptCore.Crypto.Constructions.SIVIntCtxt
public import CatCryptCore.Crypto.CryptoWord
public import Mathlib.Data.Set.Finite.List

/-!
# Witnesses of the SIV bounds

The MRAE bounds of SIV and of nonce-based SIV and the INT-CTXT bound of SIV, each at 128-bit
blocks `BitVec 128` with its remainder below `1`. The counter blocks of the IV `s` are
`s + j`, messages have at most `2 ^ 16` blocks, and the adversary asks at most `2 ^ 40`
queries (`2 ^ 40` decryption queries for INT-CTXT). The pseudorandom functions stay parameters,
since their advantages are the computational terms of the bounds.

For nonce-based SIV the hash key is trivial (`Unit`), the tag input is the whole query
`Sum.inl (ad, M)` and the counter block `j` of the tag `T` is `Sum.inr (T, j mod 2 ^ 16)`:
the tag inputs are `0`-almost universal and each counter block belongs to one tag.

## Main definitions

* `Blk`, `ℓ₀`, `ctrAdd` — the blocks, the message length bound and the counter blocks
* `ctrSum` — the counter blocks of nonce-based SIV

## Main results

* `card_bitVec` — `BitVec n` has `2 ^ n` values
* `siv_mrae_bound_witness`, `siv_mrae_bound_prp_witness`, `nsiv_mrae_bound_witness`,
  `siv_intctxt_bound_witness` — the bounds at these parameters, each remainder below `1`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Constructions.SIVWitness

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.PRPPRF
open CatCrypt.Crypto.Constructions.ECBCPRF CatCrypt.Crypto.Constructions.CTRINDCPA
open CatCrypt.Crypto.Constructions.SIV CatCrypt.Crypto.Constructions.SIVNonce
open CatCrypt.Crypto.MultiKeyPRF
open CatCrypt.Crypto.IntCtxt CatCrypt.Crypto.HPKE.BaseCCA CatCrypt.Crypto.AEAD.NonceCtxt
open scoped ENNReal

/-- 128-bit blocks. -/
abbrev Blk : Type := BitVec 128

/-- Decidable equality of blocks through their `CryptoWord` structure, the instance the bounds
are stated with. -/
noncomputable local instance (priority := high) blkDecEq : DecidableEq Blk :=
  fun a b => @SampleableType.deceq Blk CryptoWord.toSampleableType a b

/-- The `Fintype` structure of blocks through their `CryptoWord` structure, the instance the
bounds are stated with. -/
noncomputable local instance (priority := high) blkFintype : Fintype Blk :=
  @SampleableType.fintype Blk CryptoWord.toSampleableType

/-- The bound on the number of blocks of a message. -/
abbrev ℓ₀ : ℕ := 2 ^ 16

/-- The counter blocks of the IV `s`: `s + j`. -/
def ctrAdd (s : Blk) (j : ℕ) : Blk := s + BitVec.ofNat 128 j

/-- `BitVec n` has `2 ^ n` values, for every `Fintype` instance. -/
theorem card_bitVec (n : ℕ) [Fintype (BitVec n)] : Fintype.card (BitVec n) = 2 ^ n := by
  rw [Fintype.card_congr (⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩ :
    BitVec n ≃ Fin (2 ^ n)), Fintype.card_fin]

/-- Each counter position gives an injective map of the IV. -/
theorem ctrAdd_inj : ∀ j < ℓ₀, Function.Injective fun s => ctrAdd s j := by
  intro j _ s t h
  simpa [ctrAdd] using h

/-- The counter blocks of one IV at positions below `2 ^ 16` are distinct. -/
theorem ctrAdd_dist : ∀ s i j, i < ℓ₀ → j < ℓ₀ → ctrAdd s i = ctrAdd s j → i = j := by
  intro s i j hi hj h
  have h' : BitVec.ofNat 128 i = BitVec.ofNat 128 j := by simpa [ctrAdd] using h
  have h'' := congrArg BitVec.toNat h'
  simp only [BitVec.toNat_ofNat] at h''
  grind

/-- The counter-overlap term of SIV at `2 ^ 40` queries of at most `2 ^ 16` blocks is below
`1`. -/
theorem ctrTerm_lt_one :
    ((ℓ₀ * ℓ₀ * (2 ^ 40 * (2 ^ 40 - 1) / 2) : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) < 1 := by
  rw [← ENNReal.toReal_lt_toReal (by finiteness) ENNReal.one_ne_top]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_one]
  norm_num

/-- The two remainder terms of SIV over a PRP at `2 ^ 40` queries of at most `2 ^ 16` blocks
sum to less than `1`. -/
theorem prpTerms_lt_one :
    ((2 ^ 40 * ℓ₀ * (2 ^ 40 * ℓ₀ - 1) / 2 : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) +
        ((ℓ₀ * ℓ₀ * (2 ^ 40 * (2 ^ 40 - 1) / 2) : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) < 1 := by
  rw [← ENNReal.toReal_lt_toReal (by finiteness) ENNReal.one_ne_top,
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_one]
  norm_num

/-- **`siv_mrae_bound` at 128-bit blocks.** For PRFs `F₁` and `F₂` on 128-bit blocks, the
counter blocks `s + j` and every adversary with at most `2 ^ 40` queries of at most `2 ^ 16`
blocks, the MRAE advantage of SIV is at most the two PRF advantages and the counter-overlap
term, and that term is below `1`. -/
theorem siv_mrae_bound_witness {H K₁ K₂ : Type} [DecidableEq H] [Fintype K₁] [Nonempty K₁]
    [Fintype K₂] [Nonempty K₂] (F₁ : K₁ → H × Msg Blk ℓ₀ → Blk) (F₂ : K₂ → Blk → Blk)
    (A : OracleAdv (H × Msg Blk ℓ₀) (Blk × List Blk) Bool) (hA : A.IsQueryBound (2 ^ 40)) :
    SIV_MRAE_Advantage F₁ F₂ ctrAdd A ≤
        PRF_q_Advantage F₁ (sivPrfRed F₂ ctrAdd A) +
          PRF_q_Advantage F₂ (ctrRorAdv ctrAdd (sivCtrRed A)) +
          ((ℓ₀ * ℓ₀ * (2 ^ 40 * (2 ^ 40 - 1) / 2) : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) ∧
      ((ℓ₀ * ℓ₀ * (2 ^ 40 * (2 ^ 40 - 1) / 2) : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) < 1 := by
  have h := siv_mrae_bound F₁ F₂ ctrAdd ctrAdd_inj ctrAdd_dist A _ hA
  rw [card_bitVec] at h
  exact ⟨h, ctrTerm_lt_one⟩

/-- **`siv_mrae_bound_prp` at 128-bit blocks.** `siv_mrae_bound_witness` with a PRP `F₂`: the
PRP advantage and the switching term for `2 ^ 56` queries replace the PRF advantage of `F₂`,
and the two remainder terms sum to less than `1`. -/
theorem siv_mrae_bound_prp_witness {H K₁ K₂ : Type} [DecidableEq H] [Fintype K₁] [Nonempty K₁]
    [Fintype K₂] [Nonempty K₂] (F₁ : K₁ → H × Msg Blk ℓ₀ → Blk) (F₂ : K₂ → Blk → Blk)
    (A : OracleAdv (H × Msg Blk ℓ₀) (Blk × List Blk) Bool) (hA : A.IsQueryBound (2 ^ 40)) :
    SIV_MRAE_Advantage F₁ F₂ ctrAdd A ≤
        PRF_q_Advantage F₁ (sivPrfRed F₂ ctrAdd A) +
          PRP_q_Advantage F₂ (ctrRorAdv ctrAdd (sivCtrRed A)) +
          ((2 ^ 40 * ℓ₀ * (2 ^ 40 * ℓ₀ - 1) / 2 : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) +
          ((ℓ₀ * ℓ₀ * (2 ^ 40 * (2 ^ 40 - 1) / 2) : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) ∧
      ((2 ^ 40 * ℓ₀ * (2 ^ 40 * ℓ₀ - 1) / 2 : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) +
          ((ℓ₀ * ℓ₀ * (2 ^ 40 * (2 ^ 40 - 1) / 2) : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) < 1 := by
  have h := siv_mrae_bound_prp F₁ F₂ ctrAdd ctrAdd_inj ctrAdd_dist A _ hA
  rw [card_bitVec] at h
  exact ⟨h, prpTerms_lt_one⟩

/-! ## Nonce-based SIV -/

/-- The messages of at most `2 ^ 16` blocks form a finite type. -/
noncomputable local instance msgFintype : Fintype (Msg Blk ℓ₀) :=
  have : Finite (Msg Blk ℓ₀) := (List.finite_length_le Blk ℓ₀).to_subtype
  Fintype.ofFinite _

/-- The inputs of the multi-key function of nonce-based SIV: a tag input `Sum.inl (ad, M)` or
a counter block `Sum.inr (T, j)`. -/
abbrev NDom (Hd : Type) : Type := (Hd × Msg Blk ℓ₀) ⊕ (Blk × Fin ℓ₀)

/-- The counter blocks of nonce-based SIV: block `j` of the tag `T` is
`Sum.inr (T, j mod 2 ^ 16)`. -/
def ctrSum {Nc Hd : Type} (_ : Nc) (T : Blk) (j : ℕ) : NDom Hd :=
  Sum.inr (T, ⟨j % ℓ₀, Nat.mod_lt _ (by positivity)⟩)

/-- The tag input of nonce-based SIV: the whole query. -/
def tagSum {Nc Hd : Type} (_ : Nc) (x : Hd × Msg Blk ℓ₀) : NDom Hd := Sum.inl x

/-- The remainder of nonce-based SIV at `2 ^ 40` queries of at most `2 ^ 16` blocks is below
`1`. -/
theorem nsivTerms_lt_one :
    ((2 ^ 40 * (2 ^ 40 - 1) / 2 : ℕ) : ℝ≥0∞) * 0 +
        ((1 * (ℓ₀ * ℓ₀ * (2 ^ 40 * (2 ^ 40 - 1) / 2)) : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) <
      1 := by
  rw [mul_zero, zero_add, one_mul]
  exact ctrTerm_lt_one

/-- The tag inputs `tagSum n` under the trivial hash key are `0`-almost universal. -/
theorem tagSum_universal {Nc Hd : Type} (n : Nc) : HashThenRF.IsAlmostUniversal
    (fun (ka : Unit) (x : Hd × Msg Blk ℓ₀) => tagSum n ((fun _ x => x) ka x)) 0 := by
  intro m₁ m₂ hne
  simp [tagSum, hne]

/-- Counter blocks and tag inputs are disjoint. -/
theorem ctrSum_sep {Nc Hd : Type} : ∀ (n : Nc) (T : Blk) (i : ℕ) (h : Hd × Msg Blk ℓ₀),
    i < ℓ₀ → ctrSum n T i ≠ tagSum (Hd := Hd) n h := by
  intro n T i h _
  simp [ctrSum, tagSum]

/-- Each counter block belongs to at most one tag. -/
theorem ctrSum_fib {Nc Hd : Type} [DecidableEq Hd] : ∀ (n : Nc), ∀ j < ℓ₀, ∀ d : NDom Hd,
    (Finset.univ.filter fun T => ctrSum n T j = d).card ≤ 1 := by
  intro n j _ d
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  grind [ctrSum]

/-- The counter blocks of one tag at positions below `2 ^ 16` are distinct. -/
theorem ctrSum_dist {Nc Hd : Type} : ∀ (n : Nc) (T : Blk) (i j : ℕ), i < ℓ₀ → j < ℓ₀ →
    ctrSum (Hd := Hd) n T i = ctrSum n T j → i = j := by
  intro n T i j hi hj h
  simp only [ctrSum, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and] at h
  grind

/-- **`nsiv_mrae_bound` at 128-bit blocks.** For a key derivation `KDF` with a trivial hash
key, a PRF `E` on `NDom Hd`, the tag input `tagSum`, the counter blocks `ctrSum` and every
adversary with at most `2 ^ 40` queries of at most `2 ^ 16` blocks, the MRAE advantage of
nonce-based SIV is at most the two PRF advantages and the remainder, which is below `1`. -/
theorem nsiv_mrae_bound_witness {Nc Hd Km Ke : Type} [DecidableEq Nc] [DecidableEq Hd]
    [Finite Hd] [Fintype Km] [Nonempty Km] [Fintype Nc] [Fintype Ke] [Nonempty Ke]
    (KDF : Km → Nc → Unit × Ke) (E : Ke → NDom Hd → Blk)
    (A : OracleAdv ((Nc × Hd) × Msg Blk ℓ₀) (Blk × List Blk) Bool)
    (hA : A.IsQueryBound (2 ^ 40)) :
    NSIV_MRAE_Advantage KDF (fun (_ : Unit) x => x) tagSum E ctrSum A ≤
        PRF_q_Advantage KDF (kdfRed (fun (_ : Unit) x => x) tagSum E ctrSum A) +
          PRF_q_Advantage (mkPRF E) (mkRed (fun (_ : Unit) x => x) tagSum ctrSum A) +
          ((2 ^ 40 * (2 ^ 40 - 1) / 2 : ℕ) : ℝ≥0∞) * 0 +
          ((1 * (ℓ₀ * ℓ₀ * (2 ^ 40 * (2 ^ 40 - 1) / 2)) : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) ∧
      ((2 ^ 40 * (2 ^ 40 - 1) / 2 : ℕ) : ℝ≥0∞) * 0 +
          ((1 * (ℓ₀ * ℓ₀ * (2 ^ 40 * (2 ^ 40 - 1) / 2)) : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) <
        1 := by
  classical
  have := Fintype.ofFinite Hd
  have h := nsiv_mrae_bound KDF (fun (_ : Unit) x => x) tagSum E ctrSum 1
    (tagSum_universal (Hd := Hd)) ctrSum_sep ctrSum_fib ctrSum_dist A _ hA
  rw [card_bitVec] at h
  exact ⟨h, nsivTerms_lt_one⟩

/-! ## INT-CTXT of SIV -/

/-- The forgery term of SIV at `2 ^ 40` decryption queries is below `1`. -/
theorem forgeryTerm_lt_one : ((2 ^ 40 : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) < 1 := by
  rw [← ENNReal.toReal_lt_toReal (by finiteness) ENNReal.one_ne_top]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_one]
  norm_num

/-- **`siv_intctxt_bound` at 128-bit blocks.** For PRFs `F₁` and `F₂` on 128-bit blocks, the
header `(n, ad)`, the counter blocks `s + j`, messages of at most `2 ^ 16` blocks and every
adversary with at most `2 ^ 40` decryption queries, the INT-CTXT advantage of SIV is at most
the PRF advantage of `F₁` and `2 ^ 40 / 2 ^ 128`, which is below `1`. -/
theorem siv_intctxt_bound_witness {Nn AD K₁ K₂ : Type} [Finite Nn] [Finite AD] [DecidableEq Nn]
    [DecidableEq AD] [Fintype K₁] [Nonempty K₁] [Fintype K₂] [Nonempty K₂]
    (F₁ : K₁ → (Nn × AD) × Msg Blk ℓ₀ → Blk) (F₂ : K₂ → Blk → Blk)
    (A : OracleAdv (SivQ Nn AD (Msg Blk ℓ₀) Blk (List Blk))
      (SivA Nn AD (Msg Blk ℓ₀) Blk (List Blk)) Bool)
    (hA : A.IsQueryBoundBy sivDecCost (2 ^ 40)) :
    IntCtxt_Advantage (ctxtSEnc (sivOT F₁ F₂ ctrAdd Prod.mk)) A ≤
        PRF_q_Advantage F₁ (sivCtxtPrfRed F₂ ctrAdd Prod.mk A) +
          ((2 ^ 40 : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) ∧
      ((2 ^ 40 : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) < 1 := by
  have h := siv_intctxt_bound F₁ F₂ ctrAdd Prod.mk (fun _ _ h => h) A _ hA
  rw [card_bitVec] at h
  exact ⟨h, forgeryTerm_lt_one⟩

end CatCrypt.Crypto.Constructions.SIVWitness
