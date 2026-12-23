/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Constructions.SIVWitness

/-!
# AES-SIV (RFC 5297) as an instance of SIV

AES-SIV over a block cipher `E : K → BitVec 128 → BitVec 128` (AES, a PRP parameter): the
synthetic IV is S2V (RFC 5297 §2.4) over CMAC (RFC 4493) under `E`, and the ciphertext is CTR
under `E` from the counter block `Q = V ∧ 1⁶⁴ 0 1³¹ 0 1³¹` (§2.5), incremented modulo `2¹²⁸`.
A block is the big-endian integer of its 16 octets. Headers are vectors of at most `a` strings
of at most `b` blocks, and messages have at most `ℓ` blocks.

Clearing two bits of the IV makes the counter map four-to-one, so `siv_mrae_bound_prp`, whose
counter map is injective in the IV, does not apply; `siv_mrae_bound_prp_fib` is its form for a
counter map with fibres of at most `m` IVs; the counter map of AES-SIV has fibres of four IVs.

## Main definitions

* `dbl`, `cmac` — doubling in `GF(2¹²⁸)` and CMAC over whole blocks (RFC 4493)
* `s2vSIV` — S2V over CMAC as the synthetic-IV function
* `sivMask`, `sivCtr` — the counter blocks of AES-SIV
* `sivHdr` — the header of AES-SIV with nonce, the associated data followed by the nonce

## Main results

* `card_sivCtr_fiber_le`, `sivCtr_dist` — the counter-separation facts
* `siv_mrae_bound_prp_fib` — the MRAE bound of SIV for counter maps with fibres of size `m`
* `aessiv_mrae_bound`, `aessiv_mrae_bound_witness` — the MRAE bound of AES-SIV, and at
  `2 ^ 40` queries of at most `2 ^ 16` blocks with its remainder below `1`
* `aessiv_intctxt_bound`, `aessiv_intctxt_bound_witness` — the INT-CTXT bound of AES-SIV, and at
  `2 ^ 40` decryption queries with its remainder below `1`

## References

* RFC 5297 — Synthetic Initialization Vector (SIV) Authenticated Encryption Using AES, §2.3–2.6
* RFC 4493 — The AES-CMAC Algorithm, §2.3–2.4
* Rogaway, Shrimpton — Deterministic Authenticated-Encryption, EUROCRYPT 2006
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Constructions.AESSIV

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.PRPPRF
open CatCrypt.Crypto.Constructions.ECBCPRF CatCrypt.Crypto.Constructions.CTRINDCPA
open CatCrypt.Crypto.Constructions.SIV
open CatCrypt.Crypto.IntCtxt CatCrypt.Crypto.HPKE.BaseCCA CatCrypt.Crypto.AEAD.NonceCtxt
open scoped ENNReal

/-! ## SIV over a counter map with fibres of bounded size -/

section Fib

variable {H B D N K₁ K₂ : Type} [DecidableEq H] [CryptoWord B] [DecidableEq D]
  [Fintype N] [Nonempty N] [Fintype K₁] [Nonempty K₁] [Fintype K₂]
  [Nonempty K₂] {ℓ : ℕ}

/-- **SIV over a PRF and a PRP, counter blocks with bounded fibres.** Let the counter blocks of
one IV be distinct (`hdist`) and let each counter block be the `j`-th block of at most `m` IVs
(`hfib`), for positions below `ℓ`. For an adversary asking at most `q` queries, the MRAE
advantage is at most the PRF advantage of `F₁` against `sivPrfRed F₂ ctr A`, the PRP advantage
of `F₂` against `ctrRorAdv ctr (sivCtrRed A)`, the switching term for `qℓ` queries and
`m ℓ² · q(q-1)/2 / |N|`. -/
theorem siv_mrae_bound_prp_fib (F₁ : K₁ → H × Msg B ℓ → N) (F₂ : K₂ → D → B)
    (ctr : N → ℕ → D) (m : ℕ)
    (hfib : ∀ j < ℓ, ∀ d, (Finset.univ.filter fun s => ctr s j = d).card ≤ m)
    (hdist : ∀ s i j, i < ℓ → j < ℓ → ctr s i = ctr s j → i = j)
    (A : OracleAdv (H × Msg B ℓ) (N × List B) Bool) (q : ℕ) (hA : A.IsQueryBound q) :
    SIV_MRAE_Advantage F₁ F₂ ctr A ≤
      PRF_q_Advantage F₁ (sivPrfRed F₂ ctr A) +
        PRP_q_Advantage F₂ (ctrRorAdv ctr (sivCtrRed A)) +
        ((q * ℓ * (q * ℓ - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card B +
        ((m * (ℓ * ℓ * (q * (q - 1) / 2)) : ℕ) : ℝ≥0∞) / Fintype.card N := by
  classical
  have hq := isQueryBound_sivCtrRed hA
  have h1 : Advantage (rfGame (ctrRorAdv ctr (sivCtrRed A))) (ctrRandGame (sivCtrRed A)) ≤
      ((m * (ℓ * ℓ * (q * (q - 1) / 2)) : ℕ) : ℝ≥0∞) / Fintype.card N :=
    advantage_rfGame_ctxRorAdv_le (fun _ => ctr) id m (fun _ => hfib) (fun _ => hdist) _ q hq
  have h2 := PRF_q_Advantage_le F₂ (ctrRorAdv ctr (sivCtrRed A)) _ (isQueryBound_ctrRorAdv ctr hq)
  have h3 : Advantage (rfGame (sivPrfRed F₂ ctr A)) (sivIdealGame A) ≤
      PRF_q_Advantage F₂ (ctrRorAdv ctr (sivCtrRed A)) +
        ((m * (ℓ * ℓ * (q * (q - 1) / 2)) : ℕ) : ℝ≥0∞) / Fintype.card N := by
    rw [rfGame_sivPrfRed_eq, sivIdealGame_eq, ctrRealGame_eq]
    exact (advantage_triangle _ _ _).trans (add_le_add le_rfl h1)
  have h4 : SIV_MRAE_Advantage F₁ F₂ ctr A ≤ PRF_q_Advantage F₁ (sivPrfRed F₂ ctr A) +
      Advantage (rfGame (sivPrfRed F₂ ctr A)) (sivIdealGame A) := by
    unfold SIV_MRAE_Advantage
    rw [sivRealGame_eq]
    exact advantage_triangle _ _ _
  calc _ ≤ _ := h4
    _ ≤ _ := add_le_add le_rfl (h3.trans (add_le_add h2 le_rfl))
    _ = _ := by simp only [add_assoc]

end Fib

/-! ## AES-SIV -/

section AESSIV

/-- 128-bit blocks, each the big-endian integer of its 16 octets. -/
abbrev Blk : Type := BitVec 128

/-- Decidable equality of blocks through their `CryptoWord` structure, the instance the core
bounds are stated with. -/
noncomputable local instance (priority := high) blkDecEq : DecidableEq Blk :=
  fun a b => @SampleableType.deceq Blk CryptoWord.toSampleableType a b

/-- The `Fintype` structure of blocks through their `CryptoWord` structure, the instance the
core bounds are stated with. -/
noncomputable local instance (priority := high) blkFintype : Fintype Blk :=
  @SampleableType.fintype Blk CryptoWord.toSampleableType

/-- Doubling in `GF(2¹²⁸)` (RFC 5297 §2.3, RFC 4493 §2.3): the shift left by one bit, combined
with `0x87` by XOR when the leftmost bit is set. -/
def dbl (v : Blk) : Blk := if v.msb then (v <<< 1) ^^^ 0x87#128 else v <<< 1

/-- The padded empty string (RFC 4493 §2.4): one bit `1` followed by zeros. -/
def padEmpty : Blk := 1#128 <<< 127

/-- AES-CMAC (RFC 4493 §2.4) under `E k` on a string of whole blocks: with `K1 = dbl (E k 0)`
and `K2 = dbl K1`, the CBC-MAC of the string with `K1` combined into its last block, and
`E k (padEmpty ⊕ K2)` for the empty string. -/
def cmac {K : Type} (E : K → Blk → Blk) (k : K) (M : List Blk) : Blk :=
  match M.reverse with
  | [] => E k (padEmpty ^^^ dbl (dbl (E k 0)))
  | last :: init =>
    E k ((init.reverse.foldl (fun c x => E k (c ^^^ x)) 0) ^^^ last ^^^ dbl (E k 0))

/-- Headers: vectors of at most `a` strings of at most `b` blocks. -/
abbrev Hdr (a b : ℕ) : Type := {v : List (Msg Blk b) // v.length ≤ a}

/-- The synthetic IV of AES-SIV (RFC 5297 §2.4, §2.6): S2V over CMAC under `E` of the header
strings followed by the plaintext. -/
noncomputable def s2vSIV {K : Type} (E : K → Blk → Blk) {a b ℓ : ℕ} (k : K)
    (x : Hdr a b × Msg Blk ℓ) : Blk :=
  s2vIV (cmac E) dbl 0 1#128 padEmpty k (x.1.1.map Subtype.val, x.2)

/-- The mask of RFC 5297 §2.5, `1⁶⁴ 0 1³¹ 0 1³¹`: bits `63` and `31` cleared. -/
def sivMask : Blk := ~~~((1#128 <<< 63) ||| (1#128 <<< 31))

/-- The counter blocks of AES-SIV (RFC 5297 §2.6): block `j` of the IV `s` is
`(s ∧ sivMask) + j` modulo `2¹²⁸`. -/
def sivCtr (s : Blk) (j : ℕ) : Blk := (s &&& sivMask) + BitVec.ofNat 128 j

/-- A block is determined by its masked value and its bits `63` and `31`. -/
theorem eq_of_and_sivMask {s t : Blk} (h : s &&& sivMask = t &&& sivMask)
    (h63 : s.getLsbD 63 = t.getLsbD 63) (h31 : s.getLsbD 31 = t.getLsbD 31) : s = t := by
  ext i hi
  have e := congrArg (fun v => v.getLsbD i) h
  by_cases h1 : i = 63
  · subst h1; simpa [BitVec.getLsbD_eq_getElem] using h63
  by_cases h2 : i = 31
  · subst h2; simpa [BitVec.getLsbD_eq_getElem] using h31
  simp only [sivMask, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one] at e
  have k1 : decide (i - 63 = 0) = decide (i < 63) := by grind
  have k2 : decide (i - 31 = 0) = decide (i < 31) := by grind
  simp only [k1, k2] at e
  simp_all

/-- Each counter block is the `j`-th counter block of at most four IVs. -/
theorem card_sivCtr_fiber_le (j : ℕ) (d : Blk) :
    (Finset.univ.filter fun s => sivCtr s j = d).card ≤ 4 := by
  have hinj : Set.InjOn (fun s : Blk => (s.getLsbD 63, s.getLsbD 31))
      (Finset.univ.filter fun s => sivCtr s j = d) := by
    intro s hs t ht hst
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hs ht
    have hm : s &&& sivMask = t &&& sivMask := by simpa [sivCtr] using hs.trans ht.symm
    exact eq_of_and_sivMask hm (congrArg Prod.fst hst) (congrArg Prod.snd hst)
  have h := Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
  simpa using h

/-- The counter blocks of one IV at positions below `ℓ ≤ 2¹²⁸` are distinct. -/
theorem sivCtr_dist {ℓ : ℕ} (hℓ : ℓ ≤ 2 ^ 128) :
    ∀ s i j, i < ℓ → j < ℓ → sivCtr s i = sivCtr s j → i = j := by
  intro s i j hi hj h
  have h' : BitVec.ofNat 128 i = BitVec.ofNat 128 j := by simpa [sivCtr] using h
  have h'' := congrArg BitVec.toNat h'
  simp only [BitVec.toNat_ofNat] at h''
  grind


/-- **AES-SIV, MRAE (RFC 5297).** For a block cipher `E`, messages of at most `ℓ ≤ 2¹²⁸` blocks
and an adversary asking at most `q` queries, the MRAE advantage of AES-SIV is at most the PRF
advantage of S2V over CMAC against `sivPrfRed E sivCtr A`, the PRP advantage of `E` against
`ctrRorAdv sivCtr (sivCtrRed A)`, the switching term for `qℓ` queries and
`4 ℓ² · q(q-1)/2 / 2¹²⁸`. -/
theorem aessiv_mrae_bound {K : Type} [Fintype K] [Nonempty K] {a b ℓ : ℕ}
    (E : K → Blk → Blk) (hℓ : ℓ ≤ 2 ^ 128)
    (A : OracleAdv (Hdr a b × Msg Blk ℓ) (Blk × List Blk) Bool) (q : ℕ)
    (hA : A.IsQueryBound q) :
    SIV_MRAE_Advantage (s2vSIV E) E sivCtr A ≤
      PRF_q_Advantage (s2vSIV E) (sivPrfRed E sivCtr A) +
        PRP_q_Advantage E (ctrRorAdv sivCtr (sivCtrRed A)) +
        ((q * ℓ * (q * ℓ - 1) / 2 : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) +
        ((4 * (ℓ * ℓ * (q * (q - 1) / 2)) : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) := by
  have h := siv_mrae_bound_prp_fib (s2vSIV E) E sivCtr 4
    (fun j _ d => card_sivCtr_fiber_le j d) (sivCtr_dist hℓ) A q hA
  rw [SIVWitness.card_bitVec] at h
  exact h

/-- The two remainder terms of AES-SIV at `2 ^ 40` queries of at most `2 ^ 16` blocks sum to
less than `1`. -/
theorem aessivTerms_lt_one :
    ((2 ^ 40 * 2 ^ 16 * (2 ^ 40 * 2 ^ 16 - 1) / 2 : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) +
      ((4 * (2 ^ 16 * 2 ^ 16 * (2 ^ 40 * (2 ^ 40 - 1) / 2)) : ℕ) : ℝ≥0∞) /
        ((2 ^ 128 : ℕ) : ℝ≥0∞) < 1 := by
  rw [← ENNReal.toReal_lt_toReal (by finiteness) ENNReal.one_ne_top,
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_one]
  norm_num

/-- **AES-SIV, MRAE, at `q = 2 ^ 40` and `ℓ = 2 ^ 16`.** `aessiv_mrae_bound` with both remainder
terms summing to less than `1`. -/
theorem aessiv_mrae_bound_witness {K : Type} [Fintype K] [Nonempty K] {a b : ℕ}
    (E : K → Blk → Blk)
    (A : OracleAdv (Hdr a b × Msg Blk (2 ^ 16)) (Blk × List Blk) Bool)
    (hA : A.IsQueryBound (2 ^ 40)) :
    SIV_MRAE_Advantage (s2vSIV E) E sivCtr A ≤
        PRF_q_Advantage (s2vSIV E) (sivPrfRed E sivCtr A) +
          PRP_q_Advantage E (ctrRorAdv sivCtr (sivCtrRed A)) +
          ((2 ^ 40 * 2 ^ 16 * (2 ^ 40 * 2 ^ 16 - 1) / 2 : ℕ) : ℝ≥0∞) /
            ((2 ^ 128 : ℕ) : ℝ≥0∞) +
          ((4 * (2 ^ 16 * 2 ^ 16 * (2 ^ 40 * (2 ^ 40 - 1) / 2)) : ℕ) : ℝ≥0∞) /
            ((2 ^ 128 : ℕ) : ℝ≥0∞) ∧
      ((2 ^ 40 * 2 ^ 16 * (2 ^ 40 * 2 ^ 16 - 1) / 2 : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) +
        ((4 * (2 ^ 16 * 2 ^ 16 * (2 ^ 40 * (2 ^ 40 - 1) / 2)) : ℕ) : ℝ≥0∞) /
          ((2 ^ 128 : ℕ) : ℝ≥0∞) < 1 :=
  ⟨aessiv_mrae_bound E (by norm_num) A _ hA, aessivTerms_lt_one⟩

/-- The messages of at most `ℓ` blocks form a finite type. -/
noncomputable local instance msgFinite (ℓ : ℕ) : Finite (Msg Blk ℓ) :=
  (List.finite_length_le Blk ℓ).to_subtype

/-- The headers of at most `a` strings of at most `b` blocks form a finite type. -/
noncomputable local instance hdrFinite (a b : ℕ) : Finite (Hdr a b) :=
  (List.finite_length_le (Msg Blk b) a).to_subtype

/-- The header of AES-SIV in the nonce interface (RFC 5297 §3): the associated data followed by
the nonce as the last string. -/
def sivHdr {a b : ℕ} (n : Msg Blk b) (ad : Hdr a b) : Hdr (a + 1) b :=
  ⟨ad.1 ++ [n], by simpa using ad.2⟩

/-- The header map of AES-SIV is injective. -/
theorem sivHdr_inj {a b : ℕ} :
    Function.Injective fun x : Msg Blk b × Hdr a b => sivHdr x.1 x.2 := by
  rintro ⟨n, ad⟩ ⟨n', ad'⟩ h
  have h1 : ad.1 ++ [n] = ad'.1 ++ [n'] := congrArg Subtype.val h
  obtain ⟨h2, h3⟩ := List.append_inj' h1 rfl
  simp_all [Subtype.ext_iff]

/-- **AES-SIV, INT-CTXT (RFC 5297).** For an adversary asking at most `qd` decryption queries,
the INT-CTXT advantage of AES-SIV with nonce and associated data is at most the PRF advantage of
S2V over CMAC against `sivCtxtPrfRed E sivCtr sivHdr A` plus `qd / 2¹²⁸`. -/
theorem aessiv_intctxt_bound {K : Type} [Fintype K] [Nonempty K] {a b ℓ : ℕ}
    (E : K → Blk → Blk)
    (A : OracleAdv (SivQ (Msg Blk b) (Hdr a b) (Msg Blk ℓ) Blk (List Blk))
      (SivA (Msg Blk b) (Hdr a b) (Msg Blk ℓ) Blk (List Blk)) Bool)
    (qd : ℕ) (hA : A.IsQueryBoundBy sivDecCost qd) :
    IntCtxt_Advantage (ctxtSEnc (sivOT (s2vSIV E) E sivCtr sivHdr)) A ≤
      PRF_q_Advantage (s2vSIV E) (sivCtxtPrfRed E sivCtr sivHdr A) +
        (qd : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) := by
  have h := siv_intctxt_bound (s2vSIV E) E sivCtr sivHdr sivHdr_inj A qd hA
  rw [SIVWitness.card_bitVec] at h
  exact h

/-- The forgery term of AES-SIV at `2 ^ 40` decryption queries is below `1`. -/
theorem aessivForgery_lt_one : ((2 ^ 40 : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) < 1 := by
  rw [← ENNReal.toReal_lt_toReal (by finiteness) ENNReal.one_ne_top]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_one]
  norm_num

/-- **AES-SIV, INT-CTXT, at `2 ^ 40` decryption queries.** `aessiv_intctxt_bound` with the
forgery term below `1`. -/
theorem aessiv_intctxt_bound_witness {K : Type} [Fintype K] [Nonempty K] {a b : ℕ}
    (E : K → Blk → Blk)
    (A : OracleAdv (SivQ (Msg Blk b) (Hdr a b) (Msg Blk (2 ^ 16)) Blk (List Blk))
      (SivA (Msg Blk b) (Hdr a b) (Msg Blk (2 ^ 16)) Blk (List Blk)) Bool)
    (hA : A.IsQueryBoundBy sivDecCost (2 ^ 40)) :
    IntCtxt_Advantage (ctxtSEnc (sivOT (s2vSIV E) E sivCtr sivHdr)) A ≤
        PRF_q_Advantage (s2vSIV E) (sivCtxtPrfRed E sivCtr sivHdr A) +
          ((2 ^ 40 : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) ∧
      ((2 ^ 40 : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) < 1 :=
  ⟨aessiv_intctxt_bound E A _ hA, aessivForgery_lt_one⟩

end AESSIV

end CatCrypt.Crypto.Constructions.AESSIV
