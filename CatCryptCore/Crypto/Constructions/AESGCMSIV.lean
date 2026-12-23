/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Constructions.SIVMRAENonce
public import CatCryptCore.Crypto.Constructions.AESSIV

/-!
# AES-GCM-SIV (RFC 8452) as an instance of nonce-based SIV

AES-GCM-SIV with a 128-bit key-generating key over a block cipher
`E : BitVec 128 → BitVec 128 → BitVec 128` (AES-128, a PRF parameter), in the nonce-based SIV
construction of `Constructions.SIVMRAENonce`. A block is the little-endian integer of its 16
octets. The per-nonce keys are the first halves of `E k (le32(i) ‖ nonce)` for `i < 4`
(RFC 8452 §4); the hash is POLYVAL (§3) on the associated data, the plaintext and the length
block; the tag input is the POLYVAL output XOR the nonce with bit `127` cleared; the counter
blocks set bit `127` of the tag and add the block index to its low 32 bits. Associated data and
plaintexts are strings of whole blocks, of at most `ℓa` and `ℓ` blocks.

The bound rests on one statistical property, that POLYVAL is
`(ℓa + ℓ + 1) / 2¹²⁸`-almost Δ-universal under the XOR group of blocks (`PolyvalIsAXU`); it
is proved in the development by `polyval_dot_isAlmostDeltaUniversal` of
`CatCrypt.Crypto.AESGCMSIV.PolyvalAXU`, which is the source of this fact to be moved here. The
module states the MRAE privacy bound; the core library has no integrity theorem for the
nonce-based SIV construction.

## Main definitions

* `XorBlk` — 128-bit blocks under XOR as an additive group
* `mulXInv`, `polyvalDot`, `polyval`, `polyvalHash` — POLYVAL (RFC 8452 §3)
* `gcmsivKDF` — the per-nonce key derivation (RFC 8452 §4)
* `clearTop`, `nonceBlk`, `gcmsivCtr` — the tag input and the counter blocks
* `PolyvalIsAXU` — POLYVAL is `(ℓa + ℓ + 1) / 2¹²⁸`-almost Δ-universal

## Main results

* `gcmsivCtr_ne_clearTop`, `card_gcmsivCtr_fiber_le`, `gcmsivCtr_dist` — the counter
  blocks are disjoint from the tag inputs, each is the `j`-th counter block of at most two
  tags, and they are distinct below `2³²`
* `aesgcmsiv_mrae_bound` — the MRAE bound of AES-GCM-SIV
* `aesgcmsiv_mrae_bound_witness` — the bound at `2 ^ 40` queries of at most `2 ^ 16` blocks,
  its remainder below `1`

## References

* RFC 8452 — AES-GCM-SIV: Nonce Misuse-Resistant Authenticated Encryption, §3–§5
* Gueron, Lindell — Better Bounds for Block Cipher Modes of Operation via Nonce-Based Key
  Derivation, CCS 2017
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Constructions.AESGCMSIV

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.PRPPRF
open CatCrypt.Crypto.Constructions.ECBCPRF CatCrypt.Crypto.Constructions.SIVNonce
open CatCrypt.Crypto.HashThenRF
open CatCrypt.Crypto.MultiKeyPRF (mkPRF)
open CatCrypt.Crypto.Constructions.AESSIV (Blk)
open scoped ENNReal

/-! ## The XOR group of blocks -/

/-- 128-bit blocks with XOR as addition: the additive group of `GF(2¹²⁸)` in which POLYVAL
takes its values. -/
def XorBlk : Type := BitVec 128

/-- The block underlying an element of `XorBlk`. -/
def XorBlk.toBlk (a : XorBlk) : BitVec 128 := a

/-- The element of `XorBlk` of a block. -/
def XorBlk.ofBlk (a : BitVec 128) : XorBlk := a

/-- Addition of `XorBlk`: XOR of the blocks. -/
instance : Add XorBlk := ⟨fun a b => .ofBlk (a.toBlk ^^^ b.toBlk)⟩

/-- Zero of `XorBlk`: the zero block. -/
instance : Zero XorBlk := ⟨.ofBlk 0#128⟩

/-- Negation of `XorBlk`: the identity. -/
instance : Neg XorBlk := ⟨fun a => a⟩

/-- The unfolding lemma of addition in `XorBlk`. -/
theorem XorBlk.add_def (a b : XorBlk) : a + b = .ofBlk (a.toBlk ^^^ b.toBlk) := rfl

/-- The unfolding lemma of zero in `XorBlk`. -/
theorem XorBlk.zero_def : (0 : XorBlk) = .ofBlk 0#128 := rfl

/-- Blocks under XOR form an additive group in which every element is its own negative. -/
instance : AddCommGroup XorBlk where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := BitVec.xor_assoc a.toBlk b.toBlk c.toBlk
  zero_add a := BitVec.zero_xor (x := a.toBlk)
  add_zero a := BitVec.xor_zero (x := a.toBlk)
  add_comm a b := BitVec.xor_comm a.toBlk b.toBlk
  neg_add_cancel a := BitVec.xor_self (x := a.toBlk)

/-- Decidable equality of `XorBlk`, that of `BitVec 128`. -/
instance : DecidableEq XorBlk := inferInstanceAs (DecidableEq (BitVec 128))

/-- The unfolding lemma of subtraction in `XorBlk`: XOR of the blocks. -/
theorem XorBlk.sub_def (a b : XorBlk) : a - b = .ofBlk (a.toBlk ^^^ b.toBlk) := by
  rw [sub_eq_add_neg]
  rfl

/-- Decidable equality of blocks through their `CryptoWord` structure, the instance the core
bounds are stated with. -/
noncomputable local instance (priority := high) blkDecEq : DecidableEq Blk :=
  fun a b => @SampleableType.deceq Blk CryptoWord.toSampleableType a b

/-- The `Fintype` structure of blocks through their `CryptoWord` structure, the instance the
core bounds are stated with. -/
noncomputable local instance (priority := high) blkFintype : Fintype Blk :=
  @SampleableType.fintype Blk CryptoWord.toSampleableType

/-! ## POLYVAL (RFC 8452 §3) -/

/-- Multiplication by `x⁻¹` modulo `x¹²⁸ + x¹²⁷ + x¹²⁶ + x¹²¹ + 1`, bit `i` the coefficient of
`xⁱ`: the right shift, combined with `x¹²⁷ + x¹²⁶ + x¹²⁵ + x¹²⁰` when bit `0` is set. -/
def mulXInv (v : Blk) : Blk :=
  if v.getLsbD 0 then (v >>> 1) ^^^ 0xE1000000000000000000000000000000#128 else v >>> 1

/-- The POLYVAL product `dot(a, b) = a · b · x⁻¹²⁸` (RFC 8452 §3): 128 steps, the `i`-th adding
`aᵢ · b` to the accumulator and multiplying it by `x⁻¹`. -/
def polyvalDot (a b : Blk) : Blk :=
  (List.range 128).foldl (fun acc i => mulXInv (if a.getLsbD i then acc ^^^ b else acc)) 0#128

/-- POLYVAL under the hash key `h` (RFC 8452 §3): `S₀ = 0`, `Sⱼ = dot(Sⱼ₋₁ + Xⱼ, h)`. -/
def polyval (h : Blk) (xs : List Blk) : Blk :=
  xs.foldl (fun s x => polyvalDot (s ^^^ x) h) 0#128

/-- The length block (RFC 8452 §4): the bit lengths of the associated data of `a` blocks and
of the plaintext of `k` blocks, each as a 64-bit little-endian integer. -/
def lengthBlock (a k : ℕ) : Blk := BitVec.ofNat 64 (128 * k) ++ BitVec.ofNat 64 (128 * a)

/-- POLYVAL of a query `(ad, M)` under the hash key `ka`: POLYVAL of the associated data, the
plaintext and the length block, in the XOR group. -/
def polyvalHash {ℓa ℓ : ℕ} (ka : Blk) (x : Msg Blk ℓa × Msg Blk ℓ) : XorBlk :=
  .ofBlk (polyval ka (x.1.1 ++ x.2.1 ++ [lengthBlock x.1.1.length x.2.1.length]))

/-- **POLYVAL is almost Δ-universal** (RFC 8452 §3): on associated data of at most `ℓa` blocks
and plaintexts of at most `ℓ` blocks, a uniform hash key gives a fixed XOR difference of two
distinct queries with probability at most `(ℓa + ℓ + 1) / 2¹²⁸`. -/
def PolyvalIsAXU (ℓa ℓ : ℕ) : Prop :=
  IsAlmostDeltaUniversal (polyvalHash (ℓa := ℓa) (ℓ := ℓ)) (((ℓa + ℓ + 1 : ℕ) : ℝ≥0∞) / 2 ^ 128)

/-! ## Key derivation (RFC 8452 §4) -/

/-- The first 8 octets of `E k (le32(i) ‖ nonce)`. -/
def kdfHalf (E : Blk → Blk → Blk) (k : Blk) (n : BitVec 96) (i : ℕ) : BitVec 64 :=
  (E k (n ++ BitVec.ofNat 32 i)).setWidth 64

/-- The per-nonce keys of AES-128-GCM-SIV (RFC 8452 §4): the message-authentication key from the
blocks of index `0` and `1`, the message-encryption key from those of index `2` and `3`. -/
def gcmsivKDF (E : Blk → Blk → Blk) (k : Blk) (n : BitVec 96) : Blk × Blk :=
  (kdfHalf E k n 1 ++ kdfHalf E k n 0, kdfHalf E k n 3 ++ kdfHalf E k n 2)

/-! ## Tag input and counter blocks -/

/-- The block with bit `127` cleared (RFC 8452 §4, the tag input). -/
def clearTop (v : XorBlk) : Blk := v.toBlk &&& ~~~(1#128 <<< 127)

/-- The nonce as a block, in the low 96 bits. -/
def nonceBlk (n : BitVec 96) : XorBlk := .ofBlk (n.setWidth 128)

/-- The counter block `i` of the tag `T` (RFC 8452 §4): `T` with bit `127` set and `i` added
to its low 32 bits modulo `2³²`. -/
def gcmsivCtr (_ : BitVec 96) (T : Blk) (i : ℕ) : Blk :=
  ((T ||| 1#128 <<< 127) >>> 32 <<< 32) |||
    (((T ||| 1#128 <<< 127).setWidth 32 + BitVec.ofNat 32 i).setWidth 128)

/-- Counter blocks have bit `127` set and tag inputs have it cleared. -/
theorem gcmsivCtr_ne_clearTop (n : BitVec 96) (T : Blk) (i : ℕ) (h : XorBlk) :
    gcmsivCtr n T i ≠ clearTop h := by
  intro hEq
  have e := congrArg (fun v : Blk => v.getLsbD 127) hEq
  unfold gcmsivCtr clearTop at e
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_one] at e
  grind

/-- Equal counter blocks agree on the high 96 bits and on the sum of the low 32 bits. -/
theorem gcmsivCtr_eq_aux (a b : Blk) (u v : BitVec 32)
    (h : ((a >>> 32 <<< 32) ||| (a.setWidth 32 + u).setWidth 128) =
      ((b >>> 32 <<< 32) ||| (b.setWidth 32 + v).setWidth 128)) :
    a >>> 32 = b >>> 32 ∧ a.setWidth 32 + u = b.setWidth 32 + v := by
  have e : ∀ i, i < 128 → (((a >>> 32 <<< 32) ||| (a.setWidth 32 + u).setWidth 128).getLsbD i =
      ((b >>> 32 <<< 32) ||| (b.setWidth 32 + v).setWidth 128).getLsbD i) :=
    fun i _ => by rw [h]
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hi96 : i < 96
    · have := e (i + 32) (by omega)
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_setWidth] at this
      grind
    · simp only [BitVec.getLsbD_ushiftRight]
      rw [BitVec.getLsbD_of_ge _ _ (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := e i (by omega)
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_setWidth] at this
    grind

/-- Clearing bit `127` identifies two blocks only when their difference is `0` or the block of
bit `127`. -/
theorem sub_mem_of_clearTop_eq (a b : XorBlk) (h : clearTop a = clearTop b) :
    a - b ∈ ({0, .ofBlk (1#128 <<< 127)} : Finset XorBlk) := by
  have hx : a.toBlk ^^^ b.toBlk = 0#128 ∨ a.toBlk ^^^ b.toBlk = 1#128 <<< 127 := by
    unfold clearTop at h
    generalize a.toBlk = x at *
    generalize b.toBlk = y at *
    have key : ∀ i, i ≠ 127 → x.getLsbD i = y.getLsbD i := by
      intro i hi
      have e := congrArg (fun v : Blk => v.getLsbD i) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_one] at e
      grind
    by_cases hb : x.getLsbD 127 = y.getLsbD 127
    · left
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero]
      by_cases hi' : i = 127
      · subst hi'; grind
      · grind
    · right
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
      by_cases hi' : i = 127
      · subst hi'; grind
      · have k : decide (i - 127 = 0) = decide (i < 127) := by grind
        have := key i hi'
        simp only [k]
        grind
  rw [XorBlk.sub_def]
  rcases hx with hx | hx <;> simp [hx, XorBlk.zero_def]

/-- Every block is the `j`-th counter block of at most two tags, which differ in bit `127`. -/
theorem card_gcmsivCtr_fiber_le (n : BitVec 96) (j : ℕ) (d : Blk) :
    (Finset.univ.filter fun T : Blk => gcmsivCtr n T j = d).card ≤ 2 := by
  by_cases hd : ∃ T₀, gcmsivCtr n T₀ j = d
  · obtain ⟨T₀, rfl⟩ := hd
    refine (Finset.card_le_card fun T hT => ?_).trans
      (Finset.card_le_two (a := T₀) (b := T₀ ^^^ 1#128 <<< 127))
    rw [Finset.mem_filter] at hT
    have h := hT.2
    unfold gcmsivCtr at h
    obtain ⟨h1, h2⟩ := gcmsivCtr_eq_aux _ _ _ _ h
    have h3 := by simpa using congrArg (fun z => z - BitVec.ofNat 32 j) h2
    have key : ∀ i, i ≠ 127 → T.getLsbD i = T₀.getLsbD i := by
      intro i hi
      by_cases hi32 : i < 32
      · have := congrArg (fun v : BitVec 32 => v.getLsbD i) h3
        simp only [BitVec.getLsbD_setWidth] at this
        grind
      · have := congrArg (fun v : Blk => v.getLsbD (i - 32)) h1
        simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_one] at this
        grind
    have hx : T = T₀ ∨ T = T₀ ^^^ 1#128 <<< 127 := by
      by_cases hb : T.getLsbD 127 = T₀.getLsbD 127
      · left
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        by_cases hi' : i = 127
        · subst hi'; exact hb
        · exact key i hi'
      · right
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
        by_cases hi' : i = 127
        · subst hi'; grind
        · have k : decide (i - 127 = 0) = decide (i < 127) := by grind
          have := key i hi'
          simp only [k]
          grind
    simpa using hx
  · push Not at hd
    simp [hd]

/-- The counter blocks of one tag at indices below `ℓ ≤ 2³²` are distinct. -/
theorem gcmsivCtr_dist {ℓ : ℕ} (hℓ : ℓ ≤ 2 ^ 32) :
    ∀ n T i j, i < ℓ → j < ℓ → gcmsivCtr n T i = gcmsivCtr n T j → i = j := by
  intro n T i j hi hj h
  have h' : BitVec.ofNat 32 i = BitVec.ofNat 32 j := by
    unfold gcmsivCtr at h
    obtain ⟨-, h2⟩ := gcmsivCtr_eq_aux _ _ _ _ h
    simpa using h2
  have h'' := congrArg BitVec.toNat h'
  simp only [BitVec.toNat_ofNat] at h''
  omega

/-! ## The MRAE bound -/

/-- The tag input of AES-GCM-SIV: POLYVAL XOR the nonce, with bit `127` cleared. -/
def tagIn (n : BitVec 96) (h : XorBlk) : Blk := clearTop (h + nonceBlk n)

/-- The two differences that clearing bit `127` cannot tell from `0`. -/
theorem card_topDiffs : (({0, .ofBlk (1#128 <<< 127)} : Finset XorBlk).card : ℝ≥0∞) = 2 := by
  rw [Finset.card_pair (by decide)]
  norm_num

/-- **AES-GCM-SIV, MRAE (RFC 8452; Gueron–Lindell).** For a block cipher `E`, associated data of
at most `ℓa` blocks, plaintexts of at most `ℓ ≤ 2³²` blocks, POLYVAL almost Δ-universal
(`hPolyval`, RFC 8452 §3) and an adversary asking at most `q` queries, nonces repeating or not,
the MRAE advantage is at most the PRF advantage of the key derivation against `kdfRed`, the PRF
advantage of `E` under independent keys per nonce (`mkPRF E`) against `mkRed`, the POLYVAL term
`q(q-1)/2 · 2 (ℓa + ℓ + 1) / 2¹²⁸` and the counter-overlap term `2 ℓ² · q(q-1)/2 / 2¹²⁸`. -/
theorem aesgcmsiv_mrae_bound {ℓa ℓ : ℕ} (E : Blk → Blk → Blk) (hℓ : ℓ ≤ 2 ^ 32)
    (hPolyval : PolyvalIsAXU ℓa ℓ)
    (A : OracleAdv ((BitVec 96 × Msg Blk ℓa) × Msg Blk ℓ) (Blk × List Blk) Bool) (q : ℕ)
    (hA : A.IsQueryBound q) :
    NSIV_MRAE_Advantage (gcmsivKDF E) polyvalHash tagIn E gcmsivCtr A ≤
      PRF_q_Advantage (gcmsivKDF E) (kdfRed polyvalHash tagIn E gcmsivCtr A) +
        PRF_q_Advantage (mkPRF E) (mkRed polyvalHash tagIn gcmsivCtr A) +
        ((q * (q - 1) / 2 : ℕ) : ℝ≥0∞) * (2 * (((ℓa + ℓ + 1 : ℕ) : ℝ≥0∞) / 2 ^ 128)) +
        ((2 * (ℓ * ℓ * (q * (q - 1) / 2)) : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) := by
  have h := nsiv_mrae_bound_delta (gcmsivKDF E) polyvalHash clearTop nonceBlk
    {0, .ofBlk (1#128 <<< 127)} E gcmsivCtr 2 hPolyval sub_mem_of_clearTop_eq
    (fun n T i h _ => gcmsivCtr_ne_clearTop n T i _) (fun n j _ d => card_gcmsivCtr_fiber_le n j d)
    (gcmsivCtr_dist hℓ) A q hA
  rw [card_topDiffs, SIVWitness.card_bitVec] at h
  exact h

/-- The POLYVAL and counter-overlap terms of AES-GCM-SIV at `2 ^ 40` queries with associated
data and plaintexts of at most `2 ^ 16` blocks sum to less than `1`. -/
theorem aesgcmsivTerms_lt_one :
    ((2 ^ 40 * (2 ^ 40 - 1) / 2 : ℕ) : ℝ≥0∞) *
        (2 * (((2 ^ 16 + 2 ^ 16 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 128)) +
      ((2 * (2 ^ 16 * 2 ^ 16 * (2 ^ 40 * (2 ^ 40 - 1) / 2)) : ℕ) : ℝ≥0∞) /
        ((2 ^ 128 : ℕ) : ℝ≥0∞) < 1 := by
  rw [← ENNReal.toReal_lt_toReal (by finiteness) ENNReal.one_ne_top,
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, ENNReal.toReal_pow]
  norm_num

/-- **AES-GCM-SIV, MRAE, at `q = 2 ^ 40` and `ℓa = ℓ = 2 ^ 16`.** `aesgcmsiv_mrae_bound` with the
POLYVAL and counter-overlap terms summing to less than `1`. -/
theorem aesgcmsiv_mrae_bound_witness (E : Blk → Blk → Blk)
    (hPolyval : PolyvalIsAXU (2 ^ 16) (2 ^ 16))
    (A : OracleAdv ((BitVec 96 × Msg Blk (2 ^ 16)) × Msg Blk (2 ^ 16)) (Blk × List Blk) Bool)
    (hA : A.IsQueryBound (2 ^ 40)) :
    NSIV_MRAE_Advantage (gcmsivKDF E) polyvalHash tagIn E gcmsivCtr A ≤
        PRF_q_Advantage (gcmsivKDF E) (kdfRed polyvalHash tagIn E gcmsivCtr A) +
          PRF_q_Advantage (mkPRF E) (mkRed polyvalHash tagIn gcmsivCtr A) +
          ((2 ^ 40 * (2 ^ 40 - 1) / 2 : ℕ) : ℝ≥0∞) *
            (2 * (((2 ^ 16 + 2 ^ 16 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 128)) +
          ((2 * (2 ^ 16 * 2 ^ 16 * (2 ^ 40 * (2 ^ 40 - 1) / 2)) : ℕ) : ℝ≥0∞) /
            ((2 ^ 128 : ℕ) : ℝ≥0∞) ∧
      ((2 ^ 40 * (2 ^ 40 - 1) / 2 : ℕ) : ℝ≥0∞) *
          (2 * (((2 ^ 16 + 2 ^ 16 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 128)) +
        ((2 * (2 ^ 16 * 2 ^ 16 * (2 ^ 40 * (2 ^ 40 - 1) / 2)) : ℕ) : ℝ≥0∞) /
          ((2 ^ 128 : ℕ) : ℝ≥0∞) < 1 :=
  ⟨aesgcmsiv_mrae_bound E (by norm_num) hPolyval A _ hA, aesgcmsivTerms_lt_one⟩

end CatCrypt.Crypto.Constructions.AESGCMSIV
