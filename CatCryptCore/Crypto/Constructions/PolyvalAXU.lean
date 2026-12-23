/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Constructions.AESGCMSIV
public import Mathlib.RingTheory.AdjoinRoot
public import CatCryptCore.ForMathlib.PolynomialRabin
public import Mathlib.Tactic.ComputeDegree

/-!
# POLYVAL is almost Δ-universal

POLYVAL (RFC 8452 §3) multiplies blocks with `dot(a, b) = a · b · x⁻¹²⁸` in
`GF(2)[x]/(x¹²⁸ + x¹²⁷ + x¹²⁶ + x¹²¹ + 1)`, bit `i` of a block the coefficient of `xⁱ`. The
module builds this field as `AdjoinRoot polyvalPoly`, proves the modulus irreducible by Rabin's
criterion (two kernel evaluations of 64 squarings by `polyvalDot` and one product), and shows
that the bit-serial `polyvalDot` of `Constructions.AESGCMSIV` is the field product under the
encoding `polyvalEquiv a = a · x⁻¹²⁸`. POLYVAL of a query is then a Horner evaluation in the
hash key, and the difference of two distinct queries is a nonzero polynomial of degree at most
`ℓa + ℓ + 1`, which has at most that many roots.

## Main definitions

* `polyvalPoly` — the POLYVAL modulus `x¹²⁸ + x¹²⁷ + x¹²⁶ + x¹²¹ + 1` over `ZMod 2`
* `blkPoly`, `toPolyvalField` — a block as a polynomial and as a residue class
* `polyvalEquiv` — the bijection `a ↦ a · x⁻¹²⁸` of blocks onto `AdjoinRoot polyvalPoly`

## Main results

* `irreducible_polyvalPoly` — the POLYVAL modulus is irreducible
* `polyvalEquiv_xor`, `polyvalEquiv_dot` — `polyvalEquiv` carries XOR to `+` and
  `polyvalDot` to `*`
* `polyvalIsAXU` — `PolyvalIsAXU ℓa ℓ` for `128 ℓa, 128 ℓ < 2⁶⁴`
* `aesgcmsiv_mrae_bound_polyval`, `aesgcmsiv_mrae_bound_polyval_witness` — the MRAE bound of
  AES-GCM-SIV with the POLYVAL property discharged

## References

* RFC 8452 — AES-GCM-SIV: Nonce Misuse-Resistant Authenticated Encryption, §3 and Appendix A
* McGrew, Viega — The Security and Performance of the Galois/Counter Mode (GCM) of Operation,
  INDOCRYPT 2004, Lemma 2
* Rabin — Probabilistic Algorithms in Finite Fields, SIAM J. Comput. 9 (1980)
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Constructions.AESGCMSIV

open Polynomial
open CatCrypt.Crypto.HashThenRF (IsAlmostDeltaUniversal)
open CatCrypt.Crypto CatCrypt.Crypto.PRPPRF CatCrypt.Crypto.Constructions.SIVNonce
open CatCrypt.Crypto.Constructions.ECBCPRF (Msg)
open CatCrypt.Crypto.MultiKeyPRF (mkPRF)
open CatCrypt.Crypto.Constructions.AESSIV (Blk)
open scoped ENNReal

/-! ## Blocks as polynomials -/

/-- The POLYVAL modulus `x¹²⁸ + x¹²⁷ + x¹²⁶ + x¹²¹ + 1` over `GF(2)` (RFC 8452 §3). -/
noncomputable def polyvalPoly : (ZMod 2)[X] := X ^ 128 + X ^ 127 + X ^ 126 + X ^ 121 + 1

/-- The polynomial of a block: bit `i` is the coefficient of `xⁱ`. -/
noncomputable def blkPoly (v : BitVec 128) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range 128, C (if v.getLsbD i then 1 else 0) * X ^ i

/-- The coefficients of `blkPoly v` are the bits of `v`. -/
theorem coeff_blkPoly (v : BitVec 128) (j : ℕ) :
    (blkPoly v).coeff j = if v.getLsbD j then 1 else 0 := by
  simp [blkPoly, coeff_X_pow, Finset.sum_ite]
  by_cases hj : j < 128
  · simp [hj]
  · simp [hj, BitVec.getLsbD_of_ge v j (by omega)]

/-- `blkPoly` carries XOR to addition. -/
theorem blkPoly_xor (a b : BitVec 128) : blkPoly (a ^^^ b) = blkPoly a + blkPoly b := by
  ext j
  simp only [coeff_blkPoly, coeff_add, BitVec.getLsbD_xor]
  cases a.getLsbD j <;> cases b.getLsbD j <;> decide

/-- `blkPoly` of a power of two is a monomial. -/
theorem blkPoly_twoPow {k : ℕ} (hk : k < 128) : blkPoly (BitVec.twoPow 128 k) = X ^ k := by
  ext j
  simp only [coeff_blkPoly, coeff_X_pow, BitVec.getLsbD_twoPow]
  grind

/-- The right shift by one divides by `x`, up to the constant coefficient. -/
theorem blkPoly_shift (v : BitVec 128) :
    blkPoly (v >>> 1) * X + C (if v.getLsbD 0 then 1 else 0) = blkPoly v := by
  ext j
  rcases j with _ | j
  · simp only [coeff_blkPoly]
    split <;> simp
  · simp only [coeff_add, coeff_mul_X, coeff_C, coeff_blkPoly, BitVec.getLsbD_ushiftRight]
    grind

/-! ## The POLYVAL field -/

/-- The residue class of a block in `AdjoinRoot polyvalPoly`. -/
noncomputable def toPolyvalField (v : BitVec 128) : AdjoinRoot polyvalPoly :=
  AdjoinRoot.mk polyvalPoly (blkPoly v)

/-- `toPolyvalField` carries XOR to addition. -/
theorem toPolyvalField_xor (a b : BitVec 128) :
    toPolyvalField (a ^^^ b) = toPolyvalField a + toPolyvalField b := by
  simp only [toPolyvalField, blkPoly_xor, map_add]

/-- The root `x` of `polyvalPoly` is invertible: `x · (x¹²⁷ + x¹²⁶ + x¹²⁵ + x¹²⁰) = 1`. -/
theorem root_mul_polyvalInvX :
    AdjoinRoot.root polyvalPoly *
      AdjoinRoot.mk polyvalPoly (X ^ 127 + X ^ 126 + X ^ 125 + X ^ 120) = 1 := by
  rw [← AdjoinRoot.mk_X, ← map_mul, ← map_one (AdjoinRoot.mk polyvalPoly), AdjoinRoot.mk_eq_mk]
  have h : X * (X ^ 127 + X ^ 126 + X ^ 125 + X ^ 120) - 1 = polyvalPoly - 2 := by
    unfold polyvalPoly; ring
  rw [h, two_eq_zero_zmod2X, sub_zero]

/-- The feedback constant of `mulXInv` is `x¹²⁷ + x¹²⁶ + x¹²⁵ + x¹²⁰`. -/
theorem blkPoly_mulXInvConst :
    blkPoly 0xE1000000000000000000000000000000#128 = X ^ 127 + X ^ 126 + X ^ 125 + X ^ 120 := by
  have h : 0xE1000000000000000000000000000000#128 = BitVec.twoPow 128 127 ^^^
      BitVec.twoPow 128 126 ^^^ BitVec.twoPow 128 125 ^^^ BitVec.twoPow 128 120 := by decide
  rw [h, blkPoly_xor, blkPoly_xor, blkPoly_xor, blkPoly_twoPow (by omega),
    blkPoly_twoPow (by omega), blkPoly_twoPow (by omega), blkPoly_twoPow (by omega)]

/-- `mulXInv` is multiplication by `x⁻¹` in `AdjoinRoot polyvalPoly`. -/
theorem toPolyvalField_mulXInv (v : BitVec 128) :
    toPolyvalField (mulXInv v) * AdjoinRoot.root polyvalPoly = toPolyvalField v := by
  have hs := congrArg (AdjoinRoot.mk polyvalPoly) (blkPoly_shift v)
  rw [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at hs
  unfold mulXInv
  split
  · rename_i h0
    have hE : AdjoinRoot.mk polyvalPoly (X ^ 127 + X ^ 126 + X ^ 125 + X ^ 120) *
        AdjoinRoot.root polyvalPoly = 1 := by
      rw [mul_comm]; exact root_mul_polyvalInvX
    simp only [h0, ↓reduceIte, map_one] at hs
    rw [toPolyvalField_xor, add_mul, toPolyvalField, toPolyvalField, blkPoly_mulXInvConst, hE,
      toPolyvalField, ← hs]
  · rename_i h0
    simp only [h0, Bool.false_eq_true, ↓reduceIte, map_zero, add_zero] at hs
    exact hs

/-- The first `n` steps of `polyvalDot a b` from the accumulator `acc`. -/
theorem toPolyvalField_foldl (a b acc : BitVec 128) (n : ℕ) :
    toPolyvalField ((List.range n).foldl
        (fun acc i => mulXInv (if a.getLsbD i then acc ^^^ b else acc)) acc) *
        AdjoinRoot.root polyvalPoly ^ n =
      toPolyvalField acc + AdjoinRoot.mk polyvalPoly
        (∑ i ∈ Finset.range n, C (if a.getLsbD i then 1 else 0) * X ^ i) * toPolyvalField b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pow_succ',
      ← mul_assoc, toPolyvalField_mulXInv, Finset.sum_range_succ]
    split
    · rw [toPolyvalField_xor, add_mul, ih]
      simp only [C_1, one_mul, map_add, map_pow, AdjoinRoot.mk_X]
      ring
    · rw [ih]
      simp only [C_0, zero_mul, add_zero]

/-- **`polyvalDot` is `a · b · x⁻¹²⁸`** in `AdjoinRoot polyvalPoly`. -/
theorem toPolyvalField_dot (a b : BitVec 128) :
    toPolyvalField (polyvalDot a b) * AdjoinRoot.root polyvalPoly ^ 128 =
      toPolyvalField a * toPolyvalField b := by
  have h := toPolyvalField_foldl a b 0#128 128
  have h0 : toPolyvalField 0#128 = 0 := by
    simpa using toPolyvalField_xor 0#128 0#128
  unfold polyvalDot
  rw [h, h0, zero_add]
  rfl

/-! ## Injectivity of the encoding -/

/-- `blkPoly` is injective. -/
theorem blkPoly_injective : Function.Injective blkPoly := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have hc := congrArg (fun p => p.coeff i) h
  simp only [coeff_blkPoly] at hc
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all

/-- `blkPoly v` has degree below `128`. -/
theorem degree_blkPoly_lt (v : BitVec 128) : (blkPoly v).degree < (128 : ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_blkPoly, BitVec.getLsbD_of_ge v m (by exact_mod_cast hm)]
  simp

/-- The POLYVAL modulus has degree `128`. -/
theorem natDegree_polyvalPoly : polyvalPoly.natDegree = 128 := by
  unfold polyvalPoly; compute_degree!

/-- The POLYVAL modulus is monic. -/
theorem monic_polyvalPoly : polyvalPoly.Monic := by
  unfold polyvalPoly; monicity!

/-- `toPolyvalField` is injective. -/
theorem toPolyvalField_injective : Function.Injective toPolyvalField := by
  intro a b h
  apply blkPoly_injective
  rw [toPolyvalField, toPolyvalField, AdjoinRoot.mk_eq_mk] at h
  have hd : (blkPoly a - blkPoly b).degree < polyvalPoly.degree := by
    rw [degree_eq_natDegree monic_polyvalPoly.ne_zero, natDegree_polyvalPoly]
    exact (degree_sub_le _ _).trans_lt (max_lt (degree_blkPoly_lt a) (degree_blkPoly_lt b))
  exact sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt h hd)

/-! ## The POLYVAL encoding `a ↦ a · x⁻¹²⁸` -/

/-- The inverse `x⁻¹ = x¹²⁷ + x¹²⁶ + x¹²⁵ + x¹²⁰` of the root of `polyvalPoly`. -/
noncomputable def polyvalInvX : AdjoinRoot polyvalPoly :=
  AdjoinRoot.mk polyvalPoly (X ^ 127 + X ^ 126 + X ^ 125 + X ^ 120)

/-- The POLYVAL encoding of a block: `a ↦ a · x⁻¹²⁸`. -/
noncomputable def polyvalEnc (v : BitVec 128) : AdjoinRoot polyvalPoly :=
  toPolyvalField v * polyvalInvX ^ 128

/-- `x¹²⁸ · x⁻¹²⁸ = 1`. -/
theorem root_pow_mul_polyvalInvX_pow :
    AdjoinRoot.root polyvalPoly ^ 128 * polyvalInvX ^ 128 = 1 := by
  rw [← mul_pow, polyvalInvX, root_mul_polyvalInvX, one_pow]

/-- `polyvalEnc` carries XOR to addition. -/
theorem polyvalEnc_xor (a b : BitVec 128) :
    polyvalEnc (a ^^^ b) = polyvalEnc a + polyvalEnc b := by
  rw [polyvalEnc, toPolyvalField_xor, add_mul, polyvalEnc, polyvalEnc]

/-- **`polyvalDot` is the field product** under `polyvalEnc`. -/
theorem polyvalEnc_dot (a b : BitVec 128) :
    polyvalEnc (polyvalDot a b) = polyvalEnc a * polyvalEnc b := by
  calc polyvalEnc (polyvalDot a b)
      = toPolyvalField (polyvalDot a b) * AdjoinRoot.root polyvalPoly ^ 128 *
          polyvalInvX ^ 128 * polyvalInvX ^ 128 := by
        rw [mul_assoc _ (AdjoinRoot.root _ ^ 128), root_pow_mul_polyvalInvX_pow, mul_one,
          polyvalEnc]
    _ = _ := by rw [toPolyvalField_dot, polyvalEnc, polyvalEnc]; ring

/-- `k` squarings by `polyvalDot`. -/
def polyvalSqIter : ℕ → BitVec 128 → BitVec 128
  | 0, s => s
  | k + 1, s => polyvalSqIter k (polyvalDot s s)

/-- `k` squarings by `polyvalDot` are the power `2ᵏ` under `polyvalEnc`. -/
theorem polyvalEnc_sqIter (k : ℕ) (s : BitVec 128) :
    polyvalEnc (polyvalSqIter k s) = polyvalEnc s ^ (2 ^ k) := by
  induction k generalizing s with
  | zero => simp [polyvalSqIter]
  | succ k ih => rw [polyvalSqIter, ih, polyvalEnc_dot, ← sq, ← pow_mul, pow_succ']

/-- The block of `x¹²⁹ = x¹²⁶ + x¹²² + x¹²¹ + x + 1`, whose encoding is the root `x`. -/
def polyvalRootBlk : BitVec 128 := 0x46000000000000000000000000000003#128

/-- The block of `x^(2⁶⁴) · x¹²⁸`. -/
def polyvalS64Blk : BitVec 128 := 0x56d1557edb7b6911803ef94fe7dc7cf1#128

/-- The block of `(x^(2⁶⁴) + x)⁻¹ · x¹²⁸`. -/
def polyvalInvBlk : BitVec 128 := 0x6d06d49a5fa98ac128e09edd8a4fa93c#128

/-- The block of `x¹²⁸ = x¹²⁷ + x¹²⁶ + x¹²¹ + 1`, whose encoding is `1`. -/
def polyvalOneBlk : BitVec 128 := 0xC2000000000000000000000000000001#128

/-- 64 squarings of the root block (kernel evaluation). -/
theorem polyvalSqIter_rootBlk : polyvalSqIter 64 polyvalRootBlk = polyvalS64Blk := by
  decide +kernel

/-- 64 further squarings return to the root block (kernel evaluation). -/
theorem polyvalSqIter_s64Blk : polyvalSqIter 64 polyvalS64Blk = polyvalRootBlk := by
  decide +kernel

/-- `polyvalInvBlk` inverts `x^(2⁶⁴) + x` (kernel evaluation). -/
theorem polyvalDot_invBlk :
    polyvalDot polyvalInvBlk (polyvalS64Blk ^^^ polyvalRootBlk) = polyvalOneBlk := by
  decide +kernel

/-- The polynomial of `polyvalRootBlk`. -/
theorem blkPoly_rootBlk : blkPoly polyvalRootBlk = X ^ 126 + X ^ 122 + X ^ 121 + X ^ 1 + X ^ 0 := by
  have h : polyvalRootBlk = BitVec.twoPow 128 126 ^^^ BitVec.twoPow 128 122 ^^^
      BitVec.twoPow 128 121 ^^^ BitVec.twoPow 128 1 ^^^ BitVec.twoPow 128 0 := by decide
  simp only [h, blkPoly_xor, blkPoly_twoPow (show 126 < 128 by omega),
    blkPoly_twoPow (show 122 < 128 by omega), blkPoly_twoPow (show 121 < 128 by omega),
    blkPoly_twoPow (show 1 < 128 by omega), blkPoly_twoPow (show 0 < 128 by omega)]

/-- The polynomial of `polyvalOneBlk`. -/
theorem blkPoly_oneBlk : blkPoly polyvalOneBlk = X ^ 127 + X ^ 126 + X ^ 121 + X ^ 0 := by
  have h : polyvalOneBlk = BitVec.twoPow 128 127 ^^^ BitVec.twoPow 128 126 ^^^
      BitVec.twoPow 128 121 ^^^ BitVec.twoPow 128 0 := by decide
  simp only [h, blkPoly_xor, blkPoly_twoPow (show 127 < 128 by omega),
    blkPoly_twoPow (show 126 < 128 by omega), blkPoly_twoPow (show 121 < 128 by omega),
    blkPoly_twoPow (show 0 < 128 by omega)]

/-- `polyvalRootBlk` is the class of `x¹²⁹`. -/
theorem toPolyvalField_rootBlk :
    toPolyvalField polyvalRootBlk = AdjoinRoot.root polyvalPoly ^ 129 := by
  rw [toPolyvalField, blkPoly_rootBlk, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_eq_mk]
  have h : X ^ 126 + X ^ 122 + X ^ 121 + X ^ 1 + X ^ 0 - X ^ 129 =
      2 * (X ^ 128 + X ^ 127 + X ^ 126 + X ^ 122 + X ^ 121 + X + 1) - (X + 1) * polyvalPoly := by
    unfold polyvalPoly; ring
  rw [h, two_eq_zero_zmod2X, zero_mul, zero_sub, dvd_neg]
  exact dvd_mul_left _ _

/-- `polyvalOneBlk` is the class of `x¹²⁸`. -/
theorem toPolyvalField_oneBlk :
    toPolyvalField polyvalOneBlk = AdjoinRoot.root polyvalPoly ^ 128 := by
  rw [toPolyvalField, blkPoly_oneBlk, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_eq_mk]
  have h : X ^ 127 + X ^ 126 + X ^ 121 + X ^ 0 - X ^ 128 =
      2 * (X ^ 127 + X ^ 126 + X ^ 121 + 1) - polyvalPoly := by
    unfold polyvalPoly; ring
  rw [h, two_eq_zero_zmod2X, zero_mul, zero_sub, dvd_neg]

/-- The encoding of `polyvalRootBlk` is the root `x`. -/
theorem polyvalEnc_rootBlk : polyvalEnc polyvalRootBlk = AdjoinRoot.root polyvalPoly := by
  rw [polyvalEnc, toPolyvalField_rootBlk, pow_succ', mul_assoc, root_pow_mul_polyvalInvX_pow,
    mul_one]

/-- The encoding of `polyvalOneBlk` is `1`. -/
theorem polyvalEnc_oneBlk : polyvalEnc polyvalOneBlk = 1 := by
  rw [polyvalEnc, toPolyvalField_oneBlk, root_pow_mul_polyvalInvX_pow]

/-- **The POLYVAL modulus `x¹²⁸ + x¹²⁷ + x¹²⁶ + x¹²¹ + 1` is irreducible over `GF(2)`.** -/
theorem irreducible_polyvalPoly : Irreducible polyvalPoly := by
  refine irreducible_of_rabin natDegree_polyvalPoly ?_ ?_
  · rw [← polyvalEnc_rootBlk, show 2 ^ 128 = 2 ^ 64 * 2 ^ 64 from rfl, pow_mul,
      ← polyvalEnc_sqIter, polyvalSqIter_rootBlk, ← polyvalEnc_sqIter, polyvalSqIter_s64Blk]
  · rw [← polyvalEnc_rootBlk, ← polyvalEnc_sqIter, polyvalSqIter_rootBlk, ← polyvalEnc_xor]
    refine IsUnit.of_mul_eq_one (polyvalEnc polyvalInvBlk) ?_
    rw [mul_comm, ← polyvalEnc_dot, polyvalDot_invBlk, polyvalEnc_oneBlk]

instance : Fact (Irreducible polyvalPoly) := ⟨irreducible_polyvalPoly⟩

/-! ## The field `GF(2¹²⁸)` of POLYVAL -/

/-- `AdjoinRoot polyvalPoly` is finite, through its power basis. -/
noncomputable instance : Fintype (AdjoinRoot polyvalPoly) :=
  Module.fintypeOfFintype (AdjoinRoot.powerBasis' monic_polyvalPoly).basis

/-- Decidable equality of the POLYVAL field, classical. -/
noncomputable instance : DecidableEq (AdjoinRoot polyvalPoly) := Classical.decEq _

/-- The POLYVAL field has `2¹²⁸` elements. -/
theorem card_polyvalField : Fintype.card (AdjoinRoot polyvalPoly) = 2 ^ 128 := by
  rw [Module.card_fintype (AdjoinRoot.powerBasis' monic_polyvalPoly).basis, ZMod.card,
    Fintype.card_fin, AdjoinRoot.powerBasis'_dim, natDegree_polyvalPoly]

/-- The class of a block is its encoding times `x¹²⁸`. -/
theorem toPolyvalField_eq_polyvalEnc (v : BitVec 128) :
    toPolyvalField v = polyvalEnc v * AdjoinRoot.root polyvalPoly ^ 128 := by
  rw [polyvalEnc, mul_assoc, mul_comm (polyvalInvX ^ 128), root_pow_mul_polyvalInvX_pow, mul_one]

/-- `polyvalEnc` is injective. -/
theorem polyvalEnc_injective : Function.Injective polyvalEnc := fun a b h =>
  toPolyvalField_injective (by rw [toPolyvalField_eq_polyvalEnc, toPolyvalField_eq_polyvalEnc, h])

/-- `polyvalEnc` is bijective. -/
theorem polyvalEnc_bijective : Function.Bijective polyvalEnc := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨polyvalEnc_injective, by rw [card_polyvalField, SIVWitness.card_bitVec]⟩

/-- The bijection `a ↦ a · x⁻¹²⁸` of blocks onto the POLYVAL field (RFC 8452 §3). -/
noncomputable def polyvalEquiv : BitVec 128 ≃ AdjoinRoot polyvalPoly :=
  Equiv.ofBijective polyvalEnc polyvalEnc_bijective

/-- `polyvalEquiv` carries XOR to addition. -/
theorem polyvalEquiv_xor (a b : BitVec 128) :
    polyvalEquiv (a ^^^ b) = polyvalEquiv a + polyvalEquiv b := polyvalEnc_xor a b

/-- **`polyvalDot` is the product of `GF(2¹²⁸)`** under `polyvalEquiv`. -/
theorem polyvalEquiv_dot (a b : BitVec 128) :
    polyvalEquiv (polyvalDot a b) = polyvalEquiv a * polyvalEquiv b := polyvalEnc_dot a b

/-- POLYVAL under `polyvalDot` is the Horner recurrence over `GF(2¹²⁸)` at the encoded key. -/
theorem polyvalEnc_polyval (h : BitVec 128) (xs : List (BitVec 128)) :
    polyvalEnc (polyval h xs) = hornerFold (polyvalEnc h) (xs.map polyvalEnc) := by
  have key : ∀ (s : BitVec 128) (ys : List (BitVec 128)),
      polyvalEnc (ys.foldl (fun s x => polyvalDot (s ^^^ x) h) s) =
        (ys.map polyvalEnc).foldl (fun y x => (y + x) * polyvalEnc h) (polyvalEnc s) := by
    intro s ys
    induction ys generalizing s with
    | nil => rfl
    | cons y ys ih => simp [ih, polyvalEnc_dot, polyvalEnc_xor]
  have h0 : polyvalEnc 0#128 = 0 := by simpa using polyvalEnc_xor 0#128 0#128
  unfold polyval hornerFold
  rw [key, h0]

/-! ## POLYVAL is almost Δ-universal -/

/-- The POLYVAL input of a query: associated data, plaintext and length block. -/
def polyvalInput {ℓa ℓ : ℕ} (x : ECBCPRF.Msg Blk ℓa × ECBCPRF.Msg Blk ℓ) : List (BitVec 128) :=
  x.1.1 ++ x.2.1 ++ [lengthBlock x.1.1.length x.2.1.length]

/-- The length block determines the two lengths below `2⁵⁷` blocks. -/
theorem lengthBlock_inj {a k a' k' : ℕ} (ha : 128 * a < 2 ^ 64) (hk : 128 * k < 2 ^ 64)
    (ha' : 128 * a' < 2 ^ 64) (hk' : 128 * k' < 2 ^ 64)
    (h : lengthBlock a k = lengthBlock a' k') : a = a' ∧ k = k' := by
  unfold lengthBlock at h
  have e := congrArg BitVec.toNat h
  simp only [BitVec.toNat_append_eq_mul_add, BitVec.toNat_ofNat] at e
  omega

/-- The POLYVAL input is injective on queries of at most `2⁵⁷` blocks per component. -/
theorem polyvalInput_injective {ℓa ℓ : ℕ} (hℓa : 128 * ℓa < 2 ^ 64) (hℓ : 128 * ℓ < 2 ^ 64) :
    Function.Injective (polyvalInput (ℓa := ℓa) (ℓ := ℓ)) := by
  intro x y h
  obtain ⟨hpre, hL'⟩ := List.append_inj' h (by simp)
  have hL : lengthBlock x.1.1.length x.2.1.length = lengthBlock y.1.1.length y.2.1.length :=
    List.singleton_inj.mp hL'
  have hl := lengthBlock_inj (by have := x.1.2; omega) (by have := x.2.2; omega)
    (by have := y.1.2; omega) (by have := y.2.2; omega) hL
  obtain ⟨h1, h2⟩ := List.append_inj hpre hl.1
  exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

/-- An encoded element is its own negative. -/
theorem neg_polyvalEnc (b : BitVec 128) : -polyvalEnc b = polyvalEnc b := by
  have h := polyvalEnc_xor b b
  rw [BitVec.xor_self] at h
  have h0 : polyvalEnc 0#128 = 0 := by simpa using polyvalEnc_xor 0#128 0#128
  rw [h0] at h
  exact neg_eq_of_add_eq_zero_right h.symm

/-- The reversed encoded POLYVAL input begins with the encoded length block. -/
theorem polyvalInput_rev {ℓa ℓ : ℕ} (x : ECBCPRF.Msg Blk ℓa × ECBCPRF.Msg Blk ℓ) :
    ((polyvalInput x).map polyvalEnc).reverse =
      polyvalEnc (lengthBlock x.1.1.length x.2.1.length) ::
        ((x.1.1 ++ x.2.1).map polyvalEnc).reverse := by
  simp [polyvalInput]

/-- For distinct queries and every difference `δ`, at most `ℓa + ℓ + 1` hash keys give the
POLYVAL difference `δ`. -/
theorem card_polyvalHash_sub_eq_le {ℓa ℓ : ℕ} (hℓa : 128 * ℓa < 2 ^ 64) (hℓ : 128 * ℓ < 2 ^ 64)
    {x y : ECBCPRF.Msg Blk ℓa × ECBCPRF.Msg Blk ℓ} (hne : x ≠ y) (δ : XorBlk)
    [Fintype ({k | polyvalHash k x - polyvalHash k y = δ} : Set Blk)] :
    Fintype.card ({k | polyvalHash k x - polyvalHash k y = δ} : Set Blk) ≤ ℓa + ℓ + 1 := by
  classical
  set r₁ := ((polyvalInput x).map polyvalEnc).reverse with hr₁
  set r₂ := ((polyvalInput y).map polyvalEnc).reverse with hr₂
  set Q := polyRev r₁ - polyRev r₂ - C (polyvalEnc δ.toBlk) with hQdef
  have hne' : r₁ ≠ r₂ := fun h =>
    hne (polyvalInput_injective hℓa hℓ
      (List.map_injective_iff.mpr polyvalEnc_injective (List.reverse_injective h)))
  have hlen : r₁.getD 0 0 = r₂.getD 0 0 → r₁.length = r₂.length := by
    intro h0
    rw [hr₁, hr₂, polyvalInput_rev, polyvalInput_rev] at h0 ⊢
    have heq : lengthBlock x.1.1.length x.2.1.length = lengthBlock y.1.1.length y.2.1.length :=
      polyvalEnc_injective (by simpa using h0)
    have hb := lengthBlock_inj (by have := x.1.2; omega) (by have := x.2.2; omega)
      (by have := y.1.2; omega) (by have := y.2.2; omega) heq
    simp only [List.length_cons, List.length_reverse, List.length_map, List.length_append]
    omega
  have hQ : Q ≠ 0 := polyRev_sub_sub_C_ne_zero hne' hlen _
  have hmem : ∀ k : Blk, polyvalHash k x - polyvalHash k y = δ → Q.eval (polyvalEnc k) = 0 := by
    intro k h
    have hx : ∀ z : ECBCPRF.Msg Blk ℓa × ECBCPRF.Msg Blk ℓ,
        (polyRev (((polyvalInput z).map polyvalEnc).reverse)).eval (polyvalEnc k) =
          polyvalEnc (polyval k (polyvalInput z)) := fun z => by
      rw [eval_polyRev, List.reverse_reverse, ← polyvalEnc_polyval]
    rw [XorBlk.sub_def] at h
    have h' : polyval k (polyvalInput x) ^^^ polyval k (polyvalInput y) = δ.toBlk := by
      rw [← h]; rfl
    rw [hQdef, hr₁, hr₂, eval_sub, eval_sub, eval_C, hx x, hx y, ← h', polyvalEnc_xor,
      sub_eq_add_neg (polyvalEnc (polyval k (polyvalInput x))), neg_polyvalEnc, sub_self]
  have hdeg : Q.natDegree ≤ ℓa + ℓ + 1 := by
    have hlx : ∀ z : ECBCPRF.Msg Blk ℓa × ECBCPRF.Msg Blk ℓ,
        (polyRev (((polyvalInput z).map polyvalEnc).reverse)).natDegree ≤ ℓa + ℓ + 1 := fun z =>
      (natDegree_polyRev_le _).trans (by
        have := z.1.2; have := z.2.2; simp [polyvalInput]; omega)
    rw [hQdef, hr₁, hr₂]
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le (hlx x) (hlx y))) (by simp))
  calc Fintype.card ({k | polyvalHash k x - polyvalHash k y = δ} : Set Blk)
      ≤ Fintype.card {z : AdjoinRoot polyvalPoly // Q.eval z = 0} :=
        Fintype.card_le_of_injective (fun k => ⟨polyvalEnc k.1, hmem k.1 k.2⟩)
          (fun a b hab => Subtype.ext (polyvalEnc_injective (congrArg Subtype.val hab)))
    _ = (Finset.univ.filter fun z => Q.eval z = 0).card := Fintype.card_subtype _
    _ ≤ Q.natDegree := card_filter_eval_eq_zero_le Q hQ
    _ ≤ ℓa + ℓ + 1 := hdeg

/-- Blocks have `2¹²⁸` elements under every `Fintype` structure. -/
theorem card_blk_of (inst : Fintype (BitVec 128)) : @Fintype.card _ inst = 2 ^ 128 :=
  SIVWitness.card_bitVec 128

/-- **POLYVAL is `(ℓa + ℓ + 1) / 2¹²⁸`-almost Δ-universal** (RFC 8452 §3) on associated data
and plaintexts of fewer than `2⁵⁷` blocks. -/
theorem polyvalIsAXU {ℓa ℓ : ℕ} (hℓa : 128 * ℓa < 2 ^ 64) (hℓ : 128 * ℓ < 2 ^ 64) :
    PolyvalIsAXU ℓa ℓ := by
  intro x y hne δ
  classical
  let _ : Fintype Blk := blkFintype
  rw [PMF.toOuterMeasure_uniformFintype_apply, card_blk_of]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  refine ENNReal.div_le_div_right ?_ _
  exact_mod_cast card_polyvalHash_sub_eq_le hℓa hℓ hne δ

attribute [local instance 10000] blkDecEq blkFintype

/-- **AES-GCM-SIV, MRAE, unconditionally** (RFC 8452): `aesgcmsiv_mrae_bound` with the POLYVAL
hypothesis discharged by `polyvalIsAXU`, for associated data of `ℓa < 2⁵⁷` blocks. -/
theorem aesgcmsiv_mrae_bound_polyval {ℓa ℓ : ℕ} (E : Blk → Blk → Blk) (hℓ : ℓ ≤ 2 ^ 32)
    (hℓa : 128 * ℓa < 2 ^ 64)
    (A : OracleAdv ((BitVec 96 × Msg Blk ℓa) × Msg Blk ℓ) (Blk × List Blk) Bool) (q : ℕ)
    (hA : A.IsQueryBound q) :
    NSIV_MRAE_Advantage (gcmsivKDF E) polyvalHash tagIn E gcmsivCtr A ≤
      PRF_q_Advantage (gcmsivKDF E) (kdfRed polyvalHash tagIn E gcmsivCtr A) +
        PRF_q_Advantage (mkPRF E) (mkRed polyvalHash tagIn gcmsivCtr A) +
        ((q * (q - 1) / 2 : ℕ) : ℝ≥0∞) * (2 * (((ℓa + ℓ + 1 : ℕ) : ℝ≥0∞) / 2 ^ 128)) +
        ((2 * (ℓ * ℓ * (q * (q - 1) / 2)) : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) :=
  aesgcmsiv_mrae_bound E hℓ (polyvalIsAXU hℓa (by omega)) A q hA

/-- **AES-GCM-SIV, MRAE, at `q = 2 ^ 40` and `ℓa = ℓ = 2 ^ 16`, unconditionally.** -/
theorem aesgcmsiv_mrae_bound_polyval_witness (E : Blk → Blk → Blk)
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
  aesgcmsiv_mrae_bound_witness E (polyvalIsAXU (by norm_num) (by norm_num)) A hA

end CatCrypt.Crypto.Constructions.AESGCMSIV
