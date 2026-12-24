/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.WordCodec
public import HaxLean.FoldRangeLemmas

/-!
# Bit writes on word arrays

An extracted write of one bit at position `p` of a packed word array replaces word `p / 64` by
a bitwise operation of that word and the written word shifted to bit `p % 64`. This module
reads such a write through `CatCryptCore.Crypto.WordCodec.bitAt`.

## Main definitions

None.

## Main results

* `bitAt_array_update` — the bits of a word array after one word is replaced.
* `bitAt_update_bit` — the bits after a one-bit word is combined into position `p` by a
  bitwise operation `op` whose bit law is given.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCryptCore.Crypto.WordCodec

/-- Bit `k` of a word array after word `m` is replaced by `v`. -/
@[simp, grind =]
theorem bitAt_array_update (a : Array Int) (m : ℕ) (v : Int) (k : ℕ) (hm : m < a.size) :
    bitAt (Hax.array_update a (m : ℤ) v) k =
      if k / 64 = m then v.toNat.testBit (k % 64) else bitAt a k := by
  simp only [bitAt, Array.getD_eq_getD_getElem?, Hax.getElem?_array_update, Int.toNat_natCast]
  split <;> grind

/-- Bit `k` of a word array after the one-bit word `v`, shifted to bit `p % 64`, is combined
into word `p / 64` by `op`. The operation acts on bits as `f`, and `f x false = x`; bitwise or
and bitwise xor at width 64 are instances. -/
theorem bitAt_update_bit (op : Int → Int → Int) (f : Bool → Bool → Bool)
    (hop : ∀ x y : Int, ∀ j < 64,
      (op x y).toNat.testBit j = f (x.toNat.testBit j) (y.toNat.testBit j))
    (hf : ∀ x, f x false = x) (a : Array Int) (p : ℕ) (v : Int) (hp : p / 64 < a.size)
    (hv : ∀ j : ℕ, v.toNat.testBit j = (decide (j = 0) && v.toNat.testBit 0)) (k : ℕ) :
    bitAt (Hax.array_update a ((p / 64 : ℕ) : ℤ) (op (Hax.index a ((p / 64 : ℕ) : ℤ))
      (Hax.shl_w 64 v ((p % 64 : ℕ) : ℤ)))) k =
      f (bitAt a k) (decide (k = p) && v.toNat.testBit 0) := by
  rw [bitAt_array_update _ _ _ _ hp]
  by_cases hq : k / 64 = p / 64
  · have hk : k % 64 < 64 := Nat.mod_lt _ (by omega)
    have hidx : (Hax.index a ((p / 64 : ℕ) : ℤ)).toNat.testBit (k % 64) = bitAt a k := by
      unfold bitAt
      rw [← Hax.getD_eq_index a (p / 64) 0 hp, hq]
    have hshl : (Hax.shl_w 64 v ((p % 64 : ℕ) : ℤ)).toNat.testBit (k % 64) =
        (decide (k = p) && v.toNat.testBit 0) := by
      unfold Hax.shl_w Hax.mod2w
      simp only [Int.toNat_natCast]
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hv]
      by_cases h : k = p
      · subst h
        simp [hk]
      · have hm : k % 64 ≠ p % 64 := by omega
        grind
    simp only [hq, ↓reduceIte, hop _ _ _ hk, hidx, hshl]
  · have hkp : k ≠ p := by grind
    simp [hq, hkp, hf]

end CatCryptCore.Crypto.WordCodec
