/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Bitwise

/-!
# Binary digits of a natural number as a weighted sum

The residue of `c` modulo `2 ^ (j + 1)` adds the weighted bit `j` of `c` to the residue modulo
`2 ^ j`, and the bits of `v` below `n`, weighted by powers of two, sum to `v % 2 ^ n`.

## Main results

* `Nat.mod_two_pow_succ_testBit` — `c % 2 ^ (j + 1) = c % 2 ^ j + (c.testBit j).toNat * 2 ^ j`.
* `Nat.sum_testBit_toNat` — `∑ i < n, (v.testBit i).toNat * 2 ^ i = v % 2 ^ n`.
-/

@[expose] public section

set_option autoImplicit false

namespace Nat

/-- The residue of `c` modulo `2 ^ (j + 1)` adds bit `j` of `c`. -/
theorem mod_two_pow_succ_testBit (c j : ℕ) :
    c % 2 ^ (j + 1) = c % 2 ^ j + (c.testBit j).toNat * 2 ^ j := by
  grind [Nat.mod_pow_succ]

/-- The bits of `v` below `n`, weighted by powers of two, sum to `v % 2 ^ n`. -/
theorem sum_testBit_toNat (v n : ℕ) :
    ∑ i ∈ Finset.range n, (v.testBit i).toNat * 2 ^ i = v % 2 ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ n) with h | h <;> simp [h, mul_comm]

end Nat
