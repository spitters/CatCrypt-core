/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.LubyRackoff.Basic

/-!
# Witness of the Luby-Rackoff bound

`luby_rackoff` at 128-bit blocks: the halves are the 64-bit strings `Fin 64 → ZMod 2` under
XOR, the round keys are the 128-bit strings `Fin 128 → ZMod 2`, and the adversary asks at most
`2 ^ 24` queries. The round function `F` stays a parameter, since its PRF advantages are the
computational terms of the bound. The remainder
`2 · q (q - 1) / 2 / 2 ^ 64 + q (q - 1) / 2 / 2 ^ 128` at `q = 2 ^ 24` is below
`2 ^ (-16)`, hence below `1`. The birthday terms on the 64-bit halves reach `1` at about `2 ^ 32`
queries.

## Main definitions

* `Half` — the 64-bit halves of a 128-bit block

## Main results

* `lrRemainder_lt_one` — the numeric remainder of `luby_rackoff` at `2 ^ 24` queries is below
  `1`
* `luby_rackoff_witness` — the bound of `luby_rackoff` at 128-bit blocks and `2 ^ 24` queries,
  with its remainder below `1`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.LubyRackoff

open CatCrypt.Crypto CatCrypt.Crypto.PRPPRF
open scoped ENNReal

/-- The halves of a 128-bit block: 64-bit strings, with XOR as the group operation. -/
abbrev Half : Type := Fin 64 → ZMod 2

/-- The remainder of `luby_rackoff` over `Half` at `2 ^ 24` queries is below `1`. -/
theorem lrRemainder_lt_one :
    2 * ((((2 ^ 24) * (2 ^ 24 - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card Half) +
        (((2 ^ 24) * (2 ^ 24 - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card (Half × Half) < 1 := by
  have hW : Fintype.card Half = 2 ^ 64 := by simp [Half]
  rw [Fintype.card_prod, hW]
  rw [← ENNReal.toReal_lt_toReal (by finiteness) ENNReal.one_ne_top,
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
    ENNReal.toReal_one]
  norm_num

/-- **`luby_rackoff` at 128-bit blocks and `2 ^ 24` queries.** For every round function `F`
keyed by 128-bit strings on 64-bit halves and every adversary with at most `2 ^ 24` queries, the PRP
advantage against the three-round Feistel cipher is at most the three PRF advantages plus the
remainder, and the remainder is below `1`. -/
theorem luby_rackoff_witness (F : (Fin 128 → ZMod 2) → Half → Half)
    (A : OracleAdv (Half × Half) (Half × Half) Bool) (hA : A.IsQueryBound (2 ^ 24)) :
    PRP_q_Advantage (feistel3 F) A ≤
        PRF_q_Advantage F (B1 F A) + PRF_q_Advantage F (B2 F A) + PRF_q_Advantage F (B3 A) +
          2 * ((((2 ^ 24) * (2 ^ 24 - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card Half) +
          (((2 ^ 24) * (2 ^ 24 - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card (Half × Half) ∧
      2 * ((((2 ^ 24) * (2 ^ 24 - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card Half) +
          (((2 ^ 24) * (2 ^ 24 - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card (Half × Half) < 1 :=
  ⟨luby_rackoff F A (2 ^ 24) hA, lrRemainder_lt_one⟩

end CatCrypt.Crypto.LubyRackoff
