/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.IdealModels.KeyedDuplex
public import CatCryptCore.Crypto.IdealModels.SpongeCollision

/-!
# Witnesses of the ideal-permutation bounds

The bounds of the Even-Mansour cipher, the sponge PRF, the inner-keyed sponge, the keyed duplex
and the collision and preimage resistance of the sponge, each at concrete parameters with its
remainder below `1`. Bit strings are `Fin n → ZMod 2` under XOR, so that the key condition
`c + c = 0` of the keyed constructions holds. Even-Mansour is taken on 128-bit blocks; the sponge
constructions on the Keccak-f[1600] state with the rate `1088` and the capacity `512` of
SHA3-256 (FIPS 202). Each adversary class allows `2 ^ 40` queries of each kind and messages of
at most `2 ^ 40` blocks. All bounds are information-theoretic, so the whole bound is the
remainder.

## Main definitions

* `Block`, `Rate`, `Cap` — 128-bit blocks, and the rate and capacity parts of the state

## Main results

* `cap_add_self` — every capacity value is its own inverse
* `emAdvantage_le_witness`, `spongePRF_advantage_le_witness`, `iksAdvantage_le_witness`,
  `kdAdvantage_le_witness`, `crGame_le_witness`, `preGame_le_witness` — the bounds at these
  parameters, each below `1`
-/

@[expose] public section

set_option autoImplicit false
set_option exponentiation.threshold 2048

namespace CatCrypt.Crypto.IdealModels.Witness

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.PRPPRF
open CatCrypt.Crypto.IdealModels
open CatCrypt.Crypto.IdealModels.EvenMansour CatCrypt.Crypto.IdealModels.Sponge
open CatCrypt.Crypto.IdealModels.KeyedSponge CatCrypt.Crypto.IdealModels.KeyedDuplex
open CatCrypt.Crypto.IdealModels.SpongeCollision
open scoped ENNReal

/-- 128-bit blocks under XOR. -/
abbrev Block : Type := Fin 128 → ZMod 2

/-- The rate part of the Keccak-f[1600] state for SHA3-256: 1088 bits under XOR. -/
abbrev Rate : Type := Fin 1088 → ZMod 2

/-- The capacity part of the Keccak-f[1600] state for SHA3-256: 512 bits under XOR. -/
abbrev Cap : Type := Fin 512 → ZMod 2

/-- Every capacity value is its own inverse. -/
theorem cap_add_self (c : Cap) : c + c = 0 :=
  funext fun i => CharTwo.add_self_eq_zero (c i)

/-- A block has `2 ^ 128` values. -/
theorem card_block : Fintype.card Block = 2 ^ 128 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- The rate part has `2 ^ 1088` values. -/
theorem card_rate : Fintype.card Rate = 2 ^ 1088 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- The capacity part has `2 ^ 512` values. -/
theorem card_cap : Fintype.card Cap = 2 ^ 512 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- **`emAdvantage_le` at 128-bit blocks.** For every adversary with at most `2 ^ 40` construction
queries and `2 ^ 40` permutation queries, the Even-Mansour advantage is at most
`2 · 2 ^ 40 · 2 ^ 40 / 2 ^ 128`, which is below `1`. -/
theorem emAdvantage_le_witness (A : OracleAdv (EMQuery Block) Block Bool)
    (hE : A.IsQueryBoundBy costE (2 ^ 40)) (hP : A.IsQueryBoundBy costP (2 ^ 40)) :
    emAdvantage A ≤ ((2 * 2 ^ 40 * 2 ^ 40 : ℕ) : ℝ≥0∞) / Fintype.card Block ∧
      ((2 * 2 ^ 40 * 2 ^ 40 : ℕ) : ℝ≥0∞) / Fintype.card Block < 1 := by
  refine ⟨emAdvantage_le A _ _ hE hP, ?_⟩
  rw [card_block]
  rw [← ENNReal.toReal_lt_toReal (by finiteness) ENNReal.one_ne_top]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_one]
  norm_num

/-- **`spongePRF_advantage_le` at the SHA3-256 state.** For every adversary whose construction
queries have total length at most `2 ^ 40` blocks, the PRF advantage of the sponge over a random
permutation of `Rate × Cap` is at most the remainder, which is below `1`. -/
theorem spongePRF_advantage_le_witness (A : OracleAdv (Rate × List Rate) Rate Bool)
    (hA : A.IsQueryBoundBy msgCost (2 ^ 40)) :
    Advantage (spongePermGame (C := Cap) A) (rfGame A) ≤
        ((2 ^ 40 * (2 ^ 40 - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card (Rate × Cap) +
        ((2 ^ 40 * (2 ^ 40 + 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card Cap ∧
      ((2 ^ 40 * (2 ^ 40 - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card (Rate × Cap) +
        ((2 ^ 40 * (2 ^ 40 + 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card Cap < 1 := by
  refine ⟨spongePRF_advantage_le A _ hA, ?_⟩
  simp only [Fintype.card_prod, card_rate, card_cap]
  rw [← ENNReal.toReal_lt_toReal (by finiteness) ENNReal.one_ne_top,
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  norm_num

/-- **`iksAdvantage_le` at the SHA3-256 state.** For every adversary whose construction queries
have total length at most `2 ^ 40` blocks and that asks at most `2 ^ 40` permutation queries, the
advantage against the inner-keyed sponge with a 512-bit key is at most the remainder, which is
below `1`. -/
theorem iksAdvantage_le_witness (A : OracleAdv (KSQuery Rate Cap) (Rate × Cap) Bool)
    (hσ : A.IsQueryBoundBy costC (2 ^ 40)) (hp : A.IsQueryBoundBy costPerm (2 ^ 40)) :
    Advantage (iksRealGame A) (iksIdealGame A) ≤
        ((2 * 2 ^ 40 * 2 ^ 40 : ℕ) : ℝ≥0∞) / Fintype.card Cap +
        (((2 ^ 40 * (2 ^ 40 - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card (Rate × Cap) +
          ((2 ^ 40 * (2 ^ 40 + 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card Cap) ∧
      ((2 * 2 ^ 40 * 2 ^ 40 : ℕ) : ℝ≥0∞) / Fintype.card Cap +
        (((2 ^ 40 * (2 ^ 40 - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card (Rate × Cap) +
          ((2 ^ 40 * (2 ^ 40 + 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card Cap) < 1 := by
  refine ⟨iksAdvantage_le cap_add_self A _ _ hσ hp, ?_⟩
  simp only [Fintype.card_prod, card_rate, card_cap]
  rw [← ENNReal.toReal_lt_toReal (by finiteness) ENNReal.one_ne_top,
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  norm_num

/-- **`kdAdvantage_le` at the SHA3-256 state.** For every adversary with at most `2 ^ 40` absorb
calls and at most `2 ^ 40` permutation queries, the advantage against the keyed duplex with a
512-bit key is at most the remainder, which is below `1`. -/
theorem kdAdvantage_le_witness (A : OracleAdv (KDQuery Rate Cap) (Rate × Cap) Bool)
    (hσ : A.IsQueryBoundBy costAbs (2 ^ 40)) (hp : A.IsQueryBoundBy costPub (2 ^ 40)) :
    Advantage (kdRealGame A) (kdIdealGame A) ≤
        ((2 * 2 ^ 40 * 2 ^ 40 : ℕ) : ℝ≥0∞) / Fintype.card Cap +
        (((2 ^ 40 * (2 ^ 40 - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card (Rate × Cap) +
          ((2 ^ 40 * (2 ^ 40 + 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card Cap) ∧
      ((2 * 2 ^ 40 * 2 ^ 40 : ℕ) : ℝ≥0∞) / Fintype.card Cap +
        (((2 ^ 40 * (2 ^ 40 - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card (Rate × Cap) +
          ((2 ^ 40 * (2 ^ 40 + 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card Cap) < 1 := by
  refine ⟨kdAdvantage_le cap_add_self A _ _ hσ hp, ?_⟩
  simp only [Fintype.card_prod, card_rate, card_cap]
  rw [← ENNReal.toReal_lt_toReal (by finiteness) ENNReal.one_ne_top,
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  norm_num

/-- **`crGame_le` at the SHA3-256 state.** For every adversary with at most `2 ^ 40` permutation
queries, the probability of a collision between messages of at most `2 ^ 40` blocks is at most
`crBound 0 (2 ^ 40 + 2 · 2 ^ 40)`, which is below `1`. -/
theorem crGame_le_witness
    (A : OracleAdv (PermQuery (Rate × Cap)) (Rate × Cap) ((Rate × List Rate) × (Rate × List Rate)))
    (hA : A.IsQueryBound (2 ^ 40)) :
    crGame (2 ^ 40) A true ≤ crBound (R := Rate) (C := Cap) 0 (2 ^ 40 + 2 * 2 ^ 40) ∧
      crBound (R := Rate) (C := Cap) 0 (2 ^ 40 + 2 * 2 ^ 40) < 1 := by
  refine ⟨crGame_le (2 ^ 40) A _ hA, ?_⟩
  simp only [crBound, Fintype.card_prod, card_rate, card_cap]
  rw [← ENNReal.toReal_lt_toReal (ENNReal.div_ne_top (by simp) (by norm_num)) ENNReal.one_ne_top]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  norm_num

/-- **`preGame_le` at the SHA3-256 state.** For every adversary with at most `2 ^ 40`
permutation queries and every target `h`, the probability of a preimage of `h` of at most
`2 ^ 40` blocks is at most `crBound 1 (2 ^ 40 + 2 ^ 40)`, which is below `1`. -/
theorem preGame_le_witness (h : Rate)
    (A : OracleAdv (PermQuery (Rate × Cap)) (Rate × Cap) (Rate × List Rate))
    (hA : A.IsQueryBound (2 ^ 40)) :
    preGame (2 ^ 40) h A true ≤ crBound (R := Rate) (C := Cap) 1 (2 ^ 40 + 2 ^ 40) ∧
      crBound (R := Rate) (C := Cap) 1 (2 ^ 40 + 2 ^ 40) < 1 := by
  refine ⟨preGame_le (2 ^ 40) h A _ hA, ?_⟩
  simp only [crBound, Fintype.card_prod, card_rate, card_cap]
  rw [← ENNReal.toReal_lt_toReal (ENNReal.div_ne_top (by simp) (by norm_num)) ENNReal.one_ne_top]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  norm_num

end CatCrypt.Crypto.IdealModels.Witness
