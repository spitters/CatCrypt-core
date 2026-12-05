/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Assumptions.CR
public import CatCryptCore.Crypto.ForkingLemma

/-!
# Collision finders from winning conditions

The hash-function games and their reductions are defined in
`CatCrypt.Crypto.Assumptions.CR` over the keyed family `HashScheme`
(`hash : Key → Input → Output`; every game samples the key and gives it to the
adversary):

* CR ⟹ TCR: `tcr_eq_cr` with the reduction `tcrToCR`
  (`TCR_Advantage h A = CR_Search_Advantage h (tcrToCR h A)`);
* CR ⟹ Pre: `pre_le_cr` with the reduction `preToCR`
  (`Pre_Advantage h A ≤ CR_Search_Advantage h (preToCR h A) + |Output| / |Input|`).

These replace the unkeyed reductions `tcr_eq_cr_search`, `tcr_le_cr_search`
(`cr_adversary_of_tcr`) and `pre_le_cr_search` (`cr_adversary_of_pre`), and the
collision-search game of `HashScheme` replaces `KeyedHashScheme`,
`KeyedCR_Search_Game`, `KeyedCR_Search_Advantage` and `keyedCR_search_ofKeyless`.

## Main result

* `prTrue_le_cr_search_of_collision` — a game whose winning outputs map to
  collisions under every key is bounded by the collision-search advantage of the
  finder that ignores the key, runs the adversary once and applies that map.

## Fixed hashes

A fixed hash is the family over the one-point key type (`Key := Unit`). It has
collisions, so a collision finder with advantage 1 exists and no statement
assumes that every finder has small advantage. Following Rogaway, *Formalizing
Human Ignorance* (VIETCRYPT 2006), a theorem about a construction over a fixed
hash names an explicit finder `B A` built from the adversary `A` and bounds
`Adv(A) ≤ CR_Search_Advantage h (B A)`.

## References

* Rogaway & Shrimpton, *Cryptographic Hash-Function Basics*, FSE 2004
* Rogaway, *Formalizing Human Ignorance*, VIETCRYPT 2006
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Assumptions

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open scoped ENNReal

/-! ## Collision finders from winning conditions -/

/-- If every winning output `a` of `A` maps under `g` to a collision of `h k` for
    every key `k`, the winning probability of `A` is at most the collision-search
    advantage of the finder that ignores the key, runs `A` once and outputs `g a`. -/
theorem prTrue_le_cr_search_of_collision (h : HashScheme) {α : Type}
    (A : SPComp α) (win : α → Bool) (g : α → h.Input × h.Input)
    (himp : ∀ k a, win a = true →
      h.hash k (g a).1 = h.hash k (g a).2 ∧ (g a).1 ≠ (g a).2) :
    prTrue (SPComp.bind A (fun a => SPComp.pure (win a))) Heap.empty ≤
      CR_Search_Advantage h (fun _ => SPComp.bind A (fun a => SPComp.pure (g a))) := by
  unfold CR_Search_Advantage CR_Search_Game
  simp only [SPComp.monad_bind_eq, SPComp.bind_assoc, SPComp.pure_bind]
  rw [prTrue_bind_sample]
  have hk : ∀ k : h.Key,
      prTrue (SPComp.bind A (fun a => SPComp.pure (win a))) Heap.empty ≤
        prTrue (SPComp.bind A (fun a => SPComp.pure
          (decide (h.hash k (g a).1 = h.hash k (g a).2 ∧ (g a).1 ≠ (g a).2)))) Heap.empty := by
    intro k
    apply ForkingLemma.prTrue_bind_mono
    intro a h'
    rw [ForkingLemma.prTrue_pure_bool, ForkingLemma.prTrue_pure_bool]
    cases hw : win a with
    | false => simp
    | true =>
      have hc := himp k a hw
      simp only [decide_eq_true hc, ite_true, le_refl]
  have hcard : (Fintype.card h.Key : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  calc prTrue (SPComp.bind A (fun a => SPComp.pure (win a))) Heap.empty
      = ∑ _k : h.Key, (↑(Fintype.card h.Key) : ℝ≥0∞)⁻¹ *
          prTrue (SPComp.bind A (fun a => SPComp.pure (win a))) Heap.empty := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          ENNReal.mul_inv_cancel hcard (ENNReal.natCast_ne_top _), one_mul]
    _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_right (hk k) _

end CatCrypt.Crypto.Assumptions
