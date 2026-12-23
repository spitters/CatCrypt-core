/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.StraightLineCls
public import CatCryptCore.Crypto.FiatShamirROM.ReductionWitness

/-!
# Witness of the EUF-CMA bound of Fiat–Shamir signatures by straight-line extraction

`fiatShamir_rom_eufcma_sl` bounds the EUF-CMA advantage by the relation advantage of the
straight-line reduction plus `(qH + V + μ·qS)·ε` and the zero-knowledge and key-bound terms.
The theorem here applies it to the protocol of `boolSigma` on messages `Unit`, to the
log extractor whose bad-answer set is empty (`ε = 0`) and to the query-free adversary
`boolAdversary`. The tables bound is `N = 1`, the HVZK distance is `0` and the key bound
is `1`. The remainder of the bound, the terms that are not an advantage, is `0 < 1`.

## Main results

* `boolLogExtractor` — the log extractor with `ε = 0`
* `fiatShamir_rom_eufcma_sl_witness` — `fiatShamir_rom_eufcma_sl` at these with the
  remainder below `1`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open scoped ENNReal

/-- The log extractor of the protocol of `boolSigma` for the relation that holds everywhere
on tables with at most `1` entry, with the empty bad-answer set. -/
noncomputable def boolLogExtractor :
    (boolSigma.toProtocol Unit).LogExtractor (fun _ _ => True) 1 0 where
  ext _ _ _ := ()
  Bad _ _ _ _ := false
  bad_le := by
    intro x t k _
    simp
  simBad_le := by
    intro x t m _
    unfold sampleVec
    simp_all
  sound _ _ _ _ _ _ _ := trivial

theorem boolSigma_hlen (look : (boolSigma.toProtocol Unit).Key →
    Option (boolSigma.toProtocol Unit).Ch) (x : (boolSigma.toProtocol Unit).Stmt)
    (m : (boolSigma.toProtocol Unit).Msg) (e : Fin (boolSigma.toProtocol Unit).μ →
      (boolSigma.toProtocol Unit).Ch) (s : (boolSigma.toProtocol Unit).SimRand) :
    ((boolSigma.toProtocol Unit).simTrace look x m e s).1.length +
      ((boolSigma.toProtocol Unit).simTrace look x m e s).2.1.length ≤
      (boolSigma.toProtocol Unit).μ := by
  simp [Protocol.simTrace, Sigma.toProtocol]

theorem boolSigma_statHVZKAt (x : (boolSigma.toProtocol Unit).Stmt)
    (w : (boolSigma.toProtocol Unit).Wit) : (boolSigma.toProtocol Unit).StatHVZKAt x w 0 := by
  intro m look g hg
  have hf : List.finRange 1 = [0] := rfl
  simp [Protocol.hidFresh, Protocol.trace, Protocol.simTrace, Protocol.vals, Protocol.simVals,
    Sigma.toProtocol, Protocol.evEntries, Protocol.entries, Protocol.view, Protocol.pubEntries,
    effVec, effVal, hf]

theorem boolSigma_keyBoundAt (x : (boolSigma.toProtocol Unit).Stmt)
    (w : (boolSigma.toProtocol Unit).Wit) : (boolSigma.toProtocol Unit).KeyBoundAt x w 1 := by
  intro m look Q
  simp only [Protocol.flagging, Sigma.toProtocol, PMF.uniformFintype_apply,
    Fintype.card_pi, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Fintype.card_bool,
    Finset.prod_const, Finset.card_singleton, pow_one, Nat.cast_ofNat, Fintype.card_unique,
    Nat.cast_one, inv_one, Finset.sum_singleton, one_mul, tsum_fintype,
    PUnit.default_eq_unit]
  refine (Finset.sum_le_sum fun e _ => mul_le_mul_right (PMF.coe_le_one _ _) _).trans ?_
  simp

/-- `fiatShamir_rom_eufcma_sl` at the protocol of `boolSigma`, `boolLogExtractor`, no queries,
`N = 1`, HVZK distance `0` and key bound `1`, with the terms that are not an advantage,
`(qH + V + μ·qS)·ε` and the expectation of `qS·δ + qS·(qH + V + μ·qS)·γ`, below `1`. -/
theorem fiatShamir_rom_eufcma_sl_witness :
    eufcmaAdvantage boolAdversary ≤
        (boolSigma.toProtocol Unit).relAdvantage (fun _ _ => True)
          (slReduction boolLogExtractor boolAdversary) +
        ((0 + (boolSigma.toProtocol Unit).V + (boolSigma.toProtocol Unit).μ * 0 : ℕ) : ℝ≥0∞) *
          0 +
        ∑' xw, (boolSigma.toProtocol Unit).gen xw * ((0 : ℕ) * (0 : ℝ≥0∞) +
          ((0 * (0 + (boolSigma.toProtocol Unit).V + (boolSigma.toProtocol Unit).μ * 0) : ℕ) :
            ℝ≥0∞) * 1) ∧
      ((0 + (boolSigma.toProtocol Unit).V + (boolSigma.toProtocol Unit).μ * 0 : ℕ) : ℝ≥0∞) *
          0 +
        ∑' xw, (boolSigma.toProtocol Unit).gen xw * ((0 : ℕ) * (0 : ℝ≥0∞) +
          ((0 * (0 + (boolSigma.toProtocol Unit).V + (boolSigma.toProtocol Unit).μ * 0) : ℕ) :
            ℝ≥0∞) * 1) < 1 :=
  ⟨fiatShamir_rom_eufcma_sl boolLogExtractor (by simp) boolSigma_hlen (δ := fun _ => 0)
    (γ := fun _ => 1) (fun xw _ => boolSigma_statHVZKAt xw.1 xw.2)
    (fun xw _ => boolSigma_keyBoundAt xw.1 xw.2) boolAdversary, by simp⟩

end CatCrypt.Crypto.FiatShamirROM
