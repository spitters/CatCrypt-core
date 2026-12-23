/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.Reduction

/-!
# Witness of the EUF-CMA bound of Fiat–Shamir signatures in the random-oracle model

`fiatShamir_rom_eufcma` bounds the extraction advantage from below by
`ε'·(ε'/(qH + 1) − 1/|Ch|)` with `ε' = eufcmaAdvantage A − qS·(qH + 1 + qS)·γ`. The theorem
here applies it to the Σ-protocol `boolSigma` over `Unit` with the challenge space `Bool`
whose relation holds everywhere, and to the adversary that outputs its forgery without a
query. The hypotheses hold: special soundness is vacuous, honest and simulated transcripts
coincide, and the commitment bound is `1`. The terms of the bound that are not an
advantage, `qS·(qH + 1 + qS)·γ` and `1/|Ch|`, are below `1`.

## Main results

* `boolSigma`, `boolAdversary` — the Σ-protocol with challenge space `Bool` and the
  query-free adversary
* `fiatShamir_rom_eufcma_witness` — `fiatShamir_rom_eufcma` at these with the remainder
  below `1`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open scoped ENNReal

/-- The Σ-protocol over `Unit` with challenge space `Bool`, whose relation holds everywhere
and whose verifier accepts every transcript. -/
noncomputable abbrev boolSigma : FiatShamirROM.Sigma where
  Stmt := Unit
  Wit := Unit
  Com := Unit
  Ch := Bool
  Resp := Unit
  Rand := Unit
  SimRand := Unit
  rel _ _ := True
  gen := PMF.pure ((), ())
  commit _ _ _ := ()
  respond _ _ _ _ := ()
  verify _ _ _ _ := true
  simulate _ _ _ := ((), ())
  extract _ _ _ _ _ _ := ()

/-- The EUF-CMA adversary against `boolSigma` on messages `Unit` that outputs the forgery
`((), ((), ()))` without a query. -/
noncomputable def boolAdversary : Adversary boolSigma Unit 0 0 where
  run _ := .ret ((), ((), ()))
  isQueryBound _ := trivial

theorem boolSigma_specialSound : boolSigma.SpecialSound := by
  grind [Sigma.SpecialSound]

theorem boolSigma_perfectHVZK : boolSigma.PerfectHVZK := by
  intro x w _ e
  simp

theorem boolSigma_commitBound : boolSigma.CommitBound 1 := by
  intro x w _ a
  simp_all

/-- `fiatShamir_rom_eufcma` at `boolSigma`, `boolAdversary`, no queries and the commitment
bound `1`, with the terms that are not an advantage, `qS·(qH + 1 + qS)·γ` and `1/|Ch|`,
below `1`. -/
theorem fiatShamir_rom_eufcma_witness :
    (eufcmaAdvantage boolAdversary - ((0 * (0 + 1 + 0) : ℕ) : ℝ≥0∞) * 1) *
        ((eufcmaAdvantage boolAdversary - ((0 * (0 + 1 + 0) : ℕ) : ℝ≥0∞) * 1) /
            ((0 + 1 : ℕ) : ℝ≥0∞) - 1 / Fintype.card boolSigma.Ch) ≤
      boolSigma.relAdvantage (extractReduction boolAdversary) ∧
    ((0 * (0 + 1 + 0) : ℕ) : ℝ≥0∞) * 1 < 1 ∧ 1 / (Fintype.card boolSigma.Ch : ℝ≥0∞) < 1 :=
  ⟨fiatShamir_rom_eufcma boolSigma_specialSound boolSigma_perfectHVZK boolSigma_commitBound
    boolAdversary, by simp, by simp [Fintype.card_bool]⟩

end CatCrypt.Crypto.FiatShamirROM
