/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.NIZK
public import CatCryptCore.Container.DNLogicForkingWitness

/-!
# Witnesses of the zero-knowledge and knowledge-soundness bounds of the strong Fiat–Shamir
transform

`zkReal_le_zkSim` bounds the zero-knowledge distance of the strong Fiat–Shamir transform
by `qP·δ + qP·(qH + qP)·γ`, and `ksExtractProb_ge` bounds the probability of the forking
extractor from below. The theorems here apply them to `unitSigma` on the session
identifiers `Unit`, to the distinguisher and the knowledge-soundness adversary that make
no query. The hypotheses hold: honest and simulated transcripts coincide (`δ = 0`), the
commitment bound is `1`, and special soundness is vacuous for one challenge. The remainder
of the zero-knowledge bound, `qP·δ + qP·(qH + qP)·γ`, is `0 < 1`.

## Main results

* `zkReal_le_zkSim_witness` — `zkReal_le_zkSim` at `unitSigma` with the remainder below `1`
* `ksExtractProb_ge_witness` — `ksExtractProb_ge` at `unitSigma`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open scoped ENNReal

/-- The distinguisher against `unitSigma` on the session identifiers `Unit` that outputs
`true` without a query. -/
noncomputable def unitDistinguisher : ZKDistinguisher unitSigma Unit 0 0 where
  run := .ret true
  isQueryBound := trivial

/-- The knowledge-soundness adversary against `unitSigma` on the session identifiers `Unit`
that outputs its statement and proof without a query. -/
noncomputable def unitKSAdversary : KSAdversary unitSigma Unit 0 where
  run := .ret ((), (), ((), ()))
  isQueryBound := trivial

theorem unitSigma_statHVZKAt (x : unitSigma.Stmt) (w : unitSigma.Wit) :
    unitSigma.StatHVZKAt x w 0 := by
  intro e g hg _
  simp

theorem unitSigma_commitBoundAt (x : unitSigma.Stmt) (w : unitSigma.Wit) :
    unitSigma.CommitBoundAt x w 1 := by
  intro a
  simp_all

theorem unitSigma_specialSound : unitSigma.SpecialSound := by
  grind [Sigma.SpecialSound]

/-- `zkReal_le_zkSim` at `unitSigma`, `unitDistinguisher`, no queries, HVZK distance `0` and
commitment bound `1`, with the remainder `qP·δ + qP·(qH + qP)·γ` below `1`. -/
theorem zkReal_le_zkSim_witness :
    zkReal unitDistinguisher ≤ zkSim unitDistinguisher +
        ((0 : ℕ) * (0 : ℝ≥0∞) + ((0 * (0 + 0) : ℕ) : ℝ≥0∞) * 1) ∧
      ((0 : ℕ) * (0 : ℝ≥0∞) + ((0 * (0 + 0) : ℕ) : ℝ≥0∞) * 1) < 1 :=
  ⟨zkReal_le_zkSim (δ := 0) (γ := 1) (fun x w _ => unitSigma_statHVZKAt x w)
    (fun x w _ => unitSigma_commitBoundAt x w) unitDistinguisher, by simp⟩

/-- `ksExtractProb_ge` at `unitSigma` on the session identifiers `Unit` and the query-free
adversary `unitKSAdversary`. -/
theorem ksExtractProb_ge_witness :
    ksAdvantage unitKSAdversary *
        (ksAdvantage unitKSAdversary / ((0 + 1 : ℕ) : ℝ≥0∞) - 1 / Fintype.card unitSigma.Ch) ≤
      ksExtractProb unitKSAdversary :=
  ksExtractProb_ge unitSigma_specialSound unitKSAdversary

end CatCrypt.Crypto.FiatShamirROM
