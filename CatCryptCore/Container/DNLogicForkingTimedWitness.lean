/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Container.DNLogicForkingWitness
public import CatCryptCore.Crypto.FiatShamirROM.ReductionWitness

/-!
# Witness of the certified time of the rewinding extractor

`forkExtractor_timed` at the Σ-protocol `boolSigma` with challenge space `Bool` and the
query-free adversary `boolAdversary`, with the costed form `boolTimedAdversary` of the adversary
(a single return node, so time `0`), the zero cost companion of the verifier key, the verifier
step bound `2 V + 6` and all other prices `0`. The adversary wins with probability `1`, so the
extraction bound `forkBound` is `1/2`, a positive value.

## Main results

* `forkAcc_boolAdversary` — the adversary wins with probability `1`
* `forkBound_boolAdversary` — the extraction bound is `1/2`
* `forkExtractor_timed_witness` — the three conjuncts of `forkExtractor_timed` at these
  parameters and the positivity of `forkBound`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Unary

open scoped ENNReal

/-- The costed form of `boolAdversary`: its output as a single return node. -/
def boolTimedAdversary (_ : boolSigma.Stmt) :
    OracleAdv.Timed (Query boolSigma Unit) (Answer boolSigma) (Forgery boolSigma Unit) :=
  .ret ((), ((), ()))

/-- The costed form `boolTimedAdversary` erases to `boolAdversary`. -/
theorem erase_boolTimedAdversary (x : boolSigma.Stmt) :
    (boolTimedAdversary x).erase = boolAdversary.run x := by
  simp [boolTimedAdversary, boolAdversary, OracleAdv.Timed.erase]

/-- The verifier step bound `2 V + 6` of `boolSigma` at the zero cost companion. -/
theorem boolSigma_verifyCostLe :
    ((boolSigma.toProtocol Unit)).VerifyCostLe (fun _ _ _ _ => 0)
      (2 * (boolSigma.toProtocol Unit).V + 6) := by
  intro x m σ vs hvs
  grind

/-- The time bound of one fork of `boolAdversary` at the verifier step bound `2 V + 6`, time
`0` of the adversary and all other prices `0`. -/
noncomputable abbrev boolForkTime : ℕ :=
  2 * (0 + (2 * (boolSigma.toProtocol Unit).V + 6 +
    (boolSigma.toProtocol Unit).V * (2 * (boolSigma.toProtocol Unit).V + 6 + 1)) +
    ((0 + 0 + 1) * (0 + (boolSigma.toProtocol Unit).V) + (0 + 1) * 0)) + 0

/-- The adversary `boolAdversary` wins the simulated EUF-CMA game with probability `1`. -/
theorem forkAcc_boolAdversary : forkAcc boolAdversary () = 1 := by
  unfold forkAcc
  rw [PMF.toOuterMeasure_apply_eq_one_iff]
  intro y hy
  have hy' : ∃ e : Bool, y = (((), (), ()),
      ({ hash := [(((), ()), e)], prog := [], signed := [], rej := [] } :
        (boolSigma.toProtocol Unit).Tables), false) := by
    simpa [boolAdversary, withVerify, verifyQueries, OracleAdv.run, OracleForking.toOracle,
      simStep, hashStep, OracleForking.Step.toPMF, Protocol.Tables.empty,
      Protocol.Tables.lookup, lookupIn, findKey] using hy
  obtain ⟨e, rfl⟩ := hy'
  simp [wins, verifyVals, Protocol.Tables.lookup, lookupIn, findKey]

/-- The extraction bound of `boolAdversary` is `1/2`. -/
theorem forkBound_boolAdversary : forkBound boolAdversary () = 1 / 2 := by
  simp [forkBound, forkAcc_boolAdversary, Fintype.card_bool, ENNReal.one_sub_inv_two]

/-- `forkExtractor_timed` at `boolSigma`, `boolAdversary`, `boolTimedAdversary`, the zero
cost companion and the prices `0`: the costed reduction has the output distribution of the
reduction, its time is at most `boolForkTime`, the extractor with price `boolForkTime` has
expected cost at most `boolForkTime / forkBound boolAdversary x`, and `forkBound` is
positive. -/
theorem forkExtractor_timed_witness (x : boolSigma.Stmt) :
    (∀ {U : Type} (O' : U → Empty → PMF (Empty × U)) (u : U),
        (OracleAdv.run O' (extractReduction.timed (fun _ _ _ _ => 0) 0 0 0 0
          boolTimedAdversary x).2.erase u).map Prod.fst = extractReduction boolAdversary x) ∧
      OracleAdv.Timed.StepTimeBound (extractReduction.timed (fun _ _ _ _ => 0) 0 0 0 0
        boolTimedAdversary x) boolForkTime ∧
      (∀ (N : ℕ) (h : Heap),
        ecost (forkExtractor boolAdversary (boolForkTime + 0 + 0) x N) h ≤
          ((boolForkTime + 0 + 0 : ℕ) : ℝ≥0∞) / forkBound boolAdversary x) ∧
      0 < forkBound boolAdversary x := by
  obtain ⟨h1, h2, h3⟩ := forkExtractor_timed boolSigma_specialSound boolAdversary
    (A' := boolTimedAdversary) erase_boolTimedAdversary (fun _ _ _ _ => 0)
    (2 * (boolSigma.toProtocol Unit).V + 6) boolSigma_verifyCostLe 0 0 0 0 0 (T := 0)
    (fun _ => by simp [OracleAdv.Timed.TimeBound, boolTimedAdversary]) x
  refine ⟨h1, h2, h3, ?_⟩
  have hx : x = () := rfl
  subst hx
  rw [forkBound_boolAdversary]
  simp

end CatCrypt.Crypto.FiatShamirROM
