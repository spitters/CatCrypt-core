/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Consensus.PoSNSB.ProbExamples

/-!
# Witnesses of the PoS-NSB security theorem and the chain realization

`pos_nsb_security` and `UC.Chain.chain_realizes` applied at the lottery instance with
`M = 4 ^ (K + 5)` hash values, with a failure bound `ε < 1`.

## Main results

* `PoSNSB.LotteryInstance.instance_security_lt_one`: the security failure probability of the
  family is at most some `ε < 1`.
* `UC.Chain.LotteryInstance.instance_realizes_lt_one`: the protocols realize `F_Tree` with a
  bound `ε < 1`.
-/

set_option autoImplicit false

@[expose] public section

namespace CatCryptCore.Consensus.PoSNSB

open Parameters BlockParameters Corruption Execution
open CatCrypt.Crypto CatCrypt.Crypto.Signatures CatCrypt.Crypto.Assumptions
open scoped ENNReal

namespace LotteryInstance

attribute [local instance] Instance.corruption

/-- **The security theorem at a bound below `1`.** For `M = 4 ^ (K + 5)`, the instance of
`pos_nsb_security` at the lottery parameters holds with a bound `ε < 1`. -/
theorem instance_security_lt_one (K : ℕ) (M : ℕ) [NeZero M] (hM : M = 4 ^ (K + 5))
    (hK : K + 2 ≤ 2000) {PK SK Sig : Type}
    (Sch : PSigScheme (Block Unit (Fin M) (Fin 1)) PK SK Sig) [Sch.Deterministic]
    (A : Adversary Unit (Fin M) 1 2000 (K + 1) PK Sig) :
    ∃ ε : ℝ≥0∞, ε < 1 ∧
      (seedDist Sch (H M (K + 1)) (cd M (K + 1)) μ (P M (K + 1)).h0 1000 2000).toOuterMeasure
        {ω | ¬Good (P M (K + 1)) Sch A (Tree M (K + 1)) ν K 1000 10 (1 / 4) ω} ≤ ε := by
  have h := pos_nsb_security (P M (K + 1)) Sch A (Tree M (K + 1)) (protocolHyp M (K + 1))
    (tree_longest M (K + 1)) (H M (K + 1)) (cd M (K + 1)) μ 1000 K 1000 10 (1 / 4) (by norm_num)
    (by norm_num) hK le_rfl (by norm_num) (by rw [pH_ν, pA_ν]; norm_num)
    (by rw [pH_ν, pA_ν]; norm_num) (by rw [pH_ν, pA_ν]; norm_num)
  rw [posFail, Finset.sum_eq_zero fun i _ => forger_advantage_of_honest (P M (K + 1)) Sch A hcor
    (H M (K + 1)) (cd M (K + 1)) μ 1000 K i, add_zero] at h
  subst hM
  exact ⟨_, instance_bound_lt_one K,
    h.trans (add_le_add_right (collFinder_advantage_le _ K Sch A) _)⟩

end LotteryInstance

end CatCryptCore.Consensus.PoSNSB

namespace CatCryptCore.Consensus.UC.Chain.LotteryInstance

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open CatCryptCore.Consensus.UC.FTree
open PoSNSB PoSNSB.LotteryInstance Corruption
open CatCrypt.Crypto.Signatures CatCrypt.Crypto.Assumptions
open scoped ENNReal

attribute [local instance] PoSNSB.Instance.corruption

/-- **The chain realization at a bound below `1`.** For `M = 4 ^ (K + 5)`, the instance of
`chain_realizes` at the lottery parameters holds with a bound `ε < 1`. -/
theorem instance_realizes_lt_one (K : ℕ) (M : ℕ) [NeZero M] (hM : M = 4 ^ (K + 5))
    (hK : K + 2 ≤ 2000) {PK SK Sig : Type}
    (Sch : PSigScheme (Block Unit (Fin M) (Fin 1)) PK SK Sig) [Sch.Deterministic]
    (A : Adversary Unit (Fin M) 1 2000 (K + 1) PK Sig) (Δ : ℕ) :
    ∃ ε : ℝ≥0∞, ε < 1 ∧
      Realizes
        (chainReal (P M (K + 1)) Sch A (Tree M (K + 1)) (H M (K + 1)) (cd M (K + 1)) K μ 1000 Δ)
        (ideal (chainF (P M (K + 1)) Δ ν 1000 10 (1 / 4))
          (chainSim (P M (K + 1)) Sch A (Tree M (K + 1)) (H M (K + 1)) (cd M (K + 1)) K μ 1000
            Δ))
        (fun _ _ => ε) := by
  have h := chain_realizes (P M (K + 1)) Sch A (Tree M (K + 1)) (H M (K + 1)) (cd M (K + 1))
    (protocolHyp M (K + 1)) (tree_longest M (K + 1)) μ 1000 K 1000 10
    (1 / 4) Δ (by norm_num) (by norm_num) hK le_rfl (by norm_num)
    (by rw [pH_ν, pA_ν]; norm_num) (by rw [pH_ν, pA_ν]; norm_num)
    (by rw [pH_ν, pA_ν]; norm_num)
  simp only [posFail, Finset.sum_eq_zero fun i _ => forger_advantage_of_honest (P M (K + 1)) Sch
      A hcor (H M (K + 1)) (cd M (K + 1)) μ 1000 K i, add_zero] at h
  subst hM
  refine ⟨_, instance_bound_lt_one K, ?_⟩
  intro ζ Z
  exact (h ζ Z).trans (add_le_add_right (collFinder_advantage_le _ K Sch A) _)

end CatCryptCore.Consensus.UC.Chain.LotteryInstance
