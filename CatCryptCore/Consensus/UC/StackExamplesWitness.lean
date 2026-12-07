/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Consensus.UC.StackExamples

/-!
# Witness of the stack realization

`UC.Stack.stack_realizes` applied at the lottery instance with `M = 4 ^ (K + 5)` hash values,
with a bound `ε < 1`.

## Main results

* `UC.Stack.LotteryInstance.instance_realizes_lt_one_witness`: FFG over PoS-NSB realizes
  `F_FinTree` with a bound `ε < 1`.
-/

set_option autoImplicit false

@[expose] public section

namespace CatCryptCore.Consensus.UC.Stack.LotteryInstance

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open CatCryptCore.Consensus.UC.FTree CatCryptCore.Consensus.UC.Chain
open CatCryptCore.Consensus.UC.FFGGadget
open PoSNSB PoSNSB.LotteryInstance Corruption
open CatCrypt.Crypto.Signatures CatCrypt.Crypto.Assumptions
open scoped ENNReal

attribute [local instance] PoSNSB.Instance.corruption

/-- **The stack realization at a bound below `1`.** For `M = 4 ^ (K + 5)`, the instance of
`stack_realizes` at the lottery parameters holds with a bound `ε < 1`. -/
theorem instance_realizes_lt_one_witness (K : ℕ) (M : ℕ) [NeZero M] (hM : M = 4 ^ (K + 5))
    (hK : K + 2 ≤ 2000) {PK SK Sig : Type}
    (Sch : PSigScheme (Block Unit (Fin M) (Fin 1)) PK SK Sig) [Sch.Deterministic]
    (A : Adversary Unit (Fin M) 1 2000 (K + 1) PK Sig) (Δ : ℕ)
    (exF : TreeView (Option (Fin 1)) (Block Unit (Fin M) (Fin 1))) :
    ∃ ε : ℝ≥0∞, ε < 1 ∧
      Realizes (stackReal (P M (K + 1)) Sch A (Tree M (K + 1)) (H M (K + 1)) (cd M (K + 1))
          (cfg M (K + 1)) K μ 1000 Δ exF)
        (ideal (stackF (P M (K + 1)) Sch A (Tree M (K + 1)) (H M (K + 1)) (cd M (K + 1)) μ 1000 K
            1000 10 (1 / 4) Δ (cfg M (K + 1)) exF)
          (stackSim (P M (K + 1)) Sch A (Tree M (K + 1)) (H M (K + 1)) (cd M (K + 1)) μ 1000 K
            1000 10 (1 / 4) Δ (cfg M (K + 1)) exF))
        (fun _ _ => ε) := by
  have h := stack_realizes (P M (K + 1)) Sch A (Tree M (K + 1)) (H M (K + 1)) (cd M (K + 1)) μ
    1000 K 1000 10 (1 / 4) Δ (cfg M (K + 1)) exF (protocolHyp M (K + 1)) (tree_longest M (K + 1))
    (by norm_num) (by norm_num) hK le_rfl (by norm_num)
    (by rw [pH_ν, pA_ν]; norm_num) (by rw [pH_ν, pA_ν]; norm_num)
    (by rw [pH_ν, pA_ν]; norm_num) rfl (Or.inr (by norm_num)) rfl rfl (cfg_honest M (K + 1)) rfl
    le_rfl le_rfl (by simp [cfg]) rfl
    (show 3 * FFG.stake (fun o : Option (Fin 1) => o.elim 0 fun _ => 1)
        (Finset.univ \ {some 0}) < FFG.totalStake fun o : Option (Fin 1) => o.elim 0 fun _ => 1
      by decide)
  simp only [posFail, Finset.sum_eq_zero fun i _ => forger_advantage_of_honest (P M (K + 1)) Sch
      A hcor (H M (K + 1)) (cd M (K + 1)) μ 1000 K i, add_zero] at h
  subst hM
  refine ⟨_, instance_bound_lt_one K, ?_⟩
  intro ζ Z
  exact (h ζ Z).trans (add_le_add_right (collFinder_advantage_le _ K Sch A) _)

end CatCryptCore.Consensus.UC.Stack.LotteryInstance
