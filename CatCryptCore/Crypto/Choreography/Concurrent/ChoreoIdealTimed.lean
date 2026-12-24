/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Concurrent.ChoreoIdeal
public import CatCryptCore.Crypto.Choreography.Concurrent.ChoreoIdealCosts
public import CatCryptCore.Crypto.UCSimulatorCostGraded
public import CatCryptCore.Crypto.UCTransparentMultiTimed
import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DeriveReduction.Basic
import CatCryptCore.Tactics.DeriveTimeBound
public import CatCryptCore.Tactics.DeriveTimeBound.Basic
public import CatCryptCore.Tactics.StdCosts
public import CatCryptCore.Crypto.OracleAdversaryFree
public import CatCryptCore.Core.SPTreeTimedFree
public import CatCryptCore.Tactics.AutoTime.Basic
public import CatCryptCore.Crypto.OracleAdversaryPotential
public import CatCryptCore.ForMathlib.ListLength

/-!
# Running time of the simulator of the sequential ideal system

The costed form of the simulator `seqSim` of `ChoreoIdeal.lean`, derived by
`derive_reduction`, with its erasure theorem `seqSim.erase_timed`, the time bounds of its
`start`, `resume` and `finish` steps (`derive_time_bound` on their `treeHat` trees), and its
graded time bound. The bound of `start` depends on the residual statement and the queues of the
costed state. No module imports this file.

## Main results

* `seqSim.timeBoundGraded_timed` — on the invariant `seqSim.CostInv`, a step after `i`
  activations costs at most `W + 2 L + 12 + 6 i`, for the weight `W` (`IStmt.costWeight`) of
  the initial residual and initial queues of at most `L` entries
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.SecureSynthesis

open CatCrypt.Core
open CatCrypt.Crypto.UCTransparent (MultiHybrid)

variable {LL : LocalLang} {H K : Type}

derive_reduction seqSim
derive_time_bound seqSim.start.treeHat
derive_time_bound seqSim.resume.treeHat
derive_time_bound seqSim.finish.treeHat

/-- The invariant of a costed state of `seqSim.timed` after `i` activations: that of its costed
configuration, `IConf.CostInv`. -/
def seqSim.CostInv (tm te tb W L i : ℕ)
    (s : (IStmt LL H K × ((H → List LL.Val) × (H → ℕ)) ×
      (Party H K → List LL.Val) × (Party H K → ℕ)) × Bool) : Prop :=
  IConf.CostInv tm te tb W L i s.1

section Graded

variable (mal : Party H K → Bool) (u : LL.Val) [DecidableEq H] [DecidableEq K]
  (malCost : Party H K → ℕ) (c₀ : IConf LL H K) (n : ℕ) (evalCost : LL.Op → List LL.Val → ℕ)
  (toBoolCost : LL.Val → ℕ)

/-- The `start` step keeps the invariant, one activation later. -/
theorem seqSim.costInv_start {tm te tb W L i : ℕ} (s) (e : IEv LL H K)
    (hs : seqSim.CostInv tm te tb W L i s) :
    SPTree.Timed.AllRet (fun y => seqSim.CostInv tm te tb W L (i + 1) y.1)
      ((seqSim.timed mal malCost u c₀ n evalCost toBoolCost).start s e) := by
  have hn : seqSim.CostInv tm te tb W L (i + 1) s := IConf.CostInv.succ hs
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  simp only [seqSim.timed]
  cases e with
  | inp h v =>
    simp only [seqSim.start.treeHat.timed]
    refine ⟨h1, fun a => ?_, fun a => ?_, fun a => by have := h4 a; dsimp only; omega,
      fun a => by have := h5 a; dsimp only; omega⟩
    · by_cases e : a = h
      · subst e; have := h2 a; simp; omega
      · have := h2 a; simp [Function.update_of_ne e]; omega
    · have := h3 a; dsimp only; split <;> omega
  | adv p v =>
    simp only [seqSim.start.treeHat.timed]
    refine ⟨h1, fun a => by have := h2 a; dsimp only; omega,
      fun a => by have := h3 a; dsimp only; omega, fun a => ?_, fun a => ?_⟩
    · by_cases e : a = p
      · subst e; have := h4 a; simp; omega
      · have := h4 a; simp [Function.update_of_ne e]; omega
    · have := h5 a; dsimp only; split <;> omega
  | step p =>
    simp only [seqSim.start.treeHat.timed]
    split
    all_goals first
      | exact hn
      | (rename_i heq
         simp only [IConf.cstep, IConf.stepWith_def] at heq
         exact IConf.CostInv.stepWithL mal u ⟨h1, h2, h3, h4, h5⟩ heq)

/-- The `resume` step keeps the invariant, one activation later. -/
theorem seqSim.costInv_resume {tm te tb W L i : ℕ} (s) (o : Option (IOut LL H K))
    (hs : seqSim.CostInv tm te tb W L i s) :
    SPTree.Timed.AllRet (fun y => seqSim.CostInv tm te tb W L (i + 1) y.1)
      ((seqSim.timed mal malCost u c₀ n evalCost toBoolCost).resume s o) := by
  have hn : seqSim.CostInv tm te tb W L (i + 1) s := IConf.CostInv.succ hs
  simp only [seqSim.timed, seqSim.resume.treeHat.timed]
  split <;> (try split) <;> exact hn

/-- The `finish` step keeps the invariant, one activation later. -/
theorem seqSim.costInv_finish {tm te tb W L i : ℕ} (s) (o : Option (IOut LL H K))
    (hs : seqSim.CostInv tm te tb W L i s) :
    SPTree.Timed.AllRet (fun y => seqSim.CostInv tm te tb W L (i + 1) y.1)
      ((seqSim.timed mal malCost u c₀ n evalCost toBoolCost).finish s o) := by
  have hn : seqSim.CostInv tm te tb W L (i + 1) s := IConf.CostInv.succ hs
  simp only [seqSim.timed, seqSim.finish.treeHat.timed]
  exact hn

/-- **Graded running time of the simulator of the sequential ideal system** on the invariant
`seqSim.CostInv`. With the costs of `mal`, an operation of the local language and `toBool`
bounded by `tm`, `te` and `tb`, and the initial queues of at most `L` entries, a step after `i`
activations costs at most `W + 2 L + 12 + 6 i`, where `W` is the weight `IStmt.costWeight` of
the initial residual. The growth comes from the queues, each of at most `L + i` entries, and
their cost companions. -/
theorem seqSim.timeBoundGraded_timed {tm te tb L : ℕ} (hm : ∀ a, malCost a ≤ tm)
    (he : ∀ a b, evalCost a b ≤ te) (hb : ∀ a, toBoolCost a ≤ tb)
    (hL : ∀ h, (c₀.inq h).length ≤ L) (hA : ∀ p, (c₀.advq p).length ≤ L) :
    (seqSim.timed mal malCost u c₀ n evalCost toBoolCost).TimeBoundGraded
      (seqSim.CostInv tm te tb (c₀.term.costWeight tm te tb) L)
      (c₀.term.costWeight tm te tb + 2 * L + 12) 6 := by
  refine ⟨⟨le_rfl, fun a => by simpa [seqSim.timed] using hL a, fun _ => Nat.zero_le _,
      fun a => by simpa [seqSim.timed] using hA a, fun _ => Nat.zero_le _⟩,
    fun i s e hs => ⟨?_, seqSim.costInv_start mal u malCost c₀ n evalCost toBoolCost s e hs⟩,
    fun i s o hs => ⟨?_, seqSim.costInv_resume mal u malCost c₀ n evalCost toBoolCost s o hs⟩,
    fun i s o hs => ⟨?_, seqSim.costInv_finish mal u malCost c₀ n evalCost toBoolCost s o hs⟩⟩
  · refine (seqSim.start.treeHat.timeBound_timed mal malCost u c₀ n s e evalCost toBoolCost
      hm he hb).trans ?_
    obtain ⟨h1, h2, h3, h4, h5⟩ := hs
    cases e with
    | inp h v => have := h2 h; have := h3 h; dsimp only; omega
    | adv p v => have := h4 p; have := h5 p; dsimp only; omega
    | step p =>
      have := IStmt.stepWithL_timedCost_le mal u malCost evalCost toBoolCost hm he hb true p none
        (hostQ s.1.2.1.1 p) (s.1.2.2.1 p) s.1.1
      have := h5 p
      cases p with
      | host h₀ => have := h3 h₀; dsimp only; omega
      | ideal k => dsimp only; omega
  · refine (seqSim.resume.treeHat.timeBound_timed mal malCost u c₀ n s o hm).trans ?_
    omega
  · refine (seqSim.finish.treeHat.timeBound_timed mal malCost u c₀ n s o hm).trans ?_
    omega

end Graded

end CatCrypt.SecureSynthesis
