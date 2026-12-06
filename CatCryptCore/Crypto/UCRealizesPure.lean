/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCIndexedDynamic
public import CatCryptCore.Crypto.UCStandard

/-!
# Realization of a heap-independent system behind a simulator

The steps of a reactive system, of a simulator and of the environment are computations on one
heap. An ideal system that writes the heap gives the simulator and the environment a channel
beside its ports, so its answers on the ports do not bound what it leaks.
`RealizesSimPure R I S b` states that the steps of the ideal system `I` are heap-independent
(`SPComp.IsPure`) and that `R` realizes `I` behind the simulator `S` with bound `b`
(`RealizesSim`); it is defined in `CatCrypt.Crypto.UCStandard`.

## Main results

* `Sys.indexed_isPure`: the indexed copies of a heap-independent system are heap-independent.
* `RealizesSimPure.comp`, `RealizesSimPure.compose_ofMultiHybrid`: composition behind
  simulators; the intermediate system may use the heap.
* `RealizesSimPure.indexed_rounds`: the indexed copies, behind the indexed simulator.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open MultiHybrid
open scoped ENNReal

/-- The indexed copies of a heap-independent system are heap-independent. -/
theorem Sys.indexed_isPure {ι τ E O : Type} [DecidableEq ι] {X : Sys τ E O}
    (hX : ∀ t e, SPComp.IsPure (X.step t e)) (t : ι → τ) (e : ι × E) :
    SPComp.IsPure ((X.indexed (ι := ι)).step t e) := by
  rw [Sys.indexed_step]
  exact SPComp.bind_isPure (hX _ _) fun _ => SPComp.pure_isPure _

namespace RealizesSimPure

variable {τ υ υ' σ E O EM OM EG OG : Type} {V : PubView E O} {U : PubView EM OM}
  {W : PubView EG OG}

/-- **Composition behind simulators** (composition lemma). `RealizesSim.comp` with a
heap-independent ideal system; the intermediate system `J` may use the heap. -/
theorem comp {R : Sys τ E O} {J : Sys υ EM OM} {I : Sys υ' EG OG}
    (S₁ : SimR E O EM OM V U) (S₂ : Simulator EM OM EG OG U W)
    (hJ : S₁.Adm J) (hI : S₁.Adm (S₂.withSub I))
    {b₁ : (ζ : Type) → Env (Strat ζ E O) ζ → ℝ≥0∞}
    {b₂ : (ζ : Type) → Env (Strat ζ EM OM) ζ → ℝ≥0∞}
    (h₁ : RealizesSim R J S₁.toSimulator b₁) (h₂ : RealizesSimPure J I S₂ b₂) :
    RealizesSimPure R I (S₁.toSimulator.comp S₂)
      (fun ζ Z => b₁ ζ Z + b₂ (S₁.Ctx ζ) (S₁.toOpen.reduceEnv Z)) :=
  ⟨h₂.1, RealizesSim.comp S₁ S₂ hJ hI h₁ h₂.2⟩

/-- **Composition behind simulators** (composition lemma). `RealizesSim.compose_ofMultiHybrid`
with a heap-independent ideal system; the intermediate system `J` may use the heap. -/
theorem compose_ofMultiHybrid {R : Sys τ E O} {J : Sys υ EM OM} {I : Sys υ' EG OG}
    (π : MultiHybrid σ E O EM OM) (hπ : π.Opaque V U) (S₂ : Simulator EM OM EG OG U W)
    (idle : EM) (oJ oI : OM) (hJ : MultiHybrid.IdleAt J idle oJ)
    (hI : MultiHybrid.IdleAt (S₂.withSub I) idle oI)
    {b₁ : (ζ : Type) → Env (Strat ζ E O) ζ → ℝ≥0∞}
    {b₂ : (ζ : Type) → Env (Strat ζ EM OM) ζ → ℝ≥0∞}
    (h₁ : RealizesSim R J (Simulator.ofMultiHybrid π hπ) b₁) (h₂ : RealizesSimPure J I S₂ b₂) :
    RealizesSimPure R I ((Simulator.ofMultiHybrid π hπ).comp S₂)
      (fun ζ Z => b₁ ζ Z + b₂ (MultiHybrid.RState σ ζ EM O) (π.reduceEnv idle Z)) :=
  ⟨h₂.1, RealizesSim.compose_ofMultiHybrid π hπ S₂ idle oJ oI hJ hI h₁ h₂.2⟩

/-- **Indexed copies** (composition lemma). `RealizesSim.indexed_rounds` with a
heap-independent ideal system: its indexed copies are heap-independent. -/
theorem indexed_rounds {ι : Type} [DecidableEq ι] [Inhabited ι] {X : Sys τ E O}
    {I : Sys υ EG OG} (S : MultiHybrid σ E O EG OG)
    (hS : S.Opaque V W) (hX : ∀ t e, SPComp.NoFail (X.step t e))
    (hSI : ∀ t e, SPComp.NoFail ((S.withSub I).step t e)) (idle : E) {oX oSI : O}
    (hXi : IdleAt X idle oX) (hSIi : IdleAt (S.withSub I) idle oSI)
    {b : (ζ : Type) → Env (Strat ζ E O) ζ → ℝ≥0∞}
    (h : RealizesSimPure X I (Simulator.ofMultiHybrid S hS) b) :
    RealizesSimPure (X.indexed (ι := ι)) (I.indexed (ι := ι))
      (Simulator.ofMultiHybrid (S.indexed (ι := ι)) hS.indexed)
      (fun ζ Z => ∑ n ∈ Finset.range Z.input.rounds,
        b (RState ((ℕ → σ × υ) × (ℕ → τ)) (RState (List ι) ζ (ℕ × E) O) E O)
          ((indexedCtx (S.withSub I) X (fun i : ℕ => i < n) hSI hX n).reduceEnv idle
            ((MultiHybrid.rank ι E O).reduceEnv (0, idle) Z))) :=
  ⟨Sys.indexed_isPure h.1, RealizesSim.indexed_rounds S hS hX hSI idle hXi hSIi h.2⟩

end RealizesSimPure

end CatCrypt.Crypto.UCTransparent
