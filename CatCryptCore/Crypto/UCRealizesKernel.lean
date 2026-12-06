/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KDFLazyEager
public import CatCryptCore.Crypto.OracleGameUpToBad
public import CatCryptCore.Crypto.UCFeedbackLaws

/-!
# Systems related by a kernel on their states

Two systems whose steps neither touch the heap nor fail are at distance `0` when a kernel from
the states of the first to the states of the second commutes with their steps on an invariant.
This is `Realizes.ofKernel` of `CatCryptCore.Crypto.KDFLazyEager`, which is stated for the
systems of a protocol over two oracle games, at the oracle games of the two systems
(`pureGame`).

## Main results

* `realizes_zero_of_kernel`: systems related by a kernel are at distance `0`.
* `isOutcome_liftPMF_of_mem_support`: a point of the support of a probability mass function is
  a possible outcome of its lift.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.PAKE.CPaceSquare (PureNF pureGame pureGame_realizes)
open scoped ENNReal

/-- A point of the support of `p` is a possible outcome of its lift. -/
theorem isOutcome_liftPMF_of_mem_support {α : Type} {p : PMF α} {a : α} (ha : a ∈ p.support) :
    IsOutcome (liftPMF p) a := by
  refine ⟨Heap.empty, Heap.empty, (PMF.mem_support_iff _ _).1 ?_⟩
  unfold liftPMF
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨a, ha, rfl⟩

/-- **Systems related by a kernel are at distance `0`** (the form of `Realizes.ofKernel` for
systems whose steps neither touch the heap nor fail). `μ t` is the law of the state of `I`
given the state `t` of `R`; a step of `I` from a state drawn from `μ t` has the joint law of
the output of `R` and a draw from the kernel at the next state of `R`, for the states of the
invariant `V`. -/
theorem realizes_zero_of_kernel {τ υ E O : Type} (R : Sys τ E O) (I : Sys υ E O)
    (μ : τ → SPComp υ) (V : τ → Prop)
    (hμ : ∀ t, PureNF (μ t))
    (hR : ∀ t e, PureNF (R.step t e))
    (hI : ∀ u e, PureNF (I.step u e))
    (hinit : μ R.init = SPComp.pure I.init) (hV : V R.init)
    (hstep : ∀ t e, V t → SPComp.bind (μ t) (fun u => I.step u e) =
      SPComp.bind (R.step t e) fun x => SPComp.map (fun u => (u, x.2)) (μ x.1))
    (hinv : ∀ t e, V t → ∀ x, IsOutcome (R.step t e) x → V x.1) :
    Realizes R I (fun _ _ => 0) := by
  have hinitP : (hμ R.init).pmf = PMF.pure I.init := by
    apply liftPMF_injective
    exact ((hμ R.init).eq_liftPMF.symm.trans hinit).trans (liftPMF_pure _)
  have hstepP : ∀ (k : Unit) (t : τ) (e : E), V t →
      ((hμ t).pmf.bind fun u => (pureGame I hI).oracle k u e) =
        ((pureGame R hR).oracle k t e).bind fun x => (hμ x.2).pmf.map fun u => (x.1, u) := by
    intro _ t e ht
    apply liftPMF_injective
    have h := congrArg (SPComp.map Prod.swap) (hstep t e ht)
    simp only [pureGame, ← liftPMF_bind_liftPMF, ← liftPMF_bind_pure, ← PureNF.eq_liftPMF]
    simpa only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind, Prod.swap] using h
  have hinvP : ∀ (k : Unit) (t : τ) (e : E), V t →
      ∀ x ∈ ((pureGame R hR).oracle k t e).support, V x.2 := by
    intro _ t e ht x hx
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    have hy' : IsOutcome (R.step t e) y := by
      rw [(hR t e).eq_liftPMF]
      exact isOutcome_liftPMF_of_mem_support hy
    exact hinv t e ht y hy'
  have h2 := Realizes.ofKernel (OProt.oracle (Q := E) (A := O)) (pureGame R hR) (pureGame I hI)
    id (PMF.map_id _).symm (fun t => (hμ t).pmf) V hinitP hV hstepP hinvP
  intro ζ Z
  have h := (((pureGame_realizes R hR ζ).symm.triangle
    ((h2 ζ).triangle (pureGame_realizes I hI ζ)))) Z
  simpa using h

end CatCrypt.Crypto.UCTransparent
