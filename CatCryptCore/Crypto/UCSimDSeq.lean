/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCSimDPar
public import CatCryptCore.Crypto.CostDemandMultiD
public import CatCryptCore.Crypto.OTExtension.IKNPWakeShape
public import Mathlib.Data.Nat.Size
import all CatCryptCore.Core.SPTreeTimed
import all CatCryptCore.Core.SPTreeTimedOps

/-!
# The composite of two multi-call simulators of the D class

The composite `MultiHybrid.seq` of two multi-call simulators keeps its two counters of calls in
`ℕ × ℕ`, which is not the value type of a D type. This file proves the hops from the composite
to a member of `MultiHybridSized`: a form `MultiHybrid.seqD` of the composite with counters in
`Fin (S₁.fuel + 1)` and `Fin (S₂.fuel + 1)`, its agreement with `MultiHybrid.seq` along the
decoding of the counters, the realization of its bounded loop by unrolling, and the time and
size constants. The class bounds one step (Unruh 2010, Definition 4, for the machine that is the
simulator); the run-time of the composite follows Canetti 2020 and Hofheinz, Unruh and
Müller-Quade 2013: the simulator is polynomial-time, so the environment that runs it is.

## Main definitions

* `MultiHybrid.runWith`, `MultiHybrid.contU`: the run of `S₁` from a decision and from an answer,
  with the counter of calls of `S₁` a run-time value of `Fin (S₁.fuel + 1)` and the recursion on
  a separate unrolling depth.
* `MultiHybrid.seqD`: the composite on the state `σ₁ × σ₂ × Fin (S₁.fuel + 1) × Fin (S₂.fuel + 1)`.
* `seqStateTy`: the D type of that state.
* `seqStepTime`, `seqStepSize`, `seqTime`, `seqSize`: the constants of one level of the unrolling
  and of the composite.

## Main results

* `MultiHybrid.contU_decode`, `MultiHybrid.seqD_withSub_step`, `MultiHybrid.realizes_seqD_withSub`:
  the D-state composite steps as `MultiHybrid.seq` and has the same view over every subroutine.
* `sizedTimeAdm_finD`, `sizedTimeAdm_runWith`, `sizedTimeAdm_contU_succ`, `sizedTimeAdm_contU`:
  the unrolling of depth `m` is realized at `(m + 1)` times the constants of one level.
* `sizedTimeAdm_seqD_start`, `sizedTimeAdm_seqD_resume`, `sizedTimeAdm_seqD_finish`: the three
  steps of `MultiHybrid.seqD` are realized.
* `MultiHybridSized.seqD`: the composite of two simulators of the class is in the class at
  `(seqTime, seqSize)`.
* `RealizesSimMultiD.seqD`: sequential composition of realizations inside the class.
* `seqClock_cost_le_seqTime`: the cost of the composite demand clock is at most the activation
  bound of the class at `seqTime`; the inequality is strict.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Complexity.D CatCrypt.Crypto.CostDemandDouble CatCrypt.Container
open scoped ENNReal

namespace CatCrypt.Crypto.UCTransparent

noncomputable section

/-! ## 1. The composite on a D state -/

namespace MultiHybrid

variable {σ₁ σ₂ τ ζ E O EM OM EG OG : Type}

/-- The state of the composite with the calls left to `S₁` and to the activation of `S₂` in
finite types. -/
abbrev SeqDState (S₁ : MultiHybrid σ₁ E O EM OM) (S₂ : MultiHybrid σ₂ EM OM EG OG) : Type :=
  σ₁ × σ₂ × Fin (S₁.fuel + 1) × Fin (S₂.fuel + 1)

variable (S₁ : MultiHybrid σ₁ E O EM OM) (S₂ : MultiHybrid σ₂ EM OM EG OG)

/-- The state of `MultiHybrid.seq` that a state of `SeqDState` stands for. -/
def seqDecode (s : S₁.SeqDState S₂) : σ₁ × σ₂ × ℕ × ℕ :=
  (s.1, s.2.1, s.2.2.1.val, s.2.2.2.val)

/-- The end of an activation of the composite from the last answer to `S₁`. -/
def finD (s₁ : σ₁) (s₂ : σ₂) (o' : OM) : SPComp (S₁.SeqDState S₂ × (EG ⊕ O)) :=
  SPComp.bind (S₁.finish s₁ o') fun q => SPComp.pure ((q.1, s₂, 0, 0), .inr q.2)

/-- The run of `S₁` from the decision `d` with `i` calls of `S₁` left after the next one, up to
the first subroutine event of `S₂` or the outer output, over a continuation `k` for the answer of
an activation of `S₂` that makes no call. -/
def runWith
    (k : Fin (S₁.fuel + 1) → σ₁ → σ₂ → OM → SPComp (S₁.SeqDState S₂ × (EG ⊕ O)))
    (i : Fin (S₁.fuel + 1)) (s₁ : σ₁) (s₂ : σ₂) :
    EM ⊕ O → SPComp (S₁.SeqDState S₂ × (EG ⊕ O))
  | .inr o => SPComp.pure ((s₁, s₂, 0, 0), .inr o)
  | .inl g => SPComp.bind (S₂.start s₂ g) fun r =>
      Sum.elim (fun g' => SPComp.pure ((s₁, r.1, i, Fin.last S₂.fuel), .inl g'))
        (k i s₁ r.1) r.2

/-- The run of `S₁` from an answer of an activation of `S₂`, with `i` calls of `S₁` allowed,
unrolled to depth `m`. At depth `0` the answer goes to `finish`. -/
def contU : ℕ → Fin (S₁.fuel + 1) → σ₁ → σ₂ → OM → SPComp (S₁.SeqDState S₂ × (EG ⊕ O))
  | 0, _, s₁, s₂, o' => finD S₁ S₂ s₁ s₂ o'
  | m + 1, i, s₁, s₂, o' =>
    if i = 0 then finD S₁ S₂ s₁ s₂ o'
    else SPComp.bind (S₁.resume s₁ o') fun q => runWith S₁ S₂ (contU m) (i - 1) q.1 s₂ q.2

/-- Unfolding lemma of `runWith` at an outer output. -/
theorem runWith_inr
    (k : Fin (S₁.fuel + 1) → σ₁ → σ₂ → OM → SPComp (S₁.SeqDState S₂ × (EG ⊕ O)))
    (i : Fin (S₁.fuel + 1)) (s₁ : σ₁) (s₂ : σ₂) (o : O) :
    runWith S₁ S₂ k i s₁ s₂ (.inr o) = SPComp.pure ((s₁, s₂, 0, 0), .inr o) := rfl

/-- Unfolding lemma of `runWith` at a call of `S₁`. -/
theorem runWith_inl
    (k : Fin (S₁.fuel + 1) → σ₁ → σ₂ → OM → SPComp (S₁.SeqDState S₂ × (EG ⊕ O)))
    (i : Fin (S₁.fuel + 1)) (s₁ : σ₁) (s₂ : σ₂) (g : EM) :
    runWith S₁ S₂ k i s₁ s₂ (.inl g) = SPComp.bind (S₂.start s₂ g) fun r =>
      Sum.elim (fun g' => SPComp.pure ((s₁, r.1, i, Fin.last S₂.fuel), .inl g'))
        (k i s₁ r.1) r.2 := rfl

/-- Unfolding lemma of `contU` at depth `0`. -/
theorem contU_zero (i : Fin (S₁.fuel + 1)) (s₁ : σ₁) (s₂ : σ₂) (o' : OM) :
    contU S₁ S₂ 0 i s₁ s₂ o' = finD S₁ S₂ s₁ s₂ o' := rfl

/-- Unfolding lemma of `contU` at a successor depth. -/
theorem contU_succ (m : ℕ) (i : Fin (S₁.fuel + 1)) (s₁ : σ₁) (s₂ : σ₂) (o' : OM) :
    contU S₁ S₂ (m + 1) i s₁ s₂ o' =
      if i = 0 then finD S₁ S₂ s₁ s₂ o'
      else SPComp.bind (S₁.resume s₁ o') fun q =>
        runWith S₁ S₂ (contU S₁ S₂ m) (i - 1) q.1 s₂ q.2 := rfl

/-- `finD` never fails. -/
theorem finD_noFail (s₁ : σ₁) (s₂ : σ₂) (o' : OM) : SPComp.NoFail (finD S₁ S₂ s₁ s₂ o') :=
  Assumptions.SPComp.bind_noFail (S₁.finish_noFail _ _) fun _ => SPComp.pure_noFail _

/-- `runWith` over a continuation that never fails never fails. -/
theorem runWith_noFail
    (k : Fin (S₁.fuel + 1) → σ₁ → σ₂ → OM → SPComp (S₁.SeqDState S₂ × (EG ⊕ O)))
    (hk : ∀ i s₁ s₂ o', SPComp.NoFail (k i s₁ s₂ o')) (i : Fin (S₁.fuel + 1)) (s₁ : σ₁)
    (s₂ : σ₂) (d : EM ⊕ O) : SPComp.NoFail (runWith S₁ S₂ k i s₁ s₂ d) := by
  rcases d with g | o
  · rw [runWith_inl]
    refine Assumptions.SPComp.bind_noFail (S₂.start_noFail _ _) fun r => ?_
    rcases r with ⟨s, g' | o'⟩ <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
    · exact SPComp.pure_noFail _
    · exact hk _ _ _ _
  · rw [runWith_inr]
    exact SPComp.pure_noFail _

/-- `contU` never fails. -/
theorem contU_noFail : ∀ (m : ℕ) (i : Fin (S₁.fuel + 1)) (s₁ : σ₁) (s₂ : σ₂) (o' : OM),
    SPComp.NoFail (contU S₁ S₂ m i s₁ s₂ o') := by
  intro m
  induction m with
  | zero =>
    intro i s₁ s₂ o'
    rw [contU_zero]
    exact finD_noFail S₁ S₂ _ _ _
  | succ m ih =>
    intro i s₁ s₂ o'
    rw [contU_succ]
    split_ifs
    · exact finD_noFail S₁ S₂ _ _ _
    · exact Assumptions.SPComp.bind_noFail (S₁.resume_noFail _ _) fun _ =>
        runWith_noFail S₁ S₂ (contU S₁ S₂ m) ih (i - 1) _ s₂ _

/-- **The composite of two multi-call hybrids on a D state.** The steps of `MultiHybrid.seq`
with the calls left to `S₁` and to the activation of `S₂` in `Fin (S₁.fuel + 1)` and
`Fin (S₂.fuel + 1)`, and the run of `S₁` unrolled to depth `S₁.fuel`. -/
def seqD : MultiHybrid (S₁.SeqDState S₂) E O EG OG where
  init := (S₁.init, S₂.init, 0, 0)
  fuel := (S₁.fuel + 1) * (S₂.fuel + 1) - 1
  start s e := SPComp.bind (S₁.start s.1 e) fun r =>
    runWith S₁ S₂ (contU S₁ S₂ S₁.fuel) (Fin.last S₁.fuel) r.1 s.2.1 r.2
  resume s o :=
    if s.2.2.2 = 0 then
      SPComp.bind (S₂.finish s.2.1 o) fun r => contU S₁ S₂ S₁.fuel s.2.2.1 s.1 r.1 r.2
    else SPComp.bind (S₂.resume s.2.1 o) fun r =>
      Sum.elim (fun g' => SPComp.pure ((s.1, r.1, s.2.2.1, s.2.2.2 - 1), .inl g'))
        (contU S₁ S₂ S₁.fuel s.2.2.1 s.1 r.1) r.2
  finish s o := SPComp.bind (S₂.finish s.2.1 o) fun r =>
    SPComp.bind (S₁.finish s.1 r.2) fun q => SPComp.pure ((q.1, r.1, 0, 0), q.2)
  start_noFail _ _ := Assumptions.SPComp.bind_noFail (S₁.start_noFail _ _) fun _ =>
    runWith_noFail S₁ S₂ _ (contU_noFail S₁ S₂ _) _ _ _ _
  resume_noFail s o := by
    split_ifs
    · exact Assumptions.SPComp.bind_noFail (S₂.finish_noFail _ _) fun _ =>
        contU_noFail S₁ S₂ _ _ _ _ _
    · refine Assumptions.SPComp.bind_noFail (S₂.resume_noFail _ _) fun r => ?_
      rcases r with ⟨s', g' | o'⟩ <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
      · exact SPComp.pure_noFail _
      · exact contU_noFail S₁ S₂ _ _ _ _ _
  finish_noFail _ _ := Assumptions.SPComp.bind_noFail (S₂.finish_noFail _ _) fun _ =>
    Assumptions.SPComp.bind_noFail (S₁.finish_noFail _ _) fun _ => SPComp.pure_noFail _

/-- Unfolding lemma of `seqD`: `start`. -/
theorem seqD_start (s : S₁.SeqDState S₂) (e : E) :
    (S₁.seqD S₂).start s e = SPComp.bind (S₁.start s.1 e) fun r =>
      runWith S₁ S₂ (contU S₁ S₂ S₁.fuel) (Fin.last S₁.fuel) r.1 s.2.1 r.2 := rfl

/-- Unfolding lemma of `seqD`: `resume`. -/
theorem seqD_resume (s : S₁.SeqDState S₂) (o : OG) :
    (S₁.seqD S₂).resume s o =
      if s.2.2.2 = 0 then
        SPComp.bind (S₂.finish s.2.1 o) fun r => contU S₁ S₂ S₁.fuel s.2.2.1 s.1 r.1 r.2
      else SPComp.bind (S₂.resume s.2.1 o) fun r =>
        Sum.elim (fun g' => SPComp.pure ((s.1, r.1, s.2.2.1, s.2.2.2 - 1), .inl g'))
          (contU S₁ S₂ S₁.fuel s.2.2.1 s.1 r.1) r.2 := rfl

/-! ### Agreement with `MultiHybrid.seq`

Each hop is an equation of computations along `seqDecode`; no reasoning about supports is
needed, since the counters that `seqD` stores are the values that `seq` stores. Library:
`seqRun_inl`, `seqCont`, `seq_resume_zero`, `seq_resume_succ`, `seq_finish`, `seq_start`
(core `UCStandard`), `withSub_hybMap` (core `OTExtension/IKNPWakeShape`),
`realizes_zero_of_stepMap`. -/

/-- **Hop 1a.** The run from a decision decodes to `seqRun` when its continuation decodes to
`seqCont` at the same counter. -/
theorem runWith_decode_of
    (k : Fin (S₁.fuel + 1) → σ₁ → σ₂ → OM → SPComp (S₁.SeqDState S₂ × (EG ⊕ O)))
    (i : Fin (S₁.fuel + 1)) (s₁ : σ₁)
    (hk : ∀ (s : σ₂) (o' : OM), SPComp.map (fun p => (seqDecode S₁ S₂ p.1, p.2)) (k i s₁ s o') =
      seqCont S₁ S₂ i.val s₁ s o') (s₂ : σ₂) (d : EM ⊕ O) :
    SPComp.map (fun p => (seqDecode S₁ S₂ p.1, p.2)) (runWith S₁ S₂ k i s₁ s₂ d) =
      seqRun S₁ S₂ i.val s₁ s₂ d := by
  rcases d with g | o
  · rw [seqRun_inl]
    simp only [runWith, SPComp.map, SPComp.bind_assoc]
    congr 1; funext r
    rcases r with ⟨s, g' | o'⟩
    · simp [seqDecode, SPComp.pure_bind]
    · exact hk s o'
  · rw [seqRun_inr]
    simp [runWith, seqDecode, SPComp.map, SPComp.pure_bind]

/-- **Hop 1b.** The unrolled run from an answer decodes to `seqCont` when the depth covers the
counter. Induction on `m`; the successor case uses `runWith_decode_of` at the induction
hypothesis and the value of a predecessor in `Fin`. -/
theorem contU_decode : ∀ (m : ℕ) (i : Fin (S₁.fuel + 1)), i.val ≤ m → ∀ (s₁ : σ₁) (s₂ : σ₂)
    (o' : OM),
    SPComp.map (fun p => (seqDecode S₁ S₂ p.1, p.2)) (contU S₁ S₂ m i s₁ s₂ o') =
      seqCont S₁ S₂ i.val s₁ s₂ o' := by
  intro m
  induction m with
  | zero =>
    intro i hi s₁ s₂ o'
    rw [show i.val = 0 by omega]
    simp [contU, finD, seqCont, seqDecode, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
  | succ m ih =>
    intro i hi s₁ s₂ o'
    rw [contU_succ]
    split_ifs with h0
    · subst h0
      simp [finD, seqCont, seqDecode, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    · have hne : i.val ≠ 0 := fun h => h0 (Fin.ext h)
      have hv : (i - 1).val = i.val - 1 := by simp [Fin.coe_sub_one, h0]
      obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩
      rw [hk]
      simp only [seqCont, SPComp.map, SPComp.bind_assoc]
      congr 1; funext q
      have h := runWith_decode_of S₁ S₂ (contU S₁ S₂ m) (i - 1) q.1
        (fun s o' => ih (i - 1) (by omega) q.1 s o') s₂ q.2
      rw [hv, hk, Nat.add_sub_cancel] at h
      simpa only [SPComp.map] using h

/-- The run from a decision over the unrolling decodes to `seqRun`. -/
theorem runWith_decode (m : ℕ) (i : Fin (S₁.fuel + 1)) (hi : i.val ≤ m) (s₁ : σ₁) (s₂ : σ₂)
    (d : EM ⊕ O) :
    SPComp.map (fun p => (seqDecode S₁ S₂ p.1, p.2))
        (runWith S₁ S₂ (contU S₁ S₂ m) i s₁ s₂ d) =
      seqRun S₁ S₂ i.val s₁ s₂ d :=
  runWith_decode_of S₁ S₂ _ i s₁ (fun s o' => contU_decode S₁ S₂ m i hi s₁ s o') s₂ d

/-- **Hop 1c.** `start` commutes with the decoding. -/
theorem seqD_start_decode (s : S₁.SeqDState S₂) (e : E) :
    SPComp.map (fun r => (seqDecode S₁ S₂ r.1, r.2)) ((S₁.seqD S₂).start s e) =
      (S₁.seq S₂).start (seqDecode S₁ S₂ s) e := by
  rw [seq_start]
  simp only [seqD, SPComp.map, SPComp.bind_assoc]
  congr 1; funext r
  exact runWith_decode S₁ S₂ S₁.fuel (Fin.last S₁.fuel) (le_of_eq (Fin.val_last _)) _ _ _

/-- **Hop 1d.** `resume` commutes with the decoding: the test of the counter in
`Fin (S₂.fuel + 1)` is the case analysis of `seq` on the counter in `ℕ`
(`seq_resume_zero`, `seq_resume_succ`, and the value of a predecessor in `Fin` as in
`robsD_decode`). -/
theorem seqD_resume_decode (s : S₁.SeqDState S₂) (o : OG) :
    SPComp.map (fun r => (seqDecode S₁ S₂ r.1, r.2)) ((S₁.seqD S₂).resume s o) =
      (S₁.seq S₂).resume (seqDecode S₁ S₂ s) o := by
  obtain ⟨s₁, s₂, i, j⟩ := s
  have hi : i.val ≤ S₁.fuel := Nat.lt_succ_iff.mp i.isLt
  by_cases hj : j = 0
  · subst hj
    change SPComp.map _ (SPComp.bind (S₂.finish s₂ o) fun r =>
        contU S₁ S₂ S₁.fuel i s₁ r.1 r.2) =
      SPComp.bind (S₂.finish s₂ o) fun r => seqCont S₁ S₂ i.val s₁ r.1 r.2
    simp only [SPComp.map, SPComp.bind_assoc]
    refine congrArg (SPComp.bind _) (funext fun r => ?_)
    simpa only [SPComp.map] using contU_decode S₁ S₂ S₁.fuel i hi s₁ r.1 r.2
  · have hv : (j - 1).val = j.val - 1 := by simp [Fin.coe_sub_one, hj]
    have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
    obtain ⟨k, hk⟩ : ∃ k, j.val = k + 1 := ⟨j.val - 1, by omega⟩
    simp only [seqD, hj, ↓reduceIte, seqDecode]
    rw [hk, seq_resume_succ]
    simp only [SPComp.map, SPComp.bind_assoc]
    congr 1; funext r
    rcases r with ⟨s', g' | o'⟩
    · simp [SPComp.pure_bind, hv, hk]
    · simp only [Sum.elim_inr]
      simpa only [SPComp.map, seqDecode] using contU_decode S₁ S₂ S₁.fuel i hi s₁ s' o'

/-- **Hop 1e.** `finish` commutes with the decoding. -/
theorem seqD_finish_decode (s : S₁.SeqDState S₂) (o : OG) :
    SPComp.map (fun r => (seqDecode S₁ S₂ r.1, r.2)) ((S₁.seqD S₂).finish s o) =
      (S₁.seq S₂).finish (seqDecode S₁ S₂ s) o := by
  simp [seqD, seq_finish, seqDecode, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]

/-- **Hop 1f.** A step of the D-state composite over `X` decodes to a step of
`MultiHybrid.seq` over `X`. -/
theorem seqD_withSub_step (X : Sys τ EG OG) (t : S₁.SeqDState S₂ × τ) (e : E) :
    SPComp.map (fun p => ((seqDecode S₁ S₂ p.1.1, p.1.2), p.2))
        (((S₁.seqD S₂).withSub X).step t e) =
      ((S₁.seq S₂).withSub X).step (seqDecode S₁ S₂ t.1, t.2) e :=
  withSub_hybMap (S₁.seqD S₂) (S₁.seq S₂) (seqDecode S₁ S₂) rfl (seqD_start_decode S₁ S₂)
    (seqD_resume_decode S₁ S₂) (seqD_finish_decode S₁ S₂) X t e

/-- **Hop 1g.** The D-state composite over `X` and `MultiHybrid.seq` over `X` realize each
other at distance `0`. -/
theorem realizes_seqD_withSub (X : Sys τ EG OG) :
    Realizes ((S₁.seqD S₂).withSub X) ((S₁.seq S₂).withSub X) (fun _ _ => 0) :=
  realizes_zero_of_stepMap _ _ (fun t => (seqDecode S₁ S₂ t.1, t.2)) rfl
    (seqD_withSub_step S₁ S₂ X)

/-- The D-state composite makes the product of the numbers of calls. -/
theorem calls_seqD : (S₁.seqD S₂).calls = S₁.calls * S₂.calls :=
  calls_seq S₁ S₂

end MultiHybrid

/-! ## 2. The constants -/

/-- The time of one level of the unrolling: a `resume` of `S₁`, a `start` of `S₂`, the test
of the counter and the plumbing. -/
def seqStepTime (a₁ a₂ f₁ : ℕ) : ℕ := a₁ + a₂ + 2 * Nat.size (f₁ + 1) + 200

/-- The size of one level of the unrolling: the terms of `finish` and `resume` of `S₁`, one in
each branch of the test of the counter, and the term of `start` of `S₂`. -/
def seqStepSize (sa₁ sa₂ f₁ f₂ : ℕ) : ℕ :=
  2 * sa₁ + sa₂ + 16 * Nat.size f₁ + 16 * Nat.size f₂ + 3000

/-- The time of a step of the composite: `f₁ + 2` levels, the test of the counter of `S₂`, and
the number of calls, which the class bounds by the time. -/
def seqTime (a₁ a₂ f₁ f₂ : ℕ) : ℕ :=
  (f₁ + 2) * seqStepTime a₁ a₂ f₁ + 2 * Nat.size (f₂ + 1) + 200 + (f₁ + 1) * (f₂ + 1)

/-- The size of the composite: the unrolling occurs in both branches of `resume`. -/
def seqSize (sa₁ sa₂ f₁ f₂ : ℕ) : ℕ := 2 * (f₁ + 2) * seqStepSize sa₁ sa₂ f₁ f₂

/-- The time of the composite is polynomial in the times of the two simulators, whose numbers
of calls the class bounds by their times. -/
theorem seqTime_le {a₁ a₂ f₁ f₂ : ℕ} (h₁ : f₁ ≤ a₁) (h₂ : f₂ ≤ a₂) :
    seqTime a₁ a₂ f₁ f₂ ≤
      (a₁ + 2) * (a₁ + a₂ + 2 * Nat.size (a₁ + 1) + 200) + 2 * Nat.size (a₂ + 1) + 200 +
        (a₁ + 1) * (a₂ + 1) := by
  have s₁ : Nat.size (f₁ + 1) ≤ Nat.size (a₁ + 1) := Nat.size_le_size (by omega)
  have s₂ : Nat.size (f₂ + 1) ≤ Nat.size (a₂ + 1) := Nat.size_le_size (by omega)
  unfold seqTime seqStepTime
  gcongr

/-! ## 3. The unrolling is realized -/

section Sized

variable {Or : CTree.Oracle} {σ₁ σ₂ e o eM oM eG oG : Ty}

/-- The D type of `MultiHybrid.SeqDState`. -/
abbrev seqStateTy (σ₁ σ₂ : Ty) (n₁ n₂ : ℕ) : Ty :=
  .prod σ₁ (.prod σ₂ (.prod (.fin n₁) (.fin n₂)))

/-- The D type of a state of the composite with a decision. -/
abbrev seqOutTy (σ₁ σ₂ eG o : Ty) (n₁ n₂ : ℕ) : Ty :=
  .prod (seqStateTy σ₁ σ₂ n₁ n₂) (.sum eG o)

/-- The D type of the argument of `MultiHybrid.contU`. -/
abbrev contInTy (σ₁ σ₂ oM : Ty) (n₁ : ℕ) : Ty :=
  .prod (.fin n₁) (.prod σ₁ (.prod σ₂ oM))

/-- The D type of the argument of `MultiHybrid.runWith`. -/
abbrev runInTy (σ₁ σ₂ eM o : Ty) (n₁ : ℕ) : Ty :=
  .prod (.fin n₁) (.prod σ₁ (.prod σ₂ (.sum eM o)))

variable (S₁ : MultiHybrid (Val σ₁) (Val e) (Val o) (Val eM) (Val oM))
  (S₂ : MultiHybrid (Val σ₂) (Val eM) (Val oM) (Val eG) (Val oG))

/-- **Hop 2a, depth zero.** The end of an activation is realized at an additive constant over
`finish` of `S₁`; the two counters are literals. -/
theorem sizedTimeAdm_finD {a₁ sa₁ : ℕ}
    (hfin : SizedTimeAdm (a := .prod σ₁ oM) (b := .prod σ₁ o) Or a₁ sa₁
      fun p => S₁.finish p.1 p.2) (hσ₂ : σ₂.FO) (hg : eG.FO) :
    SizedTimeAdm (a := contInTy σ₁ σ₂ oM S₁.fuel) (b := seqOutTy σ₁ σ₂ eG o S₁.fuel S₂.fuel) Or
      (a₁ + 20) (sa₁ + 200 + 4 * Nat.size S₁.fuel + 4 * Nat.size S₂.fuel)
      fun x => MultiHybrid.finD S₁ S₂ x.2.1 x.2.2.1 x.2.2.2 := by
  have hσ₁ : σ₁.FO := hfin.1.1
  have hm : oM.FO := hfin.1.2
  have ho : o.FO := hfin.2.1.2
  have r0 := sizedTimeAdm_ofBody (O := Or) (a := contInTy σ₁ σ₂ oM S₁.fuel)
    (b := .prod (.prod σ₁ oM) σ₂) ⟨trivial, hσ₁, hσ₂, hm⟩ ⟨⟨hσ₁, hm⟩, hσ₂⟩
    (.pair (.pair (.fst (.snd (.var .here))) (.snd (.snd (.snd (.var .here)))))
      (.fst (.snd (.snd (.var .here))))) 0
    (fun _ => le_of_eq rfl) (fun x => SPComp.pure ((x.2.1, x.2.2.2), x.2.2.1)) (fun _ => rfl)
  have r1 := sizedTimeAdm_first (c := σ₂) hfin hσ₂
  have r2 := sizedTimeAdm_ofBody (O := Or) (a := .prod (.prod σ₁ o) σ₂)
    (b := seqOutTy σ₁ σ₂ eG o S₁.fuel S₂.fuel) ⟨⟨hσ₁, ho⟩, hσ₂⟩
    ⟨⟨hσ₁, hσ₂, trivial, trivial⟩, hg, ho⟩
    (.pair (.pair (.fst (.fst (.var .here))) (.pair (.snd (.var .here))
      (.pair (.lit (.fin S₁.fuel) (0 : Fin (S₁.fuel + 1)))
        (.lit (.fin S₂.fuel) (0 : Fin (S₂.fuel + 1))))))
      (.inr (.snd (.fst (.var .here))))) 0
    (fun _ => le_of_eq rfl)
    (fun x => SPComp.pure (((x.1.1, x.2, (0 : Fin (S₁.fuel + 1)), (0 : Fin (S₂.fuel + 1))),
      Sum.inr x.1.2) :
      Val (seqOutTy σ₁ σ₂ eG o S₁.fuel S₂.fuel)))
    (fun _ => rfl)
  have h := (sizedTimeAdm_bind (sizedTimeAdm_bind r0 r1) r2).mono (m := a₁ + 20)
    (s' := sa₁ + 200 + 4 * Nat.size S₁.fuel + 4 * Nat.size S₂.fuel) (by omega)
    (by simp only [Tm.size, FTy.bits]; omega)
  refine cast (congrArg _ (funext fun x => ?_)) h
  simp only [bind, Val, MultiHybrid.finD, SPComp.bind_assoc, SPComp.pure_bind]
  rfl

/-- **Hop 2b.** The run from a decision is realized at an additive constant over `start` of
`S₂` and the continuation. Library: `sizedTimeAdm_branch` on the decision and on the decision
of `S₂`, `sizedTimeAdm_first`, `sizedTimeAdm_ofBody`, as in `sizedTimeAdm_rnextD`. -/
theorem sizedTimeAdm_runWith {T S a₂ sa₂ : ℕ}
    {k : Fin (S₁.fuel + 1) → Val σ₁ → Val σ₂ → Val oM →
      SPComp (S₁.SeqDState S₂ × (Val eG ⊕ Val o))}
    (hk : SizedTimeAdm (a := contInTy σ₁ σ₂ oM S₁.fuel)
      (b := seqOutTy σ₁ σ₂ eG o S₁.fuel S₂.fuel) Or T S fun x => k x.1 x.2.1 x.2.2.1 x.2.2.2)
    (hst : SizedTimeAdm (a := .prod σ₂ eM) (b := .prod σ₂ (.sum eG oM)) Or a₂ sa₂
      fun p => S₂.start p.1 p.2) :
    SizedTimeAdm (a := runInTy σ₁ σ₂ eM o S₁.fuel) (b := seqOutTy σ₁ σ₂ eG o S₁.fuel S₂.fuel) Or
      (a₂ + T + 60) (sa₂ + S + 1000 + 4 * Nat.size S₁.fuel + 4 * Nat.size S₂.fuel)
      fun x => MultiHybrid.runWith S₁ S₂ k x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hσ₁ : σ₁.FO := hk.1.2.1
  have hσ₂ : σ₂.FO := hk.1.2.2.1
  have hm : oM.FO := hk.1.2.2.2
  have hg : eG.FO := hk.2.1.2.1
  have ho : o.FO := hk.2.1.2.2
  have he : eM.FO := hst.1.2
  have hOut : (seqOutTy σ₁ σ₂ eG o S₁.fuel S₂.fuel).FO := hk.2.1
  have c1 := sizedTimeAdm_ofBody (O := Or) (a := runInTy σ₁ σ₂ eM o S₁.fuel)
    (b := .sum (.prod (.prod σ₂ eM) (.prod (.fin S₁.fuel) σ₁)) (.prod σ₁ (.prod σ₂ o)))
    ⟨trivial, hσ₁, hσ₂, he, ho⟩ ⟨⟨⟨hσ₂, he⟩, trivial, hσ₁⟩, hσ₁, hσ₂, ho⟩
    (.case (.snd (.snd (.snd (.var .here))))
      (.inl (.pair (.pair (.fst (.snd (.snd (.var (.there .here))))) (.var .here))
        (.pair (.fst (.var (.there .here))) (.fst (.snd (.var (.there .here)))))))
      (.inr (.pair (.fst (.snd (.var (.there .here))))
        (.pair (.fst (.snd (.snd (.var (.there .here))))) (.var .here))))) 1
    (fun v => by rcases v with ⟨_, _, _, _ | _⟩ <;> exact le_of_eq rfl)
    (fun x => SPComp.pure (Sum.elim (fun g => Sum.inl ((x.2.2.1, g), (x.1, x.2.1)))
      (fun o' => Sum.inr (x.2.1, x.2.2.1, o')) x.2.2.2))
    (fun x => by rcases x with ⟨_, _, _, _ | _⟩ <;> rfl)
  have f1 := sizedTimeAdm_first (c := .prod (.fin S₁.fuel) σ₁) hst ⟨trivial, hσ₁⟩
  have c2 := sizedTimeAdm_ofBody (O := Or)
    (a := .prod (.prod σ₂ (.sum eG oM)) (.prod (.fin S₁.fuel) σ₁))
    (b := .sum (seqOutTy σ₁ σ₂ eG o S₁.fuel S₂.fuel) (contInTy σ₁ σ₂ oM S₁.fuel))
    ⟨⟨hσ₂, hg, hm⟩, trivial, hσ₁⟩ ⟨hOut, trivial, hσ₁, hσ₂, hm⟩
    (.case (.snd (.fst (.var .here)))
      (.inl (.pair (.pair (.snd (.snd (.var (.there .here))))
          (.pair (.fst (.fst (.var (.there .here))))
            (.pair (.fst (.snd (.var (.there .here))))
              (.lit (.fin S₂.fuel) (Fin.last S₂.fuel)))))
        (.inl (.var .here))))
      (.inr (.pair (.fst (.snd (.var (.there .here))))
        (.pair (.snd (.snd (.var (.there .here))))
          (.pair (.fst (.fst (.var (.there .here)))) (.var .here)))))) 1
    (fun v => by rcases v with ⟨⟨_, _ | _⟩, _, _⟩ <;> exact le_of_eq rfl)
    (fun x => SPComp.pure (Sum.elim
      (fun g' => Sum.inl (((x.2.2, x.1.1, x.2.1, Fin.last S₂.fuel), Sum.inl g') :
        Val (seqOutTy σ₁ σ₂ eG o S₁.fuel S₂.fuel)))
      (fun o' => Sum.inr ((x.2.1, x.2.2, x.1.1, o') : Val (contInTy σ₁ σ₂ oM S₁.fuel)))
      x.1.2))
    (fun x => by rcases x with ⟨⟨_, _ | _⟩, _, _⟩ <;> rfl)
  have b2 := sizedTimeAdm_branch c2 (sizedTimeAdm_pure Or hOut) hk
  have r1 := sizedTimeAdm_ofBody (O := Or) (a := .prod σ₁ (.prod σ₂ o))
    (b := seqOutTy σ₁ σ₂ eG o S₁.fuel S₂.fuel) ⟨hσ₁, hσ₂, ho⟩ hOut
    (.pair (.pair (.fst (.var .here)) (.pair (.fst (.snd (.var .here)))
      (.pair (.lit (.fin S₁.fuel) (0 : Fin (S₁.fuel + 1)))
        (.lit (.fin S₂.fuel) (0 : Fin (S₂.fuel + 1))))))
      (.inr (.snd (.snd (.var .here))))) 0
    (fun _ => le_of_eq rfl)
    (fun x => SPComp.pure (((x.1, x.2.1, (0 : Fin (S₁.fuel + 1)), (0 : Fin (S₂.fuel + 1))),
      Sum.inr x.2.2) : Val (seqOutTy σ₁ σ₂ eG o S₁.fuel S₂.fuel)))
    (fun _ => rfl)
  have h := (sizedTimeAdm_branch c1 (sizedTimeAdm_bind f1 b2) r1).mono (m := a₂ + T + 60)
    (s' := sa₂ + S + 1000 + 4 * Nat.size S₁.fuel + 4 * Nat.size S₂.fuel) (by omega)
    (by simp only [Tm.size, FTy.bits]; omega)
  refine cast (congrArg _ (funext fun x => ?_)) h
  clear h b2 r1 c1 c2 f1
  rcases x with ⟨i, s₁, s₂, g | o'⟩
  · simp only [bind, Val, Sum.elim_inl, SPComp.bind_assoc, SPComp.pure_bind]
    refine Eq.trans ?_ (MultiHybrid.runWith_inl S₁ S₂ k i s₁ s₂ g).symm
    refine congrArg (SPComp.bind _) (funext fun r => ?_)
    rcases r with ⟨s', g' | o''⟩
    · rfl
    · rfl
  · simp only [bind, Val, Sum.elim_inr]
    exact (MultiHybrid.runWith_inr S₁ S₂ k i s₁ s₂ o').symm

/-- **Hop 2c.** One level of the unrolling: the test of the counter (`sizedTimeAdm_finZeroTest`),
then `finD` or `resume` of `S₁` and the run at the previous depth
(`sizedTimeAdm_branch`, as in `sizedTimeAdm_robsD`). -/
theorem sizedTimeAdm_contU_succ {T S a₁ sa₁ a₂ sa₂ : ℕ} (m : ℕ)
    (hk : SizedTimeAdm (a := contInTy σ₁ σ₂ oM S₁.fuel)
      (b := seqOutTy σ₁ σ₂ eG o S₁.fuel S₂.fuel) Or T S
      fun x => MultiHybrid.contU S₁ S₂ m x.1 x.2.1 x.2.2.1 x.2.2.2)
    (hres : SizedTimeAdm (a := .prod σ₁ oM) (b := .prod σ₁ (.sum eM o)) Or a₁ sa₁
      fun p => S₁.resume p.1 p.2)
    (hfin : SizedTimeAdm (a := .prod σ₁ oM) (b := .prod σ₁ o) Or a₁ sa₁
      fun p => S₁.finish p.1 p.2)
    (hst : SizedTimeAdm (a := .prod σ₂ eM) (b := .prod σ₂ (.sum eG oM)) Or a₂ sa₂
      fun p => S₂.start p.1 p.2) :
    SizedTimeAdm (a := contInTy σ₁ σ₂ oM S₁.fuel) (b := seqOutTy σ₁ σ₂ eG o S₁.fuel S₂.fuel) Or
      (T + seqStepTime a₁ a₂ S₁.fuel) (S + seqStepSize sa₁ sa₂ S₁.fuel S₂.fuel)
      fun x => MultiHybrid.contU S₁ S₂ (m + 1) x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hσ₁ : σ₁.FO := hres.1.1
  have hm : oM.FO := hres.1.2
  have he : eM.FO := hres.2.1.2.1
  have ho : o.FO := hres.2.1.2.2
  have hσ₂ : σ₂.FO := hst.1.1
  have hg : eG.FO := hst.2.1.2.1
  have r0 := sizedTimeAdm_ofBody (O := Or) (a := contInTy σ₁ σ₂ oM S₁.fuel)
    (b := .prod (.prod σ₁ (.prod σ₂ oM)) (.fin S₁.fuel)) ⟨trivial, hσ₁, hσ₂, hm⟩
    ⟨⟨hσ₁, hσ₂, hm⟩, trivial⟩
    (.pair (.pair (.fst (.snd (.var .here))) (.snd (.snd (.var .here)))) (.fst (.var .here))) 0
    (fun _ => le_of_eq rfl) (fun x => SPComp.pure ((x.2.1, x.2.2), x.1)) (fun _ => rfl)
  have l0 := sizedTimeAdm_ofBody (O := Or) (a := .prod σ₁ (.prod σ₂ oM))
    (b := contInTy σ₁ σ₂ oM S₁.fuel) ⟨hσ₁, hσ₂, hm⟩ ⟨trivial, hσ₁, hσ₂, hm⟩
    (.pair (.lit (.fin S₁.fuel) (0 : Fin (S₁.fuel + 1))) (.var .here)) 0
    (fun _ => le_of_eq rfl)
    (fun x => SPComp.pure (((0 : Fin (S₁.fuel + 1)), x) : Val (contInTy σ₁ σ₂ oM S₁.fuel)))
    (fun _ => rfl)
  have left := sizedTimeAdm_bind l0 (sizedTimeAdm_finD S₁ S₂ hfin hσ₂ hg)
  have q0 := sizedTimeAdm_ofBody (O := Or) (a := .prod (.prod σ₁ (.prod σ₂ oM)) (.fin S₁.fuel))
    (b := .prod (.prod σ₁ oM) (.prod (.fin S₁.fuel) σ₂)) ⟨⟨hσ₁, hσ₂, hm⟩, trivial⟩
    ⟨⟨hσ₁, hm⟩, trivial, hσ₂⟩
    (.pair (.pair (.fst (.fst (.var .here))) (.snd (.snd (.fst (.var .here)))))
      (.pair (.snd (.var .here)) (.fst (.snd (.fst (.var .here)))))) 0
    (fun _ => le_of_eq rfl) (fun x => SPComp.pure ((x.1.1, x.1.2.2), (x.2, x.1.2.1)))
    (fun _ => rfl)
  have q1 := sizedTimeAdm_first (c := .prod (.fin S₁.fuel) σ₂) hres ⟨trivial, hσ₂⟩
  have q2 := sizedTimeAdm_ofBody (O := Or)
    (a := .prod (.prod σ₁ (.sum eM o)) (.prod (.fin S₁.fuel) σ₂))
    (b := runInTy σ₁ σ₂ eM o S₁.fuel) ⟨⟨hσ₁, he, ho⟩, trivial, hσ₂⟩ ⟨trivial, hσ₁, hσ₂, he, ho⟩
    (.pair (.fst (.snd (.var .here))) (.pair (.fst (.fst (.var .here)))
      (.pair (.snd (.snd (.var .here))) (.snd (.fst (.var .here)))))) 0
    (fun _ => le_of_eq rfl) (fun x => SPComp.pure (x.2.1, x.1.1, x.2.2, x.1.2)) (fun _ => rfl)
  have q3 := sizedTimeAdm_runWith S₁ S₂ (k := MultiHybrid.contU S₁ S₂ m) hk hst
  have right := sizedTimeAdm_bind (sizedTimeAdm_bind (sizedTimeAdm_bind q0 q1) q2) q3
  have br := sizedTimeAdm_branch
    (sizedTimeAdm_finZeroTest (O := Or) (x := .prod σ₁ (.prod σ₂ oM)) ⟨hσ₁, hσ₂, hm⟩ S₁.fuel)
    left right
  have h := (sizedTimeAdm_bind r0 br).mono (m := T + seqStepTime a₁ a₂ S₁.fuel)
    (s' := S + seqStepSize sa₁ sa₂ S₁.fuel S₂.fuel) (by unfold seqStepTime; omega)
    (by unfold seqStepSize; simp only [Tm.size, FTy.bits]; omega)
  refine cast (congrArg _ (funext fun x => ?_)) h
  clear h br right left r0 l0 q0 q1 q2 q3
  rcases x with ⟨(i : Fin (S₁.fuel + 1)), s₁, s₂, o'⟩
  refine Eq.trans ?_ (MultiHybrid.contU_succ S₁ S₂ m i s₁ s₂ o').symm
  simp only [bind, Val, SPComp.pure_bind, finZeroTest]
  split_ifs with h0
  · dsimp only [Sum.elim]
    exact SPComp.pure_bind _ _
  · dsimp only [Sum.elim]
    simp only [SPComp.bind_assoc, SPComp.pure_bind]
    exact (SPComp.bind_assoc _ _ _).trans (congrArg _ (funext fun _ => SPComp.pure_bind _ _))

/-- **Hop 2d.** The unrolling of depth `m` is realized at `m + 1` times the constants of one
level: time and size are linear in the depth. No iteration combinator is used; the term is the
`m`-fold nesting of the term of one level. -/
theorem sizedTimeAdm_contU {a₁ sa₁ a₂ sa₂ : ℕ}
    (hres : SizedTimeAdm (a := .prod σ₁ oM) (b := .prod σ₁ (.sum eM o)) Or a₁ sa₁
      fun p => S₁.resume p.1 p.2)
    (hfin : SizedTimeAdm (a := .prod σ₁ oM) (b := .prod σ₁ o) Or a₁ sa₁
      fun p => S₁.finish p.1 p.2)
    (hst : SizedTimeAdm (a := .prod σ₂ eM) (b := .prod σ₂ (.sum eG oM)) Or a₂ sa₂
      fun p => S₂.start p.1 p.2) (m : ℕ) :
    SizedTimeAdm (a := contInTy σ₁ σ₂ oM S₁.fuel) (b := seqOutTy σ₁ σ₂ eG o S₁.fuel S₂.fuel) Or
      ((m + 1) * seqStepTime a₁ a₂ S₁.fuel) ((m + 1) * seqStepSize sa₁ sa₂ S₁.fuel S₂.fuel)
      fun x => MultiHybrid.contU S₁ S₂ m x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  induction m with
  | zero =>
    exact (sizedTimeAdm_finD S₁ S₂ hfin hst.1.1 hst.2.1.2.1).mono
      (by unfold seqStepTime; omega) (by unfold seqStepSize; omega)
  | succ m ih =>
    exact (sizedTimeAdm_contU_succ S₁ S₂ m ih hres hfin hst).mono
      (by grind) (by grind)


/-- The FO facts of the six types of a composite, from the realizers of its steps. -/
private theorem seqD_fo {a₁ sa₁ a₂ sa₂ : ℕ}
    (hsta : SizedTimeAdm (a := .prod σ₁ e) (b := .prod σ₁ (.sum eM o)) Or a₁ sa₁
      fun p => S₁.start p.1 p.2)
    (hres₂ : SizedTimeAdm (a := .prod σ₂ oG) (b := .prod σ₂ (.sum eG oM)) Or a₂ sa₂
      fun p => S₂.resume p.1 p.2) :
    σ₁.FO ∧ σ₂.FO ∧ e.FO ∧ eM.FO ∧ o.FO ∧ oM.FO ∧ eG.FO ∧ oG.FO :=
  ⟨hsta.1.1, hres₂.1.1, hsta.1.2, hsta.2.1.2.1, hsta.2.1.2.2, hres₂.2.1.2.2, hres₂.2.1.2.1,
    hres₂.1.2⟩

/-- The `start` step of `MultiHybrid.seqD` is realized: `start` of `S₁`, then the run at depth
`S₁.fuel` from the literal counter `Fin.last`. -/
theorem sizedTimeAdm_seqD_start {a₁ sa₁ a₂ sa₂ T S : ℕ}
    (hsta : SizedTimeAdm (a := .prod σ₁ e) (b := .prod σ₁ (.sum eM o)) Or a₁ sa₁
      fun p => S₁.start p.1 p.2)
    (hres₂ : SizedTimeAdm (a := .prod σ₂ oG) (b := .prod σ₂ (.sum eG oM)) Or a₂ sa₂
      fun p => S₂.resume p.1 p.2)
    (hst : SizedTimeAdm (a := .prod σ₂ eM) (b := .prod σ₂ (.sum eG oM)) Or a₂ sa₂
      fun p => S₂.start p.1 p.2)
    (hC : SizedTimeAdm (a := contInTy σ₁ σ₂ oM S₁.fuel)
      (b := seqOutTy σ₁ σ₂ eG o S₁.fuel S₂.fuel) Or T S
      fun x => MultiHybrid.contU S₁ S₂ S₁.fuel x.1 x.2.1 x.2.2.1 x.2.2.2) :
    SizedTimeAdm (a := .prod (seqStateTy σ₁ σ₂ S₁.fuel S₂.fuel) e)
      (b := .prod (seqStateTy σ₁ σ₂ S₁.fuel S₂.fuel) (.sum eG o)) Or
      (a₁ + a₂ + T + 80) (sa₁ + sa₂ + S + 1200 + 8 * Nat.size S₁.fuel + 4 * Nat.size S₂.fuel)
      fun p => (S₁.seqD S₂).start p.1 p.2 := by
  obtain ⟨hσ₁, hσ₂, he, heM, ho, -, -, -⟩ := seqD_fo S₁ S₂ hsta hres₂
  have t0 := sizedTimeAdm_ofBody (O := Or) (a := .prod (seqStateTy σ₁ σ₂ S₁.fuel S₂.fuel) e)
    (b := .prod (.prod σ₁ e) σ₂) ⟨⟨hσ₁, hσ₂, trivial, trivial⟩, he⟩ ⟨⟨hσ₁, he⟩, hσ₂⟩
    (.pair (.pair (.fst (.fst (.var .here))) (.snd (.var .here))) (.fst (.snd (.fst (.var .here)))))
    0 (fun _ => le_of_eq rfl) (fun x => SPComp.pure ((x.1.1, x.2), x.1.2.1)) (fun _ => rfl)
  have t1 := sizedTimeAdm_first (c := σ₂) hsta hσ₂
  have t2 := sizedTimeAdm_ofBody (O := Or) (a := .prod (.prod σ₁ (.sum eM o)) σ₂)
    (b := runInTy σ₁ σ₂ eM o S₁.fuel) ⟨⟨hσ₁, heM, ho⟩, hσ₂⟩ ⟨trivial, hσ₁, hσ₂, heM, ho⟩
    (.pair (.lit (.fin S₁.fuel) (Fin.last S₁.fuel)) (.pair (.fst (.fst (.var .here)))
      (.pair (.snd (.var .here)) (.snd (.fst (.var .here)))))) 0
    (fun _ => le_of_eq rfl)
    (fun x => SPComp.pure ((Fin.last S₁.fuel, x.1.1, x.2, x.1.2) :
      Val (runInTy σ₁ σ₂ eM o S₁.fuel)))
    (fun _ => rfl)
  have t3 := sizedTimeAdm_runWith S₁ S₂ (k := MultiHybrid.contU S₁ S₂ S₁.fuel) hC hst
  have h := (sizedTimeAdm_bind (sizedTimeAdm_bind (sizedTimeAdm_bind t0 t1) t2) t3).mono
    (m := a₁ + a₂ + T + 80)
    (s' := sa₁ + sa₂ + S + 1200 + 8 * Nat.size S₁.fuel + 4 * Nat.size S₂.fuel) (by omega)
    (by simp only [Tm.size, FTy.bits]; omega)
  refine cast (congrArg _ (funext fun p => ?_)) h
  clear h t0 t1 t2 t3
  rcases p with ⟨⟨s₁, s₂, (i : Fin (S₁.fuel + 1)), (j : Fin (S₂.fuel + 1))⟩, ev⟩
  refine Eq.trans ?_ (MultiHybrid.seqD_start S₁ S₂ (s₁, s₂, i, j) ev).symm
  simp only [bind, Val, SPComp.pure_bind, SPComp.bind_assoc]
  exact (SPComp.bind_assoc _ _ _).trans (congrArg _ (funext fun _ => SPComp.pure_bind _ _))

/-- The `finish` step of `MultiHybrid.seqD` is realized: `finish` of `S₂`, then `finish` of
`S₁`, with literal counters. -/
theorem sizedTimeAdm_seqD_finish {a₁ sa₁ a₂ sa₂ : ℕ}
    (hfin : SizedTimeAdm (a := .prod σ₁ oM) (b := .prod σ₁ o) Or a₁ sa₁
      fun p => S₁.finish p.1 p.2)
    (hfin₂ : SizedTimeAdm (a := .prod σ₂ oG) (b := .prod σ₂ oM) Or a₂ sa₂
      fun p => S₂.finish p.1 p.2) :
    SizedTimeAdm (a := .prod (seqStateTy σ₁ σ₂ S₁.fuel S₂.fuel) oG)
      (b := .prod (seqStateTy σ₁ σ₂ S₁.fuel S₂.fuel) o) Or
      (a₁ + a₂ + 30) (sa₁ + sa₂ + 300 + 4 * Nat.size S₁.fuel + 4 * Nat.size S₂.fuel)
      fun p => (S₁.seqD S₂).finish p.1 p.2 := by
  have hσ₁ : σ₁.FO := hfin.1.1
  have hm : oM.FO := hfin.1.2
  have ho : o.FO := hfin.2.1.2
  have hσ₂ : σ₂.FO := hfin₂.1.1
  have hgo : oG.FO := hfin₂.1.2
  have x0 := sizedTimeAdm_ofBody (O := Or) (a := .prod (seqStateTy σ₁ σ₂ S₁.fuel S₂.fuel) oG)
    (b := .prod (.prod σ₂ oG) σ₁) ⟨⟨hσ₁, hσ₂, trivial, trivial⟩, hgo⟩ ⟨⟨hσ₂, hgo⟩, hσ₁⟩
    (.pair (.pair (.fst (.snd (.fst (.var .here)))) (.snd (.var .here))) (.fst (.fst (.var .here))))
    0 (fun _ => le_of_eq rfl) (fun x => SPComp.pure ((x.1.2.1, x.2), x.1.1)) (fun _ => rfl)
  have x1 := sizedTimeAdm_first (c := σ₁) hfin₂ hσ₁
  have x2 := sizedTimeAdm_ofBody (O := Or) (a := .prod (.prod σ₂ oM) σ₁)
    (b := .prod (.prod σ₁ oM) σ₂) ⟨⟨hσ₂, hm⟩, hσ₁⟩ ⟨⟨hσ₁, hm⟩, hσ₂⟩
    (.pair (.pair (.snd (.var .here)) (.snd (.fst (.var .here)))) (.fst (.fst (.var .here)))) 0
    (fun _ => le_of_eq rfl) (fun x => SPComp.pure ((x.2, x.1.2), x.1.1)) (fun _ => rfl)
  have x3 := sizedTimeAdm_first (c := σ₂) hfin hσ₂
  have x4 := sizedTimeAdm_ofBody (O := Or) (a := .prod (.prod σ₁ o) σ₂)
    (b := .prod (seqStateTy σ₁ σ₂ S₁.fuel S₂.fuel) o) ⟨⟨hσ₁, ho⟩, hσ₂⟩
    ⟨⟨hσ₁, hσ₂, trivial, trivial⟩, ho⟩
    (.pair (.pair (.fst (.fst (.var .here))) (.pair (.snd (.var .here))
      (.pair (.lit (.fin S₁.fuel) (0 : Fin (S₁.fuel + 1)))
        (.lit (.fin S₂.fuel) (0 : Fin (S₂.fuel + 1))))))
      (.snd (.fst (.var .here)))) 0
    (fun _ => le_of_eq rfl)
    (fun x => SPComp.pure (((x.1.1, x.2, (0 : Fin (S₁.fuel + 1)), (0 : Fin (S₂.fuel + 1))),
      x.1.2) : Val (.prod (seqStateTy σ₁ σ₂ S₁.fuel S₂.fuel) o)))
    (fun _ => rfl)
  have h := (sizedTimeAdm_bind (sizedTimeAdm_bind (sizedTimeAdm_bind
    (sizedTimeAdm_bind x0 x1) x2) x3) x4).mono (m := a₁ + a₂ + 30)
    (s' := sa₁ + sa₂ + 300 + 4 * Nat.size S₁.fuel + 4 * Nat.size S₂.fuel) (by omega)
    (by simp only [Tm.size, FTy.bits]; omega)
  refine cast (congrArg _ (funext fun p => ?_)) h
  clear h x0 x1 x2 x3 x4
  rcases p with ⟨⟨s₁, s₂, i, j⟩, oo⟩
  simp only [bind, Val, SPComp.pure_bind, SPComp.bind_assoc]
  rfl

/-- The `resume` step of `MultiHybrid.seqD` is realized: the test of the counter of `S₂`, then
`finish` or `resume` of `S₂` and the unrolling. -/
theorem sizedTimeAdm_seqD_resume {a₂ sa₂ T S : ℕ}
    (hres₂ : SizedTimeAdm (a := .prod σ₂ oG) (b := .prod σ₂ (.sum eG oM)) Or a₂ sa₂
      fun p => S₂.resume p.1 p.2)
    (hfin₂ : SizedTimeAdm (a := .prod σ₂ oG) (b := .prod σ₂ oM) Or a₂ sa₂
      fun p => S₂.finish p.1 p.2)
    (hC : SizedTimeAdm (a := contInTy σ₁ σ₂ oM S₁.fuel)
      (b := seqOutTy σ₁ σ₂ eG o S₁.fuel S₂.fuel) Or T S
      fun x => MultiHybrid.contU S₁ S₂ S₁.fuel x.1 x.2.1 x.2.2.1 x.2.2.2) :
    SizedTimeAdm (a := .prod (seqStateTy σ₁ σ₂ S₁.fuel S₂.fuel) oG)
      (b := .prod (seqStateTy σ₁ σ₂ S₁.fuel S₂.fuel) (.sum eG o)) Or
      (a₂ + T + 2 * Nat.size (S₂.fuel + 1) + 80)
      (2 * sa₂ + 2 * S + 1000 + 8 * Nat.size S₁.fuel + 8 * Nat.size S₂.fuel)
      fun p => (S₁.seqD S₂).resume p.1 p.2 := by
  have hσ₂ : σ₂.FO := hres₂.1.1
  have hgo : oG.FO := hres₂.1.2
  have hg : eG.FO := hres₂.2.1.2.1
  have hm : oM.FO := hres₂.2.1.2.2
  have hσ₁ : σ₁.FO := hC.1.2.1
  have hOut : (seqOutTy σ₁ σ₂ eG o S₁.fuel S₂.fuel).FO := hC.2.1
  have hX : (Ty.prod σ₁ (.prod σ₂ (.prod (.fin S₁.fuel) oG))).FO := ⟨hσ₁, hσ₂, trivial, hgo⟩
  have u0 := sizedTimeAdm_ofBody (O := Or) (a := .prod (seqStateTy σ₁ σ₂ S₁.fuel S₂.fuel) oG)
    (b := .prod (.prod σ₁ (.prod σ₂ (.prod (.fin S₁.fuel) oG))) (.fin S₂.fuel))
    ⟨⟨hσ₁, hσ₂, trivial, trivial⟩, hgo⟩ ⟨hX, trivial⟩
    (.pair (.pair (.fst (.fst (.var .here))) (.pair (.fst (.snd (.fst (.var .here))))
      (.pair (.fst (.snd (.snd (.fst (.var .here))))) (.snd (.var .here)))))
      (.snd (.snd (.snd (.fst (.var .here)))))) 0
    (fun _ => le_of_eq rfl)
    (fun x => SPComp.pure ((x.1.1, x.1.2.1, x.1.2.2.1, x.2), x.1.2.2.2)) (fun _ => rfl)
  have v0 := sizedTimeAdm_ofBody (O := Or) (a := .prod σ₁ (.prod σ₂ (.prod (.fin S₁.fuel) oG)))
    (b := .prod (.prod σ₂ oG) (.prod (.fin S₁.fuel) σ₁)) hX ⟨⟨hσ₂, hgo⟩, trivial, hσ₁⟩
    (.pair (.pair (.fst (.snd (.var .here))) (.snd (.snd (.snd (.var .here)))))
      (.pair (.fst (.snd (.snd (.var .here)))) (.fst (.var .here)))) 0
    (fun _ => le_of_eq rfl)
    (fun x => SPComp.pure ((x.2.1, x.2.2.2), (x.2.2.1, x.1))) (fun _ => rfl)
  have v1 := sizedTimeAdm_first (c := .prod (.fin S₁.fuel) σ₁) hfin₂ ⟨trivial, hσ₁⟩
  have v2 := sizedTimeAdm_ofBody (O := Or) (a := .prod (.prod σ₂ oM) (.prod (.fin S₁.fuel) σ₁))
    (b := contInTy σ₁ σ₂ oM S₁.fuel) ⟨⟨hσ₂, hm⟩, trivial, hσ₁⟩ ⟨trivial, hσ₁, hσ₂, hm⟩
    (.pair (.fst (.snd (.var .here))) (.pair (.snd (.snd (.var .here)))
      (.pair (.fst (.fst (.var .here))) (.snd (.fst (.var .here)))))) 0
    (fun _ => le_of_eq rfl)
    (fun x => SPComp.pure ((x.2.1, x.2.2, x.1.1, x.1.2) : Val (contInTy σ₁ σ₂ oM S₁.fuel)))
    (fun _ => rfl)
  have left := sizedTimeAdm_bind (sizedTimeAdm_bind (sizedTimeAdm_bind v0 v1) v2) hC
  have w0 := sizedTimeAdm_ofBody (O := Or)
    (a := .prod (.prod σ₁ (.prod σ₂ (.prod (.fin S₁.fuel) oG))) (.fin S₂.fuel))
    (b := .prod (.prod σ₂ oG) (.prod (.fin S₁.fuel) (.prod σ₁ (.fin S₂.fuel))))
    ⟨hX, trivial⟩ ⟨⟨hσ₂, hgo⟩, trivial, hσ₁, trivial⟩
    (.pair (.pair (.fst (.snd (.fst (.var .here)))) (.snd (.snd (.snd (.fst (.var .here))))))
      (.pair (.fst (.snd (.snd (.fst (.var .here))))) (.pair (.fst (.fst (.var .here)))
        (.snd (.var .here))))) 0
    (fun _ => le_of_eq rfl)
    (fun x => SPComp.pure ((x.1.2.1, x.1.2.2.2), (x.1.2.2.1, x.1.1, x.2))) (fun _ => rfl)
  have w1 := sizedTimeAdm_first (c := .prod (.fin S₁.fuel) (.prod σ₁ (.fin S₂.fuel))) hres₂
    ⟨trivial, hσ₁, trivial⟩
  have w2 := sizedTimeAdm_ofBody (O := Or)
    (a := .prod (.prod σ₂ (.sum eG oM)) (.prod (.fin S₁.fuel) (.prod σ₁ (.fin S₂.fuel))))
    (b := .sum (seqOutTy σ₁ σ₂ eG o S₁.fuel S₂.fuel) (contInTy σ₁ σ₂ oM S₁.fuel))
    ⟨⟨hσ₂, hg, hm⟩, trivial, hσ₁, trivial⟩ ⟨hOut, trivial, hσ₁, hσ₂, hm⟩
    (.case (.snd (.fst (.var .here)))
      (.inl (.pair (.pair (.fst (.snd (.snd (.var (.there .here)))))
          (.pair (.fst (.fst (.var (.there .here))))
            (.pair (.fst (.snd (.var (.there .here))))
              (.snd (.snd (.snd (.var (.there .here))))))))
        (.inl (.var .here))))
      (.inr (.pair (.fst (.snd (.var (.there .here))))
        (.pair (.fst (.snd (.snd (.var (.there .here)))))
          (.pair (.fst (.fst (.var (.there .here)))) (.var .here)))))) 1
    (fun v => by rcases v with ⟨⟨_, _ | _⟩, _, _, _⟩ <;> exact le_of_eq rfl)
    (fun x => SPComp.pure (Sum.elim
      (fun g' => Sum.inl (((x.2.2.1, x.1.1, x.2.1, x.2.2.2), Sum.inl g') :
        Val (seqOutTy σ₁ σ₂ eG o S₁.fuel S₂.fuel)))
      (fun o' => Sum.inr ((x.2.1, x.2.2.1, x.1.1, o') : Val (contInTy σ₁ σ₂ oM S₁.fuel)))
      x.1.2))
    (fun x => by rcases x with ⟨⟨_, _ | _⟩, _, _, _⟩ <;> rfl)
  have right := sizedTimeAdm_bind (sizedTimeAdm_bind w0 w1)
    (sizedTimeAdm_branch w2 (sizedTimeAdm_pure Or hOut) hC)
  have br := sizedTimeAdm_branch (sizedTimeAdm_finZeroTest (O := Or) hX S₂.fuel) left right
  have h := (sizedTimeAdm_bind u0 br).mono (m := a₂ + T + 2 * Nat.size (S₂.fuel + 1) + 80)
    (s' := 2 * sa₂ + 2 * S + 1000 + 8 * Nat.size S₁.fuel + 8 * Nat.size S₂.fuel) (by omega)
    (by simp only [Tm.size]; omega)
  refine cast (congrArg _ (funext fun p => ?_)) h
  clear h br right left u0 v0 v1 v2 w0 w1 w2
  rcases p with ⟨⟨s₁, s₂, (i : Fin (S₁.fuel + 1)), (j : Fin (S₂.fuel + 1))⟩, oo⟩
  refine Eq.trans ?_ (MultiHybrid.seqD_resume S₁ S₂ (s₁, s₂, i, j) oo).symm
  simp only [bind, Val, SPComp.pure_bind, finZeroTest]
  split_ifs with h0
  · dsimp only [Sum.elim]
    simp only [SPComp.bind_assoc, SPComp.pure_bind]
    exact (SPComp.bind_assoc _ _ _).trans (congrArg _ (funext fun _ => SPComp.pure_bind _ _))
  · dsimp only [Sum.elim]
    simp only [SPComp.bind_assoc, SPComp.pure_bind]
    refine congrArg _ (funext fun r => ?_)
    rcases r with ⟨s', g' | o'⟩ <;> rfl

/-- A bound of one step of the composite under `seqTime`. -/
private theorem le_seqTime {a₁ a₂ f₁ f₂ t : ℕ}
    (h : t ≤ (f₁ + 1) * seqStepTime a₁ a₂ f₁ + a₁ + a₂ + 2 * Nat.size (f₂ + 1) + 80) :
    t ≤ seqTime a₁ a₂ f₁ f₂ := by
  have hX : a₁ + a₂ + 200 ≤ seqStepTime a₁ a₂ f₁ := by unfold seqStepTime; omega
  have e : (f₁ + 2) * seqStepTime a₁ a₂ f₁ =
      (f₁ + 1) * seqStepTime a₁ a₂ f₁ + seqStepTime a₁ a₂ f₁ := by ring
  unfold seqTime
  omega

/-- A bound of the size of a step of the composite under `seqSize`. -/
private theorem le_seqSize {sa₁ sa₂ f₁ f₂ s : ℕ}
    (h : s ≤ 2 * ((f₁ + 1) * seqStepSize sa₁ sa₂ f₁ f₂) + 2 * sa₁ + 2 * sa₂ + 1200 +
      8 * Nat.size f₁ + 8 * Nat.size f₂) :
    s ≤ seqSize sa₁ sa₂ f₁ f₂ := by
  have hY : 2 * sa₁ + sa₂ + 8 * Nat.size f₁ + 8 * Nat.size f₂ + 3000 ≤
      seqStepSize sa₁ sa₂ f₁ f₂ := by unfold seqStepSize; omega
  have e : 2 * (f₁ + 2) * seqStepSize sa₁ sa₂ f₁ f₂ =
      2 * ((f₁ + 1) * seqStepSize sa₁ sa₂ f₁ f₂) + 2 * seqStepSize sa₁ sa₂ f₁ f₂ := by ring
  unfold seqSize
  omega

/-! ## 4. The composite is in the class -/

/-- **Hop 3: the class is closed under the composite of multi-call simulators**, on the state
type `seqStateTy`, at `(seqTime, seqSize)`. `start` is `start` of `S₁` and the run at depth
`S₁.fuel` with the literal counter `Fin.last`; `resume` tests the counter of `S₂`
(`sizedTimeAdm_finZeroTest`) and runs `finish` or `resume` of `S₂` before the unrolling;
`finish` is the two `finish` steps as in `HybridSized.seq`. -/
theorem MultiHybridSized.seqD {a₁ sa₁ a₂ sa₂ : ℕ}
    {S₁ : MultiHybrid (Val σ₁) (Val e) (Val o) (Val eM) (Val oM)}
    {S₂ : MultiHybrid (Val σ₂) (Val eM) (Val oM) (Val eG) (Val oG)}
    (h₁ : MultiHybridSized Or σ₁ e o eM oM a₁ sa₁ S₁)
    (h₂ : MultiHybridSized Or σ₂ eM oM eG oG a₂ sa₂ S₂) :
    MultiHybridSized Or (seqStateTy σ₁ σ₂ S₁.fuel S₂.fuel) e o eG oG
      (seqTime a₁ a₂ S₁.fuel S₂.fuel) (seqSize sa₁ sa₂ S₁.fuel S₂.fuel) (S₁.seqD S₂) where
  fo := ⟨h₁.fo, h₂.fo, trivial, trivial⟩
  init := by
    obtain ⟨m₁, c₁, e₁, hc₁, hs₁⟩ := h₁.init
    obtain ⟨m₂, c₂, e₂, hc₂, hs₂⟩ := h₂.init
    refine ⟨.pair m₁ (.pair m₂ (.pair (.lit (.fin S₁.fuel) (0 : Fin (S₁.fuel + 1)))
      (.lit (.fin S₂.fuel) (0 : Fin (S₂.fuel + 1))))), c₁ + (c₂ + (0 + 0)), ?_, ?_, ?_⟩
    · exact Reflect.CEq.pair e₁ (Reflect.CEq.pair e₂ (Reflect.CEq.pair
        (Reflect.CEq.lit (.fin S₁.fuel) _ Env.nil) (Reflect.CEq.lit (.fin S₂.fuel) _ Env.nil)))
    · unfold seqTime seqStepTime
      nlinarith
    · unfold seqSize seqStepSize
      simp only [Tm.size, FTy.bits]
      nlinarith
  start := (sizedTimeAdm_seqD_start S₁ S₂ h₁.start h₂.resume h₂.start
    (sizedTimeAdm_contU S₁ S₂ h₁.resume h₁.finish h₂.start S₁.fuel)).mono
      (le_seqTime (by omega)) (le_seqSize (by omega))
  resume := (sizedTimeAdm_seqD_resume S₁ S₂ h₂.resume h₂.finish
    (sizedTimeAdm_contU S₁ S₂ h₁.resume h₁.finish h₂.start S₁.fuel)).mono
      (le_seqTime (by omega)) (le_seqSize (by omega))
  finish := (sizedTimeAdm_seqD_finish S₁ S₂ h₁.finish h₂.finish).mono
    (le_seqTime (by omega)) (le_seqSize (by omega))
  fuel_le := (Nat.sub_le _ _).trans (Nat.le_add_left _ _)

/-- **Sequential composition inside the class** (Canetti 2020, the UC theorem in its
transitivity form). The statement of `RealizesSimMultiD.realizes_seq` with the composite simulator
a member of the class. -/
theorem RealizesSimMultiD.seqD {τ υ υ' : Type} {R : Sys τ (Val e) (Val o)}
    {J : Sys υ (Val eM) (Val oM)} {I : Sys υ' (Val eG) (Val oG)}
    {S₁ : MultiHybrid (Val σ₁) (Val e) (Val o) (Val eM) (Val oM)}
    {S₂ : MultiHybrid (Val σ₂) (Val eM) (Val oM) (Val eG) (Val oG)}
    {b₁ : (ζ : Type) → Env (Strat ζ (Val e) (Val o)) ζ → ℝ≥0∞}
    {b₂ : (ζ : Type) → Env (Strat ζ (Val eM) (Val oM)) ζ → ℝ≥0∞} {a₁ sa₁ a₂ sa₂ : ℕ}
    (h₁ : RealizesSimMultiD Or R J S₁ b₁ a₁ sa₁) (h₂ : RealizesSimMultiD Or J I S₂ b₂ a₂ sa₂)
    (idle : Val eM) {oJ oI : Val oM} (hJ : MultiHybrid.IdleAt J idle oJ)
    (hI : MultiHybrid.IdleAt (S₂.withSub I) idle oI) :
    RealizesSimMultiD Or (σ := seqStateTy σ₁ σ₂ S₁.fuel S₂.fuel) R I (S₁.seqD S₂)
      (fun ζ Z => b₁ ζ Z + b₂ (S₁.DState ζ) (S₁.reduceEnvD idle Z))
      (seqTime a₁ a₂ S₁.fuel S₂.fuel) (seqSize sa₁ sa₂ S₁.fuel S₂.fuel) :=
  ⟨fun ζ => ((h₁.realizes_seq h₂ idle hJ hI ζ).triangle
    (MultiHybrid.realizes_seqD_withSub S₁ S₂ I ζ).symm).mono fun _ => by simp,
    h₁.2.seqD h₂.2⟩

/-- **The environment reduction through the membership.** The reduction of an environment by
the composite as one member of the class: `q * (seqTime + 1)` activations and time
`t + 2 * seqTime + …`. `MultiHybridSized.seq_sized` reduces by `S₁` and then by `S₂` at the
additive time `t + 2 * a₁ + 2 * a₂ + …` and `q * (a₁ + 1) * (a₂ + 1)` activations. -/
theorem MultiHybridSized.seqD_reduceEnvD_sized {a₁ sa₁ a₂ sa₂ t s q : ℕ} {z : Ty}
    {S₁ : MultiHybrid (Val σ₁) (Val e) (Val o) (Val eM) (Val oM)}
    {S₂ : MultiHybrid (Val σ₂) (Val eM) (Val oM) (Val eG) (Val oG)}
    (h₁ : MultiHybridSized Or σ₁ e o eM oM a₁ sa₁ S₁)
    (h₂ : MultiHybridSized Or σ₂ eM oM eG oG a₂ sa₂ S₂) {idle : Val eG}
    (hidle : ∃ (m : Tm [] eG) (c : ℕ), m.EvalsTo c idle ∧
      c ≤ seqTime a₁ a₂ S₁.fuel S₂.fuel ∧ m.size ≤ seqSize sa₁ sa₂ S₁.fuel S₂.fuel)
    {Z : Env (Strat (Val z) (Val e) (Val o)) (Val z)} (hZ : EnvSized Or z e o t s q Z) :
    EnvSized Or (dstateTy z (seqStateTy σ₁ σ₂ S₁.fuel S₂.fuel) eG o (S₁.seqD S₂).fuel) eG oG
      (t + 2 * seqTime a₁ a₂ S₁.fuel S₂.fuel + 800 * (Nat.size ((S₁.seqD S₂).fuel + 1) + 1))
      (s + 2 * seqSize sa₁ sa₂ S₁.fuel S₂.fuel + 800 * (Nat.size (S₁.seqD S₂).fuel + 1))
      (q * (seqTime a₁ a₂ S₁.fuel S₂.fuel + 1)) ((S₁.seqD S₂).reduceEnvD idle Z) :=
  (h₁.seqD h₂).reduceEnvD_sized hidle hZ

/-- **The hypotheses of the membership are met**: the composite of two forwarding simulators is
in the class at the constants of fuel `0`. -/
example (he : e.FO) (ho : o.FO) :
    MultiHybridSized Or (seqStateTy .unit .unit 0 0) e o e o (seqTime 2 2 0 0)
      (seqSize 10 10 0 0)
      ((MultiHybrid.idSim (Val e) (Val o)).seqD (MultiHybrid.idSim (Val e) (Val o))) :=
  (multiHybridSized_idSim Or e o he ho).seqD (multiHybridSized_idSim Or e o he ho)

end Sized

/-! ## 5. The time grade and the clocks

The time of D adds along a step, and the class bounds one step: an activation of a member at
`(a, sa)` with `k` calls takes at most `(k + 1) * a` steps (`start`, `k - 1` times `resume`,
`finish`). The composite clock of `S₁` over `S₂` costs `c₁ + k₁ * c₂`
(`Clocked.comp`, `S₁` the outer clock). One step of the composite can contain up to `k₁`
levels (activations of `S₂` that make no call), so the bound of one step is `k₁` levels and the
activation bound of the class at `seqTime` exceeds the composite clock. The relation is an
inequality; it suffices for the closure of the polynomial class
(`RealizesComp.map` asks for polynomial bounds only). -/

/-- The cost of the composite demand clock, `S₁` the outer clock. -/
theorem seqClock_cost (k₁ c₁ k₂ c₂ : ℕ) :
    ((demandClock k₁ c₁).comp (demandClock k₂ c₂)).cost () = c₁ + k₁ * c₂ := by
  simp [Clocked.comp, demandClock]

/-- The inequality of `seqClock_cost_le_seqTime` is strict at every argument. -/
theorem seqClock_cost_lt_seqTime (a₁ a₂ f₁ f₂ : ℕ) :
    ((demandClock (f₁ + 1) ((f₁ + 2) * a₁)).comp (demandClock (f₂ + 1) ((f₂ + 2) * a₂))).cost ()
      < ((f₁ + 1) * (f₂ + 1) + 1) * seqTime a₁ a₂ f₁ f₂ := by
  grind only [seqTime.eq_def, seqClock_cost, Nat.add_mul, Nat.mul_comm, Nat.add_one_mul,
    seqStepTime, Nat.add_one_mul_add_one]

/-- **Hop 4.** The composite of the activation clocks of two members of the class costs at most
the activation bound of the class at `seqTime`. -/
theorem seqClock_cost_le_seqTime (a₁ a₂ f₁ f₂ : ℕ) :
    ((demandClock (f₁ + 1) ((f₁ + 2) * a₁)).comp (demandClock (f₂ + 1) ((f₂ + 2) * a₂))).cost ()
      ≤ ((f₁ + 1) * (f₂ + 1) + 1) * seqTime a₁ a₂ f₁ f₂ :=
  (seqClock_cost_lt_seqTime a₁ a₂ f₁ f₂).le

/-- The activations of the reduction through the membership against those of
`MultiHybridSized.seq_sized`: fewer when the times of the simulators exceed their numbers of
calls by much. -/
example : seqTime 1000 1000 0 0 + 1 < (1000 + 1) * (1000 + 1) := by
  simp [seqTime, seqStepTime, Nat.size]

/-- More when the numbers of calls are the times. -/
example : (9 + 1) * (9 + 1) < seqTime 9 9 9 9 + 1 := by
  unfold seqTime seqStepTime
  omega

end

end CatCrypt.Crypto.UCTransparent
