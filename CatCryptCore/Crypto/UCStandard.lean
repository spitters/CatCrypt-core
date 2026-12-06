/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCInterleave
public import CatCryptCore.Crypto.UCTransparentAdv
public import CatCryptCore.Crypto.UCLoopbackInt

/-!
# UC emulation with a simulator on the adversary port

A reactive system on the interface `(EH ⊕ EA, OH ⊕ OA)` has an honest port `(EH, OH)` and an
adversary port `(EA, OA)`. `UCRealizes VH ρ F S hS b` states that the steps of `F` are
heap-independent and that `ρ` realizes `F` behind the simulator `(idSim EH OH).tensor S`: the
simulator `S` is a multi-call hybrid on the adversary port, and the honest port is forwarded
(Barbosa, Barthe, Grégoire, Koutsos and Strub, ePrint 2021/156, Definition 6.1, where the
simulator is attached to the backdoor interface of the ideal protocol). The simulator is a
parameter, so that every bound names its reduced environments.

## Main definitions

* `RealizesSimPure`: realization of a heap-independent system behind a simulator.
* `UCRealizes`: `RealizesSimPure` behind a simulator on the adversary port, the honest port
  forwarded.
* `MultiHybrid.seq`: the composite of two multi-call hybrids, the first with every call answered
  by an activation of the second.
* `FwdComp`: `S₁₂` is a composite of the simulators `S₁` and `S₂` beside a forwarded port.

## Main results

* `MultiHybrid.seq_withSub_step`, `MultiHybrid.realizes_seq_withSub`, `MultiHybrid.Opaque.seq`,
  `fwdComp_seq`: the composite over a subroutine is the first hybrid over the second over the
  subroutine, it is opaque, and it is a composite beside every forwarded port.
* `UCRealizes.refl`, `UCRealizes.trans_chain`, `UCRealizes.trans`, `UCRealizes.trans_seq`:
  reflexivity and transitivity (their Lemma 6.1).
* `UCRealizes.attach_chain`, `UCRealizes.attach`, `UCRealizes.attach_seq`,
  `UCRealizes.of_attach_idSim`: an adversary attached to the adversary port (their
  Theorem 6.2).
* `UCRealizes.comp_chain`, `UCRealizes.comp`, `UCRealizes.comp_seq`: composition (their
  Theorem 6.3).
* `leakCopy_realizes`, `leak_not_ucRealizes`: a system that returns its honest input on the
  adversary port is realized over a system that ignores it by a simulator on both ports, and by
  no simulator on the adversary port.
* `heapSim_realizes`, `heapIdeal_not_isPure`, `heap_not_ucRealizes`: an ideal system that writes
  its honest input to a heap cell is realized in the sense of `RealizesSim` by a system that
  returns the content of the cell on the adversary port, behind a simulator that reads the
  cell; the ideal system is not heap-independent, so `UCRealizes` holds for no simulator and no
  bound.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Relational
open MultiHybrid
open scoped ENNReal

/-! ## The composite of two multi-call hybrids -/

section Seq

variable {σ₁ σ₂ τ E O EM OM EG OG : Type}

/-- An `rHoare` triple at the precondition `eqPre` conjoined with a fact `P`. -/
private theorem rHoare_eqPre_and' {α β : Type} {P : Prop} {c₁ : SPComp α} {c₂ : SPComp β}
    {Ψ : RPost α β} (h : P → rHoare eqPre c₁ c₂ Ψ) :
    rHoare (fun h₁ h₂ => h₁ = h₂ ∧ P) c₁ c₂ Ψ :=
  fun h₁ h₂ hp => h hp.2 h₁ h₂ hp.1

namespace MultiHybrid

/-- Unfolding lemma of `withSub`: a step is `start` followed by the rest of the activation. -/
theorem withSub_step_start_drive (π : MultiHybrid σ₁ E O EG OG) (X : Sys τ EG OG) (t : σ₁ × τ)
    (e : E) :
    (π.withSub X).step t e = SPComp.bind (π.start t.1 e) fun r =>
      SPComp.bind (π.drive X π.fuel r.1 r.2 t.2) fun p => SPComp.pure ((p.1, p.2.1), p.2.2) :=
  rfl

variable (S₁ : MultiHybrid σ₁ E O EM OM) (S₂ : MultiHybrid σ₂ EM OM EG OG)

/-- The run of `S₁` from the decision `d`, with `n` calls of `S₁` allowed after the next one,
up to the first subroutine event of `S₂` or the outer output. A call of `S₁` starts an
activation of `S₂`; an activation of `S₂` that ends without a subroutine event is answered to
`S₁` at once. The state records the calls left to `S₁` and to the activation of `S₂`. -/
noncomputable def seqRun :
    ℕ → σ₁ → σ₂ → EM ⊕ O → SPComp ((σ₁ × σ₂ × ℕ × ℕ) × (EG ⊕ O))
  | _, s₁, s₂, .inr o => SPComp.pure ((s₁, s₂, 0, 0), .inr o)
  | 0, s₁, s₂, .inl g => SPComp.bind (S₂.start s₂ g) fun r =>
      Sum.elim (fun g' => SPComp.pure ((s₁, r.1, 0, S₂.fuel), .inl g'))
        (fun o' => SPComp.bind (S₁.finish s₁ o') fun q =>
          SPComp.pure ((q.1, r.1, 0, 0), .inr q.2)) r.2
  | n + 1, s₁, s₂, .inl g => SPComp.bind (S₂.start s₂ g) fun r =>
      Sum.elim (fun g' => SPComp.pure ((s₁, r.1, n + 1, S₂.fuel), .inl g'))
        (fun o' => SPComp.bind (S₁.resume s₁ o') fun q => seqRun n q.1 r.1 q.2) r.2

/-- The run of `S₁` from the answer `o'` of an activation of `S₂`, with `n` calls of `S₁`
allowed, up to the first subroutine event of `S₂` or the outer output. -/
noncomputable def seqCont :
    ℕ → σ₁ → σ₂ → OM → SPComp ((σ₁ × σ₂ × ℕ × ℕ) × (EG ⊕ O))
  | 0, s₁, s₂, o' => SPComp.bind (S₁.finish s₁ o') fun q =>
      SPComp.pure ((q.1, s₂, 0, 0), .inr q.2)
  | n + 1, s₁, s₂, o' => SPComp.bind (S₁.resume s₁ o') fun q => seqRun S₁ S₂ n q.1 s₂ q.2

/-- The run of `S₁` from a call: the start of `S₂`, then its subroutine event or the run of
`S₁` from its answer. -/
theorem seqRun_inl (n : ℕ) (s₁ : σ₁) (s₂ : σ₂) (g : EM) :
    seqRun S₁ S₂ n s₁ s₂ (.inl g) = SPComp.bind (S₂.start s₂ g) fun r =>
      Sum.elim (fun g' => SPComp.pure ((s₁, r.1, n, S₂.fuel), .inl g'))
        (seqCont S₁ S₂ n s₁ r.1) r.2 := by
  cases n <;> rfl

/-- `seqRun` never fails. -/
theorem seqRun_noFail : ∀ (n : ℕ) (s₁ : σ₁) (s₂ : σ₂) (d : EM ⊕ O),
    SPComp.NoFail (seqRun S₁ S₂ n s₁ s₂ d) := by
  intro n
  induction n with
  | zero =>
    rintro s₁ s₂ (g | o)
    · refine Assumptions.SPComp.bind_noFail (S₂.start_noFail _ _) fun r => ?_
      rcases r with ⟨s, g' | o'⟩ <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
      · exact SPComp.pure_noFail _
      · exact Assumptions.SPComp.bind_noFail (S₁.finish_noFail _ _) fun _ => SPComp.pure_noFail _
    · exact SPComp.pure_noFail _
  | succ n ih =>
    rintro s₁ s₂ (g | o)
    · refine Assumptions.SPComp.bind_noFail (S₂.start_noFail _ _) fun r => ?_
      rcases r with ⟨s, g' | o'⟩ <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
      · exact SPComp.pure_noFail _
      · exact Assumptions.SPComp.bind_noFail (S₁.resume_noFail _ _) fun _ => ih _ _ _
    · exact SPComp.pure_noFail _

/-- `seqCont` never fails. -/
theorem seqCont_noFail (n : ℕ) (s₁ : σ₁) (s₂ : σ₂) (o' : OM) :
    SPComp.NoFail (seqCont S₁ S₂ n s₁ s₂ o') := by
  cases n with
  | zero =>
    simp only [seqCont]
    exact Assumptions.SPComp.bind_noFail (S₁.finish_noFail _ _) fun _ => SPComp.pure_noFail _
  | succ n =>
    simp only [seqCont]
    exact Assumptions.SPComp.bind_noFail (S₁.resume_noFail _ _) fun _ =>
      seqRun_noFail S₁ S₂ _ _ _ _

/-- **The composite of two multi-call hybrids**: `S₁` with every call answered by an activation
of `S₂`. The state is the two states and the calls left to `S₁` and to the current activation
of `S₂`; the fuel allows `(S₁.fuel + 1) * (S₂.fuel + 1)` subroutine calls per activation. -/
noncomputable def seq : MultiHybrid (σ₁ × σ₂ × ℕ × ℕ) E O EG OG where
  init := (S₁.init, S₂.init, 0, 0)
  fuel := (S₁.fuel + 1) * (S₂.fuel + 1) - 1
  start s e := SPComp.bind (S₁.start s.1 e) fun r => seqRun S₁ S₂ S₁.fuel r.1 s.2.1 r.2
  resume s o := Nat.casesOn (motive := fun _ => SPComp ((σ₁ × σ₂ × ℕ × ℕ) × (EG ⊕ O))) s.2.2.2
    (SPComp.bind (S₂.finish s.2.1 o) fun r => seqCont S₁ S₂ s.2.2.1 s.1 r.1 r.2)
    (fun n₂ => SPComp.bind (S₂.resume s.2.1 o) fun r =>
      Sum.elim (fun g' => SPComp.pure ((s.1, r.1, s.2.2.1, n₂), .inl g'))
        (seqCont S₁ S₂ s.2.2.1 s.1 r.1) r.2)
  finish s o := SPComp.bind (S₂.finish s.2.1 o) fun r =>
    SPComp.bind (S₁.finish s.1 r.2) fun q => SPComp.pure ((q.1, r.1, 0, 0), q.2)
  start_noFail _ _ :=
    Assumptions.SPComp.bind_noFail (S₁.start_noFail _ _) fun _ => seqRun_noFail S₁ S₂ _ _ _ _
  resume_noFail s o := by
    obtain ⟨s₁, s₂, n₁, n₂⟩ := s
    cases n₂ with
    | zero =>
      exact Assumptions.SPComp.bind_noFail (S₂.finish_noFail _ _) fun _ =>
        seqCont_noFail S₁ S₂ _ _ _ _
    | succ n₂ =>
      refine Assumptions.SPComp.bind_noFail (S₂.resume_noFail _ _) fun r => ?_
      rcases r with ⟨s, g' | o'⟩
      · exact SPComp.pure_noFail _
      · exact seqCont_noFail S₁ S₂ _ _ _ _
  finish_noFail _ _ :=
    Assumptions.SPComp.bind_noFail (S₂.finish_noFail _ _) fun _ =>
      Assumptions.SPComp.bind_noFail (S₁.finish_noFail _ _) fun _ => SPComp.pure_noFail _

/-- Unfolding lemma of `seq`: `resume` when the activation of `S₂` has no call left. -/
theorem seq_resume_zero (s₁ : σ₁) (s₂ : σ₂) (n₁ : ℕ) (o : OG) :
    (S₁.seq S₂).resume (s₁, s₂, n₁, 0) o =
      SPComp.bind (S₂.finish s₂ o) fun r => seqCont S₁ S₂ n₁ s₁ r.1 r.2 := rfl

/-- Unfolding lemma of `seq`: `resume` when the activation of `S₂` has calls left. -/
theorem seq_resume_succ (s₁ : σ₁) (s₂ : σ₂) (n₁ n₂ : ℕ) (o : OG) :
    (S₁.seq S₂).resume (s₁, s₂, n₁, n₂ + 1) o =
      SPComp.bind (S₂.resume s₂ o) fun r =>
        Sum.elim (fun g' => SPComp.pure ((s₁, r.1, n₁, n₂), .inl g'))
          (seqCont S₁ S₂ n₁ s₁ r.1) r.2 := rfl

/-- Unfolding lemma of `seq`: `finish`. -/
theorem seq_finish (s : σ₁ × σ₂ × ℕ × ℕ) (o : OG) :
    (S₁.seq S₂).finish s o = SPComp.bind (S₂.finish s.2.1 o) fun r =>
      SPComp.bind (S₁.finish s.1 r.2) fun q => SPComp.pure ((q.1, r.1, 0, 0), q.2) := rfl

/-- Unfolding lemma of `seq`: `start`. -/
theorem seq_start (s : σ₁ × σ₂ × ℕ × ℕ) (e : E) :
    (S₁.seq S₂).start s e =
      SPComp.bind (S₁.start s.1 e) fun r => seqRun S₁ S₂ S₁.fuel r.1 s.2.1 r.2 := rfl

variable (X : Sys τ EG OG)

/-- The rest of an activation of the composite from a subroutine event of `S₂` is the rest of
the activation of `S₂`, then the rest of the activation of `S₁` from its answer, when the fuel
covers the calls left and the run of `S₁` from an answer has this property. -/
theorem seq_drive_inl_of (n₁ : ℕ)
    (hC : ∀ (N : ℕ) (s₁ : σ₁) (s₂ : σ₂) (o' : OM) (t : τ), n₁ * (S₂.fuel + 1) ≤ N + 1 →
      SPComp.bind (seqCont S₁ S₂ n₁ s₁ s₂ o') (fun r => (S₁.seq S₂).drive X N r.1 r.2 t) =
        SPComp.map (fun p => ((p.1, p.2.1.1, 0, 0), p.2.1.2, p.2.2))
          (S₁.answer (S₂.withSub X) n₁ s₁ o' (s₂, t))) :
    ∀ (n₂ N : ℕ) (s₁ : σ₁) (s₂ : σ₂) (g' : EG) (t : τ), n₁ * (S₂.fuel + 1) + n₂ ≤ N →
      (S₁.seq S₂).drive X N (s₁, s₂, n₁, n₂) (.inl g') t =
        SPComp.bind (S₂.drive X n₂ s₂ (.inl g') t) fun p =>
          SPComp.map (fun p => ((p.1, p.2.1.1, 0, 0), p.2.1.2, p.2.2))
            (S₁.answer (S₂.withSub X) n₁ s₁ p.2.2 (p.1, p.2.1)) := by
  intro n₂
  induction n₂ with
  | zero =>
    intro N s₁ s₂ g' t hN
    cases N with
    | zero =>
      have hn : n₁ = 0 := by
        rcases n₁ with _ | n₁
        · rfl
        · rw [Nat.succ_mul] at hN; omega
      subst hn
      simp [drive, answer, seq_finish, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    | succ N =>
      simp only [drive, seq_resume_zero, SPComp.bind_assoc, SPComp.pure_bind]
      congr 1; funext q; congr 1; funext r
      exact hC N s₁ r.1 r.2 q.1 (by omega)
  | succ n₂ ih =>
    intro N s₁ s₂ g' t hN
    cases N with
    | zero => omega
    | succ N =>
      simp only [drive, seq_resume_succ, SPComp.bind_assoc]
      congr 1; funext q; congr 1; funext r
      rcases r with ⟨s, g'' | o'⟩
      · simp only [Sum.elim_inl, SPComp.pure_bind]
        exact ih N s₁ s g'' q.1 (by omega)
      · simp only [Sum.elim_inr, drive, SPComp.pure_bind]
        exact hC N s₁ s o' q.1 (by omega)

/-- The run of `S₁` from a decision followed by the rest of the activation of the composite is
the rest of the activation of `S₁` over `S₂.withSub X`, when the fuel covers the calls left and
the run of `S₁` from an answer has this property. -/
theorem seqRun_drive_of (n₁ : ℕ)
    (hC : ∀ (N : ℕ) (s₁ : σ₁) (s₂ : σ₂) (o' : OM) (t : τ), n₁ * (S₂.fuel + 1) ≤ N + 1 →
      SPComp.bind (seqCont S₁ S₂ n₁ s₁ s₂ o') (fun r => (S₁.seq S₂).drive X N r.1 r.2 t) =
        SPComp.map (fun p => ((p.1, p.2.1.1, 0, 0), p.2.1.2, p.2.2))
          (S₁.answer (S₂.withSub X) n₁ s₁ o' (s₂, t)))
    (N : ℕ) (s₁ : σ₁) (s₂ : σ₂) (d : EM ⊕ O) (t : τ) (hN : n₁ * (S₂.fuel + 1) + S₂.fuel ≤ N) :
    SPComp.bind (seqRun S₁ S₂ n₁ s₁ s₂ d) (fun r => (S₁.seq S₂).drive X N r.1 r.2 t) =
      SPComp.map (fun p => ((p.1, p.2.1.1, 0, 0), p.2.1.2, p.2.2))
        (S₁.drive (S₂.withSub X) n₁ s₁ d (s₂, t)) := by
  rcases d with g | o
  · rw [seqRun_inl, drive_inl, withSub_step_start_drive]
    simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    congr 1; funext r
    rcases r with ⟨s, g' | o'⟩
    · simp only [Sum.elim_inl, SPComp.pure_bind]
      rw [seq_drive_inl_of S₁ S₂ X n₁ hC S₂.fuel N s₁ s g' t hN]
      simp only [SPComp.map]
    · simp only [Sum.elim_inr, drive, SPComp.pure_bind]
      have h := hC N s₁ s o' t (by omega)
      simp only [SPComp.map] at h
      exact h
  · cases n₁ <;> simp [seqRun, drive, SPComp.map, SPComp.pure_bind]

/-- The run of `S₁` from an answer followed by the rest of the activation of the composite is
the rest of the activation of `S₁` over `S₂.withSub X` from that answer. -/
theorem seqCont_drive : ∀ (n₁ N : ℕ) (s₁ : σ₁) (s₂ : σ₂) (o' : OM) (t : τ),
    n₁ * (S₂.fuel + 1) ≤ N + 1 →
      SPComp.bind (seqCont S₁ S₂ n₁ s₁ s₂ o') (fun r => (S₁.seq S₂).drive X N r.1 r.2 t) =
        SPComp.map (fun p => ((p.1, p.2.1.1, 0, 0), p.2.1.2, p.2.2))
          (S₁.answer (S₂.withSub X) n₁ s₁ o' (s₂, t)) := by
  intro n₁
  induction n₁ with
  | zero =>
    intro N s₁ s₂ o' t _
    cases N <;> simp [seqCont, answer, drive, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
  | succ n₁ ih =>
    intro N s₁ s₂ o' t hN
    rw [Nat.succ_mul] at hN
    simp only [seqCont, answer, SPComp.map, SPComp.bind_assoc]
    congr 1; funext q
    have h := seqRun_drive_of S₁ S₂ X n₁ ih N q.1 s₂ q.2 t (by omega)
    simp only [SPComp.map] at h
    exact h

/-- The run of `S₁` from a decision followed by the rest of the activation of the composite is
the rest of the activation of `S₁` over `S₂.withSub X`. -/
theorem seqRun_drive (n₁ N : ℕ) (s₁ : σ₁) (s₂ : σ₂) (d : EM ⊕ O) (t : τ)
    (hN : n₁ * (S₂.fuel + 1) + S₂.fuel ≤ N) :
    SPComp.bind (seqRun S₁ S₂ n₁ s₁ s₂ d) (fun r => (S₁.seq S₂).drive X N r.1 r.2 t) =
      SPComp.map (fun p => ((p.1, p.2.1.1, 0, 0), p.2.1.2, p.2.2))
        (S₁.drive (S₂.withSub X) n₁ s₁ d (s₂, t)) :=
  seqRun_drive_of S₁ S₂ X n₁ (seqCont_drive S₁ S₂ X n₁) N s₁ s₂ d t hN

/-- **A step of the composite.** A step of `S₁.seq S₂` over `X` is a step of `S₁` over
`S₂.withSub X`, with the counters of calls reset. -/
theorem seq_withSub_step (s₁ : σ₁) (s₂ : σ₂) (c : ℕ × ℕ) (t : τ) (e : E) :
    ((S₁.seq S₂).withSub X).step ((s₁, s₂, c), t) e =
      SPComp.map (fun p => (((p.1.1, p.1.2.1, 0, 0), p.1.2.2), p.2))
        ((S₁.withSub (S₂.withSub X)).step (s₁, (s₂, t)) e) := by
  have hN : S₁.fuel * (S₂.fuel + 1) + S₂.fuel ≤ (S₁.seq S₂).fuel := by
    change _ ≤ (S₁.fuel + 1) * (S₂.fuel + 1) - 1
    rw [Nat.succ_mul]; omega
  rw [withSub_step_start_drive, withSub_step_start_drive, seq_start]
  simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
  congr 1; funext r
  have h := seqRun_drive S₁ S₂ X S₁.fuel (S₁.seq S₂).fuel r.1 s₂ r.2 t hN
  rw [← SPComp.bind_assoc, h]
  simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]

/-- The composite over `X` and `S₁` over `S₂.withSub X` realize each other at distance `0`. -/
theorem realizes_seq_withSub :
    Realizes (S₁.withSub (S₂.withSub X)) ((S₁.seq S₂).withSub X) (fun _ _ => 0) := by
  refine realizes_zero_of_stepMap _ _ (fun p => ((p.1, p.2.1, 0, 0), p.2.2)) rfl ?_
  rintro ⟨s₁, s₂, t⟩ e
  rw [seq_withSub_step]

/-- The run of `S₁` from an outer output is that output, with the counters of calls reset. -/
theorem seqRun_inr (n : ℕ) (s₁ : σ₁) (s₂ : σ₂) (o : O) :
    seqRun S₁ S₂ n s₁ s₂ (.inr o) = SPComp.pure ((s₁, s₂, 0, 0), .inr o) := by
  cases n <;> rfl

/-- The relation on the states of the composite given by relations on the two states: related
states and equal counters of calls. -/
def seqRel (R₁ : σ₁ → σ₁ → Prop) (R₂ : σ₂ → σ₂ → Prop) (a b : σ₁ × σ₂ × ℕ × ℕ) : Prop :=
  R₁ a.1 b.1 ∧ R₂ a.2.1 b.2.1 ∧ a.2.2 = b.2.2

section SeqOpaque

variable {S₁ S₂} {V : PubView E O} {W : PubView EM OM} {U : PubView EG OG}
  {R₁ : σ₁ → σ₁ → Prop} {R₂ : σ₂ → σ₂ → Prop}

/-- The runs of `S₁` from decisions with equal public parts are coupled, when the runs of `S₁`
from answers with equal public parts are. -/
theorem seqRun_unwinding_of (h₂ : S₂.Unwinding W U R₂) (n : ℕ)
    (hC : ∀ s₁ s₁' s₂ s₂' o o', R₁ s₁ s₁' → R₂ s₂ s₂' → W.out o o' →
      rHoare eqPre (seqCont S₁ S₂ n s₁ s₂ o) (seqCont S₁ S₂ n s₁' s₂' o')
        (fun r h r' h' => h = h' ∧ seqRel R₁ R₂ r.1 r'.1 ∧ V.StepRel U r.2 r'.2))
    (s₁ s₁' : σ₁) (s₂ s₂' : σ₂) (d d' : EM ⊕ O) (hs₁ : R₁ s₁ s₁') (hs₂ : R₂ s₂ s₂')
    (hd : V.StepRel W d d') :
    rHoare eqPre (seqRun S₁ S₂ n s₁ s₂ d) (seqRun S₁ S₂ n s₁' s₂' d')
      (fun r h r' h' => h = h' ∧ seqRel R₁ R₂ r.1 r'.1 ∧ V.StepRel U r.2 r'.2) := by
  rcases d with g | o <;> rcases d' with g' | o'
  · rw [seqRun_inl, seqRun_inl]
    refine rHoare_bind (Ψ := fun r h r' h' => h = h' ∧ R₂ r.1 r'.1 ∧ W.StepRel U r.2 r'.2)
      (h₂.start s₂ s₂' g g' hs₂ hd) fun r r' => ?_
    refine rHoare_eqPre_and' (P := R₂ r.1 r'.1 ∧ W.StepRel U r.2 r'.2) fun hr => ?_
    obtain ⟨t, a | b⟩ := r <;> obtain ⟨t', a' | b'⟩ := r' <;>
      simp only [Sum.elim_inl, Sum.elim_inr]
    · exact rHoare_ret fun _ _ e => ⟨e, ⟨hs₁, hr.1, rfl⟩, hr.2⟩
    · exact hr.2.elim
    · exact hr.2.elim
    · exact hC _ _ _ _ _ _ hs₁ hr.1 hr.2
  · exact (hd : False).elim
  · exact (hd : False).elim
  · rw [seqRun_inr, seqRun_inr]
    exact rHoare_ret fun _ _ e => ⟨e, ⟨hs₁, hs₂, rfl⟩, hd⟩

/-- The runs of `S₁` from answers with equal public parts are coupled. -/
theorem seqCont_unwinding (h₁ : S₁.Unwinding V W R₁) (h₂ : S₂.Unwinding W U R₂) :
    ∀ (n : ℕ) (s₁ s₁' : σ₁) (s₂ s₂' : σ₂) (o o' : OM), R₁ s₁ s₁' → R₂ s₂ s₂' → W.out o o' →
      rHoare eqPre (seqCont S₁ S₂ n s₁ s₂ o) (seqCont S₁ S₂ n s₁' s₂' o')
        (fun r h r' h' => h = h' ∧ seqRel R₁ R₂ r.1 r'.1 ∧ V.StepRel U r.2 r'.2) := by
  intro n
  induction n with
  | zero =>
    intro s₁ s₁' s₂ s₂' o o' hs₁ hs₂ ho
    simp only [seqCont]
    refine rHoare_bind (Ψ := fun r h r' h' => h = h' ∧ R₁ r.1 r'.1 ∧ V.out r.2 r'.2)
      (h₁.finish s₁ s₁' o o' hs₁ ho) fun r r' => ?_
    exact rHoare_eqPre_and' (P := R₁ r.1 r'.1 ∧ V.out r.2 r'.2) fun hr =>
      rHoare_ret fun _ _ e => ⟨e, ⟨hr.1, hs₂, rfl⟩, hr.2⟩
  | succ n ih =>
    intro s₁ s₁' s₂ s₂' o o' hs₁ hs₂ ho
    simp only [seqCont]
    refine rHoare_bind (Ψ := fun r h r' h' => h = h' ∧ R₁ r.1 r'.1 ∧ V.StepRel W r.2 r'.2)
      (h₁.resume s₁ s₁' o o' hs₁ ho) fun r r' => ?_
    exact rHoare_eqPre_and' (P := R₁ r.1 r'.1 ∧ V.StepRel W r.2 r'.2) fun hr =>
      seqRun_unwinding_of h₂ n ih _ _ _ _ _ _ hr.1 hs₂ hr.2

/-- The composite of two simulators with unwinding relations has the unwinding relation
`seqRel` of the two. -/
theorem Unwinding.seq (h₁ : S₁.Unwinding V W R₁) (h₂ : S₂.Unwinding W U R₂) :
    (S₁.seq S₂).Unwinding V U (seqRel R₁ R₂) where
  init := ⟨h₁.init, h₂.init, rfl⟩
  start := by
    rintro ⟨s₁, s₂, c⟩ ⟨s₁', s₂', c'⟩ e e' ⟨hs₁, hs₂, hc⟩ he
    simp only [seq_start]
    refine rHoare_bind (Ψ := fun r h r' h' => h = h' ∧ R₁ r.1 r'.1 ∧ V.StepRel W r.2 r'.2)
      (h₁.start s₁ s₁' e e' hs₁ he) fun r r' => ?_
    exact rHoare_eqPre_and' (P := R₁ r.1 r'.1 ∧ V.StepRel W r.2 r'.2) fun hr =>
      seqRun_unwinding_of h₂ _ (seqCont_unwinding h₁ h₂ _) _ _ _ _ _ _ hr.1 hs₂ hr.2
  resume := by
    rintro ⟨s₁, s₂, n₁, n₂⟩ ⟨s₁', s₂', n₁', n₂'⟩ o o' ⟨hs₁, hs₂, hc⟩ ho
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    cases n₂ with
    | zero =>
      simp only [seq_resume_zero]
      refine rHoare_bind (Ψ := fun r h r' h' => h = h' ∧ R₂ r.1 r'.1 ∧ W.out r.2 r'.2)
        (h₂.finish s₂ s₂' o o' hs₂ ho) fun r r' => ?_
      exact rHoare_eqPre_and' (P := R₂ r.1 r'.1 ∧ W.out r.2 r'.2) fun hr =>
        seqCont_unwinding h₁ h₂ _ _ _ _ _ _ _ hs₁ hr.1 hr.2
    | succ n₂ =>
      simp only [seq_resume_succ]
      refine rHoare_bind (Ψ := fun r h r' h' => h = h' ∧ R₂ r.1 r'.1 ∧ W.StepRel U r.2 r'.2)
        (h₂.resume s₂ s₂' o o' hs₂ ho) fun r r' => ?_
      refine rHoare_eqPre_and' (P := R₂ r.1 r'.1 ∧ W.StepRel U r.2 r'.2) fun hr => ?_
      obtain ⟨t, a | b⟩ := r <;> obtain ⟨t', a' | b'⟩ := r' <;>
        simp only [Sum.elim_inl, Sum.elim_inr]
      · exact rHoare_ret fun _ _ e => ⟨e, ⟨hs₁, hr.1, rfl⟩, hr.2⟩
      · exact hr.2.elim
      · exact hr.2.elim
      · exact seqCont_unwinding h₁ h₂ _ _ _ _ _ _ _ hs₁ hr.1 hr.2
  finish := by
    rintro ⟨s₁, s₂, c⟩ ⟨s₁', s₂', c'⟩ o o' ⟨hs₁, hs₂, hc⟩ ho
    simp only [seq_finish]
    refine rHoare_bind (Ψ := fun r h r' h' => h = h' ∧ R₂ r.1 r'.1 ∧ W.out r.2 r'.2)
      (h₂.finish s₂ s₂' o o' hs₂ ho) fun r r' => ?_
    refine rHoare_eqPre_and' (P := R₂ r.1 r'.1 ∧ W.out r.2 r'.2) fun hr => ?_
    refine rHoare_bind (Ψ := fun q h q' h' => h = h' ∧ R₁ q.1 q'.1 ∧ V.out q.2 q'.2)
      (h₁.finish s₁ s₁' r.2 r'.2 hs₁ hr.2) fun q q' => ?_
    exact rHoare_eqPre_and' (P := R₁ q.1 q'.1 ∧ V.out q.2 q'.2) fun hq =>
      rHoare_ret fun _ _ e => ⟨e, ⟨hq.1, hr.1, rfl⟩, hq.2⟩

/-- **Opacity of the composite**: the composite of two opaque simulators is opaque. -/
theorem Opaque.seq (h₁ : S₁.Opaque V W) (h₂ : S₂.Opaque W U) : (S₁.seq S₂).Opaque V U := by
  obtain ⟨R₁, hR₁⟩ := h₁
  obtain ⟨R₂, hR₂⟩ := h₂
  exact ⟨_, hR₁.seq hR₂⟩

end SeqOpaque

end MultiHybrid

end Seq

/-! ## Realization behind a simulator on the adversary port -/

/-- `R` realizes the heap-independent system `I` behind the simulator `S` with bound
`bound`: every step of `I` is a pure computation, and `R` realizes `S` running with `I`. -/
def RealizesSimPure {τ υ E O EG OG : Type} {V : PubView E O} {W : PubView EG OG}
    (R : Sys τ E O) (I : Sys υ EG OG) (S : Simulator E O EG OG V W)
    (bound : (ζ : Type) → Env (Strat ζ E O) ζ → ℝ≥0∞) : Prop :=
  (∀ t e, SPComp.IsPure (I.step t e)) ∧ RealizesSim R I S bound

section AdvPort

variable {σ σ₁ σ₂ σ₁₂ σA τ τρ τG τF : Type}
  {EF OF EH OH EA OA EA' OA' EA'' OA'' EB OB : Type}

/-- `ρ` realizes `F` behind the simulator `S` on the adversary port, the honest port forwarded,
with bound `b`: the steps of `F` are heap-independent, and `ρ` realizes `F` behind
`(idSim EH OH).tensor S`, for `S` opaque from `WA` to `VA`. The steps of systems, simulators
and environments are computations on one heap; an ideal system that writes the heap gives the
simulator and the environment a channel beside its two ports (`heapSim_realizes`), which
heap-independence of `F` excludes. -/
def UCRealizes {VA : PubView EA OA} {WA : PubView EA' OA'} (VH : PubView EH OH)
    (ρ : Sys τρ (EH ⊕ EA) (OH ⊕ OA)) (F : Sys τF (EH ⊕ EA') (OH ⊕ OA'))
    (S : MultiHybrid σ₁ EA OA EA' OA') (hS : S.Opaque VA WA)
    (b : (ζ : Type) → Env (Strat ζ (EH ⊕ EA) (OH ⊕ OA)) ζ → ℝ≥0∞) : Prop :=
  RealizesSimPure ρ F (Simulator.tensor (idSim EH OH) S (idSim_opaque VH) hS) b

/-- The ideal system of a realization behind a simulator on the adversary port is
heap-independent. -/
theorem UCRealizes.isPure {VA : PubView EA OA} {WA : PubView EA' OA'} {VH : PubView EH OH}
    {ρ : Sys τρ (EH ⊕ EA) (OH ⊕ OA)} {F : Sys τF (EH ⊕ EA') (OH ⊕ OA')}
    {S : MultiHybrid σ₁ EA OA EA' OA'} {hS : S.Opaque VA WA}
    {b : (ζ : Type) → Env (Strat ζ (EH ⊕ EA) (OH ⊕ OA)) ζ → ℝ≥0∞}
    (h : UCRealizes VH ρ F S hS b) (t : τF) (e : EH ⊕ EA') : SPComp.IsPure (F.step t e) :=
  h.1 t e

/-- A realization behind a simulator on the adversary port is a realization behind the
simulator that forwards the honest port. -/
theorem UCRealizes.realizesSim {VA : PubView EA OA} {WA : PubView EA' OA'} {VH : PubView EH OH}
    {ρ : Sys τρ (EH ⊕ EA) (OH ⊕ OA)} {F : Sys τF (EH ⊕ EA') (OH ⊕ OA')}
    {S : MultiHybrid σ₁ EA OA EA' OA'} {hS : S.Opaque VA WA}
    {b : (ζ : Type) → Env (Strat ζ (EH ⊕ EA) (OH ⊕ OA)) ζ → ℝ≥0∞}
    (h : UCRealizes VH ρ F S hS b) :
    RealizesSim ρ F (Simulator.tensor (idSim EH OH) S (idSim_opaque VH) hS) b :=
  h.2

/-- A step of `(idSim EH OH).tensor S` over `K` on an honest event is the step of the honest
port of `K`; the state of `S` does not change. -/
theorem tensor_idSim_withSub_step_inl (S : MultiHybrid σ₁ EA OA EA' OA')
    (K : Sys τ (EH ⊕ EA') (OH ⊕ OA')) (KL : Sys τ EH OH)
    (hL : ∀ t h, K.step t (.inl h) = SPComp.map (fun q => (q.1, .inl q.2)) (KL.step t h))
    (u : Unit) (s : σ₁) (t : τ) (h : EH) :
    (((idSim EH OH).tensor S).withSub K).step ((u, s), t) (.inl h) =
      SPComp.map (fun q => (((u, s), q.1), .inl q.2)) (KL.step t h) := by
  rw [tensor_withSub_step_inl _ _ K KL hL, idSim_stepFuel]
  simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]

/-- The tensor of two forwarding simulators over `K` is realized by `K` at distance `0`. -/
theorem realizes_tensor_idSim_withSub (K : Sys τ (EH ⊕ EA) (OH ⊕ OA)) :
    Realizes K (((idSim EH OH).tensor (idSim EA OA)).withSub K) (fun _ _ => 0) := by
  refine realizes_zero_of_stepMap _ _ (fun t => (((), ()), t)) rfl ?_
  rintro t (e | e) <;>
    simp only [withSub, tensor, idSim, drive, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind,
      Sum.elim_inl, Sum.elim_inr, Sum.map_inl, max_self] <;>
    congr 1 <;> funext a <;> rcases a with ⟨t', o | o⟩ <;> simp [SPComp.pure_bind]

/-- **Reflexivity.** A heap-independent `F` realizes `F` behind the forwarding simulator, at
distance `0`. -/
theorem UCRealizes.refl (VH : PubView EH OH) (VA : PubView EA OA)
    (F : Sys τF (EH ⊕ EA) (OH ⊕ OA)) (hF : ∀ t e, SPComp.IsPure (F.step t e)) :
    UCRealizes VH F F (idSim EA OA) (idSim_opaque VA) (fun _ _ => 0) :=
  ⟨hF, realizes_tensor_idSim_withSub F⟩

/-- **Transitivity, composite simulator** (composition lemma). If `ρ` realizes `G` behind `S₁`
with bound `b₁` and `G` realizes `F` behind `S₂` with bound `b₂`, then `ρ` realizes `F` behind
the composite of the two extended simulators, with bound `b₁` plus `b₂` at the environment
reduced through `(idSim EH OH).tensor S₁`. -/
theorem UCRealizes.trans_chain {VH : PubView EH OH} {VA : PubView EA OA}
    {WA : PubView EA' OA'} {UA : PubView EA'' OA''}
    {ρ : Sys τρ (EH ⊕ EA) (OH ⊕ OA)} {G : Sys τG (EH ⊕ EA') (OH ⊕ OA')}
    {F : Sys τF (EH ⊕ EA'') (OH ⊕ OA'')}
    (S₁ : MultiHybrid σ₁ EA OA EA' OA') (hS₁ : S₁.Opaque VA WA)
    (S₂ : MultiHybrid σ₂ EA' OA' EA'' OA'') (hS₂ : S₂.Opaque WA UA)
    (idle : EH ⊕ EA') {oG oF : OH ⊕ OA'} (hG : IdleAt G idle oG)
    (hF : IdleAt (((idSim EH OH).tensor S₂).withSub F) idle oF)
    {b₁ : (ζ : Type) → Env (Strat ζ (EH ⊕ EA) (OH ⊕ OA)) ζ → ℝ≥0∞}
    {b₂ : (ζ : Type) → Env (Strat ζ (EH ⊕ EA') (OH ⊕ OA')) ζ → ℝ≥0∞}
    (h₁ : UCRealizes VH ρ G S₁ hS₁ b₁) (h₂ : UCRealizes VH G F S₂ hS₂ b₂) :
    RealizesSim ρ F
      ((Simulator.tensor (idSim EH OH) S₁ (idSim_opaque VH) hS₁).comp
        (Simulator.tensor (idSim EH OH) S₂ (idSim_opaque VH) hS₂))
      (fun ζ Z => b₁ ζ Z + b₂ (RState (Unit × σ₁) ζ (EH ⊕ EA') (OH ⊕ OA))
        (((idSim EH OH).tensor S₁).reduceEnv idle Z)) :=
  RealizesSim.compose_ofMultiHybrid _ _ _ idle oG oF hG hF h₁.2 h₂.2

/-- `S₁₂` is a composite of `S₁` and `S₂` beside the forwarded port `(EH, OH)`: over every
subroutine that answers each event on its port, the two extended simulators in sequence are
realized by the extension of `S₁₂` at distance `0`. -/
def FwdComp (EH OH : Type) (S₁ : MultiHybrid σ₁ EA OA EA' OA')
    (S₂ : MultiHybrid σ₂ EA' OA' EA'' OA'') (S₁₂ : MultiHybrid σ₁₂ EA OA EA'' OA'') : Prop :=
  ∀ {τ : Type} (K : Sys τ (EH ⊕ EA'') (OH ⊕ OA'')), K.PortTyped →
    Realizes (((idSim EH OH).tensor S₁).withSub (((idSim EH OH).tensor S₂).withSub K))
      (((idSim EH OH).tensor S₁₂).withSub K) (fun _ _ => 0)

/-- The forwarding simulator and `S` have the composite `S`. -/
theorem FwdComp.idSim_left (EH OH : Type) (S : MultiHybrid σ₁ EA OA EA' OA') :
    FwdComp EH OH (idSim EA OA) S S :=
  fun _ _ ζ => (realizes_tensor_idSim_withSub _ ζ).symm

/-- A step of `(idSim EH OH).tensor S` over `K` on an adversary event is the step of `S` over
the adversary port of `K`. -/
theorem tensor_idSim_withSub_step_inr (S : MultiHybrid σ₁ EA OA EA' OA')
    (K : Sys τ (EH ⊕ EA') (OH ⊕ OA')) (KR : Sys τ EA' OA')
    (hR : ∀ t e, K.step t (.inr e) = SPComp.map (fun q => (q.1, .inr q.2)) (KR.step t e))
    (u : Unit) (s : σ₁) (t : τ) (e : EA) :
    (((idSim EH OH).tensor S).withSub K).step ((u, s), t) (.inr e) =
      SPComp.map (fun q => (((u, q.1.1), q.1.2), .inr q.2)) ((S.withSub KR).step (s, t) e) := by
  rw [tensor_withSub_step_inr _ _ K KR hR]
  have hmax : max (idSim EH OH).fuel S.fuel = S.fuel := Nat.zero_max _
  rw [hmax]
  rfl

/-- The composite `S₁.seq S₂` is a composite of `S₁` and `S₂` beside every forwarded port. -/
theorem fwdComp_seq (EH OH : Type) (S₁ : MultiHybrid σ₁ EA OA EA' OA')
    (S₂ : MultiHybrid σ₂ EA' OA' EA'' OA'') : FwdComp EH OH S₁ S₂ (S₁.seq S₂) := by
  rintro τ K ⟨KL, KR, hL, hR⟩
  let KL' : Sys ((Unit × σ₂) × τ) EH OH :=
    ⟨(((), S₂.init), K.init), fun p h => SPComp.map (fun q => ((p.1, q.1), q.2)) (KL.step p.2 h)⟩
  let KR' : Sys ((Unit × σ₂) × τ) EA' OA' :=
    ⟨(((), S₂.init), K.init), fun p g => SPComp.map (fun q => (((p.1.1, q.1.1), q.1.2), q.2))
      ((S₂.withSub KR).step (p.1.2, p.2) g)⟩
  have hL' : ∀ p h, (((idSim EH OH).tensor S₂).withSub K).step p (.inl h) =
      SPComp.map (fun q => (q.1, .inl q.2)) (KL'.step p h) := by
    rintro ⟨⟨u, s⟩, t⟩ h
    rw [tensor_idSim_withSub_step_inl S₂ K KL hL]
    simp [KL', SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
  have hR' : ∀ p g, (((idSim EH OH).tensor S₂).withSub K).step p (.inr g) =
      SPComp.map (fun q => (q.1, .inr q.2)) (KR'.step p g) := by
    rintro ⟨⟨u, s⟩, t⟩ g
    rw [tensor_idSim_withSub_step_inr S₂ K KR hR]
    simp [KR', SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
  refine realizes_zero_of_stepMap _ _ (fun p => (((), (p.1.2, p.2.1.2, 0, 0)), p.2.2)) rfl ?_
  rintro ⟨⟨u, s₁⟩, ⟨u', s₂⟩, t⟩ (h | e)
  · dsimp only
    rw [tensor_idSim_withSub_step_inl S₁ _ KL' hL',
      tensor_idSim_withSub_step_inl (S₁.seq S₂) K KL hL]
    simp [KL', SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
  · dsimp only
    have hm := withSub_stepMap S₁ (X := KR') (Y := S₂.withSub KR) (fun p => (p.1.2, p.2))
      (fun p g => by simp [KR', SPComp.map, SPComp.bind_assoc, SPComp.pure_bind])
      (s₁, ((u', s₂), t)) e
    rw [tensor_idSim_withSub_step_inr S₁ _ KR' hR',
      tensor_idSim_withSub_step_inr (S₁.seq S₂) K KR hR, seq_withSub_step, ← hm]
    simp [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]

/-- Two opaque simulators on consecutive adversary ports have an opaque composite beside every
forwarded port: `S₁.seq S₂`. -/
theorem MultiHybrid.exists_fwdComp (EH OH : Type) {VA : PubView EA OA} {WA : PubView EA' OA'}
    {UA : PubView EA'' OA''} (S₁ : MultiHybrid σ₁ EA OA EA' OA') (hS₁ : S₁.Opaque VA WA)
    (S₂ : MultiHybrid σ₂ EA' OA' EA'' OA'') (hS₂ : S₂.Opaque WA UA) :
    ∃ (σ₁₂ : Type) (S₁₂ : MultiHybrid σ₁₂ EA OA EA'' OA''),
      S₁₂.Opaque VA UA ∧ FwdComp EH OH S₁ S₂ S₁₂ :=
  ⟨_, S₁.seq S₂, hS₁.seq hS₂, fwdComp_seq EH OH S₁ S₂⟩

/-- **Transitivity** (composition lemma; Barbosa et al., Lemma 6.1). If `ρ` realizes `G`
behind `S₁` with bound `b₁` and `G` realizes `F` behind `S₂` with bound `b₂`, then `ρ` realizes
`F` behind a composite `S₁₂` of `S₁` and `S₂`, with bound `b₁` plus `b₂` at the environment
reduced through `(idSim EH OH).tensor S₁`. -/
theorem UCRealizes.trans {VH : PubView EH OH} {VA : PubView EA OA}
    {WA : PubView EA' OA'} {UA : PubView EA'' OA''}
    {ρ : Sys τρ (EH ⊕ EA) (OH ⊕ OA)} {G : Sys τG (EH ⊕ EA') (OH ⊕ OA')}
    {F : Sys τF (EH ⊕ EA'') (OH ⊕ OA'')} (hFp : F.PortTyped)
    (S₁ : MultiHybrid σ₁ EA OA EA' OA') (hS₁ : S₁.Opaque VA WA)
    (S₂ : MultiHybrid σ₂ EA' OA' EA'' OA'') (hS₂ : S₂.Opaque WA UA)
    (S₁₂ : MultiHybrid σ₁₂ EA OA EA'' OA'') (hS₁₂ : S₁₂.Opaque VA UA)
    (hc : FwdComp EH OH S₁ S₂ S₁₂)
    (idle : EH ⊕ EA') {oG oF : OH ⊕ OA'} (hG : IdleAt G idle oG)
    (hF : IdleAt (((idSim EH OH).tensor S₂).withSub F) idle oF)
    {b₁ : (ζ : Type) → Env (Strat ζ (EH ⊕ EA) (OH ⊕ OA)) ζ → ℝ≥0∞}
    {b₂ : (ζ : Type) → Env (Strat ζ (EH ⊕ EA') (OH ⊕ OA')) ζ → ℝ≥0∞}
    (h₁ : UCRealizes VH ρ G S₁ hS₁ b₁) (h₂ : UCRealizes VH G F S₂ hS₂ b₂) :
    UCRealizes VH ρ F S₁₂ hS₁₂
      (fun ζ Z => b₁ ζ Z + b₂ (RState (Unit × σ₁) ζ (EH ⊕ EA') (OH ⊕ OA))
        (((idSim EH OH).tensor S₁).reduceEnv idle Z)) := by
  have h := UCRealizes.trans_chain S₁ hS₁ S₂ hS₂ idle hG hF h₁ h₂
  have h0 := hc F hFp
  exact ⟨h₂.1, fun ζ => ((h ζ).triangle (h0 ζ)).mono fun _ => by simp⟩

/-- **An adversary on the adversary port, composite form** (composition lemma). If `ρ` realizes
`F` behind `S` with bound `b`, then `ρ` with the adversary `A` attached to its adversary port
realizes `F` behind `S` with `A` attached, with bound `b` at the environment reduced through
`(idSim EH OH).tensor A`. -/
theorem UCRealizes.attach_chain {VH : PubView EH OH} {VA : PubView EA OA}
    {WA : PubView EA' OA'} {ρ : Sys τρ (EH ⊕ EA) (OH ⊕ OA)}
    {F : Sys τF (EH ⊕ EA') (OH ⊕ OA')} (S : MultiHybrid σ₁ EA OA EA' OA')
    (hS : S.Opaque VA WA) (A : MultiHybrid σA EB OB EA OA)
    (idle : EH ⊕ EA) {oρ oF : OH ⊕ OA} (hρ : IdleAt ρ idle oρ)
    (hF : IdleAt (((idSim EH OH).tensor S).withSub F) idle oF)
    {b : (ζ : Type) → Env (Strat ζ (EH ⊕ EA) (OH ⊕ OA)) ζ → ℝ≥0∞}
    (h : UCRealizes VH ρ F S hS b) :
    Realizes (((idSim EH OH).tensor A).withSub ρ)
      (((idSim EH OH).tensor A).withSub (((idSim EH OH).tensor S).withSub F))
      (fun ζ Z => b (RState (Unit × σA) ζ (EH ⊕ EA) (OH ⊕ OB))
        (((idSim EH OH).tensor A).reduceEnv idle Z)) := by
  intro ζ Z
  have ha := MultiHybrid.adv_withSub ((idSim EH OH).tensor A) idle oρ oF ρ
    (((idSim EH OH).tensor S).withSub F) hρ hF Z
  unfold adv at ha
  change Env.gap _ _ Z ≤ _
  rw [ha]
  exact h.2 _ _

/-- **An adversary on the adversary port** (composition lemma; Barbosa et al., Theorem 6.2,
first part). If `ρ` realizes `F` behind `S` with bound `b`, then `ρ` with the adversary `A`
attached realizes `F` behind a composite `AS` of `A` and `S`, with bound `b` at the environment
reduced through `(idSim EH OH).tensor A`. -/
theorem UCRealizes.attach {VH : PubView EH OH} {VA : PubView EA OA}
    {WA : PubView EA' OA'} {VB : PubView EB OB} {ρ : Sys τρ (EH ⊕ EA) (OH ⊕ OA)}
    {F : Sys τF (EH ⊕ EA') (OH ⊕ OA')} (hFp : F.PortTyped) (S : MultiHybrid σ₁ EA OA EA' OA')
    (hS : S.Opaque VA WA) (A : MultiHybrid σA EB OB EA OA)
    (AS : MultiHybrid σ₁₂ EB OB EA' OA') (hAS : AS.Opaque VB WA) (hc : FwdComp EH OH A S AS)
    (idle : EH ⊕ EA) {oρ oF : OH ⊕ OA} (hρ : IdleAt ρ idle oρ)
    (hF : IdleAt (((idSim EH OH).tensor S).withSub F) idle oF)
    {b : (ζ : Type) → Env (Strat ζ (EH ⊕ EA) (OH ⊕ OA)) ζ → ℝ≥0∞}
    (h : UCRealizes VH ρ F S hS b) :
    UCRealizes VH (((idSim EH OH).tensor A).withSub ρ) F AS hAS
      (fun ζ Z => b (RState (Unit × σA) ζ (EH ⊕ EA) (OH ⊕ OB))
        (((idSim EH OH).tensor A).reduceEnv idle Z)) := by
  have h₁ := UCRealizes.attach_chain S hS A idle hρ hF h
  have h0 := hc F hFp
  exact ⟨h.1, fun ζ => ((h₁ ζ).triangle (h0 ζ)).mono fun _ => by simp⟩

/-- **The forwarding adversary** (composition lemma; Barbosa et al., Theorem 6.2, second
part). A realization of `F` by `ρ` with the forwarding adversary attached is a realization by
`ρ`, with the same simulator and bound. -/
theorem UCRealizes.of_attach_idSim {VH : PubView EH OH} {VA : PubView EA OA}
    {WA : PubView EA' OA'} {ρ : Sys τρ (EH ⊕ EA) (OH ⊕ OA)}
    {F : Sys τF (EH ⊕ EA') (OH ⊕ OA')} (S : MultiHybrid σ₁ EA OA EA' OA')
    (hS : S.Opaque VA WA) {b : (ζ : Type) → Env (Strat ζ (EH ⊕ EA) (OH ⊕ OA)) ζ → ℝ≥0∞}
    (h : UCRealizes VH (((idSim EH OH).tensor (idSim EA OA)).withSub ρ) F S hS b) :
    UCRealizes VH ρ F S hS b :=
  ⟨h.1, fun ζ => ((realizes_tensor_idSim_withSub ρ ζ).triangle (h.2 ζ)).mono fun _ => by simp⟩

/-- **Composition, composite simulator** (composition lemma). `RealizesSim.modular` with the
realization of `F` by the hybrid protocol behind a simulator `S'` on the adversary port. -/
theorem UCRealizes.comp_chain {VF : PubView EF OF} {VH : PubView EH OH} {VA : PubView EA OA}
    {WA : PubView EA' OA'} {UA : PubView EA'' OA''}
    (πH : MultiHybrid σ EF OF EH OH) (S : MultiHybrid σ₁ EA OA EA' OA') (hS : S.Opaque VA WA)
    (S' : MultiHybrid σ₂ EA' OA' EA'' OA'') (hS' : S'.Opaque WA UA)
    (ρ : Sys τρ (EH ⊕ EA) (OH ⊕ OA)) (G : Sys τG (EH ⊕ EA') (OH ⊕ OA')) (hG : G.PortTyped)
    (F : Sys τF (EF ⊕ EA'') (OF ⊕ OA''))
    (idle : EH ⊕ EA) (idleG : EH ⊕ EA') (idle' : EF ⊕ EA')
    (hρI : ∃ o, IdleAt ρ idle o)
    (hGI : ∃ o, IdleAt (((idSim EH OH).tensor S).withSub G) idle o)
    (hπGI : ∃ o, IdleAt ((πH.tensor (idSim EA' OA')).withSub G) idle' o)
    (hFI : ∃ o, IdleAt (((idSim EF OF).tensor S').withSub F) idle' o)
    {bρ : (ζ : Type) → Env (Strat ζ (EH ⊕ EA) (OH ⊕ OA)) ζ → ℝ≥0∞}
    {bF : (ζ : Type) → Env (Strat ζ (EF ⊕ EA') (OF ⊕ OA')) ζ → ℝ≥0∞}
    (hρ : UCRealizes VH ρ G S hS bρ)
    (hF : UCRealizes VF ((πH.tensor (idSim EA' OA')).withSub G) F S' hS' bF) :
    RealizesSim ((πH.tensor (idSim EA OA)).withSub ρ) F
      ((Simulator.ofMultiHybrid (extendFwd EF OF S) (hS.extendFwd VF)).comp
        (Simulator.tensor (idSim EF OF) S' (idSim_opaque VF) hS'))
      (fun ζ Z => bρ (RState (σ × Unit) ζ (EH ⊕ EA) (OF ⊕ OA))
          ((πH.tensor (idSim EA OA)).reduceEnv idle Z) +
        bF (RState (Unit × σ₁) ζ (EF ⊕ EA') (OF ⊕ OA))
          ((extendFwd EF OF S).reduceEnv idle' Z)) :=
  RealizesSim.modular πH S hS ρ G hG F _ idle idleG idle' hρI hGI hπGI hFI hρ.2 hF.2

/-- **Composition** (composition lemma; Barbosa et al., Theorem 6.3). Let `πH` be a protocol
with outer port `(EF, OF)` that uses the honest port of its subroutine and forwards the
adversary port. If `ρ` realizes `G` behind `S` with bound `bρ` and `πH` over `G` realizes `F`
behind `S'` with bound `bF`, then `πH` over `ρ` realizes `F` behind a composite `SS'` of `S`
and `S'`, with bound `bρ` at the environment reduced through the protocol plus `bF` at the
environment reduced through `extendFwd EF OF S`. -/
theorem UCRealizes.comp {VF : PubView EF OF} {VH : PubView EH OH} {VA : PubView EA OA}
    {WA : PubView EA' OA'} {UA : PubView EA'' OA''}
    (πH : MultiHybrid σ EF OF EH OH) (S : MultiHybrid σ₁ EA OA EA' OA') (hS : S.Opaque VA WA)
    (S' : MultiHybrid σ₂ EA' OA' EA'' OA'') (hS' : S'.Opaque WA UA)
    (SS' : MultiHybrid σ₁₂ EA OA EA'' OA'') (hSS' : SS'.Opaque VA UA)
    (hc : FwdComp EF OF S S' SS')
    (ρ : Sys τρ (EH ⊕ EA) (OH ⊕ OA)) (G : Sys τG (EH ⊕ EA') (OH ⊕ OA')) (hG : G.PortTyped)
    (F : Sys τF (EF ⊕ EA'') (OF ⊕ OA'')) (hFp : F.PortTyped)
    (idle : EH ⊕ EA) (idleG : EH ⊕ EA') (idle' : EF ⊕ EA')
    (hρI : ∃ o, IdleAt ρ idle o)
    (hGI : ∃ o, IdleAt (((idSim EH OH).tensor S).withSub G) idle o)
    (hπGI : ∃ o, IdleAt ((πH.tensor (idSim EA' OA')).withSub G) idle' o)
    (hFI : ∃ o, IdleAt (((idSim EF OF).tensor S').withSub F) idle' o)
    {bρ : (ζ : Type) → Env (Strat ζ (EH ⊕ EA) (OH ⊕ OA)) ζ → ℝ≥0∞}
    {bF : (ζ : Type) → Env (Strat ζ (EF ⊕ EA') (OF ⊕ OA')) ζ → ℝ≥0∞}
    (hρ : UCRealizes VH ρ G S hS bρ)
    (hF : UCRealizes VF ((πH.tensor (idSim EA' OA')).withSub G) F S' hS' bF) :
    UCRealizes VF ((πH.tensor (idSim EA OA)).withSub ρ) F SS' hSS'
      (fun ζ Z => bρ (RState (σ × Unit) ζ (EH ⊕ EA) (OF ⊕ OA))
          ((πH.tensor (idSim EA OA)).reduceEnv idle Z) +
        bF (RState (Unit × σ₁) ζ (EF ⊕ EA') (OF ⊕ OA))
          ((extendFwd EF OF S).reduceEnv idle' Z)) := by
  have h := UCRealizes.comp_chain πH S hS S' hS' ρ G hG F idle idleG idle' hρI hGI hπGI hFI
    hρ hF
  have h0 := hc F hFp
  exact ⟨hF.1, fun ζ => ((h ζ).triangle (h0 ζ)).mono fun _ => by simp⟩

/-- **Transitivity at the composite simulator** (composition lemma; Barbosa et al.,
Lemma 6.1). If `ρ` realizes `G` behind `S₁` with bound `b₁` and `G` realizes `F` behind `S₂`
with bound `b₂`, then `ρ` realizes `F` behind `S₁.seq S₂`, with bound `b₁` plus `b₂` at the
environment reduced through `(idSim EH OH).tensor S₁`. -/
theorem UCRealizes.trans_seq {VH : PubView EH OH} {VA : PubView EA OA}
    {WA : PubView EA' OA'} {UA : PubView EA'' OA''}
    {ρ : Sys τρ (EH ⊕ EA) (OH ⊕ OA)} {G : Sys τG (EH ⊕ EA') (OH ⊕ OA')}
    {F : Sys τF (EH ⊕ EA'') (OH ⊕ OA'')} (hFp : F.PortTyped)
    (S₁ : MultiHybrid σ₁ EA OA EA' OA') (hS₁ : S₁.Opaque VA WA)
    (S₂ : MultiHybrid σ₂ EA' OA' EA'' OA'') (hS₂ : S₂.Opaque WA UA)
    (idle : EH ⊕ EA') {oG oF : OH ⊕ OA'} (hG : IdleAt G idle oG)
    (hF : IdleAt (((idSim EH OH).tensor S₂).withSub F) idle oF)
    {b₁ : (ζ : Type) → Env (Strat ζ (EH ⊕ EA) (OH ⊕ OA)) ζ → ℝ≥0∞}
    {b₂ : (ζ : Type) → Env (Strat ζ (EH ⊕ EA') (OH ⊕ OA')) ζ → ℝ≥0∞}
    (h₁ : UCRealizes VH ρ G S₁ hS₁ b₁) (h₂ : UCRealizes VH G F S₂ hS₂ b₂) :
    UCRealizes VH ρ F (S₁.seq S₂) (hS₁.seq hS₂)
      (fun ζ Z => b₁ ζ Z + b₂ (RState (Unit × σ₁) ζ (EH ⊕ EA') (OH ⊕ OA))
        (((idSim EH OH).tensor S₁).reduceEnv idle Z)) :=
  UCRealizes.trans hFp S₁ hS₁ S₂ hS₂ (S₁.seq S₂) (hS₁.seq hS₂) (fwdComp_seq EH OH S₁ S₂) idle
    hG hF h₁ h₂

/-- **An opaque adversary on the adversary port** (composition lemma; Barbosa et al.,
Theorem 6.2, first part). If `ρ` realizes `F` behind `S` with bound `b`, then `ρ` with the opaque
adversary `A` attached realizes `F` behind `A.seq S`, with bound `b` at the environment reduced
through `(idSim EH OH).tensor A`. -/
theorem UCRealizes.attach_seq {VH : PubView EH OH} {VA : PubView EA OA}
    {WA : PubView EA' OA'} {VB : PubView EB OB} {ρ : Sys τρ (EH ⊕ EA) (OH ⊕ OA)}
    {F : Sys τF (EH ⊕ EA') (OH ⊕ OA')} (hFp : F.PortTyped) (S : MultiHybrid σ₁ EA OA EA' OA')
    (hS : S.Opaque VA WA) (A : MultiHybrid σA EB OB EA OA) (hA : A.Opaque VB VA)
    (idle : EH ⊕ EA) {oρ oF : OH ⊕ OA} (hρ : IdleAt ρ idle oρ)
    (hF : IdleAt (((idSim EH OH).tensor S).withSub F) idle oF)
    {b : (ζ : Type) → Env (Strat ζ (EH ⊕ EA) (OH ⊕ OA)) ζ → ℝ≥0∞}
    (h : UCRealizes VH ρ F S hS b) :
    UCRealizes VH (((idSim EH OH).tensor A).withSub ρ) F (A.seq S) (hA.seq hS)
      (fun ζ Z => b (RState (Unit × σA) ζ (EH ⊕ EA) (OH ⊕ OB))
        (((idSim EH OH).tensor A).reduceEnv idle Z)) :=
  UCRealizes.attach hFp S hS A (A.seq S) (hA.seq hS) (fwdComp_seq EH OH A S) idle hρ hF h

/-- **Composition at the composite simulator** (composition lemma; Barbosa et al.,
Theorem 6.3). If `ρ` realizes `G` behind `S` with bound `bρ` and `πH` over `G` realizes `F`
behind `S'` with bound `bF`, then `πH` over `ρ` realizes `F` behind `S.seq S'`, with bound `bρ`
at the environment reduced through the protocol plus `bF` at the environment reduced through
`extendFwd EF OF S`. -/
theorem UCRealizes.comp_seq {VF : PubView EF OF} {VH : PubView EH OH} {VA : PubView EA OA}
    {WA : PubView EA' OA'} {UA : PubView EA'' OA''}
    (πH : MultiHybrid σ EF OF EH OH) (S : MultiHybrid σ₁ EA OA EA' OA') (hS : S.Opaque VA WA)
    (S' : MultiHybrid σ₂ EA' OA' EA'' OA'') (hS' : S'.Opaque WA UA)
    (ρ : Sys τρ (EH ⊕ EA) (OH ⊕ OA)) (G : Sys τG (EH ⊕ EA') (OH ⊕ OA')) (hG : G.PortTyped)
    (F : Sys τF (EF ⊕ EA'') (OF ⊕ OA'')) (hFp : F.PortTyped)
    (idle : EH ⊕ EA) (idleG : EH ⊕ EA') (idle' : EF ⊕ EA')
    (hρI : ∃ o, IdleAt ρ idle o)
    (hGI : ∃ o, IdleAt (((idSim EH OH).tensor S).withSub G) idle o)
    (hπGI : ∃ o, IdleAt ((πH.tensor (idSim EA' OA')).withSub G) idle' o)
    (hFI : ∃ o, IdleAt (((idSim EF OF).tensor S').withSub F) idle' o)
    {bρ : (ζ : Type) → Env (Strat ζ (EH ⊕ EA) (OH ⊕ OA)) ζ → ℝ≥0∞}
    {bF : (ζ : Type) → Env (Strat ζ (EF ⊕ EA') (OF ⊕ OA')) ζ → ℝ≥0∞}
    (hρ : UCRealizes VH ρ G S hS bρ)
    (hF : UCRealizes VF ((πH.tensor (idSim EA' OA')).withSub G) F S' hS' bF) :
    UCRealizes VF ((πH.tensor (idSim EA OA)).withSub ρ) F (S.seq S') (hS.seq hS')
      (fun ζ Z => bρ (RState (σ × Unit) ζ (EH ⊕ EA) (OF ⊕ OA))
          ((πH.tensor (idSim EA OA)).reduceEnv idle Z) +
        bF (RState (Unit × σ₁) ζ (EF ⊕ EA') (OF ⊕ OA))
          ((extendFwd EF OF S).reduceEnv idle' Z)) :=
  UCRealizes.comp πH S hS S' hS' (S.seq S') (hS.seq hS') (fwdComp_seq EF OF S S') ρ G hG F hFp
    idle idleG idle' hρI hGI hπGI hFI hρ hF

end AdvPort


/-! ## Sanity checks of `UCRealizes` -/

section Leak

/-- The system that stores its honest input and returns it on the adversary port. -/
noncomputable def leakReal : Sys Bool (Bool ⊕ Unit) (Unit ⊕ Bool) where
  init := false
  step t := Sum.elim (fun b => SPComp.pure (b, .inl ())) (fun _ => SPComp.pure (t, .inr t))

/-- The system that ignores its honest input and answers `()` on the adversary port. -/
noncomputable def leakIdeal : Sys Unit (Bool ⊕ Unit) (Unit ⊕ Unit) where
  init := ()
  step _ := Sum.elim (fun _ => SPComp.pure ((), .inl ())) (fun _ => SPComp.pure ((), .inr ()))

/-- A simulator on both ports that runs a copy of `leakReal` and never calls its subroutine. -/
noncomputable def leakCopy :
    MultiHybrid Bool (Bool ⊕ Unit) (Unit ⊕ Bool) (Bool ⊕ Unit) (Unit ⊕ Unit) where
  init := false
  fuel := 0
  start t e := SPComp.map (fun q => (q.1, .inr q.2)) (leakReal.step t e)
  resume t _ := SPComp.pure (t, .inr (.inl ()))
  finish t _ := SPComp.pure (t, .inl ())
  start_noFail t e := by
    rcases e with b | u <;>
      exact Assumptions.SPComp.bind_noFail (SPComp.pure_noFail _) fun _ => SPComp.pure_noFail _
  resume_noFail _ _ := SPComp.pure_noFail _
  finish_noFail _ _ := SPComp.pure_noFail _

/-- A simulator that reads the honest port realizes `leakReal` over `leakIdeal`. -/
theorem leakCopy_realizes :
    Realizes leakReal (leakCopy.withSub leakIdeal) (fun _ _ => 0) :=
  realizes_zero_of_stepMap _ _ (fun t => (t, ())) rfl fun t e => by
    rcases e with b | u <;>
      simp [withSub, leakCopy, leakReal, drive, SPComp.map, SPComp.pure_bind]

/-- The environment that sends the honest input `v`, then queries the adversary port; its
state is whether the honest input was sent and the answer of the adversary port. -/
noncomputable def leakEnv (v : Bool) : Strat (Bool × Bool) (Bool ⊕ Unit) (Unit ⊕ Bool) where
  rounds := 2
  init := (false, false)
  next z := SPComp.pure ((true, z.2), if z.1 then .inr () else .inl v)
  obs z o := SPComp.pure (z.1, Sum.elim (fun _ => z.2) id o)
  next_noFail _ := SPComp.pure_noFail _
  obs_noFail _ _ := SPComp.pure_noFail _

/-- Against `leakReal` the environment `leakEnv v` ends with the answer `v`. -/
theorem view_leakReal_leakEnv (v : Bool) : view leakReal (leakEnv v) = SPComp.pure (true, v) := by
  simp [view, run, loop, leakEnv, leakReal, SPComp.map, SPComp.pure_bind]

/-- Against a simulator on the adversary port over `leakIdeal`, the environment `leakEnv v` ends
with the answer of one activation of the simulator from its initial state, for both `v`. -/
theorem view_fwd_leakIdeal_leakEnv {σS : Type} (S : MultiHybrid σS Unit Bool Unit Unit)
    (v : Bool) :
    view (((idSim Bool Unit).tensor S).withSub leakIdeal) (leakEnv v) =
      SPComp.bind ((S.withSub (⟨(), fun _ _ => SPComp.pure ((), ())⟩ : Sys Unit Unit Unit)).step
        (S.init, ()) ()) fun p => SPComp.pure (true, p.2) := by
  have hL : ∀ t h, leakIdeal.step t (.inl h) = SPComp.map (fun q => (q.1, .inl q.2))
      ((⟨(), fun _ _ => SPComp.pure ((), ())⟩ : Sys Unit Bool Unit).step t h) := by
    intro t h; simp [leakIdeal, SPComp.map, SPComp.pure_bind]
  have hR : ∀ t e, leakIdeal.step t (.inr e) = SPComp.map (fun q => (q.1, .inr q.2))
      ((⟨(), fun _ _ => SPComp.pure ((), ())⟩ : Sys Unit Unit Unit).step t e) := by
    intro t e; simp [leakIdeal, SPComp.map, SPComp.pure_bind]
  have hinit : (((idSim Bool Unit).tensor S).withSub leakIdeal).init = (((), S.init), ()) := rfl
  simp only [view, run, loop, leakEnv, hinit, SPComp.pure_bind, Bool.false_eq_true, ite_false,
    ite_true, tensor_idSim_withSub_step_inl S leakIdeal _ hL,
    tensor_idSim_withSub_step_inr S leakIdeal _ hR, SPComp.map, SPComp.bind_assoc,
    Sum.elim_inr, id]

/-- No simulator on the adversary port realizes `leakReal` over `leakIdeal` at distance `0`:
the two environments that send the honest input `v`, query the adversary port and accept the
answer `v` accept `leakReal` with probability `1`, and the answer of the simulator does not
depend on `v`. -/
theorem leak_not_realizes_fwd :
    ¬ ∃ (σS : Type) (S : MultiHybrid σS Unit Bool Unit Unit),
      Realizes leakReal (((idSim Bool Unit).tensor S).withSub leakIdeal) (fun _ _ => 0) := by
  rintro ⟨σS, S, h⟩
  have ht := h _ ⟨leakEnv true, Heap.empty, fun z => SPComp.pure z.2⟩
  have hf := h _ ⟨leakEnv false, Heap.empty, fun z => SPComp.pure (!z.2)⟩
  simp only [Env.gap, view_leakReal_leakEnv, view_fwd_leakIdeal_leakEnv, SPComp.pure_bind,
    SPComp.bind_assoc, prTrue_pure, Bool.not_false, ite_true] at ht hf
  generalize (S.withSub _).step (S.init, ()) () = c at ht hf
  have hA := tsub_eq_zero_iff_le.mp (nonpos_iff_eq_zero.mp (le_trans le_sup_left ht))
  have hB := tsub_eq_zero_iff_le.mp (nonpos_iff_eq_zero.mp (le_trans le_sup_left hf))
  have hs := prTrue_bind_split c (fun _ => SPComp.pure true) (fun a => a.2) Heap.empty
  have hA' := prTrue_bind_le_of_le c (fun a => SPComp.pure a.2)
    (fun a => if a.2 then SPComp.pure true else SPComp.fail) Heap.empty
    (fun a h' => by cases a.2 <;> simp [prTrue_pure])
  have hB' := prTrue_bind_le_of_le c (fun a => SPComp.pure (!a.2))
    (fun a => if a.2 then SPComp.fail else SPComp.pure true) Heap.empty
    (fun a h' => by cases a.2 <;> simp [prTrue_pure])
  have h1 := prTrue_le_one (SPComp.bind c fun _ => SPComp.pure true) Heap.empty
  have h2 : (1 : ℝ≥0∞) + 1 ≤ 1 :=
    calc (1 : ℝ≥0∞) + 1 ≤ _ + _ := add_le_add hB hA
      _ ≤ _ + _ := add_le_add hB' hA'
      _ = _ := hs.symm
      _ ≤ 1 := h1
  exact absurd h2 (by norm_num)

/-- No opaque simulator on the adversary port gives `UCRealizes leakReal leakIdeal` at distance
`0`. -/
theorem leak_not_ucRealizes (VH : PubView Bool Unit) (VA : PubView Unit Bool)
    (WA : PubView Unit Unit) :
    ¬ ∃ (σS : Type) (S : MultiHybrid σS Unit Bool Unit Unit) (hS : S.Opaque VA WA),
      UCRealizes VH leakReal leakIdeal S hS (fun _ _ => 0) :=
  fun ⟨σS, S, _, h⟩ => leak_not_realizes_fwd ⟨σS, S, h.2⟩

end Leak

/-! ## The shared heap

The steps of a system, of a simulator and of the environment are computations on one heap, so
the heap is a channel beside the two ports. An ideal system that writes its honest input to a
heap cell is realized in the sense of `RealizesSim`, behind a simulator on the adversary port,
by a system that writes the same cell and returns its content on the adversary port: the
simulator reads the cell (`heapSim_realizes`). The environment can read the cell as well, so the
answers of an ideal system on its ports do not bound what it leaks; they do when its steps do
not touch the heap. `UCRealizes` requires this of the ideal system, and the ideal system of the
example does not meet it (`heap_not_ucRealizes`). -/

section HeapRead

/-- The heap cell of the example. -/
def heapCell : Location := ⟨0, Bool⟩

/-- The system that writes its honest input to `heapCell` and returns the content of `heapCell` on
the adversary port. -/
noncomputable def heapReal : Sys Unit (Bool ⊕ Unit) (Unit ⊕ Bool) where
  init := ()
  step _ := Sum.elim
    (fun b => SPComp.bind (SPComp.set heapCell b) fun _ => SPComp.pure ((), .inl ()))
    (fun _ => SPComp.bind (SPComp.get heapCell) fun v => SPComp.pure ((), .inr v))

/-- The system that writes its honest input to `heapCell` and answers `()` on the adversary
port. -/
noncomputable def heapIdeal : Sys Unit (Bool ⊕ Unit) (Unit ⊕ Unit) where
  init := ()
  step _ := Sum.elim
    (fun b => SPComp.bind (SPComp.set heapCell b) fun _ => SPComp.pure ((), .inl ()))
    (fun _ => SPComp.pure ((), .inr ()))

/-- The simulator on the adversary port that answers with the content of `heapCell` and never
calls its subroutine. -/
noncomputable def heapSim : MultiHybrid Unit Unit Bool Unit Unit where
  init := ()
  fuel := 0
  start _ _ := SPComp.bind (SPComp.get heapCell) fun v => SPComp.pure ((), .inr v)
  resume _ _ := SPComp.pure ((), .inr false)
  finish _ _ := SPComp.pure ((), false)
  start_noFail _ _ := Assumptions.SPComp.bind_noFail
    (fun h => by simp [SPComp.get, SDistr.pure, PMF.pure_apply]) fun _ => SPComp.pure_noFail _
  resume_noFail _ _ := SPComp.pure_noFail _
  finish_noFail _ _ := SPComp.pure_noFail _

/-- The simulator `heapSim` is opaque for the view of the adversary port that relates equal
outputs: two runs from equal heaps read the same content. -/
theorem heapSim_opaque (WA : PubView Unit Unit) :
    heapSim.Opaque (PubView.ofProj id id) WA := by
  refine ⟨fun _ _ => True, trivial, ?_, ?_, ?_⟩
  · intro s s' e e' _ _
    change rHoare eqPre
      (SPComp.bind (SPComp.get heapCell) fun v => SPComp.pure ((), (Sum.inr v : Unit ⊕ Bool)))
      (SPComp.bind (SPComp.get heapCell) fun v => SPComp.pure ((), (Sum.inr v : Unit ⊕ Bool))) _
    refine rHoare_bind (rHoare_get_sync (Φ := eqPre) heapCell fun _ _ h => by rw [h])
      fun v v' => ?_
    exact rHoare_eqPre_and' (P := v = v') fun hv => rHoare_ret fun _ _ e => ⟨e, trivial, hv⟩
  · intro s s' o o' _ _
    exact rHoare_ret fun _ _ e => ⟨e, trivial, rfl⟩
  · intro s s' o o' _ _
    exact rHoare_ret fun _ _ e => ⟨e, trivial, rfl⟩

/-- A simulator on the adversary port that reads the heap realizes `heapReal` over `heapIdeal`
at distance `0` in the sense of `RealizesSim`, although `heapIdeal` answers `()` on the
adversary port: compare `leak_not_ucRealizes`, where the steps of the ideal system do not touch
the heap. -/
theorem heapSim_realizes (VH : PubView Bool Unit) (WA : PubView Unit Unit) :
    RealizesSim heapReal heapIdeal
      (Simulator.tensor (idSim Bool Unit) heapSim (idSim_opaque VH) (heapSim_opaque WA))
      (fun _ _ => 0) := by
  change Realizes heapReal (((idSim Bool Unit).tensor heapSim).withSub heapIdeal) _
  refine realizes_zero_of_stepMap _ _ (fun _ => (((), ()), ())) rfl ?_
  rintro t (b | u)
  · simp [withSub, tensor, idSim, heapSim, heapReal, heapIdeal, drive, SPComp.map,
      SPComp.bind_assoc, SPComp.pure_bind]
  · rw [tensor_idSim_withSub_step_inr heapSim heapIdeal ⟨(), fun _ _ => SPComp.pure ((), ())⟩
      (by intro t e; simp [heapIdeal, SPComp.map, SPComp.pure_bind])]
    simp [withSub, heapSim, heapReal, drive, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]

/-- The step of `heapIdeal` on the honest input `true` is not heap-independent: from the empty
heap it ends in a heap whose cell `heapCell` holds `true`. -/
theorem heapIdeal_not_isPure : ¬ SPComp.IsPure (heapIdeal.step () (.inl true)) := by
  rintro ⟨d, hd⟩
  have hne : Heap.empty.set heapCell true ≠ Heap.empty := by
    intro h
    have hg := congrArg (fun k : Heap => k.get heapCell) h
    simp [Heap.get_set_same, Heap.get_empty, heapCell] at hg
  have hstep : heapIdeal.step () (.inl true) Heap.empty =
      SDistr.pure (((), .inl ()), Heap.empty.set heapCell true) := by
    simp [heapIdeal, SPComp.bind, SPComp.set, SPComp.pure, SDistr.pure_bind]
  have h := congrArg (fun μ : SDistr ((Unit × (Unit ⊕ Unit)) × Heap) =>
    μ (some (((), .inl ()), Heap.empty.set heapCell true))) ((hd Heap.empty).symm.trans hstep)
  have h0 : (d.bind fun a => SDistr.pure (a, Heap.empty))
      (some (((), .inl ()), Heap.empty.set heapCell true)) = 0 := by
    simp [SDistr.bind, SDistr.pure, PMF.bind_apply, PMF.pure_apply, hne]
  have h1 : (SDistr.pure (((), .inl ()), Heap.empty.set heapCell true) :
      SDistr ((Unit × (Unit ⊕ Unit)) × Heap))
        (some (((), .inl ()), Heap.empty.set heapCell true)) = 1 := by
    simp [SDistr.pure]
  rw [h0, h1] at h
  exact zero_ne_one h

/-- **The ideal system must be heap-independent.** No simulator on the adversary port and no
bound give `UCRealizes heapReal heapIdeal`, although `heapReal` realizes `heapIdeal` behind
`heapSim` in the sense of `RealizesSim` (`heapSim_realizes`): the honest step of `heapIdeal`
writes the heap. -/
theorem heap_not_ucRealizes (VH : PubView Bool Unit) (VA : PubView Unit Bool)
    (WA : PubView Unit Unit) :
    ¬ ∃ (σS : Type) (S : MultiHybrid σS Unit Bool Unit Unit) (hS : S.Opaque VA WA)
      (b : (ζ : Type) → Env (Strat ζ (Bool ⊕ Unit) (Unit ⊕ Bool)) ζ → ℝ≥0∞),
      UCRealizes VH heapReal heapIdeal S hS b :=
  fun ⟨_, _, _, _, h⟩ => heapIdeal_not_isPure (h.1 () (.inl true))

end HeapRead

end CatCrypt.Crypto.UCTransparent
