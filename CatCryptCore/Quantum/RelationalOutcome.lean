/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.RelationalWP

/-!
# Quantum relational Hoare logic with an outcome relation

The coupling judgement `qRHoare` of `RelationalWP` relates two programs with the same outcome
type and couples their outcomes on the diagonal. Unruh's quantum relational Hoare logic
relates programs with different outcome types through a relational postcondition indexed by
pairs of outcomes: every coupling of the inputs over the precondition gives, for every pair
of outcomes `(a, b)`, a witness supported in `Q a b`, and the witnesses of a fixed left
outcome sum, under the partial trace, to the left branch output, and symmetrically on the
right. The diagonal judgement is the instance whose postcondition vanishes off the diagonal.

## Main definitions

* `Proj.bot` — the zero projector.
* `qRHoareOut P C₁ C₂ Q` — the judgement with an outcome relation.

## Main results

* `qRHoare_iff_qRHoareOut_diag` — the diagonal judgement as an instance.
* `qRHoareOut_qpure`, `qRHoareOut_conseq`, `qRHoareOut_qbind` — the structural rules.
* `qRHoareOut_branch_trace_eq` — the outcome probabilities on each side are the marginals of
  the joint outcome weights.
* `qRHoareOut_trace_eq_of_diag` — a diagonal outcome relation gives equal outcome
  probabilities.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder
open Matrix

noncomputable section

namespace CatCrypt.Quantum.RelationalOutcome

open CatCrypt.Quantum.RelationalWP CatCrypt.Quantum.PartialTrace

variable {d₁ d₂ : ℕ} {α β γ δ : Type}

/-- The zero projector. -/
def Proj.bot (n : ℕ) : Proj n where
  val := 0
  herm := isHermitian_zero
  idem := mul_zero 0

/-- Only the zero matrix is supported in the zero projector. -/
theorem eq_zero_of_suppLE_bot {n : ℕ} {σ : Matrix (Fin n) (Fin n) ℂ}
    (h : SuppLE σ (Proj.bot n)) : σ = 0 := by
  rw [← h]
  simp [Proj.bot]

/-- Support containment is closed under finite sums. -/
theorem SuppLE.sum {ι : Type} {n : ℕ} {P : Proj n} {s : Finset ι}
    {F : ι → Matrix (Fin n) (Fin n) ℂ} (h : ∀ i ∈ s, SuppLE (F i) P) :
    SuppLE (∑ i ∈ s, F i) P := by
  unfold SuppLE at *
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl h

/-- **Quantum relational Hoare judgement with an outcome relation.** Every `P`-coupling of the
    inputs gives, for every pair of outcomes, a positive witness supported in `Q a b`; the
    witnesses of a left outcome `a` sum under the partial trace to the left branch output at
    `a`, and those of a right outcome `b` to the right branch output at `b`. -/
def qRHoareOut [Fintype α] [Fintype β] (P : Proj (d₁ * d₂)) (C₁ : QComp d₁ α)
    (C₂ : QComp d₂ β) (Q : α → β → Proj (d₁ * d₂)) : Prop :=
  ∀ ⦃ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ⦄ ⦃ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ⦄,
    QCoupling P ρ₁ ρ₂ → ∃ σ : α → β → Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ,
      (∀ a b, (σ a b).PosSemidef ∧ SuppLE (σ a b) (Q a b)) ∧
      (∀ a, ∑ b, partialTrace₂ (σ a b) = C₁.branch a ρ₁) ∧
      (∀ b, ∑ a, partialTrace₁ (σ a b) = C₂.branch b ρ₂)

/-- **The diagonal judgement** is the judgement with the outcome relation that vanishes off
    the diagonal. -/
theorem qRHoare_iff_qRHoareOut_diag [Fintype α] [DecidableEq α] {P : Proj (d₁ * d₂)}
    {C₁ : QComp d₁ α} {C₂ : QComp d₂ α} {Q : α → Proj (d₁ * d₂)} :
    qRHoare P C₁ C₂ Q ↔
      qRHoareOut P C₁ C₂ (fun a b => if a = b then Q a else Proj.bot (d₁ * d₂)) := by
  constructor
  · intro h ρ₁ ρ₂ hc
    choose σ hσ using fun a => h hc a
    refine ⟨fun a b => if a = b then σ a else 0, fun a b => ?_, fun a => ?_, fun b => ?_⟩
    · by_cases hab : a = b
      · subst hab
        simp only [ite_true]
        exact ⟨(hσ a).psd, (hσ a).supp⟩
      · simp only [hab, ite_false]
        exact ⟨PosSemidef.zero, SuppLE.zero _⟩
    · rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      simp [(hσ a).marg_fst]
    · rw [Finset.sum_eq_single b (fun a _ ha => by simp [ha]) (by simp)]
      simp [(hσ b).marg_snd]
  · intro h ρ₁ ρ₂ hc a
    obtain ⟨σ, hσ, h₁, h₂⟩ := h hc
    have hz : ∀ a b, a ≠ b → σ a b = 0 := fun a b hab =>
      eq_zero_of_suppLE_bot (by simpa [hab] using (hσ a b).2)
    refine ⟨σ a a, (hσ a a).1, by simpa using (hσ a a).2, ?_, ?_⟩
    · rw [← h₁ a, Finset.sum_eq_single a (fun b _ hb => by rw [hz a b (Ne.symm hb), map_zero])
        (by simp)]
    · rw [← h₂ a, Finset.sum_eq_single a (fun b _ hb => by rw [hz b a hb, map_zero])
        (by simp)]

/-- **Pure rule.** -/
theorem qRHoareOut_qpure [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {P : Proj (d₁ * d₂)} {Q : α → β → Proj (d₁ * d₂)} (a₀ : α) (b₀ : β)
    (h : P.Le (Q a₀ b₀)) :
    qRHoareOut P (QComp.qpure a₀ : QComp d₁ α) (QComp.qpure b₀ : QComp d₂ β) Q := by
  intro ρ₁ ρ₂ hc
  obtain ⟨σ, hσ⟩ := hc
  refine ⟨fun a b => if a = a₀ ∧ b = b₀ then σ else 0, fun a b => ?_, fun a => ?_,
    fun b => ?_⟩
  · by_cases hab : a = a₀ ∧ b = b₀
    · obtain ⟨rfl, rfl⟩ := hab
      simp only [and_self, ite_true]
      exact ⟨hσ.psd, hσ.supp.mono h⟩
    · simp only [hab, ite_false]
      exact ⟨PosSemidef.zero, SuppLE.zero _⟩
  · by_cases ha : a = a₀
    · subst ha
      rw [Finset.sum_eq_single b₀ (fun b _ hb => by simp [hb]) (by simp)]
      simp [QComp.qpure, hσ.marg_fst]
    · simp [ha, QComp.qpure]
  · by_cases hb : b = b₀
    · subst hb
      rw [Finset.sum_eq_single a₀ (fun a _ ha => by simp [ha]) (by simp)]
      simp [QComp.qpure, hσ.marg_snd]
    · simp [hb, QComp.qpure]

/-- **Consequence rule.** -/
theorem qRHoareOut_conseq [Fintype α] [Fintype β] {P P' : Proj (d₁ * d₂)}
    {Q Q' : α → β → Proj (d₁ * d₂)} {C₁ : QComp d₁ α} {C₂ : QComp d₂ β}
    (h : qRHoareOut P C₁ C₂ Q) (hP : P'.Le P) (hQ : ∀ a b, (Q a b).Le (Q' a b)) :
    qRHoareOut P' C₁ C₂ Q' := by
  intro ρ₁ ρ₂ hc
  obtain ⟨σ, hσ, h₁, h₂⟩ := h (hc.mono hP)
  exact ⟨σ, fun a b => ⟨(hσ a b).1, (hσ a b).2.mono (hQ a b)⟩, h₁, h₂⟩

/-- **Bind rule.** Couplings of the intermediate outcome pairs compose with the judgements of
    the continuations. -/
theorem qRHoareOut_qbind [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    {P : Proj (d₁ * d₂)} {Q : α → β → Proj (d₁ * d₂)} {R : γ → δ → Proj (d₁ * d₂)}
    {C₁ : QComp d₁ α} {C₂ : QComp d₂ β} {f₁ : α → QComp d₁ γ} {f₂ : β → QComp d₂ δ}
    (hC : qRHoareOut P C₁ C₂ Q) (hf : ∀ a b, qRHoareOut (Q a b) (f₁ a) (f₂ b) R) :
    qRHoareOut P (QComp.qbind C₁ f₁) (QComp.qbind C₂ f₂) R := by
  intro ρ₁ ρ₂ h
  obtain ⟨σ, hσ, h₁, h₂⟩ := hC h
  have hc : ∀ a b, QCoupling (Q a b) (partialTrace₂ (σ a b)) (partialTrace₁ (σ a b)) :=
    fun a b => ⟨σ a b, (hσ a b).1, (hσ a b).2, rfl, rfl⟩
  choose τ hτ hτ₁ hτ₂ using fun a b => hf a b (hc a b)
  refine ⟨fun c e => ∑ a, ∑ b, τ a b c e, fun c e => ⟨?_, ?_⟩, fun c => ?_, fun e => ?_⟩
  · exact posSemidef_sum _ fun a _ => posSemidef_sum _ fun b _ => (hτ a b c e).1
  · exact SuppLE.sum fun a _ => SuppLE.sum fun b _ => (hτ a b c e).2
  · rw [qbind_branch_eq_sum]
    simp only [map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm, ← h₁ a, map_sum]
    exact Finset.sum_congr rfl fun b _ => hτ₁ a b c
  · rw [qbind_branch_eq_sum]
    simp only [map_sum]
    rw [Finset.sum_comm]
    simp only [← h₂, map_sum]
    have hsw : ∀ a, ∑ c, ∑ b, partialTrace₁ (τ a b c e) = ∑ b, ∑ c, partialTrace₁ (τ a b c e) :=
      fun a => Finset.sum_comm
    simp only [hsw]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => hτ₂ a b e

/-- The outcome probabilities of each side are the marginals of the traces of the joint
    witnesses. -/
theorem qRHoareOut_branch_trace_eq [Fintype α] [Fintype β] {P : Proj (d₁ * d₂)}
    {C₁ : QComp d₁ α} {C₂ : QComp d₂ β} {Q : α → β → Proj (d₁ * d₂)}
    (h : qRHoareOut P C₁ C₂ Q) {ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ}
    {ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ} (hin : QCoupling P ρ₁ ρ₂) :
    ∃ w : α → β → ℂ, (∀ a, ∑ b, w a b = (C₁.branch a ρ₁).trace) ∧
      (∀ b, ∑ a, w a b = (C₂.branch b ρ₂).trace) := by
  obtain ⟨σ, -, h₁, h₂⟩ := h hin
  refine ⟨fun a b => (σ a b).trace, fun a => ?_, fun b => ?_⟩
  · rw [← h₁ a, trace_sum]
    exact Finset.sum_congr rfl fun b _ => (trace_partialTrace₂ _).symm
  · rw [← h₂ b, trace_sum]
    exact Finset.sum_congr rfl fun a _ => (trace_partialTrace₁ _).symm

/-- **Equal outcome probabilities.** Under the diagonal outcome relation the two programs
    give every outcome the same probability. -/
theorem qRHoareOut_trace_eq_of_diag [Fintype α] [DecidableEq α] {P : Proj (d₁ * d₂)}
    {C₁ : QComp d₁ α} {C₂ : QComp d₂ α} {Q : α → Proj (d₁ * d₂)}
    (h : qRHoareOut P C₁ C₂ (fun a b => if a = b then Q a else Proj.bot (d₁ * d₂)))
    {ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hin : QCoupling P ρ₁ ρ₂) (a : α) :
    (C₁.branch a ρ₁).trace = (C₂.branch a ρ₂).trace :=
  qRHoare_outcome_trace_eq (qRHoare_iff_qRHoareOut_diag.mpr h) hin a

end CatCrypt.Quantum.RelationalOutcome
