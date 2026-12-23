/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.RelationalAdequacy
public import CatCryptCore.Quantum.QRealizesInvariant

/-!
# Quantum relational Hoare judgements between two registers

The judgements `qRHoare` and `qRHoareApprox` relate two instruments, each acting on one register
(`QComp d`). This module states them for subinstruments that move a state from an input register to
an output register of another dimension, `p₁ : SubInstrument (Fin m₁) (Fin n₁) α` on the left and
`p₂ : SubInstrument (Fin m₂) (Fin n₂) α` on the right, with a precondition on `m₁ * m₂` and
postconditions on `n₁ * n₂`, the form of the judgements of quantum relational Hoare logic, where the
two programs act on different variables. The judgement on a subinstrument from a register to
itself is the existing one (`qRHoare₂_iff_qRHoare`, `qRHoareApprox₂_iff_qRHoareApprox`).

Subinstruments between finite registers `A → B` are read on `Fin` registers through
`relabel₂ e f`, the conjugation by equivalences `e : A ≃ A'` of the input and `f : B ≃ B'` of the
output.

At the quantum equality `symProj` as precondition, with postconditions that force equal marginals,
an exact judgement makes the two subinstruments equal, and a judgement of grade `ε` bounds the gap
of every family of tests by `ε`. A judgement of grade `ε` on the subinstruments framed by a
reference register of every size bounds their diamond distance `sidist`.

## Main definitions

* `ReactiveUC.relabel₂` — conjugation of a subinstrument by equivalences of input and output
* `TwoRegister.qRHoare₂`, `TwoRegister.qRHoareApprox₂` — the exact and graded judgements

## Main results

* `TwoRegister.qRHoare₂_iff_qRHoare`, `TwoRegister.qRHoareApprox₂_iff_qRHoareApprox` — the
  judgements on one register
* `TwoRegister.eq_of_qRHoare₂_symProj` — exact soundness: the subinstruments are equal
* `TwoRegister.absDiff_accept_le_of_qRHoareApprox₂_symProj` — graded soundness against tests
* `TwoRegister.qRHoare₂_frame_symProj` — framing by a reference register of every size
* `TwoRegister.sidist_eq_zero_of_qRHoare₂`, `TwoRegister.sidist_le_of_qRHoareApprox₂` — the
  diamond distance of subinstruments between two finite registers
* `ReactiveUC.sidist_le_of_qRHoareApprox` — the graded entry on one register

## References

* D. Unruh, *Quantum relational Hoare logic*, POPL 2019.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Matrix ComplexOrder MatrixOrder ENNReal

namespace CatCrypt.Quantum.ReactiveUC

open _root_.Quantum
open Matrix

/-! ## Relabelling input and output -/

section Relabel₂

variable {A A' B B' : Type} [Fintype A] [Fintype A'] [Fintype B] [Fintype B'] {α : Type}

/-- The map `Φ` read through the relabelling `e` of the input and `f` of the output:
`ρ ↦ (Φ (ρ ∘ e)) ∘ f⁻¹`, entrywise. -/
def reindexMap₂ (e : A ≃ A') (f : B ≃ B') (Φ : MatrixMap A B) : MatrixMap A' B' where
  toFun ρ := (Φ (ρ.submatrix e e)).submatrix f.symm f.symm
  map_add' ρ σ := by
    ext x y
    simp [Matrix.submatrix_add]
  map_smul' c ρ := by
    ext x y
    simp [Matrix.submatrix_smul]

omit [Fintype A] [Fintype A'] [Fintype B] [Fintype B'] in
/-- Unfolding lemma for `reindexMap₂`. -/
theorem reindexMap₂_apply (e : A ≃ A') (f : B ≃ B') (Φ : MatrixMap A B) (ρ : Matrix A' A' ℂ) :
    reindexMap₂ e f Φ ρ = (Φ (ρ.submatrix e e)).submatrix f.symm f.symm :=
  rfl

omit [Fintype A] [Fintype A'] [Fintype B] [Fintype B'] in
/-- A map read through relabellings of its input and output is completely positive when the map
is. -/
theorem isCP_reindexMap₂ (e : A ≃ A') (f : B ≃ B') {Φ : MatrixMap A B} (hΦ : Φ.IsCP) :
    (reindexMap₂ e f Φ).IsCP := fun k ρ hρ => by
  have key : (reindexMap₂ e f Φ).amplify (Fin k) ρ =
      (Φ.amplify (Fin k) (ρ.submatrix (fun x : A × Fin k => (e x.1, x.2))
        (fun x : A × Fin k => (e x.1, x.2)))).submatrix
        (fun y : B' × Fin k => (f.symm y.1, y.2)) (fun y : B' × Fin k => (f.symm y.1, y.2)) :=
    rfl
  rw [key]
  exact (hΦ.amplify_posSemidef (hρ.submatrix _)).submatrix _

/-- The subinstrument `p` read through the relabelling `e` of its input and `f` of its
output. -/
def relabel₂ (e : A ≃ A') (f : B ≃ B') (p : SubInstrument A B α) : SubInstrument A' B' α where
  branch a := reindexMap₂ e f (p.branch a)
  isCP_branch a := isCP_reindexMap₂ e f (p.isCP_branch a)
  trace_le s ρ hρ := by
    have h := p.trace_le s (ρ.submatrix e e) (hρ.submatrix _)
    calc ∑ i ∈ s, (reindexMap₂ e f (p.branch i) ρ).trace.re
        = ∑ i ∈ s, (p.branch i (ρ.submatrix e e)).trace.re :=
          Finset.sum_congr rfl fun i _ => by rw [reindexMap₂_apply, trace_submatrix_equiv]
      _ ≤ (ρ.submatrix e e).trace.re := h
      _ = ρ.trace.re := by
          have := trace_submatrix_equiv e.symm ρ
          rw [Equiv.symm_symm] at this
          rw [this]

/-- Unfolding lemma: the branches of `relabel₂ e f p` are the relabelled branches of `p`. -/
theorem relabel₂_branch (e : A ≃ A') (f : B ≃ B') (p : SubInstrument A B α) (a : α) :
    (relabel₂ e f p).branch a = reindexMap₂ e f (p.branch a) :=
  rfl

/-- Relabelling input and output along the same equivalence is `relabel`. -/
theorem relabel₂_self (e : A ≃ A') (p : SubInstrument A A α) : relabel₂ e e p = relabel e p :=
  DSubInstrument.ext <| funext fun _ => LinearMap.ext fun _ => rfl

/-- Relabelling back along the inverse equivalences undoes `relabel₂`. -/
theorem relabel₂_symm_relabel₂ (e : A ≃ A') (f : B ≃ B') (p : SubInstrument A B α) :
    relabel₂ e.symm f.symm (relabel₂ e f p) = p := by
  refine DSubInstrument.ext <| funext fun a => LinearMap.ext fun ρ => ?_
  ext x y
  simp [relabel₂_branch, reindexMap₂_apply, Matrix.submatrix_submatrix]

end Relabel₂

end CatCrypt.Quantum.ReactiveUC

namespace CatCrypt.Quantum.TwoRegister

open _root_.Quantum
open Matrix
open CatCrypt.Quantum.PartialTrace
open CatCrypt.Quantum.RelationalWP
open CatCrypt.Quantum.ApproxRelational
open CatCrypt.Quantum.MixedCoupling
open CatCrypt.Quantum.ReactiveUC

/-! ## The judgements -/

section Judgement

variable {m₁ m₂ n₁ n₂ : ℕ} {α : Type}

/-- **Exact relational judgement between two registers.** For every pair of inputs coupled over
`P` and every outcome `a`, the branches of `p₁` and `p₂` at `a` are coupled over `Q a`. The
left subinstrument moves a state from `Fin m₁` to `Fin n₁`, the right one from `Fin m₂` to
`Fin n₂`. -/
def qRHoare₂ (P : Proj (m₁ * m₂)) (p₁ : SubInstrument (Fin m₁) (Fin n₁) α)
    (p₂ : SubInstrument (Fin m₂) (Fin n₂) α) (Q : α → Proj (n₁ * n₂)) : Prop :=
  ∀ ⦃ρ₁ : Matrix (Fin m₁) (Fin m₁) ℂ⦄ ⦃ρ₂ : Matrix (Fin m₂) (Fin m₂) ℂ⦄,
    QCoupling P ρ₁ ρ₂ → ∀ a : α, QCoupling (Q a) (p₁.branch a ρ₁) (p₂.branch a ρ₂)

/-- **Graded relational judgement between two registers.** For every pair of inputs coupled over
`P` there are grades `δ a`, of sum at most `ε` times the trace of the left input, such that the
branches of `p₁` and `p₂` at `a` have a sub-coupling over `Q a` of deficit at most `δ a`. -/
def qRHoareApprox₂ [Fintype α] (ε : ℝ) (P : Proj (m₁ * m₂))
    (p₁ : SubInstrument (Fin m₁) (Fin n₁) α) (p₂ : SubInstrument (Fin m₂) (Fin n₂) α)
    (Q : α → Proj (n₁ * n₂)) : Prop :=
  ∀ ⦃ρ₁ : Matrix (Fin m₁) (Fin m₁) ℂ⦄ ⦃ρ₂ : Matrix (Fin m₂) (Fin m₂) ℂ⦄,
    QCoupling P ρ₁ ρ₂ →
    ∃ δ : α → ℝ, (∑ a, δ a) ≤ ε * ρ₁.trace.re ∧
      ∀ a, QSubCoupling (δ a) (Q a) (p₁.branch a ρ₁) (p₂.branch a ρ₂)

/-- On subinstruments from a register to itself, the exact judgement is `qRHoare` of the
underlying instruments. -/
theorem qRHoare₂_iff_qRHoare {d₁ d₂ : ℕ} (P : Proj (d₁ * d₂)) (C₁ : CPComp d₁ α)
    (C₂ : CPComp d₂ α) (Q : α → Proj (d₁ * d₂)) :
    qRHoare₂ P C₁ C₂ Q ↔ qRHoare P C₁.toQComp C₂.toQComp Q :=
  Iff.rfl

/-- On subinstruments from a register to itself, the graded judgement is `qRHoareApprox` of the
underlying instruments. -/
theorem qRHoareApprox₂_iff_qRHoareApprox [Fintype α] {d₁ d₂ : ℕ} (ε : ℝ) (P : Proj (d₁ * d₂))
    (C₁ : CPComp d₁ α) (C₂ : CPComp d₂ α) (Q : α → Proj (d₁ * d₂)) :
    qRHoareApprox₂ ε P C₁ C₂ Q ↔ qRHoareApprox ε P C₁.toQComp C₂.toQComp Q :=
  Iff.rfl

/-- The exact judgement is the graded judgement at grade `0`. -/
theorem qRHoareApprox₂_of_qRHoare₂ [Fintype α] {P : Proj (m₁ * m₂)}
    {p₁ : SubInstrument (Fin m₁) (Fin n₁) α} {p₂ : SubInstrument (Fin m₂) (Fin n₂) α}
    {Q : α → Proj (n₁ * n₂)} (h : qRHoare₂ P p₁ p₂ Q) : qRHoareApprox₂ 0 P p₁ p₂ Q := by
  intro ρ₁ ρ₂ hc
  refine ⟨fun _ => 0, by simp, fun a => ?_⟩
  exact QSubCoupling.of_qCoupling (h hc a)

/-- **Consequence rule**: strengthen the precondition, weaken the postconditions, raise the
grade. -/
theorem qRHoareApprox₂_conseq [Fintype α] {P P' : Proj (m₁ * m₂)}
    {p₁ : SubInstrument (Fin m₁) (Fin n₁) α} {p₂ : SubInstrument (Fin m₂) (Fin n₂) α}
    {Q Q' : α → Proj (n₁ * n₂)} {ε ε' : ℝ} (h : qRHoareApprox₂ ε P p₁ p₂ Q)
    (hP : P'.Le P) (hQ : ∀ a, (Q a).Le (Q' a)) (hε : ε ≤ ε') :
    qRHoareApprox₂ ε' P' p₁ p₂ Q' := by
  intro ρ₁ ρ₂ hc
  obtain ⟨δ, hsum, hcoup⟩ := h (hc.mono hP)
  refine ⟨δ, le_trans hsum ?_, fun a => ?_⟩
  · exact mul_le_mul_of_nonneg_right hε (trace_re_nonneg_of_psd hc.psd_fst)
  · obtain ⟨σ, hσ⟩ := hcoup a
    exact ⟨σ, hσ.mono (hQ a)⟩

end Judgement

/-! ## Soundness at the quantum equality -/

section Soundness

variable {m n : ℕ} {α : Type}

/-- Every subinstrument is related to itself from the quantum equality to the quantum
equality. -/
theorem qRHoare₂_symProj_refl (p : SubInstrument (Fin m) (Fin n) α) :
    qRHoare₂ (symProj m) p p (fun _ => symProj n) := by
  intro ρ₁ ρ₂ h a
  have he : ρ₁ = ρ₂ := h.eq_of_marginalEq marginalEq_symProj
  subst he
  exact qCoupling_symProj_mixed (p.posSemidef_branch_apply a h.psd_fst)

/-- An exact judgement from the quantum equality to postconditions with equal marginals gives
equal branches on every positive semidefinite input. -/
theorem branch_eq_of_qRHoare₂_symProj {Q : α → Proj (n * n)}
    {p q : SubInstrument (Fin m) (Fin n) α} (h : qRHoare₂ (symProj m) p q Q)
    (hQ : ∀ a, MarginalEq (Q a)) {ρ : Matrix (Fin m) (Fin m) ℂ} (hρ : ρ.PosSemidef) (a : α) :
    p.branch a ρ = q.branch a ρ :=
  (h (qCoupling_symProj_mixed hρ) a).eq_of_marginalEq (hQ a)

/-- **Exact soundness.** An exact judgement from the quantum equality to postconditions with
equal marginals makes the two subinstruments equal. -/
theorem eq_of_qRHoare₂_symProj {Q : α → Proj (n * n)} {p q : SubInstrument (Fin m) (Fin n) α}
    (h : qRHoare₂ (symProj m) p q Q) (hQ : ∀ a, MarginalEq (Q a)) : p = q :=
  DSubInstrument.ext <| funext fun a => LinearMap.ext_on CStarAlgebra.span_nonneg fun _ hρ =>
    branch_eq_of_qRHoare₂_symProj h hQ (Matrix.nonneg_iff_posSemidef.mp hρ) a

/-- **Framing.** An exact judgement from the quantum equality to postconditions with equal
marginals holds, from the quantum equality to the quantum equality, between the two
subinstruments framed by a reference register `K` of any size and read on `Fin` registers. -/
theorem qRHoare₂_frame_symProj {Q : α → Proj (n * n)} {p q : SubInstrument (Fin m) (Fin n) α}
    (h : qRHoare₂ (symProj m) p q Q) (hQ : ∀ a, MarginalEq (Q a)) (K : Type) [Fintype K]
    {m' n' : ℕ} (e : Fin m × K ≃ Fin m') (f : Fin n × K ≃ Fin n') :
    qRHoare₂ (symProj m') (relabel₂ e f (p.frame K)) (relabel₂ e f (q.frame K))
      (fun _ => symProj n') := by
  rw [eq_of_qRHoare₂_symProj h hQ]
  exact qRHoare₂_symProj_refl _

/-- A test differs on `X₁` and `X₂` by at most the traces of `X₁ - M` and `X₂ - M`, for a
positive semidefinite `M` below both. -/
theorem absDiff_test_le_of_sub {X : Type} [Fintype X] (φ : QTest X) {M X₁ X₂ : Matrix X X ℂ}
    (hM : M.PosSemidef) (h₁ : (X₁ - M).PosSemidef) (h₂ : (X₂ - M).PosSemidef) :
    absDiff (φ.toFun X₁) (φ.toFun X₂) ≤
      ENNReal.ofReal (X₁ - M).trace.re + ENNReal.ofReal (X₂ - M).trace.re := by
  have k : ∀ Y : Matrix X X ℂ, (Y - M).PosSemidef → φ.toFun Y = φ.toFun M + φ.toFun (Y - M) :=
    fun Y hY => by rw [← φ.map_add hM hY, add_sub_cancel]
  refine absDiff_le_iff.mpr ⟨?_, ?_⟩
  · rw [k X₁ h₁, k X₂ h₂]
    exact add_le_add le_self_add ((φ.le_trace _ h₁).trans le_self_add)
  · rw [k X₁ h₁, k X₂ h₂]
    exact add_le_add le_self_add ((φ.le_trace _ h₂).trans le_add_self)

/-- **Graded soundness.** A judgement of grade `ε` from the quantum equality to postconditions
with equal marginals bounds by `ε` the gap of every family of tests after the two
subinstruments, on every positive semidefinite input of trace at most `1`. -/
theorem absDiff_accept_le_of_qRHoareApprox₂_symProj [Fintype α] {Q : α → Proj (n * n)}
    {p q : SubInstrument (Fin m) (Fin n) α} {ε : ℝ} (h : qRHoareApprox₂ ε (symProj m) p q Q)
    (hQ : ∀ a, MarginalEq (Q a)) {ρ : Matrix (Fin m) (Fin m) ℂ} (hρ : ρ.PosSemidef)
    (htr : ρ.trace.re ≤ 1) (ψ : α → QTest (Fin n)) :
    absDiff (accept p ψ ρ) (accept q ψ ρ) ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, hsum, hδ⟩ := h (qCoupling_symProj_mixed hρ)
  have hnn : ∀ a, 0 ≤ δ a := fun a => by
    obtain ⟨σ, hσ⟩ := hδ a
    linarith [hσ.deficit_fst_nonneg, hσ.deficit_snd_nonneg, hσ.deficit]
  have hper : ∀ a, absDiff ((ψ a).toFun (p.branch a ρ)) ((ψ a).toFun (q.branch a ρ)) ≤
      ENNReal.ofReal (δ a) := by
    intro a
    obtain ⟨σ, hσ⟩ := hδ a
    have hm : partialTrace₁ σ = partialTrace₂ σ := (hQ a σ hσ.psd hσ.supp).symm
    have hM : (partialTrace₂ σ).PosSemidef := partialTrace₂_psd σ hσ.psd
    have h₂ : (q.branch a ρ - partialTrace₂ σ).PosSemidef := hm ▸ hσ.marg_snd_le
    refine (absDiff_test_le_of_sub (ψ a) hM hσ.marg_fst_le h₂).trans ?_
    rw [← ENNReal.ofReal_add (trace_re_nonneg_of_psd hσ.marg_fst_le) (trace_re_nonneg_of_psd h₂)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hd := hσ.deficit
    rw [trace_sub, trace_sub, Complex.sub_re, Complex.sub_re, trace_partialTrace₂]
    linarith
  refine (absDiff_tsum_le _ _).trans ?_
  calc ∑' a, absDiff ((ψ a).toFun (p.branch a ρ)) ((ψ a).toFun (q.branch a ρ))
      ≤ ∑' a, ENNReal.ofReal (δ a) := tsum_le_tsum hper
    _ = ENNReal.ofReal (∑ a, δ a) := by
        rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun a _ => hnn a]
    _ ≤ ENNReal.ofReal ε := by
        have ht0 : 0 ≤ ρ.trace.re := trace_re_nonneg_of_psd hρ
        rw [ENNReal.ofReal_le_ofReal_iff']
        rcases le_or_gt 0 ε with hε | hε
        · left
          nlinarith
        · right
          nlinarith

/-- Subinstruments between finite registers that, read on `Fin` registers, are related exactly
from the quantum equality to postconditions with equal marginals are at distance `0`. -/
theorem sidist_eq_zero_of_qRHoare₂ {A B : Type} [Fintype A] [Fintype B]
    (e : A ≃ Fin m) (f : B ≃ Fin n) (p q : SubInstrument A B α) (Q : α → Proj (n * n))
    (hQ : ∀ a, MarginalEq (Q a))
    (h : qRHoare₂ (symProj m) (relabel₂ e f p) (relabel₂ e f q) Q) :
    sidist p q = 0 := by
  have h1 := congrArg (relabel₂ e.symm f.symm) (eq_of_qRHoare₂_symProj h hQ)
  rw [relabel₂_symm_relabel₂, relabel₂_symm_relabel₂] at h1
  rw [h1, sidist_self]

/-- **The graded entry, two registers.** Subinstruments from `A` to `B` whose framings by
`Fin r`, read on `Fin` registers, are related at grade `ε` from the quantum equality to
postconditions with equal marginals, at every `r`, are at diamond distance at most `ε`. -/
theorem sidist_le_of_qRHoareApprox₂ [Fintype α] {A B : Type} [Fintype A] [Fintype B]
    (e : A ≃ Fin m) (f : B ≃ Fin n) (p q : SubInstrument A B α) (ε : ℝ)
    (h : ∀ r : ℕ, ∃ Q : α → Proj ((n * r) * (n * r)), (∀ a, MarginalEq (Q a)) ∧
      qRHoareApprox₂ ε (symProj (m * r))
        (relabel₂ ((e.prodCongr (Equiv.refl (Fin r))).trans finProdFinEquiv)
          ((f.prodCongr (Equiv.refl (Fin r))).trans finProdFinEquiv) (p.frame (Fin r)))
        (relabel₂ ((e.prodCongr (Equiv.refl (Fin r))).trans finProdFinEquiv)
          ((f.prodCongr (Equiv.refl (Fin r))).trans finProdFinEquiv) (q.frame (Fin r))) Q) :
    sidist p q ≤ ENNReal.ofReal ε := by
  refine iSup_le fun r => iSup_le fun ρ => iSup_le fun hρ => iSup_le fun htr =>
    iSup_le fun ψ => ?_
  obtain ⟨Q, hQ, hJ⟩ := h r
  set E : A × Fin r ≃ Fin (m * r) := (e.prodCongr (Equiv.refl (Fin r))).trans finProdFinEquiv
  set F : B × Fin r ≃ Fin (n * r) := (f.prodCongr (Equiv.refl (Fin r))).trans finProdFinEquiv
  have hacc : ∀ P : SubInstrument A B α, accept (P.frame (Fin r)) ψ ρ =
      accept (relabel₂ E F (P.frame (Fin r))) (fun a => (ψ a).reindex F.symm)
        (ρ.submatrix E.symm E.symm) := fun P =>
    tsum_congr fun a => by
      simp [relabel₂_branch, reindexMap₂_apply, QTest.reindex, Matrix.submatrix_submatrix]
  rw [hacc p, hacc q]
  exact absDiff_accept_le_of_qRHoareApprox₂_symProj hJ hQ (hρ.submatrix _)
    (by rwa [trace_submatrix_equiv]) _

end Soundness

end CatCrypt.Quantum.TwoRegister

/-! ## The graded entry on one register -/

namespace CatCrypt.Quantum.ReactiveUC

open _root_.Quantum
open CatCrypt.Quantum.RelationalWP (Proj symProj MarginalEq)
open CatCrypt.Quantum.ApproxRelational (qRHoareApprox)

variable {A : Type} [Fintype A] {α : Type} {n : ℕ}

/-- **Graded step from `qRHoareApprox`.** A graded judgement from the quantum equality, at
every reference register, bounds the diamond distance by the grade. -/
theorem sidist_le_of_qRHoareApprox [Fintype α] (e : A ≃ Fin n) (p q : SubInstrument A A α)
    (ε : ℝ)
    (h : ∀ r : ℕ, ∃ Q : α → Proj ((n * r) * (n * r)), (∀ a, MarginalEq (Q a)) ∧
      qRHoareApprox ε (symProj (n * r))
        (CPComp.toQComp (relabel ((e.prodCongr (Equiv.refl (Fin r))).trans finProdFinEquiv)
          (p.frame (Fin r))))
        (CPComp.toQComp (relabel ((e.prodCongr (Equiv.refl (Fin r))).trans finProdFinEquiv)
          (q.frame (Fin r)))) Q) :
    sidist p q ≤ ENNReal.ofReal ε :=
  TwoRegister.sidist_le_of_qRHoareApprox₂ e e p q ε fun r => (h r).imp fun Q hQ =>
    ⟨hQ.1, by
      rw [relabel₂_self, relabel₂_self, TwoRegister.qRHoareApprox₂_iff_qRHoareApprox]
      exact hQ.2⟩

end CatCrypt.Quantum.ReactiveUC
