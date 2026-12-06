/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.RelationalWP
public import CatCryptCore.Quantum.TraceNorm

@[expose] public section

set_option autoImplicit false

/-!
# ε-Graded Approximate Quantum Relational Layer

The graded quantum relational judgment over `QComp`: the quantum mirror of
the classical `rHoareApprox` campaign (`CatCrypt.Relational.Approx`), built
on the exact layer `CatCrypt.Quantum.RelationalWP`.

## Graded quantum sub-couplings and the deficit functional

A `QSubCoupling ε P ρ₁ ρ₂` relaxes the exact `QCoupling`: the PSD witness
`σ` on the tensor product still has support inside `P`, but its partial
traces are only **dominated** (Löwner `≤`) by `ρ₁` and `ρ₂`, with a deficit
functional bounded by the grade `ε`.

**Deficit choice**: the *combined two-sided trace deficit*

  `(tr ρ₁ - tr σ) + (tr ρ₂ - tr σ) ≤ ε`.

Rationale (this is the choice that makes bind compose):
* Classically (`SubCoupling` of `CatCrypt.Relational.Approx`), the graded
  condition is the pointwise marginal deficit *summed* over the alphabet —
  but under marginal domination the summed pointwise deficit telescopes to
  the **total-mass** deficit. The trace is the quantum total mass, so the
  trace deficit is the exact quantum counterpart of the classical pointwise
  summed deficit.
* Trace linearity makes the deficit additive across the per-intermediate-
  outcome decomposition of `qbind`, and `branch_stp` (instruments are trace
  non-increasing on PSD inputs) propagates prefix deficits through
  continuations — the two ingredients of grade-additive composition.
* Combining the two sides into one functional (rather than bounding each by
  `ε` separately) is what lets the bind rule spend the continuation budget
  **once**: the continuation's combined deficit simultaneously controls
  both marginal deficits of the composite witness, avoiding a spurious
  factor 2.

**Relative grading**: the judgment `qRHoareApprox ε P C₁ C₂ Q` bounds the
total grade by `ε * tr ρ₁` (input mass), not by `ε`. Quantumly the
continuation of a bind acts on the *whole* sub-normalized intermediate
state at once — there is no decomposition into unit-mass point inputs as in
the classical bind proof — so the continuation budget must scale with the
mass that actually reaches it; otherwise bind would pay `|α| * ε₂` instead
of `ε₂`. For density-matrix inputs (`tr ρ = 1`) the bound is `ε`, matching
the classical reading.

## The judgment

`qRHoareApprox ε P C₁ C₂ Q`: for every pair of input states admitting an
**exact** `P`-coupling, there is a per-outcome grade allocation
`δ : α → ℝ` with `∑ δ ≤ ε * tr ρ₁` and a `δ a`-graded sub-coupling of the
branch outputs over `Q a` for every outcome `a`. (Diagonal-outcome form,
finite outcome alphabets, exactly as the exact layer's bind.)

## Theorem ladder

* `qRHoareApprox_qbind` — **grade-additive bind**: `ε₁` and `ε₂` compose to
  `ε₁ + ε₂`, by per-intermediate-outcome assembly (the witnesses for the
  continuations at the sub-coupling marginals, summed per final outcome)
  plus trace-deficit bookkeeping;
* `qRHoareApprox_zero_iff` — grade-0 embedding: `qRHoareApprox 0` is
  exactly `qRHoare` (both directions; a PSD marginal gap with zero trace
  vanishes);
* `qRHoareApprox_conseq` / `qRHoareApprox_mono_eps` — consequence and grade
  monotonicity;
* `qSubCoupling_symProj_diagonal` — **sample rule**: simultaneously
  diagonal (classical) states at `ℓ¹` distance `≤ ε` admit a graded
  coupling over quantum equality at grade `ε`, via the min-diagonal
  witness. The `ℓ¹` distance of commuting states is their trace-norm
  distance. **Honest limitation**: for *non-commuting* states the Löwner
  min-overlap degenerates (two distinct pure states have no nonzero common
  dominated part), so a trace-distance-graded sample rule is genuinely
  restricted to commuting families with this deficit functional; the
  expectation-valued predicates of Li–Unruh (ICALP 2021) treat arbitrary
  non-commuting pure pairs. `QSubCoupling.of_dominated` is the general
  existence-form rule (any exactly-couplable common part upgrades to a
  graded coupling at its trace deficit);
* adequacy:
  - `IsQSubCoupling.effect_pairing_le` — at a marginal-forcing predicate,
    a graded sub-coupling bounds the difference of effect pairings
    `tr(E ρ₁) - tr(E ρ₂)` by `ε`, for every effect `E`;
  - `qRHoareApprox_wpQComp_pairing` — the D'Hondt–Panangaden pairings of
    the two programs against any outcome-indexed effect family differ by
    at most `ε * tr ρ₁`;
  - `qRHoareApprox_absDiff_prTrue_Q` — the **`qdist` shape**: for every
    distinguisher continuation `D` and every self-coupled density input,
    `absDiff (prTrue_Q (C₁ >>= D)) (prTrue_Q (C₂ >>= D)) ≤ ofReal ε` —
    this is exactly the summand of `UCMonad.QuantumUC.qdist`, so graded
    derivations land in the quantum UC security vocabulary;
  - `IsQSubCoupling.traceNormH_le` — at equal traces the output trace-norm
    distance is bounded by `2ε` (via Helstrom achievability), i.e. trace
    distance `≤ ε`;
* non-vacuity: `qRHoareApprox_symProj_absDiff_prTrue_Q_pure` instantiates
  adequacy at every pure input via the inherited `qCoupling_symProj_pure`
  (the mixed-state diagonal coupling needs the spectral theorem and is
  future work, as in the exact layer).

## References

* Li, Y., Unruh, D. — *Quantum Relational Hoare Logic with Expectations*,
  ICALP 2021, LIPIcs 198, 136:1–136:20. DOI 10.4230/LIPIcs.ICALP.2021.136
  (expectation-graded qRHL; the fully quantitative target).
* Sato, T. — *Approximate Span Liftings: Compositional Semantics of
  Relational Probabilistic Programs*, LICS 2019 — the graded-lifting
  discipline mirrored here (sub-coupling witness, domination + deficit,
  bind-additivity-first).
* Unruh, D. — *Quantum relational Hoare logic*, POPL 2019 — the exact
  coupling-based qRHL underlying the grade-0 layer.
* Barthe, G., Hsu, J., Ying, M., Yu, N., Zhou, L. — *Relational proofs for
  quantum programs*, POPL 2020.
-/

open scoped Matrix ComplexOrder ENNReal
open Matrix Classical

noncomputable section

namespace CatCrypt.Quantum.ApproxRelational

open CatCrypt.Quantum.PartialTrace
open CatCrypt.Quantum.TensorProduct
open CatCrypt.Quantum.RelationalWP

variable {d d₁ d₂ : ℕ} {α β : Type}

/-! ## Trace helpers -/

/-- Trace (real part) is monotone in the Löwner order. -/
theorem trace_re_le_of_sub_psd {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (h : (B - A).PosSemidef) : A.trace.re ≤ B.trace.re := by
  have h0 := trace_re_nonneg_of_psd h
  rw [trace_sub, Complex.sub_re] at h0
  linarith

/-- Total branch trace of an instrument is non-increasing on PSD inputs
(finite-alphabet form of `branch_stp`). -/
theorem branch_trace_re_sum_le {n : ℕ} {γ : Type} [Fintype γ] (g : QComp n γ)
    {Δ : Matrix (Fin n) (Fin n) ℂ} (hΔ : Δ.PosSemidef) :
    ∑ c, (g.branch c Δ).trace.re ≤ Δ.trace.re := by
  have h := g.branch_stp Δ hΔ
  rwa [tsum_fintype, Complex.re_sum] at h

/-! ## Support-containment helpers -/

/-- Support containment is preserved by scalar multiples. -/
theorem suppLE_smul {n : ℕ} {σ : Matrix (Fin n) (Fin n) ℂ} {P : Proj n}
    (c : ℂ) (h : SuppLE σ P) : SuppLE (c • σ) P := by
  unfold SuppLE at *
  rw [mul_smul_comm, smul_mul_assoc, h]

/-- Support containment is preserved by finite sums. -/
theorem suppLE_sum {n : ℕ} {ι : Type} {s : Finset ι}
    {F : ι → Matrix (Fin n) (Fin n) ℂ} {P : Proj n}
    (h : ∀ i ∈ s, SuppLE (F i) P) : SuppLE (∑ i ∈ s, F i) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SuppLE.zero P
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-! ## Graded quantum sub-couplings

The witness of the approximate lifting: PSD on the tensor product, support
inside the predicate, partial traces dominated by the two states, combined
two-sided trace deficit bounded by the grade. -/

/-- `σ` witnesses an `ε`-graded quantum sub-coupling of `ρ₁` and `ρ₂`
over `P`: support in `P`, marginals dominated by `ρ₁`/`ρ₂` in the Löwner
order, and combined trace deficit at most `ε`. -/
structure IsQSubCoupling (ε : ℝ) (P : Proj (d₁ * d₂))
    (σ : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ)
    (ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ) : Prop where
  psd : σ.PosSemidef
  supp : SuppLE σ P
  marg_fst_le : (ρ₁ - partialTrace₂ σ).PosSemidef
  marg_snd_le : (ρ₂ - partialTrace₁ σ).PosSemidef
  deficit : (ρ₁.trace.re - σ.trace.re) + (ρ₂.trace.re - σ.trace.re) ≤ ε

/-- **Graded quantum sub-coupling**: existence of a witness. -/
def QSubCoupling (ε : ℝ) (P : Proj (d₁ * d₂))
    (ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ) : Prop :=
  ∃ σ, IsQSubCoupling ε P σ ρ₁ ρ₂

namespace IsQSubCoupling

variable {ε ε' : ℝ} {P P' : Proj (d₁ * d₂)}
  {σ : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ}
  {ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ}

/-- The left trace deficit is non-negative (domination). -/
theorem deficit_fst_nonneg (h : IsQSubCoupling ε P σ ρ₁ ρ₂) :
    0 ≤ ρ₁.trace.re - σ.trace.re := by
  have h0 := trace_re_le_of_sub_psd h.marg_fst_le
  rw [trace_partialTrace₂] at h0
  linarith

/-- The right trace deficit is non-negative (domination). -/
theorem deficit_snd_nonneg (h : IsQSubCoupling ε P σ ρ₁ ρ₂) :
    0 ≤ ρ₂.trace.re - σ.trace.re := by
  have h0 := trace_re_le_of_sub_psd h.marg_snd_le
  rw [trace_partialTrace₁] at h0
  linarith

/-- A sub-coupling can only exist at a non-negative grade. -/
theorem eps_nonneg (h : IsQSubCoupling ε P σ ρ₁ ρ₂) : 0 ≤ ε := by
  linarith [h.deficit_fst_nonneg, h.deficit_snd_nonneg, h.deficit]

/-- The left state of a sub-coupling is PSD. -/
theorem psd_fst (h : IsQSubCoupling ε P σ ρ₁ ρ₂) : ρ₁.PosSemidef := by
  have hsum := h.marg_fst_le.add (partialTrace₂_psd σ h.psd)
  simpa using hsum

/-- The right state of a sub-coupling is PSD. -/
theorem psd_snd (h : IsQSubCoupling ε P σ ρ₁ ρ₂) : ρ₂.PosSemidef := by
  have hsum := h.marg_snd_le.add (partialTrace₁_psd σ h.psd)
  simpa using hsum

/-- Monotonicity in the grade. -/
theorem mono_eps (h : IsQSubCoupling ε P σ ρ₁ ρ₂) (hε : ε ≤ ε') :
    IsQSubCoupling ε' P σ ρ₁ ρ₂ :=
  ⟨h.psd, h.supp, h.marg_fst_le, h.marg_snd_le, le_trans h.deficit hε⟩

/-- Monotonicity along subspace inclusion of the predicate. -/
theorem mono (h : IsQSubCoupling ε P σ ρ₁ ρ₂) (hPQ : P.Le P') :
    IsQSubCoupling ε P' σ ρ₁ ρ₂ :=
  ⟨h.psd, h.supp.mono hPQ, h.marg_fst_le, h.marg_snd_le, h.deficit⟩

/-- Exact couplings embed at grade `0`: exact marginals have zero deficit. -/
theorem of_exact (h : IsQCoupling P σ ρ₁ ρ₂) :
    IsQSubCoupling 0 P σ ρ₁ ρ₂ := by
  have e₁ : ρ₁.trace = σ.trace := by rw [← h.marg_fst, trace_partialTrace₂]
  have e₂ : ρ₂.trace = σ.trace := by rw [← h.marg_snd, trace_partialTrace₁]
  refine ⟨h.psd, h.supp, ?_, ?_, ?_⟩
  · rw [h.marg_fst, sub_self]; exact Matrix.PosSemidef.zero
  · rw [h.marg_snd, sub_self]; exact Matrix.PosSemidef.zero
  · rw [e₁, e₂]; simp

/-- At a non-positive grade the sub-coupling is exact: the dominated
marginal gaps are PSD with zero trace, hence vanish. -/
theorem to_exact (h : IsQSubCoupling ε P σ ρ₁ ρ₂) (hε : ε ≤ 0) :
    IsQCoupling P σ ρ₁ ρ₂ := by
  have h1 := h.deficit_fst_nonneg
  have h2 := h.deficit_snd_nonneg
  have hd := h.deficit
  have htr₁ : (ρ₁ - partialTrace₂ σ).trace = 0 := by
    apply Complex.ext
    · rw [trace_sub, Complex.sub_re, trace_partialTrace₂, Complex.zero_re]
      linarith
    · rw [trace_im_zero_of_psd h.marg_fst_le, Complex.zero_im]
  have htr₂ : (ρ₂ - partialTrace₁ σ).trace = 0 := by
    apply Complex.ext
    · rw [trace_sub, Complex.sub_re, trace_partialTrace₁, Complex.zero_re]
      linarith
    · rw [trace_im_zero_of_psd h.marg_snd_le, Complex.zero_im]
  have hz₁ := h.marg_fst_le.trace_eq_zero_iff.mp htr₁
  have hz₂ := h.marg_snd_le.trace_eq_zero_iff.mp htr₂
  exact ⟨h.psd, h.supp, (sub_eq_zero.mp hz₁).symm, (sub_eq_zero.mp hz₂).symm⟩

end IsQSubCoupling

/-- Exact couplings embed at grade `0` (existence form). -/
theorem QSubCoupling.of_qCoupling {P : Proj (d₁ * d₂)}
    {ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (h : QCoupling P ρ₁ ρ₂) : QSubCoupling 0 P ρ₁ ρ₂ := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ, .of_exact hσ⟩

/-- **Existence-form min-overlap rule**: an exactly-couplable common part
dominated by both states upgrades to a graded sub-coupling at its combined
trace deficit. The general mixed-state min-overlap construction (choosing
the largest such common part) needs spectral machinery; this lemma is the
assembly step that any such construction feeds. -/
theorem QSubCoupling.of_dominated {P : Proj (d₁ * d₂)}
    {μ₁ ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {μ₂ ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    {ε : ℝ} (h : QCoupling P μ₁ μ₂)
    (h₁ : (ρ₁ - μ₁).PosSemidef) (h₂ : (ρ₂ - μ₂).PosSemidef)
    (hd : (ρ₁.trace.re - μ₁.trace.re) + (ρ₂.trace.re - μ₂.trace.re) ≤ ε) :
    QSubCoupling ε P ρ₁ ρ₂ := by
  obtain ⟨σ, hσ⟩ := h
  have e₁ : μ₁.trace = σ.trace := by rw [← hσ.marg_fst, trace_partialTrace₂]
  have e₂ : μ₂.trace = σ.trace := by rw [← hσ.marg_snd, trace_partialTrace₁]
  refine ⟨σ, hσ.psd, hσ.supp, ?_, ?_, ?_⟩
  · rw [hσ.marg_fst]; exact h₁
  · rw [hσ.marg_snd]; exact h₂
  · rw [e₁, e₂] at hd; exact hd

/-! ## The graded judgment -/

/-- The approximate judgment at one pair of input states: a per-outcome grade
allocation summing to at most `g` such that each pair of branch outputs admits a
graded sub-coupling over `Q a`. -/
def qRHoareAt [Fintype α] (g : ℝ) (ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ) (C₁ : QComp d₁ α) (C₂ : QComp d₂ α)
    (Q : α → Proj (d₁ * d₂)) : Prop :=
  ∃ δ : α → ℝ, (∑ a, δ a) ≤ g ∧
    ∀ a, QSubCoupling (δ a) (Q a) (C₁.branch a ρ₁) (C₂.branch a ρ₂)

/-- **ε-graded approximate quantum relational Hoare judgment**
(diagonal-outcome form, relative grading). For every pair of input states
admitting an exact `P`-coupling, there is a per-outcome grade allocation
summing to at most `ε * tr ρ₁` such that each pair of branch outputs admits
a graded sub-coupling over `Q a`. For density-matrix inputs the total
budget is `ε`. At `ε = 0` this is the exact judgment
(`qRHoareApprox_zero_iff`). -/
def qRHoareApprox [Fintype α] (ε : ℝ) (P : Proj (d₁ * d₂))
    (C₁ : QComp d₁ α) (C₂ : QComp d₂ α) (Q : α → Proj (d₁ * d₂)) : Prop :=
  ∀ ⦃ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ⦄ ⦃ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ⦄,
    QCoupling P ρ₁ ρ₂ → qRHoareAt (ε * ρ₁.trace.re) ρ₁ ρ₂ C₁ C₂ Q

/-! ### Grade-0 embedding -/

/-- The exact judgment embeds at grade `0`. -/
theorem qRHoareApprox_of_qRHoare [Fintype α] {P : Proj (d₁ * d₂)}
    {Q : α → Proj (d₁ * d₂)} {C₁ : QComp d₁ α} {C₂ : QComp d₂ α}
    (h : qRHoare P C₁ C₂ Q) : qRHoareApprox 0 P C₁ C₂ Q := by
  intro ρ₁ ρ₂ hc
  refine ⟨fun _ => 0, by simp, fun a => ?_⟩
  obtain ⟨σ, hσ⟩ := h hc a
  exact ⟨σ, .of_exact hσ⟩

/-- Grade `0` recovers the exact judgment: the per-outcome grades are
squeezed to `0` (each dominates a non-negative deficit and they sum to
`≤ 0`), and a grade-`0` sub-coupling is an exact coupling. -/
theorem qRHoare_of_qRHoareApprox_zero [Fintype α] {P : Proj (d₁ * d₂)}
    {Q : α → Proj (d₁ * d₂)} {C₁ : QComp d₁ α} {C₂ : QComp d₂ α}
    (h : qRHoareApprox 0 P C₁ C₂ Q) : qRHoare P C₁ C₂ Q := by
  intro ρ₁ ρ₂ hc a
  obtain ⟨δ, hsum, hcoup⟩ := h hc
  obtain ⟨σ, hσ⟩ := hcoup a
  have hnn : ∀ b ∈ Finset.univ, 0 ≤ δ b := by
    intro b _
    obtain ⟨σ', hσ'⟩ := hcoup b
    linarith [hσ'.deficit_fst_nonneg, hσ'.deficit_snd_nonneg, hσ'.deficit]
  have hsum0 : (∑ b, δ b) ≤ 0 := by simpa using hsum
  have hδa : δ a ≤ 0 := by
    have := Finset.single_le_sum hnn (Finset.mem_univ a)
    linarith
  exact ⟨σ, hσ.to_exact hδa⟩

/-- **Grade-0 embedding**: the graded judgment at `ε = 0` is exactly
`qRHoare`. -/
theorem qRHoareApprox_zero_iff [Fintype α] {P : Proj (d₁ * d₂)}
    {Q : α → Proj (d₁ * d₂)} {C₁ : QComp d₁ α} {C₂ : QComp d₂ α} :
    qRHoareApprox 0 P C₁ C₂ Q ↔ qRHoare P C₁ C₂ Q :=
  ⟨qRHoare_of_qRHoareApprox_zero, qRHoareApprox_of_qRHoare⟩

/-! ### Consequence and grade monotonicity -/

/-- **Consequence rule**: strengthen the precondition, weaken the
postcondition, relax the grade. -/
theorem qRHoareApprox_conseq [Fintype α] {P P' : Proj (d₁ * d₂)}
    {Q Q' : α → Proj (d₁ * d₂)} {C₁ : QComp d₁ α} {C₂ : QComp d₂ α}
    {ε ε' : ℝ} (h : qRHoareApprox ε P C₁ C₂ Q)
    (hP : P'.Le P) (hQ : ∀ a, (Q a).Le (Q' a)) (hε : ε ≤ ε') :
    qRHoareApprox ε' P' C₁ C₂ Q' := by
  intro ρ₁ ρ₂ hc
  obtain ⟨δ, hsum, hcoup⟩ := h (hc.mono hP)
  refine ⟨δ, le_trans hsum ?_, fun a => ?_⟩
  · exact mul_le_mul_of_nonneg_right hε (trace_re_nonneg_of_psd hc.psd_fst)
  · obtain ⟨σ, hσ⟩ := hcoup a
    exact ⟨σ, hσ.mono (hQ a)⟩

/-- Monotonicity in the grade alone. -/
theorem qRHoareApprox_mono_eps [Fintype α] {P : Proj (d₁ * d₂)}
    {Q : α → Proj (d₁ * d₂)} {C₁ : QComp d₁ α} {C₂ : QComp d₂ α}
    {ε ε' : ℝ} (hε : ε ≤ ε') (h : qRHoareApprox ε P C₁ C₂ Q) :
    qRHoareApprox ε' P C₁ C₂ Q :=
  qRHoareApprox_conseq h (Proj.Le.refl P) (fun a => Proj.Le.refl (Q a)) hε

/-! ### Pure and fail rules -/

/-- **Pure rule** at grade `0`. -/
theorem qRHoareApprox_qpure [Fintype α] (P : Proj (d₁ * d₂)) (a₀ : α) :
    qRHoareApprox 0 P (QComp.qpure a₀) (QComp.qpure a₀) (fun _ => P) :=
  qRHoareApprox_of_qRHoare (qRHoare_qpure P a₀)

/-- **Fail rule** at grade `0`. -/
theorem qRHoareApprox_qfail [Fintype α] (P : Proj (d₁ * d₂))
    (Q : α → Proj (d₁ * d₂)) :
    qRHoareApprox 0 P (QComp.qfail : QComp d₁ α) (QComp.qfail : QComp d₂ α) Q :=
  qRHoareApprox_of_qRHoare (qRHoare_qfail P Q)

/-! ## The bind rule (grade-additive composition)

The make-or-break theorem of the graded layer. The composite witness at a
final outcome `b` is the sum over intermediate outcomes `a` of the chosen
continuation witnesses `τ a b`, where the continuation judgment is applied
to the **marginals of the prefix sub-coupling witness** — which are exactly
coupled by the witness itself. Deficit bookkeeping: the prefix deficit
propagates through the continuations by `branch_stp` (trace
non-increasing), and the continuation deficits are paid against the
intermediate witness mass, which `branch_stp` of the prefix bounds by the
input mass. -/

/-- **Grade-additive bind rule**: an `ε₁`-judgment for the prefixes and
`ε₂`-judgments for the continuations compose to an `(ε₁ + ε₂)`-judgment
for the binds. -/
theorem qRHoareApprox_qbind [Fintype α] [Fintype β]
    {P : Proj (d₁ * d₂)} {Q : α → Proj (d₁ * d₂)} {R : β → Proj (d₁ * d₂)}
    {C₁ : QComp d₁ α} {C₂ : QComp d₂ α}
    {f₁ : α → QComp d₁ β} {f₂ : α → QComp d₂ β} {ε₁ ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    (hC : qRHoareApprox ε₁ P C₁ C₂ Q)
    (hf : ∀ a, qRHoareApprox ε₂ (Q a) (f₁ a) (f₂ a) R) :
    qRHoareApprox (ε₁ + ε₂) P (QComp.qbind C₁ f₁) (QComp.qbind C₂ f₂) R := by
  intro ρ₁ ρ₂ hin
  obtain ⟨δ, hδsum, hδ⟩ := hC hin
  choose σ hσ using hδ
  -- the prefix witnesses exactly couple their own marginals
  have hexact : ∀ a,
      QCoupling (Q a) (partialTrace₂ (σ a)) (partialTrace₁ (σ a)) :=
    fun a => ⟨σ a, (hσ a).psd, (hσ a).supp, rfl, rfl⟩
  choose δ' hδ'sum hδ' using fun a => hf a (hexact a)
  choose τ hτ using hδ'
  -- branch traces of the composites, as sums over intermediate outcomes
  have hX₁ : ∀ b, ((QComp.qbind C₁ f₁).branch b ρ₁).trace.re
      = ∑ a, ((f₁ a).branch b (C₁.branch a ρ₁)).trace.re := by
    intro b
    rw [qbind_branch_eq_sum, trace_sum, Complex.re_sum]
  have hX₂ : ∀ b, ((QComp.qbind C₂ f₂).branch b ρ₂).trace.re
      = ∑ a, ((f₂ a).branch b (C₂.branch a ρ₂)).trace.re := by
    intro b
    rw [qbind_branch_eq_sum, trace_sum, Complex.re_sum]
  have hT : ∀ b, ((∑ a, τ a b).trace.re) = ∑ a, (τ a b).trace.re := by
    intro b
    rw [trace_sum, Complex.re_sum]
  -- the composite per-outcome sub-coupling, at its actual deficit
  have hcomp : ∀ b, IsQSubCoupling
      ((((QComp.qbind C₁ f₁).branch b ρ₁).trace.re - (∑ a, τ a b).trace.re)
        + (((QComp.qbind C₂ f₂).branch b ρ₂).trace.re - (∑ a, τ a b).trace.re))
      (R b) (∑ a, τ a b)
      ((QComp.qbind C₁ f₁).branch b ρ₁) ((QComp.qbind C₂ f₂).branch b ρ₂) := by
    intro b
    refine ⟨posSemidef_sum _ fun a _ => (hτ a b).psd,
            suppLE_sum fun a _ => (hτ a b).supp, ?_, ?_, le_refl _⟩
    · rw [map_sum, qbind_branch_eq_sum, ← Finset.sum_sub_distrib]
      refine posSemidef_sum _ fun a _ => ?_
      have hsplit : (f₁ a).branch b (C₁.branch a ρ₁) - partialTrace₂ (τ a b)
          = (f₁ a).branch b (C₁.branch a ρ₁ - partialTrace₂ (σ a))
            + ((f₁ a).branch b (partialTrace₂ (σ a)) - partialTrace₂ (τ a b)) := by
        rw [map_sub]; abel
      rw [hsplit]
      exact ((f₁ a).branch_psd b _ (hσ a).marg_fst_le).add (hτ a b).marg_fst_le
    · rw [map_sum, qbind_branch_eq_sum, ← Finset.sum_sub_distrib]
      refine posSemidef_sum _ fun a _ => ?_
      have hsplit : (f₂ a).branch b (C₂.branch a ρ₂) - partialTrace₁ (τ a b)
          = (f₂ a).branch b (C₂.branch a ρ₂ - partialTrace₁ (σ a))
            + ((f₂ a).branch b (partialTrace₁ (σ a)) - partialTrace₁ (τ a b)) := by
        rw [map_sub]; abel
      rw [hsplit]
      exact ((f₂ a).branch_psd b _ (hσ a).marg_snd_le).add (hτ a b).marg_snd_le
  -- the budget: total composite deficit ≤ (ε₁ + ε₂) * tr ρ₁
  have hper : ∀ a, ∑ b,
      ((((f₁ a).branch b (C₁.branch a ρ₁)).trace.re - (τ a b).trace.re)
        + (((f₂ a).branch b (C₂.branch a ρ₂)).trace.re - (τ a b).trace.re))
      ≤ δ a + ε₂ * (σ a).trace.re := by
    intro a
    have hsplit : ∀ b,
        (((f₁ a).branch b (C₁.branch a ρ₁)).trace.re - (τ a b).trace.re)
          + (((f₂ a).branch b (C₂.branch a ρ₂)).trace.re - (τ a b).trace.re)
        = ((((f₁ a).branch b (C₁.branch a ρ₁)).trace.re
              - ((f₁ a).branch b (partialTrace₂ (σ a))).trace.re)
            + ((((f₂ a).branch b (C₂.branch a ρ₂)).trace.re
              - ((f₂ a).branch b (partialTrace₁ (σ a))).trace.re)))
          + ((((f₁ a).branch b (partialTrace₂ (σ a))).trace.re - (τ a b).trace.re)
            + (((f₂ a).branch b (partialTrace₁ (σ a))).trace.re - (τ a b).trace.re)) := by
      intro b; ring
    rw [Finset.sum_congr rfl fun b _ => hsplit b, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    have h₁ : ∑ b, (((f₁ a).branch b (C₁.branch a ρ₁)).trace.re
        - ((f₁ a).branch b (partialTrace₂ (σ a))).trace.re)
        ≤ (C₁.branch a ρ₁).trace.re - (σ a).trace.re := by
      have hb : ∀ b, ((f₁ a).branch b (C₁.branch a ρ₁)).trace.re
          - ((f₁ a).branch b (partialTrace₂ (σ a))).trace.re
          = ((f₁ a).branch b (C₁.branch a ρ₁ - partialTrace₂ (σ a))).trace.re := by
        intro b; rw [map_sub, trace_sub, Complex.sub_re]
      rw [Finset.sum_congr rfl fun b _ => hb b]
      have hstp := branch_trace_re_sum_le (f₁ a) (hσ a).marg_fst_le
      rwa [trace_sub, Complex.sub_re, trace_partialTrace₂] at hstp
    have h₂ : ∑ b, (((f₂ a).branch b (C₂.branch a ρ₂)).trace.re
        - ((f₂ a).branch b (partialTrace₁ (σ a))).trace.re)
        ≤ (C₂.branch a ρ₂).trace.re - (σ a).trace.re := by
      have hb : ∀ b, ((f₂ a).branch b (C₂.branch a ρ₂)).trace.re
          - ((f₂ a).branch b (partialTrace₁ (σ a))).trace.re
          = ((f₂ a).branch b (C₂.branch a ρ₂ - partialTrace₁ (σ a))).trace.re := by
        intro b; rw [map_sub, trace_sub, Complex.sub_re]
      rw [Finset.sum_congr rfl fun b _ => hb b]
      have hstp := branch_trace_re_sum_le (f₂ a) (hσ a).marg_snd_le
      rwa [trace_sub, Complex.sub_re, trace_partialTrace₁] at hstp
    have h₃ : ∑ b, ((((f₁ a).branch b (partialTrace₂ (σ a))).trace.re
        - (τ a b).trace.re)
        + (((f₂ a).branch b (partialTrace₁ (σ a))).trace.re - (τ a b).trace.re))
        ≤ ε₂ * (σ a).trace.re := by
      calc ∑ b, ((((f₁ a).branch b (partialTrace₂ (σ a))).trace.re
            - (τ a b).trace.re)
            + (((f₂ a).branch b (partialTrace₁ (σ a))).trace.re - (τ a b).trace.re))
          ≤ ∑ b, δ' a b := Finset.sum_le_sum fun b _ => (hτ a b).deficit
        _ ≤ ε₂ * (partialTrace₂ (σ a)).trace.re := hδ'sum a
        _ = ε₂ * (σ a).trace.re := by rw [trace_partialTrace₂]
    have hd := (hσ a).deficit
    linarith
  have hσsum : ∑ a, (σ a).trace.re ≤ ρ₁.trace.re := by
    have hle : ∀ a, (σ a).trace.re ≤ (C₁.branch a ρ₁).trace.re := by
      intro a
      have h0 := trace_re_le_of_sub_psd (hσ a).marg_fst_le
      rwa [trace_partialTrace₂] at h0
    calc ∑ a, (σ a).trace.re
        ≤ ∑ a, (C₁.branch a ρ₁).trace.re := Finset.sum_le_sum fun a _ => hle a
      _ ≤ ρ₁.trace.re := branch_trace_re_sum_le C₁ hin.psd_fst
  have hbudget : ∑ b,
      ((((QComp.qbind C₁ f₁).branch b ρ₁).trace.re - (∑ a, τ a b).trace.re)
        + (((QComp.qbind C₂ f₂).branch b ρ₂).trace.re - (∑ a, τ a b).trace.re))
      ≤ (ε₁ + ε₂) * ρ₁.trace.re := by
    have hsummand : ∀ b,
        (((QComp.qbind C₁ f₁).branch b ρ₁).trace.re - (∑ a, τ a b).trace.re)
          + (((QComp.qbind C₂ f₂).branch b ρ₂).trace.re - (∑ a, τ a b).trace.re)
        = ∑ a, ((((f₁ a).branch b (C₁.branch a ρ₁)).trace.re - (τ a b).trace.re)
            + (((f₂ a).branch b (C₂.branch a ρ₂)).trace.re - (τ a b).trace.re)) := by
      intro b
      rw [hX₁ b, hX₂ b, hT b, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
    calc ∑ b,
        ((((QComp.qbind C₁ f₁).branch b ρ₁).trace.re - (∑ a, τ a b).trace.re)
          + (((QComp.qbind C₂ f₂).branch b ρ₂).trace.re - (∑ a, τ a b).trace.re))
        = ∑ b, ∑ a,
            ((((f₁ a).branch b (C₁.branch a ρ₁)).trace.re - (τ a b).trace.re)
              + (((f₂ a).branch b (C₂.branch a ρ₂)).trace.re - (τ a b).trace.re)) :=
          Finset.sum_congr rfl fun b _ => hsummand b
      _ = ∑ a, ∑ b,
            ((((f₁ a).branch b (C₁.branch a ρ₁)).trace.re - (τ a b).trace.re)
              + (((f₂ a).branch b (C₂.branch a ρ₂)).trace.re - (τ a b).trace.re)) :=
          Finset.sum_comm
      _ ≤ ∑ a, (δ a + ε₂ * (σ a).trace.re) :=
          Finset.sum_le_sum fun a _ => hper a
      _ = (∑ a, δ a) + ε₂ * ∑ a, (σ a).trace.re := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ε₁ * ρ₁.trace.re + ε₂ * ρ₁.trace.re := by
          have hmul := mul_le_mul_of_nonneg_left hσsum hε₂
          linarith
      _ = (ε₁ + ε₂) * ρ₁.trace.re := by ring
  exact ⟨fun b =>
      ((((QComp.qbind C₁ f₁).branch b ρ₁).trace.re - (∑ a, τ a b).trace.re)
        + (((QComp.qbind C₂ f₂).branch b ρ₂).trace.re - (∑ a, τ a b).trace.re)),
    hbudget, fun b => ⟨∑ a, τ a b, hcomp b⟩⟩

/-! ## Sample rules

The pure-state diagonal coupling embeds at grade `0` (inherited from the
exact layer). The genuinely graded sample rule covers **simultaneously
diagonal (classical) states**: the min-diagonal witness — the quantum
transcription of the classical `minDiag` sub-coupling — couples them over
quantum equality at their `ℓ¹` (= trace-norm) distance. For non-commuting
states the Löwner min-overlap degenerates, so this deficit functional does
not support a general trace-distance sample rule (see the module
docstring). -/

/-- Pure states self-couple over quantum equality at grade `0`. -/
theorem qSubCoupling_symProj_pure (v : Fin d → ℂ) (hv : star v ⬝ᵥ v = 1) :
    QSubCoupling 0 (symProj d) (vecMulVec v (star v)) (vecMulVec v (star v)) :=
  QSubCoupling.of_qCoupling (qCoupling_symProj_pure v hv)

/-- The symmetric projector fixes diagonal Kronecker vectors. -/
theorem symProj_mulVec_kronVec_diag (v : Fin d → ℂ) :
    (symProj d).val *ᵥ kronVec v v = kronVec v v := by
  show ((2 : ℂ)⁻¹ • (1 + swapMat d)) *ᵥ kronVec v v = kronVec v v
  rw [smul_mulVec, add_mulVec, one_mulVec, swapMat_mulVec_kronVec_diag,
    ← two_smul ℂ (kronVec v v), smul_smul]
  norm_num

/-- Basis outer products sum to the diagonal matrix of their weights. -/
private theorem sum_smul_single_outer (r : Fin d → ℝ) :
    ∑ k, ((r k : ℂ)) • vecMulVec (Pi.single k (1 : ℂ)) (star (Pi.single k (1 : ℂ)))
      = Matrix.diagonal (fun k => (r k : ℂ)) := by
  ext i j
  rw [Matrix.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp [vecMulVec_apply, Pi.single_apply, Matrix.diagonal_apply, eq_comm]
  · intro k _ hk
    simp [vecMulVec_apply, Pi.single_apply, Ne.symm hk]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The standard basis vectors are unit vectors. -/
private theorem single_dot_star_single (k : Fin d) :
    (Pi.single k (1 : ℂ)) ⬝ᵥ star (Pi.single k (1 : ℂ)) = 1 := by
  simp [dotProduct, Pi.single_apply]

/-- **Sample rule for classical (diagonal) states**: simultaneously
diagonal states whose eigenvalue vectors are at `ℓ¹` distance `≤ ε` admit
a graded coupling over quantum equality at grade `ε`, via the min-diagonal
witness. For commuting states the `ℓ¹` distance of the eigenvalue vectors
is the trace-norm distance. -/
theorem qSubCoupling_symProj_diagonal {p q : Fin d → ℝ}
    (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k) {ε : ℝ}
    (h : ∑ k, |p k - q k| ≤ ε) :
    QSubCoupling ε (symProj d)
      (Matrix.diagonal fun k => (p k : ℂ)) (Matrix.diagonal fun k => (q k : ℂ)) := by
  classical
  set m : Fin d → ℝ := fun k => min (p k) (q k) with hm
  -- the min-diagonal witness: exact self-coupling of the common part
  have hcoup : QCoupling (symProj d)
      (Matrix.diagonal fun k => (m k : ℂ)) (Matrix.diagonal fun k => (m k : ℂ)) := by
    refine ⟨∑ k, ((m k : ℂ)) •
        vecMulVec (kronVec (Pi.single k 1) (Pi.single k 1))
          (star (kronVec (Pi.single k 1) (Pi.single k 1))), ?_, ?_, ?_, ?_⟩
    · refine posSemidef_sum _ fun k _ => ?_
      exact (posSemidef_vecMulVec_self _).smul
        (Complex.zero_le_real.mpr (le_min (hp k) (hq k)))
    · refine suppLE_sum fun k _ => ?_
      refine suppLE_smul _ (suppLE_of_mul_left
        (posSemidef_vecMulVec_self _).isHermitian ?_)
      rw [mul_vecMulVec, symProj_mulVec_kronVec_diag]
    · rw [map_sum]
      have hW : ∀ k, partialTrace₂ (((m k : ℂ)) •
          vecMulVec (kronVec (Pi.single k 1) (Pi.single k 1))
            (star (kronVec (Pi.single k 1) (Pi.single k 1))))
          = ((m k : ℂ)) • vecMulVec (Pi.single k (1 : ℂ)) (star (Pi.single k (1 : ℂ))) := by
        intro k
        rw [map_smul, vecMulVec_kronVec, partialTrace₂_kronecker,
          trace_vecMulVec, single_dot_star_single, one_smul]
      rw [Finset.sum_congr rfl fun k _ => hW k]
      exact sum_smul_single_outer m
    · rw [map_sum]
      have hW : ∀ k, partialTrace₁ (((m k : ℂ)) •
          vecMulVec (kronVec (Pi.single k 1) (Pi.single k 1))
            (star (kronVec (Pi.single k 1) (Pi.single k 1))))
          = ((m k : ℂ)) • vecMulVec (Pi.single k (1 : ℂ)) (star (Pi.single k (1 : ℂ))) := by
        intro k
        rw [map_smul, vecMulVec_kronVec, partialTrace₁_kronecker,
          trace_vecMulVec, single_dot_star_single, one_smul]
      rw [Finset.sum_congr rfl fun k _ => hW k]
      exact sum_smul_single_outer m
  refine QSubCoupling.of_dominated hcoup ?_ ?_ ?_
  · rw [Matrix.diagonal_sub]
    refine posSemidef_diagonal_iff.mpr fun k => ?_
    have hcast : ((p k : ℂ)) - ((m k : ℂ)) = ((p k - m k : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast]
    refine Complex.zero_le_real.mpr (sub_nonneg.mpr ?_)
    simp only [hm]
    exact min_le_left _ _
  · rw [Matrix.diagonal_sub]
    refine posSemidef_diagonal_iff.mpr fun k => ?_
    have hcast : ((q k : ℂ)) - ((m k : ℂ)) = ((q k - m k : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast]
    refine Complex.zero_le_real.mpr (sub_nonneg.mpr ?_)
    simp only [hm]
    exact min_le_right _ _
  · have htr : ∀ r : Fin d → ℝ,
        (Matrix.diagonal fun k => (r k : ℂ)).trace.re = ∑ k, r k := by
      intro r
      rw [Matrix.trace_diagonal, Complex.re_sum]
      simp
    rw [htr, htr, htr]
    have hkey : ∀ k, (p k - m k) + (q k - m k) = |p k - q k| := by
      intro k
      rcases le_total (p k) (q k) with hk | hk
      · rw [hm]
        simp only [min_eq_left hk]
        rw [abs_of_nonpos (by linarith)]
        ring
      · rw [hm]
        simp only [min_eq_right hk]
        rw [abs_of_nonneg (by linarith)]
        ring
    calc (∑ k, p k - ∑ k, m k) + (∑ k, q k - ∑ k, m k)
        = ∑ k, ((p k - m k) + (q k - m k)) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      _ = ∑ k, |p k - q k| := Finset.sum_congr rfl fun k _ => hkey k
      _ ≤ ε := h

/-! ## Adequacy

The target is the vocabulary the quantum UC layer actually uses: effect
pairings (D'Hondt–Panangaden), `prTrue_Q` distinguisher statistics (the
summand of `UCMonad.QuantumUC.qdist`), and the trace-norm distance. -/

/-- **Effect-pairing adequacy at the witness level**: over a
marginal-forcing predicate, a graded sub-coupling bounds the difference of
effect pairings by the grade — for every effect `0 ≤ E ≤ I`. -/
theorem IsQSubCoupling.effect_pairing_le {P : Proj (d * d)} (hP : MarginalEq P)
    {σ : Matrix (Fin (d * d)) (Fin (d * d)) ℂ}
    {ρ₁ ρ₂ : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ}
    (h : IsQSubCoupling ε P σ ρ₁ ρ₂)
    {E : Matrix (Fin d) (Fin d) ℂ} (hE : E.PosSemidef)
    (hE1 : (1 - E).PosSemidef) :
    |(E * ρ₁).trace.re - (E * ρ₂).trace.re| ≤ ε := by
  have hμ : partialTrace₁ σ = partialTrace₂ σ := (hP σ h.psd h.supp).symm
  have hkey : ∀ ρ : Matrix (Fin d) (Fin d) ℂ, (ρ - partialTrace₂ σ).PosSemidef →
      0 ≤ (E * ρ).trace.re - (E * partialTrace₂ σ).trace.re ∧
      (E * ρ).trace.re - (E * partialTrace₂ σ).trace.re
        ≤ ρ.trace.re - σ.trace.re := by
    intro ρ hΔ
    have he : (E * ρ).trace.re - (E * partialTrace₂ σ).trace.re
        = (E * (ρ - partialTrace₂ σ)).trace.re := by
      rw [mul_sub, trace_sub, Complex.sub_re]
    constructor
    · rw [he]
      exact (Complex.nonneg_iff.mp (trace_psd_mul_psd_nonneg E _ hE hΔ)).1
    · rw [he]
      have h1 : 0 ≤ ((1 - E) * (ρ - partialTrace₂ σ)).trace.re :=
        (Complex.nonneg_iff.mp (trace_psd_mul_psd_nonneg (1 - E) _ hE1 hΔ)).1
      have h2 : ((1 - E) * (ρ - partialTrace₂ σ)).trace.re
          = (ρ - partialTrace₂ σ).trace.re
            - (E * (ρ - partialTrace₂ σ)).trace.re := by
        rw [sub_mul, one_mul, trace_sub, Complex.sub_re]
      have h3 : (ρ - partialTrace₂ σ).trace.re = ρ.trace.re - σ.trace.re := by
        rw [trace_sub, Complex.sub_re, trace_partialTrace₂]
      linarith
  have h₁ := hkey ρ₁ h.marg_fst_le
  have h₂ := hkey ρ₂ (by have h0 := h.marg_snd_le; rwa [hμ] at h0)
  have hd := h.deficit
  rw [abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- **D'Hondt–Panangaden pairing adequacy**: a grade-`ε` judgment with
marginal-forcing postconditions bounds the difference of the effect-WP
pairings of the two programs by `ε * tr ρ₁`, for every outcome-indexed
effect family and every coupled input pair. -/
theorem qRHoareApprox_wpQComp_pairing [Fintype α]
    {P : Proj (d * d)} {Q : α → Proj (d * d)} {C₁ C₂ : QComp d α} {ε : ℝ}
    (h : qRHoareApprox ε P C₁ C₂ Q) (hQ : ∀ a, MarginalEq (Q a))
    {ρ₁ ρ₂ : Matrix (Fin d) (Fin d) ℂ} (hin : QCoupling P ρ₁ ρ₂)
    (E : α → QHL.Effect d) :
    |((EffectWP.wpQComp C₁ E).val * ρ₁).trace.re
      - ((EffectWP.wpQComp C₂ E).val * ρ₂).trace.re| ≤ ε * ρ₁.trace.re := by
  obtain ⟨δ, hsum, hcoup⟩ := h hin
  have e₁ : ((EffectWP.wpQComp C₁ E).val * ρ₁).trace.re
      = ∑ a, ((E a).val * C₁.branch a ρ₁).trace.re := by
    rw [EffectWP.wpQComp_adequacy, Complex.re_sum]
  have e₂ : ((EffectWP.wpQComp C₂ E).val * ρ₂).trace.re
      = ∑ a, ((E a).val * C₂.branch a ρ₂).trace.re := by
    rw [EffectWP.wpQComp_adequacy, Complex.re_sum]
  rw [e₁, e₂, ← Finset.sum_sub_distrib]
  calc |∑ a, (((E a).val * C₁.branch a ρ₁).trace.re
        - ((E a).val * C₂.branch a ρ₂).trace.re)|
      ≤ ∑ a, |((E a).val * C₁.branch a ρ₁).trace.re
        - ((E a).val * C₂.branch a ρ₂).trace.re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, δ a := by
        refine Finset.sum_le_sum fun a _ => ?_
        obtain ⟨σa, hσa⟩ := hcoup a
        exact hσa.effect_pairing_le (hQ a) (E a).psd (E a).le_one
    _ ≤ ε * ρ₁.trace.re := hsum

/-! ### Trace-distance adequacy (via Helstrom) -/

/-- **Trace-norm adequacy at the witness level**: at equal traces, a graded
sub-coupling over a marginal-forcing predicate bounds the trace-norm
distance by `2ε` (i.e. trace distance `≤ ε`), by Helstrom achievability. -/
theorem IsQSubCoupling.traceNormH_le {P : Proj (d * d)} (hP : MarginalEq P)
    {σ : Matrix (Fin (d * d)) (Fin (d * d)) ℂ}
    {ρ₁ ρ₂ : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ}
    (h : IsQSubCoupling ε P σ ρ₁ ρ₂) (htr : ρ₁.trace = ρ₂.trace)
    (hH : (ρ₁ - ρ₂).IsHermitian) :
    traceNormH (ρ₁ - ρ₂) hH ≤ 2 * ε := by
  obtain ⟨E, hE, hach⟩ := exists_effect_achieves (ρ₁ - ρ₂) hH
    (by rw [trace_sub, htr, sub_self])
  have hsplit : (E * (ρ₁ - ρ₂)).trace.re
      = (E * ρ₁).trace.re - (E * ρ₂).trace.re := by
    rw [mul_sub, trace_sub, Complex.sub_re]
  have hb := abs_le.mp (h.effect_pairing_le hP hE.1 hE.2)
  rw [hsplit] at hach
  linarith [hb.2]

/-- **Output trace-norm adequacy**: graded-related programs with
marginal-forcing postconditions and equal output traces at an outcome have
output trace-norm distance at most `2 ε tr ρ₁` at that outcome. -/
theorem qRHoareApprox_branch_traceNormH_le [Fintype α]
    {P : Proj (d * d)} {Q : α → Proj (d * d)} {C₁ C₂ : QComp d α} {ε : ℝ}
    (h : qRHoareApprox ε P C₁ C₂ Q) (hQ : ∀ a, MarginalEq (Q a))
    {ρ₁ ρ₂ : Matrix (Fin d) (Fin d) ℂ} (hin : QCoupling P ρ₁ ρ₂) (a : α)
    (htr : (C₁.branch a ρ₁).trace = (C₂.branch a ρ₂).trace)
    (hH : (C₁.branch a ρ₁ - C₂.branch a ρ₂).IsHermitian) :
    traceNormH (C₁.branch a ρ₁ - C₂.branch a ρ₂) hH ≤ 2 * (ε * ρ₁.trace.re) := by
  obtain ⟨δ, hsum, hcoup⟩ := h hin
  obtain ⟨σa, hσa⟩ := hcoup a
  have hnn : ∀ b ∈ Finset.univ, 0 ≤ δ b := by
    intro b _
    obtain ⟨σb, hσb⟩ := hcoup b
    linarith [hσb.deficit_fst_nonneg, hσb.deficit_snd_nonneg, hσb.deficit]
  have hδa : δ a ≤ ε * ρ₁.trace.re :=
    le_trans (Finset.single_le_sum hnn (Finset.mem_univ a)) hsum
  have hT := hσa.traceNormH_le (hQ a) htr hH
  linarith

/-! ### Distinguisher adequacy: the `qdist` shape -/

/-- The accept/reject post-effect family on `Bool`. -/
private def boolEff {n : ℕ} : Bool → QHL.Effect n := fun b =>
  if b then QHL.Effect.one else QHL.Effect.zero

/-- The pairing of `wpQComp` at the Bool accept effect computes the
accept-branch trace of the composite program. -/
private theorem trace_wpQComp_boolEff [Fintype α] (C : QComp d α)
    (D : α → QComp d Bool) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ((EffectWP.wpQComp C (fun a => EffectWP.wpQComp (D a) boolEff)).val * ρ).trace
      = ((QComp.qbind C D).branch true ρ).trace := by
  rw [← EffectWP.wpQComp_qbind, EffectWP.wpQComp_adequacy, Fintype.sum_bool]
  simp [boolEff, QHL.Effect.one, QHL.Effect.zero]

/-- `absDiff` of `ofReal`s from a real absolute-difference bound. -/
private theorem absDiff_ofReal_le {x y ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : |x - y| ≤ ε) :
    absDiff (ENNReal.ofReal x) (ENNReal.ofReal y) ≤ ENNReal.ofReal ε := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  refine sup_le ?_ ?_
  · rw [← ENNReal.ofReal_sub x hy]
    exact ENNReal.ofReal_le_ofReal h2
  · rw [← ENNReal.ofReal_sub y hx]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Distinguisher adequacy (the `qdist` shape)**: a grade-`ε` judgment
with marginal-forcing postconditions bounds, for every distinguisher
continuation `D` and every self-coupled density-matrix input, the
distinguishing statistic `absDiff (prTrue_Q (C₁ >>= D)) (prTrue_Q (C₂ >>= D))`
by `ofReal ε`. This is exactly the summand of the quantum UC metric
`UCMonad.QuantumUC.qdist`, so graded relational derivations bound the UC
distance at every coupled input. (The full `qdist` supremum ranges over
all density inputs; every pure input self-couples at `symProj` —
see `qRHoareApprox_symProj_absDiff_prTrue_Q_pure` — while general mixed
inputs need the spectral theorem.) -/
theorem qRHoareApprox_absDiff_prTrue_Q [Fintype α]
    {P : Proj (d * d)} {Q : α → Proj (d * d)} {C₁ C₂ : QComp d α} {ε : ℝ}
    (h : qRHoareApprox ε P C₁ C₂ Q) (hQ : ∀ a, MarginalEq (Q a))
    (ρ : DensityMatrix d) (hρ : QCoupling P ρ.val ρ.val)
    (D : α → QComp d Bool) :
    absDiff (prTrue_Q (QComp.qbind C₁ D) ρ) (prTrue_Q (QComp.qbind C₂ D) ρ)
      ≤ ENNReal.ofReal ε := by
  have hpair := qRHoareApprox_wpQComp_pairing h hQ hρ
    (fun a => EffectWP.wpQComp (D a) boolEff)
  have hb₁ := congrArg Complex.re (trace_wpQComp_boolEff C₁ D ρ.val)
  have hb₂ := congrArg Complex.re (trace_wpQComp_boolEff C₂ D ρ.val)
  rw [hb₁, hb₂] at hpair
  have htr1 : ρ.val.trace.re = 1 := by rw [ρ.tr_one, Complex.one_re]
  rw [htr1, mul_one] at hpair
  exact absDiff_ofReal_le
    (trace_re_nonneg_of_psd
      ((QComp.qbind C₁ D).branch_psd true ρ.val ρ.psd))
    (trace_re_nonneg_of_psd
      ((QComp.qbind C₂ D).branch_psd true ρ.val ρ.psd))
    hpair

/-! ### Non-vacuity: pure-state instantiation -/

/-- The density matrix of a unit vector. -/
def pureDensity (v : Fin d → ℂ) (hv : star v ⬝ᵥ v = 1) : DensityMatrix d where
  val := vecMulVec v (star v)
  psd := by
    have h := posSemidef_vecMulVec_star_self (star v)
    simpa using h
  tr_one := by rw [trace_vecMulVec, dotProduct_comm, hv]

/-- **Capstone (non-vacuity)**: programs graded-related at quantum equality
with marginal-forcing postconditions are `ε`-indistinguishable — in the
`qdist` sense — on every pure input, with no side condition: the inherited
pure-state diagonal coupling discharges the precondition. -/
theorem qRHoareApprox_symProj_absDiff_prTrue_Q_pure [Fintype α]
    {Q : α → Proj (d * d)} {C₁ C₂ : QComp d α} {ε : ℝ}
    (h : qRHoareApprox ε (symProj d) C₁ C₂ Q) (hQ : ∀ a, MarginalEq (Q a))
    (v : Fin d → ℂ) (hv : star v ⬝ᵥ v = 1) (D : α → QComp d Bool) :
    absDiff (prTrue_Q (QComp.qbind C₁ D) (pureDensity v hv))
        (prTrue_Q (QComp.qbind C₂ D) (pureDensity v hv))
      ≤ ENNReal.ofReal ε :=
  qRHoareApprox_absDiff_prTrue_Q h hQ (pureDensity v hv)
    (qCoupling_symProj_pure v hv) D

end CatCrypt.Quantum.ApproxRelational
