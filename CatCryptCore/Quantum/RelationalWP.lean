/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.EffectWP
public import CatCryptCore.Quantum.PartialTrace

@[expose] public section

set_option autoImplicit false

/-!
# Quantum Relational Weakest-Precondition Layer: Couplings and an Exact qRHoare

The exact quantum relational judgment over `QComp`, built from **liftings of
the instrument structure**: the quantum analogue of the span/coupling lifting
of `CatCrypt.Relational.SpanLifting`.

## Quantum couplings

Classically, a coupling of `d₁ : SDistr α` and `d₂ : SDistr β` over a relation
`R` is a joint distribution on `α × β` with marginals `d₁, d₂` and support
inside `R`. Quantumly there is no support-respecting joint distribution in
general; the standard replacement (Unruh POPL 2019; Barthe–Hsu–Ying–Yu–Zhou
POPL 2020) is a **state on the tensor product**: a PSD matrix `σ` on
`H₁ ⊗ H₂` whose partial traces are the two given states, and whose support
lies in the subspace cut out by an orthogonal projector `P` — the quantum
"relation". `QCoupling P ρ₁ ρ₂` packages exactly this witness.

## The judgment

`qRHoare P C₁ C₂ Q` is the **diagonal-outcome** exact relational judgment:
for every pair of input states admitting a `P`-coupling, and every classical
outcome `a`, the two branch outputs `C₁.branch a ρ₁` and `C₂.branch a ρ₂`
admit a `Q a`-coupling. This is the projective fragment of Unruh's qRHL,
specialized to instruments with matching (classical) outcome types: the
relational postcondition is indexed per outcome, and outcomes are coupled
on the diagonal.

## Theorem ladder

* `qRHoare_qpure` — the pure rule;
* `qRHoare_qfail` — both-sides-fail rule (subnormalization makes `0` a
  legitimate coupling, exactly as `SDistr.fail` couples with itself);
* `qRHoare_qbind` — the **bind rule** (finite outcome alphabets): couplings
  compose through instrument application, branchwise, by additivity of
  couplings (`QCoupling.sum`) — the bind-additivity-first discipline of the
  classical campaign;
* `qRHoare_conseq` — consequence: projector implication = subspace inclusion
  (`Proj.Le`);
* adequacy against the unary layer:
  - `QCoupling.trace_eq` — any coupling forces equal traces, hence
    `qRHoare_outcome_trace_eq`: related programs have **equal outcome
    statistics** on coupled inputs;
  - `MarginalEq` + `qRHoare_branch_eq` — for postconditions whose subspace
    forces equal marginals, the related branch outputs are **equal states**
    (so their trace distance is `0` and all measurement statistics agree);
  - `qRHoare_wpQComp_trace_eq` — the bridge to the effect-valued unary
    layer `EffectWP.wpQComp`: the D'Hondt–Panangaden pairings
    `tr(wpQComp C E · ρ)` of the two programs coincide;
  - `symProj` — the symmetric subspace `(I + SWAP)/2`, the canonical
    quantum equality predicate (Unruh's `≡quant`), with
    `marginalEq_symProj`: support in the symmetric subspace forces equal
    marginals;
  - `qCoupling_symProj_pure` — non-vacuity: every pure state couples with
    itself at `symProj`, giving `qRHoare_symProj_branch_eq_pure`: programs
    related at quantum equality agree on all pure inputs.

## Scope

The judgment couples instruments with the same outcome type, diagonally per
outcome (the general form with a relation on outcome pairs is future work).
Exactness: this is the grade-0 layer; the approximate/graded layer (the
quantum analogue of `CatCrypt.Relational.Approx`) would relax the coupling
marginals up to trace distance.

## References

* Unruh, D. — *Quantum relational Hoare logic*, Proc. ACM Program. Lang. 3,
  POPL, Article 33, 2019. DOI 10.1145/3290346.
* Barthe, G., Hsu, J., Ying, M., Yu, N., Zhou, L. — *Relational proofs for
  quantum programs*, Proc. ACM Program. Lang. 4, POPL, Article 21, 2020.
  DOI 10.1145/3371089.
* Sato, T. — *Approximate span liftings*, LICS 2019 (the classical span
  discipline this file mirrors; see `CatCrypt.Relational.SpanLifting`).
-/

open scoped Matrix ComplexOrder ENNReal
open Matrix Classical

noncomputable section

namespace CatCrypt.Quantum.RelationalWP

open CatCrypt.Quantum.PartialTrace
open CatCrypt.Quantum.TensorProduct

variable {d d₁ d₂ : ℕ} {α β : Type}

/-! ## Subspace predicates: orthogonal projectors -/

/-- A quantum relational predicate on an `n`-dimensional system: an orthogonal
projector. The relation "holds" for states supported in its range. -/
structure Proj (n : ℕ) where
  val : Matrix (Fin n) (Fin n) ℂ
  herm : val.IsHermitian
  idem : val * val = val

/-- The trivial (full-space) predicate. -/
def Proj.top (n : ℕ) : Proj n where
  val := 1
  herm := isHermitian_one
  idem := one_mul 1

/-- Subspace inclusion of projectors: `range P ⊆ range Q`, expressed
algebraically as `Q * P = P`. -/
def Proj.Le {n : ℕ} (P Q : Proj n) : Prop := Q.val * P.val = P.val

/-- The flip of the inclusion identity, by hermiticity: `P * Q = P`. -/
theorem Proj.Le.mul_flip {n : ℕ} {P Q : Proj n} (h : P.Le Q) :
    P.val * Q.val = P.val := by
  have h' := congrArg conjTranspose h
  rwa [conjTranspose_mul, P.herm, Q.herm] at h'

theorem Proj.Le.refl {n : ℕ} (P : Proj n) : P.Le P := P.idem

theorem Proj.le_top {n : ℕ} (P : Proj n) : P.Le (Proj.top n) := one_mul P.val

/-! ## Support containment -/

/-- `SuppLE σ P`: the support of `σ` lies inside the range of `P`,
expressed algebraically as `P σ P = σ`. For PSD `σ` and a projector `P`
this is the standard support condition of quantum couplings. -/
def SuppLE {n : ℕ} (σ : Matrix (Fin n) (Fin n) ℂ) (P : Proj n) : Prop :=
  P.val * σ * P.val = σ

theorem SuppLE.zero {n : ℕ} (P : Proj n) :
    SuppLE (0 : Matrix (Fin n) (Fin n) ℂ) P := by
  simp [SuppLE]

theorem SuppLE.add {n : ℕ} {σ τ : Matrix (Fin n) (Fin n) ℂ} {P : Proj n}
    (hσ : SuppLE σ P) (hτ : SuppLE τ P) : SuppLE (σ + τ) P := by
  unfold SuppLE at *
  rw [mul_add, add_mul, hσ, hτ]

/-- Support containment is monotone along subspace inclusion. -/
theorem SuppLE.mono {n : ℕ} {σ : Matrix (Fin n) (Fin n) ℂ} {P Q : Proj n}
    (hσ : SuppLE σ P) (h : P.Le Q) : SuppLE σ Q := by
  have hQP : Q.val * P.val = P.val := h
  have hPQ : P.val * Q.val = P.val := h.mul_flip
  calc Q.val * σ * Q.val
      = Q.val * (P.val * σ * P.val) * Q.val := by rw [hσ]
    _ = (Q.val * P.val) * σ * (P.val * Q.val) := by
        simp only [mul_assoc]
    _ = P.val * σ * P.val := by rw [hQP, hPQ]
    _ = σ := hσ

/-- One-sided absorption suffices for Hermitian witnesses:
`P σ = σ` gives `SuppLE σ P`. -/
theorem suppLE_of_mul_left {n : ℕ} {σ : Matrix (Fin n) (Fin n) ℂ} {P : Proj n}
    (hσ : σ.IsHermitian) (h : P.val * σ = σ) : SuppLE σ P := by
  have h2 : σ * P.val = σ := by
    have h' := congrArg conjTranspose h
    rwa [conjTranspose_mul, P.herm, hσ] at h'
  show P.val * σ * P.val = σ
  rw [h, h2]

/-! ## Quantum couplings

A coupling of `ρ₁` (on `H₁`) and `ρ₂` (on `H₂`) over the subspace predicate
`P` (on `H₁ ⊗ H₂`) is a PSD witness `σ` on the tensor product, supported in
`P`, whose partial traces are `ρ₁` and `ρ₂`. The witness-based formulation
mirrors `SpanLift` (`CatCrypt.Relational.SpanLifting`): the support condition
plays the role of the span carrier. -/

/-- `σ` witnesses a quantum coupling of `ρ₁` and `ρ₂` over `P`. -/
structure IsQCoupling (P : Proj (d₁ * d₂))
    (σ : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ)
    (ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ) : Prop where
  psd : σ.PosSemidef
  supp : SuppLE σ P
  marg_fst : partialTrace₂ σ = ρ₁
  marg_snd : partialTrace₁ σ = ρ₂

/-- **Quantum coupling** of two (sub-normalized) states over a subspace
predicate: existence of a witness state on the tensor product. -/
def QCoupling (P : Proj (d₁ * d₂))
    (ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ)
    (ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ) : Prop :=
  ∃ σ, IsQCoupling P σ ρ₁ ρ₂

theorem QCoupling.psd_fst {P : Proj (d₁ * d₂)}
    {ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (h : QCoupling P ρ₁ ρ₂) : ρ₁.PosSemidef := by
  obtain ⟨σ, hσ⟩ := h
  rw [← hσ.marg_fst]
  exact partialTrace₂_psd σ hσ.psd

theorem QCoupling.psd_snd {P : Proj (d₁ * d₂)}
    {ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (h : QCoupling P ρ₁ ρ₂) : ρ₂.PosSemidef := by
  obtain ⟨σ, hσ⟩ := h
  rw [← hσ.marg_snd]
  exact partialTrace₁_psd σ hσ.psd

/-- Any coupling forces equal traces: both marginals carry the trace of the
witness. The quantum analogue of "couplings have equal total mass". -/
theorem QCoupling.trace_eq {P : Proj (d₁ * d₂)}
    {ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (h : QCoupling P ρ₁ ρ₂) : ρ₁.trace = ρ₂.trace := by
  obtain ⟨σ, hσ⟩ := h
  rw [← hσ.marg_fst, ← hσ.marg_snd, trace_partialTrace₂, trace_partialTrace₁]

/-- The zero coupling: `0` couples with `0` over any predicate.
(Sub-normalization makes this legitimate, as for `SDistr.fail`.) -/
theorem QCoupling.zero (P : Proj (d₁ * d₂)) :
    QCoupling P (0 : Matrix (Fin d₁) (Fin d₁) ℂ)
      (0 : Matrix (Fin d₂) (Fin d₂) ℂ) :=
  ⟨0, Matrix.PosSemidef.zero, SuppLE.zero P, map_zero _, map_zero _⟩

/-- Couplings are additive: the first half of bind-additivity. -/
theorem QCoupling.add {P : Proj (d₁ * d₂)}
    {ρ₁ ρ₁' : Matrix (Fin d₁) (Fin d₁) ℂ}
    {ρ₂ ρ₂' : Matrix (Fin d₂) (Fin d₂) ℂ}
    (h : QCoupling P ρ₁ ρ₂) (h' : QCoupling P ρ₁' ρ₂') :
    QCoupling P (ρ₁ + ρ₁') (ρ₂ + ρ₂') := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨τ, hτ⟩ := h'
  exact ⟨σ + τ, hσ.psd.add hτ.psd, hσ.supp.add hτ.supp,
    by rw [map_add, hσ.marg_fst, hτ.marg_fst],
    by rw [map_add, hσ.marg_snd, hτ.marg_snd]⟩

/-- **Bind-additivity**: finite sums of coupled pairs are coupled. The
engine of the bind rule. -/
theorem QCoupling.sum {ι : Type} {P : Proj (d₁ * d₂)} {s : Finset ι}
    {F₁ : ι → Matrix (Fin d₁) (Fin d₁) ℂ}
    {F₂ : ι → Matrix (Fin d₂) (Fin d₂) ℂ}
    (h : ∀ i ∈ s, QCoupling P (F₁ i) (F₂ i)) :
    QCoupling P (∑ i ∈ s, F₁ i) (∑ i ∈ s, F₂ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using QCoupling.zero P
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Couplings are monotone along subspace inclusion of the predicate. -/
theorem QCoupling.mono {P Q : Proj (d₁ * d₂)}
    {ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (h : QCoupling P ρ₁ ρ₂) (hPQ : P.Le Q) : QCoupling Q ρ₁ ρ₂ := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ, hσ.psd, hσ.supp.mono hPQ, hσ.marg_fst, hσ.marg_snd⟩

/-! ## The exact relational judgment -/

/-- **Exact quantum relational Hoare judgment** (diagonal-outcome form).

`qRHoare P C₁ C₂ Q`: for every pair of input states that admit a coupling
over `P`, and every classical outcome `a`, the branch outputs admit a
coupling over `Q a`. This is the lifting-based qRHL of Unruh (POPL 2019) /
Barthe et al. (POPL 2020), restricted to instruments with the same outcome
alphabet and a per-outcome (diagonal) relational postcondition. -/
def qRHoare (P : Proj (d₁ * d₂)) (C₁ : QComp d₁ α) (C₂ : QComp d₂ α)
    (Q : α → Proj (d₁ * d₂)) : Prop :=
  ∀ ⦃ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ⦄ ⦃ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ⦄,
    QCoupling P ρ₁ ρ₂ →
    ∀ a : α, QCoupling (Q a) (C₁.branch a ρ₁) (C₂.branch a ρ₂)

/-! ## Structural rules -/

/-- **Pure rule**: `qpure a₀ ~ qpure a₀` preserves any coupling predicate.
On the matching outcome the branch is the identity (reuse the input
witness); on non-matching outcomes both branches are `0` (zero coupling). -/
theorem qRHoare_qpure (P : Proj (d₁ * d₂)) (a₀ : α) :
    qRHoare P (QComp.qpure a₀) (QComp.qpure a₀) (fun _ => P) := by
  rintro ρ₁ ρ₂ ⟨σ, hσ⟩ a
  by_cases h : a = a₀
  · subst h
    exact ⟨σ, hσ.psd, hσ.supp,
      by simpa [QComp.qpure] using hσ.marg_fst,
      by simpa [QComp.qpure] using hσ.marg_snd⟩
  · refine ⟨0, Matrix.PosSemidef.zero, SuppLE.zero P, ?_, ?_⟩
    · rw [map_zero]; simp [QComp.qpure, h]
    · rw [map_zero]; simp [QComp.qpure, h]

/-- **Fail rule**: `qfail ~ qfail` relates any pre to any post. -/
theorem qRHoare_qfail (P : Proj (d₁ * d₂)) (Q : α → Proj (d₁ * d₂)) :
    qRHoare P (QComp.qfail : QComp d₁ α) (QComp.qfail : QComp d₂ α) Q := by
  intro ρ₁ ρ₂ _ a
  refine ⟨0, Matrix.PosSemidef.zero, SuppLE.zero _, ?_, ?_⟩
  · rw [map_zero]; simp [QComp.qfail]
  · rw [map_zero]; simp [QComp.qfail]

/-- **Consequence rule**: strengthen the precondition, weaken the
postcondition — projector implication is subspace inclusion. -/
theorem qRHoare_conseq {P P' : Proj (d₁ * d₂)} {Q Q' : α → Proj (d₁ * d₂)}
    {C₁ : QComp d₁ α} {C₂ : QComp d₂ α}
    (h : qRHoare P C₁ C₂ Q) (hP : P'.Le P) (hQ : ∀ a, (Q a).Le (Q' a)) :
    qRHoare P' C₁ C₂ Q' :=
  fun _ _ hc a => (h (hc.mono hP) a).mono (hQ a)

/-- The branch of a bind, as a finite sum over intermediate outcomes. -/
theorem qbind_branch_eq_sum [Fintype α] {d : ℕ}
    (C : QComp d α) (f : α → QComp d β) (b : β)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (QComp.qbind C f).branch b ρ = ∑ a : α, (f a).branch b (C.branch a ρ) := by
  show (∑' a, (f a).branch b (C.branch a ρ)) = _
  exact tsum_fintype _

/-- **Bind rule** (sequential composition; finite outcome alphabet on the
intermediate type). Couplings compose through instrument application: each
intermediate outcome `a` contributes a coupling of the continuation branches
at the final outcome `b`, and bind-additivity (`QCoupling.sum`) assembles
them into a coupling of the composite branches. -/
theorem qRHoare_qbind [Fintype α]
    {P : Proj (d₁ * d₂)} {Q : α → Proj (d₁ * d₂)} {R : β → Proj (d₁ * d₂)}
    {C₁ : QComp d₁ α} {C₂ : QComp d₂ α}
    {f₁ : α → QComp d₁ β} {f₂ : α → QComp d₂ β}
    (hC : qRHoare P C₁ C₂ Q) (hf : ∀ a, qRHoare (Q a) (f₁ a) (f₂ a) R) :
    qRHoare P (QComp.qbind C₁ f₁) (QComp.qbind C₂ f₂) R := by
  intro ρ₁ ρ₂ h b
  rw [qbind_branch_eq_sum, qbind_branch_eq_sum]
  exact QCoupling.sum fun a _ => hf a (hC h a) b

/-! ## Adequacy against the unary layer

The ladder: (1) any coupling forces equal traces, so related programs have
equal outcome statistics; (2) postconditions that force equal marginals
(`MarginalEq`) turn relatedness into **equality** of branch outputs, hence
trace distance `0` and agreement of every D'Hondt–Panangaden pairing
`tr(wpQComp · E · ρ)` of the unary effect layer. -/

/-- **Equal outcome statistics**: on coupled inputs, related programs assign
every classical outcome the same probability (`tr(C.branch a ρ)`). -/
theorem qRHoare_outcome_trace_eq {P : Proj (d₁ * d₂)} {Q : α → Proj (d₁ * d₂)}
    {C₁ : QComp d₁ α} {C₂ : QComp d₂ α}
    (h : qRHoare P C₁ C₂ Q)
    {ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hin : QCoupling P ρ₁ ρ₂) (a : α) :
    (C₁.branch a ρ₁).trace = (C₂.branch a ρ₂).trace :=
  (h hin a).trace_eq

/-- A subspace predicate on `H ⊗ H` **forces equal marginals** when every
PSD state supported in it has equal partial traces. This is the class of
predicates that play the role of the diagonal `{(x, x)}` classically; the
canonical instance is the symmetric subspace `symProj` below. -/
def MarginalEq (P : Proj (d * d)) : Prop :=
  ∀ σ : Matrix (Fin (d * d)) (Fin (d * d)) ℂ, σ.PosSemidef → SuppLE σ P →
    partialTrace₂ σ = partialTrace₁ σ

/-- Couplings over a marginal-forcing predicate are couplings of **equal**
states. -/
theorem QCoupling.eq_of_marginalEq {P : Proj (d * d)} (hP : MarginalEq P)
    {ρ₁ ρ₂ : Matrix (Fin d) (Fin d) ℂ} (h : QCoupling P ρ₁ ρ₂) : ρ₁ = ρ₂ := by
  obtain ⟨σ, hσ⟩ := h
  rw [← hσ.marg_fst, ← hσ.marg_snd, hP σ hσ.psd hσ.supp]

/-- **Equality adequacy**: if every postcondition subspace forces equal
marginals, related programs produce **equal** branch outputs on coupled
inputs — in particular their trace distance is `0` and no measurement
distinguishes them. -/
theorem qRHoare_branch_eq {P : Proj (d * d)} {Q : α → Proj (d * d)}
    {C₁ C₂ : QComp d α}
    (h : qRHoare P C₁ C₂ Q) (hQ : ∀ a, MarginalEq (Q a))
    {ρ₁ ρ₂ : Matrix (Fin d) (Fin d) ℂ} (hin : QCoupling P ρ₁ ρ₂) (a : α) :
    C₁.branch a ρ₁ = C₂.branch a ρ₂ :=
  (h hin a).eq_of_marginalEq (hQ a)

/-- **Bridge to the unary effect-WP layer**: under the hypotheses of
`qRHoare_branch_eq`, the D'Hondt–Panangaden pairings of the two programs
against any outcome-indexed effect family coincide:
`tr(wpQComp C₁ E · ρ₁) = tr(wpQComp C₂ E · ρ₂)`. -/
theorem qRHoare_wpQComp_trace_eq [Fintype α]
    {P : Proj (d * d)} {Q : α → Proj (d * d)} {C₁ C₂ : QComp d α}
    (h : qRHoare P C₁ C₂ Q) (hQ : ∀ a, MarginalEq (Q a))
    {ρ₁ ρ₂ : Matrix (Fin d) (Fin d) ℂ} (hin : QCoupling P ρ₁ ρ₂)
    (E : α → QHL.Effect d) :
    ((EffectWP.wpQComp C₁ E).val * ρ₁).trace
      = ((EffectWP.wpQComp C₂ E).val * ρ₂).trace := by
  rw [EffectWP.wpQComp_adequacy, EffectWP.wpQComp_adequacy]
  exact Finset.sum_congr rfl fun a _ => by
    rw [qRHoare_branch_eq h hQ hin a]

/-! ## The symmetric subspace: quantum equality

The canonical marginal-forcing predicate is Unruh's quantum equality: the
symmetric subspace of `H ⊗ H`, i.e. the `+1` eigenspace of the SWAP
operator, with projector `(I + SWAP)/2`. Support in this subspace is
invariant under conjugation by SWAP, which exchanges the two partial
traces — so the marginals coincide. -/

/-- The index permutation on `Fin (d * d)` exchanging the two registers. -/
def swapIdx (d : ℕ) : Fin (d * d) ≃ Fin (d * d) :=
  (finProdEquiv d d).symm.trans
    ((Equiv.prodComm (Fin d) (Fin d)).trans (finProdEquiv d d))

theorem swapIdx_finProdEquiv (i k : Fin d) :
    swapIdx d (finProdEquiv d d (i, k)) = finProdEquiv d d (k, i) := by
  simp [swapIdx]

theorem swapIdx_swapIdx (i : Fin (d * d)) : swapIdx d (swapIdx d i) = i := by
  simp [swapIdx]

theorem finProdEquiv_symm_swapIdx (i : Fin (d * d)) :
    (finProdEquiv d d).symm (swapIdx d i) =
      Prod.swap ((finProdEquiv d d).symm i) := by
  simp [swapIdx]

/-- The SWAP operator on `H ⊗ H` as a permutation matrix. -/
def swapMat (d : ℕ) : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
  Matrix.of fun i j => if j = swapIdx d i then 1 else 0

theorem swapMat_apply (i j : Fin (d * d)) :
    swapMat d i j = if j = swapIdx d i then 1 else 0 := rfl

/-- The defining condition of `swapMat` is symmetric in its indices. -/
private theorem swapMat_cond_comm (i j : Fin (d * d)) :
    (j = swapIdx d i) ↔ (i = swapIdx d j) := by
  constructor
  · rintro rfl; rw [swapIdx_swapIdx]
  · rintro rfl; rw [swapIdx_swapIdx]

theorem swapMat_mul_apply (σ : Matrix (Fin (d * d)) (Fin (d * d)) ℂ)
    (i j : Fin (d * d)) : (swapMat d * σ) i j = σ (swapIdx d i) j := by
  simp [swapMat, Matrix.mul_apply, ite_mul]

theorem mul_swapMat_apply (σ : Matrix (Fin (d * d)) (Fin (d * d)) ℂ)
    (i j : Fin (d * d)) : (σ * swapMat d) i j = σ i (swapIdx d j) := by
  simp only [swapMat, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one,
    mul_zero]
  calc ∑ k, (if j = swapIdx d k then σ i k else 0)
      = ∑ k, (if k = swapIdx d j then σ i k else 0) :=
        Finset.sum_congr rfl fun k _ => if_congr (swapMat_cond_comm k j) rfl rfl
    _ = σ i (swapIdx d j) := by
        rw [Finset.sum_ite_eq' Finset.univ (swapIdx d j) (fun k => σ i k)]
        simp

/-- SWAP is an involution: `S * S = 1`. -/
theorem swapMat_mul_swapMat : swapMat d * swapMat d = 1 := by
  ext i j
  rw [swapMat_mul_apply, swapMat_apply, swapIdx_swapIdx, Matrix.one_apply]
  exact if_congr eq_comm rfl rfl

/-- SWAP is Hermitian. -/
theorem swapMat_isHermitian : (swapMat d).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, swapMat_apply]
  rw [apply_ite (star : ℂ → ℂ), star_one, star_zero]
  exact if_congr (swapMat_cond_comm j i) rfl rfl

/-- Conjugation by SWAP acts on entries by the index swap. -/
theorem swapMat_conj_apply (σ : Matrix (Fin (d * d)) (Fin (d * d)) ℂ)
    (i j : Fin (d * d)) :
    (swapMat d * σ * swapMat d) i j = σ (swapIdx d i) (swapIdx d j) := by
  rw [mul_swapMat_apply, swapMat_mul_apply]

/-- **The symmetric-subspace projector** `(I + SWAP)/2`: Unruh's quantum
equality predicate on `H ⊗ H`. -/
def symProj (d : ℕ) : Proj (d * d) where
  val := (2 : ℂ)⁻¹ • (1 + swapMat d)
  herm := by
    show ((2 : ℂ)⁻¹ • (1 + swapMat d))ᴴ = (2 : ℂ)⁻¹ • (1 + swapMat d)
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one,
      swapMat_isHermitian]
    norm_num
  idem := by
    show ((2 : ℂ)⁻¹ • (1 + swapMat d)) * ((2 : ℂ)⁻¹ • (1 + swapMat d)) = _
    rw [smul_mul_smul_comm]
    rw [show (1 + swapMat d) * (1 + swapMat d)
        = (2 : ℂ) • (1 + swapMat d) from by
      rw [add_mul, one_mul, mul_add, mul_one, swapMat_mul_swapMat, two_smul]
      abel]
    rw [smul_smul]
    norm_num

/-- SWAP absorbs into the symmetric projector from the left. -/
theorem swapMat_mul_symProj : swapMat d * (symProj d).val = (symProj d).val := by
  show swapMat d * ((2 : ℂ)⁻¹ • (1 + swapMat d)) = (2 : ℂ)⁻¹ • (1 + swapMat d)
  rw [mul_smul_comm, mul_add, mul_one, swapMat_mul_swapMat, add_comm]

/-- SWAP absorbs into the symmetric projector from the right. -/
theorem symProj_mul_swapMat : (symProj d).val * swapMat d = (symProj d).val := by
  show ((2 : ℂ)⁻¹ • (1 + swapMat d)) * swapMat d = (2 : ℂ)⁻¹ • (1 + swapMat d)
  rw [smul_mul_assoc, add_mul, one_mul, swapMat_mul_swapMat, add_comm]

/-- States supported in the symmetric subspace are SWAP-invariant. -/
theorem swapMat_conj_eq_of_suppLE_symProj
    {σ : Matrix (Fin (d * d)) (Fin (d * d)) ℂ}
    (h : SuppLE σ (symProj d)) : swapMat d * σ * swapMat d = σ := by
  conv_lhs => rw [← h]
  calc swapMat d * ((symProj d).val * σ * (symProj d).val) * swapMat d
      = (swapMat d * (symProj d).val) * σ * ((symProj d).val * swapMat d) := by
        simp only [mul_assoc]
    _ = (symProj d).val * σ * (symProj d).val := by
        rw [swapMat_mul_symProj, symProj_mul_swapMat]
    _ = σ := h

/-- **The symmetric subspace forces equal marginals**: SWAP-invariant states
have equal partial traces. -/
theorem marginalEq_symProj : MarginalEq (symProj d) := by
  intro σ _ hsupp
  have hswap := swapMat_conj_eq_of_suppLE_symProj hsupp
  have hentry : ∀ i j, σ (swapIdx d i) (swapIdx d j) = σ i j := by
    intro i j
    conv_rhs => rw [← hswap]
    rw [swapMat_conj_apply]
  ext i₁ j₁
  rw [partialTrace₂_apply, partialTrace₁_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hentry (finProdEquiv d d (i₁, k)) (finProdEquiv d d (j₁, k)),
    swapIdx_finProdEquiv, swapIdx_finProdEquiv]

/-! ## Non-vacuity: the pure-state diagonal coupling

Every pure state `vvᴴ` couples with itself at `symProj`, witnessed by the
rank-one state `(v ⊗ v)(v ⊗ v)ᴴ` — the quantum diagonal coupling. So the
equality adequacy above has actual content: programs `qRHoare`-related at
quantum equality agree on all pure inputs. -/

/-- The Kronecker product of vectors, indexed by `Fin (d₁ * d₂)`. -/
def kronVec (v : Fin d₁ → ℂ) (w : Fin d₂ → ℂ) : Fin (d₁ * d₂) → ℂ :=
  fun i => v ((finProdEquiv d₁ d₂).symm i).1 * w ((finProdEquiv d₁ d₂).symm i).2

/-- Outer products factor through the Kronecker product of vectors. -/
theorem vecMulVec_kronVec (v : Fin d₁ → ℂ) (w : Fin d₂ → ℂ) :
    vecMulVec (kronVec v w) (star (kronVec v w))
      = (vecMulVec v (star v)) ⊗ₖ (vecMulVec w (star w)) := by
  ext i j
  simp only [vecMulVec_apply, kronVec, kronecker_apply, Pi.star_apply,
    star_mul']
  ring

/-- SWAP fixes the diagonal Kronecker vector `v ⊗ v`. -/
theorem swapMat_mulVec_kronVec_diag (v : Fin d → ℂ) :
    swapMat d *ᵥ kronVec v v = kronVec v v := by
  funext i
  simp only [mulVec, dotProduct, swapMat_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (swapIdx d i) (kronVec v v)]
  simp only [Finset.mem_univ, ite_true]
  show kronVec v v (swapIdx d i) = kronVec v v i
  rw [kronVec, kronVec, finProdEquiv_symm_swapIdx]
  exact mul_comm _ _

/-- Outer products of self-starred vectors are PSD. -/
theorem posSemidef_vecMulVec_self (u : Fin (d₁ * d₂) → ℂ) :
    (vecMulVec u (star u)).PosSemidef := by
  have h := posSemidef_vecMulVec_star_self (star u)
  simpa using h

/-- **The diagonal coupling**: every pure state couples with itself over the
symmetric subspace. -/
theorem qCoupling_symProj_pure (v : Fin d → ℂ) (hv : star v ⬝ᵥ v = 1) :
    QCoupling (symProj d) (vecMulVec v (star v)) (vecMulVec v (star v)) := by
  set u : Fin (d * d) → ℂ := kronVec v v with hu
  have hpsd : (vecMulVec u (star u)).PosSemidef := posSemidef_vecMulVec_self u
  have habsorb : (symProj d).val * vecMulVec u (star u) = vecMulVec u (star u) := by
    rw [mul_vecMulVec]
    congr 1
    show ((2 : ℂ)⁻¹ • (1 + swapMat d)) *ᵥ u = u
    rw [smul_mulVec, add_mulVec, one_mulVec, hu, swapMat_mulVec_kronVec_diag,
      ← two_smul ℂ (kronVec v v), smul_smul]
    norm_num
  have hmarg : partialTrace₂ (vecMulVec u (star u)) = vecMulVec v (star v) ∧
      partialTrace₁ (vecMulVec u (star u)) = vecMulVec v (star v) := by
    rw [hu, vecMulVec_kronVec, partialTrace₂_kronecker, partialTrace₁_kronecker,
      trace_vecMulVec, dotProduct_comm, hv, one_smul]
    exact ⟨rfl, rfl⟩
  exact ⟨vecMulVec u (star u), hpsd,
    suppLE_of_mul_left hpsd.isHermitian habsorb, hmarg.1, hmarg.2⟩

/-- **Capstone**: programs related at quantum equality (with marginal-forcing
postconditions) produce equal outputs on every pure input — for each
classical outcome, the two output states are literally equal, so their trace
distance is `0` and all measurement statistics coincide. -/
theorem qRHoare_symProj_branch_eq_pure {Q : α → Proj (d * d)}
    {C₁ C₂ : QComp d α}
    (h : qRHoare (symProj d) C₁ C₂ Q) (hQ : ∀ a, MarginalEq (Q a))
    (v : Fin d → ℂ) (hv : star v ⬝ᵥ v = 1) (a : α) :
    C₁.branch a (vecMulVec v (star v)) = C₂.branch a (vecMulVec v (star v)) :=
  qRHoare_branch_eq h hQ (qCoupling_symProj_pure v hv) a

/-- Fully concrete corollary at the diagonal quantum-equality postcondition. -/
theorem qRHoare_symProj_diag_branch_eq_pure {C₁ C₂ : QComp d α}
    (h : qRHoare (symProj d) C₁ C₂ (fun _ => symProj d))
    (v : Fin d → ℂ) (hv : star v ⬝ᵥ v = 1) (a : α) :
    C₁.branch a (vecMulVec v (star v)) = C₂.branch a (vecMulVec v (star v)) :=
  qRHoare_symProj_branch_eq_pure h (fun _ => marginalEq_symProj) v hv a

end CatCrypt.Quantum.RelationalWP
