/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.RelationalWP
public import CatCryptCore.Relational.RelationalQ0Rel

/-!
# The quantum effect as a relational Q₀-monad through joint couplings over pairs of outcomes

`QComp d` relates computations with different outcome types through finitely supported graded
joint sub-couplings: for every coupling of the inputs over a precondition subspace `V` of
`H ⊗ H`, a family of positive witnesses indexed by pairs of outcomes `(a, b)`, each supported in
the subspace `Q a b`, whose partial traces are dominated by the branch outputs, with a trace
deficit at most `ε` times the input trace (`qLiftSub`). The judgement has the pure rule, the
grade-additive bind rule whose continuations take the postcondition as their precondition, and
monotonicity in the relation, the precondition and the grade.

At quantum equality (`symSub d`, the symmetric subspace, the range of `symProj d`) as
precondition and with postcondition `⨆ (_ : r a b), symSub d` for a classical relation `r`,
the judgement is a `RelQ0Lift (QComp d)` instance (`instRelQ0LiftQComp`). The negative result of
`RelationalQ0Quantum.lean` concerns the diagonal judgement, which couples the two branch outputs
at the same outcome; there `qpure a ~ qpure b` with `a ≠ b` has no grade-0 coupling. The joint
coupling over pairs puts the mass of `qpure a ~ qpure b` on the pair `(a, b)`, and the pure law
holds for every pair related by `r` (`qJointLift_pure`).

Projective relations `QRel d α β`, families of subspaces of `H ⊗ H` indexed by pairs of
outcomes, form a relation algebra (`instRelAlgebraQRel`): composition is Weaver's composition
by contraction of the middle register (the span of products of the vectors read as matrices),
converse is the image under SWAP, the graph of `f` is `⨆ (_ : f a = b), symSub d`, and the
classical shadow is `symSub d ≤ R a b`. Quantum equality is the graph of the identity
(`qGraph_id_self`) and, as a precondition, is the coupling predicate `symProj d`
(`qCouplingSub_symSub_iff`).

## Main definitions

* `RangeLE σ V`, `QCouplingSub V ρ₁ ρ₂` — support in a subspace; couplings over a subspace.
* `IsJointQSub`, `qLiftSub V ε Q C₁ C₂` — graded joint sub-couplings over pairs of outcomes and
  the precondition-relative lifting.
* `symSub d` — quantum equality as the SWAP-fixed subspace.
* `qJointLift ε r` — the lifting at classical relations; `instRelQ0LiftQComp`.
* `QRel d`, `qComp`, `qConv`, `qGraph` — projective relations; `instRelAlgebraQRel`.

## Main results

* `qLiftSub_pure`, `qLiftSub_bind`, `qLiftSub_mono_rel`, `qLiftSub_mono_pre`,
  `qLiftSub_mono_eps` — the laws of the precondition-relative lifting.
* `qJointLift_pure`, `qJointLift_bind`, `qJointLift_mono_rel`, `qJointLift_mono_eps`.
* `rangeLE_symSub_iff_suppLE`, `qCouplingSub_symSub_iff` — quantum equality as precondition.
* `qGraph_id_self` — quantum equality as the graph of the identity.

## References

* Weaver, N. — *Quantum relations*, Mem. AMS 215 (2012).
* Barthe, G., Hsu, J., Ying, M., Yu, N., Zhou, L. — *Relational proofs for quantum programs*,
  POPL 2020.
* Unruh, D. — *Quantum relational Hoare logic*, POPL 2019.

Search words: quantum coupling, joint coupling, outcome relation, relational lifting, quantum
relation, quantum equality, symmetric subspace, relation algebra, sub-coupling.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal
open Matrix

noncomputable section

namespace CatCrypt.Quantum.RelationalQ0Rel

open CatCrypt.Quantum.RelationalWP CatCrypt.Quantum.PartialTrace

variable {d : ℕ} {α β α' β' : Type}

/-! ## Support in a subspace -/

/-- `σ` maps every vector into the subspace `V`. -/
def RangeLE {n : ℕ} (σ : Matrix (Fin n) (Fin n) ℂ) (V : Submodule ℂ (Fin n → ℂ)) : Prop :=
  ∀ x, σ *ᵥ x ∈ V

/-- The zero matrix is supported in every subspace. -/
theorem RangeLE.zero {n : ℕ} (V : Submodule ℂ (Fin n → ℂ)) :
    RangeLE (0 : Matrix (Fin n) (Fin n) ℂ) V := fun x => by simp

/-- Support is monotone along subspace inclusion. -/
theorem RangeLE.mono {n : ℕ} {σ : Matrix (Fin n) (Fin n) ℂ} {V W : Submodule ℂ (Fin n → ℂ)}
    (h : RangeLE σ V) (hVW : V ≤ W) : RangeLE σ W := fun x => hVW (h x)

/-- Support in a subspace is closed under finite sums. -/
theorem RangeLE.sum {n : ℕ} {ι : Type} {s : Finset ι} {F : ι → Matrix (Fin n) (Fin n) ℂ}
    {V : Submodule ℂ (Fin n → ℂ)} (h : ∀ i ∈ s, RangeLE (F i) V) :
    RangeLE (∑ i ∈ s, F i) V := fun x => by
  rw [Matrix.sum_mulVec]
  exact Submodule.sum_mem _ fun i hi => h i hi x

/-- Only the zero matrix is supported in the zero subspace. -/
theorem RangeLE.eq_zero_of_bot {n : ℕ} {σ : Matrix (Fin n) (Fin n) ℂ}
    (h : RangeLE σ ⊥) : σ = 0 := by
  ext i j
  have hj := (Submodule.mem_bot ℂ).1 (h (Pi.single j 1))
  simpa [Matrix.mulVec_single_one] using congrFun hj i

/-- `σ` witnesses a coupling of `ρ₁` and `ρ₂` over the subspace `V` of `H ⊗ H`. -/
structure IsQCouplingSub (V : Submodule ℂ (Fin (d * d) → ℂ))
    (σ : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) (ρ₁ ρ₂ : Matrix (Fin d) (Fin d) ℂ) : Prop where
  psd : σ.PosSemidef
  range : RangeLE σ V
  marg_fst : partialTrace₂ σ = ρ₁
  marg_snd : partialTrace₁ σ = ρ₂

/-- A coupling of `ρ₁` and `ρ₂` over the subspace `V`. -/
def QCouplingSub (V : Submodule ℂ (Fin (d * d) → ℂ)) (ρ₁ ρ₂ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ σ, IsQCouplingSub V σ ρ₁ ρ₂

/-! ## Projective relations and graded joint sub-couplings -/

/-- **Projective relations** from `α` to `β`: a subspace of `H ⊗ H` for each pair of outcomes. -/
abbrev QRel (d : ℕ) (α β : Type) : Type := α → β → Submodule ℂ (Fin (d * d) → ℂ)

open Classical in
/-- A **finitely supported graded joint sub-coupling** of the branch outputs of `C₁` at `ρ₁`
and `C₂` at `ρ₂` along the projective relation `Q`: witnesses `σ p` on the finite set `S` of
pairs of outcomes, positive and supported in `Q p.1 p.2`, whose partial traces at each outcome
are dominated by the branch output there, with mass at most the input trace and trace deficit
at most `ε` times the input trace. -/
structure IsJointQSub (ε : ℝ≥0∞) (Q : QRel d α β) (C₁ : QComp d α) (C₂ : QComp d β)
    (ρ₁ ρ₂ : Matrix (Fin d) (Fin d) ℂ) (S : Finset (α × β))
    (σ : α × β → Matrix (Fin (d * d)) (Fin (d * d)) ℂ) : Prop where
  zero : ∀ p, p ∉ S → σ p = 0
  psd : ∀ p ∈ S, (σ p).PosSemidef
  range : ∀ p ∈ S, RangeLE (σ p) (Q p.1 p.2)
  dom_fst : ∀ a, (C₁.branch a ρ₁ - ∑ p ∈ S with p.1 = a, partialTrace₂ (σ p)).PosSemidef
  dom_snd : ∀ b, (C₂.branch b ρ₂ - ∑ p ∈ S with p.2 = b, partialTrace₁ (σ p)).PosSemidef
  mass : ∑ p ∈ S, (σ p).trace.re ≤ ρ₁.trace.re
  deficit : ENNReal.ofReal ((ρ₁.trace.re - ∑ p ∈ S, (σ p).trace.re)
      + (ρ₂.trace.re - ∑ p ∈ S, (σ p).trace.re)) ≤ ε * ENNReal.ofReal ρ₁.trace.re

/-- **The precondition-relative quantum lifting** along a projective relation: every coupling
of the inputs over `V` has a graded joint sub-coupling of the outputs along `Q`. -/
def qLiftSub (V : Submodule ℂ (Fin (d * d) → ℂ)) (ε : ℝ≥0∞) (Q : QRel d α β)
    (C₁ : QComp d α) (C₂ : QComp d β) : Prop :=
  ∀ ⦃ρ₁ ρ₂ : Matrix (Fin d) (Fin d) ℂ⦄, QCouplingSub V ρ₁ ρ₂ →
    ∃ S σ, IsJointQSub ε Q C₁ C₂ ρ₁ ρ₂ S σ

/-- The lifting is monotone in the relation. -/
theorem qLiftSub_mono_rel {V : Submodule ℂ (Fin (d * d) → ℂ)} {ε : ℝ≥0∞} {Q Q' : QRel d α β}
    {C₁ : QComp d α} {C₂ : QComp d β} (hQ : Q ≤ Q') (h : qLiftSub V ε Q C₁ C₂) :
    qLiftSub V ε Q' C₁ C₂ := by
  intro ρ₁ ρ₂ hc
  obtain ⟨S, σ, hσ⟩ := h hc
  exact ⟨S, σ, { hσ with range := fun p hp => (hσ.range p hp).mono (hQ p.1 p.2) }⟩

/-- The lifting is antitone in the precondition. -/
theorem qLiftSub_mono_pre {V V' : Submodule ℂ (Fin (d * d) → ℂ)} {ε : ℝ≥0∞} {Q : QRel d α β}
    {C₁ : QComp d α} {C₂ : QComp d β} (hV : V' ≤ V) (h : qLiftSub V ε Q C₁ C₂) :
    qLiftSub V' ε Q C₁ C₂ := by
  intro ρ₁ ρ₂ ⟨σ, hσ⟩
  exact h ⟨σ, { hσ with range := hσ.range.mono hV }⟩

/-- The lifting is monotone in the grade. -/
theorem qLiftSub_mono_eps {V : Submodule ℂ (Fin (d * d) → ℂ)} {ε ε' : ℝ≥0∞} {Q : QRel d α β}
    {C₁ : QComp d α} {C₂ : QComp d β} (hε : ε ≤ ε') (h : qLiftSub V ε Q C₁ C₂) :
    qLiftSub V ε' Q C₁ C₂ := by
  intro ρ₁ ρ₂ hc
  obtain ⟨S, σ, hσ⟩ := h hc
  exact ⟨S, σ, { hσ with deficit := hσ.deficit.trans (by gcongr) }⟩

/-- Over the zero precondition every pair of computations is related: the only coupled inputs
are zero. -/
theorem qLiftSub_bot {ε : ℝ≥0∞} {Q : QRel d α β} {C₁ : QComp d α} {C₂ : QComp d β} :
    qLiftSub ⊥ ε Q C₁ C₂ := by
  classical
  intro ρ₁ ρ₂ ⟨σ, hσ⟩
  have h0 : σ = 0 := hσ.range.eq_zero_of_bot
  have h₁ : ρ₁ = 0 := by rw [← hσ.marg_fst, h0, map_zero]
  have h₂ : ρ₂ = 0 := by rw [← hσ.marg_snd, h0, map_zero]
  subst h₁ h₂
  refine ⟨∅, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _
    rfl
  · simp
  · simp
  · intro a
    simpa using PosSemidef.zero
  · intro b
    simpa using PosSemidef.zero
  · simp
  · simp

/-- **Pure rule.** -/
theorem qLiftSub_pure {V : Submodule ℂ (Fin (d * d) → ℂ)} {Q : QRel d α β} {a : α} {b : β}
    (h : V ≤ Q a b) : qLiftSub V 0 Q (QComp.qpure a : QComp d α) (QComp.qpure b) := by
  classical
  intro ρ₁ ρ₂ ⟨σ₀, hσ₀⟩
  have htr₁ : σ₀.trace.re = ρ₁.trace.re := by rw [← hσ₀.marg_fst, trace_partialTrace₂]
  have htr₂ : σ₀.trace.re = ρ₂.trace.re := by rw [← hσ₀.marg_snd, trace_partialTrace₁]
  refine ⟨{(a, b)}, fun p => if p = (a, b) then σ₀ else 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp_all
  · intro p hp
    simp_all [hσ₀.psd]
  · intro p hp
    simp only [Finset.mem_singleton] at hp
    subst hp
    simpa using hσ₀.range.mono h
  · intro a'
    by_cases ha : a' = a
    · subst ha
      simp [QComp.qpure, Finset.filter_singleton, hσ₀.marg_fst, PosSemidef.zero]
    · simp [QComp.qpure, Finset.filter_singleton, ha, Ne.symm ha, PosSemidef.zero]
  · intro b'
    by_cases hb : b' = b
    · subst hb
      simp [QComp.qpure, Finset.filter_singleton, hσ₀.marg_snd, PosSemidef.zero]
    · simp [QComp.qpure, Finset.filter_singleton, hb, Ne.symm hb, PosSemidef.zero]
  · simp [htr₁]
  · simp [htr₁, ← htr₂]

/-! ## The bind rule -/

/-- A PSD summable family dominates each of its finite partial sums. -/
theorem psd_tsum_sub_sum {n : ℕ} {ι : Type} {f : ι → Matrix (Fin n) (Fin n) ℂ}
    (hpsd : ∀ i, (f i).PosSemidef) (hf : Summable f) (s : Finset ι) :
    (∑' i, f i - ∑ i ∈ s, f i).PosSemidef := by
  rw [← hf.sum_add_tsum_compl (s := s), add_sub_cancel_left]
  exact tsum_posSemidef (fun i => hpsd i) (hf.subtype _)

/-- Loewner domination is transitive. -/
theorem psd_sub_trans {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℂ} (h₁ : (A - B).PosSemidef)
    (h₂ : (B - C).PosSemidef) : (A - C).PosSemidef := by
  simpa using h₁.add h₂

/-- Domination of the branch outputs of a bind by the partial traces of the continuation
witnesses: the outputs of `C.qbind k` at `c'` dominate the sum over the first-stage witnesses
`x i` of the continuation witnesses `y i q` at `c'`. -/
theorem qbind_dom {γ γ' ι κ : Type} [DecidableEq γ] [DecidableEq γ'] (C : QComp d γ)
    (k : γ → QComp d γ') {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef) (S : Finset ι)
    (π : ι → γ) (x : ι → Matrix (Fin d) (Fin d) ℂ)
    (hx : ∀ c, (C.branch c ρ - ∑ i ∈ S with π i = c, x i).PosSemidef)
    (T' : ι → Finset κ) (π' : κ → γ') (y : ι → κ → Matrix (Fin d) (Fin d) ℂ)
    (hy : ∀ i ∈ S, ∀ c', ((k (π i)).branch c' (x i) - ∑ q ∈ T' i with π' q = c', y i q).PosSemidef)
    (c' : γ') :
    ((C.qbind k).branch c' ρ - ∑ i ∈ S, ∑ q ∈ T' i with π' q = c', y i q).PosSemidef := by
  have hb : (C.qbind k).branch c' ρ = ∑' c, (k c).branch c' (C.branch c ρ) := rfl
  have h1 : (∑ i ∈ S, (k (π i)).branch c' (x i)
      - ∑ i ∈ S, ∑ q ∈ T' i with π' q = c', y i q).PosSemidef := by
    rw [← Finset.sum_sub_distrib]
    exact posSemidef_sum _ fun i hi => hy i hi c'
  have h2 : ∑ i ∈ S, (k (π i)).branch c' (x i)
      = ∑ c ∈ S.image π, (k c).branch c' (∑ i ∈ S with π i = c, x i) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := S.image π)
      (fun i hi => Finset.mem_image_of_mem π hi)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2]
  have h3 : (∑' c, (k c).branch c' (C.branch c ρ)
      - ∑ c ∈ S.image π, (k c).branch c' (∑ i ∈ S with π i = c, x i)).PosSemidef := by
    have hsplit : ∑' c, (k c).branch c' (C.branch c ρ)
        - ∑ c ∈ S.image π, (k c).branch c' (∑ i ∈ S with π i = c, x i)
        = (∑' c, (k c).branch c' (C.branch c ρ)
            - ∑ c ∈ S.image π, (k c).branch c' (C.branch c ρ))
          + ∑ c ∈ S.image π, (k c).branch c' (C.branch c ρ - ∑ i ∈ S with π i = c, x i) := by
      simp only [map_sub, Finset.sum_sub_distrib]
      abel
    rw [hsplit]
    refine (psd_tsum_sub_sum (fun c => (k c).branch_psd c' _ (C.branch_psd c ρ hρ))
      (C.bind_summable k c' ρ) _).add (posSemidef_sum _ fun c _ => (k c).branch_psd c' _ (hx c))
  rw [hb]
  exact psd_sub_trans h3 (h2 ▸ h1)

/-- Moving the inner sums of the bind witness to the continuation witnesses. -/
theorem sum_biUnion_filter_sum {ι κ M : Type} [DecidableEq κ] [AddCommMonoid M]
    (S : Finset ι) (S' : ι → Finset κ) (τ : ι → κ → Matrix (Fin (d * d)) (Fin (d * d)) ℂ)
    (hτ : ∀ p ∈ S, ∀ q, q ∉ S' p → τ p q = 0)
    (F : Matrix (Fin (d * d)) (Fin (d * d)) ℂ →+ M) (P : κ → Prop) [DecidablePred P] :
    ∑ q ∈ S.biUnion S' with P q, F (∑ p ∈ S, τ p q)
      = ∑ p ∈ S, ∑ q ∈ S' p with P q, F (τ p q) := by
  simp_rw [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  symm
  refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_biUnion_of_mem S' hp))
    fun q _ hq => ?_
  grind

/-- **Grade-additive bind rule**: the continuations at `(a, b)` take the postcondition
`Q a b` of `C₁ ~ C₂` as their precondition. -/
theorem qLiftSub_bind {V : Submodule ℂ (Fin (d * d) → ℂ)} {ε δ : ℝ≥0∞} {Q : QRel d α β}
    {Q' : QRel d α' β'} {C₁ : QComp d α} {C₂ : QComp d β} {k₁ : α → QComp d α'}
    {k₂ : β → QComp d β'} (hm : qLiftSub V ε Q C₁ C₂)
    (hk : ∀ a b, qLiftSub (Q a b) δ Q' (k₁ a) (k₂ b)) :
    qLiftSub V (ε + δ) Q' (C₁.qbind k₁) (C₂.qbind k₂) := by
  classical
  intro ρ₁ ρ₂ hc
  obtain ⟨σ₀, hσ₀⟩ := hc
  have hρ₁ : ρ₁.PosSemidef := hσ₀.marg_fst ▸ partialTrace₂_psd _ hσ₀.psd
  have hρ₂ : ρ₂.PosSemidef := hσ₀.marg_snd ▸ partialTrace₁_psd _ hσ₀.psd
  have htr : ρ₂.trace.re = ρ₁.trace.re := by
    rw [← hσ₀.marg_fst, ← hσ₀.marg_snd, trace_partialTrace₂, trace_partialTrace₁]
  obtain ⟨S, σ, hσ⟩ := hm ⟨σ₀, hσ₀⟩
  have hcont : ∀ p : α × β, ∃ (S' : Finset (α' × β'))
      (τ : α' × β' → Matrix (Fin (d * d)) (Fin (d * d)) ℂ), p ∈ S →
      IsJointQSub δ Q' (k₁ p.1) (k₂ p.2) (partialTrace₂ (σ p)) (partialTrace₁ (σ p)) S' τ := by
    intro p
    by_cases hp : p ∈ S
    · obtain ⟨S', τ, h⟩ :=
        hk p.1 p.2 ⟨σ p, hσ.psd p hp, hσ.range p hp, rfl, rfl⟩
      exact ⟨S', τ, fun _ => h⟩
    · exact ⟨∅, 0, fun h => absurd h hp⟩
  choose S' τ hτ using hcont
  have hτz : ∀ p ∈ S, ∀ q, q ∉ S' p → τ p q = 0 := fun p hp q hq => (hτ p hp).zero q hq
  have hτpsd : ∀ p ∈ S, ∀ q, (τ p q).PosSemidef := by
    intro p hp q
    by_cases hq : q ∈ S' p
    · exact (hτ p hp).psd q hq
    · rw [hτz p hp q hq]
      exact PosSemidef.zero
  have hτrange : ∀ p ∈ S, ∀ q, RangeLE (τ p q) (Q' q.1 q.2) := by
    intro p hp q
    by_cases hq : q ∈ S' p
    · exact (hτ p hp).range q hq
    · rw [hτz p hp q hq]
      exact RangeLE.zero _
  have htrσ : ∀ p, (partialTrace₂ (σ p)).trace.re = (σ p).trace.re := fun p => by
    rw [trace_partialTrace₂]
  have htrσ' : ∀ p, (partialTrace₁ (σ p)).trace.re = (σ p).trace.re := fun p => by
    rw [trace_partialTrace₁]
  have htrF : ∀ (P : α' × β' → Prop) [DecidablePred P],
      ∑ q ∈ S.biUnion S' with P q, ((∑ p ∈ S, τ p q).trace.re)
        = ∑ p ∈ S, ∑ q ∈ S' p with P q, (τ p q).trace.re := fun P _ =>
    sum_biUnion_filter_sum S S' τ hτz
      (Complex.reAddGroupHom.comp (Matrix.traceAddMonoidHom _ ℂ)) P
  have hmass : ∑ q ∈ S.biUnion S', (∑ p ∈ S, τ p q).trace.re
      = ∑ p ∈ S, ∑ q ∈ S' p, (τ p q).trace.re := by
    simpa using htrF (fun _ => True)
  have hpt₂ : ∀ (P : α' × β' → Prop) [DecidablePred P],
      ∑ q ∈ S.biUnion S' with P q, partialTrace₂ (∑ p ∈ S, τ p q)
        = ∑ p ∈ S, ∑ q ∈ S' p with P q, partialTrace₂ (τ p q) := fun P _ =>
    sum_biUnion_filter_sum S S' τ hτz (partialTrace₂ : _ →ₗ[ℂ] _).toAddMonoidHom P
  have hpt₁ : ∀ (P : α' × β' → Prop) [DecidablePred P],
      ∑ q ∈ S.biUnion S' with P q, partialTrace₁ (∑ p ∈ S, τ p q)
        = ∑ p ∈ S, ∑ q ∈ S' p with P q, partialTrace₁ (τ p q) := fun P _ =>
    sum_biUnion_filter_sum S S' τ hτz (partialTrace₁ : _ →ₗ[ℂ] _).toAddMonoidHom P
  refine ⟨S.biUnion S', fun q => ∑ p ∈ S, τ p q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    refine Finset.sum_eq_zero fun p hp => hτz p hp q fun hq' => hq ?_
    exact Finset.mem_biUnion.2 ⟨p, hp, hq'⟩
  · intro q _
    exact posSemidef_sum _ fun p hp => hτpsd p hp q
  · intro q _
    exact RangeLE.sum fun p hp => hτrange p hp q
  · intro a'
    rw [hpt₂ (fun q => q.1 = a')]
    exact qbind_dom C₁ k₁ hρ₁ S Prod.fst (fun p => partialTrace₂ (σ p)) hσ.dom_fst S' Prod.fst
      (fun p q => partialTrace₂ (τ p q)) (fun p hp c' => (hτ p hp).dom_fst c') a'
  · intro b'
    rw [hpt₁ (fun q => q.2 = b')]
    exact qbind_dom C₂ k₂ hρ₂ S Prod.snd (fun p => partialTrace₁ (σ p)) hσ.dom_snd S' Prod.snd
      (fun p q => partialTrace₁ (τ p q)) (fun p hp c' => (hτ p hp).dom_snd c') b'
  · rw [hmass]
    refine le_trans (Finset.sum_le_sum fun p hp => ?_) hσ.mass
    simpa [htrσ] using (hτ p hp).mass
  · have hB : ∀ p ∈ S, ENNReal.ofReal (((σ p).trace.re - ∑ q ∈ S' p, (τ p q).trace.re)
        + ((σ p).trace.re - ∑ q ∈ S' p, (τ p q).trace.re))
          ≤ δ * ENNReal.ofReal (σ p).trace.re := fun p hp => by
      simpa [htrσ, htrσ'] using (hτ p hp).deficit
    have hBnn : ∀ p ∈ S, 0 ≤ ((σ p).trace.re - ∑ q ∈ S' p, (τ p q).trace.re)
        + ((σ p).trace.re - ∑ q ∈ S' p, (τ p q).trace.re) := fun p hp => by
      have := (hτ p hp).mass
      rw [htrσ] at this
      linarith
    have hσnn : ∀ p ∈ S, 0 ≤ (σ p).trace.re := fun p hp => trace_re_nonneg_of_psd (hσ.psd p hp)
    have hsplit : (ρ₁.trace.re - ∑ q ∈ S.biUnion S', (∑ p ∈ S, τ p q).trace.re)
        + (ρ₂.trace.re - ∑ q ∈ S.biUnion S', (∑ p ∈ S, τ p q).trace.re)
        = ((ρ₁.trace.re - ∑ p ∈ S, (σ p).trace.re) + (ρ₂.trace.re - ∑ p ∈ S, (σ p).trace.re))
          + ∑ p ∈ S, (((σ p).trace.re - ∑ q ∈ S' p, (τ p q).trace.re)
            + ((σ p).trace.re - ∑ q ∈ S' p, (τ p q).trace.re)) := by
      rw [hmass, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [hsplit]
    calc _ ≤ ENNReal.ofReal ((ρ₁.trace.re - ∑ p ∈ S, (σ p).trace.re)
            + (ρ₂.trace.re - ∑ p ∈ S, (σ p).trace.re))
          + ENNReal.ofReal (∑ p ∈ S, (((σ p).trace.re - ∑ q ∈ S' p, (τ p q).trace.re)
            + ((σ p).trace.re - ∑ q ∈ S' p, (τ p q).trace.re))) := ENNReal.ofReal_add_le
      _ ≤ ε * ENNReal.ofReal ρ₁.trace.re + ∑ p ∈ S, δ * ENNReal.ofReal (σ p).trace.re := by
          rw [ENNReal.ofReal_sum_of_nonneg hBnn]
          exact add_le_add hσ.deficit (Finset.sum_le_sum hB)
      _ ≤ ε * ENNReal.ofReal ρ₁.trace.re + δ * ENNReal.ofReal ρ₁.trace.re := by
          rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg hσnn]
          gcongr
          exact hσ.mass
      _ = (ε + δ) * ENNReal.ofReal ρ₁.trace.re := (add_mul _ _ _).symm

/-! ## Quantum equality as a subspace -/

/-- **Quantum equality** as a subspace of `H ⊗ H`: the vectors fixed by SWAP, the symmetric
subspace. -/
def symSub (d : ℕ) : Submodule ℂ (Fin (d * d) → ℂ) where
  carrier := {v | swapMat d *ᵥ v = v}
  add_mem' := by
    intro v w hv hw
    simp_all [Matrix.mulVec_add]
  zero_mem' := by simp
  smul_mem' := by
    intro c v hv
    simp_all [Matrix.mulVec_smul]

/-- The unfolding lemma of `symSub`. -/
theorem mem_symSub {v : Fin (d * d) → ℂ} : v ∈ symSub d ↔ swapMat d *ᵥ v = v := Iff.rfl

/-- The symmetric subspace is the range of the projector `symProj d`. -/
theorem symProj_mulVec_eq_iff {v : Fin (d * d) → ℂ} :
    (symProj d).val *ᵥ v = v ↔ v ∈ symSub d := by
  rw [mem_symSub]
  simp only [symProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  constructor
  · intro h
    ext i
    have hi := congrFun h i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi
    linear_combination 2 * hi
  · intro h
    ext i
    have hi := congrFun h i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [hi]
    ring

/-- SWAP fixes the range of `symProj d`. -/
theorem swapMat_mulVec_symProj (x : Fin (d * d) → ℂ) :
    swapMat d *ᵥ ((symProj d).val *ᵥ x) = (symProj d).val *ᵥ x := by
  rw [Matrix.mulVec_mulVec, swapMat_mul_symProj]

/-- For a Hermitian witness, support in the symmetric subspace is support in `symProj d`. -/
theorem rangeLE_symSub_iff_suppLE {σ : Matrix (Fin (d * d)) (Fin (d * d)) ℂ}
    (hσ : σ.IsHermitian) : RangeLE σ (symSub d) ↔ SuppLE σ (symProj d) := by
  constructor
  · intro h
    refine suppLE_of_mul_left hσ (Matrix.ext_of_mulVec_single fun i => ?_)
    rw [← Matrix.mulVec_mulVec]
    exact symProj_mulVec_eq_iff.2 (h _)
  · intro h x
    have hx : σ *ᵥ x = (symProj d).val *ᵥ ((σ * (symProj d).val) *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, ← mul_assoc, h]
    rw [mem_symSub, hx, swapMat_mulVec_symProj]

/-- **Quantum equality as the precondition**: couplings over the symmetric subspace are the
couplings over `symProj d`. -/
theorem qCouplingSub_symSub_iff {ρ₁ ρ₂ : Matrix (Fin d) (Fin d) ℂ} :
    QCouplingSub (symSub d) ρ₁ ρ₂ ↔ QCoupling (symProj d) ρ₁ ρ₂ := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, hσ.psd, (rangeLE_symSub_iff_suppLE hσ.psd.isHermitian).1 hσ.range, hσ.marg_fst,
      hσ.marg_snd⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, hσ.psd, (rangeLE_symSub_iff_suppLE hσ.psd.isHermitian).2 hσ.supp, hσ.marg_fst,
      hσ.marg_snd⟩

/-! ## The lifting at classical relations -/

/-- The projective relation of a classical relation: quantum equality at related outcomes and
the zero subspace elsewhere. -/
def ofClassical (r : α → β → Prop) : QRel d α β := fun a b => ⨆ (_ : r a b), symSub d

/-- **The joint quantum lifting** at a classical relation `r`: from inputs coupled over quantum
equality, a graded joint sub-coupling of the outputs over the pairs of outcomes related by `r`,
each witness supported in quantum equality. -/
def qJointLift (ε : ℝ≥0∞) (r : α → β → Prop) (C₁ : QComp d α) (C₂ : QComp d β) : Prop :=
  qLiftSub (symSub d) ε (ofClassical r) C₁ C₂

/-- **Pure rule** at every related pair of outcomes, the matched pair included. -/
theorem qJointLift_pure {a : α} {b : β} {r : α → β → Prop} (hab : r a b) :
    qJointLift 0 r (QComp.qpure a : QComp d α) (QComp.qpure b) :=
  qLiftSub_pure (le_iSup_of_le hab le_rfl)

/-- **Grade-additive bind rule** at classical relations, for arbitrary outcome types. -/
theorem qJointLift_bind {ε δ : ℝ≥0∞} {r : α → β → Prop} {s : α' → β' → Prop}
    {C₁ : QComp d α} {C₂ : QComp d β} {k₁ : α → QComp d α'} {k₂ : β → QComp d β'}
    (hm : qJointLift ε r C₁ C₂) (hk : ∀ a b, r a b → qJointLift δ s (k₁ a) (k₂ b)) :
    qJointLift (ε + δ) s (C₁.qbind k₁) (C₂.qbind k₂) := by
  refine qLiftSub_bind hm fun a b => ?_
  by_cases h : r a b
  · exact qLiftSub_mono_pre (iSup_le fun _ => le_rfl) (hk a b h)
  · have hbot : ofClassical (d := d) r a b = ⊥ := by simp [ofClassical, h]
    rw [hbot]
    exact qLiftSub_bot

/-- The joint lifting is monotone in the classical relation. -/
theorem qJointLift_mono_rel {ε : ℝ≥0∞} {r s : α → β → Prop} {C₁ : QComp d α}
    {C₂ : QComp d β} (hrs : ∀ a b, r a b → s a b) (h : qJointLift ε r C₁ C₂) :
    qJointLift ε s C₁ C₂ :=
  qLiftSub_mono_rel (fun a b => iSup_le fun hab => le_iSup_of_le (hrs a b hab) le_rfl) h

/-- The joint lifting is monotone in the grade. -/
theorem qJointLift_mono_eps {ε ε' : ℝ≥0∞} {r : α → β → Prop} {C₁ : QComp d α}
    {C₂ : QComp d β} (hε : ε ≤ ε') (h : qJointLift ε r C₁ C₂) : qJointLift ε' r C₁ C₂ :=
  qLiftSub_mono_eps hε h

/-- **`QComp d` is a graded relational lifting at classical relations** through the joint
quantum lifting. -/
instance instRelQ0LiftQComp : RelQ0Lift (QComp d) where
  pure' := QComp.qpure
  bind' := QComp.qbind
  liftR := qJointLift
  liftR_pure h := qJointLift_pure h
  liftR_bind hm hk := qJointLift_bind hm hk
  liftR_mono_rel hRS h := qJointLift_mono_rel hRS h
  liftR_mono_eps hε h := qJointLift_mono_eps hε h

/-! ## Projective relations as a relation algebra -/

/-- A vector of `H ⊗ H` read as a `d × d` matrix. -/
def vecMat (v : Fin (d * d) → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => v (TensorProduct.finProdEquiv d d (i, j))

/-- A `d × d` matrix read as a vector of `H ⊗ H`. -/
def matVec (M : Matrix (Fin d) (Fin d) ℂ) : Fin (d * d) → ℂ :=
  fun k => M ((TensorProduct.finProdEquiv d d).symm k).1
    ((TensorProduct.finProdEquiv d d).symm k).2

/-- Reading a matrix as a vector and back is the identity. -/
@[simp] theorem vecMat_matVec (M : Matrix (Fin d) (Fin d) ℂ) : vecMat (matVec M) = M := by
  ext i j
  simp [vecMat, matVec]

/-- Reading a vector as a matrix and back is the identity. -/
@[simp] theorem matVec_vecMat (v : Fin (d * d) → ℂ) : matVec (vecMat v) = v := by
  ext k
  simp [vecMat, matVec]

/-- Contraction of the second register of `v` with the first register of `w`: the product of
the vectors read as matrices. -/
def vContract (v w : Fin (d * d) → ℂ) : Fin (d * d) → ℂ := matVec (vecMat v * vecMat w)

/-- The vector of the identity matrix, the unnormalised maximally entangled vector. -/
def idVec (d : ℕ) : Fin (d * d) → ℂ := matVec 1

/-- Contraction with the identity vector is the identity. -/
theorem vContract_idVec (v : Fin (d * d) → ℂ) : vContract v (idVec d) = v := by
  simp [vContract, idVec]

/-- SWAP acts on vectors by the index swap. -/
theorem swapMat_mulVec_apply (v : Fin (d * d) → ℂ) (i : Fin (d * d)) :
    (swapMat d *ᵥ v) i = v (swapIdx d i) := by
  simp [swapMat, Matrix.mulVec, dotProduct]

/-- The identity vector lies in quantum equality. -/
theorem idVec_mem_symSub : idVec d ∈ symSub d := by
  rw [mem_symSub]
  ext i
  rw [swapMat_mulVec_apply]
  simp only [idVec, matVec, finProdEquiv_symm_swapIdx, Prod.fst_swap, Prod.snd_swap,
    Matrix.one_apply]
  grind

/-- In positive dimension the identity vector is nonzero. -/
theorem idVec_ne_zero [NeZero d] : idVec d ≠ 0 := by
  intro h
  have h0 := congrFun h (TensorProduct.finProdEquiv d d (0, 0))
  simp only [idVec, matVec, Pi.zero_apply] at h0
  rw [Equiv.symm_apply_apply] at h0
  simp at h0

/-- **Weaver composition** of projective relations: the span of the contractions of vectors of
`R a b` with vectors of `S b c`, joined over the middle outcome `b`. -/
def qComp {γ : Type} (R : QRel d α β) (S : QRel d β γ) : QRel d α γ :=
  fun a c => ⨆ b, Submodule.span ℂ (Set.image2 vContract (R a b) (S b c))

/-- The **converse** of a projective relation: the image under SWAP. -/
def qConv (R : QRel d α β) : QRel d β α := fun b a => (R a b).map (swapMat d).mulVecLin

/-- The **graph** of a function: quantum equality at `(a, f a)`. -/
def qGraph (f : α → β) : QRel d α β := fun a b => ⨆ (_ : f a = b), symSub d

/-- Membership in the SWAP image of a subspace. -/
theorem mem_map_swap {V : Submodule ℂ (Fin (d * d) → ℂ)} {w : Fin (d * d) → ℂ} :
    w ∈ V.map (swapMat d).mulVecLin ↔ swapMat d *ᵥ w ∈ V := by
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [Matrix.mulVec_mulVec, swapMat_mul_swapMat] using hy
  · intro h
    exact ⟨_, h, by simp [Matrix.mulVec_mulVec, swapMat_mul_swapMat]⟩

/-- **Projective relations form a relation algebra**, with classical shadow
`symSub d ≤ R a b`. -/
instance instRelAlgebraQRel [NeZero d] : RelAlgebra (QRel d) where
  instLattice _ _ := inferInstance
  conv := qConv
  comp := qComp
  graph := qGraph
  Holds R a b := symSub d ≤ R a b
  conv_conv R := by
    funext a b
    simp only [qConv]
    rw [← Submodule.map_comp, ← Matrix.mulVecLin_mul, swapMat_mul_swapMat, Matrix.mulVecLin_one,
      Submodule.map_id]
  conv_mono h := fun b a => Submodule.map_mono (h a b)
  comp_mono hR hS := fun a c =>
    iSup_mono fun b => Submodule.span_mono (Set.image2_subset (hR a b) (hS b c))
  holds_mono h hab := hab.trans (h _ _)
  holds_graph f a b := by
    constructor
    · intro h
      by_contra hne
      have hbot : qGraph (d := d) f a b = ⊥ := by simp [qGraph, hne]
      have hid := h idVec_mem_symSub
      rw [hbot, Submodule.mem_bot] at hid
      exact idVec_ne_zero hid
    · rintro rfl
      exact le_iSup_of_le rfl le_rfl
  holds_conv R a b := by
    constructor
    · intro h v hv
      have := mem_map_swap.1 (h hv)
      rwa [mem_symSub.1 hv] at this
    · intro h v hv
      refine mem_map_swap.2 ?_
      rw [mem_symSub.1 hv]
      exact h hv
  holds_comp {_ _ _ _ _ _ b _} hab hbc := by
    intro v hv
    refine Submodule.mem_iSup_of_mem b ?_
    rw [← vContract_idVec v]
    exact Submodule.subset_span ⟨v, hab hv, idVec d, hbc idVec_mem_symSub, rfl⟩

/-- **Quantum equality is the graph of the identity.** -/
theorem qGraph_id_self (a : α) : qGraph (d := d) id a a = symSub d := by
  simp [qGraph]

/-- The pure rule at the graph of a function, from quantum-equal inputs. -/
theorem qLiftSub_pure_qGraph (f : α → β) (a : α) :
    qLiftSub (symSub d) 0 (qGraph f) (QComp.qpure a : QComp d α) (QComp.qpure (f a)) :=
  qLiftSub_pure (le_iSup_of_le rfl le_rfl)

end CatCrypt.Quantum.RelationalQ0Rel
