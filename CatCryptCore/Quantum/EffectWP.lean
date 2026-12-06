/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QHL
public import CatCryptCore.Quantum.DualMap
import Mathlib.Tactic.TypeStar
import Mathlib.Tactic.Linter.Style

@[expose] public section

set_option autoImplicit false

/-!
# Effect-Valued Weakest Preconditions (Heisenberg Dual)

The quantum weakest-precondition transformer of D'Hondt–Panangaden: a quantum
predicate is an **effect** (a positive operator `E` with `0 ≤ E ≤ I` in the
Löwner order), and the weakest precondition of a channel `Φ` at postcondition
`E` is the **Heisenberg-picture dual** `Φ†(E)`, characterized by the duality

```
tr(Φ†(E) · ρ) = tr(E · Φ(ρ))
```

(`wpQ_adequacy` / `wpQComp_adequacy` below): the precondition assigns to every
input state exactly the probability that the postcondition measurement accepts
the output state.

## Why this is a standalone structure (the `mvcgen` extension direction)

This file is the effect-module-valued analogue of `Std.Do`'s `PredTrans`, and
deliberately **not** an instance of it:

* the carrier is the effect module of effects on `ℂ^d` under the Löwner order —
  neither `Prop`-valued (`SPred`) nor a complete lattice (binary meets of
  effects do not generally exist);
* the Heisenberg dual is linear, hence monotone (`wpQ_mono`) but **not
  conjunctive** — and conjunctivity (`PredTrans.conjunctiveRaw`) is exactly the
  healthiness condition `Std.Do` bakes into its specification monad, so
  `mvcgen`'s framework cannot host this transformer.

It is instead the quantum instance of the order-enriched generic wp recipe
(Hasuo, TCS 604, 2015), structurally parallel to VCVio's `MAlgOrdered`
expectation transformer (monotone-only, carrier `ℝ≥0∞`): same `μ_pure`/
bind-monotonicity interface, third carrier. In the effectus reading
(`CatCryptCore/Category/Effectus.lean`), `wpQ` is predicate substitution along a
Kleisli morphism: precomposition acting on the effect module of predicates.

## What this file provides

* `posSemidef_of_trace_mul_psd_nonneg` — Löwner positivity from traces against
  states (the bridge between the Schrödinger and Heisenberg pictures);
* `dualMap_one_le_one` — trace-nonincreasing channels have sub-unital duals,
  so duals of sub-channels preserve effects (`isEffect_dualMap`);
* `wpQ` — the effect-valued transformer for a single positive
  trace-nonincreasing map, with adequacy, identity, monotonicity, and
  composition laws;
* `wpQComp` — the transformer for a quantum instrument `QComp d α` with
  finitely many outcomes: one post-effect per classical outcome, summed over
  per-branch duals. Laws: adequacy, `wpQComp_qpure` (= `wp_pure`),
  `wpQComp_qbind` (= `wp_bind`), validity `qHoare_wpQComp`, and the
  defining **weakest** property `wpQComp_weakest`: any valid precondition
  dominates `wpQComp` in the Löwner order; together they give
  `qHoare_iff_wpQComp_le`, the upper-bound triple as `wp(C, Q) ⪯ P`;
* `wpQCompPartial` — the partial-correctness variant: the trace defect of the
  subnormalized instrument (`branch_stp`) is a failure barrel, and assigning
  it `I` instead of `0` is the quantum mirror of `Std.Do`'s `⇓?` vs `⇓`
  (and of Hasuo's `τ_partial` vs `τ_total`);
* transformer laws `wpQComp_qfail`, `wpQComp_unitaryChannel`,
  `wpQComp_measureOps`, and the frame law `wpQComp_localOp₁` for the effect
  `Effect.kronOne d₂ E = E ⊗ I` with an identity spectator register.

The scalar pairing `tr(wpQComp(Q) · ρ)` recovers `QHL.wp`
(`wpQComp_trace_eq_wp`), connecting this transformer to the qHL judgment of
`Quantum/QHL.lean`; one floor down, the diamond-norm/`qIndist` layer
plays the role `sdist` plays classically.

## References

* D'Hondt, E. & Panangaden, P. — *Quantum weakest preconditions*,
  Mathematical Structures in Computer Science 16(3), pp. 429–451, 2006.
  DOI 10.1017/S0960129506005251.
* Hasuo, I. — *Generic weakest precondition semantics from monads enriched
  with order*, Theoretical Computer Science 604, pp. 2–29, 2015.
* Ying, M. — *Floyd–Hoare Logic for Quantum Programs*, ACM TOPLAS 33(6), 2011.
* Cho, K., Jacobs, B., Westerbaan, B. & Westerbaan, A. — *An introduction to
  effectus theory*, arXiv:1512.05813, 2015.
-/

open scoped Matrix ComplexOrder MatrixOrder
open Matrix Classical

noncomputable section

namespace CatCrypt.Quantum.EffectWP

open QHL (Effect)

variable {d : ℕ} {α β : Type}

/-! ## Dual-map algebra

`dualMap` (from `CPMap.lean`) is the Heisenberg dual w.r.t. the
Hilbert–Schmidt pairing; its functoriality (`dualMap_id`, `dualMap_zero`,
`dualMap_comp`) and `ext_of_trace_mul` are in `CatCryptCore.Quantum.DualMap`. -/

section DualAlgebra

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## Löwner positivity from traces against states -/

omit [DecidableEq ι] in
private theorem quadForm_eq_trace (M : Matrix ι ι ℂ) (x : ι → ℂ) :
    star x ⬝ᵥ M.mulVec x = (M * vecMulVec x (star x)).trace := by
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

omit [DecidableEq ι] in
private theorem posSemidef_outer (x : ι → ℂ) :
    (vecMulVec x (star x)).PosSemidef := by
  have h := posSemidef_vecMulVec_star_self (star x)
  simpa using h

omit [DecidableEq ι] in
/-- A Hermitian matrix whose trace pairing against every PSD matrix is
    nonnegative is itself PSD. (Pairing against rank-1 states recovers all
    quadratic forms.) -/
theorem posSemidef_of_trace_mul_psd_nonneg {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian)
    (h : ∀ B : Matrix ι ι ℂ, B.PosSemidef → 0 ≤ (A * B).trace) :
    A.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  exact ⟨hA, fun x => by rw [quadForm_eq_trace]; exact h _ (posSemidef_outer x)⟩

omit [DecidableEq ι] in
/-- Hermitian matrices are separated by trace pairings against PSD matrices.
    Antisymmetry of the Löwner order. -/
theorem ext_of_trace_mul_psd {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ ρ : Matrix ι ι ℂ, ρ.PosSemidef → (A * ρ).trace = (B * ρ).trace) :
    A = B := by
  have h₁ : (B - A).PosSemidef :=
    posSemidef_of_trace_mul_psd_nonneg (hB.sub hA) fun ρ hρ => by
      rw [sub_mul, trace_sub, h ρ hρ, sub_self]
  have h₂ : (A - B).PosSemidef :=
    posSemidef_of_trace_mul_psd_nonneg (hA.sub hB) fun ρ hρ => by
      rw [sub_mul, trace_sub, h ρ hρ, sub_self]
  exact le_antisymm (Matrix.le_iff.mpr h₁) (Matrix.le_iff.mpr h₂)

/-! ## Sub-unitality of the dual

`tp_iff_dual_unital` (CPMap.lean) handles the trace-preserving case; here is
the sub-trace-preserving generalization needed for `QComp`'s subnormalized
branches: trace-nonincreasing channels have **sub-unital** duals. -/

/-- The dual of a positive trace-nonincreasing map is sub-unital:
    `Φ†(I) ≤ I` in the Löwner order. -/
theorem dualMap_one_le_one (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (hpos : IsPositiveMap Φ) (hstp : IsSTP Φ) :
    (1 - dualMap Φ 1).PosSemidef := by
  have hpsd1 : (dualMap Φ 1).PosSemidef :=
    dual_positive_of_positive Φ hpos 1 PosSemidef.one
  refine posSemidef_of_trace_mul_psd_nonneg
    (isHermitian_one.sub hpsd1.isHermitian) fun B hB => ?_
  rw [sub_mul, trace_sub, one_mul, dual_spec, one_mul]
  have h1 : 0 ≤ B.trace := hB.trace_nonneg
  have h2 : 0 ≤ (Φ B).trace := (hpos B hB).trace_nonneg
  have h3 := hstp B hB
  rw [Complex.nonneg_iff] at h1 h2 ⊢
  exact ⟨by simp only [Complex.sub_re]; linarith,
         by simp only [Complex.sub_im]; linarith [h1.2, h2.2]⟩

/-- Duals of positive maps with sub-unital dual preserve effect-hood:
    `0 ≤ E ≤ I → 0 ≤ Φ†(E) ≤ I`. The companion of `cpu_preserves_effect`
    (CPMap.lean) for subnormalized channels. -/
theorem isEffect_dualMap {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hpos : IsPositiveMap Φ) (hsub : (1 - dualMap Φ 1).PosSemidef)
    {E : Matrix ι ι ℂ} (hE : IsEffect E) : IsEffect (dualMap Φ E) := by
  refine ⟨dual_positive_of_positive Φ hpos E hE.1, ?_⟩
  have hdecomp : 1 - dualMap Φ E = (1 - dualMap Φ 1) + dualMap Φ (1 - E) := by
    rw [map_sub]; abel
  rw [hdecomp]
  exact hsub.add (dual_positive_of_positive Φ hpos _ hE.2)

end DualAlgebra

/-! ## Effect extensionality -/

/-- Effects are determined by their underlying matrix. -/
theorem Effect.ext' {E F : Effect d} (h : E.val = F.val) : E = F := by
  cases E; cases F; cases h; rfl

/-! ## The single-channel transformer `wpQ`

For one positive trace-nonincreasing map (one branch of an instrument), the
effect-valued weakest precondition is the Heisenberg dual, bundled with the
proof that it is again an effect. -/

/-- Effect-valued weakest precondition of a positive trace-nonincreasing map:
    `wpQ Φ E = Φ†(E)`, as an effect. -/
def wpQ (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hpos : IsPositiveMap Φ) (hstp : IsSTP Φ) (E : Effect d) : Effect d where
  val := dualMap Φ E.val
  psd := dual_positive_of_positive Φ hpos _ E.psd
  le_one :=
    (isEffect_dualMap hpos (dualMap_one_le_one Φ hpos hstp)
      (E := E.val) ⟨E.psd, E.le_one⟩).2

/-- **Adequacy** (the defining duality of D'Hondt–Panangaden):
    `tr(wpQ(E) · ρ) = tr(E · Φ(ρ))`. The precondition computes, on every
    input state, the acceptance probability of the postcondition on the
    output state. -/
theorem wpQ_adequacy (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hpos : IsPositiveMap Φ) (hstp : IsSTP Φ) (E : Effect d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ((wpQ Φ hpos hstp E).val * ρ).trace = (E.val * Φ ρ).trace :=
  dual_spec Φ E.val ρ

/-- The identity channel is positive. -/
theorem isPositiveMap_id :
    IsPositiveMap (LinearMap.id : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) :=
  fun _ hA => hA

/-- The identity channel is trace-nonincreasing. -/
theorem isSTP_id :
    IsSTP (LinearMap.id : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) :=
  fun _ _ => le_rfl

/-- `wpQ` of the identity channel is the identity transformer. -/
@[simp] theorem wpQ_id (E : Effect d) :
    wpQ LinearMap.id isPositiveMap_id isSTP_id E = E :=
  Effect.ext' (by simp [wpQ])

/-- `wpQ` is monotone in the Löwner order on effects. (This is the healthiness
    condition that survives quantization; conjunctivity does not.) -/
theorem wpQ_mono (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hpos : IsPositiveMap Φ) (hstp : IsSTP Φ) {E F : Effect d} (h : E ≤ F) :
    wpQ Φ hpos hstp E ≤ wpQ Φ hpos hstp F := by
  show ((wpQ Φ hpos hstp F).val - (wpQ Φ hpos hstp E).val).PosSemidef
  rw [show (wpQ Φ hpos hstp F).val - (wpQ Φ hpos hstp E).val
      = dualMap Φ (F.val - E.val) from (map_sub _ _ _).symm]
  exact dual_positive_of_positive Φ hpos _ h

/-- Positive maps compose. -/
theorem isPositiveMap_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hΦ : IsPositiveMap Φ) (hΨ : IsPositiveMap Ψ) : IsPositiveMap (Φ ∘ₗ Ψ) :=
  fun A hA => hΦ _ (hΨ A hA)

/-- Trace-nonincreasing maps compose (using positivity of the inner map). -/
theorem isSTP_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hΦ : IsSTP Φ) (hΨpos : IsPositiveMap Ψ) (hΨ : IsSTP Ψ) : IsSTP (Φ ∘ₗ Ψ) :=
  fun A hA => le_trans (hΦ _ (hΨpos A hA)) (hΨ A hA)

/-- **Composition law** (quantum `wp_bind`, single-channel level):
    `wpQ (Φ ∘ Ψ) = wpQ Ψ ∘ wpQ Φ`. Schrödinger-picture composition is
    Heisenberg-picture composition reversed. -/
theorem wpQ_comp (Φ Ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hΦpos : IsPositiveMap Φ) (hΦstp : IsSTP Φ)
    (hΨpos : IsPositiveMap Ψ) (hΨstp : IsSTP Ψ) (E : Effect d) :
    wpQ (Φ ∘ₗ Ψ) (isPositiveMap_comp hΦpos hΨpos) (isSTP_comp hΦstp hΨpos hΨstp) E
      = wpQ Ψ hΨpos hΨstp (wpQ Φ hΦpos hΦstp E) :=
  Effect.ext' (by simp [wpQ, dualMap_comp])

/-! ## The instrument-level transformer `wpQComp`

A `QComp d α` is an α-indexed family of positive maps with jointly
subnormalized trace (`branch_stp`). For finitely many classical outcomes, the
effect-valued weakest precondition at an outcome-indexed postcondition
`Q : α → Effect d` is the sum of per-branch Heisenberg duals. -/

section Instrument

variable [Fintype α]

/-- Joint sub-unitality of an instrument's duals: `∑ₐ Φₐ†(I) ≤ I`.
    This is exactly where `QComp`'s subnormalization field `branch_stp`
    enters the Heisenberg picture. -/
theorem qcomp_dual_one_le_one (C : QComp d α) :
    (1 - ∑ a : α, dualMap (C.branch a) 1).PosSemidef := by
  have hpsd : ∀ a : α, (dualMap (C.branch a) 1).PosSemidef := fun a =>
    dual_positive_of_positive _ (C.branch_psd a) 1 PosSemidef.one
  refine posSemidef_of_trace_mul_psd_nonneg
    (isHermitian_one.sub (posSemidef_sum _ fun a _ => hpsd a).isHermitian)
    fun B hB => ?_
  rw [sub_mul, trace_sub, one_mul, Finset.sum_mul, trace_sum]
  simp_rw [dual_spec, one_mul]
  have hstp := C.branch_stp B hB
  rw [tsum_fintype] at hstp
  have h1 : 0 ≤ B.trace := hB.trace_nonneg
  have h2 : ∀ a, 0 ≤ (C.branch a B).trace := fun a =>
    (C.branch_psd a B hB).trace_nonneg
  have hsum : 0 ≤ ∑ a : α, (C.branch a B).trace :=
    Finset.sum_nonneg fun a _ => h2 a
  rw [Complex.nonneg_iff] at h1 hsum ⊢
  refine ⟨?_, ?_⟩
  · simp only [Complex.sub_re]
    have hre : (∑ a : α, (C.branch a B).trace).re ≤ B.trace.re := hstp
    linarith
  · simp only [Complex.sub_im]
    linarith [h1.2, hsum.2]

/-- Effect-valued weakest precondition of a quantum instrument at an
    outcome-indexed postcondition: `wpQComp C Q = ∑ₐ (C.branch a)†(Q a)`. -/
def wpQComp (C : QComp d α) (Q : α → Effect d) : Effect d where
  val := ∑ a : α, dualMap (C.branch a) (Q a).val
  psd := posSemidef_sum _ fun a _ =>
    dual_positive_of_positive _ (C.branch_psd a) _ (Q a).psd
  le_one := by
    have hdecomp :
        (1 : Matrix (Fin d) (Fin d) ℂ) - ∑ a : α, dualMap (C.branch a) (Q a).val
          = (1 - ∑ a : α, dualMap (C.branch a) 1)
            + ∑ a : α, dualMap (C.branch a) (1 - (Q a).val) := by
      simp_rw [map_sub]
      rw [Finset.sum_sub_distrib]
      abel
    rw [hdecomp]
    exact (qcomp_dual_one_le_one C).add
      (posSemidef_sum _ fun a _ =>
        dual_positive_of_positive _ (C.branch_psd a) _ (Q a).le_one)

/-- **Adequacy** at the instrument level:
    `tr(wpQComp(Q) · ρ) = ∑ₐ tr(Q a · Cₐ(ρ))` — the expected acceptance
    probability of the outcome-indexed postcondition. -/
theorem wpQComp_adequacy (C : QComp d α) (Q : α → Effect d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ((wpQComp C Q).val * ρ).trace
      = ∑ a : α, ((Q a).val * C.branch a ρ).trace := by
  show ((∑ a : α, dualMap (C.branch a) (Q a).val) * ρ).trace = _
  rw [Finset.sum_mul, trace_sum]
  exact Finset.sum_congr rfl fun a _ => dual_spec _ _ _

/-- The scalar pairing of `wpQComp` against a state is QHL's scalar `wp`. -/
theorem wpQComp_trace_eq_wp (C : QComp d α) (Q : α → Effect d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ((wpQComp C Q).val * ρ).trace = QHL.wp C Q ρ := by
  rw [wpQComp_adequacy, QHL.wp, tsum_fintype]

/-- `wpQComp` is a valid precondition: `⟨wpQComp C Q⟩ C ⟨Q⟩`. -/
theorem qHoare_wpQComp (C : QComp d α) (Q : α → Effect d) :
    QHL.qHoare (wpQComp C Q) C Q := by
  intro ρ _
  rw [tsum_fintype, ← wpQComp_adequacy]

/-- **Weakest**: any valid precondition dominates `wpQComp` in the Löwner
    order. Together with `qHoare_wpQComp`, this is the D'Hondt–Panangaden
    characterization of the quantum weakest precondition. -/
theorem wpQComp_weakest {P : Effect d} {C : QComp d α} {Q : α → Effect d}
    (h : QHL.qHoare P C Q) : wpQComp C Q ≤ P := by
  show (P.val - (wpQComp C Q).val).PosSemidef
  refine posSemidef_of_trace_mul_psd_nonneg
    (P.psd.isHermitian.sub (wpQComp C Q).psd.isHermitian) fun B hB => ?_
  rw [sub_mul, trace_sub]
  have hq := h B hB
  rw [tsum_fintype] at hq
  rw [← wpQComp_adequacy C Q B] at hq
  have hP : 0 ≤ (P.val * B).trace :=
    trace_psd_mul_psd_nonneg _ _ P.psd hB
  have hW : 0 ≤ ((wpQComp C Q).val * B).trace :=
    trace_psd_mul_psd_nonneg _ _ (wpQComp C Q).psd hB
  rw [Complex.nonneg_iff] at hP hW ⊢
  exact ⟨by simp only [Complex.sub_re]; linarith,
         by simp only [Complex.sub_im]; linarith [hP.2, hW.2]⟩

/-- The upper-bound triple `QHL.qHoare P C Q` is the Löwner inequality
`wp(C, Q) ⪯ P`. -/
theorem qHoare_iff_wpQComp_le {P : Effect d} {C : QComp d α} {Q : α → Effect d} :
    QHL.qHoare P C Q ↔ wpQComp C Q ≤ P :=
  ⟨wpQComp_weakest, fun h => QHL.qhl_conseq (qHoare_wpQComp C Q) h fun _ => Effect.le_refl' _⟩

/-- `wp_pure`: the weakest precondition of `qpure a₀` is `Q a₀`. -/
theorem wpQComp_qpure (a₀ : α) (Q : α → Effect d) :
    wpQComp (QComp.qpure a₀ : QComp d α) Q = Q a₀ := by
  apply Effect.ext'
  show (∑ a : α, dualMap ((QComp.qpure a₀ : QComp d α).branch a) (Q a).val)
      = (Q a₀).val
  rw [Finset.sum_eq_single a₀]
  · simp [QComp.qpure]
  · intro b _ hb
    simp [QComp.qpure, hb]
  · intro h
    exact absurd (Finset.mem_univ a₀) h

/-- `wp_bind`: the weakest precondition of a sequential composition is the
    composition of weakest preconditions — the instrument-level morphism law. -/
theorem wpQComp_qbind [Fintype β] (C : QComp d α) (f : α → QComp d β)
    (Q : β → Effect d) :
    wpQComp (QComp.qbind C f) Q = wpQComp C (fun a => wpQComp (f a) Q) := by
  apply Effect.ext'
  apply ext_of_trace_mul_psd (wpQComp _ _).psd.isHermitian
    (wpQComp _ _).psd.isHermitian
  intro ρ hρ
  rw [wpQComp_adequacy, wpQComp_adequacy]
  have hRHS : ∀ a, ((wpQComp (f a) Q).val * C.branch a ρ).trace
      = ∑ b : β, ((Q b).val * (f a).branch b (C.branch a ρ)).trace :=
    fun a => wpQComp_adequacy (f a) Q (C.branch a ρ)
  simp_rw [hRHS]
  have hbranch : ∀ b, (QComp.qbind C f).branch b ρ
      = ∑ a : α, (f a).branch b (C.branch a ρ) := by
    intro b
    show (∑' a : α, (f a).branch b (C.branch a ρ)) = _
    exact tsum_fintype _
  simp_rw [hbranch, Finset.mul_sum, trace_sum]
  exact Finset.sum_comm

/-! ## The failure barrel: partial correctness

`branch_stp` allows subnormalization: the trace defect
`tr(ρ) - ∑ₐ tr(Cₐ(ρ))` is the probability of failure (measurement abort,
divergence). `wpQComp` assigns the defect the effect `0` (total
correctness, `⇓`); `wpQCompPartial` assigns it `I` (partial correctness,
`⇓?`). The two transformers differ exactly by the sub-unitality defect
`I - ∑ₐ Cₐ†(I)`. -/

/-- Partial-correctness transformer: the trace defect counts as success.
    `wpQCompPartial C Q = (I - ∑ₐ Cₐ†(I)) + ∑ₐ Cₐ†(Q a)`. -/
def wpQCompPartial (C : QComp d α) (Q : α → Effect d) : Effect d where
  val := (1 - ∑ a : α, dualMap (C.branch a) 1)
    + ∑ a : α, dualMap (C.branch a) (Q a).val
  psd := (qcomp_dual_one_le_one C).add (wpQComp C Q).psd
  le_one := by
    have hdecomp :
        (1 : Matrix (Fin d) (Fin d) ℂ)
            - ((1 - ∑ a : α, dualMap (C.branch a) 1)
              + ∑ a : α, dualMap (C.branch a) (Q a).val)
          = ∑ a : α, dualMap (C.branch a) (1 - (Q a).val) := by
      simp_rw [map_sub]
      rw [Finset.sum_sub_distrib]
      abel
    rw [hdecomp]
    exact posSemidef_sum _ fun a _ =>
      dual_positive_of_positive _ (C.branch_psd a) _ (Q a).le_one

/-- Adequacy for the partial-correctness transformer: failure probability
    (the trace defect) plus expected acceptance probability. -/
theorem wpQCompPartial_adequacy (C : QComp d α) (Q : α → Effect d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ((wpQCompPartial C Q).val * ρ).trace
      = (ρ.trace - ∑ a : α, (C.branch a ρ).trace)
        + ∑ a : α, ((Q a).val * C.branch a ρ).trace := by
  show (((1 - ∑ a : α, dualMap (C.branch a) 1)
      + ∑ a : α, dualMap (C.branch a) (Q a).val) * ρ).trace = _
  rw [add_mul, trace_add, sub_mul, trace_sub, one_mul, Finset.sum_mul,
    Finset.sum_mul, trace_sum, trace_sum]
  simp_rw [dual_spec, one_mul]

/-- Total correctness entails partial correctness:
    `wpQComp ≤ wpQCompPartial`, with gap exactly the sub-unitality defect. -/
theorem wpQComp_le_wpQCompPartial (C : QComp d α) (Q : α → Effect d) :
    wpQComp C Q ≤ wpQCompPartial C Q := by
  show ((wpQCompPartial C Q).val - (wpQComp C Q).val).PosSemidef
  have hval : (wpQCompPartial C Q).val - (wpQComp C Q).val
      = 1 - ∑ a : α, dualMap (C.branch a) 1 := by
    show ((1 - ∑ a : α, dualMap (C.branch a) 1)
        + ∑ a : α, dualMap (C.branch a) (Q a).val)
        - ∑ a : α, dualMap (C.branch a) (Q a).val = _
    abel
  rw [hval]
  exact qcomp_dual_one_le_one C

/-- The underlying matrix of `wpQComp`. -/
theorem wpQComp_val (C : QComp d α) (Q : α → Effect d) :
    (wpQComp C Q).val = ∑ a : α, dualMap (C.branch a) (Q a).val := rfl

/-- `wp` of the failing instrument is the zero effect. -/
theorem wpQComp_qfail (Q : α → Effect d) :
    wpQComp (QComp.qfail : QComp d α) Q = Effect.zero := by
  apply Effect.ext'
  rw [wpQComp_val]
  simp [QComp.qfail, Effect.zero]

end Instrument

/-! ## Unitary channels and projective measurements -/

/-- The Heisenberg dual of conjugation by `M` is conjugation by `Mᴴ`. -/
theorem dualMap_conjugate (M X : Matrix (Fin d) (Fin d) ℂ) :
    dualMap (UnitaryChannel.conjugate M) X = Mᴴ * X * M := by
  refine ext_of_trace_mul fun B => ?_
  rw [dual_spec, UnitaryChannel.conjugate_apply]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm Mᴴ]
  simp only [Matrix.mul_assoc]

/-- `wp` of the unitary channel of `U` at `Q` is `U† Q U`. -/
theorem wpQComp_unitaryChannel (U : Matrix.unitaryGroup (Fin d) ℂ)
    (Q : Unit → Effect d) :
    (wpQComp (UnitaryChannel.unitaryChannel U) Q).val
      = (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (Q ()).val * (U : Matrix (Fin d) (Fin d) ℂ) := by
  rw [wpQComp_val, Fintype.sum_unique]
  exact dualMap_conjugate _ _

/-- `wp` of the measurement with operators `Mₐ` at `Q` is `∑ₐ Mₐ† Qₐ Mₐ`. -/
theorem wpQComp_measureOps [Fintype α] (M : Measurement.MeasurementOps d α)
    (Q : α → Effect d) :
    (wpQComp (Measurement.measureOps M) Q).val
      = ∑ a, (M.op a)ᴴ * (Q a).val * M.op a := by
  rw [wpQComp_val]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hb : (Measurement.measureOps M).branch a = UnitaryChannel.conjugate (M.op a) :=
    LinearMap.ext fun _ => rfl
  rw [hb, dualMap_conjugate]

/-! ## Identity spectator -/

section Spectator

variable {d₁ d₂ : ℕ}

/-- The effect `E ⊗ I` on a system with a spectator register of dimension
    `d₂`. -/
def _root_.CatCrypt.Quantum.QHL.Effect.kronOne (d₂ : ℕ) (E : Effect d₁) : Effect (d₁ * d₂) where
  val := TensorProduct.kronecker E.val (1 : Matrix (Fin d₂) (Fin d₂) ℂ)
  psd := QHL.kronecker_posSemidef E.psd Matrix.PosSemidef.one
  le_one := by
    rw [← TensorProduct.kronecker_one_one, ← TensorProduct.kronecker_sub_left]
    exact QHL.kronecker_posSemidef E.le_one Matrix.PosSemidef.one

/-- `E ↦ E ⊗ I` is monotone in the Löwner order. -/
theorem _root_.CatCrypt.Quantum.QHL.Effect.kronOne_mono {E F : Effect d₁} (h : E ≤ F) :
    E.kronOne d₂ ≤ F.kronOne d₂ := by
  show (TensorProduct.kronecker F.val 1 - TensorProduct.kronecker E.val 1).PosSemidef
  rw [← TensorProduct.kronecker_sub_left]
  exact QHL.kronecker_posSemidef h Matrix.PosSemidef.one

/-- `I ⊗ I` is the identity effect. -/
theorem _root_.CatCrypt.Quantum.QHL.Effect.one_kronOne :
    (Effect.one : Effect d₁).kronOne d₂ = Effect.one :=
  Effect.ext' TensorProduct.kronecker_one_one

variable [Fintype α]

/-- **Frame law** of `wp`: acting on the first register with the second as an
    identity spectator, `wp(C ⊗ id, Q ⊗ I) = wp(C, Q) ⊗ I`. -/
@[deprecated "wpQComp_localOp₁_cp states it over CPComp without the CP hypothesis"
  (since := "2026-12-02")]
theorem wpQComp_localOp₁ (C : QComp d₁ α) (hC : ∀ a, IsCPMap (C.branch a))
    (Q : α → Effect d₁) :
    wpQComp (TensorProduct.localOp₁ (d₂ := d₂) C hC) (fun a => (Q a).kronOne d₂)
      = (wpQComp C Q).kronOne d₂ := by
  apply Effect.ext'
  refine ext_of_trace_mul_psd (wpQComp _ _).psd.isHermitian
    ((wpQComp C Q).kronOne d₂).psd.isHermitian fun ρ _ => ?_
  rw [wpQComp_adequacy]
  simp only [Effect.kronOne]
  simp_rw [TensorProduct.trace_kronecker_one_mul_localOp₁,
    TensorProduct.trace_kronecker_one_mul, wpQComp_adequacy]
  exact Finset.sum_comm

end Spectator

end CatCrypt.Quantum.EffectWP
