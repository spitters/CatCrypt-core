/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.EffectWP
public import CatCryptCore.Category.Effectus

@[expose] public section

set_option autoImplicit false

/-!
# The Effect Carrier as an Ordered Algebra for the Quantum Instrument Monad

The quantum instance of Hasuo's order-enriched generic weakest-precondition
recipe (Hasuo, TCS 604, 2015): the carrier of quantum predicates — the effects
on `ℂ^d` under the Löwner order — together with the Heisenberg-dual transformer
of D'Hondt–Panangaden forms an Eilenberg–Moore-style ordered algebra/modality
for the quantum instrument monad `QComp d`. Hasuo's framework develops the
classical (sub-distribution) and partial (lift) instances and identifies the
effect-module carrier of quantum predicates as the anticipated next instance;
this file realizes that instance in the finite-dimensional case.

## Main definitions

1. **The carrier** (`PartialOrder`, `OrderBot`, `OrderTop`, `BoundedOrder` on
   `QHL.Effect d`): the Löwner order `E ⊑ F ↔ (F − E) PSD` is a bounded
   partial order with `⊥ = 0` (always reject) and `⊤ = I` (always accept).
2. **The single-channel modality** (`heisenbergHom`): the Heisenberg dual of a
   positive trace-nonincreasing map, as a *monotone endo-map* `Effect d →o
   Effect d`; `heisenbergHom_id` / `heisenbergHom_comp` package `wpQ_id` /
   `wpQ_comp` into the statement that the assignment is a contravariant,
   identity- and composition-preserving map from sub-channels into the monoid
   of monotone endo-maps of the effect carrier.
3. **The instrument-level algebra** (`QuantumWPAlgebra`, `heisenbergWP`): the
   quantum counterpart of `CatCrypt.OrderedMonadAlgebra`
   (`CatCryptCore/Unary/ExpectationWP.lean`). The classical interface carries the
   algebra map `μ : m l → l` and derives `wp`; quantumly the un-indexed `μ :
   QComp d (Effect d) → Effect d` is unavailable (the transformer needs a
   `Fintype` outcome index, and `Effect d` is infinite), so the structure
   carries the induced indexed transformer directly, with the same derived
   laws: unit (`wp_pure` = `wpQComp_qpure`), composition (`wp_bind` =
   `wpQComp_qbind`), and monotonicity (`wp_mono` = `wpQComp_mono`, proved
   here). `heisenbergWP` is the Heisenberg-dual instance.
4. **The effectus connection** (`acceptEffect`): in
   `CatCryptCore/Category/Effectus.lean` a predicate on `α` is a Kleisli morphism
   `α → T Bool` (Cho–Jacobs), and its transformer is Kleisli precomposition.
   For `T = QComp d` the two encodings meet: `acceptEffect` sends a
   binary-outcome instrument to its acceptance effect, `acceptEffect_trace`
   shows the effect carries exactly the predicate's acceptance statistics,
   and `acceptEffect_wpTransformer` shows the effectus transformer
   `wpTransformer` and the Heisenberg-dual transformer `wpQComp` agree through
   it. The effect carrier is thus (the image of) the effectus predicate
   object for the quantum instrument monad.

## References

* Hasuo, I. — *Generic weakest precondition semantics from monads enriched
  with order*, Theoretical Computer Science 604, pp. 2–29, 2015.
* D'Hondt, E. & Panangaden, P. — *Quantum weakest preconditions*,
  Mathematical Structures in Computer Science 16(3), pp. 429–451, 2006.
* Cho, K., Jacobs, B., Westerbaan, B. & Westerbaan, A. — *An introduction to
  effectus theory*, arXiv:1512.05813, 2015.
-/

open scoped Matrix ComplexOrder MatrixOrder
open Matrix

noncomputable section

namespace CatCrypt.Quantum.EffectAlgebra

open QHL (Effect)
open EffectWP

variable {d : ℕ} {α β : Type}

/-! ## The carrier: effects as a bounded partial order -/

/-- The Löwner order on effects is the restriction of Mathlib's Löwner order
    on matrices. -/
theorem Effect.le_iff_val {E F : Effect d} : E ≤ F ↔ E.val ≤ F.val :=
  Matrix.le_iff.symm

/-- The effect carrier is a partial order under the Löwner order
    (antisymmetry via separation by trace pairings against states). -/
instance : PartialOrder (Effect d) where
  le := (· ≤ ·)
  le_refl := QHL.Effect.le_refl'
  le_trans _ _ _ h h' :=
    Effect.le_iff_val.mpr ((Effect.le_iff_val.mp h).trans (Effect.le_iff_val.mp h'))
  le_antisymm _ _ h h' :=
    EffectWP.Effect.ext' (le_antisymm (Effect.le_iff_val.mp h) (Effect.le_iff_val.mp h'))

/-- The zero effect (always reject) is the bottom of the carrier. -/
instance : OrderBot (Effect d) where
  bot := Effect.zero
  bot_le E := show (E.val - Effect.zero.val).PosSemidef by
    simpa [Effect.zero] using E.psd

/-- The identity effect (always accept) is the top of the carrier. -/
instance : OrderTop (Effect d) where
  top := Effect.one
  le_top E := show (Effect.one.val - E.val).PosSemidef by
    simpa [Effect.one] using E.le_one

instance : BoundedOrder (Effect d) where

@[simp] theorem bot_val : (⊥ : Effect d).val = 0 := rfl
@[simp] theorem top_val : (⊤ : Effect d).val = 1 := rfl

/-! ## The single-channel modality

The Heisenberg dual of a positive trace-nonincreasing map is a monotone
endo-map of the effect carrier, and the assignment `Φ ↦ Φ†` is contravariantly
functorial: it sends the identity channel to the identity endo-map and
Schrödinger-picture composition to reversed composition of endo-maps. This
packages `wpQ_id`, `wpQ_comp`, `wpQ_mono` (from `EffectWP`) as the morphism
part of the modality. -/

/-- The Heisenberg dual of a positive trace-nonincreasing map, as a monotone
    endo-map of the effect carrier. -/
def heisenbergHom (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hpos : IsPositiveMap Φ) (hstp : IsSTP Φ) : Effect d →o Effect d where
  toFun := wpQ Φ hpos hstp
  monotone' _ _ h := wpQ_mono Φ hpos hstp h

@[simp] theorem heisenbergHom_apply
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hpos : IsPositiveMap Φ) (hstp : IsSTP Φ) (E : Effect d) :
    heisenbergHom Φ hpos hstp E = wpQ Φ hpos hstp E := rfl

/-- **Unit law** of the modality: the identity channel is sent to the identity
    endo-map of the carrier (packages `wpQ_id`). -/
theorem heisenbergHom_id :
    heisenbergHom (LinearMap.id (R := ℂ) (M := Matrix (Fin d) (Fin d) ℂ))
      isPositiveMap_id isSTP_id = OrderHom.id := by
  ext E
  exact wpQ_id E

/-- **Composition law** of the modality: Schrödinger-picture composition is
    sent to reversed (Heisenberg-picture) composition of monotone endo-maps —
    the assignment `Φ ↦ Φ†` is a contravariant functor from sub-channels to
    the endo-monotone-maps of the effect carrier (packages `wpQ_comp`). -/
theorem heisenbergHom_comp
    (Φ Ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hΦpos : IsPositiveMap Φ) (hΦstp : IsSTP Φ)
    (hΨpos : IsPositiveMap Ψ) (hΨstp : IsSTP Ψ) :
    heisenbergHom (Φ ∘ₗ Ψ) (isPositiveMap_comp hΦpos hΨpos)
        (isSTP_comp hΦstp hΨpos hΨstp)
      = (heisenbergHom Ψ hΨpos hΨstp).comp (heisenbergHom Φ hΦpos hΦstp) := by
  ext E
  exact wpQ_comp Φ Ψ hΦpos hΦstp hΨpos hΨstp E

/-! ## The instrument-level ordered algebra -/

/-- Monotonicity of the instrument-level transformer in the postcondition:
    the glue lemma completing the `OrderedMonadAlgebra`-shaped law set for
    `wpQComp` (its analogues `wpQComp_qpure`, `wpQComp_qbind` are proved in
    `EffectWP`). -/
theorem wpQComp_mono [Fintype α] (C : QComp d α) {Q Q' : α → Effect d}
    (h : ∀ a, Q a ≤ Q' a) : wpQComp C Q ≤ wpQComp C Q' := by
  show ((wpQComp C Q').val - (wpQComp C Q).val).PosSemidef
  have hval : (wpQComp C Q').val - (wpQComp C Q).val
      = ∑ a : α, dualMap (C.branch a) ((Q' a).val - (Q a).val) := by
    show (∑ a : α, dualMap (C.branch a) (Q' a).val)
        - (∑ a : α, dualMap (C.branch a) (Q a).val) = _
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => (map_sub _ _ _).symm
  rw [hval]
  exact posSemidef_sum _ fun a _ =>
    dual_positive_of_positive _ (C.branch_psd a) _ (h a)

/-- Ordered algebra/modality for the quantum instrument monad: the quantum
    counterpart of `CatCrypt.OrderedMonadAlgebra` (Hasuo's "PT situation"),
    with carrier the bounded partial order of effects. The un-indexed
    Eilenberg–Moore map `μ : QComp d (Effect d) → Effect d` is unavailable
    (the transformer requires a `Fintype` outcome index, and `Effect d` is
    infinite), so the structure carries the induced transformer directly,
    with the unit, composition, and monotonicity laws the classical interface
    derives from `μ_pure`/`μ_bind_mono`. -/
structure QuantumWPAlgebra (d : ℕ) where
  /-- The effect-valued predicate transformer. -/
  wp : ∀ {α : Type} [Fintype α], QComp d α → (α → Effect d) → Effect d
  /-- Unit law against `qpure` (the EM unit law / `wp_pure`). -/
  wp_pure : ∀ {α : Type} [Fintype α] (a : α) (Q : α → Effect d),
    wp (QComp.qpure a) Q = Q a
  /-- Composition law against `qbind` (the EM multiplication law / `wp_bind`,
      holding as an equality). -/
  wp_bind : ∀ {α β : Type} [Fintype α] [Fintype β] (C : QComp d α)
    (f : α → QComp d β) (Q : β → Effect d),
    wp (QComp.qbind C f) Q = wp C fun a => wp (f a) Q
  /-- Monotonicity in the postcondition (the order-enrichment). -/
  wp_mono : ∀ {α : Type} [Fintype α] (C : QComp d α) {Q Q' : α → Effect d},
    (∀ a, Q a ≤ Q' a) → wp C Q ≤ wp C Q'

/-- **The Heisenberg-dual transformer is an ordered algebra for `QComp d`** —
    the quantum instance of Hasuo's framework: carrier the effects on `ℂ^d`
    under the Löwner order, modality the D'Hondt–Panangaden weakest
    precondition `wpQComp`. -/
def heisenbergWP (d : ℕ) : QuantumWPAlgebra d where
  wp := wpQComp
  wp_pure := wpQComp_qpure
  wp_bind := wpQComp_qbind
  wp_mono := wpQComp_mono

/-! ## Connection to the effectus encoding of predicates

`CatCryptCore/Category/Effectus.lean` encodes a predicate on `α` as a Kleisli
morphism `α → T Bool` and its transformer as Kleisli precomposition
(Cho–Jacobs). For `T = QComp d` the two encodings meet through the acceptance
effect of a binary-outcome instrument. -/

section Effectus

open CatCrypt.Category.Effectus

/-- The acceptance effect of a binary-outcome instrument: the weakest
    precondition of the `⊤`/`⊥` indicator postcondition. This is the bridge
    from the effectus predicate object (`α → QComp d Bool`, pointwise) to the
    effect carrier. -/
def acceptEffect (B : QComp d Bool) : Effect d :=
  wpQComp B fun b => if b then ⊤ else ⊥

/-- The acceptance effect carries exactly the predicate's acceptance
    statistics: its trace pairing against a state is the trace of the `true`
    branch. -/
theorem acceptEffect_trace (B : QComp d Bool) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ((acceptEffect B).val * ρ).trace = (B.branch true ρ).trace := by
  rw [acceptEffect, wpQComp_adequacy, Fintype.sum_bool]
  simp

/-- **The effectus transformer is the Heisenberg-dual transformer.** Kleisli
    precomposition (`wpTransformer`, `Category/Effectus.lean`) and the
    instrument-level Heisenberg dual `wpQComp` agree through `acceptEffect`:
    the effect of the transformed predicate is `wpQComp` at the pointwise
    effects of the original predicate. -/
theorem acceptEffect_wpTransformer [Fintype β] (f : α → QComp d β)
    (p : EffectusPred (QComp d) β) (a : α) :
    acceptEffect ((wpTransformer f p).pred a)
      = wpQComp (f a) fun b => acceptEffect (p.pred b) := by
  show acceptEffect (QComp.qbind (f a) p.pred) = _
  unfold acceptEffect
  rw [wpQComp_qbind]

end Effectus

end CatCrypt.Quantum.EffectAlgebra
