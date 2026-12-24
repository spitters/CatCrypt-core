/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import RefinementWP.Sep
public import CatCryptCore.Crypto.Bridges.IrisBridge.QuantumPathWP

/-!
# Uniform predicates as separating assertions, and the path weakest precondition as a frame closure

Iris-Lean's uniform predicates `UPred M` over a unital camera `M` form a complete lattice ordered
by entailment `⊢`, with suprema given by the existential quantifier and antisymmetry by
extensionality of `UPred`. With iris-lean's separating conjunction `∗`, magic wand `-∗` and unit
`emp` they are a `SepAssertionUnit`, so refinement-wp's frame closure `fwp` applies to every weakest
precondition valued in `UPred M`.

At the partial-state camera `PCam n`, the path weakest precondition on full states `qwpFull R Q`
holds of a resource `x` when, for every extension `x • m` that is a full-register state `M`, every
`R`-path from `M` with nonzero output trace ends, after normalisation, in a full-register resource
satisfying `Q a` at the same step index. The path-wise weakest precondition `qwpOf R Q` of
`QuantumPathWP` is the frame closure of `qwpFull` (`qwpOf_eq_fwp`), and its frame rule follows
from the generic frame law `fwp_frame` (`qwpOf_frame_of_fwp`).

## Main definitions

* `uPred_completeLattice`, `uPred_sepAssertion`, `uPred_sepAssertionUnit`: the assertion lattice,
  separating conjunction and unit of `UPred M`.
* `QReg.qwpFull`: the path weakest precondition on full states, lifted to `UPred (PCam n)`.
* `QReg.pathWPInst`: `qwpFull` as a weakest precondition interpretation of path relations.

## Main results

* `uPred_le_iff`: the order of the assertion lattice is entailment.
* `QReg.qwpOf_eq_fwp`: `qwpOf R Q` is the frame closure of `qwpFull R Q`.
* `QReg.qwpOf_frame_of_fwp`: the frame rule of `qwpOf`, from `fwp_frame`.

## References

* R. Jung et al., *Iris from the ground up*, JFP 2018.
* A. Charguéraud, *Separation Logic for Sequential Programs*, ICFP 2020.

## Search words

uniform predicate, step-indexed predicate, complete lattice, separating conjunction, magic wand,
frame closure, framed weakest precondition, path weakest precondition, partial quantum state
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.IrisBridge

open Std.WP Lean.Order RefinementWP
open Iris Iris.BI Iris.CMRA

/-! ## Uniform predicates as separating assertions -/

section Generic

universe u

variable {M : Type u} [UCMRA M]

/-- Uniform predicates form a complete lattice ordered by entailment, with suprema given by the
existential quantifier. -/
instance uPred_completeLattice : Lean.Order.CompleteLattice (UPred M) where
  rel P Q := P ⊢ Q
  rel_refl := fun _ _ h => h
  rel_trans h₁ h₂ := fun n x h => h₂ n x (h₁ n x h)
  rel_antisymm h₁ h₂ :=
    UPred.ext (funext fun n => funext fun x => propext ⟨h₁ n x, h₂ n x⟩)
  has_sup c := ⟨UPred.sExists c, fun _ =>
    ⟨fun h Q hQ n x hx => h n x ⟨Q, hQ, hx⟩, fun h n x ⟨Q, hQ, hx⟩ => h Q hQ n x hx⟩⟩

/-- The order of uniform predicates as an assertion lattice is entailment. -/
theorem uPred_le_iff {P Q : UPred M} : P ⊑ Q ↔ (P ⊢ Q) :=
  Iff.rfl

/-- The separating conjunction and the magic wand of uniform predicates. -/
instance uPred_sepAssertion : SepAssertion (UPred M) where
  sep P Q := iprop(P ∗ Q)
  wand P Q := iprop(P -∗ Q)
  sep_mono h₁ h₂ := uPred_le_iff.2 (Iris.BI.sep_mono h₁ h₂)
  sep_symm := uPred_le_iff.2 Iris.BI.sep_symm
  sep_assoc_le := uPred_le_iff.2 sep_assoc.mp
  le_wand_iff := ⟨fun h => uPred_le_iff.2 (Iris.BI.wand_elim (uPred_le_iff.1 h)),
    fun h => uPred_le_iff.2 (Iris.BI.wand_intro (uPred_le_iff.1 h))⟩

/-- Unfolding the separating conjunction of `uPred_sepAssertion`. -/
@[simp] theorem uPred_sep_eq (P Q : UPred M) : SepAssertion.sep P Q = iprop(P ∗ Q) :=
  rfl

/-- Unfolding the wand of `uPred_sepAssertion`. -/
@[simp] theorem uPred_wand_eq (P Q : UPred M) : SepAssertion.wand P Q = iprop(P -∗ Q) :=
  rfl

/-- The separating conjunction of uniform predicates, with `emp` as unit. -/
instance uPred_sepAssertionUnit : SepAssertionUnit (UPred M) where
  emp := iprop(emp)
  sep_emp_le {p} := uPred_le_iff.2 (sep_emp (P := p)).mp
  le_sep_emp {p} := uPred_le_iff.2 (sep_emp (P := p)).mpr

end Generic

/-! ## The path weakest precondition as a frame closure -/

namespace QReg

variable {n : ℕ} {α : Type}

/-- A full-register resource is valid at every step index. -/
theorem IsFull.validN {k : ℕ} {r : PCam n} {M : FMat n} (h : IsFull r M) : ✓{k} r := by
  obtain ⟨p, rfl, _⟩ := h
  exact trivial

/-- The path weakest precondition on full states, lifted to `UPred (PCam n)`: for every extension
`x • m` that is the full-register state `M`, every `R`-path from `M` with outcome `a` and nonzero
output trace ends, after normalisation, in a full-register resource `x'` with `Q a` holding of
`x'` at the same step index. -/
def qwpFull (R : FMat n → α → FMat n → Prop) (Q : α → UPred (PCam n)) : UPred (PCam n) where
  holds k x := ∀ (m : PCam n) (M : FMat n), IsFull (x.val • m) M →
    ∀ a σ, R M a σ → σ.trace ≠ 0 →
      ∃ x' : PCam n, ∃ hx : ✓{k} x', IsFull x' (σ.trace⁻¹ • σ) ∧ (Q a).holds k ⟨x', hx⟩
  mono {k₁ k₂ x₁ x₂} H hinc hk := by
    obtain ⟨m', hm⟩ := hinc
    intro m M hfull a σ hout htr
    have hm' : x₂.val = x₁.val • m' := hm
    rw [hm', PCam.dot_assoc] at hfull
    obtain ⟨x', _, hF, hQ⟩ := H (m' • m) M hfull a σ hout htr
    exact ⟨x', hF.validN, hF, (Q a).mono hQ (incN_refl _) hk⟩

/-- `qwpFull` is monotone in the postcondition. -/
theorem qwpFull_mono (R : FMat n → α → FMat n → Prop) {Q Q' : α → UPred (PCam n)}
    (h : ∀ a, Q a ⊢ Q' a) : qwpFull R Q ⊢ qwpFull R Q' := by
  intro k x H m M hfull a σ hout htr
  obtain ⟨x', hx', hF, hQ⟩ := H m M hfull a σ hout htr
  exact ⟨x', hx', hF, h a k _ hQ⟩

/-- `qwpFull` as a weakest precondition interpretation of path relations over `UPred (PCam n)`,
with no exception postcondition. It is a definition and not an instance, since path relations are
functions. -/
@[instance_reducible] def pathWPInst :
    Std.WP.WP (FMat n → α → FMat n → Prop) α (UPred (PCam n)) Unit where
  trans R := Lean.Order.PredTrans.mk (fun Q _ => qwpFull R Q) fun hQ _ => qwpFull_mono R hQ

/-- The weakest precondition of `pathWPInst` is `qwpFull`. -/
theorem pathWPInst_wp (R : FMat n → α → FMat n → Prop) (Q : α → UPred (PCam n)) :
    (pathWPInst : Std.WP.WP (FMat n → α → FMat n → Prop) α (UPred (PCam n)) Unit).wp R Q () =
      qwpFull R Q := by
  show (Lean.Order.PredTrans.mk _ _).apply Q () = _
  rw [Lean.Order.PredTrans.apply_mk]

/-- The path-wise weakest precondition entails the frame closure of `qwpFull`. -/
theorem qwpOf_le_fwp (R : FMat n → α → FMat n → Prop) (Q : α → UPred (PCam n)) :
    qwpOf R Q ⊑
      @fwp (FMat n → α → FMat n → Prop) α (UPred (PCam n)) Unit _ _ _ pathWPInst R Q () := by
  refine (@le_fwp_iff (FMat n → α → FMat n → Prop) α (UPred (PCam n)) Unit _ _ _ pathWPInst
    R Q () _).2 fun F => ?_
  rw [pathWPInst_wp]
  rintro k x ⟨x₁, x₂, Hx, H₁, H₂⟩ m M hfull a σ hout htr
  have Hx' : x.val = x₁ • x₂ := Hx
  rw [Hx', PCam.dot_assoc] at hfull
  obtain ⟨x', _, hF, hQ⟩ := H₁ (x₂ • m) M hfull a σ hout htr
  exact ⟨x' • (x₂ • m), hF.validN, hF, x', x₂ • m, rfl, hQ, F.mono H₂ (incN_op_left k x₂ m) le_rfl⟩

/-- The frame closure of `qwpFull` entails the path-wise weakest precondition: the frame of
`qwpOf` is the ownership of the frame resource. -/
theorem fwp_le_qwpOf (R : FMat n → α → FMat n → Prop) (Q : α → UPred (PCam n)) :
    @fwp (FMat n → α → FMat n → Prop) α (UPred (PCam n)) Unit _ _ _ pathWPInst R Q () ⊑
      qwpOf R Q := by
  intro k x H f M hfull a σ hout htr
  have key := @sep_fwp_le (FMat n → α → FMat n → Prop) α (UPred (PCam n)) Unit _ _ _ pathWPInst
    R Q () (UPred.ownM f)
  rw [pathWPInst_wp] at key
  have hu : (x.val • f) • (UCMRA.unit : PCam n) = x.val • f := PCam.op_unit _
  obtain ⟨x'', _, hF, x₁, x₂, Hx, HQ, m', hm'⟩ :=
    key k ⟨x.val • f, hfull.validN⟩ ⟨x.val, f, rfl, H, incN_refl f⟩ UCMRA.unit M
      (by rw [hu]; exact hfull) a σ hout htr
  have Hx' : x'' = x₁ • x₂ := Hx
  have hm : x₂ = f • m' := hm'
  have he : (x₁ • m') • f = x'' := by
    rw [Hx', hm, PCam.dot_assoc]
    exact congrArg (x₁ • ·) (PCam.op_comm m' f)
  rw [← he] at hF
  exact ⟨x₁ • m', hF.validN_left, hF, (Q a).mono HQ (incN_op_left k x₁ m') le_rfl⟩

/-- **The path-wise weakest precondition is a frame closure**: `qwpOf R Q` is the frame closure
`fwp` of the path weakest precondition on full states `qwpFull R Q`. -/
theorem qwpOf_eq_fwp (R : FMat n → α → FMat n → Prop) (Q : α → UPred (PCam n)) :
    qwpOf R Q =
      @fwp (FMat n → α → FMat n → Prop) α (UPred (PCam n)) Unit _ _ _ pathWPInst R Q () :=
  PartialOrder.rel_antisymm (qwpOf_le_fwp R Q) (fwp_le_qwpOf R Q)

/-- The frame rule of the path-wise weakest precondition, from the frame law `fwp_frame` of the
frame closure. -/
theorem qwpOf_frame_of_fwp (R' : FMat n → α → FMat n → Prop) (Q : α → UPred (PCam n))
    (R : UPred (PCam n)) : qwpOf R' Q ∗ R ⊢ qwpOf R' (fun a => iprop(Q a ∗ R)) := by
  rw [qwpOf_eq_fwp, qwpOf_eq_fwp]
  exact @fwp_frame (FMat n → α → FMat n → Prop) α (UPred (PCam n)) Unit _ _ _ pathWPInst R' Q ()
    R

end QReg

end CatCrypt.Crypto.IrisBridge
