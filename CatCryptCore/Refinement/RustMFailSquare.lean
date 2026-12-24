/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Refinement.RustMFail
public import CatCryptCore.Refinement.WRPDouble

/-!
# `RustM` failure refinement as refinement squares

The `Std.WP` interpretation of `RustM` is exact at `pure` and bind
(`instWPMonadExactRustM`), so `RustM` is a monad level `rustLevel` of `WRPDouble`, with
assertions `Prop` and exception postconditions `Error → Prop`. Over the one-level family
`rustLevels`, a pure function `f` is the program `pure ∘ f`, and `FailRefOn P c f` is the
square with top `pure ∘ f`, bottom `c`, left side the identity concretization with the return
relation `xc = xa ∧ P xa` and right side the identity arrow (`failRefOn_iff_sq`). A single
computation is a refinement `RefinementWP.Refines P id id c (pure b) eqRel`
(`failRef_iff_refines`).

The squares paste: vertically with a square whose top is `c`, by `WRPLevels.Sq.vcomp`
(`FailRefOn.sq_vcomp`, for a square inside the `RustM` level), and horizontally as the failure
square of the Kleisli composite (`FailRefOn.sq_comp`).

## Main definitions

* `instWPMonadExactRustM`: the weakest precondition of `RustM` is exact.
* `rustLevel`, `rustLevels`: the monad level of `RustM`, and its one-level family.
* `preV P`: the vertical arrow with identity concretization and return relation
  `xc = xa ∧ P xa`.

## Main results

* `failRef_iff_refines`: `FailRef P c b` is the refinement of `pure b` by `c` under `P`.
* `failRefOn_iff_sq`: `FailRefOn P c f` is a refinement square.
* `FailRefOn.sq_comp`: the failure square of a Kleisli composite from the squares of its two
  parts.
* `FailRefOn.sq_vcomp`: vertical pasting of a failure square with a square below its bottom.

## Search words

refinement square, double category, data refinement, panic freedom, RustM level, extracted
Rust, Std.WP, weakest precondition
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Refinement.RustMFail

open _root_.Std.WP Lean.Order RefinementWP CatCrypt.Refinement.WRPDouble

/-- The weakest precondition of a `RustM` computation, by cases. -/
theorem wp_rustM_eq {β : Type} (c : RustM β) (Q : β → Prop) (E : Error → Prop) :
    wp c Q E = (match c with | .ok v => Q v | .fail e => E e | .div => False) := by
  cases c
  · exact HaxLean.Aeneas.Std.RustM.wp_ok _ _ _
  · exact HaxLean.Aeneas.Std.RustM.wp_fail _ _ _
  · exact HaxLean.Aeneas.Std.RustM.wp_div _ _

/-- The weakest precondition of `RustM` is exact at `pure` and bind. -/
instance instWPMonadExactRustM : WPMonadExact HaxLean.Aeneas.Std.RustM.{0}
    (Pred := Prop) (EPosts := HaxLean.Aeneas.Std.Error → Prop) where
  wp_pure_le a Q E := by
    change wp (HaxLean.Aeneas.Std.RustM.ok a) Q E ⊑ Q a
    rw [HaxLean.Aeneas.Std.RustM.wp_ok]
  wp_bind_le x f Q E := by
    cases x with
    | ok a =>
      change wp (f a) Q E ⊑ wp (HaxLean.Aeneas.Std.RustM.ok a) (fun v => wp (f v) Q E) E
      rw [HaxLean.Aeneas.Std.RustM.wp_ok]
    | fail e =>
      change wp (HaxLean.Aeneas.Std.RustM.fail e : HaxLean.Aeneas.Std.RustM _) Q E ⊑ _
      rw [HaxLean.Aeneas.Std.RustM.wp_fail, HaxLean.Aeneas.Std.RustM.wp_fail]
    | div =>
      change wp (HaxLean.Aeneas.Std.RustM.div : HaxLean.Aeneas.Std.RustM _) Q E ⊑ _
      rw [HaxLean.Aeneas.Std.RustM.wp_div, HaxLean.Aeneas.Std.RustM.wp_div]

/-- The monad level of `RustM`: assertions `Prop`, exception postconditions `Error → Prop`. -/
def rustLevel : Level.{0, 0, 0, 0} where
  m := HaxLean.Aeneas.Std.RustM
  Pred := Prop
  E := HaxLean.Aeneas.Std.Error → Prop

/-- The one-level family of `RustM`. -/
abbrev rustLevels : Unit → Level.{0, 0, 0, 0} := fun _ => rustLevel

/-- **Bridge to `Refines`.** `FailRef P c b` is the refinement of the abstract `pure b` by
`c` under the precondition `P`, along the identity concretization and exception map, at
equal return values. -/
theorem failRef_iff_refines {β : Type} {P : Prop} {c : RustM β} {b : β} :
    FailRef P c b ↔
      Refines P Concretization.id (fun e => e) c (Pure.pure b : RustM β) eqRel := by
  constructor
  · intro h hp
    rw [h hp]
    exact (Refines.compile_pure (mc := HaxLean.Aeneas.Std.RustM) (ma := HaxLean.Aeneas.Std.RustM)
      (γ := Concretization.id) (eps := fun e => e)
      (P := (True : Prop)) (Q := eqRel) (y := b) (x := b)
      (fun _ => by simp [eqRel])) trivial
  · intro h hp
    have ht := wrp_transport (Qa := fun v => v = b) (Ea := fun _ => False) h
    have hw : wp c (fun v => v = b) (fun _ => False) := by
      have := ht (by rw [meet_prop_eq_and]; exact ⟨hp, (wp_rustM_eq (.ok b) _ _).mpr rfl⟩)
      rwa [Concretization.id_post_eqRel] at this
    rw [wp_rustM_eq] at hw
    cases c with
    | ok v => exact congrArg _ hw
    | fail e => exact hw.elim
    | div => exact hw.elim

/-- The vertical arrow of a precondition `P`: the identity concretization and exception map,
with the return relation `xc = xa ∧ P xa`. -/
noncomputable def preV {X : Type} (P : X → Prop) :
    VHom rustLevels ⟨(), X⟩ ⟨(), X⟩ :=
  { WRPTransformers.VHom.id _ with R := fun xc xa => xc = xa ∧ P xa }

/-- **Bridge to refinement squares.** `FailRefOn P c f` is the square with top `pure ∘ f`,
bottom `c`, left side `preV P` and right side the identity arrow. -/
theorem failRefOn_iff_sq {X Y : Type} {P : X → Prop} {c : X → RustM Y} {f : X → Y} :
    FailRefOn P c f ↔
      Sq rustLevels (.mk (fun x => (Pure.pure (f x) : RustM Y))) (preV P)
        (WRPTransformers.VHom.id _) (.mk c) := by
  refine Iff.trans ?_ (sq_iff_refines rustLevels (i := ()) (j := ()) (X := X) (Y := Y)
    (fun x => (Pure.pure (f x) : RustM Y)) (preV P) (WRPTransformers.VHom.id _) c).symm
  refine ⟨fun h => ⟨rfl, rfl, fun xc xa => ?_⟩, fun ⟨_, _, h⟩ x hx => ?_⟩
  · intro ⟨hxa, hp⟩
    subst hxa
    exact failRef_iff_refines.1 (h xc) hp
  · have hr : Refines (x = x ∧ P x) Concretization.id (fun e => e) (c x)
        (Pure.pure (f x) : RustM Y) eqRel := h x x
    exact failRef_iff_refines.2
      (Refines.mono (P := P x) (fun hp => ⟨rfl, hp⟩) (fun _ _ q => q) hr) hx

/-- **Horizontal composite of failure squares.** Two failure squares whose preconditions are
linked by the first pure function compose to the failure square of the Kleisli composite. -/
theorem FailRefOn.sq_comp {X Y Z : Type} {P : X → Prop} {Q : Y → Prop} {c : X → RustM Y}
    {k : Y → RustM Z} {f : X → Y} {g : Y → Z}
    (h₁ : Sq rustLevels (.mk (fun x => (Pure.pure (f x) : RustM Y))) (preV P)
      (WRPTransformers.VHom.id _) (.mk c))
    (h₂ : Sq rustLevels (.mk (fun y => (Pure.pure (g y) : RustM Z))) (preV Q)
      (WRPTransformers.VHom.id _) (.mk k))
    (hPQ : ∀ x, P x → Q (f x)) :
    Sq rustLevels (.mk (fun x => (Pure.pure (g (f x)) : RustM Z))) (preV P)
      (WRPTransformers.VHom.id _) (.mk (fun x => c x >>= k)) :=
  failRefOn_iff_sq.1 ((failRefOn_iff_sq.2 h₁).bind (failRefOn_iff_sq.2 h₂) hPQ)

/-- **Vertical pasting.** A failure square with bottom `c` and a square with top `c` and
bottom `c'` paste to a square from `pure ∘ f` down to `c'`. -/
theorem FailRefOn.sq_vcomp {X Y : Type} {P : X → Prop} {c c' : X → RustM Y} {f : X → Y}
    {fv : VHom rustLevels ⟨(), X⟩ ⟨(), X⟩} {gv : VHom rustLevels ⟨(), Y⟩ ⟨(), Y⟩}
    (h : FailRefOn P c f) (h' : Sq rustLevels (.mk c) fv gv (.mk c')) :
    Sq rustLevels (.mk (fun x => (Pure.pure (f x) : RustM Y)))
      (WRPTransformers.VHom.comp (preV P) fv)
      (WRPTransformers.VHom.comp (WRPTransformers.VHom.id _) gv) (.mk c') :=
  WRPLevels.Sq.vcomp (failRefOn_iff_sq.1 h) h'

end CatCrypt.Refinement.RustMFail
