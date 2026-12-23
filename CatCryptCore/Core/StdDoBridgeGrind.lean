/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Core.StdDoBridge
public import CatCryptCore.Unary.ExpectationWP

/-!
# `grind` evaluation lemmas for the `SPComp` weakest preconditions

Verification conditions left by `mvcgen` on `SPComp` programs contain
`(wp⟦c⟧ Q s).down` at program leaves. The lemmas here evaluate that term at
each program constructor, so that `grind` closes the condition. They restate the
semantics of `CatCrypt.Core.SPComp.instWPMonad` and `CatCrypt.wpE`.

## Main definitions

None.

## Main results

* `wp_pure_down`, `wp_pureCon_down`, `wp_bind_down`, `wp_bindCon_down`,
  `wp_get_down`, `wp_set_down`, `wp_sample_down`, `wp_fail_down` — evaluation of
  the support-level weakest precondition at a program constructor
* `wpE_bindOp_grind` — `wpE_bind` for the `>>=` form
* `grind` attributes on `wpE_pure`, `wpE_bind`, `wpE_add`, `wpE_const_mul` and `wpE_mono`,
  the weakest preexpectation rules
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Core.SPComp

open CatCrypt.Prob Std.Do
open scoped ENNReal

variable {α β : Type}

/-- Support-level weakest precondition of `pure`. -/
@[grind =]
theorem wp_pure_down (a : α) (Q : PostCond α spPostShape) (s : Heap) :
    (wp⟦(Pure.pure a : SPComp α)⟧ Q s).down ↔ (Q.1 a s).down := by
  simp only [wp_eq, wpSupport_apply_down, monad_pure_eq, SPComp.pure_def,
    SDistr.pure_apply_none, SDistr.pure_apply_some_ne_zero_iff]
  grind

/-- Support-level weakest precondition of the prefix form `SPComp.pure`. -/
@[grind =]
theorem wp_pureCon_down (a : α) (Q : PostCond α spPostShape) (s : Heap) :
    (wp⟦SPComp.pure a⟧ Q s).down ↔ (Q.1 a s).down := by
  simp only [wp_eq, wpSupport_apply_down, SPComp.pure_def, SDistr.pure_apply_none,
    SDistr.pure_apply_some_ne_zero_iff]
  grind

/-- Support-level weakest precondition of `bind`. -/
@[grind =]
theorem wp_bind_down (c : SPComp α) (f : α → SPComp β) (Q : PostCond β spPostShape) (s : Heap) :
    (wp⟦c >>= f⟧ Q s).down ↔
      (wp⟦c⟧ (fun a s' => wp⟦f a⟧ Q s', Q.2) s).down := by
  rw [WPMonad.wp_bind]
  simp only [PredTrans.apply_Bind_bind]

/-- Support-level weakest precondition of the prefix form `SPComp.bind`. -/
@[grind =]
theorem wp_bindCon_down (c : SPComp α) (f : α → SPComp β) (Q : PostCond β spPostShape)
    (s : Heap) :
    (wp⟦SPComp.bind c f⟧ Q s).down ↔
      (wp⟦c⟧ (fun a s' => wp⟦f a⟧ Q s', Q.2) s).down := by
  rw [← monad_bind_eq, WPMonad.wp_bind]
  simp only [PredTrans.apply_Bind_bind]

/-- Support-level weakest precondition of a heap read. -/
@[grind =]
theorem wp_get_down (l : Location) (Q : PostCond l.ty spPostShape) (s : Heap) :
    (wp⟦SPComp.get l⟧ Q s).down ↔ (Q.1 (s.get l) s).down := by
  simp only [wp_eq, wpSupport_apply_down, SPComp.get_def, SDistr.pure_apply_none,
    SDistr.pure_apply_some_ne_zero_iff]
  grind

/-- Support-level weakest precondition of a heap write. -/
@[grind =]
theorem wp_set_down (l : Location) (v : l.ty) (Q : PostCond Unit spPostShape) (s : Heap) :
    (wp⟦SPComp.set l v⟧ Q s).down ↔ (Q.1 () (s.set l v)).down := by
  simp only [wp_eq, wpSupport_apply_down, SPComp.set_def, SDistr.pure_apply_none,
    SDistr.pure_apply_some_ne_zero_iff]
  grind

/-- Support-level weakest precondition of a uniform sample. -/
@[grind =]
theorem wp_sample_down (A : Type) [Fintype A] [Nonempty A] (Q : PostCond A spPostShape)
    (s : Heap) :
    (wp⟦SPComp.sample A⟧ Q s).down ↔ ∀ a, (Q.1 a s).down := by
  simp [wp_eq, wpSupport_apply_down, SPComp.sample, SDistr.bind_apply_some_ne_zero_iff,
    SDistr.bind_apply_none_ne_zero_iff, SDistr.pure_apply_none,
    SDistr.pure_apply_some_ne_zero_iff, SDistr.uniform_apply_none, SDistr.uniform_apply_some]

/-- Support-level weakest precondition of `fail`: the failure barrel. -/
@[grind =]
theorem wp_fail_down (Q : PostCond α spPostShape) (s : Heap) :
    (wp⟦(SPComp.fail : SPComp α)⟧ Q s).down ↔ (Q.2.1 ⟨⟩).down := by
  simp [wp_eq, wpSupport_apply_down, SPComp.fail, SDistr.fail_apply_some]

end CatCrypt.Core.SPComp

namespace CatCrypt.Unary

open CatCrypt.Core CatCrypt.Prob
open scoped ENNReal

variable {α β : Type}

attribute [grind =] wpE_pure wpE_bind
attribute [grind =_] wpE_add wpE_const_mul
attribute [grind ←] wpE_mono

/-- `wpE_bind` for the `>>=` form produced by `do` blocks. The pattern of `wpE_bind` has head
`SPComp.bind`, which `grind` does not match against `Bind.bind`, so the rule is restated. -/
@[grind =]
theorem wpE_bindOp_grind (c : SPComp α) (f : α → SPComp β) (post : β → Heap → ℝ≥0∞) (h : Heap) :
    wpE (c >>= f) post h = wpE c (fun a h' => wpE (f a) post h') h :=
  wpE_bind c f post h

end CatCrypt.Unary

namespace CatCrypt.Core.StdDoBridgeGrindExamples

open CatCrypt.Core CatCrypt.Prob CatCrypt.Unary Std.Do CatCryptGrind
open scoped ENNReal

/-- Demo location storing a `Bool`. -/
abbrev bLoc : Location := ⟨0, Bool⟩

example (s : Heap) : ∀ a : Bool,
    (wp⟦(pure (a || !a) : SPComp Bool)⟧ (PostCond.noThrow fun r _ => ⌜r = true⌝) s).down := by
  grind

example (s : Heap) : ∀ a : Bool,
    (wp⟦do
          SPComp.set bLoc a
          let r ← SPComp.get bLoc
          pure (r == a)⟧
        (PostCond.noThrow fun r _ => ⌜r = true⌝) s).down := by
  grind

example (s : Heap) : ∀ a : Bool,
    (wp⟦do
          SPComp.set bLoc a
          let r ← SPComp.get bLoc
          pure (r == a)⟧
        (PostCond.noThrow fun _ _ => ⌜True⌝) s).down := by
  grind

example (s : Heap) : ∀ a : Bool,
    (wp⟦do
          SPComp.set bLoc a
          pure a⟧
        (PostCond.noThrow fun _ _ => ⌜True⌝) s).down := by
  grind

example (s : Heap) : ∀ a : Bool,
    (wp⟦do
          SPComp.set bLoc (!a)
          pure a⟧
        (PostCond.noThrow fun _ _ => ⌜True⌝) s).down := by
  grind

example (c : SPComp Bool) (f : Bool → Bool) (post : Bool → Heap → ℝ≥0∞) (h : Heap) :
    wpE (do let b ← c; SPComp.pure (f b)) post h = wpE c (fun b h' => post (f b) h') h := by
  grind

example (c : SPComp Bool) (p q : Bool → Heap → ℝ≥0∞) (h : Heap)
    (hpq : ∀ a h', p a h' ≤ q a h') : wpE c p h ≤ wpE c q h := by
  grind

example (c : SPComp Bool) (p q : Bool → Heap → ℝ≥0∞) (h : Heap) :
    wpE c p h + wpE c q h = wpE c (fun a h' => p a h' + q a h') h := by
  grind

example (c : SPComp Bool) (k : ℝ≥0∞) (p : Bool → Heap → ℝ≥0∞) (h : Heap) :
    k * wpE c p h = wpE c (fun a h' => k * p a h') h := by
  grind

end CatCrypt.Core.StdDoBridgeGrindExamples
