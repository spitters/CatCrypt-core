/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Unary.ExpectationVCGenCore
public import CatCryptCore.Core.StdDoBridgeGrind

/-!
# `grind` bridge from the upper-bound weakest precondition to `wpE`

Verification conditions left by `vcgen` on `SPCompU` programs state an order
relation between values of `ℝ≥0∞ᵒᵈ` that contain `wp (SPCompU.lift c) post e`. The
bridge below rewrites that weakest precondition to `wpE`, and the `grind` attributes on
the order-dual unfolding lemmas and on the `wpE` and `wpEF` rules let `grind` finish.

## Main definitions

None.

## Main results

* `CatCrypt.Unary.SPCompU.wp_zero_eq_wpE`: at failure weight `toDual 0`, the upper-bound
  weakest precondition is `wpE` over the order dual
* `CatCrypt.Unary.wp_bot_apply_eq_wpE`: the lower-bound weakest precondition at `⊥`, applied to a
  heap, is `wpE`
* `grind` attributes on `ENNReal.leanOrder_rel_iff_le`, `ENNReal.leanOrder_rel_dual_iff`,
  `wpE_fail`, `wpE_get`, `wpE_set`, `wpE_sample`, `wpEF_pure`, `wpEF_get`, `wpEF_set`,
  `wpEF_fail`, `wpEF_bind`, `wpEF_sample` and `OrderedMonadAlgebra.wp_pure`
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Unary

open CatCrypt.Core CatCrypt.Prob Std.WP
open scoped ENNReal

/-- At failure weight `toDual 0`, the weakest precondition of `SPCompU` is `wpE` over the
order dual of `ℝ≥0∞`. -/
@[grind =]
theorem SPCompU.wp_zero_eq_wpE {α : Type} (c : SPComp α) (post : α → Heap → ℝ≥0∞ᵒᵈ)
    (h : Heap) :
    wp (SPCompU.lift c) post (OrderDual.toDual 0) h =
      OrderDual.toDual (wpE c (fun a h' => OrderDual.ofDual (post a h')) h) := by
  simp [SPCompU.wp_eq, wpEF]

/-- At the exception postcondition `⊥`, the weakest precondition of `SPComp` applied to a heap is
`wpE`. -/
@[grind =]
theorem wp_bot_apply_eq_wpE {α : Type} (c : SPComp α) (post : α → Heap → ℝ≥0∞) (h : Heap) :
    wp c post Lean.Order.bot h = wpE c post h := by
  rw [wp_bot_eq_wpE]

attribute [grind =] ENNReal.leanOrder_rel_iff_le ENNReal.leanOrder_rel_dual_iff
  wp_bot_eq_wpE wpE_fail wpE_get wpE_set wpE_sample wpEF_bind wpEF_sample wpEF_pure wpEF_get
  wpEF_set wpEF_fail CatCrypt.OrderedMonadAlgebra.wp_pure

example (l : Location) (v : l.ty) (post : Unit → Heap → ℝ≥0∞) (e : ℝ≥0∞) (h : Heap) :
    wpEF (SPComp.set l v) post e h = post () (h.set l v) := by grind

example {α : Type} (post : α → Heap → ℝ≥0∞) (e : ℝ≥0∞) (h : Heap) :
    wpEF (SPComp.fail : SPComp α) post e h = e := by grind

end CatCrypt.Unary
