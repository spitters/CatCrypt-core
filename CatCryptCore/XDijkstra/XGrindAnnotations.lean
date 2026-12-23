/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.XDijkstra.XPredCore
public import CatCryptCore.XDijkstra.XPostShape
public import CatCryptCore.XDijkstra.XCostMonad
public import CatCryptCore.XDijkstra.XErrMonad
public import CatCryptCore.XDijkstra.XTimedMonad
public import CatCryptCore.XDijkstra.XHeapSoundness
public import CatCryptCore.XDijkstra.XCostMonadModelWP
public import CatCryptCore.XDijkstra.Rel.XSDistrSoundness
public import CatCryptCore.Quantum.EffectWP
public import CatCryptCore.Core.Heap
public import CatCryptCore.GameLang.EarlyTyped
public import CatCryptCore.Squirrel.DDH
public import CatCryptCore.Unary.ExpectationVCGenLoops

/-!
# `grind` attributes for program-logic rewrite lemmas

## Main definitions

None.

## Main results

* `grind` attributes on the heap and typed-key update rules `Heap.set_set_same`,
  `TKey.get_set`, `TKey.set_get`, `TKey.set_set`, `NameVal.set_set_same`
* `grind` attributes on the weakest-precondition evaluation rules `wpQ_id`,
  `SPCompU.wp_pure`, `TickM.wp_apply`, `XCorePT.wp_self` and the observation lemmas
  `xwp_sdistr`, `xwp_costM`, `xwp_errM`, `xwp_stateM`, `xwp_self`, `xwp_timedM`
-/

set_option autoImplicit false
set_option linter.privateModule false

@[expose] public section

attribute [grind =] CatCrypt.Core.Heap.set_set_same CatCrypt.GameLang.TKey.get_set
  CatCrypt.GameLang.TKey.set_get CatCrypt.GameLang.TKey.set_set
  CatCrypt.Quantum.EffectWP.wpQ_id CatCrypt.Crypto.SquirrelLogic.NameVal.set_set_same
  CatCrypt.Unary.SPCompU.wp_pure CatCrypt.XDijkstra.TickM.wp_apply
  CatCrypt.XDijkstra.XCorePT.wp_self CatCrypt.XDijkstra.xwp_sdistr
  CatCrypt.XDijkstra.xwp_costM CatCrypt.XDijkstra.xwp_errM CatCrypt.XDijkstra.xwp_stateM
  CatCrypt.XDijkstra.xwp_self CatCrypt.XDijkstra.xwp_timedM

open CatCrypt.Core CatCrypt.GameLang in
example (h : Heap) (l : Location) (v₁ v₂ : l.ty) :
    (h.set l v₁).set l v₂ = h.set l v₂ := by grind

open CatCrypt.GameLang in
example {S : CvSig} {xs : List (Var × S.Ty)} (k : TKey S xs) (j : Fin xs.length)
    (v v' : S.Car (xs.get j).2) : (k.set j v).set j v' = k.set j v' := by grind

open CatCrypt.Crypto.SquirrelLogic in
example {N : NameSig} (ν : NameVal N) (s : N.Sym) (y : N.Idx s) (w w' : N.Val s) :
    (ν.set s y w).set s y w' = ν.set s y w' := by grind

open CatCrypt.XDijkstra Std.WP Lean.Order in
example {σ α : Type} (x : TickM σ α) (post : α → σ → ℕ → Prop) (e : EStack⟨⟩) (s : σ) (c : ℕ) :
    wp x post e s c = post (x.run s).1.1 (x.run s).1.2 (c + (x.run s).2) := by grind
