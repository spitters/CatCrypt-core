/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import PolyFun.PFunctor.Handler.Stateful.Link

/-!
# Laws of linking stateful handlers

Generic laws of PolyFun's `Stateful.link` over a lawful monad: transport of the outer state along
an equivalence commutes with linking, and linking into a handler reindexed along a lens is linking
the package relabelled along the lens.

## Main results

* `HandlerLaws.stateCongr_link`: `(stateCongr e o).link i` is `stateCongr` of `o.link i`.
* `HandlerLaws.link_reindex_ofLens`: `o.link (i.reindex (ofLens l)) = (o.mapLens l).link i`.

## Search words

stateful handler, link, stateCongr, reindex, mapLens, PolyFun
-/

@[expose] public section
set_option autoImplicit false

namespace CatCrypt.Crypto.HandlerLaws

open PFunctor PFunctor.Handler

universe v uA uA' uB

variable {m : Type → Type v} [Monad m] [LawfulMonad m] {S T U : Type}
  {M : PFunctor.{uA, 0}} {N : PFunctor.{uA', 0}} {E : PFunctor.{uB, 0}}

/-- Transport of the outer state commutes with linking. -/
theorem stateCongr_link (e : S ≃ T) (o : Stateful (FreeM M) S E) (i : Stateful m U M) :
    (Stateful.stateCongr e o).link i =
      Stateful.stateCongr (e.prodCongr (Equiv.refl U)) (o.link i) := by
  refine Handler.ext fun a => ?_
  refine StateT.ext fun st => ?_
  obtain ⟨s, t⟩ := st
  simp only [Stateful.link_apply_run, Stateful.stateCongr_apply_run, Stateful.run_map,
    Functor.map_map, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_symm, Equiv.refl_apply]
  rfl

/-- Linking into a handler reindexed along a lens is linking the package relabelled along the
lens. -/
theorem link_reindex_ofLens (l : Lens M N) (o : Stateful (FreeM M) S E) (i : Stateful m U N) :
    o.link (i.reindex (Handler.ofLens l)) = (o.mapLens l).link i := by
  refine Handler.ext fun a => ?_
  refine StateT.ext fun st => ?_
  obtain ⟨s, t⟩ := st
  rw [Stateful.link_apply_run, Stateful.link_apply_run, Stateful.mapLens_apply_run,
    Stateful.run_reindex, Handler.liftM_ofLens]

end CatCrypt.Crypto.HandlerLaws
