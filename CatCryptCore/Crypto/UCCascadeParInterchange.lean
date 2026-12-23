/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.SysHandler
public import CatCryptCore.Crypto.UCLoopbackMonoidal
public import CatCryptCore.Container.StatefulHandlerLaws

/-!
# The interchange of the cascade and the parallel composition, from `sumMap_link_sum`

The cascade of reactive systems is PolyFun's `link` of the stateless package `Sys.cascade` with
a sum handler (`Sys.toHandler_seq_link`), and the parallel composition is the sum handler
reindexed along `Sys.parLens` (`Sys.toHandler_par`). This file states both operations for
stateful handlers over an arbitrary lawful monad (`Sys.cascadeH`, `Sys.parH`) and derives their
interchange law from PolyFun's interchange of `link` with parallel composition,
`Stateful.sumMap_link_sum`, applied to the outer package `sumMap cascade cascade`. Two lens
identities connect the two sides: the cascade of the summed interfaces is `sumMap cascade cascade`
relabelled along `parLens` on its exports and its imports, and the middle-four exchange of
interfaces commutes with `Stateful.sum` up to the exchange of the middle state components. The
interchange law of systems, `Sys.StepMapOn.seq_par`, is the instance at the monad `SPComp`.

## Main definitions

* `HandlerLaws.midFourLens`: the lens `(P₁ + P₂) + (P₃ + P₄) → (P₁ + P₃) + (P₂ + P₄)`.
* `Sys.cascadeH`, `Sys.parH`: the cascade and the parallel composition of stateful handlers of
  monomial interfaces over a monad `m`.

## Main results

* `HandlerLaws.sum_sum_reindex_midFour`: the middle-four exchange of interfaces against
  `Stateful.sum`, up to `Equiv.prodProdProdComm`.
* `Sys.cascade_parLens`: the cascade of the summed interfaces is `sumMap cascade cascade`
  relabelled along `parLens` on exports and imports.
* `Sys.cascadeH_parH_interchange`: the parallel composition of two cascades is the cascade of
  the parallel compositions, up to the exchange of the middle state components, in every lawful
  monad; derived from `Stateful.sumMap_link_sum`.
* `Sys.StepMapOn.seq_par_of_sumMap`: the interchange law of reactive systems
  (`Sys.StepMapOn.seq_par`), obtained as the instance of `cascadeH_parH_interchange` at
  `SPComp` through `Sys.toHandler_seq_link` and `Sys.toHandler_par`.

## References

* N. Niu and D. I. Spivak, *Polynomial Functors: A Mathematical Theory of Interaction*,
  §6.3.1 (the interchange of composition and the parallel product of polynomials).

## Search words

interchange law, cascade, parallel composition, middle four, stateful handler, polynomial
functor, PolyFun, link, sumMap, reactive system, step map
-/

@[expose] public section
set_option autoImplicit false

namespace CatCrypt.Crypto.HandlerLaws

open PFunctor PFunctor.Handler

universe v uA uA' uB uB'

variable {m : Type → Type v} {S T U S₁ S₂ S₃ S₄ : Type}

/-! ## Transport along state equivalences -/

section Functor

variable [Functor m] [LawfulFunctor m] {P : PFunctor.{uA, 0}} {Q : PFunctor.{uA', 0}}

/-- Transport along the identity equivalence is the identity. -/
theorem stateCongr_refl (h : Stateful m S P) : Stateful.stateCongr (Equiv.refl S) h = h := by
  refine Handler.ext fun a => ?_
  refine StateT.ext fun s => ?_
  simp [Stateful.stateCongr_apply_run]

/-- Transport along two equivalences is transport along their composite. -/
theorem stateCongr_stateCongr (e₁ : S₁ ≃ S₂) (e₂ : S₂ ≃ S₃) (h : Stateful m S₁ P) :
    Stateful.stateCongr e₂ (Stateful.stateCongr e₁ h) = Stateful.stateCongr (e₁.trans e₂) h := by
  refine Handler.ext fun a => ?_
  refine StateT.ext fun s => ?_
  simp only [Stateful.stateCongr_apply_run, Functor.map_map, Equiv.symm_trans_apply]
  rfl

/-- The sum of two transported handlers is the transported sum handler. -/
theorem sum_stateCongr (e₁ : S₁ ≃ S₂) (e₂ : S₃ ≃ S₄) (f : Stateful m S₁ P)
    (g : Stateful m S₃ Q) :
    Stateful.sum (Stateful.stateCongr e₁ f) (Stateful.stateCongr e₂ g) =
      Stateful.stateCongr (e₁.prodCongr e₂) (Stateful.sum f g) := by
  refine Handler.ext fun a => ?_
  rcases a with a | a <;> refine StateT.ext fun ⟨s₁, s₂⟩ => ?_ <;>
    simp only [Stateful.sum_inl_run, Stateful.sum_inr_run, Stateful.stateCongr_apply_run,
      Functor.map_map, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_fst,
      Prod.map_snd] <;>
    congr 1 <;> funext r <;> simp [Prod.map]

end Functor

section Monad

variable [Monad m] [LawfulMonad m] {P : PFunctor.{uA, 0}} {Q : PFunctor.{uA', 0}}

/-- Running a program through a transported handler runs it from the transported state and
transports the final state. -/
theorem run_stateCongr (e : S ≃ T) (h : Stateful m S P) {α : Type} (x : FreeM P α) (t : T) :
    (Stateful.stateCongr e h).run x t = Prod.map _root_.id e <$> h.run x (e.symm t) := by
  rw [Stateful.run_map_eq_of_apply_map_eq h (Stateful.stateCongr e h) e
    (fun a s => by rw [Stateful.stateCongr_apply_run, Equiv.symm_apply_apply]) x (e.symm t),
    Equiv.apply_symm_apply]

/-- Reindexing commutes with transport along a state equivalence. -/
theorem reindex_stateCongr (f : Handler (FreeM Q) P) (e : S ≃ T) (h : Stateful m S Q) :
    (Stateful.stateCongr e h).reindex f = Stateful.stateCongr e (h.reindex f) := by
  refine Handler.ext fun a => ?_
  refine StateT.ext fun t => ?_
  rw [Stateful.reindex_apply, Stateful.stateCongr_apply_run, Stateful.reindex_apply,
    run_stateCongr]

/-- A lifted stateless handler is invariant under transport of its state. -/
theorem stateCongr_lift (e : S ≃ T) (h : Handler m P) :
    Stateful.stateCongr e (Stateful.lift (S := S) h) = Stateful.lift h := by
  refine Handler.ext fun a => ?_
  refine StateT.ext fun t => ?_
  simp [Stateful.stateCongr_apply_run, Stateful.lift]

/-- Reindexing a sum handler along the sum of two lenses is the sum of the reindexed
handlers. -/
theorem sum_reindex_ofLens {P₁ : PFunctor.{uA, 0}} {P₂ : PFunctor.{uA', 0}}
    {Q₁ : PFunctor.{uB, 0}} {Q₂ : PFunctor.{uB', 0}} (l₁ : Lens P₁ Q₁) (l₂ : Lens P₂ Q₂)
    (f : Stateful m S Q₁) (g : Stateful m T Q₂) :
    (Stateful.sum f g).reindex (Handler.ofLens (Lens.sumMap l₁ l₂)) =
      Stateful.sum (f.reindex (Handler.ofLens l₁)) (g.reindex (Handler.ofLens l₂)) := by
  refine Handler.ext fun a => ?_
  rcases a with a | a <;> refine StateT.ext fun ⟨s₁, s₂⟩ => ?_ <;>
    simp only [Stateful.reindex_apply, Handler.ofLens_apply, Stateful.run_liftBind,
      Stateful.sum_inl_run, Stateful.sum_inr_run, Lens.sumMap, Sum.map_inl, Sum.map_inr,
      map_bind, bind_map_left] <;>
    exact bind_congr fun _ => by simp [Stateful.run]

/-! ## Packages: linking, relabelling and reindexing -/

variable {M : PFunctor.{uA, 0}} {N : PFunctor.{uA', 0}} {E : PFunctor.{uB, 0}}
  {E₀ : PFunctor.{uB', 0}}

/-- Transport of the inner state commutes with linking. -/
theorem link_stateCongr (e : T ≃ U) (o : Stateful (FreeM M) S E) (i : Stateful m T M) :
    o.link (Stateful.stateCongr e i) =
      Stateful.stateCongr ((Equiv.refl S).prodCongr e) (o.link i) := by
  refine Handler.ext fun a => ?_
  refine StateT.ext fun st => ?_
  obtain ⟨s, u⟩ := st
  simp only [Stateful.link_apply_run, Stateful.stateCongr_apply_run, run_stateCongr,
    Functor.map_map, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_symm, Equiv.refl_apply]
  rfl

/-- Reindexing the exports of a linked package reindexes the exports of its outer package. -/
theorem reindex_link (f : Handler (FreeM E) E₀) (o : Stateful (FreeM M) S E)
    (i : Stateful m U M) : (o.link i).reindex f = (o.reindex f).link i := by
  refine Handler.ext fun a => ?_
  refine StateT.ext fun st => ?_
  obtain ⟨s, t⟩ := st
  rw [Stateful.reindex_apply, Stateful.link_apply_run, Stateful.reindex_apply,
    Stateful.run_link]

/-- Relabelling the imports of a package commutes with reindexing its exports. -/
theorem mapLens_reindex (l : Lens M N) (f : Handler (FreeM E) E₀) (o : Stateful (FreeM M) S E) :
    (o.reindex f).mapLens l = (o.mapLens l).reindex f := by
  refine Handler.ext fun a => ?_
  refine StateT.ext fun s => ?_
  rw [Stateful.mapLens_apply_run, Stateful.reindex_apply, Stateful.reindex_apply,
    Stateful.run_mapLens]

end Monad

/-! ## The middle-four exchange -/

/-- The middle-four exchange of interfaces `(P₁ + P₂) + (P₃ + P₄) → (P₁ + P₃) + (P₂ + P₄)`: the
positions are exchanged and the directions are unchanged. -/
def midFourLens {P₁ P₂ P₃ P₄ : PFunctor.{uA, uB}} :
    Lens ((P₁ + P₂) + (P₃ + P₄) : PFunctor.{uA, uB}) ((P₁ + P₃) + (P₂ + P₄) : PFunctor.{uA, uB})
    where
  toFunA
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr b) => .inr (.inl b)
    | .inr (.inl c) => .inl (.inr c)
    | .inr (.inr d) => .inr (.inr d)
  toFunB
    | .inl (.inl _), x => x
    | .inl (.inr _), x => x
    | .inr (.inl _), x => x
    | .inr (.inr _), x => x

/-- **The middle-four exchange against the sum handler.** Reindexing the sum of two sums along
the middle-four exchange of interfaces is the sum of the exchanged sums, transported along the
exchange of the middle state components. -/
theorem sum_sum_reindex_midFour [Monad m] [LawfulMonad m] {P₁ P₂ P₃ P₄ : PFunctor.{uA, 0}}
    (f₁ : Stateful m S₁ P₁) (f₂ : Stateful m S₂ P₂) (f₃ : Stateful m S₃ P₃)
    (f₄ : Stateful m S₄ P₄) :
    (Stateful.sum (Stateful.sum f₁ f₃) (Stateful.sum f₂ f₄)).reindex
        (Handler.ofLens midFourLens) =
      Stateful.stateCongr (Equiv.prodProdProdComm S₁ S₂ S₃ S₄)
        (Stateful.sum (Stateful.sum f₁ f₂) (Stateful.sum f₃ f₄)) := by
  refine Handler.ext fun a => ?_
  rcases a with (a | a) | (a | a) <;> refine StateT.ext fun ⟨⟨s₁, s₃⟩, s₂, s₄⟩ => ?_ <;>
    simp only [Stateful.reindex_apply, Handler.ofLens_apply, Stateful.run_liftBind, midFourLens,
      Stateful.sum_inl_run, Stateful.sum_inr_run, Stateful.stateCongr_apply_run,
      Functor.map_map] <;>
    exact (bind_pure _).trans rfl

end CatCrypt.Crypto.HandlerLaws

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core PFunctor PFunctor.Handler CatCrypt.Crypto.HandlerLaws

namespace Sys

universe v

variable {τ υ τ' υ' E O P E' O' P' : Type}

/-! ## The cascade and the parallel composition of handlers -/

section Handlers

variable {m : Type → Type v} [Monad m] [LawfulMonad m]

/-- The cascade of two stateful handlers over `m`: the stateless package `cascade` linked into
their sum, with the trivial state component removed. At `m = SPComp` it is the handler of
`Sys.seq` (`toHandler_seq_link`). -/
def cascadeH (h : Stateful m τ (E y^ O)) (k : Stateful m υ (O y^ P)) :
    Stateful m (τ × υ) (E y^ P) :=
  Stateful.stateCongr (_root_.Equiv.punitProd (τ × υ))
    ((Stateful.lift (S := PUnit) cascade).link (Stateful.sum h k))

/-- The parallel composition of two stateful handlers over `m`: their sum reindexed along
`parLens`. At `m = SPComp` it is the handler of `Sys.par` (`toHandler_par`). -/
def parH (h : Stateful m τ (E y^ O)) (h' : Stateful m τ' (E' y^ O')) :
    Stateful m (τ × τ') ((E ⊕ E') y^ (O ⊕ O')) :=
  (Stateful.sum h h').reindex (Handler.ofLens parLens)

/-- **The cascade against `parLens`.** The cascade of the summed interfaces, relabelled along
`parLens` on its imports, is the parallel package `sumMap cascade cascade` relabelled along the
middle-four exchange on its imports and reindexed along `parLens` on its exports. -/
theorem cascade_parLens :
    ((Stateful.sumMap (Stateful.lift (S := PUnit) (cascade (E := E) (O := O) (P := P)))
        (Stateful.lift (S := PUnit) (cascade (E := E') (O := O') (P := P')))).mapLens
          midFourLens).reindex (Handler.ofLens parLens) =
      (Stateful.lift (S := PUnit × PUnit) cascade).mapLens (Lens.sumMap parLens parLens) := by
  refine Handler.ext fun a => ?_
  rcases a with e | e <;> refine StateT.ext fun s => ?_ <;> rfl

/-- **Interchange of the cascade and the parallel composition.** In every lawful monad, the
parallel composition of two cascades of stateful handlers is the cascade of their parallel
compositions, up to the exchange of the middle state components. The proof is PolyFun's
`Stateful.sumMap_link_sum` at the outer package `sumMap cascade cascade`, with
`cascade_parLens` and `sum_sum_reindex_midFour`. -/
theorem cascadeH_parH_interchange (h₁ : Stateful m τ (E y^ O)) (k₁ : Stateful m υ (O y^ P))
    (h₂ : Stateful m τ' (E' y^ O')) (k₂ : Stateful m υ' (O' y^ P')) :
    Stateful.stateCongr (Equiv.prodProdProdComm τ υ τ' υ')
        (parH (cascadeH h₁ k₁) (cascadeH h₂ k₂)) =
      cascadeH (parH h₁ h₂) (parH k₁ k₂) := by
  have hL : Stateful.sum ((Stateful.lift (S := PUnit) cascade).link (Stateful.sum h₁ k₁))
      ((Stateful.lift (S := PUnit) cascade).link (Stateful.sum h₂ k₂)) =
      Stateful.stateCongr (Equiv.prodProdProdComm PUnit (τ × υ) PUnit (τ' × υ')).symm
        ((Stateful.sumMap (Stateful.lift (S := PUnit) cascade)
          (Stateful.lift (S := PUnit) cascade)).link
            (Stateful.sum (Stateful.sum h₁ k₁) (Stateful.sum h₂ k₂))) := by
    rw [Stateful.sumMap_link_sum, stateCongr_stateCongr, Equiv.self_trans_symm,
      stateCongr_refl]
  have hM : Stateful.sum (Stateful.sum h₁ k₁) (Stateful.sum h₂ k₂) =
      Stateful.stateCongr (Equiv.prodProdProdComm τ υ τ' υ').symm
        ((Stateful.sum (Stateful.sum h₁ h₂) (Stateful.sum k₁ k₂)).reindex
          (Handler.ofLens midFourLens)) := by
    rw [sum_sum_reindex_midFour, stateCongr_stateCongr, Equiv.self_trans_symm,
      stateCongr_refl]
  have hU : Stateful.lift (m := FreeM ((E ⊕ E') y^ (O ⊕ O') + (O ⊕ O') y^ (P ⊕ P')))
      (S := PUnit × PUnit) cascade =
      Stateful.stateCongr (Equiv.prodPUnit PUnit).symm (Stateful.lift (S := PUnit) cascade) :=
    (stateCongr_lift _ _).symm
  unfold parH cascadeH
  rw [sum_stateCongr, hL, stateCongr_stateCongr, reindex_stateCongr, reindex_link, hM,
    link_stateCongr, link_reindex_ofLens, mapLens_reindex, cascade_parLens,
    ← link_reindex_ofLens, sum_reindex_ofLens, hU, stateCongr_link]
  simp only [stateCongr_stateCongr]
  exact congrArg (Stateful.stateCongr · _) (Equiv.ext fun _ => rfl)

end Handlers

/-! ## The interchange law of reactive systems -/

/-- A state equivalence that carries the handler of `R` to the handler of `I` and the initial
state to the initial state is a step map on the trivial invariant. -/
theorem StepMapOn.of_stateCongr_toHandler {R : Sys τ E O} {I : Sys υ E O} (e : τ ≃ υ)
    (hinit : e R.init = I.init) (h : Stateful.stateCongr e R.toHandler = I.toHandler) :
    StepMapOn R I (fun _ => True) e := by
  have hI : R.mapState e = I := ext_handler hinit (by rw [toHandler_mapState, h])
  subst hI
  refine StepMapOn.of_step e rfl fun t x => ?_
  simp only [mapState, Equiv.symm_apply_apply]
  rfl

/-- **Interchange**, derived from PolyFun's `sumMap_link_sum`. The parallel composition of two
cascades is the cascade of the parallel compositions; the state map exchanges the middle
components. This is the statement of `StepMapOn.seq_par`, obtained as the instance of
`cascadeH_parH_interchange` at `SPComp` through `toHandler_seq_link` and `toHandler_par`. -/
theorem StepMapOn.seq_par_of_sumMap (S : Sys τ E O) (T : Sys υ O P) (S' : Sys τ' E' O')
    (T' : Sys υ' O' P') :
    StepMapOn ((S.seq T).par (S'.seq T')) ((S.par S').seq (T.par T')) (fun _ => True)
      (fun s => ((s.1.1, s.2.1), (s.1.2, s.2.2))) :=
  StepMapOn.of_stateCongr_toHandler (Equiv.prodProdProdComm τ υ τ' υ') rfl (by
    simp only [toHandler_par, toHandler_seq_link]
    exact cascadeH_parH_interchange _ _ _ _)

end Sys

end CatCrypt.Crypto.UCTransparent
