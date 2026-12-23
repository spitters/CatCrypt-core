/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCCascadeParInterchange
public import CatCryptCore.Crypto.ProtBicatMonoidal

/-!
# The 1-cell interchange of the protocol bicategory, from `sumMap_link_sum`

A 1-cell `π : a → T (b ⊕ I)` of the protocol bicategory is a stateless handler of the monomial
interface `a y^ (b ⊕ I)` over the monad `T`. Its horizontal composite `hcompProt π₁ π₂` is the
cascade with leaks: the stateless package `leakyCascade` linked into the sum of the two
handlers, which sends a request to the left interface, forwards an answer on its output channel
to the right interface, and returns a leak of either side at once. The tensor `ucTensor` is the
sum handler reindexed along `tensorLens`, whose direction map is `tensorRoute`. This file states
both operations for stateful handlers over an arbitrary lawful monad (`hcompH`, `tensorH`) and
derives their interchange law from PolyFun's `Stateful.sumMap_link_sum` at the outer package
`sumMap leakyCascade leakyCascade`, by the argument of `Sys.cascadeH_parH_interchange`; the
middle-four exchange of the leaks, `middleFour`, is the direction map of `middleFourLens`. The
strict 1-cell interchange `hcompProt_ucTensor_interchange` is the instance at lifted stateless
handlers of a `UCMonadBase`.

## Main definitions

* `UCMonad.leakyCascade`: the stateless free handler of the cascade with leaks.
* `UCMonad.tensorLens`, `UCMonad.middleFourLens`: the lenses whose direction maps are
  `tensorRoute` and `Sum.map id middleFour`.
* `UCMonad.hcompH`, `UCMonad.tensorH`: horizontal composition and tensor of stateful handlers
  of 1-cell interfaces.

## Main results

* `UCMonad.leakyCascade_tensorLens`: the cascade with leaks of the tensored interfaces is
  `sumMap leakyCascade leakyCascade` relabelled along the lenses of the tensor and the
  middle-four exchange.
* `UCMonad.hcompH_tensorH_interchange`: the interchange of `hcompH` and `tensorH` in every
  lawful monad, derived from `Stateful.sumMap_link_sum`.
* `UCMonad.hcompProt_ucTensor_interchange_of_sumMap`: the statement of
  `hcompProt_ucTensor_interchange`, obtained as the instance at lifted stateless handlers.

## Search words

interchange law, protocol bicategory, horizontal composition, tensor, middle four, leak,
cascade, stateless handler, polynomial functor, PolyFun, link, sumMap
-/

@[expose] public section
set_option autoImplicit false

namespace UCMonad

open CatCrypt.Core CatCrypt.Crypto PFunctor PFunctor.Handler CatCrypt.Crypto.HandlerLaws

universe v

/-! ## The lenses and the cascade with leaks -/

section Lenses

variable {a a₁ a₂ b b₁ b₂ c c₁ c₂ I₁ I₂ I₃ I₄ : Type}

/-- The lens of the tensor: the identity on requests, and `tensorRoute` on the answers of each
side. -/
def tensorLens :
    Lens ((a₁ ⊕ a₂) y^ ((b₁ ⊕ b₂) ⊕ (I₁ ⊕ I₂)))
      (a₁ y^ (b₁ ⊕ I₁) + a₂ y^ (b₂ ⊕ I₂) : PFunctor.{0, 0}) where
  toFunA x := x
  toFunB
    | .inl _, y => tensorRoute (.inl y)
    | .inr _, y => tensorRoute (.inr y)

/-- The lens of the middle-four exchange of the leaks: the identity on requests, and
`Sum.map id middleFour` on answers. -/
def middleFourLens :
    Lens (a y^ (c ⊕ ((I₁ ⊕ I₃) ⊕ (I₂ ⊕ I₄)))) (a y^ (c ⊕ ((I₁ ⊕ I₂) ⊕ (I₃ ⊕ I₄)))) where
  toFunA x := x
  toFunB _ z := Sum.map id middleFour z

/-- The stateless free handler of the cascade with leaks: the request is sent to the left
interface; an answer on its output channel is sent to the right interface, whose output is the
answer;
a leak of either interface is returned at once, tagged with its side. -/
def leakyCascade :
    Handler (FreeM (a y^ (b ⊕ I₁) + b y^ (c ⊕ I₂) : PFunctor.{0, 0})) (a y^ (c ⊕ (I₁ ⊕ I₂))) :=
  ⟨fun x => FreeM.liftBind (Sum.inl x) (Sum.elim
    (fun m => FreeM.liftBind (Sum.inr m) (Sum.elim (fun o => FreeM.pure (.inl o))
      (fun j => FreeM.pure (.inr (.inr j)))))
    (fun i => FreeM.pure (.inr (.inl i))))⟩

/-- **The cascade with leaks against the tensor.** The parallel package
`sumMap leakyCascade leakyCascade`, relabelled along the middle-four exchange on its imports,
reindexed along `tensorLens` and then along `middleFourLens` on its exports, is the cascade with
leaks of the tensored interfaces relabelled along `tensorLens` on its imports. -/
theorem leakyCascade_tensorLens :
    ((((Stateful.sumMap
        (Stateful.lift (S := PUnit) (leakyCascade (a := a₁) (b := b₁) (c := c₁) (I₁ := I₁)
          (I₂ := I₂)))
        (Stateful.lift (S := PUnit) (leakyCascade (a := a₂) (b := b₂) (c := c₂) (I₁ := I₃)
          (I₂ := I₄)))).mapLens midFourLens).reindex (Handler.ofLens tensorLens)).reindex
        (Handler.ofLens middleFourLens)) =
      (Stateful.lift (S := PUnit × PUnit) leakyCascade).mapLens
        (Lens.sumMap tensorLens tensorLens) := by
  refine Handler.ext fun x => ?_
  rcases x with x | x <;> refine StateT.ext fun s => ?_ <;>
    change FreeM.liftBind _ _ = FreeM.liftBind _ _ <;> congr 1 <;> funext y <;>
    rcases y with y | y
  all_goals first
    | rfl
    | change FreeM.liftBind _ _ = FreeM.liftBind _ _
      congr 1
      funext z
      rcases z with z | z <;> rfl

end Lenses

/-! ## Horizontal composition and tensor of stateful handlers -/

section Handlers

variable {m : Type → Type v} [Monad m] [LawfulMonad m]
  {τ υ τ' υ' a a₁ a₂ b b₁ b₂ c c₁ c₂ I₁ I₂ I₃ I₄ : Type}

/-- Horizontal composition of two stateful handlers of 1-cell interfaces: the stateless package
`leakyCascade` linked into their sum, with the trivial state component removed. -/
def hcompH (h : Stateful m τ (a y^ (b ⊕ I₁))) (k : Stateful m υ (b y^ (c ⊕ I₂))) :
    Stateful m (τ × υ) (a y^ (c ⊕ (I₁ ⊕ I₂))) :=
  Stateful.stateCongr (_root_.Equiv.punitProd (τ × υ))
    ((Stateful.lift (S := PUnit) leakyCascade).link (Stateful.sum h k))

/-- Tensor of two stateful handlers of 1-cell interfaces: their sum reindexed along
`tensorLens`. -/
def tensorH (h : Stateful m τ (a₁ y^ (b₁ ⊕ I₁))) (h' : Stateful m τ' (a₂ y^ (b₂ ⊕ I₂))) :
    Stateful m (τ × τ') ((a₁ ⊕ a₂) y^ ((b₁ ⊕ b₂) ⊕ (I₁ ⊕ I₂))) :=
  (Stateful.sum h h').reindex (Handler.ofLens tensorLens)

/-- **Interchange of horizontal composition and tensor.** In every lawful monad, the
horizontal composite of two tensors of stateful handlers is the tensor of their horizontal
composites, reindexed along the middle-four exchange of the leaks, up to the exchange of the
middle state components. The proof is PolyFun's `Stateful.sumMap_link_sum` at the outer package
`sumMap leakyCascade leakyCascade`, with `leakyCascade_tensorLens` and
`sum_sum_reindex_midFour`. -/
theorem hcompH_tensorH_interchange (h₁ : Stateful m τ (a₁ y^ (b₁ ⊕ I₁)))
    (k₁ : Stateful m υ (b₁ y^ (c₁ ⊕ I₂))) (h₂ : Stateful m τ' (a₂ y^ (b₂ ⊕ I₃)))
    (k₂ : Stateful m υ' (b₂ y^ (c₂ ⊕ I₄))) :
    Stateful.stateCongr (Equiv.prodProdProdComm τ υ τ' υ')
        ((tensorH (hcompH h₁ k₁) (hcompH h₂ k₂)).reindex (Handler.ofLens middleFourLens)) =
      hcompH (tensorH h₁ h₂) (tensorH k₁ k₂) := by
  have hL : Stateful.sum ((Stateful.lift (S := PUnit) leakyCascade).link (Stateful.sum h₁ k₁))
      ((Stateful.lift (S := PUnit) leakyCascade).link (Stateful.sum h₂ k₂)) =
      Stateful.stateCongr (Equiv.prodProdProdComm PUnit (τ × υ) PUnit (τ' × υ')).symm
        ((Stateful.sumMap (Stateful.lift (S := PUnit) leakyCascade)
          (Stateful.lift (S := PUnit) leakyCascade)).link
            (Stateful.sum (Stateful.sum h₁ k₁) (Stateful.sum h₂ k₂))) := by
    rw [Stateful.sumMap_link_sum, stateCongr_stateCongr, Equiv.self_trans_symm,
      stateCongr_refl]
  have hM : Stateful.sum (Stateful.sum h₁ k₁) (Stateful.sum h₂ k₂) =
      Stateful.stateCongr (Equiv.prodProdProdComm τ υ τ' υ').symm
        ((Stateful.sum (Stateful.sum h₁ h₂) (Stateful.sum k₁ k₂)).reindex
          (Handler.ofLens midFourLens)) := by
    rw [sum_sum_reindex_midFour, stateCongr_stateCongr, Equiv.self_trans_symm,
      stateCongr_refl]
  have hU : Stateful.lift
      (m := FreeM ((a₁ ⊕ a₂) y^ ((b₁ ⊕ b₂) ⊕ (I₁ ⊕ I₃)) + (b₁ ⊕ b₂) y^ ((c₁ ⊕ c₂) ⊕ (I₂ ⊕ I₄))))
      (S := PUnit × PUnit) leakyCascade =
      Stateful.stateCongr (Equiv.prodPUnit PUnit).symm (Stateful.lift (S := PUnit) leakyCascade) :=
    (stateCongr_lift _ _).symm
  unfold tensorH hcompH
  rw [sum_stateCongr, hL, stateCongr_stateCongr, reindex_stateCongr, reindex_stateCongr,
    reindex_link, reindex_link, hM, link_stateCongr, link_reindex_ofLens, mapLens_reindex,
    mapLens_reindex, leakyCascade_tensorLens, ← link_reindex_ofLens, sum_reindex_ofLens, hU,
    stateCongr_link]
  simp only [stateCongr_stateCongr]
  exact congrArg (Stateful.stateCongr · _) (Equiv.ext fun _ => rfl)

end Handlers

/-! ## The 1-cell interchange -/

section Cells

variable {T : Type → Type} [UCMonadBase T]
  {τ υ a b c a₁ b₁ c₁ I₁ I₂ a₂ b₂ c₂ I₃ I₄ : Type}

/-- The horizontal composite of two lifted stateless handlers is the lifted `hcompProt`. -/
theorem hcompH_lift (p : a → T (b ⊕ I₁)) (q : b → T (c ⊕ I₂)) :
    hcompH (Stateful.lift (S := τ) (m := T) (P := a y^ (b ⊕ I₁)) (Handler.mk p))
        (Stateful.lift (S := υ) (m := T) (P := b y^ (c ⊕ I₂)) (Handler.mk q)) =
      Stateful.lift (P := a y^ (c ⊕ (I₁ ⊕ I₂))) (Handler.mk (hcompProt p q)) := by
  refine Handler.ext fun x => ?_
  refine StateT.ext fun s => ?_
  rw [hcompH, ← Stateful.reindex_eq_link, Stateful.reindex_apply]
  unfold leakyCascade
  rw [Stateful.run_liftBind, Stateful.sum_inl_run]
  simp only [Stateful.lift, StateT.run_lift, hcompProt, map_bind, bind_assoc, pure_bind,
    map_pure]
  refine bind_congr fun y => ?_
  rcases y with y | y
  · dsimp only [Prod.map, Sum.elim_inl, _root_.id]
    rw [Stateful.run_liftBind, Stateful.sum_inr_run]
    simp only [Stateful.lift, StateT.run_lift, map_bind, bind_assoc, pure_bind, map_pure]
    refine bind_congr fun z => ?_
    rcases z with z | z <;> simp
  · simp

/-- The tensor of two lifted stateless handlers is the lifted `ucTensor`. -/
theorem tensorH_lift (p : a₁ → T (b₁ ⊕ I₁)) (q : a₂ → T (b₂ ⊕ I₂)) :
    tensorH (Stateful.lift (S := τ) (m := T) (P := a₁ y^ (b₁ ⊕ I₁)) (Handler.mk p))
        (Stateful.lift (S := υ) (m := T) (P := a₂ y^ (b₂ ⊕ I₂)) (Handler.mk q)) =
      Stateful.lift (P := (a₁ ⊕ a₂) y^ ((b₁ ⊕ b₂) ⊕ (I₁ ⊕ I₂)))
        (Handler.mk (ucTensor p q)) := by
  refine Handler.ext fun x => ?_
  refine StateT.ext fun s => ?_
  rcases x with x | x <;>
    rw [tensorH, Stateful.reindex_apply, Handler.ofLens_apply, Stateful.run_liftBind] <;>
    simp only [tensorLens] <;>
    (first | rw [Stateful.sum_inl_run] | rw [Stateful.sum_inr_run]) <;>
    simp [Stateful.lift, ucTensor_inl, ucTensor_inr]

/-- Reindexing a lifted stateless handler along `middleFourLens` post-composes it with the
middle-four exchange of the leaks. -/
theorem reindex_lift_middleFourLens (p : a → T (c ⊕ ((I₁ ⊕ I₂) ⊕ (I₃ ⊕ I₄)))) :
    (Stateful.lift (S := τ) (P := a y^ (c ⊕ ((I₁ ⊕ I₂) ⊕ (I₃ ⊕ I₄)))) (Handler.mk p)).reindex
        (Handler.ofLens middleFourLens) =
      Stateful.lift (P := a y^ (c ⊕ ((I₁ ⊕ I₃) ⊕ (I₂ ⊕ I₄))))
        (Handler.mk fun x => p x >>= fun z => pure (Sum.map id middleFour z)) := by
  refine Handler.ext fun x => ?_
  refine StateT.ext fun s => ?_
  rw [Stateful.reindex_apply, Handler.ofLens_apply, Stateful.run_liftBind]
  simp only [Stateful.lift, StateT.run_lift, bind_assoc, pure_bind]
  rfl

/-- A lifted stateless handler on an inhabited state determines the handler. -/
theorem lift_injective {P : PFunctor.{0, 0}} [Inhabited τ] {p q : Handler T P}
    (h : Stateful.lift (S := τ) p = Stateful.lift (S := τ) q) : p = q := by
  refine Handler.ext fun x => ?_
  have hx := congrArg (fun k => Prod.fst <$> (k x).run default) h
  simpa [Stateful.lift] using hx

/-- **Strict 1-cell interchange, from `sumMap_link_sum`.** Composing tensors equals tensoring
compositions, up to the middle-four exchange of the leaks. This is the statement of
`hcompProt_ucTensor_interchange`, obtained as the instance of `hcompH_tensorH_interchange` at
lifted stateless handlers. -/
theorem hcompProt_ucTensor_interchange_of_sumMap
    (π₁ : a₁ → T (b₁ ⊕ I₁)) (π₂ : b₁ → T (c₁ ⊕ I₂))
    (π₃ : a₂ → T (b₂ ⊕ I₃)) (π₄ : b₂ → T (c₂ ⊕ I₄)) :
    hcompProt (ucTensor π₁ π₃) (ucTensor π₂ π₄)
    = fun x => ucTensor (hcompProt π₁ π₂) (hcompProt π₃ π₄) x >>=
        fun z => pure (Sum.map id middleFour z) := by
  have h := hcompH_tensorH_interchange (m := T)
    (Stateful.lift (S := PUnit) (P := a₁ y^ (b₁ ⊕ I₁)) (Handler.mk π₁))
    (Stateful.lift (S := PUnit) (P := b₁ y^ (c₁ ⊕ I₂)) (Handler.mk π₂))
    (Stateful.lift (S := PUnit) (P := a₂ y^ (b₂ ⊕ I₃)) (Handler.mk π₃))
    (Stateful.lift (S := PUnit) (P := b₂ y^ (c₂ ⊕ I₄)) (Handler.mk π₄))
  rw [hcompH_lift, hcompH_lift, tensorH_lift, reindex_lift_middleFourLens, stateCongr_lift,
    tensorH_lift, tensorH_lift, hcompH_lift] at h
  exact (congrArg Handler.toFun (lift_injective h)).symm

end Cells

end UCMonad
