/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCLoopbackTrace
public import PolyFun.PFunctor.Handler.Stateful.Charge

/-!
# Reactive systems as stateful handlers of polynomial interfaces

A reactive system `Sys τ E O` (`CatCryptCore.Crypto.UCTransparent`) has an initial state and a
step `τ → E → SPComp (τ × O)`. A stateful handler of the monomial interface `E y^ O` over the
monad `SPComp` (`PFunctor.Handler.Stateful SPComp τ (E y^ O)`, PolyFun) answers each position
`e : E` by a computation `StateT τ SPComp O`. The two are the same data up to the order of the
arguments and the order of the pair of state and output. This file states that equivalence and
transports the composition operators and laws of PolyFun's stateful handlers to systems.

## Main definitions

* `Sys.stepEquiv` — steps of systems are stateful handlers of `E y^ O` over `SPComp`.
* `Sys.toHandler`, `Sys.equivHandler` — a system is an initial state and a stateful handler.
* `Sys.mapState` — a system transported along an equivalence of state types.
* `Sys.parLens` — the lens from the tagged interface `(E ⊕ E') y^ (O ⊕ O')` of `Sys.par` to the
  sum of interfaces `E y^ O + E' y^ O'`.
* `Sys.cascade` — the stateless free handler that answers `e` by calling `e` on the left
  interface and the answer on the right interface.
* `Sys.linkPkg` — a package of PolyFun (a stateful handler over free programs of `E y^ O`)
  linked in front of a system with interface `E y^ O`.

## Main results

* `Sys.toHandler_par` — parallel composition `Sys.par` is the sum handler `Stateful.sum`,
  reindexed along `parLens`.
* `Sys.toHandler_seq`, `Sys.toHandler_seq_link` — the cascade `Sys.seq` is the sum handler
  reindexed along `cascade`, and equivalently PolyFun's `link` of the stateless package
  `cascade` with the sum handler.
* `Sys.linkPkg_link` — associativity of linking packages in front of a system, from
  `Stateful.link_assoc`.
* `Sys.linkPkg_lift_id` — linking the identity package is the identity up to the unit state,
  from `Stateful.lift_id_link`.
* `Sys.linkPkg_run_chargeBound` — a run of a linked system is a run of the system on a program
  whose charge is bounded by the charge certificate of the package (`WithinCharge.run`).

## References

* D. I. Spivak and N. Niu, *Polynomial Functors: A Mathematical Theory of Interaction*,
  Chapter 4 (dynamical systems as lenses) and the monadic reading of interfaces.

## Search words

reactive system, Mealy machine, stateful handler, polynomial functor, PolyFun, link, package,
parallel composition, cascade, charge bound
-/

@[expose] public section
set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core PFunctor PFunctor.Handler

namespace Sys

variable {τ υ σ ρ E O E' O' P : Type}

/-! ## Steps are stateful handlers -/

/-- Steps of systems with state `τ`, events `E` and outputs `O` are the stateful handlers of the
monomial interface `E y^ O` over `SPComp`. -/
noncomputable def stepEquiv :
    (τ → E → SPComp (τ × O)) ≃ Handler.Stateful SPComp τ (E y^ O) where
  toFun f := ⟨fun e => StateT.mk fun t => SPComp.map Prod.swap (f t e)⟩
  invFun h t e := SPComp.map Prod.swap ((h e).run t)
  left_inv f := by
    funext t e
    simp only [StateT.run, StateT.mk, SPComp.map_comp, Function.comp_def, Prod.swap_swap]
    exact SPComp.map_id _
  right_inv h := by
    refine Handler.ext fun e => ?_
    refine StateT.ext fun t => ?_
    simp only [StateT.run, StateT.mk, SPComp.map_comp, Function.comp_def, Prod.swap_swap]
    exact SPComp.map_id _

/-- The step of a system as a stateful handler of `E y^ O` over `SPComp`. -/
noncomputable def toHandler (S : Sys τ E O) : Handler.Stateful SPComp τ (E y^ O) :=
  stepEquiv S.step

/-- Unfolding lemma of `toHandler`. -/
@[simp] theorem toHandler_apply_run (S : Sys τ E O) (e : E) (t : τ) :
    (S.toHandler e).run t = SPComp.map Prod.swap (S.step t e) :=
  rfl

/-- A system is an initial state together with a stateful handler of `E y^ O` over `SPComp`. -/
noncomputable def equivHandler : Sys τ E O ≃ τ × Handler.Stateful SPComp τ (E y^ O) where
  toFun S := (S.init, S.toHandler)
  invFun p := ⟨p.1, stepEquiv.symm p.2⟩
  left_inv S := by
    cases S
    simp [toHandler]
  right_inv p := by
    simp [toHandler]

/-- Two systems are equal when their initial states and handlers are equal. -/
theorem ext_handler {S T : Sys τ E O} (hi : S.init = T.init) (hh : S.toHandler = T.toHandler) :
    S = T :=
  equivHandler.injective (Prod.ext hi hh)

/-! ## Transport along state equivalences -/

/-- The system `S` with its state transported along `e`. -/
noncomputable def mapState (e : τ ≃ υ) (S : Sys τ E O) : Sys υ E O where
  init := e S.init
  step u x := SPComp.map (Prod.map e _root_.id) (S.step (e.symm u) x)

/-- Transporting the state of a system transports the state of its handler. -/
theorem toHandler_mapState (e : τ ≃ υ) (S : Sys τ E O) :
    (S.mapState e).toHandler = Stateful.stateCongr e S.toHandler := by
  refine Handler.ext fun x => ?_
  refine StateT.ext fun u => ?_
  change SPComp.map Prod.swap (SPComp.map (Prod.map e _root_.id) (S.step (e.symm u) x)) =
    SPComp.map (Prod.map _root_.id e) (SPComp.map Prod.swap (S.step (e.symm u) x))
  simp only [SPComp.map_comp]
  rfl

/-! ## Parallel composition -/

/-- Directions of `parLens`: an answer on a summand is tagged with its side. -/
def parLensB : (a : E ⊕ E') → (E y^ O + E' y^ O' : PFunctor.{0, 0}).B a → O ⊕ O'
  | .inl _, o => .inl o
  | .inr _, o => .inr o

/-- The lens from the tagged interface of `Sys.par` to the sum of the two interfaces: the
identity on events, and the tag of the side on answers. -/
def parLens : Lens ((E ⊕ E') y^ (O ⊕ O')) (E y^ O + E' y^ O' : PFunctor.{0, 0}) where
  toFunA a := a
  toFunB := parLensB

/-- **Parallel composition is the sum handler.** The handler of `X.par Y` is PolyFun's sum of
the two handlers on the product state, reindexed along `parLens`. -/
theorem toHandler_par (X : Sys τ E O) (Y : Sys υ E' O') :
    (X.par Y).toHandler =
      (Stateful.sum X.toHandler Y.toHandler).reindex (Handler.ofLens parLens) := by
  refine Handler.ext fun a => ?_
  refine StateT.ext fun s => ?_
  cases a with
  | inl e =>
    change SPComp.map Prod.swap
        (SPComp.map (fun q => ((q.1, s.2), (Sum.inl q.2 : O ⊕ O'))) (X.step s.1 e)) =
      SPComp.bind (SPComp.map (Prod.map _root_.id (·, s.2)) (SPComp.map Prod.swap (X.step s.1 e)))
        (fun r => SPComp.pure ((Sum.inl r.1 : O ⊕ O'), r.2))
    simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    rfl
  | inr e =>
    change SPComp.map Prod.swap
        (SPComp.map (fun q => ((s.1, q.1), (Sum.inr q.2 : O ⊕ O'))) (Y.step s.2 e)) =
      SPComp.bind (SPComp.map (Prod.map _root_.id (s.1, ·)) (SPComp.map Prod.swap (Y.step s.2 e)))
        (fun r => SPComp.pure ((Sum.inr r.1 : O ⊕ O'), r.2))
    simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    rfl

/-! ## The cascade -/

/-- The stateless free handler of the cascade: the event `e` is sent to the left interface, and
its answer to the right interface, whose answer is the answer. -/
def cascade : Handler (FreeM (E y^ O + O y^ P : PFunctor.{0, 0})) (E y^ P) :=
  ⟨fun e => FreeM.liftBind (Sum.inl e) fun o => FreeM.liftBind (Sum.inr o) fun p => FreeM.pure p⟩

/-- **The cascade is a reindexed sum.** The handler of `S.seq T` is PolyFun's sum of the two
handlers on the product state, reindexed along `cascade`. -/
theorem toHandler_seq (S : Sys τ E O) (T : Sys υ O P) :
    (S.seq T).toHandler = (Stateful.sum S.toHandler T.toHandler).reindex cascade := by
  refine Handler.ext fun e => ?_
  refine StateT.ext fun s => ?_
  change SPComp.map Prod.swap (SPComp.bind (S.step s.1 e) fun q =>
      SPComp.map (fun r => ((q.1, r.1), r.2)) (T.step s.2 q.2)) =
    SPComp.bind (SPComp.map (Prod.map _root_.id (·, s.2)) (SPComp.map Prod.swap (S.step s.1 e)))
      (fun r => SPComp.bind
        (SPComp.map (Prod.map _root_.id (r.2.1, ·)) (SPComp.map Prod.swap (T.step r.2.2 r.1)))
        (fun r' => SPComp.pure (r'.1, r'.2)))
  simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
  rfl

/-- **The cascade is a link.** The handler of `S.seq T` is PolyFun's `link` of the stateless
package `cascade` with the sum of the two handlers, up to the trivial state component. -/
theorem toHandler_seq_link (S : Sys τ E O) (T : Sys υ O P) :
    (S.seq T).toHandler =
      Stateful.stateCongr (_root_.Equiv.punitProd (τ × υ))
        ((Stateful.lift (S := PUnit) cascade).link
          (Stateful.sum S.toHandler T.toHandler)) := by
  rw [toHandler_seq, Stateful.reindex_eq_link]

/-! ## Packages linked in front of a system -/

/-- The package `pkg`, which answers each event of `E'` by a free program over the interface
`E y^ O` of `S`, linked in front of `S`, from the package state `s₀`. -/
noncomputable def linkPkg (pkg : Handler.Stateful (FreeM (E y^ O)) σ (E' y^ O')) (s₀ : σ)
    (S : Sys τ E O) : Sys (σ × τ) E' O' :=
  equivHandler.symm ((s₀, S.init), pkg.link S.toHandler)

/-- The handler of a linked system is PolyFun's `link`. -/
@[simp] theorem toHandler_linkPkg (pkg : Handler.Stateful (FreeM (E y^ O)) σ (E' y^ O'))
    (s₀ : σ) (S : Sys τ E O) : (linkPkg pkg s₀ S).toHandler = pkg.link S.toHandler :=
  congrArg Prod.snd (equivHandler.apply_symm_apply ((s₀, S.init), pkg.link S.toHandler))

/-- The initial state of a linked system. -/
@[simp] theorem linkPkg_init (pkg : Handler.Stateful (FreeM (E y^ O)) σ (E' y^ O'))
    (s₀ : σ) (S : Sys τ E O) : (linkPkg pkg s₀ S).init = (s₀, S.init) :=
  rfl

/-- **Associativity.** Linking a linked package in front of a system is linking the two packages
one after the other, up to the reassociation of the state. -/
theorem linkPkg_link {I : Type}
    (a : Handler.Stateful (FreeM (P y^ I)) σ (E' y^ O'))
    (b : Handler.Stateful (FreeM (E y^ O)) ρ (P y^ I)) (s : σ) (r : ρ) (S : Sys τ E O) :
    linkPkg (a.link b) (s, r) S =
      (linkPkg a s (linkPkg b r S)).mapState (_root_.Equiv.prodAssoc σ ρ τ).symm := by
  refine ext_handler rfl ?_
  simp only [toHandler_mapState, toHandler_linkPkg]
  exact Stateful.link_assoc a b S.toHandler

/-- **Unit.** Linking the identity package in front of a system changes only the state, which
gains a trivial component. -/
theorem linkPkg_lift_id (S : Sys τ E O) :
    linkPkg (Stateful.lift (S := PUnit) (Handler.id (E y^ O))) PUnit.unit S =
      S.mapState (_root_.Equiv.punitProd τ).symm := by
  refine ext_handler rfl ?_
  rw [toHandler_mapState, toHandler_linkPkg]
  exact Stateful.lift_id_link S.toHandler

/-- **Charge of a linked run.** If the package answers each event `a` of `E'` by a program of
charge at most `c a` under the cost `d` of the events of `S`, then running a program `x` of charge
bound `B` through the linked system runs `S` on a program of charge bound `B` under `d`. -/
theorem linkPkg_run_chargeBound {ω : Type} [AddMonoid ω] [Preorder ω] [AddLeftMono ω]
    [AddRightMono ω] {pkg : Handler.Stateful (FreeM (E y^ O)) σ (E' y^ O')}
    {d : E → ω} {c : E' → ω} (hpkg : pkg.WithinCharge d c) (S : Sys τ E O) {α : Type}
    {x : FreeM (E' y^ O') α} {B b : ω} (hx : x.IsChargeBound c B b) (s : σ) (t : τ) :
    ∃ y : FreeM (E y^ O) (α × σ), y.IsChargeBound d B b ∧
      (linkPkg pkg s S).toHandler.run x (s, t) =
        (fun r : (α × σ) × τ => (r.1.1, (r.1.2, r.2))) <$> S.toHandler.run y t :=
  ⟨pkg.run x s, hpkg.run hx s, by rw [toHandler_linkPkg, Stateful.run_link]⟩

end Sys

end CatCrypt.Crypto.UCTransparent
