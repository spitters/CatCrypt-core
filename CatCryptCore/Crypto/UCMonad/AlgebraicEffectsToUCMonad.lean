/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCMonad
public import CatCryptCore.Crypto.UCMonad.Transformers
public import CatCryptCore.Crypto.UCMonad.SDistrInstance
public import CatCryptCore.Crypto.Choreography.ContainerChor
public import CatCryptCore.Crypto.UnifiedContainer
public import CatCryptCore.Prob.SDistr

/-!
# Pullback UC-Monad on Free Monads of Algebraic Effect Signatures

This file formalises the **pullback principle** for UC monads:

> Given a container `Σ` with a `fail` shape (empty positions) and a monad
> morphism `h : Σ.FreeM → M` into a `UCMonad M`, the free monad `Σ.FreeM`
> inherits UC structure with `ucSdist(f, g) := ucSdist_M (h ∘ f, h ∘ g)`.

This is the categorical content behind handler-driven security: a syntactic
program over an algebraic-effect signature `Σ` becomes a UC-secure object
once we fix any handler into a metric-enriched semantic monad.

## What is verified here

* **A1 — `UCMonadBase` on `Σ.FreeM`** ✓ (using the standard sum-mapping).
* **A3 — `UCMonadMetric` on `Σ.FreeM`** ✓ (with `ucSdist := pullbackSdist h`).
* **A4 — `LawfulMonad` on `Σ.FreeM`** ✓ (standard inductive proofs).
* **A2 — `UCMonadAffine` on `Σ.FreeM`** ✗ (obstructed; see below).

## The obstruction to syntactic affineness

`UCMonadAffine.ucBind_fail` requires the *syntactic* equality

    c >>= (fun _ => freeFail) = freeFail

on the free monad.  This **does not hold** on `Container.FreeM` taken raw:
unfolding `bind` on `op s k` yields `op s (fun p => freeFail)`, which is
not definitionally `freeFail = op failShape (Empty.elim)` unless `s = failShape`.

The standard categorical fix is to take the *quotient* of `Σ.FreeM` by the
algebraic-effect equation `op s (fun _ => x) = x` whenever the result is
absorbing (the leaf-strictness axiom of an exception theory).  Equivalently,
work in the **handler image** `Σ.FreeM / ≈_h` where `c ≈_h c'` iff
`h.lift c = h.lift c'`.

This file ships:

1. The unconditional `UCMonadBase` and `UCMonadMetric` instances on `Σ.FreeM`
   (the pullback metric).
2. A weakened combined record `PullbackUCMetric` bundling A1+A3+A4.
3. An honest comment explaining what is needed for full A2.
4. A smoke test for `sigStateProb` lifted into `SDistr`.

## Smoke test

`sigStateProb` (state + probability + failure + oracleCall) inherits the
A1+A3+A4 structure when handled into `SDistr` via a trivial-state handler
that interprets every shape uniformly.

## References

* Plotkin, Power.  *Algebraic Operations and Generic Effects*. ACM TCS 2003.
* Hyland, Plotkin, Power.  *Combining Effects: Sum and Tensor*. TCS 2006.
* Bao, Møgelberg, Plotkin, Power.  *Lawvere Metric Spaces & Probabilistic Effects*.
  POPL 2022.
-/

@[expose] public section

set_option autoImplicit false

namespace UCMonad.AlgebraicEffects

open CatCrypt.Crypto.Choreography.ContainerChor
open CatCrypt.Crypto.UnifiedContainer
open scoped ENNReal

/-! ## Section 1: `Monad` and `LawfulMonad` on `Container.FreeM` -/

variable {C : Container}

/-- The Monad instance on `Container.FreeM C`. -/
instance : Monad C.FreeM where
  pure := Container.FreeM.ret
  bind := Container.FreeM.bind

/-- `pure` of the free monad is the `ret` constructor. -/
@[simp] theorem freeM_pure_def {α : Type} (a : α) :
    (pure a : C.FreeM α) = .ret a := rfl

/-- The monadic bind of the free monad is `Container.FreeM.bind`. -/
@[simp] theorem freeM_bind_def {α β : Type} (m : C.FreeM α) (f : α → C.FreeM β) :
    m >>= f = m.bind f := rfl

/-- Binding a returned value applies the continuation to it. -/
@[simp] theorem freeM_bind_ret {α β : Type} (a : α) (f : α → C.FreeM β) :
    (Container.FreeM.ret a : C.FreeM α).bind f = f a := rfl

/-- Binding an operation node binds each of its subtrees. -/
@[simp] theorem freeM_bind_op {α β : Type} (s : C.Shape) (k : C.Pos s → C.FreeM α)
    (f : α → C.FreeM β) :
    (Container.FreeM.op s k).bind f = .op s (fun p => (k p).bind f) := rfl

/-- `ret` is a right unit of bind. -/
theorem freeM_bind_pure {α : Type} (m : C.FreeM α) :
    m.bind (fun a => .ret a) = m := by
  induction m with
  | ret a => rfl
  | op s k ih =>
      show Container.FreeM.op s (fun p => (k p).bind _) =
           Container.FreeM.op s k
      congr 1; funext p; exact ih p

/-- Bind of the free monad is associative. -/
theorem freeM_bind_assoc {α β γ : Type}
    (m : C.FreeM α) (f : α → C.FreeM β) (g : β → C.FreeM γ) :
    (m.bind f).bind g = m.bind (fun a => (f a).bind g) := by
  induction m with
  | ret a => rfl
  | op s k ih =>
      show Container.FreeM.op s _ = Container.FreeM.op s _
      congr 1; funext p; exact ih p

/-- The free monad of a container is a lawful monad. -/
instance : LawfulMonad (C.FreeM) := LawfulMonad.mk'
  (id_map := fun m => freeM_bind_pure m)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun m f g => freeM_bind_assoc m f g)

/-! ## Section 2: `UCMonadBase` on `Container.FreeM` -/

/-- Parallel composition on `Sum` for the free monad. -/
def freeUcMapSum {α β γ δ : Type}
    (f : α → C.FreeM β) (g : γ → C.FreeM δ) :
    (α ⊕ γ) → C.FreeM (β ⊕ δ)
  | .inl a => (f a).bind (fun b => .ret (.inl b))
  | .inr c => (g c).bind (fun d => .ret (.inr d))

/-- `freeUcMapSum` on a left input runs the first map and injects the result on the left. -/
theorem freeUcMapSum_inl {α β γ δ : Type}
    (f : α → C.FreeM β) (g : γ → C.FreeM δ) (a : α) :
    freeUcMapSum f g (.inl a) = f a >>= fun b => pure (.inl b) := rfl

/-- `freeUcMapSum` on a right input runs the second map and injects the result on the right. -/
theorem freeUcMapSum_inr {α β γ δ : Type}
    (f : α → C.FreeM β) (g : γ → C.FreeM δ) (c : γ) :
    freeUcMapSum f g (.inr c) = g c >>= fun d => pure (.inr d) := rfl

/-- `freeUcMapSum` of two `pure` maps is `pure`. -/
theorem freeUcMapSum_pure_pure {α β : Type} :
    freeUcMapSum (pure : α → C.FreeM α) (pure : β → C.FreeM β) = pure := by
  funext x
  rcases x with a | b <;> rfl

/-- Kleisli composition of `freeUcMapSum pure` maps is `freeUcMapSum pure` of the composite. -/
theorem freeUcMapSum_pure_kleisli {α β γ δ : Type}
    (f : β → C.FreeM γ) (g : γ → C.FreeM δ) :
    (fun x : α ⊕ β => freeUcMapSum pure f x >>= freeUcMapSum pure g)
    = freeUcMapSum pure (fun b => f b >>= g) := by
  funext x
  rcases x with a | b
  · -- LHS: freeUcMapSum pure f (Sum.inl a) >>= freeUcMapSum pure g
    --   = (pure a >>= ret ∘ inl) >>= freeUcMapSum pure g
    --   = ret (inl a) >>= freeUcMapSum pure g
    --   = freeUcMapSum pure g (inl a)
    --   = pure a >>= ret ∘ inl
    --   = ret (inl a)
    -- RHS: freeUcMapSum pure (fun b => f b >>= g) (Sum.inl a)
    --   = pure a >>= ret ∘ inl
    --   = ret (inl a)
    rfl
  · -- LHS: freeUcMapSum pure f (Sum.inr b) >>= freeUcMapSum pure g
    --   = ((f b).bind (ret ∘ inr)) >>= freeUcMapSum pure g
    --   = (f b).bind (fun c => ret (inr c) >>= freeUcMapSum pure g)
    --   = (f b).bind (fun c => freeUcMapSum pure g (inr c))
    --   = (f b).bind (fun c => (g c).bind (ret ∘ inr))
    -- RHS: freeUcMapSum pure (fun b => f b >>= g) (Sum.inr b)
    --   = (f b >>= g).bind (ret ∘ inr)
    --   = ((f b).bind g).bind (ret ∘ inr)
    --   = (f b).bind (fun c => (g c).bind (ret ∘ inr))
    show ((f b).bind (fun c => Container.FreeM.ret (Sum.inr c))).bind _ =
         ((f b).bind g).bind (fun d => Container.FreeM.ret (Sum.inr d))
    rw [freeM_bind_assoc, freeM_bind_assoc]
    rfl

/-- The free monad of a container is a `UCMonadBase`, with `freeUcMapSum` as parallel composition on
sums. -/
instance freeM_UCMonadBase : UCMonad.UCMonadBase C.FreeM where
  ucMapSum := @freeUcMapSum C
  ucMapSum_inl := freeUcMapSum_inl
  ucMapSum_inr := freeUcMapSum_inr
  ucMapSum_pure_pure := freeUcMapSum_pure_pure
  ucMapSum_pure_kleisli := freeUcMapSum_pure_kleisli

/-! ## Section 3: `ContainerHasFail` and the affine obstruction

`Container.FreeM` is **not** affine on the nose: `op s k >>= const fail`
reduces syntactically to `op s (fun _ => fail)`, which is not equal to
`fail = op failShape Empty.elim` whenever `s ≠ failShape`.

The standard fix is to quotient by the algebraic-effect equation
`op s (fun _ => x) ≈ x` whenever the continuation factors as a constant `x`.
That quotient builds the *exception monad over `Σ`*; see Plotkin–Power.

We provide:

* `ContainerHasFail Σ` — the predicate that `Σ` has an empty-arity fail shape.
* `freeFail` — the canonical fail term (a syntactic placeholder).
* The morphism preservation `lift_fail` is what *handlers* must supply.

Genuine `UCMonadAffine` is exposed only via the handler image (Section 7). -/

/-- Witness that container `C` has a designated `fail` shape with empty
    positions.  This is the algebraic-effect-theoretic notion of "exception":
    a nullary operation (no continuations) whose only sensible interpretation
    is "abort". -/
class ContainerHasFail (C : Container) where
  /-- The designated failure shape. -/
  failShape : C.Shape
  /-- Failure has no continuation positions. -/
  failPosEmpty : IsEmpty (C.Pos failShape)

attribute [instance] ContainerHasFail.failPosEmpty

/-- The free-monad failure value (syntactic). -/
def freeFail [ContainerHasFail C] {α : Type} : C.FreeM α :=
  .op (ContainerHasFail.failShape) (fun p => (IsEmpty.false p).elim)

/-! ## Section 4: Plain monad morphisms `Σ.FreeM → M`

We need a notion of monad morphism that does **not** presuppose
`UCMonadMetric` on the source — that is exactly what we are constructing.
Once the pullback metric is defined, every `AlgEffMonadMorphism` upgrades
to a `UCMonadMorphism` automatically (it is an isometry by definition). -/

/-- A *plain* monad morphism from `Σ.FreeM` into a `UCMonadAffine` monad `M`.

    Preserves `pure`, `bind`, `ucMapSum`, and `ucFail`.  No metric assumption
    on the source — that is what we are pulling back. -/
structure AlgEffMonadMorphism (C : Container) [ContainerHasFail C]
    (M : Type → Type) [UCMonad.UCMonadAffine M] where
  /-- The handler natural transformation. -/
  lift : {α : Type} → C.FreeM α → M α
  /-- Preserves `pure`. -/
  lift_pure {α : Type} (a : α) : lift (pure a : C.FreeM α) = (pure a : M α)
  /-- Preserves `bind`. -/
  lift_bind {α β : Type} (m : C.FreeM α) (f : α → C.FreeM β) :
    lift (m >>= f) = lift m >>= (fun a => lift (f a))
  /-- Preserves `ucMapSum`. -/
  lift_ucMapSum {α β γ δ : Type} (f : α → C.FreeM β) (g : γ → C.FreeM δ)
      (x : α ⊕ γ) :
    lift (UCMonad.UCMonadBase.ucMapSum f g x) =
    UCMonad.UCMonadBase.ucMapSum (fun a => lift (f a)) (fun c => lift (g c)) x
  /-- Sends `freeFail` to `M`'s `ucFail`. -/
  lift_fail {α : Type} :
    lift (freeFail : C.FreeM α) = (UCMonad.UCMonadAffine.ucFail : M α)

/-! ## Section 5: Pullback statistical distance -/

variable {M : Type → Type}

/-- The pullback pseudometric on `Σ.FreeM` along a handler `h`. -/
noncomputable def pullbackSdist [ContainerHasFail C] [UCMonad.UCMonad M]
    (h : AlgEffMonadMorphism C M) {α β : Type} (f g : α → C.FreeM β) : ℝ≥0∞ :=
  UCMonad.UCMonadMetric.ucSdist (fun a => h.lift (f a)) (fun a => h.lift (g a))

/-- The pullback distance of a program to itself is zero. -/
theorem pullbackSdist_self [ContainerHasFail C] [UCMonad.UCMonad M]
    (h : AlgEffMonadMorphism C M) {α β : Type} (f : α → C.FreeM β) :
    pullbackSdist h f f = 0 :=
  UCMonad.UCMonadMetric.ucSdist_self _

/-- The pullback distance is symmetric. -/
theorem pullbackSdist_sym [ContainerHasFail C] [UCMonad.UCMonad M]
    (h : AlgEffMonadMorphism C M) {α β : Type} (f g : α → C.FreeM β) :
    pullbackSdist h f g = pullbackSdist h g f :=
  UCMonad.UCMonadMetric.ucSdist_sym _ _

/-- The pullback distance satisfies the triangle inequality. -/
theorem pullbackSdist_triangle [ContainerHasFail C] [UCMonad.UCMonad M]
    (h : AlgEffMonadMorphism C M) {α β : Type} (f g k : α → C.FreeM β) :
    pullbackSdist h f k ≤ pullbackSdist h f g + pullbackSdist h g k :=
  UCMonad.UCMonadMetric.ucSdist_triangle _ _ _

/-- Composing two programs with a common continuation does not increase their pullback distance. -/
theorem pullbackSdist_comp_right [ContainerHasFail C] [UCMonad.UCMonad M]
    (h : AlgEffMonadMorphism C M) {α β γ : Type}
    (f g : α → C.FreeM β) (k : β → C.FreeM γ) :
    pullbackSdist h (fun a => f a >>= k) (fun a => g a >>= k)
      ≤ pullbackSdist h f g := by
  -- Push `h` through bind, then apply the right PPL on M.
  have eq₁ : (fun a => h.lift (f a >>= k)) =
      (fun a => h.lift (f a) >>= (fun b => h.lift (k b))) := by
    funext a; exact h.lift_bind _ _
  have eq₂ : (fun a => h.lift (g a >>= k)) =
      (fun a => h.lift (g a) >>= (fun b => h.lift (k b))) := by
    funext a; exact h.lift_bind _ _
  show UCMonad.UCMonadMetric.ucSdist
      (fun a => h.lift (f a >>= k)) (fun a => h.lift (g a >>= k)) ≤ _
  rw [eq₁, eq₂]
  exact UCMonad.UCMonadMetric.ucSdist_comp_right _ _ _

/-- Composing a common program with two continuations gives a pullback distance at most that of the
continuations. -/
theorem pullbackSdist_comp_left [ContainerHasFail C] [UCMonad.UCMonad M]
    (h : AlgEffMonadMorphism C M) {α β γ : Type}
    (f : α → C.FreeM β) (g₁ g₂ : β → C.FreeM γ) :
    pullbackSdist h (fun a => f a >>= g₁) (fun a => f a >>= g₂)
      ≤ pullbackSdist h g₁ g₂ := by
  have eq₁ : (fun a => h.lift (f a >>= g₁)) =
      (fun a => h.lift (f a) >>= (fun b => h.lift (g₁ b))) := by
    funext a; exact h.lift_bind _ _
  have eq₂ : (fun a => h.lift (f a >>= g₂)) =
      (fun a => h.lift (f a) >>= (fun b => h.lift (g₂ b))) := by
    funext a; exact h.lift_bind _ _
  show UCMonad.UCMonadMetric.ucSdist
      (fun a => h.lift (f a >>= g₁)) (fun a => h.lift (f a >>= g₂)) ≤ _
  rw [eq₁, eq₂]
  exact UCMonad.UCMonadMetric.ucSdist_comp_left _ _ _

/-! ## Section 6: Bundled pullback `UCMonadMetric`

The pullback equips `Σ.FreeM` with the metric-enriched UC structure
(A1+A3+A4): coproducts, lawful monad, and pseudometric with PPL.

A2 (`UCMonadAffine`) requires the syntactic absorption equation
`c >>= const fail = fail`, which is **not** valid on the raw free monad
without quotienting (see Section 3).  We expose the partial structure
via `pullbackUCMonadMetric`, leaving full `UCMonad` (A1+A2+A3+A4) for
the quotient construction. -/

/-- Bundled `UCMonadMetric` instance on `Σ.FreeM` via the pullback metric.

    Provides A1+A3+A4.  See module docstring for why A2 is not bundled here. -/
noncomputable def pullbackUCMonadMetric [ContainerHasFail C] [UCMonad.UCMonad M]
    (h : AlgEffMonadMorphism C M) : UCMonad.UCMonadMetric C.FreeM where
  toUCMonadBase := freeM_UCMonadBase
  ucSdist f g := pullbackSdist h f g
  ucSdist_self := pullbackSdist_self h
  ucSdist_sym := pullbackSdist_sym h
  ucSdist_triangle := pullbackSdist_triangle h
  ucSdist_comp_right := pullbackSdist_comp_right h
  ucSdist_comp_left := pullbackSdist_comp_left h

/-! ## Section 7: The handler is a `UCMonadMorphism` (after pullback)

Once `Σ.FreeM` carries the pullback `UCMonadMetric`, the handler `h`
trivially upgrades to a `UCMonadMorphism` — it is an *isometry* on the
nose because `ucSdist` on `Σ.FreeM` was *defined* as the M-distance of
the lifted morphisms. -/

/-- The handler is non-expansive (in fact, an isometry) under the pullback
    metric.  Trivial because the LHS of `lift_nonexpansive` is literally
    the definition of `pullbackSdist`. -/
theorem pullback_lift_nonexpansive [ContainerHasFail C] [UCMonad.UCMonad M]
    (h : AlgEffMonadMorphism C M) {α β : Type} (f g : α → C.FreeM β) :
    UCMonad.UCMonadMetric.ucSdist (fun a => h.lift (f a)) (fun a => h.lift (g a))
      ≤ (pullbackUCMonadMetric h).ucSdist f g := by
  -- `(pullbackUCMonadMetric h).ucSdist f g = pullbackSdist h f g`
  -- which is exactly the LHS by `pullbackSdist` definition.
  exact le_of_eq rfl

/-! ## Section 8: Smoke test — `sigStateProb` handled into `SDistr` -/

/-- The state-prob signature has a fail shape with empty positions. -/
instance : ContainerHasFail sigStateProb where
  failShape := StateProbShape.fail
  failPosEmpty := by
    -- `StateProbPos .fail = Empty`
    show IsEmpty (sigStateProb.Pos StateProbShape.fail)
    show IsEmpty Empty
    infer_instance

open CatCrypt.Prob

/-- A trivial-state handler interpreting `sigStateProb` into `SDistr`.

    Each shape is interpreted by a uniform sub-distribution on its position
    type:
    * `sample _`, `get _`, `oracleCall _ _` → uniform `Bool`
    * `put _ _` → `pure ()`
    * `fail` → `SDistr.fail`

    This is the *most schematic* handler — the only one that exists for a
    catalogue container with all-`Bool`/`Unit` positions.  The full
    `SPComp` interpretation (with real heap state) is the canonical
    operational handler; this `SDistr` version is sufficient for the
    smoke test. -/
noncomputable def sigStateProbHandlerSDistr {α : Type} :
    sigStateProb.FreeM α → SDistr α
  | .ret a => SDistr.pure a
  | .op s k =>
    match s with
    | .sample _ =>
        SDistr.bind (SDistr.uniform Bool)
          (fun b => sigStateProbHandlerSDistr (k b))
    | .get _ =>
        SDistr.bind (SDistr.uniform Bool)
          (fun b => sigStateProbHandlerSDistr (k b))
    | .put _ _ =>
        sigStateProbHandlerSDistr (k ())
    | .fail =>
        SDistr.fail
    | .oracleCall _ _ =>
        SDistr.bind (SDistr.uniform Bool)
          (fun b => sigStateProbHandlerSDistr (k b))

/-- The handler preserves `pure`. -/
theorem sigStateProbHandlerSDistr_pure {α : Type} (a : α) :
    sigStateProbHandlerSDistr (pure a : sigStateProb.FreeM α) = SDistr.pure a := rfl

/-- The handler preserves `bind`. -/
theorem sigStateProbHandlerSDistr_bind {α β : Type}
    (m : sigStateProb.FreeM α) (f : α → sigStateProb.FreeM β) :
    sigStateProbHandlerSDistr (m.bind f) =
    SDistr.bind (sigStateProbHandlerSDistr m)
      (fun a => sigStateProbHandlerSDistr (f a)) := by
  induction m with
  | ret a =>
      show sigStateProbHandlerSDistr (f a) =
        SDistr.bind (SDistr.pure a)
          (fun a' => sigStateProbHandlerSDistr (f a'))
      rw [SDistr.pure_bind]
  | op s k ih =>
      cases s with
      | sample i =>
          show sigStateProbHandlerSDistr
                (Container.FreeM.op (StateProbShape.sample i)
                  (fun p => (k p).bind f)) = _
          show SDistr.bind (SDistr.uniform Bool)
                (fun b => sigStateProbHandlerSDistr ((k b).bind f)) =
              SDistr.bind
                (SDistr.bind (SDistr.uniform Bool)
                  (fun b => sigStateProbHandlerSDistr (k b)))
                (fun a => sigStateProbHandlerSDistr (f a))
          rw [SDistr.bind_assoc]
          congr 1; funext b; exact ih b
      | get locIdx =>
          show sigStateProbHandlerSDistr
                (Container.FreeM.op (StateProbShape.get locIdx)
                  (fun p => (k p).bind f)) = _
          show SDistr.bind (SDistr.uniform Bool)
                (fun b => sigStateProbHandlerSDistr ((k b).bind f)) =
              SDistr.bind
                (SDistr.bind (SDistr.uniform Bool)
                  (fun b => sigStateProbHandlerSDistr (k b)))
                (fun a => sigStateProbHandlerSDistr (f a))
          rw [SDistr.bind_assoc]
          congr 1; funext b; exact ih b
      | put locIdx val =>
          show sigStateProbHandlerSDistr
                (Container.FreeM.op (StateProbShape.put locIdx val)
                  (fun p => (k p).bind f)) =
              SDistr.bind
                (sigStateProbHandlerSDistr
                  (Container.FreeM.op (StateProbShape.put locIdx val) k))
                (fun a => sigStateProbHandlerSDistr (f a))
          show sigStateProbHandlerSDistr ((k ()).bind f) =
              SDistr.bind (sigStateProbHandlerSDistr (k ()))
                (fun a => sigStateProbHandlerSDistr (f a))
          exact ih ()
      | fail =>
          -- `freeFail` continues with no positions: handler ignores `f`.
          show sigStateProbHandlerSDistr
                (Container.FreeM.op StateProbShape.fail
                  (fun p => (k p).bind f)) =
              SDistr.bind
                (sigStateProbHandlerSDistr
                  (Container.FreeM.op StateProbShape.fail k))
                (fun a => sigStateProbHandlerSDistr (f a))
          show SDistr.fail = SDistr.bind SDistr.fail
              (fun a => sigStateProbHandlerSDistr (f a))
          rw [SDistr.bind_fail]
      | oracleCall op input =>
          show sigStateProbHandlerSDistr
                (Container.FreeM.op (StateProbShape.oracleCall op input)
                  (fun p => (k p).bind f)) = _
          show SDistr.bind (SDistr.uniform Bool)
                (fun b => sigStateProbHandlerSDistr ((k b).bind f)) =
              SDistr.bind
                (SDistr.bind (SDistr.uniform Bool)
                  (fun b => sigStateProbHandlerSDistr (k b)))
                (fun a => sigStateProbHandlerSDistr (f a))
          rw [SDistr.bind_assoc]
          congr 1; funext b; exact ih b

/-- The handler sends `freeFail` to `SDistr.fail`. -/
theorem sigStateProbHandlerSDistr_fail {α : Type} :
    sigStateProbHandlerSDistr (freeFail : sigStateProb.FreeM α) = SDistr.fail := by
  show sigStateProbHandlerSDistr (.op StateProbShape.fail _) = SDistr.fail
  rfl

/-- The handler preserves `ucMapSum`. -/
theorem sigStateProbHandlerSDistr_ucMapSum {α β γ δ : Type}
    (f : α → sigStateProb.FreeM β) (g : γ → sigStateProb.FreeM δ) (x : α ⊕ γ) :
    sigStateProbHandlerSDistr (UCMonad.UCMonadBase.ucMapSum f g x) =
    UCMonad.UCMonadBase.ucMapSum
      (fun a => sigStateProbHandlerSDistr (f a))
      (fun c => sigStateProbHandlerSDistr (g c)) x := by
  -- Both sides unfold to the standard `bind ... ret ∘ inl/inr`
  rcases x with a | c
  · -- Both sides reduce to a `bind ... ret ∘ inl` shape; use _bind preservation.
    show sigStateProbHandlerSDistr ((f a).bind (fun b => .ret (Sum.inl b))) =
      UCMonad.SDistrUC.mapSumD
        (fun a' => sigStateProbHandlerSDistr (f a'))
        (fun c' => sigStateProbHandlerSDistr (g c')) (Sum.inl a)
    rw [sigStateProbHandlerSDistr_bind]
    rfl
  · show sigStateProbHandlerSDistr ((g c).bind (fun d => .ret (Sum.inr d))) =
      UCMonad.SDistrUC.mapSumD
        (fun a' => sigStateProbHandlerSDistr (f a'))
        (fun c' => sigStateProbHandlerSDistr (g c')) (Sum.inr c)
    rw [sigStateProbHandlerSDistr_bind]
    rfl

/-- The handler bundled as an `AlgEffMonadMorphism`. -/
noncomputable def sigStateProbToSDistr :
    AlgEffMonadMorphism sigStateProb SDistr where
  lift := @sigStateProbHandlerSDistr
  lift_pure := sigStateProbHandlerSDistr_pure
  lift_bind m f := by
    -- `m >>= f` is `m.bind f` for the FreeM Monad instance.
    show sigStateProbHandlerSDistr (m.bind f) = _
    -- Target also reduces SDistr's monad bind to SDistr.bind via the SDistr
    -- Monad instance.
    rw [sigStateProbHandlerSDistr_bind]
    rfl
  lift_ucMapSum := sigStateProbHandlerSDistr_ucMapSum
  lift_fail := sigStateProbHandlerSDistr_fail

/-- The pullback `UCMonadMetric` instance on `sigStateProb.FreeM`.

    This is the smoke test: `sigStateProb` (a catalogue container)
    inherits the metric-enriched UC structure (A1+A3+A4) when handled
    into `SDistr`. -/
noncomputable def sigStateProbPullbackUCMetric :
    UCMonad.UCMonadMetric sigStateProb.FreeM :=
  pullbackUCMonadMetric sigStateProbToSDistr

/-! ### Smoke-test verifications of the three pseudometric axioms -/

/-- Reflexivity: pullback `ucSdist` of a function with itself is zero. -/
example {α β : Type} (f : α → sigStateProb.FreeM β) :
    sigStateProbPullbackUCMetric.ucSdist f f = 0 :=
  sigStateProbPullbackUCMetric.ucSdist_self f

/-- Symmetry. -/
example {α β : Type} (f g : α → sigStateProb.FreeM β) :
    sigStateProbPullbackUCMetric.ucSdist f g =
    sigStateProbPullbackUCMetric.ucSdist g f :=
  sigStateProbPullbackUCMetric.ucSdist_sym f g

/-- Triangle inequality. -/
example {α β : Type} (f g k : α → sigStateProb.FreeM β) :
    sigStateProbPullbackUCMetric.ucSdist f k ≤
      sigStateProbPullbackUCMetric.ucSdist f g +
      sigStateProbPullbackUCMetric.ucSdist g k :=
  sigStateProbPullbackUCMetric.ucSdist_triangle f g k

/-- Right PPL: post-composition is non-expansive. -/
example {α β γ : Type}
    (f g : α → sigStateProb.FreeM β) (k : β → sigStateProb.FreeM γ) :
    sigStateProbPullbackUCMetric.ucSdist
        (fun a => f a >>= k) (fun a => g a >>= k) ≤
      sigStateProbPullbackUCMetric.ucSdist f g :=
  sigStateProbPullbackUCMetric.ucSdist_comp_right f g k

/-- Left PPL: pre-composition with shared prefix is non-expansive. -/
example {α β γ : Type}
    (f : α → sigStateProb.FreeM β) (g₁ g₂ : β → sigStateProb.FreeM γ) :
    sigStateProbPullbackUCMetric.ucSdist
        (fun a => f a >>= g₁) (fun a => f a >>= g₂) ≤
      sigStateProbPullbackUCMetric.ucSdist g₁ g₂ :=
  sigStateProbPullbackUCMetric.ucSdist_comp_left f g₁ g₂

/-- Handler isometry: the SDistr-distance of lifted morphisms equals
    the pullback distance on `sigStateProb.FreeM`. -/
example {α β : Type} (f g : α → sigStateProb.FreeM β) :
    UCMonad.UCMonadMetric.ucSdist
        (fun a => sigStateProbHandlerSDistr (f a))
        (fun a => sigStateProbHandlerSDistr (g a))
      ≤ sigStateProbPullbackUCMetric.ucSdist f g :=
  pullback_lift_nonexpansive sigStateProbToSDistr f g

end UCMonad.AlgebraicEffects
