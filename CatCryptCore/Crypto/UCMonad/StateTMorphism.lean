/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCMonad.StateTInstance
public import CatCryptCore.Crypto.UCMonad.SPCompInstance
public import CatCryptCore.Crypto.ProtBicatMorphism

/-!
# `StateT.lift : T → StateT S T` as a `UCMonadMorphism`

## Overview

Packages the canonical lift `StateT.lift : T α → StateT S T α`
(`fun ma s => ma >>= fun a => pure (a, s)`) as a `UCMonadMorphism`.
This is the morphism-level statement of the **JUC (joint UC)** lift: a
single-monad UC bound transports
into a stateful (multi-session) UC bound via a strict monad morphism.

`StateTInstance.lean` already registers `UCMonadBase (StateT S T)` and
`UCMonadMetric (StateT S T)` for any `UCMonadMetric T`, with the
**compound-input** pseudometric

  `sdistStateT(f, g) = T.ucSdist(uncurry f, uncurry g)`.

We prove `lift_pure`, `lift_bind`, and `lift_ucMapSum` of `StateT.lift`
abstractly (Sections 1–3) — these only use `Monad`/`LawfulMonad` and the
`ucMapSum` axioms.

Non-expansiveness of `StateT.lift` against the canonical compound-input
pseudometric requires an extra structural property of `T`'s metric: it
must respect the **monad strength**
`σ : T β × S → T (β × S), σ(t, s) = t >>= fun b => pure (b, s)`
in the sense that for any `f, g : α → T β`,

  `T.ucSdist (fun (a,s) => f a >>= fun b => pure (b,s))
             (fun (a,s) => g a >>= fun b => pure (b,s))
   ≤ T.ucSdist f g`.

This is *not* derivable from the abstract `UCMonadMetric` axioms alone
because the continuation `fun b => pure (b, s)` is parameterised by the
input component `s`, so neither right- nor left-PPL applies directly.
We introduce a tiny mixin typeclass `UCMonadStateNE T` carrying
exactly this property and prove the morphism conditional on it.

For all concrete monads of interest in the codebase
(`SPComp`, `SDistr`, `ITreeN n E`, `StatefulITreeN`) the property holds
via the explicit `iSup`-over-inputs definition of `sdist` (a distinguisher
at compound input `(b, s)` factors into a per-`s` distinguisher for `f`
vs `g` after the `pure (b, s)` post-step).  We provide
`UCMonadStateNE SPComp` as a witness and a smoke test that runs the
morphism through `ProtBicatMorphism.lean`'s 2-functor lift theorems.

## Main definitions

* `UCMonadStateNE T` — mixin: `T`'s metric is non-expansive under
  `StateT`-style strength
* `stateTLift S T : UCMonadMorphism T (StateT S T)` — the canonical
  morphism, requires `[UCMonadMetric T] [UCMonadStateNE T]`

## Main results

* `stateTLift_pure`, `stateTLift_bind`, `stateTLift_ucMapSum` —
  abstract proofs of strict structure preservation (no `UCMonadStateNE`
  needed)
* `stateTLift_nonexpansive` — non-expansiveness via `UCMonadStateNE`
* `instUCMonadStateNESPComp` — concrete witness for `T = SPComp`
* `stateTLift_SPComp` — packaged morphism `SPComp → StateT S SPComp`

## Smoke tests (Section 6)

The bottom of the file exercises the morphism through
`ProtBicatMorphism.lean`'s 2-functor lifting machinery
(`liftM_hid_prot`, `liftM_hcomp_prot`, `liftM_protMor_id`,
`approxFact_liftM'`).
-/

@[expose] public section

open scoped ENNReal
open CatCrypt.Core CatCrypt.Crypto

namespace UCMonad

variable {S : Type} {T : Type → Type}

/-! ## Section 1: Pure preservation -/

/-- `StateT.lift` preserves `pure` strictly. -/
theorem stateTLift_pure [Monad T] [LawfulMonad T] {α : Type} (a : α) :
    (StateT.lift (pure a : T α) : StateT S T α) = pure a := by
  funext s
  show (pure a >>= fun x => (pure (x, s) : T (α × S))) = pure (a, s)
  rw [pure_bind]

/-! ## Section 2: Bind preservation -/

/-- `StateT.lift` preserves `bind` strictly. -/
theorem stateTLift_bind [Monad T] [LawfulMonad T] {α β : Type}
    (m : T α) (f : α → T β) :
    (StateT.lift (m >>= f) : StateT S T β) =
      (StateT.lift m : StateT S T α) >>= fun a => StateT.lift (f a) := by
  funext s
  simp [StateT.lift, bind, StateT.bind]

/-! ## Section 3: ucMapSum preservation -/

/-- `StateT.lift` preserves `ucMapSum` strictly. -/
theorem stateTLift_ucMapSum [UCMonadBase T] {α β γ δ : Type}
    (f : α → T β) (g : γ → T δ) (x : α ⊕ γ) :
    (StateT.lift (UCMonadBase.ucMapSum f g x) : StateT S T (β ⊕ δ)) =
      UCMonadBase.ucMapSum (T := StateT S T)
        (fun a => (StateT.lift (f a) : StateT S T β))
        (fun c => (StateT.lift (g c) : StateT S T δ)) x := by
  cases x with
  | inl a =>
    -- LHS: lift (f a >>= fun b => pure (.inl b))
    -- RHS via stateT_ucMapSum_inl: lift (f a) >>= fun b => pure (.inl b)
    rw [UCMonadBase.ucMapSum_inl]
    show (StateT.lift (f a >>= fun b => (pure (Sum.inl b) : T (β ⊕ δ)))
            : StateT S T (β ⊕ δ)) = _
    rw [stateTLift_bind]
    -- Goal: lift (f a) >>= fun b => lift (pure (Sum.inl b))
    --       = ucMapSum lift_f lift_g (.inl a)
    show (StateT.lift (f a) : StateT S T β) >>=
        (fun b => (StateT.lift (pure (Sum.inl b) : T (β ⊕ δ))
                    : StateT S T (β ⊕ δ))) = _
    -- RHS via stateT_ucMapSum_inl
    show _ = stateT_ucMapSum (S := S) (T := T)
        (fun a => (StateT.lift (f a) : StateT S T β))
        (fun c => (StateT.lift (g c) : StateT S T δ)) (.inl a)
    rw [stateT_ucMapSum_inl]
    -- Goal: lift (f a) >>= (fun b => lift (pure (Sum.inl b)))
    --     = lift (f a) >>= (fun b => pure (Sum.inl b))
    congr 1
    funext b
    exact stateTLift_pure (Sum.inl b)
  | inr c =>
    rw [UCMonadBase.ucMapSum_inr]
    show (StateT.lift (g c >>= fun d => (pure (Sum.inr d) : T (β ⊕ δ)))
            : StateT S T (β ⊕ δ)) = _
    rw [stateTLift_bind]
    show _ = stateT_ucMapSum (S := S) (T := T)
        (fun a => (StateT.lift (f a) : StateT S T β))
        (fun c => (StateT.lift (g c) : StateT S T δ)) (.inr c)
    rw [stateT_ucMapSum_inr]
    congr 1
    funext d
    exact stateTLift_pure (Sum.inr d)

/-! ## Section 4: Non-expansiveness — abstract mixin

Non-expansiveness of `StateT.lift` against the canonical compound-input
pseudometric `sdistStateT(f, g) = T.ucSdist(uncurry f, uncurry g)` is

  `T.ucSdist (fun (a,s) => f a >>= fun b => pure (b,s))
             (fun (a,s) => g a >>= fun b => pure (b,s))
   ≤ T.ucSdist f g`.

This says the monad strength `σ_T : T β × S → T (β × S)` is non-expansive
in its first argument.  It is *not* derivable from the abstract
`UCMonadMetric` axioms alone (neither `comp_right` nor `comp_left` apply
directly because the continuation `fun b => pure (b, s)` is parameterised
by the input component `s`).  We introduce it as a mixin. -/

/-- Mixin: `T`'s pseudometric is non-expansive under the StateT-style
    strength `σ(c, s) = c >>= fun b => pure (b, s)`. -/
class UCMonadStateNE (T : Type → Type) [UCMonadMetric T] : Prop where
  /-- Strength non-expansiveness for any state type `S`. -/
  ucSdist_strength_le {S : Type} {α β : Type} (f g : α → T β) :
    UCMonadMetric.ucSdist (T := T)
      (fun (p : α × S) => f p.1 >>= fun b => (pure (b, p.2) : T (β × S)))
      (fun (p : α × S) => g p.1 >>= fun b => (pure (b, p.2) : T (β × S)))
    ≤ UCMonadMetric.ucSdist f g

/-! ## Section 5: Non-expansiveness for the lift -/

/-- `StateT.lift` is non-expansive against the canonical `sdistStateT`,
    given `UCMonadStateNE T`. -/
theorem stateTLift_nonexpansive [UCMonadMetric T] [UCMonadStateNE T]
    {α β : Type} (f g : α → T β) :
    UCMonadMetric.ucSdist (T := StateT S T)
      (fun a => (StateT.lift (f a) : StateT S T β))
      (fun a => (StateT.lift (g a) : StateT S T β))
    ≤ UCMonadMetric.ucSdist f g := by
  -- Unfold sdistStateT to T's metric on uncurried lifts.
  show sdistStateT (S := S) (T := T)
      (fun a => (StateT.lift (f a) : StateT S T β))
      (fun a => (StateT.lift (g a) : StateT S T β))
    ≤ UCMonadMetric.ucSdist f g
  unfold sdistStateT
  -- Goal: T.ucSdist (fun p => StateT.lift (f p.1) p.2) (fun p => StateT.lift (g p.1) p.2)
  --       ≤ T.ucSdist f g
  -- StateT.lift c s = c >>= fun b => pure (b, s); apply UCMonadStateNE.
  show UCMonadMetric.ucSdist (T := T)
      (fun (p : α × S) => (StateT.lift (f p.1) : StateT S T β) p.2)
      (fun (p : α × S) => (StateT.lift (g p.1) : StateT S T β) p.2)
    ≤ UCMonadMetric.ucSdist f g
  have hfRw : (fun (p : α × S) => (StateT.lift (f p.1) : StateT S T β) p.2) =
      (fun (p : α × S) => f p.1 >>= fun b => (pure (b, p.2) : T (β × S))) := by
    funext p; rfl
  have hgRw : (fun (p : α × S) => (StateT.lift (g p.1) : StateT S T β) p.2) =
      (fun (p : α × S) => g p.1 >>= fun b => (pure (b, p.2) : T (β × S))) := by
    funext p; rfl
  rw [hfRw, hgRw]
  exact UCMonadStateNE.ucSdist_strength_le f g

/-! ## Section 6: Packaging as `UCMonadMorphism` -/

/-- The canonical strict `UCMonadMorphism T (StateT S T)`.

    Combines `stateTLift_pure`, `stateTLift_bind`, `stateTLift_ucMapSum`,
    and `stateTLift_nonexpansive` into the four-field structure that
    `ProtBicatMorphism.lean` consumes for its 2-functor lift theorems. -/
noncomputable def stateTLift (S : Type) (T : Type → Type)
    [UCMonadMetric T] [UCMonadStateNE T] :
    UCMonadMorphism T (StateT S T) where
  lift {α} := (StateT.lift : T α → StateT S T α)
  lift_pure := stateTLift_pure
  lift_bind := stateTLift_bind
  lift_ucMapSum := stateTLift_ucMapSum
  lift_nonexpansive := stateTLift_nonexpansive

/-! ## Section 7: Abstract reindex helper

A useful consequence of the existing `UCMonadMetric` axioms: pre-composing
both sides of `ucSdist` with a pure function on the input cannot increase
the distance.  Provable from `pure_bind` + left PPL with `M = pure ∘ p`.
We export this for downstream use (e.g. proving `UCMonadStateNE` for
specific monads). -/

theorem ucSdist_precomp_le [UCMonadMetric T] {α β γ : Type}
    (f g : α → T β) (p : γ → α) :
    UCMonadMetric.ucSdist (fun c => f (p c)) (fun c => g (p c))
    ≤ UCMonadMetric.ucSdist f g := by
  have hf : (fun c => f (p c)) = (fun c => (pure (p c) : T α) >>= f) := by
    funext c; simp
  have hg : (fun c => g (p c)) = (fun c => (pure (p c) : T α) >>= g) := by
    funext c; simp
  rw [hf, hg]
  exact UCMonadMetric.ucSdist_comp_left (fun c => (pure (p c) : T α)) f g

/-! ## Section 8: `UCMonadStateNE` for `SPComp`

For `SPComp`, the property is immediate from the explicit
`iSup`-over-distinguishers/inputs/heaps definition of `sdist`.  Specifically
a distinguisher `D' : (β × S) → SPComp Bool` together with a compound input
`(a, s)` and heap `h₀` gives, after `bind_assoc` + `pure_bind`,

  `Pr[bind(bind(f a)(λb. pure(b, s)), D'), h₀]
     = Pr[bind(f a, λb. D'(b, s)), h₀]`

so the per-state distinguisher `λb. D'(b, s)` witnesses the bound. -/

instance instUCMonadStateNESPComp : UCMonadStateNE SPComp where
  ucSdist_strength_le {S α β} f g := by
    -- ucSdist on SPComp is the concrete `sdist` of `Crypto/SDist.lean`.
    show sdist
        (fun (p : α × S) => f p.1 >>= fun b => (pure (b, p.2) : SPComp (β × S)))
        (fun (p : α × S) => g p.1 >>= fun b => (pure (b, p.2) : SPComp (β × S)))
      ≤ sdist f g
    -- Direct iSup proof.
    apply iSup_le; intro D'
    apply iSup_le; intro ⟨a, s⟩
    apply iSup_le; intro h₀
    -- bind(bind(f a)(λb. pure(b,s)), D') = bind(f a, λb. D'(b, s)).
    have hf_eq :
        SPComp.bind (SPComp.bind (f a) (fun b => SPComp.pure (b, s))) D' =
        SPComp.bind (f a) (fun b => D' (b, s)) := by
      simp [SPComp.bind_assoc, SPComp.pure_bind]
    have hg_eq :
        SPComp.bind (SPComp.bind (g a) (fun b => SPComp.pure (b, s))) D' =
        SPComp.bind (g a) (fun b => D' (b, s)) := by
      simp [SPComp.bind_assoc, SPComp.pure_bind]
    show absDiff
        (prTrue (SPComp.bind (SPComp.bind (f a)
            (fun b => (SPComp.pure (b, s) : SPComp (β × S)))) D') h₀)
        (prTrue (SPComp.bind (SPComp.bind (g a)
            (fun b => (SPComp.pure (b, s) : SPComp (β × S)))) D') h₀) ≤ sdist f g
    rw [hf_eq, hg_eq]
    -- Now D_s := λb. D'(b, s) is a per-input distinguisher for f vs g.
    exact le_iSup₂_of_le (fun b => D' (b, s)) a (le_iSup_of_le h₀ le_rfl)

/-- Packaged `UCMonadMorphism SPComp (StateT S SPComp)`. -/
noncomputable def stateTLift_SPComp (S : Type) :
    UCMonadMorphism SPComp (StateT S SPComp) :=
  stateTLift S SPComp

/-! ## Section 9: Smoke tests through `ProtBicatMorphism`

These instantiate the existing `ProtBicatMorphism.lean` lemmas at
`η := stateTLift_SPComp S`, demonstrating that the morphism plumbs
through the bicategorical 2-functor machinery. -/

/-- Smoke test: lifted protocol identity equals the protocol identity
in `StateT S SPComp`. -/
example (S : Type) (a : Type) (x : a) :
    ((ProtObj.hid (T := SPComp) a).liftM (stateTLift_SPComp S)).prot x =
      (ProtObj.hid (T := StateT S SPComp) a).prot x :=
  liftM_hid_prot (stateTLift_SPComp S) a x

/-- Smoke test: lifting along `stateTLift_SPComp S` strictly preserves
horizontal composition of protocol objects. -/
example (S : Type) {a b c : Type}
    (P : ProtObj SPComp a b) (Q : ProtObj SPComp b c) (x : a) :
    ((P.hcomp Q).liftM (stateTLift_SPComp S)).prot x =
      ((P.liftM (stateTLift_SPComp S)).hcomp
        (Q.liftM (stateTLift_SPComp S))).prot x :=
  liftM_hcomp_prot (stateTLift_SPComp S) P Q x

/-- Smoke test: 2-cell functoriality at the identity. -/
example (S : Type) {a b : Type} (P : ProtObj SPComp a b) :
    (protMor_id P).liftM (stateTLift_SPComp S) =
      protMor_id (P.liftM (stateTLift_SPComp S)) :=
  liftM_protMor_id (stateTLift_SPComp S) P

/-- Smoke test: approximate-factorisation bounds transfer along the lift. -/
example (S : Type) {a b : Type} {ε : ℝ≥0∞}
    {P Q : ProtObj SPComp a b}
    (h : approxFact ε P Q) :
    approxFact ε (P.liftM (stateTLift_SPComp S))
                  (Q.liftM (stateTLift_SPComp S)) :=
  approxFact_liftM (stateTLift_SPComp S) h

end UCMonad
