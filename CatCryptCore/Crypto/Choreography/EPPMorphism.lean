/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

import all Init.Data.Repr
public import CatCryptCore.Crypto.Choreography.ContainerChor
public import CatCryptCore.Crypto.Choreography.EPPCorrectness
public import CatCryptCore.Crypto.UCMonad.AlgebraicEffectsToUCMonad
public import CatCryptCore.Crypto.UCMonad.SPCompInstance
public import CatCryptCore.Crypto.ProtBicatMorphism

/-!
# Choreography → SPComp as a `UCMonadMorphism` (D1 of the eprint)

Packages the canonical broadcast-choreography handler — the fold of a
`Container.FreeM (broadcastContainer cfg)` term into the per-party
`SPComp` semantics — as a `UCMonadMorphism`.  Because the broadcast
container exposes the same value to every party, the per-party EPP
collapses to the centralised `denote`/`project` (cf.
`Choreography/EPP.lean::project_eq_denote`); we use this canonical
representative as the lift.

The construction is the **pullback** of `SPComp`'s `UCMonadMetric` along
the handler `bcastDenote`: `ucSdist f g` on the free-monad side is
*defined* as the SPComp distance of the lifted morphisms.  This makes
non-expansiveness `le_refl` and removes any obstruction.  The four
strictness laws (`pure`, `bind`, `ucMapSum`) are direct inductions on
`Container.FreeM`.

## Main definitions

* `bcastDenote` — the canonical handler
  `Container.FreeM (broadcastContainer cfg) α → SPComp α`.
* `bcastDenoteMorphism cfg` — the packaged
  `UCMonadMorphism (Container.FreeM (broadcastContainer cfg)) SPComp`.

## Main lemmas

* `bcastDenote_pure`, `bcastDenote_bind`, `bcastDenote_ucMapSum` — strictness
  on the three monad operations.
* `bcastDenote_ofFreeM_eq_denote` — agreement with `BroadcastChor.denote`.
* `bcastDenote_toFreeM` — round-trip via `toFreeM`.

## Smoke tests (Section 7)

`example`s instantiating `liftM_hid_prot`, `liftM_hcomp_prot`,
`liftM_protMor_id`, and `approxFact_liftM'` at this morphism, parallel
to the smoke tests in `Crypto/UCMonad/RoundMtoITreeNMorphism.lean` —
demonstrating that the morphism plumbs through the
`ProtBicatMorphism.lean` 2-functor machinery.

## References

The eprint catalogues this construction as **D1** in the diagram of
canonical UC-monad morphisms.  The free-monad / container view of
choreographies is from Acay, Gancher, Recto, Myers (CSF 2024); the
pullback principle for UC-monads is from
`Crypto/UCMonad/AlgebraicEffectsToUCMonad.lean` (Section 5).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.EPPMorphism

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Choreography
open CatCrypt.Crypto.Choreography.ContainerChor
open UCMonad
open scoped ENNReal

variable {cfg : ChoreoConfig}

/-! ## Section 1: The canonical handler `bcastDenote`

Folds a `Container.FreeM (broadcastContainer cfg)` term into `SPComp` by
running each broadcast computation `c : SPComp cfg.Val` and feeding its
result into the continuation. -/

/-- The canonical broadcast-choreography handler.

    Each operation `op ⟨p, c⟩ k` runs the broadcast computation `c` and
    invokes the continuation on the value.  This is the per-party
    interpretation: every party computes the same value (broadcast
    semantics).  Equivalent to `BroadcastChor.denote` after `ofFreeM`. -/
noncomputable def bcastDenote {α : Type} :
    Container.FreeM (broadcastContainer cfg) α → SPComp α
  | .ret a => SPComp.pure a
  | .op ⟨_p, c⟩ k => SPComp.bind c (fun v => bcastDenote (k v))

/-! ## Section 2: Strictness on `pure` -/

theorem bcastDenote_pure {α : Type} (a : α) :
    bcastDenote (pure a : Container.FreeM (broadcastContainer cfg) α) =
      (pure a : SPComp α) := rfl

/-! ## Section 3: Strictness on `bind`

Direct induction on the free-monad term, using SPComp's monad laws. -/

theorem bcastDenote_bind {α β : Type}
    (m : Container.FreeM (broadcastContainer cfg) α)
    (f : α → Container.FreeM (broadcastContainer cfg) β) :
    bcastDenote (m >>= f) = bcastDenote m >>= (fun a => bcastDenote (f a)) := by
  -- `m >>= f` for the FreeM monad reduces to `m.bind f`.
  show bcastDenote (m.bind f) =
    SPComp.bind (bcastDenote m) (fun a => bcastDenote (f a))
  induction m with
  | ret a =>
    show bcastDenote (f a) =
      SPComp.bind (SPComp.pure a) (fun a' => bcastDenote (f a'))
    rw [SPComp.pure_bind]
  | op s k ih =>
    obtain ⟨p, c⟩ := s
    show SPComp.bind c (fun v => bcastDenote ((k v).bind f)) =
      SPComp.bind (SPComp.bind c (fun v => bcastDenote (k v)))
        (fun a => bcastDenote (f a))
    rw [SPComp.bind_assoc]
    congr 1; funext v; exact ih v

/-! ## Section 4: Strictness on `ucMapSum`

Reduces via `bcastDenote_pure` and `bcastDenote_bind` to the SPComp
`mapSum_inl` / `mapSum_inr` laws. -/

theorem bcastDenote_ucMapSum {α β γ δ : Type}
    (f : α → Container.FreeM (broadcastContainer cfg) β)
    (g : γ → Container.FreeM (broadcastContainer cfg) δ) (x : α ⊕ γ) :
    bcastDenote (UCMonadBase.ucMapSum f g x) =
      UCMonadBase.ucMapSum (T := SPComp)
        (fun a => bcastDenote (f a)) (fun c => bcastDenote (g c)) x := by
  -- `UCMonadBase.ucMapSum` for `Container.FreeM` is `freeUcMapSum`,
  -- whose `inl`/`inr` cases are spelled `bind ... pure ∘ inl/inr`.
  cases x with
  | inl a =>
    show bcastDenote
        ((CatCrypt.Crypto.Choreography.ContainerChor.Container.FreeM.bind (f a)
          (fun b => Container.FreeM.ret (Sum.inl b)))) =
      UCMonadBase.ucMapSum (T := SPComp)
        (fun a' => bcastDenote (f a')) (fun c => bcastDenote (g c)) (Sum.inl a)
    -- LHS via `bcastDenote_bind`.
    have h := bcastDenote_bind (f a)
      (fun b => (Container.FreeM.ret (Sum.inl b) :
        Container.FreeM (broadcastContainer cfg) (β ⊕ δ)))
    -- `m >>= f` is `m.bind f` for the FreeM monad.
    show bcastDenote (Container.FreeM.bind (f a) _) = _
    rw [show Container.FreeM.bind (f a)
        (fun b => (Container.FreeM.ret (Sum.inl b) :
          Container.FreeM (broadcastContainer cfg) (β ⊕ δ))) =
      ((f a) >>= fun b => pure (Sum.inl b)) from rfl]
    rw [bcastDenote_bind]
    -- Now goal: SPComp.bind (bcastDenote (f a)) (fun b => SPComp.pure (Sum.inl b))
    --        = UCMonadBase.ucMapSum ... (Sum.inl a)
    rw [UCMonadBase.ucMapSum_inl]
    rfl
  | inr c =>
    show bcastDenote
        ((CatCrypt.Crypto.Choreography.ContainerChor.Container.FreeM.bind (g c)
          (fun d => Container.FreeM.ret (Sum.inr d)))) =
      UCMonadBase.ucMapSum (T := SPComp)
        (fun a => bcastDenote (f a)) (fun c' => bcastDenote (g c')) (Sum.inr c)
    show bcastDenote (Container.FreeM.bind (g c) _) = _
    rw [show Container.FreeM.bind (g c)
        (fun d => (Container.FreeM.ret (Sum.inr d) :
          Container.FreeM (broadcastContainer cfg) (β ⊕ δ))) =
      ((g c) >>= fun d => pure (Sum.inr d)) from rfl]
    rw [bcastDenote_bind]
    rw [UCMonadBase.ucMapSum_inr]
    rfl

/-! ## Section 5: Agreement with `BroadcastChor.denote`

`bcastDenote` is the same fold as `BroadcastChor.denote` once we transport
through `ofFreeM` / `toFreeM`.  This justifies calling it the EPP
representative. -/

/-- The broadcast handler on a free-monad choreography agrees with the denotation of the
corresponding broadcast choreography. -/
theorem bcastDenote_ofFreeM_eq_denote {Out : Type}
    (C : Container.FreeM (broadcastContainer cfg) Out) :
    bcastDenote C = (ofFreeM C).denote := by
  induction C with
  | ret a => rfl
  | op s k ih =>
    obtain ⟨p, c⟩ := s
    show SPComp.bind c (fun v => bcastDenote (k v)) =
      SPComp.bind c (fun v => (ofFreeM (k v)).denote)
    congr 1; funext v; exact ih v

/-- The broadcast handler on `toFreeM C` is the denotation of `C`. -/
theorem bcastDenote_toFreeM {Out : Type} (C : BroadcastChor cfg Out) :
    bcastDenote (toFreeM C) = C.denote := by
  rw [bcastDenote_ofFreeM_eq_denote, ofFreeM_toFreeM]

/-! ## Section 6: Pullback `UCMonadMetric` and the morphism package

We define a pullback `UCMonadMetric` on
`Container.FreeM (broadcastContainer cfg)` whose `ucSdist` is, by
construction, the SPComp distance of the lifted morphisms.  Then
non-expansiveness of `bcastDenote` is `le_refl`.

Note: we cannot reuse `pullbackUCMonadMetric` from
`AlgebraicEffectsToUCMonad.lean` directly because that helper is gated
on `ContainerHasFail` (the broadcast container has no fail shape).  We
inline the analogous A1+A3 construction here, omitting the affine A2
axiom — which is the obstruction.
A2 is not required for `UCMonadMorphism`. -/

/-- The pullback statistical distance on
`Container.FreeM (broadcastContainer cfg)`. -/
noncomputable def bcastSdist {α β : Type}
    (f g : α → Container.FreeM (broadcastContainer cfg) β) : ℝ≥0∞ :=
  UCMonadMetric.ucSdist (fun a => bcastDenote (f a)) (fun a => bcastDenote (g a))

/-- The pulled-back distance of a program to itself is zero. -/
theorem bcastSdist_self {α β : Type}
    (f : α → Container.FreeM (broadcastContainer cfg) β) :
    bcastSdist f f = 0 :=
  UCMonadMetric.ucSdist_self _

/-- The pulled-back distance is symmetric. -/
theorem bcastSdist_sym {α β : Type}
    (f g : α → Container.FreeM (broadcastContainer cfg) β) :
    bcastSdist f g = bcastSdist g f :=
  UCMonadMetric.ucSdist_sym _ _

/-- The pulled-back distance satisfies the triangle inequality. -/
theorem bcastSdist_triangle {α β : Type}
    (f g h : α → Container.FreeM (broadcastContainer cfg) β) :
    bcastSdist f h ≤ bcastSdist f g + bcastSdist g h :=
  UCMonadMetric.ucSdist_triangle _ _ _

/-- Composing two programs with a common continuation does not increase their distance. -/
theorem bcastSdist_comp_right {α β γ : Type}
    (f g : α → Container.FreeM (broadcastContainer cfg) β)
    (k : β → Container.FreeM (broadcastContainer cfg) γ) :
    bcastSdist (fun a => f a >>= k) (fun a => g a >>= k) ≤ bcastSdist f g := by
  -- Push the lift through bind, then apply SPComp's right PPL.
  have eq₁ : (fun a => bcastDenote (f a >>= k)) =
      (fun a => bcastDenote (f a) >>= (fun b => bcastDenote (k b))) := by
    funext a; exact bcastDenote_bind _ _
  have eq₂ : (fun a => bcastDenote (g a >>= k)) =
      (fun a => bcastDenote (g a) >>= (fun b => bcastDenote (k b))) := by
    funext a; exact bcastDenote_bind _ _
  show UCMonadMetric.ucSdist (fun a => bcastDenote (f a >>= k))
        (fun a => bcastDenote (g a >>= k)) ≤ _
  rw [eq₁, eq₂]
  exact UCMonadMetric.ucSdist_comp_right _ _ _

/-- Composing a common program with two continuations gives a distance at most that of the
continuations. -/
theorem bcastSdist_comp_left {α β γ : Type}
    (f : α → Container.FreeM (broadcastContainer cfg) β)
    (g₁ g₂ : β → Container.FreeM (broadcastContainer cfg) γ) :
    bcastSdist (fun a => f a >>= g₁) (fun a => f a >>= g₂) ≤ bcastSdist g₁ g₂ := by
  have eq₁ : (fun a => bcastDenote (f a >>= g₁)) =
      (fun a => bcastDenote (f a) >>= (fun b => bcastDenote (g₁ b))) := by
    funext a; exact bcastDenote_bind _ _
  have eq₂ : (fun a => bcastDenote (f a >>= g₂)) =
      (fun a => bcastDenote (f a) >>= (fun b => bcastDenote (g₂ b))) := by
    funext a; exact bcastDenote_bind _ _
  show UCMonadMetric.ucSdist (fun a => bcastDenote (f a >>= g₁))
        (fun a => bcastDenote (f a >>= g₂)) ≤ _
  rw [eq₁, eq₂]
  exact UCMonadMetric.ucSdist_comp_left _ _ _

/-- The pullback `UCMonadMetric` on the broadcast free monad. -/
noncomputable def bcastUCMonadMetric :
    UCMonadMetric (Container.FreeM (broadcastContainer cfg)) where
  toUCMonadBase := UCMonad.AlgebraicEffects.freeM_UCMonadBase
  ucSdist := @bcastSdist cfg
  ucSdist_self := bcastSdist_self
  ucSdist_sym := bcastSdist_sym
  ucSdist_triangle := bcastSdist_triangle
  ucSdist_comp_right := bcastSdist_comp_right
  ucSdist_comp_left := bcastSdist_comp_left

attribute [local instance] bcastUCMonadMetric

/-- The packaged `UCMonadMorphism` from the broadcast choreography free monad
    into `SPComp`.

    The lift is `bcastDenote`; the four laws come from
    `bcastDenote_pure`, `bcastDenote_bind`, `bcastDenote_ucMapSum`, and
    the trivial non-expansiveness given by the pullback metric. -/
noncomputable def bcastDenoteMorphism (cfg : ChoreoConfig) :
    UCMonadMorphism
      (T := Container.FreeM (broadcastContainer cfg))
      (T' := SPComp) where
  lift := @bcastDenote cfg
  lift_pure := bcastDenote_pure
  lift_bind := bcastDenote_bind
  lift_ucMapSum := bcastDenote_ucMapSum
  lift_nonexpansive _ _ := le_refl _

/-! ## Section 7: Smoke tests — 2-functor on the protocol bicategory

Instantiating the existing `ProtBicatMorphism.lean` lemmas at
`η := bcastDenoteMorphism cfg`, parallel to the smoke tests in
`Crypto/UCMonad/RoundMtoITreeNMorphism.lean`. -/

/-- Type abbreviation for the broadcast free monad — improves parsing in
the smoke tests below. -/
abbrev BcastFreeM (cfg : ChoreoConfig) : Type → Type :=
  Container.FreeM (broadcastContainer cfg)

/-- Lifting along `bcastDenoteMorphism` preserves the protocol identity. -/
example (cfg : ChoreoConfig) (a : Type) (x : a) :
    ((UCMonad.ProtObj.hid (T := BcastFreeM cfg) a).liftM
        (bcastDenoteMorphism cfg)).prot x =
      (UCMonad.ProtObj.hid (T := SPComp) a).prot x :=
  liftM_hid_prot (bcastDenoteMorphism cfg) a x

/-- Lifting along `bcastDenoteMorphism` strictly preserves horizontal
composition of protocol objects. -/
example (cfg : ChoreoConfig) {a b c : Type}
    (P : UCMonad.ProtObj (BcastFreeM cfg) a b)
    (Q : UCMonad.ProtObj (BcastFreeM cfg) b c) (x : a) :
    ((P.hcomp Q).liftM (bcastDenoteMorphism cfg)).prot x =
      ((P.liftM (bcastDenoteMorphism cfg)).hcomp
       (Q.liftM (bcastDenoteMorphism cfg))).prot x :=
  liftM_hcomp_prot (bcastDenoteMorphism cfg) P Q x

/-- 2-cell functoriality at the identity. -/
example (cfg : ChoreoConfig) {a b : Type}
    (P : UCMonad.ProtObj (BcastFreeM cfg) a b) :
    (UCMonad.protMor_id P).liftM (bcastDenoteMorphism cfg) =
      UCMonad.protMor_id (P.liftM (bcastDenoteMorphism cfg)) :=
  liftM_protMor_id (bcastDenoteMorphism cfg) P

/-- Approximate-factorization bounds transfer along `bcastDenoteMorphism`. -/
example (cfg : ChoreoConfig) {a b : Type} {ε : ℝ≥0∞}
    {P Q : UCMonad.ProtObj (BcastFreeM cfg) a b}
    (h : UCMonad.approxFact ε P Q) :
    UCMonad.approxFact ε
      (P.liftM (bcastDenoteMorphism cfg))
      (Q.liftM (bcastDenoteMorphism cfg)) :=
  approxFact_liftM' (η := bcastDenoteMorphism cfg) h

end CatCrypt.Crypto.Choreography.EPPMorphism
