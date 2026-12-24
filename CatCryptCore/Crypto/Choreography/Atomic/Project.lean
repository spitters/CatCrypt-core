/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

import all Init.Data.Repr
public import CatCryptCore.Crypto.Choreography.Atomic.Centralised

/-!
# Per-Party Endpoint Projection for Atomic Choreographies

The centralised handler (`Atomic/Centralised.lean`) interprets an atomic
choreography in any monad `M`.  Endpoint projection is a *family* of
such interpretations, one per party `p`, where party `p` only takes
real action on operations it participates in:

* On `send s r m`, party `s` (the sender) is the only active party;
  receivers and bystanders take a no-op.
* On `receive s r`, party `r` (the receiver) is the only active party.
* On `broadcast s m`, party `s` is active (broadcasting); other parties
  passively observe (here modelled as a no-op on the placeholder
  message; see well-projection below).
* On `localOp p o`, party `p` is the only active party.

The projection at non-active parties needs to provide a value of the
operation's response type to feed into the continuation.  This is the
classical `well-projection` issue: at non-receivers of a `receive` (or
non-owners of a `localOp`), the continuation must not depend on the
placeholder value, otherwise the projection is unsound.  We require a
`Defaults` bundle to provide the placeholders explicitly; correctness
of projection (Phase 4) is conditional on the well-projection
hypothesis that continuations are independent of these defaults.

## Status

Phase 3 of the atomic-container refactor.  Builds on Phase 2.  Targets
`SPComp` as the simplest viable monad; an `ITreeN`-typed projection
that records visible events (incoming messages / broadcasts) is
deferred to a downstream module.

## References

The well-projection condition appears in every formal treatment of
choreographic endpoint projection; see e.g.\ Cruz-Filipe and Montesi
(TCS 2020) for the standard formulation.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Atomic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Choreography.ContainerChor (Container)

variable {cfg : ChoreoConfig'}

/-! ## Section 1: Defaults bundle

Defaults provide the placeholder values fed into the continuation when
an operation does not actively involve the projecting party.  These
are exactly the values that a *well-projected* choreography must not
depend on. -/

/-- Default values for the placeholder responses at non-active parties. -/
structure Defaults (cfg : ChoreoConfig') where
  /-- Default message used when projecting a `receive` at a
      non-receiver. -/
  msg : cfg.Msg
  /-- Default response used when projecting a `localOp p o` at a
      party other than `p`. -/
  local_resp : ∀ p : Party' cfg, ∀ o : (cfg.LocalSig p).Shape,
                  (cfg.LocalSig p).Pos o

/-! ## Section 2: Per-party bundle

Given a real local handler for party `p`, build the
`CentralisedHandlerBundle` that represents party `p`'s view of the
choreography.  Channel operations become no-ops (with placeholder
responses for `receive`); local operations at `p` execute genuinely;
local operations at any other party return the placeholder. -/

/-- Per-party handler bundle: party `p` actively executes only its
    own local operations; communication and other parties' local
    operations are projected to no-ops returning placeholder values. -/
noncomputable def partyBundle [DecidableEq (Party' cfg)]
    (D : Defaults cfg) (p : Party' cfg)
    (realLocalH : ∀ o : (cfg.LocalSig p).Shape,
                    SPComp ((cfg.LocalSig p).Pos o)) :
    CentralisedHandlerBundle cfg SPComp where
  chSend _ _ _      := SPComp.pure ()
  chRecv _ _        := SPComp.pure D.msg
  chBroadcast _ _   := SPComp.pure ()
  localH q o        :=
    if h : p = q then
      h ▸ realLocalH (h ▸ o)
    else
      SPComp.pure (D.local_resp q o)

/-! ## Section 3: The projection

`projectAt D p realLocalH c` runs the choreography from party `p`'s
viewpoint, using the supplied real local handler for `p`'s own
operations and the supplied defaults for everyone else's. -/

/-- The endpoint projection of a choreography at party `p`. -/
noncomputable def projectAt [DecidableEq (Party' cfg)]
    (D : Defaults cfg) (p : Party' cfg)
    (realLocalH : ∀ o : (cfg.LocalSig p).Shape,
                    SPComp ((cfg.LocalSig p).Pos o))
    {Out : Type} (c : ChoreoProg cfg Out) : SPComp Out :=
  centralisedHandler (partyBundle D p realLocalH) c

/-- Projection preserves return values. -/
@[simp]
theorem projectAt_ret [DecidableEq (Party' cfg)]
    (D : Defaults cfg) (p : Party' cfg)
    (realLocalH : ∀ o : (cfg.LocalSig p).Shape,
                    SPComp ((cfg.LocalSig p).Pos o))
    {Out : Type} (a : Out) :
    projectAt D p realLocalH (.ret a : ChoreoProg cfg Out) = SPComp.pure a := by
  rfl

/-- Projection unfolds an operation node. -/
@[simp]
theorem projectAt_op [DecidableEq (Party' cfg)]
    (D : Defaults cfg) (p : Party' cfg)
    (realLocalH : ∀ o : (cfg.LocalSig p).Shape,
                    SPComp ((cfg.LocalSig p).Pos o))
    {Out : Type} (s : (chorContainer cfg).Shape)
    (k : (chorContainer cfg).Pos s → ChoreoProg cfg Out) :
    projectAt D p realLocalH (.op s k) =
      Bind.bind (opHandler (partyBundle D p realLocalH) s)
        (fun r => projectAt D p realLocalH (k r)) := by
  rfl

/-! ## Section 4: Well-projection

A choreography `c` is *well-projected at party `p`* (against defaults
`D`) if every `receive` whose receiver is not `p` and every `localOp`
whose owner is not `p` has a continuation independent of the
placeholder response.  This is the structural condition under which
the projection-based semantics agrees with the centralised semantics
(see Phase 4). -/

/-- Well-projection at party `p`: continuations through non-`p`
    operations must be independent of their dummy responses.

    For each operation node in `c`:
    * If the operation is `receive s r` with `r ≠ p`, the continuation
      must agree on every possible `cfg.Msg` value.
    * If the operation is `localOp q o` with `q ≠ p`, the continuation
      must agree on every possible `(cfg.LocalSig q).Pos o` value.
    * `send` and `broadcast` continuations only consume `Unit`, so
      well-projection is automatic. -/
inductive WellProjectedAt (p : Party' cfg) :
    {Out : Type} → ChoreoProg cfg Out → Prop where
  | ret {Out : Type} (a : Out) : WellProjectedAt p (.ret a)
  | send {Out : Type} (s r : Party' cfg) (m : cfg.Msg)
      (k : Unit → ChoreoProg cfg Out)
      (h : WellProjectedAt p (k ())) :
      WellProjectedAt p (.op (.send s r m) k)
  | recvForMe {Out : Type} (s : Party' cfg)
      (k : cfg.Msg → ChoreoProg cfg Out)
      (h : ∀ m, WellProjectedAt p (k m)) :
      WellProjectedAt p (.op (.receive s p) k)
  | recvElsewhere {Out : Type} (s r : Party' cfg) (hne : r ≠ p)
      (k : cfg.Msg → ChoreoProg cfg Out)
      (hk_const : ∀ m₁ m₂, k m₁ = k m₂)
      (h : ∀ m, WellProjectedAt p (k m)) :
      WellProjectedAt p (.op (.receive s r) k)
  | broadcast {Out : Type} (s : Party' cfg) (m : cfg.Msg)
      (k : Unit → ChoreoProg cfg Out)
      (h : WellProjectedAt p (k ())) :
      WellProjectedAt p (.op (.broadcast s m) k)
  | localForMe {Out : Type} (o : (cfg.LocalSig p).Shape)
      (k : (cfg.LocalSig p).Pos o → ChoreoProg cfg Out)
      (h : ∀ r, WellProjectedAt p (k r)) :
      WellProjectedAt p (.op (.localOp p o) k)
  | localElsewhere {Out : Type} (q : Party' cfg) (hne : q ≠ p)
      (o : (cfg.LocalSig q).Shape)
      (k : (cfg.LocalSig q).Pos o → ChoreoProg cfg Out)
      (hk_const : ∀ r₁ r₂, k r₁ = k r₂)
      (h : ∀ r, WellProjectedAt p (k r)) :
      WellProjectedAt p (.op (.localOp q o) k)

end CatCrypt.Crypto.Choreography.Atomic
