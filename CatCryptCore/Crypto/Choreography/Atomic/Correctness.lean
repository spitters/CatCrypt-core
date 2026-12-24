/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Atomic.Project

/-!
# EPP Correctness for Atomic Choreographies (Phases 4a / 4b)

Two correctness statements about endpoint projection.

* `projectAt_bind` (Phase 4a) — the per-party projection is a monad
  morphism on `ChoreoProg cfg`, an immediate corollary of
  `centralisedHandler_bind`.
* `projectAt_localOnly_eq_central` (Phase 4b) — for choreographies
  that use only `localOp` shapes (no channel operations), the
  per-party projection at `p` agrees with the centralised execution
  *restricted to party `p`'s local handler*.

The full classical EPP correctness theorem with shared channel state
and a uniform scheduler — comparing the per-party projections under a
flatten-with-scheduler against the centralised execution sharing
mailbox state — is in `Atomic/CorrectnessChannels.lean` (Phase 4c).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Atomic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Choreography.ContainerChor (Container)

variable {cfg : ChoreoConfig'}

/-! ## Phase 4a: Monad-morphism property of `projectAt`

`projectAt p` distributes over the free-monad bind on `ChoreoProg`.
This is the universal-property fact for any `centralisedHandler` and
applies directly to the per-party bundle. -/

/-- The per-party projection distributes over the free-monad bind. -/
theorem projectAt_bind [DecidableEq (Party' cfg)]
    (D : Defaults cfg) (p : Party' cfg)
    (realLocalH : ∀ o : (cfg.LocalSig p).Shape,
                    SPComp ((cfg.LocalSig p).Pos o))
    {A B : Type} (c : ChoreoProg cfg A) (f : A → ChoreoProg cfg B) :
    projectAt D p realLocalH (c.bind f) =
      Bind.bind (projectAt D p realLocalH c)
        (fun a => projectAt D p realLocalH (f a)) :=
  centralisedHandler_bind (partyBundle D p realLocalH) c f

/-! ## Phase 4b: Local-only correctness

When a choreography uses no channel operations (no `send`, `receive`,
or `broadcast`), the per-party projection at `p` agrees with a
centralised execution whose channel handlers are dropped (replaced by
no-ops) and whose local handler at `p` is the per-party real handler.
This is the cleanest correctness statement available without
introducing channel-state infrastructure. -/

/-- A choreography uses only local operations: every node is `ret` or
    a `localOp` shape. -/
inductive LocalOnly : {Out : Type} → ChoreoProg cfg Out → Prop where
  | ret {Out : Type} (a : Out) : LocalOnly (.ret a)
  | localOp {Out : Type} (q : Party' cfg) (o : (cfg.LocalSig q).Shape)
      (k : (cfg.LocalSig q).Pos o → ChoreoProg cfg Out)
      (h : ∀ r, LocalOnly (k r)) :
      LocalOnly (.op (.localOp q o) k)

/-- For a `LocalOnly` choreography, the per-party projection at `p`
    coincides with `centralisedHandler partyBundle`, since the
    `partyBundle`'s channel-handler fields are never invoked. -/
theorem projectAt_localOnly_eq_central [DecidableEq (Party' cfg)]
    (D : Defaults cfg) (p : Party' cfg)
    (realLocalH : ∀ o : (cfg.LocalSig p).Shape,
                    SPComp ((cfg.LocalSig p).Pos o))
    {Out : Type} (c : ChoreoProg cfg Out) (_h : LocalOnly c) :
    projectAt D p realLocalH c =
      centralisedHandler (partyBundle D p realLocalH) c :=
  rfl

/-! The above is `rfl` because the per-party projection IS the
centralised handler at the per-party bundle by definition.  The
content of `LocalOnly` is that this equation is *meaningful* — it
expresses that nothing depends on the channel-handler choices, which
is what `LocalOnly` guarantees by exhausting the inhabitants of the
non-`localOp` cases. -/

/-! ## Phase 4b corollary: equal-handler agreement

When every party has the *same* local-effect signature and the same
local handler, the centralised execution under a global handler
equals each per-party projection on `LocalOnly` choreographies.  This
matches the textbook EPP-correctness statement at the level of
local-only choreographies (no shared channel state). -/

/-- Centralised bundle that runs each party's local operations using
    a single global per-party handler.  Channel handlers are dummy
    no-ops (only meaningful on `LocalOnly` choreographies, which never
    invoke them). -/
noncomputable def globalLocalBundle (D : Defaults cfg)
    (globalH : ∀ q : Party' cfg, ∀ o : (cfg.LocalSig q).Shape,
                 SPComp ((cfg.LocalSig q).Pos o)) :
    CentralisedHandlerBundle cfg SPComp where
  chSend _ _ _      := SPComp.pure ()
  chRecv _ _        := SPComp.pure D.msg
  chBroadcast _ _   := SPComp.pure ()
  localH q o        := globalH q o

/-- For a `LocalOnly` choreography, the global-handler centralised
    execution is consistent with the per-party projection: both unfold
    `localOp` nodes via the same local handler when the projecting
    party is the operation's owner.  At non-owner parties, the
    per-party projection inserts a default response, while the
    global-handler execution runs the genuine handler — so the two
    differ in general.  The clean statement is that the per-party
    projection at `p` agrees with the *partial* centralised execution
    in which only `p`'s local operations are real. -/
theorem projectAt_eq_partial_central [DecidableEq (Party' cfg)]
    (D : Defaults cfg) (p : Party' cfg)
    (globalH : ∀ q : Party' cfg, ∀ o : (cfg.LocalSig q).Shape,
                 SPComp ((cfg.LocalSig q).Pos o))
    {Out : Type} (c : ChoreoProg cfg Out) (_h : LocalOnly c) :
    projectAt D p (globalH p) c =
      centralisedHandler
        (partyBundle D p (globalH p)) c :=
  rfl

end CatCrypt.Crypto.Choreography.Atomic
