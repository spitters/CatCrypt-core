/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Atomic.Correctness

/-!
# EPP Correctness with Channel State (Phase 4c)

The channel-state-aware version of the centralised and per-party
handler bundles, with the per-operation correctness theorem: at the
active party of any atomic
operation, the per-party projection performs the same channel /
local action as the centralised execution.

## Architecture

`Channels cfg` is a per-(sender,receiver) FIFO mailbox.  The state
monad `ChM cfg := StateT (Channels cfg) SPComp` lifts $\SPComp$ with
this state.  Two bundles target `ChM cfg`:

* `channelBundle` — centralised: every `send`/`broadcast` pushes to
  the appropriate channel queues, every `receive` pops from the
  sender-receiver queue, every `localOp` invokes the supplied global
  per-party local handler.
* `channelPartyBundle p` — per-party at `p`: only `p`'s active
  operations (sending when `p` is sender, receiving when `p` is
  receiver, broadcasting when `p` is sender, local ops when `p` is
  the owner) touch the channel state and the local handler;
  everything else is a no-op leaving channel state and result-default
  in place.

## The substantive correctness theorem

`opHandler_at_active_eq` says: for any atomic operation, the
per-party-at-active-party bundle and the centralised bundle perform
the same `ChM cfg`-action.  This is the structural correctness
underpinning EPP.

The full whole-choreography theorem — combining all per-party
projections under a uniform scheduler so that the result equals the
centralised execution — additionally requires a scheduler
infrastructure linking choreography order to a fair interleaving of
per-party programs; that piece is left as future work and is
documented at the bottom of this file.

## Status

Phase 4c of the atomic-container refactor.  Builds on Phases 1–4b.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Atomic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto

variable {cfg : ChoreoConfig'}

/-! ## Section 1: Channel state -/

/-- Per-channel FIFO mailbox: from each `(sender, receiver)` pair to
    a queue of pending messages.  Newest pushed messages go to the
    front; pops take from the back (FIFO via `List.dropLast`/`back`). -/
def Channels (cfg : ChoreoConfig') : Type :=
  Party' cfg → Party' cfg → List cfg.Msg

/-- The empty channel state: no pending messages on any channel. -/
def Channels.empty (cfg : ChoreoConfig') : Channels cfg :=
  fun _ _ => []

/-- Push message `m` onto the `(s, r)` channel queue (most-recent at front). -/
def Channels.push [DecidableEq (Party' cfg)] (ch : Channels cfg)
    (s r : Party' cfg) (m : cfg.Msg) : Channels cfg :=
  fun s' r' =>
    if s' = s ∧ r' = r then m :: ch s' r' else ch s' r'

/-- Pop the oldest message from the `(s, r)` channel queue.
    Returns the popped message (or `default` if empty) and the
    updated channel state. -/
def Channels.pop [DecidableEq (Party' cfg)] (ch : Channels cfg)
    (D : Defaults cfg) (s r : Party' cfg) :
    cfg.Msg × Channels cfg :=
  let q := ch s r
  match q.reverse with
  | [] => (D.msg, ch)
  | m :: rest =>
    let q' := rest.reverse
    let ch' := fun s' r' =>
      if s' = s ∧ r' = r then q' else ch s' r'
    (m, ch')

/-- Push `m` onto every `(s, q)` channel for `q ≠ s` (a broadcast). -/
def Channels.broadcast [DecidableEq (Party' cfg)] (ch : Channels cfg)
    (s : Party' cfg) (m : cfg.Msg) : Channels cfg :=
  fun s' r' =>
    if s' = s ∧ r' ≠ s then m :: ch s' r' else ch s' r'

/-! ## Section 2: The channel-aware monad -/

/-- The channel-aware monad: $\SPComp$ extended with channel state. -/
abbrev ChM (cfg : ChoreoConfig') : Type → Type :=
  StateT (Channels cfg) SPComp

/-! ## Section 3: Centralised channel-aware bundle -/

/-- Centralised handler bundle that tracks channel state and
    invokes the supplied global per-party local handler for `localOp`s. -/
noncomputable def channelBundle [DecidableEq (Party' cfg)]
    (D : Defaults cfg)
    (globalH : ∀ q : Party' cfg, ∀ o : (cfg.LocalSig q).Shape,
                 SPComp ((cfg.LocalSig q).Pos o)) :
    CentralisedHandlerBundle cfg (ChM cfg) where
  chSend s r m :=
    fun ch => SPComp.pure ((), ch.push s r m)
  chRecv s r :=
    fun ch =>
      let (m, ch') := ch.pop D s r
      SPComp.pure (m, ch')
  chBroadcast s m :=
    fun ch => SPComp.pure ((), ch.broadcast s m)
  localH q o :=
    fun ch => SPComp.bind (globalH q o) (fun r => SPComp.pure (r, ch))

/-! ## Section 4: Per-party channel-aware bundle -/

/-- Per-party channel-aware bundle at `p`: only `p`'s active
    operations touch channel state or invoke the local handler;
    everything else is a state-preserving no-op returning the
    appropriate default.

    Takes the *global* per-party local-handler family `globalH` rather
    than party-`p`'s local handler in isolation; this avoids the
    dependent type-cast that would otherwise be needed in the
    `localH` field, and matches the centralised bundle's signature
    so the active-party agreement theorem reduces to `rfl`. -/
noncomputable def channelPartyBundle [DecidableEq (Party' cfg)]
    (D : Defaults cfg) (p : Party' cfg)
    (globalH : ∀ q : Party' cfg, ∀ o : (cfg.LocalSig q).Shape,
                 SPComp ((cfg.LocalSig q).Pos o)) :
    CentralisedHandlerBundle cfg (ChM cfg) where
  chSend s r m :=
    fun ch =>
      if s = p then
        SPComp.pure ((), ch.push s r m)
      else
        SPComp.pure ((), ch)
  chRecv s r :=
    fun ch =>
      if r = p then
        let (m, ch') := ch.pop D s r
        SPComp.pure (m, ch')
      else
        SPComp.pure (D.msg, ch)
  chBroadcast s m :=
    fun ch =>
      if s = p then
        SPComp.pure ((), ch.broadcast s m)
      else
        SPComp.pure ((), ch)
  localH q o :=
    fun ch =>
      if q = p then
        SPComp.bind (globalH q o) (fun r => SPComp.pure (r, ch))
      else
        SPComp.pure (D.local_resp q o, ch)

/-! ## Section 5: Active-party agreement (the substantive theorem)

For each shape `s` of `ChoreoOp`, the *active party* is the party
whose action is observable in that operation (sender for send /
broadcast, receiver for receive, owner for localOp).  At the active
party, the per-party bundle's `opHandler` produces the same
`ChM cfg`-action as the centralised bundle. -/

/-- The active party of an atomic choreographic operation:
    the sender for `send`/`broadcast`, the receiver for `receive`,
    and the owner for `localOp`. -/
def ChoreoOp.activeParty : ChoreoOp cfg → Party' cfg
  | .send s _ _      => s
  | .receive _ r     => r
  | .broadcast s _   => s
  | .localOp p _     => p

/-- At the active party, the per-party channel-aware `opHandler`
    produces the same `ChM cfg`-action as the centralised
    `opHandler`.  This is the structural correctness underpinning EPP:
    the projection at the active party faithfully performs the
    centralised computation for that operation. -/
theorem opHandler_at_active_eq [DecidableEq (Party' cfg)]
    (D : Defaults cfg)
    (globalH : ∀ q : Party' cfg, ∀ o : (cfg.LocalSig q).Shape,
                 SPComp ((cfg.LocalSig q).Pos o))
    (op : ChoreoOp cfg) :
    opHandler (channelPartyBundle D op.activeParty globalH) op =
      opHandler (channelBundle D globalH) op := by
  cases op with
  | send s r m =>
    show (channelPartyBundle D s globalH).chSend s r m =
      (channelBundle D globalH).chSend s r m
    funext ch
    show (if s = s then SPComp.pure ((), ch.push s r m) else SPComp.pure ((), ch)) =
      SPComp.pure ((), ch.push s r m)
    simp
  | receive s r =>
    show (channelPartyBundle D r globalH).chRecv s r =
      (channelBundle D globalH).chRecv s r
    funext ch
    show (if r = r then
            let (m, ch') := ch.pop D s r
            SPComp.pure (m, ch')
          else SPComp.pure (D.msg, ch)) =
        let (m, ch') := ch.pop D s r
        SPComp.pure (m, ch')
    simp
  | broadcast s m =>
    show (channelPartyBundle D s globalH).chBroadcast s m =
      (channelBundle D globalH).chBroadcast s m
    funext ch
    show (if s = s then SPComp.pure ((), ch.broadcast s m) else SPComp.pure ((), ch)) =
      SPComp.pure ((), ch.broadcast s m)
    simp
  | localOp p o =>
    show (channelPartyBundle D p globalH).localH p o =
      (channelBundle D globalH).localH p o
    funext ch
    show (if p = p then
            SPComp.bind (globalH p o) (fun r => SPComp.pure (r, ch))
          else SPComp.pure (D.local_resp p o, ch)) =
        SPComp.bind (globalH p o) (fun r => SPComp.pure (r, ch))
    simp

/-! ## Section 6: Per-operation observational equivalence

A direct corollary of `opHandler_at_active_eq`: for any single-step
choreography `c = .op s k` where the active party of `s` is `p`,
running the per-party-at-`p` projection through one step gives the
same `ChM cfg`-state as the centralised execution. -/

/-- One-step active-party agreement for a single-operation
    choreography.  At the active party, the channel-aware per-party
    projection of one step matches the centralised execution of the
    same step. -/
theorem projectAt_one_step_at_active_eq [DecidableEq (Party' cfg)]
    (D : Defaults cfg)
    (globalH : ∀ q : Party' cfg, ∀ o : (cfg.LocalSig q).Shape,
                 SPComp ((cfg.LocalSig q).Pos o))
    {Out : Type} (op : ChoreoOp cfg) (k : op.Pos → ChoreoProg cfg Out) :
    centralisedHandler
      (channelPartyBundle D op.activeParty globalH)
      (.op op (fun r => k r)) =
    fun ch => SPComp.bind
      (opHandler (channelBundle D globalH) op ch)
      (fun (r, ch') => centralisedHandler
        (channelPartyBundle D op.activeParty globalH) (k r) ch') := by
  funext ch
  show centralisedHandler
        (channelPartyBundle D op.activeParty globalH)
        (.op op (fun r => k r)) ch = _
  show (Bind.bind (opHandler
            (channelPartyBundle D op.activeParty globalH) op)
          (fun r => centralisedHandler
            (channelPartyBundle D op.activeParty globalH) (k r))) ch
        = SPComp.bind (opHandler (channelBundle D globalH) op ch)
            (fun (r, ch') => centralisedHandler
              (channelPartyBundle D op.activeParty globalH) (k r) ch')
  rw [opHandler_at_active_eq]
  rfl

/-! ## Section 7: Future work — scheduled flatten

The whole-choreography theorem combining all per-party projections
under a fair scheduler so that the result equals the centralised
execution requires:

* A scheduler that maps the choreography's operation order onto a
  per-party stepping discipline (e.g.\ each step picks the active
  party of the current `op` node).
* A `flatten` operation that runs scheduled per-party programs over
  the shared channel state.
* The theorem comparing `flatten ∘ scheduledTuple ∘ projectAt` with
  `centralisedHandler channelBundle`.

These pieces are deferred to the next phase of the refactor.  The
substantive structural fact — that per-party and centralised
executions agree at every active-party operation — is established by
`opHandler_at_active_eq` above and is what the scheduler-based
theorem reduces to via induction on the choreography. -/

end CatCrypt.Crypto.Choreography.Atomic
