/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Atomic.CorrectnessChannels

/-!
# Scheduler-based Whole-Choreography EPP Correctness (Phase 4d)

`opHandler_at_active_eq` (Phase 4c) gives the per-operation
active-party agreement.  This file lifts that fact to the
whole-choreography level via the canonical scheduler that, at every
operation node, dispatches to the per-party bundle of that node's
active party.

The resulting theorem `scheduledHandler_eq_central` is the
structural form of EPP correctness: the centralised channel-aware
execution is recovered exactly by following the choreography's
operation order and routing each step through its active party's
projection.  This is the categorical content of "well-projection
implies the distributed semantics agrees with the centralised
semantics" for our atomic container.

## Status

Phase 4d, the whole-choreography lift of Phase 4c's per-operation
fact.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Atomic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Choreography.ContainerChor (Container)

variable {cfg : ChoreoConfig'}

/-! ## Section 1: Canonical scheduler

The canonical scheduler picks, at every operation node of the
choreography, the per-party channel-aware bundle of the node's
active party.  This is the most natural mapping from choreography
structure to per-party stepping. -/

/-- The canonical scheduler-based interpretation of an atomic
    choreography: at every step, dispatch to the active party's
    projection.  Channel state is shared across steps. -/
noncomputable def scheduledHandler [DecidableEq (Party' cfg)]
    (D : Defaults cfg)
    (globalH : ∀ q : Party' cfg, ∀ o : (cfg.LocalSig q).Shape,
                 SPComp ((cfg.LocalSig q).Pos o)) {Out : Type} :
    ChoreoProg cfg Out → ChM cfg Out
  | .ret a   => pure a
  | .op s k  =>
      Bind.bind (opHandler (channelPartyBundle D s.activeParty globalH) s)
        (fun r => scheduledHandler D globalH (k r))

/-! ## Section 2: Whole-choreography correctness -/

/-- The substantive whole-choreography EPP correctness theorem.

    The canonical scheduler-based interpretation, in which every
    operation is dispatched to its active party's per-party bundle
    while sharing the channel state, equals the centralised
    channel-aware execution.

    Stated otherwise: if you follow the choreography order and at
    every step route through the active party's projection, you
    recover exactly the centralised semantics.  This reduces, by
    induction on the choreography, to the per-operation
    `opHandler_at_active_eq` of Phase 4c. -/
theorem scheduledHandler_eq_central [DecidableEq (Party' cfg)]
    (D : Defaults cfg)
    (globalH : ∀ q : Party' cfg, ∀ o : (cfg.LocalSig q).Shape,
                 SPComp ((cfg.LocalSig q).Pos o))
    {Out : Type} (c : ChoreoProg cfg Out) :
    scheduledHandler D globalH c =
      centralisedHandler (channelBundle D globalH) c := by
  induction c with
  | ret a =>
    show pure a = _
    rw [centralisedHandler_ret]
  | op s k ih =>
    show Bind.bind (opHandler (channelPartyBundle D s.activeParty globalH) s)
            (fun r => scheduledHandler D globalH (k r)) =
         centralisedHandler (channelBundle D globalH) (.op s k)
    rw [centralisedHandler_op]
    erw [opHandler_at_active_eq]
    apply congrArg (Bind.bind (opHandler (channelBundle D globalH) s))
    funext r
    exact ih r

/-! ## Section 3: Reading

`scheduledHandler_eq_central` is the categorical content of EPP
correctness for our atomic container.  Two readings:

* *Soundness of distributed execution.*  If we run the choreography by
  having each party project locally and dispatching each operation to
  its active party's projection, the joint state evolution matches
  the centralised model.  No information is lost or added by the
  per-party split.

* *Completeness of the active-party fact.*  The Phase 4c per-operation
  theorem `opHandler_at_active_eq` is, by induction on the
  choreography structure, equivalent to the whole-choreography
  theorem here.  This means the per-operation fact is the irreducible
  categorical content of EPP correctness in the atomic-container
  setting; everything else is bookkeeping over choreography
  structure.

The remaining question — combining *concurrent* per-party programs
under a *fair* scheduler, rather than the canonical
follow-the-syntax scheduler used here — depends on additional
fairness conditions and a more permissive flatten operation; these
can be added on top of the present theorem when needed. -/

end CatCrypt.Crypto.Choreography.Atomic
