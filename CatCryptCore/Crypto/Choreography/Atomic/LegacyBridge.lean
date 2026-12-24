/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

import all Init.Data.Repr
public import CatCryptCore.Crypto.Choreography.Atomic.Morphism
public import CatCryptCore.Crypto.Choreography.Basic

/-!
# Legacy Compatibility Wrapper (Phase 6)

The legacy `BroadcastChor` (in `Choreography/Basic.lean`) and the new
atomic `ChoreoProg` (in `Atomic/Op.lean`) coexist.  Existing protocols
that use `BroadcastChor` continue to work unchanged.  This file
provides the bridge: from a legacy `ChoreoConfig` to an atomic
`ChoreoConfig'`, and from a `BroadcastChor cfg Out` to a
`ChoreoProg cfg' Out`.

The wrapper lets new protocols built against the atomic infrastructure
interoperate with the existing protocol catalogue
(`MuSig2Chor`, `EDHOCChor`, `OPRFChor`, etc.) without forcing a mass
rewrite.  Per-protocol opportunistic migration to the atomic
infrastructure is left to the protocol authors when they next touch
their files.

## Strategy

* `legacyToAtomicConfig cfg` builds a `ChoreoConfig'` whose message
  type matches `cfg.Val` and whose per-party local signatures are
  `localSPCompContainer` — a degenerate one-shape container whose
  single `localOp` represents "perform an arbitrary $\SPComp$
  computation".  This is the smallest local signature that can
  encode the existing `BroadcastChor.act` constructor (which embeds
  an arbitrary $\SPComp$).
* `BroadcastChor.toChoreoProg` maps each `act p c k` to the
  composition `localOp p c >>= broadcast p _ >>= k`.

The compatibility wrapper is intentionally lossy on the
algebraic-effects side: the legacy `BroadcastChor` smuggles arbitrary
$\SPComp$ into its constructor, which we re-encode atomically as a
single-shape local container.  Protocols that want the atomic
infrastructure's full benefit (heterogeneous per-party local
signatures, per-protocol named local operations) should be ported
directly rather than via this wrapper.

## Status

Phase 6 of the atomic-container refactor: the bridge layer that
keeps existing protocols compatible without a mass migration.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Atomic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Choreography.ContainerChor (Container)

/-! ## Section 1: The single-shape local container

Each "shape" is an arbitrary `SPComp cfg.Val` computation, with
`Pos` the value type.  This degenerate container is the smallest
local signature that can encode the legacy `BroadcastChor.act`
constructor (which embedded an arbitrary `SPComp cfg.Val` in its
operation slot). -/

/-- The single-shape local-effect container that encodes legacy
    `BroadcastChor` actions atomically.  Shape is "do an arbitrary
    $\SPComp\;\mathsf{Val}$"; position is the produced `Val`. -/
def localSPCompContainer (Val : Type) : Container where
  Shape := SPComp Val
  Pos   := fun _ => Val

/-! ## Section 2: Building an atomic config from a legacy config

The legacy `ChoreoConfig` has `numParties : Nat` and `Val : Type`.
The atomic `ChoreoConfig'` additionally needs `Msg : Type` and a
per-party `LocalSig : Fin numParties → Container`.  We take
`Msg := cfg.Val` and `LocalSig _ := localSPCompContainer cfg.Val`
(uniform local signature for every party). -/

/-- The atomic configuration derived from a legacy choreography
    configuration.  Messages and local-effect responses both use the
    legacy `Val` type; the per-party local signature is the same
    single-shape container at every party. -/
def legacyToAtomicConfig
    (cfg : CatCrypt.Crypto.Choreography.ChoreoConfig) : ChoreoConfig' where
  numParties := cfg.numParties
  Msg        := cfg.Val
  LocalSig   := fun _ => localSPCompContainer cfg.Val

/-! ## Section 3: Translating a legacy choreography

`BroadcastChor.act p c k` maps to a sequence of two atomic
operations: party `p` performs `localOp p c` to compute the value,
then `broadcast p value` to share it.  The continuation receives the
broadcast value. -/

/-- Translate a legacy `BroadcastChor` to an atomic `ChoreoProg`
    against the derived `legacyToAtomicConfig`.  Each `act p c k` is
    mapped to a `localOp p c` (compute) followed by a
    `broadcast p value` (share), with the continuation consuming the
    broadcast value. -/
noncomputable def CatCrypt.Crypto.Choreography.BroadcastChor.toChoreoProg
    {cfg : CatCrypt.Crypto.Choreography.ChoreoConfig} {Out : Type} :
    CatCrypt.Crypto.Choreography.BroadcastChor cfg Out →
      ChoreoProg (legacyToAtomicConfig cfg) Out
  | .ret a   => .ret a
  | .act p c k =>
      Container.FreeM.bind
        (Container.FreeM.op (.localOp p c) (fun v => Container.FreeM.ret v))
        (fun v =>
          Container.FreeM.bind
            (Container.FreeM.op (.broadcast p v) (fun _ => Container.FreeM.ret ()))
            (fun _ =>
              CatCrypt.Crypto.Choreography.BroadcastChor.toChoreoProg (k v)))

/-! ## Section 4: Note on the lossy translation

The translation maps each legacy `act p c k` to the *pair*
`(localOp p c, broadcast p value)`.  The reverse map is not faithful:
not every `ChoreoProg` over `legacyToAtomicConfig cfg` arises this
way (atomic choreographies can have point-to-point sends, isolated
local operations without a follow-up broadcast, etc.).

The compatibility wrapper is therefore a one-way embedding (legacy
→ atomic), not an equivalence.  Existing `BroadcastChor` protocols
can be lifted into the atomic universe; protocols written
atomically have no need for the legacy wrapper.

-/

end CatCrypt.Crypto.Choreography.Atomic
