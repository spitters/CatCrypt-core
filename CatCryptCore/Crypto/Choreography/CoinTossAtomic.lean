/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

import all Init.Data.Repr
public import CatCryptCore.Crypto.Choreography.Atomic
public import CatCryptCore.Examples.CoinToss
public import Mathlib.Data.ZMod.Basic

/-!
# Coin Toss as an Atomic Choreography

Native atomic-container version of the two-party coin toss
choreography.  Demonstrates the migration pattern from the legacy
`BroadcastChor`-based `Choreography/CoinToss.lean` to the atomic
`ChoreoProg cfg'` infrastructure.

## Atomic version of the protocol

Two parties (Alice and Bob) each perform a `localOp` to sample a
random element of `ZMod p`, then each broadcast their sample as an
explicit atomic communication step.  The output is the sum `a + b`,
which is uniformly distributed over `ZMod p`.

The configuration carries two parties with `Msg = ZMod p` and a
one-shape local signature representing "sample a `ZMod p`" for each
party.

The migration adds explicit atomic structure:
* The local computations (`SPComp.sample (ZMod p)`) are named via the
  one-shape `coinTossLocalSig` rather than embedded in a constructor;
* The broadcasts become separate atomic steps (one per party) rather
  than implicit "all-parties-see" effects of `BroadcastChor.act`.

The legacy `Choreography/CoinToss.lean` continues to work unchanged.
This file complements it as a demonstration of the native atomic
pattern for a two-party protocol with multiple sampling rounds.

## Structural differences from `OTPAtomic.lean`

* Two parties instead of one — `numParties := 2`, with both `alice`
  and `bob` defined as `Party'` values;
* Two `localOp` + `broadcast` rounds instead of one;
* The output type is `ZMod p` (the additive sum) rather than
  `Unit ⊕ Bool`, matching the legacy `coinTossReal` signature.

## References

* `Atomic/Op.lean` — atomic ChoreoOp signature
* `Atomic/Centralised.lean` — centralised handler
* `Atomic/Morphism.lean` — chorEPP packaging
* `Atomic/RunOutput.lean` — channel-state extraction
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.CoinTossAtomic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Choreography.Atomic
open CatCrypt.Crypto.Choreography.ContainerChor (Container)
open CatCryptCore.Examples.CoinToss
open scoped ENNReal

variable (p : Nat) [hp : Fact (Nat.Prime p)]

/-- `p` is nonzero, so arithmetic modulo `p` is defined. -/
instance : NeZero p := ⟨Nat.Prime.ne_zero hp.out⟩

/-! ## Section 1: Local-effect signature for coin toss

Each party's only local capability is "sample a `ZMod p`".  We model
this as a one-shape container whose single `localOp` returns a
`ZMod p` value. -/

/-- Local-effect signature for coin toss: a single `sample` operation
    returning a `ZMod p`. -/
@[reducible] def coinTossLocalSig : Container where
  Shape := Unit
  Pos   := fun _ => ZMod p

/-! ## Section 2: Atomic configuration -/

/-- Two-party atomic configuration: parties Alice and Bob,
    `Msg = ZMod p`, and one local-effect signature `coinTossLocalSig`
    for each party. -/
@[reducible] def coinTossCfgAtomic : ChoreoConfig' where
  numParties := 2
  Msg        := ZMod p
  LocalSig   := fun _ => coinTossLocalSig p

/-- Alice — party 0. -/
def alice : Party' (coinTossCfgAtomic p) := ⟨0, by simp⟩

/-- Bob — party 1. -/
def bob : Party' (coinTossCfgAtomic p) := ⟨1, by simp⟩

/-! ## Section 3: The atomic choreography

Each party samples a `ZMod p` value via `localOp`, then broadcasts
it.  Finally the program returns the sum.  All steps are atomic
operations of `chorContainer (coinTossCfgAtomic p)`. -/

/-- The two-party coin toss as an atomic choreography.  Alice samples
    `a`, Bob samples `b`, both broadcast their sample, and the
    output is `a + b`. -/
noncomputable def coinTossChorAtomic :
    ChoreoProg (coinTossCfgAtomic p) (ZMod p) :=
  Container.FreeM.bind (localOp (alice p) ()) fun a =>
  Container.FreeM.bind (broadcast (alice p) a) fun _ =>
  Container.FreeM.bind (localOp (bob p) ()) fun b =>
  Container.FreeM.bind (broadcast (bob p) b) fun _ =>
  Container.FreeM.ret (a + b)

/-! ## Section 4: Defaults and global handler

The defaults supply placeholder values for non-active parties.  The
global handler implements the per-party `sample` local operation via
`SPComp.sample (ZMod p)`. -/

/-- Default placeholder bundle for coin toss. -/
noncomputable def coinTossDefaults : Defaults (coinTossCfgAtomic p) where
  msg := (0 : ZMod p)
  local_resp := fun _ _ => (0 : ZMod p)

/-- The global per-party local handler for coin toss: every party's
    `sample` operation returns a uniformly random `ZMod p` value via
    `SPComp.sample`. -/
noncomputable def coinTossGlobalH :
    ∀ q : Party' (coinTossCfgAtomic p),
      ∀ o : ((coinTossCfgAtomic p).LocalSig q).Shape,
        SPComp (((coinTossCfgAtomic p).LocalSig q).Pos o) :=
  fun _ _ => SPComp.sample (ZMod p)

/-! ## Section 5: Centralised execution

`chorEPP_runOutput` runs the atomic choreography from the empty
channel state and projects out the output.  The result is a plain
`SPComp (ZMod p)` that can compose with the rest of the coin-toss
security infrastructure. -/

/-- The centralised execution of the atomic coin toss choreography. -/
noncomputable def coinTossAtomicReal : SPComp (ZMod p) :=
  chorEPP_runOutput (cfg := coinTossCfgAtomic p)
    (coinTossDefaults p) (coinTossGlobalH p) (coinTossChorAtomic p)

end CatCrypt.Crypto.Choreography.CoinTossAtomic
