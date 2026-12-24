/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Atomic.Morphism

/-!
# The output of the atomic endpoint projection as an `SPComp` computation

The atomic endpoint projection (`Atomic/Morphism.lean`) produces computations in
`ChM cfg = StateT (Channels cfg) SPComp`. Running it from the empty channel
state and forgetting the final channel state gives `chorEPP_runOutput`, an
`SPComp Out` computation; the per-party scheduled execution has the same output.

## Main results

* `chorEPP_runOutput_eq_bind` — `chorEPP_runOutput` unfolded.
* `chorEPP_runOutput_eq_scheduled` — the scheduled execution has the same
  output, from `chorEPP_eq_scheduled`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Atomic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto

variable {cfg : ChoreoConfig'}

/-! ## Section 1: Channel-state extraction

Run the atomic EPP from the empty channel state and extract the
output, forgetting the final channel contents.  This produces a
plain `SPComp Out` computation. -/

/-- Run the atomic EPP from the empty initial channel state.
    Produces an `SPComp` pairing the output with the final channel
    state. -/
noncomputable def chorEPP_run [DecidableEq (Party' cfg)]
    (D : Defaults cfg)
    (globalH : ∀ q : Party' cfg, ∀ o : (cfg.LocalSig q).Shape,
                 SPComp ((cfg.LocalSig q).Pos o))
    {Out : Type} (c : ChoreoProg cfg Out) :
    SPComp (Out × Channels cfg) :=
  chorEPP D globalH c (Channels.empty cfg)

/-- Forget the channel state, retaining only the output. -/
noncomputable def chorEPP_runOutput [DecidableEq (Party' cfg)]
    (D : Defaults cfg)
    (globalH : ∀ q : Party' cfg, ∀ o : (cfg.LocalSig q).Shape,
                 SPComp ((cfg.LocalSig q).Pos o))
    {Out : Type} (c : ChoreoProg cfg Out) :
    SPComp Out :=
  SPComp.bind (chorEPP_run D globalH c) (fun (a, _) => SPComp.pure a)

/-! ## Section 2: The output unfolded -/

/-- `chorEPP_runOutput` is the run from the empty channel state with the final
    channel state forgotten. -/
theorem chorEPP_runOutput_eq_bind [DecidableEq (Party' cfg)]
    (D : Defaults cfg)
    (globalH : ∀ q : Party' cfg, ∀ o : (cfg.LocalSig q).Shape,
                 SPComp ((cfg.LocalSig q).Pos o))
    {Out : Type} (c : ChoreoProg cfg Out) :
    chorEPP_runOutput D globalH c =
      SPComp.bind (chorEPP D globalH c (Channels.empty cfg))
        (fun (a, _) => SPComp.pure a) :=
  rfl

/-! ## Section 3: Composition with the per-party scheduled execution

The scheduler theorem says
`scheduledHandler = centralisedHandler channelBundle = chorEPP`.
Combining this with the channel-extraction map, the per-party
scheduled execution's output (after channel extraction) equals the
centralised channel-aware execution's output. -/

/-- The per-party scheduled execution's output (with channel
    extraction) equals the centralised channel-aware execution's
    output (with channel extraction).  Direct from
    `chorEPP_eq_scheduled`. -/
theorem chorEPP_runOutput_eq_scheduled [DecidableEq (Party' cfg)]
    (D : Defaults cfg)
    (globalH : ∀ q : Party' cfg, ∀ o : (cfg.LocalSig q).Shape,
                 SPComp ((cfg.LocalSig q).Pos o))
    {Out : Type} (c : ChoreoProg cfg Out) :
    chorEPP_runOutput D globalH c =
      SPComp.bind (scheduledHandler D globalH c (Channels.empty cfg))
        (fun (a, _) => SPComp.pure a) := by
  unfold chorEPP_runOutput chorEPP_run
  rw [chorEPP_eq_scheduled]

end CatCrypt.Crypto.Choreography.Atomic
