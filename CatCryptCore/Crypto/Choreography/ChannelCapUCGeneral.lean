/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.ChannelCapUC

/-!
# Opaque-Leak Channel Realizations

`Choreography/ChannelCapUC.lean` states `channelUC_of_realization` over
`capExposed` wire protocols: an explicit `Val ⊕ Leak` leakage split with UC
spec `⟨hon, out, Val ⊕ Leak, Val, view⟩`. The flagship channel protocols
(`ChannelCapPrimeProtocols.lean`, `ChannelCapTLS.lean`) are game-level UC over an
opaque wire type `leak`, spec `⟨hon, Unit, leak, leak, V⟩`, with no `Val ⊕ Leak`
decomposition. This file provides the opaque-leak analogue of
`channelUC_of_realization`, so those protocols compose through the
`ChannelRealization` machinery rather than raw `UCEmulates_trans`.

* `channelUC_of_realization_opaque` — a `ChannelRealization cap_weak cap_strong ε₁`
  over an opaque-leak spec `⟨hon, out, leak, leak, view⟩` composes with a downstream
  `UCEmulates ε₂` obligation over the same spec to a `ChannelRealization` at
  `ε₁ + ε₂`; the capability order `cap_strong ≤ cap_weak` rides along on the
  composed result.
* `ChannelRealization.weaken_source` — a realization from `cap_weak` is a
  realization from any weaker source channel `cap_weaker` (`cap_weak ≤ cap_weaker`),
  the realization-level form of the capability monotonicity `ChannelUC.mono`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open scoped ENNReal

/-! ## Section 1: Opaque-Leak Composition -/

/-- **Opaque-leak realization composition.** A realization from `cap_weak` to
    `cap_strong` over an opaque-leak spec `⟨hon, out, leak, leak, view⟩` and a
    downstream `UCEmulates` obligation over the same spec compose to a
    `ChannelRealization` from `cap_weak` to `cap_strong` at the summed bound. The
    capability order `cap_strong ≤ cap_weak` is carried on the composed result.

    This is the opaque-leak analogue of `channelUC_of_realization`: the wire type
    `leak` is opaque, with the leakage and simulator interfaces the same type, so
    the composition is `UCEmulates_trans` (the `leak = sim_if` specialization of
    `UCEmulates_trans_hetero`). -/
theorem channelUC_of_realization_opaque {cap_weak cap_strong : ChannelCap}
    {hon out leak view : Type} {ε₁ ε₂ : ℝ≥0∞}
    {real strong F : hon → SPComp (out ⊕ leak)}
    (hR : ChannelRealization cap_weak cap_strong ε₁
            ⟨hon, out, leak, leak, view⟩ real strong)
    (hDown : UCEmulates ε₂ ⟨hon, out, leak, leak, view⟩ strong F) :
    ChannelRealization cap_weak cap_strong (ε₁ + ε₂)
      ⟨hon, out, leak, leak, view⟩ real F :=
  ⟨hR.1, UCEmulates_trans hR.2 hDown⟩

/-- A realization from `cap_weak` is also a realization from any weaker source
    channel `cap_weaker` (more adversary powers, `cap_weak ≤ cap_weaker`): the
    capability order composes by transitivity. This is the realization-level form
    of `ChannelUC.mono`, which weakens the channel a protocol is secure from. -/
theorem ChannelRealization.weaken_source {cap_weak cap_weaker cap_strong : ChannelCap}
    (hle : cap_weak ≤ cap_weaker) {ε : ℝ≥0∞} {spec : UCSpec}
    {real : spec.hon → SPComp (spec.out ⊕ spec.leak)}
    {strong : spec.hon → SPComp (spec.out ⊕ spec.sim_if)}
    (hR : ChannelRealization cap_weak cap_strong ε spec real strong) :
    ChannelRealization cap_weaker cap_strong ε spec real strong :=
  ⟨le_trans hR.1 hle, hR.2⟩

end CatCrypt.Crypto.Choreography
