/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.ChannelCapUC
public import CatCryptCore.Crypto.UCMonad.ITreeNCompose
public import CatCryptCore.Crypto.UCMonad.ITreeNKCompose

/-!
# Capability-Annotated Concurrent Channel Realizations

The `ChannelRealization` machinery of `Choreography/ChannelCapUC.lean` is stated
over the one-shot `UCEmulates`. This file states the concurrent analogue over the
interactive `UCEmulatesConcurrent` (round-structured ITreeN UC), so an interactive
UC emulation packages directly as a capability-annotated channel realization.

## Concurrent realizations

* `ChannelRealizationITree cap_weak cap_strong handler n ε real strong` — a
  protocol `real` over the weaker channel `cap_weak` concurrently UC-emulates the
  stronger-channel functionality `strong` at `ε`, with `cap_strong ≤ cap_weak`
  (the realized channel has fewer adversary powers).
* `ChannelRealizationITreeK` — the Kantorovich-metric variant, over
  `UCEmulatesConcurrentK`.
* `ChannelRealizationITree.of_uc` / `ChannelRealizationITreeK.of_uc` — the
  packaging constructor from a concurrent UC emulation and the capability order.
* `channelUC_of_realization_itree` / `channelUC_of_realization_itreeK` —
  composition: a realization from `cap_weak` to `cap_strong` and a downstream
  concurrent UC emulation of a functionality `F` by `strong` compose to a
  realization from `cap_weak` to `cap_strong` of `F`, at the summed bound, via
  `UCEmulatesConcurrent_trans` / `UCEmulatesConcurrentK_trans`.
* `ChannelRealizationITree.weaken_source` — capability monotonicity: a realization
  from `cap_weak` is a realization from any weaker source channel.

## DH+OTP

The DH+OTP realization of the secure channel is the IPDL theorem
`DH.otpReal_realizesSim_sec` (`SecureSynthesis/IPDL/ChanOTP.lean`; its concrete UC form
is `EasyUC.DHOTPComparison.dhOTP_uc_secure`). The interaction-tree statements formerly here
assumed a bound on the statistical distance of the DDH hop and were removed with it.

## References

* Canetti. *Universally Composable Security*. FOCS 2001.
* Canetti, Stoughton, Varia. *EasyUC*. CSF 2019.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open UCMonad.ITreeNUC
open scoped ENNReal

/-! ## Section 1: Concurrent Channel Realizations -/

/-- A concurrent channel realization: the depth-`n` truncation of `real` (over the weaker channel
    `cap_weak`) emulates that of the stronger-channel functionality `strong` at `ε` under the
    handler, with a simulator of depth `n`, and `cap_strong ≤ cap_weak` (the realized channel has
    fewer adversary powers). Generic over the interactive protocol, event signature, and round
    count. This compares the two worlds at equal step counts, so it is a bounded-depth relation,
    not UC emulation in Canetti's sense (ePrint 2000/067, §3.3.4). -/
def ChannelRealizationITree {E : EventSig}
    (cap_weak cap_strong : ChannelCap)
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (n : Nat) (ε : ℝ≥0∞) {hon out leak view : Type}
    (real : hon → ITreeN n E (out ⊕ leak))
    (strong : hon → ITreeN n E (out ⊕ view)) : Prop :=
  cap_strong ≤ cap_weak ∧ UCEmulatesConcurrent handler n ε real strong

/-- A concurrent UC emulation together with the capability order gives a
    concurrent channel realization. -/
theorem ChannelRealizationITree.of_uc {E : EventSig}
    {cap_weak cap_strong : ChannelCap}
    (hcap : cap_strong ≤ cap_weak)
    {handler : ∀ e : E.Event, SPComp (E.Resp e)}
    {n : Nat} {ε : ℝ≥0∞} {hon out leak view : Type}
    {real : hon → ITreeN n E (out ⊕ leak)}
    {strong : hon → ITreeN n E (out ⊕ view)}
    (h : UCEmulatesConcurrent handler n ε real strong) :
    ChannelRealizationITree cap_weak cap_strong handler n ε real strong :=
  ⟨hcap, h⟩

/-- **Realization composition.** A realization from `cap_weak` to `cap_strong`
    and a downstream concurrent UC emulation of `F` by `strong` compose to a
    realization from `cap_weak` to `cap_strong` of `F`, at the summed bound, via
    `UCEmulatesConcurrent_trans`. -/
theorem channelUC_of_realization_itree {E : EventSig}
    {cap_weak cap_strong : ChannelCap}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)}
    {n : Nat} {ε₁ ε₂ : ℝ≥0∞} {hon out leak₁ leak₂ view₂ : Type}
    {real : hon → ITreeN n E (out ⊕ leak₁)}
    {strong : hon → ITreeN n E (out ⊕ leak₂)}
    {F : hon → ITreeN n E (out ⊕ view₂)}
    (hR : ChannelRealizationITree cap_weak cap_strong handler n ε₁ real strong)
    (hUC : UCEmulatesConcurrent handler n ε₂ strong F) :
    ChannelRealizationITree cap_weak cap_strong handler n (ε₁ + ε₂) real F :=
  ⟨hR.1, UCEmulatesConcurrent_trans handler n hR.2 hUC⟩

/-- A realization from `cap_weak` is also a realization from any weaker source
    channel `cap_weaker` (more adversary powers, `cap_weak ≤ cap_weaker`): the
    capability order composes by transitivity. -/
theorem ChannelRealizationITree.weaken_source {E : EventSig}
    {cap_weak cap_weaker cap_strong : ChannelCap}
    (hle : cap_weak ≤ cap_weaker)
    {handler : ∀ e : E.Event, SPComp (E.Resp e)}
    {n : Nat} {ε : ℝ≥0∞} {hon out leak view : Type}
    {real : hon → ITreeN n E (out ⊕ leak)}
    {strong : hon → ITreeN n E (out ⊕ view)}
    (hR : ChannelRealizationITree cap_weak cap_strong handler n ε real strong) :
    ChannelRealizationITree cap_weaker cap_strong handler n ε real strong :=
  ⟨le_trans hR.1 hle, hR.2⟩

/-! ## Section 2: Kantorovich-Metric Concurrent Realizations -/

/-- The Kantorovich-metric variant of `ChannelRealizationITree`, over
    `UCEmulatesConcurrentK`: emulation of depth-`n` truncations with a simulator of depth `n`,
    a bounded-depth relation at equal step counts, not UC emulation in Canetti's sense
    (ePrint 2000/067, §3.3.4). -/
def ChannelRealizationITreeK {E : EventSig}
    (cap_weak cap_strong : ChannelCap)
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (n : Nat) (ε : ℝ≥0∞) {hon out leak view : Type}
    (real : hon → ITreeN n E (out ⊕ leak))
    (strong : hon → ITreeN n E (out ⊕ view)) : Prop :=
  cap_strong ≤ cap_weak ∧ UCEmulatesConcurrentK handler n ε real strong

/-- A Kantorovich concurrent UC emulation with the capability order gives a
    Kantorovich concurrent channel realization. -/
theorem ChannelRealizationITreeK.of_uc {E : EventSig}
    {cap_weak cap_strong : ChannelCap}
    (hcap : cap_strong ≤ cap_weak)
    {handler : ∀ e : E.Event, SPComp (E.Resp e)}
    {n : Nat} {ε : ℝ≥0∞} {hon out leak view : Type}
    {real : hon → ITreeN n E (out ⊕ leak)}
    {strong : hon → ITreeN n E (out ⊕ view)}
    (h : UCEmulatesConcurrentK handler n ε real strong) :
    ChannelRealizationITreeK cap_weak cap_strong handler n ε real strong :=
  ⟨hcap, h⟩

/-- Realization composition for the Kantorovich variant, via
    `UCEmulatesConcurrentK_trans`. -/
theorem channelUC_of_realization_itreeK {E : EventSig}
    {cap_weak cap_strong : ChannelCap}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)}
    {n : Nat} {ε₁ ε₂ : ℝ≥0∞} {hon out leak₁ leak₂ view₂ : Type}
    {real : hon → ITreeN n E (out ⊕ leak₁)}
    {strong : hon → ITreeN n E (out ⊕ leak₂)}
    {F : hon → ITreeN n E (out ⊕ view₂)}
    (hR : ChannelRealizationITreeK cap_weak cap_strong handler n ε₁ real strong)
    (hUC : UCEmulatesConcurrentK handler n ε₂ strong F) :
    ChannelRealizationITreeK cap_weak cap_strong handler n (ε₁ + ε₂) real F :=
  ⟨hR.1, UCEmulatesConcurrentK_trans handler n hR.2 hUC⟩

end CatCrypt.Crypto.Choreography
