/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

import all Init.Data.Repr
public import CatCryptCore.Crypto.Choreography.ChannelCap

/-!
# Protocol-Generic Capability-Annotated UC and Channel Realizations

Building on `Choreography/ChannelCap.lean`, this file states the capability
annotation as a protocol-generic UC obligation and expresses channel
realizations as a UC-composition of that obligation.

## Capability-annotated UC

* `capExposed cap ℓ π` — the wire-message protocol `π` with the adversary
  observation gated by `cap`: the plaintext value if `cap.read`, otherwise only
  the leakage `ℓ`.
* `ChannelUC cap ℓ ε π F` — the UC obligation for a wire-message protocol whose
  adversary observation is `cap`-gated (via `capExposed` / `ChannelCap.wireLeak`),
  generic over the protocol `π` and the ideal channel `F`.
* `ChannelUC.mono` — capability monotonicity: with `secure ≤ auth ≤ insecure`
  (fewer adversary powers is a stronger channel), a protocol secure against a
  more powerful adversary is secure against a weaker one.
* `channelUC_self` — every wire protocol emulates itself at `0`, the simulator
  reproducing the `cap`-gated observation from the ideal wire.

## Channel realizations

* `ChannelRealization cap_weak cap_strong ε spec real strong` — a protocol over
  the weaker channel UC-emulates the stronger-channel functionality at `ε`, with
  `cap_strong ≤ cap_weak` (the realized channel has fewer adversary powers).
* `ChannelRealizationC cap_weak cap_strong spec real strong sim bound` — the
  concrete form: the capability order and `UCConcrete.UCEmulatesCSim` with the
  simulator map `sim` and the per-adversary, per-environment bound `bound`.
* `channelUC_of_realization` — composition: a realization from `cap_weak` to
  `cap_strong` and a `ChannelUC cap_strong` obligation compose to a
  `ChannelUC cap_weak` obligation at the summed bound, via
  `UCEmulates_trans_hetero`. A channel realization is a game-level UC 2-cell;
  it is composed by UC transitivity, the game-level analogue of the monad-level
  `HandlerDiagram.HandlerTwoCell` (whose `uc_transfer` composes monad 2-cells).
* `channelRealization_auth_secure` — the `auth → secure` realization (closing the
  `read` axis) from `KEtoSC.ke_aead_to_sc` at `ε_ke + ε_aead`.
* `channelRealization_insecure_auth_of` — the `insecure → auth` slot (closing the
  `tamper` axis); its crypto witness is a signature-authenticated-channel UC
  emulation of F_AUTH.
* `drop_not_closable` — the `drop` axis stays `true` across every named level, so
  no realization removes it: availability is not a cryptographic property.

## References

* Canetti, Krawczyk. *Universally Composable Notions of Key Exchange and Secure
  Channels*. Eurocrypt 2002.
* Cohen, Lindell, Osborn, Shany. ePrint 2024/1807.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.SecureChannel.SC
open scoped ENNReal

/-! ## Section 1: Capability-Gated Observation -/

/-- The adversary's re-observation of an already-exposed wire value under `cap`:
    a full plaintext `Sum.inl v` is re-gated to `wireLeak cap ℓ v` (kept only if
    `cap.read`), and a leakage `Sum.inr l` is unchanged. -/
def ChannelCap.revealSum (cap : ChannelCap) {Val Leak : Type} (ℓ : Val → Leak) :
    Val ⊕ Leak → Val ⊕ Leak
  | .inl v => cap.wireLeak ℓ v
  | .inr l => .inr l

/-- Re-gating a `cap₂`-exposure by a weaker `cap₁` yields the `cap₁`-exposure:
    the `cap₁` observation is a function of the `cap₂` observation whenever
    `cap₁ ≤ cap₂`. -/
theorem ChannelCap.revealSum_wireLeak {cap₁ cap₂ : ChannelCap} (hle : cap₁ ≤ cap₂)
    {Val Leak : Type} (ℓ : Val → Leak) (v : Val) :
    cap₁.revealSum ℓ (cap₂.wireLeak ℓ v) = cap₁.wireLeak ℓ v := by
  obtain ⟨hr, _, _⟩ := hle
  by_cases h2 : cap₂.read = true <;> by_cases h1 : cap₁.read = true <;>
    simp_all [ChannelCap.wireLeak, ChannelCap.revealSum]

/-! ## Section 2: The Capability-Exposed Protocol -/

/-- The wire-message protocol `π` with its adversary observation gated by `cap`:
    on the wire branch the value `v : Val` is replaced by `wireLeak cap ℓ v`
    (the plaintext if `cap.read`, otherwise the leakage `ℓ v`); the honest output
    branch is untouched. -/
noncomputable def capExposed (cap : ChannelCap) {hon out Val Leak : Type}
    (ℓ : Val → Leak) (π : hon → SPComp (out ⊕ Val)) :
    hon → SPComp (out ⊕ (Val ⊕ Leak)) :=
  fun a => SPComp.bind (π a) (fun r => SPComp.pure (Sum.map id (cap.wireLeak ℓ) r))

/-- Post-composing a `capExposed` protocol with the UC adversary `mapSum` reduces
    to applying the adversary to the `cap`-gated wire observation. -/
theorem capExposed_bindAdv (cap : ChannelCap) {hon out Val Leak view : Type}
    (ℓ : Val → Leak) (π : hon → SPComp (out ⊕ Val))
    (A : (Val ⊕ Leak) → SPComp view) (a : hon) :
    SPComp.bind (capExposed cap ℓ π a) (mapSum SPComp.pure A)
      = SPComp.bind (π a)
          (fun r => mapSum SPComp.pure A (Sum.map id (cap.wireLeak ℓ) r)) := by
  simp only [capExposed, SPComp.bind_assoc, SPComp.pure_bind]

/-! ## Section 3: Capability-Annotated UC -/

/-- The capability-annotated UC obligation for a wire-message protocol.

    `π` and `F` are a real wire protocol and an ideal channel, both emitting a
    value `Val` on the wire. The real world exposes the wire to the adversary
    through `cap` (`capExposed`); the ideal world's simulator sees the raw ideal
    wire. Generic over `π` and `F` — no protocol is fixed. -/
noncomputable def ChannelUC (cap : ChannelCap) {hon out Val Leak view : Type}
    (ℓ : Val → Leak) (ε : ℝ≥0∞)
    (π F : hon → SPComp (out ⊕ Val)) : Prop :=
  UCEmulates ε ⟨hon, out, Val ⊕ Leak, Val, view⟩ (capExposed cap ℓ π) F

/-- **Capability monotonicity.** With `secure ≤ auth ≤ insecure`, a protocol
    secure against a more powerful adversary (`cap₂`) is secure against a weaker
    one (`cap₁`): the `cap₁` observation factors through the `cap₂` observation,
    so any `cap₁`-adversary is a post-processing of a `cap₂`-adversary. -/
theorem ChannelUC.mono {cap₁ cap₂ : ChannelCap} (hle : cap₁ ≤ cap₂)
    {hon out Val Leak view : Type} {ℓ : Val → Leak} {ε : ℝ≥0∞}
    {π F : hon → SPComp (out ⊕ Val)}
    (h : ChannelUC cap₂ (view := view) ℓ ε π F) :
    ChannelUC cap₁ (view := view) ℓ ε π F := by
  intro A
  obtain ⟨S, hS⟩ := h (fun x => A (cap₁.revealSum ℓ x))
  refine ⟨S, ?_⟩
  have hEq : (fun a => SPComp.bind (capExposed cap₁ ℓ π a) (mapSum SPComp.pure A))
      = (fun a => SPComp.bind (capExposed cap₂ ℓ π a)
          (mapSum SPComp.pure (fun x => A (cap₁.revealSum ℓ x)))) := by
    funext a
    rw [capExposed_bindAdv, capExposed_bindAdv]
    congr 1
    funext r
    cases r with
    | inl o => rfl
    | inr v =>
      simp only [Sum.map_inr, mapSum_inr, ChannelCap.revealSum_wireLeak hle]
  rw [hEq]
  exact hS

/-- Every wire protocol UC-emulates itself at distance `0`: the simulator
    reproduces the `cap`-gated adversary observation from the ideal wire value,
    `S = A ∘ wireLeak cap ℓ`. (genuine UC) -/
theorem channelUC_self {cap : ChannelCap} {hon out Val Leak view : Type}
    (ℓ : Val → Leak) (π : hon → SPComp (out ⊕ Val)) :
    ChannelUC cap (view := view) ℓ 0 π π := by
  intro A
  refine ⟨fun v => A (cap.wireLeak ℓ v), ?_⟩
  have hEq : (fun a => SPComp.bind (capExposed cap ℓ π a) (mapSum SPComp.pure A))
      = (fun a => SPComp.bind (π a)
          (mapSum SPComp.pure (fun v => A (cap.wireLeak ℓ v)))) := by
    funext a
    rw [capExposed_bindAdv]
    congr 1
    funext r
    cases r with
    | inl o => rfl
    | inr v => rfl
  rw [hEq]
  exact le_of_eq (sdist_self _)

/-! ## Section 4: Channel Realizations

A channel realization moves up the capability lattice: a protocol over a weaker
channel `cap_weak` (more adversary powers) UC-emulates a stronger-channel
functionality `cap_strong` (fewer powers, `cap_strong ≤ cap_weak`). It is a
game-level UC 2-cell; realizations and `ChannelUC` obligations compose by UC
transitivity, the game-level analogue of the monad-level
`HandlerDiagram.HandlerTwoCell` and its `uc_transfer`. -/

/-- A channel realization: `real` (over the weaker channel `cap_weak`) UC-emulates
    the stronger-channel functionality `strong` at `ε`, with `cap_strong ≤ cap_weak`
    (the realized channel has fewer adversary powers). Generic over the UC
    specification, so a functionality-level UC emulation instantiates it directly. -/
def ChannelRealization (cap_weak cap_strong : ChannelCap) (ε : ℝ≥0∞) (spec : UCSpec)
    (real : spec.hon → SPComp (spec.out ⊕ spec.leak))
    (strong : spec.hon → SPComp (spec.out ⊕ spec.sim_if)) : Prop :=
  cap_strong ≤ cap_weak ∧ UCEmulates ε spec real strong

/-- A UC emulation together with the capability order gives a channel realization. -/
theorem ChannelRealization.of_ucEmulates {cap_weak cap_strong : ChannelCap}
    (hcap : cap_strong ≤ cap_weak) {ε : ℝ≥0∞} {spec : UCSpec}
    {real : spec.hon → SPComp (spec.out ⊕ spec.leak)}
    {strong : spec.hon → SPComp (spec.out ⊕ spec.sim_if)}
    (h : UCEmulates ε spec real strong) :
    ChannelRealization cap_weak cap_strong ε spec real strong :=
  ⟨hcap, h⟩

/-- A concrete channel realization: `real` (over the weaker channel `cap_weak`)
    UC-emulates the stronger-channel functionality `strong` with the simulator map
    `sim`, every environment `Z` distinguishing the runs with adversary `A` with gap
    at most `bound A Z` (`UCConcrete.UCEmulatesCSim`), with `cap_strong ≤ cap_weak`. -/
def ChannelRealizationC (cap_weak cap_strong : ChannelCap) (spec : UCSpec)
    (real : spec.hon → SPComp (spec.out ⊕ spec.leak))
    (strong : spec.hon → SPComp (spec.out ⊕ spec.sim_if))
    (sim : (spec.leak → SPComp spec.view) → (spec.sim_if → SPComp spec.view))
    (bound : (spec.leak → SPComp spec.view) →
      UCConcrete.Env spec.hon (spec.out ⊕ spec.view) → ℝ≥0∞) : Prop :=
  cap_strong ≤ cap_weak ∧ UCConcrete.UCEmulatesCSim spec real strong sim bound

/-- A concrete UC emulation together with the capability order gives a concrete
    channel realization. -/
theorem ChannelRealizationC.of_ucEmulatesCSim {cap_weak cap_strong : ChannelCap}
    (hcap : cap_strong ≤ cap_weak) {spec : UCSpec}
    {real : spec.hon → SPComp (spec.out ⊕ spec.leak)}
    {strong : spec.hon → SPComp (spec.out ⊕ spec.sim_if)}
    {sim : (spec.leak → SPComp spec.view) → (spec.sim_if → SPComp spec.view)}
    {bound : (spec.leak → SPComp spec.view) →
      UCConcrete.Env spec.hon (spec.out ⊕ spec.view) → ℝ≥0∞}
    (h : UCConcrete.UCEmulatesCSim spec real strong sim bound) :
    ChannelRealizationC cap_weak cap_strong spec real strong sim bound :=
  ⟨hcap, h⟩

/-- **Realization composition.** A realization from `cap_weak` to `cap_strong`
    (on the exposed channels) and a `ChannelUC cap_strong` obligation compose to a
    `ChannelUC cap_weak` obligation at the summed bound, via
    `UCEmulates_trans_hetero`. This is the UC-composition through which a
    weaker-channel protocol plus a primitive discharges the stronger-channel
    obligation. -/
theorem channelUC_of_realization {cap_weak cap_strong : ChannelCap}
    {hon out Val Leak view : Type} {ℓ : Val → Leak} {ε₁ ε₂ : ℝ≥0∞}
    {π_real π_hybrid F : hon → SPComp (out ⊕ Val)}
    (hR : ChannelRealization cap_weak cap_strong ε₁
            ⟨hon, out, Val ⊕ Leak, Val ⊕ Leak, view⟩
            (capExposed cap_weak ℓ π_real) (capExposed cap_strong ℓ π_hybrid))
    (hUC : ChannelUC cap_strong (view := view) ℓ ε₂ π_hybrid F) :
    ChannelUC cap_weak (view := view) ℓ (ε₁ + ε₂) π_real F :=
  UCEmulates_trans_hetero hR.2 hUC

/-! ## Section 5: Realizations at the Crypto-Closable Axes -/

/-- **`auth → secure`** (closing the `read` axis). The KE + AEAD composition
    `KEtoSC.ke_aead_to_sc` upgrades an authenticated channel to F_SC at
    `ε_ke + ε_aead`, realizing the stronger `secure` channel from the weaker
    `auth` channel; both hops are hypotheses. -/
theorem channelRealization_auth_secure (sp : SCParams) (V : Type)
    (ε_ke ε_aead : ℝ≥0∞)
    (π_composed π_hybrid F_sc : sp.MsgType → SPComp (Unit ⊕ sp.LeakType))
    (hKE : UCEmulates ε_ke
      (CatCrypt.Crypto.SecureChannel.KEtoSC.ke_aead_spec sp V) π_composed π_hybrid)
    (hAEAD : UCEmulates ε_aead
      (CatCrypt.Crypto.SecureChannel.KEtoSC.ke_aead_spec sp V) π_hybrid F_sc) :
    ChannelRealization ChannelCap.auth ChannelCap.secure (ε_ke + ε_aead)
      (CatCrypt.Crypto.SecureChannel.KEtoSC.ke_aead_spec sp V) π_composed F_sc :=
  ⟨secure_le_auth,
    CatCrypt.Crypto.SecureChannel.KEtoSC.ke_aead_to_sc sp V ε_ke ε_aead
      π_composed π_hybrid F_sc hKE hAEAD⟩

/-- **`insecure → auth`** (closing the `tamper` axis). Given a UC emulation of
    F_AUTH by a signature-authenticated channel, this is the `insecure → auth`
    realization. The witness `h` is the signature route: a signed-message
    channel UC-emulates F_AUTH at distance `0` on the message-delivery interface
    (`ChannelCapAuthDelivery.signature_channel_realization_delivery`); the
    authenticity granularity, at the forgery advantages, is
    `ChannelCapAuthFromSig.signature_channel_realization`. -/
theorem channelRealization_insecure_auth_of {ε : ℝ≥0∞} {spec : UCSpec}
    {π_signed : spec.hon → SPComp (spec.out ⊕ spec.leak)}
    {F_auth : spec.hon → SPComp (spec.out ⊕ spec.sim_if)}
    (h : UCEmulates ε spec π_signed F_auth) :
    ChannelRealization ChannelCap.insecure ChannelCap.auth ε spec π_signed F_auth :=
  ⟨auth_le_insecure, h⟩

/-! ## Section 6: The `drop` Axis Is Not Closable

The `read` axis is closed by the `auth → secure` realization and the `tamper`
axis by `insecure → auth`; the `drop` axis is closed by neither. Every named
level keeps `drop = true`, so no realization removes it — availability is not a
cryptographic property. -/

/-- The `read` axis is closable: `auth` reads the wire, the stronger `secure`
    does not. -/
theorem read_closable :
    ChannelCap.auth.read = true ∧ ChannelCap.secure.read = false := by decide

/-- The `tamper` axis is closable: `insecure` tampers, the stronger `auth` does
    not. -/
theorem tamper_closable :
    ChannelCap.insecure.tamper = true ∧ ChannelCap.auth.tamper = false := by decide

/-- The `drop` axis stays `true` across every named level, so no realization
    between named channels lowers it from `true` to `false`. -/
theorem drop_not_closable :
    ∀ c ∈ [ChannelCap.insecure, ChannelCap.auth, ChannelCap.secure],
      c.drop = true := by decide

/-- A named stronger channel of any realization keeps `drop = true`: the realized
    channel never removes the adversary's ability to drop. -/
theorem named_realization_keeps_drop {cap_strong : ChannelCap}
    (h : cap_strong = ChannelCap.insecure ∨ cap_strong = ChannelCap.auth
       ∨ cap_strong = ChannelCap.secure) :
    cap_strong.drop = true := by
  rcases h with h | h | h <;> subst h <;> rfl

end CatCrypt.Crypto.Choreography
