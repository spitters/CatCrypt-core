/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.ChannelCap
public import CatCryptCore.Crypto.Choreography.OTP
public import CatCryptCore.Crypto.SecureChannel.SC
public import CatCryptCore.Crypto.SecureChannel.KEtoSC

/-!
# Capability-Annotated Channels for Choreographies

The broadcast choreography framework (`Choreography/Basic.lean`, `EPP.lean`) is a
synchronous authenticated-reliable model: the adversary observes broadcast values
(the leak `.inr` interface) but cannot block or corrupt them. This file annotates
each communication with a **capability** naming the adversary's powers on the wire,
and gives the adversary a network handler realizing exactly that capability,
composed with the existing `choreoHandler`.

## Capability

The capability `ChannelCap` (a triple `⟨read, drop, tamper⟩` of adversary powers),
the named levels `insecure` / `auth` / `secure` (F_NET / F_AUTH / F_SC), the
capability order and the wire observation `ChannelCap.wireLeak` are defined in
`CatCryptCore/Crypto/ChannelCap.lean`.

## Network handler

* `NetOp` — the wire operations an active adversary may apply to a message.
* `ChannelCap.permits` — which operations a capability allows.
* `netHandler` — the per-capability wire observation composed with `choreoHandler`.

Drop / delay / reorder is the adversarial delivery schedule of
`Choreography.Session.AsyncBlockConsistency`: an `AStep` that leaves an `arecv`
unscheduled models a delayed or dropped message. `permits` gates that power; the
schedule semantics are those of that module.

## OTP at two capability levels

* `otp_uc_auth` — the capture-only EPP proof discharges the `auth`-level obligation.
* `otp_insecure_extends_auth` — the `insecure` annotation permits tampering that
  `auth` forbids, with `auth < insecure` in the capability order.

## Connection to F_SC

* `secure_netHandler_eq_sc_ideal` — the `secure` capability's wire observation
  equals the ideal leak of `SecureChannel.SC`'s F_SC.
* `KEtoSC.ke_aead_to_sc` upgrades an authenticated channel to F_SC at
  `ε_ke + ε_aead`, the realization moving up the lattice; it is packaged as a
  channel realization by `channelRealization_auth_secure`
  (`Choreography/ChannelCapUC.lean`).

## References

* Canetti, Krawczyk. *Universally Composable Notions of Key Exchange and Secure
  Channels*. Eurocrypt 2002.
* Acay, Gancher, Recto, Myers. *Secure Synthesis of Distributed Cryptographic
  Applications*. CSF 2024.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open UCMonad.ITreeNUC UCMonad.StateTITreeN
open CatCrypt.Crypto.Choreography.OTP
open CatCrypt.Examples.OTP_UC
open CatCrypt.Crypto.SecureChannel.SC
open scoped ENNReal

/-! ## Section 1: The Network Handler

The capability `ChannelCap`, its order and `ChannelCap.wireLeak` are defined in
`CatCryptCore/Crypto/ChannelCap.lean`. -/

/-- Wire operations an active network adversary may apply to a message in
    transit.

    - `deliver`: forward the message unchanged.
    - `read`: forward it unchanged and copy the plaintext to the adversary.
    - `drop`: withhold the message (delay or drop).
    - `tamper m'`: forward `m'` in place of the original. -/
inductive NetOp (Val : Type) where
  /-- Forward the message unchanged. -/
  | deliver : NetOp Val
  /-- Forward unchanged and read the plaintext. -/
  | read : NetOp Val
  /-- Withhold the message. -/
  | drop : NetOp Val
  /-- Forward a replacement message. -/
  | tamper : Val → NetOp Val

/-- The message the receiver obtains after the adversary applies `op`
    (`none` = withheld). -/
def NetOp.deliverOutcome {Val : Type} (m : Val) : NetOp Val → Option Val
  | .deliver => some m
  | .read => some m
  | .drop => none
  | .tamper m' => some m'

/-- Whether capability `cap` permits wire operation `op`. `deliver` is always
    permitted; `read` / `drop` / `tamper` require the matching capability bit. -/
def ChannelCap.permits (cap : ChannelCap) {Val : Type} : NetOp Val → Prop
  | .deliver => True
  | .read => cap.read = true
  | .drop => cap.drop = true
  | .tamper _ => cap.tamper = true

/-- A stronger channel permits fewer operations: every operation permitted by
    `c₁` is permitted by any `c₂` above it in the capability order. -/
theorem permits_mono {Val : Type} {c₁ c₂ : ChannelCap} (hle : c₁ ≤ c₂)
    {op : NetOp Val} (h : c₁.permits op) : c₂.permits op := by
  obtain ⟨hr, hd, ht⟩ := hle
  cases op with
  | deliver => trivial
  | read => exact hr h
  | drop => exact hd h
  | tamper _ => exact ht h

/-- The per-capability wire observation composed with the choreography's
    round-barrier handler: `choreoHandler` acknowledges the round, and the wire
    reveals to the adversary exactly what `cap` permits. -/
noncomputable def netHandler {Val Leak : Type} (cap : ChannelCap) (ℓ : Val → Leak)
    (m : Val) : SPComp (Val ⊕ Leak) :=
  SPComp.bind (choreoHandler .round) (fun _ => SPComp.pure (cap.wireLeak ℓ m))

/-- `netHandler` reduces to the pure wire observation (the round handler is a
    no-op acknowledgement). -/
theorem netHandler_eq {Val Leak : Type} (cap : ChannelCap) (ℓ : Val → Leak)
    (m : Val) :
    netHandler cap ℓ m = SPComp.pure (cap.wireLeak ℓ m) := by
  simp only [netHandler, choreoHandler, SPComp.pure_bind]

/-! ## Section 2: One Protocol at Two Capability Levels

The One-Time Pad choreography (`Choreography/OTP.lean`) is stated at the `auth`
and `insecure` annotations. The capture-only EPP proof already discharges the
`auth` obligation; the `insecure` annotation exposes tampering that `auth`
forbids, so the attacker model — and hence the obligation — changes. -/

/-- The `auth`-level OTP obligation: the ITreeN-projected OTP UC-emulates the
    ideal at distance `0`. This is the capture-only model — the adversary reads
    and may drop, but cannot tamper — discharged by the existing EPP proof.
    At `choreoHandler`, which answers the one event round by `pure ()`, this is projection
    correctness: the projection at one party has the joint distribution of the choreography; it
    has no network adversary. The network statement is the SUC route (`Choreography/SUCtoUC.lean`).
    (composition plumbing) -/
theorem otp_uc_auth (m : Bool) (n : Nat) (party : Party otpCfg) :
    UCEmulatesConcurrent choreoHandler n 0
      (fun () => (otpChor m).projectITreeN party n)
      (fun () => embedSPComp n (otpIdeal m)) :=
  otp_epp_uc m n party

/-- Under both `auth` and `insecure` the OTP ciphertext is read off the wire in
    full (`read = true`). -/
theorem otp_auth_reveals_ciphertext (c : Bool) :
    ChannelCap.auth.wireLeak id c = Sum.inl c := rfl

/-- Under the `insecure` capability the wire leaks the ciphertext `c` unchanged. -/
theorem otp_insecure_reveals_ciphertext (c : Bool) :
    ChannelCap.insecure.wireLeak id c = Sum.inl c := rfl

/-- The `insecure` annotation permits tampering the OTP ciphertext. -/
theorem otp_insecure_permits_tamper (c : Bool) :
    ChannelCap.insecure.permits (NetOp.tamper c) := rfl

/-- The `auth` annotation forbids tampering. -/
theorem otp_auth_forbids_tamper (c : Bool) :
    ¬ ChannelCap.auth.permits (NetOp.tamper c) := by
  simp [ChannelCap.permits, ChannelCap.auth]

/-- The `insecure` annotation exposes strictly more adversary power than `auth`:
    `auth < insecure` in the capability order, and `insecure` permits a tampering
    operation that `auth` forbids. -/
theorem otp_insecure_extends_auth :
    ChannelCap.auth < ChannelCap.insecure ∧
    (∀ c : Bool, ChannelCap.insecure.permits (NetOp.tamper c)) ∧
    (∀ c : Bool, ¬ ChannelCap.auth.permits (NetOp.tamper c)) :=
  ⟨auth_lt_insecure, otp_insecure_permits_tamper, otp_auth_forbids_tamper⟩

/-! ## Section 3: Connection to F_SC

The `secure` capability's wire observation is exactly the leakage — no plaintext,
no tampering — which coincides with the ideal leak of F_SC. The existing
`KEtoSC.ke_aead_to_sc` (and its TLS instance `TLSBridge.tls_to_secure_channel`)
is the realization that upgrades an authenticated channel to F_SC, moving up the
capability lattice at cost `ε_ke + ε_aead`. -/

/-- Under `secure`, the adversary observes only the leakage of the message. -/
theorem secure_wireLeak_is_leakage (p : SCParams) (m : p.MsgType) :
    ChannelCap.secure.wireLeak p.leakage m = Sum.inr (p.leakage m) := rfl

/-- The `secure` capability's wire observation equals F_SC's ideal leak (wrapped
    into the adversary channel): `sc_ideal` reveals only `leakage m`, exactly what
    `secure` reveals. -/
theorem secure_netHandler_eq_sc_ideal (p : SCParams) (m : p.MsgType) :
    netHandler ChannelCap.secure p.leakage m
      = SPComp.bind (sc_ideal p m) (fun l => SPComp.pure (Sum.inr l)) := by
  simp only [netHandler_eq, secure_wireLeak_is_leakage, sc_ideal, SPComp.pure_bind]

end CatCrypt.Crypto.Choreography
