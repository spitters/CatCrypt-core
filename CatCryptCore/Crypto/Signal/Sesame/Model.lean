/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Sesame: Signal at the level of users

Signal authenticates identity keys; its users are authenticated by Sesame, the session-management
layer above the key level (Marlinspike and Perrin, "The Sesame Algorithm", 2017). Blanchet,
Fromherz, Jacomme, Lipp and Mera ("CV2F*: Combining CryptoVerif and F* for Proving Security of
Protocol Implementations", HAL hal-05741445, 2026, section 5) state the authentication of users
over a CryptoVerif model of the key level and an F* model of Sesame, and find that it fails for
Sesame over a key-level protocol; it holds for two fixes. This module is the model and the design
note of that layer; `CatCrypt.Crypto.Signal.Sesame.FixA` and `CatCrypt.Crypto.Signal.Sesame.FixB`
prove the two fixes.

## Design note

**Key level.** A key-level protocol (`KeyProto`) has traces of key-level events (`KEv`): an honest
send `send spk rpk p` of the payload `p` from the identity key `spk` to `rpk`, a receipt
`recv rpk spk p`, and the corruption `corrupt k` of a key. Its authentication is a structure
field (`KeyProto.corresp`), the shape of the axiom `corresp_Recv1` of the paper: a receipt
`recv rpk spk p` in a trace comes with `send spk rpk p` in the trace or with `corrupt spk`
(`KCorr`). The probabilistic form of a key-level protocol is the same condition read with a
failure probability (`keyFail`).

**Sesame.** A configuration (`Config`) gives the users `U`, the devices `D`, the owner of each
device and its identity key; distinct devices have distinct identity keys. The directory is the
adversary's: a registration `reg u k` adds any key `k` to the keys of any user `u`, the keys of
honest devices of other users included. A Sesame trace (`SEv`) interleaves registrations, the
user-level events `SendL suid ruids msg` (`sendL`), `Recv ruid suid msg` (`recvU`) and
`Corrupt suid` (`corruptU`), and the key-level events (`key`). The runs (`Run`) are generated
step by step:

* `sendL`: a user sends `msg` to the list `ruids`;
* `keySend`: for an earlier `sendL (owner d) ruids msg`, a recipient `r ∈ ruids` and a key `k`
  registered for `r`, the device `d` sends the payload `W.enc (owner d) r msg` from its key to `k`;
* `keyRecv`: the key level delivers a payload `p` from `spk` to `rpk` (the key-level protocol
  constrains these, through the projection of the trace);
* `recvU`: at an earlier receipt `recv (key d) spk p`, for a user `s` with `spk` registered and an
  acceptance `W.dec (owner d) s p = some msg`, Sesame of `d` emits `Recv (owner d) s msg`;
* `corruptU`, `corruptDev`, `corruptAdv`: the corruption of a user, of the key of a device of a
  corrupted user, and of a key of no device (the adversary's own keys).

The wire format `Wire` is the only parameter that distinguishes the protocols: plain Sesame sends
the message itself and accepts every payload; fix A (`FixA.wireA`) prepends the sender and the
receiver user identifiers to the plaintext and the receiver checks them; fix B (`FixB.wireB`, the
fix of libsignal, commits 98794de and 81afdfe) puts both identifiers in the associated data of
the AEAD, which the key-level correspondence binds together with the plaintext. A Sesame run over
a key-level protocol (`SesameOver`) is a run whose projection to the key level (`keyProj`) is a
trace of that protocol.

**The target** (paper, section 5.3; `UserCorr`): for all `ruid suid msg`, `Recv ruid suid msg` in
the trace and `auth_uid_pk suid` imply `SendL suid ruids msg` with `ruid ∈ ruids`, or
`Corrupt suid`. Here `auth_uid_pk suid` (`AuthUid`) says that the keys registered for `suid` are
identity keys of devices of `suid`: the receiver has verified the safety number of `suid`. The map
from the F* statement to ours: their trace is our list of events, newest first; their events
`SendL`, `Recv`, `Corrupt` are `SEv.sendL`, `SEv.recvU`, `SEv.corruptU`; their key-level events
and `corresp_Recv1` (`Recv rpk spk m ∧ Honest spk → Send spk rpk m ∨ Corrupt spk`) are
`KEv.recv`, `KEv.send`, `KEv.corrupt` and `KCorr`, with `Honest spk` read as the absence of
`corrupt spk`. Their probabilistic CryptoVerif bound is our `keyFail`: the user-level failure
probability is at most the key-level one (`FixA.userFail_le_keyFail`).

The target does not hold for plain Sesame, since a user may register another user's identity
key; this file and its companions state only the positive results.

## References

* M. Marlinspike, T. Perrin, "The Sesame Algorithm: Session Management for Asynchronous Message
  Encryption", Signal specification, 2017: the session-management layer modelled here.
* B. Blanchet, C. Fromherz, C. Jacomme, B. Lipp, M. Mera, "CV2F*: Combining CryptoVerif and F*
  for Proving Security of Protocol Implementations", HAL hal-05741445, 2026, section 5 and
  section 5.3: the authentication of users and its two fixes.
* The Double Ratchet of Signal (J. Alwen, S. Coretti, Y. Dodis, EUROCRYPT 2019) is a key-level
  protocol of this model; its numbered statements are cited in
  `CatCrypt.Crypto.Messaging.ACD19.Definitions`.

## Main results

* `KEv`, `KCorr`, `KeyProto` — key-level events, the key-level correspondence `corresp_Recv1`,
  and a key-level protocol with its correspondence as a structure field.
* `Config`, `SEv`, `Wire`, `Run` — the Sesame configuration, its events, the wire format of the
  payloads and the runs of Sesame over a directory of the adversary's choosing.
* `keyProj`, `SesameOver` — the key-level projection of a Sesame trace and the runs of Sesame over
  a key-level protocol.
* `AuthUid`, `UserCorr` — `auth_uid_pk` and the user-level correspondence of section 5.3.
* `Run.recvU_inv`, `Run.keySend_inv`, `Run.keyCorrupt_inv` — the inversions of a run at a
  receipt of a user, an honest key-level send and a key-level corruption.
* `keyFail`, `userFail` — the failure probabilities of the two correspondences over a
  distribution of traces.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Signal.Sesame

/-- **Key-level events**: an honest send of the payload `p` from the identity key `s` to `r`, a
receipt at `r` of `p` from `s`, and the corruption of a key. -/
inductive KEv (K P : Type) where
  /-- `send s r p`: the key `s` sends `p` to `r`. -/
  | send (s r : K) (p : P)
  /-- `recv r s p`: the key `r` receives `p` from `s`. -/
  | recv (r s : K) (p : P)
  /-- `corrupt k`: the key `k` is corrupted. -/
  | corrupt (k : K)
  deriving DecidableEq

/-- **The key-level correspondence** (`corresp_Recv1` of CV2F*, section 5): every receipt
`recv r s p` in the trace comes with the send `send s r p` in the trace or with the corruption of
`s`. -/
def KCorr {K P : Type} (tr : List (KEv K P)) : Prop :=
  ∀ r s p, KEv.recv r s p ∈ tr → KEv.send s r p ∈ tr ∨ KEv.corrupt s ∈ tr

/-- **A key-level protocol**: its traces and, as a field, its key-level correspondence. -/
structure KeyProto (K P : Type) where
  /-- The traces of the protocol. -/
  Trace : List (KEv K P) → Prop
  /-- Every trace satisfies the key-level correspondence. -/
  corresp : ∀ tr, Trace tr → KCorr tr

/-- **A Sesame configuration**: the owner and the identity key of each device; distinct devices
have distinct identity keys. -/
structure Config (U D K : Type) where
  /-- The user that owns a device. -/
  owner : D → U
  /-- The identity key of a device. -/
  key : D → K
  /-- Distinct devices have distinct identity keys. -/
  key_injective : Function.Injective key

/-- **Sesame events**: directory registrations, the user-level events `SendL`, `Recv` and
`Corrupt`, and the key-level events. -/
inductive SEv (U K P M : Type) where
  /-- `reg u k`: the adversary registers the key `k` for the user `u` in the directory. -/
  | reg (u : U) (k : K)
  /-- `SendL s rs m`: the user `s` sends `m` to the users `rs`. -/
  | sendL (s : U) (rs : List U) (m : M)
  /-- `Recv r s m`: the user `r` receives `m` from the user `s`. -/
  | recvU (r s : U) (m : M)
  /-- `Corrupt u`: the user `u` is corrupted. -/
  | corruptU (u : U)
  /-- A key-level event. -/
  | key (e : KEv K P)

/-- **The wire format** of Sesame: the payload a device of `s` sends for the message `m` to the
user `r` (`enc s r m`), and the message a device of `r` accepts from a payload received from a
key registered for `s` (`dec r s p`). -/
structure Wire (U P M : Type) where
  /-- The payload of `m` from `s` to `r`. -/
  enc : U → U → M → P
  /-- The message accepted by `r` from `s` in the payload, if any. -/
  dec : U → U → P → Option M

variable {U D K P M : Type}

/-- **The runs of Sesame** at the configuration `cfg` and the wire format `W`, newest event
first. The directory is the set of registrations in the trace, of the adversary's choosing; the
key-level receipts are unconstrained here and constrained by a key-level protocol in
`SesameOver`. -/
inductive Run (cfg : Config U D K) (W : Wire U P M) : List (SEv U K P M) → Prop where
  /-- The empty run. -/
  | nil : Run cfg W []
  /-- The adversary registers any key for any user. -/
  | reg (u : U) (k : K) {tr : List (SEv U K P M)} : Run cfg W tr → Run cfg W (.reg u k :: tr)
  /-- A user sends a message to a list of users. -/
  | sendL (s : U) (rs : List U) (m : M) {tr : List (SEv U K P M)} :
      Run cfg W tr → Run cfg W (.sendL s rs m :: tr)
  /-- A device of the sender sends the payload to a key registered for a recipient. -/
  | keySend (d : D) (r : U) (rs : List U) (m : M) (k : K) {tr : List (SEv U K P M)} :
      Run cfg W tr → SEv.sendL (cfg.owner d) rs m ∈ tr → r ∈ rs → SEv.reg r k ∈ tr →
      Run cfg W (.key (.send (cfg.key d) k (W.enc (cfg.owner d) r m)) :: tr)
  /-- The key level delivers a payload. -/
  | keyRecv (r s : K) (p : P) {tr : List (SEv U K P M)} :
      Run cfg W tr → Run cfg W (.key (.recv r s p) :: tr)
  /-- Sesame of a device accepts a received payload from a user with the sender's key
  registered. -/
  | recvU (d : D) (s : U) (spk : K) (p : P) (m : M) {tr : List (SEv U K P M)} :
      Run cfg W tr → SEv.key (.recv (cfg.key d) spk p) ∈ tr → SEv.reg s spk ∈ tr →
      W.dec (cfg.owner d) s p = some m → Run cfg W (.recvU (cfg.owner d) s m :: tr)
  /-- The adversary corrupts a user. -/
  | corruptU (u : U) {tr : List (SEv U K P M)} : Run cfg W tr → Run cfg W (.corruptU u :: tr)
  /-- The key of a device of a corrupted user is corrupted. -/
  | corruptDev (d : D) {tr : List (SEv U K P M)} :
      Run cfg W tr → SEv.corruptU (cfg.owner d) ∈ tr →
      Run cfg W (.key (.corrupt (cfg.key d)) :: tr)
  /-- A key of no device, the adversary's own, is corrupted. -/
  | corruptAdv (k : K) {tr : List (SEv U K P M)} :
      Run cfg W tr → (∀ d, cfg.key d ≠ k) → Run cfg W (.key (.corrupt k) :: tr)

/-- The key-level event of a Sesame event, if any. -/
def SEv.keyEv : SEv U K P M → Option (KEv K P)
  | .key e => some e
  | _ => none

/-- **The key-level projection** of a Sesame trace. -/
def keyProj (tr : List (SEv U K P M)) : List (KEv K P) := tr.filterMap SEv.keyEv

theorem mem_keyProj {tr : List (SEv U K P M)} {e : KEv K P} :
    e ∈ keyProj tr ↔ SEv.key e ∈ tr := by
  simp only [keyProj, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, he⟩
    cases a <;> simp_all [SEv.keyEv]
  · intro h
    exact ⟨_, h, rfl⟩

/-- **Sesame over a key-level protocol**: a run of Sesame whose key-level projection is a trace
of the protocol. -/
def SesameOver (cfg : Config U D K) (W : Wire U P M) (KP : KeyProto K P)
    (tr : List (SEv U K P M)) : Prop :=
  Run cfg W tr ∧ KP.Trace (keyProj tr)

/-- **`auth_uid_pk suid`**: every key registered for `s` in the trace is the identity key of a
device of `s`. -/
def AuthUid (cfg : Config U D K) (tr : List (SEv U K P M)) (s : U) : Prop :=
  ∀ k, SEv.reg s k ∈ tr → ∃ d, cfg.owner d = s ∧ cfg.key d = k

/-- **The user-level correspondence** (CV2F*, section 5.3): `Recv r s m` in the trace and
`auth_uid_pk s` imply `SendL s rs m` in the trace with `r ∈ rs`, or `Corrupt s`. -/
def UserCorr (cfg : Config U D K) (tr : List (SEv U K P M)) : Prop :=
  ∀ r s m, SEv.recvU r s m ∈ tr → AuthUid cfg tr s →
    (∃ rs, SEv.sendL s rs m ∈ tr ∧ r ∈ rs) ∨ SEv.corruptU s ∈ tr

namespace Run

variable {cfg : Config U D K} {W : Wire U P M}

/-- **Inversion at a receipt of a user**: `Recv r s m` in a run comes from a device `d` of `r`
that received a payload `p` from a key `spk` registered for `s`, and accepted `m` from it. -/
theorem recvU_inv {tr : List (SEv U K P M)} (h : Run cfg W tr) {r s : U} {m : M}
    (hm : SEv.recvU r s m ∈ tr) :
    ∃ d spk p, cfg.owner d = r ∧ SEv.key (.recv (cfg.key d) spk p) ∈ tr ∧
      SEv.reg s spk ∈ tr ∧ W.dec r s p = some m := by
  induction h with
  | nil => simp at hm
  | reg _ _ _ ih | sendL _ _ _ _ ih | keySend _ _ _ _ _ _ _ _ _ ih | keyRecv _ _ _ _ ih
  | corruptU _ _ ih | corruptDev _ _ _ ih | corruptAdv _ _ _ ih =>
    rcases List.mem_cons.1 hm with he | hm
    · cases he
    · obtain ⟨d, spk, p, h1, h2, h3, h4⟩ := ih hm
      exact ⟨d, spk, p, h1, List.mem_cons_of_mem _ h2, List.mem_cons_of_mem _ h3, h4⟩
  | recvU d s' spk p m' _ hr hreg hdec ih =>
    rcases List.mem_cons.1 hm with he | hm
    · cases he
      exact ⟨d, spk, p, rfl, List.mem_cons_of_mem _ hr, List.mem_cons_of_mem _ hreg, hdec⟩
    · obtain ⟨d, spk, p, h1, h2, h3, h4⟩ := ih hm
      exact ⟨d, spk, p, h1, List.mem_cons_of_mem _ h2, List.mem_cons_of_mem _ h3, h4⟩

/-- **Inversion at an honest key-level send**: `send spk k p` in a run comes from a device `d`
with key `spk` and an earlier `SendL (owner d) rs m` with `p = W.enc (owner d) r m`, `r ∈ rs`
and `k` registered for `r`. -/
theorem keySend_inv {tr : List (SEv U K P M)} (h : Run cfg W tr) {spk k : K} {p : P}
    (hm : SEv.key (.send spk k p) ∈ tr) :
    ∃ d r rs m, cfg.key d = spk ∧ p = W.enc (cfg.owner d) r m ∧
      SEv.sendL (cfg.owner d) rs m ∈ tr ∧ r ∈ rs ∧ SEv.reg r k ∈ tr := by
  induction h with
  | nil => simp at hm
  | reg _ _ _ ih | sendL _ _ _ _ ih | keyRecv _ _ _ _ ih | recvU _ _ _ _ _ _ _ _ _ ih
  | corruptU _ _ ih | corruptDev _ _ _ ih | corruptAdv _ _ _ ih =>
    rcases List.mem_cons.1 hm with he | hm
    · cases he
    · obtain ⟨d, r, rs, m, h1, h2, h3, h4, h5⟩ := ih hm
      exact ⟨d, r, rs, m, h1, h2, List.mem_cons_of_mem _ h3, h4, List.mem_cons_of_mem _ h5⟩
  | keySend d r rs m k' _ hs hr hreg ih =>
    rcases List.mem_cons.1 hm with he | hm
    · cases he
      exact ⟨d, r, rs, m, rfl, rfl, List.mem_cons_of_mem _ hs, hr, List.mem_cons_of_mem _ hreg⟩
    · obtain ⟨d, r, rs, m, h1, h2, h3, h4, h5⟩ := ih hm
      exact ⟨d, r, rs, m, h1, h2, List.mem_cons_of_mem _ h3, h4, List.mem_cons_of_mem _ h5⟩

/-- **Inversion at a key-level corruption**: a corrupted key in a run is the key of a device of
a corrupted user, or the key of no device. -/
theorem keyCorrupt_inv {tr : List (SEv U K P M)} (h : Run cfg W tr) {k : K}
    (hm : SEv.key (.corrupt k) ∈ tr) :
    (∃ d, cfg.key d = k ∧ SEv.corruptU (cfg.owner d) ∈ tr) ∨ ∀ d, cfg.key d ≠ k := by
  induction h with
  | nil => simp at hm
  | reg _ _ _ ih | sendL _ _ _ _ ih | keySend _ _ _ _ _ _ _ _ _ ih | keyRecv _ _ _ _ ih
  | recvU _ _ _ _ _ _ _ _ _ ih | corruptU _ _ ih =>
    rcases List.mem_cons.1 hm with he | hm
    · cases he
    · rcases ih hm with ⟨d, h1, h2⟩ | h
      · exact .inl ⟨d, h1, List.mem_cons_of_mem _ h2⟩
      · exact .inr h
  | corruptDev d _ hc ih =>
    rcases List.mem_cons.1 hm with he | hm
    · cases he
      exact .inl ⟨d, rfl, List.mem_cons_of_mem _ hc⟩
    · rcases ih hm with ⟨d, h1, h2⟩ | h
      · exact .inl ⟨d, h1, List.mem_cons_of_mem _ h2⟩
      · exact .inr h
  | corruptAdv k' _ hk ih =>
    rcases List.mem_cons.1 hm with he | hm
    · cases he
      exact .inr hk
    · rcases ih hm with ⟨d, h1, h2⟩ | h
      · exact .inl ⟨d, h1, List.mem_cons_of_mem _ h2⟩
      · exact .inr h

end Run

/-- **The key-level failure probability** of a distribution of Sesame traces: the probability
that the key-level projection of the trace violates the key-level correspondence. -/
noncomputable def keyFail (μ : PMF (List (SEv U K P M))) : ENNReal :=
  μ.toOuterMeasure {tr | ¬ KCorr (keyProj tr)}

/-- **The user-level failure probability** of a distribution of Sesame traces: the probability
that the trace violates the user-level correspondence. -/
noncomputable def userFail (cfg : Config U D K) (μ : PMF (List (SEv U K P M))) : ENNReal :=
  μ.toOuterMeasure {tr | ¬ UserCorr cfg tr}

end CatCrypt.Crypto.Signal.Sesame
