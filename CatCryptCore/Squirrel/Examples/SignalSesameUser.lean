/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.SignalSesamePay
public import CatCryptCore.Squirrel.Examples.SignalSesameTrace
public import CatCryptCore.Crypto.Signal.Sesame.FixB

/-!
# Sesame over Signal with fix B: the user-level correspondence

CV2F* (Blanchet, Fromherz, Jacomme, Lipp, Mera, HAL hal-05741445, 2026, section 5) states the
authentication of users over Signal (section 5.3): `Recv ruid suid msg` and `auth_uid_pk suid`
imply `SendL suid ruids msg` with `ruid ∈ ruids`, or `Corrupt suid`. It fails for Sesame over a
key-level protocol (a user may register another user's identity key) and holds with fix B, the
fix of libsignal (commits 98794de and 81afdfe), which puts both user identifiers into the
associated data of the AEAD.

This module proves the user-level correspondence at Signal itself, with Sesame and Signal in one
probability space: the Sesame trace is read from the history of `signalRO` at the payload mode
`env uid`, in which the environment chooses the receiver's identifier and the plaintext of every
message and the sending device puts its own identifier and the receiver's into the associated
data (CV2F*, section 5.5, the identifiers in the associated data of each ciphertext). Devices
and identity keys are the sides `(i, false)` (Alice's device of pair `i`) and `(i, true)` (Bob's);
the owner of a device is its identifier `uid`. An entry of the history contributes:

* the registrations that the directory `dir`, a function of the history before the entry (an
  adaptive directory of the adversary's choosing), makes at it;
* at the switch block of the leak, after which the leak outputs every long-term key, the
  corruption of every owner and then of every device;
* at an executed sending block with input `(r, pt)`: `SendL (uid d) [r] pt`, the registration of
  `r` at the peer's key, and the key-level send of the payload `((uid d, r), pt)`;
* at an executed receipt: the key-level receipt of the payload read from the receiver's
  decryption of the received ciphertext under its message key at the cells of the history
  (`sigDecE`), and, when its receiver identifier is the owner of the device and its sender
  identifier `s` is registered at the peer's key, `Recv (uid d) s pt`.

These are runs of Sesame with the wire format of fix B (`sesTrace_run`, for every directory and
every history). The payload correspondence of `SignalSesamePay` makes the key-level
correspondence `KCorr` hold of their projection (`kCorr_sesTrace`), and `userCorr_of_binding`
gives the user-level one. At `signalRO` it holds with the bound of `signalRO_auth`
(`signalRO_userCorr`), with the correctness of the AEAD as the only further hypothesis. The
conclusion uses the binding of the identifiers by the associated data, and the hypothesis
`auth_uid_pk suid` only for a corrupted sender, so it holds for every directory.

## Main results

* `SignalAuth.sesCfg`, `SignalAuth.sesW` — the Sesame configuration of Signal's devices and the
  wire format of fix B over Signal's messages.
* `SignalAuth.sesStep`, `SignalAuth.sesTrace` — the Sesame events of an entry and the Sesame
  trace of a history at a directory.
* `SignalAuth.sesTrace_run` — **Sesame and Signal in one run**: the trace of every history is a
  run of Sesame with fix B.
* `SignalAuth.kCorr_sesTrace` — the key-level correspondence of the trace, from the payload
  correspondence at every entry.
* `SignalAuth.userCorr_sesTrace` — the user-level correspondence of the trace.
* `SignalAuth.signalRO_userCorr` — **the user-level correspondence of CV2F*, section 5.3, at
  Signal with fix B**, at `signalRO` at the mode `env uid`, at the group instance, with the bound
  of `signalRO_auth`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.Assumptions (GapDHDef GapDH_Advantage)
open CatCrypt.Crypto.Signal.Sesame (KEv KCorr SEv Config Wire Run keyProj mem_keyProj UserCorr
  userCorr_of_binding)
open SignalFlow SignalRO
open scoped ENNReal

section Key

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V] (K q : ℕ) (D : Type)
  (I : SFn → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (H : SHs → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (uid : Fin n → Bool → D)

/-- The flow of Signal at the syntactic interpretations, at the mode `env uid`. -/
local notation "SFl" => signalFlow n m V D (synI n m V D) (synH n m V D) (SPay.env uid)

/-- The messages of Signal. -/
local notation "SMsg" => SqMsg (roFun n m V K q D I H)

/-- The Sesame payloads over Signal: the associated user identifiers `(s, r)` and the plaintext. -/
local notation "SPl" => (SMsg × SMsg) × SMsg

/-- The Sesame events over Signal. -/
local notation "SSEv" => SEv SMsg (Fin n × Bool) ((SMsg × SMsg) × SMsg) SMsg

/-- The owner of a device: the identifier `uid i side` as a message. -/
def sesOwner (d : Fin n × Bool) : SqMsg (roFun n m V K q D I H) := .dat (uid d.1 d.2)

/-- **The Sesame configuration of Signal**: the devices are the sides of the pairs, each its own
identity key, owned by its identifier. -/
def sesCfg : Config (SqMsg (roFun n m V K q D I H)) (Fin n × Bool) (Fin n × Bool) where
  owner := sesOwner n m V K q D I H uid
  key := id
  key_injective := Function.injective_id

/-- **The wire format of fix B** over Signal's messages. -/
noncomputable def sesW : Wire (SqMsg (roFun n m V K q D I H)) ((SMsg × SMsg) × SMsg) SMsg :=
  @CatCrypt.Crypto.Signal.Sesame.FixB.wireB _ _ (Classical.decEq _)

theorem sesW_binding : (sesW n m V K q D I H).Binding :=
  @CatCrypt.Crypto.Signal.Sesame.FixB.wireB_binding _ _ (Classical.decEq _)

/-- The Sesame payload of a decrypted or encrypted message `(pt, (ad, (s, r)))`: the identifiers
`(s, r)` of its associated data with the plaintext `pt`. -/
def sesDecode (v : SqMsg (roFun n m V K q D I H)) : (SMsg × SMsg) × SMsg :=
  ((v.snd.snd.fst, v.snd.snd.snd), v.fst)

/-- The peer of a device: the other side of its pair. -/
def sesPeer (d : Fin n × Bool) : Fin n × Bool := (d.1, !d.2)

/-- The sending device of an entry: Alice's device at her executed blocks 2, 3, 5, Bob's at his
executed block 5. -/
def sesSend (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H))) :
    Option (Fin n × Bool) :=
  if x.exec then
    match sigInst n m q x with
    | some (.alice _, b, (i, _)) => if b = 2 ∨ b = 3 ∨ b = 5 then some (i, false) else none
    | some (.bob _, 5, (i, _)) => some (i, true)
    | _ => none
  else none

/-- The receiving device of an entry: Alice's device at her executed block 4, Bob's at his
executed blocks 3, 4, 6. -/
def sesRecv (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H))) :
    Option (Fin n × Bool) :=
  if x.exec then
    match sigInst n m q x with
    | some (.alice _, 4, (i, _)) => some (i, false)
    | some (.bob _, b, (i, _)) => if (sigSender b).isSome then some (i, true) else none
    | _ => none
  else none

/-- The devices of Signal: the two sides of every pair. -/
def sesDevs : List (Fin n × Bool) := (List.finRange n).flatMap fun i => [(i, false), (i, true)]

theorem mem_sesDevs (d : Fin n × Bool) : d ∈ sesDevs n := by
  obtain ⟨i, b⟩ := d
  cases b <;> simp [sesDevs]

/-- The corruption of every device after the corruption of every owner (newest first). -/
def sesCorrupt : List (SEv SMsg (Fin n × Bool) ((SMsg × SMsg) × SMsg) SMsg) :=
  (sesDevs n).map (fun d => .key (.corrupt d)) ++
    (sesDevs n).map (fun d => .corruptU (sesOwner n m V K q D I H uid d))

/-- The registrations of a directory step, before the trace `t`. -/
def sesRegs (l : List (SqMsg (roFun n m V K q D I H) × (Fin n × Bool)))
    (t : List (SEv SMsg (Fin n × Bool) ((SMsg × SMsg) × SMsg) SMsg)) :
    List (SEv SMsg (Fin n × Bool) ((SMsg × SMsg) × SMsg) SMsg) :=
  l.map (fun e => SEv.reg e.1 e.2) ++ t

/-- The corruptions at the switch block of the leak, before the trace `t`. -/
noncomputable def sesSw (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H)))
    (t : List (SEv SMsg (Fin n × Bool) ((SMsg × SMsg) × SMsg) SMsg)) :
    List (SEv SMsg (Fin n × Bool) ((SMsg × SMsg) × SMsg) SMsg) :=
  if sigSwitched n m V K q D I H (SPay.env uid) [x] then sesCorrupt n m V K q D I H uid ++ t else t

open Classical in
/-- The send of a sending block, before the trace `t`: `SendL (uid d) [r] pt`, the registration
of `r` at the peer's key and the key-level send of `((uid d, r), pt)`, when the sender identifier
of the payload is the owner of the device (always, at the mode `env uid`). -/
noncomputable def sesSnd (ν : NameVal (roNames n m V K q))
    (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H)))
    (t : List (SEv SMsg (Fin n × Bool) ((SMsg × SMsg) × SMsg) SMsg)) :
    List (SEv SMsg (Fin n × Bool) ((SMsg × SMsg) × SMsg) SMsg) :=
  match sesSend n m V K q D I H x with
  | some d =>
    if (sesDecode n m V K q D I H (sigPayE n m V K q D I H (SPay.env uid) ν x)).1.1 =
        sesOwner n m V K q D I H uid d then
      .key (.send d (sesPeer n d) (sesDecode n m V K q D I H
          (sigPayE n m V K q D I H (SPay.env uid) ν x))) ::
        .reg (sesDecode n m V K q D I H (sigPayE n m V K q D I H (SPay.env uid) ν x)).1.2
          (sesPeer n d) ::
        .sendL (sesOwner n m V K q D I H uid d)
          [(sesDecode n m V K q D I H (sigPayE n m V K q D I H (SPay.env uid) ν x)).1.2]
          (sesDecode n m V K q D I H (sigPayE n m V K q D I H (SPay.env uid) ν x)).2 :: t
    else t
  | none => t

open Classical in
/-- The receipt of a receiving block at the cell values `c`, before the trace `t`: the key-level
receipt of the payload of its decryption, then `Recv (uid d) s pt` when the receiver identifier
of the payload is the owner of the device and its sender identifier `s` is registered at the
peer's key. -/
noncomputable def sesRcv (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (c : CRef (SFl).cellsP.withTbl → SqMsg (roFun n m V K q D I H))
    (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H)))
    (t : List (SEv SMsg (Fin n × Bool) ((SMsg × SMsg) × SMsg) SMsg)) :
    List (SEv SMsg (Fin n × Bool) ((SMsg × SMsg) × SMsg) SMsg) :=
  match sesRecv n m V K q D I H x with
  | some d =>
    if (sesDecode n m V K q D I H (sigDecE n m V K q D I H (SPay.env uid) cap ν c x)).1.2 =
        sesOwner n m V K q D I H uid d ∧
        SEv.reg (sesDecode n m V K q D I H (sigDecE n m V K q D I H (SPay.env uid) cap ν c x)).1.1
          (sesPeer n d) ∈ t then
      .recvU (sesOwner n m V K q D I H uid d)
          (sesDecode n m V K q D I H (sigDecE n m V K q D I H (SPay.env uid) cap ν c x)).1.1
          (sesDecode n m V K q D I H (sigDecE n m V K q D I H (SPay.env uid) cap ν c x)).2 ::
        .key (.recv d (sesPeer n d)
          (sesDecode n m V K q D I H (sigDecE n m V K q D I H (SPay.env uid) cap ν c x))) :: t
    else .key (.recv d (sesPeer n d)
      (sesDecode n m V K q D I H (sigDecE n m V K q D I H (SPay.env uid) cap ν c x))) :: t
  | none => t

/-- **The Sesame events of an entry** `x` after the history `pre`, before the Sesame trace `tr`
of `pre`, with the directory `dir` and the cell values `cv` of the histories: the registrations of
`dir pre`, the corruptions at the switch, the send of a sending block and the receipt of a
receiving block at the cell values `cv pre`. -/
noncomputable def sesStep (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (dir : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q) →
      List (SqMsg (roFun n m V K q D I H) × (Fin n × Bool)))
    (cv : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q) →
      CRef (SFl).cellsP.withTbl → SqMsg (roFun n m V K q D I H))
    (tr : List (SEv SMsg (Fin n × Bool) ((SMsg × SMsg) × SMsg) SMsg))
    (pre : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q))
    (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H))) :
    List (SEv SMsg (Fin n × Bool) ((SMsg × SMsg) × SMsg) SMsg) :=
  sesRcv n m V K q D I H uid cap ν (cv pre) x
    (sesSnd n m V K q D I H uid ν x (sesSw n m V K q D I H uid x (sesRegs n m V K q D I H (dir pre) tr)))

/-- **The Sesame trace of a history** of Signal at the directory `dir` and the cell values `cv`,
newest first. -/
noncomputable def sesTrace (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (dir : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q) →
      List (SqMsg (roFun n m V K q D I H) × (Fin n × Bool)))
    (cv : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q) →
      CRef (SFl).cellsP.withTbl → SqMsg (roFun n m V K q D I H)) :
    SqHist (roFun n m V K q D I H) ((sActs n m).withRO q) →
      List (SEv SMsg (Fin n × Bool) ((SMsg × SMsg) × SMsg) SMsg)
  | [] => []
  | x :: pre => sesStep n m V K q D I H uid cap ν dir cv (sesTrace cap ν dir cv pre) pre x

variable {n m V K q D I H uid}

/-! ### The trace is a run of Sesame with fix B -/

theorem sesRegs_run {t : List (SEv SMsg (Fin n × Bool) ((SMsg × SMsg) × SMsg) SMsg)}
    (h : Run (sesCfg n m V K q D I H uid) (sesW n m V K q D I H) t)
    (l : List (SqMsg (roFun n m V K q D I H) × (Fin n × Bool))) :
    Run (sesCfg n m V K q D I H uid) (sesW n m V K q D I H) (sesRegs n m V K q D I H l t) := by
  induction l with
  | nil => exact h
  | cons e l ih => exact Run.reg e.1 e.2 ih

theorem sesSw_run (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H)))
    {t : List (SEv SMsg (Fin n × Bool) ((SMsg × SMsg) × SMsg) SMsg)}
    (h : Run (sesCfg n m V K q D I H uid) (sesW n m V K q D I H) t) :
    Run (sesCfg n m V K q D I H uid) (sesW n m V K q D I H) (sesSw n m V K q D I H uid x t) := by
  unfold sesSw
  split_ifs
  · have hu : ∀ l : List (Fin n × Bool), Run (sesCfg n m V K q D I H uid) (sesW n m V K q D I H)
        (l.map (fun d => SEv.corruptU (sesOwner n m V K q D I H uid d)) ++ t) := by
      intro l
      induction l with
      | nil => exact h
      | cons d l ih => exact Run.corruptU _ ih
    have hd : ∀ l : List (Fin n × Bool), Run (sesCfg n m V K q D I H uid) (sesW n m V K q D I H)
        (l.map (fun d => SEv.key (.corrupt d)) ++
          ((sesDevs n).map (fun d => SEv.corruptU (sesOwner n m V K q D I H uid d)) ++ t)) := by
      intro l
      induction l with
      | nil => exact hu _
      | cons d l ih =>
        refine Run.corruptDev (cfg := sesCfg n m V K q D I H uid) d ih ?_
        refine List.mem_append_right _ (List.mem_append_left _ ?_)
        exact List.mem_map.2 ⟨d, mem_sesDevs n d, rfl⟩
    simpa only [sesCorrupt, List.append_assoc] using hd (sesDevs n)
  · exact h

theorem sesSnd_run (ν : NameVal (roNames n m V K q))
    (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H)))
    {t : List (SEv SMsg (Fin n × Bool) ((SMsg × SMsg) × SMsg) SMsg)}
    (h : Run (sesCfg n m V K q D I H uid) (sesW n m V K q D I H) t) :
    Run (sesCfg n m V K q D I H uid) (sesW n m V K q D I H) (sesSnd n m V K q D I H uid ν x t) := by
  unfold sesSnd
  split
  · rename_i d _
    split_ifs with hp
    · have h1 := Run.sendL (cfg := sesCfg n m V K q D I H uid) (W := sesW n m V K q D I H)
        (sesOwner n m V K q D I H uid d)
        [(sesDecode n m V K q D I H (sigPayE n m V K q D I H (SPay.env uid) ν x)).1.2]
        (sesDecode n m V K q D I H (sigPayE n m V K q D I H (SPay.env uid) ν x)).2 h
      have h2 := Run.reg (sesDecode n m V K q D I H (sigPayE n m V K q D I H (SPay.env uid) ν x)).1.2
        (sesPeer n d) h1
      have h3 := Run.keySend (cfg := sesCfg n m V K q D I H uid) (W := sesW n m V K q D I H) d
        (sesDecode n m V K q D I H (sigPayE n m V K q D I H (SPay.env uid) ν x)).1.2
        [(sesDecode n m V K q D I H (sigPayE n m V K q D I H (SPay.env uid) ν x)).1.2]
        (sesDecode n m V K q D I H (sigPayE n m V K q D I H (SPay.env uid) ν x)).2 (sesPeer n d) h2
        (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self List.mem_cons_self
      convert h3 using 4 <;>
        first
        | rfl
        | (simp only [sesW, CatCrypt.Crypto.Signal.Sesame.FixB.wireB, sesCfg]; rw [← hp])
    · exact h
  · exact h

theorem sesRcv_run (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (c : CRef (SFl).cellsP.withTbl → SqMsg (roFun n m V K q D I H))
    (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H)))
    {t : List (SEv SMsg (Fin n × Bool) ((SMsg × SMsg) × SMsg) SMsg)}
    (h : Run (sesCfg n m V K q D I H uid) (sesW n m V K q D I H) t) :
    Run (sesCfg n m V K q D I H uid) (sesW n m V K q D I H)
      (sesRcv n m V K q D I H uid cap ν c x t) := by
  unfold sesRcv
  split
  · rename_i d _
    have h1 := Run.keyRecv (cfg := sesCfg n m V K q D I H uid) (W := sesW n m V K q D I H) d
      (sesPeer n d) (sesDecode n m V K q D I H (sigDecE n m V K q D I H (SPay.env uid) cap ν c x)) h
    split_ifs with hp
    · refine Run.recvU (cfg := sesCfg n m V K q D I H uid) (W := sesW n m V K q D I H) d _
        (sesPeer n d) _ _ h1 List.mem_cons_self (List.mem_cons_of_mem _ hp.2) ?_
      simp only [sesW, CatCrypt.Crypto.Signal.Sesame.FixB.wireB, sesCfg]
      split_ifs with hc
      · rfl
      · exact absurd (by rw [← hp.1]) hc
    · exact h1
  · exact h

/-- **Sesame and Signal in one run.** For every directory `dir`, every cell reading `cv` and
every history, the Sesame trace of the history is a run of Sesame with the wire format of fix B
at the configuration of Signal's devices. -/
theorem sesTrace_run (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (dir : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q) →
      List (SqMsg (roFun n m V K q D I H) × (Fin n × Bool)))
    (cv : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q) →
      CRef (SFl).cellsP.withTbl → SqMsg (roFun n m V K q D I H)) :
    ∀ h, Run (sesCfg n m V K q D I H uid) (sesW n m V K q D I H)
      (sesTrace n m V K q D I H uid cap ν dir cv h) := by
  intro h
  induction h with
  | nil => exact Run.nil
  | cons x pre ih =>
    exact sesRcv_run cap ν _ x (sesSnd_run ν x (sesSw_run x (sesRegs_run ih _)))

/-! ### The key-level correspondence of the trace -/

theorem mem_sesRegs {t : List (SEv SMsg (Fin n × Bool) ((SMsg × SMsg) × SMsg) SMsg)}
    {e : SEv SMsg (Fin n × Bool) ((SMsg × SMsg) × SMsg) SMsg} (l : List (SqMsg (roFun n m V K q D I H) × (Fin n × Bool))) (he : e ∈ t) :
    e ∈ sesRegs n m V K q D I H l t :=
  List.mem_append_right _ he

theorem mem_sesSw {t : List (SEv SMsg (Fin n × Bool) ((SMsg × SMsg) × SMsg) SMsg)}
    {e : SEv SMsg (Fin n × Bool) ((SMsg × SMsg) × SMsg) SMsg} (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H))) (he : e ∈ t) :
    e ∈ sesSw n m V K q D I H uid x t := by
  unfold sesSw
  split_ifs
  · exact List.mem_append_right _ he
  · exact he

theorem mem_sesSnd {t : List (SEv SMsg (Fin n × Bool) ((SMsg × SMsg) × SMsg) SMsg)}
    {e : SEv SMsg (Fin n × Bool) ((SMsg × SMsg) × SMsg) SMsg} (ν : NameVal (roNames n m V K q))
    (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H))) (he : e ∈ t) :
    e ∈ sesSnd n m V K q D I H uid ν x t := by
  unfold sesSnd
  split
  · split_ifs
    · simp [he]
    · exact he
  · exact he

theorem mem_sesRcv {t : List (SEv SMsg (Fin n × Bool) ((SMsg × SMsg) × SMsg) SMsg)}
    {e : SEv SMsg (Fin n × Bool) ((SMsg × SMsg) × SMsg) SMsg} (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (c : CRef (SFl).cellsP.withTbl → SqMsg (roFun n m V K q D I H))
    (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H))) (he : e ∈ t) :
    e ∈ sesRcv n m V K q D I H uid cap ν c x t := by
  unfold sesRcv
  split
  · split_ifs
    · simp [he]
    · simp [he]
  · exact he

theorem mem_sesStep {t : List (SEv SMsg (Fin n × Bool) ((SMsg × SMsg) × SMsg) SMsg)}
    {e : SEv SMsg (Fin n × Bool) ((SMsg × SMsg) × SMsg) SMsg} (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (dir : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q) →
      List (SqMsg (roFun n m V K q D I H) × (Fin n × Bool)))
    (cv : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q) →
      CRef (SFl).cellsP.withTbl → SqMsg (roFun n m V K q D I H))
    (pre : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q))
    (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H))) (he : e ∈ t) :
    e ∈ sesStep n m V K q D I H uid cap ν dir cv t pre x :=
  mem_sesRcv cap ν _ x (mem_sesSnd ν x (mem_sesSw x (mem_sesRegs _ he)))

/-- The only key-level receipt of the events of an entry is the receipt of a receiving block of
the payload of its decryption at the cell values of the history before it. -/
theorem recv_mem_sesStep (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (dir : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q) →
      List (SqMsg (roFun n m V K q D I H) × (Fin n × Bool)))
    (cv : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q) →
      CRef (SFl).cellsP.withTbl → SqMsg (roFun n m V K q D I H))
    (t : List (SEv SMsg (Fin n × Bool) ((SMsg × SMsg) × SMsg) SMsg))
    (pre : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q))
    (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H)))
    {r s : Fin n × Bool} {p : (SMsg × SMsg) × SMsg}
    (h : SEv.key (.recv r s p) ∈ sesStep n m V K q D I H uid cap ν dir cv t pre x) :
    SEv.key (.recv r s p) ∈ t ∨ (sesRecv n m V K q D I H x = some r ∧ s = sesPeer n r ∧
      p = sesDecode n m V K q D I H (sigDecE n m V K q D I H (SPay.env uid) cap ν (cv pre) x)) := by
  unfold sesStep at h
  have h3 : SEv.key (.recv r s p) ∈ sesSnd n m V K q D I H uid ν x (sesSw n m V K q D I H uid x
      (sesRegs n m V K q D I H (dir pre) t)) ∨
      (sesRecv n m V K q D I H x = some r ∧ s = sesPeer n r ∧
        p = sesDecode n m V K q D I H (sigDecE n m V K q D I H (SPay.env uid) cap ν (cv pre) x)) := by
    unfold sesRcv at h
    split at h
    · rename_i d hd
      split_ifs at h <;> simp only [List.mem_cons, SEv.key.injEq, KEv.recv.injEq,
        reduceCtorEq, false_or] at h <;>
        rcases h with ⟨rfl, rfl, rfl⟩ | h
      all_goals first | exact .inr ⟨hd, rfl, rfl⟩ | exact .inl h
    · exact .inl h
  refine h3.imp_left fun h => ?_
  have h2 : SEv.key (.recv r s p) ∈ sesSw n m V K q D I H uid x
      (sesRegs n m V K q D I H (dir pre) t) := by
    unfold sesSnd at h
    split at h
    · split_ifs at h <;> simpa using h
    · exact h
  have h1 : SEv.key (.recv r s p) ∈ sesRegs n m V K q D I H (dir pre) t := by
    unfold sesSw at h2
    split_ifs at h2
    · simpa [sesCorrupt] using h2
    · exact h2
  simpa [sesRegs] using h1

/-- The switch of a history is the switch of its newest entry or of the history before it. -/
theorem sigSwitched_cons (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H)))
    (pre : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q)) :
    sigSwitched n m V K q D I H (SPay.env uid) (x :: pre) =
      (sigSwitched n m V K q D I H (SPay.env uid) [x] ||
        sigSwitched n m V K q D I H (SPay.env uid) pre) := by
  simp [sigSwitched, FlowDescP.roSwitched, List.any_cons]

/-- Every device is corrupted in the trace of a switched history. -/
theorem corrupt_mem_sesTrace (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (dir : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q) →
      List (SqMsg (roFun n m V K q D I H) × (Fin n × Bool)))
    (cv : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q) →
      CRef (SFl).cellsP.withTbl → SqMsg (roFun n m V K q D I H)) (d : Fin n × Bool) :
    ∀ h, sigSwitched n m V K q D I H (SPay.env uid) h = true →
      SEv.key (.corrupt d) ∈ sesTrace n m V K q D I H uid cap ν dir cv h := by
  intro h
  induction h with
  | nil => intro hs; simp [sigSwitched, FlowDescP.roSwitched] at hs
  | cons x pre ih =>
    intro hs
    rw [sigSwitched_cons, Bool.or_eq_true] at hs
    rcases hs with hx | hp
    · refine mem_sesRcv cap ν _ x (mem_sesSnd ν x ?_)
      unfold sesSw
      simp only [hx, ↓reduceIte]
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨d, mem_sesDevs n d, rfl⟩))
    · exact mem_sesStep cap ν dir cv pre x (ih hp)

/-- The sender identifier of the payload of a sending entry at the mode `env uid` is the owner of
its device. -/
theorem sesDecode_payE_owner (ν : NameVal (roNames n m V K q))
    (y : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H))) {d : Fin n × Bool}
    (hd : sesSend n m V K q D I H y = some d) :
    (sesDecode n m V K q D I H (sigPayE n m V K q D I H (SPay.env uid) ν y)).1.1 =
      sesOwner n m V K q D I H uid d := by
  obtain ⟨act, ix, inp, ex, out⟩ := y
  unfold sesSend at hd
  split_ifs at hd
  rcases act with ⟨r, ⟨b, hb⟩⟩ | u
  · obtain ⟨i, j⟩ := ix
    rcases r with o | o | _
    · simp only [sigInst] at hd
      split_ifs at hd with hb'
      cases hd
      rcases hb' with rfl | rfl | rfl <;> rfl
    · simp only [sigInst] at hd
      by_cases h5 : b = 5
      · subst h5
        cases hd
        rfl
      · split at hd <;> simp_all
    · simp [sigInst] at hd
  · simp [sigInst] at hd

/-- An executed sending block of Alice's session of pair `i` sends from Alice's device. -/
theorem sesSend_alice {y : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H))}
    {o : Bool} {b : ℕ} {i : Fin n} {j : Fin m} (he : y.exec = true)
    (hy : sigInst n m q y = some (.alice o, b, (i, j))) (hb : b = 2 ∨ b = 3 ∨ b = 5) :
    sesSend n m V K q D I H y = some (i, false) := by
  unfold sesSend
  simp only [he, hy, ↓reduceIte]
  simp only [hb, ↓reduceIte]

/-- An executed block 5 of Bob's session of pair `i` sends from Bob's device. -/
theorem sesSend_bob {y : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H))}
    {o : Bool} {i : Fin n} {j : Fin m} (he : y.exec = true)
    (hy : sigInst n m q y = some (.bob o, 5, (i, j))) :
    sesSend n m V K q D I H y = some (i, true) := by
  unfold sesSend
  simp only [he, hy, ↓reduceIte]

/-- The send of a sending entry of the history is in its trace. -/
theorem send_mem_sesTrace (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (dir : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q) →
      List (SqMsg (roFun n m V K q D I H) × (Fin n × Bool)))
    (cv : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q) →
      CRef (SFl).cellsP.withTbl → SqMsg (roFun n m V K q D I H))
    (y : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H))) {d : Fin n × Bool}
    (hd : sesSend n m V K q D I H y = some d) :
    ∀ h, y ∈ h → SEv.key (.send d (sesPeer n d)
      (sesDecode n m V K q D I H (sigPayE n m V K q D I H (SPay.env uid) ν y))) ∈
        sesTrace n m V K q D I H uid cap ν dir cv h := by
  intro h
  induction h with
  | nil => intro hy; simp at hy
  | cons x pre ih =>
    intro hy
    rcases List.mem_cons.1 hy with rfl | hy
    · refine mem_sesRcv cap ν _ y ?_
      unfold sesSnd
      rw [hd]
      simp only
      split_ifs with hc
      · exact List.mem_cons_self
      · exact absurd (sesDecode_payE_owner ν y hd) hc
    · exact mem_sesStep cap ν dir cv pre x (ih hy)

/-- The receiving device of an entry: an executed receipt of Bob of pair `i` (a block with a
sender) at Bob's device, or an executed block 4 of Alice of pair `i` at Alice's device. -/
theorem sesRecv_inv {x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H))}
    {d : Fin n × Bool} (hd : sesRecv n m V K q D I H x = some d) :
    x.exec = true ∧
      ((∃ o b b' j, sigInst n m q x = some (.bob o, b, (d.1, j)) ∧ sigSender b = some b' ∧
          d.2 = true) ∨
        (∃ o j, sigInst n m q x = some (.alice o, 4, (d.1, j)) ∧ d.2 = false)) := by
  unfold sesRecv at hd
  split_ifs at hd with he
  refine ⟨he, ?_⟩
  split at hd
  · rename_i o i j hx
    cases hd
    exact .inr ⟨o, j, hx, rfl⟩
  · rename_i o b i j hx
    split_ifs at hd with hs
    cases hd
    obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 hs
    exact .inl ⟨o, b, b', j, hx, hb', rfl⟩
  · cases hd

/-- **The key-level correspondence of the trace.** At a history without repeated entries each of
whose entries satisfies the payload correspondence `sigPayS` at the cell values `cv` of the
history before it, the key-level projection of the Sesame trace satisfies `KCorr`: every
key-level receipt follows the send of its payload between the same keys, or the corruption of the
sender's key. -/
theorem kCorr_sesTrace (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (dir : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q) →
      List (SqMsg (roFun n m V K q D I H) × (Fin n × Bool)))
    (cv : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q) →
      CRef (SFl).cellsP.withTbl → SqMsg (roFun n m V K q D I H)) :
    ∀ h : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q), h.Nodup →
      (∀ y ∈ h, sigPayS n m V K q D I H (SPay.env uid) cap ν (cv (histBefore h y))
        (histBefore h y) y = true) →
      KCorr (keyProj (sesTrace n m V K q D I H uid cap ν dir cv h)) := by
  intro h
  induction h with
  | nil => intro _ _ r s p hr; simp [sesTrace, keyProj] at hr
  | cons x pre ih =>
    intro hnd hall r s p hr
    have hxp : x ∉ pre := (List.nodup_cons.1 hnd).1
    have hpre : ∀ y ∈ pre, sigPayS n m V K q D I H (SPay.env uid) cap ν (cv (histBefore pre y))
        (histBefore pre y) y = true := by
      intro y hy
      have hne : y ≠ x := fun h => hxp (h ▸ hy)
      have := hall y (List.mem_cons_of_mem _ hy)
      rwa [histBefore_cons_of_ne _ hne] at this
    have hlift : ∀ e, e ∈ sesTrace n m V K q D I H uid cap ν dir cv pre →
        e ∈ sesTrace n m V K q D I H uid cap ν dir cv (x :: pre) :=
      fun e he => mem_sesStep cap ν dir cv pre x he
    rcases recv_mem_sesStep cap ν dir cv _ pre x (mem_keyProj.1 hr) with hold | ⟨hd, rfl, rfl⟩
    · rcases ih (List.nodup_cons.1 hnd).2 hpre r s p (mem_keyProj.2 hold) with h1 | h1
      · exact .inl (mem_keyProj.2 (hlift _ (mem_keyProj.1 h1)))
      · exact .inr (mem_keyProj.2 (hlift _ (mem_keyProj.1 h1)))
    · have hx := hall x List.mem_cons_self
      rw [histBefore_cons_self] at hx
      obtain ⟨he, hcase⟩ := sesRecv_inv hd
      obtain ⟨i, side⟩ := r
      rcases hcase with ⟨o, b, b', j, hxi, hb', hside⟩ | ⟨o, j, hxi, hside⟩
      · simp only at hside
        subst hside
        simp only [sigPayS, hxi, hb', he, Bool.true_and, Bool.not_not, Bool.or_eq_true,
          decide_eq_true_eq] at hx
        rcases hx with hsw | ⟨y, hy, hye, j', hyi, -, hpay⟩
        · exact .inr (mem_keyProj.2 (hlift _ (corrupt_mem_sesTrace cap ν dir cv _ pre hsw)))
        · have hsd := sesSend_alice hye hyi (sigSender_sends hb')
          have := send_mem_sesTrace cap ν dir cv y hsd pre hy
          refine .inl (mem_keyProj.2 (hlift _ ?_))
          rw [hpay]
          exact this
      · simp only at hside
        subst hside
        simp only [sigPayS, hxi, he, Bool.true_and, Bool.not_not, Bool.or_eq_true,
          decide_eq_true_eq] at hx
        rcases hx with hsw | ⟨y, hy, hye, j', hyi, -, hpay⟩
        · exact .inr (mem_keyProj.2 (hlift _ (corrupt_mem_sesTrace cap ν dir cv _ pre hsw)))
        · have hsd := sesSend_bob hye hyi
          have := send_mem_sesTrace cap ν dir cv y hsd pre hy
          refine .inl (mem_keyProj.2 (hlift _ ?_))
          rw [hpay]
          exact this

/-- **The user-level correspondence of the trace.** At a history without repeated entries each of
whose entries satisfies the payload correspondence at the cell values of the history before it,
the Sesame trace satisfies the user-level correspondence of CV2F*, section 5.3, for every
directory. -/
theorem userCorr_sesTrace (cap : ℕ) (ν : NameVal (roNames n m V K q))
    (dir : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q) →
      List (SqMsg (roFun n m V K q D I H) × (Fin n × Bool)))
    (cv : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q) →
      CRef (SFl).cellsP.withTbl → SqMsg (roFun n m V K q D I H))
    (h : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q)) (hnd : h.Nodup)
    (hall : ∀ y ∈ h, sigPayS n m V K q D I H (SPay.env uid) cap ν (cv (histBefore h y))
      (histBefore h y) y = true) :
    UserCorr (sesCfg n m V K q D I H uid) (sesTrace n m V K q D I H uid cap ν dir cv h) :=
  userCorr_of_binding (sesW_binding n m V K q D I H) (sesTrace_run cap ν dir cv h)
    (kCorr_sesTrace cap ν dir cv h hnd hall)

end Key

section Group

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V] (K q : ℕ) {G L : Type} [Inhabited G]
  [SampleableType G] (gpow : V → G) (dh : G → V → G) (ekey : V → L)
  (prf : SKdf → G ⊕ L → Msg (roNames n m V K q) (G ⊕ L) → L)
  (aux : SHs → Msg (roNames n m V K q) (G ⊕ L) → Msg (roNames n m V K q) (G ⊕ L) →
    Msg (roNames n m V K q) (G ⊕ L))
  (uid : Fin n → Bool → G ⊕ L)

local instance sesUserActFin : Fintype (sActs n m).Act := (sActs n m).actFin

/-- The function symbols of Signal at the group instance. -/
local notation "GI" => grpI (fun _ x => x) gpow

/-- The hash symbols of Signal at the group instance. -/
local notation "GH" => grpH (fun _ x => x) dh ekey prf aux

/-- Signal's rewritten cut at the oracle at the group instance, at the mode `env uid`. -/
local notation "GRO" => signalReplRO n m V K q (G ⊕ L) GI GH (SPay.env uid)

/-- The rewritten cut of Signal before the oracle at the group instance, at the mode `env uid`. -/
local notation "GP" => SqProtoS.replaceOut (SqProtoS.cut
  (signalSqR n m V K q (G ⊕ L) GI GH (SPay.env uid)) (sigPh n m V (G ⊕ L) (SPay.env uid)))
  (sigOld n m V K q (G ⊕ L) GI GH (SPay.env uid)) (sigNew n m V K q (G ⊕ L) GI GH (SPay.env uid))

/-- The oracle of Signal at the group instance. -/
local notation "GRd" => sigRO n m V K q (G ⊕ L) GI GH

/-- The spot of pair `i` at the group instance. -/
local notation "GSp" => sigGdh n m V K q (G ⊕ L) GI GH

/-- Signal at the random oracle at the group instance, at the mode `env uid`. -/
local notation "GS" => signalRO n m V K q (G ⊕ L) GI GH (SPay.env uid)

open Classical in
/-- **The user-level correspondence of CV2F*, section 5.3, at Signal with fix B.** At
`signalRO` at the payload mode `env uid` (the user identifiers in the associated data), at the
group instance, with the correctness of the AEAD (`hcorr`) and the hypotheses of
`signalRO_auth`, for every adaptive directory `dir`: the Sesame trace of the history up to every
entry, read with the cells of `signalRO`, satisfies `UserCorr` (`Recv ruid suid msg` and
`auth_uid_pk suid` imply `SendL suid ruids msg` with `ruid ∈ ruids`, or `Corrupt suid`), except
with the bound of `signalRO_auth`. -/
theorem signalRO_userCorr (hcorr : ∀ x k, aux SHs.dec (aux SHs.enc x k) k = x)
    (dir : SqHist (roFun n m V K q (G ⊕ L) GI GH) ((sActs n m).withRO q) →
      List (SqMsg (roFun n m V K q (G ⊕ L) GI GH) × (Fin n × Bool)))
    (cap : ℕ) (hK : 4 ≤ K) (Gd : GapDHDef G) (priv : V → G)
    (hkey : Gd.keygen = SPComp.bind (SPComp.sample V) fun x => SPComp.pure (priv x, gpow x))
    (hcdh : ∀ s y, dh s y = Gd.cdh s (gpow y)) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
    (hinj : ∀ y s s', Gd.cdh s (gpow y) = Gd.cdh s' (gpow y) → s = s') :
    SqHoldsHS (GS cap)
      (fun ν pre x => decide (UserCorr (sesCfg n m V K q (G ⊕ L) GI GH uid)
        (sesTrace n m V K q (G ⊕ L) GI GH uid cap ν dir
          (fun h => (GS cap).cellVal ν ((GS cap).storeOf ν h)) (x :: pre))))
      fun _ Z =>
        (∑ i₀ : Fin n, Signatures.eufcmaAdvantage
          (sgSpot n m V K q (G ⊕ L) GI GH).sch.toSigScheme
          (Signatures.toEUFAdversary
            ((signalCutRO n m V K q (G ⊕ L) GI GH (SPay.env uid) cap).eufSigRedS
              (sgSpot n m V K q (G ⊕ L) GI GH) i₀ Z))) +
        (((((∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
               (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z) +
             (((Z.input.rounds * (1 + K) * (Z.input.rounds * K) : ℕ) : ℝ≥0∞) / Fintype.card V +
               (((Z.input.rounds * K) ^ 2 : ℕ) : ℝ≥0∞) / Fintype.card V)) +
             ∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
               (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z)) +
           ∑ j, ((Z.input.rounds * Z.input.rounds : ℕ) : ℝ≥0∞) /
             Fintype.card ((roNames n m V K q).Val (Function.uncurry (GRd cap).ans j))) +
           valFailFrac (sigAdDistinct n m V K q (G ⊕ L) GI GH) +
           valFailFrac (sigDhDistinct n m V K q (G ⊕ L) GI GH)) +
         ∑ p ∈ sigMkSites n m K,
           (((∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
                (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z) +
              (((Z.input.rounds * (1 + K) * (Z.input.rounds * K) : ℕ) : ℝ≥0∞) / Fintype.card V +
                (((Z.input.rounds * K) ^ 2 : ℕ) : ℝ≥0∞) / Fintype.card V)) +
              ∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
                (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z)) +
            IntCtxt_Advantage (sigAd n m V K q (G ⊕ L) GI GH cap p.1 p.2).sch
              ((GP).intCtxtRoRed (GRd cap) (sigAd n m V K q (G ⊕ L) GI GH cap p.1 p.2) Z))) :=
  (signalRO_payCorr n m V K q gpow dh ekey prf aux (SPay.env uid) hcorr cap hK Gd priv hkey hcdh
    hdh hinj).weaken_hist fun ν pre x hR hall =>
      decide_eq_true (userCorr_sesTrace cap ν dir _ (x :: pre) (hR.nodup.of_map _) hall)

end Group

end CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth
