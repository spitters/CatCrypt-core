/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.KSGen.NoiseIKProt

/-!
# WireGuard (Noise_IKpsk2) as a protocol over the generic key-schedule square

The handshake of WireGuard as activation programs over the key schedule `wgSpec` of
`NoiseIK.lean`: the four `MixKey` stages of Noise IK, then the stage `MixKeyAndHash(psk)` (`P5`,
from the chaining key `CK4` and the pre-shared key at the base name `Q`, with outputs `CK5`,
`TAU`, `K5`), the tag of the empty payload of message 2 under `K5`, and `Split()` (`P6`, the
transport keys `T1`, `T2`).

**The pre-shared key.** The pre-shared key of a pair of parties is a key of the base name `Q`,
registered at its first use by a session of the pair (`pskProg`) at the handle `.base .Q q`, with
`q` the number of pre-shared keys registered so far; both orders of the pair share the index. A
key of the key schedule is registered with `set h hon k`: the ideal key package draws an honest key
from `u` and ignores `k`, the real package keeps `k`. The programs of `GProg` have no sampling node
of their own, so the value of an honest pre-shared key in the real world is `pskOf` of a key pair
drawn by a `keygen` node (decision D6 of the report: the real-world pre-shared keys have the
distribution of `pskOf` under the key distribution of the algorithms; the square needs it to be
`u`).

**Corruption of a pre-shared key.** The event `corruptPsk i j v` sets the pre-shared key of the
pair `(i, j)` to the adversary's value `v`, registered as a dishonest key at its first use. A
corruption after the first use is refused: the key schedule cannot turn an honest key dishonest,
and a late reveal of an honest key distinguishes the real and the ideal key schedule
(`lateB_real`, `lateB_ideal` of `DHReveal.lean`). With a corrupt pre-shared key the security of a
session rests on the Diffie–Hellman stages, as for Noise IK; the corruption of a pre-shared key is
not a call of the functionality.

**The session identifier (a model deviation).** The tags take the transcripts of `IKTr`, which
include the session identifier, as a prologue that both sides mix into the hash. WireGuard has no
such prologue (its sender and receiver indices are not authenticated). Without it the
cross-wiring of `NoiseIKProt.lean` applies against `F_AKE` with session identifiers chosen by the
environment. The results over `wgProt` are thus about WireGuard with an `sid` prologue
(decision D5 of the report: a functionality with post-specified session identifiers would remove
the deviation).

## Main definitions

* `WGEv`, `WGSt` — the adversary events (those of Noise IK and `corruptPsk`) and the state.
* `wgMixP`, `wgPskP`, `wgTagP`, `wgSplitP`, `pskProg` — a `MixKey`, `MixKeyAndHash(psk)`, a tag,
  `Split()`, the pre-shared key of a pair.
* `wgSend1`, `wgRecv1`, `wgRecv2`, `wgAdv`, `wgHon`, `wgProt`, `wgHooks` — the activations, the
  protocol and the simulator hooks.

## Main results

* `allRet_wgSend1`, `allRet_pskProg`, `allRet_wgAdv_corruptPsk` — the events that complete no
  session keep the records and the completion data.
* `allRet_wgRecv1_frame`, `allRet_wgRecv2_frame` — `recv1` and `recv2` change the records and the
  completion data only by the key and the completion data of their own session (`WGFrame`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.KSGen

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.TLS.KeySchedule (IH)

/-! ## The protocol -/

/-- The events of the adversary port of WireGuard: those of Noise IK and the corruption of the
pre-shared key of a pair of parties with the adversary's value. -/
inductive WGEv (W Sec : Type) where
  | idle
  | poll
  /-- The static share of a party. -/
  | pub (pid : PartyId)
  /-- Corrupt a party: its static exponent. -/
  | corrupt (pid : PartyId)
  /-- Set the pre-shared key of the pair `(i, j)` to the adversary's value `v`. -/
  | corruptPsk (i j : PartyId) (v : Sec)
  /-- The initiator session sends message 1. -/
  | send1 (sid : SessionId) (pid : PartyId)
  /-- The responder session receives message 1: ephemeral, static share and the two tags. -/
  | recv1 (sid : SessionId) (pid : PartyId) (E S : W) (c₁ c₂ : Sec)
  /-- The initiator session receives message 2: ephemeral share and the tag under `K5`. -/
  | recv2 (sid : SessionId) (pid : PartyId) (E : W) (c : Sec)

/-- **The state of WireGuard**: that of Noise IK (with the handle of the chaining key `CK2` of an
initiator after message 1) and the pre-shared keys: the index of the registered key of a pair, the
adversary's value of a corrupt pair, the number of registered keys. -/
structure WGSt (W A Sec : Type) where
  st : St (Sec × Sec)
  lt : PartyId → Option (ℕ × W)
  eph : Inst → Option (ℕ × W)
  gen : List W
  ini : Inst → Option (GH WGName (IH W) A)
  sent1 : PartyId → List (W × W)
  sent2 : PartyId → List (W × W)
  done : Inst → Option (W × W)
  pskIx : PartyId → PartyId → Option ℕ
  pskBad : PartyId → PartyId → Option Sec
  nPsk : ℕ

variable {Sc W A Hs Sec Tr VK SK Sig α : Type} [DecidableEq W] [DecidableEq Sec]

/-- The programs of WireGuard. -/
abbrev WGProg (Sc W A Hs Sec Tr VK SK Sig α : Type) : Type :=
  KProg WGName HLab (IH W) (Unit ⊕ ℕ) (W ⊕ Option Sc) W A Hs Sec Tr VK SK Sig α

/-- The initial state. -/
def wgInit : WGSt W A Sec :=
  ⟨initSt, fun _ => none, fun _ => none, [], fun _ => none, fun _ => [], fun _ => [],
    fun _ => none, fun _ _ => none, fun _ _ => none, 0⟩

/-- Continue with a share generated by the source. -/
def wgAskGen (fail : WGProg Sc W A Hs Sec Tr VK SK Sig α)
    (k : W → WGProg Sc W A Hs Sec Tr VK SK Sig α) : WGProg Sc W A Hs Sec Tr VK SK Sig α :=
  .ask ⟨.src .DH, .srcOwn (.inl ())⟩ fun a =>
    match a.2 with
    | .hdl _ => fail
    | .key _ _ => fail
    | .dig _ => fail
    | .srcA (.inl X) => k X
    | .srcA (.inr _) => fail
    | .srcX _ => fail
    | .refuse => fail
    | .abort => fail
    | .win => fail

/-- Continue with the exponent `i` revealed by the source, if any. -/
def wgAskReveal (i : ℕ) (k : Option Sc → WGProg Sc W A Hs Sec Tr VK SK Sig α) :
    WGProg Sc W A Hs Sec Tr VK SK Sig α :=
  .ask ⟨.src .DH, .srcOwn (.inr i)⟩ fun a =>
    match a.2 with
    | .hdl _ => k none
    | .key _ _ => k none
    | .dig _ => k none
    | .srcA (.inl _) => k none
    | .srcA (.inr o) => k o
    | .srcX _ => k none
    | .refuse => k none
    | .abort => k none
    | .win => k none

/-- A new exponent: its index is the number of shares generated so far. -/
def wgGenProg (s : WGSt W A Sec) (fail : WGProg Sc W A Hs Sec Tr VK SK Sig α)
    (k : ℕ × W → WGSt W A Sec → WGProg Sc W A Hs Sec Tr VK SK Sig α) :
    WGProg Sc W A Hs Sec Tr VK SK Sig α :=
  wgAskGen fail fun X => k (s.gen.length, X) { s with gen := s.gen ++ [X] }

/-- The static exponent of the party `pid`, generated at its first use. -/
def wgLtProg (s : WGSt W A Sec) (pid : PartyId) (fail : WGProg Sc W A Hs Sec Tr VK SK Sig α)
    (k : ℕ × W → WGSt W A Sec → WGProg Sc W A Hs Sec Tr VK SK Sig α) :
    WGProg Sc W A Hs Sec Tr VK SK Sig α :=
  match s.lt pid with
  | some l => k l s
  | none => wgGenProg s fail fun l s₁ => k l { s₁ with lt := Function.update s₁.lt pid (some l) }

/-- The state with the pre-shared key of the pair `(i, j)` (both orders) registered at the index
`q`, and one more registered key. -/
def wgRegPsk (s : WGSt W A Sec) (i j : PartyId) (q : ℕ) : WGSt W A Sec :=
  { s with
    pskIx := fun a b => if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then some q else s.pskIx a b
    nPsk := s.nPsk + 1 }

/-- **The pre-shared key of the pair `(i, j)`**: the index of its registered key; at its first
use it is registered at `.base .Q s.nPsk`, as a dishonest key with the adversary's value of a
corrupt pair, else as an honest key with the value `pskOf` of a key pair of the algorithms. -/
def pskProg (pskOf : SK → Sec) (s : WGSt W A Sec) (i j : PartyId)
    (fail : WGProg Sc W A Hs Sec Tr VK SK Sig α)
    (k : ℕ → WGSt W A Sec → WGProg Sc W A Hs Sec Tr VK SK Sig α) :
    WGProg Sc W A Hs Sec Tr VK SK Sig α :=
  match s.pskIx i j with
  | some q => k q s
  | none =>
    match s.pskBad i j with
    | some v => askHdlG ⟨.key .Q, .set (.base .Q s.nPsk) false v⟩ fail fun _ =>
        k s.nPsk (wgRegPsk s i j s.nPsk)
    | none => .keygen i fun l => askHdlG ⟨.key .Q, .set (.base .Q s.nPsk) true (pskOf l.2)⟩ fail
        fun _ => k s.nPsk (wgRegPsk s i j s.nPsk)

/-- The `MixKey` stages of WireGuard. -/
def wgSt (p ck c k : WGName) : Stage WGName HLab := ⟨p, ck, .dh .DH, [(c, .one), (k, .two)]⟩

/-- **A `MixKey`**: the stage with extracted name `p` from the chaining key at `hs` and the
source handle `sh`; the continuation receives the handles of the chaining key and of the cipher
key. -/
def wgMixP (a0 : A) (p ck c k : WGName) (hs : GH WGName (IH W) A) (sh : IH W)
    (fail : WGProg Sc W A Hs Sec Tr VK SK Sig α)
    (kk : GH WGName (IH W) A → GH WGName (IH W) A → WGProg Sc W A Hs Sec Tr VK SK Sig α) :
    WGProg Sc W A Hs Sec Tr VK SK Sig α :=
  stageProg (wgSt p ck c k) hs (.src .DH sh) (fun _ => a0) fail fun _ outs =>
    match outs with
    | [] => fail
    | [_] => fail
    | [hc, hk] => kk hc hk
    | _ :: _ :: _ :: _ => fail

/-- **`MixKeyAndHash(psk)`**: the stage `P5` from the chaining key at `hs` and the pre-shared key
at `.base .Q q`; the continuation receives the handles of the chaining key `CK5` and of the
cipher key `K5` (the value `TAU` goes into the hash, which the tags' transcripts stand for). -/
def wgPskP (a0 : A) (hs : GH WGName (IH W) A) (q : ℕ)
    (fail : WGProg Sc W A Hs Sec Tr VK SK Sig α)
    (kk : GH WGName (IH W) A → GH WGName (IH W) A → WGProg Sc W A Hs Sec Tr VK SK Sig α) :
    WGProg Sc W A Hs Sec Tr VK SK Sig α :=
  stageProg ⟨.P5, .CK4, .psk .Q, [(.CK5, .one), (.TAU, .two), (.K5, .three)]⟩ hs (.base .Q q)
    (fun _ => a0) fail fun _ outs =>
    match outs with
    | [] => fail
    | [_] => fail
    | [_, _] => fail
    | [hc, _, hk] => kk hc hk
    | _ :: _ :: _ :: _ :: _ => fail

/-- **A tag** under the key at the handle `h` of the name `n` at the transcript `t`. -/
def wgTagP (h : GH WGName (IH W) A) (n : WGName) (t : Tr)
    (fail : WGProg Sc W A Hs Sec Tr VK SK Sig α) (k : Sec → WGProg Sc W A Hs Sec Tr VK SK Sig α) :
    WGProg Sc W A Hs Sec Tr VK SK Sig α :=
  askKeyG ⟨.key n, .get h⟩ fail fun v hon => .mac h v hon t k

/-- **`Split()`**: the extract `P6` from the last chaining key at `hs` and the empty input, the
two transport keys and their values. -/
def wgSplitP (a0 : A) (hs : GH WGName (IH W) A) (fail : WGProg Sc W A Hs Sec Tr VK SK Sig α)
    (k : Sec × Sec → WGProg Sc W A Hs Sec Tr VK SK Sig α) : WGProg Sc W A Hs Sec Tr VK SK Sig α :=
  stageProg ⟨.P6, .CK5, .cnst .ZIKM, [(.T1, .one), (.T2, .two)]⟩ hs (.const .ZIKM) (fun _ => a0)
    fail fun _ outs =>
    match outs with
    | [] => fail
    | [_] => fail
    | [h₁, h₂] => askKeyG ⟨.key .T1, .get h₁⟩ fail fun v₁ _ =>
        askKeyG ⟨.key .T2, .get h₂⟩ fail fun v₂ _ => k (v₁, v₂)
    | _ :: _ :: _ :: _ => fail

/-- The state with the key `k` at the session `x`, completed with the data `d`. -/
def wgSetKey (s : WGSt W A Sec) (x : Inst) (k : Sec × Sec) (d : W × W) : WGSt W A Sec :=
  { s with
    st := match s.st.recs x with
      | some r => setRec s.st x { r with key := some k }
      | none => s.st
    done := Function.update s.done x (some d) }

variable (Tp : IKTr W Tr) (a0 : A) (pskOf : SK → Sec)

/-- The handle of the initial chaining key (a public constant registered at a base name). -/
def wgHck0 : GH WGName (IH W) A := .base .CK0 0

/-- **`send1`** at the initiator session `x`: as in Noise IK (`es`, the tag of the static key
under `K1`, `ss`, the tag of payload 1 under `K2`). -/
def wgSend1 (s : WGSt W A Sec) (x : Inst) :
    WGProg Sc W A Hs Sec Tr VK SK Sig (WGSt W A Sec × IKOut Sc W Sec) :=
  match s.st.recs x with
  | some r =>
    if r.role = .initiator ∧ r.key.isNone ∧ (s.eph x).isNone then
      wgLtProg s r.peer (.ret (s, .msg1 none)) fun lr s₁ =>
      wgLtProg s₁ x.2 (.ret (s, .msg1 none)) fun li s₂ =>
      wgGenProg s₂ (.ret (s, .msg1 none)) fun le s₃ =>
      wgMixP a0 .P1 .CK0 .CK1 .K1 wgHck0 (le.1, .inl lr.1) (.ret (s, .msg1 none)) fun hc₁ hk₁ =>
      wgTagP hk₁ .K1 (Tp.m1s x.1 lr.2 le.2 li.2) (.ret (s, .msg1 none)) fun c₁ =>
      wgMixP a0 .P2 .CK1 .CK2 .K2 hc₁ (li.1, .inl lr.1) (.ret (s, .msg1 none)) fun hc₂ hk₂ =>
      wgTagP hk₂ .K2 (Tp.m1p x.1 lr.2 le.2 li.2) (.ret (s, .msg1 none)) fun c₂ =>
      .ret ({ s₃ with
          eph := Function.update s₃.eph x (some le)
          ini := Function.update s₃.ini x (some hc₂)
          sent1 := Function.update s₃.sent1 x.2 ((le.2, li.2) :: s₃.sent1 x.2) },
        .msg1 (some (le.2, li.2, c₁, c₂)))
    else .ret (s, .msg1 none)
  | none => .ret (s, .msg1 none)

/-- **`recv1`** at the responder session `x` on message 1 `(E, S, c₁, c₂)`: as in Noise IK up to
`se`; then the pre-shared key of the pair, `MixKeyAndHash(psk)`, the tag of the empty payload 2
under `K5`; `Split()`; the session completes with `(E, E_r)`. -/
def wgRecv1 (filt : Bool) (s : WGSt W A Sec) (x : Inst) (E S : W) (c₁ c₂ : Sec) :
    WGProg Sc W A Hs Sec Tr VK SK Sig (WGSt W A Sec × IKOut Sc W Sec) :=
  match s.st.recs x with
  | some r =>
    if r.role = .responder ∧ r.key.isNone ∧ (s.eph x).isNone then
      wgLtProg s x.2 (.ret (s, .msg2 none)) fun lr s₁ =>
      wgLtProg s₁ r.peer (.ret (s, .msg2 none)) fun li s₂ =>
      if S = li.2 ∧ (!filt || s₂.st.corrupt r.peer || decide ((E, S) ∈ s₂.sent1 r.peer)) then
        wgMixP a0 .P1 .CK0 .CK1 .K1 wgHck0 (lr.1, peerH s₂.gen E) (.ret (s, .msg2 none))
          fun hc₁ hk₁ =>
        wgTagP hk₁ .K1 (Tp.m1s x.1 lr.2 E S) (.ret (s, .msg2 none)) fun v₁ =>
        wgMixP a0 .P2 .CK1 .CK2 .K2 hc₁ (lr.1, .inl li.1) (.ret (s, .msg2 none)) fun hc₂ hk₂ =>
        wgTagP hk₂ .K2 (Tp.m1p x.1 lr.2 E S) (.ret (s, .msg2 none)) fun v₂ =>
        if c₁ = v₁ ∧ c₂ = v₂ then
          wgGenProg s₂ (.ret (s, .msg2 none)) fun le s₃ =>
          wgMixP a0 .P3 .CK2 .CK3 .K3 hc₂ (le.1, peerH s₂.gen E) (.ret (s, .msg2 none))
            fun hc₃ _ =>
          wgMixP a0 .P4 .CK3 .CK4 .K4 hc₃ (le.1, .inl li.1) (.ret (s, .msg2 none)) fun hc₄ _ =>
          pskProg pskOf s₃ x.2 r.peer (.ret (s, .msg2 none)) fun q s₄ =>
          wgPskP a0 hc₄ q (.ret (s, .msg2 none)) fun hc₅ hk₅ =>
          wgTagP hk₅ .K5 (Tp.m2 x.1 lr.2 E S le.2) (.ret (s, .msg2 none)) fun c₅ =>
          wgSplitP a0 hc₅ (.ret (s, .msg2 none)) fun k =>
          .ret (wgSetKey { s₄ with
              eph := Function.update s₄.eph x (some le)
              sent2 := Function.update s₄.sent2 x.2 ((E, le.2) :: s₄.sent2 x.2) } x k (E, le.2),
            .msg2 (some (le.2, c₅)))
        else .ret (s, .msg2 none)
      else .ret (s, .msg2 none)
    else .ret (s, .msg2 none)
  | none => .ret (s, .msg2 none)

/-- **`recv2`** at the initiator session `x` on message 2 `(E, c)`: `ee`, `se`, the pre-shared key
of the pair, `MixKeyAndHash(psk)`, the tag under `K5` is checked; with the filter the peer is
corrupt or sent `(E_i, E)`; `Split()`; the session completes with `(E_i, E)`. -/
def wgRecv2 (filt : Bool) (s : WGSt W A Sec) (x : Inst) (E : W) (c : Sec) :
    WGProg Sc W A Hs Sec Tr VK SK Sig (WGSt W A Sec × IKOut Sc W Sec) :=
  match s.st.recs x with
  | none => .ret (s, .ack)
  | some r =>
    match s.eph x with
    | none => .ret (s, .ack)
    | some le =>
      match s.ini x with
      | none => .ret (s, .ack)
      | some hc₂ =>
        match s.lt x.2 with
        | none => .ret (s, .ack)
        | some li =>
          match s.lt r.peer with
          | none => .ret (s, .ack)
          | some lr =>
            if r.role = .initiator ∧ r.key.isNone ∧
                (!filt || s.st.corrupt r.peer || decide ((le.2, E) ∈ s.sent2 r.peer)) then
              wgMixP a0 .P3 .CK2 .CK3 .K3 hc₂ (le.1, peerH s.gen E) (.ret (s, .ack)) fun hc₃ _ =>
              wgMixP a0 .P4 .CK3 .CK4 .K4 hc₃ (li.1, peerH s.gen E) (.ret (s, .ack))
                fun hc₄ _ =>
              pskProg pskOf s x.2 r.peer (.ret (s, .ack)) fun q s₁ =>
              wgPskP a0 hc₄ q (.ret (s, .ack)) fun hc₅ hk₅ =>
              wgTagP hk₅ .K5 (Tp.m2 x.1 lr.2 le.2 li.2 E) (.ret (s, .ack)) fun v =>
              if c = v then
                wgSplitP a0 hc₅ (.ret (s, .ack)) fun k => .ret (wgSetKey s₁ x k (le.2, E), .ack)
              else .ret (s, .ack)
            else .ret (s, .ack)

/-- **The corruption of a pre-shared key**: before the first use of the key of the pair `(i, j)`
its value (both orders) is the adversary's `v`; after the first use it is refused. -/
def wgCorruptPsk (s : WGSt W A Sec) (i j : PartyId) (v : Sec) : WGSt W A Sec :=
  match s.pskIx i j with
  | some _ => s
  | none => { s with
      pskBad := fun a b => if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then some v else s.pskBad a b }

/-- **A step of the adversary port of WireGuard.** -/
def wgAdv (filt : Bool) (s : WGSt W A Sec) :
    WGEv W Sec → WGProg Sc W A Hs Sec Tr VK SK Sig (WGSt W A Sec × IKOut Sc W Sec)
  | .idle => .ret (s, .ack)
  | .poll => .ret ({ s with st := (pollStep s.st).1 }, .notice (pollStep s.st).2)
  | .pub pid => wgLtProg s pid (.ret (s, .pub none)) fun l s₁ => .ret (s₁, .pub (some l.2))
  | .corrupt pid =>
    if pendG s.st pid then .ret (s, .ack) else
      match s.lt pid with
      | some l => wgAskReveal l.1 fun o => .ret ({ s with st := corruptStep s.st pid }, .secret o)
      | none => .ret ({ s with st := corruptStep s.st pid }, .secret none)
  | .corruptPsk i j v => .ret (wgCorruptPsk s i j v, .ack)
  | .send1 sid pid => wgSend1 Tp a0 s (sid, pid)
  | .recv1 sid pid E S c₁ c₂ => wgRecv1 Tp a0 pskOf filt s (sid, pid) E S c₁ c₂
  | .recv2 sid pid E c => wgRecv2 Tp a0 pskOf filt s (sid, pid) E c

/-- A step of the honest port: a new session, or the key of a session. -/
def wgHon (s : WGSt W A Sec) : HEv → HOut (Sec × Sec) × WGSt W A Sec
  | .newSession sid pid peer role => (.ok, { s with st := addSession s.st (sid, pid) peer role })
  | .getKey sid pid => (.key (keyOf s.st (sid, pid)), s)

/-- **WireGuard as a protocol over the key schedule.** -/
def wgProt : GProt WGName HLab (IH W) (Unit ⊕ ℕ) (W ⊕ Option Sc) W A Hs Sec Tr VK SK Sig
    (WGSt W A Sec) (HEv ⊕ WGEv W Sec) (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) where
  init := wgInit
  step filt s
    | .inl h => .ret ((wgHon s h).2, .inl (wgHon s h).1)
    | .inr e => (wgAdv Tp a0 pskOf filt s e).bind fun p => .ret (p.1, .inr p.2)

/-- **The simulator hooks of WireGuard**: those of Noise IK; the corruption of a pre-shared key
completes no session and is no call of the functionality. -/
def wgHooks : SimHooks (WGSt W A Sec) (WGEv W Sec) (IKOut Sc W Sec) (Sec × Sec) (W × W) where
  st := WGSt.st
  done := WGSt.done
  deliverAt
    | .idle => none
    | .poll => none
    | .pub _ => none
    | .corrupt _ => none
    | .corruptPsk _ _ _ => none
    | .send1 _ _ => none
    | .recv1 sid pid _ _ _ _ => some (sid, pid)
    | .recv2 sid pid _ _ => some (sid, pid)
  react s₀ s₁
    | .idle => none
    | .poll => some (.poll, s₁)
    | .pub _ => none
    | .corrupt pid => if pendG s₀.st pid then none else some (.corrupt pid, s₁)
    | .corruptPsk _ _ _ => none
    | .send1 _ _ => none
    | .recv1 _ _ _ _ _ _ => none
    | .recv2 _ _ _ _ => none
  ack := .ack

/-! ## The events that complete no session keep the records -/

section Frames

omit [DecidableEq W] [DecidableEq Sec] in
theorem allRet_wgGenProg (s : WGSt W A Sec) {β : Type} {P : β → Prop}
    {fail : WGProg Sc W A Hs Sec Tr VK SK Sig β}
    {k : ℕ × W → WGSt W A Sec → WGProg Sc W A Hs Sec Tr VK SK Sig β} (hf : GProg.AllRet P fail)
    (hk : ∀ l s₁, s₁.st = s.st → s₁.done = s.done → GProg.AllRet P (k l s₁)) :
    GProg.AllRet P (wgGenProg s fail k) := by
  intro r
  rcases r with ⟨_, c⟩
  rcases c with _ | _ | _ | (X | o) | _ | _ | _ | _ | _
  all_goals first | exact hf | exact hk _ _ rfl rfl

omit [DecidableEq W] [DecidableEq Sec] in
theorem allRet_wgLtProg (s : WGSt W A Sec) (pid : PartyId) {β : Type} {P : β → Prop}
    {fail : WGProg Sc W A Hs Sec Tr VK SK Sig β}
    {k : ℕ × W → WGSt W A Sec → WGProg Sc W A Hs Sec Tr VK SK Sig β} (hf : GProg.AllRet P fail)
    (hk : ∀ l s₁, s₁.st = s.st → s₁.done = s.done → GProg.AllRet P (k l s₁)) :
    GProg.AllRet P (wgLtProg s pid fail k) := by
  unfold wgLtProg
  rcases s.lt pid with _ | l
  · exact allRet_wgGenProg s hf fun l s₁ h1 h2 => hk l _ h1 h2
  · exact hk l s rfl rfl

omit [DecidableEq W] [DecidableEq Sec] in
/-- **The pre-shared key of a pair keeps the records and the completion data.** -/
theorem allRet_pskProg (s : WGSt W A Sec) (i j : PartyId) {β : Type} {P : β → Prop}
    {fail : WGProg Sc W A Hs Sec Tr VK SK Sig β}
    {k : ℕ → WGSt W A Sec → WGProg Sc W A Hs Sec Tr VK SK Sig β} (hf : GProg.AllRet P fail)
    (hk : ∀ q s₁, s₁.st = s.st → s₁.done = s.done → GProg.AllRet P (k q s₁)) :
    GProg.AllRet P (pskProg pskOf s i j fail k) := by
  unfold pskProg
  rcases s.pskIx i j with _ | q
  · rcases s.pskBad i j with _ | v
    · exact fun l => allRet_askHdlG _ hf fun _ => hk _ _ rfl rfl
    · exact allRet_askHdlG _ hf fun _ => hk _ _ rfl rfl
  · exact hk q s rfl rfl

omit [DecidableEq W] [DecidableEq Sec] in
theorem allRet_wgMixP {β : Type} {P : β → Prop} (p ck c kn : WGName) (hs : GH WGName (IH W) A)
    (sh : IH W) {fail : WGProg Sc W A Hs Sec Tr VK SK Sig β}
    {kk : GH WGName (IH W) A → GH WGName (IH W) A → WGProg Sc W A Hs Sec Tr VK SK Sig β}
    (hf : GProg.AllRet P fail) (hk : ∀ h₁ h₂, GProg.AllRet P (kk h₁ h₂)) :
    GProg.AllRet P (wgMixP a0 p ck c kn hs sh fail kk) :=
  allRet_stageProg _ _ _ _ hf fun _ outs => by
    rcases outs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    all_goals first | exact hf | exact hk _ _

omit [DecidableEq W] [DecidableEq Sec] in
theorem allRet_wgPskP {β : Type} {P : β → Prop} (hs : GH WGName (IH W) A) (q : ℕ)
    {fail : WGProg Sc W A Hs Sec Tr VK SK Sig β}
    {kk : GH WGName (IH W) A → GH WGName (IH W) A → WGProg Sc W A Hs Sec Tr VK SK Sig β}
    (hf : GProg.AllRet P fail) (hk : ∀ h₁ h₂, GProg.AllRet P (kk h₁ h₂)) :
    GProg.AllRet P (wgPskP a0 hs q fail kk) :=
  allRet_stageProg _ _ _ _ hf fun _ outs => by
    rcases outs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
    all_goals first | exact hf | exact hk _ _

omit [DecidableEq W] [DecidableEq Sec] in
theorem allRet_wgTagP {β : Type} {P : β → Prop} (h : GH WGName (IH W) A) (n : WGName) (t : Tr)
    {fail : WGProg Sc W A Hs Sec Tr VK SK Sig β} {k : Sec → WGProg Sc W A Hs Sec Tr VK SK Sig β}
    (hf : GProg.AllRet P fail) (hk : ∀ v, GProg.AllRet P (k v)) :
    GProg.AllRet P (wgTagP h n t fail k) :=
  allRet_askKeyG _ hf fun _ _ _ => hk _

omit [DecidableEq W] [DecidableEq Sec] in
theorem allRet_wgSplitP {β : Type} {P : β → Prop} (hs : GH WGName (IH W) A)
    {fail : WGProg Sc W A Hs Sec Tr VK SK Sig β}
    {k : Sec × Sec → WGProg Sc W A Hs Sec Tr VK SK Sig β}
    (hf : GProg.AllRet P fail) (hk : ∀ kk, GProg.AllRet P (k kk)) :
    GProg.AllRet P (wgSplitP a0 hs fail k) :=
  allRet_stageProg _ _ _ _ hf fun _ outs => by
    rcases outs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · exact hf
    · exact hf
    · exact allRet_askKeyG _ hf fun _ _ => allRet_askKeyG _ hf fun _ _ => hk _
    · exact hf

omit [DecidableEq W] [DecidableEq Sec] in
/-- **`send1` keeps the records and the completion data.** -/
theorem allRet_wgSend1 (s : WGSt W A Sec) (x : Inst) :
    GProg.AllRet (fun p : WGSt W A Sec × IKOut Sc W Sec => p.1.st = s.st ∧ p.1.done = s.done)
      (wgSend1 (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 s x) := by
  unfold wgSend1
  rcases hr : s.st.recs x with _ | r
  · exact ⟨rfl, rfl⟩
  · simp only
    split_ifs
    · refine allRet_wgLtProg _ _ ⟨rfl, rfl⟩ fun lr s₁ h1 h2 => ?_
      refine allRet_wgLtProg _ _ ⟨rfl, rfl⟩ fun li s₂ h3 h4 => ?_
      refine allRet_wgGenProg _ ⟨rfl, rfl⟩ fun le s₃ h5 h6 => ?_
      refine allRet_wgMixP a0 _ _ _ _ _ _ ⟨rfl, rfl⟩ fun hc₁ hk₁ => ?_
      refine allRet_wgTagP _ _ _ ⟨rfl, rfl⟩ fun c₁ => ?_
      refine allRet_wgMixP a0 _ _ _ _ _ _ ⟨rfl, rfl⟩ fun hc₂ hk₂ => ?_
      refine allRet_wgTagP _ _ _ ⟨rfl, rfl⟩ fun c₂ => ?_
      exact ⟨by simp [h5, h3, h1], by simp [h6, h4, h2]⟩
    · exact ⟨rfl, rfl⟩

omit [DecidableEq W] [DecidableEq Sec] in
/-- **The corruption of a pre-shared key keeps the records and the completion data.** -/
theorem wgCorruptPsk_st (s : WGSt W A Sec) (i j : PartyId) (v : Sec) :
    (wgCorruptPsk s i j v).st = s.st ∧ (wgCorruptPsk s i j v).done = s.done := by
  unfold wgCorruptPsk
  rcases s.pskIx i j with _ | q
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

omit [DecidableEq W] [DecidableEq Sec] in
/-- **A late corruption of a pre-shared key is refused**: after the first use of the key of a
pair the state is unchanged. -/
theorem wgCorruptPsk_late (s : WGSt W A Sec) (i j : PartyId) (v : Sec) (q : ℕ)
    (hq : s.pskIx i j = some q) : wgCorruptPsk s i j v = s := by
  simp [wgCorruptPsk, hq]

/-- The change of the records and the completion data at `recv1` or `recv2` of the session `x`:
none, or the key and the completion data of `x` set on a record of `x` with no key. -/
def WGFrame (s : WGSt W A Sec) (x : Inst) (s₁ : WGSt W A Sec) : Prop :=
  (s₁.st = s.st ∧ s₁.done = s.done) ∨
    ∃ (r : Rec (Sec × Sec)) (kk : Sec × Sec) (d : W × W) (s' : WGSt W A Sec),
      s.st.recs x = some r ∧ r.key = none ∧ s'.st = s.st ∧ s₁ = wgSetKey s' x kk d

/-- **`recv1` changes the records only by the key of its session.** -/
theorem allRet_wgRecv1_frame (filt : Bool) (s : WGSt W A Sec) (x : Inst) (E S : W)
    (c₁ c₂ : Sec) :
    GProg.AllRet (fun p : WGSt W A Sec × IKOut Sc W Sec => WGFrame s x p.1)
      (wgRecv1 (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf filt s x E S c₁ c₂) := by
  unfold wgRecv1
  rcases hr : s.st.recs x with _ | r
  · exact .inl ⟨rfl, rfl⟩
  · simp only
    split_ifs with h0
    · refine allRet_wgLtProg _ _ (.inl ⟨rfl, rfl⟩) fun lr s₁ h1 h2 => ?_
      refine allRet_wgLtProg _ _ (.inl ⟨rfl, rfl⟩) fun li s₂ h3 h4 => ?_
      split_ifs
      · refine allRet_wgMixP a0 _ _ _ _ _ _ (.inl ⟨rfl, rfl⟩) fun hc₁ hk₁ => ?_
        refine allRet_wgTagP _ _ _ (.inl ⟨rfl, rfl⟩) fun v₁ => ?_
        refine allRet_wgMixP a0 _ _ _ _ _ _ (.inl ⟨rfl, rfl⟩) fun hc₂ hk₂ => ?_
        refine allRet_wgTagP _ _ _ (.inl ⟨rfl, rfl⟩) fun v₂ => ?_
        split_ifs
        · refine allRet_wgGenProg _ (.inl ⟨rfl, rfl⟩) fun le s₃ h5 h6 => ?_
          refine allRet_wgMixP a0 _ _ _ _ _ _ (.inl ⟨rfl, rfl⟩) fun hc₃ _ => ?_
          refine allRet_wgMixP a0 _ _ _ _ _ _ (.inl ⟨rfl, rfl⟩) fun hc₄ _ => ?_
          refine allRet_pskProg pskOf _ _ _ (.inl ⟨rfl, rfl⟩) fun q s₄ h7 h8 => ?_
          refine allRet_wgPskP a0 _ _ (.inl ⟨rfl, rfl⟩) fun hc₅ hk₅ => ?_
          refine allRet_wgTagP _ _ _ (.inl ⟨rfl, rfl⟩) fun c₅ => ?_
          refine allRet_wgSplitP a0 _ (.inl ⟨rfl, rfl⟩) fun kk => ?_
          refine .inr ⟨r, kk, _, _, hr, ?_, ?_, rfl⟩
          · simpa using h0.2.1
          · simp [h7, h5, h3, h1]
        · exact .inl ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩

/-- **`recv2` changes the records only by the key of its session.** -/
theorem allRet_wgRecv2_frame (filt : Bool) (s : WGSt W A Sec) (x : Inst) (E : W) (c : Sec) :
    GProg.AllRet (fun p : WGSt W A Sec × IKOut Sc W Sec => WGFrame s x p.1)
      (wgRecv2 (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf filt s x E c) := by
  unfold wgRecv2
  rcases hr : s.st.recs x with _ | r
  · exact .inl ⟨rfl, rfl⟩
  · simp only
    rcases s.eph x with _ | le
    · exact .inl ⟨rfl, rfl⟩
    rcases s.ini x with _ | hc₂
    · exact .inl ⟨rfl, rfl⟩
    rcases s.lt x.2 with _ | li
    · exact .inl ⟨rfl, rfl⟩
    rcases s.lt r.peer with _ | lr
    · exact .inl ⟨rfl, rfl⟩
    simp only
    split_ifs with h0
    · refine allRet_wgMixP a0 _ _ _ _ _ _ (.inl ⟨rfl, rfl⟩) fun hc₃ _ => ?_
      refine allRet_wgMixP a0 _ _ _ _ _ _ (.inl ⟨rfl, rfl⟩) fun hc₄ _ => ?_
      refine allRet_pskProg pskOf _ _ _ (.inl ⟨rfl, rfl⟩) fun q s₁ h1 h2 => ?_
      refine allRet_wgPskP a0 _ _ (.inl ⟨rfl, rfl⟩) fun hc₅ hk₅ => ?_
      refine allRet_wgTagP _ _ _ (.inl ⟨rfl, rfl⟩) fun v => ?_
      split_ifs
      · refine allRet_wgSplitP a0 _ (.inl ⟨rfl, rfl⟩) fun kk => ?_
        exact .inr ⟨r, kk, _, s₁, hr, by simpa using h0.2.1, h1, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩

end Frames

end CatCrypt.Crypto.AKE.KSGen
