/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.KSGen.DHReveal
public import CatCryptCore.Crypto.AKE.KSGen.CoupleG
public import CatCryptCore.Crypto.AKE.KSGen.NoiseIKObl

/-!
# Noise IK as a protocol over the generic key-schedule square

The Noise pattern IK (`<- s ... -> e, es, s, ss  <- e, ee, se`) as activation programs over the
key-schedule instance `ikInstA` (the source with adaptive reveal of `DHReveal.lean`), with the
simulator hooks of the generic square. This is the instance that the obligations of
`gap_le_of_obligations` are stated for.

**Model.** The source generates every exponent: the static exponent of a party at its first use
(`ltProg`), the ephemeral of a session at `send1` (initiator) or `recv1` (responder). The protocol
keeps the list `gen` of generated shares in order, so that a received share that is a generated
share is named by its index (`peerH`), as the source's handles require. A `MixKey` is one stage of
`ikSpec` (`mixP`); the tags of the authenticated encryption are `mac` nodes under the cipher keys
`K1`, `K2`, `K4` at the transcripts of `IKTr` (the static key `s_i` is sent with a tag, not
encrypted: the identity hiding of IK is not a goal of `F_AKE`). `Split()` gives the key
`(T1, T2)`. A responder completes when it answers message 1; an initiator when it accepts message
2. With the filter (`filt`) a responder accepts message 1 only if its peer is corrupt or sent it,
and an initiator accepts message 2 only if its peer is corrupt or sent it. `corrupt pid` reveals
the static exponent of `pid` through the source (refused while `pendG` holds, as in TLS).

The completion data of a session is the pair of ephemeral shares `(E_i, E_r)`.

**The session identifier is bound by the tags.** The transcripts of `IKTr` take the session
identifier (in Noise: a prologue that both sides mix into `h`). Without it an adversary forwards
message 1 of the initiator session `(sid, A)` to a responder session `(sid', B)` and its answer
back: both complete with the same handles, hence the same key in the real world, while the
functionality, whose partner of `(sid, A)` is `(sid, B)`, gives them independent keys.

## Main definitions

* `IKTr`, `IKEv`, `IKOut`, `IKSt` — transcripts, adversary events and outputs, the state.
* `ltProg`, `mixP`, `splitP`, `tagP` — the static key of a party, a `MixKey`, `Split()`, a tag.
* `ikSend1`, `ikRecv1`, `ikRecv2`, `ikAdv`, `ikHon`, `ikProt` — the activations and the protocol.
* `ikHooks` — the simulator hooks: records, completion data, the events that complete a session
  (`recv1`, `recv2`), the calls of the functionality (`poll`, an accepted `corrupt`).

## Main results

* `GProg.AllRet`, `run_support_allRet` — a property of every returned value of an activation
  program holds of every outcome of its run.
* `ik_honOb_newSession` — **the obligation `HonOb` at `newSession`**.
* `ik_quietOb_idle`, `ik_quietOb_pub`, `ik_quietOb_send1` — **the obligation `QuietOb`** at the
  adversary events that change no record.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.KSGen

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.TLS.KeySchedule (IH)
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.XDijkstra (Couples Couples_pure Couples_bind Couples_same)

/-! ## Activation programs: returned values -/

namespace GProg

variable {Q R H T VK SK Sig Sec α : Type}

/-- Every returned value of the program satisfies `P`. -/
def AllRet (P : α → Prop) : GProg Q R H T VK SK Sig Sec α → Prop
  | .ret a => P a
  | .ask _ k => ∀ r, AllRet P (k r)
  | .keygen _ k => ∀ l, AllRet P (k l)
  | .sign _ _ _ k => ∀ s, AllRet P (k s)
  | .mac _ _ _ _ k => ∀ v, AllRet P (k v)

/-- **A property of every returned value holds of every outcome of a run.** -/
theorem run_support_allRet {S : Type} (Al : GAlg T VK SK Sig Sec) (O : S → Q → PMF (R × S))
    (P : α → Prop) : ∀ (p : GProg Q R H T VK SK Sig Sec α), AllRet P p → ∀ s,
      ∀ x ∈ (OracleAdv.run O (p.toAdv Al) s).support, P x.1
  | .ret a, h, s, x, hx => by
    simp only [toAdv, OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx
    subst hx
    exact h
  | .ask q k, h, s, x, hx => by
    simp only [toAdv, OracleAdv.run_query, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, -, hx⟩ := hx
    exact run_support_allRet Al O P (k y.1) (h y.1) y.2 x hx
  | .keygen _ k, h, s, x, hx => by
    simp only [toAdv, OracleAdv.run_rand, PMF.mem_support_bind_iff] at hx
    obtain ⟨l, -, hx⟩ := hx
    exact run_support_allRet Al O P (k l) (h l) s x hx
  | .sign _ _ _ k, h, s, x, hx => by
    simp only [toAdv, OracleAdv.run_rand, PMF.mem_support_bind_iff] at hx
    obtain ⟨l, -, hx⟩ := hx
    exact run_support_allRet Al O P (k l) (h l) s x hx
  | .mac _ key _ t k, h, s, x, hx => run_support_allRet Al O P (k (Al.mac key t)) (h _) s x hx

/-- The returned values of a bind. -/
theorem allRet_bind {β : Type} {P : β → Prop} (p : GProg Q R H T VK SK Sig Sec α)
    (f : α → GProg Q R H T VK SK Sig Sec β) (h : AllRet (fun a => AllRet P (f a)) p) :
    AllRet P (p.bind f) := by
  induction p with
  | ret a => exact h
  | ask q k ih => exact fun r => ih r (h r)
  | keygen pid k ih => exact fun l => ih l (h l)
  | sign pid sk t k ih => exact fun s => ih s (h s)
  | mac hd key hon t k ih => exact fun v => ih v (h v)

end GProg

section Gen

variable {N L SH SQ SA W A Hs Sec T VK SK Sig α : Type} {P : α → Prop}

theorem allRet_askHdlG (q : HQ N L SH SQ W A Hs Sec)
    {fail : KProg N L SH SQ SA W A Hs Sec T VK SK Sig α}
    {k : GH N SH A → KProg N L SH SQ SA W A Hs Sec T VK SK Sig α} (hf : GProg.AllRet P fail)
    (hk : ∀ h, GProg.AllRet P (k h)) : GProg.AllRet P (askHdlG q fail k) := by
  intro r
  rcases r with ⟨_, c⟩
  cases c <;> first | exact hf | exact hk _

theorem allRet_askKeyG (q : HQ N L SH SQ W A Hs Sec)
    {fail : KProg N L SH SQ SA W A Hs Sec T VK SK Sig α}
    {k : Sec → Bool → KProg N L SH SQ SA W A Hs Sec T VK SK Sig α} (hf : GProg.AllRet P fail)
    (hk : ∀ v b, GProg.AllRet P (k v b)) : GProg.AllRet P (askKeyG q fail k) := by
  intro r
  rcases r with ⟨_, c⟩
  cases c <;> first | exact hf | exact hk _ _

theorem allRet_xpdAll (hp : GH N SH A) (arg : N → A)
    {fail : KProg N L SH SQ SA W A Hs Sec T VK SK Sig α} (hf : GProg.AllRet P fail) :
    ∀ (ns : List N) {k : List (GH N SH A) → KProg N L SH SQ SA W A Hs Sec T VK SK Sig α},
      (∀ hs, GProg.AllRet P (k hs)) → GProg.AllRet P (xpdAll hp arg fail ns k)
  | [], _, hk => hk []
  | _ :: ns, _, hk => allRet_askHdlG _ hf fun _ => allRet_xpdAll hp arg hf ns fun _ => hk _

theorem allRet_stageProg (st : Stage N L) (hs hi : GH N SH A) (arg : N → A)
    {fail : KProg N L SH SQ SA W A Hs Sec T VK SK Sig α}
    {k : GH N SH A → List (GH N SH A) → KProg N L SH SQ SA W A Hs Sec T VK SK Sig α}
    (hf : GProg.AllRet P fail) (hk : ∀ hp hs', GProg.AllRet P (k hp hs')) :
    GProg.AllRet P (stageProg st hs hi arg fail k) :=
  allRet_askHdlG _ hf fun _ => allRet_xpdAll _ _ hf _ fun _ => hk _ _

end Gen

/-! ## The protocol -/

/-- The transcripts of Noise IK used as associated data of the tags: of the static key of the
initiator under `K1` and of payload 1 under `K2` (from the session identifier, the responder's
static share, the initiator's ephemeral and static shares), and of payload 2 under `K4` (with the
responder's ephemeral share). -/
structure IKTr (W Tr : Type) where
  /-- The associated data of the static key under `K1`. -/
  m1s : SessionId → W → W → W → Tr
  /-- The associated data of payload 1 under `K2`. -/
  m1p : SessionId → W → W → W → Tr
  /-- The associated data of payload 2 under `K4`. -/
  m2 : SessionId → W → W → W → W → Tr

/-- The events of the adversary port of Noise IK. -/
inductive IKEv (W Sec : Type) where
  | idle
  | poll
  /-- The static share of a party. -/
  | pub (pid : PartyId)
  /-- Corrupt a party: its static exponent. -/
  | corrupt (pid : PartyId)
  /-- The initiator session sends message 1. -/
  | send1 (sid : SessionId) (pid : PartyId)
  /-- The responder session receives message 1: ephemeral, static share and the two tags. -/
  | recv1 (sid : SessionId) (pid : PartyId) (E S : W) (c₁ c₂ : Sec)
  /-- The initiator session receives message 2: ephemeral share and tag. -/
  | recv2 (sid : SessionId) (pid : PartyId) (E : W) (c : Sec)

/-- The outputs of the adversary port of Noise IK. -/
inductive IKOut (Sc W Sec : Type) where
  | ack
  | notice (o : Option Notice)
  | pub (o : Option W)
  | secret (o : Option Sc)
  | msg1 (o : Option (W × W × Sec × Sec))
  | msg2 (o : Option (W × Sec))

/-- **The state of Noise IK**: records, corrupt parties and notices; the source index and share
of the static exponent of a party; the index and share of the ephemeral of a session; the
generated shares in order; the chaining-key handle of an initiator after message 1; the messages
1 (ephemeral, static share) and 2 (ephemerals) sent by a party; the completion data. -/
structure IKSt (W A Sec : Type) where
  st : St (Sec × Sec)
  lt : PartyId → Option (ℕ × W)
  eph : Inst → Option (ℕ × W)
  gen : List W
  ini : Inst → Option (GH IKName (IH W) A)
  sent1 : PartyId → List (W × W)
  sent2 : PartyId → List (W × W)
  done : Inst → Option (W × W)

variable {Sc W A Hs Sec Tr VK SK Sig α : Type} [DecidableEq W] [DecidableEq Sec]

/-- The programs of Noise IK. -/
abbrev IKProg (Sc W A Hs Sec Tr VK SK Sig α : Type) : Type :=
  KProg IKName HLab (IH W) (Unit ⊕ ℕ) (W ⊕ Option Sc) W A Hs Sec Tr VK SK Sig α

/-- The initial state. -/
def ikInit : IKSt W A Sec :=
  ⟨initSt, fun _ => none, fun _ => none, [], fun _ => none, fun _ => [], fun _ => [],
    fun _ => none⟩

/-- A share as the peer of a source handle: its index when it is a generated share. -/
def peerH (gen : List W) (Y : W) : ℕ ⊕ W :=
  match gen.findIdx? (fun y => decide (y = Y)) with
  | some j => .inl j
  | none => .inr Y

/-- Continue with a share generated by the source. -/
def askGen (fail : IKProg Sc W A Hs Sec Tr VK SK Sig α)
    (k : W → IKProg Sc W A Hs Sec Tr VK SK Sig α) : IKProg Sc W A Hs Sec Tr VK SK Sig α :=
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
def askReveal (i : ℕ) (k : Option Sc → IKProg Sc W A Hs Sec Tr VK SK Sig α) :
    IKProg Sc W A Hs Sec Tr VK SK Sig α :=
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
def genProg (s : IKSt W A Sec) (fail : IKProg Sc W A Hs Sec Tr VK SK Sig α)
    (k : ℕ × W → IKSt W A Sec → IKProg Sc W A Hs Sec Tr VK SK Sig α) :
    IKProg Sc W A Hs Sec Tr VK SK Sig α :=
  askGen fail fun X => k (s.gen.length, X) { s with gen := s.gen ++ [X] }

/-- The static exponent of the party `pid`, generated at its first use. -/
def ltProg (s : IKSt W A Sec) (pid : PartyId) (fail : IKProg Sc W A Hs Sec Tr VK SK Sig α)
    (k : ℕ × W → IKSt W A Sec → IKProg Sc W A Hs Sec Tr VK SK Sig α) :
    IKProg Sc W A Hs Sec Tr VK SK Sig α :=
  match s.lt pid with
  | some l => k l s
  | none => genProg s fail fun l s₁ => k l { s₁ with lt := Function.update s₁.lt pid (some l) }

/-- The stages of Noise IK. -/
def ikSt (p ck c k : IKName) : Stage IKName HLab := ⟨p, ck, .dh .DH, [(c, .one), (k, .two)]⟩

/-- **A `MixKey`**: the stage with extracted name `p` from the chaining key at `hs` and the
source handle `sh`; the continuation receives the handles of the chaining key and of the cipher
key. -/
def mixP (a0 : A) (p ck c k : IKName) (hs : GH IKName (IH W) A) (sh : IH W)
    (fail : IKProg Sc W A Hs Sec Tr VK SK Sig α)
    (kk : GH IKName (IH W) A → GH IKName (IH W) A → IKProg Sc W A Hs Sec Tr VK SK Sig α) :
    IKProg Sc W A Hs Sec Tr VK SK Sig α :=
  stageProg (ikSt p ck c k) hs (.src .DH sh) (fun _ => a0) fail fun _ outs =>
    match outs with
    | [] => fail
    | [_] => fail
    | [hc, hk] => kk hc hk
    | _ :: _ :: _ :: _ => fail

/-- **A tag** under the key at the handle `h` of the name `n` at the transcript `t`. -/
def tagP (h : GH IKName (IH W) A) (n : IKName) (t : Tr)
    (fail : IKProg Sc W A Hs Sec Tr VK SK Sig α) (k : Sec → IKProg Sc W A Hs Sec Tr VK SK Sig α) :
    IKProg Sc W A Hs Sec Tr VK SK Sig α :=
  askKeyG ⟨.key n, .get h⟩ fail fun v hon => .mac h v hon t k

/-- **`Split()`**: the extract from the last chaining key at `hs` and the empty input, the two
transport keys and their values. -/
def splitP (a0 : A) (hs : GH IKName (IH W) A) (fail : IKProg Sc W A Hs Sec Tr VK SK Sig α)
    (k : Sec × Sec → IKProg Sc W A Hs Sec Tr VK SK Sig α) : IKProg Sc W A Hs Sec Tr VK SK Sig α :=
  stageProg ⟨.P5, .CK4, .cnst .ZIKM, [(.T1, .one), (.T2, .two)]⟩ hs (.const .ZIKM) (fun _ => a0)
    fail fun _ outs =>
    match outs with
    | [] => fail
    | [_] => fail
    | [h₁, h₂] => askKeyG ⟨.key .T1, .get h₁⟩ fail fun v₁ _ =>
        askKeyG ⟨.key .T2, .get h₂⟩ fail fun v₂ _ => k (v₁, v₂)
    | _ :: _ :: _ :: _ => fail

/-- The state with the key `k` at the session `x`, completed with the data `d`. -/
def ikSetKey (s : IKSt W A Sec) (x : Inst) (k : Sec × Sec) (d : W × W) : IKSt W A Sec :=
  { s with
    st := match s.st.recs x with
      | some r => setRec s.st x { r with key := some k }
      | none => s.st
    done := Function.update s.done x (some d) }

variable (Tp : IKTr W Tr) (a0 : A)

/-- The handle of the initial chaining key (a public constant registered at a base name). -/
def hck0 : GH IKName (IH W) A := .base .CK0 0

/-- **`send1`** at the initiator session `x`: the static exponents of the party and of its peer,
a new ephemeral `E_i`; `es` (ephemeral with the peer's static), the tag of the static key under
`K1`; `ss` (static with static), the tag of payload 1 under `K2`. -/
def ikSend1 (s : IKSt W A Sec) (x : Inst) :
    IKProg Sc W A Hs Sec Tr VK SK Sig (IKSt W A Sec × IKOut Sc W Sec) :=
  match s.st.recs x with
  | some r =>
    if r.role = .initiator ∧ r.key.isNone ∧ (s.eph x).isNone then
      ltProg s r.peer (.ret (s, .msg1 none)) fun lr s₁ =>
      ltProg s₁ x.2 (.ret (s, .msg1 none)) fun li s₂ =>
      genProg s₂ (.ret (s, .msg1 none)) fun le s₃ =>
      mixP a0 .P1 .CK0 .CK1 .K1 hck0 (le.1, .inl lr.1) (.ret (s, .msg1 none)) fun hc₁ hk₁ =>
      tagP hk₁ .K1 (Tp.m1s x.1 lr.2 le.2 li.2) (.ret (s, .msg1 none)) fun c₁ =>
      mixP a0 .P2 .CK1 .CK2 .K2 hc₁ (li.1, .inl lr.1) (.ret (s, .msg1 none)) fun hc₂ hk₂ =>
      tagP hk₂ .K2 (Tp.m1p x.1 lr.2 le.2 li.2) (.ret (s, .msg1 none)) fun c₂ =>
      .ret ({ s₃ with
          eph := Function.update s₃.eph x (some le)
          ini := Function.update s₃.ini x (some hc₂)
          sent1 := Function.update s₃.sent1 x.2 ((le.2, li.2) :: s₃.sent1 x.2) },
        .msg1 (some (le.2, li.2, c₁, c₂)))
    else .ret (s, .msg1 none)
  | none => .ret (s, .msg1 none)

/-- **`recv1`** at the responder session `x` on message 1 `(E, S, c₁, c₂)`: the static share
`S` must be the registered key of the peer; `es`, `ss` and their tags are checked; with the
filter the peer is corrupt or sent `(E, S)`; a new ephemeral `E_r`; `ee`, `se`, the tag of payload
2 under `K4`; `Split()`; the session completes with `(E, E_r)`. -/
def ikRecv1 (filt : Bool) (s : IKSt W A Sec) (x : Inst) (E S : W) (c₁ c₂ : Sec) :
    IKProg Sc W A Hs Sec Tr VK SK Sig (IKSt W A Sec × IKOut Sc W Sec) :=
  match s.st.recs x with
  | some r =>
    if r.role = .responder ∧ r.key.isNone ∧ (s.eph x).isNone then
      ltProg s x.2 (.ret (s, .msg2 none)) fun lr s₁ =>
      ltProg s₁ r.peer (.ret (s, .msg2 none)) fun li s₂ =>
      if S = li.2 ∧ (!filt || s₂.st.corrupt r.peer || decide ((E, S) ∈ s₂.sent1 r.peer)) then
        mixP a0 .P1 .CK0 .CK1 .K1 hck0 (lr.1, peerH s₂.gen E) (.ret (s, .msg2 none))
          fun hc₁ hk₁ =>
        tagP hk₁ .K1 (Tp.m1s x.1 lr.2 E S) (.ret (s, .msg2 none)) fun v₁ =>
        mixP a0 .P2 .CK1 .CK2 .K2 hc₁ (lr.1, .inl li.1) (.ret (s, .msg2 none)) fun hc₂ hk₂ =>
        tagP hk₂ .K2 (Tp.m1p x.1 lr.2 E S) (.ret (s, .msg2 none)) fun v₂ =>
        if c₁ = v₁ ∧ c₂ = v₂ then
          genProg s₂ (.ret (s, .msg2 none)) fun le s₃ =>
          mixP a0 .P3 .CK2 .CK3 .K3 hc₂ (le.1, peerH s₂.gen E) (.ret (s, .msg2 none))
            fun hc₃ _ =>
          mixP a0 .P4 .CK3 .CK4 .K4 hc₃ (le.1, .inl li.1) (.ret (s, .msg2 none)) fun hc₄ hk₄ =>
          tagP hk₄ .K4 (Tp.m2 x.1 lr.2 E S le.2) (.ret (s, .msg2 none)) fun c₄ =>
          splitP a0 hc₄ (.ret (s, .msg2 none)) fun k =>
          .ret (ikSetKey { s₃ with
              eph := Function.update s₃.eph x (some le)
              sent2 := Function.update s₃.sent2 x.2 ((E, le.2) :: s₃.sent2 x.2) } x k (E, le.2),
            .msg2 (some (le.2, c₄)))
        else .ret (s, .msg2 none)
      else .ret (s, .msg2 none)
    else .ret (s, .msg2 none)
  | none => .ret (s, .msg2 none)

/-- **`recv2`** at the initiator session `x` on message 2 `(E, c)`: `ee`, `se`, the tag under
`K4` is checked; with the filter the peer is corrupt or sent `(E_i, E)`; `Split()`; the session
completes with `(E_i, E)`. -/
def ikRecv2 (filt : Bool) (s : IKSt W A Sec) (x : Inst) (E : W) (c : Sec) :
    IKProg Sc W A Hs Sec Tr VK SK Sig (IKSt W A Sec × IKOut Sc W Sec) :=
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
              mixP a0 .P3 .CK2 .CK3 .K3 hc₂ (le.1, peerH s.gen E) (.ret (s, .ack)) fun hc₃ _ =>
              mixP a0 .P4 .CK3 .CK4 .K4 hc₃ (li.1, peerH s.gen E) (.ret (s, .ack))
                fun hc₄ hk₄ =>
              tagP hk₄ .K4 (Tp.m2 x.1 lr.2 le.2 li.2 E) (.ret (s, .ack)) fun v =>
              if c = v then
                splitP a0 hc₄ (.ret (s, .ack)) fun k => .ret (ikSetKey s x k (le.2, E), .ack)
              else .ret (s, .ack)
            else .ret (s, .ack)

/-- **A step of the adversary port of Noise IK.** -/
def ikAdv (filt : Bool) (s : IKSt W A Sec) :
    IKEv W Sec → IKProg Sc W A Hs Sec Tr VK SK Sig (IKSt W A Sec × IKOut Sc W Sec)
  | .idle => .ret (s, .ack)
  | .poll => .ret ({ s with st := (pollStep s.st).1 }, .notice (pollStep s.st).2)
  | .pub pid => ltProg s pid (.ret (s, .pub none)) fun l s₁ => .ret (s₁, .pub (some l.2))
  | .corrupt pid =>
    if pendG s.st pid then .ret (s, .ack) else
      match s.lt pid with
      | some l => askReveal l.1 fun o => .ret ({ s with st := corruptStep s.st pid }, .secret o)
      | none => .ret ({ s with st := corruptStep s.st pid }, .secret none)
  | .send1 sid pid => ikSend1 Tp a0 s (sid, pid)
  | .recv1 sid pid E S c₁ c₂ => ikRecv1 Tp a0 filt s (sid, pid) E S c₁ c₂
  | .recv2 sid pid E c => ikRecv2 Tp a0 filt s (sid, pid) E c

/-- A step of the honest port: a new session, or the key of a session. -/
def ikHon (s : IKSt W A Sec) : HEv → HOut (Sec × Sec) × IKSt W A Sec
  | .newSession sid pid peer role => (.ok, { s with st := addSession s.st (sid, pid) peer role })
  | .getKey sid pid => (.key (keyOf s.st (sid, pid)), s)

/-- **Noise IK as a protocol over the key schedule.** -/
def ikProt : GProt IKName HLab (IH W) (Unit ⊕ ℕ) (W ⊕ Option Sc) W A Hs Sec Tr VK SK Sig
    (IKSt W A Sec) (HEv ⊕ IKEv W Sec) (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) where
  init := ikInit
  step filt s
    | .inl h => .ret ((ikHon s h).2, .inl (ikHon s h).1)
    | .inr e => (ikAdv Tp a0 filt s e).bind fun p => .ret (p.1, .inr p.2)

/-- **The simulator hooks of Noise IK**: the records and the completion data of the state; `recv1`
and `recv2` may complete their session; `poll` and an accepted `corrupt` are calls of the
functionality. -/
def ikHooks : SimHooks (IKSt W A Sec) (IKEv W Sec) (IKOut Sc W Sec) (Sec × Sec) (W × W) where
  st := IKSt.st
  done := IKSt.done
  deliverAt
    | .idle => none
    | .poll => none
    | .pub _ => none
    | .corrupt _ => none
    | .send1 _ _ => none
    | .recv1 sid pid _ _ _ _ => some (sid, pid)
    | .recv2 sid pid _ _ => some (sid, pid)
  react s₀ s₁
    | .idle => none
    | .poll => some (.poll, s₁)
    | .pub _ => none
    | .corrupt pid => if pendG s₀.st pid then none else some (.corrupt pid, s₁)
    | .send1 _ _ => none
    | .recv1 _ _ _ _ _ _ => none
    | .recv2 _ _ _ _ => none
  ack := .ack

/-! ## The obligations at the events that complete no session -/

section Obligations

/-- Every program returns values of a predicate that holds everywhere. -/
theorem GProg.allRet_of_forall {Q R H T VK SK Sig Sec α : Type} {P : α → Prop} (hP : ∀ a, P a) :
    ∀ p : GProg Q R H T VK SK Sig Sec α, GProg.AllRet P p
  | .ret a => hP a
  | .ask _ k => fun r => GProg.allRet_of_forall hP (k r)
  | .keygen _ k => fun l => GProg.allRet_of_forall hP (k l)
  | .sign _ _ _ k => fun s => GProg.allRet_of_forall hP (k s)
  | .mac _ _ _ _ k => fun v => GProg.allRet_of_forall hP (k v)

/-- A distribution is coupled with itself for a reflexive relation. -/
theorem couples_refl {X : Type} (μ : PMF X) (Q : X → X → Prop) (hQ : ∀ x, Q x x) :
    Couples μ μ Q := by
  have h := couples_map_right (Couples_same μ) id Q fun x y hxy => by subst hxy; exact hQ x
  rwa [PMF.map_id] at h

variable {P : IKSt W A Sec × IKOut Sc W Sec → Prop}

theorem allRet_genProg (s : IKSt W A Sec) {β : Type} {P : β → Prop}
    {fail : IKProg Sc W A Hs Sec Tr VK SK Sig β}
    {k : ℕ × W → IKSt W A Sec → IKProg Sc W A Hs Sec Tr VK SK Sig β} (hf : GProg.AllRet P fail)
    (hk : ∀ l s₁, s₁.st = s.st → s₁.done = s.done → GProg.AllRet P (k l s₁)) :
    GProg.AllRet P (genProg s fail k) := by
  intro r
  rcases r with ⟨_, c⟩
  rcases c with _ | _ | _ | (X | o) | _ | _ | _ | _ | _
  all_goals first | exact hf | exact hk _ _ rfl rfl

theorem allRet_ltProg (s : IKSt W A Sec) (pid : PartyId) {β : Type} {P : β → Prop}
    {fail : IKProg Sc W A Hs Sec Tr VK SK Sig β}
    {k : ℕ × W → IKSt W A Sec → IKProg Sc W A Hs Sec Tr VK SK Sig β} (hf : GProg.AllRet P fail)
    (hk : ∀ l s₁, s₁.st = s.st → s₁.done = s.done → GProg.AllRet P (k l s₁)) :
    GProg.AllRet P (ltProg s pid fail k) := by
  unfold ltProg
  rcases s.lt pid with _ | l
  · exact allRet_genProg s hf fun l s₁ h1 h2 => hk l _ h1 h2
  · exact hk l s rfl rfl

theorem allRet_mixP {β : Type} {P : β → Prop} (p ck c kn : IKName) (hs : GH IKName (IH W) A)
    (sh : IH W) {fail : IKProg Sc W A Hs Sec Tr VK SK Sig β}
    {kk : GH IKName (IH W) A → GH IKName (IH W) A → IKProg Sc W A Hs Sec Tr VK SK Sig β}
    (hf : GProg.AllRet P fail) (hk : ∀ h₁ h₂, GProg.AllRet P (kk h₁ h₂)) :
    GProg.AllRet P (mixP a0 p ck c kn hs sh fail kk) :=
  allRet_stageProg _ _ _ _ hf fun _ outs => by
    rcases outs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    all_goals first | exact hf | exact hk _ _

theorem allRet_tagP {β : Type} {P : β → Prop} (h : GH IKName (IH W) A) (n : IKName) (t : Tr)
    {fail : IKProg Sc W A Hs Sec Tr VK SK Sig β} {k : Sec → IKProg Sc W A Hs Sec Tr VK SK Sig β}
    (hf : GProg.AllRet P fail) (hk : ∀ v, GProg.AllRet P (k v)) :
    GProg.AllRet P (tagP h n t fail k) :=
  allRet_askKeyG _ hf fun _ _ _ => hk _

/-- **`send1` keeps the records and the completion data.** -/
theorem allRet_ikSend1 (s : IKSt W A Sec) (x : Inst) :
    GProg.AllRet (fun p : IKSt W A Sec × IKOut Sc W Sec => p.1.st = s.st ∧ p.1.done = s.done)
      (ikSend1 (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 s x) := by
  unfold ikSend1
  rcases hr : s.st.recs x with _ | r
  · exact ⟨rfl, rfl⟩
  · simp only
    split_ifs
    · refine allRet_ltProg _ _ ⟨rfl, rfl⟩ fun lr s₁ h1 h2 => ?_
      refine allRet_ltProg _ _ ⟨rfl, rfl⟩ fun li s₂ h3 h4 => ?_
      refine allRet_genProg _ ⟨rfl, rfl⟩ fun le s₃ h5 h6 => ?_
      refine allRet_mixP a0 _ _ _ _ _ _ ⟨rfl, rfl⟩ fun hc₁ hk₁ => ?_
      refine allRet_tagP _ _ _ ⟨rfl, rfl⟩ fun c₁ => ?_
      refine allRet_mixP a0 _ _ _ _ _ _ ⟨rfl, rfl⟩ fun hc₂ hk₂ => ?_
      refine allRet_tagP _ _ _ ⟨rfl, rfl⟩ fun c₂ => ?_
      exact ⟨by simp [h5, h3, h1], by simp [h6, h4, h2]⟩
    · exact ⟨rfl, rfl⟩

variable {G : Type} [DecidableEq A] [DecidableEq Hs] [Fintype Sec] [Nonempty Sec]
  (I : KDInst IKName HLab (IH W) (Unit ⊕ ℕ) (W ⊕ Option Sc) W A Hs Sec) (Al : GAlg Tr VK SK Sig Sec)
  (imp : Rec (Sec × Sec) → Bool) (k : (gksSplit I ikSpec.keyNames).Key)

/-- The link of the functionality to the records and the completion data of the copy. -/
def IKInv (imp : Rec (Sec × Sec) → Bool) (s : IKSt W A Sec) (t : St (Sec × Sec)) : Prop :=
  LinkG imp s.st s.done t

/-- The runs of an activation from equal states are coupled for equal results. -/
theorem ik_run_refl (e : HEv ⊕ IKEv W Sec) :
    ∀ s s' g g', s = s' → g = g' →
      Couples (runAct I ikSpec.keyNames (ikProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0)
          Al k s e g)
        (runAct I ikSpec.keyNames (ikProt Tp a0) Al k s' e g')
        (fun x y => x.1.2 = y.1.2 ∧ x.1.1 = y.1.1 ∧ x.2 = y.2) := by
  rintro s s' g g' rfl rfl
  exact couples_refl _ _ fun _ => ⟨rfl, rfl, rfl⟩

/-- Every activation at an adversary event answers on the adversary port. -/
theorem ik_adv_out (a : IKEv W Sec) (s' : IKSt W A Sec) (g' : (gksSplit I ikSpec.keyNames).State) :
    ∀ x ∈ (runAct I ikSpec.keyNames (ikProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0)
      Al k s' (.inr a) g').support, ∃ o, x.1.2 = .inr o := by
  intro x hx
  exact GProg.run_support_allRet Al _
    (fun p : IKSt W A Sec × (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) => ∃ o, p.2 = .inr o)
    ((ikAdv Tp a0 true s' a).bind fun p => .ret (p.1, .inr p.2))
    (GProg.allRet_bind _ _ (GProg.allRet_of_forall (fun p => ⟨p.2, rfl⟩) _)) g' x hx

/-- **The obligation `HonOb` at `newSession`.** The activation makes no query, answers `ok` as
the functionality does, and adds the session on both sides (`linkG_addSession`). -/
theorem ik_honOb_newSession (sid : SessionId) (pid peer : PartyId) (role : Role) :
    HonOb I ikSpec.keyNames (ikProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0) Al k Eq Eq
      (IKInv imp) (.newSession sid pid peer role) where
  run := ik_run_refl Tp a0 I Al k _
  ans := by
    intro s₀ t g' hI x hx
    simp only [runAct, ikProt, GProg.toAdv, OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx
    subst hx
    exact ⟨rfl, linkG_addSession hI _ _ _⟩

/-- **The obligation `QuietOb` at an adversary event that keeps the records and the completion
data and asks no call of the functionality.** -/
theorem ik_quietOb_of_keep (a : IKEv W Sec)
    (hreact : ∀ s₀ s₁ : IKSt W A Sec, (ikHooks (Sc := Sc)).react s₀ s₁ a = none)
    (hkeep : ∀ s : IKSt W A Sec, GProg.AllRet
      (fun p : IKSt W A Sec × IKOut Sc W Sec => p.1.st = s.st ∧ p.1.done = s.done)
      (ikAdv (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 true s a)) :
    QuietOb I ikSpec.keyNames (ikProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0) Al
      ikHooks imp k Eq Eq (IKInv imp) a where
  run := ik_run_refl Tp a0 I Al k _
  adv := ik_adv_out Tp a0 I Al k a
  inv := by
    intro s₀ t g' hI x hx s _
    have hP := GProg.run_support_allRet Al _
      (fun p : IKSt W A Sec × (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) =>
        p.1.st = s₀.st ∧ p.1.done = s₀.done) _
      (GProg.allRet_bind _ _ (hkeep s₀)) g' x hx
    refine ⟨fun _ => ?_, fun c hc => by rw [hreact] at hc; cases hc⟩
    unfold IKInv
    rw [hP.1, hP.2]
    exact hI

theorem ik_quietOb_idle :
    QuietOb I ikSpec.keyNames (ikProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0) Al
      ikHooks imp k Eq Eq (IKInv imp) .idle :=
  ik_quietOb_of_keep Tp a0 I Al imp k .idle (fun _ _ => rfl) fun _ => ⟨rfl, rfl⟩

theorem ik_quietOb_pub (pid : PartyId) :
    QuietOb I ikSpec.keyNames (ikProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0) Al
      ikHooks imp k Eq Eq (IKInv imp) (.pub pid) :=
  ik_quietOb_of_keep Tp a0 I Al imp k (.pub pid) (fun _ _ => rfl) fun s => by
    unfold ikAdv
    exact allRet_ltProg s pid (by exact ⟨rfl, rfl⟩) fun _ _ h1 h2 => by exact ⟨h1, h2⟩

theorem ik_quietOb_send1 (sid : SessionId) (pid : PartyId) :
    QuietOb I ikSpec.keyNames (ikProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0) Al
      ikHooks imp k Eq Eq (IKInv imp) (.send1 sid pid) :=
  ik_quietOb_of_keep Tp a0 I Al imp k (.send1 sid pid) (fun _ _ => rfl) fun s =>
    allRet_ikSend1 Tp a0 s (sid, pid)

/-- **The obligation `QuietOb` at `poll`**: the copy and the functionality advance their notices
(`LinkG.poll_copy`, `linkG_poll`). -/
theorem ik_quietOb_poll :
    QuietOb I ikSpec.keyNames (ikProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0) Al
      ikHooks imp k Eq Eq (IKInv imp) .poll where
  run := ik_run_refl Tp a0 I Al k _
  adv := ik_adv_out Tp a0 I Al k _
  inv := by
    intro s₀ t g' hI x hx s hs
    simp only [runAct, ikProt, ikAdv, GProg.bind, GProg.toAdv, OracleAdv.run_ret,
      PMF.mem_support_pure_iff] at hx
    subst hx
    refine ⟨fun hc => (by simp [ikHooks] at hc), fun c hc => ?_⟩
    simp only [ikHooks, Option.some.injEq] at hc
    subst hc
    exact ⟨hs, fun kf => linkG_poll hI.poll_copy⟩

/-- **The obligation `QuietOb` at `corrupt`**: a refused corruption changes nothing and calls
nothing; an accepted one corrupts the party on both sides (`linkG_corrupt`), the static exponent
being revealed by the source. -/
theorem ik_quietOb_corrupt (pid : PartyId) :
    QuietOb I ikSpec.keyNames (ikProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0) Al
      ikHooks imp k Eq Eq (IKInv imp) (.corrupt pid) where
  run := ik_run_refl Tp a0 I Al k _
  adv := ik_adv_out Tp a0 I Al k _
  inv := by
    intro s₀ t g' hI x hx s hs
    by_cases hp : pendG s₀.st pid = true
    · simp only [runAct, ikProt, ikAdv, hp, ite_true, GProg.bind, GProg.toAdv,
        OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx
      subst hx
      refine ⟨fun _ => hI, fun c hc => ?_⟩
      simp [ikHooks, hp] at hc
    · have hp' : pendG s₀.st pid = false := by simpa using hp
      have hP : ∀ y ∈ (runAct I ikSpec.keyNames (ikProt (Sc := Sc) (VK := VK) (SK := SK)
          (Sig := Sig) Tp a0) Al k s₀ (.inr (.corrupt pid)) g').support,
          y.1.1 = { s₀ with st := corruptStep s₀.st pid } := by
        intro y hy
        refine GProg.run_support_allRet Al _
          (fun p : IKSt W A Sec × (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) =>
            p.1 = { s₀ with st := corruptStep s₀.st pid })
          ((ikAdv Tp a0 true s₀ (.corrupt pid)).bind fun p => .ret (p.1, .inr p.2)) ?_ g' y hy
        refine GProg.allRet_bind _ _ ?_
        simp only [ikAdv, hp', Bool.false_eq_true, ite_false]
        rcases s₀.lt pid with _ | l
        · exact rfl
        · intro r
          rcases r with ⟨_, c⟩
          cases c <;> first | rfl | (rename_i a; rcases a with _ | o <;> rfl)
      have hx1 := hP x hx
      refine ⟨fun hc => (by simp [ikHooks, hp'] at hc), fun c hc => ?_⟩
      simp only [ikHooks, hp', Bool.false_eq_true, ite_false, Option.some.injEq] at hc
      subst hc
      refine ⟨hs, fun kf => ?_⟩
      rw [hx1]
      exact linkG_corrupt hI pid hp'

/-- **The obligation `QuietOb` at every adversary event of Noise IK that delivers no key.** -/
theorem ik_quietOb (a : IKEv W Sec) (ha : (ikHooks (A := A) (Sc := Sc)).deliverAt a = none) :
    QuietOb I ikSpec.keyNames (ikProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0) Al
      ikHooks imp k Eq Eq (IKInv imp) a := by
  cases a with
  | idle => exact ik_quietOb_idle Tp a0 I Al imp k
  | poll => exact ik_quietOb_poll Tp a0 I Al imp k
  | pub pid => exact ik_quietOb_pub Tp a0 I Al imp k pid
  | corrupt pid => exact ik_quietOb_corrupt Tp a0 I Al imp k pid
  | send1 sid pid => exact ik_quietOb_send1 Tp a0 I Al imp k sid pid
  | recv1 sid pid E S c₁ c₂ => simp [ikHooks] at ha
  | recv2 sid pid E c => simp [ikHooks] at ha

/-- **The vertical remainder of Noise IK from the two open obligations.** With the quiet events
and `newSession` discharged, the per-step coupling of Noise IK over the split copy with the
simulated world holds for every bad event for which `getKey` (early sampling of the transport
keys, `couples_step_of_kfG`) and the completing events `recv1`, `recv2` (`couples_step_of_kfG` /
`couples_step_of_copyG` with the authentication argument) are coupled. -/
theorem ik_coupleStepG
    (bad : SimSt I ikSpec.keyNames (σ := IKSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec) →
      HEv ⊕ IKEv W Sec → (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) ×
        (SimSt I ikSpec.keyNames (σ := IKSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec)) →
          Prop)
    [∀ s d x, Decidable (bad s d x)]
    (hget : ∀ sid pid, CoupleAtG (KRelG I ikSpec.keyNames k Eq Eq (IKInv imp))
      (ostOverG (ikProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0) Al
        (gksSplit I ikSpec.keyNames) true k)
      (simOrcG I ikSpec.keyNames (ikProt Tp a0) Al ikHooks imp) bad (.inl (.getKey sid pid)))
    (hd : ∀ a x, (ikHooks (A := A) (Sc := Sc)).deliverAt a = some x →
      CoupleAtG (KRelG I ikSpec.keyNames k Eq Eq (IKInv imp))
        (ostOverG (ikProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0) Al
          (gksSplit I ikSpec.keyNames) true k)
        (simOrcG I ikSpec.keyNames (ikProt Tp a0) Al ikHooks imp) bad (.inr a)) :
    CoupleStepG (KRelG I ikSpec.keyNames k Eq Eq (IKInv imp))
      (ostOverG (ikProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0) Al
        (gksSplit I ikSpec.keyNames) true k)
      (simOrcG I ikSpec.keyNames (ikProt Tp a0) Al ikHooks imp) bad :=
  coupleStepG_of_obligations I ikSpec.keyNames (ikProt Tp a0) Al ikHooks imp k Eq Eq (IKInv imp)
    bad (fun a ha => ik_quietOb Tp a0 I Al imp k a ha)
    (fun h => match h with
      | .newSession sid pid peer role =>
        Or.inl (ik_honOb_newSession Tp a0 I Al imp k sid pid peer role)
      | .getKey sid pid => Or.inr (hget sid pid))
    hd

end Obligations

end CatCrypt.Crypto.AKE.KSGen
