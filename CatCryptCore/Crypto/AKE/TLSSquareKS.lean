/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.TLSSquareGDH
public import CatCryptCore.Crypto.KeySchedule.OutputGame
public import CatCryptCore.Crypto.KeySchedule.OutputTLS
public import CatCryptCore.Crypto.KeySchedule.UC
public import CatCryptCore.GameLang.Lib.PRFKeys

/-!
# The TLS 1.3 handshake over the key-schedule functionality

The handshake of `CatCryptCore.Crypto.AKE.TLSSquare` with every key derivation replaced by
queries to the key-schedule game of `tlsInst π` (Brzuska, Delignat-Lavaud, Egger, Fournet,
Kohbrok, Kohlweiss, *Key-schedule security for the TLS 1.3 standard*, ePrint 2021/467,
"BDEFKK"), and the square that it forms with the key-schedule functionality and the key-exchange
functionality `F_AKEImp (SPComp.sample (TKey Sec)) srvImp true`.

**Interface.** The parameters are `π : Par (ℕ × W) Unit W W Tr Hs Sec`: a source whose handles
are the index of a generated share and a peer share, and transcripts as expand arguments. The
source holds the ephemeral secrets; a session stores its source index and its share. The
handshake has the events `TOEv` and outputs `TOOut` of `TLSSquare`; the event `kdf` is answered
`ack` without a query, since the adversary has no port to the key schedule.

**Protocol.** An activation is a program of `HProg`, a first-order type with a node for a query
of the key schedule, for key generation, for signing and for a Finished value. `hsStep` is the
activation of the handshake. The handshake secrets are derived in seven queries (`hsSecrets`)
and the key of a session, CATS, SATS, EMS and RMS, in ten (`appKeys`). The handshake reads the
two handshake traffic secrets, which are output names, and computes the Finished values with
`A.fin`; no Finished name is added to the graph. The program has three readings: an oracle
program over the key schedule (`HProg.toAdv`, protocol `hsKS`), a multi-call hybrid
(`HProg.multi`, protocol `hsKSM`), and an oracle program that asks the Finished values under
honest keys to a second oracle (`HProg.toAdvFin`, protocol `hsKSFin`).

**Corners.** `tlsRealKS` is the handshake over the real key-schedule game, `tlsIdealKS` the
handshake over the ideal game `gksIdeal` (the package of the output keys under `ksSim`), and
`tlsFiltKS` the filtered handshake over the ideal game, in which a client accepts only when its
peer is corrupt or signed the transcript.

**Simulator.** `tlsSimKS A π` runs the filtered handshake on a private copy of the key-schedule
game with the four application-key names split (`ksCopy`, `gksSplit` at `appKeyNames`). It
forwards the honest events, calls `impersonate` on a `srvRecv` that records the server at a share
that is not the client's, and on a completion delivers the table key of its copy to an exposed
session, the logged key staying hidden, and lets the functionality draw the key of any other
session (`simDeliver`). It reads no key of the functionality (`tlsSimKSProt_opaque`) and is a
forwarding simulator (`tlsSimKSProt_isFwd`).

**Results.** The horizontal direction `tlsKS_realizes_ideal`, with bound `ksBound` at the
reduction of the environment, and `tlsKS_realizes_ideal_t45` at the bound of Theorem 4.5 for a
given query bound. The vertical direction in oracle-game form,
`tlsKS_filt_realizesSim_oracleGame`, and `tlsKS_ideal_realizesSim`; the composite
`tlsKS_realizesSim`. The last two and `tlsKS_filt_realizesSim` take the bound of `simGapKS` as
a premise. The distance `sigGapKS` of the real and the filtered handshake is a term of the
bounds and is not bounded here.

## Related modules

The query bound of an activation, `hsKS_step_isQueryBound` at `hsFuel + 1 = 17`, is proved in
`AKE/TLSSquareKSTop.lean`, which also fills the query hypothesis of `tlsKS_realizes_ideal_t45`.

The closed forms of this module take the premise `hGap` at `tlsKSVertBound`. The composite
with no premise on the distance is `tlsKS_realizesSim_sodh` (`AKE/TLSSquareKSCouple.lean`), at
the vertical bound `tlsKSVertBound2`, which has `tlsCollBound2 Sc n = 2n²/|Sc|` in place of
`TLSSquareGDH.tlsCollBound`: for the salted oracle Diffie-Hellman source `sodhOf G π0`, uniform
table values, the two handshake traffic secrets and the four stage secrets among the output names,
and injective transcript operations, `simGapKS_le_of_splitGap2` (`AKE/TLSSquareKSHit.lean`) and
`splitGapKS_le_tls` bound `simGapKS` by `tlsKSVertBound2`.

## Main definitions

* `KQ`, `KA`, `KHd`, `KSAlg`: the interface of the key schedule and the algorithms.
* `HProg`, `HProg.toAdv`, `HProg.toAdvFin`, `HProg.next`, `HProg.oprot`, `HProg.multi`:
  activation programs and their readings.
* `KRSt`, `hsSecrets`, `appKeys`, `kAdv`, `hsStep`: the state and the steps of the handshake.
* `hsKS`, `hsKSM`, `hsKSFin`: the handshake as a protocol over an oracle, as a multi-call
  hybrid, and over the key schedule and a Finished oracle.
* `tlsRealKS`, `tlsIdealKS`, `tlsFiltKS`, `gameKS`: the corners.
* `tlsSimKSProt`, `tlsSimKS`, `tlsFwdKS`, `simGameKS`: the simulator and the simulated game.
* `finRedKS`, `sigGapKS`, `simGapKS`, `hitKS`, `tlsKSVertBound`: the terms of the bounds.

## Main results

* `tlsKS_realizes_ideal`, `tlsKS_realizes_ideal_t45`.
* `tlsSimKSProt_opaque`, `tlsSimKSProt_isFwd`, `simWorldKS_realizes`.
* `tlsKS_ideal_realizes_filt`, `tlsKS_filt_realizesSim_oracleGame`.
* `tlsKS_filt_realizesSim`, `tlsKS_ideal_realizesSim`, `tlsKS_realizesSim`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.TLSSquareKS

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.TLS.KeySchedule (KSName KSF Par SrcReps sodhSource)
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open CatCrypt.Crypto.AKE.X3DHSquare (FEv FOut subView)
open CatCrypt.Crypto.Messaging.SignalStackUC (FwdData IsFwd fwdOut)
open CatCrypt.Crypto.PAKE.CPaceSquare (PureNF pureNF_pure PureNF.map withSub_pureNF pureGame
  pureGame_realizes)
open CatCrypt.Crypto.AKE.TLSSquare
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open CatCrypt.Crypto.CryptoVerifLogic (collProb)
open scoped ENNReal

/-! ## The interface of the key schedule and the algorithms -/

/-- Queries of the key-schedule game of TLS 1.3 at a source whose handles are the index of a
generated share and a peer share, with transcripts as expand arguments. -/
abbrev KQ (W Tr Hs Sec : Type) : Type := HQ KSName String (ℕ × W) Unit W Tr Hs Sec

/-- Answers of the key-schedule game. -/
abbrev KA (W Tr Hs Sec : Type) : Type := HA KSName (ℕ × W) W Tr Hs Sec

/-- Handles of the key-schedule game. -/
abbrev KHd (W Tr : Type) : Type := GH KSName (ℕ × W) Tr

/-- The algorithms of the handshake over the key schedule: the transcript operations, the
signature scheme of CertificateVerify, and the Finished value under a handshake traffic secret
at a transcript. The key shares and the shared values belong to the source of the key
schedule. -/
structure KSAlg (W Tr VK SK Sig Sec : Type) extends TrOps Tr W VK Sig Sec where
  /-- The signature scheme of CertificateVerify. -/
  sig : PSigScheme Tr VK SK Sig
  /-- The Finished value under a handshake traffic secret at a transcript. -/
  fin : Sec → Tr → Sec

/-! ## Activation programs -/

/-- **A program of one activation of the handshake**, in first-order form: return a value, ask
the key schedule a query, generate the signing key pair of a party, sign a transcript under
the key of a party, or compute a Finished value under the key at a handle with its honesty. The
type has no node that samples from an arbitrary type, so a program and its continuations are
data of a state. -/
inductive HProg (W Tr Hs VK SK Sig Sec : Type) (α : Type) : Type where
  /-- Return the value. -/
  | ret (a : α) : HProg W Tr Hs VK SK Sig Sec α
  /-- Ask the key schedule the query `q`. -/
  | ask (q : KQ W Tr Hs Sec) (k : KA W Tr Hs Sec → HProg W Tr Hs VK SK Sig Sec α) :
      HProg W Tr Hs VK SK Sig Sec α
  /-- Generate the signing key pair of the party `pid`. -/
  | keygen (pid : PartyId) (k : VK × SK → HProg W Tr Hs VK SK Sig Sec α) :
      HProg W Tr Hs VK SK Sig Sec α
  /-- Sign the transcript `t` under the signing key `sk` of the party `pid`. -/
  | sign (pid : PartyId) (sk : SK) (t : Tr) (k : Sig → HProg W Tr Hs VK SK Sig Sec α) :
      HProg W Tr Hs VK SK Sig Sec α
  /-- The Finished value at the transcript `t` under the key `key`, read at the handle `h`
  with honesty `hon`. -/
  | fin (h : KHd W Tr) (key : Sec) (hon : Bool) (t : Tr)
      (k : Sec → HProg W Tr Hs VK SK Sig Sec α) : HProg W Tr Hs VK SK Sig Sec α

namespace HProg

variable {W Tr Hs VK SK Sig Sec α β σ E O : Type}

/-- Sequencing of activation programs. -/
def bind : HProg W Tr Hs VK SK Sig Sec α → (α → HProg W Tr Hs VK SK Sig Sec β) →
    HProg W Tr Hs VK SK Sig Sec β
  | .ret a, f => f a
  | .ask q k, f => .ask q fun a => (k a).bind f
  | .keygen pid k, f => .keygen pid fun l => (k l).bind f
  | .sign pid sk t k, f => .sign pid sk t fun s => (k s).bind f
  | .fin h key hon t k, f => .fin h key hon t fun v => (k v).bind f

/-- **An activation program as an oracle program over the key schedule**: key generation and
signing sample from the scheme of `A`, and a Finished value is `A.fin` of the key. -/
noncomputable def toAdv (A : KSAlg W Tr VK SK Sig Sec) :
    HProg W Tr Hs VK SK Sig Sec α → OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) α
  | .ret a => .ret a
  | .ask q k => .query q fun a => (k a).toAdv A
  | .keygen _ k => .rand A.sig.keyDist fun l => (k l).toAdv A
  | .sign _ sk t k => .rand (A.sig.sign sk t) fun s => (k s).toAdv A
  | .fin _ key _ t k => (k (A.fin key t)).toAdv A

/-- **An activation program as an oracle program over the key schedule and a Finished oracle**:
a Finished value under an honest key is a query at the handle and the transcript, and under a
dishonest key it is `A.fin` of the key. An answer of the wrong component is read as a refused
query of the key schedule, and as `A.fin` of the key. -/
noncomputable def toAdvFin (A : KSAlg W Tr VK SK Sig Sec) :
    HProg W Tr Hs VK SK Sig Sec α →
      OracleAdv (KQ W Tr Hs Sec ⊕ KHd W Tr × Tr) (KA W Tr Hs Sec ⊕ Sec) α
  | .ret a => .ret a
  | .ask q k => .query (.inl q) fun a =>
      match a with
      | .inl a => (k a).toAdvFin A
      | .inr _ => (k ⟨.hash, .refuse⟩).toAdvFin A
  | .keygen _ k => .rand A.sig.keyDist fun l => (k l).toAdvFin A
  | .sign _ sk t k => .rand (A.sig.sign sk t) fun s => (k s).toAdvFin A
  | .fin h key hon t k =>
      if hon then
        .query (.inr (h, t)) fun a =>
          match a with
          | .inr v => (k v).toAdvFin A
          | .inl _ => (k (A.fin key t)).toAdvFin A
      else (k (A.fin key t)).toAdvFin A

/-- **The run of an activation program to its next query**: the value, or the query with the
continuation. -/
noncomputable def next (A : KSAlg W Tr VK SK Sig Sec) :
    HProg W Tr Hs VK SK Sig Sec α →
      PMF (α ⊕ KQ W Tr Hs Sec × (KA W Tr Hs Sec → HProg W Tr Hs VK SK Sig Sec α))
  | .ret a => PMF.pure (.inl a)
  | .ask q k => PMF.pure (.inr (q, k))
  | .keygen _ k => A.sig.keyDist.bind fun l => (k l).next A
  | .sign _ sk t k => (A.sig.sign sk t).bind fun s => (k s).next A
  | .fin _ key _ t k => (k (A.fin key t)).next A

/-- The state of the multi-call form of a protocol of activation programs: the state of the
protocol and the continuation of the running activation. -/
abbrev MSt (W Tr Hs VK SK Sig Sec σ O : Type) : Type :=
  σ × Option (KA W Tr Hs Sec → HProg W Tr Hs VK SK Sig Sec (σ × O))

/-- The decision of the multi-call form after a run to the next query. -/
def dec (s : σ) :
    (σ × O) ⊕ KQ W Tr Hs Sec × (KA W Tr Hs Sec → HProg W Tr Hs VK SK Sig Sec (σ × O)) →
      MSt W Tr Hs VK SK Sig Sec σ O × (KQ W Tr Hs Sec ⊕ O)
  | .inl p => ((p.1, none), .inr p.2)
  | .inr x => ((s, some x.2), .inl x.1)

/-- The output of the multi-call form after the last allowed answer: the value of the program,
or the state before the activation with the output `d`. -/
def decFin (s : σ) (d : O) :
    (σ × O) ⊕ KQ W Tr Hs Sec × (KA W Tr Hs Sec → HProg W Tr Hs VK SK Sig Sec (σ × O)) →
      MSt W Tr Hs VK SK Sig Sec σ O × O
  | .inl p => ((p.1, none), p.2)
  | .inr _ => ((s, none), d)

/-- **A protocol of activation programs as a protocol over the oracle of the key schedule.** -/
noncomputable def oprot (A : KSAlg W Tr VK SK Sig Sec) (init : σ)
    (step : σ → E → HProg W Tr Hs VK SK Sig Sec (σ × O)) :
    OProt σ E O (KQ W Tr Hs Sec) (KA W Tr Hs Sec) where
  init := init
  step s e := (step s e).toAdv A

/-- **A protocol of activation programs as a multi-call hybrid over the key schedule**, with at
most `fuel + 1` queries per activation: `start` and `resume` run the program to its next
query and keep the continuation in the state; after the last allowed answer a program that asks
again is cut, with the state before the activation and the output `d`. -/
noncomputable def multi (A : KSAlg W Tr VK SK Sig Sec) (init : σ)
    (step : σ → E → HProg W Tr Hs VK SK Sig Sec (σ × O)) (fuel : ℕ) (d : O) :
    MultiHybrid (MSt W Tr Hs VK SK Sig Sec σ O) E O (KQ W Tr Hs Sec) (KA W Tr Hs Sec) where
  init := (init, none)
  fuel := fuel
  start s e := liftPMF (((step s.1 e).next A).map (dec s.1))
  resume s a :=
    match s.2 with
    | some k => liftPMF (((k a).next A).map (dec s.1))
    | none => liftPMF (PMF.pure ((s.1, none), .inr d))
  finish s a :=
    match s.2 with
    | some k => liftPMF (((k a).next A).map (decFin s.1 d))
    | none => liftPMF (PMF.pure ((s.1, none), d))
  start_noFail _ _ := liftPMF_noFail _
  resume_noFail s _ := by cases s.2 <;> exact liftPMF_noFail _
  finish_noFail s _ := by cases s.2 <;> exact liftPMF_noFail _

end HProg

/-! ## The handshake -/

/-- The state of the handshake over the key schedule: the session records, corrupt parties and
notices as in `F_AKE`, the signing key pairs of the parties, the source index and the share of
each client session, the transcript up to server Finished, the handle of the handshake secret
and the expected client Finished of each server session that answered, the transcripts each
party signed, the number of shares the source has generated, and the handle of the handshake
secret and the transcript up to server Finished at which each session completed. -/
structure KRSt (W Tr VK SK Sec : Type) where
  /-- Session records, corrupt parties and notices. -/
  st : St (TKey Sec)
  /-- The signing key pair of a party, once drawn. -/
  lt : PartyId → Option (VK × SK)
  /-- The source index and the share of a client session. -/
  eph : Inst → Option (ℕ × W)
  /-- The transcript up to server Finished, the handle of the handshake secret and the expected
  client Finished of a server session that answered. -/
  srv : Inst → Option (Tr × KHd W Tr × Sec)
  /-- The transcripts signed by a party. -/
  log : PartyId → List Tr
  /-- The number of shares the source has generated. -/
  cnt : ℕ
  /-- The handle of the handshake secret and the transcript up to server Finished at which a
  session completed. -/
  done : Inst → Option (KHd W Tr × Tr)

section Handshake

variable {W Tr Hs VK SK Sig Sec α : Type}

/-- The initial state of the handshake. -/
def kInit : KRSt W Tr VK SK Sec :=
  ⟨initSt, fun _ => none, fun _ => none, fun _ => none, fun _ => [], 0, fun _ => none⟩

/-- The state with the key `k` at the session `x`, completed at the handle `h` of the handshake
secret and the transcript `t` up to server Finished. -/
def kSetKey (s : KRSt W Tr VK SK Sec) (x : Inst) (k : TKey Sec) (h : KHd W Tr) (t : Tr) :
    KRSt W Tr VK SK Sec :=
  { s with
    st := match s.st.recs x with
      | some r => setRec s.st x { r with key := some k }
      | none => s.st
    done := Function.update s.done x (some (h, t)) }

/-- Whether `corrupt pid` is refused in the state `s`: a session of the notices has a key, has
`pid` as its party or its peer, and the session of its peer in the same protocol session has no
key. -/
def kPending (s : KRSt W Tr VK SK Sec) (pid : PartyId) : Bool :=
  s.st.notices.any fun n =>
    match s.st.recs (n.sid, n.pid) with
    | some r => r.key.isSome && (n.pid == pid || r.peer == pid) &&
        (keyOf s.st (n.sid, r.peer)).isNone
    | none => false

/-- A step of the honest port: a new session, or the key of a session. -/
def kHon (s : KRSt W Tr VK SK Sec) : HEv → HOut (TKey Sec) × KRSt W Tr VK SK Sec
  | .newSession sid pid peer role =>
    if (s.st.recs (sid, pid)).isNone then
      (.ok, { s with st := addSession s.st (sid, pid) peer role })
    else (.ok, s)
  | .getKey sid pid => (.key (keyOf s.st (sid, pid)), s)

/-- Continue with the handle that the key schedule answers to `q`; any other answer ends the
program with `fail`. -/
def askHdl (q : KQ W Tr Hs Sec) (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : KHd W Tr → HProg W Tr Hs VK SK Sig Sec α) : HProg W Tr Hs VK SK Sig Sec α :=
  .ask q fun a =>
    match a.2 with
    | .hdl h => k h
    | _ => fail

/-- Continue with the key and its honesty that the key schedule answers to `q`; any other
answer ends the program with `fail`. -/
def askKey (q : KQ W Tr Hs Sec) (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : Sec → Bool → HProg W Tr Hs VK SK Sig Sec α) : HProg W Tr Hs VK SK Sig Sec α :=
  .ask q fun a =>
    match a.2 with
    | .key v hon => k v hon
    | _ => fail

/-- Continue with a share generated by the source; any other answer ends the program with
`fail`. -/
def askShare (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : W → HProg W Tr Hs VK SK Sig Sec α) : HProg W Tr Hs VK SK Sig Sec α :=
  .ask ⟨.src .KEM, .srcOwn ()⟩ fun a =>
    match a.2 with
    | .srcA X => k X
    | _ => fail

/-- The handshake secrets of a session: the handle of the handshake secret, and the handles,
keys and honesty of the client and the server handshake traffic secret. -/
structure HsKeys (W Tr Sec : Type) where
  /-- The handle of the handshake secret. -/
  hs : KHd W Tr
  /-- The handle of the client handshake traffic secret. -/
  hC : KHd W Tr
  /-- The client handshake traffic secret. -/
  cht : Sec
  /-- Its honesty. -/
  honC : Bool
  /-- The handle of the server handshake traffic secret. -/
  hS : KHd W Tr
  /-- The server handshake traffic secret. -/
  sht : Sec
  /-- Its honesty. -/
  honS : Bool

/-- **The derivation of the handshake secrets** at the source handle `sh` and the transcript
`t1` of ClientHello...ServerHello, in seven queries: the early secret of the absent PSK, the
early salt, the handshake secret, the two handshake traffic secrets, and their reads. `a0` is
the argument of the salts. -/
def hsSecrets (a0 : Tr) (sh : ℕ × W) (t1 : Tr) (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : HsKeys W Tr Sec → HProg W Tr Hs VK SK Sig Sec α) : HProg W Tr Hs VK SK Sig Sec α :=
  askHdl ⟨.key .ES, .xtr (.const .ZeroSalt) (.const .PSK)⟩ fail fun hES =>
  askHdl ⟨.key .ESalt, .xpd hES a0⟩ fail fun hESalt =>
  askHdl ⟨.key .HS, .xtr hESalt (.src .KEM sh)⟩ fail fun hHS =>
  askHdl ⟨.key .CHT, .xpd hHS t1⟩ fail fun hC =>
  askHdl ⟨.key .SHT, .xpd hHS t1⟩ fail fun hS =>
  askKey ⟨.key .CHT, .get hC⟩ fail fun cht honC =>
  askKey ⟨.key .SHT, .get hS⟩ fail fun sht honS => k ⟨hHS, hC, cht, honC, hS, sht, honS⟩

/-- **The derivation of the key of a session** from the handle `hHS` of the handshake secret, in
ten queries: the handshake salt, the master secret, CATS, SATS and EMS at the transcript `tSF`
up to server Finished, RMS at the transcript `tCF` up to client Finished, and their reads. -/
def appKeys (a0 : Tr) (hHS : KHd W Tr) (tSF tCF : Tr) (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : TKey Sec → HProg W Tr Hs VK SK Sig Sec α) : HProg W Tr Hs VK SK Sig Sec α :=
  askHdl ⟨.key .HSalt, .xpd hHS a0⟩ fail fun hHSalt =>
  askHdl ⟨.key .AS, .xtr hHSalt (.const .ZeroIKM)⟩ fail fun hAS =>
  askHdl ⟨.key .CAT, .xpd hAS tSF⟩ fail fun h₁ =>
  askHdl ⟨.key .SAT, .xpd hAS tSF⟩ fail fun h₂ =>
  askHdl ⟨.key .EAM, .xpd hAS tSF⟩ fail fun h₃ =>
  askHdl ⟨.key .RM, .xpd hAS tCF⟩ fail fun h₄ =>
  askKey ⟨.key .CAT, .get h₁⟩ fail fun k₁ _ =>
  askKey ⟨.key .SAT, .get h₂⟩ fail fun k₂ _ =>
  askKey ⟨.key .EAM, .get h₃⟩ fail fun k₃ _ =>
  askKey ⟨.key .RM, .get h₄⟩ fail fun k₄ _ => k (k₁, k₂, k₃, k₄)

/-- Continue with the signing key pair of the party `pid`, generated at its first use, and the
state that holds it. -/
def ltProg (s : KRSt W Tr VK SK Sec) (pid : PartyId)
    (k : VK × SK → KRSt W Tr VK SK Sec → HProg W Tr Hs VK SK Sig Sec α) :
    HProg W Tr Hs VK SK Sig Sec α :=
  match s.lt pid with
  | some l => k l s
  | none => .keygen pid fun l => k l { s with lt := Function.update s.lt pid (some l) }

variable [DecidableEq Tr] [DecidableEq Sec]

variable (A : KSAlg W Tr VK SK Sig Sec) (a0 : Tr)

/-- `hello` at the client session `x`: its share, generated by the source at the first
`hello`. -/
def kHello (s : KRSt W Tr VK SK Sec) (x : Inst) :
    HProg W Tr Hs VK SK Sig Sec (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec) :=
  match s.st.recs x with
  | some r =>
    if r.role = .initiator then
      match s.eph x with
      | some p => .ret (s, .share (some p.2))
      | none => askShare (.ret (s, .share none)) fun X =>
          .ret ({ s with eph := Function.update s.eph x (some (s.cnt, X)), cnt := s.cnt + 1 },
            .share (some X))
    else .ret (s, .share none)
  | none => .ret (s, .share none)

/-- `srvRecv` at the server session `x` on the client share `X`: the source generates the
share of the server, the server signs the transcript up to its Certificate, derives the
handshake secrets at its source index and `X`, computes the server and the client Finished
values, records its transcript and answers its flight. -/
def kSrvRecv (s : KRSt W Tr VK SK Sec) (x : Inst) (X : W) :
    HProg W Tr Hs VK SK Sig Sec (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec) :=
  match s.st.recs x with
  | some r =>
    if r.role = .responder ∧ r.key.isNone ∧ (s.srv x).isNone then
      ltProg s x.2 fun l s₁ =>
        askShare (.ret (s₁, .srvMsg none)) fun Y =>
          .sign x.2 l.2 (A.trCert (A.tr1 x.1 r.peer x.2 X Y) l.1) fun sg =>
            hsSecrets a0 (s₁.cnt, X) (A.tr1 x.1 r.peer x.2 X Y)
              (.ret ({ s₁ with cnt := s₁.cnt + 1 }, .srvMsg none)) fun hk =>
              .fin hk.hS hk.sht hk.honS
                (A.trCV (A.trCert (A.tr1 x.1 r.peer x.2 X Y) l.1) sg) fun sf =>
                .fin hk.hC hk.cht hk.honC
                  (A.trSF (A.trCV (A.trCert (A.tr1 x.1 r.peer x.2 X Y) l.1) sg) sf) fun cf =>
                  .ret ({ s₁ with
                      cnt := s₁.cnt + 1
                      srv := Function.update s₁.srv x (some
                        (A.trSF (A.trCV (A.trCert (A.tr1 x.1 r.peer x.2 X Y) l.1) sg) sf,
                          hk.hs, cf))
                      log := Function.update s₁.log x.2
                        (A.trCert (A.tr1 x.1 r.peer x.2 X Y) l.1 :: s₁.log x.2) },
                    .srvMsg (some (Y, l.1, sg, sf)))
    else .ret (s, .srvMsg none)
  | none => .ret (s, .srvMsg none)

/-- `cliRecv` at the client session `x` on the server share `Y`, the signature `sg` and the
server Finished `sf`: the client derives the handshake secrets at its source index and `Y`,
verifies `sg` under the registered key of its peer and `sf` at its transcript, and, when
`filt`, that its peer is corrupt or signed the transcript. On success it derives its key,
completes and answers its Finished. -/
def kCliRecv (filt : Bool) (s : KRSt W Tr VK SK Sec) (x : Inst) (Y : W) (sg : Sig) (sf : Sec) :
    HProg W Tr Hs VK SK Sig Sec (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec) :=
  match s.st.recs x, s.eph x with
  | some r, some p =>
    if r.role = .initiator ∧ r.key.isNone then
      ltProg s r.peer fun l s₁ =>
        hsSecrets a0 (p.1, Y) (A.tr1 x.1 x.2 r.peer p.2 Y) (.ret (s₁, .cliFin none)) fun hk =>
          .fin hk.hS hk.sht hk.honS
            (A.trCV (A.trCert (A.tr1 x.1 x.2 r.peer p.2 Y) l.1) sg) fun sv =>
            if A.sig.verify l.1 (A.trCert (A.tr1 x.1 x.2 r.peer p.2 Y) l.1) sg ∧ sf = sv ∧
                (!filt || s₁.st.corrupt r.peer ||
                  decide (A.trCert (A.tr1 x.1 x.2 r.peer p.2 Y) l.1 ∈ s₁.log r.peer))
            then
              .fin hk.hC hk.cht hk.honC
                (A.trSF (A.trCV (A.trCert (A.tr1 x.1 x.2 r.peer p.2 Y) l.1) sg) sf) fun cf =>
                appKeys a0 hk.hs
                  (A.trSF (A.trCV (A.trCert (A.tr1 x.1 x.2 r.peer p.2 Y) l.1) sg) sf)
                  (A.trCF (A.trSF (A.trCV (A.trCert (A.tr1 x.1 x.2 r.peer p.2 Y) l.1) sg) sf)
                    cf)
                  (.ret (s₁, .cliFin none)) fun k =>
                  .ret (kSetKey s₁ x k hk.hs
                      (A.trSF (A.trCV (A.trCert (A.tr1 x.1 x.2 r.peer p.2 Y) l.1) sg) sf),
                    .cliFin (some cf))
            else .ret (s₁, .cliFin none)
    else .ret (s, .cliFin none)
  | _, _ => .ret (s, .cliFin none)

/-- `srvFin` at the server session `x` on the client Finished `cfin`: when `cfin` is the
expected value the server derives its key and completes. -/
def kSrvFin (s : KRSt W Tr VK SK Sec) (x : Inst) (cfin : Sec) :
    HProg W Tr Hs VK SK Sig Sec (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec) :=
  match s.st.recs x, s.srv x with
  | some r, some p =>
    if r.role = .responder ∧ r.key.isNone ∧ cfin = p.2.2 then
      appKeys a0 p.2.1 p.1 (A.trCF p.1 p.2.2) (.ret (s, .ack)) fun k =>
        .ret (kSetKey s x k p.2.1 p.1, .ack)
    else .ret (s, .ack)
  | _, _ => .ret (s, .ack)

/-- A step of the adversary port of the handshake over the key schedule; `filt` is the filter
of `kCliRecv`. `corrupt pid` is answered `ack` without a change when `kPending s pid`. The
event `kdf` of the interface is answered `ack` without a query: the adversary has no port to the
key schedule. -/
def kAdv (filt : Bool) (s : KRSt W Tr VK SK Sec) :
    TEv W Tr Sig Sec →
      HProg W Tr Hs VK SK Sig Sec (KRSt W Tr VK SK Sec × TOut W VK SK Sig Sec)
  | .idle => .ret (s, .ack)
  | .poll => .ret ({ s with st := (pollStep s.st).1 }, .notice (pollStep s.st).2)
  | .pub pid => ltProg s pid fun l s₁ => .ret (s₁, .pub l.1)
  | .corrupt pid =>
    if kPending s pid then .ret (s, .ack) else
      ltProg s pid fun l s₁ => .ret ({ s₁ with st := corruptStep s₁.st pid }, .secret l.2)
  | .hello sid pid => kHello s (sid, pid)
  | .srvRecv sid pid X => kSrvRecv A a0 s (sid, pid) X
  | .cliRecv sid pid Y sg sf => kCliRecv A a0 filt s (sid, pid) Y sg sf
  | .srvFin sid pid cfin => kSrvFin A a0 s (sid, pid) cfin
  | .kdf _ => .ret (s, .ack)

/-- **One activation of the handshake over the key schedule** on the honest and the adversary
port. -/
def hsStep (filt : Bool) (s : KRSt W Tr VK SK Sec) :
    TOEv W Tr Sig Sec →
      HProg W Tr Hs VK SK Sig Sec (KRSt W Tr VK SK Sec × TOOut W VK SK Sig Sec)
  | .inl h => .ret ((kHon s h).2, .inl (kHon s h).1)
  | .inr e => (kAdv A a0 filt s e).bind fun p => .ret (p.1, .inr p.2)

/-- The number of queries of an activation is at most `hsFuel + 1`: seven for the handshake
secrets and ten for the key of the session, in `cliRecv`. -/
def hsFuel : ℕ := 16

/-- **The TLS 1.3 handshake over the key schedule as a protocol over an oracle**, from the
interface of the key-schedule game to the interface of the handshake. With `filt` a client
accepts only when its peer is corrupt or signed the transcript. -/
noncomputable def hsKS (filt : Bool) :
    OProt (KRSt W Tr VK SK Sec) (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)
      (KQ W Tr Hs Sec) (KA W Tr Hs Sec) :=
  HProg.oprot A kInit (hsStep A a0 filt)

/-- **The TLS 1.3 handshake over the key schedule as a multi-call hybrid**, with at most
`hsFuel + 1` queries per activation. -/
noncomputable def hsKSM (filt : Bool) :
    MultiHybrid (HProg.MSt W Tr Hs VK SK Sig Sec (KRSt W Tr VK SK Sec) (TOOut W VK SK Sig Sec))
      (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) (KQ W Tr Hs Sec) (KA W Tr Hs Sec) :=
  HProg.multi A kInit (hsStep A a0 filt) hsFuel (.inr .ack)

/-- **The handshake over the key schedule and a Finished oracle**: the Finished values under
honest handshake traffic secrets are queries at the handle and the transcript. -/
noncomputable def hsKSFin (filt : Bool) :
    OProt (KRSt W Tr VK SK Sec) (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)
      (KQ W Tr Hs Sec ⊕ KHd W Tr × Tr) (KA W Tr Hs Sec ⊕ Sec) where
  init := kInit
  step s e := (hsStep A a0 filt s e).toAdvFin A

end Handshake

/-! ## The corners of the square over the key schedule -/

section Corners

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec) (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The real handshake over the real key schedule** as a system: the handshake over the real
key-schedule game of `tlsInst π`. -/
noncomputable def tlsRealKS :=
  (hsKS (Hs := Hs) A π.F.a0 false).sys (gks (tlsInst π) (cfgReal (tlsInst π)))

/-- **The real handshake over the key-schedule functionality** as a system: the handshake over
the ideal key-schedule game, the package of the output keys under the simulator `ksSim`. -/
noncomputable def tlsIdealKS :=
  (hsKS (Hs := Hs) A π.F.a0 false).sys (gksIdeal (tlsInst π))

/-- **The filtered handshake over the key-schedule functionality** as a system. -/
noncomputable def tlsFiltKS :=
  (hsKS (Hs := Hs) A π.F.a0 true).sys (gksIdeal (tlsInst π))

/-- **The game of the handshake over the key-schedule functionality**, real (`filt = false`) or
filtered: the ideal key-schedule game seen through the handshake. -/
noncomputable def gameKS (filt : Bool) :
    KeyedGame (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) :=
  (gksIdeal (tlsInst π)).over (hsKS (Hs := Hs) A π.F.a0 filt)

end Corners

/-! ## The simulator -/

/-- The four application-key names of TLS 1.3 that `getKey` returns. -/
def appKeyNames : List KSName := [.CAT, .SAT, .EAM, .RM]

/-- The key-schedule game of the private copy of the simulator: the game of `tlsInst π` with the
key packages at the four application-key names split, so that the key that `get` answers at
such a name is independent of the key that the collision tests read. -/
noncomputable abbrev ksCopy {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr]
    [DecidableEq Hs] [DecidableEq Sec] (π : Par (ℕ × W) Unit W W Tr Hs Sec) :=
  gksSplit (tlsInst π) appKeyNames

/-- The state of a private copy of the key-schedule game `ksCopy π`: the key, once drawn, and
the state of the oracle. -/
abbrev KGSt {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
    [DecidableEq Sec] (π : Par (ℕ × W) Unit W W Tr Hs Sec) : Type :=
  Option (ksCopy π).Key × (ksCopy π).State

/-- The state of the simulator: its copy of the filtered state, its copy of the split
key-schedule game, and the adversary output stored for the answer of the functionality (`none`
forwards the answer). -/
abbrev KSimSt {W Tr Hs Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
    [DecidableEq Sec] (π : Par (ℕ × W) Unit W W Tr Hs Sec) (VK SK Sig : Type) : Type :=
  KRSt W Tr VK SK Sec × KGSt π × Option (TOut W VK SK Sig Sec)

section Sim

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec) (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The run of an oracle program over the key schedule against the copy `g` of the split
key-schedule game; the key of the game is drawn at the first run. -/
noncomputable def runKS {α : Type} (g : KGSt π)
    (P : OracleAdv (KQ W Tr Hs Sec) (KA W Tr Hs Sec) α) : PMF (α × KGSt π) :=
  match g.1 with
  | some k => (OracleAdv.run ((ksCopy π).oracle k) P g.2).map fun x =>
      (x.1, (some k, x.2))
  | none => (ksCopy π).keyDist.bind fun k =>
      (OracleAdv.run ((ksCopy π).oracle k) P g.2).map fun x => (x.1, (some k, x.2))

/-- Whether the server session `x` receives a share that is not the share of the client
session named by its record. -/
def kImpersonated (s : KRSt W Tr VK SK Sec) (x : Inst) (X : W) : Bool :=
  match s.st.recs x with
  | some r => decide (r.role = .responder ∧ r.key.isNone ∧ (s.srv x).isNone ∧
      (s.eph (x.1, r.peer)).map Prod.snd ≠ some X)
  | none => false

/-- The decision of the simulator after a step of the session `x` on its copies, from the copy
`s₀` before the step to the copy `s₁` with the adversary output `o`. When the step completed
the session, the key is delivered: an exposed session receives the table key of the copy, passed to
`newKey`; any other session receives the key of the functionality, by `newKey` when its partner
has not completed or completed at the same handle and transcript, and by `newKeyUnlinked`
otherwise. A step that did not complete the session is answered by `o`. -/
def simDeliver (s₀ s₁ : KRSt W Tr VK SK Sec) (x : Inst) (o : TOut W VK SK Sig Sec) :
    (KRSt W Tr VK SK Sec × Option (TOut W VK SK Sig Sec)) ×
      (FEv (TKey Sec) ⊕ TOut W VK SK Sig Sec) :=
  match s₀.st.recs x, keyOf s₁.st x, s₁.done x with
  | some r, some k, some d =>
    if r.key.isNone then
      ((s₁, some o), .inl (.inr (
        if Exposed s₀.st x r then .newKey x.1 x.2 k
        else if (s₁.done (x.1, r.peer)).all (· = d) then .newKey x.1 x.2 k
        else .newKeyUnlinked x.1 x.2 k)))
    else ((s₁, none), .inr o)
  | _, _, _ => ((s₁, none), .inr o)

/-- The start of an activation of the simulator, as a distribution over the next state and a
call of the functionality or an adversary output. Honest events update the copy as the protocol
does and go to the functionality; `corrupt pid` is answered `ack` without a call when
`kPending` holds on the copy, and otherwise corrupts in the functionality; `srvRecv` is the
server step on the copies, preceded in the functionality by `impersonate` when the step
recorded the server and the share is not the client's; `cliRecv` and `srvFin` are the filtered
steps on the copies followed by `simDeliver`; every other event is answered as the filtered
protocol does on the copies. -/
noncomputable def simCoreKS (s : KSimSt π VK SK Sig) :
    TOEv W Tr Sig Sec →
      PMF (KSimSt π VK SK Sig × (FEv (TKey Sec) ⊕ TOut W VK SK Sig Sec))
  | .inl h => PMF.pure (((kHon s.1 h).2, s.2.1, none), .inl (.inl h))
  | .inr (.corrupt pid) =>
      if kPending s.1 pid then PMF.pure ((s.1, s.2.1, none), .inr .ack) else
        (runKS π s.2.1 ((kAdv A π.F.a0 true s.1 (.corrupt pid)).toAdv A)).map fun p =>
          ((p.1.1, p.2, some p.1.2), .inl (.inr (.corrupt pid)))
  | .inr (.srvRecv sid pid X) =>
      (runKS π s.2.1 ((kSrvRecv A π.F.a0 s.1 (sid, pid) X).toAdv A)).map fun p =>
        if kImpersonated s.1 (sid, pid) X && (p.1.1.srv (sid, pid)).isSome then
          (({ p.1.1 with st := impStepOf srvImp p.1.1.st (sid, pid) }, p.2, some p.1.2),
            .inl (.inr (.impersonate sid pid)))
        else ((p.1.1, p.2, none), .inr p.1.2)
  | .inr (.cliRecv sid pid Y sg sf) =>
      (runKS π s.2.1 ((kCliRecv A π.F.a0 true s.1 (sid, pid) Y sg sf).toAdv A)).map fun p =>
        (((simDeliver s.1 p.1.1 (sid, pid) p.1.2).1.1, p.2,
          (simDeliver s.1 p.1.1 (sid, pid) p.1.2).1.2),
          (simDeliver s.1 p.1.1 (sid, pid) p.1.2).2)
  | .inr (.srvFin sid pid cfin) =>
      (runKS π s.2.1 ((kSrvFin A π.F.a0 s.1 (sid, pid) cfin).toAdv A)).map fun p =>
        (((simDeliver s.1 p.1.1 (sid, pid) p.1.2).1.1, p.2,
          (simDeliver s.1 p.1.1 (sid, pid) p.1.2).1.2),
          (simDeliver s.1 p.1.1 (sid, pid) p.1.2).2)
  | .inr e =>
      (runKS π s.2.1 ((kAdv A π.F.a0 true s.1 e).toAdv A)).map fun p =>
        ((p.1.1, p.2, none), .inr p.1.2)

/-- The start of an activation of the simulator: `simCoreKS` lifted to a computation. -/
noncomputable def simStartKS (s : KSimSt π VK SK Sig) (e : TOEv W Tr Sig Sec) :
    SPComp (KSimSt π VK SK Sig × TDec W VK SK Sig Sec) :=
  SPComp.map (fun q => (q.1, liftDec q.2)) (liftPMF (simCoreKS A π s e))

/-- The start of the simulator neither touches the heap nor fails. -/
theorem simStartKS_pureNF (s : KSimSt π VK SK Sig) (e : TOEv W Tr Sig Sec) :
    PureNF (simStartKS A π s e) :=
  PureNF.map _ ⟨liftPMF_isPure _, liftPMF_noFail _⟩

/-- The state of the simulator after an answer of the functionality. -/
def simResetKS (s : KSimSt π VK SK Sig) : KSimSt π VK SK Sig := (s.1, s.2.1, none)

/-- **The simulator of the handshake over the key schedule** as a multi-call simulator over
`F_AKEImp`, one call per activation. It runs the filtered handshake on a private copy of the
split key-schedule game `ksCopy π` and holds no key of the functionality. -/
noncomputable def tlsSimKSProt :
    MultiHybrid (KSimSt π VK SK Sig) (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)
      (FEv (TKey Sec)) (FOut (TKey Sec)) where
  init := (kInit, (none, (ksCopy π).init), none)
  fuel := 0
  start := simStartKS A π
  resume s o := SPComp.pure (simResetKS π s, .inr (fwdOut .ack s.2.2 o))
  finish s o := SPComp.pure (simResetKS π s, fwdOut .ack s.2.2 o)
  start_noFail s e := (simStartKS_pureNF A π s e).2
  resume_noFail _ _ := CatCrypt.Crypto.SPComp.pure_noFail _
  finish_noFail _ _ := CatCrypt.Crypto.SPComp.pure_noFail _

/-- **The forwarding data of the simulator**: no stored output after an answer of the
functionality, the stored output of the state, and the acknowledgement `ack`. -/
def tlsFwdKS : FwdData (KSimSt π VK SK Sig) (TOut W VK SK Sig Sec) where
  reset := simResetKS π
  phase s := s.2.2
  ack := .ack

/-- **The simulator is a forwarding simulator** for the data `tlsFwdKS`. -/
theorem tlsSimKSProt_isFwd : IsFwd (tlsSimKSProt A π) (tlsFwdKS π) where
  fuel_eq := rfl
  finish_eq _ _ := rfl
  start_noHon s e q hq h := by
    change IsOutcome (simStartKS A π s e) q at hq
    obtain ⟨a, _, rfl⟩ := isOutcome_map_iff.mp hq
    rcases a with ⟨_, d | d⟩ <;> simp [liftDec]

/-- **The unwinding condition of the simulator** for the equality of states: its state and its
decisions depend on its events and not on the answers of the functionality on its honest
port. -/
theorem tlsSimKSProt_unwinding : (tlsSimKSProt A π).Unwinding tOuterView subView Eq := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rintro s _ e e' rfl he
    have he' : e = e' := by
      cases he with
      | inl h => exact congrArg Sum.inl h
      | inr h => exact congrArg Sum.inr h
    subst he'
    exact rHoare_conseq (fun _ _ h => h)
      (fun _ _ _ _ hp => by obtain ⟨rfl, rfl⟩ := hp; exact ⟨rfl, rfl, tStepRel_refl _⟩)
      (rHoare_refl _)
  · rintro s _ o o' rfl ho
    exact rHoare_ret fun _ _ hh => ⟨hh, rfl, fwdOut_rel _ ho⟩
  · rintro s _ o o' rfl ho
    exact rHoare_ret fun _ _ hh => ⟨hh, rfl, fwdOut_rel _ ho⟩

/-- **Opacity of the simulator**: it reads no key of the functionality. -/
theorem tlsSimKSProt_opaque : (tlsSimKSProt A π).Opaque tOuterView subView :=
  ⟨Eq, tlsSimKSProt_unwinding A π⟩

/-- **The simulator of the handshake over the key schedule** as a bundled opaque simulator. -/
noncomputable def tlsSimKS :
    Simulator (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) (FEv (TKey Sec)) (FOut (TKey Sec))
      tOuterView subView :=
  Simulator.ofMultiHybrid (tlsSimKSProt A π) (tlsSimKSProt_opaque A π)

variable [Fintype Sec] [Nonempty Sec]

/-- The steps of the simulated world, the simulator running with the functionality, do not
touch the heap. -/
theorem simWorldKS_pureNF :
    ∀ t e, PureNF (((tlsSimKSProt A π).withSub
      (F_AKEImp (SPComp.sample (TKey Sec)) srvImp true)).step t e) :=
  withSub_pureNF _ _ (F_AKEImp_pureNF srvImp) (simStartKS_pureNF A π)
    (fun _ _ => pureNF_pure _) (fun _ _ => pureNF_pure _)

/-- **The simulated game**: the oracle game of the simulator running with the functionality. -/
noncomputable def simGameKS : KeyedGame (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) :=
  pureGame ((tlsSimKSProt A π).withSub (F_AKEImp (SPComp.sample (TKey Sec)) srvImp true))
    (simWorldKS_pureNF A π)

end Sim

/-! ## The reduction of the Finished values -/

/-- An oracle program over two oracles as a program over the second: a query of the first is
answered by a draw from the stateful oracle `orc`. -/
def absorbL {Q₁ A₁ Q₂ A₂ S β : Type} (orc : S → Q₁ → PMF (A₁ × S)) :
    OracleAdv (Q₁ ⊕ Q₂) (A₁ ⊕ A₂) β → S → OracleAdv Q₂ A₂ β
  | .ret b, _ => .ret b
  | .rand p k, s => .rand p fun x => absorbL orc (k x) s
  | .query d k, s =>
    match d with
    | .inl q => .rand (orc s q) fun x => absorbL orc (k (.inl x.1)) x.2
    | .inr q => .query q fun a => absorbL orc (k (.inr a)) s

/-- An oracle program whose queries carry an index of `H` as a program over `n + 1` numbered
indices: an index is numbered by its rank among the indices asked so far. -/
def rankQ {H D R β : Type} [DecidableEq H] (n : ℕ) :
    OracleAdv (H × D) R β → List H → OracleAdv (Fin (n + 1) × D) R β
  | .ret b, _ => .ret b
  | .rand p k, l => .rand p fun x => rankQ n (k x) l
  | .query d k, l =>
    .query (Fin.ofNat (n + 1) (MultiKeyPRF.rank l d.1), d.2) fun a =>
      rankQ n (k a) (MultiKeyPRF.addIdx l d.1)

section Statements

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] (A : KSAlg W Tr VK SK Sig Sec) (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The adversary of the Finished values** against the multi-key PRF game of `A.fin` with
`n + 1` keys, for the environment `Z`: it runs `Z` against the filtered handshake over a copy of
the ideal key-schedule game that it samples itself, and asks its oracle for the Finished values
under honest handshake traffic secrets, at the rank of the handle and the transcript. -/
noncomputable def finRedKS {ζ : Type} (n : ℕ)
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    OracleAdv (Fin (n + 1) × Tr) Sec Bool :=
  .rand (gksIdeal (tlsInst π)).keyDist fun key =>
    rankQ n (absorbL ((gksIdeal (tlsInst π)).oracle key)
      ((hsKSFin (Hs := Hs) A π.F.a0 true).reduction Z) (gksIdeal (tlsInst π)).init) []

/-! ## The horizontal direction: the key derivation -/

/-- The advantage of an environment between the systems of two protocols over two oracle games
is the distance of the acceptance probabilities of the two reductions. -/
theorem adv_sys_sys {τ τ' E O Q Q' R R' ζ : Type} (P : OProt τ E O Q R)
    (P' : OProt τ' E O Q' R') (G : KeyedGame Q R) (G' : KeyedGame Q' R')
    (Z : Env (Strat ζ E O) ζ) :
    adv (P.sys G) (P'.sys G') Z =
      absDiff (G.accept (P.reduction Z)) (G'.accept (P'.reduction Z)) := by
  rw [adv_eq, OProt.prTrue_view_sys, OProt.prTrue_view_sys]

/-- **The handshake over the real key schedule realizes the handshake over the key-schedule
functionality** (the horizontal direction of the square; BDEFKK Theorem C.1 in the context of
the handshake). For every environment `Z` the distance is at most `ksBound` of `tlsInst π` at
the reduction of `Z` against the handshake. -/
theorem tlsKS_realizes_ideal :
    Realizes (tlsRealKS A π) (tlsIdealKS A π)
      fun _ Z => ksBound (tlsInst π) ((hsKS (Hs := Hs) A π.F.a0 false).reduction Z) :=
  ks_realizes_sys (tlsInst π) (hsKS A π.F.a0 false)

/-! ## The real and the filtered handshake over the key-schedule functionality -/

/-- The distance of the real and the filtered handshake over the key-schedule functionality at
the environment `Z`: the distance of the acceptance probabilities of the two reductions in the
ideal key-schedule game. -/
noncomputable def sigGapKS {ζ : Type}
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) : ℝ≥0∞ :=
  absDiff ((gksIdeal (tlsInst π)).accept ((hsKS (Hs := Hs) A π.F.a0 false).reduction Z))
    ((gksIdeal (tlsInst π)).accept ((hsKS (Hs := Hs) A π.F.a0 true).reduction Z))

/-- **The real handshake over the key-schedule functionality realizes the filtered one**, with
bound `sigGapKS`. -/
theorem tlsKS_ideal_realizes_filt :
    Realizes (tlsIdealKS A π) (tlsFiltKS A π) fun _ Z => sigGapKS A π Z :=
  fun _ Z => le_of_eq (adv_sys_sys _ _ _ _ Z)

variable [Fintype Sec] [Nonempty Sec]

/-- **The horizontal direction at the bound of Theorem 4.5 of BDEFKK.** For output names that
are expanded names and a bound `q` on the queries of the hop reductions of the reduction of the
environment, the handshake over the real key schedule realizes the handshake over the
key-schedule functionality with bound `tlsT45BoundP`. -/
theorem tlsKS_realizes_ideal_t45 [Fintype Hs] [Nonempty Hs] (rp : SrcReps π.src π.F.xhs)
    (hOx : ∀ n, π.O n = true → (tlsInst π).G.isXpd n = true)
    (q : (ζ : Type) → Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ → ℕ)
    (hq : ∀ ζ Z i, (hopRed (tlsInst π) noN
      (advI i ((hsKS (Hs := Hs) A π.F.a0 false).reduction Z))).IsQueryBound (q ζ Z)) :
    Realizes (tlsRealKS A π) (tlsIdealKS A π)
      fun ζ Z => tlsT45BoundP π rp (q ζ Z) ((hsKS (Hs := Hs) A π.F.a0 false).reduction Z) :=
  fun ζ Z => (OProt.adv_sys _ _ _ Z).trans_le (tls_ks_t45_out π rp hOx (q ζ Z) _ (hq ζ Z))

/-! ## The vertical direction: the handshake -/

/-- The distance of the filtered handshake over the key-schedule functionality and the simulated
game at the environment `Z`. -/
noncomputable def simGapKS {ζ : Type}
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) : ℝ≥0∞ :=
  absDiff ((gksIdeal (tlsInst π)).accept ((hsKS (Hs := Hs) A π.F.a0 true).reduction Z))
    ((simGameKS A π).accept
      ((OProt.oracle (Q := TOEv W Tr Sig Sec) (A := TOOut W VK SK Sig Sec)).reduction Z))

/-- **The simulated world as an oracle game**: the oracle system of `simGameKS` realizes the
simulator running with the functionality at distance `0`. -/
theorem simWorldKS_realizes :
    Realizes ((OProt.oracle (Q := TOEv W Tr Sig Sec) (A := TOOut W VK SK Sig Sec)).sys
        (simGameKS A π))
      ((tlsSimKSProt A π).withSub (F_AKEImp (SPComp.sample (TKey Sec)) srvImp true))
      (fun _ _ => 0) :=
  pureGame_realizes _ _

/-- **The filtered handshake over the key-schedule functionality realizes `F_AKEImp … srvImp`
behind `tlsSimKS`, in oracle-game form.** Ideal functionality:
`F_AKEImp (SPComp.sample (TKey Sec)) srvImp true`, unilaterally authenticated key exchange with
uniform four-component keys. Real world: `tlsFiltKS A π`. Simulator: `tlsSimKS A π`. For every
environment `Z` the distance is at most `simGapKS A π Z`. -/
theorem tlsKS_filt_realizesSim_oracleGame :
    RealizesSim (tlsFiltKS A π) (F_AKEImp (SPComp.sample (TKey Sec)) srvImp true)
      (tlsSimKS A π) (fun _ Z => simGapKS A π Z) :=
  fun ζ Z => le_of_le_of_eq
    ((Realizes.trans (fun _ Z => le_of_eq (adv_sys_sys _ _ _ _ Z))
      (simWorldKS_realizes A π)) ζ Z) (add_zero _)

/-- Whether the step of the package of the output keys at the query `d` from the state `s` is a
dishonest registration at an output name whose value is the logged value of an honest key: the
query registers a dishonest key at a handle that has none, and the log of that name holds the
value with honest entries only. In the ideal key-schedule game the log pattern of an output name
is `F`, so such a registration ends the game (`regK_F_of_logged`). -/
noncomputable def hitBadKS : (outPkg (tlsInst π)).State → OQ (tlsInst π) → Bool
  | s, ⟨⟨.key n, hn⟩, .set h false k⟩ =>
    let σ : KPSt KSName String (ℕ × W) W Tr Hs Sec := (s ⟨.key n, hn⟩).2
    (σ.tab h).isNone && decide (logHonP σ.log k = some true)
  | _, _ => false

/-- The package of the output keys with a sticky flag that a step sets when `hitBadKS` holds of
the query and the state before it. -/
noncomputable def outPkgHitKS : KeyedGame (OQ (tlsInst π)) (OA (tlsInst π)) where
  Key := (outPkg (tlsInst π)).Key
  State := (outPkg (tlsInst π)).State × Bool
  keyDist := (outPkg (tlsInst π)).keyDist
  oracle k s d := ((outPkg (tlsInst π)).oracle k s.1 d).map fun x =>
    (x.1, (x.2, s.2 || hitBadKS π s.1 d))
  init := ((outPkg (tlsInst π)).init, false)

/-- **The hit event of the vertical direction** at the environment `Z`: the probability that, in
the filtered handshake over the ideal key-schedule game, a dishonest registration at an output
name has the logged value of an honest key (`hitBadKS`). The environment sees the honest key of a
completed session before it steers a corrupt peer's session to the registration, and the value
of a dishonest registration is a function of the shares and transcripts that the environment
supplies; the hypotheses on the source, the sampler, the output names and the transcripts do not
bound this probability. -/
noncomputable def hitKS {ζ : Type}
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) : ℝ≥0∞ :=
  ((outPkgHitKS π).keyDist.bind fun k =>
    (OracleAdv.run (((outPkgHitKS π).over (ksSim (tlsInst π))).oracle k)
      ((hsKS (Hs := Hs) A π.F.a0 true).reduction Z)
      ((outPkgHitKS π).over (ksSim (tlsInst π))).init).map fun x => x.2.2.2) true

/-- **The bound of the vertical direction** at the environment `Z` with `r` rounds, for a source
with secrets in `Sc`: the multi-key PRF advantage of `finRedKS` against `A.fin` with `2 * r + 1`
keys, the collision bound of the shares, the hit event `hitKS`, and the collision bound of
`6 * r` sampled output keys. -/
noncomputable def tlsKSVertBound (Sc : Type) [Fintype Sc] {ζ : Type}
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) : ℝ≥0∞ :=
  KeyedGame.advantage (mkPRF2L A.fin (2 * Z.input.rounds + 1))
      (mkPRF2R Tr Sec (2 * Z.input.rounds + 1)) (finRedKS A π (2 * Z.input.rounds) Z) +
    TLSSquareGDH.tlsCollBound Sc Z.input.rounds +
    hitKS A π Z +
    ((6 * Z.input.rounds : ℕ) : ℝ≥0∞) ^ 2 * collProb π.u id

/-- **The filtered handshake over the key-schedule functionality realizes `F_AKEImp … srvImp`
behind `tlsSimKS`**, with bound `tlsKSVertBound`. The premise `hGap` is the bound of the distance
`simGapKS` by `tlsKSVertBound` at every environment. -/
theorem tlsKS_filt_realizesSim {Sc : Type} [Fintype Sc]
    (hGap : ∀ (ζ : Type) (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ),
      simGapKS A π Z ≤ tlsKSVertBound A π Sc Z) :
    RealizesSim (tlsFiltKS A π) (F_AKEImp (SPComp.sample (TKey Sec)) srvImp true)
      (tlsSimKS A π) (fun _ Z => tlsKSVertBound A π Sc Z) :=
  fun ζ Z => (tlsKS_filt_realizesSim_oracleGame A π ζ Z).trans (hGap ζ Z)

/-- **The handshake over the key-schedule functionality realizes `F_AKEImp … srvImp` behind
`tlsSimKS`** (the vertical direction of the square). Ideal functionality:
`F_AKEImp (SPComp.sample (TKey Sec)) srvImp true`. Real world: `tlsIdealKS A π`, the handshake
over the ideal key-schedule game. Simulator: `tlsSimKS A π`. For every environment `Z` the
distance is at most `sigGapKS A π Z`, the distance of the real and the filtered handshake, plus
`tlsKSVertBound`. The premise `hGap` is the bound of `simGapKS` by `tlsKSVertBound` at every
environment. -/
theorem tlsKS_ideal_realizesSim {Sc : Type} [Fintype Sc]
    (hGap : ∀ (ζ : Type) (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ),
      simGapKS A π Z ≤ tlsKSVertBound A π Sc Z) :
    RealizesSim (tlsIdealKS A π) (F_AKEImp (SPComp.sample (TKey Sec)) srvImp true)
      (tlsSimKS A π) (fun _ Z => sigGapKS A π Z + tlsKSVertBound A π Sc Z) :=
  Realizes.trans (tlsKS_ideal_realizes_filt A π) (tlsKS_filt_realizesSim A π hGap)

/-! ## The composite -/

/-- **The TLS 1.3 handshake over the real key schedule realizes `F_AKEImp … srvImp` behind
`tlsSimKS`** (the composite of the square). Ideal functionality:
`F_AKEImp (SPComp.sample (TKey Sec)) srvImp true`, unilaterally authenticated key exchange with
uniform four-component keys and adaptive corruption. Real world: `tlsRealKS A π`, the handshake
over the real key-schedule game of `tlsInst π`. Simulator: `tlsSimKS A π`. For every
environment `Z` the distance is at most `ksBound` of `tlsInst π` at the reduction of `Z` against
the handshake, plus `sigGapKS A π Z`, plus `tlsKSVertBound`. The premise `hGap` is the bound of
`simGapKS` by `tlsKSVertBound` at every environment. -/
theorem tlsKS_realizesSim {Sc : Type} [Fintype Sc]
    (hGap : ∀ (ζ : Type) (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ),
      simGapKS A π Z ≤ tlsKSVertBound A π Sc Z) :
    RealizesSim (tlsRealKS A π) (F_AKEImp (SPComp.sample (TKey Sec)) srvImp true)
      (tlsSimKS A π)
      (fun _ Z => ksBound (tlsInst π) ((hsKS (Hs := Hs) A π.F.a0 false).reduction Z) +
        (sigGapKS A π Z + tlsKSVertBound A π Sc Z)) :=
  Realizes.trans (tlsKS_realizes_ideal A π) (tlsKS_ideal_realizesSim A π hGap)

end Statements

end CatCrypt.Crypto.AKE.TLSSquareKS
