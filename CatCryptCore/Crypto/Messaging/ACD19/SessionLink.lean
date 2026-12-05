/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.ACD19.SessionGhost
public import CatCryptCore.GameLang.LinkStop

/-!
# The privacy game of a session scheme over a key interface

The module is a proof step with no numbered counterpart in ACD19: it restates the privacy game
of §3.3 of Alwen, Coretti and Dodis (EUROCRYPT 2019) over an interface of keys, so that the
key packages of `SessionPackages` can be linked.

A session scheme over a key interface (`OSessionScheme`) has the operations of a session scheme
(`SessionScheme`) as oracle programs over the queries `KQ` and answers `KA` of an interface of
keys: the initialisations at the shared key, the send at the coins of `Send`, the receive, and
the reassembly of a party's state at a corruption. The receive draws its coins itself or asks
the interface for them; the coins of `Send` are given with the call, as in the game.

The privacy game over such a scheme is the protocol `sessProt` over the interface (`OProt`): its
activations are the calls of the game, and each activation runs the bookkeeping of `sessStep`,
the loss on a leak, the flag `u` of an answered challenge, the stop flag `z` (`stopEvent`) and a
monitor `SessMonitor`: a log of the calls with a bad event, which for the libsignal model is the
epoch log of ratchet keys and the bad event of a repeated or a stale key. The first activation
draws the key and the bit and runs the initialisations. The judge `sessLinkJudge` of
`KeyedGame.stopJudge` outputs a fair coin before the initialisation, after a failed one, at the
stop and at the bad event, and the outcome of the game otherwise.

A session scheme with coins is a scheme over the interface with one query, answered by fresh
coins of `Rcv` (`SessionScheme.toO`, `coinOracle`); against that oracle, one call of the game
has the distribution of `sessStep` at uniform coins of `Rcv` (`run_sessStepO_toO`).

## Main definitions

* `OSessionScheme` — a session scheme whose operations are oracle programs over a key interface
* `sendStepO`, `challStepO`, `deliverStepO`, `injectStepO`, `corrStepO`, `sessStepO` — the
  calls of the game as oracle programs
* `SessMonitor`, `SessLinkSt`, `SessPhase` — the monitor of the calls, the variables of the
  protocol, and its phase
* `sessCallO`, `sessInitO`, `sessProt` — one call, the initialisation, and the protocol
* `sessStop`, `sessJudge`, `sessLinkJudge` — the stop and the judge of the protocol
* `SessionScheme.toO`, `coinOracle` — a session scheme with coins over the interface of coins

## Main results

* `run_sessStepO_toO` — against fresh coins, a call of the game over `SM.toO` is `sessStep` of
  `SM` at uniform coins of `Rcv`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging.ACD19.SessionLink

open CatCrypt.Core CatCrypt.Crypto CatCrypt.Crypto.Messaging.ACD19
open CatCrypt.Crypto.Messaging.ACD19.Session
open CatCrypt.Crypto.UCTransparent CatCrypt.GameLang

/-! ## Session schemes over a key interface -/

/-- **A session scheme over a key interface** with queries `KQ` and answers `KA`: keys `K`,
coins `CS` of `Send`, states `S` and headers `H`. The initialisations, `Send`, `Rcv` and the
reassembly of a state at a corruption are oracle programs over the interface; `Rcv` draws its
coins itself. -/
structure OSessionScheme (KQ KA K CS S H : Type) where
  /-- `Init-A(k)`, `none` on failure. -/
  initA : K → OracleAdv KQ KA (Option S)
  /-- `Init-B(k)`, `none` on failure. -/
  initB : K → OracleAdv KQ KA (Option S)
  /-- `Send(P, s, m; r)`: the new state and the ciphertext, `none` on failure. -/
  send : Party → S → Bytes → CS → OracleAdv KQ KA (Option (S × Bytes))
  /-- `Rcv(P, s, c)`: the new state and the message, `none` on rejection. -/
  rcv : Party → S → Bytes → OracleAdv KQ KA (Option (S × Bytes))
  /-- The state of `P` returned at its corruption, reassembled from the held state `s`. -/
  corr : Party → S → OracleAdv KQ KA S
  /-- The header of a ciphertext. -/
  hdr : Bytes → Option H

/-! ## The calls of the game as oracle programs -/

section Steps

variable {KQ KA K CS S H : Type}

/-- The answer and the variables after a `Send` of `P` with the result `r`: unchanged on
failure, otherwise the ciphertext with the bookkeeping `sendBook` and the new state of `P`. -/
def sendPost (ΔSM : ℕ) (P : Party) (flag : RecordFlag) (m : Bytes) (st : SessState S) :
    Option (S × Bytes) → Option (SessAnswer S) × SessState S
  | none => (none, st)
  | some (s', c) =>
    (some (.ciphertext c), { sendBook ΔSM P flag m c st with s := Function.update st.s P s' })

/-- The answer and the variables after a receipt by `P` of the record `x` with the result `r` of
`Rcv`: unchanged on rejection, otherwise the epoch and index of `x` with the message (none at a
challenge record, `isChall`), the bookkeeping `receiveBook` and the new state of `P`. -/
def rcvPost (P : Party) (x : SMRecord Bytes Bytes) (isChall : Bool) (st : SessState S) :
    Option (S × Bytes) → Option (SessAnswer S) × SessState S
  | none => (none, st)
  | some (s', m') =>
    (some (.received x.t x.i (if isChall then none else some m')),
      { receiveBook P x st with s := Function.update st.s P s' })

/-- **`transmit-P` and `chall-P` after their `req`** (`sendStep`) as an oracle program. -/
def sendStepO (SM : OSessionScheme KQ KA K CS S H) (ΔSM : ℕ) (P : Party) (flag : RecordFlag)
    (m : Bytes) (cs : CS) (st : SessState S) :
    OracleAdv KQ KA (Option (SessAnswer S) × SessState S) :=
  (SM.send P (st.s P) m cs).bind fun r => .ret (sendPost ΔSM P flag m st r)

/-- **`chall-P(m₀, m₁, r)`** (`challStep`) as an oracle program. -/
def challStepO (SM : OSessionScheme KQ KA K CS S H) (ΔSM ptLen tStar : ℕ) (P : Party)
    (m₀ m₁ : Bytes) (cs : CS) (st : SessState S) :
    OracleAdv KQ KA (Option (SessAnswer S) × SessState S) :=
  let st₁ := epMgmt ΔSM P .good st
  if safeCh ΔSM st₁ P ∧ m₀.size = ptLen ∧ m₁.size = ptLen ∧ st₁.t P = tStar then
    sendStepO SM ΔSM P .chall (if st.b then m₁ else m₀) cs st
  else .ret (none, st)

/-- **`deliver-P(c)`** (`deliverStep`) as an oracle program. -/
def deliverStepO (SM : OSessionScheme KQ KA K CS S H) (E : ℕ) (P : Party) (c : Bytes)
    (st : SessState S) : OracleAdv KQ KA (Option (SessAnswer S) × SessState S) :=
  match st.trans.find? fun x => decide (x.P = P.other ∧ x.c = c) with
  | none => .ret (none, st)
  | some x =>
    if held E P st x then
      (SM.rcv P (st.s P) c).bind fun r =>
        .ret (rcvPost P x (st.chall.any fun y => decide (y.t = x.t ∧ y.i = x.i ∧ y.m = x.m))
          st r)
    else .ret (none, st)

/-- **The reduced `inject-P(c)`** (`injectStep`) as an oracle program. -/
def injectStepO [DecidableEq H] (SM : OSessionScheme KQ KA K CS S H) (ΔSM E : ℕ) (P : Party)
    (c : Bytes) (st : SessState S) : OracleAdv KQ KA (Option (SessAnswer S) × SessState S) :=
  if injectReq ΔSM P c st then
    match st.comp.find? (corresponds SM.hdr P c) with
    | none => .ret (none, st)
    | some x =>
      if held E P st x then
        (SM.rcv P (st.s P) c).bind fun r => .ret (rcvPost P x false st r)
      else .ret (none, st)
  else .ret (none, st)

/-- **`corr-P`** (`corrStep`) as an oracle program: the state of `P` is reassembled by
`SM.corr`; the variables of the game keep the held state. -/
def corrStepO (SM : OSessionScheme KQ KA K CS S H) (E : ℕ) (P : Party) (st : SessState S) :
    OracleAdv KQ KA (Option (SessAnswer S) × SessState S) :=
  if st.chall.any (fun y => decide (y.P = P.other) && held E P st y) then .ret (none, st)
  else (SM.corr P (st.s P)).bind fun s => .ret (some (.state s), corrBook P st)

/-- **One call of the game** (`sessStep`) as an oracle program at the coins `cs` of `Send`. -/
def sessStepO [DecidableEq H] (SM : OSessionScheme KQ KA K CS S H) (ΔSM E ptLen tStar : ℕ)
    (q : SessQuery CS) (cs : CS) (st : SessState S) :
    OracleAdv KQ KA (Option (SessAnswer S) × SessState S) :=
  match q with
  | .transmit P m _ => sendStepO SM ΔSM P .norm m cs st
  | .chall P m₀ m₁ _ => challStepO SM ΔSM ptLen tStar P m₀ m₁ cs st
  | .deliver P c => deliverStepO SM E P c st
  | .inject P c => injectStepO SM ΔSM E P c st
  | .corr P => corrStepO SM E P st

end Steps

/-! ## The protocol of the game -/

/-- **A monitor of the calls of the game**: a log `L` from the variables after the
initialisation, its update at a call from the variables and the log before the call and the
answer and the variables after it, and the bad event of a call, read at the same arguments. -/
structure SessMonitor (S CS L : Type) where
  /-- The log after the initialisation. -/
  init : SessState S → L
  /-- The log after a call. -/
  step : SessQuery CS → SessState S × L → Option (SessAnswer S) × SessState S → L
  /-- The bad event of a call. -/
  bad : SessQuery CS → SessState S × L → Option (SessAnswer S) × SessState S → Bool

/-- **The variables of the protocol** after the initialisation: the variables of the game, the
log of the monitor, the flag `u` of an answered challenge, the stop flag `z` and the bad
flag. -/
structure SessLinkSt (S L : Type) where
  /-- The variables of the game. -/
  st : SessState S
  /-- The log of the monitor. -/
  log : L
  /-- A challenge was answered. -/
  u : Bool
  /-- The stop event occurred. -/
  z : Bool
  /-- The bad event of the monitor occurred. -/
  bad : Bool

/-- The phase of the protocol: before the initialisation, after a failed one, and running. -/
inductive SessPhase (S L : Type) where
  /-- Before the initialisation. -/
  | fresh
  /-- After a failed initialisation (L7). -/
  | failed
  /-- After a successful initialisation, with the variables of the protocol. -/
  | live (x : SessLinkSt S L)

section Prot

variable {KQ KA K CS S H L : Type} [DecidableEq H] [Fintype CS] [Nonempty CS]
  (SM : OSessionScheme KQ KA K CS S H) (mon : SessMonitor S CS L) (ΔSM E ptLen : ℕ)
  (tLStar : WithBot ℕ) (tStar : ℕ)

/-- **One call of the game over the interface** from the variables `x`: while the game runs,
the coins of `Send` by `sam-if-nec`, the call `sessStepO`, the loss on a leak, the flags `u`
and `z` read at the answer of the call before the loss (as in `flagStep`), and the log and the
bad flag of the monitor read at the answer and the variables after the loss. A call after the
end of the game answers `none` and changes nothing. -/
noncomputable def sessCallO (x : SessLinkSt S L) (q : SessQuery CS) :
    OracleAdv KQ KA (SessLinkSt S L × Option (SessAnswer S)) :=
  if x.st.status = .running then
    .rand (samIfNec (SMQuery.sendCoins q)) fun r =>
      (sessStepO SM ΔSM E ptLen tStar q r.1 x.st).bind fun y =>
        .ret (⟨(loseIfLeak tLStar tStar y).2, mon.step q (x.st, x.log) (loseIfLeak tLStar tStar y),
          x.u || challAnswered q y.1, x.z || stopEvent tStar x.st q y.1,
          x.bad || mon.bad q (x.st, x.log) (loseIfLeak tLStar tStar y)⟩,
          (loseIfLeak tLStar tStar y).1)
  else .ret (x, none)

variable [Fintype K] [Nonempty K]

/-- **The initialisation over the interface** (`initOf`): a uniform key `k` and bit `b`, then
`Init-A(k)` and, when it succeeds, `Init-B(k)`; the variables `initState` with the log of the
monitor and no flag, or the failed phase. -/
noncomputable def sessInitO : OracleAdv KQ KA (SessPhase S L) :=
  .rand (PMF.uniformFintype K) fun k => .rand (PMF.uniformFintype Bool) fun b =>
    (SM.initA k).bind fun oA =>
      match oA with
      | none => .ret .failed
      | some sA => (SM.initB k).bind fun oB =>
        match oB with
        | none => .ret .failed
        | some sB =>
          .ret (.live ⟨initState sA sB b, mon.init (initState sA sB b), false, false, false⟩)

/-- One call of the game in the phase `w`: the call `sessCallO` while running, `none` after a
failed initialisation, and the initialisation first in the fresh phase. -/
noncomputable def sessPhaseCall (w : SessPhase S L) (q : SessQuery CS) :
    OracleAdv KQ KA (SessPhase S L × Option (SessAnswer S)) :=
  match w with
  | .fresh =>
    (sessInitO SM mon).bind fun w' =>
      match w' with
      | .live x =>
        (sessCallO SM mon ΔSM E ptLen tLStar tStar x q).bind fun p => .ret (.live p.1, p.2)
      | w'' => .ret (w'', none)
  | .failed => .ret (.failed, none)
  | .live x => (sessCallO SM mon ΔSM E ptLen tLStar tStar x q).bind fun p => .ret (.live p.1, p.2)

/-- **The privacy game of a session scheme over a key interface as a protocol**: the events are
the calls of the game and the outputs their answers; the first activation draws the key and the
bit and runs the initialisations (`sessInitO`), and each activation runs the call
`sessCallO`. -/
noncomputable def sessProt :
    OProt (SessPhase S L) (SessQuery CS) (Option (SessAnswer S)) KQ KA where
  init := .fresh
  step := sessPhaseCall SM mon ΔSM E ptLen tLStar tStar

end Prot

section Judge

variable {S L : Type}

/-- **The stop of the protocol**: before the initialisation, after a failed one, and at the
stop flag or the bad flag. -/
def sessStop : SessPhase S L → Bool
  | .fresh => true
  | .failed => true
  | .live x => x.z || x.bad

/-- **The judge of the protocol off the stop**: the outcome `gameOutcome` of the guess at the
variables of the game, and a fair coin in the other phases. -/
noncomputable def sessJudge (p : Bool × SessPhase S L) : PMF Bool :=
  match p.2 with
  | .live x => gameOutcome x.st.status x.st.b p.1
  | _ => PMF.uniformFintype Bool

/-- **The judge of a keyed game seen through `sessProt`** (`KeyedGame.stopJudge`): a fair coin
at the stop of the protocol and the outcome of the game otherwise; `T` is the state of the keyed
game underneath, which is not read. -/
noncomputable abbrev sessLinkJudge (T : Type) : Bool × (SessPhase S L × T) → PMF Bool :=
  KeyedGame.stopJudge sessStop sessJudge

end Judge

/-! ## A session scheme with coins over the interface of coins -/

section Coins

variable {K CA CS CR S H : Type}

/-- **The oracle of fresh coins**: every query is answered by uniform coins of `Rcv`. -/
noncomputable def coinOracle (CR : Type) [Fintype CR] [Nonempty CR] (u : Unit) (_ : Unit) :
    PMF (CR × Unit) :=
  (PMF.uniformFintype CR).map fun cr => (cr, u)

/-- **A session scheme with coins over the interface of coins**: `Init-A` draws its coins, `Rcv`
asks the interface for its coins, the other operations make no query, and a corruption returns
the held state. -/
noncomputable def _root_.CatCrypt.Crypto.Messaging.ACD19.Session.SessionScheme.toO
    [Fintype CA] [Nonempty CA]
    (SM : SessionScheme K CA CS CR S H) : OSessionScheme Unit CR K CS S H where
  initA k := .rand (PMF.uniformFintype CA) fun ca => .ret (SM.initA k ca)
  initB k := .ret (SM.initB k)
  send P s m cs := .ret (SM.send P s m cs)
  rcv P s c := .query () fun cr => .ret (SM.rcv P s c cr)
  corr _ s := .ret s
  hdr := SM.hdr

variable [DecidableEq H] [Fintype CA] [Nonempty CA] [Fintype CR] [Nonempty CR]

/-- **Against fresh coins a call over `SM.toO` is `sessStep`**: the answer and the variables of
one call of the game over the interface, run against `coinOracle`, have the distribution of
`sessStep` of `SM` at the coins `cs` of `Send` and uniform coins of `Rcv`. -/
theorem run_sessStepO_toO (SM : SessionScheme K CA CS CR S H) (ΔSM E ptLen tStar : ℕ)
    (q : SessQuery CS) (cs : CS) (st : SessState S) :
    (OracleAdv.run (coinOracle CR) (sessStepO SM.toO ΔSM E ptLen tStar q cs st) ()).map
        Prod.fst =
      (PMF.uniformFintype CR).map fun cr => sessStep SM ΔSM E ptLen tStar q (cs, cr) st := by
  have hsend : ∀ (P : Party) (flag : RecordFlag) (m : Bytes),
      sendStep SM ΔSM P flag m cs st = sendPost ΔSM P flag m st (SM.send P (st.s P) m cs) := by
    intro P flag m
    unfold sendStep sendPost
    cases SM.send P (st.s P) m cs <;> rfl
  have hrun : ∀ (g : Option (S × Bytes) → Option (SessAnswer S) × SessState S) (P : Party)
      (c : Bytes),
      (OracleAdv.run (coinOracle CR) ((SM.toO.rcv P (st.s P) c).bind fun r => .ret (g r))
        ()).map Prod.fst = (PMF.uniformFintype CR).map fun cr => g (SM.rcv P (st.s P) c cr) := by
    intro g P c
    simp only [SessionScheme.toO, OracleAdv.bind, OracleAdv.run_query, OracleAdv.run_ret,
      coinOracle, PMF.map_bind, PMF.bind_map, Function.comp_def, PMF.pure_map]
    rfl
  have hc : ∀ (y : Option (SessAnswer S) × SessState S),
      (PMF.uniformFintype CR).map (fun _ => y) = PMF.pure y := fun y => PMF.map_const _ y
  cases q with
  | transmit P m r =>
    simp only [sessStepO, sendStepO, SessionScheme.toO, OracleAdv.bind_ret, OracleAdv.run_ret,
      PMF.pure_map, sessStep, hsend, hc]
  | chall P m₀ m₁ r =>
    simp only [sessStepO, challStepO, sessStep, challStep]
    split_ifs <;>
      simp only [sendStepO, SessionScheme.toO, OracleAdv.bind_ret, OracleAdv.run_ret,
        PMF.pure_map, hsend, hc]
  | deliver P c =>
    simp only [sessStepO, deliverStepO, sessStep, deliverStep]
    split
    next _ hf => simp only [hf, OracleAdv.run_ret, PMF.pure_map, hc]
    next _ x hf =>
      simp only [hf]
      by_cases hh : held E P st x
      · simp only [hh, ↓reduceIte]
        rw [hrun]
        rfl
      · simp only [hh, OracleAdv.run_ret, PMF.pure_map, hc, Bool.false_eq_true, ↓reduceIte]
  | inject P c =>
    have hhdr : SM.toO.hdr = SM.hdr := rfl
    simp only [sessStepO, injectStepO, sessStep, injectStep, hhdr]
    split_ifs
    · split
      next _ hf => simp only [hf, OracleAdv.run_ret, PMF.pure_map, hc]
      next _ x hf =>
        simp only [hf]
        by_cases hh : held E P st x
        · simp only [hh, ↓reduceIte]
          rw [hrun]
          rfl
        · simp only [hh, OracleAdv.run_ret, PMF.pure_map, hc, Bool.false_eq_true, ↓reduceIte]
    · simp only [OracleAdv.run_ret, PMF.pure_map, hc]
  | corr P =>
    simp only [sessStepO, corrStepO, sessStep, corrStep]
    split_ifs <;>
      simp only [SessionScheme.toO, OracleAdv.bind_ret, OracleAdv.run_ret, PMF.pure_map, hc]

end Coins

end CatCrypt.Crypto.Messaging.ACD19.SessionLink
