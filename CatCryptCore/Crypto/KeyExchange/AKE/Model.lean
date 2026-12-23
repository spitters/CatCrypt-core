/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeyExchange.AKE.OracleRun
public import CatCryptCore.Crypto.PRPPRFSwitching

/-!
# Multi-session authenticated key exchange: the key-indistinguishability game

A Bellare–Rogaway style model of authenticated key exchange with many parties
and many sessions, long-term key corruption and a single real-or-random Test
query.

A protocol (`AKEProtocol Pty`) over a finite type of parties `Pty` gives
long-term key generation from uniform coins, and for each role an initiation
`start` and a transition `step` of a session state machine; both receive the
session's owner, its intended peer, the owner's secret key, all public keys and
the session's coins. `key` computes the session key of an accepted session from
its state and coins.

The challenger samples the long-term coins of every party, the coins of `ns`
session slots, and the random test key, all uniformly, and runs the adversary on
the public keys against the oracle `oracle P ns b kr rs K`. Its state
(`GState P`) holds the session table in creation order, the corruption flags,
and the index of the tested session. The queries are

* `newSession owner peer role` — create a session in the next free slot and
  return its first message; refused when all `ns` slots are used;
* `send k m` — deliver `m` to the running session `k` and return its answer and
  status; on this step the session records whether its peer is corrupted;
* `reveal k` — return the key of the accepted session `k` and mark it revealed;
* `corrupt p` — return the secret key of `p` and mark `p` corrupted;
* `test k` — for the first Test query on an accepted session, record `k` and
  return its key when `b = true` and the random test key when `b = false`.

Two sessions are partners when both accepted with the same session identifier.
The tested session is fresh (`fresh mode`) when it and its partners are not
revealed, its peer was uncorrupted when it accepted, its peer is never corrupted
unless `mode.pfs` (forward secrecy), and its owner is never corrupted unless
`mode.kci` (key-compromise impersonation). The game outputs the adversary's bit
conjoined with freshness, and `AKE_Advantage` is the distance between the games
with the real and the random test answer.

Session-state reveal, ephemeral-key reveal and the soundness of partnering
(Match security) are not part of this model.

## Main definitions

* `AKEProtocol` — a key-exchange protocol as a pair of session state machines
* `Session`, `GState` — the challenger's session records and state
* `Query`, `Reply` — the adversary interface
* `oracle P ns b kr rs K` — the challenger
* `FreshMode`, `fresh` — freshness with forward-secrecy and KCI options
* `AKEAdversary P` — an adversary: public keys to an oracle program
* `akeDist`, `akeGame`, `AKE_Advantage` — the game and the advantage

## References

* M. Bellare, P. Rogaway, *Entity authentication and key distribution*,
  CRYPTO 1993.
* R. Canetti, H. Krawczyk, *Analysis of key-exchange protocols and their use for
  building secure channels*, EUROCRYPT 2001.
* C. Brzuska, M. Fischlin, B. Warinschi, S. Williams, *Composability of
  Bellare–Rogaway key exchange protocols*, CCS 2011.
* B. Dowling, K. G. Paterson, *A cryptographic analysis of the WireGuard
  protocol*, ACNS 2018, Fig. 2.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open scoped ENNReal

/-- The role of a session. -/
inductive Role where
  | init
  | resp
  deriving DecidableEq

/-- The status of a session. -/
inductive Status (SID : Type) where
  | running
  | accepted (sid : SID)
  | rejected

namespace Status

variable {SID : Type}

/-- The session identifier of an accepted session. -/
def sid? : Status SID → Option SID
  | accepted s => some s
  | _ => none

/-- Whether the session is running. -/
def isRunning : Status SID → Bool
  | running => true
  | _ => false

@[simp] theorem sid?_running : (running : Status SID).sid? = none := rfl
@[simp] theorem sid?_accepted (s : SID) : (accepted s).sid? = some s := rfl
@[simp] theorem sid?_rejected : (rejected : Status SID).sid? = none := rfl
@[simp] theorem isRunning_running : (running : Status SID).isRunning = true := rfl
@[simp] theorem isRunning_accepted (s : SID) : (accepted s).isRunning = false := rfl
@[simp] theorem isRunning_rejected : (rejected : Status SID).isRunning = false := rfl

end Status

/-- A key-exchange protocol for the parties `Pty`. -/
structure AKEProtocol (Pty : Type) : Type 1 where
  /-- Long-term key coins. -/
  KR : Type
  /-- Public keys. -/
  PK : Type
  /-- Secret keys. -/
  SK : Type
  /-- Coins of one session. -/
  Rand : Type
  /-- Protocol messages. -/
  Msg : Type
  /-- Session keys. -/
  Key : Type
  /-- Session identifiers. -/
  SID : Type
  /-- Local session state. -/
  St : Type
  [finKR : Fintype KR]
  [neKR : Nonempty KR]
  [finRand : Fintype Rand]
  [neRand : Nonempty Rand]
  [finKey : Fintype Key]
  [neKey : Nonempty Key]
  [decSID : DecidableEq SID]
  /-- Long-term key pair from coins. -/
  ltKey : KR → PK × SK
  /-- Session initiation: role, owner, peer, owner's secret key, public keys,
  session coins; the initial state and the first message, if any. -/
  start : Role → Pty → Pty → SK → (Pty → PK) → Rand → PMF (St × Option Msg)
  /-- Session transition on an incoming message: the next state, the outgoing
  message, if any, and the status. -/
  step : Role → Pty → Pty → SK → (Pty → PK) → Rand → St → Msg →
    PMF (St × Option Msg × Status SID)
  /-- The session key of a session in state `St`. -/
  key : Role → Pty → Pty → SK → (Pty → PK) → Rand → St → Key

attribute [instance] AKEProtocol.finKR AKEProtocol.neKR AKEProtocol.finRand
  AKEProtocol.neRand AKEProtocol.finKey AKEProtocol.neKey AKEProtocol.decSID

variable {Pty : Type} [DecidableEq Pty] (P : AKEProtocol Pty)

/-! ## Challenger state -/

/-- A session record. -/
structure Session where
  /-- The party running the session. -/
  owner : Pty
  /-- The intended peer. -/
  peer : Pty
  /-- The role. -/
  role : Role
  /-- The local state. -/
  st : P.St
  /-- The status. -/
  status : Status P.SID
  /-- Whether the session key was revealed. -/
  revealed : Bool
  /-- Whether the peer was corrupted at the last step of the session. -/
  peerCorrupt : Bool

/-- The challenger's state. -/
structure GState where
  /-- Sessions in creation order. -/
  sessions : List (Session P)
  /-- Corrupted parties. -/
  corrupted : Pty → Bool
  /-- The index of the tested session. -/
  tested : Option ℕ

/-- The initial state: no sessions, no corruption, no test. -/
def GState.init : GState P := ⟨[], fun _ => false, none⟩

/-- A query of the adversary. -/
inductive Query where
  | newSession (owner peer : Pty) (role : Role)
  | send (k : ℕ) (m : P.Msg)
  | reveal (k : ℕ)
  | corrupt (p : Pty)
  | test (k : ℕ)

/-- A reply of the challenger. -/
inductive Reply where
  | none
  | out (m : Option P.Msg) (s : Status P.SID)
  | key (k : Option P.Key)
  | lt (sk : P.SK)

variable {P}

/-- The public key of party `p` under long-term coins `kr`. -/
def pkOf (kr : Pty → P.KR) (p : Pty) : P.PK := (P.ltKey (kr p)).1

/-- The secret key of party `p` under long-term coins `kr`. -/
def skOf (kr : Pty → P.KR) (p : Pty) : P.SK := (P.ltKey (kr p)).2

/-- The coins of session slot `k`. -/
noncomputable def rsAt {ns : ℕ} (rs : Fin ns → P.Rand) (k : ℕ) : P.Rand :=
  if h : k < ns then rs ⟨k, h⟩ else Classical.choice P.neRand

/-- The key of the session `s` in slot `k`. -/
noncomputable def sessionKey {ns : ℕ} (kr : Pty → P.KR) (rs : Fin ns → P.Rand) (k : ℕ) (s : Session P) :
    P.Key :=
  P.key s.role s.owner s.peer (skOf kr s.owner) (pkOf kr) (rsAt rs k) s.st

/-! ## The challenger -/

/-- `newSession owner peer role`. -/
noncomputable def oNew (ns : ℕ) (kr : Pty → P.KR) (rs : Fin ns → P.Rand) (g : GState P)
    (o p : Pty) (r : Role) : PMF (Reply P × GState P) :=
  if g.sessions.length < ns then
    (P.start r o p (skOf kr o) (pkOf kr) (rsAt rs g.sessions.length)).map fun x =>
      (Reply.out x.2 .running,
        { g with sessions := g.sessions ++ [⟨o, p, r, x.1, .running, false, false⟩] })
  else PMF.pure (Reply.none, g)

/-- `send k m`. -/
noncomputable def oSend (ns : ℕ) (kr : Pty → P.KR) (rs : Fin ns → P.Rand) (g : GState P)
    (k : ℕ) (m : P.Msg) : PMF (Reply P × GState P) :=
  match g.sessions[k]? with
  | some s =>
    if s.status.isRunning then
      (P.step s.role s.owner s.peer (skOf kr s.owner) (pkOf kr) (rsAt rs k) s.st m).map
        fun x =>
          let s' : Session P :=
            { s with st := x.1, status := x.2.2, peerCorrupt := g.corrupted s.peer }
          (Reply.out x.2.1 x.2.2, { g with sessions := g.sessions.set k s' })
    else PMF.pure (Reply.none, g)
  | none => PMF.pure (Reply.none, g)

/-- `reveal k`. -/
noncomputable def oReveal (ns : ℕ) (kr : Pty → P.KR) (rs : Fin ns → P.Rand) (g : GState P)
    (k : ℕ) : PMF (Reply P × GState P) :=
  match g.sessions[k]? with
  | some s =>
    match s.status with
    | .accepted _ =>
      PMF.pure (Reply.key (some (sessionKey kr rs k s)),
        { g with sessions := g.sessions.set k ({ s with revealed := true }) })
    | _ => PMF.pure (Reply.key none, g)
  | none => PMF.pure (Reply.key none, g)

/-- `corrupt p`. -/
noncomputable def oCorrupt (kr : Pty → P.KR) (g : GState P) (p : Pty) :
    PMF (Reply P × GState P) :=
  PMF.pure (Reply.lt (skOf kr p), { g with corrupted := Function.update g.corrupted p true })

/-- `test k` with bit `b` and random test key `K`. -/
noncomputable def oTest (ns : ℕ) (b : Bool) (kr : Pty → P.KR) (rs : Fin ns → P.Rand)
    (K : P.Key) (g : GState P) (k : ℕ) : PMF (Reply P × GState P) :=
  match g.tested, g.sessions[k]? with
  | none, some s =>
    match s.status with
    | .accepted _ =>
      PMF.pure (Reply.key (some (if b then sessionKey kr rs k s else K)),
        { g with tested := some k })
    | _ => PMF.pure (Reply.key none, g)
  | _, _ => PMF.pure (Reply.key none, g)

/-- The challenger with `ns` session slots, test bit `b`, long-term coins `kr`,
session coins `rs` and random test key `K`. -/
noncomputable def oracle (ns : ℕ) (b : Bool) (kr : Pty → P.KR) (rs : Fin ns → P.Rand)
    (K : P.Key) (g : GState P) : Query P → PMF (Reply P × GState P)
  | .newSession o p r => oNew ns kr rs g o p r
  | .send k m => oSend ns kr rs g k m
  | .reveal k => oReveal ns kr rs g k
  | .corrupt p => oCorrupt kr g p
  | .test k => oTest ns b kr rs K g k

/-! ## Freshness -/

/-- Freshness options: `pfs` allows corruption of the tested session's peer after
the session accepted; `kci` allows corruption of the tested session's owner. -/
structure FreshMode where
  /-- Forward secrecy. -/
  pfs : Bool
  /-- Key-compromise impersonation. -/
  kci : Bool

/-- Freshness of the tested session `s` with identifier `sid` in state `g`. -/
def freshSession (mode : FreshMode) (g : GState P) (s : Session P) (sid : P.SID) : Bool :=
  !s.revealed && g.sessions.all (fun s' => !(decide (s'.status.sid? = some sid) && s'.revealed)) &&
    !s.peerCorrupt && (mode.pfs || !g.corrupted s.peer) && (mode.kci || !g.corrupted s.owner)

/-- The tested session exists, accepted, and is fresh. -/
def fresh (mode : FreshMode) (g : GState P) : Bool :=
  match g.tested with
  | none => false
  | some k =>
    match g.sessions[k]? with
    | none => false
    | some s =>
      match s.status with
      | .accepted sid => freshSession mode g s sid
      | _ => false

/-! ## Game and advantage -/

variable (P)

/-- An adversary: on the public keys, an oracle program with AKE queries that
outputs a guess of the test bit. -/
abbrev AKEAdversary := (Pty → P.PK) → OracleAdv (Query P) (Reply P) Bool

variable [Fintype Pty]

/-- The distribution of the output of the game with test bit `b`: sample the
long-term coins, the session coins and the random test key uniformly, run the
adversary on the public keys, and return its bit conjoined with freshness. -/
noncomputable def akeDist (mode : FreshMode) (ns : ℕ) (b : Bool) (A : AKEAdversary P) :
    PMF Bool :=
  (PMF.uniformFintype (Pty → P.KR)).bind fun kr =>
  (PMF.uniformFintype (Fin ns → P.Rand)).bind fun rs =>
  (PMF.uniformFintype P.Key).bind fun K =>
    (OracleAdv.run (oracle ns b kr rs K) (A (pkOf kr)) (GState.init P)).map
      fun x => x.1 && fresh mode x.2

/-- The key-indistinguishability game with test bit `b`. -/
noncomputable def akeGame (mode : FreshMode) (ns : ℕ) (b : Bool) (A : AKEAdversary P) :
    SPComp Bool :=
  liftPMF (akeDist P mode ns b A)

/-- The AKE advantage: the distance between the games with the real and the
random test answer. -/
noncomputable def AKE_Advantage (mode : FreshMode) (ns : ℕ) (A : AKEAdversary P) : ℝ≥0∞ :=
  Advantage (akeGame P mode ns true A) (akeGame P mode ns false A)

/-- The AKE advantage in terms of the output distributions. -/
theorem AKE_Advantage_eq (mode : FreshMode) (ns : ℕ) (A : AKEAdversary P) :
    AKE_Advantage P mode ns A =
      (akeDist P mode ns true A true - akeDist P mode ns false A true) ⊔
        (akeDist P mode ns false A true - akeDist P mode ns true A true) := by
  simp_all [AKE_Advantage, Advantage, akeGame, prTrue_liftPMF]

/-- An adversary that outputs `false` has advantage `0`. -/
theorem AKE_Advantage_const_false (mode : FreshMode) (ns : ℕ) :
    AKE_Advantage P mode ns (fun _ => OracleAdv.ret false) = 0 := by
  simp_all [AKE_Advantage_eq, akeDist, OracleAdv.run_ret]

end CatCrypt.Crypto.AKE
