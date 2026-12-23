/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeyExchange.AKE.Model
public import CatCryptCore.Crypto.Signatures.EUFCMAPMF
public import CatCryptCore.Crypto.Assumptions.CyclicGroup

/-!
# Signed Diffie–Hellman key exchange in the AKE model

The three-message signed Diffie–Hellman protocol (ISO/IEC 9798-3, the SIG-DH
protocol of Canetti–Krawczyk 2001) over a cyclic group `cg` and a signature
scheme `S` on messages `(role, X, Y, peer)`:

```
initiator A (peer B)                         responder B (peer A)
X = g^x                    ── m1 X ──▶
                           ◀── m2 Y σ_B ──   Y = g^y, σ_B = Sig_B(resp, X, Y, A)
verify σ_B under pk_B; accept (X, Y), key Y^x
σ_A = Sig_A(init, X, Y, B) ── m3 σ_A ──▶     verify σ_A under pk_A; accept (X, Y), key X^y
```

The session coins are the ephemeral exponent; the session identifier is `(X, Y)`.
A message that does not fit the session's state is rejected.

The challenger of the AKE game for this protocol performs at most one signing
per query. `sdhOracle e sgn` is the challenger written in that form: for each
query it computes a signing request `(party, message)` or none, signs with
`sgn`, and finishes deterministically. The environment `e : Env` supplies the
public keys, the answers to corruption, the ephemeral share of each slot, the key
of each session and the random test key. `oracle_eq_sdhOracle` identifies the
challenger of the AKE game with `sdhOracle (gameEnv …) (honestSign …)`.

## Main definitions

* `SigMsg`, `Msg`, `St` — signed messages, protocol messages, session states
* `startCore`, `stepReq`, `stepOut`, `keyCore` — the deterministic parts of the
  protocol
* `sdhProtocol cg S` — the protocol as an `AKEProtocol`
* `Env`, `gameEnv` — challenger environments
* `sdhOracle` — the challenger with explicit signing requests

## Main results

* `oracle_eq_sdhOracle` — the AKE challenger of `sdhProtocol cg S` is `sdhOracle`
  in the game environment with honest signing
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.SignedDH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Signatures
open scoped ENNReal

variable (Pty : Type) (G : Type)

/-- A signed message: the signer's role, the two shares and the intended peer. -/
abbrev SigMsg := Role × G × G × Pty

/-- Protocol messages. -/
inductive Msg (Sig : Type) where
  | m1 (X : G)
  | m2 (Y : G) (σ : Sig)
  | m3 (σ : Sig)

/-- Session states. -/
inductive St where
  | initWait (X : G)
  | initDone (X Y : G)
  | respWait1
  | respWait3 (X Y : G)
  | respDone (X Y : G)

variable {Pty G}
variable (cg : CyclicGroupDef) {PK SK Sig : Type} [Inhabited Sig]

/-- The initial state and first message of a session with ephemeral share `sh`. -/
def startCore (sh : cg.G) : Role → St cg.G × Option (Msg cg.G Sig)
  | .init => (.initWait sh, some (.m1 sh))
  | .resp => (.respWait1, none)

variable [DecidableEq Pty] (S : PSigScheme (SigMsg Pty cg.G) PK SK Sig)

/-- The message a session signs on receiving `m`, if any: `pkPeer` is the peer's
public key and `sh` the session's ephemeral share. -/
def stepReq (pkPeer : PK) (sh : cg.G) (role : Role) (owner peer : Pty) (st : St cg.G)
    (m : Msg cg.G Sig) : Option (SigMsg Pty cg.G) :=
  match role, st, m with
  | .resp, .respWait1, .m1 X => some (.resp, X, sh, peer)
  | .init, .initWait X, .m2 Y σ =>
    if S.verify pkPeer (.resp, X, Y, owner) σ then some (.init, X, Y, peer) else none
  | _, _, _ => none

/-- The next state, outgoing message and status of a session on receiving `m`,
given the signature produced for the request of `stepReq`, if any. -/
def stepOut (pkPeer : PK) (sh : cg.G) (role : Role) (owner : Pty) (st : St cg.G)
    (m : Msg cg.G Sig) (σ' : Option Sig) :
    St cg.G × Option (Msg cg.G Sig) × Status (cg.G × cg.G) :=
  match role, st, m with
  | .resp, .respWait1, .m1 X => (.respWait3 X sh, some (.m2 sh (σ'.getD default)), .running)
  | .init, .initWait X, .m2 Y σ =>
    if S.verify pkPeer (.resp, X, Y, owner) σ then
      (.initDone X Y, some (.m3 (σ'.getD default)), .accepted (X, Y))
    else (.initWait X, none, .rejected)
  | .resp, .respWait3 X Y, .m3 σ =>
    if S.verify pkPeer (.init, X, Y, owner) σ then (.respDone X Y, none, .accepted (X, Y))
    else (.respWait3 X Y, none, .rejected)
  | _, st, _ => (st, none, .rejected)

/-- The session key of a session with ephemeral exponent `ρ`. -/
def keyCore (role : Role) (ρ : cg.S) : St cg.G → cg.G
  | .initDone _ Y => if role = .init then cg.groupExp Y ρ else cg.gone
  | .respDone X _ => if role = .resp then cg.groupExp X ρ else cg.gone
  | _ => cg.gone

/-- Sign the request, if any, and finish. -/
noncomputable def handle {β : Type} (sgn : Pty → SigMsg Pty cg.G → PMF Sig)
    (signer : Pty) (req : Option (SigMsg Pty cg.G)) (fin : Option Sig → β) : PMF β :=
  match req with
  | none => PMF.pure (fin none)
  | some μ => (sgn signer μ).map fun σ => fin (some σ)

/-- The signed Diffie–Hellman protocol. -/
@[reducible] noncomputable def sdhProtocol : AKEProtocol Pty where
  KR := S.KR
  PK := PK
  SK := SK
  Rand := cg.S
  Msg := Msg cg.G Sig
  Key := cg.G
  SID := cg.G × cg.G
  St := St cg.G
  ltKey := S.keygen
  start role _ _ _ _ ρ := PMF.pure (startCore cg (cg.exp ρ) role)
  step role owner peer sk pks ρ st m :=
    handle cg (fun _ μ => S.sign sk μ) owner (stepReq cg S (pks peer) (cg.exp ρ) role owner peer st m)
      (stepOut cg S (pks peer) (cg.exp ρ) role owner st m)
  key role _ _ _ _ ρ st := keyCore cg role ρ st

omit [DecidableEq Pty] in
theorem sdhProtocol_start (role : Role) (o p : Pty) (sk : SK) (pks : Pty → PK) (ρ : cg.S) :
    (sdhProtocol cg S).start role o p sk pks ρ = PMF.pure (startCore cg (cg.exp ρ) role) := rfl

omit [DecidableEq Pty] in
theorem sdhProtocol_step (role : Role) (o p : Pty) (sk : SK) (pks : Pty → PK) (ρ : cg.S)
    (st : St cg.G) (m : Msg cg.G Sig) :
    (sdhProtocol cg S).step role o p sk pks ρ st m =
      handle cg (fun _ μ => S.sign sk μ) o (stepReq cg S (pks p) (cg.exp ρ) role o p st m)
        (stepOut cg S (pks p) (cg.exp ρ) role o st m) := rfl

/-! ## The challenger with explicit signing requests -/

/-- A challenger environment. -/
structure Env where
  /-- Number of session slots. -/
  ns : ℕ
  /-- The test bit. -/
  b : Bool
  /-- Public keys. -/
  pk : Pty → PK
  /-- Answers to corruption. -/
  sk : Pty → SK
  /-- The ephemeral share of each slot. -/
  sh : ℕ → cg.G
  /-- The key of the session in each slot. -/
  ky : ℕ → Session (sdhProtocol cg S) → cg.G
  /-- The random test key. -/
  tk : cg.G

variable {cg S}

/-- The signing request of `send k m`. -/
def sendReq (e : Env cg S) (g : GState (sdhProtocol cg S)) (k : ℕ) (m : Msg cg.G Sig) :
    Option (Pty × SigMsg Pty cg.G) :=
  match g.sessions[k]? with
  | some s =>
    if s.status.isRunning then
      (stepReq cg S (e.pk s.peer) (e.sh k) s.role s.owner s.peer s.st m).map fun μ => (s.owner, μ)
    else none
  | none => none

/-- The reply and next state of `send k m` given the signature. -/
def sendFin (e : Env cg S) (g : GState (sdhProtocol cg S)) (k : ℕ) (m : Msg cg.G Sig)
    (σ' : Option Sig) : Reply (sdhProtocol cg S) × GState (sdhProtocol cg S) :=
  match g.sessions[k]? with
  | some s =>
    if s.status.isRunning then
      let x := stepOut cg S (e.pk s.peer) (e.sh k) s.role s.owner s.st m σ'
      let s' : Session (sdhProtocol cg S) :=
        { s with st := x.1, status := x.2.2, peerCorrupt := g.corrupted s.peer }
      (Reply.out x.2.1 x.2.2, { g with sessions := g.sessions.set k s' })
    else (Reply.none, g)
  | none => (Reply.none, g)

/-- The reply and next state of `newSession o p r`. -/
def newFin (e : Env cg S) (g : GState (sdhProtocol cg S)) (o p : Pty) (r : Role) :
    Reply (sdhProtocol cg S) × GState (sdhProtocol cg S) :=
  if g.sessions.length < e.ns then
    let x := startCore (Sig := Sig) cg (e.sh g.sessions.length) r
    (Reply.out x.2 .running,
      { g with sessions := g.sessions ++ [⟨o, p, r, x.1, .running, false, false⟩] })
  else (Reply.none, g)

/-- The reply and next state of `reveal k`. -/
def revealFin (e : Env cg S) (g : GState (sdhProtocol cg S)) (k : ℕ) :
    Reply (sdhProtocol cg S) × GState (sdhProtocol cg S) :=
  match g.sessions[k]? with
  | some s =>
    match s.status with
    | .accepted _ =>
      (Reply.key (some (e.ky k s)),
        { g with sessions := g.sessions.set k ({ s with revealed := true }) })
    | _ => (Reply.key none, g)
  | none => (Reply.key none, g)

/-- The reply and next state of `corrupt p`. -/
def corruptFin (e : Env cg S) (g : GState (sdhProtocol cg S)) (p : Pty) :
    Reply (sdhProtocol cg S) × GState (sdhProtocol cg S) :=
  (Reply.lt (e.sk p), { g with corrupted := Function.update g.corrupted p true })

/-- The reply and next state of `test k`. -/
def testFin (e : Env cg S) (g : GState (sdhProtocol cg S)) (k : ℕ) :
    Reply (sdhProtocol cg S) × GState (sdhProtocol cg S) :=
  match g.tested, g.sessions[k]? with
  | none, some s =>
    match s.status with
    | .accepted _ =>
      (Reply.key (some (if e.b then e.ky k s else e.tk)), { g with tested := some k })
    | _ => (Reply.key none, g)
  | _, _ => (Reply.key none, g)

/-- The challenger in environment `e` with signing `sgn`. -/
noncomputable def sdhOracle (e : Env cg S) (sgn : Pty → SigMsg Pty cg.G → PMF Sig)
    (g : GState (sdhProtocol cg S)) : Query (sdhProtocol cg S) →
      PMF (Reply (sdhProtocol cg S) × GState (sdhProtocol cg S))
  | .newSession o p r => PMF.pure (newFin e g o p r)
  | .send k m =>
    match sendReq e g k m with
    | none => PMF.pure (sendFin e g k m none)
    | some (p, μ) => (sgn p μ).map fun σ => sendFin e g k m (some σ)
  | .reveal k => PMF.pure (revealFin e g k)
  | .corrupt p => PMF.pure (corruptFin e g p)
  | .test k => PMF.pure (testFin e g k)

variable (cg S) [Fintype Pty]

/-- The environment of the AKE game with `ns` slots, bit `b`, long-term coins `kr`,
session coins `rs` and random test key `K`. -/
noncomputable def gameEnv (ns : ℕ) (b : Bool) (kr : Pty → S.KR) (rs : Fin ns → cg.S)
    (K : cg.G) : Env cg S where
  ns := ns
  b := b
  pk := pkOf (P := sdhProtocol cg S) kr
  sk := skOf (P := sdhProtocol cg S) kr
  sh k := cg.exp (rsAt (P := sdhProtocol cg S) rs k)
  ky k s := sessionKey (P := sdhProtocol cg S) kr rs k s
  tk := K

/-- Honest signing with the long-term keys from coins `kr`. -/
noncomputable def honestSign (kr : Pty → S.KR) : Pty → SigMsg Pty cg.G → PMF Sig :=
  fun p μ => S.sign (skOf (P := sdhProtocol cg S) kr p) μ

omit [Fintype Pty] in
/-- The challenger of the AKE game for signed Diffie–Hellman is `sdhOracle` in the
game environment with honest signing. -/
theorem oracle_eq_sdhOracle (ns : ℕ) (b : Bool) (kr : Pty → S.KR) (rs : Fin ns → cg.S)
    (K : cg.G) (g : GState (sdhProtocol cg S)) (d : Query (sdhProtocol cg S)) :
    oracle ns b kr rs K g d = sdhOracle (gameEnv cg S ns b kr rs K) (honestSign cg S kr) g d := by
  cases d with
  | newSession o p r =>
    simp only [oracle, oNew, sdhOracle, newFin, gameEnv]
    by_cases h : g.sessions.length < ns
    · rw [ite_eq_left h]
      erw [PMF.pure_map]
      exact congrArg PMF.pure (ite_eq_left h).symm
    · rw [ite_eq_right h]
      exact congrArg PMF.pure (ite_eq_right h).symm
  | send k m =>
    simp only [oracle, oSend, sdhOracle, sendReq, sendFin, gameEnv]
    cases hk : g.sessions[k]? with
    | none => rfl
    | some s =>
      simp only
      cases hr : s.status.isRunning with
      | false => simp
      | true =>
        simp only [ite_true]
        cases hq : stepReq cg S (pkOf (P := sdhProtocol cg S) kr s.peer)
            (cg.exp (rsAt (P := sdhProtocol cg S) rs k)) s.role s.owner s.peer s.st m with
        | none =>
          simp only [handle]
          erw [PMF.pure_map]
          rfl
        | some μ =>
          simp only [handle]
          erw [PMF.map_comp]
          rfl
  | reveal k =>
    simp only [oracle, oReveal, sdhOracle, revealFin, gameEnv]
    cases g.sessions[k]? with
    | none => rfl
    | some s =>
      obtain ⟨o, p, r, st, status, rv, pc⟩ := s
      cases status <;> rfl
  | corrupt p => rfl
  | test k =>
    simp only [oracle, oTest, sdhOracle, testFin, gameEnv]
    cases g.tested <;> cases g.sessions[k]? <;> try rfl
    rename_i s
    obtain ⟨o, p, r, st, status, rv, pc⟩ := s
    cases status <;> rfl

end CatCrypt.Crypto.AKE.SignedDH
