/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Session.ProjectionConsistency
public import CatCryptCore.Crypto.Choreography.Session.Broadcast
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.FinCases

/-!
# A mixed protocol suite as synchronous session models

This file internalises the message flow of seven further protocols as
**synchronous session-type models** on the matched / broadcast fragments of
`Session/ProjectionConsistency.lean` and `Session/Broadcast.lean`, and proves
each one realisable / deadlock-free. The protocols and the atomic choreographies
they abstract are:

* **OPRF** (`OPRFChorAtomic.lean`) — 2-party (client ↔ server): client→server
  blinded element, then server→client evaluation. Two matched exchanges.
* **Privacy Pass** (`PrivacyPassChorAtomic.lean`) — 2-party (client ↔ issuer):
  client→issuer blinded token, then issuer→client evaluation. Two matched
  exchanges.
* **Coin Toss** (`CoinTossAtomic.lean`) — 2-party (Alice ↔ Bob): each party
  broadcasts a sample to the single peer. Two matched exchanges.
* **Shamir Secret Sharing** (`SecretSharingAtomic.lean`) — dealer (party `0`)
  broadcasts the share vector to the recipient parties. A broadcast block.
* **Verifiable Credentials** (`VCChorAtomic.lean`) — holder (party `0`)
  broadcasts the presentation transcript to the verifier and issuer. A
  three-party broadcast block.
* **WhatsApp Backup** (`WBPChorAtomic.lean`) — client (party `0`) broadcasts the
  encrypted backup (uploaded to cloud, observable by all) to the HSM party. A
  broadcast block.
* **SVR3** (`SVR3ChorAtomic.lean`) — client (party `0`) broadcasts the stored
  ciphertext to the `n` storage servers. A broadcast block.

For each protocol we give a session-model choreography in the fitting fragment,
prove it `Linear` (directly or via `linear_bcast`), and derive realisability
(`projFamily_linear_reaches` / `projFamily_bcast_reaches`): the projected family
reaches an `AllDone` assignment via synchronous `GStep`s.

## Scope

These are **synchronous** session-type models of each protocol's *message flow*.
The local computation each `*ChorAtomic` interleaves between communications
(sampling blinds, running OPRF evaluations, deriving keys, ZK proving,
OPAQUE-and-encrypt, share sampling) is transparent to the session view, so it is
omitted here over the trivial message type `Unit`: only the number and direction
of the wire exchanges are modelled. Broadcast phases are modelled via `bcast`
(iterated matched `sendRecv`); relating the atomic `broadcast` operation to
`bcast` at the projection level is the same open bridge documented in
`FeldmanVSS.lean`, not assumed here. Relating a model to the exact `*ChorAtomic`
— which uses the atomic `localOp`/`send`/`receive`/`broadcast` operations and may
decouple a `send` from its matching `receive` — is a synchronous abstraction, not
a claim of definitional equality.

## References

* Honda, Yoshida, Carbone. *Multiparty Asynchronous Session Types.* POPL 2008.
* Cruz-Filipe, Montesi. *A Core Model for Choreographic Programming.* TCS 2020.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Session.Examples

open CatCrypt.Crypto.Choreography.Atomic
open CatCrypt.Crypto.Choreography.Session
open CatCrypt.Crypto.Choreography.ContainerChor (Container)

/-! ## Trivial session configurations

Since the session view abstracts away message content and local computation, we
model every protocol over configurations with a trivial (`Unit`) wire-message
type and a trivial per-party local signature (`trivialLocalSig`, from
`Session/Projection.lean`). -/

/-! ## Two-party matched protocols: OPRF, Privacy Pass, Coin Toss -/

/-- The trivial two-party session configuration: two parties, trivial messages,
trivial locals. Used by every two-party matched model below. -/
abbrev twoPartyCfg : ChoreoConfig' where
  numParties := 2
  Msg := Unit
  LocalSig := fun _ => trivialLocalSig

/-- Party `0` of the two-party configuration (the initiating party: client in
OPRF / Privacy Pass, Alice in Coin Toss). -/
abbrev p0 : Party' twoPartyCfg := 0

/-- Party `1` of the two-party configuration (the responding party: server /
issuer, or Bob). -/
abbrev p1 : Party' twoPartyCfg := 1

/-! ### OPRF

Flow (`OPRFChorAtomic.lean`): the client (party `0`) sends the blinded element to
the server (party `1`); the server then sends the evaluated element back. Two
matched exchanges. -/

/-- Session model of OPRF: client→server blinded element, then server→client
evaluation. -/
def oprfSession : ChoreoProg twoPartyCfg Unit :=
  sendRecv p0 p1 () (sendRecv p1 p0 () (.ret ()))

/-- The OPRF session is `Linear`. -/
theorem oprf_session_linear : Linear oprfSession :=
  .step p0 p1 (by decide) () _
    (.step p1 p0 (by decide) () _ (.ret ()))

/-- **Deadlock-free OPRF.** The projected family of the OPRF session reaches an
`AllDone` assignment via synchronous `GStep`s. -/
theorem oprf_session_reaches (D : Defaults twoPartyCfg) :
    ∃ Γf, GStepStar (fun p => projProto D p oprfSession) Γf ∧ AllDone Γf :=
  projFamily_linear_reaches D oprfSession oprf_session_linear

/-! ### Privacy Pass

Flow (`PrivacyPassChorAtomic.lean`): the client (party `0`) sends the blinded
token to the issuer (party `1`); the issuer then sends the evaluated token back.
Two matched exchanges. -/

/-- Session model of Privacy Pass: client→issuer blinded token, then
issuer→client evaluation. -/
def privacyPassSession : ChoreoProg twoPartyCfg Unit :=
  sendRecv p0 p1 () (sendRecv p1 p0 () (.ret ()))

/-- The Privacy Pass session is `Linear`. -/
theorem privacyPass_session_linear : Linear privacyPassSession :=
  .step p0 p1 (by decide) () _
    (.step p1 p0 (by decide) () _ (.ret ()))

/-- **Deadlock-free Privacy Pass.** The projected family of the Privacy Pass
session reaches an `AllDone` assignment via synchronous `GStep`s. -/
theorem privacyPass_session_reaches (D : Defaults twoPartyCfg) :
    ∃ Γf, GStepStar (fun p => projProto D p privacyPassSession) Γf ∧ AllDone Γf :=
  projFamily_linear_reaches D privacyPassSession privacyPass_session_linear

/-! ### Coin Toss

Flow (`CoinTossAtomic.lean`): Alice (party `0`) broadcasts her sample and Bob
(party `1`) broadcasts his. With only two parties each broadcast is a directed
flight to the single peer, so the flow is two matched exchanges: Alice→Bob then
Bob→Alice. -/

/-- Session model of Coin Toss: Alice→Bob sample, then Bob→Alice sample. -/
def coinTossSession : ChoreoProg twoPartyCfg Unit :=
  sendRecv p0 p1 () (sendRecv p1 p0 () (.ret ()))

/-- The Coin Toss session is `Linear`. -/
theorem coinToss_session_linear : Linear coinTossSession :=
  .step p0 p1 (by decide) () _
    (.step p1 p0 (by decide) () _ (.ret ()))

/-- **Deadlock-free Coin Toss.** The projected family of the Coin Toss session
reaches an `AllDone` assignment via synchronous `GStep`s. -/
theorem coinToss_session_reaches (D : Defaults twoPartyCfg) :
    ∃ Γf, GStepStar (fun p => projProto D p coinTossSession) Γf ∧ AllDone Γf :=
  projFamily_linear_reaches D coinTossSession coinToss_session_linear

/-! ## Broadcast protocols: Secret Sharing, VC, WBP, SVR3

These protocols disseminate a payload from a single sender (party `0`) to every
other party via the atomic `broadcast` operation, modelled here as a synchronous
`bcast` block (iterated matched `sendRecv`). We give a reusable `n`-party
scaffold and instantiate it per protocol. -/

/-- An `n`-party session configuration with trivial messages and locals, used for
the broadcast models. -/
abbrev bcastCfg (n : ℕ) : ChoreoConfig' where
  numParties := n
  Msg := Unit
  LocalSig := fun _ => trivialLocalSig

/-- Every party of the `n`-party configuration except the sender `s`. -/
def allOthers (n : ℕ) (s : Party' (bcastCfg n)) : List (Party' (bcastCfg n)) :=
  (List.finRange n).filter (fun p => p ≠ s)

/-- The sender is distinct from every one of `allOthers n s`: those are exactly
the parties filtered to exclude the sender. -/
theorem sender_notin_allOthers (n : ℕ) (s : Party' (bcastCfg n)) :
    ∀ r ∈ allOthers n s, s ≠ r := by
  intro r hr
  rw [allOthers, List.mem_filter] at hr
  exact Ne.symm (by simpa using hr.2)

/-- A synchronous broadcast session on the `n`-party configuration: the sender
`s` broadcasts to every other party, then returns. -/
def bcastSession (n : ℕ) (s : Party' (bcastCfg n)) : ChoreoProg (bcastCfg n) Unit :=
  bcast s (allOthers n s) () (.ret ())

/-- Any `bcastSession` is `Linear`. -/
theorem bcastSession_linear (n : ℕ) (s : Party' (bcastCfg n)) :
    Linear (bcastSession n s) :=
  linear_bcast _ _ _ _ (Linear.ret ()) (sender_notin_allOthers n s)

/-- **Deadlock-free broadcast.** The projected family of any `bcastSession`
reaches an `AllDone` assignment via synchronous `GStep`s. -/
theorem bcastSession_reaches (n : ℕ) (s : Party' (bcastCfg n))
    (D : Defaults (bcastCfg n)) :
    ∃ Γf, GStepStar (fun p => projProto D p (bcastSession n s)) Γf ∧ AllDone Γf :=
  projFamily_bcast_reaches D _ _ _ (.ret ()) (Linear.ret ()) (sender_notin_allOthers n s)

/-! ### Shamir Secret Sharing

Flow (`SecretSharingAtomic.lean`): the dealer (party `0`) samples the share
vector and broadcasts it to the recipient parties. Modelled over `n` parties
(dealer + recipients) for any `0 < n`. -/

/-- The dealer of the `n`-party secret-sharing configuration: party `0`. -/
def ssDealer (n : ℕ) (hn : 0 < n) : Party' (bcastCfg n) := ⟨0, hn⟩

/-- Session model of Shamir Secret Sharing: the dealer broadcasts the share
vector to every recipient. -/
def secretSharingSession (n : ℕ) (hn : 0 < n) : ChoreoProg (bcastCfg n) Unit :=
  bcastSession n (ssDealer n hn)

/-- The secret-sharing session is `Linear`. -/
theorem secretSharing_session_linear (n : ℕ) (hn : 0 < n) :
    Linear (secretSharingSession n hn) :=
  bcastSession_linear n (ssDealer n hn)

/-- **Deadlock-free Secret Sharing.** The projected family of the secret-sharing
dissemination reaches an `AllDone` assignment via synchronous `GStep`s. -/
theorem secretSharing_session_reaches (n : ℕ) (hn : 0 < n)
    (D : Defaults (bcastCfg n)) :
    ∃ Γf, GStepStar (fun p => projProto D p (secretSharingSession n hn)) Γf ∧
      AllDone Γf :=
  bcastSession_reaches n (ssDealer n hn) D

/-! ### Verifiable Credentials

Flow (`VCChorAtomic.lean`): the holder (party `0`) broadcasts the presentation
transcript to the verifier (party `1`) and issuer (party `2`). Three parties. -/

/-- The holder of the three-party VC configuration: party `0`. -/
def vcHolder : Party' (bcastCfg 3) := ⟨0, by decide⟩

/-- Session model of VC presentation: the holder broadcasts the transcript to the
verifier and issuer. -/
def vcSession : ChoreoProg (bcastCfg 3) Unit :=
  bcastSession 3 vcHolder

/-- The VC session is `Linear`. -/
theorem vc_session_linear : Linear vcSession :=
  bcastSession_linear 3 vcHolder

/-- **Deadlock-free VC presentation.** The projected family of the VC broadcast
reaches an `AllDone` assignment via synchronous `GStep`s. -/
theorem vc_session_reaches (D : Defaults (bcastCfg 3)) :
    ∃ Γf, GStepStar (fun p => projProto D p vcSession) Γf ∧ AllDone Γf :=
  bcastSession_reaches 3 vcHolder D

/-! ### WhatsApp Backup

Flow (`WBPChorAtomic.lean`): the client (party `0`) broadcasts the encrypted
backup — uploaded to cloud storage, observable by any party — to the HSM (party
`1`). Two parties. -/

/-- The client of the two-party WBP configuration: party `0`. -/
def wbpClient : Party' (bcastCfg 2) := ⟨0, by decide⟩

/-- Session model of WBP: the client broadcasts the encrypted backup to the HSM
(and any observer). -/
def wbpSession : ChoreoProg (bcastCfg 2) Unit :=
  bcastSession 2 wbpClient

/-- The WBP session is `Linear`. -/
theorem wbp_session_linear : Linear wbpSession :=
  bcastSession_linear 2 wbpClient

/-- **Deadlock-free WBP.** The projected family of the WBP broadcast reaches an
`AllDone` assignment via synchronous `GStep`s. -/
theorem wbp_session_reaches (D : Defaults (bcastCfg 2)) :
    ∃ Γf, GStepStar (fun p => projProto D p wbpSession) Γf ∧ AllDone Γf :=
  bcastSession_reaches 2 wbpClient D

/-! ### SVR3

Flow (`SVR3ChorAtomic.lean`): the client (party `0`) encrypts the backup under
the derived auth key and broadcasts the stored ciphertext to the `n` storage
servers. Modelled over `n` parties (client + servers) for any `0 < n`. -/

/-- The client of the `n`-party SVR3 configuration: party `0`. -/
def svr3Client (n : ℕ) (hn : 0 < n) : Party' (bcastCfg n) := ⟨0, hn⟩

/-- Session model of SVR3: the client broadcasts the stored ciphertext to every
storage server. -/
def svr3Session (n : ℕ) (hn : 0 < n) : ChoreoProg (bcastCfg n) Unit :=
  bcastSession n (svr3Client n hn)

/-- The SVR3 session is `Linear`. -/
theorem svr3_session_linear (n : ℕ) (hn : 0 < n) :
    Linear (svr3Session n hn) :=
  bcastSession_linear n (svr3Client n hn)

/-- **Deadlock-free SVR3.** The projected family of the SVR3 storage broadcast
reaches an `AllDone` assignment via synchronous `GStep`s. -/
theorem svr3_session_reaches (n : ℕ) (hn : 0 < n)
    (D : Defaults (bcastCfg n)) :
    ∃ Γf, GStepStar (fun p => projProto D p (svr3Session n hn)) Γf ∧ AllDone Γf :=
  bcastSession_reaches n (svr3Client n hn) D

end CatCrypt.Crypto.Choreography.Session.Examples
