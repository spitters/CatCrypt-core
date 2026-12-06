/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.TLSSquare

/-!
# PKINIT: the Kerberos AS exchange with public-key initial authentication, DH mode

**Protocol.** Kerberos public-key initial authentication (RFC 4556) in Diffie–Hellman mode, with
the reply key derived either by `octetstring2key` (RFC 4556 §3.2.3.1) or by the one-step KDF of
RFC 8636 §6, between clients and KDCs, as a multi-session system in the form of the real and the
filtered systems of `CatCryptCore.Crypto.AKE.TLSSquare`:

* AS-REQ (RFC 4556 §3.2.1, §3.2.2): the client session draws its DH secret `x` and the nonces
  `n1` (KDC-REQ-BODY) and `n2` (PKAuthenticator), and signs the AuthPack
  `(ctime, n2, paChecksum = cksum KDC-REQ-BODY, clientPublicValue = g^x)` under its client key;
  `supportedKDFs` (RFC 8636 §4) is part of the AuthPack encoding. The KDC-REQ-BODY of the
  client session in the session `sid` carries `sid` in its `addresses` field (HostAddresses,
  RFC 4120 §5.4.1, §5.2.5), which the client chooses.
* The KDC session checks the clock skew and its replay cache on `(cname, ctime)`, verifies the
  signature under the registered client key of its peer at the paChecksum of the request body
  it recomputes with its own session identifier, so that it accepts only a request body that
  carries its session identifier, draws `y`,
  signs `KDCDHKeyInfo = (g^y, n2)` (RFC 4556 §3.2.3.1) under its KDC key, derives the reply key
  at `Z = X^y` and, under RFC 8636, at `OtherInfo = (cname, KDC, DER(AS-REQ),
  DER(PA-PK-AS-REP))` (RFC 8636 §6), draws the ticket session key AK and seals the
  EncASRepPart `(AK, n1, sname)` under the reply key (RFC 4120 §5.4.2, key usage 3).
* The client session verifies the KDC signature under the registered KDC key of its peer,
  derives the reply key at its own AS-REQ and the received PA-PK-AS-REP, opens the EncASRepPart
  and accepts when it carries its `n1` and its peer as sname.

The session key of the key-exchange functionality is the ticket session key AK, the key that
Kerberos uses after the AS exchange; the reply key only seals EncASRepPart, whose ciphertext the
adversary sees, so it is never output. The TGT is not modelled: the client does not read it.

**Algorithms.** `PkinitAlg S W N Tm M VK SK Sig Sec Ct` is the record of the algorithms: the key
share `pub` and the shared value `dh` over secrets `S` and shares `W`, the client and the KDC
signature schemes on byte strings `M`, the encodings of KDC-REQ-BODY, AuthPack, AS-REQ,
KDCDHKeyInfo, PA-PK-AS-REP and OtherInfo, the checksum of the request body, the clock-skew
predicate, the KDF mode `KdfMode` and the encryption of EncASRepPart. `pkinitDHAlg` is the
instance over a group `G`.

**Real and filtered protocol.** `pkinitRealOfK κ A` with the key derivation `κ` (and
`pkinitRealOf A` at the lazily sampled key derivation `lazyKDF`); the filtered protocol
`pkinitFiltOfK κ A` differs in two rules: a KDC accepts an AuthPack only when its peer is corrupt
or signed it, and a client accepts a KDCDHKeyInfo only when its peer is corrupt or signed it.

## Main definitions

* `KdfMode`, `KInp`, `kdfIn`: the two KDF modes and the inputs of the key derivation.
* `PkinitAlg`, `pkinitDHAlg`, `ReqInj`: the algorithms, the DH instance, and the injectivity of
  the OtherInfo and AS-REQ encodings.
* `PEv`, `POut`, `PRStT`: the adversary port and the state.
* `pkinitRealGameK`, `pkinitFiltGameK`, `pkinitRealOfK`, `pkinitFiltOfK`, `pkinitRealOf`,
  `pkinitFiltOf`: the real and the filtered protocol as oracle games and as systems.
* `pkinitHonestRun`: a run of one client session and one KDC session with the adversary
  forwarding every message.
* `modC`, `modK`: the state with the client or the KDC key pair of a party replaced.
* `TrigC`, `SignC`, `TrigK`, `SignK`: the events at which a step reads the client or the KDC
  key pair (or signing key) of a party.
* `BadC`, `BadK`, `RealBad`: the transitions at which the real and the filtered protocol differ,
  an accepted AuthPack or KDCDHKeyInfo that its uncorrupted signer did not sign.
* `Grows`: the extension order of states; `filtO`: the step of the filtered protocol.

## Main results

* `pkinit_correct`: in a run without adversary the client session and the KDC session complete
  with the same session key, the AK that the KDC issued and the client decrypted.
* `filtO_support`: a step of the filtered protocol extends the state, but for a new session.
* `filtO_modC`, `filtO_modK`: the step commutes with a change of a key pair it does not read.
* `filtO_triggerC`, `filtO_triggerK`: a key pair drawn at its first use.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.PKINIT

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open CatCrypt.Crypto.AKE.X3DHSquare (KDFOp lazyKDF)
open CatCrypt.Crypto.PAKE.CPaceSquare (roAt)
open PubView (eqView)

/-! ## The algorithms -/

/-- The reply-key derivation of DH mode: `octetstring2key` of RFC 4556 §3.2.3.1, keyed by the
DH value alone, or the one-step KDF of RFC 8636 §6, keyed by the DH value and OtherInfo. -/
inductive KdfMode where
  /-- `octetstring2key(Z ‖ n_c ‖ n_k)` with empty `n_c`, `n_k` (RFC 4556 §3.2.3.1). -/
  | octet2key
  /-- The SP 800-56A one-step KDF with OtherInfo (RFC 8636 §6). -/
  | rfc8636
  deriving DecidableEq

/-- An input of the key derivation: the DH value and, under RFC 8636, the OtherInfo bytes. -/
structure KInp (W M : Type) where
  /-- The DH value `Z`. -/
  z : W
  /-- The OtherInfo bytes, `none` under `octetstring2key`. -/
  oi : Option M
  deriving DecidableEq

/-- The algorithms of PKINIT in DH mode: DH secrets `S`, shares `W`, nonces `N`, client times
`Tm`, byte strings `M`, the client and KDC signature schemes on byte strings, reply keys and
ticket session keys `Sec`, ciphertexts `Ct`. -/
structure PkinitAlg (S W N Tm M VK SK Sig Sec Ct : Type) where
  /-- The key share `g^x` of a secret. -/
  pub : S → W
  /-- The DH value `X^y` of a secret `y` and a share `X`. -/
  dh : S → W → W
  /-- The client signature scheme (the SignedData of PA-PK-AS-REQ). -/
  sigC : PSigScheme M VK SK Sig
  /-- The KDC signature scheme (the SignedData `dhSignedData` of PA-PK-AS-REP). -/
  sigK : PSigScheme M VK SK Sig
  /-- KDC-REQ-BODY (RFC 4120 §5.4.1) of the session `sid`, the client `cname` and the KDC
  `sname` with nonce `n1`: `sid` is carried in the `addresses` field, a HostAddresses value the
  client chooses (RFC 4120 §5.2.5), so that `paChecksum`, the client signature and, under
  RFC 8636, OtherInfo through DER(AS-REQ) cover it; `n1` stays uniform. -/
  body : SessionId → PartyId → PartyId → N → M
  /-- The checksum `paChecksum` of a request body (SHA-1 in RFC 4556). -/
  cksum : M → M
  /-- AuthPack: `ctime`, the nonce `n2`, `paChecksum` and `clientPublicValue`. -/
  authPack : Tm → N → M → W → M
  /-- DER(AS-REQ): the request body, the AuthPack and the client signature. -/
  asReq : M → M → Sig → M
  /-- KDCDHKeyInfo: `subjectPublicKey = g^y` and the nonce `n2`. -/
  dhKeyInfo : W → N → M
  /-- DER(PA-PK-AS-REP): KDCDHKeyInfo and the KDC signature. -/
  asRep : M → Sig → M
  /-- OtherInfo of RFC 8636 §6: `cname`, the KDC, DER(AS-REQ) and DER(PA-PK-AS-REP). -/
  otherInfo : PartyId → PartyId → M → M → M
  /-- The KDC's clock-skew check on `ctime`. -/
  skew : Tm → Bool
  /-- The KDF mode. -/
  mode : KdfMode
  /-- The random confounders of the encryption (RFC 3961 §5.3). -/
  Conf : Type
  [finConf : Fintype Conf]
  [neConf : Nonempty Conf]
  /-- The encryption of EncASRepPart `(AK, n1, sname)` under the reply key with a confounder:
  a deterministic function of the key, the confounder and the plaintext. -/
  encPart : Sec → Conf → Sec × N × PartyId → Ct
  /-- The decryption of EncASRepPart. -/
  decPart : Sec → Ct → Option (Sec × N × PartyId)

attribute [instance] PkinitAlg.finConf PkinitAlg.neConf

/-- The encryption of EncASRepPart at a uniform confounder. -/
noncomputable def PkinitAlg.encDist {S W N Tm M VK SK Sig Sec Ct : Type}
    (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct) (k : Sec) (p : Sec × N × PartyId) : PMF Ct :=
  (PMF.uniformFintype A.Conf).map fun cf => A.encPart k cf p

/-- A ciphertext of `encDist` decrypts to its plaintext when the encryption is correct. -/
theorem PkinitAlg.decPart_of_mem_encDist {S W N Tm M VK SK Sig Sec Ct : Type}
    (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)
    (henc : ∀ k cf p, A.decPart k (A.encPart k cf p) = some p) {k : Sec}
    {p : Sec × N × PartyId} {ct : Ct} (h : ct ∈ (A.encDist k p).support) :
    A.decPart k ct = some p := by
  rw [PkinitAlg.encDist, PMF.support_map] at h
  obtain ⟨cf, -, rfl⟩ := h
  exact henc k cf p

/-- **PKINIT over the group `G`**: the key share `g^x` and the DH value `X^y`. -/
abbrev pkinitDHAlg {S W N Tm M VK SK Sig Sec Ct : Type} [Field S] (G : DHGroup S W)
    (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct) : PkinitAlg S W N Tm M VK SK Sig Sec Ct :=
  { A with pub := G.pub, dh := fun y X => G.exp X y }

section Alg

variable {S W N Tm M VK SK Sig Sec Ct : Type} (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

/-- The input of the key derivation for the client `c`, the KDC `k`, the AS-REQ bytes `rq`, the
PA-PK-AS-REP bytes `rp` and the DH value `Z`: OtherInfo enters only under RFC 8636. -/
def kdfIn (c k : PartyId) (rq rp : M) (Z : W) : KInp W M :=
  match A.mode with
  | .octet2key => ⟨Z, none⟩
  | .rfc8636 => ⟨Z, some (A.otherInfo c k rq rp)⟩

/-- **Injectivity of the request encodings**: OtherInfo determines the client name and the
AS-REQ bytes, the AS-REQ bytes determine the request body, the AuthPack and the client
signature, and the request body determines the session identifier. -/
structure ReqInj : Prop where
  /-- OtherInfo is injective in `cname` and DER(AS-REQ). -/
  otherInfo_inj : ∀ c c' k k' rq rq' rp rp',
    A.otherInfo c k rq rp = A.otherInfo c' k' rq' rp' → c = c' ∧ rq = rq'
  /-- OtherInfo determines the KDC party. RFC 8636 §6 places the ticket-granting server
  principal of the AS-REQ in `partyVInfo`; the model identifies a KDC party with that
  principal. -/
  otherInfo_kdc : ∀ c c' k k' rq rq' rp rp',
    A.otherInfo c k rq rp = A.otherInfo c' k' rq' rp' → k = k'
  /-- DER(AS-REQ) is injective. -/
  asReq_inj : ∀ b b' a a' σ σ', A.asReq b a σ = A.asReq b' a' σ' → b = b' ∧ a = a' ∧ σ = σ'
  /-- KDC-REQ-BODY determines the session identifier in its `addresses` field. -/
  body_sid : ∀ sid sid' c c' k k' n n', A.body sid c k n = A.body sid' c' k' n' → sid = sid'

end Alg

/-! ## The adversary port -/

/-- The events of the adversary port of the real protocol. -/
inductive PEv (W N Tm M Sig Ct : Type) where
  /-- No action. -/
  | idle
  /-- Read the next notice of a new session. -/
  | poll
  /-- Read the client verification key of the party `pid` (its client certificate). -/
  | pubC (pid : PartyId)
  /-- Read the KDC verification key of the party `pid` (its KDC certificate). -/
  | pubK (pid : PartyId)
  /-- Corrupt the party `pid`: reveal its client and KDC signing keys. -/
  | corrupt (pid : PartyId)
  /-- Let the client session of `pid` in `sid` send its AS-REQ with `ctime = t`. -/
  | asReq (sid : SessionId) (pid : PartyId) (t : Tm)
  /-- Deliver an AS-REQ (`ctime`, `n1`, `n2`, `clientPublicValue`, client signature) to the KDC
  session of `pid` in `sid`. -/
  | kdcRecv (sid : SessionId) (pid : PartyId) (t : Tm) (n1 n2 : N) (X : W) (σ : Sig)
  /-- Deliver an AS-REP (`g^y`, KDC signature, EncASRepPart) to the client session of `pid` in
  `sid`. -/
  | cliRecv (sid : SessionId) (pid : PartyId) (Y : W) (σ : Sig) (ct : Ct)
  /-- Query the key derivation at `i`. -/
  | kdf (i : KInp W M)

/-- The outputs of the adversary port of the real protocol. -/
inductive POut (W N VK SK Sig Sec Ct : Type) where
  /-- Acknowledgement. -/
  | ack
  /-- The next notice, if any. -/
  | notice (o : Option Notice)
  /-- A verification key. -/
  | pub (vk : VK)
  /-- The client and the KDC signing keys of a corrupted party. -/
  | secret (sk : SK × SK)
  /-- The AS-REQ fields (`n1`, `n2`, `g^x`, client signature), or `none` when the client
  session does not send. -/
  | req (o : Option (N × N × W × Sig))
  /-- The AS-REP fields (`g^y`, KDC signature, EncASRepPart), or `none` when the KDC refuses. -/
  | rep (o : Option (W × Sig × Ct))
  /-- Whether the client session accepted the AS-REP. -/
  | done (b : Bool)
  /-- An answer of the key derivation. -/
  | hash (k : Sec)

/-- The events of the real protocol: the honest port and the adversary port. -/
abbrev POEv (W N Tm M Sig Ct : Type) := HEv ⊕ PEv W N Tm M Sig Ct

/-- The outputs of the real protocol. -/
abbrev POOut (W N VK SK Sig Sec Ct : Type) := HOut Sec ⊕ POut W N VK SK Sig Sec Ct

/-- The view of the real interface: equal events, any two honest outputs, equal adversary
outputs. -/
abbrev pOuterView {W N Tm M VK SK Sig Sec Ct : Type} :
    PubView (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) := keHonView.sum eqView

/-! ## The real protocol -/

/-- The state of the real protocol with key-derivation state `T`: the session records, corrupt
parties and notices as in `F_AKE`, the client and the KDC signing key pairs of the parties, the
DH secret, nonces and AS-REQ bytes of each client session that sent, the AK of each session that
completed, the AuthPacks and KDCDHKeyInfos each party signed, the replay cache `(cname, ctime)`
of each KDC, and the state of the key derivation. -/
structure PRStT (S W N Tm M VK SK Sec T : Type) where
  /-- Session records, corrupt parties and notices. -/
  st : St Sec
  /-- The client signing key pair of a party, once drawn. -/
  ltC : PartyId → Option (VK × SK)
  /-- The KDC signing key pair of a party, once drawn. -/
  ltK : PartyId → Option (VK × SK)
  /-- The DH secret, `n1`, `n2` and the AS-REQ bytes of a client session that sent. -/
  cli : Inst → Option (S × N × N × M)
  /-- The AK of a session that completed. -/
  ak : Inst → Option Sec
  /-- The AuthPacks signed by a party. -/
  logC : PartyId → List M
  /-- The KDCDHKeyInfos signed by a party. -/
  logK : PartyId → List M
  /-- The replay cache of a KDC. -/
  cache : PartyId → List (PartyId × Tm)
  /-- The state of the key derivation. -/
  ro : T

/-- The state of the real protocol with the lazily sampled key derivation. -/
abbrev PRSt (S W N Tm M VK SK Sec : Type) :=
  PRStT S W N Tm M VK SK Sec (List (KInp W M × Sec))

section Real

variable {S W N Tm M VK SK Sig Sec Ct T : Type} [Fintype S] [Nonempty S] [Fintype N]
  [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec]

/-- The state with the AK `a` as the session key and the recorded AK at the session `x`, and the
key-derivation state `ro`. -/
def setKeyAK (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (a : Sec) (ro : T) :
    PRStT S W N Tm M VK SK Sec T :=
  { s with
    st := match s.st.recs x with
      | some r => setRec s.st x { r with key := some a }
      | none => s.st
    ak := Function.update s.ak x (some a)
    ro := ro }

/-- The state in which the party `p` signed the KDCDHKeyInfo `m`. -/
def signedK (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId) (m : M) :
    PRStT S W N Tm M VK SK Sec T :=
  { s with logK := Function.update s.logK p (m :: s.logK p) }

variable (κ : KDFOp T (KInp W M) Sec)

/-- A step of the honest port of the real protocol with the key derivation `κ`. -/
noncomputable def realHonK (s : PRStT S W N Tm M VK SK Sec T) :
    HEv → PMF (HOut Sec × PRStT S W N Tm M VK SK Sec T)
  | .newSession sid pid peer role =>
    if (s.st.recs (sid, pid)).isNone then
      (κ.start s.ro (sid, pid)).map fun t =>
        (.ok, { s with st := addSession s.st (sid, pid) peer role, ro := t })
    else PMF.pure (.ok, s)
  | .getKey sid pid => PMF.pure (.key (keyOf s.st (sid, pid)), s)

variable (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

/-- The client signing key pair of the party `pid`, drawn at its first use. -/
noncomputable def ltCAt (s : PRStT S W N Tm M VK SK Sec T) (pid : PartyId) :
    PMF ((VK × SK) × PRStT S W N Tm M VK SK Sec T) :=
  match s.ltC pid with
  | some l => PMF.pure (l, s)
  | none => A.sigC.keyDist.map fun l => (l, { s with ltC := Function.update s.ltC pid (some l) })

/-- The KDC signing key pair of the party `pid`, drawn at its first use. -/
noncomputable def ltKAt (s : PRStT S W N Tm M VK SK Sec T) (pid : PartyId) :
    PMF ((VK × SK) × PRStT S W N Tm M VK SK Sec T) :=
  match s.ltK pid with
  | some l => PMF.pure (l, s)
  | none => A.sigK.keyDist.map fun l => (l, { s with ltK := Function.update s.ltK pid (some l) })

/-- Whether `corrupt pid` is refused in the state `s`: a session of the notices has a key, has
`pid` as its party or its peer, and the session of its peer in the same protocol session has no
key. -/
def Pending (s : PRStT S W N Tm M VK SK Sec T) (pid : PartyId) : Bool :=
  s.st.notices.any fun n =>
    match s.st.recs (n.sid, n.pid) with
    | some r => r.key.isSome && (n.pid == pid || r.peer == pid) &&
        (keyOf s.st (n.sid, r.peer)).isNone
    | none => false

/-- `asReq` at the client session `x` with `ctime = t`: the client draws `x`, `n1`, `n2`, signs
its AuthPack, records its secret, nonces and AS-REQ bytes, and answers the AS-REQ fields. -/
noncomputable def asReqStep (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (t : Tm) :
    PMF (POut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec T) :=
  match s.st.recs x with
  | some r =>
    if r.role = .initiator ∧ r.key.isNone ∧ (s.cli x).isNone then
      (ltCAt A s x.2).bind fun l => (PMF.uniformFintype S).bind fun xs =>
        (PMF.uniformFintype N).bind fun n1 => (PMF.uniformFintype N).bind fun n2 =>
          (A.sigC.sign l.1.2 (A.authPack t n2 (A.cksum (A.body x.1 x.2 r.peer n1)) (A.pub xs))).map
            fun σ =>
              (.req (some (n1, n2, A.pub xs, σ)),
                { l.2 with
                  cli := Function.update l.2.cli x (some (xs, n1, n2,
                    A.asReq (A.body x.1 x.2 r.peer n1)
                      (A.authPack t n2 (A.cksum (A.body x.1 x.2 r.peer n1)) (A.pub xs)) σ))
                  logC := Function.update l.2.logC x.2
                    (A.authPack t n2 (A.cksum (A.body x.1 x.2 r.peer n1)) (A.pub xs) ::
                      l.2.logC x.2) })
    else PMF.pure (.req none, s)
  | none => PMF.pure (.req none, s)

/-- The check of `kdcRecv` at the KDC session `x` with peer record `r`: the clock skew, the
replay cache, the client signature under the registered client key of the peer at the
paChecksum of the request body recomputed with the session identifier `x.1` of the KDC session
and, when `filt`, that the peer is corrupt or signed the AuthPack. -/
noncomputable def kdcCheck (filt : Bool) (s : PRStT S W N Tm M VK SK Sec T) (x : Inst)
    (r : Rec Sec) (t : Tm) (n1 n2 : N) (X : W) (σ : Sig) :
    PMF (Bool × PRStT S W N Tm M VK SK Sec T) :=
  (ltCAt A s r.peer).map fun l =>
    (A.skew t && !decide ((r.peer, t) ∈ l.2.cache x.2) &&
      A.sigC.verify l.1.1 (A.authPack t n2 (A.cksum (A.body x.1 r.peer x.2 n1)) X) σ &&
      (!filt || l.2.st.corrupt r.peer ||
        decide (A.authPack t n2 (A.cksum (A.body x.1 r.peer x.2 n1)) X ∈ l.2.logC r.peer)), l.2)

/-- The answer of an accepting KDC session `x` with peer record `r`: the KDC records the
request in its replay cache, draws `y`, signs KDCDHKeyInfo, derives the reply key, draws AK,
seals EncASRepPart and completes. -/
noncomputable def kdcAnswer (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (r : Rec Sec) (t : Tm)
    (n1 n2 : N) (X : W) (σ : Sig) :
    PMF (POut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec T) :=
  (ltKAt A { s with cache := Function.update s.cache x.2 ((r.peer, t) :: s.cache x.2) } x.2).bind
    fun l => (PMF.uniformFintype S).bind fun y =>
      (A.sigK.sign l.1.2 (A.dhKeyInfo (A.pub y) n2)).bind fun σk =>
        (κ.derive l.2.ro x (kdfIn A r.peer x.2
          (A.asReq (A.body x.1 r.peer x.2 n1)
            (A.authPack t n2 (A.cksum (A.body x.1 r.peer x.2 n1)) X) σ)
          (A.asRep (A.dhKeyInfo (A.pub y) n2) σk) (A.dh y X))).bind fun rk =>
          (PMF.uniformFintype Sec).bind fun a =>
            (A.encDist rk.1 (a, n1, x.2)).map fun ct =>
              (.rep (some (A.pub y, σk, ct)),
                setKeyAK (signedK l.2 x.2 (A.dhKeyInfo (A.pub y) n2)) x a rk.2)

/-- `kdcRecv` at the KDC session `x`: the check of `kdcCheck`, the KDC signing key pair of `x`
(drawn at its first use, whatever the outcome of the check), then the answer of `kdcAnswer`. -/
noncomputable def kdcRecvK (filt : Bool) (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (t : Tm)
    (n1 n2 : N) (X : W) (σ : Sig) :
    PMF (POut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec T) :=
  match s.st.recs x with
  | some r =>
    if r.role = .responder ∧ r.key.isNone ∧ (s.ak x).isNone then
      (kdcCheck A filt s x r t n1 n2 X σ).bind fun c => (ltKAt A c.2 x.2).bind fun lk =>
        if c.1 then kdcAnswer κ A lk.2 x r t n1 n2 X σ else PMF.pure (.rep none, lk.2)
    else PMF.pure (.rep none, s)
  | none => PMF.pure (.rep none, s)

/-- `cliRecv` at the client session `x` on `g^y = Y`, the KDC signature `σ` and EncASRepPart
`ct`: the client verifies `σ` on KDCDHKeyInfo under the registered KDC key of its peer and, when
`filt`, that its peer is corrupt or signed it; it derives the reply key at its AS-REQ and the
PA-PK-AS-REP, opens `ct`, and completes when EncASRepPart carries its `n1` and its peer. -/
noncomputable def cliRecvK (filt : Bool) (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (Y : W)
    (σ : Sig) (ct : Ct) : PMF (POut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec T) :=
  match s.st.recs x, s.cli x with
  | some r, some (xs, n1, n2, rq) =>
    if r.role = .initiator ∧ r.key.isNone then
      (ltKAt A s r.peer).bind fun l =>
        if A.sigK.verify l.1.1 (A.dhKeyInfo Y n2) σ ∧
            (!filt || l.2.st.corrupt r.peer || decide (A.dhKeyInfo Y n2 ∈ l.2.logK r.peer)) then
          (κ.derive l.2.ro x (kdfIn A x.2 r.peer rq (A.asRep (A.dhKeyInfo Y n2) σ)
            (A.dh xs Y))).map fun rk =>
            match A.decPart rk.1 ct with
            | some (a, n1', sn) =>
              if n1' = n1 ∧ sn = r.peer then (.done true, setKeyAK l.2 x a rk.2)
              else (.done false, { l.2 with ro := rk.2 })
            | none => (.done false, { l.2 with ro := rk.2 })
        else PMF.pure (.done false, l.2)
    else PMF.pure (.done false, s)
  | _, _ => PMF.pure (.done false, s)

/-- `corrupt pid`: `ack` and no change when `Pending s pid`; otherwise the client and the KDC
signing keys of `pid` and the mark. -/
noncomputable def corruptK (s : PRStT S W N Tm M VK SK Sec T) (pid : PartyId) :
    PMF (POut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec T) :=
  if Pending s pid then PMF.pure (.ack, s) else
    (ltCAt A s pid).bind fun c => (ltKAt A c.2 pid).map fun k =>
      (.secret (c.1.2, k.1.2), { k.2 with st := corruptStep k.2.st pid })

/-- A step of the adversary port of the real protocol with the key derivation `κ`; `filt` is
the filter of `kdcCheck` and `cliRecvK`. -/
noncomputable def realAdvK (filt : Bool) (s : PRStT S W N Tm M VK SK Sec T) :
    PEv W N Tm M Sig Ct → PMF (POut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec T)
  | .idle => PMF.pure (.ack, s)
  | .poll => PMF.pure (.notice (pollStep s.st).2, { s with st := (pollStep s.st).1 })
  | .pubC pid => (ltCAt A s pid).map fun l => (.pub l.1.1, l.2)
  | .pubK pid => (ltKAt A s pid).map fun l => (.pub l.1.1, l.2)
  | .corrupt pid => corruptK A s pid
  | .asReq sid pid t => asReqStep A s (sid, pid) t
  | .kdcRecv sid pid t n1 n2 X σ => kdcRecvK κ A filt s (sid, pid) t n1 n2 X σ
  | .cliRecv sid pid Y σ ct => cliRecvK κ A filt s (sid, pid) Y σ ct
  | .kdf i => (κ.query s.ro i).map fun p => (.hash p.1, { s with ro := p.2 })

/-- The initial state of the real protocol with the key derivation `κ`. -/
def pInitK : PRStT S W N Tm M VK SK Sec T :=
  ⟨initSt, fun _ => none, fun _ => none, fun _ => none, fun _ => none, fun _ => [],
    fun _ => [], fun _ => [], κ.init⟩

/-- The protocol of the algorithms `A` with the key derivation `κ` and the filter `filt` as an
oracle game: a trivial key, and the oracle is the step of the protocol. -/
noncomputable def pkinitGameK (filt : Bool) :
    KeyedGame (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) where
  Key := Unit
  State := PRStT S W N Tm M VK SK Sec T
  keyDist := PMF.pure ()
  oracle _ s
    | .inl h => (realHonK κ s h).map fun p => (.inl p.1, p.2)
    | .inr a => (realAdvK κ A filt s a).map fun p => (.inr p.1, p.2)
  init := pInitK κ

/-- **The real game of PKINIT** with the algorithms `A` and the key derivation `κ`. -/
noncomputable def pkinitRealGameK :
    KeyedGame (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) :=
  pkinitGameK κ A false

/-- **The filtered game of PKINIT**: a KDC accepts only an AuthPack its uncorrupted peer
signed, and a client only a KDCDHKeyInfo its uncorrupted peer signed. -/
noncomputable def pkinitFiltGameK :
    KeyedGame (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) :=
  pkinitGameK κ A true

/-- **The real PKINIT protocol** with the key derivation `κ` as a system. -/
noncomputable def pkinitRealOfK :=
  (OProt.oracle (Q := POEv W N Tm M Sig Ct) (A := POOut W N VK SK Sig Sec Ct)).sys
    (pkinitRealGameK κ A)

/-- **The filtered PKINIT protocol** with the key derivation `κ` as a system. -/
noncomputable def pkinitFiltOfK :=
  (OProt.oracle (Q := POEv W N Tm M Sig Ct) (A := POOut W N VK SK Sig Sec Ct)).sys
    (pkinitFiltGameK κ A)

/-- **The real PKINIT protocol** with the key derivation a lazily sampled random function. -/
noncomputable def pkinitRealOf := pkinitRealOfK (lazyKDF (D := KInp W M) (K := Sec)) A

/-- **The filtered PKINIT protocol** with the key derivation a lazily sampled random
function. -/
noncomputable def pkinitFiltOf := pkinitFiltOfK (lazyKDF (D := KInp W M) (K := Sec)) A

end Real

/-! ## Correctness -/

section Correct

variable {S W N Tm M VK SK Sig Sec Ct : Type} [Fintype S] [Nonempty S] [Fintype N]
  [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec]

/-- A signature verifies under the key pair it was signed with. -/
def SigCorrect {M VK SK Sig : Type} (Sg : PSigScheme M VK SK Sig) : Prop :=
  ∀ l ∈ Sg.keyDist.support, ∀ m, ∀ σ ∈ (Sg.sign l.2 m).support, Sg.verify l.1 m σ = true

/-- An answer of the lazily sampled random function at `d` is recorded at `d`. -/
theorem roAt_lookup {D K : Type} [DecidableEq D] [Fintype K] [Nonempty K] (tb : List (D × K))
    (d : D) (p : K × List (D × K)) (hp : p ∈ (roAt tb d).support) : p.2.lookup d = some p.1 := by
  unfold roAt at hp
  split at hp
  · simp_all
  · simp only [PMF.support_map, PMF.support_uniformFintype] at hp
    obtain ⟨v, -, rfl⟩ := hp
    simp

variable (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

omit [Fintype N] [Nonempty N] [DecidableEq N] in
/-- An accepting KDC session without a KDC key: the outputs of `kdcRecv` in the real
protocol. -/
theorem kdcRecvK_support (s : PRSt S W N Tm M VK SK Sec) (x : Inst) (r : Rec Sec) (t : Tm)
    (n1 n2 : N) (X : W) (σ : Sig) (vkc : VK) (skc : SK) (hr : s.st.recs x = some r)
    (hrole : r.role = .responder) (hkey : r.key = none) (hak : s.ak x = none)
    (hlt : s.ltC r.peer = some (vkc, skc)) (hltK : s.ltK x.2 = none)
    (hcache : (r.peer, t) ∉ s.cache x.2) (ht : A.skew t = true)
    (hv : A.sigC.verify vkc (A.authPack t n2 (A.cksum (A.body x.1 r.peer x.2 n1)) X) σ = true)
    (p : POut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec)
    (hp : p ∈ (kdcRecvK lazyKDF A false s x t n1 n2 X σ).support) :
    ∃ l ∈ A.sigK.keyDist.support, ∃ y : S,
      ∃ σk ∈ (A.sigK.sign l.2 (A.dhKeyInfo (A.pub y) n2)).support,
      ∃ rk ∈ (roAt s.ro (kdfIn A r.peer x.2
          (A.asReq (A.body x.1 r.peer x.2 n1)
            (A.authPack t n2 (A.cksum (A.body x.1 r.peer x.2 n1)) X) σ)
          (A.asRep (A.dhKeyInfo (A.pub y) n2) σk) (A.dh y X))).support,
      ∃ a : Sec, ∃ ct ∈ (A.encDist rk.1 (a, n1, x.2)).support,
        p = (.rep (some (A.pub y, σk, ct)),
          setKeyAK (signedK { s with
            cache := Function.update s.cache x.2 ((r.peer, t) :: s.cache x.2)
            ltK := Function.update s.ltK x.2 (some l) } x.2 (A.dhKeyInfo (A.pub y) n2))
            x a rk.2) := by
  simp only [kdcRecvK, hr, hrole, hkey, Option.isNone_none, hak, and_self, ↓reduceIte, kdcCheck,
    ht, Bool.true_and, Bool.not_false, Bool.true_or, Bool.and_true, ltCAt, hlt, kdcAnswer, ltKAt,
    lazyKDF, PMF.bind_map, PMF.pure_bind, Function.comp_apply, hcache, decide_false, hv,
    Bool.and_self, hltK, PMF.support_bind, PMF.support_uniformFintype, Set.top_eq_univ,
    Set.mem_univ, PMF.support_map, Set.iUnion_true, Set.mem_iUnion, Set.mem_image, exists_prop,
    Prod.exists, Function.update_self] at hp
  obtain ⟨vk, sk, hl, y, σk, hσk, rk, tb, hrk, a, ct, hct, rfl⟩ := hp
  exact ⟨(vk, sk), hl, y, σk, hσk, (rk, tb), hrk, a, ct, hct, rfl⟩

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq Tm] in
/-- An accepting client session whose AK is recorded: the output of `cliRecv` in the
real protocol. -/
theorem cliRecvK_support (s : PRSt S W N Tm M VK SK Sec) (x : Inst) (r : Rec Sec) (Y : W)
    (σk : Sig) (ct : Ct) (xs : S) (n1 n2 : N) (rq : M) (vkk : VK) (skk : SK)
    (hr : s.st.recs x = some r) (hrole : r.role = .initiator) (hkey : r.key = none)
    (hcli : s.cli x = some (xs, n1, n2, rq)) (hlt : s.ltK r.peer = some (vkk, skk))
    (hv : A.sigK.verify vkk (A.dhKeyInfo Y n2) σk = true) (rk a : Sec)
    (hro : s.ro.lookup (kdfIn A x.2 r.peer rq (A.asRep (A.dhKeyInfo Y n2) σk) (A.dh xs Y)) =
      some rk)
    (hdec : A.decPart rk ct = some (a, n1, r.peer))
    (p : POut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec)
    (hp : p ∈ (cliRecvK lazyKDF A false s x Y σk ct).support) :
    p = (.done true, setKeyAK s x a s.ro) := by
  simpa [cliRecvK, ltKAt, hr, hrole, hkey, hcli, hlt, hv, lazyKDF, roAt, hro, hdec,
    -PMF.mem_support_iff] using hp

/-- The real oracle of PKINIT at the lazily sampled key derivation. -/
noncomputable abbrev realO (s : PRSt S W N Tm M VK SK Sec) (e : POEv W N Tm M Sig Ct) :
    PMF (POOut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec) :=
  (pkinitRealGameK (lazyKDF (D := KInp W M) (K := Sec)) A).oracle () s e

/-- **A run without adversary**: from the initial state, the client session `(sid, c)` with
peer `k` and the KDC session `(sid, k)` with peer `c` start, the client sends its AS-REQ with
`ctime = t`, and the adversary delivers the AS-REQ to the KDC and the AS-REP to the client
unchanged. -/
noncomputable def pkinitHonestRun (sid : SessionId) (c k : PartyId) (t : Tm) :
    PMF (PRSt S W N Tm M VK SK Sec) :=
  (realO A (pInitK lazyKDF) (.inl (.newSession sid c k .initiator))).bind fun p₁ =>
  (realO A p₁.2 (.inl (.newSession sid k c .responder))).bind fun p₂ =>
  (realO A p₂.2 (.inr (.asReq sid c t))).bind fun p₃ =>
  match p₃.1 with
  | .inr (.req (some (n1, n2, X, σ))) =>
    (realO A p₃.2 (.inr (.kdcRecv sid k t n1 n2 X σ))).bind fun p₄ =>
    match p₄.1 with
    | .inr (.rep (some (Y, σk, ct))) =>
      (realO A p₄.2 (.inr (.cliRecv sid c Y σk ct))).map Prod.snd
    | _ => PMF.pure p₄.2
  | _ => PMF.pure p₃.2

/-- **Correctness of PKINIT**: in a run without adversary, with correct signature schemes and
encryption, commuting DH and a `ctime` within the clock skew, the client session and the KDC
session complete with the same session key, the AK the KDC session issued, which the client
session decrypted. -/
theorem pkinit_correct (hC : SigCorrect A.sigC) (hK : SigCorrect A.sigK)
    (hdh : ∀ x y, A.dh y (A.pub x) = A.dh x (A.pub y))
    (henc : ∀ rk cf p, A.decPart rk (A.encPart rk cf p) = some p)
    (sid : SessionId) (c k : PartyId) (hck : c ≠ k) (t : Tm) (ht : A.skew t = true)
    (s : PRSt S W N Tm M VK SK Sec) (hs : s ∈ (pkinitHonestRun A sid c k t).support) :
    (keyOf s.st (sid, c)).isSome ∧ keyOf s.st (sid, c) = keyOf s.st (sid, k) ∧
      (s.ak (sid, c)).isSome ∧ s.ak (sid, c) = s.ak (sid, k) := by
  have hck' : (sid, c) ≠ (sid, k) := by grind
  simp only [pkinitHonestRun, realO, pkinitRealGameK, pkinitGameK, PMF.mem_support_bind_iff,
    PMF.support_map, Set.mem_image] at hs
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, hs⟩ := hs
  simp only [realHonK, pInitK, initSt, lazyKDF, Option.isNone_none, ↓reduceIte, addSession,
    Option.isSome_none, Bool.false_eq_true, List.nil_append, PMF.support_map, PMF.support_pure,
    Set.image_singleton, Set.mem_singleton_iff, exists_eq_left] at hp₁
  subst hp₁
  obtain ⟨q₂, hq₂, rfl⟩ := hp₂
  simp only [realHonK, ne_eq, hck'.symm, not_false_eq_true, Function.update_of_ne,
    Option.isNone_none, ↓reduceIte, addSession, Option.isSome_none, Bool.false_eq_true,
    List.cons_append, List.nil_append, lazyKDF, PMF.support_map, PMF.support_pure,
    Set.image_singleton, Set.mem_singleton_iff] at hq₂
  subst hq₂
  obtain ⟨q₃, hq₃, rfl⟩ := hp₃
  simp only [realAdvK, asReqStep, ne_eq, Prod.mk.injEq, hck, and_false, not_false_eq_true,
    Function.update_of_ne, Function.update_self, Option.isNone_none, and_self, ↓reduceIte, ltCAt,
    PMF.bind_map, PMF.support_bind, Function.comp_apply, PMF.support_uniformFintype,
    Set.top_eq_univ, Set.mem_univ, PMF.support_map, Set.iUnion_true, Set.mem_iUnion,
    Set.mem_image, exists_prop, Prod.exists] at hq₃
  obtain ⟨vkc, skc, hlc, xs, n1, n2, σ, hσ, rfl⟩ := hq₃
  simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hs
  obtain ⟨p₄, ⟨q₄, hq₄, rfl⟩, hs⟩ := hs
  simp only [realAdvK] at hq₄
  obtain ⟨lk, hlk, y, σk, hσk, rk, hrk, a, ct, hct, rfl⟩ :=
    kdcRecvK_support A _ (sid, k) ⟨c, .responder, .fresh, none⟩ t n1 n2 _ σ vkc skc
      (by simp) rfl rfl (by simp) (by simp) (by simp) (by simp) ht
      (by simpa using hC _ hlc _ _ hσ) _ hq₄
  simp only [PMF.support_map, Set.mem_image] at hs
  obtain ⟨q₅, ⟨q₆, hq₅, rfl⟩, rfl⟩ := hs
  simp only [realAdvK] at hq₅
  have hro := roAt_lookup _ _ _ hrk
  obtain rfl := cliRecvK_support A _ (sid, c) ⟨k, .initiator, .fresh, none⟩ _ σk ct xs n1 n2
    (A.asReq (A.body sid c k n1) (A.authPack t n2 (A.cksum (A.body sid c k n1)) (A.pub xs)) σ)
    lk.1 lk.2 (by simp [setKeyAK, signedK, setRec, hck]) rfl rfl (by simp [setKeyAK, signedK])
    (by simp [setKeyAK, signedK]) (by simpa using hK _ hlk _ _ hσk) rk.1 a
    (by simpa [setKeyAK, signedK, hdh] using hro) (A.decPart_of_mem_encDist henc hct) _ hq₅
  simp [setKeyAK, signedK, keyOf, setRec, hck, Ne.symm hck]

end Correct

/-! ## Key slots, gates and transitions -/

section Defs

variable {S W N Tm M VK SK Sig Sec Ct T : Type}

/-- The state with the client key pair `v` of the party `p`. -/
def modC (p : PartyId) (v : Option (VK × SK)) (s : PRStT S W N Tm M VK SK Sec T) :
    PRStT S W N Tm M VK SK Sec T :=
  { s with ltC := Function.update s.ltC p v }

/-- The state with the KDC key pair `v` of the party `p`. -/
def modK (p : PartyId) (v : Option (VK × SK)) (s : PRStT S W N Tm M VK SK Sec T) :
    PRStT S W N Tm M VK SK Sec T :=
  { s with ltK := Function.update s.ltK p v }

/-- The client session `x` sends an AS-REQ. -/
def AsReqGate (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) : Prop :=
  ∃ r, s.st.recs x = some r ∧ r.role = .initiator ∧ r.key = none ∧ s.cli x = none

/-- The KDC session `x` checks an AS-REQ. -/
def KdcGate (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) : Prop :=
  ∃ r, s.st.recs x = some r ∧ r.role = .responder ∧ r.key = none ∧ s.ak x = none

/-- The KDC session `x`, with peer `q`, checks an AS-REQ. -/
def KdcPeerGate (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (q : PartyId) : Prop :=
  ∃ r, s.st.recs x = some r ∧ r.role = .responder ∧ r.key = none ∧ s.ak x = none ∧ r.peer = q

/-- The client session `x`, with peer `q`, checks an AS-REP. -/
def CliGate (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (q : PartyId) : Prop :=
  ∃ r c, s.st.recs x = some r ∧ s.cli x = some c ∧ r.role = .initiator ∧ r.key = none ∧
    r.peer = q

/-- The events at which a step from `s` reads the client key pair of `p`. -/
def TrigC (p : PartyId) (s : PRStT S W N Tm M VK SK Sec T) : POEv W N Tm M Sig Ct → Prop
  | .inr (.pubC q) => q = p
  | .inr (.corrupt q) => q = p ∧ Pending s p = false
  | .inr (.asReq sid q _) => q = p ∧ AsReqGate s (sid, q)
  | .inr (.kdcRecv sid pid _ _ _ _ _) => KdcPeerGate s (sid, pid) p
  | _ => False

/-- The events at which a step from `s` reads the client signing key of `p`. -/
def SignC (p : PartyId) (s : PRStT S W N Tm M VK SK Sec T) : POEv W N Tm M Sig Ct → Prop
  | .inr (.corrupt q) => q = p ∧ Pending s p = false
  | .inr (.asReq sid q _) => q = p ∧ AsReqGate s (sid, q)
  | _ => False

/-- The events at which a step from `s` reads the KDC key pair of `p`. -/
def TrigK (p : PartyId) (s : PRStT S W N Tm M VK SK Sec T) : POEv W N Tm M Sig Ct → Prop
  | .inr (.pubK q) => q = p
  | .inr (.corrupt q) => q = p ∧ Pending s p = false
  | .inr (.kdcRecv sid q _ _ _ _ _) => q = p ∧ KdcGate s (sid, q)
  | .inr (.cliRecv sid pid _ _ _) => CliGate s (sid, pid) p
  | _ => False

/-- The events at which a step from `s` reads the KDC signing key of `p`. -/
def SignK (p : PartyId) (s : PRStT S W N Tm M VK SK Sec T) : POEv W N Tm M Sig Ct → Prop
  | .inr (.corrupt q) => q = p ∧ Pending s p = false
  | .inr (.kdcRecv sid q _ _ _ _ _) => q = p ∧ KdcGate s (sid, q)
  | _ => False

variable (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

/-- **A forbidden acceptance of an AuthPack under the client `q`**: a KDC session with peer `q`
receives an AuthPack and a client signature that verifies under the client key of `q` after the
step, on an AuthPack that `q` did not sign, while `q` is not corrupt. -/
def BadC (q : PartyId) (s : PRStT S W N Tm M VK SK Sec T) (e : POEv W N Tm M Sig Ct)
    (x : POOut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec T) : Prop :=
  ∃ sid pid t n1 n2 X σ kp, e = .inr (.kdcRecv sid pid t n1 n2 X σ) ∧
    KdcPeerGate s (sid, pid) q ∧ x.2.ltC q = some kp ∧
    A.sigC.verify kp.1 (A.authPack t n2 (A.cksum (A.body sid q pid n1)) X) σ = true ∧
    s.st.corrupt q = false ∧ A.authPack t n2 (A.cksum (A.body sid q pid n1)) X ∉ s.logC q

/-- **A forbidden acceptance of a KDCDHKeyInfo under the KDC `q`**: a client session with peer
`q` receives a KDCDHKeyInfo and a KDC signature that verifies under the KDC key of `q` after the
step, on a KDCDHKeyInfo that `q` did not sign, while `q` is not corrupt. -/
def BadK (q : PartyId) (s : PRStT S W N Tm M VK SK Sec T) (e : POEv W N Tm M Sig Ct)
    (x : POOut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec T) : Prop :=
  ∃ sid pid Y σ ct r c kp, e = .inr (.cliRecv sid pid Y σ ct) ∧
    s.st.recs (sid, pid) = some r ∧ s.cli (sid, pid) = some c ∧ r.role = .initiator ∧
    r.key = none ∧ r.peer = q ∧ x.2.ltK q = some kp ∧
    A.sigK.verify kp.1 (A.dhKeyInfo Y c.2.2.1) σ = true ∧ s.st.corrupt q = false ∧
    A.dhKeyInfo Y c.2.2.1 ∉ s.logK q

/-- A forbidden acceptance under some party. -/
def RealBad (s : PRStT S W N Tm M VK SK Sec T) (e : POEv W N Tm M Sig Ct)
    (x : POOut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec T) : Prop :=
  ∃ q, BadC A q s e x ∨ BadK A q s e x

/-- The state `s'` extends `s`: every record of `s'` has the peer and role of a record of `s`,
and the corrupt parties, the signed AuthPacks and KDCDHKeyInfos and the key pairs of `s`
persist. -/
def Grows (s s' : PRStT S W N Tm M VK SK Sec T) : Prop :=
  (∀ y r', s'.st.recs y = some r' → ∃ r, s.st.recs y = some r ∧ r.peer = r'.peer ∧
      r.role = r'.role) ∧
    (∀ q, s.st.corrupt q = true → s'.st.corrupt q = true) ∧
    (∀ q m, m ∈ s.logC q → m ∈ s'.logC q) ∧ (∀ q m, m ∈ s.logK q → m ∈ s'.logK q) ∧
    (∀ q v, s.ltC q = some v → s'.ltC q = some v) ∧ (∀ q v, s.ltK q = some v → s'.ltK q = some v)

end Defs

section Basic

variable {S W N Tm M VK SK Sig Sec Ct T : Type}

/-- Every state extends itself. -/
theorem Grows.refl (s : PRStT S W N Tm M VK SK Sec T) : Grows s s :=
  ⟨fun _ r h => ⟨r, h, rfl, rfl⟩, fun _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h⟩

/-- Extension is transitive. -/
theorem Grows.trans {s₁ s₂ s₃ : PRStT S W N Tm M VK SK Sec T} (h₁ : Grows s₁ s₂)
    (h₂ : Grows s₂ s₃) : Grows s₁ s₃ := by
  obtain ⟨a₁, b₁, c₁, d₁, e₁, f₁⟩ := h₁
  obtain ⟨a₂, b₂, c₂, d₂, e₂, f₂⟩ := h₂
  refine ⟨fun y r' h => ?_, fun q h => b₂ q (b₁ q h), fun q m h => c₂ q m (c₁ q m h),
    fun q m h => d₂ q m (d₁ q m h), fun q v h => e₂ q v (e₁ q v h), fun q v h => f₂ q v (f₁ q v h)⟩
  obtain ⟨r, hr, hp, hro⟩ := a₂ y r' h
  obtain ⟨r₀, hr₀, hp₀, hro₀⟩ := a₁ y r hr
  exact ⟨r₀, hr₀, hp₀.trans hp, hro₀.trans hro⟩

/-- A state with the same records, corruptions and key pairs and longer logs extends `s`. -/
theorem grows_of_eq {s s' : PRStT S W N Tm M VK SK Sec T} (h₁ : s'.st = s.st)
    (h₂ : s'.ltC = s.ltC) (h₃ : s'.ltK = s.ltK) (h₄ : ∀ q m, m ∈ s.logC q → m ∈ s'.logC q)
    (h₅ : ∀ q m, m ∈ s.logK q → m ∈ s'.logK q) : Grows s s' :=
  ⟨fun y r' h => ⟨r', by rw [← h₁]; exact h, rfl, rfl⟩, fun q h => by rw [h₁]; exact h, h₄, h₅,
    fun q v h => by rw [h₂]; exact h, fun q v h => by rw [h₃]; exact h⟩

/-- `setKeyAK` extends the state. -/
theorem grows_setKeyAK (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (a : Sec) (ro : T) :
    Grows s (setKeyAK s x a ro) := by
  refine ⟨fun y r' h => ?_, fun q h => ?_, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h⟩
  · simp only [setKeyAK] at h
    split at h
    · rename_i r hr
      simp only [setRec] at h
      by_cases hy : y = x
      · subst hy
        simp only [Function.update_self, Option.some.injEq] at h
        subst h
        exact ⟨r, hr, rfl, rfl⟩
      · rw [Function.update_of_ne hy] at h
        exact ⟨r', h, rfl, rfl⟩
    · exact ⟨r', h, rfl, rfl⟩
  · simp only [setKeyAK]
    split
    · exact h
    · exact h

/-- `signedK` extends the state. -/
theorem grows_signedK (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId) (m : M) :
    Grows s (signedK s p m) := by
  refine grows_of_eq rfl rfl rfl (fun _ _ h => h) fun q m' h => ?_
  by_cases hq : q = p
  · subst hq; simp [signedK, h]
  · simp [signedK, Function.update_of_ne hq, h]

variable (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

/-- `ltCAt` changes only the client key pair of `q`, which it sets to its answer. -/
theorem ltCAt_support (s : PRStT S W N Tm M VK SK Sec T) (q : PartyId)
    (l : (VK × SK) × PRStT S W N Tm M VK SK Sec T) (hl : l ∈ (ltCAt A s q).support) :
    l.2 = modC q (some l.1) s ∧ ∀ v, s.ltC q = some v → l.1 = v := by
  unfold ltCAt at hl
  split at hl
  · rename_i v hv
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hl
    subst hl
    refine ⟨?_, fun w hw => by rw [hv] at hw; exact Option.some.inj hw⟩
    cases s
    simp only [modC, PRStT.mk.injEq, true_and]
    grind
  · rename_i hv
    simp only [PMF.support_map, Set.mem_image] at hl
    obtain ⟨v, -, rfl⟩ := hl
    exact ⟨rfl, fun w hw => by rw [hv] at hw; cases hw⟩

/-- `ltKAt` changes only the KDC key pair of `q`, which it sets to its answer. -/
theorem ltKAt_support (s : PRStT S W N Tm M VK SK Sec T) (q : PartyId)
    (l : (VK × SK) × PRStT S W N Tm M VK SK Sec T) (hl : l ∈ (ltKAt A s q).support) :
    l.2 = modK q (some l.1) s ∧ ∀ v, s.ltK q = some v → l.1 = v := by
  unfold ltKAt at hl
  split at hl
  · rename_i v hv
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hl
    subst hl
    refine ⟨?_, fun w hw => by rw [hv] at hw; exact Option.some.inj hw⟩
    cases s
    simp only [modK, PRStT.mk.injEq, true_and]
    grind
  · rename_i hv
    simp only [PMF.support_map, Set.mem_image] at hl
    obtain ⟨v, -, rfl⟩ := hl
    exact ⟨rfl, fun w hw => by rw [hv] at hw; cases hw⟩

/-- `ltCAt` extends the state. -/
theorem grows_ltCAt (s : PRStT S W N Tm M VK SK Sec T) (q : PartyId)
    (l : (VK × SK) × PRStT S W N Tm M VK SK Sec T) (hl : l ∈ (ltCAt A s q).support) :
    Grows s l.2 := by
  obtain ⟨h₁, h₂⟩ := ltCAt_support A s q l hl
  rw [h₁]
  refine ⟨fun y r' h => ⟨r', h, rfl, rfl⟩, fun _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun q' v h => ?_, fun _ _ h => h⟩
  by_cases hq : q' = q
  · subst hq
    simp [modC, h₂ v h]
  · simp [modC, Function.update_of_ne hq, h]

/-- `ltKAt` extends the state. -/
theorem grows_ltKAt (s : PRStT S W N Tm M VK SK Sec T) (q : PartyId)
    (l : (VK × SK) × PRStT S W N Tm M VK SK Sec T) (hl : l ∈ (ltKAt A s q).support) :
    Grows s l.2 := by
  obtain ⟨h₁, h₂⟩ := ltKAt_support A s q l hl
  rw [h₁]
  refine ⟨fun y r' h => ⟨r', h, rfl, rfl⟩, fun _ h => h, fun _ _ h => h, fun _ _ h => h,
    fun _ _ h => h, fun q' v h => ?_⟩
  by_cases hq : q' = q
  · subst hq
    simp [modK, h₂ v h]
  · simp [modK, Function.update_of_ne hq, h]

variable [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec]

omit [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W] [Fintype Sec]
  [Nonempty Sec] in
/-- `asReqStep` extends the state. -/
theorem grows_asReqStep (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (t : Tm)
    (y : POut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec T)
    (hy : y ∈ (asReqStep A s x t).support) : Grows s y.2 := by
  unfold asReqStep at hy
  split at hy
  · split_ifs at hy
    · simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hy
      obtain ⟨l, hl, _, -, _, -, _, -, _, -, rfl⟩ := hy
      refine (grows_ltCAt A s _ l hl).trans (grows_of_eq rfl rfl rfl (fun q m h => ?_)
        fun _ _ h => h)
      by_cases hq : q = x.2
      · subst hq; simp [h]
      · simp [Function.update_of_ne hq, h]
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact Grows.refl _
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact Grows.refl _

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] in
/-- `kdcCheck` extends the state. -/
theorem grows_kdcCheck (filt : Bool) (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (r : Rec Sec)
    (t : Tm) (n1 n2 : N) (X : W) (σ : Sig) (c : Bool × PRStT S W N Tm M VK SK Sec T)
    (hc : c ∈ (kdcCheck A filt s x r t n1 n2 X σ).support) : Grows s c.2 := by
  simp only [kdcCheck, PMF.support_map, Set.mem_image] at hc
  obtain ⟨l, hl, rfl⟩ := hc
  exact grows_ltCAt A s _ l hl

omit [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W] in
/-- `kdcAnswer` extends the state. -/
theorem grows_kdcAnswer (κ : KDFOp T (KInp W M) Sec) (s : PRStT S W N Tm M VK SK Sec T)
    (x : Inst) (r : Rec Sec) (t : Tm) (n1 n2 : N) (X : W) (σ : Sig)
    (y : POut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec T)
    (hy : y ∈ (kdcAnswer κ A s x r t n1 n2 X σ).support) : Grows s y.2 := by
  simp only [kdcAnswer, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hy
  obtain ⟨l, hl, _, -, _, -, _, -, _, -, _, -, rfl⟩ := hy
  exact (grows_of_eq rfl rfl rfl (fun _ _ h => h) fun _ _ h => h).trans
    ((grows_ltKAt A _ _ l hl).trans ((grows_signedK _ _ _).trans (grows_setKeyAK _ _ _ _)))

omit [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq W] in
/-- `kdcRecvK` extends the state. -/
theorem grows_kdcRecvK (κ : KDFOp T (KInp W M) Sec) (filt : Bool)
    (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (t : Tm) (n1 n2 : N) (X : W) (σ : Sig)
    (y : POut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec T)
    (hy : y ∈ (kdcRecvK κ A filt s x t n1 n2 X σ).support) : Grows s y.2 := by
  unfold kdcRecvK at hy
  split at hy
  · split_ifs at hy
    · simp only [PMF.mem_support_bind_iff] at hy
      obtain ⟨c, hc, l, hl, hy⟩ := hy
      refine (grows_kdcCheck A filt s x _ t n1 n2 X σ c hc).trans
        ((grows_ltKAt A _ _ l hl).trans ?_)
      split_ifs at hy
      · exact grows_kdcAnswer A κ _ x _ t n1 n2 X σ y hy
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact Grows.refl _
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact Grows.refl _
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact Grows.refl _

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq Tm] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] in
/-- `cliRecvK` extends the state. -/
theorem grows_cliRecvK (κ : KDFOp T (KInp W M) Sec) (filt : Bool)
    (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (Y : W) (σ : Sig) (ct : Ct)
    (y : POut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec T)
    (hy : y ∈ (cliRecvK κ A filt s x Y σ ct).support) : Grows s y.2 := by
  unfold cliRecvK at hy
  split at hy
  · split_ifs at hy
    · simp only [PMF.mem_support_bind_iff] at hy
      obtain ⟨l, hl, hy⟩ := hy
      refine (grows_ltKAt A s _ l hl).trans ?_
      split_ifs at hy
      · simp only [PMF.support_map, Set.mem_image] at hy
        obtain ⟨rk, -, rfl⟩ := hy
        split
        · split_ifs
          · exact grows_setKeyAK _ _ _ _
          · exact grows_of_eq rfl rfl rfl (fun _ _ h => h) fun _ _ h => h
        · exact grows_of_eq rfl rfl rfl (fun _ _ h => h) fun _ _ h => h
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact Grows.refl _
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact Grows.refl _
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact Grows.refl _

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] in
/-- `corruptK` extends the state. -/
theorem grows_corruptK (s : PRStT S W N Tm M VK SK Sec T) (q : PartyId)
    (y : POut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec T)
    (hy : y ∈ (corruptK A s q).support) : Grows s y.2 := by
  unfold corruptK at hy
  split_ifs at hy
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact Grows.refl _
  · simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hy
    obtain ⟨c, hc, k, hk, rfl⟩ := hy
    refine (grows_ltCAt A s q c hc).trans ((grows_ltKAt A _ q k hk).trans
      ⟨fun y r' h => ⟨r', h, rfl, rfl⟩, fun q' h => ?_, fun _ _ h => h, fun _ _ h => h,
        fun _ _ h => h, fun _ _ h => h⟩)
    simp only [corruptStep]
    by_cases hq : q' = q
    · subst hq; simp
    · simp [Function.update_of_ne hq, h]

end Basic

/-! ## The slots commute with the steps that do not read them -/

section Commute

variable {S W N Tm M VK SK Sig Sec Ct T : Type}

/-- The last change of the client key pair of `p` wins. -/
@[simp] theorem modC_modC (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId)
    (v w : Option (VK × SK)) : modC p v (modC p w s) = modC p v s := by
  simp [modC]

/-- The last change of the KDC key pair of `p` wins. -/
@[simp] theorem modK_modK (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId)
    (v w : Option (VK × SK)) : modK p v (modK p w s) = modK p v s := by
  simp [modK]

/-- The client key pair of `p` after `modC p v` is `v`. -/
@[simp] theorem modC_ltC_self (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId)
    (v : Option (VK × SK)) : (modC p v s).ltC p = v := by
  simp [modC]

/-- The KDC key pair of `p` after `modK p v` is `v`. -/
@[simp] theorem modK_ltK_self (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId)
    (v : Option (VK × SK)) : (modK p v s).ltK p = v := by
  simp [modK]

/-- Setting the client key pair of `p` to its value leaves the state unchanged. -/
theorem modC_eq_self (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId) :
    modC p (s.ltC p) s = s := by
  cases s
  simp [modC]

/-- Setting the KDC key pair of `p` to its value leaves the state unchanged. -/
theorem modK_eq_self (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId) :
    modK p (s.ltK p) s = s := by
  cases s
  simp [modK]

/-- The fields of `modC` other than the client key pairs: unfolding lemma. -/
@[simp] theorem modC_fields (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId)
    (v : Option (VK × SK)) :
    (modC p v s).st = s.st ∧ (modC p v s).ltK = s.ltK ∧ (modC p v s).cli = s.cli ∧
      (modC p v s).ak = s.ak ∧ (modC p v s).logC = s.logC ∧ (modC p v s).logK = s.logK ∧
      (modC p v s).cache = s.cache ∧ (modC p v s).ro = s.ro :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The fields of `modK` other than the KDC key pairs: unfolding lemma. -/
@[simp] theorem modK_fields (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId)
    (v : Option (VK × SK)) :
    (modK p v s).st = s.st ∧ (modK p v s).ltC = s.ltC ∧ (modK p v s).cli = s.cli ∧
      (modK p v s).ak = s.ak ∧ (modK p v s).logC = s.logC ∧ (modK p v s).logK = s.logK ∧
      (modK p v s).cache = s.cache ∧ (modK p v s).ro = s.ro :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The refusal of a corruption does not read the client key pairs. -/
@[simp] theorem pending_modC (s : PRStT S W N Tm M VK SK Sec T) (p q : PartyId)
    (v : Option (VK × SK)) : Pending (modC p v s) q = Pending s q := rfl

/-- The refusal of a corruption does not read the KDC key pairs. -/
@[simp] theorem pending_modK (s : PRStT S W N Tm M VK SK Sec T) (p q : PartyId)
    (v : Option (VK × SK)) : Pending (modK p v s) q = Pending s q := rfl

variable (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

/-- `ltCAt` at a party with a client key pair answers it. -/
theorem ltCAt_of_some (s : PRStT S W N Tm M VK SK Sec T) (q : PartyId) (kp : VK × SK)
    (h : s.ltC q = some kp) : ltCAt A s q = PMF.pure (kp, s) := by
  simp [ltCAt, h]

/-- `ltKAt` at a party with a KDC key pair answers it. -/
theorem ltKAt_of_some (s : PRStT S W N Tm M VK SK Sec T) (q : PartyId) (kp : VK × SK)
    (h : s.ltK q = some kp) : ltKAt A s q = PMF.pure (kp, s) := by
  simp [ltKAt, h]

/-- `ltCAt` at another party commutes with the change of the client key pair of `p`. -/
theorem ltCAt_modC_ne (s : PRStT S W N Tm M VK SK Sec T) (p q : PartyId)
    (v : Option (VK × SK)) (hq : q ≠ p) :
    ltCAt A (modC p v s) q = (ltCAt A s q).map (Prod.map id (modC p v)) := by
  unfold ltCAt
  have h : (modC p v s).ltC q = s.ltC q := by simp [modC, Function.update_of_ne hq]
  rw [h]
  split
  · rw [PMF.pure_map]
    rfl
  · rw [PMF.map_comp]
    congr 1
    funext l
    simp only [Function.comp_apply, Prod.map_apply, id_eq, modC, Prod.mk.injEq, true_and]
    congr 1
    exact Function.update_comm (Ne.symm hq) _ _ _

/-- `ltKAt` at another party commutes with the change of the KDC key pair of `p`. -/
theorem ltKAt_modK_ne (s : PRStT S W N Tm M VK SK Sec T) (p q : PartyId)
    (v : Option (VK × SK)) (hq : q ≠ p) :
    ltKAt A (modK p v s) q = (ltKAt A s q).map (Prod.map id (modK p v)) := by
  unfold ltKAt
  have h : (modK p v s).ltK q = s.ltK q := by simp [modK, Function.update_of_ne hq]
  rw [h]
  split
  · rw [PMF.pure_map]
    rfl
  · rw [PMF.map_comp]
    congr 1
    funext l
    simp only [Function.comp_apply, Prod.map_apply, id_eq, modK, Prod.mk.injEq, true_and]
    congr 1
    exact Function.update_comm (Ne.symm hq) _ _ _

/-- `ltKAt` commutes with the change of a client key pair. -/
theorem ltKAt_modC (s : PRStT S W N Tm M VK SK Sec T) (p q : PartyId) (v : Option (VK × SK)) :
    ltKAt A (modC p v s) q = (ltKAt A s q).map (Prod.map id (modC p v)) := by
  unfold ltKAt
  rw [(modC_fields s p v).2.1]
  split
  · rw [PMF.pure_map]
    rfl
  · rw [PMF.map_comp]
    rfl

/-- `ltCAt` commutes with the change of a KDC key pair. -/
theorem ltCAt_modK (s : PRStT S W N Tm M VK SK Sec T) (p q : PartyId) (v : Option (VK × SK)) :
    ltCAt A (modK p v s) q = (ltCAt A s q).map (Prod.map id (modK p v)) := by
  unfold ltCAt
  rw [(modK_fields s p v).2.1]
  split
  · rw [PMF.pure_map]
    rfl
  · rw [PMF.map_comp]
    rfl

variable [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec]

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] in
/-- `kdcCheck` with a peer other than `p` commutes with the change of the client key pair of
`p`. -/
theorem kdcCheck_modC_ne (filt : Bool) (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId)
    (v : Option (VK × SK)) (x : Inst) (r : Rec Sec) (t : Tm) (n1 n2 : N) (X : W) (σ : Sig)
    (hq : r.peer ≠ p) :
    kdcCheck A filt (modC p v s) x r t n1 n2 X σ =
      (kdcCheck A filt s x r t n1 n2 X σ).map (Prod.map id (modC p v)) := by
  simp only [kdcCheck]
  rw [ltCAt_modC_ne A s p r.peer v hq, PMF.map_comp, PMF.map_comp]
  rfl

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] in
/-- `kdcCheck` with peer `p` commutes with a change of the client key pair of `p` that keeps
its verification key. -/
theorem kdcCheck_modC_same (filt : Bool) (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId)
    (kp kp' : VK × SK) (hk : s.ltC p = some kp) (h1 : kp.1 = kp'.1) (x : Inst) (r : Rec Sec)
    (t : Tm) (n1 n2 : N) (X : W) (σ : Sig) (hq : r.peer = p) :
    kdcCheck A filt (modC p (some kp') s) x r t n1 n2 X σ =
      (kdcCheck A filt s x r t n1 n2 X σ).map (Prod.map id (modC p (some kp'))) := by
  simp only [kdcCheck, hq]
  rw [ltCAt_of_some A _ p kp' (modC_ltC_self _ _ _), ltCAt_of_some A _ p kp hk, PMF.pure_map,
    PMF.pure_map, PMF.pure_map, h1]
  rfl

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] in
/-- `kdcCheck` commutes with the change of a KDC key pair. -/
theorem kdcCheck_modK (filt : Bool) (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId)
    (v : Option (VK × SK)) (x : Inst) (r : Rec Sec) (t : Tm) (n1 n2 : N) (X : W) (σ : Sig) :
    kdcCheck A filt (modK p v s) x r t n1 n2 X σ =
      (kdcCheck A filt s x r t n1 n2 X σ).map (Prod.map id (modK p v)) := by
  simp only [kdcCheck]
  rw [ltCAt_modK A s p r.peer v, PMF.map_comp, PMF.map_comp]
  rfl

omit [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W] in
/-- `kdcAnswer` commutes with the change of a client key pair. -/
theorem kdcAnswer_modC (κ : KDFOp T (KInp W M) Sec) (s : PRStT S W N Tm M VK SK Sec T)
    (p : PartyId) (v : Option (VK × SK)) (x : Inst) (r : Rec Sec) (t : Tm) (n1 n2 : N) (X : W)
    (σ : Sig) :
    kdcAnswer κ A (modC p v s) x r t n1 n2 X σ =
      (kdcAnswer κ A s x r t n1 n2 X σ).map (Prod.map id (modC p v)) := by
  simp only [kdcAnswer]
  change (ltKAt A (modC p v
    { s with cache := Function.update s.cache x.2 ((r.peer, t) :: s.cache x.2) }) x.2).bind _ = _
  rw [ltKAt_modC]
  simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp]
  rfl

omit [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W] in
/-- `kdcAnswer` at a KDC other than `p` commutes with the change of the KDC key pair of `p`. -/
theorem kdcAnswer_modK_ne (κ : KDFOp T (KInp W M) Sec) (s : PRStT S W N Tm M VK SK Sec T)
    (p : PartyId) (v : Option (VK × SK)) (x : Inst) (r : Rec Sec) (t : Tm) (n1 n2 : N) (X : W)
    (σ : Sig) (hq : x.2 ≠ p) :
    kdcAnswer κ A (modK p v s) x r t n1 n2 X σ =
      (kdcAnswer κ A s x r t n1 n2 X σ).map (Prod.map id (modK p v)) := by
  simp only [kdcAnswer]
  change (ltKAt A (modK p v
    { s with cache := Function.update s.cache x.2 ((r.peer, t) :: s.cache x.2) }) x.2).bind _ = _
  rw [ltKAt_modK_ne A _ p x.2 v hq]
  simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp]
  rfl

omit [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W] [Fintype Sec]
  [Nonempty Sec] in
/-- `asReqStep` of a client other than `p` commutes with the change of the client key pair of
`p`. -/
theorem asReqStep_modC_ne (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId)
    (v : Option (VK × SK)) (x : Inst) (t : Tm) (hq : x.2 ≠ p ∨ ¬ AsReqGate s x) :
    asReqStep (Ct := Ct) A (modC p v s) x t =
      (asReqStep A s x t).map (Prod.map id (modC p v)) := by
  unfold asReqStep
  simp only [modC_fields]
  split
  · rename_i r hr
    split_ifs with hg
    · have hq' : x.2 ≠ p := hq.resolve_right fun h =>
        h ⟨r, hr, hg.1, by simpa using hg.2.1, by simpa using hg.2.2⟩
      rw [ltCAt_modC_ne A s p x.2 v hq']
      simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
      rfl
    · rw [PMF.pure_map]
      rfl
  · rw [PMF.pure_map]
    rfl

omit [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W] [Fintype Sec]
  [Nonempty Sec] in
/-- `asReqStep` commutes with the change of a KDC key pair. -/
theorem asReqStep_modK (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId)
    (v : Option (VK × SK)) (x : Inst) (t : Tm) :
    asReqStep (Ct := Ct) A (modK p v s) x t =
      (asReqStep A s x t).map (Prod.map id (modK p v)) := by
  unfold asReqStep
  simp only [modK_fields]
  split
  · split_ifs
    · rw [ltCAt_modK A s p x.2 v]
      simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
      rfl
    · rw [PMF.pure_map]
      rfl
  · rw [PMF.pure_map]
    rfl

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq Tm] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] in
/-- `cliRecvK` commutes with the change of a client key pair. -/
theorem cliRecvK_modC (κ : KDFOp T (KInp W M) Sec) (filt : Bool)
    (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId) (v : Option (VK × SK)) (x : Inst) (Y : W)
    (σ : Sig) (ct : Ct) :
    cliRecvK κ A filt (modC p v s) x Y σ ct =
      (cliRecvK κ A filt s x Y σ ct).map (Prod.map id (modC p v)) := by
  unfold cliRecvK
  simp only [modC_fields]
  split
  · split_ifs
    · rw [ltKAt_modC]
      simp only [PMF.bind_map, PMF.map_bind, Function.comp_def]
      congr 1
      funext l
      simp only [Prod.map_fst, Prod.map_snd, id_eq, modC_fields]
      split_ifs
      · simp only [PMF.map_comp]
        congr 1
        funext rk
        simp only [Function.comp_apply]
        split
        · split_ifs <;> rfl
        · rfl
      · rw [PMF.pure_map]
        rfl
    · rw [PMF.pure_map]
      rfl
  · rw [PMF.pure_map]
    rfl

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq Tm] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] in
/-- `cliRecvK` commutes with the change of the KDC key pair of `p`, at a client session without
peer `p` or when the change keeps the verification key. -/
theorem cliRecvK_modK (κ : KDFOp T (KInp W M) Sec) (filt : Bool)
    (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId) (v : Option (VK × SK)) (x : Inst) (Y : W)
    (σ : Sig) (ct : Ct)
    (hC : ¬ CliGate s x p ∨ ∃ kp kp', s.ltK p = some kp ∧ v = some kp' ∧ kp.1 = kp'.1) :
    cliRecvK κ A filt (modK p v s) x Y σ ct =
      (cliRecvK κ A filt s x Y σ ct).map (Prod.map id (modK p v)) := by
  unfold cliRecvK
  simp only [modK_fields]
  split
  · rename_i r xs n1 n2 rq hr hc
    split_ifs with hg
    · by_cases hq : r.peer = p
      · rcases hC with hC | ⟨kp, kp', hk, rfl, h1⟩
        · exact absurd ⟨r, _, hr, hc, hg.1, by simpa using hg.2, hq⟩ hC
        rw [hq, ltKAt_of_some A _ p kp' (modK_ltK_self _ _ _), ltKAt_of_some A _ p kp hk,
          PMF.pure_bind, PMF.pure_bind, h1]
        simp only [modK_fields]
        split_ifs
        · simp only [PMF.map_comp]
          congr 1
          funext rk
          simp only [Function.comp_apply]
          split
          · split_ifs <;> rfl
          · rfl
        · rw [PMF.pure_map]
          rfl
      · rw [ltKAt_modK_ne A s p r.peer v hq]
        simp only [PMF.bind_map, PMF.map_bind, Function.comp_def]
        congr 1
        funext l
        simp only [Prod.map_fst, Prod.map_snd, id_eq, modK_fields]
        split_ifs
        · simp only [PMF.map_comp]
          congr 1
          funext rk
          simp only [Function.comp_apply]
          split
          · split_ifs <;> rfl
          · rfl
        · rw [PMF.pure_map]
          rfl
    · rw [PMF.pure_map]
      rfl
  · rw [PMF.pure_map]
    rfl

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] in
/-- `corruptK` of a party other than `p` commutes with the change of the client key pair of
`p`. -/
theorem corruptK_modC_ne (s : PRStT S W N Tm M VK SK Sec T) (p q : PartyId)
    (v : Option (VK × SK)) (hq₀ : q ≠ p ∨ Pending s q = true) :
    corruptK (Ct := Ct) A (modC p v s) q = (corruptK A s q).map (Prod.map id (modC p v)) := by
  unfold corruptK
  rw [pending_modC]
  split_ifs with hP
  · rw [PMF.pure_map]
    rfl
  · rw [ltCAt_modC_ne A s p q v (hq₀.resolve_right hP)]
    simp only [PMF.bind_map, PMF.map_bind, Function.comp_def, Prod.map_snd, ltKAt_modC,
      PMF.map_comp]
    rfl

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] in
/-- `corruptK` of a party other than `p` commutes with the change of the KDC key pair of `p`. -/
theorem corruptK_modK_ne (s : PRStT S W N Tm M VK SK Sec T) (p q : PartyId)
    (v : Option (VK × SK)) (hq₀ : q ≠ p ∨ Pending s q = true) :
    corruptK (Ct := Ct) A (modK p v s) q = (corruptK A s q).map (Prod.map id (modK p v)) := by
  unfold corruptK
  rw [pending_modK]
  split_ifs with hP
  · rw [PMF.pure_map]
    rfl
  · rw [ltCAt_modK A s p q v]
    simp only [PMF.bind_map, PMF.map_bind, Function.comp_def, Prod.map_snd, PMF.map_comp]
    congr 1
    funext c
    rw [ltKAt_modK_ne A _ p q v (hq₀.resolve_right hP), PMF.map_comp]
    rfl

omit [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq W] in
/-- `kdcRecvK` commutes with the change of the client key pair of `p`, at a KDC session without
peer `p` or when the change keeps the verification key. -/
theorem kdcRecvK_modC (κ : KDFOp T (KInp W M) Sec) (filt : Bool)
    (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId) (v : Option (VK × SK)) (x : Inst) (t : Tm)
    (n1 n2 : N) (X : W) (σ : Sig)
    (hC : ¬ KdcPeerGate s x p ∨ ∃ kp kp', s.ltC p = some kp ∧ v = some kp' ∧ kp.1 = kp'.1) :
    kdcRecvK κ A filt (modC p v s) x t n1 n2 X σ =
      (kdcRecvK κ A filt s x t n1 n2 X σ).map (Prod.map id (modC p v)) := by
  unfold kdcRecvK
  simp only [modC_fields]
  split
  · rename_i r hr
    split_ifs with hg
    · have hck : kdcCheck A filt (modC p v s) x r t n1 n2 X σ =
          (kdcCheck A filt s x r t n1 n2 X σ).map (Prod.map id (modC p v)) := by
        by_cases hq : r.peer = p
        · rcases hC with hC | ⟨kp, kp', hk, rfl, h1⟩
          · exact absurd ⟨r, hr, hg.1, by simpa using hg.2.1, by simpa using hg.2.2, hq⟩ hC
          · exact kdcCheck_modC_same A filt s p kp kp' hk h1 x r t n1 n2 X σ hq
        · exact kdcCheck_modC_ne A filt s p v x r t n1 n2 X σ hq
      rw [hck, PMF.bind_map, PMF.map_bind]
      congr 1
      funext c
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
      rw [ltKAt_modC, PMF.bind_map, PMF.map_bind]
      congr 1
      funext lk
      simp only [Function.comp_apply, Prod.map_snd]
      split_ifs
      · exact kdcAnswer_modC A κ _ p v x r t n1 n2 X σ
      · rw [PMF.pure_map]
        rfl
    · rw [PMF.pure_map]
      rfl
  · rw [PMF.pure_map]
    rfl

omit [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq W] in
/-- `kdcRecvK` at a KDC other than `p` commutes with the change of the KDC key pair of `p`. -/
theorem kdcRecvK_modK_ne (κ : KDFOp T (KInp W M) Sec) (filt : Bool)
    (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId) (v : Option (VK × SK)) (x : Inst) (t : Tm)
    (n1 n2 : N) (X : W) (σ : Sig) (hq₀ : x.2 ≠ p ∨ ¬ KdcGate s x) :
    kdcRecvK κ A filt (modK p v s) x t n1 n2 X σ =
      (kdcRecvK κ A filt s x t n1 n2 X σ).map (Prod.map id (modK p v)) := by
  unfold kdcRecvK
  simp only [modK_fields]
  split
  · rename_i r hr
    split_ifs with hg
    · have hq : x.2 ≠ p := hq₀.resolve_right fun h =>
        h ⟨r, hr, hg.1, by simpa using hg.2.1, by simpa using hg.2.2⟩
      rw [kdcCheck_modK, PMF.bind_map, PMF.map_bind]
      congr 1
      funext c
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
      rw [ltKAt_modK_ne A _ p x.2 v hq, PMF.bind_map, PMF.map_bind]
      congr 1
      funext lk
      simp only [Function.comp_apply, Prod.map_snd]
      split_ifs
      · exact kdcAnswer_modK_ne A κ _ p v x r t n1 n2 X σ hq
      · rw [PMF.pure_map]
        rfl
    · rw [PMF.pure_map]
      rfl
  · rw [PMF.pure_map]
    rfl

end Commute

/-! ## The steps of the filtered game -/

section Filt

variable {S W N Tm M VK SK Sig Sec Ct : Type} [Fintype S] [Nonempty S] [Fintype N]
  [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec]

/-- The step of the filtered protocol with the lazily sampled key derivation. -/
noncomputable abbrev filtO (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)
    (s : PRSt S W N Tm M VK SK Sec) (e : POEv W N Tm M Sig Ct) :
    PMF (POOut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec) :=
  (pkinitFiltGameK (lazyKDF (D := KInp W M) (K := Sec)) A).oracle () s e

variable (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

/-- **A step of the filtered protocol extends the state**, but for a new session. -/
theorem filtO_support (s : PRSt S W N Tm M VK SK Sec) (e : POEv W N Tm M Sig Ct)
    (x : POOut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec)
    (hx : x ∈ (filtO A s e).support) :
    Grows s x.2 ∨ ∃ sid pid peer role, e = .inl (.newSession sid pid peer role) ∧
      x.2.st = addSession s.st (sid, pid) peer role ∧ x.2.ltC = s.ltC ∧ x.2.ltK = s.ltK ∧
      x.2.logC = s.logC ∧ x.2.logK = s.logK := by
  rcases e with h | a
  · cases h with
    | newSession sid pid peer role =>
      simp only [filtO, pkinitFiltGameK, pkinitGameK, realHonK, PMF.support_map,
        Set.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      split_ifs at hy
      · simp only [lazyKDF, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact Or.inr ⟨sid, pid, peer, role, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact Or.inl (Grows.refl _)
    | getKey sid pid =>
      simp only [filtO, pkinitFiltGameK, pkinitGameK, realHonK, PMF.pure_map, PMF.support_pure,
        Set.mem_singleton_iff] at hx
      subst hx
      exact Or.inl (Grows.refl _)
  · left
    simp only [filtO, pkinitFiltGameK, pkinitGameK, PMF.support_map, Set.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    change Grows s y.2
    cases a with
    | idle =>
      simp only [realAdvK, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact Grows.refl _
    | poll =>
      simp only [realAdvK, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      refine ⟨fun y r' h => ⟨r', ?_, rfl, rfl⟩, fun q h => ?_, fun _ _ h => h, fun _ _ h => h,
        fun _ _ h => h, fun _ _ h => h⟩
      · simp only [pollStep] at h
        split at h <;> exact h
      · simp only [pollStep]
        split <;> exact h
    | pubC q =>
      simp only [realAdvK, PMF.support_map, Set.mem_image] at hy
      obtain ⟨l, hl, rfl⟩ := hy
      exact grows_ltCAt A s q l hl
    | pubK q =>
      simp only [realAdvK, PMF.support_map, Set.mem_image] at hy
      obtain ⟨l, hl, rfl⟩ := hy
      exact grows_ltKAt A s q l hl
    | corrupt q => exact grows_corruptK A s q y hy
    | asReq sid pid t => exact grows_asReqStep A s _ t y hy
    | kdcRecv sid pid t n1 n2 X σ => exact grows_kdcRecvK A _ true s _ t n1 n2 X σ y hy
    | cliRecv sid pid Y σ ct => exact grows_cliRecvK A _ true s _ Y σ ct y hy
    | kdf i =>
      simp only [realAdvK, PMF.support_map, Set.mem_image] at hy
      obtain ⟨_, -, rfl⟩ := hy
      exact grows_of_eq rfl rfl rfl (fun _ _ h => h) fun _ _ h => h

/-- A step keeps every client key pair. -/
theorem filtO_ltC (s : PRSt S W N Tm M VK SK Sec) (e : POEv W N Tm M Sig Ct)
    (x : POOut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec)
    (hx : x ∈ (filtO A s e).support) (q : PartyId) (v : VK × SK) (h : s.ltC q = some v) :
    x.2.ltC q = some v := by
  rcases filtO_support A s e x hx with hg | ⟨-, -, -, -, -, -, hlt, -⟩
  · exact hg.2.2.2.2.1 q v h
  · rw [hlt]
    exact h

/-- A step keeps every KDC key pair. -/
theorem filtO_ltK (s : PRSt S W N Tm M VK SK Sec) (e : POEv W N Tm M Sig Ct)
    (x : POOut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec)
    (hx : x ∈ (filtO A s e).support) (q : PartyId) (v : VK × SK) (h : s.ltK q = some v) :
    x.2.ltK q = some v := by
  rcases filtO_support A s e x hx with hg | ⟨-, -, -, -, -, -, -, hlt, -⟩
  · exact hg.2.2.2.2.2 q v h
  · rw [hlt]
    exact h

/-- A step keeps every corruption. -/
theorem filtO_corrupt (s : PRSt S W N Tm M VK SK Sec) (e : POEv W N Tm M Sig Ct)
    (x : POOut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec)
    (hx : x ∈ (filtO A s e).support) (q : PartyId) (h : s.st.corrupt q = true) :
    x.2.st.corrupt q = true := by
  rcases filtO_support A s e x hx with hg | ⟨sid, pid, peer, role, -, hst, -⟩
  · exact hg.2.1 q h
  · rw [hst]
    simp only [addSession]
    split_ifs
    · exact h
    · exact h

/-- **The step does not depend on the client key pair of `p` at an event that does not read
it**, nor on its signing key at an event that reads only its verification key. -/
theorem filtO_modC (s : PRSt S W N Tm M VK SK Sec) (p : PartyId) (v : Option (VK × SK))
    (e : POEv W N Tm M Sig Ct)
    (hC : ¬ TrigC p s e ∨ ∃ kp kp', s.ltC p = some kp ∧ v = some kp' ∧ kp.1 = kp'.1 ∧
      ¬ SignC p s e) :
    filtO A (modC p v s) e = (filtO A s e).map (Prod.map id (modC p v)) := by
  rcases e with h | a
  · simp only [filtO, pkinitFiltGameK, pkinitGameK, PMF.map_comp]
    cases h with
    | newSession sid pid peer role =>
      simp only [realHonK, lazyKDF, modC_fields]
      split_ifs <;> simp only [PMF.pure_map] <;> rfl
    | getKey sid pid =>
      simp only [realHonK, PMF.pure_map]
      rfl
  · simp only [filtO, pkinitFiltGameK, pkinitGameK, PMF.map_comp]
    cases a with
    | idle => simp only [realAdvK, PMF.pure_map]; rfl
    | poll => simp only [realAdvK, PMF.pure_map]; rfl
    | kdf i => simp only [realAdvK, PMF.map_comp]; rfl
    | pubC q =>
      simp only [realAdvK, PMF.map_comp]
      by_cases hq : q = p
      · subst hq
        rcases hC with hC | ⟨kp, kp', hk, rfl, h1, -⟩
        · exact absurd rfl hC
        rw [ltCAt_of_some A _ q kp' (modC_ltC_self _ _ _), ltCAt_of_some A _ q kp hk]
        simp only [PMF.pure_map, Function.comp_apply, Prod.map_apply, id_eq, h1]
      · rw [ltCAt_modC_ne A s p q v hq, PMF.map_comp]
        rfl
    | pubK q =>
      simp only [realAdvK, PMF.map_comp]
      rw [ltKAt_modC, PMF.map_comp]
      rfl
    | corrupt q =>
      simp only [realAdvK]
      have hq : q ≠ p ∨ Pending s q = true := by
        by_cases hq : q = p
        · subst hq
          by_cases hP : Pending s q = true
          · exact Or.inr hP
          · rcases hC with hC | ⟨-, -, -, -, -, hS⟩
            · exact absurd ⟨rfl, by simpa using hP⟩ hC
            · exact absurd ⟨rfl, by simpa using hP⟩ hS
        · exact Or.inl hq
      rw [corruptK_modC_ne A s p q v hq, PMF.map_comp]
      rfl
    | asReq sid q t =>
      simp only [realAdvK]
      have hq : (sid, q).2 ≠ p ∨ ¬ AsReqGate s (sid, q) := by
        by_cases hq : q = p
        · subst hq
          refine Or.inr fun hg => ?_
          rcases hC with hC | ⟨-, -, -, -, -, hS⟩
          · exact hC ⟨rfl, hg⟩
          · exact hS ⟨rfl, hg⟩
        · exact Or.inl hq
      rw [asReqStep_modC_ne A s p v _ t hq, PMF.map_comp]
      rfl
    | kdcRecv sid pid t n1 n2 X σ =>
      simp only [realAdvK]
      have hq : ¬ KdcPeerGate s (sid, pid) p ∨
          ∃ kp kp', s.ltC p = some kp ∧ v = some kp' ∧ kp.1 = kp'.1 := by
        rcases hC with hC | ⟨kp, kp', hk, hv, h1, -⟩
        · exact Or.inl hC
        · exact Or.inr ⟨kp, kp', hk, hv, h1⟩
      rw [kdcRecvK_modC A _ true s p v _ t n1 n2 X σ hq, PMF.map_comp]
      rfl
    | cliRecv sid pid Y σ ct =>
      simp only [realAdvK]
      rw [cliRecvK_modC A _ true s p v _ Y σ ct, PMF.map_comp]
      rfl

/-- **The step does not depend on the KDC key pair of `p` at an event that does not read it**,
nor on its signing key at an event that reads only its verification key. -/
theorem filtO_modK (s : PRSt S W N Tm M VK SK Sec) (p : PartyId) (v : Option (VK × SK))
    (e : POEv W N Tm M Sig Ct)
    (hC : ¬ TrigK p s e ∨ ∃ kp kp', s.ltK p = some kp ∧ v = some kp' ∧ kp.1 = kp'.1 ∧
      ¬ SignK p s e) :
    filtO A (modK p v s) e = (filtO A s e).map (Prod.map id (modK p v)) := by
  rcases e with h | a
  · simp only [filtO, pkinitFiltGameK, pkinitGameK, PMF.map_comp]
    cases h with
    | newSession sid pid peer role =>
      simp only [realHonK, lazyKDF, modK_fields]
      split_ifs <;> simp only [PMF.pure_map] <;> rfl
    | getKey sid pid =>
      simp only [realHonK, PMF.pure_map]
      rfl
  · simp only [filtO, pkinitFiltGameK, pkinitGameK, PMF.map_comp]
    cases a with
    | idle => simp only [realAdvK, PMF.pure_map]; rfl
    | poll => simp only [realAdvK, PMF.pure_map]; rfl
    | kdf i => simp only [realAdvK, PMF.map_comp]; rfl
    | pubK q =>
      simp only [realAdvK, PMF.map_comp]
      by_cases hq : q = p
      · subst hq
        rcases hC with hC | ⟨kp, kp', hk, rfl, h1, -⟩
        · exact absurd rfl hC
        rw [ltKAt_of_some A _ q kp' (modK_ltK_self _ _ _), ltKAt_of_some A _ q kp hk]
        simp only [PMF.pure_map, Function.comp_apply, Prod.map_apply, id_eq, h1]
      · rw [ltKAt_modK_ne A s p q v hq, PMF.map_comp]
        rfl
    | pubC q =>
      simp only [realAdvK, PMF.map_comp]
      rw [ltCAt_modK, PMF.map_comp]
      rfl
    | corrupt q =>
      simp only [realAdvK]
      have hq : q ≠ p ∨ Pending s q = true := by
        by_cases hq : q = p
        · subst hq
          by_cases hP : Pending s q = true
          · exact Or.inr hP
          · rcases hC with hC | ⟨-, -, -, -, -, hS⟩
            · exact absurd ⟨rfl, by simpa using hP⟩ hC
            · exact absurd ⟨rfl, by simpa using hP⟩ hS
        · exact Or.inl hq
      rw [corruptK_modK_ne A s p q v hq, PMF.map_comp]
      rfl
    | asReq sid q t =>
      simp only [realAdvK]
      rw [asReqStep_modK A s p v _ t, PMF.map_comp]
      rfl
    | kdcRecv sid q t n1 n2 X σ =>
      simp only [realAdvK]
      have hq : (sid, q).2 ≠ p ∨ ¬ KdcGate s (sid, q) := by
        by_cases hq : q = p
        · subst hq
          refine Or.inr fun hg => ?_
          rcases hC with hC | ⟨-, -, -, -, -, hS⟩
          · exact hC ⟨rfl, hg⟩
          · exact hS ⟨rfl, hg⟩
        · exact Or.inl hq
      rw [kdcRecvK_modK_ne A _ true s p v _ t n1 n2 X σ hq, PMF.map_comp]
      rfl
    | cliRecv sid pid Y σ ct =>
      simp only [realAdvK]
      have hq : ¬ CliGate s (sid, pid) p ∨
          ∃ kp kp', s.ltK p = some kp ∧ v = some kp' ∧ kp.1 = kp'.1 := by
        rcases hC with hC | ⟨kp, kp', hk, hv, h1, -⟩
        · exact Or.inl hC
        · exact Or.inr ⟨kp, kp', hk, hv, h1⟩
      rw [cliRecvK_modK A _ true s p v _ Y σ ct hq, PMF.map_comp]
      rfl

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] in
/-- The first use of the client key pair of `p` draws its key coins. -/
theorem ltCAt_none {T : Type} (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId)
    (hk : s.ltC p = none) :
    ltCAt A s p = (PMF.uniformFintype A.sigC.KR).bind fun kr =>
      ltCAt A (modC p (some (A.sigC.keygen kr)) s) p := by
  unfold ltCAt
  rw [hk]
  simp only [modC, Function.update_self, PSigScheme.keyDist, PMF.map_comp]
  rw [PMF.map]
  rfl

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] in
/-- The first use of the KDC key pair of `p` draws its key coins. -/
theorem ltKAt_none {T : Type} (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId)
    (hk : s.ltK p = none) :
    ltKAt A s p = (PMF.uniformFintype A.sigK.KR).bind fun kr =>
      ltKAt A (modK p (some (A.sigK.keygen kr)) s) p := by
  unfold ltKAt
  rw [hk]
  simp only [modK, Function.update_self, PSigScheme.keyDist, PMF.map_comp]
  rw [PMF.map]
  rfl

/-- **The client key pair of `p` drawn at its first use.** At an event that reads the client
key pair of `p`, from a state without one, the step is the draw of the key coins followed by the
step from the state with the key pair of the coins in place. -/
theorem filtO_triggerC (s : PRSt S W N Tm M VK SK Sec) (p : PartyId) (e : POEv W N Tm M Sig Ct)
    (hk : s.ltC p = none) (he : TrigC p s e) :
    filtO A s e = (PMF.uniformFintype A.sigC.KR).bind fun kr =>
      filtO A (modC p (some (A.sigC.keygen kr)) s) e := by
  rcases e with h | a
  · exact he.elim
  simp only [filtO, pkinitFiltGameK, pkinitGameK]
  cases a with
  | pubC q =>
    obtain rfl : q = p := he
    simp only [realAdvK]
    rw [ltCAt_none A s q hk]
    simp only [PMF.map_bind]
  | corrupt q =>
    obtain ⟨rfl, hP⟩ := he
    simp only [realAdvK, corruptK, pending_modC, hP, Bool.false_eq_true, ↓reduceIte]
    rw [ltCAt_none A s q hk]
    simp only [PMF.bind_bind, PMF.map_bind]
  | asReq sid q t =>
    obtain ⟨rfl, r, hr, h1, h2, h3⟩ := he
    simp only [realAdvK, asReqStep, modC_fields, hr, h1, h2, h3, Option.isNone_none, and_self,
      ↓reduceIte]
    rw [ltCAt_none A s _ hk]
    simp only [PMF.bind_bind, PMF.map_bind]
  | kdcRecv sid pid t n1 n2 X σ =>
    obtain ⟨r, hr, h1, h2, h3, rfl⟩ := he
    simp only [realAdvK, kdcRecvK, kdcCheck, modC_fields, hr, h1, h2, h3, Option.isNone_none,
      and_self, ↓reduceIte]
    rw [ltCAt_none A s _ hk]
    simp only [PMF.bind_bind, PMF.map_bind, PMF.bind_map]
  | _ => exact he.elim

/-- **The KDC key pair of `p` drawn at its first use.** At an event that reads the KDC key pair
of `p`, from a state without one, the step is the draw of the key coins followed by the step
from the state with the key pair of the coins in place. -/
theorem filtO_triggerK (s : PRSt S W N Tm M VK SK Sec) (p : PartyId) (e : POEv W N Tm M Sig Ct)
    (hk : s.ltK p = none) (he : TrigK p s e) :
    filtO A s e = (PMF.uniformFintype A.sigK.KR).bind fun kr =>
      filtO A (modK p (some (A.sigK.keygen kr)) s) e := by
  rcases e with h | a
  · exact he.elim
  simp only [filtO, pkinitFiltGameK, pkinitGameK]
  cases a with
  | pubK q =>
    obtain rfl : q = p := he
    simp only [realAdvK]
    rw [ltKAt_none A s q hk]
    simp only [PMF.map_bind]
  | corrupt q =>
    obtain ⟨rfl, hP⟩ := he
    simp only [realAdvK, corruptK, pending_modK, hP, Bool.false_eq_true, ↓reduceIte]
    simp only [ltCAt_modK, PMF.bind_map, PMF.map_bind]
    rw [PMF.bind_comm]
    refine PMF.bind_congr_support _ _ _ fun c hc => ?_
    have hc' : c.2.ltK q = none := by rw [(ltCAt_support A s q c hc).1]; exact hk
    rw [ltKAt_none A _ q hc', PMF.map_bind, PMF.map_bind]
    rfl
  | kdcRecv sid q t n1 n2 X σ =>
    obtain ⟨rfl, r, hr, h1, h2, h3⟩ := he
    simp only [realAdvK, kdcRecvK, modK_fields, hr, h1, h2, h3, Option.isNone_none, and_self,
      ↓reduceIte]
    simp only [kdcCheck_modK, PMF.bind_map, PMF.map_bind]
    rw [PMF.bind_comm]
    refine PMF.bind_congr_support _ _ _ fun c hc => ?_
    have hc' : c.2.ltK (sid, q).2 = none := by
      simp only [kdcCheck, PMF.support_map, Set.mem_image] at hc
      obtain ⟨l, hl, rfl⟩ := hc
      rw [(ltCAt_support A s _ l hl).1]
      exact hk
    rw [ltKAt_none A _ _ hc', PMF.bind_bind]
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, PMF.map_bind]
  | cliRecv sid pid Y σ ct =>
    obtain ⟨r, c, hr, hc, h1, h2, rfl⟩ := he
    obtain ⟨xs, n1, n2, rq⟩ := c
    simp only [realAdvK, cliRecvK, modK_fields, hr, hc, h1, h2, Option.isNone_none, and_self,
      ↓reduceIte]
    rw [ltKAt_none A s _ hk]
    simp only [PMF.bind_bind, PMF.map_bind]
  | _ => exact he.elim

end Filt

end CatCrypt.Crypto.PKINIT
