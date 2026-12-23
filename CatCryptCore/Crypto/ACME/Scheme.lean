/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Signatures.EUFCMA

/-!
# ACME Certificate Issuance and its Forgery Game (RFC 8555)

ACME (Automatic Certificate Management Environment) automates the issuance of
X.509 certificates; it is the protocol of Let's Encrypt and other automated
certificate authorities.

## Model

A certificate for domain `d` and subject key `k` is a CA signature on `(d, k)`
under the CA signature scheme `ca`. Requests of an ACME account are signed
with the account key under the account signature scheme `acct` (RFC 8555 §6.2,
JWS-signed requests). The game samples inside it the CA key pair and the key
pair of the honest account, which controls every domain and holds a valid
authorization for each of them; the adversary controls no domain. The
adversary receives both public keys and queries the issuance oracle
`acmeOracle`:

* `honest d k` — the domain controller orders a certificate for `(d, k)` under
  its account: it signs the order with its account key, answers the challenge
  and the CA issues the certificate. The adversary sees the account signature
  and the certificate.
* `finalize d k σ` — a finalize request for `(d, k)` that claims the honest
  account, with account signature `σ`. The account holds a valid authorization
  for `d`, so the CA issues the certificate exactly when `σ` verifies under the
  honest account key (RFC 8555 §7.4).
* `order d k t` — an order for `(d, k)` from an account of the adversary. The CA
  samples a fresh challenge token, which reaches only the controller of `d`;
  the CA issues the certificate exactly when the response `t` equals the token.

The adversary wins (`acmeForgeGame`) with a candidate certificate for `(d, k)`
that verifies under the CA public key although the domain controller never
ordered `(d, k)`. Each query records one `ACMEEvent`, from which the game reads
the messages ordered by the domain controller.

`acmeVerifyReal` and `acmeVerifyIdeal` are the relying party that accepts
every certificate verifying under the CA key, and the ideal one that accepts
only certificates the domain controller ordered; they differ only on a
forgery.

## Main definitions

* `ACMEQuery`, `ACMEAnswer`, `ACMEEvent` — oracle queries, answers and records
* `acmeOracle` — the issuance oracle
* `ACMEAdversary`, `acmeRun`, `acmeForgeGame`, `acmeForgeAdvantage`
* `ACMEQuery.orderCost` — the cost of a query for `QueryCostLe`: the number of
  `order` queries of a program, bounding the token-guessing term
* `acmeVerifyReal`, `acmeVerifyIdeal` — the relying-party game pair

## References

* RFC 8555 — Automatic Certificate Management Environment (ACME)
* Bhargavan, Bichhawat, Hosseyni, Kuchta, Lipp, Maffei —
  DY* analysis of ACME, CCS 2021
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.ACME.Scheme

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Signatures
open scoped ENNReal

variable {D K T CPK CSK Cert APK ASK ASig : Type}

/-! ## Queries, answers and records -/

/-- Queries to the issuance oracle. -/
inductive ACMEQuery (D K T ASig : Type) where
  /-- The domain controller orders a certificate for `(d, k)` under its account. -/
  | honest (d : D) (k : K)
  /-- A finalize request for `(d, k)` claiming the honest account, with account
      signature `σ`. -/
  | finalize (d : D) (k : K) (σ : ASig)
  /-- An order for `(d, k)` from an account of the adversary, with challenge
      response `t`. -/
  | order (d : D) (k : K) (t : T)

/-- Answers of the issuance oracle: the account signature of an honest order and
    the issued certificate, each when present. -/
abbrev ACMEAnswer (ASig Cert : Type) := Option ASig × Option Cert

/-- The record of one oracle query. -/
inductive ACMEEvent (D K Cert ASig : Type) where
  /-- The domain controller ordered `m`, signed it with `σ` and received `c`. -/
  | honest (m : D × K) (σ : ASig) (c : Cert)
  /-- A finalize request for `m` with account signature `σ`, and the issued
      certificate when the CA issued one. -/
  | finalize (m : D × K) (σ : ASig) (c : Option Cert)
  /-- An order of the adversary for `m`, whether its response matched the token,
      and the issued certificate when the CA issued one. -/
  | order (m : D × K) (hit : Bool) (c : Option Cert)

namespace ACMEEvent

/-- The message ordered by the domain controller in this query. -/
def honestMsgs : ACMEEvent D K Cert ASig → List (D × K)
  | .honest m _ _ => [m]
  | _ => []

/-- The account signature produced by the domain controller in this query. -/
def acctPairs : ACMEEvent D K Cert ASig → List ((D × K) × ASig)
  | .honest m σ _ => [(m, σ)]
  | _ => []

/-- The finalize request submitted in this query. -/
def submitted : ACMEEvent D K Cert ASig → List ((D × K) × ASig)
  | .finalize m σ _ => [(m, σ)]
  | _ => []

/-- The certificate signed by the CA in this query, read under the verification
    `verifyA` of the honest account: a finalize request contributes only when
    its signature verifies and an order only when its response hit the token. -/
def caPairs (verifyA : D × K → ASig → Bool) : ACMEEvent D K Cert ASig → List ((D × K) × Cert)
  | .honest m _ c => [(m, c)]
  | .finalize m σ c => if verifyA m σ then c.toList.map (m, ·) else []
  | .order m hit c => if hit then c.toList.map (m, ·) else []

/-- The response of an adversarial order matched the challenge token. -/
def hitOf : ACMEEvent D K Cert ASig → Bool
  | .order _ hit _ => hit
  | _ => false

end ACMEEvent

/-- Cost of a query for the token-guessing term: one per `order` query. -/
def ACMEQuery.orderCost : ACMEQuery D K T ASig → ℕ
  | .order _ _ _ => 1
  | _ => 0

/-! ## Issuance oracle -/

/-- The issuance oracle under CA secret key `csk` and honest account key pair
    `(hpk, hsk)`, recording one `ACMEEvent` per query. -/
noncomputable def acmeOracle [Fintype T] [Nonempty T] [DecidableEq T]
    (ca : SigScheme (D × K) CPK CSK Cert) (acct : SigScheme (D × K) APK ASK ASig)
    (csk : CSK) (hpk : APK) (hsk : ASK) :
    ACMEQuery D K T ASig → SPComp (ACMEAnswer ASig Cert × List (ACMEEvent D K Cert ASig))
  | .honest d k =>
      SPComp.bind (acct.sign hsk (d, k)) fun σ =>
      SPComp.bind (ca.sign csk (d, k)) fun c =>
      SPComp.pure ((some σ, some c), [.honest (d, k) σ c])
  | .finalize d k σ =>
      if acct.verify hpk (d, k) σ then
        SPComp.bind (ca.sign csk (d, k)) fun c =>
        SPComp.pure ((none, some c), [.finalize (d, k) σ (some c)])
      else SPComp.pure ((none, none), [.finalize (d, k) σ none])
  | .order d k t =>
      SPComp.bind (SPComp.sample T) fun t₀ =>
      if t = t₀ then
        SPComp.bind (ca.sign csk (d, k)) fun c =>
        SPComp.pure ((none, some c), [.order (d, k) true (some c)])
      else SPComp.pure ((none, none), [.order (d, k) false none])

/-! ## Forgery game -/

/-- ACME forgery adversary: on the CA and honest-account public keys, an oracle
    program over the issuance oracle that outputs a candidate certificate
    `((d, k), c)`. -/
structure ACMEAdversary (D K T CPK APK ASig Cert : Type) : Type 1 where
  /-- The adversary's program on the public keys. -/
  run : CPK × APK → OracleProg (ACMEQuery D K T ASig) (ACMEAnswer ASig Cert) ((D × K) × Cert)

/-- Outcome of the forgery experiment: both public keys, the candidate and the
    records of all queries. -/
structure ACMERecord (D K CPK APK Cert ASig : Type) where
  /-- CA public key. -/
  cpk : CPK
  /-- Public key of the honest account. -/
  apk : APK
  /-- The adversary's candidate certificate. -/
  cand : (D × K) × Cert
  /-- Records of the oracle queries, in query order. -/
  log : List (ACMEEvent D K Cert ASig)

/-- The forgery experiment: sample the CA key pair and the honest account key
    pair, and run the adversary against the issuance oracle. -/
noncomputable def acmeRun [Fintype T] [Nonempty T] [DecidableEq T]
    (ca : SigScheme (D × K) CPK CSK Cert) (acct : SigScheme (D × K) APK ASK ASig)
    (A : ACMEAdversary D K T CPK APK ASig Cert) : SPComp (ACMERecord D K CPK APK Cert ASig) :=
  SPComp.bind ca.keygen fun cks =>
  SPComp.bind acct.keygen fun aks =>
  SPComp.bind ((A.run (cks.1, aks.1)).runWith (acmeOracle ca acct cks.2 aks.1 aks.2)) fun out =>
  SPComp.pure ⟨cks.1, aks.1, out.1, out.2⟩

/-- The candidate certificate verifies under the CA public key. -/
def acmeCertAccept (ca : SigScheme (D × K) CPK CSK Cert)
    (r : ACMERecord D K CPK APK Cert ASig) : Bool :=
  ca.verify r.cpk r.cand.1 r.cand.2

/-- The domain controller ordered the candidate's `(domain, key)`. -/
def acmeIssued [DecidableEq D] [DecidableEq K] (r : ACMERecord D K CPK APK Cert ASig) : Bool :=
  (r.log.flatMap ACMEEvent.honestMsgs).contains r.cand.1

/-- ACME forgery game: the candidate certificate verifies for a `(domain, key)`
    that the domain controller never ordered. -/
noncomputable def acmeForgeGame [Fintype T] [Nonempty T] [DecidableEq T] [DecidableEq D]
    [DecidableEq K] (ca : SigScheme (D × K) CPK CSK Cert) (acct : SigScheme (D × K) APK ASK ASig)
    (A : ACMEAdversary D K T CPK APK ASig Cert) : SPComp Bool :=
  SPComp.bind (acmeRun ca acct A) fun r => SPComp.pure (acmeCertAccept ca r && !acmeIssued r)

/-- ACME forgery advantage. -/
noncomputable def acmeForgeAdvantage [Fintype T] [Nonempty T] [DecidableEq T] [DecidableEq D]
    [DecidableEq K] (ca : SigScheme (D × K) CPK CSK Cert) (acct : SigScheme (D × K) APK ASK ASig)
    (A : ACMEAdversary D K T CPK APK ASig Cert) : ℝ≥0∞ :=
  prTrue (acmeForgeGame ca acct A) Heap.empty

/-! ## Relying-party game pair -/

/-- Real relying party: run the forgery experiment and accept the candidate when
    it verifies under the CA public key. -/
noncomputable def acmeVerifyReal [Fintype T] [Nonempty T] [DecidableEq T]
    (ca : SigScheme (D × K) CPK CSK Cert) (acct : SigScheme (D × K) APK ASK ASig)
    (A : ACMEAdversary D K T CPK APK ASig Cert) (_ : Unit) : SPComp Bool :=
  SPComp.bind (acmeRun ca acct A) fun r => SPComp.pure (acmeCertAccept ca r)

/-- Ideal relying party (the ideal CA functionality): accept only certificates
    for a `(domain, key)` that the domain controller ordered. -/
noncomputable def acmeVerifyIdeal [Fintype T] [Nonempty T] [DecidableEq T] [DecidableEq D]
    [DecidableEq K] (ca : SigScheme (D × K) CPK CSK Cert) (acct : SigScheme (D × K) APK ASK ASig)
    (A : ACMEAdversary D K T CPK APK ASig Cert) (_ : Unit) : SPComp Bool :=
  SPComp.bind (acmeRun ca acct A) fun r => SPComp.pure (acmeCertAccept ca r && acmeIssued r)

end CatCrypt.Crypto.ACME.Scheme
