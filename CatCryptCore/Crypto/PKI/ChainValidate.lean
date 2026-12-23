/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors

@canonical_parametric
-/
module

public import CatCryptCore.Crypto.PKI.X509Chain
public import CatCryptCore.Crypto.PKI.X509Verify


@[expose] public section
set_option autoImplicit false

/-!
# RFC 5280 certificate-chain (path) validator

This module is the multi-certificate counterpart to `X509Verify.lean`, which
checks one certificate's signature. It implements the RFC 5280 §6.1
certification-path validation steps listed below over a list of `ChainCert`s
ordered leaf first, against a supplied trust anchor (the root CA public key and
the root's subject DN) and a validation time.

For each link `cert[i]` (issued by `cert[i+1]`, or by the trust anchor for the
last certificate) the validator checks:

* Signature (RFC 5280 §6.1.3 (a)(1)): `eddsa_verify` accepts `cert[i].tbsDER`
  under the issuer's public key, through the same `X509EdDSACodec` as
  single-certificate verification. The issuer key of `cert[i]` is the subject
  key of `cert[i+1]` decoded by the codec, or the trust-anchor key for the top
  certificate.
* Name chaining (§6.1.3 (a)(4)): `cert[i].issuerDER = issuer.subjectDER`.
* Validity window (§6.1.3 (a)(2)): `notBefore ≤ time ≤ notAfter`.
* Basic Constraints (§6.1.4 (k), (l), §4.2.1.9): every issuer in the path has
  `cA = true`, and the number of intermediates below it is at most its
  `pathLenConstraint`.
* Key Usage (§4.2.1.3): an issuer that asserts Key Usage asserts `keyCertSign`
  (bit 5).
* Extended Key Usage (§4.2.1.12): if the leaf asserts EKU, it contains the
  required purpose; absent EKU is unrestricted.
* Extensions (§4.2): every critical extension is Basic Constraints, Key Usage or
  Extended Key Usage, and no extension OID occurs twice
  (`validatePathAux_rejects_unknown_critical`,
  `validatePathAux_rejects_duplicate_ext`).

The chain is accepted iff every link's signature verifies and every structural
constraint holds. The theorem `linkSig_of_validatePathAux` of `ChainForgery.lean`
states that acceptance implies that `eddsa_verify` accepts every link.

The validator does not check revocation (§6.3), policies (§6.1.2 (a),
§6.1.4 (b)–(j)) or name constraints (§4.2.1.10), and handles Ed25519 links only.

## The codec is a parameter (`@canonical_parametric`)

The byte-to-group decoding (issuer key recovery, `tbsCertificate` message
embedding, signature decoding) is the explicit parameter `X509EdDSACodec P`, and
the theorems hold for every value of it.
-/

namespace CatCrypt.Crypto.PKI.ChainValidate

open CatCrypt.Crypto.PKI.Der
open CatCrypt.Crypto.PKI.X509
open CatCrypt.Crypto.PKI.X509Chain
open CatCrypt.Crypto.PKI.X509Verify
open CatCrypt.Crypto.EdDSA
open CatCrypt.Crypto.EdDSA.Scheme

/-! ## Per-link structural checks -/

/-- Key Usage bit 5 (`keyCertSign`) test on a recovered KU BIT STRING contents
`[unusedBits, byte0, ...]`. Bit 5 of the first content byte (MSB-first numbering
of RFC 5280 §4.2.1.3) is mask `0x04`. -/
def assertsKeyCertSign : List UInt8 → Bool
  | _ :: b0 :: _ => (b0 &&& 0x04) != 0
  | _ => false

/-- An issuer is permitted to sign certificates: its Basic Constraints must be
present with `cA = true`, and if it asserts Key Usage it must include
`keyCertSign` (RFC 5280 §4.2.1.9, §4.2.1.3). -/
def issuerCanSign (c : ChainCert) : Bool :=
  (match c.bc with
   | some bc => bc.isCA
   | none => false) &&
  (match c.keyUsage with
   | some ku => assertsKeyCertSign ku
   | none => true)

/-- The `pathLenConstraint` budget: `remaining` non-self-issued intermediates
will still follow this issuer; if the issuer sets a `pathLen`, it must be ≥
`remaining` (RFC 5280 §6.1.4 (m)). -/
def pathLenOk (c : ChainCert) (remaining : Nat) : Bool :=
  match c.bc with
  | some bc => (match bc.pathLen with
                | some n => remaining ≤ n
                | none => true)
  | none => false

/-- The leaf's Extended Key Usage admits a required purpose: absent EKU is
unrestricted (RFC 5280 §4.2.1.12); present EKU must contain `purpose`. -/
def ekuAdmits (c : ChainCert) (purpose : List UInt8) : Bool :=
  match c.extKeyUsage with
  | none => true
  | some purposes => purposes.contains purpose

/-- Validity-window check: `notBefore ≤ time ≤ notAfter` (RFC 5280 §6.1.3 (a)(2)). -/
def validAt (c : ChainCert) (time : Nat) : Bool :=
  c.notBefore ≤ time && time ≤ c.notAfter

/-- The extension OIDs the validator interprets: Basic Constraints, Key Usage
and Extended Key Usage. -/
def recognisedExtOid (oid : List UInt8) : Bool :=
  oid == oidBasicConstraints || oid == oidKeyUsage || oid == oidExtKeyUsage

/-- Every critical extension of the certificate has a recognised OID (RFC 5280
§4.2: a certificate-using system must reject a certificate with a critical
extension it does not recognise). -/
def criticalExtsRecognised (c : ChainCert) : Bool :=
  c.exts.all (fun e => !e.critical || recognisedExtOid e.oid)

/-- No extension OID occurs twice in the certificate (RFC 5280 §4.2: a
certificate must not include more than one instance of an extension). -/
def extOidsDistinct (c : ChainCert) : Bool :=
  decide (c.exts.map RawExtension.oid).Nodup

/-- The per-certificate extension check of RFC 5280 §4.2: critical extensions are
recognised and extension OIDs are pairwise distinct. -/
def extsOk (c : ChainCert) : Bool :=
  criticalExtsRecognised c && extOidsDistinct c

/-! ## Per-link signature check -/

/-- One certification-path link: `subject` (the certificate being validated) is
signed by `issuerPk` over `subject.base.tbsDER`, checked with `eddsa_verify`
through the codec. It is the single-certificate check `verifyCertificate` with
the issuer key supplied by the link above instead of out of band. Returns `true`
iff the certificate is Ed25519-well-formed and `eddsa_verify` accepts. -/
def linkSigVerifies (P : EdDSAParams) (codec : X509EdDSACodec P)
    (issuerPk : P.gp.G) (subject : ChainCert) : Bool :=
  X509.isEd25519CertWellFormed subject.base &&
    eddsa_verify P issuerPk (codec.toMsg subject.base.tbsDER)
      (codec.toSig subject.base.signature)

/-! ## Trust anchor -/

/-- A trust anchor: the root CA's Ed25519 public key (the verifier key for the
top-most certificate in the path) and the root's subject DN (verbatim `Name`
DER) so the top cert's `issuer` can be name-chained to it (RFC 5280 §6.1.1). -/
structure TrustAnchor (P : EdDSAParams) where
  /-- The trust anchor's Ed25519 public key. -/
  pk : P.gp.G
  /-- The trust anchor's subject `Name` DER (the expected issuer of the top
  cert). -/
  subjectDER : List UInt8

/-- The issuer public key contributed by a CA cert to the link below it: the
codec decodes the cert's recovered subject public key octets into a group
element. Only the certificates above the leaf contribute issuer keys. -/
def subjectKeyOf (P : EdDSAParams) (codec : X509EdDSACodec P) (c : ChainCert) : P.gp.G :=
  codec.subjectPk c.base.subjectPublicKey

/-! ## The path validator -/

/-- Validate a leaf-first certification path against a trust anchor at `time`,
requiring `requiredEKU` of the leaf.

The list runs `[leaf, intermediate₁, …, topIntermediate]`; each `chain[i]` is
issued (signed) by `chain[i+1]`, whose subject key the codec decodes, and the
last certificate is issued by the trust `anchor`. The recursion takes the head,
checks it against the next certificate (its issuer), or against the anchor when
it is the last certificate, and recurses on the tail. Acceptance is the
conjunction of every link's signature check and every structural constraint.

Constraints per RFC 5280 §4.2, §6.1.3 and §6.1.4:
* `linkSigVerifies`: `eddsa_verify` accepts the certificate under its issuer's
  key;
* name chaining `cert.issuerDER = issuer.subjectDER`;
* `validAt`: the validation time is within the certificate's validity window;
* `ekuAdmits`: the leaf's EKU admits `requiredEKU`;
* `extsOk`: critical extensions are recognised and extension OIDs are distinct;
* every issuer (each `next`) is a CA permitted to sign (`issuerCanSign`) within
  its `pathLenConstraint` budget. -/
def validatePathAux (P : EdDSAParams) (codec : X509EdDSACodec P)
    (anchor : TrustAnchor P) (time : Nat) (requiredEKU : List UInt8) :
    Bool → List ChainCert → Bool
  | _isLeaf, [] => false  -- empty chain: nothing to validate
  | isLeaf, [top] =>
    -- top cert: issued directly by the trust anchor
    linkSigVerifies P codec anchor.pk top &&
    (top.issuerDER == anchor.subjectDER) &&
    validAt top time &&
    (if isLeaf then ekuAdmits top requiredEKU else true) &&
    extsOk top
  | isLeaf, cert :: (rest@(next :: _)) =>
    -- `cert` signed by `next`; `next` must be a CA permitted to sign with a
    -- sufficient pathLen budget (`rest.length - 1` intermediates remain below
    -- `next` in the path). EKU is enforced on the leaf only.
    linkSigVerifies P codec (subjectKeyOf P codec next) cert &&
    (cert.issuerDER == next.subjectDER) &&
    validAt cert time &&
    (if isLeaf then ekuAdmits cert requiredEKU else true) &&
    issuerCanSign next &&
    pathLenOk next (rest.length - 1) &&
    extsOk cert &&
    validatePathAux P codec anchor time requiredEKU false rest

/-- Validate a leaf-first certification path against a trust anchor. Entry point:
the first cert is the leaf (EKU-checked); see `validatePathAux`. -/
def validatePath (P : EdDSAParams) (codec : X509EdDSACodec P)
    (anchor : TrustAnchor P) (time : Nat) (requiredEKU : List UInt8)
    (chain : List ChainCert) : Bool :=
  validatePathAux P codec anchor time requiredEKU true chain

/-! ## RFC 5280 §4.2 extension rules -/

/-- Every certificate of a path accepted by `validatePathAux` passes the extension
check `extsOk`. -/
theorem extsOk_of_validatePathAux (P : EdDSAParams) (codec : X509EdDSACodec P)
    (anchor : TrustAnchor P) (time : Nat) (requiredEKU : List UInt8) :
    ∀ (isLeaf : Bool) (chain : List ChainCert),
      validatePathAux P codec anchor time requiredEKU isLeaf chain = true →
      ∀ c ∈ chain, extsOk c = true := by
  intro isLeaf chain
  induction isLeaf, chain using validatePathAux.induct with
  | case1 _isLeaf => intro h; simp [validatePathAux] at h
  | case2 _isLeaf top =>
    intro h c hc
    simp only [validatePathAux, Bool.and_eq_true] at h
    grind
  | case3 _isLeaf cert next tail ih =>
    intro h c hc
    simp only [validatePathAux, Bool.and_eq_true] at h
    grind

/-- The path validator rejects a path containing a certificate with a critical
extension whose OID is not Basic Constraints, Key Usage or Extended Key Usage
(RFC 5280 §4.2). -/
theorem validatePathAux_rejects_unknown_critical (P : EdDSAParams)
    (codec : X509EdDSACodec P) (anchor : TrustAnchor P) (time : Nat)
    (requiredEKU : List UInt8) (isLeaf : Bool) (chain : List ChainCert)
    (c : ChainCert) (hc : c ∈ chain) (e : RawExtension) (he : e ∈ c.exts)
    (hcrit : e.critical = true) (hunk : recognisedExtOid e.oid = false) :
    validatePathAux P codec anchor time requiredEKU isLeaf chain = false := by
  have hok : extsOk c = false := by
    grind [extsOk, criticalExtsRecognised, List.all_eq_true]
  grind [extsOk_of_validatePathAux]

/-- The path validator rejects a path containing a certificate in which two
extensions have the same OID (RFC 5280 §4.2). -/
theorem validatePathAux_rejects_duplicate_ext (P : EdDSAParams)
    (codec : X509EdDSACodec P) (anchor : TrustAnchor P) (time : Nat)
    (requiredEKU : List UInt8) (isLeaf : Bool) (chain : List ChainCert)
    (c : ChainCert) (hc : c ∈ chain)
    (hdup : ¬ (c.exts.map RawExtension.oid).Nodup) :
    validatePathAux P codec anchor time requiredEKU isLeaf chain = false := by
  have hok : extsOk c = false := by
    grind [extsOk, extOidsDistinct]
  grind [extsOk_of_validatePathAux]

end CatCrypt.Crypto.PKI.ChainValidate
