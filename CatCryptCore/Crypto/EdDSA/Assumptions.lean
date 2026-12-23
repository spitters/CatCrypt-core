/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Advantage
public import CatCryptCore.Examples.SchnorrSigma

/-!
# EdDSA Security Assumptions (RFC 8032)

This file defines the parameters and security assumptions for EdDSA
(Edwards-curve Digital Signature Algorithm), which includes Ed25519
and Ed448 as concrete instantiations.

## Group Model

EdDSA uses an elliptic curve group in additive notation. We model this
via the existing `GroupParam` (multiplicative notation) from `Schnorr.lean`,
which is algebraically isomorphic. The correspondence is:
- `exp(s)` = scalar multiplication `s * G` (base point)
- `groupExp(P, s)` = scalar multiplication `s * P`
- `groupMul(P, Q)` = point addition `P + Q`
- `scalarAdd(a, b)` = scalar addition `a + b mod order`

## DLP Assumption

The discrete logarithm problem (DLP) for the curve group:
given `pk = exp(sk)`, find `sk`.

## References

* RFC 8032 -- Edwards-Curve Digital Signature Algorithm (EdDSA)
* [Bernstein et al. -- High-speed high-security signatures, 2012]

**0 axioms**, **0 sorries**.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.EdDSA

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Examples.Schnorr
open scoped ENNReal

/-! ## EdDSA Parameters -/

/-- Abstract EdDSA parameters, extending GroupParam with EdDSA-specific fields.

    EdDSA is parameterized by:
    - An elliptic curve group (via GroupParam)
    - A message type
    - A hash function (modeled abstractly)
    - A cofactor (8 for Ed25519, 4 for Ed448)

    The hash function H is used for:
    1. Deterministic nonce generation: r = H(h_b..h_2b-1 || M)
    2. Challenge computation: e = H(R || pk || M)

    In the abstract model, we separate these two hash roles. -/
structure EdDSAParams where
  /-- Underlying cyclic group (elliptic curve) -/
  gp : GroupParam
  /-- Message type -/
  Msg : Type
  /-- Deterministic nonce derivation from secret key material and message.
      Models H(h_b..h_2b-1 || M) mod order, where h is the expanded
      secret key (RFC 8032, Section 5.1.6, step 2). -/
  nonceHash : gp.Scalar → Msg → gp.Scalar
  /-- Challenge hash: H(R || pk || M) mod order.
      Models the Fiat-Shamir challenge derived from the commitment R,
      public key pk, and message M (RFC 8032, Section 5.1.6, step 4). -/
  challengeHash : gp.G → gp.G → Msg → gp.Scalar
  /-- Cofactor of the curve (8 for Ed25519, 4 for Ed448).
      Used in verification to handle the torsion subgroup. -/
  cofactor : ℕ
  /-- Cofactor scalar (cofactor embedded in Scalar) -/
  cofactorScalar : gp.Scalar
  /-- Decidable equality for messages -/
  [decMsg : DecidableEq Msg]
  /-- Messages are inhabited -/
  [inhabMsg : Inhabited Msg]
  /-- Messages are nonempty -/
  [neMsg : Nonempty Msg]

attribute [instance] EdDSAParams.decMsg EdDSAParams.inhabMsg EdDSAParams.neMsg

/-! ## Key Types -/

/-- EdDSA key pair: secret scalar and public point. -/
structure EdDSAKeyPair (P : EdDSAParams) where
  /-- Secret key (random scalar) -/
  sk : P.gp.Scalar
  /-- Public key: pk = exp(sk) = sk * G -/
  pk : P.gp.G

/-- EdDSA signature: commitment point R and response scalar S. -/
structure EdDSASignature (P : EdDSAParams) where
  /-- Commitment point R = exp(r) = r * G -/
  R : P.gp.G
  /-- Response scalar S = r + e * sk (mod order) -/
  S : P.gp.Scalar

/-! ## DLP Assumption -/

/-- DLP adversary: given a group element (public key), find its discrete log. -/
structure DLP_Adversary (P : EdDSAParams) where
  /-- Adversary: given pk = exp(sk), output candidate sk -/
  run : P.gp.G → SPComp P.gp.Scalar

/-- DLP game: adversary wins if it finds the discrete log.

    1. Sample random secret scalar sk
    2. Compute pk = exp(sk)
    3. Give pk to adversary, receive candidate w
    4. Check if exp(w) = pk -/
noncomputable def DLP_Game (P : EdDSAParams) (A : DLP_Adversary P) : SPComp Bool := do
  let sk ← SPComp.sample P.gp.Scalar
  let pk := P.gp.exp sk
  let w ← A.run pk
  SPComp.pure (decide (P.gp.exp w = pk))

/-- DLP advantage: probability of solving the discrete log problem. -/
noncomputable def DLP_Advantage (P : EdDSAParams) (A : DLP_Adversary P) : ℝ≥0∞ :=
  Advantage (DLP_Game P A) (SPComp.pure false)

/-! ## ROM Hash Security -/

/-- Random oracle security for the challenge hash.

    In the ROM, the challenge hash is modeled as a random oracle.
    This captures the property that the adversary's hash queries
    give independent uniformly random challenges. -/
structure ROMParams (P : EdDSAParams) where
  /-- Number of hash queries the adversary makes -/
  q_H : ℕ

end CatCrypt.Crypto.EdDSA
