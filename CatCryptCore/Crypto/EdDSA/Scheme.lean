/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.EdDSA.Assumptions

/-!
# EdDSA Signature Scheme (RFC 8032)

This file defines the EdDSA key generation, signing, and verification
algorithms following RFC 8032.

## Construction

### Key Generation (RFC 8032, Section 5.1.5)
1. Sample random scalar sk
2. Compute pk = sk * G (scalar multiplication of base point)

### Signing (RFC 8032, Section 5.1.6)
1. Compute deterministic nonce: r = H(h_b..h_2b-1 || M) mod order
2. Compute commitment: R = r * G
3. Compute challenge: e = H(R || pk || M) mod order
4. Compute response: S = r + e * sk mod order
5. Return signature (R, S)

### Verification (RFC 8032, Section 5.1.7)
Check: cofactor * S * G = cofactor * (R + e * pk)
where e = H(R || pk || M)

## Correctness

The verification equation holds because:
  cofactor * S * G = cofactor * (r + e*sk) * G
                   = cofactor * (r*G + e*sk*G)
                   = cofactor * (R + e*pk)

## References

* RFC 8032 -- Edwards-Curve Digital Signature Algorithm (EdDSA)

**0 axioms**, **0 sorries**.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.EdDSA.Scheme

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Examples.Schnorr
open CatCrypt.Crypto.EdDSA
open scoped ENNReal

/-! ## Key Generation -/

/-- EdDSA key generation.

    1. Sample random secret scalar sk
    2. Compute public key pk = exp(sk) = sk * G
    3. Return key pair (sk, pk) -/
noncomputable def eddsa_keygen (P : EdDSAParams) : SPComp (EdDSAKeyPair P) := do
  let sk ← SPComp.sample P.gp.Scalar
  let pk := P.gp.exp sk
  SPComp.pure { sk := sk, pk := pk }

/-! ## Signing -/

/-- EdDSA signing algorithm (deterministic, RFC 8032).

    Given secret key sk and message M:
    1. r = nonceHash(sk, M)      -- deterministic nonce
    2. R = exp(r) = r * G        -- commitment point
    3. e = challengeHash(R, pk, M) -- Fiat-Shamir challenge
    4. S = r + e * sk (mod order)  -- response scalar
    5. Return (R, S) -/
noncomputable def eddsa_sign (P : EdDSAParams) (kp : EdDSAKeyPair P)
    (msg : P.Msg) : EdDSASignature P :=
  let r := P.nonceHash kp.sk msg
  let bigR := P.gp.exp r
  let e := P.challengeHash bigR kp.pk msg
  let bigS := P.gp.scalarAdd r (P.gp.scalarMul e kp.sk)
  { R := bigR, S := bigS }

/-! ## Verification -/

/-- EdDSA verification (cofactored, RFC 8032).

    Check: cofactor * S * G = cofactor * (R + e * pk)
    i.e., groupExp(exp(S), cofactor) = groupExp(groupMul(R, groupExp(pk, e)), cofactor)

    Using `GroupParam` multiplicative notation:
    - `exp(S)` corresponds to `S * G`
    - `groupExp(_, cofactor)` corresponds to cofactor multiplication
    - `groupMul(R, groupExp(pk, e))` corresponds to `R + e * pk` -/
def eddsa_verify (P : EdDSAParams) (pk : P.gp.G)
    (msg : P.Msg) (sig : EdDSASignature P) : Bool :=
  let e := P.challengeHash sig.R pk msg
  let lhs := P.gp.groupExp (P.gp.exp sig.S) P.cofactorScalar
  let rhs := P.gp.groupExp (P.gp.groupMul sig.R (P.gp.groupExp pk e)) P.cofactorScalar
  decide (lhs = rhs)

/-! ## Correctness -/

/-- EdDSA correctness: a signature produced by `sign` verifies.

    Proof sketch:
      S = r + e * sk, so
      exp(S) = exp(r + e*sk)
             = groupMul(exp(r), exp(e*sk))  [by exp_add]
             = groupMul(R, groupExp(exp(sk), e))  [by groupExp_exp]
             = groupMul(R, groupExp(pk, e))

    Therefore cofactor * exp(S) = cofactor * (R + e*pk). -/
theorem eddsa_correctness (P : EdDSAParams) (kp : EdDSAKeyPair P)
    (hkp : kp.pk = P.gp.exp kp.sk)
    (msg : P.Msg) :
    eddsa_verify P kp.pk msg (eddsa_sign P kp msg) = true := by
  -- Rewrite pk to exp(sk) everywhere so both sides are in terms of sk
  simp only [eddsa_verify, eddsa_sign, hkp]
  -- Goal now: decide (groupExp(exp(r + e*sk), c) = groupExp(groupMul(exp(r), groupExp(exp(sk), e)), c))
  -- exp(r + e*sk) = groupMul(exp(r), groupExp(exp(sk), e))
  rw [P.gp.exp_add, P.gp.groupExp_exp, P.gp.scalarMul_comm]
  exact decide_eq_true rfl

/-! ## Signing Oracle -/

/-- EdDSA signing oracle (SDistr-level).

    Wraps the deterministic signing algorithm into an SDistr computation.
    The oracle produces a signature distribution at the SDistr level. -/
noncomputable def eddsa_signOracle (P : EdDSAParams) (kp : EdDSAKeyPair P)
    (msg : P.Msg) : SDistr (EdDSASignature P) :=
  SDistr.pure (eddsa_sign P kp msg)

/-! ## EdDSA as Abstract Scheme -/

/-- Bundle of EdDSA scheme operations. -/
structure EdDSAScheme (P : EdDSAParams) where
  /-- Key generation -/
  kg : SPComp (EdDSAKeyPair P) := eddsa_keygen P
  /-- Signing (deterministic) -/
  sgn : EdDSAKeyPair P → P.Msg → EdDSASignature P := eddsa_sign P
  /-- Verification -/
  vfy : P.gp.G → P.Msg → EdDSASignature P → Bool := eddsa_verify P

/-- Canonical EdDSA scheme instance. -/
noncomputable def eddsaScheme (P : EdDSAParams) : EdDSAScheme P := {}

end CatCrypt.Crypto.EdDSA.Scheme
