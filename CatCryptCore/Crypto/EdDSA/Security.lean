/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.EdDSA.Scheme
public import CatCryptCore.Crypto.ForkingLemma
public import CatCryptCore.Crypto.Signatures.EUFCMA

/-!
# EdDSA EUF-CMA Security

This file defines the EdDSA EUF-CMA game and proves the special-soundness
extraction step of the Pointcheval-Stern argument (`eddsa_extract_sk`).

## Extraction

From two valid signatures (R, S₁) and (R, S₂) with challenges e₁ ≠ e₂:
- S₁ = r + e₁ * sk
- S₂ = r + e₂ * sk
- sk = (S₁ - S₂) / (e₁ - e₂)

Here `challengeHash` and `nonceHash` are fixed functions, so this file states
no reduction to the discrete logarithm. With both hashes as random oracles, the
EUF-CMA bound by a discrete-logarithm reduction is `eddsa_rom_eufcma` in
`ROMGame.lean`.

## EUF-CMA game

`EDDSA_EUF_CMA_Advantage` is the generic `Signatures.eufcmaAdvantage` of
`UCWrapping.eddsaSigScheme`, whose verifier is `eddsa_verify`; the challenger
logs the signing queries and checks freshness against that log. The scheme
keeps its `UCWrapping` name, under which the F_SIG wrapping refers to it.

## References

* [Pointcheval, Stern -- Security Arguments for Digital Signatures, J. Cryptology 2000]
* [Bernstein et al. -- High-speed high-security signatures, 2012]
* RFC 8032 -- Edwards-Curve Digital Signature Algorithm-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.EdDSA.UCWrapping

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.EdDSA
open CatCrypt.Crypto.EdDSA.Scheme

/-! ## EdDSA as a Generic SigScheme -/

/-- EdDSA instantiated as a generic signature scheme.

    The signing algorithm is deterministic (RFC 8032), wrapped as `SPComp.pure`.
    The `verify` field is the cofactored RFC 8032 check `eddsa_verify`, so the
    EUF-CMA game over this scheme checks the group equation
    `cofactor · S · G = cofactor · (R + e · pk)`.

    **PK** = `P.gp.G` (curve point)
    **SK** = `EdDSAKeyPair P` (full key pair, needed for deterministic nonce) -/
noncomputable def eddsaSigScheme (P : EdDSAParams) :
    Signatures.SigScheme P.Msg P.gp.G (EdDSAKeyPair P) (EdDSASignature P) where
  keygen := do
    let kp ← eddsa_keygen P
    SPComp.pure (kp.pk, kp)
  sign := fun kp msg => SPComp.pure (eddsa_sign P kp msg)
  verify := eddsa_verify P

end CatCrypt.Crypto.EdDSA.UCWrapping

namespace CatCrypt.Crypto.EdDSA.Security

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Examples.Schnorr
open CatCrypt.Crypto.EdDSA
open CatCrypt.Crypto.EdDSA.Scheme
open CatCrypt.Crypto.ForkingLemma
open scoped ENNReal

/-! ## EUF-CMA Adversary and Game -/

/-- EdDSA EUF-CMA adversary: the generic `Signatures.EUFCMAAdversary`, an
    oracle program with signing queries on the public key. -/
abbrev EDDSA_EUF_CMA_Adversary (P : EdDSAParams) : Type 1 :=
  Signatures.EUFCMAAdversary P.Msg P.gp.G (EdDSAKeyPair P) (EdDSASignature P)

/-- EdDSA EUF-CMA game: the generic `Signatures.eufcmaGame` at
    `UCWrapping.eddsaSigScheme`. The challenger logs every signing query, and
    a forgery wins when `eddsa_verify` accepts it on a message absent from the
    log. -/
noncomputable abbrev EDDSA_EUF_CMA_Game (P : EdDSAParams) [DecidableEq P.Msg]
    (A : EDDSA_EUF_CMA_Adversary P) : SPComp Bool :=
  Signatures.eufcmaGame (UCWrapping.eddsaSigScheme P) A

/-- EdDSA EUF-CMA advantage: the generic `Signatures.eufcmaAdvantage` of
    `UCWrapping.eddsaSigScheme`. -/
noncomputable abbrev EDDSA_EUF_CMA_Advantage (P : EdDSAParams) [DecidableEq P.Msg]
    (A : EDDSA_EUF_CMA_Adversary P) : ℝ≥0∞ :=
  Signatures.eufcmaAdvantage (UCWrapping.eddsaSigScheme P) A

/-! ## Special Soundness for EdDSA -/

/-- EdDSA extraction: from two valid signatures with the same R but
    different challenges, extract the secret key.

    Given:
    - S₁ = r + e₁ * sk (from signature 1)
    - S₂ = r + e₂ * sk (from signature 2)
    - e₁ ≠ e₂

    Then: sk = (S₁ - S₂) / (e₁ - e₂)

    This is structurally identical to Schnorr extraction. -/
theorem eddsa_extract_sk (P : EdDSAParams) (sk : P.gp.Scalar)
    (r : P.gp.Scalar) (e₁ e₂ : P.gp.Scalar)
    (hne : e₁ ≠ e₂)
    (S₁ : P.gp.Scalar) (S₂ : P.gp.Scalar)
    (hS₁ : S₁ = P.gp.scalarAdd r (P.gp.scalarMul e₁ sk))
    (hS₂ : S₂ = P.gp.scalarAdd r (P.gp.scalarMul e₂ sk)) :
    P.gp.scalarDiv (P.gp.scalarSub S₁ S₂) (P.gp.scalarSub e₁ e₂) = sk := by
  -- S₁ - S₂ = (r + e₁*sk) - (r + e₂*sk) = (e₁ - e₂) * sk
  have h_diff : P.gp.scalarSub S₁ S₂ = P.gp.scalarMul (P.gp.scalarSub e₁ e₂) sk := by
    rw [hS₁, hS₂]
    simp only [P.gp.scalarSub_eq, P.gp.scalarNeg_add_distrib]
    rw [P.gp.scalarAdd_assoc, ← P.gp.scalarAdd_assoc (P.gp.scalarMul e₁ sk)]
    rw [P.gp.scalarAdd_comm (P.gp.scalarMul e₁ sk) (P.gp.scalarNeg r)]
    rw [P.gp.scalarAdd_assoc (P.gp.scalarNeg r), ← P.gp.scalarAdd_assoc r]
    rw [P.gp.scalarAdd_neg, P.gp.scalarZero_add]
    rw [← scalarNeg_mul, ← P.gp.scalarAdd_mul]
  -- (S₁ - S₂) / (e₁ - e₂) = ((e₁ - e₂) * sk) / (e₁ - e₂) = sk
  rw [h_diff, P.gp.scalarMul_comm]
  have h_ne : P.gp.scalarSub e₁ e₂ ≠ P.gp.scalarZero := P.gp.scalarSub_ne_zero e₁ e₂ hne
  exact P.gp.mul_div_cancel sk (P.gp.scalarSub e₁ e₂) h_ne

end CatCrypt.Crypto.EdDSA.Security
