/-
Copyright (c) 2024 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.ElectionGuard.Group
public import CatCryptCore.Crypto.Advantage

/-!
# ElectionGuard DPP Encryption

This file defines the Disjunctive Plaintext Proof (DPP) encryption scheme
from ElectionGuard 2.1 and proves its structural equivalence to standard ElGamal.

## Overview

ElectionGuard encrypts a vote σ ∈ {0, 1, ..., R} as:
  Enc(σ, ξ) = (g^ξ, g^{s(σ+ξ)})

where K = g^s is the election public key, and ξ is random.

This equals standard ElGamal on the message g^{sσ} (= K^σ):
  (g^ξ, g^{sσ} · g^{sξ}) = ElGamal.Enc(pk=K, m=K^σ, r=ξ)

## Main Results

* `dpp_encrypt` — DPP encryption as SPComp
* `dpp_eq_elgamal` — DPP = ElGamal on K^σ (structural lemma)
* `dpp_correct` — Decryption recovers K^σ
* `dpp_homomorphic` — Product of DPP ciphertexts = encryption of sum of votes
* `egEncAt`, `egEncrypt` — encryption from the public key `K` alone: `(g^ξ, K^{σ+ξ})`
* `egEncrypt_pow` — under `K = g^s`, `egEncrypt` is `dpp_encrypt` with secret `s`
* `egEncrypt_eq_elgamal` — `egEncrypt` is core ElGamal encryption of `K^σ` under `K`
* `egEncAt_decrypt`, `egEncAt_mul` — decryption and the homomorphic property

## References

* [ElectionGuard 2.1 Spec, §3.2 — Ballot Encryption]
-/

@[expose] public section

namespace CatCrypt.Crypto.ElectionGuard.Encryption

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.ElectionGuard
open CatCrypt.Examples.OT.CyclicGroupRing (expZero_mul expMul_zero)
open CatCryptCore.Examples.CyclicGroupDDH (CyclicGroup)
open scoped ENNReal

variable {G : Type} (eg : EGParams G)

/-! ## Auxiliary: Exponentiation via exponent algebra

We express all group operations through `eg.pow` and exponent algebra,
avoiding typeclass-based `CyclicGroup.elemPow` entirely. This is cleaner
when `eg` is a variable rather than an instance. -/

/-- `gpow s e = g^{s·e}`, i.e., (g^s)^e computed via exponent multiplication. -/
noncomputable def gpow (s e : eg.Exp) : G := eg.pow (eg.expMul s e)

/-- `gpow` distributes over exponent addition. -/
theorem gpow_add (s a b : eg.Exp) :
    gpow eg s (eg.expAdd a b) = eg.mul (gpow eg s a) (gpow eg s b) := by
  simp only [gpow, eg.expMul_add, ← eg.pow_add]

/-- `gpow` with zero exponent gives identity. -/
theorem gpow_zero (s : eg.Exp) : gpow eg s eg.expZero = eg.one := by
  simp only [gpow]
  rw [expZero_mul (CGR := eg.toCyclicGroupRing) s, eg.pow_zero]

/-! ## DPP Encryption -/

/-- DPP encryption: Enc(σ, ξ) = (g^ξ, g^{s(σ+ξ)}) where K = g^s. -/
noncomputable def dpp_encrypt (s σ : eg.Exp) : SPComp (@Ciphertext G) :=
  SPComp.bind (SPComp.sample eg.Exp) fun ξ =>
  SPComp.pure (eg.pow ξ, gpow eg s (eg.expAdd σ ξ))

/-- Standard ElGamal encryption: Enc(s, m, r) = (g^r, m · g^{s·r}). -/
noncomputable def elgamal_encrypt (s : eg.Exp) (m : G) : SPComp (@Ciphertext G) :=
  SPComp.bind (SPComp.sample eg.Exp) fun r =>
  SPComp.pure (eg.pow r, eg.mul m (gpow eg s r))

/-! ## DPP = ElGamal -/

/-- **DPP = ElGamal**: DPP encryption of σ under secret s is identical to
    standard ElGamal encryption of message K^σ = g^{sσ} under the same key. -/
theorem dpp_eq_elgamal (s σ : eg.Exp) :
    dpp_encrypt eg s σ = elgamal_encrypt eg s (gpow eg s σ) := by
  unfold dpp_encrypt elgamal_encrypt
  congr 1; funext ξ; congr 1
  exact Prod.ext rfl (gpow_add eg s σ ξ)

/-! ## DPP Decryption + Correctness -/

/-- DPP decryption: given ciphertext (g^ξ, β) and secret key s,
    compute β · (g^{ξs})⁻¹. Returns g^{sσ} (= K^σ). -/
noncomputable def dpp_decrypt (s ξ : eg.Exp) (ct : @Ciphertext G) : G :=
  eg.mul ct.2 (eg.inv (eg.pow (eg.expMul ξ s)))

/-- Negation inside pow: g^{-a} = (g^a)⁻¹. -/
theorem pow_neg_eq (a : eg.Exp) :
    eg.pow (eg.expNeg a) = eg.inv (eg.pow a) := by
  have h1 : eg.mul (eg.pow a) (eg.pow (eg.expNeg a)) = eg.one := by
    rw [← eg.pow_add, eg.expAdd_neg, eg.pow_zero]
  -- pow (neg a) = inv (pow a) by uniqueness of inverse
  -- inv(pow a) = mul (inv(pow a)) one = mul (inv(pow a)) (mul (pow a) (pow(neg a)))
  -- = mul (mul (inv(pow a)) (pow a)) (pow(neg a)) = mul one (pow(neg a)) = pow(neg a)
  have h2 : eg.pow (eg.expNeg a) =
    eg.mul (eg.inv (eg.pow a)) (eg.mul (eg.pow a) (eg.pow (eg.expNeg a))) := by
    rw [← eg.mul_assoc, eg.mul_comm (eg.inv _) _, eg.mul_inv]
    rw [eg.mul_comm eg.one _, eg.mul_one]
  rw [h2, h1, eg.mul_one]

/-- DPP decryption correctness: recovers g^{sσ} = K^σ.

    For ct = (g^ξ, g^{s(σ+ξ)}):
    g^{s(σ+ξ)} · (g^{ξs})⁻¹ = g^{sσ+sξ} · g^{-sξ} = g^{sσ} -/
theorem dpp_correct (s σ ξ : eg.Exp) :
    dpp_decrypt eg s ξ (eg.pow ξ, gpow eg s (eg.expAdd σ ξ)) = gpow eg s σ := by
  simp only [dpp_decrypt, gpow]
  -- Goal: g^{s(σ+ξ)} · inv(g^{ξs}) = g^{sσ}
  -- Use commutativity: ξs = sξ
  rw [eg.expMul_comm' ξ s]
  -- Convert inv(g^{sξ}) = g^{-(sξ)}
  rw [← pow_neg_eq]
  -- Merge: g^{s(σ+ξ)} · g^{-(sξ)} = g^{s(σ+ξ) + (-(sξ))}
  rw [← eg.pow_add]
  congr 1
  -- s(σ+ξ) + (-(sξ)) = sσ
  rw [eg.expMul_add, eg.expAdd_assoc, eg.expAdd_neg, eg.expAdd_zero]

/-! ## Homomorphic Property -/

/-- Product of two DPP ciphertexts = encryption of sum of votes.

    Enc(σ₁, ξ₁) ⊗ Enc(σ₂, ξ₂) = Enc(σ₁+σ₂, ξ₁+ξ₂) -/
theorem dpp_homomorphic (s σ₁ σ₂ ξ₁ ξ₂ : eg.Exp) :
    let ct₁ := (eg.pow ξ₁, gpow eg s (eg.expAdd σ₁ ξ₁))
    let ct₂ := (eg.pow ξ₂, gpow eg s (eg.expAdd σ₂ ξ₂))
    ctMul eg ct₁ ct₂ =
      (eg.pow (eg.expAdd ξ₁ ξ₂),
       gpow eg s (eg.expAdd (eg.expAdd σ₁ σ₂) (eg.expAdd ξ₁ ξ₂))) := by
  simp only [ctMul, gpow]
  apply Prod.ext
  · -- g^ξ₁ · g^ξ₂ = g^{ξ₁+ξ₂}
    exact (eg.pow_add ξ₁ ξ₂).symm
  · -- g^{s(σ₁+ξ₁)} · g^{s(σ₂+ξ₂)} = g^{s((σ₁+σ₂)+(ξ₁+ξ₂))}
    -- Both sides have the first component equal. Simplify to second component.
    change eg.mul (eg.pow (eg.expMul s (eg.expAdd σ₁ ξ₁)))
                (eg.pow (eg.expMul s (eg.expAdd σ₂ ξ₂)))
       = eg.pow (eg.expMul s (eg.expAdd (eg.expAdd σ₁ σ₂) (eg.expAdd ξ₁ ξ₂)))
    -- Merge LHS: g^a · g^b = g^{a+b}
    rw [← eg.pow_add]
    congr 1
    -- Expand all expMul_add
    rw [eg.expMul_add s σ₁ ξ₁, eg.expMul_add s σ₂ ξ₂,
        eg.expMul_add s (eg.expAdd σ₁ σ₂) (eg.expAdd ξ₁ ξ₂),
        eg.expMul_add s σ₁ σ₂, eg.expMul_add s ξ₁ ξ₂]
    -- Goal: (sσ₁ + sξ₁) + (sσ₂ + sξ₂) = (sσ₁ + sσ₂) + (sξ₁ + sξ₂)
    calc eg.expAdd (eg.expAdd (eg.expMul s σ₁) (eg.expMul s ξ₁))
                   (eg.expAdd (eg.expMul s σ₂) (eg.expMul s ξ₂))
        = eg.expAdd (eg.expMul s σ₁) (eg.expAdd (eg.expMul s ξ₁)
            (eg.expAdd (eg.expMul s σ₂) (eg.expMul s ξ₂))) := by
          rw [eg.expAdd_assoc]
      _ = eg.expAdd (eg.expMul s σ₁) (eg.expAdd (eg.expAdd (eg.expMul s ξ₁) (eg.expMul s σ₂))
            (eg.expMul s ξ₂)) := by
          rw [← eg.expAdd_assoc (eg.expMul s ξ₁)]
      _ = eg.expAdd (eg.expMul s σ₁) (eg.expAdd (eg.expAdd (eg.expMul s σ₂) (eg.expMul s ξ₁))
            (eg.expMul s ξ₂)) := by
          rw [eg.expAdd_comm (eg.expMul s ξ₁) (eg.expMul s σ₂)]
      _ = eg.expAdd (eg.expMul s σ₁) (eg.expAdd (eg.expMul s σ₂)
            (eg.expAdd (eg.expMul s ξ₁) (eg.expMul s ξ₂))) := by
          rw [eg.expAdd_assoc (eg.expMul s σ₂)]
      _ = eg.expAdd (eg.expAdd (eg.expMul s σ₁) (eg.expMul s σ₂))
            (eg.expAdd (eg.expMul s ξ₁) (eg.expMul s ξ₂)) := by
          rw [← eg.expAdd_assoc]

/-! ## Encryption from the Public Key -/

/-- DPP encryption under the public key `K` with nonce `ξ`: `(g^ξ, K^{σ+ξ})`. -/
noncomputable def egEncAt (K : G) (σ ξ : eg.Exp) : @Ciphertext G :=
  (eg.pow ξ, eg.gexp K (eg.expAdd σ ξ))

/-- DPP encryption of `σ` under the public key `K`, with a uniform nonce. -/
noncomputable def egEncrypt (K : G) (σ : eg.Exp) : SPComp (@Ciphertext G) :=
  SPComp.bind (SPComp.sample eg.Exp) fun ξ => SPComp.pure (egEncAt eg K σ ξ)

/-- Under the key `K = g^s`, `egEncAt` is the secret-key form `(g^ξ, g^{s(σ+ξ)})`. -/
theorem egEncAt_pow (s σ ξ : eg.Exp) :
    egEncAt eg (eg.pow s) σ ξ = (eg.pow ξ, gpow eg s (eg.expAdd σ ξ)) := by
  simp only [egEncAt, EGParams.gexp, gpow]
  rw [CyclicGroup.elemPow_pow (CG := eg.toCyclicGroup)]

/-- Encryption under the key `K = g^s` is `dpp_encrypt` with secret `s`. -/
theorem egEncrypt_pow (s σ : eg.Exp) : egEncrypt eg (eg.pow s) σ = dpp_encrypt eg s σ := by
  unfold egEncrypt dpp_encrypt
  simp only [egEncAt_pow]

/-- `egEncrypt` is core ElGamal encryption under `K` of the message `K^σ`. -/
theorem egEncrypt_eq_elgamal (K : G) (σ : eg.Exp) :
    egEncrypt eg K σ =
      @CatCryptCore.Examples.ElGamalDDH.ElGamalScheme.encrypt G eg.toCyclicGroup K
        (eg.gexp K σ) := by
  unfold egEncrypt egEncAt CatCryptCore.Examples.ElGamalDDH.ElGamalScheme.encrypt
  simp only [EGParams.gexp, CatCrypt.Examples.OT.CyclicGroupRing.elemPow_add
    (CGR := eg.toCyclicGroupRing)]
  rfl

/-- Decryption of `egEncAt` under `K = g^s`: `β · (α^s)⁻¹ = K^σ`. -/
theorem egEncAt_decrypt (s σ ξ : eg.Exp) :
    eg.mul (egEncAt eg (eg.pow s) σ ξ).2 (eg.inv (eg.gexp (eg.pow ξ) s)) =
      eg.gexp (eg.pow s) σ := by
  rw [egEncAt_pow]
  simp only [EGParams.gexp, CyclicGroup.elemPow_pow]
  exact dpp_correct eg s σ ξ

/-- The product of two encryptions under `K` encrypts the sum of the votes with the sum of the
nonces. -/
theorem egEncAt_mul (K : G) (σ₁ σ₂ ξ₁ ξ₂ : eg.Exp) :
    ctMul eg (egEncAt eg K σ₁ ξ₁) (egEncAt eg K σ₂ ξ₂) =
      egEncAt eg K (eg.expAdd σ₁ σ₂) (eg.expAdd ξ₁ ξ₂) := by
  obtain ⟨s, rfl⟩ := eg.pow_bij.2 K
  simp only [egEncAt_pow]
  exact dpp_homomorphic eg s σ₁ σ₂ ξ₁ ξ₂

/-! ## IND-CPA Security via DDH -/

/-- The IND-CPA advantage against DPP equals ElGamal IND-CPA advantage on K^σ. -/
theorem dpp_indcpa_bound (s : eg.Exp)
    (A : @Ciphertext G → SPComp Bool) (σ₀ σ₁ : eg.Exp) :
    Advantage (SPComp.bind (dpp_encrypt eg s σ₀) A)
              (SPComp.bind (dpp_encrypt eg s σ₁) A)
    = Advantage (SPComp.bind (elgamal_encrypt eg s (gpow eg s σ₀)) A)
                (SPComp.bind (elgamal_encrypt eg s (gpow eg s σ₁)) A) := by
  simp_all [dpp_eq_elgamal]

end CatCrypt.Crypto.ElectionGuard.Encryption
