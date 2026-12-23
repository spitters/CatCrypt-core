/-
Copyright (c) 2024 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.ElectionGuard.Encryption
public import CatCryptCore.Crypto.ElectionGuard.Threshold

/-!
# ElectionGuard Homomorphic Tally

This file formalizes the homomorphic tallying mechanism from ElectionGuard 2.1.

## Overview

ElectionGuard exploits the homomorphic property of ElGamal:
  Enc(σ₁, ξ₁) ⊗ Enc(σ₂, ξ₂) = Enc(σ₁+σ₂, ξ₁+ξ₂)

The aggregated ciphertext is decrypted via threshold decryption.

## Main Results

* `tally_two_correct` — Tally of 2 = encryption of sum
* `tally_decrypt_two` — Threshold decryption of tally recovers vote total
* `tally_egEncAt` — the tally of n encryptions under `K` encrypts the vote total
* `tally_threshold_decrypt_correct` — threshold decryption of the n-ary tally by a quorum
  recovers `K^T`

## References

* [ElectionGuard 2.1 Spec, §3.4]
-/

@[expose] public section

namespace CatCrypt.Crypto.ElectionGuard.Tally

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.ElectionGuard
open CatCrypt.Crypto.ElectionGuard.Encryption
open CatCrypt.Crypto.ElectionGuard.Threshold (thresholdDecrypt)
open scoped ENNReal

variable {G : Type} (eg : EGParams G)

/-! ## Homomorphic Tally -/

/-- Aggregate ciphertexts by component-wise multiplication. -/
noncomputable def tally (cts : List (@Ciphertext G)) : @Ciphertext G :=
  cts.foldl (ctMul eg) (ctOne eg)

/-- Tally of two ciphertexts = homomorphic encryption of sum. -/
theorem tally_two_correct (s σ₁ σ₂ ξ₁ ξ₂ : eg.Exp) :
    let ct₁ := (eg.pow ξ₁, gpow eg s (eg.expAdd σ₁ ξ₁))
    let ct₂ := (eg.pow ξ₂, gpow eg s (eg.expAdd σ₂ ξ₂))
    ctMul eg ct₁ ct₂ =
      (eg.pow (eg.expAdd ξ₁ ξ₂),
       gpow eg s (eg.expAdd (eg.expAdd σ₁ σ₂) (eg.expAdd ξ₁ ξ₂))) :=
  Encryption.dpp_homomorphic eg s σ₁ σ₂ ξ₁ ξ₂

/-! ## Tally Decryption -/

/-- After tallying two ballots, threshold decryption recovers g^{s·T}. -/
theorem tally_decrypt_two (s σ₁ σ₂ ξ₁ ξ₂ : eg.Exp) :
    let totalξ := eg.expAdd ξ₁ ξ₂
    let totalσ := eg.expAdd σ₁ σ₂
    let tallyCt := ctMul eg
      (eg.pow ξ₁, gpow eg s (eg.expAdd σ₁ ξ₁))
      (eg.pow ξ₂, gpow eg s (eg.expAdd σ₂ ξ₂))
    thresholdDecrypt eg tallyCt.2 (eg.pow (eg.expMul totalξ s))
      = gpow eg s totalσ := by
  -- Expand let bindings and thresholdDecrypt
  change eg.mul
    (ctMul eg (eg.pow ξ₁, gpow eg s (eg.expAdd σ₁ ξ₁))
              (eg.pow ξ₂, gpow eg s (eg.expAdd σ₂ ξ₂))).2
    (eg.inv (eg.pow (eg.expMul (eg.expAdd ξ₁ ξ₂) s)))
    = gpow eg s (eg.expAdd σ₁ σ₂)
  rw [tally_two_correct]
  -- Reduce .2 and unfold gpow via change
  change eg.mul
    (eg.pow (eg.expMul s (eg.expAdd (eg.expAdd σ₁ σ₂) (eg.expAdd ξ₁ ξ₂))))
    (eg.inv (eg.pow (eg.expMul (eg.expAdd ξ₁ ξ₂) s)))
    = eg.pow (eg.expMul s (eg.expAdd σ₁ σ₂))
  -- g^{s((σ₁+σ₂)+(ξ₁+ξ₂))} · inv(g^{(ξ₁+ξ₂)s}) = g^{s(σ₁+σ₂)}
  rw [eg.expMul_comm' (eg.expAdd ξ₁ ξ₂) s,
      ← pow_neg_eq, ← eg.pow_add, eg.expMul_add]
  congr 1
  rw [eg.expAdd_assoc, eg.expAdd_neg, eg.expAdd_zero]

/-! ## n-ary Tally -/

/-- Sum of a list of exponents. -/
noncomputable def expSum (l : List eg.Exp) : eg.Exp := l.foldl eg.expAdd eg.expZero

/-- The identity ciphertext is the encryption of `0` with nonce `0`. -/
theorem egEncAt_zero (K : G) : egEncAt eg K eg.expZero eg.expZero = ctOne eg := by
  simp only [egEncAt, ctOne, EGParams.gexp, eg.expAdd_zero, eg.pow_zero,
    CatCrypt.Examples.OT.CyclicGroupRing.elemPow_zero (CGR := eg.toCyclicGroupRing)]

/-- Tally of the encryptions under `K` of the votes `σs` with nonces `ξs` is the encryption of
the vote total with the nonce total. -/
theorem tally_egEncAt (K : G) (σs ξs : List eg.Exp) (h : σs.length = ξs.length) :
    tally eg (List.zipWith (egEncAt eg K) σs ξs) =
      egEncAt eg K (expSum eg σs) (expSum eg ξs) := by
  have hgen : ∀ (σs ξs : List eg.Exp), σs.length = ξs.length → ∀ a b : eg.Exp,
      (List.zipWith (egEncAt eg K) σs ξs).foldl (ctMul eg) (egEncAt eg K a b) =
        egEncAt eg K (σs.foldl eg.expAdd a) (ξs.foldl eg.expAdd b) := by
    intro σs
    induction σs with
    | nil => intro ξs h a b; cases ξs <;> simp_all
    | cons σ σs ih =>
      intro ξs h a b
      cases ξs with
      | nil => simp at h
      | cons ξ ξs =>
        simp only [List.zipWith_cons_cons, List.foldl_cons, egEncAt_mul]
        exact ih ξs (by simpa using h) _ _
  unfold tally expSum
  rw [← egEncAt_zero eg K]
  exact hgen σs ξs h _ _

section OfModule

open CatCrypt.Crypto.ElectionGuard.Threshold

variable {q : ℕ} [Fact q.Prime] {M : Type} [AddCommGroup M] [Module (ZMod q) M] [Fintype M]
  (g : M) (hg : Function.Bijective fun a : ZMod q => a • g)
  (n k V : ℕ) (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n)

set_option hygiene false in
/-- The election parameters `EGParams.ofModule` of this section. -/
local notation "𝒫" => EGParams.ofModule q M g hg n k V hn hk hkn

/-- Threshold decryption of the tally: a quorum of distinct nodes `xs` holding shares `f(x)` of
the secret key `f(0)` (`deg f < |xs|`) decrypts the tally of the ballots under `K = g^{f(0)}` to
`K^T`, with `T` the vote total. -/
theorem tally_threshold_decrypt_correct (xs : List (ZMod q)) (hxs : xs.Nodup)
    (f : Polynomial (ZMod q)) (hdeg : f.natDegree < xs.length) (σs ξs : List (ZMod q))
    (h : σs.length = ξs.length) :
    let T := tally 𝒫 (List.zipWith (egEncAt 𝒫 ((𝒫).pow (f.eval 0 : ZMod q))) σs ξs)
    thresholdDecryptQ 𝒫 T (xs.map fun x => partialDec 𝒫 (f.eval x : ZMod q) T.1) xs =
      (𝒫).gexp ((𝒫).pow (f.eval 0 : ZMod q)) (expSum 𝒫 σs) := by
  intro T
  have hT : T = egEncAt 𝒫 ((𝒫).pow (f.eval 0 : ZMod q)) (expSum 𝒫 σs) (expSum 𝒫 ξs) :=
    tally_egEncAt 𝒫 ((𝒫).pow (f.eval 0 : ZMod q)) σs ξs h
  rw [hT]
  exact threshold_decrypt_correct g hg n k V hn hk hkn xs hxs f hdeg _ _

end OfModule

end CatCrypt.Crypto.ElectionGuard.Tally
