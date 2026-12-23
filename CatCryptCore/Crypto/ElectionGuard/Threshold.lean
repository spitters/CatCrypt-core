/-
Copyright (c) 2024 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.ElectionGuard.Group
public import CatCryptCore.Crypto.ElectionGuard.Encryption

/-!
# ElectionGuard Threshold Key Ceremony and Decryption

This file formalizes k-of-n threshold key generation and decryption
from ElectionGuard 2.1.

## Overview

**Key Ceremony**: Each guardian samples a polynomial, publishes commitments,
distributes shares. Joint public key K = g^{∑ sᵢ}.

**Threshold Decryption**: k guardians compute partial decryptions, combined
via Lagrange interpolation to recover the message.

## Main Results

* `partial_sum_eq_full` — Sum of partial decryptions = full decryption
* `two_of_two_correct` — 2-of-2 threshold decryption is correct
* `threshold_decrypt_correct` — decryption by a quorum of distinct nodes holding shares of a
  polynomial of degree less than the quorum size (over `EGParams.ofModule`)
* `threshold_decrypt_quorum_correct` — every duplicate-free quorum of at least `k` of the `n`
  guardians (`n < q`) decrypts correctly
* `threshold_decrypt_dkg_correct` — the same after dealerless key generation

## References

* [ElectionGuard 2.1 Spec, §3.3.2, §3.4.2]
* [Pedersen, EUROCRYPT 1991]
-/

@[expose] public section

namespace CatCrypt.Crypto.ElectionGuard.Threshold

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.ElectionGuard
open CatCrypt.Crypto.ElectionGuard.Encryption
open CatCrypt.Examples.OT.CyclicGroupRing (expAdd_cancel_right expAdd_cancel_left)
open scoped ENNReal

variable {G : Type} (eg : EGParams G)

/-! ## Partial Decryption -/

/-- Partial decryption by guardian i: Mᵢ = g^{ξ·sᵢ} (= α^{sᵢ} when α = g^ξ). -/
noncomputable def partialDecrypt (sᵢ ξ : eg.Exp) : G :=
  eg.pow (eg.expMul ξ sᵢ)

/-- Product of two partial decryptions = partial decryption with combined key. -/
theorem partial_sum_eq_full (s₁ s₂ ξ : eg.Exp) :
    eg.mul (partialDecrypt eg s₁ ξ) (partialDecrypt eg s₂ ξ) =
    partialDecrypt eg (eg.expAdd s₁ s₂) ξ := by
  simp only [partialDecrypt]
  rw [← eg.pow_add, eg.expMul_add]

/-! ## Threshold Decryption -/

/-- Threshold decryption: β / M recovers the message. -/
noncomputable def thresholdDecrypt (β M : G) : G :=
  eg.mul β (eg.inv M)

/-- 2-of-2 threshold decryption: combining both partial decryptions
    produces g^{ξ·(s₁+s₂)}. -/
theorem two_of_two_correct (s₁ s₂ ξ : eg.Exp) :
    eg.mul (partialDecrypt eg s₁ ξ) (partialDecrypt eg s₂ ξ)
    = eg.pow (eg.expMul ξ (eg.expAdd s₁ s₂)) := by
  rw [partial_sum_eq_full]; rfl

/-- Full 2-of-2 decryption recovers g^{sσ}. -/
theorem two_of_two_decrypt_correct (s₁ s₂ σ ξ : eg.Exp) :
    let s := eg.expAdd s₁ s₂
    let β := gpow eg s (eg.expAdd σ ξ)
    let M := eg.pow (eg.expMul ξ s)
    thresholdDecrypt eg β M = gpow eg s σ := by
  -- Substitute let bindings explicitly
  change thresholdDecrypt eg
    (gpow eg (eg.expAdd s₁ s₂) (eg.expAdd σ ξ))
    (eg.pow (eg.expMul ξ (eg.expAdd s₁ s₂)))
    = gpow eg (eg.expAdd s₁ s₂) σ
  simp only [thresholdDecrypt, gpow]
  -- β / M = g^{s(σ+ξ)} · inv(g^{ξs}) = g^{sσ}
  rw [eg.expMul_comm' ξ (eg.expAdd s₁ s₂),
      ← pow_neg_eq, ← eg.pow_add, eg.expMul_add]
  congr 1
  rw [eg.expAdd_assoc, eg.expAdd_neg, eg.expAdd_zero]

/-! ## Joint Public Key -/

/-- Joint public key from two guardians: K = g^{s₁+s₂}. -/
noncomputable def jointKey2 (s₁ s₂ : eg.Exp) : G :=
  eg.pow (eg.expAdd s₁ s₂)

/-- Joint key as product: g^{s₁+s₂} = g^{s₁} · g^{s₂}. -/
theorem jointKey2_eq_product (s₁ s₂ : eg.Exp) :
    jointKey2 eg s₁ s₂ = eg.mul (eg.pow s₁) (eg.pow s₂) := by
  simp only [jointKey2]; rw [← eg.pow_add]

/-! ## Share Uniformity (Key Privacy)

Each guardian's view of the other's share is uniformly distributed,
matching the ThresholdElGamal development. -/

/-- Other guardian's public contribution g^{sk - s₁} is uniform over G.
    (Restatement of ThresholdElGamal.otherShareView_eq_uniformG.) -/
theorem share_uniform (sk : eg.Exp) :
    -- For uniform s₁, the map s₁ ↦ g^{sk - s₁} is a bijection
    -- (involution: (sk - (sk - s₁)) = s₁)
    Function.Bijective (fun s₁ : eg.Exp => eg.pow (eg.expAdd sk (eg.expNeg s₁))) := by
  constructor
  · -- Injective: g^{sk-s₁} = g^{sk-s₂} → s₁ = s₂
    intro s₁ s₂ h
    have := eg.pow_bij.1 h
    have := @expAdd_cancel_left G eg.toCyclicGroupRing sk
      (eg.expNeg s₁) (eg.expNeg s₂) this
    -- neg s₁ = neg s₂ → s₁ = s₂
    have h2 : eg.expAdd (eg.expNeg s₁) s₁ = eg.expAdd (eg.expNeg s₂) s₁ := by
      rw [this]
    rw [eg.expAdd_comm (eg.expNeg s₁), eg.expAdd_neg,
        eg.expAdd_comm (eg.expNeg s₂)] at h2
    exact @expAdd_cancel_right G eg.toCyclicGroupRing
      s₁ s₂ (eg.expNeg s₂) (by rw [h2.symm]; rw [eg.expAdd_neg])
  · -- Surjective: for any g ∈ G, find s₁ such that g^{sk-s₁} = g
    intro g
    obtain ⟨e, he⟩ := eg.pow_bij.2 g
    use eg.expAdd sk (eg.expNeg e)
    dsimp only
    rw [← he]
    congr 1
    -- sk - (sk - e) = e, i.e., sk + (-(sk + (-e))) = e
    -- By cancellation with (sk + (-e)):
    -- Both sides + (sk + (-e)) = sk
    apply @expAdd_cancel_right G eg.toCyclicGroupRing _ _
      (eg.expAdd sk (eg.expNeg e))
    -- LHS: (sk + (-(sk+(-e)))) + (sk+(-e)) = sk + 0 = sk
    have lhs_eq : eg.expAdd (eg.expAdd sk (eg.expNeg (eg.expAdd sk (eg.expNeg e))))
        (eg.expAdd sk (eg.expNeg e)) = sk := by
      rw [eg.expAdd_assoc,
          eg.expAdd_comm (eg.expNeg (eg.expAdd sk (eg.expNeg e)))
            (eg.expAdd sk (eg.expNeg e)),
          eg.expAdd_neg, eg.expAdd_zero]
    -- RHS: e + (sk+(-e)) = (e+sk)+(-e) = (sk+e)+(-e) = sk+(e+(-e)) = sk+0 = sk
    have rhs_eq : eg.expAdd e (eg.expAdd sk (eg.expNeg e)) = sk := by
      rw [← eg.expAdd_assoc, eg.expAdd_comm e sk, eg.expAdd_assoc,
          eg.expAdd_neg, eg.expAdd_zero]
    rw [lhs_eq, rhs_eq]

/-! ## k-of-n Threshold Decryption -/

/-- Partial decryption of the pad `α` by a guardian holding the share `sᵢ`: `Mᵢ = α^{sᵢ}`. -/
noncomputable def partialDec (sᵢ : eg.Exp) (α : G) : G := eg.gexp α sᵢ

/-- Combination of the partial decryptions `Ms` of the quorum with nodes `xs`:
`∏ᵢ Mᵢ^{λᵢ}`, with `λᵢ = lagrangeCoeffL xᵢ xs`, as the loop of the reference code. -/
noncomputable def combinePartials (Ms : List G) (xs : List eg.Exp) : G :=
  (Ms.zip xs).foldl (fun acc p => eg.mul acc (eg.gexp p.1 (lagrangeCoeffL eg p.2 xs))) eg.one

/-- Threshold decryption of `ct` from the partial decryptions `Ms` of the quorum `xs`. -/
noncomputable def thresholdDecryptQ (ct : @Ciphertext G) (Ms : List G) (xs : List eg.Exp) : G :=
  thresholdDecrypt eg ct.2 (combinePartials eg Ms xs)

/-- Partial decryptions under two shares multiply to the partial decryption under their sum. -/
theorem partialDec_mul (a b : eg.Exp) (α : G) :
    eg.mul (partialDec eg a α) (partialDec eg b α) = partialDec eg (eg.expAdd a b) α := by
  simp only [partialDec, EGParams.gexp]
  exact (CatCrypt.Examples.OT.CyclicGroupRing.elemPow_add (CGR := eg.toCyclicGroupRing)
    α a b).symm

/-- Joint public key: the product of the guardians' public keys. -/
noncomputable def jointKey (Ks : List G) : G := Ks.foldl eg.mul eg.one

/-- The product of `g^{sⱼ}` over the guardians is `g^{∑ sⱼ}`. -/
theorem jointKey_pow (ss : List eg.Exp) :
    jointKey eg (ss.map eg.pow) = eg.pow (ss.foldl eg.expAdd eg.expZero) := by
  have h : ∀ (l : List eg.Exp) (a : eg.Exp),
      (l.map eg.pow).foldl eg.mul (eg.pow a) = eg.pow (l.foldl eg.expAdd a) := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons s l ih =>
      intro a
      simp only [List.map_cons, List.foldl_cons]
      rw [← eg.pow_add]
      exact ih _
  unfold jointKey
  rw [← eg.pow_zero]
  exact h ss _

section OfModule

variable {q : ℕ} [Fact q.Prime] {M : Type} [AddCommGroup M] [Module (ZMod q) M] [Fintype M]
  (g : M) (hg : Function.Bijective fun a : ZMod q => a • g)
  (n k V : ℕ) (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n)

set_option hygiene false in
/-- The election parameters `EGParams.ofModule` of this section. -/
local notation "𝒫" => EGParams.ofModule q M g hg n k V hn hk hkn

/-- In `EGParams.ofModule`, exponentiation of a group element is scalar multiplication. -/
theorem gexp_ofModule (x : M) (a : ZMod q) : (𝒫).gexp x a = a • x :=
  CatCrypt.Examples.OT.CyclicGroupRing.elemPow_ofModule g hg x a

/-- Lagrange combination of the partial decryptions of `α` under the shares `f(x)` of a
polynomial `f` of degree less than the quorum size is the partial decryption under `f(0)`. -/
theorem combinePartials_eval (xs : List (ZMod q)) (hxs : xs.Nodup) (f : Polynomial (ZMod q))
    (hdeg : f.natDegree < xs.length) (α : M) :
    combinePartials 𝒫 (xs.map fun x => partialDec 𝒫 (f.eval x : ZMod q) α) xs =
      partialDec 𝒫 (f.eval 0 : ZMod q) α := by
  have hzip : ∀ l : List (ZMod q),
      (l.map fun x => partialDec 𝒫 (f.eval x : ZMod q) α).zip l =
        l.map fun x => (partialDec 𝒫 (f.eval x : ZMod q) α, x) := by
    intro l
    induction l <;> simp_all
  have hl : ∀ x : ZMod q, (lagrangeCoeffL 𝒫 x xs : ZMod q) =
      Lagrange.lagrangeAt0 xs.toFinset id x := fun x =>
    lagrangeCoeffL_ofModule g hg n k V hn hk hkn x xs hxs
  have hfold : ∀ (l : List (ZMod q)) (acc : M),
      l.foldl (fun acc x => (𝒫).mul acc
        ((𝒫).gexp (partialDec 𝒫 (f.eval x : ZMod q) α) (lagrangeCoeffL 𝒫 x xs))) acc =
        acc + (l.map fun x => (Lagrange.lagrangeAt0 xs.toFinset id x * f.eval x) • α).sum := by
    intro l
    induction l with
    | nil => simp
    | cons y ys ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      simp only [partialDec, gexp_ofModule, hl, smul_smul]
      exact add_assoc _ _ _
  have hdeg' : f.degree < (xs.toFinset.card : WithBot ℕ) := by
    rw [List.toFinset_card_of_nodup hxs]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hdeg)
  have hsum := Lagrange.sum_lagrangeAt0_mul_eval (x := id) Function.injective_id.injOn f hdeg'
  simp only [id] at hsum
  unfold combinePartials
  rw [hzip, List.foldl_map, hfold]
  change (0 : M) + _ = _
  rw [zero_add, ← List.sum_toFinset _ hxs, ← Finset.sum_smul, hsum]
  exact (gexp_ofModule g hg n k V hn hk hkn α _).symm

/-- Threshold decryption by a quorum of distinct nodes `xs` holding shares `f(x)` of the secret
key `f(0)`, with `f` of degree less than the quorum size, recovers `K^σ`. -/
theorem threshold_decrypt_correct (xs : List (ZMod q)) (hxs : xs.Nodup)
    (f : Polynomial (ZMod q)) (hdeg : f.natDegree < xs.length) (σ ξ : ZMod q) :
    thresholdDecryptQ 𝒫 (egEncAt 𝒫 ((𝒫).pow (f.eval 0 : ZMod q)) σ ξ)
        (xs.map fun x => partialDec 𝒫 (f.eval x : ZMod q) ((𝒫).pow ξ)) xs =
      (𝒫).gexp ((𝒫).pow (f.eval 0 : ZMod q)) σ := by
  unfold thresholdDecryptQ thresholdDecrypt
  rw [combinePartials_eval g hg n k V hn hk hkn xs hxs f hdeg]
  exact egEncAt_decrypt _ _ _ _

/-- The scalar of guardian `i` in `EGParams.ofModule` is `i + 1`. -/
theorem guardianScalar_ofModule (i : Fin n) :
    guardianScalar 𝒫 i = (show (𝒫).Exp from (((i : ℕ) + 1 : ℕ) : ZMod q)) := by
  have h : ∀ m : ℕ, guardianScalarNat 𝒫 m = (show (𝒫).Exp from ((m + 1 : ℕ) : ZMod q)) := by
    intro m
    induction m with
    | zero => change (1 : ZMod q) = ((0 + 1 : ℕ) : ZMod q); simp
    | succ m ih =>
      rw [guardianScalarNat.eq_2, ih]
      change ((m + 1 : ℕ) : ZMod q) + 1 = ((m + 1 + 1 : ℕ) : ZMod q)
      push_cast; ring
  exact h i

/-- k-of-n threshold decryption: any duplicate-free quorum `S` of at least `k` guardians
(`n < q`), holding the shares `f(i + 1)` of the secret key `f(0)` with `deg f < k`, decrypts an
encryption under `K = g^{f(0)}` to `K^σ`. -/
theorem threshold_decrypt_quorum_correct (hnq : n < q) (S : List (Fin n)) (hS : S.Nodup)
    (hkS : k ≤ S.length) (f : Polynomial (ZMod q)) (hf : f.natDegree < k) (σ ξ : ZMod q) :
    thresholdDecryptQ 𝒫 (egEncAt 𝒫 ((𝒫).pow (f.eval 0 : ZMod q)) σ ξ)
        ((S.map (guardianScalar 𝒫)).map fun x => partialDec 𝒫 (f.eval x : ZMod q) ((𝒫).pow ξ))
        (S.map (guardianScalar 𝒫)) =
      (𝒫).gexp ((𝒫).pow (f.eval 0 : ZMod q)) σ := by
  have hinj : ∀ i ∈ S, ∀ j ∈ S, guardianScalar 𝒫 i = guardianScalar 𝒫 j → i = j := by
    intro i _ j _ hij
    rw [guardianScalar_ofModule, guardianScalar_ofModule] at hij
    refine Fin.ext ?_
    have := (ZMod.natCast_eq_natCast_iff' _ _ q).1 hij
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  refine threshold_decrypt_correct g hg n k V hn hk hkn _ (hS.map_on hinj) f ?_ σ ξ
  simp only [List.length_map]
  omega

/-- k-of-n threshold decryption after dealerless key generation: guardian `j` deals the
polynomial `Ps j` (`deg < k`), the joint key is the product of the `g^{Ps j (0)}`, guardian `i`
holds `∑ⱼ Ps j (i + 1)`, and any duplicate-free quorum of at least `k` guardians decrypts to
`K^σ`. -/
theorem threshold_decrypt_dkg_correct (hnq : n < q) (S : List (Fin n)) (hS : S.Nodup)
    (hkS : k ≤ S.length) (Ps : Fin n → Polynomial (ZMod q)) (hPs : ∀ j, (Ps j).natDegree < k)
    (σ ξ : ZMod q) :
    thresholdDecryptQ 𝒫
        (egEncAt 𝒫 (jointKey 𝒫 (List.ofFn fun j => (𝒫).pow ((Ps j).eval 0 : ZMod q))) σ ξ)
        ((S.map (guardianScalar 𝒫)).map fun x =>
          partialDec 𝒫 (∑ j, (Ps j).eval x : ZMod q) ((𝒫).pow ξ))
        (S.map (guardianScalar 𝒫)) =
      (𝒫).gexp (jointKey 𝒫 (List.ofFn fun j => (𝒫).pow ((Ps j).eval 0 : ZMod q))) σ := by
  have hK : jointKey 𝒫 (List.ofFn fun j => (𝒫).pow ((Ps j).eval 0 : ZMod q)) =
      (𝒫).pow ((∑ j, Ps j).eval 0 : ZMod q) := by
    have hl : (List.ofFn fun j => (𝒫).pow ((Ps j).eval 0 : ZMod q)) =
        (List.ofFn fun j => ((Ps j).eval 0 : ZMod q)).map (𝒫).pow :=
      List.map_ofFn.symm
    rw [hl, jointKey_pow]
    congr 1
    have hf : ∀ (l : List (ZMod q)) (a : ZMod q), l.foldl (· + ·) a = a + l.sum := by
      intro l
      induction l with
      | nil => simp
      | cons y l ih => intro a; simp [ih, add_assoc]
    exact (hf _ 0).trans (by rw [zero_add, List.sum_ofFn, Polynomial.eval_finsetSum])
  have hsh : ∀ x : ZMod q, (∑ j, (Ps j).eval x : ZMod q) = (∑ j, Ps j).eval x := fun x =>
    (Polynomial.eval_finsetSum _ _ _).symm
  have hdeg : (∑ j, Ps j).natDegree < k :=
    lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _
      fun j _ => Nat.le_pred_of_lt (hPs j)) (Nat.pred_lt hk.ne')
  rw [hK]
  simp only [hsh]
  exact threshold_decrypt_quorum_correct g hg n k V hn hk hkn hnq S hS hkS _ hdeg σ ξ

end OfModule

end CatCrypt.Crypto.ElectionGuard.Threshold
