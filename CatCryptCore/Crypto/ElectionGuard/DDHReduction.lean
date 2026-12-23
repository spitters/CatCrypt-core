/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.ElectionGuard.NVoterHybrid
public import CatCryptCore.Crypto.ElectionGuard.Security
public import CatCryptCore.Crypto.UCDSL
public import CatCryptCore.Relational.Rules
public import CatCryptCore.Crypto.UCConcrete
public import CatCryptCore.Examples.ElGamalDDHKeyMsg

/-!
# ElGamal IND-CPA ≤ DDH Reduction for ElectionGuard

Proves that the per-ballot DPP IND-CPA advantage is bounded by DDH advantage.

## Overview

For ElGamal encryption `Enc(pk, m, ξ) = (g^ξ, m · g^{sξ})` under fixed key s:

  Adv(Enc(m₀), Enc(m₁)) ≤ DDH_advantage(D₀) + DDH_advantage(D₁)

where Dᵢ is the DDH distinguisher that embeds the DDH challenge as an ElGamal
ciphertext with message mᵢ.

The proof structure follows `ElGamal.lean`:
1. DDH real ∘ D(m) = ElGamal encrypt m (with random key from DDH)
2. DDH random ∘ D(m₀) = DDH random ∘ D(m₁) (bijection coupling)
3. Triangle: IND-CPA ≤ DDH(D₀) + DDH(D₁)

## Key insight

The DDH game samples a RANDOM key (a ← Exp; pk = g^a). The reduction uses
this random key as the election key. This gives a bound AVERAGED over random
keys, which suffices for the security theorem because the election key is
generated randomly by the trustees.

## References

* [ElGamal, A Public Key Cryptosystem, 1985]
* [Boneh & Shoup, A Graduate Course in Applied Cryptography, Ch. 11]

**0 axioms**, **0 sorries**.
-/

@[expose] public section

namespace CatCrypt.Crypto.ElectionGuard.DDHReduction

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.ElectionGuard
open CatCrypt.Crypto.ElectionGuard.Encryption
open CatCrypt.Crypto.ElectionGuard.Security
open CatCrypt.Crypto.ElectionGuard.NVoterHybrid
open CatCrypt.Crypto.UCDSL
open scoped ENNReal

variable {G : Type} (eg : EGParams G)

/-! ## ElGamal Encryption with Random Key

For the DDH reduction, we need the key to be randomly sampled
(as part of the DDH challenge). -/

/-- ElGamal encryption with random key: sample s, encrypt m under g^s.
    Returns (pk, ciphertext) so the adversary sees the public key. -/
noncomputable def elgamal_random_key (m : G) : SPComp (G × @Ciphertext G) :=
  SPComp.bind (SPComp.sample eg.Exp) fun s =>
  SPComp.bind (elgamal_encrypt eg s m) fun ct =>
  SPComp.pure (eg.pow s, ct)

/-! ## DDH Distinguisher -/

/-- DDH distinguisher for ElGamal: given (g^a, g^b, z), construct ciphertext
    (g^b, m · z) and run the adversary.

    If z = g^{ab}: ciphertext = (g^b, m · g^{ab}) = Enc(pk=g^a, m, ξ=b) ← valid
    If z = g^c:    ciphertext = (g^b, m · g^c) ← message-independent -/
noncomputable def egDDH_distinguisher (m : G)
    (A : G × @Ciphertext G → SPComp Bool) (triple : G × G × G) : SPComp Bool :=
  let (ga, gb, z) := triple
  A (ga, (gb, eg.mul m z))

/-! ## DDH Real = ElGamal with Random Key -/

/-- DDH real ∘ D(m) = ElGamal encrypt m with random key.
    Both compute: sample a, sample b, output (g^a, (g^b, m · g^{ab})). -/
theorem ddh_real_eq_elgamal (m : G) (A : G × @Ciphertext G → SPComp Bool) :
    (DDH_real eg).bind (egDDH_distinguisher eg m A) =
    (elgamal_random_key eg m).bind A := by
  unfold DDH_real egDDH_distinguisher elgamal_random_key elgamal_encrypt gpow
  simp only [SPComp.bind_assoc, SPComp.pure_bind]

/-! ## DDH Random is Message-Independent (Bijection Coupling) -/

/-- For any two messages m₀, m₁: DDH_random ∘ D(m₀) = DDH_random ∘ D(m₁).

    When z = g^c for random c, the ciphertext (g^b, m · g^c) has a random
    second component (since c ↦ m · g^c is a bijection). Therefore the
    distribution is independent of m.

    Proof: bijection coupling via `liftR_uniform_bij`. -/
theorem ddh_random_message_indep (m₀ m₁ : G)
    (A : G × @Ciphertext G → SPComp Bool) :
    (DDH_random eg).bind (egDDH_distinguisher eg m₀ A) =
    (DDH_random eg).bind (egDDH_distinguisher eg m₁ A) := by
  -- Expand to explicit form
  have expand : ∀ m, (DDH_random eg).bind (egDDH_distinguisher eg m A) =
      (SPComp.sample eg.Exp).bind fun a =>
      (SPComp.sample eg.Exp).bind fun b =>
      (SPComp.sample eg.Exp).bind fun c =>
      A (eg.pow a, (eg.pow b, eg.mul m (eg.pow c))) := by
    intro m
    unfold DDH_random egDDH_distinguisher
    simp only [SPComp.bind_assoc, SPComp.pure_bind]
  rw [expand, expand]
  -- Couple a with a and b with b (reflexive), then c with bijection
  funext h
  ssprove_distr_simp
  apply liftR_eq_implies_eq
  -- Couple a
  apply liftR_bind (liftR_refl _)
  intro a a' haa'; rw [haa']
  -- Couple b
  apply liftR_bind (liftR_refl _)
  intro b b' hbb'; rw [hbb']
  -- Couple c with bijection: m₀ · g^c = m₁ · g^c'
  have mul_bij : ∀ m, Function.Bijective (fun (c : eg.Exp) => eg.mul m (eg.pow c)) := by
    intro m
    constructor
    · -- Injective
      intro c1 c2 heq
      have cancel : ∀ x, eg.mul (eg.inv m) (eg.mul m x) = x := fun x => by
        rw [← eg.mul_assoc, eg.mul_comm (eg.inv m) m, eg.mul_inv, eg.mul_comm, eg.mul_one]
      simp only at heq
      have hp : eg.pow c1 = eg.pow c2 := by
        calc eg.pow c1 = eg.mul (eg.inv m) (eg.mul m (eg.pow c1)) := (cancel _).symm
          _ = eg.mul (eg.inv m) (eg.mul m (eg.pow c2)) := by rw [heq]
          _ = eg.pow c2 := cancel _
      exact eg.pow_bij.1 hp
    · -- Surjective
      intro y
      obtain ⟨x, hx⟩ := eg.pow_bij.2 (eg.mul (eg.inv m) y)
      exact ⟨x, by
        calc eg.mul m (eg.pow x) = eg.mul m (eg.mul (eg.inv m) y) := by rw [hx]
          _ = eg.mul (eg.mul m (eg.inv m)) y := by rw [eg.mul_assoc]
          _ = eg.mul eg.one y := by rw [eg.mul_inv]
          _ = y := by rw [eg.mul_comm, eg.mul_one]⟩
  let msgBij : eg.Exp ≃ eg.Exp :=
    (Equiv.ofBijective _ (mul_bij m₀)).trans
    (Equiv.ofBijective _ (mul_bij m₁)).symm
  apply liftR_bind (liftR_uniform_bij msgBij)
  intro c c' hcc'
  rw [← hcc']
  -- Key: m₀ · g^c = m₁ · g^(msgBij c)
  have heq : eg.mul m₀ (eg.pow c) = eg.mul m₁ (eg.pow (msgBij c)) := by
    simp only [msgBij, Equiv.trans_apply]
    let e₁ := Equiv.ofBijective _ (mul_bij m₁)
    let e₀ := Equiv.ofBijective _ (mul_bij m₀)
    have h1 : eg.mul m₁ (eg.pow (e₁.symm (e₀ c))) = e₁ (e₁.symm (e₀ c)) := rfl
    have h2 : e₁ (e₁.symm (e₀ c)) = e₀ c := e₁.apply_symm_apply (e₀ c)
    have h3 : e₀ c = eg.mul m₀ (eg.pow c) := rfl
    simp only [e₁, e₀] at h1 h2 h3
    rw [h1, h2, h3]
  conv_lhs => rw [heq]
  exact liftR_refl _

/-! ## Main IND-CPA ≤ DDH Theorem -/

/-- **ElGamal IND-CPA ≤ 2 × DDH** (with random key):

    Adv(ElGamal(m₀), ElGamal(m₁)) ≤ DDH(D(m₀)) + DDH(D(m₁))

    The proof proceeds by game hopping:
    - Game 0 = ElGamal(m₀) = DDH_real ∘ D(m₀)
    - Game 1 = DDH_random ∘ D(m₀) = DDH_random ∘ D(m₁)   [message indep]
    - Game 2 = DDH_real ∘ D(m₁) = ElGamal(m₁)

    |Game0 - Game2| ≤ |Game0 - Game1| + |Game1 - Game2|
                    = DDH(D(m₀)) + DDH(D(m₁)) -/
theorem elgamal_indcpa_le_ddh (m₀ m₁ : G) (A : G × @Ciphertext G → SPComp Bool) :
    AdvantageA (elgamal_random_key eg m₀) (elgamal_random_key eg m₁) A ≤
    DDH_advantage eg (egDDH_distinguisher eg m₀ A) +
    DDH_advantage eg (egDDH_distinguisher eg m₁ A) := by
  unfold AdvantageA DDH_advantage
  -- Rewrite ElGamal games to DDH ∘ D
  rw [← ddh_real_eq_elgamal eg m₀ A, ← ddh_real_eq_elgamal eg m₁ A]
  -- Triangle inequality with DDH_random as intermediate
  grind [ddh_random_message_indep eg m₀ m₁ A, advantage_symm]

/-! ## Corollary: DPP IND-CPA = ElGamal IND-CPA -/

/-- **DPP IND-CPA = ElGamal IND-CPA** (fixed key):

    For fixed key s, the per-ballot DPP advantage equals the ElGamal
    advantage on messages g^{sσ₀} vs g^{sσ₁}. This is an EQUALITY. -/
theorem dpp_indcpa_eq_elgamal (s σ₀ σ₁ : eg.Exp)
    (A : @Ciphertext G → SPComp Bool) :
    Advantage (SPComp.bind (dpp_encrypt eg s σ₀) A)
              (SPComp.bind (dpp_encrypt eg s σ₁) A) =
    Advantage (SPComp.bind (elgamal_encrypt eg s (gpow eg s σ₀)) A)
              (SPComp.bind (elgamal_encrypt eg s (gpow eg s σ₁)) A) := by
  rw [dpp_eq_elgamal, dpp_eq_elgamal]

/-! ## n-Voter Privacy under a Random Key, Reduced to DDH -/

section RandomKey

open CatCryptCore.Examples.CyclicGroupDDH (CyclicGroup DDH_Advantage DDHTriple)
open CatCryptCore.Examples.ElGamalDDH (ElGamal_INDCPA_keyMsg ReductionKeyMsg ElGamalScheme)
open CatCrypt.Crypto.HybridArgument

/-- Hybrid `i` of the ballot loop followed by `B` is the per-ballot encryption of `votes[i]`
followed by the SLIDE adversary. -/
theorem egBallotHybrid_bind_enc (K : G) (votes : List eg.Exp) (i : ℕ) (hi : i < votes.length)
    (B : List (@Ciphertext G) → SPComp Bool) :
    (egBallotHybrid eg K votes i).bind B =
      (egEncrypt eg K votes[i]).bind (egSlideAdv eg K votes i B) := by
  unfold egBallotHybrid
  rw [egBallotLoop_decomp_enc eg K i votes hi]
  have hmin : min i votes.length = i := by omega
  simp only [SPComp.bind_assoc, SPComp.pure_bind]
  rw [SPComp.isPure_bind_comm (egDummyList eg K i) (egEncrypt eg K votes[i])
    (fun pre c => (egEncList eg K (votes.drop (i + 1))).bind fun suf => B (pre ++ [c] ++ suf))
    (egDummyList_isPure eg K i) (egEncrypt_isPure eg K votes[i])]
  congr 1; funext c
  simp only [egSlideAdv, hmin, SPComp.monad_bind_eq]

/-- Hybrid `i + 1` of the ballot loop followed by `B` is the per-ballot encryption of `0`
followed by the SLIDE adversary. -/
theorem egBallotHybrid_succ_bind_dummy (K : G) (votes : List eg.Exp) (i : ℕ)
    (hi : i < votes.length) (B : List (@Ciphertext G) → SPComp Bool) :
    (egBallotHybrid eg K votes (i + 1)).bind B =
      (egEncrypt eg K eg.expZero).bind (egSlideAdv eg K votes i B) := by
  unfold egBallotHybrid
  rw [egBallotLoop_decomp_dummy eg K i votes hi]
  have hmin : min i votes.length = i := by omega
  simp only [SPComp.bind_assoc, SPComp.pure_bind]
  rw [SPComp.isPure_bind_comm (egDummyList eg K i) (egEncrypt eg K eg.expZero)
    (fun pre c => (egEncList eg K (votes.drop (i + 1))).bind fun suf => B (pre ++ [c] ++ suf))
    (egDummyList_isPure eg K i) (egEncrypt_isPure eg K eg.expZero)]
  congr 1; funext c
  simp only [egSlideAdv, hmin, SPComp.monad_bind_eq]

/-- The real privacy game: a uniform secret key `s`, the public key `K = g^s` and the
encryptions of `votes` under `K`. -/
noncomputable def egPrivGame (votes : List eg.Exp) : SPComp (G × List (@Ciphertext G)) :=
  SPComp.bind (SPComp.sample eg.Exp) fun s =>
    (egEncList eg (eg.pow s) votes).bind fun cts => SPComp.pure (eg.pow s, cts)

/-- The dummy privacy game: a uniform secret key `s`, the public key `K = g^s` and `n`
encryptions of `0` under `K`. -/
noncomputable def egPrivDummy (n : ℕ) : SPComp (G × List (@Ciphertext G)) :=
  SPComp.bind (SPComp.sample eg.Exp) fun s =>
    (egDummyList eg (eg.pow s) n).bind fun cts => SPComp.pure (eg.pow s, cts)

/-- The SLIDE adversary of position `i` with the public key: on `(K, ct)` it embeds `ct` at
position `i` of the ballots under `K` and runs `A` on `K` and the ballots. -/
noncomputable def egSlideAdvPk (votes : List eg.Exp) (i : ℕ)
    (A : G × List (@Ciphertext G) → SPComp Bool) (p : G × @Ciphertext G) : SPComp Bool :=
  egSlideAdv eg p.1 votes i (fun cts => A (p.1, cts)) p.2

/-- The DDH adversary for one ballot with vote `σ`: core `ReductionKeyMsg` with the
key-dependent message `K ↦ K^σ`. -/
noncomputable def egBallotDDH (σ : eg.Exp) (B : G × @Ciphertext G → SPComp Bool) :
    DDHTriple G → SPComp Bool :=
  @ReductionKeyMsg G eg.toCyclicGroup (fun K => eg.gexp K σ) B

/-- The key-dependent-message game of core ElGamal followed by `B`, as a key sample and an
encryption. -/
theorem keyMsg_bind_sample (m : G → G) (B : G × @Ciphertext G → SPComp Bool) :
    (@ElGamal_INDCPA_keyMsg G eg.toCyclicGroup m).bind B =
      SPComp.bind (SPComp.sample eg.Exp) fun s =>
        (@ElGamalScheme.encrypt G eg.toCyclicGroup (eg.pow s) (m (eg.pow s))).bind fun ct =>
          B (eg.pow s, ct) := by
  unfold ElGamal_INDCPA_keyMsg ElGamalScheme.keyGen
  simp only [SPComp.monad_bind_eq, SPComp.monad_pure_eq, SPComp.bind_assoc, SPComp.pure_bind]

/-- **n-voter ballot privacy reduced to DDH.** For every adversary `A` on the public key and the
ballots, the advantage between the real and the dummy privacy games is at most the sum over the
ballots of the DDH advantages of two explicit reductions built from `A`. -/
theorem eg_n_voter_privacy_ddh (votes : List eg.Exp)
    (A : G × List (@Ciphertext G) → SPComp Bool) :
    AdvantageA (egPrivGame eg votes) (egPrivDummy eg votes.length) A ≤
      ∑ i : Fin votes.length,
        (@DDH_Advantage G eg.toCyclicGroup (egBallotDDH eg votes[i] (egSlideAdvPk eg votes i A)) +
          @DDH_Advantage G eg.toCyclicGroup
            (egBallotDDH eg eg.expZero (egSlideAdvPk eg votes i A))) := by
  let H : ℕ → SPComp (G × List (@Ciphertext G)) := fun i =>
    SPComp.bind (SPComp.sample eg.Exp) fun s =>
      (egBallotHybrid eg (eg.pow s) votes i).bind fun cts => SPComp.pure (eg.pow s, cts)
  have h0 : H 0 = egPrivGame eg votes := by
    simp only [H, egBallotHybrid_zero]; rfl
  have hn : H votes.length = egPrivDummy eg votes.length := by
    simp only [H, egBallotHybrid_length]; rfl
  have hstep : ∀ i (hi : i < votes.length), AdvantageA (H i) (H (i + 1)) A =
      AdvantageA (@ElGamal_INDCPA_keyMsg G eg.toCyclicGroup (fun K => eg.gexp K votes[i]))
        (@ElGamal_INDCPA_keyMsg G eg.toCyclicGroup (fun K => eg.gexp K eg.expZero))
        (egSlideAdvPk eg votes i A) := by
    intro i hi
    unfold AdvantageA
    simp only [H, keyMsg_bind_sample, SPComp.bind_assoc, SPComp.pure_bind,
      egBallotHybrid_bind_enc eg _ votes i hi, egBallotHybrid_succ_bind_dummy eg _ votes i hi,
      egEncrypt_eq_elgamal]
    rfl
  rw [← h0, ← hn]
  refine (advantage_hybrid_dep H A votes.length).trans ?_
  rw [← Fin.sum_univ_eq_sum_range (fun i => AdvantageA (H i) (H (i + 1)) A)]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hstep i i.isLt]
  exact @CatCryptCore.Examples.ElGamalDDH.elgamal_indcpa_keyMsg_security G eg.toCyclicGroup _ _ _

end RandomKey

end CatCrypt.Crypto.ElectionGuard.DDHReduction
