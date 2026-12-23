/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.ElectionGuard.Encryption
public import CatCryptCore.Crypto.HybridArgument

/-!
# N-Voter Hybrid Argument for ElectionGuard

Proves the n-voter ballot privacy bound for ElectionGuard/Helios under a fixed
election public key `K`:

  Adv(real, ideal) A ≤ ∑ i < n, perBallotAdvantage K votes[i] (egSlideAdv i A)

(`eg_n_voter_privacy_sum`), and `n × ε` when every step at `A` is bounded by
`ε` (`eg_n_voter_privacy`). Ballots are encrypted from the public key alone
(`egEncrypt`); the key `K = g^s` gives the secret-key form `dpp_encrypt s`
(`egEncrypt_pow`).

## Approach

Follows the SLIDE/hybrid-loop pattern from `PKE/OneToMany.lean`:
1. Define `egBallotLoop` recursively with a threshold/position counter
2. Boundary conditions: threshold 0 = all real, threshold n = all dummy
3. Decomposition: split at position i into prefix + core + suffix
4. Per-step bound via `isPure_bind_comm` (Fubini for SPComp)
5. Compose via `advantage_hybrid_dep`

This avoids `List.mapM` (which requires `LawfulMonad` for lemmas).

## References

* [Cortier et al., Ballot privacy for Helios, S&P 2017]
* [Larsen & Schurmann, Mechanizing Nested Hybrid Arguments, CSF 2025]

**0 axioms**, **0 sorries**.
-/

@[expose] public section

namespace CatCrypt.Crypto.ElectionGuard.NVoterHybrid

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.ElectionGuard
open CatCrypt.Crypto.ElectionGuard.Encryption
open CatCrypt.Crypto.HybridArgument
open scoped ENNReal

variable {G : Type} (eg : EGParams G)

/-! ## Recursive Ballot Operations -/

/-- Encrypt a list of votes under the public key `K`. -/
noncomputable def egEncList (K : G) : List eg.Exp → SPComp (List (@Ciphertext G))
  | [] => SPComp.pure []
  | σ :: σs => do
    let ct ← egEncrypt eg K σ
    let cts ← egEncList K σs
    SPComp.pure (ct :: cts)

/-- Sample `n` dummy encryptions (encrypt zero) under the public key `K`. -/
noncomputable def egDummyList (K : G) : ℕ → SPComp (List (@Ciphertext G))
  | 0 => SPComp.pure []
  | n + 1 => do
    let ct ← egEncrypt eg K eg.expZero
    let cts ← egDummyList K n
    SPComp.pure (ct :: cts)

/-! ## Hybrid Loop -/

/-- Ballot hybrid loop: positions `j < threshold` get dummy encryption,
    positions `j ≥ threshold` get real encryption.

    Mirrors `hybridLoop` from `PKE/Scheme.lean`. -/
noncomputable def egBallotLoop (K : G) (threshold : ℕ) :
    ℕ → List eg.Exp → SPComp (List (@Ciphertext G))
  | _, [] => SPComp.pure []
  | j, σ :: σs => do
    let ct ← if j < threshold then egEncrypt eg K eg.expZero else egEncrypt eg K σ
    let cts ← egBallotLoop K threshold (j + 1) σs
    SPComp.pure (ct :: cts)

/-- Ballot hybrid game at index `i`: first `i` ballots are dummy, rest are real. -/
noncomputable def egBallotHybrid (K : G) (votes : List eg.Exp) (i : ℕ) :
    SPComp (List (@Ciphertext G)) :=
  egBallotLoop eg K i 0 votes

/-! ## Boundary Conditions -/

theorem egBallotLoop_zero_eq_encList (K : G) (j : ℕ) (votes : List eg.Exp) :
    egBallotLoop eg K 0 j votes = egEncList eg K votes := by
  induction votes generalizing j with
  | nil => simp [egBallotLoop, egEncList]
  | cons σ σs ih =>
    simp only [egBallotLoop, Nat.not_lt_zero, ↓reduceIte, egEncList, SPComp.monad_bind_eq]
    congr 1; funext ct; congr 1; exact ih (j + 1)

/-- Boundary: hybrid at 0 = all real encryptions. -/
theorem egBallotHybrid_zero (K : G) (votes : List eg.Exp) :
    egBallotHybrid eg K votes 0 = egEncList eg K votes :=
  egBallotLoop_zero_eq_encList eg K 0 votes

theorem egBallotLoop_length_eq_dummyList (K : G) (j : ℕ) (votes : List eg.Exp) :
    egBallotLoop eg K (j + votes.length) j votes = egDummyList eg K votes.length := by
  induction votes generalizing j with
  | nil => simp [egBallotLoop, egDummyList]
  | cons σ σs ih =>
    simp only [egBallotLoop, List.length_cons, egDummyList, SPComp.monad_bind_eq]
    have hlt : j < j + (σs.length + 1) := by omega
    simp only [hlt, ↓reduceIte]
    congr 1; funext ct; congr 1
    rw [show j + (σs.length + 1) = (j + 1) + σs.length from by omega]
    exact ih (j + 1)

/-- Boundary: hybrid at length = all dummy encryptions. -/
theorem egBallotHybrid_length (K : G) (votes : List eg.Exp) :
    egBallotHybrid eg K votes votes.length = egDummyList eg K votes.length := by
  unfold egBallotHybrid
  have h := egBallotLoop_length_eq_dummyList eg K 0 votes
  simp only [Nat.zero_add] at h
  exact h

/-! ## Structural Helpers -/

/-- Shifting both threshold and position by 1 is a no-op. -/
theorem egBallotLoop_shift (K : G) (i j : ℕ) (votes : List eg.Exp) :
    egBallotLoop eg K (i + 1) (j + 1) votes = egBallotLoop eg K i j votes := by
  induction votes generalizing j with
  | nil => simp [egBallotLoop]
  | cons σ σs ih =>
    simp only [egBallotLoop]
    have : j + 1 < i + 1 ↔ j < i := by omega
    by_cases hji : j < i
    · simp only [this.mpr hji, ↓reduceIte, hji, SPComp.monad_bind_eq]
      congr 1; funext ct; congr 1; exact ih (j + 1)
    · simp only [show ¬(j + 1 < i + 1) from by omega, ↓reduceIte, hji, SPComp.monad_bind_eq]
      congr 1; funext ct; congr 1; exact ih (j + 1)

/-- When threshold ≤ position, egBallotLoop encrypts everything = egEncList. -/
theorem egBallotLoop_suffix_eq_encList (K : G) (i j : ℕ)
    (votes : List eg.Exp) (hj : i ≤ j) :
    egBallotLoop eg K i j votes = egEncList eg K votes := by
  induction votes generalizing j with
  | nil => simp [egBallotLoop, egEncList]
  | cons σ σs ih =>
    simp only [egBallotLoop, egEncList]
    have : ¬(j < i) := by omega
    simp only [this, ↓reduceIte, SPComp.monad_bind_eq]
    congr 1; funext ct; congr 1; exact ih (j + 1) (by omega)

/-! ## IsPure Proofs -/

/-- DPP encryption is pure (only sampling + pure). -/
theorem dpp_encrypt_isPure (s σ : eg.Exp) : SPComp.IsPure (dpp_encrypt eg s σ) := by
  solve_by_elim only [*, CatCrypt.Core.SPComp.bind_isPure, CatCrypt.Core.SPComp.pure_isPure,
      CatCrypt.Core.SPComp.sample_isPure, CatCrypt.Core.SPComp.fail_isPure]

/-- Encryption under a public key is pure (only sampling + pure). -/
theorem egEncrypt_isPure (K : G) (σ : eg.Exp) : SPComp.IsPure (egEncrypt eg K σ) := by
  solve_by_elim only [*, CatCrypt.Core.SPComp.bind_isPure, CatCrypt.Core.SPComp.pure_isPure,
      CatCrypt.Core.SPComp.sample_isPure, CatCrypt.Core.SPComp.fail_isPure]

/-- egEncList is pure. -/
theorem egEncList_isPure (K : G) : ∀ votes, SPComp.IsPure (egEncList eg K votes)
  | [] => SPComp.pure_isPure []
  | σ :: σs => by
    change SPComp.IsPure (SPComp.bind (egEncrypt eg K σ) fun ct =>
      SPComp.bind (egEncList eg K σs) fun cts => SPComp.pure (ct :: cts))
    exact SPComp.bind_isPure (egEncrypt_isPure eg K σ) fun ct =>
      SPComp.bind_isPure (egEncList_isPure K σs) fun cts =>
        SPComp.pure_isPure (ct :: cts)

/-- egDummyList is pure. -/
theorem egDummyList_isPure (K : G) : ∀ n, SPComp.IsPure (egDummyList eg K n)
  | 0 => SPComp.pure_isPure []
  | n + 1 => by
    change SPComp.IsPure (SPComp.bind (egEncrypt eg K eg.expZero) fun ct =>
      SPComp.bind (egDummyList eg K n) fun cts => SPComp.pure (ct :: cts))
    exact SPComp.bind_isPure (egEncrypt_isPure eg K eg.expZero) fun ct =>
      SPComp.bind_isPure (egDummyList_isPure K n) fun cts =>
        SPComp.pure_isPure (ct :: cts)

/-- egBallotLoop is pure. -/
theorem egBallotLoop_isPure (K : G) (i j : ℕ) :
    ∀ votes, SPComp.IsPure (egBallotLoop eg K i j votes)
  | [] => SPComp.pure_isPure []
  | σ :: σs => by
    simp only [egBallotLoop, SPComp.monad_bind_eq]
    split <;> exact SPComp.bind_isPure
      (egEncrypt_isPure eg K _)
      (fun ct => SPComp.bind_isPure (egBallotLoop_isPure K i (j + 1) σs)
        (fun cts => SPComp.pure_isPure (ct :: cts)))

/-! ## Decomposition Lemmas

    Show that `egBallotLoop` at position i decomposes as:
    prefix (dummy) + core (enc or dummy at position i) + suffix (real) -/

theorem egBallotLoop_decomp_enc (K : G) :
    ∀ (i : ℕ) (votes : List eg.Exp) (hi : i < votes.length),
    egBallotLoop eg K i 0 votes =
    (egDummyList eg K i).bind fun pre =>
    (egEncrypt eg K votes[i]).bind fun c =>
    (egEncList eg K (votes.drop (i + 1))).bind fun suf =>
    SPComp.pure (pre ++ [c] ++ suf)
  | 0, σ :: σs, _ => by
    simp only [egBallotLoop, Nat.not_lt_zero, ↓reduceIte, SPComp.monad_bind_eq,
               egDummyList, SPComp.pure_bind, List.getElem_cons_zero, List.drop,
               List.nil_append]
    congr 1; funext ct; rw [egBallotLoop_suffix_eq_encList eg K 0 1 σs (by omega)]; rfl
  | i + 1, σ :: σs, hi => by
    simp only [egBallotLoop, Nat.zero_lt_succ, ↓reduceIte, SPComp.monad_bind_eq]
    conv_lhs => arg 2; ext ct0; arg 1; rw [egBallotLoop_shift]
    have hσs : i < σs.length := by simp at hi; omega
    simp_rw [egBallotLoop_decomp_enc K i σs hσs]
    simp only [SPComp.bind_assoc, SPComp.pure_bind]
    conv_rhs =>
      rw [egDummyList]; simp only [SPComp.monad_bind_eq, SPComp.bind_assoc, SPComp.pure_bind]
    rfl

theorem egBallotLoop_decomp_dummy (K : G) :
    ∀ (i : ℕ) (votes : List eg.Exp) (_hi : i < votes.length),
    egBallotLoop eg K (i + 1) 0 votes =
    (egDummyList eg K i).bind fun pre =>
    (egEncrypt eg K eg.expZero).bind fun c =>
    (egEncList eg K (votes.drop (i + 1))).bind fun suf =>
    SPComp.pure (pre ++ [c] ++ suf)
  | 0, σ :: σs, _ => by
    simp only [egBallotLoop, Nat.zero_lt_succ, ↓reduceIte, SPComp.monad_bind_eq,
               egDummyList, SPComp.pure_bind, List.drop, List.nil_append]
    congr 1; funext ct; rw [egBallotLoop_suffix_eq_encList eg K 1 1 σs (by omega)]; rfl
  | i + 1, σ :: σs, _hi => by
    simp only [egBallotLoop, show (0 : ℕ) < i + 2 from by omega, ↓reduceIte, SPComp.monad_bind_eq]
    conv_lhs => arg 2; ext ct0; arg 1
                rw [show i + 2 = (i + 1) + 1 from by omega, egBallotLoop_shift]
    have hσs : i < σs.length := by simp at _hi; omega
    simp_rw [egBallotLoop_decomp_dummy K i σs hσs]
    simp only [SPComp.bind_assoc, SPComp.pure_bind]
    conv_rhs =>
      rw [egDummyList]; simp only [SPComp.monad_bind_eq, SPComp.bind_assoc, SPComp.pure_bind]
    rfl

/-! ## SLIDE Adversary -/

/-- SLIDE adversary: embeds a single ciphertext into the full ballot context.
    Samples `min i votes.length` dummy prefix ciphertexts,
    encrypts suffix votes from position `i + 1` onward. -/
noncomputable def egSlideAdv (K : G) (votes : List eg.Exp) (i : ℕ)
    (A : List (@Ciphertext G) → SPComp Bool) (ct : @Ciphertext G) : SPComp Bool := do
  let pre ← egDummyList eg K (min i votes.length)
  let suf ← egEncList eg K (votes.drop (i + 1))
  A (pre ++ [ct] ++ suf)

/-! ## Per-Step Advantage Bound -/

/-- **Per-step advantage equality**: adjacent hybrid advantage equals the
    per-ballot IND-CPA advantage embedded via the SLIDE adversary.

    Requires IsPure to commute prefix sampling past the core encryption. -/
theorem egHybrid_step_eq (K : G) (votes : List eg.Exp) (i : ℕ)
    (hi : i < votes.length) (A : List (@Ciphertext G) → SPComp Bool) :
    AdvantageA (egBallotHybrid eg K votes i) (egBallotHybrid eg K votes (i + 1)) A =
    AdvantageA (egEncrypt eg K votes[i]) (egEncrypt eg K eg.expZero)
      (egSlideAdv eg K votes i A) := by
  unfold egBallotHybrid AdvantageA
  rw [egBallotLoop_decomp_enc eg K i votes hi, egBallotLoop_decomp_dummy eg K i votes hi]
  have hmin : min i votes.length = i := by grind
  -- Show both bound computations are equal by swapping prefix past core (IsPure)
  have heq_enc : ((egDummyList eg K i).bind fun pre => (egEncrypt eg K votes[i]).bind fun c =>
      (egEncList eg K (votes.drop (i + 1))).bind fun suf =>
      SPComp.pure (pre ++ [c] ++ suf)).bind A =
    (egEncrypt eg K votes[i]).bind (egSlideAdv eg K votes i A) := by
    simp only [SPComp.bind_assoc, SPComp.pure_bind]
    rw [SPComp.isPure_bind_comm (egDummyList eg K i) (egEncrypt eg K votes[i])
      (fun pre c => (egEncList eg K (votes.drop (i + 1))).bind fun suf =>
        A (pre ++ [c] ++ suf))
      (egDummyList_isPure eg K i) (egEncrypt_isPure eg K votes[i])]
    congr 1; funext c
    simp only [egSlideAdv, hmin, SPComp.monad_bind_eq]
  have heq_dummy : ((egDummyList eg K i).bind fun pre =>
      (egEncrypt eg K eg.expZero).bind fun c =>
      (egEncList eg K (votes.drop (i + 1))).bind fun suf =>
      SPComp.pure (pre ++ [c] ++ suf)).bind A =
    (egEncrypt eg K eg.expZero).bind (egSlideAdv eg K votes i A) := by
    simp only [SPComp.bind_assoc, SPComp.pure_bind]
    rw [SPComp.isPure_bind_comm (egDummyList eg K i) (egEncrypt eg K eg.expZero)
      (fun pre c => (egEncList eg K (votes.drop (i + 1))).bind fun suf =>
        A (pre ++ [c] ++ suf))
      (egDummyList_isPure eg K i) (egEncrypt_isPure eg K eg.expZero)]
    congr 1; funext c
    simp only [egSlideAdv, hmin, SPComp.monad_bind_eq]
  change Advantage _ _ = Advantage _ _
  simp_all

/-- **Per-step advantage bound**: adjacent hybrid advantage ≤ per-ballot advantage. -/
theorem egHybrid_step_bound (K : G) (votes : List eg.Exp) (i : ℕ)
    (hi : i < votes.length) (A : List (@Ciphertext G) → SPComp Bool) :
    AdvantageA (egBallotHybrid eg K votes i) (egBallotHybrid eg K votes (i + 1)) A ≤
    AdvantageA (egEncrypt eg K votes[i]) (egEncrypt eg K eg.expZero)
      (egSlideAdv eg K votes i A) :=
  (egHybrid_step_eq eg K votes i hi A).le

/-! ## Main n-Voter Theorem -/

/-- **Per-ballot IND-CPA advantage** under the public key `K`: distinguishing an
encryption of the vote `σ` from an encryption of `0`. -/
noncomputable def perBallotAdvantage (K : G) (σ : eg.Exp)
    (A : @Ciphertext G → SPComp Bool) : ℝ≥0∞ :=
  Advantage (SPComp.bind (egEncrypt eg K σ) A)
            (SPComp.bind (egEncrypt eg K eg.expZero) A)

/-- **N-voter ballot privacy** (main theorem):

    Adv(egEncList votes, egDummyList n) ≤ n × ε

    where ε bounds the per-ballot IND-CPA advantage of each SLIDE adversary.
    Each hybrid step changes one ballot from real to dummy, and the
    SLIDE adversary embeds this into the full ballot context. -/
theorem eg_n_voter_privacy (K : G) (votes : List eg.Exp) (ε : ℝ≥0∞)
    (A : List (@Ciphertext G) → SPComp Bool)
    (hstep : ∀ i (hi : i < votes.length),
      AdvantageA (egEncrypt eg K votes[i]) (egEncrypt eg K eg.expZero)
        (egSlideAdv eg K votes i A) ≤ ε) :
    AdvantageA (egEncList eg K votes) (egDummyList eg K votes.length) A ≤
      votes.length * ε := by
  rw [← egBallotHybrid_zero eg K votes, ← egBallotHybrid_length eg K votes]
  exact advantage_hybrid_uniform (egBallotHybrid eg K votes) A votes.length ε
    (fun i hi => (egHybrid_step_eq eg K votes i hi A).le.trans (hstep i hi))

/-- **N-voter privacy as a sum of per-ballot advantages**: the n-voter advantage
    of `A` is at most the sum over positions `i` of the per-ballot advantage
    of the SLIDE adversary `egSlideAdv eg K votes i A` on ballot `votes[i]`.

    The per-ballot games encrypt under the fixed public key `K`. -/
theorem eg_n_voter_privacy_sum (K : G) (votes : List eg.Exp)
    (A : List (@Ciphertext G) → SPComp Bool) :
    AdvantageA (egEncList eg K votes) (egDummyList eg K votes.length) A ≤
      ∑ i : Fin votes.length, perBallotAdvantage eg K votes[i] (egSlideAdv eg K votes i A) := by
  rw [← egBallotHybrid_zero eg K votes, ← egBallotHybrid_length eg K votes]
  refine (advantage_hybrid_dep (egBallotHybrid eg K votes) A votes.length).trans (le_of_eq ?_)
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => AdvantageA (egBallotHybrid eg K votes i) (egBallotHybrid eg K votes (i + 1)) A)]
  exact Finset.sum_congr rfl fun i _ => egHybrid_step_eq eg K votes i i.isLt A

/-! ## Connection to DPP = ElGamal -/

/-- Per-ballot advantage under the key `K = g^s` equals the ElGamal IND-CPA advantage on
`K^σ` against `K^0`. This is an equality, by `egEncrypt_pow` and `dpp_eq_elgamal`. -/
theorem perBallot_eq_elgamal (s σ : eg.Exp) (A : @Ciphertext G → SPComp Bool) :
    perBallotAdvantage eg (eg.pow s) σ A =
    Advantage (SPComp.bind (elgamal_encrypt eg s (gpow eg s σ)) A)
              (SPComp.bind (elgamal_encrypt eg s (gpow eg s eg.expZero)) A) := by
  unfold perBallotAdvantage
  simp only [egEncrypt_pow, dpp_eq_elgamal]

/-! ## IsPure for the Full Games -/

/-- The real ballot game is pure (for UC bridging). -/
theorem egEncList_isPure' (K : G) (votes : List eg.Exp) :
    SPComp.IsPure (egEncList eg K votes) :=
  egEncList_isPure eg K votes

/-- The ideal ballot game is pure (for UC bridging). -/
theorem egDummyList_isPure' (K : G) (n : ℕ) :
    SPComp.IsPure (egDummyList eg K n) :=
  egDummyList_isPure eg K n

end CatCrypt.Crypto.ElectionGuard.NVoterHybrid
