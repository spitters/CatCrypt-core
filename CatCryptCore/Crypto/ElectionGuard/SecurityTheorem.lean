/-
Copyright (c) 2024 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.ElectionGuard.DDHReduction
public import CatCryptCore.Crypto.ElectionGuard.Tally
public import CatCryptCore.Crypto.Voting.FVote
public import CatCryptCore.Crypto.UCConcreteSim

/-!
# ElectionGuard UC Security Theorem

ElectionGuard UC-emulates the ideal voting functionality F_VOTE (`FVote.vote_ideal`), which
leaks the vote total and the number of voters.

## Real world

The public board `EgBoard G = G × List Ciphertext × G`: the joint public key `K`, the encrypted
ballots under `K`, and the decrypted tally `K^T` with `T` the vote total.

* `egBoardSpec` — the board over abstract `EGParams`: a uniform secret `s`, `K = g^s`, the
  ballots and `K^T`.
* `egBoardDKG` — the board of the protocol over `EGParams.ofModule`: `n` guardians deal
  polynomials of degree `< k`, `K` is the product of the commitments to their constant terms,
  and a quorum `S` of at least `k` guardians decrypts the tally ciphertext by Lagrange
  combination of partial decryptions.

## Simulator

`egSim` receives the leak `(T, n)`, samples its own key `s'`, and gives the adversary
`(g^{s'}, n encryptions of 0 under g^{s'}, (g^{s'})^T)`. It holds no secret of the real world.

## Main results

* `egBoardDKG_eq_spec` — the protocol board equals the abstract board (threshold decryption
  correctness and uniformity of the sum of the guardians' secrets).
* `electionguard_uc_spec` — `egBoardSpec` UC-emulates F_VOTE with simulator `egSim`; the bound
  is the sum over the ballots of two DDH advantages of explicit reductions (`egBoardBound`).
* `electionguard_uc` — the same statement for `egBoardDKG`.

## References

* [ElectionGuard 2.1 Spec, §4 — Security Analysis]
* [Canetti, Universally Composable Security, 2001]
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.ElectionGuard.SecurityTheorem

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.ElectionGuard
open CatCrypt.Crypto.ElectionGuard.Encryption
open CatCrypt.Crypto.ElectionGuard.NVoterHybrid
open CatCrypt.Crypto.ElectionGuard.DDHReduction
open CatCrypt.Crypto.ElectionGuard.Threshold
open CatCrypt.Crypto.ElectionGuard.Tally
open CatCrypt.Crypto.Voting.FVote
open CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCDSL
open CatCryptCore.Examples.CyclicGroupDDH (DDH_Advantage)
open scoped ENNReal

variable {G : Type} (eg : EGParams G)

/-! ## F_VOTE parameters, board and simulator -/

/-- F_VOTE parameters of ElectionGuard: a vote and the tally are exponents, and the tally is
the sum of the votes. -/
noncomputable def egVoteParams : VoteParams where
  VoteType := eg.Exp
  TallyType := eg.Exp
  inst_vote := @SampleableType.mk eg.Exp inferInstance inferInstance (Classical.decEq _)
    ⟨Classical.arbitrary _⟩
  tally := expSum eg

/-- The public board of an election: the joint public key, the encrypted ballots and the
decrypted tally. -/
abbrev EgBoard (G : Type) := G × List (@Ciphertext G) × G

/-- The board over abstract parameters: a uniform secret key `s`, the public key `K = g^s`, the
encryptions of the votes under `K` and the decrypted tally `K^T`, `T` the vote total. -/
noncomputable def egBoardSpec (votes : List eg.Exp) : SPComp (EgBoard G) :=
  SPComp.bind (SPComp.sample eg.Exp) fun s =>
    (egEncList eg (eg.pow s) votes).bind fun cts =>
      SPComp.pure (eg.pow s, cts, eg.gexp (eg.pow s) (expSum eg votes))

/-- The simulated board from the F_VOTE leak `(T, n)`: a fresh key `s'`, the public key
`K' = g^{s'}`, `n` encryptions of `0` under `K'` and `K'^T`. -/
noncomputable def egSimBoard (l : VoteLeak (egVoteParams eg)) : SPComp (EgBoard G) :=
  SPComp.bind (SPComp.sample eg.Exp) fun s =>
    (egDummyList eg (eg.pow s) l.numVoters).bind fun cts =>
      SPComp.pure (eg.pow s, cts, eg.gexp (eg.pow s) l.result)

/-- The simulator against F_VOTE: it runs the adversary `A` on the simulated board of the leak.
It holds no secret of the real world. -/
noncomputable def egSim {W : Type} (A : EgBoard G → SPComp W)
    (l : VoteLeak (egVoteParams eg)) : SPComp W :=
  (egSimBoard eg l).bind A

/-- The SLIDE adversary of position `i` on boards: the adversary of `egSlideAdvPk` that appends
the decrypted tally `K^T` to the key and the ballots and runs the board distinguisher `D`. -/
noncomputable def egBoardSlide (votes : List eg.Exp) (i : ℕ)
    (D : EgBoard G → SPComp Bool) : G × @Ciphertext G → SPComp Bool :=
  egSlideAdvPk eg votes i fun p => D (p.1, p.2, eg.gexp p.1 (expSum eg votes))

/-- The privacy bound of ElectionGuard at the votes and the board distinguisher `D`: the sum over
the ballots of the DDH advantages of the two reductions `egBallotDDH` at the vote and at `0`. -/
noncomputable def egBoardBound (votes : List eg.Exp) (D : EgBoard G → SPComp Bool) : ℝ≥0∞ :=
  ∑ i : Fin votes.length,
    (@DDH_Advantage G eg.toCyclicGroup (egBallotDDH eg votes[i] (egBoardSlide eg votes i D)) +
      @DDH_Advantage G eg.toCyclicGroup
        (egBallotDDH eg eg.expZero (egBoardSlide eg votes i D)))

/-! ## UC emulation over abstract parameters -/

/-- The abstract board is the real privacy game followed by the decrypted tally. -/
theorem egBoardSpec_eq (votes : List eg.Exp) :
    egBoardSpec eg votes = (egPrivGame eg votes).bind fun p =>
      SPComp.pure (p.1, p.2, eg.gexp p.1 (expSum eg votes)) := by
  simp only [egBoardSpec, egPrivGame, SPComp.bind_assoc, SPComp.pure_bind]

/-- The simulated board is the dummy privacy game followed by `K^T`. -/
theorem egSimBoard_eq (l : VoteLeak (egVoteParams eg)) :
    egSimBoard eg l = (egPrivDummy eg l.numVoters).bind fun p =>
      SPComp.pure (p.1, p.2, eg.gexp p.1 l.result) := by
  simp only [egSimBoard, egPrivDummy, SPComp.bind_assoc, SPComp.pure_bind]

/-- **ElectionGuard UC emulation of F_VOTE, abstract board** (genuine UC). The board
`egBoardSpec` UC-emulates F_VOTE (`vote_ideal`, leak: the vote total and the number of voters)
with the simulator `egSim`, which holds no real-world secret. The bound at environment input
`votes` and distinguisher `D` is the sum over the ballots of the DDH advantages of the two
reductions `egBallotDDH` built from `D` (`egBoardBound`). -/
theorem electionguard_uc_spec (W : Type) :
    UCEmulatesCSim ⟨List eg.Exp, Unit, EgBoard G, VoteLeak (egVoteParams eg), W⟩
      (UCProtocol.ofGame (egBoardSpec eg)) (UCProtocol.ofGame (vote_ideal (egVoteParams eg)))
      (egSim eg) (gameUCBound (egBoardBound eg)) := by
  refine UCEmulatesCSim_of_isPure_simGame (Sb := egSimBoard eg) ?_ ?_ ?_ ?_
  · intro votes
    exact SPComp.bind_isPure (SPComp.sample_isPure _) fun _ =>
      SPComp.bind_isPure (egEncList_isPure eg _ votes) fun _ => SPComp.pure_isPure _
  · intro votes
    exact vote_ideal_isPure _ _
  · intro l
    exact SPComp.bind_isPure (SPComp.sample_isPure _) fun _ =>
      SPComp.bind_isPure (egDummyList_isPure eg _ _) fun _ => SPComp.pure_isPure _
  · intro votes D
    have h := eg_n_voter_privacy_ddh eg votes
      (fun p => D (p.1, p.2, eg.gexp p.1 (expSum eg votes)))
    rw [egBoardSpec_eq, show vote_ideal (egVoteParams eg) votes =
      SPComp.pure ⟨expSum eg votes, votes.length⟩ from rfl, SPComp.pure_bind, egSimBoard_eq]
    unfold AdvantageA at h ⊢
    simp only [SPComp.bind_assoc, SPComp.pure_bind] at h ⊢
    exact h

/-! ## The protocol board -/

/-- Guardian polynomial with constant term `s` and higher coefficients `a`:
`s + ∑ᵢ aᵢ X^{i+1}`, of degree less than `k`. -/
noncomputable def egPoly {q : ℕ} (k : ℕ) (s : ZMod q) (a : Fin (k - 1) → ZMod q) :
    Polynomial (ZMod q) :=
  Polynomial.C s + ∑ i : Fin (k - 1), Polynomial.C (a i) * Polynomial.X ^ ((i : ℕ) + 1)

/-- The constant term of `egPoly k s a` is `s`. -/
theorem egPoly_eval_zero {q : ℕ} (k : ℕ) (s : ZMod q) (a : Fin (k - 1) → ZMod q) :
    (egPoly k s a).eval 0 = s := by
  simp [egPoly, Polynomial.eval_finsetSum]

/-- `egPoly k s a` has degree less than `k`. -/
theorem egPoly_natDegree_lt {q : ℕ} (k : ℕ) (hk : 0 < k) (s : ZMod q)
    (a : Fin (k - 1) → ZMod q) : (egPoly k s a).natDegree < k := by
  have h : (egPoly k s a).natDegree ≤ k - 1 := by
    unfold egPoly
    refine Polynomial.natDegree_add_le_of_degree_le (by simp) ?_
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := i.isLt; omega)
  omega

/-- Encryption of a vote list under `K`, followed by `f` or `g`, agree when `f` and `g` agree on
every list of encryptions with explicit nonces. -/
theorem egEncList_bind_congr {β : Type} (K : G) (votes : List eg.Exp) :
    ∀ (f f' : List (@Ciphertext G) → SPComp β),
      (∀ ξs : List eg.Exp, ξs.length = votes.length →
        f (List.zipWith (egEncAt eg K) votes ξs) = f' (List.zipWith (egEncAt eg K) votes ξs)) →
      (egEncList eg K votes).bind f = (egEncList eg K votes).bind f' := by
  induction votes with
  | nil =>
    intro c₁ c₂ h
    simpa [egEncList, SPComp.pure_bind] using h [] rfl
  | cons σ σs ih =>
    intro c₁ c₂ h
    simp only [egEncList, egEncrypt, SPComp.monad_bind_eq, SPComp.bind_assoc, SPComp.pure_bind]
    congr 1
    funext ξ
    exact ih _ _ fun ξs hl => h (ξ :: ξs) (by simp [hl])

section OfModule

variable {q : ℕ} [Fact q.Prime] {M : Type} [AddCommGroup M] [Module (ZMod q) M] [Fintype M]
  (g : M) (hg : Function.Bijective fun a : ZMod q => a • g)
  (n k V : ℕ) (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n)

set_option hygiene false in
/-- The election parameters `EGParams.ofModule` of this section. -/
local notation "𝒫" => EGParams.ofModule q M g hg n k V hn hk hkn

/-- The joint public key of the guardians' polynomials `Ps`: the product of the commitments
`g^{Ps j (0)}` to their constant terms. -/
noncomputable def egJointKey (Ps : Fin n → Polynomial (ZMod q)) : M :=
  jointKey 𝒫 (List.ofFn fun j => (𝒫).pow ((Ps j).eval 0 : ZMod q))

/-- Threshold decryption of `ct` by the quorum `S`: guardian `i` holds the share
`∑ⱼ Ps j (i + 1)` and sends the partial decryption of the pad; the partial decryptions are
combined with the Lagrange coefficients of the quorum. -/
noncomputable def egQuorumDecrypt (S : List (Fin n)) (Ps : Fin n → Polynomial (ZMod q))
    (ct : @Ciphertext M) : M :=
  thresholdDecryptQ 𝒫 ct
    ((S.map (guardianScalar 𝒫)).map fun x => partialDec 𝒫 (∑ j, (Ps j).eval x : ZMod q) ct.1)
    (S.map (guardianScalar 𝒫))

/-- The board of the protocol: every guardian samples a constant term and `k - 1` higher
coefficients, the ballots are encrypted under the joint key, and the quorum `S` decrypts the
tally ciphertext. -/
noncomputable def egBoardDKG (S : List (Fin n)) (votes : List (ZMod q)) : SPComp (EgBoard M) :=
  SPComp.bind (SPComp.sample (Fin n → ZMod q)) fun ss =>
    SPComp.bind (SPComp.sample (Fin n → Fin (k - 1) → ZMod q)) fun as =>
      (egEncList 𝒫 (egJointKey g hg n k V hn hk hkn fun j => egPoly k (ss j) (as j))
          votes).bind fun cts =>
        SPComp.pure (egJointKey g hg n k V hn hk hkn (fun j => egPoly k (ss j) (as j)), cts,
          egQuorumDecrypt g hg n k V hn hk hkn S (fun j => egPoly k (ss j) (as j))
            (tally 𝒫 cts))

/-- The joint key of polynomials with constant terms `ss` is `g^{∑ⱼ ssⱼ}`. -/
theorem egJointKey_eq (Ps : Fin n → Polynomial (ZMod q)) :
    egJointKey g hg n k V hn hk hkn Ps = (𝒫).pow (∑ j, (Ps j).eval 0 : ZMod q) := by
  have hl : (List.ofFn fun j => (𝒫).pow ((Ps j).eval 0 : ZMod q)) =
      (List.ofFn fun j => ((Ps j).eval 0 : ZMod q)).map (𝒫).pow :=
    List.map_ofFn.symm
  have hf : ∀ (l : List (ZMod q)) (a : ZMod q), l.foldl (· + ·) a = a + l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih => intro a; simp [ih, add_assoc]
  unfold egJointKey
  rw [hl, jointKey_pow]
  congr 1
  exact (hf _ 0).trans (by rw [zero_add, List.sum_ofFn])

/-- The quorum decrypts the tally of encryptions under the joint key to `K^T`, `T` the vote
total. -/
theorem egQuorumDecrypt_tally (hnq : n < q) (S : List (Fin n)) (hS : S.Nodup)
    (hkS : k ≤ S.length) (Ps : Fin n → Polynomial (ZMod q)) (hPs : ∀ j, (Ps j).natDegree < k)
    (votes ξs : List (ZMod q)) (hl : ξs.length = votes.length) :
    egQuorumDecrypt g hg n k V hn hk hkn S Ps
        (tally 𝒫 (List.zipWith (egEncAt 𝒫 (egJointKey g hg n k V hn hk hkn Ps)) votes ξs)) =
      (𝒫).gexp (egJointKey g hg n k V hn hk hkn Ps) (expSum 𝒫 votes) := by
  rw [tally_egEncAt 𝒫 _ votes ξs hl.symm]
  exact threshold_decrypt_dkg_correct g hg n k V hn hk hkn hnq S hS hkS Ps hPs _ _

/-- **The protocol board equals the abstract board.** For a duplicate-free quorum of at least
`k` guardians (`n < q`), the board of the dealerless protocol is `egBoardSpec`. -/
theorem egBoardDKG_eq_spec (hnq : n < q) (S : List (Fin n)) (hS : S.Nodup)
    (hkS : k ≤ S.length) :
    egBoardDKG g hg n k V hn hk hkn S = egBoardSpec 𝒫 := by
  funext votes
  have hP : ∀ (ss : Fin n → ZMod q) (as : Fin n → Fin (k - 1) → ZMod q),
      (egEncList 𝒫 (egJointKey g hg n k V hn hk hkn fun j => egPoly k (ss j) (as j))
          votes).bind (fun cts =>
        SPComp.pure (egJointKey g hg n k V hn hk hkn (fun j => egPoly k (ss j) (as j)), cts,
          egQuorumDecrypt g hg n k V hn hk hkn S (fun j => egPoly k (ss j) (as j))
            (tally 𝒫 cts))) =
      (egEncList 𝒫 ((𝒫).pow (∑ j, ss j : ZMod q)) votes).bind (fun cts =>
        SPComp.pure ((𝒫).pow (∑ j, ss j : ZMod q), cts,
          (𝒫).gexp ((𝒫).pow (∑ j, ss j : ZMod q)) (expSum 𝒫 votes))) := by
    intro ss as
    have hdeg : ∀ j, (egPoly k (ss j) (as j)).natDegree < k := fun j =>
      egPoly_natDegree_lt k hk _ _
    refine (egEncList_bind_congr 𝒫 _ votes _ (fun cts =>
      SPComp.pure (egJointKey g hg n k V hn hk hkn (fun j => egPoly k (ss j) (as j)), cts,
        (𝒫).gexp (egJointKey g hg n k V hn hk hkn (fun j => egPoly k (ss j) (as j)))
          (expSum 𝒫 votes))) fun ξs hl => ?_).trans ?_
    · rw [egQuorumDecrypt_tally g hg n k V hn hk hkn hnq S hS hkS _ hdeg votes ξs hl]
    · rw [egJointKey_eq]
      simp only [egPoly_eval_zero]
  unfold egBoardDKG
  simp only [hP, CatCrypt.Relational.dead_sample]
  have key := SPComp.sample_bind_sum (⟨0, hn⟩ : Fin n) (fun s : ZMod q =>
    (egEncList 𝒫 ((𝒫).pow s) votes).bind fun cts =>
      SPComp.pure ((𝒫).pow s, cts, (𝒫).gexp ((𝒫).pow s) (expSum 𝒫 votes)))
  rw [key]
  rfl

/-- **ElectionGuard UC emulation of F_VOTE** (genuine UC). For a duplicate-free quorum `S` of
at least `k` of the `n < q` guardians, the board of the dealerless protocol `egBoardDKG`
UC-emulates F_VOTE (`vote_ideal`, leak: the vote total and the number of voters) with the
simulator `egSim`, which holds no real-world secret. The bound at environment input `votes` and
distinguisher `D` is the sum over the ballots of the DDH advantages of the two reductions
`egBallotDDH` built from `D` (`egBoardBound`). -/
theorem electionguard_uc (hnq : n < q) (S : List (Fin n)) (hS : S.Nodup) (hkS : k ≤ S.length)
    (W : Type) :
    UCEmulatesCSim ⟨List (ZMod q), Unit, EgBoard M, VoteLeak (egVoteParams 𝒫), W⟩
      (UCProtocol.ofGame (egBoardDKG g hg n k V hn hk hkn S))
      (UCProtocol.ofGame (vote_ideal (egVoteParams 𝒫)))
      (egSim 𝒫) (gameUCBound (egBoardBound 𝒫)) := by
  rw [egBoardDKG_eq_spec g hg n k V hn hk hkn hnq S hS hkS]
  exact electionguard_uc_spec 𝒫 W

end OfModule

end CatCrypt.Crypto.ElectionGuard.SecurityTheorem
