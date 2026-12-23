/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.ElectionGuard.SecurityTheorem
public import CatCryptCore.Crypto.ElectionGuard.NIZK.CDS
public import CatCryptCore.Crypto.ElectionGuard.NIZK.Schnorr

/-!
# ElectionGuard UC security over the full public board

ElectionGuard with 0-or-1 votes UC-emulates the ideal voting functionality F_VOTE, which leaks
the vote total and the number of voters, when the adversary observes the whole public board of an
honest run.

## Real world

The board `EgFullBoard`: the joint public key `K`; for each guardian the commitments `g^{a_{j,l}}`
to the coefficients of its polynomial, each with a Schnorr proof of knowledge; the encrypted
ballots with their CDS 0-or-1 proofs; for each member of the quorum `S` the partial decryption
`Mᵢ = α^{P(xᵢ)}` of the tally ciphertext `(α, β)` with a Chaum–Pedersen proof of correct partial
decryption; and the decrypted tally, the Lagrange combination of the `Mᵢ`. Every proof is run
against a uniform challenge of the honest verifier.

## Simulator

`egBoardSim` receives the leak `(T, n)`. It runs the simulator of the small board (`egSimBoard`:
a fresh key `K' = g^{s'}`, `n` encryptions of `0`, `K'^T`) and then `egBoardPost`: it samples the
constant terms of all guardians but guardian `0` and all higher coefficients itself, sets the
commitment of guardian `0` to `K'` divided by the others, programs each partial decryption as
`Mᵢ = (β / K'^T) · α^{Q(xᵢ)}` with `Q` the sum of the higher-coefficient parts, and produces all
proofs with the HVZK simulators. It holds no secret of the real world.

## Main results

* `egFullBoardDKG_eq_post` — the real board is the real privacy game followed by `egBoardPost`
  at the true `K^T` (honest-verifier zero knowledge of the three proofs and the decryption
  identity `α^{s} = β / K^T`).
* `electionguard_uc_board` — `egFullBoardDKG` UC-emulates F_VOTE with simulator `egBoardSim`;
  the bound is `egBoardBound` at the distinguisher that post-processes the small board by
  `egBoardPost`; the HVZK distances are zero.

## References

* [ElectionGuard 2.1 Spec, §3 and §4]
* [Shoup & Gennaro, Securing Threshold Cryptosystems against Chosen Ciphertext Attack, 1998]
* [Canetti, Universally Composable Security, 2001]
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.ElectionGuard.BoardUC

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.ElectionGuard
open CatCrypt.Crypto.ElectionGuard.Encryption
open CatCrypt.Crypto.ElectionGuard.NVoterHybrid
open CatCrypt.Crypto.ElectionGuard.DDHReduction
open CatCrypt.Crypto.ElectionGuard.Threshold
open CatCrypt.Crypto.ElectionGuard.Tally
open CatCrypt.Crypto.ElectionGuard.SecurityTheorem
open CatCrypt.Crypto.ElectionGuard.NIZK.ChaumPedersen
open CatCrypt.Crypto.ElectionGuard.NIZK.CDS
open CatCrypt.Crypto.ElectionGuard.NIZK.EGSchnorr
open CatCrypt.Crypto.Voting.FVote
open CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCDSL
open scoped ENNReal

/-! ## Sampling lemma -/

/-- Sampling a vector and passing on its sum and the vector to `H`, which ignores the entry at
`j₀`, is sampling the sum and an independent vector. -/
theorem sample_bind_sum_ignore {ι Z β : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup Z]
    [Fintype Z] [Nonempty Z] (j₀ : ι) (H : Z → (ι → Z) → SPComp β)
    (hH : ∀ s r r', (∀ j, j ≠ j₀ → r j = r' j) → H s r = H s r') :
    SPComp.bind (SPComp.sample (ι → Z)) (fun ss => H (∑ j, ss j) ss) =
      SPComp.bind (SPComp.sample Z) fun s => SPComp.bind (SPComp.sample (ι → Z)) (H s) := by
  let ext : ({j // j ≠ j₀} → Z) → ι → Z := fun r' j => if h : j = j₀ then 0 else r' ⟨j, h⟩
  have hext : ∀ s (r : ι → Z), H s r = H s (ext fun i => r i) := fun s r =>
    hH s r _ fun j hj => by simp [ext, hj]
  have hmarg : ∀ s, SPComp.bind (SPComp.sample (ι → Z)) (fun r => H s (ext fun i => r i)) =
      SPComp.bind (SPComp.sample ({j // j ≠ j₀} → Z)) (fun r' => H s (ext r')) := by
    intro s
    rw [← SPComp.sample_bind_equiv (Equiv.piSplitAt j₀ (fun _ => Z)).symm,
      SPComp.sample_prod_eq]
    have hrest : ∀ (z : Z) (r : {j // j ≠ j₀} → Z),
        (fun i : {j // j ≠ j₀} => (Equiv.piSplitAt j₀ (fun _ => Z)).symm (z, r) i) = r := by
      intro z r
      funext i
      simp [i.2]
    simp only [SPComp.bind_assoc, SPComp.pure_bind, hrest]
    exact CatCrypt.Relational.dead_sample _
  have hL : (fun ss : ι → Z => H (∑ j, ss j) ss) =
      fun ss => H (∑ j, ss j) (ext fun i => ss i) := funext fun ss => hext _ ss
  rw [hL, SPComp.sample_bind_sum_split j₀ (fun s r' => H s (ext r'))]
  congr 1
  funext s
  rw [← hmarg s]
  congr 1
  funext r
  exact (hext s r).symm

variable {G : Type} (eg : EGParams G)

/-! ## Vectors of proofs -/

section Vectors

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Honest Schnorr proofs of knowledge of the witnesses `w`, each against a uniform challenge
with a uniform nonce. -/
noncomputable def schnorrVecS (w : ι → eg.Exp) : SPComp (ι → SchnorrProof eg) :=
  SPComp.bind (SPComp.sample (ι → eg.Exp)) fun cs =>
    SPComp.bind (SPComp.sample (ι → eg.Exp)) fun us =>
      SPComp.pure fun i => schnorrProve eg (w i) (us i) (cs i)

/-- Simulated Schnorr proofs for the commitments `X`, each against a uniform challenge with a
uniform response. -/
noncomputable def schnorrVecSim (X : ι → G) : SPComp (ι → SchnorrProof eg) :=
  SPComp.bind (SPComp.sample (ι → eg.Exp)) fun cs =>
    SPComp.bind (SPComp.sample (ι → eg.Exp)) fun vs =>
      SPComp.pure fun i => schnorrSimulate eg (X i) (vs i) (cs i)

/-- Honest-verifier zero knowledge of a vector of Schnorr proofs. -/
theorem schnorrVecS_eq_sim (w : ι → eg.Exp) :
    schnorrVecS eg w = schnorrVecSim eg (fun i => eg.pow (w i)) := by
  unfold schnorrVecS schnorrVecSim
  congr 1
  funext cs
  refine Eq.trans ?_ (SPComp.sample_bind_equiv
    (Equiv.piCongrRight fun i => expAddEquiv eg (eg.expMul (cs i) (w i)))
    (fun vs => SPComp.pure fun i => schnorrSimulate eg (eg.pow (w i)) (vs i) (cs i)))
  congr 1
  funext us
  congr 1
  funext i
  exact (schnorrSimulate_shift eg _ _ _).symm

/-- Honest Chaum–Pedersen proofs with bases `h` and witnesses `w`, each against a uniform
challenge with a uniform nonce. -/
noncomputable def cpVecS (h : ι → G) (w : ι → eg.Exp) : SPComp (ι → CPTranscript eg) :=
  SPComp.bind (SPComp.sample (ι → eg.Exp)) fun cs =>
    SPComp.bind (SPComp.sample (ι → eg.Exp)) fun us =>
      SPComp.pure fun i => cpProve eg (h i) (w i) (us i) (cs i)

/-- Simulated Chaum–Pedersen proofs on the statements `(h i, x₁ i, x₂ i)`, each against a
uniform challenge with a uniform response. -/
noncomputable def cpVecSim (h x₁ x₂ : ι → G) : SPComp (ι → CPTranscript eg) :=
  SPComp.bind (SPComp.sample (ι → eg.Exp)) fun cs =>
    SPComp.bind (SPComp.sample (ι → eg.Exp)) fun vs =>
      SPComp.pure fun i => cpSimulate eg (h i) (x₁ i) (x₂ i) (vs i) (cs i)

/-- Honest-verifier zero knowledge of a vector of Chaum–Pedersen proofs. -/
theorem cpVecS_eq_sim (h : ι → G) (w : ι → eg.Exp) :
    cpVecS eg h w = cpVecSim eg h (fun i => eg.pow (w i)) (fun i => eg.gexp (h i) (w i)) := by
  unfold cpVecS cpVecSim
  congr 1
  funext cs
  refine Eq.trans ?_ (SPComp.sample_bind_equiv
    (Equiv.piCongrRight fun i => expAddEquiv eg (eg.expMul (cs i) (w i)))
    (fun vs => SPComp.pure fun i =>
      cpSimulate eg (h i) (eg.pow (w i)) (eg.gexp (h i) (w i)) (vs i) (cs i)))
  congr 1
  funext us
  congr 1
  funext i
  exact (cpSimulate_shift eg ⟨rfl, rfl⟩ _ _).symm

/-- Simulated Schnorr proofs are heap-independent. -/
theorem schnorrVecSim_isPure (X : ι → G) : SPComp.IsPure (schnorrVecSim eg X) :=
  SPComp.bind_isPure (SPComp.sample_isPure _) fun _ =>
    SPComp.bind_isPure (SPComp.sample_isPure _) fun _ => SPComp.pure_isPure _

/-- Simulated Chaum–Pedersen proofs are heap-independent. -/
theorem cpVecSim_isPure (h x₁ x₂ : ι → G) : SPComp.IsPure (cpVecSim eg h x₁ x₂) :=
  SPComp.bind_isPure (SPComp.sample_isPure _) fun _ =>
    SPComp.bind_isPure (SPComp.sample_isPure _) fun _ => SPComp.pure_isPure _

end Vectors

/-! ## Ballots with 0-or-1 proofs -/

/-- Encryption of each vote under `K` with a uniform nonce and its honest CDS proof. -/
noncomputable def egBallotsProved (K : G) :
    List eg.Exp → SPComp (List (@Ciphertext G) × List (CDSTranscript eg))
  | [] => SPComp.pure ([], [])
  | σ :: σs =>
    SPComp.bind (SPComp.sample eg.Exp) fun ξ =>
      SPComp.bind (cdsProveS eg K σ ξ) fun π =>
        SPComp.bind (egBallotsProved K σs) fun r =>
          SPComp.pure (egEncAt eg K σ ξ :: r.1, π :: r.2)

/-- Simulated CDS proofs for the ciphertexts `cts` under `K`. -/
noncomputable def cdsSimList (K : G) : List (@Ciphertext G) → SPComp (List (CDSTranscript eg))
  | [] => SPComp.pure []
  | ct :: cts =>
    SPComp.bind (cdsSimS eg K ct) fun π =>
      SPComp.bind (cdsSimList K cts) fun πs => SPComp.pure (π :: πs)

/-- Simulated CDS proofs are heap-independent. -/
theorem cdsSimList_isPure (K : G) : ∀ cts, SPComp.IsPure (cdsSimList eg K cts)
  | [] => SPComp.pure_isPure _
  | ct :: cts => SPComp.bind_isPure (cdsSimS_isPure eg K ct) fun _ =>
      SPComp.bind_isPure (cdsSimList_isPure K cts) fun _ => SPComp.pure_isPure _

/-- Honest-verifier zero knowledge of the ballot proofs: for 0-or-1 votes, the encrypted ballots
with honest CDS proofs are the encrypted ballots followed by simulated proofs. -/
theorem egBallotsProved_eq (h10 : eg.expOne ≠ eg.expZero) (K : G) :
    ∀ votes : List eg.Exp, (∀ σ ∈ votes, σ = eg.expZero ∨ σ = eg.expOne) →
      egBallotsProved eg K votes = (egEncList eg K votes).bind fun cts =>
        (cdsSimList eg K cts).bind fun πs => SPComp.pure (cts, πs)
  | [], _ => by simp [egBallotsProved, egEncList, cdsSimList, SPComp.pure_bind]
  | σ :: σs, hv => by
    have ih := egBallotsProved_eq h10 K σs fun τ hτ => hv τ (List.mem_cons_of_mem _ hτ)
    simp only [egBallotsProved, egEncList, egEncrypt, cdsSimList, ih,
      cds_hvzk eg h10 K (hv σ List.mem_cons_self), SPComp.monad_bind_eq,
      SPComp.bind_assoc, SPComp.pure_bind]
    congr 1
    funext ξ
    exact SPComp.isPure_bind_comm _ _ _ (cdsSimS_isPure eg K _) (egEncList_isPure eg K σs)

/-! ## F_VOTE with 0-or-1 votes -/

/-- The exponent of a 0-or-1 vote. -/
noncomputable def bitExp (b : Bool) : eg.Exp := if b then eg.expOne else eg.expZero

/-- F_VOTE parameters for 0-or-1 votes: the tally is the sum of the votes as exponents. -/
noncomputable def egBitVoteParams : VoteParams where
  VoteType := Bool
  TallyType := eg.Exp
  tally bs := expSum eg (bs.map (bitExp eg))

/-- Every vote exponent of a list of bits is `0` or `1`. -/
theorem bitExp_mem (bs : List Bool) :
    ∀ σ ∈ bs.map (bitExp eg), σ = eg.expZero ∨ σ = eg.expOne := by
  intro σ hσ
  obtain ⟨b, _, rfl⟩ := List.mem_map.1 hσ
  cases b <;> simp [bitExp]

/-! ## The full board -/

/-- The full public board: the joint key, the commitments to the constant terms and to the higher
coefficients of the guardians' polynomials with Schnorr proofs, the ballots with CDS proofs, the
partial decryptions of the quorum with Chaum–Pedersen proofs, and the decrypted tally. -/
structure EgFullBoard (n k L : ℕ) where
  /-- The joint public key. -/
  key : G
  /-- Commitment to each guardian's constant term with its Schnorr proof. -/
  commit0 : Fin n → G × SchnorrProof eg
  /-- Commitment to each higher coefficient with its Schnorr proof. -/
  commitHi : Fin n × Fin (k - 1) → G × SchnorrProof eg
  /-- The encrypted ballots. -/
  ballots : List (@Ciphertext G)
  /-- The CDS 0-or-1 proofs of the ballots. -/
  ballotProofs : List (CDSTranscript eg)
  /-- Partial decryption of each quorum member with its Chaum–Pedersen proof. -/
  partials : Fin L → G × CPTranscript eg
  /-- The decrypted tally. -/
  tally : G

/-- The board assembled from its parts; the decrypted tally is the threshold decryption of the
tally ciphertext of `cts` from the partial decryptions `Ms` at the nodes `xs`. -/
noncomputable def egAssemble {n k L : ℕ} (xs : Fin L → eg.Exp) (K : G) (C0 : Fin n → G)
    (π0 : Fin n → SchnorrProof eg) (Ch : Fin n × Fin (k - 1) → G)
    (πh : Fin n × Fin (k - 1) → SchnorrProof eg) (cts : List (@Ciphertext G))
    (πs : List (CDSTranscript eg)) (Ms : Fin L → G) (πd : Fin L → CPTranscript eg) :
    EgFullBoard eg n k L :=
  { key := K, commit0 := fun j => (C0 j, π0 j), commitHi := fun jl => (Ch jl, πh jl),
    ballots := cts, ballotProofs := πs, partials := fun i => (Ms i, πd i),
    tally := thresholdDecryptQ eg (tally eg cts) (List.ofFn Ms) (List.ofFn xs) }

/-! ## The simulator over abstract parameters -/

/-- The power `x^m` of an exponent by repeated multiplication. -/
noncomputable def expPowA (x : eg.Exp) : ℕ → eg.Exp
  | 0 => eg.expOne
  | m + 1 => eg.expMul (expPowA x m) x

/-- The scalar of the `i`-th member of the quorum `S`. -/
noncomputable def egNodes (S : List (Fin eg.n)) (i : Fin S.length) : eg.Exp :=
  guardianScalar eg S[i]

/-- The sum over the guardians of the higher-coefficient parts `∑ₗ a_{j,l} x^{l+1}` of their
polynomials. -/
noncomputable def egHigherEval (as : Fin eg.n → Fin (eg.k - 1) → eg.Exp) (x : eg.Exp) :
    eg.Exp :=
  expSum eg (List.ofFn fun j => expSum eg (List.ofFn fun l : Fin (eg.k - 1) =>
    eg.expMul (as j l) (expPowA eg x ((l : ℕ) + 1))))

/-- The commitments to the constant terms from the joint key `K` and the constant terms `r`:
guardian `0` gets `K` divided by the commitments of the others, guardian `j ≠ 0` gets
`g^{r j}`. -/
noncomputable def egCommit0 (K : G) (r : Fin eg.n → eg.Exp) (j : Fin eg.n) : G :=
  if j = ⟨0, eg.hn_pos⟩ then
    eg.mul K (eg.inv (jointKey eg (List.ofFn fun i =>
      if i = ⟨0, eg.hn_pos⟩ then eg.one else eg.pow (r i))))
  else eg.pow (r j)

/-- The commitments to the constant terms do not depend on the entry of `r` at guardian `0`. -/
theorem egCommit0_congr (K : G) {r r' : Fin eg.n → eg.Exp}
    (h : ∀ j, j ≠ ⟨0, eg.hn_pos⟩ → r j = r' j) : egCommit0 eg K r = egCommit0 eg K r' := by
  funext j
  unfold egCommit0
  split_ifs with hj
  · congr 3
    refine congrArg List.ofFn (funext fun i => ?_)
    split_ifs with hi
    · rfl
    · rw [h i hi]
  · rw [h j hj]

/-- The programmed partial decryption of quorum member `i`: `(β / K^T) · α^{Q(xᵢ)}` for the
tally ciphertext `(α, β)` of `cts`. -/
noncomputable def egProgPartial (S : List (Fin eg.n)) (cts : List (@Ciphertext G)) (KT : G)
    (as : Fin eg.n → Fin (eg.k - 1) → eg.Exp) (i : Fin S.length) : G :=
  eg.mul (eg.mul (tally eg cts).2 (eg.inv KT))
    (eg.gexp (tally eg cts).1 (egHigherEval eg as (egNodes eg S i)))

/-- The board from the small board `(K, cts, KT)`, the constant terms `r` (the entry at guardian
`0` unused) and the higher coefficients `as`, with all proofs simulated. -/
noncomputable def egPostCore (S : List (Fin eg.n)) (K : G) (cts : List (@Ciphertext G)) (KT : G)
    (r : Fin eg.n → eg.Exp) (as : Fin eg.n → Fin (eg.k - 1) → eg.Exp) :
    SPComp (EgFullBoard eg eg.n eg.k S.length) :=
  (cdsSimList eg K cts).bind fun πs =>
    (schnorrVecSim eg (egCommit0 eg K r)).bind fun π0 =>
      (schnorrVecSim eg fun jl : Fin eg.n × Fin (eg.k - 1) => eg.pow (as jl.1 jl.2)).bind
        fun πh =>
        (cpVecSim eg (fun _ => (tally eg cts).1)
          (fun i => eg.mul K (eg.pow (egHigherEval eg as (egNodes eg S i))))
          (egProgPartial eg S cts KT as)).bind fun πd =>
          SPComp.pure (egAssemble eg (egNodes eg S) K (egCommit0 eg K r) π0
            (fun jl => eg.pow (as jl.1 jl.2)) πh cts πs (egProgPartial eg S cts KT as) πd)

/-- The post-processing of the simulator: from the small board `(K, cts, KT)` it samples the
constant terms and all higher coefficients, and builds the full board with programmed partial
decryptions and simulated proofs. -/
noncomputable def egBoardPost (S : List (Fin eg.n)) (b : EgBoard G) :
    SPComp (EgFullBoard eg eg.n eg.k S.length) :=
  SPComp.bind (SPComp.sample (Fin eg.n → eg.Exp)) fun r =>
    SPComp.bind (SPComp.sample (Fin eg.n → Fin (eg.k - 1) → eg.Exp)) fun as =>
      egPostCore eg S b.1 b.2.1 b.2.2 r as

/-- The simulated full board from the F_VOTE leak `(T, n)`: the simulated small board
(`egSimBoard`) followed by `egBoardPost`. -/
noncomputable def egSimFullBoard (S : List (Fin eg.n)) (l : VoteLeak (egBitVoteParams eg)) :
    SPComp (EgFullBoard eg eg.n eg.k S.length) :=
  (egSimBoard eg ⟨l.result, l.numVoters⟩).bind (egBoardPost eg S)

/-- The simulator against F_VOTE over the full board: it runs the adversary `A` on the simulated
full board of the leak. It holds no secret of the real world. -/
noncomputable def egBoardSim (S : List (Fin eg.n)) {W : Type}
    (A : EgFullBoard eg eg.n eg.k S.length → SPComp W) (l : VoteLeak (egBitVoteParams eg)) :
    SPComp W :=
  (egSimFullBoard eg S l).bind A

/-- The bound of the full board at the votes `bs` and the distinguisher `D`: `egBoardBound` at the
distinguisher of small boards that post-processes by `egBoardPost` and runs `D`. -/
noncomputable def egFullBoardBound (S : List (Fin eg.n)) (bs : List Bool)
    (D : EgFullBoard eg eg.n eg.k S.length → SPComp Bool) : ℝ≥0∞ :=
  egBoardBound eg (bs.map (bitExp eg)) fun b => (egBoardPost eg S b).bind D

/-- The post-processing is heap-independent. -/
theorem egBoardPost_isPure (S : List (Fin eg.n)) (b : EgBoard G) :
    SPComp.IsPure (egBoardPost eg S b) :=
  SPComp.bind_isPure (SPComp.sample_isPure _) fun _ =>
    SPComp.bind_isPure (SPComp.sample_isPure _) fun _ =>
      SPComp.bind_isPure (cdsSimList_isPure _ _ _) fun _ =>
        SPComp.bind_isPure (schnorrVecSim_isPure _ _) fun _ =>
          SPComp.bind_isPure (schnorrVecSim_isPure _ _) fun _ =>
            SPComp.bind_isPure (cpVecSim_isPure _ _ _ _) fun _ => SPComp.pure_isPure _

section OfModule

variable {q : ℕ} [Fact q.Prime] {M : Type} [AddCommGroup M] [Module (ZMod q) M] [Fintype M]
  (g : M) (hg : Function.Bijective fun a : ZMod q => a • g)
  (n k V : ℕ) (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n)

set_option hygiene false in
/-- The election parameters `EGParams.ofModule` of this section. -/
local notation "𝒫" => EGParams.ofModule q M g hg n k V hn hk hkn

variable (S : List (Fin n))

/-- Over `EGParams.ofModule`, `expSum` is the sum. -/
theorem expSum_ofModule (l : List (ZMod q)) : expSum 𝒫 l = l.sum := by
  have hf : ∀ (l : List (ZMod q)) (a : ZMod q), l.foldl (· + ·) a = a + l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih => intro a; simp [ih, add_assoc]
  exact (hf l 0).trans (zero_add _)

/-- Over `EGParams.ofModule`, `jointKey` is the sum. -/
theorem jointKey_ofModule (l : List M) : jointKey 𝒫 l = l.sum := by
  have hf : ∀ (l : List M) (a : M), l.foldl (· + ·) a = a + l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih => intro a; simp [ih, add_assoc]
  exact (hf l 0).trans (zero_add _)

/-- Over `EGParams.ofModule`, `expPowA` is the power. -/
theorem expPowA_ofModule (x : ZMod q) (m : ℕ) : expPowA 𝒫 x m = x ^ m := by
  induction m with
  | zero => rw [expPowA, pow_zero]
  | succ m ih => rw [expPowA, ih, pow_succ]; rfl

/-- Over `EGParams.ofModule`, `egHigherEval` is `∑ⱼ ∑ₗ a_{j,l} x^{l+1}`. -/
theorem egHigherEval_ofModule (as : Fin n → Fin (k - 1) → ZMod q) (x : ZMod q) :
    egHigherEval 𝒫 as x = ∑ j, ∑ l : Fin (k - 1), as j l * x ^ ((l : ℕ) + 1) := by
  unfold egHigherEval
  simp only [expSum_ofModule, List.sum_ofFn, expPowA_ofModule]
  rfl

/-- The real full board: every guardian samples its polynomial and proves knowledge of its
coefficients, the ballots are encrypted under the joint key with CDS proofs, and each member of
the quorum `S` sends its partial decryption of the tally ciphertext with a Chaum–Pedersen proof. -/
noncomputable def egFullBoardDKG (bs : List Bool) : SPComp (EgFullBoard (𝒫) n k S.length) :=
  SPComp.bind (SPComp.sample (Fin n → ZMod q)) fun ss =>
    SPComp.bind (SPComp.sample (Fin n → Fin (k - 1) → ZMod q)) fun as =>
      (egBallotsProved 𝒫 (egJointKey g hg n k V hn hk hkn fun j => egPoly k (ss j) (as j))
          (bs.map (bitExp 𝒫))).bind fun bal =>
        (schnorrVecS 𝒫 ss).bind fun π0 =>
          (schnorrVecS 𝒫 fun jl : Fin n × Fin (k - 1) => as jl.1 jl.2).bind fun πh =>
            (cpVecS 𝒫 (fun _ => (tally 𝒫 bal.1).1)
              (fun i => (∑ j, (egPoly k (ss j) (as j)).eval
                (egNodes 𝒫 S i) : ZMod q))).bind fun πd =>
              SPComp.pure (egAssemble 𝒫 (egNodes 𝒫 S)
                (egJointKey g hg n k V hn hk hkn fun j => egPoly k (ss j) (as j))
                (fun j => (𝒫).pow (ss j)) π0
                (fun jl => (𝒫).pow (as jl.1 jl.2)) πh bal.1 bal.2
                (fun i => partialDec 𝒫 (∑ j, (egPoly k (ss j) (as j)).eval
                  (egNodes 𝒫 S i) : ZMod q) (tally 𝒫 bal.1).1) πd)

/-! ### The real board as a post-processing of the privacy game -/

/-- A share of the dealerless key is the sum of the constant terms plus the higher-coefficient
part. -/
theorem sum_egPoly_eval (ss : Fin n → ZMod q) (as : Fin n → Fin (k - 1) → ZMod q) (x : ZMod q) :
    (∑ j, (egPoly k (ss j) (as j)).eval x : ZMod q) = ∑ j, ss j + egHigherEval 𝒫 as x := by
  rw [egHigherEval_ofModule]
  simp [egPoly, Polynomial.eval_finsetSum, Finset.sum_add_distrib]

/-- After the HVZK step and the decryption identity, the real board is a function of the
constant-term sum, the constant terms off guardian `0`, the higher coefficients and the
ballots. -/
theorem egFullBoardDKG_eq_core (bs : List Bool) :
    egFullBoardDKG g hg n k V hn hk hkn S bs =
      SPComp.bind (SPComp.sample (Fin n → ZMod q)) fun ss =>
        SPComp.bind (SPComp.sample (Fin n → Fin (k - 1) → ZMod q)) fun as =>
          (egEncList 𝒫 ((𝒫).pow (∑ j, ss j : ZMod q)) (bs.map (bitExp 𝒫))).bind fun cts =>
            egPostCore 𝒫 S ((𝒫).pow (∑ j, ss j : ZMod q)) cts
              ((𝒫).gexp ((𝒫).pow (∑ j, ss j : ZMod q)) (expSum 𝒫 (bs.map (bitExp 𝒫)))) ss
              as := by
  unfold egFullBoardDKG
  congr 1
  funext ss
  congr 1
  funext as
  have hK : egJointKey g hg n k V hn hk hkn (fun j => egPoly k (ss j) (as j)) =
      (𝒫).pow (∑ j, ss j : ZMod q) := by
    rw [egJointKey_eq]
    simp only [egPoly_eval_zero]
  rw [hK, egBallotsProved_eq 𝒫 (one_ne_zero : (1 : ZMod q) ≠ 0) _ _ (bitExp_mem 𝒫 bs),
    schnorrVecS_eq_sim, schnorrVecS_eq_sim]
  simp only [cpVecS_eq_sim, SPComp.bind_assoc, SPComp.pure_bind]
  refine egEncList_bind_congr 𝒫 _ _ _ _ fun ξs hl => ?_
  have hC0 : ∀ j, (𝒫).pow (ss j) =
      egCommit0 𝒫 ((𝒫).pow (∑ j, ss j : ZMod q)) ss j := by
    intro j
    unfold egCommit0
    split_ifs with h
    · subst h
      rw [jointKey_ofModule, List.sum_ofFn]
      have hs : (∑ i : Fin n, if i = ⟨0, hn⟩ then (0 : M) else ss i • g) =
          ∑ i, ss i • g - ss ⟨0, hn⟩ • g := by
        rw [eq_sub_iff_add_eq, Fintype.sum_eq_add_sum_subtype_ne _ ⟨0, hn⟩,
          Fintype.sum_eq_add_sum_subtype_ne (fun i => ss i • g) ⟨0, hn⟩]
        simp only [ite_true, zero_add]
        rw [add_comm]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by simp [i.2]
      change ss ⟨0, hn⟩ • g = (∑ j, ss j) • g +
        -(∑ i : Fin n, if i = ⟨0, hn⟩ then (0 : M) else ss i • g)
      rw [hs, Finset.sum_smul]
      abel
    · rfl
  have hX : ∀ i, (𝒫).pow (∑ j, (egPoly k (ss j) (as j)).eval (egNodes 𝒫 S i) : ZMod q) =
      (𝒫).mul ((𝒫).pow (∑ j, ss j : ZMod q))
        ((𝒫).pow (egHigherEval 𝒫 as (egNodes 𝒫 S i))) := by
    intro i
    rw [sum_egPoly_eval g hg n k V hn hk hkn]
    exact add_smul _ _ g
  have hM : ∀ i, (𝒫).gexp (tally 𝒫 (List.zipWith (egEncAt 𝒫 ((𝒫).pow (∑ j, ss j : ZMod q)))
      (bs.map (bitExp 𝒫)) ξs)).1 (∑ j, (egPoly k (ss j) (as j)).eval
        (egNodes 𝒫 S i) : ZMod q) =
      egProgPartial 𝒫 S
        (List.zipWith (egEncAt 𝒫 ((𝒫).pow (∑ j, ss j : ZMod q))) (bs.map (bitExp 𝒫)) ξs)
        ((𝒫).gexp ((𝒫).pow (∑ j, ss j : ZMod q)) (expSum 𝒫 (bs.map (bitExp 𝒫)))) as i := by
    intro i
    unfold egProgPartial
    rw [tally_egEncAt 𝒫 _ _ _ hl.symm, sum_egPoly_eval g hg n k V hn hk hkn]
    have hadd : ∀ a b : ZMod q, (𝒫).expAdd a b = a + b := fun _ _ => rfl
    simp only [egEncAt, hadd, gexp_ofModule g hg n k V hn hk hkn]
    change _ • (_ • g) = (_ • (_ • g) + -(_ • (_ • g))) + _ • (_ • g)
    simp only [smul_smul]
    module
  unfold egPostCore
  simp only [partialDec, hC0, hX, hM]

/-- **The real board is the real privacy game followed by `egBoardPost` at the true `K^T`.** -/
theorem egFullBoardDKG_eq_post (bs : List Bool) :
    egFullBoardDKG g hg n k V hn hk hkn S bs =
      (egPrivGame 𝒫 (bs.map (bitExp 𝒫))).bind fun p =>
        egBoardPost 𝒫 S (p.1, p.2, (𝒫).gexp p.1 (expSum 𝒫 (bs.map (bitExp 𝒫)))) := by
  rw [egFullBoardDKG_eq_core]
  rw [sample_bind_sum_ignore (⟨0, hn⟩ : Fin n) (fun (s : ZMod q) r =>
    SPComp.bind (SPComp.sample (Fin n → Fin (k - 1) → ZMod q)) fun as =>
      (egEncList 𝒫 ((𝒫).pow s) (bs.map (bitExp 𝒫))).bind fun cts =>
        egPostCore 𝒫 S ((𝒫).pow s) cts
          ((𝒫).gexp ((𝒫).pow s) (expSum 𝒫 (bs.map (bitExp 𝒫)))) r as)
    fun s r r' hr => by simp only [egPostCore, egCommit0_congr 𝒫 _ hr]]
  unfold egPrivGame egBoardPost
  simp only [SPComp.bind_assoc, SPComp.pure_bind]
  congr 1
  funext s
  simp only [SPComp.isPure_bind_comm (SPComp.sample (Fin n → Fin (k - 1) → ZMod q))
    (egEncList 𝒫 ((𝒫).pow s) (bs.map (bitExp 𝒫))) _ (SPComp.sample_isPure _)
    (egEncList_isPure _ _ _)]
  exact SPComp.isPure_bind_comm _ _ _ (SPComp.sample_isPure _) (egEncList_isPure _ _ _)

/-- **ElectionGuard UC emulation of F_VOTE over the full board** (genuine UC). The full public
board `egFullBoardDKG` of an honest run with the quorum `S` (guardian commitments with Schnorr
proofs, ballots with CDS proofs, partial decryptions with Chaum–Pedersen proofs, the decrypted
tally) UC-emulates F_VOTE for 0-or-1 votes (`egBitVoteParams`, leak: the vote total and the number
of voters) with the simulator `egBoardSim`, which holds no real-world secret. The bound at
environment input `bs` and distinguisher `D` is `egBoardBound` at the distinguisher
`egBoardPost >=> D` of small boards (`egFullBoardBound`): the DDH advantages of the reductions
`egBallotDDH`; the HVZK distances of the three proofs are zero. The reactive form, with the
voters, the board and the trustees as party programs over the secure channel and the votes cast
one at a time, is `BoardReactive.electionguard_board_reactive`, which this theorem bounds at each
close. -/
theorem electionguard_uc_board (W : Type) :
    UCEmulatesCSim ⟨List Bool, Unit, EgFullBoard (𝒫) n k S.length,
        VoteLeak (egBitVoteParams 𝒫), W⟩
      (UCProtocol.ofGame (egFullBoardDKG g hg n k V hn hk hkn S))
      (UCProtocol.ofGame (vote_ideal (egBitVoteParams 𝒫)))
      (egBoardSim 𝒫 S) (gameUCBound (egFullBoardBound 𝒫 S)) := by
  refine UCEmulatesCSim_of_isPure_simGame (Sb := egSimFullBoard 𝒫 S) ?_ ?_ ?_ ?_
  · intro bs
    rw [egFullBoardDKG_eq_post]
    exact SPComp.bind_isPure (SPComp.bind_isPure (SPComp.sample_isPure _) fun _ =>
      SPComp.bind_isPure (egEncList_isPure _ _ _) fun _ => SPComp.pure_isPure _)
      fun _ => egBoardPost_isPure _ _ _
  · intro bs
    exact vote_ideal_isPure _ _
  · intro l
    exact SPComp.bind_isPure (SPComp.bind_isPure (SPComp.sample_isPure _) fun _ =>
      SPComp.bind_isPure (egDummyList_isPure _ _ _) fun _ => SPComp.pure_isPure _)
      fun _ => egBoardPost_isPure _ _ _
  · intro bs D
    have h := eg_n_voter_privacy_ddh 𝒫 (bs.map (bitExp 𝒫))
      (fun p => (egBoardPost 𝒫 S
        (p.1, p.2, (𝒫).gexp p.1 (expSum 𝒫 (bs.map (bitExp 𝒫))))).bind D)
    have hl : (bs.map (bitExp 𝒫)).length = bs.length := List.length_map _
    rw [egFullBoardDKG_eq_post, show vote_ideal (egBitVoteParams 𝒫) bs =
      SPComp.pure ⟨expSum 𝒫 (bs.map (bitExp 𝒫)), bs.length⟩ from rfl, SPComp.pure_bind,
      egSimFullBoard, egSimBoard_eq, ← hl]
    unfold AdvantageA at h ⊢
    simp only [SPComp.bind_assoc, SPComp.pure_bind] at h ⊢
    exact h

end OfModule

end CatCrypt.Crypto.ElectionGuard.BoardUC
