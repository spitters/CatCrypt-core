/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UC
public import CatCryptCore.Crypto.SDist
public import CatCryptCore.Crypto.UCDSL
public import CatCryptCore.Crypto.Advantage
public import CatCryptCore.Crypto.CryptoWord
public import CatCryptCore.Crypto.UCConcrete

/-!
# F_VOTE: Ideal Functionality for Voting Schemes

This file defines the UC ideal functionality F_VOTE for voting schemes,
following the pattern established by Groth (2004) and Cortier et al. (2017).

## Overview

F_VOTE captures an ideal election:
- Each voter submits a vote `v : VoteType`
- The tally function computes the result from all votes
- The adversary sees only the tally result and the number of voters,
  **not** individual votes (ballot privacy)
- The tally is guaranteed to be correct (verifiability)

## Main Definitions

* `VoteParams` -- parameters for F_VOTE (vote type, tally type, tally function)
* `VoteLeak` -- what the adversary learns (tally result + number of voters)
* `vote_ideal` -- ideal functionality: compute tally, leak only the result
* `voteSpec` -- UC specification for voting (via `UCSpec.ofGame`)
* `vote_ideal_game` -- ideal wrapped for UC framework

## Main Results

* `vote_ideal_isPure` -- the ideal functionality is pure
* `vote_uc_from_advantage` -- concrete UC emulation from a per-distinguisher
  ballot-privacy bound
* `vote_perfect` -- UCEmulates 0 when real = ideal
* `vote_privacy` -- adversary learns only the tally (by construction)
* `vote_verifiability` -- tally is correct (by construction)
* Helios realizes F_VOTE (see inline comments)
* ElectionGuard realizes F_VOTE (see inline comments)

## References

* Groth — *Evaluating Security of Voting Schemes in the Universal Composability
  Framework*, ACNS 2004
* Cortier, Galindo, Glondu, Izabachène — *SoK: Verifiability Notions for
  E-Voting Protocols*, S&P 2016 + Belenios UC (CSF 2017)

**0 axioms**, **0 sorries**.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Voting.FVote

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCDSL
open scoped ENNReal

/-! ## Parameters -/

/-- Parameters for the ideal voting functionality F_VOTE.

    `VoteType` is what each voter submits (e.g., a candidate index).
    `TallyType` is the election result (e.g., a histogram of vote counts).
    `tally` is the deterministic tallying function that aggregates votes. -/
structure VoteParams where
  /-- The type of individual votes. -/
  VoteType : Type
  /-- The type of the election result. -/
  TallyType : Type
  /-- Votes must be sampleable (for UC games). -/
  [inst_vote : SampleableType VoteType]
  /-- The tallying function (e.g., counting, ranked choice, etc.). -/
  tally : List VoteType → TallyType

attribute [instance] VoteParams.inst_vote

/-! ## Leakage -/

/-- What the adversary learns from F_VOTE: the tally result and the number
    of voters, but **not** individual votes.

    This captures the ballot privacy guarantee: the adversary cannot
    distinguish two vote lists that produce the same tally. -/
structure VoteLeak (p : VoteParams) where
  /-- The election result (tally of all votes). -/
  result : p.TallyType
  /-- The number of voters (public information). -/
  numVoters : ℕ

/-! ## Ideal Functionality -/

/-- F_VOTE ideal functionality: given a list of votes, compute the tally
    and reveal only the `VoteLeak` (tally result + number of voters).

    The adversary sees `VoteLeak` but never the individual votes.
    This is the standard ideal voting functionality from Groth (2004). -/
noncomputable def vote_ideal (p : VoteParams) :
    List p.VoteType → SPComp (VoteLeak p) :=
  fun votes => SPComp.pure { result := p.tally votes, numVoters := votes.length }

/-- The ideal functionality is pure (no randomness needed). -/
theorem vote_ideal_isPure (p : VoteParams) (votes : List p.VoteType) :
    SPComp.IsPure (vote_ideal p votes) :=
  SPComp.pure_isPure _

/-! ## UC Specification -/

/-- UC specification for voting.

    - `hon` = `List VoteType` : honest parties submit a list of votes
    - `out` = `Unit` : no structured honest output
    - `leak` = `VoteLeak p` : adversary sees only the tally + voter count
    - `sim_if` = `VoteLeak p` : same interface for simulator
    - `view` = `V` : adversary/simulator observable output -/
noncomputable def voteSpec (p : VoteParams) (V : Type) : UCSpec :=
  UCSpec.ofGame (List p.VoteType) (VoteLeak p) V

/-! ## UC Wrapping -/

/-- Ideal functionality wrapped for the UC framework. -/
noncomputable def vote_ideal_game (p : VoteParams) :
    List p.VoteType → SPComp (Unit ⊕ VoteLeak p) :=
  UCProtocol.ofGame (vote_ideal p)

/-! ## UC Security from Ballot Privacy -/

/-- **F_VOTE UC security from a per-distinguisher ballot-privacy bound**
    (composition plumbing, simulator `S = A`): if every distinguisher `D` on
    votes `votes` has advantage at most `bound votes D` between the real voting
    game and the ideal functionality, then the protocol concretely UC-emulates
    F_VOTE, with adversary `A` and environment `Z` charged
    `bound Z.input (envReduction A Z)` (Groth 2004: ballot privacy and
    correctness realize F_VOTE). -/
theorem vote_uc_from_advantage (p : VoteParams) (V : Type)
    (real : List p.VoteType → SPComp (VoteLeak p))
    (bound : List p.VoteType → (VoteLeak p → SPComp Bool) → ℝ≥0∞)
    (hPure_r : ∀ votes, SPComp.IsPure (real votes))
    (hPure_i : ∀ votes, SPComp.IsPure (vote_ideal p votes))
    (hAdv : ∀ votes (D : VoteLeak p → SPComp Bool),
      AdvantageA (real votes) (vote_ideal p votes) D ≤ bound votes D) :
    UCConcrete.UCEmulatesCSim (voteSpec p V)
      (UCProtocol.ofGame real)
      (UCProtocol.ofGame (vote_ideal p)) id (UCConcrete.gameUCBound bound) :=
  UCConcrete.UCEmulatesCSim_of_isPure_advantageA hPure_r hPure_i hAdv

/-- **Perfect F_VOTE UC**: when real and ideal are extensionally equal,
    UC emulation holds at ε = 0.

    This covers the information-theoretically secure case (e.g., an ideal
    tally computation with no leakage beyond the result). -/
theorem vote_perfect (p : VoteParams) (V : Type)
    (real : List p.VoteType → SPComp (VoteLeak p))
    (h : real = vote_ideal p) :
    UCEmulates 0 (voteSpec p V)
      (UCProtocol.ofGame real)
      (UCProtocol.ofGame (vote_ideal p)) :=
  UCEmulates_of_game_eq h

/-! ## Properties -/

/-- **Ballot privacy**: the adversary learns only the tally and voter count,
    never individual votes.

    This holds by construction: `vote_ideal` outputs a `VoteLeak` containing
    only `tally(votes)` and `votes.length`. Two vote lists with the same
    tally and length produce identical adversary views. -/
theorem vote_privacy (p : VoteParams) (votes₁ votes₂ : List p.VoteType)
    (h_tally : p.tally votes₁ = p.tally votes₂)
    (h_len : votes₁.length = votes₂.length) :
    vote_ideal p votes₁ = vote_ideal p votes₂ := by
  simp only [vote_ideal, h_tally, h_len]

/-- **Tally correctness / verifiability**: the ideal functionality computes
    exactly the tally of the submitted votes.

    This holds by construction: F_VOTE applies `tally` deterministically
    and places the result in the `VoteLeak.result` field. -/
theorem vote_verifiability (p : VoteParams) (votes : List p.VoteType) :
    vote_ideal p votes =
      SPComp.pure { result := p.tally votes, numVoters := votes.length } :=
  rfl

/-! ## Connection Theorems -/


-- ElectionGuard with k-of-n threshold decryption realizes F_VOTE, with a bound by a sum of
-- DDH advantages over the ballots: `CatCrypt.Crypto.ElectionGuard.SecurityTheorem.electionguard_uc`
-- and `CatCrypt.Crypto.Voting.EGBridge.electionguard_realizes_fvote`.

end CatCrypt.Crypto.Voting.FVote
