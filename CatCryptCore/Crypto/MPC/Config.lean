/-
Copyright (c) 2024 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Examples.ShamirLagrange
public import CatCryptCore.Crypto.UC

/-!
# MPC Configuration and Shared Types

This file defines the configuration for Maurer's simple MPC protocol,
corruption models, and shared infrastructure for the gate-by-gate proofs.

## Overview

Maurer's MPC protocol works over `ZMod p` using Shamir (t,n)-threshold
secret sharing. The protocol supports:
- **Passive security** when `2 * t < n` (honest majority)
- **Active security** when `3 * t < n` (two-thirds honest)

## Main definitions

* `MPCConfig` — configuration with party count, threshold, and field prime
* `CorruptionSet` — a set of at most `t` corrupted parties
* `honestParties` — complement of corrupt parties
* `gateUCSpec` — UC specification for individual MPC gates

## References

* [Maurer, *Secure Multi-Party Computation Made Simple*, 2002]
* [Haagh-Karbyshev-Oechsner-Spitters-Strub, *Computer-aided proofs for MPC*, CSF 2018]
-/

@[expose] public section

namespace CatCrypt.Crypto.MPC

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Examples.ShamirSecretSharing

open scoped ENNReal

/-! ## MPC Configuration -/

/-- Configuration for an MPC protocol.

    - `n` : number of parties
    - `t` : corruption threshold (max number of corrupt parties)
    - `p` : prime field modulus
    - `hn_lt_p` : enough distinct evaluation points for Shamir
    - `ht_bound` : at least one honest party -/
structure MPCConfig where
  n : Nat
  t : Nat
  p : Nat
  [hp : Fact (Nat.Prime p)]
  [hn : NeZero n]
  hn_lt_p : n < p
  ht_bound : t < n

attribute [instance] MPCConfig.hp MPCConfig.hn

/-- Passive security threshold: honest majority (t < n/2). -/
def MPCConfig.isPassiveSecure (cfg : MPCConfig) : Prop := 2 * cfg.t < cfg.n

/-- Active security threshold: two-thirds honest (t < n/3). -/
def MPCConfig.isActiveSecure (cfg : MPCConfig) : Prop := 3 * cfg.t < cfg.n

/-- Active security implies passive security. -/
theorem MPCConfig.isActiveSecure_implies_passive {cfg : MPCConfig}
    (h : cfg.isActiveSecure) : cfg.isPassiveSecure := by
  unfold isPassiveSecure isActiveSecure at *; omega

/-! ## Corruption Model -/

/-- A corruption set: at most `t` corrupted parties. -/
structure CorruptionSet (cfg : MPCConfig) where
  corrupt : Finset (Fin cfg.n)
  hbound : corrupt.card ≤ cfg.t

/-- The honest parties are the complement of the corrupt set. -/
def honestParties (cfg : MPCConfig) (C : CorruptionSet cfg) : Finset (Fin cfg.n) :=
  Finset.univ \ C.corrupt

/-- There are at least `n - t` honest parties. -/
theorem honestParties_card_ge (cfg : MPCConfig) (C : CorruptionSet cfg) :
    (honestParties cfg C).card ≥ cfg.n - cfg.t := by
  unfold honestParties
  have hcard := C.hbound
  have htn := cfg.ht_bound
  have h3 : (Finset.univ \ C.corrupt).card = cfg.n - C.corrupt.card := by
    simp [Finset.card_sdiff, Finset.card_univ, Fintype.card_fin]
  omega

/-- Under passive security, honest parties form a majority. -/
theorem honestParties_majority {cfg : MPCConfig} (hpass : cfg.isPassiveSecure)
    (C : CorruptionSet cfg) : (honestParties cfg C).card > cfg.t := by
  have h := honestParties_card_ge cfg C
  unfold MPCConfig.isPassiveSecure at hpass
  omega

/-- Under active security, honest parties form a two-thirds majority. -/
theorem honestParties_two_thirds {cfg : MPCConfig} (hact : cfg.isActiveSecure)
    (C : CorruptionSet cfg) : (honestParties cfg C).card > 2 * cfg.t := by
  have h := honestParties_card_ge cfg C
  unfold MPCConfig.isActiveSecure at hact
  omega

/-! ## Share Types -/

/-- Field elements for the MPC protocol. -/
abbrev MPCWord (cfg : MPCConfig) := Word cfg.p

/-- Shares for the MPC protocol. -/
abbrev MPCShare (cfg : MPCConfig) := Share cfg.p

/-- Party index type. -/
abbrev MPCParty (cfg : MPCConfig) := Party cfg.n

/-- All parties as a list (sorted by index). -/
def allParties (cfg : MPCConfig) : List (Fin cfg.n) :=
  (List.finRange cfg.n)

/-- All parties list has no duplicates. -/
theorem allParties_nodup (cfg : MPCConfig) : (allParties cfg).Nodup :=
  List.nodup_finRange cfg.n

/-- All parties list has length n. -/
theorem allParties_length (cfg : MPCConfig) : (allParties cfg).length = cfg.n :=
  List.length_finRange ..

/-- Every party is in allParties. -/
theorem mem_allParties (cfg : MPCConfig) (i : Fin cfg.n) : i ∈ allParties cfg :=
  List.mem_finRange i

/-! ## Secret Sharing Helpers -/

/-- Share a secret using a random degree-(t-1) polynomial.
    Returns shares for all n parties. -/
noncomputable def shareSecret (cfg : MPCConfig) (secret : MPCWord cfg) :
    SPComp (List (MPCShare cfg)) := do
  let enc ← SPComp.sample (PolyEnc cfg.p cfg.t)
  let q := natToPoly cfg.p cfg.t enc.val
  SPComp.pure (makeShares cfg.p cfg.n secret q (allParties cfg))

/-- Get the share value (y-coordinate) for party i. -/
def shareValue {cfg : MPCConfig} (share : MPCShare cfg) : MPCWord cfg := share.2

/-- Get the evaluation point (x-coordinate) for party i. -/
def sharePoint {cfg : MPCConfig} (share : MPCShare cfg) : MPCWord cfg := share.1

/-! ## UC Specifications -/

/-- UC specification for an MPC gate.

    - `hon` : all party inputs (function from party index to field element)
    - `out` : gate result (field element)
    - `leak = sim_if` : adversary's view (list of shares seen by corrupt parties)
    - `view = V` : adversary-chosen output type -/
def gateUCSpec (cfg : MPCConfig) (V : Type) : UCSpec :=
  ⟨Fin cfg.n → MPCWord cfg,
   MPCWord cfg,
   List (MPCShare cfg),
   List (MPCShare cfg),
   V⟩

/-- UC specification for a binary gate (two inputs per party → one output). -/
def binaryGateUCSpec (cfg : MPCConfig) (V : Type) : UCSpec :=
  ⟨(Fin cfg.n → MPCWord cfg) × (Fin cfg.n → MPCWord cfg),
   MPCWord cfg,
   List (MPCShare cfg),
   List (MPCShare cfg),
   V⟩

end CatCrypt.Crypto.MPC
