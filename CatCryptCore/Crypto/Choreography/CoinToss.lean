/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.EPPCorrectness
public import CatCryptCore.Examples.CoinToss
public import Mathlib.Data.ZMod.Basic

/-!
# Coin Toss as a Broadcast Choreography

This file expresses the two-party coin toss protocol as a broadcast choreography
and derives its correctness from the EPP framework.

## Protocol

Two parties (Alice and Bob) each sample a random element from `ZMod p`.
They broadcast their samples. The output is their sum `a + b`, which is
uniformly distributed over `ZMod p`.

## Main results

* `coinTossChor` — the coin toss expressed as a `BroadcastChor`
* `coinTossChor_denote_eq` — centralized semantics matches `coinTossReal`
* `coinToss_epp_sdist_zero` — EPP projection has sdist 0 from ideal
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.CoinToss

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open UCMonad.ITreeNUC UCMonad.StateTITreeN
open CatCrypt.Crypto.Choreography
open CatCryptCore.Examples.CoinToss
open scoped ENNReal

variable (p : Nat) [hp : Fact (Nat.Prime p)]

/-- `p` is nonzero, so arithmetic modulo `p` is defined. -/
instance : NeZero p := ⟨Nat.Prime.ne_zero hp.out⟩

/-! ## Configuration -/

/-- Two-party configuration with `ZMod p` values. -/
@[reducible] def coinTossCfg : ChoreoConfig where
  numParties := 2
  Val := ZMod p

/-- Alice is party 0. -/
def alice : Party (coinTossCfg p) := ⟨0, by simp [coinTossCfg]⟩

/-- Bob is party 1. -/
def bob : Party (coinTossCfg p) := ⟨1, by simp [coinTossCfg]⟩

/-! ## Choreography Definition -/

/-- The coin toss as a broadcast choreography:
    1. Alice samples `a : ZMod p`
    2. Bob samples `b : ZMod p`
    3. Output `a + b` -/
noncomputable def coinTossChor :
    BroadcastChor (coinTossCfg p) (ZMod p) :=
  .act (alice p) (SPComp.sample (ZMod p)) fun a =>
  .act (bob p) (SPComp.sample (ZMod p)) fun b =>
  .ret ((a : ZMod p) + (b : ZMod p))

/-! ## Semantic Equivalence -/

/-- The centralized semantics of the choreography matches `coinTossReal`. -/
theorem coinTossChor_denote_eq :
    (coinTossChor p).denote = coinTossReal p () := by
  simp only [coinTossChor, BroadcastChor.denote, coinTossReal]

/-- The choreography's centralized semantics equals the ideal coin toss. -/
theorem coinTossChor_denote_eq_ideal :
    (coinTossChor p).denote = coinTossIdeal p () := by
  exact (coinTossChor_denote_eq p).trans (congrFun (coinToss_eq p) ())

/-! ## EPP Correctness -/

/-- The ITreeN-projected coin toss has sdist 0 from the embedded ideal.
    This is the end-to-end correctness result for the coin toss EPP:
    the distributed protocol (with round barriers) is distributionally
    identical to the ideal functionality. -/
theorem coinToss_epp_sdist_zero (n : Nat) (party : Party (coinTossCfg p)) :
    sdistITreeN n choreoEventSig choreoHandler
      (fun () => (coinTossChor p).projectITreeN party n)
      (fun () => embedSPComp n (coinTossIdeal p ())) = 0 := by
  simp_all [sdistITreeN, (coinTossChor p).flattenAll_projectITreeN_eq_denote party n,
    coinTossChor_denote_eq_ideal, flattenAll_embedSPComp, sdist_self]

end CatCrypt.Crypto.Choreography.CoinToss
