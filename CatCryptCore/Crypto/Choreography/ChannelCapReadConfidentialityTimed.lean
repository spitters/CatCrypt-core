/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.ChannelCapReadConfidentiality
import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DeriveReduction.Basic
public import CatCryptCore.Tactics.AutoTime.Basic
public import CatCryptCore.Tactics.StdCosts

/-!
# Running time of the read-confidentiality reduction

`readConfReduction E A Z` runs the read adversary `A` on the captured ciphertext, then the
distinguisher of the environment `Z` from its heap. Its computation tree, compile equation
and costed form come from `derive_reduction`.

## Cost model

The cost rules of `CatCryptCore.Tactics.DeriveTimed`: one unit per call, and
`1 + |keys h₀|` for running from the heap `h₀`. The read adversary has time at most `t` and
call cost at most `b`, the distinguisher time at most `T` and call cost at most `a`.

## Main results

* `readConfReduction.tree.timeBound_timed` — `|keys Z.heap| + t + b + T + a + 3`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.ChannelCapReadConfidentiality

open CatCrypt.Core

derive_reduction readConfReduction

variable {Obs : Type}

open Games.INDCPA in
/-- **Time of the read-confidentiality reduction**: one call of the read adversary, the heap
reset of the environment and one call of its distinguisher. -/
theorem readConfReduction.tree.timeBound_timed (E : EncScheme) (A : E.CT → SPTree.Timed Obs)
    (ACost : E.CT → ℕ) (Z : UCConcrete.Env E.PT (Unit ⊕ Obs)) (c : E.CT)
    (dist : Unit ⊕ Obs → SPTree.Timed Bool) (distCost : Unit ⊕ Obs → ℕ) {T a t b : ℕ}
    (hA : ∀ y, (A y).time ≤ t) (hAC : ∀ y, ACost y ≤ b) (hd : ∀ y, (dist y).time ≤ T)
    (hdC : ∀ y, distCost y ≤ a) :
    SPTree.Timed.stepTime (readConfReduction.tree.timed E A ACost Z c dist distCost) ≤
      Z.heap.data.keys.card + t + b + T + a + 3 := by
  refine (SPTree.Timed.stepTime_delay_bind_bind_le (1 + ACost c, A c) _ _ 0
    (Z.heap.data.keys.card + a + T + 2) (fun _ => by
      simp [SPTree.Timed.stepTime, SPTree.Timed.time_ret]) (fun y => ?_)).trans ?_
  · have := hd y
    have := hdC y
    simp only [SPTree.Timed.stepTime, SPTree.Timed.time_load]
    omega
  · have := hA c
    have := hAC c
    simp only [SPTree.Timed.stepTime]
    omega

end CatCrypt.Crypto.Choreography.ChannelCapReadConfidentiality
