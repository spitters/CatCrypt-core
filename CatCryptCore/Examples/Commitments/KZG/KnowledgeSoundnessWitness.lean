/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Examples.Commitments.KZG.KnowledgeSoundness
public import CatCryptCore.Examples.ToyPairingGroup

/-!
# Witness of the knowledge soundness bound of KZG

`KZG_knowledge_sound` quantifies over a pairing group `P`, a degree bound `t` and an AGM
adversary `A`, and has no further hypothesis. The theorem here applies it in the pairing group
`zmodPairingGroup 2` of `ZMod 2` at the degree bound `t = 1`. The bound is `2` times the t-SDH
advantage of the reduction `ks_to_tSDH`; it has no term other than that advantage.

## Main results

* `KZG_knowledge_sound_witness` — the bound at `zmodPairingGroup 2` and `t = 1`
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace CatCrypt.Examples.Commitments.KZGWitness

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open CatCrypt.Examples.Commitments.KZG (KnowledgeSoundness_Game_Full ks_to_tSDH
  KZG_knowledge_sound)

/-- **Witness of `KZG_knowledge_sound`.** In the pairing group of `ZMod 2` at the degree bound
`t = 1`, the probability that an AGM adversary `A` wins the knowledge soundness game of KZG is at
most `2` times the t-SDH advantage of the reduction `ks_to_tSDH` applied to `A`. -/
theorem KZG_knowledge_sound_witness (A : AGMAdversary (zmodPairingGroup 2) 1) :
    prTrue (KnowledgeSoundness_Game_Full (zmodPairingGroup 2) 1 A) Heap.empty ≤
      2 * tSDH_Advantage (zmodPairingGroup 2) 1 (ks_to_tSDH (zmodPairingGroup 2) 1 A) := by
  have h := KZG_knowledge_sound (zmodPairingGroup 2) 1 A
  norm_num at h
  exact h

end CatCrypt.Examples.Commitments.KZGWitness
