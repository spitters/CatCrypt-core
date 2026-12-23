/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.UC.DHExchange
public import CatCryptCore.Tactics.DeriveSimulator

/-!
# Running time of the Diffie-Hellman exchange simulator

`derive_reduction` builds the costed form `dhSimH.timed` of the multi-call simulator `dhSimH` of
`CatCrypt.Crypto.SquirrelLogic.UC.DHExchange` and its erasure theorem, with the time of `pub` as
a cost parameter. Its steps scan the history (`dhEnabledB`), which grows by at most one entry
per step (`dhStepK_length` and the lemmas after it), so that after `i` steps a step costs at
most `300 + 20 t + 200 i`, `t` bounding the time of `pub` (`dhSimH.timeBoundGraded_timed`).
`derive_simulator` lifts the costed form and the graded bound to the bundled simulator `dhSim`.

No module imports this file.

## Main results

* `dhSimH.timed`, `dhSimH.erase_timed`: the costed multi-call simulator and its erasure.
* `DHSimInv`, `dhSimH.timeBoundGraded_timed`: its graded time bound.
* `dhSim.timed`, `dhSim.erase_timed`, `dhSim.timeBoundGraded_timed`: the costed bundled
  simulator, its erasure and its graded time bound.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open CatCrypt.Crypto.UCTransparent.FAKE

derive_reduction dhSimH
derive_time_bound dhSimH.start.tree
derive_time_bound dhSimH.resume.tree
derive_time_bound dhSimH.finish.tree

variable {X W : Type} [Fintype X] [Nonempty X] [SampleableType W]

/-- The invariant of the costed simulator after `i` steps: at most `i` history entries. -/
def DHSimInv (i : ℕ) (s : DHSimSt X W) : Prop := s.2.1.length ≤ i

set_option linter.auxLemma false in
/-- **Graded running time of the costed simulator**: after `i` steps every step costs at most
`300 + 20 t + 200 i`, where `t` bounds the time of `pub`; the growth comes from the scans of
the history, of at most `i` entries. The proof unfolds the costed matcher that `derive_reduction`
generates for `dhSimH.start`. -/
theorem dhSimH.timeBoundGraded_timed (pub : X → W) (pubCost : X → ℕ) {t : ℕ}
    (ht : ∀ a, pubCost a ≤ t) :
    (dhSimH.timed pub pubCost).TimeBoundGraded DHSimInv (300 + 20 * t) 200 := by
  have hany : ∀ (h : Hist dhActs (DHMsg X W)) (p : Entry dhActs (DHMsg X W) → Bool),
      List.any.timedCost h p (fun _ => 2) ≤ 7 * h.length + 1 := fun h p => by
    have := List.any.timedCost_le h p (fun _ => 2) (k := 2) (fun _ => le_rfl)
    omega
  refine ⟨by simp [DHSimInv, dhSimH.timed], fun i s e hs => ⟨?_, ?_⟩,
    fun i s o hs => ⟨?_, ?_⟩, fun i s o hs => ⟨?_, ?_⟩⟩
  · have h0 := dhSimH.start.tree.timeBound_timed pub pubCost s e ht
    have h1 := hany s.2.1 (dhActIs .sendA)
    have h2 := hany s.2.1 (dhActIs .sendB)
    have h3 := hany s.2.1 (dhActIs .key)
    simp only [DHSimInv] at hs
    simp only [dhSimH.timed, Prod.mk.eta]
    grind
  · simp only [DHSimInv] at hs
    rcases s with ⟨_ | ab, h, g⟩
    · simp [dhSimH.timed, dhSimH.start.tree.timed, dhSimH.start.tree.match_1.timed,
        SPTree.Timed.delay, SPTree.Timed.AllRet, DHSimInv]
      grind
    · simp only [dhSimH.timed, dhSimH.start.tree.timed, dhSimH.start.tree.match_1.timed,
        SPTree.Timed.delay]
      exact le_trans (dhProc_length pub ab h _) (by simp only at hs; omega)
  · simp only [DHSimInv] at hs
    have h0 := dhSimH.resume.tree.timeBound_timed pub pubCost s o ht
    simp only [dhSimH.timed, Prod.mk.eta]
    rcases s with ⟨_ | ⟨a, b⟩, h, _ | e | e | e⟩ <;>
      simp only at h0 hs <;>
      have h1 := hany h (dhActIs .sendA) <;>
      have h2 := hany h (dhActIs .sendB) <;>
      have h3 := hany h (dhActIs .key) <;>
      grind
  · simp only [DHSimInv] at hs
    simp only [dhSimH.timed, dhSimH.resume.tree.timed]
    exact le_trans (dhResume_length pub s o) (by omega)
  · simp only [DHSimInv] at hs
    have h0 := dhSimH.finish.tree.timeBound_timed pub pubCost s o ht
    simp only [dhSimH.timed, Prod.mk.eta]
    rcases s with ⟨_ | ⟨a, b⟩, h, _ | e | e | e⟩ <;>
      simp only at h0 hs <;>
      have h1 := hany h (dhActIs .sendA) <;>
      have h2 := hany h (dhActIs .sendB) <;>
      have h3 := hany h (dhActIs .key) <;>
      grind
  · simp only [DHSimInv] at hs
    simp only [dhSimH.timed, dhSimH.finish.tree.timed]
    exact le_trans (dhFinish_length pub s o) (by omega)

derive_simulator dhSim

end CatCrypt.Crypto.SquirrelLogic.Examples
