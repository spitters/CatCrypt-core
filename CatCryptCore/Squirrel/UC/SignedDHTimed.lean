/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.UC.SignedDH
public import CatCryptCore.Tactics.DeriveSimulator

/-!
# Running time of the signed Diffie-Hellman exchange simulator

`derive_reduction` builds the costed form `sdSimH.timed` of the multi-call simulator `sdSimH` of
`CatCrypt.Crypto.SquirrelLogic.UC.SignedDH` and its erasure theorem, with the times of the
primitives `pub`, `pk`, `ver` and `sign` of `SDPrims` as cost parameters. Its steps scan the
history (`sdEnabledB`), which grows by at most one entry per step (`sdStepK_length` and the
lemmas after it), so that after `i` steps a step costs at most
`1000 + 50 (t_pub + t_pk + t_ver + t_sign) + 200 i` (`sdSimH.timeBoundGraded_timed`).
`derive_simulator` lifts the costed form and the graded bound to the bundled simulator `sdSim`.

No module imports this file.

## Main results

* `sdSimH.timed`, `sdSimH.erase_timed`: the costed multi-call simulator and its erasure.
* `SDSimInv`, `sdSimH.timeBoundGraded_timed`: its graded time bound.
* `sdSim.timed`, `sdSim.erase_timed`, `sdSim.timeBoundGraded_timed`: the costed bundled
  simulator, its erasure and its graded time bound.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.SignedDH

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open CatCrypt.Crypto.UCTransparent.FAKE

derive_reduction sdSimH
derive_time_bound sdSimH.start.tree
derive_time_bound sdSimH.resume.tree
derive_time_bound sdSimH.finish.tree

variable {X W SK S : Type} [Fintype X] [Nonempty X] [SampleableType W] [Fintype SK]
  [Nonempty SK] [DecidableEq W]

/-- The invariant of the costed simulator after `i` steps: at most `i` history entries. -/
def SDSimInv (i : ℕ) (s : SDSimSt X W SK S) : Prop := s.2.1.length ≤ i

set_option linter.auxLemma false in
/-- **Graded running time of the costed simulator**: after `i` steps every step costs at most
`1000 + 50 (t_pub + t_pk + t_ver + t_sign) + 200 i`, where the `t` bound the times of the
primitives; the growth comes from the scans of the history, of at most `i` entries. The proof
unfolds the costed matcher that `derive_reduction` generates for `sdSimH.start`. -/
theorem sdSimH.timeBoundGraded_timed (G : SDPrims X W SK S) (pubCost : X → ℕ)
    (pkCost : SK → ℕ) (verCost : S → SDMsg X W SK S → S → ℕ)
    (signCost : SK → SDMsg X W SK S → ℕ) {tp tk tv ts : ℕ} (hp : ∀ a, pubCost a ≤ tp)
    (hk : ∀ a, pkCost a ≤ tk) (hv : ∀ a m s, verCost a m s ≤ tv)
    (hsg : ∀ a m, signCost a m ≤ ts) :
    (sdSimH.timed G pubCost pkCost verCost signCost).TimeBoundGraded SDSimInv
      (1000 + 50 * (tp + tk + tv + ts)) 200 := by
  refine ⟨by simp [SDSimInv, sdSimH.timed], fun i s e hs => ⟨?_, ?_⟩,
    fun i s o hs => ⟨?_, ?_⟩, fun i s o hs => ⟨?_, ?_⟩⟩
  · have h0 := sdSimH.start.tree.timeBound_timed G s e
    simp only [sdSimH.timed, Prod.mk.eta]
    omega
  · simp only [SDSimInv] at hs
    rcases s with ⟨_ | v, h, g⟩
    · simp [sdSimH.timed, sdSimH.start.tree.timed, sdSimH.start.tree.match_1.timed,
        SPTree.Timed.delay, SPTree.Timed.AllRet, SDSimInv]
      grind
    · simp [sdSimH.timed, sdSimH.start.tree.timed, sdSimH.start.tree.match_1.timed,
        SPTree.Timed.delay, SPTree.Timed.AllRet, SDSimInv]
      grind
  · simp only [SDSimInv] at hs
    have h0 := sdSimH.resume.tree.timeBound_timed G s o pubCost pkCost verCost signCost hp hk hv
      hsg
    simp only [sdSimH.timed, Prod.mk.eta]
    rcases s with ⟨_ | v, h, _ | e | e | e | e | e⟩ <;> simp only at h0 hs <;> omega
  · simp only [SDSimInv] at hs
    simp only [sdSimH.timed, sdSimH.resume.tree.timed]
    exact le_trans (sdResume_length G s o) (by omega)
  · simp only [SDSimInv] at hs
    have h0 := sdSimH.finish.tree.timeBound_timed G s o pubCost pkCost verCost signCost hp hk hv
      hsg
    simp only [sdSimH.timed, Prod.mk.eta]
    rcases s with ⟨_ | v, h, _ | e | e | e | e | e⟩ <;> simp only at h0 hs <;> omega
  · simp only [SDSimInv] at hs
    simp only [sdSimH.timed, sdSimH.finish.tree.timed]
    exact le_trans (sdFinish_length G s o) (by omega)

derive_simulator sdSim

end CatCrypt.Crypto.SquirrelLogic.Examples.SignedDH
