/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Consensus.UC.Finality

/-!
# Witness of the FFG gadget realization

`FFGGadget.ffg_realizes` at the one-validator instance of `FFGGadget.Example`.

## Main results

* `ffg_indist_witness` — at the instance `cfg` with window `1` and pruning depth `0`, with every
  hypothesis of `ffg_realizes` discharged by `Example.instance_hyps`, the FFG gadget over the
  tree simulator realizes `F_FinTree` with the bound `0`, and `0 < 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCryptCore.Consensus.UC.FFGGadget

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent
open CatCryptCore.Consensus.UC.FTree CatCryptCore.Consensus.Finality FFG
open scoped ENNReal

/-- **`ffg_realizes` at the one-validator instance**: the gadget over the one-party line tree has
advantage `0` against every environment, and `0 < 1`. -/
theorem ffg_indist_witness :
    RealizesBound (ffgWorld Example.cfg Example.lineST Example.lv Example.lineP (Example.lv 0) id
        (Example.lv 0))
      (ideal (finF Example.cfg Example.lineST Example.lv Example.lineP (Example.lv 0) id
          (Example.lv 0) 1 0)
        (ffgSim Example.cfg Example.lineST Example.lv Example.lineP (Example.lv 0) id
          (Example.lv 0)))
      (fun _ _ => 0) ∧ (0 : ℝ≥0∞) < 1 := by
  obtain ⟨hST, hout, hov, hinit, hP, hset, hΔ, hA, hL, hcut, hE, hv₀, hstart⟩ :=
    Example.instance_hyps
  exact ⟨ffg_realizes hST Example.lv hov hinit hP hset hΔ hA hL hcut hE hv₀ hstart hout,
    zero_lt_one⟩

end CatCryptCore.Consensus.UC.FFGGadget
