/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Link
import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DeriveReduction.Basic
public import CatCryptCore.Tactics.DeriveTimeBound.Basic
public import CatCryptCore.Tactics.AutoTime.Basic
public import CatCryptCore.Crypto.OracleAdversaryFree
public import CatCryptCore.Core.SPTreeTimedFree
public import CatCryptCore.Crypto.OracleAdversaryPotential
public import CatCryptCore.ForMathlib.ListLength
public import CatCryptCore.Tactics.StdCosts

/-!
# Running time of the reduction through a protocol

The costed form of `OProt.simRed`, the adversary `B` of the oracle `(Q, A)` with every query
answered by the program of a protocol `R`, and its erasure theorem; `derive_reduction` also
derives the costed form of `OProt.impl`, the protocol `R` read as a simulator of the oracle it
exports. Every derivation of a reduction that runs a linked protocol costs these, so the companions
of such reductions import this module and reuse its certificates: a companion that derived them
itself would clash with every other one in the collection of time certificates.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent.OProt

open CatCrypt.Core OracleAdv.Timed

derive_reduction simRed

open OracleAdv.Timed in
/-- **Running time of `simRed`.** If `B` runs in time `T` with at most `q` queries, the oracle
program of every step of `R` runs in time `t`, and the cost companion `stepCost` is at most `t`,
then the costed reduction runs in time `T + q * (t + t + 2)`. -/
theorem simRed.timeBound_timed {υ Q A Q' A' : Type} (R : OProt υ Q A Q' A')
    (B : OracleAdv.Timed Q A Bool) (stepCost : υ → Q → ℕ) {t T q : ℕ}
    (hB : B.TimeBound T) (hq : B.erase.IsQueryBound q)
    (hs : ∀ u d, (ofAdv (R.step u d)).TimeBound t) (hc : ∀ u d, stepCost u d ≤ t) :
    StepTimeBound (simRed.timed R B stepCost) (T + q * (t + t + 2)) := by
  have himpl : ∀ (u : υ) (d : Q),
      StepTimeBound (delay 1 (impl.timed R u d stepCost)) (t + t + 2) := by
    intro u d
    have h1 := (hs u d)
    have hb := timeBound_bind h1 (n := 0)
      (f := fun p => (0, (ret (p.2, p.1) : OracleAdv.Timed Q' A' (A × υ))))
      fun _ => ⟨le_rfl, trivial⟩
    have h2 := stepTimeBound_delay (c := 1) (stepTimeBound_delay (c := 1 + stepCost u d) hb)
    have h3 := hc u d
    simp only [impl.timed]
    exact h2.mono (by omega)
  have hsim := timeBound_simulate _ himpl hB hq R.init
  have hb := timeBound_bind hsim.2 (n := 0)
    (f := fun x => (0, (ret x.1 : OracleAdv.Timed Q' A' Bool))) fun _ => ⟨le_rfl, trivial⟩
  have h2 := stepTimeBound_delay (c := (simulate (fun u q ↦ delay 1 (impl.timed R u q stepCost)) B
    R.init).1) hb
  simp only [simRed.timed]
  refine h2.mono ?_
  have h4 := hsim.1
  omega

end CatCrypt.Crypto.UCTransparent.OProt
