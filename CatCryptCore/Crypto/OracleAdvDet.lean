/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.OracleSimulation

/-!
# Deterministic runs of oracle adversaries

`runDet f A s` runs an oracle adversary `A` against a deterministic oracle `f` from the state
`s`. It returns the output and the final oracle state, and `none` when `A` samples. A
deterministic run that returns agrees with the distributional run `OracleAdv.run` against the
point-mass oracle.

## Main results

* `runDet` — the deterministic run of an oracle adversary, `none` when it samples.
* `runDet_bind` — the deterministic run of a bind is the bind of the runs.
* `run_pure_of_runDet` — a deterministic run that returns is the run against the point-mass
  oracle, which is the point mass at the result.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto

variable {Q Ans S α β : Type}

/-- The run of an oracle adversary against the deterministic oracle `f`: the output and the
final oracle state, and `none` when the adversary samples. -/
def runDet (f : S → Q → Ans × S) : OracleAdv Q Ans α → S → Option (α × S)
  | .ret a, s => some (a, s)
  | .rand _ _, _ => none
  | .query q k, s => runDet f (k (f s q).1) (f s q).2

/-- The deterministic run of a bind. -/
theorem runDet_bind (f : S → Q → Ans × S) (A : OracleAdv Q Ans α)
    (g : α → OracleAdv Q Ans β) (s : S) :
    runDet f (A.bind g) s = (runDet f A s).bind fun x => runDet f (g x.1) x.2 := by
  induction A generalizing s with
  | ret a => rfl
  | rand p k ih => rfl
  | query q k ih => exact ih _ _

/-- A deterministic run that returns is the run against the point-mass oracle. -/
theorem run_pure_of_runDet (f : S → Q → Ans × S) {A : OracleAdv Q Ans α} {s : S} {x : α × S}
    (h : runDet f A s = some x) :
    OracleAdv.run (fun s q => PMF.pure (f s q)) A s = PMF.pure x := by
  induction A generalizing s with
  | ret a =>
    simp only [runDet, Option.some.injEq] at h
    simp [h]
  | rand p k ih => simp [runDet] at h
  | query q k ih =>
    simp only [OracleAdv.run_query, PMF.pure_bind]
    exact ih _ h

end CatCrypt.Crypto
