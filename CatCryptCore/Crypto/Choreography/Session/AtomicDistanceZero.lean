/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Session.OutputMatches

/-!
# The scheduled execution of a matching choreography is at distance zero

From `OutputMatches D globalH c real`, that is `chorEPP_runOutput D globalH c =
real`, the output of the per-party scheduled execution has statistical
distance `0` from `real`:

```
sdist (fun () => bind (scheduledHandler D globalH c (Channels.empty cfg))
                      (fun (a, _) => pure a))
      (fun () => real) = 0
```

The proof composes `chorEPP_runOutput_eq_scheduled` with the hypothesis, then
`sdist_self`. It is the atomic analogue of `epp_sdist_zero` and
`epp_uc_zero_from_eq` (`Crypto/Choreography/EPPCorrectness.lean`); the `ITreeN`
form is `Atomic/ProjectITreeN.atomicEppDistCBound`.

## Main results

* `atomicEPP_uc_zero` — the distance-zero statement above.

## References

* Acay, Gancher, Recto, Myers. *Secure Synthesis of Distributed Cryptographic
  Applications.* CSF 2024.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Session.AtomicDistanceZero

open CatCrypt.Crypto.Choreography.Atomic
open CatCrypt.Crypto.Choreography.Session
open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open scoped ENNReal

variable {cfg : ChoreoConfig'} [DecidableEq (Party' cfg)] (D : Defaults cfg)

/-- If the atomic EPP output `chorEPP_runOutput D globalH c` equals `real`
(`OutputMatches`), the output of the per-party scheduled execution has statistical
distance `0` from `real`. The atomic analogue of `epp_sdist_zero`. -/
theorem atomicEPP_uc_zero
    (globalH : ∀ q : Party' cfg, ∀ o : (cfg.LocalSig q).Shape,
                 SPComp ((cfg.LocalSig q).Pos o))
    {Out : Type} (c : ChoreoProg cfg Out) (real : SPComp Out)
    (hMatch : OutputMatches D globalH c real) :
    sdist
      (fun () => SPComp.bind (scheduledHandler D globalH c (Channels.empty cfg))
                    (fun (a, _) => SPComp.pure a))
      (fun () => real) = 0 := by
  have h : (fun () => SPComp.bind (scheduledHandler D globalH c (Channels.empty cfg))
              (fun (a, _) => SPComp.pure a)) = (fun (_ : Unit) => real) := by
    funext ()
    rw [← chorEPP_runOutput_eq_scheduled]
    exact hMatch
  simp_all [sdist_self]

end CatCrypt.Crypto.Choreography.Session.AtomicDistanceZero
