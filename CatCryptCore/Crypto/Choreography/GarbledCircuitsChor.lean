/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.EPPCorrectness
public import CatCryptCore.Crypto.GarbledCircuits.Bridge

/-!
# Garbled Circuits as a Broadcast Choreography

This file expresses the EasyCrypt-style garbled circuit protocol as a broadcast
choreography, connecting the choreographic framework to the existing UC
security theorem (`ec_gc_uc_secure`).

## Protocol Structure (as Choreography)

1. **Broadcast (Garbler)**: Garble the circuit and produce `(garbledCircuit,
   encodedInputs)`. All parties learn the result.

The garbling step is modeled as a single broadcast because the centralized
semantics sees the garbler's computation atomically. The 2PC structure
(garbler creates, evaluator evaluates) is captured at the projection level.

## Main results

* `garbledCircuitsChor` — Garbled circuits as 1-step `BroadcastChor`
* `garbledCircuitsChor_denote_eq` — centralized semantics = `ec_gc_real`
* `garbledCircuits_epp_sdist_zero` — EPP projection has sdist 0
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.GarbledCircuitsChor

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Choreography
open CatCrypt.Crypto.GarbledCircuits.Bridge
open CatCrypt.Crypto.GarbledCircuits.EasyCryptModel
open CatCrypt.Crypto.MPC.YaoGC
open UCMonad.ITreeNUC UCMonad.StateTITreeN
open scoped ENNReal

/-! ## Configuration -/

variable {W : Type} [SampleableType W]

/-- Choreographic configuration for garbled circuits: 2 parties,
    garbled circuit + encoded input values. -/
@[reducible] def gcChorCfg : ChoreoConfig where
  numParties := 2
  Val := GarbledCircuit W × List W

/-- The garbler is party 0. -/
def garbler : Party (gcChorCfg (W := W)) :=
  ⟨0, by show 0 < 2; omega⟩

/-! ## Garbled Circuits Choreography -/

/-- Garbled circuits as a 1-step broadcast choreography.

    The garbler garbles the circuit for input `x c`, producing a garbled
    circuit and encoded input labels. The evaluator can then evaluate
    the garbled circuit on the encoded inputs to learn the output. -/
noncomputable def garbledCircuitsChor
    (G : ECGarble W) (x : ECCircuit → List Bool) (c : ECCircuit) :
    BroadcastChor (gcChorCfg (W := W)) (GarbledCircuit W × List W) :=
  .act (garbler (W := W)) (ec_gc_real G x c) fun result => .ret result

/-! ## Semantic Equivalence -/

/-- The centralized semantics of the choreographic garbled circuits matches
    the direct protocol. Both compute `ec_gc_real G x c`. -/
theorem garbledCircuitsChor_denote_eq
    (G : ECGarble W) (x : ECCircuit → List Bool) (c : ECCircuit) :
    (garbledCircuitsChor G x c).denote = ec_gc_real G x c := by
  exact SPComp.bind_pure _

/-! ## EPP Correctness -/

/-- The ITreeN-projected garbled circuits has sdist 0 from the embedded
    centralized semantics. -/
theorem garbledCircuits_epp_sdist_zero
    (G : ECGarble W) (x : ECCircuit → List Bool) (c : ECCircuit)
    (n : Nat) (party : Party (gcChorCfg (W := W))) :
    sdistITreeN n choreoEventSig choreoHandler
      (fun () => (garbledCircuitsChor G x c).projectITreeN party n)
      (fun () => embedSPComp n (garbledCircuitsChor G x c).denote) = 0 :=
  epp_sdist_zero party n (garbledCircuitsChor G x c)

end CatCrypt.Crypto.Choreography.GarbledCircuitsChor
