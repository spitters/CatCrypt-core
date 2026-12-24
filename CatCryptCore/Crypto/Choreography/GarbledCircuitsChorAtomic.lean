/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Atomic
public import CatCryptCore.Crypto.GarbledCircuits.Bridge

/-!
# Garbled Circuits as an Atomic Choreography

Native atomic-container version of the Yao garbled-circuit choreography.
This is the migration of the legacy `BroadcastChor`-based
`Choreography/GarbledCircuitsChor.lean` to the atomic `ChoreoProg cfg'`
infrastructure.

## Atomic version of the protocol

Yao two-party computation with garbled circuits has the following
classical structure:

1. **Garble.**  The garbler locally garbles the circuit on its known
   input bits, sampling fresh randomness to produce a garbled circuit
   `gc` together with the encoded input labels `encInputs`.
2. **Send garbled circuit + labels.**  The garbler sends the garbled
   circuit and the (combined) input labels to the evaluator.  In a
   real two-party protocol the evaluator's labels would be obtained
   via OT; the abstract `ec_gc_real` model does not separate the two
   parties' input-label slices, so we expose the same single message.
3. **Evaluate.**  The evaluator (conceptually) evaluates the garbled
   circuit on the encoded inputs to learn the output.  The evaluation
   step is deterministic and lives downstream of the choreography.

The legacy `BroadcastChor`-based version collapses the entire garble
+ encode step into a single `BroadcastChor.act` payload.  The atomic
version exposes:

* the garbler's randomness-consuming `garble` step as a `localOp`
  invoked at the garbler — this names the only fresh-randomness
  shape in the choreography;
* the garbler-to-evaluator transmission as a directed `send`,
  matching the wire structure of Yao's protocol;
* the protocol output as the same `(GarbledCircuit W × List W)` pair
  produced by `ec_gc_real`.

## Migration differences from `OPRFChorAtomic` / `EDHOCChorAtomic`

* Two parties (garbler = 0, evaluator = 1), with one directed
  garbler→evaluator `send`.
* The local-effect signature exposes a single `garble` shape per
  party returning `GarbledCircuit W × List W`.  Only the garbler
  invokes it in this protocol; uniformly typing every party with the
  same local signature mirrors the OPRF/EDHOC pattern.
* The wire message type is `GarbledCircuit W × List W` — the same
  payload that the garbler sends to the evaluator.

The legacy `Choreography/GarbledCircuitsChor.lean` continues to work
unchanged.  This file complements it as a demonstration of the
native atomic pattern.

## References

* `Atomic/Op.lean` — atomic ChoreoOp signature
* `Atomic/Centralised.lean` — centralised handler
* `Atomic/Morphism.lean` — chorEPP packaging
* `Atomic/RunOutput.lean` — channel-state extraction
* `GarbledCircuitsChor.lean` — legacy `BroadcastChor` version
* `GarbledCircuits/EasyCryptModel.lean` — `ECGarble`, `ec_gc_real`
* Yao 1986; Bellare--Hoang--Rogaway 2012 (BHR garbling-scheme
  framework)
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.GarbledCircuitsChorAtomic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Choreography.Atomic
open CatCrypt.Crypto.Choreography.ContainerChor (Container)
open CatCrypt.Crypto.GarbledCircuits.Bridge
open CatCrypt.Crypto.GarbledCircuits.EasyCryptModel
open CatCrypt.Crypto.MPC.YaoGC
open scoped ENNReal

variable {W : Type} [SampleableType W] [Inhabited W]

/-! ## Section 1: Local-effect signature for garbled circuits

Each party's only local capability we expose at the atomic layer is
"garble the circuit on the garbler's input".  The shape is the
circuit `c : ECCircuit` (the input bit-vector is part of the
configuration of the local handler — see Section 4) and the response
is the garbled-circuit + encoded-input pair `GarbledCircuit W × List W`.
Only the garbler invokes this op in the choreography, but giving
every party the same uniform local signature mirrors the
OPRF / EDHOC pattern. -/

/-- Local-effect signature for garbled circuits: a single `garble`
    operation taking an `ECCircuit` and returning the garbled circuit
    + encoded input labels pair `GarbledCircuit W × List W`. -/
def gcLocalSig (W : Type) : Container where
  Shape := ECCircuit
  Pos   := fun _ => GarbledCircuit W × List W

/-! ## Section 2: Atomic configuration

Two parties (garbler and evaluator).  The wire message type is
`GarbledCircuit W × List W` — the garbler sends the garbled circuit
and the (combined) input labels to the evaluator.  In a full Yao
protocol the evaluator obtains its own input labels via OT; the
abstract `ec_gc_real` model bundles all input labels into the same
list, so the atomic choreography mirrors that single-message
structure. -/

/-- Two-party atomic configuration for garbled circuits: garbler and
    evaluator exchanging `(GarbledCircuit W × List W)` messages, each
    with the `gcLocalSig` local signature. -/
@[reducible] def cfgAtomic (W : Type) : ChoreoConfig' where
  numParties := 2
  Msg        := GarbledCircuit W × List W
  LocalSig   := fun _ => gcLocalSig W

/-- The garbler (party 0) — generates the garbled circuit. -/
def garbler : Party' (cfgAtomic W) := ⟨0, by show 0 < 2; omega⟩

/-- The evaluator (party 1) — evaluates the garbled circuit on the
    encoded inputs. -/
def evaluator : Party' (cfgAtomic W) := ⟨1, by show 1 < 2; omega⟩

/-! ## Section 3: The atomic choreography

The full Yao garbled-circuits flow in atomic form:

1. **Garbler** invokes `garble` (`localOp`), consuming fresh
   randomness to produce `(gc, encInputs)`.
2. **Garbler → Evaluator** `send` carrying the garbled circuit and
   the encoded input labels.
3. The choreography returns the `(gc, encInputs)` pair, mirroring the
   output of `ec_gc_real`.  Downstream evaluation is deterministic
   and is performed by the evaluator outside the choreographic
   layer. -/

/-- Yao garbled circuits as an atomic choreography parameterised by
    the circuit `c : ECCircuit`.  The garbling scheme `G` and the
    input function `x` are threaded through the global per-party
    local handler (`globalH`) below; the choreography itself is
    purely structural (one `localOp` + one `send` + return).  The
    output is the same `(GarbledCircuit W × List W)` pair returned
    by `ec_gc_real G x c`. -/
noncomputable def chorAtomic (c : ECCircuit) :
    ChoreoProg (cfgAtomic W) (GarbledCircuit W × List W) :=
  -- Garbler: invoke the `garble` local op on the circuit.
  Container.FreeM.bind (localOp (garbler (W := W)) c) fun gcAndEnc =>
  -- Garbler → Evaluator: send the garbled circuit + encoded input
  -- labels.
  Container.FreeM.bind
      (send (garbler (W := W)) (evaluator (W := W)) gcAndEnc)
      fun _ =>
  Container.FreeM.ret gcAndEnc

/-! ## Section 4: Defaults and global handler

The defaults supply placeholder values for non-active parties.  The
placeholder garbled circuit is the empty payload of size 0 and the
placeholder label list is the empty list — these are vacuous because
the only consumer of the `garble` local op is the garbler itself,
and the only consumer of the directed `send` is the evaluator.

The global handler implements every party's `garble` local op via
`G.garble c (x c)`, threading the input function `x` through the
operation. -/

/-- Default placeholder bundle for atomic garbled circuits.  The
    placeholder garbled circuit is the empty `⟨0, []⟩` and the
    placeholder label list is `[]`.  Because the protocol is
    well-projected (the `garble` localOp is only consumed by the
    garbler's own continuation, and the directed `send` is only
    consumed at the evaluator), correctness theorems do not depend
    on the particular placeholder values. -/
noncomputable def defaults : Defaults (cfgAtomic W) where
  msg        := (⟨0, []⟩, [])
  local_resp := fun _ _ => (⟨0, []⟩, [])

/-- The global per-party local handler for atomic garbled circuits:
    every party's single `garble` shape executes via
    `G.garble c (x c)`.  Only the garbler actually invokes it; the
    handler is uniform per-party, matching the
    OPRF / EDHOC pattern. -/
noncomputable def globalH
    (G : ECGarble W) (x : ECCircuit → List Bool) :
    ∀ q : Party' (cfgAtomic W),
      ∀ o : ((cfgAtomic W).LocalSig q).Shape,
        SPComp (((cfgAtomic W).LocalSig q).Pos o) :=
  fun _ c => G.garble c (x c)

/-! ## Section 5: Centralised execution

`chorEPP_runOutput` runs the atomic choreography from the empty
channel state and projects out the output.  The result is a plain
`SPComp (GarbledCircuit W × List W)` that can compose with the
existing garbled-circuits security infrastructure
(`ec_gc_real`, `ec_gc_uc_secure` in `GarbledCircuits/Bridge.lean`). -/

/-- Centralised execution of the atomic garbled-circuits
    choreography. -/
noncomputable def realAtomic
    (G : ECGarble W) (x : ECCircuit → List Bool) (c : ECCircuit) :
    SPComp (GarbledCircuit W × List W) :=
  chorEPP_runOutput (cfg := cfgAtomic W)
    (defaults (W := W)) (globalH G x) (chorAtomic (W := W) c)

end CatCrypt.Crypto.Choreography.GarbledCircuitsChorAtomic
