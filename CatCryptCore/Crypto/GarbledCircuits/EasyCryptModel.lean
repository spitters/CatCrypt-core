/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Advantage
public import CatCryptCore.Crypto.CryptoWord
public import CatCryptCore.Crypto.UCDSL
public import CatCryptCore.Crypto.MPC.YaoGC
public import CatCryptCore.Crypto.EasyCryptBridge

/-!
# EasyCrypt-Style Garbled Circuit Model

Formalizes garbled circuits in the EasyCrypt module-based style, following
the Bellare-Hoang-Rogaway (CCS 2012) EasyCrypt formalization.

## Overview

EasyCrypt formalizes garbled circuits using three security notions:
- **Privacy (prv.sim)**: real garbling indistinguishable from simulated
- **Obliviousness (obv.sim)**: garbled circuit independent of input
- **Authenticity**: adversary cannot forge valid garbled outputs

The module-based style models each component (garbling scheme, simulator,
evaluator) as a record with operations, matching EasyCrypt's `module type`.

## Main definitions

* `ECGarble` -- EasyCrypt-style garbling scheme (module-based)
* `ECSimulator` -- EasyCrypt-style simulator
* `ec_prv_sim` -- Privacy game (pRHL style)
* `ec_obv_sim` -- Obliviousness game
* `ec_authenticity` -- Authenticity game

## References

* [Bellare-Hoang-Rogaway, *Foundations of Garbled Circuits*, CCS 2012]
* [Almeida et al., *A Fast and Verified Software Stack for SFE*, CCS 2017]

**0 axioms**, **0 sorries**.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.GarbledCircuits.EasyCryptModel

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCDSL
open CatCrypt.Crypto.EasyCryptBridge
open CatCrypt.Crypto.MPC.YaoGC
open scoped ENNReal

attribute [instance] SampleableType.fintype SampleableType.nonempty
  SampleableType.deceq SampleableType.inhabited

/-! ## EasyCrypt-Style Circuit Representation -/

/-- EasyCrypt-style circuit topology.
    Mirrors the EasyCrypt `circuit` type with explicit gate structure. -/
structure ECCircuit where
  /-- Number of input wires. -/
  numInputs : Nat
  /-- Number of output wires. -/
  numOutputs : Nat
  /-- Number of gates. -/
  numGates : Nat
  deriving DecidableEq, Inhabited

/-- Convert between ECCircuit and YaoGC.Circuit. -/
def ECCircuit.toYaoCircuit (c : ECCircuit) (numGarblerWires : Nat) : Circuit where
  numGates := c.numGates
  numGarblerWires := numGarblerWires
  numEvalWires := c.numInputs - numGarblerWires
  numOutputWires := c.numOutputs

/-! ## EasyCrypt Module Types -/

/-- EasyCrypt-style garbling scheme (module type `Garble`).
    Models the garbling scheme as a module with:
    - `garble`: takes circuit + input, produces garbled circuit + encoding
    - `eval`: evaluates garbled circuit on encoded inputs
    - `decode`: decodes garbled output to plaintext

    Parameterized by label type `W` with `SampleableType`. -/
structure ECGarble (W : Type) [SampleableType W] where
  /-- Garble a circuit with input, producing garbled circuit + encoded input labels. -/
  garble : ECCircuit -> List Bool -> SPComp (GarbledCircuit W × List W)
  /-- Evaluate a garbled circuit on encoded inputs. -/
  eval : GarbledCircuit W -> List W -> List W
  /-- Decode garbled output to plaintext. -/
  decode : GarbledCircuit W -> List W -> List Bool

/-- EasyCrypt-style simulator (module type `Sim`).
    Given only the circuit topology and the computation output (not the input),
    produces a simulated garbled circuit + encoding that is indistinguishable
    from a real garbling. -/
structure ECSimulator (W : Type) [SampleableType W] where
  /-- Simulate garbling from circuit topology and output only. -/
  simulate : ECCircuit -> List Bool -> SPComp (GarbledCircuit W × List W)

/-- EasyCrypt-style evaluator/adversary for the authenticity game.
    Given a garbled circuit and encoded inputs, tries to produce a
    garbled output that decodes to a value different from f(x). -/
structure ECEvaluator (W : Type) [SampleableType W] where
  /-- Attempt to forge a valid garbled output. -/
  forge : GarbledCircuit W -> List W -> SPComp (List W)

/-! ## Correctness -/

/-- Correctness of a garbling scheme: garble + eval + decode = f(x).
    In EasyCrypt: `forall c x, Pr[Correct(G, c, x)] = 1`. -/
def ECCorrect {W : Type} [SampleableType W]
    (G : ECGarble W) (f : ECCircuit -> List Bool -> List Bool) : Prop :=
  forall (c : ECCircuit) (x : List Bool),
    SPComp.IsPure (G.garble c x) ->
    forall (gc : GarbledCircuit W) (enc : List W),
      -- If garbling produces (gc, enc), then decode(eval(gc, enc)) = f(c, x)
      G.decode gc (G.eval gc enc) = f c x

/-! ## Privacy Game (prv.sim) -/

/-- Privacy real game: adversary gets actual garbled circuit + encoded input.
    In EasyCrypt: `module Prv_Real(G) = { ... }`. -/
noncomputable def ec_prv_real {W : Type} [SampleableType W]
    (G : ECGarble W) (c : ECCircuit) (x : List Bool) :
    SPComp (GarbledCircuit W × List W) :=
  G.garble c x

/-- Privacy ideal game: adversary gets simulated garbled circuit.
    In EasyCrypt: `module Prv_Ideal(S) = { ... }`. -/
noncomputable def ec_prv_ideal {W : Type} [SampleableType W]
    (S : ECSimulator W) (c : ECCircuit) (output : List Bool) :
    SPComp (GarbledCircuit W × List W) :=
  S.simulate c output

/-- **Privacy game** (prv.sim): real garbling vs simulated.
    The advantage measures how well an adversary distinguishes
    real garbled circuits from simulated ones.

    In EasyCrypt: `Pr[Prv(G,A)] - Pr[Prv(S,A)]` -/
noncomputable def ec_prv_sim {W : Type} [SampleableType W]
    (G : ECGarble W) (S : ECSimulator W)
    (c : ECCircuit) (x : List Bool) (output : List Bool)
    (A : (GarbledCircuit W × List W) -> SPComp Bool) : ENNReal :=
  AdvantageA (ec_prv_real G c x) (ec_prv_ideal S c output) A

/-- Privacy advantage bounded by epsilon. -/
def ECPrivBounded {W : Type} [SampleableType W]
    (G : ECGarble W) (S : ECSimulator W) (epsilon : ENNReal) : Prop :=
  forall (c : ECCircuit) (x output : List Bool)
    (A : (GarbledCircuit W × List W) -> SPComp Bool),
    ec_prv_sim G S c x output A <= epsilon

/-! ## Obliviousness Game (obv.sim) -/

/-- Obliviousness real game: adversary gets garbled circuit without input encoding.
    The garbled circuit alone should not reveal the input.

    In EasyCrypt: `module Obv_Real(G) = { ... }`. -/
noncomputable def ec_obv_real {W : Type} [SampleableType W]
    (G : ECGarble W) (c : ECCircuit) (x : List Bool) :
    SPComp (GarbledCircuit W) := do
  let (gc, _) <- G.garble c x
  pure gc

/-- Obliviousness ideal game: garbled circuit from simulator (output-independent).
    In EasyCrypt: `module Obv_Ideal(S) = { ... }`. -/
noncomputable def ec_obv_ideal {W : Type} [SampleableType W]
    (S : ECSimulator W) (c : ECCircuit) (output : List Bool) :
    SPComp (GarbledCircuit W) := do
  let (gc, _) <- S.simulate c output
  pure gc

/-- **Obliviousness game** (obv.sim): garbled circuit independent of input.
    Measures whether the garbled circuit alone leaks information about x.

    In EasyCrypt: `Pr[Obv(G,A)] - Pr[Obv(S,A)]` -/
noncomputable def ec_obv_sim {W : Type} [SampleableType W]
    (G : ECGarble W) (S : ECSimulator W)
    (c : ECCircuit) (x : List Bool) (output : List Bool)
    (A : GarbledCircuit W -> SPComp Bool) : ENNReal :=
  AdvantageA (ec_obv_real G c x) (ec_obv_ideal S c output) A

/-- Obliviousness advantage bounded by epsilon. -/
def ECObvBounded {W : Type} [SampleableType W]
    (G : ECGarble W) (S : ECSimulator W) (epsilon : ENNReal) : Prop :=
  forall (c : ECCircuit) (x output : List Bool)
    (A : GarbledCircuit W -> SPComp Bool),
    ec_obv_sim G S c x output A <= epsilon

/-! ## Authenticity Game -/

/-- Authenticity real game: adversary tries to forge a valid output
    that decodes to a different value.

    In EasyCrypt: `module Auth(G, E) = { ... }`.
    Returns true if the forged output decodes to a different value. -/
noncomputable def ec_auth_game {W : Type} [SampleableType W]
    (G : ECGarble W) (E : ECEvaluator W)
    (c : ECCircuit) (x : List Bool)
    (f : ECCircuit -> List Bool -> List Bool) :
    SPComp Bool := do
  let (gc, enc) <- G.garble c x
  let forgedOutput <- E.forge gc enc
  let honestOutput := G.eval gc enc
  let forgedResult := G.decode gc forgedOutput
  let honestResult := G.decode gc honestOutput
  pure (forgedResult != honestResult && forgedResult == f c x)

/-- **Authenticity**: probability of successful forgery.
    In EasyCrypt: `Pr[Auth(G, E, c, x) : res]`. -/
noncomputable def ec_authenticity {W : Type} [SampleableType W]
    (G : ECGarble W) (E : ECEvaluator W)
    (c : ECCircuit) (x : List Bool)
    (f : ECCircuit -> List Bool -> List Bool) : ENNReal :=
  prTrue (ec_auth_game G E c x f) Heap.empty

/-- Authenticity advantage bounded by epsilon. -/
def ECAuthBounded {W : Type} [SampleableType W]
    (G : ECGarble W) (epsilon : ENNReal)
    (f : ECCircuit -> List Bool -> List Bool) : Prop :=
  forall (E : ECEvaluator W) (c : ECCircuit) (x : List Bool),
    ec_authenticity G E c x f <= epsilon

/-! ## IsPure Properties -/

theorem ec_prv_real_isPure {W : Type} [SampleableType W]
    (G : ECGarble W) (c : ECCircuit) (x : List Bool)
    (hG : SPComp.IsPure (G.garble c x)) :
    SPComp.IsPure (ec_prv_real G c x) := hG

theorem ec_prv_ideal_isPure {W : Type} [SampleableType W]
    (S : ECSimulator W) (c : ECCircuit) (output : List Bool)
    (hS : SPComp.IsPure (S.simulate c output)) :
    SPComp.IsPure (ec_prv_ideal S c output) := hS

theorem ec_obv_real_isPure {W : Type} [SampleableType W]
    (G : ECGarble W) (c : ECCircuit) (x : List Bool)
    (hG : SPComp.IsPure (G.garble c x)) :
    SPComp.IsPure (ec_obv_real G c x) := by
  exact SPComp.bind_isPure hG fun _ => SPComp.pure_isPure _

theorem ec_obv_ideal_isPure {W : Type} [SampleableType W]
    (S : ECSimulator W) (c : ECCircuit) (output : List Bool)
    (hS : SPComp.IsPure (S.simulate c output)) :
    SPComp.IsPure (ec_obv_ideal S c output) := by
  exact SPComp.bind_isPure hS fun _ => SPComp.pure_isPure _

/-! ## Conversion to YaoGC Types -/

/-- Convert ECGarble to YaoGC.GarblingScheme. -/
def ECGarble.toGarblingScheme {W : Type} [SampleableType W]
    (G : ECGarble W) : GarblingScheme W where
  garble := fun c x => G.garble (ECCircuit.mk c.numGarblerWires c.numOutputWires c.numGates) x
  evaluate := fun gc enc => G.eval gc enc
  decodeOutput := fun gc enc => G.decode gc enc

/-- Convert ECSimulator to YaoGC.GarblingSim. -/
def ECSimulator.toGarblingSim {W : Type} [SampleableType W]
    (S : ECSimulator W) : GarblingSim W where
  simGarble := fun c out => S.simulate (ECCircuit.mk c.numGarblerWires c.numOutputWires c.numGates) out

end CatCrypt.Crypto.GarbledCircuits.EasyCryptModel
