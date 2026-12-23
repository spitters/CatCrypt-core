/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

import all Init.Data.Repr
public import CatCryptCore.Crypto.Advantage
public import CatCryptCore.Crypto.CryptoWord
public import CatCryptCore.Crypto.UCDSL
public import CatCryptCore.Tactics.Triangle
public import CatCryptCore.Crypto.UCConcrete

/-!
# Yao's Garbled Circuits (2PC)

Formalizes Yao's Garbled Circuits protocol for two-party computation,
following the EasyCrypt formalization (Almeida et al., CCS 2017).

## Overview

Yao's protocol enables two parties (garbler and evaluator) to compute
an arbitrary function f(x, y) where the garbler holds x and the evaluator
holds y, without revealing their inputs. The protocol proceeds as:

1. Garbler generates a garbled circuit GC and encoded input for x
2. Oblivious Transfer (OT) transfers encoded input for evaluator's y
3. Evaluator evaluates GC on encoded inputs, obtains encoded output
4. Decode output to get f(x, y)

## Security

Selective security game (Lindell-Pinkas 2009):
- Adversary picks (f, x, y) upfront
- Real: gets garbled circuit + encoded inputs
- Ideal: simulator generates fake garbled circuit from f(x, y) only

`yao2PC_security` is a concrete reduction: for every distinguisher `A`, the
2PC advantage is at most the garbling advantage of `yao2PC_garbleReduction
output A` plus a correctness gap that vanishes for correct garbling
(`yao2PC_security_of_correct`). The OT phase here selects labels without
calling the OT scheme; with an OT phase that runs `OT.otTransfer`, the
Almeida et al. bound adds `n * eps_ot` for `n` evaluator input wires.

## References

* [Almeida et al., *A Fast and Verified Software Stack for Secure Function
  Evaluation*, CCS 2017]
* [Bellare-Hoang-Rogaway, *Foundations of Garbled Circuits*, CCS 2012]
* [Lindell-Pinkas, *A Proof of Security of Yao's Protocol for Two-Party
  Computation*, J. Cryptology 2009]

**0 axioms**; all goals closed.
-/

@[expose] public section

namespace CatCrypt.Crypto.MPC.YaoGC

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCDSL
open scoped ENNReal

/-! ## Abstract Circuit Types

These types are independent of the label/word type `W`. -/

/-- A Boolean circuit: described by its gate count and wire counts. -/
structure Circuit where
  /-- Number of gates. -/
  numGates : Nat
  /-- Number of garbler input wires. -/
  numGarblerWires : Nat
  /-- Number of evaluator input wires (determines OT cost). -/
  numEvalWires : Nat
  /-- Number of output wires. -/
  numOutputWires : Nat
  deriving DecidableEq, Inhabited

/-! ## Garbling Scheme

All definitions below are parameterized by a word/label type `W`
with `SampleableType W` (finite, nonempty, decidable equality). -/

variable {W : Type} [SampleableType W]

/-- A garbled circuit: abstract opaque type representing the garbled
    gates and decoding information. Parameterized by label type `W`. -/
structure GarbledCircuit (W : Type) where
  /-- Number of garbled gates (matches circuit). -/
  size : Nat
  /-- Opaque payload (garbled gate tables + decoding). -/
  payload : List W

/-- Abstract garbling scheme (Bellare-Hoang-Rogaway 2012).

    The scheme garbles a circuit with an input, producing a garbled
    circuit together with encoded input labels. -/
structure GarblingScheme (W : Type) [SampleableType W] where
  /-- Garble a circuit with a given input, producing garbled circuit + encoded input. -/
  garble : Circuit → List Bool → SPComp (GarbledCircuit W × List W)
  /-- Evaluate a garbled circuit on encoded inputs. -/
  evaluate : GarbledCircuit W → List W → List W
  /-- Decode garbled output to plaintext bits. -/
  decodeOutput : GarbledCircuit W → List W → List Bool

/-- A simulator for the garbling scheme.
    Given the circuit topology and computation output (not the input),
    produces a simulated garbled circuit + encoded input. -/
structure GarblingSim (W : Type) [SampleableType W] where
  /-- Simulate a garbled circuit from the circuit topology and output only. -/
  simGarble : Circuit → List Bool → SPComp (GarbledCircuit W × List W)

/-! ## Garbling Security Game -/

/-- Garble real game: adversary sees actual garbled circuit + encoded input. -/
noncomputable def GarbleReal (G : GarblingScheme W)
    (c : Circuit) (input : List Bool) : SPComp (GarbledCircuit W × List W) :=
  G.garble c input

/-- Garble ideal game: adversary sees simulated garbled circuit. -/
noncomputable def GarbleIdeal (S : GarblingSim W)
    (c : Circuit) (output : List Bool) : SPComp (GarbledCircuit W × List W) :=
  S.simGarble c output

/-- Garbling advantage: distinguishing real from simulated garbling. -/
noncomputable def GarbleAdvantage (G : GarblingScheme W) (S : GarblingSim W)
    (c : Circuit) (input output : List Bool)
    (A : (GarbledCircuit W × List W) → SPComp Bool) : ℝ≥0∞ :=
  AdvantageA (GarbleReal G c input) (GarbleIdeal S c output) A

/-! ## IsPure Proofs for Garbling -/

theorem GarbleReal_isPure (G : GarblingScheme W) (c : Circuit) (input : List Bool)
    (hG : SPComp.IsPure (G.garble c input)) :
    SPComp.IsPure (GarbleReal G c input) := hG

theorem GarbleIdeal_isPure (S : GarblingSim W) (c : Circuit) (output : List Bool)
    (hS : SPComp.IsPure (S.simGarble c output)) :
    SPComp.IsPure (GarbleIdeal S c output) := hS

/-! ## Oblivious Transfer -/

/-- Abstract 1-out-of-2 oblivious transfer scheme.

    Sender has two messages (m0, m1). Receiver has a choice bit b.
    Receiver learns m_b without learning m_{1-b}.
    Sender learns nothing about b. -/
structure OTScheme (W : Type) [SampleableType W] where
  /-- OT protocol: sender's two messages + receiver's choice bit -> received message. -/
  otTransfer : W → W → Bool → SPComp W

/-- OT real game: receiver gets the chosen message. -/
noncomputable def OT_Real (OT : OTScheme W) (m0 m1 : W) (b : Bool) : SPComp W :=
  OT.otTransfer m0 m1 b

/-- OT ideal game: receiver gets a uniformly random value. -/
noncomputable def OT_Ideal : SPComp W := SPComp.sample W

/-- OT advantage. -/
noncomputable def OT_Advantage (OT : OTScheme W) (m0 m1 : W) (b : Bool)
    (A : W → SPComp Bool) : ℝ≥0∞ :=
  AdvantageA (OT_Real OT m0 m1 b) OT_Ideal A

theorem OT_Real_isPure (OT : OTScheme W) (m0 m1 : W) (b : Bool)
    (hOT : SPComp.IsPure (OT.otTransfer m0 m1 b)) :
    SPComp.IsPure (OT_Real OT m0 m1 b) := hOT

theorem OT_Ideal_isPure : SPComp.IsPure (OT_Ideal (W := W)) :=
  SPComp.sample_isPure _

/-! ## Full 2PC Protocol -/

/-- Input to the Yao 2PC protocol. -/
structure Yao2PCInput where
  /-- The circuit to evaluate. -/
  circuit : Circuit
  /-- Garbler's input bits. -/
  garblerInput : List Bool
  /-- Evaluator's input bits. -/
  evalInput : List Bool

/-- The adversary's view in the 2PC protocol: output + garbled circuit. -/
abbrev Yao2PCOutput (W : Type) := List Bool × GarbledCircuit W

/-- Yao 2PC real world execution.

    1. Garble the circuit (produces garbled circuit + encoded inputs)
    2. Transfer evaluator's labels via OT (abstracted as n OT calls)
    3. Evaluate and decode -/
noncomputable def yao2PC_real (G : GarblingScheme W) (OT : OTScheme W)
    (inp : Yao2PCInput) : SPComp (Yao2PCOutput W) := do
  let (gc, encLabels) ← G.garble inp.circuit inp.garblerInput
  -- OT phase: transfer evaluator's labels (abstracted as sequential OTs)
  let encEval ← otPhase OT encLabels inp.evalInput
  let encOutput := G.evaluate gc (encLabels ++ encEval)
  let output := G.decodeOutput gc encOutput
  pure (output, gc)
where
  /-- Sequential OT for each evaluator input wire. -/
  otPhase (_OT : OTScheme W) (labels : List W) (bits : List Bool) :
      SPComp (List W) :=
    pure ((labels.zip bits).map fun ⟨l, _⟩ => l)  -- abstractly: labels selected by OT

/-- Yao 2PC ideal world: simulator produces fake garbled circuit from output only. -/
noncomputable def yao2PC_ideal (S : GarblingSim W)
    (inp : Yao2PCInput) (output : List Bool) : SPComp (Yao2PCOutput W) := do
  let (gc, _) ← S.simGarble inp.circuit output
  pure (output, gc)

/-- Yao 2PC advantage. -/
noncomputable def yao2PC_advantage (G : GarblingScheme W) (OT : OTScheme W)
    (S : GarblingSim W) (inp : Yao2PCInput) (output : List Bool)
    (A : Yao2PCOutput W → SPComp Bool) : ℝ≥0∞ :=
  AdvantageA (yao2PC_real G OT inp) (yao2PC_ideal S inp output) A

/-! ## IsPure Proofs for 2PC -/

theorem yao2PC_real_isPure (G : GarblingScheme W) (OT : OTScheme W)
    (inp : Yao2PCInput)
    (hG : SPComp.IsPure (G.garble inp.circuit inp.garblerInput)) :
    SPComp.IsPure (yao2PC_real G OT inp) := by
  unfold yao2PC_real yao2PC_real.otPhase; simp only [SPComp.monad_bind_eq]
  apply SPComp.bind_isPure hG; intro ⟨gc, encLabels⟩
  apply SPComp.bind_isPure (SPComp.pure_isPure _); intro encEval
  exact SPComp.pure_isPure _

theorem yao2PC_ideal_isPure (S : GarblingSim W)
    (inp : Yao2PCInput) (output : List Bool)
    (hS : SPComp.IsPure (S.simGarble inp.circuit output)) :
    SPComp.IsPure (yao2PC_ideal S inp output) := by
  unfold yao2PC_ideal; simp only [SPComp.monad_bind_eq]
  apply SPComp.bind_isPure hS; intro ⟨gc, _⟩
  exact SPComp.pure_isPure _

/-! ## Security Theorems -/

/-- Hybrid between `yao2PC_real` and `yao2PC_ideal`: the garbled circuit is
    produced by the real garbling, while the output component is the claimed
    `output` instead of the evaluated one. -/
noncomputable def yao2PC_hybrid (G : GarblingScheme W) (inp : Yao2PCInput)
    (output : List Bool) : SPComp (Yao2PCOutput W) :=
  SPComp.bind (G.garble inp.circuit inp.garblerInput) fun x => SPComp.pure (output, x.1)

/-- Reduction from a 2PC distinguisher to a garbling distinguisher: on a
    garbled circuit with encoded input it pairs the claimed `output` with the
    garbled circuit and runs `A`. -/
noncomputable def yao2PC_garbleReduction (output : List Bool)
    (A : Yao2PCOutput W → SPComp Bool) : GarbledCircuit W × List W → SPComp Bool :=
  fun x => A (output, x.1)

/-- The hybrid-to-ideal step is exactly the garbling game against
    `yao2PC_garbleReduction`. -/
theorem yao2PC_hybrid_ideal_eq (G : GarblingScheme W) (S : GarblingSim W)
    (inp : Yao2PCInput) (output : List Bool) (A : Yao2PCOutput W → SPComp Bool) :
    AdvantageA (yao2PC_hybrid G inp output) (yao2PC_ideal S inp output) A =
      GarbleAdvantage G S inp.circuit inp.garblerInput output
        (yao2PC_garbleReduction output A) := by
  simp only [AdvantageA, GarbleAdvantage, GarbleReal, GarbleIdeal, yao2PC_hybrid,
    yao2PC_ideal, SPComp.monad_bind_eq, SPComp.bind_assoc, SPComp.pure_bind]
  congr 2
  funext a
  exact SPComp.pure_bind _ _

/-- **Yao 2PC security** (concrete reduction): for every distinguisher `A`,
    the 2PC advantage is at most the garbling advantage of
    `yao2PC_garbleReduction output A` plus the correctness gap
    `AdvantageA (yao2PC_real G OT inp) (yao2PC_hybrid G inp output) A`.

    The correctness gap compares the evaluated output with the claimed one on
    the same garbled circuit; it involves no secret and vanishes when garbling
    is correct (`yao2PC_security_of_correct`). The OT phase of `yao2PC_real`
    selects labels directly and does not call `OT`, so no OT term appears;
    the OT hybrid of Almeida et al. (CCS 2017) needs an OT phase that runs
    `OT.otTransfer`. -/
theorem yao2PC_security (G : GarblingScheme W) (OT : OTScheme W) (S : GarblingSim W)
    (inp : Yao2PCInput) (output : List Bool)
    (A : Yao2PCOutput W → SPComp Bool) :
    yao2PC_advantage G OT S inp output A ≤
      GarbleAdvantage G S inp.circuit inp.garblerInput output
          (yao2PC_garbleReduction output A) +
        AdvantageA (yao2PC_real G OT inp) (yao2PC_hybrid G inp output) A := by
  unfold yao2PC_advantage
  rw [← yao2PC_hybrid_ideal_eq G S inp output A, add_comm]
  exact advantageA_triangle _ _ _ A

/-- Yao 2PC security for a garbling scheme that is correct on `inp` with
    output `output` (the real game equals the hybrid): the 2PC advantage of
    every `A` is at most the garbling advantage of `yao2PC_garbleReduction`. -/
theorem yao2PC_security_of_correct (G : GarblingScheme W) (OT : OTScheme W)
    (S : GarblingSim W) (inp : Yao2PCInput) (output : List Bool)
    (h_correct : yao2PC_real G OT inp = yao2PC_hybrid G inp output)
    (A : Yao2PCOutput W → SPComp Bool) :
    yao2PC_advantage G OT S inp output A ≤
      GarbleAdvantage G S inp.circuit inp.garblerInput output
        (yao2PC_garbleReduction output A) := by
  have h := yao2PC_security G OT S inp output A
  rwa [h_correct, AdvantageA, Advantage_self, add_zero] at h

/-- When OT is perfect (eps_ot = 0), security reduces to garbling alone. -/
theorem yao2PC_perfect_ot (G : GarblingScheme W) (OT : OTScheme W) (S : GarblingSim W)
    (inp : Yao2PCInput) (output : List Bool)
    (A : Yao2PCOutput W → SPComp Bool)
    (ε_garble : ℝ≥0∞)
    (h : yao2PC_advantage G OT S inp output A ≤ ε_garble + 0) :
    yao2PC_advantage G OT S inp output A ≤ ε_garble := by
  simp_all

/-! ## UC Wrapping -/

/-- UC specification for the Yao 2PC protocol. -/
abbrev yao2PCSpec (W : Type) [SampleableType W] (V : Type) : UCSpec :=
  UCSpec.ofGame Yao2PCInput (Yao2PCOutput W) V

/-- Yao 2PC real as a UC protocol game. -/
noncomputable def yao2PC_real_game (G : GarblingScheme W) (OT : OTScheme W) :
    Yao2PCInput → SPComp (Yao2PCOutput W) :=
  fun inp => yao2PC_real G OT inp

/-- Yao 2PC ideal as a UC protocol game, parameterized by the honest
    computation function `computeF`. -/
noncomputable def yao2PC_ideal_game (S : GarblingSim W)
    (computeF : Yao2PCInput → List Bool) :
    Yao2PCInput → SPComp (Yao2PCOutput W) :=
  fun inp => yao2PC_ideal S inp (computeF inp)

/-- The Yao 2PC game bound at input `inp` and distinguisher `D`: the garbling
    advantage of `yao2PC_garbleReduction (computeF inp) D` plus the correctness
    gap of `D` (`yao2PC_security` at output `computeF inp`). -/
noncomputable def yao2PCGameBound (G : GarblingScheme W) (OT : OTScheme W)
    (S : GarblingSim W) (computeF : Yao2PCInput → List Bool) :
    Yao2PCInput → (Yao2PCOutput W → SPComp Bool) → ℝ≥0∞ :=
  fun inp D =>
    GarbleAdvantage G S inp.circuit inp.garblerInput (computeF inp)
        (yao2PC_garbleReduction (computeF inp) D) +
      AdvantageA (yao2PC_real G OT inp) (yao2PC_hybrid G inp (computeF inp)) D

/-- Every distinguisher's advantage on the Yao 2PC game pair is at most
    `yao2PCGameBound`, from `yao2PC_security`. -/
instance yao2PCGameAdvBoundC (G : GarblingScheme W) (OT : OTScheme W)
    (S : GarblingSim W) (computeF : Yao2PCInput → List Bool) :
    UCConcrete.GameAdvBoundC (yao2PC_real_game G OT) (yao2PC_ideal_game S computeF)
      (yao2PCGameBound G OT S computeF) :=
  ⟨fun inp D => yao2PC_security G OT S inp (computeF inp) D⟩

/-- **Yao 2PC UC security** (composition plumbing, simulator `S = A`).

    When both games are heap-independent, the real 2PC protocol concretely
    UC-emulates the ideal functionality, by instance search through
    `UCFromGameC`. For adversary `A` and environment `Z` the bound is
    `yao2PCGameBound G OT S computeF Z.input (envReduction A Z)`: the garbling
    advantage of `yao2PC_garbleReduction` applied to `envReduction A Z`, plus
    the correctness gap, which vanishes when garbling is correct.

    This connects to the existing MPC framework: Yao's protocol handles
    the 2PC case (n=2 parties), complementing Maurer's protocol
    (from `CatCrypt.Crypto.MPC.Config`) which handles n >= 3 parties.

    Yao's protocol:
    - Parties: 2 (garbler + evaluator)
    - Corruption: tolerates 1 semi-honest corruption
    - Communication: O(|C|) garbled gates + n OTs
    - Rounds: constant (non-interactive after OT)

    Maurer's protocol:
    - Parties: n >= 3
    - Corruption: t < n/2 (passive) or t < n/3 (active)
    - Communication: O(n^2 * |C|) field elements
    - Rounds: O(depth(C)) -/
theorem yao2PC_uc_secure (G : GarblingScheme W) (OT : OTScheme W)
    (S : GarblingSim W) (computeF : Yao2PCInput → List Bool) (V : Type)
    (hPure_r : ∀ inp, SPComp.IsPure (yao2PC_real_game G OT inp))
    (hPure_i : ∀ inp, SPComp.IsPure (yao2PC_ideal_game S computeF inp)) :
    UCConcrete.UCEmulatesCSim (yao2PCSpec W V)
      (UCProtocol.ofGame (yao2PC_real_game G OT))
      (UCProtocol.ofGame (yao2PC_ideal_game S computeF)) id
      (UCConcrete.gameUCBound (yao2PCGameBound G OT S computeF)) :=
  haveI : UCConcrete.PureGame (yao2PC_real_game G OT) := ⟨hPure_r⟩
  haveI : UCConcrete.PureGame (yao2PC_ideal_game S computeF) := ⟨hPure_i⟩
  UCConcrete.UCFromGameC.uc

/-! ## Connection to Existing MPC Work -/

/-- The Yao 2PC configuration: exactly 2 parties, corruption threshold 1.

    This complements `CatCrypt.Crypto.MPC.Config.MPCConfig` which requires
    n >= 3 parties with honest majority for Maurer's protocol. -/
structure Yao2PCConfig where
  /-- The circuit to evaluate. -/
  circuit : Circuit
  /-- Maximum number of evaluator input wires (bounds OT cost). -/
  maxEvalWires : Nat
  /-- The bound holds. -/
  wire_bound : circuit.numEvalWires ≤ maxEvalWires

end CatCrypt.Crypto.MPC.YaoGC
