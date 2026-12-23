/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.GarbledCircuits.HalfGatesCCR

/-!
# Witness of the privacy of half-gates garbling at 128-bit labels

The label algebra `XorLaws` at `BitVec 128` (bitwise XOR, zero, one, least significant bit),
and `hg_prv_le_ccr` and `hg_e2e_uc_secure_ccr` there for a circuit with one AND gate and one
XOR gate. The bound of both theorems is the circular correlation robustness advantage of the
reduction `hgCcrRed`, so the remainder of the bound is `0`.

The hash `wHash` is a fixed function of a label and a tweak, so that the parameters are
concrete; both theorems hold for every hash, which enters the bound only through the
advantage term.

## Main definitions

* `wXor`, `wLsb` — XOR and the least significant bit of a 128-bit label
* `wHash` — a tweakable hash on 128-bit labels
* `andXorCirc` — the circuit `w₂ = w₀ ∧ w₁`, `w₃ = w₂ ⊕ w₁` with output `w₃`

## Main results

* `xorLaws_bitVec128` — `XorLaws wXor 0 1 wLsb` at `BitVec 128`
* `hg_prv_le_ccr_witness` — `hg_prv_le_ccr` at `BitVec 128` and `andXorCirc`, with `0 < 1`
* `hg_e2e_uc_secure_ccr_witness` — `hg_e2e_uc_secure_ccr` at the same parameters, with
  `0 < 1`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.GarbledCircuits.HalfGatesCCR

open CatCrypt.Core CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.UCDSL CatCrypt.Crypto.MPC.YaoGC
open CatCrypt.Crypto.GarbledCircuits.Bridge
open CatCrypt.Crypto.GarbledCircuits.EasyCryptModel
open CatCrypt.Crypto.GarbledCircuits.HalfGates
open CatCrypt.Crypto.GarbledCircuits.HalfGatesScheme
open scoped ENNReal

/-- Bitwise XOR of 128-bit labels. -/
def wXor (x y : BitVec 128) : BitVec 128 := x ^^^ y

/-- The least significant bit of a 128-bit label. -/
def wLsb (x : BitVec 128) : Bool := x.getLsbD 0

/-- A tweakable hash on 128-bit labels: the label rotated by one bit, XOR the tweak. -/
def wHash (x : BitVec 128) (k : Nat) : BitVec 128 := x.rotateLeft 1 ^^^ BitVec.ofNat 128 k

/-- The laws of the label operations at `BitVec 128`. -/
theorem xorLaws_bitVec128 : XorLaws wXor 0 1 wLsb := by
  constructor <;> intros <;> simp only [wXor, wLsb] <;> grind

/-- The circuit over four wires with gates `w₂ = w₀ ∧ w₁` and `w₃ = w₂ ⊕ w₁`, and output
wire `w₃`. -/
def andXorCirc : Circ 4 2 1 where
  gates := ![⟨true, 0, 1, 2⟩, ⟨false, 2, 1, 3⟩]
  outs := ![3]

/-- **`hg_prv_le_ccr` at `BitVec 128`, `wHash` and `andXorCirc`.** For every circuit
description `c`, input `x` and distinguisher `A`, the privacy advantage is at most the CCR
advantage of `hgCcrRed`; the remainder of the bound is `0`. -/
theorem hg_prv_le_ccr_witness :
    (∀ (c : ECCircuit) (x : List Bool)
        (A : GarbledCircuit (BitVec 128) × List (BitVec 128) → SPComp Bool),
      ec_prv_sim (hgGarble wXor 0 1 wLsb wHash andXorCirc)
          (hgSim wXor 0 1 wLsb wHash andXorCirc) c x
          (List.ofFn fun i => plainRun andXorCirc (inputBits x) (andXorCirc.outs i)) A ≤
        ccrAdvantage wXor 0 1 wLsb wHash (hgCcrRed wXor 0 1 wLsb wHash andXorCirc x A)) ∧
      (0 : ℝ≥0∞) < 1 :=
  ⟨fun c x A => hg_prv_le_ccr xorLaws_bitVec128 wHash andXorCirc c x A, zero_lt_one⟩

/-- The fixed input `w₀ = 1`, `w₁ = 0` of `andXorCirc`. -/
def andXorInput (_c : ECCircuit) : List Bool := [true, false]

/-- **`hg_e2e_uc_secure_ccr` at `BitVec 128`, `wHash`, `andXorCirc` and the input
`andXorInput`**, with `computeF` the plain output of `andXorCirc` and the unit type of
environment views. The bound for adversary `A` and environment `Z` is the CCR advantage of
`hgCcrRed`; the remainder of the bound is `0`. -/
theorem hg_e2e_uc_secure_ccr_witness :
    UCConcrete.UCEmulatesCSim (ecGCSpec (BitVec 128) Unit)
        (UCProtocol.ofGame (ec_gc_real (hgGarble wXor 0 1 wLsb wHash andXorCirc) andXorInput))
        (UCProtocol.ofGame (ec_gc_ideal (hgSim wXor 0 1 wLsb wHash andXorCirc)
          (fun c => List.ofFn fun i =>
            plainRun andXorCirc (inputBits (andXorInput c)) (andXorCirc.outs i)))) id
        (fun A Z => ccrAdvantage wXor 0 1 wLsb wHash
          (hgCcrRed wXor 0 1 wLsb wHash andXorCirc (andXorInput Z.input)
            (UCConcrete.envReduction A Z))) ∧
      (0 : ℝ≥0∞) < 1 :=
  ⟨hg_e2e_uc_secure_ccr xorLaws_bitVec128 wHash andXorCirc andXorInput _ Unit (fun _ => rfl),
    zero_lt_one⟩

end CatCrypt.Crypto.GarbledCircuits.HalfGatesCCR
