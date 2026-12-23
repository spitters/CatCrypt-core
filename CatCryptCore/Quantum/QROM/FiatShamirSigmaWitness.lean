/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.FiatShamirSigma

/-!
# Witness of Fiat–Shamir for Σ-protocols in the quantum random-oracle model

`fiatShamir_sigma_qrom` bounds the cube of the Fiat–Shamir success probability of a prover
family, divided by `(2q + 1)²`, by the success probability of the extractor plus `1/n`. The
theorem here applies it to the encoding `unitSigmaQEnc` of the Σ-protocol for the relation
that holds everywhere on `Unit`, with one commitment, `n = 2` challenges and one response,
to the statement family on the index `Unit`, and to the query-free prover `unitQAdv`. The
remainder `1/n = 1/2` is below `1`.

## Main definitions

* `unitSigmaQEnc` — the encoding of the Σ-protocol on `Unit` that accepts every transcript
* `unitQAdvInit` — the basis state `0` of the register `Fin (1 * 2 * 1)`
* `unitQAdv` — the `0`-query prover with identity unitary and final projector `0`

## Main results

* `fiatShamir_sigma_qrom_witness` — `fiatShamir_sigma_qrom` at these, with the remainder
  `1/2` below `1`
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal
open Matrix

noncomputable section

namespace CatCrypt.Quantum.QROM

/-- The encoding of the Σ-protocol for the relation that holds everywhere on `Unit`, with
one commitment, two challenges and one response: every transcript is accepted and the
extractor returns `()`. -/
def unitSigmaQEnc : SigmaQEnc Unit Unit (fun _ _ => True) Unit 1 2 1 where
  resp _ := ()
  verify _ _ _ _ := true
  extract _ _ _ _ _ _ := ()
  unique_resp _ _ _ _ _ _ _ := rfl
  special_sound _ _ _ _ _ _ _ _ _ := trivial

/-- The basis state `0` of the register `Fin (1 * 2 * 1)`. -/
def unitQAdvInit : DensityMatrix (1 * 2 * 1) where
  val := vecMulVec (Pi.single 0 1) (star (Pi.single 0 1))
  psd := by
    simpa using posSemidef_vecMulVec_star_self (star (Pi.single (0 : Fin (1 * 2 * 1)) (1 : ℂ)))
  tr_one := by
    rw [trace_vecMulVec]
    simp

/-- The `0`-query prover on the register `Fin (1 * 2 * 1)`: the identity unitary, the
initial state `unitQAdvInit` and the final projector `0`. -/
def unitQAdv : QAdv 1 2 1 0 where
  U _ := 1
  init := unitQAdvInit
  final := 0
  final_conjTranspose := conjTranspose_zero
  final_mul_self := zero_mul 0

/-- `fiatShamir_sigma_qrom` at `unitSigmaQEnc`, the statement family on the index `Unit`
and the query-free prover `unitQAdv`, with the remainder `1/n = 1/2` below `1`. -/
theorem fiatShamir_sigma_qrom_witness :
    (fsAdvantage unitSigmaQEnc (fun _ : Unit => ()) (fun _ => unitQAdv) /
        ((2 * 0 + 1 : ℕ) : ℝ≥0∞) ^ 2) ^ 3 ≤
      relAdvantage (fun _ _ => True) (fun _ : Unit => ())
          (sigmaExtractor unitSigmaQEnc fun _ => unitQAdv) + ((2 : ℕ) : ℝ≥0∞)⁻¹ ∧
      ((2 : ℕ) : ℝ≥0∞)⁻¹ < 1 :=
  ⟨fiatShamir_sigma_qrom unitSigmaQEnc (fun _ => ()) (fun _ => unitQAdv), by
    simp⟩

end CatCrypt.Quantum.QROM

end
