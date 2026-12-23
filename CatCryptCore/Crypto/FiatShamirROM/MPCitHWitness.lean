/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.MPCitHToy

/-!
# Witness of the EUF-CMA bound of MPC-in-the-head signatures

`Params.eufcma_le` bounds the EUF-CMA advantage of an MPC-in-the-head signature by the
one-wayness advantage of the inverter plus `statTerm qH qS`. The theorem here applies it to
`unitParams` (two parties, one repetition, digests `Fin 16`) on messages `Unit` and to the
query-free adversary `unitParamsAdversary`. With `qH = qS = 0` the remainder `statTerm 0 0` is
`(1/2)^1 + 1·(3·2)/16 = 7/8 < 1`.

## Main definitions

* none

## Main results

* `Params.eufcma_le_witness` — `Params.eufcma_le` at `unitParams` and `unitParamsAdversary`, with
  the remainder below `1`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM.MPCitH

open scoped ENNReal

/-- `Params.eufcma_le` at `unitParams`, messages `Unit` and the query-free adversary
`unitParamsAdversary`, with the remainder `statTerm 0 0 = 7/8` below `1`. -/
theorem Params.eufcma_le_witness :
    eufcmaAdvantage unitParamsAdversary ≤
        unitParams.D.owfAdvantage (unitParams.inverter Unit unitParamsAdversary) +
          unitParams.statTerm 0 0 ∧
      unitParams.statTerm 0 0 < 1 :=
  ⟨Params.eufcma_le unitParams Unit unitDecomp_sound unitDecomp_private Nat.one_pos
    Nat.one_pos unitParamsAdversary, by
    simp only [Params.statTerm, Params.epsCls, Params.gammaCls, Params.tableBound]
    simp only [zero_add, Nat.cast_one, pow_one, one_div, one_mul, mul_one,
      Nat.reduceAdd, mul_zero, add_zero, Nat.reduceMul, Nat.cast_ofNat, Fintype.card_fin,
      CharP.cast_eq_zero, zero_mul, Fintype.card_unique, inv_one]
    rw [← ENNReal.toReal_lt_toReal (by simp [ENNReal.mul_eq_top]) (by simp),
      ENNReal.toReal_add (by simp) (by simp [ENNReal.mul_eq_top]), ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_inv]
    norm_num⟩

end CatCrypt.Crypto.FiatShamirROM.MPCitH
