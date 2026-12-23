/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KEM.FOTransform
public import CatCryptCore.Crypto.KEM.FOToyPKE

/-!
# Witness of the IND-CCA bound of the Fujisaki–Okamoto transform

`foNotBot_indcca` at the identity scheme `toyPKE` on `Bool`, the key type `Bool` and the
query-free adversary `constAdv true` (`qRO = qD = 0`). The correctness terms of `toyPKE`
are `0` and `qRO = 0`, so the remainder of the bound is `0`.

## Main definitions

* `toyFOAdv` — the query-free adversary against `foNotBot toyPKE`

## Main results

* `foNotBot_indcca_witness` — the bound of `foNotBot_indcca` at `toyPKE`, with its
  remainder below `1`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KEM.FOTransform

open CatCrypt.Crypto CatCrypt.Crypto.PKE.Games CatCrypt.Crypto.KEM.Games
open CatCrypt.Crypto.PKE.FOTransformT (tReductionC tReductionD)
open CatCrypt.Crypto.KEM.FOToyPKE
open scoped ENNReal

/-- The query-free adversary against `foNotBot toyPKE` with `K = Bool`, returning `true`. -/
def toyFOAdv : ROM2INDCCAAdversary Unit Bool Bool Bool Unit (Bool × Bool) Bool 0 0 :=
  constAdv true

/-- **`foNotBot_indcca` at `toyPKE`, `K = Bool` and `toyFOAdv`.** The remainder
`1·corrWorst + corrErr + 0/|M| + corrErr` is `0`. -/
theorem foNotBot_indcca_witness :
    rom2INDCCAAdvantage (foNotBot toyPKE) toyFOAdv ≤
      owcpaAdvantage toyPKE (tReductionC toyPKE (uRedROM toyFOAdv)) +
        ((0 + 1 : ℕ) : ℝ≥0∞) * toyPKE.corrWorst + toyPKE.corrErr +
        ((0 + 1 : ℕ) : ℝ≥0∞) *
          owcpaAdvantage toyPKE (tReductionD toyPKE (uRedROM toyFOAdv) 0) +
        ((0 : ℕ) : ℝ≥0∞) / Fintype.card Bool + toyPKE.corrErr ∧
      ((0 + 1 : ℕ) : ℝ≥0∞) * toyPKE.corrWorst + toyPKE.corrErr +
        ((0 : ℕ) : ℝ≥0∞) / Fintype.card Bool + toyPKE.corrErr < 1 :=
  ⟨foNotBot_indcca toyPKE toyFOAdv, by simp [toyPKE_corrWorst, toyPKE_corrErr]⟩

end CatCrypt.Crypto.KEM.FOTransform
