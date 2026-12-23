/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KEM.FIPS203Security
public import CatCryptCore.Crypto.KEM.FOToyPKE

/-!
# Witness of the IND-CCA bound of the ML-KEM transform

`fips203_indcca` at the identity scheme `toyPKE` on `Bool`, the public-key hash
`fun _ => ()`, the key and rejection-seed types `Bool`, and the query-free adversary
`constAdv true` (`qRO = qD = 0`). The correctness terms of `toyPKE` are `0` and `qRO = 0`,
so the remainder of the bound is `0`.

## Main definitions

* `toyFIPS203Adv` — the query-free adversary against `fips203 toyPKE (fun _ => ())`

## Main results

* `fips203_indcca_witness` — the bound of `fips203_indcca` at `toyPKE`, with its
  remainder below `1`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KEM.FIPS203

open CatCrypt.Crypto CatCrypt.Crypto.PKE.Games CatCrypt.Crypto.KEM.Games
open CatCrypt.Crypto.KEM.FOToyPKE
open scoped ENNReal

/-- The query-free adversary against `fips203 toyPKE (fun _ => ())` with `K = Z = Bool`,
returning `true`. -/
def toyFIPS203Adv :
    ROM2INDCCAAdversary Unit Bool Bool (Bool × Unit) (Bool × Unit) (Bool × Bool) Bool 0 0 :=
  constAdv true

/-- **`fips203_indcca` at `toyPKE`, `hpk = fun _ => ()`, `K = Z = Bool` and
`toyFIPS203Adv`.** The remainder `1·corrWorst + corrErr + 0/|Z| + corrErr` is `0`. -/
theorem fips203_indcca_witness :
    rom2INDCCAAdvantage (fips203 (Z := Bool) toyPKE fun _ => ()) toyFIPS203Adv ≤
      owcpaAdvantage toyPKE (PKE.FOTransformT.tReductionC toyPKE
          (redROM toyPKE (fun _ => ()) toyFIPS203Adv)) +
        ((0 + 0 + 1 : ℕ) : ℝ≥0∞) * toyPKE.corrWorst + toyPKE.corrErr +
        ((0 + 0 + 1 : ℕ) : ℝ≥0∞) *
          owcpaAdvantage toyPKE (PKE.FOTransformT.tReductionD toyPKE
            (redROM toyPKE (fun _ => ()) toyFIPS203Adv) (0 + 0)) +
        ((0 : ℕ) : ℝ≥0∞) / Fintype.card Bool + toyPKE.corrErr ∧
      ((0 + 0 + 1 : ℕ) : ℝ≥0∞) * toyPKE.corrWorst + toyPKE.corrErr +
        ((0 : ℕ) : ℝ≥0∞) / Fintype.card Bool + toyPKE.corrErr < 1 :=
  ⟨fips203_indcca toyPKE (fun _ => ()) toyFIPS203Adv, by
    simp [toyPKE_corrWorst, toyPKE_corrErr]⟩

end CatCrypt.Crypto.KEM.FIPS203
