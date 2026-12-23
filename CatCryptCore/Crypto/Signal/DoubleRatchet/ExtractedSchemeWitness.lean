/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Signal.DoubleRatchet.ExtractedScheme
public import CatCryptCore.Crypto.Signal.DoubleRatchet.SurfaceDeps

/-!
# Witness of the corruption bound of the extracted double ratchet

`drExtracted_corruptAdvantage_le` at the double-ratchet primitives `DrSpec` over the subgroup
`G25519 B9` of Curve25519, with the hom record `drHomOf X25519HomOf.spec_B9` of the RFC 7748
specification, the delays `ΔFS = ΔPCS = 2`, and an adversary that draws the challenge epoch `0`,
asks no query and returns `true`. Every term of the bound is the advantage of a reduction, so its
remainder is `0`.

## Main results

* `drExtracted_corruptAdvantage_le_witness` — the bound at this instance, with `0 < 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Signal.DoubleRatchet.ExtractedScheme

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Messaging
open CatCrypt.Crypto.Assumptions CatCrypt.Crypto.ECC
open CatCrypt.Crypto.Signal.DoubleRatchet.SurfaceDeps
open CatCrypt.Crypto.Libcrux.Bridge_X25519Group CatCrypt.Hax.ReprBridge
open CatCrypt.Crypto.KeyAgreement.X25519
open scoped ENNReal

/-- The adversary of the witness: the challenge epoch `0`, no query, the output `true`. -/
noncomputable def drWitnessAdv :
    SMSchemeAdv (Array Int) (Vector UInt8 32) (Array Int) DrLeak where
  tStar := PMF.pure 0
  play _ _ := OracleAdv.ret true

/-- **`drExtracted_corruptAdvantage_le` at `DrSpec`, `drHomOf X25519HomOf.spec_B9`,
`ΔFS = ΔPCS = 2`, the adversary `drWitnessAdv` and the query bound `0`.** -/
theorem drExtracted_corruptAdvantage_le_witness :
    type_of% (drExtracted_corruptAdvantage_le DrSpec (adOf := id)
      (drHomOf X25519HomOf.spec_B9 vecToArrayInt (drEncH (vecToArrayInt ∘ encU)))
      (ΔFS := 2) (ΔPCS := 2) le_rfl le_rfl drWitnessAdv 0 (fun _ _ => trivial)) ∧
      (0 : ℝ≥0∞) < 1 :=
  ⟨drExtracted_corruptAdvantage_le DrSpec (adOf := id)
    (drHomOf X25519HomOf.spec_B9 vecToArrayInt (drEncH (vecToArrayInt ∘ encU)))
    (ΔFS := 2) (ΔPCS := 2) le_rfl le_rfl drWitnessAdv 0 (fun _ _ => trivial), zero_lt_one⟩

end CatCrypt.Crypto.Signal.DoubleRatchet.ExtractedScheme
