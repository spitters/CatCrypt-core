/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Advantage
public import CatCryptCore.Crypto.CryptoWord

/-!
# IND-CPA Security Game (Shared Library)

Parametric IND-CPA game definitions reusable by any encryption scheme.

## Main definitions

* `EncScheme` -- abstract encryption scheme (keygen, encrypt)
* `INDCPA_real` / `INDCPA_ideal` -- real/ideal IND-CPA games
* `INDCPA_Advantage` -- distinguishing advantage

## References

* Bellare & Rogaway, *Introduction to Modern Cryptography*
* Katz & Lindell, *Introduction to Modern Cryptography*, Chapter 3
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Games.INDCPA

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open scoped ENNReal

/-! ## Encryption Scheme -/

/-- Abstract encryption scheme for IND-CPA games. -/
structure EncScheme where
  PT : Type
  CT : Type
  SK : Type
  [finCT : Fintype CT]
  [neCT : Nonempty CT]
  [decCT : DecidableEq CT]
  [sampleSK : SampleableType SK]
  [sampleCT : SampleableType CT]
  keygen : SPComp SK
  encrypt : SK → PT → SPComp CT

attribute [instance] EncScheme.finCT EncScheme.neCT EncScheme.decCT
  EncScheme.sampleSK EncScheme.sampleCT

/-! ## IND-CPA Games -/

/-- Real IND-CPA game: sample key, encrypt the given message. -/
noncomputable def INDCPA_real (E : EncScheme) (m : E.PT) : SPComp E.CT := do
  let k ← E.keygen
  E.encrypt k m

/-- Ideal IND-CPA game: sample a uniformly random ciphertext. -/
noncomputable def INDCPA_ideal (E : EncScheme) : SPComp E.CT :=
  SPComp.sample E.CT

/-- Left-right advantage: distinguishing the encryptions of `m0` and `m1`.

    The key is sampled inside the game and the adversary sees one ciphertext
    with no encryption oracle, so this is a one-time notion. -/
noncomputable def INDCPA_Advantage (E : EncScheme) (m0 m1 : E.PT)
    (A : E.CT → SPComp Bool) : ℝ≥0∞ :=
  AdvantageA (INDCPA_real E m0) (INDCPA_real E m1) A

/-- Left-or-right IND-CPA advantage against random ciphertext. -/
noncomputable def INDCPA_LoR_Advantage (E : EncScheme) (m : E.PT)
    (A : E.CT → SPComp Bool) : ℝ≥0∞ :=
  AdvantageA (INDCPA_real E m) (INDCPA_ideal E) A

end CatCrypt.Crypto.Games.INDCPA
