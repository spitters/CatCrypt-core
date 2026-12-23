/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.HKDF.HMACSha256
public import CatCryptCore.Crypto.Signal.DoubleRatchet.Primitives

/-!
# The Signal root step at HMAC-SHA-256

The PRG bound of the Signal root step of `Primitives` at the HMAC-SHA-256 model
`sha256HkdfHmac f` of `HMACSha256`, whose compression function is `f`. That model encodes
the two Expand blocks injectively in the counter (`sha256HkdfHmac_msgInjOn_two`), so the bound
carries no hypothesis on the encoding.

## Main results

* `prg_advantage_signalRoot_le_sha256` — the root-step PRG advantage at `sha256HkdfHmac f`
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.Signal.DoubleRatchet.PrimitivesSha256

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Messaging
open CatCrypt.Crypto.HKDF.HMACModel CatCrypt.Crypto.HKDF.HMACSha256
open CatCrypt.Crypto.Constructions.KBKDFPRF
open CatCrypt.Crypto.Signal.DoubleRatchet.Primitives
open scoped ENNReal

/-- **The Signal root step at HMAC-SHA-256 is a PRG.** For every adversary `A`, the PRG
advantage of the root step `hkdfRoot (signalRootKdf (sha256HkdfHmac f) encI info)` is at most the
average over the DH outputs of the one-query HMAC bound of the Extract reduction, plus the
two-query HMAC bound of the Expand reduction, with no hypothesis on the Expand encoding. -/
theorem prg_advantage_signalRoot_le_sha256 (f : B32 → B64 → B32) {G : Type} [Fintype G]
    [Nonempty G] (encI : G → B32) (info : B32) (A : Assumptions.PRG_Adversary (B32 × B32)) :
    Assumptions.PRG_Advantage (hkdfRoot (signalRootKdf (sha256HkdfHmac f) encI info)) A ≤
      ∑ I : G, (Fintype.card G : ℝ≥0∞)⁻¹ *
          hmacBound (sha256HkdfHmac f) 1 (rootExtractRed (sha256HkdfHmac f) encI info A I) +
        hmacBound (sha256HkdfHmac f) 2 (twoBlockExpandRed (sha256HkdfHmac f) info A) :=
  prg_advantage_signalRoot_le (sha256HkdfHmac f) encI info (sha256HkdfHmac_msgInjOn_two f) A

end CatCrypt.Crypto.Signal.DoubleRatchet.PrimitivesSha256
