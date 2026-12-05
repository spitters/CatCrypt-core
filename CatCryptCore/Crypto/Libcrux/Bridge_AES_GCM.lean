/-
Copyright (c) 2025 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Libcrux.Extraction.Libcrux_specs
public import CatCryptCore.Crypto.Libcrux.ConcreteInstances
public import CatCryptCore.Crypto.Assumptions.AEAD

/-!
# AES-128-GCM Bridge: libcrux-specs → CatCrypt AEAD Security

Bridges the concrete AES-128-GCM AEAD from libcrux-specs to CatCrypt's
abstract `AEADDef` typeclass, enabling AEAD security bounds to be applied
to the concrete implementation.

## Architecture

```
libcrux-specs/src/aes_gcm.rs          (Rust AES-128-GCM)
        ↓  opaque
Extraction/Libcrux_specs.lean          (aes128_gcm_seal_32, aes128_gcm_open_32)
        ↓  field assignment
Bridge_AES_GCM.lean (this file)        (concreteAEAD : AEADDef)
        ↓  AEAD assumption (hypothesis)
HPKE/BaseCCA.lean, ...              (protocol security proofs)
```

## Key Results

| Definition / Theorem | Role |
|-----|------|
| `concreteAEAD` | `AEADDef (Vector UInt8 32)` from libcrux-specs |
| `concreteAEAD_encrypt_eq` | `concreteAEAD.encrypt = aes128_gcm_seal_32` |
| `concreteAEAD_decrypt_eq` | `concreteAEAD.decrypt key ct ad = some (aes128_gcm_open_32 key ct ad)` |

## Cryptographic Assumptions

The IND-CPA assumption on AES-128-GCM is passed as a hypothesis to the
protocol-level theorems (ConcreteHPKE, ConcreteEDHOC), not axiomatized here.

## References

* NIST SP 800-38D — Recommendation for Block Cipher Modes: GCM
* `Crypto/Assumptions/AEAD.lean` — abstract AEAD definition
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Libcrux.Bridge_AES_GCM

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.Libcrux.Extraction.Libcrux_specs
open CatCrypt.Crypto.Libcrux.ConcreteInstances
open scoped ENNReal

/-! ## Concrete AEAD Definition -/

/-- Concrete AES-128-GCM AEAD from libcrux-specs.

Uses the opaque `aes128_gcm_seal_32` and `aes128_gcm_open_32` from extraction.
The fixed-length 32-byte interface packages:
- Key (16 bytes) + nonce (12 bytes) + padding (4 bytes) in the "key" parameter
- Plaintext/ciphertext as 32-byte buffers
- Associated data as 32-byte buffer

The fixed-length model `aes128_gcm_open_32` has no rejection value (the Rust
`aes128_gcm_decrypt` returns `Option`), so the decryption returns
`some (aes128_gcm_open_32 key ct ad)` on every input. -/
noncomputable def concreteAEAD : AEADDef (Vector UInt8 32) where
  encrypt := aes128_gcm_seal_32
  decrypt := fun key ct ad => some (aes128_gcm_open_32 key ct ad)

/-! ## Connecting Lemmas -/

@[simp]
theorem concreteAEAD_encrypt_eq : concreteAEAD.encrypt = aes128_gcm_seal_32 := rfl

@[simp]
theorem concreteAEAD_decrypt_eq (key ct ad : Vector UInt8 32) :
    concreteAEAD.decrypt key ct ad = some (aes128_gcm_open_32 key ct ad) := rfl

end CatCrypt.Crypto.Libcrux.Bridge_AES_GCM
