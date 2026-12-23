/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Assumptions.PRP
public import CatCryptCore.Crypto.CryptoWord

/-!
# AES Block Cipher Mode Dependencies (SP 800-38A)

Abstract interface for AES block cipher modes (CTR, CBC), bridging
hax-extracted implementations to CatCrypt's UC security framework.

## Supported Modes

| Mode | Security | Reduction |
|------|----------|-----------|
| CTR  | IND-CPA  | PRF → stream cipher |
| CBC  | IND-CPA  | PRP → chain |
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AESModes

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Assumptions
open scoped ENNReal

/-- Abstract interface for AES block cipher operations.
    The `W` parameter is a witness type (PureCrypto pattern). -/
class AESModesDependencies (W : Type) where
  /-- Block type (128 bits for AES-128). -/
  Block : Type
  /-- Key type (128/192/256 bits). -/
  Key : Type
  /-- Nonce type (for CTR: 96 bits; for CBC: 128 bits IV). -/
  Nonce : Type
  [decBlock : DecidableEq Block]
  [finBlock : Fintype Block]
  [neBlock : Nonempty Block]
  [decKey : DecidableEq Key]
  [finKey : Fintype Key]
  [neKey : Nonempty Key]
  [decNonce : DecidableEq Nonce]
  [finNonce : Fintype Nonce]
  [neNonce : Nonempty Nonce]
  /-- Block cipher encryption: E_K(block). -/
  blockEncrypt : Key → Block → Block
  /-- Block cipher decryption: D_K(block). -/
  blockDecrypt : Key → Block → Block
  /-- XOR on blocks. -/
  blockXor : Block → Block → Block
  /-- Zero block. -/
  blockZero : Block
  /-- Block cipher correctness: D_K(E_K(x)) = x. -/
  decrypt_encrypt : ∀ k b, blockDecrypt k (blockEncrypt k b) = b
  /-- XOR is self-inverse in the right argument. -/
  blockXor_cancel : ∀ a b, blockXor (blockXor a b) b = a
  /-- XOR is self-inverse in the left (keystream) argument:
      `pt ⊕ (pt ⊕ r) = r`, so `r ↦ blockXor pt r` is an involution. -/
  blockXor_cancel_left : ∀ a b, blockXor a (blockXor a b) = b
  /-- XOR is commutative. -/
  blockXor_comm : ∀ a b, blockXor a b = blockXor b a
  /-- Increment nonce (for CTR mode). -/
  incrNonce : Nonce → Nonce
  /-- Nonce to block conversion (for CTR mode counter). -/
  nonceToBlock : Nonce → Block

attribute [instance] AESModesDependencies.decBlock AESModesDependencies.finBlock
  AESModesDependencies.neBlock AESModesDependencies.decKey AESModesDependencies.finKey
  AESModesDependencies.neKey AESModesDependencies.decNonce AESModesDependencies.finNonce
  AESModesDependencies.neNonce

/-- The blocks of an `AESModesDependencies` instance form a `CryptoWord` under
`blockXor`. -/
noncomputable instance AESModesDependencies.blockCryptoWord (W : Type)
    [deps : AESModesDependencies W] : CryptoWord deps.Block where
  inhabited := Classical.inhabited_of_nonempty deps.neBlock
  wxor := deps.blockXor
  wxor_cancel := deps.blockXor_cancel
  wxor_comm := deps.blockXor_comm

end CatCrypt.Crypto.AESModes
