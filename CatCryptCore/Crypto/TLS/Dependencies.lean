/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Assumptions.DDH
public import CatCryptCore.Crypto.Assumptions.AEAD
public import CatCryptCore.Crypto.HKDF_UC
public import CatCryptCore.Crypto.Signatures.Scheme

/-!
# TLS 1.3 Cryptographic Dependencies

Typeclass parameterizing the cryptographic operations used in TLS 1.3:
- DH key exchange (DDH assumption)
- HKDF key derivation (extract + expand)
- AEAD symmetric encryption
- Digital signatures (server authentication)

## Main Definitions

* `TLSDependencies` — typeclass bundling all TLS crypto operations
* `tlsDDH`, `tlsHKDF`, `tlsAEAD` — extractors for individual assumptions
* `TLS_Advantage` — total advantage bound

## References

* RFC 8446 — TLS 1.3 specification.
* Dowling, Fischlin, Günther, Stebila — A Cryptographic Analysis of TLS 1.3.
-/

@[expose] public section

namespace CatCrypt.Crypto.TLS

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Assumptions CatCrypt.Crypto.Signatures
open CatCrypt.Crypto.HKDF_UC
open scoped ENNReal

/-! ## TLS Dependencies Typeclass -/

/-- Cryptographic operations for TLS 1.3.

    Parameterized by the wire type `W` (e.g., `ByteString`).
    Bundles DH, HKDF, AEAD, and signature scheme. -/
class TLSDependencies (W : Type) [SampleableType W] where
  /-- DH group for key exchange. -/
  dh : DDHDef W
  /-- HKDF for key derivation (extract + expand). -/
  hkdf : HKDFDef W
  /-- AEAD for symmetric encryption (handshake + application data). -/
  aead : AEADDef W
  /-- Signature scheme for server authentication. -/
  sig : SigScheme W W W W

/-! ## Extractors -/

noncomputable def tlsDDH (W : Type) [SampleableType W] [TLSDependencies W] : DDHDef W :=
  TLSDependencies.dh

/-- The key derivation function of the TLS dependencies. -/
noncomputable def tlsHKDF (W : Type) [SampleableType W] [TLSDependencies W] : HKDFDef W :=
  TLSDependencies.hkdf

/-- The AEAD scheme of the TLS dependencies. -/
noncomputable def tlsAEAD (W : Type) [SampleableType W] [TLSDependencies W] : AEADDef W :=
  TLSDependencies.aead

/-- The signature scheme of the TLS dependencies. -/
noncomputable def tlsSig (W : Type) [SampleableType W] [TLSDependencies W] : SigScheme W W W W :=
  TLSDependencies.sig

/-! ## TLS Security Bound -/

/-- Total TLS advantage: DDH + 2×HKDF (extract + expand) + AEAD + signature.

    The factor 2 on HKDF accounts for two key derivation stages:
    - Handshake secret: Extract(ES, DHE) → Expand(HS, label)
    - Application secret: Extract(HS, 0) → Expand(AS, label) -/
noncomputable def TLS_Advantage (ε_ddh ε_hkdf ε_aead ε_sig : ℝ≥0∞) : ℝ≥0∞ :=
  ε_ddh + 2 * ε_hkdf + ε_aead + ε_sig

end CatCrypt.Crypto.TLS
