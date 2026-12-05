/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Signal.EndToEnd
public import CatCryptCore.Crypto.AKE.X3DH.SurfaceDeps
public import CatCryptCore.Crypto.Signal.DoubleRatchet.SurfaceDeps

/-!
# The Signal stack over the extracted ratchet and X3DH at the X25519 specification

The theorem `signal_extracted_e2e₁` at the operations of the RFC 7748 specification: the X3DH
dependencies `specX3dhDeps` (`Spec.x25519_spec`, `Spec.x25519_base_spec`, the HKDF tree of the
instance) and the double-ratchet primitives `DrSpec` with XOR encryption, over the subgroup
`G25519 B9` of Curve25519 with the Diffie–Hellman group `g25519DHGroup B9`. The secrets of X3DH
and of the ratchet are the key strings with a sign, `Vector UInt8 32 × Bool`, encoded by the
bytes of the string and with the exponent `signedE`; group elements are encoded by the
u-coordinate `encU`; the key derivation of the square model is `x3dhKdfG25519`, the model KDF of
the instance at the encodings of the four values. The hom records hold at these values
(`x3dhSquareHom_spec`, `drHomOf` at `X25519HomOf.spec_B9`), so the theorem has no hom or
encoding hypothesis.

## Main definitions

* `x3dhKdfG25519` — the key derivation of the square model at X25519.

## Main results

* `x3dhSquareHom_spec` — `X3dhSquareHom` at `specX3dhDeps`.
* `signal_extracted_e2e_x25519_spec₁` — `signal_extracted_e2e₁` at the specification.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Signal.EndToEndX25519

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Messaging
open CatCrypt.Crypto.Assumptions CatCryptCore.Examples.CyclicGroupDDH
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.AKE.X3DHSquare CatCrypt.Crypto.AKE.X3DHSquareGDH
open CatCrypt.Crypto.AKE.X3DH.SquareCorrespondence CatCrypt.Crypto.AKE.X3DH.ExtractedGame
open CatCrypt.Crypto.Messaging.SignalStack CatCrypt.Crypto.Messaging.SignalStackUC
open CatCrypt.Crypto.Messaging.SignalStackSM
open CatCrypt.Crypto.Signal.DoubleRatchet.ExtractedCorrespondence
open CatCrypt.Crypto.Signal.DoubleRatchet.ExtractedScheme
open CatCrypt.Crypto.Signal.EndToEnd
open CatCrypt.Crypto.Signal.X3DH.SurfaceDeps
open CatCrypt.Crypto.Signal.DoubleRatchet.SurfaceDeps (DrSpec drHomOf signalDRRoot signalDRPRG
  signalDRAEAD)
open CatCrypt.Crypto.ECC
open CatCrypt.Crypto.Libcrux.Bridge_X25519Group
open CatCrypt.Hax.ReprBridge
open CatCrypt.Crypto.KeyAgreement.X25519
open scoped ENNReal

attribute [local instance 2000] specX3dhDeps

/-- **The key derivation of the X3DH square model at X25519**: the model KDF `x3dhKdfModel` of
the instance at the context of the input and the encodings `encU` of its four values. -/
noncomputable def x3dhKdfG25519 (i : Inp (G25519 B9)) : Vector UInt8 32 :=
  x3dhKdfModel (i.sid, i.ini, i.res) (encU i.dh1) (encU i.dh2) (encU i.dh3) (encU i.dh4)

/-- **The extracted X3DH at the specification is the square model on the image of the keys.**
At `specX3dhDeps`, a secret `(sk, b)` encoded by the bytes of `sk`, with the exponent
`signedE (sk, b)`, group elements of `G25519 B9` encoded by `encU`, keys by `vecToArrayInt` and
the context by `x3dhEncCtx`, the operations of the extraction are those of `g25519DHGroup B9` and
the key derivation `x3dhKdfG25519`: `dh_pub` from `X25519HomOf.base_eq` and
`encU_pow_signedE`, `dh` from `X25519HomOf.scalarmult_elemPow`, and the input check accepts
every encoded group element. -/
theorem x3dhSquareHom_spec :
    X3dhSquareHom (g25519DHGroup B9) x3dhEncCtx (vecToArrayInt ∘ Prod.fst) signedE
      (vecToArrayInt ∘ encU) vecToArrayInt x3dhKdfG25519 where
  dh_pub s := by
    rcases s with ⟨sk, b⟩
    change vecToArrayInt (Spec.x25519_base_spec (decodeKey (vecToArrayInt sk))) = _
    rw [decodeKey_vecToArrayInt, X25519HomOf.spec_B9.base_eq]
    simp only [Function.comp_apply, g25519DHGroup_pub, encU_pow_signedE]
  dh s Y := by
    rcases s with ⟨sk, b⟩
    change vecToArrayInt (Spec.x25519_spec (decodeKey (vecToArrayInt sk))
      (decodeKey (vecToArrayInt (encU Y)))) = _
    rw [decodeKey_vecToArrayInt, decodeKey_vecToArrayInt,
      X25519HomOf.spec_B9.scalarmult_elemPow sk b Y]
    obtain ⟨e, rfl⟩ := g25519Pow_surjective (B := B9) Y
    rw [← cyclicGroup_pow_eq e, CyclicGroup.elemPow_pow, cyclicGroup_pow_eq,
      cyclicGroup_expMul_eq]
    simp only [Function.comp_apply, g25519DHGroup_exp]
    rw [cyclicGroup_pow_eq, nsmul_g25519Pow, ZMod.natCast_zmod_val, mul_comm]
  kdf sid a b d1 d2 d3 d4 := by
    change vecToArrayInt (x3dhKdfCtx (decodeCtx (x3dhEncCtx (sid, a, b)))
      (decodeKey (vecToArrayInt (encU d1))) (decodeKey (vecToArrayInt (encU d2)))
      (decodeKey (vecToArrayInt (encU d3))) (decodeKey (vecToArrayInt (encU d4)))) = _
    simp only [decodeKey_vecToArrayInt]
    rfl
  valid_pub Y := by
    change subgroupCheckU B9 (decodeKey (vecToArrayInt (encU Y))) = true
    rw [decodeKey_vecToArrayInt]
    exact subgroupCheckU_encU_of_addOrderOf B9_addOrder Fact.out Y

/-- The scheme of the extracted double ratchet at the specification: `drExtractedSM` at `DrSpec`,
root and chain keys of 32 bytes encoded by `vecToArrayInt`, group elements by the u-coordinate,
secret keys `(sk, b)` by the bytes of `sk` with the exponent `signedE`, and the associated data
the plaintext. -/
noncomputable abbrev drSpecSM :=
  drExtractedSM DrSpec (Vector UInt8 32) 32 vecToArrayInt (vecToArrayInt ∘ encU (B := B9))
    (vecToArrayInt ∘ Prod.fst) signedE vecToArrayInt (vecToArrayInt (n := 32)) vecToArrayInt
    (id : Vector UInt8 32 → Vector UInt8 32)

/-- The keyed initialisation of `drSpecSM`: `drExtractedIni` at the encodings of `drSpecSM`. -/
noncomputable abbrev drSpecIni :=
  drExtractedIni (vecToArrayInt (n := 32)) (vecToArrayInt ∘ encU (B := B9))
    (vecToArrayInt ∘ Prod.fst) signedE

/-- **The Signal stack with one transcript per context over the extracted ratchet and the model
X3DH, the extracted X3DH, and the session link, at the X25519 specification.**
`signal_extracted_e2e₁` at `specX3dhDeps` and `DrSpec` over `g25519DHGroup B9`, the secrets
`Vector UInt8 32 × Bool` with the encoding of the first component and the exponent `signedE`, the
key derivation `x3dhKdfG25519`, the decoding `decodeKey` of the keys, the sampler certificate
`signedClampCert` and `ΔFS = ΔPCS = 2`: the ideal functionality `F_SM₁ drSpecSM drSpecIni` reads
one ideal view of the schedule per context, the bound `signalExtractedBound₁` has `rounds / |RK|`
in place of the probabilities that a key is read twice, and the theorem has no hom or encoding
hypothesis. The conjunction is no bound for the extracted handshake: the first clause is about the
model X3DH with uniform exponents and a random oracle on group elements, and the second about
clamped keys and a key derivation of the encodings, at which `T` and `-T` give one key. -/
theorem signal_extracted_e2e_x25519_spec₁ {V : Type} (P : Finset PartyId)
    (Sch : Array Int →
      OracleAdv (SMQuery (Vector UInt8 32)) (SMSchemeAns (Array Int) (Array Int) DrLeak) V)
    (t n : ℕ) :
    RealizesSim ((smCorruptLayer₁ (AE := RAEv (G25519 B9))
        (R := ROut (ZMod curve25519SubgroupOrder) (G25519 B9) (Vector UInt8 32)) drSpecSM
        drSpecIni
        (drExtractedIni_pureNF (vecToArrayInt (n := 32)) (vecToArrayInt ∘ encU (B := B9))
          (vecToArrayInt ∘ Prod.fst) signedE) Sch t n 2 2).withSub
        (x3dhReal (K := Vector UInt8 32) (g25519DHGroup B9)))
      (F_SM₁ drSpecSM drSpecIni Sch t n 2 2) (scSim (g25519DHGroup B9))
      (signalExtractedBound₁ DrSpec (g25519DHGroup B9) P (signalDRRoot B9) signalDRPRG
        (signalDRAEAD B9) 32 vecToArrayInt (vecToArrayInt ∘ encU) (vecToArrayInt ∘ Prod.fst)
        signedE signedClampCert vecToArrayInt vecToArrayInt vecToArrayInt vecToArrayInt id Sch t n
        2 2) ∧
    (OProt.oracle (Q := HEv ⊕ RAEv (G25519 B9))
        (A := HOut (Vector UInt8 32) ⊕ ROut (Vector UInt8 32 × Bool) (Array Int)
          (Vector UInt8 32))).sys
        (extGame x3dhEncCtx (vecToArrayInt ∘ Prod.fst) (vecToArrayInt ∘ encU) decodeKey) =
      (OProt.oracle (Q := HEv ⊕ RAEv (G25519 B9))
        (A := HOut (Vector UInt8 32) ⊕ ROut (Vector UInt8 32 × Bool) (Array Int)
          (Vector UInt8 32))).sys
        ((realGameK (fixedKDF x3dhKdfG25519) ((x3dhAlg (g25519DHGroup B9)).comapKey signedE)).mapOut
          (Sum.map id (ROut.mapW (vecToArrayInt ∘ encU)))) ∧
    ∀ (u : Doubleratchet.Uninitialized_T) (g : Array Int) (sid : SessionId) (a b : PartyId)
      (ik ek : Vector UInt8 32 × Bool) (IKB SPKB OPKB : G25519 B9) (sig : Array Int)
      (y : Vector UInt8 32 × Bool) (sk₀ pk₀ : Array Int),
      (X3dh.initiate (x3dhEncCtx (sid, a, b)) ((vecToArrayInt ∘ Prod.fst) ik)
          ((vecToArrayInt ∘ Prod.fst) ek)
          ((vecToArrayInt ∘ encU) IKB, (vecToArrayInt ∘ encU) SPKB, (vecToArrayInt ∘ encU) OPKB,
            sig) true).map
          (fun o => (Doubleratchet.Uninitialized_establish_alice (D := DrSpec) u g o.1
            ((vecToArrayInt ∘ encU) SPKB) ((vecToArrayInt ∘ Prod.fst) y)
            ((vecToArrayInt ∘ encU) (CyclicGroup.pow (signedE y) : G25519 B9))).1) =
        some (Doubleratchet.Session
          (drSpecSM.ratchet
            (drInitState (vecToArrayInt (x3dhKdfG25519
              (aliceInp (g25519DHGroup B9) sid a b (signedE ik) (signedE ek) IKB SPKB OPKB))) sk₀
              pk₀ ((vecToArrayInt ∘ encU) SPKB)) y).1 0) :=
  signal_extracted_e2e₁ DrSpec (g25519DHGroup B9) P x3dhSquareHom_spec
    (drHomOf X25519HomOf.spec_B9 vecToArrayInt (drEncH (vecToArrayInt ∘ encU)))
    decodeKey_vecToArrayInt signedClampCert rfl rfl le_rfl le_rfl Sch t n

end CatCrypt.Crypto.Signal.EndToEndX25519
