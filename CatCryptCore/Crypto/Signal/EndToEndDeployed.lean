/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.FSAEADOneTime
public import CatCryptCore.Crypto.Signal.DoubleRatchet.DeployedAEAD
public import CatCryptCore.Crypto.Signal.DoubleRatchet.SurfaceDeps
public import CatCryptCore.Crypto.Signal.EndToEndOneTime
public import CatCryptCore.Crypto.Signal.EndToEndX25519

/-!
# The Signal stack over the extracted ratchet with the deployed message encryption

`signal_extracted_e2e_x25519_spec₁` has an XOR encryption in the place of the AEAD of the
double ratchet, so its AEAD term is the advantage against a one-time pad. This file states the
same end-to-end theorem with the message encryption of `DeployedAEAD`: HKDF key expansion,
AES-256-CBC with PKCS#7 padding, and a truncated HMAC-SHA256 tag.

The primitives `aead_encrypt` and `aead_decrypt` of the phantom type `DrDeployed S` are the
specification functions `aeadEncrypt S 32` and `aeadDecrypt S 32`; the other primitives are those
of `DrSpec`. The model AEAD `deployedAEAD S` has keys and plaintexts of `Vector UInt8 32` and
reads them as `MsgWord.ofKey` and `MsgWord.ofPt` of `signalMsgAEAD (signalMsgCipher S 32)`; the
associated data `(a, h)` is read as the 104 bytes of `concat_ad`. `DrHom` holds at it
(`drHom_deployed`). The bound is `signalExtractedBoundOneTime₁`, whose AEAD term is the one-time
advantage of `fsCorrOneTimeRed`: `deployed_aead_advantage_le` has one encryption and no
decryption query, so the bound with `AEAD_CCA_Advantage` cannot use it.
`deployedAEAD_oneTime_advantage_le` bounds that term by the mean over the message of the PRG, PRP
and PRF terms of `deployed_aead_advantage_le`.

*Remaining hypotheses.* The record `S : MsgSpecFns` is arbitrary: AES-256 and its inverse,
HKDF-Expand of 80 bytes and HMAC-SHA256 of any length have no specification function in the
library, and no property of `S` is assumed or related to the HMAC of the chain step. The theorem
is a statement about a cipher of the deployed shape over unspecified block and hash functions. The
plaintext length is `32`: the message key and the plaintext of the stack have one type, so the key
stays uniform on 32 bytes. The schedule has at most `q` queries on every public value. The AEAD
terms are advantages of named reductions and are not discharged. The MAC covers `concat_ad ad
header` and the ciphertext blocks, not the identity keys and the protobuf framing of libsignal.

## Main definitions

* `DrDeployed` — the phantom type of the primitives at the deployed AEAD
* `deployedAEAD` — `signalMsgAEAD (signalMsgCipher S 32)` as an AEAD on 32-byte keys and
  plaintexts
* `deployedAeadBound` — the bound of `deployed_aead_advantage_le` at `ptLen = 32`

## Main results

* `drHom_deployed` — `DrHom` at the deployed AEAD
* `deployedAEAD_oneTime_advantage_le` — the one-time advantage of `deployedAEAD` against an
  adaptive tree
* `signal_extracted_e2e_deployed₁` — `signal_extracted_e2e_x25519_spec₁` at the deployed AEAD
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Signal.EndToEndDeployed

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Messaging
open CatCrypt.Crypto.Assumptions CatCryptCore.Examples.CyclicGroupDDH
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.AKE.X3DHSquare CatCrypt.Crypto.AKE.X3DHSquareGDH
open CatCrypt.Crypto.AKE.X3DH.SquareCorrespondence CatCrypt.Crypto.AKE.X3DH.ExtractedGame
open CatCrypt.Crypto.Messaging.SignalStack CatCrypt.Crypto.Messaging.SignalStackUC
open CatCrypt.Crypto.Messaging.SignalStackSM
open CatCrypt.Crypto.Signal.DoubleRatchet.ExtractedCorrespondence
open CatCrypt.Crypto.Signal.DoubleRatchet.ExtractedScheme
open CatCrypt.Crypto.Signal.DoubleRatchet.Primitives
open CatCrypt.Crypto.Signal.DoubleRatchet.DeployedAEAD
open CatCrypt.Crypto.Signal.DoubleRatchet.SurfaceDeps (decodeVec drHomOf signalDRRoot signalDRPRG)
open CatCrypt.Crypto.Signal.EndToEnd
open CatCrypt.Crypto.Signal.EndToEndX25519
open CatCrypt.Crypto.Signal.X3DH.SurfaceDeps
open CatCrypt.Crypto.ECC CatCrypt.Crypto.Libcrux.Bridge_X25519Group
open CatCrypt.Hax.ReprBridge
open CatCrypt.Crypto.Libcrux.ConcreteInstances
open CatCrypt.Crypto.Libcrux.Extraction.Libcrux_specs
open CatCrypt.Crypto.KeyAgreement.X25519
open scoped ENNReal NNReal

/-- The phantom type of the primitives of the double ratchet at the message encryption of
`signalMsgCipher S 32` and the X25519 function of the RFC 7748 specification. -/
structure DrDeployed (_S : MsgSpecFns) : Type where
  /-- The only value. -/
  mk ::
  deriving Inhabited

/-- The primitives of the extraction at `DrDeployed S`: those of `doubleratchetDepsOf
Spec.x25519_spec`, with `aead_encrypt` and `aead_decrypt` the specification functions
`aeadEncrypt S 32` and `aeadDecrypt S 32`. -/
@[reducible] noncomputable def doubleratchetDepsDeployed (S : MsgSpecFns) :
    Doubleratchet.DoubleRatchetDeps (DrDeployed S) where
  hmac_sha256 k m := vecToArrayInt (hmac_sha256_1 (DoubleRatchet.SurfaceDeps.decodeKey k)
    (decodeVec 1 m))
  hkdf_extract s i := vecToArrayInt (hkdf_extract_32 (DoubleRatchet.SurfaceDeps.decodeKey s)
    (DoubleRatchet.SurfaceDeps.decodeKey i))
  hkdf_expand_64 p i := vecToArrayInt (hkdf_expand_64 (DoubleRatchet.SurfaceDeps.decodeKey p)
    (decodeVec 14 i))
  x25519 sk pk := vecToArrayInt (Spec.x25519_spec (DoubleRatchet.SurfaceDeps.decodeKey sk)
    (DoubleRatchet.SurfaceDeps.decodeKey pk))
  aead_encrypt k m l a := aeadEncrypt S 32 k m l a
  aead_decrypt k c l a := aeadDecrypt S 32 k c l a

/-- The primitives of the extraction at `DrDeployed S`, as the instance of `DrDeployed S`. -/
noncomputable instance (S : MsgSpecFns) : Doubleratchet.DoubleRatchetDeps (DrDeployed S) :=
  doubleratchetDepsDeployed S

/-- The ciphertext type of the message encryption at plaintexts of 32 bytes. -/
abbrev DepCt : Type := (Fin (nBlocks 32) → Vector UInt8 16) × Vector UInt8 8

/-- The associated data of the message encryption for the associated data `a` and the header
`h`: the 104 bytes read from `concat_ad (encAD a) (encH h)`, in the `ad` component. -/
def depAd {A H : Type} (encAD : A → Array Int) (encH : H → Doubleratchet.MessageHeader_T)
    (a : A) (h : H) : MsgWord 32 :=
  MsgWord.ofAd (readBytes 104 (Doubleratchet.concat_ad (encAD a) (encH h)))

/-- **The deployed message encryption as a core AEAD** over keys and plaintexts of 32 bytes and
associated data `(a, h)`: `signalMsgAEAD (signalMsgCipher S 32)` at the message key `ofKey k`, the
plaintext `ofPt m` and the associated data `depAd encAD encH a h`; decryption returns the plaintext
component. -/
noncomputable def deployedAEAD (S : MsgSpecFns) {A H : Type} (encAD : A → Array Int)
    (encH : H → Doubleratchet.MessageHeader_T) :
    AEADDef (Vector UInt8 32) DepCt (A × H) where
  encrypt k m ah := (signalMsgAEAD (signalMsgCipher S 32)).encrypt (MsgWord.ofKey k)
    (MsgWord.ofPt m) (depAd encAD encH ah.1 ah.2)
  decrypt k c ah := ((signalMsgAEAD (signalMsgCipher S 32)).decrypt (MsgWord.ofKey k) c
    (depAd encAD encH ah.1 ah.2)).map MsgWord.pt

/-- **`DrHom` at the deployed AEAD.** The record for `DrDeployed S` over `G25519 B9`, the root KDF
and chain PRG of the libcrux double ratchet and `deployedAEAD S encAD encH`, with plaintext length
`32`, ciphertexts encoded by `encCt` and the other encodings of `drHomOf` at
`X25519HomOf.spec_B9`. The four fields on the Diffie–Hellman function, the root KDF and the
chain step are those of `drHomOf`; the two AEAD fields follow from the definitions of
`aeadEncrypt` and `aeadDecrypt` with `readBytes_vecToArrayInt` and `decCt_encCt`. -/
theorem drHom_deployed (S : MsgSpecFns) {A : Type} (encAD : A → Array Int)
    (encH : ((G25519 B9 × ℕ) × ℕ) → Doubleratchet.MessageHeader_T) :
    DrHom (DrDeployed S) (G25519 B9) (signalDRRoot B9) signalDRPRG (deployedAEAD S encAD encH) 32
      vecToArrayInt (vecToArrayInt ∘ encU) (vecToArrayInt ∘ Prod.fst) signedE vecToArrayInt
      vecToArrayInt vecToArrayInt encCt encAD encH := by
  have h0 := drHomOf (A := A) X25519HomOf.spec_B9 encAD encH
  exact {
    dh_eq := h0.dh_eq
    root_eq := h0.root_eq
    msg_key_eq := h0.msg_key_eq
    chain_key_eq := h0.chain_key_eq
    aead_eq := fun k m a h => by
      change aeadEncrypt S 32 _ _ _ _ = _
      simp only [aeadEncrypt, readBytes_vecToArrayInt]
      rfl
    aead_dec_eq := fun k c a h => by
      change aeadDecrypt S 32 _ _ _ _ = _
      simp only [aeadDecrypt, readBytes_vecToArrayInt, decCt_encCt, deployedAEAD, Option.map_map]
      rfl }

/-- The image of a uniform `MsgWord 32` under its message key is a uniform key. -/
theorem uniform_map_msgWord_key :
    (PMF.uniformFintype (MsgWord 32)).map MsgWord.key = PMF.uniformFintype (Vector UInt8 32) := by
  have h1 := PMF.uniformFintype_map_equiv (MsgWord.equivProd 32)
  have h2 := PMF.map_uniform_fst (A := Vector UInt8 32) (B := Vector UInt8 104 × Vector UInt8 32)
  rw [← h2, ← h1, PMF.map_comp]
  rfl

open CatCrypt.Crypto.PRPPRF CatCrypt.Crypto.Constructions.CBCINDCPA in
/-- **The bound of `deployed_aead_advantage_le` at `ptLen = 32`** for the plaintext `pt`, the
associated data `ad` and the distinguisher `B`: the PRG advantage of the key expansion, the PRP
advantage of AES-256 with `n(n-1) / 2^128` for `n = 3` blocks, and the PRF advantage of the
truncated tag. -/
noncomputable def deployedAeadBound (S : MsgSpecFns) (pt ad : MsgWord 32)
    (B : AEAD_Adversary DepCt) : ℝ≥0∞ :=
  PRG_Advantage (derivePRG (signalMsgCipher S 32)) (msgKeyRed (signalMsgCipher S 32) pt ad B) +
    (PRP_q_Advantage S.aes256Encrypt
        (cbcRorAdv (msgCbcAdv (signalMsgCipher S 32) pt ad B)) +
      ((nBlocks 32 * (nBlocks 32 - 1) : ℕ) : ℝ≥0∞) / Fintype.card (Vector UInt8 16)) +
    PRF_q_Advantage (signalMsgCipher S 32).T (msgTagRed ad B)

/-- **One-time security of the deployed AEAD** at an adaptive message: the one-time advantage of
a tree `T` against `deployedAEAD S encAD encH` is at most the mean over the message of
`deployedAeadBound`. The key of `signalMsgAEAD` is a `MsgWord` of which only the message key is
read (`AEAD_Advantage_eq_of_key` at `MsgWord.key`). -/
theorem deployedAEAD_oneTime_advantage_le (S : MsgSpecFns) {A H : Type}
    (encAD : A → Array Int) (encH : H → Doubleratchet.MessageHeader_T)
    (T : OracleAdv (Vector UInt8 32 × (A × H)) (Option DepCt) Bool) :
    AEAD_OneTime_Advantage (deployedAEAD S encAD encH) T ≤
      oneTimeMean (fun m B => deployedAeadBound S (MsgWord.ofPt m.1)
        (depAd encAD encH m.2.1 m.2.2) B) T := by
  refine AEAD_OneTime_Advantage_le _ (fun m B => ?_) T
  rw [← AEAD_Advantage_eq_of_key (signalMsgAEAD (signalMsgCipher S 32))
    (deployedAEAD S encAD encH) MsgWord.key uniform_map_msgWord_key
    (pt' := MsgWord.ofPt m.1) (ad' := depAd encAD encH m.2.1 m.2.2) (pt := m.1) (ad := m.2)
    (fun k => rfl) B]
  exact deployed_aead_advantage_le S 32 _ _ B

attribute [local instance 2000] specX3dhDeps

/-- The scheme of the extracted double ratchet at `DrDeployed S`: `drExtractedSM` with root and
chain keys of 32 bytes encoded by `vecToArrayInt`, group elements of `G25519 B9` by the
u-coordinate, secret keys `(sk, b)` by the bytes of `sk` with the exponent `signedE`, ciphertexts
by `encCt` and the associated data the plaintext. -/
noncomputable abbrev depSM (S : MsgSpecFns) :=
  drExtractedSM (DrDeployed S) (Vector UInt8 32) 32 vecToArrayInt
    (vecToArrayInt ∘ encU (B := B9)) (vecToArrayInt ∘ Prod.fst) signedE vecToArrayInt
    (encCt (n := nBlocks 32)) vecToArrayInt (id : Vector UInt8 32 → Vector UInt8 32)

/-- The keyed initialisation of `depSM S`. -/
noncomputable abbrev depIni :=
  drExtractedIni (vecToArrayInt (n := 32)) (vecToArrayInt ∘ encU (B := B9))
    (vecToArrayInt ∘ Prod.fst) signedE

/-- The deployed AEAD of the stack: `deployedAEAD S` at the associated data the plaintext
(`vecToArrayInt`) and the header encoding `drEncH (vecToArrayInt ∘ encU)`. -/
noncomputable abbrev depAEAD (S : MsgSpecFns) :=
  deployedAEAD S (A := Vector UInt8 32) vecToArrayInt (drEncH (vecToArrayInt ∘ encU (B := B9)))

/-- **The Signal stack over the extracted ratchet at the deployed AEAD, for a key derivation `H`
of the X3DH square model.** `signal_extracted_e2e₁` at `DrDeployed S`, `g25519DHGroup B9`, the
secrets `Vector UInt8 32 × Bool` with the encoding of the first component and the exponent
`signedE`, `signedClampCert` and `ΔFS = ΔPCS = 2`, under the hom record of X3DH at `H`, for a
schedule `Sch` with at most `q` queries on every public value. The first clause is realization of
`F_SM₁` with the bound `signalExtractedBoundOneTime₁`; the second and third are those of
`signal_extracted_e2e₁`. -/
theorem signal_extracted_e2e_deployed_of_hom₁ {V : Type} (S : MsgSpecFns) (P : Finset PartyId)
    {H : Inp (G25519 B9) → Vector UInt8 32}
    (hX : X3dhSquareHom (g25519DHGroup B9) x3dhEncCtx (vecToArrayInt ∘ Prod.fst) signedE
      (vecToArrayInt ∘ encU) vecToArrayInt H)
    (Sch : Array Int →
      OracleAdv (SMQuery (Vector UInt8 32)) (SMSchemeAns (Array Int) (Array Int) DrLeak) V)
    (t n q : ℕ) (hSch : ∀ T, (Sch T).IsQueryBound q) :
    RealizesSim ((smCorruptLayer₁ (AE := RAEv (G25519 B9))
        (R := ROut (ZMod curve25519SubgroupOrder) (G25519 B9) (Vector UInt8 32)) (depSM S)
        depIni
        (drExtractedIni_pureNF (vecToArrayInt (n := 32)) (vecToArrayInt ∘ encU (B := B9))
          (vecToArrayInt ∘ Prod.fst) signedE) Sch t n 2 2).withSub
        (x3dhReal (K := Vector UInt8 32) (g25519DHGroup B9)))
      (F_SM₁ (depSM S) depIni Sch t n 2 2) (scSim (g25519DHGroup B9))
      (signalExtractedBoundOneTime₁ (DrDeployed S) (g25519DHGroup B9) P (signalDRRoot B9)
        signalDRPRG (depAEAD S) 32 vecToArrayInt (vecToArrayInt ∘ encU)
        (vecToArrayInt ∘ Prod.fst) signedE signedClampCert vecToArrayInt vecToArrayInt
        (encCt (n := nBlocks 32)) vecToArrayInt id Sch t n 2 2 q) ∧
    (OProt.oracle (Q := HEv ⊕ RAEv (G25519 B9))
        (A := HOut (Vector UInt8 32) ⊕ ROut (Vector UInt8 32 × Bool) (Array Int)
          (Vector UInt8 32))).sys
        (extGame x3dhEncCtx (vecToArrayInt ∘ Prod.fst) (vecToArrayInt ∘ encU) decodeKey) =
      (OProt.oracle (Q := HEv ⊕ RAEv (G25519 B9))
        (A := HOut (Vector UInt8 32) ⊕ ROut (Vector UInt8 32 × Bool) (Array Int)
          (Vector UInt8 32))).sys
        ((realGameK (fixedKDF H) ((x3dhAlg (g25519DHGroup B9)).comapKey signedE)).mapOut
          (Sum.map id (ROut.mapW (vecToArrayInt ∘ encU)))) ∧
    ∀ (u : Doubleratchet.Uninitialized_T) (g : Array Int) (sid : SessionId) (a b : PartyId)
      (ik ek : Vector UInt8 32 × Bool) (IKB SPKB OPKB : G25519 B9) (sig : Array Int)
      (y : Vector UInt8 32 × Bool) (sk₀ pk₀ : Array Int),
      (X3dh.initiate (x3dhEncCtx (sid, a, b)) ((vecToArrayInt ∘ Prod.fst) ik)
          ((vecToArrayInt ∘ Prod.fst) ek)
          ((vecToArrayInt ∘ encU) IKB, (vecToArrayInt ∘ encU) SPKB, (vecToArrayInt ∘ encU) OPKB,
            sig) true).map
          (fun o => (Doubleratchet.Uninitialized_establish_alice (D := DrDeployed S) u g o.1
            ((vecToArrayInt ∘ encU) SPKB) ((vecToArrayInt ∘ Prod.fst) y)
            ((vecToArrayInt ∘ encU) (CyclicGroup.pow (signedE y) : G25519 B9))).1) =
        some (Doubleratchet.Session
          ((depSM S).ratchet
            (drInitState (vecToArrayInt (H
              (aliceInp (g25519DHGroup B9) sid a b (signedE ik) (signedE ek) IKB SPKB OPKB)))
              sk₀ pk₀ ((vecToArrayInt ∘ encU) SPKB)) y).1 0) :=
  ⟨signal_stack_realizes_FSM_extracted_oneTime₁ (DrDeployed S) (g25519DHGroup B9) P
      (drHom_deployed S vecToArrayInt (drEncH (vecToArrayInt ∘ encU))) signedClampCert rfl rfl
      le_rfl le_rfl Sch t n q hSch,
    (signal_extracted_e2e₁ (DrDeployed S) (g25519DHGroup B9) P hX
      (drHom_deployed S vecToArrayInt (drEncH (vecToArrayInt ∘ encU)))
      decodeKey_vecToArrayInt signedClampCert rfl rfl le_rfl le_rfl Sch t n).2⟩


/-- **The Signal stack with one transcript per context over the extracted ratchet and X3DH at the
X25519 specification, with the deployed message encryption.** `signal_extracted_e2e_x25519_spec₁`
with `DrSpec` and its XOR encryption replaced by `DrDeployed S` and `deployedAEAD S`, for every
`S : MsgSpecFns` and a schedule with at most `q` queries on every public value. The bound is
`signalExtractedBoundOneTime₁`: the gap Diffie–Hellman bound of X3DH, `rounds / |RK|`, and over
the keys of the run and the challenges `j < n` the DDH advantages plus `4 c.δ`, the PRF-PRNG
advantages of the root KDF, the PRG advantages of the chain PRG at `q` hybrid positions and the
one-time advantage of `deployedAEAD S`, at explicit reductions; `deployedAEAD_oneTime_advantage_le`
bounds the last term. The second clause is no bound for the extracted handshake (see
`signal_extracted_e2e_x25519_spec₁`). -/
theorem signal_extracted_e2e_deployed₁ {V : Type} (S : MsgSpecFns) (P : Finset PartyId)
    (Sch : Array Int →
      OracleAdv (SMQuery (Vector UInt8 32)) (SMSchemeAns (Array Int) (Array Int) DrLeak) V)
    (t n q : ℕ) (hSch : ∀ T, (Sch T).IsQueryBound q) :
    RealizesSim ((smCorruptLayer₁ (AE := RAEv (G25519 B9))
        (R := ROut (ZMod curve25519SubgroupOrder) (G25519 B9) (Vector UInt8 32)) (depSM S)
        depIni
        (drExtractedIni_pureNF (vecToArrayInt (n := 32)) (vecToArrayInt ∘ encU (B := B9))
          (vecToArrayInt ∘ Prod.fst) signedE) Sch t n 2 2).withSub
        (x3dhReal (K := Vector UInt8 32) (g25519DHGroup B9)))
      (F_SM₁ (depSM S) depIni Sch t n 2 2) (scSim (g25519DHGroup B9))
      (signalExtractedBoundOneTime₁ (DrDeployed S) (g25519DHGroup B9) P (signalDRRoot B9)
        signalDRPRG (depAEAD S) 32 vecToArrayInt (vecToArrayInt ∘ encU)
        (vecToArrayInt ∘ Prod.fst) signedE signedClampCert vecToArrayInt vecToArrayInt
        (encCt (n := nBlocks 32)) vecToArrayInt id Sch t n 2 2 q) ∧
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
          (fun o => (Doubleratchet.Uninitialized_establish_alice (D := DrDeployed S) u g o.1
            ((vecToArrayInt ∘ encU) SPKB) ((vecToArrayInt ∘ Prod.fst) y)
            ((vecToArrayInt ∘ encU) (CyclicGroup.pow (signedE y) : G25519 B9))).1) =
        some (Doubleratchet.Session
          ((depSM S).ratchet
            (drInitState (vecToArrayInt (x3dhKdfG25519
              (aliceInp (g25519DHGroup B9) sid a b (signedE ik) (signedE ek) IKB SPKB OPKB)))
              sk₀ pk₀ ((vecToArrayInt ∘ encU) SPKB)) y).1 0) :=
  signal_extracted_e2e_deployed_of_hom₁ S P x3dhSquareHom_spec Sch t n q hSch

/-- **`signal_extracted_e2e_deployed₁` at `P = ∅`, `V = Unit`, the schedule that returns at once,
`t = 0`, `n = 1` and `q = 0`**, with the numeric remainder of `signalExtractedBoundOneTime₁` below
`1`: the sampler distance `4 · signedClampCert.δ` of the challenge and `2^64` activations over the
`2^256` chain keys. -/
theorem signal_extracted_e2e_deployed₁_witness (S : MsgSpecFns) :
    type_of% (signal_extracted_e2e_deployed₁ (V := Unit) S ∅ (fun _ => OracleAdv.ret ()) 0 1 0
      fun _ => trivial) ∧
    4 * signedClampCert.δ +
      (2 ^ 64 : ℝ≥0∞) * (Fintype.card (Vector UInt8 32) : ℝ≥0∞)⁻¹ < 1 := by
  refine ⟨signal_extracted_e2e_deployed₁ (V := Unit) S ∅ (fun _ => OracleAdv.ret ()) 0 1 0
    fun _ => trivial, ?_⟩
  have h : signedClampCert.δ ≤ (2 ^ 126 : ℝ≥0∞)⁻¹ := Δ25519_le
  rw [card_bytes]
  have h1 : 4 * signedClampCert.δ + (2 ^ 64 : ℝ≥0∞) * ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ ≤
      4 * (2 ^ 126 : ℝ≥0∞)⁻¹ + (2 ^ 64 : ℝ≥0∞) * ((2 ^ 256 : ℕ) : ℝ≥0∞)⁻¹ := by gcongr
  refine h1.trans_lt ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, mul_comm (4 : ℝ≥0∞), mul_comm (2 ^ 64 : ℝ≥0∞),
    ← ENNReal.div_eq_inv_mul, ← ENNReal.div_eq_inv_mul]
  have e : (4 : ℝ≥0∞) / 2 ^ 126 + 2 ^ 64 / 2 ^ 256 =
      ((4 / 2 ^ 126 + 2 ^ 64 / 2 ^ 256 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_div (by norm_num), ENNReal.coe_div (by norm_num)]
    simp
  rw [e, ENNReal.coe_lt_one_iff, ← NNReal.coe_lt_coe]
  push_cast
  norm_num

end CatCrypt.Crypto.Signal.EndToEndDeployed
