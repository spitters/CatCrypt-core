/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SignalStackSM
public import CatCryptCore.Crypto.AKE.X3DH.ExtractedGame
public import CatCryptCore.Crypto.Signal.SessionExtracted
public import CatCryptCore.Crypto.Messaging.SignalStackSMPrekey

/-!
# The Signal stack over the extracted ratchet and the model X3DH

The theorem `signal_extracted_e2e₁` about the Signal stack of the model X3DH and the haxpipeT
extraction of `doubleratchet-hax`, and about the extraction of `x3dh-hax`, assembled from the
theorems of the scheme records by instantiation. Its hypotheses are the hom records of the two
extractions at shared
encodings of group elements (`encG`) and of session and root keys (`encR`), `X3dhSquareHom` and
`DrHom` (at the header encoding `drEncH encG`), and a left inverse `decR` of `encR` that decodes
the keys of the extracted key derivation. `X3dhSquareHom` is stated over a type `Sx` of secrets
with the exponent map `decX`, and no group element is decoded, so the hypotheses hold at X25519
with the secrets the key strings with a sign (`signal_extracted_e2e_x25519_spec₁`). The theorem
is the conjunction of
three statements: the bound is in the first, for the model X3DH with the key derivation a random
function, and the second is an equality of the extracted X3DH with the model at a fixed key
derivation.

* **The stack over the extracted ratchet.** The stack of `SignalStackSM`, X3DH followed by the
  ratchet layer over `drExtractedSM`, the store-free abstraction of the extracted double ratchet
  whose corruptions return the key material `drExpose`, keyed by the session key of
  X3DH through `drExtractedIni`, realizes the secure-messaging functionality `F_SM` behind the
  X3DH simulator `scSim GX`. The bound `signalExtractedBound` is the gap Diffie–Hellman bound of
  X3DH, the CKA corruption, PRF-PRNG and FS-AEAD advantages of the reductions of `SMCorrupt` at
  the wrapper adversaries `toHdr (drHdrAD adOf)` of the reductions `smHopRed` of the stack with
  the answers encoded, and the probabilities that a key is read twice
  (`signal_stack_realizes_FSM₁` at `drExtractedSM`, then `drExtracted_corruptAdvantage_le_fsaead`).
  The AEAD of the model has the associated data `drHdrAD adOf`: the associated data of the key
  agreement and the message header. The key derivation of X3DH in the stack is the lazily
  sampled random function `lazyKDF`. The probability that a key is read twice is `1` when the
  environment always makes both partners of an unexposed session read their key, and the bound
  is then at least `1`. The statement is at `2 ≤ ΔPCS`, where each CKA corruption term is
  bounded by the DDH advantage of `ckaCorruptDDHRedOf` plus `4 c.δ` for a sampler certificate
  `c` of the exponents (`dhCKAOf_corrupt_advantage_le`); at `ΔPCS = 1` a corruption may return
  the exponent that determines the challenge key.
* **The extracted X3DH.** The system of the game over the extracted X3DH functions is the system
  of the real game of the square model over the secrets `Sx`, `(x3dhAlg GX).comapKey decX`, with
  the key derivation the fixed function `H` and the group elements of its answers encoded by
  `encG` (`extSys_eq`). It is a statement about the clamped keys and a key derivation of the
  encodings, which gives `T` and `-T` one key; it is no bound for the extracted handshake.
* **The session link.** The session that the extracted initiator computes, `X3dh.initiate` and
  then `Uninitialized_establish_alice` on its key, is at step `0` with the state of the epoch
  opening `ratchet` of the extracted scheme from the initial state `drInitState` whose root key
  is the encoding of the X3DH key `H (aliceInp …)` of the square model at the exponents
  `decX ik`, `decX ek` of the secrets and whose remote public
  value is the encoded signed prekey (`initiate_square_enc`, `signal_session_extracted_drOpen`).
  The keyed initialisation `drExtractedIni k` of the stack starts both parties in `drInitState`
  at the root key `encR k`.

## Main definitions

* `drExtractedIni` — the keyed initialisation of the extracted double ratchet.
* `signalExtractedBound` — the bound of the Signal stack over the extracted ratchet.
* `signalExtractedBound₁` — the same bound with one transcript per context: `rounds / |RK|` in
  place of the probabilities that a key is read twice.

## Main results

* `drExtractedSM_init_eq` — the initialisation of `drExtractedSM` is `drExtractedIni` at a
  uniform root key.
* `drExtracted_corruptAdvantage_le_fsaead` — the corruption bound of the extracted ratchet with
  the FS-AEAD advantage of `smcFSRed`.
* `signal_extracted_x3dh_session_link` — the session link of the extracted X3DH.
* `signal_stack_realizes_FSM_extracted₁` — the Signal stack over the extracted ratchet, with one
  transcript per context, realizes `F_SM₁` with the bound `signalExtractedBound₁`.
* `signal_extracted_e2e₁` — the conjunction of the three statements.
* `smMulti_sim_step`, `smSessView_sim` — session views transfer along a simulation of schemes.
* `signal_stack_realizes_FSM_acdHdr_prekey₁` — the Signal stack with the signed prekey over the
  gated ACD construction with headers realizes `F_SMK₁`, with one transcript per context and
  the bound `fsmBoundPair₁`.
* `signalExtractedBoundPair₁` — the bound `signalExtractedBoundPair` with one transcript per
  context.
* `signal_stack_realizes_FSM_acdHdr_prekey_bad₁`, `signal_extracted_e2e_prekey_off₁` — the
  prekey statements with one transcript per context for a map `ι` that matches the public values
  outside a set of bad data (at X25519), with the bounds `fsmBoundPairBad₁` and
  `signalExtractedBoundPairBad₁`.
* `signal_extracted_e2e_prekey₁` — the same conjunction with the signed prekey and the
  responder's state, with the bound `signalExtractedBoundPair₁` at the encoded schedule
  `drSchPair`, at the secrets `S` (`decX = id`), with one transcript per context.
* `respond_drPairBob_of`, `respond_drPairBob_spk` — the responder's state at every ratchet key
  with the encoding and the public value of the secret, and its instance at `ι s`.
-/

@[expose] public section

set_option autoImplicit false

/-! ## Lemmas for the scheme module -/

namespace CatCrypt.Crypto.Signal.DoubleRatchet.ExtractedScheme

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Messaging
open CatCrypt.Crypto.Assumptions CatCryptCore.Examples.CyclicGroupDDH
open CatCrypt.Crypto.Signal.DoubleRatchet.ExtractedCorrespondence
open Doubleratchet
open scoped ENNReal

variable (Dp : Type) [Inhabited Dp] [DoubleRatchetDeps Dp]
  {RK Sa W Ct Sk A : Type} [SampleableType W] {G : Type} [CG : CyclicGroup G]
  [Fintype RK] [Nonempty RK] [Fintype Sk] [Nonempty Sk] [SampleableType Ct]
  [Fintype Sa] [Nonempty Sa] [DecidableEq RK] [Fintype G] [Nonempty G] [DecidableEq G]
  {R : PRGDef (RK × G) (RK × Sa)} {F : PRGDef Sa (W × Sa)}
  {D : AEADDef W Ct (A × ((G × ℕ) × ℕ))} {ptLen : Int} {encR : RK → Array Int}
  {encG : G → Array Int} {encSk : Sk → Array Int} {decE : Sk → CG.Exp} {encS : Sa → Array Int}
  {encW : W → Array Int} {encPt : W → Array Int} {encC : Ct → Array Int}
  {encAD : A → Array Int} {adOf : W → A}

/-- **Forward secrecy and post-compromise security of the store-free abstraction `drExtractedSM`,
with the FS-AEAD term**, for corruptions that return the key material `drExpose`. Under `DrHom`,
with a sampler certificate `c` of the image of the uniform key under `decE` against the uniform
exponent, `2 ≤ ΔFS` and `2 ≤ ΔPCS`, the advantage in the corruption game over `drExtractedSM` is
at most the DDH advantages of `ckaCorruptDDHRedOf decE ΔFS ΔPCS` at `smcCKARed` plus `4 c.δ`
for each bit, the PRF-PRNG
advantages of the root KDF `R` at `smcRootRed` and the FS-AEAD advantage with corruption of `F`,
`D` at `smcFSRed`, for the CKA `dhCKAOf G decE` and the wrapper adversary `toHdr (drHdrAD adOf)`
of `A` with the answers encoded and relabelled. -/
theorem drExtracted_corruptAdvantage_le_fsaead
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD (drEncH encG))
    (c : SamplerCert CG.Exp)
    (hμ : c.μ = (SDistr.uniform Sk).bind fun x => SDistr.pure (decE x))
    (hν : c.ν = SDistr.uniform CG.Exp)
    {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 2 ≤ ΔPCS)
    (B : SMSchemeAdv (Array Int) W (Array Int) DrLeak) :
    (drExtractedSM Dp RK ptLen encR encG encSk decE encPt encC encAD adOf).corruptAdvantage
        ΔFS ΔPCS B ≤
      ∑ b : Bool, (DDH_Advantage G (ckaCorruptDDHRedOf (G := G) decE ΔFS ΔPCS
          (smcCKARed R F D b
            ((B.comap encG encC (drEncLeak encR encG encSk decE encS)).toHdr (drHdrAD adOf)))) +
          4 * c.δ) +
        ∑ b : Bool, PRFPRNG_Advantage R (smcRootRed (dhCKAOf G decE) R F D ΔFS ΔPCS b
          (dhInitPOf G decE)
          ((B.comap encG encC (drEncLeak encR encG encSk decE encS)).toHdr (drHdrAD adOf))) +
        FSAEAD_Corrupt_Advantage F D (smcFSRed (dhCKAOf G decE) R F D ΔFS ΔPCS
          (dhInitPOf G decE)
          ((B.comap encG encC (drEncLeak encR encG encSk decE encS)).toHdr (drHdrAD adOf))) := by
  rw [drExtracted_corruptAdvantage_eq Dp h]
  refine (sm_corrupt_advantage_le (dhCKAOf G decE) (dhCKAOfCoins_sound G decE) (dhInitPOf G decE)
    (dhCKAOf_init_eq G decE) R F D hFS (by omega) _).trans ?_
  obtain rfl : ‹Fintype G› = CG.finG := Subsingleton.elim _ _
  exact add_le_add (add_le_add (Finset.sum_le_sum fun b _ =>
    dhCKAOf_corrupt_advantage_le decE c hμ hν hFS hPCS _) le_rfl) le_rfl

end CatCrypt.Crypto.Signal.DoubleRatchet.ExtractedScheme

/-! ## Lemmas for the prekey stack module: the ACD construction with headers -/

namespace CatCrypt.Crypto.Messaging.SignalStackSMPrekey

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Messaging
open CatCrypt.Crypto.Assumptions CatCrypt.Crypto.PRPPRF CatCryptCore.Examples.CyclicGroupDDH
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.AKE.X3DHSquare CatCrypt.Crypto.AKE.X3DHSquareGDH
open CatCrypt.Crypto.AKE.X3DHSquarePrekey CatCrypt.Crypto.Messaging.SignalStackSM
open CatCrypt.Crypto.Messaging.SignalStack CatCrypt.Crypto.Messaging.SignalStackUC
open CatCrypt.Crypto.PAKE.CPaceSquare (PureNF pureNF_sample pureNF_pure)
open CatCrypt.Crypto.PAKE.DHExtract
open scoped ENNReal

section ACDHdr

variable {S W : Type} [Field S] [Fintype S] [SampleableType W] (GX : DHGroup S W)
  {Gc : Type} [CG : CyclicGroup Gc] [DecidableEq Gc] {Sk : Type} [Fintype Sk] [Nonempty Sk]
  [Inhabited Sk] {RK Sa Wd Ct AD V : Type} [SampleableType Wd] [SampleableType Ct] [Fintype RK]
  [Nonempty RK] [Inhabited RK] [DecidableEq RK] [Fintype Sa] [Nonempty Sa]

/-- **The efficient layer of the gated ACD ratchet with headers at the signed-prekey pair**: at
the key `k` and the public value `w` of the prekey, the real session view of the gated ACD
construction with headers over `dhCKAPre decE (encW w)`, with the corruption answers read through
`SMHdrSt.mapCk dhPreOpen`. It reads the prekey only through its public value. -/
noncomputable def smPreViewHdr (decE : Sk → CG.Exp) (encW : W → Gc)
    (R : PRGDef (RK × Gc) (RK × Sa)) (F : PRGDef Sa (Wd × Sa)) (D : AEADDef Wd Ct AD)
    (hdrAD : Wd → (Gc × ℕ) × ℕ → AD)
    (Sch : Gc → OracleAdv (SMQuery Wd)
      (SMSchemeAns Gc Ct (Option (SMHdrSt (Gc × Sk) RK Sa Gc))) V)
    (t n ΔFS ΔPCS : ℕ) (p : RK × W) : SPComp V :=
  smSessView (acdHdrSM (dhCKAPre decE (encW p.2)) R F D hdrAD).gateB
    (gateIni (acdHdrIni (Sa := Sa) (dhCKAPre decE (encW p.2))))
    (fun T => (Sch T).mapQueryAnswer id
      (SMSchemeAns.map id id (Option.map (SMHdrSt.mapCk dhPreOpen))))
    t n ΔFS ΔPCS (fun _ => false) p.1

omit [SampleableType W] [DecidableEq Gc] [Inhabited RK] [DecidableEq RK] [Fintype Sa]
  [Nonempty Sa] in
/-- The efficient layer with headers never fails. -/
theorem smPreViewHdr_noFail (decE : Sk → CG.Exp) (encW : W → Gc)
    (R : PRGDef (RK × Gc) (RK × Sa)) (F : PRGDef Sa (Wd × Sa)) (D : AEADDef Wd Ct AD)
    (hdrAD : Wd → (Gc × ℕ) × ℕ → AD)
    (Sch : Gc → OracleAdv (SMQuery Wd)
      (SMSchemeAns Gc Ct (Option (SMHdrSt (Gc × Sk) RK Sa Gc))) V)
    (t n ΔFS ΔPCS : ℕ) (p : RK × W) :
    SPComp.NoFail (smPreViewHdr decE encW R F D hdrAD Sch t n ΔFS ΔPCS p) := by
  have hC : PureNF (dhCKAPre decE (encW p.2)).init := by
    simp only [dhCKAPre]
    exact PureNF.bind (pureNF_sample Sk) fun _ => pureNF_pure _
  exact (smSessView_pureNF (fun _ => (hC.bind fun _ => pureNF_pure _).bind
    fun _ => pureNF_pure _) _ t n ΔFS ΔPCS _ p.1).2

/-- **The bound of the ACD ratchet at the signed-prekey pair** of `x₀` at an adversary `A` of
`sm_corrupt_game` with associated data in `AD`: the right-hand side of
`sm_dh_corrupt_advantage_le_pair`. -/
noncomputable def smPairBoundAD (decE : Sk → CG.Exp) (c : SamplerCert CG.Exp)
    (R : PRGDef (RK × Gc) (RK × Sa)) (F : PRGDef Sa (Wd × Sa)) (D : AEADDef Wd Ct AD)
    (ΔFS ΔPCS : ℕ) (x₀ : Sk) (A : SMCorruptAdv (Gc × Sk) Gc RK Sa Wd Ct AD) : ℝ≥0∞ :=
  (∑ b : Bool, PRFPRNG_Advantage R
      (smcRootRedFirst (dhCKAOf Gc decE) R F D ΔFS ΔPCS b (dhPairInit decE x₀) A.first) +
    FSAEAD_Corrupt_Advantage F D
      (smcFSRed (dhCKAOf Gc decE) R F D ΔFS ΔPCS (PMF.pure (dhPairInit decE x₀)) A.first)) +
  (∑ b : Bool, DDH_Advantage Gc
      (ckaCorruptDDHRedAt decE x₀ ΔFS ΔPCS (smcCKARed (Rand := Sk) R F D b A.later)) +
    8 * c.δ +
    ∑ b : Bool, PRFPRNG_Advantage R
      (smcRootRed (dhCKAOf Gc decE) R F D ΔFS ΔPCS b (PMF.pure (dhPairInit decE x₀)) A.later) +
    FSAEAD_Corrupt_Advantage F D
      (smcFSRed (dhCKAOf Gc decE) R F D ΔFS ΔPCS (PMF.pure (dhPairInit decE x₀)) A.later))

omit [Inhabited RK] in
/-- **The corruption advantage of the gated ACD ratchet with headers at the signed-prekey
pair**: the advantage of `A` is at most `smPairBoundAD` at the wrapper adversary
`A.gateB.toHdr hdrAD`. -/
theorem gateB_acdHdr_corruptAdvantage_le_pair (decE : Sk → CG.Exp) (c : SamplerCert CG.Exp)
    (hμ : c.μ = (SDistr.uniform Sk).bind fun x => SDistr.pure (decE x))
    (hν : c.ν = SDistr.uniform CG.Exp) (R : PRGDef (RK × Gc) (RK × Sa))
    (F : PRGDef Sa (Wd × Sa)) (D : AEADDef Wd Ct AD) (hdrAD : Wd → (Gc × ℕ) × ℕ → AD)
    {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 2 ≤ ΔPCS) (x₀ : Sk)
    (A : SMSchemeAdv Gc Wd Ct (Option (SMHdrSt (Gc × Sk) RK Sa Gc))) :
    (acdHdrSM ((dhCKAOf Gc decE).atInit (dhPairInit decE x₀)) R F D hdrAD).gateB.corruptAdvantage
        ΔFS ΔPCS A ≤
      smPairBoundAD decE c R F D ΔFS ΔPCS x₀ (A.gateB.toHdr hdrAD) := by
  have hg : (acdHdrSM ((dhCKAOf Gc decE).atInit (dhPairInit decE x₀)) R F D
      hdrAD).gateB.corruptAdvantage ΔFS ΔPCS A =
      (acdHdrSM ((dhCKAOf Gc decE).atInit (dhPairInit decE x₀)) R F D hdrAD).corruptAdvantage
        ΔFS ΔPCS A.gateB := by
    simp only [SMScheme.corruptAdvantage, smSchemeGame_gateB]
  rw [hg]
  exact acdHdrSM_dh_corruptAdvantage_le_pair decE c hμ hν R F D hdrAD hFS hPCS x₀ _

variable [Inhabited S]

omit [Field S] [Fintype S] [DecidableEq Gc] [Fintype RK] [Nonempty RK] [Inhabited RK]
  [DecidableEq RK] [Fintype Sa] [Nonempty Sa] [Inhabited S] in
/-- The keyed initialisation of the gated ACD ratchet with headers at the signed-prekey pair
neither touches the heap nor fails. -/
theorem gateIni_acdHdrIni_pureNF (decE : Sk → CG.Exp) (ι : S → Sk) (k : RK) (x₀ : S) :
    PureNF (gateIni (acdHdrIni (Sa := Sa)
      ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀)))) k) :=
  ((pureNF_pure _).bind fun _ => pureNF_pure _).bind fun _ => pureNF_pure _

/-- **The Signal stack over the gated ACD ratchet with headers at the signed-prekey pair with one
transcript per context realizes secure messaging with corruption** (genuine UC):
`signal_stack_realizes_FSM_prekey₁` at the schemes
`(acdHdrSM ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀))) R F D hdrAD).gateB`, keyed by the
root key through `gateIni (acdHdrIni …)`, for a map `ι` of the X3DH prekey secret to the secret
key of the ratchet and a map `encW` of the X3DH public values to the ratchet group with
`g ^ decE (ι x) = encW (GX.pub x)`.

*Ideal functionality.* `F_SMK₁` at these schemes: the partners of a session completed without
exposure read one ideal view of the gated ratchet with headers at the prekey pair of their datum.

*Real world.* X3DH with the datum behind the ratchet layer with one transcript per context
`smCorruptLayerK₁`, whose first epoch starts from the prekey pair of the responder.

*Simulator.* `chanSim (simProtPair GX) x3dhFwd`.

*Bound.* `fsmBoundPair₁` with the efficient layer `smPreViewHdr` and, at each datum `x₀`, the
bound `smPairBoundAD` at `ι x₀` and the wrapper adversary `A.gateB.toHdr hdrAD`: the gap
Diffie–Hellman bound of X3DH, `rounds / |RK|`, and PRF-PRNG, FS-AEAD and DDH advantages of
explicit reductions with `8 c.δ`, for `2 ≤ ΔFS` and `2 ≤ ΔPCS`. It has no term for a second read
of a key. -/
theorem signal_stack_realizes_FSM_acdHdr_prekey₁ (P : Finset PartyId) (decE : Sk → CG.Exp)
    (c : SamplerCert CG.Exp)
    (hμ : c.μ = (SDistr.uniform Sk).bind fun x => SDistr.pure (decE x))
    (hν : c.ν = SDistr.uniform CG.Exp) (ι : S → Sk) (encW : W → Gc)
    (hpub : ∀ x, CG.pow (decE (ι x)) = encW (GX.pub x)) (R : PRGDef (RK × Gc) (RK × Sa))
    (F : PRGDef Sa (Wd × Sa)) (D : AEADDef Wd Ct AD) (hdrAD : Wd → (Gc × ℕ) × ℕ → AD)
    (Sch : Gc → OracleAdv (SMQuery Wd)
      (SMSchemeAns Gc Ct (Option (SMHdrSt (Gc × Sk) RK Sa Gc))) V)
    {t n ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 2 ≤ ΔPCS) :
    RealizesSim ((smCorruptLayerK₁ (AE := RAEv W) (R := ROut S W RK)
        (fun x₀ => (acdHdrSM ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀))) R F D
          hdrAD).gateB)
        (fun k x₀ => gateIni (acdHdrIni (Sa := Sa)
          ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀)))) k)
        (gateIni_acdHdrIni_pureNF decE ι) Sch t n ΔFS ΔPCS).withSub
        (x3dhRealPair (K := RK) GX))
      (F_SMK₁ (fun x₀ => (acdHdrSM ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀))) R F D
          hdrAD).gateB)
        (fun k x₀ => gateIni (acdHdrIni (Sa := Sa)
          ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀)))) k)
        Sch t n ΔFS ΔPCS)
      (chanSim (simProtPair (K := RK) GX) x3dhFwd)
      (fsmBoundPair₁ GX P
        (fun x₀ => (acdHdrSM ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀))) R F D
          hdrAD).gateB)
        (fun k x₀ => gateIni (acdHdrIni (Sa := Sa)
          ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀)))) k)
        (fun x₀ A => smPairBoundAD decE c R F D ΔFS ΔPCS (ι x₀) (A.gateB.toHdr hdrAD))
        Sch t n ΔFS ΔPCS (smPreViewHdr decE encW R F D hdrAD Sch t n ΔFS ΔPCS)
        (smPreViewHdr_noFail decE encW R F D hdrAD Sch t n ΔFS ΔPCS)) := by
  have hM : ∀ x₀ : S,
      (acdHdrSM ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀))) R F D hdrAD).gateB.init =
        SPComp.bind (SPComp.sample RK) fun k => gateIni (acdHdrIni (Sa := Sa)
          ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀)))) k := by
    intro x₀
    simp only [SMScheme.gateB, acdHdrSM, gateIni, acdHdrIni, CKADef.atInit, SPComp.pure_bind,
      SPComp.bind_assoc]
  have hL : ∀ k x₀, smRealViewK
      (fun x₀ => (acdHdrSM ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀))) R F D
        hdrAD).gateB)
      (fun k x₀ => gateIni (acdHdrIni (Sa := Sa)
        ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀)))) k)
      Sch t n ΔFS ΔPCS (k, x₀) =
        smPreViewHdr decE encW R F D hdrAD Sch t n ΔFS ΔPCS (k, GX.pub x₀) := by
    intro k x₀
    rw [smRealViewK, smRealView, smPreViewHdr, ← hpub]
    exact smSessView_pair_eq_pre_hdr decE R F D hdrAD Sch t n ΔFS ΔPCS _ (ι x₀) k
  intro ζ Z
  exact (signal_stack_realizes_FSM_prekey₁ GX P _ _ hM (gateIni_acdHdrIni_pureNF decE ι) Sch t n
    ΔFS ΔPCS _ (smPreViewHdr_noFail decE encW R F D hdrAD Sch t n ΔFS ΔPCS) hL ζ Z).trans
    (fsmBoundPair₁_mono GX P _ _ (fun x₀ A => gateB_acdHdr_corruptAdvantage_le_pair decE c hμ hν
      R F D hdrAD hFS hPCS (ι x₀) A) Sch t n ΔFS ΔPCS _ _ ζ Z)

open CatCrypt.Crypto.Messaging.SignalStackShared in
/-- **The bound of the Signal stack with the signed prekey and one transcript per context, for
an efficient layer that is exact outside a set of bad data** at an environment `Z`: the bound of
`signal_stack_realizes_FSM_prekey_bad₁` with the corruption advantages over `M x₀` replaced by a
bound `β`. It is the gap Diffie–Hellman bound of the X3DH square with the datum at the
environment reduced through the sharing layer of `Sum.elim Leff (smRealViewK …)` and the key
layer of `Sum.inl`, `prekeyBadBound Bad` at the number of activations of the environment,
`rounds / |K|` for the collisions of fresh keys, and the secure-messaging term `smMemoTermPair₁`
at `β`. It has no term for a second read of a key. -/
noncomputable def fsmBoundPairBad₁ {K Sst Pub Rand Leak : Type} [Fintype K] [Nonempty K]
    [Inhabited K] [Fintype Rand] [Nonempty Rand] (P : Finset PartyId) (Bad : S → Prop)
    [DecidablePred Bad] (M : S → SMScheme Sst Pub Rand Wd Ct Leak)
    (ini : K → S → SPComp (Pub × Sst × Sst)) (hini : ∀ k x₀, PureNF (ini k x₀))
    (β : S → SMSchemeAdv Pub Wd Ct Leak → ℝ≥0∞)
    (Sch : Pub → OracleAdv (SMQuery Wd) (SMSchemeAns Pub Ct Leak) V) (t n ΔFS ΔPCS : ℕ)
    (Leff : K × W → SPComp V) (hLeff : ∀ k, SPComp.NoFail (Leff k))
    (ζ : Type) (Z : Env (Strat ζ (OEv W) (HOut V ⊕ ROut S W K)) ζ) : ℝ≥0∞ :=
  gdhBound GX P ((withPub (S := S) (K := K)).reduction
      ((Hybrid.seqCtxR (E := OEv W)
        (keyLayer (R := ROut S W K) fun p : K × W => SPComp.pure (Sum.inl p : _ ⊕ (K × S)))
        (keyLayer_noFail fun _ => SPComp.pure_noFail _)).reduceEnv
        ((shareLayer (AE := RAEv W) (R := ROut S W K)
          (Sum.elim Leff (smRealViewK M ini Sch t n ΔFS ΔPCS))
          (fun q => by
            rcases q with q | q
            exacts [hLeff q, (smRealViewK_pureNF hini Sch t n ΔFS ΔPCS q).2])).reduceEnv
          Z))) +
    prekeyBadBound Bad Z.input.rounds + Z.input.rounds * (Fintype.card K : ℝ≥0∞)⁻¹ +
    smMemoTermPair₁ GX M ini β Sch t n ΔFS ΔPCS ζ Z

/-- **The Signal stack over the gated ACD ratchet with headers at the signed-prekey pair with one
transcript per context realizes secure messaging with corruption, for a map `ι` that matches the
public values outside a set of bad data** (genuine UC).

*Ideal functionality.* `F_SMK₁` at the schemes
`(acdHdrSM ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀))) R F D hdrAD).gateB`: the partners
of a session completed without exposure read one ideal view of the gated ratchet with headers at
the prekey pair of their datum; exposed sessions read the real view once per context and key.

*Real world.* X3DH with the datum behind the ratchet layer with one transcript per context
`smCorruptLayerK₁`, whose first epoch starts from the prekey pair of the responder.

*Simulator.* `chanSim (simProtPair GX) x3dhFwd`.

*Bound.* With `g ^ decE (ι x) = encW (GX.pub x)` required only for `x ∉ Bad`, `2 ≤ ΔFS` and
`2 ≤ ΔPCS`, the bound is `fsmBoundPairBad₁` with the efficient layer `smPreViewHdr` and, at each
datum `x₀`, the bound `smPairBoundAD` at `ι x₀` and the wrapper adversary `A.gateB.toHdr hdrAD`:
the gap Diffie–Hellman bound of X3DH, `prekeyBadBound Bad` at the number of activations of the
environment, `rounds / |RK|`, and PRF-PRNG, FS-AEAD and DDH advantages of explicit reductions
with `8 c.δ`. It has no term for a second read of a key. At X25519, `Bad` is the set of exponents
that are no public value of a clamped key. -/
theorem signal_stack_realizes_FSM_acdHdr_prekey_bad₁ (P : Finset PartyId) (Bad : S → Prop)
    [DecidablePred Bad] (decE : Sk → CG.Exp) (c : SamplerCert CG.Exp)
    (hμ : c.μ = (SDistr.uniform Sk).bind fun x => SDistr.pure (decE x))
    (hν : c.ν = SDistr.uniform CG.Exp) (ι : S → Sk) (encW : W → Gc)
    (hpub : ∀ x, ¬ Bad x → CG.pow (decE (ι x)) = encW (GX.pub x))
    (R : PRGDef (RK × Gc) (RK × Sa))
    (F : PRGDef Sa (Wd × Sa)) (D : AEADDef Wd Ct AD) (hdrAD : Wd → (Gc × ℕ) × ℕ → AD)
    (Sch : Gc → OracleAdv (SMQuery Wd)
      (SMSchemeAns Gc Ct (Option (SMHdrSt (Gc × Sk) RK Sa Gc))) V)
    {t n ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 2 ≤ ΔPCS) :
    RealizesSim ((smCorruptLayerK₁ (AE := RAEv W) (R := ROut S W RK)
        (fun x₀ => (acdHdrSM ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀))) R F D
          hdrAD).gateB)
        (fun k x₀ => gateIni (acdHdrIni (Sa := Sa)
          ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀)))) k)
        (gateIni_acdHdrIni_pureNF decE ι) Sch t n ΔFS ΔPCS).withSub
        (x3dhRealPair (K := RK) GX))
      (F_SMK₁ (fun x₀ => (acdHdrSM ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀))) R F D
          hdrAD).gateB)
        (fun k x₀ => gateIni (acdHdrIni (Sa := Sa)
          ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀)))) k)
        Sch t n ΔFS ΔPCS)
      (chanSim (simProtPair (K := RK) GX) x3dhFwd)
      (fsmBoundPairBad₁ GX P Bad
        (fun x₀ => (acdHdrSM ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀))) R F D
          hdrAD).gateB)
        (fun k x₀ => gateIni (acdHdrIni (Sa := Sa)
          ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀)))) k)
        (gateIni_acdHdrIni_pureNF decE ι)
        (fun x₀ A => smPairBoundAD decE c R F D ΔFS ΔPCS (ι x₀) (A.gateB.toHdr hdrAD))
        Sch t n ΔFS ΔPCS (smPreViewHdr decE encW R F D hdrAD Sch t n ΔFS ΔPCS)
        (smPreViewHdr_noFail decE encW R F D hdrAD Sch t n ΔFS ΔPCS)) := by
  have hM : ∀ x₀ : S,
      (acdHdrSM ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀))) R F D hdrAD).gateB.init =
        SPComp.bind (SPComp.sample RK) fun k => gateIni (acdHdrIni (Sa := Sa)
          ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀)))) k := by
    intro x₀
    simp only [SMScheme.gateB, acdHdrSM, gateIni, acdHdrIni, CKADef.atInit, SPComp.pure_bind,
      SPComp.bind_assoc]
  have hL : ∀ k x₀, ¬ Bad x₀ → smRealViewK
      (fun x₀ => (acdHdrSM ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀))) R F D
        hdrAD).gateB)
      (fun k x₀ => gateIni (acdHdrIni (Sa := Sa)
        ((dhCKAOf Gc decE).atInit (dhPairInit decE (ι x₀)))) k)
      Sch t n ΔFS ΔPCS (k, x₀) =
        smPreViewHdr decE encW R F D hdrAD Sch t n ΔFS ΔPCS (k, GX.pub x₀) := by
    intro k x₀ hx
    rw [smRealViewK, smRealView, smPreViewHdr, ← hpub x₀ hx]
    exact smSessView_pair_eq_pre_hdr decE R F D hdrAD Sch t n ΔFS ΔPCS _ (ι x₀) k
  intro ζ Z
  exact (signal_stack_realizes_FSM_prekey_bad₁ GX P Bad _ _ hM (gateIni_acdHdrIni_pureNF decE ι)
    Sch t n ΔFS ΔPCS _ (smPreViewHdr_noFail decE encW R F D hdrAD Sch t n ΔFS ΔPCS) hL ζ Z).trans
    (add_le_add le_rfl (smMemoTermPair₁_mono GX _ _ (fun x₀ A =>
      gateB_acdHdr_corruptAdvantage_le_pair decE c hμ hν R F D hdrAD hFS hPCS (ι x₀) A)
      Sch t n ΔFS ΔPCS ζ Z))

end ACDHdr

end CatCrypt.Crypto.Messaging.SignalStackSMPrekey

namespace CatCrypt.Crypto.Signal.EndToEnd

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Messaging
open CatCrypt.Crypto.Assumptions CatCryptCore.Examples.CyclicGroupDDH
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.PAKE.CPaceSquare (PureNF pureNF_pure pureNF_sample)
open CatCrypt.Crypto.AKE.X3DHSquare CatCrypt.Crypto.AKE.X3DHSquareGDH
open CatCrypt.Crypto.AKE.X3DH.SquareCorrespondence CatCrypt.Crypto.AKE.X3DH.ExtractedGame
open CatCrypt.Crypto.Messaging.SignalStack CatCrypt.Crypto.Messaging.SignalStackUC
open CatCrypt.Crypto.Messaging.SignalStackSM
open CatCrypt.Crypto.Signal.DoubleRatchet.ExtractedCorrespondence
open CatCrypt.Crypto.Signal.DoubleRatchet.ExtractedScheme
open CatCrypt.Crypto.Signal.SessionExtracted
open scoped ENNReal

/-! ## The keyed initialisation of the extracted ratchet -/

section Ini

variable {RK Wd Ct Sk Ad : Type} {G : Type} [CG : CyclicGroup G] [Fintype RK] [Nonempty RK]
  [Fintype Sk] [Nonempty Sk] [SampleableType Ct]

/-- **The keyed initialisation of the extracted double ratchet** at the root key `rk`: a uniform
secret key `x₀` of `Sk`, and both parties in the state `drInitState` with the encoded root key,
the key pair `(x₀, g ^ decE x₀)` and the remote public value `g ^ decE x₀`. -/
noncomputable def drExtractedIni (encR : RK → Array Int) (encG : G → Array Int)
    (encSk : Sk → Array Int) (decE : Sk → CG.Exp) (rk : RK) :
    SPComp (Array Int × Doubleratchet.RatchetState_T × Doubleratchet.RatchetState_T) :=
  SPComp.bind (SPComp.sample Sk) fun x =>
    SPComp.pure (encG (CG.pow (decE x)),
      drInitState (encR rk) (encSk x) (encG (CG.pow (decE x))) (encG (CG.pow (decE x))),
      drInitState (encR rk) (encSk x) (encG (CG.pow (decE x))) (encG (CG.pow (decE x))))

omit [Fintype RK] [Nonempty RK] [SampleableType Ct] in
/-- The keyed initialisation neither touches the heap nor fails. -/
theorem drExtractedIni_pureNF (encR : RK → Array Int) (encG : G → Array Int)
    (encSk : Sk → Array Int) (decE : Sk → CG.Exp) (rk : RK) :
    PureNF (drExtractedIni encR encG encSk decE rk) :=
  (pureNF_sample Sk).bind fun _ => pureNF_pure _

/-- The initialisation of `drExtractedSM` is its keyed initialisation at a uniform root key. -/
theorem drExtractedSM_init_eq (Dp : Type) [Inhabited Dp] [Doubleratchet.DoubleRatchetDeps Dp]
    (ptLen : Int) (encR : RK → Array Int) (encG : G → Array Int)
    (encSk : Sk → Array Int) (decE : Sk → CG.Exp) (encPt : Wd → Array Int)
    (encC : Ct → Array Int) (encAD : Ad → Array Int) (adOf : Wd → Ad) :
    (drExtractedSM Dp RK ptLen encR encG encSk decE encPt encC encAD adOf).init =
      SPComp.bind (SPComp.sample RK) (drExtractedIni encR encG encSk decE) := by
  simp only [drExtractedSM]
  exact SPComp.isPure_bind_comm_left _ _ _ (pureNF_sample Sk).1

end Ini

/-! ## The Signal stack over the extracted ratchet -/

section Stack

variable (Dp : Type) [Inhabited Dp] [Doubleratchet.DoubleRatchetDeps Dp]
  {S RK Sa Wd Ct Sk Ad G V : Type} [Field S] [Fintype S] [Nonempty S] [SampleableType G]
  [CG : CyclicGroup G] [Fintype RK] [Nonempty RK] [Inhabited RK] [DecidableEq RK]
  [Fintype Sa] [Nonempty Sa] [SampleableType Wd] [Fintype Sk] [Nonempty Sk] [SampleableType Ct]

/-- **The bound of the Signal stack over the extracted ratchet** at an environment `Z`: the gap
Diffie–Hellman bound of X3DH at the environment reduced through the ratchet layer, and, at the
environment `Z'` reduced through the simulator, over the keys `i` below the number of
activations of `Z'`, the sum over the `n` challenges `j` of the DDH advantages of
`ckaCorruptDDHRedOf decE ΔFS ΔPCS` at `smcCKARed` plus `4 c.δ` for the sampler certificate `c`
of the exponents, the PRF-PRNG advantages of the root KDF `R` at `smcRootRed` and the FS-AEAD
advantage of `F`, `D` at `smcFSRed`, at the wrapper adversary `toHdr (drHdrAD adOf)` of the
reduction `smHopRed i j Z'` with the answers encoded by `encG`, `encC` and `drEncLeak`, and the
probability that the key `i` is read twice. -/
noncomputable def signalExtractedBound (GX : DHGroup S G) (P : Finset PartyId)
    (R : PRGDef (RK × G) (RK × Sa)) (F : PRGDef Sa (Wd × Sa))
    (D : AEADDef Wd Ct (Ad × ((G × ℕ) × ℕ))) (ptLen : Int)
    (encR : RK → Array Int) (encG : G → Array Int) (encSk : Sk → Array Int) (decE : Sk → CG.Exp)
    (c : SamplerCert CG.Exp)
    (encS : Sa → Array Int) (encPt : Wd → Array Int) (encC : Ct → Array Int)
    (encAD : Ad → Array Int) (adOf : Wd → Ad)
    (Sch : Array Int →
      OracleAdv (SMQuery Wd) (SMSchemeAns (Array Int) (Array Int) DrLeak) V)
    (t n ΔFS ΔPCS : ℕ) (ζ : Type) (Z : Env (Strat ζ (OEv G) (HOut V ⊕ ROut S G RK)) ζ) :
    ℝ≥0∞ :=
  gdhBound GX P ((OProt.oracle (Q := OEv G) (A := OOut S G RK)).reduction
      ((Hybrid.seqCtxR (E := OEv G)
        (smCorruptLayer (drExtractedSM Dp RK ptLen encR encG encSk decE encPt encC encAD adOf)
          (drExtractedIni encR encG encSk decE) Sch t n ΔFS ΔPCS)
        (keyLayer_noFail fun k => (smSessView_pureNF
          (drExtractedIni_pureNF encR encG encSk decE) Sch t n ΔFS ΔPCS _ k).2)).reduceEnv Z)) +
    ∑ i ∈ Finset.range ((simSC (V := V) GX).reduceEnv (.inr .idle) Z).input.rounds,
      ((∑ j ∈ Finset.range n,
          (∑ b : Bool, (DDH_Advantage G (ckaCorruptDDHRedOf (G := G) decE ΔFS ΔPCS
              (smcCKARed R F D b (((smHopRed (drExtractedSM Dp RK ptLen encR encG encSk decE
                encPt encC encAD adOf) (drExtractedIni encR encG encSk decE) Sch t n ΔFS ΔPCS i
                j ((simSC GX).reduceEnv (.inr .idle) Z)).comap encG encC
                (drEncLeak encR encG encSk decE encS)).toHdr (drHdrAD adOf)))) + 4 * c.δ) +
            ∑ b : Bool, PRFPRNG_Advantage R (smcRootRed (dhCKAOf G decE) R F D ΔFS ΔPCS b
              (dhInitPOf G decE) (((smHopRed (drExtractedSM Dp RK ptLen encR encG encSk decE
                encPt encC encAD adOf) (drExtractedIni encR encG encSk decE) Sch t n ΔFS ΔPCS i
                j ((simSC GX).reduceEnv (.inr .idle) Z)).comap encG encC
                (drEncLeak encR encG encSk decE encS)).toHdr (drHdrAD adOf))) +
            FSAEAD_Corrupt_Advantage F D (smcFSRed (dhCKAOf G decE) R F D ΔFS ΔPCS
              (dhInitPOf G decE) (((smHopRed (drExtractedSM Dp RK ptLen encR encG encSk decE
                encPt encC encAD adOf) (drExtractedIni encR encG encSk decE) Sch t n ΔFS ΔPCS i
                j ((simSC GX).reduceEnv (.inr .idle) Z)).comap encG encC
                (drEncLeak encR encG encSk decE encS)).toHdr (drHdrAD adOf))))) +
        prBad (hyb (smRealView (drExtractedSM Dp RK ptLen encR encG encSk decE encPt encC encAD
              adOf) (drExtractedIni encR encG encSk decE) Sch t n ΔFS ΔPCS)
          (smIdealView (drExtractedSM Dp RK ptLen encR encG encSk decE encPt encC encAD adOf)
            (drExtractedIni encR encG encSk decE) Sch t n ΔFS ΔPCS) i)
          (reuse i) ((simSC GX).reduceEnv (.inr .idle) Z))

open CatCrypt.Crypto.Messaging.SignalStackShared (linkMemo) in
/-- **The bound of the Signal stack with one transcript per context over the extracted ratchet**
at an environment `Z`: the gap Diffie–Hellman bound of X3DH at the environment reduced through
the ratchet layer `smCorruptLayer₁`, `rounds / |RK|` for the collisions of fresh keys, and, at
the environment `Z₁` reduced through the simulator and the memo `linkMemo`, over the keys `i`
below the number of activations of `Z₁`, the sum over the `n` challenges `j` of the DDH
advantages of `ckaCorruptDDHRedOf decE ΔFS ΔPCS` at `smcCKARed` plus `4 c.δ` for the sampler
certificate `c` of the exponents, the PRF-PRNG advantages of the root KDF `R` at `smcRootRed` and
the FS-AEAD advantage of `F`, `D` at `smcFSRed`, at the wrapper adversary `toHdr (drHdrAD adOf)`
of the reduction `smHopRed i j Z₁` with the answers encoded by `encG`, `encC` and `drEncLeak`. -/
noncomputable def signalExtractedBound₁ (GX : DHGroup S G) (P : Finset PartyId)
    (R : PRGDef (RK × G) (RK × Sa)) (F : PRGDef Sa (Wd × Sa))
    (D : AEADDef Wd Ct (Ad × ((G × ℕ) × ℕ))) (ptLen : Int)
    (encR : RK → Array Int) (encG : G → Array Int) (encSk : Sk → Array Int) (decE : Sk → CG.Exp)
    (c : SamplerCert CG.Exp)
    (encS : Sa → Array Int) (encPt : Wd → Array Int) (encC : Ct → Array Int)
    (encAD : Ad → Array Int) (adOf : Wd → Ad)
    (Sch : Array Int →
      OracleAdv (SMQuery Wd) (SMSchemeAns (Array Int) (Array Int) DrLeak) V)
    (t n ΔFS ΔPCS : ℕ) (ζ : Type) (Z : Env (Strat ζ (OEv G) (HOut V ⊕ ROut S G RK)) ζ) :
    ℝ≥0∞ :=
  gdhBound GX P ((OProt.oracle (Q := OEv G) (A := OOut S G RK)).reduction
      ((smCorruptLayer₁ (AE := RAEv G) (R := ROut S G RK)
        (drExtractedSM Dp RK ptLen encR encG encSk decE encPt encC encAD adOf)
        (drExtractedIni encR encG encSk decE) (drExtractedIni_pureNF encR encG encSk decE) Sch t
        n ΔFS ΔPCS).reduceEnv Z)) +
    Z.input.rounds * (Fintype.card RK : ℝ≥0∞)⁻¹ +
    ∑ i ∈ Finset.range ((linkMemo (K := RK) (V := V)).reduceEnv
        ((simSC (V := V) GX).reduceEnv (.inr .idle) Z)).input.rounds,
      ∑ j ∈ Finset.range n,
        ((∑ b : Bool, (DDH_Advantage G (ckaCorruptDDHRedOf (G := G) decE ΔFS ΔPCS
            (smcCKARed R F D b (((smHopRed (drExtractedSM Dp RK ptLen encR encG encSk decE
              encPt encC encAD adOf) (drExtractedIni encR encG encSk decE) Sch t n ΔFS ΔPCS i
              j ((linkMemo (K := RK) (V := V)).reduceEnv
                ((simSC (V := V) GX).reduceEnv (.inr .idle) Z))).comap encG encC
              (drEncLeak encR encG encSk decE encS)).toHdr (drHdrAD adOf)))) + 4 * c.δ) +
          ∑ b : Bool, PRFPRNG_Advantage R (smcRootRed (dhCKAOf G decE) R F D ΔFS ΔPCS b
            (dhInitPOf G decE) (((smHopRed (drExtractedSM Dp RK ptLen encR encG encSk decE
              encPt encC encAD adOf) (drExtractedIni encR encG encSk decE) Sch t n ΔFS ΔPCS i
              j ((linkMemo (K := RK) (V := V)).reduceEnv
                ((simSC (V := V) GX).reduceEnv (.inr .idle) Z))).comap encG encC
              (drEncLeak encR encG encSk decE encS)).toHdr (drHdrAD adOf))) +
          FSAEAD_Corrupt_Advantage F D (smcFSRed (dhCKAOf G decE) R F D ΔFS ΔPCS
            (dhInitPOf G decE) (((smHopRed (drExtractedSM Dp RK ptLen encR encG encSk decE
              encPt encC encAD adOf) (drExtractedIni encR encG encSk decE) Sch t n ΔFS ΔPCS i
              j ((linkMemo (K := RK) (V := V)).reduceEnv
                ((simSC (V := V) GX).reduceEnv (.inr .idle) Z))).comap encG encC
              (drEncLeak encR encG encSk decE encS)).toHdr (drHdrAD adOf)))))

variable {R : PRGDef (RK × G) (RK × Sa)} {F : PRGDef Sa (Wd × Sa)}
  {D : AEADDef Wd Ct (Ad × ((G × ℕ) × ℕ))} {ptLen : Int} {encR : RK → Array Int}
  {encG : G → Array Int} {encSk : Sk → Array Int} {decE : Sk → CG.Exp} {encS : Sa → Array Int}
  {encW : Wd → Array Int} {encPt : Wd → Array Int} {encC : Ct → Array Int}
  {encAD : Ad → Array Int} {adOf : Wd → Ad}

omit [Nonempty S] in
/-- **The session link of the extracted X3DH.** Under the hom record `X3dhSquareHom` of `x3dh-hax`
at shared encodings `encG` of group elements and `encR` of session and root keys, over secrets
`Sx` with the encoding `encX` and the exponent map `decX`: for the initiator `a` of the session
`sid` with the peer `b`, the encoded secrets `ik`, `ek` of `Sx`, a bundle of the encoded public
keys `IKB`, `SPKB`, `OPKB` and the new ratchet secret key `y`, the session that
`Uninitialized_establish_alice` computes on the key of `X3dh.initiate` is at step `0` with the
state of the epoch opening `ratchet` at `y` of the extracted scheme from the initial state
`drInitState` whose root key is the encoding of the X3DH key
`H (aliceInp GX sid a b (decX ik) (decX ek) IKB SPKB OPKB)` of the square model and whose remote
public value is the encoded signed prekey `encG SPKB`, for any key pair `(sk₀, pk₀)` of the
initial state. -/
theorem signal_extracted_x3dh_session_link [X3dh.X3dhDeps] {Gh : Type} [Inhabited Gh]
    [Doubleratchet.DoubleRatchetGhost Gh] (GX : DHGroup S G)
    {Sx : Type} [Fintype Sx] [Nonempty Sx]
    {encCtx : SessionId × PartyId × PartyId → Array Int} {encX : Sx → Array Int}
    {decX : Sx → S} {H : Inp G → RK}
    (hX : X3dhSquareHom GX encCtx encX decX encG encR H) :
    ∀ (u : Doubleratchet.Uninitialized_T) (g : Gh) (sid : SessionId) (a b : PartyId)
      (ik ek : Sx) (IKB SPKB OPKB : G) (sig : Array Int) (y : Sk) (sk₀ pk₀ : Array Int),
      (X3dh.initiate (encCtx (sid, a, b)) (encX ik) (encX ek)
          (encG IKB, encG SPKB, encG OPKB, sig) true).map
          (fun o => (Doubleratchet.Uninitialized_establish_alice (D := Dp) u g o.1 (encG SPKB)
            (encSk y) (encG (CG.pow (decE y)))).1) =
        some (Doubleratchet.Session
          ((drExtractedSM Dp RK ptLen encR encG encSk decE encPt encC encAD adOf).ratchet
            (drInitState (encR (H (aliceInp GX sid a b (decX ik) (decX ek) IKB SPKB OPKB))) sk₀
              pk₀ (encG SPKB)) y).1 0) := by
  intro u g sid a b ik ek IKB SPKB OPKB sig y sk₀ pk₀
  rw [initiate_square_eq_some hX, Option.map_some,
    signal_session_extracted_drOpen u g _ _ _ _ _ _ sk₀ pk₀ _, initiate_square_enc hX]
  rfl

omit [Nonempty S] in
/-- **The Signal stack with one transcript per context over the store-free abstraction of the
extracted double ratchet realizes secure messaging with corruption of the key material
`drExpose`** (genuine UC).

*Ideal functionality.* `F_SM₁ (drExtractedSM …) (drExtractedIni …) Sch t n ΔFS ΔPCS`: the
transcript functionality `F_SC₁` over `F_AKE`, whose partners of a session completed without
exposure read one ideal view of the schedule `Sch` over the extracted scheme (ideal ciphertexts
for the challenge messages of the honest epoch `t`, the key material `drExpose` leaked in the
corruption windows of `ΔFS` and `ΔPCS` under a fresh root key), whose exposed sessions read the
real view under the adversary key once per context and key, and whose adversary port is that of
`F_AKE`.

*Real world.* The real X3DH protocol `x3dhReal GX` with the key derivation a lazily sampled
random function, behind the ratchet layer `smCorruptLayer₁` over the extracted scheme
`drExtractedSM`, which starts both parties at `drInitState` with the session key as root key and
runs the schedule against the oracles of the extracted state functions once per context
`(sid, initiator, responder)` and session key.

*Simulator.* `scSim GX`, the X3DH simulator over `F_SC`.

*Bound.* Under `DrHom` at the header encoding `drEncH encG`, with a sampler certificate `c` of
the image of the uniform key under `decE` against the uniform exponent, `2 ≤ ΔFS` and
`2 ≤ ΔPCS`, for every finite set of parties `P` and every environment `Z`, the distance is at
most `signalExtractedBound₁`: the gap Diffie–Hellman bound of X3DH, `rounds / |RK|`, and, over
the keys of the run and the challenges `j < n`, the DDH advantages of `ckaCorruptDDHRedOf` plus
`4 c.δ` and the PRF-PRNG and FS-AEAD advantages of explicit reductions of the header wrapper
adversaries. It has no term for a second read of a key. -/
theorem signal_stack_realizes_FSM_extracted₁ (GX : DHGroup S G) (P : Finset PartyId)
    (hD : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD (drEncH encG))
    (c : SamplerCert CG.Exp)
    (hμ : c.μ = (SDistr.uniform Sk).bind fun x => SDistr.pure (decE x))
    (hν : c.ν = SDistr.uniform CG.Exp)
    {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 2 ≤ ΔPCS)
    (Sch : Array Int →
      OracleAdv (SMQuery Wd) (SMSchemeAns (Array Int) (Array Int) DrLeak) V) (t n : ℕ) :
    RealizesSim ((smCorruptLayer₁ (AE := RAEv G) (R := ROut S G RK)
        (drExtractedSM Dp RK ptLen encR encG encSk decE encPt encC encAD adOf)
        (drExtractedIni encR encG encSk decE) (drExtractedIni_pureNF encR encG encSk decE) Sch t
        n ΔFS ΔPCS).withSub (x3dhReal (K := RK) GX))
      (F_SM₁ (drExtractedSM Dp RK ptLen encR encG encSk decE encPt encC encAD adOf)
        (drExtractedIni encR encG encSk decE) Sch t n ΔFS ΔPCS) (scSim GX)
      (signalExtractedBound₁ Dp GX P R F D ptLen encR encG encSk decE c encS encPt encC encAD
        adOf Sch t n ΔFS ΔPCS) := by
  intro ζ Z
  refine (signal_stack_realizes_FSM₁ GX P
    (drExtractedSM Dp RK ptLen encR encG encSk decE encPt encC encAD adOf)
    (drExtractedIni encR encG encSk decE) (drExtractedSM_init_eq Dp ptLen encR encG encSk decE
      encPt encC encAD adOf) (drExtractedIni_pureNF encR encG encSk decE) Sch t n ΔFS ΔPCS ζ
      Z).trans ?_
  simp only [fsmBound₁, signalExtractedBound₁]
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    drExtracted_corruptAdvantage_le_fsaead Dp hD c hμ hν hFS hPCS _)

omit [Nonempty S] in
/-- **The Signal stack with one transcript per context over the extracted ratchet and the model
X3DH, the extracted X3DH, and the session link.** Under the hom records `X3dhSquareHom` of
`x3dh-hax` and `DrHom` of `doubleratchet-hax` (at the header encoding `drEncH encG`) at shared
encodings `encG` of group elements and `encR` of session and root keys, the record
`X3dhSquareHom` over secrets `Sx` with the encoding `encX` and the exponent map `decX`, with
`decR` a left inverse of `encR`, with a sampler certificate `c` of the image of the uniform key
under `decE` against the uniform exponent, and with `2 ≤ ΔFS` and `2 ≤ ΔPCS`, the conjunction of
three statements, of which the first has a bound:

1. *The stack over the extracted ratchet with one transcript per context* (genuine UC). The ideal
   functionality is `F_SM₁ (drExtractedSM …) (drExtractedIni …) Sch t n ΔFS ΔPCS`, whose
   partners of a session completed without exposure read one ideal view of the schedule `Sch`
   over the extracted scheme in the corruption windows of `ΔFS` and `ΔPCS`; the real world is
   X3DH over `GX` with the key derivation a lazily sampled random function, behind the ratchet
   layer `smCorruptLayer₁` over the extracted scheme, which keys one view per context and session
   key; the simulator is `scSim GX`; the bound is `signalExtractedBound₁`, the gap Diffie–Hellman
   bound of X3DH, `rounds / |RK|`, and the DDH advantages of `ckaCorruptDDHRedOf` with `4 c.δ`
   and the PRF-PRNG and FS-AEAD advantages of explicit reductions, with no term for a second
   read of a key (`signal_stack_realizes_FSM_extracted₁`).
2. *The extracted X3DH.* The system of the game `extGame` over the extracted X3DH functions,
   with secrets drawn uniformly from `Sx`, is the system of the real game of
   `(x3dhAlg GX).comapKey decX` with the key derivation the fixed function `H`, with the group
   elements of its answers encoded by `encG` (`extSys_eq`). This clause is no bound for the
   extracted handshake.
3. *The session link.* For the initiator `a` of the session `sid` with the peer `b`, the
   encoded secrets `ik`, `ek` of `Sx`, a bundle of the encoded public keys `IKB`, `SPKB`, `OPKB`
   and the new ratchet secret key `y`, the session that `Uninitialized_establish_alice` computes
   on the key of `X3dh.initiate` is at step `0` with the state of the epoch opening `ratchet` at
   `y` of the extracted scheme from the initial state `drInitState` whose root key is the encoding
   of the X3DH key `H (aliceInp GX sid a b (decX ik) (decX ek) IKB SPKB OPKB)` of the square
   model and whose remote public value is the encoded signed prekey `encG SPKB`, for any key pair
   `(sk₀, pk₀)` of the initial state. -/
theorem signal_extracted_e2e₁ [X3dh.X3dhDeps] {Gh : Type} [Inhabited Gh]
    [Doubleratchet.DoubleRatchetGhost Gh] (GX : DHGroup S G) (P : Finset PartyId)
    {Sx : Type} [Fintype Sx] [Nonempty Sx]
    {encCtx : SessionId × PartyId × PartyId → Array Int} {encX : Sx → Array Int}
    {decX : Sx → S} {H : Inp G → RK} {decR : Array Int → RK}
    (hX : X3dhSquareHom GX encCtx encX decX encG encR H)
    (hD : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD (drEncH encG))
    (hR : ∀ k, decR (encR k) = k)
    (c : SamplerCert CG.Exp)
    (hμ : c.μ = (SDistr.uniform Sk).bind fun x => SDistr.pure (decE x))
    (hν : c.ν = SDistr.uniform CG.Exp)
    {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 2 ≤ ΔPCS)
    (Sch : Array Int →
      OracleAdv (SMQuery Wd) (SMSchemeAns (Array Int) (Array Int) DrLeak) V) (t n : ℕ) :
    RealizesSim ((smCorruptLayer₁ (AE := RAEv G) (R := ROut S G RK)
        (drExtractedSM Dp RK ptLen encR encG encSk decE encPt encC encAD adOf)
        (drExtractedIni encR encG encSk decE) (drExtractedIni_pureNF encR encG encSk decE) Sch t
        n ΔFS ΔPCS).withSub (x3dhReal (K := RK) GX))
      (F_SM₁ (drExtractedSM Dp RK ptLen encR encG encSk decE encPt encC encAD adOf)
        (drExtractedIni encR encG encSk decE) Sch t n ΔFS ΔPCS) (scSim GX)
      (signalExtractedBound₁ Dp GX P R F D ptLen encR encG encSk decE c encS encPt encC encAD
        adOf Sch t n ΔFS ΔPCS) ∧
    (OProt.oracle (Q := HEv ⊕ RAEv G) (A := HOut RK ⊕ ROut Sx (Array Int) RK)).sys
        (extGame encCtx encX encG decR) =
      (OProt.oracle (Q := HEv ⊕ RAEv G) (A := HOut RK ⊕ ROut Sx (Array Int) RK)).sys
        ((realGameK (fixedKDF H) ((x3dhAlg GX).comapKey decX)).mapOut
          (Sum.map id (ROut.mapW encG))) ∧
    ∀ (u : Doubleratchet.Uninitialized_T) (g : Gh) (sid : SessionId) (a b : PartyId)
      (ik ek : Sx) (IKB SPKB OPKB : G) (sig : Array Int) (y : Sk) (sk₀ pk₀ : Array Int),
      (X3dh.initiate (encCtx (sid, a, b)) (encX ik) (encX ek)
          (encG IKB, encG SPKB, encG OPKB, sig) true).map
          (fun o => (Doubleratchet.Uninitialized_establish_alice (D := Dp) u g o.1 (encG SPKB)
            (encSk y) (encG (CG.pow (decE y)))).1) =
        some (Doubleratchet.Session
          ((drExtractedSM Dp RK ptLen encR encG encSk decE encPt encC encAD adOf).ratchet
            (drInitState (encR (H (aliceInp GX sid a b (decX ik) (decX ek) IKB SPKB OPKB))) sk₀
              pk₀ (encG SPKB)) y).1 0) :=
  ⟨signal_stack_realizes_FSM_extracted₁ Dp GX P hD c hμ hν hFS hPCS Sch t n,
    extSys_eq hX hR, signal_extracted_x3dh_session_link Dp GX (adOf := adOf) hX⟩

end Stack

/-! ## Session views along a simulation of schemes -/

section SessView

variable {St St' Pub Pub' Rand W Ct Ct' Leak Leak' K V : Type} [Fintype Rand] [Nonempty Rand]
  {M' : SMScheme St' Pub' Rand W Ct' Leak'} {M : SMScheme St Pub Rand W Ct Leak}
  {ρ : St' → St → Prop} {encP : Pub → Pub'} {encC : Ct → Ct'} {encL : Leak → Leak'}
  {encI : St → St'}

/-- **The oracles of the multi-challenge game of simulating schemes are coupled.** From related
game states with the same number of answered challenges, each call of the oracle over `M'` is
coupled with the call over `M` along the same relation, with the answers of `M` encoded. -/
theorem smMulti_sim_step (h : M'.Sim M ρ encP encC encL encI) (ΔFS ΔPCS t n : ℕ)
    (mode : ℕ → Bool) (x' : SMSchemeSt St' Pub' × ℕ) (x : SMSchemeSt St Pub × ℕ)
    (hx : SMSchemeSt.Related ρ encP x'.1 x.1 ∧ x'.2 = x.2) (q : SMQuery W) :
    ∃ ν : PMF ((SMSchemeAns Pub Ct Leak × (SMSchemeSt St Pub × ℕ)) × (SMSchemeSt St' Pub' × ℕ)),
      ν.map Prod.fst = smMultiOracle M ΔFS ΔPCS t n mode x q ∧
      ν.map (fun z => (SMSchemeAns.map encP encC encL z.1.1, z.2)) =
        smMultiOracle M' ΔFS ΔPCS t n mode x' q ∧
      ∀ z ∈ ν.support, SMSchemeSt.Related ρ encP z.2.1 z.1.2.1 ∧ z.2.2 = z.1.2.2 := by
  rcases x' with ⟨s', c⟩
  rcases x with ⟨s, c₀⟩
  obtain ⟨hs, hc⟩ := hx
  dsimp only at hs hc
  subst c₀
  have hpair : SMSchemeSt.Related ρ encP (s', c).1 (s, c).1 ∧ (s', c).2 = (s, c).2 := ⟨hs, rfl⟩
  have lift : ∀ q : SMQuery W, ∃ ν : PMF ((SMSchemeAns Pub Ct Leak × (SMSchemeSt St Pub × ℕ)) ×
      (SMSchemeSt St' Pub' × ℕ)),
      ν.map Prod.fst = (smSchemeOracle M ΔFS ΔPCS t false s q).map (fun y => (y.1, (y.2, c))) ∧
      ν.map (fun z => (SMSchemeAns.map encP encC encL z.1.1, z.2)) =
        (smSchemeOracle M' ΔFS ΔPCS t false s' q).map (fun y => (y.1, (y.2, c))) ∧
      ∀ z ∈ ν.support, SMSchemeSt.Related ρ encP z.2.1 z.1.2.1 ∧ z.2.2 = z.1.2.2 := by
    intro q
    obtain ⟨ν, h1, h2, h3⟩ := smScheme_sim_step h ΔFS ΔPCS t false s' s hs q
    refine ⟨ν.map fun z => ((z.1.1, (z.1.2, c)), (z.2, c)), ?_, ?_, ?_⟩
    · rw [← h1, PMF.map_comp, PMF.map_comp]
      rfl
    · rw [← h2, PMF.map_comp, PMF.map_comp]
      rfl
    · intro z hz
      rw [PMF.support_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact ⟨h3 w hw, rfl⟩
  cases q with
  | ratchet p => exact lift _
  | recv p => exact lift _
  | send p m => exact lift _
  | corrupt p => exact lift _
  | chall p m =>
    simp only [smMultiOracle, hs.t]
    by_cases hcnd : c < n ∧ ckaSender (s.ck.t p) = p ∧ s.ck.t p = t
    · simp only [eq_true hcnd, ↓reduceIte]
      have hr := h.send _ _ m (hs.st p)
      cases h1 : M'.send (s'.ck.st p) m <;> cases h2 : M.send (s.ck.st p) m <;>
        rw [h1, h2] at hr <;> cases hr
      · exact coupling_pure _
          (fun (x' : SMSchemeSt St' Pub' × ℕ) (x : SMSchemeSt St Pub × ℕ) =>
            SMSchemeSt.Related ρ encP x'.1 x.1 ∧ x'.2 = x.2) _ _ _ hpair
      · rename_i y' y hy
        dsimp only
        have hμ : (if mode c then M'.idealCt else PMF.pure y'.2) =
            (if mode c then M.idealCt else PMF.pure y.2).map encC := by
          split_ifs
          · exact h.idealCt
          · rw [hy.2, PMF.pure_map]
        rw [hμ, PMF.bind_map, hs.done]
        exact coupling_bind (SMSchemeAns.map encP encC encL)
          (fun (x' : SMSchemeSt St' Pub' × ℕ) (x : SMSchemeSt St Pub × ℕ) =>
            SMSchemeSt.Related ρ encP x'.1 x.1 ∧ x'.2 = x.2) _
          (fun d => (SMSchemeAns.ct d, (s.upd p y.1 s.done, c + 1)))
          (fun _ => (s'.upd p y'.1 s.done, c + 1)) fun _ => ⟨hs.upd p hy.1 _, rfl⟩
    · simp only [eq_false hcnd, ↓reduceIte]
      exact coupling_pure _
        (fun (x' : SMSchemeSt St' Pub' × ℕ) (x : SMSchemeSt St Pub × ℕ) =>
          SMSchemeSt.Related ρ encP x'.1 x.1 ∧ x'.2 = x.2) _ _ _ hpair

/-- **Session views transfer along a simulation.** If `M'` simulates `M` and the keyed
initialisation `ini'` is the encoding of `ini`, the session view over `M'` under the schedule
`Sch` is the session view over `M` under `Sch` with the public values, ciphertexts and corruption
answers encoded. -/
theorem smSessView_sim (h : M'.Sim M ρ encP encC encL encI)
    (ini' : K → SPComp (Pub' × St' × St')) (ini : K → SPComp (Pub × St × St))
    (hini : ∀ k, ini' k =
      SPComp.bind (ini k) fun i => SPComp.pure (encP i.1, encI i.2.1, encI i.2.2))
    (Sch : Pub' → OracleAdv (SMQuery W) (SMSchemeAns Pub' Ct' Leak') V) (t n ΔFS ΔPCS : ℕ)
    (mode : ℕ → Bool) (k : K) :
    smSessView M' ini' Sch t n ΔFS ΔPCS mode k =
      smSessView M ini (fun T => (Sch (encP T)).mapQueryAnswer id
        (SMSchemeAns.map encP encC encL)) t n ΔFS ΔPCS mode k := by
  simp only [smSessView, hini, SPComp.bind_assoc, SPComp.pure_bind]
  refine congrArg _ (funext fun i => congrArg _ ?_)
  exact OracleAdv.run_map_fst_mapQueryAnswer_of_coupling _ _ _
    (fun x' x => SMSchemeSt.Related ρ encP x'.1 x.1 ∧ x'.2 = x.2)
    (fun x' x d hx => smMulti_sim_step h ΔFS ΔPCS t n mode x' x hx d) _ _ _
    ⟨SMSchemeSt.related_init h.init_rel i, rfl⟩

end SessView

/-! ## The Signal stack with the signed prekey over the extracted ratchet -/

section Pair

open CatCrypt.Crypto.AKE.X3DHSquarePrekey CatCrypt.Crypto.Messaging.SignalStackSMPrekey

variable (Dp : Type) [Inhabited Dp] [Doubleratchet.DoubleRatchetDeps Dp]
  {S RK Sa Wd Ct Sk Ad G V : Type} [Field S] [Fintype S] [Inhabited S] [SampleableType G]
  [CG : CyclicGroup G] [Fintype RK] [Nonempty RK] [Inhabited RK]
  [DecidableEq RK] [Fintype Sa] [Nonempty Sa] [SampleableType Wd] [Fintype Sk] [Nonempty Sk]
  [Inhabited Sk] [SampleableType Ct]

/-- **The prekey secret of X3DH and the secret key of the ratchet are one value** at the
encodings: for every X3DH secret `s`, the ratchet secret key `ι s` has the encoding `encX s` of
`s` and the public value `GX.pub s` of `s`. It is a fact about the encodings of the two
extractions. -/
structure SpkCompat (GX : DHGroup S G) (ι : S → Sk) (encX : S → Array Int)
    (encSk : Sk → Array Int) (decE : Sk → CG.Exp) : Prop where
  /-- The encodings of the two secrets agree. -/
  enc : ∀ s, encSk (ι s) = encX s
  /-- The public values of the two secrets agree. -/
  pub : ∀ s, CG.pow (decE (ι s)) = GX.pub s

/-- The schedule `Sch` against the gated extracted scheme as a schedule against the gated ACD
construction with headers: the public value and the answers encoded by `encG`, `encC` and
`drEncLeak` under `some`. -/
def drSchPair (encR : RK → Array Int) (encG : G → Array Int) (encSk : Sk → Array Int)
    (decE : Sk → CG.Exp) (encS : Sa → Array Int) (encC : Ct → Array Int)
    (Sch : Array Int →
      OracleAdv (SMQuery Wd) (SMSchemeAns (Array Int) (Array Int) (Option DrLeak)) V)
    (T : G) :
    OracleAdv (SMQuery Wd) (SMSchemeAns G Ct (Option (SMHdrSt (G × Sk) RK Sa G))) V :=
  (Sch (encG T)).mapQueryAnswer id
    (SMSchemeAns.map encG encC (Option.map (drEncLeak encR encG encSk decE encS)))

/-- **The bound of the Signal stack with the signed prekey over the extracted ratchet**: the
bound `fsmBoundPair` over the schemes of `signal_stack_realizes_FSM_acdHdr_prekey₁` at the schedule
`drSchPair … Sch` and the associated data `drHdrAD adOf`. It is the gap Diffie–Hellman bound of
the X3DH square with the datum at the environment reduced through `smPreViewHdr`, and per key of
the run the expectation over the chosen datum `x₀` of `smPairBoundAD` at `ι x₀` (PRF-PRNG,
FS-AEAD and DDH advantages of explicit reductions and `8 c.δ`) at the header wrappers of the
hybrid adversaries, and the probability that a key is read twice. -/
noncomputable def signalExtractedBoundPair (GX : DHGroup S G) (P : Finset PartyId)
    (decE : Sk → CG.Exp) (c : SamplerCert CG.Exp) (ι : S → Sk)
    (R : PRGDef (RK × G) (RK × Sa)) (F : PRGDef Sa (Wd × Sa))
    (D : AEADDef Wd Ct (Ad × ((G × ℕ) × ℕ))) (adOf : Wd → Ad)
    (encR : RK → Array Int) (encG : G → Array Int) (encSk : Sk → Array Int)
    (encS : Sa → Array Int) (encC : Ct → Array Int)
    (Sch : Array Int →
      OracleAdv (SMQuery Wd) (SMSchemeAns (Array Int) (Array Int) (Option DrLeak)) V)
    (t n ΔFS ΔPCS : ℕ) (ζ : Type) (Z : Env (Strat ζ (OEv G) (HOut V ⊕ ROut S G RK)) ζ) :
    ℝ≥0∞ :=
  fsmBoundPair GX P
    (fun x₀ => (acdHdrSM ((dhCKAOf G decE).atInit (dhPairInit decE (ι x₀))) R F D
      (drHdrAD adOf)).gateB)
    (fun k x₀ => gateIni (acdHdrIni (Sa := Sa)
      ((dhCKAOf G decE).atInit (dhPairInit decE (ι x₀)))) k)
    (fun x₀ A => smPairBoundAD decE c R F D ΔFS ΔPCS (ι x₀) (A.gateB.toHdr (drHdrAD adOf)))
    (drSchPair encR encG encSk decE encS encC Sch) t n ΔFS ΔPCS
    (smPreViewHdr decE id R F D (drHdrAD adOf) (drSchPair encR encG encSk decE encS encC Sch)
      t n ΔFS ΔPCS)
    (smPreViewHdr_noFail decE id R F D (drHdrAD adOf)
      (drSchPair encR encG encSk decE encS encC Sch) t n ΔFS ΔPCS) ζ Z

/-- **The bound of the Signal stack with the signed prekey over the extracted ratchet, with one
transcript per context**: the bound `fsmBoundPair₁` of `signal_stack_realizes_FSM_acdHdr_prekey₁`
at the schedule `drSchPair … Sch` and the associated data `drHdrAD adOf`. It is
`signalExtractedBoundPair` with `rounds / |RK|` in place of the probability that a key is read
twice. -/
noncomputable def signalExtractedBoundPair₁ (GX : DHGroup S G) (P : Finset PartyId)
    (decE : Sk → CG.Exp) (c : SamplerCert CG.Exp) (ι : S → Sk)
    (R : PRGDef (RK × G) (RK × Sa)) (F : PRGDef Sa (Wd × Sa))
    (D : AEADDef Wd Ct (Ad × ((G × ℕ) × ℕ))) (adOf : Wd → Ad)
    (encR : RK → Array Int) (encG : G → Array Int) (encSk : Sk → Array Int)
    (encS : Sa → Array Int) (encC : Ct → Array Int)
    (Sch : Array Int →
      OracleAdv (SMQuery Wd) (SMSchemeAns (Array Int) (Array Int) (Option DrLeak)) V)
    (t n ΔFS ΔPCS : ℕ) (ζ : Type) (Z : Env (Strat ζ (OEv G) (HOut V ⊕ ROut S G RK)) ζ) :
    ℝ≥0∞ :=
  fsmBoundPair₁ GX P
    (fun x₀ => (acdHdrSM ((dhCKAOf G decE).atInit (dhPairInit decE (ι x₀))) R F D
      (drHdrAD adOf)).gateB)
    (fun k x₀ => gateIni (acdHdrIni (Sa := Sa)
      ((dhCKAOf G decE).atInit (dhPairInit decE (ι x₀)))) k)
    (fun x₀ A => smPairBoundAD decE c R F D ΔFS ΔPCS (ι x₀) (A.gateB.toHdr (drHdrAD adOf)))
    (drSchPair encR encG encSk decE encS encC Sch) t n ΔFS ΔPCS
    (smPreViewHdr decE id R F D (drHdrAD adOf) (drSchPair encR encG encSk decE encS encC Sch)
      t n ΔFS ΔPCS)
    (smPreViewHdr_noFail decE id R F D (drHdrAD adOf)
      (drSchPair encR encG encSk decE encS encC Sch) t n ΔFS ΔPCS) ζ Z

/-- **The bound of the Signal stack with the signed prekey over the extracted ratchet, with one
transcript per context, for a set of bad data**: the bound `fsmBoundPairBad₁` of
`signal_stack_realizes_FSM_acdHdr_prekey_bad₁` at the schedule `drSchPair … Sch` and the
associated data `drHdrAD adOf`. It is the gap Diffie–Hellman bound of the X3DH square with the
datum, `prekeyBadBound Bad` at the number of activations of the environment, `rounds / |RK|`, and
per key of the run the expectation over the chosen datum `x₀` of `smPairBoundAD` at `ι x₀`
(PRF-PRNG, FS-AEAD and DDH advantages of explicit reductions and `8 c.δ`) at the header wrappers
of the hybrid adversaries. It has no term for a second read of a key. -/
noncomputable def signalExtractedBoundPairBad₁ (GX : DHGroup S G) (P : Finset PartyId)
    (Bad : S → Prop) [DecidablePred Bad]
    (decE : Sk → CG.Exp) (c : SamplerCert CG.Exp) (ι : S → Sk)
    (R : PRGDef (RK × G) (RK × Sa)) (F : PRGDef Sa (Wd × Sa))
    (D : AEADDef Wd Ct (Ad × ((G × ℕ) × ℕ))) (adOf : Wd → Ad)
    (encR : RK → Array Int) (encG : G → Array Int) (encSk : Sk → Array Int)
    (encS : Sa → Array Int) (encC : Ct → Array Int)
    (Sch : Array Int →
      OracleAdv (SMQuery Wd) (SMSchemeAns (Array Int) (Array Int) (Option DrLeak)) V)
    (t n ΔFS ΔPCS : ℕ) (ζ : Type) (Z : Env (Strat ζ (OEv G) (HOut V ⊕ ROut S G RK)) ζ) :
    ℝ≥0∞ :=
  fsmBoundPairBad₁ GX P Bad
    (fun x₀ => (acdHdrSM ((dhCKAOf G decE).atInit (dhPairInit decE (ι x₀))) R F D
      (drHdrAD adOf)).gateB)
    (fun k x₀ => gateIni (acdHdrIni (Sa := Sa)
      ((dhCKAOf G decE).atInit (dhPairInit decE (ι x₀)))) k)
    (gateIni_acdHdrIni_pureNF decE ι)
    (fun x₀ A => smPairBoundAD decE c R F D ΔFS ΔPCS (ι x₀) (A.gateB.toHdr (drHdrAD adOf)))
    (drSchPair encR encG encSk decE encS encC Sch) t n ΔFS ΔPCS
    (smPreViewHdr decE id R F D (drHdrAD adOf) (drSchPair encR encG encSk decE encS encC Sch)
      t n ΔFS ΔPCS)
    (smPreViewHdr_noFail decE id R F D (drHdrAD adOf)
      (drSchPair encR encG encSk decE encS encC Sch) t n ΔFS ΔPCS) ζ Z

variable {R : PRGDef (RK × G) (RK × Sa)} {F : PRGDef Sa (Wd × Sa)}
  {D : AEADDef Wd Ct (Ad × ((G × ℕ) × ℕ))} {ptLen : Int} {encR : RK → Array Int}
  {encG : G → Array Int} {encSk : Sk → Array Int} {decE : Sk → CG.Exp} {encS : Sa → Array Int}
  {encW : Wd → Array Int} {encPt : Wd → Array Int} {encC : Ct → Array Int}
  {encAD : Ad → Array Int} {adOf : Wd → Ad}

omit [SampleableType G] [Fintype RK] [Nonempty RK] [Inhabited RK]
  [DecidableEq RK] [Fintype Sa] [Nonempty Sa] in
/-- The keyed initialisation of the gated extracted ratchet at the pair of `y` is the encoding
of that of the gated ACD construction with headers. -/
theorem gateIni_drExtractedIniPair (y : Sk) (k : RK) :
    gateIni (fun rk => drExtractedIniPair encR encG encSk decE rk y) k =
      SPComp.bind (gateIni (acdHdrIni (Sa := Sa) ((dhCKAOf G decE).atInit (dhPairInit decE y)))
          k)
        fun i => SPComp.pure (encG i.1, (drEncInit encR encG encSk decE encS i.2.1.1, i.2.1.2),
          (drEncInit encR encG encSk decE encS i.2.2.1, i.2.2.2)) := by
  simp only [gateIni, acdHdrIni, CKADef.atInit, drExtractedIniPair, SPComp.pure_bind]
  rfl

omit [SampleableType G] [Fintype RK] [Nonempty RK] [Inhabited RK] [DecidableEq RK] [Fintype Sa]
  [Nonempty Sa] in
/-- The keyed initialisation of the gated extracted ratchet at the pair of `y` neither touches
the heap nor fails. -/
theorem gateIni_drExtractedIniPair_pureNF (encS : Sa → Array Int) (y : Sk) (k : RK) :
    PureNF (gateIni (fun rk => drExtractedIniPair encR encG encSk decE rk y) k) := by
  rw [gateIni_drExtractedIniPair (encS := encS)]
  exact (((pureNF_pure _).bind fun _ => pureNF_pure _).bind fun _ => pureNF_pure _).bind
    fun _ => pureNF_pure _

omit [Field S] [Fintype S] [Inhabited S] [SampleableType G] [Inhabited RK] [DecidableEq RK]
  [Fintype Sa] [Nonempty Sa] in
/-- The real views of the extracted stack with the datum are those of the gated ACD
construction with headers under the encoded schedule. -/
theorem smRealViewK_drExtractedPair
    (hD : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD (drEncH encG))
    (ι : S → Sk)
    (Sch : Array Int →
      OracleAdv (SMQuery Wd) (SMSchemeAns (Array Int) (Array Int) (Option DrLeak)) V)
    (t n ΔFS ΔPCS : ℕ) (p : RK × S) :
    smRealViewK (fun s => (drExtractedSMPair Dp RK ptLen encR encG encSk decE encPt encC encAD
          adOf (ι s)).gateB)
        (fun k s => gateIni (fun rk => drExtractedIniPair encR encG encSk decE rk (ι s)) k)
        Sch t n ΔFS ΔPCS p =
      smRealViewK
        (fun x₀ => (acdHdrSM ((dhCKAOf G decE).atInit (dhPairInit decE (ι x₀))) R F D
          (drHdrAD adOf)).gateB)
        (fun k x₀ => gateIni (acdHdrIni (Sa := Sa)
          ((dhCKAOf G decE).atInit (dhPairInit decE (ι x₀)))) k)
        (drSchPair encR encG encSk decE encS encC Sch) t n ΔFS ΔPCS p :=
  smSessView_sim (drExtracted_sim_pair Dp hD (ι p.2)) _ _
    (fun k => gateIni_drExtractedIniPair _ k) Sch t n ΔFS ΔPCS _ p.1

omit [Field S] [Fintype S] [Inhabited S] [SampleableType G] [Inhabited RK] [DecidableEq RK]
  [Fintype Sa] [Nonempty Sa] in
/-- The ideal views of the extracted stack with the datum are those of the gated ACD
construction with headers under the encoded schedule. -/
theorem smIdealViewK_drExtractedPair
    (hD : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD (drEncH encG))
    (ι : S → Sk)
    (Sch : Array Int →
      OracleAdv (SMQuery Wd) (SMSchemeAns (Array Int) (Array Int) (Option DrLeak)) V)
    (t n ΔFS ΔPCS : ℕ) (x₀ : S) :
    smIdealViewK (fun s => (drExtractedSMPair Dp RK ptLen encR encG encSk decE encPt encC encAD
          adOf (ι s)).gateB)
        (fun k s => gateIni (fun rk => drExtractedIniPair encR encG encSk decE rk (ι s)) k)
        Sch t n ΔFS ΔPCS x₀ =
      smIdealViewK
        (fun x₀ => (acdHdrSM ((dhCKAOf G decE).atInit (dhPairInit decE (ι x₀))) R F D
          (drHdrAD adOf)).gateB)
        (fun k x₀ => gateIni (acdHdrIni (Sa := Sa)
          ((dhCKAOf G decE).atInit (dhPairInit decE (ι x₀)))) k)
        (drSchPair encR encG encSk decE encS encC Sch) t n ΔFS ΔPCS x₀ := by
  simp only [smIdealViewK, smIdealView]
  exact congrArg _ (funext fun k => smSessView_sim (drExtracted_sim_pair Dp hD (ι x₀)) _ _
    (fun k => gateIni_drExtractedIniPair _ k) Sch t n ΔFS ΔPCS _ k)

/-- **The extracted end-to-end statement with the signed prekey and one transcript per
context.** Under the hom records `X3dhSquareHom` of `x3dh-hax` and `DrHom` of `doubleratchet-hax`
(at the header encoding `drEncH encG`) at shared encodings `encG` of group elements and `encR` of
session and root keys, with `X3dhSquareHom` at the secrets `S` (`decX = id`, which excludes
X25519, where no clamped scalar has the neutral element as public key), with `decR` a left
inverse of `encR`, the compatibility `SpkCompat` of the X3DH prekey secret and the ratchet secret
key along `ι`, a sampler certificate `c` of the exponents, and `2 ≤ ΔFS`, `2 ≤ ΔPCS`, the
conjunction of four statements, of which the first has a bound:

1. *The stack with the prekey over the gated extracted ratchet* (genuine UC). The ideal
   functionality is `F_SMK₁` at the schemes `(drExtractedSMPair … (ι x₀)).gateB` keyed through
   `drExtractedIniPair`: the functionality over `F_AKEK` with the prekey datum whose completed
   sessions have the ideal view of the schedule `Sch` over the gated extracted scheme at the
   signed-prekey pair of their datum, one view per context. The real world is X3DH with the datum
   `x3dhRealPair GX` followed by the ratchet layer `smCorruptLayerK₁` over the gated extracted
   scheme, whose initiator starts with the responder's signed prekey as remote public value and
   whose responder starts with the signed prekey pair. The simulator is
   `chanSim (simProtPair GX) x3dhFwd`. The bound is `signalExtractedBoundPair₁`, which has
   `rounds / |RK|` in place of the probability that a key is read twice.
2. *The extracted X3DH.* The system of `extGame` is the system of the real game of
   `(x3dhAlg GX).comapKey id` at `fixedKDF H` with the group elements of its answers encoded by
   `encG` (`extSys_eq`).
3. *The initiator's session.* The session of `Uninitialized_establish_alice` on the key of
   `X3dh.initiate` is at step `0` with the state of the epoch opening `ratchet` from
   `drInitState` at the encoded X3DH key and the encoded signed prekey, as in
   `signal_extracted_e2e₁`.
4. *The responder's state.* The state of `ratchet_init_bob` on the key of `X3dh.respond` with
   the signed-prekey secret `s` and the key pair `(encX s, encG (GX.pub s))`, with its remote
   public value set to `encG (GX.pub s)`, is the responder state `drPairBob` of
   `drExtractedIniPair` at the root key `H (bobInp …)` and `y = ι s`. -/
theorem signal_extracted_e2e_prekey₁ [X3dh.X3dhDeps] {Gh : Type} [Inhabited Gh]
    [Doubleratchet.DoubleRatchetGhost Gh] (GX : DHGroup S G) (P : Finset PartyId)
    {encCtx : SessionId × PartyId × PartyId → Array Int} {encX : S → Array Int}
    {H : Inp G → RK} {decR : Array Int → RK}
    (hX : X3dhSquareHom GX encCtx encX id encG encR H)
    (hD : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD (drEncH encG))
    (hR : ∀ k, decR (encR k) = k)
    (ι : S → Sk) (hι : SpkCompat GX ι encX encSk decE) (c : SamplerCert CG.Exp)
    (hμ : c.μ = (SDistr.uniform Sk).bind fun x => SDistr.pure (decE x))
    (hν : c.ν = SDistr.uniform CG.Exp)
    {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 2 ≤ ΔPCS)
    (Sch : Array Int →
      OracleAdv (SMQuery Wd) (SMSchemeAns (Array Int) (Array Int) (Option DrLeak)) V)
    (t n : ℕ) :
    RealizesSim ((smCorruptLayerK₁ (AE := RAEv G) (R := ROut S G RK)
        (fun s => (drExtractedSMPair Dp RK ptLen encR encG encSk decE encPt encC encAD adOf
          (ι s)).gateB)
        (fun k s => gateIni (fun rk => drExtractedIniPair encR encG encSk decE rk (ι s)) k)
        (fun k s => gateIni_drExtractedIniPair_pureNF encS (ι s) k)
        Sch t n ΔFS ΔPCS).withSub
        (x3dhRealPair (K := RK) GX))
      (F_SMK₁ (fun s => (drExtractedSMPair Dp RK ptLen encR encG encSk decE encPt encC encAD adOf
          (ι s)).gateB)
        (fun k s => gateIni (fun rk => drExtractedIniPair encR encG encSk decE rk (ι s)) k)
        Sch t n ΔFS ΔPCS)
      (chanSim (simProtPair (K := RK) GX) x3dhFwd)
      (signalExtractedBoundPair₁ GX P decE c ι R F D adOf encR encG encSk encS encC Sch t n ΔFS
        ΔPCS) ∧
    (OProt.oracle (Q := HEv ⊕ RAEv G) (A := HOut RK ⊕ ROut S (Array Int) RK)).sys
        (extGame encCtx encX encG decR) =
      (OProt.oracle (Q := HEv ⊕ RAEv G) (A := HOut RK ⊕ ROut S (Array Int) RK)).sys
        ((realGameK (fixedKDF H) ((x3dhAlg GX).comapKey id)).mapOut
          (Sum.map id (ROut.mapW encG))) ∧
    (∀ (u : Doubleratchet.Uninitialized_T) (g : Gh) (sid : SessionId) (a b : PartyId)
      (ik ek : S) (IKB SPKB OPKB : G) (sig : Array Int) (y : Sk) (sk₀ pk₀ : Array Int),
      (X3dh.initiate (encCtx (sid, a, b)) (encX ik) (encX ek)
          (encG IKB, encG SPKB, encG OPKB, sig) true).map
          (fun o => (Doubleratchet.Uninitialized_establish_alice (D := Dp) u g o.1 (encG SPKB)
            (encSk y) (encG (CG.pow (decE y)))).1) =
        some (Doubleratchet.Session
          ((drExtractedSM Dp RK ptLen encR encG encSk decE encPt encC encAD adOf).ratchet
            (drInitState (encR (H (aliceInp GX sid a b ik ek IKB SPKB OPKB))) sk₀ pk₀
              (encG SPKB)) y).1 0)) ∧
    ∀ (sid : SessionId) (a b : PartyId) (ik s opk : S) (IKA E : G) (opk_id : Array Int),
      (X3dh.respond (encCtx (sid, a, b)) (encX ik) (encX s) (encX opk)
          (encG IKA, encG E, opk_id) true).map
          (fun k => let x := Doubleratchet.ratchet_init_bob k (encX s) (encG (GX.pub s))
            (x.1, x.2.1, some (encG (GX.pub s)), x.2.2.2)) =
        some (drPairBob encR encG encSk decE (H (bobInp GX sid a b IKA E ik s opk)) (ι s)) := by
  refine ⟨?_, extSys_eq hX hR, ?_, ?_⟩
  · have hL : smCorruptLayerK₁ (AE := RAEv G) (R := ROut S G RK)
        (fun s => (drExtractedSMPair Dp RK ptLen encR encG encSk decE encPt encC encAD adOf
          (ι s)).gateB)
        (fun k s => gateIni (fun rk => drExtractedIniPair encR encG encSk decE rk (ι s)) k)
        (fun k s => gateIni_drExtractedIniPair_pureNF encS (ι s) k)
        Sch t n ΔFS ΔPCS =
        smCorruptLayerK₁ (AE := RAEv G) (R := ROut S G RK)
          (fun x₀ => (acdHdrSM ((dhCKAOf G decE).atInit (dhPairInit decE (ι x₀))) R F D
            (drHdrAD adOf)).gateB)
          (fun k x₀ => gateIni (acdHdrIni (Sa := Sa)
            ((dhCKAOf G decE).atInit (dhPairInit decE (ι x₀)))) k)
          (gateIni_acdHdrIni_pureNF decE ι)
          (drSchPair encR encG encSk decE encS encC Sch) t n ΔFS ΔPCS := by
      simp only [smCorruptLayerK₁]
      congr 1
      exact funext fun p => smRealViewK_drExtractedPair Dp hD ι Sch t n ΔFS ΔPCS p
    have hF : F_SMK₁
        (fun s => (drExtractedSMPair Dp RK ptLen encR encG encSk decE encPt encC encAD adOf
          (ι s)).gateB)
        (fun k s => gateIni (fun rk => drExtractedIniPair encR encG encSk decE rk (ι s)) k)
        Sch t n ΔFS ΔPCS =
        F_SMK₁
          (fun x₀ => (acdHdrSM ((dhCKAOf G decE).atInit (dhPairInit decE (ι x₀))) R F D
            (drHdrAD adOf)).gateB)
          (fun k x₀ => gateIni (acdHdrIni (Sa := Sa)
            ((dhCKAOf G decE).atInit (dhPairInit decE (ι x₀)))) k)
          (drSchPair encR encG encSk decE encS encC Sch) t n ΔFS ΔPCS := by
      simp only [F_SMK₁]
      rw [funext fun p => smRealViewK_drExtractedPair (adOf := adOf) Dp hD ι Sch t n ΔFS ΔPCS p,
        funext fun x₀ => smIdealViewK_drExtractedPair (adOf := adOf) Dp hD ι Sch t n ΔFS ΔPCS
          x₀]
    have key := signal_stack_realizes_FSM_acdHdr_prekey₁ (t := t) (n := n) (RK := RK) (Sa := Sa)
      (V := V) GX P decE c hμ hν ι id (fun x => hι.pub x) R F D (drHdrAD adOf)
      (drSchPair encR encG encSk decE encS encC Sch) hFS hPCS
    rw [hL, hF]
    exact key
  · intro u g sid a b ik ek IKB SPKB OPKB sig y sk₀ pk₀
    rw [initiate_square_eq_some hX, Option.map_some,
      signal_session_extracted_drOpen u g _ _ _ _ _ _ sk₀ pk₀ _, initiate_square_enc hX]
    rfl
  · intro sid a b ik s opk IKA E opk_id
    rw [respond_square_eq_some hX, Option.map_some, respond_square_enc hX]
    simp only [drPairBob, drInitState, Doubleratchet.ratchet_init_bob, hι.enc, hι.pub]
    rfl

/-- **The prekey secret of X3DH and the secret key of the ratchet have one public value outside
a set of bad data**: for every X3DH secret `x ∉ Bad`, the ratchet secret key `ι x` has the
public value `GX.pub x`. At X25519, `Bad` is the set of exponents that are no public value of a
clamped key, and `ι` chooses a preimage elsewhere. -/
structure SpkCompatOff (GX : DHGroup S G) (ι : S → Sk) (decE : Sk → CG.Exp) (Bad : S → Prop) :
    Prop where
  /-- The public values of the two secrets agree outside `Bad`. -/
  pub : ∀ x, ¬ Bad x → CG.pow (decE (ι x)) = GX.pub x

omit [Fintype S] [Inhabited S] [SampleableType G] [Fintype RK] [Nonempty RK]
  [Inhabited RK] [DecidableEq RK] [Fintype Sa] [Nonempty Sa] [SampleableType Wd] [Fintype Sk]
  [Nonempty Sk] [Inhabited Sk] [SampleableType Ct] in
/-- **The responder's state on extracted secrets.** For the secrets `ik`, `s`, `opk` of `Sx` and
every ratchet secret key `y` with the encoding `encX s` and the public value `GX.pub (decX s)`,
the state of `ratchet_init_bob` on the key of `X3dh.respond` with the key pair
`(encX s, encG (GX.pub (decX s)))`, with its remote public value set to `encG (GX.pub (decX s))`,
is the responder state `drPairBob` at the root key `H (bobInp …)` of the square model and `y`. -/
theorem respond_drPairBob_of [X3dh.X3dhDeps] (GX : DHGroup S G) {Sx : Type}
    {encCtx : SessionId × PartyId × PartyId → Array Int} {encX : Sx → Array Int}
    {decX : Sx → S} {H : Inp G → RK} (hX : X3dhSquareHom GX encCtx encX decX encG encR H)
    (sid : SessionId) (a b : PartyId) (ik s opk : Sx) (IKA E : G) (opk_id : Array Int) (y : Sk)
    (hy : encSk y = encX s) (hp : CG.pow (decE y) = GX.pub (decX s)) :
    (X3dh.respond (encCtx (sid, a, b)) (encX ik) (encX s) (encX opk)
        (encG IKA, encG E, opk_id) true).map
        (fun k => let x := Doubleratchet.ratchet_init_bob k (encX s) (encG (GX.pub (decX s)))
          (x.1, x.2.1, some (encG (GX.pub (decX s))), x.2.2.2)) =
      some (drPairBob encR encG encSk decE (H (bobInp GX sid a b IKA E (decX ik) (decX s)
        (decX opk))) y) := by
  rw [respond_square_eq_some hX, Option.map_some, respond_square_enc hX]
  simp only [drPairBob, drInitState, Doubleratchet.ratchet_init_bob, hy, hp]
  rfl

omit [Fintype S] [Inhabited S] [SampleableType G] [Fintype RK] [Nonempty RK]
  [Inhabited RK] [DecidableEq RK] [Fintype Sa] [Nonempty Sa] [SampleableType Wd] [Fintype Sk]
  [Nonempty Sk] [Inhabited Sk] [SampleableType Ct] in
/-- **The responder clause of `signal_extracted_e2e_prekey₁` from `respond_drPairBob_of`**: at
`Sx = S`, `decX = id` and `y = ι s`, with the two fields of `SpkCompat`. -/
theorem respond_drPairBob_spk [X3dh.X3dhDeps] (GX : DHGroup S G)
    {encCtx : SessionId × PartyId × PartyId → Array Int} {encX : S → Array Int}
    {H : Inp G → RK} (hX : X3dhSquareHom GX encCtx encX id encG encR H)
    (ι : S → Sk) (hι : SpkCompat GX ι encX encSk decE)
    (sid : SessionId) (a b : PartyId) (ik s opk : S) (IKA E : G) (opk_id : Array Int) :
    (X3dh.respond (encCtx (sid, a, b)) (encX ik) (encX s) (encX opk)
        (encG IKA, encG E, opk_id) true).map
        (fun k => let x := Doubleratchet.ratchet_init_bob k (encX s) (encG (GX.pub s))
          (x.1, x.2.1, some (encG (GX.pub s)), x.2.2.2)) =
      some (drPairBob encR encG encSk decE (H (bobInp GX sid a b IKA E ik s opk)) (ι s)) :=
  respond_drPairBob_of GX hX sid a b ik s opk IKA E opk_id (ι s) (hι.enc s) (hι.pub s)

/-- **The extracted end-to-end statement with the signed prekey and one transcript per context,
at secrets without a decoding** (at X25519). Under the hom records `X3dhSquareHom` over secrets
`Sx` with the encoding `encX` and the exponent map `decX`, and `DrHom` at the header encoding
`drEncH encG`, with `decR` a left inverse of `encR`, the compatibility `SpkCompatOff` of the X3DH
prekey secret and the ratchet secret key along `ι` outside a set `Bad` of data, a sampler
certificate `c` of the exponents, and `2 ≤ ΔFS`, `2 ≤ ΔPCS`, the conjunction of four statements,
of which the first has a bound:

1. *The stack with the prekey over the gated extracted ratchet with one transcript per context*
   (genuine UC). The ideal functionality is `F_SMK₁` over the gated extracted schemes at the
   prekey pair `ι x₀`, whose partners of a session completed without exposure read one ideal
   view; the real world is X3DH with the datum behind `smCorruptLayerK₁`; the simulator is
   `chanSim (simProtPair GX) x3dhFwd`; the bound is `signalExtractedBoundPairBad₁`: the gap
   Diffie–Hellman bound, `prekeyBadBound Bad`, `rounds / |RK|`, and PRF-PRNG, FS-AEAD and DDH
   advantages of explicit reductions with `8 c.δ`, for `2 ≤ ΔFS` and `2 ≤ ΔPCS`.
2. *The extracted X3DH* (`extSys_eq`), no bound for the extracted handshake.
3. *The initiator's session* (`signal_extracted_x3dh_session_link`), at the secrets `ik`, `ek`
   of `Sx`.
4. *The responder's state* (`respond_drPairBob_of`). For secrets `ik`, `s`, `opk` of `Sx` and every
   ratchet secret key `y` with `encSk y = encX s` and `g ^ decE y = GX.pub (decX s)`, the state of
   `ratchet_init_bob` on the key of `X3dh.respond` is `drPairBob` at `H (bobInp …)` and `y`. -/
theorem signal_extracted_e2e_prekey_off₁ [X3dh.X3dhDeps] {Gh : Type} [Inhabited Gh]
    [Doubleratchet.DoubleRatchetGhost Gh] (GX : DHGroup S G) (P : Finset PartyId)
    (Bad : S → Prop) [DecidablePred Bad] {Sx : Type} [Fintype Sx] [Nonempty Sx]
    {encCtx : SessionId × PartyId × PartyId → Array Int} {encX : Sx → Array Int}
    {decX : Sx → S} {H : Inp G → RK} {decR : Array Int → RK}
    (hX : X3dhSquareHom GX encCtx encX decX encG encR H)
    (hD : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD (drEncH encG))
    (hR : ∀ k, decR (encR k) = k)
    (ι : S → Sk) (hι : SpkCompatOff GX ι decE Bad) (c : SamplerCert CG.Exp)
    (hμ : c.μ = (SDistr.uniform Sk).bind fun x => SDistr.pure (decE x))
    (hν : c.ν = SDistr.uniform CG.Exp)
    {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 2 ≤ ΔPCS)
    (Sch : Array Int →
      OracleAdv (SMQuery Wd) (SMSchemeAns (Array Int) (Array Int) (Option DrLeak)) V)
    (t n : ℕ) :
    RealizesSim ((smCorruptLayerK₁ (AE := RAEv G) (R := ROut S G RK)
        (fun s => (drExtractedSMPair Dp RK ptLen encR encG encSk decE encPt encC encAD adOf
          (ι s)).gateB)
        (fun k s => gateIni (fun rk => drExtractedIniPair encR encG encSk decE rk (ι s)) k)
        (fun k s => gateIni_drExtractedIniPair_pureNF encS (ι s) k)
        Sch t n ΔFS ΔPCS).withSub
        (x3dhRealPair (K := RK) GX))
      (F_SMK₁ (fun s => (drExtractedSMPair Dp RK ptLen encR encG encSk decE encPt encC encAD adOf
          (ι s)).gateB)
        (fun k s => gateIni (fun rk => drExtractedIniPair encR encG encSk decE rk (ι s)) k)
        Sch t n ΔFS ΔPCS)
      (chanSim (simProtPair (K := RK) GX) x3dhFwd)
      (signalExtractedBoundPairBad₁ GX P Bad decE c ι R F D adOf encR encG encSk encS encC Sch t n
        ΔFS ΔPCS) ∧
    (OProt.oracle (Q := HEv ⊕ RAEv G) (A := HOut RK ⊕ ROut Sx (Array Int) RK)).sys
        (extGame encCtx encX encG decR) =
      (OProt.oracle (Q := HEv ⊕ RAEv G) (A := HOut RK ⊕ ROut Sx (Array Int) RK)).sys
        ((realGameK (fixedKDF H) ((x3dhAlg GX).comapKey decX)).mapOut
          (Sum.map id (ROut.mapW encG))) ∧
    (∀ (u : Doubleratchet.Uninitialized_T) (g : Gh) (sid : SessionId) (a b : PartyId)
      (ik ek : Sx) (IKB SPKB OPKB : G) (sig : Array Int) (y : Sk) (sk₀ pk₀ : Array Int),
      (X3dh.initiate (encCtx (sid, a, b)) (encX ik) (encX ek)
          (encG IKB, encG SPKB, encG OPKB, sig) true).map
          (fun o => (Doubleratchet.Uninitialized_establish_alice (D := Dp) u g o.1 (encG SPKB)
            (encSk y) (encG (CG.pow (decE y)))).1) =
        some (Doubleratchet.Session
          ((drExtractedSM Dp RK ptLen encR encG encSk decE encPt encC encAD adOf).ratchet
            (drInitState (encR (H (aliceInp GX sid a b (decX ik) (decX ek) IKB SPKB OPKB)))
              sk₀ pk₀ (encG SPKB)) y).1 0)) ∧
    ∀ (sid : SessionId) (a b : PartyId) (ik s opk : Sx) (IKA E : G) (opk_id : Array Int)
      (y : Sk), encSk y = encX s → CG.pow (decE y) = GX.pub (decX s) →
      (X3dh.respond (encCtx (sid, a, b)) (encX ik) (encX s) (encX opk)
          (encG IKA, encG E, opk_id) true).map
          (fun k => let x := Doubleratchet.ratchet_init_bob k (encX s) (encG (GX.pub (decX s)))
            (x.1, x.2.1, some (encG (GX.pub (decX s))), x.2.2.2)) =
        some (drPairBob encR encG encSk decE
          (H (bobInp GX sid a b IKA E (decX ik) (decX s) (decX opk))) y) := by
  refine ⟨?_, extSys_eq hX hR, signal_extracted_x3dh_session_link Dp GX (adOf := adOf) hX,
    fun sid a b ik s opk IKA E opk_id y hy hp =>
    respond_drPairBob_of GX hX sid a b ik s opk IKA E opk_id y hy hp⟩
  have hL : smCorruptLayerK₁ (AE := RAEv G) (R := ROut S G RK)
      (fun s => (drExtractedSMPair Dp RK ptLen encR encG encSk decE encPt encC encAD adOf
        (ι s)).gateB)
      (fun k s => gateIni (fun rk => drExtractedIniPair encR encG encSk decE rk (ι s)) k)
      (fun k s => gateIni_drExtractedIniPair_pureNF encS (ι s) k)
      Sch t n ΔFS ΔPCS =
      smCorruptLayerK₁ (AE := RAEv G) (R := ROut S G RK)
        (fun x₀ => (acdHdrSM ((dhCKAOf G decE).atInit (dhPairInit decE (ι x₀))) R F D
          (drHdrAD adOf)).gateB)
        (fun k x₀ => gateIni (acdHdrIni (Sa := Sa)
          ((dhCKAOf G decE).atInit (dhPairInit decE (ι x₀)))) k)
        (gateIni_acdHdrIni_pureNF decE ι)
        (drSchPair encR encG encSk decE encS encC Sch) t n ΔFS ΔPCS := by
    simp only [smCorruptLayerK₁]
    congr 1
    exact funext fun p => smRealViewK_drExtractedPair Dp hD ι Sch t n ΔFS ΔPCS p
  have hF : F_SMK₁
      (fun s => (drExtractedSMPair Dp RK ptLen encR encG encSk decE encPt encC encAD adOf
        (ι s)).gateB)
      (fun k s => gateIni (fun rk => drExtractedIniPair encR encG encSk decE rk (ι s)) k)
      Sch t n ΔFS ΔPCS =
      F_SMK₁
        (fun x₀ => (acdHdrSM ((dhCKAOf G decE).atInit (dhPairInit decE (ι x₀))) R F D
          (drHdrAD adOf)).gateB)
        (fun k x₀ => gateIni (acdHdrIni (Sa := Sa)
          ((dhCKAOf G decE).atInit (dhPairInit decE (ι x₀)))) k)
        (drSchPair encR encG encSk decE encS encC Sch) t n ΔFS ΔPCS := by
    simp only [F_SMK₁]
    rw [funext fun p => smRealViewK_drExtractedPair (adOf := adOf) Dp hD ι Sch t n ΔFS ΔPCS p,
      funext fun x₀ => smIdealViewK_drExtractedPair (adOf := adOf) Dp hD ι Sch t n ΔFS ΔPCS
        x₀]
  have key := signal_stack_realizes_FSM_acdHdr_prekey_bad₁ (t := t) (n := n) (RK := RK)
    (Sa := Sa) (V := V) GX P Bad decE c hμ hν ι id (fun x hx => hι.pub x hx) R F D
    (drHdrAD adOf) (drSchPair encR encG encSk decE encS encC Sch) hFS hPCS
  rw [hL, hF]
  exact key

end Pair

end CatCrypt.Crypto.Signal.EndToEnd
