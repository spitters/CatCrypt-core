/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.FSAEADOneTime
public import CatCryptCore.Crypto.Signal.EndToEndPrim

/-!
# The Signal stack over the extracted ratchet from PRG and one-time encryption security

`signalExtractedBoundPrim₁` bounds the AEAD term of each key by `AEAD_CCA_Advantage`, the
advantage of a game with decryption queries. A deployed message encryption has a bound only for
one encryption and no decryption query (`deployed_aead_advantage_le`). The bound
`signalExtractedBoundOneTime₁` below has, in the place of the CCA term, the one-time advantage
`AEAD_OneTime_Advantage` of `fsCorrOneTimeRed F D`, as in `fsaead_corrupt_advantage_le_oneTime`;
the PRG terms and the other terms are those of `signalExtractedBoundPrim₁`.

## Main results

* `signalExtractedBoundOneTime₁` — the bound of the Signal stack over the extracted ratchet, with
  the FS-AEAD terms replaced by PRG and one-time encryption terms
* `signalExtractedBound₁_le_oneTime₁` — `signalExtractedBound₁` is at most
  `signalExtractedBoundOneTime₁`
* `signal_stack_realizes_FSM_extracted_oneTime₁` — the Signal stack over the extracted ratchet
  realizes `F_SM₁` with the bound `signalExtractedBoundOneTime₁`
-/

set_option autoImplicit false

@[expose] public section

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

section Stack

attribute [local instance high] CyclicGroup.finG

variable (Dp : Type) [Inhabited Dp] [Doubleratchet.DoubleRatchetDeps Dp]
  {S RK Sa Wd Ct Sk Ad G V : Type} [Field S] [Fintype S] [Nonempty S] [SampleableType G]
  [CG : CyclicGroup G] [Fintype RK] [Nonempty RK] [Inhabited RK] [DecidableEq RK]
  [Fintype Sa] [Nonempty Sa] [SampleableType Wd] [Fintype Sk] [Nonempty Sk] [SampleableType Ct]
  [DecidableEq Ad]

open CatCrypt.Crypto.Messaging.SignalStackShared (linkMemo) in
omit [DecidableEq Ad] in
/-- **The bound of the Signal stack with one transcript per context over the extracted ratchet
from PRG and one-time encryption security** at an environment `Z`: the bound
`signalExtractedBound₁` with the FS-AEAD term of each key `i` and challenge `j` replaced by the
PRG advantages of `F` at `fsCorrPRGRed F D b k` for the positions `k < q` and both challenge
bits `b`, and the one-time advantage `AEAD_OneTime_Advantage` of `D` at `fsCorrOneTimeRed F D`,
both at the FS-AEAD reduction `smcFSRed` of the header wrapper adversary `toHdr (drHdrAD adOf)` of
the encoded reduction `smHopRed i j Z₁`, where `Z₁` is the environment reduced through the
simulator and the memo `linkMemo`. -/
noncomputable def signalExtractedBoundOneTime₁ (GX : DHGroup S G) (P : Finset PartyId)
    (R : PRGDef (RK × G) (RK × Sa)) (F : PRGDef Sa (Wd × Sa))
    (D : AEADDef Wd Ct (Ad × ((G × ℕ) × ℕ))) (ptLen : Int)
    (encR : RK → Array Int) (encG : G → Array Int) (encSk : Sk → Array Int) (decE : Sk → CG.Exp)
    (c : SamplerCert CG.Exp)
    (encS : Sa → Array Int) (encPt : Wd → Array Int) (encC : Ct → Array Int)
    (encAD : Ad → Array Int) (adOf : Wd → Ad)
    (Sch : Array Int →
      OracleAdv (SMQuery Wd) (SMSchemeAns (Array Int) (Array Int) DrLeak) V)
    (t n ΔFS ΔPCS q : ℕ) (ζ : Type) (Z : Env (Strat ζ (OEv G) (HOut V ⊕ ROut S G RK)) ζ) :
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
          (∑ k ∈ Finset.range q, PRG_Advantage F (fsCorrPRGRed F D false k
              (smcFSRed (dhCKAOf G decE) R F D ΔFS ΔPCS (dhInitPOf G decE)
                (((smHopRed (drExtractedSM Dp RK ptLen encR encG encSk decE encPt encC encAD
                  adOf) (drExtractedIni encR encG encSk decE) Sch t n ΔFS ΔPCS i j
                  ((linkMemo (K := RK) (V := V)).reduceEnv
                    ((simSC (V := V) GX).reduceEnv (.inr .idle) Z))).comap encG encC
                  (drEncLeak encR encG encSk decE encS)).toHdr (drHdrAD adOf)))) +
            ∑ k ∈ Finset.range q, PRG_Advantage F (fsCorrPRGRed F D true k
              (smcFSRed (dhCKAOf G decE) R F D ΔFS ΔPCS (dhInitPOf G decE)
                (((smHopRed (drExtractedSM Dp RK ptLen encR encG encSk decE encPt encC encAD
                  adOf) (drExtractedIni encR encG encSk decE) Sch t n ΔFS ΔPCS i j
                  ((linkMemo (K := RK) (V := V)).reduceEnv
                    ((simSC (V := V) GX).reduceEnv (.inr .idle) Z))).comap encG encC
                  (drEncLeak encR encG encSk decE encS)).toHdr (drHdrAD adOf)))) +
            AEAD_OneTime_Advantage D (fsCorrOneTimeRed F D
              (smcFSRed (dhCKAOf G decE) R F D ΔFS ΔPCS (dhInitPOf G decE)
                (((smHopRed (drExtractedSM Dp RK ptLen encR encG encSk decE encPt encC encAD
                  adOf) (drExtractedIni encR encG encSk decE) Sch t n ΔFS ΔPCS i j
                  ((linkMemo (K := RK) (V := V)).reduceEnv
                    ((simSC (V := V) GX).reduceEnv (.inr .idle) Z))).comap encG encC
                  (drEncLeak encR encG encSk decE encS)).toHdr (drHdrAD adOf)))))))

omit [Nonempty S] [DecidableEq Ad] in
/-- **The FS-AEAD terms of the Signal stack with one transcript per context from PRG and
one-time encryption security.** For a schedule `Sch` with at most `q` queries on every public
value, `signalExtractedBound₁` is at most `signalExtractedBoundOneTime₁` at every environment.
The AEAD term needs no decryption oracle: the last hop of the FS-AEAD game asks one encryption
(`fsaead_corrupt_advantage_le_oneTime`). -/
theorem signalExtractedBound₁_le_oneTime₁ (GX : DHGroup S G) (P : Finset PartyId)
    (R : PRGDef (RK × G) (RK × Sa)) (F : PRGDef Sa (Wd × Sa))
    (D : AEADDef Wd Ct (Ad × ((G × ℕ) × ℕ))) (ptLen : Int)
    (encR : RK → Array Int) (encG : G → Array Int) (encSk : Sk → Array Int) (decE : Sk → CG.Exp)
    (c : SamplerCert CG.Exp)
    (encS : Sa → Array Int) (encPt : Wd → Array Int) (encC : Ct → Array Int)
    (encAD : Ad → Array Int) (adOf : Wd → Ad)
    (Sch : Array Int →
      OracleAdv (SMQuery Wd) (SMSchemeAns (Array Int) (Array Int) DrLeak) V)
    (t n ΔFS ΔPCS q : ℕ) (hSch : ∀ T, (Sch T).IsQueryBound q) (ζ : Type)
    (Z : Env (Strat ζ (OEv G) (HOut V ⊕ ROut S G RK)) ζ) :
    signalExtractedBound₁ Dp GX P R F D ptLen encR encG encSk decE c encS encPt encC encAD adOf
        Sch t n ΔFS ΔPCS ζ Z ≤
      signalExtractedBoundOneTime₁ Dp GX P R F D ptLen encR encG encSk decE c encS encPt encC encAD
        adOf Sch t n ΔFS ΔPCS q ζ Z := by
  unfold signalExtractedBound₁ signalExtractedBoundOneTime₁
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have hQ := smHopRed_play_isQueryBound
    (drExtractedSM Dp RK ptLen encR encG encSk decE encPt encC encAD adOf)
    (drExtractedIni encR encG encSk decE) Sch t n ΔFS ΔPCS i j
    ((SignalStackShared.linkMemo (K := RK) (V := V)).reduceEnv
      ((simSC (V := V) GX).reduceEnv (.inr .idle) Z)) hSch
  have hQ' := SMSchemeAdv.comap_play_isQueryBound (encP := encG) (encC := encC)
    (encL := drEncLeak encR encG encSk decE encS) hQ
  have hB := smcFSRed_isQueryBoundBy (dhCKAOf G decE) R F D ΔFS ΔPCS (dhInitPOf G decE) _ q
    (SMSchemeAdv.toHdr_play_isQueryBound (drHdrAD adOf) hQ')
  have h := fsaead_corrupt_advantage_le_oneTime F D q _ hB
  exact add_le_add_right h _

variable {R : PRGDef (RK × G) (RK × Sa)} {F : PRGDef Sa (Wd × Sa)}
  {D : AEADDef Wd Ct (Ad × ((G × ℕ) × ℕ))} {ptLen : Int} {encR : RK → Array Int}
  {encG : G → Array Int} {encSk : Sk → Array Int} {decE : Sk → CG.Exp} {encS : Sa → Array Int}
  {encW : Wd → Array Int} {encPt : Wd → Array Int} {encC : Ct → Array Int}
  {encAD : Ad → Array Int} {adOf : Wd → Ad}

omit [Nonempty S] [DecidableEq Ad] in
/-- **The Signal stack with one transcript per context over the store-free abstraction of the
extracted double ratchet realizes secure messaging with corruption of the key material
`drExpose`, from PRG and one-time encryption security** (genuine UC).

*Ideal functionality, real world, simulator.* Those of `signal_stack_realizes_FSM_extracted₁`:
`F_SM₁ (drExtractedSM …) (drExtractedIni …) Sch t n ΔFS ΔPCS`, X3DH over `GX` behind the ratchet
layer `smCorruptLayer₁` over the extracted scheme, and `scSim GX`.

*Bound.* Under `DrHom` at the header encoding `drEncH encG`, with a sampler certificate `c` of the
image of the uniform key under `decE` against the uniform exponent, with `2 ≤ ΔFS` and
`2 ≤ ΔPCS`, for a schedule `Sch` with at most `q` queries on every public value,
`signalExtractedBoundOneTime₁`: the gap Diffie–Hellman bound of X3DH, `rounds / |RK|`, and, over the
keys of the run and the challenges `j < n`, the DDH advantages of `ckaCorruptDDHRedOf` plus
`4 c.δ`, the PRF-PRNG advantages of the root KDF, the PRG advantages of the chain PRG `F` at `q`
hybrid positions and the one-time advantage of `D`, all at explicit reductions of the header wrapper
adversaries. It has no term for a second read of a key. -/
theorem signal_stack_realizes_FSM_extracted_oneTime₁ (GX : DHGroup S G) (P : Finset PartyId)
    (hD : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD (drEncH encG))
    (c : SamplerCert CG.Exp)
    (hμ : c.μ = (SDistr.uniform Sk).bind fun x => SDistr.pure (decE x))
    (hν : c.ν = SDistr.uniform CG.Exp)
    {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 2 ≤ ΔPCS)
    (Sch : Array Int →
      OracleAdv (SMQuery Wd) (SMSchemeAns (Array Int) (Array Int) DrLeak) V) (t n q : ℕ)
    (hSch : ∀ T, (Sch T).IsQueryBound q) :
    RealizesSim ((smCorruptLayer₁ (AE := RAEv G) (R := ROut S G RK)
        (drExtractedSM Dp RK ptLen encR encG encSk decE encPt encC encAD adOf)
        (drExtractedIni encR encG encSk decE) (drExtractedIni_pureNF encR encG encSk decE) Sch t
        n ΔFS ΔPCS).withSub (x3dhReal (K := RK) GX))
      (F_SM₁ (drExtractedSM Dp RK ptLen encR encG encSk decE encPt encC encAD adOf)
        (drExtractedIni encR encG encSk decE) Sch t n ΔFS ΔPCS) (scSim GX)
      (signalExtractedBoundOneTime₁ Dp GX P R F D ptLen encR encG encSk decE c encS encPt encC
        encAD adOf Sch t n ΔFS ΔPCS q) := by
  intro ζ Z
  exact (signal_stack_realizes_FSM_extracted₁ Dp GX P hD c hμ hν hFS hPCS Sch t n ζ Z).trans
    (signalExtractedBound₁_le_oneTime₁ Dp GX P R F D ptLen encR encG encSk decE c encS encPt encC
      encAD adOf Sch t n ΔFS ΔPCS q hSch ζ Z)

end Stack

end CatCrypt.Crypto.Signal.EndToEnd
