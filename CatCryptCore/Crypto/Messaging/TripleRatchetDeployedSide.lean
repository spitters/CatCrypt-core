/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SMIDHdrSide
public import CatCryptCore.Crypto.Messaging.TripleRatchetPQXDH

/-!
# The deployed Triple Ratchet over the ACD construction with a sidecar

`tripleRatchetDeployedSide C R G D₀ F P maxSkip maxStored` is the header-aware ACD construction
with a sidecar `acdIDHdrSideSM` (`SMIDHdrSide.lean`) at the salted AEAD `saltedAEAD D₀ F` and
the associated-data layout `deployedSideAD`: the salt of the sidecar, then the sidecar header with
the associated data of the message, then the ACD header. The sidecar state and the salt are
carried in the party state and the message key, so the word type `W` carries no encoding of the
sidecar header or the salt, and the bound holds for every sidecar.

## Main definitions

* `deployedSideAD`: the associated data of the AEAD of the deployed Triple Ratchet.
* `tripleRatchetDeployedSide`: the deployed Triple Ratchet over `acdIDHdrSideSM`.
* `tripleRatchetDeployedSideIni`: its keyed initialisation.

## Main results

* `tripleRatchetDeployedSide_idAdvantage_le_prim`: immediate decryption from integrity, CKA,
  PRF-PRNG, PRG, dual-PRF and AEAD security.
* `tripleRatchetDeployedSide_init_eq`: the initialisation is the keyed initialisation at a
  uniform root key.
* `pqxdh_tripleRatchetDeployedSide_realizes_FSM`: PQXDH followed by the deployed Triple Ratchet
  realizes `F_SM`.
* `pqxdh_tripleRatchetDeployedSide_realizes_FSM₁`: the same with one transcript per context:
  `F_SM₁` behind the ratchet layer `smCorruptLayer₁`, with the bound `pqxdhFsmBound₁`.

## References

* E. Kret, R. Schmidt, *The PQXDH Key Agreement Protocol*, Signal specification, 2023.
* Y. Dodis, D. Jost, S. Katsumata, T. Prest, R. Schmidt, *Triple Ratchet: A Bandwidth Efficient
  Hybrid-Secure Signal Protocol*, ePrint 2025/078.
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.Messaging.SignalStackUC CatCrypt.Crypto.Messaging.SignalStackSM
open CatCrypt.Crypto.Messaging.SignalStackPQXDH (pqFwd)
open CatCrypt.Crypto.AKE.PQXDHSquare (pqxdhReal simProt PAEv POut)
open CatCrypt.Crypto.KEM.Games (Scheme)
open CatCrypt.Crypto.PAKE.CPaceSquare (PureNF pureNF_pure)
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open scoped ENNReal

variable {Sc Msg Key Rand RK Sa W Ct PSt PHdr S Kt : Type}

/-- **The associated data of the deployed Triple Ratchet**: for the associated data `a` of the
message and the ACD header, sidecar header and salt `x`, the salt paired with the sidecar header,
the associated data and the ACD header. -/
def deployedSideAD (a : W) (x : ACDHdr Msg × PHdr × S) : S × ((PHdr × W) × ACDHdr Msg) :=
  (x.2.2, ((x.2.1, a), x.1))

variable [Inhabited Msg] [DecidableEq Msg] [Fintype Rand] [Nonempty Rand] [SampleableType W]
  [SampleableType Ct] [Fintype RK] [Nonempty RK]

/-- **The deployed Triple Ratchet over the construction with a sidecar**: `acdIDHdrSideSM` at
the salted AEAD `saltedAEAD D₀ F`, the layout `deployedSideAD`, the public value `id` and the
skip check `ACDIDSt.recvSkipOk maxSkip maxStored`. -/
noncomputable def tripleRatchetDeployedSide (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa))
    (D₀ : AEADDef W Ct ((PHdr × W) × ACDHdr Msg) Kt) (F : Kt → S → Kt)
    (P : SidecarDef PSt PHdr S) (maxSkip maxStored : ℕ) :
    SMIDScheme (ACDIDSt Sc RK Sa Msg Kt × PSt) (Msg × ℕ) Rand W Ct
      (ACDIDLeak Sc RK Sa Msg Kt × PSt) (ACDHdr Msg × PHdr) (Kt × S) :=
  acdIDHdrSideSM C R G (saltedAEAD D₀ F) deployedSideAD P id
    (ACDIDSt.recvSkipOk maxSkip maxStored) maxSkip maxStored

section Prim

variable [Fintype Key] [Nonempty Key] [Fintype Sa] [Nonempty Sa] [DecidableEq RK]
  [DecidableEq Key] [DecidableEq W] [DecidableEq Ct] [DecidableEq PHdr] [DecidableEq S]
  [SampleableType Kt]

/-- **Immediate decryption of the deployed Triple Ratchet from the primitives.** For a CKA
correct along `J` with a sound explicit-randomness sending algorithm, `2 ≤ ΔFS`, `1 ≤ ΔPCS`,
every sidecar `P` and an adversary `A` whose interactions ask at most `q` queries, the advantage
against `tripleRatchetDeployedSide` is at most its integrity advantage, the CKA and PRF-PRNG
advantages of `smcCKARed` and `smcRootRed`, the PRG advantages of `fsCorrPRGRed` for `i < q` and
both bits, the left dual-PRF advantage of `F` against `saltedPRFRed D₀ Z` and the sum over
`j < q` of the AEAD advantages of `D₀` against `saltedAEADRed D₀ Z j`, where `Z` is the AEAD
reduction `fsCorrAEADRed` of `smcFSRed` at the reduction `acdIDSideRed A`. -/
theorem tripleRatchetDeployedSide_idAdvantage_le_prim (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (hS : CKACoins.Sound C) {J : Sc → Sc → Prop} (hJ : CKACorrect C J)
    (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2) (R : PRGDef (RK × Key) (RK × Sa))
    (G : PRGDef Sa (Kt × Sa)) (D₀ : AEADDef W Ct ((PHdr × W) × ACDHdr Msg) Kt)
    (F : Kt → S → Kt) (P : SidecarDef PSt PHdr S) (maxSkip maxStored : ℕ) {ΔFS ΔPCS : ℕ}
    (hFS : 2 ≤ ΔFS) (hPCS : 1 ≤ ΔPCS)
    (A : SMIDAdv (Msg × ℕ) W (ACDHdr Msg × PHdr) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt)) (q : ℕ)
    (hA : ∀ t T, (A.play t T).IsQueryBound q) :
    (tripleRatchetDeployedSide C R G D₀ F P maxSkip maxStored).idAdvantage ΔFS ΔPCS A ≤
      (tripleRatchetDeployedSide C R G D₀ F P maxSkip maxStored).intAdvantage ΔFS ΔPCS A +
        (∑ b : Bool, CKA_Corrupt_Advantage C ΔFS ΔPCS (smcCKARed R G (saltedAEAD D₀ F) b
            (acdIDSideRed G deployedSideAD P maxSkip maxStored ΔFS ΔPCS A)) +
          ∑ b : Bool, PRFPRNG_Advantage R (smcRootRed C R G (saltedAEAD D₀ F) ΔFS ΔPCS b initP
            (acdIDSideRed G deployedSideAD P maxSkip maxStored ΔFS ΔPCS A)) +
          (∑ i ∈ Finset.range q, PRG_Advantage G (fsCorrPRGRed G (saltedAEAD D₀ F) false i
              (smcFSRed C R G (saltedAEAD D₀ F) ΔFS ΔPCS initP
                (acdIDSideRed G deployedSideAD P maxSkip maxStored ΔFS ΔPCS A))) +
            ∑ i ∈ Finset.range q, PRG_Advantage G (fsCorrPRGRed G (saltedAEAD D₀ F) true i
              (smcFSRed C R G (saltedAEAD D₀ F) ΔFS ΔPCS initP
                (acdIDSideRed G deployedSideAD P maxSkip maxStored ΔFS ΔPCS A))) +
            (DualPRF_Left_Advantage F (saltedPRFRed D₀ (fsCorrAEADRed G (saltedAEAD D₀ F)
                (smcFSRed C R G (saltedAEAD D₀ F) ΔFS ΔPCS initP
                  (acdIDSideRed G deployedSideAD P maxSkip maxStored ΔFS ΔPCS A)))) +
              ∑ j ∈ Finset.range q, AEAD_CCA_Advantage D₀ (saltedAEADRed D₀
                (fsCorrAEADRed G (saltedAEAD D₀ F)
                  (smcFSRed C R G (saltedAEAD D₀ F) ΔFS ΔPCS initP
                    (acdIDSideRed G deployedSideAD P maxSkip maxStored ΔFS ΔPCS A))) j)))) :=
  acdIDHdrSideSM_idAdvantage_le_salt C hS hJ initP hinit hJi R G D₀ F deployedSideAD P maxSkip
    maxStored hFS hPCS A q hA

end Prim

/-- **The keyed initialisation of the deployed Triple Ratchet**: the keyed initialisation
`acdIni C rk` of the ACD construction, with the parties extended by the public value of the
initialisation at position `0`, empty bookkeeping and the initial states of the sidecar `P`. -/
noncomputable def tripleRatchetDeployedSideIni (C : CKADef Sc Msg Key)
    (P : SidecarDef PSt PHdr S) (rk : RK) :
    SPComp ((Msg × ℕ) × (ACDIDSt Sc RK Sa Msg Kt × PSt) × (ACDIDSt Sc RK Sa Msg Kt × PSt)) :=
  SPComp.bind (acdIni (Sa := Sa) C rk) fun i =>
    SPComp.pure ((i.1, 0), (⟨i.2.1, (i.1, 0), 0, 0, 0, 0, [], []⟩, P.init.1),
      (⟨i.2.2, (i.1, 0), 0, 0, 0, 0, [], []⟩, P.init.2))

omit [Inhabited Msg] [DecidableEq Msg] [Fintype Rand] [Nonempty Rand] [SampleableType W]
  [SampleableType Ct] [Fintype RK] [Nonempty RK] in
/-- The keyed initialisation of the deployed Triple Ratchet neither touches the heap nor fails
for a CKA initialisation that neither touches the heap nor fails. -/
theorem tripleRatchetDeployedSideIni_pureNF {C : CKADef Sc Msg Key} (hC : PureNF C.init)
    (P : SidecarDef PSt PHdr S) (rk : RK) :
    PureNF (tripleRatchetDeployedSideIni (Sa := Sa) (Kt := Kt) C P rk) :=
  (acdIni_pureNF hC rk).bind fun _ => pureNF_pure _

omit [Fintype Rand] [Nonempty Rand] in
/-- The initialisation of the deployed Triple Ratchet is its keyed initialisation at a uniform
root key, for a CKA initialisation that does not touch the heap. -/
theorem tripleRatchetDeployedSide_init_eq (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa))
    (D₀ : AEADDef W Ct ((PHdr × W) × ACDHdr Msg) Kt) (F : Kt → S → Kt)
    (P : SidecarDef PSt PHdr S) (maxSkip maxStored : ℕ) (hC : SPComp.IsPure C.init) :
    (tripleRatchetDeployedSide C R G D₀ F P maxSkip maxStored).init =
      SPComp.bind (SPComp.sample RK) (tripleRatchetDeployedSideIni (Sa := Sa) (Kt := Kt) C P) := by
  simp only [tripleRatchetDeployedSide, acdIDHdrSideSM]
  refine (SPComp.isPure_bind_comm_left _ _ _ hC).trans (congrArg _ (funext fun rk => ?_))
  simp only [tripleRatchetDeployedSideIni, acdIni, SPComp.bind_assoc, SPComp.pure_bind, id]

variable {Sf Wg PKp SKp SSp Cp V : Type} [Field Sf] [Fintype Sf] [SampleableType Wg]
  [Inhabited RK] [DecidableEq SSp]

/-- **PQXDH followed by the deployed Triple Ratchet over the construction with a sidecar realizes
secure messaging with corruption** (genuine UC): `pqxdh_realizes_FSM` at the in-order scheme of
`tripleRatchetDeployedSide` keyed through `tripleRatchetDeployedSideIni`, for a CKA whose
initialisation neither touches the heap nor fails.

*Ideal functionality.* `F_SM` over the in-order scheme of `tripleRatchetDeployedSide` keyed
through `tripleRatchetDeployedSideIni C P`.

*Real world.* The real PQXDH protocol `pqxdhReal KP Gd` followed by the ratchet layer over the
deployed Triple Ratchet, with the PQXDH session key as the first root key.

*Simulator.* `chanSim (simProt KP Gd) pqFwd`, the PQXDH channel simulator.

*Bound.* `pqxdhFsmBound` at the deployed Triple Ratchet: the gap Diffie–Hellman bound of the
PQXDH square, and per key of the run the corruption advantages of the in-order scheme of
`tripleRatchetDeployedSide` at the reductions `smHopRed i j` and the probability that the key is
read twice. -/
theorem pqxdh_tripleRatchetDeployedSide_realizes_FSM (KP : Scheme PKp SKp SSp Cp)
    (Gd : DHGroup Sf Wg) (N : Finset PartyId) (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (hC : PureNF C.init) (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa))
    (D₀ : AEADDef W Ct ((PHdr × W) × ACDHdr Msg) Kt) (F : Kt → S → Kt)
    (P : SidecarDef PSt PHdr S) (maxSkip maxStored : ℕ)
    (Sch : (Msg × ℕ) → OracleAdv (SMQuery W)
      (SMSchemeAns (Msg × ℕ) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt)) V)
    (t n ΔFS ΔPCS : ℕ) :
    RealizesSim ((pqxdhReal (K := RK) KP Gd).seq
        (smCorruptLayer (tripleRatchetDeployedSide C R G D₀ F P maxSkip maxStored).toSMScheme
          (tripleRatchetDeployedSideIni (Sa := Sa) (Kt := Kt) C P) Sch t n ΔFS ΔPCS))
      (F_SM (tripleRatchetDeployedSide C R G D₀ F P maxSkip maxStored).toSMScheme
        (tripleRatchetDeployedSideIni (Sa := Sa) (Kt := Kt) C P) Sch t n ΔFS ΔPCS)
      (chanSim (simProt KP Gd) pqFwd)
      (pqxdhFsmBound KP Gd N
        (tripleRatchetDeployedSide C R G D₀ F P maxSkip maxStored).toSMScheme
        (tripleRatchetDeployedSideIni (Sa := Sa) (Kt := Kt) C P)
        (tripleRatchetDeployedSideIni_pureNF hC P) Sch t n ΔFS ΔPCS) :=
  pqxdh_realizes_FSM KP Gd N _ _
    (tripleRatchetDeployedSide_init_eq C R G D₀ F P maxSkip maxStored hC.1)
    (tripleRatchetDeployedSideIni_pureNF hC P) Sch t n ΔFS ΔPCS

/-- **PQXDH behind the deployed Triple Ratchet over the construction with a sidecar, with one
transcript per context, realizes secure messaging with corruption** (genuine UC):
`pqxdh_realizes_FSM₁` at the in-order scheme of `tripleRatchetDeployedSide` keyed through
`tripleRatchetDeployedSideIni`, for a CKA whose initialisation neither touches the heap nor fails.

*Ideal functionality.* `F_SM₁` over the in-order scheme of `tripleRatchetDeployedSide` keyed
through `tripleRatchetDeployedSideIni C P`.

*Real world.* The real PQXDH protocol `pqxdhReal KP Gd` behind the ratchet layer
`smCorruptLayer₁` over the deployed Triple Ratchet, with the PQXDH session key as the first root
key, one view per context and session key.

*Simulator.* `chanSim (simProt KP Gd) pqFwd`, the PQXDH channel simulator.

*Bound.* `pqxdhFsmBound₁` at the deployed Triple Ratchet: the gap Diffie–Hellman bound of the
PQXDH square, `rounds / |RK|`, and per key of the run the corruption advantages of the in-order
scheme of `tripleRatchetDeployedSide` at the reductions `smHopRed i j`. It has no term for a
second read of a key. -/
theorem pqxdh_tripleRatchetDeployedSide_realizes_FSM₁ (KP : Scheme PKp SKp SSp Cp)
    (Gd : DHGroup Sf Wg) (N : Finset PartyId) (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (hC : PureNF C.init) (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa))
    (D₀ : AEADDef W Ct ((PHdr × W) × ACDHdr Msg) Kt) (F : Kt → S → Kt)
    (P : SidecarDef PSt PHdr S) (maxSkip maxStored : ℕ)
    (Sch : (Msg × ℕ) → OracleAdv (SMQuery W)
      (SMSchemeAns (Msg × ℕ) Ct (ACDIDLeak Sc RK Sa Msg Kt × PSt)) V)
    (t n ΔFS ΔPCS : ℕ) :
    RealizesSim ((smCorruptLayer₁ (AE := PAEv Wg SSp Cp) (R := POut Sf Wg RK PKp Cp)
        (tripleRatchetDeployedSide C R G D₀ F P maxSkip maxStored).toSMScheme
        (tripleRatchetDeployedSideIni (Sa := Sa) (Kt := Kt) C P)
        (tripleRatchetDeployedSideIni_pureNF hC P) Sch t n ΔFS ΔPCS).withSub
          (pqxdhReal (K := RK) KP Gd))
      (F_SM₁ (tripleRatchetDeployedSide C R G D₀ F P maxSkip maxStored).toSMScheme
        (tripleRatchetDeployedSideIni (Sa := Sa) (Kt := Kt) C P) Sch t n ΔFS ΔPCS)
      (chanSim (simProt KP Gd) pqFwd)
      (pqxdhFsmBound₁ KP Gd N
        (tripleRatchetDeployedSide C R G D₀ F P maxSkip maxStored).toSMScheme
        (tripleRatchetDeployedSideIni (Sa := Sa) (Kt := Kt) C P)
        (tripleRatchetDeployedSideIni_pureNF hC P) Sch t n ΔFS ΔPCS) :=
  pqxdh_realizes_FSM₁ KP Gd N _ _
    (tripleRatchetDeployedSide_init_eq C R G D₀ F P maxSkip maxStored hC.1)
    (tripleRatchetDeployedSideIni_pureNF hC P) Sch t n ΔFS ΔPCS

end CatCrypt.Crypto.Messaging
