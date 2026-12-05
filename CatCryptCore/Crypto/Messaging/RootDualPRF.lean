/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.FSAEADOneTime
public import CatCryptCore.Crypto.Assumptions.DualPRF
import CatCryptCore.Tactics.AutoDispatchExt

/-!
# The root hop of secure messaging from a dual PRF keyed by the shared secret

The root hop of the double ratchet with state corruption replaces the root step of the challenge
epoch, on a hidden uniform shared secret, by a uniform output. Its reduction `smcRootRed` asks
only the `prf` oracle of the PRF-PRNG game, at most once. The hop is therefore exactly the
dual-PRF game of the root step keyed by its right argument, the shared secret
(`Assumptions.DualPRF_Right_Advantage`), at the reduction `smcRootPRFRed`. The oracle with the
root key hidden and the input chosen by the adversary is absent from this game.

A root step `R (rk, I) = H rk (enc I)` that reads an encoding of the secret has as dual-PRF
advantage that of `H` keyed by the encoded secret, whose law is the image of the uniform law
under `enc` (`DualPRF_Right_AdvantageAt`). The encoding need not be injective: for X25519 it is
the u-coordinate, which identifies a point with its negation.

## Main definitions

* `smRootPRFTreeOf`, `smcRootPRFRed` — the dual-PRF reduction of the root hop
* `DualPRF_Right_AdvantageAt H μ A` — the advantage against `H` keyed by a right argument of
  law `μ`

## Main results

* `smcRootPRFRed_isQueryBound` — the reduction asks at most one query
* `PRFPRNG_Advantage_smcRootRed` — the root hop is the dual-PRF advantage at `smcRootPRFRed`
* `DualPRF_Right_Advantage_rootFn_of_enc` — a root step that factors through an encoding of
  the secret has the advantage of the function on the encoded secret
* `sm_corrupt_advantage_le_dualPRF`, `acdHdrSM_corruptAdvantage_le_dualPRF` — secure messaging
  with state corruption, and its form with headers in the associated data, from CKA, dual-PRF,
  PRG and one-time encryption security
* `sm_corrupt_advantage_le_dualPRF_enc`, `acdHdrSM_corruptAdvantage_le_dualPRF_enc` — the same
  bounds with the function on the encoded secret

## References

* J. Alwen, S. Coretti, Y. Dodis, *The Double Ratchet: Security Notions, Proofs, and
  Modularization for the Signal Protocol*, EUROCRYPT 2019, §4.2 and §5
* M. Bellare, *New Proofs for NMAC and HMAC: Security without Collision-Resistance*, CRYPTO 2006
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
  CatCrypt.Crypto.PRPPRF
open scoped ENNReal

/-! ## The reduction -/

section Red

variable {Sc Msg Key Rand RK Sa W Ct AD : Type} [Fintype Rand] [Nonempty Rand] [SampleableType W]
  {Kt : Type} [SampleableType Kt] [SampleableType Ct] [Fintype RK] [Nonempty RK]

/-- **The dual-PRF reduction of the root hop** as an oracle tree: `ppRedR` at the tree
`smRootTreeOf`. Its one oracle takes a root key and answers with the root step on the hidden
shared secret. -/
noncomputable def smRootPRFTreeOf (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (ΔFS ΔPCS : ℕ) (ideal : Bool) (initP : PMF (Msg × Sc × Sc)) (tStar : PMF ℕ)
    (play : ℕ → Msg → OracleAdv (SMQuery W AD) (SMAns Sc Msg RK Sa Ct) Bool) :
    OracleAdv RK (RK × Sa) Bool :=
  ppRedR (rootFn R) (smRootTreeOf C R G D ΔFS ΔPCS ideal initP tStar play)

/-- **The dual-PRF reduction** `smcRootPRFRed C R G D ΔFS ΔPCS ideal initP A`: the tree
`smRootPRFTreeOf` at the challenge epoch and the interaction of `A`. -/
noncomputable def smcRootPRFRed (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (ΔFS ΔPCS : ℕ) (ideal : Bool) (initP : PMF (Msg × Sc × Sc))
    (A : SMCorruptAdv Sc Msg RK Sa W Ct AD) : OracleAdv RK (RK × Sa) Bool :=
  smRootPRFTreeOf C R G D ΔFS ΔPCS ideal initP A.tStar A.play

omit [SampleableType Kt] [Fintype RK] [Nonempty RK] in
/-- The simulator of the root hop asks at most one query, and none once the challenge epoch has
been opened. -/
theorem simulate_smRootImplOf_isQueryBound (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (ΔFS ΔPCS t : ℕ) (ideal : Bool) {α : Type}
    (A : OracleAdv (SMQuery W AD) (SMAns Sc Msg RK Sa Ct) α) (s : SMSt Sc Msg RK Sa) :
    (smOpened t s →
        (OracleAdv.simulate (smRootImplOf C R G D ΔFS ΔPCS t ideal) A s).IsQueryBound 0) ∧
      (OracleAdv.simulate (smRootImplOf C R G D ΔFS ΔPCS t ideal) A s).IsQueryBound 1 := by
  induction A generalizing s with
  | ret a => exact ⟨fun _ => trivial, trivial⟩
  | rand p k ih => exact ⟨fun hs b => (ih b s).1 hs, fun b => (ih b s).2⟩
  | query d k ih =>
    cases d with
    | ratchet p =>
      by_cases hs : s.ck.canSend p = true
      · by_cases ht : s.ck.t p + 1 = t
        · have hc : smCrit t s (SMQuery.ratchet (W := W) (AD := AD) p) = true := by
            simp [smCrit, hs, ht]
          refine ⟨fun ho => by simp [smCrit_of_opened t s ho] at hc, ?_⟩
          simp only [OracleAdv.simulate, smRootImplOf, smRootRatchet, hs, ht, beq_self_eq_true,
            ite_true, OracleAdv.bind, OracleAdv.IsQueryBound]
          intro r y
          refine (ih _ _).1 ?_
          cases p <;> simp [smOpened, CKAGameSt.sent_t, ht]
        · simp only [OracleAdv.simulate, smRootImplOf, smRootRatchet, hs, ite_true,
            beq_iff_eq, ht, ite_false, OracleAdv.bind, OracleAdv.IsQueryBound]
          exact ⟨fun ho r => (ih _ _).1
            (ho.imp (le_trans · (CKAGameSt.le_sent _ _ _ _ _))
              (le_trans · (CKAGameSt.le_sent _ _ _ _ _))), fun r => (ih _ _).2⟩
      · simp only [OracleAdv.simulate, smRootImplOf, smRootRatchet, hs, Bool.false_eq_true,
          ite_false, OracleAdv.bind]
        exact ih _ s
    | recv p =>
      simp only [OracleAdv.simulate, smRootImplOf, smRootRecv]
      by_cases hr : s.ck.canRecv p = true
      · cases s.loc.out <;> simp only [hr, ite_true, OracleAdv.bind] <;>
          exact ⟨fun ho => (ih _ _).1 (ho.imp (le_trans · (CKAGameSt.le_recvd _ _ _ _))
            (le_trans · (CKAGameSt.le_recvd _ _ _ _))), (ih _ _).2⟩
      · simp only [hr, Bool.false_eq_true, ite_false, OracleAdv.bind]
        exact ih _ s
    | send p m =>
      simp only [OracleAdv.simulate, smRootImplOf, smFullSend]
      repeat' split
      all_goals exact ⟨fun ho => (ih _ _).1 ho, (ih _ _).2⟩
    | chall p m =>
      simp only [OracleAdv.simulate, smRootImplOf, smFullChall]
      repeat' split
      all_goals simp only [OracleAdv.bind, OracleAdv.IsQueryBound]
      all_goals grind [smOpened]
    | corrupt p =>
      simp only [OracleAdv.simulate, smRootImplOf, smFullCorr]
      split <;> exact ih _ s

omit [SampleableType Kt] in
/-- **The dual-PRF reduction asks at most one query**: the root step of the challenge epoch. -/
theorem smcRootPRFRed_isQueryBound (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (ΔFS ΔPCS : ℕ) (ideal : Bool) (initP : PMF (Msg × Sc × Sc))
    (A : SMCorruptAdv Sc Msg RK Sa W Ct AD) :
    (smcRootPRFRed C R G D ΔFS ΔPCS ideal initP A).IsQueryBound 1 := by
  have hX : (smRootTreeOf C R G D ΔFS ΔPCS ideal initP A.tStar A.play).IsQueryBound 1 := by
    intro t i rk
    exact OracleAdv.isQueryBound_bind (n := 0)
      (simulate_smRootImplOf_isQueryBound C R G D ΔFS ΔPCS t ideal (A.play t i.1) (smInit i rk)).2
      (fun _ => trivial)
  have himpl : ∀ rk u d, (ppImplR (rootFn R) rk u d).IsQueryBound 1 := by
    intro rk u d
    cases d <;> query_bound [ppImplR]
  unfold smcRootPRFRed smRootPRFTreeOf ppRedR
  exact fun rk => OracleAdv.isQueryBound_bind (n := 0)
    (OracleAdv.isQueryBound_simulate _ (fun _ => 1) (himpl rk) hX.isQueryBoundBy_one ())
    (fun _ => trivial)

end Red

/-! ## The root hop -/

section Hop

variable {Sc Msg Key Rand RK Sa W Ct AD : Type} [Fintype Rand] [Nonempty Rand] [SampleableType W]
  {Kt : Type} [SampleableType Kt] [SampleableType Ct] [Fintype RK] [Nonempty RK] [Fintype Key]
  [Nonempty Key] [Fintype Sa] [Nonempty Sa] [DecidableEq RK] [DecidableEq Key]

omit [Fintype Key] [Nonempty Key] [SampleableType Kt] in
/-- Against the simulator of the root hop, the PRF-PRNG oracle does not depend on the mode of
its `prng` side. -/
theorem simOracle_smRootImplOf_prng_congr (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (ΔFS ΔPCS t : ℕ) (ideal : Bool) :
    OracleAdv.simOracle (smRootImplOf C R G D ΔFS ΔPCS t ideal) (ppOracle (rootFn R) true true) =
      OracleAdv.simOracle (smRootImplOf C R G D ΔFS ΔPCS t ideal)
        (ppOracle (rootFn R) false true) := by
  funext x q
  obtain ⟨s, u⟩ := x
  cases hc : smCrit t s q
  · rw [smRoot_step_noncrit C R G D ΔFS ΔPCS t ideal unifRoot _ s u q hc,
      smRoot_step_noncrit C R G D ΔFS ΔPCS t ideal unifRoot _ s u q hc]
  · cases q with
    | ratchet p =>
      simp only [smCrit, Bool.and_eq_true] at hc
      simp [OracleAdv.simOracle, smRootImplOf, smRootRatchet, hc.1, hc.2, ppOracle]
    | _ => simp [smCrit] at hc

omit [SampleableType Kt] in
/-- **The root hop is a dual-PRF game.** At `smcRootRed` the PRF-PRNG advantage of the root step
equals the dual-PRF advantage keyed by the shared secret at `smcRootPRFRed`. -/
theorem PRFPRNG_Advantage_smcRootRed (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (ΔFS ΔPCS : ℕ) (ideal : Bool) (initP : PMF (Msg × Sc × Sc))
    (A : SMCorruptAdv Sc Msg RK Sa W Ct AD) :
    PRFPRNG_Advantage R (smcRootRed C R G D ΔFS ΔPCS ideal initP A) =
      DualPRF_Right_Advantage (rootFn R) (smcRootPRFRed C R G D ΔFS ΔPCS ideal initP A) := by
  have hmid : pp_game (rootFn R) true true (smcRootRed C R G D ΔFS ΔPCS ideal initP A) =
      pp_game (rootFn R) false true (smcRootRed C R G D ΔFS ΔPCS ideal initP A) := by
    unfold pp_game
    simp only [smcRootRed_run, simOracle_smRootImplOf_prng_congr]
  unfold PRFPRNG_Advantage
  rw [hmid, pp_real_eq, pp_mid_eq_rf]
  rfl

end Hop

/-! ## Root steps on an encoded secret -/

section Enc

variable {RK Key K Out : Type} [Fintype Out] [Nonempty Out] [DecidableEq RK]

/-- The advantage of `A` against `H` keyed by a right argument of law `μ`: `A` queries values of
the left argument and receives `H x k` for one `k` drawn from `μ`, or the values of a lazily
sampled random function. -/
noncomputable def DualPRF_Right_AdvantageAt (H : RK → K → Out) (μ : PMF K)
    (A : OracleAdv RK Out Bool) : ℝ≥0∞ :=
  Advantage
    (liftPMF (μ.bind fun k => (OracleAdv.run (keyedOracle (Function.swap H) k) A ()).map Prod.fst))
    (rfGame A)

variable [Fintype Key] [Nonempty Key]

/-- **A root step that factors through an encoding of the secret.** If
`R (rk, I) = H rk (enc I)`, the dual-PRF advantage of the root step keyed by a uniform secret is
the advantage against `H` keyed by the encoded secret, whose law is the image of the uniform
law under `enc`. -/
theorem DualPRF_Right_Advantage_rootFn_of_enc (R : PRGDef (RK × Key) Out) (H : RK → K → Out)
    (enc : Key → K) (hR : ∀ rk I, R.stretch (rk, I) = H rk (enc I))
    (A : OracleAdv RK Out Bool) :
    DualPRF_Right_Advantage (rootFn R) A =
      DualPRF_Right_AdvantageAt H ((PMF.uniformFintype Key).map enc) A := by
  have hO : ∀ I, keyedOracle (Function.swap (rootFn R)) I =
      keyedOracle (Function.swap H) (enc I) := fun I => by
    funext u rk
    simp [keyedOracle, rootFn, Function.swap, hR]
  simp only [DualPRF_Right_Advantage, DualPRF_Right_AdvantageAt, PRF_q_Advantage, realGame,
    PMF.bind_map, Function.comp_def, hO]

end Enc

/-! ## Secure messaging with state corruption -/

section SM

variable {Sc Msg Key Rand RK Sa W Ct AD : Type} [Fintype Rand] [Nonempty Rand] [SampleableType W]
  [SampleableType Ct] [Fintype RK] [Nonempty RK] [Fintype Key] [Nonempty Key] [Fintype Sa]
  [Nonempty Sa] [DecidableEq RK] {Kt : Type} [SampleableType Kt]

/-- **Secure messaging with state corruption from CKA, dual-PRF, PRG and one-time encryption
security.** Let the CKA `C` have a sound explicit-randomness sending algorithm and an
initialisation that is the lift of `initP`, let `2 ≤ ΔFS` and `1 ≤ ΔPCS`, and let the
interactions of `A` ask at most `q` queries. The advantage against the double ratchet is at most

* the CKA corruption advantages of `smcCKARed R G D b A`,
* the dual-PRF advantages of the root step keyed by the shared secret at
  `smcRootPRFRed C R G D ΔFS ΔPCS b initP A`,

for both challenge modes `b`, plus the PRG advantages of `fsCorrPRGRed` at the positions `i < q`
and the one-time advantage of `fsCorrOneTimeRed`, both at `smcFSRed`. -/
theorem sm_corrupt_advantage_le_dualPRF (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (hS : CKACoins.Sound C) (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 1 ≤ ΔPCS) (A : SMCorruptAdv Sc Msg RK Sa W Ct AD)
    (q : ℕ) (hA : ∀ t m, (A.play t m).IsQueryBound q) :
    SM_Corrupt_Advantage C R G D ΔFS ΔPCS A ≤
      ∑ b : Bool, CKA_Corrupt_Advantage C ΔFS ΔPCS (smcCKARed R G D b A) +
        ∑ b : Bool, DualPRF_Right_Advantage (rootFn R)
          (smcRootPRFRed C R G D ΔFS ΔPCS b initP A) +
        (∑ i ∈ Finset.range q,
            PRG_Advantage G (fsCorrPRGRed G D false i (smcFSRed C R G D ΔFS ΔPCS initP A)) +
          ∑ i ∈ Finset.range q,
            PRG_Advantage G (fsCorrPRGRed G D true i (smcFSRed C R G D ΔFS ΔPCS initP A)) +
          AEAD_OneTime_Advantage D
            (fsCorrOneTimeRed G D (smcFSRed C R G D ΔFS ΔPCS initP A))) := by
  classical
  simpa only [PRFPRNG_Advantage_smcRootRed] using
    sm_corrupt_advantage_le_oneTime C hS initP hinit R G D hFS hPCS A q hA

/-- **Secure messaging with state corruption, the root step on an encoded secret.** If
`R (rk, I) = H rk (enc I)`, the bound of `sm_corrupt_advantage_le_dualPRF` holds with the
advantages against `H` keyed by the encoded secret in place of those against the root step. -/
theorem sm_corrupt_advantage_le_dualPRF_enc (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (hS : CKACoins.Sound C) (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (R : PRGDef (RK × Key) (RK × Sa)) {K : Type} (H : RK → K → RK × Sa) (enc : Key → K)
    (hR : ∀ rk I, R.stretch (rk, I) = H rk (enc I))
    (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 1 ≤ ΔPCS) (A : SMCorruptAdv Sc Msg RK Sa W Ct AD)
    (q : ℕ) (hA : ∀ t m, (A.play t m).IsQueryBound q) :
    SM_Corrupt_Advantage C R G D ΔFS ΔPCS A ≤
      ∑ b : Bool, CKA_Corrupt_Advantage C ΔFS ΔPCS (smcCKARed R G D b A) +
        ∑ b : Bool, DualPRF_Right_AdvantageAt H ((PMF.uniformFintype Key).map enc)
          (smcRootPRFRed C R G D ΔFS ΔPCS b initP A) +
        (∑ i ∈ Finset.range q,
            PRG_Advantage G (fsCorrPRGRed G D false i (smcFSRed C R G D ΔFS ΔPCS initP A)) +
          ∑ i ∈ Finset.range q,
            PRG_Advantage G (fsCorrPRGRed G D true i (smcFSRed C R G D ΔFS ΔPCS initP A)) +
          AEAD_OneTime_Advantage D
            (fsCorrOneTimeRed G D (smcFSRed C R G D ΔFS ΔPCS initP A))) := by
  simpa only [DualPRF_Right_Advantage_rootFn_of_enc R H enc hR] using
    sm_corrupt_advantage_le_dualPRF C hS initP hinit R G D hFS hPCS A q hA

/-- **The ACD construction with message headers from CKA, dual-PRF, PRG and one-time encryption
security.** The bound of `sm_corrupt_advantage_le_dualPRF` at the wrapper adversary
`A.toHdr hdrAD`, for the advantage of `A` against `acdHdrSM C R G D hdrAD`. -/
theorem acdHdrSM_corruptAdvantage_le_dualPRF (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (hS : CKACoins.Sound C) {J : Sc → Sc → Prop} (hJ : CKACorrect C J)
    (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2) (R : PRGDef (RK × Key) (RK × Sa))
    (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt) (hdrAD : W → (Msg × ℕ) × ℕ → AD)
    {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 1 ≤ ΔPCS)
    (A : SMSchemeAdv Msg W Ct (SMHdrSt Sc RK Sa Msg)) (q : ℕ)
    (hA : ∀ t T, (A.play t T).IsQueryBound q) :
    (acdHdrSM C R G D hdrAD).corruptAdvantage ΔFS ΔPCS A ≤
      ∑ b : Bool, CKA_Corrupt_Advantage C ΔFS ΔPCS (smcCKARed R G D b (A.toHdr hdrAD)) +
        ∑ b : Bool, DualPRF_Right_Advantage (rootFn R)
          (smcRootPRFRed C R G D ΔFS ΔPCS b initP (A.toHdr hdrAD)) +
        (∑ i ∈ Finset.range q, PRG_Advantage G
            (fsCorrPRGRed G D false i (smcFSRed C R G D ΔFS ΔPCS initP (A.toHdr hdrAD))) +
          ∑ i ∈ Finset.range q, PRG_Advantage G
            (fsCorrPRGRed G D true i (smcFSRed C R G D ΔFS ΔPCS initP (A.toHdr hdrAD))) +
          AEAD_OneTime_Advantage D
            (fsCorrOneTimeRed G D (smcFSRed C R G D ΔFS ΔPCS initP (A.toHdr hdrAD)))) := by
  rw [acdHdrSM_corruptAdvantage_eq C hJ initP hinit hJi]
  exact sm_corrupt_advantage_le_dualPRF C hS initP hinit R G D hFS hPCS _ q
    (SMSchemeAdv.toHdr_play_isQueryBound hdrAD hA)

/-- **The ACD construction with message headers, the root step on an encoded secret.** The
bound of `sm_corrupt_advantage_le_dualPRF_enc` at the wrapper adversary `A.toHdr hdrAD`. -/
theorem acdHdrSM_corruptAdvantage_le_dualPRF_enc (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (hS : CKACoins.Sound C) {J : Sc → Sc → Prop} (hJ : CKACorrect C J)
    (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2) (R : PRGDef (RK × Key) (RK × Sa))
    {K : Type} (H : RK → K → RK × Sa) (enc : Key → K)
    (hR : ∀ rk I, R.stretch (rk, I) = H rk (enc I))
    (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt) (hdrAD : W → (Msg × ℕ) × ℕ → AD)
    {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 1 ≤ ΔPCS)
    (A : SMSchemeAdv Msg W Ct (SMHdrSt Sc RK Sa Msg)) (q : ℕ)
    (hA : ∀ t T, (A.play t T).IsQueryBound q) :
    (acdHdrSM C R G D hdrAD).corruptAdvantage ΔFS ΔPCS A ≤
      ∑ b : Bool, CKA_Corrupt_Advantage C ΔFS ΔPCS (smcCKARed R G D b (A.toHdr hdrAD)) +
        ∑ b : Bool, DualPRF_Right_AdvantageAt H ((PMF.uniformFintype Key).map enc)
          (smcRootPRFRed C R G D ΔFS ΔPCS b initP (A.toHdr hdrAD)) +
        (∑ i ∈ Finset.range q, PRG_Advantage G
            (fsCorrPRGRed G D false i (smcFSRed C R G D ΔFS ΔPCS initP (A.toHdr hdrAD))) +
          ∑ i ∈ Finset.range q, PRG_Advantage G
            (fsCorrPRGRed G D true i (smcFSRed C R G D ΔFS ΔPCS initP (A.toHdr hdrAD))) +
          AEAD_OneTime_Advantage D
            (fsCorrOneTimeRed G D (smcFSRed C R G D ΔFS ΔPCS initP (A.toHdr hdrAD)))) := by
  rw [acdHdrSM_corruptAdvantage_eq C hJ initP hinit hJi]
  exact sm_corrupt_advantage_le_dualPRF_enc C hS initP hinit R H enc hR G D hFS hPCS _ q
    (SMSchemeAdv.toHdr_play_isQueryBound hdrAD hA)

end SM

end CatCrypt.Crypto.Messaging
