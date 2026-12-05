/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.FSAEADOneTime
public import CatCryptCore.Crypto.Messaging.SMHdrSide
public import CatCryptCore.Tactics.TimeCertTry
public import CatCryptCore.Tactics.DeriveReduction
import CatCryptCore.Tactics.AutoDispatchExt
import CatCryptCore.Tactics.DeriveTimed

/-!
# The salted AEAD under one-time encryption security

The module is a proof step with no numbered counterpart in ACD19 (Alwen, Coretti and Dodis,
EUROCRYPT 2019); it concerns the last hop of the FS-AEAD game of Definition 15.

The last hop of the FS-AEAD game with corruption encrypts one message under a uniform key
(`FSAEADOneTime`). At the salted AEAD `saltedAEAD D₀ F` of `SaltedAEAD`, that key is the
classical key `k`, and the message is encrypted by `D₀` under `F k s` at the salt `s` that the
adversary chooses with the message. The hop then has two terms. The left dual-PRF term of `F`
is at the reduction `saltedOneTimePRFRed D₀ A`, which asks the PRF oracle at the one salt and
encrypts under the returned key; the one-time term of `D₀` is at the reduction
`saltedOneTimeUnsaltRed A`, which asks the message without its salt. Each reduction makes at
most one query. The salt is public: both terms hold for every salt the adversary chooses.

## Main definitions

* `saltedOneTimeUnsaltImpl`, `saltedOneTimeUnsaltRed` — the reduction to the one-time game of
  `D₀`
* `saltedOneTimePRFImpl`, `saltedOneTimePRFRed` — the reduction to the left dual-PRF game of
  `F`

## Main results

* `advantage_oneTimeRun_salted_le` — a tree distinguishes one encryption by `saltedAEAD D₀ F`
  under a uniform key from a uniform ciphertext with at most the left dual-PRF advantage of `F`
  against `saltedOneTimePRFRed D₀ A` plus the one-time advantage of `D₀` against
  `saltedOneTimeUnsaltRed A`
* `fsaead_corrupt_advantage_le_saltedOneTime` — FS-AEAD with corruption at the salted AEAD
  from PRG, left dual-PRF and one-time encryption security
* `acdHdrSideSM_corruptAdvantage_le_saltOneTime` — the ACD construction with headers and a
  sidecar at the salted AEAD from CKA, PRF-PRNG, PRG, left dual-PRF and one-time encryption
  security
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.PRPPRF
open scoped ENNReal

/-! ## The one-time hop at the salted AEAD -/

section OneTime

variable {W Ct AD₀ S Kt : Type} [SampleableType W] [SampleableType Ct] [SampleableType Kt]

/-- One query of `saltedOneTimeUnsaltRed`: the message without its salt. -/
def saltedOneTimeUnsaltImpl (_ : Unit) (m : W × (S × AD₀)) :
    OracleAdv (W × AD₀) (Option Ct) (Option Ct × Unit) :=
  .query (m.1, m.2.2) fun a => .ret (a, ())

/-- **Reduction** to the one-time game of `D₀`: run `A`, asking each message without its
salt. -/
noncomputable def saltedOneTimeUnsaltRed (A : OracleAdv (W × (S × AD₀)) (Option Ct) Bool) :
    OracleAdv (W × AD₀) (Option Ct) Bool :=
  (OracleAdv.simulate saltedOneTimeUnsaltImpl A ()).bind fun x => .ret x.1

/-- One query of `saltedOneTimePRFRed D₀`: the first message is encrypted by `D₀` under the
key that the PRF oracle returns at its salt; every later query is refused. The state records
that a query has been answered. -/
def saltedOneTimePRFImpl (D₀ : AEADDef W Ct AD₀ Kt) :
    Bool → W × (S × AD₀) → OracleAdv S Kt (Option Ct × Bool)
  | false, m => .query m.2.1 fun k => .ret (some (D₀.encrypt k m.1 m.2.2), true)
  | true, _ => .ret (none, true)

/-- **Reduction** to the left dual-PRF game of `F`: run `A`, answering its first message by
`saltedOneTimePRFImpl D₀`. -/
noncomputable def saltedOneTimePRFRed (D₀ : AEADDef W Ct AD₀ Kt)
    (A : OracleAdv (W × (S × AD₀)) (Option Ct) Bool) : OracleAdv S Kt Bool :=
  (OracleAdv.simulate (saltedOneTimePRFImpl D₀) A false).bind fun x => .ret x.1

omit [SampleableType W] [SampleableType Ct] [SampleableType Kt] in
/-- The one-time run of `saltedOneTimeUnsaltRed A` is the run of `A` against the one-time
oracle that drops the salt. -/
theorem run_saltedOneTimeUnsaltRed (e : W × AD₀ → PMF Ct)
    (A : OracleAdv (W × (S × AD₀)) (Option Ct) Bool) :
    (OracleAdv.run (oneTimeOracle e) (saltedOneTimeUnsaltRed A) false).map Prod.fst =
      (OracleAdv.run (oneTimeOracle fun m => e (m.1, m.2.2)) A false).map Prod.fst := by
  unfold saltedOneTimeUnsaltRed
  rw [OracleAdv.run_simulate_fst]
  refine Constructions.SIV.run_map_fst_eq_of_map_state _ _ (fun p => p.2) ?_ A ((), false)
  rintro ⟨⟨⟩, b⟩ m
  cases b <;> simp [OracleAdv.simOracle, saltedOneTimeUnsaltImpl, oneTimeOracle,
    Function.comp_def, PMF.pure_map, PMF.map_bind]
  rfl

omit [SampleableType W] [SampleableType Ct] [SampleableType Kt] in
/-- **Deferred key.** Drawing the key before the run of the one-time oracle is drawing it at
the one answered query. -/
theorem bind_run_oneTimeOracle (p : PMF Kt) (e : Kt → W × AD₀ → PMF Ct)
    (A : OracleAdv (W × AD₀) (Option Ct) Bool) :
    p.bind (fun k => (OracleAdv.run (oneTimeOracle (e k)) A false).map Prod.fst) =
      (OracleAdv.run (oneTimeOracle fun m => p.bind fun k => e k m) A false).map Prod.fst := by
  induction A with
  | ret a => simp [PMF.pure_map]
  | rand q k ih =>
    simp only [OracleAdv.run_rand, PMF.map_bind]
    rw [PMF.bind_comm]
    exact congrArg _ (funext ih)
  | query m k _ =>
    simp only [OracleAdv.run_query, oneTimeOracle, PMF.bind_map, PMF.map_bind, PMF.bind_bind,
      Function.comp_def, run_oneTimeOracle_true]

/-- The real PRF game of `F` against `saltedOneTimePRFRed D₀ A` is the one-time run of `A`
against `saltedAEAD D₀ F` with a real ciphertext. -/
theorem realGame_saltedOneTimePRFRed (D₀ : AEADDef W Ct AD₀ Kt) (F : Kt → S → Kt)
    (A : OracleAdv (W × (S × AD₀)) (Option Ct) Bool) :
    realGame F (saltedOneTimePRFRed D₀ A) =
      liftPMF (oneTimeRun (saltedAEAD D₀ F) false A) := by
  have h : ∀ k, (OracleAdv.run (keyedOracle F k) (saltedOneTimePRFRed D₀ A) ()).map
      Prod.fst = (OracleAdv.run
        (oneTimeOracle fun m => PMF.pure (D₀.encrypt (F k m.2.1) m.1 m.2.2)) A false).map
          Prod.fst := fun k => by
    unfold saltedOneTimePRFRed
    rw [OracleAdv.run_simulate_fst]
    refine Constructions.SIV.run_map_fst_eq_of_map_state _ _ (fun p => p.1) ?_ A (false, ())
    rintro ⟨b, ⟨⟩⟩ m
    cases b <;> simp [OracleAdv.simOracle, saltedOneTimePRFImpl, oneTimeOracle, keyedOracle,
      PMF.pure_map]
  unfold realGame oneTimeRun
  simp only [h]
  rw [bind_run_oneTimeOracle]
  rfl

/-- The random-function game against `saltedOneTimePRFRed D₀ A` is the one-time run of
`saltedOneTimeUnsaltRed A` against `D₀` with a real ciphertext. -/
theorem rfGame_saltedOneTimePRFRed [DecidableEq S] (D₀ : AEADDef W Ct AD₀ Kt)
    (A : OracleAdv (W × (S × AD₀)) (Option Ct) Bool) :
    rfGame (saltedOneTimePRFRed D₀ A) =
      liftPMF (oneTimeRun D₀ false (saltedOneTimeUnsaltRed A)) := by
  unfold rfGame oneTimeRun saltedOneTimePRFRed
  rw [OracleAdv.run_simulate_fst, run_saltedOneTimeUnsaltRed]
  congr 1
  refine OracleAdv.run_map_fst_of_map_state_inv _ _ Prod.fst (fun p => p.1 = false → p.2 = [])
    ?_ ?_ A (false, []) (fun _ => rfl)
  · rintro ⟨b, t⟩ m ht x hx
    cases b
    · obtain rfl : t = [] := ht rfl
      simp [OracleAdv.simOracle, saltedOneTimePRFImpl, rfOracle] at hx
      grind
    · simp [OracleAdv.simOracle, saltedOneTimePRFImpl] at hx
      grind
  · rintro ⟨b, t⟩ m ht
    cases b
    · obtain rfl : t = [] := ht rfl
      simp [OracleAdv.simOracle, saltedOneTimePRFImpl, rfOracle, oneTimeOracle, oneTimeEnc,
        challCt, Function.comp_def, PMF.map]
    · simp [OracleAdv.simOracle, saltedOneTimePRFImpl, oneTimeOracle, PMF.pure_map]

/-- With a uniform ciphertext, the one-time run of `A` against `saltedAEAD D₀ F` is the one-time
run of `saltedOneTimeUnsaltRed A` against `D₀`. -/
theorem oneTimeRun_salted_ideal (D₀ : AEADDef W Ct AD₀ Kt) (F : Kt → S → Kt)
    (A : OracleAdv (W × (S × AD₀)) (Option Ct) Bool) :
    oneTimeRun (saltedAEAD D₀ F) true A = oneTimeRun D₀ true (saltedOneTimeUnsaltRed A) := by
  unfold oneTimeRun
  rw [run_saltedOneTimeUnsaltRed]
  rfl

/-- **The one-time hop at the salted AEAD.** The distance between the runs of `A` against one
encryption by `saltedAEAD D₀ F` under a uniform key and against one uniform ciphertext is at
most the left dual-PRF advantage of `F` against `saltedOneTimePRFRed D₀ A` plus the one-time
advantage of `D₀` against `saltedOneTimeUnsaltRed A`. -/
theorem advantage_oneTimeRun_salted_le [DecidableEq S] (D₀ : AEADDef W Ct AD₀ Kt)
    (F : Kt → S → Kt) (A : OracleAdv (W × (S × AD₀)) (Option Ct) Bool) :
    Advantage (liftPMF (oneTimeRun (saltedAEAD D₀ F) false A))
        (liftPMF (oneTimeRun (saltedAEAD D₀ F) true A)) ≤
      DualPRF_Left_Advantage F (saltedOneTimePRFRed D₀ A) +
        AEAD_OneTime_Advantage D₀ (saltedOneTimeUnsaltRed A) := by
  rw [← realGame_saltedOneTimePRFRed, oneTimeRun_salted_ideal]
  refine (advantage_triangle _ (rfGame (saltedOneTimePRFRed D₀ A)) _).trans
    (add_le_add le_rfl ?_)
  rw [rfGame_saltedOneTimePRFRed]
  exact advantage_oneTimeRun_le D₀ _

time_cert_try derive_timed saltedOneTimeUnsaltImpl

time_cert_try derive_reduction saltedOneTimeUnsaltRed (adv := A)

time_cert_try derive_timed saltedOneTimePRFImpl

time_cert_try derive_reduction saltedOneTimePRFRed (adv := A)

end OneTime

/-! ## FS-AEAD with corruption at the salted AEAD -/

section FS

variable {Sa W Ct AD₀ S : Type} [SampleableType W] [SampleableType Ct] [Fintype Sa]
  [Nonempty Sa] {Kt : Type} [SampleableType Kt] [DecidableEq S]

/-- **FS-AEAD with corruption at the salted AEAD from PRG, left dual-PRF and one-time
encryption security.** For every adversary `B` with at most `q` encryption and challenge
queries, the FS-AEAD advantage with corruption against `saltedAEAD D₀ F` is at most the PRG
advantages of `fsCorrPRGRed` at the positions `i < q` for both challenge modes, the left
dual-PRF advantage of `F` against `saltedOneTimePRFRed D₀` and the one-time advantage of `D₀`
against `saltedOneTimeUnsaltRed`, both at `fsCorrOneTimeRed G (saltedAEAD D₀ F) B`. -/
theorem fsaead_corrupt_advantage_le_saltedOneTime (G : PRGDef Sa (Kt × Sa))
    (D₀ : AEADDef W Ct AD₀ Kt) (F : Kt → S → Kt) (q : ℕ)
    (B : OracleAdv (FSQuery W (S × AD₀)) (FSAns Sa Ct) Bool)
    (hB : B.IsQueryBoundBy fsCost q) :
    FSAEAD_Corrupt_Advantage G (saltedAEAD D₀ F) B ≤
      ∑ i ∈ Finset.range q, PRG_Advantage G (fsCorrPRGRed G (saltedAEAD D₀ F) false i B) +
        ∑ i ∈ Finset.range q, PRG_Advantage G (fsCorrPRGRed G (saltedAEAD D₀ F) true i B) +
          (DualPRF_Left_Advantage F
              (saltedOneTimePRFRed D₀ (fsCorrOneTimeRed G (saltedAEAD D₀ F) B)) +
            AEAD_OneTime_Advantage D₀
              (saltedOneTimeUnsaltRed (fsCorrOneTimeRed G (saltedAEAD D₀ F) B))) := by
  have hb : ∀ b, Advantage (liftPMF (fsHyb G (saltedAEAD D₀ F) b 0 B))
      (liftPMF (fsFin G (saltedAEAD D₀ F) b B)) ≤
      ∑ i ∈ Finset.range q, PRG_Advantage G (fsCorrPRGRed G (saltedAEAD D₀ F) b i B) :=
    fun b => by
      rw [← fsHyb_eq_fsFin G _ b q B hB]
      exact (HybridArgument.advantage_hybrid_dep_bool
        (fun i => liftPMF (fsHyb G (saltedAEAD D₀ F) b i B)) q).trans
        (le_of_eq (Finset.sum_congr rfl fun i _ => advantage_fsHyb_succ G _ b i B))
  have hf : Advantage (liftPMF (fsFin G (saltedAEAD D₀ F) false B))
      (liftPMF (fsFin G (saltedAEAD D₀ F) true B)) ≤
      DualPRF_Left_Advantage F
          (saltedOneTimePRFRed D₀ (fsCorrOneTimeRed G (saltedAEAD D₀ F) B)) +
        AEAD_OneTime_Advantage D₀
          (saltedOneTimeUnsaltRed (fsCorrOneTimeRed G (saltedAEAD D₀ F) B)) := by
    rw [fsFin_eq_oneTimeRun, fsFin_eq_oneTimeRun]
    exact advantage_oneTimeRun_salted_le D₀ F _
  unfold FSAEAD_Corrupt_Advantage
  rw [fsaead_corrupt_game_eq, fsaead_corrupt_game_eq]
  hop_chain [hb false, hb true, hf]

end FS

/-! ## The ACD construction with headers and a sidecar at the salted AEAD -/

section Prim

variable {Sc Msg Key Rand RK Sa W Ct PSt PHdr S AD₀ : Type} [Fintype Rand] [Nonempty Rand]
  [SampleableType W] [SampleableType Ct] [Fintype RK] [Nonempty RK] [Fintype Key] [Nonempty Key]
  [Fintype Sa] [Nonempty Sa] [DecidableEq RK] [DecidableEq Key] [DecidableEq S]
  {Kt : Type} [SampleableType Kt]

/-- **The ACD construction with headers and a sidecar under a salted key, from one-time
encryption security.** Under the hypotheses of `acdHdrSideSM_corruptAdvantage_le_salt`, the
advantage against `acdHdrSideSM C R G (saltedAEAD D₀ F) hdrAD P` is at most the CKA, PRF-PRNG
and PRG terms of that bound, the left dual-PRF advantage of `F` against
`saltedOneTimePRFRed D₀` and the one-time advantage of `D₀` against `saltedOneTimeUnsaltRed`,
the last two at the one-time reduction `fsCorrOneTimeRed G (saltedAEAD D₀ F)` of `smcFSRed` at
the wrapper adversary `A.toHdrSide hdrAD P`. -/
theorem acdHdrSideSM_corruptAdvantage_le_saltOneTime (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (hS : CKACoins.Sound C) {J : Sc → Sc → Prop} (hJ : CKACorrect C J)
    (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2) (R : PRGDef (RK × Key) (RK × Sa))
    (G : PRGDef Sa (Kt × Sa)) (D₀ : AEADDef W Ct AD₀ Kt) (F : Kt → S → Kt)
    (hdrAD : W → ((Msg × ℕ) × ℕ) × PHdr × S → S × AD₀) (P : SidecarDef PSt PHdr S)
    {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 1 ≤ ΔPCS)
    (A : SMSchemeAdv Msg W Ct (SMHdrSideSt Sc RK Sa Msg PSt)) (q : ℕ)
    (hA : ∀ t T, (A.play t T).IsQueryBound q) :
    (acdHdrSideSM C R G (saltedAEAD D₀ F) hdrAD P).corruptAdvantage ΔFS ΔPCS A ≤
      ∑ b : Bool, CKA_Corrupt_Advantage C ΔFS ΔPCS
          (smcCKARed R G (saltedAEAD D₀ F) b (A.toHdrSide hdrAD P)) +
        ∑ b : Bool, PRFPRNG_Advantage R (smcRootRed C R G (saltedAEAD D₀ F)
          ΔFS ΔPCS b initP (A.toHdrSide hdrAD P)) +
        (∑ i ∈ Finset.range q, PRG_Advantage G
            (fsCorrPRGRed G (saltedAEAD D₀ F) false i
              (smcFSRed C R G (saltedAEAD D₀ F) ΔFS ΔPCS initP (A.toHdrSide hdrAD P))) +
          ∑ i ∈ Finset.range q, PRG_Advantage G
            (fsCorrPRGRed G (saltedAEAD D₀ F) true i
              (smcFSRed C R G (saltedAEAD D₀ F) ΔFS ΔPCS initP (A.toHdrSide hdrAD P))) +
          (DualPRF_Left_Advantage F (saltedOneTimePRFRed D₀
              (fsCorrOneTimeRed G (saltedAEAD D₀ F)
                (smcFSRed C R G (saltedAEAD D₀ F) ΔFS ΔPCS initP (A.toHdrSide hdrAD P)))) +
            AEAD_OneTime_Advantage D₀ (saltedOneTimeUnsaltRed
              (fsCorrOneTimeRed G (saltedAEAD D₀ F)
                (smcFSRed C R G (saltedAEAD D₀ F) ΔFS ΔPCS initP
                  (A.toHdrSide hdrAD P)))))) := by
  rw [acdHdrSideSM_corruptAdvantage_eq C hJ initP hinit hJi]
  refine (sm_corrupt_advantage_le C hS initP hinit R G _ hFS hPCS _).trans ?_
  gcongr
  exact fsaead_corrupt_advantage_le_saltedOneTime G D₀ F q _
    (smcFSRed_isQueryBoundBy C R G _ ΔFS ΔPCS initP _ q
      (SMSchemeAdv.toHdrSide_play_isQueryBound hdrAD P hA))

end Prim

end CatCrypt.Crypto.Messaging
