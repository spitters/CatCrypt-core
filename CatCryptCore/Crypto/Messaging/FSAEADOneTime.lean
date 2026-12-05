/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SMHdr
public import CatCryptCore.Crypto.Signal.DoubleRatchet.DeployedAEAD
import CatCryptCore.Crypto.KEM.FOTransform
import CatCryptCore.Tactics.AutoDispatchExt

/-!
# FS-AEAD with corruption from one-time encryption security

The challenge key of the final hybrid of the FS-AEAD game with corruption is uniform and is
used for one encryption, so the last hop needs the one-time real-or-random game
`Assumptions.AEAD_Advantage` of the AEAD: one ciphertext of one message under a uniform key,
or a uniform ciphertext. There is no decryption oracle and no second encryption.

That game fixes the message, and the FS-AEAD adversary chooses the challenge adaptively. The
reduction `fsCorrOneTimeRed G D B` is an oracle tree over the single oracle "encrypt this
message". Its coins up to its first query determine the message and the distinguisher
`oneTimeGuess` that continues with the ciphertext and has every later query refused.
`AEAD_OneTime_Advantage D A` is the expectation over those coins of `AEAD_Advantage D` at that
message and that distinguisher, and is zero on the paths without a query. Every bound on
`AEAD_Advantage D` at each message and distinguisher therefore transfers
(`AEAD_OneTime_Advantage_le`), in particular `deployed_aead_advantage_le`
(`signalMsg_oneTime_advantage_le`).

## Main definitions

* `oneTimeMean`, `AEAD_OneTime_Advantage` — the one-time real-or-random advantage at the
  adaptively chosen message of an oracle tree
* `fsCorrOneTimeImpl`, `fsCorrOneTimeRed` — the reduction of the last hop

## Main results

* `advantage_oneTimeRun_le` — a tree distinguishes the one-time encryption oracle from a
  uniform ciphertext with at most `AEAD_OneTime_Advantage`
* `fsFin_advantage_le_oneTime` — the last hop is at most the one-time advantage of
  `fsCorrOneTimeRed`, for every AEAD
* `fsaead_corrupt_advantage_le_oneTime` — FS-AEAD with corruption from PRG security and
  one-time encryption security
* `sm_corrupt_advantage_le_oneTime`, `acdHdrSM_corruptAdvantage_le_oneTime` — secure messaging
  with state corruption, and its form with headers in the associated data, from CKA,
  PRF-PRNG, PRG and one-time encryption security
* `AEAD_Advantage_eq_of_key` — the one-time advantage at a cipher that reads an image of its
  key with uniform law
* `signalMsg_oneTime_advantage_le` — at the message encryption of the Signal double ratchet,
  the one-time advantage is at most the mean of the PRG, PRP and PRF bound of
  `deployed_aead_advantage_le`

## References

* J. Alwen, S. Coretti, Y. Dodis, *The Double Ratchet: Security Notions, Proofs, and
  Modularization for the Signal Protocol*, EUROCRYPT 2019, §4.3 and §5
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open scoped ENNReal

/-! ## The one-time game at an adaptively chosen message -/

section OneTime

variable {W Ct AD Kt : Type} [SampleableType W] [SampleableType Ct] [SampleableType Kt]

/-- The oracle that answers the first query `m` from `e m` and refuses every later query. The
state records that a query has been answered. -/
noncomputable def oneTimeOracle (e : W × AD → PMF Ct) :
    Bool → W × AD → PMF (Option Ct × Bool)
  | false, m => (e m).map fun c => (some c, true)
  | true, _ => PMF.pure (none, true)

/-- One encryption of `m` under a uniform key, or a uniform ciphertext if `ideal`. -/
noncomputable def oneTimeEnc (D : AEADDef W Ct AD Kt) (ideal : Bool) (m : W × AD) : PMF Ct :=
  (PMF.uniformFintype Kt).bind fun key => challCt D ideal key m

/-- The output of the tree `A` against the one-time encryption oracle. -/
noncomputable def oneTimeRun (D : AEADDef W Ct AD Kt) (ideal : Bool)
    (A : OracleAdv (W × AD) (Option Ct) Bool) : PMF Bool :=
  (OracleAdv.run (oneTimeOracle (oneTimeEnc D ideal)) A false).map Prod.fst

/-- The distinguisher of the one-time game given by the rest `k` of a tree after its query: it
continues with the ciphertext, and every later query is refused. -/
noncomputable def oneTimeGuess (k : Option Ct → OracleAdv (W × AD) (Option Ct) Bool) :
    AEAD_Adversary Ct :=
  fun c => liftPMF ((OracleAdv.run (fun _ _ => PMF.pure (none, ())) (k (some c)) ()).map Prod.fst)

/-- The expectation, over the coins of the tree `A` before its first query, of `f` at the
queried message and the distinguisher `oneTimeGuess` of the rest of the tree; a path without a
query contributes zero. -/
noncomputable def oneTimeMean (f : W × AD → AEAD_Adversary Ct → ℝ≥0∞) :
    OracleAdv (W × AD) (Option Ct) Bool → ℝ≥0∞
  | .ret _ => 0
  | .rand p k => ∑' b, p b * oneTimeMean f (k b)
  | .query m k => f m (oneTimeGuess k)

/-- **The one-time, encryption-only real-or-random advantage** of the tree `A` against `D`:
the mean of `AEAD_Advantage D` at the message that `A` chooses and at the distinguisher that
continues `A` on the ciphertext. -/
noncomputable def AEAD_OneTime_Advantage (D : AEADDef W Ct AD Kt)
    (A : OracleAdv (W × AD) (Option Ct) Bool) : ℝ≥0∞ :=
  oneTimeMean (fun m B => AEAD_Advantage D m.1 m.2 B) A

omit [SampleableType W] [SampleableType Ct] in
/-- `oneTimeMean` is monotone in the bound. -/
theorem oneTimeMean_mono {f g : W × AD → AEAD_Adversary Ct → ℝ≥0∞} (h : ∀ m B, f m B ≤ g m B)
    (A : OracleAdv (W × AD) (Option Ct) Bool) : oneTimeMean f A ≤ oneTimeMean g A := by
  induction A with
  | ret a => simp [oneTimeMean]
  | rand p k ih => exact tsum_le_tsum fun b => by dsimp only; gcongr; exact ih b
  | query m k _ => exact h m _

/-- A bound on the one-time game at each fixed message and distinguisher bounds
`AEAD_OneTime_Advantage` by its mean. -/
theorem AEAD_OneTime_Advantage_le (D : AEADDef W Ct AD Kt)
    {f : W × AD → AEAD_Adversary Ct → ℝ≥0∞} (hf : ∀ m B, AEAD_Advantage D m.1 m.2 B ≤ f m B)
    (A : OracleAdv (W × AD) (Option Ct) Bool) :
    AEAD_OneTime_Advantage D A ≤ oneTimeMean f A :=
  oneTimeMean_mono hf A

/-- **A cipher that reads an image of its key.** If `g` maps a uniform key of `D'` to a uniform
key of `D` and `D'` encrypts `(pt', ad')` under `k` as `D` encrypts `(pt, ad)` under `g k`, the
two one-time advantages are equal. -/
theorem AEAD_Advantage_eq_of_key {W' AD' Kt' : Type} [SampleableType W'] [SampleableType Kt']
    (D' : AEADDef W' Ct AD' Kt') (D : AEADDef W Ct AD Kt) (g : Kt' → Kt)
    (hg : (PMF.uniformFintype Kt').map g = PMF.uniformFintype Kt) {pt' : W'} {ad' : AD'} {pt : W}
    {ad : AD} (he : ∀ k, D'.encrypt k pt' ad' = D.encrypt (g k) pt ad) (A : AEAD_Adversary Ct) :
    AEAD_Advantage D' pt' ad' A = AEAD_Advantage D pt ad A := by
  have h : AEAD_Game_Real D' pt' ad' A = AEAD_Game_Real D pt ad A := by
    simp only [AEAD_Game_Real, SPComp.monad_bind_eq, sample_eq_liftPMF, he, ← hg,
      ← liftPMF_bind_pure, SPComp.bind_assoc, SPComp.pure_bind]
  simp only [AEAD_Advantage, h]

omit [SampleableType W] [SampleableType Ct] in
/-- After the query, the one-time oracle refuses as the distinguisher `oneTimeGuess` does. -/
theorem run_oneTimeOracle_true (e : W × AD → PMF Ct)
    (A : OracleAdv (W × AD) (Option Ct) Bool) :
    (OracleAdv.run (oneTimeOracle e) A true).map Prod.fst =
      (OracleAdv.run (fun _ _ => PMF.pure (none, ())) A ()).map Prod.fst := by
  rw [← OracleAdv.run_map_state (fun _ _ => PMF.pure (none, ())) (oneTimeOracle e)
    (fun _ => true) (fun _ _ => by simp [oneTimeOracle, PMF.pure_map]) A (), PMF.map_comp]
  rfl

/-- **The one-time game bounds the adaptive choice of the message.** The distance between the
runs of `A` against one encryption under a uniform key and against one uniform ciphertext is at
most `AEAD_OneTime_Advantage D A`. -/
theorem advantage_oneTimeRun_le (D : AEADDef W Ct AD Kt)
    (A : OracleAdv (W × AD) (Option Ct) Bool) :
    Advantage (liftPMF (oneTimeRun D false A)) (liftPMF (oneTimeRun D true A)) ≤
      AEAD_OneTime_Advantage D A := by
  induction A with
  | ret a => simp [oneTimeRun, Advantage]
  | rand p k ih =>
    simp only [oneTimeRun, OracleAdv.run_rand, PMF.map_bind]
    refine (KEM.FOTransform.advantage_bind_le p _ _).trans ?_
    exact tsum_le_tsum fun b => by dsimp only; gcongr; exact ih b
  | query m k _ =>
    have hstep : ∀ ideal, liftPMF (oneTimeRun D ideal (.query m k)) =
        SPComp.bind (liftPMF (oneTimeEnc D ideal m)) (oneTimeGuess k) := fun ideal => by
      unfold oneTimeGuess
      rw [liftPMF_bind_liftPMF]
      simp only [oneTimeRun, OracleAdv.run_query, oneTimeOracle, PMF.bind_map, PMF.map_bind,
        Function.comp_def, run_oneTimeOracle_true]
    have hreal : liftPMF (oneTimeRun D false (.query m k)) =
        AEAD_Game_Real D m.1 m.2 (oneTimeGuess k) := by
      rw [hstep]
      simp [oneTimeEnc, challCt, AEAD_Game_Real, SPComp.monad_bind_eq, sample_eq_liftPMF,
        ← liftPMF_bind_liftPMF, ← liftPMF_pure, SPComp.bind_assoc, SPComp.pure_bind]
    have hideal : liftPMF (oneTimeRun D true (.query m k)) =
        AEAD_Game_Ideal (oneTimeGuess k) := by
      rw [hstep]
      simp [oneTimeEnc, challCt, AEAD_Game_Ideal, SPComp.monad_bind_eq, sample_eq_liftPMF]
    rw [hreal, hideal]
    exact le_rfl

end OneTime

/-! ## The reduction of the last hop -/

section Red

variable {Sa W Ct AD : Type} [SampleableType W] [SampleableType Ct] [Fintype Sa] [Nonempty Sa]
  {Kt : Type} [SampleableType Kt]

/-- The simulator of the one-time reduction: encryptions and corruptions as in the final
hybrid, and the challenge as the query of the one-time encryption oracle. -/
noncomputable def fsCorrOneTimeImpl (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (h : FSLzSt Sa) :
    FSQuery W AD → OracleAdv (W × AD) (Option Ct) (FSAns Sa Ct × FSLzSt Sa)
  | .enc m => .rand (fsFinStep G h) fun x => .ret (.ct (D.encrypt x.1 m.1 m.2), x.2)
  | .chall m =>
    if !h.done && !h.corr then
      .query m fun a => match a with
        | some c => .ret (.ct c, { h with cur := none, pos := h.pos + 1, done := true })
        | none => .ret (.none, h)
    else .ret (.none, h)
  | .corrupt =>
    .rand (fsCurDist h.cur) fun s => .ret (.state s, { h with cur := some s, corr := true })

/-- **The one-time encryption reduction**: `B` run against `fsCorrOneTimeImpl`. -/
noncomputable def fsCorrOneTimeRed (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (B : OracleAdv (FSQuery W AD) (FSAns Sa Ct) Bool) :
    OracleAdv (W × AD) (Option Ct) Bool :=
  (OracleAdv.simulate (fsCorrOneTimeImpl G D) B fsLzInit).bind fun x => .ret x.1

omit [SampleableType W] [SampleableType Ct] in
/-- A step of the final hybrid keeps the challenge flag. -/
theorem fsFinStep_done (G : PRGDef Sa (Kt × Sa)) (h : FSLzSt Sa) :
    ∀ x ∈ (fsFinStep G h).support, x.2.done = h.done := by
  intro x hx
  unfold fsFinStep fsUStep fsGStep at hx
  split_ifs at hx <;>
  · obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    rfl

/-- **The final hybrid is the one-time game of `fsCorrOneTimeRed`**, with a real and with a
uniform challenge. -/
theorem fsFin_eq_oneTimeRun (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt) (ideal : Bool)
    (B : OracleAdv (FSQuery W AD) (FSAns Sa Ct) Bool) :
    fsFin G D ideal B = oneTimeRun D ideal (fsCorrOneTimeRed G D B) := by
  unfold fsFin oneTimeRun fsCorrOneTimeRed
  rw [OracleAdv.run_simulate_fst]
  refine (OracleAdv.run_map_fst_of_map_state_inv _ _ Prod.fst (fun x => x.2 = x.1.done)
    ?_ ?_ B (fsLzInit, false) rfl).symm
  · rintro ⟨h, u⟩ d (rfl : u = h.done) x hx
    cases d with
    | enc m =>
      simp only [OracleAdv.simOracle, fsCorrOneTimeImpl, OracleAdv.run_rand, OracleAdv.run_ret,
        PMF.map_bind, PMF.pure_map, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      exact (fsFinStep_done G h z hz).symm
    | chall m =>
      cases hd : h.done <;> cases hc : h.corr <;>
        simp [OracleAdv.simOracle, fsCorrOneTimeImpl, oneTimeOracle, hd, hc] at hx <;> grind
    | corrupt =>
      simp [OracleAdv.simOracle, fsCorrOneTimeImpl] at hx
      grind
  · rintro ⟨h, u⟩ d (rfl : u = h.done)
    cases d with
    | enc m =>
      simp [OracleAdv.simOracle, fsCorrOneTimeImpl, fsStepOracle, Function.comp_def, PMF.map]
    | chall m =>
      cases hd : h.done <;> cases hc : h.corr <;>
        simp [OracleAdv.simOracle, fsCorrOneTimeImpl, fsStepOracle, oneTimeOracle, oneTimeEnc,
          fsUStep, hd, hc, Function.comp_def, PMF.map]
    | corrupt =>
      simp [OracleAdv.simOracle, fsCorrOneTimeImpl, fsStepOracle, Function.comp_def, PMF.map]

/-- **The last hop from one-time encryption security.** For every AEAD, the final hybrids with
a real and with a uniform challenge are at most the one-time advantage of `fsCorrOneTimeRed`
apart. -/
theorem fsFin_advantage_le_oneTime (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (B : OracleAdv (FSQuery W AD) (FSAns Sa Ct) Bool) :
    Advantage (liftPMF (fsFin G D false B)) (liftPMF (fsFin G D true B)) ≤
      AEAD_OneTime_Advantage D (fsCorrOneTimeRed G D B) := by
  rw [fsFin_eq_oneTimeRun, fsFin_eq_oneTimeRun]
  exact advantage_oneTimeRun_le D _

/-- **FS-AEAD with corruption from PRG and one-time encryption security.** For every adversary
`B` with at most `q` encryption and challenge queries, the FS-AEAD advantage with corruption is
at most the PRG advantages of `fsCorrPRGRed G D b i B` at the positions `i < q` for both
challenge modes `b`, plus the one-time advantage of `fsCorrOneTimeRed G D B`. -/
theorem fsaead_corrupt_advantage_le_oneTime (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    (q : ℕ) (B : OracleAdv (FSQuery W AD) (FSAns Sa Ct) Bool)
    (hB : B.IsQueryBoundBy fsCost q) :
    FSAEAD_Corrupt_Advantage G D B ≤
      ∑ i ∈ Finset.range q, PRG_Advantage G (fsCorrPRGRed G D false i B) +
        ∑ i ∈ Finset.range q, PRG_Advantage G (fsCorrPRGRed G D true i B) +
          AEAD_OneTime_Advantage D (fsCorrOneTimeRed G D B) := by
  have hb : ∀ b, Advantage (liftPMF (fsHyb G D b 0 B)) (liftPMF (fsFin G D b B)) ≤
      ∑ i ∈ Finset.range q, PRG_Advantage G (fsCorrPRGRed G D b i B) := fun b => by
    rw [← fsHyb_eq_fsFin G D b q B hB]
    exact (HybridArgument.advantage_hybrid_dep_bool (fun i => liftPMF (fsHyb G D b i B)) q).trans
      (le_of_eq (Finset.sum_congr rfl fun i _ => advantage_fsHyb_succ G D b i B))
  have hf := fsFin_advantage_le_oneTime G D B
  unfold FSAEAD_Corrupt_Advantage
  rw [fsaead_corrupt_game_eq, fsaead_corrupt_game_eq]
  hop_chain [hb false, hb true, hf]

end Red

/-! ## Secure messaging with state corruption -/

section SM

variable {Sc Msg Key Rand RK Sa W Ct AD : Type} [Fintype Rand] [Nonempty Rand] [SampleableType W]
  [SampleableType Ct] [Fintype RK] [Nonempty RK] [Fintype Key] [Nonempty Key] [Fintype Sa]
  [Nonempty Sa] [DecidableEq RK] [DecidableEq Key] {Kt : Type} [SampleableType Kt]

/-- **Secure messaging with state corruption from CKA, PRF-PRNG, PRG and one-time encryption
security.** Under the hypotheses of `sm_corrupt_advantage_le`, for an adversary `A` whose
interactions ask at most `q` queries, the advantage against the double ratchet is at most the
CKA and PRF-PRNG terms of `sm_corrupt_advantage_le`, the PRG advantages of `fsCorrPRGRed G D b i`
for `i < q` and both challenge modes `b`, and the one-time advantage of `fsCorrOneTimeRed G D`,
the last two at the FS-AEAD reduction `smcFSRed C R G D ΔFS ΔPCS initP A`. -/
theorem sm_corrupt_advantage_le_oneTime (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (hS : CKACoins.Sound C) (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt)
    {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 1 ≤ ΔPCS) (A : SMCorruptAdv Sc Msg RK Sa W Ct AD)
    (q : ℕ) (hA : ∀ t m, (A.play t m).IsQueryBound q) :
    SM_Corrupt_Advantage C R G D ΔFS ΔPCS A ≤
      ∑ b : Bool, CKA_Corrupt_Advantage C ΔFS ΔPCS (smcCKARed R G D b A) +
        ∑ b : Bool, PRFPRNG_Advantage R (smcRootRed C R G D ΔFS ΔPCS b initP A) +
        (∑ i ∈ Finset.range q,
            PRG_Advantage G (fsCorrPRGRed G D false i (smcFSRed C R G D ΔFS ΔPCS initP A)) +
          ∑ i ∈ Finset.range q,
            PRG_Advantage G (fsCorrPRGRed G D true i (smcFSRed C R G D ΔFS ΔPCS initP A)) +
          AEAD_OneTime_Advantage D
            (fsCorrOneTimeRed G D (smcFSRed C R G D ΔFS ΔPCS initP A))) := by
  refine (sm_corrupt_advantage_le C hS initP hinit R G D hFS hPCS A).trans ?_
  gcongr
  exact fsaead_corrupt_advantage_le_oneTime G D q _
    (smcFSRed_isQueryBoundBy C R G D ΔFS ΔPCS initP A q hA)

/-- **The ACD construction with message headers from CKA, PRF-PRNG, PRG and one-time encryption
security.** The bound of `sm_corrupt_advantage_le_oneTime` at the wrapper adversary
`A.toHdr hdrAD`, for the advantage of `A` against `acdHdrSM C R G D hdrAD`. -/
theorem acdHdrSM_corruptAdvantage_le_oneTime (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (hS : CKACoins.Sound C) {J : Sc → Sc → Prop} (hJ : CKACorrect C J)
    (initP : PMF (Msg × Sc × Sc)) (hinit : C.init = liftPMF initP)
    (hJi : ∀ i ∈ initP.support, J i.2.1 i.2.2) (R : PRGDef (RK × Key) (RK × Sa))
    (G : PRGDef Sa (Kt × Sa)) (D : AEADDef W Ct AD Kt) (hdrAD : W → (Msg × ℕ) × ℕ → AD)
    {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 1 ≤ ΔPCS)
    (A : SMSchemeAdv Msg W Ct (SMHdrSt Sc RK Sa Msg)) (q : ℕ)
    (hA : ∀ t T, (A.play t T).IsQueryBound q) :
    (acdHdrSM C R G D hdrAD).corruptAdvantage ΔFS ΔPCS A ≤
      ∑ b : Bool, CKA_Corrupt_Advantage C ΔFS ΔPCS (smcCKARed R G D b (A.toHdr hdrAD)) +
        ∑ b : Bool, PRFPRNG_Advantage R (smcRootRed C R G D ΔFS ΔPCS b initP (A.toHdr hdrAD)) +
        (∑ i ∈ Finset.range q, PRG_Advantage G
            (fsCorrPRGRed G D false i (smcFSRed C R G D ΔFS ΔPCS initP (A.toHdr hdrAD))) +
          ∑ i ∈ Finset.range q, PRG_Advantage G
            (fsCorrPRGRed G D true i (smcFSRed C R G D ΔFS ΔPCS initP (A.toHdr hdrAD))) +
          AEAD_OneTime_Advantage D
            (fsCorrOneTimeRed G D (smcFSRed C R G D ΔFS ΔPCS initP (A.toHdr hdrAD)))) := by
  rw [acdHdrSM_corruptAdvantage_eq C hJ initP hinit hJi]
  exact sm_corrupt_advantage_le_oneTime C hS initP hinit R G D hFS hPCS _ q
    (SMSchemeAdv.toHdr_play_isQueryBound hdrAD hA)

end SM

/-! ## The message encryption of the Signal double ratchet -/

section Signal

open CatCrypt.Crypto.PRPPRF
open CatCrypt.Crypto.Signal.DoubleRatchet.Primitives
open CatCrypt.Crypto.Signal.DoubleRatchet.DeployedAEAD
open CatCrypt.Crypto.Constructions.CBCINDCPA
open CatCrypt.Crypto.Libcrux.ConcreteInstances

/-- **The one-time term at the message encryption of the Signal double ratchet.** For the
specification functions `S` and plaintexts of `ptLen` bytes, the one-time advantage of a tree
`A` is at most the mean over its message of the bound of `deployed_aead_advantage_le`: the PRG
advantage of the key expansion, the PRP advantage of AES-256 with `n(n-1) / 2^128` for the `n`
blocks, and the PRF advantage of the tag. -/
theorem signalMsg_oneTime_advantage_le (S : MsgSpecFns) (ptLen : ℕ)
    (A : OracleAdv (MsgWord ptLen × MsgWord ptLen)
      (Option ((Fin (nBlocks ptLen) → Vector UInt8 16) × Vector UInt8 8)) Bool) :
    AEAD_OneTime_Advantage (signalMsgAEAD (signalMsgCipher S ptLen)) A ≤
      oneTimeMean (fun m B =>
        PRG_Advantage (derivePRG (signalMsgCipher S ptLen))
            (msgKeyRed (signalMsgCipher S ptLen) m.1 m.2 B) +
          (PRP_q_Advantage S.aes256Encrypt
              (cbcRorAdv (msgCbcAdv (signalMsgCipher S ptLen) m.1 m.2 B)) +
            ((nBlocks ptLen * (nBlocks ptLen - 1) : ℕ) : ℝ≥0∞) /
              Fintype.card (Vector UInt8 16)) +
          PRF_q_Advantage (signalMsgCipher S ptLen).T (msgTagRed m.2 B)) A :=
  AEAD_OneTime_Advantage_le _ (fun m B => deployed_aead_advantage_le S ptLen m.1 m.2 B) A

end Signal

end CatCrypt.Crypto.Messaging
