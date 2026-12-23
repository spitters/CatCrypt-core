/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.TLSSquareKSVert
public import CatCryptCore.Crypto.AKE.TLSSquareKSColl

/-!
# The hit term of the TLS key-schedule square at the expand functions

The hit term `hitKS` of the vertical bound `tlsKSVertBound` is the probability that a dishonest
registration at an output name meets a value logged with honest keys only, in the ideal game,
where pattern `F` aborts at such a registration. This file bounds it by the pre-image advantage
of the expand functions and a collision term.

The flag of `outPkgHit` is not the bad event of `out_node_le`: the flag is a transition of the
ideal game at pattern `F`, the bad event `outBad` a property of the final state of the modular
game at pattern `D`. The bridge has three steps.

* `hitProbI_le_outBadD`: the two patterns agree on every transition that is not a disagreement
  `outDis` (`isum_F_D_agree`), so the flag of `outDis` has the same probability in both runs
  (`OracleAdv.run_flagWhen_prob_eq`); a hit is a disagreement (`outDis_of_hit`), and in the run
  at pattern
  `D` a disagreement creates the bad event `outBad`, which persists (`isumP_D_outBad`).
* `outBadD_eq_modG`: that run is the run of the modular game `modG` at pattern `D` on the
  output names against the hop reduction at no name.
* `hitProbI_le_pre`: `outHD_le_pre` and `outHH_le` bound the bad event.

For TLS 1.3, `hitKS_le_pre` bounds `hitKS` by the pre-image advantage of `xpdScheme` at the
finder `hitPreRed` plus `q² · collProb u id`.

The remainder `splitGapKS` of the vertical direction is bounded by the widened collision term
`tlsCollBound2`, twice `TLSSquareGDH.tlsCollBound`. `tlsKSVertBound2` is `tlsKSVertBound` at that
term; `simGapKS_le_of_splitGap2` bounds `simGapKS` by it from the bound of the remainder, and
`tlsKS_realizesSim_of_splitGap2` is the composite of the square at `tlsKSVertBound2`.
`tlsKS_realizesSim_of_splitGap_pre` is the composite at `tlsKSVertBoundPre`, which is
`tlsKSVertBound2` with the bound of `hitKS_le_pre` in place of `hitKS`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KeySchedule

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open CatCrypt.Crypto.TLS.KeySchedule (Pat patAct)
open scoped ENNReal

section Disagree

variable {N L SH SQ SA W A Hs Sec : Type} [DecidableEq N] [DecidableEq L] [DecidableEq SH]
  [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec]

/-- **The disagreement of patterns `F` and `D` in one step of a key package**: a registration at
a free handle whose value is logged, read from the query for a dishonest key and from the
outcome for an honest key. -/
def badFD (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec)
    (z : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec) : Prop :=
  match q with
  | .set h hon k =>
    σ.tab h = none ∧
      if hon = true then z.1 = .abort ∨ ∃ v b, z.2.tab h = some (v, b) ∧ logHonP σ.log v ≠ none
      else logHonP σ.log k = some true
  | _ => False

/-- **Patterns `F` and `D` give every outcome outside `badFD` the same mass.** -/
theorem keyStep_F_D_agree (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal evl : Bool) (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec)
    (z : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec) (hz : ¬ badFD σ q z) :
    keyStep (SA := SA) u f dom ideal evl .F σ q z = keyStep u f dom ideal evl .D σ q z := by
  cases q with
  | set h hon k =>
    simp only [keyStep]
    rcases ht : σ.tab h with _ | x
    · simp only [PMF.map_apply]
      refine tsum_congr fun v => ?_
      by_cases hl : logHonP σ.log v = none
      · unfold regK
        rw [hl]
      · obtain ⟨hon', hh⟩ : ∃ hon', logHonP σ.log v = some hon' := Option.ne_none_iff_exists'.1 hl
        cases hon <;> cases hon'
        · unfold regK
          rw [hh]
          simp [patAct]
          grind
        · -- dishonest key at a value logged with honest entries only
          by_cases hv : v = k
          · subst hv
            exact absurd ⟨ht, by simpa using hh⟩ hz
          · simp [hv]
        · -- honest key at a logged value
          have hF : regK (SA := SA) .F σ h true v = (.abort, σ) := by simp [regK, hh, patAct]
          have hz1 : z ≠ regK (SA := SA) .F σ h true v := by
            rintro rfl
            exact hz ⟨ht, by simp [hF]⟩
          have hz2 : z ≠ regK (SA := SA) .D σ h true v := by
            rintro rfl
            refine hz ⟨ht, ?_⟩
            simp only [ite_true]
            right
            refine ⟨v, true, ?_, hl⟩
            simp [regK, hh, patAct]
          simp [hz1, hz2]
        · have hF : regK (SA := SA) .F σ h true v = (.abort, σ) := by simp [regK, hh, patAct]
          have hz1 : z ≠ regK (SA := SA) .F σ h true v := by
            rintro rfl
            exact hz ⟨ht, by simp [hF]⟩
          have hz2 : z ≠ regK (SA := SA) .D σ h true v := by
            rintro rfl
            refine hz ⟨ht, ?_⟩
            simp only [ite_true]
            right
            refine ⟨v, true, ?_, hl⟩
            simp [regK, hh, patAct]
          simp [hz1, hz2]
    · rfl
  | _ => rfl

end Disagree

/-- Two maps of one function agree at a point when the two distributions agree at every preimage. -/
theorem map_apply_congr' {α β : Type} (f : α → β) (p p' : PMF α) (b : β)
    (h : ∀ a, b = f a → p a = p' a) : (p.map f) b = (p'.map f) b := by
  simp only [PMF.map_apply]
  exact tsum_congr fun a => by
    split_ifs with hb
    · exact h a hb
    · rfl

section DRun

variable {N L SH SQ SA W A Hs Sec : Type} [DecidableEq N] [DecidableEq L] [DecidableEq SH]
  [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec]

/-- **A step of a key package at pattern `D`** keeps a duplicate with an honest entry in the log,
and a disagreement `badFD` creates one. -/
theorem keyStep_D_dup (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal evl : Bool) (σ : KPSt N L SH W A Hs Sec) (q : CQ N L SH SQ W A Hs Sec)
    (z : CA N SH SA A Hs Sec × KPSt N L SH W A Hs Sec)
    (hz : z ∈ (keyStep u f dom ideal evl .D σ q).support) :
    (dupH σ.log = true → dupH z.2.log = true) ∧ (badFD σ q z → dupH z.2.log = true) := by
  refine ⟨fun hd => ?_, fun hb => ?_⟩
  · rcases keyStep_log u f dom ideal evl .D σ q z hz with e | ⟨h, hon, k, k', -, -, -, e⟩
    · rw [e]; exact hd
    · rw [e, dupH_append, hd, Bool.true_or]
  · cases q with
    | set h hon k =>
      obtain ⟨ht, hb⟩ := hb
      simp only [keyStep, ht] at hz
      obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
      cases hon with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hb
        simp only [Bool.and_false, Bool.false_eq_true, ite_false, PMF.support_pure,
          Set.mem_singleton_iff] at hv
        subst hv
        obtain ⟨e, he, hk, hh⟩ := logHonP_some _ _ _ hb
        have hput : (regK (SA := SA) .D σ h false v).2.log = σ.log ++ [(h, v, false)] := by
          unfold regK
          rw [hb]
          simp [patAct]
        rw [hput, dupH_append]
        simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact Or.inr ⟨e, he, by simp [hh], hk⟩
      | true =>
        simp only [ite_true] at hb
        have hput : regK (SA := SA) .D σ h true v = (.hdl h,
            { σ with tab := Function.update σ.tab h (some (v, true)),
                     log := σ.log ++ [(h, v, true)] }) := by
          unfold regK
          split <;> simp [patAct]
        rw [hput] at hb ⊢
        rcases hb with hb | ⟨v', b, htab, hl⟩
        · cases hb
        · simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at htab
          obtain ⟨rfl, -⟩ := htab
          obtain ⟨hon', hh⟩ := Option.ne_none_iff_exists'.1 hl
          obtain ⟨e, he, hk, -⟩ := logHonP_some _ _ _ hh
          simp only [dupH_append, Bool.or_eq_true, List.any_eq_true, Bool.true_or,
            Bool.and_eq_true, decide_eq_true_eq, true_and]
          exact Or.inr ⟨e, he, hk⟩
    | _ => exact hb.elim

end DRun

section Composite

variable {N L SH SQ SA W A Hs Sec : Type} [DecidableEq N] [DecidableEq L] [DecidableEq SH]
  [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec] [Fintype N]
  (I : KDInst N L SH SQ SA W A Hs Sec)

/-- The patterns of the ideal configuration with `D` at the output names. -/
def patD : N → Pat := ((cfgIdeal I).pat I.G.out .D).P

/-- **The disagreement of the ideal indexed sum and its pattern-`D` variant** in one transition:
a disagreement `badFD` of the key package of an output name. -/
def outDis (s : isumState (comp I (cfgIdeal I))) (d : HQ N L SH SQ W A Hs Sec)
    (x : HA N SH SA A Hs Sec × isumState (comp I (cfgIdeal I))) : Prop :=
  match d with
  | ⟨.key n, q⟩ => I.G.out n = true ∧
      badFD (kpOf I (cfgIdeal I) s n) q (x.1.2, kpOf I (cfgIdeal I) x.2 n)
  | _ => False

open Classical in
noncomputable instance (s : isumState (comp I (cfgIdeal I))) (d : HQ N L SH SQ W A Hs Sec)
    (x : HA N SH SA A Hs Sec × isumState (comp I (cfgIdeal I))) : Decidable (outDis I s d x) :=
  Classical.propDecidable _

/-- **The ideal indexed sum and its variant at pattern `D` on the output names agree** on every
transition that is not a disagreement `outDis`. -/
theorem isum_F_D_agree (s : isumState (comp I (cfgIdeal I))) (d : HQ N L SH SQ W A Hs Sec)
    (y : HA N SH SA A Hs Sec × isumState (comp I (cfgIdeal I))) (hy : ¬ outDis I s d y) :
    isumOracle (comp I (cfgIdeal I)) s d y = isumP I (cfgIdeal I) (patD I) s d y := by
  obtain ⟨j, q⟩ := d
  cases j with
  | hash => rfl
  | src m => rfl
  | key n =>
    have e1 : isumOracle (comp I (cfgIdeal I)) s ⟨.key n, q⟩ =
        (lazyStep (keyPkg (SQ := SQ) (SA := SA) I.u (I.f n) (I.G.dom n) (I.zeroOf n)
          ((cfgIdeal I).I n) ((cfgIdeal I).E n) ((cfgIdeal I).P n)) (s (.key n)) q).map
          fun r => ((⟨.key n, r.1⟩ : HA N SH SA A Hs Sec), Function.update s (.key n) r.2) := rfl
    have e2 : isumP I (cfgIdeal I) (patD I) s ⟨.key n, q⟩ =
        (lazyStep (keyPkg (SQ := SQ) (SA := SA) I.u (I.f n) (I.G.dom n) (I.zeroOf n)
          ((cfgIdeal I).I n) ((cfgIdeal I).E n) (patD I n)) (s (.key n)) q).map
          fun r => ((⟨.key n, r.1⟩ : HA N SH SA A Hs Sec), Function.update s (.key n) r.2) := rfl
    rw [e1, e2]
    by_cases hout : I.G.out n = true
    · have hP : (cfgIdeal I).P n = .F := cfgIdeal_P_out I n hout
      have hD : patD I n = .D := by simp [patD, Cfg.pat, hout]
      refine map_apply_congr' _ _ _ _ fun z hzy => ?_
      rw [lazyStep_comp_key, lazyStep_comp_key]
      refine map_apply_congr' _ _ _ _ fun w hzw => ?_
      have hb : ¬ badFD (s (.key n)).2 q w := fun hb => hy (by
        subst hzw
        subst hzy
        exact ⟨hout, by grind [kpOf]⟩)
      rw [hP, hD]
      exact keyStep_F_D_agree (SA := SA) I.u (I.f n) (I.G.dom n) ((cfgIdeal I).I n)
        ((cfgIdeal I).E n) (s (.key n)).2 q w hb
    · have hD : patD I n = (cfgIdeal I).P n := by simp [patD, Cfg.pat, hout]
      rw [hD]

/-- **A step of the indexed sum at pattern `D` on the output names** keeps the bad event
`outBad` of the output node, and a disagreement `outDis` creates it. -/
theorem isumP_D_outBad (s : isumState (comp I (cfgIdeal I))) (d : HQ N L SH SQ W A Hs Sec)
    (x : HA N SH SA A Hs Sec × isumState (comp I (cfgIdeal I)))
    (hx : x ∈ (isumP I (cfgIdeal I) (patD I) s d).support) :
    (outBad I (cfgIdeal I) s = true → outBad I (cfgIdeal I) x.2 = true) ∧
      (outDis I s d x → outBad I (cfgIdeal I) x.2 = true) := by
  obtain ⟨j, q⟩ := d
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
  have hkey : ∀ n, stepP I (cfgIdeal I) (patD I) (.key n) (s (.key n)) q =
      (keyStep (SA := SA) I.u (I.f n) (I.G.dom n) ((cfgIdeal I).I n) ((cfgIdeal I).E n)
        (patD I n) (s (.key n)).2 q).map fun r => (r.1, (some (), r.2)) := fun n =>
    lazyStep_comp_key I (cfgIdeal I) n I.u (patD I n) (s (.key n)) q
  refine ⟨fun hb => ?_, fun hd => ?_⟩
  · simp only [outBad, decide_eq_true_eq] at hb ⊢
    obtain ⟨n, hn, hd⟩ := hb
    refine ⟨n, hn, ?_⟩
    by_cases hj : j = .key n
    · subst hj
      rw [kpOf_upd_self]
      rw [hkey n] at hr
      obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      rcases keyStep_log _ _ _ _ _ _ _ q z hz with e | ⟨h, hon, k, k', -, -, -, e⟩
      · exact e ▸ hd
      · rw [e, dupH_append]
        exact Bool.or_eq_true_iff.2 (Or.inl hd)
    · rw [kpOf_upd_ne I _ _ _ _ hj]
      exact hd
  · cases j with
    | key n =>
      obtain ⟨hout, hb⟩ := hd
      simp only [outBad, decide_eq_true_eq]
      refine ⟨n, hout, ?_⟩
      have hD : patD I n = .D := by simp [patD, Cfg.pat, hout]
      rw [hkey n, hD] at hr
      obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      rw [kpOf_upd_self]
      refine (keyStep_D_dup _ _ _ _ _ _ q z hz).2 ?_
      rw [kpOf_upd_self] at hb
      exact hb
    | hash => exact hd.elim
    | src m => exact hd.elim

end Composite

section Hit

variable {N L SH SQ SA W A Hs Sec : Type} [DecidableEq N] [DecidableEq L] [DecidableEq SH]
  [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec] [Fintype N]
  (I : KDInst N L SH SQ SA W A Hs Sec)

/-- **The hit probability of the ideal game as a flagged run of the indexed sum** of the
components at the ideal configuration, against `isumAdv I Y`. -/
theorem hitProbI_eq_isum (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    hitProbI I Y =
      ((OracleAdv.run (((KeyedGame.isum (comp I (cfgIdeal I))).flagged
          (isumSplitBad (outIx I) (hitBadI I))).oracle ()) (isumAdv I Y)
          ((KeyedGame.isum (comp I (cfgIdeal I))).init, false)).map
            (fun x => (x.1, x.2.2))).toOuterMeasure {y | y.2 = true} := by
  have h3 := run_latch_isum_split_flag (Qi := fun _ : Ix N => CQ N L SH SQ W A Hs Sec)
    (Ai := fun _ : Ix N => CA N SH SA A Hs Sec) (outIx I) (comp I (cfgIdeal I)) (hitBadI I) endA
    deadA (fun b => .inr ⟨⟨.hash, not_outIx_hash I⟩, if b then .win else .abort⟩) (fun _ => rfl)
    ((layer I allN).simRed ((outL I).simRed Y))
  have h3' := congrArg (fun p => p.toOuterMeasure {y | y.2 = true}) h3
  simp only at h3'
  rw [hitProbI_eq]
  unfold isumAdv
  rw [h3']
  unfold hubSim
  rw [OProt.simRed_rename]
  rfl

/-- A hit of the ideal game is a disagreement `outDis`. -/
theorem outDis_of_hit (s : isumState (comp I (cfgIdeal I))) (d : HQ N L SH SQ W A Hs Sec)
    (x : HA N SH SA A Hs Sec × isumState (comp I (cfgIdeal I)))
    (h : isumSplitBad (outIx I) (hitBadI I) s d = true) : outDis I s d x := by
  obtain ⟨j, q⟩ := d
  by_cases hj : outIx I j
  · simp only [isumSplitBad, isumSplitQ, hj, dite_true] at h
    obtain ⟨n, rfl, hout⟩ := hj
    cases q with
    | set g hon k =>
      cases hon with
      | true => simp [hitBadI] at h
      | false =>
        simp only [hitBadI, Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at h
        exact ⟨hout, h.1, by simpa [kpOf] using h.2⟩
    | _ => simp [hitBadI] at h
  · simp [isumSplitBad, isumSplitQ, hj] at h

/-- **The hit probability of the ideal game is at most the bad event of the output node** in the
run of the indexed sum at pattern `D` on the output names (identical until `outDis`). -/
theorem hitProbI_le_outBadD (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    hitProbI I Y ≤
      ((OracleAdv.run (isumP I (cfgIdeal I) (patD I)) (isumAdv I Y)
          (KeyedGame.isum (comp I (cfgIdeal I))).init).map
        fun y => outBad I (cfgIdeal I) y.2) true := by
  rw [hitProbI_eq_isum, PMF.toOuterMeasure_map_apply, flagged_eq_flagWhen]
  have e : (fun x : Bool × (isumState (comp I (cfgIdeal I)) × Bool) => (x.1, x.2.2)) ⁻¹'
      {y | y.2 = true} = {y | y.2.2 = true} := rfl
  rw [e]
  refine (OracleAdv.run_flagWhen_mono _ _ (fun s d x => outDis I s d x)
    (fun s d x h => outDis_of_hit I s d x h) _ _).trans ?_
  rw [OracleAdv.run_flagWhen_prob_eq (fun s d x => outDis I s d x) _ (isumP I (cfgIdeal I) (patD I))
    (isum_F_D_agree I)]
  have hinv := OracleAdv.run_support_inv
    (OracleAdv.flagWhen (fun s d x => outDis I s d x) (isumP I (cfgIdeal I) (patD I)))
    (fun st => st.2 = true → outBad I (cfgIdeal I) st.1 = true)
    (fun st d x hst hx => by
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
      have h2 := isumP_D_outBad I st.1 d y hy
      intro hf
      rcases Bool.or_eq_true_iff.1 hf with hf | hf
      · exact h2.1 (hst hf)
      · exact h2.2 (of_decide_eq_true hf))
    (isumAdv I Y) ((KeyedGame.isum (comp I (cfgIdeal I))).init, false)
    (fun h => absurd h Bool.false_ne_true)
  rw [← OracleAdv.run_flagWhen_map (fun s d x => outDis I s d x)
      (isumP I (cfgIdeal I) (patD I)) _ _ false,
    PMF.map_comp, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  refine PMF.toOuterMeasure_mono _ fun y hy => ?_
  exact hinv y hy.2 hy.1

/-- The bad event of the output node in a run of a modular game over the components `K`, read
through the views `vw` of the key packages. -/
noncomputable def outBadK (K : Ix N → KeyedGame (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec))
    (vw : ∀ n, (K (.key n)).State → KPSt N L SH W A Hs Sec)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) : ℝ≥0∞ :=
  ((((latch (KeyedGame.isum K) endA deadA).over (layer I noN)).keyDist.bind fun k =>
      OracleAdv.run (((latch (KeyedGame.isum K) endA deadA).over (layer I noN)).oracle k) B
        ((latch (KeyedGame.isum K) endA deadA).over (layer I noN)).init).map
    fun y => decide (∃ n, I.G.out n = true ∧ dupH (vw n (y.2.2.2 (.key n)).2).log = true)) true

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] in
/-- The bad event `outBadK` along an equation of the components and a matching view. -/
theorem outBadK_congr (K₁ K₂ : Ix N → KeyedGame (CQ N L SH SQ W A Hs Sec) (CA N SH SA A Hs Sec))
    (h : K₁ = K₂) (vw₁ : ∀ n, (K₁ (.key n)).State → KPSt N L SH W A Hs Sec)
    (vw₂ : ∀ n, (K₂ (.key n)).State → KPSt N L SH W A Hs Sec) (hv : HEq vw₁ vw₂)
    (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    outBadK I K₁ vw₁ B = outBadK I K₂ vw₂ B := by
  subst h
  obtain rfl := eq_of_heq hv
  rfl

/-- **The run of the indexed sum at pattern `D` under the latch and the layer of no name is the
run of the modular game at pattern `D` on the output names**, on the bad event of the output
node. -/
theorem outBadD_eq_modG (B : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    ((OracleAdv.run (isumP I (cfgIdeal I) (patD I))
        ((latchProt endA deadA).simRed ((layer I noN).simRed B))
          (KeyedGame.isum (comp I (cfgIdeal I))).init).map
        fun y => outBad I (cfgIdeal I) y.2) true =
      (((modG I ((cfgIdeal I).pat I.G.out .D) noN).keyDist.bind fun k =>
        OracleAdv.run ((modG I ((cfgIdeal I).pat I.G.out .D) noN).oracle k) B
          (modG I ((cfgIdeal I).pat I.G.out .D) noN).init).map
        fun y => outBad I ((cfgIdeal I).pat I.G.out .D) y.2.2.2) true := by
  have e1 : (((modG I ((cfgIdeal I).pat I.G.out .D) noN).keyDist.bind fun k =>
        OracleAdv.run ((modG I ((cfgIdeal I).pat I.G.out .D) noN).oracle k) B
          (modG I ((cfgIdeal I).pat I.G.out .D) noN).init).map
        fun y => outBad I ((cfgIdeal I).pat I.G.out .D) y.2.2.2) true =
      outBadK I (comp I ((cfgIdeal I).pat I.G.out .D))
        (fun _ (s : KPSt N L SH W A Hs Sec) => s) B := rfl
  rw [e1, outBadK_congr I _ (compPat I (cfgIdeal I) (patD I)) (comp_pat_eq I _ _ _)
    (fun _ (s : KPSt N L SH W A Hs Sec) => s) (fun _ (s : KPSt N L SH W A Hs Sec) => s) HEq.rfl]
  rw [run_simRed_state, run_simRed_state, PMF.map_comp, PMF.map_comp]
  unfold outBadK
  simp only [KeyedGame.over]
  exact (congrArg (fun p => (PMF.map _ p) true) (PMF.pure_bind () _)).symm ▸ rfl

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [Fintype N] in
/-- The adversary of the indexed sum is the latch and the layer of no name over the reduction of
the hop at no name. -/
theorem isumAdv_eq_hopRed (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool) :
    isumAdv I Y = (latchProt endA deadA).simRed ((layer I noN).simRed (hopRed I noN Y)) := by
  unfold isumAdv hopRed
  rw [layer_simRed_split I noN]

/-- **The hit term is at most the pre-image advantage of the output node plus a collision
term.** The hit probability of the ideal game against `Y` is at most the advantage of the
pre-image finder `outPreRed` over the hop reduction of `Y` at the configuration with pattern
`D` at the output names, plus `q² · collProb u id` for a query bound `q` of the hop
reduction. -/
theorem hitProbI_le_pre [Fintype Sec] [Nonempty Sec] (T : N → Bool) (d0 : CollIn I T)
    (hO : ∀ n, I.G.out n = true → I.G.isXpd n = true)
    (hOT : ∀ n, I.G.out n = true → T n = true)
    (hI : ∀ n, I.G.out n = true → (cfgIdeal I).I n = true)
    (hz : ∀ n, I.G.out n = true → I.G.zeroH n = false) (q : ℕ)
    (Y : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) Bool)
    (hq : (hopRed I noN Y).IsQueryBound q) :
    hitProbI I Y ≤
      preAdv I.u ((collScheme I T).hash ())
          (outPreRed I ((cfgIdeal I).pat I.G.out .D) T d0 (hopRed I noN Y)) +
        (q : ℝ≥0∞) ^ 2 * CryptoVerifLogic.collProb I.u id := by
  refine (hitProbI_le_outBadD I Y).trans ?_
  rw [isumAdv_eq_hopRed, outBadD_eq_modG]
  refine (PMF.map_apply_true_le_add _ _ _ _ fun x _ hx => (outBad_split I _ _ hx).symm).trans ?_
  exact add_le_add (outHD_le_pre I ((cfgIdeal I).pat I.G.out .D) T d0 hO hOT hI hz Y)
    (outHH_le I ((cfgIdeal I).pat I.G.out .D) hI hz q (hopRed I noN Y) hq)

end Hit

end CatCrypt.Crypto.KeySchedule

namespace CatCrypt.Crypto.AKE.TLSSquareKSVert

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.TLS.KeySchedule (Par KSName xpdScheme)
open CatCrypt.Crypto.CryptoVerifLogic (collProb)
open CatCrypt.Crypto.AKE.TLSSquare
open CatCrypt.Crypto.AKE.TLSSquareKS
open CatCrypt.GameLang CatCrypt.GameLang.Lib
open scoped ENNReal

section HitPre

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The pre-image finder of the expand functions of the hit term at an environment: the finder
`outPreRed` of the output node at the ideal configuration with pattern `D` at the output
names, over the hop reduction of the reduction of the environment against the handshake. -/
noncomputable def hitPreRed {ζ : Type}
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    OracleAdv Unit Sec (xpdScheme π.F).Input :=
  tlsXpdPre π (tlsT2 π)
    (outPreRed (tlsInst π) ((cfgIdeal (tlsInst π)).pat (tlsInst π).G.out .D) (tlsT2 π) (tlsD2 π)
      (hopRed (tlsInst π) noN ((hsKS (Hs := Hs) A π.F.a0 true).reduction Z)))

/-- **The hit term of the vertical bound is at most the pre-image advantage of the expand
functions plus a collision term**, for output names that are expanded names and a query bound
`q` of the hop reduction of the reduction of the environment against the handshake. -/
theorem hitKS_le_pre (hOx : ∀ n, π.O n = true → (tlsInst π).G.isXpd n = true) {ζ : Type}
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) (q : ℕ)
    (hq : (hopRed (tlsInst π) noN ((hsKS (Hs := Hs) A π.F.a0 true).reduction Z)).IsQueryBound q) :
    hitKS A π Z ≤
      preAdv π.u ((xpdScheme π.F).hash ()) (hitPreRed A π Z) +
        (q : ℝ≥0∞) ^ 2 * collProb π.u id := by
  rw [hitKS_eq_hitProbI]
  have hI : ∀ n, (tlsInst π).G.out n = true → (cfgIdeal (tlsInst π)).I n = true := fun n hn =>
    seqOf_I_mono' _ _ _ n 9 _ (by change 9 ≤ 10; omega) (tls_out_cfg π n (hOx n hn)).2.1
  exact (hitProbI_le_pre (tlsInst π) (tlsT2 π) (tlsD2 π) hOx hOx hI
    (fun n hn => (tls_out_cfg π n (hOx n hn)).2.2) q _ hq).trans
    (add_le_add (tls_pre_xpd_le π (tlsT2 π) (fun _ h => h) _) le_rfl)

/-- **The bound of the vertical direction at the widened collision term**: `tlsKSVertBound`
with `tlsCollBound2` in place of `TLSSquareGDH.tlsCollBound`, the bound that the remainder
`splitGapKS` meets. -/
noncomputable def tlsKSVertBound2 (Sc : Type) [Fintype Sc] {ζ : Type}
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) : ℝ≥0∞ :=
  KeyedGame.advantage (mkPRF2L A.fin (2 * Z.input.rounds + 1))
      (mkPRF2R Tr Sec (2 * Z.input.rounds + 1)) (finRedKS A π (2 * Z.input.rounds) Z) +
    tlsCollBound2 Sc Z.input.rounds +
    hitKS A π Z +
    ((6 * Z.input.rounds : ℕ) : ℝ≥0∞) ^ 2 * collProb π.u id

theorem tlsKSVertBound_le_tlsKSVertBound2 (Sc : Type) [Fintype Sc] {ζ : Type}
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    tlsKSVertBound A π Sc Z ≤ tlsKSVertBound2 A π Sc Z := by
  unfold tlsKSVertBound tlsKSVertBound2
  gcongr
  exact tlsCollBound_le_tlsCollBound2 Sc _

/-- **The bound `tlsKSVertBound2` of `simGapKS` from the bound of the remainder by
`tlsCollBound2`**, by the argument of `simGapKS_le_of_splitGap`. -/
theorem simGapKS_le_of_splitGap2 {Sc : Type} [Fintype Sc]
    (hO : ∀ n ∈ ([.CHT, .SHT, .CAT, .SAT, .EAM, .RM] : List KSName), π.O n = true)
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ)
    (hC : splitGapKS A π Z ≤ tlsCollBound2 Sc Z.input.rounds) :
    simGapKS A π Z ≤ tlsKSVertBound2 A π Sc Z := by
  by_cases hr : Z.input.rounds = 0
  · rw [simGapKS_rounds_zero A π Z hr]
    exact bot_le
  · refine (simGapKS_le_split_one A π hO Z).trans ?_
    unfold tlsKSVertBound2
    calc _ ≤ (hitKS A π Z + 8 * ((Z.input.rounds : ℝ≥0∞) + 1) ^ 2 * collProb π.u id) +
          tlsCollBound2 Sc Z.input.rounds := add_le_add_right hC _
      _ ≤ (hitKS A π Z + ((6 * Z.input.rounds : ℕ) : ℝ≥0∞) ^ 2 * collProb π.u id) +
          tlsCollBound2 Sc Z.input.rounds := by
        gcongr
        exact eight_succ_sq_le Z.input.rounds hr
      _ = 0 + tlsCollBound2 Sc Z.input.rounds + hitKS A π Z +
          ((6 * Z.input.rounds : ℕ) : ℝ≥0∞) ^ 2 * collProb π.u id := by ring
      _ ≤ _ := by
        gcongr
        exact zero_le

/-- **The composite of the square at `tlsKSVertBound2`**, from the bound of the remainder by
`tlsCollBound2`. -/
theorem tlsKS_realizesSim_of_splitGap2 {Sc : Type} [Fintype Sc]
    (hO : ∀ n ∈ ([.CHT, .SHT, .CAT, .SAT, .EAM, .RM] : List KSName), π.O n = true)
    (hC : ∀ (ζ : Type) (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ),
      splitGapKS A π Z ≤ tlsCollBound2 Sc Z.input.rounds) :
    RealizesSim (tlsRealKS A π) (F_AKEImp (SPComp.sample (TKey Sec)) srvImp true)
      (tlsSimKS A π)
      (fun _ Z => ksBound (tlsInst π) ((hsKS (Hs := Hs) A π.F.a0 false).reduction Z) +
        (sigGapKS A π Z + tlsKSVertBound2 A π Sc Z)) :=
  tlsKS_realizesSim_of_gap A π (fun _ Z => tlsKSVertBound2 A π Sc Z)
    (fun _ Z => simGapKS_le_of_splitGap2 A π hO Z (hC _ Z))

/-- **The bound of the vertical direction with the hit term at the expand functions**:
`tlsKSVertBound2` with `hitKS` replaced by the bound of `hitKS_le_pre` at the query bound
`q ζ Z`. -/
noncomputable def tlsKSVertBoundPre (Sc : Type) [Fintype Sc]
    (q : (ζ : Type) → Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ → ℕ) {ζ : Type}
    (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) : ℝ≥0∞ :=
  KeyedGame.advantage (mkPRF2L A.fin (2 * Z.input.rounds + 1))
      (mkPRF2R Tr Sec (2 * Z.input.rounds + 1)) (finRedKS A π (2 * Z.input.rounds) Z) +
    tlsCollBound2 Sc Z.input.rounds +
    (preAdv π.u ((xpdScheme π.F).hash ()) (hitPreRed A π Z) +
      (q ζ Z : ℝ≥0∞) ^ 2 * collProb π.u id) +
    ((6 * Z.input.rounds : ℕ) : ℝ≥0∞) ^ 2 * collProb π.u id

theorem tlsKSVertBound2_le_pre {Sc : Type} [Fintype Sc]
    (hOx : ∀ n, π.O n = true → (tlsInst π).G.isXpd n = true)
    (q : (ζ : Type) → Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ → ℕ)
    (hq : ∀ (ζ : Type) (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ),
      (hopRed (tlsInst π) noN ((hsKS (Hs := Hs) A π.F.a0 true).reduction Z)).IsQueryBound (q ζ Z))
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    tlsKSVertBound2 A π Sc Z ≤ tlsKSVertBoundPre A π Sc q Z := by
  unfold tlsKSVertBound2 tlsKSVertBoundPre
  gcongr
  exact hitKS_le_pre A π hOx Z (q ζ Z) (hq ζ Z)

theorem tlsKSVertBound_le_pre {Sc : Type} [Fintype Sc]
    (hOx : ∀ n, π.O n = true → (tlsInst π).G.isXpd n = true)
    (q : (ζ : Type) → Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ → ℕ)
    (hq : ∀ (ζ : Type) (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ),
      (hopRed (tlsInst π) noN ((hsKS (Hs := Hs) A π.F.a0 true).reduction Z)).IsQueryBound (q ζ Z))
    {ζ : Type} (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    tlsKSVertBound A π Sc Z ≤ tlsKSVertBoundPre A π Sc q Z :=
  (tlsKSVertBound_le_tlsKSVertBound2 A π Sc Z).trans (tlsKSVertBound2_le_pre A π hOx q hq Z)

/-- **The composite of the square with the hit term at the expand functions**: the corollary of
`tlsKS_realizesSim_of_splitGap2` at `tlsKSVertBoundPre`. -/
theorem tlsKS_realizesSim_of_splitGap_pre {Sc : Type} [Fintype Sc]
    (hO : ∀ n ∈ ([.CHT, .SHT, .CAT, .SAT, .EAM, .RM] : List KSName), π.O n = true)
    (hOx : ∀ n, π.O n = true → (tlsInst π).G.isXpd n = true)
    (q : (ζ : Type) → Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ → ℕ)
    (hq : ∀ (ζ : Type) (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ),
      (hopRed (tlsInst π) noN ((hsKS (Hs := Hs) A π.F.a0 true).reduction Z)).IsQueryBound (q ζ Z))
    (hC : ∀ (ζ : Type) (Z : Env (Strat ζ (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec)) ζ),
      splitGapKS A π Z ≤ tlsCollBound2 Sc Z.input.rounds) :
    RealizesSim (tlsRealKS A π) (F_AKEImp (SPComp.sample (TKey Sec)) srvImp true)
      (tlsSimKS A π)
      (fun _ Z => ksBound (tlsInst π) ((hsKS (Hs := Hs) A π.F.a0 false).reduction Z) +
        (sigGapKS A π Z + tlsKSVertBoundPre A π Sc q Z)) :=
  Realizes.mono (tlsKS_realizesSim_of_splitGap2 A π hO hC) fun ζ Z => by
    gcongr
    exact tlsKSVertBound2_le_pre A π hOx q hq Z

end HitPre

end CatCrypt.Crypto.AKE.TLSSquareKSVert
