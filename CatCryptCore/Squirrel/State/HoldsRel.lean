/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.Fresh
public import CatCryptCore.Squirrel.State.Reach

/-!
# Agreement up to a formula along a relation between the stores

The rule `SqProtoS.indist_of_holds_agree` compares two protocols with cells at the same store.
Here the stores of `P` and `Q`, over cell signatures `C` and `C'`, are related by a relation `R`
that holds initially. At the events where a formula `ψ` holds and `R` holds of the stores of the
history, the conditions agree, the outputs agree when the condition holds, and the updates
preserve `R`. If `ψ` holds in `P` with error `δ`, the systems of `P` and `Q` are equivalent with
bound `δ`.

## Main results

* `SqProtoS.stepSysOver` — the steps of `Q` read at the stores of `P`.
* `SqProtoS.indist_of_holds_rel` — equivalence with bound `δ` from agreement along `R`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig}

namespace SqProtoS

/-- The steps `stepKS` of `Q` at the stores of its histories, with the store of `P` after the
history as the second component of the state. -/
noncomputable def stepSysOver {C' : CellSig} (Q : SqProtoS N F A C') (P : SqProtoS N F A C)
    (ν : NameVal N) : Sys (SqHist F A × SqStore F C) (SqEv F A) (SqOut F) where
  init := ([], fun _ => none)
  step t e := SPComp.pure
    (((Q.stepKS ν (t.1, Q.storeOf ν t.1) e).1.1,
      P.storeOf ν (Q.stepKS ν (t.1, Q.storeOf ν t.1) e).1.1),
      (Q.stepKS ν (t.1, Q.storeOf ν t.1) e).2)

/-- The system `stepSysOver` realizes the steps `stepKS` of `Q` with bound `0`. -/
theorem indist_stepSysOver {C' : CellSig} (Q : SqProtoS N F A C') (P : SqProtoS N F A C)
    (ν : NameVal N) : Indist (Q.stepSysOver P ν) (Q.stepSys ν) fun _ _ => 0 := by
  refine realizes_zero_of_stepMap _ _ (fun t => (t.1, Q.storeOf ν t.1)) rfl fun t e => ?_
  rw [Q.stepSys_step, stepSysOver, SPComp.map_pure]
  exact congrArg SPComp.pure (Prod.ext (Prod.ext rfl (Q.stepKS_storeOf ν t.1 e).symm) rfl)

/-- An enabled step appends an entry that is not in the history. -/
theorem stepEntry_notMem (P : SqProtoS N F A C) (ν : NameVal N) (h : SqHist F A)
    (w : SqStore F C) (e : SqEv F A) (hE : P.Enabled h e.act e.ix) :
    P.stepEntry ν (h, w) e ∉ h := by
  intro hm
  exact hE.1 (List.mem_map.mpr ⟨_, hm, rfl⟩)

/-- A step of an enabled instance at which the formula fails sets the bad event of the formula. -/
theorem locBadH_stepKS_of_not {C' : CellSig} (S : SqProtoS N F A C')
    (ψ : NameVal N → SqHist F A → SqEv F A → Bool) (ν : NameVal N) (h : SqHist F A)
    (w : SqStore F C') (e : SqEv F A) (hE : S.Enabled h e.act e.ix) (hψ : ψ ν h e = false) :
    locBadH (fun ν pre x => ψ ν pre ⟨x.act, x.ix, x.inp⟩) (some ν, (S.stepKS ν (h, w) e).1.1) =
      true := by
  rw [S.stepKS_hist ν (h, w) e hE]
  exact List.any_eq_true.mpr ⟨_, List.mem_cons_self, by
    simp only [histBefore_cons_self, Bool.not_eq_eq_eq_not, Bool.not_true]
    exact hψ⟩

/-- If the bad event of the formula is not set after a step of an enabled instance, it is not set
before, and the formula holds at the instance. -/
theorem locBadH_of_stepKS_false {C' : CellSig} (S : SqProtoS N F A C')
    (ψ : NameVal N → SqHist F A → SqEv F A → Bool) (ν : NameVal N) (h : SqHist F A)
    (w : SqStore F C') (e : SqEv F A) (hE : S.Enabled h e.act e.ix)
    (hb : locBadH (fun ν pre x => ψ ν pre ⟨x.act, x.ix, x.inp⟩) (some ν, (S.stepKS ν (h, w) e).1.1)
      = false) :
    locBadH (fun ν pre x => ψ ν pre ⟨x.act, x.ix, x.inp⟩) (some ν, h) = false ∧
      ψ ν h e = true := by
  rw [S.stepKS_hist ν (h, w) e hE] at hb
  have hy := S.stepEntry_notMem ν h w e hE
  simp only [locBadH, List.any_eq_false, Bool.not_eq_eq_eq_not, Bool.not_true] at hb ⊢
  refine ⟨fun x hx => ?_, ?_⟩
  · have hne : x ≠ S.stepEntry ν (h, w) e := fun heq => hy (heq ▸ hx)
    have := hb x (List.mem_cons_of_mem _ hx)
    rwa [histBefore_cons_of_ne _ hne] at this
  · have := hb _ List.mem_cons_self
    rw [histBefore_cons_self] at this
    have h2 : ¬ψ ν h e = false := this
    simpa using h2

end SqProtoS

open Classical in
/-- **Agreement up to a formula along a relation between the stores.** Let the stores of `P` and
`Q` be related by `R`, holding for the empty history. At every event whose formula `ψ` holds after
a history whose stores are related, the conditions agree, the outputs agree when the condition
holds, and the updates preserve `R`. If `ψ` holds in `P` with error `δ`, then `P` and `Q` are
equivalent with bound `δ`. -/
theorem SqProtoS.indist_of_holds_rel {C' : CellSig} {P : SqProtoS N F A C}
    {Q : SqProtoS N F A C'}
    {δ : SqBound F A} (R : NameVal N → SqStore F C → SqStore F C' → Prop)
    (ψ : NameVal N → SqHist F A → SqEv F A → Bool) (hd : P.dep = Q.dep)
    (h0 : ∀ ν, R ν (P.storeOf ν []) (Q.storeOf ν []))
    (hag : ∀ ν h e, ψ ν h e = true → R ν (P.storeOf ν h) (Q.storeOf ν h) →
      P.condVal ν (P.storeOf ν h) e.act e.ix e.inp = Q.condVal ν (Q.storeOf ν h) e.act e.ix e.inp ∧
      (P.condVal ν (P.storeOf ν h) e.act e.ix e.inp = true →
        P.outVal ν (P.storeOf ν h) e.act e.ix e.inp = Q.outVal ν (Q.storeOf ν h) e.act e.ix e.inp ∧
        R ν (P.updStore ν (P.storeOf ν h) e.act e.ix e.inp)
          (Q.updStore ν (Q.storeOf ν h) e.act e.ix e.inp)))
    (h : SqHoldsHS P (fun ν pre x => ψ ν pre ⟨x.act, x.ix, x.inp⟩) δ) :
    Indist P.sysS Q.sysS δ := by
  set φ : NameVal N → SqHist F A → Entry A (SqMsg F) → Bool :=
    fun ν pre x => ψ ν pre ⟨x.act, x.ix, x.inp⟩ with hφ
  set bad : NameVal N → SqHist F A × SqStore F C → Bool := fun ν t => locBadH φ (some ν, t.1)
    with hbad
  set bad' : NameVal N → SqHist F A × SqStore F C → Bool :=
    fun ν t => !decide (t.2 = P.storeOf ν t.1 ∧ R ν (P.storeOf ν t.1) (Q.storeOf ν t.1)) ||
      bad ν t with hbad'
  have hen : ∀ (hh : SqHist F A) (e : SqEv F A),
      P.Enabled hh e.act e.ix ↔ Q.Enabled hh e.act e.ix := by
    intro hh e; simp [SqProtoS.Enabled, hd]
  have hgood : ∀ ν t e, bad' ν t = false →
      SPComp.bind ((P.stepSys ν).step t e) (goodK (bad' ν)) =
        SPComp.bind ((Q.stepSysOver P ν).step t e) (goodK (bad' ν)) := by
    rintro ν ⟨hh, w⟩ e hb
    have hb' : w = P.storeOf ν hh ∧ R ν (P.storeOf ν hh) (Q.storeOf ν hh) ∧
        locBadH φ (some ν, hh) = false := by simpa [bad', bad, and_assoc] using hb
    obtain ⟨rfl, hR, hbh⟩ := hb'
    rw [P.stepSys_step, SPComp.pure_bind, SqProtoS.stepSysOver, SPComp.pure_bind]
    by_cases he : P.Enabled hh e.act e.ix
    · have he' := (hen hh e).mp he
      by_cases hψ : ψ ν hh e = true
      · obtain ⟨hc, hrest⟩ := hag ν hh e hψ hR
        obtain ⟨h1, h2⟩ := P.stepKS_agree Q hd ν hh e fun _ _ =>
          ⟨hc, fun hct => (hrest hct).1⟩
        have : P.stepKS ν (hh, P.storeOf ν hh) e =
            (((Q.stepKS ν (hh, Q.storeOf ν hh) e).1.1,
              P.storeOf ν (Q.stepKS ν (hh, Q.storeOf ν hh) e).1.1),
              (Q.stepKS ν (hh, Q.storeOf ν hh) e).2) := by
          refine Prod.ext (Prod.ext h1 ?_) h2
          rw [P.stepKS_storeOf, h1]
        rw [this]
      · have hψ' : ψ ν hh e = false := by simpa using hψ
        have hbP := P.locBadH_stepKS_of_not ψ ν hh (P.storeOf ν hh) e he hψ'
        have hbQ := Q.locBadH_stepKS_of_not ψ ν hh (Q.storeOf ν hh) e he' hψ'
        simp [goodK, bad', bad, hbP, hbQ, hφ]
    · have he' : ¬ Q.Enabled hh e.act e.ix := fun h' => he ((hen hh e).mpr h')
      simp only [SqProtoS.stepKS, he, he', ite_false]
  intro ζ Z
  have hadv : ∀ ν, adv (P.stepSys ν) (Q.stepSys ν) Z ≤ prBad (P.stepSys ν) (bad' ν) Z := by
    intro ν
    have h1 : DistC (view (P.stepSys ν) (ζ := ζ)) (view (Q.stepSysOver P ν))
        (fun Z => prBad (P.stepSys ν) (bad' ν) Z) := fun Z =>
      adv_le_prBad (P.stepSys ν) (Q.stepSysOver P ν) (bad' ν) rfl (fun _ _ => SPComp.pure_noFail _)
        (fun _ _ => SPComp.pure_noFail _) (fun t e hb => hgood ν t e hb) Z
    have h2 := (h1.triangle (SqProtoS.indist_stepSysOver Q P ν ζ)) Z
    exact h2.trans (le_of_eq (add_zero _))
  have hflag : ∀ ν, prBad (P.stepSys ν) (bad' ν) Z = prBad (P.stepSys ν) (bad ν) Z := by
    intro ν
    refine prBad_eq_of_stepMap_on (P.stepSys ν) (P.stepSys ν)
      (fun t => t.2 = P.storeOf ν t.1 ∧
        (bad ν t = false → R ν (P.storeOf ν t.1) (Q.storeOf ν t.1))) id (bad' ν) (bad ν)
      ⟨rfl, fun _ => h0 ν⟩ rfl ?_ (fun t e ht => ⟨Unit, SPComp.pure (),
        fun _ => P.stepKS ν t e, by rw [SPComp.pure_bind]; rfl, fun _ => ?_⟩)
      (fun t e _ => by simp [SPComp.map_pure, P.stepSys_step]) Z
    · rintro ⟨hh, w⟩ ⟨hw, hr⟩
      dsimp only at hw hr
      subst hw
      cases hbh : bad ν (hh, P.storeOf ν hh)
      · simp [bad', hbh, hr hbh]
      · simp [bad', hbh]
    · rcases t with ⟨hh, w⟩
      obtain ⟨hw, hr⟩ := ht
      dsimp only at hw hr
      subst hw
      refine ⟨P.stepKS_storeOf ν hh e, fun hb => ?_⟩
      by_cases he : P.Enabled hh e.act e.ix
      · obtain ⟨hb0, hψ⟩ := P.locBadH_of_stepKS_false ψ ν hh _ e he hb
        have hR := hr hb0
        obtain ⟨-, hrest⟩ := hag ν hh e hψ hR
        have hy : (P.stepEntry ν (hh, P.storeOf ν hh) e).exec =
            (histExec hh && P.condVal ν (P.storeOf ν hh) e.act e.ix e.inp) := by
          simp [SqProtoS.stepEntry]
        change R ν (P.storeOf ν (P.stepKS ν (hh, P.storeOf ν hh) e).1.1)
          (Q.storeOf ν (P.stepKS ν (hh, P.storeOf ν hh) e).1.1)
        rw [P.stepKS_hist ν (hh, P.storeOf ν hh) e he]
        simp only [SqProtoS.storeOf, hy]
        split_ifs with hx
        · exact (hrest ((Bool.and_eq_true _ _).mp hx).2).2
        · exact hR
      · have hs : (P.stepKS ν (hh, P.storeOf ν hh) e).1.1 = hh := by simp [SqProtoS.stepKS, he]
        change R ν (P.storeOf ν (P.stepKS ν (hh, P.storeOf ν hh) e).1.1)
          (Q.storeOf ν (P.stepKS ν (hh, P.storeOf ν hh) e).1.1)
        rw [hs]
        exact hr (by simpa [bad, hs] using hb)
  refine (P.adv_sysS_le_sum Q Z).trans ((Finset.sum_le_sum fun ν _ =>
    mul_le_mul_of_nonneg_left ((hadv ν).trans (hflag ν).le) zero_le).trans ?_)
  refine Eq.trans_le ?_ (h ζ Z)
  exact (P.prBad_sysS_eq (fun s => locBadH φ (s.1, s.2.1)) (fun o => by cases o <;> rfl) Z).symm

end CatCrypt.Crypto.SquirrelLogic
