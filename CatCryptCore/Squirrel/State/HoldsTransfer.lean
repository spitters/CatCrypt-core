/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.HoldsRel

/-!
# Transfer of a formula along a relation between the stores

`SqProtoS.indist_of_holds_rel` compares two protocols whose stores are related by a relation
`R` and concludes that they are equivalent. Here the same hypotheses transfer a formula: a formula
`φ'` that holds in `Q` with error `δ'` gives a formula `φ` that holds in `P` with error `δ + δ'`,
where `φ` is implied by `φ'` at the stores related by `R`, and `δ` is the error of the formula `ψ`
that makes the steps of `P` and `Q` agree.

At a valuation, the runs of `P` and of `Q` read at the stores of `P` agree until the first bad
event, which is a failure of `ψ`, a failure of `R` at the store of an earlier history, or a
mismatch of the store. A history that avoids the bad event is a history of `Q`, and the formula
`φ'` fails along it where `φ` fails along the history of `P`.

## Main results

* `UCTransparent.prBad_eq_of_goodK_eq` — two lossless systems whose steps agree after the
  transitions into bad states are discarded reach the bad event with the same probability.
* `SqProtoS.prBad_le_add_of_holds_rel` — at a valuation, the bad event of `φ` in `P` is at most
  the bad event of `ψ` in `P` plus the bad event of `φ'` in `Q`.
* `SqHoldsHS.of_holds_rel` — the formula `φ` holds in `P` with error `δ + δ'`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open scoped ENNReal

variable {τ ζ E O : Type}

/-- **Identical until bad.** Two lossless systems with the same initial state whose steps from
every good state agree after the transitions into bad states are discarded reach a bad state with
the same probability. -/
theorem prBad_eq_of_goodK_eq (R I : Sys τ E O) (bad : τ → Bool) (hinit : R.init = I.init)
    (hR : ∀ t e, SPComp.NoFail (R.step t e)) (hI : ∀ t e, SPComp.NoFail (I.step t e))
    (hagree : ∀ t e, bad t = false →
      SPComp.bind (R.step t e) (goodK bad) = SPComp.bind (I.step t e) (goodK bad))
    (Z : Env (Strat ζ E O) ζ) : prBad R bad Z = prBad I bad Z := by
  set X := run R bad Z.input with hX
  set Y := run I bad Z.input with hY
  have hgood : restrictGood X = restrictGood Y := by
    rw [hX, hY, run, run, hinit]
    exact restrictGood_loop_eq R I bad Z.input hagree _ _ (fun h => by simpa using h)
  have hXnf : SPComp.NoFail X := loop_noFail R bad Z.input hR _ _
  have hYnf : SPComp.NoFail Y := loop_noFail I bad Z.input hI _ _
  have hgoodpart : ∀ (W : SPComp (ζ × τ × Bool)) (K : ζ × τ × Bool → SPComp Bool),
      SPComp.bind W (fun c => if c.2.2 then SPComp.fail else K c) =
        SPComp.bind (restrictGood W) K := by
    intro W K
    unfold restrictGood
    rw [SPComp.bind_assoc]; congr 1; funext c
    by_cases hc : c.2.2 <;> simp [hc]
  have hflag : ∀ (S : Sys τ E O), prTrue (SPComp.bind (run S bad Z.input) fun c =>
      if c.2.2 then SPComp.pure true else SPComp.fail) Z.heap = prBad S bad Z := by
    intro S
    unfold prBad
    refine le_antisymm (prTrue_bind_le_of_le _ _ _ _ fun c h' => ?_)
      (prTrue_bind_le_of_le _ _ _ _ fun c h' => ?_)
    · by_cases hc : c.2.2 <;> simp [hc, prTrue_pure, prTrue_fail]
    · by_cases hc : c.2.2 <;> simp [hc, prTrue_pure, prTrue_fail]
  set g := prTrue (SPComp.bind (restrictGood X) fun _ => SPComp.pure true) Z.heap
  have hmassX : g + prBad R bad Z = 1 := by
    have := prTrue_bind_split X (fun _ => SPComp.pure true) (fun c => c.2.2) Z.heap
    rw [prTrue_bind_const_true X hXnf, hgoodpart, hflag] at this
    exact this.symm
  have hmassY : g + prBad I bad Z = 1 := by
    have := prTrue_bind_split Y (fun _ => SPComp.pure true) (fun c => c.2.2) Z.heap
    rw [prTrue_bind_const_true Y hYnf, hgoodpart, ← hgood, hflag] at this
    exact this.symm
  have hg_ne_top : g ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hmassX ▸ le_self_add)
  exact (ENNReal.add_right_inj hg_ne_top).mp (hmassX.trans hmassY.symm)

end CatCrypt.Crypto.UCTransparent

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig}

namespace SqProtoS

/-- A step of the steps `stepKS` of `Q` read at the stores of `P`, with the state mapped to the
history and the store of `Q`, is the step of the system of `Q` from that state. -/
theorem stepSysOver_map {C' : CellSig} (Q : SqProtoS N F A C') (P : SqProtoS N F A C)
    (ν : NameVal N) (t : SqHist F A × SqStore F C) (e : SqEv F A) :
    SPComp.map (fun p => ((p.1.1, Q.storeOf ν p.1.1), p.2)) ((Q.stepSysOver P ν).step t e) =
      (Q.stepSys ν).step (t.1, Q.storeOf ν t.1) e := by
  rw [Q.stepSys_step, stepSysOver, SPComp.map_pure]
  exact congrArg SPComp.pure (Prod.ext (Prod.ext rfl (Q.stepKS_storeOf ν t.1 e).symm) rfl)

/-- A bad event that reads the history only has the same probability in the steps of `Q` read at
the stores of `P` as in the system of `Q`. -/
theorem prBad_stepSysOver_eq {C' : CellSig} (Q : SqProtoS N F A C') (P : SqProtoS N F A C)
    (ν : NameVal N) (B : SqHist F A → Bool) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    prBad (Q.stepSysOver P ν) (fun t => B t.1) Z = prBad (Q.stepSys ν) (fun t => B t.1) Z :=
  prBad_eq_of_stepMap (Q.stepSysOver P ν) (Q.stepSys ν) (fun t => (t.1, Q.storeOf ν t.1))
    (fun t => B t.1) (fun t => B t.1) rfl (fun t e => Q.stepSysOver_map P ν t e)
    (fun _ => rfl) Z

/-- If the bad event of a formula is not set before a step of an enabled instance at which the
formula holds, it is not set after the step. -/
theorem locBadH_stepKS_of_good {C' : CellSig} (S : SqProtoS N F A C')
    (ψ : NameVal N → SqHist F A → SqEv F A → Bool) (ν : NameVal N) (h : SqHist F A)
    (w : SqStore F C') (e : SqEv F A) (hE : S.Enabled h e.act e.ix)
    (hb : locBadH (fun ν pre x => ψ ν pre ⟨x.act, x.ix, x.inp⟩) (some ν, h) = false)
    (hψ : ψ ν h e = true) :
    locBadH (fun ν pre x => ψ ν pre ⟨x.act, x.ix, x.inp⟩) (some ν, (S.stepKS ν (h, w) e).1.1) =
      false := by
  rw [S.stepKS_hist ν (h, w) e hE]
  have hy := S.stepEntry_notMem ν h w e hE
  simp only [locBadH, List.any_eq_false, Bool.not_eq_eq_eq_not, Bool.not_true] at hb ⊢
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · rw [histBefore_cons_self]
    simpa [SqProtoS.stepEntry] using hψ
  · have hne : x ≠ S.stepEntry ν (h, w) e := fun heq => hy (heq ▸ hx)
    rw [histBefore_cons_of_ne _ hne]
    simpa using hb x hx

/-- **The steps of `P` and of `Q` read at the stores of `P` agree after the bad states are
discarded.** The bad predicate `B` is false only at a state whose store is the store of its
history and where `R` holds, and it holds after a failure of `ψ`. -/
theorem bind_goodK_stepSys_eq {C' : CellSig} {P : SqProtoS N F A C} {Q : SqProtoS N F A C'}
    (R : NameVal N → SqStore F C → SqStore F C' → Prop)
    (ψ : NameVal N → SqHist F A → SqEv F A → Bool) (hd : P.dep = Q.dep)
    (hag : ∀ ν h e, ψ ν h e = true → R ν (P.storeOf ν h) (Q.storeOf ν h) →
      P.condVal ν (P.storeOf ν h) e.act e.ix e.inp = Q.condVal ν (Q.storeOf ν h) e.act e.ix e.inp ∧
      (P.condVal ν (P.storeOf ν h) e.act e.ix e.inp = true →
        P.outVal ν (P.storeOf ν h) e.act e.ix e.inp = Q.outVal ν (Q.storeOf ν h) e.act e.ix e.inp ∧
        R ν (P.updStore ν (P.storeOf ν h) e.act e.ix e.inp)
          (Q.updStore ν (Q.storeOf ν h) e.act e.ix e.inp)))
    (ν : NameVal N) (B : SqHist F A × SqStore F C → Bool)
    (hB1 : ∀ t, B t = false → t.2 = P.storeOf ν t.1 ∧ R ν (P.storeOf ν t.1) (Q.storeOf ν t.1))
    (hB2 : ∀ t, locBadH (fun ν pre x => ψ ν pre ⟨x.act, x.ix, x.inp⟩) (some ν, t.1) = true →
      B t = true)
    (t : SqHist F A × SqStore F C) (e : SqEv F A) (hb : B t = false) :
    SPComp.bind ((P.stepSys ν).step t e) (goodK B) =
      SPComp.bind ((Q.stepSysOver P ν).step t e) (goodK B) := by
  classical
  obtain ⟨hh, w⟩ := t
  obtain ⟨hw, hR⟩ := hB1 (hh, w) hb
  dsimp only at hw hR
  subst hw
  have hen : P.Enabled hh e.act e.ix ↔ Q.Enabled hh e.act e.ix := by simp [SqProtoS.Enabled, hd]
  rw [P.stepSys_step, SPComp.pure_bind, SqProtoS.stepSysOver, SPComp.pure_bind]
  by_cases he : P.Enabled hh e.act e.ix
  · have he' := hen.mp he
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
      have hBP := hB2 (P.stepKS ν (hh, P.storeOf ν hh) e).1 hbP
      have hBQ := hB2 ((Q.stepKS ν (hh, Q.storeOf ν hh) e).1.1,
        P.storeOf ν (Q.stepKS ν (hh, Q.storeOf ν hh) e).1.1) hbQ
      simp only [goodK, hBP, hBQ, ite_true]
  · have he' : ¬ Q.Enabled hh e.act e.ix := fun h' => he (hen.mpr h')
    simp only [SqProtoS.stepKS, he, he', ite_false]

/-- **The bad event of a transferred formula at a valuation.** Under the hypotheses of
`SqProtoS.indist_of_holds_rel`, and a formula `φ'` that implies `φ` at the stores related by
`R`, the bad event of `φ` in the steps of `P` at `ν` has probability at most that of `ψ` in `P`
plus that of `φ'` in `Q`. -/
theorem prBad_le_add_of_holds_rel {C' : CellSig} {P : SqProtoS N F A C} {Q : SqProtoS N F A C'}
    (R : NameVal N → SqStore F C → SqStore F C' → Prop)
    (ψ : NameVal N → SqHist F A → SqEv F A → Bool) (hd : P.dep = Q.dep)
    (h0 : ∀ ν, R ν (P.storeOf ν []) (Q.storeOf ν []))
    (hag : ∀ ν h e, ψ ν h e = true → R ν (P.storeOf ν h) (Q.storeOf ν h) →
      P.condVal ν (P.storeOf ν h) e.act e.ix e.inp = Q.condVal ν (Q.storeOf ν h) e.act e.ix e.inp ∧
      (P.condVal ν (P.storeOf ν h) e.act e.ix e.inp = true →
        P.outVal ν (P.storeOf ν h) e.act e.ix e.inp = Q.outVal ν (Q.storeOf ν h) e.act e.ix e.inp ∧
        R ν (P.updStore ν (P.storeOf ν h) e.act e.ix e.inp)
          (Q.updStore ν (Q.storeOf ν h) e.act e.ix e.inp)))
    (φ φ' : NameVal N → SqHist F A → Entry A (SqMsg F) → Bool)
    (hφ : ∀ ν pre x, R ν (P.storeOf ν pre) (Q.storeOf ν pre) → φ' ν pre x = true →
      φ ν pre x = true)
    (ν : NameVal N) {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    prBad (P.stepSys ν) (fun t => locBadH φ (some ν, t.1)) Z ≤
      prBad (P.stepSys ν) (fun t => locBadH (fun ν pre x => ψ ν pre ⟨x.act, x.ix, x.inp⟩)
        (some ν, t.1)) Z + prBad (Q.stepSys ν) (fun t => locBadH φ' (some ν, t.1)) Z := by
  classical
  obtain ⟨ψχ, hψχ⟩ : ∃ ψχ : NameVal N → SqHist F A → SqEv F A → Bool,
      ∀ ν pre e, ψχ ν pre e = decide (R ν (P.storeOf ν pre) (Q.storeOf ν pre)) :=
    ⟨fun ν pre _ => decide (R ν (P.storeOf ν pre) (Q.storeOf ν pre)), fun _ _ _ => rfl⟩
  set bad : SqHist F A × SqStore F C → Bool := fun t =>
    locBadH (fun ν pre x => ψ ν pre ⟨x.act, x.ix, x.inp⟩) (some ν, t.1) with hbad
  set badχ : SqHist F A × SqStore F C → Bool := fun t =>
    locBadH (fun ν pre x => ψχ ν pre ⟨x.act, x.ix, x.inp⟩) (some ν, t.1) with hbadχ
  set bad₀ : SqHist F A × SqStore F C → Bool := fun t =>
    !decide (t.2 = P.storeOf ν t.1 ∧ R ν (P.storeOf ν t.1) (Q.storeOf ν t.1)) ||
      (bad t || badχ t) with hbad₀
  set E : SqHist F A × SqStore F C → Bool := fun t => locBadH φ' (some ν, t.1) with hE
  set bad₁ : SqHist F A × SqStore F C → Bool := fun t => bad₀ t || E t with hbad₁
  have hB1₀ : ∀ t, bad₀ t = false →
      t.2 = P.storeOf ν t.1 ∧ R ν (P.storeOf ν t.1) (Q.storeOf ν t.1) := by
    intro t ht
    have := ht
    simp only [bad₀, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false,
      decide_eq_true_eq] at this
    exact this.1
  have hB2₀ : ∀ t, locBadH (fun ν pre x => ψ ν pre ⟨x.act, x.ix, x.inp⟩) (some ν, t.1) = true →
      bad₀ t = true := by
    intro t ht
    have : bad t = true := ht
    simp [bad₀, this]
  have hB1₁ : ∀ t, bad₁ t = false →
      t.2 = P.storeOf ν t.1 ∧ R ν (P.storeOf ν t.1) (Q.storeOf ν t.1) := by
    intro t ht
    exact hB1₀ t (by simpa [bad₁] using (Bool.or_eq_false_iff.mp ht).1)
  have hB2₁ : ∀ t, locBadH (fun ν pre x => ψ ν pre ⟨x.act, x.ix, x.inp⟩) (some ν, t.1) = true →
      bad₁ t = true := by
    intro t ht
    simp [bad₁, hB2₀ t ht]
  have hinit : (P.stepSys ν).init = (Q.stepSysOver P ν).init := rfl
  have hnfP : ∀ t e, SPComp.NoFail ((P.stepSys ν).step t e) := fun _ _ => SPComp.pure_noFail _
  have hnfQ : ∀ t e, SPComp.NoFail ((Q.stepSysOver P ν).step t e) :=
    fun _ _ => SPComp.pure_noFail _
  have e0 : prBad (P.stepSys ν) bad₀ Z = prBad (Q.stepSysOver P ν) bad₀ Z :=
    prBad_eq_of_goodK_eq _ _ bad₀ hinit hnfP hnfQ
      (fun t e hb => bind_goodK_stepSys_eq R ψ hd hag ν bad₀ hB1₀ hB2₀ t e hb) Z
  have e1 : prBad (P.stepSys ν) bad₁ Z = prBad (Q.stepSysOver P ν) bad₁ Z :=
    prBad_eq_of_goodK_eq _ _ bad₁ hinit hnfP hnfQ
      (fun t e hb => bind_goodK_stepSys_eq R ψ hd hag ν bad₁ hB1₁ hB2₁ t e hb) Z
  have e3 : prBad (Q.stepSysOver P ν) E Z =
      prBad (Q.stepSys ν) (fun t => locBadH φ' (some ν, t.1)) Z :=
    Q.prBad_stepSysOver_eq P ν (fun h => locBadH φ' (some ν, h)) Z
  have e2 : prBad (P.stepSys ν) bad₀ Z = prBad (P.stepSys ν) bad Z := by
    refine prBad_eq_of_stepMap_on (P.stepSys ν) (P.stepSys ν)
      (fun t => t.2 = P.storeOf ν t.1 ∧
        (bad t = false → R ν (P.storeOf ν t.1) (Q.storeOf ν t.1) ∧ badχ t = false)) id bad₀ bad
      ⟨rfl, fun _ => ⟨h0 ν, by simp [badχ, locBadH, SqProtoS.stepSys]⟩⟩ rfl ?_
      (fun t e ht => ⟨Unit, SPComp.pure (), fun _ => P.stepKS ν t e,
        by rw [SPComp.pure_bind]; rfl, fun _ => ?_⟩)
      (fun t e _ => by simp [SPComp.map_pure, P.stepSys_step]) Z
    · rintro ⟨hh, w⟩ ⟨hw, hr⟩
      dsimp only at hw hr
      subst hw
      cases hbh : bad (hh, P.storeOf ν hh)
      · obtain ⟨hr1, hr2⟩ := hr hbh
        simp [bad₀, hbh, hr1, hr2]
      · simp [bad₀, hbh]
    · rcases t with ⟨hh, w⟩
      obtain ⟨hw, hr⟩ := ht
      dsimp only at hw hr
      subst hw
      refine ⟨P.stepKS_storeOf ν hh e, fun hb => ?_⟩
      by_cases he : P.Enabled hh e.act e.ix
      · obtain ⟨hb0, hψ⟩ := P.locBadH_of_stepKS_false ψ ν hh _ e he hb
        obtain ⟨hR, hχ⟩ := hr hb0
        obtain ⟨-, hrest⟩ := hag ν hh e hψ hR
        refine ⟨?_, P.locBadH_stepKS_of_good ψχ ν hh _ e he hχ (by simp [hψχ, hR])⟩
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
        have hb' : bad (hh, P.storeOf ν hh) = false := by simpa [bad, hs] using hb
        obtain ⟨hR, hχ⟩ := hr hb'
        change R ν (P.storeOf ν (P.stepKS ν (hh, P.storeOf ν hh) e).1.1)
          (Q.storeOf ν (P.stepKS ν (hh, P.storeOf ν hh) e).1.1) ∧
          locBadH (fun ν pre x => ψχ ν pre ⟨x.act, x.ix, x.inp⟩)
            (some ν, (P.stepKS ν (hh, P.storeOf ν hh) e).1.1) = false
        rw [hs]
        exact ⟨hR, hχ⟩
  have hmono : ∀ t, locBadH φ (some ν, t.1) = true → bad₁ t = true := by
    intro t hb
    by_contra hne
    have hne' : bad₁ t = false := by simpa using hne
    obtain ⟨h₀, hE'⟩ := Bool.or_eq_false_iff.mp hne'
    have hχ : badχ t = false := (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp h₀).2).2
    have hE'' : locBadH φ' (some ν, t.1) = false := hE'
    simp only [locBadH, List.any_eq_true] at hb
    obtain ⟨x, hx, hx2⟩ := hb
    have hRx : R ν (P.storeOf ν (histBefore t.1 x)) (Q.storeOf ν (histBefore t.1 x)) := by
      have := List.any_eq_false.mp hχ x hx
      simpa [hψχ] using this
    have hφx : φ ν (histBefore t.1 x) x = false := by simpa using hx2
    have hφ'x : φ' ν (histBefore t.1 x) x = false := by
      by_contra h'
      have := hφ ν _ x hRx (by simpa using h')
      rw [hφx] at this
      exact absurd this (by simp)
    have : locBadH φ' (some ν, t.1) = true :=
      List.any_eq_true.mpr ⟨x, hx, by simp [hφ'x]⟩
    rw [hE''] at this
    exact absurd this (by simp)
  calc prBad (P.stepSys ν) (fun t => locBadH φ (some ν, t.1)) Z
      ≤ prBad (P.stepSys ν) bad₁ Z := prBad_mono _ hmono Z
    _ = prBad (Q.stepSysOver P ν) bad₁ Z := e1
    _ ≤ prBad (Q.stepSysOver P ν) bad₀ Z + prBad (Q.stepSysOver P ν) E Z :=
        prBad_or_le _ _ _ Z
    _ = prBad (P.stepSys ν) bad Z +
        prBad (Q.stepSys ν) (fun t => locBadH φ' (some ν, t.1)) Z := by
        rw [← e0, e2, e3]

end SqProtoS

/-- **Transfer of a formula along a relation between the stores.** Let the stores of `P` and `Q`
be related by `R`, holding for the empty history, and let `ψ` make the steps agree as in
`SqProtoS.indist_of_holds_rel`. If `ψ` holds in `P` with error `δ`, a formula `φ'` that holds in
`Q` with error `δ'` implies the formula `φ` at the histories whose stores are related by `R`, and
`φ` holds in `P` with error `δ + δ'`. -/
theorem SqHoldsHS.of_holds_rel {C' : CellSig} {P : SqProtoS N F A C} {Q : SqProtoS N F A C'}
    {δ δ' : SqBound F A} (R : NameVal N → SqStore F C → SqStore F C' → Prop)
    (ψ : NameVal N → SqHist F A → SqEv F A → Bool) (hd : P.dep = Q.dep)
    (h0 : ∀ ν, R ν (P.storeOf ν []) (Q.storeOf ν []))
    (hag : ∀ ν h e, ψ ν h e = true → R ν (P.storeOf ν h) (Q.storeOf ν h) →
      P.condVal ν (P.storeOf ν h) e.act e.ix e.inp = Q.condVal ν (Q.storeOf ν h) e.act e.ix e.inp ∧
      (P.condVal ν (P.storeOf ν h) e.act e.ix e.inp = true →
        P.outVal ν (P.storeOf ν h) e.act e.ix e.inp = Q.outVal ν (Q.storeOf ν h) e.act e.ix e.inp ∧
        R ν (P.updStore ν (P.storeOf ν h) e.act e.ix e.inp)
          (Q.updStore ν (Q.storeOf ν h) e.act e.ix e.inp)))
    (hψ : SqHoldsHS P (fun ν pre x => ψ ν pre ⟨x.act, x.ix, x.inp⟩) δ)
    (φ φ' : NameVal N → SqHist F A → Entry A (SqMsg F) → Bool)
    (hφ : ∀ ν pre x, R ν (P.storeOf ν pre) (Q.storeOf ν pre) → φ' ν pre x = true →
      φ ν pre x = true)
    (hQ : SqHoldsHS Q φ' δ') :
    SqHoldsHS P φ fun ζ Z => δ ζ Z + δ' ζ Z := by
  intro ζ Z
  have hP := P.prBad_sysS_eq (fun s => locBadH φ (s.1, s.2.1)) (fun o => by cases o <;> rfl) Z
  have hP0 := P.prBad_sysS_eq
    (fun s => locBadH (fun ν pre x => ψ ν pre ⟨x.act, x.ix, x.inp⟩) (s.1, s.2.1))
    (fun o => by cases o <;> rfl) Z
  have hQ0 := Q.prBad_sysS_eq (fun s => locBadH φ' (s.1, s.2.1)) (fun o => by cases o <;> rfl) Z
  have h1 := hψ ζ Z
  have h2 := hQ ζ Z
  refine hP.trans_le ?_
  calc _ ≤ ∑ ν : NameVal N, ((Fintype.card (NameVal N) : ℝ≥0∞)⁻¹ *
        prBad (P.stepSys ν) (fun t => locBadH (fun ν pre x => ψ ν pre ⟨x.act, x.ix, x.inp⟩)
          (some ν, t.1)) Z +
        (Fintype.card (NameVal N) : ℝ≥0∞)⁻¹ *
          prBad (Q.stepSys ν) (fun t => locBadH φ' (some ν, t.1)) Z) := by
        refine Finset.sum_le_sum fun ν _ => ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left
          (SqProtoS.prBad_le_add_of_holds_rel R ψ hd h0 hag φ φ' hφ ν Z) zero_le
    _ = _ := Finset.sum_add_distrib
    _ ≤ δ ζ Z + δ' ζ Z := add_le_add (hP0.symm.trans_le h1) (hQ0.symm.trans_le h2)

end CatCrypt.Crypto.SquirrelLogic
