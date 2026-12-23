/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.FlowPhase
public import CatCryptCore.Squirrel.State.Euf

/-!
# Phase truncation for protocols with cells

A local formula of phase 0 is one that no entry falsifies at a history after the switch. Its bad
event can only occur before the switch, and before the switch a protocol and its cut at the switch
step alike, so the formula holds in the protocol with the bound it has in the cut. The cut
`SqProtoS.cut P ph` replaces, at every instance of phase 1 (`ph a i = true`), the condition and the
output by `false` and drops the updates, so the position conditions of a rule applied to the cut
read the instances of phase 0 only (`SqProtoS.KeyPos.cut`).

## Main results

* `prBad_le_of_agree_until` — two systems with deterministic steps that agree before a switch,
  after which the bad event of the first is not newly set: the bad event of the first is at most
  that of the second.
* `SqProtoS.locBadH_cons` — a new entry sets the bad event of a local formula only by
  falsifying it at the history before it.
* `SqHoldsHS.of_agree_until` — a formula that no entry falsifies after the switch holds in `P`
  with the bound it has in a protocol `Q` whose steps agree with those of `P` before the switch.
* `SqProtoS.cut`, `SqProtoS.stepKS_cut` — the cut at the instances of phase 1, and its steps,
  which are those of `P` at a history at which `P` executes no instance of phase 1.
* `SqHoldsHS.of_cut` — **the phase-truncation rule** for a protocol with cells and a switch.
* `SqProtoS.KeyPos.cut` — the key position condition of the cut, from that of the instances of
  phase 0.
* `FlowDescP.holds_of_cut` — the rule at the phase reading `FlowDescP.toSqSP`, with the switch
  `FlowDescP.switched` and the phases `FlowDescP.phaseAt`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent
open scoped ENNReal

/-! ## Two systems that agree before a switch -/

section Frozen

variable {τ ζ E O : Type}

/-- **The flag after the switch.** For a system with deterministic steps, from a switched state
on an invariant at which the flag covers the bad event, and whose steps neither leave the switch
nor set a bad event that was not set, the flag at the end of the run is the flag at the start. -/
theorem loop_flag_frozen (S : Sys τ E O) (bad sw : τ → Bool) (f : τ → E → τ × O)
    (hf : ∀ t e, S.step t e = SPComp.pure (f t e)) (Inv : τ → Prop)
    (hInv : ∀ t e, Inv t → Inv (f t e).1)
    (hsw : ∀ t e, Inv t → sw t = true → sw (f t e).1 = true)
    (hfreeze : ∀ t e, Inv t → sw t = true → bad (f t e).1 = true → bad t = true)
    (Z : Strat ζ E O) :
    ∀ n z t b, Inv t → sw t = true → (bad t = true → b = true) →
      SPComp.bind (loop S bad Z n (z, t, b)) (fun c => SPComp.pure c.2.2) =
        SPComp.bind (loop S bad Z n (z, t, b)) (fun _ => SPComp.pure b) := by
  intro n
  induction n with
  | zero => intro z t b _ _ _; simp [loop, SPComp.pure_bind]
  | succ n ih =>
    intro z t b ht hs hb
    simp only [loop, SPComp.bind_assoc, hf, SPComp.pure_bind]
    congr 1; funext a; congr 1; funext z'
    have hb' : (b || bad (f t a.2).1) = b := by
      cases hbt : bad (f t a.2).1
      · simp
      · simp [hb (hfreeze t a.2 ht hs hbt)]
    rw [hb']
    exact ih _ _ _ (hInv t a.2 ht) (hsw t a.2 ht hs) fun h => hb (hfreeze t a.2 ht hs h)

/-- A set flag stays set to the end of the run. -/
theorem loop_flag_true (T : Sys τ E O) (bad : τ → Bool) (Z : Strat ζ E O) :
    ∀ n (z : ζ) (t : τ),
      SPComp.bind (loop T bad Z n (z, t, true)) (fun c => SPComp.pure c.2.2) =
        SPComp.bind (loop T bad Z n (z, t, true)) (fun _ => SPComp.pure true) := by
  intro n
  induction n with
  | zero => intro z t; simp [loop, SPComp.pure_bind]
  | succ n ih =>
    intro z t
    simp only [loop, SPComp.bind_assoc, Bool.true_or]
    congr 1; funext a; congr 1; funext p; congr 1; funext z'
    exact ih _ _

/-- A run followed by `false` accepts with probability `0`. -/
theorem prTrue_bind_const_false {α : Type} (X : SPComp α) (h₀ : Heap) :
    prTrue (SPComp.bind X fun _ => SPComp.pure false) h₀ = 0 := by
  refine le_antisymm ?_ bot_le
  calc _ ≤ prTrue (SPComp.bind X fun _ => (SPComp.fail : SPComp Bool)) h₀ :=
        prTrue_bind_le_of_le _ _ _ _ fun _ _ => by simp [prTrue_pure]
    _ = 0 := by rw [bind_fail_right, prTrue_fail]

/-- **Two systems that agree before a switch.** Let `S` and `T` have deterministic steps `f` and
`g` and the same initial state, and let an invariant of `S` hold initially and be kept by `f`. If
`f` and `g` agree at the states of the invariant that are not switched, and from a switched state
`f` stays switched and sets the bad event only when it was set, then the bad event of the run of
`S` has probability at most that of the run of `T`. -/
theorem prBad_le_of_agree_until (S T : Sys τ E O) (bad sw : τ → Bool) (f g : τ → E → τ × O)
    (hf : ∀ t e, S.step t e = SPComp.pure (f t e)) (hg : ∀ t e, T.step t e = SPComp.pure (g t e))
    (hinit : S.init = T.init) (Inv : τ → Prop) (hInv0 : Inv S.init)
    (hInv : ∀ t e, Inv t → Inv (f t e).1)
    (hagree : ∀ t e, Inv t → sw t = false → f t e = g t e)
    (hsw : ∀ t e, Inv t → sw t = true → sw (f t e).1 = true)
    (hfreeze : ∀ t e, Inv t → sw t = true → bad (f t e).1 = true → bad t = true)
    (Z : Env (Strat ζ E O) ζ) : prBad S bad Z ≤ prBad T bad Z := by
  have hnfS := loop_noFail S bad Z.input fun t e => by rw [hf]; exact SPComp.pure_noFail _
  have hnfT := loop_noFail T bad Z.input fun t e => by rw [hg]; exact SPComp.pure_noFail _
  have key : ∀ n z t b, Inv t → (bad t = true → b = true) → ∀ h,
      prTrue (SPComp.bind (loop S bad Z.input n (z, t, b)) fun c => SPComp.pure c.2.2) h ≤
        prTrue (SPComp.bind (loop T bad Z.input n (z, t, b)) fun c => SPComp.pure c.2.2) h := by
    intro n
    induction n with
    | zero => intro z t b _ _ h; simp [loop, SPComp.pure_bind]
    | succ n ih =>
      intro z t b ht hb h
      cases hs : sw t
      · simp only [loop, SPComp.bind_assoc, hf, hg, SPComp.pure_bind]
        refine prTrue_bind_le_of_le _ _ _ _ fun a h₁ => ?_
        have hI := hInv t a.2 ht
        rw [hagree t a.2 ht hs] at hI ⊢
        refine prTrue_bind_le_of_le _ _ _ _ fun z' h₂ => ?_
        exact ih _ _ _ hI (fun h' => by simp [h']) h₂
      · rw [loop_flag_frozen S bad sw f hf Inv hInv hsw hfreeze Z.input (n + 1) z t b ht hs hb]
        cases b
        · rw [prTrue_bind_const_false]
          exact bot_le
        · rw [loop_flag_true T bad Z.input (n + 1) z t, prTrue_bind_const_true _ (hnfS _ _),
            prTrue_bind_const_true _ (hnfT _ _)]
  unfold prBad run
  rw [← hinit]
  exact key _ _ _ _ hInv0 id _

end Frozen

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig}

namespace SqProtoS

/-- A new entry sets the bad event of a local formula only by falsifying it at the history
before it. -/
theorem locBadH_cons (φ : NameVal N → SqHist F A → Entry A (SqMsg F) → Bool) (ν : NameVal N)
    (x : Entry A (SqMsg F)) (h : SqHist F A) (H : locBadH φ (some ν, x :: h) = true) :
    φ ν h x = false ∨ locBadH φ (some ν, h) = true := by
  simp only [locBadH, List.any_cons, Bool.or_eq_true, List.any_eq_true] at H ⊢
  rcases H with H | ⟨y, hy, H⟩
  · rw [histBefore_cons_self] at H
    grind
  · by_cases hyx : y = x
    · subst hyx
      rw [histBefore_cons_self] at H
      grind
    · rw [histBefore_cons_of_ne h hyx] at H
      exact Or.inr ⟨y, hy, H⟩

/-- A step keeps the history or adds one entry to it. -/
theorem stepKS_hist_or (P : SqProtoS N F A C) (ν : NameVal N) (t : SqHist F A × SqStore F C)
    (e : SqEv F A) :
    (P.stepKS ν t e).1.1 = t.1 ∨ ∃ x, (P.stepKS ν t e).1.1 = x :: t.1 := by
  unfold stepKS
  split_ifs <;> simp

end SqProtoS

/-- **A formula of phase 0 across agreeing protocols.** Let `sw` be a switch of the histories that
the steps of `P` keep, and let the steps of `P` and `Q` agree at every history that is not
switched, each with the store of `P`. A formula `φ` that no entry falsifies at a switched history
holds in `P` with the bound it has in `Q`. -/
theorem SqHoldsHS.of_agree_until (P Q : SqProtoS N F A C) (sw : SqHist F A → Bool)
    (φ : NameVal N → SqHist F A → Entry A (SqMsg F) → Bool) (δ : SqBound F A)
    (hagree : ∀ ν h e, sw h = false →
      P.stepKS ν (h, P.storeOf ν h) e = Q.stepKS ν (h, P.storeOf ν h) e)
    (hsw : ∀ ν h e, sw h = true → sw (P.stepKS ν (h, P.storeOf ν h) e).1.1 = true)
    (hφ : ∀ ν h x, sw h = true → φ ν h x = true)
    (hQ : SqHoldsHS Q φ δ) : SqHoldsHS P φ δ := by
  intro ζ Z
  refine le_trans ?_ (hQ ζ Z)
  rw [P.prBad_sysS_eq (fun s => locBadH φ (s.1, s.2.1)) (fun o => by cases o <;> rfl) Z,
    Q.prBad_sysS_eq (fun s => locBadH φ (s.1, s.2.1)) (fun o => by cases o <;> rfl) Z]
  refine Finset.sum_le_sum fun ν _ => mul_le_mul_right ?_ _
  refine prBad_le_of_agree_until (P.stepSys ν) (Q.stepSys ν) _
    (fun t => sw t.1) (P.stepKS ν) (Q.stepKS ν) (fun t e => rfl) (fun t e => rfl) rfl
    (fun t => t.2 = P.storeOf ν t.1) rfl ?_ ?_ ?_ ?_ Z
  · rintro ⟨h, w⟩ e hw
    dsimp only at hw
    subst hw
    exact P.stepKS_storeOf ν h e
  · rintro ⟨h, w⟩ e hw hs
    dsimp only at hw
    subst hw
    exact hagree ν h e hs
  · rintro ⟨h, w⟩ e hw hs
    dsimp only at hw
    subst hw
    exact hsw ν h e hs
  · rintro ⟨h, w⟩ e hw hs hb
    dsimp only at hw hs hb ⊢
    rcases P.stepKS_hist_or ν (h, w) e with he | ⟨x, he⟩
    · rwa [he] at hb
    · rw [he] at hb
      rcases SqProtoS.locBadH_cons φ ν x h hb with H | H
      · rw [hφ ν h x hs] at H
        exact absurd H (by simp)
      · exact H

namespace SqProtoS

/-- **The cut of a protocol at the instances of phase 1.** At an instance with `ph a i = true`
the condition and the output are `false` and no cell is updated; the other instances, the
initial terms and the dependencies are those of `P`. -/
def cut (P : SqProtoS N F A C) (ph : (a : A.Act) → A.Ix a → Bool) : SqProtoS N F A C where
  init := P.init
  cond a i := bif ph a i then .bool false else P.cond a i
  out a i := bif ph a i then .bool false else P.out a i
  upd a i r := bif ph a i then none else P.upd a i r
  dep := P.dep

/-- **The steps of the cut.** From a history with its store at which the step of `P` executes no
instance of phase 1, the step of the cut is the step of `P`. -/
theorem stepKS_cut (P : SqProtoS N F A C) (ph : (a : A.Act) → A.Ix a → Bool) (ν : NameVal N)
    (h : SqHist F A) (e : SqEv F A)
    (hx : ph e.act e.ix = true → (P.stepKS ν (h, P.storeOf ν h) e).2.1 = false) :
    P.stepKS ν (h, P.storeOf ν h) e = (P.cut ph).stepKS ν (h, P.storeOf ν h) e := by
  have hen : (P.cut ph).Enabled h e.act e.ix ↔ P.Enabled h e.act e.ix := Iff.rfl
  have hcell : (P.cut ph).cellVal ν = P.cellVal ν := rfl
  cases hph : ph e.act e.ix
  · have hc : (P.cut ph).condVal ν (P.storeOf ν h) e.act e.ix e.inp =
        P.condVal ν (P.storeOf ν h) e.act e.ix e.inp := by
      simp only [condVal, hcell]
      simp [cut, hph]
    have ho : (P.cut ph).outVal ν (P.storeOf ν h) e.act e.ix e.inp =
        P.outVal ν (P.storeOf ν h) e.act e.ix e.inp := by
      simp only [outVal, hcell]
      simp [cut, hph]
    have hu : (P.cut ph).updStore ν (P.storeOf ν h) e.act e.ix e.inp =
        P.updStore ν (P.storeOf ν h) e.act e.ix e.inp := by
      funext r
      simp only [updStore, hcell]
      simp [cut, hph]
    unfold stepKS
    by_cases he : P.Enabled h e.act e.ix
    · rw [ite_eq_left he, ite_eq_left (hen.mpr he), hc, ho, hu]
    · rw [ite_eq_right he, ite_eq_right fun h' => he (hen.mp h')]
  · have hP := hx hph
    have hc : (P.cut ph).condVal ν (P.storeOf ν h) e.act e.ix e.inp = false := by
      simp [condVal, cut, hph, STm.eval, Msg.isTrue]
    unfold stepKS at hP ⊢
    by_cases he : P.Enabled h e.act e.ix
    · rw [ite_eq_left he] at hP
      have hb : (histExec h && P.condVal ν (P.storeOf ν h) e.act e.ix e.inp) = false := hP
      rw [ite_eq_left he, ite_eq_left (hen.mpr he), hc, Bool.and_false]
      simp [hb]
    · rw [ite_eq_right he, ite_eq_right fun h' => he (hen.mp h')]

end SqProtoS

/-- **The phase-truncation rule.** Let `sw` be a switch of the histories that the steps of `P`
keep, and let `P` execute no instance of phase 1 (`ph a i = true`) at a history that is not
switched. A formula of phase 0, which no entry falsifies at a switched history, holds in `P` with
the bound it has in the cut `P.cut ph`. -/
theorem SqHoldsHS.of_cut (P : SqProtoS N F A C) (ph : (a : A.Act) → A.Ix a → Bool)
    (sw : SqHist F A → Bool)
    (φ : NameVal N → SqHist F A → Entry A (SqMsg F) → Bool) (δ : SqBound F A)
    (hph : ∀ ν h e, sw h = false → ph e.act e.ix = true →
      (P.stepKS ν (h, P.storeOf ν h) e).2.1 = false)
    (hsw : ∀ ν h e, sw h = true → sw (P.stepKS ν (h, P.storeOf ν h) e).1.1 = true)
    (hφ : ∀ ν h x, sw h = true → φ ν h x = true)
    (hQ : SqHoldsHS (P.cut ph) φ δ) : SqHoldsHS P φ δ :=
  SqHoldsHS.of_agree_until P (P.cut ph) sw φ δ
    (fun ν h e hs => P.stepKS_cut ph ν h e (hph ν h e hs)) hsw hφ hQ

/-- **The key positions of the cut.** If the key `k` does not occur in the initial terms and
occurs in the conditions, outputs and update terms of the instances of phase 0 only as the key of
`h₀`, then the cut at the instances of phase 1 satisfies `SqProtoS.KeyPos`. -/
theorem SqProtoS.KeyPos.cut [DecidableEq F.Hs] (P : SqProtoS N F A C)
    (ph : (a : A.Act) → A.Ix a → Bool) (k : N.Sym) (h₀ : F.Hs)
    (hinit : ∀ r i, (P.init r).occurs k i = false)
    (hcond : ∀ a i, ph a i = false → (P.cond a i).KeyPos k h₀ = true)
    (hout : ∀ a i, ph a i = false → (P.out a i).KeyPos k h₀ = true)
    (hupd : ∀ a i r t, ph a i = false → P.upd a i r = some t → t.KeyPos k h₀ = true) :
    (P.cut ph).KeyPos k h₀ where
  init := hinit
  cond a i := by
    cases hp : ph a i
    · simpa [SqProtoS.cut, hp] using hcond a i hp
    · simp [SqProtoS.cut, hp, STm.KeyPos]
  out a i := by
    cases hp : ph a i
    · simpa [SqProtoS.cut, hp] using hout a i hp
    · simp [SqProtoS.cut, hp, STm.KeyPos]
  upd a i r t := by
    cases hp : ph a i
    · simpa [SqProtoS.cut, hp] using hupd a i r t hp
    · simp [SqProtoS.cut, hp]

namespace FlowDescP

variable (P : FlowDescP N F A) [Fintype P.T.D.Role] [DecidableEq P.T.D.Role]
  [∀ r, Fintype (P.T.D.Sess r)] [∀ r, DecidableEq (P.T.D.Sess r)]

/-- A step of `toSqSP` keeps the switch. -/
theorem switched_stepKS (ν : NameVal N) (h : SqHist F A) (e : SqEv F A)
    (hs : P.switched h = true) :
    P.switched (P.toSqSP.stepKS ν (h, P.toSqSP.storeOf ν h) e).1.1 = true := by
  rcases P.toSqSP.stepKS_hist_or ν (h, P.toSqSP.storeOf ν h) e with he | ⟨x, he⟩
  · rw [he]
    exact hs
  · rw [he]
    exact P.switched_append h [x] hs

/-- **The phase-truncation rule at the phase reading.** A formula that no entry falsifies at a
switched history holds in `toSqSP` with the bound it has in the cut of `toSqSP` at the blocks of
phase 1. -/
theorem holds_of_cut (φ : NameVal N → SqHist F A → Entry A (SqMsg F) → Bool) (δ : SqBound F A)
    (hφ : ∀ ν h x, P.switched h = true → φ ν h x = true)
    (hQ : SqHoldsHS (P.toSqSP.cut P.phaseAt) φ δ) : SqHoldsHS P.toSqSP φ δ := by
  refine SqHoldsHS.of_cut P.toSqSP P.phaseAt P.switched φ δ ?_ (P.switched_stepKS) hφ hQ
  intro ν h e hs hp
  by_contra hne
  have he := P.exec_phase ν h e (by simpa using hne)
  rw [hp, hs] at he
  exact absurd he (by simp)

end FlowDescP

/-! ## A test: a leak after the switch -/

namespace Examples.PhaseLeak

/-- One cell, the phase cell. -/
def leakCells : CellSig where
  Cell := Unit
  Idx _ := Unit

/-- The phase cell. -/
def phc : CRef leakCells := ⟨(), ()⟩

/-- Two actions with one instance each: `false` switches, `true` leaks. -/
abbrev leakActs : ActSig where
  Act := Bool
  Ix _ := Unit

variable (s : N.Sym) (i₀ : N.Idx s)

/-- **A protocol that leaks the name `s[i₀]` after the switch.** The action `false`, of phase 0,
runs while the phase cell is `false`, outputs `true` and sets the cell; the action `true`, of
phase 1, runs when the cell is `true` and outputs `s[i₀]`. -/
def leakProto : SqProtoS N F leakActs leakCells where
  init _ := .bool false
  cond a _ := bif a then .var phc else .ite (.var phc) (.bool false) (.bool true)
  out a _ := bif a then .name s i₀ else .bool true
  upd a _ _ := bif a then none else some (.bool true)
  dep _ _ _ _ := false

/-- Whether a history has executed the switch action `false`. -/
def leakSw (h : SqHist F leakActs) : Bool := h.any fun x => x.exec && !x.act

/-- Whether a message is a name. -/
def isNameMsg : SqMsg F → Bool
  | .name _ _ => true
  | _ => false

/-- The formula of phase 0: before the switch, no entry outputs a name. -/
def noNameFml (_ : NameVal N) (pre : SqHist F leakActs) (x : Entry leakActs (SqMsg F)) : Bool :=
  leakSw pre || !isNameMsg x.out

/-- The phase cell holds the switch. -/
theorem cellVal_leak (ν : NameVal N) (h : SqHist F leakActs) :
    (leakProto s i₀).cellVal ν ((leakProto s i₀).storeOf ν h) phc = .bool (leakSw h) := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    cases hx : x.exec <;> cases ha : x.act <;>
      simp_all [SqProtoS.storeOf, SqProtoS.updStore, SqProtoS.cellVal, leakProto, leakSw,
        STm.eval]

/-- Before the switch, the leak does not execute. -/
theorem leak_exec (ν : NameVal N) (h : SqHist F leakActs) (e : SqEv F leakActs)
    (hs : leakSw h = false) (ha : e.act = true) :
    ((leakProto s i₀).stepKS ν (h, (leakProto s i₀).storeOf ν h) e).2.1 = false := by
  have hc := cellVal_leak s i₀ ν h
  rw [hs] at hc
  have hcv : (leakProto s i₀).condVal ν ((leakProto s i₀).storeOf ν h) e.act e.ix e.inp =
      false := by
    rcases e with ⟨a, i, inp⟩
    dsimp only at ha
    subst ha
    change (STm.eval ν inp ((leakProto s i₀).cellVal ν ((leakProto s i₀).storeOf ν h))
      (.var phc)).isTrue = false
    simp only [STm.eval, hc]
    rfl
  unfold SqProtoS.stepKS
  split_ifs <;> simp [hcv]

/-- **Phase truncation on the leak.** Before the switch no entry outputs a name: the formula
holds with error `0` in `leakProto`, which outputs `s[i₀]` after the switch, because it holds in
the cut at the action `true`, which outputs no name. -/
theorem leak_noName : SqHoldsHS (leakProto (F := F) s i₀) noNameFml fun _ _ => 0 := by
  refine SqHoldsHS.of_cut _ (fun a _ => a) leakSw _ _
    (fun ν h e hs ha => leak_exec s i₀ ν h e hs ha) ?_ ?_ ?_
  · intro ν h e hs
    rcases (leakProto s i₀).stepKS_hist_or ν (h, (leakProto s i₀).storeOf ν h) e with he | ⟨x, he⟩
    · rw [he]
      exact hs
    · rw [he]
      grind [leakSw]
  · intro ν h x hs
    simp [noNameFml, hs]
  · refine SqHoldsHS.of_inv _ _ (fun _ t => ∀ x ∈ t.1, isNameMsg x.out = false)
      (fun _ => by simp) ?_ ?_
    · intro ν t e ht x hx
      by_cases hE : ((leakProto (F := F) s i₀).cut fun a _ => a).Enabled t.1 e.act e.ix
      · rw [SqProtoS.stepKS_hist _ ν t e hE] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · cases ha : e.act <;>
            simp [SqProtoS.stepEntry, SqProtoS.outVal, SqProtoS.cut, leakProto, ha, STm.eval,
              isNameMsg] <;> split <;> grind
        · exact ht x hx
      · have he : (((leakProto (F := F) s i₀).cut fun a _ => a).stepKS ν t e).1.1 = t.1 := by
          simp [SqProtoS.stepKS, hE]
        rw [he] at hx
        exact ht x hx
    · intro ν t ht
      simp only [locBadH, noNameFml, List.any_eq_false]
      intro x hx
      simp [ht x hx]

end Examples.PhaseLeak

end CatCrypt.Crypto.SquirrelLogic
