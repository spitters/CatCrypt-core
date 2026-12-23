/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.Fresh

/-!
# Reachable histories of protocols with cells

The histories that the steps of a protocol with cells reach at a valuation, each with the store of
its history. A local formula holds with the error of a formula that implies it at the reachable
histories, and two protocols with the same dependencies are equivalent with bound `0` when their
conditions and outputs agree at the reachable histories, each read at the store of its own
updates. The second rule replaces a cell by the term it holds whenever it is read, and drops a
cell that no term reads.

## Main results

* `SqProtoS.Reach` — the histories reached at a valuation.
* `SqProtoS.Reach.cons_histBefore`, `SqProtoS.Reach.cons_inv` — every entry of a reachable history
  with the history before it is reachable, and a reachable history with a newest entry is a step
  of an enabled instance from a reachable history.
* `SqHoldsHS.weaken_reach` — weakening of a local formula at the reachable histories.
* `SqProtoS.indist_of_agree_reach` — equivalence with bound `0` of two protocols whose
  conditions and outputs agree at the reachable histories of the first.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig}

namespace SqProtoS

/-- The histories that the steps of `P` reach at the valuation `ν`, each step taken at the store
of its history. -/
inductive Reach (P : SqProtoS N F A C) (ν : NameVal N) : SqHist F A → Prop
  /-- The empty history. -/
  | nil : P.Reach ν []
  /-- A step from a reachable history. -/
  | step {h : SqHist F A} (e : SqEv F A) :
      P.Reach ν h → P.Reach ν (P.stepKS ν (h, P.storeOf ν h) e).1.1

/-- An entry of a reachable history, with the history before it, is a reachable history. -/
theorem Reach.cons_histBefore {P : SqProtoS N F A C} {ν : NameVal N} {H : SqHist F A}
    (hR : P.Reach ν H) : ∀ x ∈ H, P.Reach ν (x :: histBefore H x) := by
  induction hR with
  | nil => intro x hx; simp at hx
  | @step h e hR ih =>
    intro x hx
    by_cases hE : P.Enabled h e.act e.ix
    · have he := P.stepKS_hist ν (h, P.storeOf ν h) e hE
      set y := P.stepEntry ν (h, P.storeOf ν h) e
      have hy : P.Reach ν (y :: h) := he ▸ Reach.step e hR
      rw [he] at hx ⊢
      by_cases hxy : x = y
      · subst hxy
        rw [histBefore_cons_self]
        exact hy
      · rw [histBefore_cons_of_ne h hxy]
        exact ih x (List.mem_of_ne_of_mem hxy hx)
    · have hs : (P.stepKS ν (h, P.storeOf ν h) e).1.1 = h := by simp [stepKS, hE]
      rw [hs] at hx ⊢
      exact ih x hx

/-- A reachable history with a newest entry `x` is the step of an enabled instance from the
reachable history before `x`, which appends `x`. -/
theorem Reach.cons_inv {P : SqProtoS N F A C} {ν : NameVal N} {H : SqHist F A}
    (hR : P.Reach ν H) : ∀ x pre, H = x :: pre → P.Reach ν pre ∧
      P.Enabled pre x.act x.ix ∧ x = P.stepEntry ν (pre, P.storeOf ν pre) ⟨x.act, x.ix, x.inp⟩ := by
  induction hR with
  | nil => intro x pre h; simp at h
  | @step h e hR ih =>
    intro x pre hx
    by_cases hE : P.Enabled h e.act e.ix
    · rw [P.stepKS_hist ν (h, P.storeOf ν h) e hE] at hx
      obtain ⟨rfl, rfl⟩ := List.cons.inj hx
      exact ⟨hR, hE, by simp [stepEntry]⟩
    · have hs : (P.stepKS ν (h, P.storeOf ν h) e).1.1 = h := by simp [stepKS, hE]
      rw [hs] at hx
      exact ih x pre hx

end SqProtoS

open Classical in
/-- **Weakening at the reachable histories.** If `φ` holds in `P` with error `δ` and implies `ψ`
at every entry whose history, ending with that entry, is reachable, then `ψ` holds with error
`δ`. -/
theorem SqHoldsHS.weaken_reach {P : SqProtoS N F A C}
    {φ ψ : NameVal N → SqHist F A → Entry A (SqMsg F) → Bool} {δ : SqBound F A}
    (h : SqHoldsHS P φ δ)
    (hφ : ∀ ν pre x, P.Reach ν (x :: pre) → φ ν pre x = true → ψ ν pre x = true) :
    SqHoldsHS P ψ δ := by
  set χ : NameVal N → SqHist F A → Entry A (SqMsg F) → Bool :=
    fun ν pre x => decide (P.Reach ν (x :: pre)) with hχ
  have hR : SqHoldsHS P χ fun _ _ => 0 := by
    refine SqHoldsHS.of_inv P χ (fun ν t => t.2 = P.storeOf ν t.1 ∧ P.Reach ν t.1)
      (fun ν => ⟨rfl, SqProtoS.Reach.nil⟩) ?_ ?_
    · rintro ν ⟨h, w⟩ e ⟨hw, hr⟩
      dsimp only at hw hr
      subst hw
      exact ⟨P.stepKS_storeOf ν h e, SqProtoS.Reach.step e hr⟩
    · rintro ν ⟨h, w⟩ ⟨-, hr⟩
      simp only [locBadH, List.any_eq_false]
      intro x hx
      simp [hχ, hr.cons_histBefore x hx]
  intro ζ Z
  have hle := (prBad_mono P.sysS (bad := fun c => locBadH ψ ((P.absS c).1, (P.absS c).2.1))
    (bad' := fun c => locBadH φ ((P.absS c).1, (P.absS c).2.1) ||
      locBadH χ ((P.absS c).1, (P.absS c).2.1)) ?_ Z).trans
    (prBad_or_le P.sysS _ _ Z)
  · simpa using hle.trans (add_le_add (h ζ Z) (hR ζ Z))
  · intro c
    generalize P.absS c = st
    rintro hb
    rcases st with ⟨_ | ν, H, w⟩
    · simp [locBadH] at hb
    · simp only [locBadH, List.any_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        Bool.or_eq_true] at hb ⊢
      obtain ⟨x, hx, hψ⟩ := hb
      by_cases hr : P.Reach ν (x :: histBefore H x)
      · refine Or.inl ⟨x, hx, ?_⟩
        cases hφx : φ ν (histBefore H x) x
        · rfl
        · simp [hφ ν _ x hr hφx] at hψ
      · exact Or.inr ⟨x, hx, by simp [hχ, hr]⟩

namespace SqProtoS

/-- **Agreeing steps.** If the conditions of `P` and `Q`, with the same dependencies, agree at an
enabled instance after a history whose `exec` value is true, each at the store of its own
updates, and so do their outputs when the condition holds, the steps of `P` and `Q` from that
history reach the same history and output. -/
theorem stepKS_agree {C' : CellSig} (P : SqProtoS N F A C) (Q : SqProtoS N F A C')
    (hd : P.dep = Q.dep) (ν : NameVal N) (h : SqHist F A) (e : SqEv F A)
    (hag : P.Enabled h e.act e.ix → histExec h = true →
      P.condVal ν (P.storeOf ν h) e.act e.ix e.inp = Q.condVal ν (Q.storeOf ν h) e.act e.ix e.inp ∧
      (P.condVal ν (P.storeOf ν h) e.act e.ix e.inp = true →
        P.outVal ν (P.storeOf ν h) e.act e.ix e.inp =
          Q.outVal ν (Q.storeOf ν h) e.act e.ix e.inp)) :
    (P.stepKS ν (h, P.storeOf ν h) e).1.1 = (Q.stepKS ν (h, Q.storeOf ν h) e).1.1 ∧
      (P.stepKS ν (h, P.storeOf ν h) e).2 = (Q.stepKS ν (h, Q.storeOf ν h) e).2 := by
  have hen : P.Enabled h e.act e.ix ↔ Q.Enabled h e.act e.ix := by simp [Enabled, hd]
  by_cases hE : P.Enabled h e.act e.ix
  · have hE' := hen.mp hE
    by_cases hx : histExec h = true
    · obtain ⟨hc, ho⟩ := hag hE hx
      by_cases hcv : P.condVal ν (P.storeOf ν h) e.act e.ix e.inp = true
      · simp [stepKS, hE, hE', hx, ← hc, hcv, ho hcv]
      · simp [stepKS, hE, hE', hx, ← hc, hcv]
    · simp [stepKS, hE, hE', hx]
  · have hE' : ¬ Q.Enabled h e.act e.ix := fun h' => hE (hen.mpr h')
    simp [stepKS, hE, hE']

end SqProtoS

/-- **Equivalence at agreeing reachable steps.** Let `P` and `Q`, over cell signatures `C` and
`C'`, have the same dependencies, and let their conditions agree at every enabled instance after a
reachable history of `P` whose `exec` value is true, each read at the store of its own updates,
and their outputs when the condition holds. Then `P` and `Q` are equivalent with bound `0`. -/
theorem SqProtoS.indist_of_agree_reach {C' : CellSig} {P : SqProtoS N F A C}
    {Q : SqProtoS N F A C'}
    (hd : P.dep = Q.dep)
    (hag : ∀ (ν : NameVal N) (h : SqHist F A) (e : SqEv F A), P.Reach ν h →
      P.Enabled h e.act e.ix → histExec h = true →
      P.condVal ν (P.storeOf ν h) e.act e.ix e.inp = Q.condVal ν (Q.storeOf ν h) e.act e.ix e.inp ∧
      (P.condVal ν (P.storeOf ν h) e.act e.ix e.inp = true →
        P.outVal ν (P.storeOf ν h) e.act e.ix e.inp =
          Q.outVal ν (Q.storeOf ν h) e.act e.ix e.inp)) :
    Indist P.sysS Q.sysS fun _ _ => 0 := by
  have hgo : ∀ (ν : NameVal N) (h : SqHist F A) (e : SqEv F A), P.Reach ν h →
      (((P.stepKS ν (h, P.storeOf ν h) e).1.1,
          Q.storeOf ν (P.stepKS ν (h, P.storeOf ν h) e).1.1),
        (P.stepKS ν (h, P.storeOf ν h) e).2) = Q.stepKS ν (h, Q.storeOf ν h) e := by
    intro ν h e hr
    obtain ⟨h1, h2⟩ := P.stepKS_agree Q hd ν h e (hag ν h e hr)
    have hs := Q.stepKS_storeOf ν h e
    rw [h1, h2]
    exact Prod.ext (Prod.ext rfl hs.symm) rfl
  have hν : ∀ ν, Indist (P.stepSys ν) (Q.stepSys ν) fun _ _ => 0 := by
    intro ν
    refine realizes_zero_of_stepMap_on (P.stepSys ν) (Q.stepSys ν)
      (fun t => t.2 = P.storeOf ν t.1 ∧ P.Reach ν t.1) (fun t => (t.1, Q.storeOf ν t.1))
      ⟨rfl, SqProtoS.Reach.nil⟩ rfl ?_ ?_
    · rintro ⟨h, w⟩ e ⟨hw, hr⟩
      dsimp only at hw hr
      subst hw
      exact ⟨Unit, SPComp.pure (), fun _ => P.stepKS ν (h, P.storeOf ν h) e,
        by rw [SPComp.pure_bind]; rfl,
        fun _ => ⟨P.stepKS_storeOf ν h e, SqProtoS.Reach.step e hr⟩⟩
    · rintro ⟨h, w⟩ e ⟨hw, hr⟩
      dsimp only at hw hr
      subst hw
      rw [P.stepSys_step, Q.stepSys_step, SPComp.map_pure]
      exact congrArg SPComp.pure (hgo ν h e hr)
  intro ζ Z
  refine (P.adv_sysS_le_sum Q Z).trans (le_of_eq ?_)
  refine Finset.sum_eq_zero fun ν _ => ?_
  have h0 : adv (P.stepSys ν) (Q.stepSys ν) Z = 0 := nonpos_iff_eq_zero.mp (hν ν ζ Z)
  rw [h0, mul_zero]

end CatCrypt.Crypto.SquirrelLogic
