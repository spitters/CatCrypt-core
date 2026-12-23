/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Semantics
public import CatCryptCore.Squirrel.State.Semantics
public import CatCryptCore.Crypto.UCCoupling
public import CatCryptCore.Crypto.UCGlobal
public import CatCryptCore.Crypto.UCRoundHybrid
public import CatCryptCore.Crypto.ForkingLemma

/-!
# Structural rules of Squirrel's logic with concrete bounds

The structural rules of the logic of Squirrel (Baelde, Delaune, Jacomme, Koutsos, Moreau,
IEEE S&P 2021; Baelde, Koutsos, Lallemand, LICS 2023) for the semantics of
`CatCrypt.Crypto.SquirrelLogic.Semantics`. Every bound is a function of the environment, which
schedules the actions adaptively.

## Main results

* `SqProto.indist_fa` — outputs put into the same name-free context; the bound is taken at the
  environment `ctxEnv C Z` that applies the context itself.
* `SqProto.indist_deduce` — outputs equal to the outputs put into a name-free context, as `fa`.
* `SqProto.indist_rewrite_cond` — conditions rewritten by the local fact that they agree, with
  the error of that fact (`adv_le_prBad`).
* `SqProto.indist_induction_rounds` — a hybrid over the rounds of the environment
  (`Realizes.hybrid_rounds`): the bounds of the steps summed over the rounds.
* `fresh_global` — names output by one action renamed by a permutation fixing the names read
  elsewhere, bound `0`.
* `fresh_local` — a name occurring neither in the protocol nor in `t` differs from `t` at every
  executed instance, error `q / |N.Val s|`, `q` the number of rounds.
* `SqHoldsH.mono`, `SqHoldsH.forall` — weakening, and the union bound for `∀ j ∈ J, φ j`, with
  the sum of the errors, for local formulas over the history; `SqHolds.mono`, `SqHolds.forall`
  are their instances.
* `SqProto.holds_once` — no executed instance was executed before, error `0`: a local formula
  that reads the history.
* The bad-event lemmas `prBad_mono`, `prBad_or_le`, `prBad_false` are core's
  (`CatCrypt.Crypto.UCTransparent`).

`~` is not a congruence for contexts that read a name (`n, n ~ n, n` and `n ~ n'` but not
`n, n ~ n, n'`): `fa` and `deduce` take name-free contexts.

The section `Examples` instantiates each rule: `fresh_local` at Boolean names (bound `q / 2`),
`rewrite_cond` with that error, `fa` and `deduce` on the result, and `fresh_global` with a
transposition.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig}

/-! ## Induction over the rounds -/

/-- **Induction over the rounds.** If each `H i` is equivalent to `H (i + 1)` with bound `b i`,
and `H` at the number of rounds of the environment is at distance at most `c` from `I`, then
`H 0` is equivalent to `I` with the bounds of the steps summed over the rounds, plus `c`. -/
theorem SqProto.indist_induction_rounds (H : ℕ → SqProto N F A) (I : SqProto N F A)
    (b : ℕ → SqBound F A) (c : SqBound F A)
    (h : ∀ i, Indist (H i).sys (H (i + 1)).sys (b i))
    (hend : ∀ (ζ : Type) (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ),
      adv (H Z.input.rounds).sys I.sys Z ≤ c ζ Z) :
    Indist (H 0).sys I.sys fun ζ Z => ∑ i ∈ Finset.range Z.input.rounds, b i ζ Z + c ζ Z :=
  Realizes.hybrid_rounds (fun i => (H i).sys) I.sys b c h hend

/-! ## Function application and deduction -/

/-- The output map of the context `C` at the input `inp`: the context applied to the output
when `exec` holds, the empty message otherwise. A name-free context evaluates at any
valuation alike (`STm.eval_nameFree`). -/
noncomputable def ctxOut (C : STm N F Unit) (inp : SqMsg F) (o : SqOut F) : SqOut F :=
  (o.1, if o.1 then C.eval (Classical.arbitrary (NameVal N)) inp (fun _ => o.2) else .empty)

/-- The entry with its output mapped by the context `C`. -/
noncomputable def ctxEntry (C : STm N F Unit) (x : Entry A (SqMsg F)) : Entry A (SqMsg F) :=
  { x with out := (ctxOut C x.inp (x.exec, x.out)).2 }

/-- The reduction of `fa`: the environment `Z` with the context `C` applied to every output
before `Z` observes it. -/
noncomputable def ctxEnv (C : STm N F Unit) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    Env (Strat (ζ × SqMsg F) (SqEv F A) (SqOut F)) (ζ × SqMsg F) :=
  (Open.relabel (Msg.empty : SqMsg F) (fun e : SqEv F A => (e.inp, e)) (ctxOut C)).reduceEnv Z

namespace SqProto

/-- A step of the protocol with outputs in a name-free context is a step of the protocol with
its output mapped by the context. -/
theorem stepK_mapOut (P : SqProto N F A) (C : STm N F Unit) (hC : C.nameFree = true)
    (ν : NameVal N) (h : SqHist F A) (e : SqEv F A) :
    (P.mapOut C).stepK ν (h.map (ctxEntry C)) e =
      ((P.stepK ν h e).1.map (ctxEntry C), ctxOut C e.inp (P.stepK ν h e).2) := by
  have hkey : (h.map (ctxEntry C)).map Entry.key = h.map Entry.key := by
    simp only [List.map_map]; rfl
  have hex : histExec (h.map (ctxEntry C)) = histExec h := by cases h <;> rfl
  have hen : (P.mapOut C).Enabled (h.map (ctxEntry C)) e.act e.ix ↔
      P.Enabled h e.act e.ix := by
    simp only [Enabled, hkey, mapOut]
  have hout : ∀ ν a i inp, (P.mapOut C).outVal ν a i inp =
      C.eval (Classical.arbitrary (NameVal N)) inp (fun _ => P.outVal ν a i inp) := by
    intro ν a i inp
    simp only [outVal, mapOut, STm.eval_bind]
    exact STm.eval_nameFree hC _ _ _ _
  by_cases he : P.Enabled h e.act e.ix
  · have he' := hen.mpr he
    have hcv : (P.mapOut C).condVal ν e.act e.ix e.inp = P.condVal ν e.act e.ix e.inp := rfl
    simp only [stepK, he, he', ite_true, hex, hout, hcv]
    cases histExec h && P.condVal ν e.act e.ix e.inp <;> simp [ctxOut, ctxEntry]
  · have he' : ¬ (P.mapOut C).Enabled (h.map (ctxEntry C)) e.act e.ix :=
      fun h' => he (hen.mp h')
    simp [stepK, he, he', ctxOut]

/-- The view of the system of a protocol is the view of the keyed system `P.keyed` with the
valuation drawn at the first activation. -/
theorem view_sys_eq_lazy (P : SqProto N F A) {ζ : Type} (Z : Strat ζ (SqEv F A) (SqOut F)) :
    view P.sys Z = view (P.keyed.lazy (nameDist N)) Z := by
  rw [P.view_sys, KeyedSys.view_lazy _ _ (fun _ _ _ hu => by simp [keyed] at hu), nameDist,
    ofPMF_uniformFintype, sampleFrom_uniform]

/-- The system of a protocol realizes the lazily keyed system `P.keyed` at distance `0`. -/
theorem indist_sys_lazy (P : SqProto N F A) :
    Indist P.sys (P.keyed.lazy (nameDist N)) fun _ _ => 0 := fun ζ => by
  rw [show (view P.sys : Strat ζ (SqEv F A) (SqOut F) → SPComp ζ) =
    view (P.keyed.lazy (nameDist N)) from funext fun Z => P.view_sys_eq_lazy Z]
  exact DistC.refl _

/-- The protocol with outputs in a name-free context realizes the relabelled system of the
protocol at distance `0`. -/
theorem indist_mapOut (P : SqProto N F A) (C : STm N F Unit) (hC : C.nameFree = true) :
    Indist (P.sys.relabel (fun e : SqEv F A => (e.inp, e)) (ctxOut C)) (P.mapOut C).sys
      fun _ _ => 0 := by
  have h1 := Open.realizes_relabel (Msg.empty : SqMsg F) (fun e : SqEv F A => (e.inp, e))
    (ctxOut C) P.indist_sys_lazy
  have h2 : Indist ((P.keyed.lazy (nameDist N)).relabel (fun e : SqEv F A => (e.inp, e))
      (ctxOut C)) ((P.mapOut C).keyed.lazy (nameDist N)) fun _ _ => 0 := by
    refine realizes_zero_of_stepMap _ _ (fun t => (t.1, t.2.map (ctxEntry C))) rfl ?_
    rintro ⟨_ | ν, h⟩ e <;>
      simp [Sys.relabel, KeyedSys.lazy, KeyedSys.lazyStep, keyed, SPComp.map,
        SPComp.pure_bind, stepK_mapOut P C hC]
  intro ζ Z
  have := (h1.trans (h2.trans (UCCoupling.realizes_symm (P.mapOut C).indist_sys_lazy))) ζ Z
  simpa using this

end SqProto

/-- **Function application (`fa`).** Equivalent protocols remain equivalent with every output
put into the same name-free context `C`; the bound is taken at the environment that applies
`C` itself. A context reading a name is excluded: `~` is not a congruence for such contexts. -/
theorem SqProto.indist_fa {P Q : SqProto N F A} {ε : SqBound F A} (C : STm N F Unit)
    (hC : C.nameFree = true) (h : Indist P.sys Q.sys ε) :
    Indist (P.mapOut C).sys (Q.mapOut C).sys fun ζ Z => ε (ζ × SqMsg F) (ctxEnv C Z) := by
  have h1 := Open.realizes_relabel (Msg.empty : SqMsg F) (fun e : SqEv F A => (e.inp, e))
    (ctxOut C) h
  have hP : Indist (P.mapOut C).sys (P.sys.relabel (fun e : SqEv F A => (e.inp, e))
      (ctxOut C)) fun _ _ => 0 := fun ζ => (P.indist_mapOut C hC ζ).symm
  intro ζ Z
  have := (hP.trans (h1.trans (Q.indist_mapOut C hC))) ζ Z
  simpa [ctxEnv] using this

/-- **Deduction (`deduce`).** If the outputs of `P'` and `Q'` are the outputs of `P` and `Q`
put into the same name-free context `C` (the same conditions and dependencies), then the
equivalence of `P` and `Q` gives that of `P'` and `Q'`, with the bound of `fa`. With
`C = ⟨x, D[x]⟩` this adds to the frame a component deducible from it. -/
theorem SqProto.indist_deduce {P Q P' Q' : SqProto N F A} {ε : SqBound F A} (C : STm N F Unit)
    (hC : C.nameFree = true)
    (hcP : ∀ ν a i inp, P'.condVal ν a i inp = P.condVal ν a i inp)
    (hoP : ∀ ν a i inp, P'.outVal ν a i inp = C.eval ν inp fun _ => P.outVal ν a i inp)
    (hdP : P'.dep = P.dep)
    (hcQ : ∀ ν a i inp, Q'.condVal ν a i inp = Q.condVal ν a i inp)
    (hoQ : ∀ ν a i inp, Q'.outVal ν a i inp = C.eval ν inp fun _ => Q.outVal ν a i inp)
    (hdQ : Q'.dep = Q.dep) (h : Indist P.sys Q.sys ε) :
    Indist P'.sys Q'.sys fun ζ Z => ε (ζ × SqMsg F) (ctxEnv C Z) := by
  intro ζ
  have eP : (view P'.sys : Strat ζ (SqEv F A) (SqOut F) → SPComp ζ) = view (P.mapOut C).sys :=
    funext <| SqProto.view_sys_eq_of_vals (Q := P.mapOut C) hcP
      (fun ν a i inp => by
        rw [hoP]; simp only [SqProto.outVal, SqProto.mapOut, STm.eval_bind]) hdP
  have eQ : (view Q'.sys : Strat ζ (SqEv F A) (SqOut F) → SPComp ζ) = view (Q.mapOut C).sys :=
    funext <| SqProto.view_sys_eq_of_vals (Q := Q.mapOut C) hcQ
      (fun ν a i inp => by
        rw [hoQ]; simp only [SqProto.outVal, SqProto.mapOut, STm.eval_bind]) hdQ
  rw [eP, eQ]
  exact SqProto.indist_fa C hC h ζ

/-- **Weakening of a local formula over the history.** -/
theorem SqHoldsH.mono {P : SqProto N F A}
    {φ ψ : NameVal N → SqHist F A → Entry A (SqMsg F) → Bool} {δ : SqBound F A}
    (hφ : ∀ ν pre x, φ ν pre x = true → ψ ν pre x = true) (h : SqHoldsH P φ δ) :
    SqHoldsH P ψ δ := by
  intro ζ Z
  refine le_trans (prBad_mono _ (fun c hs => ?_) Z) (h ζ Z)
  generalize ((P.toS.absS c).1, (P.toS.absS c).2.1) = s at hs ⊢
  rcases s with ⟨_ | ν, hs'⟩
  · simp [locBadH] at hs
  · simp only [locBadH, List.any_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hs ⊢
    obtain ⟨x, hx, hψ⟩ := hs
    refine ⟨x, hx, ?_⟩
    cases hφx : φ ν (histBefore hs' x) x
    · rfl
    · simp [hφ ν _ x hφx] at hψ

/-- **Weakening of a local formula.** -/
theorem SqHolds.mono {P : SqProto N F A} {φ ψ : NameVal N → Entry A (SqMsg F) → Bool}
    {δ : SqBound F A} (hφ : ∀ ν x, φ ν x = true → ψ ν x = true) (h : SqHolds P φ δ) :
    SqHolds P ψ δ :=
  SqHoldsH.mono (fun ν _ x => hφ ν x) h

/-- **Union bound for a universally quantified local formula over the history**:
`∀ j ∈ J, φ j` holds with the sum of the errors of the `φ j`. -/
theorem SqHoldsH.forall {ι : Type} {P : SqProto N F A} (J : Finset ι)
    {φ : ι → NameVal N → SqHist F A → Entry A (SqMsg F) → Bool} {δ : ι → SqBound F A}
    (h : ∀ j ∈ J, SqHoldsH P (φ j) (δ j)) :
    SqHoldsH P (fun ν pre x => decide (∀ j ∈ J, φ j ν pre x = true))
      fun ζ Z => ∑ j ∈ J, δ j ζ Z := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    intro ζ Z
    have hb : locBadH (F := F) (A := A)
        (fun ν pre x => decide (∀ j ∈ (∅ : Finset ι), φ j ν pre x = true)) =
          fun _ => false := by
      funext s; rcases s with ⟨_ | ν, hs⟩ <;> simp [locBadH]
    simp only [hb, prBad_false]
    exact zero_le
  | insert j J hj ih =>
    intro ζ Z
    simp only [Finset.sum_insert hj]
    have ih' := ih fun j' hj' => h j' (Finset.mem_insert_of_mem hj')
    refine le_trans (prBad_mono _ (bad' := fun c =>
      locBadH (φ j) ((P.toS.absS c).1, (P.toS.absS c).2.1) ||
      locBadH (fun ν pre x => decide (∀ j ∈ J, φ j ν pre x = true))
        ((P.toS.absS c).1, (P.toS.absS c).2.1)) (fun c hs => ?_) Z) ?_
    · generalize ((P.toS.absS c).1, (P.toS.absS c).2.1) = s at hs ⊢
      rcases s with ⟨_ | ν, hs'⟩
      · simp [locBadH] at hs
      · simp only [locBadH, List.any_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
          Bool.or_eq_true, decide_eq_false_iff_not, Finset.mem_insert] at hs ⊢
        obtain ⟨x, hx, hn⟩ := hs
        by_cases hjx : φ j ν (histBefore hs' x) x = true
        · refine Or.inr ⟨x, hx, fun hall => hn fun j' hj' => ?_⟩
          rcases hj' with rfl | hj'
          · exact hjx
          · exact hall j' hj'
        · exact Or.inl ⟨x, hx, by simpa using hjx⟩
    · exact le_trans (prBad_or_le _ _ _ Z)
        (add_le_add (h j (Finset.mem_insert_self _ _) ζ Z) (ih' ζ Z))

/-- **Union bound for a universally quantified local formula**: `∀ j ∈ J, φ j` holds with the
sum of the errors of the `φ j`. -/
theorem SqHolds.forall {ι : Type} {P : SqProto N F A} (J : Finset ι)
    {φ : ι → NameVal N → Entry A (SqMsg F) → Bool} {δ : ι → SqBound F A}
    (h : ∀ j ∈ J, SqHolds P (φ j) (δ j)) :
    SqHolds P (fun ν x => decide (∀ j ∈ J, φ j ν x = true)) fun ζ Z => ∑ j ∈ J, δ j ζ Z :=
  SqHoldsH.forall J h

/-! ## Each action instance happens once -/

/-- In a history whose instances are pairwise distinct, no instance occurs before its own
entry. -/
theorem histFind_histBefore_of_nodup {M : Type} :
    ∀ (h : Hist A M), (h.map Entry.key).Nodup → ∀ x ∈ h, histFind (histBefore h x) x.act x.ix = none
  | [], _, _, hx => by simp at hx
  | y :: h, hnd, x, hx => by
    rw [List.map_cons, List.nodup_cons] at hnd
    by_cases hxy : x = y
    · subst hxy
      rw [histBefore_cons_self, histFind, List.find?_eq_none]
      intro z hz hzx
      exact hnd.1 (List.mem_map.mpr ⟨z, hz, by grind [Entry.key]⟩)
    · rw [histBefore_cons_of_ne h hxy]
      exact histFind_histBefore_of_nodup h hnd.2 x (by simpa [hxy] using hx)

/-- A step keeps the instances of the history pairwise distinct. -/
theorem SqProto.nodup_stepK (P : SqProto N F A) (ν : NameVal N) (h : SqHist F A)
    (e : SqEv F A) (hnd : (h.map Entry.key).Nodup) :
    ((P.stepK ν h e).1.map Entry.key).Nodup := by
  unfold SqProto.stepK
  split_ifs with he <;>
    first | exact hnd | exact List.nodup_cons.mpr ⟨he.1, hnd⟩

/-- **Each action instance happens once.** No executed instance was executed before, error
`0`: a local formula over the history. -/
theorem SqProto.holds_once (P : SqProto N F A) :
    SqHoldsH P (fun _ pre x => (histFind pre x.act x.ix).isNone) fun _ _ => 0 := by
  have hgood : ∀ (ν : NameVal N) (h : SqHist F A), (h.map Entry.key).Nodup →
      locBadH (fun _ pre x => (histFind pre x.act x.ix).isNone) (some ν, h) = false := by
    intro ν h hnd
    simp only [locBadH, List.any_eq_false, Bool.not_eq_eq_eq_not, Bool.not_true]
    intro x hx
    simp [histFind_histBefore_of_nodup h hnd x hx]
  refine SqHoldsHS.of_inv P.toS _ (fun _ t => (t.1.map Entry.key).Nodup) (fun _ => List.nodup_nil)
    (fun ν t e ht => ?_) (fun ν t ht => hgood ν t.1 ht)
  rcases t with ⟨h, w⟩
  rw [P.toS_stepKS ν h w e]
  exact P.nodup_stepK ν h e ht

/-! ## Rewriting a condition by a local fact -/

/-- The local formula stating that the conditions of `P` and `Q` have the same truth value at
an executed action instance. -/
noncomputable def condAgree (P Q : SqProto N F A) (ν : NameVal N) (x : Entry A (SqMsg F)) :
    Bool :=
  P.condVal ν x.act x.ix x.inp == Q.condVal ν x.act x.ix x.inp

/-- Steps of two protocols with the same outputs and dependencies agree once the transitions
into states falsifying `condAgree` are discarded. -/
theorem goodK_stepK {P Q : SqProto N F A}
    (ho : ∀ ν a i inp, P.outVal ν a i inp = Q.outVal ν a i inp) (hd : P.dep = Q.dep)
    (ν : NameVal N) (h : SqHist F A) (w : SqStore F CellSig.empty) (e : SqEv F A) :
    goodK (fun t : SqHist F A × SqStore F CellSig.empty => locBad (condAgree P Q) (some ν, t.1))
        (((P.stepK ν h e).1, w), (P.stepK ν h e).2) =
      goodK (fun t : SqHist F A × SqStore F CellSig.empty => locBad (condAgree P Q) (some ν, t.1))
        (((Q.stepK ν h e).1, w), (Q.stepK ν h e).2) := by
  have hE : P.Enabled h e.act e.ix ↔ Q.Enabled h e.act e.ix := by
    simp only [SqProto.Enabled, hd]
  by_cases he : P.Enabled h e.act e.ix
  · have he' := hE.mp he
    simp only [SqProto.stepK, he, he', ite_true, ho]
    by_cases hc : P.condVal ν e.act e.ix e.inp = Q.condVal ν e.act e.ix e.inp
    · rw [hc]
    · simp [goodK, locBad, condAgree, hc]
  · have he' : ¬ Q.Enabled h e.act e.ix := fun h' => he (hE.mpr h')
    simp only [SqProto.stepK, he, he', ite_false]

/-- **Rewriting a condition (`rewrite`).** If `P` and `Q` differ only in their conditions and
the local formula that the two conditions agree holds in `P` with error `δ`, then `P` and `Q`
are equivalent with bound `δ`. -/
theorem SqProto.indist_rewrite_cond {P Q : SqProto N F A} {δ : SqBound F A}
    (ho : ∀ ν a i inp, P.outVal ν a i inp = Q.outVal ν a i inp) (hd : P.dep = Q.dep)
    (h : SqHolds P (condAgree P Q) δ) : Indist P.sys Q.sys δ := by
  intro ζ Z
  have hv : ∀ R : SqProto N F A, view R.sys Z.input = SPComp.bind (SPComp.sample (NameVal N))
      fun ν => view (R.toS.stepSys ν) Z.input := fun R => by
    rw [SqProto.sys, R.toS.view_sysS]
    exact congrArg (SPComp.bind _) (funext fun ν => R.toS.view_keyedS_stepSys ν Z.input)
  have hadv : adv P.sys Q.sys Z ≤ ∑ ν : NameVal N, (Fintype.card (NameVal N) : ℝ≥0∞)⁻¹ *
      adv (P.toS.stepSys ν) (Q.toS.stepSys ν) Z := by
    rw [adv_eq, hv P, hv Q, SPComp.bind_assoc, SPComp.bind_assoc, prTrue_bind_sample,
      prTrue_bind_sample]
    set wt : NameVal N → ℝ≥0∞ := fun _ => (Fintype.card (NameVal N) : ℝ≥0∞)⁻¹
    set f := fun ν => prTrue (SPComp.bind (view (P.toS.stepSys ν) Z.input) Z.dist) Z.heap
    set g := fun ν => prTrue (SPComp.bind (view (Q.toS.stepSys ν) Z.input) Z.dist) Z.heap
    have hf : ∀ ν, f ν ≤ absDiff (f ν) (g ν) + g ν :=
      fun ν => le_tsub_add.trans (add_le_add_left (le_max_left _ _) _)
    have hg : ∀ ν, g ν ≤ absDiff (f ν) (g ν) + f ν :=
      fun ν => le_tsub_add.trans (add_le_add_left (le_max_right _ _) _)
    change absDiff (∑ ν, wt ν * f ν) (∑ ν, wt ν * g ν) ≤ ∑ ν, wt ν * absDiff (f ν) (g ν)
    refine max_le ?_ ?_ <;>
    · rw [tsub_le_iff_right, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun ν _ => by
        rw [← mul_add]; gcongr; first | exact hf ν | exact hg ν
  have hbad : ∀ ν, adv (P.toS.stepSys ν) (Q.toS.stepSys ν) Z ≤
      prBad (P.toS.stepSys ν) (fun t => locBad (condAgree P Q) (some ν, t.1)) Z := fun ν =>
    adv_le_prBad (P.toS.stepSys ν) (Q.toS.stepSys ν) _ rfl
      (fun _ _ => SPComp.pure_noFail _) (fun _ _ => SPComp.pure_noFail _)
      (fun t e _ => by
        rcases t with ⟨h, w⟩
        simp only [SqProtoS.stepSys, SPComp.pure_bind, toS_stepKS, goodK_stepK ho hd]) Z
  refine hadv.trans ((Finset.sum_le_sum fun ν _ =>
    mul_le_mul_of_nonneg_left (hbad ν) zero_le).trans ?_)
  refine Eq.trans_le ?_ (h ζ Z)
  exact (P.toS.prBad_sysS_eq (fun s => locBadH (fun ν _ x => condAgree P Q ν x) (s.1, s.2.1))
    (fun o => by cases o <;> rfl) Z).symm

/-! ## Global freshness -/

/-- The valuation `ν` with the values of the names of symbol `s` permuted by `π`. -/
def permVal (s : N.Sym) (π : Equiv.Perm (N.Idx s)) : NameVal N ≃ NameVal N where
  toFun ν := Function.update ν s fun y => ν s (π y)
  invFun ν := Function.update ν s fun y => ν s (π.symm y)
  left_inv ν := by funext s' y; by_cases hs : s' = s <;> [subst hs; skip] <;> simp [*]
  right_inv ν := by funext s' y; by_cases hs : s' = s <;> [subst hs; skip] <;> simp [*]

/-- **Global freshness (`fresh`).** Renaming the names of symbol `s` output by the action `a`
by a permutation `π` that fixes every index occurring in the conditions and in the outputs of
the other actions gives an equivalent protocol, with bound `0`. With `π` the transposition of
two indices this replaces one fresh name by another. -/
theorem fresh_global (P : SqProto N F A) (a : A.Act) (s : N.Sym) (g : A.Ix a → N.Idx s)
    (π : Equiv.Perm (N.Idx s))
    (hπ : ∀ y, π y ≠ y → (∀ b j, (P.cond b j).occurs s y = false) ∧
      (∀ b j, b ≠ a → (P.out b j).occurs s y = false)) :
    Indist (P.withOut a fun i => .name s (g i)).sys
      (P.withOut a fun i => .name s (π (g i))).sys fun _ _ => 0 := by
  classical
  set P₁ := P.withOut a fun i => .name s (g i)
  set P₂ := P.withOut a fun i => .name s (π (g i))
  -- the valuation `permVal s π ν` makes `P₁` step as `P₂` at `ν`
  have hfix : ∀ (t : STm N F Empty) (ν : NameVal N), (∀ y, π y ≠ y → t.occurs s y = false) →
      ∀ inp ρ, t.eval (permVal s π ν) inp ρ = t.eval ν inp ρ := by
    intro t ν ht inp ρ
    refine STm.eval_congr _ _ _ fun s' y hy => ?_
    by_cases hs : s' = s
    · subst hs
      have : π y = y := by
        by_contra hne
        simp [ht y hne] at hy
      simp [permVal, this]
    · simp [permVal, hs]
  have hstep : ∀ ν, P₁.stepK (permVal s π ν) = P₂.stepK ν := by
    intro ν
    funext h e
    have hc : ∀ b j inp, P₁.condVal (permVal s π ν) b j inp = P₂.condVal ν b j inp := by
      intro b j inp
      simp only [SqProto.condVal, P₁, P₂, SqProto.withOut]
      rw [hfix _ ν fun y hy => (hπ y hy).1 b j]
    have ho : ∀ b j inp, P₁.outVal (permVal s π ν) b j inp = P₂.outVal ν b j inp := by
      intro b j inp
      simp only [SqProto.outVal, P₁, P₂, SqProto.withOut]
      by_cases hb : b = a
      · subst hb
        simp [STm.eval, permVal]
      · simp only [Function.update_of_ne hb]
        rw [hfix _ ν fun y hy => (hπ y hy).2 b j hb]
    have hd : P₁.dep = P₂.dep := rfl
    simp only [SqProto.stepK, SqProto.Enabled, hc, ho, hd]
    split_ifs <;> grind
  have hview : ∀ ζ (Z : Strat ζ (SqEv F A) (SqOut F)), view P₁.sys Z = view P₂.sys Z := by
    intro ζ Z
    rw [SqProto.view_sys, SqProto.view_sys,
      ← SPComp.sample_bind_equiv (permVal s π) (fun ν => view (P₁.keyed.withKey ν) Z)]
    congr 1
    funext ν
    simp only [KeyedSys.withKey, SqProto.keyed, hstep]
  intro ζ
  have : (view P₁.sys : Strat ζ (SqEv F A) (SqOut F) → SPComp ζ) = view P₂.sys :=
    funext (hview ζ)
  rw [this]
  exact DistC.refl _

/-! ## Local freshness -/

/-- The valuation `ν` with the value of the name `s[y]` set to `w`. -/
def NameVal.set (ν : NameVal N) (s : N.Sym) (y : N.Idx s) (w : N.Val s) : NameVal N :=
  Function.update ν s (Function.update (ν s) y w)

/-- The bijection of `NameVal N × N.Val s` exchanging the value of `s[y]` with the second
component. -/
def resampleEquiv (s : N.Sym) (y : N.Idx s) : NameVal N × N.Val s ≃ NameVal N × N.Val s where
  toFun p := (p.1.set s y p.2, p.1 s y)
  invFun p := (p.1.set s y p.2, p.1 s y)
  left_inv p := by ext <;> simp [NameVal.set]
  right_inv p := by ext <;> simp [NameVal.set]

/-- **Resampling one name.** Drawing a valuation is drawing a valuation and then a fresh value
for the name `s[y]`. -/
theorem sample_bind_set (s : N.Sym) (y : N.Idx s) {β : Type} (k : NameVal N → SPComp β) :
    SPComp.bind (SPComp.sample (NameVal N)) k =
      SPComp.bind (SPComp.sample (NameVal N)) fun ν =>
        SPComp.bind (SPComp.sample (N.Val s)) fun w => k (ν.set s y w) := by
  have h1 : ∀ K : NameVal N × N.Val s → SPComp β,
      SPComp.bind (SPComp.sample (NameVal N × N.Val s)) K =
        SPComp.bind (SPComp.sample (NameVal N)) fun ν =>
          SPComp.bind (SPComp.sample (N.Val s)) fun w => K (ν, w) := by
    intro K
    rw [SPComp.sample_prod_eq]
    simp only [SPComp.bind_assoc, SPComp.pure_bind]
  have h2 := SPComp.sample_bind_equiv (resampleEquiv s y) fun p => k p.1
  rw [h1, h1] at h2
  simp only [resampleEquiv, Equiv.coe_fn_mk] at h2
  rw [h2]
  congr 1
  funext ν
  rw [← sampleFrom_uniform, dead_sampleFrom]
  rw [← ofPMF_uniformFintype]
  exact mass_ofPMF _

/-- A uniform value satisfies one of the predicates of `L`, each true at one value at most,
with probability at most `|L| / |V|`. -/
theorem prTrue_sample_any_le (V : Type) [Fintype V] [Nonempty V] (L : List (V → Bool))
    (hL : ∀ p ∈ L, ∀ w w', p w = true → p w' = true → w = w') (h₀ : Heap) :
    prTrue (SPComp.bind (SPComp.sample V) fun w => SPComp.pure (L.any fun p => p w)) h₀ ≤
      (L.length : ℝ≥0∞) / Fintype.card V := by
  induction L with
  | nil =>
    simp only [List.any_nil, List.length_nil, Nat.cast_zero, ENNReal.zero_div]
    exact prTrue_bind_le_const _ _ _ _ fun _ _ => by simp [prTrue_pure]
  | cons p L ih =>
    have hone : prTrue (SPComp.bind (SPComp.sample V) fun w => SPComp.pure (p w)) h₀ ≤
        1 / Fintype.card V := by
      rw [prTrue_bind_sample]
      simp only [prTrue_pure]
      have hsum : ∑ w : V, (if p w = true then (1 : ℝ≥0∞) else 0) ≤ 1 := by
        rw [Finset.sum_boole]
        have : (Finset.univ.filter fun w => p w = true).card ≤ 1 :=
          Finset.card_le_one.mpr fun w hw w' hw' =>
            hL p List.mem_cons_self w w' (by simpa using hw) (by simpa using hw')
        exact_mod_cast this
      calc ∑ w : V, (Fintype.card V : ℝ≥0∞)⁻¹ * (if p w = true then 1 else 0)
          = (Fintype.card V : ℝ≥0∞)⁻¹ * ∑ w : V, (if p w = true then 1 else 0) := by
            rw [Finset.mul_sum]
        _ ≤ (Fintype.card V : ℝ≥0∞)⁻¹ * 1 := by gcongr
        _ = 1 / Fintype.card V := by rw [mul_one, one_div]
    have ih' := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    calc prTrue (SPComp.bind (SPComp.sample V) fun w =>
          SPComp.pure ((p :: L).any fun p => p w)) h₀
        ≤ prTrue (SPComp.bind (SPComp.sample V) fun w => SPComp.pure (p w)) h₀ +
          prTrue (SPComp.bind (SPComp.sample V) fun w => SPComp.pure (L.any fun p => p w)) h₀ :=
          ForkingLemma.prTrue_bind_le_add _ _ _ _ _ fun w h' => by
            simp only [List.any_cons, prTrue_pure]
            cases p w <;> cases L.any fun p => p w <;> simp
      _ ≤ 1 / Fintype.card V + (L.length : ℝ≥0∞) / Fintype.card V := add_le_add hone ih'
      _ = ((p :: L).length : ℝ≥0∞) / Fintype.card V := by
          rw [ENNReal.div_add_div_same, List.length_cons, Nat.cast_succ, add_comm]

open Classical in
/-- The local formula of `fresh_local`: the name `s[y]` differs from the term `t a i` at every
executed instance `(a, i)`. -/
noncomputable def freshFml (s : N.Sym) (y : N.Idx s) (t : (a : A.Act) → A.Ix a → STm N F Empty)
    (ν : NameVal N) (x : Entry A (SqMsg F)) : Bool :=
  decide ((t x.act x.ix).eval ν x.inp Empty.elim ≠ .name s (ν s y))

/-- The bad event of a local formula persists along a step. -/
theorem locBad_stepK_or (P : SqProto N F A) (φ : NameVal N → Entry A (SqMsg F) → Bool)
    (ν ν' : NameVal N) (h : SqHist F A) (e : SqEv F A) :
    (locBad φ (some ν', h) || locBad φ (some ν', (P.stepK ν h e).1)) =
      locBad φ (some ν', (P.stepK ν h e).1) := by
  unfold SqProto.stepK
  split_ifs <;> cases hb : locBad φ (some ν', h) <;> simp_all [locBad]

open Classical in
/-- **Local freshness (`fresh`).** If the name `s[y]` occurs neither in the protocol nor in
the terms `t a i`, then it differs from `t a i` at every executed instance `(a, i)` except
with probability at most `q / |N.Val s|`, `q` the number of activations of the environment. -/
theorem fresh_local (P : SqProto N F A) (s : N.Sym) (y : N.Idx s)
    (t : (a : A.Act) → A.Ix a → STm N F Empty)
    (hP : ∀ a i, (P.cond a i).occurs s y = false ∧ (P.out a i).occurs s y = false)
    (ht : ∀ a i, (t a i).occurs s y = false) :
    SqHolds P (freshFml s y t) fun _ Z =>
      (Z.input.rounds : ℝ≥0∞) / Fintype.card (N.Val s) := by
  have hne : ∀ s' y', (s' = s → HEq y' y → False) → ∀ (ν : NameVal N) w,
      ν.set s y w s' y' = ν s' y' := by
    intro s' y' hsy ν w
    by_cases hs : s' = s
    · subst hs
      have : y' ≠ y := fun h => hsy rfl (heq_of_eq h)
      simp [NameVal.set, this]
    · simp [NameVal.set, hs]
  have hocc : ∀ (u : STm N F Empty), u.occurs s y = false → ∀ s' y', u.occurs s' y' = true →
      s' = s → HEq y' y → False := by
    intro u hu s' y' hy hs hyy
    subst hs
    cases eq_of_heq hyy
    simp [hu] at hy
  have hstep : ∀ ν w h e, P.stepK (ν.set s y w) h e = P.stepK ν h e := by
    intro ν w h e
    refine SqProto.stepK_congr P (fun a i s' y' hy => hne s' y' ?_ ν w) h e
    rcases hy with hy | hy
    · exact hocc _ (hP a i).1 s' y' hy
    · exact hocc _ (hP a i).2 s' y' hy
  have hbad : ∀ ν w h, locBad (freshFml s y t) (some (ν.set s y w), h) =
      (h.map fun x (w : N.Val s) =>
        decide ((t x.act x.ix).eval ν x.inp Empty.elim = .name s w)).any fun p => p w := by
    intro ν w h
    have he : ∀ x : Entry A (SqMsg F), (t x.act x.ix).eval (ν.set s y w) x.inp Empty.elim =
        (t x.act x.ix).eval ν x.inp Empty.elim := fun x =>
      STm.eval_congr _ _ _ fun s' y' hy => hne s' y' (hocc _ (ht _ _) s' y' hy) ν w
    have hs : ν.set s y w s y = w := by simp [NameVal.set]
    simp [locBad, freshFml, he, hs, List.any_map, Function.comp_def]
  have hinj : ∀ (ν : NameVal N) (h : SqHist F A), ∀ p ∈ h.map (fun x (w : N.Val s) =>
      decide ((t x.act x.ix).eval ν x.inp Empty.elim = .name s w)),
      ∀ w w', p w = true → p w' = true → w = w' := by
    intro ν h p hp w w' hw hw'
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hp
    simp only [decide_eq_true_eq] at hw hw'
    rw [hw] at hw'
    injection hw'
  have hsys : ∀ ν w, P.toS.stepSys (ν.set s y w) = P.toS.stepSys ν := by
    intro ν w
    simp only [SqProtoS.stepSys]
    congr 1
    funext u e
    rcases u with ⟨h, st⟩
    rw [P.toS_stepKS, P.toS_stepKS, hstep]
  have hst : ∀ ν (u : SqHist F A × SqStore F CellSig.empty) e, (P.toS.stepSys ν).step u e =
      SPComp.pure (((P.stepK ν u.1 e).1, u.2), (P.stepK ν u.1 e).2) := fun ν u e =>
    congrArg SPComp.pure (P.toS_stepKS ν u.1 u.2 e)
  -- the bound along the run, averaged over the value of `s[y]`
  have key : ∀ {ζ' : Type} (n : ℕ) (z : ζ') (h : SqHist F A) (st : SqStore F CellSig.empty)
      (ν : NameVal N) (h₀ : Heap) (Z : Strat ζ' (SqEv F A) (SqOut F)),
      prTrue (SPComp.bind (SPComp.sample (N.Val s)) fun w =>
        SPComp.bind (loop (P.toS.stepSys ν)
          (fun u => locBad (freshFml s y t) (some (ν.set s y w), u.1)) Z n
          (z, (h, st), locBad (freshFml s y t) (some (ν.set s y w), h)))
          fun c => SPComp.pure c.2.2) h₀ ≤
        ((h.length + n : ℕ) : ℝ≥0∞) / Fintype.card (N.Val s) := by
    intro ζ' n
    induction n with
    | zero =>
      intro z h st ν h₀ Z
      simp only [loop, SPComp.pure_bind, hbad]
      have := prTrue_sample_any_le (N.Val s) _ (hinj ν h) h₀
      simpa [List.length_map] using this
    | succ n ih =>
      intro z h st ν h₀ Z
      simp only [loop, SPComp.bind_assoc, hst, SPComp.pure_bind, locBad_stepK_or]
      rw [SPComp.isPure_bind_comm_left (SPComp.sample _) _ _ (SPComp.sample_isPure _)]
      refine prTrue_bind_le_const _ _ _ _ fun a h₁ => ?_
      rw [SPComp.isPure_bind_comm_left (SPComp.sample _) _ _ (SPComp.sample_isPure _)]
      refine prTrue_bind_le_const _ _ _ _ fun z' h₂ => ?_
      refine (ih z' _ st ν h₂ Z).trans ?_
      have := P.length_stepK_le ν h a.2
      exact ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _
  intro ζ Z
  refine (P.toS.prBad_sysS_eq (fun u => locBadH (fun ν _ x => freshFml s y t ν x) (u.1, u.2.1))
    (fun o => by cases o <;> rfl) Z).trans_le ?_
  have hsum : ∑ ν : NameVal N, (Fintype.card (NameVal N) : ℝ≥0∞)⁻¹ *
      prBad (P.toS.stepSys ν) (fun u => locBad (freshFml s y t) (some ν, u.1)) Z =
      prTrue (SPComp.bind (SPComp.sample (NameVal N)) fun ν =>
        SPComp.bind (run (P.toS.stepSys ν) (fun u => locBad (freshFml s y t) (some ν, u.1))
          Z.input) fun c => SPComp.pure c.2.2) Z.heap :=
    (prTrue_bind_sample _ _).symm
  refine (le_of_eq hsum).trans ?_
  rw [sample_bind_set s y]
  refine prTrue_bind_le_const _ _ _ _ fun ν h₂ => ?_
  simp only [hsys, run]
  refine (key Z.input.rounds Z.input.init [] (fun _ => none) ν h₂ Z.input).trans ?_
  simp

/-! ## Examples -/

namespace Examples

/-- One name symbol with two indices and Boolean values. -/
abbrev boolNames : NameSig where
  Sym := Unit
  Idx _ := Fin 2
  Val _ := Bool

/-- The function signature without function or hash symbols. -/
abbrev noFun : FunSig boolNames where
  D := Unit
  Fn := Empty
  Hs := Empty
  fn f := f.elim
  hash h := h.elim

/-- One action without index. -/
abbrev oneAct : ActSig where
  Act := Unit
  Ix _ := Unit

/-- The guessing protocol: the condition compares the input with the name `n[1]`, the output
is the name `n[0]`. -/
def guessP : SqProto boolNames noFun oneAct where
  cond _ _ := .eq .input (.name () 1)
  out _ _ := .name () 0
  dep _ _ _ _ := false

/-- The guessing protocol with the condition `false`. -/
def guessQ : SqProto boolNames noFun oneAct where
  cond _ _ := .bool false
  out _ _ := .name () 0
  dep _ _ _ _ := false

/-- `fresh_local` at Boolean names: in the protocol with condition `false`, the input differs
from `n[1]` at every executed action except with probability `q / 2`. -/
theorem guess_fresh :
    SqHolds guessQ (freshFml (N := boolNames) () 1 fun _ _ => .input) fun _ Z =>
      (Z.input.rounds : ℝ≥0∞) / 2 := by
  have := fresh_local guessQ () 1 (fun _ _ => .input)
    (fun _ _ => by simp [guessQ, STm.occurs]) (fun _ _ => by simp [STm.occurs])
  simpa [boolNames] using this

/-- `rewrite` with the error of `fresh_local`: the guessing protocol is equivalent to the
protocol whose condition is `false`, with bound `q / 2`. -/
theorem guess_rewrite :
    Indist guessP.sys guessQ.sys fun _ Z => (Z.input.rounds : ℝ≥0∞) / 2 := by
  refine UCCoupling.realizes_symm (SqProto.indist_rewrite_cond (fun _ _ _ _ => rfl) rfl
    (SqHolds.mono ?_ guess_fresh))
  intro ν x hx
  simp only [freshFml, STm.eval] at hx
  simp only [condAgree, SqProto.condVal, guessP, guessQ, STm.eval, Msg.isTrue]
  grind

/-- `fa` on the guessing protocols, with the first projection as context. -/
theorem guess_fa :
    Indist (guessP.mapOut (.fst (.var ()))).sys (guessQ.mapOut (.fst (.var ()))).sys fun _ Z =>
      ((ctxEnv (A := oneAct) (.fst (.var ())) Z).input.rounds : ℝ≥0∞) / 2 :=
  SqProto.indist_fa _ rfl guess_rewrite

/-- The guessing protocol outputting the pair `⟨n[0], n[0]⟩`. -/
def guessP2 : SqProto boolNames noFun oneAct where
  cond := guessP.cond
  out _ _ := .pair (.name () 0) (.name () 0)
  dep _ _ _ _ := false

/-- The protocol with condition `false` outputting the pair `⟨n[0], n[0]⟩`. -/
def guessQ2 : SqProto boolNames noFun oneAct where
  cond := guessQ.cond
  out _ _ := .pair (.name () 0) (.name () 0)
  dep _ _ _ _ := false

/-- `deduce` on the guessing protocols: the duplicated output is deducible. -/
theorem guess_deduce :
    Indist guessP2.sys guessQ2.sys fun _ Z =>
      ((ctxEnv (A := oneAct) (.pair (.var ()) (.var ())) Z).input.rounds : ℝ≥0∞) / 2 :=
  SqProto.indist_deduce (P := guessP) (Q := guessQ) (P' := guessP2) (Q' := guessQ2)
    (.pair (.var ()) (.var ())) rfl (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => by simp [SqProto.outVal, guessP2, guessP, STm.eval]) rfl
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by simp [SqProto.outVal, guessQ2, guessQ, STm.eval]) rfl
    guess_rewrite

/-- The protocol that outputs its input. -/
def echoP : SqProto boolNames noFun oneAct where
  cond _ _ := .bool true
  out _ _ := .input
  dep _ _ _ _ := false

/-- `fresh` (global) on the echo protocol with its output replaced by `n[0]` or by `n[1]`. -/
theorem echo_fresh_global :
    Indist (echoP.withOut () fun _ => .name () 0).sys
      (echoP.withOut () fun _ => .name () (Equiv.swap (0 : Fin 2) 1 0)).sys fun _ _ => 0 :=
  fresh_global echoP () () (fun _ => 0) (Equiv.swap 0 1)
    fun _ _ => ⟨fun _ _ => rfl, fun _ _ hb => (hb (Subsingleton.elim _ _)).elim⟩

end Examples

end CatCrypt.Crypto.SquirrelLogic
