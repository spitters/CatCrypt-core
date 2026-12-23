/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.Semantics
public import CatCryptCore.Squirrel.Structural
public import CatCryptCore.Crypto.TraceEqLaws

/-!
# Structural rules for protocols with cells

Local freshness and the rewriting of a condition for the protocols with mutable cells of
`CatCrypt.Crypto.SquirrelLogic.State.Semantics`. A name reaches the store through the initial
and the update terms, so the side condition of freshness covers them. The rewriting of a
condition compares the two conditions at the store of the history (`SqProtoS.storeOf`), which
is the store of the steps `SqProtoS.stepKS` along every run.

## Main results

* `SqProtoS.stepSys_step` — a step of the system of the steps `stepKS` at a valuation.
* `SqProtoS.adv_sysS_le_sum` — the advantage between two protocols with cells is at most the
  average over the valuations of the advantage between their systems of the steps `stepKS`.
* `SqProtoS.Fresh`, `SqProtoS.stepKS_congr` — a name occurs in no term of the protocol; the
  step depends on the valuation through the names that occur.
* `fresh_localS` — a name that occurs nowhere differs from the terms `t a i` at every executed
  instance, except with probability `q / |N.Val s|`.
* `fresh_globalS` — names output by one action renamed by a permutation fixing the names read
  by the other terms give an equivalent protocol, with bound `0`.
* `SqProtoS.stepEntry`, `SqProtoS.stepKS_hist` — the entry an enabled step appends to the history.
* `SqProtoS.indist_of_holds_agree` — two protocols whose steps agree at every event of a
  formula `ψ` that holds with error `δ` are equivalent with bound `δ`.
* `SqProtoS.condAgreeS`, `SqProtoS.indist_rewrite_cond` — two protocols with the same outputs,
  updates and dependencies whose conditions agree with error `δ` are equivalent with bound `δ`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig}

namespace SqProtoS

/-! ## Steps of the system -/

/-- Unfolding lemma of `SqProtoS.stepSys`: a step is the point mass at the step `stepKS`. -/
theorem stepSys_step (P : SqProtoS N F A C) (ν : NameVal N) (t : SqHist F A × SqStore F C)
    (e : SqEv F A) : (P.stepSys ν).step t e = SPComp.pure (P.stepKS ν t e) :=
  rfl

/-- **The advantage between two protocols with cells, averaged over the valuations.** The
advantage of an environment between the systems of `P` and `Q` is at most the average over the
valuations `ν` of its advantage between the systems of the steps `stepKS` at `ν`. -/
theorem adv_sysS_le_sum {C' : CellSig} (P : SqProtoS N F A C) (Q : SqProtoS N F A C') {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    adv P.sysS Q.sysS Z ≤ ∑ ν : NameVal N, (Fintype.card (NameVal N) : ℝ≥0∞)⁻¹ *
      adv (P.stepSys ν) (Q.stepSys ν) Z := by
  have hP : view P.sysS Z.input = SPComp.bind (SPComp.sample (NameVal N))
      fun ν => view (P.stepSys ν) Z.input := by
    rw [P.view_sysS]
    exact congrArg (SPComp.bind _) (funext fun ν => P.view_keyedS_stepSys ν Z.input)
  have hQ : view Q.sysS Z.input = SPComp.bind (SPComp.sample (NameVal N))
      fun ν => view (Q.stepSys ν) Z.input := by
    rw [Q.view_sysS]
    exact congrArg (SPComp.bind _) (funext fun ν => Q.view_keyedS_stepSys ν Z.input)
  rw [adv_eq, hP, hQ, SPComp.bind_assoc, SPComp.bind_assoc, prTrue_bind_sample,
    prTrue_bind_sample]
  set wt : NameVal N → ℝ≥0∞ := fun _ => (Fintype.card (NameVal N) : ℝ≥0∞)⁻¹
  set f := fun ν => prTrue (SPComp.bind (view (P.stepSys ν) Z.input) Z.dist) Z.heap
  set g := fun ν => prTrue (SPComp.bind (view (Q.stepSys ν) Z.input) Z.dist) Z.heap
  have hf : ∀ ν, f ν ≤ absDiff (f ν) (g ν) + g ν :=
    fun ν => le_tsub_add.trans (add_le_add_left (le_max_left _ _) _)
  have hg : ∀ ν, g ν ≤ absDiff (f ν) (g ν) + f ν :=
    fun ν => le_tsub_add.trans (add_le_add_left (le_max_right _ _) _)
  change absDiff (∑ ν, wt ν * f ν) (∑ ν, wt ν * g ν) ≤ ∑ ν, wt ν * absDiff (f ν) (g ν)
  refine max_le ?_ ?_ <;>
  · rw [tsub_le_iff_right, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun ν _ => by
      rw [← mul_add]
      first
        | exact mul_le_mul_of_nonneg_left (hf ν) zero_le
        | exact mul_le_mul_of_nonneg_left (hg ν) zero_le

/-- A step adds at most one entry to the history. -/
theorem length_stepKS_le (P : SqProtoS N F A C) (ν : NameVal N) (t : SqHist F A × SqStore F C)
    (e : SqEv F A) : (P.stepKS ν t e).1.1.length ≤ t.1.length + 1 := by
  unfold stepKS
  split_ifs <;> simp

/-- The name `s[y]` occurs in no initial, condition, output or update term of `P`. -/
def Fresh (P : SqProtoS N F A C) (s : N.Sym) (y : N.Idx s) : Prop :=
  (∀ r, (P.init r).occurs s y = false) ∧
    ∀ a i, (P.cond a i).occurs s y = false ∧ (P.out a i).occurs s y = false ∧
      ∀ r u, P.upd a i r = some u → u.occurs s y = false

/-- A step depends on the valuation only through the names occurring in the protocol. -/
theorem stepKS_congr (P : SqProtoS N F A C) {ν ν' : NameVal N}
    (hi : ∀ r s y, (P.init r).occurs s y = true → ν s y = ν' s y)
    (hν : ∀ a i s y, ((P.cond a i).occurs s y = true ∨ (P.out a i).occurs s y = true ∨
      ∃ r u, P.upd a i r = some u ∧ u.occurs s y = true) → ν s y = ν' s y)
    (t : SqHist F A × SqStore F C) (e : SqEv F A) : P.stepKS ν t e = P.stepKS ν' t e := by
  have hcell : P.cellVal ν t.2 = P.cellVal ν' t.2 := by
    funext r
    unfold cellVal
    rw [STm.eval_congr _ _ _ fun s y hy => hi r s y hy]
  have hc : P.condVal ν t.2 e.act e.ix e.inp = P.condVal ν' t.2 e.act e.ix e.inp := by
    unfold condVal
    rw [hcell, STm.eval_congr _ _ _ fun s y hy => hν _ _ s y (Or.inl hy)]
  have ho : P.outVal ν t.2 e.act e.ix e.inp = P.outVal ν' t.2 e.act e.ix e.inp := by
    unfold outVal
    rw [hcell, STm.eval_congr _ _ _ fun s y hy => hν _ _ s y (Or.inr (Or.inl hy))]
  have hu : P.updStore ν t.2 e.act e.ix e.inp = P.updStore ν' t.2 e.act e.ix e.inp := by
    funext r
    unfold updStore
    cases hr : P.upd e.act e.ix r with
    | none => rfl
    | some u =>
      simp only
      rw [hcell, STm.eval_congr _ _ _ fun s y hy =>
        hν _ _ s y (Or.inr (Or.inr ⟨r, u, hr, hy⟩))]
  simp only [stepKS, hc, ho, hu]

/-- The bad event of a local formula persists along a step. -/
theorem locBad_stepKS_or (P : SqProtoS N F A C) (φ : NameVal N → Entry A (SqMsg F) → Bool)
    (ν ν' : NameVal N) (t : SqHist F A × SqStore F C) (e : SqEv F A) :
    (locBad φ (some ν', t.1) || locBad φ (some ν', (P.stepKS ν t e).1.1)) =
      locBad φ (some ν', (P.stepKS ν t e).1.1) := by
  unfold stepKS
  split_ifs <;> cases hb : locBad φ (some ν', t.1) <;> simp_all [locBad]

end SqProtoS

/-! ## Local freshness -/

open Classical in
/-- **Local freshness for protocols with cells.** If the name `s[y]` occurs neither in the
protocol (`SqProtoS.Fresh`) nor in the terms `t a i`, then it differs from `t a i` at every
executed instance `(a, i)` except with probability at most `q / |N.Val s|`, `q` the number of
activations of the environment. -/
theorem fresh_localS (P : SqProtoS N F A C) (s : N.Sym) (y : N.Idx s)
    (t : (a : A.Act) → A.Ix a → STm N F Empty) (hP : P.Fresh s y)
    (ht : ∀ a i, (t a i).occurs s y = false) :
    SqHoldsHS P (fun ν _ x => freshFml s y t ν x) fun _ Z =>
      (Z.input.rounds : ℝ≥0∞) / Fintype.card (N.Val s) := by
  have hne : ∀ s' y', (s' = s → HEq y' y → False) → ∀ (ν : NameVal N) w,
      ν.set s y w s' y' = ν s' y' := by
    intro s' y' hsy ν w
    by_cases hs : s' = s
    · subst hs
      have : y' ≠ y := fun h => hsy rfl (heq_of_eq h)
      simp [NameVal.set, this]
    · simp [NameVal.set, hs]
  have hocc : ∀ {V : Type} (u : STm N F V), u.occurs s y = false → ∀ s' y',
      u.occurs s' y' = true → s' = s → HEq y' y → False := by
    intro V u hu s' y' hy hs hyy
    subst hs
    cases eq_of_heq hyy
    simp [hu] at hy
  have hstep : ∀ ν w t e, P.stepKS (ν.set s y w) t e = P.stepKS ν t e := by
    intro ν w t e
    refine SqProtoS.stepKS_congr P (fun r s' y' hy => hne s' y' ?_ ν w)
      (fun a i s' y' hy => hne s' y' ?_ ν w) t e
    · exact hocc _ (hP.1 r) s' y' hy
    · rcases hy with hy | hy | ⟨r, u, hr, hy⟩
      · exact hocc _ (hP.2 a i).1 s' y' hy
      · exact hocc _ (hP.2 a i).2.1 s' y' hy
      · exact hocc _ ((hP.2 a i).2.2 r u hr) s' y' hy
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
  have hsys : ∀ ν w, P.stepSys (ν.set s y w) = P.stepSys ν := by
    intro ν w
    simp only [SqProtoS.stepSys, hstep]
  -- the bound along the run, averaged over the value of `s[y]`
  have key : ∀ {ζ' : Type} (n : ℕ) (z : ζ') (tw : SqHist F A × SqStore F C) (ν : NameVal N)
      (h₀ : Heap) (Z : Strat ζ' (SqEv F A) (SqOut F)),
      prTrue (SPComp.bind (SPComp.sample (N.Val s)) fun w =>
        SPComp.bind (loop (P.stepSys ν)
          (fun u => locBad (freshFml s y t) (some (ν.set s y w), u.1)) Z n
          (z, tw, locBad (freshFml s y t) (some (ν.set s y w), tw.1)))
          fun c => SPComp.pure c.2.2) h₀ ≤
        ((tw.1.length + n : ℕ) : ℝ≥0∞) / Fintype.card (N.Val s) := by
    intro ζ' n
    induction n with
    | zero =>
      intro z tw ν h₀ Z
      simp only [loop, SPComp.pure_bind, hbad]
      have := prTrue_sample_any_le (N.Val s) _ (hinj ν tw.1) h₀
      simpa [List.length_map] using this
    | succ n ih =>
      intro z tw ν h₀ Z
      simp only [loop, SPComp.bind_assoc, P.stepSys_step, SPComp.pure_bind,
        SqProtoS.locBad_stepKS_or]
      rw [SPComp.isPure_bind_comm_left (SPComp.sample _) _ _ (SPComp.sample_isPure _)]
      refine prTrue_bind_le_const _ _ _ _ fun a h₁ => ?_
      rw [SPComp.isPure_bind_comm_left (SPComp.sample _) _ _ (SPComp.sample_isPure _)]
      refine prTrue_bind_le_const _ _ _ _ fun z' h₂ => ?_
      refine (ih z' _ ν h₂ Z).trans ?_
      have := P.length_stepKS_le ν tw a.2
      exact ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _
  intro ζ Z
  refine (P.prBad_sysS_eq (fun u => locBadH (fun ν _ x => freshFml s y t ν x) (u.1, u.2.1))
    (fun o => by cases o <;> rfl) Z).trans_le ?_
  have hsum : ∑ ν : NameVal N, (Fintype.card (NameVal N) : ℝ≥0∞)⁻¹ *
      prBad (P.stepSys ν) (fun u => locBad (freshFml s y t) (some ν, u.1)) Z =
      prTrue (SPComp.bind (SPComp.sample (NameVal N)) fun ν =>
        SPComp.bind (run (P.stepSys ν) (fun u => locBad (freshFml s y t) (some ν, u.1))
          Z.input) fun c => SPComp.pure c.2.2) Z.heap :=
    (prTrue_bind_sample _ _).symm
  refine (le_of_eq hsum).trans ?_
  rw [sample_bind_set s y]
  refine prTrue_bind_le_const _ _ _ _ fun ν h₂ => ?_
  simp only [hsys, run]
  refine (key Z.input.rounds Z.input.init ([], fun _ => none) ν h₂ Z.input).trans ?_
  simp

/-! ## Global freshness -/

open Classical in
/-- The protocol with cells with the outputs of the action `a` replaced by `t`. -/
noncomputable def SqProtoS.withOut (P : SqProtoS N F A C) (a : A.Act)
    (t : A.Ix a → STm N F (CRef C)) : SqProtoS N F A C :=
  { P with out := Function.update P.out a t }

open Classical in
/-- **Global freshness for protocols with cells (`fresh`).** Renaming the names of symbol `s`
output by the action `a` by a permutation `π` that fixes every index occurring in the initial
terms, the conditions, the update terms and the outputs of the other actions gives an equivalent
protocol, with bound `0`. -/
theorem fresh_globalS (P : SqProtoS N F A C) (a : A.Act) (s : N.Sym) (g : A.Ix a → N.Idx s)
    (π : Equiv.Perm (N.Idx s))
    (hπ : ∀ y, π y ≠ y → (∀ r, (P.init r).occurs s y = false) ∧
      (∀ b j, (P.cond b j).occurs s y = false) ∧
      (∀ b j, b ≠ a → (P.out b j).occurs s y = false) ∧
      (∀ b j r u, P.upd b j r = some u → u.occurs s y = false)) :
    Indist (P.withOut a fun i => .name s (g i)).sysS
      (P.withOut a fun i => .name s (π (g i))).sysS fun _ _ => 0 := by
  set P₁ := P.withOut a fun i => .name s (g i)
  set P₂ := P.withOut a fun i => .name s (π (g i))
  have hfix : ∀ {V : Type} (t : STm N F V) (ν : NameVal N),
      (∀ y, π y ≠ y → t.occurs s y = false) → ∀ inp (ρ : V → SqMsg F),
        t.eval (permVal s π ν) inp ρ = t.eval ν inp ρ := by
    intro V t ν ht inp ρ
    refine STm.eval_congr _ _ _ fun s' y hy => ?_
    by_cases hs : s' = s
    · subst hs
      have : π y = y := by
        by_contra hne
        simp [ht y hne] at hy
      simp [permVal, this]
    · simp [permVal, hs]
  have hcell : ∀ ν w, P₁.cellVal (permVal s π ν) w = P₂.cellVal ν w := by
    intro ν w
    funext r
    simp only [SqProtoS.cellVal, P₁, P₂, SqProtoS.withOut]
    rw [hfix _ ν fun y hy => (hπ y hy).1 r]
  have hstep : ∀ ν, P₁.stepKS (permVal s π ν) = P₂.stepKS ν := by
    intro ν
    funext t e
    have hc : ∀ b j inp, P₁.condVal (permVal s π ν) t.2 b j inp = P₂.condVal ν t.2 b j inp := by
      intro b j inp
      simp only [SqProtoS.condVal, hcell]
      simp only [P₁, P₂, SqProtoS.withOut]
      rw [hfix _ ν fun y hy => (hπ y hy).2.1 b j]
    have ho : ∀ b j inp, P₁.outVal (permVal s π ν) t.2 b j inp = P₂.outVal ν t.2 b j inp := by
      intro b j inp
      simp only [SqProtoS.outVal, hcell]
      simp only [P₁, P₂, SqProtoS.withOut]
      by_cases hb : b = a
      · subst hb
        simp [STm.eval, permVal]
      · simp only [Function.update_of_ne hb]
        rw [hfix _ ν fun y hy => (hπ y hy).2.2.1 b j hb]
    have hu : ∀ b j inp, P₁.updStore (permVal s π ν) t.2 b j inp = P₂.updStore ν t.2 b j inp := by
      intro b j inp
      funext r
      simp only [SqProtoS.updStore, hcell]
      change (match P.upd b j r with
        | some t' => some (t'.eval (permVal s π ν) inp (P₂.cellVal ν t.2))
        | none => t.2 r) = (match P.upd b j r with
        | some t' => some (t'.eval ν inp (P₂.cellVal ν t.2))
        | none => t.2 r)
      cases hr : P.upd b j r with
      | none => rfl
      | some t' =>
        simp only
        rw [hfix t' ν fun y hy => (hπ y hy).2.2.2 b j r t' hr]
    have hd : P₁.dep = P₂.dep := rfl
    simp only [SqProtoS.stepKS, SqProtoS.Enabled, hc, ho, hu, hd]
    split_ifs <;> grind
  have hview : ∀ ζ (Z : Strat ζ (SqEv F A) (SqOut F)), view P₁.sysS Z = view P₂.sysS Z := by
    intro ζ Z
    rw [SqProtoS.view_sysS, SqProtoS.view_sysS,
      ← SPComp.sample_bind_equiv (permVal s π) (fun ν => view (P₁.keyedS.withKey ν) Z)]
    congr 1
    funext ν
    rw [P₁.view_keyedS_stepSys, P₂.view_keyedS_stepSys]
    simp only [SqProtoS.stepSys, hstep]
  intro ζ
  have : (view P₁.sysS : Strat ζ (SqEv F A) (SqOut F) → SPComp ζ) = view P₂.sysS :=
    funext (hview ζ)
  rw [this]
  exact DistC.refl _

/-! ## Rewriting a condition -/

namespace SqProtoS

/-- The local formula stating that the conditions of `P` and `Q` have the same truth value at
an executed instance, at the store of the history before it. -/
noncomputable def condAgreeS (P Q : SqProtoS N F A C) (ν : NameVal N) (pre : SqHist F A)
    (x : Entry A (SqMsg F)) : Bool :=
  P.condVal ν (P.storeOf ν pre) x.act x.ix x.inp == Q.condVal ν (P.storeOf ν pre) x.act x.ix x.inp

/-- The entry a step of an enabled instance appends to the history. -/
noncomputable def stepEntry (P : SqProtoS N F A C) (ν : NameVal N)
    (tw : SqHist F A × SqStore F C) (e : SqEv F A) : Entry A (SqMsg F) :=
  by
    classical
    exact ⟨e.act, e.ix, e.inp, histExec tw.1 && P.condVal ν tw.2 e.act e.ix e.inp,
      if histExec tw.1 && P.condVal ν tw.2 e.act e.ix e.inp then P.outVal ν tw.2 e.act e.ix e.inp
      else .empty⟩

/-- An enabled step appends the entry `stepEntry`. -/
theorem stepKS_hist (P : SqProtoS N F A C) (ν : NameVal N) (tw : SqHist F A × SqStore F C)
    (e : SqEv F A) (hE : P.Enabled tw.1 e.act e.ix) :
    (P.stepKS ν tw e).1.1 = P.stepEntry ν tw e :: tw.1 := by
  simp [stepKS, stepEntry, hE]

end SqProtoS

open Classical in
/-- **Agreement up to a formula.** If the steps of `P` and `Q` agree at every event whose formula
`ψ` holds, at the store of the history, and `ψ` holds in `P` with error `δ`, then `P` and `Q`
are equivalent with bound `δ`. -/
theorem SqProtoS.indist_of_holds_agree {P Q : SqProtoS N F A C} {δ : SqBound F A}
    (ψ : NameVal N → SqHist F A → SqEv F A → Bool) (hd : P.dep = Q.dep)
    (hag : ∀ ν h e, ψ ν h e = true →
      P.condVal ν (P.storeOf ν h) e.act e.ix e.inp = Q.condVal ν (P.storeOf ν h) e.act e.ix e.inp ∧
      P.outVal ν (P.storeOf ν h) e.act e.ix e.inp = Q.outVal ν (P.storeOf ν h) e.act e.ix e.inp ∧
      P.updStore ν (P.storeOf ν h) e.act e.ix e.inp = Q.updStore ν (P.storeOf ν h) e.act e.ix e.inp)
    (h : SqHoldsHS P (fun ν pre x => ψ ν pre ⟨x.act, x.ix, x.inp⟩) δ) :
    Indist P.sysS Q.sysS δ := by
  set φ : NameVal N → SqHist F A → Entry A (SqMsg F) → Bool :=
    fun ν pre x => ψ ν pre ⟨x.act, x.ix, x.inp⟩ with hφ
  set bad : NameVal N → SqHist F A × SqStore F C → Bool := fun ν t => locBadH φ (some ν, t.1)
    with hbad
  set bad' : NameVal N → SqHist F A × SqStore F C → Bool :=
    fun ν t => !decide (t.2 = P.storeOf ν t.1) || bad ν t with hbad'
  have hgood : ∀ ν h e,
      goodK (bad' ν) (P.stepKS ν (h, P.storeOf ν h) e) =
        goodK (bad' ν) (Q.stepKS ν (h, P.storeOf ν h) e) := by
    intro ν h e
    have hen : P.Enabled h e.act e.ix ↔ Q.Enabled h e.act e.ix := by
      simp [SqProtoS.Enabled, hd]
    by_cases he : P.Enabled h e.act e.ix
    · have he' := hen.mp he
      by_cases hψ : ψ ν h e = true
      · obtain ⟨hc, ho, hw⟩ := hag ν h e hψ
        simp only [SqProtoS.stepKS, he, he', ite_true, hc, ho, hw]
      · have hbP : bad ν (P.stepKS ν (h, P.storeOf ν h) e).1 = true := by
          change locBadH φ (some ν, (P.stepKS ν (h, P.storeOf ν h) e).1.1) = true
          rw [P.stepKS_hist ν (h, P.storeOf ν h) e he]
          exact List.any_eq_true.mpr ⟨_, List.mem_cons_self, by
            simp only [histBefore_cons_self, Bool.not_eq_eq_eq_not, Bool.not_true]
            exact Bool.eq_false_iff.mpr hψ⟩
        have hbQ : bad ν (Q.stepKS ν (h, P.storeOf ν h) e).1 = true := by
          change locBadH φ (some ν, (Q.stepKS ν (h, P.storeOf ν h) e).1.1) = true
          rw [Q.stepKS_hist ν (h, P.storeOf ν h) e he']
          exact List.any_eq_true.mpr ⟨_, List.mem_cons_self, by
            simp only [histBefore_cons_self, Bool.not_eq_eq_eq_not, Bool.not_true]
            exact Bool.eq_false_iff.mpr hψ⟩
        simp [goodK, bad', hbP, hbQ]
    · have he' : ¬ Q.Enabled h e.act e.ix := fun h' => he (hen.mpr h')
      simp only [SqProtoS.stepKS, he, he', ite_false]
  intro ζ Z
  have hadv : ∀ ν, adv (P.stepSys ν) (Q.stepSys ν) Z ≤ prBad (P.stepSys ν) (bad' ν) Z := by
    intro ν
    refine adv_le_prBad (P.stepSys ν) (Q.stepSys ν) (bad' ν) rfl
      (fun _ _ => SPComp.pure_noFail _) (fun _ _ => SPComp.pure_noFail _) (fun t e hb => ?_) Z
    rcases t with ⟨hh, w⟩
    have hb' : w = P.storeOf ν hh ∧ bad ν (hh, w) = false := by simpa [bad'] using hb
    obtain ⟨rfl, -⟩ := hb'
    rw [P.stepSys_step, Q.stepSys_step, SPComp.pure_bind, SPComp.pure_bind]
    exact hgood ν hh e
  have hflag : ∀ ν, prBad (P.stepSys ν) (bad' ν) Z = prBad (P.stepSys ν) (bad ν) Z := by
    intro ν
    refine prBad_eq_of_stepMap_on (P.stepSys ν) (P.stepSys ν)
      (fun t => t.2 = P.storeOf ν t.1) id (bad' ν) (bad ν) rfl rfl
      (fun t ht => by simp [bad', ht]) (fun t e ht => ⟨Unit, SPComp.pure (),
        fun _ => P.stepKS ν t e, by rw [SPComp.pure_bind]; rfl, fun _ => ?_⟩)
      (fun t e _ => by simp [SPComp.map_pure, P.stepSys_step]) Z
    rcases t with ⟨hh, w⟩
    change w = P.storeOf ν hh at ht
    subst ht
    exact P.stepKS_storeOf ν hh e
  refine (P.adv_sysS_le_sum Q Z).trans ((Finset.sum_le_sum fun ν _ =>
    mul_le_mul_of_nonneg_left ((hadv ν).trans (hflag ν).le) zero_le).trans ?_)
  refine Eq.trans_le ?_ (h ζ Z)
  exact (P.prBad_sysS_eq (fun s => locBadH φ (s.1, s.2.1)) (fun o => by cases o <;> rfl) Z).symm

open Classical in
/-- **Rewriting a condition for protocols with cells.** If `P` and `Q` have the same outputs,
updates and dependencies, and the local formula that their conditions agree at the store of the
history holds in `P` with error `δ`, then `P` and `Q` are equivalent with bound `δ`. -/
theorem SqProtoS.indist_rewrite_cond {P Q : SqProtoS N F A C} {δ : SqBound F A}
    (ho : ∀ ν w a i inp, P.outVal ν w a i inp = Q.outVal ν w a i inp)
    (hw : ∀ ν w a i inp, P.updStore ν w a i inp = Q.updStore ν w a i inp)
    (hd : P.dep = Q.dep) (h : SqHoldsHS P (P.condAgreeS Q) δ) : Indist P.sysS Q.sysS δ :=
  SqProtoS.indist_of_holds_agree
    (fun ν pre e => P.condVal ν (P.storeOf ν pre) e.act e.ix e.inp ==
      Q.condVal ν (P.storeOf ν pre) e.act e.ix e.inp)
    hd (fun ν hh e hψ => ⟨by simpa using hψ, ho _ _ _ _ _, hw _ _ _ _ _⟩) h

end CatCrypt.Crypto.SquirrelLogic
