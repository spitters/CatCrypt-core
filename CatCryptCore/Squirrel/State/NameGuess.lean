/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.RFBirthday
public import CatCryptCore.Squirrel.UC.BridgeS

/-!
# Name guessing at a table point

The name-guessing rule for a lazily sampled table in a cell. A name `s[y]` that occurs only as the
key of the table access of one instance `(a₀, i₀)` (`SqProtoS.PointFresh`), and elsewhere only
after that instance, has a value independent of the table before the instance. The key
therefore misses the table at the instance except with probability `q / |N.Val s|`
(`SqProtoS.noHit_ruleS`), and the instance may be replaced by one that takes a fresh answer without
consulting the table (`nameGuess_ruleS`).

## Main results

* `SqProtoS.noHit`, `SqProtoS.PointFresh`, `SqProtoS.noHit_ruleS` — the formula that the key
  misses the table at the point, the side condition on the name and the rule.
* `SqProtoS.FreshAnswerAt`, `SqProtoS.freshAnswer`, `SqProtoS.freshAnswerAt_of_upsert` — a protocol
  with a fresh answer at the point, its form for an upsert instance.
* `nameGuess_ruleS` — the name-guessing rule, bound `q / |N.Val s|`.
* `Examples.lazyTable_nameGuess`, `Examples.lazyTable_realizesSim` — the rule on a protocol with one
  table cell, and the bridge fed with it.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig}

namespace SqProtoS

variable {s : N.Sym} {y : N.Idx s}

open Classical in
/-- The formula "no table hit at the point": at the event `e` of the instance `(a₀, i₀)` the cell
`tbl` holds a table of which no entry has the key `kt`; at any other event, true. -/
noncomputable def noHit (P : SqProtoS N F A C) (tbl : CRef C) (a₀ : A.Act) (i₀ : A.Ix a₀)
    (kt : STm N F (CRef C)) (ν : NameVal N) (pre : SqHist F A) (e : SqEv F A) : Bool :=
  !decide ((⟨e.act, e.ix⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩) ||
    decide (∃ l, P.cellVal ν (P.storeOf ν pre) tbl = tblMsg l ∧
      ∀ u ∈ l, u.1 ≠ kt.eval ν e.inp (P.cellVal ν (P.storeOf ν pre)))

/-- The name `s[y]` occurs only at the table point `kt` of the instance `(a₀, i₀)`: it occurs in
no initial term and, at any other instance, only after `(a₀, i₀)`; the key determines the name;
the cell `tbl` starts empty and every update keeps it or prepends an entry. -/
structure PointFresh (P : SqProtoS N F A C) (tbl : CRef C) (a₀ : A.Act) (i₀ : A.Ix a₀)
    (kt : STm N F (CRef C)) (s : N.Sym) (y : N.Idx s) : Prop where
  /-- The name occurs in no initial term. -/
  init_fresh : ∀ r, (P.init r).occurs s y = false
  /-- At another instance the name occurs only after the point. -/
  occ : ∀ b j, (⟨b, j⟩ : (a : A.Act) × A.Ix a) ≠ ⟨a₀, i₀⟩ →
    ((P.cond b j).occurs s y = true ∨ (P.out b j).occurs s y = true ∨
      ∃ r u, P.upd b j r = some u ∧ u.occurs s y = true) → P.dep b j a₀ i₀ = true
  /-- The key of the point determines the value of the name. -/
  key_inj : ∀ (ν : NameVal N) inp ρ w w',
    kt.eval (ν.set s y w) inp ρ = kt.eval (ν.set s y w') inp ρ → w = w'
  /-- The table starts empty. -/
  init_tbl : ∀ ν, (P.init tbl).eval ν .empty Empty.elim = tblMsg []
  /-- An update of the table cell keeps the table or prepends an entry. -/
  upd_tbl : ∀ a i u, P.upd a i tbl = some u → ∀ ν inp ρ l, ρ tbl = tblMsg l →
    u.eval ν inp ρ = tblMsg l ∨ ∃ k v, u.eval ν inp ρ = tblMsg ((k, v) :: l)

/-- `Q` is `P` with the instance `(a₀, i₀)` taking a fresh answer: the two protocols agree at every
other instance and, at `(a₀, i₀)`, whenever the key `kt` is absent from the table. -/
structure FreshAnswerAt (P Q : SqProtoS N F A C) (tbl : CRef C) (a₀ : A.Act) (i₀ : A.Ix a₀)
    (kt : STm N F (CRef C)) : Prop where
  /-- The same dependencies. -/
  dep : P.dep = Q.dep
  /-- The same initial terms. -/
  init : P.init = Q.init
  /-- The same terms at every other instance. -/
  other : ∀ b j, (⟨b, j⟩ : (a : A.Act) × A.Ix a) ≠ ⟨a₀, i₀⟩ →
    P.cond b j = Q.cond b j ∧ P.out b j = Q.out b j ∧ P.upd b j = Q.upd b j
  /-- At the point, the same values when the key is absent from the table. -/
  at_point : ∀ (ν : NameVal N) w inp (l : List (SqMsg F × SqMsg F)),
    P.cellVal ν w tbl = tblMsg l → (∀ u ∈ l, u.1 ≠ kt.eval ν inp (P.cellVal ν w)) →
      P.condVal ν w a₀ i₀ inp = Q.condVal ν w a₀ i₀ inp ∧
        P.outVal ν w a₀ i₀ inp = Q.outVal ν w a₀ i₀ inp ∧
          P.updStore ν w a₀ i₀ inp = Q.updStore ν w a₀ i₀ inp

/-- The table of the cell `tbl` has at most one entry per entry of the history. -/
def TblBound (P : SqProtoS N F A C) (tbl : CRef C) (tw : SqHist F A × SqStore F C) : Prop :=
  ∃ l : List (SqMsg F × SqMsg F), (∀ ν', P.cellVal ν' tw.2 tbl = tblMsg l) ∧ l.length ≤ tw.1.length

/-- A step keeps the bound of the table. -/
theorem PointFresh.tblBound_step {P : SqProtoS N F A C} {tbl : CRef C} {a₀ : A.Act} {i₀ : A.Ix a₀}
    {kt : STm N F (CRef C)} (hP : P.PointFresh tbl a₀ i₀ kt s y) (ν : NameVal N)
    (tw : SqHist F A × SqStore F C) (e : SqEv F A) (h : P.TblBound tbl tw) :
    P.TblBound tbl (P.stepKS ν tw e).1 := by
  obtain ⟨l, hl, hle⟩ := h
  by_cases hE : P.Enabled tw.1 e.act e.ix
  · have hx : histExec tw.1 && P.condVal ν tw.2 e.act e.ix e.inp ∨
        ¬ (histExec tw.1 && P.condVal ν tw.2 e.act e.ix e.inp) := by simp
    rcases hx with hx | hx
    · have hst : (P.stepKS ν tw e).1 =
          (P.stepEntry ν tw e :: tw.1, P.updStore ν tw.2 e.act e.ix e.inp) := by
        simp [stepKS, stepEntry, hE, hx]
      rw [hst]
      cases hu : P.upd e.act e.ix tbl with
      | none =>
        refine ⟨l, fun ν' => ?_, by simp; omega⟩
        have := hl ν'
        simp only [cellVal] at this ⊢
        simpa [updStore, hu] using this
      | some u =>
        rcases hP.upd_tbl e.act e.ix u hu ν e.inp (P.cellVal ν tw.2) l (hl ν) with he | ⟨k, v, he⟩
        · exact ⟨l, fun ν' => by simp [cellVal, updStore, hu, he], by simp; omega⟩
        · exact ⟨(k, v) :: l, fun ν' => by simp [cellVal, updStore, hu, he], by simpa using hle⟩
    · have hst : (P.stepKS ν tw e).1 = (P.stepEntry ν tw e :: tw.1, tw.2) := by
        simp [stepKS, stepEntry, hE, hx]
      rw [hst]
      exact ⟨l, hl, by simp; omega⟩
  · have hst : (P.stepKS ν tw e).1 = tw := by simp [stepKS, hE]
    rw [hst]
    exact ⟨l, hl, hle⟩

/-- A history without the point has no table hit. -/
theorem locBadH_noHit_of_unfired {P : SqProtoS N F A C} {tbl : CRef C} {a₀ : A.Act} {i₀ : A.Ix a₀}
    {kt : STm N F (CRef C)} {ν : NameVal N} {h : SqHist F A}
    (hu : (⟨a₀, i₀⟩ : (a : A.Act) × A.Ix a) ∉ h.map Entry.key) :
    locBadH (fun ν pre x => P.noHit tbl a₀ i₀ kt ν pre ⟨x.act, x.ix, x.inp⟩)
      (some ν, h) = false := by
  refine List.any_eq_false.mpr fun x hx => ?_
  have hne : (⟨x.act, x.ix⟩ : (a : A.Act) × A.Ix a) ≠ ⟨a₀, i₀⟩ := fun heq =>
    hu (List.mem_map.mpr ⟨x, hx, heq⟩)
  simp [noHit, hne]

/-- Local name for the bad event of the point formula at the valuation `ν`. -/
private noncomputable abbrev hitBad (P : SqProtoS N F A C) (tbl : CRef C) (a₀ : A.Act)
    (i₀ : A.Ix a₀) (kt : STm N F (CRef C)) (ν : NameVal N) :
    SqHist F A × SqStore F C → Bool :=
  fun t => locBadH (fun ν pre x => P.noHit tbl a₀ i₀ kt ν pre ⟨x.act, x.ix, x.inp⟩) (some ν, t.1)

/-- After the point has fired, the flag stays false. -/
private theorem guess_after (P : SqProtoS N F A C) (tbl : CRef C) (a₀ : A.Act) (i₀ : A.Ix a₀)
    (kt : STm N F (CRef C)) {ζ' : Type} (Z : Strat ζ' (SqEv F A) (SqOut F)) (n : ℕ) :
    ∀ (z : ζ') (tw : SqHist F A × SqStore F C) (ν : NameVal N) (h₀ : Heap),
      (⟨a₀, i₀⟩ : (a : A.Act) × A.Ix a) ∈ tw.1.map Entry.key →
      locBadH (fun ν pre x => P.noHit tbl a₀ i₀ kt ν pre ⟨x.act, x.ix, x.inp⟩)
        (some ν, tw.1) = false →
      prTrue (SPComp.bind (loop (P.stepSys ν) (hitBad P tbl a₀ i₀ kt ν) Z n (z, tw, false))
        fun c => SPComp.pure c.2.2) h₀ ≤ 0 := by
  induction n with
  | zero =>
    intro z tw ν h₀ _ _
    simp [loop, prTrue_pure]
  | succ n ih =>
    intro z tw ν h₀ hmem hb
    simp only [loop, SPComp.bind_assoc, P.stepSys_step, SPComp.pure_bind]
    refine prTrue_bind_le_const _ _ _ _ fun a h₁ => ?_
    refine prTrue_bind_le_const _ _ _ _ fun z' h₂ => ?_
    by_cases hE : P.Enabled tw.1 a.2.act a.2.ix
    · have hst := P.stepKS_hist ν tw a.2 hE
      have hne : (⟨a.2.act, a.2.ix⟩ : (a : A.Act) × A.Ix a) ≠ ⟨a₀, i₀⟩ := fun heq =>
        hE.1 (by rw [heq]; exact hmem)
      have hent : P.noHit tbl a₀ i₀ kt ν tw.1 ⟨(P.stepEntry ν tw a.2).act,
          (P.stepEntry ν tw a.2).ix, (P.stepEntry ν tw a.2).inp⟩ = true := by
        simp [noHit, stepEntry, hne]
      have hfl : locBadH (fun ν pre x => P.noHit tbl a₀ i₀ kt ν pre ⟨x.act, x.ix, x.inp⟩)
          (some ν, (P.stepKS ν tw a.2).1.1) = false := by
        rw [hst]; exact locBadH_cons_false hent hb
      simp only [hitBad, hfl, Bool.false_or]
      refine ih z' _ ν h₂ ?_ hfl
      rw [hst]
      obtain ⟨x, hx, hxk⟩ := List.mem_map.mp hmem
      exact List.mem_map.mpr ⟨x, List.mem_cons_of_mem _ hx, hxk⟩
    · have hst : P.stepKS ν tw a.2 = (tw, (false, .empty)) := by simp [stepKS, hE]
      simp only [hst, hitBad, hb, Bool.false_or]
      exact ih z' tw ν h₂ hmem hb

/-- Setting the name `s[y]` does not change the value of a name occurring in a term in which
`s[y]` does not occur. -/
theorem set_apply_of_not_occ {V : Type} (u : STm N F V) (ν : NameVal N) (w : N.Val s)
    (hu : u.occurs s y = false) (s' : N.Sym) (y' : N.Idx s') (hy : u.occurs s' y' = true) :
    ν.set s y w s' y' = ν s' y' := by
  by_cases hs : s' = s
  · subst hs
    have : y' ≠ y := by rintro rfl; simp [hu] at hy
    simp [NameVal.set, this]
  · simp [NameVal.set, hs]

/-- The invariant of the deferred-sampling induction for a name read at the table point. -/
structure NGInv (P : SqProtoS N F A C) (tbl : CRef C) (a₀ : A.Act) (i₀ : A.Ix a₀)
    (s : N.Sym) (y : N.Idx s) (ν : NameVal N) (tw : SqHist F A × SqStore F C) : Prop where
  /-- The point has not fired. -/
  unfired : (⟨a₀, i₀⟩ : (a : A.Act) × A.Ix a) ∉ tw.1.map Entry.key
  /-- The store is the store of the history at every value of the name. -/
  store : ∀ w, tw.2 = P.storeOf (ν.set s y w) tw.1
  /-- The table has at most one entry per entry of the history. -/
  tblb : P.TblBound tbl tw

/-- One activation before the point has fired. -/
private theorem guess_body (P : SqProtoS N F A C) (tbl : CRef C) (a₀ : A.Act) (i₀ : A.Ix a₀)
    (kt : STm N F (CRef C)) (hP : P.PointFresh tbl a₀ i₀ kt s y) {ζ' : Type}
    (Z : Strat ζ' (SqEv F A) (SqOut F)) (n : ℕ)
    (IH : ∀ (z : ζ') (tw : SqHist F A × SqStore F C) (ν : NameVal N) (h₀ : Heap),
      P.NGInv tbl a₀ i₀ s y ν tw →
      prTrue (SPComp.bind (SPComp.sample (N.Val s)) fun w =>
        SPComp.bind (loop (P.stepSys (ν.set s y w)) (hitBad P tbl a₀ i₀ kt (ν.set s y w)) Z n
          (z, tw, false))
          fun c => SPComp.pure c.2.2) h₀ ≤
        ((tw.1.length + n : ℕ) : ℝ≥0∞) / Fintype.card (N.Val s))
    (a : ζ' × SqEv F A) (tw : SqHist F A × SqStore F C) (ν : NameVal N) (h₀ : Heap)
    (hinv : P.NGInv tbl a₀ i₀ s y ν tw) :
    prTrue (SPComp.bind (SPComp.sample (N.Val s)) fun w =>
      SPComp.bind (Z.obs a.1 (P.stepKS (ν.set s y w) tw a.2).2) fun z =>
        SPComp.bind (loop (P.stepSys (ν.set s y w)) (hitBad P tbl a₀ i₀ kt (ν.set s y w)) Z n
          (z, (P.stepKS (ν.set s y w) tw a.2).1,
            false || hitBad P tbl a₀ i₀ kt (ν.set s y w) (P.stepKS (ν.set s y w) tw a.2).1))
          fun c => SPComp.pure c.2.2) h₀ ≤
      ((tw.1.length + (n + 1) : ℕ) : ℝ≥0∞) / Fintype.card (N.Val s) := by
  classical
  have hflh : ∀ ν₁ : NameVal N,
      locBadH (fun ν pre x => P.noHit tbl a₀ i₀ kt ν pre ⟨x.act, x.ix, x.inp⟩)
        (some ν₁, tw.1) = false := fun _ => locBadH_noHit_of_unfired hinv.unfired
  have hcell : ∀ w, P.cellVal (ν.set s y w) tw.2 = P.cellVal ν tw.2 := by
    intro w
    funext r
    unfold cellVal
    rw [STm.eval_congr _ _ _ fun s' y' hy => set_apply_of_not_occ _ ν w (hP.init_fresh r) s' y' hy]
  by_cases hE : P.Enabled tw.1 a.2.act a.2.ix
  · by_cases hpt : (⟨a.2.act, a.2.ix⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩
    · -- the point fires: the name is read for the first time
      obtain ⟨l₀, hl₀, hle⟩ := hinv.tblb
      set ρ₀ := P.cellVal ν tw.2 with hρ₀
      set L' : List (N.Val s → Bool) :=
        l₀.map fun u w => decide (u.1 = kt.eval (ν.set s y w) a.2.inp ρ₀) with hL'
      have hinj : ∀ p ∈ L', ∀ w w', p w = true → p w' = true → w = w' := by
        intro p hp w w' hw hw'
        obtain ⟨u, -, rfl⟩ := List.mem_map.mp hp
        simp only [decide_eq_true_eq] at hw hw'
        exact hP.key_inj ν a.2.inp ρ₀ w w' (hw.symm.trans hw')
      refine (prTrue_sample_le_add (fun w => L'.any fun p => p w) _ h₀
        ((L'.length : ℝ≥0∞) / Fintype.card (N.Val s)) 0
        (prTrue_sample_any_le _ L' hinj h₀) ?_).trans ?_
      · intro w hw
        set νw : NameVal N := ν.set s y w with hνw
        have hsh := P.stepKS_hist νw tw a.2 hE
        have hnone : ∀ u ∈ l₀, u.1 ≠ kt.eval νw a.2.inp ρ₀ := fun u hu heq => by
          have hany : L'.any (fun p => p w) = true :=
            List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨u, hu, rfl⟩, by simp [νw, heq]⟩
          rw [hany] at hw
          cases hw
        have hst' : P.storeOf νw tw.1 = tw.2 := (hinv.store w).symm
        have hex : ∃ l, P.cellVal νw (P.storeOf νw tw.1) tbl = tblMsg l ∧
            ∀ u ∈ l, u.1 ≠ kt.eval νw a.2.inp (P.cellVal νw (P.storeOf νw tw.1)) :=
          ⟨l₀, by rw [hst']; exact hl₀ νw, by rw [hst', hcell w]; exact hnone⟩
        have hent : P.noHit tbl a₀ i₀ kt νw tw.1 ⟨(P.stepEntry νw tw a.2).act,
            (P.stepEntry νw tw a.2).ix, (P.stepEntry νw tw a.2).inp⟩ = true := by
          unfold noHit
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          exact Or.inr hex
        have hfl : locBadH (fun ν pre x => P.noHit tbl a₀ i₀ kt ν pre ⟨x.act, x.ix, x.inp⟩)
            (some νw, (P.stepKS νw tw a.2).1.1) = false := by
          rw [hsh]; exact locBadH_cons_false hent (hflh νw)
        simp only [hitBad, hfl, Bool.false_or]
        refine prTrue_bind_le_const _ _ _ _ fun z h₂ => ?_
        refine guess_after P tbl a₀ i₀ kt Z n z _ νw h₂ ?_ hfl
        rw [hsh]
        exact List.mem_map.mpr ⟨_, List.mem_cons_self, hpt⟩
      · simp only [add_zero, hL', List.length_map]
        exact ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _
    · -- another instance: the name is not read
      have hno : ¬((P.cond a.2.act a.2.ix).occurs s y = true ∨
          (P.out a.2.act a.2.ix).occurs s y = true ∨
          ∃ r u, P.upd a.2.act a.2.ix r = some u ∧ u.occurs s y = true) := fun ho =>
        hinv.unfired (hE.2 _ _ (hP.occ _ _ hpt ho))
      have hst : ∀ w, P.stepKS (ν.set s y w) tw a.2 = P.stepKS ν tw a.2 := fun w => by
        refine stepKS_congr_at P (fun r s' y' hy => set_apply_of_not_occ _ ν w
          (hP.init_fresh r) s' y' hy) tw a.2 fun s' y' ho => ?_
        rcases ho with h | h | ⟨r, u, hr, h⟩
        · exact set_apply_of_not_occ _ ν w
            (by by_contra hc; exact hno (Or.inl (by simpa using hc))) s' y' h
        · exact set_apply_of_not_occ _ ν w
            (by by_contra hc; exact hno (Or.inr (Or.inl (by simpa using hc)))) s' y' h
        · exact set_apply_of_not_occ _ ν w
            (by by_contra hc; exact hno (Or.inr (Or.inr ⟨r, u, hr, by simpa using hc⟩))) s' y' h
      have hsh := P.stepKS_hist ν tw a.2 hE
      have hnew : (⟨a₀, i₀⟩ : (a : A.Act) × A.Ix a) ∉ (P.stepKS ν tw a.2).1.1.map Entry.key := by
        rw [hsh, List.map_cons, List.mem_cons, not_or]
        exact ⟨fun h => hpt h.symm, hinv.unfired⟩
      have hflg : ∀ ν₁ : NameVal N,
          locBadH (fun ν pre x => P.noHit tbl a₀ i₀ kt ν pre ⟨x.act, x.ix, x.inp⟩)
            (some ν₁, (P.stepKS ν tw a.2).1.1) = false := fun _ =>
        locBadH_noHit_of_unfired hnew
      simp only [hst, hitBad, hflg, Bool.false_or]
      rw [SPComp.isPure_bind_comm_left (SPComp.sample _) _ _ (SPComp.sample_isPure _)]
      refine prTrue_bind_le_const _ _ _ _ fun z h₂ => ?_
      refine (IH z (P.stepKS ν tw a.2).1 ν h₂ ⟨hnew, fun w => ?_,
        hP.tblBound_step ν tw a.2 hinv.tblb⟩).trans ?_
      · have htw : (tw.1, P.storeOf (ν.set s y w) tw.1) = tw :=
          Prod.ext rfl (hinv.store w).symm
        have h := P.stepKS_storeOf (ν.set s y w) tw.1 a.2
        rwa [htw, hst w] at h
      · rw [hsh]
        exact ENNReal.div_le_div_right (Nat.cast_le.mpr (by simp; omega)) _
  · -- a disabled instance leaves the state
    have hst : ∀ ν₁, P.stepKS ν₁ tw a.2 = (tw, (false, .empty)) := fun ν₁ => by
      simp [SqProtoS.stepKS, hE]
    simp only [hst, hitBad, hflh, Bool.false_or]
    rw [SPComp.isPure_bind_comm_left (SPComp.sample _) _ _ (SPComp.sample_isPure _)]
    refine prTrue_bind_le_const _ _ _ _ fun z h₂ => ?_
    exact (IH z tw ν h₂ hinv).trans
      (ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _)

/-- The deferred-sampling induction for a name read at the table point. -/
private theorem guess_key (P : SqProtoS N F A C) (tbl : CRef C) (a₀ : A.Act) (i₀ : A.Ix a₀)
    (kt : STm N F (CRef C)) (hP : P.PointFresh tbl a₀ i₀ kt s y) {ζ' : Type}
    (Z : Strat ζ' (SqEv F A) (SqOut F)) (n : ℕ) :
    ∀ (z : ζ') (tw : SqHist F A × SqStore F C) (ν : NameVal N) (h₀ : Heap),
      P.NGInv tbl a₀ i₀ s y ν tw →
      prTrue (SPComp.bind (SPComp.sample (N.Val s)) fun w =>
        SPComp.bind (loop (P.stepSys (ν.set s y w)) (hitBad P tbl a₀ i₀ kt (ν.set s y w)) Z n
          (z, tw, false))
          fun c => SPComp.pure c.2.2) h₀ ≤
        ((tw.1.length + n : ℕ) : ℝ≥0∞) / Fintype.card (N.Val s) := by
  induction n with
  | zero =>
    intro z tw ν h₀ _
    simp only [loop, SPComp.pure_bind]
    exact prTrue_bind_le_const _ _ _ _ fun _ _ => by simp [prTrue_pure]
  | succ n ih =>
    intro z tw ν h₀ hinv
    simp only [loop, SPComp.bind_assoc, P.stepSys_step, SPComp.pure_bind]
    rw [SPComp.isPure_bind_comm_left (SPComp.sample _) _ _ (SPComp.sample_isPure _)]
    exact prTrue_bind_le_const _ _ _ _ fun a h₁ =>
      guess_body P tbl a₀ i₀ kt hP Z n ih a tw ν h₁ hinv

/-- **A name read only at a table point is not hit.** If the name `s[y]` occurs only at the table
point `kt` of the instance `(a₀, i₀)` (`PointFresh`), the key `kt` is absent from the table at the
instance `(a₀, i₀)` except with probability `q / |N.Val s|`, `q` the number of activations. -/
theorem noHit_ruleS (P : SqProtoS N F A C) (tbl : CRef C) (a₀ : A.Act) (i₀ : A.Ix a₀)
    (kt : STm N F (CRef C)) (hP : P.PointFresh tbl a₀ i₀ kt s y) :
    SqHoldsHS P (fun ν pre x => P.noHit tbl a₀ i₀ kt ν pre ⟨x.act, x.ix, x.inp⟩) fun _ Z =>
      (Z.input.rounds : ℝ≥0∞) / Fintype.card (N.Val s) := by
  intro ζ Z
  rw [P.prBad_sysS_eq
    (fun st => locBadH (fun ν pre x => P.noHit tbl a₀ i₀ kt ν pre ⟨x.act, x.ix, x.inp⟩)
      (st.1, st.2.1))
    (fun o => by cases o <;> simp [locBadH]) Z]
  have hsum : ∑ ν : NameVal N, (Fintype.card (NameVal N) : ℝ≥0∞)⁻¹ *
      prBad (P.stepSys ν) (fun t => locBadH
        (fun ν pre x => P.noHit tbl a₀ i₀ kt ν pre ⟨x.act, x.ix, x.inp⟩) (some ν, t.1)) Z =
      prTrue (SPComp.bind (SPComp.sample (NameVal N)) fun ν =>
        SPComp.bind (loop (P.stepSys ν) (hitBad P tbl a₀ i₀ kt ν)
          Z.input Z.input.rounds (Z.input.init, ([], fun _ => none), false))
          fun c => SPComp.pure c.2.2) Z.heap := by
    rw [prTrue_bind_sample]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rfl
  rw [hsum, sample_bind_set s y]
  refine prTrue_bind_le_const _ _ _ _ fun ν h₂ => ?_
  refine (guess_key P tbl a₀ i₀ kt hP Z.input Z.input.rounds Z.input.init ([], fun _ => none) ν h₂
    ⟨by simp, fun _ => rfl, ⟨[], fun ν' => by simp [cellVal, hP.init_tbl], by simp⟩⟩).trans
    (le_of_eq ?_)
  simp

end SqProtoS

/-- **The name-guessing rule at a table point.** If the name `s[y]` occurs only at the table point
`kt` of the instance `(a₀, i₀)` (`PointFresh`) and `Q` is `P` with that instance taking a fresh
answer (`FreshAnswerAt`), then `P` and `Q` are equivalent with bound `q / |N.Val s|`, `q` the
number of activations of the environment. -/
theorem nameGuess_ruleS (P Q : SqProtoS N F A C) (tbl : CRef C) (a₀ : A.Act) (i₀ : A.Ix a₀)
    (kt : STm N F (CRef C)) (s : N.Sym) (y : N.Idx s) (hP : P.PointFresh tbl a₀ i₀ kt s y)
    (hQ : P.FreshAnswerAt Q tbl a₀ i₀ kt) :
    Indist P.sysS Q.sysS fun _ Z => (Z.input.rounds : ℝ≥0∞) / Fintype.card (N.Val s) := by
  have hcell : ∀ ν w, P.cellVal ν w = Q.cellVal ν w := fun ν w => by
    funext r
    simp only [SqProtoS.cellVal, hQ.init]
  refine SqProtoS.indist_of_holds_agree (P.noHit tbl a₀ i₀ kt) hQ.dep ?_
    (SqProtoS.noHit_ruleS P tbl a₀ i₀ kt hP)
  rintro ν h ⟨b, j, inp⟩ hψ
  by_cases hpt : (⟨b, j⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩
  · obtain rfl : b = a₀ := congrArg Sigma.fst hpt
    obtain rfl : j = i₀ := eq_of_heq (Sigma.mk.inj hpt).2
    simp only [SqProtoS.noHit, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_true_eq_false, false_or] at hψ
    obtain ⟨l, hl, hk⟩ := hψ
    exact hQ.at_point ν _ inp l hl hk
  · obtain ⟨hc, ho, hu⟩ := hQ.other b j hpt
    refine ⟨?_, ?_, ?_⟩
    · simp only [SqProtoS.condVal, hc, hcell]
    · simp only [SqProtoS.outVal, ho, hcell]
    · funext r
      simp only [SqProtoS.updStore, hu, hcell]

/-! ## The fresh answer of a point -/

namespace SqProtoS

open Classical in
/-- The protocol `P` with the instance `(a₀, i₀)` taking the fresh answer `v` at the point `kt`:
it outputs `v` and prepends the entry `(kt, v)` to the cell `tbl`, without a lookup. -/
noncomputable def freshAnswer (P : SqProtoS N F A C) (tbl : CRef C) (a₀ : A.Act) (i₀ : A.Ix a₀)
    (kt v : STm N F (CRef C)) : SqProtoS N F A C where
  init := P.init
  cond := P.cond
  out b j := if (⟨b, j⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ then v else P.out b j
  upd b j r := if (⟨b, j⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ ∧ r = tbl then
      some (STm.tblIns kt v (.var tbl))
    else P.upd b j r
  dep := P.dep

/-- `freshAnswer` of a protocol whose instance `(a₀, i₀)` is the lazy oracle at the point `kt`:
it upserts `(kt, v)` into the table and outputs the value at `kt`. -/
theorem freshAnswerAt_of_upsert (P : SqProtoS N F A C) (tbl : CRef C) (a₀ : A.Act) (i₀ : A.Ix a₀)
    (kt v : STm N F (CRef C)) (n m : ℕ)
    (hu : P.upd a₀ i₀ tbl = some (STm.tblUpsert n (.var tbl) kt v))
    (ho : P.out a₀ i₀ = STm.tblVal (m + 1) (STm.tblUpsert n (.var tbl) kt v) kt) :
    P.FreshAnswerAt (P.freshAnswer tbl a₀ i₀ kt v) tbl a₀ i₀ kt where
  dep := rfl
  init := rfl
  other b j hne := by
    refine ⟨rfl, ?_, ?_⟩
    · simp [freshAnswer, hne]
    · funext r
      simp [freshAnswer, hne]
  at_point ν w inp l hl hk := by
    have hup := STm.eval_tblUpsert_of_absent ν inp (P.cellVal ν w) n (.var tbl) kt v l hl hk
    have hcell : (P.freshAnswer tbl a₀ i₀ kt v).cellVal ν w = P.cellVal ν w := rfl
    refine ⟨rfl, ?_, ?_⟩
    · simp only [outVal, hcell, ho]
      simp only [freshAnswer, ite_true]
      exact STm.eval_tblVal_cons_self ν inp _ m _ kt _ l hup
    · funext r
      by_cases hr : r = tbl
      · subst hr
        simp only [updStore, hcell, hu]
        simp only [freshAnswer, and_self, ite_true]
        simp only [Option.some.injEq]
        rw [hup]
        exact (STm.eval_tblIns kt v (.var r) ν inp (P.cellVal ν w) l hl).symm
      · have hQ : (P.freshAnswer tbl a₀ i₀ kt v).upd a₀ i₀ r = P.upd a₀ i₀ r := by
          simp [freshAnswer, hr]
        simp only [updStore, hQ, hcell]

end SqProtoS

namespace Examples

variable {A : ActSig}

open Classical in
/-- The key of the name-guessing example: the name `s[y]` at the point `(a₀, i₀)`, the input of the
action elsewhere. -/
noncomputable def pointKey (a₀ : A.Act) (i₀ : A.Ix a₀) (s : N.Sym) (y : N.Idx s) (a : A.Act)
    (i : A.Ix a) : STm N F (CRef oneTbl) :=
  if (⟨a, i⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩ then .name s y else .input

/-- `nameGuess_ruleS` on the lazy table with the secret point `(a₀, i₀)`: the name `s[y]` occurs
only as the key of the point, and its upsert is replaced by a fresh answer. -/
theorem lazyTable_nameGuess (cap : ℕ) (t s : N.Sym) (y : N.Idx s)
    (ans : (a : A.Act) → A.Ix a → N.Idx t) (a₀ : A.Act) (i₀ : A.Ix a₀)
    (hne : ∀ a i, (⟨t, ans a i⟩ : (s : N.Sym) × N.Idx s) ≠ ⟨s, y⟩) :
    Indist (lazyTable (F := F) cap t (pointKey a₀ i₀ s y) ans).sysS
      ((lazyTable cap t (pointKey a₀ i₀ s y) ans).freshAnswer tblRef a₀ i₀ (.name s y)
        (.name t (ans a₀ i₀))).sysS
      fun _ Z => (Z.input.rounds : ℝ≥0∞) / Fintype.card (N.Val s) := by
  have hkey : pointKey (F := F) a₀ i₀ s y a₀ i₀ = .name s y := by simp [pointKey]
  have hocc : ∀ b j, (⟨b, j⟩ : (a : A.Act) × A.Ix a) ≠ ⟨a₀, i₀⟩ →
      (STm.tblUpsert (F := F) cap (.var tblRef) (pointKey a₀ i₀ s y b j)
        (.name t (ans b j))).occurs s y = false := by
    intro b j hpt
    by_contra hc
    have h := Bool.eq_true_of_not_eq_false hc
    rcases STm.occurs_tblUpsert s y _ _ _ _ h with h | h | h
    · simp [STm.occurs] at h
    · simp [pointKey, hpt, STm.occurs] at h
    · simp only [STm.occurs, decide_eq_true_eq] at h
      exact hne b j h
  refine nameGuess_ruleS _ _ tblRef a₀ i₀ (.name s y) s y
    { init_fresh := fun r => by simp [lazyTable, STm.occurs]
      occ := fun b j hpt ho => ?_
      key_inj := fun ν inp ρ w w' h => by
        simpa [STm.eval, NameVal.set] using h
      init_tbl := fun ν => by simp [lazyTable, STm.eval, tblMsg]
      upd_tbl := fun a i u hu ν inp ρ l hl => ?_ }
    (SqProtoS.freshAnswerAt_of_upsert _ _ _ _ _ _ cap cap ?_ ?_)
  · exfalso
    rcases ho with h | h | ⟨r, u, hr, h⟩
    · simp [lazyTable, STm.occurs] at h
    · rcases STm.occurs_tblVal s y _ _ _ h with h | h
      · simp [hocc b j hpt] at h
      · simp [pointKey, hpt, STm.occurs] at h
    · simp only [lazyTable, Option.some.injEq] at hr
      subst hr
      simp [hocc b j hpt] at h
  · simp only [lazyTable, Option.some.injEq] at hu
    subst hu
    exact (STm.eval_tblUpsert_cases ν inp ρ cap (.var tblRef) _ _ l hl).imp_right fun h => ⟨_, _, h⟩
  · simp [lazyTable, hkey]
  · simp [lazyTable, hkey]

/-- The bridge fed with `nameGuess_ruleS`: the lazy table with the point realizes the protocol with
the fresh answer behind the identity simulator, with the name-guessing bound. -/
theorem lazyTable_realizesSim (hon : A.Act → Bool) (cap : ℕ) (t s : N.Sym) (y : N.Idx s)
    (ans : (a : A.Act) → A.Ix a → N.Idx t) (a₀ : A.Act) (i₀ : A.Ix a₀)
    (hne : ∀ a i, (⟨t, ans a i⟩ : (s : N.Sym) × N.Idx s) ≠ ⟨s, y⟩) :
    RealizesSim ((lazyTable (F := F) cap t (pointKey a₀ i₀ s y) ans).sysH hon)
      (((lazyTable cap t (pointKey a₀ i₀ s y) ans).freshAnswer tblRef a₀ i₀ (.name s y)
        (.name t (ans a₀ i₀))).sysH hon)
      (Simulator.id _ _ sqView)
      (sqPortBound hon fun _ Z => (Z.input.rounds : ℝ≥0∞) / Fintype.card (N.Val s)) :=
  SqProtoS.realizesSim_of_indist hon _ _ (lazyTable_nameGuess cap t s y ans a₀ i₀ hne)
    (fun _ => DistC.refl _)

end Examples

end CatCrypt.Crypto.SquirrelLogic
