/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.Fresh
public import CatCryptCore.Squirrel.State.TableTerms

/-!
# The birthday rule for a lazily sampled table in a cell

A protocol with cells whose names of a symbol `s` are lazy answers (`SqProtoS.LazyAns`): every
action instance has at most one answer name `s[y]`, the names `s[y]` occur only at their
instance and in no initial term, and the instance fixes `y` injectively. A name is read when
its instance executes, so its value is independent of the earlier part of the run; the
deferred-sampling induction `SqProtoS.lazy_key` exposes the answers one at a time with the valuation
of the unread names averaged over (`NameVal.overlay`). Every answer collides with one of the at
most `m` earlier answers, or a message of the list `avoid`, with probability at most
`(m + c·(m + 1) ) / |N.Val s|`.

A table cell written by such a protocol (`SqProtoS.TableLazy`) has pairwise distinct values
after every executed instance, except with probability `q² / |N.Val s|` for `q` activations.

## Main results

* `NameVal.overlay`, `sample_bind_overlay` — the valuation with the unfixed names of a symbol read
  in a second valuation, and the deferred-sampling identity for it.
* `prTrue_sample_le_add` — a union bound for a sampled value.
* `SqProtoS.LazyAns`, `SqProtoS.lazyFml`, `SqProtoS.lazyAnswers_ruleS` — lazy answers and the
  formula that they are pairwise distinct and distinct from the messages `avoid`.
* `SqProtoS.TableLazy`, `SqProtoS.tblDistinctFml`, `SqProtoS.rfBirthday_ruleS` — a lazily sampled
  table in a cell and the birthday rule for its values.
* `Examples.lazyTable_birthday` — the rule on a protocol with one table cell.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig}

/-- The valuation `ν₀` with the names `s[y]`, `¬ fix y`, read in `ν'`: `ν₀` at the other symbols
and at the indices `fix`. -/
noncomputable def NameVal.overlay (s : N.Sym) (fix : N.Idx s → Prop) (ν₀ ν' : NameVal N) :
    NameVal N := by
  classical
  exact Function.update ν₀ s fun y => if fix y then ν₀ s y else ν' s y

/-- The overlay at another symbol is the fixed part. -/
theorem NameVal.overlay_of_ne {s s' : N.Sym} (hs : s' ≠ s) (fix : N.Idx s → Prop)
    (ν₀ ν' : NameVal N) (y : N.Idx s') : NameVal.overlay s fix ν₀ ν' s' y = ν₀ s' y := by
  simp [NameVal.overlay, Function.update_of_ne hs]

/-- The overlay at a fixed index is the fixed part. -/
theorem NameVal.overlay_of_fix {s : N.Sym} {fix : N.Idx s → Prop} {y : N.Idx s} (hy : fix y)
    (ν₀ ν' : NameVal N) : NameVal.overlay s fix ν₀ ν' s y = ν₀ s y := by
  simp [NameVal.overlay, hy]

/-- The overlay at an unfixed index is the source. -/
theorem NameVal.overlay_of_not {s : N.Sym} {fix : N.Idx s → Prop} {y : N.Idx s} (hy : ¬ fix y)
    (ν₀ ν' : NameVal N) : NameVal.overlay s fix ν₀ ν' s y = ν' s y := by
  simp [NameVal.overlay, hy]

/-- Setting an unfixed name in the source of an overlay is setting it in the fixed part and
adding it to the fixed indices. -/
theorem NameVal.overlay_set {s : N.Sym} {fix : N.Idx s → Prop} {y : N.Idx s} (hy : ¬ fix y)
    (ν₀ ν' : NameVal N) (w : N.Val s) :
    NameVal.overlay s fix ν₀ (ν'.set s y w) =
      NameVal.overlay s (fun z => fix z ∨ z = y) (ν₀.set s y w) ν' := by
  funext s' y'
  by_cases hs : s' = s
  · subst hs
    by_cases hz : y' = y
    · subst hz
      rw [NameVal.overlay_of_not hy, NameVal.overlay_of_fix (Or.inr rfl)]
      simp [NameVal.set]
    · by_cases hf : fix y'
      · rw [NameVal.overlay_of_fix hf, NameVal.overlay_of_fix (Or.inl hf)]
        simp [NameVal.set, hz]
      · rw [NameVal.overlay_of_not hf, NameVal.overlay_of_not (by simp [hf, hz])]
        simp [NameVal.set, hz]
  · rw [NameVal.overlay_of_ne hs, NameVal.overlay_of_ne hs]
    simp [NameVal.set, hs]

open Classical in
/-- Drawing a valuation is drawing a valuation and an independent source of the unfixed names. -/
theorem sample_bind_overlay (s : N.Sym) (fix : N.Idx s → Prop) {β : Type}
    (k : NameVal N → SPComp β) :
    SPComp.bind (SPComp.sample (NameVal N)) k =
      SPComp.bind (SPComp.sample (NameVal N)) fun ν₀ =>
        SPComp.bind (SPComp.sample (NameVal N)) fun ν' => k (NameVal.overlay s fix ν₀ ν') := by
  have h1 : ∀ K : NameVal N × NameVal N → SPComp β,
      SPComp.bind (SPComp.sample (NameVal N × NameVal N)) K =
        SPComp.bind (SPComp.sample (NameVal N)) fun ν =>
          SPComp.bind (SPComp.sample (NameVal N)) fun w => K (ν, w) := by
    intro K
    rw [SPComp.sample_prod_eq]
    simp only [SPComp.bind_assoc, SPComp.pure_bind]
  let e : NameVal N × NameVal N ≃ NameVal N × NameVal N :=
    { toFun := fun p => (NameVal.overlay s fix p.1 p.2, NameVal.overlay s fix p.2 p.1)
      invFun := fun p => (NameVal.overlay s fix p.1 p.2, NameVal.overlay s fix p.2 p.1)
      left_inv := by
        rintro ⟨a, b⟩
        ext s' y' <;> by_cases hs : s' = s
        all_goals first
          | (subst hs; by_cases hf : fix y' <;>
              simp [NameVal.overlay_of_fix, NameVal.overlay_of_not, hf])
          | simp [NameVal.overlay_of_ne hs]
      right_inv := by
        rintro ⟨a, b⟩
        ext s' y' <;> by_cases hs : s' = s
        all_goals first
          | (subst hs; by_cases hf : fix y' <;>
              simp [NameVal.overlay_of_fix, NameVal.overlay_of_not, hf])
          | simp [NameVal.overlay_of_ne hs] }
  have h2 := SPComp.sample_bind_equiv e fun p => k p.1
  rw [h1, h1] at h2
  simp only [e, Equiv.coe_fn_mk] at h2
  rw [h2]
  congr 1
  funext ν
  rw [← sampleFrom_uniform, dead_sampleFrom]
  rw [← ofPMF_uniformFintype]
  exact mass_ofPMF _

/-- A uniform value makes `G` true with probability at most `δ + p` when a predicate `B` of
probability at most `δ` holds at every value where `G` has probability above `p`. -/
theorem prTrue_sample_le_add {V : Type} [Fintype V] [Nonempty V] (B : V → Bool)
    (G : V → SPComp Bool) (h₀ : Heap) (δ p : ℝ≥0∞)
    (hB : prTrue (SPComp.bind (SPComp.sample V) fun w => SPComp.pure (B w)) h₀ ≤ δ)
    (hG : ∀ w, B w = false → prTrue (G w) h₀ ≤ p) :
    prTrue (SPComp.bind (SPComp.sample V) G) h₀ ≤ δ + p := by
  rw [prTrue_bind_sample] at hB ⊢
  simp only [prTrue_pure] at hB
  have hcard : (Fintype.card V : ℝ≥0∞) ≠ 0 := by
    simp [Fintype.card_ne_zero]
  have hsum : ∑ _w : V, (Fintype.card V : ℝ≥0∞)⁻¹ * p = p := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hcard (ENNReal.natCast_ne_top _), one_mul]
  calc ∑ w : V, (Fintype.card V : ℝ≥0∞)⁻¹ * prTrue (G w) h₀
      ≤ ∑ w : V, ((Fintype.card V : ℝ≥0∞)⁻¹ * (if B w = true then 1 else 0) +
          (Fintype.card V : ℝ≥0∞)⁻¹ * p) := by
        refine Finset.sum_le_sum fun w _ => ?_
        cases hw : B w
        · simpa using mul_le_mul_right (hG w hw) _
        · simpa using le_trans (mul_le_mul_right (prTrue_le_one _ _) _) le_self_add
    _ = ∑ w : V, (Fintype.card V : ℝ≥0∞)⁻¹ * (if B w = true then 1 else 0) + p := by
        rw [Finset.sum_add_distrib, hsum]
    _ ≤ δ + p := by gcongr

/-- A step depends on the valuation only through the names occurring at its instance and in the
initial terms. -/
theorem stepKS_congr_at (P : SqProtoS N F A C) {ν ν' : NameVal N}
    (hi : ∀ r s y, (P.init r).occurs s y = true → ν s y = ν' s y)
    (t : SqHist F A × SqStore F C) (e : SqEv F A)
    (hν : ∀ s y, ((P.cond e.act e.ix).occurs s y = true ∨ (P.out e.act e.ix).occurs s y = true ∨
      ∃ r u, P.upd e.act e.ix r = some u ∧ u.occurs s y = true) → ν s y = ν' s y) :
    P.stepKS ν t e = P.stepKS ν' t e := by
  have hcell : P.cellVal ν t.2 = P.cellVal ν' t.2 := by
    funext r
    unfold SqProtoS.cellVal
    rw [STm.eval_congr _ _ _ fun s y hy => hi r s y hy]
  have hc : P.condVal ν t.2 e.act e.ix e.inp = P.condVal ν' t.2 e.act e.ix e.inp := by
    unfold SqProtoS.condVal
    rw [hcell, STm.eval_congr _ _ _ fun s y hy => hν s y (Or.inl hy)]
  have ho : P.outVal ν t.2 e.act e.ix e.inp = P.outVal ν' t.2 e.act e.ix e.inp := by
    unfold SqProtoS.outVal
    rw [hcell, STm.eval_congr _ _ _ fun s y hy => hν s y (Or.inr (Or.inl hy))]
  have hu : P.updStore ν t.2 e.act e.ix e.inp = P.updStore ν' t.2 e.act e.ix e.inp := by
    funext r
    unfold SqProtoS.updStore
    cases hr : P.upd e.act e.ix r with
    | none => rfl
    | some u =>
      simp only
      rw [hcell, STm.eval_congr _ _ _ fun s y hy =>
        hν s y (Or.inr (Or.inr ⟨r, u, hr, hy⟩))]
  simp only [SqProtoS.stepKS, hc, ho, hu]

/-- A local formula that holds at a new entry and held before holds after. -/
theorem locBadH_cons_false {φ : NameVal N → SqHist F A → Entry A (SqMsg F) → Bool} {ν : NameVal N}
    {h : SqHist F A} {x : Entry A (SqMsg F)} (h1 : φ ν h x = true)
    (h2 : locBadH φ (some ν, h) = false) : locBadH φ (some ν, x :: h) = false := by
  simp only [locBadH, List.any_eq_false, Bool.not_eq_eq_eq_not, Bool.not_true] at h2 ⊢
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · rw [histBefore_cons_self, h1]; simp
  · by_cases hyx : y = x
    · subst hyx
      rw [histBefore_cons_self, h1]; simp
    · rw [histBefore_cons_of_ne _ hyx]; exact h2 y hy

namespace SqProtoS

variable (s : N.Sym) (ans : (a : A.Act) → A.Ix a → Option (N.Idx s))

/-- The name indices of the answers read by the entries of a history. -/
def fixOf (h : SqHist F A) (y : N.Idx s) : Prop :=
  ∃ x ∈ h, ans x.act x.ix = some y

/-- The answers of the executed entries of a history, newest first. -/
noncomputable def ansOf (ν : NameVal N) (h : SqHist F A) : List (SqMsg F) :=
  h.filterMap fun x =>
    if x.exec then (ans x.act x.ix).map fun y => (.name s (ν s y) : SqMsg F) else none

open Classical in
/-- The local formula of distinct answers: at an executed instance with an answer name, that
answer differs from the answers of the earlier executed instances and from the values `avoid`
of the event, computed from the history before it. -/
noncomputable def lazyFml (avoid : SqHist F A → SqEv F A → List (SqMsg F)) (ν : NameVal N)
    (pre : SqHist F A) (x : Entry A (SqMsg F)) : Bool :=
  match ans x.act x.ix with
  | none => true
  | some y => !x.exec ||
      !decide ((.name s (ν s y) : SqMsg F) ∈ ansOf s ans ν pre ++ avoid pre ⟨x.act, x.ix, x.inp⟩)

/-- The answer names of a protocol are lazy: `ans` is injective on the instances, and the names
of symbol `s` occur in no initial term and at an instance only as the answer of the instance. -/
structure LazyAns (P : SqProtoS N F A C) : Prop where
  /-- Distinct instances have distinct answer names. -/
  inj : ∀ a i b j y, ans a i = some y → ans b j = some y → (⟨a, i⟩ : (a : A.Act) × A.Ix a) = ⟨b, j⟩
  /-- No name of the symbol occurs in an initial term. -/
  init_fresh : ∀ r y, (P.init r).occurs s y = false
  /-- A name of the symbol that occurs in a condition is the answer of the instance. -/
  occ_cond : ∀ a i y, (P.cond a i).occurs s y = true → ans a i = some y
  /-- A name of the symbol that occurs in an output is the answer of the instance. -/
  occ_out : ∀ a i y, (P.out a i).occurs s y = true → ans a i = some y
  /-- A name of the symbol that occurs in an update is the answer of the instance. -/
  occ_upd : ∀ a i r u y, P.upd a i r = some u → u.occurs s y = true → ans a i = some y

variable {s ans}

/-- The history before an entry is part of the history. -/
theorem mem_of_mem_histBefore {h : SqHist F A} {x z : Entry A (SqMsg F)}
    (hz : z ∈ histBefore h x) : z ∈ h :=
  (List.dropWhile_sublist _).subset (List.mem_of_mem_tail hz)

/-- Valuations agreeing on the answers of a history have the same answer list. -/
theorem ansOf_congr {ν ν' : NameVal N} {h : SqHist F A}
    (hag : ∀ x ∈ h, ∀ y, ans x.act x.ix = some y → ν s y = ν' s y) :
    ansOf s ans ν h = ansOf s ans ν' h := by
  refine List.filterMap_congr rfl fun x hx => ?_
  by_cases hex : x.exec = true
  · rcases hax : ans x.act x.ix with _ | y
    · simp [hex]
    · simp [hex, hag x hx y hax]
  · simp [hex]

/-- The formula of distinct answers depends only on the answers it reads. -/
theorem lazyFml_congr (avoid : SqHist F A → SqEv F A → List (SqMsg F)) {ν ν' : NameVal N}
    {pre : SqHist F A} {x : Entry A (SqMsg F)}
    (hag : ∀ x ∈ pre, ∀ y, ans x.act x.ix = some y → ν s y = ν' s y)
    (hx : ∀ y, ans x.act x.ix = some y → ν s y = ν' s y) :
    lazyFml s ans avoid ν pre x = lazyFml s ans avoid ν' pre x := by
  simp only [lazyFml]
  split
  · rfl
  · rename_i y hy
    rw [ansOf_congr hag, hx y hy]

/-- The bad event of `lazyFml` depends only on the answers of the history. -/
theorem locBadH_lazy_congr (avoid : SqHist F A → SqEv F A → List (SqMsg F)) {ν ν' : NameVal N}
    {h : SqHist F A} (hag : ∀ x ∈ h, ∀ y, ans x.act x.ix = some y → ν s y = ν' s y) :
    locBadH (lazyFml s ans avoid) (some ν, h) = locBadH (lazyFml s ans avoid) (some ν', h) := by
  have hφ : ∀ x ∈ h, lazyFml s ans avoid ν (histBefore h x) x =
      lazyFml s ans avoid ν' (histBefore h x) x := fun x hx =>
    lazyFml_congr avoid (fun z hz => hag z (mem_of_mem_histBefore hz)) (hag x hx)
  simp only [locBadH]
  refine Bool.eq_iff_iff.mpr ?_
  simp only [List.any_eq_true]
  exact ⟨fun ⟨x, hx, hb⟩ => ⟨x, hx, by rwa [← hφ x hx]⟩,
    fun ⟨x, hx, hb⟩ => ⟨x, hx, by rwa [hφ x hx]⟩⟩

/-- A step with lazy answers depends only on the answer of its instance among the names of `s`. -/
theorem LazyAns.stepKS_congr {P : SqProtoS N F A C} (hP : P.LazyAns s ans) {ν₁ ν₂ : NameVal N}
    (hs : ∀ s', s' ≠ s → ∀ y, ν₁ s' y = ν₂ s' y) (t : SqHist F A × SqStore F C) (e : SqEv F A)
    (hy : ∀ y, ans e.act e.ix = some y → ν₁ s y = ν₂ s y) :
    P.stepKS ν₁ t e = P.stepKS ν₂ t e := by
  refine stepKS_congr_at P (fun r s' y' hocc => ?_) t e fun s' y' hocc => ?_
  · by_cases hs' : s' = s
    · subst hs'
      rw [hP.init_fresh r y'] at hocc
      cases hocc
    · exact hs s' hs' y'
  · by_cases hs' : s' = s
    · subst hs'
      rcases hocc with h | h | ⟨r, u, hr, h⟩
      · exact hy y' (hP.occ_cond _ _ _ h)
      · exact hy y' (hP.occ_out _ _ _ h)
      · exact hy y' (hP.occ_upd _ _ _ _ _ hr h)
    · exact hs s' hs' y'

/-- One activation in the deferred-sampling induction for lazy answers. -/
private theorem lazy_body (P : SqProtoS N F A C) (hP : P.LazyAns s ans)
    (avoid : SqHist F A → SqEv F A → List (SqMsg F)) (c : ℕ)
    (hav : ∀ h e, (avoid h e).length ≤ c * (h.length + 1)) {ζ' : Type}
    (Z : Strat ζ' (SqEv F A) (SqOut F)) (n : ℕ)
    (IH : ∀ (z : ζ') (tw : SqHist F A × SqStore F C) (ν₀ : NameVal N) (h₀ : Heap),
      locBadH (lazyFml s ans avoid) (some ν₀, tw.1) = false →
      prTrue (SPComp.bind (SPComp.sample (NameVal N)) fun ν' =>
        SPComp.bind (loop (P.stepSys (NameVal.overlay s (fixOf s ans tw.1) ν₀ ν'))
          (fun t => locBadH (lazyFml s ans avoid)
            (some (NameVal.overlay s (fixOf s ans tw.1) ν₀ ν'), t.1)) Z n (z, tw, false))
          fun c => SPComp.pure c.2.2) h₀ ≤
        (((c + 1) * n * (tw.1.length + n) : ℕ) : ℝ≥0∞) / Fintype.card (N.Val s))
    (a : ζ' × SqEv F A) (tw : SqHist F A × SqStore F C) (ν₀ : NameVal N) (h₀ : Heap)
    (hb : locBadH (lazyFml s ans avoid) (some ν₀, tw.1) = false) :
    prTrue (SPComp.bind (SPComp.sample (NameVal N)) fun ν' =>
      SPComp.bind (Z.obs a.1 (P.stepKS (NameVal.overlay s (fixOf s ans tw.1) ν₀ ν') tw a.2).2)
        fun z =>
          SPComp.bind (loop (P.stepSys (NameVal.overlay s (fixOf s ans tw.1) ν₀ ν'))
            (fun t => locBadH (lazyFml s ans avoid)
              (some (NameVal.overlay s (fixOf s ans tw.1) ν₀ ν'), t.1)) Z n
            (z, (P.stepKS (NameVal.overlay s (fixOf s ans tw.1) ν₀ ν') tw a.2).1,
              false || locBadH (lazyFml s ans avoid)
                (some (NameVal.overlay s (fixOf s ans tw.1) ν₀ ν'),
                  (P.stepKS (NameVal.overlay s (fixOf s ans tw.1) ν₀ ν') tw a.2).1.1)))
            fun c => SPComp.pure c.2.2) h₀ ≤
      (((c + 1) * (n + 1) * (tw.1.length + (n + 1)) : ℕ) : ℝ≥0∞) / Fintype.card (N.Val s) := by
  set φ := lazyFml s ans avoid with hφ
  set m := tw.1.length with hm
  have hbound : (((c + 1) * n * (m + 1 + n) : ℕ) : ℝ≥0∞) / Fintype.card (N.Val s) ≤
      (((c + 1) * (n + 1) * (m + (n + 1)) : ℕ) : ℝ≥0∞) / Fintype.card (N.Val s) := by
    refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
    have : n * (m + 1 + n) ≤ (n + 1) * (m + (n + 1)) := by nlinarith
    calc (c + 1) * n * (m + 1 + n) = (c + 1) * (n * (m + 1 + n)) := by ring
      _ ≤ (c + 1) * ((n + 1) * (m + (n + 1))) := Nat.mul_le_mul_left _ this
      _ = (c + 1) * (n + 1) * (m + (n + 1)) := by ring
  have hbound0 : (((c + 1) * n * (m + n) : ℕ) : ℝ≥0∞) / Fintype.card (N.Val s) ≤
      (((c + 1) * (n + 1) * (m + (n + 1)) : ℕ) : ℝ≥0∞) / Fintype.card (N.Val s) := by
    refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
    have : n * (m + n) ≤ (n + 1) * (m + (n + 1)) := by nlinarith
    calc (c + 1) * n * (m + n) = (c + 1) * (n * (m + n)) := by ring
      _ ≤ (c + 1) * ((n + 1) * (m + (n + 1))) := Nat.mul_le_mul_left _ this
      _ = (c + 1) * (n + 1) * (m + (n + 1)) := by ring
  have hfix₀ : ∀ ν' x, x ∈ tw.1 → ∀ y, ans x.act x.ix = some y →
      NameVal.overlay s (fixOf s ans tw.1) ν₀ ν' s y = ν₀ s y :=
    fun ν' x hx y hy => NameVal.overlay_of_fix ⟨x, hx, hy⟩ ν₀ ν'
  have hflh : ∀ ν', locBadH φ (some (NameVal.overlay s (fixOf s ans tw.1) ν₀ ν'), tw.1) = false :=
    fun ν' => (locBadH_lazy_congr avoid (hfix₀ ν')).trans hb
  have hne : ∀ ν', ∀ s', s' ≠ s → ∀ y, NameVal.overlay s (fixOf s ans tw.1) ν₀ ν' s' y = ν₀ s' y :=
    fun ν' s' hs' y => NameVal.overlay_of_ne hs' _ _ _ y
  by_cases hE : P.Enabled tw.1 a.2.act a.2.ix
  · rcases hans : ans a.2.act a.2.ix with _ | y
    · -- the instance has no answer name
      have hst : ∀ ν', P.stepKS (NameVal.overlay s (fixOf s ans tw.1) ν₀ ν') tw a.2 =
          P.stepKS ν₀ tw a.2 := fun ν' =>
        hP.stepKS_congr (hne ν') tw a.2 fun y hy => by simp [hans] at hy
      simp only [hst]
      have hsh := P.stepKS_hist ν₀ tw a.2 hE
      have hentry : φ ν₀ tw.1 (P.stepEntry ν₀ tw a.2) = true := by
        simp [φ, lazyFml, stepEntry, hans]
      have hflag : ∀ ν', locBadH φ (some (NameVal.overlay s (fixOf s ans tw.1) ν₀ ν'),
          (P.stepKS ν₀ tw a.2).1.1) = false := fun ν' => by
        rw [hsh]
        refine locBadH_cons_false ?_ (hflh ν')
        simp [φ, lazyFml, stepEntry, hans]
      simp only [hflag, Bool.false_or]
      rw [SPComp.isPure_bind_comm_left (SPComp.sample _) _ _ (SPComp.sample_isPure _)]
      refine prTrue_bind_le_const _ _ _ _ fun z h₂ => ?_
      have hb' : locBadH φ (some ν₀, (P.stepKS ν₀ tw a.2).1.1) = false := by
        rw [hsh]; exact locBadH_cons_false hentry hb
      have hfix : fixOf s ans (P.stepKS ν₀ tw a.2).1.1 = fixOf s ans tw.1 := by
        funext z
        simp only [hsh, fixOf, List.mem_cons, eq_iff_iff]
        constructor
        · rintro ⟨x, rfl | hx, hxz⟩
          · simp [stepEntry, hans] at hxz
          · exact ⟨x, hx, hxz⟩
        · rintro ⟨x, hx, hxz⟩
          exact ⟨x, Or.inr hx, hxz⟩
      have := IH z (P.stepKS ν₀ tw a.2).1 ν₀ h₂ hb'
      rw [hfix] at this
      refine this.trans ?_
      rw [hsh]
      simpa [m] using hbound
    · -- the instance reads the answer name `y`
      have hy : ¬ fixOf s ans tw.1 y := by
        rintro ⟨x, hx, hxy⟩
        exact hE.1 (List.mem_map.mpr ⟨x, hx, hP.inj _ _ _ _ _ hxy hans⟩)
      rw [sample_bind_set s y]
      simp only [NameVal.overlay_set hy]
      rw [SPComp.isPure_bind_comm_left (SPComp.sample _) _ _ (SPComp.sample_isPure _)]
      classical
      have hst : ∀ (w : N.Val s) (ν' : NameVal N), P.stepKS (NameVal.overlay s
          (fun z => fixOf s ans tw.1 z ∨ z = y) (ν₀.set s y w) ν') tw a.2 =
          P.stepKS (ν₀.set s y w) tw a.2 := fun w ν' =>
        hP.stepKS_congr (fun s' hs' y' => NameVal.overlay_of_ne hs' _ _ _ y') tw a.2
          fun y' hy' => by
            have hyy : y' = y := by rw [hans] at hy'; exact (Option.some.inj hy').symm
            subst hyy
            exact NameVal.overlay_of_fix (Or.inr rfl) _ _
      simp only [hst]
      set L : List (SqMsg F) := ansOf s ans ν₀ tw.1 ++ avoid tw.1 a.2 with hL
      set L' : List (N.Val s → Bool) := L.map fun (m : SqMsg F) w => decide (m = .name s w) with hL'
      have hinj : ∀ p ∈ L', ∀ w w', p w = true → p w' = true → w = w' := by
        intro p hp w w' hw hw'
        obtain ⟨m, -, rfl⟩ := List.mem_map.mp hp
        simp only [decide_eq_true_eq] at hw hw'
        rw [hw] at hw'
        injection hw'
      have hlen : L'.length ≤ (c + 1) * (m + 1) := by
        have h1 : (ansOf s ans ν₀ tw.1).length ≤ m := List.length_filterMap_le _ _
        have h2 := hav tw.1 a.2
        simp only [hL', hL, List.length_map, List.length_append]
        nlinarith [h1, h2]
      refine (prTrue_sample_le_add (fun w => L'.any fun p => p w) _ h₀
        ((L'.length : ℝ≥0∞) / Fintype.card (N.Val s))
        ((((c + 1) * n * (m + 1 + n) : ℕ) : ℝ≥0∞) / Fintype.card (N.Val s))
        (prTrue_sample_any_le _ L' hinj h₀) ?_).trans ?_
      · intro w hw
        have hx : (.name s w : SqMsg F) ∉ L := fun hmem => by
          have hany : L'.any (fun p => p w) = true :=
            List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨_, hmem, rfl⟩, by simp⟩
          rw [hany] at hw
          cases hw
        set ν₂ : NameVal N := ν₀.set s y w with hν₂
        have hsh := P.stepKS_hist ν₂ tw a.2 hE
        have hag₂ : ∀ x ∈ tw.1, ∀ y', ans x.act x.ix = some y' → ν₂ s y' = ν₀ s y' := by
          intro x hx y' hy'
          have hne : y' ≠ y := by rintro rfl; exact hy ⟨x, hx, hy'⟩
          simp [ν₂, NameVal.set, hne]
        have hν₂y : ν₂ s y = w := by simp [ν₂, NameVal.set]
        have hent : ∀ ν₁ : NameVal N,
            (∀ x ∈ tw.1, ∀ y', ans x.act x.ix = some y' → ν₁ s y' = ν₀ s y') → ν₁ s y = w →
            φ ν₁ tw.1 (P.stepEntry ν₂ tw a.2) = true := by
          intro ν₁ hag hw1
          have hmem : (.name s (ν₁ s y) : SqMsg F) ∉ ansOf s ans ν₁ tw.1 ++ avoid tw.1 a.2 := by
            rw [ansOf_congr hag, hw1]; exact hx
          simp only [φ, lazyFml, stepEntry, hans, Bool.or_eq_true, Bool.not_eq_true']
          exact Or.inr (decide_eq_false hmem)
        have hflag : ∀ ν', locBadH φ (some (NameVal.overlay s
            (fun z => fixOf s ans tw.1 z ∨ z = y) ν₂ ν'), (P.stepKS ν₂ tw a.2).1.1) = false := by
          intro ν'
          have hag₃ : ∀ x ∈ tw.1, ∀ y', ans x.act x.ix = some y' →
              NameVal.overlay s (fun z => fixOf s ans tw.1 z ∨ z = y) ν₂ ν' s y' = ν₀ s y' := by
            intro x hx y' hy'
            rw [NameVal.overlay_of_fix (Or.inl ⟨x, hx, hy'⟩)]
            exact hag₂ x hx y' hy'
          rw [hsh]
          refine locBadH_cons_false (hent _ hag₃ ?_) ?_
          · rw [NameVal.overlay_of_fix (Or.inr rfl)]; exact hν₂y
          · exact (locBadH_lazy_congr avoid hag₃).trans hb
        simp only [hflag, Bool.false_or]
        rw [SPComp.isPure_bind_comm_left (SPComp.sample _) _ _ (SPComp.sample_isPure _)]
        refine prTrue_bind_le_const _ _ _ _ fun z h₂ => ?_
        have hb' : locBadH φ (some ν₂, (P.stepKS ν₂ tw a.2).1.1) = false := by
          rw [hsh]
          exact locBadH_cons_false (hent _ hag₂ hν₂y) ((locBadH_lazy_congr avoid hag₂).trans hb)
        have hfix : fixOf s ans (P.stepKS ν₂ tw a.2).1.1 = fun z => fixOf s ans tw.1 z ∨ z = y := by
          funext z
          simp only [hsh, fixOf, List.mem_cons, eq_iff_iff]
          constructor
          · rintro ⟨x, rfl | hx, hxz⟩
            · refine Or.inr ?_
              simp only [stepEntry, hans] at hxz
              exact (Option.some.inj hxz).symm
            · exact Or.inl ⟨x, hx, hxz⟩
          · rintro (⟨x, hx, hxz⟩ | rfl)
            · exact ⟨x, Or.inr hx, hxz⟩
            · exact ⟨_, Or.inl rfl, by simp [stepEntry, hans]⟩
        have hIH := IH z (P.stepKS ν₂ tw a.2).1 ν₂ h₂ hb'
        rw [hfix] at hIH
        refine hIH.trans (le_of_eq ?_)
        rw [hsh]
        simp [m, List.length_cons]
      · rw [ENNReal.div_add_div_same]
        refine ENNReal.div_le_div_right ?_ _
        norm_cast
        have h3 : (c + 1) * (m + 1) + (c + 1) * n * (m + 1 + n) ≤
            (c + 1) * (n + 1) * (m + (n + 1)) := by nlinarith
        omega
  · -- a disabled instance leaves the state
    have hst : ∀ ν₁, P.stepKS ν₁ tw a.2 = (tw, (false, .empty)) := fun ν₁ => by
      simp [SqProtoS.stepKS, hE]
    simp only [hst, hflh, Bool.false_or]
    rw [SPComp.isPure_bind_comm_left (SPComp.sample _) _ _ (SPComp.sample_isPure _)]
    refine prTrue_bind_le_const _ _ _ _ fun z h₂ => ?_
    exact (IH z tw ν₀ h₂ hb).trans hbound0

/-- The deferred-sampling induction for lazy answers: the run from a history without bad entry
sets the flag with the probability of the birthday sum over the remaining activations. -/
private theorem lazy_key (P : SqProtoS N F A C) (hP : P.LazyAns s ans)
    (avoid : SqHist F A → SqEv F A → List (SqMsg F)) (c : ℕ)
    (hav : ∀ h e, (avoid h e).length ≤ c * (h.length + 1)) {ζ' : Type}
    (Z : Strat ζ' (SqEv F A) (SqOut F)) (n : ℕ) :
    ∀ (z : ζ') (tw : SqHist F A × SqStore F C) (ν₀ : NameVal N) (h₀ : Heap),
      locBadH (lazyFml s ans avoid) (some ν₀, tw.1) = false →
      prTrue (SPComp.bind (SPComp.sample (NameVal N)) fun ν' =>
        SPComp.bind (loop (P.stepSys (NameVal.overlay s (fixOf s ans tw.1) ν₀ ν'))
          (fun t => locBadH (lazyFml s ans avoid)
            (some (NameVal.overlay s (fixOf s ans tw.1) ν₀ ν'), t.1)) Z n (z, tw, false))
          fun c => SPComp.pure c.2.2) h₀ ≤
        (((c + 1) * n * (tw.1.length + n) : ℕ) : ℝ≥0∞) / Fintype.card (N.Val s) := by
  induction n with
  | zero =>
    intro z tw ν₀ h₀ _
    simp only [loop, SPComp.pure_bind]
    exact prTrue_bind_le_const _ _ _ _ fun _ _ => by simp [prTrue_pure]
  | succ n ih =>
    intro z tw ν₀ h₀ hb
    simp only [loop, SPComp.bind_assoc, P.stepSys_step, SPComp.pure_bind]
    rw [SPComp.isPure_bind_comm_left (SPComp.sample _) _ _ (SPComp.sample_isPure _)]
    exact prTrue_bind_le_const _ _ _ _ fun a h₁ =>
      lazy_body P hP avoid c hav Z n ih a tw ν₀ h₁ hb

/-- **Lazy answers are distinct.** If the names of symbol `s` of a protocol are answer names
(`LazyAns`) then, with `avoid h e` a list of at most `c * (|h| + 1)` messages computed from the
history and the event, the formula `lazyFml` — the answer of an executed instance differs from
the answers of the earlier executed instances and from `avoid` — holds except with probability
`(c + 1) * q * q / |N.Val s|`, `q` the number of activations. -/
theorem lazyAnswers_ruleS (P : SqProtoS N F A C) (hP : P.LazyAns s ans)
    (avoid : SqHist F A → SqEv F A → List (SqMsg F)) (c : ℕ)
    (hav : ∀ h e, (avoid h e).length ≤ c * (h.length + 1)) :
    SqHoldsHS P (lazyFml s ans avoid) fun _ Z =>
      (((c + 1) * Z.input.rounds * Z.input.rounds : ℕ) : ℝ≥0∞) / Fintype.card (N.Val s) := by
  intro ζ Z
  rw [P.prBad_sysS_eq (fun st => locBadH (lazyFml s ans avoid) (st.1, st.2.1))
    (fun o => by cases o <;> simp [locBadH]) Z]
  have hsum : ∑ ν : NameVal N, (Fintype.card (NameVal N) : ℝ≥0∞)⁻¹ *
      prBad (P.stepSys ν) (fun t => locBadH (lazyFml s ans avoid) (some ν, t.1)) Z =
      prTrue (SPComp.bind (SPComp.sample (NameVal N)) fun ν =>
        SPComp.bind (loop (P.stepSys ν) (fun t => locBadH (lazyFml s ans avoid) (some ν, t.1))
          Z.input Z.input.rounds (Z.input.init, ([], fun _ => none), false))
          fun c => SPComp.pure c.2.2) Z.heap := by
    rw [prTrue_bind_sample]
    refine Finset.sum_congr rfl fun ν _ => ?_
    unfold prBad run
    change _ * prTrue (SPComp.bind (loop _ _ _ _
      (Z.input.init, ([], fun _ => none), locBadH (lazyFml s ans avoid) (some ν, []))) _) _ = _
    simp [locBadH]
  rw [hsum, sample_bind_overlay s (fixOf s ans ([] : SqHist F A))]
  refine prTrue_bind_le_const _ _ _ _ fun ν₀ h₂ => ?_
  refine (lazy_key P hP avoid c hav Z.input Z.input.rounds Z.input.init ([], fun _ => none) ν₀ h₂
    (by simp [locBadH])).trans (le_of_eq ?_)
  simp

/-- A table of a cell is lazily sampled: the name symbol `s` is a lazy answer symbol, the cell
`tbl` holds a table of entries whose values are the answers of the instances, and starts empty. -/
structure TableLazy (P : SqProtoS N F A C) (tbl : CRef C) (s : N.Sym)
    (ans : (a : A.Act) → A.Ix a → Option (N.Idx s)) : Prop extends P.LazyAns s ans where
  /-- The table starts empty. -/
  init_tbl : ∀ ν, (P.init tbl).eval ν .empty Empty.elim = tblMsg []
  /-- An update of the table cell keeps the table or prepends an entry whose value is the answer
  of the instance. -/
  upd_tbl : ∀ a i u, P.upd a i tbl = some u → ∀ ν inp ρ l, ρ tbl = tblMsg l →
    u.eval ν inp ρ = tblMsg l ∨
      ∃ k y, ans a i = some y ∧ u.eval ν inp ρ = tblMsg ((k, .name s (ν s y)) :: l)

open Classical in
/-- The local formula that the table of the cell `tbl`, after an executed instance, has pairwise
distinct values. -/
noncomputable def tblDistinctFml (P : SqProtoS N F A C) (tbl : CRef C) (ν : NameVal N)
    (pre : SqHist F A) (x : Entry A (SqMsg F)) : Bool :=
  decide (((tblEntries (P.cellVal ν (P.storeOf ν (x :: pre)) tbl)).map Prod.snd).Nodup)

/-- A history without bad entry has a tail without bad entry. -/
theorem locBadH_lazy_tail (avoid : SqHist F A → SqEv F A → List (SqMsg F)) {ν : NameVal N}
    {x : Entry A (SqMsg F)} {h : SqHist F A}
    (hg : locBadH (lazyFml s ans avoid) (some ν, x :: h) = false) :
    locBadH (lazyFml s ans avoid) (some ν, h) = false := by
  have hx : ∀ z ∈ x :: h,
      lazyFml s ans avoid ν (histBefore (x :: h) z) z = true := by
    intro z hz
    have := List.any_eq_false.mp hg z hz
    simpa using this
  refine List.any_eq_false.mpr fun z hz => ?_
  by_cases hzx : z = x
  · subst hzx
    have hhead := hx z (List.mem_cons_self)
    rw [histBefore_cons_self] at hhead
    suffices lazyFml s ans avoid ν (histBefore h z) z = true by simp [this]
    simp only [lazyFml] at hhead ⊢
    split
    · rfl
    · rename_i y hy
      simp only [hy] at hhead
      cases hex : z.exec
      · simp
      · simp only [hex, Bool.not_true, Bool.false_or] at hhead ⊢
        have hmem : (.name s (ν s y) : SqMsg F) ∈ ansOf s ans ν h :=
          List.mem_filterMap.mpr ⟨z, hz, by simp [hex, hy]⟩
        simp [hmem] at hhead
  · have hthis := hx z (List.mem_cons_of_mem _ hz)
    rw [histBefore_cons_of_ne _ hzx] at hthis
    simp [hthis]

/-- A good history has a good suffix ending at any of its entries. -/
theorem locBadH_lazy_suffix (avoid : SqHist F A → SqEv F A → List (SqMsg F)) {ν : NameVal N} :
    ∀ (h : SqHist F A) (x : Entry A (SqMsg F)), x ∈ h →
      locBadH (lazyFml s ans avoid) (some ν, h) = false →
      locBadH (lazyFml s ans avoid) (some ν, x :: histBefore h x) = false := by
  intro h
  induction h with
  | nil => intro x hx; cases hx
  | cons y h ih =>
    intro x hx hg
    by_cases hxy : x = y
    · subst hxy
      rw [histBefore_cons_self]
      exact hg
    · rw [histBefore_cons_of_ne _ hxy]
      exact ih x ((List.mem_cons.mp hx).resolve_left hxy) (locBadH_lazy_tail avoid hg)

/-- On a good history the table holds entries with distinct values, among the answers. -/
theorem TableLazy.cell_of_good {P : SqProtoS N F A C} {tbl : CRef C}
    (hP : P.TableLazy tbl s ans) (ν : NameVal N) :
    ∀ h : SqHist F A, locBadH (lazyFml s ans fun _ _ => []) (some ν, h) = false →
      ∃ l : List (SqMsg F × SqMsg F), P.cellVal ν (P.storeOf ν h) tbl = tblMsg l ∧
        (l.map Prod.snd).Sublist (ansOf s ans ν h) ∧ (ansOf s ans ν h).Nodup := by
  intro h
  induction h with
  | nil =>
    intro _
    exact ⟨[], by simp [storeOf, cellVal, hP.init_tbl], by simp [ansOf], by simp [ansOf]⟩
  | cons x h ih =>
    intro hg
    obtain ⟨l, hl, hsub, hnd⟩ := ih (locBadH_lazy_tail _ hg)
    have hhead : lazyFml s ans (fun _ _ => []) ν h x = true := by
      have := List.any_eq_false.mp hg x List.mem_cons_self
      simpa [histBefore_cons_self] using this
    by_cases hex : x.exec = true
    · have hstore : P.storeOf ν (x :: h) = P.updStore ν (P.storeOf ν h) x.act x.ix x.inp := by
        simp [storeOf, hex]
      rcases hans : ans x.act x.ix with _ | y
      · have hcons : ansOf s ans ν (x :: h) = ansOf s ans ν h := by
          simp [ansOf, hans, hex]
        rw [hcons, hstore]
        cases hu : P.upd x.act x.ix tbl with
        | none => exact ⟨l, by simpa [cellVal, updStore, hu] using hl, hsub, hnd⟩
        | some u =>
          rcases hP.upd_tbl x.act x.ix u hu ν x.inp (P.cellVal ν (P.storeOf ν h)) l hl with
            he | ⟨k, y, hy, -⟩
          · exact ⟨l, by simp [cellVal, updStore, hu, he], hsub, hnd⟩
          · simp [hans] at hy
      · have hnew : (.name s (ν s y) : SqMsg F) ∉ ansOf s ans ν h := by
          simp only [lazyFml, hans, hex, Bool.not_true, Bool.false_or, List.append_nil,
            Bool.not_eq_true', decide_eq_false_iff_not] at hhead
          exact hhead
        have hcons : ansOf s ans ν (x :: h) =
            (.name s (ν s y) : SqMsg F) :: ansOf s ans ν h := by
          simp [ansOf, hans, hex]
        rw [hcons, hstore]
        have hnd' : ((.name s (ν s y) : SqMsg F) :: ansOf s ans ν h).Nodup :=
          List.nodup_cons.mpr ⟨hnew, hnd⟩
        cases hu : P.upd x.act x.ix tbl with
        | none =>
          exact ⟨l, by simpa [cellVal, updStore, hu] using hl, hsub.cons _, hnd'⟩
        | some u =>
          rcases hP.upd_tbl x.act x.ix u hu ν x.inp (P.cellVal ν (P.storeOf ν h)) l hl with
            he | ⟨k, y', hy, he⟩
          · exact ⟨l, by simp [cellVal, updStore, hu, he], hsub.cons _, hnd'⟩
          · have hyy : y' = y := by simpa [hans] using hy.symm
            subst hyy
            exact ⟨(k, .name s (ν s y')) :: l, by simp [cellVal, updStore, hu, he],
              by simpa using hsub, hnd'⟩
    · have hstore : P.storeOf ν (x :: h) = P.storeOf ν h := by
        simp [storeOf, hex]
      have hcons : ansOf s ans ν (x :: h) = ansOf s ans ν h := by
        simp [ansOf, hex]
      rw [hcons, hstore]
      exact ⟨l, hl, hsub, hnd⟩

/-- On a good history every prefix of the table has distinct values. -/
theorem TableLazy.distinct_of_good {P : SqProtoS N F A C} {tbl : CRef C}
    (hP : P.TableLazy tbl s ans) (ν : NameVal N) (h : SqHist F A)
    (hg : locBadH (lazyFml s ans fun _ _ => []) (some ν, h) = false) :
    locBadH (tblDistinctFml P tbl) (some ν, h) = false := by
  refine List.any_eq_false.mpr fun x hx => ?_
  obtain ⟨l, hl, hsub, hnd⟩ := hP.cell_of_good ν _ (locBadH_lazy_suffix _ h x hx hg)
  simp [tblDistinctFml, hl, hsub.nodup hnd]

/-- **The birthday rule for a lazily sampled table.** If the cell `tbl` of a protocol holds a
lazily sampled table (`TableLazy`), its values are pairwise distinct after every executed
instance except with probability `q * q / |N.Val s|`, `q` the number of activations. -/
theorem rfBirthday_ruleS (P : SqProtoS N F A C) (tbl : CRef C) (hP : P.TableLazy tbl s ans) :
    SqHoldsHS P (tblDistinctFml P tbl) fun _ Z =>
      ((Z.input.rounds * Z.input.rounds : ℕ) : ℝ≥0∞) / Fintype.card (N.Val s) := by
  intro ζ Z
  have h := lazyAnswers_ruleS P hP.toLazyAns (fun _ _ => []) 0 (by simp) ζ Z
  refine le_trans ?_ (by simpa using h)
  unfold prBad run
  refine loop_flag_mono _ _ _ (fun st hb => ?_) _ _ _ _ _ _ _ (fun hf => ?_)
  · generalize P.absS st = st' at hb ⊢
    rcases st' with ⟨_ | ν, h, w⟩
    · simp [locBadH] at hb
    · by_contra hc
      have hc' : locBadH (lazyFml s ans fun _ _ => []) (some ν, h) = false := by simpa using hc
      rw [hP.distinct_of_good ν h hc'] at hb
      cases hb
  · obtain ⟨o, ho⟩ := P.absS_of_histOf_nil P.sysS.init rfl
    simp only [ho] at hf
    cases o <;> simp [locBadH] at hf

end SqProtoS

namespace Examples

variable {A : ActSig}

/-- One cell without index. -/
abbrev oneTbl : CellSig where
  Cell := Unit
  Idx _ := Unit

/-- The table cell. -/
abbrev tblRef : CRef oneTbl := ⟨(), ()⟩

/-- A lazy table: every instance upserts `(key a i, t[ans a i])` into the table and outputs the
value at its key. -/
def lazyTable (cap : ℕ) (t : N.Sym) (key : (a : A.Act) → A.Ix a → STm N F (CRef oneTbl))
    (ans : (a : A.Act) → A.Ix a → N.Idx t) : SqProtoS N F A oneTbl where
  init _ := .bool false
  cond _ _ := .bool true
  out a i := STm.tblVal (cap + 1) (STm.tblUpsert cap (.var tblRef) (key a i) (.name t (ans a i)))
    (key a i)
  upd a i _ := some (STm.tblUpsert cap (.var tblRef) (key a i) (.name t (ans a i)))
  dep _ _ _ _ := false

/-- `rfBirthday_ruleS` on the lazy table with injective answer names and name-free keys. -/
theorem lazyTable_birthday (cap : ℕ) (t : N.Sym)
    (key : (a : A.Act) → A.Ix a → STm N F (CRef oneTbl)) (ans : (a : A.Act) → A.Ix a → N.Idx t)
    (hinj : ∀ a i b j, ans a i = ans b j → (⟨a, i⟩ : (a : A.Act) × A.Ix a) = ⟨b, j⟩)
    (hk : ∀ a i y, (key a i).occurs t y = false) :
    SqHoldsHS (lazyTable cap t key ans)
      (SqProtoS.tblDistinctFml (lazyTable cap t key ans) tblRef) fun _ Z =>
        ((Z.input.rounds * Z.input.rounds : ℕ) : ℝ≥0∞) / Fintype.card (N.Val t) := by
  have hocc : ∀ a i y,
      (STm.tblUpsert cap (.var tblRef) (key a i) (.name t (ans a i))).occurs t y = true →
      some (ans a i) = some y := by
    intro a i y h
    rcases STm.occurs_tblUpsert t y _ _ _ _ h with h | h | h
    · simp [STm.occurs] at h
    · simp [hk] at h
    · simp only [STm.occurs, decide_eq_true_eq] at h
      cases h
      rfl
  refine SqProtoS.rfBirthday_ruleS _ tblRef (ans := fun a i => some (ans a i))
    { inj := fun a i b j y h1 h2 =>
        hinj a i b j ((Option.some.inj h1).trans (Option.some.inj h2).symm)
      init_fresh := fun r y => by simp [lazyTable, STm.occurs]
      occ_cond := fun a i y h => by simp [lazyTable, STm.occurs] at h
      occ_out := fun a i y h => ?_
      occ_upd := fun a i r u y hu h => ?_
      init_tbl := fun ν => by simp [lazyTable, STm.eval, tblMsg]
      upd_tbl := fun a i u hu ν inp ρ l hl => ?_ }
  · rcases STm.occurs_tblVal t y _ _ _ h with h | h
    · exact hocc a i y h
    · simp [hk] at h
  · simp only [lazyTable, Option.some.injEq] at hu
    subst hu
    exact hocc a i y h
  · simp only [lazyTable, Option.some.injEq] at hu
    subst hu
    rcases STm.eval_tblUpsert_cases ν inp ρ cap (.var tblRef) (key a i) (.name t (ans a i)) l hl
      with h | h
    · exact Or.inl h
    · exact Or.inr ⟨_, ans a i, rfl, h⟩

end Examples

end CatCrypt.Crypto.SquirrelLogic
