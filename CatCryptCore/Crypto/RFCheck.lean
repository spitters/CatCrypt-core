/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PRPPRFSwitching
public import CatCryptCore.Crypto.UCOracleGame
public import CatCryptCore.Crypto.UCTransparent

/-!
# Guessing the random function at points not yet revealed

A lazily sampled random function answers two kinds of queries: a reveal `inl d`, which returns
the value at `d`, and a check `inr (d, g)`, which returns the value at `d` when its encoding is
`g` and nothing otherwise. A check at a point that no reveal has asked is a guess. The oracle
`RFCheck.oracle` keeps the table, the revealed points and the guesses; its bad event is that some
guess is the encoding of the value at its point.

The bound is proved by deferred sampling. From a state whose values at the points not revealed
are drawn afresh (`RFCheck.resample`), a reveal of such a point is a fresh uniform draw
(`RFCheck.resample_eq_bind`), and a failed check leaves the resampled distribution unchanged,
so that each check adds at most `1 / |R|` to the probability of the bad event. A successful
check is bad already, and the bad event persists (`RFCheck.run_bad_eq_one`), so the answer of a
check can be replaced by a failure (`RFCheck.run_le_run_none`).

## Main results

* `RFCheck.oracle`, `RFCheck.bad` — the random function with reveals and checks, and the event
  that a guess succeeds.
* `RFCheck.run_bad_le` — an adversary that asks at most `n` checks makes a guess succeed with
  probability at most `n / |R|`, for an injective encoding. Every check counts in `n`, repeated
  checks at one point included.
* `prBad_plug_le` — a bad event of the oracle state of `P.plug orc s₀` that the oracle keeps is
  bounded by the probability that the oracle adversary `OProt.reduce` ends in a bad state.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.PRPPRF CatCrypt.NonUniform
open scoped ENNReal

namespace RFCheck

/-- Queries of the random function with checks: a reveal `inl d` and a check `inr (d, g)`. -/
abbrev Query (D M : Type) := D ⊕ (D × M)

/-- The cost of a query in checks: `1` for a check, `0` for a reveal. -/
def cost {D M : Type} : Query D M → ℕ := Sum.elim (fun _ => 0) fun _ => 1

/-- The state of the random function with checks: the table of sampled values, the revealed
points, and the guesses, the checks asked at points not revealed at the time. -/
structure State (D R M : Type) where
  /-- The sampled values, the newest first. -/
  tab : List (D × R)
  /-- The revealed points. -/
  rev : List D
  /-- The guesses. -/
  gs : List (D × M)

variable {D R M : Type} [DecidableEq D] [DecidableEq M]

/-- The bad event: some guess `(d, g)` is the encoding of the value at `d`. -/
def bad (enc : R → M) (s : State D R M) : Bool :=
  s.gs.any fun q => (s.tab.lookup q.1).any fun r => decide (enc r = q.2)

/-- The invariant of the states: the table has distinct points, and every revealed point and
every guessed point is in the table. -/
def Inv (s : State D R M) : Prop :=
  (s.tab.map Prod.fst).Nodup ∧ (∀ d ∈ s.rev, d ∈ s.tab.map Prod.fst) ∧
    ∀ q ∈ s.gs, q.1 ∈ s.tab.map Prod.fst

/-- The table with the value at `d` replaced by `r`. -/
def setv (d : D) (r : R) (t : List (D × R)) : List (D × R) :=
  t.map fun x => if x.1 = d then (d, r) else x

variable [Fintype R] [Nonempty R]

/-- **The random function with checks.** A reveal returns the value at its point and records
the point; a check `(d, g)` returns the value at `d` when `enc` maps it to `g`, and nothing
otherwise, and records `(d, g)` as a guess when `d` is not revealed. -/
noncomputable def oracle (enc : R → M) (s : State D R M) :
    Query D M → PMF (Option R × State D R M)
  | .inl d => (rfOracle s.tab d).map fun x => (some x.1, ⟨x.2, d :: s.rev, s.gs⟩)
  | .inr q => (rfOracle s.tab q.1).map fun x =>
      (if enc x.1 = q.2 then some x.1 else none,
        ⟨x.2, s.rev, if q.1 ∈ s.rev then s.gs else q :: s.gs⟩)

/-- The table with the values at the points not in `rev` drawn afresh. -/
noncomputable def resample (rev : List D) : List (D × R) → PMF (List (D × R))
  | [] => PMF.pure []
  | x :: t => (resample rev t).bind fun t' =>
      if x.1 ∈ rev then PMF.pure (x :: t') else
        (PMF.uniformFintype R).map fun r => (x.1, r) :: t'

/-- The state with the values at the points not revealed drawn afresh. -/
noncomputable def State.resample (s : State D R M) : PMF (State D R M) :=
  (RFCheck.resample s.rev s.tab).map fun t => ⟨t, s.rev, s.gs⟩

/-! ## The resampled table -/

omit [DecidableEq M] [Fintype R] [Nonempty R] in
/-- The value of a table at its newest point. -/
@[simp] theorem lookup_cons_self (d : D) (r : R) (t : List (D × R)) :
    ((d, r) :: t).lookup d = some r := by
  simp [List.lookup]

omit [DecidableEq M] [Fintype R] [Nonempty R] in
/-- The value of a table at a point other than its newest one. -/
theorem lookup_cons_of_ne {d a : D} {r : R} (t : List (D × R)) (h : d ≠ a) :
    ((a, r) :: t).lookup d = t.lookup d := by
  have : (d == a) = false := by simpa using h
  simp [List.lookup, this]

omit [DecidableEq M] in
/-- The resampled table depends on the revealed points only through those in the table. -/
theorem resample_congr (rev rev' : List D) (t : List (D × R))
    (h : ∀ d ∈ t.map Prod.fst, (d ∈ rev ↔ d ∈ rev')) : resample rev t = resample rev' t := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    simp only [List.map_cons, List.mem_cons, forall_eq_or_imp] at h
    simp only [resample, ih h.2, h.1]

omit [DecidableEq M] in
/-- A resampled table has the points of the table and its values at the revealed points. -/
theorem mem_support_resample (rev : List D) (t : List (D × R)) :
    ∀ t' ∈ (resample rev t).support,
      t'.map Prod.fst = t.map Prod.fst ∧ ∀ d ∈ rev, t'.lookup d = t.lookup d := by
  induction t with
  | nil => intro t' ht; simp_all [resample]
  | cons x t ih =>
    obtain ⟨a, b⟩ := x
    intro t' ht
    simp only [resample, PMF.mem_support_bind_iff] at ht
    obtain ⟨t'', h1, h2⟩ := ht
    obtain ⟨hk, hl⟩ := ih t'' h1
    split_ifs at h2 with hx
    · rw [PMF.mem_support_pure_iff] at h2
      subst h2
      refine ⟨by simp [hk], fun d hd => ?_⟩
      by_cases hda : d = a
      · subst hda; simp only [lookup_cons_self]
      · simp only [lookup_cons_of_ne _ hda, hl d hd]
    · rw [PMF.support_map] at h2
      obtain ⟨r, -, rfl⟩ := h2
      refine ⟨by simp [hk], fun d hd => ?_⟩
      have hne : d ≠ a := fun h => hx (h ▸ hd)
      simp only [lookup_cons_of_ne _ hne, hl d hd]

omit [DecidableEq M] [Fintype R] [Nonempty R] in
/-- The points of `setv d r t` are those of `t`. -/
theorem map_fst_setv (d : D) (r : R) (t : List (D × R)) :
    (setv d r t).map Prod.fst = t.map Prod.fst := by
  simp only [setv, List.map_map]
  congr 1
  funext x
  simp only [Function.comp_apply]
  split <;> simp_all

omit [DecidableEq M] [Fintype R] [Nonempty R] in
/-- The value of `setv d r t` at a point `d` of `t` is `r`. -/
theorem lookup_setv (d : D) (r : R) (t : List (D × R)) (hd : d ∈ t.map Prod.fst) :
    (setv d r t).lookup d = some r := by
  induction t with
  | nil => simp at hd
  | cons x t ih =>
    obtain ⟨a, b⟩ := x
    by_cases hx : a = d
    · subst hx; simp [setv]
    · have hd' : d ∈ t.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at hd
        exact hd.resolve_left (Ne.symm hx)
      have e : setv d r ((a, b) :: t) = (a, b) :: setv d r t := by simp [setv, hx]
      rw [e, lookup_cons_of_ne _ (Ne.symm hx)]
      exact ih hd'

omit [DecidableEq M] [Fintype R] [Nonempty R] in
/-- `setv` at a point not in the table is the identity. -/
theorem setv_of_not_mem (d : D) (r : R) (t : List (D × R)) (hd : d ∉ t.map Prod.fst) :
    setv d r t = t := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    have h1 : x.1 ≠ d := fun h => hd (h ▸ List.mem_cons_self ..)
    have h2 : d ∉ t.map Prod.fst := fun h => hd (List.mem_cons_of_mem _ h)
    have e := ih h2
    simp only [setv] at e ⊢
    simp [h1, e]

omit [DecidableEq M] in
/-- **Drawing one value first.** For a point `d` of a table with distinct points, not revealed,
resampling is drawing the value `r` at `d` and resampling the table with `d` set to `r` and
revealed. -/
theorem resample_eq_bind (rev : List D) (d : D) (hd : d ∉ rev) (t : List (D × R))
    (hdt : d ∈ t.map Prod.fst) (hnd : (t.map Prod.fst).Nodup) :
    resample rev t = (PMF.uniformFintype R).bind fun r => resample (d :: rev) (setv d r t) := by
  induction t with
  | nil => simp at hdt
  | cons x t ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨a, b⟩ := x
    by_cases hx : a = d
    · subst hx
      have hcongr : resample (a :: rev) t = resample rev t :=
        resample_congr _ _ t fun d' hd' => by
          have : d' ≠ a := fun h => hnd.1 (h ▸ hd')
          simp [this]
      have hs : ∀ r, setv a r ((a, b) :: t) = (a, r) :: t := fun r => by
        have e := setv_of_not_mem a r t hnd.1
        simp only [setv] at e ⊢
        simp [e]
      simp only [hs, resample, List.mem_cons, true_or, ite_true, hd, ite_false, hcongr]
      exact PMF.bind_comm _ _ _
    · have hdt' : d ∈ t.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at hdt
        exact hdt.resolve_left (Ne.symm hx)
      have hs : ∀ r, setv d r ((a, b) :: t) = (a, b) :: setv d r t := fun r => by
        simp [setv, hx]
      have hm : (a ∈ d :: rev) = (a ∈ rev) := by simp [hx]
      simp only [hs, resample, hm, ih hdt' hnd.2, PMF.bind_bind]

/-! ## Probabilities of Boolean events -/

section Prob

variable {α β : Type}

omit [DecidableEq D] [DecidableEq M] [Fintype R] [Nonempty R] in
/-- The probability of a Boolean event is the outer measure of the set where it holds. -/
theorem map_apply_true (p : PMF α) (f : α → Bool) :
    (p.map f) true = p.toOuterMeasure {x | f x = true} := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  rfl

omit [DecidableEq D] [DecidableEq M] [Fintype R] [Nonempty R] in
/-- The union bound for two Boolean events. -/
theorem map_or_le (p : PMF α) (a b : α → Bool) :
    (p.map fun x => a x || b x) true ≤ (p.map a) true + (p.map b) true := by
  rw [map_apply_true, map_apply_true, map_apply_true]
  calc p.toOuterMeasure {x | (a x || b x) = true}
      ≤ p.toOuterMeasure ({x | a x = true} ∪ {x | b x = true}) :=
        MeasureTheory.measure_mono fun x hx => by simpa [Bool.or_eq_true] using hx
    _ ≤ _ := MeasureTheory.measure_union_le _ _

omit [DecidableEq D] [DecidableEq M] [Fintype R] [Nonempty R] in
/-- An event that holds on the support has probability `1`. -/
theorem map_apply_true_eq_one (p : PMF α) (f : α → Bool) (h : ∀ x ∈ p.support, f x = true) :
    (p.map f) true = 1 := by
  rw [map_apply_true, PMF.toOuterMeasure_apply_eq_one_iff]
  exact fun x hx => h x hx

omit [DecidableEq D] [DecidableEq M] [Fintype R] [Nonempty R] in
/-- A bound on every continuation, up to an additive constant, bounds the bind. -/
theorem bind_apply_le_add (p : PMF β) (F G : β → PMF Bool) (c : ℝ≥0∞)
    (h : ∀ b ∈ p.support, F b true ≤ G b true + c) :
    (p.bind F) true ≤ (p.bind G) true + c := by
  simp only [PMF.bind_apply]
  calc ∑' b, p b * F b true ≤ ∑' b, (p b * G b true + p b * c) := by
        refine tsum_le_tsum fun b => ?_
        by_cases hb : p b = 0
        · simp [hb]
        · rw [← mul_add]
          exact mul_le_mul_right (h b ((PMF.mem_support_iff p b).mpr hb)) _
    _ = ∑' b, p b * G b true + c := by
        rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

omit [DecidableEq D] in
/-- For an injective encoding, a uniform value has a given encoding with probability at most
`1 / |R|`. -/
theorem uniform_enc_eq_le (enc : R → M) (henc : Function.Injective enc) (g : M) :
    ((PMF.uniformFintype R).map fun r => decide (enc r = g)) true ≤
      (Fintype.card R : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_uniformFintype_apply]
  have h1 : (Finset.univ.filter fun r => decide (enc r = g) = true).card ≤ 1 :=
    Finset.card_le_one.mpr fun x hx y hy => henc (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hx hy
      rw [hx, hy])
  rw [div_eq_mul_inv]
  calc ((Finset.univ.filter fun r => decide (enc r = g) = true).card : ℝ≥0∞) *
        (Fintype.card R : ℝ≥0∞)⁻¹
      ≤ 1 * (Fintype.card R : ℝ≥0∞)⁻¹ := by gcongr; exact_mod_cast h1
    _ = _ := one_mul _

omit [DecidableEq D] [DecidableEq M] [Fintype R] [Nonempty R] in
/-- Maps that agree on the support give the same distribution. -/
theorem map_congr_supp (p : PMF α) (f g : α → β) (h : ∀ a ∈ p.support, f a = g a) :
    p.map f = p.map g :=
  PMF.bind_congr_support p (PMF.pure ∘ f) (PMF.pure ∘ g) fun a ha => by simp [h a ha]

omit [DecidableEq D] [DecidableEq M] [Fintype R] [Nonempty R] in
/-- A bound on every continuation bounds the bind. -/
theorem bind_apply_le_const (p : PMF β) (F : β → PMF Bool) (c : ℝ≥0∞)
    (h : ∀ b, F b true ≤ c) : (p.bind F) true ≤ c := by
  rw [PMF.bind_apply]
  calc ∑' b, p b * F b true ≤ ∑' b, p b * c :=
        tsum_le_tsum fun b => mul_le_mul_right (h b) _
    _ = c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end Prob

/-! ## Tables and steps of the oracle -/

omit [DecidableEq M] [Fintype R] [Nonempty R] in
/-- A point not in the table has no value. -/
theorem lookup_eq_none_of_not_mem {d : D} {t : List (D × R)} (h : d ∉ t.map Prod.fst) :
    t.lookup d = none := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    obtain ⟨a, b⟩ := x
    have h1 : d ≠ a := fun e => h (e ▸ List.mem_cons_self ..)
    rw [lookup_cons_of_ne _ h1]
    exact ih fun e => h (List.mem_cons_of_mem _ e)

omit [DecidableEq M] [Fintype R] [Nonempty R] in
/-- A point of the table has a value. -/
theorem exists_lookup_of_mem {d : D} {t : List (D × R)} (h : d ∈ t.map Prod.fst) :
    ∃ r, t.lookup d = some r := by
  induction t with
  | nil => simp at h
  | cons x t ih =>
    obtain ⟨a, b⟩ := x
    by_cases e : d = a
    · subst e; exact ⟨b, lookup_cons_self ..⟩
    · rw [lookup_cons_of_ne _ e]
      simp only [List.map_cons, List.mem_cons] at h
      exact ih (h.resolve_left e)

omit [DecidableEq M] in
/-- The random function at a recorded point returns the recorded value. -/
theorem rfOracle_of_some {t : List (D × R)} {d : D} {r : R} (h : t.lookup d = some r) :
    rfOracle t d = PMF.pure (r, t) := by
  simp [rfOracle, h]

omit [DecidableEq M] in
/-- The random function at a fresh point draws and records a uniform value. -/
theorem rfOracle_of_none {t : List (D × R)} {d : D} (h : t.lookup d = none) :
    rfOracle t d = (PMF.uniformFintype R).map fun r => (r, (d, r) :: t) := by
  simp [rfOracle, h]

omit [DecidableEq M] in
/-- The random function keeps the recorded values. -/
theorem lookup_of_mem_support_rfOracle {t : List (D × R)} {d : D} {x : R × List (D × R)}
    (hx : x ∈ (rfOracle t d).support) {p : D} {r : R} (h : t.lookup p = some r) :
    x.2.lookup p = some r := by
  rcases hl : t.lookup d with _ | r₀
  · rw [rfOracle_of_none hl, PMF.support_map] at hx
    obtain ⟨r', -, rfl⟩ := hx
    have hpd : p ≠ d := fun e => by rw [e, hl] at h; cases h
    rw [lookup_cons_of_ne _ hpd]
    exact h
  · rw [rfOracle_of_some hl, PMF.mem_support_pure_iff] at hx
    subst hx
    exact h

omit [Fintype R] [Nonempty R] in
/-- The bad event with one more guess. -/
theorem bad_cons_guess (enc : R → M) (t : List (D × R)) (rv : List D) (gs : List (D × M))
    (d : D) (g : M) :
    bad enc ⟨t, rv, (d, g) :: gs⟩ =
      (((t.lookup d).any fun r => decide (enc r = g)) || bad enc ⟨t, rv, gs⟩) := by
  simp [bad]

omit [Fintype R] [Nonempty R] in
/-- The bad event does not depend on a value at a point that is not guessed. -/
theorem bad_cons_tab (enc : R → M) (t : List (D × R)) (rv rv' : List D) (gs : List (D × M))
    (d : D) (r : R) (h : ∀ q ∈ gs, q.1 ≠ d) :
    bad enc ⟨(d, r) :: t, rv, gs⟩ = bad enc ⟨t, rv', gs⟩ := by
  induction gs with
  | nil => rfl
  | cons q gs ih =>
    have h1 := h q List.mem_cons_self
    have e := ih fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
    simp only [bad, List.any_cons] at e ⊢
    rw [lookup_cons_of_ne _ h1, e]

omit [Fintype R] [Nonempty R] in
/-- The bad event persists when the guesses grow and the recorded values stay. -/
theorem bad_mono (enc : R → M) {s s' : State D R M} (hs : bad enc s = true)
    (ht : ∀ p r, s.tab.lookup p = some r → s'.tab.lookup p = some r)
    (hg : ∀ q ∈ s.gs, q ∈ s'.gs) : bad enc s' = true := by
  simp only [bad, List.any_eq_true] at hs ⊢
  obtain ⟨q, hq, hr⟩ := hs
  refine ⟨q, hg q hq, ?_⟩
  rcases hl : s.tab.lookup q.1 with _ | r
  · rw [hl] at hr; cases hr
  · rw [ht _ _ hl]; rwa [hl] at hr

/-- A step of the oracle keeps the bad event. -/
theorem bad_of_mem_support_oracle (enc : R → M) {s : State D R M} {q : Query D M}
    {x : Option R × State D R M} (hx : x ∈ (oracle enc s q).support) (hs : bad enc s = true) :
    bad enc x.2 = true := by
  rcases q with d | ⟨d, g⟩
  · simp only [oracle, PMF.support_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact bad_mono enc hs (fun p r h => lookup_of_mem_support_rfOracle hy h) fun q hq => hq
  · simp only [oracle, PMF.support_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    refine bad_mono enc hs (fun p r h => lookup_of_mem_support_rfOracle hy h) fun q hq => ?_
    dsimp only
    split_ifs
    · exact hq
    · exact List.mem_cons_of_mem _ hq

/-- A run from a bad state ends in a bad state. -/
theorem run_bad_eq_one (enc : R → M) {α : Type} (B : OracleAdv (Query D M) (Option R) α)
    (s : State D R M) (hs : bad enc s = true) :
    ((OracleAdv.run (oracle enc) B s).map fun x => bad enc x.2) true = 1 :=
  map_apply_true_eq_one _ _ (OracleAdv.run_support_inv (oracle enc) (fun s => bad enc s = true)
    (fun _ _ _ h hx => bad_of_mem_support_oracle enc hx h) B s hs)

/-- An answer that is nothing, or one given at a bad state, can be replaced by nothing. -/
theorem run_le_run_none (enc : R → M) {α : Type} (k : Option R → OracleAdv (Query D M) (Option R) α)
    (a : Option R) (s : State D R M) (h : bad enc s = true ∨ a = none) :
    ((OracleAdv.run (oracle enc) (k a) s).map fun x => bad enc x.2) true ≤
      ((OracleAdv.run (oracle enc) (k none) s).map fun x => bad enc x.2) true := by
  rcases h with h | rfl
  · rw [run_bad_eq_one enc (k none) s h]
    exact PMF.coe_le_one _ _
  · exact le_rfl

/-! ## The guessing bound -/

/-- **The guessing bound, from a resampled state.** Let the values at the points not revealed be
drawn afresh. An adversary that asks at most `n` checks ends in a bad state with probability at
most that of the resampled state plus `n / |R|`, for an injective encoding. -/
theorem run_bad_le_resample (enc : R → M) (henc : Function.Injective enc) {α : Type}
    (B : OracleAdv (Query D M) (Option R) α) :
    ∀ (n : ℕ) (s : State D R M), Inv s → B.IsQueryBoundBy cost n →
      ((resample s.rev s.tab).bind fun t =>
          (OracleAdv.run (oracle enc) B ⟨t, s.rev, s.gs⟩).map fun x => bad enc x.2) true ≤
        ((resample s.rev s.tab).map fun t => bad enc ⟨t, s.rev, s.gs⟩) true +
          n * (Fintype.card R : ℝ≥0∞)⁻¹ := by
  induction B with
  | ret a =>
    intro n s _ _
    simp only [OracleAdv.run_ret, PMF.pure_map]
    exact le_self_add
  | rand p k ih =>
    intro n s hs hB
    simp only [OracleAdv.run_rand, PMF.map_bind]
    rw [PMF.bind_comm]
    exact bind_apply_le_const _ _ _ fun b => ih b n s hs (hB b)
  | query q k ih =>
    intro n s hs hB
    obtain ⟨tab, rv, gs⟩ := s
    obtain ⟨hnd, hrev, hgs⟩ := hs
    dsimp only at hnd hrev hgs ⊢
    simp only [OracleAdv.run_query, PMF.map_bind]
    rcases q with d | ⟨d, g⟩
    · -- a reveal
      have hn : ∀ r, (k r).IsQueryBoundBy cost n := fun r => by simpa [cost] using hB.2 r
      by_cases hdt : d ∈ tab.map Prod.fst
      · by_cases hdr : d ∈ rv
        · obtain ⟨r₀, hr₀⟩ := exists_lookup_of_mem hdt
          have hcongr : resample (d :: rv) tab = resample rv tab :=
            resample_congr _ _ _ fun x _ =>
              ⟨fun h => (List.mem_cons.mp h).elim (fun e => e ▸ hdr) id, List.mem_cons_of_mem _⟩
          have hstep : ∀ t ∈ (resample rv tab).support,
              ((oracle enc ⟨t, rv, gs⟩ (.inl d)).bind fun x =>
                (OracleAdv.run (oracle enc) (k x.1) x.2).map fun y => bad enc y.2) =
              (OracleAdv.run (oracle enc) (k (some r₀)) ⟨t, d :: rv, gs⟩).map
                fun y => bad enc y.2 := by
            intro t ht
            have hl : t.lookup d = some r₀ := ((mem_support_resample rv tab t ht).2 d hdr).trans hr₀
            simp [oracle, rfOracle_of_some hl]
          rw [PMF.bind_congr_support _ _ _ hstep]
          have h := ih (some r₀) n ⟨tab, d :: rv, gs⟩
            ⟨hnd, fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hdt) (hrev x), hgs⟩ (hn _)
          rw [hcongr] at h
          exact h
        · have hstep : ∀ r, ∀ t ∈ (resample (d :: rv) (setv d r tab)).support,
              ((oracle enc ⟨t, rv, gs⟩ (.inl d)).bind fun x =>
                (OracleAdv.run (oracle enc) (k x.1) x.2).map fun y => bad enc y.2) =
              (OracleAdv.run (oracle enc) (k (some r)) ⟨t, d :: rv, gs⟩).map
                fun y => bad enc y.2 := by
            intro r t ht
            have hl : t.lookup d = some r :=
              ((mem_support_resample _ _ t ht).2 d List.mem_cons_self).trans
                (lookup_setv d r tab hdt)
            simp [oracle, rfOracle_of_some hl]
          rw [resample_eq_bind rv d hdr tab hdt hnd, PMF.bind_bind, PMF.map_bind]
          refine bind_apply_le_add _ _ _ _ fun r _ => ?_
          rw [PMF.bind_congr_support _ _ _ (hstep r)]
          exact ih (some r) n ⟨setv d r tab, d :: rv, gs⟩
            ⟨by rw [map_fst_setv]; exact hnd,
              fun x hx => by
                rw [map_fst_setv]
                exact (List.mem_cons.mp hx).elim (fun e => e ▸ hdt) (hrev x),
              fun q hq => by rw [map_fst_setv]; exact hgs q hq⟩ (hn _)
      · have hl : ∀ t ∈ (resample rv tab).support, t.lookup d = none := fun t ht =>
          lookup_eq_none_of_not_mem (by rw [(mem_support_resample rv tab t ht).1]; exact hdt)
        have hstep : ∀ t ∈ (resample rv tab).support,
            ((oracle enc ⟨t, rv, gs⟩ (.inl d)).bind fun x =>
              (OracleAdv.run (oracle enc) (k x.1) x.2).map fun y => bad enc y.2) =
            (PMF.uniformFintype R).bind fun r =>
              (OracleAdv.run (oracle enc) (k (some r)) ⟨(d, r) :: t, d :: rv, gs⟩).map
                fun y => bad enc y.2 := by
          intro t ht
          simp only [oracle, rfOracle_of_none (hl t ht), PMF.bind_map]
          rfl
        rw [PMF.bind_congr_support _ _ _ hstep, PMF.bind_comm]
        have hcongr : resample (d :: rv) tab = resample rv tab :=
          resample_congr _ _ _ fun x hx =>
            ⟨fun h => (List.mem_cons.mp h).resolve_left (fun e => hdt (e ▸ hx)),
              List.mem_cons_of_mem _⟩
        have hres : ∀ r, resample (d :: rv) ((d, r) :: tab) =
            (resample rv tab).map fun t => (d, r) :: t := by
          intro r
          simp only [resample, List.mem_cons, true_or, ite_true, hcongr]
          rfl
        refine (bind_apply_le_add _ _
          (fun _ => (resample rv tab).map fun t => bad enc ⟨t, rv, gs⟩) _ fun r _ => ?_).trans
          (le_of_eq (by rw [PMF.bind_const]))
        have h := ih (some r) n ⟨(d, r) :: tab, d :: rv, gs⟩
          ⟨List.nodup_cons.mpr ⟨hdt, hnd⟩,
            fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ List.mem_cons_self ..)
              fun hx => List.mem_cons_of_mem _ (hrev x hx),
            fun q hq => List.mem_cons_of_mem _ (hgs q hq)⟩ (hn _)
        simp only [hres, PMF.bind_map, PMF.map_comp] at h
        refine h.trans (le_of_eq ?_)
        congr 3
        funext t
        exact bad_cons_tab enc t _ _ gs d r fun q hq e => hdt (e ▸ hgs q hq)
    · -- a check
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hB.1; simp [cost] at this; omega⟩
      have hn : ∀ r, (k r).IsQueryBoundBy cost m := fun r => by simpa [cost] using hB.2 r
      have hε : ((m + 1 : ℕ) : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ =
          (Fintype.card R : ℝ≥0∞)⁻¹ + m * (Fintype.card R : ℝ≥0∞)⁻¹ := by
        push_cast; ring
      rw [hε]
      by_cases hdt : d ∈ tab.map Prod.fst
      · by_cases hdr : d ∈ rv
        · -- a check at a revealed point
          obtain ⟨r₀, hr₀⟩ := exists_lookup_of_mem hdt
          have hstep : ∀ t ∈ (resample rv tab).support,
              ((oracle enc ⟨t, rv, gs⟩ (.inr (d, g))).bind fun x =>
                (OracleAdv.run (oracle enc) (k x.1) x.2).map fun y => bad enc y.2) =
              (OracleAdv.run (oracle enc) (k (if enc r₀ = g then some r₀ else none))
                ⟨t, rv, gs⟩).map fun y => bad enc y.2 := by
            intro t ht
            have hl : t.lookup d = some r₀ := ((mem_support_resample rv tab t ht).2 d hdr).trans hr₀
            simp [oracle, rfOracle_of_some hl, hdr]
          rw [PMF.bind_congr_support _ _ _ hstep]
          refine (ih _ m ⟨tab, rv, gs⟩ ⟨hnd, hrev, hgs⟩ (hn _)).trans ?_
          gcongr
          exact le_add_self
        · -- a guess at a point in the table
          have hstep : ∀ t ∈ (resample rv tab).support,
              ((oracle enc ⟨t, rv, gs⟩ (.inr (d, g))).bind fun x =>
                (OracleAdv.run (oracle enc) (k x.1) x.2).map fun y => bad enc y.2) true ≤
              ((OracleAdv.run (oracle enc) (k none) ⟨t, rv, (d, g) :: gs⟩).map
                fun y => bad enc y.2) true + 0 := by
            intro t ht
            obtain ⟨r, hl⟩ := exists_lookup_of_mem (d := d) (t := t)
              (by rw [(mem_support_resample rv tab t ht).1]; exact hdt)
            simp only [oracle, rfOracle_of_some hl, PMF.pure_map, PMF.pure_bind, hdr, ite_false,
              add_zero]
            refine run_le_run_none enc k _ _ ?_
            by_cases he : enc r = g
            · left; simp [bad_cons_guess, hl, he]
            · right; simp [he]
          refine (bind_apply_le_add _ _ _ _ hstep).trans ?_
          rw [add_zero]
          refine (ih none m ⟨tab, rv, (d, g) :: gs⟩
            ⟨hnd, hrev, fun q hq => (List.mem_cons.mp hq).elim (fun e => by subst e; exact hdt)
              (hgs q)⟩
            (hn _)).trans ?_
          rw [← add_assoc]
          gcongr
          dsimp only
          simp only [bad_cons_guess]
          refine (map_or_le _ _ _).trans ?_
          rw [add_comm]
          gcongr
          rw [resample_eq_bind rv d hdr tab hdt hnd, PMF.map_bind]
          have hc : ∀ r, (resample (d :: rv) (setv d r tab)).map
              (fun t => (t.lookup d).any fun r => decide (enc r = g)) =
              PMF.pure (decide (enc r = g)) := by
            intro r
            rw [map_congr_supp _ _ (fun _ => decide (enc r = g)) fun t ht => by
              rw [((mem_support_resample _ _ t ht).2 d List.mem_cons_self).trans
                (lookup_setv d r tab hdt)]
              rfl]
            exact PMF.map_const _ _
          simp only [hc]
          exact uniform_enc_eq_le enc henc g
      · -- a guess at a fresh point
        have hdr : d ∉ rv := fun h => hdt (hrev d h)
        have hl : ∀ t ∈ (resample rv tab).support, t.lookup d = none := fun t ht =>
          lookup_eq_none_of_not_mem (by rw [(mem_support_resample rv tab t ht).1]; exact hdt)
        have hstep : ∀ t ∈ (resample rv tab).support,
            ((oracle enc ⟨t, rv, gs⟩ (.inr (d, g))).bind fun x =>
              (OracleAdv.run (oracle enc) (k x.1) x.2).map fun y => bad enc y.2) true ≤
            ((PMF.uniformFintype R).bind fun r =>
              (OracleAdv.run (oracle enc) (k none) ⟨(d, r) :: t, rv, (d, g) :: gs⟩).map
                fun y => bad enc y.2) true + 0 := by
          intro t ht
          simp only [oracle, rfOracle_of_none (hl t ht), PMF.bind_map, hdr, ite_false]
          refine bind_apply_le_add _ _ _ _ fun r _ => ?_
          rw [add_zero]
          refine run_le_run_none enc k _ _ ?_
          by_cases he : enc r = g
          · left; simp [bad_cons_guess, he]
          · right; simp [he]
        refine (bind_apply_le_add _ _ _ _ hstep).trans ?_
        rw [add_zero]
        obtain ⟨r₀⟩ := ‹Nonempty R›
        have hres : resample rv ((d, r₀) :: tab) =
            (resample rv tab).bind fun t => (PMF.uniformFintype R).map fun r => (d, r) :: t := by
          simp [resample, hdr]
        have h := ih none m ⟨(d, r₀) :: tab, rv, (d, g) :: gs⟩
          ⟨List.nodup_cons.mpr ⟨hdt, hnd⟩, fun x hx => List.mem_cons_of_mem _ (hrev x hx),
            fun q hq => (List.mem_cons.mp hq).elim
              (fun e => by subst e; exact List.mem_cons_self ..)
              fun hq => List.mem_cons_of_mem _ (hgs q hq)⟩ (hn _)
        simp only [hres, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp] at h
        refine h.trans ?_
        rw [← add_assoc]
        gcongr
        refine (bind_apply_le_add _ _ (fun t => PMF.pure (bad enc ⟨t, rv, gs⟩))
          (Fintype.card R : ℝ≥0∞)⁻¹ fun t _ => ?_).trans le_rfl
        have hb : ∀ r, bad enc ⟨(d, r) :: t, rv, (d, g) :: gs⟩ =
            (decide (enc r = g) || bad enc ⟨t, rv, gs⟩) := by
          intro r
          rw [bad_cons_guess, lookup_cons_self,
            bad_cons_tab enc t rv rv gs d r fun q hq e => hdt (e ▸ hgs q hq)]
          rfl
        simp only [Function.comp_def, hb]
        refine (map_or_le _ _ _).trans ?_
        rw [show (PMF.uniformFintype R).map (fun _ => bad enc ⟨t, rv, gs⟩) =
          PMF.pure (bad enc ⟨t, rv, gs⟩) from PMF.map_const _ _, add_comm]
        gcongr
        exact uniform_enc_eq_le enc henc g

/-- The initial state: no value sampled, no point revealed, no guess. -/
def State.init : State D R M := ⟨[], [], []⟩

/-! ## Projection to the random function -/

/-- The adversary `A` against the random function with checks projects to the adversary `A'`
against the random function: from every state, the output and the table of the run of `A` have
the distribution of the run of `A'` from the table. -/
def Proj (enc : R → M) {α : Type} (A : OracleAdv (Query D M) (Option R) α)
    (A' : OracleAdv D R α) : Prop :=
  ∀ s : State D R M, (OracleAdv.run (oracle enc) A s).map (fun x => (x.1, x.2.tab)) =
    OracleAdv.run rfOracle A' s.tab

variable (enc : R → M) {α β : Type}

/-- Returns project to returns. -/
theorem Proj.ret (a : α) : Proj (D := D) enc (.ret a) (.ret a) := fun s => by
  simp [PMF.pure_map]

/-- Projections compose along binds. -/
theorem Proj.bind {A : OracleAdv (Query D M) (Option R) α} {A' : OracleAdv D R α}
    {f : α → OracleAdv (Query D M) (Option R) β} {f' : α → OracleAdv D R β}
    (hA : Proj enc A A') (hf : ∀ a, Proj enc (f a) (f' a)) :
    Proj enc (A.bind f) (A'.bind f') := fun s => by
  rw [OracleAdv.run_bind, OracleAdv.run_bind, PMF.map_bind, ← hA s, PMF.bind_map]
  congr 1
  funext x
  exact hf x.1 x.2

/-- Draws project to draws. -/
theorem Proj.rand {γ : Type} (p : PMF γ) {k : γ → OracleAdv (Query D M) (Option R) α}
    {k' : γ → OracleAdv D R α} (hk : ∀ b, Proj enc (k b) (k' b)) :
    Proj enc (.rand p k) (.rand p k') := fun s => by
  simp only [OracleAdv.run_rand, PMF.map_bind]
  congr 1
  funext b
  exact hk b s

/-- A reveal projects to a query. -/
theorem Proj.reveal (d : D) (c : R → α) :
    Proj enc (.query (.inl d) fun o => .ret (c (o.getD (Classical.arbitrary R))))
      (.query d fun r => .ret (c r)) := fun s => by
  simp [oracle, PMF.map_bind, PMF.bind_map, Function.comp_def, PMF.pure_map]

/-- A check projects to a query compared with the guess. -/
theorem Proj.check (d : D) (g : M) (c : Bool → α) :
    Proj enc (.query (.inr (d, g)) fun o => .ret (c o.isSome))
      (.query d fun r => .ret (c (decide (g = enc r)))) := fun s => by
  simp only [OracleAdv.run_query, oracle, PMF.map_bind, PMF.bind_map, Function.comp_def,
    OracleAdv.run_ret, PMF.pure_map]
  congr 1
  funext x
  by_cases h : enc x.1 = g
  · simp [h]
  · simp [h, Ne.symm h]

/-- **The guessing bound.** Against the random function with checks, from the initial state,
an adversary that asks at most `n` checks makes some guess succeed with probability at most
`n / |R|`, for an injective encoding. -/
theorem run_bad_le (enc : R → M) (henc : Function.Injective enc) {α : Type}
    (B : OracleAdv (Query D M) (Option R) α) (n : ℕ) (hB : B.IsQueryBoundBy cost n) :
    ((OracleAdv.run (oracle enc) B State.init).map fun x => bad enc x.2) true ≤
      n * (Fintype.card R : ℝ≥0∞)⁻¹ := by
  have h := run_bad_le_resample enc henc B n State.init (by simp [Inv, State.init]) hB
  simpa [State.init, resample, bad] using h

end RFCheck

/-! ## Bad events of a protocol over a stateful oracle -/

section Lift

variable {τ E O Q A S ζ : Type}

/-- The cost bound of a bind, at any bound above the sum of the two bounds. -/
theorem isQueryBoundBy_bind_le {α β : Type} {c : Q → ℕ} {X : OracleAdv Q A α}
    {f : α → OracleAdv Q A β} {a b n : ℕ} (hX : X.IsQueryBoundBy c a)
    (hf : ∀ x, (f x).IsQueryBoundBy c b) (h : a + b ≤ n) : (X.bind f).IsQueryBoundBy c n :=
  (OracleAdv.isQueryBoundBy_bind hX hf).mono h

/-- **Check queries of `reduce`.** If every activation of `P` has query cost at most `m`,
`reduce` with `n` remaining activations has query cost at most `n * m`. -/
theorem OProt.isQueryBoundBy_reduce (P : OProt τ E O Q A) (Z : Strat ζ E O)
    (dist : ζ → SPComp Bool) (c : Q → ℕ) {m : ℕ} (hP : ∀ t e, (P.step t e).IsQueryBoundBy c m) :
    ∀ (n : ℕ) (z : ζ) (t : τ) (h : Heap), (P.reduce Z dist n z t h).IsQueryBoundBy c (n * m) := by
  intro n
  induction n with
  | zero => intro z t h o; rcases o with _ | _ <;> trivial
  | succ n ih =>
    intro z t h o
    rcases o with _ | ⟨⟨z₁, e⟩, h₁⟩
    · trivial
    · have hb := OracleAdv.isQueryBoundBy_bind (hP t e) (f := fun p =>
        OracleAdv.rand (Z.obs z₁ p.2 h₁) fun o' => match o' with
          | none => .ret false
          | some (z₂, h₂) => P.reduce Z dist n z₂ p.1 h₂) (b := n * m) fun p o' => by
        rcases o' with _ | ⟨z₂, h₂⟩
        · trivial
        · exact ih z₂ p.1 h₂
      rwa [Nat.add_comm, ← Nat.succ_mul] at hb

/-- The run of `Z` against `P.plug orc s₀` sets the flag of a bad event of the oracle state that
every step of the oracle keeps with probability at most the probability that `reduce` ends in
a bad oracle state or starts with the flag set. -/
theorem prTrue_loop_plug_bad_le (P : OProt τ E O Q A) (orc : S → Q → PMF (A × S)) (s₀ : S)
    (bad : S → Bool)
    (hstick : ∀ s q x, x ∈ (orc s q).support → bad s = true → bad x.2 = true)
    (Z : Strat ζ E O) (dist : ζ → SPComp Bool) :
    ∀ (n : ℕ) (z : ζ) (t : τ) (s : S) (b : Bool) (h : Heap),
      prTrue (SPComp.bind (loop (P.plug orc s₀) (fun st => bad st.2) Z n (z, (t, s), b))
          fun c => SPComp.pure c.2.2) h ≤
        ((OracleAdv.run orc (P.reduce Z dist n z t h) s).map fun x => b || bad x.2) true := by
  intro n
  induction n with
  | zero =>
    intro z t s b h
    simp only [loop, SPComp.pure_bind, prTrue_pure]
    cases b
    · simp
    · rw [RFCheck.map_apply_true_eq_one _ _ fun x _ => by simp]
      simp
  | succ n ih =>
    intro z t s b h
    simp only [loop, SPComp.bind_assoc]
    rw [OProt.reduce, OracleAdv.run_rand, PMF.map_bind, PMF.bind_apply, prTrue_bind_eq_weighted]
    refine tsum_le_tsum fun o => mul_le_mul_right ?_ _
    rcases o with _ | ⟨⟨z₁, e⟩, h₁⟩
    · simp
    · dsimp only
      simp only [OProt.plug_step, OProt.plugStep, SPComp.bind_assoc, SPComp.pure_bind]
      rw [prTrue_bind_sampleFrom, OracleAdv.run_bind, PMF.map_bind, PMF.bind_apply]
      refine tsum_le_tsum fun x => ?_
      rw [ofPMF_apply_some]
      refine mul_le_mul_right ?_ _
      rw [OracleAdv.run_rand, PMF.map_bind, PMF.bind_apply, prTrue_bind_eq_weighted]
      refine tsum_le_tsum fun o' => mul_le_mul_right ?_ _
      rcases o' with _ | ⟨z₂, h₂⟩
      · simp
      · dsimp only
        refine (ih z₂ x.1.1 x.2 (b || bad x.2) h₂).trans (le_of_eq ?_)
        congr 1
        refine RFCheck.map_congr_supp _ _ _ fun y hy => ?_
        cases hb : bad x.2
        · simp
        · have := OracleAdv.run_support_inv orc (fun s => bad s = true)
            (fun s q x h hx => hstick s q x hx h) _ x.2 hb y hy
          simp [this]

/-- **Bad events of the oracle state.** For a bad event of the oracle state that is false
initially and that every step of the oracle keeps, the run of `Z` against `P.plug orc s₀` visits
a bad state with probability at most the probability that the oracle adversary `reduce` of `Z`
ends in a bad oracle state. -/
theorem prBad_plug_le (P : OProt τ E O Q A) (orc : S → Q → PMF (A × S)) (s₀ : S)
    (bad : S → Bool) (hs₀ : bad s₀ = false)
    (hstick : ∀ s q x, x ∈ (orc s q).support → bad s = true → bad x.2 = true)
    (Z : Env (Strat ζ E O) ζ) :
    prBad (P.plug orc s₀) (fun st => bad st.2) Z ≤
      ((OracleAdv.run orc (P.reduce Z.input (fun _ => SPComp.pure true) Z.input.rounds
        Z.input.init P.init Z.heap) s₀).map fun x => bad x.2) true := by
  have h := prTrue_loop_plug_bad_le P orc s₀ bad hstick Z.input (fun _ => SPComp.pure true)
    Z.input.rounds Z.input.init P.init s₀ (bad s₀) Z.heap
  rw [hs₀] at h
  unfold prBad run
  have e : (fun st : τ × S => bad st.2) (P.plug orc s₀).init = false := hs₀
  rw [e]
  simp only [Bool.false_or] at h
  exact h

end Lift

end CatCrypt.Crypto.SquirrelLogic
