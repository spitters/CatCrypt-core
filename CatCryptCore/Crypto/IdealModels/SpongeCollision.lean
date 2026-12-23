/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.IdealModels.SpongePRF

/-!
# Collision and preimage resistance of the sponge in the ideal permutation model

The sponge hash of a nonempty message `M` over a permutation `π` of `R × C` is
`spongeOut π 0 M`: absorb the blocks from the zero state and return the rate part. The
adversary has forward and inverse access to a uniformly random permutation.

## Main definitions

* `crGame ℓ A` — the probability that `A` outputs two distinct messages of at most `ℓ`
  blocks with equal hash
* `preGame ℓ h A` — the probability that `A` outputs a message of at most `ℓ` blocks with
  hash `h`
* `crBound k q` — `(|R| q² + |C| (q(q+1)/2 + k q)) / (|R × C| - q)`

## Main results

* `crGame_le` — for an adversary asking at most `p` permutation queries,
  `crGame ℓ A true ≤ crBound 0 (p + 2ℓ)`
* `preGame_le` — for an adversary asking at most `p` permutation queries and every target
  `h`, `preGame ℓ h A true ≤ crBound 1 (p + ℓ)`

## Proof

The permutation is sampled lazily (`permOracle`). The oracle state also keeps a list `S`
of rooted states, starting with `0`: a fresh forward query at `x` with `x.2` the capacity
of a rooted state adds its answer to `S`. A flag is set when such an answer has the
capacity of a rooted state or of a recorded input, or the rate of a rooted state or of
a target, and when a fresh inverse query returns an input with the capacity of a rooted
state. Without the flag, rooted states have distinct capacities and rates, every recorded
input with a rooted capacity has a rooted answer, and no such input is answered by `0`
(`Inv`). Then two absorb walks from `0` recorded in the table that end in the same state
come from the same message (`walked_inj`), and a nonempty walk ends in a rooted nonzero
state. A fresh answer sets the flag with probability at most
`(|R| (2n + 1) + |C| (n + 1 + k)) / (|R × C| - n)` for a table of length `n`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.IdealModels.SpongeCollision

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.PRPPRF CatCrypt.Crypto.IdealModels
open CatCrypt.Crypto.IdealModels.Sponge
open scoped ENNReal

/-! ## Sticky flags -/

section Flag

variable {S D R α : Type}

/-- A run from a flagged state ends flagged when the oracle never clears the flag. -/
theorem run_flag_true (O : S × Bool → D → PMF (R × (S × Bool)))
    (hO : ∀ s d, ∀ z ∈ (O (s, true) d).support, z.2.2 = true) (A : OracleAdv D R α) (s : S) :
    ∀ z ∈ (OracleAdv.run O A (s, true)).support, z.2.2 = true :=
  OracleAdv.run_support_inv O (fun w => w.2 = true)
    (fun w d z hw hz => by obtain ⟨s, b⟩ := w; simp only at hw; subst hw; exact hO s d z hz)
    A (s, true) rfl

/-- **Flag probability of a run.** Let the oracle keep an invariant `K` of states, grow the
measure `len` by at most one per query, and set the flag from an unflagged
state `s` with probability at most `φ (len s)` for a monotone `φ`. Then an adversary asking
at most `n` queries from an unflagged state `s` ends flagged with probability at most
`∑ i < n, φ (len s + i)`. -/
theorem run_flag_le_sum (O : S × Bool → D → PMF (R × (S × Bool))) (K : S → Prop) (len : S → ℕ)
    (φ : ℕ → ℝ≥0∞) (hφ : Monotone φ)
    (hK : ∀ s b d, K s → ∀ z ∈ (O (s, b) d).support, K z.2.1 ∧ len z.2.1 ≤ len s + 1)
    (hstep : ∀ s d, K s → (O (s, false) d).toOuterMeasure {z | z.2.2 = true} ≤ φ (len s))
    (A : OracleAdv D R α) (n : ℕ) (hA : A.IsQueryBound n) (s : S) (hs : K s) :
    (OracleAdv.run O A (s, false)).toOuterMeasure {z | z.2.2 = true} ≤
      ∑ i ∈ Finset.range n, φ (len s + i) := by
  induction A generalizing n s with
  | ret a => simp [PMF.toOuterMeasure_pure_apply]
  | rand p k ih =>
    rw [OracleAdv.run_rand, PMF.toOuterMeasure_bind_apply]
    calc ∑' b, p b * (OracleAdv.run O (k b) (s, false)).toOuterMeasure {z | z.2.2 = true}
        ≤ ∑' b, p b * ∑ i ∈ Finset.range n, φ (len s + i) :=
          ENNReal.tsum_le_tsum fun b => by gcongr; exact ih b n (hA b) s hs
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | query d k ih =>
    cases n with
    | zero => exact hA.elim
    | succ n =>
    have hk : ∀ r, (k r).IsQueryBound n := hA
    set Bn := ∑ i ∈ Finset.range n, φ (len s + 1 + i)
    set F : Set (R × (S × Bool)) := {z | z.2.2 = true}
    rw [OracleAdv.run_query, PMF.toOuterMeasure_bind_apply]
    have hterm : ∀ z : R × (S × Bool), (O (s, false) d) z *
        (OracleAdv.run O (k z.1) z.2).toOuterMeasure {z | z.2.2 = true} ≤
        F.indicator (O (s, false) d) z + (O (s, false) d) z * Bn := by
      intro z
      by_cases hz : z ∈ (O (s, false) d).support
      · obtain ⟨r, s', b⟩ := z
        obtain ⟨hK', hlen⟩ := hK s false d hs _ hz
        cases b with
        | true =>
          have h1 : (OracleAdv.run O (k r) (s', true)).toOuterMeasure {z | z.2.2 = true} ≤ 1 :=
            (MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq
              ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _))
          rw [Set.indicator_of_mem (show (r, s', true) ∈ F from rfl)]
          calc _ ≤ (O (s, false) d) (r, s', true) * 1 := by gcongr
            _ ≤ _ := by rw [mul_one]; exact le_self_add
        | false =>
          rw [Set.indicator_of_notMem (show (r, s', false) ∉ F by simp [F]), zero_add]
          gcongr
          refine (ih r n (hk r) s' hK').trans (Finset.sum_le_sum fun i _ => hφ ?_)
          simp only at hlen
          omega
      · rw [PMF.mem_support_iff, not_not] at hz
        simp [hz]
    calc ∑' z, (O (s, false) d) z * (OracleAdv.run O (k z.1) z.2).toOuterMeasure _
        ≤ ∑' z, (F.indicator (O (s, false) d) z + (O (s, false) d) z * Bn) :=
          ENNReal.tsum_le_tsum hterm
      _ = (O (s, false) d).toOuterMeasure F + Bn := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
            PMF.toOuterMeasure_apply]
      _ ≤ φ (len s) + Bn := by gcongr; exact hstep s d hs
      _ = _ := by
          rw [Finset.sum_range_succ', add_zero, add_comm]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_right_comm, Nat.add_assoc]

end Flag

/-! ## Rooted states -/

section Rooted

variable {R C : Type} [AddCommGroup R] [AddCommGroup C] [DecidableEq R] [DecidableEq C]

/-- A table of recorded permutation pairs. -/
abbrev Tbl (R C : Type) := List ((R × C) × (R × C))

/-- The capacities of a list of states. -/
def capsOf (S : List (R × C)) : Finset C := (S.map Prod.snd).toFinset

/-- The rates of a list of states. -/
def ratesOf (S : List (R × C)) : Finset R := (S.map Prod.fst).toFinset

/-- The capacities of the recorded inputs. -/
def inputCaps (t : Tbl R C) : Finset C := (t.map fun p => p.1.2).toFinset

omit [AddCommGroup R] [AddCommGroup C] [DecidableEq R] in
theorem mem_capsOf {S : List (R × C)} {c : C} : c ∈ capsOf S ↔ ∃ s ∈ S, s.2 = c := by
  simp [capsOf]

omit [AddCommGroup R] [AddCommGroup C] [DecidableEq C] in
theorem mem_ratesOf {S : List (R × C)} {r : R} : r ∈ ratesOf S ↔ ∃ s ∈ S, s.1 = r := by
  simp [ratesOf]

omit [AddCommGroup R] [AddCommGroup C] [DecidableEq R] in
theorem mem_inputCaps {t : Tbl R C} {c : C} : c ∈ inputCaps t ↔ ∃ p ∈ t, p.1.2 = c := by
  simp [inputCaps]

/-- The rooted states after answering `q` with `a`: a fresh forward query at an input with
a rooted capacity adds its answer. -/
def rootStep (t : Tbl R C) (S : List (R × C)) : PermQuery (R × C) → R × C → List (R × C)
  | .fwd x, y => if (lk x t).isNone ∧ x.2 ∈ capsOf S then y :: S else S
  | .inv _, _ => S

/-- The flag condition for answering `q` with `a`. A fresh forward query at an input with
a rooted capacity flags an answer with the capacity of a rooted state or of a recorded
input, or with the rate of a rooted state or of a target. A fresh inverse query flags an
input with a rooted capacity. -/
def flagStep (tgt : Finset R) (t : Tbl R C) (S : List (R × C)) :
    PermQuery (R × C) → R × C → Bool
  | .fwd x, y => decide ((lk x t).isNone ∧ x.2 ∈ capsOf S ∧
      (y.2 ∈ capsOf S ∪ inputCaps t ∨ y.1 ∈ ratesOf S ∪ tgt))
  | .inv y, x => decide ((lk y (t.map Prod.swap)).isNone ∧ x.2 ∈ capsOf S)

/-- The invariant of unflagged states: rooted states include `0` and have distinct
capacities and rates, nonzero rooted states avoid the targets, a recorded input with a
rooted capacity has a rooted answer, and no such input is answered by `0`. -/
structure Inv (tgt : Finset R) (t : Tbl R C) (S : List (R × C)) : Prop where
  root : (0 : R × C) ∈ S
  cap_inj : ∀ s ∈ S, ∀ s' ∈ S, s.2 = s'.2 → s = s'
  rate_inj : ∀ s ∈ S, ∀ s' ∈ S, s.1 = s'.1 → s = s'
  tgt_ne : ∀ s ∈ S, s ≠ 0 → s.1 ∉ tgt
  closed : ∀ s ∈ S, ∀ p ∈ t, p.1.2 = s.2 → p.2 ∈ S
  no_zero : ∀ p ∈ t, p.2 = 0 → ∀ s ∈ S, p.1.2 ≠ s.2

/-- The absorb walk of `ms` from `s` is recorded in `t` and ends in `h`. -/
def Walked (t : Tbl R C) : R × C → List R → R × C → Prop
  | s, [], h => h = s
  | s, m :: ms, h => ∃ y, (s + (m, 0), y) ∈ t ∧ Walked t y ms h

omit [DecidableEq R] [DecidableEq C] in
theorem walked_mono {t t' : Tbl R C} (ht : ∀ p ∈ t, p ∈ t') {s : R × C} {ms : List R}
    {h : R × C} (hw : Walked t s ms h) : Walked t' s ms h := by
  induction ms generalizing s with
  | nil => exact hw
  | cons m ms ih =>
    obtain ⟨y, hy, hw⟩ := hw
    exact ⟨y, ht _ hy, ih hw⟩

omit [DecidableEq R] [DecidableEq C] in
theorem walked_mem {tgt : Finset R} {t : Tbl R C} {S : List (R × C)} (hI : Inv tgt t S)
    {s : R × C} (hs : s ∈ S) {ms : List R} {h : R × C} (hw : Walked t s ms h) : h ∈ S := by
  induction ms generalizing s with
  | nil => exact (show h = s from hw) ▸ hs
  | cons m ms ih =>
    obtain ⟨y, hy, hw⟩ := hw
    exact ih (hI.closed s hs _ hy (by simp)) hw

omit [DecidableEq R] [DecidableEq C] in
theorem walked_concat {t : Tbl R C} {s : R × C} {ms : List R} {m : R} {h : R × C}
    (hw : Walked t s (ms ++ [m]) h) : ∃ z, Walked t s ms z ∧ (z + (m, 0), h) ∈ t := by
  induction ms generalizing s with
  | nil =>
    obtain ⟨y, hy, rfl⟩ := hw
    exact ⟨s, rfl, hy⟩
  | cons m' ms ih =>
    obtain ⟨y, hy, hw⟩ := hw
    obtain ⟨z, hz, hp⟩ := ih hw
    exact ⟨z, ⟨y, hy, hz⟩, hp⟩

variable [Fintype R] [Fintype C]

/-- **Walks are injective.** In a table extending to a permutation and satisfying `Inv`,
two absorb walks from `0` ending in the same state absorb the same blocks. -/
theorem walked_inj {tgt : Finset R} {t : Tbl R C} {S : List (R × C)}
    (hK : (consistent t).Nonempty) (hI : Inv tgt t S) (ms : List R) :
    ∀ (ms' : List R) (h : R × C), Walked t 0 ms h → Walked t 0 ms' h → ms = ms' := by
  obtain ⟨π, hπ⟩ := hK
  have hout : ∀ x x' h, (x, h) ∈ t → (x', h) ∈ t → x = x' := fun x x' h hx hx' =>
    π.injective ((mem_consistent.mp hπ _ hx).trans (mem_consistent.mp hπ _ hx').symm)
  have hzero : ∀ (L : List R) (b : R), ¬ Walked t 0 (L ++ [b]) 0 := by
    intro L b hw
    obtain ⟨z, hz, hp⟩ := walked_concat hw
    exact hI.no_zero _ hp rfl z (walked_mem hI hI.root hz) (by simp)
  induction ms using List.reverseRecOn with
  | nil =>
    intro ms' h hw hw'
    rcases List.eq_nil_or_concat' ms' with rfl | ⟨L, b, rfl⟩
    · rfl
    · exact absurd ((show h = 0 from hw) ▸ hw') (hzero L b)
  | append_singleton L a ih =>
    intro ms' h hw hw'
    rcases List.eq_nil_or_concat' ms' with rfl | ⟨L', b, rfl⟩
    · exact absurd ((show h = 0 from hw') ▸ hw) (hzero L a)
    · obtain ⟨z, hz, hp⟩ := walked_concat hw
      obtain ⟨z', hz', hp'⟩ := walked_concat hw'
      have hx := hout _ _ _ hp hp'
      have hzz : z = z' := hI.cap_inj z (walked_mem hI hI.root hz) z'
        (walked_mem hI hI.root hz') (by simpa using congrArg Prod.snd hx)
      subst hzz
      have hab : a = b := by simpa using congrArg Prod.fst hx
      subst hab
      rw [ih L' z hz hz']

omit [DecidableEq R] [DecidableEq C] [Fintype R] [Fintype C] in
/-- A nonempty walk from `0` ends in a nonzero state. -/
theorem walked_ne_zero {tgt : Finset R} {t : Tbl R C} {S : List (R × C)} (hI : Inv tgt t S)
    (m : R) (ms : List R) {h : R × C} (hw : Walked t 0 (m :: ms) h) : h ≠ 0 := by
  rintro rfl
  rcases List.eq_nil_or_concat' ms with rfl | ⟨L, b, hL⟩
  · obtain ⟨y, hy, rfl⟩ := hw
    exact hI.no_zero _ hy rfl 0 hI.root (by simp)
  · rw [hL, ← List.cons_append] at hw
    obtain ⟨z, hz, hp⟩ := walked_concat hw
    exact hI.no_zero _ hp rfl z (walked_mem hI hI.root hz) (by simp)

end Rooted

/-! ## The lazy oracle with rooted states -/

theorem freshDist_toOuterMeasure_le {α : Type} [DecidableEq α] [Fintype α] [Nonempty α]
    (u E : Finset α) (hu : uᶜ.Nonempty) (n : ℕ) (hn : u.card ≤ n) :
    (freshDist u).toOuterMeasure (↑E) ≤
      (E.card : ℝ≥0∞) / ((Fintype.card α - n : ℕ) : ℝ≥0∞) := by
  rw [freshDist_eq_uniformOn, uniformOn_of_nonempty hu, PMF.toOuterMeasure_uniformFinset_apply]
  have key : ∀ inst : DecidablePred (· ∈ (↑E : Set α)),
      (@Finset.filter α (· ∈ (↑E : Set α)) inst uᶜ).card ≤ E.card := by
    intro inst
    refine Finset.card_le_card fun x hx => ?_
    rw [Finset.mem_filter] at hx
    exact hx.2
  refine ENNReal.div_le_div (Nat.cast_le.mpr (key _)) (Nat.cast_le.mpr ?_)
  rw [Finset.card_compl]
  omega

section Oracle

variable {R C : Type} [AddCommGroup R] [AddCommGroup C] [DecidableEq R] [DecidableEq C]
  [Fintype R] [Fintype C] [Nonempty R] [Nonempty C]

/-- The oracle state: the lazy permutation table and the rooted states. -/
abbrev CRState (R C : Type) := Tbl R C × List (R × C)

/-- The lazy ideal permutation, keeping the rooted states and the flag. -/
noncomputable def crOracle (tgt : Finset R) (w : CRState R C × Bool) (q : PermQuery (R × C)) :
    PMF ((R × C) × (CRState R C × Bool)) :=
  (permOracle w.1.1 q).map fun z =>
    (z.1, ((z.2, rootStep w.1.1 w.1.2 q z.1), w.2 || flagStep tgt w.1.1 w.1.2 q z.1))

omit [AddCommGroup R] [AddCommGroup C] in
theorem crOracle_map (tgt : Finset R) (w : CRState R C × Bool) (q : PermQuery (R × C)) :
    (crOracle tgt w q).map (Prod.map id fun w => w.1.1) = permOracle w.1.1 q := by
  rw [crOracle, PMF.map_comp]
  exact PMF.map_id _

omit [AddCommGroup R] [AddCommGroup C] in
theorem permOracle_fwd_some {t : Tbl R C} {x y : R × C} (h : lk x t = some y) :
    permOracle t (.fwd x) = PMF.pure (y, t) := by
  simp only [permOracle]
  unfold lk at h
  rw [h]

omit [AddCommGroup R] [AddCommGroup C] in
theorem permOracle_fwd_none {t : Tbl R C} {x : R × C} (h : lk x t = none) :
    permOracle t (.fwd x) = (freshDist (usedAnswers t)).map fun y => (y, (x, y) :: t) := by
  simp only [permOracle]
  unfold lk at h
  rw [h]

omit [AddCommGroup R] [AddCommGroup C] in
theorem permOracle_inv_some {t : Tbl R C} {x y : R × C} (h : lk y (t.map Prod.swap) = some x) :
    permOracle t (.inv y) = PMF.pure (x, t) := by
  simp only [permOracle]
  unfold lk at h
  rw [h]

omit [AddCommGroup R] [AddCommGroup C] in
theorem permOracle_inv_none {t : Tbl R C} {y : R × C} (h : lk y (t.map Prod.swap) = none) :
    permOracle t (.inv y) = (freshDist (domain t)).map fun x => (x, (x, y) :: t) := by
  simp only [permOracle]
  unfold lk at h
  rw [h]

omit [DecidableEq R] [Fintype R] [Fintype C] [Nonempty R] [Nonempty C] in
theorem inv_cons_of_not_mem {tgt : Finset R} {t : Tbl R C} {S : List (R × C)}
    (hI : Inv tgt t S) {x y : R × C} (hx : x.2 ∉ capsOf S) : Inv tgt ((x, y) :: t) S where
  root := hI.root
  cap_inj := hI.cap_inj
  rate_inj := hI.rate_inj
  tgt_ne := hI.tgt_ne
  closed s hs p hp hps := by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact absurd (mem_capsOf.mpr ⟨s, hs, hps.symm⟩) hx
    · exact hI.closed s hs p hp hps
  no_zero p hp hp0 s hs hps := by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hx (mem_capsOf.mpr ⟨s, hs, hps.symm⟩)
    · exact hI.no_zero p hp hp0 s hs hps

omit [Fintype R] [Fintype C] [Nonempty R] [Nonempty C] in
theorem inv_cons_root {tgt : Finset R} {t : Tbl R C} {S : List (R × C)} (hI : Inv tgt t S)
    {x y : R × C} (hy1 : y.2 ∉ capsOf S) (hy2 : y.2 ∉ inputCaps t) (hy3 : y.1 ∉ ratesOf S)
    (hy4 : y.1 ∉ tgt) : Inv tgt ((x, y) :: t) (y :: S) where
  root := List.mem_cons_of_mem _ hI.root
  cap_inj s hs s' hs' h := by
    rcases List.mem_cons.mp hs with e | hs <;> rcases List.mem_cons.mp hs' with e' | hs'
    · rw [e, e']
    · exact absurd (mem_capsOf.mpr ⟨s', hs', by rw [← h, e]⟩) hy1
    · exact absurd (mem_capsOf.mpr ⟨s, hs, by rw [h, e']⟩) hy1
    · exact hI.cap_inj s hs s' hs' h
  rate_inj s hs s' hs' h := by
    rcases List.mem_cons.mp hs with e | hs <;> rcases List.mem_cons.mp hs' with e' | hs'
    · rw [e, e']
    · exact absurd (mem_ratesOf.mpr ⟨s', hs', by rw [← h, e]⟩) hy3
    · exact absurd (mem_ratesOf.mpr ⟨s, hs, by rw [h, e']⟩) hy3
    · exact hI.rate_inj s hs s' hs' h
  tgt_ne s hs hs0 := by
    rcases List.mem_cons.mp hs with e | hs
    · rw [e]; exact hy4
    · exact hI.tgt_ne s hs hs0
  closed s hs p hp hps := by
    rcases List.mem_cons.mp hp with e | hp
    · rw [e]; exact List.mem_cons_self
    · rcases List.mem_cons.mp hs with e | hs
      · exact absurd (mem_inputCaps.mpr ⟨p, hp, by rw [hps, e]⟩) hy2
      · exact List.mem_cons_of_mem _ (hI.closed s hs p hp hps)
  no_zero p hp hp0 s hs hps := by
    rcases List.mem_cons.mp hp with e | hp
    · have hy0 : y = 0 := by rw [e] at hp0; exact hp0
      exact hy1 (mem_capsOf.mpr ⟨0, hI.root, by rw [hy0]⟩)
    · rcases List.mem_cons.mp hs with e | hs
      · exact hy2 (mem_inputCaps.mpr ⟨p, hp, by rw [hps, e]⟩)
      · exact hI.no_zero p hp hp0 s hs hps

/-- An unflagged transition from a state satisfying `Inv` reaches a state satisfying
`Inv`. -/
theorem crOracle_inv (tgt : Finset R) (w : CRState R C × Bool)
    (hI : w.2 = false → Inv tgt w.1.1 w.1.2) (q : PermQuery (R × C)) :
    ∀ z ∈ (crOracle tgt w q).support, z.2.2 = false → Inv tgt z.2.1.1 z.2.1.2 := by
  obtain ⟨⟨t, S⟩, b⟩ := w
  intro z hz hfl
  rw [crOracle, PMF.support_map] at hz
  obtain ⟨z0, hz0, rfl⟩ := hz
  simp only [Bool.or_eq_false_iff] at hfl
  obtain ⟨hb, hf⟩ := hfl
  have hI := hI hb
  cases q with
  | fwd x =>
    cases hl : lk x t with
    | some y =>
      rw [permOracle_fwd_some hl, PMF.support_pure, Set.mem_singleton_iff] at hz0
      subst hz0
      simpa [rootStep, hl] using hI
    | none =>
      rw [permOracle_fwd_none hl, PMF.support_map] at hz0
      obtain ⟨y, -, rfl⟩ := hz0
      have hf' : ¬(x.2 ∈ capsOf S ∧ (y.2 ∈ capsOf S ∪ inputCaps t ∨ y.1 ∈ ratesOf S ∪ tgt)) := by
        simpa [flagStep, hl] using hf
      by_cases hx : x.2 ∈ capsOf S
      · have hy : ¬(y.2 ∈ capsOf S ∪ inputCaps t ∨ y.1 ∈ ratesOf S ∪ tgt) := fun h => hf' ⟨hx, h⟩
        simp only [Finset.mem_union, not_or] at hy
        simp only [rootStep, hl, Option.isNone_none, true_and, ite_eq_left hx]
        exact inv_cons_root hI hy.1.1 hy.1.2 hy.2.1 hy.2.2
      · simp only [rootStep, hl, Option.isNone_none, true_and, ite_eq_right hx]
        exact inv_cons_of_not_mem hI hx
  | inv y =>
    cases hl : lk y (t.map Prod.swap) with
    | some x =>
      rw [permOracle_inv_some hl, PMF.support_pure, Set.mem_singleton_iff] at hz0
      subst hz0
      exact hI
    | none =>
      rw [permOracle_inv_none hl, PMF.support_map] at hz0
      obtain ⟨x, -, rfl⟩ := hz0
      have hx : x.2 ∉ capsOf S := by simpa [flagStep, hl] using hf
      exact inv_cons_of_not_mem hI hx

omit [AddCommGroup R] [AddCommGroup C] in
/-- Every transition keeps the table extendable to a permutation and at most one more rooted
state than table entries, and grows the table by at most one entry. -/
theorem crOracle_K (tgt : Finset R) (w : CRState R C × Bool)
    (hK : (consistent w.1.1).Nonempty ∧ w.1.2.length ≤ w.1.1.length + 1) (q : PermQuery (R × C)) :
    ∀ z ∈ (crOracle tgt w q).support,
      ((consistent z.2.1.1).Nonempty ∧ z.2.1.2.length ≤ z.2.1.1.length + 1) ∧
        z.2.1.1.length ≤ w.1.1.length + 1 := by
  obtain ⟨⟨t, S⟩, b⟩ := w
  intro z hz
  rw [crOracle, PMF.support_map] at hz
  obtain ⟨z0, hz0, rfl⟩ := hz
  have hcons := permOracle_reachable t q hK.1 z0 hz0
  refine ⟨⟨hcons, ?_⟩, ?_⟩ <;> simp only at hK ⊢
  · cases q with
    | fwd x =>
      cases hl : lk x t with
      | some y =>
        rw [permOracle_fwd_some hl, PMF.support_pure, Set.mem_singleton_iff] at hz0
        subst hz0
        simpa [rootStep, hl] using hK.2
      | none =>
        rw [permOracle_fwd_none hl, PMF.support_map] at hz0
        obtain ⟨y, -, rfl⟩ := hz0
        simp only [rootStep, hl, Option.isNone_none, true_and]
        split_ifs <;> simp <;> omega
    | inv y =>
      cases hl : lk y (t.map Prod.swap) with
      | some x =>
        rw [permOracle_inv_some hl, PMF.support_pure, Set.mem_singleton_iff] at hz0
        subst hz0
        exact hK.2
      | none =>
        rw [permOracle_inv_none hl, PMF.support_map] at hz0
        obtain ⟨x, -, rfl⟩ := hz0
        simp only [rootStep, List.length_cons]
        omega
  · cases q with
    | fwd x =>
      cases hl : lk x t with
      | some y =>
        rw [permOracle_fwd_some hl, PMF.support_pure, Set.mem_singleton_iff] at hz0
        subst hz0
        simp
      | none =>
        rw [permOracle_fwd_none hl, PMF.support_map] at hz0
        obtain ⟨y, -, rfl⟩ := hz0
        simp
    | inv y =>
      cases hl : lk y (t.map Prod.swap) with
      | some x =>
        rw [permOracle_inv_some hl, PMF.support_pure, Set.mem_singleton_iff] at hz0
        subst hz0
        simp
      | none =>
        rw [permOracle_inv_none hl, PMF.support_map] at hz0
        obtain ⟨x, -, rfl⟩ := hz0
        simp

omit [AddCommGroup R] [AddCommGroup C] [DecidableEq R] [DecidableEq C] [Nonempty R]
  [Nonempty C] in
/-- The flag probability of one query from a table of length `n`, for targets `tgt`:
`(|R| (2n + 1) + (n + 1 + |tgt|) |C|) / (|R × C| - n)`. -/
noncomputable def phi (tgt : Finset R) (n : ℕ) : ℝ≥0∞ :=
  ((Fintype.card R * (2 * n + 1) + (n + 1 + tgt.card) * Fintype.card C : ℕ) : ℝ≥0∞) /
    ((Fintype.card (R × C) - n : ℕ) : ℝ≥0∞)

omit [AddCommGroup R] [AddCommGroup C] [DecidableEq R] [DecidableEq C] [Nonempty R]
  [Nonempty C] in
theorem phi_mono (tgt : Finset R) : Monotone (phi (C := C) tgt) := fun a b hab =>
  ENNReal.div_le_div (Nat.cast_le.mpr (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
    (Nat.mul_le_mul_right _ (by omega)))) (Nat.cast_le.mpr (Nat.sub_le_sub_left hab _))

omit [AddCommGroup R] [AddCommGroup C] in
/-- **One query.** From an unflagged state, a query sets the flag with probability at most
`phi tgt |t|`. -/
theorem crOracle_flag_le (tgt : Finset R) (t : Tbl R C) (S : List (R × C))
    (hK : (consistent t).Nonempty ∧ S.length ≤ t.length + 1) (q : PermQuery (R × C)) :
    (crOracle tgt ((t, S), false) q).toOuterMeasure {z | z.2.2 = true} ≤
      phi (C := C) tgt t.length := by
  rw [crOracle, PMF.toOuterMeasure_map_apply]
  have hset : (fun z : (R × C) × Tbl R C =>
      (z.1, ((z.2, rootStep t S q z.1), false || flagStep tgt t S q z.1))) ⁻¹'
        {z | z.2.2 = true} = {z | flagStep tgt t S q z.1 = true} := by
    ext z; simp
  rw [hset]
  have hcS : (capsOf S).card ≤ t.length + 1 :=
    (List.toFinset_card_le _).trans (by simpa using hK.2)
  have hrS : (ratesOf S).card ≤ t.length + 1 :=
    (List.toFinset_card_le _).trans (by simpa using hK.2)
  have hiT : (inputCaps t).card ≤ t.length := (List.toFinset_card_le _).trans (by simp)
  cases q with
  | fwd x =>
    cases hl : lk x t with
    | some y =>
      rw [permOracle_fwd_some hl, PMF.toOuterMeasure_pure_apply]
      simp [flagStep, hl]
    | none =>
      rw [permOracle_fwd_none hl, PMF.toOuterMeasure_map_apply]
      set E : Finset (R × C) :=
        Finset.univ ×ˢ (capsOf S ∪ inputCaps t) ∪ (ratesOf S ∪ tgt) ×ˢ Finset.univ with hE
      have hu : (usedAnswers t)ᶜ.Nonempty :=
        usedAnswers_compl_nonempty hK.1 (lookup_eq_none_not_mem_domain hl)
      have hsub : (fun y => (y, (x, y) :: t)) ⁻¹' {z | flagStep tgt t S (.fwd x) z.1 = true} ⊆
          (↑E : Set (R × C)) := by
        intro y hy
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, flagStep, hl, Option.isNone_none,
          true_and, decide_eq_true_eq] at hy
        simp only [hE, Finset.coe_union, Finset.coe_product, Set.mem_union, Set.mem_prod,
          Finset.coe_univ, Set.mem_univ, true_and, and_true, Finset.mem_coe]
        simpa using hy.2
      refine (MeasureTheory.measure_mono hsub).trans ((freshDist_toOuterMeasure_le _ E hu
        t.length (card_usedAnswers_le t)).trans (ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _))
      calc E.card ≤ (Finset.univ ×ˢ (capsOf S ∪ inputCaps t)).card +
            ((ratesOf S ∪ tgt) ×ˢ (Finset.univ : Finset C)).card := Finset.card_union_le _ _
        _ = Fintype.card R * (capsOf S ∪ inputCaps t).card +
            (ratesOf S ∪ tgt).card * Fintype.card C := by
          rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ]
        _ ≤ Fintype.card R * (2 * t.length + 1) + (t.length + 1 + tgt.card) * Fintype.card C := by
          gcongr
          · exact (Finset.card_union_le _ _).trans (by omega)
          · exact (Finset.card_union_le _ _).trans (by omega)
  | inv y =>
    cases hl : lk y (t.map Prod.swap) with
    | some x =>
      rw [permOracle_inv_some hl, PMF.toOuterMeasure_pure_apply]
      simp [flagStep, hl]
    | none =>
      rw [permOracle_inv_none hl, PMF.toOuterMeasure_map_apply]
      set E : Finset (R × C) := Finset.univ ×ˢ capsOf S with hE
      have hu : (domain t)ᶜ.Nonempty :=
        domain_compl_nonempty hK.1 (lookup_swap_eq_none_not_mem_usedAnswers hl)
      have hdom : (domain t).card ≤ t.length := (List.toFinset_card_le _).trans (by simp)
      have hsub : (fun x => (x, (x, y) :: t)) ⁻¹' {z | flagStep tgt t S (.inv y) z.1 = true} ⊆
          (↑E : Set (R × C)) := by
        intro x hx
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, flagStep, hl, Option.isNone_none,
          true_and, decide_eq_true_eq] at hx
        simp [hE, hx]
      refine (MeasureTheory.measure_mono hsub).trans ((freshDist_toOuterMeasure_le _ E hu
        t.length hdom).trans (ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _))
      rw [hE, Finset.card_product, Finset.card_univ]
      calc Fintype.card R * (capsOf S).card ≤ Fintype.card R * (2 * t.length + 1) := by
            gcongr; omega
        _ ≤ _ := Nat.le_add_right _ _

/-- The flag probability of a run of at most `n` queries from the initial state. -/
theorem run_crOracle_flag_le {α : Type} (tgt : Finset R)
    (A : OracleAdv (PermQuery (R × C)) (R × C) α) (n : ℕ) (hA : A.IsQueryBound n) :
    (OracleAdv.run (crOracle tgt) A (([], [0]), false)).toOuterMeasure {z | z.2.2 = true} ≤
      ∑ i ∈ Finset.range n, phi (C := C) tgt i := by
  have h := run_flag_le_sum (crOracle tgt)
    (fun w : CRState R C => (consistent w.1).Nonempty ∧ w.2.length ≤ w.1.length + 1)
    (fun w => w.1.length) (phi tgt) (phi_mono tgt)
    (fun w b q hw z hz => crOracle_K tgt (w, b) hw q z hz)
    (fun w q hw => crOracle_flag_le tgt w.1 w.2 hw q) A n hA ([], [0])
    ⟨by rw [consistent_nil]; exact Finset.univ_nonempty, by simp⟩
  simpa using h

omit [AddCommGroup R] [AddCommGroup C] [DecidableEq R] [DecidableEq C] [Nonempty R]
  [Nonempty C] in
/-- `(|R| q² + |C| (q(q+1)/2 + k q)) / (|R × C| - q)`. -/
noncomputable def crBound (k q : ℕ) : ℝ≥0∞ :=
  ((Fintype.card R * (q * q) + Fintype.card C * (q * (q + 1) / 2 + q * k) : ℕ) : ℝ≥0∞) /
    ((Fintype.card (R × C) - q : ℕ) : ℝ≥0∞)

omit [AddCommGroup R] [AddCommGroup C] [DecidableEq R] [DecidableEq C] [Nonempty R]
  [Nonempty C] in
theorem sum_phi_le (tgt : Finset R) (q : ℕ) :
    ∑ i ∈ Finset.range q, phi (C := C) tgt i ≤ crBound (R := R) (C := C) tgt.card q := by
  have hnum : ∑ i ∈ Finset.range q,
      (Fintype.card R * (2 * i + 1) + (i + 1 + tgt.card) * Fintype.card C) =
      Fintype.card R * (q * q) + Fintype.card C * (q * (q + 1) / 2 + q * tgt.card) := by
    have h1 : ∑ i ∈ Finset.range q, (2 * i + 1) = q * q := by
      induction q with
      | zero => rfl
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    have h2 := sum_range_add_one q
    rw [Finset.sum_add_distrib (f := fun i => Fintype.card R * (2 * i + 1))
      (g := fun i => (i + 1 + tgt.card) * Fintype.card C), ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_add_distrib (f := fun i => i + 1) (g := fun _ => tgt.card),
      Finset.sum_const, Finset.card_range, smul_eq_mul, h1, h2]
    ring
  calc ∑ i ∈ Finset.range q, phi (C := C) tgt i
      ≤ ∑ i ∈ Finset.range q,
          ((Fintype.card R * (2 * i + 1) + (i + 1 + tgt.card) * Fintype.card C : ℕ) : ℝ≥0∞) /
            ((Fintype.card (R × C) - q : ℕ) : ℝ≥0∞) :=
        Finset.sum_le_sum fun i hi => ENNReal.div_le_div_left (Nat.cast_le.mpr
          (Nat.sub_le_sub_left (Finset.mem_range.mp hi).le _)) _
    _ = crBound tgt.card q := by
        simp only [crBound, ENNReal.div_eq_inv_mul, ← Finset.mul_sum]
        rw [← hnum, Nat.cast_sum]

end Oracle

/-! ## Absorb walks as permutation queries -/

section Walk

variable {R C : Type} [AddCommGroup R] [AddCommGroup C]

/-- The absorb walk of `ms` from `s` as forward permutation queries, returning the final
state. -/
def evalWalk : R × C → List R → OracleAdv (PermQuery (R × C)) (R × C) (R × C)
  | s, [] => .ret s
  | s, m :: ms => .query (.fwd (s + (m, 0))) fun y => evalWalk y ms

theorem isQueryBound_evalWalk (s : R × C) (ms : List R) : (evalWalk s ms).IsQueryBound ms.length := by
  induction ms generalizing s with
  | nil => trivial
  | cons m ms ih => exact fun y => ih y

theorem run_evalWalk_eager (π : Equiv.Perm (R × C)) (s : R × C) (ms : List R) :
    OracleAdv.run (eagerOracle permAnswer π) (evalWalk s ms) () = PMF.pure (spongeState π s ms, ()) := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    simp only [evalWalk, OracleAdv.run_query, eagerOracle, PMF.pure_bind, spongeState, permAnswer]
    exact ih _

variable [DecidableEq R] [DecidableEq C] [Fintype R] [Fintype C] [Nonempty R] [Nonempty C]

/-- A walk against `crOracle` records its pairs, keeps the table and the flag, and ends in
the state it reaches. -/
theorem run_crOracle_evalWalk (tgt : Finset R) (s : R × C) (ms : List R) (w : CRState R C × Bool) :
    ∀ z ∈ (OracleAdv.run (crOracle tgt) (evalWalk s ms) w).support,
      (∀ p ∈ w.1.1, p ∈ z.2.1.1) ∧ Walked z.2.1.1 s ms z.1 ∧ (w.2 = true → z.2.2 = true) := by
  induction ms generalizing s w with
  | nil =>
    intro z hz
    simp only [evalWalk, OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨fun p hp => hp, rfl, id⟩
  | cons m ms ih =>
    intro z hz
    simp only [evalWalk, OracleAdv.run_query, PMF.mem_support_bind_iff] at hz
    obtain ⟨z0, hz0, hz⟩ := hz
    obtain ⟨hsub, hwalk, hfl⟩ := ih z0.1 z0.2 z hz
    rw [crOracle, PMF.support_map] at hz0
    obtain ⟨z1, hz1, rfl⟩ := hz0
    have hmem := mem_permOracle_support w.1.1 (.fwd (s + (m, 0))) z1 hz1
    refine ⟨fun p hp => hsub p ((hmem p).mpr (List.mem_cons_of_mem _ hp)),
      ⟨z1.1, hsub _ ((hmem _).mpr List.mem_cons_self), hwalk⟩, fun hw => hfl ?_⟩
    simp [hw]

/-- The invariant `Inv` holds at every unflagged state of every run from a state where
it holds when unflagged. -/
theorem run_crOracle_inv {α : Type} (tgt : Finset R) (A : OracleAdv (PermQuery (R × C)) (R × C) α)
    (w : CRState R C × Bool) (hw : w.2 = false → Inv tgt w.1.1 w.1.2)
    (hK : (consistent w.1.1).Nonempty ∧ w.1.2.length ≤ w.1.1.length + 1) :
    ∀ z ∈ (OracleAdv.run (crOracle tgt) A w).support,
      (z.2.2 = false → Inv tgt z.2.1.1 z.2.1.2) ∧
        ((consistent z.2.1.1).Nonempty ∧ z.2.1.2.length ≤ z.2.1.1.length + 1) :=
  OracleAdv.run_support_inv (crOracle tgt)
    (fun w => (w.2 = false → Inv tgt w.1.1 w.1.2) ∧
      ((consistent w.1.1).Nonempty ∧ w.1.2.length ≤ w.1.1.length + 1))
    (fun w q z hw hz => ⟨crOracle_inv tgt w hw.1 q z hz, (crOracle_K tgt w hw.2 q z hz).1⟩)
    A w ⟨hw, hK⟩

omit [AddCommGroup R] [AddCommGroup C] [DecidableEq R] [DecidableEq C] [Fintype R] [Fintype C]
  [Nonempty R] [Nonempty C] in
theorem inv_init (tgt : Finset R) [AddCommGroup R] [AddCommGroup C] :
    Inv tgt ([] : Tbl R C) [0] where
  root := List.mem_singleton_self _
  cap_inj s hs s' hs' _ := by simp_all
  rate_inj s hs s' hs' _ := by simp_all
  tgt_ne s hs hs0 := by simp_all
  closed _ _ p hp := by simp at hp
  no_zero p hp := by simp at hp

end Walk

/-! ## Collision resistance -/

section Games

variable {R C : Type} [AddCommGroup R] [AddCommGroup C] [DecidableEq R] [DecidableEq C]
  [Fintype R] [Fintype C] [Nonempty R] [Nonempty C]

/-- The collision game: the probability that `A`, with forward and inverse access to a
uniform permutation `π`, outputs distinct messages of at most `ℓ` blocks with equal sponge
hash over `π`. -/
noncomputable def crGame (ℓ : ℕ)
    (A : OracleAdv (PermQuery (R × C)) (R × C) ((R × List R) × (R × List R))) : PMF Bool :=
  (PMF.uniformFintype (Equiv.Perm (R × C))).bind fun π =>
    (OracleAdv.run (eagerOracle permAnswer π) A ()).map fun x =>
      decide (x.1.1 ≠ x.1.2 ∧ msgCost x.1.1 ≤ ℓ ∧ msgCost x.1.2 ≤ ℓ ∧
        spongeOut π 0 x.1.1 = spongeOut π 0 x.1.2)

/-- `A` followed by the absorb walks of its two messages, returning whether they collide. -/
def crAdv (ℓ : ℕ) (A : OracleAdv (PermQuery (R × C)) (R × C) ((R × List R) × (R × List R))) :
    OracleAdv (PermQuery (R × C)) (R × C) Bool :=
  A.bind fun MM =>
    if msgCost MM.1 ≤ ℓ ∧ msgCost MM.2 ≤ ℓ then
      (evalWalk 0 (MM.1.1 :: MM.1.2)).bind fun h =>
        (evalWalk 0 (MM.2.1 :: MM.2.2)).bind fun h' => .ret (decide (MM.1 ≠ MM.2 ∧ h.1 = h'.1))
    else .ret false

omit [DecidableEq C] [Fintype R] [Fintype C] [Nonempty R] [Nonempty C] in
theorem isQueryBound_crAdv (ℓ : ℕ)
    (A : OracleAdv (PermQuery (R × C)) (R × C) ((R × List R) × (R × List R))) (p : ℕ)
    (hA : A.IsQueryBound p) : (crAdv ℓ A).IsQueryBound (p + 2 * ℓ) := by
  refine OracleAdv.isQueryBound_bind hA fun MM => ?_
  split_ifs with hc
  · refine (OracleAdv.isQueryBound_bind (m := ℓ) (n := ℓ)
      ((isQueryBound_evalWalk (0 : R × C) (MM.1.1 :: MM.1.2)).mono hc.1) fun h => ?_).mono
        (by omega)
    exact (OracleAdv.isQueryBound_bind (m := ℓ) (n := 0)
      (f := fun h' => OracleAdv.ret (decide (MM.1 ≠ MM.2 ∧ h.1 = h'.1)))
      ((isQueryBound_evalWalk (0 : R × C) (MM.2.1 :: MM.2.2)).mono hc.2) fun _ => trivial).mono
        (le_of_eq (Nat.add_zero ℓ))
  · trivial

omit [DecidableEq C] [Fintype R] [Fintype C] [Nonempty R] [Nonempty C] in
theorem run_crAdv_eager (ℓ : ℕ) (π : Equiv.Perm (R × C))
    (A : OracleAdv (PermQuery (R × C)) (R × C) ((R × List R) × (R × List R))) :
    (OracleAdv.run (eagerOracle permAnswer π) (crAdv ℓ A) ()).map Prod.fst =
      (OracleAdv.run (eagerOracle permAnswer π) A ()).map fun x =>
        decide (x.1.1 ≠ x.1.2 ∧ msgCost x.1.1 ≤ ℓ ∧ msgCost x.1.2 ≤ ℓ ∧
          spongeOut π 0 x.1.1 = spongeOut π 0 x.1.2) := by
  rw [crAdv, OracleAdv.run_bind, PMF.map_bind, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun x => ?_)
  obtain ⟨MM, ⟨⟩⟩ := x
  simp only [Function.comp_apply]
  split_ifs with hc
  · simp only [OracleAdv.run_bind, run_evalWalk_eager, PMF.pure_bind, OracleAdv.run_ret,
      PMF.pure_map, spongeOut]
    congr 1
    simp [hc]
  · simp only [OracleAdv.run_ret, PMF.pure_map]
    congr 1
    exact (decide_eq_false fun h => hc ⟨h.2.1, h.2.2.1⟩).symm

omit [AddCommGroup C] [DecidableEq R] [DecidableEq C] [Fintype R] [Fintype C] [Nonempty R]
  [Nonempty C] [AddCommGroup R] in
theorem prod_cons_injective {M M' : R × List R} (h : M.1 :: M.2 = M'.1 :: M'.2) : M = M' := by
  simp only [List.cons.injEq] at h
  exact Prod.ext h.1 h.2

/-- **Collision resistance of the sponge in the ideal permutation model.** For every
adversary asking at most `p` forward or inverse permutation queries and every `ℓ`, the
probability of outputting two distinct messages of at most `ℓ` blocks with equal hash is at
most `(|R| q² + |C| q(q+1)/2) / (|R × C| - q)` for `q = p + 2ℓ`. -/
theorem crGame_le (ℓ : ℕ)
    (A : OracleAdv (PermQuery (R × C)) (R × C) ((R × List R) × (R × List R))) (p : ℕ)
    (hA : A.IsQueryBound p) :
    crGame ℓ A true ≤ crBound (R := R) (C := C) 0 (p + 2 * ℓ) := by
  have hgame : crGame ℓ A =
      (OracleAdv.run (crOracle (∅ : Finset R)) (crAdv ℓ A) (([], [0]), false)).map Prod.fst := by
    have h1 : crGame ℓ A = (OracleAdv.run permOracle (crAdv ℓ A) []).map Prod.fst := by
      rw [run_permOracle_eq_eager, crGame]
      exact congrArg _ (funext fun π => (run_crAdv_eager ℓ π A).symm)
    have h2 : (OracleAdv.run (crOracle (∅ : Finset R)) (crAdv ℓ A) (([], [0]), false)).map
        (Prod.map id fun w => w.1.1) = OracleAdv.run permOracle (crAdv ℓ A) [] :=
      OracleAdv.run_map_state _ _ _ (crOracle_map ∅) _ _
    rw [h1, ← h2, PMF.map_comp]
    rfl
  have hwin : ∀ z ∈ (OracleAdv.run (crOracle (∅ : Finset R)) (crAdv ℓ A)
      (([], [0]), false)).support, z.1 = true → z.2.2 = true := by
    intro z hz hz1
    by_contra hfl
    rw [Bool.not_eq_true] at hfl
    rw [crAdv, OracleAdv.run_bind, PMF.mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have hy0 := run_crOracle_inv ∅ A (([], [0]), false) (fun _ => inv_init ∅)
      ⟨by rw [consistent_nil]; exact Finset.univ_nonempty, by simp⟩ y hy
    split_ifs at hz with hc
    · rw [OracleAdv.run_bind, PMF.mem_support_bind_iff] at hz
      obtain ⟨y1, hy1, hz⟩ := hz
      rw [OracleAdv.run_bind, PMF.mem_support_bind_iff] at hz
      obtain ⟨y2, hy2, hz⟩ := hz
      simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      obtain ⟨hsub1, hwalk1, hfl1⟩ := run_crOracle_evalWalk ∅ 0 _ y.2 y1 hy1
      obtain ⟨hsub2, hwalk2, hfl2⟩ := run_crOracle_evalWalk ∅ 0 _ y1.2 y2 hy2
      have hy1inv := run_crOracle_inv ∅ _ y.2 hy0.1 hy0.2 y1 hy1
      have hy2inv := run_crOracle_inv ∅ _ y1.2 hy1inv.1 hy1inv.2 y2 hy2
      have hI := hy2inv.1 hfl
      have hK := hy2inv.2.1
      simp only [decide_eq_true_eq] at hz1
      have hw1 := walked_mono hsub2 hwalk1
      have hm1 := walked_mem hI hI.root hw1
      have hm2 := walked_mem hI hI.root hwalk2
      have heq := hI.rate_inj _ hm1 _ hm2 hz1.2
      rw [heq] at hw1
      exact hz1.1 (prod_cons_injective (walked_inj hK hI _ _ _ hw1 hwalk2))
    · simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp at hz1
  rw [hgame, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  refine (PMF.toOuterMeasure_mono _ (t := {z : Bool × (CRState R C × Bool) | z.2.2 = true})
    fun z hz => hwin z hz.2 hz.1).trans
    ((run_crOracle_flag_le ∅ (crAdv ℓ A) _ (isQueryBound_crAdv ℓ A p hA)).trans ?_)
  simpa using sum_phi_le (R := R) (C := C) ∅ (p + 2 * ℓ)

/-! ## Preimage resistance -/

/-- The preimage game: the probability that `A`, with forward and inverse access to a
uniform permutation `π`, outputs a message of at most `ℓ` blocks with sponge hash `h`. -/
noncomputable def preGame (ℓ : ℕ) (h : R)
    (A : OracleAdv (PermQuery (R × C)) (R × C) (R × List R)) : PMF Bool :=
  (PMF.uniformFintype (Equiv.Perm (R × C))).bind fun π =>
    (OracleAdv.run (eagerOracle permAnswer π) A ()).map fun x =>
      decide (msgCost x.1 ≤ ℓ ∧ spongeOut π 0 x.1 = h)

/-- `A` followed by the absorb walk of its message, returning whether it hits `h`. -/
def preAdv (ℓ : ℕ) (h : R) (A : OracleAdv (PermQuery (R × C)) (R × C) (R × List R)) :
    OracleAdv (PermQuery (R × C)) (R × C) Bool :=
  A.bind fun M =>
    if msgCost M ≤ ℓ then (evalWalk 0 (M.1 :: M.2)).bind fun s => .ret (decide (s.1 = h))
    else .ret false

/-- **Preimage resistance of the sponge in the ideal permutation model.** For every
adversary asking at most `p` forward or inverse permutation queries, every `ℓ` and every
target `h`, the probability of outputting a message of at most `ℓ` blocks with hash `h` is
at most `(|R| q² + |C| (q(q+1)/2 + q)) / (|R × C| - q)` for `q = p + ℓ`. -/
theorem preGame_le (ℓ : ℕ) (h : R) (A : OracleAdv (PermQuery (R × C)) (R × C) (R × List R))
    (p : ℕ) (hA : A.IsQueryBound p) :
    preGame ℓ h A true ≤ crBound (R := R) (C := C) 1 (p + ℓ) := by
  have hq : (preAdv ℓ h A).IsQueryBound (p + ℓ) := by
    refine OracleAdv.isQueryBound_bind (m := p) (n := ℓ) hA fun M => ?_
    split_ifs with hc
    · exact (OracleAdv.isQueryBound_bind (m := ℓ) (n := 0)
        (f := fun s => OracleAdv.ret (decide (s.1 = h)))
        ((isQueryBound_evalWalk (0 : R × C) (M.1 :: M.2)).mono hc) fun _ => trivial).mono
          (le_of_eq (Nat.add_zero ℓ))
    · trivial
  have hgame : preGame ℓ h A =
      (OracleAdv.run (crOracle {h}) (preAdv ℓ h A) (([], [0]), false)).map Prod.fst := by
    have h1 : preGame ℓ h A = (OracleAdv.run permOracle (preAdv ℓ h A) []).map Prod.fst := by
      rw [run_permOracle_eq_eager, preGame]
      refine congrArg _ (funext fun π => ?_)
      rw [preAdv, OracleAdv.run_bind, PMF.map_bind, ← PMF.bind_pure_comp]
      refine congrArg _ (funext fun x => ?_)
      obtain ⟨M, ⟨⟩⟩ := x
      simp only [Function.comp_apply]
      split_ifs with hc
      · simp only [OracleAdv.run_bind, run_evalWalk_eager, PMF.pure_bind, OracleAdv.run_ret,
          PMF.pure_map, spongeOut]
        congr 1
        simp [hc]
      · simp only [OracleAdv.run_ret, PMF.pure_map]
        congr 1
        simp [hc]
    have h2 : (OracleAdv.run (crOracle {h}) (preAdv ℓ h A) (([], [0]), false)).map
        (Prod.map id fun w => w.1.1) = OracleAdv.run permOracle (preAdv ℓ h A) [] :=
      OracleAdv.run_map_state _ _ _ (crOracle_map {h}) _ _
    rw [h1, ← h2, PMF.map_comp]
    rfl
  have hwin : ∀ z ∈ (OracleAdv.run (crOracle {h}) (preAdv ℓ h A) (([], [0]), false)).support,
      z.1 = true → z.2.2 = true := by
    intro z hz hz1
    by_contra hfl
    rw [Bool.not_eq_true] at hfl
    rw [preAdv, OracleAdv.run_bind, PMF.mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    have hy0 := run_crOracle_inv {h} A (([], [0]), false) (fun _ => inv_init {h})
      ⟨by rw [consistent_nil]; exact Finset.univ_nonempty, by simp⟩ y hy
    split_ifs at hz with hc
    · rw [OracleAdv.run_bind, PMF.mem_support_bind_iff] at hz
      obtain ⟨y1, hy1, hz⟩ := hz
      simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      obtain ⟨-, hwalk1, -⟩ := run_crOracle_evalWalk {h} 0 _ y.2 y1 hy1
      have hy1inv := run_crOracle_inv {h} _ y.2 hy0.1 hy0.2 y1 hy1
      have hI := hy1inv.1 hfl
      simp only [decide_eq_true_eq] at hz1
      exact hI.tgt_ne _ (walked_mem hI hI.root hwalk1) (walked_ne_zero hI _ _ hwalk1)
        (by simp [hz1])
    · simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp at hz1
  rw [hgame, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  refine (PMF.toOuterMeasure_mono _ (t := {z : Bool × (CRState R C × Bool) | z.2.2 = true})
    fun z hz => hwin z hz.2 hz.1).trans ((run_crOracle_flag_le {h} (preAdv ℓ h A) _ hq).trans ?_)
  simpa using sum_phi_le (R := R) (C := C) {h} (p + ℓ)

end Games

end CatCrypt.Crypto.IdealModels.SpongeCollision
