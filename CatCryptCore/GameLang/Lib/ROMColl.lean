/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.ROM
public import CatCryptCore.ForMathlib.PMFUniformMem

/-!
# CryptoVerif's `rom` with collision tests

The random oracle of `ROM.lean` (CryptoVerif's equivalence `rom(hash)`) at grades with collision
tests. The left side answers `O(x)` by `hk x`, `Oeq(x, X)` by `X = hk x` and `Ocoll(y, z)` by
`hk y = hk z`, for `hk` a uniform function from messages to `D` (`romGameL`). The right side
starts from the empty table and answers `O(x)` by the answer recorded for `x`, or a fresh uniform
draw recorded for `x`, `Oeq(x, X)` by the comparison of `X` with the recorded answer (`false`
without one), and `Ocoll(y, z)` by `y = z` (`romGameR`).

## The bound

At a grade with `q_O` hash queries, `q_eq` comparisons and `q_coll` collision tests the advantage
is at most `(q_eq + q_coll + q_O (q_O - 1) / 2) / |D|` (`romCollBound`). As in `ROM.lean`, the
right side is the uniform function `f` answering through the set of messages queried at `O`, and
the two sides differ only at a hit: a comparison `Oeq(x, f x)` at a message `x` not yet queried at
`O`, or a collision test `Ocoll(y, z)` at distinct messages with `f y = f z` (`romCollHit`).
The hit is bounded in the lazily sampled view, with the answers of `O` recorded in a table:

* while the recorded answers are distinct, a comparison at a message without a record and a
  collision test at two distinct messages, one of them without a record, each hit with
  probability at most `1 / |D|`, and a collision test at two recorded messages does not hit;
* the `j`-th fresh answer of `O` equals one of the `j - 1` answers recorded before it with
  probability at most `(j - 1) / |D|`; summed over the `q_O` fresh answers this is the birthday
  term `q_O (q_O - 1) / (2 |D|)`, which bounds the probability that the recorded answers are not
  distinct.

The birthday term is needed: an adversary that asks `O` at all messages and then `Ocoll` at two
messages with equal answers distinguishes the sides with the probability that the answers
collide.

The sides as side packages are those of `ROM.lean` (`romPkgL`, `romPkgR`), whose replications
accept as the shallow games at every grade, and `romCollEquiv` and `romCollEquivTyped` are the
equivalences of side packages with the bound `romCollBound`.

## Main definitions

* `romHashCost` — the cost of a hash query.
* `romCollHit`, `romCollFlagOrc`, `romCollFlagPr` — the hit with collision tests and the flag
  that records it.
* `romCollFlagE`, `RomTabInj`, `romTabVals` — the expected flag over the functions that extend a
  table, tables with distinct answers, and the answers of a table.
* `romCollBound` — the bound at a grade.
* `romCollEquiv`, `romCollEquivTyped` — `rom` with collision tests as an equivalence of side
  packages, against every adversary and against typed adversaries.

## Main results

* `romCollAcc_le` — for each function, the two sides accept within the probability of a hit.
* `romCollHit_le` — the probability of a hit of a collision test over a table with distinct
  answers.
* `romCollFlagE_le` — the expected flag from a table with distinct answers.
* `romColl_adv_le` — the advantage between the shallow games with collision tests.
* `romCollEquiv_adv_le_of_safeQ`, `romCollEquiv_adv_le` — the bound for the side packages.

## References

* B. Blanchet, CryptoVerif, the library macro `ROM_hash_large` and its equivalence `rom(hash)`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.CryptoVerifLogic.Deep
open CatCrypt.Crypto.PKE.FOTransformT (extDist extDist_empty complete)
open scoped ENNReal

/-! ## The shallow games with collision tests -/

section Shallow

variable {M D : Type} [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D] [Nonempty D]

/-- The cost of a hash query. -/
def romHashCost : RomQ M D → ℕ
  | .hash _ => 1
  | _ => 0

/-- A hit with collision tests: a comparison `Oeq(x, f x)` at a message `x` outside the queried
set `R`, or a collision test `Ocoll(y, z)` at distinct messages with `f y = f z`. -/
def romCollHit (f : M → D) (R : M → Bool) : RomQ M D → Bool
  | .eq x X => !R x && decide (X = f x)
  | .coll y z => !decide (y = z) && decide (f y = f z)
  | .hash _ => false

/-- The right side of `rom` through the queried set, with a flag set by a hit with collision
tests. -/
def romCollFlagOrc (f : M → D) (st : (M → Bool) × Bool) (d : RomQ M D) :
    PMF (RomA D × ((M → Bool) × Bool)) :=
  PMF.pure (romAnsE f st.1 d, (romNext st.1 d, st.2 || romCollHit f st.1 d))

/-- The probability that the flag of a hit with collision tests is set in a run from the queried
set `R`, from the flag `fl`. -/
def romCollFlagPr (f : M → D) (B : OracleAdv (RomQ M D) (RomA D) Bool) (R : M → Bool)
    (fl : Bool) : ℝ≥0∞ :=
  (OracleAdv.run (romCollFlagOrc f) B (R, fl)).map (fun r => r.2.2) true

omit [Fintype M] [Fintype D] [Nonempty D] in
/-- A set flag stays set. -/
theorem romCollFlagPr_true (f : M → D) (B : OracleAdv (RomQ M D) (RomA D) Bool)
    (R : M → Bool) : romCollFlagPr f B R true = 1 := by
  induction B generalizing R with
  | ret _ => simp [romCollFlagPr, PMF.pure_map]
  | rand p k ih =>
    simp only [romCollFlagPr, OracleAdv.run_rand, PMF.map_bind, PMF.bind_apply] at ih ⊢
    simp only [ih, mul_one, PMF.tsum_coe]
  | query d k ih =>
    simp only [romCollFlagPr, OracleAdv.run_query, romCollFlagOrc, Bool.true_or,
      PMF.pure_bind] at ih ⊢
    exact ih _ _

omit [Fintype M] [Fintype D] [Nonempty D] in
/-- The flag after a query. -/
theorem romCollFlagPr_query (f : M → D) (d : RomQ M D)
    (k : RomA D → OracleAdv (RomQ M D) (RomA D) Bool) (R : M → Bool) (fl : Bool) :
    romCollFlagPr f (.query d k) R fl =
      romCollFlagPr f (k (romAnsE f R d)) (romNext R d) (fl || romCollHit f R d) := by
  simp [romCollFlagPr, OracleAdv.run_query, romCollFlagOrc, PMF.pure_bind]

omit [Fintype M] [Fintype D] [Nonempty D] in
/-- **Up to the first hit, with collision tests.** For each function `f`, the left side and the
right side through the queried set accept within the probability of a hit of each other. -/
theorem romCollAcc_le (f : M → D) (B : OracleAdv (RomQ M D) (RomA D) Bool) : ∀ R,
    romAccL f B ≤ romAccE f B R + romCollFlagPr f B R false ∧
      romAccE f B R ≤ romAccL f B + romCollFlagPr f B R false := by
  induction B with
  | ret r => intro R; simp [romAccL, romAccE, PMF.pure_map]
  | rand p k ih =>
    intro R
    simp only [romAccL, romAccE, romCollFlagPr, OracleAdv.run_rand, PMF.map_bind,
      PMF.bind_apply] at ih ⊢
    constructor
    · rw [← tsum_add]
      refine tsum_le_tsum fun b => ?_
      rw [← mul_add]
      gcongr
      exact (ih b R).1
    · rw [← tsum_add]
      refine tsum_le_tsum fun b => ?_
      rw [← mul_add]
      gcongr
      exact (ih b R).2
  | query d k ih =>
    intro R
    by_cases hhit : romCollHit f R d = true
    · have hF : romCollFlagPr f (.query d k) R false = 1 := by
        rw [romCollFlagPr_query, hhit, Bool.false_or]
        exact romCollFlagPr_true f _ _
      rw [hF]
      exact ⟨(PMF.coe_le_one _ _).trans le_add_self, (PMF.coe_le_one _ _).trans le_add_self⟩
    · have hans : romAnsE f R d = romAnsL f d := by
        cases d <;> simp_all [romAnsE, romAnsL, romCollHit] <;> grind
      rw [romAccL_query, romAccE_query, romCollFlagPr_query, hans, Bool.eq_false_iff.2 hhit,
        Bool.or_false]
      exact ih _ _

/-! ## The probability of a hit -/

/-- The expected flag of a hit with collision tests, for `f` uniform outside the table `T` and
agreeing with `T` on it, from the messages recorded in `T`. -/
def romCollFlagE (T : M → Option D) (B : OracleAdv (RomQ M D) (RomA D) Bool) : ℝ≥0∞ :=
  ∑' f, extDist T f * romCollFlagPr f B (fun x => (T x).isSome) false

/-- The expected flag as the probability of a bind over `extDist T`. -/
theorem romCollFlagE_eq_bind (T : M → Option D) (B : OracleAdv (RomQ M D) (RomA D) Bool) :
    romCollFlagE T B = ((extDist T).bind fun f =>
      (OracleAdv.run (romCollFlagOrc f) B (fun x => (T x).isSome, false)).map
        fun r => r.2.2) true := by
  rw [PMF.bind_apply]
  rfl

/-- The expected flag is a probability. -/
theorem romCollFlagE_le_one (T : M → Option D) (B : OracleAdv (RomQ M D) (RomA D) Bool) :
    romCollFlagE T B ≤ 1 := by
  rw [romCollFlagE_eq_bind]
  exact PMF.coe_le_one _ _

omit [DecidableEq D] in
/-- A function in the support of `extDist T` agrees with `T` where `T` records an answer. -/
theorem extDist_apply_of_some {T : M → Option D} {f : M → D} (hf : extDist T f ≠ 0) {x : M}
    {r : D} (hT : T x = some r) : f x = r := by
  have hs : f ∈ (extDist T).support := (PMF.mem_support_iff _ _).2 hf
  rw [extDist, PMF.support_map] at hs
  obtain ⟨g, -, rfl⟩ := hs
  simp [complete, hT]

/-- The value at a message missing from `T` of a function drawn from `extDist T` equals a given
value with probability `1 / |D|`. -/
theorem extDist_tsum_eq_of_none (T : M → Option D) (x : M) (hT : T x = none) (c : D) :
    ∑' f, extDist T f * (if f x = c then 1 else 0) = 1 / (Fintype.card D : ℝ≥0∞) := by
  have h := congrArg (fun μ : PMF D => μ c) (extDist_map_apply_of_none T x hT)
  simp only [PMF.map_apply, PMF.uniformFintype_apply] at h
  rw [one_div, ← h]
  refine tsum_congr fun f => ?_
  grind

/-- A table whose recorded answers are distinct. -/
def RomTabInj (T : M → Option D) : Prop :=
  ∀ x y r, T x = some r → T y = some r → x = y

/-- The answers recorded in a table. -/
def romTabVals (T : M → Option D) : Finset D :=
  Finset.univ.filter fun r => ∃ x, T x = some r

/-- **A collision test hits with probability at most `1 / |D|`** when the recorded answers are
distinct: two recorded messages have distinct answers, and a message without a record has a
uniform answer. -/
theorem romCollHit_le (T : M → Option D) (hT : RomTabInj T) (y z : M) :
    ∑' f, extDist T f * (if f y = f z ∧ y ≠ z then 1 else 0) ≤
      1 / (Fintype.card D : ℝ≥0∞) := by
  by_cases hyz : y = z
  · simp [hyz]
  cases hy : T y with
  | some a =>
    cases hz : T z with
    | some b =>
      have h0 : ∀ f, extDist T f * (if f y = f z ∧ y ≠ z then 1 else 0) = 0 := by
        intro f
        by_cases hf : extDist T f = 0
        · simp [hf]
        · have h1 := extDist_apply_of_some hf hy
          have h2 := extDist_apply_of_some hf hz
          have hab : a ≠ b := fun h => hyz (hT y z a hy (h ▸ hz))
          simp [h1, h2, hab]
      simp [h0]
    | none =>
      rw [← extDist_tsum_eq_of_none T z hz a]
      refine le_of_eq (tsum_congr fun f => ?_)
      by_cases hf : extDist T f = 0
      · simp [hf]
      · have h1 := extDist_apply_of_some hf hy
        grind
  | none =>
    cases hz : T z with
    | some b =>
      rw [← extDist_tsum_eq_of_none T y hy b]
      refine le_of_eq (tsum_congr fun f => ?_)
      by_cases hf : extDist T f = 0
      · simp [hf]
      · have h2 := extDist_apply_of_some hf hz
        grind
    | none =>
      have hb := congrArg (fun μ : PMF Bool => μ true)
        (extDist_bind_of_none T z hz (fun v f => PMF.pure (decide (f y = v))))
      simp only [PMF.bind_apply, PMF.pure_apply] at hb
      refine le_of_eq (Eq.trans (tsum_congr fun f => ?_) (hb.trans ?_))
      · grind
      · calc _ = ∑' r : D, PMF.uniformFintype D r * (1 / (Fintype.card D : ℝ≥0∞)) := by
              refine tsum_congr fun r => congrArg _ ?_
              rw [← extDist_tsum_eq_of_none (Function.update T z (some r)) y
                (by simp [Function.update_of_ne hyz, hy]) r]
              exact tsum_congr fun f => by grind
          _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

omit [Nonempty D] in
/-- Recording an answer outside the recorded ones keeps the answers distinct. -/
theorem romTabInj_update {T : M → Option D} (hT : RomTabInj T) {x : M} {r : D}
    (hr : r ∉ romTabVals T) : RomTabInj (Function.update T x (some r)) := by
  grind [= RomTabInj, = romTabVals]

omit [Nonempty D] in
/-- Recording an answer adds at most one recorded answer. -/
theorem romTabVals_update_card (T : M → Option D) (x : M) (r : D) :
    (romTabVals (Function.update T x (some r))).card ≤ (romTabVals T).card + 1 := by
  refine (Finset.card_le_card fun v hv => ?_).trans (Finset.card_insert_le r _)
  simp only [romTabVals, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hv ⊢
  grind

/-- **The probability of a hit with collision tests.** From a table with distinct answers, at
most `m` of them, for `f` uniform outside the table, the flag of a hit of an adversary with at
most `k` comparisons, `c` collision tests and `n` hash queries is set with probability at most
`(k + c + n m + n (n - 1) / 2) / |D|`. -/
theorem romCollFlagE_le (B : OracleAdv (RomQ M D) (RomA D) Bool) :
    ∀ (k c n m : ℕ) (T : M → Option D), RomTabInj T → (romTabVals T).card ≤ m →
      B.IsQueryBoundBy romEqCost k → B.IsQueryBoundBy romCollCost c →
      B.IsQueryBoundBy romHashCost n →
      romCollFlagE T B ≤ ((k + c + n * m + n.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card D := by
  induction B with
  | ret b =>
    intros
    simp [romCollFlagE, romCollFlagPr, PMF.pure_map]
  | rand p κ ih =>
    intro k c n m T hT hm hk hc hn
    rw [romCollFlagE_eq_bind]
    simp only [OracleAdv.run_rand, PMF.map_bind]
    rw [PMF.bind_comm, PMF.bind_apply]
    calc ∑' b, p b * ((extDist T).bind fun f =>
          (OracleAdv.run (romCollFlagOrc f) (κ b) (fun x => (T x).isSome, false)).map
            fun r => r.2.2) true
        = ∑' b, p b * romCollFlagE T (κ b) := by simp only [romCollFlagE_eq_bind]
      _ ≤ ∑' b, p b * (((k + c + n * m + n.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card D) :=
          tsum_le_tsum fun b => by
            gcongr
            exact ih b k c n m T hT hm (hk b) (hc b) (hn b)
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | query d κ ih =>
    intro k c n m T hT hm hk hc hn
    cases d with
    | hash x =>
      have hk' : ∀ a, (κ a).IsQueryBoundBy romEqCost k := fun a => by
        simpa [romEqCost] using hk.2 a
      have hc' : ∀ a, (κ a).IsQueryBoundBy romCollCost c := fun a => by
        simpa [romCollCost] using hc.2 a
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 :=
        ⟨n - 1, by have := hn.1; simp only [romHashCost] at this; omega⟩
      have hn' : ∀ a, (κ a).IsQueryBoundBy romHashCost n' := fun a => by
        simpa [romHashCost] using hn.2 a
      have hch : (n' + 1).choose 2 = n' + n'.choose 2 := by
        rw [Nat.choose_succ_succ', Nat.choose_one_right]
      rw [romCollFlagE_eq_bind]
      simp only [OracleAdv.run_query, romCollFlagOrc, PMF.pure_bind, romAnsE, romNext,
        romCollHit, Bool.or_false]
      cases hTx : T x with
      | some r =>
        have hR : Function.update (fun y => (T y).isSome) x true = fun y => (T y).isSome := by
          funext y
          by_cases hy : y = x
          · subst hy
            simp [hTx]
          · simp [Function.update_of_ne hy]
        rw [hR, extDist_bind_of_some T x r hTx (fun v f =>
          (OracleAdv.run (romCollFlagOrc f) (κ (.inl v)) (fun y => (T y).isSome, false)).map
            fun r => r.2.2), ← romCollFlagE_eq_bind]
        refine (ih _ k c n' m T hT hm (hk' _) (hc' _) (hn' _)).trans
          (ENNReal.div_le_div_right ?_ _)
        have harith :
            k + c + n' * m + n'.choose 2 ≤ k + c + (n' + 1) * m + (n' + 1).choose 2 := by
          rw [hch, Nat.add_mul, Nat.one_mul]
          omega
        exact_mod_cast harith
      | none =>
        rw [extDist_bind_of_none T x hTx (fun v f =>
          (OracleAdv.run (romCollFlagOrc f) (κ (.inl v))
            (Function.update (fun y => (T y).isSome) x true, false)).map fun r => r.2.2),
          PMF.bind_apply]
        have hR : ∀ r, Function.update (fun y => (T y).isSome) x true =
            fun y => (Function.update T x (some r) y).isSome := fun r => by
          funext y
          by_cases hy : y = x
          · subst hy
            simp
          · simp [Function.update_of_ne hy]
        have hterm : ∀ r, romCollFlagE (Function.update T x (some r)) (κ (.inl r)) ≤
            (if r ∈ romTabVals T then 1 else 0) +
              ((k + c + n' * (m + 1) + n'.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card D := by
          intro r
          by_cases hr : r ∈ romTabVals T
          · simp only [hr, ↓reduceIte]
            exact (romCollFlagE_le_one _ _).trans le_self_add
          · simp only [hr, ↓reduceIte, zero_add]
            exact ih _ k c n' (m + 1) _ (romTabInj_update hT hr)
              ((romTabVals_update_card T x r).trans (by omega)) (hk' _) (hc' _) (hn' _)
        have harith : (romTabVals T).card + (k + c + n' * (m + 1) + n'.choose 2) ≤
            k + c + (n' + 1) * m + (n' + 1).choose 2 := by
          rw [hch, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
          omega
        calc ∑' r, PMF.uniformFintype D r * ((extDist (Function.update T x (some r))).bind
              fun f => (OracleAdv.run (romCollFlagOrc f) (κ (.inl r))
                (Function.update (fun y => (T y).isSome) x true, false)).map fun r => r.2.2) true
            = ∑' r, PMF.uniformFintype D r *
                romCollFlagE (Function.update T x (some r)) (κ (.inl r)) := by
              simp only [romCollFlagE_eq_bind, ← hR]
          _ ≤ ∑' r, PMF.uniformFintype D r * ((if r ∈ romTabVals T then 1 else 0) +
                ((k + c + n' * (m + 1) + n'.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card D) :=
              tsum_le_tsum fun r => by gcongr; exact hterm r
          _ = ((romTabVals T).card : ℝ≥0∞) / Fintype.card D +
                ((k + c + n' * (m + 1) + n'.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card D := by
              simp only [mul_add]
              rw [tsum_add, PMF.tsum_uniformFintype_ite_mem,ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          _ ≤ _ := by
              rw [ENNReal.div_add_div_same]
              exact ENNReal.div_le_div_right (by exact_mod_cast harith) _
    | eq x X =>
      obtain ⟨hk1, hk'⟩ := hk
      simp only [romEqCost] at hk1 hk'
      have hc' : ∀ a, (κ a).IsQueryBoundBy romCollCost c := fun a => by
        simpa [romCollCost] using hc.2 a
      have hn' : ∀ a, (κ a).IsQueryBoundBy romHashCost n := fun a => by
        simpa [romHashCost] using hn.2 a
      cases hTx : T x with
      | some r =>
        rw [romCollFlagE_eq_bind]
        simp only [OracleAdv.run_query, romCollFlagOrc, PMF.pure_bind, romAnsE, romNext,
          romCollHit, hTx, Option.isSome_some, Bool.true_and, Bool.not_true, Bool.false_and,
          Bool.or_false]
        rw [extDist_bind_of_some T x r hTx (fun v f =>
          (OracleAdv.run (romCollFlagOrc f) (κ (.inr (decide (X = v)))) (fun y => (T y).isSome,
            false)).map fun r => r.2.2), ← romCollFlagE_eq_bind]
        refine (ih _ (k - 1) c n m T hT hm (hk' _) (hc' _) (hn' _)).trans
          (ENNReal.div_le_div_right ?_ _)
        exact_mod_cast (show k - 1 + c + n * m + n.choose 2 ≤ k + c + n * m + n.choose 2 by omega)
      | none =>
        have hstep : ∀ f, romCollFlagPr f (.query (.eq x X) κ) (fun y => (T y).isSome) false ≤
            (if f x = X then 1 else 0) +
              romCollFlagPr f (κ (.inr false)) (fun y => (T y).isSome) false := by
          intro f
          rw [romCollFlagPr_query]
          simp only [romAnsE, romNext, romCollHit, hTx, Option.isSome_none, Bool.false_and,
            Bool.not_false, Bool.true_and, Bool.false_or]
          by_cases hX : X = f x
          · subst hX
            simp [romCollFlagPr_true]
          · simp [hX, Ne.symm hX]
        calc romCollFlagE T (.query (.eq x X) κ)
            ≤ ∑' f, extDist T f * ((if f x = X then 1 else 0) +
                romCollFlagPr f (κ (.inr false)) (fun y => (T y).isSome) false) :=
              tsum_le_tsum fun f => by gcongr; exact hstep f
          _ = 1 / (Fintype.card D : ℝ≥0∞) + romCollFlagE T (κ (.inr false)) := by
              rw [← extDist_tsum_eq_of_none T x hTx X]
              simp only [mul_add, tsum_add, romCollFlagE]
          _ ≤ 1 / (Fintype.card D : ℝ≥0∞) +
                ((k - 1 + c + n * m + n.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card D := by
              gcongr
              exact ih _ (k - 1) c n m T hT hm (hk' _) (hc' _) (hn' _)
          _ ≤ _ := by
              rw [ENNReal.div_add_div_same]
              refine ENNReal.div_le_div_right ?_ _
              exact_mod_cast
                (show 1 + (k - 1 + c + n * m + n.choose 2) ≤ k + c + n * m + n.choose 2 by omega)
    | coll y z =>
      obtain ⟨hc1, hc'⟩ := hc
      simp only [romCollCost] at hc1 hc'
      have hk' : ∀ a, (κ a).IsQueryBoundBy romEqCost k := fun a => by
        simpa [romEqCost] using hk.2 a
      have hn' : ∀ a, (κ a).IsQueryBoundBy romHashCost n := fun a => by
        simpa [romHashCost] using hn.2 a
      have hstep : ∀ f, romCollFlagPr f (.query (.coll y z) κ) (fun y => (T y).isSome) false ≤
          (if f y = f z ∧ y ≠ z then 1 else 0) +
            romCollFlagPr f (κ (.inr (decide (y = z)))) (fun y => (T y).isSome) false := by
        intro f
        rw [romCollFlagPr_query]
        simp only [romAnsE, romNext, romCollHit, Bool.false_or]
        by_cases hh : f y = f z ∧ y ≠ z
        · simp [hh.1, hh.2, romCollFlagPr_true]
        · have hb : (!decide (y = z) && decide (f y = f z)) = false := by grind
          simp [hb, hh]
      calc romCollFlagE T (.query (.coll y z) κ)
          ≤ ∑' f, extDist T f * ((if f y = f z ∧ y ≠ z then 1 else 0) +
              romCollFlagPr f (κ (.inr (decide (y = z)))) (fun y => (T y).isSome) false) :=
            tsum_le_tsum fun f => by gcongr; exact hstep f
        _ = ∑' f, extDist T f * (if f y = f z ∧ y ≠ z then 1 else 0) +
              romCollFlagE T (κ (.inr (decide (y = z)))) := by
            simp only [mul_add, tsum_add, romCollFlagE]
        _ ≤ 1 / (Fintype.card D : ℝ≥0∞) +
              ((k + (c - 1) + n * m + n.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card D :=
            add_le_add (romCollHit_le T hT y z)
              (ih _ k (c - 1) n m T hT hm (hk' _) (hc' _) (hn' _))
        _ ≤ _ := by
            rw [ENNReal.div_add_div_same]
            refine ENNReal.div_le_div_right ?_ _
            exact_mod_cast
              (show 1 + (k + (c - 1) + n * m + n.choose 2) ≤ k + c + n * m + n.choose 2 by omega)

/-- **The `rom` equivalence of the shallow games with collision tests.** The advantage of an
adversary with at most `k` comparisons, `c` collision tests and `n` hash queries between the
uniform function and lazy sampling is at most `(k + c + n (n - 1) / 2) / |D|`. -/
theorem romColl_adv_le (B : OracleAdv (RomQ M D) (RomA D) Bool) (k c n : ℕ)
    (hEq : B.IsQueryBoundBy romEqCost k) (hColl : B.IsQueryBoundBy romCollCost c)
    (hHash : B.IsQueryBoundBy romHashCost n) :
    KeyedGame.advantage (romGameL M D) (romGameR M D) B ≤
      ((k + c + n.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card D := by
  have hL : (romGameL M D).accept B =
      ∑' f, PMF.uniformFintype (M → D) f * romAccL f B := by
    rw [KeyedGame.accept, PMF.bind_apply]
    rfl
  have hR : (romGameR M D).accept B =
      ∑' f, PMF.uniformFintype (M → D) f * romAccE f B (fun _ => false) := by
    rw [KeyedGame.accept]
    simp only [romGameR, PMF.pure_bind]
    rw [run_romOracleR_eq B emptyTable, extDist_empty, PMF.bind_apply]
    rfl
  have hF : ∑' f, PMF.uniformFintype (M → D) f * romCollFlagPr f B (fun _ => false) false ≤
      ((k + c + n.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card D := by
    have h := romCollFlagE_le B k c n 0 emptyTable (fun _ _ _ h => by simp [emptyTable] at h)
      (by simp [romTabVals, emptyTable]) hEq hColl hHash
    rw [romCollFlagE, extDist_empty, Nat.mul_zero, Nat.add_zero] at h
    exact h
  have hsplit : ∀ a : (M → D) → ℝ≥0∞,
      ∑' f, PMF.uniformFintype (M → D) f * (a f + romCollFlagPr f B (fun _ => false) false) ≤
        ∑' f, PMF.uniformFintype (M → D) f * a f +
          ((k + c + n.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card D := fun a => by
    simp only [mul_add, tsum_add]
    gcongr
  have h1 : (romGameL M D).accept B ≤ (romGameR M D).accept B +
      ((k + c + n.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card D := by
    rw [hL, hR]
    refine le_trans (tsum_le_tsum fun f => ?_) (hsplit _)
    gcongr
    exact (romCollAcc_le f B _).1
  have h2 : (romGameR M D).accept B ≤ (romGameL M D).accept B +
      ((k + c + n.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card D := by
    rw [hL, hR]
    refine le_trans (tsum_le_tsum fun f => ?_) (hsplit _)
    gcongr
    exact (romCollAcc_le f B _).2
  rw [KeyedGame.advantage]
  exact max_le (tsub_le_iff_left.2 h1) (tsub_le_iff_left.2 h2)

/-- An adversary that asks the hashes of `x` and `y` and the collision test on them. -/
def romCollTestAdv (x y : M) : OracleAdv (RomQ M D) (RomA D) Bool :=
  .query (.hash x) fun _ => .query (.hash y) fun _ =>
    .query (.coll x y) fun b => .ret (b == .inr true)

/-- `romColl_adv_le` at the adversary with two hash queries and one collision test: advantage at
most `2 / |D|`. -/
example (x y : M) :
    KeyedGame.advantage (romGameL M D) (romGameR M D) (romCollTestAdv x y) ≤
      2 / Fintype.card D := by
  refine (romColl_adv_le _ 0 1 2 ?_ ?_ ?_).trans ?_ <;>
    simp [romCollTestAdv, OracleAdv.IsQueryBoundBy, romEqCost, romCollCost, romHashCost]

end Shallow

/-! ## `rom` with collision tests as an equivalence of side packages -/

section Admitted

variable {S : CvSig} {M D : Type} [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D]
  [Nonempty D] {Ok : Val S → S.Ty → Prop} (Y : RomSyms S M D Ok)

variable (D) in
/-- **The bound of `rom` with collision tests at a grade**:
`(q(Oeq) + q(Ocoll) + q(O) (q(O) - 1) / 2) / |D|`. -/
def romCollBound (q : RomOp → ℕ) : ℝ≥0∞ :=
  ((q .Oeq + q .Ocoll + (q .O).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card D

omit [DecidableEq D] [Nonempty D] in
/-- The bound of `rom` with collision tests is monotone in the grade. -/
theorem romCollBound_mono : Monotone (romCollBound D) := by
  intro q q' hq
  simp only [romCollBound]
  gcongr <;> exact hq _

/-- **The `rom` equivalence of side packages with collision tests, at admitted queries.** At a
grade `q` equal to the replication parameters, the advantage of an adversary within the grade
whose queries along admitted answers are admitted, between the replications of the left and right
sides of `rom`, is at most `romCollBound D q`. -/
theorem romCollEquiv_adv_le_of_safeQ (nq : RomOp → ParamId) (q : RomOp → ℕ) (ρ : ParamVal)
    (hρ : ∀ o, ρ (nq o) = q o) (dflt : List (Val S))
    (B : OracleAdv (RomOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q)
    (hB' : B.SafeQ (romQOk Y) (romAOk Y) fun _ => True) :
    KeyedGame.advantage ((romPkgL Y nq q).repl ρ dflt) ((romPkgR Y nq q).repl ρ dflt) B ≤
      romCollBound D q := by
  have hρ' : ∀ o, q o ≤ ρ (nq o) := fun o => (hρ o).ge
  simp only [KeyedGame.advantage]
  rw [accept_romPkgL_of_safeQ Y hρ' dflt B hB hB', accept_romPkgR_of_safeQ Y hρ' dflt B hB hB']
  have hEq : (OracleAdv.mapQueryAnswer (romDec Y) (romEncA Y) B).IsQueryBoundBy romEqCost
      (q .Oeq) :=
    OracleAdv.isQueryBoundBy_mapQueryAnswer _ _ (fun d => by
      rcases d with ⟨o, vs⟩
      cases o <;> simp [romDec, romEqCost]) (hB .Oeq)
  have hColl : (OracleAdv.mapQueryAnswer (romDec Y) (romEncA Y) B).IsQueryBoundBy romCollCost
      (q .Ocoll) :=
    OracleAdv.isQueryBoundBy_mapQueryAnswer _ _ (fun d => by
      rcases d with ⟨o, vs⟩
      cases o <;> simp [romDec, romCollCost]) (hB .Ocoll)
  have hHash : (OracleAdv.mapQueryAnswer (romDec Y) (romEncA Y) B).IsQueryBoundBy romHashCost
      (q .O) :=
    OracleAdv.isQueryBoundBy_mapQueryAnswer _ _ (fun d => by
      rcases d with ⟨o, vs⟩
      cases o <;> simp [romDec, romHashCost]) (hB .O)
  exact romColl_adv_le _ (q .Oeq) (q .Ocoll) (q .O) hEq hColl hHash

end Admitted

/-! ## `rom` with collision tests against typed adversaries -/

section Typed

variable {S : CvSig} {M D : Type} [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D]
  [Nonempty D] (Y : RomSyms S M D (fun v t => v.1 = t))

/-- **CryptoVerif's `rom(hash)` with collision tests as an equivalence of side packages against
typed adversaries**, at a signature whose symbols of `rom` are read at the values of their types:
the sides of `romEquivTyped`, and the bound `romCollBound` asked of the typed adversaries
(`typedBound`), `⊤` at the others. -/
def romCollEquivTyped (nq : RomOp → ParamId) (hnq : Function.Injective nq)
    (dflt : List (Val S)) : CvEquiv S :=
  CvEquiv.ofReuse (romArgTy Y) (romResTy Y) (romOneShotL Y) (romOneShotR Y) 0 nq hnq dflt
    (fun q => romOneShotL_sideB Y q nq) (romOneShotL_sideDecl Y nq)
    (fun q => romPkgR_sideB Y nq q) (romOneShotR_sideDecl Y nq)
    (typedBound (romArgTy Y) (romResTy Y) fun q _ => romCollBound D q)
    (typedBound_mono _ _ fun _ => romCollBound_mono)
    (fun q ρ hρ B hB => adv_le_typedBound q B fun hT =>
      romCollEquiv_adv_le_of_safeQ Y nq q ρ hρ dflt B hB (safeQ_of_typed Y B hT))

end Typed

/-! ## `rom` with collision tests at every argument -/

section Every

variable {S : CvSig} {M D : Type} [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D]
  [Nonempty D] (Y : RomSyms S M D)

/-- **The `rom` equivalence of side packages with collision tests.** At a grade `q` equal to the
replication parameters, the advantage of an adversary within the grade between the replications
of the left and right sides of `rom` is at most `romCollBound D q`. -/
theorem romCollEquiv_adv_le (nq : RomOp → ParamId) (q : RomOp → ℕ) (ρ : ParamVal)
    (hρ : ∀ o, ρ (nq o) = q o) (dflt : List (Val S))
    (B : OracleAdv (RomOp × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    KeyedGame.advantage ((romPkgL Y nq q).repl ρ dflt) ((romPkgR Y nq q).repl ρ dflt) B ≤
      romCollBound D q :=
  romCollEquiv_adv_le_of_safeQ Y nq q ρ hρ dflt B hB (safeQ_every Y B)

/-- **CryptoVerif's `rom(hash)` with collision tests as an equivalence of side packages**, with
the distinct replication parameters `nq o` of the operations and the answer `dflt` past the
grade: the sides of `romEquiv` and the bound `romCollBound`. -/
def romCollEquiv (nq : RomOp → ParamId) (hnq : Function.Injective nq)
    (dflt : List (Val S)) : CvEquiv S :=
  CvEquiv.ofReuse (romArgTy Y) (romResTy Y) (romOneShotL Y) (romOneShotR Y) 0 nq hnq dflt
    (fun q => romOneShotL_sideB Y q nq) (romOneShotL_sideDecl Y nq)
    (fun q => romPkgR_sideB Y nq q) (romOneShotR_sideDecl Y nq)
    (fun q _ => romCollBound D q) (fun _ => romCollBound_mono)
    (fun q ρ hρ B hB => romCollEquiv_adv_le Y nq q ρ hρ dflt B hB)

end Every

/-! ## Test: the bound at the test signature -/

section TestSig

variable (Msg Hv : Type) [Fintype Msg] [DecidableEq Msg] [Inhabited Msg] [Fintype Hv]
  [DecidableEq Hv] [Inhabited Hv]

/-- The grade of the test: two hash queries, no comparison, one collision test. -/
def romCollTestGrade : RomOp → ℕ
  | .O => 2
  | .Oeq => 0
  | .Ocoll => 1

/-- `romCollEquiv` at the test signature: its bound at a grade with two hash queries and one
collision test is `2 / |Hv|`. -/
example : (romCollEquiv (romTestSyms Msg Hv) romTestNq romTestNq_injective []).bound
    romCollTestGrade (OracleAdv.ret true) = 2 / Fintype.card Hv := by
  simp [romCollEquiv, CvEquiv.ofReuse, romCollBound, romCollTestGrade]

end TestSig

end CatCrypt.GameLang.Lib
