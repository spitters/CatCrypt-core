/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeyExchange.AKE.Model
public import CatCryptCore.ForMathlib.PMFSupport

/-!
# The hybrid over the tested session

For an adversary `A` and a slot index `s`, `testAtAdv s A` runs `A`, forwards
every query unchanged, records the index of the first Test query that the
challenger answers with a key, and outputs the bit of `A` conjoined with the test
index being `s`. It makes no query of its own and runs `A` once.

Every fresh outcome has its tested session in one of the `ns` slots, so the
output probability of `A` is the sum over the slots of the output probabilities
of `testAtAdv s A`, for either test bit, and the AKE advantage of `A` is at most
the sum of the AKE advantages of the `testAtAdv s A`. The form with a uniformly
guessed slot and a factor `ns` bounds a success probability `Pr[b' = b] − 1/2`;
for the real-or-random distance the per-slot differences can have opposite
signs, so the statement is the sum.

## Main definitions

* `trackTest t d r` — the recorded test index after reply `r` to query `d`
* `testAt s t B` — the program `B` with test tracking from index `t`, outputting
  its bit conjoined with the final index being `s`
* `testAtAdv s A` — the reduction fixing the tested slot

## Main results

* `run_testAt` — running `testAt s` from the challenger's recorded index is
  running the original program and reading the tested index of the final state
* `akeDist_eq_sum_testAt` — the output probability is the sum over slots
* `AKE_Advantage_le_sum_testAt` — the advantage is at most the sum over slots
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open scoped ENNReal

variable {Pty : Type} [DecidableEq Pty] {P : AKEProtocol Pty}

/-- The recorded test index after the reply `r` to the query `d`: the first Test
query answered with a key sets it. -/
def trackTest (t : Option ℕ) : Query P → Reply P → Option ℕ
  | .test k, .key (some _) => if t.isNone then some k else t
  | _, _ => t

/-- The program `B` with the test index tracked from `t`; it outputs its bit
conjoined with the final index being `s`. -/
def testAt (s : ℕ) : Option ℕ → OracleAdv (Query P) (Reply P) Bool →
    OracleAdv (Query P) (Reply P) Bool
  | t, .ret a => .ret (a && decide (t = some s))
  | t, .rand p k => .rand p fun b => testAt s t (k b)
  | t, .query d k => .query d fun r => testAt s (trackTest t d r) (k r)

variable (P) in
/-- The reduction fixing the tested slot `s`: run `A` with the test index tracked,
and output the bit of `A` conjoined with the tested slot being `s`. -/
def testAtAdv (s : ℕ) (A : AKEAdversary P) : AKEAdversary P :=
  fun pks => testAt s none (A pks)

omit [DecidableEq Pty] in
/-- Running `testAt s` from the recorded index of the oracle state is running the
original program and reading the recorded index of the final state, for every
oracle whose transitions update the recorded index as `trackTest` does. -/
theorem run_testAt (s : ℕ) (O : GState P → Query P → PMF (Reply P × GState P))
    (hO : ∀ g d x, x ∈ (O g d).support → trackTest g.tested d x.1 = x.2.tested)
    (B : OracleAdv (Query P) (Reply P) Bool) (g : GState P) :
    OracleAdv.run O (testAt s g.tested B) g =
      (OracleAdv.run O B g).map fun x => (x.1 && decide (x.2.tested = some s), x.2) := by
  induction B generalizing g with
  | ret a => simp [testAt, OracleAdv.run_ret, PMF.pure_map]
  | rand p k ih => simp only [testAt, OracleAdv.run_rand, PMF.map_bind, ih]
  | query d k ih =>
    simp only [testAt, OracleAdv.run_query, PMF.map_bind]
    refine PMF.bind_congr_support _ _ _ fun x hx => ?_
    rw [hO g d x hx]
    exact ih x.1 x.2

variable [Fintype Pty]

omit [Fintype Pty] in
/-- Every transition of the challenger updates the recorded test index as
`trackTest` does and keeps at most `ns` sessions. -/
theorem oracle_support (ns : ℕ) (b : Bool) (kr : Pty → P.KR) (rs : Fin ns → P.Rand)
    (K : P.Key) (g : GState P) (d : Query P) (x : Reply P × GState P)
    (hx : x ∈ (oracle ns b kr rs K g d).support) :
    trackTest g.tested d x.1 = x.2.tested ∧
      (g.sessions.length ≤ ns → x.2.sessions.length ≤ ns) := by
  cases d with
  | newSession o p r =>
    simp only [oracle, oNew] at hx
    split_ifs at hx with h
    · simp only [PMF.support_map, Set.mem_image] at hx
      obtain ⟨y, -, rfl⟩ := hx
      exact ⟨rfl, fun _ => by simp; omega⟩
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨rfl, id⟩
  | send k m =>
    simp only [oracle, oSend] at hx
    split at hx
    · split_ifs at hx
      · simp only [PMF.support_map, Set.mem_image] at hx
        obtain ⟨y, -, rfl⟩ := hx
        exact ⟨rfl, fun h => by simpa using h⟩
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨rfl, id⟩
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨rfl, id⟩
  | reveal k =>
    simp only [oracle, oReveal] at hx
    split at hx
    · split at hx <;>
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨rfl, fun h => by simpa using h⟩
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨rfl, id⟩
  | corrupt p =>
    simp only [oracle, oCorrupt, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨rfl, id⟩
  | test k =>
    simp only [oracle, oTest] at hx
    split at hx
    · rename_i s ht hs
      split at hx <;>
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
        subst hx
        simp [trackTest, ht]
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      refine ⟨?_, id⟩
      simp only [trackTest]

omit [DecidableEq Pty] [Fintype Pty] in
/-- A fresh state whose table has at most `ns` sessions has its tested session in
a slot below `ns`. -/
theorem fresh_tested_lt (mode : FreshMode) (ns : ℕ) (g : GState P)
    (hg : g.sessions.length ≤ ns) (hf : fresh mode g = true) :
    ∃ k < ns, g.tested = some k := by
  unfold fresh at hf
  split at hf
  · exact absurd hf (by simp)
  · rename_i k hk
    split at hf
    · exact absurd hf (by simp)
    · rename_i s hs
      refine ⟨k, ?_, hk⟩
      have := (List.getElem?_eq_some_iff.mp hs).1
      omega

omit [DecidableEq Pty] [Fintype Pty] in
/-- A bind whose continuation has, at every point, the probability of `c` equal to
a finite sum, has the probability of `c` equal to the sum of the binds. -/
theorem bind_apply_eq_sum {α β ι : Type} (S : Finset ι) (p : PMF α) (f : α → PMF β)
    (g : ι → α → PMF β) (c : β) (h : ∀ a, f a c = ∑ i ∈ S, g i a c) :
    (p.bind f) c = ∑ i ∈ S, (p.bind (g i)) c := by
  simp only [PMF.bind_apply, h, Finset.mul_sum]
  exact Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)

/-- The output probability of the game is the sum over the slots `s < ns` of the
output probabilities of `testAtAdv s A`. -/
theorem akeDist_eq_sum_testAt (mode : FreshMode) (ns : ℕ) (b : Bool) (A : AKEAdversary P) :
    akeDist P mode ns b A true =
      ∑ s ∈ Finset.range ns, akeDist P mode ns b (testAtAdv P s A) true := by
  classical
  simp only [akeDist]
  refine bind_apply_eq_sum _ _ _ _ _ fun kr => ?_
  refine bind_apply_eq_sum _ _ _ _ _ fun rs => ?_
  refine bind_apply_eq_sum _ _ _ _ _ fun K => ?_
  set O := oracle (P := P) ns b kr rs K
  have hO : ∀ g d x, x ∈ (O g d).support → trackTest g.tested d x.1 = x.2.tested :=
    fun g d x hx => (oracle_support ns b kr rs K g d x hx).1
  simp only [testAtAdv]
  have h0 : (none : Option ℕ) = (GState.init P).tested := rfl
  simp only [h0, run_testAt _ O hO, PMF.map_comp, PMF.map_apply]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ (OracleAdv.run O (A (pkOf kr)) (GState.init P)).support
  · have hlen : x.2.sessions.length ≤ ns := by
      refine OracleAdv.run_support_inv O (fun g => g.sessions.length ≤ ns) ?_ _ _ ?_ x hx
      · intro g d y hg hy
        exact (oracle_support ns b kr rs K g d y hy).2 hg
      · simp [GState.init]
    by_cases hf : fresh mode x.2 = true
    · obtain ⟨k, hk, ht⟩ := fresh_tested_lt mode ns x.2 hlen hf
      rw [Finset.sum_eq_single k]
      · simp [ht, hf]
      · intro s _ hs
        simp [ht, hf, Ne.symm hs]
      · intro hk'
        exact absurd (Finset.mem_range.mpr hk) hk'
    · simp [hf]
  · simp [(PMF.apply_eq_zero_iff _ x).mpr hx]

/-- The distance of two sums is at most the sum of the distances. -/
theorem sum_dist_le {ι : Type} (S : Finset ι) (a c : ι → ℝ≥0∞) :
    ((∑ i ∈ S, a i) - ∑ i ∈ S, c i) ⊔ ((∑ i ∈ S, c i) - ∑ i ∈ S, a i) ≤
      ∑ i ∈ S, ((a i - c i) ⊔ (c i - a i)) := by
  have key : ∀ (u v : ι → ℝ≥0∞), (∑ i ∈ S, u i) - ∑ i ∈ S, v i ≤
      ∑ i ∈ S, ((u i - v i) ⊔ (v i - u i)) := by
    intro u v
    rw [tsub_le_iff_right, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    calc u i ≤ (u i - v i) + v i := le_tsub_add
      _ ≤ _ := add_le_add_left le_sup_left _
  refine max_le (key a c) ?_
  refine (key c a).trans (le_of_eq (Finset.sum_congr rfl fun i _ => max_comm _ _))

/-- **The hybrid over the tested session.** For every adversary `A`, the AKE
advantage is at most the sum over the slots `s < ns` of the AKE advantages of the
reductions `testAtAdv s A`, each of which runs `A` once and forwards its queries. -/
theorem AKE_Advantage_le_sum_testAt (mode : FreshMode) (ns : ℕ) (A : AKEAdversary P) :
    AKE_Advantage P mode ns A ≤
      ∑ s ∈ Finset.range ns, AKE_Advantage P mode ns (testAtAdv P s A) := by
  simp only [AKE_Advantage_eq, akeDist_eq_sum_testAt mode ns _ A]
  exact sum_dist_le _ _ _

end CatCrypt.Crypto.AKE
