/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PRPPRFSwitching
public import CatCryptCore.Crypto.OracleSimulation
public import CatCryptCore.Crypto.OracleLazyMulti
public import CatCryptCore.Crypto.OracleGameUpToBad
public import CatCryptCore.Crypto.OracleGameUpToBadAbsDiff
public import CatCryptCore.ForMathlib.PMFUniform
public import CatCryptCore.Crypto.LubyRackoff.UniversalHash

/-!
# Luby-Rackoff: the three-round Feistel cipher is a pseudorandom permutation

For a keyed round function `F : K → W → W` on a finite commutative group `W`, the three-round
Feistel cipher `feistel3 F` on `W × W` with three independent keys is a pseudorandom permutation
against adversaries with `q` adaptive forward queries: its PRP advantage is at most the sum of
the PRF advantages of three reductions `B1`, `B2`, `B3` against `F`, two birthday terms
`q (q - 1) / 2 / |W|` and the switching term `q (q - 1) / 2 / |W|²`. With `W` the `n`-bit
strings under XOR the bound reads `Σᵢ Adv_PRF(Bᵢ) + q (q - 1) / 2ⁿ + q (q - 1) / 2^(2n+1)`.

The games and advantages are those of `CatCryptCore.Crypto.PRPPRFSwitching`
(`realGame`, `rfGame`, `rpGame`, `PRF_q_Advantage`, `PRP_q_Advantage`).

## Main definitions

* `feistelRound`, `feistel3`: the round `(a, b) ↦ (b, a + g b)` and the three-round cipher.
* `B1`, `B2`, `B3`: the reductions; `Bi` asks its oracle for round `i`, answers the rounds
  before `i` from lazily sampled tables and the rounds after `i` under keys it draws.
* `feistelRFOracle f₁`: rounds two and three over lazy random functions after the fixed
  first-round function `f₁`.
* `badX`, `badY`: the transitions of the lazy random function on `W × W` at which a new query
  repeats the second-round input, respectively the third-round input, of a recorded query.
* `feistelLogOracle`, `logView`, `Consistent`: `feistelRFOracle` with the log of queries and
  answers, and the state map that couples it with the flagged random function on `W × W`.

## Main results

* `hop1`, `hop2`, `hop3`: the hybrid games as games of the reductions.
* `idealFeistel_eager`: lazy to eager sampling of the first-round function.
* `feistel_absDiff_le_bad`: identical until `badX` or `badY`, for every first-round function.
* `badX_le`: the uniqueness step, from the universal hash `(a, b) ↦ a + f₁ b`
  (`CatCrypt.Crypto.uniform_toOuterMeasure_not_nodup_map_add_le`).
* `badY_le`: the birthday step on the first components of the answers.
* `stat_hop`: the statistical hop from three lazy random functions to one random function on
  `W × W`.
* `luby_rackoff`: the bound.

## References

* M. Luby, C. Rackoff, *How to construct pseudorandom permutations from pseudorandom
  functions*, SIAM Journal on Computing 17(2), 1988.
* M. Rosulek, *The Joy of Cryptography*, chapter on pseudorandom permutations: the theorem that
  the three-round Feistel cipher with pseudorandom round functions is a pseudorandom permutation.
* M. Naor, O. Reingold, *On the construction of pseudorandom permutations: Luby-Rackoff
  revisited*, Journal of Cryptology 12(1), 1999. Their statistical term for the revised
  construction has the form `q² / 2ⁿ + q² / 2^(2n)` up to constants; the term here,
  `q (q - 1) / 2ⁿ + q (q - 1) / 2^(2n+1)`, has that form.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.LubyRackoff

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.PRPPRF
open CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {K W : Type} [Fintype K] [Nonempty K]
  [AddCommGroup W] [DecidableEq W] [Fintype W] [Nonempty W]

/-! ## The cipher -/

/-- One Feistel round with round function `g`: `(a, b) ↦ (b, a + g b)`. -/
def feistelRound (g : W → W) (p : W × W) : W × W := (p.2, p.1 + g p.2)

/-- The three-round Feistel cipher under the keys `k = (k₁, k₂, k₃)`. -/
def feistel3 (F : K → W → W) (k : K × K × K) (p : W × W) : W × W :=
  feistelRound (F k.2.2) (feistelRound (F k.2.1) (feistelRound (F k.1) p))

/-! ## The reductions -/

/-- A lazily sampled round function as a program: a recorded point is answered from the table
`t`, a new point draws a uniform value and records it. -/
noncomputable def lazyRound (t : List (W × W)) (x : W) : OracleAdv W W (W × List (W × W)) :=
  match t.lookup x with
  | some y => .ret (y, t)
  | none => .rand (PMF.uniformFintype W) fun y => .ret (y, (x, y) :: t)

/-- The answer of `B1` to the query `p`: round one from the oracle, rounds two and three
under the keys `k₂`, `k₃`. -/
def impl1 (F : K → W → W) (k₂ k₃ : K) (_ : Unit) (p : W × W) :
    OracleAdv W W ((W × W) × Unit) :=
  .query p.2 fun y => .ret (feistelRound (F k₃) (feistelRound (F k₂) (p.2, p.1 + y)), ())

/-- The reduction for round one: draws `k₂`, `k₃`, runs `A` once and asks one oracle query
for each query of `A`, with two evaluations of `F` and two additions per query. -/
noncomputable def B1 (F : K → W → W) (A : OracleAdv (W × W) (W × W) Bool) : OracleAdv W W Bool :=
  .rand (PMF.uniformFintype K) fun k₂ => .rand (PMF.uniformFintype K) fun k₃ =>
    (OracleAdv.simulate (impl1 F k₂ k₃) A ()).bind fun x => .ret x.1

/-- The answer of `B2` to the query `p`: round one from the lazy table `t`, round two from
the oracle, round three under the key `k₃`. -/
noncomputable def impl2 (F : K → W → W) (k₃ : K) (t : List (W × W)) (p : W × W) :
    OracleAdv W W ((W × W) × List (W × W)) :=
  (lazyRound t p.2).bind fun y₁ => .query (p.1 + y₁.1) fun y₂ =>
    .ret (feistelRound (F k₃) (p.1 + y₁.1, p.2 + y₂), y₁.2)

/-- The reduction for round two: draws `k₃`, keeps a lazy table for round one, runs `A` once
and asks one oracle query for each query of `A`, with one table lookup, at most one uniform
draw, one evaluation of `F` and three additions per query. -/
noncomputable def B2 (F : K → W → W) (A : OracleAdv (W × W) (W × W) Bool) : OracleAdv W W Bool :=
  .rand (PMF.uniformFintype K) fun k₃ =>
    (OracleAdv.simulate (impl2 F k₃) A []).bind fun x => .ret x.1

/-- The answer of `B3` to the query `p`: rounds one and two from the lazy tables `s`, round
three from the oracle. -/
noncomputable def impl3 (s : List (W × W) × List (W × W)) (p : W × W) :
    OracleAdv W W ((W × W) × (List (W × W) × List (W × W))) :=
  (lazyRound s.1 p.2).bind fun y₁ => (lazyRound s.2 (p.1 + y₁.1)).bind fun y₂ =>
    .query (p.2 + y₂.1) fun y₃ => .ret ((p.2 + y₂.1, p.1 + y₁.1 + y₃), (y₁.2, y₂.2))

/-- The reduction for round three: keeps lazy tables for rounds one and two, runs `A` once and
asks one oracle query for each query of `A`, with two table lookups, at most two uniform draws
and three additions per query. -/
noncomputable def B3 (A : OracleAdv (W × W) (W × W) Bool) : OracleAdv W W Bool :=
  (OracleAdv.simulate impl3 A ([], [])).bind fun x => .ret x.1

/-! ## General lemmas -/

omit [Fintype K] [Nonempty K] [AddCommGroup W] [DecidableEq W] [Fintype W] [Nonempty W] in
/-- A state map that commutes with every oracle call preserves the output distribution. -/
theorem map_fst_run_eq {S S' D R α : Type} (O : S → D → PMF (R × S)) (O' : S' → D → PMF (R × S'))
    (f : S → S') (hO : ∀ s d, (O s d).map (Prod.map id f) = O' (f s) d) (A : OracleAdv D R α)
    (s : S) : (OracleAdv.run O A s).map Prod.fst = (OracleAdv.run O' A (f s)).map Prod.fst := by
  rw [← OracleAdv.run_map_state O O' f hO A s, PMF.map_comp]
  rfl

omit [Fintype K] [Nonempty K] [AddCommGroup W] [DecidableEq W] [Fintype W] [Nonempty W] in
/-- The gap of two weighted sums is at most the weighted sum of the gaps. -/
theorem absDiff_tsum_mul_le {ι : Type} (w x y : ι → ℝ≥0∞) :
    absDiff (∑' i, w i * x i) (∑' i, w i * y i) ≤ ∑' i, w i * absDiff (x i) (y i) := by
  have key : ∀ u v : ι → ℝ≥0∞,
      ∑' i, w i * u i - ∑' i, w i * v i ≤ ∑' i, w i * absDiff (u i) (v i) := by
    intro u v
    rw [tsub_le_iff_right, ← tsum_add]
    refine tsum_le_tsum fun i => ?_
    rw [← mul_add]
    gcongr
    exact le_tsub_add.trans (add_le_add (le_sup_left : u i - v i ≤ absDiff (u i) (v i)) le_rfl)
  refine max_le (key x y) ((key y x).trans_eq (tsum_congr fun i => ?_))
  rw [absDiff_comm]

omit [Fintype K] [Nonempty K] [AddCommGroup W] [DecidableEq W] [Fintype W] [Nonempty W] in
/-- The uniform distribution is invariant under a bijection. -/
theorem uniformFintype_map_equiv {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b) fun a ha => by
    simp only [ite_eq_right_iff]
    intro h
    exact absurd (by simp [h]) ha]
  simp [PMF.uniformFintype_apply, Fintype.card_congr e]

omit [Fintype K] [Nonempty K] [AddCommGroup W] [DecidableEq W] [Fintype W] [Nonempty W] in
/-- Two uniform draws in sequence are one uniform pair. -/
theorem uniform_bind_map_eq {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (g : α → β → γ) :
    (PMF.uniformFintype α).bind (fun a => (PMF.uniformFintype β).map (g a)) =
      (PMF.uniformFintype (α × β)).map fun q => g q.1 q.2 := by
  rw [PMF.uniform_prod_eq_bind, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]

omit [Fintype K] [Nonempty K] [AddCommGroup W] [DecidableEq W] [Fintype W] [Nonempty W] in
/-- Images of one distribution under maps that agree at every point where one of them satisfies
`P` agree at every point satisfying `P`. -/
theorem map_apply_eq_of_agree {α β : Type} (μ : PMF α) (g₁ g₂ : α → β) (P : β → Prop)
    (h : ∀ a, P (g₁ a) ∨ P (g₂ a) → g₁ a = g₂ a) (b : β) (hb : P b) :
    μ.map g₁ b = μ.map g₂ b := by
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases h1 : b = g₁ a
  · have h2 := h a (Or.inl (h1 ▸ hb))
    subst h1
    simp [h2]
  · by_cases h2 : b = g₂ a
    · exact absurd (h2.trans (h a (Or.inr (h2 ▸ hb))).symm) h1
    · simp [h1, h2]

omit [Fintype K] [Nonempty K] [AddCommGroup W] [DecidableEq W] [Fintype W] [Nonempty W] in
/-- An image that misses the point `b` gives it probability zero. -/
theorem map_apply_eq_zero_of_ne {α β : Type} (μ : PMF α) (g : α → β) (b : β)
    (h : ∀ a, g a ≠ b) : μ.map g b = 0 := by
  rw [PMF.map_apply]
  simp [fun a => (h a).symm]

omit [Fintype K] [Nonempty K] [AddCommGroup W] [DecidableEq W] [Fintype W] [Nonempty W] in
/-- The probability of `true` under the first component. -/
theorem map_fst_apply_true {S : Type} (P : PMF (Bool × S)) :
    (P.map Prod.fst) true = P.toOuterMeasure {x | x.1 = true} := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  rfl

/-! ## Association lists -/

omit [Fintype K] [Nonempty K] [AddCommGroup W] [DecidableEq W] [Fintype W] [Nonempty W] in
/-- A lookup past a pair with another key. -/
theorem lookup_cons_of_ne {α β : Type} [DecidableEq α] {a k : α} (v : β) (l : List (α × β))
    (hk : a ≠ k) : ((k, v) :: l).lookup a = l.lookup a := by
  simp only [List.lookup, beq_false_of_ne hk]

omit [Fintype K] [Nonempty K] [AddCommGroup W] [DecidableEq W] [Fintype W] [Nonempty W] in
/-- A lookup that finds a value finds a recorded pair. -/
theorem mem_of_lookup_eq_some {α β : Type} [DecidableEq α] {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    obtain ⟨k, v⟩ := x
    by_cases hk : a = k
    · subst hk
      simp only [List.lookup_cons_self, Option.some.injEq] at h
      simp [h]
    · simp only [lookup_cons_of_ne _ _ hk] at h
      exact List.mem_cons_of_mem _ (ih h)

omit [Fintype K] [Nonempty K] [AddCommGroup W] [DecidableEq W] [Fintype W] [Nonempty W] in
/-- A lookup fails exactly at the keys that are not recorded. -/
theorem lookup_eq_none_iff {α β : Type} [DecidableEq α] (l : List (α × β)) (a : α) :
    l.lookup a = none ↔ a ∉ l.map Prod.fst := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨k, v⟩ := x
    by_cases hk : a = k
    · subst hk
      simp
    · simp [lookup_cons_of_ne _ _ hk, ih, hk]

omit [Fintype K] [Nonempty K] [AddCommGroup W] [DecidableEq W] [Fintype W] [Nonempty W] in
/-- In a table built from a list whose keys are distinct, the key of an element finds its
value. -/
theorem lookup_map_of_mem {α κ β : Type} [DecidableEq κ] (l : List α) (key : α → κ)
    (val : α → β) (hl : (l.map key).Nodup) {e : α} (he : e ∈ l) :
    (l.map fun x => (key x, val x)).lookup (key e) = some (val e) := by
  induction l with
  | nil => simp at he
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    by_cases hex : e = x
    · subst hex
      simp
    · have hel : e ∈ l := by simpa [hex] using he
      have hk : key e ≠ key x := fun h => hl.1 (h ▸ List.mem_map_of_mem hel)
      rw [List.map_cons, lookup_cons_of_ne _ _ hk]
      exact ih hl.2 hel

omit [Fintype K] [Nonempty K] [AddCommGroup W] [DecidableEq W] [Fintype W] [Nonempty W] in
/-- The keys of a table built from a list. -/
theorem map_fst_map_pair {α κ β : Type} (l : List α) (key : α → κ) (val : α → β) :
    (l.map fun x => (key x, val x)).map Prod.fst = l.map key := by
  simp [Function.comp_def]

/-! ## Lazy rounds -/

omit [Fintype K] [Nonempty K] [AddCommGroup W] in
/-- A lazily sampled round asks no query. -/
theorem isQueryBound_lazyRound (t : List (W × W)) (x : W) : (lazyRound t x).IsQueryBound 0 := by
  unfold lazyRound
  split <;> simp [OracleAdv.IsQueryBound]

omit [Fintype K] [Nonempty K] [AddCommGroup W] in
/-- A lazily sampled round runs as the lazy random function, whatever the oracle. -/
theorem run_lazyRound {U : Type} (O : U → W → PMF (W × U)) (t : List (W × W)) (x : W) (u : U) :
    OracleAdv.run O (lazyRound t x) u = (rfOracle t x).map fun z => (z, u) := by
  unfold lazyRound rfOracle
  cases t.lookup x with
  | some y => simp [PMF.pure_map]
  | none =>
    simp only [OracleAdv.run_rand, OracleAdv.run_ret, PMF.map_comp]
    rfl

omit [Fintype K] [Nonempty K] [AddCommGroup W] in
/-- The lazy random function as the image of one uniform value. -/
theorem rfOracle_eq_map_uniform (t : List (W × W)) (x : W) :
    rfOracle t x = (PMF.uniformFintype W).map fun y =>
      match t.lookup x with
      | some v => (v, t)
      | none => (y, (x, y) :: t) := by
  unfold rfOracle
  cases t.lookup x with
  | some v => exact (PMF.map_const _ _).symm
  | none => rfl

/-! ## Query bounds of the reductions -/

omit [DecidableEq W] [Fintype W] [Nonempty W] in
/-- `B1 F A` asks as many queries as `A`. -/
theorem isQueryBound_B1 (F : K → W → W) {A : OracleAdv (W × W) (W × W) Bool} {q : ℕ}
    (hA : A.IsQueryBound q) : (B1 F A).IsQueryBound q := by
  intro k₂ k₃
  have hs := OracleAdv.isQueryBound_simulate_mul (impl := impl1 F k₂ k₃) (c := 1)
    (fun _ _ _ => trivial) hA ()
  simpa using OracleAdv.isQueryBound_bind (f := fun x => OracleAdv.ret x.1) (n := 0) hs
    fun _ => trivial

/-- `B2 F A` asks as many queries as `A`. -/
theorem isQueryBound_B2 (F : K → W → W) {A : OracleAdv (W × W) (W × W) Bool} {q : ℕ}
    (hA : A.IsQueryBound q) : (B2 F A).IsQueryBound q := by
  intro k₃
  have himpl : ∀ t p, (impl2 F k₃ t p).IsQueryBound 1 := fun t p => by
    unfold impl2
    exact OracleAdv.isQueryBound_bind (m := 0) (n := 1) (isQueryBound_lazyRound t p.2)
      fun _ _ => trivial
  simpa using OracleAdv.isQueryBound_bind (f := fun x => OracleAdv.ret x.1) (n := 0)
    (OracleAdv.isQueryBound_simulate_mul himpl hA []) fun _ => trivial

/-- `B3 A` asks as many queries as `A`. -/
theorem isQueryBound_B3 {A : OracleAdv (W × W) (W × W) Bool} {q : ℕ}
    (hA : A.IsQueryBound q) : (B3 A).IsQueryBound q := by
  unfold B3
  have himpl : ∀ (s : List (W × W) × List (W × W)) (p : W × W), (impl3 s p).IsQueryBound 1 :=
    fun s p => by
      unfold impl3
      exact OracleAdv.isQueryBound_bind (m := 0) (n := 1) (isQueryBound_lazyRound s.1 p.2)
        fun y₁ => OracleAdv.isQueryBound_bind (m := 0) (n := 1)
          (isQueryBound_lazyRound s.2 (p.1 + y₁.1)) fun _ _ => trivial
  simpa using OracleAdv.isQueryBound_bind (f := fun x => OracleAdv.ret x.1) (n := 0)
    (OracleAdv.isQueryBound_simulate_mul himpl hA ([], [])) fun _ => trivial

/-! ## The computational hops -/

omit [DecidableEq W] [Fintype W] [Nonempty W] in
/-- Hop 1: the real game of the cipher is the real PRF game of `B1`. -/
theorem hop1 (F : K → W → W) (A : OracleAdv (W × W) (W × W) Bool) :
    realGame (feistel3 F) A = realGame F (B1 F A) := by
  unfold realGame B1
  congr 1
  simp only [PMF.uniform_prod_eq_bind, PMF.bind_bind, PMF.bind_map, OracleAdv.run_rand,
    PMF.map_bind, OracleAdv.run_simulate_fst, Function.comp_def]
  refine congrArg _ (funext fun k₁ => congrArg _ (funext fun k₂ => congrArg _
    (funext fun k₃ => ?_)))
  exact (map_fst_run_eq _ _ (fun _ => ()) (fun s d => by
    simp [OracleAdv.simOracle, impl1, keyedOracle, feistel3, feistelRound, PMF.pure_map])
    A ((), ())).symm

/-- Hop 2: the ideal PRF game of `B1` is the real PRF game of `B2`. -/
theorem hop2 (F : K → W → W) (A : OracleAdv (W × W) (W × W) Bool) :
    rfGame (B1 F A) = realGame F (B2 F A) := by
  unfold rfGame realGame B1 B2
  congr 1
  simp only [OracleAdv.run_rand, PMF.map_bind, OracleAdv.run_simulate_fst]
  refine congrArg _ (funext fun k₂ => congrArg _ (funext fun k₃ => ?_))
  refine map_fst_run_eq _ _ (fun s : Unit × List (W × W) => (s.2, ())) (fun s d => ?_) A ((), [])
  simp [OracleAdv.simOracle, impl1, impl2, keyedOracle, OracleAdv.run_bind, run_lazyRound,
    PMF.map_bind, PMF.bind_map, Function.comp_def, feistelRound, PMF.pure_map]

/-- Hop 3: the ideal PRF game of `B2` is the real PRF game of `B3`. -/
theorem hop3 (F : K → W → W) (A : OracleAdv (W × W) (W × W) Bool) :
    rfGame (B2 F A) = realGame F (B3 A) := by
  unfold rfGame realGame B2 B3
  congr 1
  simp only [OracleAdv.run_rand, PMF.map_bind, OracleAdv.run_simulate_fst]
  refine congrArg _ (funext fun k₃ => ?_)
  refine map_fst_run_eq _ _ (fun s : List (W × W) × List (W × W) => (s, ())) (fun s d => ?_) A
    ([], [])
  simp [OracleAdv.simOracle, impl2, impl3, keyedOracle, OracleAdv.run_bind, run_lazyRound,
    PMF.map_bind, PMF.bind_map, Function.comp_def, feistelRound, PMF.pure_map]

/-! ## The statistical hop -/

/-- Rounds two and three over lazy random functions with tables `s`, after the first-round
function `f₁`. -/
noncomputable def feistelRFOracle (f₁ : W → W) (s : List (W × W) × List (W × W)) (p : W × W) :
    PMF ((W × W) × (List (W × W) × List (W × W))) :=
  (rfOracle s.1 (p.1 + f₁ p.2)).bind fun y₂ => (rfOracle s.2 (p.2 + y₂.1)).map fun y₃ =>
    ((p.2 + y₂.1, p.1 + f₁ p.2 + y₃.1), (y₂.2, y₃.2))

/-- The tables of rounds two and three determined by `f₁` and the table `c` of the random
function on `W × W`. -/
def feistelTables (f₁ : W → W) (c : List ((W × W) × (W × W))) :
    List (W × W) × List (W × W) :=
  (c.map fun e => (e.1.1 + f₁ e.1.2, e.2.1 - e.1.2),
    c.map fun e => (e.2.1, e.2.2 - (e.1.1 + f₁ e.1.2)))

/-- A new query `d` whose second-round input `d.1 + f₁ d.2` is that of a recorded query. -/
def badX (f₁ : W → W) (c : List ((W × W) × (W × W))) (d : W × W)
    (_ : (W × W) × List ((W × W) × (W × W))) : Prop :=
  c.lookup d = none ∧ d.1 + f₁ d.2 ∈ c.map fun e => e.1.1 + f₁ e.1.2

/-- A new query whose answer repeats the first component (the third-round input) of a recorded
answer. -/
def badY (c : List ((W × W) × (W × W))) (d : W × W)
    (x : (W × W) × List ((W × W) × (W × W))) : Prop :=
  c.lookup d = none ∧ x.1.1 ∈ c.map fun e => e.2.1

instance (f₁ : W → W) (c d x) : Decidable (badX f₁ c d x) := by unfold badX; infer_instance

instance (c d) (x : (W × W) × List ((W × W) × (W × W))) : Decidable (badY c d x) := by
  unfold badY; infer_instance

/-- Rounds two and three from lazy tables after round one asked of the oracle. -/
noncomputable def implE (s : List (W × W) × List (W × W)) (p : W × W) :
    OracleAdv W W ((W × W) × (List (W × W) × List (W × W))) :=
  .query p.2 fun y₁ => (lazyRound s.1 (p.1 + y₁)).bind fun y₂ =>
    (lazyRound s.2 (p.2 + y₂.1)).bind fun y₃ =>
      .ret ((p.2 + y₂.1, p.1 + y₁ + y₃.1), (y₂.2, y₃.2))

/-- Lazy to eager for round one: the ideal PRF game of `B3` is the run of `A` against rounds
two and three over lazy random functions, averaged over a uniform first-round function. -/
theorem idealFeistel_eager (A : OracleAdv (W × W) (W × W) Bool) :
    rfGame (B3 A) = liftPMF ((PMF.uniformFintype (W → W)).bind fun f₁ =>
      (OracleAdv.run (feistelRFOracle f₁) A ([], [])).map Prod.fst) := by
  unfold rfGame B3
  congr 1
  rw [OracleAdv.run_simulate_fst]
  have h3 : (OracleAdv.run (OracleAdv.simOracle impl3 rfOracle) A (([], []), [])).map
      Prod.fst = (OracleAdv.run (OracleAdv.simOracle implE rfOracle) A (([], []), [])).map
        Prod.fst :=
    map_fst_run_eq _ _ (fun s : (List (W × W) × List (W × W)) × List (W × W) =>
      ((s.1.2, s.2), s.1.1)) (fun s d => by
      simp [OracleAdv.simOracle, impl3, implE, OracleAdv.run_bind, run_lazyRound,
        PMF.map_bind, PMF.bind_map, Function.comp_def, PMF.pure_map, add_assoc])
      A _
  have hE : ∀ f₁ : W → W, (OracleAdv.run (OracleAdv.simOracle implE
      (keyedOracle (fun f p => f p) f₁)) A (([], []), ())).map Prod.fst =
        (OracleAdv.run (feistelRFOracle f₁) A ([], [])).map Prod.fst := fun f₁ =>
    map_fst_run_eq _ _ (fun s : (List (W × W) × List (W × W)) × Unit => s.1) (fun s d => by
      simp [OracleAdv.simOracle, implE, keyedOracle, feistelRFOracle, OracleAdv.run_bind,
        run_lazyRound, PMF.map_bind, PMF.bind_map, Function.comp_def, PMF.pure_map]
      rfl) A _
  have hj := congrArg (PMF.map Prod.fst)
    (OracleAdv.uniform_bind_run_simOracle_keyed_joint implE A ([], []))
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hj
  rw [h3, ← hj]
  exact congrArg _ (funext hE)

/-! ## Identical until bad -/

/-- Tables `s` of rounds two and three are those of the log `c` of the random function on
`W × W`, and the second-round inputs and the third-round inputs of `c` are distinct. -/
def Consistent (f₁ : W → W) (s : List (W × W) × List (W × W))
    (c : List ((W × W) × (W × W))) : Prop :=
  s = feistelTables f₁ c ∧ (c.map fun e => e.1.1 + f₁ e.1.2).Nodup ∧ (c.map fun e => e.2.1).Nodup

instance (f₁ : W → W) (s c) : Decidable (Consistent f₁ s c) := by
  unfold Consistent; infer_instance

/-- The log of the random function on `W × W` after the query `d` answered by `r`. -/
def logStep (c : List ((W × W) × (W × W))) (d r : W × W) : List ((W × W) × (W × W)) :=
  match c.lookup d with
  | some _ => c
  | none => (d, r) :: c

/-- `feistelRFOracle f₁` with the log of queries and answers and a sticky flag, raised when the
tables before or after a call are not consistent with the log. -/
noncomputable def feistelLogOracle (f₁ : W → W)
    (st : (List (W × W) × List (W × W)) × List ((W × W) × (W × W)) × Bool) (d : W × W) :
    PMF ((W × W) × ((List (W × W) × List (W × W)) × List ((W × W) × (W × W)) × Bool)) :=
  (feistelRFOracle f₁ st.1 d).map fun x =>
    (x.1, (x.2, logStep st.2.1 d x.1,
      st.2.2 || !decide (Consistent f₁ st.1 st.2.1) ||
        !decide (Consistent f₁ x.2 (logStep st.2.1 d x.1))))

/-- The log of a state of `feistelLogOracle` and its flag, raised when the tables are not
consistent with the log. -/
def logView (f₁ : W → W)
    (st : (List (W × W) × List (W × W)) × List ((W × W) × (W × W)) × Bool) :
    List ((W × W) × (W × W)) × Bool :=
  (st.2.1, st.2.2 || !decide (Consistent f₁ st.1 st.2.1))

/-- At a recorded query, rounds two and three over tables consistent with the log return the
recorded answer. -/
theorem feistelRFOracle_eq_pure (f₁ : W → W) {s : List (W × W) × List (W × W)}
    {c : List ((W × W) × (W × W))} (hc : Consistent f₁ s c) {d r : W × W}
    (hd : c.lookup d = some r) : feistelRFOracle f₁ s d = PMF.pure (r, s) := by
  obtain ⟨rfl, hX, hY⟩ := hc
  have hmem := mem_of_lookup_eq_some hd
  have h2 : (feistelTables f₁ c).1.lookup (d.1 + f₁ d.2) = some (r.1 - d.2) :=
    lookup_map_of_mem c (fun e => e.1.1 + f₁ e.1.2) (fun e => e.2.1 - e.1.2) hX hmem
  have h3 : (feistelTables f₁ c).2.lookup r.1 = some (r.2 - (d.1 + f₁ d.2)) :=
    lookup_map_of_mem c (fun e => e.2.1) (fun e => e.2.2 - (e.1.1 + f₁ e.1.2)) hY hmem
  simp only [feistelRFOracle, rfOracle, h2, PMF.pure_bind, add_sub_cancel, h3, PMF.pure_map]

omit [Nonempty W] in
/-- The support of the lazy random function: a recorded point keeps the table, a new point is
recorded with its answer. -/
theorem mem_support_rfOracle {D R : Type} [DecidableEq D] [Fintype R] [Nonempty R]
    {t : List (D × R)} {d : D} {x : R × List (D × R)} (hx : x ∈ (rfOracle t d).support) :
    (t.lookup d = none ∧ x.2 = (d, x.1) :: t) ∨ (t.lookup d ≠ none ∧ x.2 = t) := by
  unfold rfOracle at hx
  cases h : t.lookup d with
  | some r =>
    rw [h] at hx
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hx
    simp [hx]
  | none =>
    rw [h] at hx
    simp only [PMF.support_map, Set.mem_image] at hx
    obtain ⟨r, -, rfl⟩ := hx
    simp

/-- One step of the coupling: from a log `c` with consistent tables, the flagged random function
on `W × W` and the logged Feistel rounds agree at every outcome without the flag. -/
theorem flagWhen_map_apply_eq (f₁ : W → W) (tab : List (W × W) × List (W × W))
    (c : List ((W × W) × (W × W))) (hc : Consistent f₁ tab c) (d : W × W)
    (p : (W × W) × (List ((W × W) × (W × W)) × Bool)) (hp : p.2.2 = false) :
    (OracleAdv.flagWhen (fun c d x => badX f₁ c d x ∨ badY c d x) rfOracle (c, false) d) p =
      ((feistelLogOracle f₁ (tab, c, false) d).map (Prod.map id (logView f₁))) p := by
  cases hd : c.lookup d with
  | some r =>
    have hrf : rfOracle c d = PMF.pure (r, c) := by simp [rfOracle, hd]
    congr 1
    simp [OracleAdv.flagWhen, feistelLogOracle, hrf, feistelRFOracle_eq_pure f₁ hc hd,
      PMF.pure_map, logStep, hd, badX, badY, logView, hc]
  | none =>
    by_cases hX : d.1 + f₁ d.2 ∈ c.map fun e => e.1.1 + f₁ e.1.2
    · rw [OracleAdv.flagWhen, feistelLogOracle, PMF.map_comp, map_apply_eq_zero_of_ne,
        map_apply_eq_zero_of_ne]
      · intro x hx
        rw [← hx] at hp
        simp [logView, logStep, hd, Consistent, hX] at hp
      · intro x hx
        rw [← hx] at hp
        simp [badX, hd, hX] at hp
    · obtain ⟨rfl, hXn, hYn⟩ := hc
      have h1 : (feistelTables f₁ c).1.lookup (d.1 + f₁ d.2) = none := by
        rw [lookup_eq_none_iff]
        simpa [feistelTables, Function.comp_def] using hX
      have hL : OracleAdv.flagWhen (fun c d x => badX f₁ c d x ∨ badY c d x) rfOracle (c, false) d =
          (PMF.uniformFintype (W × W)).map fun q : W × W =>
            ((d.2 + q.1, d.1 + f₁ d.2 + q.2), ((d, (d.2 + q.1, d.1 + f₁ d.2 + q.2)) :: c,
              decide (d.2 + q.1 ∈ c.map fun e => e.2.1))) := by
        simp only [OracleAdv.flagWhen, rfOracle, hd, PMF.map_comp]
        conv_lhs => rw [← uniformFintype_map_equiv
          ((Equiv.addLeft d.2).prodCongr (Equiv.addLeft (d.1 + f₁ d.2))), PMF.map_comp]
        congr 1
        funext q
        simp [badX, badY, hX, hd, Prod.map]
      rw [hL]
      simp only [feistelLogOracle, feistelRFOracle, PMF.map_comp]
      simp only [rfOracle_eq_map_uniform, h1, PMF.bind_map, PMF.map_comp, PMF.map_bind,
        Function.comp_def]
      rw [uniform_bind_map_eq]
      refine map_apply_eq_of_agree _ _ _ (fun b => b.2.2 = false) (fun q hq => ?_) p hp
      cases hY : (feistelTables f₁ c).2.lookup (d.2 + q.1) with
      | none =>
        have hYc : d.2 + q.1 ∉ c.map fun e => e.2.1 := by
          rw [lookup_eq_none_iff] at hY
          simpa [feistelTables, Function.comp_def] using hY
        simp [hYc, logView, logStep, hd, Consistent, feistelTables, hX, hXn, hYn]
      | some v =>
        have hYc : d.2 + q.1 ∈ c.map fun e => e.2.1 := by
          have := List.mem_map_of_mem (f := Prod.fst) (mem_of_lookup_eq_some hY)
          simpa [feistelTables, Function.comp_def] using this
        exfalso
        simp [hYc, logView, logStep, hd, Consistent, feistelTables] at hq

/-- Identical until bad: for every first-round function, the run against the random function on
`W × W` and the run against rounds two and three accept with probabilities that differ by at most
the probability of a `badX` or `badY` transition of the first. -/
theorem feistel_absDiff_le_bad (f₁ : W → W) (A : OracleAdv (W × W) (W × W) Bool) :
    absDiff (((OracleAdv.run rfOracle A []).map Prod.fst) true)
        (((OracleAdv.run (feistelRFOracle f₁) A ([], [])).map Prod.fst) true) ≤
      (OracleAdv.run (OracleAdv.flagWhen (fun c d x => badX f₁ c d x ∨ badY c d x) rfOracle) A
        ([], false)).toOuterMeasure {y | y.2.2 = true} := by
  have hacc := OracleAdv.accept_absDiff_le_bad
    (OracleAdv.flagWhen (fun c d x => badX f₁ c d x ∨ badY c d x) rfOracle)
    (feistelLogOracle f₁) id (logView f₁) Prod.snd
    (fun s d hs z hz => by
      simp only [OracleAdv.flagWhen, PMF.support_map, Set.mem_image] at hz
      obtain ⟨x, -, rfl⟩ := hz
      simp_all)
    (fun s d hs z hz => by
      simp only [feistelLogOracle, PMF.support_map, Set.mem_image] at hz
      obtain ⟨x, -, rfl⟩ := hz
      simp only [logView] at hs ⊢
      grind)
    (fun s₁ s₂ d hs hb r u hu => by
      obtain ⟨tab, c, b₂⟩ := s₂
      obtain ⟨c₁, b₁⟩ := s₁
      simp only [id, logView, Prod.mk.injEq] at hs hb
      obtain ⟨hc₁, hb₁⟩ := hs
      subst hc₁ hb
      obtain ⟨hb₂, hc⟩ : b₂ = false ∧ Consistent f₁ tab c₁ := by
        have h' := hb₁.symm
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at h'
        exact h'
      subst hb₂
      rw [Prod.map_id, PMF.map_id]
      exact flagWhen_map_apply_eq f₁ tab c₁ hc d (r, u) hu)
    A ([], false) (([], []), [], false) (by simp [logView, Consistent, feistelTables])
  have e1 : (OracleAdv.run (OracleAdv.flagWhen (fun c d x => badX f₁ c d x ∨ badY c d x)
      rfOracle) A ([], false)).map Prod.fst = (OracleAdv.run rfOracle A []).map Prod.fst := by
    rw [← OracleAdv.run_flagWhen_map (fun c d x => badX f₁ c d x ∨ badY c d x) rfOracle A []
      false, PMF.map_comp]
    rfl
  have e2 : (OracleAdv.run (feistelLogOracle f₁) A (([], []), [], false)).map Prod.fst =
      (OracleAdv.run (feistelRFOracle f₁) A ([], [])).map Prod.fst :=
    map_fst_run_eq _ _
      (fun st : (List (W × W) × List (W × W)) × List ((W × W) × (W × W)) × Bool => st.1)
      (fun st d => by
      simp only [feistelLogOracle, PMF.map_comp]
      exact PMF.map_id _) A _
  rw [e1, e2] at hacc
  refine hacc.trans (le_of_eq ?_)
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  rfl

/-! ## The uniqueness step -/

omit [AddCommGroup W] in
/-- The keys of a table of the lazy random function stay distinct. -/
theorem run_rfOracle_keys_nodup {α : Type} (A : OracleAdv (W × W) (W × W) α) :
    ∀ y ∈ (OracleAdv.run rfOracle A ([] : List ((W × W) × (W × W)))).support,
      (y.2.map Prod.fst).Nodup :=
  OracleAdv.run_support_inv rfOracle (fun t => (t.map Prod.fst).Nodup)
    (fun s d x hs hx => by
      rcases mem_support_rfOracle hx with ⟨hl, h⟩ | ⟨-, h⟩
      · rw [h, List.map_cons, List.nodup_cons]
        exact ⟨(lookup_eq_none_iff _ _).mp hl, hs⟩
      · rw [h]
        exact hs) A [] (by simp)

omit [AddCommGroup W] in
/-- The table of the lazy random function after at most `q` queries has at most `q` entries. -/
theorem run_rfOracle_length_le {α : Type} (A : OracleAdv (W × W) (W × W) α) (q : ℕ)
    (hA : A.IsQueryBound q) :
    ∀ y ∈ (OracleAdv.run rfOracle A ([] : List ((W × W) × (W × W)))).support,
      y.2.length ≤ q := by
  intro y hy
  have h := OracleAdv.run_card_le_of_mem_support rfOracle List.length (fun _ => 1)
    (fun s d x hx => by
      rcases mem_support_rfOracle hx with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]) A q
    hA.isQueryBoundBy_one [] y hy
  simpa using h

/-- The flag of `badX f₁` is set exactly when the final table has two recorded queries with the
same second-round input. -/
theorem run_flagWhen_badX_eq (f₁ : W → W) {α : Type} (A : OracleAdv (W × W) (W × W) α) :
    (OracleAdv.run (OracleAdv.flagWhen (badX f₁) rfOracle) A ([], false)).toOuterMeasure
        {y | y.2.2 = true} =
      (OracleAdv.run rfOracle A []).toOuterMeasure
        {y | ¬ (y.2.map fun e => e.1.1 + f₁ e.1.2).Nodup} := by
  have hinv := OracleAdv.run_support_inv (OracleAdv.flagWhen (badX f₁) rfOracle)
    (fun st => (st.1.map Prod.fst).Nodup ∧
      (st.2 = true ↔ ¬ (st.1.map fun e => e.1.1 + f₁ e.1.2).Nodup))
    (fun st d x hst hx => by
      simp only [OracleAdv.flagWhen, PMF.support_map, Set.mem_image] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      rcases mem_support_rfOracle hz with ⟨hl, h⟩ | ⟨hl, h⟩
      · have hk := (lookup_eq_none_iff _ _).mp hl
        simp only [h, List.map_cons, List.nodup_cons, badX, hl, true_and]
        grind
      · simp only [h, badX, hl, false_and, decide_false, Bool.or_false]
        exact hst) A ([], false) (by simp)
  rw [← OracleAdv.run_flagWhen_map (badX f₁) rfOracle A [] false, PMF.toOuterMeasure_map_apply]
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext y
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Prod.map_snd]
  constructor
  · rintro ⟨h, hy⟩
    exact ⟨(hinv y hy).2.mp h, hy⟩
  · rintro ⟨h, hy⟩
    exact ⟨(hinv y hy).2.mpr h, hy⟩

/-- Uniqueness step: `(a, b) ↦ a + f₁ b` is a universal hash for a uniform `f₁`, and the run
against the random function on `W × W` does not depend on `f₁`; two distinct queries among `q`
have the same second-round input with probability at most `q (q - 1) / 2 / |W|`. -/
theorem badX_le (A : OracleAdv (W × W) (W × W) Bool) (q : ℕ) (hA : A.IsQueryBound q) :
    ∑' f₁ : W → W, PMF.uniformFintype (W → W) f₁ *
      (OracleAdv.run (OracleAdv.flagWhen (badX f₁) rfOracle) A
        ([], false)).toOuterMeasure {y | y.2.2 = true} ≤
      ((q * (q - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card W := by
  set Q := OracleAdv.run rfOracle A ([] : List ((W × W) × (W × W))) with hQ
  simp_rw [run_flagWhen_badX_eq]
  simp only [PMF.toOuterMeasure_apply, Set.indicator_apply, Set.mem_ofPred_eq]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  calc ∑' y, ∑' f₁ : W → W, PMF.uniformFintype (W → W) f₁ *
        (if ¬ (y.2.map fun e => e.1.1 + f₁ e.1.2).Nodup then Q y else 0)
      = ∑' y, Q y * (PMF.uniformFintype (W → W)).toOuterMeasure
          {f₁ | ¬ ((y.2.map Prod.fst).map fun x => x.1 + f₁ x.2).Nodup} := by
        refine tsum_congr fun y => ?_
        rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun f₁ => ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, List.map_map, Function.comp_def]
        split_ifs <;> ring
    _ ≤ ∑' y, Q y * (((q * (q - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card W) := by
        refine tsum_le_tsum fun y => ?_
        by_cases hy : Q y = 0
        · simp [hy]
        have hys : y ∈ Q.support := (PMF.mem_support_iff _ _).mpr hy
        have hl : (y.2.map Prod.fst).length ≤ q := by
          rw [List.length_map]
          exact run_rfOracle_length_le A q hA y hys
        gcongr
        exact (uniform_toOuterMeasure_not_nodup_map_add_le _
          (run_rfOracle_keys_nodup A y hys)).trans
          (ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.div_le_div_right
            (Nat.mul_le_mul hl (Nat.sub_le_sub_right hl 1)))) _)
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-! ## The birthday step -/

omit [AddCommGroup W] [DecidableEq W] in
/-- The first component of a uniform pair lies in the list `l` with probability at most
`|l| / |W|`. -/
theorem uniform_toOuterMeasure_fst_mem_le (l : List W) :
    (PMF.uniformFintype (W × W)).toOuterMeasure {r | r.1 ∈ l} ≤
      l.length * (Fintype.card W : ℝ≥0∞)⁻¹ := by
  classical
  induction l with
  | nil => simp
  | cons y l ih =>
    have hy : (PMF.uniformFintype (W × W)).toOuterMeasure {r | r.1 = y} =
        (Fintype.card W : ℝ≥0∞)⁻¹ := by
      rw [show {r : W × W | r.1 = y} = Prod.fst ⁻¹' {y} from rfl,
        ← PMF.toOuterMeasure_map_apply, PMF.map_uniform_fst,
        PMF.toOuterMeasure_apply_singleton, PMF.uniformFintype_apply]
    calc _ ≤ (PMF.uniformFintype (W × W)).toOuterMeasure ({r | r.1 = y} ∪ {r | r.1 ∈ l}) :=
          MeasureTheory.measure_mono fun r hr => by simpa using hr
      _ ≤ _ := MeasureTheory.measure_union_le _ _
      _ ≤ (Fintype.card W : ℝ≥0∞)⁻¹ + l.length * (Fintype.card W : ℝ≥0∞)⁻¹ :=
          add_le_add hy.le ih
      _ = _ := by
          rw [List.length_cons]
          push_cast
          ring

omit [AddCommGroup W] in
/-- Birthday bound for `badY` from the table `t`: an adversary asking at most `n` queries sets
the flag with probability at most `(∑ i < n, (|t| + i)) / |W|`. -/
theorem run_flagWhen_badY_le {α : Type} (A : OracleAdv (W × W) (W × W) α) (n : ℕ)
    (hA : A.IsQueryBound n) (t : List ((W × W) × (W × W))) :
    (OracleAdv.run (OracleAdv.flagWhen badY rfOracle) A (t, false)).toOuterMeasure
        {y | y.2.2 = true} ≤
      ((∑ i ∈ Finset.range n, (t.length + i) : ℕ) : ℝ≥0∞) * (Fintype.card W : ℝ≥0∞)⁻¹ := by
  induction A generalizing n t with
  | ret a => simp [PMF.toOuterMeasure_pure_apply]
  | rand p k ih =>
    rw [OracleAdv.run_rand, PMF.toOuterMeasure_bind_apply]
    calc ∑' b, p b * (OracleAdv.run (OracleAdv.flagWhen badY rfOracle) (k b)
          (t, false)).toOuterMeasure {y | y.2.2 = true}
        ≤ ∑' b, p b * (((∑ i ∈ Finset.range n, (t.length + i) : ℕ) : ℝ≥0∞) *
            (Fintype.card W : ℝ≥0∞)⁻¹) :=
          tsum_le_tsum fun b => by gcongr; exact ih b n (hA b) t
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | query d k ih =>
    cases n with
    | zero => exact hA.elim
    | succ n =>
    have hk : ∀ r, (k r).IsQueryBound n := hA
    cases hlook : t.lookup d with
    | some r =>
      have hO : OracleAdv.flagWhen badY rfOracle (t, false) d = PMF.pure (r, (t, false)) := by
        simp [OracleAdv.flagWhen, rfOracle, hlook, badY, PMF.pure_map]
      rw [OracleAdv.run_query, hO, PMF.pure_bind]
      exact (ih r n (hk r) t).trans (mul_le_mul_left (Nat.cast_le.mpr
        (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (Nat.le_succ n)))) _)
    | none =>
      have hO : OracleAdv.flagWhen badY rfOracle (t, false) d =
          (PMF.uniformFintype (W × W)).map fun r =>
            (r, ((d, r) :: t, decide (r.1 ∈ t.map fun e => e.2.1))) := by
        simp [OracleAdv.flagWhen, rfOracle, hlook, badY, PMF.map_comp, Function.comp_def]
      rw [OracleAdv.run_query, hO, PMF.bind_map, PMF.toOuterMeasure_bind_apply]
      set B : ℝ≥0∞ := ((∑ i ∈ Finset.range n, ((t.length + 1) + i) : ℕ) : ℝ≥0∞) *
        (Fintype.card W : ℝ≥0∞)⁻¹
      have hterm : ∀ r : W × W, (OracleAdv.run (OracleAdv.flagWhen badY rfOracle) (k r)
          ((d, r) :: t, decide (r.1 ∈ t.map fun e => e.2.1))).toOuterMeasure
            {y | y.2.2 = true} ≤ (if r.1 ∈ t.map (fun e => e.2.1) then 1 else 0) + B := by
        intro r
        by_cases hr : r.1 ∈ t.map fun e => e.2.1
        · simp only [hr, decide_true, ite_true]
          exact ((MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq
            ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _))).trans le_self_add
        · simp only [hr, decide_false, ite_false, zero_add]
          have h := ih r n (hk r) ((d, r) :: t)
          rwa [List.length_cons] at h
      calc ∑' r, PMF.uniformFintype (W × W) r * (OracleAdv.run (OracleAdv.flagWhen badY rfOracle)
            (k r) ((d, r) :: t, decide (r.1 ∈ t.map fun e => e.2.1))).toOuterMeasure
              {y | y.2.2 = true}
          ≤ ∑' r, PMF.uniformFintype (W × W) r *
              ((if r.1 ∈ t.map (fun e => e.2.1) then 1 else 0) + B) :=
            tsum_le_tsum fun r => by gcongr; exact hterm r
        _ = (PMF.uniformFintype (W × W)).toOuterMeasure {r | r.1 ∈ t.map fun e => e.2.1} + B := by
            simp_rw [mul_add]
            rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
              PMF.toOuterMeasure_apply]
            congr 1
            refine tsum_congr fun r => ?_
            simp [Set.indicator_apply]
        _ ≤ (t.map fun e => e.2.1).length * (Fintype.card W : ℝ≥0∞)⁻¹ + B := by
            gcongr
            exact uniform_toOuterMeasure_fst_mem_le _
        _ = _ := by
            have hs : (∑ i ∈ Finset.range (n + 1), (t.length + i) : ℕ) =
                t.length + ∑ i ∈ Finset.range n, ((t.length + 1) + i) := by
              rw [Finset.sum_range_succ', add_zero, add_comm]
              congr 1
              exact Finset.sum_congr rfl fun i _ => by ring
            rw [hs, List.length_map, Nat.cast_add, add_mul]

omit [AddCommGroup W] in
/-- Birthday step: the first components of the answers of the random function on `W × W` to
`q` queries collide with probability at most `q (q - 1) / 2 / |W|`. -/
theorem badY_le (A : OracleAdv (W × W) (W × W) Bool) (q : ℕ) (hA : A.IsQueryBound q) :
    (OracleAdv.run (OracleAdv.flagWhen badY rfOracle) A
        ([], false)).toOuterMeasure {y | y.2.2 = true} ≤
      ((q * (q - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card W := by
  have h := run_flagWhen_badY_le A q hA []
  simp only [List.length_nil, zero_add, Finset.sum_range_id] at h
  rwa [ENNReal.div_eq_inv_mul, mul_comm]

/-- The statistical hop: three lazy random functions in a Feistel network against one random
function on `W × W`. -/
theorem stat_hop (A : OracleAdv (W × W) (W × W) Bool) (q : ℕ) (hA : A.IsQueryBound q) :
    Advantage (rfGame (B3 A)) (rfGame A) ≤
      2 * (((q * (q - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card W) := by
  have h0 : prTrue (rfGame (B3 A)) Heap.empty = ∑' f₁, PMF.uniformFintype (W → W) f₁ *
      ((OracleAdv.run (feistelRFOracle f₁) A ([], [])).map Prod.fst) true := by
    rw [idealFeistel_eager, ← PMF.map_bind, prTrue_liftPMF_map, PMF.toOuterMeasure_bind_apply]
    simp only [map_fst_apply_true]
  have h1 : prTrue (rfGame A) Heap.empty = ∑' f₁, PMF.uniformFintype (W → W) f₁ *
      ((OracleAdv.run rfOracle A ([] : List ((W × W) × (W × W)))).map Prod.fst) true := by
    rw [rfGame, prTrue_liftPMF_map, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
      map_fst_apply_true]
  change absDiff (prTrue (rfGame (B3 A)) Heap.empty) (prTrue (rfGame A) Heap.empty) ≤ _
  rw [h0, h1]
  refine (absDiff_tsum_mul_le _ _ _).trans ?_
  calc ∑' f₁, PMF.uniformFintype (W → W) f₁ *
        absDiff (((OracleAdv.run (feistelRFOracle f₁) A ([], [])).map Prod.fst) true)
          (((OracleAdv.run rfOracle A []).map Prod.fst) true)
      ≤ ∑' f₁, PMF.uniformFintype (W → W) f₁ *
          ((OracleAdv.run (OracleAdv.flagWhen (badX f₁) rfOracle) A
            ([], false)).toOuterMeasure {y | y.2.2 = true} +
          (OracleAdv.run (OracleAdv.flagWhen badY rfOracle) A
            ([], false)).toOuterMeasure {y | y.2.2 = true}) :=
        tsum_le_tsum fun f₁ => by
          gcongr
          rw [absDiff_comm]
          exact (feistel_absDiff_le_bad f₁ A).trans (OracleAdv.run_flagWhen_or_le _ _ _ A _)
    _ = ∑' f₁, PMF.uniformFintype (W → W) f₁ *
          (OracleAdv.run (OracleAdv.flagWhen (badX f₁) rfOracle) A
            ([], false)).toOuterMeasure {y | y.2.2 = true} +
          (OracleAdv.run (OracleAdv.flagWhen badY rfOracle) A
            ([], false)).toOuterMeasure {y | y.2.2 = true} := by
        simp_rw [mul_add]
        rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ _ := (add_le_add (badX_le A q hA) (badY_le A q hA)).trans_eq (two_mul _).symm

/-! ## The theorem -/

/-- **Luby-Rackoff, three rounds.** For every adversary `A` with at most `q` adaptive forward
queries, the PRP advantage of `A` against the three-round Feistel cipher over `F` is at most the
PRF advantages of the reductions `B1 F A`, `B2 F A`, `B3 A` against `F`, plus
`q (q - 1) / |W|` for the two collision events and `q (q - 1) / 2 / |W|²` for the switch from a
random function to a random permutation on `W × W`. -/
theorem luby_rackoff (F : K → W → W) (A : OracleAdv (W × W) (W × W) Bool) (q : ℕ)
    (hA : A.IsQueryBound q) :
    PRP_q_Advantage (feistel3 F) A ≤
      PRF_q_Advantage F (B1 F A) + PRF_q_Advantage F (B2 F A) + PRF_q_Advantage F (B3 A) +
        2 * (((q * (q - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card W) +
        ((q * (q - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card (W × W) := by
  have h1 : Advantage (realGame (feistel3 F) A) (rfGame (B1 F A)) = PRF_q_Advantage F (B1 F A) := by
    rw [hop1]; rfl
  have h2 : Advantage (rfGame (B1 F A)) (rfGame (B2 F A)) = PRF_q_Advantage F (B2 F A) := by
    rw [hop2]; rfl
  have h3 : Advantage (rfGame (B2 F A)) (rfGame (B3 A)) = PRF_q_Advantage F (B3 A) := by
    rw [hop3]; rfl
  have h4 := stat_hop A q hA
  have h5 : Advantage (rfGame A) (rpGame A) ≤
      ((q * (q - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card (W × W) := RF_RP_Advantage_le A q hA
  have t1 := advantage_triangle (realGame (feistel3 F) A) (rfGame A) (rpGame A)
  have t2 := advantage_triangle (realGame (feistel3 F) A) (rfGame (B3 A)) (rfGame A)
  have t3 := advantage_triangle (realGame (feistel3 F) A) (rfGame (B2 F A)) (rfGame (B3 A))
  have t4 := advantage_triangle (realGame (feistel3 F) A) (rfGame (B1 F A)) (rfGame (B2 F A))
  rw [← h1, ← h2, ← h3]
  exact t1.trans (add_le_add (t2.trans (add_le_add (t3.trans (add_le_add t4 le_rfl)) h4)) h5)

end CatCrypt.Crypto.LubyRackoff
