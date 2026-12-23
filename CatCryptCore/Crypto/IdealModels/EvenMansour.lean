/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.IdealModels.IdealPermutation

/-!
# The single-key Even–Mansour cipher in the ideal permutation model

Over a finite additive group `B`, the single-key Even–Mansour cipher with key `k`
and public permutation `π` is `E_k x = π (x + k) + k`, with inverse
`E_k⁻¹ y = π⁻¹ (y - k) - k`. Over `B = (ZMod 2)ⁿ` the group operation is XOR.

The adversary asks construction queries (forward and inverse queries to `E_k`) and
permutation queries (forward and inverse queries to `π`). In the real game `k` is
uniform and `π` a uniformly random permutation; in the ideal game the construction
is a second uniformly random permutation `σ`, independent of `π`.

## Main definitions

* `EMQuery B` — `inl q` is a construction query, `inr q` a permutation query
* `costE`, `costP` — the construction and permutation query counts
* `emPerm π k` — the Even–Mansour permutation
* `emRealGame A`, `emIdealGame A`, `emAdvantage A` — the games and the advantage
* `emRealGameOf ι A` — the real game with the key drawn from a finite type `K` and placed
  in `B` by `ι`

## Main results

* `emAdvantage_le` — for an adversary with at most `q_E` construction queries and
  at most `q_P` permutation queries, `emAdvantage A ≤ 2 q_E q_P / |B|`
  (Even–Mansour 1997; Dunkelman–Keller–Shamir 2012)
* `emAdvantageOf_le` — for an injection `ι : K → B`, the same adversary has advantage
  at most `2 q_E q_P / |K|` against the key `ι k` for uniform `k`

## Proof

Both games are run lazily on the transcript `(tE, tP)` of answered construction and
permutation pairs. The real lazy oracle answers from one lazy permutation table
`comb k (tE, tP) = tP ++ tE.map (x, y ↦ (x + k, y - k))`, and equals the eager real
game by `run_lazy_eq_eager` (`run_realOracle_eq_eager`). The ideal lazy oracle
answers from two independent lazy permutations (`run_idealOracle_eq_eager`).

`Bad k (tE, tP)` holds when a construction pair `(x, y)` and a permutation pair
`(u, v)` satisfy `u = x + k` or `v = y - k`. Flagged versions of both oracles set
the flag on `Bad k`; the real one samples a fresh value as the ideal one does and
resamples it, setting the flag, when it collides with the other table
(`freshDist_bind_resample`). The flagged oracles agree on every transition into an
unflagged state (`realFlag_apply_false`), so for each key the real and ideal
probabilities of `true` differ by at most the ideal flag probability. The ideal
flag equals `Bad k` of the ideal transcript, which does not depend on `k`; a
transcript with `a` construction and `b` permutation pairs is bad for at most
`2ab` keys, and averaging over `k` gives the bound.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.IdealModels.EvenMansour

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.PRPPRF CatCrypt.Crypto.IdealModels
open scoped ENNReal

/-- An Even–Mansour query: `inl q` to the construction, `inr q` to the permutation. -/
abbrev EMQuery (B : Type) := PermQuery B ⊕ PermQuery B

/-- The transcript of answered construction and permutation pairs. -/
abbrev EMTables (B : Type) := List (B × B) × List (B × B)

variable {B : Type}

/-- Construction queries count one. -/
def costE : EMQuery B → ℕ
  | .inl _ => 1
  | .inr _ => 0

/-- Permutation queries count one. -/
def costP : EMQuery B → ℕ
  | .inl _ => 0
  | .inr _ => 1

variable [AddCommGroup B]

/-- The Even–Mansour permutation `x ↦ π (x + k) + k`. -/
def emPerm (π : Equiv.Perm B) (k : B) : Equiv.Perm B :=
  (Equiv.addRight k).trans (π.trans (Equiv.addRight k))

theorem emPerm_apply (π : Equiv.Perm B) (k x : B) : emPerm π k x = π (x + k) + k := rfl

theorem emPerm_symm_apply (π : Equiv.Perm B) (k y : B) :
    (emPerm π k).symm y = π.symm (y - k) - k := by
  simp [emPerm, sub_eq_add_neg]

/-- The real answers for key `k` and permutation `π`. -/
def realAnswer (kπ : B × Equiv.Perm B) : EMQuery B → B
  | .inl q => permAnswer (emPerm kπ.2 kπ.1) q
  | .inr q => permAnswer kπ.2 q

/-- The ideal answers for independent permutations `σ` (construction) and `π`. -/
def idealAnswer (σπ : Equiv.Perm B × Equiv.Perm B) : EMQuery B → B
  | .inl q => permAnswer σπ.1 q
  | .inr q => permAnswer σπ.2 q

variable [DecidableEq B] [Fintype B]

/-- The real game: uniform key and permutation. -/
noncomputable def emRealGame (A : OracleAdv (EMQuery B) B Bool) : SPComp Bool :=
  liftPMF ((PMF.uniformFintype B).bind fun k =>
    (PMF.uniformFintype (Equiv.Perm B)).bind fun π =>
      (OracleAdv.run (eagerOracle realAnswer (k, π)) A ()).map Prod.fst)

/-- The ideal game: two independent uniform permutations. -/
noncomputable def emIdealGame (A : OracleAdv (EMQuery B) B Bool) : SPComp Bool :=
  liftPMF ((PMF.uniformFintype (Equiv.Perm B)).bind fun σ =>
    (PMF.uniformFintype (Equiv.Perm B)).bind fun π =>
      (OracleAdv.run (eagerOracle idealAnswer (σ, π)) A ()).map Prod.fst)

/-- The Even–Mansour PRP advantage in the ideal permutation model. -/
noncomputable def emAdvantage (A : OracleAdv (EMQuery B) B Bool) : ℝ≥0∞ :=
  Advantage (emRealGame A) (emIdealGame A)

/-! ## Lazy oracles on transcripts -/

/-- Record the answer `a` to a query in the transcript. -/
def record (s : EMTables B) : EMQuery B → B → EMTables B
  | .inl q, a => (recordPair q a :: s.1, s.2)
  | .inr q, a => (s.1, recordPair q a :: s.2)

/-- The ideal lazy oracle: construction and permutation queries go to two
independent lazy permutations. -/
noncomputable def idealOracle (s : EMTables B) : EMQuery B → PMF (B × EMTables B)
  | .inl q => (permOracle s.1 q).map fun z => (z.1, record s (.inl q) z.1)
  | .inr q => (permOracle s.2 q).map fun z => (z.1, record s (.inr q) z.1)

/-- A construction pair `(x, y)` as the pair `(x + k, y - k)` of the public
permutation. -/
def shift (k : B) (p : B × B) : B × B := (p.1 + k, p.2 - k)

/-- The public-permutation table determined by a real transcript. -/
def comb (k : B) (s : EMTables B) : List (B × B) := s.2 ++ s.1.map (shift k)

/-- The permutation query that answers a real query. -/
def realQuery (k : B) : EMQuery B → PermQuery B
  | .inl (.fwd x) => .fwd (x + k)
  | .inl (.inv y) => .inv (y - k)
  | .inr q => q

/-- The real answer computed from the answer of the permutation query. -/
def realOut (k : B) : EMQuery B → B → B
  | .inl (.fwd _), r => r + k
  | .inl (.inv _), r => r - k
  | .inr _, r => r

/-- The real lazy oracle: answer from the lazy permutation on `comb k s` and record
the answer in the transcript. -/
noncomputable def realOracle (k : B) (s : EMTables B) (q : EMQuery B) :
    PMF (B × EMTables B) :=
  (permOracle (comb k s) (realQuery k q)).map fun z =>
    (realOut k q z.1, record s q (realOut k q z.1))

omit [DecidableEq B] [Fintype B] in
theorem realAnswer_eq (k : B) (π : Equiv.Perm B) (q : EMQuery B) :
    realAnswer (k, π) q = realOut k q (permAnswer π (realQuery k q)) := by
  rcases q with (_ | _) | (_ | _) <;>
    solve_by_elim [emPerm_apply, emPerm_symm_apply]

omit [DecidableEq B] [Fintype B] in
theorem mem_comb_record (k : B) (s : EMTables B) (q : EMQuery B) (r : B) (p : B × B) :
    p ∈ recordPair (realQuery k q) r :: comb k s ↔ p ∈ comb k (record s q (realOut k q r)) := by
  rcases q with (_ | _) | (_ | _) <;>
    simp [comb, record, realQuery, realOut, recordPair, shift] <;> tauto

theorem realOracle_step (k : B) (s : EMTables B) (q : EMQuery B)
    (hs : (consistent (comb k s)).Nonempty) :
    ((tableDist (comb k s)).bind fun π => PMF.pure (realAnswer (k, π) q, π)) =
      (realOracle k s q).bind fun x => (tableDist (comb k x.2)).map fun π => (x.1, π) := by
  have h := congrArg (PMF.map (Prod.map (realOut k q) id))
    (permOracle_step_record (comb k s) (realQuery k q) hs)
  simp only [PMF.map_bind, PMF.pure_map, PMF.map_comp] at h
  simp only [realAnswer_eq, realOracle, PMF.bind_map]
  refine (congrArg _ (funext fun π => ?_)).trans
    (h.trans (PMF.bind_congr_support _ _ _ fun z _ => ?_))
  · rfl
  · rw [tableDist_congr (mem_comb_record k s q z.1)]
    rfl

theorem realOracle_reachable (k : B) (s : EMTables B) (q : EMQuery B)
    (hs : (consistent (comb k s)).Nonempty) :
    ∀ x ∈ (realOracle k s q).support, (consistent (comb k x.2)).Nonempty := by
  intro x hx
  rw [realOracle, PMF.support_map] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  rw [← consistent_congr (mem_comb_record k s q z.1)]
  exact consistent_record_nonempty _ _ hs z hz

/-- The distribution of the pair of permutations given an ideal transcript. -/
noncomputable def idealDist (s : EMTables B) : PMF (Equiv.Perm B × Equiv.Perm B) :=
  (tableDist s.1).bind fun σ => (tableDist s.2).map fun π => (σ, π)

theorem idealOracle_step (s : EMTables B) (q : EMQuery B)
    (hs : (consistent s.1).Nonempty ∧ (consistent s.2).Nonempty) :
    ((idealDist s).bind fun σπ => PMF.pure (idealAnswer σπ q, σπ)) =
      (idealOracle s q).bind fun x => (idealDist x.2).map fun σπ => (x.1, σπ) := by
  rcases q with q | q
  · have h := congrArg (fun p : PMF (B × Equiv.Perm B) => p.bind fun y =>
      (tableDist s.2).map fun π => (y.1, (y.2, π))) (permOracle_step_record s.1 q hs.1)
    simp only [PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def] at h
    simp only [idealDist, idealOracle, idealAnswer, record, PMF.bind_bind, PMF.bind_map,
      PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact h
  · have h := congrArg (fun p : PMF (B × Equiv.Perm B) => p.bind fun y =>
      (tableDist s.1).map fun σ => (y.1, (σ, y.2))) (permOracle_step_record s.2 q hs.2)
    simp only [PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def] at h
    simp only [idealDist, idealOracle, idealAnswer, record, PMF.bind_bind, PMF.bind_map,
      PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [PMF.bind_comm]
    refine h.trans (congrArg _ (funext fun z => ?_))
    exact PMF.bind_comm _ _ _

theorem idealOracle_reachable (s : EMTables B) (q : EMQuery B)
    (hs : (consistent s.1).Nonempty ∧ (consistent s.2).Nonempty) :
    ∀ x ∈ (idealOracle s q).support, (consistent x.2.1).Nonempty ∧ (consistent x.2.2).Nonempty := by
  intro x hx
  rcases q with q | q <;> rw [idealOracle, PMF.support_map] at hx <;> obtain ⟨z, hz, rfl⟩ := hx
  · exact ⟨consistent_record_nonempty _ _ hs.1 z hz, hs.2⟩
  · exact ⟨hs.1, consistent_record_nonempty _ _ hs.2 z hz⟩

variable {α : Type}

/-- The real lazy oracle from the empty transcript has the output distribution of
the eager real oracle on a uniform permutation, for every key. -/
theorem run_realOracle_eq_eager (k : B) (A : OracleAdv (EMQuery B) B α) :
    (OracleAdv.run (realOracle k) A ([], [])).map Prod.fst =
      (PMF.uniformFintype (Equiv.Perm B)).bind fun π =>
        (OracleAdv.run (eagerOracle realAnswer (k, π)) A ()).map Prod.fst := by
  have hnil : comb k (([], []) : EMTables B) = [] := rfl
  have h := run_lazy_eq_eager (realOracle k) (fun π q => realAnswer (k, π) q)
    (fun s => tableDist (comb k s)) (fun s => (consistent (comb k s)).Nonempty)
    (fun s q hs => realOracle_step k s q hs) (fun s q hs => realOracle_reachable k s q hs) A
    ([], []) (by rw [hnil, consistent_nil]; exact Finset.univ_nonempty)
  rw [h, hnil, tableDist_nil]
  rfl

/-- The ideal lazy oracle from the empty transcript has the output distribution of
the eager ideal oracle on two independent uniform permutations. -/
theorem run_idealOracle_eq_eager (A : OracleAdv (EMQuery B) B α) :
    (OracleAdv.run idealOracle A ([], [])).map Prod.fst =
      (PMF.uniformFintype (Equiv.Perm B)).bind fun σ =>
        (PMF.uniformFintype (Equiv.Perm B)).bind fun π =>
          (OracleAdv.run (eagerOracle idealAnswer (σ, π)) A ()).map Prod.fst := by
  have hne : (consistent ([] : List (B × B))).Nonempty := by
    unfold consistent; simp_all
  rw [run_lazy_eq_eager idealOracle idealAnswer idealDist
    (fun s => (consistent s.1).Nonempty ∧ (consistent s.2).Nonempty)
    (fun s q hs => idealOracle_step s q hs) (fun s q hs => idealOracle_reachable s q hs) A
    ([], []) ⟨hne, hne⟩]
  simp only [idealDist, tableDist_nil, PMF.bind_bind, PMF.bind_map, Function.comp_def]

/-! ## Lookups in the combined table -/

section Lookup

variable {β : Type}

omit [AddCommGroup B] [Fintype B] in
theorem lookup_append (a : B) (l₁ l₂ : List (B × β)) :
    List.lookup a (l₁ ++ l₂) = (List.lookup a l₁).or (List.lookup a l₂) := by
  grind

omit [Fintype B] in
theorem lookup_map_shift (k a : B) (t : List (B × B)) :
    List.lookup a (t.map (shift k)) = (List.lookup (a - k) t).map (· - k) := by
  induction t with
  | nil => simp
  | cons p l ih =>
    obtain ⟨b, c⟩ := p
    by_cases h : a - k = b
    · subst h; simp [shift]
    · have h2 : (a - k == b) = false := by simpa using h
      have h3 : (a == b + k) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro e; exact h (by rw [e, add_sub_cancel_right])
      simp [List.lookup_cons, shift, h2, h3, ih]

omit [Fintype B] in
theorem lookup_swap_map_shift (k b : B) (t : List (B × B)) :
    List.lookup b ((t.map (shift k)).map Prod.swap) =
      (List.lookup (b + k) (t.map Prod.swap)).map (· + k) := by
  induction t with
  | nil => simp
  | cons p l ih =>
    obtain ⟨x, y⟩ := p
    by_cases h : b + k = y
    · subst h; simp [shift]
    · have h2 : (b + k == y) = false := by simpa using h
      have h3 : (b == y - k) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro e; exact h (by rw [e, sub_add_cancel])
      simp only [List.map_cons, shift, Prod.swap_prod_mk, List.lookup_cons, h2, h3]
      exact ih

end Lookup

/-! ## Oracles in lookup form -/

/-- The answer to a query recorded in its own table. -/
def ownLookup (s : EMTables B) : EMQuery B → Option B
  | .inl (.fwd x) => List.lookup x s.1
  | .inl (.inv y) => List.lookup y (s.1.map Prod.swap)
  | .inr (.fwd u) => List.lookup u s.2
  | .inr (.inv v) => List.lookup v (s.2.map Prod.swap)

/-- The real answer to a query determined by the other table and the key. -/
def crossLookup (k : B) (s : EMTables B) : EMQuery B → Option B
  | .inl (.fwd x) => (List.lookup (x + k) s.2).map (· + k)
  | .inl (.inv y) => (List.lookup (y - k) (s.2.map Prod.swap)).map (· - k)
  | .inr (.fwd u) => (List.lookup (u - k) s.1).map (· - k)
  | .inr (.inv v) => (List.lookup (v + k) (s.1.map Prod.swap)).map (· + k)

/-- The answers excluded by the own table. -/
def ownUsed (s : EMTables B) : EMQuery B → Finset B
  | .inl (.fwd _) => usedAnswers s.1
  | .inl (.inv _) => domain s.1
  | .inr (.fwd _) => usedAnswers s.2
  | .inr (.inv _) => domain s.2

/-- The real answers excluded by the other table and the key. -/
def crossUsed (k : B) (s : EMTables B) : EMQuery B → Finset B
  | .inl (.fwd _) => (usedAnswers s.2).map (Equiv.addRight k).toEmbedding
  | .inl (.inv _) => (domain s.2).map (Equiv.subRight k).toEmbedding
  | .inr (.fwd _) => (usedAnswers s.1).map (Equiv.subRight k).toEmbedding
  | .inr (.inv _) => (domain s.1).map (Equiv.addRight k).toEmbedding

/-- The real answer determined by the combined table, in its lookup order. -/
def combLookup (k : B) (s : EMTables B) : EMQuery B → Option B
  | .inl q => (crossLookup k s (.inl q)).or (ownLookup s (.inl q))
  | .inr q => (ownLookup s (.inr q)).or (crossLookup k s (.inr q))

/-- A lazy step: return the determined answer, or sample one from outside `u`. -/
noncomputable def lazyStep {X : Type} (look : Option B) (u : Finset B) (out : B → X) : PMF X :=
  match look with
  | some a => PMF.pure (out a)
  | none => (freshDist u).map out

omit [DecidableEq B] [Fintype B] in
theorem subRight_symm_apply (k a : B) : (Equiv.subRight k).symm a = a + k := rfl

omit [Fintype B] in
theorem mem_usedAnswers_comb (k : B) (s : EMTables B) (a : B) :
    a ∈ usedAnswers (s.2 ++ s.1.map (shift k)) ↔ a ∈ usedAnswers s.2 ∨ a + k ∈ usedAnswers s.1 := by
  simp only [mem_usedAnswers, List.mem_append, List.mem_map, shift, Prod.mk.injEq]
  constructor
  · rintro ⟨x, h | ⟨⟨b, c⟩, hbc, -, rfl⟩⟩
    · grind
    · exact Or.inr ⟨b, by simpa using hbc⟩
  · rintro (⟨x, h⟩ | ⟨x, h⟩)
    · grind
    · exact ⟨x + k, Or.inr ⟨(x, a + k), h, rfl, by simp⟩⟩

omit [Fintype B] in
theorem mem_domain_comb (k : B) (s : EMTables B) (a : B) :
    a ∈ domain (s.2 ++ s.1.map (shift k)) ↔ a ∈ domain s.2 ∨ a - k ∈ domain s.1 := by
  simp only [mem_domain, List.mem_append, List.mem_map, shift, Prod.mk.injEq]
  constructor
  · rintro ⟨y, h | ⟨⟨b, c⟩, hbc, rfl, -⟩⟩
    · exact Or.inl ⟨y, h⟩
    · exact Or.inr ⟨c, by simpa using hbc⟩
  · rintro (⟨y, h⟩ | ⟨y, h⟩)
    · exact ⟨y, Or.inl h⟩
    · grind

theorem freshDist_map_comp {X : Type} (u : Finset B) (e : B ≃ B) (out : B → X) :
    (freshDist u).map (fun r => out (e r)) = (freshDist (u.map e.toEmbedding)).map out := by
  rw [← freshDist_map_equiv, PMF.map_comp]
  rfl

theorem idealOracle_eq (s : EMTables B) (q : EMQuery B) :
    idealOracle s q = lazyStep (ownLookup s q) (ownUsed s q) fun a => (a, record s q a) := by
  rcases q with (x | y) | (x | y)
  · simp only [idealOracle, permOracle, ownLookup, ownUsed, lazyStep]
    cases List.lookup x s.1 <;> simp [PMF.pure_map, PMF.map_comp, Function.comp_def]
  · simp only [idealOracle, permOracle, ownLookup, ownUsed, lazyStep]
    cases List.lookup y (s.1.map Prod.swap) <;>
      simp [PMF.pure_map, PMF.map_comp, Function.comp_def]
  · simp only [idealOracle, permOracle, ownLookup, ownUsed, lazyStep]
    cases List.lookup x s.2 <;> simp [PMF.pure_map, PMF.map_comp, Function.comp_def]
  · simp only [idealOracle, permOracle, ownLookup, ownUsed, lazyStep]
    cases List.lookup y (s.2.map Prod.swap) <;>
      simp [PMF.pure_map, PMF.map_comp, Function.comp_def]

theorem realOracle_eq (k : B) (s : EMTables B) (q : EMQuery B) :
    realOracle k s q = lazyStep (combLookup k s q) (ownUsed s q ∪ crossUsed k s q)
      fun a => (a, record s q a) := by
  rcases q with (x | y) | (u | v)
  · simp only [realOracle, permOracle, realQuery, realOut, comb, lookup_append, lookup_map_shift,
      combLookup, crossLookup, ownLookup, ownUsed, crossUsed, lazyStep, add_sub_cancel_right]
    cases List.lookup (x + k) s.2 <;> cases List.lookup x s.1 <;>
      simp [PMF.pure_map, PMF.map_comp, Function.comp_def]
    refine (freshDist_map_comp _ (Equiv.addRight k) fun a => (a, record s (.inl (.fwd x)) a)).trans
      ?_
    congr 2
    ext a
    simp only [Finset.mem_map_equiv, Finset.mem_union, Equiv.addRight_symm, Equiv.coe_addRight,
      ← sub_eq_add_neg, mem_usedAnswers_comb, sub_add_cancel]
    tauto
  · simp only [realOracle, permOracle, realQuery, realOut, comb, List.map_append, lookup_append,
      lookup_swap_map_shift, combLookup, crossLookup, ownLookup, ownUsed, crossUsed, lazyStep,
      sub_add_cancel]
    cases List.lookup (y - k) (s.2.map Prod.swap) <;> cases List.lookup y (s.1.map Prod.swap) <;>
      simp [PMF.pure_map, PMF.map_comp, Function.comp_def]
    refine (freshDist_map_comp _ (Equiv.subRight k) fun a => (a, record s (.inl (.inv y)) a)).trans
      ?_
    congr 2
    ext a
    simp only [Finset.mem_map_equiv, Finset.mem_union, subRight_symm_apply, mem_domain_comb,
      add_sub_cancel_right]
    tauto
  · simp only [realOracle, permOracle, realQuery, realOut, comb, lookup_append, lookup_map_shift,
      combLookup, crossLookup, ownLookup, ownUsed, crossUsed, lazyStep]
    cases List.lookup u s.2 <;> cases List.lookup (u - k) s.1 <;>
      simp [PMF.pure_map, PMF.map_comp, Function.comp_def]
    congr 2
    ext a
    simp only [Finset.mem_map_equiv, Finset.mem_union, subRight_symm_apply, mem_usedAnswers_comb]
  · simp only [realOracle, permOracle, realQuery, realOut, comb, List.map_append, lookup_append,
      lookup_swap_map_shift, combLookup, crossLookup, ownLookup, ownUsed, crossUsed, lazyStep]
    cases List.lookup v (s.2.map Prod.swap) <;> cases List.lookup (v + k) (s.1.map Prod.swap) <;>
      simp [PMF.pure_map, PMF.map_comp, Function.comp_def]
    congr 2
    ext a
    simp only [Finset.mem_map_equiv, Finset.mem_union, Equiv.addRight_symm, Equiv.coe_addRight,
      mem_domain_comb, ← sub_eq_add_neg]

/-! ## The bad event and flagged oracles -/

/-- `bad k s`: some construction pair `(x, y)` and permutation pair `(u, v)`
satisfy `u = x + k` or `v = y - k`. -/
def bad (k : B) (s : EMTables B) : Bool :=
  s.1.any fun p => s.2.any fun p' => decide (p'.1 = p.1 + k) || decide (p'.2 = p.2 - k)

omit [Fintype B] in
theorem bad_eq_true_iff (k : B) (s : EMTables B) :
    bad k s = true ↔ ∃ p ∈ s.1, ∃ p' ∈ s.2, p'.1 = p.1 + k ∨ p'.2 = p.2 - k := by
  simp [bad]

omit [Fintype B] in
theorem bad_record_of_bad (k : B) (s : EMTables B) (q : EMQuery B) (a : B)
    (h : bad k s = true) : bad k (record s q a) = true := by
  rw [bad_eq_true_iff] at h ⊢
  obtain ⟨p, hp, p', hp', h⟩ := h
  rcases q with q | q
  · exact ⟨p, List.mem_cons_of_mem _ hp, p', hp', h⟩
  · exact ⟨p, hp, p', List.mem_cons_of_mem _ hp', h⟩

omit [Fintype B] in
theorem bad_record_of_crossLookup (k : B) (s : EMTables B) (q : EMQuery B) (a c : B)
    (h : crossLookup k s q = some c) : bad k (record s q a) = true := by
  rw [bad_eq_true_iff]
  rcases q with (x | y) | (u | v) <;> simp only [crossLookup, Option.map_eq_some_iff] at h <;>
    obtain ⟨w, hw, -⟩ := h
  · have hm := HashThenRF.mem_of_lookup_eq_some _ _ _ hw
    exact ⟨(x, a), List.mem_cons_self .., (x + k, w), hm, Or.inl rfl⟩
  · have hm := mem_of_lookup_swap_eq_some hw
    exact ⟨(a, y), List.mem_cons_self .., (w, y - k), hm, Or.inr rfl⟩
  · have hm := HashThenRF.mem_of_lookup_eq_some _ _ _ hw
    exact ⟨(u - k, w), hm, (u, a), List.mem_cons_self .., Or.inl (sub_add_cancel u k).symm⟩
  · have hm := mem_of_lookup_swap_eq_some hw
    exact ⟨(w, v + k), hm, (a, v), List.mem_cons_self .., Or.inr (add_sub_cancel_right v k).symm⟩

omit [Fintype B] in
theorem bad_record_of_crossUsed (k : B) (s : EMTables B) (q : EMQuery B) (a : B)
    (h : a ∈ crossUsed k s q) : bad k (record s q a) = true := by
  rw [bad_eq_true_iff]
  rcases q with (x | y) | (u | v) <;> simp only [crossUsed, Finset.mem_map_equiv] at h
  · have h' : a - k ∈ usedAnswers s.2 := by simpa [sub_eq_add_neg] using h
    obtain ⟨w, hw⟩ := mem_usedAnswers.mp h'
    exact ⟨(x, a), List.mem_cons_self .., (w, a - k), hw, Or.inr rfl⟩
  · rw [subRight_symm_apply, mem_domain] at h
    obtain ⟨w, hw⟩ := h
    exact ⟨(a, y), List.mem_cons_self .., (a + k, w), hw, Or.inl rfl⟩
  · rw [subRight_symm_apply, mem_usedAnswers] at h
    obtain ⟨w, hw⟩ := h
    exact ⟨(w, a + k), hw, (u, a), List.mem_cons_self .., Or.inr (add_sub_cancel_right a k).symm⟩
  · have h' : a - k ∈ domain s.1 := by simpa [sub_eq_add_neg] using h
    obtain ⟨w, hw⟩ := mem_domain.mp h'
    exact ⟨(a - k, w), hw, (a, v), List.mem_cons_self .., Or.inl (sub_add_cancel a k).symm⟩

/-- The ideal lazy oracle with a flag recording `bad k` of the transcript. -/
noncomputable def idealFlag (k : B) (sb : EMTables B × Bool) (q : EMQuery B) :
    PMF (B × (EMTables B × Bool)) :=
  (idealOracle sb.1 q).map fun x => (x.1, (x.2, sb.2 || bad k x.2))

/-- The real lazy oracle with a flag. A determined answer is returned and the flag
records `bad k`. Otherwise a value is sampled as in the ideal oracle; when it is
excluded by the other table it is resampled from the smaller set and the flag is
set. -/
noncomputable def realFlag (k : B) (sb : EMTables B × Bool) (q : EMQuery B) :
    PMF (B × (EMTables B × Bool)) :=
  match combLookup k sb.1 q with
  | some a => PMF.pure (a, (record sb.1 q a, sb.2 || bad k (record sb.1 q a)))
  | none => (freshDist (ownUsed sb.1 q)).bind fun a =>
      if a ∈ crossUsed k sb.1 q \ ownUsed sb.1 q then
        (freshDist (ownUsed sb.1 q ∪ crossUsed k sb.1 q)).map fun a' =>
          (a', (record sb.1 q a', true))
      else PMF.pure (a, (record sb.1 q a, sb.2 || bad k (record sb.1 q a)))

theorem idealFlag_map (k : B) (sb : EMTables B × Bool) (q : EMQuery B) :
    (idealFlag k sb q).map (Prod.map id Prod.fst) = idealOracle sb.1 q := by
  rw [idealFlag, PMF.map_comp]
  exact PMF.map_id _

theorem realFlag_map (k : B) (sb : EMTables B × Bool) (q : EMQuery B) :
    (realFlag k sb q).map (Prod.map id Prod.fst) = realOracle k sb.1 q := by
  rw [realOracle_eq, realFlag]
  cases combLookup k sb.1 q with
  | some a => simp [lazyStep, PMF.pure_map]
  | none =>
    simp only [lazyStep]
    refine Eq.trans ?_ (congrArg (PMF.map fun a => (a, record sb.1 q a))
      (freshDist_bind_resample (ownUsed sb.1 q) (crossUsed k sb.1 q)))
    rw [PMF.map_bind, PMF.map_bind]
    refine congrArg _ (funext fun a => ?_)
    split_ifs
    · simp [PMF.map_comp, Function.comp_def]
    · simp [PMF.pure_map]

omit [Fintype B] in
theorem combLookup_of_crossLookup_none (k : B) (s : EMTables B) (q : EMQuery B)
    (h : crossLookup k s q = none) : combLookup k s q = ownLookup s q := by
  rcases q with q | q <;> simp [combLookup, h]

omit [Fintype B] in
theorem combLookup_of_crossLookup_some (k : B) (s : EMTables B) (q : EMQuery B) (c : B)
    (h : crossLookup k s q = some c) : ∃ a, combLookup k s q = some a := by
  rcases q with q | q
  · exact ⟨c, by simp [combLookup, h]⟩
  · cases ho : ownLookup s (.inr q) with
    | some a => exact ⟨a, by simp [combLookup, ho]⟩
    | none => exact ⟨c, by simp [combLookup, ho, h]⟩

/-- **The flagged oracles agree on every transition into an unflagged state.** -/
theorem realFlag_apply_false (k : B) (sb : EMTables B × Bool) (q : EMQuery B) (a : B)
    (s' : EMTables B) :
    realFlag k sb q (a, (s', false)) = idealFlag k sb q (a, (s', false)) := by
  obtain ⟨s, b⟩ := sb
  rw [idealFlag, idealOracle_eq, realFlag]
  simp only
  cases hc : crossLookup k s q with
  | some c =>
    have hbad := fun a => bad_record_of_crossLookup k s q a c hc
    obtain ⟨a₀, ha₀⟩ := combLookup_of_crossLookup_some k s q c hc
    rw [ha₀]
    have h0 : ∀ x : B × (EMTables B × Bool), x.2.2 = true → x ≠ (a, (s', false)) := by
      rintro x hx rfl; simp at hx
    rw [PMF.pure_apply, ite_eq_right (Ne.symm (h0 _ (by simp [hbad])))]
    cases ownLookup s q with
    | some a₁ =>
      simp only [lazyStep]
      rw [PMF.pure_map, PMF.pure_apply, ite_eq_right (Ne.symm (h0 _ (by simp [hbad])))]
    | none =>
      simp only [lazyStep]
      rw [PMF.map_comp, PMF.map_apply]
      refine (ENNReal.tsum_eq_zero.mpr fun y => ?_).symm
      rw [ite_eq_right (Ne.symm (h0 _ (by simp [hbad])))]
  | none =>
    rw [combLookup_of_crossLookup_none k s q hc]
    cases ownLookup s q with
    | some a₁ => simp [lazyStep, PMF.pure_map]
    | none =>
      simp only [lazyStep]
      rw [PMF.map_comp, PMF.bind_apply, PMF.map_apply]
      refine tsum_congr fun y => ?_
      simp only [Function.comp_apply]
      by_cases hy : y ∈ crossUsed k s q \ ownUsed s q
      · have hb := bad_record_of_crossUsed k s q y (Finset.mem_sdiff.mp hy).1
        rw [ite_eq_left hy, ite_eq_right (by simp [hb])]
        simp_all
      · rw [ite_eq_right hy, PMF.pure_apply]
        by_cases hx : (a, (s', false)) = (y, (record s q y, b || bad k (record s q y)))
        · simp_all
        · rw [ite_eq_right hx, ite_eq_right hx, mul_zero]

theorem idealFlag_apply_true_false (k : B) (t : EMTables B) (q : EMQuery B) (r : B)
    (t' : EMTables B) : idealFlag k (t, true) q (r, (t', false)) = 0 := by
  unfold idealFlag; simp_all

theorem realFlag_apply_true_false (k : B) (t : EMTables B) (q : EMQuery B) (r : B)
    (t' : EMTables B) : realFlag k (t, true) q (r, (t', false)) = 0 := by
  rw [realFlag]
  simp only
  cases combLookup k t q with
  | some a => simp [PMF.pure_apply]
  | none =>
    simp only
    rw [PMF.bind_apply]
    refine ENNReal.tsum_eq_zero.mpr fun y => ?_
    split_ifs <;> simp [PMF.map_apply, PMF.pure_apply]

/-! ## The bound -/

variable {α : Type}

omit [DecidableEq B] [Fintype B] [AddCommGroup B] in
theorem toOuterMeasure_congr_support {γ : Type} (p : PMF γ) (S T : Set γ)
    (h : ∀ x ∈ p.support, x ∈ S ↔ x ∈ T) : p.toOuterMeasure S = p.toOuterMeasure T := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ p.support
  · by_cases hS : x ∈ S
    · simp_all
    · simp_all
  · rw [PMF.mem_support_iff, not_not] at hx
    simp [Set.indicator, hx]

theorem idealOracle_support (s : EMTables B) (q : EMQuery B) :
    ∀ x ∈ (idealOracle s q).support, x.2 = record s q x.1 := by
  intro x hx
  rcases q with q | q <;> rw [idealOracle, PMF.support_map] at hx <;> obtain ⟨z, -, rfl⟩ := hx <;> rfl

theorem idealFlag_inv (k : B) (s : EMTables B × Bool) (q : EMQuery B) (hs : s.2 = bad k s.1) :
    ∀ x ∈ (idealFlag k s q).support, x.2.2 = bad k x.2.1 := by
  intro x hx
  rw [idealFlag, PMF.support_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  simp only
  rw [hs, idealOracle_support s.1 q y hy]
  cases h : bad k s.1
  · simp
  · simp [bad_record_of_bad k s.1 q y.1 h]

theorem run_realOracle_map_fst (k : B) (A : OracleAdv (EMQuery B) B α) :
    (OracleAdv.run (realOracle k) A ([], [])).map Prod.fst =
      (OracleAdv.run (realFlag k) A (([], []), false)).map Prod.fst := by
  rw [← OracleAdv.run_map_state (realFlag k) (realOracle k) Prod.fst
    (fun s q => realFlag_map k s q) A (([], []), false), PMF.map_comp]
  rfl

theorem run_idealOracle_map_fst (k : B) (A : OracleAdv (EMQuery B) B α) :
    (OracleAdv.run idealOracle A ([], [])).map Prod.fst =
      (OracleAdv.run (idealFlag k) A (([], []), false)).map Prod.fst := by
  rw [← OracleAdv.run_map_state (idealFlag k) idealOracle Prod.fst
    (fun s q => idealFlag_map k s q) A (([], []), false), PMF.map_comp]
  rfl

/-- The ideal flag probability is the probability that the ideal transcript is bad
for `k`. -/
theorem idealFlag_prob_eq (k : B) (A : OracleAdv (EMQuery B) B α) :
    (OracleAdv.run (idealFlag k) A (([], []), false)).toOuterMeasure {x | x.2.2 = true} =
      (OracleAdv.run idealOracle A ([], [])).toOuterMeasure {x | bad k x.2 = true} := by
  have hinv := OracleAdv.run_support_inv (idealFlag k) (fun s => s.2 = bad k s.1)
    (fun s q x hs hx => idealFlag_inv k s q hs x hx) A (([], []), false) rfl
  rw [← OracleAdv.run_map_state (idealFlag k) idealOracle Prod.fst
    (fun s q => idealFlag_map k s q) A (([], []), false), PMF.toOuterMeasure_map_apply]
  refine toOuterMeasure_congr_support _ _ _ fun x hx => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Prod.map_snd]
  rw [hinv x hx]

theorem card_bad_le (s : EMTables B) :
    (Finset.univ.filter fun k => bad k s = true).card ≤ 2 * s.1.length * s.2.length := by
  have hsub : (Finset.univ.filter fun k => bad k s = true) ⊆
      s.1.toFinset.biUnion fun p => s.2.toFinset.biUnion fun p' => {p'.1 - p.1, p.2 - p'.2} := by
    intro k hk
    rw [Finset.mem_filter, bad_eq_true_iff] at hk
    obtain ⟨-, p, hp, p', hp', h⟩ := hk
    simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨p, hp, p', hp', ?_⟩
    rcases h with h | h
    · exact Or.inl (by rw [h]; abel)
    · simp_all
  calc (Finset.univ.filter fun k => bad k s = true).card
      ≤ (s.1.toFinset.biUnion fun p =>
          s.2.toFinset.biUnion fun p' => ({p'.1 - p.1, p.2 - p'.2} : Finset B)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ p ∈ s.1.toFinset, (s.2.toFinset.biUnion fun p' =>
          ({p'.1 - p.1, p.2 - p'.2} : Finset B)).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ s.1.toFinset, ∑ _p' ∈ s.2.toFinset, 2 := by
        refine Finset.sum_le_sum fun p _ => Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun p' _ => ?_)
        exact (Finset.card_insert_le _ _).trans (by simp)
    _ = s.1.toFinset.card * (s.2.toFinset.card * 2) := by simp [Finset.sum_const]
    _ ≤ s.1.length * (s.2.length * 2) := by
        gcongr <;> exact List.toFinset_card_le _
    _ = 2 * s.1.length * s.2.length := by ring

theorem idealOracle_length_fst (s : EMTables B) (q : EMQuery B) :
    ∀ x ∈ (idealOracle s q).support, x.2.1.length ≤ s.1.length + costE q := by
  intro x hx
  rw [idealOracle_support s q x hx]
  rcases q with q | q <;> simp [record, costE]

theorem idealOracle_length_snd (s : EMTables B) (q : EMQuery B) :
    ∀ x ∈ (idealOracle s q).support, x.2.2.length ≤ s.2.length + costP q := by
  intro x hx
  rw [idealOracle_support s q x hx]
  rcases q with q | q <;> simp [record, costP]

/-- The real game with the key drawn uniformly from a finite type `K` and placed in `B`
by `ι`. -/
noncomputable def emRealGameOf {K : Type} [Fintype K] [Nonempty K] (ι : K → B)
    (A : OracleAdv (EMQuery B) B Bool) : SPComp Bool :=
  liftPMF ((PMF.uniformFintype K).bind fun k =>
    (PMF.uniformFintype (Equiv.Perm B)).bind fun π =>
      (OracleAdv.run (eagerOracle realAnswer (ι k, π)) A ()).map Prod.fst)

theorem card_bad_comp_le {K : Type} [Fintype K] (ι : K → B) (hι : Function.Injective ι)
    (s : EMTables B) :
    (Finset.univ.filter fun k => bad (ι k) s = true).card ≤ 2 * s.1.length * s.2.length :=
  (Finset.card_le_card_of_injOn ι (fun k hk => by simpa using hk) hι.injOn).trans
    (card_bad_le s)

/-- **Even–Mansour with a key drawn through an injection.** For an injection
`ι : K → B` and every adversary asking at most `q_E` construction queries and at most
`q_P` permutation queries (forward or inverse), the advantage in distinguishing the
Even–Mansour cipher with key `ι k` for uniform `k` and public random permutation from
an independent random permutation is at most `2 q_E q_P / |K|`. -/
theorem emAdvantageOf_le {K : Type} [Fintype K] [Nonempty K] (ι : K → B)
    (hι : Function.Injective ι) (A : OracleAdv (EMQuery B) B Bool) (qE qP : ℕ)
    (hE : A.IsQueryBoundBy costE qE) (hP : A.IsQueryBoundBy costP qP) :
    Advantage (emRealGameOf ι A) (emIdealGame A) ≤
      ((2 * qE * qP : ℕ) : ℝ≥0∞) / Fintype.card K := by
  set P := OracleAdv.run idealOracle A ([], [])
  set N : ℝ≥0∞ := (Fintype.card K : ℝ≥0∞)
  set e : K → ℝ≥0∞ := fun k => P.toOuterMeasure {x | bad (ι k) x.2 = true} with he_def
  set R : K → PMF Bool := fun k => (OracleAdv.run (realOracle (ι k)) A ([], [])).map Prod.fst
  have hN0 : N ≠ 0 := by simp [N, Fintype.card_ne_zero]
  have hNt : N ≠ ⊤ := ENNReal.natCast_ne_top _
  have hreal : prTrue (emRealGameOf ι A) Heap.empty = ∑ k, N⁻¹ * R k true := by
    rw [emRealGameOf, prTrue_liftPMF, PMF.bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PMF.uniformFintype_apply, ← run_realOracle_eq_eager]
  have hideal : prTrue (emIdealGame A) Heap.empty = (P.map Prod.fst) true := by
    rw [emIdealGame, prTrue_liftPMF, ← run_idealOracle_eq_eager]
  have hk : ∀ k, R k true ≤ (P.map Prod.fst) true + e k ∧
      (P.map Prod.fst) true ≤ R k true + e k := by
    intro k
    set p₁ := OracleAdv.run (realFlag (ι k)) A (([], []), false)
    set p₂ := OracleAdv.run (idealFlag (ι k)) A (([], []), false)
    have hagree : ∀ a t, p₁ (a, (t, false)) = p₂ (a, (t, false)) := fun a t =>
      OracleAdv.run_apply_flag_false_eq _ _ (realFlag_apply_true_false (ι k))
        (idealFlag_apply_true_false (ι k))
        (fun s q r t' => realFlag_apply_false (ι k) s q r t') A _ a t
    have hR : R k true = p₁.toOuterMeasure {x | x.1 ∈ ({true} : Set Bool)} := by
      simp only [R]
      rw [run_realOracle_map_fst, ← PMF.toOuterMeasure_apply_singleton,
        PMF.toOuterMeasure_map_apply]
      rfl
    have hI : (P.map Prod.fst) true = p₂.toOuterMeasure {x | x.1 ∈ ({true} : Set Bool)} := by
      rw [run_idealOracle_map_fst (ι k), ← PMF.toOuterMeasure_apply_singleton,
        PMF.toOuterMeasure_map_apply]
      rfl
    have he : e k = p₂.toOuterMeasure {x | x.2.2 = true} := (idealFlag_prob_eq (ι k) A).symm
    rw [hR, hI, he]
    refine ⟨Constructions.ECBCPRF.toOuterMeasure_le_add_flag p₁ p₂ hagree {true}, ?_⟩
    rw [← Constructions.ECBCPRF.toOuterMeasure_flag_eq p₁ p₂ hagree]
    exact Constructions.ECBCPRF.toOuterMeasure_le_add_flag p₂ p₁ (fun a t => (hagree a t).symm) {true}
  have hw : ∑ _k : K, N⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel hN0 hNt]
  have hsum : ∑ k, N⁻¹ * e k ≤ ((2 * qE * qP : ℕ) : ℝ≥0∞) / N := by
    have hlen : ∀ x ∈ P.support, x.2.1.length ≤ qE ∧ x.2.2.length ≤ qP := by
      intro x hx
      have h1 := run_support_measure_le idealOracle (fun s => s.1.length) costE
        idealOracle_length_fst A qE hE ([], []) x hx
      have h2 := run_support_measure_le idealOracle (fun s => s.2.length) costP
        idealOracle_length_snd A qP hP ([], []) x hx
      simp only [List.length_nil, zero_add] at h1 h2
      clear he_def; simp_all
    have hpt : ∀ x, ∑ k, N⁻¹ * ({x | bad (ι k) x.2 = true} : Set _).indicator P x ≤
        P x * (((2 * qE * qP : ℕ) : ℝ≥0∞) / N) := by
      intro x
      by_cases hx : x ∈ P.support
      · have hc : ∑ k, N⁻¹ * ({x | bad (ι k) x.2 = true} : Set _).indicator P x =
            P x * ((Finset.univ.filter fun k => bad (ι k) x.2 = true).card * N⁻¹) := by
          simp only [Set.indicator, Set.mem_ofPred_eq, mul_ite, mul_zero]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          ring
        rw [hc, ENNReal.div_eq_inv_mul, mul_comm N⁻¹]
        gcongr
        exact_mod_cast (card_bad_comp_le ι hι x.2).trans (by
          have := hlen x hx
          exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 this.1) this.2)
      · rw [PMF.mem_support_iff, not_not] at hx
        clear he_def; simp_all
    calc ∑ k, N⁻¹ * e k
        = ∑' x, ∑ k, N⁻¹ * ({x | bad (ι k) x.2 = true} : Set _).indicator P x := by
          simp only [he_def, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
          rw [← tsum_fintype (L := SummationFilter.unconditional _), ENNReal.tsum_comm]
          clear he_def; simp_all
      _ ≤ ∑' x, P x * (((2 * qE * qP : ℕ) : ℝ≥0∞) / N) := ENNReal.tsum_le_tsum hpt
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [Advantage, hreal, hideal]
  refine max_le (tsub_le_iff_left.mpr ?_) (tsub_le_iff_left.mpr ?_)
  · calc ∑ k, N⁻¹ * R k true
        ≤ ∑ k, N⁻¹ * ((P.map Prod.fst) true + e k) :=
          Finset.sum_le_sum fun k _ => by gcongr; exact (hk k).1
      _ = (P.map Prod.fst) true * ∑ _k : K, N⁻¹ + ∑ k, N⁻¹ * e k := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          grind
      _ ≤ _ := by rw [hw, mul_one]; gcongr
  · calc (P.map Prod.fst) true
        = ∑ _k : K, N⁻¹ * (P.map Prod.fst) true := by rw [← Finset.sum_mul, hw, one_mul]
      _ ≤ ∑ k, N⁻¹ * (R k true + e k) :=
          Finset.sum_le_sum fun k _ => by gcongr; exact (hk k).2
      _ = ∑ k, N⁻¹ * R k true + ∑ k, N⁻¹ * e k := by
          rw [← Finset.sum_add_distrib]
          grind
      _ ≤ _ := by gcongr

/-- **Even–Mansour in the ideal permutation model.** For every adversary asking at
most `q_E` construction queries and at most `q_P` permutation queries (forward or
inverse), the advantage in distinguishing the single-key Even–Mansour cipher with
uniform key and public random permutation from an independent random permutation
is at most `2 q_E q_P / |B|`. -/
theorem emAdvantage_le (A : OracleAdv (EMQuery B) B Bool) (qE qP : ℕ)
    (hE : A.IsQueryBoundBy costE qE) (hP : A.IsQueryBoundBy costP qP) :
    emAdvantage A ≤ ((2 * qE * qP : ℕ) : ℝ≥0∞) / Fintype.card B :=
  emAdvantageOf_le id Function.injective_id A qE qP hE hP

end CatCrypt.Crypto.IdealModels.EvenMansour
