/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.IdealModels.LazyEager
public import CatCryptCore.Crypto.Constructions.ECBCPRF

/-!
# The ideal permutation oracle

The ideal permutation model gives every party forward and inverse oracle access
to a uniformly random permutation `π` of a finite type `B`. The eager oracle
samples `π` once. The lazy oracle keeps the table of recorded pairs `(x, π x)`:
a forward query `x` or an inverse query `y` already determined by the table is
answered from it, and otherwise the answer is sampled uniformly from the values
not yet used on that side (sampling without replacement) and recorded.

The lazy table is kept as a list of pairs. The distribution of the permutation
given a table is uniform on the permutations `consistent` with it; a table is
reachable when this set is nonempty. Both notions depend on the table only
through membership.

## Main definitions

* `PermQuery B` — a forward query `fwd x` or an inverse query `inv y`
* `permAnswer π q` — the answer of the permutation `π` to `q`
* `permOracle` — the lazy ideal permutation oracle on tables `List (B × B)`
* `consistent t`, `tableDist t` — the permutations extending `t` and the uniform
  distribution on them
* `idealPermGame A`, `lazyPermGame A` — the eager and lazy ideal permutation games

## Main results

* `tableDist_fwd`, `tableDist_inv` — the uniform distribution on permutations
  consistent with a table, split along a fresh forward or inverse value
* `run_permOracle_eq_eager` — for every adversary, the lazy oracle from the empty
  table has the output distribution of the eager oracle on a uniform permutation
* `lazyPermGame_eq_idealPermGame` — the lazy and eager games are equal
* `idealPermGame_mapQuery_fwd_eq_rpGame` — an adversary asking only forward
  queries sees the lazy random injection `rpOracle` of `PRPPRFSwitching`
* `rf_idealPerm_advantage_le` — for an adversary asking at most `q` forward
  queries, the advantage between the random function and the ideal permutation is
  at most `q(q-1)/2 / |B|`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.IdealModels

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.PRPPRF
open scoped ENNReal

/-- A query to a permutation: forward at `x` or inverse at `y`. -/
inductive PermQuery (B : Type) where
  /-- Forward query `π x`. -/
  | fwd (x : B)
  /-- Inverse query `π⁻¹ y`. -/
  | inv (y : B)
  deriving DecidableEq

variable {B : Type}

/-- The answer of the permutation `π` to a query. -/
def permAnswer (π : Equiv.Perm B) : PermQuery B → B
  | .fwd x => π x
  | .inv y => π.symm y

theorem bind_pure_pair {α β : Type} (p : PMF α) (b : β) :
    (p.bind fun a => PMF.pure (b, a)) = p.map fun a => (b, a) := rfl

/-! ## Tables -/

section Table

variable [DecidableEq B]

/-- The inputs recorded in a table. -/
def domain (t : List (B × B)) : Finset B := (t.map Prod.fst).toFinset

theorem mem_domain {t : List (B × B)} {x : B} : x ∈ domain t ↔ ∃ y, (x, y) ∈ t := by
  simp [domain]

theorem mem_usedAnswers {t : List (B × B)} {y : B} : y ∈ usedAnswers t ↔ ∃ x, (x, y) ∈ t := by
  simp [usedAnswers]

theorem lookup_eq_none_not_mem_domain {t : List (B × B)} {x : B}
    (h : List.lookup x t = none) : x ∉ domain t := by
  grind [mem_domain]

theorem mem_of_lookup_swap_eq_some {t : List (B × B)} {x y : B}
    (h : List.lookup y (t.map Prod.swap) = some x) : (x, y) ∈ t := by
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp (HashThenRF.mem_of_lookup_eq_some _ _ _ h)
  obtain ⟨a, b⟩ := p
  simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hpe
  obtain ⟨rfl, rfl⟩ := hpe
  exact hp

theorem lookup_swap_eq_none_not_mem_usedAnswers {t : List (B × B)} {y : B}
    (h : List.lookup y (t.map Prod.swap) = none) : y ∉ usedAnswers t := by
  have := lookup_eq_none_not_mem_domain h
  simpa [domain, usedAnswers, List.map_map, Function.comp_def] using this

variable [Fintype B]

/-- The permutations consistent with a table: `π x = y` for every recorded
`(x, y)`. -/
def consistent (t : List (B × B)) : Finset (Equiv.Perm B) :=
  Finset.univ.filter fun π => ∀ p ∈ t, π p.1 = p.2

theorem mem_consistent {t : List (B × B)} {π : Equiv.Perm B} :
    π ∈ consistent t ↔ ∀ p ∈ t, π p.1 = p.2 := by
  simp [consistent]

theorem consistent_nil : consistent ([] : List (B × B)) = Finset.univ := by
  ext π; simp [consistent]

theorem consistent_congr {t t' : List (B × B)} (h : ∀ p, p ∈ t ↔ p ∈ t') :
    consistent t = consistent t' := by
  ext π; simp only [mem_consistent, h]

theorem consistent_cons {x y : B} {t : List (B × B)} {π : Equiv.Perm B} :
    π ∈ consistent ((x, y) :: t) ↔ π x = y ∧ π ∈ consistent t := by
  simp [mem_consistent]

/-- The uniform distribution on the permutations consistent with a table. -/
noncomputable def tableDist (t : List (B × B)) : PMF (Equiv.Perm B) := uniformOn (consistent t)

theorem tableDist_congr {t t' : List (B × B)} (h : ∀ p, p ∈ t ↔ p ∈ t') :
    tableDist t = tableDist t' := by
  rw [tableDist, tableDist, consistent_congr h]

theorem tableDist_nil : tableDist ([] : List (B × B)) = PMF.uniformFintype (Equiv.Perm B) := by
  rw [tableDist, consistent_nil, uniformOn_univ]

theorem mem_consistent_of_mem_support {t : List (B × B)} (ht : (consistent t).Nonempty)
    {π : Equiv.Perm B} (hπ : π ∈ (tableDist t).support) : π ∈ consistent t :=
  support_uniformOn_subset ht hπ

theorem apply_not_mem_usedAnswers {t : List (B × B)} {π : Equiv.Perm B}
    (hπ : π ∈ consistent t) {x : B} (hx : x ∉ domain t) : π x ∉ usedAnswers t := by
  rw [mem_usedAnswers]
  rintro ⟨x', hx'⟩
  have h := mem_consistent.mp hπ _ hx'
  have : x' = x := π.injective h
  exact hx (mem_domain.mpr ⟨_, this ▸ hx'⟩)

theorem symm_apply_not_mem_domain {t : List (B × B)} {π : Equiv.Perm B}
    (hπ : π ∈ consistent t) {y : B} (hy : y ∉ usedAnswers t) : π.symm y ∉ domain t := by
  rw [mem_domain]
  rintro ⟨y', hy'⟩
  have h := mem_consistent.mp hπ _ hy'
  simp only [Equiv.apply_symm_apply] at h
  subst h
  exact hy (mem_usedAnswers.mpr ⟨_, hy'⟩)

/-- Post-composing a consistent permutation with the transposition of two unused
values keeps it consistent. -/
theorem swap_mul_mem_consistent {t : List (B × B)} {π : Equiv.Perm B}
    (hπ : π ∈ consistent t) {y y' : B} (hy : y ∉ usedAnswers t) (hy' : y' ∉ usedAnswers t) :
    Equiv.swap y y' * π ∈ consistent t := by
  rw [mem_consistent] at hπ ⊢
  intro p hp
  have h1 : p.2 ≠ y := fun e => hy (mem_usedAnswers.mpr ⟨p.1, e ▸ hp⟩)
  have h2 : p.2 ≠ y' := fun e => hy' (mem_usedAnswers.mpr ⟨p.1, e ▸ hp⟩)
  rw [Equiv.Perm.mul_apply, hπ p hp, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Pre-composing a consistent permutation with the transposition of two unused
inputs keeps it consistent. -/
theorem mul_swap_mem_consistent {t : List (B × B)} {π : Equiv.Perm B}
    (hπ : π ∈ consistent t) {x x' : B} (hx : x ∉ domain t) (hx' : x' ∉ domain t) :
    π * Equiv.swap x x' ∈ consistent t := by
  rw [mem_consistent] at hπ ⊢
  intro p hp
  have h1 : p.1 ≠ x := fun e => hx (mem_domain.mpr ⟨p.2, e ▸ hp⟩)
  have h2 : p.1 ≠ x' := fun e => hx' (mem_domain.mpr ⟨p.2, e ▸ hp⟩)
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, hπ p hp]

/-- A reachable table extends by any fresh pair. -/
theorem consistent_cons_nonempty {t : List (B × B)} (ht : (consistent t).Nonempty) {x y : B}
    (hx : x ∉ domain t) (hy : y ∉ usedAnswers t) : (consistent ((x, y) :: t)).Nonempty := by
  obtain ⟨π, hπ⟩ := ht
  refine ⟨Equiv.swap (π x) y * π, consistent_cons.mpr ⟨?_, ?_⟩⟩
  · simp
  · exact swap_mul_mem_consistent hπ (apply_not_mem_usedAnswers hπ hx) hy

theorem usedAnswers_compl_nonempty {t : List (B × B)} (ht : (consistent t).Nonempty) {x : B}
    (hx : x ∉ domain t) : (usedAnswers t)ᶜ.Nonempty := by
  obtain ⟨π, hπ⟩ := ht
  exact ⟨π x, Finset.mem_compl.mpr (apply_not_mem_usedAnswers hπ hx)⟩

theorem domain_compl_nonempty {t : List (B × B)} (ht : (consistent t).Nonempty) {y : B}
    (hy : y ∉ usedAnswers t) : (domain t)ᶜ.Nonempty := by
  obtain ⟨π, hπ⟩ := ht
  exact ⟨π.symm y, Finset.mem_compl.mpr (symm_apply_not_mem_domain hπ hy)⟩

variable [Nonempty B]

/-- **Fresh forward value.** For a reachable table and an input `x` outside its
domain, the uniform consistent permutation is a value `y` sampled without
replacement followed by a uniform permutation consistent with `(x, y) :: t`. -/
theorem tableDist_fwd {t : List (B × B)} (ht : (consistent t).Nonempty) {x : B}
    (hx : x ∉ domain t) :
    tableDist t = (freshDist (usedAnswers t)).bind fun y => tableDist ((x, y) :: t) := by
  rw [tableDist, freshDist_eq_uniformOn,
    uniformOn_eq_bind_fibre (consistent t) (fun π => π x) (usedAnswers t)ᶜ ht
      (fun π hπ => Finset.mem_compl.mpr (apply_not_mem_usedAnswers hπ hx)) ?_]
  · refine congrArg _ (funext fun y => ?_)
    rw [tableDist]
    congr 1
    ext π
    simp only [Finset.mem_filter, consistent_cons]
    tauto
  · intro y hy y' hy'
    rw [Finset.mem_compl] at hy hy'
    refine ⟨fun π => Equiv.swap y y' * π, mul_right_injective _, fun π hπ hπx => ?_⟩
    refine ⟨swap_mul_mem_consistent hπ hy hy', ?_⟩
    simp [hπx]

/-- **Fresh inverse value.** For a reachable table and an output `y` outside its
used answers, the uniform consistent permutation is an input `x` sampled without
replacement followed by a uniform permutation consistent with `(x, y) :: t`. -/
theorem tableDist_inv {t : List (B × B)} (ht : (consistent t).Nonempty) {y : B}
    (hy : y ∉ usedAnswers t) :
    tableDist t = (freshDist (domain t)).bind fun x => tableDist ((x, y) :: t) := by
  rw [tableDist, freshDist_eq_uniformOn,
    uniformOn_eq_bind_fibre (consistent t) (fun π => π.symm y) (domain t)ᶜ ht
      (fun π hπ => Finset.mem_compl.mpr (symm_apply_not_mem_domain hπ hy)) ?_]
  · refine congrArg _ (funext fun x => ?_)
    rw [tableDist]
    congr 1
    ext π
    simp only [Finset.mem_filter, consistent_cons, Equiv.symm_apply_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2.symm, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm⟩
  · intro x hx x' hx'
    rw [Finset.mem_compl] at hx hx'
    refine ⟨fun π => π * Equiv.swap x x', mul_left_injective _, fun π hπ hπy => ?_⟩
    refine ⟨mul_swap_mem_consistent hπ hx hx', ?_⟩
    simp only at hπy ⊢
    rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, hπy, Equiv.symm_swap, Equiv.swap_apply_left]

omit [Nonempty B] in
/-- On a reachable table, the permutation sampled from `tableDist` answers every
recorded pair. -/
theorem tableDist_bind_recorded {γ : Type} {t : List (B × B)} (ht : (consistent t).Nonempty)
    (f g : Equiv.Perm B → PMF γ) (h : ∀ π ∈ consistent t, f π = g π) :
    (tableDist t).bind f = (tableDist t).bind g :=
  PMF.bind_congr_support _ _ _ fun π hπ => h π (mem_consistent_of_mem_support ht hπ)

end Table

/-! ## The lazy oracle -/

section Lazy

variable [DecidableEq B] [Fintype B] [Nonempty B]

/-- The lazy ideal permutation oracle. A forward query `x` recorded as `(x, y)`
returns `y`; otherwise it samples `y` uniformly from the unused answers and
records `(x, y)`. An inverse query `y` recorded as `(x, y)` returns `x`; otherwise
it samples `x` uniformly from the unused inputs and records `(x, y)`. -/
noncomputable def permOracle (t : List (B × B)) : PermQuery B → PMF (B × List (B × B))
  | .fwd x =>
    match List.lookup x t with
    | some y => PMF.pure (y, t)
    | none => (freshDist (usedAnswers t)).map fun y => (y, (x, y) :: t)
  | .inv y =>
    match List.lookup y (t.map Prod.swap) with
    | some x => PMF.pure (x, t)
    | none => (freshDist (domain t)).map fun x => (x, (x, y) :: t)

/-- The forward half of the lazy ideal permutation is the lazy random injection of
`PRPPRFSwitching`. -/
theorem permOracle_fwd (t : List (B × B)) (x : B) : permOracle t (.fwd x) = rpOracle t x := rfl

/-- One step of the lazy oracle agrees with answering from a permutation sampled
from `tableDist`. -/
theorem permOracle_step (t : List (B × B)) (q : PermQuery B) (ht : (consistent t).Nonempty) :
    ((tableDist t).bind fun π => PMF.pure (permAnswer π q, π)) =
      (permOracle t q).bind fun x => (tableDist x.2).map fun π => (x.1, π) := by
  cases q with
  | fwd x =>
    simp only [permOracle, permAnswer]
    cases hl : List.lookup x t with
    | some y =>
      have hxy := HashThenRF.mem_of_lookup_eq_some t x y hl
      simp only [PMF.pure_bind]
      rw [tableDist_bind_recorded ht _ (fun π => PMF.pure (y, π))
        fun π hπ => by rw [mem_consistent.mp hπ _ hxy], bind_pure_pair]
    | none =>
      have hx := lookup_eq_none_not_mem_domain hl
      simp only [PMF.bind_map, Function.comp_def]
      rw [tableDist_fwd ht hx, PMF.bind_bind]
      refine PMF.bind_congr_support _ _ _ fun y hy => ?_
      have hy' := mem_support_freshDist (usedAnswers_compl_nonempty ht hx) hy
      rw [tableDist_bind_recorded (consistent_cons_nonempty ht hx hy') _
        (fun π => PMF.pure (y, π)) fun π hπ => by rw [(consistent_cons.mp hπ).1],
        bind_pure_pair]
  | inv y =>
    simp only [permOracle, permAnswer]
    cases hl : List.lookup y (t.map Prod.swap) with
    | some x =>
      have hxy := mem_of_lookup_swap_eq_some hl
      simp only [PMF.pure_bind]
      rw [tableDist_bind_recorded ht _ (fun π => PMF.pure (x, π))
        fun π hπ => by
          have h := mem_consistent.mp hπ _ hxy
          simp only at h
          rw [← h, Equiv.symm_apply_apply],
        bind_pure_pair]
    | none =>
      have hy := lookup_swap_eq_none_not_mem_usedAnswers hl
      simp only [PMF.bind_map, Function.comp_def]
      rw [tableDist_inv ht hy, PMF.bind_bind]
      refine PMF.bind_congr_support _ _ _ fun x hx => ?_
      have hx' := mem_support_freshDist (domain_compl_nonempty ht hy) hx
      rw [tableDist_bind_recorded (consistent_cons_nonempty ht hx' hy) _
        (fun π => PMF.pure (x, π)) fun π hπ => by
          rw [← (consistent_cons.mp hπ).1, Equiv.symm_apply_apply],
        bind_pure_pair]

/-- The lazy oracle keeps tables reachable. -/
theorem permOracle_reachable (t : List (B × B)) (q : PermQuery B) (ht : (consistent t).Nonempty) :
    ∀ x ∈ (permOracle t q).support, (consistent x.2).Nonempty := by
  intro z hz
  cases q with
  | fwd x =>
    simp only [permOracle] at hz
    cases hl : List.lookup x t with
    | some y =>
      rw [hl, PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact ht
    | none =>
      have hx := lookup_eq_none_not_mem_domain hl
      rw [hl, PMF.support_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact consistent_cons_nonempty ht hx
        (mem_support_freshDist (usedAnswers_compl_nonempty ht hx) hy)
  | inv y =>
    simp only [permOracle] at hz
    cases hl : List.lookup y (t.map Prod.swap) with
    | some x =>
      rw [hl, PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact ht
    | none =>
      have hy := lookup_swap_eq_none_not_mem_usedAnswers hl
      rw [hl, PMF.support_map] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      exact consistent_cons_nonempty ht
        (mem_support_freshDist (domain_compl_nonempty ht hy) hx) hy

/-- The pair recorded by the answer `r` to a query: `(x, r)` for `fwd x` and
`(r, y)` for `inv y`. -/
def recordPair : PermQuery B → B → B × B
  | .fwd x, r => (x, r)
  | .inv y, r => (r, y)

/-- A table after a query holds the table before it and the answered pair. -/
theorem mem_permOracle_support (t : List (B × B)) (q : PermQuery B) :
    ∀ z ∈ (permOracle t q).support, ∀ p, p ∈ z.2 ↔ p ∈ recordPair q z.1 :: t := by
  intro z hz p
  cases q with
  | fwd x =>
    simp only [permOracle] at hz
    cases hl : List.lookup x t with
    | some y =>
      rw [hl, PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      have := HashThenRF.mem_of_lookup_eq_some t x y hl
      simp only [recordPair, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h) <;> assumption
    | none =>
      rw [hl, PMF.support_map] at hz
      obtain ⟨y, -, rfl⟩ := hz
      rfl
  | inv y =>
    simp only [permOracle] at hz
    cases hl : List.lookup y (t.map Prod.swap) with
    | some x =>
      rw [hl, PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      have := mem_of_lookup_swap_eq_some hl
      simp only [recordPair, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h) <;> assumption
    | none =>
      rw [hl, PMF.support_map] at hz
      obtain ⟨x, -, rfl⟩ := hz
      rfl

/-- `permOracle_step` with the table after the query written as the answered pair
followed by the table before it. -/
theorem permOracle_step_record (t : List (B × B)) (q : PermQuery B)
    (ht : (consistent t).Nonempty) :
    ((tableDist t).bind fun π => PMF.pure (permAnswer π q, π)) =
      (permOracle t q).bind fun z => (tableDist (recordPair q z.1 :: t)).map fun π => (z.1, π) := by
  rw [permOracle_step t q ht]
  exact PMF.bind_congr_support _ _ _ fun z hz => by
    rw [tableDist_congr (mem_permOracle_support t q z hz)]

theorem consistent_record_nonempty (t : List (B × B)) (q : PermQuery B)
    (ht : (consistent t).Nonempty) :
    ∀ z ∈ (permOracle t q).support, (consistent (recordPair q z.1 :: t)).Nonempty := by
  intro z hz
  rw [← consistent_congr (mem_permOracle_support t q z hz)]
  exact permOracle_reachable t q ht z hz

variable {α : Type}

/-- **Lazy ideal permutation equals eager ideal permutation.** From a reachable
table, every adversary has the output distribution of the eager oracle on a
permutation sampled uniformly among those consistent with the table. -/
theorem run_permOracle_eq_tableDist (A : OracleAdv (PermQuery B) B α) (t : List (B × B))
    (ht : (consistent t).Nonempty) :
    (OracleAdv.run permOracle A t).map Prod.fst =
      (tableDist t).bind fun π => (OracleAdv.run (eagerOracle permAnswer π) A ()).map Prod.fst :=
  run_lazy_eq_eager permOracle permAnswer tableDist (fun t => (consistent t).Nonempty)
    (fun t q ht => permOracle_step t q ht) (fun t q ht => permOracle_reachable t q ht) A t ht

/-- **Lazy ideal permutation equals eager ideal permutation**, from the empty
table: every adversary has the output distribution of the eager oracle on a
uniformly random permutation. -/
theorem run_permOracle_eq_eager (A : OracleAdv (PermQuery B) B α) :
    (OracleAdv.run permOracle A []).map Prod.fst =
      (PMF.uniformFintype (Equiv.Perm B)).bind fun π =>
        (OracleAdv.run (eagerOracle permAnswer π) A ()).map Prod.fst := by
  rw [run_permOracle_eq_tableDist A [] (by rw [consistent_nil]; exact Finset.univ_nonempty),
    tableDist_nil]

/-! ## Games -/

/-- The eager ideal permutation game: sample a uniform permutation and run `A`
with forward and inverse access to it. -/
noncomputable def idealPermGame (A : OracleAdv (PermQuery B) B Bool) : SPComp Bool :=
  liftPMF ((PMF.uniformFintype (Equiv.Perm B)).bind fun π =>
    (OracleAdv.run (eagerOracle permAnswer π) A ()).map Prod.fst)

/-- The lazy ideal permutation game: run `A` against `permOracle` from the empty
table. -/
noncomputable def lazyPermGame (A : OracleAdv (PermQuery B) B Bool) : SPComp Bool :=
  liftPMF ((OracleAdv.run permOracle A []).map Prod.fst)

theorem lazyPermGame_eq_idealPermGame (A : OracleAdv (PermQuery B) B Bool) :
    lazyPermGame A = idealPermGame A := by
  rw [lazyPermGame, idealPermGame, run_permOracle_eq_eager]

/-! ## Switching between a random function and the ideal permutation -/

/-- An adversary asking only forward queries of the ideal permutation plays the
lazy random-injection game `rpGame` of `PRPPRFSwitching`. -/
theorem idealPermGame_mapQuery_fwd_eq_rpGame (A : OracleAdv B B Bool) :
    idealPermGame (OracleAdv.mapQuery PermQuery.fwd A) = rpGame A := by
  rw [← lazyPermGame_eq_idealPermGame, lazyPermGame, rpGame,
    OracleAdv.run_mapQuery]
  rfl

/-- **Random function versus ideal permutation.** For an adversary asking at most
`q` queries, all forward, the advantage in distinguishing the lazy random function
on `B` from the ideal permutation of `B` is at most `q(q-1)/2 / |B|`. -/
theorem rf_idealPerm_advantage_le (A : OracleAdv B B Bool) (q : ℕ) (hA : A.IsQueryBound q) :
    Advantage (rfGame A) (idealPermGame (OracleAdv.mapQuery PermQuery.fwd A))
      ≤ ↑(q * (q - 1) / 2) / ↑(Fintype.card B) := by
  rw [idealPermGame_mapQuery_fwd_eq_rpGame]
  exact RF_RP_Advantage_le A q hA

/-- The adaptive PRP advantage of a keyed permutation is its advantage against
the ideal permutation with forward queries. -/
theorem PRP_q_Advantage_eq_idealPermGame {K : Type} [Fintype K] [Nonempty K]
    (P : K → B → B) (A : OracleAdv B B Bool) :
    PRP_q_Advantage P A =
      Advantage (realGame P A)
        (idealPermGame (OracleAdv.mapQuery PermQuery.fwd A)) := by
  rw [idealPermGame_mapQuery_fwd_eq_rpGame, PRP_q_Advantage]

end Lazy

end CatCrypt.Crypto.IdealModels
