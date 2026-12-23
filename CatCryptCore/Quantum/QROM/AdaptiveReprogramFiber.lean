/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.AdaptiveReprogram

/-!
# Adaptive reprogramming of a fibre of oracle points

A signer that searches for an accepted oracle value draws a sample `ω` from a law `μ` and then
obtains the oracle values at the points of a duplicate-free list `pts ω`, in order, stopping at
the first value that passes a public test `acc` (`grindWith`). The reading search reads the
compressed oracle at each executed point (`readAt`); the programming search writes a fresh
uniform value at each executed point (`progAt`). On the databases with no non-`⊥` entry at any
point of the list (`fiberSet`) the two searches have the same branches (`grind_agree`): the
read and write operators at a point `x` commute with the diagonal projector onto the databases
whose entries at the other points are `⊥` (`liftL_dbOp_update_mul_projOff_fiberSet`), so each
step of the search leaves an input compressed to the rest of the list.

If every point lies in `pts ω` with probability at most `ε`, the union bound inside the
database (`sum_fiberSet_le`) and gentle substitution relative to the databases with at most
`N` non-`⊥` entries give the distance `2 √(N ε)` between the two searches
(`sidistOn_grind_le`): one reprogramming charge for the whole search, independent of the length
of the list. The length enters only the weight of the database after the search
(`grindWith_mapsSupp`), so in a hybrid over signing calls it appears under the square root.

## Main definitions

* `fiberSet` — the databases with a non-`⊥` entry at some point of a set
* `grindWith` — the search over a list of points with an acceptance test
* `grindSign`, `grindProg` — the sampled reading and programming searches

## Main results

* `sum_fiberSet_le` — the fibre of a sample meets a database of weight `N` with probability at
  most `N ε`
* `liftL_dbOp_update_mul_projOff_fiberSet` — an operator on the entry `x` commutes with the
  projector onto the databases with `⊥` entries on a set not containing `x`
* `grind_agree` — reading and programming searches agree on the databases with `⊥` entries on
  the list
* `sidistOn_grind_le` — the reading and the programming search are within `2 √(N ε)`
* `grindWith_mapsSupp` — a search over a list of length `ℓ` adds at most `ℓ` non-`⊥` entries

## References

* [Grilo, Hövelmanns, Hülsing, Majenz — Tight Adaptive Reprogramming in the QROM,
  ASIACRYPT 2021], Proposition 1: one reprogramming instruction at one point
* [Kosuge, Xagawa — ePrint 2025/1999, IACR CiC 3(3)]: strong EUF-CMA of MPC- and
  TC-in-the-Head signatures with rejection sampling and grinding (Mirath, RYDE); the closest
  prior treatment of a counter search, whose bound was not compared with the fibre form here
* [Kosuge, Xagawa — Probabilistic Hash-and-Sign with Retry in the Quantum Random Oracle Model,
  PKC 2024, ePrint 2022/1359]: retries are charged through `q'_sign = q_retry · q_sign` under the
  reprogramming term, and reprogramming during retries is cancelled by semi-classical O2H; the
  fibre form here charges one reprogramming cost per search, with the list length only in the
  database bound under the square root
* [Zhandry — How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability, CRYPTO 2019]
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Quantum.UnitaryChannel
open _root_.Quantum CatCrypt.Quantum.ReactiveUC
open CatCrypt.Quantum.OpenSystem (frameLeft frameLeft_bind frameLeft_pure)
open CatCrypt.Crypto.UCMonad.DiamondNorm
open UCMonad.QuantumUC

noncomputable section

namespace CatCrypt.Quantum.QROM

/-! ## The fibre of a set of points -/

section Fiber

variable {m n : ℕ}

/-- The databases on the joint register with a non-`⊥` entry at some point of `F`. -/
def fiberSet (d : ℕ) (F : Finset (Fin m)) : Set (Fin d × Fin ((n + 1) ^ m)) :=
  {y | ∃ x ∈ F, (dbIndex m n).symm y.2 x ≠ Fin.last n}

/-- No database has a non-`⊥` entry in the empty set. -/
theorem fiberSet_empty (d : ℕ) : fiberSet (n := n) d (∅ : Finset (Fin m)) = ∅ := by
  ext y
  simp [fiberSet]

/-- The fibre of `insert x F` is the union of the databases with a non-`⊥` entry `x` and the
fibre of `F`. -/
theorem fiberSet_insert [DecidableEq (Fin m)] (d : ℕ) (x : Fin m) (F : Finset (Fin m)) :
    fiberSet (n := n) d (insert x F) = entrySet d x ∪ fiberSet d F := by
  ext y
  simp [fiberSet, entrySet]

/-- The projector onto the basis states outside a union is the product of the projectors. -/
theorem projOff_union {A : Type} [Fintype A] [DecidableEq A] (S T : Set A) :
    projOff (S ∪ T) = projOff S * projOff T := by
  unfold projOff
  rw [diagonal_mul_diagonal]
  grind

/-- The projectors onto the basis states outside two sets commute. -/
theorem projOff_mul_comm {A : Type} [Fintype A] [DecidableEq A] (S T : Set A) :
    projOff S * projOff T = projOff T * projOff S := by
  rw [← projOff_union, ← projOff_union, Set.union_comm]

/-- The projector onto the basis states outside the empty set is the identity. -/
theorem projOff_empty {A : Type} [DecidableEq A] :
    projOff (∅ : Set A) = 1 := by
  unfold projOff
  simp

open Classical in
/-- **Union bound inside the database.** Let every point lie in `fib ω` with probability at
most `ε`. On a database with at most `N` non-`⊥` entries, the database has a non-`⊥` entry
in `fib ω` with probability at most `N ε`. -/
theorem sum_fiberSet_le {Ω : Type} [Fintype Ω] (d : ℕ) (μ : Ω → ℝ≥0) (fib : Ω → Finset (Fin m))
    (ε : ℝ≥0) (hε : ∀ z, ∑ ω, (μ ω : ℝ) * (if z ∈ fib ω then 1 else 0) ≤ ε) (N : ℕ)
    (y : Fin d × Fin ((n + 1) ^ m)) (hy : y ∈ Prod.snd ⁻¹' dbLe m n N) :
    ∑ ω, (μ ω : ℝ) * (if y ∈ fiberSet (n := n) d (fib ω) then 1 else 0) ≤ N * ε := by
  set E := Finset.univ.filter fun z => (dbIndex m n).symm y.2 z ≠ Fin.last n with hE
  have hind : ∀ ω, (if y ∈ fiberSet (n := n) d (fib ω) then (1 : ℝ) else 0) ≤
      ∑ z ∈ E, if z ∈ fib ω then 1 else 0 := fun ω => by
    by_cases h : y ∈ fiberSet (n := n) d (fib ω)
    · simp only [h, ↓reduceIte]
      obtain ⟨z, hz, hne⟩ := h
      refine le_trans ?_ (Finset.single_le_sum (f := fun z => if z ∈ fib ω then (1 : ℝ) else 0)
        (fun _ _ => by positivity) (show z ∈ E by simp [hE, hne]))
      simp [hz]
    · simp only [h, ↓reduceIte]
      exact Finset.sum_nonneg fun _ _ => by positivity
  have hcard : (E.card : ℝ) ≤ N := by
    have : E.card = dbWeight (m := m) (n := n) y.2 := rfl
    rw [this]
    exact_mod_cast hy
  calc ∑ ω, (μ ω : ℝ) * (if y ∈ fiberSet (n := n) d (fib ω) then 1 else 0)
      ≤ ∑ ω, (μ ω : ℝ) * ∑ z ∈ E, (if z ∈ fib ω then 1 else 0) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hind ω) (μ ω).2
    _ = ∑ z ∈ E, ∑ ω, (μ ω : ℝ) * (if z ∈ fib ω then 1 else 0) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
    _ ≤ ∑ _z ∈ E, (ε : ℝ) := Finset.sum_le_sum fun z _ => hε z
    _ ≤ N * ε := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr


/-- Operators on distinct entries commute. -/
theorem dbOp_update_mul_comm {x x' : Fin m} (h : x ≠ x')
    (Z Z' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    dbOp m n (Function.update 1 x Z) * dbOp m n (Function.update 1 x' Z') =
      dbOp m n (Function.update 1 x' Z') * dbOp m n (Function.update 1 x Z) := by
  rw [dbOp_mul, dbOp_mul]
  congr 1
  funext y
  by_cases hy : y = x <;> by_cases hy' : y = x' <;> simp_all

/-- **Commutation with the fibre projector.** An operator on the entry `x`, lifted to the joint
register, commutes with the projector onto the databases whose entries on `F` are `⊥` when
`x ∉ F`. -/
theorem liftL_dbOp_update_mul_projOff_fiberSet (d : ℕ) (x : Fin m)
    (Z : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (F : Finset (Fin m)) (hx : x ∉ F) :
    liftL (Fin d) (dbOp m n (Function.update 1 x Z)) * projOff (fiberSet (n := n) d F) =
      projOff (fiberSet (n := n) d F) * liftL (Fin d) (dbOp m n (Function.update 1 x Z)) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [fiberSet_empty, projOff_empty]
  | insert a F ha ih =>
    have hax : x ≠ a := fun h => hx (h ▸ Finset.mem_insert_self _ _)
    have hxF : x ∉ F := fun h => hx (Finset.mem_insert_of_mem h)
    have hcomm : liftL (Fin d) (dbOp m n (Function.update 1 x Z)) *
        projOff (entrySet (n := n) d a) =
        projOff (entrySet (n := n) d a) * liftL (Fin d) (dbOp m n (Function.update 1 x Z)) := by
      rw [projOff_entrySet, liftL_mul, liftL_mul, readP, dbOp_update_mul_comm hax]
    rw [fiberSet_insert, projOff_union, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, ih hxF,
      Matrix.mul_assoc]

variable [NeZero n]

/-- The lifted read Kraus operators at `x` commute with the fibre projector of a set not
containing `x`. -/
theorem liftL_readK_mul_projOff_fiberSet (d : ℕ) (x : Fin m) (c : Fin (n + 1))
    (F : Finset (Fin m)) (hx : x ∉ F) :
    liftL (Fin d) (readK x c) * projOff (fiberSet (n := n) d F) =
      projOff (fiberSet (n := n) d F) * liftL (Fin d) (readK x c) := by
  rw [readK, readP, decompDB_mul_dbOp_update_mul]
  exact liftL_dbOp_update_mul_projOff_fiberSet d x _ F hx

/-- The lifted write Kraus operators at `x` commute with the fibre projector of a set not
containing `x`. -/
theorem liftL_writeK_mul_projOff_fiberSet (d : ℕ) (x : Fin m) (v : Fin n) (u : Fin (n + 1))
    (F : Finset (Fin m)) (hx : x ∉ F) :
    liftL (Fin d) (writeK x v u) * projOff (fiberSet (n := n) d F) =
      projOff (fiberSet (n := n) d F) * liftL (Fin d) (writeK x v u) := by
  rw [writeK, writeP, decompDB_mul_dbOp_update_mul]
  exact liftL_dbOp_update_mul_projOff_fiberSet d x _ F hx

omit [NeZero n] in
/-- The fibre projector of `insert x F`, conjugating `M`, is the projector at `x` conjugating
the fibre projector of `F` conjugating `M`. -/
theorem projOff_fiberSet_insert_conj [DecidableEq (Fin m)] (d : ℕ) (x : Fin m)
    (F : Finset (Fin m)) (M : Matrix (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) ℂ) :
    projOff (fiberSet (n := n) d (insert x F)) * M * projOff (fiberSet (n := n) d (insert x F)) =
      projOff (entrySet d x) *
        (projOff (fiberSet (n := n) d F) * M * projOff (fiberSet (n := n) d F)) *
        projOff (entrySet d x) := by
  rw [fiberSet_insert, projOff_union]
  simp only [Matrix.mul_assoc]
  rw [projOff_mul_comm (entrySet (n := n) d x) (fiberSet d F)]

/-- On an input compressed to the fibre of `insert x F` with `x ∉ F`, a branch of `readAt` at
`x` is compressed to the fibre of `F`. -/
theorem readAt_branch_fiberSet {Ω : Type} [DecidableEq (Fin m)] (d : ℕ) (x : Fin m)
    (F : Finset (Fin m)) (hx : x ∉ F) (ω : Ω) (b : Ω × Fin n)
    (M : Matrix (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) ℂ) :
    (readAt d x ω).branch b
        (projOff (fiberSet (n := n) d (insert x F)) * M *
          projOff (fiberSet (n := n) d (insert x F))) =
      projOff (fiberSet (n := n) d F) *
        (readAt d x ω).branch b (projOff (entrySet d x) * M * projOff (entrySet d x)) *
        projOff (fiberSet (n := n) d F) := by
  classical
  rw [projOff_fiberSet_insert_conj, readAt_branch_proj, readAt_branch_proj]
  split_ifs
  · rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    simp only [freshConj, freshOp]
    have hc := liftL_dbOp_update_mul_projOff_fiberSet (n := n) d x
      (decompEntry n * Matrix.single b.2.castSucc (Fin.last n) 1) F hx
    have hc' := congrArg conjTranspose hc
    rw [conjTranspose_mul, conjTranspose_mul, projOff_conjTranspose] at hc'
    simp only [Matrix.mul_assoc]
    rw [hc', ← Matrix.mul_assoc _ (projOff (fiberSet d F)), hc, Matrix.mul_assoc]
  · simp

/-- On an input compressed to the fibre of `insert x F`, reading and programming at `x` have
the same branches. -/
theorem readAt_agree_fiberSet {Ω : Type} [DecidableEq (Fin m)] (d : ℕ) (x : Fin m)
    (F : Finset (Fin m)) (ω : Ω) (b : Ω × Fin n)
    (M : Matrix (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) ℂ) :
    (readAt d x ω).branch b
        (projOff (fiberSet (n := n) d (insert x F)) * M *
          projOff (fiberSet (n := n) d (insert x F))) =
      (progAt d x ω).branch b
        (projOff (fiberSet (n := n) d (insert x F)) * M *
          projOff (fiberSet (n := n) d (insert x F))) := by
  rw [projOff_fiberSet_insert_conj, readAt_agree]

end Fiber

/-! ## The search -/

section Search

variable {m n : ℕ}

/-- The search over the list of points: run `step` at each point in order and stop at the first
outcome that passes `acc`; the result is the index of the accepted point and its outcome, or
`none` when no point is accepted. -/
def grindWith {A β : Type} [Fintype A] (step : Fin m → SubInstrument A A β) (acc : β → Bool) :
    List (Fin m) → SubInstrument A A (Option (ℕ × β))
  | [] => SubInstrument.pure none
  | x :: xs => (step x).bind fun v =>
      if acc v then SubInstrument.pure (some (0, v))
      else (grindWith step acc xs).bind fun r =>
        SubInstrument.pure (r.map fun p => (p.1 + 1, p.2))

/-- A sequencing whose first subinstruments have the same branches at an input, and whose
continuations agree on those branches, has the same branches at that input. -/
theorem bind_branch_congr {A B C α β : Type} [Fintype A] [Fintype B] [Fintype C]
    {p q : SubInstrument A B α} {k k' : α → SubInstrument B C β} {X : Matrix A A ℂ}
    (h : ∀ a, p.branch a X = q.branch a X)
    (hk : ∀ a c, (k a).branch c (p.branch a X) = (k' a).branch c (p.branch a X)) (c : β) :
    (p.bind k).branch c X = (q.bind k').branch c X := by
  rw [SubInstrument.bind, SubInstrument.bind, DSubInstrument.branch_bind_apply,
    DSubInstrument.branch_bind_apply]
  exact tsum_congr fun a => by rw [hk, h]

/-- **A search adds at most its length to the weight.** If every step adds at most one non-`⊥`
entry, the search over `xs` maps the databases with at most `N` non-`⊥` entries to those
with at most `N + xs.length`. -/
theorem grindWith_mapsSupp {d : ℕ} {β : Type}
    (step : Fin m → SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) β)
    (acc : β → Bool)
    (hstep : ∀ x N, MapsSupp (step x) (Prod.snd ⁻¹' dbLe m n N)
      (fun _ => Prod.snd ⁻¹' dbLe m n (N + 1)))
    (xs : List (Fin m)) (N : ℕ) :
    MapsSupp (grindWith step acc xs) (Prod.snd ⁻¹' dbLe m n N)
      (fun _ => Prod.snd ⁻¹' dbLe m n (N + xs.length)) := by
  induction xs generalizing N with
  | nil => simpa [grindWith] using mapsSupp_pure (none : Option (ℕ × β)) _
  | cons x xs ih =>
    refine MapsSupp.bind' (hstep x N) fun v => ?_
    split
    · exact MapsSupp.mono_right (mapsSupp_pure _ _) fun _ =>
        Set.preimage_mono (dbLe_mono (by rw [List.length_cons]; omega))
    · exact MapsSupp.bind' (ih (N + 1)) fun _ =>
        MapsSupp.mono_right (mapsSupp_pure _ _) fun _ =>
        Set.preimage_mono (dbLe_mono (by rw [List.length_cons]; omega))

variable [NeZero n] {Ω : Type}

/-- The reading search adds at most its length to the weight. -/
theorem grindWith_readAt_mapsSupp (d : ℕ) (ω : Ω) (acc : Ω × Fin n → Bool)
    (xs : List (Fin m)) (N : ℕ) :
    MapsSupp (grindWith (fun x => readAt d x ω) acc xs) (Prod.snd ⁻¹' dbLe m n N)
      (fun _ => Prod.snd ⁻¹' dbLe m n (N + xs.length)) :=
  grindWith_mapsSupp _ acc (fun x N => readAt_mapsSupp d x ω N) xs N

/-- The programming search adds at most its length to the weight. -/
theorem grindWith_progAt_mapsSupp (d : ℕ) (ω : Ω) (acc : Ω × Fin n → Bool)
    (xs : List (Fin m)) (N : ℕ) :
    MapsSupp (grindWith (fun x => progAt d x ω) acc xs) (Prod.snd ⁻¹' dbLe m n N)
      (fun _ => Prod.snd ⁻¹' dbLe m n (N + xs.length)) :=
  grindWith_mapsSupp _ acc (fun x N => progAt_mapsSupp d x ω N) xs N

/-- **Reading and programming searches agree on the fibre.** On the inputs compressed to the
databases whose entries at the points of a duplicate-free list are `⊥`, the reading search and
the programming search have the same branches. -/
theorem grind_agree (d : ℕ) (ω : Ω) (acc : Ω × Fin n → Bool) (xs : List (Fin m))
    (hnd : xs.Nodup) (b : Option (ℕ × (Ω × Fin n)))
    (M : Matrix (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) ℂ) :
    (grindWith (fun x => readAt d x ω) acc xs).branch b
        (projOff (fiberSet (n := n) d xs.toFinset) * M *
          projOff (fiberSet (n := n) d xs.toFinset)) =
      (grindWith (fun x => progAt d x ω) acc xs).branch b
        (projOff (fiberSet (n := n) d xs.toFinset) * M *
          projOff (fiberSet (n := n) d xs.toFinset)) := by
  classical
  induction xs generalizing b M with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ∉ xs.toFinset := by simpa using (List.nodup_cons.mp hnd).1
    have hnd' : xs.Nodup := (List.nodup_cons.mp hnd).2
    rw [List.toFinset_cons]
    simp only [grindWith]
    refine bind_branch_congr (fun a => readAt_agree_fiberSet d x _ ω a M) (fun a c => ?_) b
    rw [readAt_branch_fiberSet d x _ hx]
    split
    · rfl
    · exact bind_branch_congr (fun r => ih hnd' r _) (fun _ _ => rfl) c

variable [Fintype Ω]

/-- The sampled reading search: draw `ω` from `μ`, read the oracle at the points of `pts ω` in
order until a value passes `acc`, and return `ω` with the result of the search. -/
def grindSign (d : ℕ) (μ : Ω → ℝ≥0) (hμ : ∑ ω, μ ω = 1) (pts : Ω → List (Fin m))
    (acc : Fin n → Bool) :
    SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m))
      (Ω × Option (ℕ × Fin n)) :=
  (sampleLaw μ hμ).bind fun ω =>
    (grindWith (fun x => readAt d x ω) (fun v => acc v.2) (pts ω)).bind fun r =>
      SubInstrument.pure (ω, r.map fun p => (p.1, p.2.2))

/-- The sampled programming search: draw `ω` from `μ`, write a fresh uniform value at the
points of `pts ω` in order until a value passes `acc`, and return `ω` with the result. -/
def grindProg (d : ℕ) (μ : Ω → ℝ≥0) (hμ : ∑ ω, μ ω = 1) (pts : Ω → List (Fin m))
    (acc : Fin n → Bool) :
    SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m))
      (Ω × Option (ℕ × Fin n)) :=
  (sampleLaw μ hμ).bind fun ω =>
    (grindWith (fun x => progAt d x ω) (fun v => acc v.2) (pts ω)).bind fun r =>
      SubInstrument.pure (ω, r.map fun p => (p.1, p.2.2))

/-- **Adaptive reprogramming of a fibre, charged once.** Let every point lie in `pts ω` with
probability at most `ε` when `ω` is drawn from `μ`, and let each `pts ω` be duplicate-free.
Relative to the databases with at most `N` non-`⊥` entries, the reading and the programming
searches are within `2 √(N ε)`, whatever the length of the lists. -/
theorem sidistOn_grind_le (d : ℕ) (μ : Ω → ℝ≥0) (hμ : ∑ ω, μ ω = 1)
    (pts : Ω → List (Fin m)) (hnd : ∀ ω, (pts ω).Nodup) (ε : ℝ≥0)
    (hε : ∀ z, ∑ ω, (μ ω : ℝ) * (if z ∈ pts ω then 1 else 0) ≤ ε)
    (acc : Fin n → Bool) (N : ℕ) :
    sidistOn (Prod.snd ⁻¹' dbLe m n N) (grindSign d μ hμ pts acc) (grindProg d μ hμ pts acc) ≤
      reprogCost ε N := by
  classical
  have hε' : ∀ z, ∑ ω, (μ ω : ℝ) * (if z ∈ (pts ω).toFinset then 1 else 0) ≤ ε := fun z => by
    simpa using hε z
  exact sidistOn_subst_sparse_le μ hμ _ _ (fun ω => fiberSet d (pts ω).toFinset)
    (fun ω a M => bind_branch_congr (fun r => grind_agree d ω _ (pts ω) (hnd ω) r M)
      (fun _ _ => rfl) a)
    _ (N * ε) (by positivity) (fun y hy => sum_fiberSet_le d μ _ ε hε' N y hy)

/-- The sampled reading search over lists of length at most `L` adds at most `L` non-`⊥`
entries. -/
theorem grindSign_mapsSupp (d : ℕ) (μ : Ω → ℝ≥0) (hμ : ∑ ω, μ ω = 1) (pts : Ω → List (Fin m))
    (acc : Fin n → Bool) (L : ℕ) (hL : ∀ ω, (pts ω).length ≤ L) (N : ℕ) :
    MapsSupp (grindSign d μ hμ pts acc) (Prod.snd ⁻¹' dbLe m n N)
      (fun _ => Prod.snd ⁻¹' dbLe m n (N + L)) := by
  refine MapsSupp.bind' (sampleLaw_mapsSupp _ _ _) fun ω => ?_
  exact MapsSupp.bind' (grindWith_readAt_mapsSupp d ω _ (pts ω) N) fun _ =>
    MapsSupp.mono_right (mapsSupp_pure _ _) fun _ => Set.preimage_mono (dbLe_mono (by grind))

/-- The sampled programming search over lists of length at most `L` adds at most `L`
non-`⊥` entries. -/
theorem grindProg_mapsSupp (d : ℕ) (μ : Ω → ℝ≥0) (hμ : ∑ ω, μ ω = 1) (pts : Ω → List (Fin m))
    (acc : Fin n → Bool) (L : ℕ) (hL : ∀ ω, (pts ω).length ≤ L) (N : ℕ) :
    MapsSupp (grindProg d μ hμ pts acc) (Prod.snd ⁻¹' dbLe m n N)
      (fun _ => Prod.snd ⁻¹' dbLe m n (N + L)) := by
  refine MapsSupp.bind' (sampleLaw_mapsSupp _ _ _) fun ω => ?_
  exact MapsSupp.bind' (grindWith_progAt_mapsSupp d ω _ (pts ω) N) fun _ =>
    MapsSupp.mono_right (mapsSupp_pure _ _) fun _ => Set.preimage_mono (dbLe_mono (by grind))

end Search

end CatCrypt.Quantum.QROM
