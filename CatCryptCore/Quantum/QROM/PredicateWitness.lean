/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.PredicateBound
public import CatCryptCore.Quantum.QROM.CollisionExtract
public import CatCryptCore.Quantum.QROM.SigGame

/-!
# The witness form of the predicate bound

A `q`-query adversary `A : QAdv m n w q` against a uniformly random function
`H : Fin m → Fin n`, whose output is read from the computational basis of its register by
`out : Fin (m * n * w) → List (Fin m)` with lists of length at most `qP`, outputs points `z`
such that the monotone property `P` holds on the restriction `restr z H` with probability at
most `(∑_{i < q + qP} √(10 p (i + 1)))²`, where `p` is a step bound of `P`.

The proof relates the standard and the compressed oracle at the output points, as
`CollisionExtract` does for collisions. In the purified standard run the oracle register
holds the decompressed database `D ψ` of the compressed state `ψ`. The test reads `P` on the
restriction of the database to the output points, so decompression off these points commutes
with it. Decompression `1 - rDb x` at an output point `x` moves at most `√(2 c) ‖v‖` into the
test from a vector `v` supported on databases with at most `j` entries, where `c` is the step
bound at weight `j` (`nrm_predDbProj_decompAt_le`): the part of `v` whose restriction off `x`
satisfies the test is orthogonal to the rest and is fixed by decompression at `x`. The test
on the compressed state is part of `predDbProj P`, which `prDbPred_le` bounds along the query
chain. The output points act as `qP` further steps of the chain.

## Main definitions

* `restrDb z D` — the database that agrees with `D` on the points of `z`
* `decompSet S` — decompression of the database entries in `S`
* `witProj P out` — the test of `P` on the restriction of the database to the output

## Main results

* `nrm_predDbProj_decompAt_le` — decompression at one entry moves at most `√(2 c) ‖v‖` into
  a monotone property
* `nrm_restrProj_decompDB_le` — the test at the points `z` of the decompressed database
* `prOut_withFinalB_eq_trace` — a diagonal final test as a trace
* `prWitReal_le` — the real form of the bound
* `prWitness_le` — the witness form of the predicate bound (FAEST v3.0, Lemma 10.44)

## References

* [Chung, Fehr, Huang, Liao — On the Compressed-Oracle Technique, and Post-Quantum
  Security of Proofs of Sequential Work, EUROCRYPT 2021, ePrint 2020/1305], Theorem 5.17
* [Baum et al. — FAEST v3.0 specification], Lemma 10.44
* [Zhandry — How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability, CRYPTO 2019, ePrint 2018/276], Lemma 5
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal
open Matrix CatCrypt.Quantum CatCrypt.Quantum.TensorProduct
  CatCrypt.Quantum.UnitaryChannel CatCrypt.Quantum.Measurement

noncomputable section

namespace CatCrypt.Quantum.QROM

/-! ## Restriction of a database to a list of points -/

section Restr

variable {m n : ℕ}

/-- The database that agrees with `D` on the points of `z` and is undefined elsewhere. -/
def restrDb (z : List (Fin m)) (D : Db m n) : Db m n :=
  fun x => if x ∈ z then D x else Fin.last n

/-- At a database without `⊥` entries, the restriction is `restr`. -/
theorem restrDb_castSucc (z : List (Fin m)) (H : Fin m → Fin n) :
    restrDb z (fun x => (H x).castSucc) = restr z H := by
  funext x
  simp [restrDb, restr]

/-- The restriction has at most the weight of the database. -/
theorem weight_restrDb_le (z : List (Fin m)) (D : Db m n) : (restrDb z D).weight ≤ D.weight := by
  unfold Db.weight restrDb
  refine Finset.card_le_card fun x hx => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  split_ifs at hx <;> simp_all

/-- Updating an entry in `z` commutes with the restriction to `z`. -/
theorem restrDb_update_of_mem {z : List (Fin m)} {x : Fin m} (hx : x ∈ z) (D : Db m n)
    (e : Fin (n + 1)) :
    restrDb z (Function.update D x e) = Function.update (restrDb z D) x e := by
  funext y
  by_cases hy : y = x <;> simp_all [restrDb]

/-- The restriction to `z` of a monotone property is monotone. -/
theorem mono_restrDb {P : Db m n → Bool} (hm : Mono P) (z : List (Fin m)) :
    Mono fun D => P (restrDb z D) := by
  intro D D' hD hP
  refine hm _ _ (fun x hx => ?_) hP
  simp only [restrDb] at hx ⊢
  split_ifs at hx ⊢ <;> simp_all

/-- A monotone property of the restriction holds on the database. -/
theorem eq_true_of_restrDb {P : Db m n → Bool} (hm : Mono P) (z : List (Fin m)) (D : Db m n)
    (h : P (restrDb z D) = true) : P D = true :=
  hm _ _ (fun x hx => by simp only [restrDb] at hx ⊢; split_ifs at hx ⊢ <;> simp_all) h

end Restr

/-! ## Decompression at one entry -/

section Step

variable {m n : ℕ} [NeZero n]

omit [NeZero n] in
/-- Decompression at one entry adds at most one non-`⊥` entry to the support. -/
theorem supp_decompAt (x : Fin m) (j : ℕ) (v : Fin ((n + 1) ^ m) → ℂ)
    (hv : ∀ i, j < dbWeight (m := m) (n := n) i → v i = 0) :
    ∀ i, j + 1 < dbWeight (m := m) (n := n) i → (decompAt m n x *ᵥ v) i = 0 := by
  intro i hi
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : decompAt m n x i k = 0
  · rw [hk, zero_mul]
  · have := dbWeight_le_of_dbOp_update x (decompEntry n) i k hk
    rw [hv k (by omega), mul_zero]

omit [NeZero n] in
/-- The squared norm of a sum of two vectors with disjoint supports. -/
theorem nrm_sq_add_of_disjoint {N : ℕ} (a b : Fin N → ℂ) (h : ∀ i, a i = 0 ∨ b i = 0) :
    nrm (a + b) ^ 2 = nrm a ^ 2 + nrm b ^ 2 := by
  simp only [nrm_sq_eq_sum_norm_sq, ← Finset.sum_add_distrib, Pi.add_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h i with h | h <;> simp [h]

omit [NeZero n] in
/-- The norm bound from the orthogonal splitting. -/
theorem le_add_of_sq_eq {X Y a b s e : ℝ} (hY : 0 ≤ Y) (ha : 0 ≤ a) (hs : 0 ≤ s)
    (he : 0 ≤ e) (h1 : X ^ 2 = a ^ 2 + b ^ 2) (h2 : Y ^ 2 = s ^ 2 + b ^ 2) (h3 : a ≤ s + e) :
    X ≤ Y + e := by
  have hsY : s ≤ Y := by nlinarith [sq_nonneg b]
  have h4 : X ^ 2 ≤ (Y + e) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (X - Y - e)]

/-- Decompression at the entry `x` moves at most `√(2 c) ‖v‖` into a monotone property `P`,
from a vector supported on databases with at most `j` entries, when `c` bounds the step
probability at `x` and weight `j`. -/
theorem nrm_predDbProj_decompAt_le (P : Db m n → Bool) (hm : Mono P) (x : Fin m) (j : ℕ)
    (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ D : Db m n, D.weight ≤ j → P D = false →
      ((Finset.univ.filter fun u : Fin n => P (Function.update D x u.castSucc)).card : ℝ) / n
        ≤ c)
    (v : Fin ((n + 1) ^ m) → ℂ) (hv : ∀ i, j < dbWeight (m := m) (n := n) i → v i = 0) :
    nrm (predDbProj P *ᵥ (decompAt m n x *ᵥ v)) ≤
      nrm (predDbProj P *ᵥ v) + Real.sqrt (2 * c) * nrm v := by
  classical
  set Q := predDbProj P with hQ
  set O := offPredDb m n P x with hO
  set R : Matrix (Fin ((n + 1) ^ m)) (Fin ((n + 1) ^ m)) ℂ := Matrix.diagonal fun k =>
    if P (Function.update ((dbIndex m n).symm k) x (Fin.last n)) then 1 else 0 with hR
  set D := decompAt m n x with hD
  have hOR : O + R = 1 := by
    rw [hO, hR, offPredDb, Matrix.diagonal_add, ← Matrix.diagonal_one]
    congr 1
    funext k
    split_ifs <;> simp
  have hRO : R = 1 - O := by rw [← hOR]; abel
  have hdisj : ∀ a b i, (O *ᵥ a) i = 0 ∨ (R *ᵥ b) i = 0 := by
    intro a b i
    simp only [hO, hR, offPredDb, mulVec_diagonal]
    split_ifs <;> simp
  have hOO : O * O = O := by
    rw [hO, offPredDb, Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    split_ifs <;> simp
  have hOH : Oᴴ = O := by
    rw [hO, offPredDb, Matrix.diagonal_conjTranspose]
    congr 1
    funext k
    split_ifs <;> simp_all
  have hQO : Q * O = O * Q := by
    rw [hQ, hO, predDbProj, offPredDb, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    ring
  have hQR : Q * R = R := by
    rw [hQ, hR, predDbProj, Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    by_cases h : P (Function.update ((dbIndex m n).symm k) x (Fin.last n)) = true
    · have h' : P ((dbIndex m n).symm k) = true := by
        refine hm _ _ (fun y hy => ?_) h
        have hyx : y ≠ x := by
          rintro rfl
          exact hy (Function.update_self _ _ _)
        rw [Function.update_of_ne hyx]
      simp [h, h']
    · simp [h]
  have hgO : ∀ i k, (∀ y, y ≠ x → (dbIndex m n).symm i y = (dbIndex m n).symm k y) →
      (if P (Function.update ((dbIndex m n).symm i) x (Fin.last n)) then (0 : ℂ) else 1) =
        if P (Function.update ((dbIndex m n).symm k) x (Fin.last n)) then 0 else 1 := by
    intro i k h
    have e : Function.update ((dbIndex m n).symm i) x (Fin.last n) =
        Function.update ((dbIndex m n).symm k) x (Fin.last n) := by
      funext y
      by_cases hy : y = x <;> simp [hy, h y]
    rw [e]
  have hOD : O * D = D * O := diagonal_mul_dbOp_update_comm x _ hgO _
  have hOr : O * rDb m n x = rDb m n x * O := diagonal_mul_dbOp_update_comm x _ hgO _
  have hRD : R * D = D * R := by
    rw [hRO, Matrix.sub_mul, Matrix.mul_sub, hOD, Matrix.one_mul, Matrix.mul_one]
  have hDu : D ∈ Matrix.unitaryGroup (Fin ((n + 1) ^ m)) ℂ := decompAt_mem_unitaryGroup x
  have hv' : v = O *ᵥ v + R *ᵥ v := by rw [← add_mulVec, hOR, one_mulVec]
  have hM1 : Q * D = O * (Q * (D * O)) + R * D := by
    calc Q * D = Q * D * (O + R) := by rw [hOR, Matrix.mul_one]
      _ = Q * D * O + Q * (R * D) := by rw [Matrix.mul_add, Matrix.mul_assoc Q D R, hRD]
      _ = O * (Q * (D * O)) + R * D := by
        rw [← Matrix.mul_assoc Q R D, hQR, ← Matrix.mul_assoc O Q, ← hQO, Matrix.mul_assoc Q O,
          ← Matrix.mul_assoc O D O, hOD, Matrix.mul_assoc D O O, hOO, Matrix.mul_assoc Q D O]
  have hM2 : Q = O * (Q * O) + R := by
    calc Q = Q * (O + R) := by rw [hOR, Matrix.mul_one]
      _ = O * (Q * O) + R := by
        rw [Matrix.mul_add, hQR, ← Matrix.mul_assoc O Q O, ← hQO, Matrix.mul_assoc Q O O, hOO]
  have e1 : Q *ᵥ (D *ᵥ v) = O *ᵥ (Q *ᵥ (D *ᵥ (O *ᵥ v))) + R *ᵥ (D *ᵥ v) := by
    simp only [mulVec_mulVec]
    rw [← add_mulVec, ← hM1]
  have e2 : Q *ᵥ v = O *ᵥ (Q *ᵥ (O *ᵥ v)) + R *ᵥ v := by
    simp only [mulVec_mulVec]
    rw [← add_mulVec, ← hM2]
  have hX : nrm (Q *ᵥ (D *ᵥ v)) ^ 2 =
      nrm (O *ᵥ (Q *ᵥ (D *ᵥ (O *ᵥ v)))) ^ 2 + nrm (R *ᵥ (D *ᵥ v)) ^ 2 := by
    rw [e1]
    exact nrm_sq_add_of_disjoint _ _ (hdisj _ _)
  have hY : nrm (Q *ᵥ v) ^ 2 = nrm (O *ᵥ (Q *ᵥ (O *ᵥ v))) ^ 2 + nrm (R *ᵥ v) ^ 2 := by
    rw [e2]
    exact nrm_sq_add_of_disjoint _ _ (hdisj _ _)
  have hb : nrm (R *ᵥ (D *ᵥ v)) = nrm (R *ᵥ v) := by
    rw [mulVec_mulVec, hRD, ← mulVec_mulVec, nrm_mulVec_of_mem_unitaryGroup hDu]
  have ha : nrm (O *ᵥ (Q *ᵥ (D *ᵥ (O *ᵥ v)))) ≤
      nrm (O *ᵥ (Q *ᵥ (O *ᵥ v))) + Real.sqrt (2 * c) * nrm v := by
    have hM3 : O * (Q * (D * O)) = O * (Q * O) - Q * (O * rDb m n x) := by
      rw [hD, decompAt_eq_one_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_sub]
      congr 1
      rw [← hOr, ← Matrix.mul_assoc O Q, ← hQO, Matrix.mul_assoc Q O, ← Matrix.mul_assoc O O, hOO]
    have hb3 : nrm ((Q * (O * rDb m n x)) *ᵥ v) ≤ Real.sqrt (2 * c) * nrm v := by
      rw [← Matrix.mul_assoc]
      exact le_sqrt_mul_of_sq_le (nrm_nonneg _) (nrm_nonneg _)
        (nrm_sq_predDb_rDb_le P x j c hc0 hc v hv)
    have hneg : ∀ u : Fin ((n + 1) ^ m) → ℂ, nrm (-u) = nrm u := fun u => by
      unfold nrm
      rw [WithLp.toLp_neg, norm_neg]
    simp only [mulVec_mulVec]
    rw [hM3, sub_mulVec, sub_eq_add_neg]
    refine (nrm_add_le _ _).trans ?_
    rw [hneg]
    exact add_le_add le_rfl hb3
  exact le_add_of_sq_eq (nrm_nonneg _) (nrm_nonneg _) (nrm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (nrm_nonneg _)) hX (by rw [hY, hb]) ha

end Step

/-! ## Decompression on a set of entries -/

section Set

variable {m n : ℕ} [NeZero n]

variable (m n) in
/-- Decompression of the database entries in `S`. -/
def decompSet (S : Finset (Fin m)) : Matrix (Fin ((n + 1) ^ m)) (Fin ((n + 1) ^ m)) ℂ :=
  dbOp m n fun y => if y ∈ S then decompEntry n else 1

omit [NeZero n] in
/-- Decompression on the empty set is the identity. -/
theorem decompSet_empty : decompSet m n ∅ = 1 := by
  rw [decompSet, show (fun y : Fin m => if y ∈ (∅ : Finset (Fin m)) then decompEntry n else 1) = 1
    from funext fun y => by simp, dbOp_one]

omit [NeZero n] in
/-- Decompression on `insert x S` is decompression at `x` after decompression on `S`. -/
theorem decompSet_insert {x : Fin m} {S : Finset (Fin m)} (hx : x ∉ S) :
    decompSet m n (insert x S) = decompAt m n x * decompSet m n S := by
  rw [decompSet, decompSet, decompAt, dbOp_mul]
  congr 1
  funext y
  by_cases hy : y = x <;> simp [hy, hx]

/-- Decompression on a set of entries is unitary. -/
theorem decompSet_mem_unitaryGroup (S : Finset (Fin m)) :
    decompSet m n S ∈ Matrix.unitaryGroup (Fin ((n + 1) ^ m)) ℂ := by
  refine dbOp_mem_unitaryGroup _ fun y => ?_
  split_ifs
  · exact decompEntry_mem_unitaryGroup n
  · exact one_mem _

omit [NeZero n] in
/-- Decompression of the database is decompression on `S` followed by decompression off
`S`. -/
theorem decompDB_eq_dbOp_mul_decompSet (S : Finset (Fin m)) :
    decompDB m n = dbOp m n (fun y => if y ∈ S then 1 else decompEntry n) * decompSet m n S := by
  rw [decompSet, dbOp_mul, decompDB_eq_dbOp]
  congr 1
  funext y
  split_ifs <;> simp

omit [NeZero n] in
/-- A diagonal operator whose entries depend only on the entries in `S` commutes with an
entrywise product operator that is the identity on `S`. -/
theorem diagonal_mul_dbOp_comm_of_eq_one (S : Finset (Fin m)) (g : Fin ((n + 1) ^ m) → ℂ)
    (hg : ∀ i j, (∀ y ∈ S, (dbIndex m n).symm i y = (dbIndex m n).symm j y) → g i = g j)
    (F : Fin m → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hF : ∀ y ∈ S, F y = 1) :
    Matrix.diagonal g * dbOp m n F = dbOp m n F * Matrix.diagonal g := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : dbOp m n F i j = 0
  · rw [h, mul_zero, zero_mul]
  · have hy : ∀ y ∈ S, (dbIndex m n).symm i y = (dbIndex m n).symm j y := by
      intro y hyS
      by_contra hc
      simp only [dbOp_apply, Finset.prod_eq_zero_iff] at h
      exact h ⟨y, Finset.mem_univ y, by simp [hF y hyS, hc]⟩
    rw [hg i j hy, mul_comm]

omit [NeZero n] in
/-- Decompression on `S` adds at most `|S|` non-`⊥` entries to the support. -/
theorem supp_decompSet (S : Finset (Fin m)) :
    ∀ (j : ℕ) (v : Fin ((n + 1) ^ m) → ℂ), (∀ i, j < dbWeight (m := m) (n := n) i → v i = 0) →
      ∀ i, j + S.card < dbWeight (m := m) (n := n) i → (decompSet m n S *ᵥ v) i = 0 := by
  induction S using Finset.induction_on with
  | empty => intro j v hv i hi; simpa [decompSet_empty] using hv i hi
  | @insert x S hx ih =>
    intro j v hv i hi
    rw [decompSet_insert hx, ← mulVec_mulVec]
    refine supp_decompAt x (j + S.card) _ (ih j v hv) i ?_
    rw [Finset.card_insert_of_notMem hx] at hi
    omega

/-- Decompression on `S` moves at most `∑_{i < |S|} √(2 c (j + i)) ‖v‖` into a monotone
property, when `c i` bounds its step probability at the entries of `S` and weight `i`. -/
theorem nrm_predDbProj_decompSet_le (P : Db m n → Bool) (hm : Mono P) (c : ℕ → ℝ)
    (hc0 : ∀ i, 0 ≤ c i) (S : Finset (Fin m))
    (hc : ∀ x ∈ S, ∀ (i : ℕ) (D : Db m n), D.weight ≤ i → P D = false →
      ((Finset.univ.filter fun u : Fin n => P (Function.update D x u.castSucc)).card : ℝ) / n
        ≤ c i)
    (j : ℕ) (v : Fin ((n + 1) ^ m) → ℂ) (hv : ∀ i, j < dbWeight (m := m) (n := n) i → v i = 0) :
    nrm (predDbProj P *ᵥ (decompSet m n S *ᵥ v)) ≤
      nrm (predDbProj P *ᵥ v) + (∑ i ∈ Finset.range S.card, Real.sqrt (2 * c (j + i))) * nrm v := by
  induction S using Finset.induction_on with
  | empty => simp [decompSet_empty]
  | @insert x S hx ih =>
    have hw := supp_decompSet S j v hv
    have h1 := nrm_predDbProj_decompAt_le P hm x (j + S.card) (c (j + S.card)) (hc0 _)
      (fun D hD hPD => hc x (Finset.mem_insert_self x S) _ D hD hPD) _ hw
    have h2 := ih (fun y hy => hc y (Finset.mem_insert_of_mem hy))
    rw [nrm_mulVec_of_mem_unitaryGroup (decompSet_mem_unitaryGroup S)] at h1
    rw [decompSet_insert hx, ← mulVec_mulVec, Finset.card_insert_of_notMem hx,
      Finset.sum_range_succ]
    nlinarith [nrm_nonneg v]

omit [NeZero n] in
/-- `√(2 max t 0) ≤ √(10 t)`. -/
theorem sqrt_two_max_le (t : ℝ) : Real.sqrt (2 * max t 0) ≤ Real.sqrt (10 * t) := by
  rcases le_total 0 t with h | h
  · rw [max_eq_left h]
    exact Real.sqrt_le_sqrt (by linarith)
  · rw [max_eq_right h, mul_zero, Real.sqrt_zero]
    exact Real.sqrt_nonneg _

/-- The test of `P` at the points `z` of the decompressed database exceeds the test of `P` on
the compressed database by at most `∑_{i < |z|} √(10 p (j + i + 1)) ‖v‖`, for a vector
supported on databases with at most `j` entries. -/
theorem nrm_restrProj_decompDB_le (P : Db m n → Bool) (p : ℕ → ℝ) (hm : Mono P)
    (hp : StepBound P p) (z : List (Fin m)) (j : ℕ) (v : Fin ((n + 1) ^ m) → ℂ)
    (hv : ∀ i, j < dbWeight (m := m) (n := n) i → v i = 0) :
    nrm (predDbProj (fun D => P (restrDb z D)) *ᵥ (decompDB m n *ᵥ v)) ≤
      nrm (predDbProj P *ᵥ v) +
        (∑ i ∈ Finset.range z.toFinset.card, Real.sqrt (10 * p (j + i + 1))) * nrm v := by
  classical
  set Q' := predDbProj (m := m) (n := n) fun D => P (restrDb z D) with hQ'
  set S := z.toFinset with hS
  set F : Fin m → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun y => if y ∈ S then 1 else decompEntry n with hF
  have hcomm : Q' * dbOp m n F = dbOp m n F * Q' := by
    refine diagonal_mul_dbOp_comm_of_eq_one S _ (fun i k h => ?_) F (fun y hy => by simp [hF, hy])
    have e : restrDb z ((dbIndex m n).symm i) = restrDb z ((dbIndex m n).symm k) := by
      funext y
      simp only [restrDb]
      split_ifs with hy
      · exact h y (List.mem_toFinset.mpr hy)
      · rfl
    simp only [e]
  have hFu : dbOp m n F ∈ Matrix.unitaryGroup (Fin ((n + 1) ^ m)) ℂ := by
    refine dbOp_mem_unitaryGroup _ fun y => ?_
    simp only [hF]
    split_ifs
    · exact one_mem _
    · exact decompEntry_mem_unitaryGroup n
  have h1 : nrm (Q' *ᵥ (decompDB m n *ᵥ v)) = nrm (Q' *ᵥ (decompSet m n S *ᵥ v)) := by
    rw [decompDB_eq_dbOp_mul_decompSet S, ← mulVec_mulVec, mulVec_mulVec _ Q', hcomm,
      ← mulVec_mulVec, nrm_mulVec_of_mem_unitaryGroup hFu]
  have hc : ∀ x ∈ S, ∀ (i : ℕ) (D : Db m n), D.weight ≤ i → P (restrDb z D) = false →
      ((Finset.univ.filter fun u : Fin n =>
        P (restrDb z (Function.update D x u.castSucc))).card : ℝ) / n ≤ max (p (i + 1)) 0 := by
    intro x hx i D hD hPD
    have hx' : x ∈ z := List.mem_toFinset.mp hx
    simp only [restrDb_update_of_mem hx']
    exact (hp (i + 1) x (restrDb z D) ((weight_restrDb_le z D).trans (by omega)) hPD).trans
      (le_max_left _ _)
  have h2 := nrm_predDbProj_decompSet_le (fun D => P (restrDb z D)) (mono_restrDb hm z)
    (fun i => max (p (i + 1)) 0) (fun _ => le_max_right _ _) S hc j v hv
  have h3 : nrm (Q' *ᵥ v) ≤ nrm (predDbProj P *ᵥ v) := by
    have hsq : nrm (Q' *ᵥ v) ^ 2 ≤ nrm (predDbProj P *ᵥ v) ^ 2 := by
      rw [nrm_sq_eq_sum_norm_sq, nrm_sq_eq_sum_norm_sq]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [hQ', predDbProj, mulVec_diagonal]
      by_cases h : P (restrDb z ((dbIndex m n).symm i)) = true
      · simp [h, eq_true_of_restrDb hm z _ h]
      · simp only [h, Bool.false_eq_true, ite_false, zero_mul, norm_zero]
        exact pow_le_pow_left₀ le_rfl (norm_nonneg _) 2
    exact (pow_le_pow_iff_left₀ (nrm_nonneg _) (nrm_nonneg _) two_ne_zero).mp hsq
  have h4 : ∑ i ∈ Finset.range S.card, Real.sqrt (2 * max (p (j + i + 1)) 0) ≤
      ∑ i ∈ Finset.range S.card, Real.sqrt (10 * p (j + i + 1)) :=
    Finset.sum_le_sum fun i _ => sqrt_two_max_le _
  rw [h1]
  refine h2.trans ?_
  exact add_le_add h3 (mul_le_mul_of_nonneg_right h4 (nrm_nonneg _))

end Set

/-! ## The test at the output on the total register -/

section Total

variable {m n d : ℕ} [NeZero n]

variable (m n) in
/-- The projector onto the total-register indices `(a, k)` whose database `k` restricted to the
points of the output `out a` satisfies `P`. -/
def witProj (P : Db m n → Bool) (out : Fin d → List (Fin m)) :
    Matrix (Fin (d * (n + 1) ^ m)) (Fin (d * (n + 1) ^ m)) ℂ :=
  Matrix.diagonal fun K => if P (restrDb (out ((finProdEquiv d ((n + 1) ^ m)).symm K).1)
    ((dbIndex m n).symm ((finProdEquiv d ((n + 1) ^ m)).symm K).2)) then 1 else 0

omit [NeZero n] in
/-- On the slice `a`, `witProj P out` is the test of `P` at the points `out a`. -/
theorem dbSlice_witProj_mulVec (P : Db m n → Bool) (out : Fin d → List (Fin m))
    (v : Fin (d * (n + 1) ^ m) → ℂ) (a : Fin d) :
    dbSlice (witProj m n P out *ᵥ v) a =
      predDbProj (fun D => P (restrDb (out a) D)) *ᵥ dbSlice v a := by
  funext i
  simp only [dbSlice, witProj, predDbProj, mulVec_diagonal, Equiv.symm_apply_apply]

omit [NeZero n] in
/-- The triangle inequality for the `ℓ²` norm of a sum of two nonnegative families. -/
theorem sum_sq_add_mul_le {ι : Type} (s : Finset ι) (x y : ι → ℝ) (X Y t : ℝ) (hX : 0 ≤ X)
    (hY : 0 ≤ Y) (ht : 0 ≤ t) (hx : ∑ a ∈ s, x a ^ 2 = X ^ 2) (hy : ∑ a ∈ s, y a ^ 2 = Y ^ 2) :
    ∑ a ∈ s, (x a + t * y a) ^ 2 ≤ (X + t * Y) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s x y
  rw [hx, hy] at hcs
  have hxy : ∑ a ∈ s, x a * y a ≤ X * Y := by nlinarith [mul_nonneg hX hY]
  have e : ∑ a ∈ s, (x a + t * y a) ^ 2 =
      ∑ a ∈ s, x a ^ 2 + 2 * t * ∑ a ∈ s, x a * y a + t ^ 2 * ∑ a ∈ s, y a ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg₂ _ (congrArg₂ _ rfl (Finset.sum_congr rfl fun a _ => by ring))
      (Finset.sum_congr rfl fun a _ => by ring)
  rw [e, hx, hy]
  nlinarith [mul_le_mul_of_nonneg_left hxy (by positivity : (0 : ℝ) ≤ 2 * t)]

/-- The test at the output of the decompressed state exceeds `predProj P` on the compressed
state `χ` by at most `∑_{i < k} √(10 p (j + i + 1)) ‖χ‖`, for `χ` supported on databases with
at most `j` entries and outputs of length at most `k`. -/
theorem nrm_witProj_decompDB_le (P : Db m n → Bool) (p : ℕ → ℝ) (hm : Mono P)
    (hp : StepBound P p) (out : Fin d → List (Fin m)) (k : ℕ) (hout : ∀ a, (out a).length ≤ k)
    (j : ℕ) (χ : Fin (d * (n + 1) ^ m) → ℂ) (hχ : SuppLe (m := m) (n := n) j χ) :
    nrm (witProj m n P out *ᵥ (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ decompDB m n) *ᵥ χ)) ≤
      nrm (predProj P d *ᵥ χ) + (∑ i ∈ Finset.range k, Real.sqrt (10 * p (j + i + 1))) * nrm χ := by
  set t := ∑ i ∈ Finset.range k, Real.sqrt (10 * p (j + i + 1)) with ht
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hsupp : ∀ a i, j < dbWeight (m := m) (n := n) i → dbSlice χ a i = 0 := fun a i hi =>
    hχ _ (by rw [totWeight, Equiv.symm_apply_apply]; exact hi)
  have hslice : ∀ a, nrm (dbSlice (witProj m n P out *ᵥ
      (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ decompDB m n) *ᵥ χ)) a) ≤
      nrm (predDbProj P *ᵥ dbSlice χ a) + t * nrm (dbSlice χ a) := by
    intro a
    rw [dbSlice_witProj_mulVec, one_kronecker_mulVec_dbSlice]
    refine (nrm_restrProj_decompDB_le P p hm hp (out a) j _ (hsupp a)).trans ?_
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (nrm_nonneg _))
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr ((List.toFinset_card_le _).trans (hout a)))
      fun _ _ _ => Real.sqrt_nonneg _
  have hX : ∑ a, nrm (predDbProj P *ᵥ dbSlice χ a) ^ 2 = nrm (predProj P d *ᵥ χ) ^ 2 := by
    rw [nrm_sq_eq_sum_dbSlice (predProj P d *ᵥ χ)]
    simp only [predProj, one_kronecker_mulVec_dbSlice]
  have hY : ∑ a, nrm (dbSlice χ a) ^ 2 = nrm χ ^ 2 := (nrm_sq_eq_sum_dbSlice χ).symm
  have hsq := sum_sq_add_mul_le Finset.univ _ _ _ _ t (nrm_nonneg _) (nrm_nonneg _) ht0 hX hY
  have hlhs : nrm (witProj m n P out *ᵥ (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ decompDB m n) *ᵥ χ))
      ^ 2 ≤ (nrm (predProj P d *ᵥ χ) + t * nrm χ) ^ 2 := by
    rw [nrm_sq_eq_sum_dbSlice]
    refine (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (nrm_nonneg _) (hslice a) 2).trans hsq
  exact (pow_le_pow_iff_left₀ (nrm_nonneg _)
    (add_nonneg (nrm_nonneg _) (mul_nonneg ht0 (nrm_nonneg _))) two_ne_zero).mp hlhs

end Total

/-! ## The witness probability against a random oracle -/

section Witness

variable {m n w q : ℕ} [NeZero n]

/-- The acceptance probability of a diagonal final test is the trace of the projected final
state. -/
theorem prOut_withFinalB_eq_trace (A : QAdv m n w q) (g : Fin (m * n * w) → Bool)
    (H : Fin m → Fin n) :
    prOut (A.withFinalB g) H = ENNReal.ofReal
      (((diagB g * runOp A H) * A.init.val * (diagB g * runOp A H)ᴴ).trace.re) := by
  unfold prOut prTrue_Q
  rw [run_branch_true]
  rfl

omit [NeZero n] in
/-- At a database without `⊥` entries, the block of `witProj P out` is the test of `P` on the
restriction of the function the database holds. -/
theorem diagonal_witProj_castSucc (P : Db m n → Bool) (out : Fin (m * n * w) → List (Fin m))
    (H : Fin m → Fin n) :
    (Matrix.diagonal fun a => if P (restrDb (out ((finProdEquiv (m * n * w) ((n + 1) ^ m)).symm
      (finProdEquiv (m * n * w) ((n + 1) ^ m) (a, dbIndex m n fun x => (H x).castSucc))).1)
        ((dbIndex m n).symm ((finProdEquiv (m * n * w) ((n + 1) ^ m)).symm
          (finProdEquiv (m * n * w) ((n + 1) ^ m) (a, dbIndex m n fun x => (H x).castSucc))).2))
        then (1 : ℂ) else 0) = diagB fun a => P (restr (out a) H) := by
  simp only [Equiv.symm_apply_apply, restrDb_castSucc, diagB]

/-- The averaged witness probability is the probability of `witProj P out` after the standard
oracle on the database register, started from the decompressed empty database. -/
theorem prWit_eq_trace (A : QAdv m n w q) (P : Db m n → Bool)
    (out : Fin (m * n * w) → List (Fin m)) :
    ((n : ℝ) ^ m)⁻¹ * ∑ H : Fin m → Fin n,
      ((diagB (fun a => P (restr (out a) H)) * runOp A H) * A.init.val *
        (diagB (fun a => P (restr (out a) H)) * runOp A H)ᴴ).trace.re =
      ((witProj m n P out *
          chainOp (stdDbU m n w : Matrix _ _ ℂ) q (fun i => tableLiftU ((n + 1) ^ m) (A.U i))) *
        (A.init.val ⊗ₖ (conjDM (decompDBU m n) (dbEmpty m n)).val) *
        (witProj m n P out *
          chainOp (stdDbU m n w : Matrix _ _ ℂ) q
            (fun i => tableLiftU ((n + 1) ^ m) (A.U i)))ᴴ).trace.re := by
  rw [witProj, diagonal_eq_sum_kronecker_single, stdDbU, tableOracleU,
    trace_sum_kronecker_single_chainOp_blockU, Complex.re_sum]
  have hre : ∀ k (T : ℂ), ((conjDM (decompDBU m n) (dbEmpty m n)).val k k * T).re =
      ((conjDM (decompDBU m n) (dbEmpty m n)).val k k).re * T.re := by
    intro k T
    rw [Complex.mul_re, ← (Complex.nonneg_iff.mp
      ((conjDM (decompDBU m n) (dbEmpty m n)).psd.diag_nonneg (i := k))).2, zero_mul, sub_zero]
  simp only [hre, conjDM_dbEmpty_diag_re]
  simp only [← (dbIndex m n).sum_comp]
  rw [Finset.mul_sum]
  refine Fintype.sum_of_injective (fun (H : Fin m → Fin n) x => (H x).castSucc)
    (fun H H' h => funext fun x => Fin.castSucc_injective n (congrFun h x)) _ _ ?_ ?_
  · intro D hD
    obtain ⟨x, hx⟩ : ∃ x, ¬ (((D x : Fin (n + 1)) : ℕ) < n) := by
      by_contra hc
      exact hD ⟨fun x => ⟨D x, not_not.mp fun hx => hc ⟨x, hx⟩⟩, funext fun x => Fin.ext rfl⟩
    simp only [Equiv.symm_apply_apply]
    rw [Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_right hx), zero_mul]
  · intro H
    simp only [Equiv.symm_apply_apply, Fin.val_castSucc, Fin.is_lt, ite_true, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, restrDb_castSucc]
    rw [show dbFun m n (dbIndex m n fun x => (H x).castSucc) = H from
      funext fun x => by simp [dbFun, truncEntry_castSucc], runOp, inv_pow, diagB]

/-- The real form of the witness bound. -/
theorem prWitReal_le (P : Db m n → Bool) (p : ℕ → ℝ) (hm : Mono P) (hp : StepBound P p)
    (h0 : P (fun _ => Fin.last n) = false) (qP : ℕ) (A : QAdv m n w q)
    (out : Fin (m * n * w) → List (Fin m)) (hout : ∀ i, (out i).length ≤ qP) :
    ((n : ℝ) ^ m)⁻¹ * ∑ H : Fin m → Fin n,
      ((diagB (fun a => P (restr (out a) H)) * runOp A H) * A.init.val *
        (diagB (fun a => P (restr (out a) H)) * runOp A H)ᴴ).trace.re ≤
      (∑ i ∈ Finset.range (q + qP), Real.sqrt (10 * p (i + 1))) ^ 2 := by
  obtain ⟨ψ, hψ⟩ := exists_eq_sum_vecMulVec_of_posSemidef (initCmp A).psd
  have hnorm : ∑ k, nrm (ψ k) ^ 2 = 1 := by
    have h := (initCmp A).tr_one
    have htr1 : (∑ k, vecMulVec (ψ k) (star (ψ k))).trace =
        ((∑ k, nrm (ψ k) ^ 2 : ℝ) : ℂ) := by
      rw [trace_sum, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [trace_vecMulVec, dotProduct_star_self]
    rw [hψ, htr1] at h
    exact_mod_cast h
  obtain ⟨V, hV⟩ : ∃ V : Matrix (Fin (m * n * w * (n + 1) ^ m))
      (Fin (m * n * w * (n + 1) ^ m)) ℂ, V = ↑(decompU m n w) := ⟨_, rfl⟩
  have hVu : V ∈ Matrix.unitaryGroup (Fin (m * n * w * (n + 1) ^ m)) ℂ := hV ▸ (decompU m n w).prop
  have hDH : (decompDB m n)ᴴ = decompDB m n := by
    simp only [decompDB_eq_dbOp, dbOp_conjTranspose, decompEntry_conjTranspose]
  have hVH : Vᴴ =
      (1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ decompDB m n := by
    rw [hV, decompU, oneKronU_val, conjTranspose_kronecker, conjTranspose_one]
    exact congrArg _ hDH
  have hVeq : V = Vᴴ := by
    rw [hVH, hV, decompU, oneKronU_val]
    rfl
  have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hVu
  have hVV' : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hVu
  have hVV2 : V * V = 1 := by
    nth_rewrite 2 [hVeq]
    exact hVV'
  have hW : ∀ i, V *
      (tableLiftU ((n + 1) ^ m) (A.U i) : Matrix _ _ ℂ) =
      (tableLiftU ((n + 1) ^ m) (A.U i) : Matrix _ _ ℂ) * V := by
    intro i
    rw [hV, decompU, oneKronU_val, tableLiftU_val, kronecker_mul_kronecker, kronecker_mul_kronecker,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  have hcmp : ((cmpLocalU m n w : Matrix.unitaryGroup _ ℂ) :
      Matrix (Fin (m * n * w * (n + 1) ^ m)) (Fin (m * n * w * (n + 1) ^ m)) ℂ) =
      Vᴴ * (stdDbU m n w : Matrix _ _ ℂ) * V := by
    rw [hV, cmpLocalU_eq_cmpOracleU, ← star_eq_conjTranspose]
    rfl
  have hX : V * (initCmp A).val * Vᴴ =
      A.init.val ⊗ₖ (conjDM (decompDBU m n) (dbEmpty m n)).val := by
    rw [hV, initCmp, kronDM_val, conjDM_val, decompU, oneKronU_val, conjTranspose_kronecker,
      conjTranspose_one, kronecker_mul_kronecker, kronecker_mul_kronecker, Matrix.one_mul,
      Matrix.mul_one]
  set Q0 := projLe m n (m * n * w) 0 with hQ0
  have hQH : Q0ᴴ = Q0 := by
    rw [hQ0]
    ext K L
    rw [conjTranspose_apply, projLe_apply, projLe_apply]
    by_cases h : K = L
    · subst h; split_ifs <;> simp
    · simp [h, Ne.symm h]
  have hQI : Q0 * Q0 = Q0 := by
    rw [hQ0, projLe, kronecker_mul_kronecker, Matrix.one_mul, dbProjLe,
      Matrix.diagonal_mul_diagonal]
    congr 2
    funext k
    split_ifs <;> simp
  have hQρ : Q0 * (initCmp A).val = (initCmp A).val := by
    have h1 : WeightBound (m := m) (n := n)
        (1 : Matrix (Fin (m * n * w * (n + 1) ^ m)) (Fin (m * n * w * (n + 1) ^ m)) ℂ) 0 :=
      weightBound_of_apply_ne_zero_eq fun K L h => by
        by_contra hc
        exact h (Matrix.one_apply_ne hc)
    simpa using projLe_mul_of_weightBound h1 (initCmp_apply_ne_zero A)
  have hρH : ((initCmp A).val)ᴴ = (initCmp A).val := (initCmp A).psd.isHermitian
  have hρQ : (initCmp A).val * Q0 = (initCmp A).val := by
    have := congrArg conjTranspose hQρ
    rwa [conjTranspose_mul, hρH, hQH] at this
  set a := ∑ i ∈ Finset.range q, Real.sqrt (10 * p (i + 1)) with ha
  set t := ∑ i ∈ Finset.range qP, Real.sqrt (10 * p (q + i + 1)) with ht
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hsplit : ∑ i ∈ Finset.range (q + qP), Real.sqrt (10 * p (i + 1)) = a + t := by
    rw [Finset.sum_range_add]
  rw [prWit_eq_trace, ← hX, hsplit]
  set C := chainOp (stdDbU m n w : Matrix _ _ ℂ) q
    (fun i => tableLiftU ((n + 1) ^ m) (A.U i)) with hC
  set P' := witProj m n P out with hP'
  have hCc : chainOp (cmpLocalU m n w : Matrix _ _ ℂ) q
      (fun i => tableLiftU ((n + 1) ^ m) (A.U i)) = Vᴴ * C * V := by
    rw [hcmp]
    exact chainOp_conj _ _ hVV hVV' q _ hW
  have hCV : C * V = Vᴴ * chainOp (cmpLocalU m n w : Matrix _ _ ℂ) q
      (fun i => tableLiftU ((n + 1) ^ m) (A.U i)) := by
    rw [hCc, ← hVeq]
    simp only [← Matrix.mul_assoc, hVV2, Matrix.one_mul]
  have h1 : (P' * C) * (V * (initCmp A).val * Vᴴ) * (P' * C)ᴴ =
      (P' * C * V * Q0) * (initCmp A).val * (P' * C * V * Q0)ᴴ := by
    rw [conjTranspose_mul (P' * C * V) Q0, hQH, conjTranspose_mul (P' * C) V]
    conv_lhs => rw [← hρQ, ← hQρ]
    simp only [Matrix.mul_assoc]
  have hbound : ∀ u, nrm ((P' * C * V * Q0) *ᵥ u) ≤ (a + t) * nrm u := by
    intro u
    have hs : SuppLe (m := m) (n := n) 0 (Q0 *ᵥ u) := by
      intro K hK
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun L _ => ?_
      rw [hQ0, projLe_apply]
      by_cases hKL : K = L
      · simp [hKL, show ¬ totWeight (m := m) (n := n) L ≤ 0 by rw [← hKL]; omega]
      · simp [hKL]
    have hχ : SuppLe (m := m) (n := n) q (chainOp (cmpLocalU m n w : Matrix _ _ ℂ) q
        (fun i => tableLiftU ((n + 1) ^ m) (A.U i)) *ᵥ (Q0 *ᵥ u)) := by
      simpa using suppLe_mulVec_of_weightBound (chainOp_weightBound _
        (by exact cmpLocal_weightBound) q _ fun _ => weightBound_kronecker_one _) hs
    have e : (P' * C * V * Q0) *ᵥ u = P' *ᵥ (((1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ)
        ⊗ₖ decompDB m n) *ᵥ (chainOp (cmpLocalU m n w : Matrix _ _ ℂ) q
          (fun i => tableLiftU ((n + 1) ^ m) (A.U i)) *ᵥ (Q0 *ᵥ u))) := by
      rw [← hVH, Matrix.mul_assoc P' C V, hCV]
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    have hw := nrm_witProj_decompDB_le P p hm hp out qP hout q _ hχ
    have hQb := nrm_proj_chainOp_le (m := m) (n := n) (predProj P (m * n * w))
      (cmpLocalU m n w : Matrix _ _ ℂ) (predProj_mul_self P) (predProj_conjTranspose P)
      (cmpLocalU m n w).prop (by exact cmpLocal_weightBound)
      (fun i => Real.sqrt (10 * p (i + 1)))
      (fun j y hy => by exact nrm_predProj_cmpLocal_le P p hm hp j y hy) q
      (fun i => tableLiftU ((n + 1) ^ m) (A.U i)) (fun _ => weightBound_kronecker_one _)
      (fun _ => by
        rw [tableLiftU_val, predProj, kronecker_mul_kronecker, kronecker_mul_kronecker,
          Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one])
      0 _ hs
    rw [predProj_mulVec_eq_zero_of_suppLe P h0 hs, nrm_zero, zero_add] at hQb
    simp only [zero_add] at hQb
    have hn0 : nrm (Q0 *ᵥ u) ≤ nrm u := nrm_proj_mulVec_le hQI hQH u
    have hn1 : nrm (chainOp (cmpLocalU m n w : Matrix _ _ ℂ) q
        (fun i => tableLiftU ((n + 1) ^ m) (A.U i)) *ᵥ (Q0 *ᵥ u)) ≤ nrm u :=
      (nrm_chainOp_mulVec_le _ (fun v => (nrm_mulVec_of_mem_unitaryGroup
        (cmpLocalU m n w).prop v).le) q _ _).trans hn0
    rw [e]
    refine hw.trans ?_
    have h2 : a * nrm (Q0 *ᵥ u) ≤ a * nrm u := mul_le_mul_of_nonneg_left hn0 ha0
    have h3 : t * nrm (chainOp (cmpLocalU m n w : Matrix _ _ ℂ) q
        (fun i => tableLiftU ((n + 1) ^ m) (A.U i)) *ᵥ (Q0 *ᵥ u)) ≤ t * nrm u :=
      mul_le_mul_of_nonneg_left hn1 ht0
    nlinarith
  rw [h1, hψ, trace_mul_sum_vecMulVec_mul_conjTranspose, Complex.ofReal_re]
  calc ∑ k, nrm ((P' * C * V * Q0) *ᵥ ψ k) ^ 2 ≤ ∑ k, ((a + t) * nrm (ψ k)) ^ 2 :=
        Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (nrm_nonneg _) (hbound _) 2
    _ = (a + t) ^ 2 * ∑ k, nrm (ψ k) ^ 2 := by simp only [Finset.mul_sum, mul_pow]
    _ = (a + t) ^ 2 := by rw [hnorm, mul_one]

/-- The witness form of the predicate bound (specification of FAEST v3.0, Lemma 10.44): an
adversary with `q` queries outputs points `z`, at most `qP` of them, such that `P` holds on
the restriction of the random function to `z`, with probability at most
`(∑_{i < q + qP} √(10 p (i + 1)))²`. -/
theorem prWitness_le (P : Db m n → Bool) (p : ℕ → ℝ) (hm : Mono P)
    (hp : StepBound P p) (h0 : P (fun _ => Fin.last n) = false) (qP : ℕ) (A : QAdv m n w q)
    (out : Fin (m * n * w) → List (Fin m)) (hout : ∀ i, (out i).length ≤ qP) :
    ∑ H : Fin m → Fin n, (Fintype.card (Fin m → Fin n) : ℝ≥0∞)⁻¹ *
        prOut (A.withFinalB fun i => P (restr (out i) H)) H ≤
      ENNReal.ofReal ((∑ i ∈ Finset.range (q + qP), Real.sqrt (10 * p (i + 1))) ^ 2) := by
  have hnn : ∀ H : Fin m → Fin n, 0 ≤ ((diagB (fun a => P (restr (out a) H)) * runOp A H) *
      A.init.val * (diagB (fun a => P (restr (out a) H)) * runOp A H)ᴴ).trace.re := fun H =>
    trace_re_nonneg_of_psd (A.init.psd.mul_mul_conjTranspose_same _)
  have hc : ((Fintype.card (Fin m → Fin n) : ℝ≥0∞))⁻¹ = ENNReal.ofReal (((n : ℝ) ^ m)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) m),
      ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  simp only [prOut_withFinalB_eq_trace, hc]
  simp_rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg n) m))]
  rw [← ENNReal.ofReal_sum_of_nonneg fun H _ =>
    mul_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg n) m)) (hnn H), ← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (prWitReal_le P p hm hp h0 qP A out hout)

end Witness

end CatCrypt.Quantum.QROM
