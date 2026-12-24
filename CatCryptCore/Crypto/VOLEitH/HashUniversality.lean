/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import CatCryptCore.ForMathlib.PMFUniformDefs

/-!
# Universality of the FAEST v3 hashes VOLEHash and ZKHash

The almost-universality bounds of FAEST v3 (specification v3.0, Lemmas 4.6 and 4.7) over
an arbitrary finite field `L`, with the short challenge drawn from a finite type `T`
embedded into `L` by an injective map `ι` (in FAEST, `|L| = 2^128` and `|T| = 2^64`).

For `x : Fin N → L` let `P(X) = ∑ᵢ x[i] X^(N-1-i)` (`hashPoly x`).

## Main results

* `voleHash_univ` (Lemma 4.6): for `x ≠ 0` and every target `v ∈ L^4`, a uniform
  `(r, s, t) ∈ L^4 × L^4 × T` satisfies `r i · P(s₀) + P(s_{i+1}) = v i` for all `i < 4`,
  where `s₄ = ι t`, with probability at most `1/|L|^4 + (N-1)^5/(|L|^4 |T|)`.
* `zkHash_univ` (Lemma 4.7): for `x ≠ 0` and every `v ∈ L`, a uniform
  `(r₀, r₁, s, t) ∈ L × L × L × T` satisfies `r₀ P(s) + r₁ P(ι t) = v` with probability at
  most `1/|L| + (N-1)^2/(|L| |T|)`.
-/

@[expose] public section

namespace CatCrypt.Crypto.FAEST.HashUniversality

open Polynomial
open scoped ENNReal

variable {L : Type} [Field L] [Fintype L] [DecidableEq L]

/-! ## Counting -/

/-- A uniform value lies in a set contained in a finset `F` with probability at most
`|F| / |α|`. -/
theorem uniform_le_card_div {α : Type} [Fintype α] [Nonempty α] (S : Set α) (F : Finset α)
    (h : ∀ a ∈ S, a ∈ F) :
    (PMF.uniformFintype α).toOuterMeasure S ≤ F.card / Fintype.card α := by
  classical
  calc (PMF.uniformFintype α).toOuterMeasure S
      ≤ (PMF.uniformFintype α).toOuterMeasure (F : Set α) :=
        (PMF.uniformFintype α).toOuterMeasure.mono h
    _ = F.card / Fintype.card α := by
        rw [PMF.toOuterMeasure_uniformFintype_apply]
        congr 2
        exact Fintype.card_coe F

/-- A polynomial other than the constant `c` takes the value `c` at no more than
`natDegree P` points. -/
theorem card_filter_eval_eq_le (P : L[X]) (c : L) (h : P ≠ C c) :
    (Finset.univ.filter fun x => P.eval x = c).card ≤ P.natDegree := by
  have hne : P - C c ≠ 0 := sub_ne_zero.mpr h
  calc (Finset.univ.filter fun x => P.eval x = c).card
      ≤ (P - C c).roots.toFinset.card := Finset.card_le_card fun x hx => by
        simp only [Finset.mem_filter] at hx
        simp [Multiset.mem_toFinset, mem_roots hne, hx.2]
    _ ≤ (P - C c).natDegree := (Multiset.toFinset_card_le _).trans (card_roots' _)
    _ = P.natDegree := natDegree_sub_C

/-- The root count of `card_filter_eval_eq_le` along an injective map `ι : T → L`. -/
theorem card_filter_eval_comp_le {T : Type} [Fintype T] (ι : T → L)
    (hι : Function.Injective ι) (P : L[X]) (c : L) (h : P ≠ C c) :
    (Finset.univ.filter fun t => P.eval (ι t) = c).card ≤ P.natDegree :=
  (Finset.card_le_card_of_injOn ι (fun t ht => by simpa using ht) hι.injOn).trans
    (card_filter_eval_eq_le P c h)

/-- `(c a + c b) / (c (D a)) = 1 / D + b / (D a)` for `c, a` neither zero nor `⊤`. -/
theorem add_div_cancel_split {c a D : ℝ≥0∞} (b : ℝ≥0∞) (hc0 : c ≠ 0) (hc1 : c ≠ ⊤)
    (ha0 : a ≠ 0) (ha1 : a ≠ ⊤) :
    (c * a + c * b) / (c * (D * a)) = 1 / D + b / (D * a) := by
  rw [← mul_add, ENNReal.mul_div_mul_left _ _ hc0 hc1, ENNReal.add_div]
  congr 1
  nth_rewrite 1 [← one_mul a]
  exact ENNReal.mul_div_mul_right _ _ ha0 ha1

/-! ## VOLEHash (Lemma 4.6) -/

section VoleHash

variable {T : Type} [Fintype T]

/-- The VOLEHash event at a target `v`: `r i · P(s₀) + P(s_{i+1}) = v i` for `i < 4`,
with `s₄ = ι t`. -/
def voleEvent (ι : T → L) (P : L[X]) (v : Fin 4 → L)
    (c : (Fin 4 → L) × (Fin 4 → L) × T) : Prop :=
  ∀ i, c.1 i * P.eval (c.2.1 0) + P.eval ((Fin.snoc (Fin.tail c.2.1) (ι c.2.2) : Fin 4 → L) i)
    = v i

/-- The VOLEHash event is decidable. -/
instance (ι : T → L) (P : L[X]) (v : Fin 4 → L) : DecidablePred (voleEvent ι P v) :=
  fun _ => by unfold voleEvent; infer_instance

/-- The number of `(r, s, t)` in the VOLEHash event of a nonzero polynomial of degree at most `d`.
-/
theorem card_voleEvent_le (ι : T → L) (hι : Function.Injective ι) (P : L[X]) (hP : P ≠ 0)
    {d : ℕ} (hd : P.natDegree ≤ d) (v : Fin 4 → L) :
    (Finset.univ.filter (voleEvent ι P v)).card ≤
      Fintype.card L ^ 4 * Fintype.card T + Fintype.card L ^ 4 * d ^ 5 := by
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (voleEvent ι P v))
    (fun c : (Fin 4 → L) × (Fin 4 → L) × T => P.eval (c.2.1 0) = 0), add_comm]
  refine Nat.add_le_add ?_ ?_
  · -- `P(s₀) ≠ 0`: `r` is determined by `(s, t)`.
    have h := Finset.card_le_card_of_injOn (s := (Finset.univ.filter (voleEvent ι P v)).filter
        fun c => ¬ P.eval (c.2.1 0) = 0)
      (t := (Finset.univ : Finset ((Fin 4 → L) × T))) (fun c => (c.2.1, c.2.2))
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    · simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fun] using h
    intro c hc c' hc' he
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc hc'
    simp only [Prod.mk.injEq] at he
    obtain ⟨r, s, t⟩ := c
    obtain ⟨r', s', t'⟩ := c'
    obtain ⟨rfl, rfl⟩ := he
    refine Prod.ext (funext fun i => ?_) rfl
    have e1 := hc.1 i
    have e2 := hc'.1 i
    exact mul_right_cancel₀ hc.2 (by simp only at e1 e2 ⊢; linear_combination e1 - e2)
  · -- `P(s₀) = 0`: `s₀` is a root, and `s₁, s₂, s₃, ι t` hit their targets.
    by_cases hconst : ∃ a, P = C a
    · obtain ⟨a, rfl⟩ := hconst
      have hempty : (Finset.univ.filter (voleEvent ι (C a) v)).filter
          (fun c => (C a).eval (c.2.1 0) = 0) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun c _ h0 => hP ?_
        rw [eval_C] at h0
        rw [h0, C_0]
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    push Not at hconst
    let w : Fin 4 → L := Fin.cons 0 fun j : Fin 3 => v j.castSucc
    let R : Fin 4 → Finset L := fun j => Finset.univ.filter fun x => P.eval x = w j
    have hsub : (Finset.univ.filter (voleEvent ι P v)).filter
        (fun c => P.eval (c.2.1 0) = 0) ⊆ (Finset.univ : Finset (Fin 4 → L)) ×ˢ
          (Fintype.piFinset R ×ˢ Finset.univ.filter fun t => P.eval (ι t) = v (Fin.last 3)) := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      obtain ⟨hE, h0⟩ := hc
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        Finset.mem_filter, R]
      refine ⟨fun j => ?_, ?_⟩
      · refine Fin.cases ?_ (fun k => ?_) j
        · simpa [w] using h0
        · have := hE k.castSucc
          simp only [h0, mul_zero, zero_add, Fin.snoc_castSucc, Fin.tail] at this
          simpa [w] using this
      · have := hE (Fin.last 3)
        simp only [h0, mul_zero, zero_add, Fin.snoc_last] at this
        exact this
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_piFinset]
    have hR : ∏ j, (R j).card ≤ d ^ 4 := by
      have := Finset.prod_le_pow_card Finset.univ (fun j => (R j).card) d
        fun j _ => (card_filter_eval_eq_le P (w j) (hconst _)).trans hd
      simpa using this
    have hT := (card_filter_eval_comp_le ι hι P (v (Fin.last 3)) (hconst _)).trans hd
    calc Fintype.card L ^ 4 * ((∏ j, (R j).card) *
          (Finset.univ.filter fun t => P.eval (ι t) = v (Fin.last 3)).card)
        ≤ Fintype.card L ^ 4 * (d ^ 4 * d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hR hT)
      _ = Fintype.card L ^ 4 * d ^ 5 := by ring

variable [Nonempty T]

/-- **VOLEHash universality for a polynomial.** For a nonzero `P` of degree at most `d`, a
uniform `(r, s, t)` lies in `voleEvent ι P v` with probability at most
`1/|L|^4 + d^5/(|L|^4 |T|)`. -/
theorem voleEvent_le (ι : T → L) (hι : Function.Injective ι) (P : L[X]) (hP : P ≠ 0)
    {d : ℕ} (hd : P.natDegree ≤ d) (v : Fin 4 → L) :
    (PMF.uniformFintype ((Fin 4 → L) × (Fin 4 → L) × T)).toOuterMeasure
        {c | voleEvent ι P v c} ≤
      1 / (Fintype.card L : ℝ≥0∞) ^ 4 +
        (d : ℝ≥0∞) ^ 5 / ((Fintype.card L : ℝ≥0∞) ^ 4 * Fintype.card T) := by
  classical
  refine (uniform_le_card_div _ (Finset.univ.filter (voleEvent ι P v))
    fun c hc => Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩).trans ?_
  have hL0 : (Fintype.card L : ℝ≥0∞) ^ 4 ≠ 0 := pow_ne_zero _ (by simp)
  have hL1 : (Fintype.card L : ℝ≥0∞) ^ 4 ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  have hT0 : (Fintype.card T : ℝ≥0∞) ≠ 0 := by simp
  have hT1 : (Fintype.card T : ℝ≥0∞) ≠ ⊤ := by simp
  rw [← add_div_cancel_split _ hL0 hL1 hT0 hT1, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin]
  push_cast
  gcongr
  exact_mod_cast card_voleEvent_le ι hι P hP hd v

end VoleHash

/-! ## ZKHash (Lemma 4.7) -/

section ZkHash

variable {T : Type} [Fintype T]

/-- The ZKHash event at a target `v`: `r₀ P(s) + r₁ P(ι t) = v`. -/
def zkEvent (ι : T → L) (P : L[X]) (v : L) (c : L × L × L × T) : Prop :=
  c.1 * P.eval c.2.2.1 + c.2.1 * P.eval (ι c.2.2.2) = v

/-- The ZKHash event is decidable. -/
instance (ι : T → L) (P : L[X]) (v : L) : DecidablePred (zkEvent ι P v) :=
  fun _ => by unfold zkEvent; infer_instance

/-- The number of `(r₀, r₁, s, t)` in the ZKHash event of a nonzero polynomial of degree at most
`d`. -/
theorem card_zkEvent_le (ι : T → L) (hι : Function.Injective ι) (P : L[X]) (hP : P ≠ 0)
    {d : ℕ} (hd : P.natDegree ≤ d) (v : L) :
    (Finset.univ.filter (zkEvent ι P v)).card ≤
      Fintype.card L * Fintype.card L * Fintype.card T +
        Fintype.card L * Fintype.card L * d ^ 2 := by
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (zkEvent ι P v))
    (fun c : L × L × L × T => P.eval c.2.2.1 = 0 ∧ P.eval (ι c.2.2.2) = 0), add_comm]
  refine Nat.add_le_add ?_ ?_
  · -- `(P(s), P(ι t)) ≠ (0, 0)`: one of `r₀, r₁` is determined by the rest.
    have h := Finset.card_le_card_of_injOn (s := (Finset.univ.filter (zkEvent ι P v)).filter
        fun c => ¬ (P.eval c.2.2.1 = 0 ∧ P.eval (ι c.2.2.2) = 0))
      (t := (Finset.univ : Finset (L × L × T)))
      (fun c => (if P.eval c.2.2.1 = 0 then c.1 else c.2.1, c.2.2))
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    · simpa [Finset.card_univ, Fintype.card_prod, mul_assoc] using h
    intro c hc c' hc' he
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc hc'
    obtain ⟨r0, r1, s, t⟩ := c
    obtain ⟨r0', r1', s', t'⟩ := c'
    simp only [Prod.mk.injEq] at he
    obtain ⟨he1, rfl, rfl⟩ := he
    simp only [zkEvent] at hc hc'
    by_cases hs : P.eval s = 0
    · simp only [hs, ite_true] at he1
      subst he1
      have ht : P.eval (ι t) ≠ 0 := fun h => hc.2 ⟨hs, h⟩
      have := mul_right_cancel₀ ht (by linear_combination hc.1 - hc'.1 :
        r1 * P.eval (ι t) = r1' * P.eval (ι t))
      rw [this]
    · simp only [hs, ite_false] at he1
      subst he1
      have := mul_right_cancel₀ hs (by linear_combination hc.1 - hc'.1 :
        r0 * P.eval s = r0' * P.eval s)
      rw [this]
  · -- `P(s) = P(ι t) = 0`: both `s` and `ι t` are roots.
    have hP0 : P ≠ C 0 := by simpa using hP
    have hsub : (Finset.univ.filter (zkEvent ι P v)).filter
        (fun c => P.eval c.2.2.1 = 0 ∧ P.eval (ι c.2.2.2) = 0) ⊆
          (Finset.univ : Finset L) ×ˢ ((Finset.univ : Finset L) ×ˢ
            ((Finset.univ.filter fun x => P.eval x = 0) ×ˢ
              Finset.univ.filter fun t => P.eval (ι t) = 0)) := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp [hc.2.1, hc.2.2]
    refine (Finset.card_le_card hsub).trans ?_
    simp only [Finset.card_product, Finset.card_univ]
    have h1 := (card_filter_eval_eq_le P 0 hP0).trans hd
    have h2 := (card_filter_eval_comp_le ι hι P 0 hP0).trans hd
    calc Fintype.card L * (Fintype.card L * ((Finset.univ.filter fun x => P.eval x = 0).card *
          (Finset.univ.filter fun t => P.eval (ι t) = 0).card))
        ≤ Fintype.card L * (Fintype.card L * (d * d)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2))
      _ = Fintype.card L * Fintype.card L * d ^ 2 := by ring

variable [Nonempty T]

/-- **ZKHash universality for a polynomial.** For a nonzero `P` of degree at most `d`, a
uniform `(r₀, r₁, s, t)` lies in `zkEvent ι P v` with probability at most
`1/|L| + d^2/(|L| |T|)`. -/
theorem zkEvent_le (ι : T → L) (hι : Function.Injective ι) (P : L[X]) (hP : P ≠ 0)
    {d : ℕ} (hd : P.natDegree ≤ d) (v : L) :
    (PMF.uniformFintype (L × L × L × T)).toOuterMeasure {c | zkEvent ι P v c} ≤
      1 / (Fintype.card L : ℝ≥0∞) +
        (d : ℝ≥0∞) ^ 2 / ((Fintype.card L : ℝ≥0∞) * Fintype.card T) := by
  classical
  refine (uniform_le_card_div _ (Finset.univ.filter (zkEvent ι P v))
    fun c hc => Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩).trans ?_
  have hL0 : (Fintype.card L : ℝ≥0∞) * Fintype.card L ≠ 0 := by simp
  have hL1 : (Fintype.card L : ℝ≥0∞) * Fintype.card L ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  have hT0 : (Fintype.card T : ℝ≥0∞) ≠ 0 := by simp
  have hT1 : (Fintype.card T : ℝ≥0∞) ≠ ⊤ := by simp
  rw [← add_div_cancel_split _ hL0 hL1 hT0 hT1, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_prod]
  have e : ((Fintype.card L * (Fintype.card L * (Fintype.card L * Fintype.card T)) : ℕ) :
      ℝ≥0∞) = (Fintype.card L : ℝ≥0∞) * Fintype.card L *
        ((Fintype.card L : ℝ≥0∞) * Fintype.card T) := by push_cast; ring
  rw [e]
  gcongr
  exact_mod_cast card_zkEvent_le ι hι P hP hd v

end ZkHash

/-! ## The coefficient polynomial -/

/-- The polynomial `∑ᵢ x[i] X^(N-1-i)` of the v3 polynomial hashes. -/
noncomputable def hashPoly {N : ℕ} (x : Fin N → L) : L[X] :=
  ∑ i : Fin N, C (x i) * X ^ (N - 1 - i.val)

omit [Fintype L] [DecidableEq L] in
/-- The value of `hashPoly x` at `s` is `∑ᵢ s^(N-1-i) x[i]`. -/
theorem eval_hashPoly {N : ℕ} (x : Fin N → L) (s : L) :
    (hashPoly x).eval s = ∑ i : Fin N, s ^ (N - 1 - i.val) * x i := by
  simp only [hashPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

omit [Fintype L] [DecidableEq L] in
/-- `hashPoly x` has degree at most `N - 1`. -/
theorem natDegree_hashPoly_le {N : ℕ} (x : Fin N → L) :
    (hashPoly x).natDegree ≤ N - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

omit [Fintype L] [DecidableEq L] in
/-- `hashPoly x` is nonzero for a nonzero coefficient vector `x`. -/
theorem hashPoly_ne_zero {N : ℕ} {x : Fin N → L} (hx : x ≠ 0) : hashPoly x ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  intro h
  have hc := congrArg (fun p => p.coeff (N - 1 - i.val)) h
  simp only [hashPoly, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single i (fun j _ hj => ite_eq_right fun e => hj (Fin.ext (by omega)))
    (by simp)] at hc
  exact hi (by simpa using hc)

/-! ## The hashes on input vectors -/

variable {T : Type} [Fintype T] [Nonempty T]

/-- **VOLEHash universality (FAEST v3, Lemma 4.6).** For a nonzero `x : Fin N → L` and a
target `v ∈ L^4`, a uniform `(r, s, t) ∈ L^4 × L^4 × T` satisfies
`r i · P(s₀) + P(s_{i+1}) = v i` for every `i < 4`, where `P(X) = ∑ᵢ x[i] X^(N-1-i)` and
`s₄ = ι t`, with probability at most `1/|L|^4 + (N-1)^5/(|L|^4 |T|)`. -/
theorem voleHash_univ (ι : T → L) (hι : Function.Injective ι) {N : ℕ} (x : Fin N → L)
    (hx : x ≠ 0) (v : Fin 4 → L) :
    (PMF.uniformFintype ((Fin 4 → L) × (Fin 4 → L) × T)).toOuterMeasure
        {c | ∀ i, c.1 i * (∑ g : Fin N, c.2.1 0 ^ (N - 1 - g.val) * x g) +
          (∑ g : Fin N, (Fin.snoc (Fin.tail c.2.1) (ι c.2.2) : Fin 4 → L) i ^ (N - 1 - g.val) *
            x g) = v i} ≤
      1 / (Fintype.card L : ℝ≥0∞) ^ 4 +
        ((N - 1 : ℕ) : ℝ≥0∞) ^ 5 / ((Fintype.card L : ℝ≥0∞) ^ 4 * Fintype.card T) := by
  have := voleEvent_le ι hι (hashPoly x) (hashPoly_ne_zero hx) (natDegree_hashPoly_le x) v
  simpa only [voleEvent, eval_hashPoly] using this

/-- **ZKHash universality (FAEST v3, Lemma 4.7).** For a nonzero `x : Fin N → L` and a
target `v ∈ L`, a uniform `(r₀, r₁, s, t) ∈ L × L × L × T` satisfies
`r₀ ∑ x_g s^(N-1-g) + r₁ ∑ x_g (ι t)^(N-1-g) = v` with probability at most
`1/|L| + (N-1)^2/(|L| |T|)`. -/
theorem zkHash_univ (ι : T → L) (hι : Function.Injective ι) {N : ℕ} (x : Fin N → L)
    (hx : x ≠ 0) (v : L) :
    (PMF.uniformFintype (L × L × L × T)).toOuterMeasure
        {c | c.1 * (∑ g : Fin N, c.2.2.1 ^ (N - 1 - g.val) * x g) +
          c.2.1 * (∑ g : Fin N, ι c.2.2.2 ^ (N - 1 - g.val) * x g) = v} ≤
      1 / (Fintype.card L : ℝ≥0∞) +
        ((N - 1 : ℕ) : ℝ≥0∞) ^ 2 / ((Fintype.card L : ℝ≥0∞) * Fintype.card T) := by
  have := zkEvent_le ι hι (hashPoly x) (hashPoly_ne_zero hx) (natDegree_hashPoly_le x) v
  simpa only [zkEvent, eval_hashPoly] using this

end CatCrypt.Crypto.FAEST.HashUniversality
