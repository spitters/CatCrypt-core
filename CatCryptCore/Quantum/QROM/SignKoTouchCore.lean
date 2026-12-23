/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.SignHidSplit
public import CatCryptCore.Quantum.QROM.SignTreeStartWrites
public import CatCryptCore.Quantum.QROM.StratAbsorb
public import CatCryptCore.Quantum.QROM.MRGenFinalHIter
public import CatCryptCore.Quantum.QROM.SigGameStratNF

/-!
# Read chains and the outcome of a read strategy

The classical outcome of `readStrat`, the points of the reads of a verifier, the length,
extension, split and prefixes of a read chain, the first difference of two read chains, and the
writes and reads of a read program at a point they miss.

## Main definitions

* `readOutcome` — the classical outcome of `readStrat`
* `verPts` — the points of `V` reads at the values `l`

## Main results

* `readPost_eq_readOutcome` — the acceptance measurement is the test of the outcome
* `card_filter_proj_div` — the density of the values with a component in a set
* `run_writesL_apply_of_ne` — the writes at points that miss a point leave its value
* `exists_diff_readChain` — the first difference of two read chains
* `length_readChain`, `exists_append_readChain`, `readChain_add`, `readChain_take` — the
  length of a read chain, its extension of the values before it, its split and its prefixes
* `exists_run_rwKeyM_false` — the reads with the write flag off run as the continuation
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Core CatCrypt.Prob
open CatCrypt.Quantum.ReactiveUC CatCrypt.Crypto.FiatShamirROM CatCrypt.Quantum.QROM
open _root_.Quantum
open CatCrypt.Quantum.OpenSystem (frameLeft)
open CatCrypt.Quantum.QROM.SignProg
open CatCrypt.Quantum.QROM.SignHidSplit CatCrypt.Quantum.QROM.SignTreeStartWrites

noncomputable section

namespace CatCrypt.Quantum.QROM.SignKoTouchCore

variable {m n w c a : ℕ} [NeZero n] {ζ γ : Type}

/-- The classical outcome of `readStrat`: the measured outcome and the values read. -/
def readOutcome (out : ζ → CPComp (m * n * w) γ) :
    ReadSt ζ γ n → CPComp (m * n * w) (γ × List (Fin n))
  | .run z _ => CPComp.qbind (out z) fun g => CPComp.qpure (g, [])
  | .read _ g acc => CPComp.qpure (g, acc)

omit [NeZero n] in
/-- The acceptance measurement of `readStrat` is the test of its classical outcome. -/
theorem readPost_eq_readOutcome (out : ζ → CPComp (m * n * w) γ)
    (test : γ → List (Fin n) → Bool) (s : ReadSt ζ γ n) :
    readPost out test s =
      CPComp.qbind (readOutcome out s) fun gl => CPComp.qpure (test gl.1 gl.2) := by
  cases s <;> simp [readPost, readOutcome, CPComp.qbind_assoc, CPComp.qpure_qbind]

/-- The points of `V` reads at the values `l`: read `i` is at `key` of the first `i` values. -/
def verPts (V : ℕ) (key : List (Fin n) → Fin m) (l : List (Fin n)) : List (Fin m) :=
  (List.range V).map fun i => key (l.take i)

open Classical in
/-- **A component of the values**: the values whose component `π` lies in `A` are `|A| / |B|`
of the values, for a component with a swap `sw` that replaces it. -/
theorem card_filter_proj_div {α B : Type} [Fintype B] (e : α ≃ Fin n) (π : α → B)
    (sw : B → α → α) (hπ : ∀ b x, π (sw b x) = b) (hsw : ∀ x, sw (π x) x = x)
    (hcomp : ∀ b b' x, sw b (sw b' x) = sw b x) (A : Finset B) :
    ((Finset.univ.filter fun u : Fin n => decide (π (e.symm u) ∈ A) = true).card : ℝ) / n =
      (A.card : ℝ) / Fintype.card B := by
  classical
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  set pm : Fin n → B := fun u => π (e.symm u) with hpm
  have hfib : ∀ b₀ b₁ : B, (Finset.univ.filter fun u => pm u = b₀).card =
      (Finset.univ.filter fun u => pm u = b₁).card := by
    intro b₀ b₁
    refine Finset.card_bij' (fun u _ => e (sw b₁ (e.symm u))) (fun u _ => e (sw b₀ (e.symm u)))
      ?_ ?_ ?_ ?_
    · intro u hu
      simp [hpm, hπ]
    · intro u hu
      simp [hpm, hπ]
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpm] at hu
      simp only [Equiv.symm_apply_apply, hcomp]
      rw [← hu, hsw, Equiv.apply_symm_apply]
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpm] at hu
      simp only [Equiv.symm_apply_apply, hcomp]
      rw [← hu, hsw, Equiv.apply_symm_apply]
  obtain ⟨t, ht⟩ : ∃ t : ℕ, ∀ b : B, (Finset.univ.filter fun u => pm u = b).card = t :=
    ⟨_, fun b => hfib b (pm ⟨0, hn0⟩)⟩
  have hn : n = Fintype.card B * t := by
    have h := Finset.card_eq_sum_card_fiberwise (f := pm) (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset B)) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_fin, ht, Finset.sum_const, smul_eq_mul] at h
    exact h
  have hdisj : ∀ b₀ ∈ A, ∀ b₁ ∈ A, b₀ ≠ b₁ →
      Disjoint (Finset.univ.filter fun u => pm u = b₀)
        (Finset.univ.filter fun u => pm u = b₁) := by
    intro b₀ _ b₁ _ hne
    simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and]
    grind
  have hA : (Finset.univ.filter fun u : Fin n => decide (pm u ∈ A) = true).card
      = A.card * t := by
    have hset : (Finset.univ.filter fun u : Fin n => decide (pm u ∈ A) = true) =
        A.biUnion fun b => Finset.univ.filter fun u => pm u = b := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_biUnion]
      grind
    rw [hset, Finset.card_biUnion hdisj]
    simp [ht, mul_comm]
  have htne : (t : ℝ) ≠ 0 := by
    intro h
    rw [Nat.cast_eq_zero.mp h] at hn
    omega
  rw [hA, hn]
  push_cast
  rw [mul_div_mul_right _ _ htne]

omit [NeZero n] in
/-- **The writes miss a point**: the writes at the points `xs` leave the value at a point that
is none of them. -/
theorem run_writesL_apply_of_ne {α : Type} (r : α) (q : Fin m) :
    ∀ (L : ℕ) (xs : Fin L → Fin m) (vs : Fin L → Fin n) (H : Fin m → Fin n),
      (∀ j, q ≠ xs j) → ((writesL L xs vs (.ret r)).run H).2 q = H q := by
  intro L
  induction L with
  | zero =>
    intro xs vs H _
    rfl
  | succ L ih =>
    intro xs vs H hq
    simp only [writesL, RWProg.run]
    rw [ih (Fin.tail xs) (Fin.tail vs) _ fun j => hq j.succ, Function.update_of_ne (hq 0)]

omit [NeZero n] in
/-- **The first difference of two read chains**: when the chains of `H` and of `H'` differ,
the chains agree over the first `i` reads and the two functions differ at the point of the read
`i`. -/
theorem exists_diff_readChain (H H' : Fin m → Fin n) (key : List (Fin n) → Fin m) :
    ∀ (V : ℕ) (acc : List (Fin n)), readChain H' key V acc ≠ readChain H key V acc →
      ∃ i < V, readChain H' key i acc = readChain H key i acc ∧
        H' (key (readChain H key i acc)) ≠ H (key (readChain H key i acc)) := by
  intro V
  induction V with
  | zero =>
    intro acc h
    simp [readChain] at h
  | succ V ih =>
    intro acc h
    by_cases h0 : readChain H' key V acc = readChain H key V acc
    · refine ⟨V, Nat.lt_succ_self V, h0, fun hv => ?_⟩
      rw [readChain_succ, readChain_succ, h0, hv] at h
      exact h rfl
    · obtain ⟨i, hi, h1, h2⟩ := ih acc h0
      exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩

omit [NeZero n] in
/-- **The length of a read chain**: `V` reads add `V` values to the values `acc`. -/
theorem length_readChain (H : Fin m → Fin n) (key : List (Fin n) → Fin m) :
    ∀ (V : ℕ) (acc : List (Fin n)), (readChain H key V acc).length = acc.length + V := by
  intro V
  induction V with
  | zero => simp [readChain]
  | succ V ih => simp [readChain_succ, ih, Nat.add_assoc]

omit [NeZero n] in
/-- **The values read are an extension of the values before them**: the chain after `acc`
extends `acc`. -/
theorem exists_append_readChain (H : Fin m → Fin n) (key : List (Fin n) → Fin m) :
    ∀ (V : ℕ) (acc : List (Fin n)), ∃ r, readChain H key V acc = acc ++ r := by
  intro V
  induction V with
  | zero => simp [readChain]
  | succ V ih =>
    intro acc
    obtain ⟨r, hr⟩ := ih acc
    exact ⟨r ++ [H (key (readChain H key V acc))], by
      rw [readChain_succ, hr, List.append_assoc]⟩

omit [NeZero n] in
/-- **The chain of `i + d` reads**: the first `i` reads, then `d` reads after them. -/
theorem readChain_add (H : Fin m → Fin n) (key : List (Fin n) → Fin m) (i : ℕ) :
    ∀ (d : ℕ) (acc : List (Fin n)),
      readChain H key (i + d) acc = readChain H key d (readChain H key i acc) := by
  intro d
  induction d with
  | zero => simp [readChain]
  | succ d ih => grind [readChain_succ]

omit [NeZero n] in
/-- **A prefix of a read chain**: the first `i` of `V` reads after the values `acc` are the
values of `i` reads after `acc`. -/
theorem readChain_take (H : Fin m → Fin n) (key : List (Fin n) → Fin m) (V i : ℕ) (hi : i ≤ V)
    (acc : List (Fin n)) :
    (readChain H key V acc).take (acc.length + i) = readChain H key i acc := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨r, hr⟩ := exists_append_readChain H key d (readChain H key i acc)
  rw [readChain_add H key i d acc, hr, List.take_left' (length_readChain H key i acc)]

omit [NeZero n] in
/-- **The reads with the write flag off run as the continuation**: with `wr = false` the
entries of `rwKeyM` are read and never written, so its run against `H` is the run of its
continuation against `H` at the vector that its reads reach. -/
theorem exists_run_rwKeyM_false {μ' : ℕ} {Ch' β : Type}
    (key : (Fin μ' → Ch') → Fin μ' → Fin m) (sel : (Fin μ' → Ch') → Fin μ' → Bool)
    (eY : Ch' ≃ Fin n) (b : ℕ) (pads : Fin μ' → Fin n)
    (kc : (Fin μ' → Ch') → RWProg m n β) (H : Fin m → Fin n) :
    ∀ (j : ℕ) (v : Fin μ' → Ch'),
      ∃ v' : Fin μ' → Ch', (rwKeyM false key sel eY b pads kc j v).run H = (kc v').run H := by
  intro j
  induction j with
  | zero => exact fun v => ⟨v, rfl⟩
  | succ j ih =>
    intro v
    rw [rwKeyM]
    split
    · split
      · simpa only [Bool.false_eq_true, ↓reduceIte, id_eq] using ih _
      · simpa only [RWProg.run] using ih _
    · exact ⟨v, rfl⟩


end CatCrypt.Quantum.QROM.SignKoTouchCore
