/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.QAdvFamRed
public import CatCryptCore.Quantum.QROM.MultiRound

/-!
# Uniform families of multi-round circuits

A multi-round circuit `QAdvMR m n w q k c a` runs `k + 1` segments of `q` oracle calls with a
classical round between consecutive segments. Its text is the list of the `(k + 1) * q + 1` words
between consecutive oracle calls; the word in which round `j` occurs is, in list order, the first
word of segment `j + 1`, a marker of round `j`, and the last word of segment `j` (`mrText`). This is
the layout of the words of the single-run circuit `toQAdv`, which replaces each round by its
deferred measurement.

The rounds are drawn from a reference round set `ℛ` (`RoundSet`): each round code names a
measurement, its answer unitaries, the classical answer function of the environment and a
weight. A family `A : Val α → QAdvMR m n w q k c a`, run against the answer functions `f x`, is
uniform (`QAdvMR.FamTimeOver`) when one closed D-term of time `t` and size `s` writes from the
index `x` the text of `A x`, over one alphabet `g` that codes both the gates of the reference
gate set `S₀` and the round markers. The text has time at most `T`: the weights of its gates,
`1 + ℛ.weight ρ` for the round of code `ρ`, and one unit per oracle call. The initial state and
the final projector do not depend on `x`. Every bound is relative to the oracle of D, the
reference gate set `S₀`, the reference round set `ℛ` with its weights, and the code `code`;
a round code names an arbitrary measurement and answer table at its declared weight.

The reduction `toQAdv` maps a uniform family to a uniform family of single-run circuits
(`QAdvMR.FamTimeOver.toQAdv`) with the same D-term, so at the same time `t` and size `s`. The
reference gate set becomes `flatSet F k S₀ ℛ` on the register `ancW c k w`: each gate of `S₀`
tensored with the identity on the `k` ancillas, and for each round position `j` and round code
`ρ` the deferred round `roundV` of `ρ` at ancilla `j`, of weight `1 + ℛ.weight ρ + F`. The time
grows by `k * F`. The weight `F` is chosen with the target reference set and holds for every
value, `0` included; no D-term derives it from the answer functions.

## Main definitions

* `RoundSet`: a reference set of classical rounds with answer functions and weights.
* `mrLayout`, `mrText`: the text of a multi-round circuit, its words between oracle calls.
* `flatSet`: the reference gate set of the flattened circuits.
* `QAdvMR.FamTimeOver`: a uniform family of multi-round circuits.

## Main results

* `eval_flatSet_mrLayout`: the text, read over `flatSet`, multiplies out to the unitaries of the
  flattened circuit.
* `QAdvMR.FamTimeOver.toQAdv`: `toQAdv` maps uniform families to uniform families, at the same
  D-term and the time `T + k * F`.
* `QAdvMRFamRuns.recFam_famTimeOver`, `QAdvMRFamRuns.recFam_toQAdv`: a family with one round whose
  circuits depend on the index is uniform, and so is its flattening.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CatCrypt.Quantum CatCrypt.Complexity.HandlerCost Matrix
open CatCrypt.Complexity.D CatCrypt.Core CatCrypt.Crypto

namespace CatCrypt.Quantum.QROM

/-! ## Reference round sets -/

/-- A reference set of classical rounds on the register `Fin d`: round codes, the round of each
code, the classical answer function of the environment at each code, and a weight. -/
structure RoundSet (d c a : ℕ) where
  /-- The round codes. -/
  R : Type
  /-- The round of a code. -/
  round : R → ClassicalRound d c a
  /-- The classical answer function at a code. -/
  ans : R → Fin c → Fin a
  /-- The weight of a round. -/
  weight : R → ℕ

/-- The round set with every round tensored with the identity on one more ancilla. -/
abbrev RoundSet.lift {d d' c a : ℕ} (e : Fin (d * c) ≃ Fin d') (ℛ : RoundSet d c a) :
    RoundSet d' c a where
  R := ℛ.R
  round ρ := liftR e (ℛ.round ρ)
  ans := ℛ.ans
  weight := ℛ.weight

/-- The gate set on the register with one more ancilla: each gate of `S` tensored with the
identity, and for each round code its deferred round `roundV`. The weights are those of `S`,
and zero at the rounds. -/
abbrev roundGates {d d' c a : ℕ} [NeZero c] (e : Fin (d * c) ≃ Fin d') (S : GateSet d)
    (ℛ : RoundSet d c a) : GateSet d' where
  G := S.G ⊕ ℛ.R
  den := Sum.elim (fun γ => liftU e (S.den γ)) fun ρ => roundV e (ℛ.round ρ) (ℛ.ans ρ)
  weight := Sum.elim S.weight fun _ => 0

/-- A word of gates of `S` read in `roundGates` multiplies out to the lift of the word. -/
theorem roundGates_eval_map_inl {d d' c a : ℕ} [NeZero c] (e : Fin (d * c) ≃ Fin d')
    (S : GateSet d) (ℛ : RoundSet d c a) (l : List S.G) :
    (roundGates e S ℛ).eval (l.map Sum.inl) = liftU e (S.eval l) := by
  induction l with
  | nil => exact Subtype.ext (by simp [GateSet.eval, kr_one])
  | cons γ l ih =>
    simp only [GateSet.eval, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih]
    exact Subtype.ext (by simp [kr_mul])

/-- The code of a gate or of a round at the next register: a gate stays a gate, the round at
position `0` becomes a gate, and the round at position `j + 1` the round at position `j`. -/
def shiftCode {G R : Type} {k : ℕ} : G ⊕ (Fin (k + 1) × R) → (G ⊕ R) ⊕ (Fin k × R)
  | .inl γ => .inl (.inl γ)
  | .inr p => Fin.cases (motive := fun _ => (G ⊕ R) ⊕ (Fin k × R)) (.inl (.inr p.2))
      (fun j => .inr (j, p.2)) p.1

variable {m n w q k c a : ℕ}

/-- The unitary of a gate or a round of the flattened register `ancW c k w`: a gate of `S`
tensored with the identity on the `k` ancillas, and the round of code `ρ` at position `j` as
the deferred round at ancilla `j`, tensored with the identity on the later ancillas. -/
def flatDen [NeZero c] : (k : ℕ) → {w : ℕ} → (S : GateSet (m * n * w)) →
    (ℛ : RoundSet (m * n * w) c a) → S.G ⊕ (Fin k × ℛ.R) →
    Matrix.unitaryGroup (Fin (m * n * ancW c k w)) ℂ
  | 0, _, S, _, .inl γ => S.den γ
  | 0, _, _, _, .inr p => p.1.elim0
  | k + 1, w, S, ℛ, x => flatDen k (roundGates (ancE m n w c) S ℛ) (ℛ.lift (ancE m n w c))
      (shiftCode x)

/-- **The reference gate set of the flattened circuits.** The gates of `S` at their weights and,
for each round position `j < k` and round code `ρ`, the deferred round of `ρ` at ancilla `j` at
the weight `1 + ℛ.weight ρ + F`. -/
abbrev flatSet [NeZero c] (F k : ℕ) (S : GateSet (m * n * w)) (ℛ : RoundSet (m * n * w) c a) :
    GateSet (m * n * ancW c k w) where
  G := S.G ⊕ (Fin k × ℛ.R)
  den := flatDen k S ℛ
  weight := Sum.elim S.weight fun p => 1 + ℛ.weight p.2 + F

/-! ## The text of a multi-round circuit -/

/-- The words of two chains merged as `mergeChain` merges their unitaries: the last word `B 0` of
the second chain, the word `v` and the first word `A 0` of the first chain become one word. -/
def mrMerge {G : Type} (v : List G) (B : Fin (q + 1) → List G) :
    (q₀ : ℕ) → (Fin (q₀ + 1) → List G) → Fin (q + q₀ + 1) → List G
  | 0, A => Fin.cons (B 0 ++ v ++ A 0) (Fin.tail B)
  | q₀ + 1, A => Fin.cons (A 0) (mrMerge v B q₀ (Fin.tail A))

/-- A merged chain of words multiplies out to the merged chain of unitaries. -/
theorem eval_mrMerge {d : ℕ} (S : GateSet d) (v : List S.G) (B : Fin (q + 1) → List S.G) :
    ∀ (q₀ : ℕ) (A : Fin (q₀ + 1) → List S.G) (i : Fin (q + q₀ + 1)),
      S.eval (mrMerge v B q₀ A i) =
        mergeChain (S.eval v) (fun j => S.eval (B j)) q₀ (fun j => S.eval (A j)) i
  | 0, A, i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [mrMerge, mergeChain, GateSet.eval_append, mul_assoc]
    · simp [mrMerge, mergeChain, Fin.tail]
  | q₀ + 1, A, i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [mrMerge, mergeChain]
    · simp only [mrMerge, mergeChain, Fin.cons_succ]
      exact eval_mrMerge S v B q₀ (Fin.tail A) i

/-- A merged chain of words costs the two chains and `v`. -/
theorem sum_cost_mrMerge {d : ℕ} (S : GateSet d) (v : List S.G) (B : Fin (q + 1) → List S.G) :
    ∀ (q₀ : ℕ) (A : Fin (q₀ + 1) → List S.G),
      ∑ i, S.cost (mrMerge v B q₀ A i) = S.cost v + ∑ j, S.cost (B j) + ∑ j, S.cost (A j)
  | 0, A => by
    have h1 : ∑ i, S.cost (mrMerge v B 0 A i) =
        S.cost (B 0 ++ v ++ A 0) + ∑ i : Fin q, S.cost (B i.succ) := by
      rw [Fin.sum_univ_succ]
      rfl
    rw [h1, Fin.sum_univ_succ (fun j => S.cost (B j)), Fin.sum_univ_one, GateSet.cost_append,
      GateSet.cost_append]
    omega
  | q₀ + 1, A => by
    have h1 : ∑ i, S.cost (mrMerge v B (q₀ + 1) A i) =
        S.cost (A 0) + ∑ i, S.cost (mrMerge v B q₀ (Fin.tail A) i) := by
      rw [Fin.sum_univ_succ]
      rfl
    rw [h1, sum_cost_mrMerge S v B q₀ (Fin.tail A), Fin.sum_univ_succ (fun j => S.cost (A j))]
    simp only [Fin.tail]
    omega

/-- Mapping a merged chain of words maps each word. -/
theorem mrMerge_map {G G' : Type} (φ : G → G') (v : List G) (B : Fin (q + 1) → List G) :
    ∀ (q₀ : ℕ) (A : Fin (q₀ + 1) → List G) (i : Fin (q + q₀ + 1)),
      (mrMerge v B q₀ A i).map φ =
        mrMerge (v.map φ) (fun j => (B j).map φ) q₀ (fun j => (A j).map φ) i
  | 0, A, i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [mrMerge]
    · simp [mrMerge, Fin.tail]
  | q₀ + 1, A, i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [mrMerge]
    · simp only [mrMerge, Fin.cons_succ]
      exact mrMerge_map φ v B q₀ (Fin.tail A) i

/-- The words of a head-tail circuit between consecutive oracle calls: the head, then for each
round the merge of the last word so far, the marker `M j` and the first word of the next
segment. -/
def mrLayout {γ : Type} : (k : ℕ) → {q₀ : ℕ} → (Fin (q₀ + 1) → List γ) →
    (Fin k → Fin (q + 1) → List γ) → (Fin k → γ) → Fin (flatQ q k q₀ + 1) → List γ
  | 0, _, H, _, _ => H
  | k + 1, q₀, H, Tl, M => mrLayout k (mrMerge [M 0] (Tl 0) q₀ H) (Fin.tail Tl) (Fin.tail M)

/-- **The text of a multi-round circuit** with the words `sw i j` of its segments and the round
codes `rc j`: the words between consecutive oracle calls, with the marker `(j, rc j)` of round
`j`. -/
def mrText {G R : Type} (sw : Fin (k + 1) → Fin (q + 1) → List G) (rc : Fin k → R) :
    Fin (flatQ q k q + 1) → List (G ⊕ (Fin k × R)) :=
  mrLayout k (fun j => (sw 0 j).map Sum.inl) (fun i j => (sw i.succ j).map Sum.inl)
    fun i => Sum.inr (i, rc i)

/-- Mapping the text maps each word and each marker. -/
theorem mrLayout_map {G G' : Type} (φ : G → G') :
    ∀ (k : ℕ) {q₀ : ℕ} (H : Fin (q₀ + 1) → List G) (Tl : Fin k → Fin (q + 1) → List G)
      (M : Fin k → G) (i : Fin (flatQ q k q₀ + 1)),
      (mrLayout k H Tl M i).map φ =
        mrLayout k (fun j => (H j).map φ) (fun i j => (Tl i j).map φ) (φ ∘ M) i
  | 0, _, _, _, _, _ => rfl
  | k + 1, q₀, H, Tl, M, i => by
    refine (mrLayout_map φ k (mrMerge [M 0] (Tl 0) q₀ H) (Fin.tail Tl) (Fin.tail M) i).trans ?_
    congr 1
    funext j
    exact mrMerge_map φ [M 0] (Tl 0) q₀ H j

/-- The cost of the text: the words, and the markers. -/
theorem sum_cost_mrLayout {d : ℕ} (S : GateSet d) :
    ∀ (k : ℕ) {q₀ : ℕ} (H : Fin (q₀ + 1) → List S.G) (Tl : Fin k → Fin (q + 1) → List S.G)
      (M : Fin k → S.G),
      ∑ i, S.cost (mrLayout k H Tl M i) =
        ∑ j, S.cost (H j) + ∑ i, ∑ j, S.cost (Tl i j) + ∑ i, S.cost [M i]
  | 0, _, H, _, _ => by
    change ∑ i, S.cost (H i) = _
    simp
  | k + 1, q₀, H, Tl, M => by
    refine (sum_cost_mrLayout S k (mrMerge [M 0] (Tl 0) q₀ H) (Fin.tail Tl) (Fin.tail M)).trans ?_
    rw [sum_cost_mrMerge, Fin.sum_univ_succ (fun i => ∑ j, S.cost (Tl i j)),
      Fin.sum_univ_succ (fun i => S.cost [M i])]
    simp only [Fin.tail]
    omega

/-! ## The flattened text multiplies out to the flattened circuit -/

/-- **The text multiplies out to the flattened circuit.** If the words of a head-tail circuit
multiply out to its unitaries and its rounds are the rounds of the codes `rc j` with the answer
function `f`, the text read over `flatSet` multiplies out to the unitaries of `flatten f k X`. -/
theorem eval_flatSet_mrLayout [NeZero c] (F : ℕ) (f : Fin c → Fin a) :
    ∀ (k : ℕ) {w q₀ : ℕ} (S : GateSet (m * n * w)) (ℛ : RoundSet (m * n * w) c a)
      (X : MRH m n w q q₀ k c a) (hw : Fin (q₀ + 1) → List S.G)
      (tw : Fin k → Fin (q + 1) → List S.G) (rc : Fin k → ℛ.R),
      (∀ j, S.eval (hw j) = X.head j) → (∀ i j, S.eval (tw i j) = X.tail i j) →
      (∀ i, X.rounds i = ℛ.round (rc i) ∧ ℛ.ans (rc i) = f) →
      ∀ i, (flatSet F k S ℛ).eval (mrLayout k (fun j => (hw j).map Sum.inl)
        (fun i j => (tw i j).map Sum.inl) (fun i => Sum.inr (i, rc i)) i) = (flatten f k X).U i
  | 0, _, _, S, ℛ, X, hw, tw, rc, hh, _, _, i => by
    simp only [mrLayout, GateSet.eval, List.map_map] at hh ⊢
    exact hh i
  | k + 1, w, q₀, S, ℛ, X, hw, tw, rc, hh, ht, hr, i => by
    have e1 : ∀ L : List (S.G ⊕ (Fin (k + 1) × ℛ.R)), (flatSet F (k + 1) S ℛ).eval L =
        (flatSet F k (roundGates (ancE m n w c) S ℛ) (ℛ.lift (ancE m n w c))).eval
          (L.map shiftCode) := fun L => by
      simp only [GateSet.eval, List.map_map]
      rfl
    have hv : (roundGates (ancE m n w c) S ℛ).eval [Sum.inr (rc 0)] =
        roundV (ancE m n w c) (X.rounds 0) f := by
      rw [(hr 0).1, ← (hr 0).2]
      simp [GateSet.eval]
    have hB : (fun j => (roundGates (ancE m n w c) S ℛ).eval ((tw 0 j).map Sum.inl)) =
        liftU (ancE m n w c) ∘ X.tail 0 := funext fun j => by
      rw [roundGates_eval_map_inl, ht]
      rfl
    have hA : (fun j => (roundGates (ancE m n w c) S ℛ).eval ((hw j).map Sum.inl)) =
        liftU (ancE m n w c) ∘ X.head := funext fun j => by
      rw [roundGates_eval_map_inl, hh]
      rfl
    have key := eval_flatSet_mrLayout F f k (roundGates (ancE m n w c) S ℛ)
      (ℛ.lift (ancE m n w c)) (peel f X)
      (mrMerge [Sum.inr (rc 0)] (fun j => (tw 0 j).map Sum.inl) q₀ fun j => (hw j).map Sum.inl)
      (fun i j => (tw i.succ j).map Sum.inl) (fun i => rc i.succ)
      (fun j => by rw [eval_mrMerge, hv, hB, hA]; rfl)
      (fun i j => by rw [roundGates_eval_map_inl, ht]; rfl)
      (fun i => ⟨by
        change liftR (ancE m n w c) (X.rounds i.succ) = liftR (ancE m n w c) (ℛ.round (rc i.succ))
        rw [(hr i.succ).1], (hr i.succ).2⟩) i
    refine (e1 _).trans (Eq.trans ?_ key)
    congr 1
    refine (mrLayout_map shiftCode k
      (mrMerge [Sum.inr (0, rc 0)] (fun j => (tw 0 j).map Sum.inl) q₀ fun j => (hw j).map Sum.inl)
      (Fin.tail fun i j => (tw i j).map Sum.inl) (Fin.tail fun i => Sum.inr (i, rc i)) i).trans ?_
    congr 1
    · funext j
      rw [mrMerge_map, mrMerge_map]
      simp [shiftCode, List.map_map, Function.comp_def]
    · funext i j
      simp [shiftCode, List.map_map, Function.comp_def, Fin.tail]

/-! ## Uniform families of multi-round circuits -/

/-- **A uniform family of multi-round circuits over the reference gate set `S₀` and the reference
round set `ℛ`**, run against the answer functions `f x`. With the gates of `S₀` and the round
markers coded by the finite ground type `g`, one closed D-term of time `t` and size `s` writes
from the index `x` the text of `A x` (`mrText`): words of segments that multiply out to the
segments of `A x`, and markers of rounds whose codes name the rounds of `A x` and the answer
function `f x`. The text has time at most `T`: the weights of its gates, `1 + ℛ.weight ρ` per
round and one unit per oracle call. The initial state and the final projector do not depend on
`x`. -/
def QAdvMR.FamTimeOver (Orc : CTree.Oracle) (S₀ : GateSet (m * n * w))
    (ℛ : RoundSet (m * n * w) c a) {g : FTy} (code : g.den → S₀.G ⊕ (Fin k × ℛ.R)) {α : Ty}
    (t s T : ℕ) (A : Val α → QAdvMR m n w q k c a) (f : Val α → Fin c → Fin a) : Prop :=
  ∃ (W : Val α → Val (.list (.list (.base g)))) (ρ : DensityMatrix (m * n * w))
    (P : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ),
    SizedTimeAdm Orc t s (fun x => SPComp.pure (W x)) ∧
      ∀ x, ∃ (sw : Fin (k + 1) → Fin (q + 1) → List S₀.G) (rc : Fin k → ℛ.R),
        (∀ i : Fin (flatQ q k q + 1),
          (List.getD (W x : List (List g.den)) i []).map code = mrText sw rc i) ∧
        (∀ i j, S₀.eval (sw i j) = (A x).seg i j) ∧
        (∀ i, (A x).rounds i = ℛ.round (rc i) ∧ ℛ.ans (rc i) = f x) ∧
        (A x).init = ρ ∧ (A x).final = P ∧
        ∑ i, ∑ j, S₀.cost (sw i j) + ∑ i, (1 + ℛ.weight (rc i)) + flatQ q k q ≤ T

/-- The initial state of the flattened circuit depends only on the initial state. -/
theorem exists_flatten_init [NeZero c] : ∀ (k : ℕ) {w : ℕ} (ρ : DensityMatrix (m * n * w)),
    ∃ ρ' : DensityMatrix (m * n * ancW c k w), ∀ {q₀ : ℕ} (f : Fin c → Fin a)
      (X : MRH m n w q q₀ k c a), X.init = ρ → (flatten f k X).init = ρ'
  | 0, _, ρ => ⟨ρ, fun _ _ h => h⟩
  | k + 1, w, ρ => by
    obtain ⟨ρ', h⟩ : ∃ ρ' : DensityMatrix (m * n * ancW c k (w * c)), ∀ {q₀ : ℕ}
        (f : Fin c → Fin a) (X : MRH m n (w * c) q q₀ k c a), X.init = liftInit ρ →
          (flatten f k X).init = ρ' := exists_flatten_init k (liftInit ρ)
    exact ⟨ρ', fun f X hX => h f (peel f X) (by simp [peel, hX])⟩

/-- **`toQAdv` maps uniform families to uniform families.** The flattened circuits of a uniform
family of multi-round circuits are uniform over `flatSet F k S₀ ℛ` with the same code and the
same D-term, so at the same time `t` and size `s`; their time is `T + k * F`, for every round
weight `F` of the target reference set. -/
theorem QAdvMR.FamTimeOver.toQAdv [NeZero c] {Orc : CTree.Oracle} {S₀ : GateSet (m * n * w)}
    {ℛ : RoundSet (m * n * w) c a} {g : FTy} {code : g.den → S₀.G ⊕ (Fin k × ℛ.R)} {α : Ty}
    {t s T : ℕ} {A : Val α → QAdvMR m n w q k c a} {f : Val α → Fin c → Fin a} (F : ℕ)
    (hA : QAdvMR.FamTimeOver Orc S₀ ℛ code t s T A f) :
    QAdv.FamTimeOver Orc (flatSet F k S₀ ℛ) code t s (T + k * F)
      fun x => toQAdv (A x) (f x) := by
  obtain ⟨W, ρ, P, hW, hx⟩ := hA
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : DensityMatrix (m * n * ancW c k w), ∀ {q₀ : ℕ}
      (f : Fin c → Fin a) (X : MRH m n w q q₀ k c a), X.init = ρ → (flatten f k X).init = ρ' :=
    exists_flatten_init k ρ
  refine ⟨W, ρ', liftK c k P, hW, fun x => ?_⟩
  obtain ⟨sw, rc, htext, hseg, hrd, hinit, hfin, hT⟩ := hx x
  refine ⟨⟨fun i => ?_, ?_, ?_⟩, ?_⟩
  · change (flatSet F k S₀ ℛ).eval ((List.getD (W x : List (List g.den)) i []).map code) = _
    rw [htext i]
    exact eval_flatSet_mrLayout F (f x) k S₀ ℛ (A x).toMRH (sw 0) (fun i => sw i.succ) rc
      (fun j => hseg 0 j) (fun i j => hseg i.succ j) hrd i
  · exact (hρ' (f x) (A x).toMRH hinit).symm
  · change liftK c k P = (flatten (f x) k (A x).toMRH).final
    rw [flatten_final, ← hfin]
    rfl
  · have hc1 : ∀ l : List S₀.G, (flatSet F k S₀ ℛ).cost (l.map Sum.inl) = S₀.cost l :=
      fun l => by simp [GateSet.cost, Function.comp_def]
    have hc2 : ∀ i, (flatSet F k S₀ ℛ).cost [Sum.inr (i, rc i)] = 1 + ℛ.weight (rc i) + F :=
      fun i => by simp [GateSet.cost]
    have hsum : ∑ i, (flatSet F k S₀ ℛ).cost
        ((QAdv.Timed.ofWords code (W x) ρ' (liftK c k P) :
          QAdv.Timed (flatSet F k S₀ ℛ) (flatQ q k q)).gates i) =
        ∑ i, (flatSet F k S₀ ℛ).cost (mrText sw rc i) :=
      Finset.sum_congr rfl fun i _ => congrArg _ (htext i)
    simp only [QAdv.Timed.time, QAdv.Timed.gateTime]
    rw [hsum]
    unfold mrText
    rw [sum_cost_mrLayout]
    simp only [hc1, hc2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    rw [Fin.sum_univ_succ (fun i => ∑ j, S₀.cost (sw i j))] at hT
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hT
    grind

end CatCrypt.Quantum.QROM

/-! ## A uniform family with one round

The family `recFam` has one round between two segments without oracle calls; at the index `true`
the gate `-1` precedes the round. One D-term writes its text over the alphabet `Bool`, with
`true` the code of the gate and `false` the marker of the round. -/

namespace CatCrypt.Quantum.QROM.QAdvMRFamRuns

open QAdvFamRuns

/-- The round on the one-dimensional register with one outcome and the answer `1`. -/
def round₁ : ClassicalRound (1 * 1 * 1) 1 1 where
  P _ := 1
  P_conjTranspose _ := by simp
  P_mul_self _ := by simp
  P_orth y y' h := absurd (Subsingleton.elim y y') h
  P_sum := by simp
  ans _ := 1

/-- The reference round set with the one round at weight zero. -/
def rounds₁ : RoundSet (1 * 1 * 1) 1 1 := ⟨Unit, fun _ => round₁, fun _ _ => 0, fun _ => 0⟩

/-- The code of the gate `-1` (`true`) and of the marker of the round (`false`). -/
def code₁ : Bool → negSet.G ⊕ (Fin 1 × rounds₁.R) := fun b =>
  if b then .inl () else .inr (0, ())

/-- The family with one round: the gate `-1` before the round at `true`, no gate at `false`. -/
def recFam : Bool → QAdvMR 1 1 1 0 1 1 1 := fun x =>
  { seg := fun i _ => if x = true ∧ i = 0 then -1 else 1
    rounds := fun _ => round₁
    init := ρ₁
    final := 0
    final_conjTranspose := by simp
    final_mul_self := by simp }

/-- The family depends on its index. -/
theorem recFam_seg_ne : (recFam true).seg ≠ (recFam false).seg := fun h =>
  neg_ne_one (by simpa [recFam] using congrFun (congrFun h 0) 0)

/-- **The family with one round is uniform** over the reference set with the gate `-1` and the
round set of `round₁`, at time `2`: one unit for the gate and one for the round. -/
theorem recFam_famTimeOver (Orc : CTree.Oracle) :
    ∃ t s : ℕ, QAdvMR.FamTimeOver Orc negSet rounds₁ (g := .bool) code₁ (α := .base .bool) t s 2
      recFam fun _ _ => 0 := by
  have hW := sizedTimeAdm_ofBody (O := Orc) (a := .base .bool)
    (b := .list (.list (.base .bool))) trivial trivial
    (.ite (.var .here) (.cons (.cons (.lit .bool false) (.cons (.lit .bool true) .nil)) .nil)
      (.cons (.cons (.lit .bool false) .nil) .nil)) 8
    (fun v => by cases v <;> decide)
    (fun x : Bool => SPComp.pure (if x = true then [[false, true]] else [[false]]))
    (fun x => by cases x <;> rfl)
  refine ⟨_, _, _, ρ₁, 0, hW, fun (x : Bool) => ⟨fun i _ => if x = true ∧ i = 0 then [()] else [],
    fun _ => (), ?_, ?_, fun _ => ⟨rfl, rfl⟩, rfl, rfl, ?_⟩⟩
  · rintro ⟨_ | i, hi⟩
    · cases x <;> rfl
    · simp [flatQ] at hi
  · intro i j
    by_cases h : x = true ∧ i = 0 <;> simp [h, recFam, GateSet.eval, negSet]
  · cases x <;> simp [GateSet.cost, negSet, rounds₁, flatQ]

/-- **The flattening of the family with one round is uniform** over `flatSet 0 1 negSet rounds₁`,
at the same D-term and time `2`. -/
theorem recFam_toQAdv (Orc : CTree.Oracle) :
    ∃ t s : ℕ, QAdv.FamTimeOver Orc (flatSet 0 1 negSet rounds₁) (g := .bool) code₁
      (a := .base .bool) t s 2 fun x => toQAdv (recFam x) fun _ => 0 := by
  obtain ⟨t, s, h⟩ := recFam_famTimeOver Orc
  exact ⟨t, s, h.toQAdv 0⟩

end CatCrypt.Quantum.QROM.QAdvMRFamRuns
