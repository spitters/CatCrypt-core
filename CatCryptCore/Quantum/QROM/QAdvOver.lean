/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.QAdvTreeKind
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Data.Set.Finite.List

/-!
# Time of a circuit adversary over a reference gate set

A time bound of a circuit adversary `QAdv m n w q` is stated over a reference gate set `S₀`
that the statement fixes: `QAdv.TimeOver S₀ A T` holds when a costed circuit over `S₀`
(`QAdv.Timed S₀ q` of `CatCryptCore.Complexity.HandlerCost`) erases to `A` and has time at most
`T`. It is a predicate of the circuit `A`. A costed circuit `QAdvT` with its own gate set gives
such a bound when its gate set compiles into `S₀` without increase of weight (`GateSet.Into`,
`QAdvT.Over`).

Over a positive reference set (every gate weighs at least one unit) the time is at least the
number of oracle calls plus the number of unitaries other than the identity
(`QAdv.TimeOver.card_le`), and a gate set of weight zero compiles into no positive set
(`QAdvT.not_over_of_weight_zero`). Positivity alone is not sufficient: over the set of all
unitaries at weight one every circuit has time `2 * q + 1` (`QAdv.timeOver_allUnitaries`), and
a positive finite gate set chosen per circuit gives every circuit the time `2 * q + 1`
(`QAdvT.exists_positive_finite`). Over a finite positive set no single time bounds every
circuit (`QAdv.exists_not_timeOver`).

Absorbing the oracle into a circuit over `S₀` charges `q * h` when `S₀` has a word of cost at
most `1 + h` for the oracle unitary (`QAdv.TimeOver.absorb`). The weight-one oracle gate of
`QAdvT.absorb` is the case `h = 0` (`QAdvT.over_absorb`).

## Main definitions

* `GateSet.Positive`, `GateSet.Into`, `GateSet.allUnitaries`
* `QAdv.Timed.compile` — a costed circuit with its words compiled into another gate set
* `QAdv.TimeOver`, `QAdv.StepTimeOver` — the time of a circuit over a reference gate set
* `QAdvT.Over` — the gate set of a costed circuit compiles into a reference gate set

## Main results

* `QAdvT.StepTimeBound.stepTimeOver` — a step time bound of a costed circuit whose gate set
  compiles into `S₀` is a step time over `S₀`
* `QAdv.TimeOver.card_le` — over a positive set, `q + #{j | A.U j ≠ 1} ≤ T`
* `QAdvT.not_over_of_weight_zero` — a gate of weight zero and unitary other than the identity
  compiles into no positive set
* `QAdv.timeOver_allUnitaries`, `QAdvT.exists_positive_finite` — the two counter-runs: a
  positive set of all unitaries, and a positive finite set chosen by the adversary
* `QAdv.exists_not_timeOver` — over a finite positive set, for every time `T` some circuit
  has no time `T`
* `QAdv.TimeOver.absorb`, `QAdv.StepTimeOver.absorb` — oracle absorption over `S₀` adds `q * h`
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Complexity.HandlerCost

open CatCrypt.Quantum CatCrypt.Quantum.QROM

namespace GateSet

variable {d : ℕ}

/-- Every gate weighs at least one unit. -/
def Positive (S : GateSet d) : Prop := ∀ g, 1 ≤ S.weight g

/-- Unfolding lemma of `eval` at a nonempty word. -/
theorem eval_cons (S : GateSet d) (g : S.G) (l : List S.G) :
    S.eval (g :: l) = S.den g * S.eval l := by
  simp [eval]

/-- Unfolding lemma of `cost` at a nonempty word. -/
theorem cost_cons (S : GateSet d) (g : S.G) (l : List S.G) :
    S.cost (g :: l) = S.weight g + S.cost l := by
  simp [cost]

/-- In a positive gate set a word costs at least its length. -/
theorem Positive.length_le_cost {S : GateSet d} (hS : S.Positive) (l : List S.G) :
    l.length ≤ S.cost l := by
  induction l with
  | nil => simp [cost]
  | cons g l ih =>
    have := hS g
    rw [cost_cons, List.length_cons]
    omega

/-- A compilation of the gate set `S` into `S₀`: each gate of `S` is a word of `S₀` with
the same unitary and at most its weight. -/
structure Into (S S₀ : GateSet d) where
  /-- The word of a gate. -/
  word : S.G → List S₀.G
  /-- The word multiplies out to the unitary of the gate. -/
  eval_word : ∀ g, S₀.eval (word g) = S.den g
  /-- The word costs at most the weight of the gate. -/
  cost_word : ∀ g, S₀.cost (word g) ≤ S.weight g

namespace Into

variable {S S₀ : GateSet d}

/-- The compiled word: the concatenation of the words of its gates. -/
def compile (f : S.Into S₀) (l : List S.G) : List S₀.G := l.flatMap f.word

/-- A compiled word multiplies out to the unitary of the word. -/
theorem eval_compile (f : S.Into S₀) (l : List S.G) : S₀.eval (f.compile l) = S.eval l := by
  induction l with
  | nil => simp [compile, eval]
  | cons g l ih =>
    rw [compile, List.flatMap_cons, eval_append, eval_cons, f.eval_word]
    exact congrArg _ ih

/-- A compiled word costs at most the word. -/
theorem cost_compile_le (f : S.Into S₀) (l : List S.G) : S₀.cost (f.compile l) ≤ S.cost l := by
  induction l with
  | nil => simp [compile, cost]
  | cons g l ih =>
    rw [compile, List.flatMap_cons, cost_append, cost_cons]
    exact Nat.add_le_add (f.cost_word g) ih

/-- Every gate set compiles into itself, each gate as the word of length one. -/
def refl (S : GateSet d) : S.Into S where
  word g := [g]
  eval_word g := by simp [eval]
  cost_word g := by simp [cost]

end Into

/-- The gate set of all unitaries of the register, each at weight one. It is positive and
infinite. -/
def allUnitaries (d : ℕ) : GateSet d where
  G := Matrix.unitaryGroup (Fin d) ℂ
  den := id
  weight _ := 1

/-- The gate set of all unitaries is positive. -/
theorem allUnitaries_positive (d : ℕ) : (allUnitaries d).Positive := fun _ => le_rfl

end GateSet

section Compile

variable {m n w q : ℕ}

/-- The costed circuit with each word compiled along `f`. -/
def QAdv.Timed.compile {S S₀ : GateSet (m * n * w)} (f : S.Into S₀) (A' : QAdv.Timed S q) :
    QAdv.Timed S₀ q where
  gates j := f.compile (A'.gates j)
  init := A'.init
  final := A'.final

/-- Compilation keeps the erasure. -/
theorem QAdv.Timed.erases_compile {S S₀ : GateSet (m * n * w)} (f : S.Into S₀)
    {A' : QAdv.Timed S q} {A : QAdv m n w q} (hA : A'.Erases A) : (A'.compile f).Erases A :=
  ⟨fun j => (f.eval_compile _).trans (hA.1 j), hA.2.1, hA.2.2⟩

/-- Compilation does not increase the time. -/
theorem QAdv.Timed.time_compile_le {S S₀ : GateSet (m * n * w)} (f : S.Into S₀)
    (A' : QAdv.Timed S q) (h : ℕ) : (A'.compile f).time h ≤ A'.time h := by
  unfold QAdv.Timed.time QAdv.Timed.gateTime QAdv.Timed.compile
  exact Nat.add_le_add_right (Finset.sum_le_sum fun j _ => f.cost_compile_le _) _

end Compile

end CatCrypt.Complexity.HandlerCost

namespace CatCrypt.Quantum.QROM

open CatCrypt.Complexity.HandlerCost

variable {m n w q : ℕ}

/-- **The time of a circuit over the reference gate set `S₀`.** A costed circuit with words of
`S₀` erases to `A` and has time at most `T`: the weights of its gates plus one unit per oracle
call. -/
def QAdv.TimeOver (S₀ : GateSet (m * n * w)) (A : QAdv m n w q) (T : ℕ) : Prop :=
  ∃ A' : QAdv.Timed S₀ q, A'.Erases A ∧ A'.time 0 ≤ T

/-- A time over `S₀` holds at every larger time. -/
theorem QAdv.TimeOver.mono {S₀ : GateSet (m * n * w)} {A : QAdv m n w q} {T T' : ℕ}
    (h : QAdv.TimeOver S₀ A T) (hT : T ≤ T') : QAdv.TimeOver S₀ A T' :=
  h.imp fun _ h' => ⟨h'.1, h'.2.trans hT⟩

/-- The step-prefixed time over `S₀`: a step of cost `c` followed by a run of `A` takes time at
most `T` over `S₀`. -/
def QAdv.StepTimeOver (S₀ : GateSet (m * n * w)) (c : ℕ) (A : QAdv m n w q) (T : ℕ) : Prop :=
  ∃ t, c + t ≤ T ∧ QAdv.TimeOver S₀ A t

/-- A step time over `S₀` holds at every larger time. -/
theorem QAdv.StepTimeOver.mono {S₀ : GateSet (m * n * w)} {c : ℕ} {A : QAdv m n w q}
    {T T' : ℕ} (h : QAdv.StepTimeOver S₀ c A T) (hT : T ≤ T') : QAdv.StepTimeOver S₀ c A T' :=
  h.imp fun _ h' => ⟨h'.1.trans hT, h'.2⟩

/-- The gate set of the costed circuit `A` compiles into `S₀`. -/
def QAdvT.Over (S₀ : GateSet (m * n * w)) (A : QAdvT m n w q) : Prop := Nonempty (A.S.Into S₀)

/-- A costed circuit whose gate set compiles into `S₀` has its time over `S₀`. -/
theorem QAdvT.timeOver_of_over {S₀ : GateSet (m * n * w)} {A : QAdvT m n w q}
    (h : A.Over S₀) : QAdv.TimeOver S₀ A.erase A.time := by
  obtain ⟨f⟩ := h
  exact ⟨A.circ.compile f, QAdv.Timed.erases_compile f ⟨fun _ => rfl, rfl, rfl⟩,
    QAdv.Timed.time_compile_le f A.circ 0⟩

/-- **Step time bounds are step times over a reference set.** The step time bound of a costed
circuit whose gate set compiles into `S₀` is a step time over `S₀` of its erasure. -/
theorem QAdvT.StepTimeBound.stepTimeOver {S₀ : GateSet (m * n * w)} {x : ℕ × QAdvT m n w q}
    {T : ℕ} (h : QAdvT.StepTimeBound x T) (hx : x.2.Over S₀) :
    QAdv.StepTimeOver S₀ x.1 x.2.erase T :=
  ⟨x.2.time, h, QAdvT.timeOver_of_over hx⟩

/-! ## What a positive reference set refuses -/

/-- **Work is counted.** Over a positive gate set the time of `A` is at least the number of
its oracle calls plus the number of its unitaries other than the identity. -/
theorem QAdv.TimeOver.card_le {S₀ : GateSet (m * n * w)} (hS : S₀.Positive) {A : QAdv m n w q}
    {T : ℕ} (h : QAdv.TimeOver S₀ A T) :
    q + (Finset.univ.filter fun j => A.U j ≠ 1).card ≤ T := by
  obtain ⟨A', hA, hT⟩ := h
  have hj : ∀ j, (if A.U j ≠ 1 then 1 else 0) ≤ S₀.cost (A'.gates j) := fun j => by
    split
    · rename_i hne
      have hlen := hS.length_le_cost (A'.gates j)
      rcases hl : A'.gates j with _ | ⟨g, l⟩
      · exact absurd (by rw [← hA.1 j, hl]; simp [GateSet.eval]) hne
      · rw [hl] at hlen
        grind
    · exact Nat.zero_le _
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    mul_one] at hsum
  simp only [QAdv.Timed.time, QAdv.Timed.gateTime] at hT
  omega

/-- A gate of weight zero whose unitary is not the identity compiles into no positive gate
set: a costed circuit with such a gate is over no positive reference set. -/
theorem QAdvT.not_over_of_weight_zero {S₀ : GateSet (m * n * w)} (hS : S₀.Positive)
    (A : QAdvT m n w q) (g : A.S.G) (hw : A.S.weight g = 0) (hg : A.S.den g ≠ 1) :
    ¬ A.Over S₀ := by
  rintro ⟨f⟩
  have hc := f.cost_word g
  have hl := hS.length_le_cost (f.word g)
  have he := f.eval_word g
  rcases hfg : f.word g with _ | ⟨g', l⟩
  · rw [hfg] at he
    exact hg (by rw [← he]; simp [GateSet.eval])
  · rw [hfg] at hl
    grind

/-- **A fixed positive gate set alone bounds no work.** Over the gate set of all unitaries at
weight one every circuit has time `2 * q + 1`. -/
theorem QAdv.timeOver_allUnitaries (A : QAdv m n w q) :
    QAdv.TimeOver (GateSet.allUnitaries (m * n * w)) A (2 * q + 1) := by
  refine ⟨⟨fun j => [A.U j], A.init, A.final⟩, ⟨fun j => ?_, rfl, rfl⟩, ?_⟩
  · simp [GateSet.eval, GateSet.allUnitaries]
  · simp only [QAdv.Timed.time, QAdv.Timed.gateTime, GateSet.cost, GateSet.allUnitaries]
    simp
    omega

/-- **A positive finite gate set chosen by the adversary bounds no work.** Every circuit has a
costed circuit with a finite positive gate set and time `2 * q + 1` that erases to it. -/
theorem QAdvT.exists_positive_finite (A : QAdv m n w q) :
    ∃ A' : QAdvT m n w q, A'.erase = A ∧ A'.S.Positive ∧ Finite A'.S.G ∧
      A'.time = 2 * q + 1 := by
  refine ⟨QAdvT.mk (GateSet.mk (Fin (q + 1)) A.U (fun _ => 1))
    (QAdv.Timed.mk (fun j => [j]) A.init A.final) A.final_conjTranspose A.final_mul_self,
    ?_, fun _ => le_rfl, inferInstanceAs (Finite (Fin (q + 1))), ?_⟩
  · cases A; simp [QAdvT.erase, GateSet.eval]
  · simp only [QAdvT.time, QAdv.Timed.time, QAdv.Timed.gateTime, GateSet.cost]
    simp
    omega

/-- **A finite positive reference set refuses circuits at every time.** For every time `T` some
unitary in place of the unitaries of `A₀` gives a circuit without time `T` over `S₀`: finitely
many words cost at most `T`, and the unitary group of a nonempty register is infinite. -/
theorem QAdv.exists_not_timeOver {S₀ : GateSet (m * n * w)} [Finite S₀.G] (hS : S₀.Positive)
    (hd : 0 < m * n * w) (A₀ : QAdv m n w q) (T : ℕ) :
    ∃ u : Matrix.unitaryGroup (Fin (m * n * w)) ℂ,
      ¬ QAdv.TimeOver S₀ ({ A₀ with U := fun _ => u } : QAdv m n w q) T := by
  have hW : {l : List S₀.G | l.length ≤ T}.Finite := List.finite_length_le S₀.G T
  have hF := hW.image S₀.eval
  let f : ℝ → Matrix.unitaryGroup (Fin (m * n * w)) ℂ := fun θ =>
    ⟨circleMap 0 1 θ • (1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ), by
      rw [Matrix.mem_unitaryGroup_iff]
      rw [star_smul, star_one, smul_mul_smul_comm, mul_one]
      simp [Complex.mul_conj', norm_circleMap_zero]⟩
  have hinj : Set.InjOn f (Set.Ico 0 (2 * Real.pi)) := by
    intro θ hθ θ' hθ' h
    have h0 := congrArg (fun u : Matrix.unitaryGroup (Fin (m * n * w)) ℂ =>
      (u : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⟨0, hd⟩ ⟨0, hd⟩) h
    have hc : circleMap 0 1 θ = circleMap 0 1 θ' := by
      simpa [f] using h0
    exact injOn_circleMap_of_abs_sub_le' one_ne_zero (by simp) hθ hθ' hc
  have hI : (f '' Set.Ico 0 (2 * Real.pi)).Infinite :=
    (Set.Ico_infinite (by positivity)).image hinj
  obtain ⟨u, huI, huF⟩ := (hI.sdiff hF).nonempty
  refine ⟨u, ?_⟩
  rintro ⟨A', hE, hT⟩
  have hc : S₀.cost (A'.gates 0) ≤ T := by
    have := Finset.single_le_sum (f := fun j => S₀.cost (A'.gates j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
    simp only [QAdv.Timed.time, QAdv.Timed.gateTime] at hT
    omega
  exact huF ⟨A'.gates 0, (hS.length_le_cost _).trans hc, hE.1 0⟩

/-! ## Oracle absorption over a reference set -/

/-- **Oracle absorption over a reference set.** With a word `v` of `S₀` for the oracle unitary
of cost at most `1 + h`, absorbing the oracle adds `q * h` to the time. -/
theorem QAdv.TimeOver.absorb [NeZero n] {S₀ : GateSet (m * n * w)} {A : QAdv m n w q} {T : ℕ}
    (hA : QAdv.TimeOver S₀ A T) (G : Fin m → Fin n) {v : List S₀.G}
    (hv : S₀.eval v = oracleU m n w G) {h : ℕ} (hc : S₀.cost v ≤ 1 + h) :
    QAdv.TimeOver S₀ (absorbOracle A G) (T + q * h) := by
  obtain ⟨A', hE, hT⟩ := hA
  refine ⟨A'.absorb v, QAdv.Timed.erases_absorb hE G hv, ?_⟩
  have h1 := QAdv.Timed.time_absorb_le A' hc 0
  simp only [QAdv.Timed.time] at h1 hT ⊢
  nlinarith [h1, hT]

/-- **Oracle absorption of a step time over a reference set.** A step time of `A` over `S₀`
gives a step time of the absorbed circuit at every step cost `c'` and time `T'` that cover the
step cost `c`, the time of `A` and the charge `q * h` of the oracle words. -/
theorem QAdv.StepTimeOver.absorb [NeZero n] {S₀ : GateSet (m * n * w)} {c : ℕ}
    {A : QAdv m n w q} {T : ℕ} (hA : QAdv.StepTimeOver S₀ c A T) (G : Fin m → Fin n)
    {v : List S₀.G} (hv : S₀.eval v = oracleU m n w G) {h : ℕ} (hc : S₀.cost v ≤ 1 + h)
    {c' T' : ℕ} (hT : ∀ t, c + t ≤ T → c' + (t + q * h) ≤ T') :
    QAdv.StepTimeOver S₀ c' (absorbOracle A G) T' := by
  obtain ⟨t, ht, hA⟩ := hA
  exact ⟨t + q * h, hT t ht, hA.absorb G hv hc⟩

/-- The costed absorption `QAdvT.absorb`, whose oracle gate weighs one unit, compiles into
`S₀` when `S₀` has a word for the oracle unitary of cost at most one. -/
theorem QAdvT.over_absorb [NeZero n] {S₀ : GateSet (m * n * w)} {A : QAdvT m n w q}
    (hA : A.Over S₀) (G : Fin m → Fin n) {v : List S₀.G}
    (hv : S₀.eval v = oracleU m n w G) (hc : S₀.cost v ≤ 1) : (QAdvT.absorb A G).Over S₀ := by
  obtain ⟨f⟩ := hA
  exact ⟨⟨Sum.elim f.word fun _ => v, by rintro (g | u) <;> simp [QAdvT.absorb, QAdvT.withGate,
    f.eval_word, hv], by rintro (g | u) <;> simp [QAdvT.absorb, QAdvT.withGate, f.cost_word, hc]⟩⟩

end CatCrypt.Quantum.QROM
