/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.QAdvGenTreeKind
public import CatCryptCore.Quantum.QROM.QAdvLocal

/-!
# Rounds and multi-round time of general adversaries over a reference gate set of channels

The channel analogue of the reference-set reading of `CatCryptCore.Quantum.QROM.QAdvLocal`.
A gate set of channels `S` compiles into a reference gate set of channels `S₀` when each gate
of `S` is a word of `S₀` with the same channel and of cost at most its weight
(`ChanGateSet.Into`). A classical round is over `S₀` at answer cost `r` when its measurement
is diagonal and the unitary channel of each answer is a word of `S₀` of cost at most `r`
(`ChanRoundOver`). The time of a general multi-round adversary over `S₀` charges the words of
its segments, one unit per oracle call and `1 + r` per round (`QAdvMRGen.TimeOver`). A costed
general adversary whose gate set compiles into `S₀` and whose rounds are over `S₀` has time
`A.time + k * r` over `S₀` (`QAdvMRGenT.timeOver_of_into`).

Unitary gate sets, their compilations and their rounds embed by reading each unitary as its
unitary channel (`GateSet.Into.toChan`, `RoundOver.toChan`).

Search words: reference gate set, channel gate set, general quantum adversary, rounds over a
reference set, time over a reference set, compilation of gate sets.

## Main definitions

* `ChanGateSet.Into`, `ChanGateSet.Into.compile` — compilation of a gate set of channels
* `ChanRoundOver` — a classical round over a reference gate set of channels
* `QAdvMRGen.TimeOver` — the time of a general multi-round adversary over a reference set

## Main results

* `ChanGateSet.Into.eval_compile`, `ChanGateSet.Into.cost_compile_le` — a compiled word has
  the channel of the word and costs at most the word
* `GateSet.Into.toChan`, `RoundOver.toChan` — the embeddings of the unitary notions
* `QAdvMRGen.TimeOver.mono` — a time over a reference set holds at every larger time
* `QAdvMRGenT.timeOver_of_into` — a costed general adversary whose gate set compiles into `S₀`
  and whose rounds are over `S₀` at answer cost `r` has time `A.time + k * r` over `S₀`
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CatCrypt.Quantum CatCrypt.Complexity.HandlerCost

namespace CatCrypt.Quantum.QROM

namespace ChanGateSet

variable {d : ℕ}

/-- A compilation of the gate set of channels `S` into `S₀`: each gate of `S` is a word of
`S₀` with the same channel and of cost at most the weight of the gate. -/
structure Into (S S₀ : ChanGateSet d) where
  /-- The word of a gate. -/
  word : S.G → List S₀.G
  /-- The word evaluates to the channel of the gate. -/
  eval_word : ∀ g, S₀.eval (word g) = S.den g
  /-- The word costs at most the weight of the gate. -/
  cost_word : ∀ g, S₀.cost (word g) ≤ S.weight g

namespace Into

variable {S S₀ : ChanGateSet d}

/-- The compiled word: the concatenation of the words of its gates. -/
def compile (f : S.Into S₀) (l : List S.G) : List S₀.G := l.flatMap f.word

/-- A compiled word evaluates to the channel of the word. -/
theorem eval_compile (f : S.Into S₀) (l : List S.G) : S₀.eval (f.compile l) = S.eval l := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [compile, List.flatMap_cons, eval_append, eval_cons, f.eval_word]
    exact congrArg (fun x => CPComp.qbind x fun _ => S.den g) ih

/-- A compiled word costs at most the word. -/
theorem cost_compile_le (f : S.Into S₀) (l : List S.G) : S₀.cost (f.compile l) ≤ S.cost l := by
  induction l with
  | nil => simp [compile, cost]
  | cons g l ih =>
    rw [compile, List.flatMap_cons, cost_append]
    exact (Nat.add_le_add (f.cost_word g) ih).trans_eq (by simp [cost])

/-- Every gate set of channels compiles into itself, each gate as the word of length one. -/
def refl (S : ChanGateSet d) : S.Into S where
  word g := [g]
  eval_word g := CPComp.qpure_qbind () _
  cost_word g := by simp [cost]

end Into

end ChanGateSet

/-- A compilation of unitary gate sets is a compilation of their gate sets of channels. -/
def _root_.CatCrypt.Complexity.HandlerCost.GateSet.Into.toChan {d : ℕ} {S S₀ : GateSet d}
    (f : S.Into S₀) : S.toChan.Into S₀.toChan where
  word g := f.word g
  eval_word g := (GateSet.toChan_eval S₀ (f.word g)).trans
    (congrArg CPComp.unitary (f.eval_word g))
  cost_word g := f.cost_word g

/-- A classical round over the reference gate set of channels `S₀` at answer cost `r`: the
measurement is in the computational basis and the unitary channel of each answer is a word of
`S₀` of cost at most `r`. -/
structure ChanRoundOver {d c a : ℕ} (S₀ : ChanGateSet d) (R : ClassicalRound d c a) (r : ℕ) :
    Prop where
  /-- The projectors are diagonal. -/
  diag : ∀ y i j, i ≠ j → R.P y i j = 0
  /-- The unitary channel of each answer is a word of cost at most `r`. -/
  ans_word : ∀ i, ∃ l : List S₀.G, S₀.eval l = CPComp.unitary (R.ans i) ∧ S₀.cost l ≤ r

/-- A round over a unitary reference set is over its gate set of channels. -/
theorem RoundOver.toChan {d c a : ℕ} {S₀ : GateSet d} {R : ClassicalRound d c a} {r : ℕ}
    (h : RoundOver S₀ R r) : ChanRoundOver S₀.toChan R r := by
  refine ⟨h.diag, fun i => ?_⟩
  obtain ⟨l, hl, hc⟩ := h.ans_word i
  exact ⟨l, by rw [GateSet.toChan_eval, hl], hc⟩

variable {m n w q k c a : ℕ}

/-- The time of a general multi-round adversary over the reference gate set of channels `S₀`:
the words of the segments, one unit per oracle call, and `1 + r` per round whose answer words
cost at most `r`. -/
def QAdvMRGen.TimeOver (S₀ : ChanGateSet (m * n * w)) (A : QAdvMRGen m n w q k c a) (T : ℕ) :
    Prop :=
  ∃ (seg : Fin (k + 1) → Fin (q + 1) → List S₀.G) (r : ℕ),
    (∀ i j, S₀.eval (seg i j) = A.seg i j) ∧ (∀ j, ChanRoundOver S₀ (A.rounds j) r) ∧
      (∑ i, ∑ j, S₀.cost (seg i j)) + (k + 1) * q + k * (1 + r) ≤ T

/-- A time over a reference set of a general multi-round adversary holds at every larger
time. -/
theorem QAdvMRGen.TimeOver.mono {S₀ : ChanGateSet (m * n * w)} {A : QAdvMRGen m n w q k c a}
    {T T' : ℕ} (h : QAdvMRGen.TimeOver S₀ A T) (hT : T ≤ T') : QAdvMRGen.TimeOver S₀ A T' := by
  obtain ⟨seg, r, h1, h2, h3⟩ := h
  exact ⟨seg, r, h1, h2, h3.trans hT⟩

/-- A costed general multi-round adversary whose gate set compiles into `S₀` and whose rounds
are over `S₀` at answer cost `r` has time `A.time + k * r` over `S₀`. -/
theorem QAdvMRGenT.timeOver_of_into {S₀ : ChanGateSet (m * n * w)}
    (A : QAdvMRGenT m n w q k c a) (f : A.S.Into S₀) {r : ℕ}
    (hr : ∀ j, ChanRoundOver S₀ (A.rounds j) r) :
    QAdvMRGen.TimeOver S₀ A.erase (A.time + k * r) := by
  refine ⟨fun i j => f.compile (A.seg i j), r, fun i j => f.eval_compile _, hr, ?_⟩
  have hs : (∑ i, ∑ j, S₀.cost (f.compile (A.seg i j))) ≤ ∑ i, ∑ j, A.S.cost (A.seg i j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => f.cost_compile_le _
  simp only [QAdvMRGenT.time]
  nlinarith [hs]

end CatCrypt.Quantum.QROM
