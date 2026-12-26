/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.QAdvTreeKindFree
public import CatCryptCore.Quantum.QROM.MRGenMapRounds

/-!
# Costed general multi-round QROM adversaries

The general multi-round adversary `QAdvMRGen m n w q k c a` of
`CatCryptCore.Quantum.QROM.KEMAdvGeneral` has a trace-preserving channel for each local
operation of each segment. Its costed form `QAdvMRGenT` has a word of gates for each local
operation, over a gate set of channels `ChanGateSet`: each gate denotes a trace-preserving
channel and has a weight. A word evaluates to the sequential composition of its channels, the
last gate of the word acting first, as in the unitary gate sets `GateSet` of
`CatCryptCore.Complexity.HandlerCost`; its cost is the sum of the weights.

The time of a costed adversary is the gate time of its words, one unit per oracle call and one
unit per classical round, the formula of `QAdvMRT.time`. A costed unitary adversary
`QAdvMRT` is a costed general adversary by reading each unitary gate as its unitary channel
(`QAdvMRT.toGenT`); this embedding commutes with erasure and keeps the time.

Search words: general quantum adversary, channel gate set, costed adversary, QROM, trace
preserving channel, time certificate, derive_timed, conservativity.

## Main definitions

* `ChanGateSet`, `ChanGateSet.eval`, `ChanGateSet.cost` — gate sets of channels and words
* `GateSet.toChan` — a unitary gate set read as a gate set of channels
* `QAdvMRGenT`, `QAdvMRGenT.erase`, `QAdvMRGenT.time`, `QAdvMRGenT.StepTimeBound`
* `QAdvMRT.toGenT` — the costed form of `QAdvMR.toGen`
* `reRound` — an adversary without rounds read at another round alphabet
* `QAdvMRGenT.castGenT`, `QAdvMRGenT.reRoundT`, `QAdvMRGenT.mapRoundsT`,
  `QAdvMRGenT.queryOneT`, `QAdvMRGenT.classicalPrefixT`, `QAdvMRGenT.classicalPrefixHatT` —
  the costed combinators
* `QAdvMRGenT.toFreeMT`, `QAdvMRGenT.stepToFreeMT` — the images in the free monad of circuit
  operations
* `qAdvMRGenKind`, `QAdvMRGenT.qAdvMRGenFold` — the tree kind and its fold record, registered
  by `register_tree_kind` and `register_time_fold`

## Main results

* `ChanGateSet.eval_append`, `ChanGateSet.cost_append`, `ChanGateSet.isTP_eval`
* `GateSet.toChan_eval` — a word of unitary channels evaluates to the channel of its unitary
* `QAdvMRT.erase_toGenT`, `QAdvMRT.time_toGenT` — the embedding of costed unitary adversaries
  commutes with erasure and keeps the time
* `QAdvMRGenT.erase_castGenT`, `QAdvMRGenT.erase_mapRoundsT`, `QAdvMRGenT.erase_queryOneT`,
  `QAdvMRGenT.erase_classicalPrefixT` and the other erasure theorems of the combinators
* `QAdvMRGenT.time_mapRoundsT`, `QAdvMRGenT.time_queryOneT_le`,
  `QAdvMRGenT.stepTimeBound_classicalPrefixT` — the times of the combinators
* `QAdvMRGenT.wpFold_toFreeMT_mapRoundsT_le` and the other combinator laws of the fold rule
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Matrix ComplexOrder ENNReal
open Matrix CatCrypt.Quantum CatCrypt.Quantum.UnitaryChannel

namespace CatCrypt.Quantum.QROM

/-! ## Gate sets of channels -/

/-- A gate set of channels on the register `Fin d`: gates, the trace-preserving channel of each
gate and its weight. -/
structure ChanGateSet (d : ℕ) where
  /-- The gates. -/
  G : Type
  /-- The channel of a gate. -/
  den : G → CPComp d Unit
  /-- The channel of every gate is trace preserving. -/
  den_tp : ∀ g, IsTP ((den g).toQComp.branch ())
  /-- The cost of a gate. -/
  weight : G → ℕ

namespace ChanGateSet

variable {d : ℕ} (S : ChanGateSet d)

/-- The channel of a word of gates: the sequential composition of the channels of its gates,
the last gate of the word acting first. -/
def eval : List S.G → CPComp d Unit
  | [] => CPComp.qpure ()
  | g :: l => (eval l).qbind fun _ => S.den g

/-- The cost of a word of gates: the sum of the weights. -/
def cost (l : List S.G) : ℕ := (l.map S.weight).sum

/-- The empty word is the identity step. -/
@[simp]
theorem eval_nil : S.eval [] = CPComp.qpure () := rfl

/-- A gate in front of a word acts after the word. -/
@[simp]
theorem eval_cons (g : S.G) (l : List S.G) :
    S.eval (g :: l) = (S.eval l).qbind fun _ => S.den g := rfl

/-- The channel of a concatenation runs the second word first, then the first. -/
theorem eval_append (l₁ l₂ : List S.G) :
    S.eval (l₁ ++ l₂) = (S.eval l₂).qbind fun _ => S.eval l₁ := by
  induction l₁ with
  | nil => exact (CPComp.qbind_qpure _).symm
  | cons g l ih => simp only [List.cons_append, eval_cons, ih, CPComp.qbind_assoc]

/-- Sequential composition adds the costs. -/
theorem cost_append (l₁ l₂ : List S.G) : S.cost (l₁ ++ l₂) = S.cost l₁ + S.cost l₂ := by
  simp [cost, List.map_append, List.sum_append]

/-- The channel of a word is trace preserving. -/
theorem isTP_eval (l : List S.G) : IsTP ((S.eval l).toQComp.branch ()) := by
  induction l with
  | nil => exact isTP_qpure_unit
  | cons g l ih => exact isTP_qbind_unit ih fun _ => S.den_tp g

end ChanGateSet

/-! ## Unitary gate sets as gate sets of channels -/

open CatCrypt.Complexity.HandlerCost in
/-- A unitary gate set read as a gate set of channels: each gate denotes its unitary channel,
with the same weight. -/
def _root_.CatCrypt.Complexity.HandlerCost.GateSet.toChan {d : ℕ} (S : GateSet d) :
    ChanGateSet d where
  G := S.G
  den g := CPComp.unitary (S.den g)
  den_tp g := by
    rw [CPComp.toQComp_unitary]
    exact isTP_unitaryChannel (S.den g)
  weight := S.weight

open CatCrypt.Complexity.HandlerCost in
/-- The unitary channel of the identity is the identity step. -/
theorem _root_.CatCrypt.Quantum.CPComp.unitary_one {d : ℕ} :
    CPComp.unitary (1 : Matrix.unitaryGroup (Fin d) ℂ) = CPComp.qpure () := by
  apply CPComp.ext
  rw [CPComp.toQComp_unitary, CPComp.toQComp_qpure]
  apply QComp.ext_fun
  intro u ρ
  cases u
  simp [UnitaryChannel.unitaryChannel, qpure_branch_apply, conjugate_apply]

open CatCrypt.Complexity.HandlerCost in
/-- A word of unitary channels evaluates to the channel of the unitary of the word. -/
theorem _root_.CatCrypt.Complexity.HandlerCost.GateSet.toChan_eval {d : ℕ} (S : GateSet d)
    (l : List S.G) : S.toChan.eval l = CPComp.unitary (S.eval l) := by
  induction l with
  | nil => exact CPComp.unitary_one.symm
  | cons g l ih =>
    change (S.toChan.eval l).qbind (fun _ => CPComp.unitary (S.den g)) = _
    rw [ih]
    apply CPComp.ext
    simp [GateSet.eval, unitaryChannel_compose]

/-! ## Costed general multi-round adversaries -/

/-- A costed general multi-round adversary with the parameters of `QAdvMRGen m n w q k c a`: a
gate set of channels, a word of gates for each local operation of each segment, the classical
rounds, the initial state, and the final projector with its projector laws. -/
structure QAdvMRGenT (m n w q k c a : ℕ) : Type 1 where
  /-- The gate set of the words. -/
  S : ChanGateSet (m * n * w)
  /-- The words of gates of the local operations of the segments. -/
  seg : Fin (k + 1) → Fin (q + 1) → List S.G
  /-- The rounds, round `j` between segments `j` and `j + 1`. -/
  rounds : Fin k → ClassicalRound (m * n * w) c a
  /-- The initial state. -/
  init : DensityMatrix (m * n * w)
  /-- The projector of the final measurement. -/
  final : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ
  /-- The final projector is self-adjoint. -/
  final_conjTranspose : finalᴴ = final
  /-- The final projector is idempotent. -/
  final_mul_self : final * final = final

namespace QAdvMRGenT

variable {m n w q k c a : ℕ}

/-- The general multi-round adversary of a costed one: each word evaluated to its channel. -/
def erase (A : QAdvMRGenT m n w q k c a) : QAdvMRGen m n w q k c a where
  seg i j := A.S.eval (A.seg i j)
  seg_tp i j := A.S.isTP_eval (A.seg i j)
  rounds := A.rounds
  init := A.init
  final := A.final
  final_conjTranspose := A.final_conjTranspose
  final_mul_self := A.final_mul_self

/-- The time of a costed general multi-round adversary: the gate time of its words, one unit
per oracle call and one unit per classical round. -/
def time (A : QAdvMRGenT m n w q k c a) : ℕ :=
  (∑ i, ∑ j, A.S.cost (A.seg i j)) + (k + 1) * q + k

/-- The step cost `c'` added in front of a step-prefixed costed adversary. -/
def delay (c' : ℕ) (x : ℕ × QAdvMRGenT m n w q k c a) : ℕ × QAdvMRGenT m n w q k c a :=
  (c' + x.1, x.2)

/-- `StepTimeBound x T`: the step cost of `x` followed by a run of its adversary takes time at
most `T`. -/
def StepTimeBound (x : ℕ × QAdvMRGenT m n w q k c a) (T : ℕ) : Prop := x.1 + x.2.time ≤ T

/-- A step time bound holds at every larger time. -/
theorem StepTimeBound.mono {x : ℕ × QAdvMRGenT m n w q k c a} {T T' : ℕ}
    (h : StepTimeBound x T) (hT : T ≤ T') : StepTimeBound x T' :=
  h.trans hT

/-- Erasure of a step-prefixed costed adversary commutes with `if`. -/
theorem erase_snd_ite (p : Prop) [Decidable p] (x y : ℕ × QAdvMRGenT m n w q k c a) :
    (if p then x else y).2.erase = if p then x.2.erase else y.2.erase := by
  split <;> rfl

/-- Erasure of a step-prefixed costed adversary commutes with a dependent `if`. -/
theorem erase_snd_dite (p : Prop) [Decidable p] (x : p → ℕ × QAdvMRGenT m n w q k c a)
    (y : ¬p → ℕ × QAdvMRGenT m n w q k c a) :
    (if h : p then x h else y h).2.erase = if h : p then (x h).2.erase else (y h).2.erase := by
  split <;> rfl

/-- Erasure of a costed adversary commutes with `if`. -/
theorem erase_ite (p : Prop) [Decidable p] (x y : QAdvMRGenT m n w q k c a) :
    (if p then x else y).erase = if p then x.erase else y.erase := by
  split <;> rfl

end QAdvMRGenT

/-! ## Costed unitary adversaries are costed general adversaries -/

namespace QAdvMRT

variable {m n w q k c a : ℕ}

/-- The costed form of `QAdvMR.toGen`: each unitary gate read as its unitary channel. -/
def toGenT (A : QAdvMRT m n w q k c a) : QAdvMRGenT m n w q k c a where
  S := A.S.toChan
  seg := A.seg
  rounds := A.rounds
  init := A.init
  final := A.final
  final_conjTranspose := A.final_conjTranspose
  final_mul_self := A.final_mul_self

/-- The embedding of costed unitary adversaries commutes with erasure. -/
theorem erase_toGenT (A : QAdvMRT m n w q k c a) : A.toGenT.erase = A.erase.toGen := by
  unfold QAdvMRGenT.erase toGenT QAdvMR.toGen erase
  congr 1
  funext i j
  exact CatCrypt.Complexity.HandlerCost.GateSet.toChan_eval _ _

/-- The embedding of costed unitary adversaries keeps the time. -/
theorem time_toGenT (A : QAdvMRT m n w q k c a) : A.toGenT.time = A.time := rfl

end QAdvMRT

/-! ## Transport and change of the round alphabet -/

/-- An adversary without rounds read at another round alphabet. -/
def reRound {m n w q c a c' a' : ℕ} (A : QAdvMRGen m n w q 0 c a) :
    QAdvMRGen m n w q 0 c' a' where
  seg := A.seg
  seg_tp := A.seg_tp
  rounds := Fin.elim0
  init := A.init
  final := A.final
  final_conjTranspose := A.final_conjTranspose
  final_mul_self := A.final_mul_self

namespace QAdvMRGenT

variable {m n w q k c a : ℕ}

/-- The costed form of `castGen`: a costed adversary read at an equal work dimension and an
equal query count. -/
def castGenT {W W' Q Q' : ℕ} (hW : W = W') (hQ : Q = Q') (A : QAdvMRGenT m n W Q k c a) :
    QAdvMRGenT m n W' Q' k c a :=
  hQ ▸ hW ▸ A

/-- Erasure commutes with transport. -/
theorem erase_castGenT {W W' Q Q' : ℕ} (hW : W = W') (hQ : Q = Q')
    (A : QAdvMRGenT m n W Q k c a) : (castGenT hW hQ A).erase = castGen hW hQ A.erase := by
  subst hW hQ
  rfl

/-- Transport keeps the time. -/
theorem time_castGenT {W W' Q Q' : ℕ} (hW : W = W') (hQ : Q = Q')
    (A : QAdvMRGenT m n W Q k c a) : (castGenT hW hQ A).time = A.time := by
  subst hW hQ
  rfl

/-- The costed form of `reRound`: the words and the gate set copied. -/
def reRoundT (c' a' : ℕ) (A : QAdvMRGenT m n w q 0 c a) : QAdvMRGenT m n w q 0 c' a' where
  S := A.S
  seg := A.seg
  rounds := Fin.elim0
  init := A.init
  final := A.final
  final_conjTranspose := A.final_conjTranspose
  final_mul_self := A.final_mul_self

/-- Erasure commutes with the change of the round alphabet. -/
theorem erase_reRoundT (c' a' : ℕ) (A : QAdvMRGenT m n w q 0 c a) :
    (reRoundT c' a' A).erase = reRound A.erase := rfl

/-- The change of the round alphabet keeps the time. -/
theorem time_reRoundT (c' a' : ℕ) (A : QAdvMRGenT m n w q 0 c a) :
    (reRoundT c' a' A).time = A.time := rfl

end QAdvMRGenT

/-! ## Relabelled rounds -/

namespace QAdvMRGenT

variable {m n w q k c a c' a' : ℕ} [NeZero a']

/-- The gate set of `mapRoundsT`: the word of each local operation of `A` lifted by `liftCh` as
one gate of the cost of the word, and the correction of each round as one gate of weight `wc`. -/
def mapGates (h : Fin c → Fin a' → Fin a) (wc : ℕ) (A : QAdvMRGenT m n w q k c a) :
    ChanGateSet (m * n * (w * a')) where
  G := (Fin (k + 1) × Fin (q + 1)) ⊕ Fin k
  den := Sum.elim (fun p => liftCh (ancE m n w a') (A.S.eval (A.seg p.1 p.2))
      (A.S.isTP_eval _)) fun j => mapCorr (ancE m n w a') (A.rounds j) h
  den_tp := by
    rintro (p | j)
    · exact isTP_liftCh _ _ _
    · exact isTP_mapCorr _ _ _
  weight := Sum.elim (fun p => A.S.cost (A.seg p.1 p.2)) fun _ => wc

/-- The words of `mapRoundsT`: one gate per local operation, with the correction of round `j`
acting before the first operation of segment `j + 1`. -/
def mapWords (h : Fin c → Fin a' → Fin a) (wc : ℕ) (A : QAdvMRGenT m n w q k c a) :
    Fin (k + 1) → Fin (q + 1) → List (mapGates h wc A).G :=
  Fin.cases (fun i => [.inl (0, i)]) fun j =>
    Fin.cons [.inl (j.succ, 0), .inr j] fun l => [.inl (j.succ, l.succ)]

/-- The weight of the correction gate of `mapRoundsT g gc h hc A`: one unit for the measurement
and the reset, the most expensive evaluation of `g` and the most expensive evaluation of `h`. -/
def corrWeight (gc : Fin c → ℕ) (hc : Fin c → Fin a' → ℕ) : ℕ :=
  1 + Finset.univ.sup gc + Finset.univ.sup fun p : Fin c × Fin a' => hc p.1 p.2

/-- The costed form of `mapRounds`: `gc y` is the cost of `g y` and `hc y b` the cost of
`h y b`, charged at the correction gate of each round. -/
def mapRoundsT (g : Fin c → Fin c') (gc : Fin c → ℕ) (h : Fin c → Fin a' → Fin a)
    (hc : Fin c → Fin a' → ℕ) (A : QAdvMRGenT m n w q k c a) : QAdvMRGenT m n (w * a') q k c' a'
    where
  S := mapGates h (corrWeight gc hc) A
  seg := mapWords h (corrWeight gc hc) A
  rounds := (mapRounds g h A.erase).rounds
  init := (mapRounds g h A.erase).init
  final := (mapRounds g h A.erase).final
  final_conjTranspose := (mapRounds g h A.erase).final_conjTranspose
  final_mul_self := (mapRounds g h A.erase).final_mul_self

/-- Erasure commutes with the relabelling of the rounds. -/
theorem erase_mapRoundsT (g : Fin c → Fin c') (gc : Fin c → ℕ) (h : Fin c → Fin a' → Fin a)
    (hc : Fin c → Fin a' → ℕ) (A : QAdvMRGenT m n w q k c a) :
    (mapRoundsT g gc h hc A).erase = mapRounds g h A.erase := by
  unfold erase mapRoundsT mapRounds
  congr 1
  funext j i
  cases j using Fin.cases with
  | zero => exact CPComp.qpure_qbind _ _
  | succ j =>
    cases i using Fin.cases with
    | zero =>
      change ((CPComp.qpure ()).qbind fun _ => _).qbind _ = _
      rw [CPComp.qpure_qbind]
      rfl
    | succ l => exact CPComp.qpure_qbind _ _

/-- The gate time of the words of segment `j + 1` of `mapRoundsT` is that of `A` plus the
correction weight. -/
theorem sum_cost_mapWords_succ (h : Fin c → Fin a' → Fin a) (wc : ℕ)
    (A : QAdvMRGenT m n w q k c a) (j : Fin k) :
    ∑ i, (mapGates h wc A).cost (mapWords h wc A j.succ i) =
      (∑ i, A.S.cost (A.seg j.succ i)) + wc := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun i => A.S.cost (A.seg j.succ i))]
  simp [mapWords, mapGates, ChanGateSet.cost]
  omega

/-- The relabelling of the rounds adds the correction weight once per round. -/
theorem time_mapRoundsT (g : Fin c → Fin c') (gc : Fin c → ℕ) (h : Fin c → Fin a' → Fin a)
    (hc : Fin c → Fin a' → ℕ) (A : QAdvMRGenT m n w q k c a) :
    (mapRoundsT g gc h hc A).time = A.time + k * corrWeight gc hc := by
  simp only [time, mapRoundsT]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun i => ∑ j, A.S.cost (A.seg i j))]
  simp only [sum_cost_mapWords_succ, Finset.sum_add_distrib]
  simp [mapWords, mapGates, ChanGateSet.cost]
  ring

end QAdvMRGenT

/-! ## Classical queries in front of a family of adversaries -/

namespace QAdvMRGenT

variable {m n w q c a : ℕ} [NeZero n]

/-- The weight of the read gate of `queryOneT x B`: one unit for the measurement and the
preparation, and the most expensive branch, its step cost and the gate time of its words. -/
def queryReadWeight {W Q : ℕ} (B : Fin n → ℕ × QAdvMRGenT m n W Q 0 c a) : ℕ :=
  1 + Finset.univ.sup fun t => (B t).1 + ∑ i, ∑ l, (B t).2.S.cost ((B t).2.seg i l)

/-- The gate set of `queryOneT x B`: the local operations of `queryOne` as gates. The read gate
carries `queryReadWeight B`, the gate time of the most expensive branch, and the other gates
weight zero. -/
def queryGates {W Q : ℕ} (B : Fin n → ℕ × QAdvMRGenT m n W Q 0 c a) :
    ChanGateSet (m * n * (W * n)) where
  G := Fin (Q + 1 + 1)
  den := querySeg fun t => (B t).2.erase
  den_tp := isTP_querySeg _
  weight := (Fin.cons 0 (Fin.cons (queryReadWeight B) fun _ => 0) : Fin (Q + 1 + 1) → ℕ)

/-- The costed form of `queryOne`: each local operation is one gate of `queryGates B`; the step
costs and the words of the branches `B t` are charged at the read gate. -/
def queryOneT {W Q : ℕ} (x : Fin m) (B : Fin n → ℕ × QAdvMRGenT m n W Q 0 c a) :
    QAdvMRGenT m n (W * n) (Q + 1) 0 c a where
  S := queryGates B
  seg _ i := [i]
  rounds := Fin.elim0
  init := (queryOne x fun t => (B t).2.erase).init
  final := (queryOne x fun t => (B t).2.erase).final
  final_conjTranspose := (queryOne x fun t => (B t).2.erase).final_conjTranspose
  final_mul_self := (queryOne x fun t => (B t).2.erase).final_mul_self

/-- Erasure commutes with a classical query. -/
theorem erase_queryOneT {W Q : ℕ} (x : Fin m) (B : Fin n → ℕ × QAdvMRGenT m n W Q 0 c a) :
    (queryOneT x B).erase = queryOne x fun t => (B t).2.erase := by
  unfold erase queryOneT queryOne
  congr 1
  funext i j
  exact CPComp.qpure_qbind _ _

/-- The time of a classical query: the read weight and the `Q + 1` oracle calls. -/
theorem time_queryOneT {W Q : ℕ} (x : Fin m) (B : Fin n → ℕ × QAdvMRGenT m n W Q 0 c a) :
    (queryOneT x B).time = queryReadWeight B + (Q + 1) := by
  simp [time, queryOneT, queryGates, ChanGateSet.cost, Fin.sum_univ_succ]

/-- A classical query in front of branches of step time at most `T` takes time at most
`2 + T`. -/
theorem time_queryOneT_le {W Q T : ℕ} (x : Fin m) (B : Fin n → ℕ × QAdvMRGenT m n W Q 0 c a)
    (h : ∀ t, StepTimeBound (B t) T) : (queryOneT x B).time ≤ 2 + T := by
  have hQ : ∀ t, (B t).1 + (∑ i, ∑ l, (B t).2.S.cost ((B t).2.seg i l)) + Q ≤ T := fun t => by
    have := h t
    simp only [StepTimeBound, time] at this
    omega
  have hs : (Finset.univ.sup fun t => (B t).1 + ∑ i, ∑ l, (B t).2.S.cost ((B t).2.seg i l)) ≤
      T - Q := Finset.sup_le fun t _ => by have := hQ t; omega
  have h0 := hQ 0
  rw [time_queryOneT, queryReadWeight]
  omega

/-- The classical prefix over costed adversaries indexed by the answers: `xc i` is the cost of
`x i`, charged as the step cost in front of query `i`. -/
def classicalPrefixT :
    (L : ℕ) → (Fin L → Fin m) → (Fin L → ℕ) → ((Fin L → Fin n) → ℕ × QAdvMRGenT m n w q 0 c a) →
      ℕ × QAdvMRGenT m n (prefixW w n L) (q + L) 0 c a
  | 0, _, _, A => A Fin.elim0
  | L + 1, x, xc, A =>
    (xc 0, queryOneT (x 0) fun y =>
      classicalPrefixT L (Fin.tail x) (Fin.tail xc) fun t => A (Fin.cons y t))

/-- Erasure commutes with the classical prefix. -/
theorem erase_classicalPrefixT (L : ℕ) (x : Fin L → Fin m) (xc : Fin L → ℕ)
    (A : (Fin L → Fin n) → ℕ × QAdvMRGenT m n w q 0 c a) :
    (classicalPrefixT L x xc A).2.erase = classicalPrefix L x fun t => (A t).2.erase := by
  induction L with
  | zero => rfl
  | succ L ih =>
    exact (erase_queryOneT (x 0) _).trans
      (congrArg (queryOne (x 0)) (funext fun y => ih _ _ _))

/-- The classical prefix in front of adversaries of step time at most `T` has step time at most
the costs of the query points, two units per query and `T`. -/
theorem stepTimeBound_classicalPrefixT (L : ℕ) (x : Fin L → Fin m) (xc : Fin L → ℕ)
    (A : (Fin L → Fin n) → ℕ × QAdvMRGenT m n w q 0 c a) {T : ℕ}
    (h : ∀ t, StepTimeBound (A t) T) :
    StepTimeBound (classicalPrefixT L x xc A) (∑ i, xc i + 2 * L + T) := by
  induction L with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, zero_add]
    exact h Fin.elim0
  | succ L ih =>
    have hq := time_queryOneT_le (x 0)
      (fun y => classicalPrefixT L (Fin.tail x) (Fin.tail xc) fun t => A (Fin.cons y t))
      fun y => ih _ _ _ fun t => h _
    change xc 0 + _ ≤ _
    refine (Nat.add_le_add_left hq _).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ]
    simp only [Fin.tail]
    ring

/-- The costed form of `classicalPrefix`: the adversaries are indexed by the answers with their
costed closures, the form in which `derive_timed` passes a binder of the function type
`Fin L → Fin n`; the classical prefix reads them at the answers with cost zero. -/
def classicalPrefixHatT (L : ℕ) (x : Fin L → Fin m) (xc : Fin L → ℕ)
    (A : (Fin L → Fin n) × (Fin L → ℕ) → ℕ × QAdvMRGenT m n w q 0 c a) :
    ℕ × QAdvMRGenT m n (prefixW w n L) (q + L) 0 c a :=
  classicalPrefixT L x xc fun t => A (t, fun _ => 0)

/-- Erasure commutes with the classical prefix. -/
theorem erase_classicalPrefixHatT (L : ℕ) (x : Fin L → Fin m) (xc : Fin L → ℕ)
    (A : (Fin L → Fin n) × (Fin L → ℕ) → ℕ × QAdvMRGenT m n w q 0 c a) :
    (classicalPrefixHatT L x xc A).2.erase =
      classicalPrefix L x fun t => (A (t, fun _ => 0)).2.erase :=
  erase_classicalPrefixT L x xc _

/-- The classical prefix in front of adversaries of step time at most `T` has step time at most
the costs of the query points, two units per query and `T`. -/
theorem stepTimeBound_classicalPrefixHatT (L : ℕ) (x : Fin L → Fin m) (xc : Fin L → ℕ)
    (A : (Fin L → Fin n) × (Fin L → ℕ) → ℕ × QAdvMRGenT m n w q 0 c a) {T : ℕ}
    (h : ∀ v, StepTimeBound (A v) T) :
    StepTimeBound (classicalPrefixHatT L x xc A) (∑ i, xc i + 2 * L + T) :=
  stepTimeBound_classicalPrefixT L x xc _ fun _ => h _

end QAdvMRGenT

/-! ## Images in the free monad of circuit operations -/

namespace QAdvMRGenT

open PFunctor PFunctor.FreeM CatCrypt.Container

variable {m n w q k c a : ℕ}

/-- The costed general adversary `A` as a tree of `CircSigT A.S.G (ClassicalRound _ c a)`: its
segments separated by its classical rounds. -/
def toFreeMT (A : QAdvMRGenT m n w q k c a) :
    FreeM (CircSigT A.S.G (ClassicalRound (m * n * w) c a)) Unit :=
  CircOp.rounds q k A.seg A.rounds

/-- The step-prefixed costed general adversary `(c', A)` as a tree: the tick `c'` followed by
the tick tree of `A`. -/
def stepToFreeMT (x : ℕ × QAdvMRGenT m n w q k c a) :
    FreeM (CircSigT x.2.S.G (ClassicalRound (m * n * w) c a)) Unit :=
  .liftBind (P := CircSigT x.2.S.G (ClassicalRound (m * n * w) c a)) (.inr x.1) fun _ =>
    toFreeMT x.2

/-- The time of a costed general adversary is the charge fold of its tick tree. -/
theorem cost_toFreeMT (A : QAdvMRGenT m n w q k c a) :
    cost (CircOp.tickCost A.S.weight) (toFreeMT A) = A.time := by
  rw [toFreeMT, CircOp.cost_rounds, Nat.cast_inj]
  simp [time, ChanGateSet.cost]

/-- The time bound of a costed general adversary is the bound `T` on the worst-case charge fold
of its tick tree. -/
theorem timeBound_iff_wpFold_charge (A : QAdvMRGenT m n w q k c a) (T : ℕ) :
    A.time ≤ T ↔ FreeM.wpFold (OpSpec.charge fun b => ((CircOp.tickCost (A).S.weight b : ℕ) : ℕ∞))
      (toFreeMT A) (fun _ => 0) ≤ T := by
  change _ ↔ cost (CircOp.tickCost A.S.weight) (toFreeMT A) ≤ T
  rw [cost_toFreeMT, Nat.cast_le]

/-- The step time bound of a step-prefixed costed general adversary is the bound `T` on the
worst-case charge fold of its tick tree. -/
theorem stepTimeBound_iff_wpFold_charge (x : ℕ × QAdvMRGenT m n w q k c a) (T : ℕ) :
    StepTimeBound x T ↔ FreeM.wpFold (OpSpec.charge fun b =>
        ((CircOp.tickCost (x.2).S.weight b : ℕ) : ℕ∞))
      (stepToFreeMT x) (fun _ => 0) ≤ T := by
  change _ ↔ cost (CircOp.tickCost x.2.S.weight) (stepToFreeMT x) ≤ T
  rw [stepToFreeMT, cost_liftBind, ciSup_const, cost_toFreeMT]
  simp only [CircOp.tickCost, StepTimeBound]
  norm_cast

/-- The charge fold of a step-prefixed costed general adversary, with every tick answer
allowed, is its step cost plus the charge fold of its adversary. -/
theorem wpFold_chargeUnder_stepToFreeMT (x : ℕ × QAdvMRGenT m n w q k c a)
    (allows : (b : (CircSigT x.2.S.G (ClassicalRound (m * n * w) c a)).A) →
      (CircSigT x.2.S.G (ClassicalRound (m * n * w) c a)).B b → Prop)
    (hA : ∀ n, allows (.inr n) PUnit.unit) (post : Unit → ℕ∞) :
    FreeM.wpFold (OpSpec.chargeUnder (fun b => ((CircOp.tickCost x.2.S.weight b : ℕ) : ℕ∞))
        allows) (stepToFreeMT x) post =
      x.1 + FreeM.wpFold (OpSpec.chargeUnder (fun b =>
        ((CircOp.tickCost x.2.S.weight b : ℕ) : ℕ∞)) allows) (toFreeMT x.2) post :=
  FreeM.wpFold_chargeUnder_liftBind_const _ allows _ (hA x.1) _ post

/-! ### Combinator laws -/

/-- Transport keeps the bounds on the charge fold of the image. -/
theorem wpFold_toFreeMT_castGenT_le {W W' Q Q' : ℕ} (hW : W = W') (hQ : Q = Q')
    (A : QAdvMRGenT m n W Q k c a) {T : ℕ}
    (h : FreeM.wpFold (OpSpec.charge fun b => ((CircOp.tickCost (A).S.weight b : ℕ) : ℕ∞))
      (toFreeMT A) (fun _ => 0) ≤ T) :
    FreeM.wpFold (OpSpec.charge fun b => ((CircOp.tickCost (castGenT hW hQ A).S.weight b : ℕ) : ℕ∞))
      (toFreeMT (castGenT hW hQ A)) (fun _ => 0) ≤ T :=
  (timeBound_iff_wpFold_charge _ T).1
    ((time_castGenT hW hQ A).symm ▸ (timeBound_iff_wpFold_charge A T).2 h)

/-- The change of the round alphabet keeps the bounds on the charge fold of the image. -/
theorem wpFold_toFreeMT_reRoundT_le (c' a' : ℕ) (A : QAdvMRGenT m n w q 0 c a) {T : ℕ}
    (h : FreeM.wpFold (OpSpec.charge fun b => ((CircOp.tickCost (A).S.weight b : ℕ) : ℕ∞))
      (toFreeMT A) (fun _ => 0) ≤ T) :
    FreeM.wpFold (OpSpec.charge fun b =>
        ((CircOp.tickCost (reRoundT c' a' A).S.weight b : ℕ) : ℕ∞))
      (toFreeMT (reRoundT c' a' A)) (fun _ => 0) ≤ T :=
  (timeBound_iff_wpFold_charge _ T).1 ((timeBound_iff_wpFold_charge A T).2 h)

/-- The relabelling of the rounds adds the correction weight once per round to the bound on the
charge fold of the image. -/
theorem wpFold_toFreeMT_mapRoundsT_le {c' a' : ℕ} [NeZero a'] (g : Fin c → Fin c')
    (gc : Fin c → ℕ) (h : Fin c → Fin a' → Fin a) (hc : Fin c → Fin a' → ℕ)
    (A : QAdvMRGenT m n w q k c a) {T : ℕ}
    (hT : FreeM.wpFold (OpSpec.charge fun b => ((CircOp.tickCost (A).S.weight b : ℕ) : ℕ∞))
      (toFreeMT A) (fun _ => 0) ≤ T) :
    FreeM.wpFold (OpSpec.charge fun b =>
        ((CircOp.tickCost (mapRoundsT g gc h hc A).S.weight b : ℕ) : ℕ∞))
      (toFreeMT (mapRoundsT g gc h hc A)) (fun _ => 0) ≤
      ((T + k * corrWeight gc hc : ℕ) : ℕ∞) := by
  rw [← timeBound_iff_wpFold_charge, time_mapRoundsT]
  have := (timeBound_iff_wpFold_charge A T).2 hT
  omega

/-- A classical query in front of branches whose images have charge folds at most `T` has an
image of charge fold at most `2 + T`. -/
theorem wpFold_toFreeMT_queryOneT_le [NeZero n] {W Q : ℕ} (x : Fin m)
    (B : Fin n → ℕ × QAdvMRGenT m n W Q 0 c a) {T : ℕ}
    (h : ∀ t, FreeM.wpFold (OpSpec.charge fun b =>
        ((CircOp.tickCost (B t).2.S.weight b : ℕ) : ℕ∞)) (stepToFreeMT (B t)) (fun _ => 0) ≤ T) :
    FreeM.wpFold (OpSpec.charge fun b =>
        ((CircOp.tickCost (queryOneT x B).S.weight b : ℕ) : ℕ∞)) (toFreeMT (queryOneT x B))
      (fun _ => 0) ≤ ((2 + T : ℕ) : ℕ∞) := by
  rw [← timeBound_iff_wpFold_charge]
  exact time_queryOneT_le x B fun t => (stepTimeBound_iff_wpFold_charge (B t) T).2 (h t)

/-- The classical prefix in front of adversaries whose images have charge folds at most `T` has
an image of charge fold at most the costs of the query points, two units per query and `T`. -/
theorem wpFold_stepToFreeMT_classicalPrefixHatT_le [NeZero n] (L : ℕ) (x : Fin L → Fin m)
    (xc : Fin L → ℕ) (A : (Fin L → Fin n) × (Fin L → ℕ) → ℕ × QAdvMRGenT m n w q 0 c a)
    {T : ℕ}
    (h : ∀ t, FreeM.wpFold (OpSpec.charge fun b =>
        ((CircOp.tickCost (A t).2.S.weight b : ℕ) : ℕ∞)) (stepToFreeMT (A t)) (fun _ => 0) ≤ T) :
    FreeM.wpFold (OpSpec.charge fun b =>
        ((CircOp.tickCost (classicalPrefixHatT L x xc A).2.S.weight b : ℕ) : ℕ∞))
      (stepToFreeMT (classicalPrefixHatT L x xc A)) (fun _ => 0) ≤
      ((∑ i, xc i + 2 * L + T : ℕ) : ℕ∞) := by
  rw [← stepTimeBound_iff_wpFold_charge]
  exact stepTimeBound_classicalPrefixHatT L x xc A fun t =>
    (stepTimeBound_iff_wpFold_charge (A t) T).2 (h t)

end QAdvMRGenT

/-! ## The tree kind -/

open CatCrypt.Tactics.DeriveTimed in
/-- General multi-round QROM adversaries `QAdvMRGen m n w q k c a`: the combinators `castGen`,
`reRound`, `mapRounds`, `queryOne` and `classicalPrefix`. -/
meta def qAdvMRGenKind : TreeKind where
  noun := "general multi-round quantum adversary"
  tree := ``CatCrypt.Quantum.QROM.QAdvMRGen
  nParams := 7
  timed := ``CatCrypt.Quantum.QROM.QAdvMRGenT
  erase := ``CatCrypt.Quantum.QROM.QAdvMRGenT.erase
  delay := ``CatCrypt.Quantum.QROM.QAdvMRGenT.delay
  nodes := #[]
  combinators := #[
    ⟨``CatCrypt.Quantum.QROM.castGen, ``CatCrypt.Quantum.QROM.QAdvMRGenT.castGenT,
      #[.keep, .keep, .tree], false⟩,
    ⟨``CatCrypt.Quantum.QROM.reRound, ``CatCrypt.Quantum.QROM.QAdvMRGenT.reRoundT,
      #[.keep, .keep, .tree], false⟩,
    ⟨``CatCrypt.Quantum.QROM.mapRounds, ``CatCrypt.Quantum.QROM.QAdvMRGenT.mapRoundsT,
      #[.perCall 0 1, .perCall 0 2, .tree], false⟩,
    ⟨``CatCrypt.Quantum.QROM.queryOne, ``CatCrypt.Quantum.QROM.QAdvMRGenT.queryOneT,
      #[.data, .pairFn 1], false⟩,
    ⟨``CatCrypt.Quantum.QROM.classicalPrefix,
      ``CatCrypt.Quantum.QROM.QAdvMRGenT.classicalPrefixHatT,
      #[.keep, .perCall 0 1, .pairFn 1], true⟩]
  eraseLemmas := #[``CatCrypt.Quantum.QROM.QAdvMRGenT.delay,
    ``CatCrypt.Quantum.QROM.QAdvMRGenT.erase_castGenT,
    ``CatCrypt.Quantum.QROM.QAdvMRGenT.erase_reRoundT,
    ``CatCrypt.Quantum.QROM.QAdvMRGenT.erase_mapRoundsT,
    ``CatCrypt.Quantum.QROM.QAdvMRGenT.erase_queryOneT,
    ``CatCrypt.Quantum.QROM.QAdvMRGenT.erase_classicalPrefixHatT,
    ``CatCrypt.Quantum.QROM.QAdvMRGenT.erase_snd_ite,
    ``CatCrypt.Quantum.QROM.QAdvMRGenT.erase_snd_dite]
  hatLemmas := #[``Prod.mk.eta, ``CatCrypt.Tactics.DeriveTimed.fst_ite,
    ``CatCrypt.Tactics.DeriveTimed.snd_ite, ``CatCrypt.Tactics.DeriveTimed.ite_prod_mk,
    ``CatCrypt.Quantum.QROM.QAdvMRGenT.erase_ite]
  stepTimeBound := some ``CatCrypt.Quantum.QROM.QAdvMRGenT.StepTimeBound

end CatCrypt.Quantum.QROM

open CatCrypt.Tactics.TimeFold in
/-- The record of costed general multi-round adversaries for the fold rule: the images in
`CircSigT`, the charge `CircOp.tickCost` of the weight of the gate set, every answer allowed,
and the laws of the five combinators. -/
meta def CatCrypt.Quantum.QROM.QAdvMRGenT.qAdvMRGenFold : FoldKind where
  timed := ``CatCrypt.Quantum.QROM.QAdvMRGenT
  sig := ``CatCrypt.Quantum.QROM.CircSigT
  charge := ``CatCrypt.Quantum.QROM.CircOp.tickCost
  toFreeMT := ``CatCrypt.Quantum.QROM.QAdvMRGenT.toFreeMT
  stepToFreeMT := ``CatCrypt.Quantum.QROM.QAdvMRGenT.stepToFreeMT
  timeBoundIff := ``CatCrypt.Quantum.QROM.QAdvMRGenT.timeBound_iff_wpFold_charge
  stepTimeBoundIff := ``CatCrypt.Quantum.QROM.QAdvMRGenT.stepTimeBound_iff_wpFold_charge
  stepFold := some ``CatCrypt.Quantum.QROM.QAdvMRGenT.wpFold_chargeUnder_stepToFreeMT
  laws := #[``CatCrypt.Quantum.QROM.QAdvMRGenT.wpFold_toFreeMT_castGenT_le,
    ``CatCrypt.Quantum.QROM.QAdvMRGenT.wpFold_toFreeMT_reRoundT_le,
    ``CatCrypt.Quantum.QROM.QAdvMRGenT.wpFold_toFreeMT_mapRoundsT_le,
    ``CatCrypt.Quantum.QROM.QAdvMRGenT.wpFold_toFreeMT_queryOneT_le,
    ``CatCrypt.Quantum.QROM.QAdvMRGenT.wpFold_stepToFreeMT_classicalPrefixHatT_le]

end

end

register_tree_kind CatCrypt.Quantum.QROM.qAdvMRGenKind

register_time_fold CatCrypt.Quantum.QROM.QAdvMRGenT.qAdvMRGenFold
