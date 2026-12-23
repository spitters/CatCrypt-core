/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QPullbackCost

/-!
# Costed quantum computations and environments over an instrument basis

The time bound `ProgE.Bound Costed.weight` of a costed quantum computation `QTreeT R α` charges
one unit for every operation, whatever the subinstrument. An instrument basis `B : InstrBasis R`
fixes the operations a costed computation may apply (`B.mem`) and their weights (`B.weight`),
each at least one unit. The bound over the basis, `QTreeT.BoundIn B x t P`, holds when every
operation of `x` is in the basis (`ProgE.OpsIn`) and every path costs at most `t` at the weights
of the basis. A bound over a basis is a bound at weight one per operation
(`QTreeT.BoundIn.bound`); at the basis of all operations at weight one the two bounds agree
(`QTreeT.boundIn_unit_iff`).

The two conditions combine into one bound: a program has all operations in `P` and costs at most
`t` at the weight `w` exactly when it costs at most `t` at the weight that charges `T + 1` for an
operation outside `P`, for any `T ≥ t` (`ProgE.opsIn_and_bound_iff`). Sequencing and the costed
loop step are bounded through this form by the lemmas stated for an arbitrary weight. A placement
along `e : A × C ≃ A'` maps the basis `B` into `B'` when it maps each operation of `B` to an
operation of `B'` of no larger weight (`InstrBasis.Places`); placement then keeps bounds over the
bases (`QTreeT.BoundIn.place`).

An environment with memory `K` has time `(n, o, q)` over a basis `B` of its joint register
(`QEnvTimeBoundIn B Z ZT n o q`) when each activation of its costed form is bounded over `B`; this
is a time in the sense of `QEnvTimeBound` (`QEnvTimeBoundIn.envTimeBound`). A family of bases,
one for each memory register (`QEnvBasis d`), gives realization against the environments of a
time over the bases (`QRealizesQBTimeIn`); a realization against the environments of a time is
one over every family of bases (`QRealizesQBTime.realizesIn`), and at the family of the bases of
all operations at weight one the two agree (`qRealizesQBTimeIn_unit_iff`).

Absorbing a simulator bounded over a basis `BM` of its register into an environment bounded over
`B K` gives an environment bounded over `B (K × M)` when the placements map `B K` and `BM` into
`B (K × M)` (`QSimQ.absorb_timeBoundIn`). A costed pullback carries bounds over bases when its
costed reduction does (`QCostedPullbackQ.BasisBound`); the costed pullback law then holds over
the bases, basis bounds compose, absorption and the two cascade contexts carry basis bounds, and
the composition theorem of the quantum cascade holds with the time of both reduced environments
over the bases (`QRealizesQB.cascade_timedIn`).

The bounds over a basis count operations and ticks. Classical control is not charged: an
arbitrary function of the outcome code of an operation, as the continuation of a costed
computation, costs nothing.

Search words: instrument basis, gate set of instruments, costed quantum computation, time bound
over a basis, weight of an operation, placement, costed simulator, loop simulator, quantum time
certificate, costed pullback, quantum cascade, simulator absorption.

## Main definitions

* `ProgE.OpsIn` — every operation of a program satisfies a predicate
* `InstrBasis`, `InstrBasis.cweight`, `InstrBasis.cmem`, `InstrBasis.unit`,
  `InstrBasis.framed`, `InstrBasis.Places`
* `QTreeT.BoundIn`, `QInstrT.StepTimeBoundIn` — time bounds over a basis
* `QSim.Timed.TimeBoundIn`, `QSimQ.Timed.TimeBoundIn` — costed simulators over a basis
* `QStratQ.Timed.TimeBoundIn`, `QSys.Timed.TimeBoundIn`, `QEnvTimeBoundIn` — activation times
  and the time of an environment over a basis
* `QEnvBasis`, `QRealizesQBTimeIn` — realization against time-bounded environments over bases
* `QCostedPullbackQ.BasisBound` — a costed pullback carries bounds over bases

## Main results

* `ProgE.opsIn_and_bound_iff` — operations in `P` and a bound at `w` are one bound
* `QTreeT.BoundIn.bound`, `QInstrT.StepTimeBoundIn.stepTimeBound`,
  `QEnvTimeBoundIn.envTimeBound` — new implies old
* `QRealizesQBTime.realizesIn` — old implies new for realization
* `QTreeT.boundIn_unit_iff`, `qEnvTimeBoundIn_unit_iff`, `qRealizesQBTimeIn_unit_iff` — the two
  agree at the basis of all operations at weight one
* `QTreeT.BoundIn.opE`, `QTreeT.boundIn_opE`, `QTreeT.not_boundIn_opE_empty` — a costed
  operation is bounded over a basis exactly when its coded subinstrument is in the basis
* `QTreeT.BoundIn.bind`, `QTreeT.BoundIn.place`, `QInstrT.stepTimeBoundIn_delay_bind` —
  sequencing and placement
* `QPartyProg.loopQSim.timeBoundIn_timed`, `QPartyProg.loopQSimQ.timeBoundIn_timed` — the costed
  loop simulators over a basis
* `QSimQ.absorb_timeBoundIn` — the time of absorption over bases, `n + a + 2` and `b + o + 2`
* `QCostedPullbackQ.pull_envTimeBoundIn`, `QCostedPullbackQ.realizes_mapIn`,
  `QCostedPullbackQ.realizesTimeIn_map` — the costed pullback law over bases
* `QCostedPullbackQ.basisBound_comp`, `QCostedPullbackQ.realizes_twoHoleIn`
* `QSimQ.toQCostedPullbackQ_basisBound`, `QSimQ.toQCostedPullbackQL_basisBound`,
  `QSys.cascadeLeft.toCosted_basisBound`, `QSys.cascadeRight.toCosted_basisBound`
* `QRealizesQB.cascade_timedIn` — the quantum cascade with the time of both reduced
  environments over the bases
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Party

namespace ProgE

variable {Op Op' E O α β : Type}

/-- Every operation of the program satisfies `P`. -/
def OpsIn (P : Op → Prop) : ProgE Op E O α → Prop
  | .ret _ => True
  | .recv k => ∀ e, OpsIn P (k e)
  | .send _ p => OpsIn P p
  | .opN q k => P q ∧ ∀ n, OpsIn P (k n)
  | .fail => True

open Classical in
/-- The weight `w` on the operations of `P` and `T + 1` on the other operations. -/
noncomputable def weightIn (P : Op → Prop) (w : Op → ℕ) (T : ℕ) (q : Op) : ℕ :=
  if P q then w q else T + 1

/-- **Operations in `P` and a bound at `w` are one bound.** For `t ≤ T`, a program has all its
operations in `P` and costs at most `t` at the weight `w` exactly when it costs at most `t` at the
weight `weightIn P w T`. -/
theorem opsIn_and_bound_iff {P : Op → Prop} {w : Op → ℕ} {T : ℕ} {p : ProgE Op E O α} {t : ℕ}
    {Q : α → Prop} (ht : t ≤ T) :
    OpsIn P p ∧ Bound w p t Q ↔ Bound (weightIn P w T) p t Q := by
  induction p generalizing t with
  | ret a => simp only [OpsIn, Bound, true_and]
  | recv k ih =>
    simp only [OpsIn, Bound]
    exact ⟨fun h => ⟨h.2.1, fun e => (ih e (by omega)).1 ⟨h.1 e, h.2.2 e⟩⟩,
      fun h => ⟨fun e => ((ih e (by omega)).2 (h.2 e)).1, h.1,
        fun e => ((ih e (by omega)).2 (h.2 e)).2⟩⟩
  | send o p ih =>
    simp only [OpsIn, Bound]
    exact ⟨fun h => ⟨h.2.1, (ih (by omega)).1 ⟨h.1, h.2.2⟩⟩,
      fun h => ⟨((ih (by omega)).2 h.2).1, h.1, ((ih (by omega)).2 h.2).2⟩⟩
  | opN q k ih =>
    simp only [OpsIn, Bound]
    constructor
    · rintro ⟨⟨hq, hk⟩, h1, h2⟩
      have hw : weightIn P w T q = w q := by simp [weightIn, hq]
      rw [hw]
      exact ⟨h1, fun n => (ih n (by omega)).1 ⟨hk n, h2 n⟩⟩
    · rintro ⟨h1, h2⟩
      have hq : P q := by
        by_contra hq
        have hw : weightIn P w T q = T + 1 := by simp [weightIn, hq]
        omega
      have hw : weightIn P w T q = w q := by simp [weightIn, hq]
      rw [hw] at h1 h2
      exact ⟨⟨hq, fun n => ((ih n (by omega)).2 (h2 n)).1⟩, h1,
        fun n => ((ih n (by omega)).2 (h2 n)).2⟩
  | fail => simp only [OpsIn, Bound, and_self]

/-- Operations in `P` and a bound at `w` give the bound at `weightIn P w T` for every `T ≥ t`. -/
theorem Bound.weightIn_of_opsIn {P : Op → Prop} {w : Op → ℕ} {T : ℕ} {p : ProgE Op E O α}
    {t : ℕ} {Q : α → Prop} (ht : t ≤ T) (hP : OpsIn P p) (h : Bound w p t Q) :
    Bound (weightIn P w T) p t Q :=
  (opsIn_and_bound_iff ht).1 ⟨hP, h⟩

/-- Operations in `P` and bounds at `w` compose along `bind`. -/
theorem opsIn_bound_bind {P : Op → Prop} {w : Op → ℕ} {p : ProgE Op E O α}
    {f : α → ProgE Op E O β} {t u : ℕ} {Q : β → Prop}
    (h : OpsIn P p ∧ Bound w p t fun a => OpsIn P (f a) ∧ Bound w (f a) u Q) :
    OpsIn P (p.bind f) ∧ Bound w (p.bind f) (t + u) Q := by
  refine (opsIn_and_bound_iff (T := t + u) le_rfl).2 (Bound.bind ?_)
  exact ((opsIn_and_bound_iff (by omega)).1 h).mono le_rfl fun a ha =>
    (opsIn_and_bound_iff (by omega)).1 ha

/-- Operations in `P` are kept by `bind`. -/
theorem OpsIn.bind {P : Op → Prop} {p : ProgE Op E O α} {f : α → ProgE Op E O β}
    (hp : OpsIn P p) (hf : ∀ a, OpsIn P (f a)) : OpsIn P (p.bind f) := by
  induction p with
  | ret a => exact hf a
  | recv k ih => exact fun e => ih e (hp e)
  | send o p ih => exact ih hp
  | opN q k ih => exact ⟨hp.1, fun n => ih n (hp.2 n)⟩
  | fail => trivial

/-- The operations of a mapped program are the images of its operations. -/
theorem opsIn_mapOp (P : Op' → Prop) (f : Op → Op') (p : ProgE Op E O α) :
    OpsIn P (mapOp f p) ↔ OpsIn (fun q => P (f q)) p := by
  induction p with
  | ret a => exact Iff.rfl
  | recv k ih => simp only [mapOp, OpsIn, ih]
  | send o p ih => simp only [mapOp, OpsIn, ih]
  | opN q k ih => simp only [mapOp, OpsIn, ih]
  | fail => exact Iff.rfl

/-- `OpsIn` is monotone in the predicate. -/
theorem OpsIn.mono {P P' : Op → Prop} (hP : ∀ q, P q → P' q) {p : ProgE Op E O α}
    (h : OpsIn P p) : OpsIn P' p := by
  induction p with
  | ret a => trivial
  | recv k ih => exact fun e => ih e (h e)
  | send o p ih => exact ih h
  | opN q k ih => exact ⟨hP q h.1, fun n => ih n (h.2 n)⟩
  | fail => trivial

/-- Every program has all its operations in the predicate that always holds. -/
theorem opsIn_true (p : ProgE Op E O α) : OpsIn (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | recv k ih => exact ih
  | send o p ih => exact ih
  | opN q k ih => exact ⟨trivial, ih⟩
  | fail => trivial

/-- A bound at a weight is a bound at every weight smaller on the operations of the program. -/
theorem Bound.mono_weight_opsIn {P : Op → Prop} {w w' : Op → ℕ} (hw : ∀ q, P q → w' q ≤ w q)
    {p : ProgE Op E O α} {t : ℕ} {Q : α → Prop} (hP : OpsIn P p) (h : Bound w p t Q) :
    Bound w' p t Q := by
  induction p generalizing t with
  | ret a => exact h
  | recv k ih => exact ⟨h.1, fun e => ih e (hP e) (h.2 e)⟩
  | send o p ih => exact ⟨h.1, ih hP h.2⟩
  | opN q k ih =>
    have := hw q hP.1
    exact ⟨le_trans this h.1, fun n => (ih n (hP.2 n) (h.2 n)).mono (by omega) fun _ => id⟩
  | fail => trivial

end ProgE

end CatCrypt.Crypto.Party

namespace CatCrypt.Quantum.ReactiveUC

open _root_.Quantum CatCrypt.Crypto.Party

/-- An instrument basis of the register `R`: the operations a costed computation may apply,
each with a weight of at least one unit. -/
structure InstrBasis (R : Type) [Fintype R] where
  /-- The operations of the basis. -/
  mem : SubInstrument R R ℕ → Prop
  /-- The weight of an operation. -/
  weight : SubInstrument R R ℕ → ℕ
  /-- An operation of the basis weighs at least one unit. -/
  pos : ∀ q, mem q → 1 ≤ weight q

namespace InstrBasis

variable {R : Type} [Fintype R]

/-- The weight of a costed operation over the basis: the weight of an operation, `c` for a
tick. -/
def cweight (B : InstrBasis R) : Costed (SubInstrument R R ℕ) → ℕ
  | .op q => B.weight q
  | .tick c => c

/-- A costed operation is over the basis: an operation of the basis, or a tick. -/
def cmem (B : InstrBasis R) : Costed (SubInstrument R R ℕ) → Prop
  | .op q => B.mem q
  | .tick _ => True

/-- The basis of all operations at weight one. -/
def unit (R : Type) [Fintype R] : InstrBasis R where
  mem _ := True
  weight _ := 1
  pos _ _ := le_rfl

/-- The basis of the operations `relabel e (q₀.frame C)` on a tensor factor `A` of dimension at
most `D`, along a factorization `e : A × C ≃ R` allowed by `fact`, each at the price `price`. -/
def framed (fact : (A C : Type) → [Fintype A] → [Fintype C] → (A × C ≃ R) → Prop) (D price : ℕ)
    (hp : 1 ≤ price) : InstrBasis R where
  mem q := ∃ (A C : Type) (_ : Fintype A) (_ : Fintype C) (e : A × C ≃ R)
    (q₀ : SubInstrument A A ℕ), fact A C e ∧ Fintype.card A ≤ D ∧ q = relabel e (q₀.frame C)
  weight _ := price
  pos _ _ := hp

/-- The placement along `e : A × C ≃ A'` maps the basis `B` into `B'`: each operation of `B`,
framed by `C` and relabelled along `e`, is an operation of `B'` of no larger weight. -/
def Places {A A' : Type} [Fintype A] [Fintype A'] (B : InstrBasis A) (C : Type) [Fintype C]
    (e : A × C ≃ A') (B' : InstrBasis A') : Prop :=
  ∀ q, B.mem q → B'.mem (relabel e (q.frame C)) ∧ B'.weight (relabel e (q.frame C)) ≤ B.weight q

/-- The weight of a costed operation over the basis of all operations at weight one is its
weight. -/
@[simp] theorem cweight_unit : (unit R).cweight = Costed.weight := by
  funext q
  cases q <;> rfl

/-- Over a basis that contains every operation, every program has its operations in the basis. -/
theorem opsIn_of_forall_mem {B : InstrBasis R} (hB : ∀ q, B.mem q) {E O α : Type}
    (p : ProgE (Costed (SubInstrument R R ℕ)) E O α) : ProgE.OpsIn B.cmem p :=
  (ProgE.opsIn_true p).mono fun q _ => by
    cases q with
    | op q => exact hB q
    | tick c => trivial

end InstrBasis

variable {R : Type} [Fintype R] {α β : Type}

/-- **The time bound of a costed quantum computation over a basis.** Every operation is in the
basis, and every path costs at most `t` at the weights of the basis. -/
def QTreeT.BoundIn (B : InstrBasis R) (x : QTreeT R α) (t : ℕ) (P : α → Prop) : Prop :=
  ProgE.OpsIn B.cmem x ∧ ProgE.Bound B.cweight x t P

namespace QTreeT

/-- A bound over a basis is a bound at weight one per operation. -/
theorem BoundIn.bound {B : InstrBasis R} {x : QTreeT R α} {t : ℕ} {P : α → Prop}
    (h : BoundIn B x t P) : ProgE.Bound Costed.weight x t P :=
  ProgE.Bound.mono_weight_opsIn (P := B.cmem) (fun q hq => by
    cases q with
    | op q => exact B.pos q hq
    | tick c => exact le_rfl) h.1 h.2

/-- Over the basis of all operations at weight one, a bound over the basis is a bound at weight
one per operation. -/
theorem boundIn_unit_iff {x : QTreeT R α} {t : ℕ} {P : α → Prop} :
    BoundIn (InstrBasis.unit R) x t P ↔ ProgE.Bound Costed.weight x t P := by
  refine ⟨BoundIn.bound, fun h => ⟨?_, by rw [InstrBasis.cweight_unit]; exact h⟩⟩
  refine (ProgE.opsIn_true x).mono fun q _ => ?_
  cases q <;> trivial

/-- A bound over a basis holds at every larger time and every weaker predicate. -/
theorem BoundIn.mono {B : InstrBasis R} {x : QTreeT R α} {t t' : ℕ} {P P' : α → Prop}
    (h : BoundIn B x t P) (ht : t ≤ t') (hP : ∀ a, P a → P' a) : BoundIn B x t' P' :=
  ⟨h.1, h.2.mono ht hP⟩

/-- A return is bounded over every basis at time `0`. -/
theorem boundIn_ret (B : InstrBasis R) {a : α} {P : α → Prop} (h : P a) :
    BoundIn B (.ret a : QTreeT R α) 0 P :=
  ⟨trivial, h⟩

/-- A tick of `c` in front of a computation bounded over a basis by `t` is bounded by `c + t`. -/
theorem boundIn_tick {B : InstrBasis R} (c : ℕ) {x : QTreeT R α} {t : ℕ} {P : α → Prop}
    (h : BoundIn B x t P) : BoundIn B (ProgE.tick c x) (c + t) P :=
  ⟨⟨trivial, fun _ => h.1⟩, ⟨Nat.le_add_right c t, fun _ => by
    change ProgE.Bound B.cweight x (c + t - c) P
    rw [Nat.add_sub_cancel_left]
    exact h.2⟩⟩

/-- **Sequencing over a basis.** -/
theorem BoundIn.bind {B : InstrBasis R} {x : QTreeT R α} {f : α → QTreeT R β} {t u : ℕ}
    {P : β → Prop} (h : BoundIn B x t fun a => BoundIn B (f a) u P) :
    BoundIn B (x.bind f) (t + u) P :=
  ProgE.opsIn_bound_bind h

/-- **The costed operation over a basis.** If the costed operation of `q` is bounded over the
basis `B`, its coded subinstrument is in `B` and weighs at most the bound. -/
theorem BoundIn.opE {B : InstrBasis R} [Countable β] (q : SubInstrument R R β) {t : ℕ}
    {P : β → Prop} (h : BoundIn B (QTreeT.opE q) t P) :
    letI := Encodable.ofCountable β
    B.mem (q.map Encodable.encode) ∧ B.weight (q.map Encodable.encode) ≤ t := by
  obtain ⟨hm, hb⟩ := h
  exact ⟨hm.1, hb.1⟩

/-- A costed operation whose coded subinstrument is in the basis costs its weight. -/
theorem boundIn_opE {B : InstrBasis R} [Countable β] (q : SubInstrument R R β)
    (hq : letI := Encodable.ofCountable β; B.mem (q.map Encodable.encode)) :
    letI := Encodable.ofCountable β
    BoundIn B (QTreeT.opE q) (B.weight (q.map Encodable.encode)) fun _ => True := by
  refine ⟨⟨hq, fun n => ?_⟩, ⟨le_rfl, fun n => ?_⟩⟩
  · dsimp only
    split <;> trivial
  · dsimp only
    split <;> trivial

/-- At the empty basis no costed operation is bounded. -/
theorem not_boundIn_opE_empty [Countable β] (q : SubInstrument R R β) (t : ℕ) (P : β → Prop) :
    ¬ BoundIn ⟨fun _ => False, fun _ => 1, fun _ h => h.elim⟩ (QTreeT.opE q) t P :=
  fun h => (BoundIn.opE q h).1

end QTreeT

/-- **Placement keeps a bound over a basis** when it maps the basis into the target basis. -/
theorem QTreeT.BoundIn.place {A A' : Type} [Fintype A] [Fintype A'] (C : Type) [Fintype C]
    (e : A × C ≃ A') {B : InstrBasis A} {B' : InstrBasis A'} (hB : B.Places C e B')
    (x : QInstrT A α fun _ => A) {t : ℕ} {P : α → Prop} (h : QTreeT.BoundIn B x.toTree t P) :
    QTreeT.BoundIn B' (QInstrT.place C e x).toTree t P := by
  refine ⟨(ProgE.opsIn_mapOp _ _ _).2 (h.1.mono fun q hq => ?_), ?_⟩
  · cases q with
    | op q => exact (hB q hq).1
    | tick c => trivial
  · refine (ProgE.bound_mapOp _ _ _ _ _).2 (ProgE.Bound.mono_weight_opsIn (P := B.cmem)
      (fun q hq => ?_) h.1 h.2)
    cases q with
    | op q => exact (hB q hq).2
    | tick c => exact le_rfl

namespace QInstrT

variable {A : Type} [Fintype A]

/-- The step time bound of a costed instrument over a basis: the step cost followed by the
costed computation, bounded over the basis. -/
def StepTimeBoundIn {B' : α → Type} [∀ a, Fintype (B' a)] (B : InstrBasis A)
    (x : ℕ × QInstrT A α B') (n : ℕ) : Prop :=
  x.1 ≤ n ∧ QTreeT.BoundIn B x.2.toTree (n - x.1) fun _ => True

/-- A step time bound over a basis is a step time bound. -/
theorem StepTimeBoundIn.stepTimeBound {B' : α → Type} [∀ a, Fintype (B' a)] {B : InstrBasis A}
    {x : ℕ × QInstrT A α B'} {n : ℕ} (h : StepTimeBoundIn B x n) : StepTimeBound x n :=
  ⟨h.1, h.2.bound⟩

/-- Over the basis of all operations at weight one a step time bound over the basis is a step
time bound. -/
theorem stepTimeBoundIn_unit_iff {B' : α → Type} [∀ a, Fintype (B' a)]
    {x : ℕ × QInstrT A α B'} {n : ℕ} :
    StepTimeBoundIn (InstrBasis.unit A) x n ↔ StepTimeBound x n :=
  and_congr_right fun _ => QTreeT.boundIn_unit_iff

/-- A step time bound over a basis holds at every larger time. -/
theorem StepTimeBoundIn.mono {B' : α → Type} [∀ a, Fintype (B' a)] {B : InstrBasis A}
    {x : ℕ × QInstrT A α B'} {n n' : ℕ} (h : StepTimeBoundIn B x n) (hn : n ≤ n') :
    StepTimeBoundIn B x n' :=
  ⟨h.1.trans hn, h.2.mono (by omega) fun _ h => h⟩

/-- A return, with step cost `0`, takes time `0` over every basis. -/
theorem stepTimeBoundIn_ret (B : InstrBasis A) (B' : α → Type) [∀ a, Fintype (B' a)] (a : α) :
    StepTimeBoundIn B (0, ret A α B' a) 0 :=
  ⟨le_rfl, trivial, trivial⟩

/-- **Sequencing over a basis.** The step cost `c` followed by `x` of time at most `t` over `B`
and then by step-prefixed costed instruments `f a` of time at most `u` over `B` takes time at most
`c + t + u` over `B`. -/
theorem stepTimeBoundIn_delay_bind (B : InstrBasis A) (c : ℕ) (x : QInstrT A α fun _ => A)
    (f : α → ℕ × QInstrT A β fun _ => A) {t u : ℕ}
    (hx : QTreeT.BoundIn B x.toTree t fun _ => True) (hf : ∀ a, StepTimeBoundIn B (f a) u) :
    StepTimeBoundIn B (delay c (bind x f)) (c + t + u) := by
  refine ⟨by simp only [delay, bind]; omega, ?_⟩
  have hb := QTreeT.BoundIn.bind (u := u) (P := fun _ => True) (x := x.toTree)
    (f := fun a => ProgE.tick (f a).1 (f a).2.toTree)
    (hx.mono le_rfl fun a _ => ⟨⟨trivial, fun _ => (hf a).2.1⟩, ⟨(hf a).1, fun _ => (hf a).2.2⟩⟩)
  simp only [delay, bind]
  exact hb.mono (by omega) fun _ h => h

/-- Placement on the left keeps a bound over the bases that it maps into each other. -/
theorem boundIn_placeLeft {d : ℕ} (B C : Type) [iB : Fintype B] [iC : Fintype C] (α : Type)
    {BB : InstrBasis (Fin d × B)} {BC : InstrBasis (Fin d × (B × C))}
    (hB : BB.Places C (Equiv.prodAssoc (Fin d) B C) BC)
    (w : QInstrT (Fin d × B) α fun _ => Fin d × B) {t : ℕ} {P : α → Prop}
    (h : QTreeT.BoundIn BB w.toTree t P) :
    QTreeT.BoundIn BC (placeLeft B C iB iC α w).toTree t P :=
  QTreeT.BoundIn.place _ _ hB _ h

/-- Placement on the right keeps a bound over the bases that it maps into each other. -/
theorem boundIn_placeRight {d : ℕ} (B C : Type) [iB : Fintype B] [iC : Fintype C] (α : Type)
    {BC : InstrBasis (Fin d × C)} {BBC : InstrBasis (Fin d × (B × C))}
    (hB : BC.Places B (placeR (Fin d) B C) BBC)
    (s : QInstrT (Fin d × C) α fun _ => Fin d × C) {t : ℕ} {P : α → Prop}
    (h : QTreeT.BoundIn BC s.toTree t P) :
    QTreeT.BoundIn BBC (placeRight B C iB iC α s).toTree t P :=
  QTreeT.BoundIn.place _ _ hB _ h

end QInstrT

/-! ## Costed simulators over a basis -/

/-- The time bound of a costed simulator over the basis `B` of the environment register, on the
states of the invariant `Inv`: as `QSim.Timed.TimeBound`, each step bounded over `B`. -/
def QSim.Timed.TimeBoundIn {σ E O EG OG : Type} {d : ℕ} (T : QSim.Timed σ E O EG OG d)
    (B : InstrBasis (Fin d)) (Inv : σ → Prop) (a b : ℕ) : Prop :=
  Inv T.init ∧
    (∀ s e, Inv s → QTreeT.BoundIn B (T.pre s e) a fun y => Inv y.1) ∧
    ∀ s o, Inv s → QTreeT.BoundIn B (T.post s o) b fun y => Inv y.1

/-- A time bound of a costed simulator over a basis is a time bound. -/
theorem QSim.Timed.TimeBoundIn.timeBound {σ E O EG OG : Type} {d : ℕ}
    {T : QSim.Timed σ E O EG OG d} {B : InstrBasis (Fin d)} {Inv : σ → Prop} {a b : ℕ}
    (h : T.TimeBoundIn B Inv a b) : T.TimeBound Inv a b :=
  ⟨h.1, fun s e hs => (h.2.1 s e hs).bound, fun s o hs => (h.2.2 s o hs).bound⟩

/-- The time bound of a costed simulator with a private register `M` over the basis `B` of the
joint register, on the states of the invariant `Inv`. -/
def QSimQ.Timed.TimeBoundIn {M : Type} [Fintype M] {σ E O EG OG : Type} {d : ℕ}
    (T : QSimQ.Timed M σ E O EG OG d) (B : InstrBasis (Fin d × M)) (Inv : σ → Prop) (a b : ℕ) :
    Prop :=
  Inv T.init ∧
    (∀ s e, Inv s → QTreeT.BoundIn B (T.pre s e) a fun y => Inv y.1) ∧
    ∀ s o, Inv s → QTreeT.BoundIn B (T.post s o) b fun y => Inv y.1

/-- A time bound of a costed simulator with a private register over a basis is a time bound. -/
theorem QSimQ.Timed.TimeBoundIn.timeBound {M : Type} [Fintype M] {σ E O EG OG : Type} {d : ℕ}
    {T : QSimQ.Timed M σ E O EG OG d} {B : InstrBasis (Fin d × M)} {Inv : σ → Prop} {a b : ℕ}
    (h : T.TimeBoundIn B Inv a b) : T.TimeBound Inv a b :=
  ⟨h.1, fun s e hs => (h.2.1 s e hs).bound, fun s o hs => (h.2.2 s o hs).bound⟩

end CatCrypt.Quantum.ReactiveUC

namespace CatCrypt.Crypto.Party.QPartyProg

open _root_.Quantum CatCrypt.Quantum.ReactiveUC

variable {R : Type} [Fintype R] {E O EG OG σ : Type} {d : ℕ}

/-- **Time of the costed step of a loop simulator over a basis.** When every iteration of the
body from a state of `Inv` has its operations in the basis `B`, costs at most `a` at its weights
and returns states of `Inv`, the step from such a residual is bounded over `B` by `2 * a` and
returns such residuals. -/
theorem loopSimStepT_timeIn {X Y Z : Type} {B : InstrBasis R}
    {bodyT : σ → ProgE (Costed (SubInstrument R R ℕ)) X (Y ⊕ Z) σ} {Inv : σ → Prop} {a : ℕ}
    (hbody : ∀ s, Inv s → ProgE.OpsIn B.cmem (bodyT s) ∧ ProgE.Bound B.cweight (bodyT s) a Inv)
    (p : ProgE (Costed (SubInstrument R R ℕ)) X (Y ⊕ Z) σ)
    (hp : ProgE.OpsIn B.cmem p ∧ ProgE.Bound B.cweight p a Inv) (x : X)
    (pick : Y ⊕ Z → Option O) :
    QTreeT.BoundIn B (loopSimStepT bodyT p x pick) (2 * a) fun y =>
      ProgE.OpsIn B.cmem y.1 ∧ ProgE.Bound B.cweight y.1 a Inv := by
  have h := loopSimStepT_time (w := ProgE.weightIn B.cmem B.cweight (2 * a))
    (fun s hs => (ProgE.opsIn_and_bound_iff (by omega)).1 (hbody s hs)) p
    ((ProgE.opsIn_and_bound_iff (by omega)).1 hp) x pick
  exact (ProgE.opsIn_and_bound_iff le_rfl).2
    (h.mono le_rfl fun y hy => (ProgE.opsIn_and_bound_iff (by omega)).2 hy)

/-- **Running time of the costed loop simulator over a basis.** When every iteration of the
body from a state of `Inv` has its operations in `B`, costs at most `a` at the weights of `B` and
returns states of `Inv`, and `s₀` satisfies `Inv`, each step is bounded over `B` by `2 * a`. -/
theorem loopQSim.timeBoundIn_timed {B : InstrBasis (Fin d)}
    {bodyT : σ → ProgE (Costed (SubInstrument (Fin d) (Fin d) ℕ)) (E ⊕ OG) (EG ⊕ O) σ}
    {s₀ : σ} {Inv : σ → Prop} {a : ℕ} (hs₀ : Inv s₀)
    (hbody : ∀ s, Inv s → ProgE.OpsIn B.cmem (bodyT s) ∧ ProgE.Bound B.cweight (bodyT s) a Inv) :
    (loopQSim.timed bodyT s₀).TimeBoundIn B
      (fun p => ProgE.OpsIn B.cmem p ∧ ProgE.Bound B.cweight p a Inv) (2 * a) (2 * a) :=
  ⟨⟨trivial, hs₀⟩, fun t e ht => loopSimStepT_timeIn hbody t ht (.inl e) _,
    fun t o ht => loopSimStepT_timeIn hbody t ht (.inr o) _⟩

/-- Running time of the costed loop simulator with a private register over a basis of the joint
register: each step is bounded over `B` by `2 * a`. -/
theorem loopQSimQ.timeBoundIn_timed {M : Type} [Fintype M] {B : InstrBasis (Fin d × M)}
    {bodyT : σ → ProgE (Costed (SubInstrument (Fin d × M) (Fin d × M) ℕ)) (E ⊕ OG) (EG ⊕ O) σ}
    {s₀ : σ} {m₀ : M} {Inv : σ → Prop} {a : ℕ} (hs₀ : Inv s₀)
    (hbody : ∀ s, Inv s → ProgE.OpsIn B.cmem (bodyT s) ∧ ProgE.Bound B.cweight (bodyT s) a Inv) :
    (loopQSimQ.timed bodyT s₀ m₀).TimeBoundIn B
      (fun p => ProgE.OpsIn B.cmem p ∧ ProgE.Bound B.cweight p a Inv) (2 * a) (2 * a) :=
  ⟨⟨trivial, hs₀⟩, fun t e ht => loopSimStepT_timeIn hbody t ht (.inl e) _,
    fun t o ht => loopSimStepT_timeIn hbody t ht (.inr o) _⟩

end CatCrypt.Crypto.Party.QPartyProg

namespace CatCrypt.Quantum.ReactiveUC

open _root_.Quantum CatCrypt.Crypto.Party
open CatCrypt.Crypto.UCTransport (QSysObj)
open scoped ENNReal

/-! ## Activation times over a basis -/

/-- The activation times of a costed environment over the basis `B` of its joint register: each
`next` activation is bounded over `B` by `n`, each `obs` activation by `o`. -/
def QStratQ.Timed.TimeBoundIn {K : Type} [Fintype K] {ζ E O : Type} {d : ℕ}
    (ZT : QStratQ.Timed K ζ E O d) (B : InstrBasis (Fin d × K)) (n o : ℕ) : Prop :=
  (∀ z, QInstrT.StepTimeBoundIn B (ZT.nextCost z, ZT.next z) n) ∧
    ∀ z g, QInstrT.StepTimeBoundIn B (ZT.obsCost z g, ZT.obs z g) o

/-- Activation times over a basis are activation times. -/
theorem QStratQ.Timed.TimeBoundIn.timeBound {K : Type} [Fintype K] {ζ E O : Type} {d : ℕ}
    {ZT : QStratQ.Timed K ζ E O d} {B : InstrBasis (Fin d × K)} {n o : ℕ}
    (h : ZT.TimeBoundIn B n o) : ZT.TimeBound n o :=
  ⟨fun z => (h.1 z).stepTimeBound, fun z g => (h.2 z g).stepTimeBound⟩

/-- Activation times over a basis hold at larger times. -/
theorem QStratQ.Timed.TimeBoundIn.mono {K : Type} [Fintype K] {ζ E O : Type} {d : ℕ}
    {ZT : QStratQ.Timed K ζ E O d} {B : InstrBasis (Fin d × K)} {n o n' o' : ℕ}
    (h : ZT.TimeBoundIn B n o) (hn : n ≤ n') (ho : o ≤ o') : ZT.TimeBoundIn B n' o' :=
  ⟨fun z => (h.1 z).mono hn, fun z g => (h.2 z g).mono ho⟩

/-- The activation time of a costed system over the basis `B` of its joint register. -/
def QSys.Timed.TimeBoundIn {H : Type} [Fintype H] {τ E O : Type} {d : ℕ}
    (XT : QSys.Timed H τ E O d) (B : InstrBasis (Fin d × H)) (s : ℕ) : Prop :=
  ∀ t e, QInstrT.StepTimeBoundIn B (XT.stepCost t e, XT.step t e) s

/-- An activation time over a basis is an activation time. -/
theorem QSys.Timed.TimeBoundIn.timeBound {H : Type} [Fintype H] {τ E O : Type} {d : ℕ}
    {XT : QSys.Timed H τ E O d} {B : InstrBasis (Fin d × H)} {s : ℕ}
    (h : XT.TimeBoundIn B s) : XT.TimeBound s :=
  fun t e => (h t e).stepTimeBound

/-- **The time of a quantum environment with memory over a basis.** The costed environment `ZT`
erases to `Z`, each activation is bounded over the basis `B` of the joint register, by `n` for
`next` and `o` for `obs`, and `Z` makes at most `q` activations. -/
structure QEnvTimeBoundIn {K : Type} [Fintype K] {ζ E O : Type} {d : ℕ}
    (B : InstrBasis (Fin d × K)) (Z : QStratQ K ζ E O d) (ZT : QStratQ.Timed K ζ E O d)
    (n o q : ℕ) : Prop where
  /-- The costed environment erases to `Z`. -/
  erases : ZT.Erases Z
  /-- The activation times over the basis. -/
  timeBoundIn : ZT.TimeBoundIn B n o
  /-- The number of activations. -/
  rounds_le : Z.rounds ≤ q

section EnvTime

variable {K : Type} [Fintype K] {ζ E O : Type} {d : ℕ}

/-- The time of an environment over a basis is its time at weight one per operation. -/
theorem QEnvTimeBoundIn.envTimeBound {B : InstrBasis (Fin d × K)} {Z : QStratQ K ζ E O d}
    {ZT : QStratQ.Timed K ζ E O d} {n o q : ℕ} (h : QEnvTimeBoundIn B Z ZT n o q) :
    QEnvTimeBound Z ZT n o q :=
  ⟨h.erases, h.timeBoundIn.timeBound, h.rounds_le⟩

/-- The time of an environment over a basis holds at larger times. -/
theorem QEnvTimeBoundIn.mono {B : InstrBasis (Fin d × K)} {Z : QStratQ K ζ E O d}
    {ZT : QStratQ.Timed K ζ E O d} {n o q n' o' q' : ℕ} (h : QEnvTimeBoundIn B Z ZT n o q)
    (hn : n ≤ n') (ho : o ≤ o') (hq : q ≤ q') : QEnvTimeBoundIn B Z ZT n' o' q' :=
  ⟨h.erases, h.timeBoundIn.mono hn ho, h.rounds_le.trans hq⟩

/-- Over the basis of all operations at weight one, the time over the basis is the time. -/
theorem qEnvTimeBoundIn_unit_iff {Z : QStratQ K ζ E O d} {ZT : QStratQ.Timed K ζ E O d}
    {n o q : ℕ} : QEnvTimeBoundIn (InstrBasis.unit _) Z ZT n o q ↔ QEnvTimeBound Z ZT n o q :=
  ⟨QEnvTimeBoundIn.envTimeBound, fun h => ⟨h.erases,
    ⟨fun z => QInstrT.stepTimeBoundIn_unit_iff.2 (h.timeBound.1 z),
      fun z g => QInstrT.stepTimeBoundIn_unit_iff.2 (h.timeBound.2 z g)⟩, h.rounds_le⟩⟩

end EnvTime

/-- A basis of the joint register `Fin d × K` for each memory register `K`. -/
abbrev QEnvBasis (d : ℕ) : Type 1 := (K : Type) → [Fintype K] → InstrBasis (Fin d × K)

/-- The family of the bases of all operations at weight one. -/
def QEnvBasis.unit (d : ℕ) : QEnvBasis d := fun K _ => InstrBasis.unit (Fin d × K)

/-! ## Realization against time-bounded environments over a basis -/

section RealizesIn

variable {H H' : Type} [Fintype H] [DecidableEq H] [Fintype H'] [DecidableEq H']
variable {τ υ E O : Type} {d : ℕ}

/-- `R` realizes `I` with the environment-dependent bound `b` against every quantum environment
with memory `K` of time `(n, o, q)` over the basis `B K`. -/
def QRealizesQBTimeIn (B : QEnvBasis d) (R : QSys H τ E O d) (I : QSys H' υ E O d) (n o q : ℕ)
    (b : (K : Type) → [Fintype K] → [DecidableEq K] → (ζ : Type) → QStratQ K ζ E O d → ℝ≥0∞) :
    Prop :=
  ∀ (K : Type) [Fintype K] [DecidableEq K] (ζ : Type) (Z : QStratQ K ζ E O d)
    (ZT : QStratQ.Timed K ζ E O d), QEnvTimeBoundIn (B K) Z ZT n o q →
      cpDist (qviewQ R Z) (qviewQ I Z) ≤ b K ζ Z

/-- **Old implies new.** A realization against the environments of a time is a realization
against the environments of that time over every family of bases. -/
theorem QRealizesQBTime.realizesIn (B : QEnvBasis d) {R : QSys H τ E O d} {I : QSys H' υ E O d}
    {n o q : ℕ}
    {b : (K : Type) → [Fintype K] → [DecidableEq K] → (ζ : Type) → QStratQ K ζ E O d → ℝ≥0∞}
    (h : QRealizesQBTime R I n o q b) : QRealizesQBTimeIn B R I n o q b :=
  fun K _ _ ζ Z ZT hZ => h K ζ Z ZT hZ.envTimeBound

/-- Over the family of the bases of all operations at weight one, realization over the bases
is realization against the environments of the time. -/
theorem qRealizesQBTimeIn_unit_iff {R : QSys H τ E O d} {I : QSys H' υ E O d} {n o q : ℕ}
    {b : (K : Type) → [Fintype K] → [DecidableEq K] → (ζ : Type) → QStratQ K ζ E O d → ℝ≥0∞} :
    QRealizesQBTimeIn (QEnvBasis.unit d) R I n o q b ↔ QRealizesQBTime R I n o q b :=
  ⟨fun h K _ _ ζ Z ZT hZ => h K ζ Z ZT (qEnvTimeBoundIn_unit_iff.2 hZ),
    QRealizesQBTime.realizesIn _⟩

/-- Realization over bases against the environments of time `(n', o', q')` is realization against
the environments of every smaller time. -/
theorem QRealizesQBTimeIn.mono {B : QEnvBasis d} {R : QSys H τ E O d} {I : QSys H' υ E O d}
    {n o q n' o' q' : ℕ}
    {b : (K : Type) → [Fintype K] → [DecidableEq K] → (ζ : Type) → QStratQ K ζ E O d → ℝ≥0∞}
    (h : QRealizesQBTimeIn B R I n' o' q' b) (hn : n ≤ n') (ho : o ≤ o') (hq : q ≤ q') :
    QRealizesQBTimeIn B R I n o q b :=
  fun K _ _ ζ Z ZT hT => h K ζ Z ZT (hT.mono hn ho hq)

end RealizesIn

/-! ## Absorption over bases -/

/-- **Time of absorption over bases.** The environment `Z` with the simulator absorbed, costed
by `ZT` with activations bounded over `BK` by `n` and `o` and by costed simulator steps bounded
over `BM` by `a` (`pre`) and `b` (`post`): when the placements map `BK` and `BM` into `B'`, each
`next` activation is bounded over `B'` by `n + a + 2` and each `obs` activation by `b + o + 2`. -/
theorem QSimQ.absorb_timeBoundIn {K : Type} [Fintype K] {ζ E O : Type} {d : ℕ}
    {M σ EG OG : Type} [Fintype M] (S : QSimQ M σ E O EG OG d) (Z : QStratQ K ζ E O d)
    {ZT : QStratQ.Timed K ζ E O d} (pre : σ → E → QInstrT (Fin d × M) (σ × EG) fun _ => Fin d × M)
    (preCost : σ → E → ℕ) (post : σ → OG → QInstrT (Fin d × M) (σ × O) fun _ => Fin d × M)
    (postCost : σ → OG → ℕ) {BK : InstrBasis (Fin d × K)} {BM : InstrBasis (Fin d × M)}
    {B' : InstrBasis (Fin d × (K × M))} (hL : BK.Places M (Equiv.prodAssoc (Fin d) K M) B')
    (hR : BM.Places K (placeR (Fin d) K M) B') {n o a b : ℕ} (hZ : ZT.TimeBoundIn BK n o)
    (hpre : ∀ s e, QInstrT.StepTimeBoundIn BM (preCost s e, pre s e) a)
    (hpost : ∀ s g, QInstrT.StepTimeBoundIn BM (postCost s g, post s g) b) :
    (QSimQ.absorb.timed S Z ZT.next ZT.nextCost pre preCost post postCost ZT.obs
      ZT.obsCost).TimeBoundIn B' (n + a + 2) (b + o + 2) := by
  refine ⟨fun c => ?_, fun c g => ?_⟩
  · change QInstrT.StepTimeBoundIn B' (QSimQ.absorb.next.tree.timed S Z ZT.next ZT.nextCost pre
      preCost post postCost ZT.obs ZT.obsCost c) _
    unfold QSimQ.absorb.next.tree.timed
    refine (QInstrT.stepTimeBoundIn_delay_bind _ _ _ _ (t := n - ZT.nextCost c.1) (u := 1 + a)
      (QInstrT.boundIn_placeLeft _ _ _ hL _ (hZ.1 c.1).2) fun x => ?_).mono
      (by have := (hZ.1 c.1).1; omega)
    exact (QInstrT.stepTimeBoundIn_delay_bind _ _ _ _ (t := a - preCost c.2 x.2)
      (QInstrT.boundIn_placeRight _ _ _ hR _ (hpre c.2 x.2).2) fun _ =>
        QInstrT.stepTimeBoundIn_ret _ _ _).mono (by have := (hpre c.2 x.2).1; omega)
  · change QInstrT.StepTimeBoundIn B' (QSimQ.absorb.obs.tree.timed S Z ZT.next ZT.nextCost pre
      preCost post postCost ZT.obs ZT.obsCost c g) _
    unfold QSimQ.absorb.obs.tree.timed
    refine (QInstrT.stepTimeBoundIn_delay_bind _ _ _ _ (t := b - postCost c.2 g) (u := 1 + o)
      (QInstrT.boundIn_placeRight _ _ _ hR _ (hpost c.2 g).2) fun x => ?_).mono
      (by have := (hpost c.2 g).1; omega)
    exact (QInstrT.stepTimeBoundIn_delay_bind _ _ _ _ (t := o - ZT.obsCost c.1 x.2)
      (QInstrT.boundIn_placeLeft _ _ _ hL _ (hZ.2 c.1 x.2).2) fun _ =>
        QInstrT.stepTimeBoundIn_ret _ _ _).mono (by have := (hZ.2 c.1 x.2).1; omega)

/-! ## Costed pullbacks over bases -/

namespace QCostedPullbackQ

variable {E O E₁ O₁ E₂ O₂ : Type} {d : ℕ}

/-- The costed pullback `F` carries bounds over the bases `B₁` of the reduced environments to
bounds over the bases `B`: the costed reduction of an environment with memory `K` whose
activations are bounded over `B₁ K` by `n` and `o` has activations bounded over `B (F.Mem K)` by
`n + F.nextC` and `o + F.obsC`. -/
def BasisBound (F : QCostedPullbackQ E O E₁ O₁ d) (B₁ B : QEnvBasis d) : Prop :=
  ∀ {K : Type} [Fintype K] [DecidableEq K] {ζ : Type} (Z : QStratQ K ζ E₁ O₁ d)
    (ZT : QStratQ.Timed K ζ E₁ O₁ d) {n o : ℕ}, ZT.TimeBoundIn (B₁ K) n o →
      (F.pullT Z ZT).TimeBoundIn (B (F.Mem K)) (n + F.nextC) (o + F.obsC)

/-- **Time of the reduced environment over bases.** If `Z` has time `(n, o, q)` over `B₁ K`, then
`F.pull Z` has time `(n + F.nextC, o + F.obsC, F.roundsMul * q + F.roundsAdd)` over
`B (F.Mem K)`. -/
theorem pull_envTimeBoundIn (F : QCostedPullbackQ E O E₁ O₁ d) {B₁ B : QEnvBasis d}
    (hF : F.BasisBound B₁ B) {K : Type} [Fintype K] [DecidableEq K] {ζ : Type}
    {Z : QStratQ K ζ E₁ O₁ d} {ZT : QStratQ.Timed K ζ E₁ O₁ d} {n o q : ℕ}
    (h : QEnvTimeBoundIn (B₁ K) Z ZT n o q) :
    QEnvTimeBoundIn (B (F.Mem K)) (F.pull Z) (F.pullT Z ZT) (n + F.nextC) (o + F.obsC)
      (F.roundsMul * q + F.roundsAdd) where
  erases := F.pullT_erases Z ZT h.erases
  timeBoundIn := hF Z ZT h.timeBoundIn
  rounds_le := (F.pull_rounds_le Z).trans (by gcongr; exact h.rounds_le)

/-- **Basis bounds compose.** -/
theorem basisBound_comp (F : QCostedPullbackQ E O E₁ O₁ d) (G : QCostedPullbackQ E₁ O₁ E₂ O₂ d)
    {B₂ B₁ B : QEnvBasis d} (hF : F.BasisBound B₁ B) (hG : G.BasisBound B₂ B₁) :
    (F.comp G).BasisBound B₂ B := by
  intro K _ _ ζ Z ZT n o h
  have := hF (G.pull Z) _ (hG Z ZT h)
  change (F.pullT (G.pull Z) (G.pullT Z ZT)).TimeBoundIn (B (F.Mem (G.Mem K)))
    (n + (G.nextC + F.nextC)) (o + (G.obsC + F.obsC))
  rw [← Nat.add_assoc, ← Nat.add_assoc]
  exact this

/-- **Costed pullback law over bases.** If `X` realizes `Y` against environments with memory with
bound `b`, both admissible, then `F.map X` realizes `F.map Y` with bound `b` at the pulled-back
environment, and the pulled-back environment of an environment of time `(n, o, q)` over `B₁ K`
has time `(n + F.nextC, o + F.obsC, F.roundsMul * q + F.roundsAdd)` over `B (F.Mem K)`. -/
theorem realizes_mapIn (F : QCostedPullbackQ E O E₁ O₁ d) {B₁ B : QEnvBasis d}
    (hF : F.BasisBound B₁ B) {X Y : QSysObj E O d} (hX : F.Adm X) (hY : F.Adm Y)
    {b : (K : Type) → [Fintype K] → [DecidableEq K] → (ζ : Type) → QStratQ K ζ E O d → ℝ≥0∞}
    (h : QRealizesQB X.sys Y.sys b) :
    QRealizesQB (F.map X).sys (F.map Y).sys
        (fun K _ _ ζ Z => b (F.Mem K) (F.Ctx ζ) (F.pull Z)) ∧
      ∀ {K : Type} [Fintype K] [DecidableEq K] {ζ : Type} (Z : QStratQ K ζ E₁ O₁ d)
        (ZT : QStratQ.Timed K ζ E₁ O₁ d) {n o q : ℕ}, QEnvTimeBoundIn (B₁ K) Z ZT n o q →
          QEnvTimeBoundIn (B (F.Mem K)) (F.pull Z) (F.pullT Z ZT) (n + F.nextC) (o + F.obsC)
            (F.roundsMul * q + F.roundsAdd) :=
  ⟨F.toQEnvPullbackQ.realizes_map hX hY h, fun _ _ _ _ _ hT => F.pull_envTimeBoundIn hF hT⟩

/-- **Costed pullback law against time-bounded environments over bases.** If `X` realizes `Y`
with bound `b` against the environments of time
`(n + F.nextC, o + F.obsC, F.roundsMul * q + F.roundsAdd)` over the bases `B`, both admissible,
then `F.map X` realizes `F.map Y` with bound `b` at the pulled-back environment against the
environments of time `(n, o, q)` over the bases `B₁`. -/
theorem realizesTimeIn_map (F : QCostedPullbackQ E O E₁ O₁ d) {B₁ B : QEnvBasis d}
    (hF : F.BasisBound B₁ B) {X Y : QSysObj E O d} (hX : F.Adm X) (hY : F.Adm Y) {n o q : ℕ}
    {b : (K : Type) → [Fintype K] → [DecidableEq K] → (ζ : Type) → QStratQ K ζ E O d → ℝ≥0∞}
    (h : QRealizesQBTimeIn B X.sys Y.sys (n + F.nextC) (o + F.obsC)
      (F.roundsMul * q + F.roundsAdd) b) :
    QRealizesQBTimeIn B₁ (F.map X).sys (F.map Y).sys n o q
      fun K _ _ ζ Z => b (F.Mem K) (F.Ctx ζ) (F.pull Z) :=
  fun K _ _ ζ Z ZT hT => by
    rw [F.view_map hX, F.view_map hY]
    exact le_trans (cpDist_bind_pure_le _ _ _) (h _ _ _ _ (F.pull_envTimeBoundIn hF hT))

/-- **Composition theorem for two holes over bases.** As `QCostedPullbackQ.realizes_twoHole`, with
the time of each reduced environment over the bases that its costed pullback carries. -/
theorem realizes_twoHoleIn (F : QCostedPullbackQ E₁ O₁ E O d) (G : QCostedPullbackQ E₂ O₂ E O d)
    {B BX BY : QEnvBasis d} (hF : F.BasisBound B BX) (hG : G.BasisBound B BY)
    {X X' : QSysObj E₁ O₁ d} {Y Y' : QSysObj E₂ O₂ d}
    (hX : F.Adm X) (hX' : F.Adm X') (hY : G.Adm Y) (hY' : G.Adm Y')
    (hmid : ∀ (K : Type) [Fintype K] [DecidableEq K] (ζ : Type) (Z : QStratQ K ζ E O d),
      qviewQ (F.map X').sys Z = qviewQ (G.map Y).sys Z)
    {bX : (K : Type) → [Fintype K] → [DecidableEq K] → (ζ : Type) → QStratQ K ζ E₁ O₁ d →
      ℝ≥0∞}
    {bY : (K : Type) → [Fintype K] → [DecidableEq K] → (ζ : Type) → QStratQ K ζ E₂ O₂ d →
      ℝ≥0∞}
    (hXr : QRealizesQB X.sys X'.sys bX) (hYr : QRealizesQB Y.sys Y'.sys bY) :
    QRealizesQB (F.map X).sys (G.map Y').sys
        (fun K _ _ ζ Z => bX (F.Mem K) (F.Ctx ζ) (F.pull Z) + bY (G.Mem K) (G.Ctx ζ) (G.pull Z)) ∧
      ∀ {K : Type} [Fintype K] [DecidableEq K] {ζ : Type} (Z : QStratQ K ζ E O d)
        (ZT : QStratQ.Timed K ζ E O d) {n o q : ℕ}, QEnvTimeBoundIn (B K) Z ZT n o q →
          QEnvTimeBoundIn (BX (F.Mem K)) (F.pull Z) (F.pullT Z ZT) (n + F.nextC) (o + F.obsC)
              (F.roundsMul * q + F.roundsAdd) ∧
            QEnvTimeBoundIn (BY (G.Mem K)) (G.pull Z) (G.pullT Z ZT) (n + G.nextC) (o + G.obsC)
              (G.roundsMul * q + G.roundsAdd) :=
  ⟨F.toQEnvPullbackQ.realizes_twoHole G.toQEnvPullbackQ hX hX' hY hY' hmid hXr hYr,
    fun _ _ _ _ _ hT => ⟨F.pull_envTimeBoundIn hF hT, G.pull_envTimeBoundIn hG hT⟩⟩

end QCostedPullbackQ

/-! ## Absorption and the cascade over bases -/

namespace QSimQ

variable {M σ E O EG OG : Type} [Fintype M] [DecidableEq M] {d : ℕ}

/-- **Absorption carries bounds over bases.** When the placements map each `B K` and the basis
`BM` of the simulator register into `B (K × M)`, and the costed simulator steps are bounded over
`BM` by `a` and `b`, the costed pullback of absorption carries bounds over `B` to bounds over
`B`. -/
theorem toQCostedPullbackQ_basisBound (S : QSimQ M σ E O EG OG d)
    (pre : σ → E → QInstrT (Fin d × M) (σ × EG) fun _ => Fin d × M) (preCost : σ → E → ℕ)
    (post : σ → OG → QInstrT (Fin d × M) (σ × O) fun _ => Fin d × M) (postCost : σ → OG → ℕ)
    (hpre : ∀ s e, (pre s e).erase = S.pre s e) (hpost : ∀ s g, (post s g).erase = S.post s g)
    {a b : ℕ} (hpreT : ∀ s e, QInstrT.StepTimeBound (preCost s e, pre s e) a)
    (hpostT : ∀ s g, QInstrT.StepTimeBound (postCost s g, post s g) b) (B : QEnvBasis d)
    (BM : InstrBasis (Fin d × M))
    (hL : ∀ (K : Type) [Fintype K], (B K).Places M (Equiv.prodAssoc (Fin d) K M) (B (K × M)))
    (hR : ∀ (K : Type) [Fintype K], BM.Places K (placeR (Fin d) K M) (B (K × M)))
    (hpreB : ∀ s e, QInstrT.StepTimeBoundIn BM (preCost s e, pre s e) a)
    (hpostB : ∀ s g, QInstrT.StepTimeBoundIn BM (postCost s g, post s g) b) :
    (S.toQCostedPullbackQ pre preCost post postCost hpre hpost hpreT hpostT).BasisBound B B :=
  by
    intro K _ _ ζ Z ZT n o h
    exact (absorb_timeBoundIn S Z pre preCost post postCost (hL _) (hR _) h hpreB hpostB).mono
      (by change n + a + 2 ≤ n + (a + 2); omega) (by change b + o + 2 ≤ o + (b + 2); omega)

/-- Absorption with the simulator register on the left carries bounds over bases, under the
hypotheses of `toQCostedPullbackQ_basisBound`. -/
theorem toQCostedPullbackQL_basisBound (S : QSimQ M σ E O EG OG d)
    (pre : σ → E → QInstrT (Fin d × M) (σ × EG) fun _ => Fin d × M) (preCost : σ → E → ℕ)
    (post : σ → OG → QInstrT (Fin d × M) (σ × O) fun _ => Fin d × M) (postCost : σ → OG → ℕ)
    (hpre : ∀ s e, (pre s e).erase = S.pre s e) (hpost : ∀ s g, (post s g).erase = S.post s g)
    {a b : ℕ} (hpreT : ∀ s e, QInstrT.StepTimeBound (preCost s e, pre s e) a)
    (hpostT : ∀ s g, QInstrT.StepTimeBound (postCost s g, post s g) b) (B : QEnvBasis d)
    (BM : InstrBasis (Fin d × M))
    (hL : ∀ (K : Type) [Fintype K], (B K).Places M (Equiv.prodAssoc (Fin d) K M) (B (K × M)))
    (hR : ∀ (K : Type) [Fintype K], BM.Places K (placeR (Fin d) K M) (B (K × M)))
    (hpreB : ∀ s e, QInstrT.StepTimeBoundIn BM (preCost s e, pre s e) a)
    (hpostB : ∀ s g, QInstrT.StepTimeBoundIn BM (postCost s g, post s g) b) :
    (S.toQCostedPullbackQL pre preCost post postCost hpre hpost hpreT hpostT).BasisBound B B :=
  by
    intro K _ _ ζ Z ZT n o h
    exact (absorb_timeBoundIn S Z pre preCost post postCost (hL _) (hR _) h hpreB hpostB).mono
      (by change n + a + 2 ≤ n + (a + 2); omega) (by change b + o + 2 ≤ o + (b + 2); omega)

end QSimQ

namespace QSys

variable {H H' : Type} [Fintype H] [DecidableEq H] [Fintype H'] [DecidableEq H']
variable {τ υ E M O : Type} {d : ℕ}

/-- The cascade context `- ≫ Y` carries bounds over bases when the placements map each `B K` and
the basis `BH` of the register of `Y` into `B (K × H')` and the activations of `YT` are bounded
over `BH`. -/
theorem cascadeLeft.toCosted_basisBound (E : Type) (Y : QSys H' υ M O d)
    (YT : QSys.Timed H' υ M O d) (hE : YT.Erases Y) {s : ℕ} (hT : YT.TimeBound s)
    (B : QEnvBasis d) (BH : InstrBasis (Fin d × H'))
    (hL : ∀ (K : Type) [Fintype K], (B K).Places H' (Equiv.prodAssoc (Fin d) K H') (B (K × H')))
    (hR : ∀ (K : Type) [Fintype K], BH.Places K (placeR (Fin d) K H') (B (K × H')))
    (hTB : YT.TimeBoundIn BH s) : (cascadeLeft.toCosted E Y YT hE hT).BasisBound B B :=
  QSimQ.toQCostedPullbackQ_basisBound _ _ _ _ _ _ _ _ _ B BH hL hR
    (fun _ _ => QInstrT.stepTimeBoundIn_ret _ _ _) hTB

/-- The cascade context `X ≫ -` carries bounds over bases when the placements map each `B K` and
the basis `BH` of the register of `X` into `B (K × H)` and the activations of `XT` are bounded
over `BH`. -/
theorem cascadeRight.toCosted_basisBound (O : Type) (X : QSys H τ E M d)
    (XT : QSys.Timed H τ E M d) (hE : XT.Erases X) {s : ℕ} (hT : XT.TimeBound s)
    (B : QEnvBasis d) (BH : InstrBasis (Fin d × H))
    (hL : ∀ (K : Type) [Fintype K], (B K).Places H (Equiv.prodAssoc (Fin d) K H) (B (K × H)))
    (hR : ∀ (K : Type) [Fintype K], BH.Places K (placeR (Fin d) K H) (B (K × H)))
    (hTB : XT.TimeBoundIn BH s) : (cascadeRight.toCosted O X XT hE hT).BasisBound B B :=
  QSimQ.toQCostedPullbackQL_basisBound _ _ _ _ _ _ _ _ _ B BH hL hR hTB
    (fun _ _ => QInstrT.stepTimeBoundIn_ret _ _ _)

end QSys

/-- **Composition theorem for the quantum cascade over bases.** As `QRealizesQB.cascade_timed`;
the costed systems `YT` of `Y` and `XT'` of `X'` have activations bounded over the bases `BY` and
`BX` of their registers by `sY` and `sX`, and the placements map each `B K`, `BY` and `BX` into the
bases of the joint registers. The environment that absorbs `Y` and the environment that absorbs
`X'`, reduced from an environment of time `(n, o, q)` over `B K`, have time
`(n + 2, o + (sY + 2), q)` over `B (K × H')` and `(n + (sX + 2), o + 2, q)` over `B (K × H₁)`. -/
theorem QRealizesQB.cascade_timedIn {H H' H₁ H₂ : Type} [Fintype H] [DecidableEq H]
    [Fintype H'] [DecidableEq H'] [Fintype H₁] [DecidableEq H₁] [Fintype H₂] [DecidableEq H₂]
    {τ υ τ₁ υ₂ E M O : Type} {d : ℕ} {X : QSys H τ E M d} {X' : QSys H₁ τ₁ E M d}
    {Y : QSys H' υ M O d} {Y' : QSys H₂ υ₂ M O d}
    (YT : QSys.Timed H' υ M O d) (XT' : QSys.Timed H₁ τ₁ E M d) (hEY : YT.Erases Y)
    (hEX : XT'.Erases X') {sY sX : ℕ} (hTY : YT.TimeBound sY) (hTX : XT'.TimeBound sX)
    (B : QEnvBasis d) (BY : InstrBasis (Fin d × H')) (BX : InstrBasis (Fin d × H₁))
    (hLY : ∀ (K : Type) [Fintype K],
      (B K).Places H' (Equiv.prodAssoc (Fin d) K H') (B (K × H')))
    (hRY : ∀ (K : Type) [Fintype K], BY.Places K (placeR (Fin d) K H') (B (K × H')))
    (hLX : ∀ (K : Type) [Fintype K],
      (B K).Places H₁ (Equiv.prodAssoc (Fin d) K H₁) (B (K × H₁)))
    (hRX : ∀ (K : Type) [Fintype K], BX.Places K (placeR (Fin d) K H₁) (B (K × H₁)))
    (hTYB : YT.TimeBoundIn BY sY) (hTXB : XT'.TimeBoundIn BX sX)
    {bX : (K : Type) → [Fintype K] → [DecidableEq K] → (ζ : Type) → QStratQ K ζ E M d → ℝ≥0∞}
    {bY : (K : Type) → [Fintype K] → [DecidableEq K] → (ζ : Type) → QStratQ K ζ M O d → ℝ≥0∞}
    (hX : QRealizesQB X X' bX) (hY : QRealizesQB Y Y' bY) :
    QRealizesQB (X.cascade Y) (X'.cascade Y') (fun K _ _ ζ Z =>
        bX (K × H') (ζ × υ) ((QSys.asPostSim E Y).absorb Z) +
          bY (K × H₁) (ζ × τ₁) ((QSys.asPreSim O X').absorb Z)) ∧
      ∀ {K : Type} [Fintype K] [DecidableEq K] {ζ : Type} (Z : QStratQ K ζ E O d)
        (ZT : QStratQ.Timed K ζ E O d) {n o q : ℕ}, QEnvTimeBoundIn (B K) Z ZT n o q →
          QEnvTimeBoundIn (B (K × H')) ((QSys.asPostSim E Y).absorb Z)
              ((QSys.cascadeLeft.toCosted E Y YT hEY hTY).pullT Z ZT) (n + (0 + 2))
              (o + (sY + 2)) (1 * q + 0) ∧
            QEnvTimeBoundIn (B (K × H₁)) ((QSys.asPreSim O X').absorb Z)
              ((QSys.cascadeRight.toCosted O X' XT' hEX hTX).pullT Z ZT) (n + (sX + 2))
              (o + (0 + 2)) (1 * q + 0) :=
  ⟨QRealizesQB.cascade hX hY, fun _ _ _ _ _ hT =>
    ⟨(QSys.cascadeLeft.toCosted E Y YT hEY hTY).pull_envTimeBoundIn
        (QSys.cascadeLeft.toCosted_basisBound E Y YT hEY hTY B BY hLY hRY hTYB) hT,
      (QSys.cascadeRight.toCosted O X' XT' hEX hTX).pull_envTimeBoundIn
        (QSys.cascadeRight.toCosted_basisBound O X' XT' hEX hTX B BX hLX hRX hTXB) hT⟩⟩

end CatCrypt.Quantum.ReactiveUC
