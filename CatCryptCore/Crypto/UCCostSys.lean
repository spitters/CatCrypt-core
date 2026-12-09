/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCMonad.ElgotClassical
public import CatCryptCore.Crypto.UCCascadeParInterchange
public import CatCryptCore.Crypto.UCTransparent
public import CatCryptCore.Crypto.UCStandard
public import CatCryptCore.Crypto.ProtBicatTimed
public import CatCryptCore.Crypto.UCSimulatorCostPotComp
public import Mathlib.CategoryTheory.Monoidal.Widesubcategory
public import CatCryptCore.Crypto.UCFeedbackTimed
import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DeriveReduction.Basic
import all CatCryptCore.Core.SPTreeTimed
import all CatCryptCore.Core.SPTreeTimedOps

/-!
# The wide subcategory of cost-bounded systems of `SysCat`

Objects are those of `SysCat`. A morphism is cost-bounded when one of its representatives has a
costed mirror (`Sys.Timed`) that erases to it and has a graded time bound
(`Sys.Timed.TimeBoundGraded`): the step after `i` activations costs at most `a + b * i`. The
step trees from the states of the invariant have bounded families of continuation times
(`SPTree.Timed.TimeBdd`), so that the time of a tree, a supremum in `ℕ` at each `sampleDist`
node, is its worst-case time. A
potential on the states that grows by at most `d` per activation gives such a bound
(`CostCert.ofPotential`). The grade `(a, b)` is attached to representatives; the property of
morphisms is the existence of a grade.

## Main definitions

* `CostCert`: a cost certificate of a system at a grade.
* `costedAt`, `costed`: the cost-bounded morphisms of `SysCat`.
* `CostSysCat`: the wide subcategory of cost-bounded systems.
* `RealizesSimC`, `UCRealizesC`: realization behind a simulator with a costed form.
* `MultiHybrid.Timed.TimeBdd`, `Hybrid.Timed.TimeBdd`, `Simulator.Timed.TimeBdd`: the step
  trees of costed machines and simulators have bounded families of continuation times.

## Main results

* `CostCert.seq`, `CostCert.par`, `CostCert.mapPorts`, `CostCert.loopback`: the grades of
  the cascade, the tensor, the relabelling and the loopback with bounded feedback.
* `costed_isMultiplicative`, `costed_isMonoidalStable`, `costed_isStableUnderBraiding`: the
  cost-bounded morphisms form a symmetric monoidal wide subcategory.
* `costed_trace_of_exitsWithin`: the trace with bounded feedback stays in the subcategory.
* `RealizesSimC.comp`, `UCRealizesC.trans_chain`: composition carries the cost.
* `SPTree.Timed.timeBdd_bind_of_allRet`, `CostCert.drive_timeBdd`,
  `MultiHybrid.Timed.tensor_timeBdd`: bounded families of continuation times are kept by the
  costed bind under a leaf predicate, by the activation of a multi-call machine and by the tensor.
* `CostCert.drive_timed_le`, `CostCert.withSubMulti`, `costCert_withSub`: the simulated world of
  a costed multi-call machine over a certified system is certified, with the grade multiplied by
  the number of calls.
* `realizesTime_seq_of_timeBound`: a system with a uniform time bound on the right of a cascade
  is a costed context.
-/

@[expose] public section

set_option autoImplicit false

derive_reduction CatCrypt.Crypto.UCTransparent.Sys.seq

derive_reduction CatCrypt.Crypto.UCTransparent.Sys.par

derive_reduction CatCrypt.Crypto.UCTransparent.Sys.ofFun

derive_reduction CatCrypt.Crypto.UCTransparent.Sys.mapPorts

derive_reduction CatCrypt.Crypto.UCTransparent.MultiHybrid.withSub

derive_reduction CatCrypt.Crypto.UCTransparent.Hybrid.seqCtxR

/-! ## Bounded families of continuation times under a leaf predicate -/

namespace CatCrypt.Core.SPTree.Timed

/-- A costed bind of a tree with bounded families of continuation times, into continuations
that, at the leaves satisfying `Q`, have bounded families of continuation times and times at
most `T`, has bounded families of continuation times. -/
theorem timeBdd_bind_of_allRet {α β : Type} {Q : α → Prop} {t : SPTree.Timed α}
    {f : α → ℕ × SPTree.Timed β} {T : ℕ} (ht : t.TimeBdd) (hQ : t.AllRet Q)
    (hf : ∀ a, Q a → (f a).2.TimeBdd) (hfc : ∀ a, Q a → stepTime (f a) ≤ T) :
    (t.bind f).2.TimeBdd := by
  induction t with
  | ret a => exact hf a hQ
  | sample γ finγ neγ c k ih => exact fun b => ih b (ht b) (hQ b)
  | sampleDist γ μ c k ih =>
    obtain ⟨⟨M, hM⟩, hk⟩ := ht
    refine ⟨⟨M + T, ?_⟩, fun b => ih b (hk b) (hQ b)⟩
    rintro _ ⟨b, rfl⟩
    have h1 := hM ⟨b, rfl⟩
    have h2 := stepTime_bind_le_of_allRet (k b) f T (hQ b) hfc
    simp only [stepTime] at h1 h2 ⊢
    omega
  | get l c k ih => exact fun v => ih v (ht v) (hQ v)
  | set l v c t ih => exact ih ht hQ
  | fail => trivial
  | load h₀ c t ih => exact ih ht hQ

/-- A costed bind of a tree with bounded families of continuation times into leaves of
bounded step cost has bounded families of continuation times. -/
theorem timeBdd_bind_ret {α β : Type} {t : SPTree.Timed α} (ht : t.TimeBdd) (c : α → ℕ)
    (g : α → β) {C : ℕ} (hc : ∀ a, c a ≤ C) : (t.bind fun a => (c a, ret (g a))).2.TimeBdd :=
  TimeBdd.bind (T := C) ht (fun _ => trivial) fun a => by
    simpa [stepTime, time_ret] using hc a

end CatCrypt.Core.SPTree.Timed

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core

/-- The step trees of a costed multi-call simulator have bounded families of continuation times
(`SPTree.Timed.TimeBdd`) at every state and message. -/
def MultiHybrid.Timed.TimeBdd {σ E O EG OG : Type} (A : MultiHybrid.Timed σ E O EG OG) : Prop :=
  (∀ s e, (A.start s e).TimeBdd) ∧ (∀ s o, (A.resume s o).TimeBdd) ∧
    ∀ s o, (A.finish s o).TimeBdd

/-- The step trees of a costed one-call hybrid machine have bounded families of continuation
times (`SPTree.Timed.TimeBdd`) at every state and message. -/
def Hybrid.Timed.TimeBdd {σ E O EG OG : Type} (A : Hybrid.Timed σ E O EG OG) : Prop :=
  (∀ s e, (A.pre s e).TimeBdd) ∧ ∀ s o, (A.post s o).TimeBdd

/-- The step trees of a costed simulator have bounded families of continuation times: those of
each costed multi-call simulator in it, at every state and message. -/
def Simulator.Timed.TimeBdd : {E O EG OG : Type} → {V : PubView E O} → {W : PubView EG OG} →
    Simulator.Timed E O EG OG V W → Prop
  | _, _, _, _, _, _, .ofMultiHybrid πT => πT.TimeBdd
  | _, _, _, _, _, _, .ofMultiHybridHat _ _ _ _ _ πT => πT.TimeBdd
  | _, _, _, _, _, _, .comp T₁ T₂ => TimeBdd T₁ ∧ TimeBdd T₂
  | _, _, _, _, _, _, .mapPorts T _ _ => TimeBdd T

set_option linter.auxLemma false in
/-- The costed tensor of costed multi-call simulators whose step trees have bounded families of
continuation times has step trees with bounded families of continuation times. -/
theorem MultiHybrid.Timed.tensor_timeBdd {σ σ' E O E' O' EG OG EG' OG' : Type}
    (π : MultiHybrid σ E O EG OG) (π' : MultiHybrid σ' E' O' EG' OG')
    {πT : MultiHybrid.Timed σ E O EG OG} {π'T : MultiHybrid.Timed σ' E' O' EG' OG'}
    (hT : πT.TimeBdd) (hT' : π'T.TimeBdd) : (MultiHybrid.Timed.tensor π π' πT π'T).TimeBdd := by
  obtain ⟨h1, h2, h3⟩ := hT
  obtain ⟨h1', h2', h3'⟩ := hT'
  refine ⟨fun s e => ?_, fun s o => ?_, fun s o => ?_⟩
  · rcases e with e | e <;>
      simp only [MultiHybrid.Timed.tensor, MultiHybrid.tensor.timed,
        MultiHybrid.tensor.start.tree.timed, MultiHybrid.tensor.start.tree.match_1.timed,
        SPTree.Timed.delay]
    · exact SPTree.Timed.TimeBdd.bind (T := 4) (h1 _ _) (fun x => by grind [SPTree.Timed.TimeBdd])
        (fun x => by
          rcases x with ⟨_, _ | _⟩ <;> simp [SPTree.Timed.stepTime, SPTree.Timed.time_ret])
    · exact SPTree.Timed.TimeBdd.bind (T := 4) (h1' _ _) (fun x => by grind [SPTree.Timed.TimeBdd])
        (fun x => by
          rcases x with ⟨_, _ | _⟩ <;> simp [SPTree.Timed.stepTime, SPTree.Timed.time_ret])
  · rcases o with o | o <;>
      simp only [MultiHybrid.Timed.tensor, MultiHybrid.tensor.timed,
        MultiHybrid.tensor.resume.tree.timed, MultiHybrid.tensor.resume.tree.match_1.timed,
        SPTree.Timed.delay]
    · exact SPTree.Timed.TimeBdd.bind (T := 4) (h2 _ _) (fun x => by grind [SPTree.Timed.TimeBdd])
        (fun x => by
          rcases x with ⟨_, _ | _⟩ <;> simp [SPTree.Timed.stepTime, SPTree.Timed.time_ret])
    · exact SPTree.Timed.TimeBdd.bind (T := 4) (h2' _ _) (fun x => by grind [SPTree.Timed.TimeBdd])
        (fun x => by
          rcases x with ⟨_, _ | _⟩ <;> simp [SPTree.Timed.stepTime, SPTree.Timed.time_ret])
  · rcases o with o | o <;>
      simp only [MultiHybrid.Timed.tensor, MultiHybrid.tensor.timed,
        MultiHybrid.tensor.finish.tree.timed, MultiHybrid.tensor.finish.tree.match_1.timed,
        SPTree.Timed.delay]
    · exact SPTree.Timed.timeBdd_bind_ret (h3 _ _) _ _ (C := 0) (fun _ => le_rfl)
    · exact SPTree.Timed.timeBdd_bind_ret (h3' _ _) _ _ (C := 0) (fun _ => le_rfl)

end CatCrypt.Crypto.UCTransparent

namespace CatCrypt.Crypto.UCCostSys

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent
open CategoryTheory MonoidalCategory
open scoped ENNReal


noncomputable section

variable {τ υ E O P E' O' W : Type}

/-! ## 1. The certificate of a system -/

/-- A cost certificate of the system `S` at the grade `(a, b)`: a costed mirror that erases to
`S` and whose step after `i` activations, from a state of the invariant, costs at most
`a + b * i`. -/
structure CostCert (S : Sys τ E O) (a b : ℕ) where
  /-- The costed mirror. -/
  timed : Sys.Timed τ E O
  /-- The costed mirror erases to the system. -/
  erases : timed.Erases S
  /-- The invariant, indexed by the number of activations. -/
  Inv : ℕ → τ → Prop
  /-- The graded time bound. -/
  bound : timed.TimeBoundGraded Inv a b
  /-- The step trees from the states of the invariant have bounded families of continuation
  times (`SPTree.Timed.TimeBdd`), so that their time is their worst-case time. -/
  timeBdd : ∀ i s e, Inv i s → (timed.step s e).TimeBdd

namespace CostCert

/-- The costed step of a certificate erases to the step of the system. -/
theorem erases_step {S : Sys τ E O} {a b : ℕ} (c : CostCert S a b) (s : τ) (e : E) :
    (c.timed.step s e).erase.compile = S.step s e :=
  (congrFun (congrFun (congrArg Sys.step c.erases) s) e).symm

/-- A certificate at a grade is a certificate at every larger grade. -/
def mono {S : Sys τ E O} {a b a' b' : ℕ} (c : CostCert S a b) (ha : a ≤ a') (hb : b ≤ b') :
    CostCert S a' b' where
  timed := c.timed
  erases := c.erases
  Inv := c.Inv
  bound := ⟨c.bound.1, fun i s e hi => ⟨le_trans (c.bound.2 i s e hi).1
    (Nat.add_le_add ha (Nat.mul_le_mul_right i hb)), (c.bound.2 i s e hi).2⟩⟩
  timeBdd := c.timeBdd

/-- The certificate of a uniform time bound `t` of step trees with bounded families of
continuation times: the grade `(t, 0)`. -/
def ofTimeBound {S : Sys τ E O} (T : Sys.Timed τ E O) (hT : T.Erases S) {t : ℕ}
    (h : T.TimeBound t) (hb : ∀ s e, (T.step s e).TimeBdd) : CostCert S t 0 where
  timed := T
  erases := hT
  Inv _ _ := True
  bound := ⟨trivial, fun _ s e _ => ⟨by simpa using h s e,
    SPTree.Timed.allRet_of_forall (fun _ => trivial) _⟩⟩
  timeBdd _ s e _ := hb s e

/-- **The potential form** (Canetti's bound, at a constant import per activation): an invariant
`Inv` and a potential `Φ` on the states such that a step from a state `s` of `Inv` costs at
most `a + b * Φ s` and returns states `s'` of `Inv` with `Φ s' ≤ Φ s + d`, by a step tree with
bounded families of continuation times. The grade is `(a + b * Φ init, b * d)`. -/
def ofPotential {S : Sys τ E O} (T : Sys.Timed τ E O) (hT : T.Erases S) (Inv : τ → Prop)
    (Φ : τ → ℕ) {a b d : ℕ} (h0 : Inv T.init)
    (hstep : ∀ s e, Inv s →
      SPTree.Timed.stepTime (T.stepCost s e, T.step s e) ≤ a + b * Φ s ∧
      SPTree.Timed.AllRet (fun y => Inv y.1 ∧ Φ y.1 ≤ Φ s + d) (T.step s e))
    (hb : ∀ s e, Inv s → (T.step s e).TimeBdd) :
    CostCert S (a + b * Φ T.init) (b * d) where
  timed := T
  erases := hT
  Inv i s := Inv s ∧ Φ s ≤ Φ T.init + d * i
  bound := by
    refine ⟨⟨h0, by simp⟩, fun i s e hi => ⟨?_, ?_⟩⟩
    · have h1 := (hstep s e hi.1).1
      have h2 : b * Φ s ≤ b * Φ T.init + b * d * i := by
        have := Nat.mul_le_mul_left b hi.2
        rwa [Nat.mul_add, ← Nat.mul_assoc] at this
      omega
    · refine SPTree.Timed.allRet_mono (fun y hy => ⟨hy.1, ?_⟩) _ (hstep s e hi.1).2
      have := hi.2
      rw [Nat.mul_succ]
      omega
  timeBdd _ s e hi := hb s e hi.1

/-- The certificate of a system whose step is a Kleisli arrow with a certificate
(`SPKleisliCert`, the grade of `ProtBicatTimed`): the grade `(t, 0)`. -/
def ofKleisliCert (init : τ) {f : τ × E → SPComp (τ × O)} (c : SPKleisliCert f) :
    CostCert (⟨init, fun t e => f (t, e)⟩ : Sys τ E O) c.time 0 :=
  ofTimeBound ⟨init, fun t e => (c.tree (t, e)).2, fun t e => (c.tree (t, e)).1⟩
    (by simp [Sys.Timed.Erases, c.erases]) (fun s e => c.time_le (s, e))
    (fun s e => c.timeBdd (s, e))

/-- The certificate of the stateless system of a function of ports: the grade `(1, 0)`. -/
def ofFun (f : E → O) : CostCert (Sys.ofFun f) 1 0 :=
  ofTimeBound (Sys.ofFun.timed f fun _ => 0) (Sys.ofFun.erase_timed f _)
    (by simp [Sys.Timed.TimeBound, Sys.ofFun.timed, Sys.ofFun.step.tree.timed,
      SPTree.Timed.stepTime, SPTree.Timed.time])
    (fun _ _ => by simp [Sys.ofFun.timed, Sys.ofFun.step.tree.timed, SPTree.Timed.TimeBdd])

/-- The constant that the costed cascade adds to the sum of the grades: the two calls of the
derived tree `Sys.seq.step.tree.timed`. -/
def kSeq : ℕ := 2

/-- **Cascade.** The grades add, up to the constant `kSeq` of the costed cascade; the invariant
is the conjunction, since each factor is activated once per activation. -/
def seq {S : Sys τ E O} {T : Sys υ O P} {a b a' b' : ℕ} (cS : CostCert S a b)
    (cT : CostCert T a' b') : CostCert (S.seq T) (a + a' + kSeq) (b + b') where
  timed := Sys.seq.timed S T cS.timed.step cS.timed.stepCost cT.timed.step cT.timed.stepCost
  erases := Sys.seq.erase_timed S T _ _ _ _ cS.erases_step cT.erases_step
  Inv i s := cS.Inv i s.1 ∧ cT.Inv i s.2
  bound := by
    obtain ⟨hS0, hS⟩ := cS.bound
    obtain ⟨hT0, hT⟩ := cT.bound
    have hiS : S.init = cS.timed.init := congrArg Sys.init cS.erases
    have hiT : T.init = cT.timed.init := congrArg Sys.init cT.erases
    refine ⟨?_, fun i s e hi => ⟨?_, ?_⟩⟩
    · change cS.Inv 0 S.init ∧ cT.Inv 0 T.init
      rw [hiS, hiT]
      exact ⟨hS0, hT0⟩
    · have hin : ∀ x : τ × O, SPTree.Timed.stepTime
          (SPTree.Timed.delay (1 + cT.timed.stepCost s.2 x.2)
            ((cT.timed.step s.2 x.2).bind fun y => (0, SPTree.Timed.ret ((x.1, y.1), y.2)))) ≤
          a' + b' * i + 1 := by
        intro x
        have h1 := SPTree.Timed.stepTime_bind_le (cT.timed.step s.2 x.2)
          (fun y => (0, SPTree.Timed.ret ((x.1, y.1), y.2))) 0
          (fun _ => by simp [SPTree.Timed.stepTime, SPTree.Timed.time_ret])
        have h2 := (hT i s.2 x.2 hi.2).1
        simp only [SPTree.Timed.stepTime, SPTree.Timed.delay] at *
        omega
      have h1 := SPTree.Timed.stepTime_bind_le (cS.timed.step s.1 e) _ _ hin
      have h2 := (hS i s.1 e hi.1).1
      simp only [Sys.seq.timed, Sys.seq.step.tree.timed, SPTree.Timed.stepTime,
        SPTree.Timed.delay, kSeq, Nat.add_mul] at *
      omega
    · simp only [Sys.seq.timed, Sys.seq.step.tree.timed, SPTree.Timed.delay]
      apply SPTree.Timed.allRet_bind_of
      apply SPTree.Timed.allRet_mono _ _ (hS i s.1 e hi.1).2
      intro x hx
      apply SPTree.Timed.allRet_bind_of
      exact SPTree.Timed.allRet_mono (fun y hy => ⟨hx, hy⟩) _ (hT i s.2 x.2 hi.2).2
  timeBdd i s e hi := by
    simp only [Sys.seq.timed, Sys.seq.step.tree.timed, SPTree.Timed.delay]
    refine SPTree.Timed.TimeBdd.bind (T := a' + b' * i + 1) (cS.timeBdd i s.1 e hi.1)
      (fun x => SPTree.Timed.timeBdd_bind_ret (cT.timeBdd i s.2 x.2 hi.2) _ _
        (C := 0) fun _ => le_rfl) fun x => ?_
    have h1 := SPTree.Timed.stepTime_bind_le (cT.timed.step s.2 x.2)
      (fun y => (0, SPTree.Timed.ret ((x.1, y.1), y.2))) 0
      (fun _ => by simp [SPTree.Timed.stepTime, SPTree.Timed.time_ret])
    have h2 := (cT.bound.2 i s.2 x.2 hi.2).1
    simp only [SPTree.Timed.stepTime] at *
    omega

/-- The constant that the costed tensor adds to the maximum of the grades: the three calls of the
derived tree `Sys.par.step.tree.timed` on either branch. -/
def kPar : ℕ := 3

/-- **Tensor.** The grade is the maximum, up to the constant `kPar`; a factor has been
activated at most as often as the tensor. -/
def par {S : Sys τ E O} {T : Sys υ E' O'} {a b a' b' : ℕ} (cS : CostCert S a b)
    (cT : CostCert T a' b') : CostCert (S.par T) (max a a' + kPar) (max b b') where
  timed := Sys.par.timed S T cS.timed.step cS.timed.stepCost cT.timed.step cT.timed.stepCost
  erases := Sys.par.erase_timed S T _ _ _ _ cS.erases_step cT.erases_step
  Inv i s := ∃ j k, j + k = i ∧ cS.Inv j s.1 ∧ cT.Inv k s.2
  bound := by
    obtain ⟨hS0, hS⟩ := cS.bound
    obtain ⟨hT0, hT⟩ := cT.bound
    have hiS : S.init = cS.timed.init := congrArg Sys.init cS.erases
    have hiT : T.init = cT.timed.init := congrArg Sys.init cT.erases
    refine ⟨?_, fun i s e hi => ⟨?_, ?_⟩⟩
    · change ∃ j k, j + k = 0 ∧ cS.Inv j S.init ∧ cT.Inv k T.init
      rw [hiS, hiT]
      exact ⟨0, 0, rfl, hS0, hT0⟩
    · obtain ⟨j, k, hjk, hj, hk⟩ := hi
      cases e with
      | inl e =>
        have h1 := SPTree.Timed.stepTime_bind_le (cS.timed.step s.1 e)
          (fun x => (0, SPTree.Timed.ret ((x.1, s.2), (Sum.inl x.2 : O ⊕ O')))) 0
          (fun _ => by simp [SPTree.Timed.stepTime, SPTree.Timed.time_ret])
        have h2 := (hS j s.1 e hj).1
        have h3 : b * j ≤ max b b' * i := Nat.mul_le_mul (le_max_left _ _) (by omega)
        have h4 := le_max_left a a'
        change 1 + (1 + (1 + cS.timed.stepCost s.1 e + ((cS.timed.step s.1 e).bind fun x =>
            (0, SPTree.Timed.ret ((x.1, s.2), (Sum.inl x.2 : O ⊕ O')))).1)) +
          ((cS.timed.step s.1 e).bind fun x =>
            (0, SPTree.Timed.ret ((x.1, s.2), (Sum.inl x.2 : O ⊕ O')))).2.time ≤
            max a a' + kPar + max b b' * i
        simp only [SPTree.Timed.stepTime, kPar] at h1 h2 ⊢
        omega
      | inr e =>
        have h1 := SPTree.Timed.stepTime_bind_le (cT.timed.step s.2 e)
          (fun x => (0, SPTree.Timed.ret ((s.1, x.1), (Sum.inr x.2 : O ⊕ O')))) 0
          (fun _ => by simp [SPTree.Timed.stepTime, SPTree.Timed.time_ret])
        have h2 := (hT k s.2 e hk).1
        have h3 : b' * k ≤ max b b' * i := Nat.mul_le_mul (le_max_right _ _) (by omega)
        have h4 := le_max_right a a'
        change 1 + (1 + (1 + cT.timed.stepCost s.2 e + ((cT.timed.step s.2 e).bind fun x =>
            (0, SPTree.Timed.ret ((s.1, x.1), (Sum.inr x.2 : O ⊕ O')))).1)) +
          ((cT.timed.step s.2 e).bind fun x =>
            (0, SPTree.Timed.ret ((s.1, x.1), (Sum.inr x.2 : O ⊕ O')))).2.time ≤
            max a a' + kPar + max b b' * i
        simp only [SPTree.Timed.stepTime, kPar] at h1 h2 ⊢
        omega
    · obtain ⟨j, k, hjk, hj, hk⟩ := hi
      cases e with
      | inl e =>
        change SPTree.Timed.AllRet (fun y => ∃ j k, j + k = i + 1 ∧ cS.Inv j y.1.1 ∧ cT.Inv k y.1.2)
          ((cS.timed.step s.1 e).bind fun x =>
            (0, SPTree.Timed.ret ((x.1, s.2), (Sum.inl x.2 : O ⊕ O')))).2
        apply SPTree.Timed.allRet_bind_of
        exact SPTree.Timed.allRet_mono (fun y hy => ⟨j + 1, k, by omega, hy, hk⟩) _
          (hS j s.1 e hj).2
      | inr e =>
        change SPTree.Timed.AllRet (fun y => ∃ j k, j + k = i + 1 ∧ cS.Inv j y.1.1 ∧ cT.Inv k y.1.2)
          ((cT.timed.step s.2 e).bind fun x =>
            (0, SPTree.Timed.ret ((s.1, x.1), (Sum.inr x.2 : O ⊕ O')))).2
        apply SPTree.Timed.allRet_bind_of
        exact SPTree.Timed.allRet_mono (fun y hy => ⟨j, k + 1, by omega, hj, hy⟩) _
          (hT k s.2 e hk).2
  timeBdd i s e hi := by
    obtain ⟨j, k, -, hj, hk⟩ := hi
    cases e with
    | inl e =>
      change ((cS.timed.step s.1 e).bind fun x =>
        (0, SPTree.Timed.ret ((x.1, s.2), (Sum.inl x.2 : O ⊕ O')))).2.TimeBdd
      exact SPTree.Timed.timeBdd_bind_ret (cS.timeBdd j s.1 e hj) _ _ (C := 0) (fun _ => le_rfl)
    | inr e =>
      change ((cT.timed.step s.2 e).bind fun x =>
        (0, SPTree.Timed.ret ((s.1, x.1), (Sum.inr x.2 : O ⊕ O')))).2.TimeBdd
      exact SPTree.Timed.timeBdd_bind_ret (cT.timeBdd k s.2 e hk) _ _ (C := 0) (fun _ => le_rfl)

/-- **Relabelling of ports.** The costed relabelling adds three units. -/
def mapPorts {EG OG : Type} {S : Sys τ EG OG} {a b : ℕ} (c : CostCert S a b) (fe : E → EG)
    (fo : OG → O) : CostCert (S.mapPorts fe fo) (a + 3) b where
  timed := Sys.mapPorts.timed S fe (fun _ => 0) fo (fun _ => 0) c.timed.step c.timed.stepCost
  erases := Sys.mapPorts.erase_timed S fe fo _ _ _ _ c.erases_step
  Inv := c.Inv
  bound := by
    obtain ⟨h0, hs⟩ := c.bound
    have hi0 : S.init = c.timed.init := congrArg Sys.init c.erases
    refine ⟨?_, fun i s e hi => ⟨?_, ?_⟩⟩
    · change c.Inv 0 S.init
      rw [hi0]
      exact h0
    · have h1 := SPTree.Timed.stepTime_bind_le (c.timed.step s (fe e))
        (fun x => (1 + 0, SPTree.Timed.ret (x.1, fo x.2))) 1
        (fun _ => by simp [SPTree.Timed.stepTime, SPTree.Timed.time_ret])
      have h2 := (hs i s (fe e) hi).1
      simp only [Sys.mapPorts.timed, Sys.mapPorts.step.tree.timed, SPTree.Timed.stepTime,
        SPTree.Timed.delay] at *
      omega
    · simp only [Sys.mapPorts.timed, Sys.mapPorts.step.tree.timed, SPTree.Timed.delay]
      apply SPTree.Timed.allRet_bind_of
      exact SPTree.Timed.allRet_mono (fun y hy => hy) _ (hs i s (fe e) hi).2
  timeBdd i s e hi := by
    simp only [Sys.mapPorts.timed, Sys.mapPorts.step.tree.timed, SPTree.Timed.delay]
    exact SPTree.Timed.timeBdd_bind_ret (c.timeBdd i s (fe e) hi) _ _ (C := 1) fun _ => le_rfl

/-- The rest of an activation of a costed multi-call machine over a costed system with a graded
time bound: with `n` calls allowed after the next one, from a sub-system state of `Inv j`, it
costs at most `(n + 1) * (A + B * (j + n) + c + 4)` and returns sub-system states of `Inv k`
for some `k` between `j` and `j + n + 1`. -/
theorem drive_timed_le {σ EG OG : Type} (π : MultiHybrid σ E O EG OG) (X : Sys τ EG OG)
    (step : τ → EG → SPTree.Timed (τ × OG)) (stepCost : τ → EG → ℕ)
    (finish : σ → OG → SPTree.Timed (σ × O)) (finishCost : σ → OG → ℕ)
    (resume : σ → OG → SPTree.Timed (σ × (EG ⊕ O))) (resumeCost : σ → OG → ℕ)
    (Inv : ℕ → τ → Prop) {A B c : ℕ}
    (hX : ∀ j t g, Inv j t → SPTree.Timed.stepTime (stepCost t g, step t g) ≤ A + B * j ∧
      SPTree.Timed.AllRet (fun y => Inv (j + 1) y.1) (step t g))
    (hF : ∀ s o, SPTree.Timed.stepTime (finishCost s o, finish s o) ≤ c)
    (hR : ∀ s o, SPTree.Timed.stepTime (resumeCost s o, resume s o) ≤ c) (n : ℕ) :
    ∀ s d t j, Inv j t →
      SPTree.Timed.stepTime (MultiHybrid.drive.tree.timed π X n s d t step stepCost finish
          finishCost resume resumeCost) ≤ (n + 1) * (A + B * (j + n) + c + 4) ∧
      SPTree.Timed.AllRet (fun p => ∃ k, j ≤ k ∧ k ≤ j + n + 1 ∧ Inv k p.2.1)
        (MultiHybrid.drive.tree.timed π X n s d t step stepCost finish finishCost resume
          resumeCost).2 := by
  induction n with
  | zero =>
    rintro s (g | o) t j hj
    · obtain ⟨h1, h2⟩ := hX j t g hj
      have hin : ∀ x : τ × OG, SPTree.Timed.stepTime (SPTree.Timed.delay (1 + finishCost s x.2)
          ((finish s x.2).bind fun y => (0, SPTree.Timed.ret (y.1, x.1, y.2)))) ≤ c + 1 := by
        intro x
        have := SPTree.Timed.stepTime_bind_le (finish s x.2)
          (fun y => (0, SPTree.Timed.ret (y.1, x.1, y.2))) 0
          (fun _ => by simp [SPTree.Timed.stepTime, SPTree.Timed.time_ret])
        have := hF s x.2
        simp only [SPTree.Timed.stepTime, SPTree.Timed.delay] at *
        omega
      have hb := SPTree.Timed.stepTime_bind_le (step t g) _ _ hin
      refine ⟨?_, ?_⟩
      · simp only [MultiHybrid.drive.tree.timed, SPTree.Timed.stepTime, SPTree.Timed.delay,
          Nat.add_zero, Nat.zero_add, Nat.one_mul] at h1 hb ⊢
        omega
      · simp only [MultiHybrid.drive.tree.timed, SPTree.Timed.delay]
        apply SPTree.Timed.allRet_bind_of
        apply SPTree.Timed.allRet_mono _ _ h2
        intro x hx
        apply SPTree.Timed.allRet_bind_of
        exact SPTree.Timed.allRet_of_forall (fun _ => ⟨j + 1, by omega, by omega, hx⟩) _
    · have h4 : 4 ≤ (0 + 1) * (A + B * (j + 0) + c + 4) := by omega
      refine ⟨?_, ⟨j, le_rfl, by omega, hj⟩⟩
      simp only [MultiHybrid.drive.tree.timed, SPTree.Timed.stepTime, SPTree.Timed.delay,
        SPTree.Timed.time_ret]
      omega
  | succ n ih =>
    rintro s (g | o) t j hj
    · obtain ⟨h1, h2⟩ := hX j t g hj
      have hin : ∀ x : τ × OG, Inv (j + 1) x.1 → SPTree.Timed.stepTime
          (SPTree.Timed.delay (1 + resumeCost s x.2) ((resume s x.2).bind fun y =>
            SPTree.Timed.delay 1 (MultiHybrid.drive.tree.timed π X n y.1 y.2 x.1 step stepCost
              finish finishCost resume resumeCost))) ≤
          c + 2 + (n + 1) * (A + B * (j + (n + 1)) + c + 4) := by
        intro x hx
        have hM : ∀ y : σ × (EG ⊕ O), SPTree.Timed.stepTime (SPTree.Timed.delay 1
            (MultiHybrid.drive.tree.timed π X n y.1 y.2 x.1 step stepCost finish finishCost resume
              resumeCost)) ≤ (n + 1) * (A + B * (j + (n + 1)) + c + 4) + 1 := by
          intro y
          have := (ih y.1 y.2 x.1 (j + 1) hx).1
          have e : j + 1 + n = j + (n + 1) := by omega
          rw [e] at this
          simp only [SPTree.Timed.stepTime, SPTree.Timed.delay] at this ⊢
          omega
        have := SPTree.Timed.stepTime_bind_le (resume s x.2) _ _ hM
        have := hR s x.2
        simp only [SPTree.Timed.stepTime, SPTree.Timed.delay] at *
        omega
      have hb := SPTree.Timed.stepTime_bind_le_of_allRet (step t g) _ _ h2 hin
      have hBj : B * j ≤ B * (j + (n + 1)) := Nat.mul_le_mul_left _ (by omega)
      have hsm : (n + 1 + 1) * (A + B * (j + (n + 1)) + c + 4) =
          (n + 1) * (A + B * (j + (n + 1)) + c + 4) + (A + B * (j + (n + 1)) + c + 4) :=
        Nat.succ_mul _ _
      refine ⟨?_, ?_⟩
      · rw [hsm]
        simp only [MultiHybrid.drive.tree.timed, SPTree.Timed.stepTime, SPTree.Timed.delay]
          at h1 hb ⊢
        omega
      · simp only [MultiHybrid.drive.tree.timed, SPTree.Timed.delay]
        apply SPTree.Timed.allRet_bind_of
        apply SPTree.Timed.allRet_mono _ _ h2
        intro x hx
        apply SPTree.Timed.allRet_bind_of
        apply SPTree.Timed.allRet_of_forall
        intro y
        apply SPTree.Timed.allRet_mono _ _ (ih y.1 y.2 x.1 (j + 1) hx).2
        rintro p ⟨k, hk1, hk2, hk⟩
        exact ⟨k, by omega, by omega, hk⟩
    · have h4 : 4 ≤ (n + 1 + 1) * (A + B * (j + (n + 1)) + c + 4) :=
        le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
      refine ⟨?_, ⟨j, le_rfl, by omega, hj⟩⟩
      simp only [MultiHybrid.drive.tree.timed, SPTree.Timed.stepTime, SPTree.Timed.delay,
        SPTree.Timed.time_ret]
      omega

/-- The rest of an activation of a costed multi-call machine over a costed system with a graded
time bound, from a sub-system state of the invariant, has bounded families of continuation times
when the step trees of the system (from the states of the invariant) and of the machine have. -/
theorem drive_timeBdd {σ EG OG : Type} (π : MultiHybrid σ E O EG OG) (X : Sys τ EG OG)
    (step : τ → EG → SPTree.Timed (τ × OG)) (stepCost : τ → EG → ℕ)
    (finish : σ → OG → SPTree.Timed (σ × O)) (finishCost : σ → OG → ℕ)
    (resume : σ → OG → SPTree.Timed (σ × (EG ⊕ O))) (resumeCost : σ → OG → ℕ)
    (Inv : ℕ → τ → Prop) {A B c : ℕ}
    (hX : ∀ j t g, Inv j t → SPTree.Timed.stepTime (stepCost t g, step t g) ≤ A + B * j ∧
      SPTree.Timed.AllRet (fun y => Inv (j + 1) y.1) (step t g))
    (hXb : ∀ j t g, Inv j t → (step t g).TimeBdd)
    (hF : ∀ s o, SPTree.Timed.stepTime (finishCost s o, finish s o) ≤ c)
    (hR : ∀ s o, SPTree.Timed.stepTime (resumeCost s o, resume s o) ≤ c)
    (hFb : ∀ s o, (finish s o).TimeBdd) (hRb : ∀ s o, (resume s o).TimeBdd) (n : ℕ) :
    ∀ s d t j, Inv j t →
      (MultiHybrid.drive.tree.timed π X n s d t step stepCost finish finishCost resume
        resumeCost).2.TimeBdd := by
  induction n with
  | zero =>
    rintro s (g | o) t j hj
    · simp only [MultiHybrid.drive.tree.timed, SPTree.Timed.delay]
      refine SPTree.Timed.TimeBdd.bind (T := c + 1) (hXb j t g hj)
        (fun x => SPTree.Timed.timeBdd_bind_ret (hFb s x.2) _ _ (C := 0) (fun _ => le_rfl))
        fun x => ?_
      have := SPTree.Timed.stepTime_bind_le (finish s x.2)
        (fun y => (0, SPTree.Timed.ret (y.1, x.1, y.2))) 0
        (fun _ => by simp [SPTree.Timed.stepTime, SPTree.Timed.time_ret])
      have := hF s x.2
      simp only [SPTree.Timed.stepTime] at *
      omega
    · simp [MultiHybrid.drive.tree.timed, SPTree.Timed.delay, SPTree.Timed.TimeBdd]
  | succ n ih =>
    rintro s (g | o) t j hj
    · have hM : ∀ x : τ × OG, Inv (j + 1) x.1 → ∀ y : σ × (EG ⊕ O),
          SPTree.Timed.stepTime (SPTree.Timed.delay 1
            (MultiHybrid.drive.tree.timed π X n y.1 y.2 x.1 step stepCost finish finishCost resume
              resumeCost)) ≤ (n + 1) * (A + B * (j + (n + 1)) + c + 4) + 1 := by
        intro x hx y
        have := (drive_timed_le π X step stepCost finish finishCost resume resumeCost Inv hX hF hR
          n y.1 y.2 x.1 (j + 1) hx).1
        have e : j + 1 + n = j + (n + 1) := by omega
        rw [e] at this
        simp only [SPTree.Timed.stepTime, SPTree.Timed.delay] at this ⊢
        omega
      simp only [MultiHybrid.drive.tree.timed]
      refine SPTree.Timed.timeBdd_bind_of_allRet
        (T := c + 2 + (n + 1) * (A + B * (j + (n + 1)) + c + 4)) (hXb j t g hj) (hX j t g hj).2
        (fun x hx => SPTree.Timed.TimeBdd.bind (hRb s x.2) (fun y => ih y.1 y.2 x.1 (j + 1) hx)
          (hM x hx)) fun x hx => ?_
      have := SPTree.Timed.stepTime_bind_le (resume s x.2) _ _ (hM x hx)
      have := hR s x.2
      simp only [SPTree.Timed.stepTime, SPTree.Timed.delay] at *
      omega
    · simp [MultiHybrid.drive.tree.timed, SPTree.Timed.delay, SPTree.Timed.TimeBdd]

/-- **Multi-call contexts.** A costed multi-call hybrid machine with a uniform time bound over a
certified system: an activation makes at most `fuel + 1` calls of the system, so the system has
been activated at most `(fuel + 1) * i + fuel` times before a call of the activation `i`. -/
def withSubMulti {σ EG OG : Type} (π : MultiHybrid σ E O EG OG) {X : Sys τ EG OG}
    {πT : MultiHybrid.Timed σ E O EG OG} {a r c a' b' : ℕ} (hE : πT.Erases π)
    (hT : πT.TimeBound a r c) (hTb : πT.TimeBdd) (cX : CostCert X a' b') :
    CostCert (π.withSub X) (a + 2 + (π.fuel + 1) * (a' + b' * π.fuel + max r c + 4))
      (b' * (π.fuel + 1) ^ 2) where
  timed := MultiHybrid.withSub.timed π X πT.start πT.startCost cX.timed.step cX.timed.stepCost
    πT.finish πT.finishCost πT.resume πT.resumeCost
  erases := MultiHybrid.withSub.erase_timed π X _ _ _ _ _ _ _ _
    (fun s e => by obtain ⟨_, _, _, h⟩ := hE; rw [h]) cX.erases_step
    (fun s o => by obtain ⟨_, _, _, h⟩ := hE; rw [h])
    (fun s o => by obtain ⟨_, _, _, h⟩ := hE; rw [h])
  Inv i s := ∃ j, j ≤ (π.fuel + 1) * i ∧ cX.Inv j s.2
  bound := by
    obtain ⟨h0, hs⟩ := cX.bound
    have hi0 : X.init = cX.timed.init := congrArg Sys.init cX.erases
    refine ⟨⟨0, Nat.zero_le _, ?_⟩, fun i s e hi => ⟨?_, ?_⟩⟩
    · change cX.Inv 0 X.init
      rw [hi0]
      exact h0
    · obtain ⟨j, hj, hjI⟩ := hi
      have hd := drive_timed_le π X cX.timed.step cX.timed.stepCost πT.finish πT.finishCost
        πT.resume πT.resumeCost cX.Inv (c := max r c) hs
        (fun s o => (hT.2.2 s o).trans (le_max_right _ _))
        (fun s o => (hT.2.1 s o).trans (le_max_left _ _)) π.fuel
      have hB : b' * (j + π.fuel) ≤ b' * ((π.fuel + 1) * i + π.fuel) :=
        Nat.mul_le_mul_left _ (by omega)
      have hK : (π.fuel + 1) * (a' + b' * (j + π.fuel) + max r c + 4) ≤
          (π.fuel + 1) * (a' + b' * π.fuel + max r c + 4) + b' * (π.fuel + 1) ^ 2 * i := by
        have := Nat.mul_le_mul_left (π.fuel + 1)
          (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hB a') (max r c)) 4)
        refine this.trans (le_of_eq ?_)
        ring
      have hin : ∀ x : σ × (EG ⊕ O), SPTree.Timed.stepTime (SPTree.Timed.delay
          (1 + (MultiHybrid.drive.tree.timed π X π.fuel x.1 x.2 s.2 cX.timed.step
            cX.timed.stepCost πT.finish πT.finishCost πT.resume πT.resumeCost).1)
          ((MultiHybrid.drive.tree.timed π X π.fuel x.1 x.2 s.2 cX.timed.step cX.timed.stepCost
            πT.finish πT.finishCost πT.resume πT.resumeCost).2.bind
              fun y => (0, SPTree.Timed.ret ((y.1, y.2.1), y.2.2)))) ≤
          (π.fuel + 1) * (a' + b' * (j + π.fuel) + max r c + 4) + 1 := by
        intro x
        have h1 := (hd x.1 x.2 s.2 j hjI).1
        have h2 := SPTree.Timed.stepTime_bind_le (MultiHybrid.drive.tree.timed π X π.fuel x.1 x.2
          s.2 cX.timed.step cX.timed.stepCost πT.finish πT.finishCost πT.resume
          πT.resumeCost).2 (fun y => (0, SPTree.Timed.ret ((y.1, y.2.1), y.2.2))) 0
          (fun _ => by simp [SPTree.Timed.stepTime, SPTree.Timed.time_ret])
        simp only [SPTree.Timed.stepTime, SPTree.Timed.delay] at *
        omega
      have hb := SPTree.Timed.stepTime_bind_le (πT.start s.1 e) _ _ hin
      have ha := hT.1 s.1 e
      simp only [MultiHybrid.withSub.timed, MultiHybrid.withSub.step.tree.timed,
        SPTree.Timed.stepTime, SPTree.Timed.delay] at hb ha ⊢
      omega
    · obtain ⟨j, hj, hjI⟩ := hi
      simp only [MultiHybrid.withSub.timed, MultiHybrid.withSub.step.tree.timed,
        SPTree.Timed.delay]
      apply SPTree.Timed.allRet_bind_of
      apply SPTree.Timed.allRet_of_forall
      intro x
      apply SPTree.Timed.allRet_bind_of
      apply SPTree.Timed.allRet_mono _ _ (drive_timed_le π X cX.timed.step cX.timed.stepCost
        πT.finish πT.finishCost πT.resume πT.resumeCost cX.Inv (c := max r c) hs
        (fun s o => (hT.2.2 s o).trans (le_max_right _ _))
        (fun s o => (hT.2.1 s o).trans (le_max_left _ _)) π.fuel x.1 x.2 s.2 j hjI).2
      rintro p ⟨k, hk1, hk2, hk⟩
      refine ⟨k, ?_, hk⟩
      have := Nat.succ_mul π.fuel (i + 1)
      simp only [Nat.mul_succ] at this ⊢
      omega
  timeBdd i s e hi := by
    obtain ⟨j, -, hjI⟩ := hi
    have hd := drive_timed_le π X cX.timed.step cX.timed.stepCost πT.finish πT.finishCost
      πT.resume πT.resumeCost cX.Inv (c := max r c) cX.bound.2
      (fun s o => (hT.2.2 s o).trans (le_max_right _ _))
      (fun s o => (hT.2.1 s o).trans (le_max_left _ _)) π.fuel
    have hdb := drive_timeBdd π X cX.timed.step cX.timed.stepCost πT.finish πT.finishCost
      πT.resume πT.resumeCost cX.Inv (c := max r c) cX.bound.2 cX.timeBdd
      (fun s o => (hT.2.2 s o).trans (le_max_right _ _))
      (fun s o => (hT.2.1 s o).trans (le_max_left _ _)) hTb.2.2 hTb.2.1 π.fuel
    simp only [MultiHybrid.withSub.timed, MultiHybrid.withSub.step.tree.timed,
      SPTree.Timed.delay]
    refine SPTree.Timed.TimeBdd.bind
      (T := (π.fuel + 1) * (a' + b' * (j + π.fuel) + max r c + 4) + 1) (hTb.1 s.1 e)
      (fun x => SPTree.Timed.timeBdd_bind_ret (hdb x.1 x.2 s.2 j hjI) _ _ (C := 0)
        (fun _ => le_rfl)) fun x => ?_
    have h1 := (hd x.1 x.2 s.2 j hjI).1
    have h2 := SPTree.Timed.stepTime_bind_le (MultiHybrid.drive.tree.timed π X π.fuel x.1 x.2
      s.2 cX.timed.step cX.timed.stepCost πT.finish πT.finishCost πT.resume
      πT.resumeCost).2 (fun y => (0, SPTree.Timed.ret ((y.1, y.2.1), y.2.2))) 0
      (fun _ => by simp [SPTree.Timed.stepTime, SPTree.Timed.time_ret])
    simp only [SPTree.Timed.stepTime] at *
    omega

/-- The constant of the loopback per call: the three units of a step of the costed feedback
hybrid and the four calls of the derived tree `MultiHybrid.drive.tree.timed`. -/
def kLoop : ℕ := 7

set_option linter.auxLemma false in
/-- **Bounded feedback.** The loopback with `n` rounds calls the system at most `n + 1` times
per activation, so the grade is multiplied: the system has been activated at most
`(n + 1) * i + n` times before a call of the activation `i`. -/
def loopback {S : Sys τ (E ⊕ W) (O ⊕ W)} {a b : ℕ} (c : CostCert S a b) (n : ℕ) (cut : W → O) :
    CostCert (S.loopback n cut) ((n + 1) * (a + b * n + kLoop) + kSeq) (b * (n + 1) ^ 2) :=
  have hT : (MultiHybrid.fbHybrid.timed n cut (fun _ => 0)).TimeBound 0 2 3 :=
    ⟨fun x e => MultiHybrid.fbHybrid.start.tree.timeBound_timed n cut _ x e (t_cutCost := 0)
        fun _ => le_rfl,
      fun x r => MultiHybrid.fbHybrid.resume.tree.timeBound_timed n cut _ x r (t_cutCost := 0)
        fun _ => le_rfl,
      fun x r => le_trans (MultiHybrid.fbHybrid.finish.tree.timeBound_timed (E := E) n cut _ x r
        (t_cutCost := 0) fun _ => le_rfl) (by norm_num)⟩
  have hTb : (MultiHybrid.fbHybrid.timed n cut (fun _ => 0)).TimeBdd := by
    refine ⟨fun x e => ?_, fun x r => ?_, fun x r => ?_⟩ <;> (try rcases r with r | r) <;>
      simp [MultiHybrid.fbHybrid.timed, MultiHybrid.fbHybrid.start.tree.timed,
        MultiHybrid.fbHybrid.resume.tree.timed, MultiHybrid.fbHybrid.finish.tree.timed,
        MultiHybrid.fbHybrid.resume.tree.match_1.timed,
        MultiHybrid.fbHybrid.finish.tree.match_1.timed, SPTree.Timed.delay, SPTree.Timed.TimeBdd]
  (withSubMulti (MultiHybrid.fbHybrid n cut) (MultiHybrid.fbHybrid.erase_timed n cut _) hT hTb
    c).mono (le_of_eq (by simp [MultiHybrid.fbHybrid, kLoop, kSeq]; ring)) le_rfl

/-- **One-call contexts.** A costed one-call hybrid machine with a uniform time bound over a
certified system. -/
def withSubHybrid {σ EG OG : Type} (π : Hybrid σ E O EG OG) {X : Sys τ EG OG}
    {πT : Hybrid.Timed σ E O EG OG} {a c b₀ b₁ : ℕ} (hTe : πT.Erases π) (hT : πT.TimeBound a c)
    (hTb : πT.TimeBdd) (cX : CostCert X b₀ b₁) : CostCert (π.withSub X) (a + b₀ + c + 3) b₁ where
  timed := Hybrid.Timed.withSub π X πT cX.timed
  erases := Hybrid.Timed.withSub_erases hTe cX.erases
  Inv i s := cX.Inv i s.2
  bound := Hybrid.Timed.withSub_timeBoundGraded π hT cX.erases cX.bound
  timeBdd i s e hi := by
    simp only [Hybrid.Timed.withSub, Hybrid.withSub.timed, Hybrid.withSub.step.tree.timed,
      SPTree.Timed.delay]
    have hpost : ∀ (x : σ × EG) (x₁ : τ × OG), SPTree.Timed.stepTime
        (1 + πT.postCost x.1 x₁.2 +
          ((πT.post x.1 x₁.2).bind fun y => (0, SPTree.Timed.ret ((y.1, x₁.1), y.2))).1,
          ((πT.post x.1 x₁.2).bind fun y => (0, SPTree.Timed.ret ((y.1, x₁.1), y.2))).2) ≤
        c + 1 := by
      intro x x₁
      have h1 := SPTree.Timed.stepTime_bind_le (πT.post x.1 x₁.2)
        (fun y => (0, SPTree.Timed.ret ((y.1, x₁.1), y.2))) 0
        (fun _ => by simp [SPTree.Timed.stepTime, SPTree.Timed.time_ret])
      have h2 := hT.2 x.1 x₁.2
      simp only [SPTree.Timed.stepTime] at *
      omega
    refine SPTree.Timed.TimeBdd.bind (T := b₀ + b₁ * i + c + 2) (hTb.1 s.1 e)
      (fun x => SPTree.Timed.TimeBdd.bind (cX.timeBdd i s.2 x.2 hi)
        (fun x₁ => SPTree.Timed.timeBdd_bind_ret (hTb.2 x.1 x₁.2) _ _ (C := 0) (fun _ => le_rfl))
        (hpost x)) fun x => ?_
    have h1 := SPTree.Timed.stepTime_bind_le (cX.timed.step s.2 x.2) _ _ (hpost x)
    have h2 := (cX.bound.2 i s.2 x.2 hi).1
    simp only [SPTree.Timed.stepTime] at *
    omega

/-- A step that samples its outcome from a sub-distribution by one `sampleDist` node has a
certificate at the grade `(1, 0)`: one `sampleDist` node costs one unit,
whatever the distribution. -/
@[no_expose] def ofDist (init : τ) (μ : τ → E → SDistr (τ × O)) :
    CostCert (⟨init, fun t e => (SPTree.sampleDist _ (μ t e) SPTree.ret).compile⟩ : Sys τ E O)
      1 0 :=
  ofTimeBound ⟨init, fun t e => .sampleDist _ (μ t e) (fun _ => 0) .ret, fun _ _ => 0⟩
    (by simp [Sys.Timed.Erases, SPTree.Timed.erase])
    (fun _ _ => by
      have h : (⨆ _ : τ × O, (0 : ℕ)) ≤ 0 := ciSup_le' fun _ => le_rfl
      simp only [SPTree.Timed.stepTime, SPTree.Timed.time, zero_add, add_zero]
      omega)
    (fun _ _ => ⟨⟨0, by rintro _ ⟨b, rfl⟩; simp [SPTree.Timed.time]⟩, fun _ => trivial⟩)

end CostCert

/-! ## 2. The property of morphisms and the wide subcategory -/

/-- The morphism `f` has a representative with a certificate at the grade `(a, b)`. -/
def costedAt (a b : ℕ) : MorphismProperty SysCat := fun X Y f =>
  ∃ A : SysObj X.P Y.P, (⟦A⟧ : X ⟶ Y) = f ∧ Nonempty (CostCert A.sys a b)

/-- The cost-bounded morphisms: those with a certificate at some grade. -/
def costed : MorphismProperty SysCat := fun _ _ f => ∃ a b, costedAt a b f

theorem costedAt_homOfFun {X Y : SysCat} (f : X.P → Y.P) : costedAt 1 0 (SysCat.homOfFun f) :=
  ⟨⟨Unit, Sys.ofFun f⟩, rfl, ⟨CostCert.ofFun f⟩⟩

theorem costedAt_id (X : SysCat) : costedAt 1 0 (𝟙 X) := by
  rw [SysCat.id_eq_homOfFun]
  exact costedAt_homOfFun _

theorem costedAt_comp {X Y Z : SysCat} {f : X ⟶ Y} {g : Y ⟶ Z} {a b a' b' : ℕ}
    (hf : costedAt a b f) (hg : costedAt a' b' g) :
    costedAt (a + a' + CostCert.kSeq) (b + b') (f ≫ g) := by
  obtain ⟨A, rfl, ⟨cA⟩⟩ := hf
  obtain ⟨B, rfl, ⟨cB⟩⟩ := hg
  exact ⟨A.seq B, rfl, ⟨cA.seq cB⟩⟩

theorem costedAt_tensorHom {X₁ Y₁ X₂ Y₂ : SysCat} {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂} {a b a' b' : ℕ}
    (hf : costedAt a b f) (hg : costedAt a' b' g) :
    costedAt (max a a' + CostCert.kPar) (max b b') (f ⊗ₘ g) := by
  obtain ⟨A, rfl, ⟨cA⟩⟩ := hf
  obtain ⟨B, rfl, ⟨cB⟩⟩ := hg
  exact ⟨A.par B, rfl, ⟨cA.par cB⟩⟩

theorem costed_homOfFun {X Y : SysCat} (f : X.P → Y.P) : costed (SysCat.homOfFun f) :=
  ⟨_, _, costedAt_homOfFun f⟩

instance costed_isMultiplicative : costed.IsMultiplicative where
  id_mem X := ⟨_, _, costedAt_id X⟩
  comp_mem f g hf hg := by
    obtain ⟨a, b, hf⟩ := hf
    obtain ⟨a', b', hg⟩ := hg
    exact ⟨_, _, costedAt_comp hf hg⟩

theorem costed_isoOfEquiv_hom {X Y : SysCat} (e : X.P ≃ Y.P) :
    costed (SysCat.isoOfEquiv e).hom := by
  rw [SysCat.isoOfEquiv_hom]
  exact costed_homOfFun _

theorem costed_isoOfEquiv_inv {X Y : SysCat} (e : X.P ≃ Y.P) :
    costed (SysCat.isoOfEquiv e).inv := by
  rw [SysCat.isoOfEquiv_inv]
  exact costed_homOfFun _

instance costed_isMonoidal : costed.IsMonoidal where
  whiskerLeft X _ _ g hg := by
    obtain ⟨a, b, hg⟩ := hg
    rw [← MonoidalCategory.id_tensorHom]
    exact ⟨_, _, costedAt_tensorHom (costedAt_id X) hg⟩
  whiskerRight f hf Y := by
    obtain ⟨a, b, hf⟩ := hf
    rw [← MonoidalCategory.tensorHom_id]
    exact ⟨_, _, costedAt_tensorHom hf (costedAt_id Y)⟩

instance costed_isStableUnderAssociator : costed.IsStableUnderAssociator where
  associator_hom_mem X Y Z := by
    rw [SysCat.associator_def]
    exact costed_isoOfEquiv_hom _
  associator_inv_mem X Y Z := by
    rw [SysCat.associator_def]
    exact costed_isoOfEquiv_inv _

instance costed_isStableUnderUnitor : costed.IsStableUnderUnitor where
  leftUnitor_hom_mem X := by
    rw [SysCat.leftUnitor_def]
    exact costed_isoOfEquiv_hom _
  leftUnitor_inv_mem X := by
    rw [SysCat.leftUnitor_def]
    exact costed_isoOfEquiv_inv _
  rightUnitor_hom_mem X := by
    rw [SysCat.rightUnitor_def]
    exact costed_isoOfEquiv_hom _
  rightUnitor_inv_mem X := by
    rw [SysCat.rightUnitor_def]
    exact costed_isoOfEquiv_inv _

instance costed_isMonoidalStable : costed.IsMonoidalStable where

instance costed_isStableUnderBraiding : costed.IsStableUnderBraiding where
  braiding_hom_mem X Y := costed_isoOfEquiv_hom (X := ⟨X.P ⊕ Y.P⟩) (Y := ⟨Y.P ⊕ X.P⟩) _
  braiding_inv_mem X Y := costed_isoOfEquiv_inv (X := ⟨X.P ⊕ Y.P⟩) (Y := ⟨Y.P ⊕ X.P⟩) _

/-- The category of cost-bounded systems: the objects of `SysCat`, the cost-bounded
morphisms. -/
abbrev CostSysCat : Type 1 := WideSubcategory costed

example : SymmetricCategory CostSysCat := inferInstance

/-! ## 3. The trace -/

/-- With adequate fuel `n` the unbounded loopback is step equivalent to the loopback with
`n` rounds. -/
theorem loopbackω_stepEq_loopback (A : SysObj (E ⊕ W) (O ⊕ W)) (n : ℕ) (cut : W → O)
    (hex : A.sys.ExitsWithin (fun _ => True) n) :
    Sys.StepEq A.loopbackω (A.loopback n cut) :=
  Relation.EqvGen.symm _ _
    (Sys.loopback_stepEq_loopbackω A.sys (fun _ => True) le_rfl cut trivial hex)

/-- **The trace with bounded feedback stays in the subcategory.** -/
theorem costed_trace_of_exitsWithin {X Y U : SysCat} (A : SysObj (X.P ⊕ U.P) (Y.P ⊕ U.P))
    {a b : ℕ} (c : CostCert A.sys a b) (n : ℕ) (cut : U.P → Y.P)
    (hex : A.sys.ExitsWithin (fun _ => True) n) :
    costed (SysCat.trace U (⟦A⟧ : X ⊗ U ⟶ Y ⊗ U)) :=
  ⟨_, _, A.loopback n cut, (Quotient.sound (loopbackω_stepEq_loopback A n cut hex)).symm,
    ⟨c.loopback n cut⟩⟩

/-! ## 4. Realization behind a simulator with a certificate -/

section UC

variable {σ τ' υ' EM OM EG OG : Type} {V : PubView E O} {U : PubView EM OM}
  {W' : PubView EG OG}

/-- `R` realizes `I` behind the simulator `S`, and `S` has a costed form with a potential
time bound and step trees with bounded families of continuation times: the imports `gE`, `gO`
received and `hEG`, `hO` passed on, the constants `a`, `b` and the import `d` created per
activation. -/
structure RealizesSimC (R : Sys τ E O) (I : Sys υ EG OG) (S : Simulator E O EG OG V W')
    (bound : (ζ : Type) → Env (Strat ζ E O) ζ → ℝ≥0∞) (gE : E → ℕ) (gO : OG → ℕ)
    (hEG : EG → ℕ) (hO : O → ℕ) (a b d : ℕ) : Prop where
  /-- The realization. -/
  realizes : RealizesSim R I S bound
  /-- The costed simulator. -/
  cost : ∃ T : Simulator.Timed E O EG OG V W', T.Erases S ∧
    T.TimeBoundPot gE gO hEG hO a b d ∧ T.TimeBdd

/-- **Composition carries the cost.** The bounds add as in `RealizesSim.compose_ofMultiHybrid`;
the constants add and the import created is `d₁ + d₂ + κ`, for a middle interface that conserves
import up to `κ` per message (Canetti, J. ACM 2020; Barbosa et al. 2021, Lemma 6.1). -/
theorem RealizesSimC.comp {R : Sys τ E O} {J : Sys υ EM OM} {I : Sys υ' EG OG}
    (π : MultiHybrid σ E O EM OM) (hπ : π.Opaque V U) (S₂ : Simulator EM OM EG OG U W')
    (idle : EM) (oJ oI : OM) (hJ : MultiHybrid.IdleAt J idle oJ)
    (hI : MultiHybrid.IdleAt (S₂.withSub I) idle oI)
    {b₁ : (ζ : Type) → Env (Strat ζ E O) ζ → ℝ≥0∞}
    {b₂ : (ζ : Type) → Env (Strat ζ EM OM) ζ → ℝ≥0∞}
    {gE : E → ℕ} {gM hM : OM → ℕ} {gEM hEM : EM → ℕ} {gO : OG → ℕ} {hEG : EG → ℕ} {hO : O → ℕ}
    {κ a₁ c₁ d₁ a₂ c₂ d₂ : ℕ}
    (h₁ : RealizesSimC R J (Simulator.ofMultiHybrid π hπ) b₁ gE gM hEM hO a₁ c₁ d₁)
    (h₂ : RealizesSimC J I S₂ b₂ gEM gO hEG hM a₂ c₂ d₂)
    (hE : ∀ m, gEM m ≤ hEM m + κ) (hA : ∀ o, gM o ≤ hM o + κ) :
    RealizesSimC R I ((Simulator.ofMultiHybrid π hπ).comp S₂)
      (fun ζ Z => b₁ ζ Z + b₂ (MultiHybrid.RState σ ζ EM O) (π.reduceEnv idle Z))
      gE gO hEG hO (a₁ + a₂) (c₁ + c₂) (d₁ + d₂ + κ) := by
  obtain ⟨T₁, e₁, t₁, b₁⟩ := h₁.cost
  obtain ⟨T₂, e₂, t₂, b₂⟩ := h₂.cost
  exact ⟨RealizesSim.compose_ofMultiHybrid π hπ S₂ idle oJ oI hJ hI h₁.realizes h₂.realizes,
    T₁.comp T₂, Simulator.comp.erase_timed e₁ e₂, Simulator.comp.timeBoundPot_timed t₁ t₂ hE hA,
    b₁, b₂⟩

variable {EH OH EA OA EA' OA' EA'' OA'' σ₁ σ₂ τρ τG τF : Type}

/-- `ρ` realizes `F` behind the simulator `S` on the adversary port, and the simulator
with the honest port forwarded has a costed form with a potential time bound and step trees with
bounded families of continuation times. -/
structure UCRealizesC {VA : PubView EA OA} {WA : PubView EA' OA'} (VH : PubView EH OH)
    (ρ : Sys τρ (EH ⊕ EA) (OH ⊕ OA)) (F : Sys τF (EH ⊕ EA') (OH ⊕ OA'))
    (S : MultiHybrid σ₁ EA OA EA' OA') (hS : S.Opaque VA WA)
    (bd : (ζ : Type) → Env (Strat ζ (EH ⊕ EA) (OH ⊕ OA)) ζ → ℝ≥0∞)
    (gE : EH ⊕ EA → ℕ) (gO : OH ⊕ OA' → ℕ) (hEG : EH ⊕ EA' → ℕ) (hO : OH ⊕ OA → ℕ)
    (a b d : ℕ) : Prop where
  /-- The realization. -/
  realizes : UCRealizes VH ρ F S hS bd
  /-- The costed simulator. -/
  cost : ∃ T : Simulator.Timed (EH ⊕ EA) (OH ⊕ OA) (EH ⊕ EA') (OH ⊕ OA') (VH.sum VA)
      (VH.sum WA),
    T.Erases (Simulator.tensor (MultiHybrid.idSim EH OH) S (MultiHybrid.idSim_opaque VH) hS) ∧
      T.TimeBoundPot gE gO hEG hO a b d ∧ T.TimeBdd

/-- A realization behind a simulator with costed forms of the forwarding and of the simulator
that have potential time bounds and step trees with bounded families of continuation times. -/
theorem UCRealizesC.ofPotentialBound {VA : PubView EA OA} {WA : PubView EA' OA'}
    {VH : PubView EH OH} {ρ : Sys τρ (EH ⊕ EA) (OH ⊕ OA)} {F : Sys τF (EH ⊕ EA') (OH ⊕ OA')}
    {S : MultiHybrid σ₁ EA OA EA' OA'} {hS : S.Opaque VA WA}
    {bd : (ζ : Type) → Env (Strat ζ (EH ⊕ EA) (OH ⊕ OA)) ζ → ℝ≥0∞}
    (h : UCRealizes VH ρ F S hS bd)
    {IT : MultiHybrid.Timed Unit EH OH EH OH} (hI : IT.Erases (MultiHybrid.idSim EH OH))
    {ST : MultiHybrid.Timed σ₁ EA OA EA' OA'} (hSE : ST.Erases S)
    {gH : EH → ℕ} {gH' : OH → ℕ} {hH : EH → ℕ} {hH' : OH → ℕ} {a₀ c₀ : ℕ}
    (PI : IT.PotentialBound gH gH' hH hH' a₀ c₀)
    {gE : EA → ℕ} {gO : OA' → ℕ} {hEG : EA' → ℕ} {hO : OA → ℕ} {a c : ℕ}
    (P : ST.PotentialBound gE gO hEG hO a c) (d : ℕ) (hIb : IT.TimeBdd) (hSb : ST.TimeBdd) :
    UCRealizesC VH ρ F S hS bd (Sum.elim gH gE) (Sum.elim gH' gO) (Sum.elim hH hEG)
      (Sum.elim hH' hO) (max a₀ a + 7) (max c₀ c) d :=
  ⟨h, _, Simulator.tensor.erase_timed hI hSE _ _, Simulator.tensor.timeBoundPot_timed hI hSE PI P,
    MultiHybrid.Timed.tensor_timeBdd _ _ hIb hSb⟩

/-- **Transitivity carries the cost** (the chain form `UCRealizes.trans_chain`; Barbosa et
al., Lemma 6.1). The bounds add as there; the constants add and the import created is
`d₁ + d₂ + κ`, for a middle interface that conserves import up to `κ` per message. -/
theorem UCRealizesC.trans_chain {VH : PubView EH OH} {VA : PubView EA OA}
    {WA : PubView EA' OA'} {UA : PubView EA'' OA''}
    {ρ : Sys τρ (EH ⊕ EA) (OH ⊕ OA)} {G : Sys τG (EH ⊕ EA') (OH ⊕ OA')}
    {F : Sys τF (EH ⊕ EA'') (OH ⊕ OA'')}
    (S₁ : MultiHybrid σ₁ EA OA EA' OA') (hS₁ : S₁.Opaque VA WA)
    (S₂ : MultiHybrid σ₂ EA' OA' EA'' OA'') (hS₂ : S₂.Opaque WA UA)
    (idle : EH ⊕ EA') {oG oF : OH ⊕ OA'} (hG : MultiHybrid.IdleAt G idle oG)
    (hF : MultiHybrid.IdleAt (((MultiHybrid.idSim EH OH).tensor S₂).withSub F) idle oF)
    {b₁ : (ζ : Type) → Env (Strat ζ (EH ⊕ EA) (OH ⊕ OA)) ζ → ℝ≥0∞}
    {b₂ : (ζ : Type) → Env (Strat ζ (EH ⊕ EA') (OH ⊕ OA')) ζ → ℝ≥0∞}
    {gE : EH ⊕ EA → ℕ} {gM hM : OH ⊕ OA' → ℕ} {gEM hEM : EH ⊕ EA' → ℕ} {gO : OH ⊕ OA'' → ℕ}
    {hEG : EH ⊕ EA'' → ℕ} {hO : OH ⊕ OA → ℕ} {κ a₁ c₁ d₁ a₂ c₂ d₂ : ℕ}
    (h₁ : UCRealizesC VH ρ G S₁ hS₁ b₁ gE gM hEM hO a₁ c₁ d₁)
    (h₂ : UCRealizesC VH G F S₂ hS₂ b₂ gEM gO hEG hM a₂ c₂ d₂)
    (hE : ∀ m, gEM m ≤ hEM m + κ) (hA : ∀ o, gM o ≤ hM o + κ) :
    RealizesSimC ρ F
      ((Simulator.tensor (MultiHybrid.idSim EH OH) S₁ (MultiHybrid.idSim_opaque VH) hS₁).comp
        (Simulator.tensor (MultiHybrid.idSim EH OH) S₂ (MultiHybrid.idSim_opaque VH) hS₂))
      (fun ζ Z => b₁ ζ Z + b₂ (MultiHybrid.RState (Unit × σ₁) ζ (EH ⊕ EA') (OH ⊕ OA))
        (((MultiHybrid.idSim EH OH).tensor S₁).reduceEnv idle Z))
      gE gO hEG hO (a₁ + a₂) (c₁ + c₂) (d₁ + d₂ + κ) := by
  obtain ⟨T₁, e₁, t₁, b₁⟩ := h₁.cost
  obtain ⟨T₂, e₂, t₂, b₂⟩ := h₂.cost
  exact ⟨UCRealizes.trans_chain S₁ hS₁ S₂ hS₂ idle hG hF h₁.realizes h₂.realizes,
    T₁.comp T₂, Simulator.comp.erase_timed e₁ e₂, Simulator.comp.timeBoundPot_timed t₁ t₂ hE hA,
    b₁, b₂⟩

/-- **The simulated world is a certified system.** A costed multi-call machine with a uniform
time bound over a certified system: bounded feedback with `fuel + 1` calls. -/
theorem costCert_withSub (π : MultiHybrid σ E O EG OG) {πT : MultiHybrid.Timed σ E O EG OG}
    (hE : πT.Erases π) {a b c : ℕ} (hT : πT.TimeBound a b c) (hTb : πT.TimeBdd) {F : Sys υ EG OG}
    {a' b' : ℕ} (cF : CostCert F a' b') : ∃ a'' b'', Nonempty (CostCert (π.withSub F) a'' b'') :=
  ⟨_, _, ⟨CostCert.withSubMulti π hE hT hTb cF⟩⟩

end UC

/-! ## 5. Relation to realization against timed environments -/

/-- **A system with a uniform time bound on the right of a cascade is a costed context.**
Realization against environments of time `(n, o, q, tD)` passes through the cascade with a
system whose costed mirror has the uniform time bound `t`; the derived costed context
`Hybrid.seqCtxR.timed` adds one unit to a step of the system. The activation count is kept. -/
theorem realizesTime_seq_of_timeBound {τ' : Type} {X : Sys τ E O} {X' : Sys τ' E O}
    {Y : Sys υ O P} (hY : ∀ u o, SPComp.NoFail (Y.step u o)) {YT : Sys.Timed υ O P}
    (hYe : YT.Erases Y) {t : ℕ} (hT : YT.TimeBound t) {n o q tD : ℕ}
    {bX : (ζ : Type) → Env (Strat ζ E O) ζ → ℝ≥0∞}
    (h : RealizesTime X X' (n + (t + CostCert.kSeq)) (o + (t + CostCert.kSeq + 1)) q (tD + 1)
      bX) :
    RealizesTime (X.seq Y) (X'.seq Y) n o q tD
      (fun ζ Z => bX (ζ × υ) ((Hybrid.seqCtxR Y hY).reduceEnv Z)) := by
  have hE : (Hybrid.seqCtxR.timed (E := E) Y hY YT.step YT.stepCost).Erases
      (Hybrid.seqCtxR Y hY) :=
    Hybrid.seqCtxR.erase_timed Y hY _ _ fun u o' =>
      (congrFun (congrFun (congrArg Sys.step hYe) u) o').symm
  have hTB : (Hybrid.seqCtxR.timed (E := E) Y hY YT.step YT.stepCost).TimeBound t (t + 1) :=
    ⟨fun u e => by
      simp [Hybrid.seqCtxR.timed, Hybrid.seqCtxR.pre.tree.timed, SPTree.Timed.stepTime,
        SPTree.Timed.time],
     fun u o' => by
      have := hT u o'
      simp only [Hybrid.seqCtxR.timed, Hybrid.seqCtxR.post.tree.timed,
        SPTree.Timed.stepTime] at this ⊢
      omega⟩
  exact (EnvPullback.seqLeft.toCosted Y hY _ hE hTB).realizesTime_map trivial trivial
    (by simpa [EnvPullback.seqLeft.toCosted, CostCert.kSeq, Nat.add_assoc] using h)

/-! ## 6. Small examples -/

/-- The identity of the one-point port type has the grade `(1, 0)`. -/
example : costedAt 1 0 (𝟙 (⟨Unit⟩ : SysCat)) := costedAt_id _

/-- A counter: the output is the state, the state grows by one. -/
def counter : Sys ℕ Unit ℕ := ⟨0, fun n _ => SPComp.pure (n + 1, n)⟩

/-- The costed counter: a step from the state `n` costs `n`. -/
def counterT : Sys.Timed ℕ Unit ℕ := ⟨0, fun n _ => .ret (n + 1, n), fun n _ => n⟩

/-- The counter has the grade `(0, 1)`, from the potential `Φ n = n` with import `1`. -/
@[no_expose] def counterCert : CostCert counter 0 1 :=
  CostCert.ofPotential counterT
    (by simp [Sys.Timed.Erases, counter, counterT, SPTree.Timed.erase_ret, SPTree.compile_ret])
    (fun _ => True) id (a := 0) (b := 1) (d := 1) trivial (fun s e _ =>
      ⟨by simp [counterT, SPTree.Timed.stepTime, SPTree.Timed.time],
        by simp [counterT, SPTree.Timed.AllRet]⟩) fun _ _ _ => trivial

/-- An accumulator: the state counts the activations, the output adds the state to the
event. -/
def acc : Sys ℕ ℕ ℕ := ⟨0, fun s n => SPComp.pure (s + 1, s + n)⟩

/-- The costed accumulator: a step from the state `s` costs `2 * s + 1`. -/
def accT : Sys.Timed ℕ ℕ ℕ := ⟨0, fun s n => .ret (s + 1, s + n), fun s _ => 2 * s + 1⟩

/-- The accumulator has the grade `(1, 2)`. -/
@[no_expose] def accCert : CostCert acc 1 2 :=
  CostCert.ofPotential accT (by simp [Sys.Timed.Erases, acc, accT, SPTree.Timed.erase_ret,
      SPTree.compile_ret])
    (fun _ => True) id (a := 1) (b := 2) (d := 1) trivial (fun s e _ =>
      ⟨by simp [accT, SPTree.Timed.stepTime, SPTree.Timed.time],
        by simp [accT, SPTree.Timed.AllRet]⟩) fun _ _ _ => trivial

/-- The cascade of the counter and the accumulator: the grades add. -/
example : CostCert (counter.seq acc) (0 + 1 + CostCert.kSeq) (1 + 2) := counterCert.seq accCert

/-- The composite in `SysCat` is cost-bounded. -/
example : costed ((⟦⟨ℕ, counter⟩⟧ : (⟨Unit⟩ : SysCat) ⟶ ⟨ℕ⟩) ≫
    (⟦⟨ℕ, acc⟩⟧ : (⟨ℕ⟩ : SysCat) ⟶ ⟨ℕ⟩)) :=
  ⟨_, _, costedAt_comp ⟨_, rfl, ⟨counterCert⟩⟩ ⟨_, rfl, ⟨accCert⟩⟩⟩

/-- A one-state system whose step flips a coin. -/
def coin : Sys Unit Unit Bool :=
  ⟨(), fun _ _ => (SPTree.sample Bool inferInstance inferInstance fun b => .ret ((), b)).compile⟩

/-- The costed coin. -/
def coinT : Sys.Timed Unit Unit Bool :=
  ⟨(), fun _ _ => .sample Bool inferInstance inferInstance (fun _ => 0) fun b => .ret ((), b),
    fun _ _ => 0⟩

/-- The coin has the grade `(1, 0)`: one sampling node. -/
@[no_expose] def coinCert : CostCert coin 1 0 :=
  CostCert.ofTimeBound coinT (by simp [Sys.Timed.Erases, coin, coinT, SPTree.Timed.erase])
    (by simp [Sys.Timed.TimeBound, coinT, SPTree.Timed.stepTime, SPTree.Timed.time])
    fun _ _ _ => trivial

/-- The costed cascade of the counter and the accumulator at the states `3` and `5`: the
costs `3` and `2 * 5 + 1` of the two steps and the two units of `kSeq`. -/
example :
    SPTree.Timed.stepTime
      ((Sys.seq.timed counter acc counterT.step counterT.stepCost accT.step
          accT.stepCost).stepCost (3, 5) (),
        (Sys.seq.timed counter acc counterT.step counterT.stepCost accT.step
          accT.stepCost).step (3, 5) ()) = 16 := by
  simp [Sys.seq.timed, Sys.seq.step.tree.timed, counterT, accT, SPTree.Timed.stepTime,
    SPTree.Timed.delay, SPTree.Timed.bind, SPTree.Timed.time]

/-- One `sampleDist` node costs one unit, for every sub-distribution, a geometric one
included. -/
example (μ : SDistr ℕ) :
    SPTree.Timed.time (.sampleDist ℕ μ (fun _ => 0) (.ret : ℕ → SPTree.Timed ℕ)) = 1 := by
  simp [SPTree.Timed.time]

end

end CatCrypt.Crypto.UCCostSys
