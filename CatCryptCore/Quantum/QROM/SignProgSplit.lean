/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.StratLazy
public import CatCryptCore.Quantum.QROM.QSysReach
public import CatCryptCore.Quantum.QRealizesUpToBad

/-!
# The view as an affine function of a draw after a classical prefix

A quantum reactive system whose marked steps run a prefix instrument with a classical result
`c`, draw `w` from a law `ν c` and continue with `post c (f c w)` (`splitSys`). If the
prefixes selected by `sel` occur at most once in a run (`SplitOnce`), the acceptance
probability is affine in the law of the draw at the selected prefixes: a rest term plus the
average over the prefixes `c`, with weights `splitMass c`, of the average over the draw of a
conditional acceptance probability `splitAcc c`. The rest, the weights and the conditional
acceptance probabilities are explicit and do not depend on the draw at the selected prefixes.

The proof runs the system up to the first selected prefix (`splitPre`): its outcome is either
the final configuration or the selected prefix with the environment state and the number of
activations left. The joint run is this prefix run followed by the draw and the rest of the
run (`qloop_splitSys_eq`); after a selected prefix the state is spent, so the rest of the run
does not see the draw at selected prefixes.

## Main definitions

* `SplitData`, `splitSys`, `SplitOnce` — systems with a draw after a classical prefix
* `splitPre`, `splitTail`, `splitCont` — the run up to the first selected prefix and its
  continuation
* `splitRest`, `splitMass`, `splitAcc` — the terms of the affine form

## Main results

* `qloop_splitSys_eq` — the joint run as the run up to the first selected prefix followed by
  the draw and the rest of the run
* `viewAcc_splitSys_eq` — the acceptance probability in the affine form
* `viewAcc_splitSys_affine` — the affine form with its bounds
* `sampleLaw_bind_fst`, `sampleLaw_bind_snd` — a draw from a law on a product followed by a
  continuation of one component is a draw from the marginal
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Core CatCrypt.Prob
open CatCrypt.Quantum.ReactiveUC CatCrypt.Crypto.FiatShamirROM
open _root_.Quantum

noncomputable section

namespace CatCrypt.Quantum.QROM

/-! ## Systems with a draw after a classical prefix -/

section Split

/-- The data of a system with a draw after a classical prefix: a base system, the marked
steps, the prefix instrument of a marked step with classical result in `C`, and the
continuation of a marked step from the prefix and a value in `Y`. -/
structure SplitData (H τ E O C Y : Type) [Fintype H] (d : ℕ) where
  /-- The system that runs the steps that are not marked. -/
  base : QSys H τ E O d
  /-- The marked steps. -/
  mark : τ → E → Bool
  /-- The prefix of a marked step. -/
  pre : τ → E → SubInstrument (Fin d × H) (Fin d × H) C
  /-- The continuation of a marked step. -/
  post : C → Y → SubInstrument (Fin d × H) (Fin d × H) (τ × O)

variable {H τ ζ E O C Y W : Type} [Fintype H] [DecidableEq H] [Fintype W] {d : ℕ}

/-- The system whose marked steps run the prefix with result `c`, draw `w` from `ν c` and
continue with `post c (f c w)`; the other steps are those of the base system. -/
def splitSys (D : SplitData H τ E O C Y d) (ν : C → W → ℝ≥0) (hν : ∀ c, ∑ w, ν c w = 1)
    (f : C → W → Y) : QSys H τ E O d where
  init := D.base.init
  initReg := D.base.initReg
  step t e :=
    if D.mark t e then
      (D.pre t e).bind fun c => (sampleLaw (ν c) (hν c)).bind fun w => D.post c (f c w)
    else D.base.step t e

/-- The prefixes selected by `sel` occur at most once in a run: a selected prefix leaves a
spent state, spent states stay spent, and a marked step from a spent state has no selected
prefix. -/
structure SplitOnce (D : SplitData H τ E O C Y d) (sel : C → Prop) (spent : τ → Prop) :
    Prop where
  /-- A marked step from a spent state has no selected prefix. -/
  sel_fresh : ∀ t e c, D.mark t e = true → spent t → (D.pre t e).branch c ≠ 0 → ¬ sel c
  /-- A selected prefix leaves a spent state. -/
  post_spent : ∀ c y q, sel c → (D.post c y).branch q ≠ 0 → spent q.1
  /-- The steps of the base system keep spent states spent. -/
  step_spent : ∀ t e q, spent t → D.mark t e = false → (D.base.step t e).branch q ≠ 0 →
    spent q.1
  /-- The marked steps keep spent states spent. -/
  mark_spent : ∀ t e c y q, spent t → D.mark t e = true → (D.pre t e).branch c ≠ 0 →
    (D.post c y).branch q ≠ 0 → spent q.1

/-- Classical laws that are equal give the same subinstrument. -/
theorem sampleLaw_congr {A : Type} [Fintype A] [DecidableEq A] {μ μ' : W → ℝ≥0}
    (hμ : ∑ w, μ w = 1) (hμ' : ∑ w, μ' w = 1) (h : μ = μ') :
    (sampleLaw μ hμ : SubInstrument A A W) = sampleLaw μ' hμ' := by
  subst h
  rfl

open Classical in
/-- The run up to the first selected prefix, for `n` activations from the configuration
`(environment state, system state)`: its outcome is the final configuration (`Sum.inl`) when
no selected prefix occurs, and otherwise the selected prefix, the environment state after the
choice of the event and the number of activations left (`Sum.inr`). -/
def splitPre (D : SplitData H τ E O C Y d) (ν : C → W → ℝ≥0) (hν : ∀ c, ∑ w, ν c w = 1)
    (f : C → W → Y) (sel : C → Prop) (Z : QStrat ζ E O d) :
    ℕ → ζ × τ → SubInstrument (Fin d × H) (Fin d × H) ((ζ × τ) ⊕ (C × ζ × ℕ))
  | 0, c => SubInstrument.pure (.inl c)
  | n + 1, c =>
    ((Z.next c.1).frame H).bind fun a =>
      if D.mark c.2 a.2 then
        (D.pre c.2 a.2).bind fun x =>
          if sel x then SubInstrument.pure (.inr (x, a.1, n)) else
            (sampleLaw (ν x) (hν x)).bind fun w => (D.post x (f x w)).bind fun p =>
              ((Z.obs a.1 p.2).frame H).bind fun z => splitPre D ν hν f sel Z n (z, p.1)
      else
        (D.base.step c.2 a.2).bind fun p =>
          ((Z.obs a.1 p.2).frame H).bind fun z => splitPre D ν hν f sel Z n (z, p.1)

/-- The run after the prefix `x` on the value `y`, from the environment state `z` with `m`
activations left: the continuation `post x y`, the observation of its output and the joint
run of the system `splitSys D ν hν f`. -/
def splitTail (D : SplitData H τ E O C Y d) (ν : C → W → ℝ≥0) (hν : ∀ c, ∑ w, ν c w = 1)
    (f : C → W → Y) (Z : QStrat ζ E O d) (x : C) (z : ζ) (m : ℕ) (y : Y) :
    SubInstrument (Fin d × H) (Fin d × H) (ζ × τ) :=
  (D.post x y).bind fun p =>
    ((Z.obs z p.2).frame H).bind fun z' => qloop (splitSys D ν hν f) Z m (z', p.1)

/-- The continuation of the run up to the first selected prefix: nothing after a final
configuration, and the draw from `ν' x` followed by `splitTail` at the value `f' x w` after
the selected prefix `x`. -/
def splitCont (D : SplitData H τ E O C Y d) (ν : C → W → ℝ≥0) (hν : ∀ c, ∑ w, ν c w = 1)
    (f : C → W → Y) (ν' : C → W → ℝ≥0) (hν' : ∀ c, ∑ w, ν' c w = 1) (f' : C → W → Y)
    (Z : QStrat ζ E O d) :
    (ζ × τ) ⊕ (C × ζ × ℕ) → SubInstrument (Fin d × H) (Fin d × H) (ζ × τ)
  | .inl c => SubInstrument.pure c
  | .inr q => (sampleLaw (ν' q.1) (hν' q.1)).bind fun w =>
      splitTail D ν hν f Z q.1 q.2.1 q.2.2 (f' q.1 w)

/-- The step of `splitSys` (the unfolding lemma of `splitSys`). -/
theorem splitSys_step (D : SplitData H τ E O C Y d) (ν : C → W → ℝ≥0)
    (hν : ∀ c, ∑ w, ν c w = 1) (f : C → W → Y) (t : τ) (e : E) :
    (splitSys D ν hν f).step t e = if D.mark t e then
      (D.pre t e).bind fun c => (sampleLaw (ν c) (hν c)).bind fun w => D.post c (f c w)
    else D.base.step t e := rfl

/-- Spent states stay spent under the steps of `splitSys`. -/
theorem splitSys_keep (D : SplitData H τ E O C Y d) (ν : C → W → ℝ≥0)
    (hν : ∀ c, ∑ w, ν c w = 1) (f : C → W → Y) (sel : C → Prop) (spent : τ → Prop)
    (h : SplitOnce D sel spent) (s : τ) (e : E) (p : τ × O) (hs : spent s)
    (hp : ¬ spent p.1) : ((splitSys D ν hν f).step s e).branch p = 0 := by
  rw [splitSys_step]
  by_cases hm : D.mark s e = true
  · rw [ite_eq_left hm]
    refine branch_bind_eq_zero_of fun x hx => branch_bind_eq_zero_of fun w _ => ?_
    by_contra hne
    exact hp (h.mark_spent s e x _ p hs hm hx hne)
  · rw [ite_eq_right hm]
    by_contra hne
    exact hp (h.step_spent s e p hs (by simpa using hm) hne)

/-- From a spent state the steps of `splitSys` do not depend on the draw at selected
prefixes. -/
theorem splitSys_step_spent (D : SplitData H τ E O C Y d) (ν : C → W → ℝ≥0)
    (hν : ∀ c, ∑ w, ν c w = 1) (f : C → W → Y) (sel : C → Prop) (spent : τ → Prop)
    (h : SplitOnce D sel spent) (ν' : C → W → ℝ≥0) (hν' : ∀ c, ∑ w, ν' c w = 1)
    (f' : C → W → Y) (hagree : ∀ c, ¬ sel c → ν' c = ν c ∧ f' c = f c) (s : τ) (e : E)
    (hs : spent s) : (splitSys D ν' hν' f').step s e = (splitSys D ν hν f).step s e := by
  rw [splitSys_step, splitSys_step]
  by_cases hm : D.mark s e = true
  · rw [ite_eq_left hm, ite_eq_left hm]
    refine bind_congr_of_branch fun x hx => ?_
    obtain ⟨h1, h2⟩ := hagree x (h.sel_fresh s e x hm hs hx)
    rw [sampleLaw_congr (hν' x) (hν x) h1, h2]
  · rw [ite_eq_right hm, ite_eq_right hm]

/-- **The run up to the first selected prefix.** The joint run of `splitSys D ν' hν' f'` is
the run up to the first selected prefix, followed by the draw from `ν'` and the rest of the
run, when `ν'` and `f'` agree with `ν` and `f` off the selected prefixes. -/
theorem qloop_splitSys_eq (D : SplitData H τ E O C Y d) (ν : C → W → ℝ≥0)
    (hν : ∀ c, ∑ w, ν c w = 1) (f : C → W → Y) (sel : C → Prop) (spent : τ → Prop)
    (h : SplitOnce D sel spent) (ν' : C → W → ℝ≥0) (hν' : ∀ c, ∑ w, ν' c w = 1)
    (f' : C → W → Y) (hagree : ∀ c, ¬ sel c → ν' c = ν c ∧ f' c = f c)
    (Z : QStrat ζ E O d) :
    ∀ (n : ℕ) (z : ζ) (t : τ), qloop (splitSys D ν' hν' f') Z n (z, t) =
      (splitPre D ν hν f sel Z n (z, t)).bind (splitCont D ν hν f ν' hν' f' Z) := by
  intro n
  induction n with
  | zero => intro z t; simp only [qloop, splitPre, SubInstrument.pure_bind, splitCont]
  | succ n ih =>
    intro z t
    simp only [qloop, splitPre, SubInstrument.bind_assoc]
    refine congrArg _ (funext fun a => ?_)
    rw [splitSys_step]
    by_cases hm : D.mark t a.2 = true
    · rw [ite_eq_left hm, ite_eq_left hm]
      simp only [SubInstrument.bind_assoc]
      refine congrArg _ (funext fun x => ?_)
      by_cases hs : sel x
      · rw [ite_eq_left hs]
        simp only [SubInstrument.pure_bind, splitCont, splitTail]
        refine congrArg _ (funext fun w => bind_congr_of_branch fun p hp => ?_)
        refine congrArg _ (funext fun z' => ?_)
        exact qloop_eq_of_inv _ _ spent
          (fun s e p hs hp => splitSys_keep D ν' hν' f' sel spent h s e p hs hp)
          (fun s e hs => splitSys_step_spent D ν hν f sel spent h ν' hν' f' hagree s e hs)
          Z n z' p.1 (h.post_spent x _ p hs hp)
      · obtain ⟨h1, h2⟩ := hagree x hs
        rw [ite_eq_right hs]
        simp only [SubInstrument.bind_assoc, ih]
        rw [sampleLaw_congr (hν' x) (hν x) h1, h2]
    · rw [ite_eq_right hm, ite_eq_right hm]
      simp only [SubInstrument.bind_assoc, ih]

/-- The run up to the first selected prefix stops only at selected prefixes. -/
theorem splitPre_branch_inr (D : SplitData H τ E O C Y d) (ν : C → W → ℝ≥0)
    (hν : ∀ c, ∑ w, ν c w = 1) (f : C → W → Y) (sel : C → Prop) (Z : QStrat ζ E O d)
    (x : C) (hx : ¬ sel x) (z' : ζ) (m : ℕ) :
    ∀ (n : ℕ) (c : ζ × τ), (splitPre D ν hν f sel Z n c).branch (.inr (x, z', m)) = 0 := by
  intro n
  induction n with
  | zero => intro c; simp [splitPre]
  | succ n ih =>
    intro c
    simp only [splitPre]
    refine branch_bind_eq_zero_of fun a _ => ?_
    split
    · refine branch_bind_eq_zero_of fun y _ => ?_
      split
      · next hy => exact SubInstrument.branch_pure_of_ne (by intro he; cases he; exact hx hy)
      · exact branch_bind_eq_zero_of fun w _ => branch_bind_eq_zero_of fun p _ =>
          branch_bind_eq_zero_of fun z _ => ih _
    · exact branch_bind_eq_zero_of fun p _ => branch_bind_eq_zero_of fun z _ => ih _

/-! ## The readout -/

/-- The tests of the outcome of a Boolean measurement that accept at `true`. -/
def trueTest (X : Type) [Fintype X] : Bool → QTest X := fun b =>
  if b then QTest.trace X else QTest.zero X

/-- The acceptance probability of a Boolean measurement is the acceptance of `trueTest`. -/
theorem prTrue_eq_accept (P : CPComp d Bool) (ρ : DensityMatrix d) :
    P.prTrue ρ = accept P (trueTest (Fin d)) ρ.val := by
  simp [CPComp.prTrue_def, prTrue_Q, accept, trueTest, QTest.trace, QTest.zero]

/-- The test of a final configuration: discard the private register and apply the acceptance
measurement of `G` at the final environment state. -/
def splitEnd (G : QStratAcc ζ E O d) : ζ × τ → QTest (Fin d × H) := fun c =>
  QTest.comp ((discardRight (A := Fin d) (H := H)).bind fun _ => G.post c.1) (trueTest (Fin d))

/-- The initial state of the joint register: the initial state of `G` beside the initial basis
state `h₀` of the private register. -/
def splitInit (G : QStratAcc ζ E O d) (h₀ : H) : Matrix (Fin d × H) (Fin d × H) ℂ :=
  (appendBasis (A := Fin d) h₀).branch () G.init.val

/-- The acceptance probability against a system is the acceptance of the tests `splitEnd` after
its joint run, on the initial state of the joint register. -/
theorem viewAcc_eq_accept_splitEnd (S : QSys H τ E O d) (G : QStratAcc ζ E O d) :
    viewAcc S G = accept (qloop S G.strat G.strat.rounds (G.strat.init, S.init)) (splitEnd G)
      (splitInit G S.initReg) := by
  have hσ : (splitInit G S.initReg).PosSemidef :=
    (appendBasis (A := Fin d) S.initReg).posSemidef_branch_apply () G.init.psd
  rw [viewAcc, prTrue_eq_accept]
  simp only [qview, CPComp.qbind, SubInstrument.bind_assoc, SubInstrument.pure_bind]
  rw [accept_bind_unit _ _ _ G.init.psd]
  exact accept_bind _ _ _ hσ

/-- The unnormalised state of the joint register at the outcome `o` of the run up to the first
selected prefix. -/
def splitState (D : SplitData H τ E O C Y d) (ν : C → W → ℝ≥0) (hν : ∀ c, ∑ w, ν c w = 1)
    (f : C → W → Y) (sel : C → Prop) (G : QStratAcc ζ E O d) (o : (ζ × τ) ⊕ (C × ζ × ℕ)) :
    Matrix (Fin d × H) (Fin d × H) ℂ :=
  (splitPre D ν hν f sel G.strat G.strat.rounds (G.strat.init, D.base.init)).branch o
    (splitInit G D.base.initReg)

/-- **The rest term**: the acceptance probability of the runs without a selected prefix. -/
def splitRest (D : SplitData H τ E O C Y d) (ν : C → W → ℝ≥0) (hν : ∀ c, ∑ w, ν c w = 1)
    (f : C → W → Y) (sel : C → Prop) (G : QStratAcc ζ E O d) : ℝ≥0∞ :=
  ∑' c : ζ × τ, (splitEnd G c).toFun (splitState D ν hν f sel G (.inl c))

/-- **The weight of the prefix `x`**: the probability that the run reaches `x` as its first
selected prefix. -/
def splitMass (D : SplitData H τ E O C Y d) (ν : C → W → ℝ≥0) (hν : ∀ c, ∑ w, ν c w = 1)
    (f : C → W → Y) (sel : C → Prop) (G : QStratAcc ζ E O d) (x : C) : ℝ≥0∞ :=
  ∑' q : ζ × ℕ, (QTest.trace (Fin d × H)).toFun (splitState D ν hν f sel G (.inr (x, q)))

/-- The probability that the run reaches `x` as its first selected prefix and accepts when the
draw gives the value `y`. -/
def splitNum (D : SplitData H τ E O C Y d) (ν : C → W → ℝ≥0) (hν : ∀ c, ∑ w, ν c w = 1)
    (f : C → W → Y) (sel : C → Prop) (G : QStratAcc ζ E O d) (x : C) (y : Y) : ℝ≥0∞ :=
  ∑' q : ζ × ℕ, accept (splitTail D ν hν f G.strat x q.1 q.2 y) (splitEnd G)
    (splitState D ν hν f sel G (.inr (x, q)))

/-- **The conditional acceptance probability** at the selected prefix `x` and the value `y`. -/
def splitAcc (D : SplitData H τ E O C Y d) (ν : C → W → ℝ≥0) (hν : ∀ c, ∑ w, ν c w = 1)
    (f : C → W → Y) (sel : C → Prop) (G : QStratAcc ζ E O d) (x : C) (y : Y) : ℝ≥0∞ :=
  splitNum D ν hν f sel G x y / splitMass D ν hν f sel G x

/-- The states at the outcomes of the run up to the first selected prefix are positive
semidefinite. -/
theorem splitState_psd (D : SplitData H τ E O C Y d) (ν : C → W → ℝ≥0)
    (hν : ∀ c, ∑ w, ν c w = 1) (f : C → W → Y) (sel : C → Prop) (G : QStratAcc ζ E O d)
    (o : (ζ × τ) ⊕ (C × ζ × ℕ)) : (splitState D ν hν f sel G o).PosSemidef :=
  (splitPre D ν hν f sel G.strat G.strat.rounds (G.strat.init, D.base.init)).posSemidef_branch_apply
    o ((appendBasis (A := Fin d) D.base.initReg).posSemidef_branch_apply () G.init.psd)

/-- The traces of the states at the outcomes of the run up to the first selected prefix sum to
at most one. -/
theorem tsum_splitState_le (D : SplitData H τ E O C Y d) (ν : C → W → ℝ≥0)
    (hν : ∀ c, ∑ w, ν c w = 1) (f : C → W → Y) (sel : C → Prop) (G : QStratAcc ζ E O d) :
    ∑' o, (QTest.trace (Fin d × H)).toFun (splitState D ν hν f sel G o) ≤ 1 := by
  have hσ : (splitInit G D.base.initReg).PosSemidef :=
    (appendBasis (A := Fin d) D.base.initReg).posSemidef_branch_apply () G.init.psd
  calc ∑' o, (QTest.trace (Fin d × H)).toFun (splitState D ν hν f sel G o)
      ≤ ENNReal.ofReal (splitInit G D.base.initReg).trace.re := tsum_ofReal_trace_le _ hσ
    _ ≤ ∑' u : Unit, ENNReal.ofReal
          ((appendBasis (A := Fin d) D.base.initReg).branch u G.init.val).trace.re :=
        le_tsum (f := fun u : Unit => ENNReal.ofReal
          ((appendBasis (A := Fin d) D.base.initReg).branch u G.init.val).trace.re) ()
    _ ≤ ENNReal.ofReal G.init.val.trace.re := tsum_ofReal_trace_le _ G.init.psd
    _ = 1 := by simp [G.init.tr_one]

/-- The rest term and the weights sum to at most one. -/
theorem splitRest_add_sum_splitMass_le [Fintype C] (D : SplitData H τ E O C Y d) (ν : C → W → ℝ≥0)
    (hν : ∀ c, ∑ w, ν c w = 1) (f : C → W → Y) (sel : C → Prop) (G : QStratAcc ζ E O d) :
    splitRest D ν hν f sel G + ∑ c, splitMass D ν hν f sel G c ≤ 1 := by
  set T : (ζ × τ) ⊕ (C × ζ × ℕ) → ℝ≥0∞ := fun o =>
    (QTest.trace (Fin d × H)).toFun (splitState D ν hν f sel G o) with hT
  have h1 : splitRest D ν hν f sel G ≤ ∑' c, T (.inl c) :=
    tsum_le_tsum fun c => (splitEnd G c).le_trace _ (splitState_psd D ν hν f sel G _)
  have h2 : ∑ c, splitMass D ν hν f sel G c = ∑' q, T (.inr q) := by
    rw [tsum_prod', tsum_fintype]
    rfl
  calc splitRest D ν hν f sel G + ∑ c, splitMass D ν hν f sel G c
      ≤ ∑' c, T (.inl c) + ∑' q, T (.inr q) := add_le_add h1 h2.le
    _ = ∑' o, T o := (Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable).symm
    _ ≤ 1 := tsum_splitState_le D ν hν f sel G

/-- The weight of a prefix that is not selected is zero. -/
theorem splitMass_eq_zero (D : SplitData H τ E O C Y d) (ν : C → W → ℝ≥0)
    (hν : ∀ c, ∑ w, ν c w = 1) (f : C → W → Y) (sel : C → Prop) (G : QStratAcc ζ E O d)
    (x : C) (hx : ¬ sel x) : splitMass D ν hν f sel G x = 0 := by
  simp [splitMass, splitState, splitPre_branch_inr D ν hν f sel G.strat x hx, QTest.map_zero]

/-- The acceptance at a selected prefix is at most its weight. -/
theorem splitNum_le_splitMass (D : SplitData H τ E O C Y d) (ν : C → W → ℝ≥0)
    (hν : ∀ c, ∑ w, ν c w = 1) (f : C → W → Y) (sel : C → Prop) (G : QStratAcc ζ E O d)
    (x : C) (y : Y) : splitNum D ν hν f sel G x y ≤ splitMass D ν hν f sel G x :=
  tsum_le_tsum fun _ => accept_le_trace _ _ (splitState_psd D ν hν f sel G _)

/-- The conditional acceptance probabilities are at most one. -/
theorem splitAcc_le_one (D : SplitData H τ E O C Y d) (ν : C → W → ℝ≥0)
    (hν : ∀ c, ∑ w, ν c w = 1) (f : C → W → Y) (sel : C → Prop) (G : QStratAcc ζ E O d)
    (x : C) (y : Y) : splitAcc D ν hν f sel G x y ≤ 1 :=
  ENNReal.div_le_of_le_mul (by simpa using splitNum_le_splitMass D ν hν f sel G x y)

/-- The weight times the conditional acceptance probability is the acceptance at the prefix. -/
theorem splitMass_mul_splitAcc (D : SplitData H τ E O C Y d) (ν : C → W → ℝ≥0)
    (hν : ∀ c, ∑ w, ν c w = 1) (f : C → W → Y) (sel : C → Prop) (G : QStratAcc ζ E O d)
    (x : C) (y : Y) :
    splitMass D ν hν f sel G x * splitAcc D ν hν f sel G x y = splitNum D ν hν f sel G x y := by
  by_cases h0 : splitMass D ν hν f sel G x = 0
  · have hn : splitNum D ν hν f sel G x y = 0 :=
      nonpos_iff_eq_zero.mp (h0 ▸ splitNum_le_splitMass D ν hν f sel G x y)
    simp [h0, hn]
  · have hle : splitMass D ν hν f sel G x ≤ 1 :=
      (tsum_comp_le_tsum_of_injective (f := fun q : ζ × ℕ => Sum.inr (x, q))
        (fun a b hab => by simpa using hab) _).trans (tsum_splitState_le D ν hν f sel G)
    exact ENNReal.mul_div_cancel h0 (ne_top_of_le_ne_top ENNReal.one_ne_top hle)

/-- The acceptance after a draw from a classical law is the average of the acceptances of the
continuations. -/
theorem accept_sampleLaw_bind {A B β : Type} [Fintype A] [DecidableEq A] [Fintype B]
    (μ : W → ℝ≥0) (hμ : ∑ w, μ w = 1) (g : W → SubInstrument A B β) (ψ : β → QTest B)
    {σ : Matrix A A ℂ} (hσ : σ.PosSemidef) :
    accept ((sampleLaw μ hμ).bind g) ψ σ = ∑ w, (μ w : ℝ≥0∞) * accept (g w) ψ σ := by
  rw [accept_bind _ _ _ hσ, accept_sampleLaw _ _ _ hσ]
  rfl

/-- **The acceptance probability in the affine form.** For every law `ν'` and every map `f'` of
the draw that agree with `ν` and `f` off the selected prefixes, the acceptance probability is
the rest term plus the average over the selected prefixes of the average over the draw of the
conditional acceptance probability. -/
theorem viewAcc_splitSys_eq [Fintype C] (D : SplitData H τ E O C Y d) (ν : C → W → ℝ≥0)
    (hν : ∀ c, ∑ w, ν c w = 1) (f : C → W → Y) (sel : C → Prop) (spent : τ → Prop)
    (h : SplitOnce D sel spent) (G : QStratAcc ζ E O d) (ν' : C → W → ℝ≥0)
    (hν' : ∀ c, ∑ w, ν' c w = 1) (f' : C → W → Y)
    (hagree : ∀ c, ¬ sel c → ν' c = ν c ∧ f' c = f c) :
    viewAcc (splitSys D ν' hν' f') G = splitRest D ν hν f sel G +
      ∑ c, splitMass D ν hν f sel G c *
        ∑ w, (ν' c w : ℝ≥0∞) * splitAcc D ν hν f sel G c (f' c w) := by
  have hσ : (splitInit G D.base.initReg).PosSemidef :=
    (appendBasis (A := Fin d) D.base.initReg).posSemidef_branch_apply () G.init.psd
  rw [viewAcc_eq_accept_splitEnd, show (splitSys D ν' hν' f').init = D.base.init from rfl,
    show (splitSys D ν' hν' f').initReg = D.base.initReg from rfl,
    qloop_splitSys_eq D ν hν f sel spent h ν' hν' f' hagree, accept_bind _ _ _ hσ, accept,
    Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
  congr 1
  · exact tsum_congr fun c => accept_pure _ _ _
  · rw [tsum_prod', tsum_fintype]
    refine Finset.sum_congr rfl fun x _ => ?_
    calc ∑' q : ζ × ℕ, (QTest.comp (splitCont D ν hν f ν' hν' f' G.strat (.inr (x, q)))
            (splitEnd G)).toFun (splitState D ν hν f sel G (.inr (x, q)))
        = ∑' q : ζ × ℕ, ∑ w, (ν' x w : ℝ≥0∞) *
            accept (splitTail D ν hν f G.strat x q.1 q.2 (f' x w)) (splitEnd G)
              (splitState D ν hν f sel G (.inr (x, q))) :=
          tsum_congr fun q => accept_sampleLaw_bind _ _ _ _ (splitState_psd D ν hν f sel G _)
      _ = ∑ w, (ν' x w : ℝ≥0∞) * splitNum D ν hν f sel G x (f' x w) := by
          rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
          simp only [splitNum, ENNReal.tsum_mul_left]
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [mul_left_comm, splitMass_mul_splitAcc]

/-- **The view is affine in the law of a draw.** If the selected prefixes occur at most once,
then for every law `ν'` and every map `f'` of the draw that agree with `ν` and `f` off the
selected prefixes, the acceptance probability is
`splitRest + ∑ c, splitMass c * ∑ w, ν' c w * splitAcc c (f' c w)`, where the rest term and
the weights sum to at most one, the conditional acceptance probabilities are at most one and
the weights vanish off the selected prefixes. -/
theorem viewAcc_splitSys_affine [Fintype C] (D : SplitData H τ E O C Y d) (ν : C → W → ℝ≥0)
    (hν : ∀ c, ∑ w, ν c w = 1) (f : C → W → Y) (sel : C → Prop) (spent : τ → Prop)
    (h : SplitOnce D sel spent) (G : QStratAcc ζ E O d) :
    splitRest D ν hν f sel G + ∑ c, splitMass D ν hν f sel G c ≤ 1 ∧
      (∀ c y, splitAcc D ν hν f sel G c y ≤ 1) ∧
      (∀ c, ¬ sel c → splitMass D ν hν f sel G c = 0) ∧
      ∀ (ν' : C → W → ℝ≥0) (hν' : ∀ c, ∑ w, ν' c w = 1) (f' : C → W → Y),
        (∀ c, ¬ sel c → ν' c = ν c ∧ f' c = f c) →
        viewAcc (splitSys D ν' hν' f') G = splitRest D ν hν f sel G +
          ∑ c, splitMass D ν hν f sel G c *
            ∑ w, (ν' c w : ℝ≥0∞) * splitAcc D ν hν f sel G c (f' c w) :=
  ⟨splitRest_add_sum_splitMass_le D ν hν f sel G, splitAcc_le_one D ν hν f sel G,
    splitMass_eq_zero D ν hν f sel G,
    fun ν' hν' f' hagree => viewAcc_splitSys_eq D ν hν f sel spent h G ν' hν' f' hagree⟩

end Split

/-! ## Marginals of a classical law -/

section Marginal

variable {A B β W₁ W₂ : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype W₁] [Fintype W₂]

/-- **The first marginal.** A draw from a law on `W₁ × W₂` followed by a continuation of the
first component is a draw from the first marginal `μ₁` followed by the continuation. -/
theorem sampleLaw_bind_fst (μ : W₁ × W₂ → ℝ≥0) (hμ : ∑ w, μ w = 1) (μ₁ : W₁ → ℝ≥0)
    (hμ₁ : ∑ a, μ₁ a = 1) (hm : ∀ a, ∑ b, μ (a, b) = μ₁ a) (k : W₁ → SubInstrument A B β) :
    ((sampleLaw μ hμ : SubInstrument A A (W₁ × W₂)).bind fun w => k w.1) =
      (sampleLaw μ₁ hμ₁).bind k := by
  refine DSubInstrument.ext <| funext fun c => LinearMap.ext fun ρ => ?_
  rw [SubInstrument.bind, SubInstrument.bind, DSubInstrument.branch_bind_apply,
    DSubInstrument.branch_bind_apply, tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [sampleLaw_branch, map_smul, ← Finset.sum_smul, ← Complex.ofReal_sum,
    ← NNReal.coe_sum, hm]

/-- **The second marginal.** A draw from a law on `W₁ × W₂` followed by a continuation of the
second component is a draw from the second marginal `μ₂` followed by the continuation. -/
theorem sampleLaw_bind_snd (μ : W₁ × W₂ → ℝ≥0) (hμ : ∑ w, μ w = 1) (μ₂ : W₂ → ℝ≥0)
    (hμ₂ : ∑ b, μ₂ b = 1) (hm : ∀ b, ∑ a, μ (a, b) = μ₂ b) (k : W₂ → SubInstrument A B β) :
    ((sampleLaw μ hμ : SubInstrument A A (W₁ × W₂)).bind fun w => k w.2) =
      (sampleLaw μ₂ hμ₂).bind k := by
  refine DSubInstrument.ext <| funext fun c => LinearMap.ext fun ρ => ?_
  rw [SubInstrument.bind, SubInstrument.bind, DSubInstrument.branch_bind_apply,
    DSubInstrument.branch_bind_apply, tsum_fintype, tsum_fintype, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [sampleLaw_branch, map_smul, ← Finset.sum_smul, ← Complex.ofReal_sum,
    ← NNReal.coe_sum, hm]

end Marginal

end CatCrypt.Quantum.QROM
