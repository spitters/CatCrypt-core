/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QRealizesStep
public import CatCryptCore.Quantum.ClassicalLiftSys
public import CatCryptCore.Crypto.SDistrLift
public import CatCryptCore.Quantum.BehavioralLift

/-!
# The behavioural strategy of a quantum environment with memory

A quantum environment that exchanges classical events and outputs with a system and keeps a
quantum register across activations has a classical strategy with the same statistics against
every system that acts on the register by scalars. The state of the strategy is the classical
state of the environment together with the unnormalised state of the register; each instrument
of the environment is sampled with its Born weight, the trace of the branch divided by the
trace of the state, and lost trace moves to an absorbing state, so the strategy is lossless.

## Main definitions

* `BornStrat.ev`: the expectation of a function under a sub-distribution.
* `BornStrat.bornD`: the Born sample of a subinstrument on an unnormalised state.
* `BornStrat.bStrat`: the behavioural strategy of two families of subinstruments.
* `BornStrat.bVal`: the value of a family of tests at a state of the strategy.

## Main results

* `BornStrat.trW_mul_ev_total_bornD`: the trace of a state times an expectation over the Born
  sample is the sum over the outcomes weighted by the traces of the branches.
* `BornStrat.accept_ofSDistr_bind`: the acceptance after a classical sample.
* `BornStrat.accept_qloopQ_frame`: the acceptance of tests after the joint run of an
  environment with memory and the lift of a heap-independent system, beside a reference
  register, is the trace of the input times the expected value of the tests after the
  classical run of the behavioural strategy.

## References

* F. Song, *A Note on Quantum Security for Post-Quantum Cryptography*, PQCrypto 2014.
* D. Unruh, *Universally Composable Quantum Multi-Party Computation*, EUROCRYPT 2010.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Quantum.BornStrat

open CatCrypt.Core CatCrypt.Prob
open CatCrypt.Crypto.UCTransparent CatCrypt.Quantum.ReactiveUC CatCrypt.Quantum.ClassicalLiftSys
open CatCrypt.Crypto.SDistrLift
open _root_.Quantum (SubInstrument)
open _root_.Quantum.SubInstrument (ofSDistr)
open Matrix
open scoped ENNReal ComplexOrder

/-! ## Expectations of sub-distributions -/

section Expect

variable {α β : Type}

/-- The expectation of `g` under the sub-distribution `μ`. -/
def ev (μ : SDistr α) (g : α → ℝ≥0∞) : ℝ≥0∞ := ∑' a, μ (some a) * g a

/-- The expectation under a bind is the iterated expectation. -/
theorem ev_bind (μ : SDistr α) (k : α → SDistr β) (g : β → ℝ≥0∞) :
    ev (μ.bind k) g = ev μ fun a => ev (k a) g := by
  simp only [ev, SDistr.bind_apply_some', ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left,
    mul_assoc]
  exact tsum_comm

/-- The expectation under a point mass is the value at the point. -/
theorem ev_pure (a : α) (g : α → ℝ≥0∞) : ev (SDistr.pure a) g = g a := by
  classical
  rw [ev, tsum_eq_single a fun b hb => by simp [SDistr.pure_apply_some, Ne.symm hb]]
  simp [SDistr.pure_apply_some]

/-- The expectation of the zero function is `0`. -/
theorem ev_zero (μ : SDistr α) : ev μ (fun _ => 0) = 0 := by
  simp [ev]

/-- The lossless sub-distribution that maps the values of `μ` by `F` and sends the missing mass
of `μ` to the value `dflt`. -/
def total (μ : SDistr α) (dflt : β) (F : α → β) : SDistr β :=
  PMF.map (fun x : Option α => some (x.elim dflt F)) μ

/-- `total` has no missing mass. -/
theorem total_apply_none (μ : SDistr α) (dflt : β) (F : α → β) : total μ dflt F none = 0 := by
  simp [total, PMF.map_apply]

/-- The expectation under `total`. -/
theorem ev_total (μ : SDistr α) (dflt : β) (F : α → β) (g : β → ℝ≥0∞) :
    ev (total μ dflt F) g = μ none * g dflt + ev μ fun a => g (F a) := by
  classical
  have key : ∀ x : Option α,
      ∑' b, (if some b = some (x.elim dflt F) then μ x else 0) * g b =
        μ x * g (x.elim dflt F) := by
    intro x
    rw [tsum_eq_single (x.elim dflt F) fun b hb => by simp [hb]]
    simp
  simp only [ev, total, PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  grind [SDistr.tsum_option_eq_add]

/-- A sampled sub-distribution without missing mass never fails. -/
theorem sdistrToSPComp_noFail (μ : SDistr α) (h0 : μ none = 0) :
    CatCrypt.Crypto.SPComp.NoFail (sdistrToSPComp μ) := by
  intro h
  simp [sdistrToSPComp, SDistr.bind, PMF.bind_apply, SDistr.tsum_option_eq_add, h0,
    SDistr.pure_apply_none]

/-- Sampling a sub-distribution and running from the empty heap gives the sub-distribution. -/
theorem heapFree_sample (μ : SDistr α) : heapFree (sdistrToSPComp μ) = μ :=
  heapFree_eq_of_forall fun _ => rfl

end Expect

/-! ## Born sampling on an unnormalised state -/

section Born

variable {A : Type} [Fintype A] {α β : Type}

/-- The trace of a matrix as a weight. -/
def trW (X : Matrix A A ℂ) : ℝ≥0∞ := ENNReal.ofReal X.trace.re

/-- A branch of a subinstrument does not increase the trace weight. -/
theorem trW_branch_le {B : Type} [Fintype B] (p : SubInstrument A B α) (a : α) {σ : Matrix A A ℂ}
    (hσ : σ.PosSemidef) : trW (p.branch a σ) ≤ trW σ :=
  (le_tsum (fun a => ENNReal.ofReal (p.branch a σ).trace.re) a).trans (tsum_ofReal_trace_le p hσ)

open Classical in
/-- The Born weight of the outcome `a` of `p` on the unnormalised state `σ`. -/
def bornW (p : SubInstrument A A α) (σ : Matrix A A ℂ) (a : α) : ℝ≥0∞ :=
  if σ.PosSemidef then trW (p.branch a σ) / trW σ else 0

/-- The Born weights sum to at most `1`. -/
theorem tsum_bornW_le (p : SubInstrument A A α) (σ : Matrix A A ℂ) :
    ∑' a, bornW p σ a ≤ 1 := by
  unfold bornW
  split_ifs with hσ
  · simp only [div_eq_mul_inv]
    rw [ENNReal.tsum_mul_right, ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact tsum_ofReal_trace_le p hσ)
  · simp

/-- The outcome of `p` on the unnormalised state `σ` with its Born weight, together with the
unnormalised state after the outcome. -/
def bornD (p : SubInstrument A A α) (σ : Matrix A A ℂ) : SDistr (α × Matrix A A ℂ) :=
  (subDistr (bornW p σ) (tsum_bornW_le p σ)).bind fun a => SDistr.pure (a, p.branch a σ)

/-- The trace weight of `σ` times an expectation over the lossless Born sample is the sum over
the outcomes weighted by the traces of the branches. -/
theorem trW_mul_ev_total_bornD (p : SubInstrument A A α) {σ : Matrix A A ℂ}
    (hσ : σ.PosSemidef) (dflt : β) (F : α × Matrix A A ℂ → β) (g : β → ℝ≥0∞)
    (h0 : g dflt = 0) :
    trW σ * ev (total (bornD p σ) dflt F) g =
      ∑' a, trW (p.branch a σ) * g (F (a, p.branch a σ)) := by
  rw [ev_total, h0, mul_zero, zero_add, bornD, ev_bind, ev, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => ?_
  rw [ev_pure, subDistr_some, show bornW p σ a = trW (p.branch a σ) / trW σ from
    ite_eq_left_of_eq_true _ _ (eq_true hσ), ← mul_assoc, ENNReal.mul_div_cancel' ?_ ?_]
  · intro h
    exact le_antisymm ((trW_branch_le p a hσ).trans h.le) zero_le
  · intro h
    exact absurd h ENNReal.ofReal_ne_top

end Born

/-! ## The behavioural strategy -/

section Behav

variable {A : Type} [Fintype A] {ζ E O τ : Type}

/-- States of the behavioural strategy: a classical state with an unnormalised register state,
or `none` after lost trace. -/
abbrev BState (ζ A : Type) : Type := Option (ζ × Matrix A A ℂ)

/-- The choice of the next event: the Born sample of the instrument `N z` on the register
state; lost trace moves to `none` with the event `e₀`. -/
def bNext (N : ζ → SubInstrument A A (ζ × E)) (e₀ : E) : BState ζ A → SDistr (BState ζ A × E)
  | none => SDistr.pure (none, e₀)
  | some s => total (bornD (N s.1) s.2) (none, e₀) fun x => (some (x.1.1, x.2), x.1.2)

/-- The observation of an output: the Born sample of the instrument `Ob z o` on the register
state; lost trace moves to `none`. -/
def bObs (Ob : ζ → O → SubInstrument A A ζ) : BState ζ A → O → SDistr (BState ζ A)
  | none, _ => SDistr.pure none
  | some s, o => total (bornD (Ob s.1 o) s.2) none some

/-- The choice of the next event has no missing mass. -/
theorem bNext_apply_none (N : ζ → SubInstrument A A (ζ × E)) (e₀ : E) (s : BState ζ A) :
    bNext N e₀ s none = 0 := by
  cases s
  · exact SDistr.pure_apply_none _
  · exact total_apply_none _ _ _

/-- The observation has no missing mass. -/
theorem bObs_apply_none (Ob : ζ → O → SubInstrument A A ζ) (s : BState ζ A) (o : O) :
    bObs Ob s o none = 0 := by
  cases s
  · exact SDistr.pure_apply_none _
  · exact total_apply_none _ _ _

/-- The **behavioural strategy** of the instruments `N` and `Ob`: a classical strategy whose
state carries the unnormalised register state, samples each outcome with its Born weight and
moves lost trace to the state `none`. -/
def bStrat (N : ζ → SubInstrument A A (ζ × E)) (Ob : ζ → O → SubInstrument A A ζ) (e₀ : E)
    (n : ℕ) (s₀ : BState ζ A) : Strat (BState ζ A) E O where
  rounds := n
  init := s₀
  next s := sdistrToSPComp (bNext N e₀ s)
  obs s o := sdistrToSPComp (bObs Ob s o)
  next_noFail s := sdistrToSPComp_noFail _ (bNext_apply_none N e₀ s)
  obs_noFail s o := sdistrToSPComp_noFail _ (bObs_apply_none Ob s o)

open Classical in
/-- The value of the tests `φ` at a state of the behavioural strategy: the test on the register
state divided by its trace. -/
def bVal (φ : ζ → QTest A) : BState ζ A → ℝ≥0∞
  | none => 0
  | some s => if s.2.PosSemidef then (φ s.1).toFun s.2 / trW s.2 else 0

/-- The value of a test is at most `1`. -/
theorem bVal_le_one (φ : ζ → QTest A) (s : BState ζ A) : bVal φ s ≤ 1 := by
  rcases s with _ | s
  · exact zero_le
  · simp only [bVal]
    split_ifs with h
    · exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact (φ s.1).le_trace _ h)
    · exact zero_le

/-- The trace weight times the value of a test is the test. -/
theorem trW_mul_bVal (φ : ζ → QTest A) (z : ζ) {σ : Matrix A A ℂ} (hσ : σ.PosSemidef) :
    trW σ * bVal φ (some (z, σ)) = (φ z).toFun σ := by
  rw [show bVal φ (some (z, σ)) = (φ z).toFun σ / trW σ from
    ite_eq_left_of_eq_true _ _ (eq_true hσ), ENNReal.mul_div_cancel' ?_ ?_]
  · intro h
    exact le_antisymm (((φ z).le_trace _ hσ).trans h.le) zero_le
  · intro h
    exact absurd h ENNReal.ofReal_ne_top

variable (S : Sys τ E O) (N : ζ → SubInstrument A A (ζ × E)) (Ob : ζ → O → SubInstrument A A ζ)
  (e₀ : E) (n₀ : ℕ) (s₀ : BState ζ A)

/-- One activation of the run of the behavioural strategy against a heap-independent system,
from the empty heap. -/
theorem heapFree_loop_bStrat_succ (hS : S.HeapPure) (bad : τ → Bool) (n : ℕ) (s : BState ζ A)
    (t : τ) (b : Bool) :
    heapFree (loop S bad (bStrat N Ob e₀ n₀ s₀) (n + 1) (s, t, b)) =
      (bNext N e₀ s).bind fun a => (heapFree (S.step t a.2)).bind fun p =>
        (bObs Ob a.1 p.2).bind fun s' =>
          heapFree (loop S bad (bStrat N Ob e₀ n₀ s₀) n (s', p.1, b || bad p.1)) := by
  simp only [loop, bStrat, heapFree_bind (sdistrToSPComp_isPure _), heapFree_bind (hS _ _),
    heapFree_sample]

/-- From the state `none` every test has value `0` at the end of the run. -/
theorem ev_loop_none (hS : S.HeapPure) (bad : τ → Bool) (φ : ζ → QTest A) (n : ℕ) :
    ∀ (t : τ) (b : Bool), ev (heapFree (loop S bad (bStrat N Ob e₀ n₀ s₀) n (none, t, b)))
      (fun c => bVal φ c.1) = 0 := by
  induction n with
  | zero =>
    intro t b
    simp only [loop, heapFree_pure, ev_pure]
    rfl
  | succ n ih =>
    intro t b
    rw [heapFree_loop_bStrat_succ S N Ob e₀ n₀ s₀ hS]
    simp only [ev_bind, bNext, bObs, ev_pure, ih, ev_zero]

end Behav

/-! ## Acceptance after lifted steps -/

section Accept

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {α β : Type}

/-- The acceptance after a sequence, as a sum over the first outcome. -/
theorem accept_bind_tsum (p : SubInstrument A B α) (k : α → SubInstrument B C β)
    (ψ : β → QTest C) {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) :
    accept (p.bind k) ψ ρ = ∑' a, accept (k a) ψ (p.branch a ρ) :=
  accept_bind p k ψ hρ

/-- The acceptance after `pure c` is the test at `c`. -/
theorem accept_pure (c : α) (ψ : α → QTest A) (ρ : Matrix A A ℂ) :
    accept (SubInstrument.pure c : SubInstrument A A α) ψ ρ = (ψ c).toFun ρ := by
  rw [accept, tsum_eq_single c fun b hb => by
    rw [SubInstrument.branch_pure_of_ne hb, LinearMap.zero_apply]
    exact (ψ b).map_zero, SubInstrument.branch_pure_self]
  rfl

/-- The acceptance after an instrument with one outcome. -/
theorem accept_pre (P : SubInstrument A B Unit) (k : SubInstrument B C β) (ψ : β → QTest C)
    {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) :
    accept (P.bind fun _ => k) ψ ρ = accept k ψ (P.branch () ρ) := by
  rw [accept_bind_tsum _ _ _ hρ, tsum_fintype, Fintype.sum_unique]

/-- The acceptance after a classical sample is the weighted sum of the acceptances. -/
theorem accept_ofSDistr_bind (μ : SDistr α) (k : α → SubInstrument A B β) (ψ : β → QTest B)
    {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) :
    accept ((ofSDistr μ : SubInstrument A A α).bind k) ψ ρ =
      ∑' a, μ (some a) * accept (k a) ψ ρ := by
  rw [accept_bind_tsum _ _ _ hρ]
  refine tsum_congr fun a => ?_
  have h := (QTest.comp (k a) ψ).map_smul (μ (some a)).toNNReal ρ hρ
  rw [ENNReal.coe_toNNReal (PMF.apply_ne_top μ _)] at h
  exact h

end Accept

/-! ## The run of a lifted system against an environment with memory -/

section Run

open CatCrypt.Crypto.UCConcrete (Env)

variable {K R : Type} [Fintype K] [Fintype R] {τ ζ E O : Type} {d : ℕ}

/-- The event choice of `Z` on the joint register with the reference register `R`. -/
def envN (Z : QStratQ K ζ E O d) (R : Type) [Fintype R] (z : ζ) :
    SubInstrument (((Fin d × Unit) × K) × R) (((Fin d × Unit) × K) × R) (ζ × E) :=
  (envPlace Unit (Z.next z)).frame R

/-- The observation of `Z` on the joint register with the reference register `R`. -/
def envOb (Z : QStratQ K ζ E O d) (R : Type) [Fintype R] (z : ζ) (o : O) :
    SubInstrument (((Fin d × Unit) × K) × R) (((Fin d × Unit) × K) × R) ζ :=
  (envPlace Unit (Z.obs z o)).frame R

/-- **The run as a classical run.** The acceptance of tests after the joint run of an
environment with memory and the lift of a heap-independent system, on the unnormalised input
`σ`, is the trace of `σ` times the expected value of the tests after the classical run of the
behavioural strategy of the environment against the system. -/
theorem accept_qloopQ_frame {S : Sys τ E O} (hS : S.HeapPure) (Z : QStratQ K ζ E O d) (e₀ : E)
    (φ : ζ → QTest (((Fin d × Unit) × K) × R)) (bad : τ → Bool) (n₀ : ℕ)
    (s₀ : BState ζ (((Fin d × Unit) × K) × R)) (n : ℕ) :
    ∀ (z : ζ) (t : τ) (b : Bool) (σ : Matrix (((Fin d × Unit) × K) × R) _ ℂ), σ.PosSemidef →
      accept ((qloopQ (liftQSys (d := d) S) Z n (z, t)).frame R) (fun c => φ c.1) σ =
        trW σ * ev (heapFree (loop S bad (bStrat (envN Z R) (envOb Z R) e₀ n₀ s₀) n
          (some (z, σ), t, b))) (fun c => bVal φ c.1) := by
  induction n with
  | zero =>
    intro z t b σ hσ
    simp only [qloopQ, SubInstrument.frame_pure, loop, heapFree_pure, ev_pure]
    rw [accept_pure, trW_mul_bVal φ z hσ]
  | succ n ih =>
    intro z t b σ hσ
    rw [heapFree_loop_bStrat_succ S _ _ e₀ n₀ s₀ hS]
    simp only [ev_bind]
    rw [show bNext (envN Z R) e₀ (some (z, σ)) = total (bornD (envN Z R z) σ) (none, e₀)
      (fun x => (some (x.1.1, x.2), x.1.2)) from rfl,
      trW_mul_ev_total_bornD _ hσ _ _ _ (by
        simp only [bObs, ev_pure, ev_loop_none S _ _ e₀ n₀ s₀ hS, ev_zero])]
    simp only [qloopQ, SubInstrument.frame_bind, liftQSys, frame_ofSDistr]
    rw [accept_bind_tsum _ _ _ hσ]
    refine tsum_congr fun a => ?_
    have hσ1 := (envN Z R z).posSemidef_branch_apply a hσ
    change accept _ _ ((envN Z R z).branch a σ) = _
    rw [accept_ofSDistr_bind _ _ _ hσ1, ev, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun p => ?_
    rw [mul_left_comm]
    congr 1
    rw [show bObs (envOb Z R) (some (a.1, (envN Z R z).branch a σ)) p.2 =
      total (bornD (envOb Z R a.1 p.2) ((envN Z R z).branch a σ)) none some from rfl,
      trW_mul_ev_total_bornD _ hσ1 _ _ _ ?_]
    · change accept ((envOb Z R a.1 p.2).bind _) _ _ = _
      rw [accept_bind_tsum _ _ _ hσ1]
      refine tsum_congr fun z₂ => ?_
      exact ih z₂ p.1 _ _ ((envOb Z R a.1 p.2).posSemidef_branch_apply z₂ hσ1)
    · exact ev_loop_none S _ _ e₀ n₀ s₀ hS bad φ n _ _

end Run

end CatCrypt.Quantum.BornStrat
