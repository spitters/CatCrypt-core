/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.BornStrategy
public import CatCryptCore.Quantum.ClassicalLiftReflect
public import CatCryptCore.Quantum.ClassicalLiftFunctor
public import CatCryptCore.Quantum.QPullbackPar

/-!
# The classical lift against quantum environments with memory

For heap-independent classical reactive systems, realization at a constant distance against
every classical environment is realization of the lifts `liftQSys` at the same distance, in
the diamond norm, against every quantum environment with a memory register (`QStratQ`). The
lifted steps act on the registers by scalars, so the run of a quantum environment has the
statistics of the classical run of its behavioural strategy (`BornStrat.bStrat`).

## Main results

* `ClassicalLiftSys.accept_qviewQ_frame`: the acceptance of tests after the view of an
  environment with memory against a lift is the trace of the prepared input times the expected
  value of the tests after the classical view of the behavioural strategy.
* `ClassicalLiftSys.liftQSys_realizesQB_of_realizes_bound`: a classical realization with a bound
  per environment lifts to quantum environments with memory, with the supremum of the bound
  over the behavioural environments `ClassicalLiftSys.behavEnv`.
* `ClassicalLiftSys.liftQSys_realizesQB_of_realizes`: a classical realization at distance `ε`
  lifts to quantum environments with memory (Unruh, Theorem 15, for reactive systems with a
  fixed number of activations).
* `ClassicalLiftSys.realizes_of_liftQSys_realizesQB`: the converse.
* `ClassicalLiftSys.liftQSys_realizesQB_iff_realizes`: the equivalence.

## References

* D. Unruh, *Universally Composable Quantum Multi-Party Computation*, EUROCRYPT 2010,
  arXiv 0910.2912.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Quantum.ClassicalLiftSys

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCTransparent CatCrypt.Quantum.ReactiveUC CatCrypt.Quantum.BornStrat
open CatCrypt.Crypto.SDistrLift
open CatCrypt.Crypto.UCConcrete (Env)
open _root_.Quantum (SubInstrument)
open Matrix
open scoped ENNReal ComplexOrder

variable {K R : Type} [Fintype K] [DecidableEq K] [Fintype R] {τ υ ζ E O : Type} {d : ℕ}

/-- Discarding the memory register and the trivial private register, with the result `z`. -/
def discardBoth (K : Type) [Fintype K] [DecidableEq K] (z : ζ) :
    SubInstrument ((Fin d × Unit) × K) (Fin d) ζ :=
  discardRight.bind fun _ => discardRight.bind fun _ => SubInstrument.pure z

/-- The input `ρ` on the interface and the reference register `R` with the private register of
a lifted system and the memory register of `Z` prepared. -/
def prepState (Z : QStratQ K ζ E O d) (R : Type) [Fintype R]
    (ρ : Matrix (Fin d × R) (Fin d × R) ℂ) :
    Matrix (((Fin d × Unit) × K) × R) (((Fin d × Unit) × K) × R) ℂ :=
  ((appendBasis Z.initReg).frame R).branch () (((appendBasis (A := Fin d) ()).frame R).branch () ρ)

/-- **The view as a classical view.** The acceptance of tests after the view of an environment
with memory against the lift of a heap-independent system, beside a reference register, is the
trace of the prepared input times the expected value of the tests after the classical view of
the behavioural strategy of the environment. -/
theorem accept_qviewQ_frame {S : Sys τ E O} (hS : S.HeapPure) (Z : QStratQ K ζ E O d) (e₀ : E)
    (ψ : ζ → QTest (Fin d × R)) {ρ : Matrix (Fin d × R) (Fin d × R) ℂ} (hρ : ρ.PosSemidef) :
    accept ((qviewQ (liftQSys (d := d) S) Z).frame R) ψ ρ =
      trW (prepState Z R ρ) * ev (heapFree (view S (bStrat (envN Z R) (envOb Z R) e₀ Z.rounds
        (some (Z.init, prepState Z R ρ)))))
        (bVal fun z => QTest.comp ((discardBoth K z).frame R) ψ) := by
  have e : (qviewQ (liftQSys (d := d) S) Z).frame R =
      ((appendBasis (A := Fin d) ()).frame R).bind fun _ =>
        ((appendBasis Z.initReg).frame R).bind fun _ =>
          ((qloopQ (liftQSys S) Z Z.rounds (Z.init, S.init)).frame R).bind fun c =>
            (discardBoth K c.1).frame R := by
    simp only [qviewQ, discardBoth, SubInstrument.frame_bind]
    rfl
  have h1 := ((appendBasis (A := Fin d) ()).frame R).posSemidef_branch_apply () hρ
  have h2 := ((appendBasis Z.initReg).frame R).posSemidef_branch_apply () h1
  rw [e, accept_pre _ _ _ hρ, accept_pre _ _ _ h1, accept_bind _ _ _ h2]
  refine (accept_qloopQ_frame hS Z e₀ (fun z => QTest.comp ((discardBoth K z).frame R) ψ)
    (fun _ => false) Z.rounds (some (Z.init, prepState Z R ρ)) Z.rounds Z.init S.init false _
    h2).trans ?_
  simp only [view, run, heapFree_map, ev_bind, ev_pure]
  rfl

omit [DecidableEq K] in
/-- Without events, the joint runs against two systems agree up to the system state. -/
theorem qloopQ_bind_of_isEmpty [IsEmpty E] {C : Type} [Fintype C]
    {β : Type} (S₁ : QSys Unit τ E O d) (S₂ : QSys Unit υ E O d) (Z : QStratQ K ζ E O d)
    (f : ζ → SubInstrument ((Fin d × Unit) × K) C β) (n : ℕ) (z : ζ) (t : τ) (t' : υ) :
    (qloopQ S₁ Z n (z, t)).bind (fun c => f c.1) =
      (qloopQ S₂ Z n (z, t')).bind fun c => f c.1 := by
  cases n with
  | zero => simp only [qloopQ, SubInstrument.pure_bind]
  | succ n =>
    simp only [qloopQ, SubInstrument.bind_assoc]
    congr 1
    funext a
    exact isEmptyElim a.2

/-- Without events, an environment has the same view against the lifts of two systems. -/
theorem qviewQ_liftQSys_of_isEmpty [IsEmpty E] (S : Sys τ E O) (I : Sys υ E O)
    (Z : QStratQ K ζ E O d) : qviewQ (liftQSys (d := d) S) Z = qviewQ (liftQSys I) Z := by
  simp only [qviewQ]
  congr 1
  funext _
  congr 1
  funext _
  exact qloopQ_bind_of_isEmpty _ _ Z (discardBoth K) _ _ _ _

/-- The **behavioural environment** of the quantum environment `Z` with memory, for the
reference register `Fin r`, the input `ρ` and the tests `ψ`: the behavioural strategy of `Z`
from the prepared input on the empty heap, with the distinguisher that accepts at a state with
the value of the tests after the registers are discarded. -/
def behavEnv (Z : QStratQ K ζ E O d) (e₀ : E) {r : ℕ} (ρ : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ)
    (ψ : ζ → QTest (Fin d × Fin r)) :
    Env (Strat (BState ζ (((Fin d × Unit) × K) × Fin r)) E O)
      (BState ζ (((Fin d × Unit) × K) × Fin r)) :=
  ⟨bStrat (envN Z (Fin r)) (envOb Z (Fin r)) e₀ Z.rounds (some (Z.init, prepState Z (Fin r) ρ)),
    Heap.empty,
    fun s => sdistrToSPComp (subDistr (fun b : Bool => if b then
      bVal (fun z => QTest.comp ((discardBoth K z).frame (Fin r)) ψ) s else 0) (by
        rw [tsum_bool]
        simpa using bVal_le_one _ s))⟩

/-- **Quantum lifting with a bound per environment.** If the heap-independent classical system
`S` realizes `I` with the bound `b`, then the lift of `S` realizes the lift of `I` against every
quantum environment `Z` with memory, with the supremum of `b` over the behavioural environments
of `Z`, one for each reference register, input and family of tests. -/
theorem liftQSys_realizesQB_of_realizes_bound (e₀ : E) {S : Sys τ E O} {I : Sys υ E O}
    (hS : S.HeapPure) (hI : I.HeapPure) {b : (ζ : Type) → Env (Strat ζ E O) ζ → ℝ≥0∞}
    (h : Realizes S I b) :
    QRealizesQB (liftQSys (d := d) S) (liftQSys I) fun _ _ _ ζ Z =>
      ⨆ (r : ℕ) (ρ : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ) (ψ : ζ → QTest (Fin d × Fin r)),
        b _ (behavEnv Z e₀ ρ ψ) := by
  intro K _ _ ζ Z
  refine (qdistDiamond_toQComp_le (fun _ : Unit => qviewQ (liftQSys (d := d) S) Z)
    fun _ => qviewQ (liftQSys I) Z).trans ?_
  refine iSup_le fun _ => iSup_le fun r => iSup_le fun ρ => iSup_le fun hρ => iSup_le fun htr =>
    iSup_le fun ψ => ?_
  rw [accept_qviewQ_frame hS Z e₀ ψ hρ, accept_qviewQ_frame hI Z e₀ ψ hρ]
  have h1 := ((appendBasis (A := Fin d) ()).frame (Fin r)).posSemidef_branch_apply () hρ
  have hσ : trW (prepState Z (Fin r) ρ) ≤ 1 :=
    ((trW_branch_le _ () h1).trans (trW_branch_le _ () hρ)).trans (ENNReal.ofReal_le_one.mpr htr)
  have hg := h _ (behavEnv Z e₀ ρ ψ)
  simp only [behavEnv, Env.gap, prTrue_eq_heapFree, heapFree_bind_sdistrToSPComp,
    SDistr.bind_apply_some', subDistr_some, ite_true] at hg
  refine (absDiff_mul_le _ _ _ (ne_top_of_le_ne_top ENNReal.one_ne_top hσ)).trans ?_
  calc _ ≤ 1 * b _ (behavEnv Z e₀ ρ ψ) := mul_le_mul' hσ hg
    _ = b _ (behavEnv Z e₀ ρ ψ) := one_mul _
    _ ≤ _ := (le_iSup (fun ψ' => b _ (behavEnv Z e₀ ρ ψ')) ψ).trans
      ((le_iSup (fun ρ' => ⨆ ψ', b _ (behavEnv Z e₀ ρ' ψ')) ρ).trans
        (le_iSup (fun r' => ⨆ (ρ' : Matrix (Fin d × Fin r') (Fin d × Fin r') ℂ)
          (ψ' : ζ → QTest (Fin d × Fin r')), b _ (behavEnv Z e₀ ρ' ψ')) r))

/-- **Quantum lifting, statistical** (Unruh, EUROCRYPT 2010, Theorem 15). If the
heap-independent classical system `S` realizes `I` at distance `ε` against every classical
environment, then the lift of `S` realizes the lift of `I` at distance `ε` against every
quantum environment with memory. -/
theorem liftQSys_realizesQB_of_realizes {S : Sys τ E O} {I : Sys υ E O}
    (hS : S.HeapPure) (hI : I.HeapPure) {ε : ℝ≥0∞} (h : Realizes S I fun _ _ => ε) :
    QRealizesQB (liftQSys (d := d) S) (liftQSys I) fun _ _ _ _ _ => ε := by
  intro K _ _ ζ Z
  rcases isEmpty_or_nonempty E with hE | ⟨⟨e₀⟩⟩
  · rw [qviewQ_liftQSys_of_isEmpty S I Z, cpDist_self]
    exact zero_le
  · exact (liftQSys_realizesQB_of_realizes_bound e₀ hS hI h K ζ Z).trans
      (iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => le_rfl)

/-- **The lift reflects realizations against environments with memory.** A bound against every
quantum environment with memory gives the classical realization. -/
theorem realizes_of_liftQSys_realizesQB [NeZero d] {S : Sys τ E O} {I : Sys υ E O}
    (hS : S.HeapPure) (hI : I.HeapPure) {ε : ℝ≥0∞}
    (h : QRealizesQB (liftQSys (d := d) S) (liftQSys I) fun _ _ _ _ _ => ε) :
    Realizes S I fun _ _ => ε :=
  realizes_of_quc_liftQSys hS hI fun ζ =>
    (quc_iff_cpDist _ _).2 fun Z => h.toQRealizesB ζ (liftStrat Z.1)

/-- For heap-independent systems, classical realization at `ε` is realization of the lifts at
`ε` against every quantum environment with memory. -/
theorem liftQSys_realizesQB_iff_realizes [NeZero d] {S : Sys τ E O} {I : Sys υ E O}
    (hS : S.HeapPure) (hI : I.HeapPure) {ε : ℝ≥0∞} :
    QRealizesQB (liftQSys (d := d) S) (liftQSys I) (fun _ _ _ _ _ => ε) ↔
      Realizes S I fun _ _ => ε :=
  ⟨realizes_of_liftQSys_realizesQB hS hI, liftQSys_realizesQB_of_realizes hS hI⟩

end CatCrypt.Quantum.ClassicalLiftSys
