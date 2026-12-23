/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QPullback
public import CatCryptCore.Quantum.QOTPInsecure
public import CatCryptCore.Quantum.QRealizesUpToBad
public import CatCryptCore.Quantum.ClassicalLiftMem
public import CatCryptCore.Crypto.UCConstruction
public meta import CatCryptCore.Crypto.UCConstruction

/-!
# Constructions against quantum environments

The quantum form of `CatCryptCore.Crypto.UCConstruction`. A challenge of a realization against
quantum environments with memory (`QRealizesSimQB`) is a memory register, a state type and an
environment; a quantum demand assigns to each challenge a multiset of primitive challenges, the
reductions to named assumptions and the statistical terms of `UCConstruction.Challenge`. A
quantum construction packages a simulator with a private register, a quantum demand and the
realization behind the simulator at the bound of the demand. Quantum constructions compose
without side conditions: the second demand is read at the environment with the first simulator
absorbed. The command `#demands` of `UCConstruction` prints the demand of a quantum
construction.

A tested quantum challenge (`QChalT`) carries, besides the environment, the reference register,
the input and the tests at which the views are compared; a construction against tested challenges
(`QConstructionT`) bounds the acceptance gap of each. The classical lift of a construction
(`Construction.liftQT`) keeps the named reductions of the classical demand at the behavioural
environment of each tested quantum environment. The supremum over the behavioural environments
appears only when the test is not part of the challenge (`QConstructionT.toQConstruction`,
`Construction.liftQ`), since the diamond distance measures with every test.

## Main definitions

* `QChal`: a challenge against quantum environments with memory.
* `QDemand`, `QDemand.bound`: a quantum demand and its bound.
* `QConstruction`: a simulator, a quantum demand and the realization at its bound.
* `QConstruction.trans`, `QConstruction.refl`: the composite and the identity construction.
* `qconstruction`: the command.
* `BehavIdx`, `supAssumption`, `liftDemand`: the behavioural environments of a quantum
  environment, the supremum of a family of demands as an assumption, and the lifted demand.
* `Construction.liftQ`: the classical lift of a construction of heap-independent systems.
* `QChalT`, `QChalT.gap`: a quantum challenge with its test, and the acceptance gap of the
  tested views.
* `QDemandT`, `QConstructionT`: demands and constructions against tested challenges.
* `TestIdx`, `QDemandT.toQDemand`, `QConstructionT.toQConstruction`: the tests of an
  environment, and the quantum construction whose demand is the family over the tests.
* `Construction.liftQT`: the classical lift of a construction against tested challenges, with
  the demand of the classical construction at the behavioural environment.
* `liftSimQ`, `absorbHybrid`: the lift of a one-call classical simulator to a quantum simulator
  with the one-point register, and an environment with its steps absorbed.
* `Construction.liftQTSim`: the classical lift of a construction against tested challenges
  behind the lifted simulator, over the lift of the ideal system.

## Main results

* `QConstruction.trans_bound`: the bound of the composite.
* `liftDemand_bound`: the bound of the lifted demand is the supremum of the classical bound
  over the behavioural environments.
* `cpDist_le_iSup_gap`: the diamond distance of the views is at most the supremum of the
  acceptance gaps over the tests.
* `QDemandT.toQDemand_bound`: the bound of the family over the tests is the supremum.
* `liftQSys_gap_le_behav`: the acceptance gap of a tested challenge against lifts is at most the
  classical bound at its behavioural environment.
* `QDemand.realizesSimQB_stat`, `QDemand.realizesSimQB_zero`: a realization at a constant
  distance as a realization at the bound of a demand.
* `qviewQ_liftQSys_withSub`: the view against the lift of a one-call simulator running with a
  heap-independent ideal system is the view against the lifted ideal system behind the lifted
  simulator.
* `QExample.qotpInsecure`: the quantum one-time pad over an insecure channel.
* `QExample.flagQuiet`: two systems identical until a flag, with the flag mass as demand.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCConstruction

open CatCrypt.Quantum.ReactiveUC
open scoped ENNReal

universe u w

/-! ## Quantum challenges and demands -/

/-- A challenge of a realization against quantum environments with memory at the interface
`(E, O)` on the register `Fin d`: a memory register `K`, a state type `ζ` and an environment
`Z` with memory `K` and state `ζ`. -/
structure QChal (E O : Type) (d : ℕ) : Type 1 where
  /-- The memory register of the environment. -/
  K : Type
  /-- The memory register is finite. -/
  [instFintype : Fintype K]
  /-- The basis states of the memory register have decidable equality. -/
  [instDecEq : DecidableEq K]
  /-- The state type of the environment. -/
  ζ : Type
  /-- The environment. -/
  Z : QStratQ K ζ E O d

attribute [instance] QChal.instFintype QChal.instDecEq

section QDemand

variable {ι : Type w} {A : ι → Assumption.{u}} {E O : Type} {d : ℕ}

/-- A quantum demand: the multiset of primitive challenges that answers each quantum challenge
`⟨K, ζ, Z⟩` of a realization. -/
abbrev QDemand (A : ι → Assumption.{u}) (E O : Type) (d : ℕ) : Type (max 1 u w) :=
  QChal E O d → Multiset (Challenge A)

/-- The bound of a quantum demand: at the environment `Z` with memory `K`, the sum of the
errors of the challenges of the demand at `⟨K, ζ, Z⟩`. -/
noncomputable def QDemand.bound (dm : QDemand A E O d) (K : Type) [Fintype K] [DecidableEq K]
    (ζ : Type) (Z : QStratQ K ζ E O d) : ℝ≥0∞ :=
  ((dm ⟨K, ζ, Z⟩).map Challenge.err).sum

/-- The bound of the empty quantum demand is `0`. -/
@[simp, grind =]
theorem QDemand.bound_zero (K : Type) [Fintype K] [DecidableEq K] (ζ : Type)
    (Z : QStratQ K ζ E O d) : QDemand.bound (0 : QDemand A E O d) K ζ Z = 0 := by
  simp [QDemand.bound]

/-- The bound of a quantum demand of one challenge is the error of the challenge. -/
@[simp]
theorem QDemand.bound_singleton (c : QChal E O d → Challenge A) (K : Type) [Fintype K]
    [DecidableEq K] (ζ : Type) (Z : QStratQ K ζ E O d) :
    QDemand.bound (fun x => {c x}) K ζ Z = (c ⟨K, ζ, Z⟩).err := by
  simp [QDemand.bound]

/-- A challenge added to a quantum demand adds its error to the bound. -/
@[simp]
theorem QDemand.bound_cons (c : QChal E O d → Challenge A) (dm : QDemand A E O d) (K : Type)
    [Fintype K] [DecidableEq K] (ζ : Type) (Z : QStratQ K ζ E O d) :
    QDemand.bound (fun x => c x ::ₘ dm x) K ζ Z = (c ⟨K, ζ, Z⟩).err + dm.bound K ζ Z := by
  simp [QDemand.bound]

/-- The bound of a sum of quantum demands is the sum of the bounds. -/
@[simp, grind =]
theorem QDemand.bound_add (dm dm' : QDemand A E O d) (K : Type) [Fintype K] [DecidableEq K]
    (ζ : Type) (Z : QStratQ K ζ E O d) :
    QDemand.bound (dm + dm') K ζ Z = dm.bound K ζ Z + dm'.bound K ζ Z := by
  simp [QDemand.bound]

end QDemand

/-! ## Quantum constructions -/

section QConstruction

variable {ι : Type w} {A : ι → Assumption.{u}} {H H' H'' : Type} [Fintype H] [DecidableEq H]
  [Fintype H'] [DecidableEq H'] [Fintype H''] [DecidableEq H'']
  {τ υ υ' E O EM OM EG OG : Type} {d : ℕ}

/-- A construction of the ideal quantum system `I` from the real quantum system `R` under the
assumptions `A`, against quantum environments with memory: a simulator with the private
register `M` and the classical state `σ`, a quantum demand of primitive challenges, and the
realization behind the simulator at the bound of the demand. -/
structure QConstruction (A : ι → Assumption.{u}) (R : QSys H τ E O d) (I : QSys H' υ EG OG d)
    (M σ : Type) [Fintype M] [DecidableEq M] where
  /-- The simulator. -/
  sim : QSimQ M σ E O EG OG d
  /-- The demand of primitive challenges. -/
  demand : QDemand A E O d
  /-- The realization behind the simulator at the bound of the demand. -/
  sound : QRealizesSimQB R I sim demand.bound

/-- A realization behind `S` at distance `ε` is the realization at the bound of the demand of
the one statistical term `ε`. -/
theorem QDemand.realizesSimQB_stat {M σ : Type} [Fintype M] [DecidableEq M]
    {R : QSys H τ E O d} {I : QSys H' υ EG OG d} {S : QSimQ M σ E O EG OG d} {ε : ℝ≥0∞}
    (h : QRealizesSimQ R I S ε) :
    QRealizesSimQB R I S (QDemand.bound (A := A) fun _ => {Challenge.stat ε}) := by
  intro K _ _ ζ Z
  simpa using (QRealizesSimQ_iff_const R I S ε).1 h K ζ Z

/-- A realization behind `S` at distance `0` is the realization at the bound of the empty
demand. -/
theorem QDemand.realizesSimQB_zero {M σ : Type} [Fintype M] [DecidableEq M]
    {R : QSys H τ E O d} {I : QSys H' υ EG OG d} {S : QSimQ M σ E O EG OG d}
    (h : QRealizesSimQ R I S 0) : QRealizesSimQB R I S (0 : QDemand A E O d).bound := by
  intro K _ _ ζ Z
  simpa using (QRealizesSimQ_iff_const R I S 0).1 h K ζ Z

namespace QConstruction

variable {R : QSys H τ E O d} {J : QSys H' υ EM OM d} {I : QSys H'' υ' EG OG d}
  {M₁ M₂ σ₁ σ₂ : Type} [Fintype M₁] [DecidableEq M₁] [Fintype M₂] [DecidableEq M₂]

/-- A quantum construction is a realization behind its simulator at the bound of its demand. -/
theorem realizesSim (C : QConstruction A R I M₁ σ₁) :
    QRealizesSimQB R I C.sim C.demand.bound :=
  C.sound

/-- **Composition of quantum constructions.** The simulators compose and their registers are
tensored; the demand is that of `C₁` plus that of `C₂` at the environment with the first
simulator absorbed, whose memory is the memory of the environment beside the register of the
first simulator. -/
noncomputable def trans (C₁ : QConstruction A R J M₁ σ₁) (C₂ : QConstruction A J I M₂ σ₂) :
    QConstruction A R I (M₁ × M₂) (σ₁ × σ₂) where
  sim := C₁.sim.comp C₂.sim
  demand := C₁.demand + fun c => C₂.demand ⟨c.K × M₁, c.ζ × σ₁, C₁.sim.absorb c.Z⟩
  sound := by
    have h := C₁.sound.trans C₂.sound
    intro K _ _ ζ Z
    simpa [QDemand.bound] using h K ζ Z

/-- The bound of a composite quantum construction: the bound of the first plus the bound of the
second at the environment with the first simulator absorbed. -/
@[simp, grind =]
theorem trans_bound (C₁ : QConstruction A R J M₁ σ₁) (C₂ : QConstruction A J I M₂ σ₂)
    (K : Type) [Fintype K] [DecidableEq K] (ζ : Type) (Z : QStratQ K ζ E O d) :
    (C₁.trans C₂).demand.bound K ζ Z =
      C₁.demand.bound K ζ Z + C₂.demand.bound (K × M₁) (ζ × σ₁) (C₁.sim.absorb Z) := by
  simp [trans, QDemand.bound]

end QConstruction

end QConstruction

/-! ## The command `qconstruction` -/

/-- `qconstruction name binders : R realizes I behind S under A demands d := proof` defines
`name : QConstruction A R I M σ` with the simulator `S` and the quantum demand `d`; `proof` is
the realization behind `S` at `d.bound`. Without `behind` the simulator is `QSimQ.id`. Without
`under` the family of assumptions is read from `d`. -/
scoped syntax (docComment)? "qconstruction " ident bracketedBinder* " : " term " realizes " term
  (" behind " term)? (" under " term)? " demands " term " := " term : command

scoped macro_rules
  | `($[$doc]? qconstruction $n:ident $bs:bracketedBinder* : $R realizes $I $[behind $S]?
      $[under $A]? demands $d := $prf) => do
    let sim ← match S with
      | some S => pure S
      | none => `(CatCrypt.Quantum.ReactiveUC.QSimQ.id)
    let fam ← match A with
      | some A => pure A
      | none => `(_)
    `($[$doc:docComment]? noncomputable def $n:ident $bs:bracketedBinder* :=
        (QConstruction.mk $sim $d $prf : QConstruction $fam $R $I _ _))

/-- The identity quantum construction: a quantum system realizes itself behind `QSimQ.id` with
the empty demand. -/
qconstruction QConstruction.refl {ι : Type w} (A : ι → Assumption.{u}) {H τ E O : Type}
    [Fintype H] [DecidableEq H] {d : ℕ} (R : QSys H τ E O d) : R realizes R under A demands 0 :=
  fun K _ _ ζ Z => by simpa using QRealizesSimQB.refl R K ζ Z

/-! ## The classical lift -/

section Lift

open CatCrypt.Quantum.ClassicalLiftSys CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete (Env)

variable {ι : Type w} {A : ι → Assumption.{u}} {τ υ E O EG OG : Type} {d : ℕ}

/-- The index of a behavioural environment of a quantum environment with state `ζ` on the
register `Fin d` (`ClassicalLiftSys.behavEnv`): a reference register `Fin r`, an input `ρ`
and a family of tests `ψ`. -/
abbrev BehavIdx (d : ℕ) (ζ : Type) : Type :=
  (r : ℕ) × Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ × (ζ → QTest (Fin d × Fin r))

/-- The supremum of a family of demands over `J`, as an assumption: its adversaries are the
families of multisets of challenges of `A` indexed by `J`, and the advantage of a family is the
supremum over `J` of the sum of the errors of its members. -/
noncomputable def supAssumption (A : ι → Assumption.{u}) (J : Type) : Assumption.{max u w} where
  Adv := J → Multiset (Challenge A)
  err f := ⨆ j, ((f j).map Challenge.err).sum

/-- The quantum demand of the lift of the classical demand `dm`: at the environment `Z` with
state `ζ`, one challenge against `supAssumption A (BehavIdx d ζ)`, the family of the demands of
`dm` at the behavioural environments of `Z`. -/
noncomputable def liftDemand (e₀ : E) (dm : Demand A E O) :
    QDemand (fun ζ : Type => supAssumption A (BehavIdx d ζ)) E O d :=
  fun c => {.prim c.ζ fun j => dm ⟨_, behavEnv c.Z e₀ j.2.1 j.2.2⟩}

/-- The bound of the lifted demand is the supremum of the bound of `dm` over the behavioural
environments. -/
theorem liftDemand_bound (e₀ : E) (dm : Demand A E O) (K : Type) [Fintype K] [DecidableEq K]
    (ζ : Type) (Z : QStratQ K ζ E O d) :
    (liftDemand e₀ dm).bound K ζ Z =
      ⨆ (r : ℕ) (ρ : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ) (ψ : ζ → QTest (Fin d × Fin r)),
        dm.bound _ (behavEnv Z e₀ ρ ψ) := by
  unfold QDemand.bound liftDemand
  rw [Multiset.map_singleton, Multiset.sum_singleton]
  exact iSup_sigma.trans (iSup_congr fun _ => iSup_prod)

/-- **The classical lift of a construction.** A construction `C` of heap-independent classical
systems, with the simulator running with `I` heap-independent, gives a quantum construction of
the lift of `C.sim` running with `I` from the lift of `R`, behind `QSimQ.id`, against quantum
environments with memory (`liftQSys_realizesQB_of_realizes_bound`). The demand is
`liftDemand e₀ C.demand`: one challenge against `supAssumption A (BehavIdx d ζ)`, whose
adversary is the family of the demands of `C` at the behavioural environments of the quantum
environment.

The named reductions of `C` appear inside that family, and the bound is their supremum over
the behavioural environments, since a quantum challenge `⟨K, ζ, Z⟩` does not carry the test;
`Construction.liftQT` states the lift against tested challenges, with the demand of `C` at one
behavioural environment. The classical simulator stays part of the lifted ideal system here;
`Construction.liftQTSim` lifts a one-call simulator to a quantum simulator. -/
noncomputable def Construction.liftQ (e₀ : E) {V : PubView E O} {W : PubView EG OG}
    {R : Sys τ E O} {I : Sys υ EG OG} (C : Construction A R I V W) (hR : R.HeapPure)
    (hI : (C.sim.withSub I).HeapPure) :
    QConstruction (fun ζ : Type => supAssumption A (BehavIdx d ζ)) (liftQSys (d := d) R)
      (liftQSys (d := d) (C.sim.withSub I)) Unit Unit where
  sim := QSimQ.id
  demand := liftDemand e₀ C.demand
  sound := by
    have h := (QRealizesQB_iff_simQB_id _ _ _).1
      (liftQSys_realizesQB_of_realizes_bound (d := d) e₀ hR hI C.sound)
    intro K _ _ ζ Z
    rw [liftDemand_bound]
    exact h K ζ Z

end Lift

/-! ## Quantum challenges with their test -/

section Tested

open CatCrypt.Quantum.ClassicalLiftSys CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete (Env)
open CatCrypt.Core CatCrypt.Prob CatCrypt.Quantum.BornStrat CatCrypt.Crypto.SDistrLift
open scoped ComplexOrder

/-- A quantum challenge with its test at the interface `(E, O)` on the register `Fin d`: a
memory register `K`, a state type `ζ`, a reference register `Fin r`, an input `ρ` on the
interface beside the reference register (positive semidefinite, of trace at most `1`), a family
of tests `ψ` on the final states, and an environment `Z` with memory `K` and state `ζ`. -/
structure QChalT (E O : Type) (d : ℕ) : Type 1 where
  /-- The memory register of the environment. -/
  K : Type
  /-- The memory register is finite. -/
  [instFintype : Fintype K]
  /-- The basis states of the memory register have decidable equality. -/
  [instDecEq : DecidableEq K]
  /-- The state type of the environment. -/
  ζ : Type
  /-- The size of the reference register. -/
  r : ℕ
  /-- The input on the interface beside the reference register. -/
  ρ : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ
  /-- The input is positive semidefinite. -/
  hρ : ρ.PosSemidef
  /-- The input has trace at most `1`. -/
  htr : ρ.trace.re ≤ 1
  /-- The tests on the final states. -/
  ψ : ζ → QTest (Fin d × Fin r)
  /-- The environment. -/
  Z : QStratQ K ζ E O d

attribute [instance] QChalT.instFintype QChalT.instDecEq

variable {ι : Type w} {A : ι → Assumption.{u}} {H H' : Type} [Fintype H] [DecidableEq H]
  [Fintype H'] [DecidableEq H'] {τ υ E O EG OG : Type} {d : ℕ}

/-- The acceptance gap of the tested views of a challenge: the absolute difference of the
acceptance of the tests `c.ψ` on the input `c.ρ` after the view of `c.Z` against `R` and after
the view of `c.Z` against `I` behind `S`, both beside the reference register. -/
noncomputable def QChalT.gap {M σ : Type} [Fintype M] [DecidableEq M] (R : QSys H τ E O d)
    (I : QSys H' υ EG OG d) (S : QSimQ M σ E O EG OG d) (c : QChalT E O d) : ℝ≥0∞ :=
  absDiff (accept ((qviewQ R c.Z).frame (Fin c.r)) c.ψ c.ρ)
    (accept ((simViewQ I S c.Z).frame (Fin c.r)) c.ψ c.ρ)

/-- The diamond distance of the view of `Z` against `R` and against `I` behind `S` is at most
the supremum of the acceptance gaps of the challenges with environment `Z`. -/
theorem cpDist_le_iSup_gap {M σ : Type} [Fintype M] [DecidableEq M] (R : QSys H τ E O d)
    (I : QSys H' υ EG OG d) (S : QSimQ M σ E O EG OG d) (K : Type) [Fintype K] [DecidableEq K]
    (ζ : Type) (Z : QStratQ K ζ E O d) :
    cpDist (qviewQ R Z) (simViewQ I S Z) ≤
      ⨆ (r : ℕ) (ρ : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ) (hρ : ρ.PosSemidef)
        (htr : ρ.trace.re ≤ 1) (ψ : ζ → QTest (Fin d × Fin r)),
        (QChalT.mk K ζ r ρ hρ htr ψ Z).gap R I S :=
  (qdistDiamond_toQComp_le (fun _ : Unit => qviewQ R Z) fun _ => simViewQ I S Z).trans
    (iSup_le fun _ => le_rfl)

/-- A quantum demand on tested challenges: the multiset of primitive challenges that answers each
tested quantum challenge. -/
abbrev QDemandT (A : ι → Assumption.{u}) (E O : Type) (d : ℕ) : Type (max 1 u w) :=
  QChalT E O d → Multiset (Challenge A)

/-- The bound of a quantum demand on tested challenges at a challenge: the sum of the errors of
the challenges of the demand. -/
noncomputable def QDemandT.bound (dm : QDemandT A E O d) (c : QChalT E O d) : ℝ≥0∞ :=
  ((dm c).map Challenge.err).sum

/-- A construction of the ideal quantum system `I` from the real quantum system `R` under the
assumptions `A`, against tested quantum challenges: a simulator with the private register `M`
and the classical state `σ`, a quantum demand on tested challenges, and the bound of the
acceptance gap of each tested challenge by the bound of the demand. -/
structure QConstructionT (A : ι → Assumption.{u}) (R : QSys H τ E O d) (I : QSys H' υ EG OG d)
    (M σ : Type) [Fintype M] [DecidableEq M] where
  /-- The simulator. -/
  sim : QSimQ M σ E O EG OG d
  /-- The demand of primitive challenges. -/
  demand : QDemandT A E O d
  /-- The acceptance gap of each tested challenge is at most the bound of the demand. -/
  sound : ∀ c : QChalT E O d, c.gap R I sim ≤ demand.bound c

/-- The index of a test of a quantum environment with state `ζ` on the register `Fin d`: a
reference register `Fin r`, an input `ρ` that is positive semidefinite of trace at most `1`,
and a family of tests `ψ`. -/
abbrev TestIdx (d : ℕ) (ζ : Type) : Type :=
  (r : ℕ) × {ρ : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ // ρ.PosSemidef ∧ ρ.trace.re ≤ 1} ×
    (ζ → QTest (Fin d × Fin r))

/-- The quantum demand of a demand on tested challenges: at the environment `Z` with state `ζ`,
one challenge against `supAssumption A (TestIdx d ζ)`, the family of the demands at the tests
of `Z`. -/
noncomputable def QDemandT.toQDemand (dm : QDemandT A E O d) :
    QDemand (fun ζ : Type => supAssumption A (TestIdx d ζ)) E O d :=
  fun c => {.prim c.ζ fun j => dm ⟨c.K, c.ζ, j.1, j.2.1.1, j.2.1.2.1, j.2.1.2.2, j.2.2, c.Z⟩}

/-- The bound of the quantum demand of `dm` is the supremum of the bound of `dm` over the
tests. -/
theorem QDemandT.toQDemand_bound (dm : QDemandT A E O d) (K : Type) [Fintype K] [DecidableEq K]
    (ζ : Type) (Z : QStratQ K ζ E O d) :
    dm.toQDemand.bound K ζ Z =
      ⨆ j : TestIdx d ζ, dm.bound ⟨K, ζ, j.1, j.2.1.1, j.2.1.2.1, j.2.1.2.2, j.2.2, Z⟩ := by
  unfold QDemand.bound QDemandT.toQDemand
  rw [Multiset.map_singleton, Multiset.sum_singleton]
  rfl

/-- **A construction against tested challenges is a quantum construction.** The demand at the
environment `Z` is one challenge against `supAssumption A (TestIdx d ζ)`, the family of the
demands at the tests of `Z`; its bound is their supremum, since the diamond distance is the
supremum of the acceptance gaps over the tests (`cpDist_le_iSup_gap`). -/
noncomputable def QConstructionT.toQConstruction {M σ : Type} [Fintype M] [DecidableEq M]
    {R : QSys H τ E O d} {I : QSys H' υ EG OG d} (C : QConstructionT A R I M σ) :
    QConstruction (fun ζ : Type => supAssumption A (TestIdx d ζ)) R I M σ where
  sim := C.sim
  demand := C.demand.toQDemand
  sound := by
    intro K _ _ ζ Z
    refine (cpDist_le_iSup_gap R I C.sim K ζ Z).trans ?_
    rw [QDemandT.toQDemand_bound]
    exact iSup_le fun r => iSup_le fun ρ => iSup_le fun hρ => iSup_le fun htr => iSup_le fun ψ =>
      (C.sound _).trans (le_iSup_of_le ⟨r, ⟨ρ, hρ, htr⟩, ψ⟩ le_rfl)

/-- **The tested view of a lift is a classical view.** For heap-independent classical systems
`S` and `I` with `S` realizing `I` with the bound `b`, the acceptance gap of a tested challenge
against the lifts behind `QSimQ.id` is at most `b` at the behavioural environment of the
challenge (`behavEnv`). -/
theorem liftQSys_gap_le_behav (e₀ : E) {S : Sys τ E O} {I : Sys υ E O} (hS : S.HeapPure)
    (hI : I.HeapPure) {b : (ζ : Type) → Env (Strat ζ E O) ζ → ℝ≥0∞} (h : Realizes S I b)
    (c : QChalT E O d) :
    c.gap (liftQSys (d := d) S) (liftQSys I) QSimQ.id ≤ b _ (behavEnv c.Z e₀ c.ρ c.ψ) := by
  unfold QChalT.gap
  rw [simViewQ_id, accept_qviewQ_frame hS c.Z e₀ c.ψ c.hρ, accept_qviewQ_frame hI c.Z e₀ c.ψ c.hρ]
  have h1 := ((appendBasis (A := Fin d) ()).frame (Fin c.r)).posSemidef_branch_apply () c.hρ
  have hσ : trW (prepState c.Z (Fin c.r) c.ρ) ≤ 1 :=
    ((trW_branch_le _ () h1).trans (trW_branch_le _ () c.hρ)).trans
      (ENNReal.ofReal_le_one.mpr c.htr)
  have hg := h _ (behavEnv c.Z e₀ c.ρ c.ψ)
  simp only [behavEnv, Env.gap, prTrue_eq_heapFree, heapFree_bind_sdistrToSPComp,
    SDistr.bind_apply_some', CatCrypt.Quantum.subDistr_some, ite_true] at hg
  refine (absDiff_mul_le _ _ _ (ne_top_of_le_ne_top ENNReal.one_ne_top hσ)).trans ?_
  calc _ ≤ 1 * b _ (behavEnv c.Z e₀ c.ρ c.ψ) := mul_le_mul' hσ hg
    _ = _ := one_mul _

/-- **The classical lift of a construction against tested challenges.** A construction `C` of
heap-independent classical systems, with the simulator running with `I` heap-independent,
gives a construction of the lift of `C.sim` running with `I` from the lift of `R`, behind
`QSimQ.id`, against tested quantum challenges. The demand at a tested challenge `c` is the
demand of `C` at the behavioural environment `behavEnv c.Z e₀ c.ρ c.ψ`: the named reductions of
`C`, unchanged, at one classical environment. -/
noncomputable def Construction.liftQT (e₀ : E) {V : PubView E O} {W : PubView EG OG}
    {R : Sys τ E O} {I : Sys υ EG OG} (C : Construction A R I V W) (hR : R.HeapPure)
    (hI : (C.sim.withSub I).HeapPure) :
    QConstructionT A (liftQSys (d := d) R) (liftQSys (d := d) (C.sim.withSub I)) Unit Unit where
  sim := QSimQ.id
  demand c := C.demand ⟨_, behavEnv c.Z e₀ c.ρ c.ψ⟩
  sound c := liftQSys_gap_le_behav e₀ hR hI C.sound c

/-! ## The lifted simulator -/

section LiftSim

open _root_.Quantum (SubInstrument)
open _root_.Quantum.SubInstrument (ofSDistr ofSDistr_pure ofSDistr_bind)

variable {σ ζ K : Type} [Fintype K] [DecidableEq K]

/-- The lift of a one-call classical simulator `π` to a quantum simulator with the one-point
register: each step is the diagonal subinstrument of the classical step run from the empty
heap. -/
noncomputable def liftSimQ (π : Hybrid σ E O EG OG) : QSimQ Unit σ E O EG OG d where
  init := π.init
  initReg := ()
  pre s e := ofSDistr (heapFree (π.pre s e))
  post s o := ofSDistr (heapFree (π.post s o))

/-- The one-call simulator `π` running with `I` is heap-independent when the steps of `π` and
of `I` are. -/
theorem withSub_heapPure (π : Hybrid σ E O EG OG) (hpre : ∀ s e, SPComp.IsPure (π.pre s e))
    (hpost : ∀ s o, SPComp.IsPure (π.post s o)) {I : Sys υ EG OG} (hI : I.HeapPure) :
    (π.withSub I).HeapPure := by
  intro t e
  simp only [Hybrid.withSub]
  exact SPComp.bind_isPure (hpre _ _) fun _ => SPComp.bind_isPure (hI _ _) fun _ =>
    SPComp.bind_isPure (hpost _ _) fun _ => SPComp.pure_isPure _

/-- A step of the lift of the one-call simulator `π` running with `I`: the lifted `pre` step,
the lifted step of `I`, and the lifted `post` step. -/
theorem liftQSys_withSub_step (π : Hybrid σ E O EG OG) (hpre : ∀ s e, SPComp.IsPure (π.pre s e))
    (hpost : ∀ s o, SPComp.IsPure (π.post s o)) {I : Sys υ EG OG} (hI : I.HeapPure) (s : σ)
    (t : υ) (e : E) :
    (liftQSys (d := d) (π.withSub I)).step (s, t) e =
      (ofSDistr (heapFree (π.pre s e))).bind fun a =>
        ((liftQSys (d := d) I).step t a.2).bind fun q =>
          (ofSDistr (heapFree (π.post a.1 q.2))).bind fun r =>
            SubInstrument.pure ((r.1, q.1), r.2) := by
  simp only [liftQSys, Hybrid.withSub, heapFree_bind (hpre _ _), heapFree_bind (hI _ _),
    heapFree_bind (hpost _ _), heapFree_pure, ofSDistr_bind, ofSDistr_pure]

/-- The environment `Z` with the steps of the one-call simulator `π` absorbed, on the memory
register of `Z`: its state pairs the state of `Z` with the simulator state. -/
noncomputable def absorbHybrid (π : Hybrid σ E O EG OG) (Z : QStratQ K ζ E O d) :
    QStratQ K (ζ × σ) EG OG d where
  rounds := Z.rounds
  init := (Z.init, π.init)
  initReg := Z.initReg
  next c := (Z.next c.1).bind fun a =>
    (ofSDistr (heapFree (π.pre c.2 a.2))).bind fun b => SubInstrument.pure ((a.1, b.1), b.2)
  obs c og := (ofSDistr (heapFree (π.post c.2 og))).bind fun b =>
    (Z.obs c.1 b.2).bind fun z => SubInstrument.pure (z, b.1)

/-- Absorbing the lifted simulator and dropping its one-point register gives the view against
the environment `absorbHybrid`. -/
theorem qviewQ_liftSimQ_absorb (π : Hybrid σ E O EG OG) {H : Type} [Fintype H] [DecidableEq H]
    (X : QSys H υ EG OG d) (Z : QStratQ K ζ E O d) :
    qviewQ X ((liftSimQ π).absorb Z) = qviewQ X (absorbHybrid π Z) := by
  rw [← qviewQ_iso X ((liftSimQ π).absorb Z) (absorbHybrid π Z) (Equiv.prodPUnit K) id rfl rfl
    rfl (fun c => ?_) (fun c o => ?_)]
  · simp only [id, SubInstrument.bind_pure]
  · simp only [QSimQ.absorb, liftSimQ, absorbHybrid, placeLeft, placeRight, frame_ofSDistr,
      relabel_ofSDistr, relabel_bind, relabel_pure, SubInstrument.bind_assoc,
      SubInstrument.pure_bind, frame_unit, relabel_relabel, id]
    rw [relabel_of_forall_eq _ fun _ => rfl]
  · simp only [QSimQ.absorb, liftSimQ, absorbHybrid, placeLeft, placeRight, frame_ofSDistr,
      relabel_ofSDistr, relabel_bind, relabel_pure, SubInstrument.bind_assoc,
      SubInstrument.pure_bind, frame_unit, relabel_relabel, id]
    refine congrArg (SubInstrument.bind _) (funext fun b => ?_)
    rw [relabel_of_forall_eq _ fun _ => rfl]

omit [DecidableEq K] in
/-- Placing a diagonal subinstrument on the joint register gives the diagonal subinstrument. -/
theorem envPlace_ofSDistr {H α : Type} [Fintype H] (μ : SDistr α) :
    envPlace H (ofSDistr μ : SubInstrument (Fin d × K) (Fin d × K) α) = ofSDistr μ := by
  simp only [envPlace, frame_ofSDistr, relabel_ofSDistr]

omit [DecidableEq K] in
/-- The joint run against the lift of the one-call simulator `π` running with `I`, with the state
regrouped, is the joint run of `absorbHybrid π Z` against the lift of `I`. -/
theorem qloopQ_liftQSys_withSub (π : Hybrid σ E O EG OG)
    (hpre : ∀ s e, SPComp.IsPure (π.pre s e)) (hpost : ∀ s o, SPComp.IsPure (π.post s o))
    {I : Sys υ EG OG} (hI : I.HeapPure) (Z : QStratQ K ζ E O d) (n : ℕ) (z : ζ) (s : σ)
    (t : υ) :
    (qloopQ (liftQSys (d := d) (π.withSub I)) Z n (z, (s, t))).bind
        (fun c => SubInstrument.pure ((c.1, c.2.1), c.2.2)) =
      qloopQ (liftQSys I) (absorbHybrid π Z) n ((z, s), t) := by
  induction n generalizing z s t with
  | zero => exact SubInstrument.pure_bind _ _
  | succ n ih =>
    simp only [qloopQ, liftQSys_withSub_step π hpre hpost hI, absorbHybrid, envPlace_bind,
      envPlace_pure, envPlace_ofSDistr, SubInstrument.frame_bind, SubInstrument.frame_pure,
      frame_ofSDistr, SubInstrument.bind_assoc, SubInstrument.pure_bind, ih]

/-- **The lifted simulator.** For a one-call classical simulator `π` with heap-independent steps
and a heap-independent ideal system `I`, the view of a quantum environment with memory against
the lift of `π` running with `I` is its view against the lift of `I` behind the lifted
simulator `liftSimQ π`. -/
theorem qviewQ_liftQSys_withSub (π : Hybrid σ E O EG OG)
    (hpre : ∀ s e, SPComp.IsPure (π.pre s e)) (hpost : ∀ s o, SPComp.IsPure (π.post s o))
    {I : Sys υ EG OG} (hI : I.HeapPure) (Z : QStratQ K ζ E O d) :
    qviewQ (liftQSys (d := d) (π.withSub I)) Z = simViewQ (liftQSys I) (liftSimQ π) Z := by
  rw [simViewQ, qviewQ_liftSimQ_absorb]
  have h := qloopQ_liftQSys_withSub π hpre hpost hI Z Z.rounds Z.init π.init
    (liftQSys (d := d) I).init
  simp only [qviewQ, absorbHybrid] at h ⊢
  rw [← h]
  simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind]
  rfl

/-- **The classical lift of a construction with its simulator lifted.** A construction `C` of the
heap-independent ideal system `I` from the heap-independent real system `R`, whose simulator
running with `I` has the views of the one-call classical simulator `π` with heap-independent
steps running with `I`, gives a construction of the lift of `I` from the lift of `R` behind
the lifted simulator `liftSimQ π`, against tested quantum challenges. The demand at a tested
challenge `c` is the demand of `C` at the behavioural environment `behavEnv c.Z e₀ c.ρ c.ψ`, as
in `Construction.liftQT`. -/
noncomputable def Construction.liftQTSim (e₀ : E) {V : PubView E O} {W : PubView EG OG}
    {R : Sys τ E O} {I : Sys υ EG OG} {σ : Type} (C : Construction A R I V W)
    (π : Hybrid σ E O EG OG) (hpre : ∀ s e, SPComp.IsPure (π.pre s e))
    (hpost : ∀ s o, SPComp.IsPure (π.post s o)) (hR : R.HeapPure) (hI : I.HeapPure)
    (hsim : ∀ (ζ : Type) (Z : Strat ζ E O), view (C.sim.withSub I) Z = view (π.withSub I) Z) :
    QConstructionT A (liftQSys (d := d) R) (liftQSys (d := d) I) Unit σ where
  sim := liftSimQ π
  demand c := C.demand ⟨_, behavEnv c.Z e₀ c.ρ c.ψ⟩
  sound c := by
    have hS : Realizes R (π.withSub I) C.demand.bound := by
      intro ζ
      have hv : view (π.withSub I) (ζ := ζ) = view (C.sim.withSub I) :=
        funext fun Z => (hsim ζ Z).symm
      rw [hv]
      exact C.sound ζ
    have h := liftQSys_gap_le_behav e₀ hR (withSub_heapPure π hpre hpost hI) hS c
    unfold QChalT.gap at h ⊢
    rwa [simViewQ_id, qviewQ_liftQSys_withSub π hpre hpost hI] at h

end LiftSim

end Tested

/-! ## Examples -/

namespace QExample

open CatCrypt.Quantum.QOTPInsecure (insReal confIdeal eprSim qotpInsecure_realizesSimQ)

/-- **The quantum one-time pad over an insecure quantum channel**, as a quantum
construction with the empty demand: the real world `insReal n` realizes the confidential
quantum channel with Pauli tampering `confIdeal n` behind the EPR simulator `eprSim n` at
distance `0` (`qotpInsecure_realizesSimQ`). -/
qconstruction qotpInsecure {ι : Type w} (A : ι → Assumption.{u}) (n : ℕ) :
    insReal n realizes confIdeal n behind eprSim n
    under A demands 0 :=
  QDemand.realizesSimQB_zero qotpInsecure_realizesSimQ

/-- **Identical until the flag**, as a quantum construction behind the identity simulator: the
system `flagSys d` realizes `quietSys d` with the demand of one statistical term, the mass of
the flag of `flagSys d` at the environment (`flagSys_realizesQB_quietSys`). -/
qconstruction flagQuiet {ι : Type w} (A : ι → Assumption.{u}) (d : ℕ) :
    flagSys d realizes quietSys d under A
    demands fun c => {Challenge.stat (flagMass (qFlagQ (flagSys d) _root_.id c.Z))} := by
  intro K _ _ ζ Z
  simpa using (QRealizesQB_iff_simQB_id _ _ _).1 flagSys_realizesQB_quietSys K ζ Z

/--
info: demand of qotpInsecure at the environment Z is empty
-/
#guard_msgs in
#demands qotpInsecure

/--
info: demand of flagQuiet at the environment Z:
statistical terms:
  flagMass (qFlagQ (flagSys d) id Z)
-/
#guard_msgs in
#demands flagQuiet

/--
info: demand of QConstruction.refl at the environment Z is empty
-/
#guard_msgs in
#demands QConstruction.refl

end QExample

end CatCrypt.Crypto.UCConstruction
