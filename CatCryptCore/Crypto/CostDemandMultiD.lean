/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CostDemandMulti
public import CatCryptCore.Crypto.UCSimDMulti
import all CatCryptCore.Core.SPTreeTimed
import all CatCryptCore.Core.SPTreeTimedOps

/-!
# Multi-call hybrids as demand lenses: the probabilistic form and the D class

An activation of a probabilistic multi-call hybrid `π` over a system `X` is `start`, then the
`fuel`-fold Kleisli iterate of one call step (a call of `X` and `resume` on its answer, or an
idle move after the output), then the last call with `finish`. This is the Kleisli form of
`DetMulti.demandLens_run`, where the run of `fuel + 1` steps of the machine of `X` is a lens
composite. Two cost certificates of multi-call contexts compose, and the grade coefficient of the
composite is `b * (k₁ * k₂) ^ 2` for `k₁`, `k₂` calls per activation.

Sized environment reductions compose: times, sizes and numbers of activations compose as
functions. The reductions of two multi-call simulators of the class `MultiHybridSized` compose to
a reduction of the composite `MultiHybrid.seq`: an environment realized at `(t, s, q)` is sent to
one realized at `q * (a₁ + 1) * (a₂ + 1)` activations with the same advantage, and the number of
calls of the composite is the product of the numbers of calls, the uses of the composite demand
clock.

## Main definitions

* `kIter`: the Kleisli iterate of a step of `SPComp`.
* `MultiHybrid.callStep`, `MultiHybrid.lastStep`: one call of an activation, and the last one.
* `UCCostSys.CostCert.withSubSeq`: the cost certificate of a multi-call hybrid over a multi-call
  hybrid over a certified system, at the coefficient `b' * ((fuel₁ + 1) * (fuel₂ + 1)) ^ 2`.
* `MultiHybridSized.seqEnvReduction`: the composite `MultiHybrid.seq` of two simulators of the
  class as a sized environment reduction.

## Main results

* `MultiHybrid.drive_eq_kIter`, `MultiHybrid.withSub_step_eq_kIter`: an activation of
  `π.withSub X` is `start`, the `fuel`-fold Kleisli iterate of the call step, and the last call.
* `MultiHybrid.calls_seq`, `MultiHybrid.calls_seq_eq_uses`: the composite makes the product of the
  numbers of calls, the uses of the composite demand clock.
* `MultiHybrid.adv_seq_withSub`: the composite and the iterated hybrid have the same advantage.
* `kIter_eq_demandLens_run`, `seq_toMulti_demandComp`: at point masses the Kleisli run is the
  demand lens after a run, and the composite of two deterministic hybrids realizes the system whose
  machine `DetMulti.seq_demandComp` factors through `demandComp`.
* `MultiHybridSized.seq_sized`: the advantage of an environment against the composite
  simulator over two systems is the advantage of the twice reduced environment, which is in the
  class at the composed time and size and `q * (a₁ + 1) * (a₂ + 1)` activations.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Complexity.D CatCrypt.Crypto.CostDemandDouble CatCrypt.Container
open scoped ENNReal

namespace CatCrypt.Crypto.UCTransparent

noncomputable section

/-! ## 1. Activations as Kleisli runs of the call step -/

/-- The `n`-fold Kleisli iterate of a step `k` of `SPComp`. -/
def kIter {α : Type} (k : α → SPComp α) : ℕ → α → SPComp α
  | 0, x => SPComp.pure x
  | n + 1, x => SPComp.bind (k x) (kIter k n)

namespace MultiHybrid

variable {σ τ E O EG OG : Type}

/-- One call of an activation of `π` over `X`: from a pending call, the call of `X` and `resume`
on its answer; after the output, an idle move. -/
def callStep (π : MultiHybrid σ E O EG OG) (X : Sys τ EG OG) :
    σ × (EG ⊕ O) × τ → SPComp (σ × (EG ⊕ O) × τ)
  | (s, .inl g, t) => SPComp.bind (X.step t g) fun q =>
      SPComp.bind (π.resume s q.2) fun r => SPComp.pure (r.1, r.2, q.1)
  | (s, .inr o, t) => SPComp.pure (s, .inr o, t)

/-- The last call of an activation of `π` over `X`: the call of `X` and `finish` on its answer,
or the output. -/
def lastStep (π : MultiHybrid σ E O EG OG) (X : Sys τ EG OG) :
    σ × (EG ⊕ O) × τ → SPComp (σ × τ × O)
  | (s, .inl g, t) => SPComp.bind (X.step t g) fun q =>
      SPComp.bind (π.finish s q.2) fun r => SPComp.pure (r.1, q.1, r.2)
  | (s, .inr o, t) => SPComp.pure (s, t, o)

/-- After the output, the iterate of the call step is idle. -/
theorem kIter_callStep_inr (π : MultiHybrid σ E O EG OG) (X : Sys τ EG OG) (s : σ) (o : O)
    (t : τ) : ∀ n, kIter (π.callStep X) n (s, .inr o, t) = SPComp.pure (s, .inr o, t) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [kIter, callStep, SPComp.pure_bind, ih]

/-- **The rest of an activation is a Kleisli run.** `π.drive X n` is the `n`-fold iterate of the
call step followed by the last call. -/
theorem drive_eq_kIter (π : MultiHybrid σ E O EG OG) (X : Sys τ EG OG) :
    ∀ n s d t, π.drive X n s d t =
      SPComp.bind (kIter (π.callStep X) n (s, d, t)) (π.lastStep X) := by
  intro n
  induction n with
  | zero =>
    rintro s (g | o) t <;> simp only [kIter, SPComp.pure_bind] <;> rfl
  | succ n ih =>
    rintro s (g | o) t
    · simp only [drive, kIter, callStep, SPComp.bind_assoc, SPComp.pure_bind, ih]
    · simp only [kIter, callStep, SPComp.pure_bind, kIter_callStep_inr]
      rfl

/-- **An activation of a probabilistic multi-call hybrid as a Kleisli run.** A step of
`π.withSub X` is `start`, the `fuel`-fold Kleisli iterate of the call step on the subroutine,
and the last call. -/
theorem withSub_step_eq_kIter (π : MultiHybrid σ E O EG OG) (X : Sys τ EG OG) (s : σ) (t : τ)
    (e : E) :
    (π.withSub X).step (s, t) e = SPComp.bind (π.start s e) fun r =>
      SPComp.bind (kIter (π.callStep X) π.fuel (r.1, r.2, t)) fun x =>
        SPComp.bind (π.lastStep X x) fun p => SPComp.pure ((p.1, p.2.1), p.2.2) := by
  simp only [withSub, drive_eq_kIter, SPComp.bind_assoc]

end MultiHybrid

end

end CatCrypt.Crypto.UCTransparent

namespace CatCrypt.Crypto.UCCostSys

open CatCrypt.Crypto.UCTransparent

noncomputable section

namespace CostCert

variable {τ σ₁ σ₂ E O EM OM EG OG : Type}

/-- **The cost certificate of a composite of two multi-call contexts.** A costed multi-call
hybrid `π₂` over a costed multi-call hybrid `π₁` over a certified system has a certificate whose
coefficient of the activation index is `b' * ((fuel₁ + 1) * (fuel₂ + 1)) ^ 2`. -/
def withSubSeq (π₁ : MultiHybrid σ₁ EM OM EG OG) (π₂ : MultiHybrid σ₂ E O EM OM)
    {X : Sys τ EG OG} {πT₁ : MultiHybrid.Timed σ₁ EM OM EG OG}
    {πT₂ : MultiHybrid.Timed σ₂ E O EM OM} {a₁ r₁ c₁ a₂ r₂ c₂ a' b' : ℕ}
    (hE₁ : πT₁.Erases π₁) (hT₁ : πT₁.TimeBound a₁ r₁ c₁) (hTb₁ : πT₁.TimeBdd)
    (hE₂ : πT₂.Erases π₂) (hT₂ : πT₂.TimeBound a₂ r₂ c₂) (hTb₂ : πT₂.TimeBdd)
    (cX : CostCert X a' b') :
    CostCert (π₂.withSub (π₁.withSub X))
      (a₂ + 2 + (π₂.fuel + 1) * ((a₁ + 2 + (π₁.fuel + 1) * (a' + b' * π₁.fuel + max r₁ c₁ + 4)) +
        b' * (π₁.fuel + 1) ^ 2 * π₂.fuel + max r₂ c₂ + 4))
      (b' * ((π₁.fuel + 1) * (π₂.fuel + 1)) ^ 2) :=
  (withSubMulti π₂ hE₂ hT₂ hTb₂ (withSubMulti π₁ hE₁ hT₁ hTb₁ cX)).mono le_rfl
    (le_of_eq (by ring))

end CostCert

end

end CatCrypt.Crypto.UCCostSys

namespace CatCrypt.Crypto.UCTransparent

noncomputable section

variable {Or : CTree.Oracle}

/-! ## 3. The composite of two multi-call simulators of the class -/

namespace MultiHybrid

variable {σ₁ σ₂ E O EM OM EG OG : Type}

/-- **The composite makes the product of the numbers of calls.** -/
theorem calls_seq (S₁ : MultiHybrid σ₁ E O EM OM) (S₂ : MultiHybrid σ₂ EM OM EG OG) :
    (S₁.seq S₂).calls = S₁.calls * S₂.calls := by
  simp only [calls, seq]
  exact Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

/-- The number of calls of the composite is the number of uses of the composite of the demand
clocks of the two simulators. -/
theorem calls_seq_eq_uses (S₁ : MultiHybrid σ₁ E O EM OM) (S₂ : MultiHybrid σ₂ EM OM EG OG)
    (c₁ c₂ : ℕ) :
    (S₁.seq S₂).calls = ((demandClock S₁.calls c₁).comp (demandClock S₂.calls c₂)).uses () := by
  simp [calls_seq, Clocked.comp, demandClock]

end MultiHybrid

variable {σ₁ σ₂ e o eM oM eG oG : Ty}

namespace MultiHybrid

variable {σ₁ σ₂ τ υ ζ E O EM OM EG OG : Type}

/-- **The composite and the iterated hybrid have the same advantage.** Against `S₁.seq S₂` over
two systems, an environment has its advantage against `S₁` over `S₂` over the two systems. -/
theorem adv_seq_withSub (S₁ : MultiHybrid σ₁ E O EM OM) (S₂ : MultiHybrid σ₂ EM OM EG OG)
    (X : Sys τ EG OG) (Y : Sys υ EG OG) (Z : Env (Strat ζ E O) ζ) :
    adv ((S₁.seq S₂).withSub X) ((S₁.seq S₂).withSub Y) Z =
      adv (S₁.withSub (S₂.withSub X)) (S₁.withSub (S₂.withSub Y)) Z := by
  have hv : ∀ {κ : Type} (W : Sys κ EG OG),
      view ((S₁.seq S₂).withSub W) Z.input = view (S₁.withSub (S₂.withSub W)) Z.input := by
    intro κ W
    refine (view_eq_of_stepMap _ _ (fun p => ((p.1, p.2.1, 0, 0), p.2.2)) rfl ?_ Z.input).symm
    rintro ⟨s₁, s₂, w⟩ e'
    rw [seq_withSub_step]
  rw [adv_eq, adv_eq, hv X, hv Y]

end MultiHybrid

/-- **The composite of two multi-call simulators of the class as a sized environment
reduction.** Its map of systems is `S₁.seq S₂` over the system, its environment reduction is the
reduction by `S₁` and then by `S₂`, and its admissible systems are idle at `idle₂` with an image
under `S₂` idle at `idle₁`. An environment realized at `(t, s, q)` is sent to one realized at the
composed time and size and `q * (a₁ + 1) * (a₂ + 1)` activations. -/
def MultiHybridSized.seqEnvReduction {a₁ sa₁ a₂ sa₂ : ℕ}
    {S₁ : MultiHybrid (Val σ₁) (Val e) (Val o) (Val eM) (Val oM)}
    {S₂ : MultiHybrid (Val σ₂) (Val eM) (Val oM) (Val eG) (Val oG)}
    (h₁ : MultiHybridSized Or σ₁ e o eM oM a₁ sa₁ S₁)
    (h₂ : MultiHybridSized Or σ₂ eM oM eG oG a₂ sa₂ S₂) (idle₁ : Val eM)
    (hidle₁ : ∃ (m : Tm [] eM) (c : ℕ), m.EvalsTo c idle₁ ∧ c ≤ a₁ ∧ m.size ≤ sa₁)
    (idle₂ : Val eG)
    (hidle₂ : ∃ (m : Tm [] eG) (c : ℕ), m.EvalsTo c idle₂ ∧ c ≤ a₂ ∧ m.size ≤ sa₂) :
    SizedEnvReduction Or eG oG e o where
  St τ := (Val σ₁ × Val σ₂ × ℕ × ℕ) × τ
  map X := (S₁.seq S₂).withSub X
  ctx z := dstateTy (dstateTy z σ₁ eM o S₁.fuel) σ₂ eG oM S₂.fuel
  pull Z := S₂.reduceEnvD idle₂ (S₁.reduceEnvD idle₁ Z)
  Adm X := (∃ oX, MultiHybrid.IdleAt X idle₂ oX) ∧
    ∃ oX', MultiHybrid.IdleAt (S₂.withSub X) idle₁ oX'
  adv_map hX hY Z := by
    obtain ⟨⟨oX, hX⟩, ⟨oX', hX'⟩⟩ := hX
    obtain ⟨⟨oY, hY⟩, ⟨oY', hY'⟩⟩ := hY
    exact (MultiHybrid.adv_seq_withSub S₁ S₂ _ _ Z).trans
      ((S₁.adv_withSub_reduceEnvD idle₁ oX' oY' _ _ hX' hY' Z).trans
        (S₂.adv_withSub_reduceEnvD idle₂ oX oY _ _ hX hY _))
  time t := t + 2 * a₁ + 800 * (Nat.size (S₁.fuel + 1) + 1) + 2 * a₂ +
    800 * (Nat.size (S₂.fuel + 1) + 1)
  size s := s + 2 * sa₁ + 800 * (Nat.size S₁.fuel + 1) + 2 * sa₂ + 800 * (Nat.size S₂.fuel + 1)
  rounds q := q * (a₁ + 1) * (a₂ + 1)
  sized hZ := h₂.reduceEnvD_sized hidle₂ (h₁.reduceEnvD_sized hidle₁ hZ)

/-- **The composite of two multi-call simulators of the class reduces environments in the
class.** Against `S₁.seq S₂` over two systems idle at `idle₂` whose images under `S₂` are idle at
`idle₁`, the advantage of an environment is the advantage of its reduction by `S₁` and then by
`S₂`. An environment realized at `(t, s, q)` is sent to one realized at the composed time and
size and `q * (a₁ + 1) * (a₂ + 1)` activations; `S₁.seq S₂` makes `S₁.calls * S₂.calls` calls
per activation (`MultiHybrid.calls_seq`). -/
theorem MultiHybridSized.seq_sized {a₁ sa₁ a₂ sa₂ : ℕ}
    {S₁ : MultiHybrid (Val σ₁) (Val e) (Val o) (Val eM) (Val oM)}
    {S₂ : MultiHybrid (Val σ₂) (Val eM) (Val oM) (Val eG) (Val oG)}
    (h₁ : MultiHybridSized Or σ₁ e o eM oM a₁ sa₁ S₁)
    (h₂ : MultiHybridSized Or σ₂ eM oM eG oG a₂ sa₂ S₂) {idle₁ : Val eM}
    (hidle₁ : ∃ (m : Tm [] eM) (c : ℕ), m.EvalsTo c idle₁ ∧ c ≤ a₁ ∧ m.size ≤ sa₁)
    {idle₂ : Val eG}
    (hidle₂ : ∃ (m : Tm [] eG) (c : ℕ), m.EvalsTo c idle₂ ∧ c ≤ a₂ ∧ m.size ≤ sa₂)
    {τ υ : Type} {X : Sys τ (Val eG) (Val oG)} {Y : Sys υ (Val eG) (Val oG)}
    {oX oY : Val oG} {oX' oY' : Val oM} (hX : MultiHybrid.IdleAt X idle₂ oX)
    (hY : MultiHybrid.IdleAt Y idle₂ oY)
    (hX' : MultiHybrid.IdleAt (S₂.withSub X) idle₁ oX')
    (hY' : MultiHybrid.IdleAt (S₂.withSub Y) idle₁ oY')
    {z : Ty} {t s q : ℕ} {Z : Env (Strat (Val z) (Val e) (Val o)) (Val z)}
    (hZ : EnvSized Or z e o t s q Z) :
    adv ((S₁.seq S₂).withSub X) ((S₁.seq S₂).withSub Y) Z =
        adv X Y (S₂.reduceEnvD idle₂ (S₁.reduceEnvD idle₁ Z)) ∧
      EnvSized Or (dstateTy (dstateTy z σ₁ eM o S₁.fuel) σ₂ eG oM S₂.fuel) eG oG
        (t + 2 * a₁ + 800 * (Nat.size (S₁.fuel + 1) + 1) + 2 * a₂ +
          800 * (Nat.size (S₂.fuel + 1) + 1))
        (s + 2 * sa₁ + 800 * (Nat.size S₁.fuel + 1) + 2 * sa₂ + 800 * (Nat.size S₂.fuel + 1))
        (q * (a₁ + 1) * (a₂ + 1)) (S₂.reduceEnvD idle₂ (S₁.reduceEnvD idle₁ Z)) :=
  ⟨(h₁.seqEnvReduction h₂ idle₁ hidle₁ idle₂ hidle₂).adv_map (X := X) (Y := Y)
      ⟨⟨oX, hX⟩, ⟨oX', hX'⟩⟩ ⟨⟨oY, hY⟩, ⟨oY', hY'⟩⟩ Z,
    (h₁.seqEnvReduction h₂ idle₁ hidle₁ idle₂ hidle₂).sized hZ⟩

/-! ## 4. The deterministic case: demand lenses -/

section Det

open CatCrypt.Crypto.CostCoreMachine

variable {ρ σ σ₂ τ E O E₂ O₂ EG OG : Type}

/-- **At point masses, the Kleisli run is the demand lens after a run.** For a deterministic
hybrid over a deterministic subroutine, the Kleisli form of an activation
(`MultiHybrid.withSub_step_eq_kIter`) is the point mass read off the demand lens of `π` after the
run of `fuel + 1` steps of the machine of `X`, at any stored state `r`. -/
theorem kIter_eq_demandLens_run (π : DetMulti σ E O EG OG) (X : DetSub τ EG OG) (r : ρ) (s : σ)
    (t : τ) (e : E) :
    (SPComp.bind (π.toMulti.start s e) fun q =>
      SPComp.bind (kIter (π.toMulti.callStep X.toSys) π.toMulti.fuel (q.1, q.2, t)) fun x =>
        SPComp.bind (π.toMulti.lastStep X.toSys x) fun p => SPComp.pure ((p.1, p.2.1), p.2.2)) =
      SPComp.pure
        ((((PFunctor.Lens.comp (π.demandLens ρ) (nStepL (X.machine (ρ × σ)) (π.fuel + 1))).toFunB
            ((r, s), t) (r, some e)).1.2,
          ((PFunctor.Lens.comp (π.demandLens ρ) (nStepL (X.machine (ρ × σ)) (π.fuel + 1))).toFunB
            ((r, s), t) (r, some e)).2),
         (((PFunctor.Lens.comp (π.demandLens ρ)
            (nStepL (X.machine (ρ × σ)) (π.fuel + 1))).toFunA ((r, s), t)).2 e).1) :=
  (MultiHybrid.withSub_step_eq_kIter π.toMulti X.toSys s t e).symm.trans
    (π.withSub_step_eq_run X r s t e)

/-- **The composite of two deterministic hybrids.** The composite `MultiHybrid.seq` of the
multi-call hybrids of `π₂` and `π` over the system of `X` realizes the system of
`π₂.withSubDet (π.withSubDet X)`, whose machine is `demandComp` of the two demand lenses after a
run (`DetMulti.seq_demandComp`), at distance `0`; it makes `(fuel + 1) * (fuel₂ + 1)` calls, the
length of that run. -/
theorem seq_toMulti_demandComp (π : DetMulti σ E O EG OG) (X : DetSub τ EG OG)
    (π₂ : DetMulti σ₂ E₂ O₂ E O) :
    Realizes (π₂.withSubDet (π.withSubDet X)).toSys ((π₂.toMulti.seq π.toMulti).withSub X.toSys)
        (fun _ _ => 0) ∧
      (π₂.toMulti.seq π.toMulti).calls = (π.fuel + 1) * (π₂.fuel + 1) := by
  have h := MultiHybrid.realizes_seq_withSub π₂.toMulti π.toMulti X.toSys
  rw [DetMulti.toMulti_withSub_seq] at h
  refine ⟨h, ?_⟩
  rw [MultiHybrid.calls_seq, Nat.mul_comm]
  rfl

end Det

end

end CatCrypt.Crypto.UCTransparent
