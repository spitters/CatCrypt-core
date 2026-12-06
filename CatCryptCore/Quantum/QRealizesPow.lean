/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QPullbackPar

/-!
# Finitely many parallel instances of a quantum reactive system

`QSysObj.pow X n` is the parallel composition of `n + 1` instances of the quantum reactive system
`X`, each with its own private register, on the `n + 1`-fold sum of the interface of `X`. If `X`
realizes `X'` against environments with memory, the instances of `X` realize the instances of
`X'`, with a bound that names every absorbing environment. This is Theorem 13 of D. Unruh,
*Universally Composable Quantum Multi-Party Computation* (EUROCRYPT 2010), at a fixed number of
instances and between systems on one interface.

## Main definitions

* `SumPow`, `SumPow.idle`: the interface of `n + 1` instances and its idle event.
* `QSysObj.pow`: `n + 1` parallel instances.
* `powBound`: the bound of `n + 1` instances.

## Main results

* `QSys.par_idleAt_inl`: a parallel composition is idle at the idle event of its left component.
* `QSysObj.pow_idleAt`: instances of an idle system are idle.
* `QRealizesQB.pow`: `n + 1` instances of `X` realize `n + 1` instances of `X'`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ReactiveUC

open _root_.Quantum
open CatCrypt.Crypto.UCTransport (QSysObj)
open scoped ENNReal

section Par

variable {H H' : Type} [Fintype H] [DecidableEq H] [Fintype H'] [DecidableEq H']
variable {τ υ E O E' O' : Type} {d : ℕ}

omit [DecidableEq H] [DecidableEq H'] in
/-- If `X` is idle at `g` with output `o`, then `X.par Y` is idle at the left event `g` with the
left output `o`. -/
theorem QSys.par_idleAt_inl (X : QSys H τ E O d) (Y : QSys H' υ E' O' d) {g : E} {o : O}
    (hX : X.IdleAt g o) : (X.par Y).IdleAt (.inl g) (.inl o) := by
  intro t
  simp only [QSys.par, QRSys.par_step_inl, hX t.1, placeLeft, SubInstrument.frame_pure,
    relabel_pure, SubInstrument.pure_bind]

end Par

variable {E O : Type} {d : ℕ}

/-- The `n + 1`-fold sum of a type, the interface of `n + 1` instances. -/
def SumPow (E : Type) : ℕ → Type
  | 0 => E
  | n + 1 => SumPow E n ⊕ E

/-- The idle event of `n + 1` instances: the idle event of the first. -/
def SumPow.idle {E : Type} (idle : E) : (n : ℕ) → SumPow E n
  | 0 => idle
  | n + 1 => .inl (SumPow.idle idle n)

/-- `n + 1` parallel instances of a quantum system, each with its own private register. -/
noncomputable def QSysObj.pow (X : QSysObj E O d) : (n : ℕ) → QSysObj (SumPow E n) (SumPow O n) d
  | 0 => X
  | n + 1 =>
    { H := (QSysObj.pow X n).H × X.H, τ := (QSysObj.pow X n).τ × X.τ,
      sys := (QSysObj.pow X n).sys.par X.sys }

/-- The bound of `n + 1` instances: the bound of `n` instances at the environment that absorbs
the last real instance, plus the bound of one instance at the environment that absorbs the
first `n` ideal instances. -/
noncomputable def powBound (X X' : QSysObj E O d) (idle : E)
    (b : (K : Type) → [Fintype K] → [DecidableEq K] → (ζ : Type) → QStratQ K ζ E O d → ℝ≥0∞) :
    (n : ℕ) → (K : Type) → [Fintype K] → [DecidableEq K] → (ζ : Type) →
      QStratQ K ζ (SumPow E n) (SumPow O n) d → ℝ≥0∞
  | 0 => b
  | n + 1 => fun K _ _ ζ Z =>
    powBound X X' idle b n (K × X.H) (ζ × (X.τ × Option O))
        ((QSys.parSimL (SumPow O n) X.sys (SumPow.idle idle n)).absorb Z) +
      b (K × (QSysObj.pow X' n).H) (ζ × ((QSysObj.pow X' n).τ × Option (SumPow O n)))
        ((QSys.parSimR O (QSysObj.pow X' n).sys idle).absorb Z)

/-- Instances of a system idle at `idle` are idle at the idle event of the first. -/
theorem QSysObj.pow_idleAt (X : QSysObj E O d) (idle : E) {o : O} (hX : X.sys.IdleAt idle o)
    (n : ℕ) : ∃ o', (QSysObj.pow X n).sys.IdleAt (SumPow.idle idle n) o' := by
  induction n with
  | zero => exact ⟨o, hX⟩
  | succ n ih =>
    obtain ⟨o', h⟩ := ih
    exact ⟨.inl o', QSys.par_idleAt_inl _ _ h⟩

/-- **Finitely many instances, quantum** (Unruh, Theorem 13 at a fixed number of instances).
If `X` realizes `X'` with bound `b` against environments with memory, both idle at `idle`,
then `n + 1` instances of `X` realize `n + 1` instances of `X'` with `powBound`. -/
theorem QRealizesQB.pow {X X' : QSysObj E O d} (idle : E) {o o' : O}
    (hX : X.sys.IdleAt idle o) (hX' : X'.sys.IdleAt idle o')
    {b : (K : Type) → [Fintype K] → [DecidableEq K] → (ζ : Type) → QStratQ K ζ E O d → ℝ≥0∞}
    (h : QRealizesQB X.sys X'.sys b) (n : ℕ) :
    QRealizesQB (QSysObj.pow X n).sys (QSysObj.pow X' n).sys (powBound X X' idle b n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨o₁, h₁⟩ := QSysObj.pow_idleAt X idle hX n
    obtain ⟨o₂, h₂⟩ := QSysObj.pow_idleAt X' idle hX' n
    exact QRealizesQB.par (SumPow.idle idle n) idle h₁ h₂ hX hX' ih h

end CatCrypt.Quantum.ReactiveUC
