/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.SignProgSearch

/-!
# Programming at every point of a family as draws followed by writes

The obtain step `obtAll (progAt d)` at a family of points `xs 0, …, xs (L - 1)` draws a
uniform value, writes it and returns it, once per point. It equals drawing all `L` values
first (`drawAll`) and then writing them at the points in order (`writeAll`). The draws
commute with an independent classical draw.

## Main definitions

* `drawAll` — the independent uniform draws of `L` values
* `writeAll` — the writes of a list of values at a family of points, in order

## Main results

* `obtAll_progAt` — the programming obtain step at a family is the draws, then the writes
* `drawAll_bind_comm` — the draws commute with an independent subinstrument
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Quantum.UnitaryChannel
open _root_.Quantum CatCrypt.Quantum.ReactiveUC
open CatCrypt.Quantum.OpenSystem (frameLeft frameLeft_bind frameLeft_pure)

namespace CatCrypt.Quantum.QROM

variable {m n : ℕ} [NeZero n]

/-- The independent uniform draws of `L` values from `Fin n`, returned as a function. -/
noncomputable def drawAll {X : Type} [Fintype X] [DecidableEq X] (L : ℕ) :
    SubInstrument X X (Fin L → Fin n) :=
  match L with
  | 0 => SubInstrument.pure Fin.elim0
  | L + 1 => (sampleLaw (unifLaw n) unifLaw_sum).bind fun v =>
      (drawAll L).bind fun vs => SubInstrument.pure (Fin.cons v vs)

/-- The writes of the values `vs j` at the points `xs j`, in order of `j`. -/
noncomputable def writeAll (d : ℕ) : (L : ℕ) → (Fin L → Fin m) → (Fin L → Fin n) →
    SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) Unit
  | 0, _, _ => SubInstrument.pure ()
  | L + 1, xs, vs => (frameLeft (writeOp (xs 0) (vs 0)) (Fin d)).bind fun _ =>
      writeAll d L (Fin.tail xs) (Fin.tail vs)

/-- The draws commute with an independent subinstrument. -/
theorem drawAll_bind_comm {X : Type} [Fintype X] [DecidableEq X] {β γ : Type} (L : ℕ)
    (p : SubInstrument X X β) (k : (Fin L → Fin n) → β → SubInstrument X X γ) :
    (drawAll L).bind (fun vs => p.bind (k vs)) =
      p.bind fun b => (drawAll L).bind fun vs => k vs b := by
  induction L with
  | zero => simp [drawAll]
  | succ L ih =>
    simp only [drawAll, SubInstrument.bind_assoc, SubInstrument.pure_bind]
    have h := fun v => ih (fun vs => k (Fin.cons v vs))
    simp only [h]
    exact sampleLaw_bind_comm _ _ p _

/-- Every subinstrument swaps with the draws. -/
theorem bindSwap_drawAll {X : Type} [Fintype X] [DecidableEq X] {γ : Type}
    (W : SubInstrument X X γ) (L : ℕ) : BindSwap W (drawAll (n := n) L) := by
  induction L with
  | zero => exact bindSwap_pure _ _
  | succ L ih =>
    exact (bindSwap_sampleLaw _ _ _).bind fun _ => ih.bind fun _ => bindSwap_pure _ _

variable {Ω : Type}

/-- **Programming at every point of a family** draws all values first and then writes them. -/
theorem obtAll_progAt (d : ℕ) (ω : Ω) (L : ℕ) (xs : Fin L → Fin m) :
    obtAll (progAt (n := n) d) ω L xs =
      (drawAll L).bind fun vs => (writeAll d L xs vs).bind fun _ => SubInstrument.pure vs := by
  induction L with
  | zero => simp [obtAll, drawAll, writeAll]
  | succ L ih =>
    have hs : ∀ v, BindSwap (frameLeft (writeOp (xs 0) v) (Fin d))
        (drawAll (n := n) (X := Fin d × Fin ((n + 1) ^ m)) L) := fun v => bindSwap_drawAll _ L
    simp only [obtAll, progAt, drawAll, writeAll, ih, SubInstrument.bind_assoc,
      SubInstrument.pure_bind]
    congr 1
    funext v
    simp only [Fin.cons_zero, Fin.tail_cons]
    have h := congrArg (fun q => q.bind fun a => (writeAll d L (Fin.tail xs) a).bind fun _ =>
      SubInstrument.pure (Fin.cons v a : Fin (L + 1) → Fin n)) (hs v)
    simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind] at h
    exact h

end CatCrypt.Quantum.QROM
