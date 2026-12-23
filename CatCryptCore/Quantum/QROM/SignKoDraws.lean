/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.SignProg
public import CatCryptCore.Quantum.QROM.SignProgObtain

/-!
# Uniform draws as functions

A uniform draw on `Fin L → Fin n` as the independent draws `drawAll L`, two values and a
function appended into one function, and the commutation of a draw with a read at a point that
does not depend on it.

## Main definitions

* `pairFinTwo` — a pair of values as a function on `Fin 2`

## Main results

* `sampleLaw_cardLaw_equiv_bind` — a uniform draw along an equivalence
* `drawAll_bind_eq` — the pads as one uniform function
* `sampleLaw_append_bind` — two values and a function as one function
* `sampleLaw_bind_frameRead_comm` — a draw commutes with a read at a fixed point
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Core CatCrypt.Prob
open CatCrypt.Quantum.ReactiveUC CatCrypt.Crypto.FiatShamirROM CatCrypt.Quantum.QROM
open _root_.Quantum
open CatCrypt.Quantum.OpenSystem (frameLeft)
open CatCrypt.Quantum.QROM.SignProg

noncomputable section

namespace CatCrypt.Quantum.QROM.SignKoDraws

section Draws

variable {X β : Type} [Fintype X] [DecidableEq X]

/-- **A uniform draw along an equivalence**: the uniform draw on `B` is the uniform draw on `A`
mapped by `e`. -/
theorem sampleLaw_cardLaw_equiv_bind {A B : Type} [Fintype A] [Nonempty A] [Fintype B]
    [Nonempty B] (e : A ≃ B) (G : B → SubInstrument X X β) :
    (sampleLaw (cardLaw B) (cardLaw_sum B) : SubInstrument X X B).bind G =
      (sampleLaw (cardLaw A) (cardLaw_sum A)).bind fun a => G (e a) := by
  refine DSubInstrument.ext <| funext fun c => LinearMap.ext fun ρ => ?_
  rw [sampleLaw_bind_branch, sampleLaw_bind_branch]
  refine (Fintype.sum_equiv e _ _ fun a => ?_).symm
  simp [cardLaw, Fintype.card_congr e]

variable {n : ℕ} [NeZero n]

/-- **The pads as one uniform function**: the independent uniform draws of `drawAll L` are the
uniform draw of a function `Fin L → Fin n`. -/
theorem drawAll_bind_eq (L : ℕ) (k : (Fin L → Fin n) → SubInstrument X X β) :
    (drawAll (n := n) L).bind k =
      (sampleLaw (cardLaw (Fin L → Fin n)) (cardLaw_sum _)).bind k := by
  induction L with
  | zero =>
    have hk : k = fun _ => k Fin.elim0 := funext fun f => congrArg k (Subsingleton.elim _ _)
    simp only [drawAll, SubInstrument.pure_bind]
    conv_rhs => rw [hk]
    rw [sampleLaw_bind_const]
  | succ L ih =>
    simp only [drawAll, SubInstrument.bind_assoc, SubInstrument.pure_bind, ih]
    rw [sampleLaw_cardLaw_equiv_bind (Fin.consEquiv fun _ => Fin n),
      SignProg.sampleLaw_cardLaw_prod_bind,
      sampleLaw_congr unifLaw_sum (cardLaw_sum (Fin n)) (cardLaw_fin n).symm]
    rfl

/-- The values of a function on `Fin 2` as a pair. -/
def pairFinTwo : Fin n × Fin n ≃ (Fin 2 → Fin n) where
  toFun q := ![q.1, q.2]
  invFun f := (f 0, f 1)
  left_inv q := by simp
  right_inv f := by
    funext i
    fin_cases i <;> rfl

/-- **Two values and a function as one function**: two uniform values and a uniform function on
`Fin L` appended give a uniform function on `Fin (2 + L)`. -/
theorem sampleLaw_append_bind (L : ℕ) (G : (Fin (2 + L) → Fin n) → SubInstrument X X β) :
    ((sampleLaw (cardLaw (Fin n)) (cardLaw_sum _) : SubInstrument X X (Fin n)).bind fun y₁ =>
      (sampleLaw (cardLaw (Fin n)) (cardLaw_sum _)).bind fun y₂ =>
        (sampleLaw (cardLaw (Fin L → Fin n)) (cardLaw_sum _)).bind fun cs =>
          G (Fin.append ![y₁, y₂] cs)) =
      (sampleLaw (cardLaw (Fin (2 + L) → Fin n)) (cardLaw_sum _)).bind G := by
  rw [sampleLaw_cardLaw_equiv_bind
      ((pairFinTwo.prodCongr (Equiv.refl _)).trans (Fin.appendEquiv 2 L)),
    SignProg.sampleLaw_cardLaw_prod_bind]
  simp only [SignProg.sampleLaw_cardLaw_prod_bind]
  rfl

/-- A draw commutes with a read at a point that does not depend on the draw. -/
theorem sampleLaw_bind_frameRead_comm {m d : ℕ} {W : Type} [Fintype W] (μ : W → ℝ≥0)
    (hμ : ∑ w, μ w = 1) (z : Fin m)
    (k : W → Fin (n + 1) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) β) :
    (sampleLaw μ hμ).bind (fun w => (frameLeft (readOp z) (Fin d)).bind (k w)) =
      (frameLeft (readOp z) (Fin d)).bind fun c => (sampleLaw μ hμ).bind fun w => k w c :=
  sampleLaw_bind_comm μ hμ _ k

end Draws

end CatCrypt.Quantum.QROM.SignKoDraws
