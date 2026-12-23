/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.SignProg
public import CatCryptCore.Quantum.QROM.SignProgObtain

/-!
# Writes at a family of points

The writes of values at a family of points as a read and write program, and the run of a
read program on keys against two continuations.

## Main definitions

* `writesL` — the writes of the values `vs j` at the points `xs j`, then a continuation

## Main results

* `exec_writesL` — the run of the writes is `writeAll`
* `exec_rwKey_bind_congr` — two runs of `rwKey` agree under a relation of the value vectors
* `writesL_two_add` — the writes at `2 + L` points split after the first two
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

namespace CatCrypt.Quantum.QROM.SignTreeStartWrites

section Writes

variable {m n : ℕ}

/-- The writes of the values `vs j` at the points `xs j`, in order of `j`, followed by
`k`. -/
def writesL {β : Type} : (L : ℕ) → (Fin L → Fin m) → (Fin L → Fin n) → RWProg m n β →
    RWProg m n β
  | 0, _, _, k => k
  | L + 1, xs, vs, k => .write (xs 0) (vs 0) (writesL L (Fin.tail xs) (Fin.tail vs) k)

variable [NeZero n]

/-- The run of the writes is `writeAll`, followed by the run of the continuation. -/
theorem exec_writesL {β : Type} (d L : ℕ) (xs : Fin L → Fin m) (vs : Fin L → Fin n)
    (k : RWProg m n β) :
    (writesL L xs vs k).exec (fun x => frameLeft (readOp x) (Fin d))
        (fun x v => frameLeft (writeOp x v) (Fin d)) =
      (writeAll d L xs vs).bind fun _ => k.exec (fun x => frameLeft (readOp x) (Fin d))
        (fun x v => frameLeft (writeOp x v) (Fin d)) := by
  induction L with
  | zero => simp [writesL, writeAll]
  | succ L ih => simp [writesL, writeAll, RWProg.exec, ih, SubInstrument.bind_assoc]


/-- Two runs of `rwKey` followed by `f` and `f'` are equal when the points read agree
under a relation `Rl` of the two value vectors, the relation is kept by the updates with the
values read, and the continuations agree under the relation at zero entries left. -/
theorem exec_rwKey_bind_congr {Y : Type} [Fintype Y] {μ' : ℕ} {Ch₁ Ch₂ β β' γ : Type}
    (rd : Fin m → SubInstrument Y Y (Fin (n + 1))) (wr : Fin m → Fin n → SubInstrument Y Y Unit)
    (key : (Fin μ' → Ch₁) → Fin μ' → Fin m) (key' : (Fin μ' → Ch₂) → Fin μ' → Fin m)
    (eY : Ch₁ ≃ Fin n) (eY' : Ch₂ ≃ Fin n) (b b' : ℕ) (hb : b = b')
    (k : (Fin μ' → Ch₁) → RWProg m n β) (k' : (Fin μ' → Ch₂) → RWProg m n β')
    (f : β → SubInstrument Y Y γ) (f' : β' → SubInstrument Y Y γ)
    (Rl : ℕ → (Fin μ' → Ch₁) → (Fin μ' → Ch₂) → Prop) (hμ : 0 < μ')
    (hkey : ∀ j u v (hi : μ' - (j + b + 1) < μ'), Rl (j + 1) u v →
      key u ⟨μ' - (j + b + 1), hi⟩ = key' v ⟨μ' - (j + b + 1), hi⟩)
    (hupd : ∀ j u v (hi : μ' - (j + b + 1) < μ') (y : Fin n), Rl (j + 1) u v →
      Rl j (Function.update u ⟨μ' - (j + b + 1), hi⟩ (eY.symm y))
        (Function.update v ⟨μ' - (j + b + 1), hi⟩ (eY'.symm y)))
    (hbase : ∀ u v, Rl 0 u v → ((k u).exec rd wr).bind f = ((k' v).exec rd wr).bind f')
    (j : ℕ) (u : Fin μ' → Ch₁) (v : Fin μ' → Ch₂) (h : Rl j u v) :
    ((rwKey key eY b k j u).exec rd wr).bind f =
      ((rwKey key' eY' b' k' j v).exec rd wr).bind f' := by
  subst hb
  induction j generalizing u v with
  | zero => exact hbase u v h
  | succ j ih =>
    have hi : μ' - (j + b + 1) < μ' := by omega
    simp only [rwKey, hi, dite_true, RWProg.exec, SubInstrument.bind_assoc]
    rw [hkey j u v hi h]
    congr 1
    funext c
    exact ih _ _ (hupd j u v hi _ h)

omit [NeZero n] in
/-- The writes at `2 + L` points are the writes at the first two points, then the writes at
the other `L`. -/
theorem writesL_two_add {β : Type} (L : ℕ) (xs : Fin (2 + L) → Fin m) (vs : Fin (2 + L) → Fin n)
    (k : RWProg m n β) :
    writesL (2 + L) xs vs k = .write (xs (Fin.castAdd L 0)) (vs (Fin.castAdd L 0))
      (.write (xs (Fin.castAdd L 1)) (vs (Fin.castAdd L 1))
        (writesL L (fun t => xs (Fin.natAdd 2 t)) (fun t => vs (Fin.natAdd 2 t)) k)) := by
  have key : ∀ N (hN : 2 + L = N) (xs : Fin N → Fin m) (vs : Fin N → Fin n),
      writesL N xs vs k = .write (xs (Fin.cast hN (Fin.castAdd L 0)))
        (vs (Fin.cast hN (Fin.castAdd L 0)))
        (.write (xs (Fin.cast hN (Fin.castAdd L 1))) (vs (Fin.cast hN (Fin.castAdd L 1)))
          (writesL L (fun t => xs (Fin.cast hN (Fin.natAdd 2 t)))
            (fun t => vs (Fin.cast hN (Fin.natAdd 2 t))) k)) := by
    intro N hN
    obtain rfl : N = L + 1 + 1 := by omega
    intro xs vs
    simp only [writesL, Fin.tail]
    have h0 : Fin.cast hN (Fin.castAdd L 0) = 0 := Fin.ext rfl
    have h1 : Fin.cast hN (Fin.castAdd L 1) = Fin.succ 0 := Fin.ext rfl
    have h2 : ∀ t, Fin.cast hN (Fin.natAdd 2 t) = t.succ.succ := fun t =>
      Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]; omega)
    simp only [h0, h1, h2]
    rfl
  exact key _ rfl xs vs

end Writes

end CatCrypt.Quantum.QROM.SignTreeStartWrites
