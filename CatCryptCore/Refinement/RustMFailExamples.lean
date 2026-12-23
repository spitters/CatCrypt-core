/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Refinement.RustMFailSquare
public import CatCryptCore.Refinement.RustMFailGraded

/-!
# Examples of the `RustM` failure level

Two functions in the form of the hax extraction, with the guarded operations of the hax
runtime:

* `RustPanicFree.Examples.incrIndex`, `a[x + 1]` with a checked 64-bit increment: it refines
  `fun p => Hax.index p.1 (p.2 + 1)` under `IncrIndexPre` (`incrIndex_failRefOn`), as a
  refinement square (`incrIndex_sq`), and its failure probability under every input
  distribution is at most the mass of `¬ IncrIndexPre` (`incrIndex_failMass_le`).
* `mulLoop k i`, the loop `while i != 0 { acc = acc + k; i = i - 1 }` with checked 32-bit
  arithmetic, under the Aeneas `loop`: it refines `i * k` when `0 ≤ i < 2³²`, `0 ≤ k` and
  `i * k < 2³²` (`mulLoop_failRefOn`), by the loop rule with the invariant
  `acc + i * k < 2³²`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Refinement.RustMFail.Examples

open RustPanicFree.Examples CatCrypt.Refinement.WRPDouble

/-! ## `a[x + 1]` -/

/-- `incrIndex` refines `a[x + 1]` under its precondition. -/
theorem incrIndex_failRefOn :
    FailRefOn IncrIndexPre incrIndex (fun p => Hax.index p.1 (p.2 + 1)) := by
  intro p
  refine FailRef.bind ((failRef_addM_w 64 p.2 1).mono ?_) (failRef_indexM p.1 (p.2 + 1)) ?_
  · intro ⟨h0, _, h2⟩; exact ⟨by omega, h2⟩
  · intro ⟨h0, h1, _⟩; exact ⟨by omega, h1⟩

/-- The same refinement as a refinement square of the `RustM` level. -/
theorem incrIndex_sq :
    Sq rustLevels (.mk (fun p => (pure (Hax.index p.1 (p.2 + 1)) : RustM Int)))
      (preV IncrIndexPre) (WRPTransformers.VHom.id _) (.mk incrIndex) :=
  failRefOn_iff_sq.1 incrIndex_failRefOn

/-- Under every input distribution, `incrIndex` fails with probability at most the mass of the
inputs outside its precondition. -/
theorem incrIndex_failMass_le (D : PMF (Array Int × Int)) :
    failMass D incrIndex ≤ D.toOuterMeasure {p | ¬ IncrIndexPre p} :=
  failMass_le_of_failRefOn incrIndex_failRefOn

/-! ## A counted loop with checked arithmetic -/

/-- The body of `while i != 0 { acc = acc + k; i = i - 1 }` on the state `(i, acc)`, with
checked 32-bit addition and subtraction. -/
def mulLoopBody (k : ℤ) (s : ℤ × ℤ) : RustM (HaxLean.Aeneas.Std.ControlFlow (ℤ × ℤ) ℤ) :=
  if s.1 = 0 then pure (.done s.2) else do
    let acc ← Hax.addM_w 32 s.2 k
    let i ← Hax.subM_w 32 s.1 1
    pure (.cont (i, acc))

/-- `k` added `i` times to `0`, by the Aeneas `loop`. -/
def mulLoop (k i : ℤ) : RustM ℤ :=
  HaxLean.Aeneas.Std.loop (mulLoopBody k) (i, 0)

/-- The invariant of `mulLoop`: the remaining additions do not overflow. -/
def MulInv (k : ℤ) (s : ℤ × ℤ) : Prop :=
  0 ≤ s.1 ∧ s.1 < 2 ^ 32 ∧ 0 ≤ k ∧ 0 ≤ s.2 ∧ s.2 + s.1 * k < 2 ^ 32

/-- The pure step of the loop body. -/
def mulStep (k : ℤ) (s : ℤ × ℤ) : HaxLean.Aeneas.Std.ControlFlow (ℤ × ℤ) ℤ :=
  if s.1 = 0 then .done s.2 else .cont (s.1 - 1, s.2 + k)

/-- The body refines its pure step under the invariant. -/
theorem mulLoopBody_failRefOn (k : ℤ) : FailRefOn (MulInv k) (mulLoopBody k) (mulStep k) := by
  intro ⟨i, acc⟩ ⟨hi0, hi1, hk, ha, hs⟩
  dsimp only at hi0 hi1 ha hs
  unfold mulLoopBody mulStep
  by_cases h : i = 0
  · simp only [h, ite_true]
    rfl
  · simp only [h, ite_false]
    have hik : k ≤ i * k := le_mul_of_one_le_left hk (by omega)
    exact FailRef.bind (P := True)
      ((failRef_addM_w 32 acc k).mono fun _ => ⟨by omega, by omega⟩)
      (FailRef.bind ((failRef_subM_w 32 i 1).mono fun _ => ⟨by omega, by omega⟩)
        (FailRef.pure True _) (fun _ => trivial)) (fun _ => trivial) trivial

/-- **`mulLoop` refines multiplication** when the product fits in 32 bits. -/
theorem mulLoop_failRefOn (k : ℤ) :
    FailRefOn (fun i => 0 ≤ i ∧ i < 2 ^ 32 ∧ 0 ≤ k ∧ i * k < 2 ^ 32) (mulLoop k)
      (fun i => i * k) := by
  have hl := FailRefOn.loop (inv := MulInv k) (step := mulStep k)
    (fun s => s.2 + s.1 * k) (fun s => s.1.toNat) (mulLoopBody_failRefOn k)
    (fun ⟨i, acc⟩ y _ hs => by
      unfold mulStep at hs
      split at hs
      · cases hs
        simp_all
      · cases hs)
    (fun ⟨i, acc⟩ s' ⟨hi0, hi1, hk, ha, hsum⟩ hs => by
      unfold mulStep at hs
      split at hs
      · cases hs
      · cases hs
        rename_i h
        refine ⟨⟨by simp; omega, by simp; omega, hk, by simp; omega, ?_⟩, ?_, ?_⟩
        · simp only; nlinarith
        · simp only; omega
        · simp only; ring)
  intro i ⟨h0, h1, hk, hik⟩
  have := hl (i, 0) ⟨h0, h1, hk, le_rfl, by simpa using hik⟩
  simpa [mulLoop] using this

end CatCrypt.Refinement.RustMFail.Examples
