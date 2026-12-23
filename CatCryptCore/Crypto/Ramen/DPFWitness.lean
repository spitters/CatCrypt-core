/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Ramen.DPF
public import Mathlib.Data.BitVec

/-!
# Witness of the distributed point function at 128-bit seeds

`eval_add_eval`, `realKey_advantage_le` and `realKey_indist` at seeds and outputs in
`BitVec 128` (the additive group of integers modulo `2^128`) and the domain of bit strings of
length `128`. The key-privacy bound is a sum of PRG advantages of the reductions
`levelRedAt` and `leafRed`, so the remainder of the bound is `0`.

The PRGs of `bvParams` are fixed functions of the seed, so that the parameters are concrete;
the theorems hold for every PRG, which enters the bound only through the advantage terms.

## Main definitions

* `bvParams` — the tree PRG and the conversion PRG on 128-bit seeds
* `bvPoint` — the point `1⋯1` of the domain of length `128`

## Main results

* `eval_add_eval_witness` — correctness at `bvParams` for every point and pair of seeds
* `realKey_advantage_le_witness` — key privacy at `bvParams` and `bvPoint`, with `0 < 1`
* `realKey_indist_witness` — two-input key privacy at `bvParams`, with `0 < 1`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Ramen.DPF

open CatCrypt.Core CatCrypt.Crypto
open scoped ENNReal

/-- The tree PRG `s ↦ (rotl₁ s + 1, s₀, rotl₂ s + 2, s₁)` and the conversion PRG
`s ↦ rotl₃ s` on 128-bit seeds, with `sᵢ` the bit `i` of `s`. -/
def bvParams : Params (BitVec 128) (BitVec 128) where
  prg := ⟨fun s => (s.rotateLeft 1 + 1, s.getLsbD 0, s.rotateLeft 2 + 2, s.getLsbD 1)⟩
  conv := ⟨fun s => s.rotateLeft 3⟩

/-- The point of the domain of bit strings of length `128` with every bit `1`. -/
def bvPoint : List Bool := List.replicate 128 true

/-- **`eval_add_eval` at `bvParams`.** For every output `β`, root seeds `s₀`, `s₁` and
string `x` of length `128`, the two output shares at `x` sum to `β` if `x = bvPoint` and
to `0` otherwise. -/
theorem eval_add_eval_witness (x : List Bool) (hx : x.length = 128) (β s₀ s₁ : BitVec 128) :
    eval bvParams false (gen bvParams bvPoint β s₀ s₁).1 x +
        eval bvParams true (gen bvParams bvPoint β s₀ s₁).2 x =
      if x = bvPoint then β else 0 :=
  eval_add_eval bvParams bvPoint x (by simpa [bvPoint] using hx) β s₀ s₁

/-- **`realKey_advantage_le` at `bvParams` and `bvPoint`.** For every party `b`, output
`β` and distinguisher `D`, the advantage between the real key and `simKey 128` is at most
`keyPrivacyBound`; the remainder of the bound is `0`. -/
theorem realKey_advantage_le_witness :
    (∀ (b : Bool) (β : BitVec 128) (D : Key (BitVec 128) (BitVec 128) → SPComp Bool),
      AdvantageA (realKey bvParams b bvPoint β) (simKey bvPoint.length) D ≤
        keyPrivacyBound bvParams b bvPoint β D) ∧
      (0 : ℝ≥0∞) < 1 :=
  ⟨fun b β D => realKey_advantage_le bvParams b bvPoint β D, zero_lt_one⟩

/-- **`realKey_indist` at `bvParams`.** For every party `b`, points `α₀`, `α₁` of length
`128`, outputs `β₀`, `β₁` and distinguisher `D`, the advantage between the two real keys is at
most the sum of the two key-privacy bounds; the remainder of the bound is `0`. -/
theorem realKey_indist_witness :
    (∀ (b : Bool) (α₀ α₁ : List Bool), α₀.length = 128 → α₁.length = 128 →
      ∀ (β₀ β₁ : BitVec 128) (D : Key (BitVec 128) (BitVec 128) → SPComp Bool),
      AdvantageA (realKey bvParams b α₀ β₀) (realKey bvParams b α₁ β₁) D ≤
        keyPrivacyBound bvParams b α₀ β₀ D + keyPrivacyBound bvParams b α₁ β₁ D) ∧
      (0 : ℝ≥0∞) < 1 :=
  ⟨fun b α₀ α₁ h₀ h₁ β₀ β₁ D => realKey_indist bvParams b α₀ α₁ (h₀.trans h₁.symm) β₀ β₁ D,
    zero_lt_one⟩

end CatCrypt.Crypto.Ramen.DPF
