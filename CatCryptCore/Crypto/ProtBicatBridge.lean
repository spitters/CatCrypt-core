/-
Copyright (c) 2024 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Category.ProtBicat
public import CatCryptCore.Crypto.UCMonad.SPCompInstance
public import CatCryptCore.Crypto.UCComposition

/-!
# Protocol Bicategory Bridge: Abstract ↔ Concrete

This file connects the abstract protocol bicategory (`ProtBicat T`) to the
concrete CatCrypt composition infrastructure (`compile`, `sdist`).

## Main results

### ucMapSum Non-Expansiveness
* `sdist_ucMapSum_right` — `mapSum` is non-expansive in its first argument
  (discharges the `hcoPPL` hypothesis from `sdist_hcomp`)

### Unconditional sdist_hcomp for SPComp
* `sdist_hcomp_SPComp` — horizontal composition preserves sdist for `SPComp`,
  with no hypothesis beyond the distance bounds

### Structural Correspondence
* `compile_eq_bind_ucMapSum` — `compile` factors as `>>= ucMapSum pure impl`
* `hcomp_prot_eq_bind_ucMapSum` — `hcomp` factors as `>>= ucMapSum Q.prot pure >>= wrap`

Both horizontal composition (`hcomp`) and subroutine substitution (`compile`)
are Kleisli composition with `ucMapSum`, just with **swapped arguments**:
- `compile ρ impl = fun a => ρ a >>= ucMapSum pure impl` (processes `.inr`)
- `(P.hcomp Q).prot ≈ fun a => P.prot a >>= ucMapSum Q.prot pure >>= wrap` (processes `.inl`)

### Deriving Concrete from Abstract
* `sdist_compile_of_generic` — derives `sdist_compile` from `ucSdist_comp_add`
  and `sdist_ucMapSum_right`, showing the concrete composition theorem is
  a corollary of the generic framework
-/

@[expose] public section

namespace UCMonad

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open scoped ENNReal

/-! ## ucMapSum Non-Expansiveness -/

/-- `mapSum` is non-expansive in its first argument when the second is held fixed.
    This discharges the `hcoPPL` hypothesis in `sdist_hcomp` for `SPComp`.

    The proof uses `sdist_mapSum_le` with the second pair equal (`g₁ = g₂`),
    giving `sdist f₁ f₂ ⊔ 0 = sdist f₁ f₂`. -/
theorem sdist_ucMapSum_right {α β γ δ : Type}
    (f₁ f₂ : α → SPComp β) (g : γ → SPComp δ) :
    sdist (mapSum f₁ g) (mapSum f₂ g) ≤ sdist f₁ f₂ :=
  calc sdist (mapSum f₁ g) (mapSum f₂ g)
      ≤ sdist f₁ f₂ ⊔ sdist g g := sdist_mapSum_le f₁ f₂ g g le_rfl le_rfl
    _ = sdist f₁ f₂ ⊔ 0 := by rw [sdist_self]
    _ = sdist f₁ f₂ := by simp

/-! ## sdist_hcomp Unconditional for SPComp -/

/-- **UC interchange for SPComp** (unconditional): horizontal composition
    preserves sdist additively, with no abstract hypothesis.

    This instantiates `sdist_hcomp` at `T = SPComp` and discharges `hcoPPL`
    via `sdist_ucMapSum_right`. -/
theorem sdist_hcomp_SPComp
    {a b c I₁ I₂ : Type} {ε₁ ε₂ : ℝ≥0∞}
    {π₁ F₁ : a → SPComp (b ⊕ I₁)} {π₂ F₂ : b → SPComp (c ⊕ I₂)}
    (h₁ : sdist π₁ F₁ ≤ ε₁)
    (h₂ : sdist π₂ F₂ ≤ ε₂) :
    let mk (p : a → SPComp (b ⊕ I₁)) (q : b → SPComp (c ⊕ I₂)) :
        a → SPComp (c ⊕ (I₁ ⊕ I₂)) :=
      fun a => p a >>= fun x => match x with
        | Sum.inl m => q m >>= fun y => match y with
          | Sum.inl o => pure (Sum.inl o) | Sum.inr j => pure (Sum.inr (Sum.inr j))
        | Sum.inr i => pure (Sum.inr (Sum.inl i))
    sdist (mk π₁ π₂) (mk F₁ F₂) ≤ ε₁ + ε₂ :=
  sdist_hcomp h₁ h₂ (fun f₁ f₂ g => sdist_ucMapSum_right f₁ f₂ g)

/-! ## Structural Correspondence -/

/-- `compile` factors as Kleisli composition with `ucMapSum pure impl`.
    This shows `compile` is a special case of the `ucMapSum`-based composition
    that underlies the protocol bicategory.

    The right-hand side processes the `.inr` (interface) channel via `impl`,
    while passing `.inl` (honest output) through unchanged. -/
theorem compile_eq_bind_ucMapSum {α β γ δ : Type}
    (ρ : α → SPComp (β ⊕ γ)) (impl : γ → SPComp δ) :
    compile ρ impl
    = fun a => ρ a >>= UCMonadBase.ucMapSum (T := SPComp) pure impl := by
  rfl

/-- `hcomp` factors as Kleisli composition with `ucMapSum Q.prot pure`
    followed by coproduct reassociation.

    The left-hand side processes the `.inl` (honest output) channel via `Q.prot`,
    while passing `.inr` (P's interface) through unchanged. This is the DUAL
    of `compile`, which processes `.inr`. -/
theorem hcomp_prot_eq_bind_ucMapSum {hon mid out : Type}
    (P : ProtObj SPComp hon mid) (Q : ProtObj SPComp mid out) :
    (P.hcomp Q).prot = fun a =>
      P.prot a >>= UCMonadBase.ucMapSum (T := SPComp) Q.prot pure >>= fun z =>
        match z with
        | .inl (.inl o) => pure (.inl o)
        | .inl (.inr j) => pure (.inr (.inr j))
        | .inr i => pure (.inr (.inl i)) := by
  funext a; simp only [ProtObj.hcomp, bind_assoc]
  congr 1; funext x; cases x with
  | inl m =>
    simp only [UCMonadBase.ucMapSum_inl, bind_assoc, pure_bind]
    congr 1; funext y; cases y <;> simp
  | inr i =>
    simp only [UCMonadBase.ucMapSum_inr, pure_bind]

/-! ## Deriving Concrete from Abstract -/

/-- **Bridge theorem**: `sdist_compile` follows from the generic `ucSdist_comp_add`
    (the same tool used by `sdist_hcomp`) plus `sdist_ucMapSum_right`.

    This shows the concrete UC composition theorem is a corollary of the
    abstract framework, closing the gap between the two layers. -/
theorem sdist_compile_of_generic {α β γ δ : Type} {ε₁ ε₂ : ℝ≥0∞}
    (π F : α → SPComp (β ⊕ γ))
    (ρ_real ρ_ideal : γ → SPComp δ)
    (hπ : sdist π F ≤ ε₁)
    (hρ : sdist ρ_real ρ_ideal ≤ ε₂) :
    sdist (compile π ρ_real) (compile F ρ_ideal) ≤ ε₁ + ε₂ := by
  -- Factor compile through ucMapSum
  rw [compile_eq_bind_ucMapSum, compile_eq_bind_ucMapSum]
  -- Apply the generic composition theorem
  exact ucSdist_comp_add π F _ _ hπ <| calc
    sdist (mapSum (SPComp.pure (α := β)) ρ_real)
        (mapSum (SPComp.pure (α := β)) ρ_ideal)
      ≤ sdist (SPComp.pure (α := β)) SPComp.pure ⊔ sdist ρ_real ρ_ideal :=
        sdist_mapSum_le _ _ _ _ le_rfl le_rfl
    _ = 0 ⊔ sdist ρ_real ρ_ideal := by rw [sdist_self]
    _ = sdist ρ_real ρ_ideal := by simp
    _ ≤ ε₂ := hρ

end UCMonad
