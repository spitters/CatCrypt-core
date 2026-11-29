/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCMonad.CPCompUC
public import CatCryptCore.Crypto.UCMonad.DiamondEmulation
public import CatCryptCore.Crypto.UCMonad.DiamondTensorStable
public import CatCryptCore.Crypto.UCMonad.DiamondDominates

/-!
# UC over completely positive instruments with the diamond distance

`CPCompDiamond d` is a type synonym of `CPComp d` with the same monad, coproduct
map and failure, and a `UCMonad` instance whose distance is the diamond distance
`qdistDiamond` of the underlying instruments. The diamond distance includes a
reference register, so it bounds distinguishers entangled with the register.
The synonym is a plain definition, so instance search keeps it apart from the
`UCMonad (CPComp d)` instance with distance `cpSdist`.

## Main definitions

* `CPCompDiamond d`: the type synonym of `CPComp d`
* `CPCompDiamond.ofCPComp`, `CPCompDiamond.toCPComp`: the identity maps between
  `CPComp d` and the synonym
* `diamondSdist`: the diamond distance of two Kleisli morphisms into `CPComp d`
* `instance : UCMonad (CPCompDiamond d)`: `CPComp.mapSum`, `CPComp.qfail` and
  `diamondSdist`

## Main results

* `diamondSdist_comp_right`, `diamondSdist_comp_left`: post- and pre-composition
  do not increase the diamond distance
* `cpSdist_le_diamondSdist`: the diamond distance dominates `cpSdist`
* `ucSdist_cpComp_le_ucSdist_diamond`: the identity map from `CPComp d` to
  `CPCompDiamond d` does not decrease the distance, so the identity map back to
  `CPComp d` does not increase it
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal
open CatCrypt.Quantum
open CatCrypt.Crypto.UCMonad.DiamondNorm
open CatCrypt.Crypto.UCMonad.DiamondDominates
open CatCrypt.Crypto.UCMonad.DiamondTensorStable
open CatCrypt.Crypto.UCMonad.DiamondEmulation
open CatCrypt.Crypto.UCMonad.CPCompUC
open UCMonad

namespace CatCrypt.Crypto.UCMonad.CPCompDiamondUC

variable {d : ℕ}

/-! ## The type synonym -/

/-- `CPComp d` with the diamond distance as its `UCMonad` distance. It is a plain
definition, so instance search does not unfold it to `CPComp d`. -/
def CPCompDiamond (d : ℕ) (α : Type) : Type := CPComp d α

namespace CPCompDiamond

/-- The identity map from `CPComp d` to the synonym. -/
def ofCPComp {α : Type} (c : CPComp d α) : CPCompDiamond d α := c

/-- The identity map from the synonym to `CPComp d`. -/
def toCPComp {α : Type} (c : CPCompDiamond d α) : CPComp d α := c

end CPCompDiamond

/-- The monad of `CPComp d`. -/
noncomputable instance : Monad (CPCompDiamond d) := inferInstanceAs (Monad (CPComp d))

/-- The monad laws of `CPComp d`. -/
instance : LawfulMonad (CPCompDiamond d) := inferInstanceAs (LawfulMonad (CPComp d))

/-! ## The distance -/

/-- The diamond distance of two Kleisli morphisms into `CPComp d`: `qdistDiamond`
of the underlying instruments, with the complete-positivity proofs they carry. -/
noncomputable def diamondSdist {α β : Type} (f g : α → CPComp d β) : ℝ≥0∞ :=
  qdistDiamond (fun a => (f a).toQComp) (fun a => (g a).toQComp)
    (fun a => (f a).branch_cp) (fun a => (g a).branch_cp)

/-- `qdistDiamond` depends on its channels only, not on the proofs. -/
theorem qdistDiamond_congr {α β : Type} {f f' g g' : α → QComp d β}
    (hf : IsCPChannel f) (hg : IsCPChannel g) (hf' : IsCPChannel f') (hg' : IsCPChannel g')
    (h₁ : f = f') (h₂ : g = g') :
    qdistDiamond f g hf hg = qdistDiamond f' g' hf' hg' := by
  subst h₁ h₂
  rfl

/-- The instrument of a bind of CP instruments is `QComp.qbind` of the instruments. -/
theorem toQComp_bind_eq_qbind {α β : Type} (c : CPComp d α) (k : α → CPComp d β) :
    (c >>= k).toQComp = QComp.qbind c.toQComp fun b => (k b).toQComp :=
  CPComp.toQComp_bind c k

/-- The instrument of a bind of CP instruments is a CP channel. -/
theorem isCPChannel_bind {α β γ : Type} (f : α → CPComp d β) (k : β → CPComp d γ) :
    IsCPChannel fun a => QComp.qbind (f a).toQComp fun b => (k b).toQComp :=
  fun a => qbind_branch_isCPMap _ _ (f a).branch_cp fun b => (k b).branch_cp

/-- The diamond distance of a morphism to itself is zero. -/
theorem diamondSdist_self {α β : Type} (f : α → CPComp d β) : diamondSdist f f = 0 :=
  qdistDiamond_self _ _

/-- The diamond distance is symmetric. -/
theorem diamondSdist_sym {α β : Type} (f g : α → CPComp d β) :
    diamondSdist f g = diamondSdist g f :=
  qdistDiamond_sym _ _ _ _

/-- The diamond distance satisfies the triangle inequality. -/
theorem diamondSdist_triangle {α β : Type} (f g h : α → CPComp d β) :
    diamondSdist f h ≤ diamondSdist f g + diamondSdist g h :=
  qdistDiamond_triangle _ _ _ _ _ _

/-- Post-composition does not increase the diamond distance. -/
theorem diamondSdist_comp_right {α β γ : Type} (f g : α → CPComp d β)
    (k : β → CPComp d γ) :
    diamondSdist (fun a => f a >>= k) (fun a => g a >>= k) ≤ diamondSdist f g := by
  exact (qdistDiamond_congr _ _ (isCPChannel_bind f k) (isCPChannel_bind g k)
    (funext fun a => toQComp_bind_eq_qbind (f a) k)
    (funext fun a => toQComp_bind_eq_qbind (g a) k)).trans_le
    (qdistDiamond_comp_right _ _ _ _ _ (fun b => (k b).branch_cp) _ _)

/-- Pre-composition with a shared prefix does not increase the diamond distance. -/
theorem diamondSdist_comp_left {α β γ : Type} (f : α → CPComp d β)
    (g₁ g₂ : β → CPComp d γ) :
    diamondSdist (fun a => f a >>= g₁) (fun a => f a >>= g₂) ≤ diamondSdist g₁ g₂ := by
  exact (qdistDiamond_congr _ _ (isCPChannel_bind f g₁) (isCPChannel_bind f g₂)
    (funext fun a => toQComp_bind_eq_qbind (f a) g₁)
    (funext fun a => toQComp_bind_eq_qbind (f a) g₂)).trans_le
    (qdistDiamond_comp_left _ _ _ (fun a => (f a).branch_cp) _ _ _ _)

/-- The diamond distance dominates `cpSdist`. -/
theorem cpSdist_le_diamondSdist {α β : Type} (f g : α → CPComp d β) :
    cpSdist f g ≤ diamondSdist f g :=
  cpSdist_le_qdistDiamond f g

/-! ## The `UCMonad` instance -/

/-- The `UCMonad` structure of `CPComp d` with the diamond distance. -/
noncomputable instance : UCMonad (CPCompDiamond d) where
  ucMapSum := CPComp.mapSum
  ucMapSum_inl := CPComp.mapSum_inl
  ucMapSum_inr := CPComp.mapSum_inr
  ucMapSum_pure_pure := CPComp.mapSum_pure_pure
  ucMapSum_pure_kleisli := fun f g => CPComp.mapSum_pure_kleisli f g
  ucFail := CPComp.qfail
  ucBind_fail := fun c => CPComp.qbind_qfail c
  ucSdist := diamondSdist
  ucSdist_self := diamondSdist_self
  ucSdist_sym := diamondSdist_sym
  ucSdist_triangle := diamondSdist_triangle
  ucSdist_comp_right := diamondSdist_comp_right
  ucSdist_comp_left := diamondSdist_comp_left

/-- Unfolding lemma of the distance field of `UCMonad (CPCompDiamond d)`. -/
theorem ucSdist_eq_diamondSdist {α β : Type} (f g : α → CPCompDiamond d β) :
    UCMonadMetric.ucSdist f g =
      diamondSdist (fun a => (f a).toCPComp) (fun a => (g a).toCPComp) := rfl

/-- The `cpSdist` distance of `UCMonad (CPComp d)` is at most the diamond distance
of `UCMonad (CPCompDiamond d)` between the images under `CPCompDiamond.ofCPComp`. -/
theorem ucSdist_cpComp_le_ucSdist_diamond {α β : Type} (f g : α → CPComp d β) :
    UCMonadMetric.ucSdist (T := CPComp d) f g ≤
      UCMonadMetric.ucSdist (T := CPCompDiamond d)
        (fun a => CPCompDiamond.ofCPComp (f a)) (fun a => CPCompDiamond.ofCPComp (g a)) :=
  cpSdist_le_diamondSdist f g

end CatCrypt.Crypto.UCMonad.CPCompDiamondUC
