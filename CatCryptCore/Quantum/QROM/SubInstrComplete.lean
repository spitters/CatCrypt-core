/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.KEMAdvDilate
public import CatCryptCore.Quantum.EffectWP

/-!
# Completion of sub-instruments and controlled Kraus channels

A Kraus family `K` whose Kraus sum does not increase the trace of a positive semidefinite matrix
satisfies `∑ i, (K i)ᴴ * K i ≤ 1` in the Löwner order; in particular this holds for the Kraus
operators of the branches of a sub-instrument `CPComp d α`. The defect operator
`defectOp K = √(1 - ∑ i, (K i)ᴴ * K i)` completes the family: the family on `Option ι` that sends
the junk outcome `none` to `defectOp K` and `some i` to `K i` is trace preserving.

On a register `Fin D ≃ Fin (d * s)` with a classical slot `Fin s`, Kraus families `K r` indexed
by the slot value `r` give the controlled family `K r r' i ⊗ |r'⟩⟨r|` with the defect
`B r ⊗ |junk⟩⟨r|`. It is trace preserving and acts on a state `ρ ⊗ |r⟩⟨r|` by the branches of
`K r`, the slot moving to `r'`, and by the defect, the slot moving to `junk`.

## Main definitions

* `subKraus` — Kraus operators of the branches of a sub-instrument
* `defectOp` — the defect operator of a Kraus family
* `completeKraus` — a Kraus family extended by its defect at the junk outcome
* `ctrlKraus`, `ctrlCh` — the controlled Kraus family on a classical slot and its channel

## Main results

* `one_sub_kraus_posSemidef` — a trace-nonincreasing Kraus family has `∑ Kᴴ K ≤ 1`
* `one_sub_subKraus_posSemidef` — the same for the Kraus operators of a sub-instrument
* `completeKraus_complete` — the completed family is trace preserving
* `ctrlKraus_complete`, `ctrlKraus_branch` — the controlled family is trace preserving and its
  action on a state with a classical slot
* `isTP_ctrlCh`, `ctrlCh_branch` — the same for the channel
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder MatrixOrder
open Matrix CatCrypt.Quantum

noncomputable section

namespace CatCrypt.Quantum.QROM

/-! ## Trace-nonincreasing Kraus families -/

section SubKraus

variable {d : ℕ}

/-- A Kraus family whose Kraus sum does not increase the trace of a positive semidefinite matrix
has `∑ i, (K i)ᴴ * K i ≤ 1` in the Löwner order. -/
theorem one_sub_kraus_posSemidef {ι : Type} [Fintype ι] (K : ι → Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ ρ : Matrix (Fin d) (Fin d) ℂ, ρ.PosSemidef →
      (∑ i, (K i * ρ * (K i)ᴴ).trace).re ≤ ρ.trace.re) :
    (1 - ∑ i, (K i)ᴴ * K i).PosSemidef := by
  have hS : (∑ i, (K i)ᴴ * K i).IsHermitian :=
    (posSemidef_sum _ fun i _ => posSemidef_conjTranspose_mul_self (K i)).isHermitian
  refine EffectWP.posSemidef_of_trace_mul_psd_nonneg (isHermitian_one.sub hS) fun B hB => ?_
  have htr : ((1 - ∑ i, (K i)ᴴ * K i) * B).trace = B.trace - ∑ i, (K i * B * (K i)ᴴ).trace := by
    rw [sub_mul, trace_sub, one_mul, Finset.sum_mul, trace_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => (trace_mul_cycle (K i) B (K i)ᴴ).symm)
  have hsum : 0 ≤ ∑ i, (K i * B * (K i)ᴴ).trace :=
    Finset.sum_nonneg fun i _ => (hB.mul_mul_conjTranspose_same (K i)).trace_nonneg
  have h1 := hB.trace_nonneg
  have h2 := h B hB
  rw [htr]
  rw [Complex.nonneg_iff] at h1 hsum ⊢
  simp only [Complex.sub_re, Complex.sub_im]
  constructor <;> linarith [h1.2, hsum.2]

/-- An instrument whose branches are Kraus sums has `∑ a, ∑ k, (K a k)ᴴ * K a k ≤ 1`. -/
theorem one_sub_kraus_posSemidef_of_branch {α κ : Type} [Fintype α] [Fintype κ] (C : QComp d α)
    (K : α → κ → Matrix (Fin d) (Fin d) ℂ)
    (hK : ∀ a ρ, C.branch a ρ = ∑ k, K a k * ρ * (K a k)ᴴ) :
    (1 - ∑ a, ∑ k, (K a k)ᴴ * K a k).PosSemidef := by
  have h := one_sub_kraus_posSemidef (fun p : α × κ => K p.1 p.2) fun ρ hρ => by
    have hs := C.branch_stp ρ hρ
    rw [tsum_fintype] at hs
    simp only [hK, trace_sum] at hs
    simpa only [Fintype.sum_prod_type] using hs
  simpa only [Fintype.sum_prod_type] using h

/-- The Kraus operators of branch `a` of a sub-instrument. -/
def subKraus {α : Type} (C : CPComp d α) (a : α) : Fin (d * d) → Matrix (Fin d) (Fin d) ℂ :=
  (exists_kraus_fin (C.branch_cp a)).choose

/-- Branch `a` of a sub-instrument is the Kraus sum of `subKraus C a`. -/
theorem subKraus_spec {α : Type} (C : CPComp d α) (a : α) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    C.toQComp.branch a ρ = ∑ i, subKraus C a i * ρ * (subKraus C a i)ᴴ :=
  (exists_kraus_fin (C.branch_cp a)).choose_spec ρ

/-- The Kraus operators of a sub-instrument with finitely many outcomes have
`∑ a, ∑ i, Kᴴ K ≤ 1`. -/
theorem one_sub_subKraus_posSemidef {α : Type} [Fintype α] (C : CPComp d α) :
    (1 - ∑ a, ∑ i, (subKraus C a i)ᴴ * subKraus C a i).PosSemidef :=
  one_sub_kraus_posSemidef_of_branch C.toQComp (subKraus C) (subKraus_spec C)

/-- The Kraus operators `krausOf Φ` of a sub-channel `Φ` have
`∑ i, (krausOf Φ i)ᴴ * krausOf Φ i ≤ 1`; they are the Kraus form of the local operations of
`QAdvMRGen`. -/
theorem one_sub_krausOf_posSemidef (Φ : CPComp d Unit) :
    (1 - ∑ i, (krausOf Φ i)ᴴ * krausOf Φ i).PosSemidef := by
  simpa only [Fintype.sum_unique] using
    one_sub_kraus_posSemidef_of_branch Φ.toQComp (fun _ => krausOf Φ) fun u ρ => by
      cases u
      exact krausOf_spec Φ ρ

end SubKraus

/-! ## The completion by the defect operator -/

section Complete

variable {d : ℕ} {ι : Type} [Fintype ι]

/-- The defect operator `√(1 - ∑ i, (K i)ᴴ * K i)` of a Kraus family. -/
def defectOp (K : ι → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  CFC.sqrt (1 - ∑ i, (K i)ᴴ * K i)

/-- The defect operator of a family with `∑ i, (K i)ᴴ * K i ≤ 1` squares to the defect
`1 - ∑ i, (K i)ᴴ * K i`. -/
theorem defectOp_conjTranspose_mul_self (K : ι → Matrix (Fin d) (Fin d) ℂ)
    (h : (1 - ∑ i, (K i)ᴴ * K i).PosSemidef) :
    (defectOp K)ᴴ * defectOp K = 1 - ∑ i, (K i)ᴴ * K i := by
  have h0 : 0 ≤ 1 - ∑ i, (K i)ᴴ * K i := nonneg_iff_posSemidef.mpr h
  have hs : star (defectOp K) = defectOp K := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  rw [← star_eq_conjTranspose, hs, defectOp, CFC.sqrt_mul_sqrt_self _ h0]

/-- The Kraus family `K` extended by its defect operator at the junk outcome `none`. -/
def completeKraus (K : ι → Matrix (Fin d) (Fin d) ℂ) : Option ι → Matrix (Fin d) (Fin d) ℂ :=
  fun o => o.elim (defectOp K) K

/-- The completed family agrees with `K` on every outcome other than the junk outcome. -/
@[simp]
theorem completeKraus_some (K : ι → Matrix (Fin d) (Fin d) ℂ) (i : ι) :
    completeKraus K (some i) = K i := rfl

/-- The completed family is the defect operator at the junk outcome. -/
@[simp]
theorem completeKraus_none (K : ι → Matrix (Fin d) (Fin d) ℂ) :
    completeKraus K none = defectOp K := rfl

/-- The completed family of a trace-nonincreasing Kraus family is trace preserving. -/
theorem completeKraus_complete (K : ι → Matrix (Fin d) (Fin d) ℂ)
    (h : (1 - ∑ i, (K i)ᴴ * K i).PosSemidef) :
    ∑ o, (completeKraus K o)ᴴ * completeKraus K o = 1 := by
  rw [Fintype.sum_option, completeKraus_none, defectOp_conjTranspose_mul_self K h]
  simp

end Complete

/-! ## Controlled Kraus families on a classical slot -/

section Ctrl

variable {d s t D : ℕ}

/-- The controlled Kraus family on the register `Fin (d * s)` with classical slot `Fin s`: from
slot value `r`, the operator `K r r' i` moves the slot to `r'`, and the defect `B r` moves it to
`junk`. -/
def ctrlKraus (e : Fin (d * s) ≃ Fin D) (junk : Fin s)
    (K : Fin s → Fin s → Fin t → Matrix (Fin d) (Fin d) ℂ) (B : Fin s → Matrix (Fin d) (Fin d) ℂ) :
    (Fin s × Fin s × Fin t) ⊕ Fin s → Matrix (Fin D) (Fin D) ℂ
  | .inl p => kr e (K p.1 p.2.1 p.2.2) (single p.2.1 p.1 1)
  | .inr r => kr e (B r) (single junk r 1)

/-- The controlled family is trace preserving when each `B r` completes the family `K r`. -/
theorem ctrlKraus_complete (e : Fin (d * s) ≃ Fin D) (junk : Fin s)
    (K : Fin s → Fin s → Fin t → Matrix (Fin d) (Fin d) ℂ) (B : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (hB : ∀ r, (B r)ᴴ * B r = 1 - ∑ r', ∑ i, (K r r' i)ᴴ * K r r' i) :
    ∑ x, (ctrlKraus e junk K B x)ᴴ * ctrlKraus e junk K B x = 1 := by
  have hl : ∀ p : Fin s × Fin s × Fin t,
      (ctrlKraus e junk K B (.inl p))ᴴ * ctrlKraus e junk K B (.inl p) =
        kr e ((K p.1 p.2.1 p.2.2)ᴴ * K p.1 p.2.1 p.2.2) (single p.1 p.1 1) := by
    intro p
    simp [ctrlKraus, kr_conjTranspose, kr_mul, conjTranspose_single]
  have hr : ∀ r : Fin s, (ctrlKraus e junk K B (.inr r))ᴴ * ctrlKraus e junk K B (.inr r) =
      kr e ((B r)ᴴ * B r) (single r r 1) := by
    intro r
    simp [ctrlKraus, kr_conjTranspose, kr_mul, conjTranspose_single]
  have hrow : ∀ r : Fin s, ∑ r', ∑ i, kr e ((K r r' i)ᴴ * K r r' i) (single r r 1) +
      kr e ((B r)ᴴ * B r) (single r r 1) = kr e 1 (single r r 1) := by
    intro r
    simp only [← kr_sum_left]
    rw [← kr_add_left, hB, add_sub_cancel]
  rw [Fintype.sum_sum_type]
  simp only [hl, hr, Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  simp only [hrow]
  rw [← kr_sum_right, sum_single_one, kr_one]

/-- The controlled family on a state `ρ ⊗ |r⟩⟨r|`: the branches of `K r` with the slot at `r'`,
and the defect with the slot at `junk`. -/
theorem ctrlKraus_branch (e : Fin (d * s) ≃ Fin D) (junk : Fin s)
    (K : Fin s → Fin s → Fin t → Matrix (Fin d) (Fin d) ℂ) (B : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (r : Fin s) :
    ∑ x, ctrlKraus e junk K B x * kr e ρ (single r r 1) * (ctrlKraus e junk K B x)ᴴ =
      ∑ r', kr e (∑ i, K r r' i * ρ * (K r r' i)ᴴ) (single r' r' 1) +
        kr e (B r * ρ * (B r)ᴴ) (single junk junk 1) := by
  have hl : ∀ p : Fin s × Fin s × Fin t,
      ctrlKraus e junk K B (.inl p) * kr e ρ (single r r 1) * (ctrlKraus e junk K B (.inl p))ᴴ =
        if p.1 = r then kr e (K p.1 p.2.1 p.2.2 * ρ * (K p.1 p.2.1 p.2.2)ᴴ)
          (single p.2.1 p.2.1 1) else 0 := by
    intro p
    by_cases hp : p.1 = r <;>
      simp [ctrlKraus, kr_conjTranspose, kr_mul, conjTranspose_single, hp, kr_zero_right,
        single_mul_single_of_ne]
  have hr : ∀ r₀ : Fin s,
      ctrlKraus e junk K B (.inr r₀) * kr e ρ (single r r 1) * (ctrlKraus e junk K B (.inr r₀))ᴴ =
        if r₀ = r then kr e (B r₀ * ρ * (B r₀)ᴴ) (single junk junk 1) else 0 := by
    intro r₀
    by_cases hp : r₀ = r <;>
      simp [ctrlKraus, kr_conjTranspose, kr_mul, conjTranspose_single, hp, kr_zero_right,
        single_mul_single_of_ne]
  rw [Fintype.sum_sum_type]
  simp only [hl, hr, Fintype.sum_prod_type]
  simp [kr_sum_left]

/-- The defects of the families `K r`, flattened over `Fin s × Fin t`. -/
def ctrlDefect (K : Fin s → Fin s → Fin t → Matrix (Fin d) (Fin d) ℂ) (r : Fin s) :
    Matrix (Fin d) (Fin d) ℂ :=
  defectOp fun p : Fin s × Fin t => K r p.1 p.2

/-- The flattened defect of `K r` squares to `1 - ∑ r', ∑ i, (K r r' i)ᴴ * K r r' i`. -/
theorem ctrlDefect_conjTranspose_mul_self (K : Fin s → Fin s → Fin t → Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ r, (1 - ∑ r', ∑ i, (K r r' i)ᴴ * K r r' i).PosSemidef) (r : Fin s) :
    (ctrlDefect K r)ᴴ * ctrlDefect K r = 1 - ∑ r', ∑ i, (K r r' i)ᴴ * K r r' i := by
  have h' : (1 - ∑ p : Fin s × Fin t, (K r p.1 p.2)ᴴ * K r p.1 p.2).PosSemidef := by
    simpa only [Fintype.sum_prod_type] using h r
  rw [ctrlDefect, defectOp_conjTranspose_mul_self _ h', Fintype.sum_prod_type]

/-- The controlled channel of trace-nonincreasing families `K r` on a classical slot, completed by
their defects at the slot value `junk`. -/
def ctrlCh (e : Fin (d * s) ≃ Fin D) (junk : Fin s)
    (K : Fin s → Fin s → Fin t → Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ r, (1 - ∑ r', ∑ i, (K r r' i)ᴴ * K r r' i).PosSemidef) : CPComp D Unit :=
  krausCh (fun j => ctrlKraus e junk K (ctrlDefect K)
      ((Fintype.equivFin ((Fin s × Fin s × Fin t) ⊕ Fin s)).symm j)) (by
    rw [(Fintype.equivFin _).symm.sum_comp (fun x =>
      (ctrlKraus e junk K (ctrlDefect K) x)ᴴ * ctrlKraus e junk K (ctrlDefect K) x)]
    exact ctrlKraus_complete e junk K _ (ctrlDefect_conjTranspose_mul_self K h))

/-- The controlled channel is trace preserving. -/
theorem isTP_ctrlCh (e : Fin (d * s) ≃ Fin D) (junk : Fin s)
    (K : Fin s → Fin s → Fin t → Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ r, (1 - ∑ r', ∑ i, (K r r' i)ᴴ * K r r' i).PosSemidef) :
    IsTP ((ctrlCh e junk K h).toQComp.branch ()) :=
  isTP_krausCh _ _

/-- The controlled channel on a state `ρ ⊗ |r⟩⟨r|`. -/
theorem ctrlCh_branch (e : Fin (d * s) ≃ Fin D) (junk : Fin s)
    (K : Fin s → Fin s → Fin t → Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ r, (1 - ∑ r', ∑ i, (K r r' i)ᴴ * K r r' i).PosSemidef)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (r : Fin s) :
    (ctrlCh e junk K h).toQComp.branch () (kr e ρ (single r r 1)) =
      ∑ r', kr e (∑ i, K r r' i * ρ * (K r r' i)ᴴ) (single r' r' 1) +
        kr e (ctrlDefect K r * ρ * (ctrlDefect K r)ᴴ) (single junk junk 1) := by
  unfold ctrlCh krausCh
  rw [CPComp.toQComp_mk', krausChQ_branch]
  rw [(Fintype.equivFin _).symm.sum_comp (fun x =>
    ctrlKraus e junk K (ctrlDefect K) x * kr e ρ (single r r 1) *
      (ctrlKraus e junk K (ctrlDefect K) x)ᴴ)]
  exact ctrlKraus_branch e junk K _ ρ r

end Ctrl

end CatCrypt.Quantum.QROM
