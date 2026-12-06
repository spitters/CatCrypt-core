/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.ApproxRelational

@[expose] public section

set_option autoImplicit false

/-!
# Mixed-State Self-Coupling over the Symmetric Subspace

The spectral upgrade of the pure-state diagonal coupling of
`CatCrypt.Quantum.RelationalWP`: **every** PSD (sub-normalized) state couples
with itself over the symmetric-subspace projector `symProj = (I + SWAP)/2`.

## Construction

The pure case (`qCoupling_symProj_pure`) witnesses the coupling of `vvᴴ` with
itself by the rank-one state `(v ⊗ v)(v ⊗ v)ᴴ`. For a mixed `ρ`, the spectral
theorem decomposes `ρ = ∑ₖ pₖ vₖvₖᴴ` with `pₖ ≥ 0` and unit `vₖ` (the
eigenvalues and the columns of the eigenvector unitary); the witness is the
matching convex combination `σ = ∑ₖ pₖ (vₖ ⊗ vₖ)(vₖ ⊗ vₖ)ᴴ`:

* each summand is PSD, supported in `symProj` (each `vₖ ⊗ vₖ` is SWAP-fixed),
  and has partial traces `pₖ vₖvₖᴴ` — exactly as in the pure case;
* PSD-ness, support, and marginals are all closed under non-negative scaling
  and finite sums (`QCoupling.smul_real`, `QCoupling.sum`).

## Theorem ladder

* `unitaryGroup_col_unit`, `mul_diagonal_mul_conjTranspose_eq_sum`,
  `posSemidef_eq_sum_rank_one` — the spectral decomposition: a PSD matrix is a
  non-negative combination of rank-one outer products of unit vectors;
* `QCoupling.smul_real` — couplings are closed under non-negative real
  scaling (the missing half of bind-additivity for convex combinations);
* `qCoupling_symProj_mixed` — **the mixed-state diagonal coupling**: every
  PSD state self-couples over quantum equality;
* exact-layer corollaries: `qRHoare_symProj_branch_eq` /
  `qRHoare_symProj_diag_branch_eq` — programs related at quantum equality
  agree on **all** PSD inputs (the pure-input restriction of
  `qRHoare_symProj_branch_eq_pure` is gone);
* graded-layer corollaries: `qSubCoupling_symProj_mixed`,
  `qRHoareApprox_symProj_absDiff_prTrue_Q` — the `qdist`-summand adequacy of
  `CatCrypt.Quantum.ApproxRelational` at **every** density input, with the
  self-coupling side condition discharged;
* supremum forms: `qRHoareApprox_symProj_sup_absDiff_prTrue_Q` (two fixed
  programs) and `qRHoareApprox_symProj_qdist_le` (Kleisli families) — the
  latter is, term for term, the supremum defining `UCMonad.QuantumUC.qdist`,
  so a graded relational derivation at quantum equality bounds
  `qdist f g ≤ ENNReal.ofReal ε`. The suprema are stated locally (mirroring
  how `ApproxRelational` keeps the `qdist` summand local) to preserve the
  Quantum-layer / Crypto-layer import direction.

## References

* Unruh, D. — *Quantum relational Hoare logic*, POPL 2019 (quantum equality
  as the symmetric subspace).
* Barthe, G., Hsu, J., Ying, M., Yu, N., Zhou, L. — *Relational proofs for
  quantum programs*, POPL 2020.
-/

open scoped Matrix ComplexOrder ENNReal
open Matrix Classical

noncomputable section

namespace CatCrypt.Quantum.MixedCoupling

open CatCrypt.Quantum.PartialTrace
open CatCrypt.Quantum.TensorProduct
open CatCrypt.Quantum.RelationalWP
open CatCrypt.Quantum.ApproxRelational

variable {d d₁ d₂ : ℕ} {α : Type}

/-! ## Spectral decomposition: rank-one decomposition of PSD matrices -/

/-- Columns of a unitary matrix are unit vectors. -/
theorem unitaryGroup_col_unit (U : Matrix.unitaryGroup (Fin d) ℂ) (k : Fin d) :
    star (fun i => (U : Matrix (Fin d) (Fin d) ℂ) i k)
      ⬝ᵥ (fun i => (U : Matrix (Fin d) (Fin d) ℂ) i k) = 1 := by
  have h := Matrix.UnitaryGroup.star_mul_self U
  have hkk : (star (U : Matrix (Fin d) (Fin d) ℂ) * U) k k = 1 := by
    rw [h, Matrix.one_apply_eq]
  calc star (fun i => (U : Matrix (Fin d) (Fin d) ℂ) i k)
        ⬝ᵥ (fun i => (U : Matrix (Fin d) (Fin d) ℂ) i k)
      = (star (U : Matrix (Fin d) (Fin d) ℂ) * U) k k := by
        simp [dotProduct, Matrix.mul_apply, Matrix.star_apply]
    _ = 1 := hkk

/-- Conjugating a diagonal matrix is a weighted sum of rank-one outer
products of the conjugating matrix's columns. -/
theorem mul_diagonal_mul_conjTranspose_eq_sum
    (U : Matrix (Fin d) (Fin d) ℂ) (f : Fin d → ℂ) :
    U * Matrix.diagonal f * Uᴴ
      = ∑ k, f k • vecMulVec (fun i => U i k) (star fun i => U i k) := by
  ext i j
  rw [Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  simp only [Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  ring

/-- **Rank-one spectral decomposition**: every PSD matrix is a non-negative
combination of rank-one outer products of unit vectors — the eigenvalues
paired with the columns of the eigenvector unitary. -/
theorem posSemidef_eq_sum_rank_one {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.PosSemidef) :
    ∃ (p : Fin d → ℝ) (v : Fin d → Fin d → ℂ),
      (∀ k, 0 ≤ p k) ∧ (∀ k, star (v k) ⬝ᵥ v k = 1) ∧
      ρ = ∑ k, ((p k : ℝ) : ℂ) • vecMulVec (v k) (star (v k)) := by
  refine ⟨hρ.isHermitian.eigenvalues,
    fun k i => (hρ.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) i k,
    hρ.eigenvalues_nonneg,
    fun k => unitaryGroup_col_unit _ k, ?_⟩
  have hs := hρ.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    mul_diagonal_mul_conjTranspose_eq_sum] at hs
  exact hs

/-! ## Couplings are closed under non-negative scaling -/

/-- Couplings scale: a non-negative real multiple of a coupled pair is
coupled, witnessed by the scaled witness. Together with `QCoupling.sum`
this closes couplings under convex (indeed conical) combinations. -/
theorem _root_.CatCrypt.Quantum.RelationalWP.QCoupling.smul_real
    {P : Proj (d₁ * d₂)}
    {ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (h : QCoupling P ρ₁ ρ₂) {c : ℝ} (hc : 0 ≤ c) :
    QCoupling P ((c : ℂ) • ρ₁) ((c : ℂ) • ρ₂) := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨(c : ℂ) • σ,
    hσ.psd.smul (Complex.zero_le_real.mpr hc),
    suppLE_smul _ hσ.supp,
    by rw [map_smul, hσ.marg_fst],
    by rw [map_smul, hσ.marg_snd]⟩

/-! ## The mixed-state diagonal coupling -/

/-- **The mixed-state diagonal coupling**: every PSD (sub-normalized) state
couples with itself over the symmetric subspace. Spectral route: decompose
`ρ = ∑ₖ pₖ vₖvₖᴴ` and assemble the pure-state witnesses
`pₖ (vₖ ⊗ vₖ)(vₖ ⊗ vₖ)ᴴ` by conical combination. Removes the pure-input
restriction of `qCoupling_symProj_pure`. -/
theorem qCoupling_symProj_mixed {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.PosSemidef) : QCoupling (symProj d) ρ ρ := by
  obtain ⟨p, v, hp, hv, hdecomp⟩ := posSemidef_eq_sum_rank_one hρ
  rw [hdecomp]
  exact QCoupling.sum fun k _ =>
    (qCoupling_symProj_pure (v k) (hv k)).smul_real (hp k)

/-! ## Exact-layer adequacy at mixed inputs -/

/-- **Equality adequacy at all PSD inputs**: programs `qRHoare`-related at
quantum equality (with marginal-forcing postconditions) produce equal branch
outputs on every PSD input — the mixed-state generalization of
`qRHoare_symProj_branch_eq_pure`. -/
theorem qRHoare_symProj_branch_eq {Q : α → Proj (d * d)} {C₁ C₂ : QComp d α}
    (h : qRHoare (symProj d) C₁ C₂ Q) (hQ : ∀ a, MarginalEq (Q a))
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef) (a : α) :
    C₁.branch a ρ = C₂.branch a ρ :=
  qRHoare_branch_eq h hQ (qCoupling_symProj_mixed hρ) a

/-- Fully concrete corollary at the diagonal quantum-equality postcondition,
at every PSD input. -/
theorem qRHoare_symProj_diag_branch_eq {C₁ C₂ : QComp d α}
    (h : qRHoare (symProj d) C₁ C₂ (fun _ => symProj d))
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef) (a : α) :
    C₁.branch a ρ = C₂.branch a ρ :=
  qRHoare_symProj_branch_eq h (fun _ => marginalEq_symProj) hρ a

/-! ## Graded-layer adequacy at mixed inputs -/

/-- Every PSD state self-couples over quantum equality at grade `0`
(graded-layer form of the mixed-state diagonal coupling). -/
theorem qSubCoupling_symProj_mixed {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.PosSemidef) : QSubCoupling 0 (symProj d) ρ ρ :=
  QSubCoupling.of_qCoupling (qCoupling_symProj_mixed hρ)

/-- **Distinguisher adequacy at every density input** (the `qdist` summand):
a grade-`ε` judgment at quantum equality with marginal-forcing
postconditions bounds the distinguishing statistic
`absDiff (prTrue_Q (C₁ >>= D)) (prTrue_Q (C₂ >>= D))` by `ofReal ε` for
**every** distinguisher `D` and **every** density input `ρ` — the
self-coupling precondition of `qRHoareApprox_absDiff_prTrue_Q` is
discharged by the mixed-state diagonal coupling. -/
theorem qRHoareApprox_symProj_absDiff_prTrue_Q [Fintype α]
    {Q : α → Proj (d * d)} {C₁ C₂ : QComp d α} {ε : ℝ}
    (h : qRHoareApprox ε (symProj d) C₁ C₂ Q) (hQ : ∀ a, MarginalEq (Q a))
    (ρ : DensityMatrix d) (D : α → QComp d Bool) :
    absDiff (prTrue_Q (QComp.qbind C₁ D) ρ) (prTrue_Q (QComp.qbind C₂ D) ρ)
      ≤ ENNReal.ofReal ε :=
  qRHoareApprox_absDiff_prTrue_Q h hQ ρ (qCoupling_symProj_mixed ρ.psd) D

/-! ### Supremum forms

The suprema below are stated locally — over distinguishers and density
inputs (and a Kleisli input for the family form) — rather than by importing
the Crypto-layer `UCMonad.QuantumUC.qdist`, to keep the Quantum → Crypto
import direction. The family form is, term for term, the supremum defining
`qdist`, so in the UC layer it reads
`qdist f g ≤ ENNReal.ofReal ε` by `iSup`-congruence. -/

/-- **Supremum-form adequacy** for two fixed programs: a grade-`ε` judgment
at quantum equality bounds the distinguisher supremum over all `D` and all
density inputs by `ofReal ε`. -/
theorem qRHoareApprox_symProj_sup_absDiff_prTrue_Q [Fintype α]
    {Q : α → Proj (d * d)} {C₁ C₂ : QComp d α} {ε : ℝ}
    (h : qRHoareApprox ε (symProj d) C₁ C₂ Q) (hQ : ∀ a, MarginalEq (Q a)) :
    (⨆ (D : α → QComp d Bool) (ρ : DensityMatrix d),
        absDiff (prTrue_Q (QComp.qbind C₁ D) ρ)
                (prTrue_Q (QComp.qbind C₂ D) ρ))
      ≤ ENNReal.ofReal ε :=
  iSup_le fun D => iSup_le fun ρ =>
    qRHoareApprox_symProj_absDiff_prTrue_Q h hQ ρ D

/-- **`qdist`-form adequacy** for Kleisli families: if every pair
`f x ~ g x` is grade-`ε` related at quantum equality, the full
distinguisher-input-density supremum — the defining supremum of
`UCMonad.QuantumUC.qdist f g`, stated locally — is at most `ofReal ε`. -/
theorem qRHoareApprox_symProj_qdist_le [Fintype α] {ι : Type}
    {Q : α → Proj (d * d)} {f g : ι → QComp d α} {ε : ℝ}
    (h : ∀ x, qRHoareApprox ε (symProj d) (f x) (g x) Q)
    (hQ : ∀ a, MarginalEq (Q a)) :
    (⨆ (D : α → QComp d Bool) (x : ι) (ρ : DensityMatrix d),
        absDiff (prTrue_Q (QComp.qbind (f x) D) ρ)
                (prTrue_Q (QComp.qbind (g x) D) ρ))
      ≤ ENNReal.ofReal ε :=
  iSup_le fun D => iSup_le fun x => iSup_le fun ρ =>
    qRHoareApprox_symProj_absDiff_prTrue_Q (h x) hQ ρ D

end CatCrypt.Quantum.MixedCoupling
