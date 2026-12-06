/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.MixedCoupling

@[expose] public section

set_option autoImplicit false

/-!
# Program Rules for the Quantum Relational Judgements

Program rules for the exact coupling judgement `qRHoare` of
`CatCrypt.Quantum.RelationalWP` and the graded judgement `qRHoareApprox` of
`CatCrypt.Quantum.ApproxRelational`, for Kraus instruments and unitary
channels. Each rule gives an explicit coupling witness: a coupling `σ` of the
inputs over `P` is conjugated by a product operator `K` on `H₁ ⊗ H₂`, and the
partial traces of `K σ Kᴴ` are computed from those of `σ`.

## Main definitions

* `Proj.conj P W hW` — the image `W P Wᴴ` of a projector under an isometry.
* `qotpEnc`, `keyDraw`, `qotpEncDec`, `qotpSkip` — the quantum one-time pad
  over a weighted family of key unitaries, encryption followed by decryption,
  and the reference program that draws the key and skips.

## Main results

* `IsQCoupling.kraus_sync` and `qRHoare_ofKraus_sync` — the synchronised
  measurement rule: both sides measure with complete Kraus families on the
  same outcomes, the precondition lies where `M_a ⊗ N_b` vanishes for
  `a ≠ b`, and the postcondition at `a` contains the image of the
  precondition under `M_a ⊗ N_a`.
* `IsQCoupling.kraus_shared` and `qRHoare_ofKraus_shared` — both sides draw
  the outcome with the same amplitudes and apply isometries.
* `qRHoare_unitary`, `qRHoare_unitary_left`, `qRHoare_unitary_right` — the
  two-sided and one-sided unitary rules, with postcondition the image of the
  precondition under `U₁ ⊗ U₂`, `U ⊗ I` or `I ⊗ U`.
* `qRHoareApprox_ofKraus_sync`, `qRHoareApprox_ofKraus_shared`,
  `qRHoareApprox_unitary`, `qRHoareApprox_unitary_left`,
  `qRHoareApprox_unitary_right` — the same rules for the graded judgement at
  grade `0`.
* `qRHoare_qotpEncDec` — encryption followed by decryption is related to the
  reference program from quantum equality to quantum equality, by the
  shared-randomness rule, the left unitary rule, consequence and bind;
  `qotpEncDec_branch` — hence it returns every PSD input unchanged.

## References

* Unruh, D. — *Quantum relational Hoare logic*, POPL 2019.
* Barthe, G., Hsu, J., Ying, M., Yu, N., Zhou, L. — *Relational proofs for
  quantum programs*, POPL 2020.
-/

open scoped Matrix ComplexOrder
open Matrix Classical

noncomputable section

namespace CatCrypt.Quantum.RelationalRules

open CatCrypt.Quantum.PartialTrace
open CatCrypt.Quantum.TensorProduct
open CatCrypt.Quantum.RelationalWP

variable {d₁ d₂ : ℕ}

/-! ## Images of subspace predicates under isometries -/

/-- The image `W P Wᴴ` of a projector under an isometry `W` (`Wᴴ W = I`). -/
def _root_.CatCrypt.Quantum.RelationalWP.Proj.conj {n : ℕ} (P : Proj n)
    (W : Matrix (Fin n) (Fin n) ℂ) (hW : Wᴴ * W = 1) : Proj n where
  val := W * P.val * Wᴴ
  herm := by
    show (W * P.val * Wᴴ)ᴴ = W * P.val * Wᴴ
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, P.herm,
      Matrix.mul_assoc]
  idem := by
    show W * P.val * Wᴴ * (W * P.val * Wᴴ) = W * P.val * Wᴴ
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul, ← Matrix.mul_assoc P.val P.val, P.idem]

/-- The image `W P Wᴴ` contains `W` applied to the range of `P`. -/
theorem _root_.CatCrypt.Quantum.RelationalWP.Proj.conj_mul_mul {n : ℕ} (P : Proj n)
    (W : Matrix (Fin n) (Fin n) ℂ) (hW : Wᴴ * W = 1) :
    (P.conj W hW).val * W * P.val = W * P.val := by
  show W * P.val * Wᴴ * W * P.val = W * P.val
  rw [Matrix.mul_assoc (W * P.val), hW, Matrix.mul_one, Matrix.mul_assoc, P.idem]

/-- Support transport: if `σ` is supported in `P` and `Q` contains the image of
`P` under `K`, then `K σ Kᴴ` is supported in `Q`. -/
theorem suppLE_conj {n : ℕ} {σ : Matrix (Fin n) (Fin n) ℂ} {P Q : Proj n}
    (hσ : SuppLE σ P) (hherm : σ.IsHermitian) {K : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.val * K * P.val = K * P.val) : SuppLE (K * σ * Kᴴ) Q := by
  have hsupp : P.val * σ * P.val = σ := hσ
  refine suppLE_of_mul_left (isHermitian_mul_mul_conjTranspose K hherm) ?_
  rw [← hsupp]
  simp only [← Matrix.mul_assoc]
  rw [hQ]

/-! ## Kraus operators acting on couplings -/

section Kraus

variable {α : Type} [Fintype α]

/-- **Synchronised Kraus step on a coupling.** If `σ` couples `ρ₁, ρ₂` over
`P`, the two Kraus families are complete, every product `M_a ⊗ N_b` with
`a ≠ b` annihilates the range of `P`, and `Q` contains the image of `P` under
`M_a ⊗ N_a`, then `(M_a ⊗ N_a) σ (M_a ⊗ N_a)ᴴ` couples the two branches
`M_a ρ₁ M_aᴴ` and `N_a ρ₂ N_aᴴ` over `Q`. -/
theorem _root_.CatCrypt.Quantum.RelationalWP.IsQCoupling.kraus_sync {P Q : Proj (d₁ * d₂)}
    {σ : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ}
    {ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hσ : IsQCoupling P σ ρ₁ ρ₂)
    (M : α → Matrix (Fin d₁) (Fin d₁) ℂ) (N : α → Matrix (Fin d₂) (Fin d₂) ℂ)
    (hM : ∑ a, (M a)ᴴ * M a = 1) (hN : ∑ b, (N b)ᴴ * N b = 1)
    (hagree : ∀ a b, a ≠ b → (M a ⊗ₖ N b) * P.val = 0) (a : α)
    (hQ : Q.val * (M a ⊗ₖ N a) * P.val = (M a ⊗ₖ N a) * P.val) :
    IsQCoupling Q ((M a ⊗ₖ N a) * σ * (M a ⊗ₖ N a)ᴴ)
      (M a * ρ₁ * (M a)ᴴ) (N a * ρ₂ * (N a)ᴴ) := by
  have hsupp : P.val * σ * P.val = σ := hσ.supp
  have hkill : ∀ a b, a ≠ b → (M a ⊗ₖ N b) * σ = 0 := by
    intro a b hab
    rw [← hsupp, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hagree a b hab,
      Matrix.zero_mul, Matrix.zero_mul]
  refine ⟨hσ.psd.mul_mul_conjTranspose_same _, suppLE_conj hσ.supp hσ.psd.isHermitian hQ, ?_, ?_⟩
  · rw [← hσ.marg_fst, ← sum_partialTrace₂_kronecker_conj (M a) (M a) N hN σ,
      Finset.sum_eq_single a]
    · intro b _ hb
      rw [hkill a b (Ne.symm hb), Matrix.zero_mul, map_zero]
    · intro h; exact absurd (Finset.mem_univ a) h
  · rw [← hσ.marg_snd, ← sum_partialTrace₁_kronecker_conj M (N a) (N a) hM σ,
      Finset.sum_eq_single a]
    · intro b _ hb
      rw [hkill b a hb, Matrix.zero_mul, map_zero]
    · intro h; exact absurd (Finset.mem_univ a) h

/-- **Shared-weight unitary step on a coupling.** If both sides apply the
isometries `U_a`, `V_a` with the same amplitude `c_a`, and `Q` contains the
image of `P` under `U_a ⊗ V_a`, then
`((c_a U_a) ⊗ V_a) σ ((c_a U_a) ⊗ V_a)ᴴ` couples the two branches over `Q`. -/
theorem _root_.CatCrypt.Quantum.RelationalWP.IsQCoupling.kraus_shared {P Q : Proj (d₁ * d₂)}
    {σ : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ}
    {ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hσ : IsQCoupling P σ ρ₁ ρ₂) (c : ℂ)
    {U : Matrix (Fin d₁) (Fin d₁) ℂ} {V : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hQ : Q.val * (U ⊗ₖ V) * P.val = (U ⊗ₖ V) * P.val) :
    IsQCoupling Q (((c • U) ⊗ₖ V) * σ * ((c • U) ⊗ₖ V)ᴴ)
      ((c • U) * ρ₁ * (c • U)ᴴ) ((c • V) * ρ₂ * (c • V)ᴴ) := by
  have hK : (c • U) ⊗ₖ V = c • (U ⊗ₖ V) := by
    ext i j
    simp only [kronecker_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hQ' : Q.val * ((c • U) ⊗ₖ V) * P.val = ((c • U) ⊗ₖ V) * P.val := by
    rw [hK, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hQ]
  refine ⟨hσ.psd.mul_mul_conjTranspose_same _, suppLE_conj hσ.supp hσ.psd.isHermitian hQ',
    ?_, ?_⟩
  · rw [partialTrace₂_kronecker_conj_of_isometry _ _ hV, hσ.marg_fst]
  · rw [smul_kronecker_eq_kronecker_smul, partialTrace₁_kronecker_conj_of_isometry hU,
      hσ.marg_snd]

/-! ### The rules -/

/-- **Synchronised measurement rule.** Both sides measure with complete Kraus
families indexed by the same outcomes. The precondition `P` lies in the set
where the coupled outcomes agree (every `M_a ⊗ N_b` with `a ≠ b` annihilates
it), and each postcondition `Q a` contains the image of `P` under
`M_a ⊗ N_a`. -/
theorem qRHoare_ofKraus_sync {P : Proj (d₁ * d₂)} {Q : α → Proj (d₁ * d₂)}
    (M : α → Matrix (Fin d₁) (Fin d₁) ℂ) (N : α → Matrix (Fin d₂) (Fin d₂) ℂ)
    (hM : ∑ a, (M a)ᴴ * M a = 1) (hN : ∑ b, (N b)ᴴ * N b = 1)
    (hagree : ∀ a b, a ≠ b → (M a ⊗ₖ N b) * P.val = 0)
    (hQ : ∀ a, (Q a).val * (M a ⊗ₖ N a) * P.val = (M a ⊗ₖ N a) * P.val) :
    qRHoare P (QComp.ofKraus M hM) (QComp.ofKraus N hN) Q := by
  rintro ρ₁ ρ₂ ⟨σ, hσ⟩ a
  exact ⟨_, hσ.kraus_sync M N hM hN hagree a (hQ a)⟩

/-- **Shared-randomness unitary rule.** Both sides draw the outcome `a` with
the same amplitude `c a` and apply the isometries `U a`, `V a`; each
postcondition `Q a` contains the image of `P` under `U a ⊗ V a`. -/
theorem qRHoare_ofKraus_shared {P : Proj (d₁ * d₂)} {Q : α → Proj (d₁ * d₂)}
    (c : α → ℂ) (U : α → Matrix (Fin d₁) (Fin d₁) ℂ) (V : α → Matrix (Fin d₂) (Fin d₂) ℂ)
    (hU : ∀ a, (U a)ᴴ * U a = 1) (hV : ∀ a, (V a)ᴴ * V a = 1)
    (hM : ∑ a, (c a • U a)ᴴ * (c a • U a) = 1) (hN : ∑ a, (c a • V a)ᴴ * (c a • V a) = 1)
    (hQ : ∀ a, (Q a).val * (U a ⊗ₖ V a) * P.val = (U a ⊗ₖ V a) * P.val) :
    qRHoare P (QComp.ofKraus (fun a => c a • U a) hM)
      (QComp.ofKraus (fun a => c a • V a) hN) Q := by
  rintro ρ₁ ρ₂ ⟨σ, hσ⟩ a
  exact ⟨_, hσ.kraus_shared (c a) (hU a) (hV a) (hQ a)⟩

end Kraus

/-! ## Unitary rules -/

/-- The unitary `U` as an isometry: `Uᴴ U = I`. -/
theorem unitaryGroup_conjTranspose_mul_self {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * U = 1 := by
  have hU := UnitaryGroup.star_mul_self U
  simpa only [star_eq_conjTranspose] using hU

/-- A unitary channel is the one-outcome Kraus instrument of its unitary. -/
theorem unitaryChannel_eq_ofKraus {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    UnitaryChannel.unitaryChannel U =
      QComp.ofKraus (fun _ : Unit => (U : Matrix (Fin d) (Fin d) ℂ))
        (by rw [Fintype.sum_unique]; exact unitaryGroup_conjTranspose_mul_self U) :=
  QComp.ext_fun fun _ _ => rfl

/-- The skip program `qpure ()` is the one-outcome Kraus instrument of `I`. -/
theorem qpure_unit_eq_ofKraus {d : ℕ} :
    (QComp.qpure () : QComp d Unit) =
      QComp.ofKraus (fun _ : Unit => (1 : Matrix (Fin d) (Fin d) ℂ)) (by simp) :=
  QComp.ext_fun fun _ _ => by simp [QComp.qpure]

/-- **Two-sided unitary rule**: applying `U₁` and `U₂` transports the
precondition `P` to its image under `U₁ ⊗ U₂`. -/
theorem qRHoare_unitary (P : Proj (d₁ * d₂)) (U₁ : Matrix.unitaryGroup (Fin d₁) ℂ)
    (U₂ : Matrix.unitaryGroup (Fin d₂) ℂ) :
    qRHoare P (UnitaryChannel.unitaryChannel U₁) (UnitaryChannel.unitaryChannel U₂)
      (fun _ => P.conj ((U₁ : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ (U₂ : Matrix (Fin d₂) (Fin d₂) ℂ))
        (kronecker_conjTranspose_mul_self (unitaryGroup_conjTranspose_mul_self U₁)
          (unitaryGroup_conjTranspose_mul_self U₂))) := by
  rw [unitaryChannel_eq_ofKraus, unitaryChannel_eq_ofKraus]
  exact qRHoare_ofKraus_sync _ _ _ _ (fun a b h => absurd (Subsingleton.elim a b) h)
    (fun _ => Proj.conj_mul_mul _ _ _)

/-- **One-sided unitary rule (left)**: applying `U` on the left and skipping
on the right transports `P` to its image under `U ⊗ I`. -/
theorem qRHoare_unitary_left (P : Proj (d₁ * d₂)) (U : Matrix.unitaryGroup (Fin d₁) ℂ) :
    qRHoare P (UnitaryChannel.unitaryChannel U) (QComp.qpure ())
      (fun _ => P.conj ((U : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ))
        (kronecker_conjTranspose_mul_self (unitaryGroup_conjTranspose_mul_self U)
          (by simp))) := by
  rw [unitaryChannel_eq_ofKraus, qpure_unit_eq_ofKraus]
  exact qRHoare_ofKraus_sync _ _ _ _ (fun a b h => absurd (Subsingleton.elim a b) h)
    (fun _ => Proj.conj_mul_mul _ _ _)

/-- **One-sided unitary rule (right)**: skipping on the left and applying `U`
on the right transports `P` to its image under `I ⊗ U`. -/
theorem qRHoare_unitary_right (P : Proj (d₁ * d₂)) (U : Matrix.unitaryGroup (Fin d₂) ℂ) :
    qRHoare P (QComp.qpure ()) (UnitaryChannel.unitaryChannel U)
      (fun _ => P.conj ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ (U : Matrix (Fin d₂) (Fin d₂) ℂ))
        (kronecker_conjTranspose_mul_self (by simp)
          (unitaryGroup_conjTranspose_mul_self U))) := by
  rw [unitaryChannel_eq_ofKraus, qpure_unit_eq_ofKraus]
  exact qRHoare_ofKraus_sync _ _ _ _ (fun a b h => absurd (Subsingleton.elim a b) h)
    (fun _ => Proj.conj_mul_mul _ _ _)

/-! ## The rules for the graded judgement -/

section Graded

open CatCrypt.Quantum.ApproxRelational

variable {α : Type} [Fintype α]

/-- Synchronised measurement rule for the graded judgement, at grade `0`. -/
theorem qRHoareApprox_ofKraus_sync {P : Proj (d₁ * d₂)} {Q : α → Proj (d₁ * d₂)}
    (M : α → Matrix (Fin d₁) (Fin d₁) ℂ) (N : α → Matrix (Fin d₂) (Fin d₂) ℂ)
    (hM : ∑ a, (M a)ᴴ * M a = 1) (hN : ∑ b, (N b)ᴴ * N b = 1)
    (hagree : ∀ a b, a ≠ b → (M a ⊗ₖ N b) * P.val = 0)
    (hQ : ∀ a, (Q a).val * (M a ⊗ₖ N a) * P.val = (M a ⊗ₖ N a) * P.val) :
    qRHoareApprox 0 P (QComp.ofKraus M hM) (QComp.ofKraus N hN) Q :=
  qRHoareApprox_of_qRHoare (qRHoare_ofKraus_sync M N hM hN hagree hQ)

/-- Shared-randomness unitary rule for the graded judgement, at grade `0`. -/
theorem qRHoareApprox_ofKraus_shared {P : Proj (d₁ * d₂)} {Q : α → Proj (d₁ * d₂)}
    (c : α → ℂ) (U : α → Matrix (Fin d₁) (Fin d₁) ℂ) (V : α → Matrix (Fin d₂) (Fin d₂) ℂ)
    (hU : ∀ a, (U a)ᴴ * U a = 1) (hV : ∀ a, (V a)ᴴ * V a = 1)
    (hM : ∑ a, (c a • U a)ᴴ * (c a • U a) = 1) (hN : ∑ a, (c a • V a)ᴴ * (c a • V a) = 1)
    (hQ : ∀ a, (Q a).val * (U a ⊗ₖ V a) * P.val = (U a ⊗ₖ V a) * P.val) :
    qRHoareApprox 0 P (QComp.ofKraus (fun a => c a • U a) hM)
      (QComp.ofKraus (fun a => c a • V a) hN) Q :=
  qRHoareApprox_of_qRHoare (qRHoare_ofKraus_shared c U V hU hV hM hN hQ)

/-- Two-sided unitary rule for the graded judgement, at grade `0`. -/
theorem qRHoareApprox_unitary (P : Proj (d₁ * d₂)) (U₁ : Matrix.unitaryGroup (Fin d₁) ℂ)
    (U₂ : Matrix.unitaryGroup (Fin d₂) ℂ) :
    qRHoareApprox 0 P (UnitaryChannel.unitaryChannel U₁) (UnitaryChannel.unitaryChannel U₂)
      (fun _ => P.conj ((U₁ : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ (U₂ : Matrix (Fin d₂) (Fin d₂) ℂ))
        (kronecker_conjTranspose_mul_self (unitaryGroup_conjTranspose_mul_self U₁)
          (unitaryGroup_conjTranspose_mul_self U₂))) :=
  qRHoareApprox_of_qRHoare (qRHoare_unitary P U₁ U₂)

/-- One-sided unitary rule (left) for the graded judgement, at grade `0`. -/
theorem qRHoareApprox_unitary_left (P : Proj (d₁ * d₂)) (U : Matrix.unitaryGroup (Fin d₁) ℂ) :
    qRHoareApprox 0 P (UnitaryChannel.unitaryChannel U) (QComp.qpure ())
      (fun _ => P.conj ((U : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ))
        (kronecker_conjTranspose_mul_self (unitaryGroup_conjTranspose_mul_self U)
          (by simp))) :=
  qRHoareApprox_of_qRHoare (qRHoare_unitary_left P U)

/-- One-sided unitary rule (right) for the graded judgement, at grade `0`. -/
theorem qRHoareApprox_unitary_right (P : Proj (d₁ * d₂)) (U : Matrix.unitaryGroup (Fin d₂) ℂ) :
    qRHoareApprox 0 P (QComp.qpure ()) (UnitaryChannel.unitaryChannel U)
      (fun _ => P.conj ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ (U : Matrix (Fin d₂) (Fin d₂) ℂ))
        (kronecker_conjTranspose_mul_self (by simp)
          (unitaryGroup_conjTranspose_mul_self U))) :=
  qRHoareApprox_of_qRHoare (qRHoare_unitary_right P U)

end Graded

/-! ## Example: decryption correctness of the quantum one-time pad

The key `k` is drawn with amplitude `c k` (probability `|c k|²`) and the
plaintext is encrypted by the unitary `E k`; decryption applies `E kᴴ`. The
reference program draws the same key and leaves the register unchanged. The
relational proof uses the shared-randomness rule for the key draw, the
left unitary rule for decryption, consequence and bind. -/

section OneTimePad

variable {d : ℕ} {κ : Type} [Fintype κ]

/-- Completeness of a weighted family of isometries with total weight `1`. -/
theorem kraus_complete_smul (c : κ → ℂ) (hc : ∑ k, star (c k) * c k = 1)
    (U : κ → Matrix (Fin d) (Fin d) ℂ) (hU : ∀ k, (U k)ᴴ * U k = 1) :
    ∑ k, (c k • U k)ᴴ * (c k • U k) = 1 := by
  simp only [conjTranspose_smul, smul_mul_smul_comm, hU, ← Finset.sum_smul, hc, one_smul]

/-- One-time-pad encryption with key amplitudes `c` and key unitaries `E`; the
outcome is the key. -/
def qotpEnc (c : κ → ℂ) (hc : ∑ k, star (c k) * c k = 1)
    (E : κ → Matrix.unitaryGroup (Fin d) ℂ) : QComp d κ :=
  QComp.ofKraus (fun k => c k • (E k : Matrix (Fin d) (Fin d) ℂ))
    (kraus_complete_smul c hc _ fun k => unitaryGroup_conjTranspose_mul_self (E k))

/-- The key draw alone: amplitude `c k`, the register unchanged. -/
def keyDraw (c : κ → ℂ) (hc : ∑ k, star (c k) * c k = 1) : QComp d κ :=
  QComp.ofKraus (fun k => c k • (1 : Matrix (Fin d) (Fin d) ℂ))
    (kraus_complete_smul c hc _ fun _ => by simp)

/-- Encryption followed by decryption with the drawn key. -/
def qotpEncDec (c : κ → ℂ) (hc : ∑ k, star (c k) * c k = 1)
    (E : κ → Matrix.unitaryGroup (Fin d) ℂ) : QComp d Unit :=
  QComp.qbind (qotpEnc c hc E) fun k => UnitaryChannel.unitaryChannel (star (E k))

/-- The reference program: draw the key and skip. -/
def qotpSkip (c : κ → ℂ) (hc : ∑ k, star (c k) * c k = 1) : QComp d Unit :=
  QComp.qbind (keyDraw c hc) fun _ => QComp.qpure ()

/-- Conjugating by `W` and then by a left inverse `W'` of `W` returns the
projector. -/
theorem _root_.CatCrypt.Quantum.RelationalWP.Proj.conj_conj_of_mul_eq_one {n : ℕ}
    (P : Proj n) {W W' : Matrix (Fin n) (Fin n) ℂ} (hW : Wᴴ * W = 1) (hW' : W'ᴴ * W' = 1)
    (hinv : W' * W = 1) : ((P.conj W hW).conj W' hW').val = P.val := by
  show W' * (W * P.val * Wᴴ) * W'ᴴ = P.val
  have h2 : Wᴴ * W'ᴴ = 1 := by rw [← conjTranspose_mul, hinv, conjTranspose_one]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv, Matrix.one_mul, Matrix.mul_assoc,
    h2, Matrix.mul_one]

/-- **Relational decryption correctness of the one-time pad**: encryption
followed by decryption is related to the key draw followed by skip, from
quantum equality to quantum equality. -/
theorem qRHoare_qotpEncDec (c : κ → ℂ) (hc : ∑ k, star (c k) * c k = 1)
    (E : κ → Matrix.unitaryGroup (Fin d) ℂ) :
    qRHoare (symProj d) (qotpEncDec c hc E) (qotpSkip c hc) (fun _ => symProj d) := by
  refine qRHoare_qbind (Q := fun k => (symProj d).conj
    ((E k : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))
      (kronecker_conjTranspose_mul_self (unitaryGroup_conjTranspose_mul_self (E k))
        (by simp))) ?_ ?_
  · exact qRHoare_ofKraus_shared c (fun k => (E k : Matrix (Fin d) (Fin d) ℂ)) (fun _ => 1)
      (fun k => unitaryGroup_conjTranspose_mul_self (E k)) (fun _ => by simp) _ _
      (fun _ => Proj.conj_mul_mul _ _ _)
  · intro k
    refine qRHoare_conseq (qRHoare_unitary_left _ (star (E k))) (Proj.Le.refl _)
      (fun _ => ?_)
    show (symProj d).val * _ = _
    rw [Proj.conj_conj_of_mul_eq_one]
    · exact (symProj d).idem
    · rw [kronecker_mul_kronecker, Matrix.one_mul,
        show ((star (E k) : Matrix.unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *
          (E k : Matrix (Fin d) (Fin d) ℂ) = 1 from UnitaryGroup.star_mul_self (E k),
        kronecker_one_one]

/-- On every PSD input, encryption followed by decryption returns the same
state as the reference program. -/
theorem qotpEncDec_branch_eq (c : κ → ℂ) (hc : ∑ k, star (c k) * c k = 1)
    (E : κ → Matrix.unitaryGroup (Fin d) ℂ) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.PosSemidef) :
    (qotpEncDec c hc E).branch () ρ = (qotpSkip c hc).branch () ρ :=
  MixedCoupling.qRHoare_symProj_diag_branch_eq (qRHoare_qotpEncDec c hc E) hρ ()

/-- The reference program returns its input. -/
theorem qotpSkip_branch (c : κ → ℂ) (hc : ∑ k, star (c k) * c k = 1)
    (ρ : Matrix (Fin d) (Fin d) ℂ) : (qotpSkip c hc).branch () ρ = ρ := by
  rw [qotpSkip, qbind_branch_eq_sum]
  simp only [keyDraw, QComp.ofKraus_branch, QComp.qpure, ite_true, LinearMap.id_apply,
    conjTranspose_smul, conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_smul, ← Finset.sum_smul]
  rw [hc, one_smul]

/-- **Decryption correctness of the one-time pad**: on every PSD input,
encryption followed by decryption returns the input. -/
theorem qotpEncDec_branch (c : κ → ℂ) (hc : ∑ k, star (c k) * c k = 1)
    (E : κ → Matrix.unitaryGroup (Fin d) ℂ) {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.PosSemidef) : (qotpEncDec c hc E).branch () ρ = ρ := by
  rw [qotpEncDec_branch_eq c hc E hρ, qotpSkip_branch]

end OneTimePad

end CatCrypt.Quantum.RelationalRules
