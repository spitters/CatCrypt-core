/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Quantum.Teleport
public import CatCryptCore.Quantum.BB84Prep

/-!
# Channel correctness of teleportation as a quantum choreography

The centralised semantics of the teleportation choreography (`Teleport.teleport`) is the
identity channel from Alice's input qubit `psi` to Bob's qubit `eb`: for every state `ρ` of the
register, the reduced state of `eb` after the run, with the classical outcomes discarded, is the
reduced state of `psi` before it (`Teleport.teleport_correct`). The Bell measurement with
outcome `j` leaves `(P_j ⊗ 1) |Φ⁺⟩` on `psi`, `ea` and `P_jᴴ |ψ⟩` on `eb`, so Bob's correction
`corr` applies `P_j`.

The proof computes the run in Kraus form. A subinstrument placed on a set of qubits by framing
(`placeOn`) has the placed Kraus operators `placeK s K`: `K` on the qubits of `s`, the identity
on the others (`placeOn_branch_conj`). The total map of the run is the sum over the Bell outcome
`j` and the Kraus index `c` of the preparation of `|Φ⁺⟩` of the conjugation by the product of
the three placed operators, which is computed entrywise (`Teleport.krausPath_apply`).

The Kraus-form lemmas for placed operations are stated for every quantum choreography; the BB84
and quantum one-time pad choreographies (`BB84Choreo`, `QOTPChoreo`) use them.

## Main definitions

* `placeK`: a Kraus operator on the qubits `s`, placed on the register.
* `Teleport.st`, `Teleport.margPsi`, `Teleport.margEb`: the basis states of the three qubits and
  the reduced states of `psi` and of `eb`.

## Main results

* `reindexMap_conj`, `placeOn_branch_conj`, `placeK_mul`, `total_bind_of_forall_notMem`: Kraus
  form of placed operations and totals of composites.
* `Teleport.teleport_total`: the total map of the run in Kraus form.
* `Teleport.teleport_correct`: **channel correctness of teleportation**, the reduced state of
  `eb` after the run is the reduced state of `psi` before it.
* `Teleport.centralSys_teleport_correct`: the same for the first activation of the centralised
  system.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Quantum

open _root_.Quantum CatCrypt.Quantum.ReactiveUC Matrix
open scoped Kronecker

section Kraus

variable {A B : Type} [Fintype A] [Fintype B]

/-- Relabelling a Kraus map relabels its operator. -/
theorem reindexMap_conj (e : A ≃ B) (K : Matrix A A ℂ) :
    reindexMap e (MatrixMap.conj K) = MatrixMap.conj (K.submatrix e.symm e.symm) := by
  refine LinearMap.ext fun ρ => ?_
  have hρ : ρ = (ρ.submatrix e e).submatrix e.symm e.symm := by simp
  rw [reindexMap_apply, MatrixMap.conj_apply, MatrixMap.conj_apply, conjTranspose_submatrix]
  conv_rhs => rw [hρ]
  rw [submatrix_mul_equiv, submatrix_mul_equiv]

omit [Fintype A] [Fintype B] in
/-- Relabelling a finite sum of maps is the sum of the relabelled maps. -/
theorem reindexMap_sum {ι : Type} (s : Finset ι) (e : A ≃ B) (Φ : ι → MatrixMap A A) :
    reindexMap e (∑ i ∈ s, Φ i) = ∑ i ∈ s, reindexMap e (Φ i) := by
  refine LinearMap.ext fun ρ => ?_
  ext x y
  simp [reindexMap_apply, LinearMap.sum_apply, Matrix.sum_apply]

omit [Fintype A] [Fintype B] in
/-- Relabelling the zero map gives the zero map. -/
theorem reindexMap_zero (e : A ≃ B) : reindexMap e (0 : MatrixMap A A) = 0 := by
  refine LinearMap.ext fun ρ => ?_
  ext x y
  simp [reindexMap_apply]

/-- The total map of a composite whose first stage has finitely many nonzero branches. -/
theorem total_bind_of_forall_notMem {C α β : Type} [Fintype C] (p : SubInstrument A B α)
    (k : α → SubInstrument B C β) (s : Finset α) (hs : ∀ a ∉ s, p.branch a = 0) :
    DSubInstrument.total (p.bind k) = ∑ a ∈ s, (k a).total ∘ₗ p.branch a := by
  rw [SubInstrument.bind, DSubInstrument.total_bind]
  exact MatrixMap.familySum_eq_sum_of_forall_notMem fun a ha => by simp [hs a ha]

/-- The branches of a subinstrument with finitely many outcomes, relabelled along `f`. -/
theorem branch_map_fintype {α β : Type} [Fintype α] [DecidableEq β] (f : α → β)
    (p : SubInstrument A B α) (b : β) :
    (p.map f).branch b = ∑ a, if f a = b then p.branch a else 0 := by
  rw [SubInstrument.map_eq_bind_pure, SubInstrument.bind, DSubInstrument.branch_bind_apply_univ]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · subst h
    simp
  · simp [SubInstrument.branch_pure_of_ne (Ne.symm h)]

/-- The branch of a measurement with Kraus operators followed by forgetting the outcome. -/
theorem ofKraus_bind_pure_branch {ι : Type} [Fintype ι] [DecidableEq A]
    (K : ι → Matrix B A ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) :
    ((SubInstrument.ofKraus K hK).bind fun _ => SubInstrument.pure ()).branch () =
      ∑ i, MatrixMap.conj (K i) := by
  rw [SubInstrument.bind, DSubInstrument.branch_bind_apply_univ]
  simp [DSubInstrument.branch_ofKraus_apply]

end Kraus

section Place

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The Kraus operator `K` on the qubits `s`, placed on the register: `K` on `s` and the
identity on the other qubits. -/
noncomputable def placeK (s : Finset Q) (K : Matrix (FReg s) (FReg s) ℂ) :
    Matrix (QReg Q) (QReg Q) ℂ :=
  (K ⊗ₖ (1 : Matrix ({q // q ∉ s} → Fin 2) ({q // q ∉ s} → Fin 2) ℂ)).submatrix
    (Equiv.piEquivPiSubtypeProd (· ∈ s) fun _ => Fin 2)
    (Equiv.piEquivPiSubtypeProd (· ∈ s) fun _ => Fin 2)

/-- The entries of a placed Kraus operator. -/
theorem placeK_apply (s : Finset Q) (K : Matrix (FReg s) (FReg s) ℂ) (x y : QReg Q) :
    placeK s K x y =
      K (fun q => x q) (fun q => y q) * if ∀ q ∉ s, x q = y q then 1 else 0 := by
  simp only [placeK, submatrix_apply, Equiv.piEquivPiSubtypeProd_apply, kronecker_apply,
    Matrix.one_apply, funext_iff, Subtype.forall]

/-- Placing Kraus operators on the same qubits commutes with their product. -/
theorem placeK_mul (s : Finset Q) (K L : Matrix (FReg s) (FReg s) ℂ) :
    placeK s K * placeK s L = placeK s (K * L) := by
  rw [placeK, placeK, placeK, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

/-- The placed zero operator is zero. -/
theorem placeK_zero (s : Finset Q) : placeK s (0 : Matrix (FReg s) (FReg s) ℂ) = 0 := by
  simp [placeK]

/-- A placed operation whose branch is a sum of Kraus maps has the sum of the placed Kraus maps
as branch. -/
theorem placeOn_branch_conj {ι : Type} (s : Finset Q) (q : SubInstrument (FReg s) (FReg s) ℕ)
    (a : ℕ) (t : Finset ι) (K : ι → Matrix (FReg s) (FReg s) ℂ)
    (h : q.branch a = ∑ i ∈ t, MatrixMap.conj (K i)) :
    (placeOn s q).branch a = ∑ i ∈ t, MatrixMap.conj (placeK s (K i)) := by
  simp only [placeOn, relabel_branch, DSubInstrument.branch_frame_apply, h,
    MatrixMap.amplify_sum, MatrixMap.amplify_conj, reindexMap_sum, reindexMap_conj,
    Equiv.symm_symm]
  rfl

/-- A placed operation with a zero branch has a zero branch. -/
theorem placeOn_branch_zero (s : Finset Q) (q : SubInstrument (FReg s) (FReg s) ℕ)
    (a : ℕ) (h : q.branch a = 0) : (placeOn s q).branch a = 0 := by
  simp only [placeOn, relabel_branch, DSubInstrument.branch_frame_apply, h,
    MatrixMap.amplify_zero, reindexMap_zero]

/-- A placed outcome without an operation is the outcome. -/
theorem placeOn_pure (s : Finset Q) (n : ℕ) :
    placeOn s (SubInstrument.pure n) = (SubInstrument.pure n : SubInstrument (QReg Q) _ ℕ) := by
  rw [placeOn, SubInstrument.frame_pure, relabel_pure]

end Place

namespace Teleport

open CatCrypt.Quantum.QOTPReactive CatCrypt.Quantum.QOTPInsecure CatCrypt.Quantum.PauliTwirl

/-- The basis state of the three qubits with the bits `p` on `psi`, `a` on `ea`, `b` on `eb`. -/
def st (p a b : Fin 2) : QReg Qubit
  | .psi => p
  | .ea => a
  | .eb => b

/-- Unfolding lemma of `st`: the bit of `psi`. -/
@[simp] theorem st_psi (p a b : Fin 2) : st p a b .psi = p := rfl

/-- Unfolding lemma of `st`: the bit of `ea`. -/
@[simp] theorem st_ea (p a b : Fin 2) : st p a b .ea = a := rfl

/-- Unfolding lemma of `st`: the bit of `eb`. -/
@[simp] theorem st_eb (p a b : Fin 2) : st p a b .eb = b := rfl

/-- The basis states of the three qubits. -/
def stEquiv : Fin 2 × Fin 2 × Fin 2 ≃ QReg Qubit where
  toFun x := st x.1 x.2.1 x.2.2
  invFun x := (x .psi, x .ea, x .eb)
  left_inv _ := rfl
  right_inv x := by funext q; cases q <;> rfl

/-- A sum over the basis states of the three qubits. -/
theorem sum_qreg {M : Type} [AddCommMonoid M] (f : QReg Qubit → M) :
    ∑ x, f x = ∑ p, ∑ a, ∑ b, f (st p a b) := by
  rw [← stEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

/-- The reduced state of the input qubit `psi`. -/
noncomputable def margPsi (ρ : Matrix (QReg Qubit) (QReg Qubit) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun u u' => ∑ a, ∑ b, ρ (st u a b) (st u' a b)

/-- The reduced state of Bob's qubit `eb`. -/
noncomputable def margEb (ρ : Matrix (QReg Qubit) (QReg Qubit) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun u u' => ∑ p, ∑ a, ρ (st p a u) (st p a u')

/-- The placed Kraus operators of the preparation of `|Φ⁺⟩` on `ea`, `eb`. -/
noncomputable def eprK (c : Reg 1 × Reg 1) : Matrix (QReg Qubit) (QReg Qubit) ℂ :=
  placeK {.ea, .eb} ((eprKraus c).submatrix (pairEquiv Qubit.ea Qubit.eb (by decide))
    (pairEquiv Qubit.ea Qubit.eb (by decide)))

/-- The placed projector of the Bell measurement of `psi`, `ea` with outcome `j`. -/
noncomputable def bellK (j : Key 1) : Matrix (QReg Qubit) (QReg Qubit) ℂ :=
  placeK {.psi, .ea} ((bellProj j).submatrix (pairEquiv Qubit.psi Qubit.ea (by decide))
    (pairEquiv Qubit.psi Qubit.ea (by decide)))

/-- The placed Pauli correction `P_j` on `eb`. -/
noncomputable def corrK (j : Key 1) : Matrix (QReg Qubit) (QReg Qubit) ℂ :=
  placeK {.eb} ((pauliFin j).submatrix (oneEquiv Qubit.eb) (oneEquiv Qubit.eb))

/-- A statement about every qubit of teleportation. -/
theorem forall_qubit (p : Qubit → Prop) : (∀ q, p q) ↔ p .psi ∧ p .ea ∧ p .eb :=
  ⟨fun h => ⟨h _, h _, h _⟩, fun h q => by cases q <;> simp [h]⟩

/-- The entries of the placed preparation operator. -/
theorem eprK_apply (c : Reg 1 × Reg 1) (x y : QReg Qubit) :
    eprK c x y = if @Eq (Fin 2 × Fin 2) (y .ea, y .eb) c ∧ x .ea = x .eb ∧ x .psi = y .psi then
      (eprAmp 1 : ℂ) else 0 := by
  simp only [eprK, placeK_apply, submatrix_apply, eprKraus, of_apply, forall_qubit]
  by_cases h1 : @Eq (Fin 2 × Fin 2) (y .ea, y .eb) c <;>
    by_cases h2 : x .ea = x .eb <;> by_cases h3 : x .psi = y .psi <;>
    simp [h1, h2, h3, pairEquiv]

/-- The entries of the placed Bell projector. -/
theorem bellK_apply (j : Key 1) (x y : QReg Qubit) :
    bellK j x y = if x .eb = y .eb then
      2⁻¹ * (pauliFin j (x .psi) (x .ea) * star (pauliFin j (y .psi) (y .ea))) else 0 := by
  simp only [bellK, placeK_apply, submatrix_apply, bellProj, of_apply, forall_qubit]
  simp [pairEquiv]

/-- The Bell projector after the preparation of `|Φ⁺⟩`, entrywise. -/
theorem bellK_mul_eprK (j : Key 1) (c : Reg 1 × Reg 1) (x y : QReg Qubit) :
    (bellK j * eprK c) x y = if @Eq (Fin 2 × Fin 2) (y .ea, y .eb) c then
      2⁻¹ * (eprAmp 1 : ℂ) * (pauliFin j (x .psi) (x .ea) * star (pauliFin j (y .psi) (x .eb)))
      else 0 := by
  rw [Matrix.mul_apply, sum_qreg]
  simp only [bellK_apply, eprK_apply, st]
  simp only [ite_and, Fin.sum_univ_two, mul_ite, mul_zero]
  generalize y .psi = p, x .eb = b
  fin_cases p <;> fin_cases b <;> simp <;> ring_nf

/-- The rows of a one-qubit Pauli operator are orthonormal. -/
theorem pauliFin_rows (j : Key 1) (a b : Fin 2) :
    ∑ t : Fin 2, pauliFin j a t * star (pauliFin j b t) = if a = b then 1 else 0 := by
  have h := congrFun (congrFun (pauliFin_mul_conjTranspose j) a) b
  simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using h

/-- The entries of a one-qubit Pauli operator have squared norms summing to `2`. -/
theorem pauliFin_frob (j : Key 1) :
    ∑ p : Fin 2, ∑ a : Fin 2, pauliFin j p a * star (pauliFin j p a) = 2 := by
  simp only [pauliFin_rows, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- The entries of the placed correction. -/
theorem corrK_apply (j : Key 1) (x y : QReg Qubit) :
    corrK j x y = if x .psi = y .psi ∧ x .ea = y .ea then
      pauliFin j (x .eb) (y .eb) else 0 := by
  simp only [corrK, placeK_apply, submatrix_apply, forall_qubit]
  simp [oneEquiv]

/-- **The Kraus operator of a run of teleportation**, entrywise: after the correction, Bob's
qubit `eb` carries the input bit of `psi`, and `psi`, `ea` carry the Bell state of the
outcome. -/
theorem krausPath_apply (j : Key 1) (c : Reg 1 × Reg 1) (x y : QReg Qubit) :
    (corrK j * bellK j * eprK c) x y =
      if @Eq (Fin 2 × Fin 2) (y .ea, y .eb) c ∧ x .eb = y .psi then
        2⁻¹ * (eprAmp 1 : ℂ) * pauliFin j (x .psi) (x .ea) else 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, sum_qreg]
  simp only [corrK_apply, bellK_mul_eprK]
  simp only [st_psi, st_ea, st_eb]
  have hr := pauliFin_rows j (x .eb) (y .psi)
  rw [Fin.sum_univ_two] at hr
  by_cases hc : @Eq (Fin 2 × Fin 2) (y .ea, y .eb) c
  · have hR : (if x .eb = y .psi then 2⁻¹ * (eprAmp 1 : ℂ) * pauliFin j (x .psi) (x .ea)
        else 0) = 2⁻¹ * (eprAmp 1 : ℂ) * pauliFin j (x .psi) (x .ea) *
          (if x .eb = y .psi then 1 else 0) := by
      split_ifs <;> ring
    simp only [hc, true_and, hR, ← hr]
    generalize x .psi = p0, x .ea = a0
    fin_cases p0 <;> fin_cases a0 <;> simp <;> ring_nf
  · simp [hc]

/-- A row of the Kraus operator of a run against a vector. -/
theorem krausPath_row (j : Key 1) (c : Reg 1 × Reg 1) (x : QReg Qubit) (f : QReg Qubit → ℂ) :
    ∑ y, (corrK j * bellK j * eprK c) x y * f y =
      2⁻¹ * (eprAmp 1 : ℂ) * pauliFin j (x .psi) (x .ea) * f (st (x .eb) c.1 c.2) := by
  rw [Fintype.sum_eq_single (st (x .eb) c.1 c.2)]
  · simp [krausPath_apply]
  · intro y hy
    rw [krausPath_apply]
    split_ifs with h
    swap
    · rw [zero_mul]
    obtain ⟨h1, h2⟩ := h
    refine absurd ?_ hy
    funext q
    cases q
    · exact h2.symm
    · exact congrArg Prod.fst h1
    · exact congrArg Prod.snd h1

/-- A row of the adjoint Kraus operator of a run against a vector. -/
theorem krausPath_row_star (j : Key 1) (c : Reg 1 × Reg 1) (x : QReg Qubit)
    (f : QReg Qubit → ℂ) :
    ∑ y, f y * star ((corrK j * bellK j * eprK c) x y) =
      f (st (x .eb) c.1 c.2) * star (2⁻¹ * (eprAmp 1 : ℂ) * pauliFin j (x .psi) (x .ea)) := by
  have h := congrArg star (krausPath_row j c x fun y => star (f y))
  simpa [star_sum, mul_comm] using h

/-- The branches of the placed preparation of `|Φ⁺⟩`. -/
theorem epr_branch (n : ℕ) :
    (placeOn {.ea, .eb} epr).branch n =
      if n = 0 then ∑ c, MatrixMap.conj (eprK c) else 0 := by
  have hq : epr.branch n = if n = 0 then ∑ c, MatrixMap.conj ((eprKraus (n := 1) c).submatrix
      (pairEquiv Qubit.ea Qubit.eb (by decide)) (pairEquiv Qubit.ea Qubit.eb (by decide)))
      else 0 := by
    rw [epr, relabel_branch, branch_map_fintype, Fintype.sum_unique]
    split_ifs with h1 h2 h2
    · rw [eprOp, ofKraus_bind_pure_branch, reindexMap_sum]
      simp only [reindexMap_conj, Equiv.symm_symm]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact reindexMap_zero _
  split_ifs with hn
  · exact placeOn_branch_conj _ _ _ _ _ (by rw [hq]; simp [hn])
  · exact placeOn_branch_zero _ _ _ (by rw [hq]; simp [hn])

/-- The branches of the placed Bell measurement. -/
theorem bell_branch (n : ℕ) :
    (placeOn {.psi, .ea} bell).branch n =
      ∑ j ∈ Finset.univ.filter (fun j => code j = n), MatrixMap.conj (bellK j) := by
  refine placeOn_branch_conj _ _ _ _ _ ?_
  rw [bell, relabel_branch, branch_map_fintype, ← Finset.sum_filter, reindexMap_sum]
  simp only [bellOp, DSubInstrument.branch_ofKraus_apply, reindexMap_conj, Equiv.symm_symm]

/-- The branches of the placed correction. -/
theorem corr_branch (k n : ℕ) :
    (placeOn {.eb} (corr k)).branch n =
      if n = 0 then MatrixMap.conj (corrK (decode k)) else 0 := by
  have hq : (corr k).branch n = if n = 0 then MatrixMap.conj ((pauliFin (decode k)).submatrix
      (oneEquiv Qubit.eb) (oneEquiv Qubit.eb)) else 0 := by
    rw [corr, relabel_branch, branch_map_fintype, Fintype.sum_unique]
    split_ifs with h1 h2 h2
    · simp only [unitaryOp, DSubInstrument.branch_ofKraus_apply, reindexMap_conj,
        Equiv.symm_symm]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · exact reindexMap_zero _
  split_ifs with hn
  · rw [← Finset.sum_singleton (fun _ : Unit => MatrixMap.conj (corrK (decode k))) ()]
    exact placeOn_branch_conj _ _ _ _ (fun _ : Unit => _) (by rw [hq]; simp [hn])
  · exact placeOn_branch_zero _ _ _ (by rw [hq]; simp [hn])

/-- Decoding inverts the code of a one-qubit Pauli index. -/
theorem decode_code (j : Key 1) : decode (code j) = j := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp only [decode, code]
  rcases j 0 with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> rfl

/-- **The run of teleportation in Kraus form.** The total map of the centralised run is the sum,
over the Bell outcome `j` and the Kraus index `c` of the preparation of `|Φ⁺⟩`, of the
conjugation by the correction, the Bell projector and the preparation operator. -/
theorem teleport_total (σs : Party → Var → ℕ) (ctl : Party) :
    DSubInstrument.total (run teleport σs ctl) =
      ∑ j, ∑ c, MatrixMap.conj (corrK j * bellK j * eprK c) := by
  have hcorr : ∀ (k : ℕ) {X : Type} (g : ℕ → X),
      DSubInstrument.total ((placeOn {.eb} (corr k)).bind fun n => SubInstrument.pure (g n)) =
        MatrixMap.conj (corrK (decode k)) := by
    intro k X g
    rw [total_bind_of_forall_notMem _ _ {0} fun n hn => by
      simp [corr_branch, Finset.notMem_singleton.mp hn]]
    simp [corr_branch]
  have hbell : ∀ {X : Type} (g : ℕ → ℕ → X),
      DSubInstrument.total ((placeOn {.psi, .ea} bell).bind fun n =>
          (placeOn {.eb} (corr n)).bind fun n' => SubInstrument.pure (g n n')) =
        ∑ j, MatrixMap.conj (corrK j) ∘ₗ MatrixMap.conj (bellK j) := by
    intro X g
    rw [total_bind_of_forall_notMem _ _ (Finset.univ.image code) fun n hn => by
      rw [bell_branch]
      refine Finset.sum_eq_zero fun j hj => absurd ?_ hn
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩]
    simp only [hcorr, bell_branch]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image code)
      (g := code) fun j _ => Finset.mem_image_of_mem code (Finset.mem_univ j)]
    refine Finset.sum_congr rfl fun n _ => LinearMap.ext fun ρ => ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← (Finset.mem_filter.mp hj).2, decode_code]
  simp only [teleport, run]
  rw [total_bind_of_forall_notMem _ _ {0} fun n hn => by
    simp [epr_branch, Finset.notMem_singleton.mp hn]]
  simp only [Finset.sum_singleton, Function.update_self]
  rw [hbell, epr_branch]
  refine LinearMap.ext fun ρ => ?_
  simp only [↓reduceIte, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
    MatrixMap.conj_mul]
  exact Finset.sum_comm

/-- The entries of a Kraus path of the run applied to a state. -/
theorem conj_krausPath_apply (j : Key 1) (c : Reg 1 × Reg 1)
    (ρ : Matrix (QReg Qubit) (QReg Qubit) ℂ) (x x' : QReg Qubit) :
    MatrixMap.conj (corrK j * bellK j * eprK c) ρ x x' =
      2⁻¹ * (eprAmp 1 : ℂ) * pauliFin j (x .psi) (x .ea) *
        ρ (st (x .eb) c.1 c.2) (st (x' .eb) c.1 c.2) *
        star (2⁻¹ * (eprAmp 1 : ℂ) * pauliFin j (x' .psi) (x' .ea)) := by
  have r1 := krausPath_row j c x
  have r2 := krausPath_row_star j c x' fun y' =>
    2⁻¹ * (eprAmp 1 : ℂ) * pauliFin j (x .psi) (x .ea) * ρ (st (x .eb) c.1 c.2) y'
  rw [MatrixMap.conj_apply]
  generalize corrK j * bellK j * eprK c = M at r1 r2 ⊢
  simp only [Matrix.mul_apply, conjTranspose_apply, r1]
  exact r2

/-- **Channel correctness of teleportation.** For every state `ρ` of the three qubits, the
reduced state of Bob's qubit `eb` after the centralised run of the teleportation choreography,
with the classical outcomes discarded, is the reduced state of Alice's input qubit `psi`
before it. -/
theorem teleport_correct (σs : Party → Var → ℕ) (ctl : Party)
    (ρ : Matrix (QReg Qubit) (QReg Qubit) ℂ) :
    margEb (DSubInstrument.total (run teleport σs ctl) ρ) = margPsi ρ := by
  rw [teleport_total]
  ext u u'
  simp only [margEb, margPsi, of_apply, LinearMap.sum_apply, Matrix.sum_apply,
    conj_krausPath_apply, st_psi, st_ea, st_eb]
  set k : ℂ := 2⁻¹ * (eprAmp 1 : ℂ) with hk
  have hterm : ∀ (j : Key 1) (p a : Fin 2) (c : Reg 1 × Reg 1),
      k * pauliFin j p a * ρ (st u c.1 c.2) (st u' c.1 c.2) * star (k * pauliFin j p a) =
        (k * star k) * (pauliFin j p a * star (pauliFin j p a)) *
          ρ (st u c.1 c.2) (st u' c.1 c.2) := by
    intro j p a c
    rw [star_mul']
    ring
  simp only [hterm, ← Finset.mul_sum]
  have hA : ∀ p a : Fin 2, ∑ j : Key 1, k * star k * (pauliFin j p a * star (pauliFin j p a)) *
      ∑ c : Reg 1 × Reg 1, ρ (st u c.1 c.2) (st u' c.1 c.2) =
        (∑ j : Key 1, k * star k * (pauliFin j p a * star (pauliFin j p a))) *
          ∑ c : Reg 1 × Reg 1, ρ (st u c.1 c.2) (st u' c.1 c.2) := fun p a => by
    rw [Finset.sum_mul]
  simp only [hA, ← Finset.sum_mul]
  have hone : ∑ p : Fin 2, ∑ a : Fin 2, ∑ j : Key 1,
      k * star k * (pauliFin j p a * star (pauliFin j p a)) = 1 := by
    have hkk : k * star k = 8⁻¹ := by
      rw [hk, star_mul', Complex.star_def, Complex.conj_ofReal]
      have h := eprAmp_mul_self (n := 1)
      grind only [= map_mul, Complex.conj_ofReal]
    rw [← Fintype.sum_prod_type', Finset.sum_comm]
    simp only [← Finset.mul_sum, Fintype.sum_prod_type, pauliFin_frob, hkk]
    simp
    norm_num
  rw [hone, one_mul, Fintype.sum_prod_type]
  rfl

/-- **Channel correctness of teleportation for the centralised system.** The first activation
of the centralised teleportation choreography, with its output discarded, maps the reduced state
of `psi` to the reduced state of `eb`. -/
theorem centralSys_teleport_correct (σs₀ : Party → Var → ℕ) (p₀ : Party)
    (ρ : Matrix (QReg Qubit) (QReg Qubit) ℂ) :
    margEb (DSubInstrument.total ((centralSys teleport σs₀ p₀).step false ()) ρ) =
      margPsi ρ := by
  have h : (centralSys teleport σs₀ p₀).step false () =
      (run teleport σs₀ p₀).map fun r => (true, r.1 r.2) := by
    rw [SubInstrument.map_eq_bind_pure]
    rfl
  rw [h, SubInstrument.map, DSubInstrument.total_map]
  exact teleport_correct σs₀ p₀ ρ

end Teleport

end CatCrypt.Crypto.Choreography.Quantum
