/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Bridges.IrisBridge.QuantumSep

@[expose] public section

set_option autoImplicit false

/-!
# Register-indexed partial quantum states

For `n` qubits labelled by `Fin n` and a register set `S : Finset (Fin n)`, a
partial state on `S` is a matrix indexed by the computational-basis labels of the
qubits in `S`, that is by assignments `S → Bool`. Two partial states on disjoint
register sets combine into a state on the union by the Kronecker product taken
along the canonical splitting of an assignment on `S ∪ T` into its restrictions to
`S` and to `T`. A basis label on `S` corresponds to an index in `Fin (2 ^ |S|)`
through the order isomorphism `Fin |S| ≃o S` (qubit order, most significant bit
first); at `S = univ` this is the equivalence with `Fin (2 ^ n)` in which qubit `q`
reads bit `n - 1 - q`, the convention of `gbit`.

## Main definitions

* `QReg.QSt S` — matrices on the basis labels of the register set `S`.
* `QReg.kronU ρ σ` — the Kronecker product of `ρ : QSt S` and `σ : QSt T` on `S ∪ T`.
* `QReg.unionEquiv h` — basis labels on `S ∪ T` as pairs of labels on `S` and `T`,
  for disjoint `S`, `T`.
* `QReg.idxEquiv S` — basis labels on `S` as indices in `Fin (2 ^ S.card)`.
* `QReg.toFin` — a partial state as a matrix on `Fin (2 ^ S.card)`.
* `QReg.univIdx`, `QReg.univStEquiv` — the equivalences with `Fin (2 ^ n)` at `univ`.
* `QReg.splitDims h` — the dimension equivalence `Fin (2^|S| * 2^|T|) ≃ Fin (2^|S ∪ T|)`.
* `QReg.sepU P Q` — the product separating conjunction on partial states.

## Main results

* `QReg.kronU_eq_submatrix` — `kronU` is the Kronecker map reindexed by `unionEquiv`.
* `QReg.kronU_posSemidef`, `QReg.trace_kronU` — positivity and trace multiplicativity.
* `QReg.univIdx_symm_apply` — at `univ`, qubit `q` of index `v` is bit `n - 1 - q` of `v`.
* `QReg.toFin_kronU` — `toFin (kronU ρ σ)` is `toFin ρ ⊗ₖ toFin σ` reindexed along
  `splitDims`.
* `QReg.sepU_iff_qSep` — `sepU` on `S ∪ T` is `qSep` after reindexing.
-/

namespace CatCrypt.Crypto.IrisBridge.QReg

open CatCrypt.Quantum CatCrypt.Quantum.TensorProduct
open Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-! ## Partial states -/

/-- Computational-basis labels of the qubits in `S`. -/
abbrev Basis (S : Finset (Fin n)) : Type := S → Bool

/-- Partial states (matrices) on the qubits of the register set `S`. -/
abbrev QSt (S : Finset (Fin n)) : Type := Matrix (Basis S) (Basis S) ℂ

/-- Restriction of a basis label on `U` to a subset `S ⊆ U`. -/
def res {S U : Finset (Fin n)} (h : S ⊆ U) (x : Basis U) : Basis S :=
  fun i => x ⟨i.1, h i.2⟩

/-- The Kronecker product over a union of register sets. -/
def kronU {S T : Finset (Fin n)} (ρ : QSt S) (σ : QSt T) : QSt (S ∪ T) :=
  Matrix.of fun x y =>
    ρ (res Finset.subset_union_left x) (res Finset.subset_union_left y) *
      σ (res Finset.subset_union_right x) (res Finset.subset_union_right y)

/-- For disjoint `S` and `T`, a basis label on `S ∪ T` is a pair of labels. -/
def unionEquiv {S T : Finset (Fin n)} (h : Disjoint S T) :
    Basis (S ∪ T) ≃ Basis S × Basis T where
  toFun x := (res Finset.subset_union_left x, res Finset.subset_union_right x)
  invFun p i :=
    if hi : i.1 ∈ S then p.1 ⟨i.1, hi⟩
    else p.2 ⟨i.1, (Finset.mem_union.1 i.2).resolve_left hi⟩
  left_inv x := by
    funext i
    by_cases hi : i.1 ∈ S <;> simp [res, hi]
  right_inv p := by
    obtain ⟨a, b⟩ := p
    refine Prod.ext ?_ ?_
    · funext i
      simp [res, i.2]
    · funext i
      have hi : i.1 ∉ S := Finset.disjoint_right.1 h i.2
      simp [res, hi]

/-- On disjoint register sets, `kronU` is the Kronecker map reindexed along
`unionEquiv`. -/
theorem kronU_eq_submatrix {S T : Finset (Fin n)} (h : Disjoint S T)
    (ρ : QSt S) (σ : QSt T) :
    kronU ρ σ = (Matrix.kroneckerMap (· * ·) ρ σ).submatrix (unionEquiv h) (unionEquiv h) := by
  ext x y
  rfl

/-- The Kronecker product over a disjoint union of positive semidefinite states is
positive semidefinite. -/
theorem kronU_posSemidef {S T : Finset (Fin n)} (h : Disjoint S T)
    {ρ : QSt S} {σ : QSt T} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    (kronU ρ σ).PosSemidef := by
  rw [kronU_eq_submatrix h]
  exact (hρ.kronecker hσ).submatrix _

/-- The trace of a Kronecker product over a disjoint union is the product of the
traces. -/
theorem trace_kronU {S T : Finset (Fin n)} (h : Disjoint S T) (ρ : QSt S) (σ : QSt T) :
    (kronU ρ σ).trace = ρ.trace * σ.trace := by
  rw [kronU_eq_submatrix h, ← Matrix.trace_kronecker]
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp (unionEquiv h) (fun p => Matrix.kroneckerMap (· * ·) ρ σ p p)

/-! ## Indices in `Fin (2 ^ |S|)` -/

/-- Basis labels on `S` as indices in `Fin (2 ^ S.card)`: the qubits of `S` in
increasing order, the first one the most significant bit. -/
def idxEquiv (S : Finset (Fin n)) : Basis S ≃ Fin (2 ^ S.card) :=
  (Equiv.arrowCongr ((S.orderIsoOfFin rfl).toEquiv.symm.trans Fin.revPerm)
    finTwoEquiv.symm).trans finFunctionFinEquiv

/-- A partial state as a matrix on `Fin (2 ^ S.card)`. -/
def toFin (S : Finset (Fin n)) : QSt S ≃ Matrix (Fin (2 ^ S.card)) (Fin (2 ^ S.card)) ℂ :=
  Matrix.reindex (idxEquiv S) (idxEquiv S)

/-- `toFin` preserves and reflects positive semidefiniteness. -/
theorem toFin_posSemidef_iff {S : Finset (Fin n)} (ρ : QSt S) :
    (toFin S ρ).PosSemidef ↔ ρ.PosSemidef :=
  Matrix.posSemidef_submatrix_equiv _

/-- At `univ`, basis labels are indices in `Fin (2 ^ n)`. -/
def univIdx (n : ℕ) : Basis (Finset.univ : Finset (Fin n)) ≃ Fin (2 ^ n) :=
  (idxEquiv Finset.univ).trans (finCongr (by rw [Finset.card_univ, Fintype.card_fin]))

/-- At `univ`, partial states are the matrices on `Fin (2 ^ n)`. -/
def univStEquiv (n : ℕ) :
    QSt (Finset.univ : Finset (Fin n)) ≃ Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.reindex (univIdx n) (univIdx n)

/-- The order isomorphism `Fin |univ| ≃o univ` preserves the underlying value. -/
theorem orderIsoOfFin_univ_symm_val (q : Fin n) :
    (((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl).symm ⟨q, Finset.mem_univ q⟩).val =
      q.val := by
  have hk : (Finset.univ : Finset (Fin n)).card = n := by simp
  have hu := Finset.orderEmbOfFin_unique (s := Finset.univ) rfl
    (f := fun i => Fin.cast hk i) (fun _ => Finset.mem_univ _)
    (fun _ _ hab => hab)
  have hx := congrArg Subtype.val
    (((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl).apply_symm_apply ⟨q, Finset.mem_univ q⟩)
  rw [Finset.coe_orderIsoOfFin_apply, ← hu] at hx
  exact congrArg Fin.val hx

/-- At `univ`, qubit `q` of the index `v` is bit `n - 1 - q` of `v` (qubit `0` is
the most significant bit). -/
theorem univIdx_symm_apply (v : Fin (2 ^ n)) (q : Fin n) :
    (univIdx n).symm v ⟨q, Finset.mem_univ q⟩ = v.val.testBit (n - 1 - q.val) := by
  simp only [univIdx, idxEquiv, Equiv.symm_trans_apply, Equiv.arrowCongr_symm,
    Equiv.arrowCongr_apply, Function.comp_apply, Equiv.symm_symm, Equiv.trans_apply]
  have h2 : ∀ d : Fin 2, finTwoEquiv d = decide (d.val = 1) := by decide
  rw [h2, finFunctionFinEquiv_symm_apply_val, Nat.testBit_eq_decide_div_mod_eq,
    Fin.revPerm_apply, Fin.val_rev]
  erw [orderIsoOfFin_univ_symm_val]
  simp only [Finset.card_univ, Fintype.card_fin]
  have hq : n - (q.val + 1) = n - 1 - q.val := by omega
  rw [hq]
  rfl

/-! ## Kronecker over disjoint union and `⊗ₖ` -/

/-- The dimension equivalence underlying `kronU`. -/
def splitDims {S T : Finset (Fin n)} (h : Disjoint S T) :
    Fin (2 ^ S.card * 2 ^ T.card) ≃ Fin (2 ^ (S ∪ T).card) :=
  (finProdEquiv _ _).symm.trans
    ((((idxEquiv S).symm.prodCongr (idxEquiv T).symm).trans (unionEquiv h).symm).trans
      (idxEquiv (S ∪ T)))

/-- `kronU` is the Kronecker product `⊗ₖ` of the `Fin`-indexed factors, after
reindexing along `splitDims`. -/
theorem toFin_kronU {S T : Finset (Fin n)} (h : Disjoint S T) (ρ : QSt S) (σ : QSt T) :
    qReindex (splitDims h) (toFin (S ∪ T) (kronU ρ σ)) = toFin S ρ ⊗ₖ toFin T σ := by
  ext i j
  rw [kronecker_apply, kronU_eq_submatrix h]
  simp [qReindex, toFin, splitDims, Matrix.reindex_apply, Matrix.submatrix_apply]

/-- The product separating conjunction on partial states: a Kronecker product of
positive semidefinite factors satisfying `P` and `Q`. -/
def sepU {S T : Finset (Fin n)} (P : QSt S → Prop) (Q : QSt T → Prop) : QSt (S ∪ T) → Prop :=
  fun τ => ∃ ρ σ, ρ.PosSemidef ∧ σ.PosSemidef ∧ τ = kronU ρ σ ∧ P ρ ∧ Q σ

/-- `sepU` on disjoint register sets is the existing `qSep`, after reindexing the
assertions along `toFin` and the state along `splitDims`. -/
theorem sepU_iff_qSep {S T : Finset (Fin n)} (h : Disjoint S T)
    (P : QSt S → Prop) (Q : QSt T → Prop) (τ : QSt (S ∪ T)) :
    sepU P Q τ ↔
      qSep (fun A => P ((toFin S).symm A)) (fun B => Q ((toFin T).symm B))
        (qReindex (splitDims h) (toFin (S ∪ T) τ)) := by
  constructor
  · rintro ⟨ρ, σ, hρ, hσ, rfl, hP, hQ⟩
    exact ⟨toFin S ρ, toFin T σ, (toFin_posSemidef_iff ρ).2 hρ,
      (toFin_posSemidef_iff σ).2 hσ, toFin_kronU h ρ σ, by simpa using hP, by simpa using hQ⟩
  · rintro ⟨A, B, hA, hB, hAB, hP, hQ⟩
    refine ⟨(toFin S).symm A, (toFin T).symm B, ?_, ?_, ?_, hP, hQ⟩
    · rw [← toFin_posSemidef_iff, Equiv.apply_symm_apply]
      exact hA
    · rw [← toFin_posSemidef_iff, Equiv.apply_symm_apply]
      exact hB
    · apply (toFin (S ∪ T)).injective
      have hk := toFin_kronU h ((toFin S).symm A) ((toFin T).symm B)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← hAB] at hk
      have hk' := congrArg (qReindex (splitDims h).symm) hk
      rw [qReindex_symm, qReindex_symm] at hk'
      exact hk'.symm

end CatCrypt.Crypto.IrisBridge.QReg
