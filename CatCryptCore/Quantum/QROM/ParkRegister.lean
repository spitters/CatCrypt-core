/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QRHLReactive
public import CatCryptCore.Quantum.QRealizesInvariant
public import CatCryptCore.Quantum.QRealizesMem
public import CatCryptCore.Quantum.QOTPInsecure
public import CatCryptCore.Quantum.QRHLReactiveQOTPInsecure
public import CatCryptCore.Quantum.QROM.CompressedSys
public import CatCryptCore.Quantum.QROM.PermUnitaryCore

/-!
# A parked register

A simulator that answers some operations itself, in place of a query to the oracle, keeps a
second copy of the oracle register, the parked register, prepared at the first basis state. A
query on the parked register exchanges it with the interface register, lets the oracle act, and
exchanges back; the parked register is then measured and reset. After such a query the parked
register holds the first basis state again and the interface register is unchanged.

## Main definitions

* `regSwap` — the exchange of the two factors of `X × X`
* `basisSet` — the measurement of a register in its basis followed by a relabelling of the
  outcome
* `onRight` — an operation placed on the right factor of `X × X`
* `qIdx` — the basis index of the oracle register at a query point, a value and a work index

## Main results

* `regSwap_branch`, `basisSet_branch_apply`, `onRight_branch_apply` — the branches of the
  register operations
* `mapsSupp_of_branch_univ` — supports mapped to everything at the outcomes with nonzero branch
* `park_dummy_query` — a query on the parked register with a trace-preserving operation leaves
  the interface register unchanged
* `park_point_query` — a query at a prepared point of the parked register measures the image
  point with certainty and leaves the interface register unchanged
* `trace_relabel_unitary` — a unitary with the one-point register appended keeps the trace
* `oracle_relabel_single` — the oracle maps the basis state of a query to the basis state of
  its answer
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Quantum.QROM

open CatCrypt.Core CatCrypt.Quantum CatCrypt.Quantum.ReactiveUC
open _root_.Quantum (SubInstrument)
open CatCrypt.Quantum.TensorProduct (finProdEquiv)
open scoped NNReal ENNReal ComplexOrder Matrix

/-! ## Register operations -/

section Reg

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The Kraus operator of the exchange of the two factors of `X × X`. -/
def swapKraus : Matrix (X × X) (X × X) ℂ :=
  Matrix.of fun u v => if u = v.swap then 1 else 0

/-- The exchange of the two factors is an isometry. -/
theorem swapKraus_isometry :
    ∑ _u : Unit, (swapKraus (X := X))ᴴ * swapKraus = 1 := by
  ext u v
  simp [swapKraus, Matrix.mul_apply, Matrix.one_apply]
  grind

/-- The exchange of the two factors of `X × X`. -/
def regSwap : SubInstrument (X × X) (X × X) Unit :=
  SubInstrument.ofKraus (fun _ => swapKraus) swapKraus_isometry

/-- The Kraus operators `|f b⟩⟨b|` of the measurement in the basis followed by `f`. -/
theorem basisSet_complete (f : X → X) :
    ∑ b : X, (Matrix.single (f b) b (1 : ℂ))ᴴ * Matrix.single (f b) b 1 = 1 := by
  simpa [Matrix.conjTranspose_single, Matrix.single_mul_single_same] using single_complete (X := X)

/-- The measurement of `X` in its basis with outcome `b`, after which the register holds the
basis state `f b`. -/
def basisSet (f : X → X) : SubInstrument X X X :=
  SubInstrument.ofKraus (fun b => Matrix.single (f b) b (1 : ℂ)) (basisSet_complete f)

/-- An operation on `X` placed on the right factor of `X × X`. -/
def onRight {α : Type} (u : SubInstrument X X α) : SubInstrument (X × X) (X × X) α :=
  relabel (Equiv.prodComm X X) (u.frame X)

end Reg

/-! ## Branches of the register operations -/

/-- A subinstrument maps every support to the supports that are everything at each outcome
with a nonzero branch. -/
theorem mapsSupp_of_branch_univ {A B α : Type} [Fintype A] [Fintype B]
    {s : SubInstrument A B α} {S : Set A} {S' : α → Set B}
    (h : ∀ b, s.branch b ≠ 0 → S' b = Set.univ) : MapsSupp s S S' := by
  intro b M _ x y hxy
  by_cases hb : s.branch b = 0
  · simp [hb] at hxy
  · simp [h b hb]

open _root_.Quantum CatCrypt.Crypto.UCMonad.DiamondNorm in
/-- The branch of the exchange of the two factors relabels the entries along the exchange. -/
theorem regSwap_branch {X : Type} [Fintype X] [DecidableEq X] (ρ : Matrix (X × X) (X × X) ℂ) :
    (regSwap (X := X)).branch () ρ = ρ.submatrix Prod.swap Prod.swap := by
  ext u v
  simp [regSwap, swapKraus, DSubInstrument.branch_ofKraus_apply, MatrixMap.conj_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, ← Prod.swap_eq_iff_eq_swap]

open _root_.Quantum CatCrypt.Crypto.UCMonad.DiamondNorm in
/-- The entries of the branch `b` of the measurement in the basis followed by `f`. -/
theorem basisSet_branch_apply {X : Type} [Fintype X] [DecidableEq X] (f : X → X) (b : X)
    (ρ : Matrix X X ℂ) (x y : X) :
    (basisSet f).branch b ρ x y = if x = f b ∧ y = f b then ρ b b else 0 := by
  by_cases hx : x = f b <;> by_cases hy : y = f b <;>
    simp [basisSet, DSubInstrument.branch_ofKraus_apply, MatrixMap.conj_apply, Matrix.mul_apply,
      Matrix.single_apply, hx, hy, eq_comm]

/-- The entries of an operation placed on the right factor of `X × X`. -/
theorem onRight_branch_apply {X : Type} [Fintype X] {α : Type}
    (u : SubInstrument X X α) (a : α) (ρ : Matrix (X × X) (X × X) ℂ) (x y : X × X) :
    (onRight u).branch a ρ x y =
      u.branch a (ρ.submatrix (fun z => (x.1, z)) fun z => (y.1, z)) x.2 y.2 := by
  rfl

/-- A query on the parked register after its preparation at the first basis state, in place of
an operation on the interface: the registers are exchanged, a trace-preserving operation `V` acts
on the interface register, the registers are exchanged back and the parked register is measured
and reset. The parked register then holds the first basis state again and the interface register
is unchanged. -/
theorem park_dummy_query {d : ℕ} [NeZero d] {X β : Type} [Fintype X]
    (V : SubInstrument (Fin d × Unit) (Fin d × Unit) Unit)
    (hV : ∀ ρ, (V.branch () ρ).trace = ρ.trace)
    (k : SubInstrument (Fin d × (Fin d × Unit)) X β) :
    ((appendBasis (0 : Fin d)).bind fun _ => isoOp (placeR (Fin d) (Fin d) Unit)).bind (fun _ =>
      (placeLeft (Fin d) Unit (regSwap (X := Fin d))).bind fun _ =>
        (placeRight (Fin d) Unit V).bind fun _ =>
          (placeLeft (Fin d) Unit
            (regSwap.bind fun _ => onRight (basisSet fun _ => (0 : Fin d)))).bind fun _ => k) =
      ((appendBasis (0 : Fin d)).bind fun _ => isoOp (placeR (Fin d) (Fin d) Unit)).bind
        fun _ => k := by
  refine _root_.Quantum.DSubInstrument.ext <| funext fun c => LinearMap.ext fun ρ => ?_
  simp only [bind_unit_branch]
  rw [bind_branch_apply, tsum_fintype, ← map_sum]
  congr 1
  have hM : (placeLeft (Fin d) Unit (regSwap (X := Fin d))).branch ()
      (((appendBasis (0 : Fin d)).branch () ρ).submatrix (placeR (Fin d) (Fin d) Unit).symm
        (placeR (Fin d) (Fin d) Unit).symm) =
      Matrix.of fun u v => if u.1 = 0 ∧ v.1 = 0 then ρ (u.2.1, ()) (v.2.1, ()) else 0 := by
    ext ⟨u₁, u₂, ⟨⟩⟩ ⟨v₁, v₂, ⟨⟩⟩
    simp [CatCrypt.Quantum.QOTPInsecure.placeLeft_branch_apply, regSwap_branch,
      appendBasis_branch_apply, placeR]
  have hE : ∀ p p' : Fin d, ((Matrix.of fun u v : Fin d × (Fin d × Unit) =>
      if u.1 = 0 ∧ v.1 = 0 then ρ (u.2.1, ()) (v.2.1, ()) else 0).submatrix
        (fun z : Fin d × Unit => (z.1, p, z.2)) fun z => (z.1, p', z.2)) =
      ρ (p, ()) (p', ()) • Matrix.single (0, ()) (0, ()) 1 := by
    intro p p'
    ext ⟨u, ⟨⟩⟩ ⟨v, ⟨⟩⟩
    by_cases hu : u = 0 <;> by_cases hv : v = 0 <;> simp [hu, hv, eq_comm]
  ext ⟨x₁, x₂, ⟨⟩⟩ ⟨y₁, y₂, ⟨⟩⟩
  simp only [Matrix.sum_apply, bind_unit_branch, isoOp_branch,
    CatCrypt.Quantum.QOTPInsecure.placeLeft_branch_apply,
    CatCrypt.Quantum.QOTPInsecure.placeRight_branch_apply, regSwap_branch, onRight_branch_apply,
    basisSet_branch_apply, Matrix.submatrix_apply]
  have ht := hV (Matrix.single (0, ()) (0, ()) 1)
  simp only [Matrix.trace, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton,
    Matrix.diag_apply, Matrix.single_apply] at ht
  rw [hM]
  simp only [Prod.swap_prod_mk, hE, map_smul, Matrix.smul_apply, smul_eq_mul,
    appendBasis_branch_apply, placeR, Equiv.coe_fn_symm_mk]
  split_ifs
  · rw [← Finset.mul_sum]
    convert mul_one _ using 2
    convert ht using 1
    simp [Prod.ext_iff, eq_comm]
  · simp

/-- A unitary with the one-point register appended keeps the trace. -/
theorem trace_relabel_unitary {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (ρ : Matrix (Fin d × Unit) (Fin d × Unit) ℂ) :
    ((relabel (Equiv.prodPUnit (Fin d)).symm (CPComp.unitary U)).branch () ρ).trace =
      ρ.trace := by
  rw [relabel_branch, reindexMap_apply, trace_submatrix_equiv]
  change ((U : Matrix (Fin d) (Fin d) ℂ) * _ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ).trace = _
  rw [Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose, Matrix.UnitaryGroup.star_mul_self,
    one_mul]
  exact trace_submatrix_equiv (Equiv.prodPUnit (Fin d)) ρ

/-- A query at a prepared point of the parked register: the parked register, at the first basis
state, is set to the basis state `f 0`, the registers are exchanged, an operation `V` that maps
the basis state `f 0` to the basis state `p'` acts on the interface register, the registers are
exchanged back and the parked register is measured and reset. The measurement gives `p'` with
certainty, and the interface register is unchanged. -/
theorem park_point_query {d : ℕ} [NeZero d] {X β : Type} [Fintype X]
    (f : Fin d → Fin d) (p' : Fin d) (V : SubInstrument (Fin d × Unit) (Fin d × Unit) Unit)
    (hV : V.branch () (Matrix.single (f 0, ()) (f 0, ()) 1) = Matrix.single (p', ()) (p', ()) 1)
    (k : Fin d → SubInstrument (Fin d × (Fin d × Unit)) X β) :
    ((appendBasis (0 : Fin d)).bind fun _ => isoOp (placeR (Fin d) (Fin d) Unit)).bind (fun _ =>
      (placeLeft (Fin d) Unit (onRight (basisSet f))).bind fun _ =>
        (placeLeft (Fin d) Unit (regSwap (X := Fin d))).bind fun _ =>
          (placeRight (Fin d) Unit V).bind fun _ =>
            (placeLeft (Fin d) Unit
              (regSwap.bind fun _ => onRight (basisSet fun _ => (0 : Fin d)))).bind k) =
      ((appendBasis (0 : Fin d)).bind fun _ => isoOp (placeR (Fin d) (Fin d) Unit)).bind
        fun _ => k p' := by
  refine _root_.Quantum.DSubInstrument.ext <| funext fun c => LinearMap.ext fun ρ => ?_
  simp only [bind_unit_branch, isoOp_branch]
  have hZ : ∀ b, b ≠ 0 → (placeLeft (Fin d) Unit (onRight (basisSet f))).branch b
      (((appendBasis (0 : Fin d)).branch () ρ).submatrix (placeR (Fin d) (Fin d) Unit).symm
        (placeR (Fin d) (Fin d) Unit).symm) = 0 := by
    intro b hb
    ext ⟨u₁, u₂, ⟨⟩⟩ ⟨v₁, v₂, ⟨⟩⟩
    simp [CatCrypt.Quantum.QOTPInsecure.placeLeft_branch_apply, onRight_branch_apply,
      basisSet_branch_apply, appendBasis_branch_apply, placeR, hb]
  have hA : (placeLeft (Fin d) Unit (regSwap (X := Fin d))).branch ()
      ((placeLeft (Fin d) Unit (onRight (basisSet f))).branch 0
        (((appendBasis (0 : Fin d)).branch () ρ).submatrix (placeR (Fin d) (Fin d) Unit).symm
          (placeR (Fin d) (Fin d) Unit).symm)) =
      Matrix.of fun u v => if u.1 = f 0 ∧ v.1 = f 0 then ρ (u.2.1, ()) (v.2.1, ()) else 0 := by
    ext ⟨u₁, u₂, ⟨⟩⟩ ⟨v₁, v₂, ⟨⟩⟩
    simp [CatCrypt.Quantum.QOTPInsecure.placeLeft_branch_apply, regSwap_branch,
      onRight_branch_apply, basisSet_branch_apply, appendBasis_branch_apply, placeR]
  have hE : ∀ p p'' : Fin d, ((Matrix.of fun u v : Fin d × (Fin d × Unit) =>
      if u.1 = f 0 ∧ v.1 = f 0 then ρ (u.2.1, ()) (v.2.1, ()) else 0).submatrix
        (fun z : Fin d × Unit => (z.1, p, z.2)) fun z => (z.1, p'', z.2)) =
      ρ (p, ()) (p'', ()) • Matrix.single (f 0, ()) (f 0, ()) 1 := by
    intro p p''
    ext ⟨u, ⟨⟩⟩ ⟨v, ⟨⟩⟩
    by_cases hu : u = f 0 <;> by_cases hv : v = f 0 <;> simp [hu, hv, eq_comm]
  have hB : (placeRight (Fin d) Unit V).branch ()
      (Matrix.of fun u v : Fin d × (Fin d × Unit) =>
        if u.1 = f 0 ∧ v.1 = f 0 then ρ (u.2.1, ()) (v.2.1, ()) else 0) =
      Matrix.of fun u v => if u.1 = p' ∧ v.1 = p' then ρ (u.2.1, ()) (v.2.1, ()) else 0 := by
    ext ⟨u₁, u₂, ⟨⟩⟩ ⟨v₁, v₂, ⟨⟩⟩
    rw [CatCrypt.Quantum.QOTPInsecure.placeRight_branch_apply]
    dsimp only
    rw [hE, map_smul, hV]
    by_cases hu : u₁ = p' <;> by_cases hv : v₁ = p' <;>
      simp [hu, hv, Matrix.single_apply, eq_comm]
  have hC : ∀ q, (placeLeft (Fin d) Unit
      (regSwap.bind fun _ => onRight (basisSet fun _ => (0 : Fin d)))).branch q
      (Matrix.of fun u v : Fin d × (Fin d × Unit) =>
        if u.1 = p' ∧ v.1 = p' then ρ (u.2.1, ()) (v.2.1, ()) else 0) =
      if q = p' then ((appendBasis (0 : Fin d)).branch () ρ).submatrix
        (placeR (Fin d) (Fin d) Unit).symm (placeR (Fin d) (Fin d) Unit).symm else 0 := by
    intro q
    ext ⟨u₁, u₂, ⟨⟩⟩ ⟨v₁, v₂, ⟨⟩⟩
    by_cases hq : q = p' <;> simp [CatCrypt.Quantum.QOTPInsecure.placeLeft_branch_apply,
      bind_unit_branch, regSwap_branch, onRight_branch_apply, basisSet_branch_apply,
      appendBasis_branch_apply, placeR, hq]
  rw [bind_branch_apply, tsum_fintype, Finset.sum_eq_single 0]
  · simp only [bind_unit_branch, hA, hB]
    rw [bind_branch_apply, tsum_fintype, Finset.sum_eq_single p']
    · grind
    · intro q _ hq
      grind
    · simp
  · intro b _ hb
    rw [hZ b hb, map_zero]
  · simp

/-! ## The oracle at a basis state -/

variable {m₁ m₂ n w : ℕ} [NeZero n]

/-- The basis index of the oracle register with query point `x`, value `v` and work index
`z`. -/
def qIdx (x : Fin (m₁ + m₂)) (v : Fin n) (z : Fin w) : Fin ((m₁ + m₂) * n * w) :=
  finProdEquiv ((m₁ + m₂) * n) w (finProdEquiv (m₁ + m₂) n (x, v), z)

/-- The oracle with the one-point register appended maps the basis state of the query point
`x`, the value `v` and the work index `z` to the basis state with the value `v + H x`. -/
theorem oracle_relabel_single (H : Fin (m₁ + m₂) → Fin n) (x : Fin (m₁ + m₂)) (v : Fin n)
    (z : Fin w) :
    (relabel (Equiv.prodPUnit (Fin ((m₁ + m₂) * n * w))).symm
      (CPComp.unitary (oracleU (m₁ + m₂) n w H))).branch ()
      (Matrix.single (qIdx x v z, ()) (qIdx x v z, ()) 1) =
      Matrix.single (qIdx x (v + H x) z, ()) (qIdx x (v + H x) z, ()) 1 := by
  have hs : ∀ p : Fin ((m₁ + m₂) * n * w),
      (Matrix.single (p, ()) (p, ()) (1 : ℂ)).submatrix
        (Equiv.prodPUnit (Fin ((m₁ + m₂) * n * w))).symm
        (Equiv.prodPUnit (Fin ((m₁ + m₂) * n * w))).symm = Matrix.single p p 1 := by
    intro p
    ext a a'
    simp [Matrix.single_apply]
  have hU : (CPComp.unitary (oracleU (m₁ + m₂) n w H)).branch ()
      (Matrix.single (qIdx x v z) (qIdx x v z) 1) =
      Matrix.single (qIdx x (v + H x) z) (qIdx x (v + H x) z) 1 := by
    change (oracleU (m₁ + m₂) n w H :
        Matrix (Fin ((m₁ + m₂) * n * w)) (Fin ((m₁ + m₂) * n * w)) ℂ) * _ *
      (oracleU (m₁ + m₂) n w H :
        Matrix (Fin ((m₁ + m₂) * n * w)) (Fin ((m₁ + m₂) * n * w)) ℂ)ᴴ = _
    rw [oracleU_eq_permUnitary, ← Matrix.diagonal_single, ← Matrix.diagonal_single,
      permUnitary_conj_diagonal]
    congr 1
    funext k
    have hp : oraclePerm (m₁ + m₂) n w H (qIdx x v z) = qIdx x (v + H x) z :=
      oraclePerm_apply (m₁ + m₂) n w H x v z
    simp only [Pi.single_apply, Equiv.symm_apply_eq, ← hp]
  rw [relabel_branch, reindexMap_apply, hs, hU]
  ext ⟨u, ⟨⟩⟩ ⟨u', ⟨⟩⟩
  simp [Matrix.single_apply]

end CatCrypt.Quantum.QROM
