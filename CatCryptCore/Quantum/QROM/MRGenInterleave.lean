/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.RoundsViaOracle
public import CatCryptCore.Quantum.QROM.RoundOracle
public import CatCryptCore.Quantum.QROM.O2HGeneral
public import CatCryptCore.Quantum.QROM.MRGenFlatten
public import CatCryptCore.Quantum.QROM.MRGenFinalQuery
public import CatCryptCore.Quantum.QROM.SigGame
public import CatCryptCore.Quantum.QROM.QAdvGame
public import CatCryptCore.Tactics.AutoDispatchExt
public import CatCryptCore.Tactics.EnnLinarith

/-!
# Interleaving of a multi-round adversary with a permutation gadget

Each oracle query of a multi-round quantum adversary is replaced by the gadget
`pre ; O ; mid ; O ; post` acting on a register with two new query registers in front, and the
resulting adversary is related to the original one.

## Main definitions

* `permCh` — the channel of a permutation unitary
* `interOpsFrom`, `interOps`, `QAdvMRGen.interleave` — the interleaved operations and adversary
* `runMRGenWith` — the run of a multi-round adversary against a given oracle

## Main results

* `presAncQ_permUnitary`, `presAncQ_chainG_interOpsFrom`, `presAncQ_mrChainG_interOpsFrom` —
  the interleaved chain computes the chain of the oracle that its gadget computes
* `presAncQ_gadget`, `permCh_five` — the gadget computes a permutation of the inner register
* `prOutMRGen_interleave`, `interleave_withFinalB` — the output probability of the interleaved
  adversary, with and without a final test of the inner register
* `QAdvMRGen.toQAdv_withFinalB` — the readout of a flattened adversary with a final test
* `isTP_mrChainG`, `isTP_roundU`, `mrChainSCG_trace_add` — trace preservation and the trace
  of the chain of an oracle with a recorder
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal
open Matrix CatCrypt.Quantum CatCrypt.Quantum.TensorProduct CatCrypt.Quantum.UnitaryChannel

noncomputable section

namespace CatCrypt.Quantum.QROM

section Partition

variable {m n w q k c a md kd : ℕ}

/-- The channel of the permutation unitary of `σ`. -/
def permCh {d : ℕ} (σ : Equiv.Perm (Fin d)) : CPComp d Unit :=
  krausCh (fun _ : Fin 1 => (permUnitary σ : Matrix (Fin d) (Fin d) ℂ)) (by
    rw [Fin.sum_univ_one, ← star_eq_conjTranspose, UnitaryGroup.star_mul_self])

/-- A permutation channel is trace preserving. -/
theorem isTP_permCh {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    IsTP ((permCh σ).toQComp.branch ()) :=
  isTP_krausCh _ _

/-! ### Permutations that keep an ancilla at `0` -/

/-- The isometry `z ↦ e (z, 0)` placing a register beside an ancilla at `0`. -/
def ancIso {d c D : ℕ} [NeZero c] (e : Fin (d * c) ≃ Fin D) : Matrix (Fin D) (Fin d) ℂ :=
  Matrix.of fun i z => if i = e (finProdEquiv d c (z, 0)) then 1 else 0

/-- `B ⊗ |0⟩⟨0|` along `e` is `B` conjugated by the isometry `ancIso e`. -/
theorem kr_ancProj_eq {d c D : ℕ} [NeZero c] (e : Fin (d * c) ≃ Fin D)
    (B : Matrix (Fin d) (Fin d) ℂ) :
    kr e B (ancProj 0) = ancIso e * B * (ancIso e)ᴴ := by
  ext i j
  obtain ⟨⟨x, s⟩, rfl⟩ := ((finProdEquiv d c).trans e).surjective i
  obtain ⟨⟨y, t⟩, rfl⟩ := ((finProdEquiv d c).trans e).surjective j
  simp only [kr, ancProj, submatrix_apply, kronecker_apply, ancIso, Matrix.mul_apply,
    conjTranspose_apply, of_apply, diagonal_apply, Pi.single_apply, Equiv.trans_apply,
    Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases hs : s = 0 <;> by_cases ht : t = 0 <;> simp [hs, ht]
  grind

/-- A permutation that maps `e (z, 0)` to `e (τ z, 0)` intertwines `ancIso e` with `τ`. -/
theorem permUnitary_mul_ancIso {d c D : ℕ} [NeZero c] (e : Fin (d * c) ≃ Fin D)
    (σ : Equiv.Perm (Fin D)) (τ : Equiv.Perm (Fin d))
    (h : ∀ z, σ (e (finProdEquiv d c (z, 0))) = e (finProdEquiv d c (τ z, 0))) :
    (permUnitary σ : Matrix (Fin D) (Fin D) ℂ) * ancIso e =
      ancIso e * (permUnitary τ : Matrix (Fin d) (Fin d) ℂ) := by
  ext i z
  simp only [Matrix.mul_apply, permUnitary_apply, ancIso, of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h]

/-- A permutation that maps `e (z, 0)` to `e (τ z, 0)` computes the permutation `τ` on
states `B ⊗ |0⟩⟨0|` and leaves the ancilla at `|0⟩⟨0|`. -/
theorem presAncQ_permUnitary {d c D : ℕ} [NeZero c] (e : Fin (d * c) ≃ Fin D)
    (σ : Equiv.Perm (Fin D)) (τ : Equiv.Perm (Fin d))
    (h : ∀ z, σ (e (finProdEquiv d c (z, 0))) = e (finProdEquiv d c (τ z, 0))) :
    PresAncQ e (unitaryChannel (permUnitary τ)) (unitaryChannel (permUnitary σ)) := by
  intro b B
  rw [unitaryChannel_branch_apply, unitaryChannel_branch_apply, kr_ancProj_eq, kr_ancProj_eq]
  have h1 := permUnitary_mul_ancIso e σ τ h
  have h2 := congrArg conjTranspose h1
  rw [conjTranspose_mul, conjTranspose_mul] at h2
  calc (permUnitary σ : Matrix (Fin D) (Fin D) ℂ) * (ancIso e * B * (ancIso e)ᴴ) *
        (permUnitary σ : Matrix (Fin D) (Fin D) ℂ)ᴴ
      = ((permUnitary σ : Matrix (Fin D) (Fin D) ℂ) * ancIso e) * B *
          ((ancIso e)ᴴ * (permUnitary σ : Matrix (Fin D) (Fin D) ℂ)ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, h2]; simp only [Matrix.mul_assoc]

/-! ### The interleaved chain -/

/-- The channel of a permutation is the unitary channel of its permutation unitary. -/
theorem permCh_toQComp {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    (permCh σ).toQComp = unitaryChannel (permUnitary σ) := by
  refine QComp.ext fun u => LinearMap.ext fun ρ => ?_
  rw [unitaryChannel_branch_apply]
  exact (krausCh_branch _ _ ρ).trans (by rw [Fin.sum_univ_one])

/-- The channel of the identity permutation is the identity. -/
theorem permCh_one_branch {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (permCh (1 : Equiv.Perm (Fin d))).toQComp.branch () ρ = ρ := by
  rw [permCh_toQComp, unitaryChannel_branch_apply]
  simp

/-- The channel of the identity permutation before a computation. -/
theorem permCh_one_qbind {d : ℕ} {β : Type} (g : Unit → QComp d β) :
    QComp.qbind (permCh (1 : Equiv.Perm (Fin d))).toQComp g = g () :=
  QComp.ext fun b => LinearMap.ext fun ρ => by rw [qbind_unit_branch, permCh_one_branch]

/-- The channel of the identity permutation after a computation. -/
theorem qbind_permCh_one {d : ℕ} (X : QComp d Unit) :
    QComp.qbind X (fun _ => (permCh (1 : Equiv.Perm (Fin d))).toQComp) = X :=
  QComp.ext fun b => LinearMap.ext fun ρ => by rw [qbind_unit_branch, permCh_one_branch]

/-- The `2 q + 1` operations of a segment in which every query is replaced by
`pre ; O ; mid ; O ; post`, with the given lifted operations `L` and the first operation
started by `permCh p`: operation `2 i` is `p` (`i = 0`) or `post`, then `L i`, then `pre`
(for `i < q`); operation `2 i + 1` is `mid`. -/
def interOpsFrom {D q : ℕ} (p pre mid post : Equiv.Perm (Fin D))
    (L : Fin (q + 1) → CPComp D Unit) (i : Fin (2 * q + 1)) : CPComp D Unit :=
  if i.val % 2 = 1 then permCh mid
  else compCh (compCh (if i.val = 0 then permCh p else permCh post)
      (L ⟨i.val / 2, by have := i.isLt; omega⟩))
    (if i.val = 2 * q then permCh 1 else permCh pre)

/-- The unfolding equation of `chainG` at `2 (q + 1)` queries, two steps deep. -/
theorem chainG_succ_succ {D : ℕ} (O : QComp D Unit) (q : ℕ)
    (F : Fin (2 * (q + 1) + 1) → QComp D Unit) :
    chainG O (2 * (q + 1)) F = QComp.qbind (F 0) fun _ => QComp.qbind O fun _ =>
      QComp.qbind (F 1) fun _ => QComp.qbind O fun _ =>
        chainG O (2 * q) fun i => F ⟨i.val + 2, by have := i.isLt; omega⟩ :=
  rfl

/-- The operations of `interOpsFrom` after the first two are those of the tail, started by
`post`. -/
theorem interOpsFrom_add_two {D q : ℕ} (p pre mid post : Equiv.Perm (Fin D))
    (L : Fin (q + 2) → CPComp D Unit) (i : Fin (2 * q + 1)) :
    interOpsFrom p pre mid post L ⟨i.val + 2, by have := i.isLt; omega⟩ =
      interOpsFrom post pre mid post (Fin.tail L) i := by
  have h2 : (i.val + 2) / 2 = i.val / 2 + 1 := by omega
  unfold interOpsFrom
  simp only [Nat.add_mod_right, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
    ↓reduceIte, Fin.tail, ite_self]
  have hL : L ⟨(i.val + 2) / 2, by have := i.isLt; omega⟩ =
      L (Fin.succ ⟨i.val / 2, by have := i.isLt; omega⟩) := congrArg L (Fin.ext (by simp))
  have he : (i.val + 2 = 2 * (q + 1)) ↔ i.val = 2 * q := by omega
  rw [hL]
  simp only [he]

/-- A chain whose first operation is `X` followed by `G' 0` is `X` followed by the chain of
`G'`. -/
theorem chainG_prefix {D : ℕ} (O : QComp D Unit) (q : ℕ) (G G' : Fin (q + 1) → QComp D Unit)
    (X : QComp D Unit) (h0 : G 0 = QComp.qbind X fun _ => G' 0)
    (hi : ∀ i : Fin q, G i.succ = G' i.succ) :
    chainG O q G = QComp.qbind X fun _ => chainG O q G' := by
  cases q with
  | zero => exact h0
  | succ q =>
    have ht : Fin.tail G = Fin.tail G' := funext hi
    simp only [chainG, h0, QComp.qbind_assoc, ht]

/-- The chain started by `post` is `post` followed by the chain started by the identity. -/
theorem chainG_interOpsFrom_post {D : ℕ} (O : QComp D Unit) (pre mid post : Equiv.Perm (Fin D))
    (q : ℕ) (L : Fin (q + 1) → CPComp D Unit) :
    chainG O (2 * q) (fun i => (interOpsFrom post pre mid post L i).toQComp) =
      QComp.qbind (permCh post).toQComp fun _ =>
        chainG O (2 * q) fun i => (interOpsFrom 1 pre mid post L i).toQComp := by
  refine chainG_prefix O (2 * q) _ _ _ ?_ fun i => ?_
  · simp [interOpsFrom, compCh, CPComp.toQComp_qbind, QComp.qbind_assoc, permCh_one_qbind]
  · simp [interOpsFrom]

/-- **The interleaved chain.** If the gadget `pre ; O' ; mid ; O' ; post` computes `O` on
states `B ⊗ |0⟩⟨0|`, the chain of `2 q` queries to `O'` with the operations
`interOpsFrom 1 pre mid post L` computes the chain of `q` queries to `O` with operations
lifted to `L`. -/
theorem presAncQ_chainG_interOpsFrom {d c D : ℕ} [NeZero c] (e : Fin (d * c) ≃ Fin D)
    (O : QComp d Unit) (O' : QComp D Unit) (pre mid post : Equiv.Perm (Fin D))
    (hG : PresAncQ e O (QComp.qbind (permCh pre).toQComp fun _ => QComp.qbind O' fun _ =>
      QComp.qbind (permCh mid).toQComp fun _ => QComp.qbind O' fun _ => (permCh post).toQComp)) :
    ∀ (q : ℕ) (U : Fin (q + 1) → QComp d Unit) (L : Fin (q + 1) → CPComp D Unit),
      (∀ i, LiftsQ e (U i) (L i).toQComp) →
      PresAncQ e (chainG O q U)
        (chainG O' (2 * q) fun i => (interOpsFrom 1 pre mid post L i).toQComp)
  | 0, U, L, hL => by
    have h : (interOpsFrom 1 pre mid post L 0).toQComp = (L 0).toQComp := by
      simp [interOpsFrom, compCh, CPComp.toQComp_qbind, permCh_one_qbind, qbind_permCh_one]
    change PresAncQ e (U 0) (interOpsFrom 1 pre mid post L 0).toQComp
    rw [h]
    exact (hL 0).presAncQ
  | q + 1, U, L, hL => by
    rw [chainG_succ_succ]
    have ht : (fun i : Fin (2 * q + 1) =>
        (interOpsFrom 1 pre mid post L ⟨i.val + 2, by have := i.isLt; omega⟩).toQComp) =
        fun i => (interOpsFrom post pre mid post (Fin.tail L) i).toQComp :=
      funext fun i => by rw [interOpsFrom_add_two]
    have h0 : (interOpsFrom 1 pre mid post L 0).toQComp =
        QComp.qbind (L 0).toQComp fun _ => (permCh pre).toQComp := by
      simp [interOpsFrom, compCh, CPComp.toQComp_qbind, permCh_one_qbind]
    have h1v : 1 % (2 * (q + 1) + 1) = 1 := Nat.mod_eq_of_lt (by omega)
    have h1 : (interOpsFrom 1 pre mid post L 1).toQComp = (permCh mid).toQComp := by
      simp [interOpsFrom, h1v]
    rw [ht, chainG_interOpsFrom_post, h0, h1]
    simp only [chainG, QComp.qbind_assoc]
    exact presAncQ_qbind (hL 0).presAncQ fun _ => by
      have := presAncQ_qbind hG fun _ => presAncQ_chainG_interOpsFrom e O O' pre mid post hG q
        (Fin.tail U) (Fin.tail L) fun i => hL i.succ
      simpa only [QComp.qbind_assoc] using this

/-- **The interleaved multi-round chain.** If the gadget `pre ; O' ; mid ; O' ; post` computes
`O` on states `B ⊗ |0⟩⟨0|`, the multi-round chain of `O'` whose segments interleave the
lifted operations by `interOpsFrom 1 pre mid post` computes the multi-round chain of `O`. -/
theorem presAncQ_mrChainG_interOpsFrom {d r D a' c' : ℕ} [NeZero r] (e : Fin (d * r) ≃ Fin D)
    (O : QComp d Unit) (O' : QComp D Unit) (pre mid post : Equiv.Perm (Fin D))
    (hG : PresAncQ e O (QComp.qbind (permCh pre).toQComp fun _ => QComp.qbind O' fun _ =>
      QComp.qbind (permCh mid).toQComp fun _ => QComp.qbind O' fun _ => (permCh post).toQComp))
    (f : Fin c' → Fin a') :
    ∀ (k : ℕ) (head : Fin (q + 1) → CPComp d Unit) (hh : ∀ i, IsTP ((head i).toQComp.branch ()))
      (tail : Fin k → Fin (q + 1) → CPComp d Unit)
      (ht : ∀ j i, IsTP ((tail j i).toQComp.branch ())) (R : Fin k → ClassicalRound d c' a'),
      PresAncQ e (mrChainG O f k q (fun i => (head i).toQComp) (fun j i => (tail j i).toQComp) R)
        (mrChainG O' f k (2 * q)
          (fun i => (interOpsFrom 1 pre mid post (fun i => liftCh e (head i) (hh i)) i).toQComp)
          (fun j i =>
            (interOpsFrom 1 pre mid post (fun i => liftCh e (tail j i) (ht j i)) i).toQComp)
          fun j => liftRA e (R j))
  | 0, head, hh, _, _, _ =>
    presAncQ_chainG_interOpsFrom e O O' pre mid post hG q _ _ fun i => liftsQ_liftCh _ _ _
  | k + 1, head, hh, tail, ht, R => by
    rw [mrChainG, mrChainG]
    exact presAncQ_qbind (presAncQ_chainG_interOpsFrom e O O' pre mid post hG q _ _
      fun i => liftsQ_liftCh _ _ _) fun _ =>
        presAncQ_qbind (liftsQ_roundU_liftRA e (R 0) f).presAncQ fun _ =>
          presAncQ_mrChainG_interOpsFrom e O O' pre mid post hG f k (tail 0) (ht 0)
            (Fin.tail tail) (fun j => ht j.succ) (Fin.tail R)

/-- The index equivalence placing the register `Fin W` behind two new query registers
`Fin md` and `Fin 2`. -/
def frontE (md W : ℕ) : Fin (W * (md * 2)) ≃ Fin (md * 2 * W) :=
  (finProdEquiv W (md * 2)).symm.trans ((Equiv.prodComm _ _).trans (finProdEquiv (md * 2) W))

/-- The registers of the partitioned adversary: the decision point and the decision bit, then
the query point, the value and the work register of the inner adversary. -/
abbrev PReg (md m n w : ℕ) : Type := (Fin md × Fin 2) × (Fin m × Fin n) × Fin w

/-- The index of a basis state of the partitioned adversary. -/
def regE (md m n w : ℕ) : Fin (md * 2 * (m * n * w)) ≃ PReg md m n w :=
  (finProdEquiv (md * 2) (m * n * w)).symm.trans
    (Equiv.prodCongr (finProdEquiv md 2).symm
      ((finProdEquiv (m * n) w).symm.trans
        (Equiv.prodCongr (finProdEquiv m n).symm (Equiv.refl _))))

/-- A permutation of the registers as a permutation of the basis states. -/
def onReg (σ : Equiv.Perm (PReg md m n w)) : Equiv.Perm (Fin (md * 2 * (m * n * w))) :=
  (regE md m n w).symm.permCongr σ

/-- Add the decision point `dq x` of the query point `x` to the decision-point register. -/
def copyPerm [NeZero md] (dq : Fin m → Fin md) : Equiv.Perm (PReg md m n w) where
  toFun u := ((u.1.1 + dq u.2.1.1, u.1.2), u.2)
  invFun u := ((u.1.1 - dq u.2.1.1, u.1.2), u.2)
  left_inv u := by simp
  right_inv u := by simp

/-- The decision oracle `D` as a permutation of the registers: it adds `D p` to the decision
bit. -/
def decPerm (D : Fin md → Fin 2) : Equiv.Perm (PReg md m n w) where
  toFun u := ((u.1.1, u.1.2 + D u.1.1), u.2)
  invFun u := ((u.1.1, u.1.2 - D u.1.1), u.2)
  left_inv u := by simp
  right_inv u := by simp

/-- The basis index of a register value is the oracle index of its two parts. -/
theorem regE_symm_apply (u : PReg md m n w) :
    (regE md m n w).symm u = oracleIndex md 2 (m * n * w) (u.1, oracleIndex m n w u.2) :=
  rfl

/-- A permutation of the registers applied at a basis index. -/
theorem onReg_regE_symm (σ : Equiv.Perm (PReg md m n w)) (u : PReg md m n w) :
    onReg σ ((regE md m n w).symm u) = (regE md m n w).symm (σ u) := by
  simp [onReg, Equiv.permCongr_apply]

/-- The standard oracle of `D` on the registers of the partitioned adversary is `decPerm D`. -/
theorem oraclePerm_eq_onReg [NeZero md] (D : Fin md → Fin 2) :
    oraclePerm md 2 (m * n * w) D = onReg (decPerm (m := m) (n := n) (w := w) D) := by
  refine Equiv.ext fun i => ?_
  obtain ⟨u, rfl⟩ := (regE md m n w).symm.surjective i
  obtain ⟨⟨p, b⟩, r⟩ := u
  rw [onReg_regE_symm, regE_symm_apply, regE_symm_apply]
  simp [decPerm]

/-- The register `z` beside the two query registers at `(0, 0)`. -/
theorem frontE_zero [NeZero md] (r : (Fin m × Fin n) × Fin w) :
    frontE md (m * n * w) (finProdEquiv (m * n * w) (md * 2) (oracleIndex m n w r, 0)) =
      (regE md m n w).symm ((0, 0), r) := by
  simp [frontE, oracleIndex]
  rfl

/-- `onReg` is multiplicative. -/
theorem onReg_mul (σ τ : Equiv.Perm (PReg md m n w)) : onReg (σ * τ) = onReg σ * onReg τ := by
  simp [onReg, Equiv.permCongr_mul]

/-- The decision oracle as the permutation channel of `decPerm`. -/
theorem oracleQ_eq_permCh_decPerm [NeZero md] (D : Fin md → Fin 2) :
    oracleQ md 2 (m * n * w) D =
      (permCh (onReg (decPerm (m := m) (n := n) (w := w) D))).toQComp := by
  rw [oracleQ, permCh_toQComp, ← oraclePerm_eq_onReg]
  exact congrArg unitaryChannel (Subtype.ext (oracleU_eq_permUnitary _ _ _ D))

/-- Five permutation channels in sequence are the channel of their product. -/
theorem permCh_five {d : ℕ} (σ₁ σ₂ σ₃ σ₄ σ₅ : Equiv.Perm (Fin d)) :
    (QComp.qbind (permCh σ₁).toQComp fun _ => QComp.qbind (permCh σ₂).toQComp fun _ =>
      QComp.qbind (permCh σ₃).toQComp fun _ => QComp.qbind (permCh σ₄).toQComp fun _ =>
        (permCh σ₅).toQComp) = (permCh (σ₅ * σ₄ * σ₃ * σ₂ * σ₁)).toQComp := by
  simp only [permCh_toQComp, unitaryChannel_compose, permUnitary_mul]

/-- **The gadget.** Let `M` act on the registers by `((p, b), r) ↦ ((p, b), T b r)` with `T b`
keeping the query point. Then `copy ; O_D ; M ; O_D ; copy⁻¹` computes, on states
`B ⊗ |0⟩⟨0|`, every permutation `τ` of the inner register that maps `r` to
`T (D (dq x)) r` at the query point `x` of `r`. -/
theorem presAncQ_gadget [NeZero md] (dq : Fin m → Fin md) (D : Fin md → Fin 2)
    (M : Equiv.Perm (PReg md m n w))
    (T : Fin 2 → (Fin m × Fin n) × Fin w → (Fin m × Fin n) × Fin w)
    (hM : ∀ p b r, M ((p, b), r) = ((p, b), T b r)) (hT : ∀ b r, (T b r).1.1 = r.1.1)
    (τ : Equiv.Perm (Fin (m * n * w)))
    (hτ : ∀ r, τ (oracleIndex m n w r) = oracleIndex m n w (T (D (dq r.1.1)) r)) :
    PresAncQ (frontE md (m * n * w)) (unitaryChannel (permUnitary τ))
      (QComp.qbind (permCh (onReg (copyPerm dq))).toQComp fun _ =>
        QComp.qbind (oracleQ md 2 (m * n * w) D) fun _ =>
        QComp.qbind (permCh (onReg M)).toQComp fun _ =>
        QComp.qbind (oracleQ md 2 (m * n * w) D) fun _ =>
          (permCh (onReg (copyPerm (n := n) (w := w) dq).symm)).toQComp) := by
  rw [oracleQ_eq_permCh_decPerm, permCh_five, permCh_toQComp]
  refine presAncQ_permUnitary _ _ τ fun z => ?_
  obtain ⟨r, rfl⟩ := (oracleIndex m n w).surjective z
  have h2 : ∀ b : Fin 2, b + b = 0 := by decide
  rw [hτ, frontE_zero, frontE_zero, ← onReg_mul, ← onReg_mul, ← onReg_mul, ← onReg_mul,
    onReg_regE_symm]
  simp [copyPerm, decPerm, hM, hT, h2]

/-- The `2 q + 1` local operations of a segment in which every query is replaced by
`pre ; O ; mid ; O ; post`: `interOpsFrom 1` of the operations `U` lifted to the register with
the two query registers in front. -/
def interOps (U : Fin (q + 1) → CPComp (m * n * w) Unit)
    (hU : ∀ i, IsTP ((U i).toQComp.branch ()))
    (pre mid post : Equiv.Perm (Fin (md * 2 * (m * n * w)))) (i : Fin (2 * q + 1)) :
    CPComp (md * 2 * (m * n * w)) Unit :=
  interOpsFrom 1 pre mid post (fun j => liftCh (frontE md (m * n * w)) (U j) (hU j)) i

/-- The operations of `interOps` are trace preserving. -/
theorem isTP_interOps (U : Fin (q + 1) → CPComp (m * n * w) Unit)
    (hU : ∀ i, IsTP ((U i).toQComp.branch ()))
    (pre mid post : Equiv.Perm (Fin (md * 2 * (m * n * w)))) (i : Fin (2 * q + 1)) :
    IsTP ((interOps U hU pre mid post i).toQComp.branch ()) := by
  unfold interOps interOpsFrom
  split
  · exact isTP_permCh _
  · refine isTP_compCh (isTP_compCh ?_ (isTP_liftCh _ _ _)) ?_ <;> split <;>
      exact isTP_permCh _

/-- The state `ρ ⊗ |0⟩⟨0|` with the two new query registers at `(0, 0)`. -/
def frontInit [NeZero md] {W : ℕ} (ρ : DensityMatrix W) : DensityMatrix (md * 2 * W) where
  val := kr (frontE md W) ρ.val (ancProj 0)
  psd := kr_posSemidef _ ρ.psd (ancProj_posSemidef 0)
  tr_one := by rw [trace_kr, ρ.tr_one, trace_ancProj, one_mul]

/-- The adversary for an oracle `Fin md → Fin 2` that runs `A` with every query of `A` replaced
by `pre ; O ; mid ; O ; post`. Its work register is the whole register of `A`; rounds, initial
state and final projector are those of `A` on that register. -/
def QAdvMRGen.interleave [NeZero md] (A : QAdvMRGen m n w q k c a)
    (pre mid post : Equiv.Perm (Fin (md * 2 * (m * n * w)))) :
    QAdvMRGen md 2 (m * n * w) (2 * q) k c a where
  seg j := interOps (A.seg j) (A.seg_tp j) pre mid post
  seg_tp j i := isTP_interOps _ _ _ _ _ i
  rounds j := liftRA (frontE md (m * n * w)) (A.rounds j)
  init := frontInit A.init
  final := kr (frontE md (m * n * w)) A.final 1
  final_conjTranspose := by rw [kr_conjTranspose, A.final_conjTranspose, conjTranspose_one]
  final_mul_self := by rw [kr_mul, A.final_mul_self, Matrix.one_mul]

/-- The run of `A` with the oracle channel `O` in place of the standard oracle. -/
def runMRGenWith (A : QAdvMRGen m n w q k c a) (O : QComp (m * n * w) Unit) (f : Fin c → Fin a) :
    QComp (m * n * w) Bool :=
  QComp.qbind (mrChainG O f k q (fun i => (A.seg 0 i).toQComp)
    (fun j i => (Fin.tail A.seg j i).toQComp) A.rounds) fun _ => A.measure

/-- **The interleaved adversary.** If the gadget `pre ; O_D ; mid ; O_D ; post` computes `O` on
states `B ⊗ |0⟩⟨0|`, the interleaved adversary accepts at `D` with the probability of the run of
`A` with the oracle channel `O`. -/
theorem prOutMRGen_interleave [NeZero md] (A : QAdvMRGen m n w q k c a)
    (pre mid post : Equiv.Perm (Fin (md * 2 * (m * n * w)))) (D : Fin md → Fin 2)
    (O : QComp (m * n * w) Unit)
    (hG : PresAncQ (frontE md (m * n * w)) O (QComp.qbind (permCh pre).toQComp fun _ =>
      QComp.qbind (oracleQ md 2 (m * n * w) D) fun _ => QComp.qbind (permCh mid).toQComp fun _ =>
        QComp.qbind (oracleQ md 2 (m * n * w) D) fun _ => (permCh post).toQComp))
    (f : Fin c → Fin a) :
    prOutMRGen (A.interleave pre mid post) D f = prTrue_Q (runMRGenWith A O f) A.init := by
  have h0 := presAncQ_mrChainG_interOpsFrom (frontE md (m * n * w)) O
    (oracleQ md 2 (m * n * w) D) pre mid post hG f k (A.seg 0) (A.seg_tp 0) (Fin.tail A.seg)
    (fun j => A.seg_tp j.succ) A.rounds
  have hrun : PresAncQ (frontE md (m * n * w)) (runMRGenWith A O f)
      (runMRGen (A.interleave pre mid post) D f) :=
    presAncQ_qbind h0 fun _ => (liftsQ_measProj _ _ _ _ _ _).presAncQ
  unfold prOutMRGen prTrue_Q
  change ENNReal.ofReal (((runMRGen (A.interleave pre mid post) D f).branch true
    (kr (frontE md (m * n * w)) A.init.val (ancProj 0))).trace.re) = _
  rw [hrun, trace_kr, trace_ancProj, mul_one]

/-- The register of `A` inside the register of the interleaved adversary. -/
def innerIdx (md W : ℕ) (j : Fin (md * 2 * W)) : Fin W := ((finProdEquiv (md * 2) W).symm j).2

/-- A diagonal test of the register of `A`, tensored with `1` on the two query registers. -/
theorem kr_frontE_diagB [NeZero md] {W : ℕ} (g : Fin W → Bool) :
    kr (frontE md W) (diagB g) 1 = diagB (g ∘ innerIdx md W) := by
  ext i j
  obtain ⟨⟨x, s⟩, rfl⟩ := ((finProdEquiv W (md * 2)).trans (frontE md W)).surjective i
  obtain ⟨⟨y, t⟩, rfl⟩ := ((finProdEquiv W (md * 2)).trans (frontE md W)).surjective j
  simp only [kr, diagB, innerIdx, frontE, submatrix_apply, Equiv.trans_apply,
    Equiv.symm_apply_apply, Function.comp_apply, kronecker_apply, diagonal_apply, Matrix.one_apply]
  by_cases hx : x = y <;> by_cases hs : s = t <;> simp [hx, hs]

/-- The final test of the interleaved adversary that reads the register of `A` is the
interleaved adversary of `A` with that final test. -/
theorem interleave_withFinalB [NeZero m] [NeZero n] [NeZero md] (A : QAdvMRGen m n w q k c a)
    (pre mid post : Equiv.Perm (Fin (md * 2 * (m * n * w)))) (g : Fin (m * n * w) → Bool) :
    (A.interleave pre mid post).withFinalB (g ∘ innerIdx md (m * n * w)) =
      (A.withFinalB g).interleave pre mid post := by
  unfold QAdvMRGen.withFinalB QAdvMRGen.interleave
  simp [kr_frontE_diagB]

/-- The quotient of an index by the last factor of a product dimension. -/
theorem div_lt_of_mul_eq {i X Y Z : ℕ} (h : X * Y = Z) (hi : i < Z) : i / Y < X :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, h]; exact hi)

/-- A diagonal test tensored with `1` along `finCongr` reads the index divided by the ancilla
dimension. -/
theorem kr_finCongr_diagB {d r d' : ℕ} (h : d * r = d') (G : Fin d → Bool) :
    kr (finCongr h) (diagB G) (1 : Matrix (Fin r) (Fin r) ℂ) =
      diagB fun i => G ⟨i.val / r, div_lt_of_mul_eq h i.isLt⟩ := by
  ext i j
  simp only [kr, diagB, finCongr_symm, submatrix_apply, finCongr_apply, kronecker_apply,
    finProdEquiv, finProdFinEquiv_symm_apply, diagonal_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero]
  have key : ∀ x y : Fin d', x.val % r = y.val % r → x.val / r = y.val / r → x = y :=
    fun x y h1 h2 => Fin.ext (calc x.val = r * (x.val / r) + x.val % r := (Nat.div_add_mod _ _).symm
      _ = r * (y.val / r) + y.val % r := by rw [h1, h2]
      _ = y.val := Nat.div_add_mod _ _)
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rfl
  · simp only [Fin.ext_iff, Fin.coe_modNat, Fin.coe_divNat, Fin.val_cast]
    split_ifs <;> first | rfl | exact absurd (Fin.ext ‹_›) hij |
      exact absurd (key i j ‹_› ‹_›) hij

/-- `liftK` of a diagonal test reads the index divided by `c ^ k`. -/
theorem liftK_diagB [NeZero c] : ∀ (k : ℕ) {w : ℕ} (G : Fin (m * n * w) → Bool),
    liftK c k (diagB G) = diagB fun i : Fin (m * n * ancW c k w) =>
      G ⟨i.val / c ^ k, div_lt_of_mul_eq (by rw [ancW_eq]; ring) i.isLt⟩
  | 0, _, G => by
    simp [liftK]
    rfl
  | k + 1, w, G => by
    rw [liftK, ancE, kr_finCongr_diagB, liftK_diagB k]
    congr; funext i; simp [Nat.div_div_eq_div_mul, pow_succ]

/-- The quotient of an index of the single-run register by the ancillas of the rounds and of the
dilation is an index of the register of the adversary. -/
theorem div_ancW_dilDim_lt {m n w q k c : ℕ} (j : Fin (m * n * ancW c k (w * dilDim m n w q k))) :
    j.val / c ^ k / dilDim m n w q k < m * n * w :=
  div_lt_of_mul_eq (X := m * n * w) (Y := dilDim m n w q k) (by ring)
    (div_lt_of_mul_eq (X := m * n * (w * dilDim m n w q k)) (Y := c ^ k)
      (by rw [ancW_eq]; ring) j.isLt)

/-- Flattening reads the final projector only into its final projector: head-tail adversaries with
the same segments, rounds and initial state flatten to adversaries with the same unitaries and
initial state. -/
theorem flatten_congr [NeZero c] (f : Fin c → Fin a) : ∀ (k : ℕ) {w q₀ : ℕ}
    (A A' : MRH m n w q q₀ k c a), A.head = A'.head → A.tail = A'.tail → A.rounds = A'.rounds →
      A.init = A'.init →
      (flatten f k A).U = (flatten f k A').U ∧ (flatten f k A).init = (flatten f k A').init
  | 0, _, _, _, _, h₁, _, _, h₄ => ⟨h₁, h₄⟩
  | k + 1, _, _, A, A', h₁, h₂, h₃, h₄ => by
    obtain ⟨hd, tl, R, ρ, F, _, _⟩ := A
    obtain ⟨hd', tl', R', ρ', F', _, _⟩ := A'
    simp only at h₁ h₂ h₃ h₄
    subst h₁ h₂ h₃ h₄
    exact flatten_congr f k _ _ rfl rfl rfl rfl

/-- The register dimension after `t` dilation steps on the work registers `g 0, g 1, …`. -/
theorem mul_pow_of_step (m n : ℕ) {r : ℕ} (g : ℕ → ℕ) (hg : ∀ t, g t * r = g (t + 1)) :
    ∀ t, m * n * g 0 * r ^ t = m * n * g t
  | 0 => by simp
  | t + 1 => by rw [pow_succ, ← Nat.mul_assoc, mul_pow_of_step m n g hg t, Nat.mul_assoc, hg]

/-- Dilation steps read the final projector only into the final projector. -/
theorem QAdvMRK.dilL_congr {r : ℕ} [NeZero r] (g : ℕ → ℕ) (hg : ∀ t, g t * r = g (t + 1))
    (B B' : QAdvMRK m n (g 0) r q k c a) (h₁ : B.op = B'.op) (h₂ : B.rounds = B'.rounds)
    (h₃ : B.init = B'.init) : ∀ l, (B.dilL g hg l).op = (B'.dilL g hg l).op ∧
      (B.dilL g hg l).rounds = (B'.dilL g hg l).rounds ∧
        (B.dilL g hg l).init = (B'.dilL g hg l).init
  | [] => ⟨h₁, h₂, h₃⟩
  | p :: l => by
    obtain ⟨e₁, e₂, e₃⟩ := QAdvMRK.dilL_congr g hg B B' h₁ h₂ h₃ l
    refine ⟨?_, ?_, ?_⟩ <;> simp only [QAdvMRK.dilL, QAdvMRK.step, e₁, e₂, e₃]

/-- The unitary adversary of `B` reads the operations of `B` only into its segments. -/
theorem QAdvMRK.toMR_seg_congr {W r : ℕ} (B B' : QAdvMRK m n W r q k c a) (h : B.op = B'.op) :
    B.toMR.seg = B'.toMR.seg := by
  unfold QAdvMRK.toMR
  rw [h]

/-- The dilation steps of an adversary with a diagonal final test have the diagonal final test
read at the index divided by the ancillas. -/
theorem QAdvMRK.dilL_final_diagB {r : ℕ} [NeZero r] (g : ℕ → ℕ) (hg : ∀ t, g t * r = g (t + 1))
    (B : QAdvMRK m n (g 0) r q k c a) (G : Fin (m * n * g 0) → Bool) (hB : B.final = diagB G) :
    ∀ l, (B.dilL g hg l).final = diagB fun i =>
      G ⟨i.val / r ^ l.length, div_lt_of_mul_eq (mul_pow_of_step m n g hg l.length) i.isLt⟩
  | [] => by
    change B.final = _
    rw [hB]
    congr 1
    funext i
    simp
  | p :: l => by
    change kr (padE m n (hg l.length)) (B.dilL g hg l).final 1 = _
    rw [QAdvMRK.dilL_final_diagB g hg B G hB l, padE, kr_finCongr_diagB]
    congr 1
    funext i
    congr 2
    simp [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]

/-- The transport along an equality of work-register sizes reads the final projector only into
the final projector. -/
theorem castMR_congr [NeZero n] [NeZero c] {w₁ w₂ : ℕ} (h : w₁ = w₂)
    (A A' : QAdvMR m n w₁ q k c a) (h₁ : A.seg = A'.seg) (h₂ : A.rounds = A'.rounds)
    (h₃ : A.init = A'.init) : (castMR h A).seg = (castMR h A').seg ∧
      (castMR h A).rounds = (castMR h A').rounds ∧ (castMR h A).init = (castMR h A').init := by
  subst h
  exact ⟨h₁, h₂, h₃⟩

/-- The transport of a diagonal final test along an equality of work-register sizes. -/
theorem castMR_final_diagB [NeZero n] [NeZero c] {w₁ w₂ : ℕ} (h : w₁ = w₂)
    (A : QAdvMR m n w₁ q k c a) (G : Fin (m * n * w₁) → Bool) (hA : A.final = diagB G) :
    (castMR h A).final = diagB fun i => G (Fin.cast (by rw [h]) i) := by
  subst h
  exact hA

/-- **The single-run adversary of a diagonal final test.** The single-run adversary of `B` with
the final test `G` is the single-run adversary of `B` with the test `G` read at the index
divided by the ancillas of the rounds and of the dilation. -/
theorem QAdvMRGen.toQAdv_withFinalB [NeZero m] [NeZero n] [NeZero c]
    (B : QAdvMRGen m n w q k c a) (f : Fin c → Fin a) (G : Fin (m * n * w) → Bool) :
    (B.withFinalB G).toQAdv f = (B.toQAdv f).withFinalB fun j =>
      G ⟨j.val / c ^ k / dilDim m n w q k, div_ancW_dilDim_lt j⟩ := by
  have hnz := neZero_of_densityMatrix B.init
  obtain ⟨e₁, e₂, e₃⟩ := QAdvMRK.dilL_congr (dilW w (m * n * w * (m * n * w)))
    (dilW_succ w _) (QAdvMRK.ofGen (B.withFinalB G)) (QAdvMRK.ofGen B) rfl rfl rfl (segPos k q)
  obtain ⟨c₁, c₂, c₃⟩ := castMR_congr (dilW_dilDim m n w q k)
    ((QAdvMRK.ofGen (B.withFinalB G)).dilL (dilW w (m * n * w * (m * n * w))) (dilW_succ w _)
      (segPos k q)).toMR
    ((QAdvMRK.ofGen B).dilL (dilW w (m * n * w * (m * n * w))) (dilW_succ w _) (segPos k q)).toMR
    (QAdvMRK.toMR_seg_congr _ _ e₁) e₂ e₃
  obtain ⟨f₁, f₂⟩ := flatten_congr f k (dilate (B.withFinalB G)).toMRH (dilate B).toMRH
    (congrArg (· 0) c₁) (congrArg Fin.tail c₁) c₂ c₃
  have hF : (flatten f k (dilate (B.withFinalB G)).toMRH).final = diagB fun j =>
      G ⟨j.val / c ^ k / dilDim m n w q k, div_ancW_dilDim_lt j⟩ := by
    rw [flatten_final]
    change liftK c k (dilate (B.withFinalB G)).final = _
    rw [dilate, castMR_final_diagB _ _ _ (QAdvMRK.dilL_final_diagB _ _ _ G rfl _), liftK_diagB]
    congr 1
    funext j
    congr 2
    simp only [length_segPos, dilDim]
    rfl
  change flatten f k (dilate (B.withFinalB G)).toMRH = (flatten f k (dilate B).toMRH).withFinalB _
  generalize flatten f k (dilate (B.withFinalB G)).toMRH = X at f₁ f₂ hF
  cases X
  simp only [QAdv.withFinalB, QAdv.mk.injEq]
  exact ⟨f₁, f₂, hF⟩

/-- A multi-round chain of trace-preserving operations, rounds and oracle is trace
preserving. -/
theorem isTP_mrChainG {d : ℕ} (O : QComp d Unit) (hO : IsTP (O.branch ()))
    (f : Fin c → Fin a) : ∀ (k q₀ : ℕ) (head : Fin (q₀ + 1) → QComp d Unit)
      (tail : Fin k → Fin (q + 1) → QComp d Unit) (R : Fin k → ClassicalRound d c a),
      (∀ i, IsTP ((head i).branch ())) → (∀ j i, IsTP ((tail j i).branch ())) →
      (∀ j, IsTP ((roundU (R j) f).branch ())) →
      IsTP ((mrChainG O f k q₀ head tail R).branch ()) := by
  have hch : ∀ (q₀ : ℕ) (head : Fin (q₀ + 1) → QComp d Unit),
      (∀ i, IsTP ((head i).branch ())) → IsTP ((chainG O q₀ head).branch ()) := by
    intro q₀
    induction q₀ with
    | zero => intro head h; simpa only [chainG] using h 0
    | succ q ih =>
      intro head h X
      simp only [chainG, qbind_unit_branch]
      rw [ih (Fin.tail head) (fun i => h _), hO, h 0]
  intro k
  induction k with
  | zero => intro q₀ head tail R hh ht hr; simpa only [mrChainG] using hch q₀ head hh
  | succ k ih =>
    intro q₀ head tail R hh ht hr X
    simp only [mrChainG, qbind_unit_branch]
    rw [ih q (tail 0) (Fin.tail tail) (Fin.tail R) (ht 0) (fun j i => ht _ _) (fun j => hr _),
      hr 0, hch q₀ head hh]

/-- A classical round with its outcome discarded is trace preserving. -/
theorem isTP_roundU {d : ℕ} (R : ClassicalRound d c a) (f : Fin c → Fin a) :
    IsTP ((roundU R f).branch ()) := by
  intro X
  simp only [roundU_branch]
  have h : ∀ y, ((R.ans (f y) : Matrix (Fin d) (Fin d) ℂ) * R.P y * X *
      ((R.ans (f y) : Matrix (Fin d) (Fin d) ℂ) * R.P y)ᴴ).trace = (R.P y * X).trace := by
    intro y
    rw [conjTranspose_mul, R.P_conjTranspose]
    have e : (R.ans (f y) : Matrix (Fin d) (Fin d) ℂ) * R.P y * X * (R.P y *
        (R.ans (f y) : Matrix (Fin d) (Fin d) ℂ)ᴴ) = (R.ans (f y) : Matrix (Fin d) (Fin d) ℂ) *
        (R.P y * X * R.P y) * (R.ans (f y) : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
      simp only [Matrix.mul_assoc]
    rw [e, trace_mul_mul_conjTranspose_of_mem_unitaryGroup (R.ans (f y)).prop,
      Matrix.trace_mul_comm (R.P y * X) (R.P y), ← Matrix.mul_assoc, R.P_mul_self]
  simp only [trace_sum, h]
  rw [← trace_sum, ← Finset.sum_mul, R.P_sum, Matrix.one_mul]

/-- The two branches of a semi-classical chain with trace-preserving operations add up to the
trace of the input. -/
theorem mrChainSCG_trace_add {d : ℕ} (O : QComp d Bool)
    (hO : ∀ σ, (O.branch true σ).trace + (O.branch false σ).trace = σ.trace)
    (f : Fin c → Fin a) : ∀ (k q₀ : ℕ) (head : Fin (q₀ + 1) → QComp d Unit)
      (tail : Fin k → Fin (q + 1) → QComp d Unit) (R : Fin k → ClassicalRound d c a),
      (∀ i, IsTP ((head i).branch ())) → (∀ j i, IsTP ((tail j i).branch ())) →
      (∀ j, IsTP ((roundU (R j) f).branch ())) → ∀ σ,
      ((mrChainSCG O f k q₀ head tail R).branch true σ).trace +
        ((mrChainSCG O f k q₀ head tail R).branch false σ).trace = σ.trace := by
  have hsc : ∀ (q₀ : ℕ) (head : Fin (q₀ + 1) → QComp d Unit),
      (∀ i, IsTP ((head i).branch ())) → ∀ σ,
      ((scChainG O q₀ head).branch true σ).trace +
        ((scChainG O q₀ head).branch false σ).trace = σ.trace := by
    intro q₀
    induction q₀ with
    | zero =>
      intro head h σ
      have h0 := h 0 σ
      simp [scChainG, qbind_unit_branch, qpure_branch_apply, h0]
    | succ q ih =>
      intro head h σ
      simp [scChainG, qbind_unit_branch, qbind_bool_branch, qpure_branch_apply, trace_add]
      have i1 := ih (Fin.tail head) (fun i => h _) (O.branch true ((head 0).branch () σ))
      have i2 := ih (Fin.tail head) (fun i => h _) (O.branch false ((head 0).branch () σ))
      linear_combination i1 + i2 + hO ((head 0).branch () σ) + h 0 σ
  intro k
  induction k with
  | zero => intro q₀ head tail R hh ht hr σ; simpa only [mrChainSCG] using hsc q₀ head hh σ
  | succ k ih =>
    intro q₀ head tail R hh ht hr σ
    simp [mrChainSCG, qbind_bool_branch, qbind_unit_branch, qpure_branch_apply, trace_add]
    have ih' := fun τ => ih q (tail 0) (Fin.tail tail) (Fin.tail R) (ht 0) (fun j i => ht _ _)
      (fun j => hr _) τ
    linear_combination ih' ((roundU (R 0) f).branch () ((scChainG O q₀ head).branch true σ))
      + ih' ((roundU (R 0) f).branch () ((scChainG O q₀ head).branch false σ))
      + hr 0 ((scChainG O q₀ head).branch true σ) + hr 0 ((scChainG O q₀ head).branch false σ)
      + hsc q₀ head hh σ

end Partition

end CatCrypt.Quantum.QROM
