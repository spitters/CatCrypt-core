/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.KEMAdvGeneral

/-!
# Classical queries before a general multi-round adversary

A general multi-round QROM adversary that first makes classical queries to the oracle, keeps
the answers in its work register, and then runs an adversary chosen by the answers.

The adversaries have one segment (`k = 0`). A query at `x` starts from the basis state
`|x, 0, z₀⟩ ⊗ |0⟩`, applies the oracle, measures the register in its basis, writes the answer
`y` into an appended register `Fin n` together with the initial state of the adversary at
`y`, and runs the operations of the adversary controlled by the stored answer: each operation
measures the answer register and applies the operation of the adversary at the outcome. The final
projector is block diagonal over the answer register.

## Main definitions

* `LiftsAt e t O O'` — `O'` acts as `O` on the states `B ⊗ |t⟩⟨t|`
* `blockDiag e M` — the block-diagonal matrix `∑ t, M t ⊗ |t⟩⟨t|`
* `ancCtrl e Φ hTP` — the channel `Φ t ⊗ id` controlled by the ancilla basis state `t`
* `queryOne x B` — one classical query at `x`, then the family `B` at the answer
* `prefixW w n L` — the work register after `L` classical queries
* `classicalPrefix L x A` — classical queries at `x 0`, …, `x (L - 1)`, then `A` at the
  answers

## Main results

* `liftsAt_chainG`, `liftsAt_ancCtrl`, `liftsAt_measProj` — the oracle chain, the controlled
  channels and the block-diagonal measurement act blockwise on an answer basis state
* `oracleQ_branch_ancProj` — the oracle maps `|x, y, z⟩` to `|x, y + H x, z⟩`
* `prOutMRGen_queryOne` — `queryOne x B` accepts with the probability of `B (H x)`
* `prefixW_eq` — `prefixW w n L = w * n ^ L`
* `prOutMRGen_classicalPrefix` — `classicalPrefix L x A` accepts with the probability of
  `A (fun i => H (x i))`
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal
open Matrix CatCrypt.Quantum CatCrypt.Quantum.TensorProduct CatCrypt.Quantum.UnitaryChannel

noncomputable section

namespace CatCrypt.Quantum.QROM

/-! ## Instruments acting blockwise on an ancilla basis state -/

section LiftsAt

variable {d c d' : ℕ}

/-- `O'` acts as `O` on every state `B ⊗ |t⟩⟨t|` with the ancilla in the basis state `t`. -/
def LiftsAt {β : Type} (e : Fin (d * c) ≃ Fin d') (t : Fin c) (O : QComp d β)
    (O' : QComp d' β) : Prop :=
  ∀ b (B : Matrix (Fin d) (Fin d) ℂ),
    O'.branch b (kr e B (ancProj t)) = kr e (O.branch b B) (ancProj t)

/-- A lift on all products is a lift at every ancilla basis state. -/
theorem LiftsQ.liftsAt {β : Type} {e : Fin (d * c) ≃ Fin d'} {O : QComp d β}
    {O' : QComp d' β} (h : LiftsQ e O O') (t : Fin c) : LiftsAt e t O O' :=
  fun b B => h b B _

/-- `LiftsAt` composes along `qbind`. -/
theorem liftsAt_qbind {β γ : Type} [Finite β] {e : Fin (d * c) ≃ Fin d'} {t : Fin c}
    {I : QComp d β} {I' : QComp d' β} {g : β → QComp d γ} {g' : β → QComp d' γ}
    (hI : LiftsAt e t I I') (hg : ∀ x, LiftsAt e t (g x) (g' x)) :
    LiftsAt e t (QComp.qbind I g) (QComp.qbind I' g') := by
  have := Fintype.ofFinite β
  intro b B
  rw [qbind_branch_apply, qbind_branch_apply, tsum_fintype, tsum_fintype, kr_sum_left]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hI, hg]

/-- `LiftsAt` composes along the oracle chain. -/
theorem liftsAt_chainG {e : Fin (d * c) ≃ Fin d'} {t : Fin c} {O : QComp d Unit}
    {O' : QComp d' Unit} (hO : LiftsAt e t O O') :
    ∀ (q : ℕ) (U : Fin (q + 1) → QComp d Unit) (U' : Fin (q + 1) → QComp d' Unit),
      (∀ i, LiftsAt e t (U i) (U' i)) → LiftsAt e t (chainG O q U) (chainG O' q U')
  | 0, _, _, hU => hU 0
  | q + 1, U, U', hU =>
    liftsAt_qbind (hU 0) fun _ => liftsAt_qbind hO fun _ =>
      liftsAt_chainG hO q (Fin.tail U) (Fin.tail U') fun i => hU i.succ

/-- The block-diagonal matrix `∑ t, M t ⊗ |t⟩⟨t|`. -/
def blockDiag (e : Fin (d * c) ≃ Fin d') (M : Fin c → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d') (Fin d') ℂ :=
  ∑ t, kr e (M t) (ancProj t)

/-- A block-diagonal matrix times `B ⊗ |t⟩⟨t|` is `(M t * B) ⊗ |t⟩⟨t|`. -/
theorem blockDiag_mul_kr (e : Fin (d * c) ≃ Fin d') (M : Fin c → Matrix (Fin d) (Fin d) ℂ)
    (B : Matrix (Fin d) (Fin d) ℂ) (t : Fin c) :
    blockDiag e M * kr e B (ancProj t) = kr e (M t * B) (ancProj t) := by
  rw [blockDiag, Finset.sum_mul, Finset.sum_eq_single t]
  · rw [kr_mul, ancProj_mul_ancProj]
    simp
  · intro s _ hs
    simp [kr_mul, ancProj_mul_ancProj, hs, kr_zero_right]
  · simp

/-- `B ⊗ |t⟩⟨t|` times a block-diagonal matrix is `(B * M t) ⊗ |t⟩⟨t|`. -/
theorem kr_mul_blockDiag (e : Fin (d * c) ≃ Fin d') (M : Fin c → Matrix (Fin d) (Fin d) ℂ)
    (B : Matrix (Fin d) (Fin d) ℂ) (t : Fin c) :
    kr e B (ancProj t) * blockDiag e M = kr e (B * M t) (ancProj t) := by
  rw [blockDiag, Finset.mul_sum, Finset.sum_eq_single t]
  · rw [kr_mul, ancProj_mul_ancProj]
    simp
  · intro s _ hs
    simp [kr_mul, ancProj_mul_ancProj, Ne.symm hs, kr_zero_right]
  · simp

/-- A block-diagonal matrix of Hermitian blocks is Hermitian. -/
theorem blockDiag_conjTranspose (e : Fin (d * c) ≃ Fin d')
    (M : Fin c → Matrix (Fin d) (Fin d) ℂ) (hM : ∀ t, (M t)ᴴ = M t) :
    (blockDiag e M)ᴴ = blockDiag e M := by
  simp [blockDiag, conjTranspose_sum, kr_conjTranspose, ancProj_conjTranspose, hM]

/-- Block-diagonal matrices multiply blockwise. -/
theorem blockDiag_mul_blockDiag (e : Fin (d * c) ≃ Fin d')
    (M N : Fin c → Matrix (Fin d) (Fin d) ℂ) :
    blockDiag e M * blockDiag e N = blockDiag e fun t => M t * N t := by
  rw [show blockDiag e N = ∑ t, kr e (N t) (ancProj t) from rfl, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => blockDiag_mul_kr e M (N t) t

/-- `1 - blockDiag e M` is the block-diagonal matrix of the blocks `1 - M t`. -/
theorem one_sub_blockDiag (e : Fin (d * c) ≃ Fin d') (M : Fin c → Matrix (Fin d) (Fin d) ℂ) :
    1 - blockDiag e M = blockDiag e fun t => 1 - M t := by
  rw [show (1 : Matrix (Fin d') (Fin d') ℂ) = ∑ t, kr e 1 (ancProj t) by
    rw [← kr_sum_right, sum_ancProj, kr_one], blockDiag, blockDiag, ← Finset.sum_sub_distrib]
  simp only [kr_sub_left]

/-- The measurement of a block-diagonal projector lifts, at the ancilla basis state `t`, the
measurement of block `t`. -/
theorem liftsAt_measProj (e : Fin (d * c) ≃ Fin d') (P : Fin c → Matrix (Fin d) (Fin d) ℂ)
    (hH : ∀ t, (P t)ᴴ = P t) (hI : ∀ t, P t * P t = P t)
    (hH' : (blockDiag e P)ᴴ = blockDiag e P)
    (hI' : blockDiag e P * blockDiag e P = blockDiag e P) (t : Fin c) :
    LiftsAt e t (measProj (P t) (hH t) (hI t)) (measProj (blockDiag e P) hH' hI') := by
  intro b B
  cases b
  · rw [measProj_branch_false, measProj_branch_false, one_sub_blockDiag,
      blockDiag_conjTranspose e _ fun s => by rw [conjTranspose_sub, conjTranspose_one, hH],
      blockDiag_mul_kr, kr_mul_blockDiag, conjTranspose_sub, conjTranspose_one, hH]
  · rw [measProj_branch_true, measProj_branch_true, hH', blockDiag_mul_kr, kr_mul_blockDiag, hH]

/-- The measurement of the ancilla in its basis is a complete Kraus family. -/
theorem ancMeas_complete (e : Fin (d * c) ≃ Fin d') :
    ∑ t, (kr e 1 (ancProj t))ᴴ * kr e 1 (ancProj t) = 1 := by
  simp only [kr_conjTranspose, conjTranspose_one, ancProj_conjTranspose, kr_mul, one_mul,
    ancProj_mul_ancProj, ite_true]
  rw [← kr_sum_right, sum_ancProj, kr_one]

/-- The channel that measures the ancilla in its basis and applies `Φ t ⊗ id` at outcome `t`. -/
def ancCtrl (e : Fin (d * c) ≃ Fin d') (Φ : Fin c → CPComp d Unit)
    (hTP : ∀ t, IsTP ((Φ t).toQComp.branch ())) : CPComp d' Unit :=
  (CPComp.ofKraus (fun t => kr e 1 (ancProj t)) (ancMeas_complete e)).qbind fun t =>
    liftCh e (Φ t) (hTP t)

/-- A complete Kraus measurement followed by trace-preserving channels is trace preserving. -/
theorem isTP_ofKraus_qbind {D : ℕ} {α : Type} [Fintype α] (K : α → Matrix (Fin D) (Fin D) ℂ)
    (h : ∑ a, (K a)ᴴ * K a = 1) (f : α → CPComp D Unit)
    (hf : ∀ a, IsTP ((f a).toQComp.branch ())) :
    IsTP (((CPComp.ofKraus K h).qbind f).toQComp.branch ()) := fun ρ => by
  rw [CPComp.toQComp_qbind, qbind_branch_apply, tsum_fintype, trace_sum]
  rw [Finset.sum_congr rfl fun a _ => hf a _]
  simp_rw [CPComp.toQComp_ofKraus, QComp.ofKraus_branch, trace_mul_cycle _ ρ]
  rw [← trace_sum, ← Finset.sum_mul, h, one_mul]

/-- The ancilla-controlled channel is trace preserving. -/
theorem isTP_ancCtrl (e : Fin (d * c) ≃ Fin d') (Φ : Fin c → CPComp d Unit)
    (hTP : ∀ t, IsTP ((Φ t).toQComp.branch ())) :
    IsTP ((ancCtrl e Φ hTP).toQComp.branch ()) :=
  isTP_ofKraus_qbind _ _ _ fun t => isTP_liftCh e (Φ t) (hTP t)

/-- At the ancilla basis state `t` the controlled channel acts as `Φ t`. -/
theorem liftsAt_ancCtrl (e : Fin (d * c) ≃ Fin d') (Φ : Fin c → CPComp d Unit)
    (hTP : ∀ t, IsTP ((Φ t).toQComp.branch ())) (t : Fin c) :
    LiftsAt e t (Φ t).toQComp (ancCtrl e Φ hTP).toQComp := by
  intro u B
  rw [ancCtrl, CPComp.toQComp_qbind, qbind_branch_apply, tsum_fintype, Finset.sum_eq_single t]
  · rw [CPComp.toQComp_ofKraus, QComp.ofKraus_branch, kr_conjTranspose, kr_mul, kr_mul,
      conjTranspose_one, ancProj_conjTranspose, ancProj_mul_ancProj]
    simp only [↓reduceIte, ancProj_mul_ancProj, one_mul, mul_one]
    exact liftsQ_liftCh e (Φ t) (hTP t) u B _
  · intro s _ hs
    simp [CPComp.toQComp_ofKraus, QComp.ofKraus_branch, kr_conjTranspose, kr_mul,
      ancProj_mul_ancProj, hs, kr_zero_right]
  · simp

/-- The density matrix `ρ ⊗ |t⟩⟨t|`. -/
def krDensity (e : Fin (d * c) ≃ Fin d') (ρ : DensityMatrix d) (t : Fin c) :
    DensityMatrix d' where
  val := kr e ρ.val (ancProj t)
  psd := kr_posSemidef _ ρ.psd (ancProj_posSemidef t)
  tr_one := by rw [trace_kr, ρ.tr_one, trace_ancProj, one_mul]

end LiftsAt

/-! ## The oracle on basis states -/

section OracleBasis

variable {m n w : ℕ} [NeZero n]

/-- The oracle maps the basis state `|x, y, z⟩` to `|x, y + H x, z⟩`. -/
theorem oracleQ_branch_ancProj (H : Fin m → Fin n) (x : Fin m) (y : Fin n) (z : Fin w) :
    (oracleQ m n w H).branch () (ancProj (oracleIndex m n w ((x, y), z))) =
      ancProj (oracleIndex m n w ((x, y + H x), z)) := by
  rw [oracleQ, unitaryChannel_branch_apply, oracleU_eq_permUnitary, ancProj,
    permUnitary_conj_diagonal, ancProj]
  congr 1
  funext k
  simp only [Pi.single_apply, Equiv.symm_apply_eq, oraclePerm_apply]

end OracleBasis

/-! ## Helpers for trace-preserving steps and chains -/

section Steps

variable {d : ℕ}

/-- A register carrying a density matrix has positive dimension. -/
theorem pos_of_densityMatrix (ρ : DensityMatrix d) : 0 < d :=
  Nat.pos_of_ne_zero fun h => by
    subst h
    simpa [Matrix.trace] using ρ.tr_one

/-- The density matrix `|β⟩⟨β|` of a basis state. -/
def ancDensity (β : Fin d) : DensityMatrix d where
  val := ancProj β
  psd := ancProj_posSemidef β
  tr_one := trace_ancProj β

/-- The preparation channel is trace preserving. -/
theorem isTP_prep (σ : DensityMatrix d) : IsTP ((CPComp.prep σ).toQComp.branch ()) := fun ρ => by
  rw [CPComp.toQComp_prep]
  change (prepMap σ.val ρ).trace = _
  rw [prepMap_apply, trace_smul, σ.tr_one, smul_eq_mul, mul_one]

/-- The identity step is trace preserving. -/
theorem isTP_qpure_unit : IsTP ((CPComp.qpure (d := d) ()).toQComp.branch ()) := fun ρ => by
  simp [CPComp.toQComp_qpure, qpure_branch_apply]

/-- Two trace-preserving steps in sequence are trace preserving. -/
theorem isTP_qbind_unit {X : CPComp d Unit} {Y : Unit → CPComp d Unit}
    (hX : IsTP (X.toQComp.branch ())) (hY : ∀ u, IsTP ((Y u).toQComp.branch ())) :
    IsTP ((X.qbind Y).toQComp.branch ()) := fun ρ => by
  rw [CPComp.toQComp_qbind, qbind_unit_branch, hY, hX]

/-- An oracle chain whose first step `V` agrees at `ρ` with the step `V₀` at `ρ'`. -/
theorem chainG_cons_branch (O : QComp d Unit) (q : ℕ) (V V₀ : QComp d Unit)
    (Vt : Fin q → QComp d Unit) (ρ ρ' : Matrix (Fin d) (Fin d) ℂ)
    (h : V.branch () ρ = V₀.branch () ρ') :
    (chainG O q (Fin.cons V Vt)).branch () ρ = (chainG O q (Fin.cons V₀ Vt)).branch () ρ' := by
  cases q with
  | zero => simpa [chainG] using h
  | succ q => simp only [chainG, qbind_unit_branch, Fin.cons_zero, Fin.tail_cons, h]

end Steps

/-! ## One classical query -/

section OneQuery

variable {m n W Q c a : ℕ} [NeZero n]

/-- The register equivalence `Fin (m * n * W * n) ≃ Fin (m * n * (W * n))` that appends the
answer register `Fin n` to the work register. -/
abbrev queryE (m n W : ℕ) : Fin (m * n * W * n) ≃ Fin (m * n * (W * n)) := padE m n rfl

/-- The value coordinate `y` of the basis index of `|x, y, z⟩`. -/
def queryAns (β : Fin (m * n * W)) : Fin n := ((oracleIndex m n W).symm β).1.2

omit [NeZero n] in
/-- The value coordinate of `|x, y, z⟩` is `y`. -/
@[simp]
theorem queryAns_oracleIndex (x : Fin m) (y : Fin n) (z : Fin W) :
    queryAns (oracleIndex m n W ((x, y), z)) = y := by
  simp [queryAns]

/-- A basis element of the work register of a family of adversaries. -/
def queryWork (B : Fin n → QAdvMRGen m n W Q 0 c a) : Fin W :=
  ⟨0, Nat.pos_of_ne_zero fun h => by
    have := pos_of_densityMatrix (B 0).init
    simp [h] at this⟩

omit [NeZero n] in
/-- The measurement of the whole register in its basis is a complete Kraus family. -/
theorem queryMeas_complete :
    ∑ p : Fin (m * n * W) × Fin n,
      (kr (queryE m n W) (ancProj p.1) (ancProj p.2))ᴴ * kr (queryE m n W) (ancProj p.1)
        (ancProj p.2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [kr_conjTranspose, ancProj_conjTranspose, kr_mul, ancProj_mul_ancProj, ↓reduceIte]
  simp_rw [← kr_sum_right, sum_ancProj, ← kr_sum_left, sum_ancProj, kr_one]

/-- The step after the query: measure the register in its basis, read the answer `y`, prepare
`init (B y) ⊗ |y⟩⟨y|`, then apply the first operation of `B` controlled by the answer. -/
def queryRead (B : Fin n → QAdvMRGen m n W Q 0 c a) : CPComp (m * n * (W * n)) Unit :=
  (CPComp.ofKraus (fun p : Fin (m * n * W) × Fin n =>
      kr (queryE m n W) (ancProj p.1) (ancProj p.2)) queryMeas_complete).qbind fun p =>
    (CPComp.prep (krDensity (queryE m n W) (B (queryAns p.1)).init (queryAns p.1))).qbind
      fun _ => ancCtrl (queryE m n W) (fun t => (B t).seg 0 0) fun t => (B t).seg_tp 0 0

/-- The local operations of `queryOne x B`: the identity, the oracle query, `queryRead B`, and
then the operations of `B` controlled by the stored answer. -/
def querySeg (B : Fin n → QAdvMRGen m n W Q 0 c a) :
    Fin (Q + 1 + 1) → CPComp (m * n * (W * n)) Unit :=
  Fin.cons (CPComp.qpure ()) (Fin.cons (queryRead B) fun l =>
    ancCtrl (queryE m n W) (fun t => (B t).seg 0 l.succ) fun t => (B t).seg_tp 0 l.succ)

omit [NeZero n] in
/-- Every local operation of `queryOne x B` is trace preserving. -/
theorem isTP_querySeg (B : Fin n → QAdvMRGen m n W Q 0 c a) (i : Fin (Q + 1 + 1)) :
    IsTP ((querySeg B i).toQComp.branch ()) := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
  · exact isTP_qpure_unit
  · exact isTP_ofKraus_qbind _ _ _ fun p =>
      isTP_qbind_unit (isTP_prep _) fun _ => isTP_ancCtrl _ _ _
  · exact isTP_ancCtrl _ _ _

/-- One classical query at `x` before a family `B` of adversaries indexed by the answer: the
adversary starts in `|x, 0, z₀⟩ ⊗ |0⟩`, queries the oracle, stores the answer `y` in the
appended register `Fin n`, prepares the initial state of `B y` and runs `B` controlled by the
stored answer. The final projector is the block-diagonal `∑ t, final (B t) ⊗ |t⟩⟨t|`. -/
def queryOne (x : Fin m) (B : Fin n → QAdvMRGen m n W Q 0 c a) :
    QAdvMRGen m n (W * n) (Q + 1) 0 c a where
  seg _ := querySeg B
  seg_tp _ := isTP_querySeg B
  rounds := Fin.elim0
  init := krDensity (queryE m n W) (ancDensity (oracleIndex m n W ((x, 0), queryWork B))) 0
  final := blockDiag (queryE m n W) fun t => (B t).final
  final_conjTranspose := blockDiag_conjTranspose _ _ fun t => (B t).final_conjTranspose
  final_mul_self := by
    rw [blockDiag_mul_blockDiag]
    simp only [QAdvMRGen.final_mul_self]

/-- After the query, `queryRead B` turns the basis state `|x, y, z⟩ ⊗ |0⟩` into the controlled
first operation of `B` on `init (B y) ⊗ |y⟩⟨y|`. -/
theorem queryRead_branch (B : Fin n → QAdvMRGen m n W Q 0 c a) (x : Fin m) (y : Fin n)
    (z : Fin W) :
    (queryRead B).toQComp.branch ()
        (kr (queryE m n W) (ancProj (oracleIndex m n W ((x, y), z))) (ancProj 0)) =
      (ancCtrl (queryE m n W) (fun t => (B t).seg 0 0) fun t => (B t).seg_tp 0 0).toQComp.branch
        () (kr (queryE m n W) (B y).init.val (ancProj y)) := by
  rw [queryRead, CPComp.toQComp_qbind, qbind_branch_apply, tsum_fintype,
    Finset.sum_eq_single (oracleIndex m n W ((x, y), z), 0)]
  · rw [CPComp.toQComp_ofKraus, QComp.ofKraus_branch, kr_conjTranspose, ancProj_conjTranspose,
      ancProj_conjTranspose, kr_mul, kr_mul]
    simp only [ancProj_mul_ancProj, ↓reduceIte]
    rw [CPComp.toQComp_qbind, qbind_unit_branch, CPComp.toQComp_prep]
    change (ancCtrl _ _ _).toQComp.branch () (prepMap _ _) = _
    rw [prepMap_apply, trace_kr, trace_ancProj, trace_ancProj, one_mul, one_smul,
      queryAns_oracleIndex]
    rfl
  · intro p _ hp
    have hz : kr (queryE m n W) (ancProj p.1) (ancProj p.2) *
        kr (queryE m n W) (ancProj (oracleIndex m n W ((x, y), z))) (ancProj 0) *
          (kr (queryE m n W) (ancProj p.1) (ancProj p.2))ᴴ = 0 := by
      rw [kr_conjTranspose, ancProj_conjTranspose, ancProj_conjTranspose, kr_mul, kr_mul]
      simp only [ancProj_mul_ancProj]
      split_ifs <;> simp_all [kr_zero_left, kr_zero_right, Prod.ext_iff]
    rw [CPComp.toQComp_ofKraus, QComp.ofKraus_branch, hz, map_zero]
  · simp

/-- The run of `queryOne x B` at `H` is the run of `B (H x)` tensored with `|H x⟩⟨H x|`. -/
theorem runMRGen_queryOne_branch (x : Fin m) (B : Fin n → QAdvMRGen m n W Q 0 c a)
    (H : Fin m → Fin n) (f : Fin c → Fin a) (b : Bool) :
    (runMRGen (queryOne x B) H f).branch b (queryOne x B).init.val =
      kr (queryE m n W) ((runMRGen (B (H x)) H f).branch b (B (H x)).init.val)
        (ancProj (H x)) := by
  have hOU : oracleU m n (W * n) H = liftU (ancE m n W n) (oracleU m n W H) :=
    Subtype.ext (oracleU_lift H)
  have hO : LiftsQ (queryE m n W) (oracleQ m n W H) (oracleQ m n (W * n) H) := by
    rw [oracleQ, oracleQ, hOU]
    exact liftsQ_unitaryChannel _ _
  have hchain : LiftsAt (queryE m n W) (H x)
      (chainG (oracleQ m n W H) Q fun i => ((B (H x)).seg 0 i).toQComp)
      (chainG (oracleQ m n (W * n) H) Q fun i =>
        (ancCtrl (queryE m n W) (fun t => (B t).seg 0 i) fun t => (B t).seg_tp 0 i).toQComp) :=
    liftsAt_chainG (hO.liftsAt (H x)) Q _ _ fun i => liftsAt_ancCtrl _ _ _ (H x)
  have hmeas : LiftsAt (queryE m n W) (H x) (B (H x)).measure (queryOne x B).measure :=
    liftsAt_measProj _ (fun t => (B t).final) (fun t => (B t).final_conjTranspose)
      (fun t => (B t).final_mul_self) _ _ (H x)
  have hstart : (oracleQ m n (W * n) H).branch ()
      ((querySeg B 0).toQComp.branch () (queryOne x B).init.val) =
        kr (queryE m n W) (ancProj (oracleIndex m n W ((x, H x), queryWork B))) (ancProj 0) := by
    simp only [querySeg, Fin.cons_zero, CPComp.toQComp_qpure, qpure_branch_apply, ↓reduceIte]
    rw [show (queryOne x B).init.val = kr _ _ _ from rfl, hO]
    simp only [ancDensity, oracleQ_branch_ancProj, zero_add]
  have htail : Fin.tail (fun i => (querySeg B i).toQComp) =
      Fin.cons (queryRead B).toQComp fun l : Fin Q =>
        (ancCtrl (queryE m n W) (fun t => (B t).seg 0 l.succ) fun t =>
          (B t).seg_tp 0 l.succ).toQComp := by
    funext i
    cases i using Fin.cases <;> rfl
  have hcons : (Fin.cons (ancCtrl (queryE m n W) (fun t => (B t).seg 0 0) fun t =>
        (B t).seg_tp 0 0).toQComp fun l : Fin Q =>
          (ancCtrl (queryE m n W) (fun t => (B t).seg 0 l.succ) fun t =>
            (B t).seg_tp 0 l.succ).toQComp) =
      fun i => (ancCtrl (queryE m n W) (fun t => (B t).seg 0 i) fun t =>
        (B t).seg_tp 0 i).toQComp := by
    funext i
    cases i using Fin.cases <;> rfl
  change (QComp.qbind (chainG (oracleQ m n (W * n) H) (Q + 1) fun i => (querySeg B i).toQComp)
      fun _ => (queryOne x B).measure).branch b _ =
    kr _ ((QComp.qbind (chainG (oracleQ m n W H) Q fun i => ((B (H x)).seg 0 i).toQComp)
      fun _ => (B (H x)).measure).branch b _) _
  rw [qbind_unit_branch, qbind_unit_branch, ← hmeas, ← hchain]
  congr 1
  rw [chainG, qbind_unit_branch, qbind_unit_branch, hstart]
  rw [htail, chainG_cons_branch _ Q _ _ _ _ _ (queryRead_branch B x (H x) (queryWork B)), hcons]

/-- The acceptance probability of `queryOne x B` at `H` is that of `B (H x)`. -/
theorem prOutMRGen_queryOne (x : Fin m) (B : Fin n → QAdvMRGen m n W Q 0 c a)
    (H : Fin m → Fin n) (f : Fin c → Fin a) :
    prOutMRGen (queryOne x B) H f = prOutMRGen (B (H x)) H f := by
  unfold prOutMRGen prTrue_Q
  rw [runMRGen_queryOne_branch, trace_kr, trace_ancProj, mul_one]

end OneQuery

/-! ## Classical queries at a family of inputs -/

section Prefix

variable {m n w q c a : ℕ} [NeZero n]

/-- The work register after `L` classical queries: `w` followed by `L` answer registers
`Fin n`. -/
def prefixW (w n : ℕ) : ℕ → ℕ
  | 0 => w
  | L + 1 => prefixW w n L * n

/-- The work register after `L` classical queries has dimension `w * n ^ L`. -/
theorem prefixW_eq (w n L : ℕ) : prefixW w n L = w * n ^ L := by
  induction L with
  | zero => simp [prefixW]
  | succ L ih => rw [prefixW, ih, pow_succ, mul_assoc]

/-- The classical-prefix transformer: classical queries at `x 0`, …, `x (L - 1)` (in this order),
with the answers stored in `L` appended answer registers, followed by the adversary `A t` at the
stored answers `t`. Each segment has `L` more queries than `A t`. -/
def classicalPrefix :
    (L : ℕ) → (Fin L → Fin m) → ((Fin L → Fin n) → QAdvMRGen m n w q 0 c a) →
      QAdvMRGen m n (prefixW w n L) (q + L) 0 c a
  | 0, _, A => A Fin.elim0
  | L + 1, x, A =>
    queryOne (x 0) fun y => classicalPrefix L (Fin.tail x) fun t => A (Fin.cons y t)

/-- Acceptance of the classical prefix: at every oracle `H`, the transformed adversary accepts
with the probability of `A` at the answers `fun i => H (x i)`. -/
theorem prOutMRGen_classicalPrefix (L : ℕ) (x : Fin L → Fin m)
    (A : (Fin L → Fin n) → QAdvMRGen m n w q 0 c a) (H : Fin m → Fin n) (f : Fin c → Fin a) :
    prOutMRGen (classicalPrefix L x A) H f = prOutMRGen (A fun i => H (x i)) H f := by
  induction L with
  | zero =>
    rw [classicalPrefix]
    congr 2
    exact Subsingleton.elim _ _
  | succ L ih =>
    refine (prOutMRGen_queryOne (x 0)
      (fun y => classicalPrefix L (Fin.tail x) fun t => A (Fin.cons y t)) H f).trans ?_
    refine (ih _ _).trans ?_
    congr 2
    funext i
    cases i using Fin.cases <;> rfl

end Prefix

/-! ## Transport of a general adversary along equal dimensions -/

section Cast

variable {m n W W' Q Q' k c a : ℕ}

/-- A general multi-round adversary read at an equal work dimension and an equal query count. -/
def castGen (hW : W = W') (hQ : Q = Q') (A : QAdvMRGen m n W Q k c a) :
    QAdvMRGen m n W' Q' k c a :=
  hQ ▸ hW ▸ A

/-- Transport keeps the acceptance probability. -/
@[simp]
theorem prOutMRGen_castGen [NeZero n] (hW : W = W') (hQ : Q = Q') (A : QAdvMRGen m n W Q k c a)
    (H : Fin m → Fin n) (f : Fin c → Fin a) :
    prOutMRGen (castGen hW hQ A) H f = prOutMRGen A H f := by
  subst hW hQ
  rfl

/-- Transport of two adversaries with the same initial state gives the same initial state. -/
theorem castGen_init_congr (hW : W = W') (hQ : Q = Q') {A A' : QAdvMRGen m n W Q k c a}
    (h : A.init = A'.init) : (castGen hW hQ A).init = (castGen hW hQ A').init := by
  subst hW hQ
  exact h

/-- Transport along `W * D = W'` turns a final projector `X ⊗ Y` along `padE m n rfl` into
`X ⊗ Y` along `padE m n hW`. -/
theorem castGen_final_kr {D : ℕ} (hW : W * D = W') (hQ : Q = Q')
    (A : QAdvMRGen m n (W * D) Q k c a) (X : Matrix (Fin (m * n * W)) (Fin (m * n * W)) ℂ)
    (Y : Matrix (Fin D) (Fin D) ℂ) (hA : A.final = kr (padE m n rfl) X Y) :
    (castGen hW hQ A).final = kr (padE m n hW) X Y := by
  subst hW hQ
  exact hA

/-- The final projector of a transport does not depend on the transport of the query count. -/
theorem castGen_final_q (hW : W = W') (hQ : Q = Q') (A : QAdvMRGen m n W Q k c a) :
    (castGen hW hQ A).final = (castGen hW rfl A).final := by
  subst hQ
  rfl

end Cast

/-! ## The final projector of the classical prefix -/

section PrefixFinal

variable {M n w q c a : ℕ} [NeZero n]

omit [NeZero n] in
/-- A block-diagonal matrix with equal blocks `P` is `P ⊗ 1`. -/
theorem blockDiag_const {d c' d' : ℕ} (e : Fin (d * c') ≃ Fin d')
    (P : Matrix (Fin d) (Fin d) ℂ) : blockDiag e (fun _ => P) = kr e P 1 := by
  rw [blockDiag, ← kr_sum_right, sum_ancProj]

omit [NeZero n] in
/-- The work register after `L` classical queries on a work register `2 * w`. -/
theorem prefixW_two_mul (w n L : ℕ) : prefixW (2 * w) n L = 2 * prefixW w n L := by
  rw [prefixW_eq, prefixW_eq, Nat.mul_assoc]

/-- One classical query before a family whose final projectors are `winBitProj` has, read at
the work register `2 * (W * n)`, the final projector `winBitProj`. -/
theorem queryOne_final_winBitProj {W₀ W Q : ℕ} (hW : W₀ = 2 * W) (h : W₀ * n = 2 * (W * n))
    (x : Fin M) (B : Fin n → QAdvMRGen M n W₀ Q 0 c a)
    (hB : ∀ y, (castGen hW rfl (B y)).final = winBitProj M n W) :
    (castGen h rfl (queryOne x B)).final = winBitProj M n (W * n) := by
  subst hW
  rw [winBitProj_pad M n W n h]
  refine castGen_final_kr h rfl _ _ _ ?_
  change blockDiag _ (fun t => (B t).final) = _
  rw [show (fun t => (B t).final) = fun _ => winBitProj M n W from funext fun y => hB y]
  exact blockDiag_const _ _

/-- **The final projector of the classical prefix.** When every adversary of the family has the
final projector `winBitProj M n w`, the classical prefix, read at the work register
`2 * prefixW w n L`, has the final projector `winBitProj M n (prefixW w n L)`. -/
theorem classicalPrefix_final_winBitProj (L : ℕ) (x : Fin L → Fin M)
    (A : (Fin L → Fin n) → QAdvMRGen M n (2 * w) q 0 c a)
    (hA : ∀ t, (A t).final = winBitProj M n w) :
    (castGen (prefixW_two_mul w n L) rfl (classicalPrefix L x A)).final =
      winBitProj M n (prefixW w n L) := by
  induction L with
  | zero => exact hA _
  | succ L ih =>
    have key := queryOne_final_winBitProj (W₀ := prefixW (2 * w) n L) (W := prefixW w n L)
      (prefixW_two_mul w n L) (prefixW_two_mul w n (L + 1)) (x 0)
      (fun y => classicalPrefix L (Fin.tail x) fun t => A (Fin.cons y t))
      fun y => ih (Fin.tail x) _ fun t => hA _
    exact key

/-- The initial state of one classical query does not depend on the family after it. -/
theorem queryOne_init_congr {W Q : ℕ} (x : Fin M) (B B' : Fin n → QAdvMRGen M n W Q 0 c a) :
    (queryOne x B).init = (queryOne x B').init := by
  have h : queryWork B = queryWork B' := Fin.ext rfl
  simp only [queryOne, h]

/-- The initial state of the classical prefix depends on the family only through the initial
state of its adversaries when no query is made. -/
theorem classicalPrefix_init_congr (L : ℕ) (x : Fin L → Fin M)
    {A A' : (Fin L → Fin n) → QAdvMRGen M n w q 0 c a} (h : ∀ t, (A t).init = (A' t).init) :
    (classicalPrefix L x A).init = (classicalPrefix L x A').init := by
  cases L with
  | zero => exact h _
  | succ L =>
    rw [classicalPrefix, classicalPrefix]
    exact queryOne_init_congr _ _ _

end PrefixFinal

end CatCrypt.Quantum.QROM
