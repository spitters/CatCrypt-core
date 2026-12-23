/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.FiatShamir
public import CatCryptCore.Quantum.QROM.FiatShamirSigma
public import CatCryptCore.Quantum.QROM.SigGame
public import CatCryptCore.Quantum.QROM.FSAborts
public import CatCryptCore.Quantum.QROM.QOwcpaAuxMeasured
public import CatCryptCore.ForMathlib.ENNRealAverage

/-!
# Prefix unitaries of oracle chains and their commutation with readings

Generic lemmas on the prefix of a quantum-oracle chain with a unitary oracle, which give the
state of an adversary after a number of queries:

* `preChainU` is the unitary of the prefix `preChain` with a unitary oracle, with its
  agreement with `preChain` (`preChain_unitaryChannel`, `preChain_eq_oracleChain`) and its
  behaviour under post-multiplication, lifting, sandwiching and routing (`preChainU_postU`,
  `preChainU_liftU`, `preChainU_sandwich`, `preChainU_routeQuery_kr`);
* traces against diagonal projectors (`trace_diagB_mul`, `trace_measProj_true`,
  `trace_diagB_mul_permUnitary_conj`, `trace_diagB_mul_kr_re_nonpos`,
  `permUnitary_mul_diagB_comm`) and the index lemmas of the register layout
  (`wPart_oracleIndex`, `xPart_ancRegIdx`, `wPart_ancRegIdx_fst`);
* `liftEx` and `CommExpl`: the reading of a work register through ancillas and commutation
  of a matrix with the readings of the slots below an index, with `mergeChain_prop`,
  `MRHFixed`, `mrhFixed_peel` and `flatten_commExpl` for the flattening of a multi-round
  adversary;
* `prTrue_preChain_toQAdv`: a diagonal test after the prefix of the flattened run.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal
open Matrix CatCrypt.Quantum CatCrypt.Quantum.TensorProduct CatCrypt.Quantum.UnitaryChannel

noncomputable section

namespace CatCrypt.Quantum.QROM

variable {d : ℕ}

/-- The trace against a diagonal projector is the sum of the selected diagonal entries. -/
theorem trace_diagB_mul (g : Fin d → Bool) (σ : Matrix (Fin d) (Fin d) ℂ) :
    (diagB g * σ).trace = ∑ k, if g k then σ k k else 0 := by
  simp only [diagB, Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

/-- The trace of the accepting branch of a two-outcome projective measurement. -/
theorem trace_measProj_true (P : Matrix (Fin d) (Fin d) ℂ) (hH : Pᴴ = P) (hI : P * P = P)
    (σ : Matrix (Fin d) (Fin d) ℂ) :
    ((measProj P hH hI).branch true σ).trace = (P * σ).trace := by
  rw [measProj_branch_true, hH, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hI]

variable {m n w q : ℕ}

/-- The work register of an oracle index is its last coordinate. -/
theorem wPart_oracleIndex {w : ℕ} (t : (Fin m × Fin n) × Fin w) :
    wPart (oracleIndex m n w t) = t.2 := by
  simp [wPart, oracleIndex]

/-- The unitary of the prefix `preChain` with the unitary oracle `g`: `U_j g ⋯ g U_0`, or
`U_q g ⋯ g U_0` when `j ≥ q`. -/
def preChainU (g : Matrix.unitaryGroup (Fin d) ℂ) :
    (j q : ℕ) → (Fin (q + 1) → Matrix.unitaryGroup (Fin d) ℂ) → Matrix.unitaryGroup (Fin d) ℂ
  | 0, _, U => U 0
  | _ + 1, 0, U => U 0
  | j + 1, q + 1, U => preChainU g j q (Fin.tail U) * g * U 0

/-- The prefix of a chain with a unitary oracle is the unitary channel of `preChainU`. -/
theorem preChain_unitaryChannel (g : Matrix.unitaryGroup (Fin d) ℂ) :
    ∀ (j q : ℕ) (U : Fin (q + 1) → Matrix.unitaryGroup (Fin d) ℂ),
      preChain (unitaryChannel g) j q U = unitaryChannel (preChainU g j q U)
  | 0, _, _ => rfl
  | _ + 1, 0, _ => rfl
  | j + 1, q + 1, U => by
    simp only [preChain, preChainU, preChain_unitaryChannel g j q (Fin.tail U),
      unitaryChannel_compose]

/-- Applying `P` after the last unitary multiplies the prefix by `P` at the slots `j ≥ q`. -/
theorem preChainU_postU (g P : Matrix.unitaryGroup (Fin d) ℂ) :
    ∀ (j q : ℕ) (U : Fin (q + 1) → Matrix.unitaryGroup (Fin d) ℂ),
      (preChainU g j q (postU P U) : Matrix (Fin d) (Fin d) ℂ) =
        (if q ≤ j then (P : Matrix (Fin d) (Fin d) ℂ) else 1) * preChainU g j q U
  | 0, 0, U => by simp [preChainU, postU]
  | 0, q + 1, U => by simp [preChainU, postU]
  | j + 1, 0, U => by simp [preChainU, postU]
  | j + 1, q + 1, U => by
    have ht : Fin.tail (postU P U) = postU P (Fin.tail U) :=
      funext fun i => by simp [Fin.tail, postU]
    have h0 : postU P U 0 = U 0 := by simp [postU]
    simp only [preChainU, ht, h0, Submonoid.coe_mul, preChainU_postU g P j q (Fin.tail U)]
    simp [Matrix.mul_assoc]

/-- The prefix of lifted unitaries with a lifted oracle is the lift of the prefix. -/
theorem preChainU_liftU {c d' : ℕ} (e : Fin (d * c) ≃ Fin d')
    (g : Matrix.unitaryGroup (Fin d) ℂ) (g' : Matrix.unitaryGroup (Fin d') ℂ)
    (hg : (g' : Matrix (Fin d') (Fin d') ℂ) = kr e g 1) :
    ∀ (j q : ℕ) (U : Fin (q + 1) → Matrix.unitaryGroup (Fin d) ℂ),
      (preChainU g' j q (liftU e ∘ U) : Matrix (Fin d') (Fin d') ℂ) =
        kr e (preChainU g j q U) 1
  | 0, _, _ => rfl
  | _ + 1, 0, _ => rfl
  | j + 1, q + 1, U => by
    simp only [preChainU, Submonoid.coe_mul,
      show Fin.tail (liftU e ∘ U) = liftU e ∘ Fin.tail U from rfl,
      preChainU_liftU e g g' hg j q (Fin.tail U), hg, Function.comp_apply, liftU_val, kr_mul,
      mul_one]

/-- The prefix of the unitaries `A U_i B` is `A` times the prefix of `U` with the oracle
`B g A`, times `B`. -/
theorem preChainU_sandwich (g g' : Matrix.unitaryGroup (Fin d) ℂ)
    (A B : Matrix (Fin d) (Fin d) ℂ) (hg : (g' : Matrix (Fin d) (Fin d) ℂ) = B * g * A) :
    ∀ (j q : ℕ) (U V : Fin (q + 1) → Matrix.unitaryGroup (Fin d) ℂ),
      (∀ i, (V i : Matrix (Fin d) (Fin d) ℂ) = A * U i * B) →
        (preChainU g j q V : Matrix (Fin d) (Fin d) ℂ) = A * preChainU g' j q U * B
  | 0, _, _, _, h => h 0
  | _ + 1, 0, _, _, h => h 0
  | j + 1, q + 1, U, V, h => by
    have ih := preChainU_sandwich g g' A B hg j q (Fin.tail U) (Fin.tail V) fun i => h i.succ
    simp only [preChainU, Submonoid.coe_mul, ih, h 0, hg, Matrix.mul_assoc]


/-- The prefix of routed queries on a state with the router ancilla in `routeAncState` is the
prefix with queries to the programmed oracle. -/
theorem preChainU_routeQuery_kr [NeZero m] [NeZero n] (p : Fin m → Option (Fin n))
    (H : Fin m → Fin n) :
    ∀ (j q : ℕ) (U : Fin (q + 1) → Matrix.unitaryGroup (Fin (m * n * w)) ℂ)
      (X : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ),
      (preChainU (permUnitary (routeQuery (w := w) p H)) j q
          (liftU (ancE m n w (2 * (m * n))) ∘ U) : Matrix _ _ ℂ) *
          kr (ancE m n w (2 * (m * n))) X (routeAncState m n) =
        kr (ancE m n w (2 * (m * n)))
          ((preChainU (oracleU m n w (progOracle p H)) j q U : Matrix _ _ ℂ) * X)
          (routeAncState m n)
  | 0, _, U, X => by simp only [preChainU, Function.comp_apply, liftU_val, kr_mul, one_mul]
  | _ + 1, 0, U, X => by simp only [preChainU, Function.comp_apply, liftU_val, kr_mul, one_mul]
  | j + 1, q + 1, U, X => by
    have ih := preChainU_routeQuery_kr p H j q (Fin.tail U)
    simp only [preChainU, Submonoid.coe_mul]
    rw [show Fin.tail (liftU (ancE m n w (2 * (m * n))) ∘ U) =
      liftU (ancE m n w (2 * (m * n))) ∘ Fin.tail U from rfl]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Function.comp_apply, liftU_val, kr_mul, one_mul,
      routeQuery_mul_kr, ih, oracleU_eq_permUnitary]
    simp only [Matrix.mul_assoc]

/-- The test of a diagonal projector after the prefix of the run with the oracle `H`, as the
trace against the state conjugated by `preChainU`. -/
theorem prTrue_preChain_measProj [NeZero n] (A : QAdv m n w q) (H : Fin m → Fin n) (j : ℕ)
    (g : Fin (m * n * w) → Bool) :
    prTrue_Q (QComp.qbind (preChain (oracleQ m n w H) j q A.U) fun _ =>
        measProj (diagB g) (diagB_conjTranspose _) (diagB_mul_self _)) A.init =
      ENNReal.ofReal (diagB g * ((preChainU (oracleU m n w H) j q A.U : Matrix _ _ ℂ) *
        A.init.val * (preChainU (oracleU m n w H) j q A.U : Matrix _ _ ℂ)ᴴ)).trace.re := by
  unfold prTrue_Q oracleQ
  rw [preChain_unitaryChannel, QROM.qbind_branch_apply, tsum_fintype, Fintype.sum_unique,
    trace_measProj_true, unitaryChannel_branch_apply]

/-- The trace against a diagonal projector of a state conjugated by a permutation unitary is
the trace against the projector read through the permutation. -/
theorem trace_diagB_mul_permUnitary_conj (σ : Equiv.Perm (Fin d)) (g : Fin d → Bool)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    (diagB g * ((permUnitary σ : Matrix (Fin d) (Fin d) ℂ) * M *
      (permUnitary σ : Matrix (Fin d) (Fin d) ℂ)ᴴ)).trace = (diagB (g ∘ σ) * M).trace := by
  rw [permUnitary_conj, trace_diagB_mul, trace_diagB_mul]
  exact Fintype.sum_equiv σ.symm _ _ fun k => by simp

/-- A state `kr e σ τ` has no weight on a diagonal test `g` when `σ` has none on `f` and
`g` implies `f` on the support of the diagonal of `τ`. -/
theorem trace_diagB_mul_kr_re_nonpos {c d' : ℕ} (e : Fin (d * c) ≃ Fin d')
    {σ : Matrix (Fin d) (Fin d) ℂ} (τ : Matrix (Fin c) (Fin c) ℂ) (hσ : σ.PosSemidef)
    (f : Fin d → Bool) (g : Fin d' → Bool) (hf : (diagB f * σ).trace.re ≤ 0)
    (hg : ∀ k a, τ a a ≠ 0 → g (e (finProdEquiv d c (k, a))) = true → f k = true) :
    (diagB g * kr e σ τ).trace.re ≤ 0 := by
  have h0 : ∀ k, f k = true → σ k k = 0 := by
    intro k hk
    have hnn : ∀ i, 0 ≤ (if f i then (σ i i).re else 0) := fun i => by
      split_ifs
      · exact re_diag_nonneg hσ i
      · exact le_rfl
    have hsum : (diagB f * σ).trace.re = ∑ i, if f i then (σ i i).re else 0 := by
      rw [trace_diagB_mul, Complex.re_sum]
      simp [apply_ite Complex.re]
    have hz : (if f k then (σ k k).re else 0) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp
        (le_antisymm (hsum ▸ hf) (Finset.sum_nonneg fun i _ => hnn i)) k (Finset.mem_univ _)
    have hre : (σ k k).re = 0 := by simpa [hk] using hz
    have him : (σ k k).im = 0 := ((Complex.nonneg_iff.mp (hσ.diag_nonneg (i := k))).2).symm
    exact Complex.ext hre him
  have hkr : ∀ k a, kr e σ τ (e (finProdEquiv d c (k, a))) (e (finProdEquiv d c (k, a))) =
      σ k k * τ a a := by
    simp [kr, TensorProduct.kronecker_apply]
  have hz : ∀ i, (if g i then kr e σ τ i i else 0) = 0 := by
    intro i
    obtain ⟨⟨k, a⟩, rfl⟩ : ∃ u, e (finProdEquiv d c u) = i :=
      ⟨(finProdEquiv d c).symm (e.symm i), by simp⟩
    rw [hkr]
    by_cases ht : τ a a = 0
    · simp [ht]
    · by_cases hgi : g (e (finProdEquiv d c (k, a))) = true
      · simp [hgi, h0 k (hg k a ht hgi)]
      · simp [hgi]
  simp [trace_diagB_mul, hz]

/-- A permutation unitary commutes with a diagonal projector that the permutation keeps. -/
theorem permUnitary_mul_diagB_comm (σ : Equiv.Perm (Fin d)) (h : Fin d → Bool)
    (hσ : ∀ k, h (σ k) = h k) :
    (permUnitary σ : Matrix (Fin d) (Fin d) ℂ) * diagB h =
      diagB h * (permUnitary σ : Matrix (Fin d) (Fin d) ℂ) := by
  have hD : Matrix.diagonal (fun k => if h (σ.symm k) then (1 : ℂ) else 0) = diagB h := by
    ext i j
    simp [diagB, Matrix.diagonal_apply, ← hσ (σ.symm i)]
  calc (permUnitary σ : Matrix (Fin d) (Fin d) ℂ) * diagB h =
        (permUnitary σ : Matrix (Fin d) (Fin d) ℂ) * diagB h *
          ((permUnitary σ : Matrix (Fin d) (Fin d) ℂ)ᴴ * permUnitary σ) := by
        rw [star_permUnitary_mul, Matrix.mul_one]
    _ = (permUnitary σ : Matrix (Fin d) (Fin d) ℂ) * diagB h *
          (permUnitary σ : Matrix (Fin d) (Fin d) ℂ)ᴴ * permUnitary σ := by
        simp only [Matrix.mul_assoc]
    _ = diagB h * (permUnitary σ : Matrix (Fin d) (Fin d) ℂ) := by
        rw [show diagB h = Matrix.diagonal (fun k => if h k then (1 : ℂ) else 0) from rfl,
          permUnitary_conj_diagonal, hD]
        rfl

/-- The diagonal projector of a function of the first work component, on the register with the
ancilla `Fin c`, is the lift of the projector on the register without it. -/
theorem diagB_wPart_fst_eq_kr {c : ℕ} (h : Fin w → Bool) :
    diagB (fun k : Fin (m * n * (w * c)) => h ((finProdEquiv w c).symm (wPart k)).1) =
      kr (ancE m n w c) (diagB fun k : Fin (m * n * w) => h (wPart k)) 1 := by
  have hw : ∀ (t : (Fin m × Fin n) × Fin w) (a : Fin c),
      wPart (ancRegIdx (Equiv.refl (Fin c)) (t, a)) = finProdEquiv w c (t.2, a) := by
    intro t a
    simp [ancRegIdx, wPart_oracleIndex]
  ext i j
  obtain ⟨⟨t, a⟩, rfl⟩ := (ancRegIdx (m := m) (n := n) (w := w) (Equiv.refl (Fin c))).surjective i
  obtain ⟨⟨t', a'⟩, rfl⟩ :=
    (ancRegIdx (m := m) (n := n) (w := w) (Equiv.refl (Fin c))).surjective j
  rw [kr_ancRegIdx_apply]
  simp only [diagB, Matrix.diagonal_apply, Matrix.one_apply, hw, Equiv.symm_apply_apply,
    EmbeddingLike.apply_eq_iff_eq, Equiv.refl_apply, wPart_oracleIndex]
  by_cases ht : t = t' <;> by_cases ha : a = a' <;> simp_all

/-- The query register of an index `ancRegIdx` is its query point. -/
theorem xPart_ancRegIdx {Γ : Type} {c : ℕ} (eC : Γ ≃ Fin c) (u : ((Fin m × Fin n) × Fin w) × Γ) :
    xPart m n (w * c) (ancRegIdx eC u) = u.1.1.1 := by
  simp [ancRegIdx, xPart_oracleIndex]

/-- The first work component of an index `ancRegIdx` is its work register. -/
theorem wPart_ancRegIdx_fst {Γ : Type} {c : ℕ} (eC : Γ ≃ Fin c)
    (u : ((Fin m × Fin n) × Fin w) × Γ) :
    ((finProdEquiv w c).symm (wPart (ancRegIdx eC u))).1 = u.1.2 := by
  simp [ancRegIdx, wPart_oracleIndex]

/-- The reading `ex` of the work register `Fin w`, read on the register `Fin (ancW c k w)` with
`k` ancillas: the ancillas are dropped. -/
def liftEx {E : Type} (c : ℕ) : (k : ℕ) → {w : ℕ} → (ℕ → Fin w → E) → ℕ → Fin (ancW c k w) → E
  | 0, _, ex => ex
  | k + 1, w, ex => liftEx c k fun j u => ex j ((finProdEquiv w c).symm u).1

/-- The matrix `U` commutes with the readings `ex j` of the explanations of the slots `j < i`. -/
def CommExpl {E : Type} [DecidableEq E] {w : ℕ} (ex : ℕ → Fin w → E) (i : ℕ)
    (U : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) : Prop :=
  ∀ j < i, ∀ e : E, U * diagB (fun k : Fin (m * n * w) => decide (ex j (wPart k) = e)) =
    diagB (fun k : Fin (m * n * w) => decide (ex j (wPart k) = e)) * U

section CommExplLemmas

variable {E : Type} [DecidableEq E] {v : ℕ} {ex : ℕ → Fin v → E} {i : ℕ}

/-- Commutation with the readings is closed under products. -/
theorem commExpl_mul {U V : Matrix (Fin (m * n * v)) (Fin (m * n * v)) ℂ}
    (hU : CommExpl ex i U) (hV : CommExpl ex i V) : CommExpl ex i (U * V) := by
  intro j hj e
  rw [Matrix.mul_assoc, hV j hj e, ← Matrix.mul_assoc, hU j hj e, Matrix.mul_assoc]

/-- Commutation with the readings of the slots below `i` is transported along `i = i'`. -/
theorem commExpl_of_eq {i' : ℕ} {U : Matrix (Fin (m * n * v)) (Fin (m * n * v)) ℂ}
    (h : i = i') (hU : CommExpl ex i U) : CommExpl ex i' U :=
  h ▸ hU

/-- Commutation with the readings is closed under finite sums. -/
theorem commExpl_sum {ι : Type} (s : Finset ι)
    (U : ι → Matrix (Fin (m * n * v)) (Fin (m * n * v)) ℂ) (h : ∀ t ∈ s, CommExpl ex i (U t)) :
    CommExpl ex i (∑ t ∈ s, U t) := by
  intro j hj e
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t ht => h t ht j hj e

/-- A matrix `X ⊗ Y` with `X` commuting with the readings commutes with the readings of the
register with one ancilla. -/
theorem commExpl_lift {c : ℕ} {X : Matrix (Fin (m * n * v)) (Fin (m * n * v)) ℂ}
    (Y : Matrix (Fin c) (Fin c) ℂ) (hX : CommExpl ex i X) :
    CommExpl (fun j u => ex j ((finProdEquiv v c).symm u).1) i (kr (ancE m n v c) X Y) := by
  intro j hj e
  rw [diagB_wPart_fst_eq_kr (m := m) (n := n) (c := c) (fun z => decide (ex j z = e)), kr_mul,
    kr_mul, hX j hj e, Matrix.mul_one, Matrix.one_mul]

/-- The deferred round commutes with the readings if its projectors and answers do. -/
theorem commExpl_roundV {c a : ℕ} [NeZero c] (R : ClassicalRound (m * n * v) c a)
    (f : Fin c → Fin a) (hP : ∀ y, CommExpl ex i (R.P y))
    (hA : ∀ b, CommExpl ex i (R.ans b).1) :
    CommExpl (fun j u => ex j ((finProdEquiv v c).symm u).1) i
      (roundV (ancE m n v c) R f).1 := by
  change CommExpl _ i (roundC (ancE m n v c) R f * roundW (ancE m n v c) R)
  refine commExpl_mul ?_ ?_
  · unfold roundC
    exact commExpl_sum _ _ fun z _ => commExpl_lift _ (hA (f z))
  · unfold roundW
    exact commExpl_sum _ _ fun y _ => commExpl_lift _ (hP y)


end CommExplLemmas

/-- A property of the unitaries indexed by their slot, closed under products, holds at every
unitary of `mergeChain V B q₀ A` when it holds at those of `A`, at `V` at the slot `q₀` and
at those of `B` shifted by `q₀`. -/
theorem mergeChain_prop {d q : ℕ} (V : Matrix.unitaryGroup (Fin d) ℂ)
    (B : Fin (q + 1) → Matrix.unitaryGroup (Fin d) ℂ) :
    ∀ (q₀ : ℕ) (C : ℕ → Matrix.unitaryGroup (Fin d) ℂ → Prop),
      (∀ i U U', C i U → C i U' → C i (U * U')) →
      ∀ A : Fin (q₀ + 1) → Matrix.unitaryGroup (Fin d) ℂ, (∀ i : Fin (q₀ + 1), C i (A i)) →
        C q₀ V → (∀ i : Fin (q + 1), C (q₀ + i) (B i)) →
          ∀ i : Fin (q + q₀ + 1), C i (mergeChain V B q₀ A i)
  | 0, C, hmul, A, hA, hV, hB, i => by
    refine Fin.cases ?_ (fun i' => ?_) i
    · exact hmul _ _ _ (hmul _ _ _ (by simpa using hB 0) hV) (by simpa using hA 0)
    · simpa [mergeChain, Fin.tail] using hB i'.succ
  | q₀ + 1, C, hmul, A, hA, hV, hB, i => by
    refine Fin.cases ?_ (fun i' => ?_) i
    · exact hA 0
    · have := mergeChain_prop V B q₀ (fun i U => C (i + 1) U) (fun i U U' => hmul (i + 1) U U')
        (Fin.tail A) (fun i => by simpa [Fin.tail] using hA i.succ) hV
        (fun i => by have := hB i; rwa [show q₀ + 1 + (i : ℕ) = q₀ + i + 1 by omega] at this) i'
      simpa [mergeChain] using this

/-- The unitaries and rounds of a head-tail adversary commute with the readings of the
explanations of earlier slots: the head unitary `i` at the slot `i`, the unitary `i` of the
segment `s` at the slot `q₀ + s q + i`, and the projectors and answers of the round `s` at the
slot `q₀ + s q`. -/
structure MRHFixed {E : Type} [DecidableEq E] {w q q₀ k c a : ℕ} (ex : ℕ → Fin w → E)
    (A : MRH m n w q q₀ k c a) : Prop where
  /-- The head unitaries. -/
  head : ∀ i : Fin (q₀ + 1), CommExpl ex i (A.head i).1
  /-- The segment unitaries. -/
  tail : ∀ (s : Fin k) (i : Fin (q + 1)),
    CommExpl ex (q₀ + (s : ℕ) * q + i) (A.tail s i).1
  /-- The round projectors. -/
  roundP : ∀ (s : Fin k) (y : Fin c), CommExpl ex (q₀ + (s : ℕ) * q) ((A.rounds s).P y)
  /-- The round answers. -/
  roundAns : ∀ (s : Fin k) (b : Fin a),
    CommExpl ex (q₀ + (s : ℕ) * q) ((A.rounds s).ans b).1

/-- `MRHFixed` passes to `peel`, with the reading of the register with one more ancilla. -/
theorem mrhFixed_peel {E : Type} [DecidableEq E] {w q q₀ k c a : ℕ} [NeZero c]
    (f : Fin c → Fin a) {ex : ℕ → Fin w → E} {A : MRH m n w q q₀ (k + 1) c a}
    (h : MRHFixed ex A) :
    MRHFixed (fun j u => ex j ((finProdEquiv w c).symm u).1) (peel f A) := by
  refine ⟨fun i => ?_, fun s i => ?_, fun s y => ?_, fun s b => ?_⟩
  · change CommExpl _ i (mergeChain (roundV (ancE m n w c) (A.rounds 0) f)
      (liftU (ancE m n w c) ∘ A.tail 0) q₀ (liftU (ancE m n w c) ∘ A.head) i).1
    exact mergeChain_prop (roundV (ancE m n w c) (A.rounds 0) f) (liftU (ancE m n w c) ∘ A.tail 0)
      q₀ (fun i U => CommExpl (fun j u => ex j ((finProdEquiv w c).symm u).1) i U.1)
      (fun _ U U' hU hU' => by rw [Submonoid.coe_mul]; exact commExpl_mul hU hU')
      (liftU (ancE m n w c) ∘ A.head) (fun i => commExpl_lift 1 (h.head i))
      (commExpl_roundV _ f (fun y => commExpl_of_eq (by simp) (h.roundP 0 y))
        (fun b => commExpl_of_eq (by simp) (h.roundAns 0 b)))
      (fun i => commExpl_lift 1 (commExpl_of_eq (by simp) (h.tail 0 i))) i
  · change CommExpl _ _ (liftU (ancE m n w c) (A.tail s.succ i)).1
    exact commExpl_lift 1 (commExpl_of_eq (by rw [Fin.val_succ]; ring) (h.tail s.succ i))
  · change CommExpl _ _ (kr (ancE m n w c) ((A.rounds s.succ).P y) 1)
    exact commExpl_lift 1 (commExpl_of_eq (by rw [Fin.val_succ]; ring) (h.roundP s.succ y))
  · change CommExpl _ _ (liftU (ancE m n w c) ((A.rounds s.succ).ans b)).1
    exact commExpl_lift 1 (commExpl_of_eq (by rw [Fin.val_succ]; ring) (h.roundAns s.succ b))

/-- Every unitary of the flattened adversary commutes with the readings, lifted through the
ancillas, of the explanations of earlier slots. -/
theorem flatten_commExpl {E : Type} [DecidableEq E] {q c a : ℕ} [NeZero c] (f : Fin c → Fin a) :
    ∀ (k : ℕ) {w q₀ : ℕ} (A : MRH m n w q q₀ k c a) (ex : ℕ → Fin w → E), MRHFixed ex A →
      ∀ i : Fin (flatQ q k q₀ + 1),
        CommExpl (liftEx c k ex) i ((flatten f k A).U i).1
  | 0, _, _, _, _, h, i => h.head i
  | k + 1, _, _, A, _, h, i => flatten_commExpl f k (peel f A) _ (mrhFixed_peel f h) i

/-- The prefix of a chain cut at `j ≤ q` is the oracle chain of its first `j + 1` unitaries. -/
theorem preChain_eq_oracleChain (O : QComp d Unit) :
    ∀ (j q : ℕ) (U : Fin (q + 1) → Matrix.unitaryGroup (Fin d) ℂ) (hj : j ≤ q),
      preChain O j q U = oracleChain O j fun i => U (Fin.castLE (Nat.succ_le_succ hj) i)
  | 0, _, _, _ => rfl
  | _ + 1, 0, _, hj => absurd hj (by omega)
  | j + 1, q + 1, U, hj => by
    simp only [preChain, oracleChain]
    rw [preChain_eq_oracleChain O j q (Fin.tail U) (by omega)]
    rfl

/-- A diagonal projector of the query point and the first work component, on the register with
the ancilla `Fin c`, is the lift of the projector on the register without it. -/
theorem diagB_xPart_wPart_fst_eq_kr {c : ℕ} (h : Fin m → Fin w → Bool) :
    diagB (fun k : Fin (m * n * (w * c)) =>
        h (xPart m n (w * c) k) ((finProdEquiv w c).symm (wPart k)).1) =
      kr (ancE m n w c) (diagB fun k : Fin (m * n * w) => h (xPart m n w k) (wPart k)) 1 := by
  ext i j
  obtain ⟨⟨t, a⟩, rfl⟩ := (ancRegIdx (m := m) (n := n) (w := w) (Equiv.refl (Fin c))).surjective i
  obtain ⟨⟨t', a'⟩, rfl⟩ :=
    (ancRegIdx (m := m) (n := n) (w := w) (Equiv.refl (Fin c))).surjective j
  rw [kr_ancRegIdx_apply]
  simp only [diagB, Matrix.diagonal_apply, Matrix.one_apply, xPart_ancRegIdx, wPart_ancRegIdx_fst,
    EmbeddingLike.apply_eq_iff_eq, Equiv.refl_apply, xPart_oracleIndex, wPart_oracleIndex]
  by_cases ht : t = t' <;> by_cases ha : a = a' <;> simp_all

/-- The lift along `k` ancillas of the diagonal projector of the query point and the explanation
of the slot `j` is the projector of the query point and the lifted explanation. -/
theorem liftK_diagB_xPart_liftEx {E : Type} (c : ℕ) (G : Fin m → E → Bool) :
    ∀ (k : ℕ) {w : ℕ} (ex : ℕ → Fin w → E) (j : ℕ),
      liftK (m := m) (n := n) c k
          (diagB fun u : Fin (m * n * w) => G (xPart m n w u) (ex j (wPart u))) =
        diagB fun u : Fin (m * n * ancW c k w) =>
          G (xPart m n (ancW c k w) u) (liftEx c k ex j (wPart u))
  | 0, _, _, _ => rfl
  | k + 1, w, ex, j => by
    change liftK c k (kr (ancE m n w c) (diagB _) 1) = _
    rw [← diagB_xPart_wPart_fst_eq_kr (fun x u => G x (ex j u))]
    exact liftK_diagB_xPart_liftEx c G k (fun j u => ex j ((finProdEquiv w c).symm u).1) j

/-- A diagonal test after the prefix of the flattened run `toQAdv A f` cut at the query slot `j`,
lifted along the ancillas, is the test after the multi-round run cut at `j` (`mrPrefixU`)
with the rounds measured by `f`: `trace_flatten_prefix` at `S = ∅`. -/
theorem prTrue_preChain_toQAdv [NeZero n] {c : ℕ} [NeZero c] {w q k a : ℕ}
    (A : QAdvMR m n w q k c a) (H : Fin m → Fin n) (f : Fin c → Fin a)
    (g : Fin (m * n * w) → Bool) (g' : Fin (m * n * ancW c k w) → Bool)
    (hg : liftK c k (diagB g) = diagB g') (j : Fin (flatQ q k q)) :
    prTrue_Q (QComp.qbind (preChain (oracleQ m n (ancW c k w) H) j (flatQ q k q) (toQAdv A f).U)
      fun _ => measProj (diagB g') (diagB_conjTranspose _) (diagB_mul_self _))
        (toQAdv A f).init =
    prTrue_Q (QComp.qbind (mrPrefixU (oracleQ m n w H) f k q (A.seg 0) (Fin.tail A.seg) A.rounds j)
      fun _ => measProj (diagB g) (diagB_conjTranspose _) (diagB_mul_self _)) A.init := by
  have h1 : prTrue_Q (QComp.qbind
      (preChain (oracleQ m n (ancW c k w) H) j (flatQ q k q) (toQAdv A f).U)
      fun _ => measProj (diagB g') (diagB_conjTranspose _) (diagB_mul_self _))
        (toQAdv A f).init =
      ENNReal.ofReal (diagB g' * (scChain (scOracleQ m n (ancW c k w) H ∅) j fun i =>
        (flatten f k A.toMRH).U (Fin.castLE (Nat.succ_le_succ j.isLt.le) i)).branch false
          (flatten f k A.toMRH).init.val).trace.re := by
    unfold prTrue_Q
    rw [preChain_eq_oracleChain _ _ _ _ j.isLt.le, qbind_unit_branch, measProj_branch_true,
      diagB_conjTranspose, trace_proj_mul_mul_proj (diagB_mul_self _),
      scChain_empty_branch_false]
    rfl
  have h2 : prTrue_Q (QComp.qbind
      (mrPrefixU (oracleQ m n w H) f k q (A.seg 0) (Fin.tail A.seg) A.rounds j)
      fun _ => measProj (diagB g) (diagB_conjTranspose _) (diagB_mul_self _)) A.init =
      ENNReal.ofReal (diagB g * (mrPrefix (scOracleQ m n w H ∅) f k q (A.seg 0) (Fin.tail A.seg)
        A.rounds j).branch false A.init.val).trace.re := by
    unfold prTrue_Q
    rw [qbind_unit_branch, measProj_branch_true, diagB_conjTranspose,
      trace_proj_mul_mul_proj (diagB_mul_self _), scOracleQ_empty, mrPrefix_qbind_pure_false,
      qbind_unit_branch, qpure_branch_apply, ite_eq_left rfl]
  rw [h1, h2, ← hg]
  exact congrArg (fun t : ℂ => ENNReal.ofReal t.re)
    (trace_flatten_prefix H ∅ f k A.toMRH (diagB g) false j)

end CatCrypt.Quantum.QROM
