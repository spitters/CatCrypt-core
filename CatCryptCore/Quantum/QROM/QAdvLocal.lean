/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.QAdvOver
public import CatCryptCore.ForMathlib.Matrix.TraceNormConj

/-!
# Local reference gate sets, approximate erasure and rounds over a reference set

A reference gate set `S₀` of `CatCryptCore.Quantum.QROM.QAdvOver` is restricted here in three
ways.

Locality. A wire structure `Wires d` writes the register `Fin d` as the assignments of a type of
wires `ι` with values in `Fin b`. A matrix acts on the wires `s` when it is a matrix on the
assignments of `s` tensored with the identity on the other wires (`Wires.ActsOn`), and a gate set
is `k`-local when each gate acts on at most `k` wires (`GateSet.Local`). A product acts on the
union of the wires of its factors (`Wires.ActsOn.mul`), so in a positive `k`-local gate set the
unitary of a word of cost `c` acts on at most `k * c` wires (`GateSet.Local.actsOn_eval`).

Approximate erasure. A costed circuit erases to a circuit up to `δ` when each of its words
multiplies out to a unitary within `δ` of the corresponding unitary in the `ℓ²` operator norm
(`QAdv.Timed.ErasesApprox`). Two circuits with the same initial state and final projector whose
unitaries are within `δ` have output probabilities within `2 * (q + 1) * δ`
(`QAdv.prOut_sub_le`): the run operators are products of `q + 1` unitaries and `q` oracle calls,
so they are within `(q + 1) * δ`, and conjugation of a state by two contractions changes the
probability of a projector by at most twice their distance.

Rounds and input/output. A classical round is over `S₀` at answer cost `r` when its measurement
is diagonal and each answer unitary is a word of `S₀` of cost at most `r` (`RoundOver`); the time
of a multi-round circuit over `S₀` charges `1 + r` per round (`QAdvMR.TimeOver`). A circuit has
basis input and output when its initial state is a basis state and its final projector is
diagonal (`QAdv.BasisIO`).

## Main definitions

* `Wires`, `Wires.ActsOn`, `GateSet.Local` — wire structures, support, local gate sets
* `QAdv.Timed.ErasesApprox` — erasure up to `δ` in operator norm
* `QAdv.BasisIO` — initial state and final projector in the computational basis
* `RoundOver`, `QAdvMR.TimeOver` — rounds and multi-round time over a reference set

## Main results

* `Wires.ActsOn.mul` — a product acts on the union of the supports of its factors
* `GateSet.Local.actsOn_eval` — light cone: a word of cost `c` acts on at most `k * c` wires
* `QAdv.prOut_sub_le` — circuits with unitaries within `δ` have output probabilities within
  `2 * (q + 1) * δ`
* `QAdv.Timed.ErasesApprox.prOut_sub_le` — the same bound for a costed circuit and the circuit
  it erases to up to `δ`
* `QAdvMRT.timeOver_of_into` — a costed multi-round circuit whose gate set compiles into `S₀`
  and whose rounds are over `S₀` at answer cost `r` has time `A.time + k * r` over `S₀`

## References

* J. Watrous, *Quantum computational complexity*, arXiv:0804.3401, 2008: circuit size as the
  number of gates of a fixed local gate set.
* C. M. Dawson, M. A. Nielsen, *The Solovay–Kitaev algorithm*, Quantum Inf. Comput. 6 (2006):
  finite instruction sets and approximation in operator norm.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix

namespace CatCrypt.Complexity.HandlerCost

/-! ## Wire structures and local gate sets -/

/-- A wire structure of the register `Fin d`: the register is the product of the wires `ι`,
each of dimension `b`. -/
structure Wires (d : ℕ) where
  /-- The wires. -/
  ι : Type
  /-- The dimension of a wire. -/
  b : ℕ
  /-- The basis states of the register as assignments of the wires. -/
  e : Fin d ≃ (ι → Fin b)

namespace Wires

variable {d : ℕ} (W : Wires d)

/-- The basis states `x` and `y` agree on every wire outside `s`. -/
def AgreeOff (s : Set W.ι) (x y : Fin d) : Prop := ∀ i, i ∉ s → W.e x i = W.e y i

/-- The matrix `M` acts on the wires `s` only: it is a matrix `u` on the assignments of
`s` tensored with the identity on the other wires. -/
def ActsOn (s : Set W.ι) (M : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ u : Matrix (s → Fin W.b) (s → Fin W.b) ℂ,
    (∀ x y, ¬ W.AgreeOff s x y → M x y = 0) ∧
      ∀ x y, W.AgreeOff s x y → M x y = u (fun i => W.e x i) (fun i => W.e y i)

variable {W}

/-- The identity acts on no wire. -/
theorem actsOn_one : W.ActsOn ∅ (1 : Matrix (Fin d) (Fin d) ℂ) := by
  refine ⟨fun _ _ => 1, fun x y h => ?_, fun x y h => ?_⟩
  · refine Matrix.one_apply_ne fun hxy => h fun i _ => ?_
    rw [hxy]
  · have hxy : x = y := W.e.injective (funext fun i => h i (Set.notMem_empty i))
    subst hxy
    simp

/-- A product acts on the union of the wires of its factors. -/
theorem ActsOn.mul {s t : Set W.ι} {M N : Matrix (Fin d) (Fin d) ℂ} (hM : W.ActsOn s M)
    (hN : W.ActsOn t N) : W.ActsOn (s ∪ t) (M * N) := by
  classical
  obtain ⟨u, hu0, hu⟩ := hM
  obtain ⟨v, hv0, hv⟩ := hN
  have hzero : ∀ x y, ¬ W.AgreeOff (s ∪ t) x y → (M * N) x y = 0 := by
    intro x y hxy
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : W.AgreeOff s x z
    · by_cases h2 : W.AgreeOff t z y
      · exact absurd (fun i hi => (h1 i fun h => hi (Or.inl h)).trans
          (h2 i fun h => hi (Or.inr h))) hxy
      · rw [hv0 z y h2, mul_zero]
    · rw [hu0 x z h1, zero_mul]
  have hinv : ∀ x y x' y', W.AgreeOff (s ∪ t) x y → W.AgreeOff (s ∪ t) x' y' →
      (∀ i ∈ s ∪ t, W.e x i = W.e x' i) → (∀ i ∈ s ∪ t, W.e y i = W.e y' i) →
      (M * N) x y = (M * N) x' y' := by
    intro x y x' y' hxy hxy' hx hy
    let τ : ∀ i, Equiv.Perm (Fin W.b) := fun i =>
      if i ∈ s ∪ t then Equiv.refl _ else Equiv.swap (W.e x i) (W.e x' i)
    let σ : Fin d ≃ Fin d := W.e.trans ((Equiv.piCongrRight τ).trans W.e.symm)
    have hσ : ∀ z i, W.e (σ z) i = τ i (W.e z i) := fun z i => by simp [σ]
    have hin : ∀ z i, i ∈ s ∪ t → W.e (σ z) i = W.e z i := fun z i hi => by
      rw [hσ]; simp only [τ, hi, ↓reduceIte, Equiv.refl_apply]
    have hout : ∀ z i, i ∉ s ∪ t →
        W.e (σ z) i = Equiv.swap (W.e x i) (W.e x' i) (W.e z i) := fun z i hi => by
      rw [hσ]; simp only [τ, hi, ↓reduceIte]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Eq.trans ?_ (Equiv.sum_comp σ fun z => M x' z * N z y')
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    · have hiff : W.AgreeOff s x z ↔ W.AgreeOff s x' (σ z) := by
        refine forall_congr' fun i => imp_congr_right fun hi => ?_
        by_cases hit : i ∈ s ∪ t
        · rw [hin z i hit, ← hx i hit]
        · rw [hout z i hit]
          grind
      by_cases h1 : W.AgreeOff s x z
      · rw [hu x z h1, hu x' (σ z) (hiff.mp h1)]
        congr 1 <;> funext i
        · exact hx i (Or.inl i.2)
        · exact (hin z i (Or.inl i.2)).symm
      · rw [hu0 x z h1, hu0 x' (σ z) (mt hiff.mpr h1)]
    · have hiff : W.AgreeOff t z y ↔ W.AgreeOff t (σ z) y' := by
        refine forall_congr' fun i => imp_congr_right fun hi => ?_
        by_cases hit : i ∈ s ∪ t
        · rw [hin z i hit, ← hy i hit]
        · rw [hout z i hit, ← hxy' i hit, ← hxy i hit]
          grind
      by_cases h1 : W.AgreeOff t z y
      · rw [hv z y h1, hv (σ z) y' (hiff.mp h1)]
        congr 1 <;> funext i
        · exact (hin z i (Or.inr i.2)).symm
        · exact hy i (Or.inr i.2)
      · rw [hv0 z y h1, hv0 (σ z) y' (mt hiff.mpr h1)]
  let P : (↥(s ∪ t) → Fin W.b) → (↥(s ∪ t) → Fin W.b) → Prop := fun a c =>
    ∃ p : Fin d × Fin d, W.AgreeOff (s ∪ t) p.1 p.2 ∧
      (fun i : ↥(s ∪ t) => W.e p.1 i) = a ∧ (fun i : ↥(s ∪ t) => W.e p.2 i) = c
  refine ⟨fun a c => if h : P a c then (M * N) h.choose.1 h.choose.2 else 0, hzero,
    fun x y hxy => ?_⟩
  have hP : P (fun i => W.e x i) (fun i => W.e y i) := ⟨(x, y), hxy, rfl, rfl⟩
  simp only [hP, ↓reduceDIte]
  obtain ⟨h1, h2, h3⟩ := hP.choose_spec
  exact hinv _ _ _ _ hxy h1 (fun i hi => (congrFun h2 ⟨i, hi⟩).symm)
    (fun i hi => (congrFun h3 ⟨i, hi⟩).symm)

end Wires

/-- Each gate of `S` acts on at most `k` wires of `W`. -/
def GateSet.Local {d : ℕ} (W : Wires d) (k : ℕ) (S : GateSet d) : Prop :=
  ∀ g, ∃ s : Finset W.ι, s.card ≤ k ∧ W.ActsOn (↑s) (S.den g : Matrix (Fin d) (Fin d) ℂ)

/-- **Light cone.** In a positive `k`-local gate set the unitary of a word of cost `c` acts on
at most `k * c` wires. -/
theorem GateSet.Local.actsOn_eval {d : ℕ} {W : Wires d} {k : ℕ} {S : GateSet d}
    (hS : S.Positive) (hL : S.Local W k) (l : List S.G) :
    ∃ s : Finset W.ι, s.card ≤ k * S.cost l ∧
      W.ActsOn (↑s) (S.eval l : Matrix (Fin d) (Fin d) ℂ) := by
  classical
  induction l with
  | nil => exact ⟨∅, by simp, by simpa [GateSet.eval] using Wires.actsOn_one⟩
  | cons g l ih =>
    obtain ⟨s, hs, hsM⟩ := hL g
    obtain ⟨t, ht, htM⟩ := ih
    refine ⟨s ∪ t, ?_, ?_⟩
    · have h1 := Finset.card_union_le s t
      have h2 := hS g
      rw [GateSet.cost_cons]
      nlinarith
    · rw [GateSet.eval_cons, Finset.coe_union]
      simpa using hsM.mul htM

end CatCrypt.Complexity.HandlerCost

/-! ## Approximate erasure -/

namespace CatCrypt.Complexity.HandlerCost

open CatCrypt.Quantum.QROM

open scoped Matrix.Norms.L2Operator in
/-- `A'` erases to `A` up to `δ`: each word multiplies out to a unitary within `δ` of the
unitary of `A` in the `ℓ²` operator norm, and the initial state and the final projector agree.
Exact erasure is the case `δ = 0`. -/
def QAdv.Timed.ErasesApprox {m n w q : ℕ} {S : GateSet (m * n * w)} (A' : QAdv.Timed S q)
    (A : QAdv m n w q) (δ : ℝ) : Prop :=
  (∀ j, ‖(S.eval (A'.gates j) : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) - A.U j‖ ≤ δ) ∧
    A'.init = A.init ∧ A'.final = A.final

end CatCrypt.Complexity.HandlerCost

namespace CatCrypt.Quantum.QROM

open CatCrypt.Complexity.HandlerCost

open scoped Matrix.Norms.L2Operator

section Norms

variable {d : ℕ}

/-- A unitary has `ℓ²` operator norm at most one. -/
theorem norm_unitaryGroup_le_one (U : Matrix.unitaryGroup (Fin d) ℂ) :
    ‖(U : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 1 := by
  rcases isEmpty_or_nonempty (Fin d) with h | h
  · rw [Subsingleton.elim (U : Matrix (Fin d) (Fin d) ℂ) 0, norm_zero]
    exact zero_le_one
  · exact (CStarRing.norm_of_mem_unitary U.2).le

/-- An orthogonal projector has `ℓ²` operator norm at most one. -/
theorem norm_le_one_of_projector {P : Matrix (Fin d) (Fin d) ℂ} (h1 : Pᴴ = P)
    (h2 : P * P = P) : ‖P‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := P)
  rw [star_eq_conjTranspose, h1, h2] at h
  nlinarith [norm_nonneg P]

/-- A chain of unitaries and a contraction `O` is a contraction. -/
theorem norm_chainOp_le (O : Matrix (Fin d) (Fin d) ℂ) (hO : ‖O‖ ≤ 1) :
    ∀ (q : ℕ) (U : Fin (q + 1) → Matrix.unitaryGroup (Fin d) ℂ), ‖chainOp O q U‖ ≤ 1
  | 0, U => norm_unitaryGroup_le_one (U 0)
  | q + 1, U => by
    have ih := norm_chainOp_le O hO q (Fin.tail U)
    have h0 := norm_unitaryGroup_le_one (U 0)
    calc ‖chainOp O (q + 1) U‖
        ≤ ‖chainOp O q (Fin.tail U)‖ * ‖O‖ * ‖(U 0 : Matrix (Fin d) (Fin d) ℂ)‖ :=
          norm_mul₃_le
      _ ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by norm_num

/-- **Telescoping.** Two chains of the same contraction whose unitaries are within `δ` are
within `(q + 1) * δ`. -/
theorem norm_chainOp_sub_le (O : Matrix (Fin d) (Fin d) ℂ) (hO : ‖O‖ ≤ 1) {δ : ℝ} :
    ∀ (q : ℕ) (U V : Fin (q + 1) → Matrix.unitaryGroup (Fin d) ℂ),
      (∀ j, ‖(U j : Matrix (Fin d) (Fin d) ℂ) - V j‖ ≤ δ) →
        ‖chainOp O q U - chainOp O q V‖ ≤ ((q : ℝ) + 1) * δ
  | 0, U, V, h => by simpa [chainOp] using h 0
  | q + 1, U, V, h => by
    have hδ : 0 ≤ δ := (norm_nonneg _).trans (h 0)
    have ih := norm_chainOp_sub_le O hO q (Fin.tail U) (Fin.tail V) fun j => h j.succ
    have hV := norm_chainOp_le O hO q (Fin.tail V)
    have hU0 := norm_unitaryGroup_le_one (U 0)
    have hsplit : chainOp O (q + 1) U - chainOp O (q + 1) V =
        (chainOp O q (Fin.tail U) - chainOp O q (Fin.tail V)) * O *
            (U 0 : Matrix (Fin d) (Fin d) ℂ) +
          chainOp O q (Fin.tail V) * O *
            ((U 0 : Matrix (Fin d) (Fin d) ℂ) - (V 0 : Matrix (Fin d) (Fin d) ℂ)) := by
      simp only [chainOp]
      noncomm_ring
    rw [hsplit]
    calc _ ≤ ‖(chainOp O q (Fin.tail U) - chainOp O q (Fin.tail V)) * O *
            (U 0 : Matrix (Fin d) (Fin d) ℂ)‖ +
          ‖chainOp O q (Fin.tail V) * O * ((U 0 : Matrix (Fin d) (Fin d) ℂ) - V 0)‖ :=
          norm_add_le _ _
      _ ≤ ‖chainOp O q (Fin.tail U) - chainOp O q (Fin.tail V)‖ * ‖O‖ *
            ‖(U 0 : Matrix (Fin d) (Fin d) ℂ)‖ +
          ‖chainOp O q (Fin.tail V)‖ * ‖O‖ * ‖(U 0 : Matrix (Fin d) (Fin d) ℂ) - V 0‖ :=
          add_le_add norm_mul₃_le norm_mul₃_le
      _ ≤ (((q : ℝ) + 1) * δ) * 1 * 1 + 1 * 1 * δ := by
          gcongr
          exact h 0
      _ = (((q + 1 : ℕ) : ℝ) + 1) * δ := by push_cast; ring

end Norms

section Approx

variable {m n w q : ℕ}

/-- The probability that a circuit outputs `1`, as the expectation of its final projector in
the state after its run operator. -/
theorem prOut_toReal_eq [NeZero n] (A : QAdv m n w q) (H : Fin m → Fin n) :
    (prOut A H).toReal =
      max (A.final * (runOp A H * A.init.val * (runOp A H)ᴴ)).trace.re 0 := by
  unfold prOut prTrue_Q
  rw [run_branch_true, ENNReal.toReal_ofReal']
  congr 2
  rw [conjTranspose_mul, A.final_conjTranspose]
  have e : A.final * runOp A H * A.init.val * ((runOp A H)ᴴ * A.final) =
      A.final * (runOp A H * A.init.val * (runOp A H)ᴴ) * A.final := by
    simp only [Matrix.mul_assoc]
  rw [e, trace_mul_comm, ← Matrix.mul_assoc, A.final_mul_self]

open scoped Matrix.Norms.L2Operator in
/-- **Error of approximate erasure.** Two circuits with the same initial state and final
projector whose unitaries are within `δ` in operator norm have output probabilities within
`2 * (q + 1) * δ`. -/
theorem QAdv.prOut_sub_le [NeZero n] (A B : QAdv m n w q) (δ : ℝ)
    (hU : ∀ j, ‖(A.U j : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) - B.U j‖ ≤ δ)
    (hi : A.init = B.init) (hf : A.final = B.final) (H : Fin m → Fin n) :
    |(prOut A H).toReal - (prOut B H).toReal| ≤ 2 * (q + 1) * δ := by
  rw [prOut_toReal_eq, prOut_toReal_eq, ← hi, ← hf]
  have hO := norm_unitaryGroup_le_one (oracleU m n w H)
  have hR : ‖runOp A H‖ ≤ 1 := norm_chainOp_le _ hO q A.U
  have hS : ‖runOp B H‖ ≤ 1 := norm_chainOp_le _ hO q B.U
  have hRS : ‖runOp A H - runOp B H‖ ≤ ((q : ℝ) + 1) * δ := norm_chainOp_sub_le _ hO q A.U B.U hU
  have hF := norm_le_one_of_projector A.final_conjTranspose A.final_mul_self
  have htr : A.init.val.trace.re = 1 := by simp [A.init.tr_one]
  have h1 := Matrix.traceNorm_mul_mul_conjTranspose_sub_le hR hS A.init.psd
  have h2 := Matrix.traceNorm_mul_mul_conjTranspose_sub_le hS hR A.init.psd
  have e1 := Matrix.re_trace_mul_le_add_traceNorm_sub hF
    (runOp A H * A.init.val * (runOp A H)ᴴ) (runOp B H * A.init.val * (runOp B H)ᴴ)
  have e2 := Matrix.re_trace_mul_le_add_traceNorm_sub hF
    (runOp B H * A.init.val * (runOp B H)ᴴ) (runOp A H * A.init.val * (runOp A H)ᴴ)
  rw [norm_sub_rev] at h2
  rw [htr] at h1 h2
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [abs_le]
  constructor <;> nlinarith

/-! ## Basis input and output, rounds over a reference set -/

/-- The initial state and the final projector of a circuit are in the computational basis: the
final projector is diagonal and the initial state is a basis state. -/
def QAdv.BasisIO (A : QAdv m n w q) : Prop :=
  (∀ i j, i ≠ j → A.final i j = 0) ∧ ∃ i, ∀ x y, A.init.1 x y = if x = i ∧ y = i then 1 else 0

/-- A classical round over `S₀`: the measurement is in the computational basis and each
answer unitary is a word of `S₀` of cost at most `r`. -/
structure RoundOver {d c a : ℕ} (S₀ : GateSet d) (R : ClassicalRound d c a) (r : ℕ) : Prop where
  /-- The projectors are diagonal. -/
  diag : ∀ y i j, i ≠ j → R.P y i j = 0
  /-- Each answer unitary is a word of cost at most `r`. -/
  ans_word : ∀ i, ∃ l : List S₀.G, S₀.eval l = R.ans i ∧ S₀.cost l ≤ r

variable {k c a : ℕ}

/-- The time of a multi-round circuit over `S₀`: the words of the segments, one unit per
oracle call, and `1 + r` per round whose answer words cost at most `r`. -/
def QAdvMR.TimeOver (S₀ : GateSet (m * n * w)) (A : QAdvMR m n w q k c a) (T : ℕ) : Prop :=
  ∃ (seg : Fin (k + 1) → Fin (q + 1) → List S₀.G) (r : ℕ),
    (∀ i j, S₀.eval (seg i j) = A.seg i j) ∧ (∀ j, RoundOver S₀ (A.rounds j) r) ∧
      (∑ i, ∑ j, S₀.cost (seg i j)) + (k + 1) * q + k * (1 + r) ≤ T

/-- A time over `S₀` of a multi-round circuit holds at every larger time. -/
theorem QAdvMR.TimeOver.mono {S₀ : GateSet (m * n * w)} {A : QAdvMR m n w q k c a} {T T' : ℕ}
    (h : QAdvMR.TimeOver S₀ A T) (hT : T ≤ T') : QAdvMR.TimeOver S₀ A T' := by
  obtain ⟨seg, r, h1, h2, h3⟩ := h
  exact ⟨seg, r, h1, h2, h3.trans hT⟩

/-- A costed multi-round circuit whose gate set compiles into `S₀` and whose rounds are over
`S₀` at answer cost `r` has time `A.time + k * r` over `S₀`. -/
theorem QAdvMRT.timeOver_of_into {S₀ : GateSet (m * n * w)} (A : QAdvMRT m n w q k c a)
    (f : A.S.Into S₀) {r : ℕ} (hr : ∀ j, RoundOver S₀ (A.rounds j) r) :
    QAdvMR.TimeOver S₀ A.erase (A.time + k * r) := by
  refine ⟨fun i j => f.compile (A.seg i j), r, fun i j => f.eval_compile _, hr, ?_⟩
  have hs : (∑ i, ∑ j, S₀.cost (f.compile (A.seg i j))) ≤ ∑ i, ∑ j, A.S.cost (A.seg i j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => f.cost_compile_le _
  simp only [QAdvMRT.time]
  nlinarith [hs]

end Approx

end CatCrypt.Quantum.QROM

namespace CatCrypt.Complexity.HandlerCost

open CatCrypt.Quantum.QROM

/-- A costed circuit that erases to `A` up to `δ` outputs `1` with a probability within
`2 * (q + 1) * δ` of that of `A`. -/
theorem QAdv.Timed.ErasesApprox.prOut_sub_le {m n w q : ℕ} [NeZero n] {S : GateSet (m * n * w)}
    {A' : QAdv.Timed S q} {A : QAdv m n w q} {δ : ℝ} (h : A'.ErasesApprox A δ)
    (H : Fin m → Fin n) :
    |(prOut ({ A with U := fun j => S.eval (A'.gates j) } : QAdv m n w q) H).toReal -
      (prOut A H).toReal| ≤ 2 * (q + 1) * δ :=
  QAdv.prOut_sub_le ({ A with U := fun j => S.eval (A'.gates j) } : QAdv m n w q) A δ
    (fun j => h.1 j) rfl rfl H

end CatCrypt.Complexity.HandlerCost
