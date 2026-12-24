/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.SigGameStratLink

/-!
# The reads of the verifier as queries of a strategy

A strategy `Z` whose final outcome is read by a measurement `out` is extended by `V` read rounds
(`readStrat`): each read prepares the computational basis state of the query `key g acc`, sends
it to the oracle and measures the value register (`readPrep`, `readNext`, `readObs`), and the
final test `readPost` sees the list of the values read. Against the oracle `H`, the acceptance
of the extended strategy is that of `Z` followed by the classical test of the values `H` gives
at the queried points (`viewAcc_readStrat`); for a Fiat–Shamir protocol the reads are those of
its verifier (`viewAcc_readStrat_protoSig`).

## Main definitions

* `ketDM` — the density matrix of a computational basis state
* `ReadSt`, `readStrat`, `readPost` — the strategy with read rounds and its final test

## Main results

* `cloop_readStrat_run` — the run phase of the extended strategy is the run of `Z`
* `trace_readStep` — one read returns the oracle value at the queried point
* `viewAcc_readStrat`, `viewAcc_readStrat_protoSig` — the reads of the verifier as queries of a
  strategy
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Core CatCrypt.Prob
open CatCrypt.Quantum.ReactiveUC CatCrypt.Crypto.FiatShamirROM

noncomputable section

namespace CatCrypt.Quantum.QROM

/-! ## The reads of the verifier as queries of a strategy -/

section Read

variable {m n w c a : ℕ} [NeZero n] [NeZero w] {ζ γ τ : Type}

/-- The basis state `i` as a density matrix. -/
def ketDM {d : ℕ} (i : Fin d) : DensityMatrix d where
  val := diagB fun j => decide (j = i)
  psd := by
    simp [diagB, Matrix.posSemidef_diagonal_iff]
    grind
  tr_one := by
    simp [diagB, Matrix.trace_diagonal]

variable (m n w) in
/-- The value register of a basis state of the oracle register. -/
def valOf (b : Fin (m * n * w)) : Fin n := ((oracleIndex m n w).symm b).1.2

/-- The state of a strategy that runs an environment and then reads the oracle: `run z j` with
`j` activations of the environment left at its state `z`, and `read z g acc` after the
measured outcome `g` with the values `acc` read so far. -/
inductive ReadSt (ζ γ : Type) (n : ℕ) where
  /-- The environment at the state `z` with `j` activations left. -/
  | run (z : ζ) (j : ℕ)
  /-- The read phase after the outcome `g`, with the values `acc` read so far. -/
  | read (z : ζ) (g : γ) (acc : List (Fin n))

/-- The preparation of the query at the point `x`: the basis state with the point `x` and the
value and work registers `0`. -/
def readPrep (x : Fin m) : CPComp (m * n * w) Unit :=
  CPComp.prep (ketDM (oracleIndex m n w ((x, 0), 0)))

/-- The choice of the next event of `readStrat`: an activation of `Z` in the run phase; at its
end the measurement `out` of the outcome, and in the read phase the preparation of the query at
the point `key g acc` followed by a query. -/
def readNext (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (out : ζ → CPComp (m * n * w) γ) (key : γ → List (Fin n) → Fin m) :
    ReadSt ζ γ n → CPComp (m * n * w) (ReadSt ζ γ n × QROMEvent c)
  | .run z (j + 1) => CPComp.qbind (Z.next z) fun p => CPComp.qpure (.run p.1 (j + 1), p.2)
  | .run z 0 => CPComp.qbind (out z) fun g => CPComp.qbind (readPrep (w := w) (key g [])) fun _ =>
      CPComp.qpure (.read z g [], .query)
  | .read z g acc => CPComp.qbind (readPrep (w := w) (key g acc)) fun _ =>
      CPComp.qpure (.read z g acc, .query)

/-- The observation of an output by `readStrat`: the observation of `Z` in the run phase, and in
the read phase the measurement of the computational basis and the value register of its
outcome appended to the values read. -/
def readObs (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    ReadSt ζ γ n → QROMOut a → CPComp (m * n * w) (ReadSt ζ γ n)
  | .run z (j + 1), o => CPComp.qbind (Z.obs z o) fun z' => CPComp.qpure (.run z' j)
  | .run z 0, _ => CPComp.qpure (.run z 0)
  | .read z g acc, _ => CPComp.qbind (basisMeas _) fun b =>
      CPComp.qpure (.read z g (acc ++ [valOf m n w b]))

/-- **The environment `Z` followed by `V` reads of the oracle.** It runs `Z`, measures the
outcome `g` by `out`, and reads the oracle at `V` points by queries, the point of read `i` being
`key g acc` at the values `acc` read before. -/
def readStrat (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (out : ζ → CPComp (m * n * w) γ) (key : γ → List (Fin n) → Fin m) (V : ℕ) :
    QStrat (ReadSt ζ γ n) (QROMEvent c) (QROMOut a) (m * n * w) where
  rounds := Z.rounds + V
  init := .run Z.init Z.rounds
  next := readNext Z out key
  obs := readObs Z

/-- The acceptance measurement of `readStrat`: the test of the outcome and the values read; with
no read the outcome is measured first. -/
def readPost (out : ζ → CPComp (m * n * w) γ) (test : γ → List (Fin n) → Bool) :
    ReadSt ζ γ n → CPComp (m * n * w) Bool
  | .run z _ => CPComp.qbind (out z) fun g => CPComp.qpure (test g [])
  | .read _ g acc => CPComp.qpure (test g acc)

/-- The run phase of `readStrat` is the run of `Z`. -/
theorem cloop_readStrat_run (st : τ → QROMEvent c → CPComp (m * n * w) (τ × QROMOut a))
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (out : ζ → CPComp (m * n * w) γ)
    (key : γ → List (Fin n) → Fin m) (V : ℕ) :
    ∀ (k : ℕ) (z : ζ) (t : τ), cloop st (readStrat Z out key V) k (.run z k, t) =
      CPComp.qbind (cloop st Z k (z, t)) fun p => CPComp.qpure (.run p.1 0, p.2) := by
  intro k
  induction k with
  | zero => intro z t; simp only [cloop, CPComp.qpure_qbind]
  | succ k ih =>
    intro z t
    have hN : ∀ s, (readStrat Z out key V).next s = readNext Z out key s := fun _ => rfl
    have hO : ∀ s o, (readStrat Z out key V).obs s o = readObs Z s o := fun _ _ => rfl
    simp only [cloop, hN, hO, readNext, readObs, ih, CPComp.qbind_assoc, CPComp.qpure_qbind]

/-- One read: the preparation of the query at `x`, the oracle and the measurement of the
computational basis accept with the trace of the input times the acceptance of the
continuation at the value `H x` on the basis state of the answered query. -/
theorem trace_readStep (H : Fin m → Fin n) (x : Fin m) (K : Fin n → CPComp (m * n * w) Bool)
    (M : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) :
    ((CPComp.qbind (readPrep (w := w) x) fun _ =>
      CPComp.qbind (CPComp.unitary (oracleU m n w H)) fun _ =>
        CPComp.qbind (basisMeas _) fun b => K (valOf m n w b)).toQComp.branch true M).trace =
      M.trace * ((K (H x)).toQComp.branch true
        (ketDM (oracleIndex m n w ((x, H x), 0))).val).trace := by
  rw [branch_qbind_unit, branch_qbind_unit]
  simp only [readPrep, CPComp.toQComp_qbind, qbind_branch_apply, tsum_fintype, basisMeas,
    CPComp.toQComp_ofKraus, QComp.ofKraus_branch, CPComp.toQComp_prep, CPComp.toQComp_unitary]
  have hP : ((QComp.prep (ketDM (oracleIndex m n w ((x, 0), 0)))).branch ()) M =
      M.trace • (ketDM (oracleIndex m n w ((x, 0), 0))).val := rfl
  have hK : ∀ i : Fin (m * n * w), (ketDM i).val =
      Matrix.diagonal (fun j => if j = i then (1 : ℂ) else 0) := by
    intro i; simp [ketDM, diagB]
  have hO : (UnitaryChannel.unitaryChannel (oracleU m n w H)).branch ()
      (M.trace • (ketDM (oracleIndex m n w ((x, 0), 0))).val) =
      M.trace • (ketDM (oracleIndex m n w ((x, H x), 0))).val := by
    rw [unitaryChannel_branch_apply, oracleU_eq_permUnitary, Matrix.mul_smul, Matrix.smul_mul,
      hK, hK, permUnitary_conj_diagonal]
    simp only [Equiv.symm_apply_eq, oraclePerm_apply, zero_add]
  have hB : ∀ a : Fin (m * n * w), (diagB fun i => decide (i = a)) *
      (M.trace • (ketDM (oracleIndex m n w ((x, H x), 0))).val) *
        (diagB fun i => decide (i = a))ᴴ =
      if a = oracleIndex m n w ((x, H x), 0) then
        M.trace • (ketDM (oracleIndex m n w ((x, H x), 0))).val else 0 := by
    intro a
    rw [hK]
    by_cases ha : a = oracleIndex m n w ((x, H x), 0)
    · simp only [ha, ite_true]
      simp only [diagB, Matrix.mul_smul, Matrix.smul_mul, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_conjTranspose]
      congr 2
      funext i
      by_cases hi : i = oracleIndex m n w ((x, H x), 0) <;> simp [hi]
    · simp only [ha, ite_false]
      simp only [diagB, Matrix.mul_smul, Matrix.smul_mul, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_conjTranspose]
      rw [smul_eq_zero]
      right
      ext i j
      by_cases hi : i = a <;> by_cases hj : i = oracleIndex m n w ((x, H x), 0) <;>
        simp_all [Matrix.diagonal_apply]
  rw [hP, hO]
  simp only [hB]
  rw [Finset.sum_eq_single (oracleIndex m n w ((x, H x), 0))]
  · simp [valOf, map_smul, Matrix.trace_smul]
  · intro b _ hb
    simp [hb]
  · simp

/-- From the end of the run phase, `k + 1` more activations measure the outcome and then run the
read phase. -/
theorem cloop_readStrat_zero_succ (st : τ → QROMEvent c → CPComp (m * n * w) (τ × QROMOut a))
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (out : ζ → CPComp (m * n * w) γ)
    (key : γ → List (Fin n) → Fin m) (V k : ℕ) (z : ζ) (t : τ) :
    cloop st (readStrat Z out key V) (k + 1) (.run z 0, t) = CPComp.qbind (out z) fun g =>
      cloop st (readStrat Z out key V) (k + 1) (.read z g [], t) := by
  simp only [cloop, readStrat, readNext, CPComp.qbind_assoc, CPComp.qpure_qbind]

/-- One activation of the read phase: the preparation of the query at the next point, the
query, and the measurement of the computational basis. -/
theorem cloop_readStrat_read_succ (st : τ → QROMEvent c → CPComp (m * n * w) (τ × QROMOut a))
    (H : Fin m → Fin n) (hq : ∀ t, st t .query =
      CPComp.qbind (CPComp.unitary (oracleU m n w H)) fun _ => CPComp.qpure (t, .done))
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (out : ζ → CPComp (m * n * w) γ)
    (key : γ → List (Fin n) → Fin m) (test : γ → List (Fin n) → Bool) (V k : ℕ) (z : ζ) (g : γ)
    (acc : List (Fin n)) (t : τ) :
    (CPComp.qbind (cloop st (readStrat Z out key V) (k + 1) (.read z g acc, t))
        fun s => readPost out test s.1) = CPComp.qbind (readPrep (w := w) (key g acc)) fun _ =>
      CPComp.qbind (CPComp.unitary (oracleU m n w H)) fun _ =>
        CPComp.qbind (basisMeas _) fun b => CPComp.qbind (cloop st (readStrat Z out key V) k
          (.read z g (acc ++ [valOf m n w b]), t)) fun s => readPost out test s.1 := by
  simp only [cloop, readStrat, readNext, readObs, hq, CPComp.qbind_assoc, CPComp.qpure_qbind]

/-- **The read phase reads the oracle.** Against a challenger whose queries apply the oracle of
`H` and keep its state, `k` reads from the values `acc` accept with the trace of the input when
the test holds at the values `readChain` of `H`. -/
theorem trace_cloop_readStrat_read (st : τ → QROMEvent c → CPComp (m * n * w) (τ × QROMOut a))
    (H : Fin m → Fin n) (hq : ∀ t, st t .query =
      CPComp.qbind (CPComp.unitary (oracleU m n w H)) fun _ => CPComp.qpure (t, .done))
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (out : ζ → CPComp (m * n * w) γ)
    (key : γ → List (Fin n) → Fin m) (test : γ → List (Fin n) → Bool) (V : ℕ) (z : ζ) (g : γ) :
    ∀ (k : ℕ) (acc : List (Fin n)) (t : τ) (M : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ),
      ((CPComp.qbind (cloop st (readStrat Z out key V) k (.read z g acc, t)) fun s =>
        readPost out test s.1).toQComp.branch true M).trace =
          M.trace * (if test g (readChain H (key g) k acc) then 1 else 0) := by
  intro k
  induction k with
  | zero =>
    intro acc t M
    simp only [cloop, readPost, readChain, CPComp.qpure_qbind, CPComp.toQComp_qpure]
    by_cases h : test g acc = true <;> simp [h, qpure_branch_apply]
  | succ k ih =>
    intro acc t M
    rw [cloop_readStrat_read_succ st H hq]
    refine (trace_readStep H (key g acc) (fun y => CPComp.qbind (cloop st (readStrat Z out key V) k
      (.read z g (acc ++ [y]), t)) fun s => readPost out test s.1) M).trans ?_
    rw [ih (acc ++ [H (key g acc)]) t, (ketDM _).tr_one]
    simp only [readChain, one_mul]
    rfl

/-- The acceptance trace of a bind depends on its continuations only through the traces of
their accepting branches. -/
theorem trace_toQComp_qbind_congr {d : ℕ} {α : Type} (C : CPComp d α) (F G : α → CPComp d Bool)
    (h : ∀ x M, ((F x).toQComp.branch true M).trace = ((G x).toQComp.branch true M).trace)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    ((CPComp.qbind C F).toQComp.branch true M).trace =
      ((CPComp.qbind C G).toQComp.branch true M).trace := by
  simp only [CPComp.toQComp_qbind, qbind_branch_apply]
  rw [trace_tsum (QComp.bind_summable C.toQComp (fun a => (F a).toQComp) true M),
    trace_tsum (QComp.bind_summable C.toQComp (fun a => (G a).toQComp) true M)]
  exact tsum_congr fun x => h x _

/-- **The reads of `readStrat` as reads of the oracle.** Against a challenger with a trivial
register whose queries apply the oracle of `H` and keep its state, the environment `Z` followed
by `V` reads accepts with the probability with which `Z` accepts the test of its outcome at the
values `readChain` of `H`. -/
theorem viewAcc_readStrat (S : QSys Unit τ (QROMEvent c) (QROMOut a) (m * n * w))
    (st : τ → QROMEvent c → CPComp (m * n * w) (τ × QROMOut a))
    (hS : ∀ t e, S.step t e = relabel (Equiv.prodPUnit _).symm (st t e)) (H : Fin m → Fin n)
    (hq : ∀ t, st t .query =
      CPComp.qbind (CPComp.unitary (oracleU m n w H)) fun _ => CPComp.qpure (t, .done))
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (ρ : DensityMatrix (m * n * w))
    (out : ζ → CPComp (m * n * w) γ) (key : γ → List (Fin n) → Fin m)
    (test : γ → List (Fin n) → Bool) (V : ℕ) :
    viewAcc S ⟨readStrat Z out key V, ρ, readPost out test⟩ =
      viewAcc S ⟨Z, ρ, fun z => CPComp.qbind (out z) fun g =>
        CPComp.qpure (test g (readChain H (key g) V []))⟩ := by
  unfold viewAcc
  rw [qview_eq_cloop S st hS, qview_eq_cloop S st hS]
  have hL : (readStrat Z out key V).rounds = Z.rounds + V := rfl
  have hI : (readStrat Z out key V).init = .run Z.init Z.rounds := rfl
  rw [hL, hI, cloop_add, cloop_readStrat_run]
  simp only [CPComp.qbind_assoc, CPComp.qpure_qbind]
  refine prTrue_qbind_congr_trace _ _ _ (fun p M => ?_) _
  cases V with
  | zero => simp [cloop, readPost, readChain, CPComp.qpure_qbind]
  | succ V =>
    rw [cloop_readStrat_zero_succ, CPComp.qbind_assoc]
    refine trace_toQComp_qbind_congr _ _ _ (fun g M' => ?_) M
    rw [trace_cloop_readStrat_read st H hq Z out key test (V + 1) p.1 g (V + 1) [] p.2 M']
    by_cases h : test g (readChain H (key g) (V + 1) []) = true <;>
      simp [h, qpure_branch_apply]

omit [NeZero n] in
/-- The verifier of `protoSig` at the hash of `H` reads `readChain` of `H` at the encoded points
of the verifier. -/
theorem protoSig_verify_hashOf (G : Protocol) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (H : Fin m → Fin n) (x : G.Stmt) (μ : G.Msg) (σ : G.Sig) :
    (protoSig G).verify (hashOf eX eY H) x μ σ = G.verify x μ σ
      ((readChain H (fun l => eX (G.vkey x μ σ (l.map eY.symm))) G.V []).map eY.symm) := by
  simp [protoSig_verify, readVals_hashOf]

/-- **The verifier of `protoSig` as `G.V` queries of a strategy.** The environment `Z` with the
forgery measurement `out`, followed by the reads of the verifier, accepts with the probability
with which `Z` accepts the verifier of `protoSig G` at the hash of `H`. -/
theorem viewAcc_readStrat_protoSig (G : Protocol) (eX : G.Key ≃ Fin m) (eY : G.Ch ≃ Fin n)
    (S : QSys Unit τ (QROMEvent c) (QROMOut a) (m * n * w))
    (st : τ → QROMEvent c → CPComp (m * n * w) (τ × QROMOut a))
    (hS : ∀ t e, S.step t e = relabel (Equiv.prodPUnit _).symm (st t e)) (H : Fin m → Fin n)
    (hq : ∀ t, st t .query =
      CPComp.qbind (CPComp.unitary (oracleU m n w H)) fun _ => CPComp.qpure (t, .done))
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (ρ : DensityMatrix (m * n * w))
    (out : ζ → CPComp (m * n * w) (G.Msg × G.Sig)) (x : G.Stmt) :
    viewAcc S ⟨readStrat Z out (fun f l => eX (G.vkey x f.1 f.2 (l.map eY.symm))) G.V, ρ,
        readPost out fun f l => G.verify x f.1 f.2 (l.map eY.symm)⟩ =
      viewAcc S ⟨Z, ρ, fun z => CPComp.qbind (out z) fun f =>
        CPComp.qpure ((protoSig G).verify (hashOf eX eY H) x f.1 f.2)⟩ := by
  rw [viewAcc_readStrat S st hS H hq]
  simp only [protoSig_verify_hashOf]

end Read

end CatCrypt.Quantum.QROM
