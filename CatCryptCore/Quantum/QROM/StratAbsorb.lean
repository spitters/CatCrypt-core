/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.CompressedSys
public import CatCryptCore.Quantum.QROM.FSAborts
public import CatCryptCore.Quantum.QROM.SigGameStratRead
public import CatCryptCore.Quantum.QROM.AdaptiveModel
public import CatCryptCore.Quantum.QROM.QSysReach
public import CatCryptCore.Quantum.KronNf

/-!
# A signer program absorbed into the environment

The classical challenger `chalRW s₀ sig H` answers the queries of an environment with the
function it holds and runs the read and write program `sig s y` at each round. The absorbing
environment `absorbAcc s₀ sig r K G` runs the program itself against the fixed challenger of
`H`: it keeps a table `p` of the programmed points, routes each query of `G` so that it
answers with `progOracle p H` (the router of `routeAdv`), reads the oracle at a point of
the program by a query on a separate read register, and records each write in the table. A
round with operations takes `r` further activations, and the activations left at the end
are padding reads, so the absorbing environment has `G.strat.rounds + K * r` activations.

## Main definitions

* `absW` — the width of the register of the absorbing environment
* `AbsSt` — its control state
* `absEmb`, `liftCPL`, `liftCPR`, `readIn`, `readOut` — the embedding of the register of
  `G`, the lifts of operations and the read of the oracle on the read register
* `absorbAcc` — the absorbing environment

## Main results

* `absorbAcc_rounds` — the activations of the absorbing environment
* `absorb_loop` — the joint run with the absorbing environment against the fixed challenger
  is the joint run of `G` against the classical challenger, with the final table
* `viewAcc_chalRW_eq_absorb` — routing at the classical challenger

## References

* [Grilo, Hövelmanns, Hülsing, Majenz — Tight adaptive reprogramming in the QROM,
  ASIACRYPT 2021]
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Core CatCrypt.Prob
open CatCrypt.Quantum.ReactiveUC
open _root_.Quantum

noncomputable section

namespace CatCrypt.Quantum.QROM

/-! ## Lifts of operations to a larger register -/

section Lift

variable {d c d' : ℕ} {α : Type}

/-- The operation `C` on the left factor of `Fin (d * c)`, transported along `e`. -/
def liftCPL (e : Fin (d * c) ≃ Fin d') (C : CPComp d α) : CPComp d' α :=
  relabel (finProdFinEquiv.trans e) (C.frame (Fin c))

/-- The operation `C` on the right factor of `Fin (d * c)`, transported along `e`. -/
def liftCPR (e : Fin (d * c) ≃ Fin d') (C : CPComp c α) : CPComp d' α :=
  relabel ((Equiv.prodComm _ _).trans (finProdFinEquiv.trans e)) (C.frame (Fin d))

/-- A lift to the left factor acts on a Kronecker product through its left factor. -/
theorem liftCPL_branch_kr (e : Fin (d * c) ≃ Fin d') (C : CPComp d α) (x : α)
    (M : Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin c) (Fin c) ℂ) :
    (liftCPL e C).toQComp.branch x (kr e M B) = kr e (C.toQComp.branch x M) B := by
  unfold liftCPL kr
  simp only [CPComp.toQComp_branch, relabel_branch, reindexMap_apply, Function.comp_def,
    DSubInstrument.branch_frame_apply, SubInstrument.frame,
    TensorProduct.kronecker_eq_reindex, Matrix.reindex_apply, Matrix.submatrix_submatrix,
    Equiv.symm_apply_apply, Equiv.trans_apply]
  erw [Matrix.submatrix_id_id, MatrixMap.amplify_kronecker]
  rfl

/-- A lift to the right factor acts on a Kronecker product through its right factor. -/
theorem liftCPR_branch_kr (e : Fin (d * c) ≃ Fin d') (C : CPComp c α) (x : α)
    (M : Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin c) (Fin c) ℂ) :
    (liftCPR e C).toQComp.branch x (kr e M B) = kr e M (C.toQComp.branch x B) := by
  unfold liftCPR kr
  simp only [CPComp.toQComp_branch, relabel_branch, reindexMap_apply, Function.comp_def,
    DSubInstrument.branch_frame_apply, SubInstrument.frame,
    TensorProduct.kronecker_eq_reindex, Matrix.reindex_apply, Matrix.submatrix_submatrix,
    Equiv.symm_apply_apply, Equiv.trans_apply]
  rw [show (Matrix.kroneckerMap (· * ·) M B).submatrix
      (fun x => (Equiv.prodComm (Fin c) (Fin d)) x) (fun x => (Equiv.prodComm (Fin c) (Fin d)) x) =
      Matrix.kroneckerMap (· * ·) B M from by ext ⟨a, b⟩ ⟨c, d⟩; simp [mul_comm],
    MatrixMap.amplify_kronecker]
  ext i j
  simp [mul_comm]

end Lift

/-! ## The register of the absorbing environment -/

section Register

variable {m n w : ℕ} [NeZero m] [NeZero n]

/-- The width of the register of the absorbing environment: the register of the environment,
the router ancilla of `routeAdv` and a register for the reads of the signer program. -/
def absW (m n w : ℕ) : ℕ := w * (2 * (m * n)) * (m * n)

variable (m n w) in
/-- The ancilla of the router beside the register of the environment. -/
abbrev absE₁ : Fin (m * n * w * (2 * (m * n))) ≃ Fin (m * n * (w * (2 * (m * n)))) :=
  ancE m n w (2 * (m * n))

variable (m n w) in
/-- The read register beside the routed register. -/
abbrev absE₂ : Fin (m * n * (w * (2 * (m * n))) * (m * n)) ≃ Fin (m * n * absW m n w) :=
  ancE m n (w * (2 * (m * n))) (m * n)

variable (m n) in
/-- The resting state of the read register: the basis state of the point `0` and the value
`0`. -/
def readRest : DensityMatrix (m * n) := ketDM (finProdFinEquiv ((0 : Fin m), (0 : Fin n)))

variable (m n w) in
/-- The embedding of a state of the register of the environment: the router ancilla in
`routeAncState` and the read register at rest. -/
def absEmb (M : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) :
    Matrix (Fin (m * n * absW m n w)) (Fin (m * n * absW m n w)) ℂ :=
  kr (absE₂ m n w) (kr (absE₁ m n w) M (routeAncState m n)) (readRest m n).val

/-- The embedded state as a density matrix. -/
def absEmbDM (ρ : DensityMatrix (m * n * w)) : DensityMatrix (m * n * absW m n w) where
  val := absEmb m n w ρ.val
  psd := kr_posSemidef _ (kr_posSemidef _ ρ.psd routeAncState_posSemidef) (readRest m n).psd
  tr_one := by
    rw [absEmb, trace_kr, trace_kr, ρ.tr_one, trace_routeAncState, (readRest m n).tr_one]
    simp

/-- An operation of the environment on the register of the absorbing environment. -/
def liftG {α : Type} (C : CPComp (m * n * w) α) : CPComp (m * n * absW m n w) α :=
  liftCPL (absE₂ m n w) (liftCPL (absE₁ m n w) C)

/-- The unitary before a routed query at the table `p`: the router. -/
def routePreU (p : Fin m → Option (Fin n)) : Matrix.unitaryGroup (Fin (m * n * absW m n w)) ℂ :=
  liftU (absE₂ m n w) (permUnitary (routePerm (n := n) (w := w) fun x => (p x).isSome))

/-- The unitary after a routed query at the table `p`: the router, then the programmed values
added. -/
def routePostU (p : Fin m → Option (Fin n)) :
    Matrix.unitaryGroup (Fin (m * n * absW m n w)) ℂ :=
  liftU (absE₂ m n w) (permUnitary (routeIn (w := w) p))

variable (m n w) in
/-- The basis states of the register of the absorbing environment: the query part and the work
part of the routed register, and the read register. -/
def absIdx : ((Fin m × Fin n) × Fin (w * (2 * (m * n)))) × (Fin m × Fin n) ≃
    Fin (m * n * absW m n w) :=
  (Equiv.prodCongr (oracleIndex m n (w * (2 * (m * n)))) finProdFinEquiv).trans
    (finProdFinEquiv.trans (absE₂ m n w))

variable (m n w) in
/-- The exchange of the query part of the routed register with the read register. -/
def readSwap : Equiv.Perm (Fin (m * n * absW m n w)) :=
  (absIdx m n w).symm.trans
    ((Equiv.mk (fun t => ((t.2, t.1.2), t.1.1)) (fun t => ((t.2, t.1.2), t.1.1))
      (fun _ => rfl) (fun _ => rfl)).trans (absIdx m n w))

/-- The preparation of a read at the point `x`: the read register is prepared at the point
`x` and the value `0` and exchanged with the query part. -/
def readIn (x : Fin m) : CPComp (m * n * absW m n w) Unit :=
  CPComp.qbind (liftCPR (absE₂ m n w) (CPComp.prep (ketDM (finProdFinEquiv (x, (0 : Fin n))))))
    fun _ => CPComp.unitary (permUnitary (readSwap m n w))

/-- The end of a read: the exchange back, the measurement of the read register, whose value
part is the outcome, and the read register put back at rest. -/
def readOut : CPComp (m * n * absW m n w) (Fin n) :=
  CPComp.qbind (CPComp.unitary (permUnitary (readSwap m n w))) fun _ =>
    liftCPR (absE₂ m n w) (CPComp.qbind (basisMeas (m * n)) fun b =>
      CPComp.qbind (CPComp.prep (readRest m n)) fun _ => CPComp.qpure (finProdFinEquiv.symm b).2)

omit [NeZero m] [NeZero n] in
/-- A lifted operation followed by lifted continuations is the lift of the operation followed by
the continuations. -/
theorem liftG_qbind {α β : Type} (C : CPComp (m * n * w) α) (K : α → CPComp (m * n * w) β) :
    liftG (CPComp.qbind C K) = CPComp.qbind (liftG C) fun x => liftG (K x) := by
  simp only [liftG, liftCPL, CPComp.qbind, SubInstrument.frame_bind, relabel_bind]

omit [NeZero m] [NeZero n] in
/-- A lifted answer is the answer. -/
theorem liftG_qpure {α : Type} (x : α) :
    liftG (m := m) (n := n) (w := w) (CPComp.qpure x) = CPComp.qpure x := by
  simp only [liftG, liftCPL, CPComp.qpure, SubInstrument.frame_pure, relabel_pure]

end Register

/-! ## The absorbing environment -/

section Absorb

variable {m n w c a : ℕ} [NeZero m] [NeZero n] {σ ζ : Type}

/-- The control state of the absorbing environment. `run z s p j`: the environment at `z`
with `j` activations left, the signer state `s` and the table `p` of programmed points;
`qry` after a query of the environment; `rnd` after a round of the environment with the
program `P` of that round; `prog` while `P` runs, with `i` further activations in the
round; `pad` after the last activation of the environment. -/
inductive AbsSt (ζ σ : Type) (m n a : ℕ) where
  /-- The environment at `z` with `j` activations left. -/
  | run (z : ζ) (s : σ) (p : Fin m → Option (Fin n)) (j : ℕ)
  /-- A routed query of the environment. -/
  | qry (z : ζ) (s : σ) (p : Fin m → Option (Fin n)) (j : ℕ)
  /-- A round of the environment with the program `P`. -/
  | rnd (z : ζ) (s : σ) (p : Fin m → Option (Fin n)) (j : ℕ) (P : RWProg m n (σ × Fin a))
  /-- The program `P` runs, with `i` further activations in the round. -/
  | prog (z : ζ) (s : σ) (p : Fin m → Option (Fin n)) (j : ℕ) (P : RWProg m n (σ × Fin a))
      (i : ℕ)
  /-- Padding after the last activation of the environment. -/
  | pad (z : ζ) (s : σ) (p : Fin m → Option (Fin n))

/-- The state of the environment in a control state. -/
def AbsSt.env : AbsSt ζ σ m n a → ζ
  | .run z .. | .qry z .. | .rnd z .. | .prog z .. | .pad z .. => z

/-- The table of programmed points in a control state. -/
def AbsSt.tab : AbsSt ζ σ m n a → (Fin m → Option (Fin n))
  | .run _ _ p _ | .qry _ _ p _ | .rnd _ _ p _ _ | .prog _ _ p _ _ _ | .pad _ _ p => p

/-- The point read by the next operation of a program (`0` when it does not read). -/
def ptOf {α : Type} : RWProg m n α → Fin m
  | .read x _ => x
  | _ => 0

/-- The program after its next operation, with the value `v` read from the oracle at an
unprogrammed point. -/
def progAfter {α : Type} (p : Fin m → Option (Fin n)) : RWProg m n α → Fin n → RWProg m n α
  | .ret r, _ => .ret r
  | .read x k, v => k ((p x).getD v)
  | .write _ _ k, _ => k

/-- The table after the next operation of a program. -/
def tabAfter {α : Type} (p : Fin m → Option (Fin n)) : RWProg m n α → (Fin m → Option (Fin n))
  | .write x v _ => Function.update p x (some v)
  | _ => p

/-- The table after the run of a program against `progOracle p H`. -/
def tabRun {α : Type} (H : Fin m → Fin n) : (Fin m → Option (Fin n)) → RWProg m n α →
    (Fin m → Option (Fin n))
  | p, .ret _ => p
  | p, .read x k => tabRun H p (k (progOracle p H x))
  | p, .write x v k => tabRun H (Function.update p x (some v)) k

/-- The end of a round: the environment observes the answer of the finished program. -/
def absFinish (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) (z : ζ) (s : σ)
    (p : Fin m → Option (Fin n)) (j : ℕ) :
    RWProg m n (σ × Fin a) → CPComp (m * n * absW m n w) (AbsSt ζ σ m n a)
  | .ret r => CPComp.qbind (liftG (G.strat.obs z (.answer r.2))) fun z' =>
      CPComp.qpure (.run z' r.1 p j)
  | _ => CPComp.qpure (.run z s p j)

/-- The choice of the next event of the absorbing environment; every event is a query. -/
def absNext (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (sig : σ → Fin c → RWProg m n (σ × Fin a)) :
    AbsSt ζ σ m n a → CPComp (m * n * absW m n w) (AbsSt ζ σ m n a × QROMEvent c)
  | .run z s p 0 => CPComp.qbind (readIn 0) fun _ => CPComp.qpure (.pad z s p, .query)
  | .run z s p (j + 1) => CPComp.qbind (liftG (G.strat.next z)) fun ze =>
      match ze.2 with
      | .query => CPComp.qbind (CPComp.unitary (routePreU p)) fun _ =>
          CPComp.qpure (.qry ze.1 s p j, .query)
      | .round y => CPComp.qbind (readIn 0) fun _ =>
          CPComp.qpure (.rnd ze.1 s p j (sig s y), .query)
  | .prog z s p j P i => CPComp.qbind (readIn (ptOf P)) fun _ =>
      CPComp.qpure (.prog z s p j P i, .query)
  | st => CPComp.qbind (readIn 0) fun _ => CPComp.qpure (st, .query)

/-- The observation of the absorbing environment. -/
def absObs (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) (r : ℕ) :
    AbsSt ζ σ m n a → QROMOut a → CPComp (m * n * absW m n w) (AbsSt ζ σ m n a)
  | .qry z s p j, _ => CPComp.qbind (CPComp.unitary (routePostU p)) fun _ =>
      CPComp.qbind (liftG (G.strat.obs z .done)) fun z' => CPComp.qpure (.run z' s p j)
  | .rnd z s p j P, _ => CPComp.qbind readOut fun _ =>
      if P.ops = 0 then absFinish G z s p j P else CPComp.qpure (.prog z s p j P (r - 1))
  | .prog z s p j P 0, _ => CPComp.qbind readOut fun v =>
      absFinish G z s (tabAfter p P) j (progAfter p P v)
  | .prog z s p j P (i + 1), _ => CPComp.qbind readOut fun v =>
      CPComp.qpure (.prog z s (tabAfter p P) j (progAfter p P v) i)
  | .pad z s p, _ => CPComp.qbind readOut fun _ => CPComp.qpure (.pad z s p)
  | .run z s p j, _ => CPComp.qpure (.run z s p j)

/-- **The absorbing environment** of the signer program `sig` with at most `r` operations
per round and at most `K` rounds with operations: a query of `G` is a routed query at the
table of programmed points, a round of `G` runs the signer program with its reads as
queries on the read register and its writes as updates of the table, and the acceptance
measurement of `G` acts on the register of `G`. It issues no round. -/
def absorbAcc (s₀ : σ) (sig : σ → Fin c → RWProg m n (σ × Fin a)) (r K : ℕ)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    QStratAcc (AbsSt ζ σ m n a) (QROMEvent c) (QROMOut a) (m * n * absW m n w) where
  strat :=
    { rounds := G.strat.rounds + K * r
      init := .run G.strat.init s₀ (fun _ => none) G.strat.rounds
      next := absNext G sig
      obs := absObs G r }
  init := absEmbDM G.init
  post st := liftG (G.post st.env)

/-- The absorbing environment has the activations of `G` and `r` queries for each of the
`K` rounds with operations. -/
theorem absorbAcc_rounds (s₀ : σ) (sig : σ → Fin c → RWProg m n (σ × Fin a)) (r K : ℕ)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    (absorbAcc s₀ sig r K G).strat.rounds = G.strat.rounds + K * r := rfl

/-- The strategy of the absorbing environment of `G` reads the strategy of `G` only. -/
theorem absorbAcc_strat_congr {σ' ζ' : Type} (s₀ : σ')
    (sig : σ' → Fin c → RWProg m n (σ' × Fin a)) (r K : ℕ)
    (G G' : QStratAcc ζ' (QROMEvent c) (QROMOut a) (m * n * w)) (h : G.strat = G'.strat) :
    (absorbAcc (w := w) s₀ sig r K G).strat = (absorbAcc (w := w) s₀ sig r K G').strat := by
  have hf : ∀ (z : ζ') (s : σ') (p : Fin m → Option (Fin n)) (j : ℕ)
      (Pr : RWProg m n (σ' × Fin a)),
      absFinish (w := w) G z s p j Pr = absFinish (w := w) G' z s p j Pr := by
    intro z s p j Pr
    cases Pr <;> simp only [absFinish, h]
  have hn : absNext (w := w) G sig = absNext (w := w) G' sig := by
    funext st
    cases st <;> simp only [absNext, h]
  have ho : absObs (w := w) (σ := σ') G r = absObs (w := w) G' r := by
    funext st o
    cases st <;> simp only [absObs, h, hf]
  simp only [absorbAcc, hn, ho, h]

/-- Every event of the absorbing environment is a query. -/
theorem absNext_query {σ' ζ' : Type} (G : QStratAcc ζ' (QROMEvent c) (QROMOut a) (m * n * w))
    (sig : σ' → Fin c → RWProg m n (σ' × Fin a)) (z : AbsSt ζ' σ' m n a) :
    absNext (w := w) G sig z =
      CPComp.qbind (absNext (w := w) G sig z) fun p => CPComp.qpure (p.1, QROMEvent.query) := by
  cases z with
  | run z s p j =>
    cases j with
    | zero => simp only [absNext, CPComp.qbind_assoc, CPComp.qpure_qbind]
    | succ j =>
      simp only [absNext, CPComp.qbind_assoc]
      refine congrArg _ (funext fun ze => ?_)
      obtain ⟨z', e⟩ := ze
      cases e <;> simp only [CPComp.qbind_assoc, CPComp.qpure_qbind]
  | qry z s p j => simp only [absNext, CPComp.qbind_assoc, CPComp.qpure_qbind]
  | rnd z s p j P => simp only [absNext, CPComp.qbind_assoc, CPComp.qpure_qbind]
  | prog z s p j P i => simp only [absNext, CPComp.qbind_assoc, CPComp.qpure_qbind]
  | pad z s p => simp only [absNext, CPComp.qbind_assoc, CPComp.qpure_qbind]

end Absorb

/-! ## Simulation of the environment on the embedded register -/

section Sim

variable {m n w c a : ℕ} [NeZero m] [NeZero n] {σ ζ : Type}

/-- A program `F'` on the register of the absorbing environment simulates `F` when it accepts
on every embedded state with the trace with which `F` accepts on the state. -/
def AbsSim (F' : CPComp (m * n * absW m n w) Bool) (F : CPComp (m * n * w) Bool) : Prop :=
  ∀ M, ((F'.toQComp.branch true) (absEmb m n w M)).trace = ((F.toQComp.branch true) M).trace

/-- A lifted operation of the environment acts on the embedded state through the
embedding. -/
theorem liftG_branch_absEmb {α : Type} (C : CPComp (m * n * w) α) (x : α)
    (M : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) :
    (liftG C).toQComp.branch x (absEmb m n w M) = absEmb m n w (C.toQComp.branch x M) := by
  simp only [liftG, absEmb, liftCPL_branch_kr]

/-- A lifted operation followed by simulating continuations simulates the operation followed
by the continuations. -/
theorem absSim_liftG_qbind {α : Type} (C : CPComp (m * n * w) α)
    (F' : α → CPComp (m * n * absW m n w) Bool) (F : α → CPComp (m * n * w) Bool)
    (h : ∀ x, AbsSim (F' x) (F x)) :
    AbsSim (CPComp.qbind (liftG C) F') (CPComp.qbind C F) := by
  intro M
  simp only [CPComp.toQComp_qbind, qbind_branch_apply]
  rw [trace_tsum (QComp.bind_summable (liftG C).toQComp (fun a => (F' a).toQComp) true _),
    trace_tsum (QComp.bind_summable C.toQComp (fun a => (F a).toQComp) true M)]
  exact tsum_congr fun x => by rw [liftG_branch_absEmb]; exact h x _

omit [NeZero m] [NeZero n] in
/-- Conjugation by `V ⊗ 1` acts on a Kronecker product through its left factor. -/
theorem kr_conj_one {d c d' : ℕ} (e : Fin (d * c) ≃ Fin d') (V Y : Matrix (Fin d) (Fin d) ℂ)
    (B : Matrix (Fin c) (Fin c) ℂ) :
    kr e V 1 * kr e Y B * (kr e V 1)ᴴ = kr e (V * Y * Vᴴ) B := by
  rw [kr_conjTranspose, kr_mul, kr_mul, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- **A routed query.** The router, the query to `H` and the router with the programmed
values, followed by a simulating continuation, simulate the query to `progOracle p H`. -/
theorem absSim_route (p : Fin m → Option (Fin n)) (H : Fin m → Fin n)
    (K' : CPComp (m * n * absW m n w) Bool) (K : CPComp (m * n * w) Bool) (h : AbsSim K' K) :
    AbsSim (CPComp.qbind (CPComp.unitary (routePreU p)) fun _ =>
        CPComp.qbind (CPComp.unitary (oracleU m n (absW m n w) H)) fun _ =>
          CPComp.qbind (CPComp.unitary (routePostU p)) fun _ => K')
      (CPComp.qbind (CPComp.unitary (oracleU m n w (progOracle p H))) fun _ => K) := by
  intro M
  set V : Matrix (Fin (m * n * (w * (2 * (m * n))))) (Fin (m * n * (w * (2 * (m * n))))) ℂ :=
    (permUnitary (routeQuery (w := w) p H)).1 with hV
  set Op : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ :=
    (oracleU m n w (progOracle p H)).1 with hOp
  have hO : (oracleU m n (absW m n w) H : Matrix _ _ ℂ) =
      kr (absE₂ m n w) (oracleU m n (w * (2 * (m * n))) H) 1 := oracleU_lift H
  have hprod : (permUnitary (routeIn (w := w) p) : Matrix _ _ ℂ) *
      (oracleU m n (w * (2 * (m * n))) H : Matrix _ _ ℂ) *
      (permUnitary (routePerm (n := n) (w := w) fun x => (p x).isSome) : Matrix _ _ ℂ) = V := by
    rw [oracleU_eq_permUnitary, ← Submonoid.coe_mul, ← Submonoid.coe_mul, permUnitary_mul,
      permUnitary_mul]
    rfl
  have hL : V * kr (absE₁ m n w) M (routeAncState m n) =
      kr (absE₁ m n w) (Op * M) (routeAncState m n) := by
    rw [hV, hOp, oracleU_eq_permUnitary]
    exact routeQuery_mul_kr p H M
  have hR : ∀ X, kr (absE₁ m n w) X (routeAncState m n) * Vᴴ =
      kr (absE₁ m n w) (X * Opᴴ) (routeAncState m n) := by
    intro X
    have h2 := congrArg conjTranspose (routeQuery_mul_kr (w := w) p H Xᴴ)
    rwa [conjTranspose_mul, kr_conjTranspose, kr_conjTranspose, conjTranspose_conjTranspose,
      routeAncState_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      ← oracleU_eq_permUnitary] at h2
  have hstate : (permUnitary (routeIn (w := w) p) : Matrix _ _ ℂ) *
      ((oracleU m n (w * (2 * (m * n))) H : Matrix _ _ ℂ) *
        ((permUnitary (routePerm (n := n) (w := w) fun x => (p x).isSome) : Matrix _ _ ℂ) *
          kr (absE₁ m n w) M (routeAncState m n) *
          (permUnitary (routePerm (n := n) (w := w) fun x => (p x).isSome) : Matrix _ _ ℂ)ᴴ) *
        (oracleU m n (w * (2 * (m * n))) H : Matrix _ _ ℂ)ᴴ) *
      (permUnitary (routeIn (w := w) p) : Matrix _ _ ℂ)ᴴ =
      kr (absE₁ m n w) (Op * M * Opᴴ) (routeAncState m n) := by
    rw [← hR, ← hL, ← hprod]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  simp only [branch_qbind_unit, CPComp.toQComp_unitary, unitaryChannel_branch_apply]
  rw [routePreU, routePostU, liftU_val, liftU_val, hO, absEmb, kr_conj_one, kr_conj_one,
    kr_conj_one, hstate]
  exact h _

omit [NeZero m] [NeZero n] in
/-- The basis states of the absorbing register as basis states of the oracle register. -/
theorem absIdx_apply (q : Fin m × Fin n) (u : Fin (w * (2 * (m * n)))) (r : Fin m × Fin n) :
    absIdx m n w ((q, u), r) =
      oracleIndex m n (absW m n w) (q, finProdFinEquiv (u, finProdFinEquiv r)) := by
  apply Fin.ext
  simp only [absIdx, ancE, oracleIndex, TensorProduct.finProdEquiv, Equiv.trans_apply,
    Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id_eq, finProdFinEquiv_apply_val]
  erw [Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val,
    finProdFinEquiv_apply_val, finProdFinEquiv_apply_val, id_eq, finProdFinEquiv_apply_val,
    finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
  simp only [absW]
  ring

omit [NeZero m] [NeZero n] in
/-- The exchange of the query part with the read register on basis states. -/
theorem readSwap_absIdx (q : Fin m × Fin n) (u : Fin (w * (2 * (m * n)))) (r : Fin m × Fin n) :
    readSwap m n w (absIdx m n w ((q, u), r)) = absIdx m n w ((r, u), q) := by
  simp [readSwap]

omit [NeZero m] in
/-- The oracle of the absorbing register on basis states. -/
theorem oraclePerm_absIdx (H : Fin m → Fin n) (x : Fin m) (y : Fin n)
    (u : Fin (w * (2 * (m * n)))) (r : Fin m × Fin n) :
    oraclePerm m n (absW m n w) H (absIdx m n w (((x, y), u), r)) =
      absIdx m n w (((x, y + H x), u), r) := by
  rw [absIdx_apply, absIdx_apply]
  exact oraclePerm_apply m n (absW m n w) H x y _

omit [NeZero m] in
/-- The query to `H` between two exchanges queries `H` on the read register. -/
theorem readQuery_absIdx (H : Fin m → Fin n) (q : Fin m × Fin n) (u : Fin (w * (2 * (m * n))))
    (x : Fin m) (y : Fin n) :
    (readSwap m n w * oraclePerm m n (absW m n w) H * readSwap m n w)
        (absIdx m n w ((q, u), (x, y))) = absIdx m n w ((q, u), (x, y + H x)) := by
  simp only [Equiv.Perm.mul_apply, readSwap_absIdx, oraclePerm_absIdx]

omit [NeZero m] [NeZero n] in
/-- The entries of a Kronecker product on the absorbing register at basis states. -/
theorem kr_absIdx_apply (A : Matrix (Fin (m * n * (w * (2 * (m * n)))))
      (Fin (m * n * (w * (2 * (m * n))))) ℂ) (B : Matrix (Fin (m * n)) (Fin (m * n)) ℂ)
    (s s' : (Fin m × Fin n) × Fin (w * (2 * (m * n)))) (r r' : Fin m × Fin n) :
    kr (absE₂ m n w) A B (absIdx m n w (s, r)) (absIdx m n w (s', r')) =
      A (oracleIndex m n _ s) (oracleIndex m n _ s') *
        B (finProdFinEquiv r) (finProdFinEquiv r') := by
  simp [kr, absIdx, TensorProduct.kronecker_apply, TensorProduct.finProdEquiv]

omit [NeZero m] in
/-- A read on the read register at rest at the point `x` answers `H x`. -/
theorem readConj_kr (H : Fin m → Fin n) (x : Fin m)
    (A : Matrix (Fin (m * n * (w * (2 * (m * n))))) (Fin (m * n * (w * (2 * (m * n))))) ℂ) :
    (permUnitary (readSwap m n w)).1 * ((oracleU m n (absW m n w) H).1 *
        ((permUnitary (readSwap m n w)).1 *
          kr (absE₂ m n w) A (ketDM (finProdFinEquiv (x, (0 : Fin n)))).val *
          (permUnitary (readSwap m n w)).1ᴴ) * (oracleU m n (absW m n w) H).1ᴴ) *
        (permUnitary (readSwap m n w)).1ᴴ =
      kr (absE₂ m n w) A (ketDM (finProdFinEquiv (x, H x))).val := by
  set π := readSwap m n w * oraclePerm m n (absW m n w) H * readSwap m n w with hπ
  have hU : (permUnitary (readSwap m n w)).1 * (oracleU m n (absW m n w) H).1 *
      (permUnitary (readSwap m n w)).1 = (permUnitary π).1 := by
    rw [oracleU_eq_permUnitary, ← Submonoid.coe_mul, ← Submonoid.coe_mul, permUnitary_mul,
      permUnitary_mul]
  have hL : (permUnitary (readSwap m n w)).1 * ((oracleU m n (absW m n w) H).1 *
        ((permUnitary (readSwap m n w)).1 *
          kr (absE₂ m n w) A (ketDM (finProdFinEquiv (x, (0 : Fin n)))).val *
          (permUnitary (readSwap m n w)).1ᴴ) * (oracleU m n (absW m n w) H).1ᴴ) *
        (permUnitary (readSwap m n w)).1ᴴ =
      (permUnitary π).1 * kr (absE₂ m n w) A (ketDM (finProdFinEquiv (x, (0 : Fin n)))).val *
        (permUnitary π).1ᴴ := by
    rw [← hU]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [hL, permUnitary_conj]
  ext i j
  obtain ⟨⟨s, r⟩, rfl⟩ : ∃ v, π (absIdx m n w v) = i :=
    ⟨(absIdx m n w).symm (π.symm i), by simp⟩
  obtain ⟨⟨s', r'⟩, rfl⟩ : ∃ v, π (absIdx m n w v) = j :=
    ⟨(absIdx m n w).symm (π.symm j), by simp⟩
  obtain ⟨x₁, y₁⟩ := r
  obtain ⟨x₂, y₂⟩ := r'
  rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hπ,
    readQuery_absIdx, readQuery_absIdx, kr_absIdx_apply, kr_absIdx_apply]
  simp [ketDM, diagB, Matrix.diagonal_apply]
  grind

/-- The measurement of the read register at a basis state returns its value part and puts the
register back at rest. -/
theorem readMeas_branch (k : Fin m × Fin n) (v : Fin n) :
    (CPComp.qbind (basisMeas (m * n)) fun b =>
        CPComp.qbind (CPComp.prep (readRest m n)) fun _ =>
          CPComp.qpure (finProdFinEquiv.symm b).2).toQComp.branch v
        (ketDM (finProdFinEquiv k)).val =
      if v = k.2 then (readRest m n).val else 0 := by
  have hB : ∀ b : Fin (m * n), (diagB fun i => decide (i = b)) *
      (ketDM (finProdFinEquiv k)).val * (diagB fun i => decide (i = b))ᴴ =
      if b = finProdFinEquiv k then (ketDM (finProdFinEquiv k)).val else 0 := by
    intro b
    ext i j
    by_cases hb : b = finProdFinEquiv k <;>
      simp [hb, ketDM, diagB, Matrix.mul_apply, Matrix.diagonal_apply] <;> grind
  have hI : ∀ (c : Fin n) (Y : Matrix (Fin (m * n)) (Fin (m * n)) ℂ),
      (CPComp.qbind (CPComp.prep (readRest m n)) fun _ =>
        CPComp.qpure (α := Fin n) c).toQComp.branch v Y =
      if v = c then Y.trace • (readRest m n).val else 0 := by
    intro c Y
    rw [CPComp.toQComp_qbind, qbind_unit_branch]
    simp only [CPComp.toQComp_qpure, qpure_branch_apply, CPComp.toQComp_prep]
    split_ifs <;> rfl
  rw [CPComp.toQComp_qbind, qbind_branch_apply, tsum_fintype]
  simp only [basisMeas, CPComp.toQComp_ofKraus, QComp.ofKraus_branch, hI, hB]
  rw [Finset.sum_eq_single (finProdFinEquiv k)]
  · simp [(ketDM (finProdFinEquiv k)).tr_one]
  · intro b _ hb
    simp [hb]
  · simp

/-- **A read on the read register.** The preparation of a read at `x`, the query to `H` and
the end of the read return `H x` and leave the embedded state unchanged. -/
theorem absSim_read (H : Fin m → Fin n) (x : Fin m)
    (K' : Fin n → CPComp (m * n * absW m n w) Bool) (K : CPComp (m * n * w) Bool)
    (h : AbsSim (K' (H x)) K) :
    AbsSim (CPComp.qbind (readIn x) fun _ =>
        CPComp.qbind (CPComp.unitary (oracleU m n (absW m n w) H)) fun _ =>
          CPComp.qbind readOut K') K := by
  intro M
  set A := kr (absE₁ m n w) M (routeAncState m n) with hA
  have hIn : (readIn x).toQComp.branch () (absEmb m n w M) =
      (permUnitary (readSwap m n w)).1 *
        kr (absE₂ m n w) A (ketDM (finProdFinEquiv (x, (0 : Fin n)))).val *
        (permUnitary (readSwap m n w)).1ᴴ := by
    rw [readIn, CPComp.toQComp_qbind, qbind_unit_branch, absEmb, liftCPR_branch_kr]
    simp only [CPComp.toQComp_unitary, unitaryChannel_branch_apply, CPComp.toQComp_prep]
    have hP : (QComp.prep (ketDM (finProdFinEquiv (x, (0 : Fin n))))).branch ()
        (readRest m n).val = (ketDM (finProdFinEquiv (x, (0 : Fin n)))).val := by
      change (readRest m n).val.trace • (ketDM (finProdFinEquiv (x, (0 : Fin n)))).val = _
      rw [(readRest m n).tr_one, one_smul]
    rw [hP]
  have hZ : ∀ v, (K' v).toQComp.branch true (kr (absE₂ m n w) A 0) = 0 := by
    intro v
    rw [show kr (absE₂ m n w) A (0 : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) = 0 by
      ext i j; simp [kr, TensorProduct.kronecker_apply]]
    exact map_zero _
  rw [readOut, CPComp.qbind_assoc]
  simp only [branch_qbind_unit, CPComp.toQComp_unitary, unitaryChannel_branch_apply]
  rw [hIn, readConj_kr, CPComp.toQComp_qbind, qbind_branch_apply, tsum_fintype,
    Finset.sum_eq_single (H x)]
  · rw [liftCPR_branch_kr, readMeas_branch]
    simp only [↓reduceIte]
    exact h M
  · intro v _ hv
    rw [liftCPR_branch_kr, readMeas_branch]
    simp only [hv, ↓reduceIte]
    exact hZ v
  · simp

omit [NeZero m] [NeZero n] in
/-- The table after a write programs the written point. -/
theorem progOracle_update (p : Fin m → Option (Fin n)) (H : Fin m → Fin n) (x : Fin m)
    (v : Fin n) :
    progOracle (Function.update p x (some v)) H = Function.update (progOracle p H) x v := by
  funext y
  by_cases hy : y = x
  · subst hy; simp [progOracle]
  · simp [progOracle, Function.update_of_ne hy]

omit [NeZero m] [NeZero n] in
/-- The table after the run of a program defines the function after the run. -/
theorem progOracle_tabRun {α : Type} (H : Fin m → Fin n) :
    ∀ (P : RWProg m n α) (p : Fin m → Option (Fin n)),
      progOracle (tabRun H p P) H = (P.run (progOracle p H)).2 := by
  intro P
  induction P with
  | ret r => intro p; rfl
  | read x k ih => intro p; simp only [tabRun, RWProg.run, ih]
  | write x v k ih => intro p; simp only [tabRun, RWProg.run, ih, progOracle_update]

/-- The step of the fixed challenger at the register of the absorbing environment. -/
abbrev absFixStep (H : Fin m → Fin n) (f : Fin c → Fin a) :=
  chalStep (w := absW m n w) (fun _ : Unit => H) (fun _ => f) (fun _ _ => ())

/-- The step of the classical challenger of `sig`. -/
abbrev absRWStep (sig : σ → Fin c → RWProg m n (σ × Fin a)) :=
  chalStep (w := w) (fun t : σ × (Fin m → Fin n) => t.2)
    (fun t y => ((sig t.1 y).run t.2).1.2)
    (fun t y => (((sig t.1 y).run t.2).1.1, ((sig t.1 y).run t.2).2))

/-- A lifted measurement of the environment simulates the measurement. -/
theorem absSim_liftG (C : CPComp (m * n * w) Bool) : AbsSim (liftG C) C := by
  intro M
  rw [liftG_branch_absEmb, absEmb, trace_kr, trace_kr, trace_routeAncState, (readRest m n).tr_one]
  simp

/-- **A read on the read register, on the embedded state.** The preparation of a read at `x`,
the query to `H` and the end of the read act on an embedded state as the continuation at
`H x`. -/
theorem read_branch_absEmb (H : Fin m → Fin n) (x : Fin m)
    (K' : Fin n → CPComp (m * n * absW m n w) Bool)
    (M : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) :
    (CPComp.qbind (readIn x) fun _ =>
        CPComp.qbind (CPComp.unitary (oracleU m n (absW m n w) H)) fun _ =>
          CPComp.qbind readOut K').toQComp.branch true (absEmb m n w M) =
      (K' (H x)).toQComp.branch true (absEmb m n w M) := by
  have hIn : (readIn x).toQComp.branch () (absEmb m n w M) =
      (permUnitary (readSwap m n w)).1 *
        kr (absE₂ m n w) (kr (absE₁ m n w) M (routeAncState m n))
          (ketDM (finProdFinEquiv (x, (0 : Fin n)))).val *
        (permUnitary (readSwap m n w)).1ᴴ := by
    rw [readIn, CPComp.toQComp_qbind, qbind_unit_branch, absEmb, liftCPR_branch_kr]
    simp only [CPComp.toQComp_unitary, unitaryChannel_branch_apply, CPComp.toQComp_prep]
    have hP : (QComp.prep (ketDM (finProdFinEquiv (x, (0 : Fin n))))).branch ()
        (readRest m n).val = (ketDM (finProdFinEquiv (x, (0 : Fin n)))).val := by
      change (readRest m n).val.trace • (ketDM (finProdFinEquiv (x, (0 : Fin n)))).val = _
      rw [(readRest m n).tr_one, one_smul]
    rw [hP]
  have hZ : ∀ v, (K' v).toQComp.branch true
      (kr (absE₂ m n w) (kr (absE₁ m n w) M (routeAncState m n)) 0) = 0 := by
    intro v
    rw [show kr (absE₂ m n w) (kr (absE₁ m n w) M (routeAncState m n))
        (0 : Matrix (Fin (m * n)) (Fin (m * n)) ℂ) = 0 by
      ext i j; simp [kr, TensorProduct.kronecker_apply]]
    exact map_zero _
  rw [readOut, CPComp.qbind_assoc]
  simp only [branch_qbind_unit, CPComp.toQComp_unitary, unitaryChannel_branch_apply]
  rw [hIn, readConj_kr, CPComp.toQComp_qbind, qbind_branch_apply, tsum_fintype,
    Finset.sum_eq_single (H x)]
  · rw [liftCPR_branch_kr, readMeas_branch]
    simp only [↓reduceIte]
    rfl
  · intro v _ hv
    rw [liftCPR_branch_kr, readMeas_branch]
    simp only [hv, ↓reduceIte]
    exact hZ v
  · simp

omit [NeZero n] in
/-- One operation of a program keeps its final table and its result against the programmed
oracle and lowers its number of operations. -/
theorem progAfter_step {α : Type} (H : Fin m → Fin n) (p : Fin m → Option (Fin n))
    (P : RWProg m n α) :
    tabRun H (tabAfter p P) (progAfter p P (H (ptOf P))) = tabRun H p P ∧
      ((progAfter p P (H (ptOf P))).run (progOracle (tabAfter p P) H)).1 =
        (P.run (progOracle p H)).1 ∧
      (progAfter p P (H (ptOf P))).ops ≤ P.ops - 1 := by
  cases P with
  | ret r => simp [progAfter, tabAfter, tabRun, RWProg.run, RWProg.ops]
  | read x k =>
    refine ⟨rfl, rfl, ?_⟩
    simp only [progAfter, RWProg.ops, Nat.add_sub_cancel]
    exact Finset.le_sup (f := fun v => (k v).ops) (Finset.mem_univ _)
  | write x v k =>
    refine ⟨rfl, ?_, by simp [progAfter, RWProg.ops]⟩
    simp only [progAfter, tabAfter, RWProg.run, progOracle_update]

omit [NeZero n] in
/-- The last operation of a program ends in its result, with its final table. -/
theorem progAfter_last {α : Type} (H : Fin m → Fin n) (p : Fin m → Option (Fin n))
    (P : RWProg m n α) (hP : P.ops ≤ 1) :
    progAfter p P (H (ptOf P)) = .ret (P.run (progOracle p H)).1 ∧
      tabAfter p P = tabRun H p P := by
  obtain ⟨h1, h2, h3⟩ := progAfter_step H p P
  generalize progAfter p P (H (ptOf P)) = P' at h1 h2 h3 ⊢
  cases P' with
  | ret r' =>
    simp only [tabRun, RWProg.run] at h1 h2
    exact ⟨congrArg _ h2, h1⟩
  | read x k => simp only [RWProg.ops] at h3; omega
  | write x v k => simp only [RWProg.ops] at h3; omega

/-- The padding activations keep the embedded state and the control state. -/
theorem absSim_pad (s₀ : σ) (sig : σ → Fin c → RWProg m n (σ × Fin a)) (r K : ℕ)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) (H : Fin m → Fin n)
    (f : Fin c → Fin a) (Q : ζ → (Fin m → Option (Fin n)) → CPComp (m * n * w) Bool) :
    ∀ (k : ℕ) (z : ζ) (s : σ) (p : Fin m → Option (Fin n)),
      AbsSim (CPComp.qbind (cloop (absFixStep (w := w) H f) (absorbAcc s₀ sig r K G).strat k
          (.pad z s p, ())) fun c => liftG (Q c.1.env c.1.tab)) (Q z p) := by
  intro k
  induction k with
  | zero =>
    intro z s p
    simp only [cloop, CPComp.qpure_qbind, AbsSt.env, AbsSt.tab]
    exact absSim_liftG _
  | succ k ih =>
    intro z s p
    simp only [cloop, absorbAcc, absNext, absObs, absFixStep, chalStep, CPComp.qbind_assoc,
      CPComp.qpure_qbind]
    exact absSim_read H 0 _ _ (ih z s p)

/-- **The run of a program in the absorbing environment.** The `i + 1` activations of a
round whose program `P` has at most `i + 1` operations end in the answer of `P` against
`progOracle p H`, with the table `tabRun H p P`, on every embedded state. -/
theorem absorb_prog (s₀ : σ) (sig : σ → Fin c → RWProg m n (σ × Fin a)) (r K : ℕ)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) (H : Fin m → Fin n)
    (f : Fin c → Fin a) (z : ζ) (s : σ) (j : ℕ)
    (Kc : AbsSt ζ σ m n a × Unit → CPComp (m * n * absW m n w) Bool) :
    ∀ (i : ℕ) (P : RWProg m n (σ × Fin a)) (p : Fin m → Option (Fin n)), P.ops ≤ i + 1 →
      ∀ M, (((CPComp.qbind (cloop (absFixStep (w := w) H f) (absorbAcc s₀ sig r K G).strat
          (i + 1) (.prog z s p j P i, ())) Kc).toQComp.branch true) (absEmb m n w M)).trace =
        (((CPComp.qbind (absFinish G z s (tabRun H p P) j
          (.ret (P.run (progOracle p H)).1)) fun st => Kc (st, ())).toQComp.branch true)
            (absEmb m n w M)).trace := by
  intro i
  induction i with
  | zero =>
    intro P p hP M
    simp only [cloop, absorbAcc, absNext, absObs, absFixStep, chalStep, CPComp.qbind_assoc,
      CPComp.qpure_qbind]
    rw [read_branch_absEmb]
    rw [(progAfter_last H p P hP).1, (progAfter_last H p P hP).2]
  | succ i ih =>
    intro P p hP M
    rw [cloop.eq_2]
    simp only [absorbAcc, absNext, absObs, absFixStep, chalStep, CPComp.qbind_assoc,
      CPComp.qpure_qbind]
    rw [read_branch_absEmb]
    obtain ⟨h1, h2, h3⟩ := progAfter_step H p P
    refine (ih (progAfter p P (H (ptOf P))) (tabAfter p P) (by omega) M).trans ?_
    rw [h1, h2]

/-- **The joint run with the absorbing environment.** From the control state `run z s p j`
with `k = j + K' * r` activations left, `Φ s ≤ K'`, against the fixed challenger of `H`,
followed by a measurement `Q` of the environment state and the final table, the absorbing
environment simulates the run of `j` activations of `G` against the classical challenger
from the function `progOracle p H`, followed by `Q` at the final function. -/
theorem absorb_loop (s₀ : σ) (sig : σ → Fin c → RWProg m n (σ × Fin a)) (r K : ℕ)
    (Φ : σ → ℕ) (hr : ∀ s y, (sig s y).ops ≤ r)
    (hΦ : ∀ s y H, (sig s y).ops ≠ 0 → Φ ((sig s y).run H).1.1 < Φ s)
    (hΦ' : ∀ s y H, Φ ((sig s y).run H).1.1 ≤ Φ s)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) (H : Fin m → Fin n)
    (f : Fin c → Fin a) (Q : ζ → (Fin m → Fin n) → CPComp (m * n * w) Bool) :
    ∀ (j : ℕ) (z : ζ) (s : σ) (p : Fin m → Option (Fin n)) (K' k : ℕ), Φ s ≤ K' →
      k = j + K' * r →
      AbsSim (CPComp.qbind (cloop (absFixStep (w := w) H f) (absorbAcc s₀ sig r K G).strat k
          (.run z s p j, ())) fun c => liftG (Q c.1.env (progOracle c.1.tab H)))
        (CPComp.qbind (cloop (absRWStep (w := w) sig) G.strat j (z, (s, progOracle p H)))
          fun c => Q c.1 c.2.2) := by
  intro j
  induction j with
  | zero =>
    intro z s p K' k hK hk
    cases k with
    | zero =>
      simp only [cloop, CPComp.qpure_qbind, AbsSt.env, AbsSt.tab]
      exact absSim_liftG _
    | succ k =>
      simp only [cloop, absorbAcc, absNext, absObs, absFixStep, chalStep, CPComp.qbind_assoc,
        CPComp.qpure_qbind]
      exact absSim_read H 0 _ _
        (absSim_pad s₀ sig r K G H f (fun z p => Q z (progOracle p H)) k z s p)
  | succ j ih =>
    intro z s p K' k hK hk
    obtain ⟨k, rfl⟩ : ∃ k₀, k = k₀ + 1 := ⟨j + K' * r, by omega⟩
    simp only [cloop, absorbAcc, absNext, CPComp.qbind_assoc]
    refine absSim_liftG_qbind _ _ _ fun ze => ?_
    obtain ⟨z₁, e⟩ := ze
    cases e with
    | query =>
      simp only [absObs, absFixStep, absRWStep, chalStep, CPComp.qbind_assoc, CPComp.qpure_qbind]
      refine absSim_route p H _ _ (absSim_liftG_qbind _ _ _ fun z' => ?_)
      exact ih z' s p K' k hK (by omega)
    | round y =>
      have h1 := hΦ s y (progOracle p H)
      have h2 := hΦ' s y (progOracle p H)
      have h3 := hr s y
      simp only [absObs, absFixStep, absRWStep, chalStep, CPComp.qbind_assoc, CPComp.qpure_qbind]
      refine absSim_read H 0 _ _ ?_
      generalize sig s y = P at *
      by_cases hP : P.ops = 0
      · cases P with
        | ret r =>
          simp only [RWProg.ops, ↓reduceIte, absFinish, RWProg.run, CPComp.qbind_assoc,
            CPComp.qpure_qbind]
          refine absSim_liftG_qbind _ _ _ fun z' => ?_
          exact ih z' r.1 p K' k (h2.trans hK) (by omega)
        | read x k => simp [RWProg.ops] at hP
        | write x v k => simp [RWProg.ops] at hP
      · have hlt := h1 hP
        obtain ⟨K'', rfl⟩ : ∃ K'', K' = K'' + 1 := ⟨K' - 1, by omega⟩
        have hk' : k = (r - 1 + 1) + (j + K'' * r) := by rw [Nat.succ_mul] at hk; omega
        simp only [hP, ↓reduceIte, CPComp.qpure_qbind]
        rw [hk', cloop_add, CPComp.qbind_assoc]
        intro M
        refine (absorb_prog s₀ sig r K G H f z₁ s j _ (r - 1) P p (by omega) M).trans ?_
        simp only [absFinish, CPComp.qbind_assoc, CPComp.qpure_qbind]
        refine absSim_liftG_qbind _ _ _ (fun z' => ?_) M
        have hI := ih z' (P.run (progOracle p H)).1.1 (tabRun H p P) K'' (j + K'' * r)
          (by omega) rfl
        rwa [progOracle_tabRun] at hI

/-- **Routing at the classical challenger.** The view of `G` against the classical
challenger of `sig` and `H` is the view of the absorbing environment against the fixed
challenger of `H`. -/
theorem viewAcc_chalRW_eq_absorb (s₀ : σ) (sig : σ → Fin c → RWProg m n (σ × Fin a))
    (r K : ℕ) (Φ : σ → ℕ) (hr : ∀ s y, (sig s y).ops ≤ r)
    (hΦ : ∀ s y H, (sig s y).ops ≠ 0 → Φ ((sig s y).run H).1.1 < Φ s)
    (hΦ' : ∀ s y H, Φ ((sig s y).run H).1.1 ≤ Φ s) (h0 : Φ s₀ ≤ K)
    (f : Fin c → Fin a) (H : Fin m → Fin n)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    viewAcc (chalRW (w := w) s₀ sig H) G =
      viewAcc (fixedSys (w := absW m n w) H f) (absorbAcc s₀ sig r K G) := by
  have hL := absorb_loop s₀ sig r K Φ hr hΦ hΦ' G H f (fun z _ => G.post z) G.strat.rounds
    G.strat.init s₀ (fun _ => none) K (G.strat.rounds + K * r) h0 rfl G.init.val
  have hp : progOracle (fun _ : Fin m => (none : Option (Fin n))) H = H := rfl
  rw [hp] at hL
  unfold viewAcc
  rw [qview_eq_cloop _ (absRWStep (w := w) sig) (fun _ _ => rfl),
    qview_eq_cloop _ (absFixStep (w := w) H f) (fun _ _ => rfl)]
  simp only [CPComp.qbind_assoc, CPComp.qpure_qbind]
  simp only [CPComp.prTrue, prTrue_Q]
  exact congrArg (fun x : ℂ => ENNReal.ofReal x.re) hL.symm

end Sim

end CatCrypt.Quantum.QROM
