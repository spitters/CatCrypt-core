/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.SigGameStratRead
public import CatCryptCore.Quantum.QROM.StratFinite
public import Mathlib.Data.Set.Finite.List

/-!
# The reads of the verifier with a read counter

The strategy `decStrat` is `readStrat` whose read state carries the number of reads left: each
read measures the value register and decrements the counter, and a read with no read left
appends nothing. Against the oracle `H`, the acceptance of `decStrat` is that of `Z` followed
by the classical test of the values `readChain` of `H` (`viewAcc_decStrat`), as for
`readStrat`. The log of the rounds commutes with the read phase (`viewAcc_logged_decStrat`),
and the control states with bounded counters form a finite set closed under the steps.

## Main definitions

* `DecSt`, `decStrat`, `decPost` — the strategy with counted read rounds and its final test
* `logDec` — the logged state of `decStrat` as a state of `decStrat` of the logged environment
* `decInv` — the control states with bounded counters

## Main results

* `cloop_decStrat_run` — the run phase of the extended strategy is the run of `Z`
* `trace_cloop_decStrat_read` — `k` reads with `k` reads left read the oracle
* `viewAcc_decStrat` — the reads of the verifier as counted queries of a strategy
* `viewAcc_logged_decStrat` — the logged read phase is the read phase of the logged environment
* `decInv_finite`, `decInv_init`, `decNext_branch_inv`, `decObs_branch_inv` — the invariant
  is finite, holds initially and is closed under the steps
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Core CatCrypt.Prob
open CatCrypt.Quantum.ReactiveUC CatCrypt.Crypto.FiatShamirROM

noncomputable section

namespace CatCrypt.Quantum.QROM

section Dec

variable {m n w c a : ℕ} [NeZero n] [NeZero w] {ζ γ τ : Type}

/-- The state of a strategy that runs an environment and then reads the oracle a bounded number
of times: `run z j` with `j` activations of the environment left at its state `z`, and
`read z g acc i` after the measured outcome `g` with the values `acc` read so far and `i` reads
left. -/
inductive DecSt (ζ γ : Type) (n : ℕ) where
  /-- The environment at the state `z` with `j` activations left. -/
  | run (z : ζ) (j : ℕ)
  /-- The read phase after the outcome `g`, with the values `acc` read and `i` reads left. -/
  | read (z : ζ) (g : γ) (acc : List (Fin n)) (i : ℕ)

/-- The choice of the next event of `decStrat`: an activation of `Z` in the run phase; at its
end the measurement `out` of the outcome, which starts `V` reads, and in the read phase the
preparation of the query at the point `key g acc` followed by a query. -/
def decNext (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (out : ζ → CPComp (m * n * w) γ) (key : γ → List (Fin n) → Fin m) (V : ℕ) :
    DecSt ζ γ n → CPComp (m * n * w) (DecSt ζ γ n × QROMEvent c)
  | .run z (j + 1) => CPComp.qbind (Z.next z) fun p => CPComp.qpure (.run p.1 (j + 1), p.2)
  | .run z 0 => CPComp.qbind (out z) fun g => CPComp.qbind (readPrep (w := w) (key g [])) fun _ =>
      CPComp.qpure (.read z g [] V, .query)
  | .read z g acc i => CPComp.qbind (readPrep (w := w) (key g acc)) fun _ =>
      CPComp.qpure (.read z g acc i, .query)

/-- The observation of an output by `decStrat`: the observation of `Z` in the run phase; in the
read phase with a read left, the measurement of the computational basis and the value register
of its outcome appended to the values read, with one read less; with no read left, no change. -/
def decObs (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    DecSt ζ γ n → QROMOut a → CPComp (m * n * w) (DecSt ζ γ n)
  | .run z (j + 1), o => CPComp.qbind (Z.obs z o) fun z' => CPComp.qpure (.run z' j)
  | .run z 0, _ => CPComp.qpure (.run z 0)
  | .read z g acc (i + 1), _ => CPComp.qbind (basisMeas _) fun b =>
      CPComp.qpure (.read z g (acc ++ [valOf m n w b]) i)
  | .read z g acc 0, _ => CPComp.qpure (.read z g acc 0)

/-- **The environment `Z` followed by `V` counted reads of the oracle.** It runs `Z`, measures
the outcome `g` by `out`, and reads the oracle at `V` points by queries, the point of read `i`
being `key g acc` at the values `acc` read before; the read state counts the reads left. -/
def decStrat (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (out : ζ → CPComp (m * n * w) γ) (key : γ → List (Fin n) → Fin m) (V : ℕ) :
    QStrat (DecSt ζ γ n) (QROMEvent c) (QROMOut a) (m * n * w) where
  rounds := Z.rounds + V
  init := .run Z.init Z.rounds
  next := decNext Z out key V
  obs := decObs Z

/-- The acceptance measurement of `decStrat`: the test of the outcome and the values read; with
no read the outcome is measured first. -/
def decPost (out : ζ → CPComp (m * n * w) γ) (test : γ → List (Fin n) → Bool) :
    DecSt ζ γ n → CPComp (m * n * w) Bool
  | .run z _ => CPComp.qbind (out z) fun g => CPComp.qpure (test g [])
  | .read _ g acc _ => CPComp.qpure (test g acc)

/-- The run phase of `decStrat` is the run of `Z`. -/
theorem cloop_decStrat_run (st : τ → QROMEvent c → CPComp (m * n * w) (τ × QROMOut a))
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (out : ζ → CPComp (m * n * w) γ)
    (key : γ → List (Fin n) → Fin m) (V : ℕ) :
    ∀ (k : ℕ) (z : ζ) (t : τ), cloop st (decStrat Z out key V) k (.run z k, t) =
      CPComp.qbind (cloop st Z k (z, t)) fun p => CPComp.qpure (.run p.1 0, p.2) := by
  intro k
  induction k with
  | zero => intro z t; simp only [cloop, CPComp.qpure_qbind]
  | succ k ih =>
    intro z t
    have hN : ∀ s, (decStrat Z out key V).next s = decNext Z out key V s := fun _ => rfl
    have hO : ∀ s o, (decStrat Z out key V).obs s o = decObs Z s o := fun _ _ => rfl
    simp only [cloop, hN, hO, decNext, decObs, ih, CPComp.qbind_assoc, CPComp.qpure_qbind]

/-- From the end of the run phase, `k + 1` more activations measure the outcome and then run the
read phase with `V` reads left. -/
theorem cloop_decStrat_zero_succ (st : τ → QROMEvent c → CPComp (m * n * w) (τ × QROMOut a))
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (out : ζ → CPComp (m * n * w) γ)
    (key : γ → List (Fin n) → Fin m) (V k : ℕ) (z : ζ) (t : τ) :
    cloop st (decStrat Z out key V) (k + 1) (.run z 0, t) = CPComp.qbind (out z) fun g =>
      cloop st (decStrat Z out key V) (k + 1) (.read z g [] V, t) := by
  simp only [cloop, decStrat, decNext, CPComp.qbind_assoc, CPComp.qpure_qbind]

/-- One activation of the read phase with a read left: the preparation of the query at the next
point, the query, and the measurement of the computational basis. -/
theorem cloop_decStrat_read_succ (st : τ → QROMEvent c → CPComp (m * n * w) (τ × QROMOut a))
    (H : Fin m → Fin n) (hq : ∀ t, st t .query =
      CPComp.qbind (CPComp.unitary (oracleU m n w H)) fun _ => CPComp.qpure (t, .done))
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (out : ζ → CPComp (m * n * w) γ)
    (key : γ → List (Fin n) → Fin m) (test : γ → List (Fin n) → Bool) (V k i : ℕ) (z : ζ)
    (g : γ) (acc : List (Fin n)) (t : τ) :
    (CPComp.qbind (cloop st (decStrat Z out key V) (k + 1) (.read z g acc (i + 1), t))
        fun s => decPost out test s.1) = CPComp.qbind (readPrep (w := w) (key g acc)) fun _ =>
      CPComp.qbind (CPComp.unitary (oracleU m n w H)) fun _ =>
        CPComp.qbind (basisMeas _) fun b => CPComp.qbind (cloop st (decStrat Z out key V) k
          (.read z g (acc ++ [valOf m n w b]) i, t)) fun s => decPost out test s.1 := by
  simp only [cloop, decStrat, decNext, decObs, hq, CPComp.qbind_assoc, CPComp.qpure_qbind]

/-- **The counted read phase reads the oracle.** Against a challenger whose queries apply the
oracle of `H` and keep its state, `k` reads with `k` reads left from the values `acc` accept
with the trace of the input when the test holds at the values `readChain` of `H`. -/
theorem trace_cloop_decStrat_read (st : τ → QROMEvent c → CPComp (m * n * w) (τ × QROMOut a))
    (H : Fin m → Fin n) (hq : ∀ t, st t .query =
      CPComp.qbind (CPComp.unitary (oracleU m n w H)) fun _ => CPComp.qpure (t, .done))
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (out : ζ → CPComp (m * n * w) γ)
    (key : γ → List (Fin n) → Fin m) (test : γ → List (Fin n) → Bool) (V : ℕ) (z : ζ) (g : γ) :
    ∀ (k : ℕ) (acc : List (Fin n)) (t : τ) (M : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ),
      ((CPComp.qbind (cloop st (decStrat Z out key V) k (.read z g acc k, t)) fun s =>
        decPost out test s.1).toQComp.branch true M).trace =
          M.trace * (if test g (readChain H (key g) k acc) then 1 else 0) := by
  intro k
  induction k with
  | zero =>
    intro acc t M
    simp only [cloop, decPost, readChain, CPComp.qpure_qbind, CPComp.toQComp_qpure]
    by_cases h : test g acc = true <;> simp [h, qpure_branch_apply]
  | succ k ih =>
    intro acc t M
    rw [cloop_decStrat_read_succ st H hq]
    refine (trace_readStep H (key g acc) (fun y => CPComp.qbind (cloop st (decStrat Z out key V) k
      (.read z g (acc ++ [y]) k, t)) fun s => decPost out test s.1) M).trans ?_
    rw [ih (acc ++ [H (key g acc)]) t, (ketDM _).tr_one]
    simp only [readChain, one_mul]
    rfl

/-- **The reads of `decStrat` as reads of the oracle.** Against a challenger with a trivial
register whose queries apply the oracle of `H` and keep its state, the environment `Z` followed
by `V` counted reads accepts with the probability with which `Z` accepts the test of its outcome
at the values `readChain` of `H`. -/
theorem viewAcc_decStrat (S : QSys Unit τ (QROMEvent c) (QROMOut a) (m * n * w))
    (st : τ → QROMEvent c → CPComp (m * n * w) (τ × QROMOut a))
    (hS : ∀ t e, S.step t e = relabel (Equiv.prodPUnit _).symm (st t e)) (H : Fin m → Fin n)
    (hq : ∀ t, st t .query =
      CPComp.qbind (CPComp.unitary (oracleU m n w H)) fun _ => CPComp.qpure (t, .done))
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (ρ : DensityMatrix (m * n * w))
    (out : ζ → CPComp (m * n * w) γ) (key : γ → List (Fin n) → Fin m)
    (test : γ → List (Fin n) → Bool) (V : ℕ) :
    viewAcc S ⟨decStrat Z out key V, ρ, decPost out test⟩ =
      viewAcc S ⟨Z, ρ, fun z => CPComp.qbind (out z) fun g =>
        CPComp.qpure (test g (readChain H (key g) V []))⟩ := by
  unfold viewAcc
  rw [qview_eq_cloop S st hS, qview_eq_cloop S st hS]
  have hL : (decStrat Z out key V).rounds = Z.rounds + V := rfl
  have hI : (decStrat Z out key V).init = .run Z.init Z.rounds := rfl
  rw [hL, hI, cloop_add, cloop_decStrat_run]
  simp only [CPComp.qbind_assoc, CPComp.qpure_qbind]
  refine prTrue_qbind_congr_trace _ _ _ (fun p M => ?_) _
  cases V with
  | zero => simp [cloop, decPost, readChain, CPComp.qpure_qbind]
  | succ V =>
    rw [cloop_decStrat_zero_succ, CPComp.qbind_assoc]
    refine trace_toQComp_qbind_congr _ _ _ (fun g M' => ?_) M
    rw [trace_cloop_decStrat_read st H hq Z out key test (V + 1) p.1 g (V + 1) [] p.2 M']
    by_cases h : test g (readChain H (key g) (V + 1) []) = true <;>
      simp [h, qpure_branch_apply]

end Dec

section Log

open _root_.Quantum

variable {m n w c a : ℕ} [NeZero n] [NeZero w] {ζ γ τ R : Type} [Fintype R] [DecidableEq R]

/-- The control state of the logged `decStrat` read as a state of `decStrat` of the logged
environment: the log joins the state of the environment and the measured outcome. -/
def logDec : DecSt ζ γ n × List (Fin c) → DecSt (ζ × List (Fin c)) (γ × List (Fin c)) n
  | (.run z j, l) => .run (z, l) j
  | (.read z g acc i, l) => .read (z, l) (g, l) acc i

/-- **The logged read phase is the read phase of the logged environment.** The logged
`decStrat Z out key V` accepts as `decStrat` of the logged `Z`, whose outcome carries the log,
when the acceptance measurements agree along `logDec`. -/
theorem viewAcc_logged_decStrat (S : QSys R τ (QROMEvent c) (QROMOut a) (m * n * w))
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (ρ : DensityMatrix (m * n * w))
    (out : ζ → CPComp (m * n * w) γ) (key : γ → List (Fin n) → Fin m) (V : ℕ)
    (post : DecSt ζ γ n × List (Fin c) → CPComp (m * n * w) Bool)
    (post' : DecSt (ζ × List (Fin c)) (γ × List (Fin c)) n → CPComp (m * n * w) Bool)
    (hp : ∀ s, post s = post' (logDec s)) :
    viewAcc S ⟨loggedStrat (decStrat Z out key V), ρ, post⟩ =
      viewAcc S ⟨decStrat (loggedStrat Z)
        (fun s => CPComp.qbind (out s.1) fun g => CPComp.qpure (g, s.2))
        (fun g l => key g.1 l) V, ρ, post'⟩ := by
  refine viewAcc_hom S _ _ logDec rfl rfl rfl (fun s => ?_) (fun s o => ?_) hp
  · obtain ⟨⟨z, _ | j⟩ | ⟨z, g, acc, i⟩, l⟩ := s <;>
      simp only [loggedStrat, decStrat, decNext, logDec, logEvent, CPComp.qbind, CPComp.qpure,
        SubInstrument.bind_assoc, SubInstrument.pure_bind]
  · obtain ⟨⟨z, _ | j⟩ | ⟨z, g, acc, _ | i⟩, l⟩ := s <;>
      simp only [loggedStrat, decStrat, decObs, logDec, CPComp.qbind, CPComp.qpure,
        SubInstrument.bind_assoc, SubInstrument.pure_bind]

end Log

section Finite

variable {m n w c a : ℕ} [NeZero n] [NeZero w] {ζ γ : Type}

/-- The control states of `decStrat` with at most `J` activations of the environment left and,
in the read phase, at most `V` values read and reads left together. -/
def decInv (J V : ℕ) : DecSt ζ γ n → Prop
  | .run _ j => j ≤ J
  | .read _ _ acc i => acc.length + i ≤ V

/-- A type indexing the control states of `decInv J V`. -/
abbrev DecCode (ζ γ : Type) (n J V : ℕ) : Type :=
  (ζ × Fin (J + 1)) ⊕ (ζ × γ × {l : List (Fin n) // l.length ≤ V} × Fin (V + 1))

/-- The control state of a code. -/
def decDecode (J V : ℕ) : DecCode ζ γ n J V → DecSt ζ γ n
  | .inl (z, j) => .run z j
  | .inr (z, g, l, i) => .read z g l.1 i

omit [NeZero n] in
/-- **The invariant is finite.** The control states of `decInv J V` form a finite set when the
state of the environment and the measured outcome range over finite types. -/
theorem decInv_finite [Finite ζ] [Finite γ] (J V : ℕ) :
    {st : DecSt ζ γ n | decInv J V st}.Finite := by
  have hl : Finite {l : List (Fin n) // l.length ≤ V} :=
    (List.finite_length_le (Fin n) V).to_subtype
  refine Set.Finite.subset (Set.finite_range (decDecode (ζ := ζ) (γ := γ) (n := n) J V)) ?_
  rintro st hst
  cases st with
  | run z j => exact ⟨.inl (z, ⟨j, Nat.lt_succ_of_le hst⟩), rfl⟩
  | read z g acc i =>
    have h : acc.length + i ≤ V := hst
    exact ⟨.inr (z, g, ⟨acc, by omega⟩, ⟨i, by omega⟩), rfl⟩

/-- The initial control state of `decStrat` lies in the invariant. -/
theorem decInv_init (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (out : ζ → CPComp (m * n * w) γ) (key : γ → List (Fin n) → Fin m) {J : ℕ} (V : ℕ)
    (hJ : Z.rounds ≤ J) : decInv J V (decStrat Z out key V).init := hJ

/-- The choice of the next event of `decStrat` keeps the invariant. -/
theorem decNext_branch_inv (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (out : ζ → CPComp (m * n * w) γ) (key : γ → List (Fin n) → Fin m) (J V : ℕ)
    (st : DecSt ζ γ n) (p : DecSt ζ γ n × QROMEvent c) (hst : decInv J V st)
    (hp : (decNext Z out key V st).branch p ≠ 0) : decInv J V p.1 := by
  cases st with
  | run z j =>
    cases j with
    | zero =>
      simp only [decNext] at hp
      refine branch_ne_imp_of_bind (Q := fun x => decInv J V x.1) (fun _ _ y hy => ?_) hp
      exact imp_of_bind_qpure (fun x => decInv J V x.1) hy (fun _ => by simp [decInv])
    | succ j =>
      simp only [decNext] at hp
      exact imp_of_bind_qpure (fun x => decInv J V x.1) hp (fun _ => hst)
  | read z g acc i =>
    simp only [decNext] at hp
    exact imp_of_bind_qpure (fun x => decInv J V x.1) hp (fun _ => hst)

omit [NeZero n] [NeZero w] in
/-- The observation of `decStrat` keeps the invariant. -/
theorem decObs_branch_inv (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (J V : ℕ)
    (st : DecSt ζ γ n) (o : QROMOut a) (st' : DecSt ζ γ n) (hst : decInv J V st)
    (hp : (decObs Z st o).branch st' ≠ 0) : decInv J V st' := by
  cases st with
  | run z j =>
    cases j with
    | zero =>
      simp only [decObs] at hp
      rw [eq_of_branch_qpure_ne hp]
      exact hst
    | succ j =>
      simp only [decObs] at hp
      exact imp_of_bind_qpure (decInv J V) hp (fun _ => Nat.le_of_succ_le hst)
  | read z g acc i =>
    cases i with
    | zero =>
      simp only [decObs] at hp
      rw [eq_of_branch_qpure_ne hp]
      exact hst
    | succ i =>
      simp only [decObs] at hp
      refine imp_of_bind_qpure (decInv J V) hp (fun b => ?_)
      have h : acc.length + (i + 1) ≤ V := hst
      simp only [decInv, List.length_append, List.length_singleton]
      omega

end Finite

end CatCrypt.Quantum.QROM
