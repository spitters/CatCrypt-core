/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.PredicateWitness
public import CatCryptCore.Quantum.QROM.PredicateBoundStrat
public import CatCryptCore.Quantum.QROM.CompressedSys

/-!
# The witness form of the predicate bound for a strategy

An environment `Z` against the challenger `fixedSys H f` of a uniformly random function `H`,
whose classical outcome `g` is measured by `out` after the run, outputs points `pts g`, at most
`qP` of them, such that the monotone property `P` holds on `restr (pts g) H` with probability at
most `(∑_{i < Z.rounds + qP} √(10 p (i + 1)))²`. It is `prWitness_le` of `PredicateWitness` with
the query adversary replaced by a strategy, proved on the progress calculus of
`PredicateBoundStrat`.

The bound is assembled from four hops. The fixed challenger has the views of the classical
challenger of the signer without operations (`viewAcc_fixedSys_eq_chalRW`). The average of the
test over the function equals the mass of the test on the decompressed database after the
compressed run (`avg_viewAcc_chalRW_eq_witMass`). Decompression at the output points raises the
potential by a sum of square roots over the number of points
(`sqrt_tsum_predMass_restr_decompL_le`). The compressed run itself has potential at most
`∑_{i < Z.rounds} √(10 p (i + 1))`, support on databases of at most `Z.rounds` entries and trace at
most one (`sqrt_predMass_witRun_le`, `witRun_suppOn`, `witRun_trace_le`). `prWitStrat_le`
composes them.

## Main definitions

* `retSig f` — the signer program that answers `f y` without an operation
* `witRun f Z out` — the compressed run of `Z` followed by the measurement of its outcome
* `witMass P pts f Z out ρ` — the mass of the test of `P` at the output points on the
  decompressed database after `witRun`
* `hitPred typ good` — some entry of type `typ` has a value in the set `good`

## Main results

* `viewAcc_fixedSys_eq_chalRW` — the fixed challenger has the views of the classical challenger
* `avg_viewAcc_chalRW_eq_witMass` — the average acceptance is the mass `witMass`
* `sqrt_predMass_restr_decompL_le` and `sqrt_tsum_predMass_restr_decompL_le` — decompression at
  the output points, for one state and for a family of states
* `witRun_suppOn`, `witRun_summable`, `sqrt_predMass_witRun_le`, `witRun_trace_le` — support,
  summability, potential and trace after the run
* `prWitStrat_le` — the witness form of the predicate bound for a strategy
* `mono_hitPred`, `stepBound_hitPred`, `hitPred_restr` — the target-set property

## References

* [Chung, Fehr, Huang, Liao — On the Compressed-Oracle Technique, and Post-Quantum Security
  of Proofs of Sequential Work, EUROCRYPT 2021, ePrint 2020/1305], Theorem 5.17
* [Baum et al. — FAEST v3.0 specification], Lemma 10.44
* [Zhandry — How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability, CRYPTO 2019, ePrint 2018/276], Lemma 5
* [Hülsing, Rijneveld, Song — Mitigating Multi-Target Attacks in Hash-Based Signatures,
  PKC 2016]
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal
open Matrix CatCrypt.Quantum CatCrypt.Quantum.UnitaryChannel
open _root_.Quantum CatCrypt.Quantum.ReactiveUC
open CatCrypt.Quantum.OpenSystem (frameLeft)

noncomputable section

namespace CatCrypt.Quantum.QROM

/-! ## The target-set property -/

section Hit

variable {m n : ℕ}

/-- **The target-set property**: an entry of type `typ` is defined with a value in `good`. -/
def hitPred (typ : Fin m → Bool) (good : Fin n → Bool) (D : Db m n) : Bool :=
  decide (∃ x, typ x = true ∧ ∃ u : Fin n, D x = u.castSucc ∧ good u = true)

/-- The empty database has no entry in the target set. -/
theorem hitPred_empty (typ : Fin m → Bool) (good : Fin n → Bool) :
    hitPred typ good (fun _ => Fin.last n) = false := by
  grind [hitPred, Fin.castSucc_lt_last]

/-- The target-set property is monotone. -/
theorem mono_hitPred (typ : Fin m → Bool) (good : Fin n → Bool) : Mono (hitPred typ good) := by
  grind [Mono, hitPred, Fin.castSucc_lt_last]

/-- **The step bound of the target-set property**: a uniform value at one entry lies in `good`
with probability `|good| / n`, whatever the weight, as `stepBound_collPred` of `PredicateBound`
(Chung, Fehr, Huang, Liao, Section 5; Hülsing, Rijneveld, Song 2016). -/
theorem stepBound_hitPred (typ : Fin m → Bool) (good : Fin n → Bool) :
    StepBound (hitPred typ good)
      fun _ => ((Finset.univ.filter fun u : Fin n => good u = true).card : ℝ) / n := by
  intro j x D _ hPD
  have hsub : (Finset.univ.filter fun u : Fin n =>
      hitPred typ good (Function.update D x u.castSucc)) ⊆
      Finset.univ.filter fun u : Fin n => good u = true := by
    grind [hitPred, Fin.castSucc_lt_last]
  have hcard : ((Finset.univ.filter fun u : Fin n =>
      hitPred typ good (Function.update D x u.castSucc)).card : ℝ) ≤
      ((Finset.univ.filter fun u : Fin n => good u = true).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg n)

/-- The target-set property on the restriction of a function to one point. -/
theorem hitPred_restr (typ : Fin m → Bool) (good : Fin n → Bool) (x : Fin m)
    (H : Fin m → Fin n) : hitPred typ good (restr [x] H) = (typ x && good (H x)) := by
  grind [hitPred, restr, Fin.castSucc_lt_last]

end Hit

variable {m n w c a : ℕ} [NeZero n] {ζ γ : Type}

/-! ## The run -/

/-- The signer program without operations that answers `f y`. -/
def retSig (f : Fin c → Fin a) : Unit → Fin c → RWProg m n (Unit × Fin a) :=
  fun _ y => .ret ((), f y)

/-- The compressed run of `Z` from the empty database, followed by the measurement `out` of
the outcome on the register of the environment. -/
def witRun (f : Fin c → Fin a) (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (out : ζ → CPComp (m * n * w) γ) :
    SubInstrument (Fin (m * n * w)) (Fin (m * n * w) × Fin ((n + 1) ^ m)) γ :=
  (appendBasis (dbEmptyIdx m n)).bind fun _ =>
    (qloop (cmpSys (w := w) () (retSig (m := m) (n := n) f)) Z Z.rounds (Z.init, ())).bind fun q =>
      (out q.1).frame (Fin ((n + 1) ^ m))

/-- The mass of the test of `P` at the output points on the decompressed database after
`witRun`, summed over the outcomes. -/
def witMass (P : Db m n → Bool) (pts : γ → List (Fin m)) (f : Fin c → Fin a)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (out : ζ → CPComp (m * n * w) γ)
    (ρ : DensityMatrix (m * n * w)) : ℝ :=
  ∑' g, predMass w (fun D => P (restrDb (pts g) D))
    ((decompL m n w).branch () ((witRun f Z out).branch g ρ.val))

/-! ## The hops -/

/-- The joint run of an environment against the classical challenger of the signer without
operations, from the state `((), H)`, is its run against the fixed challenger of `H`. -/
private theorem qloop_retSig (H : Fin m → Fin n) (f : Fin c → Fin a)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    ∀ (k : ℕ) (z : ζ),
      qloop (chalRW (w := w) () (retSig (m := m) (n := n) f) H) Z k (z, ((), H)) =
        (qloop (fixedSys (w := w) H f) Z k (z, ())).bind fun q =>
          SubInstrument.pure (q.1, ((), H)) := by
  have hstep : ∀ e : QROMEvent c,
      (chalRW (w := w) () (retSig (m := m) (n := n) f) H).step ((), H) e =
        ((fixedSys (w := w) H f).step () e).bind fun p =>
          SubInstrument.pure ((((), H) : Unit × (Fin m → Fin n)), p.2) := by
    intro e
    cases e <;>
      simp [chalRW, chal, fixedSys, chalStep, retSig, RWProg.run, CPComp.qbind, CPComp.qpure,
        relabel_bind, relabel_pure, SubInstrument.bind_assoc]
  intro k
  induction k with
  | zero => intro z; simp only [qloop, SubInstrument.pure_bind]
  | succ k ih =>
    intro z
    simp only [qloop, hstep, SubInstrument.bind_assoc, SubInstrument.pure_bind, ih]

/-- The fixed challenger has the views of the classical challenger of the signer without
operations. The state types differ (`Unit` and `Unit × (Fin m → Fin n)`), so
`viewAcc_eq_of_inv` does not apply. -/
theorem viewAcc_fixedSys_eq_chalRW (H : Fin m → Fin n) (f : Fin c → Fin a)
    (G : QStratAcc ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    viewAcc (fixedSys (w := w) H f) G =
      viewAcc (chalRW (w := w) () (retSig (m := m) (n := n) f) H) G := by
  unfold viewAcc qview
  rw [show (chalRW (w := w) () (retSig (m := m) (n := n) f) H).init = ((), H) from rfl,
    show (chalRW (w := w) () (retSig (m := m) (n := n) f) H).initReg = () from rfl,
    qloop_retSig H f G.strat]
  simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind]

/-- Discarding the database register after dephasing it changes nothing, also for a
continuation that reads the measured value. -/
private theorem dephase_bind_discardRight_dep {L X C β : Type} [Fintype L] [DecidableEq L]
    [Fintype X] [DecidableEq X] [Fintype C] (f : X → SubInstrument L C β) :
    ((frameLeft (dephase X) L).bind fun _ => discardRight.bind f) = discardRight.bind f := by
  refine DSubInstrument.ext <| funext fun b => LinearMap.ext fun ρ => ?_
  rw [bind_unit_branch_apply, SubInstrument.bind, DSubInstrument.branch_bind_apply,
    DSubInstrument.branch_bind_apply]
  refine tsum_congr fun r => congrArg _ ?_
  ext u v
  rw [discardRight_branch_apply, discardRight_branch_apply, submatrix_apply, submatrix_apply,
    frameLeft_dephase_apply, ite_eq_left rfl]

omit [NeZero n] in
/-- The acceptance of the test of `Q` at the measured database register is the mass of the
state on the databases satisfying `Q`. -/
private theorem trace_re_branch_discardRight_qpure (Q : Db m n → Bool)
    (N : Matrix (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) ℂ) :
    ((((discardRight (A := Fin (m * n * w)) (H := Fin ((n + 1) ^ m))).bind fun r =>
        CPComp.qpure (Q ((dbIndex m n).symm r))).branch true N)).trace.re =
      predMass w Q N := by
  have hdiag : predProjL w Q = Matrix.diagonal
      fun x : Fin (m * n * w) × Fin ((n + 1) ^ m) =>
        if Q ((dbIndex m n).symm x.2) then (1 : ℂ) else 0 := by
    simp [predProjL, liftL, predDbProj, Matrix.diagonal, Prod.ext_iff, ite_and]
  have hmass : predMass w Q N = ∑ r : Fin ((n + 1) ^ m),
      if Q ((dbIndex m n).symm r) then (N.submatrix (·, r) (·, r)).trace.re else 0 := by
    rw [predMass, hdiag]
    simp [Matrix.trace, Matrix.diagonal_mul, Complex.re_sum, Fintype.sum_prod_type_right,
      ite_mul, apply_ite Complex.re]
  have hb : ∀ r : Fin ((n + 1) ^ m),
      (CPComp.qpure (Q ((dbIndex m n).symm r))).branch true
          ((discardRight (A := Fin (m * n * w))).branch r N) =
        if Q ((dbIndex m n).symm r) then N.submatrix (·, r) (·, r) else 0 := by
    intro r
    by_cases h : Q ((dbIndex m n).symm r) = true <;>
      simp [h, CPComp.qpure, discardRight_branch_apply]
  rw [SubInstrument.bind, DSubInstrument.branch_bind_apply, tsum_fintype]
  simp only [hb]
  rw [Matrix.trace_sum, Complex.re_sum, hmass]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : Q ((dbIndex m n).symm r) = true <;> simp [h]

/-- The joint run against the challenger on the decompressed database, from the basis state of
the database of `H`, re-prepares that basis state: for the signer without operations it is the
run against the fixed challenger of `H`. -/
private theorem appendBasis_qloop_purSys_retSig (H : Fin m → Fin n) (f : Fin c → Fin a)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (k : ℕ) (z : ζ) :
    (appendBasis (dbOf m n H)).bind
        (fun _ => qloop (purSys (w := w) () (retSig (m := m) (n := n) f)) Z k (z, ())) =
      (relabel (Equiv.prodPUnit (Fin (m * n * w)))
          (qloop (fixedSys (w := w) H f) Z k (z, ()))).bind fun q =>
        (appendBasis (dbOf m n H)).bind fun _ => SubInstrument.pure (q.1, ()) := by
  have hsim := qloop_sim (purSys (w := w) () (retSig (m := m) (n := n) f))
    (chalRW (w := w) () (retSig (m := m) (n := n) f) H) Z (fun u => dbOf m n u.2) Prod.fst
    (fun u e => purSys_step_sim () (retSig (m := m) (n := n) f) u e) k z ((), H)
  rw [qloop_retSig H f Z k z] at hsim
  simpa only [relabel_bind, relabel_pure, SubInstrument.bind_assoc,
    SubInstrument.pure_bind] using hsim

/-- The average over `H` of the acceptance of a test of the outcome and `H` is the mass of the
test on the decompressed database after the compressed run: the joint form of
`view_cmpSys_eq_avg`, with the measured database kept (Zhandry 2019, Lemma 5). -/
theorem avg_viewAcc_chalRW_eq_witMass (P : Db m n → Bool) (pts : γ → List (Fin m))
    (f : Fin c → Fin a) (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (out : ζ → CPComp (m * n * w) γ) (ρ : DensityMatrix (m * n * w)) :
    ∑ H : Fin m → Fin n, ((n : ℝ≥0∞) ^ m)⁻¹ *
        viewAcc (chalRW (w := w) () (retSig (m := m) (n := n) f) H)
          ⟨Z, ρ, fun z => CPComp.qbind (out z) fun g => CPComp.qpure (P (restr (pts g) H))⟩ =
      ENNReal.ofReal (witMass P pts f Z out ρ) := by
  classical
  set F : Fin ((n + 1) ^ m) → CPComp (m * n * w) Bool := fun r =>
    (appendBasis r).bind fun _ =>
      (qloop (purSys (w := w) () (retSig (m := m) (n := n) f)) Z Z.rounds (Z.init, ())).bind
        fun q => discardRight.bind fun _ =>
          CPComp.qbind (out q.1) fun g =>
            CPComp.qpure (P (restrDb (pts g) ((dbIndex m n).symm r))) with hFdef
  have hper : ∀ H : Fin m → Fin n,
      CPComp.qbind (qview (chalRW (w := w) () (retSig (m := m) (n := n) f) H) Z)
          (fun z => CPComp.qbind (out z) fun g => CPComp.qpure (P (restr (pts g) H))) =
        F (dbOf m n H) := by
    intro H
    have hrd : ∀ g : γ, restrDb (pts g) ((dbIndex m n).symm (dbOf m n H)) = restr (pts g) H := by
      intro g
      rw [dbOf, Equiv.symm_apply_apply, restrDb_castSucc]
    simp only [hFdef, hrd, qview_chalRW, CPComp.qbind, SubInstrument.bind_assoc,
      SubInstrument.pure_bind]
  have havg : ∑ H : Fin m → Fin n, ((n : ℝ≥0∞) ^ m)⁻¹ *
        viewAcc (chalRW (w := w) () (retSig (m := m) (n := n) f) H)
          ⟨Z, ρ, fun z => CPComp.qbind (out z) fun g => CPComp.qpure (P (restr (pts g) H))⟩ =
      CPComp.prTrue ((CPComp.sample (Prob.SDistr.uniform (Fin m → Fin n))).bind
        fun H => F (dbOf m n H)) ρ := by
    have h := CPComp.prTrue_sample_uniform_bind (d := m * n * w) (α := Fin m → Fin n)
      (fun H => F (dbOf m n H)) ρ
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, CPComp.bind_eq_qbind,
      CPComp.qbind] at h
    rw [h]
    refine Finset.sum_congr rfl fun H _ => ?_
    unfold viewAcc
    rw [hper H]
  have hsplit : ((CPComp.sample (Prob.SDistr.uniform (Fin m → Fin n))).bind
        fun H => F (dbOf m n H)) =
      (appendBasis (dbEmptyIdx m n)).bind fun _ => (decompL m n w).bind fun _ =>
        discardRight.bind F :=
    (appendBasis_decompL_discardRight F).symm
  have hmass : CPComp.prTrue ((appendBasis (dbEmptyIdx m n)).bind fun _ =>
      (decompL m n w).bind fun _ => discardRight.bind F) ρ =
      ENNReal.ofReal (witMass P pts f Z out ρ) := by
    have hchain : ((appendBasis (dbEmptyIdx m n)).bind fun _ => (decompL m n w).bind fun _ =>
          discardRight.bind F) =
        (appendBasis (dbEmptyIdx m n)).bind fun _ =>
          (qloop (cmpSys (w := w) () (retSig (m := m) (n := n) f)) Z Z.rounds (Z.init, ())).bind
            fun q => ((out q.1).frame (Fin ((n + 1) ^ m))).bind fun g =>
              (decompL m n w).bind fun _ => discardRight.bind fun r =>
                CPComp.qpure (P (restrDb (pts g) ((dbIndex m n).symm r))) := by
      have hDC : ((qloop (cmpSys (w := w) () (retSig (m := m) (n := n) f)) Z Z.rounds
          (Z.init, ())).bind
          fun q => (out q.1).frame (Fin ((n + 1) ^ m))) =
          (decompL m n w).bind fun _ => ((qloop (purSys (w := w) () (retSig (m := m) (n := n) f))
              Z Z.rounds (Z.init, ())).bind
            fun q => (out q.1).frame (Fin ((n + 1) ^ m))).bind fun g =>
              (decompL m n w).bind fun _ => SubInstrument.pure g :=
        DecConj.bind (qloop_decConj (w := w) () (retSig (m := m) (n := n) f) Z Z.rounds
          (Z.init, ())) fun _ => decConj_frame _
      have hDeph : ((frameLeft (dephase (Fin ((n + 1) ^ m))) (Fin (m * n * w))).bind fun _ =>
          (qloop (purSys (w := w) () (retSig (m := m) (n := n) f)) Z Z.rounds (Z.init, ())).bind
              fun q => (out q.1).frame (Fin ((n + 1) ^ m))) =
          ((qloop (purSys (w := w) () (retSig (m := m) (n := n) f)) Z Z.rounds (Z.init, ())).bind
              fun q =>
            (out q.1).frame (Fin ((n + 1) ^ m))).bind fun g =>
              (frameLeft (dephase (Fin ((n + 1) ^ m))) (Fin (m * n * w))).bind fun _ =>
                SubInstrument.pure g :=
        DephComm.bind (qloop_purSys_dephComm (w := w) () (retSig (m := m) (n := n) f) Z Z.rounds
          (Z.init, ())) fun _ => dephComm_frame _
      have hT : ((frameLeft (dephase (Fin ((n + 1) ^ m))) (Fin (m * n * w))).bind fun _ =>
          (qloop (purSys (w := w) () (retSig (m := m) (n := n) f)) Z Z.rounds (Z.init, ())).bind
            fun q => ((out q.1).frame (Fin ((n + 1) ^ m))).bind fun g =>
              discardRight.bind fun r =>
                CPComp.qpure (P (restrDb (pts g) ((dbIndex m n).symm r)))) =
          (qloop (purSys (w := w) () (retSig (m := m) (n := n) f)) Z Z.rounds (Z.init, ())).bind
          fun q => ((out q.1).frame (Fin ((n + 1) ^ m))).bind fun g =>
            discardRight.bind fun r =>
              CPComp.qpure (P (restrDb (pts g) ((dbIndex m n).symm r))) := by
        have hassoc : ((qloop (purSys (w := w) () (retSig (m := m) (n := n) f)) Z Z.rounds
            (Z.init, ())).bind
            fun q => ((out q.1).frame (Fin ((n + 1) ^ m))).bind fun g =>
              discardRight.bind fun r =>
                CPComp.qpure (P (restrDb (pts g) ((dbIndex m n).symm r)))) =
            ((qloop (purSys (w := w) () (retSig (m := m) (n := n) f)) Z Z.rounds (Z.init, ())).bind
              fun q => (out q.1).frame (Fin ((n + 1) ^ m))).bind fun g =>
                discardRight.bind fun r =>
                  CPComp.qpure (P (restrDb (pts g) ((dbIndex m n).symm r))) := by
          rw [SubInstrument.bind_assoc]
        rw [hassoc, ← SubInstrument.bind_assoc, hDeph]
        simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind,
          dephase_bind_discardRight_dep]
      have hR : ((appendBasis (dbEmptyIdx m n)).bind fun _ =>
          (qloop (cmpSys (w := w) () (retSig (m := m) (n := n) f)) Z Z.rounds (Z.init, ())).bind
            fun q => ((out q.1).frame (Fin ((n + 1) ^ m))).bind fun g =>
              (decompL m n w).bind fun _ => discardRight.bind fun r =>
                CPComp.qpure (P (restrDb (pts g) ((dbIndex m n).symm r)))) =
          (appendBasis (dbEmptyIdx m n)).bind fun _ => (decompL m n w).bind fun _ =>
            discardRight.bind fun r => (appendBasis r).bind fun _ =>
              (qloop (purSys (w := w) () (retSig (m := m) (n := n) f)) Z Z.rounds (Z.init, ())).bind
                fun q => ((out q.1).frame (Fin ((n + 1) ^ m))).bind fun g =>
                  discardRight.bind fun r =>
                    CPComp.qpure (P (restrDb (pts g) ((dbIndex m n).symm r))) := by
        have e1 : ((qloop (cmpSys (w := w) () (retSig (m := m) (n := n) f)) Z Z.rounds
            (Z.init, ())).bind
            fun q => ((out q.1).frame (Fin ((n + 1) ^ m))).bind fun g =>
              (decompL m n w).bind fun _ => discardRight.bind fun r =>
                CPComp.qpure (P (restrDb (pts g) ((dbIndex m n).symm r)))) =
            (decompL m n w).bind fun _ =>
              (qloop (purSys (w := w) () (retSig (m := m) (n := n) f)) Z Z.rounds (Z.init, ())).bind
                fun q => ((out q.1).frame (Fin ((n + 1) ^ m))).bind fun g =>
                  discardRight.bind fun r =>
                    CPComp.qpure (P (restrDb (pts g) ((dbIndex m n).symm r))) := by
          rw [← SubInstrument.bind_assoc, hDC]
          simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind, decompL_bind_decompL]
        have e2 : ((decompL m n w).bind fun _ =>
            (qloop (purSys (w := w) () (retSig (m := m) (n := n) f)) Z Z.rounds (Z.init, ())).bind
              fun q => ((out q.1).frame (Fin ((n + 1) ^ m))).bind fun g =>
                discardRight.bind fun r =>
                  CPComp.qpure (P (restrDb (pts g) ((dbIndex m n).symm r)))) =
            (decompL m n w).bind fun _ => discardRight.bind fun r =>
              (appendBasis r).bind fun _ =>
                (qloop (purSys (w := w) () (retSig (m := m) (n := n) f)) Z Z.rounds
                    (Z.init, ())).bind
                  fun q => ((out q.1).frame (Fin ((n + 1) ^ m))).bind fun g =>
                    discardRight.bind fun r =>
                      CPComp.qpure (P (restrDb (pts g) ((dbIndex m n).symm r))) := by
          conv_lhs => rw [← hT, frameLeft_dephase_eq]
          simp only [SubInstrument.bind_assoc]
        rw [e1, e2]
      have hGeq : ∀ H : Fin m → Fin n, F (dbOf m n H) =
          (appendBasis (dbOf m n H)).bind fun _ =>
            (qloop (purSys (w := w) () (retSig (m := m) (n := n) f)) Z Z.rounds (Z.init, ())).bind
                fun q => ((out q.1).frame (Fin ((n + 1) ^ m))).bind fun g =>
                  discardRight.bind fun r =>
                    CPComp.qpure (P (restrDb (pts g) ((dbIndex m n).symm r))) := by
        intro H
        have hsimH := appendBasis_qloop_purSys_retSig (w := w) H f Z Z.rounds Z.init
        have h1 : F (dbOf m n H) = (relabel (Equiv.prodPUnit (Fin (m * n * w)))
            (qloop (fixedSys (w := w) H f) Z Z.rounds (Z.init, ()))).bind fun q =>
              CPComp.qbind (out q.1) fun g =>
                CPComp.qpure (P (restrDb (pts g) ((dbIndex m n).symm (dbOf m n H)))) := by
          simp only [hFdef]
          rw [← SubInstrument.bind_assoc, hsimH]
          simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind,
            appendBasis_bind_discardRight]
        have h2 : ((appendBasis (dbOf m n H)).bind fun _ =>
            (qloop (purSys (w := w) () (retSig (m := m) (n := n) f)) Z Z.rounds (Z.init, ())).bind
              fun q => ((out q.1).frame (Fin ((n + 1) ^ m))).bind fun g =>
                discardRight.bind fun r =>
                  CPComp.qpure (P (restrDb (pts g) ((dbIndex m n).symm r)))) =
            (relabel (Equiv.prodPUnit (Fin (m * n * w)))
              (qloop (fixedSys (w := w) H f) Z Z.rounds (Z.init, ()))).bind fun q =>
                CPComp.qbind (out q.1) fun g =>
                  CPComp.qpure (P (restrDb (pts g) ((dbIndex m n).symm (dbOf m n H)))) := by
          conv_lhs => rw [← SubInstrument.bind_assoc]
          rw [hsimH]
          simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind, appendBasis_bind_frame,
            appendBasis_bind_discardRight, CPComp.qbind]
        rw [h1, h2]
      rw [hR, appendBasis_decompL_discardRight F, appendBasis_decompL_discardRight
        (fun r => (appendBasis r).bind fun _ =>
          (qloop (purSys (w := w) () (retSig (m := m) (n := n) f)) Z Z.rounds (Z.init, ())).bind
              fun q => ((out q.1).frame (Fin ((n + 1) ^ m))).bind fun g =>
                discardRight.bind fun r =>
                  CPComp.qpure (P (restrDb (pts g) ((dbIndex m n).symm r))))]
      exact congrArg (SubInstrument.bind _) (funext fun H => hGeq H)
    have hprob : CPComp.prTrue ((appendBasis (dbEmptyIdx m n)).bind fun _ =>
        (qloop (cmpSys (w := w) () (retSig (m := m) (n := n) f)) Z Z.rounds (Z.init, ())).bind
          fun q => ((out q.1).frame (Fin ((n + 1) ^ m))).bind fun g =>
            (decompL m n w).bind fun _ => discardRight.bind fun r =>
              CPComp.qpure (P (restrDb (pts g) ((dbIndex m n).symm r)))) ρ =
        ENNReal.ofReal (witMass P pts f Z out ρ) := by
      set K : γ → SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m)) (Fin (m * n * w)) Bool :=
        fun g => (decompL m n w).bind fun _ => discardRight.bind fun r =>
          CPComp.qpure (P (restrDb (pts g) ((dbIndex m n).symm r))) with hK
      have hprog : ((appendBasis (dbEmptyIdx m n)).bind fun _ =>
          (qloop (cmpSys (w := w) () (retSig (m := m) (n := n) f)) Z Z.rounds (Z.init, ())).bind
            fun q => ((out q.1).frame (Fin ((n + 1) ^ m))).bind fun g => K g) =
          (witRun f Z out).bind K := by
        rw [witRun]
        simp only [SubInstrument.bind_assoc]
      have hpsd : ∀ g, ((K g).branch true ((witRun f Z out).branch g ρ.val)).PosSemidef :=
        fun g => (K g).posSemidef_branch_apply true
          ((witRun f Z out).posSemidef_branch_apply g ρ.psd)
      have htr : Summable fun g => ((witRun f Z out).branch g ρ.val).trace.re :=
        (witRun f Z out).isCPTNIFamily.summable_trace_re_apply ρ.psd
      have hsum : Summable fun g => (K g).branch true ((witRun f Z out).branch g ρ.val) :=
        psd_summable_of_trace_summable hpsd
          (Summable.of_nonneg_of_le (fun g => (hpsd g).trace_re_nonneg)
            (fun g => (K g).trace_re_branch_apply_le true
              ((witRun f Z out).posSemidef_branch_apply g ρ.psd)) htr)
      have hterm : ∀ g, ((K g).branch true ((witRun f Z out).branch g ρ.val)).trace.re =
          predMass w (fun D => P (restrDb (pts g) D))
            ((decompL m n w).branch () ((witRun f Z out).branch g ρ.val)) := by
        intro g
        rw [hK, bind_unit_branch_apply]
        exact trace_re_branch_discardRight_qpure (w := w) (fun D => P (restrDb (pts g) D)) _
      rw [hprog, CPComp.prTrue, prTrue_Q, witMass]
      change ENNReal.ofReal (((witRun f Z out).bind K).branch true ρ.val).trace.re = _
      rw [SubInstrument.bind, DSubInstrument.branch_bind_apply, trace_tsum hsum,
        Complex.re_tsum (trace_summable hsum)]
      exact congrArg ENNReal.ofReal (tsum_congr hterm)
    rw [hchain, hprob]
  rw [havg, hsplit, hmass]

/-- Decompression raises the potential of the test at the points `z` over the potential of `P`
by at most `∑_{i < |z|} √(10 p (N + i + 1)) √ tr M`, on a positive state supported on the
databases with at most `N` entries (Chung, Fehr, Huang, Liao, Theorem 5.17; FAEST specification,
Lemma 10.44). -/
theorem sqrt_predMass_restr_decompL_le (P : Db m n → Bool) (p : ℕ → ℝ) (hm : Mono P)
    (hp : StepBound P p) (z : List (Fin m)) (N : ℕ)
    (M : Matrix (Fin (m * n * w) × Fin ((n + 1) ^ m)) (Fin (m * n * w) × Fin ((n + 1) ^ m)) ℂ)
    (hM : M.PosSemidef) (hs : SuppOn (Prod.snd ⁻¹' dbLe m n N) M) :
    Real.sqrt (predMass w (fun D => P (restrDb z D)) ((decompL m n w).branch () M)) ≤
      Real.sqrt (predMass w P M) +
        (∑ i ∈ Finset.range z.length, Real.sqrt (10 * p (N + i + 1))) * Real.sqrt M.trace.re := by
  classical
  have hε0 : (0 : ℝ) ≤ ∑ i ∈ Finset.range z.length, Real.sqrt (10 * p (N + i + 1)) :=
    Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  have hcomp : ∑ _i : Unit, (decompDB m n)ᴴ * decompDB m n = 1 := by
    simpa using decompDB_conjTranspose_mul_self (m := m) (n := n)
  have hEq : decompL m n w =
      relabel (TensorProduct.finProdEquiv (m * n * w) ((n + 1) ^ m)).symm
        (SubInstrument.ofKraus
          (fun _ : Unit => (1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ decompDB m n)
          (one_kronecker_complete _ hcomp)) :=
    frameLeft_ofKraus_eq_relabel _ hcomp
  have htot : (decompL m n w).branch () M = (decompL m n w).total M := by
    simp [DSubInstrument.total_apply]
  have hbridge : witProj m n P (fun _ : Fin (m * n * w) => z) =
      predProj (fun D => P (restrDb z D)) (m * n * w) := by
    ext K L
    simp [witProj, predProj_apply, Matrix.diagonal_apply]
  have hstep : ∀ v : Fin (m * n * w * (n + 1) ^ m) → ℂ, SuppLe (m := m) (n := n) N v →
      ∑ _i : Unit, nrm (predProj (fun D => P (restrDb z D)) (m * n * w) *ᵥ
          (((1 : Matrix (Fin (m * n * w)) (Fin (m * n * w)) ℂ) ⊗ₖ decompDB m n) *ᵥ v)) ^ 2 ≤
        (nrm (predProj P (m * n * w) *ᵥ v) +
          (∑ i ∈ Finset.range z.length, Real.sqrt (10 * p (N + i + 1))) * nrm v) ^ 2 := by
    intro v hv
    have h := nrm_witProj_decompDB_le (d := m * n * w) P p hm hp (fun _ => z) z.length
      (fun _ => le_rfl) N v hv
    rw [hbridge] at h
    simpa using pow_le_pow_left₀ (nrm_nonneg _) h 2
  rw [htot, hEq]
  exact sqrt_predMass_le_of_nrm_bound (fun D => P (restrDb z D)) P hε0 N _ _ hstep M hM hs

/-- The one-state bound summed over the outcomes, for output lists of length at most `qP`. -/
theorem sqrt_tsum_predMass_restr_decompL_le (P : Db m n → Bool) (p : ℕ → ℝ) (hm : Mono P)
    (hp : StepBound P p) (pts : γ → List (Fin m)) (qP : ℕ) (hpts : ∀ g, (pts g).length ≤ qP)
    (N : ℕ)
    (M : γ → Matrix (Fin (m * n * w) × Fin ((n + 1) ^ m))
      (Fin (m * n * w) × Fin ((n + 1) ^ m)) ℂ)
    (hM : ∀ g, (M g).PosSemidef) (hs : ∀ g, SuppOn (Prod.snd ⁻¹' dbLe m n N) (M g))
    (hsum : Summable M) :
    Real.sqrt (∑' g, predMass w (fun D => P (restrDb (pts g) D))
        ((decompL m n w).branch () (M g))) ≤
      Real.sqrt (predMass w P (∑' g, M g)) +
        (∑ i ∈ Finset.range qP, Real.sqrt (10 * p (N + i + 1))) *
          Real.sqrt (∑' g, M g).trace.re := by
  classical
  have hε0 : (0 : ℝ) ≤ ∑ i ∈ Finset.range qP, Real.sqrt (10 * p (N + i + 1)) :=
    Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  have hst : Summable fun g => (M g).trace.re :=
    Complex.reCLM.summable (Matrix.summable_trace hsum)
  have hdpos : ∀ g, ((decompL m n w).branch () (M g)).PosSemidef :=
    fun g => (decompL m n w).posSemidef_branch_apply () (hM g)
  have hy0 : ∀ g, 0 ≤ predMass w (fun D => P (restrDb (pts g) D))
      ((decompL m n w).branch () (M g)) :=
    fun g => predMass_nonneg _ (hdpos g)
  have hp0 : ∀ g, 0 ≤ predMass w P (M g) := fun g => predMass_nonneg P (hM g)
  have ht0 : ∀ g, 0 ≤ (M g).trace.re := fun g => (hM g).trace_re_nonneg
  have hsy : Summable fun g => predMass w (fun D => P (restrDb (pts g) D))
      ((decompL m n w).branch () (M g)) :=
    Summable.of_nonneg_of_le hy0
      (fun g => (predMass_le_trace_re _ (hdpos g)).trans
        ((decompL m n w).trace_re_branch_apply_le () (hM g))) hst
  have hsp : Summable fun g => predMass w P (M g) :=
    Summable.of_nonneg_of_le hp0 (fun g => predMass_le_trace_re P (hM g)) hst
  have hb : ∀ g, Real.sqrt (predMass w (fun D => P (restrDb (pts g) D))
      ((decompL m n w).branch () (M g))) ≤ Real.sqrt (predMass w P (M g)) +
        (∑ i ∈ Finset.range qP, Real.sqrt (10 * p (N + i + 1))) *
          Real.sqrt (M g).trace.re := by
    intro g
    refine (sqrt_predMass_restr_decompL_le P p hm hp (pts g) N (M g) (hM g) (hs g)).trans ?_
    have hmono : ∑ i ∈ Finset.range (pts g).length, Real.sqrt (10 * p (N + i + 1)) ≤
        ∑ i ∈ Finset.range qP, Real.sqrt (10 * p (N + i + 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (by grind) fun i _ _ => Real.sqrt_nonneg _
    gcongr
  have hsq : ∀ g, predMass w (fun D => P (restrDb (pts g) D))
      ((decompL m n w).branch () (M g)) ≤
      (Real.sqrt (predMass w P (M g)) +
        (∑ i ∈ Finset.range qP, Real.sqrt (10 * p (N + i + 1))) *
          Real.sqrt (M g).trace.re) ^ 2 := by
    intro g
    have hc : 0 ≤ Real.sqrt (predMass w P (M g)) +
        (∑ i ∈ Finset.range qP, Real.sqrt (10 * p (N + i + 1))) * Real.sqrt (M g).trace.re :=
      add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hε0 (Real.sqrt_nonneg _))
    nlinarith [hb g, Real.sq_sqrt (hy0 g), Real.sqrt_nonneg
      (predMass w (fun D => P (restrDb (pts g) D)) ((decompL m n w).branch () (M g)))]
  rw [predMass_tsum P hsum, Matrix.trace_tsum hsum,
    Complex.re_tsum (Matrix.summable_trace hsum)]
  exact sqrt_tsum_le_of_le_sq hε0 _ _ _ hp0 ht0 hsp hst hsy hsq

/-- After the run the database has at most `Z.rounds` entries. -/
theorem witRun_suppOn (f : Fin c → Fin a) (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (out : ζ → CPComp (m * n * w) γ) (ρ : DensityMatrix (m * n * w)) (g : γ) :
    SuppOn (Prod.snd ⁻¹' dbLe m n Z.rounds) ((witRun f Z out).branch g ρ.val) := by
  have hw : witRun f Z out = ((appendBasis (dbEmptyIdx m n)).bind fun _ =>
      qloop (cmpSys (w := w) () (retSig (m := m) (n := n) f)) Z Z.rounds (Z.init, ())).bind
        fun q => (out q.1).frame (Fin ((n + 1) ^ m)) := by
    rw [witRun, SubInstrument.bind_assoc]
  have h : MapsSupp (witRun f Z out) Set.univ
      fun _ => Prod.snd ⁻¹' dbLe m n Z.rounds := by
    rw [hw]
    refine MapsSupp.bind' (MapsSupp.mono_right
      (cmpSys_run_weight_le (w := w) () (retSig (m := m) (n := n) f) 0 (fun _ _ => le_rfl) Z
        Z.rounds (Z.init, ())) ?_) fun _ => mapsSupp_frame_snd _ _
    simp
  exact h g ρ.val fun _ _ _ => ⟨trivial, trivial⟩

/-- The branches of the run are summable. -/
theorem witRun_summable (f : Fin c → Fin a) (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (out : ζ → CPComp (m * n * w) γ) (ρ : DensityMatrix (m * n * w)) :
    Summable fun g => (witRun f Z out).branch g ρ.val := by
  exact (witRun f Z out).isCPTNIFamily.summable_apply ρ.val

/-- The potential of the predicate on the state after the run is at most
`∑_{i < Z.rounds} √(10 p (i + 1))`. -/
theorem sqrt_predMass_witRun_le (P : Db m n → Bool) (p : ℕ → ℝ) (hm : Mono P)
    (hp : StepBound P p) (h0 : P (fun _ => Fin.last n) = false) (f : Fin c → Fin a)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (out : ζ → CPComp (m * n * w) γ)
    (ρ : DensityMatrix (m * n * w)) :
    Real.sqrt (predMass w P (∑' g, (witRun f Z out).branch g ρ.val)) ≤
      ∑ i ∈ Finset.range Z.rounds, Real.sqrt (10 * p (i + 1)) := by
  classical
  set M₀ := (appendBasis (dbEmptyIdx m n)).branch () ρ.val with hM₀
  set S := (qloop (cmpSys (w := w) () (retSig (m := m) (n := n) f)) Z Z.rounds (Z.init, ())).bind
    fun q => (out q.1).frame (Fin ((n + 1) ^ m)) with hS
  have hpos : M₀.PosSemidef :=
    (appendBasis (dbEmptyIdx m n)).posSemidef_branch_apply () ρ.psd
  have hsupp0 : SuppOn {x : Fin (m * n * w) × Fin ((n + 1) ^ m) |
      x.1 ∈ (Set.univ : Set (Fin (m * n * w))) ∧ x.2 = dbEmptyIdx m n} M₀ :=
    mapsSupp_appendBasis (dbEmptyIdx m n) Set.univ () ρ.val fun _ _ _ => ⟨trivial, trivial⟩
  have hsupp : SuppOn (Prod.snd ⁻¹' dbLe m n 0) M₀ := by
    refine hsupp0.mono ?_
    rintro x ⟨-, hx2⟩
    change dbWeight (m := m) (n := n) x.2 ≤ 0
    rw [hx2, dbWeight_dbEmptyIdx]
  have hdiag : predProjL w P = Matrix.diagonal
      fun x : Fin (m * n * w) × Fin ((n + 1) ^ m) =>
        if P ((dbIndex m n).symm x.2) then (1 : ℂ) else 0 := by
    simp [predProjL, liftL, predDbProj, Matrix.diagonal, Prod.ext_iff, ite_and]
  have hmass : predMass w P M₀ = 0 := by
    have hz : ∀ x : Fin (m * n * w) × Fin ((n + 1) ^ m),
        (Matrix.diagonal (fun x : Fin (m * n * w) × Fin ((n + 1) ^ m) =>
          if P ((dbIndex m n).symm x.2) then (1 : ℂ) else 0) * M₀) x x = 0 := by
      intro x
      rw [Matrix.diagonal_mul]
      by_cases hx : x.2 = dbEmptyIdx m n
      · simp [hx, dbEmptyIdx, h0]
      · have hM : M₀ x x = 0 := by
          by_contra hne
          exact hx (hsupp0 x x hne).1.2
        simp [hM]
    rw [predMass, hdiag, Matrix.trace]
    simp [hz]
  have htr : M₀.trace.re ≤ 1 := by
    have h := (appendBasis (dbEmptyIdx m n)).trace_re_branch_apply_le () ρ.psd
    rw [ρ.tr_one] at h
    simpa using h
  have hprog : Progress w P
      (∑ i ∈ Finset.range (Z.rounds * max 1 0), Real.sqrt (10 * p (0 + i + 1)) + 0) 0 S :=
    Progress.bind P le_rfl
      (progress_qloop P (fun i => Real.sqrt (10 * p (i + 1))) (fun _ => Real.sqrt_nonneg _)
        (fun N => progress_cmpQuery P p hm hp N) (fun N x => progress_readOp P p hm hp N x)
        (fun N x v hv => progress_writeOp P p hm hp N x v hv) () (retSig (m := m) (n := n) f) 0
        (fun _ _ => le_rfl) (fun _ _ => RWProg.writesSafe_ret P _) Z Z.rounds 0 (Z.init, ()))
      (cmpSys_weight_le () (retSig (m := m) (n := n) f) 0 (fun _ _ => le_rfl) Z Z.rounds 0
        (Z.init, ()))
      fun q => progress_frame P _ (out q.1)
  have hcollapse : (∑' g, (witRun f Z out).branch g ρ.val)
      = (S.bind fun _ => SubInstrument.pure ()).branch () M₀ := by
    rw [branch_bind_pure_unit, DSubInstrument.total_apply]
    exact tsum_congr fun g => by rw [witRun, bind_unit_branch_apply]
  have hkey := hprog M₀ hpos hsupp
  rw [hmass, Real.sqrt_zero, zero_add] at hkey
  have hE0 : (0 : ℝ) ≤ ∑ i ∈ Finset.range (Z.rounds * max 1 0),
      Real.sqrt (10 * p (0 + i + 1)) + 0 :=
    add_nonneg (Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _) le_rfl
  have hsq : Real.sqrt M₀.trace.re ≤ 1 := by
    simpa using Real.sqrt_le_sqrt htr
  have hnorm : (∑ i ∈ Finset.range (Z.rounds * max 1 0), Real.sqrt (10 * p (0 + i + 1)) + 0)
      = ∑ i ∈ Finset.range Z.rounds, Real.sqrt (10 * p (i + 1)) := by
    simp
  rw [hcollapse, ← hnorm]
  exact hkey.trans (mul_le_of_le_one_right hE0 hsq)

/-- The trace after the run is at most one. -/
theorem witRun_trace_le (f : Fin c → Fin a) (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w))
    (out : ζ → CPComp (m * n * w) γ) (ρ : DensityMatrix (m * n * w)) :
    (∑' g, (witRun f Z out).branch g ρ.val).trace.re ≤ 1 := by
  have hsum := witRun_summable f Z out ρ
  have h := (witRun f Z out).tsum_trace_re_le ρ.psd
  rw [Matrix.trace_tsum hsum, Complex.re_tsum (Matrix.summable_trace hsum)]
  simpa [ρ.tr_one] using h

/-- **The witness form of the predicate bound for a strategy** (FAEST specification,
Lemma 10.44; Chung, Fehr, Huang, Liao, Theorem 5.17): the average over `H` of the probability
that `P` holds on `restr (pts g) H` is at most `(∑_{i < Z.rounds + qP} √(10 p (i + 1)))²`. -/
theorem prWitStrat_le (P : Db m n → Bool) (p : ℕ → ℝ) (hm : Mono P) (hp : StepBound P p)
    (h0 : P (fun _ => Fin.last n) = false) (f : Fin c → Fin a)
    (Z : QStrat ζ (QROMEvent c) (QROMOut a) (m * n * w)) (ρ : DensityMatrix (m * n * w))
    (out : ζ → CPComp (m * n * w) γ) (pts : γ → List (Fin m)) (qP : ℕ)
    (hpts : ∀ g, (pts g).length ≤ qP) :
    ∑ H : Fin m → Fin n, ((n : ℝ≥0∞) ^ m)⁻¹ * viewAcc (fixedSys (w := w) H f)
        ⟨Z, ρ, fun z => CPComp.qbind (out z) fun g => CPComp.qpure (P (restr (pts g) H))⟩ ≤
      ENNReal.ofReal ((∑ i ∈ Finset.range (Z.rounds + qP), Real.sqrt (10 * p (i + 1))) ^ 2) := by
  have h3 := sqrt_tsum_predMass_restr_decompL_le (w := w) P p hm hp pts qP hpts Z.rounds
    (fun g => (witRun f Z out).branch g ρ.val)
    (fun g => (witRun f Z out).posSemidef_branch_apply g ρ.psd)
    (fun g => witRun_suppOn f Z out ρ g) (witRun_summable f Z out ρ)
  have h4 := sqrt_predMass_witRun_le P p hm hp h0 f Z out ρ
  have h5 := witRun_trace_le f Z out ρ
  have hreal : witMass P pts f Z out ρ ≤
      (∑ i ∈ Finset.range (Z.rounds + qP), Real.sqrt (10 * p (i + 1))) ^ 2 := by
    have hsplit : ∑ i ∈ Finset.range (Z.rounds + qP), Real.sqrt (10 * p (i + 1)) =
        ∑ i ∈ Finset.range Z.rounds, Real.sqrt (10 * p (i + 1)) +
          ∑ i ∈ Finset.range qP, Real.sqrt (10 * p (Z.rounds + i + 1)) := by
      simp only [Finset.sum_range_add]
    have ht : 0 ≤ ∑ i ∈ Finset.range qP, Real.sqrt (10 * p (Z.rounds + i + 1)) := by
      positivity
    have hsq : Real.sqrt (∑' g, (witRun f Z out).branch g ρ.val).trace.re ≤ 1 := by
      simpa using Real.sqrt_le_sqrt h5
    have hle : Real.sqrt (witMass P pts f Z out ρ) ≤
        ∑ i ∈ Finset.range (Z.rounds + qP), Real.sqrt (10 * p (i + 1)) := by
      rw [hsplit]
      unfold witMass
      linarith [h3, h4, mul_le_of_le_one_right ht hsq]
    exact (Real.sqrt_le_iff.mp hle).2
  simp only [viewAcc_fixedSys_eq_chalRW]
  rw [avg_viewAcc_chalRW_eq_witMass]
  exact ENNReal.ofReal_le_ofReal hreal

end CatCrypt.Quantum.QROM
