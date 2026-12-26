/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.ProtocolAdaptive
public import CatCryptCore.Quantum.QROM.ProtocolAdaptiveStop

/-!
# The reading challenger with a classical draw against environments with memory

A signer step of the drawing challenger runs a signer program `sig s y` without `write`, which
reads the oracle in its attempts, and then draws `δ` from a classical law `μ b` that depends
only on the result `b` of the program, and answers `out b δ`. The compressed form
(`signDrawSys`) reads the compressed oracle; the classical form at a function `H`
(`rndDrawSys H`) runs the program classically against `H`.

For every environment with quantum memory `K`, the run against the compressed drawing
challenger, followed by a classical function of the final environment and challenger states, is
the average over a uniformly random function `H` of the run against `rndDrawSys H`
(`qrunQ_signDrawSys_eq_sample`), also for runs stopped at a classical flag on the challenger
state. In particular the view (`qviewQ_signDrawSys_eq_sample`) and the flag at the end of the
stopped run (`qFlagQ_signDrawSys_eq_sample`) average over `H`, and so does the acceptance of a
test on the view beside a reference register (`accept_qviewQ_signDrawSys_eq_avg`).

The proof follows `qFlagQ_signSys_eq_sample`: decompression of the database intertwines the
compressed and the decompressed challenger, dephasing commutes with the decompressed challenger
of a signer without `write`, and from the database of `H` the decompressed challenger is the
classical challenger of `H` with the database inserted. The draw acts on no register and so
passes each of these operations.

## Main definitions

* `drawOut` — the classical draw after a signer program and the answer
* `signDrawSys`, `purDrawSys`, `rndDrawSys` — the drawing challenger on the compressed and
  on the decompressed database, and its classical form at a function

## Main results

* `qloopQ_eq_qstopQ` — the joint run is the run stopped at the flag that is never raised
* `qrunQ_signDrawSys_eq_sample` — the stopped run against the drawing challenger samples a
  random function
* `qviewQ_signDrawSys_eq_sample`, `qFlagQ_signDrawSys_eq_sample` — the view and the flag
* `accept_qviewQ_signDrawSys_eq_avg` — the acceptance of a tested view is the average over
  uniform functions

## References

* [Zhandry — How to Record Quantum Queries, and Applications to Quantum Indifferentiability,
  CRYPTO 2019], Lemma 4
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal NNReal
open Matrix CatCrypt.Quantum CatCrypt.Quantum.TensorProduct CatCrypt.Core CatCrypt.Prob
open CatCrypt.Quantum.ReactiveUC
open _root_.Quantum
open CatCrypt.Quantum.OpenSystem (frameLeft)

noncomputable section

namespace CatCrypt.Quantum.QROM

/-- The joint run of a system and an environment with memory is its run stopped at the flag that
is never raised. -/
theorem qloopQ_eq_qstopQ {H K τ ζ E O : Type} [Fintype H] [Fintype K]
    {d : ℕ} (S : QSys H τ E O d) (Z : QStratQ K ζ E O d) :
    ∀ (k : ℕ) (q : ζ × τ), qloopQ S Z k q = qstopQ S (fun _ => false) Z k q := by
  intro k
  induction k with
  | zero => intro q; rfl
  | succ k ih => intro q; simp only [qloopQ, qstopQ, gstop, ih, Bool.false_eq_true, ite_false]

section Draw

variable {m n w c a : ℕ} [NeZero n] {σ ζ Ω β Δ K : Type} [Fintype Ω] [Fintype Δ] [Fintype K]
  [DecidableEq K]

/-- The draw after a signer program with result `b`: draw `δ` from `μ b` and answer
`out b δ`. -/
def drawOut {Y : Type} [Fintype Y] [DecidableEq Y] (μ : β → Δ → ℝ≥0) (hμ : ∀ b, ∑ δ, μ b δ = 1)
    (out : β → Δ → σ × Fin a) (b : β) : SubInstrument Y Y (σ × QROMOut a) :=
  (sampleLaw (μ b) (hμ b)).bind fun δ => SubInstrument.pure ((out b δ).1, .answer (out b δ).2)

/-- **The drawing challenger.** The compressed challenger whose round runs the signer program
`sig s y`, reading the compressed oracle in its attempts, and then the draw `drawOut`. -/
def signDrawSys (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω β) (μ : β → Δ → ℝ≥0)
    (hμ : ∀ b, ∑ δ, μ b δ = 1) (out : β → Δ → σ × Fin a) :
    QSys (Fin ((n + 1) ^ m)) σ (QROMEvent c) (QROMOut a) (m * n * w) where
  init := s₀
  initReg := dbEmptyIdx m n
  step s e := match e with
    | .query => (cmpQuery m n w).bind fun _ => SubInstrument.pure (s, .done)
    | .round y => ((sig s y).exec (signAtt (m * n * w))).bind (drawOut μ hμ out)

/-- The drawing challenger on the decompressed database. -/
def purDrawSys (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω β) (μ : β → Δ → ℝ≥0)
    (hμ : ∀ b, ∑ δ, μ b δ = 1) (out : β → Δ → σ × Fin a) :
    QSys (Fin ((n + 1) ^ m)) σ (QROMEvent c) (QROMOut a) (m * n * w) where
  init := s₀
  initReg := dbEmptyIdx m n
  step s e := match e with
    | .query => (stdQuery m n w).bind fun _ => SubInstrument.pure (s, .done)
    | .round y => (execP (sig s y)).bind (drawOut μ hμ out)

/-- The classical drawing challenger at the function `H`: a query applies the standard oracle of
`H`, and a round runs the signer program classically against `H` and then the draw. -/
def rndDrawSys (H : Fin m → Fin n) (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω β)
    (μ : β → Δ → ℝ≥0) (hμ : ∀ b, ∑ δ, μ b δ = 1) (out : β → Δ → σ × Fin a) :
    QSys Unit σ (QROMEvent c) (QROMOut a) (m * n * w) where
  init := s₀
  initReg := ()
  step s e := relabel (Equiv.prodPUnit _).symm (match e with
    | .query => CPComp.qbind (CPComp.unitary (oracleU m n w H)) fun _ => CPComp.qpure (s, .done)
    | .round y => CPComp.qbind ((sig s y).runC H) (drawOut μ hμ out))

/-- A step of the drawing challenger is the step of the decompressed drawing challenger
conjugated by decompression. -/
theorem signDrawSys_step_decConj (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω β)
    (μ : β → Δ → ℝ≥0) (hμ : ∀ b, ∑ δ, μ b δ = 1) (out : β → Δ → σ × Fin a) (s : σ)
    (e : QROMEvent c) :
    DecConj ((purDrawSys (w := w) s₀ sig μ hμ out).step s e)
      ((signDrawSys (w := w) s₀ sig μ hμ out).step s e) := by
  rcases e with _ | y
  · exact DecConj.bind query_decConj fun _ => decConj_pure _
  · exact DecConj.bind (execP_decConj _) fun b =>
      decConj_sampleLaw (μ b) (hμ b) fun _ => decConj_pure _

omit [DecidableEq K] in
/-- For a signer without `write`, a step of the decompressed drawing challenger commutes with
dephasing the database. -/
theorem purDrawSys_step_dephComm (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω β)
    (μ : β → Δ → ℝ≥0) (hμ : ∀ b, ∑ δ, μ b δ = 1) (out : β → Δ → σ × Fin a)
    (hro : ∀ s y, (sig s y).ReadOnly) (s : σ) (e : QROMEvent c) :
    DephComm (Fin (m * n * w)) _ ((purDrawSys (w := w) s₀ sig μ hμ out).step s e) := by
  rcases e with _ | y
  · exact DephComm.bind stdQuery_dephComm fun _ => DephComm.pure _
  · exact DephComm.bind (execP_dephComm _ (hro _ _)) fun b =>
      dephComm_sampleLaw (μ b) (hμ b) fun _ => DephComm.pure _

/-- A step of the decompressed drawing challenger from the database of `H` is the step of the
classical drawing challenger of `H` followed by the database of `H`. -/
theorem purDrawSys_step_sim (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω β)
    (μ : β → Δ → ℝ≥0) (hμ : ∀ b, ∑ δ, μ b δ = 1) (out : β → Δ → σ × Fin a)
    (hro : ∀ s y, (sig s y).ReadOnly) (H : Fin m → Fin n) (u : σ) (e : QROMEvent c) :
    (appendBasis (dbOf m n H)).bind (fun _ => (purDrawSys (w := w) s₀ sig μ hμ out).step u e) =
      (relabel (Equiv.prodPUnit (Fin (m * n * w)))
        ((rndDrawSys (w := w) H s₀ sig μ hμ out).step u e)).bind
        fun p => (appendBasis (dbOf m n H)).bind fun _ => SubInstrument.pure (p.1, p.2) := by
  have hC : relabel (Equiv.prodPUnit (Fin (m * n * w)))
      ((rndDrawSys (w := w) H s₀ sig μ hμ out).step u e) =
      match e with
      | .query => CPComp.qbind (CPComp.unitary (oracleU m n w H)) fun _ =>
          CPComp.qpure (u, QROMOut.done)
      | .round y => CPComp.qbind ((sig u y).runC H) (drawOut μ hμ out) := by
    rw [rndDrawSys, relabel_relabel, Equiv.symm_trans_self, relabel_refl]
  rw [hC]
  cases e with
  | query =>
    change (appendBasis _).bind (fun _ => (stdQuery m n w).bind fun _ =>
      SubInstrument.pure (u, QROMOut.done)) = _
    rw [appendBasis_stdQuery, dbFun_dbOf]
    simp only [CPComp.qbind, CPComp.qpure, SubInstrument.bind_assoc, SubInstrument.pure_bind]
  | round y =>
    change (appendBasis _).bind (fun _ => (execP (sig u y)).bind (drawOut μ hμ out)) = _
    rw [appendBasis_execP _ (hro u y)]
    simp only [drawOut, appendBasis_sampleLaw, CPComp.qbind, SubInstrument.bind_assoc,
      SubInstrument.pure_bind]


/-- For a signer without `write`, a step of the decompressed drawing challenger after inserting
the database of `H` is the step of the classical drawing challenger of `H` before it. -/
theorem insReg_purDrawSys_step (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω β)
    (μ : β → Δ → ℝ≥0) (hμ : ∀ b, ∑ δ, μ b δ = 1) (out : β → Δ → σ × Fin a)
    (hro : ∀ s y, (sig s y).ReadOnly) (H : Fin m → Fin n) (t : σ) (e : QROMEvent c) :
    (insReg (Fin ((n + 1) ^ m)) (A := Fin (m * n * w)) (dbOf m n H)).bind
        (fun _ => (purDrawSys (w := w) s₀ sig μ hμ out).step t e) =
      ((rndDrawSys (w := w) H s₀ sig μ hμ out).step t e).bind fun r =>
        (insReg (Fin ((n + 1) ^ m)) (A := Fin (m * n * w)) (dbOf m n H)).bind fun _ =>
          SubInstrument.pure r := by
  unfold insReg
  rw [SubInstrument.bind_assoc]
  simp only [purDrawSys_step_sim s₀ sig μ hμ out hro H t e, discardRight_unit_relabel,
    SubInstrument.bind_assoc]

omit [DecidableEq K] in
/-- Decompression of the database carries the stopped run against the drawing challenger to the
stopped run against the decompressed drawing challenger. -/
theorem decompL_frame_qstopQ_draw (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω β)
    (μ : β → Δ → ℝ≥0) (hμ : ∀ b, ∑ δ, μ b δ = 1) (out : β → Δ → σ × Fin a)
    (bad : σ → Bool) (Z : QStratQ K ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    ∀ (k : ℕ) (q : ζ × σ) {C γ : Type} [Fintype C]
      (g : ζ × σ → SubInstrument ((Fin (m * n * w) × Fin ((n + 1) ^ m)) × K) C γ),
      ((decompL m n w).frame K).bind
          (fun _ => (qstopQ (signDrawSys s₀ sig μ hμ out) bad Z k q).bind g) =
        (qstopQ (purDrawSys s₀ sig μ hμ out) bad Z k q).bind fun q' =>
          ((decompL m n w).frame K).bind fun _ => g q' := by
  refine gstop_intertwine _ _ _ _ _ _ _ bad (fun _ => frameLeft_frame_envPlace _ _)
    (fun t e => frame_intertwine _ ?_ K) (fun _ _ => frameLeft_frame_envPlace _ _)
  have h := signDrawSys_step_decConj (w := w) s₀ sig μ hμ out t e
  unfold DecConj at h
  rw [h, decompL_bind_decompL]

omit [DecidableEq K] in
/-- For a signer without `write`, dephasing the database commutes with the stopped run against
the decompressed drawing challenger. -/
theorem dephase_frame_qstopQ_draw (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω β)
    (μ : β → Δ → ℝ≥0) (hμ : ∀ b, ∑ δ, μ b δ = 1) (out : β → Δ → σ × Fin a)
    (hro : ∀ s y, (sig s y).ReadOnly) (bad : σ → Bool)
    (Z : QStratQ K ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    ∀ (k : ℕ) (q : ζ × σ) {C γ : Type} [Fintype C]
      (g : ζ × σ → SubInstrument ((Fin (m * n * w) × Fin ((n + 1) ^ m)) × K) C γ),
      ((frameLeft (dephase (Fin ((n + 1) ^ m))) (Fin (m * n * w))).frame K).bind
          (fun _ => (qstopQ (purDrawSys s₀ sig μ hμ out) bad Z k q).bind g) =
        (qstopQ (purDrawSys s₀ sig μ hμ out) bad Z k q).bind fun q' =>
          ((frameLeft (dephase (Fin ((n + 1) ^ m))) (Fin (m * n * w))).frame K).bind fun _ =>
            g q' :=
  gstop_intertwine _ _ _ _ _ _ _ bad (fun _ => frameLeft_frame_envPlace _ _)
    (fun t e => frame_intertwine _ (purDrawSys_step_dephComm s₀ sig μ hμ out hro t e) K)
    (fun _ _ => frameLeft_frame_envPlace _ _)

omit [DecidableEq K] in
/-- For a signer without `write`, inserting the database of `H` carries the stopped run against
the decompressed drawing challenger to the stopped run against the classical drawing challenger
of `H`. -/
theorem insReg_frame_qstopQ_draw (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω β)
    (μ : β → Δ → ℝ≥0) (hμ : ∀ b, ∑ δ, μ b δ = 1) (out : β → Δ → σ × Fin a)
    (hro : ∀ s y, (sig s y).ReadOnly) (H : Fin m → Fin n) (bad : σ → Bool)
    (Z : QStratQ K ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    ∀ (k : ℕ) (q : ζ × σ) {C γ : Type} [Fintype C]
      (g : ζ × σ → SubInstrument ((Fin (m * n * w) × Fin ((n + 1) ^ m)) × K) C γ),
      ((insReg (Fin ((n + 1) ^ m)) (A := Fin (m * n * w)) (dbOf m n H)).frame K).bind
          (fun _ => (qstopQ (purDrawSys s₀ sig μ hμ out) bad Z k q).bind g) =
        (qstopQ (rndDrawSys H s₀ sig μ hμ out) bad Z k q).bind fun q' =>
          ((insReg (Fin ((n + 1) ^ m)) (A := Fin (m * n * w)) (dbOf m n H)).frame K).bind
            fun _ => g q' :=
  gstop_intertwine _ _ _ _ _ _ _ bad (fun _ => insReg_frame_envPlace _ _)
    (fun t e => frame_intertwine _ (insReg_purDrawSys_step s₀ sig μ hμ out hro H t e) K)
    (fun _ _ => insReg_frame_envPlace _ _)

omit [NeZero n] in
/-- Inserting a basis state of the private register before the final discards changes nothing. -/
theorem insReg_frame_discards_ret {γ : Type} (D : Fin ((n + 1) ^ m)) (x : γ) :
    ((insReg (Fin ((n + 1) ^ m)) (A := Fin (m * n * w)) D).frame K).bind
        (fun _ => (discardRight : SubInstrument ((Fin (m * n * w) × Fin ((n + 1) ^ m)) × K)
            (Fin (m * n * w) × Fin ((n + 1) ^ m)) K).bind fun _ =>
          (discardRight : SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
            (Fin (m * n * w)) _).bind fun _ =>
            (SubInstrument.pure x : CPComp (m * n * w) γ)) =
      discardRight.bind fun _ => discardRight.bind fun _ => SubInstrument.pure x := by
  rw [frame_bind_discardRight]
  unfold insReg
  simp only [SubInstrument.bind_assoc, appendBasis_bind_discardRight]

/-- Decompressing the database before the final discards changes nothing. -/
theorem decompL_frame_discards_ret {γ : Type} (x : γ) :
    ((decompL m n w).frame K).bind
        (fun _ => (discardRight : SubInstrument ((Fin (m * n * w) × Fin ((n + 1) ^ m)) × K)
            (Fin (m * n * w) × Fin ((n + 1) ^ m)) K).bind fun _ =>
          (discardRight : SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
            (Fin (m * n * w)) _).bind fun _ =>
            (SubInstrument.pure x : CPComp (m * n * w) γ)) =
      discardRight.bind fun _ => discardRight.bind fun _ => SubInstrument.pure x := by
  rw [frame_bind_discardRight, decompL_bind_discardRight]

omit [NeZero n] in
/-- Dephasing the database before the final discards changes nothing. -/
theorem dephase_frame_discards_ret {γ : Type} (x : γ) :
    ((frameLeft (dephase (Fin ((n + 1) ^ m))) (Fin (m * n * w))).frame K).bind
        (fun _ => (discardRight : SubInstrument ((Fin (m * n * w) × Fin ((n + 1) ^ m)) × K)
            (Fin (m * n * w) × Fin ((n + 1) ^ m)) K).bind fun _ =>
          (discardRight : SubInstrument (Fin (m * n * w) × Fin ((n + 1) ^ m))
            (Fin (m * n * w)) _).bind fun _ =>
            (SubInstrument.pure x : CPComp (m * n * w) γ)) =
      discardRight.bind fun _ => discardRight.bind fun _ => SubInstrument.pure x := by
  rw [frame_bind_discardRight, dephase_bind_discardRight]

/-- **The drawing challenger samples a random function, for stopped runs with a classical
result.** For a signer without `write`, the run of an environment with memory against the
drawing challenger, stopped at the flag `bad`, followed by a classical function `f` of the final
states, is the average over a uniformly random function `H` of the same run against the
classical drawing challenger of `H`. -/
theorem qrunQ_signDrawSys_eq_sample (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω β)
    (μ : β → Δ → ℝ≥0) (hμ : ∀ b, ∑ δ, μ b δ = 1) (out : β → Δ → σ × Fin a)
    (hro : ∀ s y, (sig s y).ReadOnly) (bad : σ → Bool)
    (Z : QStratQ K ζ (QROMEvent c) (QROMOut a) (m * n * w)) {γ : Type} (f : ζ × σ → γ) :
    ((appendBasis (dbEmptyIdx m n)).bind fun _ => (appendBasis Z.initReg).bind fun _ =>
      (qstopQ (signDrawSys (w := w) s₀ sig μ hμ out) bad Z Z.rounds (Z.init, s₀)).bind fun q =>
        discardRight.bind fun _ => discardRight.bind fun _ =>
          (SubInstrument.pure (f q) : CPComp (m * n * w) γ)) =
      (CPComp.sample (Prob.SDistr.uniform (Fin m → Fin n))).bind fun H =>
        (appendBasis ()).bind fun _ => (appendBasis Z.initReg).bind fun _ =>
          (qstopQ (rndDrawSys (w := w) H s₀ sig μ hμ out) bad Z Z.rounds (Z.init, s₀)).bind
            fun q => discardRight.bind fun _ => discardRight.bind fun _ =>
              (SubInstrument.pure (f q) : CPComp (m * n * w) γ) := by
  have hR : ∀ H : Fin m → Fin n,
      ((appendBasis ()).bind fun _ => (appendBasis Z.initReg).bind fun _ =>
        (qstopQ (rndDrawSys (w := w) H s₀ sig μ hμ out) bad Z Z.rounds (Z.init, s₀)).bind
          fun q => discardRight.bind fun _ => discardRight.bind fun _ =>
            (SubInstrument.pure (f q) : CPComp (m * n * w) γ)) =
        (appendBasis (dbOf m n H)).bind fun _ => (appendBasis Z.initReg).bind fun _ =>
          (qstopQ (purDrawSys (w := w) s₀ sig μ hμ out) bad Z Z.rounds (Z.init, s₀)).bind
            fun q => discardRight.bind fun _ => discardRight.bind fun _ =>
              (SubInstrument.pure (f q) : CPComp (m * n * w) γ) := by
    intro H
    rw [← appendBasis_insReg_frame, insReg_frame_qstopQ_draw s₀ sig μ hμ out hro H bad Z]
    simp only [insReg_frame_discards_ret]
  simp only [hR]
  calc ((appendBasis (dbEmptyIdx m n)).bind fun _ => (appendBasis Z.initReg).bind fun _ =>
      (qstopQ (signDrawSys (w := w) s₀ sig μ hμ out) bad Z Z.rounds (Z.init, s₀)).bind fun q =>
        discardRight.bind fun _ => discardRight.bind fun _ =>
          (SubInstrument.pure (f q) : CPComp (m * n * w) γ))
      = (appendBasis (dbEmptyIdx m n)).bind fun _ => (decompL m n w).bind fun _ =>
          (appendBasis Z.initReg).bind fun _ => ((decompL m n w).frame K).bind fun _ =>
          (qstopQ (signDrawSys (w := w) s₀ sig μ hμ out) bad Z Z.rounds (Z.init, s₀)).bind
            fun q => discardRight.bind fun _ => discardRight.bind fun _ =>
            (SubInstrument.pure (f q) : CPComp (m * n * w) γ) := by
        rw [appendBasis_bind_frame, decompL_bind_decompL]
    _ = (appendBasis (dbEmptyIdx m n)).bind fun _ => (decompL m n w).bind fun _ =>
          (appendBasis Z.initReg).bind fun _ =>
          (qstopQ (purDrawSys (w := w) s₀ sig μ hμ out) bad Z Z.rounds (Z.init, s₀)).bind
            fun q => discardRight.bind fun _ => discardRight.bind fun _ =>
            (SubInstrument.pure (f q) : CPComp (m * n * w) γ) := by
        rw [decompL_frame_qstopQ_draw]
        simp only [decompL_frame_discards_ret]
    _ = (appendBasis (dbEmptyIdx m n)).bind fun _ => (decompL m n w).bind fun _ =>
          (appendBasis Z.initReg).bind fun _ =>
          ((frameLeft (dephase (Fin ((n + 1) ^ m))) (Fin (m * n * w))).frame K).bind fun _ =>
          (qstopQ (purDrawSys (w := w) s₀ sig μ hμ out) bad Z Z.rounds (Z.init, s₀)).bind
            fun q => discardRight.bind fun _ => discardRight.bind fun _ =>
            (SubInstrument.pure (f q) : CPComp (m * n * w) γ) := by
        rw [dephase_frame_qstopQ_draw s₀ sig μ hμ out hro]
        simp only [dephase_frame_discards_ret]
    _ = (appendBasis (dbEmptyIdx m n)).bind fun _ => (decompL m n w).bind fun _ =>
          discardRight.bind fun r => (appendBasis r).bind fun _ =>
          (appendBasis Z.initReg).bind fun _ =>
          (qstopQ (purDrawSys (w := w) s₀ sig μ hμ out) bad Z Z.rounds (Z.init, s₀)).bind
            fun q => discardRight.bind fun _ => discardRight.bind fun _ =>
            (SubInstrument.pure (f q) : CPComp (m * n * w) γ) := by
        rw [appendBasis_bind_frame, frameLeft_dephase_eq]
        simp only [SubInstrument.bind_assoc]
    _ = _ := appendBasis_decompL_discardRight _

/-- **The drawing challenger samples a random function.** For a signer without `write`, the
view of an environment with memory against the drawing challenger is the view against the
classical drawing challenger of a uniformly random function. -/
theorem qviewQ_signDrawSys_eq_sample (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω β)
    (μ : β → Δ → ℝ≥0) (hμ : ∀ b, ∑ δ, μ b δ = 1) (out : β → Δ → σ × Fin a)
    (hro : ∀ s y, (sig s y).ReadOnly) (Z : QStratQ K ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    qviewQ (signDrawSys (w := w) s₀ sig μ hμ out) Z =
      (CPComp.sample (Prob.SDistr.uniform (Fin m → Fin n))).bind fun H =>
        qviewQ (rndDrawSys (w := w) H s₀ sig μ hμ out) Z := by
  unfold qviewQ
  simp only [qloopQ_eq_qstopQ]
  exact qrunQ_signDrawSys_eq_sample s₀ sig μ hμ out hro _ Z Prod.fst

/-- **The drawing challenger samples a random function, for stopped runs.** For a signer without
`write`, the flag at the end of the run of an environment with memory against the drawing
challenger, stopped at the flag `bad`, is the flag at the end of the stopped run against the
classical drawing challenger of a uniformly random function. -/
theorem qFlagQ_signDrawSys_eq_sample (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω β)
    (μ : β → Δ → ℝ≥0) (hμ : ∀ b, ∑ δ, μ b δ = 1) (out : β → Δ → σ × Fin a)
    (hro : ∀ s y, (sig s y).ReadOnly) (bad : σ → Bool)
    (Z : QStratQ K ζ (QROMEvent c) (QROMOut a) (m * n * w)) :
    qFlagQ (signDrawSys (w := w) s₀ sig μ hμ out) bad Z =
      (CPComp.sample (Prob.SDistr.uniform (Fin m → Fin n))).bind fun H =>
        qFlagQ (rndDrawSys (w := w) H s₀ sig μ hμ out) bad Z :=
  qrunQ_signDrawSys_eq_sample s₀ sig μ hμ out hro bad Z fun q => bad q.2

/-- The acceptance of a test after a uniform draw of a function, beside a reference register, is
the average over the functions of the acceptance of the continuations. -/
theorem accept_frame_sample_uniform_bind {d r : ℕ} {γ : Type}
    (F : (Fin m → Fin n) → CPComp d γ) (ψ : γ → QTest (Fin d × Fin r))
    {ρ : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ} (hρ : ρ.PosSemidef) :
    accept (((CPComp.sample (Prob.SDistr.uniform (Fin m → Fin n))).bind F).frame (Fin r)) ψ ρ =
      ∑ H : Fin m → Fin n, ((n : ℝ≥0∞) ^ m)⁻¹ * accept ((F H).frame (Fin r)) ψ ρ := by
  have hs : ∀ H, ((CPComp.sample (Prob.SDistr.uniform (Fin m → Fin n))).frame (Fin r)).branch H ρ =
      (((((n : ℝ≥0∞) ^ m)⁻¹.toNNReal : ℝ≥0) : ℝ) : ℂ) • ρ := by
    intro H
    ext p q
    rw [DSubInstrument.branch_frame_apply, MatrixMap.amplify_apply, sample_branch_apply]
    simp [Prob.SDistr.uniform_apply_some]
  rw [SubInstrument.frame_bind, accept_bind _ _ _ hρ, accept, tsum_fintype]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [hs, QTest.map_smul _ _ _ hρ]
  unfold QTest.comp accept
  simp_all

/-- **The acceptance against the drawing challenger is an average.** For a signer without
`write`, the acceptance of a test on the view of an environment with memory against the drawing
challenger, beside a reference register, is the average over uniform functions `H` of the
acceptance against the classical drawing challenger of `H`. -/
theorem accept_qviewQ_signDrawSys_eq_avg (s₀ : σ) (sig : σ → Fin c → SignProg m n Ω β)
    (μ : β → Δ → ℝ≥0) (hμ : ∀ b, ∑ δ, μ b δ = 1) (out : β → Δ → σ × Fin a)
    (hro : ∀ s y, (sig s y).ReadOnly) (Z : QStratQ K ζ (QROMEvent c) (QROMOut a) (m * n * w))
    {r : ℕ} (ψ : ζ → QTest (Fin (m * n * w) × Fin r))
    {ρ : Matrix (Fin (m * n * w) × Fin r) (Fin (m * n * w) × Fin r) ℂ} (hρ : ρ.PosSemidef) :
    accept ((qviewQ (signDrawSys (w := w) s₀ sig μ hμ out) Z).frame (Fin r)) ψ ρ =
      ∑ H : Fin m → Fin n, ((n : ℝ≥0∞) ^ m)⁻¹ *
        accept ((qviewQ (rndDrawSys (w := w) H s₀ sig μ hμ out) Z).frame (Fin r)) ψ ρ := by
  rw [qviewQ_signDrawSys_eq_sample s₀ sig μ hμ out hro Z]
  exact accept_frame_sample_uniform_bind _ ψ hρ

end Draw

end CatCrypt.Quantum.QROM
