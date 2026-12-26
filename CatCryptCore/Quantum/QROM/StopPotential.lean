/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QROM.ProtocolAdaptiveStop
public import CatCryptCore.Quantum.QROM.CompressedSys
public import CatCryptCore.Quantum.QROM.AdaptiveReprogram
public import CatCryptCore.Quantum.QRealizesUpToBad
public import CatCryptCore.Quantum.QRHLReactive

/-!
# Trace preservation and potential bounds for the reading challenger

Lemmas about the compressed-oracle steps of the reading challenger `signerStep` and about the
stopped run of an environment against the classical challenger `rndSys`.

## Main results

* `signerStep_lossless` — the steps of the reading challenger preserve the trace
* `accept_gstop_badT_le_pot` — a potential bound for the stopped joint run
* `flagMass_qFlagQ_le_pot` — a potential bound for the mass of the flag
* `flagMass_qFlagQ_rndSys_le_pot` — the potential bound against the classical challenger
  `rndSys`, from a bound on the classical expectation of a round
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Quantum.QROM

open CatCrypt.Quantum.ReactiveUC
open _root_.Quantum (SubInstrument DSubInstrument)
open CatCrypt.Quantum.OpenSystem (frameLeft frameLeft_branch amplifyLeft_apply_eq_swap
  trace_submatrix_swap)
open scoped NNReal ENNReal ComplexOrder

section Lossless

variable {m n : ℕ} [NeZero n]

/-- Framing a lossless subinstrument on the left preserves losslessness. -/
theorem frameLeft_lossless {N β : Type} [Fintype N] {q : SubInstrument N N β}
    (hq : q.Lossless) (L : Type) [Fintype L] : (frameLeft q L).Lossless := by
  intro ρ
  rw [(frameLeft q L).isCPTNIFamily.familyTrace_apply]
  have h := (hq.frame L).tsum_trace_eq (ρ.submatrix Prod.swap Prod.swap)
  rw [trace_submatrix_swap] at h
  rw [← h]
  refine tsum_congr fun b => ?_
  rw [frameLeft_branch, amplifyLeft_apply_eq_swap, trace_submatrix_swap]
  rfl

/-- The read of the compressed oracle preserves the trace. -/
theorem readOp_lossless (x : Fin m) : (readOp (n := n) x).Lossless :=
  DSubInstrument.lossless_ofKraus _ (readK_complete x)

/-- The write of the compressed oracle preserves the trace. -/
theorem writeOp_lossless (x : Fin m) (v : Fin n) : (writeOp x v).Lossless :=
  (DSubInstrument.lossless_ofKraus _ _).bind fun _ => DSubInstrument.lossless_ret _ _

/-- A classical law of total mass `1` preserves the trace. -/
theorem sampleLaw_lossless {A W : Type} [Fintype A] [DecidableEq A] [Fintype W]
    (μ : W → ℝ≥0) (hμ : ∑ w, μ w = 1) : (sampleLaw μ hμ : SubInstrument A A W).Lossless :=
  DSubInstrument.lossless_ofKraus _ (sampleLaw_complete μ hμ)

/-- A reading attempt preserves the trace. -/
theorem signAtt_lossless {Ω : Type} [Fintype Ω] (d : ℕ) (μ : Ω → ℝ≥0) (hμ : ∑ ω, μ ω = 1)
    (pt : Ω → Fin m) : (signAtt (n := n) d μ hμ pt).Lossless :=
  (sampleLaw_lossless μ hμ).bind fun _ =>
    (frameLeft_lossless (readOp_lossless _) _).bind fun _ => DSubInstrument.lossless_ret _ _

/-- The run of a signer program with lossless attempts preserves the trace. -/
theorem exec_lossless {Ω α : Type} [Fintype Ω] {d : ℕ}
    (att : (μ : Ω → ℝ≥0) → (∑ ω, μ ω = 1) → (Ω → Fin m) →
      SubInstrument (Fin d × Fin ((n + 1) ^ m)) (Fin d × Fin ((n + 1) ^ m)) (Ω × Fin n))
    (hatt : ∀ μ hμ pt, (att μ hμ pt).Lossless) (p : SignProg m n Ω α) :
    (p.exec att).Lossless := by
  induction p with
  | ret a => exact DSubInstrument.lossless_ret _ _
  | read x k ih => exact (frameLeft_lossless (readOp_lossless x) _).bind fun _ => ih _
  | write x v k ih => exact (frameLeft_lossless (writeOp_lossless x v) _).bind fun _ => ih
  | attempt μ hμ pt k ih => exact (hatt μ hμ pt).bind fun r => ih _ _

/-- The compressed oracle query preserves the trace. -/
theorem cmpQuery_lossless (w : ℕ) : (cmpQuery m n w).Lossless := by
  rw [cmpQuery, unitary_eq_ofKraus, relabel_ofKraus]
  exact DSubInstrument.lossless_ofKraus _ _

/-- The steps of the reading challenger preserve the trace. -/
theorem signerStep_lossless {w c a : ℕ} {σ Ω : Type} [Fintype Ω]
    (sig : σ → Fin c → SignProg m n Ω (σ × Fin a)) (s : σ) (e : QROMEvent c) :
    (signerStep (signAtt (m * n * w)) sig s e).Lossless := by
  cases e with
  | query => exact (cmpQuery_lossless w).bind fun _ => DSubInstrument.lossless_ret _ _
  | round y =>
    exact (exec_lossless _ (signAtt_lossless _) _).bind fun _ => DSubInstrument.lossless_ret _ _

end Lossless

section Potential

variable {Y ζ τ E O : Type} [Fintype Y]

/-- The trace of the branch of a subinstrument with one outcome is at most the trace of the
input. -/
theorem ofReal_trace_branch_unit_le {A B : Type} [Fintype A] [Fintype B]
    (q : SubInstrument A B Unit) {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) :
    ENNReal.ofReal (q.branch () ρ).trace.re ≤ ENNReal.ofReal ρ.trace.re :=
  (le_tsum _ ()).trans (tsum_ofReal_trace_le q hρ)

/-- **A potential bound for the stopped run.** If a potential `Φ k` of the states without the
flag, indexed by the number `k` of remaining activations, bounds the expected potential after
a step, a flagged state counting `1`, then the stopped run accepts at the flag with at most
the potential times the trace of the input. -/
theorem accept_gstop_badT_le_pot (nx : ζ → SubInstrument Y Y (ζ × E))
    (st : τ → E → SubInstrument Y Y (τ × O)) (ob : ζ → O → SubInstrument Y Y ζ)
    (bad : τ → Bool) (Φ : ℕ → τ → ℝ≥0∞)
    (hst : ∀ k t e, bad t = false → ∀ X : Matrix Y Y ℂ, X.PosSemidef →
      ∑' p, (if bad p.1 then 1 else Φ k p.1) * ENNReal.ofReal ((st t e).branch p X).trace.re ≤
        Φ (k + 1) t * ENNReal.ofReal X.trace.re) :
    ∀ (k : ℕ) (c : ζ × τ), bad c.2 = false → ∀ ρ : Matrix Y Y ℂ, ρ.PosSemidef →
      accept (gstop nx st ob bad k c) (badT bad) ρ ≤ Φ k c.2 * ENNReal.ofReal ρ.trace.re := by
  intro k
  induction k with
  | zero =>
    intro c hc ρ _
    simp [gstop, accept_pure, badT, hc, QTest.zero]
  | succ k ih =>
    intro c hc ρ hρ
    rw [accept_gstop_succ nx st ob bad _ k c hρ]
    have hp : ∀ (a : ζ × E) (p : τ × O) (X : Matrix Y Y ℂ), X.PosSemidef →
        (QTest.comp (if bad p.1 then SubInstrument.pure (a.1, p.1) else
          (ob a.1 p.2).bind fun z => gstop nx st ob bad k (z, p.1)) (badT bad)).toFun X ≤
        (if bad p.1 then 1 else Φ k p.1) * ENNReal.ofReal X.trace.re := by
      intro a p X hX
      by_cases hb : bad p.1 = true
      · simp only [hb, ↓reduceIte, one_mul]
        change accept _ _ _ ≤ _
        rw [accept_pure]
        simp [badT, hb, QTest.trace]
      · have hb' : bad p.1 = false := by simpa using hb
        simp only [hb', Bool.false_eq_true, ↓reduceIte]
        change accept _ _ _ ≤ _
        rw [accept_bind_eq_tsum _ _ _ hX]
        calc _ ≤ ∑' z, Φ k p.1 * ENNReal.ofReal ((ob a.1 p.2).branch z X).trace.re :=
              tsum_le_tsum fun z =>
                ih _ hb' _ ((ob a.1 p.2).posSemidef_branch_apply z hX)
          _ = Φ k p.1 * ∑' z, ENNReal.ofReal ((ob a.1 p.2).branch z X).trace.re :=
              ENNReal.tsum_mul_left
          _ ≤ _ := by gcongr; exact tsum_ofReal_trace_le _ hX
    calc _ ≤ ∑' a, Φ (k + 1) c.2 * ENNReal.ofReal ((nx c.1).branch a ρ).trace.re :=
          tsum_le_tsum fun a =>
            (tsum_le_tsum fun p => hp a p _ ((st c.2 a.2).posSemidef_branch_apply p
              ((nx c.1).posSemidef_branch_apply a hρ))).trans
            (hst k c.2 a.2 hc _ ((nx c.1).posSemidef_branch_apply a hρ))
      _ = Φ (k + 1) c.2 * ∑' a, ENNReal.ofReal ((nx c.1).branch a ρ).trace.re :=
          ENNReal.tsum_mul_left
      _ ≤ _ := by gcongr; exact tsum_ofReal_trace_le _ hρ

/-- **A potential bound for the flag.** If a potential of the states without the flag bounds
the expected potential after every step of `S`, a flagged state counting `1`, then the mass
of the flag in the run of every environment is at most the potential of the initial state at
the number of activations. -/
theorem flagMass_qFlagQ_le_pot {H K : Type} [Fintype H] [DecidableEq H] [Fintype K]
    [DecidableEq K] {d : ℕ} (S : QSys H τ E O d) (bad : τ → Bool) (Z : QStratQ K ζ E O d)
    (Φ : ℕ → τ → ℝ≥0∞) (hinit : bad S.init = false)
    (hst : ∀ (r k : ℕ) t e, bad t = false →
      ∀ X : Matrix (((Fin d × H) × K) × Fin r) (((Fin d × H) × K) × Fin r) ℂ, X.PosSemidef →
        ∑' p, (if bad p.1 then 1 else Φ k p.1) *
            ENNReal.ofReal ((((S.step t e).frame K).frame (Fin r)).branch p X).trace.re ≤
          Φ (k + 1) t * ENNReal.ofReal X.trace.re) :
    flagMass (qFlagQ S bad Z) ≤ Φ Z.rounds S.init := by
  refine flagMass_le _ fun r ρ hρ htr => ?_
  have hρ₀ := ((appendBasis S.initReg).frame (Fin r)).posSemidef_branch_apply () hρ
  have hρ₁ := ((appendBasis Z.initReg).frame (Fin r)).posSemidef_branch_apply () hρ₀
  rw [ofReal_flag_eq S bad Z (Fin r) hρ]
  simp only [qstopQ, gstop_frame]
  refine (accept_gstop_badT_le_pot _ _ _ bad Φ (hst r) Z.rounds (Z.init, S.init) hinit _
    hρ₁).trans ?_
  have htr₁ := (ofReal_trace_branch_unit_le ((appendBasis Z.initReg).frame (Fin r)) hρ₀).trans
    (ofReal_trace_branch_unit_le ((appendBasis S.initReg).frame (Fin r)) hρ)
  calc _ ≤ Φ Z.rounds S.init * ENNReal.ofReal ρ.trace.re := by gcongr
    _ ≤ Φ Z.rounds S.init * 1 := by gcongr; exact ENNReal.ofReal_le_one.2 htr
    _ = _ := mul_one _

/-- Relabelling the basis states of a classical law gives the classical law. -/
theorem relabel_sampleLaw {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype W] (e : A ≃ B) (ν : W → ℝ≥0) (hν : ∑ w, ν w = 1) :
    relabel e (sampleLaw ν hν : SubInstrument A A W) = sampleLaw ν hν := by
  refine DSubInstrument.ext <| funext fun x => LinearMap.ext fun ρ => ?_
  rw [relabel_branch, reindexMap_apply, sampleLaw_branch, sampleLaw_branch]
  ext i j
  simp

/-- The weighted trace of the outcomes of a classical law `ν` that returns `G ω` is the
expectation of the weight under `ν` times the trace of the input. -/
theorem tsum_sampleLaw_bind_pure_branch {A W α : Type} [Fintype A] [DecidableEq A] [Fintype W]
    (ν : W → ℝ≥0) (hν : ∑ w, ν w = 1) (G : W → α) (f : α → ℝ≥0∞) (X : Matrix A A ℂ)
    (hX : X.PosSemidef) :
    ∑' p, f p * ENNReal.ofReal (((sampleLaw ν hν).bind fun ω =>
        (SubInstrument.pure (G ω) : SubInstrument A A α)).branch p X).trace.re =
      (∑ ω, (ν ω : ℝ≥0∞) * f (G ω)) * ENNReal.ofReal X.trace.re := by
  classical
  have hb : ∀ p, ENNReal.ofReal (((sampleLaw ν hν).bind fun ω =>
      (SubInstrument.pure (G ω) : SubInstrument A A α)).branch p X).trace.re =
      ∑ ω, if p = G ω then (ν ω : ℝ≥0∞) * ENNReal.ofReal X.trace.re else 0 := by
    intro p
    have ht : ∀ ω, (((ν ω : ℝ) : ℂ) • (SubInstrument.pure (G ω) : SubInstrument A A α).branch p
        X).trace.re = if p = G ω then (ν ω : ℝ) * X.trace.re else 0 := by
      intro ω
      split_ifs with h
      · subst h
        rw [SubInstrument.branch_pure_self, LinearMap.id_apply, Matrix.trace_smul, smul_eq_mul,
          Complex.re_ofReal_mul]
      · rw [SubInstrument.branch_pure_of_ne h]
        simp
    have htr : 0 ≤ X.trace.re := (Complex.nonneg_iff.mp hX.trace_nonneg).1
    rw [sampleLaw_bind_branch, Matrix.trace_sum, Complex.re_sum]
    simp only [ht]
    rw [ENNReal.ofReal_sum_of_nonneg (fun ω _ => by split_ifs <;> positivity)]
    refine Finset.sum_congr rfl fun ω _ => ?_
    split_ifs
    · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
    · simp
  have hs : ∀ ω, ∑' p, f p * (if p = G ω then (ν ω : ℝ≥0∞) * ENNReal.ofReal X.trace.re
      else 0) = f (G ω) * ((ν ω : ℝ≥0∞) * ENNReal.ofReal X.trace.re) := by
    intro ω
    simp only [mul_ite, mul_zero]
    exact tsum_ite_eq _ _
  simp only [hb, Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  simp only [hs, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ω _ => by ring

end Potential

section RndSys

variable {m n w c a : ℕ} [NeZero n] {σ Ω : Type} [Fintype Ω] {K R : Type} [Fintype K]
  [Fintype R]

/-- A round of the classical challenger `rndSys`, framed: the weighted trace of its outcomes is
the classical expectation of the weight of the round's result times the trace of the input. -/
theorem rndSys_round_tsum_eq (H : Fin m → Fin n) (s₀ : σ)
    (sig : σ → Fin c → SignProg m n Ω (σ × Fin a)) (s : σ) (y : Fin c)
    (f : σ × QROMOut a → ℝ≥0∞)
    (X : Matrix (((Fin (m * n * w) × Unit) × K) × R) (((Fin (m * n * w) × Unit) × K) × R) ℂ)
    (hX : X.PosSemidef) :
    ∑' p, f p * ENNReal.ofReal (((((rndSys (w := w) H s₀ sig).step s (.round y)).frame K).frame
        R).branch p X).trace.re =
      (sig s y).expect (fun r => f (r.1, .answer r.2)) H * ENNReal.ofReal X.trace.re := by
  classical
  obtain ⟨Ω', _, ν, hν, F, hexp, hrun⟩ :=
    (sig s y).exists_runC_eq_sampleLaw (d := m * n * w) H
  have hstep : (((rndSys (w := w) H s₀ sig).step s (.round y)).frame K).frame R =
      (sampleLaw ν hν).bind fun ω =>
        SubInstrument.pure ((F ω).1, QROMOut.answer (F ω).2) := by
    simp only [rndSys, CatCrypt.Quantum.CPComp.qbind,
    CatCrypt.Quantum.CPComp.qpure]
    rw [hrun, relabel_bind, relabel_sampleLaw]
    simp only [relabel_pure, SubInstrument.frame_bind, sampleLaw_frame, SubInstrument.frame_pure]
  rw [hstep, tsum_sampleLaw_bind_pure_branch _ _ _ _ _ hX, hexp]

/-- A query of the classical challenger `rndSys`, framed: the weighted trace of its outcomes
is at most the weight of the unchanged state times the trace of the input. -/
theorem rndSys_query_tsum_le (H : Fin m → Fin n) (s₀ : σ)
    (sig : σ → Fin c → SignProg m n Ω (σ × Fin a)) (s : σ) (f : σ × QROMOut a → ℝ≥0∞)
    (X : Matrix (((Fin (m * n * w) × Unit) × K) × R) (((Fin (m * n * w) × Unit) × K) × R) ℂ)
    (hX : X.PosSemidef) :
    ∑' p, f p * ENNReal.ofReal (((((rndSys (w := w) H s₀ sig).step s .query).frame K).frame
        R).branch p X).trace.re ≤ f (s, .done) * ENNReal.ofReal X.trace.re := by
  classical
  simp only [rndSys, CatCrypt.Quantum.CPComp.qbind,
    CatCrypt.Quantum.CPComp.qpure, relabel_bind, relabel_pure,
    SubInstrument.frame_bind, SubInstrument.frame_pure]
  rw [tsum_eq_single (s, QROMOut.done) ?_]
  · rw [bind_unit_branch_apply, SubInstrument.branch_pure_self, LinearMap.id_apply]
    exact mul_le_mul_of_nonneg_left (ofReal_trace_branch_unit_le _ hX) zero_le
  · intro p hp
    rw [bind_unit_branch_apply, SubInstrument.branch_pure_of_ne hp]
    simp

/-- **A potential bound for the flag against `rndSys`.** If a potential `Φ k` of the signer
states without the flag, monotone in the number `k` of remaining activations, bounds the
classical expectation of the potential after every round, a flagged state counting `1`, then
the mass of the flag in the run of every environment is at most the potential of the initial
state at the number of activations. -/
theorem flagMass_qFlagQ_rndSys_le_pot {ζ : Type} [DecidableEq K] (H : Fin m → Fin n) (s₀ : σ)
    (sig : σ → Fin c → SignProg m n Ω (σ × Fin a)) (bad : σ → Bool)
    (Z : QStratQ K ζ (QROMEvent c) (QROMOut a) (m * n * w)) (Φ : ℕ → σ → ℝ≥0∞)
    (hinit : bad s₀ = false) (hmono : ∀ k s, bad s = false → Φ k s ≤ Φ (k + 1) s)
    (hround : ∀ k s y, bad s = false →
      (sig s y).expect (fun r => if bad r.1 then 1 else Φ k r.1) H ≤ Φ (k + 1) s) :
    flagMass (qFlagQ (rndSys (w := w) H s₀ sig) bad Z) ≤ Φ Z.rounds s₀ := by
  refine flagMass_qFlagQ_le_pot _ bad Z Φ hinit fun r k t e ht X hX => ?_
  cases e with
  | query =>
    refine (rndSys_query_tsum_le H s₀ sig t _ X hX).trans ?_
    simp only [ht, Bool.false_eq_true, ↓reduceIte]
    gcongr
    exact hmono k t ht
  | round y =>
    rw [rndSys_round_tsum_eq H s₀ sig t y _ X hX]
    gcongr
    exact hround k t y ht

end RndSys

end CatCrypt.Quantum.QROM
