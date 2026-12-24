/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QRealizesStep
public import CatCryptCore.Quantum.SubInstrumentOrder
public import CatCryptCore.Quantum.QPullbackCascade

/-!
# Identical until a classical flag, for quantum reactive systems

A classical predicate `bad` on the state of a quantum reactive system `R` is a flag. Two
systems `R` and `J` are identical until the flag when, at every state `t` without the flag, the
step of `R` preserves the trace and its branches without the flag, carried to the states of `J`
by a map `f`, lie below the step of `J` at `f t` in Selinger's order (`AgreesOffBad`). A step
of `R` from a flagged state reaches only flagged states. Then the views of every environment
with quantum memory against `R` and against `J` are within the mass of the flag
(`QRealizesQB.of_upToBad`): the largest probability, over inputs with a reference register,
that the run of `R` raises the flag. The run that measures it stops at the first step that
raises the flag (`qstopQ`), before the environment observes the output: an environment may
discard the branch in which it sees a flagged output, so the flag at the end of the full run
does not bound the distance.

The proof splits the acceptance of a test after the real run into the part without the flag,
which is below the acceptance after the run of `J` (Selinger's order is preserved along the
run), and the flagged part. The acceptance after the run of `J` exceeds the unflagged real part
by at most the mass that the real steps send to flagged states, since the real steps preserve
the trace. The induction runs over a joint run on an arbitrary register (`gloop`, `gstop`),
which the reference register of the diamond distance frames.

## Main definitions

* `ReactiveUC.gloop`, `ReactiveUC.gstop` — the joint run and the run stopped at the flag, on an
  arbitrary register
* `ReactiveUC.qrunQ` — the joint run with the final system state
* `ReactiveUC.qstopQ`, `ReactiveUC.qFlagQ` — the run stopped at the flag, and the flag at its end
* `ReactiveUC.flagMass` — the largest mass of the outcome `true`
* `ReactiveUC.AgreesOffBad` — trace preservation and the order off the flag

## Main results

* `ReactiveUC.sidist_qviewQ_le_flagMass` — identical until the flag, as a bound on the diamond
  distance of the views of one environment
* `ReactiveUC.QRealizesQB.of_upToBad` — identical until the flag, against environments with
  quantum memory
* `ReactiveUC.QRealizesSimQB.of_upToBad` — the same behind a simulator
* `ReactiveUC.flagMass_or_le` — the mass of a disjunction of flags is at most the sum

## References

* [Bellare, Rogaway — The Security of Triple Encryption and a Framework for Code-Based
  Game-Playing Proofs, EUROCRYPT 2006], the fundamental lemma of game playing
* [Unruh — Quantum Relational Hoare Logic, POPL 2019], the rule for a classical bad event
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Quantum.ReactiveUC

open _root_.Quantum
open CatCrypt.Crypto.UCMonad.DiamondNorm
open UCMonad.QuantumUC
open scoped ENNReal NNReal ComplexOrder

/-! ## Tests and acceptance -/

section Tests

variable {Y : Type} [Fintype Y] {α β : Type}

/-- The test that accepts with the trace. -/
def QTest.trace (Y : Type) [Fintype Y] : QTest Y where
  toFun M := ENNReal.ofReal M.trace.re
  map_tsum M hM hs := by
    have hsum := linearMap_summable (Matrix.traceLinearMap Y ℂ ℂ) hs
    have hre := Complex.reCLM.map_tsum hsum
    simp only [Complex.reCLM_apply] at hre
    have h := linearMap_map_tsum (Matrix.traceLinearMap Y ℂ ℂ) hs
    simp only [Matrix.traceLinearMap_apply] at h hre
    rw [h, hre]
    exact ENNReal.ofReal_tsum_of_nonneg (fun i => (hM i).trace_re_nonneg)
      (Complex.reCLM.summable hsum)
  map_smul t M hM := by
    rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
      ENNReal.ofReal_mul (NNReal.coe_nonneg t), ENNReal.ofReal_coe_nnreal]
  le_trace _ _ := le_rfl

/-- The test that rejects. -/
def QTest.zero (Y : Type) [Fintype Y] : QTest Y where
  toFun _ := 0
  map_tsum _ _ _ := by simp
  map_smul _ _ _ := by simp
  le_trace _ _ := by simp

/-- A test is additive on positive semidefinite matrices. -/
theorem QTest.toFun_add (φ : QTest Y) {M N : Matrix Y Y ℂ} (hM : M.PosSemidef)
    (hN : N.PosSemidef) : φ.toFun (M + N) = φ.toFun M + φ.toFun N := by
  have h := φ.map_tsum (fun b : Bool => if b then M else N)
    (fun b => by cases b <;> simpa) (hasSum_fintype _).summable
  simpa [tsum_bool, add_comm] using h

/-- The acceptance after a sequence, as a sum over the outcomes of the first subinstrument. -/
theorem accept_bind_eq_tsum (p : SubInstrument Y Y α) (k : α → SubInstrument Y Y β)
    (ψ : β → QTest Y) {ρ : Matrix Y Y ℂ} (hρ : ρ.PosSemidef) :
    accept (p.bind k) ψ ρ = ∑' a, accept (k a) ψ (p.branch a ρ) :=
  accept_bind p k ψ hρ

/-- The acceptance after `pure a` is the test at `a`. -/
theorem accept_pure (a : α) (ψ : α → QTest Y) (ρ : Matrix Y Y ℂ) :
    accept (SubInstrument.pure a : SubInstrument Y Y α) ψ ρ = (ψ a).toFun ρ := by
  rw [accept, tsum_eq_single a fun b hb => by
    rw [SubInstrument.branch_pure_of_ne hb, LinearMap.zero_apply]
    exact (ψ b).map_zero, SubInstrument.branch_pure_self]
  rfl

/-- The acceptance after the failing subinstrument is `0`. -/
theorem accept_fail (ψ : α → QTest Y) (ρ : Matrix Y Y ℂ) :
    accept (SubInstrument.fail : SubInstrument Y Y α) ψ ρ = 0 := by
  simp [accept, QTest.map_zero]

/-- The acceptance is at most the trace of the input. -/
theorem accept_le_trace (p : SubInstrument Y Y α) (ψ : α → QTest Y) {ρ : Matrix Y Y ℂ}
    (hρ : ρ.PosSemidef) : accept p ψ ρ ≤ (QTest.trace Y).toFun ρ :=
  (QTest.comp p ψ).le_trace ρ hρ

/-- The acceptance of the trace test after a lossless subinstrument is the trace. -/
theorem accept_trace_of_lossless {p : SubInstrument Y Y α} (hp : p.Lossless)
    {ρ : Matrix Y Y ℂ} (hρ : ρ.PosSemidef) :
    accept p (fun _ => QTest.trace Y) ρ = (QTest.trace Y).toFun ρ := by
  have hs := p.isCPTNIFamily.summable_apply ρ
  have h := (QTest.trace Y).map_tsum (fun a => p.branch a ρ)
    (fun a => p.posSemidef_branch_apply a hρ) hs
  rw [accept, ← h]
  change ENNReal.ofReal _ = ENNReal.ofReal _
  have h2 := linearMap_map_tsum (Matrix.traceLinearMap Y ℂ ℂ) hs
  simp only [Matrix.traceLinearMap_apply] at h2
  rw [h2, hp.tsum_trace_eq ρ]

/-- Tests that agree on positive semidefinite matrices have the same acceptance. -/
theorem accept_congr (p : SubInstrument Y Y α) {ψ φ : α → QTest Y}
    (h : ∀ a X, X.PosSemidef → (ψ a).toFun X = (φ a).toFun X) {ρ : Matrix Y Y ℂ}
    (hρ : ρ.PosSemidef) : accept p ψ ρ = accept p φ ρ :=
  tsum_congr fun a => h a _ (p.posSemidef_branch_apply a hρ)

/-- The acceptance is monotone in Selinger's order. -/
theorem accept_mono {p q : SubInstrument Y Y α} (h : p ≤ q) (ψ : α → QTest Y)
    {ρ : Matrix Y Y ℂ} (hρ : ρ.PosSemidef) : accept p ψ ρ ≤ accept q ψ ρ := by
  refine tsum_le_tsum fun a => ?_
  have hD := SubInstrument.posSemidef_sub_branch_of_le h a hρ
  have h1 := (ψ a).toFun_add (p.posSemidef_branch_apply a hρ) hD
  rw [add_sub_cancel] at h1
  rw [h1]
  exact le_self_add

/-- The failing subinstrument is the least element of Selinger's order. -/
theorem fail_le (q : SubInstrument Y Y α) :
    (SubInstrument.fail : SubInstrument Y Y α) ≤ q := fun a => by
  simpa using q.isCP_branch a

/-- Framing is monotone in Selinger's order. -/
theorem frame_mono {p q : SubInstrument Y Y α} (h : p ≤ q) (W : Type) [Fintype W] :
    p.frame W ≤ q.frame W := by
  intro a
  have e := Quantum.MatrixMap.amplify_add (R := W) (p.branch a) (q.branch a - p.branch a)
  rw [add_sub_cancel] at e
  simp only [DSubInstrument.branch_frame_apply]
  rw [e, add_sub_cancel_left]
  exact (h a).amplify (R := W)

/-- The acceptance after a sequence whose first part has the single outcome `()`. -/
theorem accept_bind_unit {Y₁ Y₂ Y₃ : Type} [Fintype Y₁] [Fintype Y₂] [Fintype Y₃]
    (p : SubInstrument Y₁ Y₂ Unit) (q : SubInstrument Y₂ Y₃ β) (ψ : β → QTest Y₃)
    {ρ : Matrix Y₁ Y₁ ℂ} (hρ : ρ.PosSemidef) :
    accept (p.bind fun _ => q) ψ ρ = accept q ψ (p.branch () ρ) := by
  rw [accept_bind _ _ _ hρ]
  exact (tsum_eq_single () fun b hb => absurd rfl hb).trans rfl

end Tests

/-! ## The joint run on an arbitrary register -/

section Generic

variable {Y : Type} [Fintype Y] {τ υ ζ E O : Type}

/-- The joint run on the register `Y` of the environment operations `nx` (the choice of an
event) and `ob` (the observation of an output) with the system steps `st`, for `n`
activations. -/
def gloop (nx : ζ → SubInstrument Y Y (ζ × E)) (st : τ → E → SubInstrument Y Y (τ × O))
    (ob : ζ → O → SubInstrument Y Y ζ) : ℕ → ζ × τ → SubInstrument Y Y (ζ × τ)
  | 0, c => SubInstrument.pure c
  | n + 1, c => (nx c.1).bind fun a => (st c.2 a.2).bind fun p =>
      (ob a.1 p.2).bind fun z => gloop nx st ob n (z, p.1)

/-- The joint run of `gloop`, stopped at the first step that reaches a state with the flag
`bad`, before the environment observes the output of that step. -/
def gstop (nx : ζ → SubInstrument Y Y (ζ × E)) (st : τ → E → SubInstrument Y Y (τ × O))
    (ob : ζ → O → SubInstrument Y Y ζ) (bad : τ → Bool) :
    ℕ → ζ × τ → SubInstrument Y Y (ζ × τ)
  | 0, c => SubInstrument.pure c
  | n + 1, c => (nx c.1).bind fun a => (st c.2 a.2).bind fun p =>
      if bad p.1 then SubInstrument.pure (a.1, p.1) else
        (ob a.1 p.2).bind fun z => gstop nx st ob bad n (z, p.1)

/-- The outcomes of a real step without the flag, carried to the ideal states by `f`; the
flagged outcomes fail. -/
def offBad (f : τ → υ) (bad : τ → Bool) (p : τ × O) : SubInstrument Y Y (υ × O) :=
  if bad p.1 then SubInstrument.fail else SubInstrument.pure (f p.1, p.2)

/-- The tests `ψ` on the ideal outcomes, read at the real outcomes without the flag; the
flagged outcomes reject. -/
def goodT (f : τ → υ) (bad : τ → Bool) (ψ : ζ × υ → QTest Y) (c : ζ × τ) : QTest Y :=
  if bad c.2 then QTest.zero Y else ψ (c.1, f c.2)

/-- The trace test at the flagged outcomes and the rejecting test elsewhere. -/
def badT (bad : τ → Bool) (c : ζ × τ) : QTest Y :=
  if bad c.2 then QTest.trace Y else QTest.zero Y

variable (nx : ζ → SubInstrument Y Y (ζ × E)) (st : τ → E → SubInstrument Y Y (τ × O))
  (st' : υ → E → SubInstrument Y Y (υ × O)) (ob : ζ → O → SubInstrument Y Y ζ)
  (f : τ → υ) (bad : τ → Bool)

/-- The acceptance after one step of `gloop`, as the acceptance after the system step of the
tests that continue the run. -/
theorem accept_gloop_succ (ψ : ζ × τ → QTest Y) (n : ℕ) (c : ζ × τ) {ρ : Matrix Y Y ℂ}
    (hρ : ρ.PosSemidef) :
    accept (gloop nx st ob (n + 1) c) ψ ρ = ∑' a, accept (st c.2 a.2)
      (fun p => QTest.comp ((ob a.1 p.2).bind fun z => gloop nx st ob n (z, p.1)) ψ)
      ((nx c.1).branch a ρ) := by
  simp only [gloop]
  rw [accept_bind_eq_tsum _ _ _ hρ]
  refine tsum_congr fun a => ?_
  rw [accept_bind_eq_tsum _ _ _ ((nx c.1).posSemidef_branch_apply a hρ)]
  rfl

/-- The acceptance after one step of `gstop`, as the acceptance after the system step of the
tests that stop at the flag or continue the run. -/
theorem accept_gstop_succ (ψ : ζ × τ → QTest Y) (n : ℕ) (c : ζ × τ) {ρ : Matrix Y Y ℂ}
    (hρ : ρ.PosSemidef) :
    accept (gstop nx st ob bad (n + 1) c) ψ ρ = ∑' a, accept (st c.2 a.2)
      (fun p => QTest.comp (if bad p.1 then SubInstrument.pure (a.1, p.1) else
        (ob a.1 p.2).bind fun z => gstop nx st ob bad n (z, p.1)) ψ)
      ((nx c.1).branch a ρ) := by
  simp only [gstop]
  rw [accept_bind_eq_tsum _ _ _ hρ]
  refine tsum_congr fun a => ?_
  rw [accept_bind_eq_tsum _ _ _ ((nx c.1).posSemidef_branch_apply a hρ)]
  rfl

/-- From a flagged state, the run without the flag accepts nothing. -/
theorem accept_gloop_goodT_of_bad
    (hM : ∀ t e p, bad t = true → (st t e).branch p ≠ 0 → bad p.1 = true)
    (ψ : ζ × υ → QTest Y) :
    ∀ (n : ℕ) (c : ζ × τ), bad c.2 = true → ∀ ρ : Matrix Y Y ℂ, ρ.PosSemidef →
      accept (gloop nx st ob n c) (goodT f bad ψ) ρ = 0 := by
  intro n
  induction n with
  | zero => intro c hc ρ hρ; simp [gloop, accept_pure, goodT, hc, QTest.zero]
  | succ n ih =>
    intro c hc ρ hρ
    rw [accept_gloop_succ nx st ob _ n c hρ]
    have hρa : ∀ a, ((nx c.1).branch a ρ).PosSemidef :=
      fun a => (nx c.1).posSemidef_branch_apply a hρ
    have key : ∀ a p, (QTest.comp ((ob a.1 p.2).bind fun z => gloop nx st ob n (z, p.1))
        (goodT f bad ψ)).toFun ((st c.2 a.2).branch p ((nx c.1).branch a ρ)) = 0 := by
      intro a p
      by_cases h0 : (st c.2 a.2).branch p = 0
      · simp [h0, QTest.comp, QTest.map_zero]
      · have hX := (st c.2 a.2).posSemidef_branch_apply p (hρa a)
        change accept _ _ _ = 0
        rw [accept_bind_eq_tsum _ _ _ hX]
        exact (tsum_congr fun z => ih _ (hM _ _ _ hc h0) _
          ((ob a.1 p.2).posSemidef_branch_apply z hX)).trans (by simp)
    simp [accept, key]

/-- **One step.** If a lossless step `P`, restricted to its outcomes without the flag and carried
by `f`, lies below `Q`, then the acceptance after `Q` exceeds the unflagged acceptance after `P`
by at most the mass that `P` sends to flagged states. -/
theorem accept_le_of_offBad {P : SubInstrument Y Y (τ × O)} {Q : SubInstrument Y Y (υ × O)}
    (hP : P.Lossless) (hle : P.bind (offBad f bad) ≤ Q) (K : υ × O → QTest Y)
    {ρ : Matrix Y Y ℂ} (hρ : ρ.PosSemidef) :
    accept Q K ρ ≤ accept P (fun p => if bad p.1 then QTest.zero Y else K (f p.1, p.2)) ρ +
      accept P (fun p => if bad p.1 then QTest.trace Y else QTest.zero Y) ρ := by
  have hg : ∀ φ : υ × O → QTest Y, accept (P.bind (offBad f bad)) φ ρ =
      accept P (fun p => if bad p.1 then QTest.zero Y else φ (f p.1, p.2)) ρ := by
    intro φ
    rw [accept_bind _ _ _ hρ]
    refine accept_congr P (fun p X hX => ?_) hρ
    by_cases hb : bad p.1 = true
    · simp [offBad, hb, QTest.comp, accept_fail, QTest.zero]
    · simp [offBad, hb, QTest.comp, accept_pure]
  have h3 : accept P (fun _ => QTest.trace Y) ρ =
      accept P (fun p => if bad p.1 then QTest.zero Y else QTest.trace Y) ρ +
        accept P (fun p => if bad p.1 then QTest.trace Y else QTest.zero Y) ρ := by
    simp only [accept]
    rw [← tsum_add]
    refine tsum_congr fun p => ?_
    by_cases hb : bad p.1 = true <;> simp [hb, QTest.zero]
  have h4 : ∀ q, (K q).toFun (Q.branch q ρ) +
        (QTest.trace Y).toFun ((P.bind (offBad f bad)).branch q ρ)
      ≤ (K q).toFun ((P.bind (offBad f bad)).branch q ρ) +
        (QTest.trace Y).toFun (Q.branch q ρ) := by
    intro q
    have hX := (P.bind (offBad f bad)).posSemidef_branch_apply q hρ
    have hD := SubInstrument.posSemidef_sub_branch_of_le hle q hρ
    have hQ : Q.branch q ρ = (P.bind (offBad f bad)).branch q ρ +
        (Q.branch q ρ - (P.bind (offBad f bad)).branch q ρ) := (add_sub_cancel _ _).symm
    have hK := (K q).le_trace _ hD
    rw [hQ, (K q).toFun_add hX hD, (QTest.trace Y).toFun_add hX hD]
    calc
      _ ≤ (K q).toFun ((P.bind (offBad f bad)).branch q ρ) +
          (QTest.trace Y).toFun (Q.branch q ρ - (P.bind (offBad f bad)).branch q ρ) +
          (QTest.trace Y).toFun ((P.bind (offBad f bad)).branch q ρ) := by
        gcongr
        exact hK
      _ = _ := by ring
  have h5 : accept Q K ρ + accept (P.bind (offBad f bad)) (fun _ => QTest.trace Y) ρ ≤
      accept (P.bind (offBad f bad)) K ρ + accept Q (fun _ => QTest.trace Y) ρ := by
    simp only [accept]
    rw [← tsum_add, ← tsum_add]
    exact tsum_le_tsum fun q => h4 q
  have h6 := accept_le_trace Q (fun _ => QTest.trace Y) hρ
  have h7 := accept_trace_of_lossless hP hρ
  have h8 : accept (P.bind (offBad f bad)) (fun _ => QTest.trace Y) ρ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (accept_le_trace (P.bind (offBad f bad)) (fun _ => QTest.trace Y) hρ)
  have hA : accept P (fun p => if bad p.1 then QTest.zero Y else QTest.trace Y) ρ =
      accept (P.bind (offBad f bad)) (fun _ => QTest.trace Y) ρ :=
    (hg (fun _ => QTest.trace Y)).symm
  rw [hg K] at h5
  refine ENNReal.le_of_add_le_add_right h8 ?_
  calc _ ≤ _ := h5
    _ ≤ accept P (fun p => if bad p.1 then QTest.zero Y else K (f p.1, p.2)) ρ +
        (QTest.trace Y).toFun ρ := by gcongr
    _ = _ := by rw [← h7, h3, hA]; ring

/-- If the unflagged outcomes of `P`, carried by `f`, lie below `Q`, and the tests `G` vanish at the
flagged outcomes and lie below the tests `Φ` at the unflagged ones, then `P` accepts `G` at most as
much as `Q` accepts `Φ`. -/
theorem accept_le_of_order {P : SubInstrument Y Y (τ × O)} {Q : SubInstrument Y Y (υ × O)}
    (hle : P.bind (offBad f bad) ≤ Q) (G : τ × O → QTest Y) (Φ : υ × O → QTest Y)
    (hbad : ∀ p, bad p.1 = true → ∀ X : Matrix Y Y ℂ, X.PosSemidef → (G p).toFun X = 0)
    (hgood : ∀ p, bad p.1 = false → ∀ X : Matrix Y Y ℂ, X.PosSemidef →
      (G p).toFun X ≤ (Φ (f p.1, p.2)).toFun X)
    {ρ : Matrix Y Y ℂ} (hρ : ρ.PosSemidef) : accept P G ρ ≤ accept Q Φ ρ := by
  calc accept P G ρ ≤ accept P (fun p => QTest.comp (offBad f bad p) Φ) ρ := by
        refine tsum_le_tsum fun p => ?_
        have hX := P.posSemidef_branch_apply p hρ
        by_cases hb : bad p.1 = true
        · rw [hbad p hb _ hX]
          exact zero_le
        · have hb' : bad p.1 = false := by simpa using hb
          refine (hgood p hb' _ hX).trans_eq ?_
          simp [offBad, hb, QTest.comp, accept_pure]
    _ = accept (P.bind (offBad f bad)) Φ ρ := (accept_bind _ _ _ hρ).symm
    _ ≤ accept Q Φ ρ := accept_mono hle Φ hρ

/-- **Order along the run.** From a state without the flag, the acceptance of the run of `st`
at its outcomes without the flag is at most the acceptance of the run of `st'`. -/
theorem accept_gloop_goodT_le
    (hO : ∀ t e, bad t = false → (st t e).bind (offBad f bad) ≤ st' (f t) e)
    (hM : ∀ t e p, bad t = true → (st t e).branch p ≠ 0 → bad p.1 = true)
    (ψ : ζ × υ → QTest Y) :
    ∀ (n : ℕ) (c : ζ × τ), bad c.2 = false → ∀ ρ : Matrix Y Y ℂ, ρ.PosSemidef →
      accept (gloop nx st ob n c) (goodT f bad ψ) ρ ≤
        accept (gloop nx st' ob n (c.1, f c.2)) ψ ρ := by
  intro n
  induction n with
  | zero => intro c hc ρ hρ; simp [gloop, accept_pure, goodT, hc]
  | succ n ih =>
    intro c hc ρ hρ
    rw [accept_gloop_succ nx st ob _ n c hρ, accept_gloop_succ nx st' ob _ n (c.1, f c.2) hρ]
    refine tsum_le_tsum fun a => ?_
    refine accept_le_of_order f bad (hO _ _ hc) _ _ ?_ ?_
      ((nx c.1).posSemidef_branch_apply a hρ)
    · intro p hp X hX
      change accept _ _ _ = 0
      rw [accept_bind_eq_tsum _ _ _ hX]
      exact (tsum_congr fun z => accept_gloop_goodT_of_bad nx st ob f bad hM ψ n (z, p.1) hp _
        ((ob a.1 p.2).posSemidef_branch_apply z hX)).trans (by simp)
    · intro p hp X hX
      change accept _ _ _ ≤ accept _ _ _
      rw [accept_bind_eq_tsum _ _ _ hX, accept_bind_eq_tsum _ _ _ hX]
      exact tsum_le_tsum fun z => ih (z, p.1) hp _ ((ob a.1 p.2).posSemidef_branch_apply z hX)

/-- **Excess of the ideal run.** From a state without the flag, the acceptance of the run of
`st'` is at most the unflagged acceptance of the run of `st` plus the mass of the stopped run at
the flag. -/
theorem accept_gloop_le_goodT_add
    (hL : ∀ t e, bad t = false → (st t e).Lossless)
    (hO : ∀ t e, bad t = false → (st t e).bind (offBad f bad) ≤ st' (f t) e)
    (ψ : ζ × υ → QTest Y) :
    ∀ (n : ℕ) (c : ζ × τ), bad c.2 = false → ∀ ρ : Matrix Y Y ℂ, ρ.PosSemidef →
      accept (gloop nx st' ob n (c.1, f c.2)) ψ ρ ≤
        accept (gloop nx st ob n c) (goodT f bad ψ) ρ +
          accept (gstop nx st ob bad n c) (badT bad) ρ := by
  intro n
  induction n with
  | zero => intro c hc ρ hρ; simp [gloop, gstop, accept_pure, goodT, badT, hc, QTest.zero]
  | succ n ih =>
    intro c hc ρ hρ
    rw [accept_gloop_succ nx st' ob _ n (c.1, f c.2) hρ, accept_gloop_succ nx st ob _ n c hρ,
      accept_gstop_succ nx st ob bad _ n c hρ, ← tsum_add]
    refine tsum_le_tsum fun a => ?_
    refine (accept_le_of_offBad f bad (hL _ _ hc) (hO _ _ hc) _
      ((nx c.1).posSemidef_branch_apply a hρ)).trans ?_
    simp only [accept]
    rw [← tsum_add, ← tsum_add]
    refine tsum_le_tsum fun p => ?_
    have hX := (st c.2 a.2).posSemidef_branch_apply p ((nx c.1).posSemidef_branch_apply a hρ)
    by_cases hb : bad p.1 = true
    · have e : (QTest.comp (SubInstrument.pure (a.1, p.1) : SubInstrument Y Y (ζ × τ))
          (badT bad)).toFun ((st c.2 a.2).branch p ((nx c.1).branch a ρ)) =
          (QTest.trace Y).toFun ((st c.2 a.2).branch p ((nx c.1).branch a ρ)) := by
        simp [QTest.comp, accept_pure, badT, hb]
      simp only [hb, ↓reduceIte]
      rw [e]
      simp [QTest.zero]
    · have hb' : bad p.1 = false := by simpa using hb
      simp only [hb', Bool.false_eq_true, ↓reduceIte]
      simp only [QTest.zero, add_zero]
      change accept (A := Y) (B := Y) _ _ _ ≤
        accept (A := Y) (B := Y) _ _ _ + accept (A := Y) (B := Y) _ _ _
      rw [accept_bind_eq_tsum _ _ _ hX, accept_bind_eq_tsum _ _ _ hX,
        accept_bind_eq_tsum _ _ _ hX, ← tsum_add]
      exact tsum_le_tsum fun z => ih (z, p.1) hb' _ ((ob a.1 p.2).posSemidef_branch_apply z hX)

/-- **The flagged part.** From a state without the flag, the acceptance of the run at its
flagged outcomes is at most the mass of the stopped run at the flag. -/
theorem accept_gloop_flag_le (ψ : ζ × τ → QTest Y) :
    ∀ (n : ℕ) (c : ζ × τ), bad c.2 = false → ∀ ρ : Matrix Y Y ℂ, ρ.PosSemidef →
      accept (gloop nx st ob n c) (fun c' => if bad c'.2 then ψ c' else QTest.zero Y) ρ ≤
        accept (gstop nx st ob bad n c) (badT bad) ρ := by
  intro n
  induction n with
  | zero => intro c hc ρ hρ; simp [gloop, gstop, accept_pure, hc, QTest.zero]
  | succ n ih =>
    intro c hc ρ hρ
    rw [accept_gloop_succ nx st ob _ n c hρ, accept_gstop_succ nx st ob bad _ n c hρ]
    refine tsum_le_tsum fun a => ?_
    refine tsum_le_tsum fun p => ?_
    have hX := (st c.2 a.2).posSemidef_branch_apply p ((nx c.1).posSemidef_branch_apply a hρ)
    by_cases hb : bad p.1 = true
    · simp only [hb]
      exact (accept_le_trace _ _ hX).trans_eq (by simp [QTest.comp, accept_pure, badT, hb])
    · have hb' : bad p.1 = false := by simpa using hb
      simp only [hb', Bool.false_eq_true, ↓reduceIte]
      change accept (A := Y) (B := Y) _ _ _ ≤ accept (A := Y) (B := Y) _ _ _
      rw [accept_bind_eq_tsum _ _ _ hX, accept_bind_eq_tsum _ _ _ hX]
      exact tsum_le_tsum fun z => ih (z, p.1) hb' _ ((ob a.1 p.2).posSemidef_branch_apply z hX)

/-- **Identical until the flag on a register.** From a state without the flag, the acceptances
of the runs of `st` and `st'` of tests on the environment state differ by at most the mass of
the stopped run at the flag. -/
theorem absDiff_accept_gloop_le
    (hL : ∀ t e, bad t = false → (st t e).Lossless)
    (hO : ∀ t e, bad t = false → (st t e).bind (offBad f bad) ≤ st' (f t) e)
    (hM : ∀ t e p, bad t = true → (st t e).branch p ≠ 0 → bad p.1 = true)
    (χ : ζ → QTest Y) (n : ℕ) (c : ζ × τ) (hc : bad c.2 = false) {ρ : Matrix Y Y ℂ}
    (hρ : ρ.PosSemidef) :
    absDiff (accept (gloop nx st ob n c) (fun c' => χ c'.1) ρ)
      (accept (gloop nx st' ob n (c.1, f c.2)) (fun c' => χ c'.1) ρ) ≤
        accept (gstop nx st ob bad n c) (badT bad) ρ := by
  have hA : accept (gloop nx st ob n c) (fun c' => χ c'.1) ρ =
      accept (gloop nx st ob n c) (goodT f bad (fun c' => χ c'.1)) ρ +
        accept (gloop nx st ob n c)
          (fun c' => if bad c'.2 then χ c'.1 else QTest.zero Y) ρ := by
    simp only [accept]
    rw [← tsum_add]
    refine tsum_congr fun c' => ?_
    by_cases hb : bad c'.2 = true <;> simp [goodT, hb, QTest.zero]
  have h1 := accept_gloop_goodT_le nx st st' ob f bad hO hM (fun c' => χ c'.1) n c hc ρ hρ
  have h2 := accept_gloop_le_goodT_add nx st st' ob f bad hL hO (fun c' => χ c'.1) n c hc ρ hρ
  have h3 := accept_gloop_flag_le nx st ob bad (fun c' => χ c'.1) n c hc ρ hρ
  rw [hA]
  refine max_le (tsub_le_iff_right.2 ?_) (tsub_le_iff_right.2 ?_)
  · calc _ = _ + _ := add_comm _ _
      _ ≤ _ := add_le_add h3 h1
  · calc _ ≤ _ := h2
      _ = _ + _ := add_comm _ _
      _ ≤ _ := by gcongr; exact le_self_add

/-- The mass of the run stopped at a disjunction of two flags is at most the sum of the masses
of the runs stopped at each flag. -/
theorem accept_gstop_or_le (bad₁ bad₂ : τ → Bool) :
    ∀ (n : ℕ) (c : ζ × τ) (ρ : Matrix Y Y ℂ), ρ.PosSemidef →
      accept (gstop nx st ob (fun t => bad₁ t || bad₂ t) n c)
          (badT fun t => bad₁ t || bad₂ t) ρ ≤
        accept (gstop nx st ob bad₁ n c) (badT bad₁) ρ +
          accept (gstop nx st ob bad₂ n c) (badT bad₂) ρ := by
  intro n
  induction n with
  | zero =>
    intro c ρ hρ
    rcases h1 : bad₁ c.2 <;> rcases h2 : bad₂ c.2 <;>
      simp [gstop, accept_pure, badT, h1, h2, QTest.zero]
  | succ n ih =>
    intro c ρ hρ
    rw [accept_gstop_succ nx st ob (fun t => bad₁ t || bad₂ t) _ n c hρ,
      accept_gstop_succ nx st ob bad₁ _ n c hρ, accept_gstop_succ nx st ob bad₂ _ n c hρ,
      ← tsum_add]
    refine tsum_le_tsum fun a => ?_
    simp only [accept]
    rw [← tsum_add]
    refine tsum_le_tsum fun p => ?_
    have hX := (st c.2 a.2).posSemidef_branch_apply p ((nx c.1).posSemidef_branch_apply a hρ)
    rcases h1 : bad₁ p.1 <;> rcases h2 : bad₂ p.1
    · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      change accept (A := Y) (B := Y) _ _ _ ≤
        accept (A := Y) (B := Y) _ _ _ + accept (A := Y) (B := Y) _ _ _
      rw [accept_bind_eq_tsum _ _ _ hX, accept_bind_eq_tsum _ _ _ hX,
        accept_bind_eq_tsum _ _ _ hX, ← tsum_add]
      exact tsum_le_tsum fun z => ih (z, p.1) _ ((ob a.1 p.2).posSemidef_branch_apply z hX)
    all_goals simp [QTest.comp, accept_pure, badT, h1, h2]

/-- Framing the joint run frames its parts. -/
theorem gloop_frame (W : Type) [Fintype W] :
    ∀ (n : ℕ) (c : ζ × τ), (gloop nx st ob n c).frame W =
      gloop (fun z => (nx z).frame W) (fun t e => (st t e).frame W)
        (fun z o => (ob z o).frame W) n c := by
  intro n
  induction n with
  | zero => intro c; simp [gloop]
  | succ n ih => intro c; simp [gloop, SubInstrument.frame_bind, ih]

/-- Framing the stopped run frames its parts. -/
theorem gstop_frame (W : Type) [Fintype W] :
    ∀ (n : ℕ) (c : ζ × τ), (gstop nx st ob bad n c).frame W =
      gstop (fun z => (nx z).frame W) (fun t e => (st t e).frame W)
        (fun z o => (ob z o).frame W) bad n c := by
  intro n
  induction n with
  | zero => intro c; simp [gstop]
  | succ n ih =>
    intro c
    simp only [gstop, SubInstrument.frame_bind]
    congr 1; funext a; congr 1; funext p
    split <;> simp [SubInstrument.frame_bind, ih]

end Generic

/-! ## Systems -/

section Systems

variable {H H' K M : Type} [Fintype H] [DecidableEq H] [Fintype H'] [DecidableEq H']
  [Fintype K] [DecidableEq K] [Fintype M] [DecidableEq M]
variable {τ υ σ ζ E O EG OG : Type} {d : ℕ}

/-- The joint run of the environment `Z` and the system `S` with the final system state kept. -/
def qrunQ (S : QSys H τ E O d) (Z : QStratQ K ζ E O d) : CPComp d (ζ × τ) :=
  (appendBasis S.initReg).bind fun _ => (appendBasis Z.initReg).bind fun _ =>
    (qloopQ S Z Z.rounds (Z.init, S.init)).bind fun c =>
      discardRight.bind fun _ => discardRight.bind fun _ => SubInstrument.pure c

/-- The joint run of `Z` and `S` for `n` activations, stopped at the first step of `S` that
reaches a state with the flag `bad`. -/
def qstopQ (S : QSys H τ E O d) (bad : τ → Bool) (Z : QStratQ K ζ E O d) :
    ℕ → ζ × τ → SubInstrument ((Fin d × H) × K) ((Fin d × H) × K) (ζ × τ) :=
  gstop (fun z => envPlace H (Z.next z)) (fun t e => (S.step t e).frame K)
    (fun z o => envPlace H (Z.obs z o)) bad

/-- The flag at the end of the run of `Z` and `S` stopped at the flag `bad`. -/
def qFlagQ (S : QSys H τ E O d) (bad : τ → Bool) (Z : QStratQ K ζ E O d) : CPComp d Bool :=
  (appendBasis S.initReg).bind fun _ => (appendBasis Z.initReg).bind fun _ =>
    (qstopQ S bad Z Z.rounds (Z.init, S.init)).bind fun c =>
      discardRight.bind fun _ => discardRight.bind fun _ => SubInstrument.pure (bad c.2)

/-- The largest mass of the outcome `true` of `p`, over reference registers `Fin r` and
positive semidefinite inputs of trace at most `1`. -/
def flagMass (p : CPComp d Bool) : ℝ≥0∞ :=
  ⨆ (r : ℕ) (ρ : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ) (_ : ρ.PosSemidef)
    (_ : ρ.trace.re ≤ 1), ENNReal.ofReal (((p.frame (Fin r)).branch true ρ).trace.re)

/-- `R` and `J` agree off the flag `bad` along the state map `f`: at every state `t` without
the flag, the step of `R` preserves the trace, and its outcomes without the flag, carried by
`f`, lie below the step of `J` at `f t` in Selinger's order. -/
def AgreesOffBad {υ : Type} (R : QSys H τ E O d) (J : QSys H υ E O d) (f : τ → υ)
    (bad : τ → Bool) : Prop :=
  ∀ t e, bad t = false →
    (R.step t e).Lossless ∧ (R.step t e).bind (offBad f bad) ≤ J.step (f t) e

omit [DecidableEq H] [DecidableEq K] in
/-- The joint run of a system and an environment with memory is a `gloop`. -/
theorem qloopQ_eq_gloop (S : QSys H τ E O d) (Z : QStratQ K ζ E O d) :
    ∀ (n : ℕ) (c : ζ × τ), qloopQ S Z n c =
      gloop (fun z => envPlace H (Z.next z)) (fun t e => (S.step t e).frame K)
        (fun z o => envPlace H (Z.obs z o)) n c := by
  intro n
  induction n with
  | zero => intro c; rfl
  | succ n ih => intro c; simp only [qloopQ, gloop, ih]

/-- The acceptance after the views' preparation and run, framed by a register `W`: the run is
accepted with the tests that continue with the final discards, from the state after the two
preparations. -/
theorem accept_view_frame (S : QSys H τ E O d) (Z : QStratQ K ζ E O d) (W : Type) [Fintype W]
    {γ β' : Type} (L : SubInstrument ((Fin d × H) × K) ((Fin d × H) × K) γ)
    (T : γ → SubInstrument ((Fin d × H) × K) (Fin d) β') (ψ : β' → QTest (Fin d × W))
    {ρ : Matrix (Fin d × W) (Fin d × W) ℂ} (hρ : ρ.PosSemidef) :
    accept (((appendBasis S.initReg).bind fun _ => (appendBasis Z.initReg).bind fun _ =>
        L.bind T).frame W) ψ ρ =
      accept (L.frame W) (fun c => QTest.comp ((T c).frame W) ψ)
        (((appendBasis Z.initReg).frame W).branch ()
          (((appendBasis S.initReg).frame W).branch () ρ)) := by
  have h1 := ((appendBasis S.initReg).frame W).posSemidef_branch_apply () hρ
  simp only [SubInstrument.frame_bind]
  rw [accept_bind_unit _ _ _ hρ, accept_bind_unit _ _ _ h1]
  exact accept_bind _ _ _ (((appendBasis Z.initReg).frame W).posSemidef_branch_apply () h1)

/-- The acceptance of the trace test after a lossless subinstrument is the trace, between two
registers. -/
theorem accept_trace_of_lossless_gen {A B α : Type} [Fintype A] [Fintype B]
    {p : SubInstrument A B α} (hp : p.Lossless) {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) :
    accept p (fun _ => QTest.trace B) ρ = (QTest.trace A).toFun ρ := by
  have hs := p.isCPTNIFamily.summable_apply ρ
  have h := (QTest.trace B).map_tsum (fun a => p.branch a ρ)
    (fun a => p.posSemidef_branch_apply a hρ) hs
  rw [accept, ← h]
  change ENNReal.ofReal _ = ENNReal.ofReal _
  have h2 := linearMap_map_tsum (Matrix.traceLinearMap B ℂ ℂ) hs
  simp only [Matrix.traceLinearMap_apply] at h2
  rw [h2, hp.tsum_trace_eq ρ]

/-- A mass is at most `flagMass` when its input is admissible. -/
theorem ofReal_le_flagMass (p : CPComp d Bool) (r : ℕ)
    {ρ : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace.re ≤ 1) :
    ENNReal.ofReal (((p.frame (Fin r)).branch true ρ).trace.re) ≤ flagMass p :=
  le_iSup_of_le r (le_iSup_of_le ρ (le_iSup_of_le hρ (le_iSup_of_le htr le_rfl)))

/-- `flagMass` is at most `c` when every admissible input gives mass at most `c`. -/
theorem flagMass_le (p : CPComp d Bool) {c : ℝ≥0∞}
    (h : ∀ (r : ℕ) (ρ : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ), ρ.PosSemidef →
      ρ.trace.re ≤ 1 → ENNReal.ofReal (((p.frame (Fin r)).branch true ρ).trace.re) ≤ c) :
    flagMass p ≤ c :=
  iSup_le fun r => iSup_le fun ρ => iSup_le fun hρ => iSup_le fun htr => h r ρ hρ htr

/-- Discarding the right factor is lossless. -/
theorem lossless_discardRight' {A H' : Type} [Fintype A] [DecidableEq A] [Fintype H']
    [DecidableEq H'] : (discardRight : SubInstrument (A × H') A H').Lossless :=
  DSubInstrument.lossless_ofKraus _ discardKraus_complete

/-- The discards at the end of a view, returning a flag. -/
theorem accept_discards_flag (W : Type) [Fintype W] (b : Bool) {X : Matrix _ _ ℂ}
    (hX : X.PosSemidef) :
    (QTest.comp (((discardRight.bind fun _ => discardRight.bind fun _ =>
      SubInstrument.pure b : SubInstrument ((Fin d × H) × K) (Fin d) Bool).frame W))
        fun b => if b then QTest.trace (Fin d × W) else QTest.zero (Fin d × W)).toFun X =
      (if b then QTest.trace _ else QTest.zero _ : QTest _).toFun X := by
  set D0 : SubInstrument ((Fin d × H) × K) (Fin d) H := discardRight.bind fun _ => discardRight
    with hD0
  have e : (discardRight.bind fun _ => discardRight.bind fun _ =>
      SubInstrument.pure b : SubInstrument ((Fin d × H) × K) (Fin d) Bool) =
      D0.bind fun _ => SubInstrument.pure b := by
    simp [hD0, SubInstrument.bind_assoc]
  have hl : (D0.frame W).Lossless :=
    (lossless_discardRight'.bind fun _ => lossless_discardRight').frame W
  have key : accept ((D0.bind fun _ => SubInstrument.pure b).frame W)
      (fun b => if b then QTest.trace (Fin d × W) else QTest.zero (Fin d × W)) X =
      accept (D0.frame W)
        (fun _ => if b then QTest.trace (Fin d × W) else QTest.zero (Fin d × W)) X := by
    simp only [SubInstrument.frame_bind]
    rw [accept_bind _ _ _ hX]
    refine tsum_congr fun a => ?_
    simp [QTest.comp, accept_pure]
  rw [e]
  change accept _ _ X = _
  rw [key]
  cases b
  · simp [accept, QTest.zero]
  · exact accept_trace_of_lossless_gen hl hX

/-- The mass of the flag at the end of the run stopped at the flag is the acceptance of the
stopped run at the flagged outcomes. -/
theorem ofReal_flag_eq (S : QSys H τ E O d) (bad : τ → Bool) (Z : QStratQ K ζ E O d)
    (W : Type) [Fintype W] {ρ : Matrix (Fin d × W) (Fin d × W) ℂ} (hρ : ρ.PosSemidef) :
    ENNReal.ofReal ((((qFlagQ S bad Z).frame W).branch true ρ).trace.re) =
      accept ((qstopQ S bad Z Z.rounds (Z.init, S.init)).frame W) (badT bad)
        (((appendBasis Z.initReg).frame W).branch ()
          (((appendBasis S.initReg).frame W).branch () ρ)) := by
  have hρ₁ := ((appendBasis Z.initReg).frame W).posSemidef_branch_apply ()
    (((appendBasis S.initReg).frame W).posSemidef_branch_apply () hρ)
  have h0 : ENNReal.ofReal ((((qFlagQ S bad Z).frame W).branch true ρ).trace.re) =
      accept ((qFlagQ S bad Z).frame W)
        (fun b => if b then QTest.trace (Fin d × W) else QTest.zero (Fin d × W)) ρ := by
    simp [accept, QTest.trace, QTest.zero]
  rw [h0, qFlagQ, accept_view_frame S Z W _ _ _ hρ]
  exact accept_congr _ (fun c X hX => accept_discards_flag W (bad c.2) hX) hρ₁

/-- Framing commutes with the sequence with the outcomes off the flag. -/
theorem frame_bind_offBad {Y : Type} [Fintype Y] (f : τ → υ) (bad : τ → Bool) (W : Type)
    [Fintype W] (P : SubInstrument Y Y (τ × O)) :
    (P.frame W).bind (offBad f bad) = (P.bind (offBad f bad)).frame W := by
  rw [SubInstrument.frame_bind]
  congr 1
  funext p
  unfold offBad
  split <;> simp

/-- A nonzero branch of a framed subinstrument comes from a nonzero branch. -/
theorem branch_ne_of_frame {Y α : Type} [Fintype Y] (W : Type) [Fintype W]
    (P : SubInstrument Y Y α) (a : α) (h : (P.frame W).branch a ≠ 0) : P.branch a ≠ 0 :=
  fun h0 => h (by rw [DSubInstrument.branch_frame_apply, h0, MatrixMap.amplify_zero])

/-- **Identical until a classical flag, per test.** Under the hypotheses of
`QRealizesQB.of_upToBad`, the diamond distance of the views of an environment `Z` with quantum
memory against `R` and against `J` is at most the mass of the flag raised by the run of `R`
stopped at the flag. -/
theorem sidist_qviewQ_le_flagMass {υ : Type} (R : QSys H τ E O d) (J : QSys H υ E O d)
    (f : τ → υ) (bad : τ → Bool) (hinit : f R.init = J.init) (hreg : R.initReg = J.initReg)
    (hgood : bad R.init = false)
    (hmono : ∀ t ev p, bad t = true → (R.step t ev).branch p ≠ 0 → bad p.1 = true)
    (hagree : AgreesOffBad R J f bad) (Z : QStratQ K ζ E O d) :
    sidist (qviewQ R Z) (qviewQ J Z) ≤ flagMass (qFlagQ R bad Z) := by
  refine iSup_le fun r => iSup_le fun ρ => iSup_le fun hρ => iSup_le fun htr =>
    iSup_le fun ψ => ?_
  have hρ₁ := ((appendBasis Z.initReg).frame (Fin r)).posSemidef_branch_apply ()
    (((appendBasis R.initReg).frame (Fin r)).posSemidef_branch_apply () hρ)
  simp only [qviewQ, ← hinit, ← hreg]
  rw [accept_view_frame R Z (Fin r) _ _ _ hρ, accept_view_frame R Z (Fin r) _ _ _ hρ,
    qloopQ_eq_gloop, qloopQ_eq_gloop, gloop_frame, gloop_frame]
  have hL : ∀ t e, bad t = false → (((R.step t e).frame K).frame (Fin r)).Lossless :=
    fun t e hb => ((hagree t e hb).1.frame K).frame _
  have hO : ∀ t e, bad t = false → (((R.step t e).frame K).frame (Fin r)).bind (offBad f bad) ≤
      ((J.step (f t) e).frame K).frame (Fin r) := by
    intro t e hb
    rw [frame_bind_offBad, frame_bind_offBad]
    exact frame_mono (frame_mono (hagree t e hb).2 K) _
  have hM : ∀ t e p, bad t = true → (((R.step t e).frame K).frame (Fin r)).branch p ≠ 0 →
      bad p.1 = true := fun t e p hb hne =>
    hmono t e p hb (branch_ne_of_frame K _ p (branch_ne_of_frame (Fin r) _ p hne))
  refine (absDiff_accept_gloop_le (nx := fun z => (envPlace H (Z.next z)).frame (Fin r))
    (st := fun t e => ((R.step t e).frame K).frame (Fin r))
    (st' := fun t e => ((J.step t e).frame K).frame (Fin r))
    (ob := fun z o => (envPlace H (Z.obs z o)).frame (Fin r)) f bad hL hO hM
    (fun z => QTest.comp ((discardRight.bind fun _ => discardRight.bind fun _ =>
      SubInstrument.pure z : SubInstrument ((Fin d × H) × K) (Fin d) ζ).frame (Fin r)) ψ)
    Z.rounds (Z.init, R.init) hgood hρ₁).trans ?_
  calc _ = accept ((qstopQ R bad Z Z.rounds (Z.init, R.init)).frame (Fin r)) (badT bad) _ := by
        simp only [qstopQ, gstop_frame]
    _ = ENNReal.ofReal ((((qFlagQ R bad Z).frame (Fin r)).branch true ρ).trace.re) :=
        (ofReal_flag_eq R bad Z (Fin r) hρ).symm
    _ ≤ _ := ofReal_le_flagMass _ r hρ htr

/-- **Identical until a classical flag.** If `R` and `J` agree off the flag `bad` along `f`,
start in states related by `f` with the same basis state of the private register and no flag,
and a step of `R` from a flagged state reaches only flagged states, then the views of every
environment with quantum memory against `R` and `J` are within the mass of the flag raised by
the run of `R` stopped at the flag. -/
theorem QRealizesQB.of_upToBad {υ : Type} (R : QSys H τ E O d) (J : QSys H υ E O d)
    (f : τ → υ) (bad : τ → Bool) (hinit : f R.init = J.init) (hreg : R.initReg = J.initReg)
    (hgood : bad R.init = false)
    (hmono : ∀ t ev p, bad t = true → (R.step t ev).branch p ≠ 0 → bad p.1 = true)
    (hagree : AgreesOffBad R J f bad) :
    QRealizesQB R J fun _ _ _ _ Z => flagMass (qFlagQ R bad Z) := by
  intro K _ _ ζ Z
  have hsd : cpDist (qviewQ R Z) (qviewQ J Z) ≤ sidist (qviewQ R Z) (qviewQ J Z) :=
    (qdistDiamond_toQComp_le (fun _ : Unit => qviewQ R Z) fun _ => qviewQ J Z).trans
      (iSup_le fun _ => le_rfl)
  exact hsd.trans (sidist_qviewQ_le_flagMass R J f bad hinit hreg hgood hmono hagree Z)

/-- **Identical until a classical flag, behind a simulator.** If `R` agrees off the flag with
the ideal system `I` behind the simulator `S` (`S.attachQ I`), then `R` realizes `I` behind `S`
up to the mass of the flag. -/
theorem QRealizesSimQB.of_upToBad (R : QSys (H' × M) τ E O d) (I : QSys H' υ EG OG d)
    (S : QSimQ M σ E O EG OG d) (f : τ → υ × σ) (bad : τ → Bool)
    (hinit : f R.init = (I.init, S.init)) (hreg : R.initReg = (I.initReg, S.initReg))
    (hgood : bad R.init = false)
    (hmono : ∀ t ev p, bad t = true → (R.step t ev).branch p ≠ 0 → bad p.1 = true)
    (hagree : AgreesOffBad R (S.attachQ I) f bad) :
    QRealizesSimQB R I S fun _ _ _ _ Z => flagMass (qFlagQ R bad Z) :=
  (QRealizesSimQB_iff_attachQ R I S _).2
    (QRealizesQB.of_upToBad R (S.attachQ I) f bad hinit hreg hgood hmono hagree)

/-- The mass of a disjunction of two flags is at most the sum of the masses of the flags. -/
theorem flagMass_or_le (S : QSys H τ E O d) (bad₁ bad₂ : τ → Bool) (Z : QStratQ K ζ E O d) :
    flagMass (qFlagQ S (fun t => bad₁ t || bad₂ t) Z) ≤
      flagMass (qFlagQ S bad₁ Z) + flagMass (qFlagQ S bad₂ Z) := by
  refine flagMass_le _ fun r ρ hρ htr => ?_
  have hρ₁ := ((appendBasis Z.initReg).frame (Fin r)).posSemidef_branch_apply ()
    (((appendBasis S.initReg).frame (Fin r)).posSemidef_branch_apply () hρ)
  rw [ofReal_flag_eq S _ Z (Fin r) hρ]
  refine le_trans ?_ (add_le_add (ofReal_le_flagMass _ r hρ htr) (ofReal_le_flagMass _ r hρ htr))
  rw [ofReal_flag_eq S bad₁ Z (Fin r) hρ, ofReal_flag_eq S bad₂ Z (Fin r) hρ]
  simp only [qstopQ, gstop_frame]
  exact accept_gstop_or_le _ _ _ bad₁ bad₂ Z.rounds (Z.init, S.init) _ hρ₁

end Systems

/-! ## An instance -/

section Example

variable {d : ℕ}

/-- A system that outputs its flag and then raises it. -/
def flagSys (d : ℕ) : QSys Unit Bool Unit Bool d where
  init := false
  initReg := ()
  step t _ := SubInstrument.pure (true, t)

/-- A system with one state that always outputs `false`. -/
def quietSys (d : ℕ) : QSys Unit Unit Unit Bool d where
  init := ()
  initReg := ()
  step _ _ := SubInstrument.pure ((), false)

/-- `flagSys` and `quietSys` differ from the second activation on, after the flag is raised;
they are identical until the flag. -/
theorem flagSys_realizesQB_quietSys :
    QRealizesQB (flagSys d) (quietSys d) fun _ _ _ _ Z => flagMass (qFlagQ (flagSys d) id Z) := by
  refine QRealizesQB.of_upToBad (flagSys d) (quietSys d) (fun _ => ()) id rfl rfl rfl ?_ ?_
  · intro t ev p ht hp
    have : p = (true, t) := by
      by_contra hne
      exact hp (by simp [flagSys, SubInstrument.branch_pure_of_ne hne])
    simp [this]
  · intro t e ht
    refine ⟨?_, ?_⟩
    · exact DSubInstrument.lossless_ret (fun _ => _) _
    · change ((SubInstrument.pure (true, t)).bind (offBad (fun _ => ()) id)) ≤ _
      rw [SubInstrument.pure_bind]
      simp only [offBad]
      exact fail_le _

end Example

end CatCrypt.Quantum.ReactiveUC
