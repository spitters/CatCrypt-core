/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.InstrChoreoConcGraded
public import QuantumFoundations.Observe
public import CatCryptCore.Crypto.Bridges.IrisBridge.RelationalQ0QuantumRel

/-!
# The quantum instance of the graded step relation

Subinstruments on a register `R` (`Quantum.SubInstrument R R`, the monad of the quantum
projection systems `SysH.toQRSys`) carry a graded relational lifting `qSubLift` with the diagonal
law. Two subinstruments are related at grade `ε` along `r` when a joint subinstrument on pairs
of outcomes, supported on `r`, lies below each of them after relabelling to the component
(Selinger's order), and loses at most `ε` times the trace of the input against the output mass of
each. The diagonal law holds by relabelling a subinstrument to the diagonal. A failing branch of
a continuation is matched by the failing subinstrument, so the bind rule needs no coupling outside
the relation.

The joint lifting of `QComp d` (`RelationalQ0Rel.qJointLift`) measures the deficit of a coupling
against the trace of the input, so a computation that loses trace has no grade-`0` coupling with
itself: `QComp.qfail` at dimension `1` is a counterexample to its diagonal law
(`not_qJointLift_qfail_self`). `qSubLift` measures the deficit against the output mass of the
two computations.

## Main definitions

* `qmass p X`: the output mass of the subinstrument `p` on the input `X`.
* `qSubLift ε r m₁ m₂`: the joint sub-coupling lifting.
* `instRelQ0LiftSubInstrument`, `instRelQ0MonadCompatSubInstrument`,
  `instRelQ0LiftReflSubInstrument`: the instances at `SubInstrument R R`.

## Main results

* `not_qJointLift_qfail_self`: the joint lifting of `QComp d` fails the diagonal law.
* `qSubLift_pure`, `qSubLift_bind`, `qSubLift_mono_rel`, `qSubLift_mono_eps`: the laws.
* `qSubLift_refl`: the diagonal law.
* `qmass_bind_le_of_qSubLift`, `outcomeMeasure_le_of_qSubLift`: adequacy; related computations
  followed by a common continuation have output masses, and outcome measures, within `ε`.
* `not_qSubLift_pure_ne`: at grade `0` the lifting along equality separates distinct pure
  computations.
* `outcomeMeasure_viewH_le_of_stepRelG`: a step relation at grade `ε` between systems over
  subinstruments gives outcome measures of the views within `n * ε` after `n` activations, for
  every environment over subinstruments.
* `qDistSys_outcomeMeasure_eq_conc`: the quantum projection systems have equal outcome measures
  of their views.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal Matrix ComplexOrder

noncomputable section

namespace CatCrypt.Crypto.Choreography.Instr.Conc

open _root_.Quantum

/-! ## The joint lifting of `QComp` fails the diagonal law -/

section Counterexample

open CatCrypt.Quantum CatCrypt.Quantum.RelationalQ0Rel CatCrypt.Quantum.RelationalWP
  CatCrypt.Quantum.PartialTrace

/-- At dimension `1` every vector of `H ⊗ H` lies in quantum equality. -/
theorem symSub_one_mem (v : Fin (1 * 1) → ℂ) : v ∈ symSub 1 := by
  rw [mem_symSub]
  ext i
  rw [swapMat_mulVec_apply]
  congr 1
  exact Fin.ext (by have := i.isLt; have := (swapIdx 1 i).isLt; omega)

/-- **The joint quantum lifting fails the diagonal law.** The failing computation is not related
to itself at grade `0`: the deficit of `qJointLift` is measured against the trace of the input,
and the failing computation has no output. -/
theorem not_qJointLift_qfail_self :
    ¬ qJointLift (d := 1) 0 (@Eq Unit) QComp.qfail QComp.qfail := by
  intro h
  obtain ⟨S, σ, hσ⟩ := h (ρ₁ := partialTrace₂ (1 : Matrix (Fin (1 * 1)) (Fin (1 * 1)) ℂ))
    (ρ₂ := partialTrace₁ (1 : Matrix (Fin (1 * 1)) (Fin (1 * 1)) ℂ))
    ⟨1, Matrix.PosSemidef.one, fun x => symSub_one_mem _, rfl, rfl⟩
  have hdom := (hσ.dom_fst ()).trace_re_nonneg
  have hpt : ∀ p, (partialTrace₂ (σ p)).trace.re = (σ p).trace.re := fun p => by
    rw [trace_partialTrace₂]
  simp only [QComp.qfail, LinearMap.zero_apply, zero_sub, Matrix.trace_neg, Complex.neg_re,
    Matrix.trace_sum, Complex.re_sum, hpt, Left.nonneg_neg_iff] at hdom
  rw [Finset.filter_true_of_mem fun _ _ => trivial] at hdom
  have hdef := hσ.deficit
  rw [zero_mul, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, trace_partialTrace₂,
    trace_partialTrace₁] at hdef
  have h1 : (1 : Matrix (Fin (1 * 1)) (Fin (1 * 1)) ℂ).trace.re = 1 := by simp
  linarith

end Counterexample

/-! ## Output mass of a subinstrument -/

variable {R : Type} [Fintype R] {α β γ δ' : Type}

/-- The output mass of the subinstrument `p` on the input `X`: the sum over the outcomes of the
traces of the branches. -/
def qmass (p : SubInstrument R R α) (X : Matrix R R ℂ) : ℝ≥0∞ :=
  ∑' a, ENNReal.ofReal (p.branch a X).trace.re

/-- The output mass is at most the trace of the input. -/
theorem qmass_le (p : SubInstrument R R α) {X : Matrix R R ℂ} (hX : X.PosSemidef) :
    qmass p X ≤ ENNReal.ofReal X.trace.re := by
  unfold qmass
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun a => p.trace_re_branch_apply_nonneg a hX)
    (p.isCPTNIFamily.summable_trace_re_apply hX)]
  exact ENNReal.ofReal_le_ofReal (p.tsum_trace_re_le hX)

/-- The output mass of the zero input is zero. -/
@[simp] theorem qmass_zero (p : SubInstrument R R α) : qmass p 0 = 0 := by
  simp [qmass]

/-- The output mass is additive on positive semidefinite inputs. -/
theorem qmass_add (p : SubInstrument R R α) {X Y : Matrix R R ℂ} (hX : X.PosSemidef)
    (hY : Y.PosSemidef) : qmass p (X + Y) = qmass p X + qmass p Y := by
  unfold qmass
  rw [← tsum_add]
  refine tsum_congr fun a => ?_
  rw [map_add, Matrix.trace_add, Complex.add_re]
  exact ENNReal.ofReal_add (p.trace_re_branch_apply_nonneg a hX)
    (p.trace_re_branch_apply_nonneg a hY)

/-- **Chain rule** of the output mass. -/
theorem qmass_bind (p : SubInstrument R R α) (k : α → SubInstrument R R β) {X : Matrix R R ℂ}
    (hX : X.PosSemidef) : qmass (p.bind k) X = ∑' a, qmass (k a) (p.branch a X) := by
  have h := p.isCPTNIFamily.comp_eval fun i => (k i).isCPTNIFamily
  unfold qmass
  rw [tsum_comm]
  refine tsum_congr fun c => ?_
  rw [DSubInstrument.branch_bind, MatrixMap.trace_re_familyBind_apply p.isCPTNIFamily
      (fun i => (k i).isCPTNIFamily)]
  exact ENNReal.ofReal_tsum_of_nonneg (fun i => (h c).trace_re_apply_nonneg i hX)
    ((h c).summable_trace_re_apply hX)

/-- The output mass of `pure a` is the trace of the input. -/
theorem qmass_pure (a : α) (X : Matrix R R ℂ) :
    qmass (SubInstrument.pure a : SubInstrument R R α) X = ENNReal.ofReal X.trace.re := by
  classical
  unfold qmass
  rw [tsum_eq_single a fun b hb => by simp [SubInstrument.branch_pure_of_ne hb]]
  simp

/-- The failing subinstrument has output mass zero. -/
@[simp] theorem qmass_fail (X : Matrix R R ℂ) :
    qmass (SubInstrument.fail : SubInstrument R R α) X = 0 := by
  simp [qmass, SubInstrument.fail]

/-- Relabelling the outcomes keeps the output mass. -/
theorem qmass_map (f : α → β) (p : SubInstrument R R α) {X : Matrix R R ℂ}
    (hX : X.PosSemidef) : qmass (p.map f) X = qmass p X := by
  rw [SubInstrument.map_eq_bind_pure, qmass_bind _ _ hX]
  simp only [qmass_pure]
  rfl

/-- The output mass is monotone in Selinger's order. -/
theorem qmass_mono {p p' : SubInstrument R R α} (h : p ≤ p') {X : Matrix R R ℂ}
    (hX : X.PosSemidef) : qmass p X ≤ qmass p' X := by
  refine tsum_le_tsum fun a => ENNReal.ofReal_le_ofReal ?_
  have := (SubInstrument.posSemidef_sub_branch_of_le h a hX).trace_re_nonneg
  rw [Matrix.trace_sub, Complex.sub_re] at this
  linarith

/-- A bound on the mass lost below `p` by `p'` carries over to the composites with a common
continuation. -/
theorem qmass_bind_le_of_le {p' p : SubInstrument R R α} (h : p' ≤ p)
    (k : α → SubInstrument R R β) {X : Matrix R R ℂ} (hX : X.PosSemidef) {c : ℝ≥0∞}
    (hd : qmass p X ≤ qmass p' X + c) : qmass (p.bind k) X ≤ qmass (p'.bind k) X + c := by
  have hΔ := fun a => SubInstrument.posSemidef_sub_branch_of_le h a hX
  have e1 : qmass (p.bind k) X = qmass (p'.bind k) X +
      ∑' a, qmass (k a) (p.branch a X - p'.branch a X) := by
    rw [qmass_bind _ _ hX, qmass_bind _ _ hX, ← tsum_add]
    refine tsum_congr fun a => ?_
    rw [← qmass_add _ (p'.posSemidef_branch_apply a hX) (hΔ a), add_sub_cancel]
  have e2 : qmass p X = qmass p' X +
      ∑' a, ENNReal.ofReal (p.branch a X - p'.branch a X).trace.re := by
    unfold qmass
    rw [← tsum_add]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.ofReal_add (p'.trace_re_branch_apply_nonneg a hX) (hΔ a).trace_re_nonneg,
      ← Complex.add_re, ← Matrix.trace_add, add_sub_cancel]
  have hfin : qmass p' X ≠ ⊤ := ((qmass_le p' hX).trans_lt ENNReal.ofReal_lt_top).ne
  have hb : ∑' a, ENNReal.ofReal (p.branch a X - p'.branch a X).trace.re ≤ c := by
    rw [e2] at hd
    exact (ENNReal.add_le_add_iff_left hfin).1 hd
  rw [e1]
  gcongr
  exact (tsum_le_tsum fun a => qmass_le _ (hΔ a)).trans hb

/-- A pointwise mass bound of the continuations on the support of `p` gives a mass bound of the
composites, weighted by the output mass of `p`. -/
theorem qmass_bind_le_bind (p : SubInstrument R R α) {k : α → SubInstrument R R β}
    {k' : α → SubInstrument R R γ}
    {δ : ℝ≥0∞} (hk : ∀ a, p.branch a ≠ 0 → ∀ Y : Matrix R R ℂ, Y.PosSemidef →
      qmass (k a) Y ≤ qmass (k' a) Y + δ * ENNReal.ofReal Y.trace.re)
    {X : Matrix R R ℂ} (hX : X.PosSemidef) :
    qmass (p.bind k) X ≤ qmass (p.bind k') X + δ * ENNReal.ofReal X.trace.re := by
  rw [qmass_bind _ _ hX, qmass_bind _ _ hX]
  calc ∑' a, qmass (k a) (p.branch a X)
      ≤ ∑' a, (qmass (k' a) (p.branch a X) +
          δ * ENNReal.ofReal (p.branch a X).trace.re) := tsum_le_tsum fun a => by
        by_cases ha : p.branch a = 0
        · simp [ha]
        · exact hk a ha _ (p.posSemidef_branch_apply a hX)
    _ = ∑' a, qmass (k' a) (p.branch a X) + δ * qmass p X := by
        rw [tsum_add, ENNReal.tsum_mul_left]
        rfl
    _ ≤ _ := by
        gcongr
        exact qmass_le p hX

/-! ## The joint sub-coupling lifting -/

/-- **The joint sub-coupling lifting** of subinstruments on the register `R`: a subinstrument on
pairs of outcomes, supported on the pairs related by `r`, whose relabellings to the two
components lie below `m₁` and `m₂` in Selinger's order, and whose output mass falls short of
the output mass of each of `m₁` and `m₂` by at most `ε` times the trace of the input. -/
def qSubLift (ε : ℝ≥0∞) (r : α → β → Prop) (m₁ : SubInstrument R R α)
    (m₂ : SubInstrument R R β) : Prop :=
  ∃ J : SubInstrument R R (α × β), (∀ p : α × β, ¬ r p.1 p.2 → J.branch p = 0) ∧
    J.map Prod.fst ≤ m₁ ∧ J.map Prod.snd ≤ m₂ ∧
    ∀ X : Matrix R R ℂ, X.PosSemidef →
      qmass m₁ X ≤ qmass J X + ε * ENNReal.ofReal X.trace.re ∧
      qmass m₂ X ≤ qmass J X + ε * ENNReal.ofReal X.trace.re

/-- Relabelling a composite is relabelling its continuation. -/
theorem map_bind_eq (p : SubInstrument R R α) (k : α → SubInstrument R R β) (f : β → γ) :
    (p.bind k).map f = p.bind fun a => (k a).map f := by
  simp only [SubInstrument.map_eq_bind_pure, SubInstrument.bind_assoc]

/-- Composing after a relabelling is composing with the relabelled continuation. -/
theorem bind_map_eq (p : SubInstrument R R α) (f : α → β) (k : β → SubInstrument R R γ) :
    (p.map f).bind k = p.bind fun a => k (f a) := by
  simp only [SubInstrument.map_eq_bind_pure, SubInstrument.bind_assoc, SubInstrument.pure_bind]

/-- **Pure rule.** -/
theorem qSubLift_pure {r : α → β → Prop} {a : α} {b : β} (h : r a b) :
    qSubLift 0 r (SubInstrument.pure a : SubInstrument R R α) (SubInstrument.pure b) := by
  refine ⟨SubInstrument.pure (a, b), fun p hp => ?_, ?_, ?_, fun X _ => ?_⟩
  · have hne : p ≠ (a, b) := by
      rintro rfl
      exact hp h
    exact SubInstrument.branch_pure_of_ne hne
  · simp [SubInstrument.map_eq_bind_pure]
  · simp [SubInstrument.map_eq_bind_pure]
  · simp [qmass_pure]

/-- The lifting is monotone in the relation. -/
theorem qSubLift_mono_rel {ε : ℝ≥0∞} {r s : α → β → Prop} {m₁ : SubInstrument R R α}
    {m₂ : SubInstrument R R β} (hrs : ∀ a b, r a b → s a b) (h : qSubLift ε r m₁ m₂) :
    qSubLift ε s m₁ m₂ := by
  obtain ⟨J, hJs, hJ1, hJ2, hJd⟩ := h
  exact ⟨J, fun p hp => hJs p fun hr => hp (hrs _ _ hr), hJ1, hJ2, hJd⟩

/-- The lifting is monotone in the grade. -/
theorem qSubLift_mono_eps {ε ε' : ℝ≥0∞} {r : α → β → Prop} {m₁ : SubInstrument R R α}
    {m₂ : SubInstrument R R β} (hε : ε ≤ ε') (h : qSubLift ε r m₁ m₂) :
    qSubLift ε' r m₁ m₂ := by
  obtain ⟨J, hJs, hJ1, hJ2, hJd⟩ := h
  refine ⟨J, hJs, hJ1, hJ2, fun X hX => ⟨(hJd X hX).1.trans ?_, (hJd X hX).2.trans ?_⟩⟩ <;> gcongr

/-- **Diagonal law**: every subinstrument is related to itself at grade `0` along equality,
through its relabelling to the diagonal. -/
theorem qSubLift_refl (m : SubInstrument R R α) : qSubLift 0 Eq m m := by
  refine ⟨m.map fun a => (a, a), fun p hp => ?_, ?_, ?_, fun X hX => ?_⟩
  · refine LinearMap.ext fun X => ?_
    rw [SubInstrument.map_eq_bind_pure, DSubInstrument.branch_bind_apply]
    have hne : ∀ a, p ≠ (a, a) := by
      rintro a rfl
      exact hp rfl
    simp [SubInstrument.branch_pure_of_ne (hne _)]
  · simp [SubInstrument.map_eq_bind_pure, SubInstrument.bind_assoc]
  · simp [SubInstrument.map_eq_bind_pure, SubInstrument.bind_assoc]
  · rw [qmass_map _ _ hX]
    exact ⟨le_self_add, le_self_add⟩

/-- One side of the bind rule: the relabelling of the composite lies below the composite of the
side, and its output mass falls short by at most the sum of the grades. -/
theorem qSubLift_bind_side {α' γ' : Type} {J : SubInstrument R R γ}
    {K : γ → SubInstrument R R γ'} {π : γ → α} {π' : γ' → α'} {m : SubInstrument R R α}
    {k : α → SubInstrument R R α'} {ε δ : ℝ≥0∞} (hJ : J.map π ≤ m)
    (hd : ∀ X : Matrix R R ℂ, X.PosSemidef → qmass m X ≤ qmass J X + ε * ENNReal.ofReal X.trace.re)
    (hKle : ∀ p, (K p).map π' ≤ k (π p))
    (hKd : ∀ p, J.branch p ≠ 0 → ∀ Y : Matrix R R ℂ, Y.PosSemidef →
      qmass (k (π p)) Y ≤ qmass (K p) Y + δ * ENNReal.ofReal Y.trace.re) :
    (J.bind K).map π' ≤ m.bind k ∧ ∀ X : Matrix R R ℂ, X.PosSemidef →
      qmass (m.bind k) X ≤ qmass (J.bind K) X + (ε + δ) * ENNReal.ofReal X.trace.re := by
  refine ⟨?_, fun X hX => ?_⟩
  · rw [map_bind_eq]
    calc J.bind (fun p => (K p).map π') ≤ J.bind (fun p => k (π p)) :=
          SubInstrument.bind_mono_right _ hKle
      _ = (J.map π).bind k := (bind_map_eq _ _ _).symm
      _ ≤ m.bind k := SubInstrument.bind_mono_left hJ k
  · have h1 := qmass_bind_le_of_le hJ k hX (by rw [qmass_map _ _ hX]; exact hd X hX)
    rw [bind_map_eq] at h1
    have h2 := qmass_bind_le_bind J (k := fun p => k (π p)) (k' := K) hKd hX
    calc qmass (m.bind k) X ≤ qmass (J.bind K) X + δ * ENNReal.ofReal X.trace.re +
          ε * ENNReal.ofReal X.trace.re := h1.trans (by gcongr)
      _ = _ := by ring

/-- **Grade-additive bind rule.** -/
theorem qSubLift_bind {α' β' : Type} {ε δ : ℝ≥0∞} {r : α → β → Prop} {s : α' → β' → Prop}
    {m₁ : SubInstrument R R α} {m₂ : SubInstrument R R β} {k₁ : α → SubInstrument R R α'}
    {k₂ : β → SubInstrument R R β'} (hm : qSubLift ε r m₁ m₂)
    (hk : ∀ a b, r a b → qSubLift δ s (k₁ a) (k₂ b)) :
    qSubLift (ε + δ) s (m₁.bind k₁) (m₂.bind k₂) := by
  classical
  obtain ⟨J, hJs, hJ1, hJ2, hJd⟩ := hm
  let K : α × β → SubInstrument R R (α' × β') := fun p =>
    if h : r p.1 p.2 then (hk p.1 p.2 h).choose else SubInstrument.fail
  have hKr : ∀ p (h : r p.1 p.2), K p = (hk p.1 p.2 h).choose := fun p h => by simp [K, h]
  have hKn : ∀ p, ¬ r p.1 p.2 → K p = SubInstrument.fail := fun p h => by simp [K, h]
  have hsupp : ∀ p, J.branch p ≠ 0 → r p.1 p.2 := fun p hp => by
    by_contra h
    exact hp (hJs p h)
  have hfail : ∀ {ω ω' : Type} (f : ω → ω') (q : SubInstrument R R ω'),
      (SubInstrument.fail : SubInstrument R R ω).map f ≤ q := fun f q => by
    rw [SubInstrument.map_eq_bind_pure, SubInstrument.fail_bind]
    exact SubInstrument.fail_le q
  have hKle1 : ∀ p, (K p).map Prod.fst ≤ k₁ p.1 := fun p => by
    by_cases h : r p.1 p.2
    · rw [hKr p h]
      exact (hk p.1 p.2 h).choose_spec.2.1
    · rw [hKn p h]
      exact hfail _ _
  have hKle2 : ∀ p, (K p).map Prod.snd ≤ k₂ p.2 := fun p => by
    by_cases h : r p.1 p.2
    · rw [hKr p h]
      exact (hk p.1 p.2 h).choose_spec.2.2.1
    · rw [hKn p h]
      exact hfail _ _
  have h1 := qSubLift_bind_side (π := Prod.fst) (π' := Prod.fst) (k := k₁) (K := K) hJ1
    (fun X hX => (hJd X hX).1) hKle1 fun p hp Y hY => by
      rw [hKr p (hsupp p hp)]
      exact ((hk p.1 p.2 (hsupp p hp)).choose_spec.2.2.2 Y hY).1
  have h2 := qSubLift_bind_side (π := Prod.snd) (π' := Prod.snd) (k := k₂) (K := K) hJ2
    (fun X hX => (hJd X hX).2) hKle2 fun p hp Y hY => by
      rw [hKr p (hsupp p hp)]
      exact ((hk p.1 p.2 (hsupp p hp)).choose_spec.2.2.2 Y hY).2
  refine ⟨J.bind K, fun q hq => ?_, h1.1, h2.1, fun X hX => ⟨h1.2 X hX, h2.2 X hX⟩⟩
  refine LinearMap.ext fun X => ?_
  rw [DSubInstrument.branch_bind_apply]
  have hz : ∀ p, (K p).branch q (J.branch p X) = 0 := fun p => by
    by_cases h : r p.1 p.2
    · rw [hKr p h, (hk p.1 p.2 h).choose_spec.1 q hq]
      rfl
    · rw [hKn p h]
      rfl
  simp [hz]


/-! ## Adequacy -/

/-- **Adequacy of the lifting along equality**: for every continuation `g`, the output masses of
`m₁` and `m₂` followed by `g` differ by at most `ε` times the trace of the input. -/
theorem qmass_bind_le_of_qSubLift {ε : ℝ≥0∞} {m₁ m₂ : SubInstrument R R α}
    (h : qSubLift ε Eq m₁ m₂) (g : α → SubInstrument R R β) {X : Matrix R R ℂ}
    (hX : X.PosSemidef) :
    qmass (m₁.bind g) X ≤ qmass (m₂.bind g) X + ε * ENNReal.ofReal X.trace.re ∧
      qmass (m₂.bind g) X ≤ qmass (m₁.bind g) X + ε * ENNReal.ofReal X.trace.re := by
  obtain ⟨J, hJs, hJ1, hJ2, hJd⟩ := h
  have e : J.bind (fun p => g p.1) = J.bind (fun p => g p.2) := by
    refine DSubInstrument.ext (funext fun c => LinearMap.ext fun Y => ?_)
    rw [DSubInstrument.branch_bind_apply, DSubInstrument.branch_bind_apply]
    refine tsum_congr fun p => ?_
    by_cases hp : p.1 = p.2
    · rw [hp]
    · rw [hJs p hp]
      simp
  have e1 : (J.map Prod.fst).bind g = (J.map Prod.snd).bind g := by
    rw [bind_map_eq, bind_map_eq]
    exact e
  have h1 := qmass_bind_le_of_le hJ1 g hX (by rw [qmass_map _ _ hX]; exact (hJd X hX).1)
  have h2 := qmass_bind_le_of_le hJ2 g hX (by rw [qmass_map _ _ hX]; exact (hJd X hX).2)
  have h3 := qmass_mono (SubInstrument.bind_mono_left hJ2 g) hX
  have h4 := qmass_mono (SubInstrument.bind_mono_left hJ1 g) hX
  rw [e1] at h1
  rw [← e1] at h2
  exact ⟨h1.trans (add_le_add h3 le_rfl), h2.trans (add_le_add h4 le_rfl)⟩

open Classical in
/-- The outcome measure of a measurable set is the output mass of the subinstrument followed by
the filter of the set. -/
theorem outcomeMeasure_eq_qmass [MeasurableSpace α] (p : SubInstrument R R α) (ρ : SubState R)
    {s : Set α} (hs : MeasurableSet s) :
    p.outcomeMeasure ρ s = qmass (p.bind fun a =>
      if a ∈ s then SubInstrument.pure a else SubInstrument.fail) ρ.matrix := by
  rw [DSubInstrument.outcomeMeasure_apply _ _ hs, qmass_bind _ _ ρ.posSemidef]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ s <;> simp [ha, qmass_pure]

/-- Adequacy at outcome measures: the outcome measures of two subinstruments related along
equality at grade `ε` differ by at most `ε` on every measurable set. -/
theorem outcomeMeasure_le_of_qSubLift [MeasurableSpace α] {ε : ℝ≥0∞}
    {m₁ m₂ : SubInstrument R R α} (h : qSubLift ε Eq m₁ m₂) (ρ : SubState R) {s : Set α}
    (hs : MeasurableSet s) :
    m₁.outcomeMeasure ρ s ≤ m₂.outcomeMeasure ρ s + ε ∧
      m₂.outcomeMeasure ρ s ≤ m₁.outcomeMeasure ρ s + ε := by
  classical
  rw [outcomeMeasure_eq_qmass _ _ hs, outcomeMeasure_eq_qmass _ _ hs]
  have htr : ε * ENNReal.ofReal ρ.matrix.trace.re ≤ ε :=
    mul_le_of_le_one_right' (ENNReal.ofReal_le_one.2 ρ.trace_re_le_one)
  have hb := qmass_bind_le_of_qSubLift h (fun a =>
    if a ∈ s then SubInstrument.pure a else SubInstrument.fail) ρ.posSemidef
  exact ⟨hb.1.trans (by gcongr), hb.2.trans (by gcongr)⟩

/-- The lifting at grade `0` along equality separates distinct pure computations on a nonempty
register. -/
theorem not_qSubLift_pure_ne [Nonempty R] {a b : α} (hab : a ≠ b) :
    ¬ qSubLift 0 Eq (SubInstrument.pure a : SubInstrument R R α) (SubInstrument.pure b) := by
  classical
  intro h
  have hb := (qmass_bind_le_of_qSubLift h (fun x =>
    if x = a then SubInstrument.pure x else SubInstrument.fail) Matrix.PosSemidef.one).1
  simp [Ne.symm hab, qmass_pure] at hb

/-! ## The instance at subinstruments -/

open CatCrypt.Crypto.VCVioBridge.XDijkstra (RelQ0MonadCompat)

/-- **Subinstruments on a register form a graded relational lifting** through `qSubLift`. -/
instance instRelQ0LiftSubInstrument : RelQ0Lift (SubInstrument R R) where
  pure' := SubInstrument.pure
  bind' := SubInstrument.bind
  liftR := qSubLift
  liftR_pure h := qSubLift_pure h
  liftR_bind hm hk := qSubLift_bind hm hk
  liftR_mono_rel hRS h := qSubLift_mono_rel hRS h
  liftR_mono_eps hε h := qSubLift_mono_eps hε h

/-- The monad structure of subinstruments is the one of the lifting. -/
instance instRelQ0MonadCompatSubInstrument : RelQ0MonadCompat (SubInstrument R R) where
  pure_eq _ := rfl
  bind_eq _ _ := rfl

/-- The diagonal law of the lifting at subinstruments. -/
instance instRelQ0LiftReflSubInstrument : RelQ0LiftRefl (SubInstrument R R) where
  liftR_refl m := qSubLift_refl m

variable {τ υ ζ E O : Type}

/-- **Realization at `n * ε` at subinstruments.** A step relation at grade `ε` between two
systems over subinstruments gives, for every environment over subinstruments, input substate and
measurable set of environment states, outcome measures of the views after `n` activations within
`n * ε` of each other. -/
theorem outcomeMeasure_viewH_le_of_stepRelG {ε : ℝ≥0∞} {X : SysH (SubInstrument R R) τ E O}
    {Y : SysH (SubInstrument R R) υ E O} {rel : τ → υ → Prop} (h0 : rel X.init Y.init)
    (h : StepRelG ε X Y rel) [MeasurableSpace ζ] (Z : EnvH (SubInstrument R R) ζ E O) (n : ℕ)
    (z : ζ) (ρ : SubState R) {s : Set ζ} (hs : MeasurableSet s) :
    (viewH X Z n z X.init).outcomeMeasure ρ s ≤
        (viewH Y Z n z Y.init).outcomeMeasure ρ s + n * ε ∧
      (viewH Y Z n z Y.init).outcomeMeasure ρ s ≤
        (viewH X Z n z X.init).outcomeMeasure ρ s + n * ε :=
  outcomeMeasure_le_of_qSubLift (viewH_liftR_of_stepRelG h Z n z _ _ h0) ρ hs

section QuantumProjection

open CatCrypt.Crypto.Choreography.Quantum (QReg)

variable {P V Q : Type} [DecidableEq P] [DecidableEq V] [Fintype Q] [DecidableEq Q]

/-- The quantum projection systems (Acay, Gancher, Recto, Myers, CSF 2024, Thm VII.1, without
conditionals) have equal outcome measures of their views for every environment over
subinstruments. -/
theorem qDistSys_outcomeMeasure_eq_conc (cap : Caps P) (c : List (CAct (qSig Q) P V))
    (hc : NoSelf c) (σ : P → V → ℕ) [MeasurableSpace ζ]
    (Z : EnvH (SubInstrument (QReg Q) (QReg Q)) ζ (CEv (qSig Q) P) _) (n : ℕ) (z : ζ)
    (ρ : SubState (QReg Q)) {s : Set ζ} (hs : MeasurableSet s) :
    (viewH (distSys cap c σ) Z n z (distSys cap c σ).init).outcomeMeasure ρ s =
      (viewH (concSys cap c σ) Z n z (concSys cap c σ).init).outcomeMeasure ρ s := by
  have h := outcomeMeasure_viewH_le_of_stepRelG (concRel_init cap c hc σ)
    (stepRelG_of_stepRelH (stepRelH_dist_conc cap c σ)) Z n z ρ hs
  simp only [mul_zero, add_zero] at h
  exact le_antisymm h.1 h.2

end QuantumProjection

end CatCrypt.Crypto.Choreography.Instr.Conc
