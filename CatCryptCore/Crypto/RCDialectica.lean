/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.RC
public import CatCryptCore.Crypto.UCConstruction

/-!
# Robust compilation as a quantitative Diller–Nahm formula

Robust compilation (`Crypto/RC.lean`) bounds the gap between a target component `π` and a source
component `F` for all contexts and distinguishers. Read as in `Crypto/UCDialectica.lean`, the
challenge is a context with a distinguisher and an observation, and a proof is a quantitative
Diller–Nahm morphism from an object of primitive challenges: its backward component sends each
challenge to the multiset of reductions and statistical terms that bounds its error. In the form
with a simulator (robust hyperproperty preservation) the forward component is the simulator map.

The UC object and the robust-compilation object with simulator are related by a sound morphism in
each direction, which keeps the simulator map and demands one challenge. From robust compilation
to UC an environment becomes the context that returns its entry. From UC to robust compilation a
context becomes one environment. The input of an environment is a value and not a computation, so
the environment starts from the best outcome of the context, which exists by averaging over the
outcomes. This choice is non-uniform and carries no time bound.

## Main definitions

* `RCChal`, `rcPoly`, `rcErr`, `rcRealiser`: the robust-compilation object and its realisers.
* `RobustCompilationC`, `RHPCSim`: robust compilation with a bound for each challenge, without
  and with a simulator map.
* `RCChal.envAt`, `bestOutcome`, `RCChal.ofEnv`: the environment of a challenge at an outcome of
  its context, the outcome used, and the challenge of an environment.
* `rcSimPoly`, `rcSimErr`, `rcSimRealiser`: the object with simulator and its realisers.
* `rcOfUC`, `ucOfRC`: the morphisms between the UC object and the object with simulator.
* `rcCompose`, `rcSimCompose`: the composition morphisms.

## Main results

* `robustCompilation_iff_qdnSound`, `robustCompilationC_iff_qdnSound`,
  `robustCompilationC_iff_qdnSound_challenge`: robust compilation is the soundness of a realiser.
* `rhp_iff_qdnSound`, `rhpCSim_iff_qdnSound`: the same with a simulator.
* `qdnSound_rcOfUC`, `qdnSound_ucOfRC`: both morphisms are sound.
* `rhpCSim_of_ucEmulatesCSim`, `ucEmulatesCSim_of_rhpCSim`: the reductions of a UC statement give
  those of a robust-compilation statement, and conversely.
* `robustCompilation_comp`, `rhpCSim_comp`: two passes compose, with demands added.

## References

* M. Patrignani, R. Künnemann, R. S. Wahby, *Universal Composability is Robust Compilation*,
  arXiv:1910.08634.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.RCDialectica

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Container PFunctor
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCDialectica
open CatCrypt.Crypto.UCConstruction (Assumption Challenge)
open scoped ENNReal

universe u w

/-! ## Averaging over the outcomes of a common prefix -/

/-- The gap of two averages is at most the average of the gaps. -/
theorem absDiff_tsum_mul_le {ι : Type*} (w a b : ι → ℝ≥0∞) :
    absDiff (∑' i, w i * a i) (∑' i, w i * b i) ≤ ∑' i, w i * absDiff (a i) (b i) := by
  have key : ∀ u v : ι → ℝ≥0∞,
      ∑' i, w i * u i ≤ ∑' i, w i * v i + ∑' i, w i * absDiff (u i) (v i) := by
    intro u v
    rw [← tsum_add]
    refine tsum_le_tsum fun i => ?_
    rw [← mul_add]
    gcongr
    exact le_add_of_absDiff_le le_rfl
  refine max_le (tsub_le_iff_left.2 (key a b)) (tsub_le_iff_left.2 ?_)
  simpa only [absDiff_comm] using key b a

/-- **An average has a best outcome**: the gap of two averages for the same probability weights is
at most the gap of the averaged values at some index. -/
theorem exists_absDiff_tsum_le {ι : Type*} (w a b : ι → ℝ≥0∞) (hw : ∑' i, w i = 1)
    (ha : ∀ i, a i ≤ 1) (hb : ∀ i, b i ≤ 1) :
    ∃ i, absDiff (∑' i, w i * a i) (∑' i, w i * b i) ≤ absDiff (a i) (b i) := by
  by_contra hne
  have hlt : ∀ i, absDiff (a i) (b i) < absDiff (∑' i, w i * a i) (∑' i, w i * b i) := by grind
  obtain ⟨j, hj⟩ : ∃ i, w i ≠ 0 := by
    by_contra h0
    simp_all
  have hfin : absDiff (∑' i, w i * a i) (∑' i, w i * b i) ≤ 1 := by
    have h1 : ∀ v : ι → ℝ≥0∞, (∀ i, v i ≤ 1) → ∑' i, w i * v i ≤ 1 := fun v hv =>
      (tsum_le_tsum fun i => mul_le_of_le_one_right' (hv i)).trans hw.le
    exact max_le (tsub_le_self.trans (h1 a ha)) (tsub_le_self.trans (h1 b hb))
  have hsum : ∑' i, w i * absDiff (a i) (b i) < absDiff (∑' i, w i * a i) (∑' i, w i * b i) := by
    have hG : ∑' i, w i * absDiff (∑' i, w i * a i) (∑' i, w i * b i) =
        absDiff (∑' i, w i * a i) (∑' i, w i * b i) := by
      rw [ENNReal.tsum_mul_right, hw, one_mul]
    have hle : ∀ i, w i * absDiff (a i) (b i) ≤
        w i * absDiff (∑' i, w i * a i) (∑' i, w i * b i) := fun i => by
      gcongr
      exact (hlt i).le
    refine (ENNReal.tsum_lt_tsum (i := j) ?_ hle ?_).trans_eq hG
    · exact ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hfin)
        ((tsum_le_tsum hle).trans_eq hG)
    · exact ENNReal.mul_lt_mul_right hj
        (ne_top_of_le_ne_top ENNReal.one_ne_top (hw ▸ le_tsum w j)) (hlt j)
  exact absurd (absDiff_tsum_mul_le w a b) hsum.not_ge

/-- **A common prefix has a best outcome**: some value and heap distinguish the continuations at
least as well as the whole run does. -/
theorem exists_absDiff_prTrue_bind_le {α : Type*} [Nonempty α] (c : SPComp α)
    (k₁ k₂ : α → SPComp Bool) (h₀ : Heap) :
    ∃ p : α × Heap, absDiff (prTrue (c.bind k₁) h₀) (prTrue (c.bind k₂) h₀) ≤
      absDiff (prTrue (k₁ p.1) p.2) (prTrue (k₂ p.1) p.2) := by
  rw [prTrue_bind_eq_weighted, prTrue_bind_eq_weighted]
  obtain ⟨_ | p, hp⟩ := exists_absDiff_tsum_le (c h₀ : PMF (Option (α × Heap)))
    (fun p => match p with | some ⟨a, h'⟩ => prTrue (k₁ a) h' | none => 0)
    (fun p => match p with | some ⟨a, h'⟩ => prTrue (k₂ a) h' | none => 0) (c h₀).tsum_coe
    (by rintro (_ | p) <;> simp [prTrue_le_one]) (by rintro (_ | p) <;> simp [prTrue_le_one])
  · exact ⟨(Classical.arbitrary α, h₀), hp.trans (by simp)⟩
  · exact ⟨p, hp⟩

/-! ## The robust-compilation object -/

section Object

variable {I O : Type}

/-- A challenge of robust compilation: a context with entry type `Ctx` that calls the compiled
component, a distinguisher on the result of the component, and an observation, which picks the
entry, the initial heap and the final test. The entry type ranges over `Type`, the range of
the context quantifier of `RobustCompilation`, so the challenges form a type of `Type 1`; the
component interfaces `I` and `O` stay in `Type`. -/
structure RCChal (I O : Type) : Type 1 where
  /-- The entry type of the context. -/
  Ctx : Type
  /-- The context, which computes the input of the component. -/
  ctx : Ctx → SPComp I
  /-- The distinguisher on the output of the component. -/
  dist : O → SPComp Bool
  /-- The observation of the linked program. -/
  obs : Env Ctx Bool

/-- The component `π` linked with the context and the distinguisher of a challenge. -/
noncomputable def RCChal.link (c : RCChal I O) (π : I → SPComp O) : c.Ctx → SPComp Bool :=
  fun x => ((c.ctx x).bind π).bind c.dist

/-- The UC environment of a challenge at an outcome `p` of its context: the component starts at
the value and the heap of `p`, and its output goes to the distinguisher followed by the final
test of the observation. -/
noncomputable def RCChal.envAt (c : RCChal I O) (p : I × Heap) : Env I O :=
  Env.postcomp c.dist ⟨p.1, p.2, c.obs.dist⟩

/-- The challenge of an environment: the context returns its entry, the distinguisher is that of
the environment, and the observation returns the bit. -/
noncomputable def RCChal.ofEnv (Z : Env I O) : RCChal I O :=
  ⟨I, SPComp.pure, Z.dist, ⟨Z.input, Z.heap, SPComp.pure⟩⟩

/-- The container of robust compilation: one shape, since there is no simulator, and the
challenges as positions. -/
def rcPoly (I O : Type) : PFunctor.{0, 1} := monomial PUnit.{1} (RCChal I O)

/-- The error of the robust-compilation object: the gap of the observation between the target
component `π` and the source component `F`, both linked with the context and the
distinguisher of the challenge. -/
noncomputable def rcErr (π F : I → SPComp O) : Err (rcPoly I O) := fun _ c =>
  Env.gap (c.link π) (c.link F) c.obs

/-- The realiser with demand `R`: from the object of primitive challenges `C`, it sends a
challenge of robust compilation to the multiset of primitive challenges that answers it. -/
def rcRealiser {C : Type w} (R : RCChal I O → Multiset C) :
    DNLens (monomial PUnit.{1} C) (rcPoly I O) :=
  ⟨fun _ => PUnit.unit, fun _ => R⟩

/-- Robust compilation with a bound for each context, distinguisher and observation. -/
def RobustCompilationC (π F : I → SPComp O) (bound : RCChal I O → ℝ≥0∞) : Prop :=
  ∀ (γ : Type) (ρ : γ → SPComp I) (D : O → SPComp Bool),
    DistC (fun c => ((ρ c).bind π).bind D) (fun c => ((ρ c).bind F).bind D)
      fun Z => bound ⟨γ, ρ, D, Z⟩

/-- The error at the challenge of an environment is the gap of the environment. -/
@[simp, grind =]
theorem rcErr_ofEnv (π F : I → SPComp O) (u : PUnit) (Z : Env I O) :
    rcErr π F u (RCChal.ofEnv Z) = Env.gap π F Z := by
  simp [rcErr, RCChal.ofEnv, RCChal.link, Env.gap]

/-- **A context is at most as good as one environment**: some outcome of the context gives an
environment whose gap bounds the error of the challenge. -/
theorem exists_rcErr_le_gap [Nonempty I] (π F : I → SPComp O) (c : RCChal I O) :
    ∃ p : I × Heap, rcErr π F PUnit.unit c ≤ Env.gap π F (c.envAt p) := by
  simpa [rcErr, RCChal.link, RCChal.envAt, Env.gap, Env.postcomp, SPComp.bind_assoc] using
    exists_absDiff_prTrue_bind_le (c.ctx c.obs.input)
      (fun y => (π y).bind fun o => (c.dist o).bind c.obs.dist)
      (fun y => (F y).bind fun o => (c.dist o).bind c.obs.dist) c.obs.heap

/-- The best outcome of the context of a challenge against `π` and `F`: a value and a heap at
which the environment `RCChal.envAt` has at least the error of the challenge. It is chosen, not
computed: the reduction is non-uniform in the coins of the context. -/
noncomputable def bestOutcome [Nonempty I] (π F : I → SPComp O) (c : RCChal I O) : I × Heap :=
  (exists_rcErr_le_gap π F c).choose

/-- The error of a challenge is at most the gap of the environment at its best outcome. -/
theorem rcErr_le_gap_bestOutcome [Nonempty I] (π F : I → SPComp O) (u : PUnit)
    (c : RCChal I O) : rcErr π F u c ≤ Env.gap π F (c.envAt (bestOutcome π F c)) :=
  (exists_rcErr_le_gap π F c).choose_spec

/-! ### Robust compilation as soundness -/

variable (π F : I → SPComp O)

/-- A constant bound is robust compilation at that error. -/
theorem robustCompilationC_const_iff (ε : ℝ≥0∞) :
    RobustCompilationC π F (fun _ => ε) ↔ RobustCompilation ε π F := by
  simp only [RobustCompilationC, RobustCompilation, DistC_const_iff]

/-- (composition lemma)
**Robust compilation with a demand is the soundness of a realiser**: the bound of a context is
the sum of the errors of the primitive challenges that it demands. -/
theorem robustCompilationC_iff_qdnSound {C : Type w} (e : C → ℝ≥0∞)
    (R : RCChal I O → Multiset C) :
    RobustCompilationC π F (fun c => ((R c).map e).sum) ↔
      QDNSound (P := monomial PUnit.{1} C) (fun _ => e) (rcErr π F) (rcRealiser R) :=
  ⟨fun h _ c => h c.Ctx c.ctx c.dist c.obs, fun h γ ρ D Z => h PUnit.unit ⟨γ, ρ, D, Z⟩⟩

/-- (composition lemma)
**Robust compilation under named assumptions**: the bound of a context is the sum of the
advantages of the reductions, and of the statistical terms, that its demand names. -/
theorem robustCompilationC_iff_qdnSound_challenge {ι : Type w} {A : ι → Assumption.{u}}
    (d : RCChal I O → Multiset (Challenge A)) :
    RobustCompilationC π F (fun c => ((d c).map Challenge.err).sum) ↔
      QDNSound (P := monomial PUnit.{1} (Challenge A)) (fun _ => Challenge.err) (rcErr π F)
        (rcRealiser d) :=
  robustCompilationC_iff_qdnSound π F Challenge.err d

/-- (composition lemma)
**Robust compilation is the soundness of a realiser** from the object with one statistical
challenge of error `ε`, which every context demands once. -/
theorem robustCompilation_iff_qdnSound (ε : ℝ≥0∞) :
    RobustCompilation ε π F ↔
      QDNSound (P := monomial PUnit.{1} PUnit.{1}) (fun _ _ => ε) (rcErr π F)
        (rcRealiser fun _ => {PUnit.unit}) := by
  refine (robustCompilationC_const_iff π F ε).symm.trans (Iff.trans ?_
    (robustCompilationC_iff_qdnSound π F (fun _ : PUnit.{1} => ε) fun _ => {PUnit.unit}))
  simp

end Object

/-! ## Robust compilation with a simulator -/

section Sim

variable (spec : UCSpec.{0, 0, 0, 0, 0})

/-- A challenge of robust compilation with a simulator: a target-level adversary on the leakage
channel and a challenge of robust compilation for the component run with it. -/
abbrev rcSimChal : Type 1 :=
  (spec.leak → SPComp spec.view) × RCChal spec.hon (spec.out ⊕ spec.view)

/-- The container of robust compilation with a simulator: a shape is a simulator map, the
back-translation of target-level to source-level adversaries; a position is a challenge. -/
def rcSimPoly : PFunctor.{0, 1} :=
  ⟨(spec.leak → SPComp spec.view) → (spec.sim_if → SPComp spec.view), fun _ => rcSimChal spec⟩

/-- The error of robust compilation with a simulator: the error of the context between the
protocol `π` run with the adversary and the functionality `F` run with its simulator. -/
noncomputable def rcSimErr (π : spec.hon → SPComp (spec.out ⊕ spec.leak))
    (F : spec.hon → SPComp (spec.out ⊕ spec.sim_if)) : Err (rcSimPoly spec) := fun sim c =>
  rcErr (compile π c.1) (compile F (sim c.1)) PUnit.unit c.2

/-- The realiser with simulator map `sim` as forward and demand `R` as backward component. -/
def rcSimRealiser {C : Type w}
    (sim : (spec.leak → SPComp spec.view) → (spec.sim_if → SPComp spec.view))
    (R : (spec.leak → SPComp spec.view) → RCChal spec.hon (spec.out ⊕ spec.view) → Multiset C) :
    DNLens (monomial PUnit.{1} C) (rcSimPoly spec) :=
  ⟨fun _ => sim, fun _ c => R c.1 c.2⟩

variable {spec}
variable (π : spec.hon → SPComp (spec.out ⊕ spec.leak))
  (F : spec.hon → SPComp (spec.out ⊕ spec.sim_if))

/-- Robust compilation behind the simulator map `sim`, with a bound for each target-level
adversary and each challenge. -/
def RHPCSim (sim : (spec.leak → SPComp spec.view) → (spec.sim_if → SPComp spec.view))
    (bound : (spec.leak → SPComp spec.view) → RCChal spec.hon (spec.out ⊕ spec.view) → ℝ≥0∞) :
    Prop :=
  ∀ A, RobustCompilationC (compile π A) (compile F (sim A)) (bound A)

/-- (composition lemma)
**Robust compilation behind a simulator with a demand is the soundness of a realiser**, with the
simulator map as forward component. -/
theorem rhpCSim_iff_qdnSound {C : Type w} (e : C → ℝ≥0∞)
    (sim : (spec.leak → SPComp spec.view) → (spec.sim_if → SPComp spec.view))
    (R : (spec.leak → SPComp spec.view) → RCChal spec.hon (spec.out ⊕ spec.view) → Multiset C) :
    RHPCSim π F sim (fun A c => ((R A c).map e).sum) ↔
      QDNSound (P := monomial PUnit.{1} C) (fun _ => e) (rcSimErr spec π F)
        (rcSimRealiser spec sim R) :=
  ⟨fun h _ c => h c.1 c.2.Ctx c.2.ctx c.2.dist c.2.obs,
    fun h A γ ρ D Z => h PUnit.unit (A, ⟨γ, ρ, D, Z⟩)⟩

/-- Robust hyperproperty preservation is a constant bound behind some simulator map. -/
theorem rhp_iff_exists_rhpCSim (ε : ℝ≥0∞) :
    RHP ε spec.hon spec.out spec.leak spec.sim_if spec.view π F ↔
      ∃ sim, RHPCSim π F sim fun _ _ => ε := by
  simp only [RHPCSim, robustCompilationC_const_iff]
  exact Classical.skolem

/-- (composition lemma)
**Robust hyperproperty preservation is the existence of a sound realiser** from the object with
one statistical challenge of error `ε`: its forward component is the simulator map, and every
adversary and context demand the challenge once. -/
theorem rhp_iff_qdnSound (ε : ℝ≥0∞) :
    RHP ε spec.hon spec.out spec.leak spec.sim_if spec.view π F ↔
      ∃ sim, QDNSound (P := monomial PUnit.{1} PUnit.{1}) (fun _ _ => ε) (rcSimErr spec π F)
        (rcSimRealiser spec sim fun _ _ => {PUnit.unit}) := by
  refine (rhp_iff_exists_rhpCSim π F ε).trans (exists_congr fun sim => Iff.trans ?_
    (rhpCSim_iff_qdnSound π F (fun _ : PUnit.{1} => ε) sim fun _ _ => {PUnit.unit}))
  simp

/-! ### The morphisms between the UC object and the robust-compilation object -/

/-- **UC gives robust compilation**: the morphism from the UC object of `π` and `F` to the
robust-compilation object with simulator. It keeps the simulator map, and it sends an adversary
with a context, a distinguisher and an observation to the same adversary with one UC
environment, which runs the distinguisher and the final test after the component. The input of
an environment is a value, so the environment starts from the best outcome of the context. -/
noncomputable def rcOfUC [Nonempty spec.hon] : DNLens (ucPoly spec) (rcSimPoly spec) where
  toFunA sim := sim
  toFunB sim c := {(c.1, c.2.envAt (bestOutcome (compile π c.1) (compile F (sim c.1)) c.2))}

/-- **UC gives robust compilation, with one environment as demand**: the error of a context is at
most the UC error of the environment that `rcOfUC` demands. -/
theorem qdnSound_rcOfUC [Nonempty spec.hon] :
    QDNSound (ucErr spec π F) (rcSimErr spec π F) (rcOfUC π F) := fun sim c =>
  (rcErr_le_gap_bestOutcome (compile π c.1) (compile F (sim c.1)) PUnit.unit c.2).trans_eq
    (Multiset.sum_singleton _).symm

/-- **Robust compilation gives UC**: the morphism from the robust-compilation object with
simulator to the UC object. It keeps the simulator map and sends an environment to the context
that returns its entry, with the distinguisher of the environment. It depends on neither the
protocol nor the functionality. -/
noncomputable def ucOfRC (spec : UCSpec.{0, 0, 0, 0, 0}) :
    DNLens (rcSimPoly spec) (ucPoly spec) where
  toFunA sim := sim
  toFunB _ c := {(c.1, RCChal.ofEnv c.2)}

/-- **Robust compilation gives UC, with one context as demand.** -/
theorem qdnSound_ucOfRC : QDNSound (rcSimErr spec π F) (ucErr spec π F) (ucOfRC spec) :=
  fun sim c => ((rcErr_ofEnv (compile π c.1) (compile F (sim c.1)) PUnit.unit c.2).symm.trans
    (Multiset.sum_singleton _).symm).le

/-- The composite of a UC realiser with `rcOfUC` is the realiser with the same simulator whose
demand at a context is that of the UC realiser at the environment of the context. -/
theorem rcOfUC_comp_realiser [Nonempty spec.hon] {C : Type w}
    (sim : (spec.leak → SPComp spec.view) → (spec.sim_if → SPComp spec.view))
    (R : (spec.leak → SPComp spec.view) → Env spec.hon (spec.out ⊕ spec.view) → Multiset C) :
    DNLens.comp (rcOfUC π F) (realiser spec sim R) = rcSimRealiser spec sim fun A c =>
      R A (c.envAt (bestOutcome (compile π A) (compile F (sim A)) c)) :=
  DNLens.ext (fun _ => rfl) fun _ _ => Multiset.singleton_bind _ _

/-- (composition lemma)
**Concrete UC emulation gives robust compilation with the same reductions**: each reduction of
the UC statement is run at the environment of the context. -/
theorem rhpCSim_of_ucEmulatesCSim [Nonempty spec.hon] {C : Type w} (e : C → ℝ≥0∞)
    (sim : (spec.leak → SPComp spec.view) → (spec.sim_if → SPComp spec.view))
    (R : (spec.leak → SPComp spec.view) → Env spec.hon (spec.out ⊕ spec.view) → Multiset C)
    (h : UCEmulatesCSim spec π F sim fun A Z => ((R A Z).map e).sum) :
    RHPCSim π F sim fun A c =>
      ((R A (c.envAt (bestOutcome (compile π A) (compile F (sim A)) c))).map e).sum := by
  have hc := ((ucEmulatesCSim_iff_qdnSound π F e sim R).1 h).comp (qdnSound_rcOfUC π F)
  rw [rcOfUC_comp_realiser] at hc
  exact (rhpCSim_iff_qdnSound π F e sim _).2 hc

/-- (composition lemma)
**Robust compilation gives concrete UC emulation with the same reductions**: each reduction is
run at the context of the environment. -/
theorem ucEmulatesCSim_of_rhpCSim {C : Type w} (e : C → ℝ≥0∞)
    (sim : (spec.leak → SPComp spec.view) → (spec.sim_if → SPComp spec.view))
    (R : (spec.leak → SPComp spec.view) → RCChal spec.hon (spec.out ⊕ spec.view) → Multiset C)
    (h : RHPCSim π F sim fun A c => ((R A c).map e).sum) :
    UCEmulatesCSim spec π F sim fun A Z => ((R A (RCChal.ofEnv Z)).map e).sum := by
  have hc := ((rhpCSim_iff_qdnSound π F e sim R).1 h).comp (qdnSound_ucOfRC π F)
  exact fun A Z => (hc PUnit.unit (A, Z)).trans_eq
    (congrArg (fun m => (m.map e).sum) (Multiset.singleton_bind _ _))

end Sim

/-! ## Composition of passes -/

section Compose

/-- **The composition morphism of robust compilation**: a context against the composite of two
passes demands itself once of each pass. -/
def rcCompose (I O : Type) : DNLens ((rcPoly I O).prod (rcPoly I O)) (rcPoly I O) where
  toFunA _ := PUnit.unit
  toFunB _ c := Sum.inl c ::ₘ {Sum.inr c}

/-- The composition morphism is sound: the triangle inequality of the gap. -/
theorem qdnSound_rcCompose {I O : Type} (π₁ π₂ π₃ : I → SPComp O) :
    QDNSound (prodErr (rcErr π₁ π₂) (rcErr π₂ π₃)) (rcErr π₁ π₃) (rcCompose I O) := by
  intro u c
  change _ ≤ rcErr π₁ π₂ u.1 c + (rcErr π₂ π₃ u.2 c + 0)
  rw [add_zero]
  exact absDiff_triangle _ _ _

/-- The composite of the pairing of two realisers with `rcCompose` is the realiser of the sum of
the two demands. -/
theorem rcCompose_comp_pair {I O : Type} {C : Type w} (R₁ R₂ : RCChal I O → Multiset C) :
    DNLens.comp (rcCompose I O) (DNLens.pair (rcRealiser R₁) (rcRealiser R₂)) =
      rcRealiser (R₁ + R₂) :=
  DNLens.ext (fun _ => rfl) fun _ c => congrArg (R₁ c + ·) (add_zero (R₂ c))

/-- (composition lemma)
**Two passes compose by Diller–Nahm composition, with their demands added.** The target `π₁` is
compiled from `π₂` and `π₂` from `π₃`; a context against the composite demands the primitive
challenges that it demands of each pass. -/
theorem robustCompilation_comp {I O : Type} {C : Type w} (e : C → ℝ≥0∞)
    {π₁ π₂ π₃ : I → SPComp O} (R₁ R₂ : RCChal I O → Multiset C)
    (h₁ : RobustCompilationC π₁ π₂ fun c => ((R₁ c).map e).sum)
    (h₂ : RobustCompilationC π₂ π₃ fun c => ((R₂ c).map e).sum) :
    RobustCompilationC π₁ π₃ fun c => (((R₁ + R₂) c).map e).sum := by
  have hc := (((robustCompilationC_iff_qdnSound π₁ π₂ e R₁).1 h₁).pair
    ((robustCompilationC_iff_qdnSound π₂ π₃ e R₂).1 h₂)).comp (qdnSound_rcCompose π₁ π₂ π₃)
  rw [rcCompose_comp_pair] at hc
  exact (robustCompilationC_iff_qdnSound π₁ π₃ e _).2 hc

variable {hon out leak₁ leak₂ leak₃ view : Type}

/-- **The composition morphism with simulators.** The simulator maps compose; an adversary with
a context demands itself of the first pass, and the simulated adversary with the same context of
the second. -/
def rcSimCompose (hon out leak₁ leak₂ leak₃ view : Type) :
    DNLens ((rcSimPoly ⟨hon, out, leak₁, leak₂, view⟩).prod
      (rcSimPoly ⟨hon, out, leak₂, leak₃, view⟩)) (rcSimPoly ⟨hon, out, leak₁, leak₃, view⟩) where
  toFunA s := s.2 ∘ s.1
  toFunB s c := Sum.inl c ::ₘ {Sum.inr (s.1 c.1, c.2)}

/-- The composition morphism with simulators is sound. -/
theorem qdnSound_rcSimCompose (π₁ : hon → SPComp (out ⊕ leak₁)) (π₂ : hon → SPComp (out ⊕ leak₂))
    (π₃ : hon → SPComp (out ⊕ leak₃)) :
    QDNSound
      (prodErr (rcSimErr ⟨hon, out, leak₁, leak₂, view⟩ π₁ π₂)
        (rcSimErr ⟨hon, out, leak₂, leak₃, view⟩ π₂ π₃))
      (rcSimErr ⟨hon, out, leak₁, leak₃, view⟩ π₁ π₃)
      (rcSimCompose hon out leak₁ leak₂ leak₃ view) := fun s c =>
  qdnSound_rcCompose (compile π₁ c.1) (compile π₂ (s.1 c.1)) (compile π₃ (s.2 (s.1 c.1)))
    (PUnit.unit, PUnit.unit) c.2

/-- The composite of the pairing of two realisers with `rcSimCompose` is the realiser of the
composite simulator map, whose demand is that of the first at the adversary plus that of the
second at the simulated adversary. -/
theorem rcSimCompose_comp_pair {C : Type w}
    (sim₁ : (leak₁ → SPComp view) → (leak₂ → SPComp view))
    (sim₂ : (leak₂ → SPComp view) → (leak₃ → SPComp view))
    (R₁ : (leak₁ → SPComp view) → RCChal hon (out ⊕ view) → Multiset C)
    (R₂ : (leak₂ → SPComp view) → RCChal hon (out ⊕ view) → Multiset C) :
    DNLens.comp (rcSimCompose hon out leak₁ leak₂ leak₃ view)
        (DNLens.pair (rcSimRealiser ⟨hon, out, leak₁, leak₂, view⟩ sim₁ R₁)
          (rcSimRealiser ⟨hon, out, leak₂, leak₃, view⟩ sim₂ R₂)) =
      rcSimRealiser ⟨hon, out, leak₁, leak₃, view⟩ (sim₂ ∘ sim₁)
        fun A c => R₁ A c + R₂ (sim₁ A) c :=
  DNLens.ext (fun _ => rfl) fun _ c =>
    congrArg (R₁ c.1 c.2 + ·) (add_zero (R₂ (sim₁ c.1) c.2))

/-- (composition lemma)
**Two passes with simulators compose by Diller–Nahm composition.** The simulator maps compose,
and the demand is that of the first pass plus that of the second at the simulated adversary. -/
theorem rhpCSim_comp {C : Type w} (e : C → ℝ≥0∞)
    {π₁ : hon → SPComp (out ⊕ leak₁)} {π₂ : hon → SPComp (out ⊕ leak₂)}
    {π₃ : hon → SPComp (out ⊕ leak₃)}
    {sim₁ : (leak₁ → SPComp view) → (leak₂ → SPComp view)}
    {sim₂ : (leak₂ → SPComp view) → (leak₃ → SPComp view)}
    (R₁ : (leak₁ → SPComp view) → RCChal hon (out ⊕ view) → Multiset C)
    (R₂ : (leak₂ → SPComp view) → RCChal hon (out ⊕ view) → Multiset C)
    (h₁ : RHPCSim (spec := ⟨hon, out, leak₁, leak₂, view⟩) π₁ π₂ sim₁
      fun A c => ((R₁ A c).map e).sum)
    (h₂ : RHPCSim (spec := ⟨hon, out, leak₂, leak₃, view⟩) π₂ π₃ sim₂
      fun A c => ((R₂ A c).map e).sum) :
    RHPCSim (spec := ⟨hon, out, leak₁, leak₃, view⟩) π₁ π₃ (sim₂ ∘ sim₁)
      fun A c => ((R₁ A c + R₂ (sim₁ A) c).map e).sum := by
  have q₁ := (rhpCSim_iff_qdnSound (spec := ⟨hon, out, leak₁, leak₂, view⟩) π₁ π₂ e sim₁ R₁).1 h₁
  have q₂ := (rhpCSim_iff_qdnSound (spec := ⟨hon, out, leak₂, leak₃, view⟩) π₂ π₃ e sim₂ R₂).1 h₂
  have hc := (q₁.pair q₂).comp (qdnSound_rcSimCompose π₁ π₂ π₃)
  rw [rcSimCompose_comp_pair] at hc
  exact (rhpCSim_iff_qdnSound (spec := ⟨hon, out, leak₁, leak₃, view⟩) π₁ π₃ e _ _).2 hc

end Compose

end CatCrypt.Crypto.RCDialectica
