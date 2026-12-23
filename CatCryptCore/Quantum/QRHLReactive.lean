/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QRealizesInvariant
public import CatCryptCore.Quantum.QPullbackPar
public import CatCryptCore.Quantum.RelationalAdequacy
public import CatCryptCore.Quantum.QRHoareTwoRegister
public import CatCryptCore.Quantum.OpenSystem

/-!
# A step judgement for quantum reactive systems

`QStepSim R N T Inv V` relates two quantum reactive systems on the same interface, with
different classical states and private registers, per activation. The intertwiner `T` sends
the private register of `R` at the state `t` to the private register of `N`, with the state of
`N` as outcome; it commutes with every operation of the environment and is total up to
discarding the private register. The step premise bounds the diamond distance, relative to the
invariant `Inv t`, between a step of `R` followed by `T` and `T` followed by a step of `N`;
the potential `V` sums the grades along the runs of `R`. The distance `sidistOn` quantifies
over reference registers, so the judgement is stable under framing.

Soundness gives `QRealizesQB` against every environment with a quantum memory, and, through
`QSimQ.attachQ`, realization behind a simulator (`QRealizesSimQ`). A relational judgement
`qRHoare` with the quantum equality as precondition discharges a step premise
(`sidist_eq_zero_of_qRHoare`, `sidistOn_eq_zero_of_qRHoare`).

The identity intertwiner recovers `QRealizesSimQ.of_potential`; the intertwiner of a state map
recovers `qloopQ_stepMap`.

## Main definitions

* `ReactiveUC.isoOp` — the relabelling of basis states along an equivalence
* `ReactiveUC.QIntertwiner`, `ReactiveUC.QIntertwiner.ofFun`, `ReactiveUC.QIntertwiner.ofLocal`,
  `ReactiveUC.QIntertwiner.ofEquiv`, `ReactiveUC.QIntertwiner.comp`,
  `ReactiveUC.QIntertwiner.frameR`, `ReactiveUC.QIntertwiner.frameL`
* `ReactiveUC.QStepSim` — the step judgement

## Main results

* `ReactiveUC.QStepSim.sidistOn_qloopQ_le`, `ReactiveUC.QStepSim.realizesQB` — soundness
* `ReactiveUC.QRealizesSimQ.of_stepSim`, `ReactiveUC.QRealizesSimQ.of_zigzag` — realization
  behind a simulator
* `ReactiveUC.QStepSim.of_eq`, `ReactiveUC.QStepSim.refl`, `ReactiveUC.QStepSim.of_stepMap`,
  `ReactiveUC.QStepSim.of_potential`, `ReactiveUC.QStepSim.trans`
* `ReactiveUC.QStepSim.par_right`, `ReactiveUC.QStepSim.par_left`,
  `ReactiveUC.QStepSim.realizesQB_par` — frame and parallel composition
* `ReactiveUC.sidist_eq_zero_of_qRHoare`, `ReactiveUC.sidistOn_eq_zero_of_qRHoare` — step
  premises from relational judgements

## References

* [D. Unruh, Quantum relational Hoare logic, POPL 2019]
* [D. Unruh, Universally composable quantum multi-party computation, EUROCRYPT 2010]
* [M. Barbosa et al., Fixing and mechanizing the security proof of Fiat-Shamir with aborts and
  Dilithium, CRYPTO 2023]
* [N. Lynch, F. Vaandrager, Forward and backward simulations, Part I: untimed systems,
  Information and Computation 1995]
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Quantum.ReactiveUC

open _root_.Quantum
open Matrix
open CatCrypt.Crypto.UCMonad.DiamondNorm
open UCMonad.QuantumUC
open CatCrypt.Quantum.RelationalWP (Proj symProj MarginalEq qRHoare QCoupling)
open scoped ENNReal NNReal ComplexOrder

/-! ## Relabelling between two registers -/

section Iso

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The relabelling of basis states along `e : X ≃ Y`, as a subinstrument from `X` to `Y`. -/
def isoOp (e : X ≃ Y) : SubInstrument X Y Unit :=
  SubInstrument.ofKraus (fun _ : Unit => Matrix.of fun (y : Y) (x : X) => if e x = y then 1 else 0)
    (by
      ext x x'
      simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
      simp [apply_ite (starRingEnd ℂ), e.apply_eq_iff_eq, eq_comm])

end Iso

/-! ## Framing, preparing and discarding -/

section Boundary

variable {A B C R : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
  [Fintype R] [DecidableEq R] {α β : Type}

omit [DecidableEq A] [DecidableEq B] in
/-- The diamond distance is symmetric. -/
theorem sidist_comm (p q : SubInstrument A B α) : sidist p q = sidist q p := by
  simp only [sidist, absDiff_comm]

omit [DecidableEq A] [DecidableEq B] in
/-- The branch of a sequencing is the sum over the outcomes of the first subinstrument. -/
theorem bind_branch_apply (p : SubInstrument A B α) (k : α → SubInstrument B C β) (c : β)
    (ρ : Matrix A A ℂ) : (p.bind k).branch c ρ = ∑' a, (k a).branch c (p.branch a ρ) := by
  rw [SubInstrument.bind, DSubInstrument.branch_bind_apply]

omit [DecidableEq A] [DecidableEq B] in
/-- The branch of a subinstrument with one outcome followed by a continuation. -/
theorem bind_unit_branch (q : SubInstrument A B Unit) (k : Unit → SubInstrument B C β) (c : β)
    (ρ : Matrix A A ℂ) : (q.bind k).branch c ρ = (k ()).branch c (q.branch () ρ) := by
  rw [SubInstrument.bind, DSubInstrument.branch_bind_apply_univ]
  simp

/-- A continuation after discarding the right factor acts on the partial trace. -/
theorem discardRight_bind_branch (X : SubInstrument A C β) (c : β)
    (ρ : Matrix (A × R) (A × R) ℂ) :
    ((discardRight : SubInstrument (A × R) A R).bind fun _ => X).branch c ρ =
      X.branch c (MatrixMap.traceRight A R ρ) := by
  rw [SubInstrument.bind, DSubInstrument.branch_bind_apply, tsum_fintype, ← map_sum]
  congr 1
  ext a a'
  simp [discardRight_branch_apply, MatrixMap.traceRight_apply, Matrix.sum_apply]

/-- A framed subinstrument followed by discarding the frame register is discarding the frame
register followed by the subinstrument. -/
theorem frame_bind_discardRight (s : SubInstrument A B α) (g : α → SubInstrument B C β) :
    (s.frame R).bind (fun a => (discardRight : SubInstrument (B × R) B R).bind fun _ => g a) =
      (discardRight : SubInstrument (A × R) A R).bind fun _ => s.bind g := by
  refine DSubInstrument.ext <| funext fun c => LinearMap.ext fun ρ => ?_
  rw [discardRight_bind_branch, bind_branch_apply, bind_branch_apply]
  refine tsum_congr fun a => ?_
  rw [discardRight_bind_branch, DSubInstrument.branch_frame_apply]
  exact congrArg _ (LinearMap.congr_fun (MatrixMap.traceRight_comp_amplify (s.branch a)) ρ)

omit [DecidableEq B] in
/-- Preparing a basis state and discarding it. -/
theorem appendBasis_bind_discardRight_eq (r : R) (f : R → SubInstrument A C β) :
    (appendBasis r : SubInstrument A (A × R) Unit).bind
      (fun _ => (discardRight : SubInstrument (A × R) A R).bind f) = f r := by
  refine DSubInstrument.ext <| funext fun b => LinearMap.ext fun ρ => ?_
  rw [bind_unit_branch, bind_branch_apply, tsum_eq_single r]
  · congr 1
    ext u v
    rw [discardRight_branch_apply, submatrix_apply, appendBasis_branch_apply]
    simp
  · intro k hk
    have h0 : (discardRight (A := A)).branch k ((appendBasis r).branch () ρ) = 0 := by
      ext u v
      rw [discardRight_branch_apply, submatrix_apply, appendBasis_branch_apply]
      simp [hk]
    rw [h0, map_zero]

/-- Preparing a basis state of a frame register commutes with a framed subinstrument. -/
theorem appendBasis_bind_frame_comm (r : R) (W : SubInstrument A B α)
    (f : α → SubInstrument (B × R) C β) :
    (appendBasis r : SubInstrument A (A × R) Unit).bind (fun _ => (W.frame R).bind f) =
      W.bind fun x => (appendBasis r : SubInstrument B (B × R) Unit).bind fun _ => f x := by
  have key : ∀ x (ρ : Matrix A A ℂ), (W.frame R).branch x ((appendBasis r).branch () ρ) =
      (appendBasis r).branch () (W.branch x ρ) := by
    intro x ρ
    ext p q
    rw [DSubInstrument.branch_frame_apply, MatrixMap.amplify_apply, appendBasis_branch_apply]
    by_cases h : p.2 = r ∧ q.2 = r
    · rw [ite_eq_left h]
      have h1 : ((appendBasis r).branch () ρ).submatrix (·, p.2) (·, q.2) = ρ := by
        ext u v; simp [appendBasis_branch_apply, h]
      rw [h1]
    · rw [ite_eq_right h]
      have h0 : ((appendBasis r).branch () ρ).submatrix (·, p.2) (·, q.2) = 0 := by
        ext u v; simp [appendBasis_branch_apply, h]
      rw [h0, map_zero]
      rfl
  refine DSubInstrument.ext <| funext fun b => LinearMap.ext fun ρ => ?_
  rw [bind_unit_branch, bind_branch_apply, bind_branch_apply]
  refine tsum_congr fun x => ?_
  rw [key, bind_unit_branch]

end Boundary

/-! ## Relabelling by `isoOp` -/

section IsoRules

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
  {α β : Type}

/-- The branch of `isoOp e` relabels the matrix entries along `e`. -/
theorem isoOp_branch (e : X ≃ Y) (ρ : Matrix X X ℂ) :
    (isoOp e).branch () ρ = ρ.submatrix e.symm e.symm := by
  ext y y'
  simp only [isoOp, DSubInstrument.branch_ofKraus_apply, MatrixMap.conj_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.submatrix_apply]
  simp [apply_ite (starRingEnd ℂ), ite_mul, mul_ite, Finset.sum_ite_eq',
    ← Equiv.eq_symm_apply]

/-- Framing a relabelling is relabelling along the product with the identity. -/
theorem isoOp_frame (e : X ≃ Y) (R : Type) [Fintype R] [DecidableEq R] :
    (isoOp e).frame R = isoOp (e.prodCongr (Equiv.refl R)) := by
  refine DSubInstrument.ext <| funext fun u => LinearMap.ext fun ρ => ?_
  cases u
  ext x y
  rw [DSubInstrument.branch_frame_apply, MatrixMap.amplify_apply, isoOp_branch, isoOp_branch]
  rfl

/-- **Naturality of `isoOp`.** Relabelling along `e` and then running the relabelled
subinstrument is running the subinstrument and then relabelling. -/
theorem isoOp_bind_relabel (e : X ≃ Y) (q : SubInstrument X X α)
    (k : α → SubInstrument Y Z β) :
    (isoOp e).bind (fun _ => (relabel e q).bind k) =
      q.bind fun a => (isoOp e).bind fun _ => k a := by
  refine DSubInstrument.ext <| funext fun c => LinearMap.ext fun ρ => ?_
  rw [bind_unit_branch, bind_branch_apply, bind_branch_apply]
  refine tsum_congr fun a => ?_
  rw [bind_unit_branch, relabel_branch, reindexMap_apply, isoOp_branch, isoOp_branch,
    Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]

omit [DecidableEq X] in
/-- The branch of a subinstrument followed by a relabelling that returns its outcome. -/
theorem bind_isoOp_pure_branch {W : Type} [Fintype W] (s : SubInstrument W Y α) (e : Y ≃ Z)
    [DecidableEq Z] (c : α) (ρ : Matrix W W ℂ) :
    (s.bind fun u => (isoOp e).bind fun _ => SubInstrument.pure u).branch c ρ =
      (isoOp e).branch () (s.branch c ρ) := by
  classical
  rw [bind_branch_apply, tsum_eq_single c fun i hi => by
    rw [bind_unit_branch, SubInstrument.branch_pure_of_ne (Ne.symm hi)]; rfl]
  rw [bind_unit_branch, SubInstrument.branch_pure_self]
  rfl

/-- Two relabellings in sequence are the relabelling along the composite. -/
theorem isoOp_bind_isoOp [DecidableEq Z] {W : Type} [Fintype W] (e : X ≃ Y) (e' : Y ≃ Z)
    (k : Unit → SubInstrument Z W β) :
    (isoOp e).bind (fun _ => (isoOp e').bind k) = (isoOp (e.trans e')).bind k := by
  refine DSubInstrument.ext <| funext fun c => LinearMap.ext fun ρ => ?_
  rw [bind_unit_branch, bind_unit_branch, bind_unit_branch, isoOp_branch, isoOp_branch,
    isoOp_branch, Matrix.submatrix_submatrix]
  rfl

/-- Framing twice is framing by the product, up to the reassociations of the two sides. -/
theorem frame_frame_iso {R S : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    [DecidableEq Z] (s : SubInstrument X Z α) :
    (s.frame R).frame S = (isoOp (Equiv.prodAssoc X R S)).bind fun _ =>
      (s.frame (R × S)).bind fun u =>
        (isoOp (Equiv.prodAssoc Z R S).symm).bind fun _ => SubInstrument.pure u := by
  refine DSubInstrument.ext <| funext fun c => LinearMap.ext fun ρ => ?_
  rw [bind_unit_branch, bind_isoOp_pure_branch, isoOp_branch, isoOp_branch]
  rfl

/-- Relabelling back along `e.symm` after a relabelled subinstrument is relabelling first. -/
theorem bind_isoOp_symm (e : X ≃ Y) (q : SubInstrument X X α) (k : α → SubInstrument X Z β) :
    (relabel e q).bind (fun a => (isoOp e.symm).bind fun _ => k a) =
      (isoOp e.symm).bind fun _ => q.bind k := by
  rw [← isoOp_bind_relabel, relabel_relabel, Equiv.self_trans_symm, relabel_refl]

/-- A relabelling maps a support to its image. -/
theorem mapsSupp_isoOp (e : X ≃ Y) (S : Set X) :
    MapsSupp (isoOp e) S (fun _ => e.symm ⁻¹' S) := by
  intro u M hM x y hxy
  cases u
  rw [isoOp_branch, Matrix.submatrix_apply] at hxy
  exact hM _ _ hxy

end IsoRules

/-! ## Supports and outcomes -/

section Outcomes

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {α β : Type}

/-- Sequencing keeps the map of supports. -/
theorem mapsSupp_bind {s : SubInstrument A B α} {k : α → SubInstrument B C β} {S : Set A}
    {S' : α → Set B} {S'' : β → Set C} (hs : MapsSupp s S S')
    (hk : ∀ a, MapsSupp (k a) (S' a) S'') : MapsSupp (s.bind k) S S'' := by
  intro c M hM x y hxy
  rw [bind_branch_apply] at hxy
  by_cases hsum : Summable fun a => (k a).branch c (s.branch a M)
  · rw [Matrix.tsum_apply_apply hsum] at hxy
    by_contra hc
    refine hxy ?_
    have h0 : ∀ a, (k a).branch c (s.branch a M) x y = 0 := fun a => by
      by_contra ha
      exact hc (hk a c _ (hs a M hM) x y ha)
    simp [h0]
  · rw [tsum_eq_zero_of_not_summable hsum] at hxy
    exact absurd rfl hxy

/-- `pure a` maps a support into the support at `a`. -/
theorem mapsSupp_pure_of {a : α} {S : Set A} {S'' : α → Set A} (h : S ⊆ S'' a) :
    MapsSupp (SubInstrument.pure a : SubInstrument A A α) S S'' := by
  classical
  intro b M hM x y hxy
  by_cases hb : b = a
  · subst hb
    rw [SubInstrument.branch_pure_self] at hxy
    exact ⟨h (hM x y hxy).1, h (hM x y hxy).2⟩
  · rw [SubInstrument.branch_pure_of_ne hb] at hxy
    exact absurd rfl hxy

/-- A nonzero branch of a subinstrument followed by a map of outcomes comes from a nonzero
branch at an outcome that the map sends there. -/
theorem exists_branch_ne_of_bind_pure (s : SubInstrument A B α) (f : α → β) (p : β)
    (hp : (s.bind fun a => SubInstrument.pure (f a)).branch p ≠ 0) :
    ∃ a, f a = p ∧ s.branch a ≠ 0 := by
  classical
  by_contra hc
  push Not at hc
  refine hp (LinearMap.ext fun ρ => ?_)
  rw [bind_branch_apply, LinearMap.zero_apply]
  refine (tsum_congr fun a => ?_).trans tsum_zero
  by_cases ha : f a = p
  · rw [hc a ha, LinearMap.zero_apply, map_zero]
  · rw [SubInstrument.branch_pure_of_ne (Ne.symm ha), LinearMap.zero_apply]

/-- A nonzero branch of a relabelled framed subinstrument is a nonzero branch of the
subinstrument. -/
theorem branch_ne_of_relabel_frame {R D : Type} [Fintype R] [Fintype D] (e : A × R ≃ D)
    (s : SubInstrument A A α) (a : α) (h : (relabel e (s.frame R)).branch a ≠ 0) :
    s.branch a ≠ 0 := fun h0 => h (by
  rw [relabel_branch, DSubInstrument.branch_frame_apply, h0, MatrixMap.amplify_zero]
  exact LinearMap.ext fun _ => by simp [reindexMap_apply])

/-- Preparing a pair of basis states is preparing them one after the other and
reassociating. -/
theorem appendBasis_pair [DecidableEq A] {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (x : X) (y : Y) :
    (appendBasis (x, y) : SubInstrument A (A × (X × Y)) Unit) =
      (appendBasis x).bind fun _ => (appendBasis y).bind fun _ =>
        isoOp (Equiv.prodAssoc A X Y) := by
  refine DSubInstrument.ext <| funext fun u => LinearMap.ext fun ρ => ?_
  cases u
  rw [bind_unit_branch, bind_unit_branch, isoOp_branch]
  ext p q
  simp only [Matrix.submatrix_apply, appendBasis_branch_apply, Equiv.prodAssoc_symm_apply,
    Prod.ext_iff]
  by_cases h1 : p.2.1 = x <;> by_cases h2 : p.2.2 = y <;> by_cases h3 : q.2.1 = x <;>
    by_cases h4 : q.2.2 = y <;> simp [h1, h2, h3, h4]

/-- Preparing a pair of basis states in the other order and placing the second beside the
first. -/
theorem appendBasis_pair' [DecidableEq A] {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (y : Y) (x : X) :
    (appendBasis (y, x) : SubInstrument A (A × (Y × X)) Unit) =
      (appendBasis x).bind fun _ => (appendBasis y).bind fun _ => isoOp (placeR A Y X) := by
  refine DSubInstrument.ext <| funext fun u => LinearMap.ext fun ρ => ?_
  cases u
  rw [bind_unit_branch, bind_unit_branch, isoOp_branch]
  ext p q
  simp only [Matrix.submatrix_apply, appendBasis_branch_apply, placeR, Equiv.coe_fn_symm_mk,
    Prod.ext_iff]
  by_cases h1 : p.2.1 = y <;> by_cases h2 : p.2.2 = x <;> by_cases h3 : q.2.1 = y <;>
    by_cases h4 : q.2.2 = x <;> simp [h1, h2, h3, h4]

end Outcomes

/-- An operation placed on the right factor of `X × H'` is the environment operation placed
beside `X` with memory `H'`, reassociated. -/
theorem placeRight_eq_relabel_envPlace {d : ℕ} (X H' : Type) [Fintype X] [Fintype H'] {α : Type}
    (s : SubInstrument (Fin d × H') (Fin d × H') α) :
    placeRight X H' s = relabel (Equiv.prodAssoc (Fin d) X H') (envPlace X s) := by
  simp only [placeRight, envPlace, relabel_relabel]
  rfl

/-- An operation placed on the left factor of `H' × X` is the environment operation placed
beside `X` with memory `H'`, reassociated. -/
theorem placeLeft_eq_relabel_envPlace {d : ℕ} (X H' : Type) [Fintype X] [Fintype H'] {α : Type}
    (s : SubInstrument (Fin d × H') (Fin d × H') α) :
    placeLeft H' X s = relabel (placeR (Fin d) H' X) (envPlace X s) := by
  simp only [placeLeft, envPlace, relabel_relabel]
  rfl

/-! ## Intertwiners -/

/-- An **intertwiner** from systems with private register `H` and states `τ` to systems with
private register `C` and states `γ`: at each state a subinstrument between the joint
registers, with the new state as outcome, which commutes with every operation of the
environment and, followed by discarding the private register, is discarding the private
register. -/
structure QIntertwiner (H C : Type) [Fintype H] [DecidableEq H] [Fintype C] [DecidableEq C]
    (τ γ : Type) (d : ℕ) where
  /-- The map at a state. -/
  map : τ → SubInstrument (Fin d × H) (Fin d × C) γ
  /-- The map commutes with the operations of the environment. -/
  comm_env : ∀ (K : Type) [Fintype K] (α : Type)
    (w : SubInstrument (Fin d × K) (Fin d × K) α) (t : τ),
    (envPlace H w).bind (fun a => ((map t).frame K).bind fun u => SubInstrument.pure (a, u)) =
      ((map t).frame K).bind fun u => (envPlace C w).bind fun a => SubInstrument.pure (a, u)
  /-- Discarding the private register after the map is discarding it before. -/
  total : ∀ t, (map t).bind (fun _ =>
      (discardRight : SubInstrument (Fin d × C) (Fin d) C).bind fun _ => SubInstrument.pure ()) =
    (discardRight : SubInstrument (Fin d × H) (Fin d) H).bind fun _ => SubInstrument.pure ()

namespace QIntertwiner

variable {H C C' H' : Type} [Fintype H] [DecidableEq H] [Fintype C] [DecidableEq C]
  [Fintype C'] [DecidableEq C'] [Fintype H'] [DecidableEq H']
variable {τ γ γ' υ : Type} {d : ℕ}

/-- The commutation with an operation of the environment, with a continuation of both
outcomes. -/
theorem comm_env_bind (T : QIntertwiner H C τ γ d) (K : Type) [Fintype K] {α β X : Type}
    [Fintype X] (w : SubInstrument (Fin d × K) (Fin d × K) α) (t : τ)
    (f : α → γ → SubInstrument ((Fin d × C) × K) X β) :
    (envPlace H w).bind (fun a => ((T.map t).frame K).bind fun u => f a u) =
      ((T.map t).frame K).bind fun u => (envPlace C w).bind fun a => f a u := by
  have h := congrArg (fun Y => SubInstrument.bind Y (fun au => f au.1 au.2)) (T.comm_env K α w t)
  simpa only [SubInstrument.bind_assoc, SubInstrument.pure_bind] using h

/-- Totality with a continuation after the discard. -/
theorem total_bind (T : QIntertwiner H C τ γ d) (t : τ) {β X : Type} [Fintype X]
    (g : SubInstrument (Fin d) X β) :
    (T.map t).bind (fun _ => (discardRight : SubInstrument (Fin d × C) (Fin d) C).bind
      fun _ => g) = (discardRight : SubInstrument (Fin d × H) (Fin d) H).bind fun _ => g := by
  have h := congrArg (fun Y => SubInstrument.bind Y (fun _ => g)) (T.total t)
  simpa only [SubInstrument.bind_assoc, SubInstrument.pure_bind] using h

omit [DecidableEq H] in
/-- An operation on the private register commutes with every operation of the environment. -/
theorem envPlace_frameLeft_comm (q : SubInstrument H H γ) (K : Type) [Fintype K] {α : Type}
    (w : SubInstrument (Fin d × K) (Fin d × K) α) :
    (envPlace H w).bind (fun a =>
      ((OpenSystem.frameLeft q (Fin d)).frame K).bind fun u => SubInstrument.pure (a, u)) =
      ((OpenSystem.frameLeft q (Fin d)).frame K).bind fun u =>
        (envPlace H w).bind fun a => SubInstrument.pure (a, u) := by
  have hq : (OpenSystem.frameLeft q (Fin d)).frame K =
      relabel (midSwap (Fin d) K H) (OpenSystem.frameLeft q (Fin d × K)) := by
    refine DSubInstrument.ext <| funext fun b => LinearMap.ext fun ρ => ?_
    ext x y
    rfl
  have h := congrArg (relabel (midSwap (Fin d) K H))
    (OpenSystem.frame_bind_frameLeft_comm w q)
  simp only [relabel_bind, relabel_pure] at h
  rw [hq]
  exact h

/-- The intertwiner of operations on the private register, one at each state, with the new
state as outcome. -/
def ofLocal (q : τ → SubInstrument H H γ)
    (htot : ∀ t, (OpenSystem.frameLeft (q t) (Fin d)).bind (fun _ =>
      (discardRight : SubInstrument (Fin d × H) (Fin d) H).bind fun _ => SubInstrument.pure ()) =
      (discardRight : SubInstrument (Fin d × H) (Fin d) H).bind fun _ => SubInstrument.pure ()) :
    QIntertwiner H H τ γ d where
  map t := OpenSystem.frameLeft (q t) (Fin d)
  comm_env K _ _ w t := envPlace_frameLeft_comm (q t) K w
  total := htot

/-- The intertwiner that relabels the private register along `g` and keeps the state. -/
def ofEquiv (g : H ≃ C) (τ : Type) (d : ℕ) : QIntertwiner H C τ τ d where
  map t := (isoOp ((Equiv.refl (Fin d)).prodCongr g)).bind fun _ => SubInstrument.pure t
  comm_env K _ α w t := by
    classical
    have hE : envPlace C w =
        relabel (((Equiv.refl (Fin d)).prodCongr g).prodCongr (Equiv.refl K)) (envPlace H w) := by
      simp only [envPlace, relabel_relabel]
      exact (relabel_frame_eq w _ _ g fun _ _ => rfl).symm
    simp only [SubInstrument.frame_bind, SubInstrument.frame_pure, isoOp_frame,
      SubInstrument.bind_assoc, SubInstrument.pure_bind, hE, isoOp_bind_relabel]
  total t := by
    simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind]
    refine DSubInstrument.ext <| funext fun u => LinearMap.ext fun ρ => ?_
    rw [bind_unit_branch, discardRight_bind_branch, discardRight_bind_branch, isoOp_branch]
    congr 1
    ext x x'
    simp only [MatrixMap.traceRight_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv g.symm _ _ fun _ => rfl

omit [DecidableEq H] in
/-- Relabelling away the one-point register undoes the placement on the left factor. -/
theorem relabel_prodPUnit_placeLeft {α : Type} (w : SubInstrument (Fin d × H) (Fin d × H) α) :
    relabel ((Equiv.refl (Fin d)).prodCongr (Equiv.prodPUnit H))
      (relabel (Equiv.prodAssoc (Fin d) H Unit) (w.frame Unit)) = w :=
  DSubInstrument.ext <| funext fun _ => LinearMap.ext fun _ => rfl

omit [DecidableEq H] in
/-- Relabelling away the one-point register turns an operation placed on the right factor into
the operation framed by the private register. -/
theorem relabel_prodPUnit_placeRight {α : Type} (s : SubInstrument (Fin d) (Fin d) α) :
    relabel ((Equiv.refl (Fin d)).prodCongr (Equiv.prodPUnit H))
      (relabel (placeR (Fin d) H Unit) ((s.frame Unit).frame H)) = s.frame H :=
  DSubInstrument.ext <| funext fun _ => LinearMap.ext fun _ => rfl

/-- Preparing the one-point register beside a basis state and relabelling it away is preparing
the basis state. -/
theorem appendBasis_unit_isoOp {β X : Type} [Fintype X] (r : H)
    (k : Unit → SubInstrument (Fin d × H) X β) :
    (appendBasis (r, ()) : SubInstrument (Fin d) (Fin d × (H × Unit)) Unit).bind
      (fun _ => (isoOp ((Equiv.refl (Fin d)).prodCongr (Equiv.prodPUnit H))).bind k) =
      (appendBasis r).bind k := by
  refine DSubInstrument.ext <| funext fun c => LinearMap.ext fun ρ => ?_
  rw [bind_unit_branch, bind_unit_branch, bind_unit_branch]
  congr 1
  ext x y
  rw [isoOp_branch, Matrix.submatrix_apply, appendBasis_branch_apply, appendBasis_branch_apply]
  simp_all

/-- The intertwiner of a map of states: the registers are unchanged. -/
def ofFun (H : Type) [Fintype H] [DecidableEq H] (d : ℕ) (f : τ → γ) :
    QIntertwiner H H τ γ d where
  map t := SubInstrument.pure (f t)
  comm_env K _ α w t := by
    -- leaf L2: `SubInstrument.frame_pure`, `pure_bind`, `bind_pure`
    simp
  total t := by
    simp

/-- The composite of two intertwiners. -/
def comp (T₁ : QIntertwiner H C τ γ d) (T₂ : QIntertwiner C C' γ γ' d) :
    QIntertwiner H C' τ γ' d where
  map t := (T₁.map t).bind T₂.map
  comm_env K _ α w t := by
    simp only [SubInstrument.frame_bind, SubInstrument.bind_assoc, T₁.comm_env_bind,
      T₂.comm_env_bind]
  total t := by
    simp only [SubInstrument.bind_assoc, T₂.total_bind, T₁.total_bind]

/-- Framing a subinstrument between two reassociations of a register `H'` by a memory `K`
is framing it by `H' × K` between the reassociations with `K`. -/
theorem sandwich_frame {P P' δ : Type} [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
    (H' : Type) [Fintype H'] [DecidableEq H'] (eH : (Fin d × H) × H' ≃ Fin d × P)
    (eC : (Fin d × C) × H' ≃ Fin d × P') (s : SubInstrument (Fin d × H) (Fin d × C) γ)
    (g : γ → δ) (K : Type) [Fintype K] [DecidableEq K] :
    ((isoOp eH.symm).bind fun _ => (s.frame H').bind fun u =>
      (isoOp eC).bind fun _ => SubInstrument.pure (g u)).frame K =
    (isoOp ((eH.symm.prodCongr (Equiv.refl K)).trans (Equiv.prodAssoc (Fin d × H) H' K))).bind
      fun _ => (s.frame (H' × K)).bind fun u =>
        (isoOp ((Equiv.prodAssoc (Fin d × C) H' K).symm.trans
          (eC.prodCongr (Equiv.refl K)))).bind fun _ => SubInstrument.pure (g u) := by
  simp only [SubInstrument.frame_bind, SubInstrument.frame_pure, isoOp_frame, frame_frame_iso,
    SubInstrument.bind_assoc, SubInstrument.pure_bind, isoOp_bind_isoOp]

/-- The commutation with the environment of an intertwiner framed between two
reassociations, from the placement of the environment operations through the
reassociations. -/
theorem sandwich_comm_env {P P' δ : Type} [Fintype P] [DecidableEq P] [Fintype P']
    [DecidableEq P'] (T : QIntertwiner H C τ γ d) (H' : Type) [Fintype H'] [DecidableEq H']
    (eH : (Fin d × H) × H' ≃ Fin d × P) (eC : (Fin d × C) × H' ≃ Fin d × P') (g : γ → δ)
    (hH : ∀ (K : Type) [Fintype K] [DecidableEq K] (α : Type)
      (w : SubInstrument (Fin d × K) (Fin d × K) α),
      relabel ((eH.symm.prodCongr (Equiv.refl K)).trans (Equiv.prodAssoc (Fin d × H) H' K))
        (envPlace P w) = envPlace H (placeRight H' K w))
    (hC : ∀ (K : Type) [Fintype K] [DecidableEq K] (α : Type)
      (w : SubInstrument (Fin d × K) (Fin d × K) α),
      relabel ((Equiv.prodAssoc (Fin d × C) H' K).symm.trans (eC.prodCongr (Equiv.refl K)))
        (envPlace C (placeRight H' K w)) = envPlace P' w)
    (K : Type) [Fintype K] (α : Type) (w : SubInstrument (Fin d × K) (Fin d × K) α) (t : τ) :
    (envPlace P w).bind (fun a => (((isoOp eH.symm).bind fun _ => ((T.map t).frame H').bind
      fun u => (isoOp eC).bind fun _ => SubInstrument.pure (g u)).frame K).bind fun u =>
        SubInstrument.pure (a, u)) =
      (((isoOp eH.symm).bind fun _ => ((T.map t).frame H').bind fun u =>
        (isoOp eC).bind fun _ => SubInstrument.pure (g u)).frame K).bind fun u =>
          (envPlace P' w).bind fun a => SubInstrument.pure (a, u) := by
  classical
  rw [sandwich_frame]
  simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind]
  rw [← isoOp_bind_relabel, hH, ← hC]
  simp only [isoOp_bind_relabel, T.comm_env_bind]

/-- The relabelling along the identity is `pure ()`. -/
theorem isoOp_refl' {X : Type} [Fintype X] [DecidableEq X] :
    isoOp (Equiv.refl X) = SubInstrument.pure () := by
  refine DSubInstrument.ext <| funext fun u => LinearMap.ext fun ρ => ?_
  cases u
  rw [isoOp_branch, SubInstrument.branch_pure_self]
  rfl

/-- Totality of an intertwiner framed between two reassociations that turn the discard of the
product register into the discards of its factors. -/
theorem sandwich_total {P P' δ : Type} [Fintype P] [DecidableEq P] [Fintype P']
    [DecidableEq P'] (T : QIntertwiner H C τ γ d) (H' : Type) [Fintype H'] [DecidableEq H']
    (eH : (Fin d × H) × H' ≃ Fin d × P) (eC : (Fin d × C) × H' ≃ Fin d × P') (g : γ → δ)
    (hH : (isoOp eH).bind (fun _ => (discardRight : SubInstrument (Fin d × P) (Fin d) P).bind
      fun _ => SubInstrument.pure ()) =
      (discardRight : SubInstrument ((Fin d × H) × H') (Fin d × H) H').bind fun _ =>
        (discardRight : SubInstrument (Fin d × H) (Fin d) H).bind fun _ => SubInstrument.pure ())
    (hC : (isoOp eC).bind (fun _ => (discardRight : SubInstrument (Fin d × P') (Fin d) P').bind
      fun _ => SubInstrument.pure ()) =
      (discardRight : SubInstrument ((Fin d × C) × H') (Fin d × C) H').bind fun _ =>
        (discardRight : SubInstrument (Fin d × C) (Fin d) C).bind fun _ => SubInstrument.pure ())
    (t : τ) :
    ((isoOp eH.symm).bind fun _ => ((T.map t).frame H').bind fun u =>
      (isoOp eC).bind fun _ => SubInstrument.pure (g u)).bind (fun _ =>
        (discardRight : SubInstrument (Fin d × P') (Fin d) P').bind fun _ =>
          SubInstrument.pure ()) =
      (discardRight : SubInstrument (Fin d × P) (Fin d) P).bind fun _ => SubInstrument.pure () := by
  simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind, hC, frame_bind_discardRight,
    T.total_bind]
  rw [← hH, isoOp_bind_isoOp, Equiv.symm_trans_self, isoOp_refl', SubInstrument.pure_bind]

omit [DecidableEq H] in
/-- Reassociating the private register `X × H'` turns the placement of an environment
operation into its placement beside `X` with the memory `H' × K`. -/
theorem envPlace_prodAssoc (X H' : Type) [Fintype X] [Fintype H']
    (K : Type) [Fintype K] {α : Type}
    (w : SubInstrument (Fin d × K) (Fin d × K) α) :
    relabel (((Equiv.prodAssoc (Fin d) X H').symm.prodCongr (Equiv.refl K)).trans
      (Equiv.prodAssoc (Fin d × X) H' K)) (envPlace (X × H') w) =
      envPlace X (placeRight H' K w) := by
  simp only [envPlace, placeRight, frame_relabel, frame_frame, relabel_relabel]
  exact relabel_frame_eq w _ _ (Equiv.prodComm X H') fun _ _ => rfl

omit [DecidableEq H] in
/-- The inverse reassociation of `envPlace_prodAssoc`. -/
theorem envPlace_prodAssoc_symm (X H' : Type) [Fintype X] [Fintype H']
    (K : Type) [Fintype K] {α : Type}
    (w : SubInstrument (Fin d × K) (Fin d × K) α) :
    relabel ((Equiv.prodAssoc (Fin d × X) H' K).symm.trans
      ((Equiv.prodAssoc (Fin d) X H').prodCongr (Equiv.refl K)))
      (envPlace X (placeRight H' K w)) = envPlace (X × H') w := by
  simp only [envPlace, placeRight, frame_relabel, frame_frame, relabel_relabel]
  exact relabel_frame_eq w _ _ (Equiv.prodComm H' X) fun _ _ => rfl

omit [DecidableEq H] in
/-- Reassociating the private register `H' × X` turns the placement of an environment
operation into its placement beside `X` with the memory `H' × K`. -/
theorem envPlace_placeR (X H' : Type) [Fintype X] [Fintype H']
    (K : Type) [Fintype K] {α : Type}
    (w : SubInstrument (Fin d × K) (Fin d × K) α) :
    relabel (((placeR (Fin d) H' X).symm.prodCongr (Equiv.refl K)).trans
      (Equiv.prodAssoc (Fin d × X) H' K)) (envPlace (H' × X) w) =
      envPlace X (placeRight H' K w) := by
  simp only [envPlace, placeRight, frame_relabel, frame_frame, relabel_relabel]
  exact relabel_frame_eq w _ _ (Equiv.refl _) fun _ _ => rfl

omit [DecidableEq H] in
/-- The inverse reassociation of `envPlace_placeR`. -/
theorem envPlace_placeR_symm (X H' : Type) [Fintype X] [Fintype H']
    (K : Type) [Fintype K] {α : Type}
    (w : SubInstrument (Fin d × K) (Fin d × K) α) :
    relabel ((Equiv.prodAssoc (Fin d × X) H' K).symm.trans
      ((placeR (Fin d) H' X).prodCongr (Equiv.refl K)))
      (envPlace X (placeRight H' K w)) = envPlace (H' × X) w := by
  simp only [envPlace, placeRight, frame_relabel, frame_frame, relabel_relabel]
  exact relabel_frame_eq w _ _ (Equiv.refl _) fun _ _ => rfl

/-- Discarding a reassociated product register is discarding its two factors. -/
theorem discard_prodAssoc (X H' : Type) [Fintype X] [DecidableEq X] [Fintype H']
    [DecidableEq H'] :
    (isoOp (Equiv.prodAssoc (Fin d) X H')).bind (fun _ =>
      (discardRight : SubInstrument (Fin d × (X × H')) (Fin d) (X × H')).bind fun _ =>
        SubInstrument.pure ()) =
      (discardRight : SubInstrument ((Fin d × X) × H') (Fin d × X) H').bind fun _ =>
        (discardRight : SubInstrument (Fin d × X) (Fin d) X).bind fun _ =>
          SubInstrument.pure () := by
  refine DSubInstrument.ext <| funext fun u => LinearMap.ext fun ρ => ?_
  rw [bind_unit_branch, discardRight_bind_branch, discardRight_bind_branch,
    discardRight_bind_branch, isoOp_branch]
  congr 1
  ext x y
  simp [MatrixMap.traceRight_apply, Fintype.sum_prod_type]

/-- Discarding the reassociated product register `H' × X` is discarding its two factors. -/
theorem discard_placeR (X H' : Type) [Fintype X] [DecidableEq X] [Fintype H']
    [DecidableEq H'] :
    (isoOp (placeR (Fin d) H' X)).bind (fun _ =>
      (discardRight : SubInstrument (Fin d × (H' × X)) (Fin d) (H' × X)).bind fun _ =>
        SubInstrument.pure ()) =
      (discardRight : SubInstrument ((Fin d × X) × H') (Fin d × X) H').bind fun _ =>
        (discardRight : SubInstrument (Fin d × X) (Fin d) X).bind fun _ =>
          SubInstrument.pure () := by
  refine DSubInstrument.ext <| funext fun u => LinearMap.ext fun ρ => ?_
  rw [bind_unit_branch, discardRight_bind_branch, discardRight_bind_branch,
    discardRight_bind_branch, isoOp_branch]
  congr 1
  ext x y
  simp only [MatrixMap.traceRight_apply, Matrix.submatrix_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- An intertwiner beside a system with private register `H'` and states `υ` on the right. -/
def frameR (T : QIntertwiner H C τ γ d) (H' υ : Type) [Fintype H'] [DecidableEq H'] :
    QIntertwiner (H × H') (C × H') (τ × υ) (γ × υ) d where
  map c := (isoOp (Equiv.prodAssoc (Fin d) H H').symm).bind fun _ =>
    ((T.map c.1).frame H').bind fun u =>
      (isoOp (Equiv.prodAssoc (Fin d) C H')).bind fun _ => SubInstrument.pure (u, c.2)
  comm_env K _ α w t := by
    classical
    exact sandwich_comm_env T H' _ _ (fun u => (u, t.2))
      (fun K _ _ _ w => envPlace_prodAssoc H H' K w)
      (fun K _ _ _ w => envPlace_prodAssoc_symm C H' K w) K α w t.1
  total t := sandwich_total T H' _ _ (fun u => (u, t.2)) (discard_prodAssoc H H')
    (discard_prodAssoc C H') t.1

/-- An intertwiner beside a system with private register `H'` and states `υ` on the left. -/
def frameL (T : QIntertwiner H C τ γ d) (H' υ : Type) [Fintype H'] [DecidableEq H'] :
    QIntertwiner (H' × H) (H' × C) (υ × τ) (υ × γ) d where
  map c := (isoOp (placeR (Fin d) H' H).symm).bind fun _ =>
    ((T.map c.2).frame H').bind fun u =>
      (isoOp (placeR (Fin d) H' C)).bind fun _ => SubInstrument.pure (c.1, u)
  comm_env K _ α w t := by
    classical
    exact sandwich_comm_env T H' _ _ (fun u => (t.1, u))
      (fun K _ _ _ w => envPlace_placeR H H' K w)
      (fun K _ _ _ w => envPlace_placeR_symm C H' K w) K α w t.2
  total t := sandwich_total T H' _ _ (fun u => (t.1, u)) (discard_placeR H H')
    (discard_placeR C H') t.2

end QIntertwiner

/-! ## The step judgement -/

section Judgement

variable {H C C' H' H₁ M K : Type} [Fintype H] [DecidableEq H] [Fintype C] [DecidableEq C]
  [Fintype C'] [DecidableEq C'] [Fintype H'] [DecidableEq H'] [Fintype H₁] [DecidableEq H₁]
  [Fintype M] [DecidableEq M] [Fintype K] [DecidableEq K]
variable {τ γ γ' υ τ₁ σ ζ E O EG OG : Type} {d : ℕ}

/-- **The step judgement.** `R` is simulated by `N` along the intertwiner `T`, under the
invariant `Inv` on the private register of `R`, with potential `V`: the initial states
correspond, `R` preserves `Inv`, and at each state `t` and event `e` the distance relative
to `Inv t` between the step of `R` followed by `T` and `T` followed by the step of `N`,
plus `V` at each state the step of `R` reaches with a nonzero branch, is at most `V t`. -/
structure QStepSim (R : QSys H τ E O d) (N : QSys C γ E O d) (T : QIntertwiner H C τ γ d)
    (Inv : τ → Set H) (V : τ → ℝ≥0∞) : Prop where
  /-- The initial states correspond. -/
  init : (appendBasis R.initReg : SubInstrument (Fin d) (Fin d × H) Unit).bind
      (fun _ => T.map R.init) =
    (appendBasis N.initReg).bind fun _ => SubInstrument.pure N.init
  /-- The initial register lies in the invariant. -/
  init_mem : R.initReg ∈ Inv R.init
  /-- The simulated system preserves the invariant. -/
  preserves : R.Preserves Inv
  /-- The step premise with its grade and the potential. -/
  step : ∀ t e,
    sidistOn (Prod.snd ⁻¹' Inv t)
        ((R.step t e).bind fun p => (T.map p.1).bind fun u => SubInstrument.pure (u, p.2))
        ((T.map t).bind fun u => N.step u e) +
      ⨆ (p : τ × O) (_ : (R.step t e).branch p ≠ 0), V p.1 ≤ V t

namespace QStepSim

variable {R : QSys H τ E O d} {N : QSys C γ E O d} {T : QIntertwiner H C τ γ d}
  {Inv : τ → Set H} {V : τ → ℝ≥0∞}

/-- **Grade rule.** A constant added to the potential keeps the judgement. -/
theorem add_const (h : QStepSim R N T Inv V) (c : ℝ≥0∞) :
    QStepSim R N T Inv fun t => V t + c where
  init := h.init
  init_mem := h.init_mem
  preserves := h.preserves
  step t e := by
    refine le_trans ?_ (add_le_add_left (h.step t e) c)
    rw [add_assoc]
    gcongr
    exact iSup₂_le fun p hp =>
      add_le_add (le_iSup₂ (f := fun (p : τ × O) (_ : (R.step t e).branch p ≠ 0) => V p.1)
        p hp) le_rfl

omit [DecidableEq K] in
/-- **Hybrid over activations.** The joint run of `R` followed by the intertwiner and the
intertwiner followed by the joint run of `N` are within `V` at the state of `R`, relative to
the invariant. -/
theorem sidistOn_qloopQ_le (h : QStepSim R N T Inv V) (Z : QStratQ K ζ E O d) :
    ∀ (n : ℕ) (c : ζ × τ),
      sidistOn (Prod.fst ⁻¹' (Prod.snd ⁻¹' Inv c.2))
        ((qloopQ R Z n c).bind fun c' =>
          ((T.map c'.2).frame K).bind fun u => SubInstrument.pure (c'.1, u))
        (((T.map c.2).frame K).bind fun u => qloopQ N Z n (c.1, u)) ≤ V c.2 := by
  intro n
  induction n with
  | zero =>
    intro c
    simp only [qloopQ, SubInstrument.pure_bind, sidistOn_self]
    exact bot_le
  | succ n ih =>
    rintro ⟨z, t⟩
    simp only [qloopQ, SubInstrument.bind_assoc]
    rw [← T.comm_env_bind]
    refine (sidistOn_bind_left_of_support _ _ _ (mapsSupp_envPlace H (Inv t) _)).trans
      (iSup₂_le fun a _ => ?_)
    refine (sidistOn_triangle _ _ (((R.step t a.2).frame K).bind fun p =>
      (envPlace H (Z.obs a.1 p.2)).bind fun z' =>
        ((T.map p.1).frame K).bind fun u => qloopQ N Z n (z', u)) _).trans ?_
    rw [add_comm]
    refine le_trans (add_le_add ?_ ?_) (h.step t a.2)
    · have hM : (((R.step t a.2).frame K).bind fun p =>
          (envPlace H (Z.obs a.1 p.2)).bind fun z' =>
            ((T.map p.1).frame K).bind fun u => qloopQ N Z n (z', u)) =
          ((((R.step t a.2).bind fun p =>
            (T.map p.1).bind fun u => SubInstrument.pure (u, p.2))).frame K).bind fun q =>
              (envPlace C (Z.obs a.1 q.2)).bind fun z' => qloopQ N Z n (z', q.1) := by
        simp only [SubInstrument.frame_bind, SubInstrument.frame_pure, SubInstrument.bind_assoc,
          SubInstrument.pure_bind, T.comm_env_bind]
      have hR : (((T.map t).frame K).bind fun u => ((N.step u a.2).frame K).bind fun p =>
          (envPlace C (Z.obs a.1 p.2)).bind fun z' => qloopQ N Z n (z', p.1)) =
          (((T.map t).bind fun u => N.step u a.2).frame K).bind fun q =>
            (envPlace C (Z.obs a.1 q.2)).bind fun z' => qloopQ N Z n (z', q.1) := by
        simp only [SubInstrument.frame_bind, SubInstrument.bind_assoc]
      rw [hM, hR]
      exact (sidistOn_bind_right _ _ _ _).trans (sidistOn_frame _ _ _ K)
    · refine (sidistOn_bind_left_of_support _ _ _ ((h.preserves t a.2).frame K)).trans
        (iSup₂_le fun p hp => ?_)
      have hp' : (R.step t a.2).branch p ≠ 0 := fun h0 =>
        hp (by rw [DSubInstrument.branch_frame_apply, h0, MatrixMap.amplify_zero])
      refine le_iSup₂_of_le p hp' ?_
      exact (sidistOn_bind_left_of_support _ _ _ (mapsSupp_envPlace H (Inv p.1) _)).trans
        (iSup₂_le fun z' _ => ih (z', p.1))

/-- **Soundness, views.** The views of an environment with memory against `R` and against
`N` are within `V R.init`. -/
theorem sidist_qviewQ_le (h : QStepSim R N T Inv V) (Z : QStratQ K ζ E O d) :
    sidist (qviewQ R Z) (qviewQ N Z) ≤ V R.init := by
  have hR : qviewQ R Z = (appendBasis R.initReg).bind fun _ =>
      (appendBasis Z.initReg).bind fun _ =>
        ((qloopQ R Z Z.rounds (Z.init, R.init)).bind fun c =>
          ((T.map c.2).frame K).bind fun u => SubInstrument.pure (c.1, u)).bind fun c =>
            discardRight.bind fun _ => discardRight.bind fun _ => SubInstrument.pure c.1 := by
    simp only [qviewQ, SubInstrument.bind_assoc, SubInstrument.pure_bind,
      frame_bind_discardRight, T.total_bind]
  have hN : qviewQ N Z = (appendBasis R.initReg).bind fun _ =>
      (appendBasis Z.initReg).bind fun _ =>
        (((T.map R.init).frame K).bind fun u => qloopQ N Z Z.rounds (Z.init, u)).bind fun c =>
            discardRight.bind fun _ => discardRight.bind fun _ => SubInstrument.pure c.1 := by
    have hi := congrArg (fun X => SubInstrument.bind X fun u =>
      (appendBasis Z.initReg).bind fun _ =>
        (qloopQ N Z Z.rounds (Z.init, u)).bind fun c =>
          (discardRight : SubInstrument ((Fin d × C) × K) (Fin d × C) K).bind fun _ =>
            (discardRight : SubInstrument (Fin d × C) (Fin d) C).bind fun _ =>
              SubInstrument.pure c.1) h.init
    simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind] at hi
    simp only [qviewQ, SubInstrument.bind_assoc, appendBasis_bind_frame_comm]
    exact hi.symm
  rw [hR, hN]
  refine (sidist_le_sidistOn_univ _ _).trans ?_
  refine (sidistOn_bind_left_of_support _ _ _ (mapsSupp_appendBasis R.initReg _)).trans
    (iSup₂_le fun _ _ => ?_)
  refine (sidistOn_bind_left_of_support _ _ _ (mapsSupp_appendBasis Z.initReg _)).trans
    (iSup₂_le fun _ _ => ?_)
  refine (sidistOn_bind_right _ _ _ _).trans ?_
  refine (sidistOn_mono ?_ _ _).trans (h.sidistOn_qloopQ_le Z _ _)
  rintro x ⟨⟨-, hx⟩, -⟩
  change x.1.2 ∈ Inv R.init
  rw [hx]
  exact h.init_mem

/-- **Soundness.** The judgement gives realization against every environment with a quantum
memory, at the potential of the initial state. -/
theorem realizesQB (h : QStepSim R N T Inv V) :
    QRealizesQB R N fun _ _ _ _ _ => V R.init := fun _ _ _ _ Z =>
  (qdistDiamond_toQComp_le (fun _ : Unit => qviewQ R Z) (fun _ => qviewQ N Z)).trans
    (iSup_le fun _ => h.sidist_qviewQ_le Z)

/-- **Exact judgement.** Equal initial preparations and equal squares at every state and event
give the judgement with the full invariant and the zero potential. -/
theorem of_eq (hinit : (appendBasis R.initReg : SubInstrument (Fin d) (Fin d × H) Unit).bind
      (fun _ => T.map R.init) = (appendBasis N.initReg).bind fun _ => SubInstrument.pure N.init)
    (hstep : ∀ t e, ((R.step t e).bind fun p =>
      (T.map p.1).bind fun u => SubInstrument.pure (u, p.2)) = (T.map t).bind fun u => N.step u e) :
    QStepSim R N T (fun _ => Set.univ) fun _ => 0 where
  init := hinit
  init_mem := trivial
  preserves _ _ _ _ _ _ _ _ := ⟨trivial, trivial⟩
  step t e := by
    simp [hstep t e, sidistOn_self]

/-- **Reflexivity.** -/
theorem refl (R : QSys H τ E O d) :
    QStepSim R R (QIntertwiner.ofFun H d id) (fun _ => Set.univ) fun _ => 0 where
  init := rfl
  init_mem := trivial
  preserves := by
    -- leaf L8: `QSys.Preserves` at the full invariant
    tauto
  step t e := by
    simp [QIntertwiner.ofFun, sidistOn_self]

/-- **State maps.** A map of states that commutes with the steps (the hypothesis of
`qloopQ_stepMap`) is a judgement at potential `0`. -/
theorem of_stepMap {S₁ : QSys H τ E O d} {S₂ : QSys H γ E O d} {f : τ → γ}
    (hinit : f S₁.init = S₂.init) (hreg : S₁.initReg = S₂.initReg)
    (hf : ∀ t e, (S₁.step t e).bind (fun p => SubInstrument.pure (f p.1, p.2)) =
      S₂.step (f t) e) :
    QStepSim S₁ S₂ (QIntertwiner.ofFun H d f) (fun _ => Set.univ) fun _ => 0 where
  init := by
    -- leaf L9: `hinit`, `hreg`
    simp [QIntertwiner.ofFun, hinit, hreg]
  init_mem := trivial
  preserves := by
    tauto
  step t e := by
    simp [QIntertwiner.ofFun, hf, sidistOn_self]

/-- **Potentials.** The hypothesis of `QRealizesSimQ.of_potential` is a judgement along the
identity intertwiner. -/
theorem of_potential (R I : QSys H τ E O d) (V : τ → ℝ≥0∞)
    (hinit : R.init = I.init) (hreg : R.initReg = I.initReg)
    (hV : ∀ t e, sidist (R.step t e) (I.step t e) +
      ⨆ (p : τ × O) (_ : (I.step t e).branch p ≠ 0), V p.1 ≤ V t) :
    QStepSim I R (QIntertwiner.ofFun H d id) (fun _ => Set.univ) V where
  init := by
    simp [QIntertwiner.ofFun, hinit, hreg]
  init_mem := trivial
  preserves := by
    tauto
  step t e := by
    refine le_trans ?_ (hV t e)
    simp only [QIntertwiner.ofFun, id, SubInstrument.pure_bind, Prod.mk.eta,
      SubInstrument.bind_pure]
    gcongr
    exact (sidistOn_le_sidist _ _ _).trans_eq (sidist_comm _ _)

/-- **Sequential composition** with an exact judgement on the right. For two graded
judgements the bounds add at the level of `QRealizesQB.trans`. -/
theorem trans {P : QSys C' γ' E O d} {T₂ : QIntertwiner C C' γ γ' d}
    (h₁ : QStepSim R N T Inv V) (h₂ : QStepSim N P T₂ (fun _ => Set.univ) fun _ => 0) :
    QStepSim R P (T.comp T₂) Inv V where
  init := by
    have h := congrArg (fun X => SubInstrument.bind X T₂.map) h₁.init
    simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind] at h
    exact h.trans h₂.init
  init_mem := h₁.init_mem
  preserves := h₁.preserves
  step t e := by
    refine le_trans ?_ (h₁.step t e)
    gcongr
    refine (sidistOn_triangle _ _ (((T.map t).bind fun u => N.step u e).bind fun q =>
      (T₂.map q.1).bind fun w => SubInstrument.pure (w, q.2)) _).trans ?_
    have h0 : ∀ u, sidistOn Set.univ ((N.step u e).bind fun q =>
        (T₂.map q.1).bind fun w => SubInstrument.pure (w, q.2))
        ((T₂.map u).bind fun w => P.step w e) = 0 := fun u => by
      have := h₂.step u e
      simp only [Set.preimage_univ] at this
      exact le_antisymm (le_trans le_self_add this) bot_le
    have h1 : sidistOn (Prod.snd ⁻¹' Inv t)
        (((T.map t).bind fun u => N.step u e).bind fun q =>
          (T₂.map q.1).bind fun w => SubInstrument.pure (w, q.2))
        ((QIntertwiner.comp T T₂).map t |>.bind fun u => P.step u e) = 0 := by
      refine le_antisymm ?_ bot_le
      simp only [QIntertwiner.comp, SubInstrument.bind_assoc]
      refine (sidistOn_le_sidist _ _ _).trans ((sidist_bind_left _ _ _).trans ?_)
      exact iSup_le fun u => (sidist_le_sidistOn_univ _ _).trans (h0 u).le
    rw [h1, add_zero]
    have h2 := sidistOn_bind_right (Prod.snd ⁻¹' Inv t)
      ((R.step t e).bind fun p => (T.map p.1).bind fun u => SubInstrument.pure (u, p.2))
      ((T.map t).bind fun u => N.step u e)
      (fun q => (T₂.map q.1).bind fun w => SubInstrument.pure (w, q.2))
    simp only [QIntertwiner.comp, SubInstrument.bind_assoc, SubInstrument.pure_bind] at h2 ⊢
    exact h2

omit [DecidableEq H] [DecidableEq H'] in
/-- Unfolding lemma: a left event of the parallel composition. -/
theorem _root_.CatCrypt.Quantum.ReactiveUC.QSys.par_step_inl' {E' O' : Type}
    (X : QSys H τ E O d) (Y : QSys H' υ E' O' d) (c : τ × υ) (e : E) :
    (X.par Y).step c (.inl e) = (placeLeft H H' (X.step c.1 e)).bind fun q =>
      SubInstrument.pure ((q.1, c.2), Sum.inl q.2) := rfl

omit [DecidableEq H] [DecidableEq H'] in
/-- Unfolding lemma: a right event of the parallel composition. -/
theorem _root_.CatCrypt.Quantum.ReactiveUC.QSys.par_step_inr' {E' O' : Type}
    (X : QSys H τ E O d) (Y : QSys H' υ E' O' d) (c : τ × υ) (e : E') :
    (X.par Y).step c (.inr e) = (placeRight H H' (Y.step c.2 e)).bind fun q =>
      SubInstrument.pure ((c.1, q.1), Sum.inr q.2) := rfl

/-- **Frame.** A judgement holds beside any system `Y` on the right, with the same
potential. -/
theorem par_right {E' O' : Type} (h : QStepSim R N T Inv V) (Y : QSys H' υ E' O' d) :
    QStepSim (R.par Y) (N.par Y) (T.frameR H' υ) (fun c => {x | x.1 ∈ Inv c.1})
      fun c => V c.1 where
  init := by
    have hi := congrArg (fun X => SubInstrument.bind X fun u =>
      (appendBasis Y.initReg).bind fun _ =>
        (isoOp (Equiv.prodAssoc (Fin d) C H')).bind fun _ => SubInstrument.pure (u, Y.init))
      h.init
    simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind] at hi
    simp only [QSys.par, QIntertwiner.frameR, appendBasis_pair, SubInstrument.bind_assoc,
      isoOp_bind_isoOp, Equiv.self_trans_symm, QIntertwiner.isoOp_refl',
      SubInstrument.pure_bind, appendBasis_bind_frame_comm]
    exact hi
  init_mem := h.init_mem
  preserves t e := by
    cases e with
    | inl e =>
      exact mapsSupp_bind (((h.preserves t.1 e).frame H').relabel (Equiv.prodAssoc (Fin d) H H'))
        fun q => mapsSupp_pure_of fun x hx => hx
    | inr e =>
      exact mapsSupp_bind ((mapsSupp_frame_snd (Y.step t.2 e) (Inv t.1)).relabel
        (placeR (Fin d) H H')) fun q => mapsSupp_pure_of fun x hx => hx
  step t e := by
    cases e with
    | inl e =>
      have hL : (((R.par Y).step t (.inl e)).bind fun p =>
          ((T.frameR H' υ).map p.1).bind fun u => SubInstrument.pure (u, p.2)) =
          (isoOp (Equiv.prodAssoc (Fin d) H H').symm).bind fun _ =>
            ((((R.step t.1 e).bind fun q => (T.map q.1).bind fun u =>
              SubInstrument.pure (u, q.2))).frame H').bind fun r =>
                (isoOp (Equiv.prodAssoc (Fin d) C H')).bind fun _ =>
                  SubInstrument.pure ((r.1, t.2), Sum.inl r.2) := by
        simp only [QSys.par_step_inl', placeLeft, QIntertwiner.frameR,
          SubInstrument.bind_assoc, SubInstrument.pure_bind, bind_isoOp_symm,
          SubInstrument.frame_bind, SubInstrument.frame_pure]
      have hR : (((T.frameR H' υ).map t).bind fun u => (N.par Y).step u (.inl e)) =
          (isoOp (Equiv.prodAssoc (Fin d) H H').symm).bind fun _ =>
            (((T.map t.1).bind fun u => N.step u e).frame H').bind fun r =>
              (isoOp (Equiv.prodAssoc (Fin d) C H')).bind fun _ =>
                SubInstrument.pure ((r.1, t.2), Sum.inl r.2) := by
        simp only [QSys.par_step_inl', placeLeft, QIntertwiner.frameR,
          SubInstrument.bind_assoc, SubInstrument.pure_bind, isoOp_bind_relabel,
          SubInstrument.frame_bind]
      rw [hL, hR]
      refine le_trans (add_le_add ?_ ?_) (h.step t.1 e)
      · refine (sidistOn_bind_left_of_support _ _ _ (mapsSupp_isoOp _ _)).trans
          (iSup₂_le fun _ _ => ?_)
        refine (sidistOn_bind_right _ _ _ _).trans ?_
        refine le_trans (sidistOn_mono (S' := Prod.fst ⁻¹' (Prod.snd ⁻¹' Inv t.1)) ?_ _ _)
          (sidistOn_frame _ _ _ H')
        rintro ⟨⟨a, x⟩, y⟩ hx
        exact hx
      · refine iSup₂_le fun p hp => ?_
        rw [QSys.par_step_inl'] at hp
        obtain ⟨q, rfl, hq⟩ := exists_branch_ne_of_bind_pure
          (placeLeft H H' (R.step t.1 e)) (fun q => ((q.1, t.2), Sum.inl q.2)) p hp
        exact le_iSup₂_of_le q (branch_ne_of_relabel_frame _ _ _ hq) le_rfl
    | inr e =>
      have hL : (((R.par Y).step t (.inr e)).bind fun p =>
          ((T.frameR H' υ).map p.1).bind fun u => SubInstrument.pure (u, p.2)) =
          (isoOp (Equiv.prodAssoc (Fin d) H H').symm).bind fun _ =>
            ((T.map t.1).frame H').bind fun u => (envPlace C (Y.step t.2 e)).bind fun q =>
              (isoOp (Equiv.prodAssoc (Fin d) C H')).bind fun _ =>
                SubInstrument.pure ((u, q.1), Sum.inr q.2) := by
        simp only [QSys.par_step_inr', QIntertwiner.frameR,
          placeRight_eq_relabel_envPlace, SubInstrument.bind_assoc, SubInstrument.pure_bind,
          bind_isoOp_symm, T.comm_env_bind]
      have hR : (((T.frameR H' υ).map t).bind fun u => (N.par Y).step u (.inr e)) =
          (isoOp (Equiv.prodAssoc (Fin d) H H').symm).bind fun _ =>
            ((T.map t.1).frame H').bind fun u => (envPlace C (Y.step t.2 e)).bind fun q =>
              (isoOp (Equiv.prodAssoc (Fin d) C H')).bind fun _ =>
                SubInstrument.pure ((u, q.1), Sum.inr q.2) := by
        simp only [QSys.par_step_inr', QIntertwiner.frameR,
          placeRight_eq_relabel_envPlace, SubInstrument.bind_assoc, SubInstrument.pure_bind,
          isoOp_bind_relabel]
      rw [hL, hR, sidistOn_self, zero_add]
      refine iSup₂_le fun p hp => ?_
      rw [QSys.par_step_inr'] at hp
      obtain ⟨q, rfl, -⟩ := exists_branch_ne_of_bind_pure
        (placeRight H H' (Y.step t.2 e)) (fun q => ((t.1, q.1), Sum.inr q.2)) p hp
      exact le_rfl

/-- **Frame**, on the left. -/
theorem par_left {E' O' : Type} (h : QStepSim R N T Inv V) (Y : QSys H' υ E' O' d) :
    QStepSim (Y.par R) (Y.par N) (T.frameL H' υ) (fun c => {x | x.2 ∈ Inv c.2})
      fun c => V c.2 where
  init := by
    have hi := congrArg (fun X => SubInstrument.bind X fun u =>
      (appendBasis Y.initReg).bind fun _ =>
        (isoOp (placeR (Fin d) H' C)).bind fun _ => SubInstrument.pure (Y.init, u))
      h.init
    simp only [SubInstrument.bind_assoc, SubInstrument.pure_bind] at hi
    simp only [QSys.par, QIntertwiner.frameL, appendBasis_pair', SubInstrument.bind_assoc,
      isoOp_bind_isoOp, Equiv.self_trans_symm, QIntertwiner.isoOp_refl',
      SubInstrument.pure_bind, appendBasis_bind_frame_comm]
    exact hi
  init_mem := h.init_mem
  preserves t e := by
    cases e with
    | inl e =>
      exact mapsSupp_bind ((mapsSupp_frame_snd (Y.step t.1 e) (Inv t.2)).relabel
        (Equiv.prodAssoc (Fin d) H' H)) fun q => mapsSupp_pure_of fun x hx => hx
    | inr e =>
      exact mapsSupp_bind (((h.preserves t.2 e).frame H').relabel (placeR (Fin d) H' H))
        fun q => mapsSupp_pure_of fun x hx => hx
  step t e := by
    cases e with
    | inr e =>
      have hL : (((Y.par R).step t (.inr e)).bind fun p =>
          ((T.frameL H' υ).map p.1).bind fun u => SubInstrument.pure (u, p.2)) =
          (isoOp (placeR (Fin d) H' H).symm).bind fun _ =>
            ((((R.step t.2 e).bind fun q => (T.map q.1).bind fun u =>
              SubInstrument.pure (u, q.2))).frame H').bind fun r =>
                (isoOp (placeR (Fin d) H' C)).bind fun _ =>
                  SubInstrument.pure ((t.1, r.1), Sum.inr r.2) := by
        simp only [QSys.par_step_inr', placeRight, QIntertwiner.frameL,
          SubInstrument.bind_assoc, SubInstrument.pure_bind, bind_isoOp_symm,
          SubInstrument.frame_bind, SubInstrument.frame_pure]
      have hR : (((T.frameL H' υ).map t).bind fun u => (Y.par N).step u (.inr e)) =
          (isoOp (placeR (Fin d) H' H).symm).bind fun _ =>
            (((T.map t.2).bind fun u => N.step u e).frame H').bind fun r =>
              (isoOp (placeR (Fin d) H' C)).bind fun _ =>
                SubInstrument.pure ((t.1, r.1), Sum.inr r.2) := by
        simp only [QSys.par_step_inr', placeRight, QIntertwiner.frameL,
          SubInstrument.bind_assoc, SubInstrument.pure_bind, isoOp_bind_relabel,
          SubInstrument.frame_bind]
      rw [hL, hR]
      refine le_trans (add_le_add ?_ ?_) (h.step t.2 e)
      · refine (sidistOn_bind_left_of_support _ _ _ (mapsSupp_isoOp _ _)).trans
          (iSup₂_le fun _ _ => ?_)
        refine (sidistOn_bind_right _ _ _ _).trans ?_
        refine le_trans (sidistOn_mono (S' := Prod.fst ⁻¹' (Prod.snd ⁻¹' Inv t.2)) ?_ _ _)
          (sidistOn_frame _ _ _ H')
        rintro ⟨⟨a, x⟩, y⟩ hx
        exact hx
      · refine iSup₂_le fun p hp => ?_
        rw [QSys.par_step_inr'] at hp
        obtain ⟨q, rfl, hq⟩ := exists_branch_ne_of_bind_pure
          (placeRight H' H (R.step t.2 e)) (fun q => ((t.1, q.1), Sum.inr q.2)) p hp
        exact le_iSup₂_of_le q (branch_ne_of_relabel_frame _ _ _ hq) le_rfl
    | inl e =>
      have hL : (((Y.par R).step t (.inl e)).bind fun p =>
          ((T.frameL H' υ).map p.1).bind fun u => SubInstrument.pure (u, p.2)) =
          (isoOp (placeR (Fin d) H' H).symm).bind fun _ =>
            ((T.map t.2).frame H').bind fun u => (envPlace C (Y.step t.1 e)).bind fun q =>
              (isoOp (placeR (Fin d) H' C)).bind fun _ =>
                SubInstrument.pure ((q.1, u), Sum.inl q.2) := by
        simp only [QSys.par_step_inl', QIntertwiner.frameL, placeLeft_eq_relabel_envPlace,
          SubInstrument.bind_assoc, SubInstrument.pure_bind, bind_isoOp_symm, T.comm_env_bind]
      have hR : (((T.frameL H' υ).map t).bind fun u => (Y.par N).step u (.inl e)) =
          (isoOp (placeR (Fin d) H' H).symm).bind fun _ =>
            ((T.map t.2).frame H').bind fun u => (envPlace C (Y.step t.1 e)).bind fun q =>
              (isoOp (placeR (Fin d) H' C)).bind fun _ =>
                SubInstrument.pure ((q.1, u), Sum.inl q.2) := by
        simp only [QSys.par_step_inl', QIntertwiner.frameL, placeLeft_eq_relabel_envPlace,
          SubInstrument.bind_assoc, SubInstrument.pure_bind, isoOp_bind_relabel]
      rw [hL, hR, sidistOn_self, zero_add]
      refine iSup₂_le fun p hp => ?_
      rw [QSys.par_step_inl'] at hp
      obtain ⟨q, rfl, -⟩ := exists_branch_ne_of_bind_pure
        (placeLeft H' H (Y.step t.1 e)) (fun q => ((q.1, t.2), Sum.inl q.2)) p hp
      exact le_rfl

/-- **Parallel composition.** Two judgements give realization of the parallel composition at
the sum of the potentials. -/
theorem realizesQB_par {E' O' : Type} {X : QSys H τ E O d} {X' : QSys C γ E O d}
    {Y : QSys H' υ E' O' d} {Y' : QSys C' γ' E' O' d} {TX : QIntertwiner H C τ γ d}
    {TY : QIntertwiner H' C' υ γ' d} {InvX : τ → Set H} {InvY : υ → Set H'}
    {VX : τ → ℝ≥0∞} {VY : υ → ℝ≥0∞}
    (hX : QStepSim X X' TX InvX VX) (hY : QStepSim Y Y' TY InvY VY) :
    QRealizesQB (X.par Y) (X'.par Y') fun _ _ _ _ _ => VX X.init + VY Y.init :=
  QRealizesQB.trans (hX.par_right Y).realizesQB (hY.par_left X').realizesQB

end QStepSim

/-! ## Simulator attach -/

/-- Realization against environments with memory is symmetric. -/
theorem QRealizesQB.symm {R : QSys H τ E O d} {N : QSys C γ E O d} {ε : ℝ≥0∞}
    (h : QRealizesQB R N fun _ _ _ _ _ => ε) : QRealizesQB N R fun _ _ _ _ _ => ε := by
  intro K _ _ ζ Z
  have hs : cpDist (qviewQ N Z) (qviewQ R Z) = cpDist (qviewQ R Z) (qviewQ N Z) :=
    qdistDiamond_sym _ _ _ _
  rw [hs]
  exact h K ζ Z

/-- **Simulator attach.** A judgement between the real system and the ideal system with the
simulator attached gives realization behind the simulator. -/
theorem QRealizesSimQ.of_stepSim {R : QSys H τ E O d} {I : QSys H' υ EG OG d}
    {S : QSimQ M σ E O EG OG d} {T : QIntertwiner H (H' × M) τ (υ × σ) d} {Inv : τ → Set H}
    {V : τ → ℝ≥0∞} (h : QStepSim R (S.attachQ I) T Inv V) : QRealizesSimQ R I S (V R.init) :=
  (QRealizesSimQ_iff_const R I S _).mpr
    ((QRealizesSimQB_iff_attachQ R I S _).mpr h.realizesQB)

/-- **Simulator attach along a zigzag.** A system `N₁` simulated by the real system and by
`N₀`, and the ideal system with the simulator attached simulated by `N₀`, give realization
behind the simulator at the sum of the three potentials. -/
theorem QRealizesSimQ.of_zigzag {R : QSys H τ E O d} {I : QSys H' υ EG OG d}
    {S : QSimQ M σ E O EG OG d} {N₁ : QSys H₁ τ₁ E O d} {N₀ : QSys C γ E O d}
    {T₁ : QIntertwiner H₁ H τ₁ τ d} {T₂ : QIntertwiner H₁ C τ₁ γ d}
    {T₃ : QIntertwiner (H' × M) C (υ × σ) γ d}
    {Inv₁ Inv₂ : τ₁ → Set H₁} {Inv₃ : υ × σ → Set (H' × M)}
    {V₁ V₂ : τ₁ → ℝ≥0∞} {V₃ : υ × σ → ℝ≥0∞}
    (h₁ : QStepSim N₁ R T₁ Inv₁ V₁) (h₂ : QStepSim N₁ N₀ T₂ Inv₂ V₂)
    (h₃ : QStepSim (S.attachQ I) N₀ T₃ Inv₃ V₃) :
    QRealizesSimQ R I S (V₁ N₁.init + V₂ N₁.init + V₃ (I.init, S.init)) :=
  (QRealizesSimQ_iff_const R I S _).mpr
    ((QRealizesSimQB_iff_attachQ R I S _).mpr
      ((h₁.realizesQB.symm.trans h₂.realizesQB).trans h₃.realizesQB.symm))

end Judgement

/-! ## Step premises from relational judgements -/

section FromQRHL

variable {A : Type} [Fintype A] {α : Type} {n : ℕ}

/-- **Exact step from `qRHoare`.** Two subinstruments on one register, read on `Fin n`, that
are related from the quantum equality to postconditions with equal marginals are at distance
`0`. -/
theorem sidist_eq_zero_of_qRHoare (e : A ≃ Fin n) (p q : SubInstrument A A α)
    (Q : α → Proj (n * n)) (hQ : ∀ a, MarginalEq (Q a))
    (h : qRHoare (symProj n) (CPComp.toQComp (relabel e p)) (CPComp.toQComp (relabel e q)) Q) :
    sidist p q = 0 := by
  have h1 : relabel e p = relabel e q :=
    CPComp.toQComp_injective (RelationalAdequacy.eq_of_qRHoare_symProj h hQ)
  have h2 : p = q := by
    simpa [relabel_relabel, relabel_refl] using congrArg (relabel e.symm) h1
  rw [h2, sidist_self]

omit [Fintype A] in
/-- Two linear maps that agree on the positive semidefinite matrices supported on `S` agree on
every matrix supported on `S`. -/
theorem eq_of_eqOn_suppOn [Finite A] {B : Type} (f g : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (S : Set A) (h : ∀ σ : Matrix A A ℂ, σ.PosSemidef → SuppOn S σ → f σ = g σ)
    (M : Matrix A A ℂ) (hM : SuppOn S M) : f M = g M := by
  classical
  have := Fintype.ofFinite A
  set P : Matrix A A ℂ := Matrix.diagonal fun x => if x ∈ S then 1 else 0 with hPdef
  have hPh : Pᴴ = P := by
    rw [hPdef, Matrix.diagonal_conjTranspose]
    congr 1
    funext x
    by_cases hx : x ∈ S <;> simp [hx]
  have hPapp : ∀ X : Matrix A A ℂ, ∀ i j, (P * X * P) i j =
      (if i ∈ S then 1 else 0) * X i j * (if j ∈ S then 1 else 0) := by
    intro X i j
    simp [hPdef, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hsupp : ∀ X : Matrix A A ℂ, SuppOn S (P * X * P) := by
    intro X i j hij
    rw [hPapp] at hij
    by_contra hc
    apply hij
    rcases not_and_or.mp hc with hi | hj
    · simp [hi]
    · simp [hj]
  have hherm : ∀ H : Matrix A A ℂ, H.IsHermitian → f (P * H * P) = g (P * H * P) := by
    intro H hH
    obtain ⟨Pp, Nn, hPp, hNn, hdec, -⟩ := exists_posSemidef_sub_eq_traceNormH H hH
    have hp1 : (P * Pp * P).PosSemidef := by
      simpa [hPh] using hPp.conjTranspose_mul_mul_same P
    have hp2 : (P * Nn * P).PosSemidef := by
      simpa [hPh] using hNn.conjTranspose_mul_mul_same P
    rw [hdec, Matrix.mul_sub, Matrix.sub_mul, map_sub, map_sub, h _ hp1 (hsupp _),
      h _ hp2 (hsupp _)]
  have hMP : M = P * M * P := by
    ext i j
    rw [hPapp]
    by_cases hij : M i j = 0
    · simp [hij]
    · simp [(hM i j hij).1, (hM i j hij).2]
  set H₁ : Matrix A A ℂ := (1 / 2 : ℂ) • (M + Mᴴ)
  set H₂ : Matrix A A ℂ := (-Complex.I / 2) • (M - Mᴴ)
  have h₁ : H₁.IsHermitian := by
    simp only [H₁, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose]
    rw [add_comm]
    congr 1
    simp
  have h₂ : H₂.IsHermitian := by
    simp only [H₂, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose]
    rw [show (Mᴴ - M) = -(M - Mᴴ) by abel, smul_neg, ← neg_smul]
    congr 1
    simp [Complex.ext_iff]
    norm_num
  have hsplit : M = H₁ + Complex.I • H₂ := by
    simp only [H₁, H₂, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hdist : P * M * P = P * H₁ * P + Complex.I • (P * H₂ * P) := by
    conv_lhs => rw [hsplit]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hMP, hdist, map_add, map_add, map_smul, map_smul, hherm _ h₁, hherm _ h₂]

/-- **Exact step under an invariant.** A precondition over which every state supported on the
invariant couples with itself gives distance `0` relative to the invariant. -/
theorem sidistOn_eq_zero_of_qRHoare (e : A ≃ Fin n) (S : Set A) (p q : SubInstrument A A α)
    (P : Proj (n * n)) (Q : α → Proj (n * n)) (hQ : ∀ a, MarginalEq (Q a))
    (hP : ∀ ρ : Matrix (Fin n) (Fin n) ℂ, ρ.PosSemidef → SuppOn (e.symm ⁻¹' S) ρ →
      QCoupling P ρ ρ)
    (h : qRHoare P (CPComp.toQComp (relabel e p)) (CPComp.toQComp (relabel e q)) Q) :
    sidistOn S p q = 0 := by
  classical
  have hpsd : ∀ a (σ : Matrix A A ℂ), σ.PosSemidef → SuppOn S σ →
      p.branch a σ = q.branch a σ := by
    intro a σ hσ hS
    have hc := hP (σ.submatrix e.symm e.symm) (hσ.submatrix _) (fun x y hxy => by
      simpa using hS _ _ hxy)
    have h1 := RelationalWP.qRHoare_branch_eq h hQ hc a
    have h2 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M.submatrix e e) h1
    simpa [CPComp.toQComp, relabel_branch, reindexMap_apply, Matrix.submatrix_submatrix] using h2
  have hall : ∀ a (M : Matrix A A ℂ), SuppOn S M → p.branch a M = q.branch a M := fun a =>
    eq_of_eqOn_suppOn (p.branch a) (q.branch a) S (hpsd a)
  refine le_antisymm (iSup_le fun r => iSup_le fun ρ => iSup_le fun _ => iSup_le fun _ =>
    iSup_le fun hsupp => iSup_le fun ψ => ?_) bot_le
  have hbr : ∀ a, (p.frame (Fin r)).branch a ρ = (q.frame (Fin r)).branch a ρ := by
    intro a
    ext x y
    rw [DSubInstrument.branch_frame_apply, DSubInstrument.branch_frame_apply,
      MatrixMap.amplify_apply, MatrixMap.amplify_apply]
    exact congrFun (congrFun (hall a (ρ.submatrix (fun u => (u, x.2)) fun v => (v, y.2))
      fun u v huv => ⟨(hsupp (u, x.2) (v, y.2) huv).1, (hsupp (u, x.2) (v, y.2) huv).2⟩) x.1) y.1
  simp only [accept, hbr, absDiff_self, le_refl]

end FromQRHL

end CatCrypt.Quantum.ReactiveUC
