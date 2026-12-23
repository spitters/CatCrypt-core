/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Bridges.IrisBridge.QuantumPathWP

@[expose] public section

set_option autoImplicit false

/-!
# The path-wise weakest precondition for QPL in `IProp GF`

The path-wise weakest precondition of `QuantumPathWP` is stated over the
partial-state camera `PCam n`. This file states it over the global resource BI
`IProp GF` of any functor list `GF` that contains the camera (`QStGS n GF`).

A global resource `r : IResUR GF` has a partial-state component `qproj r : PCam n`,
read at the ghost name of the quantum state and equal to the unit when that name
is unallocated. The projection is a camera homomorphism, it identifies resources at
distance `k`, and it sends the singleton resource of `c` to `c`. The weakest
precondition `qwpI p Q` holds of a resource `x` when, at every step index `j` below
the current one and for every frame `f` such that `x • f` is `j`-valid and has a full
positive semidefinite unit-trace state as its component, every path of `p` with
nonzero output trace ends in a `j`-valid `x' • f` whose component is the normalised
output state and with `Q a` holding of `x'`.

The adequacy theorems are carried over through the projection: a triple on
embedded state predicates in `IProp GF` gives the same triple in `UPred (PCam n)`
(`qslTriple_of_qslTripleI`), and from there the adequacy theorems of
`QuantumPathWP` apply.

## Main definitions

* `QReg.qproj r` — the partial-state component of a global resource.
* `QReg.qwpI p Q` — the path-wise weakest precondition in `IProp GF`.
* `QReg.instWPMonadBIQPLIProp`, `QReg.instWPFrameBIQPLIProp` — the `WPMonadBI` and
  `WPFrameBI` instances at `(QPL n, IProp GF)`.
* `QReg.qslTripleI P p Q` — the triple `P ⊢ qwpI p Q`.
* `QReg.qownSt S P` — ownership in `IProp GF` of a positive semidefinite unit-trace
  state on `S` satisfying `P`.

## Main results

* `QReg.qproj_op`, `QReg.qproj_dist`, `QReg.qproj_iSingleton` — the projection is a
  homomorphism, identifies resources at distance `k`, and inverts the singleton.
* `QReg.qslTriple_of_qslTripleI` — a triple on embedded state predicates in
  `IProp GF` gives the triple on the same predicates in `UPred (PCam n)`.
* `QReg.sepTriple_denote_of_qslTripleI` — adequacy into `sepTriple` on product inputs.
* `QReg.qPartial_denote_of_qslTripleI` — on the full register, the triple with
  support assertions of projectors gives `qPartial P (denote p) Q`.
-/

namespace CatCrypt.Crypto.IrisBridge.QReg

open Iris Iris.BI Iris.CMRA
open CatCrypt.Quantum CatCrypt.Quantum.QPL CatCrypt.Quantum.SepTriple
open scoped ComplexOrder

variable {n : ℕ} {α β : Type} {GF : BundledGFunctors} [G : QStGS n GF]

/-! ## The partial-state component of a global resource -/

/-- The partial-state component of a global resource: the entry at the ghost name of
the quantum state, and the unit when that name is unallocated. -/
def qproj (r : IResUR GF) : PCam n :=
  match (r G.qst_elem.τ).car G.qst_name with
  | none => PCam.unit
  | some v => G.qst_elem.unbundle (IProp.foldi v)

/-- The projection of a resource with an allocated quantum-state name is the unbundled
value at that name. -/
theorem qproj_of_some {r : IResUR GF} {v : GF.api G.qst_elem.τ (IPre GF)}
    (h : (r G.qst_elem.τ).car G.qst_name = some v) :
    qproj (G := G) r = G.qst_elem.unbundle (IProp.foldi v) := by
  unfold qproj
  rw [h]

/-- The projection is a camera homomorphism: it sends composition to composition. -/
theorem qproj_op (r s : IResUR GF) :
    qproj (G := G) (r • s) = qproj (G := G) r • qproj (G := G) s := by
  have h : ((r • s) G.qst_elem.τ).car G.qst_name =
      (r G.qst_elem.τ).car G.qst_name • (s G.qst_elem.τ).car G.qst_name :=
    iResUR_op_eval r s
  unfold qproj
  rw [h]
  generalize (r G.qst_elem.τ).car G.qst_name = u
  generalize (s G.qst_elem.τ).car G.qst_name = v
  cases u <;> cases v
  · exact (PCam.unit_op _).symm
  · exact (PCam.unit_op _).symm
  · exact (PCam.op_unit _).symm
  · rename_i u v
    show G.qst_elem.unbundle (IProp.foldi (CMRA.op u v)) = _
    rw [IProp.foldi_op, unbundle_op]

/-- Resources at distance `k` have the same projection. -/
theorem qproj_dist {k : ℕ} {r s : IResUR GF} (h : r ≡{k}≡ s) : qproj (G := G) r = qproj s := by
  have h1 : (r G.qst_elem.τ).car G.qst_name ≡{k}≡ (s G.qst_elem.τ).car G.qst_name := h _ _
  unfold qproj
  generalize (r G.qst_elem.τ).car G.qst_name = u at h1 ⊢
  generalize (s G.qst_elem.τ).car G.qst_name = v at h1 ⊢
  match u, v, h1 with
  | none, none, _ => rfl
  | some _, some _, h1 => exact ElemG.unbundle_foldi_ne.ne h1

/-- The projection of the singleton resource of `c` is `c`. -/
theorem qproj_iSingleton (c : PCam n) :
    qproj (G := G) (iSingleton (constOF (PCam n)) G.qst_name c) = c := by
  have h : ((iSingleton (constOF (PCam n)) G.qst_name c) G.qst_elem.τ).car G.qst_name =
      some (IProp.unfoldi (G.qst_elem.bundle c)) := by
    simp [iSingleton, GenMap.singleton_map_in]
  rw [qproj_of_some h, IProp.foldi_unfoldi, ElemG.unbundle_bundle]

/-! ## The weakest precondition -/

/-- The path-wise weakest precondition of a QPL program in `IProp GF`. -/
def qwpI (p : QPL n α) (Q : α → IProp GF) : IProp GF where
  holds k x := ∀ j, j ≤ k → ∀ (f : IResUR GF) (M : FMat n), ✓{j} (x.val • f) →
    IsFull (qproj (G := G) (x.val • f)) M →
    ∀ a σ, pathOuts p M a σ → σ.trace ≠ 0 →
      ∃ x' : IResUR GF, ∃ hx : ✓{j} (x' • f),
        IsFull (qproj (G := G) (x' • f)) (σ.trace⁻¹ • σ) ∧
          (Q a).holds j ⟨x', CMRA.validN_op_left hx⟩
  mono {k₁ k₂ x₁ x₂} H hinc hk := by
    obtain ⟨m, hm⟩ := hinc
    intro j hj f M hv hfull a σ hout htr
    have hd : x₂.val • f ≡{j}≡ x₁.val • (m • f) :=
      ((hm.le hj).op_l).trans (OFE.Dist.of_eq CMRA.assoc.symm)
    rw [qproj_dist hd] at hfull
    obtain ⟨x', hx, hF, hQ⟩ :=
      H j (hj.trans hk) (m • f) M (CMRA.validN_ne hd hv) hfull a σ hout htr
    rw [CMRA.assoc] at hx hF
    exact ⟨x' • m, hx, hF, (Q a).mono hQ ⟨m, .rfl⟩ le_rfl⟩

/-- The weakest precondition of `ret a` is implied by the postcondition at `a`. -/
theorem qwpI_pure (a : α) (Q : α → IProp GF) : Q a ⊢ qwpI (G := G) (XQPL.ret a) Q := by
  intro k x hQ j hj f M hv hfull b σ hout _
  obtain ⟨rfl, rfl⟩ := hout
  rw [hfull.trace_eq_one, inv_one, one_smul]
  exact ⟨x.val, hv, hfull, (Q b).mono hQ (CMRA.incN_refl _) hj⟩

/-- The weakest precondition of a bind is implied by the nested weakest precondition. -/
theorem qwpI_bind (m : QPL n α) (f : α → QPL n β) (Q : β → IProp GF) :
    qwpI (G := G) m (fun a => qwpI (f a) Q) ⊢ qwpI (m.bind f) Q := by
  intro k x H j hj g M hv hfull b σ hout htr
  obtain ⟨a, τ, h1, h2⟩ := (pathOuts_bind m f M b σ).1 hout
  have hτ : τ.trace ≠ 0 := by
    intro h0
    have hτ0 : τ = 0 :=
      ((pathOuts_posSemidef m hfull.posSemidef h1).trace_eq_zero_iff).1 h0
    subst hτ0
    exact htr (by rw [pathOuts_zero (f a) h2, Matrix.trace_zero])
  obtain ⟨x', hx', hF', H'⟩ := H j hj g M hv hfull a τ h1 hτ
  have h2' := pathOuts_smul (f a) τ.trace⁻¹ h2
  have htr' : (τ.trace⁻¹ • σ).trace ≠ 0 := by
    rw [Matrix.trace_smul, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hτ) htr
  obtain ⟨x'', hx'', hF'', HQ⟩ := H' j le_rfl g _ hx' hF' b _ h2' htr'
  refine ⟨x'', hx'', ?_, HQ⟩
  have hs : (τ.trace⁻¹ • σ).trace⁻¹ • τ.trace⁻¹ • σ = σ.trace⁻¹ • σ := by
    rw [Matrix.trace_smul, smul_eq_mul, smul_smul, mul_inv, inv_inv]
    congr 1
    field_simp
  rwa [hs] at hF''

/-- `qwpI` is monotone in the postcondition. -/
theorem qwpI_mono (m : QPL n α) {Q Q' : α → IProp GF} (h : ∀ a, Q a ⊢ Q' a) :
    qwpI (G := G) m Q ⊢ qwpI m Q' := by
  intro k x H j hj f M hv hfull a σ hout htr
  obtain ⟨x', hx', hF, hQ⟩ := H j hj f M hv hfull a σ hout htr
  exact ⟨x', hx', hF, h a j _ hQ⟩

/-- `qwpI` satisfies the frame rule for the separating conjunction. -/
theorem qwpI_frame (c : QPL n α) (Q : α → IProp GF) (R : IProp GF) :
    qwpI (G := G) c Q ∗ R ⊢ qwpI c (fun a => iprop(Q a ∗ R)) := by
  rintro k x ⟨x₁, x₂, Hx, H₁, H₂⟩ j hj f M hv hfull a σ hout htr
  have hd : x.val • f ≡{j}≡ x₁ • (x₂ • f) :=
    ((Hx.le hj).op_l).trans (OFE.Dist.of_eq CMRA.assoc.symm)
  rw [qproj_dist hd] at hfull
  obtain ⟨x', hx, hF, hQ⟩ :=
    H₁ j hj (x₂ • f) M (CMRA.validN_ne hd hv) hfull a σ hout htr
  rw [CMRA.assoc] at hx hF
  exact ⟨x' • x₂, hx, hF, x', x₂, .rfl, hQ, R.mono H₂ (CMRA.incN_refl _) hj⟩

/-- The path-wise weakest precondition in `IProp GF` as a `WPMonadBI` instance. -/
instance instWPMonadBIQPLIProp : WPMonadBI (QPL n) (IProp GF) where
  wp p := fun Q => qwpI (G := G) p Q
  wp_pure a Q := qwpI_pure a Q
  wp_bind m f Q := qwpI_bind m f Q
  wp_mono m _ _ h := qwpI_mono m h

/-- The frame rule of the path-wise weakest precondition in `IProp GF`. -/
instance instWPFrameBIQPLIProp : WPFrameBI (QPL n) (IProp GF) where
  wp_frame c Q R := qwpI_frame c Q R

/-- The quantum separation-logic triple in `IProp GF`: `P ⊢ qwpI p Q`. -/
abbrev qslTripleI (P : IProp GF) (p : QPL n α) (Q : α → IProp GF) : Prop :=
  TripleBI P p Q

/-- A separation-logic triple in `IProp GF` holds iff its precondition entails `qwpI`. -/
theorem qslTripleI_iff (P : IProp GF) (p : QPL n α) (Q : α → IProp GF) :
    qslTripleI P p Q ↔ (P ⊢ qwpI (G := G) p Q) := Iff.rfl

/-! ## Ownership of partial states in `IProp GF` -/

/-- Ownership in `IProp GF` of a positive semidefinite unit-trace state on `S`
satisfying `P`. -/
def qownSt (S : Finset (Fin n)) (P : QSt S → Prop) : IProp GF :=
  iprop(∃ ρ : QSt S, ∃ hρ : ρ.trace = 1,
    ⌜ρ.PosSemidef ∧ P ρ⌝ ∧ qown (GF := GF) ⟨S, ρ, hρ⟩)

/-- `qownSt S P` holds at a global resource that includes the singleton of a positive
semidefinite unit-trace state on `S` satisfying `P`. -/
theorem qownSt_holds (S : Finset (Fin n)) (P : QSt S → Prop) (k : ℕ)
    (x : ValidAt (IResUR GF) k) :
    (qownSt (G := G) S P).holds k x ↔
      ∃ ρ hρ, (ρ.PosSemidef ∧ P ρ) ∧
        iSingleton (constOF (PCam n)) G.qst_name (PCam.ok ⟨S, ρ, hρ⟩) ≼{k} x.1 := by
  constructor
  · rintro ⟨_, ⟨ρ, rfl⟩, _, ⟨hρ, rfl⟩, hP, hown⟩
    exact ⟨ρ, hρ, hP, hown⟩
  · rintro ⟨ρ, hρ, hP, hown⟩
    exact ⟨_, ⟨ρ, rfl⟩, _, ⟨hρ, rfl⟩, hP, hown⟩

/-! ## Adequacy through the partial-state component -/

/-- **Transfer to the partial-state camera.** A triple on embedded state predicates in
`IProp GF` gives the triple on the same predicates in `UPred (PCam n)`: a run from a
partial-state resource is replayed from its singleton global resource, and the
output global resource is read back through `qproj`. -/
theorem qslTriple_of_qslTripleI {S : Finset (Fin n)} {A : QSt S → Prop} {p : QPL n α}
    {B : α → QSt S → Prop}
    (h : qslTripleI (qownSt (G := G) S A) p (fun a => qownSt (G := G) S (B a))) :
    qslTriple (ownSt S A) p (fun a => ownSt S (B a)) := by
  intro k x hpre f M hfull a σ hout htr
  rw [ownSt_holds] at hpre
  obtain ⟨ρ, hρ1, hA, z, hz⟩ := hpre
  have hz' : x.val = PCam.ok ⟨S, ρ, hρ1⟩ • z := hz
  let sg : PCam n → IResUR GF := iSingleton (constOF (PCam n)) G.qst_name
  have hsg : ∀ c d : PCam n, sg c • sg d = sg (c • d) := fun c d =>
    iSingleton_op (F := constOF (PCam n)) (γ := G.qst_name) c d
  have hv : ✓{k} (sg x.val • sg f) := by
    rw [hsg]
    refine validN_iSingleton.2 ?_
    obtain ⟨q, hq, _⟩ := hfull
    rw [hq]
    exact trivial
  have hX : ✓{k} sg x.val := CMRA.validN_op_left hv
  have hpreI : (qownSt (G := G) S A).holds k ⟨sg x.val, hX⟩ := by
    rw [qownSt_holds]
    refine ⟨ρ, hρ1, hA, sg z, OFE.Dist.of_eq ?_⟩
    show sg x.val = sg _ • sg z
    rw [hsg, hz']
  have hfullI : IsFull (qproj (G := G) (sg x.val • sg f)) M := by
    rw [hsg, qproj_iSingleton]
    exact hfull
  obtain ⟨X', hX', hF, hQ⟩ := h k ⟨sg x.val, hX⟩ hpreI k le_rfl (sg f) M hv hfullI a σ hout htr
  rw [qownSt_holds] at hQ
  obtain ⟨ρ', hρ'1, hB, m, hm⟩ := hQ
  rw [qproj_op, qproj_iSingleton] at hF
  have hpx : qproj (G := G) X' = PCam.ok ⟨S, ρ', hρ'1⟩ • qproj m := by
    rw [qproj_dist hm, qproj_op, qproj_iSingleton]
  refine ⟨qproj X', hF.validN_left, hF, ?_⟩
  rw [ownSt_holds]
  exact ⟨ρ', hρ'1, hB, qproj m, hpx⟩

/-- **Adequacy into `sepTriple`** for the triple in `IProp GF`. A triple on embedded
state predicates on `S` gives, for every complementary register set `T` and frame
predicate `R`, the `sepTriple` of `denote p` on product inputs, at every postcondition
closed under zero, addition and nonnegative scaling that contains the framed embedded
postcondition. -/
theorem sepTriple_denote_of_qslTripleI {S T : Finset (Fin n)} (hST : Disjoint S T)
    (hU : S ∪ T = Finset.univ) {A : QSt S → Prop} {p : QPL n α} {B : α → QSt S → Prop}
    (R : QSt T → Prop)
    (h : qslTripleI (qownSt (G := G) S A) p (fun a => qownSt (G := G) S (B a)))
    {Bf : α → FMat n → Prop} (hBf : ∀ a, ConeClosed (Bf a))
    (hsub : ∀ a M, liftU (sepU (unitTr (B a)) (unitTr R)) M → Bf a M) :
    sepTriple (liftU (sepU (unitTr A) (unitTr R))) p.denote Bf :=
  sepTriple_denote_of_qslTriple hST hU R (qslTriple_of_qslTripleI h) hBf hsub

/-- **Partial correctness from the triple in `IProp GF`.** On the full register, a
triple whose pre- and postconditions are the support assertions of projector-valued
effects `P` and `Q a` gives the partial-correctness triple `qPartial P (denote p) Q`. -/
theorem qPartial_denote_of_qslTripleI [Fintype α] (P : QHL.Effect (2 ^ n))
    (hP : P.val * P.val = P.val) (Q : α → QHL.Effect (2 ^ n))
    (hQ : ∀ a, (Q a).val * (Q a).val = (Q a).val) (p : QPL n α)
    (h : qslTripleI (qownSt (G := G) Finset.univ (ofFull fun M => P.val * M = M)) p
      (fun a => qownSt (G := G) Finset.univ (ofFull fun σ => (Q a).val * σ = σ))) :
    QHLTotal.qPartial P p.denote Q :=
  qPartial_denote_of_qslTriple P hP Q hQ p (qslTriple_of_qslTripleI h)

end CatCrypt.Crypto.IrisBridge.QReg
