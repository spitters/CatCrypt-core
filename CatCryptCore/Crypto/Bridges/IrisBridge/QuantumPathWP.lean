/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Bridges.IrisBridge.QuantumRegBI
public import CatCryptCore.Crypto.Bridges.IrisBridge.WPMonadBI
public import CatCryptCore.Quantum.QPL
public import CatCryptCore.Quantum.SepTriple
public import CatCryptCore.Quantum.QHLTotal

@[expose] public section

set_option autoImplicit false

/-!
# A path-wise weakest precondition for QPL over the partial-state BI

A QPL program on `n` qubits is read path by path: a gate maps the current
(unnormalised) state by its unitary branch, a measurement of qubit `i` continues
separately on the two projected states, and `bind` substitutes at the leaves. The
relation `pathOuts p ρ a σ` says that some path of `p` started in `ρ` ends with
outcome `a` in state `σ`. Along a path the state is a single matrix, so the
weakest precondition needs no sum over intermediate outcomes, and the bind law
holds for every postcondition.

The weakest precondition `qwp p Q` is a predicate on resources of the partial-state
camera `PCam n`. It holds of a resource `x` when, for every frame `f` such that
`x • f` is a positive semidefinite unit-trace state on all `n` qubits, every path
of `p` from that state with nonzero output trace ends, after normalisation, in a
state `x' • f` with the same frame and `Q a` holding of `x'`.

## Main definitions

* `QReg.pathOuts p ρ a σ` — the path relation of a QPL program.
* `QReg.IsFull r M` — the resource `r` is the positive semidefinite state `M` on all qubits.
* `QReg.qwpOf R Q` — the path-wise weakest precondition over a path relation `R`.
* `QReg.qwp p Q` — the path-wise weakest precondition `qwpOf (pathOuts p) Q`.
* `QReg.instWPMonadBIQPL`, `QReg.instWPFrameBIQPL` — the `WPMonadBI` and `WPFrameBI`
  instances at `(QPL n, UPred (PCam n))`.
* `QReg.qslTriple P p Q` — the triple `P ⊢ qwp p Q`.
* `QReg.pathTripleOf A R B`, `QReg.pathTriple A p B` — the normalised path triple over
  full-register matrices, over a path relation and for a QPL program.
* `QReg.liftU P` — a predicate on a register set read on full-register matrices.
* `QReg.SumClosed`, `QReg.ConeClosed` — state predicates closed under zero and
  addition, and in addition under nonnegative scaling.

## Main results

* `QReg.pathOuts_bind` — the paths of `p.bind f` are the paths of `p` followed by
  the paths of `f a`.
* `QReg.qwpOf_bind` — sequencing for path relations whose paths factor through two
  stages.
* `QReg.ownSt_entails_qwpOf_iff_frame_pathTripleOf` — the characterisation below over an
  arbitrary path relation.
* `QReg.qslTriple_embed_iff_frame_pathTriple` — on embedded state predicates the
  triple holds exactly when, for every complementary register set `T` and frame
  predicate `R` on `T`, the path triple holds on product inputs `ρ ⊗ τ`.
* `QReg.sepTriple_qbind` — the sequencing rule of `sepTriple` for postconditions
  closed under zero and addition.
* `QReg.sepTriple_denote_of_pathTriple` — a path triple gives the `sepTriple` of
  `denote p` at postconditions closed under zero, addition and nonnegative scaling.
* `QReg.sepTriple_denote_of_qslTriple` — adequacy: a triple on embedded state
  predicates gives the `sepTriple` of `denote p` on product inputs, at every such
  postcondition containing the framed embedded postcondition.
* `QReg.sepTriple_supp_iff_qPartial` — for projector-valued effects, the state
  triple with support assertions is the partial-correctness triple `qPartial`.
* `QReg.qPartial_denote_of_qslTriple` — on the full register, the triple with
  support assertions of projectors gives `qPartial P (denote p) Q`.
-/

namespace CatCrypt.Crypto.IrisBridge.QReg

open Iris Iris.BI Iris.CMRA
open CatCrypt.Quantum CatCrypt.Quantum.QPL CatCrypt.Quantum.SepTriple
open Matrix
open scoped ComplexOrder

variable {n : ℕ} {α β : Type}

/-- Matrices on the full register of `n` qubits. -/
abbrev FMat (n : ℕ) : Type := Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ

/-- QPL is a monad: `pure` is `ret` and `bind` substitutes at the leaves. -/
instance instMonadQPL : Monad (QPL n) where
  pure := XQPL.ret
  bind := XQPL.bind

/-! ## Paths -/

/-- `pathOuts p ρ a σ`: some path of `p` started in `ρ` ends with outcome `a` in the
unnormalised state `σ`. -/
def pathOuts : QPL n α → FMat n → α → FMat n → Prop
  | .ret a, ρ, b, σ => b = a ∧ σ = ρ
  | .gate g k, ρ, b, σ => pathOuts k ((GateUnitarity.denoteGateU g).branch () ρ) b σ
  | .meas i kt kf, ρ, b, σ =>
      pathOuts kt ((QPL.measQubit i).branch true ρ) b σ ∨
        pathOuts kf ((QPL.measQubit i).branch false ρ) b σ
  | .fail, _, _, _ => False

/-- A path of `p.bind f` is a path of `p` followed by a path of the continuation. -/
theorem pathOuts_bind : ∀ (p : QPL n α) (f : α → QPL n β) (ρ : FMat n) (b : β) (σ : FMat n),
    pathOuts (p.bind f) ρ b σ ↔ ∃ a τ, pathOuts p ρ a τ ∧ pathOuts (f a) τ b σ
  | .ret a, f, ρ, b, σ => by
    simp only [XQPL.bind, pathOuts]
    constructor
    · exact fun h => ⟨a, ρ, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨a', τ, ⟨rfl, rfl⟩, h⟩
      exact h
  | .gate g k, f, ρ, b, σ => by
    simp only [XQPL.bind, pathOuts]
    exact pathOuts_bind k f _ b σ
  | .meas i kt kf, f, ρ, b, σ => by
    simp only [XQPL.bind, pathOuts]
    rw [pathOuts_bind kt f, pathOuts_bind kf f]
    constructor
    · rintro (⟨a, τ, h1, h2⟩ | ⟨a, τ, h1, h2⟩)
      · exact ⟨a, τ, Or.inl h1, h2⟩
      · exact ⟨a, τ, Or.inr h1, h2⟩
    · rintro ⟨a, τ, (h1 | h1), h2⟩
      · exact Or.inl ⟨a, τ, h1, h2⟩
      · exact Or.inr ⟨a, τ, h1, h2⟩
  | .fail, f, ρ, b, σ => by
    simp only [XQPL.bind, pathOuts]
    constructor
    · exact False.elim
    · rintro ⟨a, τ, h, _⟩
      exact h

/-- Paths are linear in the input. -/
theorem pathOuts_smul : ∀ (p : QPL n α) (c : ℂ) {ρ : FMat n} {a : α} {σ : FMat n},
    pathOuts p ρ a σ → pathOuts p (c • ρ) a (c • σ)
  | .ret _, c, ρ, a, σ, h => by
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | .gate g k, c, ρ, a, σ, h => by
    simp only [pathOuts, map_smul] at h ⊢
    exact pathOuts_smul k c h
  | .meas i kt kf, c, ρ, a, σ, h => by
    simp only [pathOuts, map_smul] at h ⊢
    rcases h with h | h
    · exact Or.inl (pathOuts_smul kt c h)
    · exact Or.inr (pathOuts_smul kf c h)
  | .fail, _, _, _, _, h => h.elim

/-- The paths from the zero state end in the zero state. -/
theorem pathOuts_zero : ∀ (p : QPL n α) {a : α} {σ : FMat n},
    pathOuts p 0 a σ → σ = 0
  | .ret _, a, σ, h => h.2
  | .gate g k, a, σ, h => by
    simp only [pathOuts, map_zero] at h
    exact pathOuts_zero k h
  | .meas i kt kf, a, σ, h => by
    simp only [pathOuts, map_zero] at h
    rcases h with h | h
    · exact pathOuts_zero kt h
    · exact pathOuts_zero kf h
  | .fail, _, _, h => h.elim

/-- Paths preserve positive semidefiniteness. -/
theorem pathOuts_posSemidef : ∀ (p : QPL n α) {ρ : FMat n} {a : α} {σ : FMat n},
    ρ.PosSemidef → pathOuts p ρ a σ → σ.PosSemidef
  | .ret _, ρ, a, σ, hρ, h => h.2 ▸ hρ
  | .gate g k, ρ, a, σ, hρ, h =>
    pathOuts_posSemidef k ((GateUnitarity.denoteGateU g).branch_psd () ρ hρ) h
  | .meas i kt kf, ρ, a, σ, hρ, h => by
    rcases h with h | h
    · exact pathOuts_posSemidef kt ((QPL.measQubit i).branch_psd true ρ hρ) h
    · exact pathOuts_posSemidef kf ((QPL.measQubit i).branch_psd false ρ hρ) h
  | .fail, _, _, _, _, h => h.elim

/-! ## Full-register resources -/

/-- The cylinder extension of a full-register matrix. -/
def fullC (M : FMat n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  cyl Finset.univ ((univStEquiv n).symm M)

/-- `IsFull r M`: the resource `r` is a partial state on all `n` qubits whose matrix
is the positive semidefinite matrix `M`. -/
def IsFull (r : PCam n) (M : FMat n) : Prop :=
  ∃ p : PSt n, r = PCam.ok p ∧ p.dom = Finset.univ ∧ p.c = fullC M ∧ M.PosSemidef

/-- The trace is preserved by the equivalence between full-register states and matrices. -/
theorem trace_univStEquiv_symm (M : FMat n) : ((univStEquiv n).symm M).trace = M.trace := by
  simp only [univStEquiv, Matrix.reindex_symm, Matrix.reindex_apply, Matrix.trace,
    Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp (univIdx n) (fun i => M i i)

/-- A state on a register set equal to `univ` whose cylinder is that of `M` has the
trace of `M`, and is positive semidefinite exactly when `M` is. -/
theorem cyl_eq_fullC {U : Finset (Fin n)} (hU : U = Finset.univ) {τ : QSt U} {M : FMat n}
    (h : cyl U τ = fullC M) : τ.trace = M.trace ∧ (τ.PosSemidef ↔ M.PosSemidef) := by
  subst hU
  obtain rfl := cyl_injective _ h
  refine ⟨trace_univStEquiv_symm M, ?_⟩
  simp only [univStEquiv, Matrix.reindex_symm, Matrix.reindex_apply]
  exact Matrix.posSemidef_submatrix_equiv _

/-- A full state has trace one. -/
theorem IsFull.trace_eq_one {r : PCam n} {M : FMat n} (h : IsFull r M) : M.trace = 1 := by
  obtain ⟨⟨S, τ, hτ⟩, _, hS, hc, _⟩ := h
  rw [← (cyl_eq_fullC hS hc).1, hτ]

/-- A full state is positive semidefinite. -/
theorem IsFull.posSemidef {r : PCam n} {M : FMat n} (h : IsFull r M) : M.PosSemidef := by
  obtain ⟨_, _, _, _, hM⟩ := h
  exact hM

/-- If a composition equals a valid element, its left factor is valid at every step index. -/
theorem PCam.validN_of_op_eq_ok {k : ℕ} {x f : PCam n} {p : PSt n}
    (h : x • f = PCam.ok p) : ✓{k} x := by
  obtain ⟨q, _, _, rfl, _, _⟩ := PCam.op_eq_ok h
  exact trivial

/-- If a composition with a frame is full, the left factor is valid at every step index. -/
theorem IsFull.validN_left {k : ℕ} {x f : PCam n} {M : FMat n} (h : IsFull (x • f) M) :
    ✓{k} x := by
  obtain ⟨p, hp, _⟩ := h
  exact PCam.validN_of_op_eq_ok hp

/-- Associativity of the camera composition `•`, in the direction used for frames. -/
theorem PCam.dot_assoc (x y z : PCam n) : (x • y) • z = x • (y • z) :=
  (PCam.op_assoc x y z).symm

/-! ## The weakest precondition -/

/-- Normalisation is invariant under a nonzero scalar: `c • σ` and `σ` have the same
normalisation. -/
theorem trace_inv_smul_smul {d : ℕ} {c : ℂ} (hc : c ≠ 0) {σ : Matrix (Fin d) (Fin d) ℂ}
    (hσ : σ.trace ≠ 0) : (c • σ).trace⁻¹ • c • σ = σ.trace⁻¹ • σ := by
  rw [Matrix.trace_smul, smul_eq_mul, smul_smul, mul_inv]
  congr 1
  field_simp

/-- The path-wise weakest precondition over a path relation `R` in `UPred (PCam n)`:
for every frame `f` such that `x • f` is the full-register state `M`, every `R`-path from
`M` with outcome `a` and nonzero output trace ends, after normalisation, in a state
`x' • f` with `Q a` holding of `x'`. -/
def qwpOf (R : FMat n → α → FMat n → Prop) (Q : α → UPred (PCam n)) : UPred (PCam n) where
  holds k x := ∀ (f : PCam n) (M : FMat n), IsFull (x.val • f) M →
    ∀ a σ, R M a σ → σ.trace ≠ 0 →
      ∃ x' : PCam n, ∃ hx : ✓{k} x', IsFull (x' • f) (σ.trace⁻¹ • σ) ∧ (Q a).holds k ⟨x', hx⟩
  mono {k₁ k₂ x₁ x₂} H hinc hk := by
    obtain ⟨m, hm⟩ := hinc
    intro f M hfull a σ hout htr
    have hm' : x₂.val = x₁.val • m := hm
    rw [hm', PCam.dot_assoc] at hfull
    obtain ⟨x', _, hF, hQ⟩ := H (m • f) M hfull a σ hout htr
    rw [← PCam.dot_assoc] at hF
    exact ⟨x' • m, hF.validN_left, hF, (Q a).mono hQ ⟨m, rfl⟩ hk⟩

/-- The path-wise weakest precondition of a QPL program in `UPred (PCam n)`. -/
def qwp (p : QPL n α) (Q : α → UPred (PCam n)) : UPred (PCam n) :=
  qwpOf (pathOuts p) Q

/-- `pure` introduction for a path relation whose paths from `ρ` end in `ρ` with outcome
`a`. -/
theorem qwpOf_pure {R : FMat n → α → FMat n → Prop} (a : α)
    (hR : ∀ ρ b σ, R ρ b σ → b = a ∧ σ = ρ) (Q : α → UPred (PCam n)) :
    Q a ⊢ qwpOf R Q := by
  intro k x hQ f M hfull b σ hout _
  obtain ⟨rfl, rfl⟩ := hR _ _ _ hout
  rw [hfull.trace_eq_one, inv_one, one_smul]
  exact ⟨x.val, x.property, hfull, hQ⟩

/-- Sequencing for path relations: every `R`-path factors through an `Rm`-path followed
by an `Rf a`-path, `Rm` preserves positive semidefiniteness, and the paths of `Rf a` are
linear in the input. -/
theorem qwpOf_bind {Rm : FMat n → α → FMat n → Prop} {Rf : α → FMat n → β → FMat n → Prop}
    {R : FMat n → β → FMat n → Prop}
    (hR : ∀ ρ b σ, R ρ b σ → ∃ a τ, Rm ρ a τ ∧ Rf a τ b σ)
    (hpsd : ∀ ρ a τ, ρ.PosSemidef → Rm ρ a τ → τ.PosSemidef)
    (hzero : ∀ a b σ, Rf a 0 b σ → σ = 0)
    (hsmul : ∀ a (c : ℂ) ρ b σ, Rf a ρ b σ → Rf a (c • ρ) b (c • σ))
    (Q : β → UPred (PCam n)) :
    qwpOf Rm (fun a => qwpOf (Rf a) Q) ⊢ qwpOf R Q := by
  intro k x H g M hfull b σ hout htr
  obtain ⟨a, τ, h1, h2⟩ := hR M b σ hout
  have hτ : τ.trace ≠ 0 := by
    intro h0
    have hτ0 : τ = 0 := ((hpsd M a τ hfull.posSemidef h1).trace_eq_zero_iff).1 h0
    subst hτ0
    exact htr (by rw [hzero a b σ h2, Matrix.trace_zero])
  obtain ⟨x', hx', hF', H'⟩ := H g M hfull a τ h1 hτ
  have h2' := hsmul a τ.trace⁻¹ τ b σ h2
  have htr' : (τ.trace⁻¹ • σ).trace ≠ 0 := by
    rw [Matrix.trace_smul, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hτ) htr
  obtain ⟨x'', hx'', hF'', HQ⟩ := H' g _ hF' b _ h2' htr'
  refine ⟨x'', hx'', ?_, HQ⟩
  rwa [trace_inv_smul_smul (inv_ne_zero hτ) htr] at hF''

/-- `qwpOf` is monotone in the postcondition. -/
theorem qwpOf_mono (R : FMat n → α → FMat n → Prop) {Q Q' : α → UPred (PCam n)}
    (h : ∀ a, Q a ⊢ Q' a) : qwpOf R Q ⊢ qwpOf R Q' := by
  intro k x H f M hfull a σ hout htr
  obtain ⟨x', hx', hF, hQ⟩ := H f M hfull a σ hout htr
  exact ⟨x', hx', hF, h a k _ hQ⟩

/-- `qwpOf` satisfies the frame rule for the separating conjunction. -/
theorem qwpOf_frame (R' : FMat n → α → FMat n → Prop) (Q : α → UPred (PCam n))
    (R : UPred (PCam n)) : qwpOf R' Q ∗ R ⊢ qwpOf R' (fun a => iprop(Q a ∗ R)) := by
  rintro k x ⟨x₁, x₂, Hx, H₁, H₂⟩ f M hfull a σ hout htr
  have Hx' : x.val = x₁ • x₂ := Hx
  rw [Hx', PCam.dot_assoc] at hfull
  obtain ⟨x', _, hF, hQ⟩ := H₁ (x₂ • f) M hfull a σ hout htr
  rw [← PCam.dot_assoc] at hF
  exact ⟨x' • x₂, hF.validN_left, hF, x', x₂, rfl, hQ, H₂⟩

/-- The weakest precondition of `ret a` is implied by the postcondition at `a`. -/
theorem qwp_pure (a : α) (Q : α → UPred (PCam n)) : Q a ⊢ qwp (XQPL.ret a) Q :=
  qwpOf_pure a (fun _ _ _ h => h) Q

/-- The weakest precondition of a bind is implied by the nested weakest precondition. -/
theorem qwp_bind (m : QPL n α) (f : α → QPL n β) (Q : β → UPred (PCam n)) :
    qwp m (fun a => qwp (f a) Q) ⊢ qwp (m.bind f) Q :=
  qwpOf_bind (fun ρ b σ h => (pathOuts_bind m f ρ b σ).1 h)
    (fun _ _ _ hρ h => pathOuts_posSemidef m hρ h) (fun a _ _ h => pathOuts_zero (f a) h)
    (fun a c _ _ _ h => pathOuts_smul (f a) c h) Q

/-- `qwp` is monotone in the postcondition. -/
theorem qwp_mono (m : QPL n α) {Q Q' : α → UPred (PCam n)} (h : ∀ a, Q a ⊢ Q' a) :
    qwp m Q ⊢ qwp m Q' :=
  qwpOf_mono (pathOuts m) h

/-- `qwp` satisfies the frame rule for the separating conjunction. -/
theorem qwp_frame (c : QPL n α) (Q : α → UPred (PCam n)) (R : UPred (PCam n)) :
    qwp c Q ∗ R ⊢ qwp c (fun a => iprop(Q a ∗ R)) :=
  qwpOf_frame (pathOuts c) Q R

/-- The path-wise weakest precondition as a `WPMonadBI` instance. -/
instance instWPMonadBIQPL : WPMonadBI (QPL n) (UPred (PCam n)) where
  wp p := fun Q => qwp p Q
  wp_pure a Q := qwp_pure a Q
  wp_bind m f Q := qwp_bind m f Q
  wp_mono m _ _ h := qwp_mono m h

/-- The frame rule of the path-wise weakest precondition. -/
instance instWPFrameBIQPL : WPFrameBI (QPL n) (UPred (PCam n)) where
  wp_frame c Q R := qwp_frame c Q R

/-- The quantum separation-logic triple: `P ⊢ qwp p Q`. -/
abbrev qslTriple (P : UPred (PCam n)) (p : QPL n α) (Q : α → UPred (PCam n)) : Prop :=
  TripleBI P p Q

/-- A separation-logic triple holds iff its precondition entails the weakest
precondition. -/
theorem qslTriple_iff (P : UPred (PCam n)) (p : QPL n α) (Q : α → UPred (PCam n)) :
    qslTriple P p Q ↔ (P ⊢ qwp p Q) := Iff.rfl

/-! ## The characterisation on product inputs -/

/-- The normalised path triple over a path relation `R` on full-register matrices:
every positive semidefinite input satisfying `A` is sent, along each `R`-path with
outcome `a` and nonzero output trace, to a normalised output satisfying `B a`. -/
def pathTripleOf (A : FMat n → Prop) (R : FMat n → α → FMat n → Prop)
    (B : α → FMat n → Prop) : Prop :=
  ∀ M, M.PosSemidef → A M → ∀ a σ, R M a σ → σ.trace ≠ 0 → B a (σ.trace⁻¹ • σ)

/-- The normalised path triple of a QPL program over full-register matrices. -/
def pathTriple (A : FMat n → Prop) (p : QPL n α) (B : α → FMat n → Prop) : Prop :=
  pathTripleOf A (pathOuts p) B

/-- A predicate on the register set `U`, read on full-register matrices through the
cylinder extension. -/
def liftU {U : Finset (Fin n)} (P : QSt U → Prop) (M : FMat n) : Prop :=
  ∃ τ : QSt U, cyl U τ = fullC M ∧ P τ

/-- The unit-trace restriction of a predicate on partial states. -/
def unitTr {S : Finset (Fin n)} (P : QSt S → Prop) : QSt S → Prop :=
  fun ρ => ρ.trace = 1 ∧ P ρ

/-- A register set disjoint from `S ∪ T = univ`, with `S` and `T` disjoint, is empty. -/
theorem dom_eq_empty_of_cover {S T D : Finset (Fin n)} (hU : S ∪ T = Finset.univ)
    (hSD : Disjoint S D) (hT : Disjoint (S ∪ D) T) : D = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
  have hiU : i ∈ S ∪ T := hU ▸ Finset.mem_univ i
  rcases Finset.mem_union.1 hiU with h | h
  · exact Finset.disjoint_left.1 hSD h hi
  · exact Finset.disjoint_left.1 hT (Finset.mem_union_right _ hi) h

/-- A Kronecker factor of a positive semidefinite product is positive semidefinite
when the other factor is positive semidefinite of unit trace. -/
theorem posSemidef_right_of_kronU {S T : Finset (Fin n)} (h : Disjoint S T) {ρ : QSt S}
    {τ : QSt T} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (hk : (kronU ρ τ).PosSemidef) :
    τ.PosSemidef := by
  rw [kronU_eq_submatrix h] at hk
  have hk' : (Matrix.kroneckerMap (· * ·) ρ τ).PosSemidef :=
    (Matrix.posSemidef_submatrix_equiv (unionEquiv h)).1 hk
  obtain ⟨x, hx⟩ : ∃ x, ρ x x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply one_ne_zero (α := ℂ)
    rw [← htr, Matrix.trace]
    exact Finset.sum_eq_zero fun x _ => hall x
  have hsub : (ρ x x • τ).PosSemidef := by
    have := hk'.submatrix (fun t => (x, t))
    convert this using 1
    ext i j
    simp [Matrix.kroneckerMap_apply]
  have hpos : 0 ≤ ρ x x := hρ.diag_nonneg
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 hpos
  have hre' : 0 < (ρ x x).re := by
    rcases hre.lt_or_eq with h' | h'
    · exact h'
    · exact absurd (Complex.ext h'.symm him.symm) hx
  have hcast : ρ x x = ((ρ x x).re : ℂ) := Complex.ext rfl (by simp [him])
  have hinv : (0 : ℂ) ≤ (ρ x x)⁻¹ := by
    rw [hcast, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.2 (inv_nonneg.2 hre)
  have := hsub.smul hinv
  rwa [smul_smul, inv_mul_cancel₀ hx, one_smul] at this

/-- **Characterisation on product inputs** over a path relation `P`. On embedded state
predicates on `S`, the entailment into `qwpOf P` holds exactly when, for every register
set `T` complementary to `S` and every frame predicate `R` on `T`, the path triple over
`P` holds on product inputs `ρ ⊗ τ` with `ρ` satisfying `A` and `τ` satisfying `R`, both
positive semidefinite of unit trace, with postcondition the product of `B a` and the
same `R`. -/
theorem ownSt_entails_qwpOf_iff_frame_pathTripleOf (S : Finset (Fin n)) (A : QSt S → Prop)
    (P : FMat n → α → FMat n → Prop) (B : α → QSt S → Prop) :
    (ownSt S A ⊢ qwpOf P (fun a => ownSt S (B a))) ↔
      ∀ (T : Finset (Fin n)), Disjoint S T → S ∪ T = Finset.univ → ∀ R : QSt T → Prop,
        pathTripleOf (liftU (sepU (unitTr A) (unitTr R))) P
          (fun a => liftU (sepU (unitTr (B a)) (unitTr R))) := by
  constructor
  · rintro hsl T hST hU R M hM ⟨_, hc, ρ, τ, hρ, hτ, rfl, ⟨hρ1, hA⟩, ⟨hτ1, hR⟩⟩ a σ hout htr
    have hxf : (PCam.ok ⟨S, ρ, hρ1⟩ : PCam n) • PCam.ok ⟨T, τ, hτ1⟩ =
        PCam.ok (PSt.mul ⟨S, ρ, hρ1⟩ ⟨T, τ, hτ1⟩ hST) := PCam.op_ok_ok hST
    have hfull : IsFull ((PCam.ok ⟨S, ρ, hρ1⟩ : PCam n) • PCam.ok ⟨T, τ, hτ1⟩) M := by
      refine ⟨_, hxf, hU, ?_, hM⟩
      rw [PSt.c_mul]
      exact (cyl_kronU S T ρ τ).symm.trans hc
    have hpre : (ownSt S A).holds 0 ⟨PCam.ok ⟨S, ρ, hρ1⟩, trivial⟩ := by
      rw [ownSt_holds]
      exact ⟨ρ, hρ1, ⟨hρ, hA⟩, PCam.unit, (PCam.op_unit _).symm⟩
    obtain ⟨x', hx', hF, hpost⟩ := hsl 0 _ hpre _ M hfull a σ hout htr
    rw [ownSt_holds] at hpost
    obtain ⟨ρ', hρ'1, ⟨hρ', hB⟩, z, hz⟩ := hpost
    have hz' : x' = PCam.ok ⟨S, ρ', hρ'1⟩ • z := hz
    obtain ⟨q, hq, hqdom, hqc, hσpsd⟩ := hF
    rw [hz', PCam.dot_assoc] at hq
    obtain ⟨p₁, r₁, hd₁, e₁, hr₁, rfl⟩ := PCam.op_eq_ok hq
    cases e₁
    obtain ⟨zq, f', hd₂, rfl, e₂, hr₂⟩ := PCam.op_eq_ok hr₁
    cases PCam.ok.inj e₂
    subst hr₂
    have hd₁' : Disjoint S (zq.dom ∪ T) := hd₁
    rw [Finset.disjoint_union_right] at hd₁'
    have hzq : zq.dom = ∅ :=
      dom_eq_empty_of_cover hU hd₁'.1 (Finset.disjoint_union_left.2 ⟨hd₁'.2, hd₂⟩)
    have hzc : zq.c = Matrix.of fun _ _ => 1 := by
      rw [PSt.eq_unitSt_of_dom hzq]
      rfl
    refine ⟨kronU ρ' τ, ?_, ρ', τ, hρ', hτ, rfl, ⟨hρ'1, hB⟩, ⟨hτ1, hR⟩⟩
    rw [cyl_kronU, ← hqc, PSt.c_mul, PSt.c_mul, hzc, Matrix.hadamard_comm (Matrix.of _),
      hadamard_ones]
    rfl
  · rintro hph k x hpre g M hfull a σ hout htr
    rw [ownSt_holds] at hpre
    obtain ⟨ρ, hρ1, ⟨hρ, hA⟩, z, hz⟩ := hpre
    have hz' : x.val = PCam.ok ⟨S, ρ, hρ1⟩ • z := hz
    obtain ⟨q, hq, hqdom, hqc, hMpsd⟩ := hfull
    rw [hz', PCam.dot_assoc] at hq
    obtain ⟨p₁, r₁, hd₁, e₁, hr₁, rfl⟩ := PCam.op_eq_ok hq
    cases e₁
    have hU : S ∪ r₁.dom = Finset.univ := hqdom
    have hc₀ : cyl (S ∪ r₁.dom) (kronU ρ r₁.st) = fullC M := by
      rw [cyl_kronU, ← hqc, PSt.c_mul]
      rfl
    have hr₁psd : r₁.st.PosSemidef :=
      posSemidef_right_of_kronU hd₁ hρ hρ1 ((cyl_eq_fullC hU hc₀).2.2 hMpsd)
    obtain ⟨_, hc', ρ', τ', hρ', _, hkron, ⟨hρ'1, hB⟩, ⟨_, rfl⟩⟩ :=
      hph r₁.dom hd₁ hU (· = r₁.st) M hMpsd ⟨kronU ρ r₁.st, hc₀, ρ, r₁.st, hρ, hr₁psd, rfl,
        ⟨hρ1, hA⟩, ⟨r₁.trace_st, rfl⟩⟩ a σ hout htr
    subst hkron
    have hσpsd : (σ.trace⁻¹ • σ).PosSemidef :=
      (cyl_eq_fullC hU hc').2.1 (kronU_posSemidef hd₁ hρ' hr₁psd)
    have hF : IsFull ((PCam.ok ⟨S, ρ', hρ'1⟩ • z) • g) (σ.trace⁻¹ • σ) := by
      rw [PCam.dot_assoc, hr₁]
      refine ⟨_, PCam.op_ok_ok (p := ⟨S, ρ', hρ'1⟩) (q := r₁) hd₁, hU, ?_, hσpsd⟩
      rw [PSt.c_mul]
      exact (cyl_kronU S r₁.dom ρ' r₁.st).symm.trans hc'
    refine ⟨PCam.ok ⟨S, ρ', hρ'1⟩ • z, hF.validN_left, hF, ?_⟩
    rw [ownSt_holds]
    exact ⟨ρ', hρ'1, ⟨hρ', hB⟩, z, rfl⟩

/-- **Characterisation on product inputs** (the quantum instance of
`slTriple_embed_iff_frame_pHoare`). On embedded state predicates on `S`, the triple
holds exactly when, for every register set `T` complementary to `S` and every frame
predicate `R` on `T`, the path triple holds on product inputs `ρ ⊗ τ` with `ρ`
satisfying `A` and `τ` satisfying `R`, both positive semidefinite of unit trace,
with postcondition the product of `B a` and the same `R`. Entangled inputs on
`S ∪ T` are not covered by the precondition. -/
theorem qslTriple_embed_iff_frame_pathTriple (S : Finset (Fin n)) (A : QSt S → Prop)
    (p : QPL n α) (B : α → QSt S → Prop) :
    qslTriple (ownSt S A) p (fun a => ownSt S (B a)) ↔
      ∀ (T : Finset (Fin n)), Disjoint S T → S ∪ T = Finset.univ → ∀ R : QSt T → Prop,
        pathTriple (liftU (sepU (unitTr A) (unitTr R))) p
          (fun a => liftU (sepU (unitTr (B a)) (unitTr R))) :=
  ownSt_entails_qwpOf_iff_frame_pathTripleOf S A (pathOuts p) B

/-! ## Adequacy into `sepTriple` -/

/-- A state predicate closed under zero and addition. -/
structure SumClosed {d : ℕ} (B : QAssn d) : Prop where
  zero : B 0
  add : ∀ x y, B x → B y → B (x + y)

/-- A state predicate closed under zero, addition and nonnegative real scaling. -/
structure ConeClosed {d : ℕ} (B : QAssn d) : Prop extends SumClosed B where
  smul : ∀ c : ℝ, 0 ≤ c → ∀ x, B x → B ((c : ℂ) • x)

/-- **Sequencing** for `sepTriple` over a finite intermediate outcome type, at
postconditions closed under zero and addition: the branch of the bind is the sum of
the continuation branches over the intermediate outcomes. -/
theorem sepTriple_qbind {d : ℕ} [Fintype α] {A : QAssn d} {C : QComp d α}
    {B : α → QAssn d} {f : α → QComp d β} {Q : β → QAssn d} (hQ : ∀ b, SumClosed (Q b))
    (hC : sepTriple A C B) (hf : ∀ a, sepTriple (B a) (f a) Q) :
    sepTriple A (QComp.qbind C f) Q := by
  intro ρ hρ hA b
  have hb : (QComp.qbind C f).branch b ρ = ∑ a : α, (f a).branch b (C.branch a ρ) := by
    show (∑' a, (f a).branch b (C.branch a ρ)) = _
    exact tsum_fintype _
  rw [hb]
  exact Finset.sum_induction _ (Q b) (hQ b).add (hQ b).zero
    fun a _ => hf a _ (C.branch_psd a ρ hρ) (hC ρ hρ hA a) b

/-- A cone-closed predicate holds of a positive semidefinite state when it holds of
its normalisation whenever the trace is nonzero. -/
theorem ConeClosed.of_normalize {d : ℕ} {B : QAssn d} (hB : ConeClosed B)
    {σ : Matrix (Fin d) (Fin d) ℂ} (hσ : σ.PosSemidef)
    (h : σ.trace ≠ 0 → B (σ.trace⁻¹ • σ)) : B σ := by
  by_cases h0 : σ.trace = 0
  · rw [(hσ.trace_eq_zero_iff).1 h0]
    exact hB.zero
  · obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 hσ.trace_nonneg
    have hcast : σ.trace = ((σ.trace.re : ℝ) : ℂ) := Complex.ext rfl (by simp [him])
    have := hB.smul σ.trace.re hre _ (h h0)
    rwa [← hcast, smul_smul, mul_inv_cancel₀ h0, one_smul] at this

/-- The branches of `denote p` at a positive semidefinite input satisfy a family of
cone-closed predicates when every normalised path output does. -/
theorem denote_branch_of_paths {B : α → FMat n → Prop} (hB : ∀ a, ConeClosed (B a)) :
    ∀ (p : QPL n α) (ρ : FMat n), ρ.PosSemidef →
      (∀ a σ, pathOuts p ρ a σ → σ.trace ≠ 0 → B a (σ.trace⁻¹ • σ)) →
      ∀ a, B a (p.denote.branch a ρ)
  | .ret b, ρ, hρ, h, a => by
    by_cases hab : a = b
    · subst hab
      have hd : (XQPL.ret a : QPL n α).denote.branch a ρ = ρ := by
        simp [XQPL.denote, QComp.qpure]
      rw [hd]
      exact (hB a).of_normalize hρ (h a ρ ⟨rfl, rfl⟩)
    · have hd : (XQPL.ret b : QPL n α).denote.branch a ρ = 0 := by
        simp [XQPL.denote, QComp.qpure, hab]
      rw [hd]
      exact (hB a).zero
  | .gate g k, ρ, hρ, h, a => by
    have hd : (XQPL.gate g k).denote.branch a ρ =
        k.denote.branch a ((GateUnitarity.denoteGateU g).branch () ρ) := by
      show (∑' u : Unit, _) = _
      rw [tsum_fintype, Fintype.sum_unique]
    rw [hd]
    exact denote_branch_of_paths hB k _ ((GateUnitarity.denoteGateU g).branch_psd () ρ hρ) h a
  | .meas i kt kf, ρ, hρ, h, a => by
    have hd : (XQPL.meas i kt kf).denote.branch a ρ =
        kt.denote.branch a ((QPL.measQubit i).branch true ρ) +
          kf.denote.branch a ((QPL.measQubit i).branch false ρ) := by
      show (∑' b : Bool, _) = _
      rw [tsum_fintype, Fintype.sum_bool]
      rfl
    rw [hd]
    exact (hB a).add _ _
      (denote_branch_of_paths hB kt _ ((QPL.measQubit i).branch_psd true ρ hρ)
        (fun a σ hp => h a σ (Or.inl hp)) a)
      (denote_branch_of_paths hB kf _ ((QPL.measQubit i).branch_psd false ρ hρ)
        (fun a σ hp => h a σ (Or.inr hp)) a)
  | .fail, ρ, _, _, a => by
    have hd : (XQPL.fail : QPL n α).denote.branch a ρ = 0 := rfl
    rw [hd]
    exact (hB a).zero

/-- A path triple gives the `sepTriple` of `denote p` at postconditions closed under
zero, addition and nonnegative scaling. -/
theorem sepTriple_denote_of_pathTriple {A : FMat n → Prop} {p : QPL n α}
    {B : α → FMat n → Prop} (hB : ∀ a, ConeClosed (B a)) (h : pathTriple A p B) :
    sepTriple A p.denote B :=
  fun ρ hρ hA a => denote_branch_of_paths hB p ρ hρ (h ρ hρ hA) a

/-- **Adequacy into `sepTriple`.** A triple on embedded state predicates on `S` gives,
for every complementary register set `T` and frame predicate `R`, the `sepTriple` of
`denote p` on product inputs, at every postcondition closed under zero, addition and
nonnegative scaling that contains the framed embedded postcondition. -/
theorem sepTriple_denote_of_qslTriple {S T : Finset (Fin n)} (hST : Disjoint S T)
    (hU : S ∪ T = Finset.univ) {A : QSt S → Prop} {p : QPL n α} {B : α → QSt S → Prop}
    (R : QSt T → Prop) (h : qslTriple (ownSt S A) p (fun a => ownSt S (B a)))
    {Bf : α → FMat n → Prop} (hBf : ∀ a, ConeClosed (Bf a))
    (hsub : ∀ a M, liftU (sepU (unitTr (B a)) (unitTr R)) M → Bf a M) :
    sepTriple (liftU (sepU (unitTr A) (unitTr R))) p.denote Bf :=
  sepTriple_denote_of_pathTriple hBf fun M hM hA a σ hout htr =>
    hsub a _ ((qslTriple_embed_iff_frame_pathTriple S A p B).1 h T hST hU R M hM hA a σ hout htr)

/-! ## Support assertions and partial correctness -/

/-- For a Hermitian idempotent `F` and a positive semidefinite `σ`, `tr(F σ) = 0`
gives `F σ = 0`. -/
theorem mul_eq_zero_of_trace_mul_eq_zero {d : ℕ} {F σ : Matrix (Fin d) (Fin d) ℂ}
    (hF : F.IsHermitian) (hFF : F * F = F) (hσ : σ.PosSemidef) (h : (F * σ).trace = 0) :
    F * σ = 0 := by
  have hFσF : (F * σ * Fᴴ).PosSemidef := hσ.mul_mul_conjTranspose_same F
  have htr : (F * σ * Fᴴ).trace = 0 := by
    rw [hF.eq, Matrix.trace_mul_cycle, hFF, ← h, Matrix.trace_mul_comm]
  have h0 : F * σ * Fᴴ = 0 := hFσF.trace_eq_zero_iff.1 htr
  have hσF : σ * F = 0 := by
    ext1 i j
    have hv : σ *ᵥ (F *ᵥ Pi.single j 1) = 0 := by
      refine hσ.dotProduct_mulVec_zero_iff.1 ?_
      have : star (F *ᵥ Pi.single j 1) ⬝ᵥ σ *ᵥ (F *ᵥ Pi.single j 1) =
          star (Pi.single j (1 : ℂ)) ⬝ᵥ (F * σ * Fᴴ) *ᵥ Pi.single j 1 := by
        rw [star_mulVec, ← dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        simp only [hF.eq, Matrix.mul_assoc]
      rw [this, h0, Matrix.zero_mulVec, dotProduct_zero]
    have hv' : (σ * F) *ᵥ Pi.single j 1 = 0 := by
      rw [← Matrix.mulVec_mulVec]
      exact hv
    have := congrFun hv' i
    rwa [Matrix.mulVec_single_one, Matrix.col_apply] at this
  have := congrArg conjTranspose hσF
  rwa [conjTranspose_mul, hσ.isHermitian.eq, hF.eq, conjTranspose_zero] at this

/-- **Support assertions are partial correctness.** For projector-valued effects
`P` and `Q a`, the state triple with support preconditions `P ρ = ρ` and support
postconditions `Q a σ = σ` is the partial-correctness triple `qPartial P C Q`. -/
theorem sepTriple_supp_iff_qPartial {d : ℕ} [Fintype α] (P : QHL.Effect d)
    (hP : P.val * P.val = P.val) (Q : α → QHL.Effect d)
    (hQ : ∀ a, (Q a).val * (Q a).val = (Q a).val) (C : QComp d α) :
    sepTriple (fun ρ => P.val * ρ = ρ) C (fun a σ => (Q a).val * σ = σ) ↔
      QHLTotal.qPartial P C Q := by
  constructor
  · intro h
    rw [QHLTotal.qPartial_iff_le_wpQCompPartial]
    set W := EffectWP.wpQCompPartial C Q with hWdef
    have hG : (1 - W.val).PosSemidef := W.le_one
    have htrP : ((1 - W.val) * P.val).trace = 0 := by
      have hs := h P.val P.psd hP
      rw [sub_mul, one_mul, Matrix.trace_sub, hWdef, EffectWP.wpQCompPartial_adequacy]
      simp only [hs]
      ring
    have hPG : P.val * (1 - W.val) = 0 :=
      mul_eq_zero_of_trace_mul_eq_zero P.psd.isHermitian hP hG
        (by rw [Matrix.trace_mul_comm]; exact htrP)
    have hGP : (1 - W.val) * P.val = 0 := by
      have := congrArg conjTranspose hPG
      rwa [conjTranspose_mul, hG.isHermitian.eq, P.psd.isHermitian.eq,
        conjTranspose_zero] at this
    have hPW : P.val * W.val = P.val := by
      have e : W.val = 1 - (1 - W.val) := by abel
      rw [e, mul_sub, mul_one, hPG, sub_zero]
    have hWP : W.val * P.val = P.val := by
      have e : W.val = 1 - (1 - W.val) := by abel
      rw [e, sub_mul, one_mul, hGP, sub_zero]
    show (W.val - P.val).PosSemidef
    have heq : W.val - P.val = (1 - P.val) * W.val * (1 - P.val)ᴴ := by
      rw [conjTranspose_sub, conjTranspose_one, P.psd.isHermitian.eq]
      simp only [sub_mul, mul_sub, one_mul, mul_one, hPW, hWP, hP]
      abel
    rw [heq]
    exact W.psd.mul_mul_conjTranspose_same _
  · intro h ρ hρ hPρ a
    have hσ : ∀ a, (C.branch a ρ).PosSemidef := fun a => C.branch_psd a ρ hρ
    have hnn : ∀ a, 0 ≤ ((1 - (Q a).val) * C.branch a ρ).trace := fun a =>
      trace_psd_mul_psd_nonneg _ _ (Q a).le_one (hσ a)
    have hq := h ρ hρ
    rw [hPρ, tsum_fintype, tsum_fintype] at hq
    have hterm : ∀ a, ((1 - (Q a).val) * C.branch a ρ).trace.re =
        (C.branch a ρ).trace.re - ((Q a).val * C.branch a ρ).trace.re := fun a => by
      rw [sub_mul, one_mul, Matrix.trace_sub, Complex.sub_re]
    have hsum : ∑ b, ((1 - (Q b).val) * C.branch b ρ).trace.re ≤ 0 := by
      simp only [hterm, Finset.sum_sub_distrib, ← Complex.re_sum] at hq ⊢
      linarith
    have hre0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ => (Complex.nonneg_iff.1 (hnn b)).1)).1
      (le_antisymm hsum (Finset.sum_nonneg fun b _ => (Complex.nonneg_iff.1 (hnn b)).1))
      a (Finset.mem_univ a)
    have htr0 : ((1 - (Q a).val) * C.branch a ρ).trace = 0 :=
      Complex.ext hre0 (Complex.nonneg_iff.1 (hnn a)).2.symm
    have hidem : (1 - (Q a).val) * (1 - (Q a).val) = 1 - (Q a).val := by
      rw [sub_mul, one_mul, mul_sub, mul_one, hQ a]
      abel
    have hF := mul_eq_zero_of_trace_mul_eq_zero (Q a).le_one.isHermitian hidem (hσ a) htr0
    rw [sub_mul, one_mul, sub_eq_zero] at hF
    exact hF.symm

/-! ## From the triple on the full register to partial correctness -/

/-- A predicate on full-register matrices, read on states on `univ`. -/
def ofFull (A : FMat n → Prop) : QSt (Finset.univ : Finset (Fin n)) → Prop :=
  fun ρ => A (univStEquiv n ρ)

/-- The all-ones matrix on the empty register set is the identity. -/
theorem ones_empty_eq_one :
    (Matrix.of fun _ _ => (1 : ℂ) : QSt (∅ : Finset (Fin n))) = 1 := by
  ext a b
  have hab : a = b := funext fun i => (Finset.notMem_empty _ i.2).elim
  subst hab
  simp

/-- On the full register, an entailment into `qwpOf P` on embedded state predicates gives
the path triple over `P` on unit-trace inputs. -/
theorem pathTripleOf_of_ownSt_univ {A : FMat n → Prop} {P : FMat n → α → FMat n → Prop}
    {B : α → FMat n → Prop}
    (h : ownSt Finset.univ (ofFull A) ⊢ qwpOf P (fun a => ownSt Finset.univ (ofFull (B a)))) :
    pathTripleOf (fun M => M.trace = 1 ∧ A M) P B := by
  intro M hM ⟨htr1, hA⟩ a σ hout htr
  have hd : Disjoint (Finset.univ : Finset (Fin n)) ∅ := Finset.disjoint_empty_right _
  have hc₀ : cyl (Finset.univ ∪ ∅) (kronU ((univStEquiv n).symm M)
      (Matrix.of fun _ _ => (1 : ℂ) : QSt (∅ : Finset (Fin n)))) = fullC M := by
    rw [cyl_kronU]
    exact hadamard_ones _
  have hpre : liftU (sepU (unitTr (ofFull A)) (unitTr fun _ : QSt (∅ : Finset (Fin n)) => True))
      M := by
    refine ⟨_, hc₀, (univStEquiv n).symm M, _, ?_, ?_, rfl, ⟨?_, ?_⟩,
      ⟨PSt.unitSt.trace_st, trivial⟩⟩
    · simp only [univStEquiv, Matrix.reindex_symm, Matrix.reindex_apply]
      exact (Matrix.posSemidef_submatrix_equiv _).2 hM
    · rw [ones_empty_eq_one]
      exact Matrix.PosSemidef.one
    · rw [trace_univStEquiv_symm, htr1]
    · simpa [ofFull] using hA
  obtain ⟨_, hc, ρ', τ', _, _, rfl, ⟨_, hB⟩, ⟨hτ'1, _⟩⟩ :=
    (ownSt_entails_qwpOf_iff_frame_pathTripleOf Finset.univ (ofFull A) P
      (fun a => ofFull (B a))).1 h ∅ hd (Finset.union_empty _) (fun _ => True) M hM hpre a σ
      hout htr
  have hτ'c : cyl (∅ : Finset (Fin n)) τ' = Matrix.of fun _ _ => 1 :=
    congrArg PSt.c (PSt.eq_unitSt_of_dom (p := ⟨∅, τ', hτ'1⟩) rfl)
  rw [cyl_kronU, hτ'c, hadamard_ones] at hc
  have hρ' : ρ' = (univStEquiv n).symm (σ.trace⁻¹ • σ) := cyl_injective _ hc
  simpa [ofFull, hρ'] using hB

/-- On the full register, the triple on embedded state predicates gives the path
triple on unit-trace inputs. -/
theorem pathTriple_of_qslTriple_univ {A : FMat n → Prop} {p : QPL n α}
    {B : α → FMat n → Prop}
    (h : qslTriple (ownSt Finset.univ (ofFull A)) p (fun a => ownSt Finset.univ (ofFull (B a)))) :
    pathTriple (fun M => M.trace = 1 ∧ A M) p B :=
  pathTripleOf_of_ownSt_univ h

/-- A path triple over a path relation that sends the zero state to zero and is linear
in the input extends from unit-trace inputs to all positive semidefinite inputs when the
precondition is invariant under normalisation. -/
theorem pathTripleOf_of_unitTrace {A : FMat n → Prop} {P : FMat n → α → FMat n → Prop}
    {B : α → FMat n → Prop} (hzero : ∀ a σ, P 0 a σ → σ = 0)
    (hsmul : ∀ (c : ℂ) ρ a σ, P ρ a σ → P (c • ρ) a (c • σ))
    (hA : ∀ M, A M → M.trace ≠ 0 → A (M.trace⁻¹ • M))
    (h : pathTripleOf (fun M => M.trace = 1 ∧ A M) P B) : pathTripleOf A P B := by
  intro M hM hAM a σ hout htr
  have hM0 : M.trace ≠ 0 := by
    intro h0
    have := hzero a σ ((hM.trace_eq_zero_iff.1 h0) ▸ hout)
    exact htr (by rw [this, Matrix.trace_zero])
  have hout' := hsmul M.trace⁻¹ M a σ hout
  have htr' : (M.trace⁻¹ • σ).trace ≠ 0 := by
    rw [Matrix.trace_smul, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hM0) htr
  have hM' : (M.trace⁻¹ • M).PosSemidef := by
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 hM.trace_nonneg
    have hcast : M.trace = ((M.trace.re : ℝ) : ℂ) := Complex.ext rfl (by simp [him])
    refine hM.smul ?_
    rw [hcast, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.2 (inv_nonneg.2 hre)
  have hB := h _ hM' ⟨by rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hM0], hA M hAM hM0⟩
    a _ hout' htr'
  rwa [trace_inv_smul_smul (inv_ne_zero hM0) htr] at hB

/-- A path triple on unit-trace inputs extends to all positive semidefinite inputs
when the precondition is invariant under normalisation. -/
theorem pathTriple_of_unitTrace {A : FMat n → Prop} {p : QPL n α} {B : α → FMat n → Prop}
    (hA : ∀ M, A M → M.trace ≠ 0 → A (M.trace⁻¹ • M))
    (h : pathTriple (fun M => M.trace = 1 ∧ A M) p B) : pathTriple A p B :=
  pathTripleOf_of_unitTrace (fun _ _ h => pathOuts_zero p h)
    (fun c _ _ _ h => pathOuts_smul p c h) hA h

/-- **Partial correctness from the separation-logic triple.** On the full register,
a triple whose pre- and postconditions are the support assertions of projector-valued
effects `P` and `Q a` gives the partial-correctness triple `qPartial P (denote p) Q`. -/
theorem qPartial_denote_of_qslTriple [Fintype α] (P : QHL.Effect (2 ^ n))
    (hP : P.val * P.val = P.val) (Q : α → QHL.Effect (2 ^ n))
    (hQ : ∀ a, (Q a).val * (Q a).val = (Q a).val) (p : QPL n α)
    (h : qslTriple (ownSt Finset.univ (ofFull fun M => P.val * M = M)) p
      (fun a => ownSt Finset.univ (ofFull fun σ => (Q a).val * σ = σ))) :
    QHLTotal.qPartial P p.denote Q := by
  refine (sepTriple_supp_iff_qPartial P hP Q hQ p.denote).1 ?_
  refine sepTriple_denote_of_pathTriple (fun a => ?_) ?_
  · exact { zero := mul_zero _
            add := fun x y hx hy => by rw [mul_add, hx, hy]
            smul := fun c _ x hx => by rw [Matrix.mul_smul, hx] }
  · refine pathTriple_of_unitTrace (fun M hM _ => by rw [Matrix.mul_smul, hM]) ?_
    exact pathTriple_of_qslTriple_univ h

end CatCrypt.Crypto.IrisBridge.QReg
