/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.EffectAlgebra

@[expose] public section

set_option autoImplicit false

/-!
# The Effect Module: Partial-Monoid Structure on Quantum Predicates

The effect-algebra (partial commutative monoid) and effect-module structure on
the quantum predicate carrier `QHL.Effect d`, and the proof that the Heisenberg
dual `wpQ` is a morphism of this structure.

`CatCryptCore/Category/Effectus.lean` records the effectus axioms (E1)–(E3) under
which Kleisli predicates form an effect module; this file realizes that algebra
concretely on the quantum side of the ledger:

* **(E2) partial addition** — `padd E F h` is the guarded sum of two effects,
  defined exactly when they are `Orth`ogonal (`E + F ≤ I` in the Löwner
  order), with commutativity (`padd_comm`), associativity under the evident
  compatibility hypotheses (`padd_assoc`), zero unit (`padd_bot`), and the
  orthosupplement `Eᗮ = I − E` with `E ⊞ Eᗮ = ⊤` (`padd_orthosupp`) and its
  uniqueness (`eq_orthosupp_of_padd_eq_top`);
* **cancellativity** — `E ⊞ F = E ⊞ G → F = G` (`padd_left_cancel`), and
* **(E3) positivity** — `E ⊞ F = ⊥ → E = ⊥ ∧ F = ⊥` (`padd_eq_bot_iff`),
  the qualitative content of `UCMonadPosCancel` per the Effectus file;
* **effect-module scalar action** — `smul r h₀ h₁ E` for a clamped real
  scalar `r ∈ [0,1]`, with unit (`smul_one_eq`), multiplicativity
  (`smul_smul_eq`), distribution over the partial sum (`smul_padd`), and the
  module law `(r+s) • E = r•E ⊞ s•E` when `r + s ≤ 1` (`padd_smul_self`).

## Main results

* `padd_comm`, `padd_assoc`, `padd_bot`, `padd_orthosupp`: the partial-monoid laws.
* `padd_left_cancel`, `padd_eq_bot_iff`: cancellativity and positivity.
* `smul_padd`, `padd_smul_self`: the effect-module laws of the scalar action.
* `orth_self_iff`, `not_orth_top_top`: the failure of idempotent addition.
* `wpQ_isEffectModuleHom`: the Heisenberg dual is an effect-module morphism.

## No contraction, algebraically

Idempotent addition fails: `E ⊞ E` is defined **iff** `E ≤ (1/2)•I`
(`orth_self_iff`), and in particular `⊤ ⊞ ⊤` is undefined for `d > 0`
(`not_orth_top_top`). A predicate cannot in general be "used twice" — the
effect-algebra shadow of the resource discipline that also shows up
relationally as the absence of a contraction rule (`tensor_diag_not_additive`).

## The modality is a morphism

The Heisenberg dual is **linear** in its matrix argument (`dualMap` is a
bundled `LinearMap`; `dualMap_add` / `dualMap_smul` name the instances), so
the predicate transformer `wpQ Φ` of a positive trace-nonincreasing map:

* preserves orthogonality (`wpQ_orth`),
* is additive on the partial sum: `wpQ (E ⊞ F) = wpQ E ⊞ wpQ F` whenever the
  left side is defined (`wpQ_padd`),
* is homogeneous for the clamped scalar action (`wpQ_smul`),
* preserves `⊥` (`wpQ_bot`) and is monotone (`wpQ_mono`, from `EffectWP`).

`wpQ_isEffectModuleHom` packages these as: the Heisenberg dual is a morphism
of the partial-monoid (effect-module) structure — substitution along a quantum
channel acts on predicates by an effect-module map, the quantitative
sharpening of the order-theoretic modality on effects.

## References

* Foulis, D. J. & Bennett, M. K. — *Effect algebras and unsharp quantum
  logics*, Foundations of Physics 24, pp. 1331–1352, 1994.
* Cho, K., Jacobs, B., Westerbaan, B. & Westerbaan, A. — *An introduction to
  effectus theory*, arXiv:1512.05813, 2015 (predicates of an effectus form
  effect modules; the substitution functor is an effect-module map).
* Jacobs, B. — *New directions in categorical logic, for classical,
  probabilistic and quantum logic*, LMCS 11(3), 2015.
* D'Hondt, E. & Panangaden, P. — *Quantum weakest preconditions*,
  MSCS 16(3), 2006.
-/

open scoped Matrix ComplexOrder MatrixOrder
open Matrix

noncomputable section

namespace CatCrypt.Quantum

/-! ## Linearity of the Heisenberg dual in its matrix argument

`dualMap Φ` (`CPMap.lean`) is a bundled `ℂ`-linear map in its matrix
argument, so additivity and homogeneity are instances of `map_add` /
`map_smul`; we record them under their own names (stated here rather than in
`CPMap.lean`). They are what makes the effect-module morphism laws below
one-liners. -/

section DualLinearity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Heisenberg dual is additive in its matrix argument. -/
theorem dualMap_add (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (A B : Matrix ι ι ℂ) :
    dualMap Φ (A + B) = dualMap Φ A + dualMap Φ B :=
  map_add _ _ _

/-- The Heisenberg dual is `ℂ`-homogeneous in its matrix argument
    (in particular `ℝ≥0`-homogeneous on effects). -/
theorem dualMap_smul (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (c : ℂ)
    (A : Matrix ι ι ℂ) : dualMap Φ (c • A) = c • dualMap Φ A :=
  map_smul _ _ _

end DualLinearity

namespace EffectModule

open QHL (Effect)
open EffectWP EffectAlgebra

variable {d : ℕ}

/-! ## Orthogonality: the domain of the partial addition -/

/-- Two effects are **orthogonal** (summable): their matrix sum is still
    dominated by the identity, `E + F ≤ I` in the Löwner order. This is the
    definedness predicate of the effect algebra's partial addition. -/
def Orth (E F : Effect d) : Prop :=
  ((1 : Matrix (Fin d) (Fin d) ℂ) - (E.val + F.val)).PosSemidef

/-- Orthogonality is symmetric. -/
theorem Orth.symm {E F : Effect d} (h : Orth E F) : Orth F E := by
  rw [Orth, add_comm]
  exact h

/-! ## The partial addition -/

/-- **Partial addition** of effects: the guarded (hypothesis-carrying) sum.
    Defined exactly on orthogonal pairs; positivity of the sum is automatic,
    the bound by `I` is the guard. -/
def padd (E F : Effect d) (h : Orth E F) : Effect d where
  val := E.val + F.val
  psd := E.psd.add F.psd
  le_one := h

/-- The matrix of a partial sum is the sum of the matrices. -/
@[simp] theorem padd_val (E F : Effect d) (h : Orth E F) :
    (padd E F h).val = E.val + F.val := rfl

/-- Commutativity of the partial addition. -/
theorem padd_comm (E F : Effect d) (h : Orth E F) :
    padd E F h = padd F E h.symm :=
  EffectWP.Effect.ext' (add_comm _ _)

/-- Downward compatibility: if `(E ⊞ F) ⊞ G` is defined then so is `F ⊞ G`. -/
theorem Orth.of_padd_left {E F G : Effect d} (h₁ : Orth E F)
    (h₂ : Orth (padd E F h₁) G) : Orth F G := by
  have hval : (1 : Matrix (Fin d) (Fin d) ℂ) - (F.val + G.val)
      = (1 - ((E.val + F.val) + G.val)) + E.val := by abel
  rw [Orth, hval]
  exact Matrix.PosSemidef.add h₂ E.psd

/-- Reassociation compatibility: if `(E ⊞ F) ⊞ G` is defined then so is
    `E ⊞ (F ⊞ G)`. -/
theorem Orth.padd_right {E F G : Effect d} (h₁ : Orth E F)
    (h₂ : Orth (padd E F h₁) G) : Orth E (padd F G (h₁.of_padd_left h₂)) := by
  have hval : (1 : Matrix (Fin d) (Fin d) ℂ) - (E.val + (F.val + G.val))
      = 1 - ((E.val + F.val) + G.val) := by abel
  rw [Orth, padd_val, hval]
  exact h₂

/-- Associativity of the partial addition (with the evident compatibility
    hypotheses, which are derivable from the stated ones). -/
theorem padd_assoc {E F G : Effect d} (h₁ : Orth E F)
    (h₂ : Orth (padd E F h₁) G) :
    padd (padd E F h₁) G h₂
      = padd E (padd F G (h₁.of_padd_left h₂)) (h₁.padd_right h₂) :=
  EffectWP.Effect.ext' (add_assoc _ _ _)

/-! ## Zero unit -/

/-- Every effect is orthogonal to the zero effect. -/
theorem orth_bot (E : Effect d) : Orth E ⊥ := by
  rw [Orth, bot_val, add_zero]
  exact E.le_one

/-- The zero effect is a unit for the partial addition. -/
@[simp] theorem padd_bot (E : Effect d) : padd E ⊥ (orth_bot E) = E :=
  EffectWP.Effect.ext' (add_zero _)

/-! ## The orthosupplement -/

/-- The **orthosupplement** `Eᗮ = I − E`: the unique effect summing with `E`
    to `⊤`. -/
def orthosupp (E : Effect d) : Effect d where
  val := 1 - E.val
  psd := E.le_one
  le_one := by simpa using E.psd

/-- The matrix of the orthosupplement is `1 - E.val`. -/
@[simp] theorem orthosupp_val (E : Effect d) :
    (orthosupp E).val = 1 - E.val := rfl

/-- An effect is orthogonal to its orthosupplement. -/
theorem orth_orthosupp (E : Effect d) : Orth E (orthosupp E) := by
  show ((1 : Matrix (Fin d) (Fin d) ℂ) - (E.val + (1 - E.val))).PosSemidef
  rw [show (1 : Matrix (Fin d) (Fin d) ℂ) - (E.val + (1 - E.val)) = 0 from
    by abel]
  exact Matrix.PosSemidef.zero

/-- `E ⊞ Eᗮ = ⊤`: the defining property of the orthosupplement. -/
@[simp] theorem padd_orthosupp (E : Effect d) :
    padd E (orthosupp E) (orth_orthosupp E) = ⊤ :=
  EffectWP.Effect.ext' (by show E.val + (1 - E.val) = 1; abel)

/-- The orthosupplement is an involution. -/
@[simp] theorem orthosupp_orthosupp (E : Effect d) :
    orthosupp (orthosupp E) = E :=
  EffectWP.Effect.ext' (by show 1 - (1 - E.val) = E.val; abel)

/-- Uniqueness of the orthosupplement: any effect summing with `E` to `⊤` is
    `Eᗮ`. -/
theorem eq_orthosupp_of_padd_eq_top {E F : Effect d} (h : Orth E F)
    (htop : padd E F h = ⊤) : F = orthosupp E := by
  have hval : E.val + F.val = 1 := congrArg Effect.val htop
  refine EffectWP.Effect.ext' ?_
  show F.val = 1 - E.val
  rw [← hval]
  abel

/-! ## Cancellativity and positivity (the effect-algebra laws that hold) -/

/-- **Cancellativity**: `E ⊞ F = E ⊞ G → F = G`. -/
theorem padd_left_cancel {E F G : Effect d} {h₁ : Orth E F} {h₂ : Orth E G}
    (h : padd E F h₁ = padd E G h₂) : F = G :=
  EffectWP.Effect.ext' (add_left_cancel (congrArg Effect.val h))

/-- Two PSD matrices summing to zero are both zero (the cone is pointed). -/
theorem psd_eq_zero_of_add_eq_zero {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (h : A + B = 0) : A = 0 := by
  have hneg : (-A).PosSemidef := by
    rw [show -A = B from neg_eq_of_add_eq_zero_right h]
    exact hB
  exact le_antisymm (Matrix.le_iff.mpr (by simpa using hneg))
    (Matrix.le_iff.mpr (by simpa using hA))

/-- **Positivity** (effectus axiom E3): `E ⊞ F = ⊥` forces `E = ⊥` and
    `F = ⊥`. This is the qualitative content of `UCMonadPosCancel` per
    `CatCryptCore/Category/Effectus.lean`. -/
theorem padd_eq_bot_iff {E F : Effect d} {h : Orth E F} :
    padd E F h = ⊥ ↔ E = ⊥ ∧ F = ⊥ := by
  constructor
  · intro hbot
    have hval : E.val + F.val = 0 := congrArg Effect.val hbot
    exact ⟨EffectWP.Effect.ext' (psd_eq_zero_of_add_eq_zero E.psd F.psd hval),
      EffectWP.Effect.ext' (psd_eq_zero_of_add_eq_zero F.psd E.psd
        (by rwa [add_comm] at hval))⟩
  · rintro ⟨rfl, rfl⟩
    exact EffectWP.Effect.ext' (add_zero _)

/-! ## The effect-module scalar action -/

/-- Scalar action of the clamped interval `[0,1] ⊆ ℝ` on effects:
    `r • E` stays an effect because `I − r•E = (1−r)•I + r•(I−E)` is a sum of
    PSD matrices. -/
def smul (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (E : Effect d) : Effect d where
  val := (r : ℂ) • E.val
  psd := E.psd.smul (Complex.zero_le_real.mpr h0)
  le_one := by
    have hval : (1 : Matrix (Fin d) (Fin d) ℂ) - (r : ℂ) • E.val
        = ((1 - r : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
          + (r : ℂ) • (1 - E.val) := by
      push_cast
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hval]
    exact (Matrix.PosSemidef.one.smul
        (Complex.zero_le_real.mpr (by linarith))).add
      (E.le_one.smul (Complex.zero_le_real.mpr h0))

/-- The matrix of a scalar multiple is the complex scalar times the matrix. -/
@[simp] theorem smul_val (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (E : Effect d) :
    (smul r h0 h1 E).val = (r : ℂ) • E.val := rfl

/-- Unit law of the scalar action. -/
@[simp] theorem smul_one_eq (E : Effect d) :
    smul 1 zero_le_one le_rfl E = E :=
  EffectWP.Effect.ext' (by show ((1 : ℝ) : ℂ) • E.val = E.val; norm_num)

/-- Zero kills: `0 • E = ⊥`. -/
@[simp] theorem smul_zero_eq (E : Effect d) :
    smul 0 le_rfl zero_le_one E = ⊥ :=
  EffectWP.Effect.ext' (by show ((0 : ℝ) : ℂ) • E.val = 0; norm_num)

/-- Multiplicativity of the scalar action. -/
theorem smul_smul_eq {r s : ℝ} (h0r : 0 ≤ r) (h1r : r ≤ 1)
    (h0s : 0 ≤ s) (h1s : s ≤ 1) (E : Effect d) :
    smul r h0r h1r (smul s h0s h1s E)
      = smul (r * s) (mul_nonneg h0r h0s) ((mul_le_of_le_one_left h0s h1r).trans h1s) E :=
  EffectWP.Effect.ext' (by
    show (r : ℂ) • ((s : ℂ) • E.val) = ((r * s : ℝ) : ℂ) • E.val
    push_cast
    rw [smul_smul])

/-- The scalar action preserves orthogonality. -/
theorem Orth.smul {E F : Effect d} (h : Orth E F)
    (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    Orth (smul r h0 h1 E) (smul r h0 h1 F) := by
  rw [Orth, smul_val, smul_val]
  have hval : (1 : Matrix (Fin d) (Fin d) ℂ)
        - ((r : ℂ) • E.val + (r : ℂ) • F.val)
      = ((1 - r : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
        + (r : ℂ) • (1 - (E.val + F.val)) := by
    push_cast
    simp only [sub_smul, one_smul, smul_sub, smul_add]
    abel
  rw [hval]
  exact (Matrix.PosSemidef.one.smul
      (Complex.zero_le_real.mpr (by linarith))).add
    (Matrix.PosSemidef.smul h (Complex.zero_le_real.mpr h0))

/-- The scalar action distributes over the partial addition. -/
theorem smul_padd (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) {E F : Effect d}
    (h : Orth E F) :
    smul r h0 h1 (padd E F h)
      = padd (smul r h0 h1 E) (smul r h0 h1 F) (h.smul r h0 h1) :=
  EffectWP.Effect.ext' (smul_add _ _ _)

/-- Subconvex scalars on the same effect are orthogonal: `r + s ≤ 1` makes
    `r•E` and `s•E` summable. -/
theorem orth_smul_self {r s : ℝ} (h0r : 0 ≤ r) (h1r : r ≤ 1)
    (h0s : 0 ≤ s) (h1s : s ≤ 1) (hrs : r + s ≤ 1) (E : Effect d) :
    Orth (smul r h0r h1r E) (smul s h0s h1s E) := by
  rw [Orth, smul_val, smul_val]
  have hval : (1 : Matrix (Fin d) (Fin d) ℂ)
        - ((r : ℂ) • E.val + (s : ℂ) • E.val)
      = ((1 - (r + s) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
        + ((r + s : ℝ) : ℂ) • (1 - E.val) := by
    push_cast
    simp only [sub_smul, one_smul, smul_sub, add_smul]
    abel
  rw [hval]
  exact (Matrix.PosSemidef.one.smul
      (Complex.zero_le_real.mpr (by linarith))).add
    (E.le_one.smul (Complex.zero_le_real.mpr (by linarith)))

/-- **The effect-module law**: `(r + s) • E = r•E ⊞ s•E` whenever `r+s ≤ 1`. -/
theorem padd_smul_self {r s : ℝ} (h0r : 0 ≤ r) (h1r : r ≤ 1)
    (h0s : 0 ≤ s) (h1s : s ≤ 1) (hrs : r + s ≤ 1) (E : Effect d) :
    padd (smul r h0r h1r E) (smul s h0s h1s E)
        (orth_smul_self h0r h1r h0s h1s hrs E)
      = smul (r + s) (add_nonneg h0r h0s) hrs E :=
  EffectWP.Effect.ext' (by
    show (r : ℂ) • E.val + (s : ℂ) • E.val = ((r + s : ℝ) : ℂ) • E.val
    push_cast
    rw [add_smul])

/-! ## No contraction, algebraically

`E ⊞ E` is defined iff `E ≤ (1/2)•I`: an effect can be "duplicated" inside
the algebra only if it is at most half the identity. Idempotent addition
fails in general — `⊤ ⊞ ⊤` is undefined for `d > 0` — so the effect algebra
has no diagonal. This is the predicate-level face of the no-cloning
obstruction, stated here at the level of predicates. -/

/-- The half-identity effect `(1/2) • I`. -/
def halfTop : Effect d := smul (1 / 2) (by norm_num) (by norm_num) ⊤

/-- The matrix of `halfTop` is `(1/2)` times the identity. -/
@[simp] theorem halfTop_val :
    (halfTop : Effect d).val = ((1 / 2 : ℝ) : ℂ) • 1 := rfl

/-- **The no-contraction criterion**: `E ⊞ E` is defined iff `E ≤ (1/2)•I`. -/
theorem orth_self_iff (E : Effect d) : Orth E E ↔ E ≤ halfTop := by
  constructor
  · intro h
    show ((halfTop : Effect d).val - E.val).PosSemidef
    have hval : (halfTop : Effect d).val - E.val
        = ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix (Fin d) (Fin d) ℂ)
            - (E.val + E.val)) := by
      rw [halfTop_val, smul_sub, smul_add]
      push_cast
      rw [show ((1 : ℂ) / 2) • E.val + (1 / 2 : ℂ) • E.val = E.val from by
        rw [← add_smul]; norm_num]
    rw [hval]
    exact Matrix.PosSemidef.smul h (Complex.zero_le_real.mpr (by norm_num))
  · intro h
    have hle : ((halfTop : Effect d).val - E.val).PosSemidef := h
    show ((1 : Matrix (Fin d) (Fin d) ℂ) - (E.val + E.val)).PosSemidef
    have hval : (1 : Matrix (Fin d) (Fin d) ℂ) - (E.val + E.val)
        = (2 : ℂ) • ((halfTop : Effect d).val - E.val) := by
      rw [halfTop_val, smul_sub, smul_smul]
      push_cast
      rw [show (2 : ℂ) * (1 / 2) = 1 from by norm_num, one_smul, two_smul]
    rw [hval]
    exact hle.smul (by norm_num : (0 : ℂ) ≤ 2)

/-- Idempotent addition fails: `⊤ ⊞ ⊤` is undefined whenever the
    system is nontrivial. -/
theorem not_orth_top_top (hd : 0 < d) : ¬ Orth (⊤ : Effect d) ⊤ := by
  intro h
  have htr := h.trace_nonneg
  rw [show (1 : Matrix (Fin d) (Fin d) ℂ)
        - ((⊤ : Effect d).val + (⊤ : Effect d).val) = -1 from by
      rw [top_val]; abel] at htr
  have h1 : (0 : ℝ) ≤ -(d : ℝ) := by
    simpa [Matrix.trace_neg, Matrix.trace_one] using
      (Complex.nonneg_iff.mp htr).1
  have h2 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  linarith

/-! ## The Heisenberg dual is an effect-module morphism

By linearity of `dualMap` in its matrix argument, `wpQ Φ` preserves the
partial-monoid structure: orthogonality, partial sums, the clamped scalar
action, and `⊥`. Together with monotonicity (`wpQ_mono`, `EffectWP`) this
says predicate substitution along a sub-channel is a morphism of effect
modules — the algebraic strengthening of the monotone modality of
`EffectAlgebra.heisenbergHom`. -/

section Modality

variable (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
variable (hpos : IsPositiveMap Φ) (hstp : IsSTP Φ)

/-- The Heisenberg dual preserves orthogonality: summable postconditions have
    summable preconditions. Uses sub-unitality `Φ†(I) ≤ I`. -/
theorem wpQ_orth {E F : Effect d} (h : Orth E F) :
    Orth (wpQ Φ hpos hstp E) (wpQ Φ hpos hstp F) := by
  show ((1 : Matrix (Fin d) (Fin d) ℂ)
      - (dualMap Φ E.val + dualMap Φ F.val)).PosSemidef
  rw [← dualMap_add]
  have hval : (1 : Matrix (Fin d) (Fin d) ℂ) - dualMap Φ (E.val + F.val)
      = (1 - dualMap Φ 1) + dualMap Φ (1 - (E.val + F.val)) := by
    rw [map_sub]
    abel
  rw [hval]
  exact (dualMap_one_le_one Φ hpos hstp).add
    (dual_positive_of_positive Φ hpos _ h)

/-- **Additivity of the modality**: `wpQ (E ⊞ F) = wpQ E ⊞ wpQ F` whenever
    the left side is defined. Immediate from `dualMap_add`. -/
theorem wpQ_padd {E F : Effect d} (h : Orth E F) :
    wpQ Φ hpos hstp (padd E F h)
      = padd (wpQ Φ hpos hstp E) (wpQ Φ hpos hstp F)
          (wpQ_orth Φ hpos hstp h) :=
  EffectWP.Effect.ext' (dualMap_add Φ E.val F.val)

/-- **Homogeneity of the modality** for the clamped scalar action. Immediate
    from `dualMap_smul`. -/
theorem wpQ_smul (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (E : Effect d) :
    wpQ Φ hpos hstp (smul r h0 h1 E) = smul r h0 h1 (wpQ Φ hpos hstp E) :=
  EffectWP.Effect.ext' (dualMap_smul Φ (r : ℂ) E.val)

/-- The modality preserves the zero effect. -/
@[simp] theorem wpQ_bot : wpQ Φ hpos hstp ⊥ = ⊥ :=
  EffectWP.Effect.ext' (by
    show dualMap Φ (⊥ : Effect d).val = (⊥ : Effect d).val
    rw [bot_val, map_zero])

end Modality

/-- A map of effect carriers is an **effect-module morphism** when it
    preserves orthogonality, partial sums, `⊥`, the clamped scalar action,
    and the Löwner order. -/
structure IsEffectModuleHom (f : Effect d → Effect d) : Prop where
  /-- Orthogonal pairs map to orthogonal pairs. -/
  orth_map : ∀ {E F : Effect d}, Orth E F → Orth (f E) (f F)
  /-- The partial addition is preserved. -/
  map_padd : ∀ (E F : Effect d) (h : Orth E F),
    f (padd E F h) = padd (f E) (f F) (orth_map h)
  /-- The zero effect is preserved. -/
  map_bot : f ⊥ = ⊥
  /-- The clamped scalar action is preserved. -/
  map_smul : ∀ (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (E : Effect d),
    f (smul r h0 h1 E) = smul r h0 h1 (f E)
  /-- The Löwner order is preserved. -/
  mono : ∀ {E F : Effect d}, E ≤ F → f E ≤ f F

/-- **The Heisenberg dual of a positive trace-nonincreasing map is a morphism
    of the effect-module structure** — predicate substitution along a quantum
    sub-channel respects the partial-monoid algebra of quantum predicates. -/
theorem wpQ_isEffectModuleHom
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hpos : IsPositiveMap Φ) (hstp : IsSTP Φ) :
    IsEffectModuleHom (wpQ Φ hpos hstp) where
  orth_map := wpQ_orth Φ hpos hstp
  map_padd := fun _ _ h => wpQ_padd Φ hpos hstp h
  map_bot := wpQ_bot Φ hpos hstp
  map_smul := wpQ_smul Φ hpos hstp
  mono := wpQ_mono Φ hpos hstp

end EffectModule

end CatCrypt.Quantum
