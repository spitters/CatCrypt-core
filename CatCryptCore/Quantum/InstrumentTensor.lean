/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.TensorRule
public import CatCryptCore.Quantum.InstrumentCP
import Mathlib.Tactic.Linter.Style

@[expose] public section

set_option autoImplicit false

/-!
# The Tensor of Instruments and the qRHoare Tensor/Frame Rules

The instrument-level tensor `QComp.tensor` — the parallel composition of two
quantum instruments on disjoint registers — and the relational rules it
unlocks: the qRHoare **tensor rule** and the **frame rule** of quantum
separation logic (Zhou–Barthe–Hsu–Ying–Yu, LICS 2021). This closes the gap
the PQ-adversary feasibility analysis lists first (tensor/parallel
composition of `QComp`, beyond the matrix-level `TensorProduct` +
`localOp₁`/`localOp₂`), and the gap named in the module docstring of
`CatCryptCore/Quantum/TensorRule.lean`: once the joint two-program instrument
exists, the judgment-level multiplicative rule is `qCoupling_tensor` applied
branchwise.

## Main results

* `QComp.tensor` — the tensor of two instruments on disjoint registers, with the outcome pair;
* `QComp.tensor_branch_kronecker` — the branch of the tensor at `(a, b)` acts on a Kronecker product as the
  Kronecker product of the branches;
* `qRHoare_tensor` — the tensor rule of the coupling judgment;
* `qRHoare_frame`, `qRHoare_frame_separable` — the frame rule of quantum separation logic, for a fixed
  spectator and for a separable family of spectators.

## The tensor of instruments

`QComp.tensor C D hC hD : QComp (d * e) (α × β)` runs `C` on the first
register and `D` on the second, with outcome pair `(a, b)`. It is the
sequential composite of the two local liftings,

```
tensor C D = localOp₁ C >>= fun a => localOp₂ D >>= fun b => pure (a, b)
```

(definitionally `QRHL.jointEvolve`), so **all four structure fields —
`branch_psd`, `branch_summable`, `branch_stp` (the telescoping double sum of
traces), and linearity — are inherited from the proved `qbind` instrument**;
no new analytic work is needed. The branch at `(a, b)` is the composite
`(id ⊗ D_b) ∘ (C_a ⊗ id)` (`QComp.tensor_branch`), and on Kronecker states
it is the Kronecker product of the branch maps
(`QComp.tensor_branch_kronecker`):

```
(C ⊗ D).branch (a, b) (ρ ⊗ₖ τ) = C.branch a ρ ⊗ₖ D.branch b τ.
```

The marginal lemmas `tensor_branch_partialTrace₂/₁` (partial traces of the
branch output factor, with the spectator's trace as weight — matching the
factorization spec of `TensorRule.partialTrace₂_kronecker_middleSwap`) and
the outcome-statistics product law `tensor_branch_trace_kronecker` pin the
action down.

Complete positivity of each branch is **required**, exactly as for
`localOp₁`/`localOp₂`: the Kronecker extension of a merely PSD-preserving
map need not preserve PSD (transpose map). Helpers `isCPMap_id` (in `CPMap`),
`isCPMap_zero`, `qpure_branch_isCPMap` discharge the side condition for the
trivial instrument.

## Functoriality

* `tensor_qpure_qpure` — the tensor of pures is the pure of the pair;
* `tensor_qpure_left` / `tensor_qpure_right` — tensoring with the trivial
  instrument (the spectator) degenerates to the local lifting
  `localOp₂` / `localOp₁` (plus the pure outcome tag), with the branch-level
  forms `tensor_qpure_right_branch` / `tensor_qpure_right_branch_ne`;
* `localOp₁_qpure` / `localOp₂_qpure` — the local lifting of the trivial
  instrument is trivial.

The qbind interchange law on disjoint factors —
`tensor (C >>= f) D = tensor C D >>= …` — is **not** proved here: it needs
the commutation `(id ⊗ D_b) ∘ (C_a ⊗ id) = (C_a ⊗ id) ∘ (id ⊗ D_b)` of
local actions on entangled inputs, a bilinearity/basis-expansion argument
orthogonal to the relational rules; the spectator cases above are the
fragment the frame rule consumes.

## The relational rules

* `qRHoare_tensor` — the **multiplicative rule**: if `qRHoare P C₁ C₂ Q` and
  `qRHoare P' D₁ D₂ Q'`, then for every pair of `P`- and `P'`-coupled inputs and
  every outcome pair `(a, b)`, the branch outputs of the tensored
  instruments on the Kronecker inputs are coupled over
  `tensorProj (Q a) (Q' b)`. The proof is exactly
  `TensorRule.qCoupling_tensor` applied branchwise through
  `tensor_branch_kronecker`.
* `qRHoare_frame` — the **frame rule** in the sense of quantum separation
  logic (Zhou et al., LICS 2021): a derivation about `C₁ ~ C₂` survives
  tensoring with an *arbitrary shared spectator instrument* `D` acting on a
  fresh register holding an arbitrary shared PSD spectator state `τ`, at the
  top spectator predicate — `P ⊗ ⊤ ⊢ Q a ⊗ ⊤`. The spectator side is closed
  by the self-coupling `TensorRule.qCoupling_top_self` of `D.branch b τ`.
  `qRHoare_frame_qpure` is the trivial-instrument (skip-frame) instance.
* `qRHoare_tensor_separable`, `qRHoare_frame_separable` — the tensor rule and
  the frame rule with a spectator predicate `E`, on inputs `∑ₖ ρᵢₖ ⊗ τᵢₖ`
  separable across the program/spectator cut, by `RelationalWP.QCoupling.sum`.

**Scope (the separability side condition).** Both rules take the framed
inputs in Kronecker form `ρ ⊗ₖ τ`: the precondition coupling is given as a
coupling of the `C`-pair tensored with an (un)coupled spectator pair, not as
an arbitrary entangled coupling over `tensorProj P P'`. This is the quantum
analogue of the separability side conditions on the tensor rule of Barthe–
Hsu–Ying–Yu–Zhou (POPL 2020), and it is forced by the proof method: a
sub-trace-preserving branch `D_b` does not intertwine partial traces
(`tr₂((L ⊗ M) σ) ≠ L(tr₂ σ)` unless `M` is trace-preserving on the relevant
states), so an entangled witness cannot be pushed through one branch pair
while keeping the marginals of the other factor — and the per-outcome
hypotheses `qRHoare P C₁ C₂ Q` are existential in the output witness, hence
give no witness *transformer* to apply blockwise. In separation-logic terms:
the frame rule is proved for frames separated from the footprint, which is
precisely its statement in Zhou et al.

## The unary corollary

`wpQComp_tensor`: the D'Hondt–Panangaden effect-valued weakest precondition
of a tensor factorizes on product effects,

```
wpQComp (C ⊗ D) (E ⊗ F) = wpQComp C E ⊗ wpQComp D F
```

(operator-level, via the Heisenberg-dual factorization
`dualMap_tensor_branch` and a Kronecker basis-expansion
`ext_of_trace_mul_kron`). This is the wp face of the frame rule and
complements `QHL.qhl_frame`, the one-factor unary frame
`{P ⊗ I} localOp₁ C {Q ⊗ I}`: there the spectator effect is pinned to `I`,
here it is an arbitrary effect family transformed by the spectator's own wp.
The tensor of effects is `QHL.Effect.tensor`, and `QHL.Effect.one_tensor_one`
states `I ⊗ I = I`.

## References

* Zhou, L., Barthe, G., Hsu, J., Ying, M., Yu, N. — *A Quantum
  Interpretation of Bunched Logic & Quantum Separation Logic*, LICS 2021.
  DOI 10.1109/LICS52264.2021.9470673. (Frame rule of quantum separation
  logic; separating conjunction as tensor decomposition.)
* Unruh, D. — *Quantum relational Hoare logic*, POPL 2019.
* Barthe, G., Hsu, J., Ying, M., Yu, N., Zhou, L. — *Relational proofs for
  quantum programs*, POPL 2020 (separability side conditions on ⊗-rules).
* D'Hondt, E. & Panangaden, P. — *Quantum weakest preconditions*, MSCS 2006.
-/

open scoped Matrix ComplexOrder ENNReal
open Matrix Classical

noncomputable section

namespace CatCrypt.Quantum

open CatCrypt.Quantum.TensorProduct
open CatCrypt.Quantum.PartialTrace
open CatCrypt.Quantum.RelationalWP
open CatCrypt.Quantum.TensorRule
open QHL (Effect)

/-! ## The tensor of instruments -/

section Tensor

variable {d e : ℕ} {α β : Type}

/-- The branch of the tensor at outcome `(a, b)` is the composite of the two
local branch actions: `(id ⊗ D_b) ∘ (C_a ⊗ id)`. -/
theorem QComp.tensor_branch (C : QComp d α) (D : QComp e β)
    (hC : ∀ a, IsCPMap (C.branch a)) (hD : ∀ b, IsCPMap (D.branch b))
    (a : α) (b : β) (ρ : Matrix (Fin (d * e)) (Fin (d * e)) ℂ) :
    (C.tensor D hC hD).branch (a, b) ρ =
      (localOp₂ D hD).branch b ((localOp₁ C hC).branch a ρ) := by
  show ∑' a', (QComp.qbind (localOp₂ D hD) fun b' =>
      QComp.qpure (a', b')).branch (a, b) ((localOp₁ C hC).branch a' ρ) = _
  have hinner : ∀ (a' : α) (X : Matrix (Fin (d * e)) (Fin (d * e)) ℂ),
      (QComp.qbind (localOp₂ D hD) fun b' => QComp.qpure (a', b')).branch (a, b) X
        = if a' = a then (localOp₂ D hD).branch b X else 0 := by
    intro a' X
    show ∑' b', (QComp.qpure (a', b') : QComp (d * e) (α × β)).branch (a, b)
        ((localOp₂ D hD).branch b' X) = _
    by_cases ha : a' = a
    · subst ha
      rw [tsum_eq_single b (fun b' hb' => by
        simp [QComp.qpure, Prod.ext_iff, Ne.symm hb'])]
      simp [QComp.qpure]
    · have hzero : ∀ b' : β,
          ((QComp.qpure (a', b') : QComp (d * e) (α × β)).branch (a, b))
            ((localOp₂ D hD).branch b' X) = 0 := by
        intro b'
        simp [QComp.qpure, Prod.ext_iff, Ne.symm ha]
      simp only [hzero, tsum_zero]
      simp [ha]
  simp_rw [hinner]
  exact tsum_ite_eq a fun a' =>
    (localOp₂ D hD).branch b ((localOp₁ C hC).branch a' ρ)

/-- Local operation on the second register of a Kronecker product applies
the operation to the second factor. Mirror of
`TensorProduct.localOp₁_kronecker`. -/
theorem localOp₂_kronecker (D : QComp e β) (hD : ∀ b, IsCPMap (D.branch b))
    (A : Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin e) (Fin e) ℂ) (b : β) :
    (localOp₂ (d₁ := d) D hD).branch b (A ⊗ₖ B) = A ⊗ₖ (D.branch b B) := by
  ext i j
  show (D.branch b (Matrix.of fun i₂' j₂' =>
      (A ⊗ₖ B) (finProdEquiv d e (((finProdEquiv d e).symm i).1, i₂'))
        (finProdEquiv d e (((finProdEquiv d e).symm j).1, j₂'))))
      ((finProdEquiv d e).symm i).2 ((finProdEquiv d e).symm j).2 =
    (A ⊗ₖ (D.branch b B)) i j
  set i₁ := ((finProdEquiv d e).symm i).1
  set j₁ := ((finProdEquiv d e).symm j).1
  have hblock : (Matrix.of fun i₂' j₂' =>
      (A ⊗ₖ B) (finProdEquiv d e (i₁, i₂')) (finProdEquiv d e (j₁, j₂'))) =
      A i₁ j₁ • B := by
    ext i₂' j₂'
    simp only [Matrix.of_apply, kronecker_apply, Equiv.symm_apply_apply,
      Matrix.smul_apply, smul_eq_mul]
  rw [hblock, map_smul, Matrix.smul_apply, kronecker_apply, smul_eq_mul]

/-- **The Kronecker action**: on product states the tensor branch is the
Kronecker product of the branch maps —
`(C ⊗ D).branch (a, b) (ρ ⊗ₖ τ) = C_a(ρ) ⊗ₖ D_b(τ)`. -/
theorem QComp.tensor_branch_kronecker (C : QComp d α) (D : QComp e β)
    (hC : ∀ a, IsCPMap (C.branch a)) (hD : ∀ b, IsCPMap (D.branch b))
    (a : α) (b : β)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (τ : Matrix (Fin e) (Fin e) ℂ) :
    (C.tensor D hC hD).branch (a, b) (ρ ⊗ₖ τ) =
      (C.branch a ρ) ⊗ₖ (D.branch b τ) := by
  rw [QComp.tensor_branch, localOp₁_kronecker C hC ρ τ a,
    localOp₂_kronecker D hD (C.branch a ρ) τ b]

/-! ### Marginals of the tensor branch (the partial-trace spec)

On Kronecker states the partial traces of the branch output factor exactly
as the marginal lemmas of `PartialTrace`/`TensorRule` prescribe: the traced
factor contributes its outcome weight as a scalar. -/

theorem QComp.tensor_branch_partialTrace₂ (C : QComp d α) (D : QComp e β)
    (hC : ∀ a, IsCPMap (C.branch a)) (hD : ∀ b, IsCPMap (D.branch b))
    (a : α) (b : β)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (τ : Matrix (Fin e) (Fin e) ℂ) :
    partialTrace₂ ((C.tensor D hC hD).branch (a, b) (ρ ⊗ₖ τ)) =
      (D.branch b τ).trace • C.branch a ρ := by
  rw [QComp.tensor_branch_kronecker, partialTrace₂_kronecker]

theorem QComp.tensor_branch_partialTrace₁ (C : QComp d α) (D : QComp e β)
    (hC : ∀ a, IsCPMap (C.branch a)) (hD : ∀ b, IsCPMap (D.branch b))
    (a : α) (b : β)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (τ : Matrix (Fin e) (Fin e) ℂ) :
    partialTrace₁ ((C.tensor D hC hD).branch (a, b) (ρ ⊗ₖ τ)) =
      (C.branch a ρ).trace • D.branch b τ := by
  rw [QComp.tensor_branch_kronecker, partialTrace₁_kronecker]

/-- Outcome statistics multiply: the probability weight of the joint outcome
`(a, b)` on a product state is the product of the marginal weights. -/
theorem QComp.tensor_branch_trace_kronecker (C : QComp d α) (D : QComp e β)
    (hC : ∀ a, IsCPMap (C.branch a)) (hD : ∀ b, IsCPMap (D.branch b))
    (a : α) (b : β)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (τ : Matrix (Fin e) (Fin e) ℂ) :
    ((C.tensor D hC hD).branch (a, b) (ρ ⊗ₖ τ)).trace =
      (C.branch a ρ).trace * (D.branch b τ).trace := by
  rw [QComp.tensor_branch_kronecker, trace_kronecker]

/-! ### Functoriality: pures and the spectator -/

/-- The local lifting of the trivial instrument is trivial. -/
theorem localOp₁_qpure (a₀ : α)
    (h : ∀ a, IsCPMap ((QComp.qpure (d := d) a₀).branch a)) :
    localOp₁ (d₂ := e) (QComp.qpure a₀) h = QComp.qpure a₀ := by
  refine QComp.ext_fun fun a ρ => ?_
  ext i j
  show ((QComp.qpure a₀ : QComp d α).branch a
      (extractBlock ρ ((finProdEquiv d e).symm i).2 ((finProdEquiv d e).symm j).2))
      ((finProdEquiv d e).symm i).1 ((finProdEquiv d e).symm j).1
    = ((QComp.qpure a₀ : QComp (d * e) α).branch a) ρ i j
  simp only [QComp.qpure]
  split_ifs with ha
  · simp only [LinearMap.id_coe, id_eq, extractBlock_apply, Prod.mk.eta,
      Equiv.apply_symm_apply]
  · simp

/-- The local lifting of the trivial instrument is trivial (second register). -/
theorem localOp₂_qpure (b₀ : β)
    (h : ∀ b, IsCPMap ((QComp.qpure (d := e) b₀).branch b)) :
    localOp₂ (d₁ := d) (QComp.qpure b₀) h = QComp.qpure b₀ := by
  refine QComp.ext_fun fun b ρ => ?_
  ext i j
  show ((QComp.qpure b₀ : QComp e β).branch b (Matrix.of fun i₂' j₂' =>
      ρ (finProdEquiv d e (((finProdEquiv d e).symm i).1, i₂'))
        (finProdEquiv d e (((finProdEquiv d e).symm j).1, j₂'))))
      ((finProdEquiv d e).symm i).2 ((finProdEquiv d e).symm j).2
    = ((QComp.qpure b₀ : QComp (d * e) β).branch b) ρ i j
  simp only [QComp.qpure]
  split_ifs with hb
  · simp only [LinearMap.id_coe, id_eq, Matrix.of_apply, Prod.mk.eta,
      Equiv.apply_symm_apply]
  · simp

/-- **Tensor of pures is the pure of the pair.** -/
theorem QComp.tensor_qpure_qpure (a₀ : α) (b₀ : β)
    (h₁ : ∀ a, IsCPMap ((QComp.qpure (d := d) a₀).branch a))
    (h₂ : ∀ b, IsCPMap ((QComp.qpure (d := e) b₀).branch b)) :
    (QComp.qpure a₀).tensor (QComp.qpure b₀) h₁ h₂ = QComp.qpure (a₀, b₀) := by
  rw [QComp.tensor_def, localOp₁_qpure, QComp.qpure_qbind, localOp₂_qpure,
    QComp.qpure_qbind]

/-- **Left spectator**: tensoring the trivial instrument on the first factor
degenerates to the local lifting of `D` (tagged with the pure outcome). -/
theorem QComp.tensor_qpure_left (a₀ : α) (D : QComp e β)
    (h₁ : ∀ a, IsCPMap ((QComp.qpure (d := d) a₀).branch a))
    (hD : ∀ b, IsCPMap (D.branch b)) :
    (QComp.qpure a₀).tensor D h₁ hD =
      QComp.qbind (localOp₂ (d₁ := d) D hD) fun b => QComp.qpure (a₀, b) := by
  rw [QComp.tensor_def, localOp₁_qpure, QComp.qpure_qbind]

/-- **Right spectator**: tensoring the trivial instrument on the second factor
degenerates to the local lifting of `C` (tagged with the pure outcome). -/
theorem QComp.tensor_qpure_right (C : QComp d α) (b₀ : β)
    (hC : ∀ a, IsCPMap (C.branch a))
    (h₂ : ∀ b, IsCPMap ((QComp.qpure (d := e) b₀).branch b)) :
    C.tensor (QComp.qpure b₀) hC h₂ =
      QComp.qbind (localOp₁ (d₂ := e) C hC) fun a => QComp.qpure (a, b₀) := by
  rw [QComp.tensor_def]
  refine congrArg (QComp.qbind (localOp₁ C hC)) (funext fun a => ?_)
  rw [localOp₂_qpure, QComp.qpure_qbind]

/-- On the matching spectator outcome, the right-spectator tensor branch is
the local action of `C` alone. -/
theorem QComp.tensor_qpure_right_branch (C : QComp d α) (b₀ : β)
    (hC : ∀ a, IsCPMap (C.branch a))
    (h₂ : ∀ b, IsCPMap ((QComp.qpure (d := e) b₀).branch b))
    (a : α) (ρ : Matrix (Fin (d * e)) (Fin (d * e)) ℂ) :
    (C.tensor (QComp.qpure b₀) hC h₂).branch (a, b₀) ρ =
      (localOp₁ C hC).branch a ρ := by
  rw [QComp.tensor_branch, localOp₂_qpure]
  simp [QComp.qpure]

/-- On non-matching spectator outcomes, the right-spectator tensor branch
vanishes. -/
theorem QComp.tensor_qpure_right_branch_ne (C : QComp d α) {b₀ b : β}
    (hb : b ≠ b₀)
    (hC : ∀ a, IsCPMap (C.branch a))
    (h₂ : ∀ b', IsCPMap ((QComp.qpure (d := e) b₀).branch b'))
    (a : α) (ρ : Matrix (Fin (d * e)) (Fin (d * e)) ℂ) :
    (C.tensor (QComp.qpure b₀) hC h₂).branch (a, b) ρ = 0 := by
  rw [QComp.tensor_branch, localOp₂_qpure]
  simp [QComp.qpure, hb]

end Tensor

/-! ## The relational rules: qRHoare tensor and frame -/

section Relational

variable {d₁ d₂ e₁ e₂ : ℕ} {α β : Type}

/-- **The qRHoare tensor rule** (the multiplicative rule at the judgment
level): per-factor judgments tensor. For `P`-coupled inputs `(ρ₁, ρ₂)` and
`P'`-coupled inputs `(τ₁, τ₂)`, every joint outcome `(a, b)` of the tensored
instruments on the Kronecker inputs is coupled over the tensored
postcondition `tensorProj (Q a) (Q' b)`.

The proof is `TensorRule.qCoupling_tensor` applied branchwise through the
Kronecker action `QComp.tensor_branch_kronecker`. The Kronecker form of the
framed inputs is the separability side condition (see module docstring):
sub-trace-preserving branches do not intertwine partial traces, so an
entangled coupling over `tensorProj P P'` cannot be pushed through one
branch pair from the black-box per-factor hypotheses. -/
@[deprecated "qRHoare_tensor_cp states it over CPComp without the CP hypothesis"
  (since := "2026-12-02")]
theorem qRHoare_tensor
    {P : Proj (d₁ * d₂)} {P' : Proj (e₁ * e₂)}
    {Q : α → Proj (d₁ * d₂)} {Q' : β → Proj (e₁ * e₂)}
    {C₁ : QComp d₁ α} {C₂ : QComp d₂ α}
    {D₁ : QComp e₁ β} {D₂ : QComp e₂ β}
    (hC₁ : ∀ a, IsCPMap (C₁.branch a)) (hC₂ : ∀ a, IsCPMap (C₂.branch a))
    (hD₁ : ∀ b, IsCPMap (D₁.branch b)) (hD₂ : ∀ b, IsCPMap (D₂.branch b))
    (hC : qRHoare P C₁ C₂ Q) (hD : qRHoare P' D₁ D₂ Q')
    {ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    {τ₁ : Matrix (Fin e₁) (Fin e₁) ℂ} {τ₂ : Matrix (Fin e₂) (Fin e₂) ℂ}
    (hρ : QCoupling P ρ₁ ρ₂) (hτ : QCoupling P' τ₁ τ₂) (a : α) (b : β) :
    QCoupling (tensorProj (Q a) (Q' b))
      ((C₁.tensor D₁ hC₁ hD₁).branch (a, b) (ρ₁ ⊗ₖ τ₁))
      ((C₂.tensor D₂ hC₂ hD₂).branch (a, b) (ρ₂ ⊗ₖ τ₂)) := by
  rw [QComp.tensor_branch_kronecker, QComp.tensor_branch_kronecker]
  exact qCoupling_tensor (hC hρ a) (hD hτ b)

/-- **The qRHoare frame rule** (quantum separation logic's frame rule, Zhou
et al. LICS 2021, in relational form): a judgment `qRHoare P C₁ C₂ Q`
survives tensoring with an **arbitrary shared spectator instrument** `D`
acting on a fresh register holding an **arbitrary shared PSD spectator
state** `τ`, at the top spectator predicate:

`P ⊢ {C₁ ~ C₂} Q  ⟹  P ⊗ ⊤ ⊢ {C₁ ⊗ D ~ C₂ ⊗ D} Q ⊗ ⊤`.

The spectator side is closed by the self-coupling
`TensorRule.qCoupling_top_self` of the spectator's branch output. -/
@[deprecated "qRHoare_frame_cp states it over CPComp without the CP hypothesis"
  (since := "2026-12-02")]
theorem qRHoare_frame {n : ℕ}
    {P : Proj (d₁ * d₂)} {Q : α → Proj (d₁ * d₂)}
    {C₁ : QComp d₁ α} {C₂ : QComp d₂ α} {D : QComp n β}
    (hC₁ : ∀ a, IsCPMap (C₁.branch a)) (hC₂ : ∀ a, IsCPMap (C₂.branch a))
    (hD : ∀ b, IsCPMap (D.branch b))
    (hC : qRHoare P C₁ C₂ Q)
    {ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hρ : QCoupling P ρ₁ ρ₂)
    {τ : Matrix (Fin n) (Fin n) ℂ} (hτ : τ.PosSemidef) (a : α) (b : β) :
    QCoupling (tensorProj (Q a) (Proj.top (n * n)))
      ((C₁.tensor D hC₁ hD).branch (a, b) (ρ₁ ⊗ₖ τ))
      ((C₂.tensor D hC₂ hD).branch (a, b) (ρ₂ ⊗ₖ τ)) := by
  rw [QComp.tensor_branch_kronecker, QComp.tensor_branch_kronecker]
  exact qCoupling_tensor (hC hρ a) (qCoupling_top_self (D.branch_psd b τ hτ))

set_option linter.deprecated false in
/-- The frame rule at the **trivial spectator instrument** (skip-frame): the
spectator register is left untouched. Special case of `qRHoare_frame` at
`D = qpure b₀`. -/
theorem qRHoare_frame_qpure {n : ℕ}
    {P : Proj (d₁ * d₂)} {Q : α → Proj (d₁ * d₂)}
    {C₁ : QComp d₁ α} {C₂ : QComp d₂ α} (b₀ : β)
    (hC₁ : ∀ a, IsCPMap (C₁.branch a)) (hC₂ : ∀ a, IsCPMap (C₂.branch a))
    (hC : qRHoare P C₁ C₂ Q)
    {ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hρ : QCoupling P ρ₁ ρ₂)
    {τ : Matrix (Fin n) (Fin n) ℂ} (hτ : τ.PosSemidef) (a : α) (b : β) :
    QCoupling (tensorProj (Q a) (Proj.top (n * n)))
      ((C₁.tensor (QComp.qpure b₀) hC₁ (qpure_branch_isCPMap b₀)).branch (a, b)
        (ρ₁ ⊗ₖ τ))
      ((C₂.tensor (QComp.qpure b₀) hC₂ (qpure_branch_isCPMap b₀)).branch (a, b)
        (ρ₂ ⊗ₖ τ)) :=
  qRHoare_frame hC₁ hC₂ (qpure_branch_isCPMap b₀) hC hρ hτ a b

/-- **Relational tensor rule on separable inputs**: from `qRHoare P C₁ C₂ Q`
and `qRHoare P' D₁ D₂ Q'`, for inputs `∑ₖ ρᵢₖ ⊗ τᵢₖ` whose `k`-th pairs are
coupled over `P` and `P'`, every joint outcome `(a, b)` of the tensored
instruments yields outputs coupled over `Q a ⊗ Q' b`. -/
@[deprecated "qRHoare_tensor_separable_cp states it over CPComp without the CP hypothesis"
  (since := "2026-12-02")]
theorem qRHoare_tensor_separable {ι : Type} (s : Finset ι)
    {P : Proj (d₁ * d₂)} {P' : Proj (e₁ * e₂)}
    {Q : α → Proj (d₁ * d₂)} {Q' : β → Proj (e₁ * e₂)}
    {C₁ : QComp d₁ α} {C₂ : QComp d₂ α}
    {D₁ : QComp e₁ β} {D₂ : QComp e₂ β}
    (hC₁ : ∀ a, IsCPMap (C₁.branch a)) (hC₂ : ∀ a, IsCPMap (C₂.branch a))
    (hD₁ : ∀ b, IsCPMap (D₁.branch b)) (hD₂ : ∀ b, IsCPMap (D₂.branch b))
    (hC : qRHoare P C₁ C₂ Q) (hD : qRHoare P' D₁ D₂ Q')
    {ρ₁ : ι → Matrix (Fin d₁) (Fin d₁) ℂ} {ρ₂ : ι → Matrix (Fin d₂) (Fin d₂) ℂ}
    {τ₁ : ι → Matrix (Fin e₁) (Fin e₁) ℂ} {τ₂ : ι → Matrix (Fin e₂) (Fin e₂) ℂ}
    (hρ : ∀ k ∈ s, QCoupling P (ρ₁ k) (ρ₂ k))
    (hτ : ∀ k ∈ s, QCoupling P' (τ₁ k) (τ₂ k)) (a : α) (b : β) :
    QCoupling (tensorProj (Q a) (Q' b))
      ((C₁.tensor D₁ hC₁ hD₁).branch (a, b) (∑ k ∈ s, ρ₁ k ⊗ₖ τ₁ k))
      ((C₂.tensor D₂ hC₂ hD₂).branch (a, b) (∑ k ∈ s, ρ₂ k ⊗ₖ τ₂ k)) := by
  rw [map_sum, map_sum]
  simp_rw [QComp.tensor_branch_kronecker]
  exact QCoupling.sum fun k hk => qCoupling_tensor (hC (hρ k hk) a) (hD (hτ k hk) b)

/-- **Relational frame rule on separable inputs** with a spectator predicate
`E` on the pair of spectator registers: from `qRHoare P C₁ C₂ Q`, for inputs
`∑ₖ ρᵢₖ ⊗ τᵢₖ` whose `k`-th program pair is coupled over `P` and whose
`k`-th spectator pair is coupled over `E`, the outputs of `C₁ ⊗ id` and
`C₂ ⊗ id` at every outcome `a` are coupled over `Q a ⊗ E`. -/
@[deprecated "qRHoare_frame_separable_cp states it over CPComp without the CP hypothesis"
  (since := "2026-12-02")]
theorem qRHoare_frame_separable {ι : Type} (s : Finset ι)
    {P : Proj (d₁ * d₂)} {Q : α → Proj (d₁ * d₂)} {E : Proj (e₁ * e₂)}
    {C₁ : QComp d₁ α} {C₂ : QComp d₂ α}
    (hC₁ : ∀ a, IsCPMap (C₁.branch a)) (hC₂ : ∀ a, IsCPMap (C₂.branch a))
    (hC : qRHoare P C₁ C₂ Q)
    {ρ₁ : ι → Matrix (Fin d₁) (Fin d₁) ℂ} {ρ₂ : ι → Matrix (Fin d₂) (Fin d₂) ℂ}
    {τ₁ : ι → Matrix (Fin e₁) (Fin e₁) ℂ} {τ₂ : ι → Matrix (Fin e₂) (Fin e₂) ℂ}
    (hρ : ∀ k ∈ s, QCoupling P (ρ₁ k) (ρ₂ k))
    (hτ : ∀ k ∈ s, QCoupling E (τ₁ k) (τ₂ k)) (a : α) :
    QCoupling (tensorProj (Q a) E)
      ((localOp₁ (d₂ := e₁) C₁ hC₁).branch a (∑ k ∈ s, ρ₁ k ⊗ₖ τ₁ k))
      ((localOp₁ (d₂ := e₂) C₂ hC₂).branch a (∑ k ∈ s, ρ₂ k ⊗ₖ τ₂ k)) := by
  rw [map_sum, map_sum]
  simp_rw [localOp₁_kronecker]
  exact QCoupling.sum fun k hk => qCoupling_tensor (hC (hρ k hk) a) (hτ k hk)

end Relational

/-! ## The unary corollary: `wpQComp` factorizes on product effects -/

section Unary

variable {d e : ℕ} {α β : Type}

private theorem kron_sub_left (A C : Matrix (Fin d) (Fin d) ℂ)
    (B : Matrix (Fin e) (Fin e) ℂ) :
    (A - C) ⊗ₖ B = A ⊗ₖ B - C ⊗ₖ B := by
  ext i j
  simp [kronecker_apply, sub_mul]

private theorem kron_sub_right (A : Matrix (Fin d) (Fin d) ℂ)
    (B D : Matrix (Fin e) (Fin e) ℂ) :
    A ⊗ₖ (B - D) = A ⊗ₖ B - A ⊗ₖ D := by
  ext i j
  simp [kronecker_apply, mul_sub]

/-- The tensor of effects: `E ⊗ₖ F` is again an effect
(`0 ≤ E ⊗ F ≤ I ⊗ I = I`). -/
def QHL.Effect.tensor (E : Effect d) (F : Effect e) : Effect (d * e) where
  val := E.val ⊗ₖ F.val
  psd := QHL.kronecker_posSemidef E.psd F.psd
  le_one := by
    have h : (1 : Matrix (Fin (d * e)) (Fin (d * e)) ℂ) - E.val ⊗ₖ F.val
        = (1 - E.val) ⊗ₖ F.val
          + (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (1 - F.val) := by
      rw [kron_sub_left, kron_sub_right, kronecker_one_one]
      abel
    rw [h]
    exact (QHL.kronecker_posSemidef E.le_one F.psd).add
      (QHL.kronecker_posSemidef Matrix.PosSemidef.one F.le_one)

@[simp] theorem QHL.Effect.tensor_val (E : Effect d) (F : Effect e) :
    (E.tensor F).val = E.val ⊗ₖ F.val := rfl

/-- The tensor of the identity effects is the identity effect. -/
theorem QHL.Effect.one_tensor_one :
    (Effect.one : Effect d).tensor (Effect.one : Effect e) = Effect.one :=
  EffectWP.Effect.ext' kronecker_one_one

/-- Kronecker products of matrix units are matrix units of the flattened
product index. -/
theorem matUnit_kron (i₁ j₁ : Fin d) (i₂ j₂ : Fin e) :
    (matUnit i₁ j₁ : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ
      (matUnit i₂ j₂ : Matrix (Fin e) (Fin e) ℂ)
      = matUnit (finProdEquiv d e (i₁, i₂)) (finProdEquiv d e (j₁, j₂)) := by
  ext p q
  simp only [kronecker_apply, matUnit_apply]
  have hp : (p = finProdEquiv d e (i₁, i₂)) ↔
      (((finProdEquiv d e).symm p).1 = i₁ ∧ ((finProdEquiv d e).symm p).2 = i₂) := by
    rw [← Equiv.symm_apply_eq, Prod.ext_iff]
  have hq : (q = finProdEquiv d e (j₁, j₂)) ↔
      (((finProdEquiv d e).symm q).1 = j₁ ∧ ((finProdEquiv d e).symm q).2 = j₂) := by
    rw [← Equiv.symm_apply_eq, Prod.ext_iff]
  simp only [hp, hq]
  split_ifs <;> simp_all

/-- Standard basis expansion of a matrix over matrix units. -/
private theorem matrix_eq_sum_matUnit {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) :
    B = ∑ p : ι, ∑ q : ι, B p q • matUnit p q := by
  ext a b
  simp only [Finset.sum_matrix_entry, Matrix.smul_apply, matUnit_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp_rw [show ∀ p q : ι, (if a = p ∧ b = q then B p q else 0) =
      if a = p then (if b = q then B p q else 0) else 0 from by
    intro p q; split_ifs <;> simp_all]
  simp

/-- Matrices on the flattened product index are spanned by Kronecker
products: separation by traces against Kronecker products suffices. -/
theorem ext_of_trace_mul_kron {M N : Matrix (Fin (d * e)) (Fin (d * e)) ℂ}
    (h : ∀ (X : Matrix (Fin d) (Fin d) ℂ) (Y : Matrix (Fin e) (Fin e) ℂ),
      (M * (X ⊗ₖ Y)).trace = (N * (X ⊗ₖ Y)).trace) : M = N := by
  apply ext_of_trace_mul
  intro B
  have hdecomp : B = ∑ p : Fin (d * e), ∑ q : Fin (d * e), B p q •
      (matUnit ((finProdEquiv d e).symm p).1 ((finProdEquiv d e).symm q).1 ⊗ₖ
       matUnit ((finProdEquiv d e).symm p).2 ((finProdEquiv d e).symm q).2) := by
    conv_lhs => rw [matrix_eq_sum_matUnit B]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [matUnit_kron]
    simp
  rw [hdecomp]
  simp_rw [Finset.mul_sum, Matrix.mul_smul, trace_sum, Matrix.trace_smul]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
    rw [h]

/-- **Heisenberg-dual factorization**: the dual of a tensor branch on a
Kronecker effect is the Kronecker product of the per-factor duals. -/
@[deprecated "dualMap_tensor_branch_cp states it over CPComp without the CP hypothesis"
  (since := "2026-12-02")]
theorem dualMap_tensor_branch (C : QComp d α) (D : QComp e β)
    (hC : ∀ a, IsCPMap (C.branch a)) (hD : ∀ b, IsCPMap (D.branch b))
    (a : α) (b : β)
    (X : Matrix (Fin d) (Fin d) ℂ) (Y : Matrix (Fin e) (Fin e) ℂ) :
    dualMap ((C.tensor D hC hD).branch (a, b)) (X ⊗ₖ Y)
      = dualMap (C.branch a) X ⊗ₖ dualMap (D.branch b) Y := by
  apply ext_of_trace_mul_kron
  intro A B
  rw [dual_spec, QComp.tensor_branch_kronecker, kronecker_mul_kronecker,
    trace_kronecker, kronecker_mul_kronecker, trace_kronecker, dual_spec,
    dual_spec]

/-- **The unary corollary (wp face of the frame rule)**: the
D'Hondt–Panangaden effect-valued weakest precondition of a tensor of
instruments factorizes on product effects,
`wpQComp (C ⊗ D) (E ⊗ F) = wpQComp C E ⊗ wpQComp D F`.

Complements `QHL.qhl_frame` (the one-factor unary frame, spectator effect
pinned to `I`): here the spectator carries an arbitrary effect family,
transformed by its own weakest precondition. -/
@[deprecated "wpQComp_tensor_cp states it over CPComp without the CP hypothesis"
  (since := "2026-12-02")]
theorem wpQComp_tensor [Fintype α] [Fintype β]
    (C : QComp d α) (D : QComp e β)
    (hC : ∀ a, IsCPMap (C.branch a)) (hD : ∀ b, IsCPMap (D.branch b))
    (E : α → Effect d) (F : β → Effect e) :
    EffectWP.wpQComp (C.tensor D hC hD)
        (fun ab => (E ab.1).tensor (F ab.2))
      = (EffectWP.wpQComp C E).tensor (EffectWP.wpQComp D F) := by
  apply EffectWP.Effect.ext'
  show ∑ ab : α × β,
      dualMap ((C.tensor D hC hD).branch ab) ((E ab.1).val ⊗ₖ (F ab.2).val)
    = (EffectWP.wpQComp C E).val ⊗ₖ (EffectWP.wpQComp D F).val
  rw [Fintype.sum_prod_type]
  have hdual : ∀ (a : α) (b : β),
      dualMap ((C.tensor D hC hD).branch (a, b)) ((E a).val ⊗ₖ (F b).val)
        = dualMap (C.branch a) (E a).val ⊗ₖ dualMap (D.branch b) (F b).val :=
    fun a b => dualMap_tensor_branch C D hC hD a b (E a).val (F b).val
  simp_rw [hdual, kronecker_finset_sum_right, kronecker_finset_sum_left]
  rfl

end Unary

end CatCrypt.Quantum
