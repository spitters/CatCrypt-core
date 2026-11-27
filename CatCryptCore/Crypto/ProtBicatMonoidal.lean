/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.ProtBicatBridge
import Mathlib.Tactic.Linter.Style

/-!
# Protocol Bicategory: the Monoidal Half

`ProtBicat.lean` provides the **sequential** half of the categorical-UC
picture: 1-cells `a → T (b ⊕ I)`, 2-cells = simulators, horizontal
composition `hcomp`, and `sdist_hcomp` — sequential UC composition as
bicategorical interchange, generic over `UCMonadMetric` (with the `hcoPPL`
hypothesis discharged for `SPComp` in `ProtBicatBridge.lean`).

This file adds the **monoidal** half and the packaging:

* `ucTensor` — parallel composition (tensor) of 1-cells: protocols
  `π₁ : a₁ → T (b₁ ⊕ I₁)` and `π₂ : a₂ → T (b₂ ⊕ I₂)` tensor to
  `(a₁ ⊕ a₂) → T ((b₁ ⊕ b₂) ⊕ (I₁ ⊕ I₂))`. An input on the left summand
  runs `π₁` with its honest output routed into the left honest summand
  and its interface into the left interface summand, symmetrically on
  the right. The shape (honest channel left, interfaces accumulated by
  `⊕`) is chosen so the result is again a `ProtBicat`-shaped 1-cell and
  composes with `hcomp`.
* `ProtObj.tensor`, `ProtMor.tensor` — the tensor lifted to protocol
  objects and to 2-cells (simulators tensor by `ucMapSum`).
* `ucTensor_hid`, `tensorHidMor` — tensor of identity 1-cells is the
  identity up to the `Empty ⊕ Empty` interface relabeling.
* `hcompProt_ucTensor_interchange` — strict 1-cell interchange
  `(π₁ ⊗ π₃) ∘ (π₂ ⊗ π₄) = (π₁ ∘ π₂) ⊗ (π₃ ∘ π₄)` up to the pure
  middle-four interface reassociation, generic over `UCMonadBase`.
* `sdist_ucTensor_frame_left/right` and `sdist_ucTensor` — the tensor is
  a **monoidal congruence** for `ucSdist`: framing by a fixed protocol
  does not increase distance, and the two-sided tensor adds grades
  (`≤ ε₁ + ε₂`). Generic over `UCMonadMetric`, with the `ucMapSum`
  non-expansiveness hypotheses mirroring `sdist_hcomp`'s `hcoPPL` and
  discharged for `SPComp` in-file (`sdist_ucMapSum_left`,
  `sdist_ucTensor_SPComp`). For the coproduct tensor of `SPComp` the
  bound is in fact the **max** `ε₁ ⊔ ε₂` (`sdist_ucTensor_SPComp_sup`),
  since on any single input only one branch runs.

-/

@[expose] public section

set_option autoImplicit false

namespace UCMonad

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open scoped ENNReal

/-! ## The tensor on 1-cells -/

/-- Routing for the tensor: reassociates the componentwise output
    `(b₁ ⊕ I₁) ⊕ (b₂ ⊕ I₂)` of `ucMapSum π₁ π₂` into the protocol shape
    `(b₁ ⊕ b₂) ⊕ (I₁ ⊕ I₂)` — honest outputs left, interfaces right. -/
def tensorRoute {b₁ I₁ b₂ I₂ : Type} :
    (b₁ ⊕ I₁) ⊕ (b₂ ⊕ I₂) → (b₁ ⊕ b₂) ⊕ (I₁ ⊕ I₂)
  | .inl (.inl o) => .inl (.inl o)
  | .inl (.inr i) => .inr (.inl i)
  | .inr (.inl o) => .inl (.inr o)
  | .inr (.inr j) => .inr (.inr j)

/-- **Tensor of 1-cells**: parallel composition of protocols. An input on
    the left summand runs `π₁`, on the right summand `π₂`; the output is
    rerouted so honest outputs and interfaces each accumulate by `⊕`.
    Definitionally a Kleisli post-composition of `ucMapSum π₁ π₂` with the
    pure routing `tensorRoute` — which is what makes every metric fact
    below a one-step consequence of `ucSdist_comp_right`. -/
noncomputable def ucTensor {T : Type → Type} [UCMonadBase T]
    {a₁ b₁ I₁ a₂ b₂ I₂ : Type}
    (π₁ : a₁ → T (b₁ ⊕ I₁)) (π₂ : a₂ → T (b₂ ⊕ I₂)) :
    (a₁ ⊕ a₂) → T ((b₁ ⊕ b₂) ⊕ (I₁ ⊕ I₂)) :=
  fun x => UCMonadBase.ucMapSum π₁ π₂ x >>= fun y => pure (tensorRoute y)

section TensorBase

variable {T : Type → Type} [UCMonadBase T]

theorem ucTensor_inl {a₁ b₁ I₁ a₂ b₂ I₂ : Type}
    (π₁ : a₁ → T (b₁ ⊕ I₁)) (π₂ : a₂ → T (b₂ ⊕ I₂)) (a : a₁) :
    ucTensor π₁ π₂ (.inl a) = π₁ a >>= fun y => pure (tensorRoute (.inl y)) := by
  simp only [ucTensor, UCMonadBase.ucMapSum_inl, bind_assoc, pure_bind]

theorem ucTensor_inr {a₁ b₁ I₁ a₂ b₂ I₂ : Type}
    (π₁ : a₁ → T (b₁ ⊕ I₁)) (π₂ : a₂ → T (b₂ ⊕ I₂)) (a : a₂) :
    ucTensor π₁ π₂ (.inr a) = π₂ a >>= fun y => pure (tensorRoute (.inr y)) := by
  simp only [ucTensor, UCMonadBase.ucMapSum_inr, bind_assoc, pure_bind]

/-- Tensor lifted to protocol objects: interfaces accumulate by `⊕`. -/
noncomputable def ProtObj.tensor {a₁ b₁ a₂ b₂ : Type}
    (P : ProtObj T a₁ b₁) (Q : ProtObj T a₂ b₂) :
    ProtObj T (a₁ ⊕ a₂) (b₁ ⊕ b₂) where
  iface := P.iface ⊕ Q.iface
  prot := ucTensor P.prot Q.prot

/-- Tensor of 2-cells: simulators tensor by `ucMapSum`. Functoriality of
    the tensor on simulators — the 2-dimensional part of the monoidal
    structure. -/
noncomputable def ProtMor.tensor {a₁ b₁ a₂ b₂ : Type}
    {P₁ P₂ : ProtObj T a₁ b₁} {Q₁ Q₂ : ProtObj T a₂ b₂}
    (η : ProtMor P₁ P₂) (θ : ProtMor Q₁ Q₂) :
    ProtMor (P₁.tensor Q₁) (P₂.tensor Q₂) where
  sim := UCMonadBase.ucMapSum η.sim θ.sim
  comm := by
    intro x
    show (P₁.tensor Q₁).prot x >>= _ = (P₂.tensor Q₂).prot x
    cases x with
    | inl a =>
      show ucTensor P₁.prot Q₁.prot (.inl a) >>=
          UCMonadBase.ucMapSum (T := T) (pure : (b₁ ⊕ b₂) → T (b₁ ⊕ b₂))
            (UCMonadBase.ucMapSum (T := T) η.sim θ.sim :
              (P₁.iface ⊕ Q₁.iface) → T (P₂.iface ⊕ Q₂.iface))
          = ucTensor P₂.prot Q₂.prot (.inl a)
      rw [ucTensor_inl, ucTensor_inl, ← η.comm a, bind_assoc, bind_assoc]
      refine bind_congr fun y => ?_
      rcases y with o | i
      · simp only [tensorRoute, pure_bind, UCMonadBase.ucMapSum_inl]
      · simp only [tensorRoute, pure_bind, UCMonadBase.ucMapSum_inr, UCMonadBase.ucMapSum_inl,
          bind_assoc]
    | inr a =>
      show ucTensor P₁.prot Q₁.prot (.inr a) >>=
          UCMonadBase.ucMapSum (T := T) (pure : (b₁ ⊕ b₂) → T (b₁ ⊕ b₂))
            (UCMonadBase.ucMapSum (T := T) η.sim θ.sim :
              (P₁.iface ⊕ Q₁.iface) → T (P₂.iface ⊕ Q₂.iface))
          = ucTensor P₂.prot Q₂.prot (.inr a)
      rw [ucTensor_inr, ucTensor_inr, ← θ.comm a, bind_assoc, bind_assoc]
      refine bind_congr fun y => ?_
      rcases y with o | i
      · simp only [tensorRoute, pure_bind, UCMonadBase.ucMapSum_inl]
      · simp only [tensorRoute, pure_bind, UCMonadBase.ucMapSum_inr, bind_assoc]

/-! ### Tensor of identities -/

/-- The tensor of identity 1-cells is the identity protocol on the sum,
    up to the (empty) interface relabeling `Empty ⊕ Empty` vs `Empty`. -/
theorem ucTensor_hid {a₁ a₂ : Type} :
    ucTensor (T := T) (ProtObj.hid a₁).prot (ProtObj.hid a₂).prot
    = fun x => pure (.inl x) := by
  funext x
  cases x with
  | inl a => rw [ucTensor_inl]; simp [ProtObj.hid, tensorRoute]
  | inr a => rw [ucTensor_inr]; simp [ProtObj.hid, tensorRoute]

/-- 2-cell witnessing `hid a₁ ⊗ hid a₂ ⇒ hid (a₁ ⊕ a₂)`: the tensor of
    identities is the identity (the interface relabeling is the canonical
    map `Empty ⊕ Empty → Empty`). -/
noncomputable def tensorHidMor (a₁ a₂ : Type) :
    ProtMor ((ProtObj.hid (T := T) a₁).tensor (ProtObj.hid a₂))
      (ProtObj.hid (a₁ ⊕ a₂)) where
  sim := fun e => match e with
    | .inl e => e.elim
    | .inr e => e.elim
  comm := by
    intro x
    show ucTensor (ProtObj.hid a₁).prot (ProtObj.hid a₂).prot x >>= _
        = (ProtObj.hid (T := T) (a₁ ⊕ a₂)).prot x
    rw [ucTensor_hid]
    simp only [ProtObj.hid]
    exact (pure_bind _ _).trans (ucMapSum_pure_left (T := T) _ x)

/-! ### Strict interchange with hcomp at the 1-cell level -/

/-- Raw 1-cell horizontal composition: the underlying protocol of
    `ProtObj.hcomp`, and the `mk` of `sdist_hcomp`, as a standalone
    definition (`hcompProt P.prot Q.prot = (P.hcomp Q).prot` by `rfl`). -/
noncomputable def hcompProt {a b c I₁ I₂ : Type}
    (p : a → T (b ⊕ I₁)) (q : b → T (c ⊕ I₂)) : a → T (c ⊕ (I₁ ⊕ I₂)) :=
  fun x => p x >>= fun y => match y with
    | .inl m => q m >>= fun z => match z with
      | .inl o => pure (.inl o)
      | .inr j => pure (.inr (.inr j))
    | .inr i => pure (.inr (.inl i))

theorem hcompProt_eq_hcomp {a b c : Type}
    (P : ProtObj T a b) (Q : ProtObj T b c) :
    (P.hcomp Q).prot = hcompProt P.prot Q.prot := by
  funext x
  show P.prot x >>= _ = P.prot x >>= _
  refine bind_congr fun y => ?_
  cases y with
  | inl m =>
    show Q.prot m >>= _ = Q.prot m >>= _
    exact bind_congr fun z => by cases z <;> rfl
  | inr i => rfl

/-- The middle-four interchange on interfaces: reassociates the interface
    accumulated by tensor-then-compose into the one accumulated by
    compose-then-tensor. -/
def middleFour {I₁ I₂ I₃ I₄ : Type} :
    (I₁ ⊕ I₂) ⊕ (I₃ ⊕ I₄) → (I₁ ⊕ I₃) ⊕ (I₂ ⊕ I₄)
  | .inl (.inl i) => .inl (.inl i)
  | .inl (.inr i) => .inr (.inl i)
  | .inr (.inl i) => .inl (.inr i)
  | .inr (.inr i) => .inr (.inr i)

/-- **Strict 1-cell interchange**: composing tensors equals tensoring
    compositions, up to the pure middle-four reassociation of the
    accumulated interfaces. Generic over `UCMonadBase`. -/
theorem hcompProt_ucTensor_interchange {a₁ b₁ c₁ I₁ I₂ a₂ b₂ c₂ I₃ I₄ : Type}
    (π₁ : a₁ → T (b₁ ⊕ I₁)) (π₂ : b₁ → T (c₁ ⊕ I₂))
    (π₃ : a₂ → T (b₂ ⊕ I₃)) (π₄ : b₂ → T (c₂ ⊕ I₄)) :
    hcompProt (ucTensor π₁ π₃) (ucTensor π₂ π₄)
    = fun x => ucTensor (hcompProt π₁ π₂) (hcompProt π₃ π₄) x >>=
        fun z => pure (Sum.map id middleFour z) := by
  funext x
  cases x with
  | inl a =>
    show ucTensor π₁ π₃ (.inl a) >>= _
        = ucTensor (hcompProt π₁ π₂) (hcompProt π₃ π₄) (.inl a) >>= _
    rw [ucTensor_inl, ucTensor_inl]
    show _ = (hcompProt π₁ π₂ a >>= _) >>= _
    simp only [hcompProt, bind_assoc, pure_bind]
    refine bind_congr fun y => ?_
    cases y with
    | inl m =>
      show ucTensor π₂ π₄ (.inl m) >>= _ = _
      rw [ucTensor_inl]
      simp only [tensorRoute, bind_assoc, pure_bind]
      refine bind_congr fun z => ?_
      cases z <;> simp [middleFour]
    | inr i =>
      simp [tensorRoute, middleFour]
  | inr a =>
    show ucTensor π₁ π₃ (.inr a) >>= _
        = ucTensor (hcompProt π₁ π₂) (hcompProt π₃ π₄) (.inr a) >>= _
    rw [ucTensor_inr, ucTensor_inr]
    show _ = (hcompProt π₃ π₄ a >>= _) >>= _
    simp only [hcompProt, bind_assoc, pure_bind]
    refine bind_congr fun y => ?_
    cases y with
    | inl m =>
      show ucTensor π₂ π₄ (.inr m) >>= _ = _
      rw [ucTensor_inr]
      simp only [tensorRoute, bind_assoc, pure_bind]
      refine bind_congr fun z => ?_
      cases z <;> simp [middleFour]
    | inr i =>
      simp [tensorRoute, middleFour]

end TensorBase

/-! ## Tensor sdist-stability: the monoidal congruence -/

section TensorMetric

variable {T : Type → Type} [UCMonadMetric T]

/-- **Tensor frame rule (right frame)**: tensoring with a fixed protocol
    `ρ` on the right does not increase `ucSdist`. The hypothesis `hPPL` is
    the left-component non-expansiveness of `ucMapSum`, mirroring
    `sdist_hcomp`'s `hcoPPL`; it holds for all concrete instances and is
    discharged for `SPComp` by `sdist_ucMapSum_right`. -/
theorem sdist_ucTensor_frame_right {a₁ b₁ I₁ a₂ b₂ I₂ : Type} {ε : ℝ≥0∞}
    {π₁ F₁ : a₁ → T (b₁ ⊕ I₁)} (ρ : a₂ → T (b₂ ⊕ I₂))
    (h : UCMonadMetric.ucSdist π₁ F₁ ≤ ε)
    (hPPL : UCMonadMetric.ucSdist (UCMonadBase.ucMapSum π₁ ρ)
      (UCMonadBase.ucMapSum F₁ ρ) ≤ UCMonadMetric.ucSdist π₁ F₁) :
    UCMonadMetric.ucSdist (ucTensor π₁ ρ) (ucTensor F₁ ρ) ≤ ε :=
  le_trans (le_trans
    (UCMonadMetric.ucSdist_comp_right _ _ (fun y => pure (tensorRoute y)))
    hPPL) h

/-- **Tensor frame rule (left frame)**: tensoring with a fixed protocol
    `ρ` on the left does not increase `ucSdist`. -/
theorem sdist_ucTensor_frame_left {a₁ b₁ I₁ a₂ b₂ I₂ : Type} {ε : ℝ≥0∞}
    (ρ : a₁ → T (b₁ ⊕ I₁)) {π₂ F₂ : a₂ → T (b₂ ⊕ I₂)}
    (h : UCMonadMetric.ucSdist π₂ F₂ ≤ ε)
    (hPPL : UCMonadMetric.ucSdist (UCMonadBase.ucMapSum ρ π₂)
      (UCMonadBase.ucMapSum ρ F₂) ≤ UCMonadMetric.ucSdist π₂ F₂) :
    UCMonadMetric.ucSdist (ucTensor ρ π₂) (ucTensor ρ F₂) ≤ ε :=
  le_trans (le_trans
    (UCMonadMetric.ucSdist_comp_right _ _ (fun y => pure (tensorRoute y)))
    hPPL) h

/-- **Tensor sdist-stability (two-sided)**: the tensor is a monoidal
    congruence for `ucSdist`, with grade addition. The two `hPPL`
    hypotheses are the componentwise non-expansiveness of `ucMapSum`
    (the monoidal counterpart of `sdist_hcomp`'s `hcoPPL`), discharged
    for `SPComp` in `sdist_ucTensor_SPComp` below. -/
theorem sdist_ucTensor {a₁ b₁ I₁ a₂ b₂ I₂ : Type} {ε₁ ε₂ : ℝ≥0∞}
    {π₁ F₁ : a₁ → T (b₁ ⊕ I₁)} {π₂ F₂ : a₂ → T (b₂ ⊕ I₂)}
    (h₁ : UCMonadMetric.ucSdist π₁ F₁ ≤ ε₁)
    (h₂ : UCMonadMetric.ucSdist π₂ F₂ ≤ ε₂)
    (hPPL₁ : UCMonadMetric.ucSdist (UCMonadBase.ucMapSum π₁ π₂)
      (UCMonadBase.ucMapSum F₁ π₂) ≤ UCMonadMetric.ucSdist π₁ F₁)
    (hPPL₂ : UCMonadMetric.ucSdist (UCMonadBase.ucMapSum F₁ π₂)
      (UCMonadBase.ucMapSum F₁ F₂) ≤ UCMonadMetric.ucSdist π₂ F₂) :
    UCMonadMetric.ucSdist (ucTensor π₁ π₂) (ucTensor F₁ F₂) ≤ ε₁ + ε₂ :=
  calc UCMonadMetric.ucSdist (ucTensor π₁ π₂) (ucTensor F₁ F₂)
      ≤ UCMonadMetric.ucSdist (UCMonadBase.ucMapSum π₁ π₂)
          (UCMonadBase.ucMapSum F₁ F₂) :=
        UCMonadMetric.ucSdist_comp_right _ _ (fun y => pure (tensorRoute y))
    _ ≤ UCMonadMetric.ucSdist (UCMonadBase.ucMapSum π₁ π₂)
          (UCMonadBase.ucMapSum F₁ π₂)
        + UCMonadMetric.ucSdist (UCMonadBase.ucMapSum F₁ π₂)
          (UCMonadBase.ucMapSum F₁ F₂) :=
        UCMonadMetric.ucSdist_triangle _ _ _
    _ ≤ ε₁ + ε₂ := add_le_add (le_trans hPPL₁ h₁) (le_trans hPPL₂ h₂)

end TensorMetric

/-! ## Discharging the hypotheses for SPComp -/

/-- `mapSum` is non-expansive in its second argument when the first is
    held fixed: the mirror of `sdist_ucMapSum_right` (ProtBicatBridge),
    via `sdist_mapSum_le` with the first pair equal. -/
theorem sdist_ucMapSum_left {α β γ δ : Type}
    (f : α → SPComp β) (g₁ g₂ : γ → SPComp δ) :
    sdist (mapSum f g₁) (mapSum f g₂) ≤ sdist g₁ g₂ :=
  calc sdist (mapSum f g₁) (mapSum f g₂)
      ≤ sdist f f ⊔ sdist g₁ g₂ := sdist_mapSum_le f f g₁ g₂ le_rfl le_rfl
    _ = 0 ⊔ sdist g₁ g₂ := by rw [sdist_self]
    _ = sdist g₁ g₂ := by simp

/-- **Tensor sdist-stability for SPComp, max form**: for the coproduct
    tensor the bound is the maximum `ε₁ ⊔ ε₂` — on any single input only
    one branch runs — strictly sharper than the generic `ε₁ + ε₂`.
    Unconditional: `sdist_mapSum_le` discharges both PPL hypotheses. -/
theorem sdist_ucTensor_SPComp_sup {a₁ b₁ I₁ a₂ b₂ I₂ : Type} {ε₁ ε₂ : ℝ≥0∞}
    {π₁ F₁ : a₁ → SPComp (b₁ ⊕ I₁)} {π₂ F₂ : a₂ → SPComp (b₂ ⊕ I₂)}
    (h₁ : sdist π₁ F₁ ≤ ε₁) (h₂ : sdist π₂ F₂ ≤ ε₂) :
    sdist (ucTensor π₁ π₂) (ucTensor F₁ F₂) ≤ ε₁ ⊔ ε₂ :=
  le_trans
    (UCMonadMetric.ucSdist_comp_right (T := SPComp) _ _
      (fun y => pure (tensorRoute y)))
    (sdist_mapSum_le π₁ F₁ π₂ F₂ h₁ h₂)

/-- **Tensor sdist-stability for SPComp** (unconditional, additive form):
    instantiates `sdist_ucTensor` with both PPL hypotheses discharged. -/
theorem sdist_ucTensor_SPComp {a₁ b₁ I₁ a₂ b₂ I₂ : Type} {ε₁ ε₂ : ℝ≥0∞}
    {π₁ F₁ : a₁ → SPComp (b₁ ⊕ I₁)} {π₂ F₂ : a₂ → SPComp (b₂ ⊕ I₂)}
    (h₁ : sdist π₁ F₁ ≤ ε₁) (h₂ : sdist π₂ F₂ ≤ ε₂) :
    sdist (ucTensor π₁ π₂) (ucTensor F₁ F₂) ≤ ε₁ + ε₂ :=
  le_trans (sdist_ucTensor_SPComp_sup h₁ h₂) (sup_le le_self_add le_add_self)

end UCMonad
