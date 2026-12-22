/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Category.StateObs
public import CatCryptCore.Crypto.Category.CoParaMonoidal
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Secure emulation over a monoidal category with a distance

Secure emulation in the sense of Farshim, Karvonen, Knispel, Kohlweiss and Wadler
(Definition III.4), graded, for the backdoored morphisms of a monoidal category `C` whose
hom-sets carry a distance that composition does not increase (`HomDist C`). A resource is a
1-cell of the coPara bicategory of `C`; the paper takes its source to be the tensor unit.

## Main definitions

* `SecEmulC d ε r f s`: the protocol `f` emulates the resource `s` from the resource `r` up
  to `ε`.
* `CoPara2ε d F G ε`: an approximate 2-cell of grade `ε`.
* `HomDist.ResTensorClosed d`: secure emulations at grade `0` between resources out of the unit
  are closed under the tensor.

## Main results

* `secEmulC_iff_coPara2ε`: secure emulation up to `ε` is the existence of an approximate 2-cell
  from the ideal to the real 1-cell (Theorem III.7 with its converse).
* `SecEmulC.id`, `SecEmulC.comp`: identities and sequential composition, grades adding
  (Theorem III.11).
* `SecEmulC.whisker`: Theorem III.12.
* `SecEmulC.congr`: Proposition III.6.
* `secEmulC_iff_of_isInitial`: out of an initial object, secure emulation is the existence of a
  map of parameters, at every grade.
* `SecEmulC.tensor`, `SecEmulC.tensorRes`: parallel composition for a tensor-stable distance
  over a symmetric monoidal category (Theorem III.11).
* `HomDist.resTensorClosed_of_tensorStable`, `HomDist.resTensorClosed_of_isInitial`: grade-`0`
  emulations of resources are closed under the tensor for a tensor-stable distance, and for every
  distance when the unit is initial.
* `SecEmulInC.comp`, `SecEmulInC.tensor`: sequential and parallel composition relative to a
  corruption model `CorruptionModelC`, grades adding.

## References

* P. Farshim, M. Karvonen, F. Knispel, M. Kohlweiss, P. Wadler, *UC, Categorically*,
  arXiv 2608.04521, Section III.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal
open CategoryTheory MonoidalCategory CatCrypt.Category
open CategoryTheory.Limits (IsInitial)

namespace CatCrypt.Crypto

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Secure emulation (Definition III.4, equation (III.5)), graded: every adversary `a` on the
backdoor of `f` after `r` has a simulator `b` on the backdoor of `s` at distance at most
`ε`. -/
def SecEmulC (d : HomDist C) (ε : ℝ≥0∞) {A X Y : CoParaObj C} (r : CoPara1 A X)
    (f : CoPara1 X Y) (s : CoPara1 A Y) : Prop :=
  ∀ (B : C) (a : (r.hcomp f).param ⟶ B), ∃ b : s.param ⟶ B,
    d.dist ((r.hcomp f).proc ≫ Y.out ◁ a) (s.proc ≫ Y.out ◁ b) ≤ ε

/-- An approximate 2-cell of grade `ε`: a reparametrisation under which the two parametric
maps are at distance at most `ε`. -/
structure CoPara2ε (d : HomDist C) {A Y : CoParaObj C} (F G : CoPara1 A Y) (ε : ℝ≥0∞) where
  /-- The parameter morphism. -/
  reparam : F.param ⟶ G.param
  /-- The triangle commutes up to `ε`. -/
  dist_le : d.dist (F.proc ≫ Y.out ◁ reparam) G.proc ≤ ε

variable {d : HomDist C} {ε ε₁ ε₂ : ℝ≥0∞} {A X Y Z : CoParaObj C}

/-- A 2-cell is an approximate 2-cell of grade `0`. -/
def _root_.CatCrypt.Category.CoPara2.toApprox {F G : CoPara1 A Y} (η : CoPara2 F G) :
    CoPara2ε d F G 0 where
  reparam := η.reparam
  dist_le := by
    simp [η.comm, d.dist_self]

/-- Vertical composition of approximate 2-cells, grades adding. -/
def CoPara2ε.vcomp {F G H : CoPara1 A Y} (η : CoPara2ε d F G ε₁) (θ : CoPara2ε d G H ε₂) :
    CoPara2ε d F H (ε₁ + ε₂) where
  reparam := η.reparam ≫ θ.reparam
  dist_le := by
    have h1 : F.proc ≫ Y.out ◁ (η.reparam ≫ θ.reparam) =
        (F.proc ≫ Y.out ◁ η.reparam) ≫ Y.out ◁ θ.reparam := by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [h1]
    calc d.dist _ H.proc
        ≤ d.dist ((F.proc ≫ Y.out ◁ η.reparam) ≫ Y.out ◁ θ.reparam) (G.proc ≫ Y.out ◁ θ.reparam)
          + d.dist (G.proc ≫ Y.out ◁ θ.reparam) H.proc := d.dist_triangle _ _ _
      _ ≤ ε₁ + ε₂ := add_le_add
          ((d.dist_comp_right_le _ _ _).trans η.dist_le) θ.dist_le

/-- An approximate 2-cell followed by a 2-cell, with the same grade. -/
def CoPara2ε.compCell {F G G' : CoPara1 A Y} (η : CoPara2ε d F G ε) (e : CoPara2 G G') :
    CoPara2ε d F G' ε where
  reparam := η.reparam ≫ e.reparam
  dist_le := by
    simpa [CoPara2ε.vcomp, CoPara2.toApprox] using (η.vcomp (d := d) e.toApprox).dist_le

/-- A 2-cell followed by an approximate 2-cell, with the same grade. -/
def CoPara2ε.cellComp {F F' G : CoPara1 A Y} (e : CoPara2 F' F) (η : CoPara2ε d F G ε) :
    CoPara2ε d F' G ε where
  reparam := e.reparam ≫ η.reparam
  dist_le := by
    simpa [CoPara2ε.vcomp, CoPara2.toApprox] using (e.toApprox (d := d)).vcomp η |>.dist_le

/-- Whiskering an approximate 2-cell by a 1-cell after it, with the same grade. -/
def CoPara2ε.wkRight {F F' : CoPara1 A X} (η : CoPara2ε d F F' ε) (G : CoPara1 X Y) :
    CoPara2ε d (F.hcomp G) (F'.hcomp G) ε where
  reparam := G.param ◁ η.reparam
  dist_le := by
    have h1 : (F.hcomp G).proc ≫ _ ◁ (G.param ◁ η.reparam) =
        (F.proc ≫ X.out ◁ η.reparam) ≫ (G.proc ▷ F'.param ≫ (α_ Y.out G.param F'.param).hom) := by
      dsimp only [CoPara1.hcomp]
      simp only [Category.assoc]
      grind [associator_naturality_right, whisker_exchange_assoc]
    have h2 : (F'.hcomp G).proc =
        F'.proc ≫ (G.proc ▷ F'.param ≫ (α_ Y.out G.param F'.param).hom) := by
      simp [CoPara1.hcomp]
    refine (congrArg₂ d.dist h1 h2).trans_le ?_
    exact (d.dist_comp_right_le _ _ _).trans η.dist_le

/-- Theorem III.7 (completeness of the dummy adversary) with its converse: secure emulation up
to `ε` is the existence of an approximate 2-cell of grade `ε` from the ideal to the real
1-cell. -/
theorem secEmulC_iff_coPara2ε {r : CoPara1 A X} {f : CoPara1 X Y} {s : CoPara1 A Y} :
    SecEmulC d ε r f s ↔ Nonempty (CoPara2ε d s (r.hcomp f) ε) := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h (r.hcomp f).param (𝟙 _)
    refine ⟨⟨b, ?_⟩⟩
    rw [d.dist_comm]
    have e : (r.hcomp f).proc ≫ Y.out ◁ 𝟙 (r.hcomp f).param = (r.hcomp f).proc := by
      rw [MonoidalCategory.whiskerLeft_id]
      exact Category.comp_id _
    rw [e] at hb
    exact hb
  · rintro ⟨η⟩ B a
    refine ⟨η.reparam ≫ a, ?_⟩
    have h1 : s.proc ≫ Y.out ◁ (η.reparam ≫ a) = (s.proc ≫ Y.out ◁ η.reparam) ≫ Y.out ◁ a := by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [h1, d.dist_comm]
    exact (d.dist_comp_right_le _ _ _).trans η.dist_le

/-- Out of an initial object, secure emulation holds at every grade exactly when a map of the
parameters exists: two morphisms out of an initial object are equal. -/
theorem secEmulC_iff_of_isInitial (hA : IsInitial A.out) {r : CoPara1 A X}
    {f : CoPara1 X Y} {s : CoPara1 A Y} :
    SecEmulC d ε r f s ↔ Nonempty (s.param ⟶ (r.hcomp f).param) := by
  refine ⟨fun h => ?_, fun ⟨b⟩ => secEmulC_iff_coPara2ε.2 ⟨⟨b, ?_⟩⟩⟩
  · obtain ⟨η⟩ := secEmulC_iff_coPara2ε.1 h
    exact ⟨η.reparam⟩
  · rw [hA.hom_ext (s.proc ≫ Y.out ◁ b) (r.hcomp f).proc, d.dist_self]
    exact zero_le

/-- Theorem III.11, identities: the identity 1-cell emulates every resource from itself. -/
theorem SecEmulC.id (d : HomDist C) (r : CoPara1 A X) : SecEmulC d 0 r (CoPara1.id X) r :=
  secEmulC_iff_coPara2ε.2 ⟨(Bicat.rightUnitorInv r).toApprox⟩

/-- Theorem III.11, sequential composition: the grades add. -/
theorem SecEmulC.comp {r : CoPara1 A X} {f : CoPara1 X Y} {s : CoPara1 A Y} {g : CoPara1 Y Z}
    {t : CoPara1 A Z} (h₁ : SecEmulC d ε₁ r f s) (h₂ : SecEmulC d ε₂ s g t) :
    SecEmulC d (ε₁ + ε₂) r (f.hcomp g) t := by
  obtain ⟨m₁⟩ := secEmulC_iff_coPara2ε.1 h₁
  obtain ⟨m₂⟩ := secEmulC_iff_coPara2ε.1 h₂
  have m := (m₂.vcomp (m₁.wkRight g)).vcomp (Bicat.assocHom r f g).toApprox
  refine secEmulC_iff_coPara2ε.2 ⟨⟨m.reparam, m.dist_le.trans ?_⟩⟩
  rw [add_zero, add_comm]

/-- Theorem III.12 (categorical universal composition): if the identity emulates `s` from
`r`, then every 1-cell `f` emulates `f` after `s` from `r`. -/
theorem SecEmulC.whisker {r s : CoPara1 A X} (h : SecEmulC d ε r (CoPara1.id X) s)
    (f : CoPara1 X Y) : SecEmulC d ε r f (s.hcomp f) := by
  obtain ⟨m⟩ := secEmulC_iff_coPara2ε.1 h
  have m' := m.vcomp (d := d) (Bicat.rightUnitorHom r).toApprox
  refine secEmulC_iff_coPara2ε.2 ⟨⟨(m'.wkRight f).reparam, (m'.wkRight f).dist_le.trans ?_⟩⟩
  rw [add_zero]

/-- Proposition III.6: secure emulation depends only on the classes of the three 1-cells up to
invertible 2-cells. -/
theorem SecEmulC.congr {r r' : CoPara1 A X} {f f' : CoPara1 X Y} {s s' : CoPara1 A Y}
    (hr : Nonempty (r ≅ r')) (hf : Nonempty (f ≅ f')) (hs : Nonempty (s ≅ s'))
    (h : SecEmulC d ε r f s) : SecEmulC d ε r' f' s' := by
  obtain ⟨m⟩ := secEmulC_iff_coPara2ε.1 h
  have m1 := (CoPara2.toApprox (d := d) (hs.some.inv : CoPara2 s' s)).vcomp m
  have m2 := m1.vcomp (CoPara2.toApprox (d := d) (Bicat.wkRight (hr.some.hom : CoPara2 r r') f))
  have m3 := m2.vcomp (CoPara2.toApprox (d := d) (Bicat.wkLeft r' (hf.some.hom : CoPara2 f f')))
  exact secEmulC_iff_coPara2ε.2 ⟨⟨m3.reparam, m3.dist_le.trans (by simp)⟩⟩

section Corruption

variable [BraidedCategory C]

/-- A corruption model ("D_real") over coPara: a class of 1-cells that contains the identities
and is closed under horizontal composition, the tensor and invertible 2-cells. -/
structure CorruptionModelC (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] where
  /-- The real protocols. -/
  real : ∀ {X Y : CoParaObj C}, CoPara1 X Y → Prop
  /-- Identities are real. -/
  id_mem : ∀ X : CoParaObj C, real (CoPara1.id X)
  /-- Horizontal composites of real protocols are real. -/
  hcomp_mem : ∀ {X Y Z : CoParaObj C} {P : CoPara1 X Y} {Q : CoPara1 Y Z},
    real P → real Q → real (P.hcomp Q)
  /-- Tensors of real protocols are real. -/
  tensor_mem : ∀ {X₁ Y₁ X₂ Y₂ : CoParaObj C} {P : CoPara1 X₁ Y₁} {Q : CoPara1 X₂ Y₂},
    real P → real Q → real (P.tensor Q)
  /-- The class is closed under invertible 2-cells. -/
  iso_mem : ∀ {X Y : CoParaObj C} {P Q : CoPara1 X Y}, Nonempty (P ≅ Q) → real P → real Q

/-- Secure emulation up to `ε` by a protocol of the corruption model `D`. -/
def SecEmulInC (D : CorruptionModelC C) (d : HomDist C) (ε : ℝ≥0∞) (r : CoPara1 A X)
    (f : CoPara1 X Y) (s : CoPara1 A Y) : Prop :=
  D.real f ∧ SecEmulC d ε r f s

/-- Theorem III.11 relative to a corruption model, identities. -/
theorem SecEmulInC.id (D : CorruptionModelC C) (d : HomDist C) (r : CoPara1 A X) :
    SecEmulInC D d 0 r (CoPara1.id X) r :=
  ⟨D.id_mem X, SecEmulC.id d r⟩

/-- Theorem III.11 relative to a corruption model, sequential composition: the grades add. -/
theorem SecEmulInC.comp (D : CorruptionModelC C) {r : CoPara1 A X} {f : CoPara1 X Y}
    {s : CoPara1 A Y} {g : CoPara1 Y Z} {t : CoPara1 A Z}
    (h₁ : SecEmulInC D d ε₁ r f s) (h₂ : SecEmulInC D d ε₂ s g t) :
    SecEmulInC D d (ε₁ + ε₂) r (f.hcomp g) t :=
  ⟨D.hcomp_mem h₁.1 h₂.1, h₁.2.comp h₂.2⟩

end Corruption

section Tensor

variable [SymmetricCategory C] {A₁ X₁ Y₁ A₂ X₂ Y₂ : CoParaObj C}

/-- The tensor of two approximate 2-cells, grades adding. -/
def CoPara2ε.tensor [d.TensorStable] {F F' : CoPara1 A₁ Y₁} {G G' : CoPara1 A₂ Y₂}
    (η : CoPara2ε d F F' ε₁)
    (θ : CoPara2ε d G G' ε₂) : CoPara2ε d (F.tensor G) (F'.tensor G') (ε₁ + ε₂) where
  reparam := η.reparam ⊗ₘ θ.reparam
  dist_le := by
    have key := tensorμ_natural (𝟙 Y₁.out) η.reparam (𝟙 Y₂.out) θ.reparam
    rw [id_tensorHom, id_tensorHom, id_tensorHom_id, id_tensorHom] at key
    have h1 : (F.tensor G).proc ≫ (Y₁.out ⊗ Y₂.out) ◁ (η.reparam ⊗ₘ θ.reparam) =
        ((F.proc ≫ Y₁.out ◁ η.reparam) ⊗ₘ (G.proc ≫ Y₂.out ◁ θ.reparam)) ≫
          tensorμ Y₁.out F'.param Y₂.out G'.param := by
      erw [CoPara1.tensor_proc, Category.assoc, ← key, tensorHom_comp_tensorHom_assoc]
    have h2 : (F'.tensor G').proc = (F'.proc ⊗ₘ G'.proc) ≫
        tensorμ Y₁.out F'.param Y₂.out G'.param := rfl
    refine (congrArg₂ d.dist h1 h2).trans_le ?_
    refine (d.dist_comp_right_le _ _ _).trans ((HomDist.TensorStable.dist_tensor_le _ _ _ _).trans
      (add_le_add η.dist_le θ.dist_le))

/-- Theorem III.11, parallel composition: the grades add for a tensor-stable distance. -/
theorem SecEmulC.tensor [d.TensorStable] {r₁ : CoPara1 A₁ X₁} {f₁ : CoPara1 X₁ Y₁}
    {s₁ : CoPara1 A₁ Y₁} {r₂ : CoPara1 A₂ X₂} {f₂ : CoPara1 X₂ Y₂} {s₂ : CoPara1 A₂ Y₂}
    (h₁ : SecEmulC d ε₁ r₁ f₁ s₁) (h₂ : SecEmulC d ε₂ r₂ f₂ s₂) :
    SecEmulC d (ε₁ + ε₂) (r₁.tensor r₂) (f₁.tensor f₂) (s₁.tensor s₂) := by
  obtain ⟨m₁⟩ := secEmulC_iff_coPara2ε.1 h₁
  obtain ⟨m₂⟩ := secEmulC_iff_coPara2ε.1 h₂
  have m := (m₁.tensor m₂).vcomp (d := d) (CoPara1.hcompTensorInv r₁ f₁ r₂ f₂).toApprox
  refine secEmulC_iff_coPara2ε.2 ⟨⟨m.reparam, m.dist_le.trans ?_⟩⟩
  rw [add_zero]

/-- Theorem III.11, parallel composition of resources out of the unit. -/
theorem SecEmulC.tensorRes [d.TensorStable] {r₁ : CoPara1 (CoParaObj.mk (𝟙_ C)) X₁}
    {f₁ : CoPara1 X₁ Y₁}
    {s₁ : CoPara1 (CoParaObj.mk (𝟙_ C)) Y₁} {r₂ : CoPara1 (CoParaObj.mk (𝟙_ C)) X₂}
    {f₂ : CoPara1 X₂ Y₂} {s₂ : CoPara1 (CoParaObj.mk (𝟙_ C)) Y₂}
    (h₁ : SecEmulC d ε₁ r₁ f₁ s₁) (h₂ : SecEmulC d ε₂ r₂ f₂ s₂) :
    SecEmulC d (ε₁ + ε₂) (r₁.tensorRes r₂) (f₁.tensor f₂) (s₁.tensorRes s₂) := by
  obtain ⟨m₁⟩ := secEmulC_iff_coPara2ε.1 h₁
  obtain ⟨m₂⟩ := secEmulC_iff_coPara2ε.1 h₂
  have m := (m₁.tensor m₂).vcomp (d := d) (CoPara1.hcompTensorInv r₁ f₁ r₂ f₂).toApprox
  refine secEmulC_iff_coPara2ε.2 ⟨⟨m.reparam, ?_⟩⟩
  have e1 : (s₁.tensorRes s₂).proc ≫ _ ◁ m.reparam =
      (λ_ (𝟙_ C)).inv ≫ ((s₁.tensor s₂).proc ≫ _ ◁ m.reparam) := by
    simp only [CoPara1.tensorRes_proc]
    exact Category.assoc _ _ _
  have e2 : ((r₁.tensorRes r₂).hcomp (f₁.tensor f₂)).proc =
      (λ_ (𝟙_ C)).inv ≫ (((r₁.tensor r₂).hcomp (f₁.tensor f₂))).proc := by
    simp only [CoPara1.hcomp_proc, CoPara1.tensorRes_proc]
    exact Category.assoc _ _ _
  refine (congrArg₂ d.dist e1 e2).trans_le ?_
  exact (d.dist_comp_left_le _ _ _).trans (m.dist_le.trans (by simp))

/-- Secure emulations at grade `0` between resources out of the unit are closed under the
tensor. A tensor-stable distance has this property, and so has every distance when the unit is
initial. -/
class HomDist.ResTensorClosed (d : HomDist C) : Prop where
  /-- The tensor of two secure emulations at grade `0` out of the unit is one. -/
  secEmulC_tensorRes : ∀ {X₁ Y₁ X₂ Y₂ : CoParaObj C} {r₁ : CoPara1 (CoParaObj.mk (𝟙_ C)) X₁}
    {f₁ : CoPara1 X₁ Y₁} {s₁ : CoPara1 (CoParaObj.mk (𝟙_ C)) Y₁}
    {r₂ : CoPara1 (CoParaObj.mk (𝟙_ C)) X₂} {f₂ : CoPara1 X₂ Y₂}
    {s₂ : CoPara1 (CoParaObj.mk (𝟙_ C)) Y₂},
    SecEmulC d 0 r₁ f₁ s₁ → SecEmulC d 0 r₂ f₂ s₂ →
      SecEmulC d 0 (r₁.tensorRes r₂) (f₁.tensor f₂) (s₁.tensorRes s₂)

/-- A tensor-stable distance has its secure emulations of resources closed under the tensor. -/
instance HomDist.resTensorClosed_of_tensorStable [d.TensorStable] :
    d.ResTensorClosed where
  secEmulC_tensorRes h₁ h₂ := by simpa only [add_zero] using h₁.tensorRes h₂

/-- When the unit is initial, every distance has its secure emulations of resources closed under
the tensor: secure emulation out of the unit is the existence of a map of parameters. -/
theorem HomDist.resTensorClosed_of_isInitial (d : HomDist C)
    (hI : IsInitial (𝟙_ C)) : d.ResTensorClosed where
  secEmulC_tensorRes {_ _ _ _ r₁ f₁ _ r₂ f₂ _} h₁ h₂ := by
    obtain ⟨b₁⟩ := (secEmulC_iff_of_isInitial (A := CoParaObj.mk (𝟙_ C)) hI).1 h₁
    obtain ⟨b₂⟩ := (secEmulC_iff_of_isInitial (A := CoParaObj.mk (𝟙_ C)) hI).1 h₂
    exact (secEmulC_iff_of_isInitial (A := CoParaObj.mk (𝟙_ C)) hI).2
      ⟨(b₁ ⊗ₘ b₂) ≫ (CoPara1.hcompTensorInv r₁ f₁ r₂ f₂).reparam⟩

/-- Theorem III.11 relative to a corruption model, parallel composition: the grades add for a
tensor-stable distance. -/
theorem SecEmulInC.tensor (D : CorruptionModelC C) [d.TensorStable] {r₁ : CoPara1 A₁ X₁}
    {f₁ : CoPara1 X₁ Y₁} {s₁ : CoPara1 A₁ Y₁} {r₂ : CoPara1 A₂ X₂} {f₂ : CoPara1 X₂ Y₂}
    {s₂ : CoPara1 A₂ Y₂} (h₁ : SecEmulInC D d ε₁ r₁ f₁ s₁) (h₂ : SecEmulInC D d ε₂ r₂ f₂ s₂) :
    SecEmulInC D d (ε₁ + ε₂) (r₁.tensor r₂) (f₁.tensor f₂) (s₁.tensor s₂) :=
  ⟨D.tensor_mem h₁.1 h₂.1, h₁.2.tensor h₂.2⟩

end Tensor

end CatCrypt.Crypto
