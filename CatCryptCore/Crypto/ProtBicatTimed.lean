/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCDialectica
public import CatCryptCore.Complexity.D.PriceSound
public import CatCryptCore.Crypto.UCParallelTimed
public import CatCryptCore.Category.ProtBicatApprox
public import CatCryptCore.Crypto.UCMonad.Transformers
public import CatCryptCore.XDijkstra.XTimedMonad
public import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Efficient 2-cells of the protocol bicategory

The 2-cells of `ProtBicat T` whose simulator has a time certificate, at the one-shot classical
level, and the Diller–Nahm realisers whose demand has bounded size and time.

## Main results

* `UCMonad.effBicategory`: the 2-cells of `ProtBicat T` whose simulator has a cost bound
  form a wide sub-bicategory.
* `UCMonad.ProtMor.eff_iff_nonempty_cert`: an exact 2-cell is efficient iff its simulator has a
  time certificate `SPKleisliCert`.
* `CatCrypt.Crypto.UCDialectica.EffRealiser.trans`: realisers that are sound and cost sound
  compose.

## The sub-bicategory

* `CategoryTheory.Bicategory.IsWideOn2Cells`, `Wide2Cells`, `Wide2Cells.bicategory`: a family of
  properties of 2-cells that contains the identities, unitors and associators and is closed under
  vertical composition and whiskering gives a bicategory with the same objects and 1-cells.
* `UCMonad.costBounded_pureMap`: a pure map has cost bound `0` in every `MonadCostModel`.
* `UCMonad.ProtMor.Eff`: the exact 2-cells whose simulator has a cost bound in a
  `MonadCostModel`. They contain the identities (`ProtMor.eff_id`), the unitors and the
  associators (`leftUnitorHom_eff`, `assocHom_eff` and their inverses) and are closed under
  vertical composition
  (`ProtMor.Eff.comp`) and whiskering (`ProtMor.Eff.wkLeft`, `ProtMor.Eff.wkRight`), so they
  form the wide sub-bicategory `UCMonad.EffBicat T` (`effProp_isWideOn2Cells`,
  `effBicategory`).
* `UCMonad.ProtMorε.Timed`: the approximate 2-cells of grade `(ε, t)`. Both components add under
  vertical and horizontal composition (`ProtMorε.Timed.vcomp`, `ProtMorε.Timed.hcomp`) and are
  kept by whiskering (`ProtMorε.Timed.wkLeft`, `ProtMorε.Timed.wkRight`) and by transport along
  a monad morphism that preserves cost bounds (`ProtMorε.Timed.liftM`).

## Certificates as data

* `CatCrypt.Core.SPKleisliCert`: a time certificate of a Kleisli arrow of `SPComp`, the costed
  tree, erasure equation and time bound that `derive_timed` produces and the boundedness of the
  families of continuation times of the trees, with the certificates of pure maps, binds and
  `mapSumSP`. `spKleisliTime_iff_costBounded` identifies `SPKleisliTime` with the cost bound
  of the query-cost model. `CatCrypt.Core.SPKleisliTime` is the existence of a
  certificate within a bound (`spKleisliTime_iff`).
* `UCMonad.ProtMor.eff_iff_nonempty_cert`: an exact 2-cell of `ProtBicat SPComp` is efficient
  iff its simulator has a certificate.

## Realisers with bounded demand

* `CatCrypt.Container.CostSound`: a Diller–Nahm morphism at which a challenge of time `n`
  demands at most `k n` challenges, each of time `p n`. It is closed under identity,
  composition with grade `(p₁ ∘ p₂, n ↦ k₂ n * k₁ (p₂ n))` and pairing; the additive
  (`AddGrade`) and polynomial (`PolyGrade`) grades are closed under composition.
* `costSoundAt_ucCompose`: the composition morphism of UC objects is cost sound at the shapes
  whose first simulator map is time bounded; `costSound_ucCompose_comp_pair` is the composite
  with a pairing of realisers.
* `EffRealiser`: a realiser that is quantitatively sound and cost sound, with
  `EffRealiser.emulates` and the transitivity `EffRealiser.trans`.

## Price-soundness along costed trees

* `CatCrypt.Complexity.D.PriceSoundT`: a Diller–Nahm morphism of clock objects bounds a costed
  probabilistic closure, with identity and composition; `PriceSoundT.of_priceSound` transports
  price-soundness along `CTree` to the costed trees `CTree.toTimed`.

## Resource maps of costed pullbacks

* `CatCrypt.Crypto.UCTransparent.TimeGrade`: the monoid of resource maps of costed pullbacks.
  The maps that keep the activation count are closed under composition
  (`TimeGrade.KeepsRounds.comp`); a multi-call hybrid is not among them
  (`MultiHybrid.not_keepsRounds_toCostedPullback`).

## Scope

A uniform bound `t` over all inputs excludes simulators whose step cost grows with their state
or with the size of the event. Those belong to the reactive setting, where the grade is a
`TimeGrade` and composition is `CostedPullback.comp`; no bicategory of reactive systems graded
by `TimeGrade` is defined here. The quantum instance needs a time assignment on the challenges
of `qucComposeQ` and a `MonadCostModel` instance of the quantum monad; neither is defined here.

## References

* J. Diller, W. Nahm, *Eine Variante zur Dialectica-Interpretation der Heyting-Arithmetik
  endlicher Typen*, 1974.
* S. Moss, T. von Glehn, *Dialectica models of type theory*, LICS 2018.
* R. Canetti, *Universally composable security*, J. ACM 2020.
-/

@[expose] public section

set_option autoImplicit false

universe u v w u₁ v₁ u₂ v₂ u₃ v₃

/-! ## Wide sub-bicategories on a property of 2-cells -/

namespace CategoryTheory.Bicategory

universe w₀ v₀ u₀

variable {B : Type u₀} [Bicategory.{w₀, v₀} B]

/-- A family of properties of 2-cells that contains the identities, the unitors and the
associators and is closed under vertical composition and both whiskerings. -/
class IsWideOn2Cells (W : ∀ a b : B, MorphismProperty (a ⟶ b)) : Prop where
  /-- The identity 2-cells have the property. -/
  id_mem : ∀ {a b : B} (f : a ⟶ b), W a b (𝟙 f)
  /-- The property is closed under vertical composition. -/
  comp_mem : ∀ {a b : B} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h),
    W a b η → W a b θ → W a b (η ≫ θ)
  /-- The property is closed under left whiskering. -/
  whiskerLeft_mem : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h),
    W b c η → W a c (f ◁ η)
  /-- The property is closed under right whiskering. -/
  whiskerRight_mem : ∀ {a b c : B} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c),
    W a b η → W a c (η ▷ h)
  /-- The associators have the property. -/
  associator_hom_mem : ∀ {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d),
    W a d (α_ f g h).hom
  /-- The inverse associators have the property. -/
  associator_inv_mem : ∀ {a b c d : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d),
    W a d (α_ f g h).inv
  /-- The left unitors have the property. -/
  leftUnitor_hom_mem : ∀ {a b : B} (f : a ⟶ b), W a b (λ_ f).hom
  /-- The inverse left unitors have the property. -/
  leftUnitor_inv_mem : ∀ {a b : B} (f : a ⟶ b), W a b (λ_ f).inv
  /-- The right unitors have the property. -/
  rightUnitor_hom_mem : ∀ {a b : B} (f : a ⟶ b), W a b (ρ_ f).hom
  /-- The inverse right unitors have the property. -/
  rightUnitor_inv_mem : ∀ {a b : B} (f : a ⟶ b), W a b (ρ_ f).inv

/-- The objects of the wide sub-bicategory on the 2-cells with the property `W`: the objects of
`B`. Its 1-cells are those of `B`. -/
structure Wide2Cells (W : ∀ a b : B, MorphismProperty (a ⟶ b)) where
  /-- The underlying object of `B`. -/
  obj : B

/-- A 2-cell of the wide sub-bicategory: a 2-cell of `B` with the property `W`. -/
@[ext]
structure Wide2Cells.Hom₂ (W : ∀ a b : B, MorphismProperty (a ⟶ b)) {a b : B}
    (f g : a ⟶ b) where
  /-- The underlying 2-cell of `B`. -/
  hom : f ⟶ g
  /-- The 2-cell has the property. -/
  property : W a b hom

variable {W : ∀ a b : B, MorphismProperty (a ⟶ b)} [IsWideOn2Cells W]

instance Wide2Cells.categoryStruct : CategoryStruct (Wide2Cells W) where
  Hom X Y := X.obj ⟶ Y.obj
  id X := 𝟙 X.obj
  comp f g := f ≫ g

/-- The hom-category of the wide sub-bicategory: a wide subcategory of the hom-category of
`B`. -/
instance Wide2Cells.homCategory (X Y : Wide2Cells W) : Category (X ⟶ Y) where
  Hom f g := Wide2Cells.Hom₂ W (a := X.obj) (b := Y.obj) f g
  id f := ⟨𝟙 f, IsWideOn2Cells.id_mem f⟩
  comp η θ := ⟨η.hom ≫ θ.hom, IsWideOn2Cells.comp_mem _ _ η.property θ.property⟩
  id_comp η := Wide2Cells.Hom₂.ext (Category.id_comp η.hom)
  comp_id η := Wide2Cells.Hom₂.ext (Category.comp_id η.hom)
  assoc η θ κ := Wide2Cells.Hom₂.ext (Category.assoc η.hom θ.hom κ.hom)

/-- The wide sub-bicategory on the 2-cells with the property `W`. The operations are those of
`B`, and the equations of `B` hold in it, since a 2-cell is determined by its underlying
2-cell of `B`. -/
instance Wide2Cells.bicategory : Bicategory (Wide2Cells W) where
  homCategory := Wide2Cells.homCategory
  whiskerLeft f _ _ η :=
    ⟨Bicategory.whiskerLeft (B := B) f η.hom, IsWideOn2Cells.whiskerLeft_mem _ _ η.property⟩
  whiskerRight η h :=
    ⟨Bicategory.whiskerRight (B := B) η.hom h, IsWideOn2Cells.whiskerRight_mem _ _ η.property⟩
  associator f g h :=
    { hom := ⟨(Bicategory.associator (B := B) f g h).hom,
        IsWideOn2Cells.associator_hom_mem _ _ _⟩
      inv := ⟨(Bicategory.associator (B := B) f g h).inv,
        IsWideOn2Cells.associator_inv_mem _ _ _⟩
      hom_inv_id := Wide2Cells.Hom₂.ext (Iso.hom_inv_id _)
      inv_hom_id := Wide2Cells.Hom₂.ext (Iso.inv_hom_id _) }
  leftUnitor f :=
    { hom := ⟨(Bicategory.leftUnitor (B := B) f).hom, IsWideOn2Cells.leftUnitor_hom_mem _⟩
      inv := ⟨(Bicategory.leftUnitor (B := B) f).inv, IsWideOn2Cells.leftUnitor_inv_mem _⟩
      hom_inv_id := Wide2Cells.Hom₂.ext (Iso.hom_inv_id _)
      inv_hom_id := Wide2Cells.Hom₂.ext (Iso.inv_hom_id _) }
  rightUnitor f :=
    { hom := ⟨(Bicategory.rightUnitor (B := B) f).hom, IsWideOn2Cells.rightUnitor_hom_mem _⟩
      inv := ⟨(Bicategory.rightUnitor (B := B) f).inv, IsWideOn2Cells.rightUnitor_inv_mem _⟩
      hom_inv_id := Wide2Cells.Hom₂.ext (Iso.hom_inv_id _)
      inv_hom_id := Wide2Cells.Hom₂.ext (Iso.inv_hom_id _) }
  whiskerLeft_id f g := Wide2Cells.Hom₂.ext (Bicategory.whiskerLeft_id (B := B) f g)
  whiskerLeft_comp f _ _ _ η θ :=
    Wide2Cells.Hom₂.ext (Bicategory.whiskerLeft_comp (B := B) f η.hom θ.hom)
  id_whiskerLeft η := Wide2Cells.Hom₂.ext (Bicategory.id_whiskerLeft (B := B) η.hom)
  comp_whiskerLeft f g _ _ η :=
    Wide2Cells.Hom₂.ext (Bicategory.comp_whiskerLeft (B := B) f g η.hom)
  id_whiskerRight f g := Wide2Cells.Hom₂.ext (Bicategory.id_whiskerRight (B := B) f g)
  comp_whiskerRight η θ i :=
    Wide2Cells.Hom₂.ext (Bicategory.comp_whiskerRight (B := B) η.hom θ.hom i)
  whiskerRight_id η := Wide2Cells.Hom₂.ext (Bicategory.whiskerRight_id (B := B) η.hom)
  whiskerRight_comp η g h :=
    Wide2Cells.Hom₂.ext (Bicategory.whiskerRight_comp (B := B) η.hom g h)
  whisker_assoc f _ _ η h :=
    Wide2Cells.Hom₂.ext (Bicategory.whisker_assoc (B := B) f η.hom h)
  whisker_exchange η θ :=
    Wide2Cells.Hom₂.ext (Bicategory.whisker_exchange (B := B) η.hom θ.hom)
  pentagon f g h i := Wide2Cells.Hom₂.ext (Bicategory.pentagon (B := B) f g h i)
  triangle f g := Wide2Cells.Hom₂.ext (Bicategory.triangle (B := B) f g)

end CategoryTheory.Bicategory

/-! ## The one-shot bicategory -/

namespace UCMonad

open CategoryTheory
open scoped ENNReal

/-- A pure map has cost bound `0`. -/
theorem costBounded_pureMap {T : Type → Type} [UCMonadBase T] [MonadCostModel T] {α β : Type}
    (h : α → β) : costBounded 0 (fun a => (pure (h a) : T β)) := by
  unfold costBounded
  calc cost (fun a => (pure (h a) : T β)) ≤ cost (pure : β → T β) := cost_precomp h
    _ = ((0 : ℕ) : WithTop ℕ) := by simp [cost_pure]

section Exact

variable {T : Type → Type} [UCMonadBase T] [MonadCostModel T]

/-- An exact 2-cell is efficient when its simulator has a cost bound. -/
def ProtMor.Eff {hon out : Type} {P Q : ProtObj T hon out} (f : ProtMor P Q) : Prop :=
  ∃ t, costBounded t f.sim

theorem ProtMor.eff_id {hon out : Type} (P : ProtObj T hon out) : (protMor_id P).Eff :=
  ⟨0, costBounded_pureMap id⟩

theorem ProtMor.Eff.comp {hon out : Type} {P Q R : ProtObj T hon out} {f : ProtMor P Q}
    {g : ProtMor Q R} (hf : f.Eff) (hg : g.Eff) : (protMor_comp f g).Eff := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨t, ht⟩ := hg
  exact ⟨s + t, costBounded_bind hs ht⟩

theorem ProtMor.Eff.wkLeft {a b c : Type} (P : ProtObj T a b) {Q₁ Q₂ : ProtObj T b c}
    {θ : ProtMor Q₁ Q₂} (h : θ.Eff) : (UCMonad.wkLeft P θ).Eff := by
  obtain ⟨t, ht⟩ := h
  exact ⟨max 0 t, costBounded_mapSum (costBounded_pureMap id) ht⟩

theorem ProtMor.Eff.wkRight {a b c : Type} {P₁ P₂ : ProtObj T a b} {η : ProtMor P₁ P₂}
    (h : η.Eff) (Q : ProtObj T b c) : (UCMonad.wkRight η Q).Eff := by
  obtain ⟨t, ht⟩ := h
  exact ⟨max t 0, costBounded_mapSum ht (costBounded_pureMap id)⟩

omit [MonadCostModel T] in
/-- The simulator of the left unitor is a pure map. -/
theorem leftUnitorHom_sim_pure {a b : Type} (P : ProtObj T a b) :
    (leftUnitorHom P).sim = fun x => pure (Sum.elim Empty.elim id x) := by
  funext x
  rcases x with x | i
  · exact x.elim
  · rfl

omit [MonadCostModel T] in
/-- The simulator of the right unitor is a pure map. -/
theorem rightUnitorHom_sim_pure {a b : Type} (P : ProtObj T a b) :
    (rightUnitorHom P).sim = fun x => pure (Sum.elim id Empty.elim x) := by
  funext x
  rcases x with i | x
  · rfl
  · exact x.elim

omit [MonadCostModel T] in
/-- The simulator of the associator is a pure map. -/
theorem assocHom_sim_pure {a b c d : Type} (P : ProtObj T a b) (Q : ProtObj T b c)
    (R : ProtObj T c d) : (assocHom P Q R).sim = fun x =>
      pure (Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (Sum.inr ∘ Sum.inr) x) := by
  funext x
  rcases x with (i | j) | k <;> rfl

omit [MonadCostModel T] in
/-- The simulator of the inverse associator is a pure map. -/
theorem assocInv_sim_pure {a b c d : Type} (P : ProtObj T a b) (Q : ProtObj T b c)
    (R : ProtObj T c d) : (assocInv P Q R).sim = fun x =>
      pure (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.inl ∘ Sum.inr) Sum.inr) x) := by
  funext x
  rcases x with i | j | k <;> rfl

theorem leftUnitorHom_eff {a b : Type} (P : ProtObj T a b) : (leftUnitorHom P).Eff :=
  ⟨0, leftUnitorHom_sim_pure P ▸ costBounded_pureMap _⟩

theorem leftUnitorInv_eff {a b : Type} (P : ProtObj T a b) : (leftUnitorInv P).Eff :=
  ⟨0, costBounded_pureMap Sum.inr⟩

theorem rightUnitorHom_eff {a b : Type} (P : ProtObj T a b) : (rightUnitorHom P).Eff :=
  ⟨0, rightUnitorHom_sim_pure P ▸ costBounded_pureMap _⟩

theorem rightUnitorInv_eff {a b : Type} (P : ProtObj T a b) : (rightUnitorInv P).Eff :=
  ⟨0, costBounded_pureMap Sum.inl⟩

theorem assocHom_eff {a b c d : Type} (P : ProtObj T a b) (Q : ProtObj T b c)
    (R : ProtObj T c d) : (assocHom P Q R).Eff :=
  ⟨0, assocHom_sim_pure P Q R ▸ costBounded_pureMap _⟩

theorem assocInv_eff {a b c d : Type} (P : ProtObj T a b) (Q : ProtObj T b c)
    (R : ProtObj T c d) : (assocInv P Q R).Eff :=
  ⟨0, assocInv_sim_pure P Q R ▸ costBounded_pureMap _⟩

/-- The efficient 2-cells of a hom-category of `ProtBicat T`. -/
def effProp (a b : ProtBicat T) : MorphismProperty (a ⟶ b) := fun _ _ f => ProtMor.Eff f

/-- The efficient 2-cells contain the identities and are closed under vertical composition. -/
instance effProp_isMultiplicative (a b : ProtBicat T) :
    (effProp (T := T) a b).IsMultiplicative where
  id_mem P := ProtMor.eff_id P
  comp_mem _ _ hf hg := ProtMor.Eff.comp hf hg

/-- The efficient 2-cells contain the identities, the unitors and the associators, and are closed
under vertical composition and both whiskerings. -/
instance effProp_isWideOn2Cells :
    Bicategory.IsWideOn2Cells (B := ProtBicat T) (effProp (T := T)) where
  id_mem P := ProtMor.eff_id P
  comp_mem _ _ hf hg := ProtMor.Eff.comp hf hg
  whiskerLeft_mem P _ _ _ h := ProtMor.Eff.wkLeft P h
  whiskerRight_mem _ Q h := ProtMor.Eff.wkRight h Q
  associator_hom_mem P Q R := assocHom_eff P Q R
  associator_inv_mem P Q R := assocInv_eff P Q R
  leftUnitor_hom_mem P := leftUnitorHom_eff P
  leftUnitor_inv_mem P := leftUnitorInv_eff P
  rightUnitor_hom_mem P := rightUnitorHom_eff P
  rightUnitor_inv_mem P := rightUnitorInv_eff P

/-- The objects of the bicategory of efficient 2-cells: those of `ProtBicat T`. Its 1-cells are
the protocol objects and its 2-cells the protocol morphisms whose simulator has a cost
bound. -/
abbrev EffBicat (T : Type → Type) [UCMonadBase T] [MonadCostModel T] : Type 1 :=
  Bicategory.Wide2Cells (B := ProtBicat T) (effProp (T := T))

/-- The efficient 2-cells form a wide sub-bicategory of `ProtBicat T`. -/
noncomputable instance effBicategory : Bicategory (EffBicat T) :=
  Bicategory.Wide2Cells.bicategory

end Exact

section Approx

variable {T : Type → Type} [UCMonadMetric T] [MonadCostModel T]

/-- An approximate 2-cell has time `t` when its simulator has cost bound `t`. The grade of the
2-cell is the pair `(ε, t)`. -/
def ProtMorε.Timed {hon out : Type} {P Q : ProtObj T hon out} {ε : ℝ≥0∞}
    (f : ProtMorε P Q ε) (t : ℕ) : Prop :=
  costBounded t f.sim

theorem ProtMorε.timed_id {hon out : Type} (P : ProtObj T hon out) :
    (ProtMorε.id P).Timed 0 :=
  costBounded_pureMap _root_.id

theorem ProtMorε.Timed.mono {hon out : Type} {P Q : ProtObj T hon out} {ε ε' : ℝ≥0∞}
    {f : ProtMorε P Q ε} {s t : ℕ} (h : f.Timed s) (hε : ε ≤ ε') (hst : s ≤ t) :
    (f.mono hε).Timed t :=
  costBounded_mono hst h

theorem ProtMorε.Timed.vcomp {hon out : Type} {P Q R : ProtObj T hon out} {ε₁ ε₂ : ℝ≥0∞}
    {f : ProtMorε P Q ε₁} {g : ProtMorε Q R ε₂} {s t : ℕ} (hf : f.Timed s) (hg : g.Timed t) :
    (f.vcomp g).Timed (s + t) :=
  costBounded_bind hf hg

theorem ProtMorε.Timed.wkRight {a b c : Type} {P₁ P₂ : ProtObj T a b} {ε : ℝ≥0∞}
    {η : ProtMorε P₁ P₂ ε} {t : ℕ} (h : η.Timed t) (Q : ProtObj T b c) :
    (η.wkRight Q).Timed t :=
  costBounded_mono (by simp) (costBounded_mapSum h (costBounded_pureMap _root_.id))

theorem ProtMorε.Timed.wkLeft {a b c : Type} (P : ProtObj T a b) {Q₁ Q₂ : ProtObj T b c}
    {ε : ℝ≥0∞} {θ : ProtMorε Q₁ Q₂ ε} {t : ℕ} (h : θ.Timed t)
    (hcoPPL : ∀ (f₁ f₂ : b → T (c ⊕ Q₂.iface)) (g : P.iface → T P.iface),
      UCMonadMetric.ucSdist (UCMonadBase.ucMapSum f₁ g)
        (UCMonadBase.ucMapSum f₂ g) ≤ UCMonadMetric.ucSdist f₁ f₂) :
    (ProtMorε.wkLeft P θ hcoPPL).Timed t :=
  costBounded_mono (by simp) (costBounded_mapSum (costBounded_pureMap _root_.id) h)

theorem ProtMorε.Timed.hcomp {a b c : Type} {P₁ P₂ : ProtObj T a b} {Q₁ Q₂ : ProtObj T b c}
    {ε₁ ε₂ : ℝ≥0∞} {η : ProtMorε P₁ P₂ ε₁} {θ : ProtMorε Q₁ Q₂ ε₂} {s t : ℕ}
    (hη : η.Timed s) (hθ : θ.Timed t)
    (hcoPPL : ∀ (f₁ f₂ : b → T (c ⊕ Q₂.iface)) (g : P₂.iface → T P₂.iface),
      UCMonadMetric.ucSdist (UCMonadBase.ucMapSum f₁ g)
        (UCMonadBase.ucMapSum f₂ g) ≤ UCMonadMetric.ucSdist f₁ f₂) :
    (η.hcomp θ hcoPPL).Timed (s + t) :=
  ProtMorε.Timed.vcomp (hη.wkRight Q₁) (ProtMorε.Timed.wkLeft P₂ hθ hcoPPL)

theorem ProtMor.toApprox_timed {hon out : Type} {P Q : ProtObj T hon out} {f : ProtMor P Q}
    {t : ℕ} (h : costBounded t f.sim) : f.toApprox.Timed t :=
  h

/-- Transport along a monad morphism that preserves cost bounds: the lifted simulator of
`ProtMorε.liftM` keeps its bound. -/
theorem ProtMorε.Timed.liftM {T' : Type → Type} [UCMonadMetric T'] [MonadCostModel T']
    (η : UCMonadMorphism T T')
    (hη : ∀ {α β : Type} (f : α → T β) (t : ℕ), costBounded t f →
      costBounded t (fun a => η.lift (f a)))
    {hon out : Type} {P Q : ProtObj T hon out} {ε : ℝ≥0∞} {m : ProtMorε P Q ε} {t : ℕ}
    (h : m.Timed t) : costBounded t (fun i => η.lift (m.sim i)) :=
  hη _ _ h

end Approx

end UCMonad

/-! ## The time predicate of `SPComp` -/

namespace CatCrypt.Core

/-- The arrow `f` has a costed tree erasing to it whose time is at most `t` on every input and
which has bounded families of continuation times (`SPTree.Timed.TimeBdd`), so that its time is
its worst-case time. -/
def SPKleisliTime {α β : Type} (f : α → SPComp β) (t : ℕ) : Prop :=
  ∃ F : α → ℕ × SPTree.Timed β, (∀ a, (F a).2.erase.compile = f a) ∧
    (∀ a, SPTree.Timed.stepTime (F a) ≤ t) ∧ ∀ a, (F a).2.TimeBdd

/-- A time certificate of a Kleisli arrow of `SPComp`, as data: a costed tree at each input, its
erasure equation, a bound on the time of the trees and the boundedness of their families of
continuation times. The first three are the components that `derive_timed` produces for a
definition. -/
structure SPKleisliCert {α β : Type} (f : α → SPComp β) where
  /-- The costed tree at each input. -/
  tree : α → ℕ × SPTree.Timed β
  /-- The costed tree erases to the arrow. -/
  erases : ∀ a, (tree a).2.erase.compile = f a
  /-- The time bound. -/
  time : ℕ
  /-- The time of each costed tree is at most the bound. -/
  time_le : ∀ a, SPTree.Timed.stepTime (tree a) ≤ time
  /-- The costed trees have bounded families of continuation times. -/
  timeBdd : ∀ a, (tree a).2.TimeBdd

namespace SPKleisliCert

variable {α β γ δ : Type}

/-- The certificate of a pure map: a leaf at time `0`. -/
noncomputable def pureMap (h : α → β) : SPKleisliCert (fun a => SPComp.pure (h a)) where
  tree a := (0, .ret (h a))
  erases a := by
    simp only [SPTree.Timed.erase_ret, SPTree.compile_ret]
  time := 0
  time_le a := by
    simp [SPTree.Timed.stepTime, SPTree.Timed.time_ret]
  timeBdd a := SPTree.Timed.timeBdd_ret (h a)

/-- The certificate of a Kleisli composite: the costed bind of the trees; the bounds add. -/
noncomputable def bind {f : α → SPComp β} {g : β → SPComp γ} (cf : SPKleisliCert f) (cg : SPKleisliCert g) :
    SPKleisliCert (fun a => SPComp.bind (f a) g) where
  tree a := SPTree.Timed.delay (cf.tree a).1 ((cf.tree a).2.bind cg.tree)
  erases a := by
    simp only [SPTree.Timed.delay]
    rw [SPTree.Timed.erase_bind, SPTree.compile_bind, cf.erases]
    exact congrArg _ (funext cg.erases)
  time := cf.time + cg.time
  time_le a := by
    have h1 := SPTree.Timed.stepTime_bind_le (cf.tree a).2 cg.tree cg.time cg.time_le
    have h2 := cf.time_le a
    rw [SPTree.Timed.stepTime_delay]
    simp only [SPTree.Timed.stepTime] at h1 h2 ⊢
    omega
  timeBdd a := SPTree.Timed.TimeBdd.bind (cf.timeBdd a) cg.timeBdd cg.time_le

/-- The certificate of `mapSumSP`: the tree of the component, with the injection at its leaves;
the bound is the maximum of the bounds. -/
noncomputable def mapSum {f : α → SPComp β} {g : γ → SPComp δ} (cf : SPKleisliCert f)
    (cg : SPKleisliCert g) : SPKleisliCert (UCMonad.mapSumSP f g) where
  tree := Sum.elim
    (fun a => SPTree.Timed.delay (cf.tree a).1
      ((cf.tree a).2.bind fun b => (0, .ret (Sum.inl b))))
    (fun c => SPTree.Timed.delay (cg.tree c).1
      ((cg.tree c).2.bind fun d => (0, .ret (Sum.inr d))))
  erases x := by
    rcases x with a | c
    · simp only [Sum.elim_inl, SPTree.Timed.delay, UCMonad.mapSumSP_inl, SPComp.map]
      rw [SPTree.Timed.erase_bind, SPTree.compile_bind, cf.erases]
      simp only [SPTree.Timed.erase_ret, SPTree.compile_ret]
    · simp only [Sum.elim_inr, SPTree.Timed.delay, UCMonad.mapSumSP_inr, SPComp.map]
      rw [SPTree.Timed.erase_bind, SPTree.compile_bind, cg.erases]
      simp only [SPTree.Timed.erase_ret, SPTree.compile_ret]
  time := max cf.time cg.time
  time_le x := by
    rcases x with a | c
    · have h1 := SPTree.Timed.bind_ret_stepTime_le (cf.tree a) (Sum.inl (β := δ))
      have h2 := cf.time_le a
      simp only [Sum.elim_inl, SPTree.Timed.stepTime_delay]
      omega
    · have h1 := SPTree.Timed.bind_ret_stepTime_le (cg.tree c) (Sum.inr (α := β))
      have h2 := cg.time_le c
      simp only [Sum.elim_inr, SPTree.Timed.stepTime_delay]
      omega
  timeBdd x := by
    rcases x with a | c
    · exact SPTree.Timed.TimeBdd.bind (T := 0) (cf.timeBdd a) (fun _ => SPTree.Timed.timeBdd_ret _)
        (fun _ => by simp [SPTree.Timed.stepTime, SPTree.Timed.time_ret])
    · exact SPTree.Timed.TimeBdd.bind (T := 0) (cg.timeBdd c) (fun _ => SPTree.Timed.timeBdd_ret _)
        (fun _ => by simp [SPTree.Timed.stepTime, SPTree.Timed.time_ret])

/-- A certificate of an arrow is a certificate of an equal arrow. -/
def congr {f g : α → SPComp β} (e : f = g) (c : SPKleisliCert g) : SPKleisliCert f where
  tree := c.tree
  erases a := (c.erases a).trans (congrFun e a).symm
  time := c.time
  time_le := c.time_le
  timeBdd := c.timeBdd

end SPKleisliCert

/-- The time predicate is the existence of a certificate within the bound. -/
theorem spKleisliTime_iff {α β : Type} {f : α → SPComp β} {t : ℕ} :
    SPKleisliTime f t ↔ ∃ c : SPKleisliCert f, c.time ≤ t :=
  ⟨fun ⟨F, hF, ht, hb⟩ => ⟨⟨F, hF, t, ht, hb⟩, le_rfl⟩,
    fun ⟨c, hc⟩ => ⟨c.tree, c.erases, fun a => (c.time_le a).trans hc, c.timeBdd⟩⟩

theorem SPKleisliTime.mono {α β : Type} {f : α → SPComp β} {s t : ℕ} (h : SPKleisliTime f s)
    (hst : s ≤ t) : SPKleisliTime f t := by
  obtain ⟨F, hF, hs, hb⟩ := h
  exact ⟨F, hF, fun a => (hs a).trans hst, hb⟩

theorem SPKleisliTime.pureMap {α β : Type} (h : α → β) :
    SPKleisliTime (fun a => SPComp.pure (h a)) 0 :=
  spKleisliTime_iff.2 ⟨.pureMap h, le_rfl⟩

theorem SPKleisliTime.bind {α β γ : Type} {f : α → SPComp β} {g : β → SPComp γ} {s t : ℕ}
    (hf : SPKleisliTime f s) (hg : SPKleisliTime g t) :
    SPKleisliTime (fun a => SPComp.bind (f a) g) (s + t) := by
  obtain ⟨cf, hcf⟩ := spKleisliTime_iff.1 hf
  obtain ⟨cg, hcg⟩ := spKleisliTime_iff.1 hg
  exact spKleisliTime_iff.2 ⟨cf.bind cg, Nat.add_le_add hcf hcg⟩

theorem SPKleisliTime.mapSum {α β γ δ : Type} {f : α → SPComp β} {g : γ → SPComp δ} {s t : ℕ}
    (hf : SPKleisliTime f s) (hg : SPKleisliTime g t) :
    SPKleisliTime (UCMonad.mapSumSP f g) (max s t) := by
  obtain ⟨cf, hcf⟩ := spKleisliTime_iff.1 hf
  obtain ⟨cg, hcg⟩ := spKleisliTime_iff.1 hg
  exact spKleisliTime_iff.2 ⟨cf.mapSum cg, max_le_max hcf hcg⟩

/-- The time predicate of `SPComp` is the cost bound of the query-cost model: an arrow has a
costed tree family with bounded families of continuation times within `t` iff its cost is at
most `t`. -/
theorem spKleisliTime_iff_costBounded {α β : Type} (f : α → SPComp β) (t : ℕ) :
    SPKleisliTime f t ↔ UCMonad.costBounded (T := SPComp) t f := by
  have h := XDijkstra.costBounded_timeCostModel_iff f t
  rw [XDijkstra.timeCostModel_eq] at h
  rw [h]
  constructor
  · rintro ⟨F, hF, ht, hb⟩
    exact ⟨fun a => ⟨F a, ht a, hb a⟩, hF⟩
  · rintro ⟨k, hk⟩
    exact ⟨fun a => (k a).tree, hk, fun a => (k a).stepTime_le, fun a => (k a).timeBdd⟩

end CatCrypt.Core

/-! ## Certificates of efficient 2-cells of `ProtBicat SPComp` -/

namespace UCMonad

open CatCrypt.Core

/-- An exact 2-cell of `ProtBicat SPComp` is efficient iff its simulator has a time
certificate `SPKleisliCert` (through `spKleisliTime_iff_costBounded`). -/
theorem ProtMor.eff_iff_nonempty_cert {hon out : Type} {P Q : ProtObj SPComp hon out}
    (f : ProtMor P Q) : f.Eff ↔ Nonempty (SPKleisliCert f.sim) := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨c, -⟩ := spKleisliTime_iff.1 ((spKleisliTime_iff_costBounded _ _).2 ht)
    exact ⟨c⟩
  · rintro ⟨c⟩
    exact ⟨c.time, (spKleisliTime_iff_costBounded _ _).1 (spKleisliTime_iff.2 ⟨c, le_rfl⟩)⟩

end UCMonad

/-! ## Realisers with bounded demand -/

namespace CatCrypt.Container

open PFunctor

/-- A time assignment on the positions of a container: the challenge has a time certificate with
the given bound. -/
abbrev TimeOf (P : PFunctor.{u, v}) : Type (max u v) := ∀ a, P.B a → ℕ → Prop

section Cost

variable {P : PFunctor.{u₁, v₁}} {Q : PFunctor.{u₂, v₂}} {R : PFunctor.{u₃, v₃}}

/-- Cost soundness at the shape `u`: a target position of time `n` demands at most `k n`
source positions, each of time `p n`. -/
def CostSoundAt (σ : TimeOf P) (τ : TimeOf Q) (p k : ℕ → ℕ) (g : DNLens P Q) (u : P.A) : Prop :=
  ∀ y n, τ (g.toFunA u) y n →
    Multiset.card (g.toFunB u y) ≤ k n ∧ ∀ x ∈ g.toFunB u y, σ u x (p n)

/-- Cost soundness at every shape. -/
def CostSound (σ : TimeOf P) (τ : TimeOf Q) (p k : ℕ → ℕ) (g : DNLens P Q) : Prop :=
  ∀ u, CostSoundAt σ τ p k g u

theorem CostSound.id (σ : TimeOf P) : CostSound σ σ id (fun _ => 1) (DNLens.id P) := by
  intro u y n h
  refine ⟨(Multiset.card_singleton y).le, fun x hx => ?_⟩
  rw [Multiset.mem_singleton.1 hx]
  exact h

/-- Cost soundness at a shape composes: the times compose and the sizes multiply. -/
theorem CostSoundAt.comp {σ : TimeOf P} {τ : TimeOf Q} {ρ : TimeOf R} {p₁ k₁ p₂ k₂ : ℕ → ℕ}
    {f : DNLens P Q} {g : DNLens Q R} {u : P.A} (hf : CostSoundAt σ τ p₁ k₁ f u)
    (hg : CostSoundAt τ ρ p₂ k₂ g (f.toFunA u)) :
    CostSoundAt σ ρ (p₁ ∘ p₂) (fun n => k₂ n * k₁ (p₂ n)) (DNLens.comp g f) u := by
  intro z n hz
  obtain ⟨hk, hall⟩ := hg z n hz
  refine ⟨?_, ?_⟩
  · change Multiset.card ((g.toFunB (f.toFunA u) z).bind (f.toFunB u)) ≤ k₂ n * k₁ (p₂ n)
    rw [Multiset.card_bind]
    refine (Multiset.sum_le_card_nsmul _ (k₁ (p₂ n)) ?_).trans ?_
    · intro c hc
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hc
      exact (hf y _ (hall y hy)).1
    · rw [Multiset.card_map, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hk
  · intro x hx
    change x ∈ (g.toFunB (f.toFunA u) z).bind (f.toFunB u) at hx
    obtain ⟨y, hy, hxy⟩ := Multiset.mem_bind.1 hx
    exact (hf y _ (hall y hy)).2 x hxy

theorem CostSound.comp {σ : TimeOf P} {τ : TimeOf Q} {ρ : TimeOf R} {p₁ k₁ p₂ k₂ : ℕ → ℕ}
    {f : DNLens P Q} {g : DNLens Q R} (hf : CostSound σ τ p₁ k₁ f)
    (hg : CostSound τ ρ p₂ k₂ g) :
    CostSound σ ρ (p₁ ∘ p₂) (fun n => k₂ n * k₁ (p₂ n)) (DNLens.comp g f) :=
  fun u => (hf u).comp (hg (f.toFunA u))

/-- The demand grows by an additive constant and has constant size. -/
def AddGrade (p k : ℕ → ℕ) : Prop := ∃ c m, ∀ n, p n ≤ n + c ∧ k n ≤ m

/-- The demand is bounded by a polynomial. -/
def PolyGrade (p k : ℕ → ℕ) : Prop :=
  ∃ a d : ℕ, ∀ n, p n ≤ a * (n + 1) ^ d ∧ k n ≤ a * (n + 1) ^ d

theorem AddGrade.comp {p₁ k₁ p₂ k₂ : ℕ → ℕ} (h₁ : AddGrade p₁ k₁) (h₂ : AddGrade p₂ k₂) :
    AddGrade (p₁ ∘ p₂) (fun n => k₂ n * k₁ (p₂ n)) := by
  obtain ⟨c₁, m₁, h₁⟩ := h₁
  obtain ⟨c₂, m₂, h₂⟩ := h₂
  refine ⟨c₂ + c₁, m₂ * m₁, fun n => ⟨?_, Nat.mul_le_mul (h₂ n).2 (h₁ (p₂ n)).2⟩⟩
  have h3 := (h₁ (p₂ n)).1
  have h4 := (h₂ n).1
  change p₁ (p₂ n) ≤ n + (c₂ + c₁)
  omega

theorem PolyGrade.comp {p₁ k₁ p₂ k₂ : ℕ → ℕ} (h₁ : PolyGrade p₁ k₁) (h₂ : PolyGrade p₂ k₂) :
    PolyGrade (p₁ ∘ p₂) (fun n => k₂ n * k₁ (p₂ n)) := by
  obtain ⟨a₁, d₁, h₁⟩ := h₁
  obtain ⟨a₂, d₂, h₂⟩ := h₂
  refine ⟨(a₂ + 1) * (a₁ * (a₂ + 1) ^ d₁), d₂ + d₂ * d₁, fun n => ?_⟩
  have hN : 1 ≤ (n + 1) ^ d₂ := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hp : p₂ n + 1 ≤ (a₂ + 1) * (n + 1) ^ d₂ := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (h₂ n).1 hN
  have hq : (p₂ n + 1) ^ d₁ ≤ (a₂ + 1) ^ d₁ * (n + 1) ^ (d₂ * d₁) :=
    calc (p₂ n + 1) ^ d₁ ≤ ((a₂ + 1) * (n + 1) ^ d₂) ^ d₁ := Nat.pow_le_pow_left hp _
      _ = (a₂ + 1) ^ d₁ * (n + 1) ^ (d₂ * d₁) := by rw [mul_pow, ← pow_mul]
  have hB : ∀ x, x ≤ a₁ * (p₂ n + 1) ^ d₁ →
      x ≤ a₁ * (a₂ + 1) ^ d₁ * (n + 1) ^ (d₂ * d₁) := fun x hx =>
    hx.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hq)
  have hpow : (n + 1) ^ (d₂ + d₂ * d₁) = (n + 1) ^ d₂ * (n + 1) ^ (d₂ * d₁) := pow_add _ _ _
  refine ⟨?_, ?_⟩
  · calc p₁ (p₂ n) ≤ a₁ * (a₂ + 1) ^ d₁ * (n + 1) ^ (d₂ * d₁) := hB _ (h₁ (p₂ n)).1
      _ ≤ (a₂ + 1) * (a₁ * (a₂ + 1) ^ d₁) * (n + 1) ^ (d₂ + d₂ * d₁) := by
        rw [hpow]
        exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
          (Nat.le_mul_of_pos_left _ (by positivity))
  · calc k₂ n * k₁ (p₂ n)
        ≤ (a₂ * (n + 1) ^ d₂) * (a₁ * (a₂ + 1) ^ d₁ * (n + 1) ^ (d₂ * d₁)) :=
          Nat.mul_le_mul (h₂ n).2 (hB _ (h₁ (p₂ n)).2)
      _ ≤ ((a₂ + 1) * (n + 1) ^ d₂) * (a₁ * (a₂ + 1) ^ d₁ * (n + 1) ^ (d₂ * d₁)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
      _ = (a₂ + 1) * (a₁ * (a₂ + 1) ^ d₁) * (n + 1) ^ (d₂ + d₂ * d₁) := by
          rw [hpow]
          ring

end Cost

section Pair

variable {P : PFunctor.{u₁, v₁}} {Q : PFunctor.{u₂, v₁}} {R : PFunctor.{u₃, v₃}}

/-- The time assignment of the product: the case split of the two assignments. -/
def prodTime (σ : TimeOf P) (τ : TimeOf Q) : TimeOf (P.prod Q) :=
  fun ab => Sum.elim (σ ab.1) (τ ab.2)

theorem CostSound.pair {ρ : TimeOf R} {σ : TimeOf P} {τ : TimeOf Q} {p k : ℕ → ℕ}
    {f : DNLens R P} {g : DNLens R Q} (hf : CostSound ρ σ p k f) (hg : CostSound ρ τ p k g) :
    CostSound ρ (prodTime σ τ) p k (DNLens.pair f g) := by
  intro r y n hy
  cases y with
  | inl y => exact hf r y n hy
  | inr y => exact hg r y n hy

end Pair

end CatCrypt.Container

namespace CatCrypt.Crypto.UCDialectica

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Container PFunctor
open CatCrypt.Crypto.UCDSL CatCrypt.Crypto.UCConcrete
open scoped ENNReal

/-- The time assignment of the UC object: the adversary and the environment of a challenge have
time certificates with the bound. -/
def ucTime (spec : UCSpec) (tA : (spec.leak → SPComp spec.view) → ℕ → Prop)
    (tZ : Env spec.hon (spec.out ⊕ spec.view) → ℕ → Prop) : TimeOf (ucPoly spec) :=
  fun _ c n => tA c.1 n ∧ tZ c.2 n

section Compose

variable {hon out view : Type v} {leak₁ leak₂ leak₃ : Type u}

/-- The composition morphism of UC objects is cost sound at a pair of simulator maps whose first
component maps an adversary of time `n` to a simulator of time `p n`: it demands two challenges
of time `p n`. -/
theorem costSoundAt_ucCompose (tA₁ : (leak₁ → SPComp view) → ℕ → Prop)
    (tA₂ : (leak₂ → SPComp view) → ℕ → Prop) (tZ : Env hon (out ⊕ view) → ℕ → Prop)
    (p : ℕ → ℕ) (hp : ∀ n, n ≤ p n)
    (hA : ∀ A m n, m ≤ n → tA₁ A m → tA₁ A n) (hZ : ∀ Z m n, m ≤ n → tZ Z m → tZ Z n)
    (s : ((ucPoly ⟨hon, out, leak₁, leak₂, view⟩).prod (ucPoly ⟨hon, out, leak₂, leak₃, view⟩)).A)
    (hs : ∀ A n, tA₁ A n → tA₂ (s.1 A) (p n)) :
    CostSoundAt
      (prodTime (ucTime ⟨hon, out, leak₁, leak₂, view⟩ tA₁ tZ)
        (ucTime ⟨hon, out, leak₂, leak₃, view⟩ tA₂ tZ))
      (ucTime ⟨hon, out, leak₁, leak₃, view⟩ tA₁ tZ) p (fun _ => 2) ucCompose s := by
  intro c n hc
  obtain ⟨hcA, hcZ⟩ := hc
  refine ⟨le_of_eq ?_, fun x hx => ?_⟩
  · change Multiset.card (Sum.inl c ::ₘ {Sum.inr (s.1 c.1, c.2)}) = 2
    simp
  · have hx₀ : x ∈ Multiset.cons (Sum.inl c) {Sum.inr (s.1 c.1, c.2)} := hx
    rcases Multiset.mem_cons.1 hx₀ with rfl | hx'
    · exact ⟨hA _ _ _ (hp n) hcA, hZ _ _ _ (hp n) hcZ⟩
    · rw [Multiset.mem_singleton.1 hx']
      exact ⟨hs _ _ hcA, hZ _ _ _ (hp n) hcZ⟩

end Compose

section Realiser

variable {hon out view : Type v} {leak₁ leak₂ leak₃ : Type u} {C : Type w}

/-- The composite of the composition morphism with a pairing of realisers is cost sound when the
first simulator map sends an adversary of time `n` to a simulator of time `q n`: a challenge of
time `n` demands at most `2 * k (q n)` primitive challenges, each of time `p (q n)`. -/
theorem costSound_ucCompose_comp_pair {σ : C → ℕ → Prop}
    {tA₁ : (leak₁ → SPComp view) → ℕ → Prop} {tA₂ : (leak₂ → SPComp view) → ℕ → Prop}
    {tZ : Env hon (out ⊕ view) → ℕ → Prop} {p k q : ℕ → ℕ}
    {sim₁ : (leak₁ → SPComp view) → (leak₂ → SPComp view)}
    {sim₂ : (leak₂ → SPComp view) → (leak₃ → SPComp view)}
    {R₁ : (leak₁ → SPComp view) → Env hon (out ⊕ view) → Multiset C}
    {R₂ : (leak₂ → SPComp view) → Env hon (out ⊕ view) → Multiset C}
    (h₁ : CostSound (P := monomial PUnit.{u + 1} C) (fun _ => σ)
      (ucTime ⟨hon, out, leak₁, leak₂, view⟩ tA₁ tZ) p k (realiser _ sim₁ R₁))
    (h₂ : CostSound (P := monomial PUnit.{u + 1} C) (fun _ => σ)
      (ucTime ⟨hon, out, leak₂, leak₃, view⟩ tA₂ tZ) p k (realiser _ sim₂ R₂))
    (hq : ∀ n, n ≤ q n) (hA : ∀ A m n, m ≤ n → tA₁ A m → tA₁ A n)
    (hZ : ∀ Z m n, m ≤ n → tZ Z m → tZ Z n) (hs : ∀ A n, tA₁ A n → tA₂ (sim₁ A) (q n)) :
    CostSound (P := monomial PUnit.{u + 1} C) (fun _ => σ)
      (ucTime ⟨hon, out, leak₁, leak₃, view⟩ tA₁ tZ) (p ∘ q) (fun n => 2 * k (q n))
      (DNLens.comp ucCompose (DNLens.pair (realiser _ sim₁ R₁) (realiser _ sim₂ R₂))) :=
  fun x => CostSoundAt.comp (h₁.pair h₂ x)
    (costSoundAt_ucCompose tA₁ tA₂ tZ q hq hA hZ (sim₁, sim₂) hs)

/-- An efficient realiser of a concrete UC emulation: a simulator map and a demand of primitive
challenges such that the realiser is quantitatively sound for the errors `e` and cost sound for
the times `σ` of the primitive challenges, with a demand of size `k` at time `p`. -/
structure EffRealiser (spec : UCSpec.{v, v, u, u, v})
    (π : spec.hon → SPComp (spec.out ⊕ spec.leak))
    (F : spec.hon → SPComp (spec.out ⊕ spec.sim_if)) (e : C → ℝ≥0∞) (σ : C → ℕ → Prop)
    (tA : (spec.leak → SPComp spec.view) → ℕ → Prop)
    (tZ : Env spec.hon (spec.out ⊕ spec.view) → ℕ → Prop) (p k : ℕ → ℕ) where
  /-- The simulator map. -/
  sim : (spec.leak → SPComp spec.view) → (spec.sim_if → SPComp spec.view)
  /-- The primitive challenges demanded by a challenge. -/
  demand : (spec.leak → SPComp spec.view) → Env spec.hon (spec.out ⊕ spec.view) → Multiset C
  /-- The gap is at most the sum of the errors of the demanded challenges. -/
  sound : QDNSound (P := monomial PUnit.{u + 1} C) (fun _ => e) (ucErr spec π F)
    (realiser spec sim demand)
  /-- A challenge of time `n` demands at most `k n` challenges, each of time `p n`. -/
  cost : CostSound (P := monomial PUnit.{u + 1} C) (fun _ => σ) (ucTime spec tA tZ) p k
    (realiser spec sim demand)

/-- An efficient realiser gives concrete UC emulation with the sum of the errors of its demand
as bound. -/
theorem EffRealiser.emulates {spec : UCSpec.{v, v, u, u, v}}
    {π : spec.hon → SPComp (spec.out ⊕ spec.leak)}
    {F : spec.hon → SPComp (spec.out ⊕ spec.sim_if)} {e : C → ℝ≥0∞} {σ : C → ℕ → Prop}
    {tA : (spec.leak → SPComp spec.view) → ℕ → Prop}
    {tZ : Env spec.hon (spec.out ⊕ spec.view) → ℕ → Prop} {p k : ℕ → ℕ}
    (r : EffRealiser spec π F e σ tA tZ p k) :
    UCEmulatesCSim spec π F r.sim (fun A Z => ((r.demand A Z).map e).sum) :=
  (ucEmulatesCSim_iff_qdnSound π F e r.sim r.demand).2 r.sound

/-- Transitivity of efficient realisers, when the first simulator map sends an adversary of time
`n` to a simulator of time `q n`: the simulator maps compose, the demand at `(A, Z)` is the
demand of the first realiser at `(A, Z)` and of the second at `(sim₁ A, Z)`, the sizes add as
`k₁ n + k₂ (q n)` and the time is the maximum of `p₁ n` and `p₂ (q n)`. -/
noncomputable def EffRealiser.trans {π₁ : hon → SPComp (out ⊕ leak₁)}
    {π₂ : hon → SPComp (out ⊕ leak₂)} {π₃ : hon → SPComp (out ⊕ leak₃)} {e : C → ℝ≥0∞}
    {σ : C → ℕ → Prop} {tA₁ : (leak₁ → SPComp view) → ℕ → Prop}
    {tA₂ : (leak₂ → SPComp view) → ℕ → Prop} {tZ : Env hon (out ⊕ view) → ℕ → Prop}
    {p₁ k₁ p₂ k₂ : ℕ → ℕ}
    (r₁ : EffRealiser ⟨hon, out, leak₁, leak₂, view⟩ π₁ π₂ e σ tA₁ tZ p₁ k₁)
    (r₂ : EffRealiser ⟨hon, out, leak₂, leak₃, view⟩ π₂ π₃ e σ tA₂ tZ p₂ k₂) (q : ℕ → ℕ)
    (hσ : ∀ x m n, m ≤ n → σ x m → σ x n) (hZ : ∀ Z m n, m ≤ n → tZ Z m → tZ Z n)
    (hq : ∀ n, n ≤ q n) (hs : ∀ A n, tA₁ A n → tA₂ (r₁.sim A) (q n)) :
    EffRealiser ⟨hon, out, leak₁, leak₃, view⟩ π₁ π₃ e σ tA₁ tZ
      (fun n => max (p₁ n) (p₂ (q n))) (fun n => k₁ n + k₂ (q n)) where
  sim := r₂.sim ∘ r₁.sim
  demand A Z := r₁.demand A Z + r₂.demand (r₁.sim A) Z
  sound := by
    refine (ucEmulatesCSim_iff_qdnSound (spec := ⟨hon, out, leak₁, leak₃, view⟩) π₁ π₃ e
      (r₂.sim ∘ r₁.sim) (fun A Z => r₁.demand A Z + r₂.demand (r₁.sim A) Z)).1 fun A Z => ?_
    have h := UCEmulatesCSim.trans_of_qdn r₁.emulates r₂.emulates A Z
    simpa only [Multiset.map_add, Multiset.sum_add] using h
  cost := by
    rintro ⟨⟩ ⟨A, Z⟩ n ⟨hA, hZ'⟩
    obtain ⟨c₁, t₁⟩ := r₁.cost PUnit.unit (A, Z) n ⟨hA, hZ'⟩
    obtain ⟨c₂, t₂⟩ := r₂.cost PUnit.unit (r₁.sim A, Z) (q n)
      ⟨hs A n hA, hZ Z n (q n) (hq n) hZ'⟩
    refine ⟨?_, fun x hx => ?_⟩
    · change Multiset.card (r₁.demand A Z + r₂.demand (r₁.sim A) Z) ≤ k₁ n + k₂ (q n)
      rw [Multiset.card_add]
      exact Nat.add_le_add c₁ c₂
    · rcases Multiset.mem_add.1 hx with h | h
      · exact hσ x _ _ (le_max_left _ _) (t₁ x h)
      · exact hσ x _ _ (le_max_right _ _) (t₂ x h)

end Realiser

end CatCrypt.Crypto.UCDialectica

/-! ## The resource maps of costed pullbacks -/

namespace CatCrypt.Crypto.UCTransparent

/-- The resource map of a costed pullback: the constants added to the `next` activation, the
`obs` activation and the distinguisher, and the affine map `q ↦ mul * q + add` of the
activation count. -/
@[ext]
structure TimeGrade where
  /-- The time added to a `next` activation. -/
  nextC : ℕ
  /-- The time added to an `obs` activation. -/
  obsC : ℕ
  /-- The time added to the distinguisher. -/
  distC : ℕ
  /-- The factor of the activation count. -/
  mul : ℕ
  /-- The activations added. -/
  add : ℕ

namespace TimeGrade

/-- The identity resource map. -/
def one : TimeGrade := ⟨0, 0, 0, 1, 0⟩

/-- Composition of resource maps, in the order of `CostedPullback.comp`. -/
def comp (f g : TimeGrade) : TimeGrade :=
  ⟨g.nextC + f.nextC, g.obsC + f.obsC, g.distC + f.distC, f.mul * g.mul, f.mul * g.add + f.add⟩

theorem one_comp (f : TimeGrade) : one.comp f = f := by
  ext <;> simp [one, comp]

theorem comp_one (f : TimeGrade) : f.comp one = f := by
  ext <;> simp [one, comp]

theorem comp_assoc (f g h : TimeGrade) : (f.comp g).comp h = f.comp (g.comp h) := by
  ext <;> simp [comp] <;> ring

/-- The resource map keeps the activation count up to an additive constant. -/
def KeepsRounds (f : TimeGrade) : Prop := f.mul = 1

theorem KeepsRounds.comp {f g : TimeGrade} (hf : f.KeepsRounds) (hg : g.KeepsRounds) :
    (f.comp g).KeepsRounds := by
  unfold KeepsRounds at *
  simp [TimeGrade.comp, hf, hg]

end TimeGrade

variable {σ E O E' O' E₂ O₂ EG OG : Type}

/-- The resource map of a costed pullback. -/
def CostedPullback.grade (F : CostedPullback E O E' O') : TimeGrade :=
  ⟨F.nextC, F.obsC, F.distC, F.roundsMul, F.roundsAdd⟩

theorem CostedPullback.grade_comp (F : CostedPullback E O E' O')
    (G : CostedPullback E' O' E₂ O₂) : (F.comp G).grade = F.grade.comp G.grade :=
  rfl

/-- A multi-call hybrid of positive fuel multiplies the activation count. -/
theorem MultiHybrid.not_keepsRounds_toCostedPullback (π : MultiHybrid σ E O EG OG) (idle : EG)
    (πT : MultiHybrid.Timed σ E O EG OG) {a r f : ℕ} (hE : πT.Erases π)
    (hT : πT.TimeBound a r f) (hfuel : 0 < π.fuel) :
    ¬ (π.toCostedPullback idle πT hE hT).grade.KeepsRounds := by
  change ¬ (π.fuel + 1 = 1)
  omega

end CatCrypt.Crypto.UCTransparent

/-! ## Price-soundness along `SPTree.Timed` -/

namespace CatCrypt.Complexity.D

open CatCrypt.Container CatCrypt.Core

variable {X Y Z X' Y' Z' : Type}

/-- A Diller–Nahm morphism of clock objects bounds a costed probabilistic closure: at related
arguments the time of the tree is at most the ticks a data token demands, and every leaf is
related to the forward map. -/
def PriceSoundT (R : X → X' → Prop) (S : Y → Y' → Prop)
    (F : DNLens (clockPos X) (clockPos Y)) (g : X' → ℕ × SPTree.Timed Y') : Prop :=
  ∀ u v, R u v → SPTree.Timed.stepTime (g v) ≤ (F.toFunB u false).count true ∧
    SPTree.Timed.AllRet (S (F.toFunA u)) (g v).2

theorem PriceSoundT.id (R : X → X' → Prop) :
    PriceSoundT R R (DNLens.id (clockPos X)) (fun v => (0, SPTree.Timed.ret v)) := by
  intro u v h
  exact ⟨by simp [SPTree.Timed.stepTime, SPTree.Timed.time_ret], h⟩

theorem PriceSoundT.comp {R : X → X' → Prop} {S : Y → Y' → Prop} {T : Z → Z' → Prop}
    {F : DNLens (clockPos X) (clockPos Y)} {G : DNLens (clockPos Y) (clockPos Z)}
    {g : X' → ℕ × SPTree.Timed Y'} {k : Y' → ℕ × SPTree.Timed Z'}
    (hFt : ∀ a, 1 ≤ (F.toFunB a true).count true)
    (hGd : ∀ b, 1 ≤ (G.toFunB b false).count false)
    (hF : PriceSoundT R S F g) (hG : PriceSoundT S T G k) :
    PriceSoundT R T (DNLens.comp G F)
      (fun v => SPTree.Timed.delay (g v).1 ((g v).2.bind k)) := by
  intro u v huv
  obtain ⟨ht₁, hr₁⟩ := hF u v huv
  have hk := fun w (hw : S (F.toFunA u) w) => hG (F.toFunA u) w hw
  refine ⟨?_, SPTree.Timed.allRet_bind_of
    (SPTree.Timed.allRet_mono (fun w hw => (hk w hw).2) _ hr₁)⟩
  have hb := SPTree.Timed.stepTime_bind_le_of_allRet (g v).2 k _ hr₁ fun w hw => (hk w hw).1
  have h₁ := hFt u
  have h₂ := hGd (F.toFunA u)
  rw [SPTree.Timed.stepTime_delay]
  simp only [SPTree.Timed.stepTime] at ht₁
  simp only [DNLens.comp, count_bind_bool]
  have e₁ := Nat.le_mul_of_pos_left ((F.toFunB u false).count true) h₂
  have e₂ := Nat.le_mul_of_pos_right ((G.toFunB (F.toFunA u) false).count true) h₁
  omega

/-- The costed tree of ticks in front of a leaf is the leaf with the ticks as its step cost. -/
theorem CTree.toTimed_stepN_tick_ret {α : Type} {O : CTree.Oracle} (OT : CostedOracle O)
    (m : ℕ) (w : α) : (stepN CTree.tick m (.ret w)).toTimed OT = (m, .ret w) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [stepN, CTree.toTimed, ih]
    exact Prod.ext (Nat.add_comm 1 m) rfl

/-- Price-soundness along `CTree` gives price-soundness along `SPTree.Timed`, at the costed
trees `CTree.toTimed` of the closure, which erase to its denotation
(`CTree.compile_erase_toTimed`). -/
theorem PriceSoundT.of_priceSound {R : X → X' → Prop} {S : Y → Y' → Prop}
    {F : DNLens (clockPos X) (clockPos Y)} {g : X' → CTree Y'} {O : CTree.Oracle}
    (OT : CostedOracle O) (h : DNLens.PriceSound R S F g) :
    PriceSoundT R S F (fun v => (g v).toTimed OT) := by
  intro u v huv
  obtain ⟨m, w, he, hm, hw⟩ := h u v huv
  change SPTree.Timed.stepTime ((g v).toTimed OT) ≤ _ ∧
    SPTree.Timed.AllRet (S (F.toFunA u)) ((g v).toTimed OT).2
  rw [he, CTree.toTimed_stepN_tick_ret]
  exact ⟨by simpa [SPTree.Timed.stepTime, SPTree.Timed.time_ret] using hm, hw⟩

end CatCrypt.Complexity.D
