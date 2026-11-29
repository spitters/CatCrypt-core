/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Category.ProtBicatApprox
public import CatCryptCore.ForMathlib.LawvereMetric

/-!
# Laws of the approximate 2-cells of the protocol bicategory

The approximate 2-cells `ProtMorε P Q ε` form a bicategory graded by `(ℝ≥0∞, +, 0)`. The
grades of the two sides of a law differ by identities of the commutative monoid `ℝ≥0∞`, so each
law is stated as an equality of simulators. Vertical composition is associative and unital,
whiskering is functorial in vertical composition and preserves identities, horizontal
composition agrees with both whiskering composites, and the embedding `ProtMor.toApprox` of the
exact 2-cells preserves vertical composition, whiskering and horizontal composition.

The hom-distance `protDist P Q` is the infimum of the grades of the approximate 2-cells from
`P` to `Q`. It vanishes on the diagonal and satisfies the triangle inequality, so each
hom-type `ProtObj T hon out` is a Lawvere metric space. Horizontal composition is
non-expansive for the sum distance on pairs, under the non-expansiveness of `ucMapSum` in its
left component that `ProtMorε.hcomp` assumes.

## Main definitions

* `protDist`: the infimum of the grades of approximate 2-cells.
* `ProtObj.lawvereMetricSpace`: a hom-type of the protocol bicategory as a Lawvere metric space.

## Main results

* `ProtMorε.vcomp_assoc_sim`, `ProtMorε.id_vcomp_sim`, `ProtMorε.vcomp_id_sim`: the category
  laws of vertical composition.
* `ProtMorε.wkRight_vcomp_sim`, `ProtMorε.wkRight_id_sim`, `ProtMorε.wkLeft_vcomp_sim`,
  `ProtMorε.wkLeft_id_sim`: functoriality of whiskering.
* `ProtMorε.hcomp_sim`, `ProtMorε.hcomp_sim_eq_wkLeft_vcomp`: the interchange law.
* `ProtMor.toApprox_vcomp_sim`, `ProtMor.toApprox_wkRight_sim`, `ProtMor.toApprox_wkLeft_sim`,
  `ProtMor.toApprox_hcomp_sim`: compatibility of the embedding of exact 2-cells.
* `protDist_self`, `protDist_triangle`: the Lawvere metric laws.
* `protDist_hcomp_le`: horizontal composition is non-expansive.
-/

@[expose] public section

set_option autoImplicit false

namespace UCMonad

open scoped ENNReal

variable {T : Type → Type} [UCMonadMetric T]

/-- Exchange of the two components of `ucMapSum`: mapping the left summand and then the right
summand equals mapping the right summand and then the left summand. -/
theorem ucMapSum_exchange {α β γ δ : Type} (s : α → T β) (t : γ → T δ) :
    (fun x => UCMonadBase.ucMapSum s (pure : γ → T γ) x >>=
        UCMonadBase.ucMapSum (pure : β → T β) t) =
      fun x => UCMonadBase.ucMapSum (pure : α → T α) t x >>=
        UCMonadBase.ucMapSum s (pure : δ → T δ) := by
  funext x
  cases x <;> simp [UCMonadBase.ucMapSum_inl, UCMonadBase.ucMapSum_inr]

namespace ProtMorε

/-! ## Vertical composition -/

/-- Unfolding lemma of `mono`: weakening the grade keeps the simulator. -/
@[simp] theorem mono_sim {hon out : Type} {P Q : ProtObj T hon out} {ε ε' : ℝ≥0∞}
    (f : ProtMorε P Q ε) (h : ε ≤ ε') : (f.mono h).sim = f.sim := rfl

/-- Unfolding lemma of `id`: the identity simulator is `pure`. -/
@[simp] theorem id_sim {hon out : Type} (P : ProtObj T hon out) :
    (ProtMorε.id P).sim = pure := rfl

/-- Vertical composition is associative. -/
theorem vcomp_assoc_sim {hon out : Type} {P Q R S : ProtObj T hon out} {ε₁ ε₂ ε₃ : ℝ≥0∞}
    (f : ProtMorε P Q ε₁) (g : ProtMorε Q R ε₂) (h : ProtMorε R S ε₃) :
    ((f.vcomp g).vcomp h).sim = (f.vcomp (g.vcomp h)).sim := by
  funext x
  simp [bind_assoc]

/-- The identity is a left unit of vertical composition. -/
theorem id_vcomp_sim {hon out : Type} {P Q : ProtObj T hon out} {ε : ℝ≥0∞}
    (f : ProtMorε P Q ε) : ((ProtMorε.id P).vcomp f).sim = f.sim := by
  funext x
  simp

/-- The identity is a right unit of vertical composition. -/
theorem vcomp_id_sim {hon out : Type} {P Q : ProtObj T hon out} {ε : ℝ≥0∞}
    (f : ProtMorε P Q ε) : (f.vcomp (ProtMorε.id Q)).sim = f.sim := by
  funext x
  simp

/-! ## Whiskering -/

/-- Unfolding lemma of `wkRight`. -/
@[simp] theorem wkRight_sim {a b c : Type} {P₁ P₂ : ProtObj T a b} {ε : ℝ≥0∞}
    (η : ProtMorε P₁ P₂ ε) (Q : ProtObj T b c) :
    (η.wkRight Q).sim = UCMonadBase.ucMapSum (T := T) η.sim pure := rfl

/-- Unfolding lemma of `wkLeft`. -/
@[simp] theorem wkLeft_sim {a b c : Type} (P : ProtObj T a b) {Q₁ Q₂ : ProtObj T b c}
    {ε : ℝ≥0∞} (θ : ProtMorε Q₁ Q₂ ε)
    (hcoPPL : (∀ (f₁ f₂ : b → T (c ⊕ Q₂.iface)) (g : P.iface → T P.iface),
      UCMonadMetric.ucSdist (UCMonadBase.ucMapSum f₁ g)
        (UCMonadBase.ucMapSum f₂ g) ≤ UCMonadMetric.ucSdist f₁ f₂)) :
    (wkLeft P θ hcoPPL).sim = UCMonadBase.ucMapSum (T := T) pure θ.sim := rfl

/-- Right whiskering preserves vertical composition. -/
theorem wkRight_vcomp_sim {a b c : Type} {P₁ P₂ P₃ : ProtObj T a b} {ε₁ ε₂ : ℝ≥0∞}
    (η : ProtMorε P₁ P₂ ε₁) (η' : ProtMorε P₂ P₃ ε₂) (Q : ProtObj T b c) :
    ((η.vcomp η').wkRight Q).sim = ((η.wkRight Q).vcomp (η'.wkRight Q)).sim :=
  (ucMapSum_kleisli_pure η.sim η'.sim).symm

/-- Right whiskering preserves identities. -/
theorem wkRight_id_sim {a b c : Type} (P : ProtObj T a b) (Q : ProtObj T b c) :
    ((ProtMorε.id P).wkRight Q).sim = (ProtMorε.id (P.hcomp Q)).sim := by
  simp only [wkRight_sim, id_sim, UCMonadBase.ucMapSum_pure_pure]
  rfl

/-- Left whiskering preserves vertical composition. -/
theorem wkLeft_vcomp_sim {a b c : Type} (P : ProtObj T a b) {Q₁ Q₂ Q₃ : ProtObj T b c}
    {ε₁ ε₂ : ℝ≥0∞} (θ : ProtMorε Q₁ Q₂ ε₁) (θ' : ProtMorε Q₂ Q₃ ε₂)
    (h₂ : (∀ (f₁ f₂ : b → T (c ⊕ Q₂.iface)) (g : P.iface → T P.iface),
      UCMonadMetric.ucSdist (UCMonadBase.ucMapSum f₁ g)
        (UCMonadBase.ucMapSum f₂ g) ≤ UCMonadMetric.ucSdist f₁ f₂))
    (h₃ : (∀ (f₁ f₂ : b → T (c ⊕ Q₃.iface)) (g : P.iface → T P.iface),
      UCMonadMetric.ucSdist (UCMonadBase.ucMapSum f₁ g)
        (UCMonadBase.ucMapSum f₂ g) ≤ UCMonadMetric.ucSdist f₁ f₂)) :
    (wkLeft P (θ.vcomp θ') h₃).sim = ((wkLeft P θ h₂).vcomp (wkLeft P θ' h₃)).sim :=
  (UCMonadBase.ucMapSum_pure_kleisli θ.sim θ'.sim).symm

/-- Left whiskering preserves identities. -/
theorem wkLeft_id_sim {a b c : Type} (P : ProtObj T a b) (Q : ProtObj T b c)
    (hcoPPL : (∀ (f₁ f₂ : b → T (c ⊕ Q.iface)) (g : P.iface → T P.iface),
      UCMonadMetric.ucSdist (UCMonadBase.ucMapSum f₁ g)
        (UCMonadBase.ucMapSum f₂ g) ≤ UCMonadMetric.ucSdist f₁ f₂)) :
    (wkLeft P (ProtMorε.id Q) hcoPPL).sim = (ProtMorε.id (P.hcomp Q)).sim := by
  simp only [wkLeft_sim, id_sim, UCMonadBase.ucMapSum_pure_pure]
  rfl

/-! ## Interchange -/

/-- Unfolding lemma of `hcomp`: horizontal composition is right whiskering followed by left
whiskering. -/
theorem hcomp_sim {a b c : Type} {P₁ P₂ : ProtObj T a b} {Q₁ Q₂ : ProtObj T b c}
    {ε₁ ε₂ : ℝ≥0∞} (η : ProtMorε P₁ P₂ ε₁) (θ : ProtMorε Q₁ Q₂ ε₂)
    (hcoPPL : (∀ (f₁ f₂ : b → T (c ⊕ Q₂.iface)) (g : P₂.iface → T P₂.iface),
      UCMonadMetric.ucSdist (UCMonadBase.ucMapSum f₁ g)
        (UCMonadBase.ucMapSum f₂ g) ≤ UCMonadMetric.ucSdist f₁ f₂)) :
    (η.hcomp θ hcoPPL).sim = ((η.wkRight Q₁).vcomp (wkLeft P₂ θ hcoPPL)).sim := rfl

/-- The interchange law: horizontal composition is also left whiskering followed by right
whiskering. -/
theorem hcomp_sim_eq_wkLeft_vcomp {a b c : Type} {P₁ P₂ : ProtObj T a b}
    {Q₁ Q₂ : ProtObj T b c} {ε₁ ε₂ : ℝ≥0∞} (η : ProtMorε P₁ P₂ ε₁) (θ : ProtMorε Q₁ Q₂ ε₂)
    (hcoPPL : (∀ (f₁ f₂ : b → T (c ⊕ Q₂.iface)) (g : P₂.iface → T P₂.iface),
      UCMonadMetric.ucSdist (UCMonadBase.ucMapSum f₁ g)
        (UCMonadBase.ucMapSum f₂ g) ≤ UCMonadMetric.ucSdist f₁ f₂))
    (hcoPPL' : (∀ (f₁ f₂ : b → T (c ⊕ Q₂.iface)) (g : P₁.iface → T P₁.iface),
      UCMonadMetric.ucSdist (UCMonadBase.ucMapSum f₁ g)
        (UCMonadBase.ucMapSum f₂ g) ≤ UCMonadMetric.ucSdist f₁ f₂)) :
    (η.hcomp θ hcoPPL).sim = ((wkLeft P₁ θ hcoPPL').vcomp (η.wkRight Q₂)).sim :=
  ucMapSum_exchange η.sim θ.sim

end ProtMorε

/-! ## The embedding of exact 2-cells -/

/-- The embedding of exact 2-cells preserves vertical composition. -/
theorem ProtMor.toApprox_vcomp_sim {hon out : Type} {P Q R : ProtObj T hon out}
    (f : ProtMor P Q) (g : ProtMor Q R) :
    (protMor_comp f g).toApprox.sim = (f.toApprox.vcomp g.toApprox).sim := rfl

/-- The embedding of exact 2-cells preserves right whiskering. -/
theorem ProtMor.toApprox_wkRight_sim {a b c : Type} {P₁ P₂ : ProtObj T a b}
    (η : ProtMor P₁ P₂) (Q : ProtObj T b c) :
    (UCMonad.wkRight η Q).toApprox.sim = (η.toApprox.wkRight Q).sim := rfl

/-- The embedding of exact 2-cells preserves left whiskering. -/
theorem ProtMor.toApprox_wkLeft_sim {a b c : Type} (P : ProtObj T a b) {Q₁ Q₂ : ProtObj T b c}
    (θ : ProtMor Q₁ Q₂) (hcoPPL : (∀ (f₁ f₂ : b → T (c ⊕ Q₂.iface)) (g : P.iface → T P.iface),
      UCMonadMetric.ucSdist (UCMonadBase.ucMapSum f₁ g)
        (UCMonadBase.ucMapSum f₂ g) ≤ UCMonadMetric.ucSdist f₁ f₂)) :
    (UCMonad.wkLeft P θ).toApprox.sim = (ProtMorε.wkLeft P θ.toApprox hcoPPL).sim := rfl

/-- The embedding of exact 2-cells preserves horizontal composition, the exact horizontal
composite being right whiskering followed by left whiskering. -/
theorem ProtMor.toApprox_hcomp_sim {a b c : Type} {P₁ P₂ : ProtObj T a b}
    {Q₁ Q₂ : ProtObj T b c} (η : ProtMor P₁ P₂) (θ : ProtMor Q₁ Q₂)
    (hcoPPL : (∀ (f₁ f₂ : b → T (c ⊕ Q₂.iface)) (g : P₂.iface → T P₂.iface),
      UCMonadMetric.ucSdist (UCMonadBase.ucMapSum f₁ g)
        (UCMonadBase.ucMapSum f₂ g) ≤ UCMonadMetric.ucSdist f₁ f₂)) :
    (protMor_comp (UCMonad.wkRight η Q₁) (UCMonad.wkLeft P₂ θ)).toApprox.sim =
      (η.toApprox.hcomp θ.toApprox hcoPPL).sim := rfl

/-! ## The hom-distance -/

/-- The distance from `P` to `Q`: the infimum of the grades `ε` at which an approximate
2-cell from `P` to `Q` exists. -/
noncomputable def protDist {hon out : Type} (P Q : ProtObj T hon out) : ℝ≥0∞ :=
  ⨅ (ε : ℝ≥0∞) (_ : Nonempty (ProtMorε P Q ε)), ε

/-- The distance is at most the grade of any approximate 2-cell. -/
theorem protDist_le {hon out : Type} {P Q : ProtObj T hon out} {ε : ℝ≥0∞}
    (f : ProtMorε P Q ε) : protDist P Q ≤ ε :=
  iInf₂_le ε ⟨f⟩

/-- Above the distance there is an approximate 2-cell. -/
theorem nonempty_of_protDist_lt {hon out : Type} {P Q : ProtObj T hon out} {ε : ℝ≥0∞}
    (h : protDist P Q < ε) : Nonempty (ProtMorε P Q ε) := by
  obtain ⟨δ, ⟨f⟩, hδ⟩ := by simpa [protDist, iInf_lt_iff] using h
  exact ⟨f.mono hδ.le⟩

/-- The distance from a 1-cell to itself is `0`. -/
theorem protDist_self {hon out : Type} (P : ProtObj T hon out) : protDist P P = 0 :=
  nonpos_iff_eq_zero.1 (protDist_le (ProtMorε.id P))

/-- A lower bound of the sums of grades of composable pairs bounds the sum of distances. -/
theorem le_protDist_add {hon₁ out₁ hon₂ out₂ : Type} {P Q : ProtObj T hon₁ out₁}
    {P' Q' : ProtObj T hon₂ out₂} {d : ℝ≥0∞}
    (h : ∀ ε₁ ε₂, ProtMorε P Q ε₁ → ProtMorε P' Q' ε₂ → d ≤ ε₁ + ε₂) :
    d ≤ protDist P Q + protDist P' Q' := by
  simp only [protDist, ENNReal.iInf_add, ENNReal.add_iInf]
  exact le_iInf₂ fun ε₂ ⟨g⟩ => le_iInf₂ fun ε₁ ⟨f⟩ => h ε₁ ε₂ f g

/-- The triangle inequality of the distance. -/
theorem protDist_triangle {hon out : Type} (P Q R : ProtObj T hon out) :
    protDist P R ≤ protDist P Q + protDist Q R :=
  le_protDist_add fun _ _ f g => protDist_le (f.vcomp g)

/-- Horizontal composition is non-expansive for the sum distance on pairs. -/
theorem protDist_hcomp_le {a b c : Type} (P₁ P₂ : ProtObj T a b) (Q₁ Q₂ : ProtObj T b c)
    (hcoPPL : (∀ (f₁ f₂ : b → T (c ⊕ Q₂.iface)) (g : P₂.iface → T P₂.iface),
      UCMonadMetric.ucSdist (UCMonadBase.ucMapSum f₁ g)
        (UCMonadBase.ucMapSum f₂ g) ≤ UCMonadMetric.ucSdist f₁ f₂)) :
    protDist (P₁.hcomp Q₁) (P₂.hcomp Q₂) ≤ protDist P₁ P₂ + protDist Q₁ Q₂ :=
  le_protDist_add fun _ _ η θ => protDist_le (η.hcomp θ hcoPPL)

/-- A hom-type of the protocol bicategory as a Lawvere metric space with the distance
`protDist`. -/
noncomputable instance ProtObj.lawvereMetricSpace (hon out : Type) :
    LawvereMetricSpace (ProtObj T hon out) where
  ldist := protDist
  ldist_self := protDist_self
  ldist_triangle := protDist_triangle

/-- Unfolding lemma of `ProtObj.lawvereMetricSpace`: its distance is `protDist`. -/
@[simp] theorem ProtObj.ldist_eq {hon out : Type} (P Q : ProtObj T hon out) :
    ldist P Q = protDist P Q := rfl

end UCMonad
