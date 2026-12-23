/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCConcrete
public import CatCryptCore.Container.DialecticaCat

/-!
# Concrete UC emulation as a quantitative Diller–Nahm formula

Concrete UC emulation `UCEmulatesCSim spec π F sim bound` (core `Crypto/UCConcrete.lean`) states:
for every adversary `A` and every environment `Z`, the distinguishing gap of `Z` between the real
world (the protocol `π` run with `A` on its leakage channel) and the ideal world (the ideal
functionality `F` run with the simulator `sim A` on its simulator channel) is at most
`bound A Z`. Its quantifier shape is `∀ A ∃ S ∀ Z` with the simulator Skolemised to the map
`sim`, which is the Dialectica interpretation `∃ sim ∀ (A, Z)` of that formula: the witness is the
simulator map, the challenge is the pair of an adversary and an environment.

The predicate is quantitative. A quantitative Diller–Nahm object is a container with an error
assignment `Err P` in `ℝ≥0∞` on its positions, and a morphism is a Diller–Nahm lens `g` whose
target error at the image shape is at most the sum of the source errors over the multiset of
positions that `g` demands (`QDNSound`). These morphisms compose (`QDNSound.comp`), and the
indicator of a Prop-valued predicate (`Pred.toErr`, `0` where it holds and `⊤` elsewhere) turns
quantitative soundness into equation (9) of Moss and von Glehn (`qdnSound_toErr_iff`), so the
Prop-valued Diller–Nahm category of `DialecticaCat` is the full subcategory of indicator errors
(`qdnHomEquiv`, `qdnHomEquiv_comp`).

The UC object `ucPoly spec` has the simulator maps as shapes and the adversary–environment pairs
as positions, with error the distinguishing gap `ucErr spec π F`. A realiser of `UCEmulatesCSim`
is a Diller–Nahm morphism into it from the object of primitive challenges `monomial PUnit C` with
error `e`: its forward component picks the simulator map and its backward component sends a
challenge `(A, Z)` to the multiset `R A Z` of primitive challenges, the reductions `B_i A Z` and
a statistical token (`ucEmulatesCSim_iff_qdnSound`, `ucEmulatesCSim_hybrid_iff`). Every bound has
a realiser with the singleton demand (`ucEmulatesCSim_iff_qdnSound_self`), and `UCEmulatesC` is
the existence of a realiser (`ucEmulatesC_iff_exists_realiser`). At the Prop level a realiser is a
morphism of `DialObj` from the unit (`ucEmulatesC_iff_nonempty_hom`).

Transitivity of concrete UC emulation is composition of Diller–Nahm morphisms: the morphism
`ucCompose` from the product of two UC objects to the UC object of the composite has the
composite simulator map as forward component and demands `(A, Z)` of the first and
`(sim₁ A, Z)` of the second as backward component; it is quantitatively sound by the triangle
inequality (`qdnSound_ucCompose`). `UCEmulatesCSim.trans` is the composite of `ucCompose` with
the pairing of two realisers (`UCEmulatesCSim.trans_of_qdn`), and the composite backward map is
the sum of the two reduction multisets, the second evaluated at the first simulator
(`ucCompose_comp_pair_toFunB`).

A simulator built from a lens `ℓ` of adversary interfaces (`lensSim`) translates commands of the
simulator channel forward to commands of the leakage channel and maps the responses back. The
identity lens gives the identity simulator (`lensSim_id`), composition of lenses is composition
of simulators (`lensSim_comp`), and at the identity simulator the error of the UC object at
`(A, Z)` is the gap between the bare protocol and functionality at the environment
`Env.postcomp (mapSum SPComp.pure A) Z`, which absorbs the adversary (`ucErr_id`,
`ucEmulatesCSim_id_iff`): a statement realised by the identity simulator constrains `π` and `F`
at the environment interface only.

## Main definitions

* `Err`, `QDNSoundAt`, `QDNSound` — error assignments and quantitative Diller–Nahm soundness;
* `prodErr`, `Pred.toErr`, `qdnHomEquiv` — errors of a product, indicator errors, and the
  comparison with `DialObj.dnHomEquiv`;
* `ucChal`, `ucPoly`, `ucErr`, `realiser`, `hybridDemand`, `hybridErr` — the UC object and its
  realisers;
* `ucDialObj` — the UC object with the Prop-valued predicate `gap ≤ bound`;
* `ucCompose` — the composition morphism of UC objects;
* `advIface`, `lensSim` — adversary interfaces and the simulator of a lens.

## Main results

* `QDNSound.id`, `QDNSound.comp`, `QDNSound.pair`, `qdnSound_toErr_iff`, `qdnHomEquiv_comp`;
* `qdnSoundAt_ucErr_iff`, `ucEmulatesCSim_iff_qdnSound`, `ucEmulatesCSim_iff_qdnSound_self`,
  `ucEmulatesCSim_hybrid_iff`, `ucEmulatesC_iff_exists_realiser`,
  `ucEmulatesCSim_iff_lensSound`, `ucEmulatesC_iff_nonempty_hom`;
* `qdnSound_ucCompose`, `ucCompose_comp_pair_toFunB`, `UCEmulatesCSim.trans_of_qdn`;
* `lensSim_id`, `lensSim_comp`, `ucErr_id`, `ucEmulatesCSim_id_iff`.

## References

* J. Diller, W. Nahm, *Eine Variante zur Dialectica-Interpretation der Heyting-Arithmetik
  endlicher Typen*, Archiv für mathematische Logik 16 (1974).
* V. de Paiva, *The Dialectica categories*, Tech. Rep. UCAM-CL-TR-213, Cambridge, 1991.
* S. Moss, T. von Glehn, *Dialectica models of type theory*, LICS 2018.
* P. Hyvernat, *Predicate transformers and linear logic*, CSL 2004.
* R. Canetti, A. Stoughton, M. Varia, *EasyUC: using EasyCrypt to mechanize proofs of universally
  composable security*, CSF 2019.

Search words: UC emulation, Dialectica, Diller–Nahm, quantitative Dialectica, error assignment,
simulator as witness, adversary and environment as challenge, reduction as backward map,
counterexample map, composition theorem, transitivity, identity simulator, identity lens,
game hopping, environment interface, realiser.
-/

set_option autoImplicit false

@[expose] public section

universe u v w u₁ v₁ u₂ v₂ u₃ v₃

namespace CatCrypt.Container

open PFunctor
open scoped ENNReal

/-! ## Quantitative Diller–Nahm soundness -/

/-- An error assignment on the positions of a container: the error of each challenge at each
witness. -/
abbrev Err (P : PFunctor.{u, v}) : Type (max u v) := ∀ a, P.B a → ℝ≥0∞

section QDN

variable {P : PFunctor.{u₁, v₁}} {Q : PFunctor.{u₂, v₂}} {R : PFunctor.{u₃, v₃}}

/-- Quantitative Diller–Nahm soundness at the shape `u`: the error of every position `y` of the
target at the image shape is at most the sum of the errors of the positions that `g` demands. -/
def QDNSoundAt (α : Err P) (β : Err Q) (g : DNLens P Q) (u : P.A) : Prop :=
  ∀ y, β (g.toFunA u) y ≤ ((g.toFunB u y).map (α u)).sum

/-- Quantitative Diller–Nahm soundness at every shape. -/
def QDNSound (α : Err P) (β : Err Q) (g : DNLens P Q) : Prop :=
  ∀ u, QDNSoundAt α β g u

/-- The identity is quantitatively sound. -/
theorem QDNSound.id (α : Err P) : QDNSound α α (DNLens.id P) := fun _ y => by
  change α _ y ≤ (({y} : Multiset (P.B _)).map (α _)).sum
  simp

/-- Quantitative soundness is closed under composition. -/
theorem QDNSound.comp {α : Err P} {β : Err Q} {γ : Err R} {f : DNLens P Q} {g : DNLens Q R}
    (hf : QDNSound α β f) (hg : QDNSound β γ g) : QDNSound α γ (DNLens.comp g f) := by
  intro u z
  calc γ (g.toFunA (f.toFunA u)) z
      ≤ ((g.toFunB (f.toFunA u) z).map (β (f.toFunA u))).sum := hg _ z
    _ ≤ ((g.toFunB (f.toFunA u) z).map (fun y => ((f.toFunB u y).map (α u)).sum)).sum :=
        Multiset.sum_map_le_sum_map _ _ fun y _ => hf u y
    _ = (((DNLens.comp g f).toFunB u z).map (α u)).sum := by
        simp [DNLens.comp, Multiset.map_bind, Multiset.sum_bind]

end QDN

section Pair

variable {P : PFunctor.{u₁, v₁}} {Q : PFunctor.{u₂, v₁}} {R : PFunctor.{u₃, v₃}}

/-- The error of the product: the case split of the two errors. -/
def prodErr (α : Err P) (β : Err Q) : Err (P.prod Q) := fun ab => Sum.elim (α ab.1) (β ab.2)

/-- The pairing of two quantitatively sound morphisms is quantitatively sound. -/
theorem QDNSound.pair {ρ : Err R} {α : Err P} {β : Err Q} {f : DNLens R P} {g : DNLens R Q}
    (hf : QDNSound ρ α f) (hg : QDNSound ρ β g) :
    QDNSound ρ (prodErr α β) (DNLens.pair f g) := by
  intro r y
  cases y with
  | inl y => exact hf r y
  | inr y => exact hg r y

end Pair

/-! ## Comparison with the Prop-valued Diller–Nahm category -/

section Indicator

open CwF (Pred DNSound)

variable {P Q : PFunctor.{u, u}}

/-- The indicator error of a predicate: `0` where it holds, `⊤` elsewhere. -/
noncomputable def Pred.toErr (α : Pred P) : Err P := fun a x => by
  classical exact if α a x then 0 else ⊤

/-- The sum of indicator errors over a multiset is `0` when the predicate holds on all of it and
`⊤` otherwise. -/
theorem sum_map_toErr (α : Pred P) (a : P.A) (m : Multiset (P.B a)) :
    (m.map (Pred.toErr α a)).sum = by classical exact if ∀ x ∈ m, α a x then 0 else ⊤ := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.mem_cons, forall_eq_or_imp,
      Pred.toErr]
    split_ifs <;> simp_all

/-- **Quantitative soundness at indicator errors is equation (9) of Moss and von Glehn.** -/
theorem qdnSound_toErr_iff (α : Pred P) (β : Pred Q) (g : DNLens P Q) :
    QDNSound (Pred.toErr α) (Pred.toErr β) g ↔ DNSound α β g := by
  classical
  constructor
  · intro h u y hy
    have := h u y
    rw [sum_map_toErr] at this
    by_contra hb
    simp only [Pred.toErr, hb] at this
    exact absurd this (by
      simp only [↓reduceIte, top_le_iff, ite_eq_right_iff, ENNReal.zero_ne_top, imp_false,
        not_forall, not_exists, Decidable.not_not]
      exact hy)
  · intro h u y
    rw [sum_map_toErr]
    split_ifs with hy
    · simp [Pred.toErr, h u y hy]
    · exact le_top

/-- The quantitatively sound morphisms between indicator errors are the morphisms of the
Dialectica category out of the exponential, the hom-sets of the Diller–Nahm category. -/
def qdnHomEquiv (X Z : DialObj.{u}) :
    {g : DNLens X.P Z.P // QDNSound (Pred.toErr X.rel) (Pred.toErr Z.rel) g} ≃
      (DialObj.bang X ⟶ Z) :=
  (Equiv.subtypeEquivRight fun g => qdnSound_toErr_iff X.rel Z.rel g).trans
    (DialObj.dnHomEquiv X Z)

/-- Composition of quantitatively sound morphisms between indicator errors is the co-Kleisli
composite `g ∘ bang f ∘ δ` of the Dialectica category. -/
theorem qdnHomEquiv_comp {X Y Z : DialObj.{u}}
    (f : {g : DNLens X.P Y.P // QDNSound (Pred.toErr X.rel) (Pred.toErr Y.rel) g})
    (g : {g : DNLens Y.P Z.P // QDNSound (Pred.toErr Y.rel) (Pred.toErr Z.rel) g}) :
    (qdnHomEquiv X Z ⟨DNLens.comp g.1 f.1, f.2.comp g.2⟩).lens =
      Lens.comp (qdnHomEquiv Y Z g).lens
        (Lens.comp (Lens.bangMap (qdnHomEquiv X Y f).lens) (Lens.bangComult X.P)) :=
  DNLens.toBangLens_comp g.1 f.1

end Indicator

end CatCrypt.Container

namespace CatCrypt.Crypto.UCDialectica

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Container PFunctor
open CatCrypt.Crypto.UCDSL CatCrypt.Crypto.UCConcrete
open scoped ENNReal BigOperators

/-! ## The UC object -/

section Object

variable (spec : UCSpec)

/-- A challenge of concrete UC emulation: an adversary on the leakage channel and an
environment of the composed system. -/
abbrev ucChal : Type _ :=
  (spec.leak → SPComp spec.view) × Env spec.hon (spec.out ⊕ spec.view)

/-- The container of concrete UC emulation: a shape is a simulator map, from adversaries on the
leakage channel to simulators on the simulator channel; a position is a challenge. -/
def ucPoly : PFunctor :=
  ⟨(spec.leak → SPComp spec.view) → (spec.sim_if → SPComp spec.view), fun _ => ucChal spec⟩

/-- The error of the UC object: the gap of the environment between the real world, the protocol
`π` with the adversary, and the ideal world, the functionality `F` with the simulator. -/
noncomputable def ucErr (π : spec.hon → SPComp (spec.out ⊕ spec.leak))
    (F : spec.hon → SPComp (spec.out ⊕ spec.sim_if)) : Err (ucPoly spec) := fun sim c =>
  Env.gap (fun a => SPComp.bind (π a) (mapSum SPComp.pure c.1))
    (fun a => SPComp.bind (F a) (mapSum SPComp.pure (sim c.1))) c.2

/-- The realiser with simulator map `sim` and demand `R`: from the object of primitive challenges
`C`, it picks `sim` and sends the challenge `(A, Z)` to the multiset `R A Z`. -/
def realiser {C : Type w} (sim : (spec.leak → SPComp spec.view) → (spec.sim_if → SPComp spec.view))
    (R : (spec.leak → SPComp spec.view) → Env spec.hon (spec.out ⊕ spec.view) → Multiset C) :
    DNLens (monomial PUnit.{u + 1} C) (ucPoly spec) :=
  ⟨fun _ => sim, fun _ c => R c.1 c.2⟩

variable {spec}
variable (π : spec.hon → SPComp (spec.out ⊕ spec.leak))
  (F : spec.hon → SPComp (spec.out ⊕ spec.sim_if))

/-- (composition lemma)
**A Diller–Nahm morphism into the UC object is quantitatively sound at a shape exactly when
concrete UC emulation holds** with the simulator map of its forward component and the bound
given by the sum of the errors of its backward demand. -/
theorem qdnSoundAt_ucErr_iff {P : PFunctor.{u₁, v₁}} (α : Err P) (g : DNLens P (ucPoly spec))
    (x : P.A) :
    QDNSoundAt α (ucErr spec π F) g x ↔
      UCEmulatesCSim spec π F (g.toFunA x) (fun A Z => ((g.toFunB x (A, Z)).map (α x)).sum) :=
  ⟨fun h A Z => h (A, Z), fun h c => h c.1 c.2⟩

/-- (composition lemma)
**Concrete UC emulation is the soundness of a realiser**: the reductions `R A Z` are the
backward component and the simulator map the forward component. -/
theorem ucEmulatesCSim_iff_qdnSound {C : Type w} (e : C → ℝ≥0∞)
    (sim : (spec.leak → SPComp spec.view) → (spec.sim_if → SPComp spec.view))
    (R : (spec.leak → SPComp spec.view) → Env spec.hon (spec.out ⊕ spec.view) → Multiset C) :
    UCEmulatesCSim spec π F sim (fun A Z => ((R A Z).map e).sum) ↔
      QDNSound (P := monomial PUnit.{u + 1} C) (fun _ => e) (ucErr spec π F)
        (realiser spec sim R) :=
  ⟨fun h _ => (qdnSoundAt_ucErr_iff π F _ (realiser spec sim R) _).2 h,
    fun h => (qdnSoundAt_ucErr_iff π F _ (realiser spec sim R) PUnit.unit).1 (h _)⟩

/-- (composition lemma)
Every bound has a realiser: the primitive challenges are the UC challenges, with the bound
as error, and each challenge demands itself once. -/
theorem ucEmulatesCSim_iff_qdnSound_self
    (sim : (spec.leak → SPComp spec.view) → (spec.sim_if → SPComp spec.view))
    (bound : (spec.leak → SPComp spec.view) → Env spec.hon (spec.out ⊕ spec.view) → ℝ≥0∞) :
    UCEmulatesCSim spec π F sim bound ↔
      QDNSound (P := monomial PUnit.{u + 1} (ucChal spec)) (fun _ c => bound c.1 c.2)
        (ucErr spec π F) (realiser spec sim fun A Z => {(A, Z)}) := by
  refine Iff.trans ?_
    (ucEmulatesCSim_iff_qdnSound π F (fun c : ucChal spec => bound c.1 c.2) sim _)
  simp

/-- (composition lemma)
`UCEmulatesC`, Canetti's `∀ A ∃ S` form, is the existence of a realiser with demand `R`. -/
theorem ucEmulatesC_iff_exists_realiser {C : Type w} (e : C → ℝ≥0∞)
    (R : (spec.leak → SPComp spec.view) → Env spec.hon (spec.out ⊕ spec.view) → Multiset C) :
    UCEmulatesC spec π F (fun A Z => ((R A Z).map e).sum) ↔
      ∃ sim, QDNSound (P := monomial PUnit.{u + 1} C) (fun _ => e) (ucErr spec π F)
        (realiser spec sim R) := by
  rw [UCEmulatesC_iff_exists_sim]
  exact exists_congr fun sim => ucEmulatesCSim_iff_qdnSound π F e sim R

/-! ### Hybrid bounds -/

/-- The primitive challenges of a hybrid argument: an adversary against one of the primitive
games `i`, or the statistical token. -/
abbrev HybridChal {ι : Type w} (T : ι → Type w) : Type w := (Σ i, T i) ⊕ PUnit.{w + 1}

/-- The error of a primitive challenge: the advantage `adv i B` against game `i`, and `ε` at the
statistical token. -/
def hybridErr {ι : Type w} {T : ι → Type w} (adv : ∀ i, T i → ℝ≥0∞) (ε : ℝ≥0∞) :
    HybridChal T → ℝ≥0∞ :=
  Sum.elim (fun p => adv p.1 p.2) fun _ => ε

/-- The demand of a hybrid argument: each reduction `B i A Z` once, and the statistical token
once. -/
def hybridDemand {ι : Type w} [Fintype ι] {T : ι → Type w}
    (B : ∀ i, (spec.leak → SPComp spec.view) → Env spec.hon (spec.out ⊕ spec.view) → T i)
    (A : spec.leak → SPComp spec.view) (Z : Env spec.hon (spec.out ⊕ spec.view)) :
    Multiset (HybridChal T) :=
  (Finset.univ.val.map fun i => Sum.inl ⟨i, B i A Z⟩) + {Sum.inr PUnit.unit}

/-- (composition lemma)
**A concrete reduction `Adv ≤ Σ i, Adv_i (B_i A Z) + ε` is a realiser** whose backward
component sends `(A, Z)` to the reductions `B_i A Z` and the statistical token. -/
theorem ucEmulatesCSim_hybrid_iff {ι : Type w} [Fintype ι] {T : ι → Type w}
    (adv : ∀ i, T i → ℝ≥0∞) (ε : ℝ≥0∞)
    (B : ∀ i, (spec.leak → SPComp spec.view) → Env spec.hon (spec.out ⊕ spec.view) → T i)
    (sim : (spec.leak → SPComp spec.view) → (spec.sim_if → SPComp spec.view)) :
    UCEmulatesCSim spec π F sim (fun A Z => (∑ i, adv i (B i A Z)) + ε) ↔
      QDNSound (P := monomial PUnit.{u + 1} (HybridChal T)) (fun _ => hybridErr adv ε)
        (ucErr spec π F) (realiser spec sim (hybridDemand B)) := by
  refine Iff.trans ?_ (ucEmulatesCSim_iff_qdnSound π F (hybridErr adv ε) sim _)
  simp only [hybridDemand, Multiset.map_add, Multiset.map_map, Multiset.sum_add,
    Multiset.map_singleton, Multiset.sum_singleton, Function.comp_def, hybridErr, Sum.elim_inl,
    Sum.elim_inr]
  rfl

end Object

/-! ### The Prop-valued UC object -/

section PropObject

variable {spec : UCSpec.{u, u, u, u, u}}

/-- The UC object of the Dialectica category at the bound `bound`: the predicate at a simulator
map and a challenge `(A, Z)` is `gap ≤ bound A Z`. -/
noncomputable def ucDialObj (π : spec.hon → SPComp (spec.out ⊕ spec.leak))
    (F : spec.hon → SPComp (spec.out ⊕ spec.sim_if))
    (bound : (spec.leak → SPComp spec.view) → Env spec.hon (spec.out ⊕ spec.view) → ℝ≥0∞) :
    DialObj.{u} :=
  ⟨ucPoly spec, fun sim c => ucErr spec π F sim c ≤ bound c.1 c.2⟩

variable (π : spec.hon → SPComp (spec.out ⊕ spec.leak))
  (F : spec.hon → SPComp (spec.out ⊕ spec.sim_if))
  (bound : (spec.leak → SPComp spec.view) → Env spec.hon (spec.out ⊕ spec.view) → ℝ≥0∞)

/-- (composition lemma)
Concrete UC emulation with simulator map `sim` is de Paiva's condition on the point `sim`
of the UC object. -/
theorem ucEmulatesCSim_iff_lensSound
    (sim : (spec.leak → SPComp spec.view) → (spec.sim_if → SPComp spec.view)) :
    UCEmulatesCSim spec π F sim bound ↔
      LensSound DialObj.unit.rel (ucDialObj π F bound).rel
        (⟨fun _ => sim, fun _ _ => PUnit.unit⟩ : Lens y (ucPoly spec)) :=
  ⟨fun h _ c _ => h c.1 c.2, fun h A Z => h PUnit.unit (A, Z) trivial⟩

/-- (composition lemma)
**`UCEmulatesC` is the existence of a realiser**: a morphism of the Dialectica category from
the unit to the UC object. -/
theorem ucEmulatesC_iff_nonempty_hom :
    UCEmulatesC spec π F bound ↔ Nonempty (DialObj.unit ⟶ ucDialObj π F bound) := by
  rw [UCEmulatesC_iff_exists_sim]
  constructor
  · rintro ⟨sim, h⟩
    exact ⟨⟨_, (ucEmulatesCSim_iff_lensSound π F bound sim).1 h⟩⟩
  · rintro ⟨f⟩
    exact ⟨f.lens.toFunA PUnit.unit, fun A Z => f.sound PUnit.unit (A, Z) trivial⟩

end PropObject

/-! ## Composition -/

section Compose

variable {hon out view : Type v} {leak₁ leak₂ leak₃ : Type u}

/-- **The composition morphism of UC objects.** Its forward component composes the simulator
maps; at a challenge `(A, Z)` it demands `(A, Z)` of the first object and `(sim₁ A, Z)` of the
second. -/
def ucCompose :
    DNLens ((ucPoly ⟨hon, out, leak₁, leak₂, view⟩).prod (ucPoly ⟨hon, out, leak₂, leak₃, view⟩))
      (ucPoly ⟨hon, out, leak₁, leak₃, view⟩) where
  toFunA s := s.2 ∘ s.1
  toFunB s c := Sum.inl c ::ₘ {Sum.inr (s.1 c.1, c.2)}

/-- The composition morphism is quantitatively sound: the triangle inequality of the gap. -/
theorem qdnSound_ucCompose (π₁ : hon → SPComp (out ⊕ leak₁)) (π₂ : hon → SPComp (out ⊕ leak₂))
    (π₃ : hon → SPComp (out ⊕ leak₃)) :
    QDNSound
      (prodErr (ucErr ⟨hon, out, leak₁, leak₂, view⟩ π₁ π₂)
        (ucErr ⟨hon, out, leak₂, leak₃, view⟩ π₂ π₃))
      (ucErr ⟨hon, out, leak₁, leak₃, view⟩ π₁ π₃) ucCompose := by
  rintro ⟨s₁, s₂⟩ ⟨A, Z⟩
  have h := DistC.triangle (f := fun a => (π₁ a).bind (mapSum SPComp.pure A))
    (g := fun a => (π₂ a).bind (mapSum SPComp.pure (s₁ A)))
    (k := fun a => (π₃ a).bind (mapSum SPComp.pure (s₂ (s₁ A))))
    (b₁ := Env.gap _ _) (b₂ := Env.gap _ _) (fun _ => le_rfl) (fun _ => le_rfl) Z
  change _ ≤ ucErr ⟨hon, out, leak₁, leak₂, view⟩ π₁ π₂ s₁ (A, Z) +
    (ucErr ⟨hon, out, leak₂, leak₃, view⟩ π₂ π₃ s₂ (s₁ A, Z) + 0)
  rw [add_zero]
  exact h

/-- The backward component of the composite of `ucCompose` with a pairing of realisers: the
demand of the first realiser at `(A, Z)` and of the second at `(sim₁ A, Z)`. -/
theorem ucCompose_comp_pair_toFunB {C : Type w}
    (sim₁ : (leak₁ → SPComp view) → (leak₂ → SPComp view))
    (sim₂ : (leak₂ → SPComp view) → (leak₃ → SPComp view))
    (R₁ : (leak₁ → SPComp view) → Env hon (out ⊕ view) → Multiset C)
    (R₂ : (leak₂ → SPComp view) → Env hon (out ⊕ view) → Multiset C)
    (A : leak₁ → SPComp view) (Z : Env hon (out ⊕ view)) :
    (DNLens.comp ucCompose
      (DNLens.pair (realiser ⟨hon, out, leak₁, leak₂, view⟩ sim₁ R₁)
        (realiser ⟨hon, out, leak₂, leak₃, view⟩ sim₂ R₂))).toFunB PUnit.unit (A, Z) =
      R₁ A Z + R₂ (sim₁ A) Z := by
  change R₁ A Z + (R₂ (sim₁ A) Z + 0) = _
  rw [add_zero]

/-- (composition lemma)
**Transitivity of concrete UC emulation as composition of Diller–Nahm morphisms.** The
realisers of the two statements are paired over the sum of their challenges and composed with
`ucCompose`; the composite is the realiser of the composite statement of `UCEmulatesCSim.trans`.
-/
theorem UCEmulatesCSim.trans_of_qdn
    {π₁ : hon → SPComp (out ⊕ leak₁)} {π₂ : hon → SPComp (out ⊕ leak₂)}
    {π₃ : hon → SPComp (out ⊕ leak₃)}
    {sim₁ : (leak₁ → SPComp view) → (leak₂ → SPComp view)}
    {sim₂ : (leak₂ → SPComp view) → (leak₃ → SPComp view)}
    {b₁ : (leak₁ → SPComp view) → Env hon (out ⊕ view) → ℝ≥0∞}
    {b₂ : (leak₂ → SPComp view) → Env hon (out ⊕ view) → ℝ≥0∞}
    (h₁ : UCEmulatesCSim ⟨hon, out, leak₁, leak₂, view⟩ π₁ π₂ sim₁ b₁)
    (h₂ : UCEmulatesCSim ⟨hon, out, leak₂, leak₃, view⟩ π₂ π₃ sim₂ b₂) :
    UCEmulatesCSim ⟨hon, out, leak₁, leak₃, view⟩ π₁ π₃ (sim₂ ∘ sim₁)
      (fun A Z => b₁ A Z + b₂ (sim₁ A) Z) := by
  have hr₁ : QDNSound
      (P := monomial PUnit.{u + 1}
        (ucChal ⟨hon, out, leak₁, leak₂, view⟩ ⊕ ucChal ⟨hon, out, leak₂, leak₃, view⟩))
      (fun _ => Sum.elim (fun c => b₁ c.1 c.2) fun c => b₂ c.1 c.2)
      (ucErr _ π₁ π₂) (realiser _ sim₁ fun A Z => {Sum.inl (A, Z)}) := by
    intro x c
    refine (h₁ c.1 c.2).trans (le_of_eq ?_)
    change b₁ c.1 c.2 = b₁ c.1 c.2 + 0
    rw [add_zero]
  have hr₂ : QDNSound
      (P := monomial PUnit.{u + 1}
        (ucChal ⟨hon, out, leak₁, leak₂, view⟩ ⊕ ucChal ⟨hon, out, leak₂, leak₃, view⟩))
      (fun _ => Sum.elim (fun c => b₁ c.1 c.2) fun c => b₂ c.1 c.2)
      (ucErr _ π₂ π₃) (realiser _ sim₂ fun A Z => {Sum.inr (A, Z)}) := by
    intro x c
    refine (h₂ c.1 c.2).trans (le_of_eq ?_)
    change b₂ c.1 c.2 = b₂ c.1 c.2 + 0
    rw [add_zero]
  have hc := (hr₁.pair hr₂).comp (qdnSound_ucCompose π₁ π₂ π₃)
  intro A Z
  refine (hc PUnit.unit (A, Z)).trans (le_of_eq ?_)
  rw [ucCompose_comp_pair_toFunB]
  simp

end Compose

/-! ## The identity simulator -/

section Identity

/-- The interface of an adversary on a channel `I`: commands `I`, responses `V`. -/
abbrev advIface (I : Type u) (V : Type v) : PFunctor.{u, v} := monomial I V

/-- The simulator of a lens of adversary interfaces: it sends a command `s` of the simulator
channel to the command `ℓ.toFunA s` of the leakage channel and maps the adversary's response
back along `ℓ.toFunB s`. -/
noncomputable def lensSim {L S : Type u} {V : Type v} (ℓ : Lens (advIface S V) (advIface L V)) :
    (L → SPComp V) → (S → SPComp V) :=
  fun A s => SPComp.map (ℓ.toFunB s) (A (ℓ.toFunA s))

/-- **The identity simulator is the simulator of the identity lens.** -/
theorem lensSim_id {L : Type u} {V : Type v} : lensSim (Lens.id (advIface L V)) = id := by
  funext A s
  exact SPComp.map_id _

/-- Composition of lenses is composition of simulators, in the opposite order. -/
theorem lensSim_comp {L M S : Type u} {V : Type v} (m : Lens (advIface M V) (advIface L V))
    (l : Lens (advIface S V) (advIface M V)) :
    lensSim (Lens.comp m l) = lensSim l ∘ lensSim m := by
  funext A s
  simp [lensSim, Lens.comp, Function.comp_def]

variable {hon out leak view : Type*}

/-- **At the identity simulator the UC object sees only the environment interface**: its error
at `(A, Z)` is the gap between the bare protocol `π` and functionality `F` at the environment
`Env.postcomp (mapSum SPComp.pure A) Z`, which runs the adversary inside the distinguisher. -/
theorem ucErr_id (π F : hon → SPComp (out ⊕ leak)) (A : leak → SPComp view)
    (Z : Env hon (out ⊕ view)) :
    ucErr ⟨hon, out, leak, leak, view⟩ π F id (A, Z) =
      Env.gap π F (Env.postcomp (mapSum SPComp.pure A) Z) := by
  simp [ucErr, Env.gap, Env.postcomp]

/-- (composition lemma)
A statement realised by the identity simulator is a bound on the gap between `π` and `F`
at the environments that absorb the adversary. -/
theorem ucEmulatesCSim_id_iff (π F : hon → SPComp (out ⊕ leak))
    (bound : (leak → SPComp view) → Env hon (out ⊕ view) → ℝ≥0∞) :
    UCEmulatesCSim ⟨hon, out, leak, leak, view⟩ π F id bound ↔
      ∀ A Z, Env.gap π F (Env.postcomp (mapSum SPComp.pure A) Z) ≤ bound A Z := by
  refine forall_congr' fun A => forall_congr' fun Z => ?_
  rw [← ucErr_id]
  rfl

end Identity

end CatCrypt.Crypto.UCDialectica
