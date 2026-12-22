/-
Copyright (c) 2024 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

import all Init.Data.Repr
public import CatCryptCore.Crypto.UC
public import CatCryptCore.Crypto.RC
public import Mathlib.CategoryTheory.Category.Basic

/-!
# UC Emulation via Simulator-Existence Preorders

This file packages UC emulation in the form most convenient for chaining: a
protocol category `(ProtObj, ProtMor)` over `Kl(SPComp)` whose preorder
"there exists a simulator from Q to P" coincides with the existential half
of UC emulation, and a graded variant `approxFact ε` that bounds the
distinguishing distance by `ε`.

## Contents

* A protocol category — objects bundle an interface type with a protocol
  morphism `hon → SPComp (out ⊕ iface)`; morphisms are simulator adapters
  with a commutativity proof.
* `factPre P Q` — there exists a simulator `Q.iface → SPComp P.iface`
  that turns `Q.prot` into `P.prot` exactly.
* `approxFact ε P Q` — same, with the equation relaxed to `sdist ≤ ε`.
* The forward implication to UC emulation: given a witness simulator `S`
  for `factPre P Q` (resp. `approxFact ε P Q`), the UC simulator against
  any adversary `A` is `bind S A` (resp. with the same `ε` bound by the
  post-processing lemma).

## What this file is *not*

The structure here is not an orthogonal/lifting argument. Naming aside,
the core theorem is "exists a universal simulator + bounded sdist ⇒ UC
emulation", proved by Kleisli-composing the simulator with the adversary
and applying `sdist`'s post-processing lemma. The earlier framing as a
"weak factorization system" was rhetorical — there is no small-object
argument or fill-in property in use, and no Kammar–McDermott
result is imported.

## Main definitions

* `ProtObj` — protocol object: interface type + protocol morphism
* `ProtMor` — protocol morphism (simulator adapter with commutativity)
* `factPre` — exact simulator-existence preorder
* `approxFact` — ε-graded simulator-existence preorder
* `IsSimAdapter` — predicate for `mapSum pure _`-shaped Kleisli morphisms
  (acts as identity on the honest output channel)

## Main results

* `protMor_id`, `protMor_comp` — identity and composition for protocol morphisms
* `protMor_comp_assoc` — associativity of composition
* `factPre_refl`, `factPre_trans` — preorder laws
* `exact_factorization_implies_UCEmulatesPerfect` — exact case → perfect UC
* `simAdapter_id`, `simAdapter_comp` — `IsSimAdapter` is closed under
  identity and Kleisli composition
* `approxFact_refl`, `approxFact_trans` — graded preorder laws
* `approxFact_implies_UCEmulates` — graded case → UC emulation at ε
* `approxFact_of_sdist` — bridge from existing sdist framework to approxFact
-/

@[expose] public section

namespace CatCrypt.Crypto

open CatCrypt.Core CatCrypt.Prob

open scoped ENNReal

/-! ## Helper: mapSum Pure Functoriality

The key compositional lemma: `(id ⊕ f) ∘ₖ (id ⊕ g) = id ⊕ (f ∘ₖ g)`.
This is functoriality of the "simulator adapter" construction `f ↦ mapSum pure f`,
and enables simulator composition in the protocol category. -/

/-- `mapSum pure` is functorial under Kleisli composition:
    composing two simulator adapters yields the adapter of the composed simulators. -/
theorem mapSum_pure_kleisli_comp {α β γ δ : Type}
    (f : β → SPComp γ) (g : γ → SPComp δ) :
    (fun x : α ⊕ β => SPComp.bind (mapSum SPComp.pure f x) (mapSum SPComp.pure g))
    = mapSum SPComp.pure (fun b => SPComp.bind (f b) g) := by
  (unfold CatCrypt.Crypto.mapSum; grind [mapSum_inr, SPComp.map])

/-! ## Part 1: Protocol Category

Objects are protocol bundles (interface type + protocol morphism).
Morphisms are simulator adapters with commutativity proofs.

We define these as bare structures (not a Mathlib `Category` instance) to
avoid universe issues with bundled `Type` fields. The categorical properties
(identity, composition, associativity) are proved as standalone lemmas. -/

/-- A protocol object bundles an interface type with a protocol morphism.
    The protocol takes honest inputs and produces `(output ⊕ interface)` values,
    where the interface represents the adversary/simulator communication channel. -/
structure ProtObj (hon out : Type) where
  /-- The adversary/simulator interface type -/
  iface : Type
  /-- The protocol: maps honest inputs to honest output + interface -/
  prot : hon → SPComp (out ⊕ iface)

/-- A protocol morphism from `P` to `Q` consists of a simulator `S` that transforms
    `P`'s interface into `Q`'s interface, together with a proof that post-processing
    `P`'s protocol with `(id ⊕ S)` yields `Q`'s protocol.

    Categorically: morphisms are simulator adapters. A morphism `P → Q` witnesses
    that `Q` is obtained from `P` by applying simulator `S` to `P`'s interface. -/
structure ProtMor {hon out : Type} (P Q : ProtObj hon out) where
  /-- The simulator: transforms `P`'s interface to `Q`'s interface -/
  sim : P.iface → SPComp Q.iface
  /-- Commutativity: `(id ⊕ sim) ∘ₖ P.prot = Q.prot` -/
  comm : ∀ a, SPComp.bind (P.prot a) (mapSum SPComp.pure sim) = Q.prot a

/-- Identity morphism: the identity simulator (`pure`). -/
noncomputable def protMor_id {hon out : Type} (P : ProtObj hon out) :
    ProtMor P P where
  sim := SPComp.pure
  comm := by intro a; rw [mapSum_pure_pure, SPComp.bind_pure]

/-- Composition of protocol morphisms: Kleisli-compose the simulators.
    If `S₁ : P → Q` and `S₂ : Q → R`, then `(S₂ ∘ₖ S₁) : P → R`. -/
noncomputable def protMor_comp {hon out : Type} {P Q R : ProtObj hon out}
    (f : ProtMor P Q) (g : ProtMor Q R) : ProtMor P R where
  sim := fun x => SPComp.bind (f.sim x) g.sim
  comm := by
    intro a
    rw [← mapSum_pure_kleisli_comp f.sim g.sim, ← SPComp.bind_assoc, f.comm, g.comm]

/-- Left identity law for protocol morphism composition. -/
theorem protMor_comp_id_left {hon out : Type} {P Q : ProtObj hon out}
    (f : ProtMor P Q) :
    (protMor_comp (protMor_id P) f).sim = f.sim := by
  funext x; simp [protMor_comp, protMor_id]

/-- Right identity law for protocol morphism composition. -/
theorem protMor_comp_id_right {hon out : Type} {P Q : ProtObj hon out}
    (f : ProtMor P Q) :
    (protMor_comp f (protMor_id Q)).sim = f.sim := by
  funext x; simp [protMor_comp, protMor_id]

/-- Associativity of protocol morphism composition. -/
theorem protMor_comp_assoc {hon out : Type} {P Q R T : ProtObj hon out}
    (f : ProtMor P Q) (g : ProtMor Q R) (h : ProtMor R T) :
    (protMor_comp (protMor_comp f g) h).sim
    = (protMor_comp f (protMor_comp g h)).sim := by
  funext x; simp [protMor_comp]

/-! ## Part 2: Exact Simulator-Existence Preorder

The preorder is **opposite** to morphism direction:
`factPre P Q` ("`P ≤ Q`") holds iff there exists a morphism `Q → P`.

This means: P can be obtained from Q by post-processing Q's interface
via a simulator. Equivalently: Q is the "more ideal" version, and P
is the "more real" version obtained by applying a simulator.

The key theorem: existence of an exact simulator implies perfect UC
emulation. The proof composes the existing simulator with the adversary;
no orthogonality/lifting argument is involved. -/

/-- Simulator-existence preorder: `factPre P Q` means there exists a simulator
    `S : Q.iface → SPComp P.iface` such that `(id ⊕ S) ∘ₖ Q.prot = P.prot`.

    Read: "P is a simulated, post-processed version of Q". -/
def factPre {hon out : Type} (P Q : ProtObj hon out) : Prop :=
  Nonempty (ProtMor Q P)

/-- A morphism `Q → P` directly gives `factPre P Q`. -/
theorem factPre_of_protMor {hon out : Type} {P Q : ProtObj hon out}
    (f : ProtMor Q P) : factPre P Q := ⟨f⟩

/-- Reflexivity: every protocol relates to itself via the identity simulator. -/
theorem factPre_refl {hon out : Type} (P : ProtObj hon out) :
    factPre P P :=
  ⟨protMor_id P⟩

/-- Transitivity: simulator chaining. -/
theorem factPre_trans {hon out : Type} {P Q R : ProtObj hon out}
    (hPQ : factPre P Q) (hQR : factPre Q R) : factPre P R := by
  obtain ⟨fQP⟩ := hPQ
  obtain ⟨fRQ⟩ := hQR
  exact ⟨protMor_comp fRQ fQP⟩

/-- An exact simulator implies perfect UC emulation.

    If `factPre P Q` (i.e., ∃ S with `(id ⊕ S) ∘ₖ Q = P`), then `P` perfectly
    UC-emulates `Q`. For each adversary `A`, the UC simulator is `A ∘ₖ S`:
    the universal simulator `S` is Kleisli-composed with whatever adversary
    the UC obligation puts in front. -/
theorem exact_factorization_implies_UCEmulatesPerfect {hon out : Type}
    {P Q : ProtObj hon out} {view : Type}
    (h : factPre P Q) :
    UCEmulatesPerfect ⟨hon, out, P.iface, Q.iface, view⟩ P.prot Q.prot := by
  obtain ⟨⟨S, hcomm⟩⟩ := h
  intro A
  -- UC simulator: chain S (universal) with A (adversary-specific)
  refine ⟨fun x => SPComp.bind (S x) A, ?_⟩
  -- Show the post-adversary views are equal (hence sdist = 0)
  have heq : (fun a => SPComp.bind (P.prot a) (mapSum SPComp.pure A))
      = (fun a => SPComp.bind (Q.prot a)
          (mapSum SPComp.pure (fun x => SPComp.bind (S x) A))) := by
    funext a
    rw [← hcomm a, SPComp.bind_assoc, mapSum_pure_kleisli_comp]
  rw [heq]; bound

/-! ## Part 3: Simulator Adapter Predicate

A "simulator adapter" is a Kleisli morphism of the form `mapSum pure S`:
it acts as the identity on the honest output channel and routes only the
adversary/simulator interface through `S`. This shape is closed under
identity and Kleisli composition, which is what later sections need. -/

/-- A morphism `f : (X ⊕ Y) → SPComp (X ⊕ Z)` in `Kl(SPComp)` is a
    **simulator adapter** if it acts as the identity on the left component
    and processes only the right component via some `g : Y → SPComp Z`. -/
def IsSimAdapter {X Y Z : Type} (f : (X ⊕ Y) → SPComp (X ⊕ Z)) : Prop :=
  ∃ g : Y → SPComp Z, f = mapSum SPComp.pure g

/-- The identity (`pure`) is a simulator adapter (with `g = pure`). -/
theorem simAdapter_id {X Y : Type} :
    IsSimAdapter (SPComp.pure : (X ⊕ Y) → SPComp (X ⊕ Y)) :=
  ⟨SPComp.pure, mapSum_pure_pure.symm⟩

/-- Simulator adapters are closed under Kleisli composition: if both `f` and
    `g` have the `mapSum pure _` shape, so does their Kleisli composite. -/
theorem simAdapter_comp {X Y Z W : Type}
    {f : (X ⊕ Y) → SPComp (X ⊕ Z)} {g : (X ⊕ Z) → SPComp (X ⊕ W)}
    (hf : IsSimAdapter f) (hg : IsSimAdapter g) :
    IsSimAdapter (fun x => SPComp.bind (f x) g) := by
  obtain ⟨f', rfl⟩ := hf
  obtain ⟨g', rfl⟩ := hg
  exact ⟨fun y => SPComp.bind (f' y) g', mapSum_pure_kleisli_comp f' g'⟩

/-! ## Part 4: Graded Variant (ε-Approximate Simulator Existence)

Lifting everything to the ε-approximate setting using `sdist`. The
approximate preorder is graded: `ε`-witnesses chain by triangle
inequality, matching the sub-SMC structure of sdist.

The central theorem: `approxFact ε P Q → UCEmulates ε`. The proof
composes the universal simulator `S` from `approxFact` with any
adversary `A`, and uses the post-processing lemma to preserve the
`ε` bound. -/

/-- ε-approximate simulator-existence preorder.

    `approxFact ε P Q` means: there exists a simulator `S : Q.iface → SPComp P.iface`
    such that `P.prot` is within statistical distance `ε` of `(id ⊕ S) ∘ₖ Q.prot`.

    This is the graded version of `factPre`. At `ε = 0`, it coincides with
    `factPre` modulo the distinction between sdist = 0 and pointwise equality
    (sdist is a pseudometric). -/
def approxFact (ε : ℝ≥0∞) {hon out : Type} (P Q : ProtObj hon out) : Prop :=
  ∃ S : Q.iface → SPComp P.iface,
    sdist P.prot (fun a => SPComp.bind (Q.prot a) (mapSum SPComp.pure S)) ≤ ε

/-- Reflexivity: identity simulator gives distance 0. -/
theorem approxFact_refl {hon out : Type} (P : ProtObj hon out) :
    approxFact 0 P P := by
  refine ⟨SPComp.pure, ?_⟩
  have : (fun a => SPComp.bind (P.prot a) (mapSum SPComp.pure SPComp.pure))
       = P.prot := by funext a; rw [mapSum_pure_pure, SPComp.bind_pure]
  rw [this]; bound

/-- Monotonicity: tighter bound implies looser bound. -/
theorem approxFact_mono {hon out : Type} {P Q : ProtObj hon out} {ε₁ ε₂ : ℝ≥0∞}
    (h : approxFact ε₁ P Q) (hle : ε₁ ≤ ε₂) :
    approxFact ε₂ P Q := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, le_trans hS hle⟩

/-- Transitivity: simulator chaining gives additive bound.

    Given `approxFact ε₁ P Q` via `S₁` and `approxFact ε₂ Q R` via `S₂`,
    the composed simulator `S₁ ∘ₖ S₂` witnesses `approxFact (ε₁ + ε₂) P R`.

    The proof uses the triangle inequality for `sdist` and the right PPL
    to pass through the intermediate `(id ⊕ S₁) ∘ₖ Q.prot`. -/
theorem approxFact_trans {hon out : Type} {P Q R : ProtObj hon out}
    {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : approxFact ε₁ P Q) (h₂ : approxFact ε₂ Q R) :
    approxFact (ε₁ + ε₂) P R := by
  obtain ⟨S₁, hS₁⟩ := h₁
  obtain ⟨S₂, hS₂⟩ := h₂
  -- Composed simulator: first S₂ (R→Q interface), then S₁ (Q→P interface)
  refine ⟨fun x => SPComp.bind (S₂ x) S₁, ?_⟩
  -- Rewrite target via mapSum_pure_kleisli_comp: (id⊕S₁) ∘ₖ (id⊕S₂) = id⊕(S₂≫ₖS₁)
  have target_eq :
      (fun a => SPComp.bind (R.prot a)
        (mapSum SPComp.pure (fun x => SPComp.bind (S₂ x) S₁)))
      = (fun a => SPComp.bind
          (SPComp.bind (R.prot a) (mapSum SPComp.pure S₂))
          (mapSum SPComp.pure S₁)) := by
    funext a; rw [SPComp.bind_assoc, mapSum_pure_kleisli_comp]
  rw [target_eq]
  -- Triangle inequality via intermediate: (id ⊕ S₁) ∘ₖ Q.prot
  exact le_trans (sdist_triangle _ (fun a => SPComp.bind (Q.prot a) (mapSum SPComp.pure S₁)) _)
    (add_le_add hS₁ (le_trans (sdist_comp_right Q.prot
      (fun a => SPComp.bind (R.prot a) (mapSum SPComp.pure S₂)) (mapSum SPComp.pure S₁)) hS₂))

/-- Exact factorization implies approximate factorization at ε = 0. -/
theorem approxFact_of_factPre {hon out : Type} {P Q : ProtObj hon out}
    (h : factPre P Q) : approxFact 0 P Q := by
  obtain ⟨⟨S, hcomm⟩⟩ := h
  refine ⟨S, ?_⟩
  have : P.prot = (fun a => SPComp.bind (Q.prot a) (mapSum SPComp.pure S)) := by
    funext a; exact (hcomm a).symm
  rw [this]; bound

/-- Approximate simulator-existence implies UC emulation, for arbitrary
    protocol objects `P`, `Q`.

    Given `approxFact ε P Q` with universal simulator `S`, for any adversary `A`,
    the UC simulator is `A ∘ₖ S`. The bound is preserved by the right PPL:
    post-composition with `(id ⊕ A)` doesn't increase sdist. -/
theorem approxFact_implies_UCEmulates {hon out : Type}
    {P Q : ProtObj hon out} {view : Type} {ε : ℝ≥0∞}
    (h : approxFact ε P Q) :
    UCEmulates ε ⟨hon, out, P.iface, Q.iface, view⟩ P.prot Q.prot := by
  obtain ⟨S, hS⟩ := h
  intro A
  -- UC simulator: chain S (universal) with A (adversary-specific)
  refine ⟨fun x => SPComp.bind (S x) A, ?_⟩
  -- Rewrite using mapSum_pure_kleisli_comp: (id⊕A) ∘ₖ (id⊕S) = id⊕(S≫ₖA)
  have target_eq :
      (fun a => SPComp.bind (Q.prot a)
        (mapSum SPComp.pure (fun x => SPComp.bind (S x) A)))
      = (fun a => SPComp.bind
          (SPComp.bind (Q.prot a) (mapSum SPComp.pure S))
          (mapSum SPComp.pure A)) := by
    funext a; rw [SPComp.bind_assoc, mapSum_pure_kleisli_comp]
  rw [target_eq]
  -- Right PPL: post-composing with (id ⊕ A) preserves the sdist bound
  exact le_trans (sdist_comp_right _ _ (mapSum SPComp.pure A)) hS

/-! ## Bridge: Existing sdist Framework → approxFact

The approximate factorization framework subsumes the existing `sdist`
framework for same-interface protocols. When `P.iface = Q.iface`,
the identity simulator (`pure`) witnesses `approxFact ε P Q` from
`sdist P.prot Q.prot ≤ ε`. -/

/-- Same-interface sdist bound gives approximate factorization.

    When both protocols share the same interface type, an `sdist` bound
    directly gives `approxFact` using the identity simulator.
    This bridges the existing `sdist`/game-hopping framework into the
    factorization preorder. -/
theorem approxFact_of_sdist {hon out iface : Type} {ε : ℝ≥0∞}
    (π F : hon → SPComp (out ⊕ iface))
    (h : sdist π F ≤ ε) :
    approxFact ε ⟨iface, π⟩ ⟨iface, F⟩ := by
  refine ⟨SPComp.pure, ?_⟩
  have : (fun a => SPComp.bind (F a) (mapSum SPComp.pure SPComp.pure)) = F := by
    funext a; rw [mapSum_pure_pure, SPComp.bind_pure]
  rw [this]; exact h

/-! ## Part 5: Strength Hierarchy

The three notions in this file relate as follows:

- `factPre P Q` (exact, ungraded): a **single** universal simulator `S`
  that works regardless of the adversary, with exact equality
  `(id ⊕ S) ∘ₖ Q = P`.
- `approxFact ε P Q`: a single universal `S` with approximate equality
  (`sdist ≤ ε`).
- `UCEmulates ε P.prot Q.prot`: for **each** adversary `A` a possibly
  different simulator `S_A` exists.

Thus `factPre → approxFact 0 → UCEmulatesPerfect` and
`approxFact ε → UCEmulates ε`, but the converses are false in general:
UC emulation is strictly weaker because the simulator can depend on
the adversary. -/

/-- UC emulation from approximate simulator-existence. Re-export of
    `approxFact_implies_UCEmulates` under a more discoverable name. -/
theorem UCEmulates_of_approxFact {hon out : Type}
    {P Q : ProtObj hon out} {view : Type} {ε : ℝ≥0∞}
    (h : approxFact ε P Q) :
    UCEmulates ε ⟨hon, out, P.iface, Q.iface, view⟩ P.prot Q.prot :=
  approxFact_implies_UCEmulates h

/-- Perfect UC emulation from exact simulator-existence.
    The composition `factPre → approxFact 0 → UCEmulatesPerfect`. -/
theorem UCEmulatesPerfect_of_factPre {hon out : Type}
    {P Q : ProtObj hon out} {view : Type}
    (h : factPre P Q) :
    UCEmulatesPerfect ⟨hon, out, P.iface, Q.iface, view⟩ P.prot Q.prot :=
  exact_factorization_implies_UCEmulatesPerfect h

/-! ## Part 5: Mathlib Category Instance for Concrete ProtObj -/

section ProtCategory

open CategoryTheory

variable {hon out : Type}

/-- Two concrete protocol morphisms are equal iff their simulator fields agree. -/
@[ext]
theorem ProtMor.ext {P Q : ProtObj hon out}
    {f g : ProtMor P Q} (h : f.sim = g.sim) : f = g := by
  rcases f with ⟨fs, fc⟩; rcases g with ⟨gs, gc⟩
  subst h; rfl

noncomputable instance : CategoryStruct (ProtObj hon out) where
  Hom := ProtMor
  id := protMor_id
  comp := protMor_comp

noncomputable instance : Category (ProtObj hon out) where
  id_comp f := ProtMor.ext (protMor_comp_id_left f)
  comp_id f := ProtMor.ext (protMor_comp_id_right f)
  assoc f g h := ProtMor.ext (protMor_comp_assoc f g h)

end ProtCategory

end CatCrypt.Crypto
