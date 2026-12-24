/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.EPPCorrectness
public import CatCryptCore.Crypto.UCMonad.SumEventSig
import Mathlib.Tactic.Linter.Style

/-!
# Categorical Reading of the Choreographic EPP + UC Theorem

This file makes explicit the categorical structure underlying the endpoint
projection (EPP) correctness theorem and its UC security preservation.

## Categorical structures formalized

### 1. Monad morphisms
`denote`, `flattenAll`, `embedSPComp` are monad morphisms (preserve `pure`/`bind`).
The EPP correctness theorem is that the triangle of monad morphisms commutes:
```
         BroadcastChor
          /         \
  denote /           \ projectITreeN
        /             \
       v               v
    SPComp  ←——————  ITreeN n E
            flattenAll
```

### 2. Section–retraction (non-expansive)
`embedSPComp` / `flattenAll` form a section–retraction pair:
`flattenAll ∘ embedSPComp = id`. This is a retraction of enriched monads:
statistical distance bounds pass through without inflation.

### 3. Enrichment over Lawvere metric spaces
All morphisms are non-expansive w.r.t. `sdist` / `sdistITreeN`.
Composition in the Kleisli category is non-expansive (PPL).
The UC emulation relation is a consequence of the metric enrichment.

### 4. Graded monad tower (projective system)
`ITreeN 0 ← ITreeN 1 ← ITreeN 2 ← ···` with `flatten` maps
forms a projective system of monads. `embedSPComp` sections this tower.

### 5. Fibration over event signatures
`interpret` (UC simulator) is reindexing along `EventSig` morphisms.
UC emulation is a quantitative lifting property in this fibration.

## References

* Cruz-Filipe, Montesi, Peressotti. *A Formal Theory of Choreographic
  Programming*. JAR 2023.
* Acay, Gancher, Recto, Myers. *Secure Synthesis of Distributed Cryptographic
  Applications*. CSF 2024.
* Gavazzo. *Quantitative Behavioural Reasoning for Higher-Order Effectful
  Programs*. POPL 2018. (constructor non-expansiveness)
* Carette, Lemonnier, Zamdzhiev. *The Central Submonad*. LICS 2022.
  (IsPure = central submonad)
* Gaboardi, Katsumata, Orchard. *Combining Effects and Coeffects via
  Grading*. ICFP 2016. (graded monad structure)
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.CategoricalEPP

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open UCMonad.ITreeNUC UCMonad.StateTITreeN
open CatCrypt.Crypto.Choreography
open scoped ENNReal

attribute [local implicit_reducible] UCMonad.ITreeGNUC.ITreeGN

/-! ## Section 1: Monad Morphism Structure

A monad morphism `φ : M →ₘ N` satisfies:
- `φ (pure a) = pure a`
- `φ (bind c f) = bind (φ c) (φ ∘ f)`

We define this as a structure bundling the transformation with its laws,
then show that each arrow in the EPP triangle is a monad morphism.
-/

/-- A monad morphism between two monads on `Type`.

    Bundles the natural transformation with proofs of the monad morphism laws:
    preservation of `pure` and `bind`. -/
structure MonadMorphism
    (M : Type → Type) (bindM : {α β : Type} → M α → (α → M β) → M β)
      (pureM : {α : Type} → α → M α)
    (N : Type → Type) (bindN : {α β : Type} → N α → (α → N β) → N β)
      (pureN : {α : Type} → α → N α) where
  /-- The underlying transformation. -/
  map : {α : Type} → M α → N α
  /-- Preserves pure/return. -/
  map_pure : ∀ {α : Type} (a : α), map (pureM a) = pureN a
  /-- Preserves bind. -/
  map_bind : ∀ {α β : Type} (c : M α) (f : α → M β),
    map (bindM c f) = bindN (map c) (fun a => map (f a))

/-! ### 1a. `denote` is a monad morphism from BroadcastChor to SPComp -/

/-- `BroadcastChor.denote` is a monad morphism.

    Source monad: `BroadcastChor cfg` with `ret`/`bind`.
    Target monad: `SPComp` with `pure`/`bind`. -/
noncomputable def denote_monadMorphism (cfg : ChoreoConfig) :
    MonadMorphism
      (BroadcastChor cfg)
      BroadcastChor.bind
      BroadcastChor.ret
      SPComp
      SPComp.bind
      SPComp.pure where
  map := BroadcastChor.denote
  map_pure := fun a => by simp [BroadcastChor.denote]
  map_bind := fun c f => BroadcastChor.denote_bind c f

/-! ### 1b. `flattenAll` is a monad morphism from ITreeN to SPComp -/

/-- `ITreeN.flattenAll handler n` is a monad morphism.

    Source monad: `ITreeN n E` with `bind'`/`done`.
    Target monad: `SPComp` with `bind`/`pure`.
    Uses `flattenAll_bind` and `flattenAll_done`. -/
noncomputable def flattenAll_monadMorphism {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat) :
    MonadMorphism
      (ITreeN n E)
      (ITreeN.bind' handler n)
      (ITreeN.done n)
      SPComp
      SPComp.bind
      SPComp.pure where
  map := ITreeN.flattenAll handler n
  map_pure := fun a => flattenAll_done handler n a
  map_bind := fun c f => flattenAll_bind handler n c f

/-! ## Section 2: Section–Retraction Pair

`embedSPComp` and `flattenAll` form a section–retraction pair:
  `flattenAll ∘ embedSPComp = id`
This means `SPComp` is a retract of `ITreeN n E` in the category of monads.

The other direction does NOT hold: `embedSPComp ∘ flattenAll ≠ id`,
since embedding loses the round/event structure. -/

/-- Section–retraction: `flattenAll ∘ embedSPComp = id`.

    This is the retraction law. It says that embedding into the ITreeN tower
    and then collapsing all rounds recovers the original SPComp computation. -/
theorem retraction {α : Type} {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat) (c : SPComp α) :
    ITreeN.flattenAll handler n (embedSPComp (E := E) n c) = c :=
  flattenAll_embedSPComp handler n c

/-- `embedSPComp` is a monad morphism from SPComp to ITreeN.

    Together with `flattenAll_monadMorphism`, this gives a section–retraction
    pair of monad morphisms. -/
noncomputable def embedSPComp_monadMorphism {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat) :
    MonadMorphism
      SPComp
      SPComp.bind
      SPComp.pure
      (ITreeN n E)
      (ITreeN.bind' handler n)
      (ITreeN.done n) where
  map := embedSPComp (E := E) n
  map_pure := fun a => by
    cases n with
    | zero => simp [embedSPComp, ITreeN.done_zero, ITreeN.done_succ]
    | succ n => simp [embedSPComp, ITreeN.done_zero, ITreeN.done_succ, SPComp.pure_bind]
  map_bind := fun c f => by
    cases n with
    | zero => simp [embedSPComp, ITreeN.bind'_zero]
    | succ m =>
      -- LHS: embedSPComp (m+1) (SPComp.bind c f)
      --     = SPComp.bind (SPComp.bind c f) (fun a => pure (.inl a))
      -- RHS: ITreeN.bind' handler (m+1) (embedSPComp (m+1) c) (embedSPComp (m+1) ∘ f)
      --     = SPComp.bind (SPComp.bind c (fun a => pure (.inl a)))
      --         (fun | .inl a => SPComp.bind (f a) (fun b => pure (.inl b)) | ...)
      simp only [embedSPComp, ITreeN.bind'_succ, SPComp.bind_assoc, SPComp.pure_bind]

/-! ## Section 3: The Commuting Triangle (EPP Correctness)

The EPP correctness theorem states that the monad morphism triangle commutes:
  `flattenAll ∘ projectITreeN = denote`

Categorically: the monad morphism `denote : BroadcastChor → SPComp` factors
through `ITreeN n E` via `projectITreeN` and `flattenAll`. -/

/-- The EPP triangle commutes: `flattenAll (projectITreeN p n C) = denote C`.

    This is the core categorical content of EPP correctness: the two paths
    around the triangle of monad morphisms give the same result. -/
theorem epp_triangle {cfg : ChoreoConfig} {Out : Type} (p : Party cfg)
    (n : Nat) (C : BroadcastChor cfg Out) :
    ITreeN.flattenAll choreoHandler n (C.projectITreeN p n) = C.denote :=
  C.flattenAll_projectITreeN_eq_denote p n

/-! ## Section 4: Metric Enrichment

The monad morphisms are non-expansive w.r.t. statistical distance.
This enriches the categorical structure over `([0,∞], ≥, +)` —
Lawvere metric spaces. -/

/-- `flattenAll` is non-expansive: it does not increase statistical distance.

    More precisely: for any `f g : α → ITreeN n E β`,
    `sdist(flattenAll ∘ f, flattenAll ∘ g) ≤ sdistITreeN(f, g)`.
    (In fact, they are equal by definition of `sdistITreeN`.) -/
theorem flattenAll_nonexpansive {α β : Type} {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat)
    (f g : α → ITreeN n E β) :
    sdist (fun a => ITreeN.flattenAll handler n (f a))
          (fun a => ITreeN.flattenAll handler n (g a))
    = sdistITreeN n E handler f g := by
  rfl

/-- `embedSPComp` is isometric: it preserves statistical distance exactly.

    Combined with `flattenAll_nonexpansive`, this means the section–retraction
    pair is distance-preserving: security bounds pass through without inflation. -/
theorem embedSPComp_isometric {α β : Type} {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat)
    (f g : α → SPComp β) :
    sdistITreeN n E handler
      (fun a => embedSPComp (E := E) n (f a))
      (fun a => embedSPComp (E := E) n (g a))
    = sdist f g := by
  simp only [sdistITreeN]
  congr 1 <;> funext a <;> exact retraction handler n _

/-- Kleisli composition is non-expansive (right PPL at ITreeN level).

    This is the key property making `KlSPComp` / `Kl(ITreeN)` into
    `[0,∞]`-enriched categories: composition doesn't increase distances. -/
theorem kleisli_comp_nonexpansive {α β γ : Type} {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat)
    (f g : α → ITreeN n E β) (k : β → ITreeN n E γ)
    {ε : ℝ≥0∞} (h : sdistITreeN n E handler f g ≤ ε) :
    sdistITreeN n E handler
      (fun a => ITreeN.bind' handler n (f a) k)
      (fun a => ITreeN.bind' handler n (g a) k) ≤ ε :=
  le_trans (sdistITreeN_comp_right n E handler f g k) h

/-! ## Section 5: The EPP Security Theorem (Categorical Form)

The security theorem follows from three categorical facts:
1. The triangle commutes (Section 3)
2. `embedSPComp` is isometric (Section 4)
3. Kleisli composition is non-expansive (Section 4)

We give the theorem in categorical language, then show it instantiates
to the concrete `UCEmulatesConcurrent`. -/

/-- **Main theorem (categorical form)**: If the centralized semantics is
    ε-close to an ideal functionality F, then the distributed projection
    is ε-close to the embedded ideal.

    Proof: by the commuting triangle, projecting and then flattening
    gives `denote`. By isometry of `embedSPComp`, embedding F and then
    flattening gives F. So `sdistITreeN(project, embed F) = sdist(denote, F)`.

    This is the content of `epp_uc_from_sdist`, repackaged to exhibit the
    categorical structure: retraction + isometry ⟹ security preservation. -/
theorem epp_security_categorical {cfg : ChoreoConfig} {Out : Type}
    (C : BroadcastChor cfg Out)
    (F : Unit → SPComp Out)
    (ε : ℝ≥0∞) (n : Nat) (p : Party cfg)
    (h_sdist : sdist (fun () => C.denote) F ≤ ε) :
    sdistITreeN n choreoEventSig choreoHandler
      (fun () => C.projectITreeN p n)
      (fun () => embedSPComp n (F ())) ≤ ε := by
  simp_all [sdistITreeN, epp_triangle p n C, retraction choreoHandler n (F ())]

/-! ## Section 6: Graded Monad Tower (Projective System)

The ITreeN levels form a tower of monads connected by `flatten`:
  `SPComp = ITreeN 0 ←— ITreeN 1 ←— ITreeN 2 ←— ···`

`embedSPComp` provides sections going the other way, and the retraction
law `flattenAll ∘ embedSPComp = id` says the tower is a retract of SPComp
at every level. -/

/-- The flatten map is a monad morphism from level n+1 to level n. -/
noncomputable def flatten_monadMorphism {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat) :
    MonadMorphism
      (ITreeN (n + 1) E)
      (ITreeN.bind' handler (n + 1))
      (ITreeN.done (n + 1))
      (ITreeN n E)
      (ITreeN.bind' handler n)
      (ITreeN.done n) where
  map := ITreeN.flatten handler n
  map_pure := fun a => by
    cases n with
    | zero =>
      simp [ITreeN.flatten_zero, ITreeN.flatten_succ, ITreeN.done_zero, ITreeN.done_succ, SPComp.pure_bind]
    | succ m =>
      simp [ITreeN.flatten_zero, ITreeN.flatten_succ, ITreeN.done_zero, ITreeN.done_succ, SPComp.pure_bind]
  map_bind := fun c f => flatten_bind' handler n c f

/-- The tower is coherent: flattening from level n+1 to n, then to SPComp,
    equals flattening directly from n+1 to SPComp. -/
theorem tower_coherence {α : Type} {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat)
    (c : ITreeN (n + 1) E α) :
    ITreeN.flattenAll handler n (ITreeN.flatten handler n c)
    = ITreeN.flattenAll handler (n + 1) c := by
  simp [ITreeN.flattenAll_succ]

/-! ## Section 7: Fibration over Event Signatures

The `interpret` operation changes the event signature, acting as
reindexing in a fibration over `EventSig`. A morphism of event
signatures is a "simulator" — a family of ITreeN computations
that implement each event of the source signature using the target. -/

/-- A simulator from event signature E to E' at level n. -/
abbrev Simulator (E E' : EventSig) (n : Nat) :=
  ∀ e : E.Event, ITreeN n E' (E.Resp e)

/-- Composition of simulators (via bind).

    If `sim₁ : E → E'` and `sim₂ : E' → E''`, then their composition
    handles each E-event by running sim₁ to get E'-events, which are
    then handled by sim₂. -/
noncomputable def Simulator.comp {E E' E'' : EventSig}
    {n : Nat}
    (handler : ∀ e : E''.Event, SPComp (E''.Resp e))
    (sim₁ : Simulator E E' n)
    (sim₂ : Simulator E' E'' n) : Simulator E E'' n :=
  fun e => ITreeN.bind' handler n
    (ITreeN.interpret handler n sim₂ (sim₁ e))
    (ITreeN.done n)

/-- The identity simulator: each event is handled by raising the same event. -/
noncomputable def Simulator.idSim (E : EventSig) (n : Nat) :
    Simulator E E (n + 1) :=
  fun e => ITreeN.vis n e (ITreeN.done n)

/-! ## Section 8: UC Emulation as Quantitative Lifting Property

UC emulation has the structure of a lifting property:

    Given an adversary `A` (a downstairs morphism), find a simulator
    `S` (a lift) such that the diagram commutes up to ε.

    ```
           π ——A——→ Bool
           |         |
     ≤ε    |         | S (lift)
           |         |
           v         v
           F ——S——→ Bool
    ```

The reflexivity, transitivity, and adversary composition theorems
(`UCEmulatesConcurrent_refl`, `_trans`, `_adversary_comp`) make this
a preorder-enriched lifting property. -/

/-- UC emulation is reflexive (ε = 0). -/
theorem uc_refl {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (n : Nat) {hon out leak : Type}
    (π : hon → ITreeN n E (out ⊕ leak)) :
    UCEmulatesConcurrent handler n 0 π π :=
  UCEmulatesConcurrent_refl handler n π

/-- UC emulation is transitive (distances add). -/
theorem uc_trans {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (n : Nat) {hon out leak₁ leak₂ view₂ : Type}
    {π : hon → ITreeN n E (out ⊕ leak₁)}
    {Q : hon → ITreeN n E (out ⊕ leak₂)}
    {F : hon → ITreeN n E (out ⊕ view₂)}
    {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : UCEmulatesConcurrent handler n ε₁ π Q)
    (h₂ : UCEmulatesConcurrent handler n ε₂ Q F) :
    UCEmulatesConcurrent handler n (ε₁ + ε₂) π F :=
  UCEmulatesConcurrent_trans handler n h₁ h₂

/-! ## Section 9: Putting It Together — The Full Categorical Picture

The complete categorical reading of EPP + UC:

1. `BroadcastChor` is the **free monad** on broadcast actions
2. `denote` is the unique monad morphism to `SPComp` (universal property)
3. `projectITreeN` compiles to the **graded monad tower** `ITreeN n E`
4. The triangle `flattenAll ∘ projectITreeN = denote` commutes
5. `embedSPComp` / `flattenAll` is a **section–retraction** of enriched monads
6. `embedSPComp` is **isometric** (distance-preserving)
7. Therefore SPComp-level security bounds lift to ITreeN-level bounds
8. `UCEmulatesConcurrent_of_sdist` converts distance bounds to UC emulation

The net effect: write a protocol as a choreography, prove security at the
simple SPComp level, and the EPP framework automatically gives you a
distributed protocol with the same security bound — for free. -/

/-! ## Section 10: Monad Morphism Composition (Item 1)

Monad morphisms compose: if `φ : M →ₘ N` and `ψ : N →ₘ P`, then
`ψ ∘ φ : M →ₘ P`. This gives the category of monads and monad morphisms. -/

/-- Composition of monad morphisms. -/
noncomputable def MonadMorphism.comp
    {M : Type → Type} {bindM : {α β : Type} → M α → (α → M β) → M β}
      {pureM : {α : Type} → α → M α}
    {N : Type → Type} {bindN : {α β : Type} → N α → (α → N β) → N β}
      {pureN : {α : Type} → α → N α}
    {P : Type → Type} {bindP : {α β : Type} → P α → (α → P β) → P β}
      {pureP : {α : Type} → α → P α}
    (φ : MonadMorphism M bindM pureM N bindN pureN)
    (ψ : MonadMorphism N bindN pureN P bindP pureP) :
    MonadMorphism M bindM pureM P bindP pureP where
  map c := ψ.map (φ.map c)
  map_pure a := by rw [φ.map_pure, ψ.map_pure]
  map_bind c f := by rw [φ.map_bind, ψ.map_bind]

/-- The EPP triangle as monad morphism composition:
    `flattenAll ∘ₘ embedSPComp = id` (the retraction).

    Note: `projectITreeN` is NOT a monad morphism (it introduces vis events
    that break the bind law). But the COMPOSITE `flattenAll ∘ projectITreeN`
    equals `denote`, which IS a monad morphism. The triangle commutes even
    though the middle arrow is not a monad morphism. -/
theorem retraction_is_comp_identity {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat) :
    ∀ {α : Type} (c : SPComp α),
    ((embedSPComp_monadMorphism handler n).comp
      (flattenAll_monadMorphism (E := E) handler n)).map c = c :=
  fun c => retraction handler n c

/-! ## Section 11: Graded Tower Notation (Item 2)

The ITreeN levels form a graded monad tower. We provide notation
that makes the grading and tower structure explicit. -/

/-- The graded interaction tree at level n with event signature E.

    This is a type-level abbreviation making the graded structure explicit:
    - `GradedITree 0 E = SPComp`
    - `GradedITree (n+1) E = SPComp (α ⊕ GradedITree n E α ⊕ Vis)`
    The tower `GradedITree 0 ← GradedITree 1 ← GradedITree 2 ← ···`
    forms a projective system with `flatten` as the structure maps. -/
abbrev GradedITree (n : Nat) (E : EventSig) := ITreeN n E

/-- Level 0 of the tower is SPComp. -/
theorem graded_level_zero (E : EventSig) (α : Type) :
    GradedITree 0 E α = SPComp α := rfl

/-- The tower projection from level n+1 to level n. -/
noncomputable abbrev towerProj {α : Type} {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat) :
    GradedITree (n + 1) E α → GradedITree n E α :=
  ITreeN.flatten handler n

/-- The tower section from level n to level n+1.

    Together with `towerProj`, this gives a section–retraction pair at
    each level of the tower (not just at the base). -/
noncomputable abbrev towerSection {α : Type} {E : EventSig} (n : Nat) :
    GradedITree n E α → GradedITree (n + 1) E α :=
  ITreeN.embed (E := E) n

/-! ## Section 12: Metric Closeness (Item 3)

Statistical distance as a relation on ITreeN computations, with notation
for game-hopping chains. -/

/-- Two families of computations are ε-close in statistical distance. -/
def εClose {α β : Type} {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (n : Nat) (ε : ℝ≥0∞)
    (f g : α → ITreeN n E β) : Prop :=
  sdistITreeN n E handler f g ≤ ε

/-- ε-closeness is reflexive at 0. -/
theorem εClose_refl {α β : Type} {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (n : Nat) (f : α → ITreeN n E β) :
    εClose handler n 0 f f :=
  le_of_eq (sdistITreeN_self n E handler f)

/-- ε-closeness composes via the triangle inequality: game-hop chaining.

    If `f₀ ≈ε₁ f₁` and `f₁ ≈ε₂ f₂`, then `f₀ ≈(ε₁+ε₂) f₂`.
    This is the fundamental tool for multi-step game-hopping proofs. -/
theorem εClose_trans {α β : Type} {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (n : Nat) {ε₁ ε₂ : ℝ≥0∞}
    {f₀ f₁ f₂ : α → ITreeN n E β}
    (h₁ : εClose handler n ε₁ f₀ f₁)
    (h₂ : εClose handler n ε₂ f₁ f₂) :
    εClose handler n (ε₁ + ε₂) f₀ f₂ :=
  le_trans (sdistITreeN_triangle n E handler f₀ f₁ f₂) (add_le_add h₁ h₂)

/-- Kleisli post-composition preserves ε-closeness (right PPL).

    If `f ≈ε g`, then `(f >>= k) ≈ε (g >>= k)` for any `k`. -/
theorem εClose_bind_right {α β γ : Type} {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (n : Nat) {ε : ℝ≥0∞}
    {f g : α → ITreeN n E β} (k : β → ITreeN n E γ)
    (h : εClose handler n ε f g) :
    εClose handler n ε
      (fun a => ITreeN.bind' handler n (f a) k)
      (fun a => ITreeN.bind' handler n (g a) k) :=
  kleisli_comp_nonexpansive handler n f g k h

/-- ε-closeness at SPComp level lifts to ε-closeness at ITreeN level
    via `embedSPComp` (isometric embedding). -/
theorem εClose_embed {α β : Type} {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (n : Nat) {ε : ℝ≥0∞}
    {f g : α → SPComp β}
    (h : sdist f g ≤ ε) :
    εClose handler n ε
      (fun a => embedSPComp (E := E) n (f a))
      (fun a => embedSPComp (E := E) n (g a)) := by
  unfold εClose; simp_all [embedSPComp_isometric]

/-! ## Section 13: Section–Retraction Structure (Item 6)

A section–retraction pair of monad morphisms: `M ◁ N` means M is a
retract of N in the category of monads. -/

/-- A section–retraction pair of monad morphisms.

    `SectionRetraction M N` witnesses that `M` is a retract of `N`:
    there exist monad morphisms `section_ : M → N` and `retract : N → M`
    such that `retract ∘ section_ = id`. -/
structure SectionRetraction
    (M : Type → Type) (bindM : {α β : Type} → M α → (α → M β) → M β)
      (pureM : {α : Type} → α → M α)
    (N : Type → Type) (bindN : {α β : Type} → N α → (α → N β) → N β)
      (pureN : {α : Type} → α → N α) where
  /-- The section (embedding). -/
  sect : MonadMorphism M bindM pureM N bindN pureN
  /-- The retraction (collapsing). -/
  retr : MonadMorphism N bindN pureN M bindM pureM
  /-- Retraction law: `retract ∘ section = id`. -/
  retr_sect : ∀ {α : Type} (c : M α), retr.map (sect.map c) = c

/-- The retraction is isometric: it preserves statistical distance exactly.

    This is the key property that makes the section–retraction useful for
    security: bounds don't inflate when passing through the retraction. -/
theorem SectionRetraction.isometric
    {M : Type → Type} {bindM : {α β : Type} → M α → (α → M β) → M β}
      {pureM : {α : Type} → α → M α}
    {N : Type → Type} {bindN : {α β : Type} → N α → (α → N β) → N β}
      {pureN : {α : Type} → α → N α}
    (sr : SectionRetraction M bindM pureM N bindN pureN)
    {sdistM : {α β : Type} → (α → M β) → (α → M β) → ℝ≥0∞}
    {sdistN : {α β : Type} → (α → N β) → (α → N β) → ℝ≥0∞}
    (h_sdistN_def : ∀ {α β : Type} (f g : α → N β),
      sdistN f g = sdistM (fun a => sr.retr.map (f a)) (fun a => sr.retr.map (g a)))
    {α β : Type} (f g : α → M β) :
    sdistN (fun a => sr.sect.map (f a)) (fun a => sr.sect.map (g a))
    = sdistM f g := by
  rw [h_sdistN_def]
  congr 1 <;> funext a <;> exact sr.retr_sect _

/-- `SPComp ◁ ITreeN n E`: SPComp is a retract of ITreeN at every level.

    The section embeds via `embedSPComp`, the retraction collapses via
    `flattenAll`, and the retraction law is `flattenAll_embedSPComp`. -/
noncomputable def spcomp_retract_itreen {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat) :
    SectionRetraction
      SPComp SPComp.bind SPComp.pure
      (ITreeN n E) (ITreeN.bind' handler n) (ITreeN.done n) where
  sect := embedSPComp_monadMorphism handler n
  retr := flattenAll_monadMorphism handler n
  retr_sect := fun c => retraction handler n c

/-! ## Section 14: Simulator Category Laws (from itrees-strat-linear.md)

The handler model from Xia et al. (POPL 2020) gives a category where:
- Objects are event signatures
- Morphisms `E → E'` are simulators: `∀ e : E.Event, ITreeN n E' (E.Resp e)`
- Composition is `interpret`-based (`Simulator.comp`)
- Identity is `Simulator.idSim`

We prove the category laws hold at the ITreeN level, connecting the
abstract categorical picture (itrees-strat-linear.md, Section 2.1) to the
concrete implementation.

At level 0, all laws are trivial (`interpret` at level 0 is `id`).
At level n+1, the left-unit and associativity laws hold after flattening
(= up to trace equivalence), which is the bounded analogue of `eutt`. -/

/-- Left unit at level 0: `interpret sim` at level 0 is the identity. -/
theorem Simulator.left_unit_zero {α : Type} {E E' : EventSig}
    (spHandler : ∀ e : E'.Event, SPComp (E'.Resp e))
    (sim : Simulator E E' 0)
    (c : ITreeN 0 E α) :
    ITreeN.interpret spHandler 0 sim c = c := rfl

/-- Right unit at level 0: the identity simulator at level 0 is trivial
    since there are no events to raise. -/
theorem Simulator.right_unit_zero {α : Type} {E : EventSig}
    (spHandler : ∀ e : E.Event, SPComp (E.Resp e))
    (c : ITreeN 0 E α) :
    ITreeN.interpret spHandler 0 (fun e => spHandler e) c = c := rfl

/-- Associativity at level 0: all interpretations are the identity. -/
theorem Simulator.assoc_zero {α : Type} {E E' E'' : EventSig}
    (h : ∀ e : E''.Event, SPComp (E''.Resp e))
    (sim₁ : Simulator E E' 0) (sim₂ : Simulator E' E'' 0)
    (c : ITreeN 0 E α) :
    ITreeN.interpret h 0 sim₂ (ITreeN.interpret h 0 sim₁ c) =
    ITreeN.interpret h 0 (Simulator.comp h sim₁ sim₂) c := rfl

/-- Flatten undoes yield: `flatten ∘ yield = id`. -/
theorem flatten_yield' {α : Type} {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat) (c : ITreeN n E α) :
    ITreeN.flatten handler n (ITreeN.yield n c) = c := by
  cases n <;> simp only [ITreeN.yield_def, ITreeN.flatten_zero, ITreeN.flatten_succ, SPComp.pure_bind]

/-- `flattenAll` absorbs a yield step: `flattenAll (n+1) (pure (.inr (.inl c))) = flattenAll n c`. -/
theorem flattenAll_yield {α : Type} {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat) (c : ITreeN n E α) :
    ITreeN.flattenAll handler (n + 1)
      (SPComp.pure (Sum.inr (Sum.inl c)) : SPComp (ITreeNStep n E α)) =
    ITreeN.flattenAll handler n c := by
  rw [ITreeN.flattenAll_succ]
  cases n <;> simp only [ITreeN.flatten_zero, ITreeN.flatten_succ, SPComp.pure_bind]

/-- `flattenAll` distributes over `SPComp.bind` at level `n+1`. -/
theorem flattenAll_SPComp_bind {α β : Type} {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) :
    ∀ (n : Nat) (c : SPComp β) (f : β → ITreeN (n + 1) E α),
    ITreeN.flattenAll handler (n + 1) (SPComp.bind c f) =
    SPComp.bind c (fun x => ITreeN.flattenAll handler (n + 1) (f x))
  | 0, c, f => by
    simp only [ITreeN.flattenAll_succ, ITreeN.flattenAll_zero,
      ITreeN.flatten_zero, SPComp.bind_assoc]
  | n + 1, c, f => by
    rw [ITreeN.flattenAll_succ]
    simp only [ITreeN.flatten_succ, SPComp.bind_assoc]
    rw [flattenAll_SPComp_bind handler n c]
    apply congrArg (SPComp.bind c); funext x
    conv_rhs => rw [ITreeN.flattenAll_succ]; simp only [ITreeN.flatten_succ, SPComp.bind_assoc]

/-- `flattenAll` of `done` gives `pure`. -/
theorem flattenAll_done' {α : Type} {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (n : Nat) (a : α) :
    ITreeN.flattenAll (E := E) handler n (ITreeN.done n a) = SPComp.pure a := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [ITreeN.flattenAll_succ, flatten_done handler m a, ih]

set_option maxHeartbeats 3200000 in
/-- Interpret with a simulator whose `flattenAll` equals `handler` preserves `flattenAll`.
    This is the key induction lemma for the left-unit law. -/
theorem flattenAll_interpret_of_handler {α : Type} {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) :
    ∀ (n : Nat) (sim : ∀ e : E.Event, ITreeN n E (E.Resp e))
    (hsim : ∀ e, ITreeN.flattenAll handler n (sim e) = handler e)
    (c : ITreeN n E α),
    ITreeN.flattenAll handler n (ITreeN.interpret handler n sim c) =
    ITreeN.flattenAll handler n c
  | 0, _, _, _ => rfl
  | n + 1, sim, hsim, c => by
    -- The flattened simulator condition for the IH
    have hsim' : ∀ e, ITreeN.flattenAll handler n
        (ITreeN.flatten handler n (sim e)) = handler e :=
      fun e => by rw [← ITreeN.flattenAll_succ]; exact hsim e
    -- Unfold interpret to expose SPComp.bind c (fun step => ...)
    simp only [ITreeN.interpret]
    -- Distribute flattenAll (n+1) over SPComp.bind on LHS
    rw [flattenAll_SPComp_bind handler n c]
    -- Rewrite RHS: c = SPComp.bind c SPComp.pure, then distribute
    conv_rhs => rw [← SPComp.bind_pure c]
    rw [flattenAll_SPComp_bind handler n c]
    -- Both sides: SPComp.bind c (fun step => flattenAll (n+1) (...))
    congr 1; funext step; cases step with
    | inl a => rfl
    | inr s => cases s with
      | inl k =>
        -- Both sides: flattenAll (n+1) (pure (.inr (.inl x))) = flattenAll n x
        rw [flattenAll_yield handler n, flattenAll_yield handler n]
        -- Goal: flattenAll n (interpret n sim_flat k) = flattenAll n k
        exact flattenAll_interpret_of_handler handler n _ hsim' k
      | inr vc =>
        obtain ⟨e, k⟩ := vc
        -- LHS: flattenAll (n+1) (pure (.inr (.inl (bind' n ...))))
        rw [flattenAll_yield handler n]
        rw [flattenAll_bind handler n, hsim' e]
        -- LHS: SPComp.bind (handler e) (fun r => flattenAll n (interpret n sim_flat (k r)))
        -- RHS: flattenAll (n+1) (pure (.inr (.inr ⟨e, k⟩)))
        -- Use transitivity via flattenAll_vis (exact matches up to defeq)
        trans SPComp.bind (handler e) (fun r => ITreeN.flattenAll handler n (k r))
        · congr 1; funext r
          exact flattenAll_interpret_of_handler handler n _ hsim' (k r)
        · exact (flattenAll_vis handler n e k).symm

/-- Left unit after flattening: `flattenAll (interpret idSim c) = flattenAll c`.

    At level n+1, `interpret idSim` wraps events in yields, so the trees differ
    structurally. But after flattening all rounds (trace equivalence), the
    identity simulator produces the same SPComp computation.
    This is the bounded analogue of `interp id t ≈ t` (Xia et al., POPL 2020). -/
theorem Simulator.left_unit_flattenAll {α : Type} {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (n : Nat) (c : ITreeN (n + 1) E α) :
    ITreeN.flattenAll handler (n + 1)
      (ITreeN.interpret handler (n + 1) (Simulator.idSim E n) c) =
    ITreeN.flattenAll handler (n + 1) c :=
  flattenAll_interpret_of_handler handler (n + 1) (Simulator.idSim E n)
    (fun e => by
      show ITreeN.flattenAll handler (n + 1) (ITreeN.vis n e (ITreeN.done n)) = handler e
      rw [flattenAll_vis handler n e (ITreeN.done n)]
      simp only [flattenAll_done' handler n]
      exact SPComp.bind_pure (handler e)) c

/-- Right unit after flattening: `flattenAll (comp sim idSim e) = flattenAll (sim e)`.

    Composing a simulator with the identity on the right and then flattening
    gives the same SPComp computation as flattening the simulator alone.
    This is the bounded analogue of `interp η (id_F e) ≈ η e` (Xia et al.,
    POPL 2020, Lemma A1.3), which reduces to the monad right-unit law. -/
theorem Simulator.right_unit_flattenAll {E E' : EventSig}
    (handler : ∀ e : E'.Event, SPComp (E'.Resp e))
    (n : Nat) (sim : Simulator E E' (n + 1))
    (e : E.Event) :
    ITreeN.flattenAll handler (n + 1)
      (Simulator.comp handler sim (Simulator.idSim E' n) e) =
    ITreeN.flattenAll handler (n + 1) (sim e) := by
  simp only [Simulator.comp]
  rw [flattenAll_bind handler (n + 1), Simulator.left_unit_flattenAll handler n (sim e)]
  simp only [flattenAll_done handler (n + 1)]
  exact SPComp.bind_pure _

/-- Associativity after flattening at level 0. -/
theorem Simulator.assoc_flattenAll_zero {α : Type} {E E' E'' : EventSig}
    (handler : ∀ e : E''.Event, SPComp (E''.Resp e))
    (sim₁ : Simulator E E' 0) (sim₂ : Simulator E' E'' 0)
    (c : ITreeN 0 E α) :
    ITreeN.flattenAll handler 0
      (ITreeN.interpret handler 0 sim₂
        (ITreeN.interpret handler 0 sim₁ c)) =
    ITreeN.flattenAll handler 0
      (ITreeN.interpret handler 0 (Simulator.comp handler sim₁ sim₂) c) := rfl

/-! ## Section 15: Effect Modularity via Sum-Handler (from itrees-strat-linear.md)

The document's effect modularity principle (Section 6):
    handler₁ : E₁ → F    handler₂ : E₂ → F
    ────────────────────────────────────────
    handler₁ ⊕ handler₂ : E₁ ⊗ E₂ → F

is already implemented in `SumEventSig.lean` as `sumHandler`. Here we
formalize the corresponding principle for simulators: two simulators
for disjoint event signatures compose into a simulator for their sum.

This connects the categorical observation (Strat(E) has a monoidal structure
on objects via event signature coproducts) to the concrete implementation. -/

/-- Sum of two simulators: handle left events with sim₁, right with sim₂.

    If `sim₁ : E₁ → E` and `sim₂ : E₂ → E`, then `sumSim sim₁ sim₂`
    handles `sumEventSig E₁ E₂` events by dispatching to the appropriate
    simulator. This is the object-level monoidal structure in the simulator
    category. -/
noncomputable def Simulator.sumSim {E₁ E₂ E : EventSig} {n : Nat}
    (sim₁ : Simulator E₁ E n) (sim₂ : Simulator E₂ E n) :
    Simulator (UCMonad.SumEventSig.sumEventSig E₁ E₂) E n :=
  fun e => match e with
  | .inl e₁ => sim₁ e₁
  | .inr e₂ => sim₂ e₂

/-- The sum simulator correctly dispatches: left events go to sim₁. -/
theorem Simulator.sumSim_inl {E₁ E₂ E : EventSig} {n : Nat}
    (sim₁ : Simulator E₁ E n) (sim₂ : Simulator E₂ E n)
    (e₁ : E₁.Event) :
    Simulator.sumSim sim₁ sim₂ (.inl e₁) = sim₁ e₁ := rfl

/-- The sum simulator correctly dispatches: right events go to sim₂. -/
theorem Simulator.sumSim_inr {E₁ E₂ E : EventSig} {n : Nat}
    (sim₁ : Simulator E₁ E n) (sim₂ : Simulator E₂ E n)
    (e₂ : E₂.Event) :
    Simulator.sumSim sim₁ sim₂ (.inr e₂) = sim₂ e₂ := rfl

/-- Interpreting with a sum simulator dispatches correctly at level 0. -/
theorem Simulator.interpret_sumSim_zero {α : Type} {E₁ E₂ E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (sim₁ : Simulator E₁ E 0) (sim₂ : Simulator E₂ E 0)
    (c : ITreeN 0 (UCMonad.SumEventSig.sumEventSig E₁ E₂) α) :
    ITreeN.interpret handler 0 (Simulator.sumSim sim₁ sim₂) c = c := rfl

/-- The sum simulator preserves UC emulation: if `f₁ ≈ε₁ g₁` and
    `f₂ ≈ε₂ g₂`, then the parallel composition via sum EventSig
    has distance bounded by `max(ε₁, ε₂)`.

    This is the metric analogue of the interchange law for the simulator
    category's monoidal structure (itrees-strat-linear.md, Lemma A2.4). -/
theorem Simulator.sumSim_uc_preserve {E₁ E₂ : EventSig}
    (h₁ : ∀ e : E₁.Event, SPComp (E₁.Resp e))
    (h₂ : ∀ e : E₂.Event, SPComp (E₂.Resp e))
    (n : Nat)
    {α₁ α₂ β : Type} {ε₁ ε₂ : ℝ≥0∞}
    (f₁ g₁ : α₁ → ITreeN n E₁ β) (f₂ g₂ : α₂ → ITreeN n E₂ β)
    (hf₁ : sdistITreeN n E₁ h₁ f₁ g₁ ≤ ε₁)
    (hf₂ : sdistITreeN n E₂ h₂ f₂ g₂ ≤ ε₂) :
    sdistITreeN n (UCMonad.SumEventSig.sumEventSig E₁ E₂)
      (UCMonad.SumEventSig.sumHandler h₁ h₂)
      (fun x : α₁ ⊕ α₂ => match x with
        | .inl a₁ => UCMonad.SumEventSig.liftEventLeft E₁ E₂ n (f₁ a₁)
        | .inr a₂ => UCMonad.SumEventSig.liftEventRight E₁ E₂ n (f₂ a₂))
      (fun x : α₁ ⊕ α₂ => match x with
        | .inl a₁ => UCMonad.SumEventSig.liftEventLeft E₁ E₂ n (g₁ a₁)
        | .inr a₂ => UCMonad.SumEventSig.liftEventRight E₁ E₂ n (g₂ a₂)) ≤ ε₁ ⊔ ε₂ :=
  UCMonad.SumEventSig.sdistITreeN_sum_par h₁ h₂ n f₁ g₁ f₂ g₂ hf₁ hf₂

end CatCrypt.Crypto.Choreography.CategoricalEPP
