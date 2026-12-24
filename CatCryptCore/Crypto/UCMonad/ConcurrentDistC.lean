/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCMonad.StateTITreeNCompose
public import CatCryptCore.Crypto.UCConcrete

@[expose] public section
set_option autoImplicit false

/-!
# Concrete Distance and Concrete UC Emulation over `ITreeN`

The distance between two Kleisli morphisms into `ITreeN n E` bounded per
environment rather than by a single number, and the concurrent stateful UC
emulation notion built on it.

`sdistITreeN n E handler f g` is by definition `sdist` of the flattened
morphisms `fun a => ITreeN.flattenAll handler n (f a)`, so the concrete
distance `DistC` of `CatCryptCore.Crypto.UCConcrete` applies to it unchanged:
`DistCITreeN` is `DistC` at the flattened pair.

In `UCEmulatesConcurrentStatefulC` the bound is a function of the adversary
and of the environment. A bound of the form `bound A Z = prfAdvantage (B A Z)`
for an explicit reduction `B` constrains every adversary individually, which a
single numeric `ε` quantified outside the adversary does not.

## Main definitions

* `DistCITreeN n E handler f g bound` — every environment `Z` distinguishes the
  flattenings of `f` and `g` with gap at most `bound Z`.
* `UCEmulatesConcurrentStatefulC handler n π F bound` — for every adversary `A`
  there is a simulator `Sim` with `DistCITreeN` bound `bound A`.
* `UCEmulatesConcurrentStatefulCSim handler n π F sim bound` — the same with the
  simulator given by the map `sim` of the adversary.
* `UCEmulatesConcurrentC handler n π F bound` — the same for protocols carrying
  no state, over `ITreeN n E (out ⊕ leak)`.
* `UCEmulatesConcurrentCSim handler n π F sim bound` — the state-free form with
  the simulator given by the map `sim` of the adversary.

## Main results

* `DistCITreeN_const_iff` — a constant bound is the numeric bound
  `sdistITreeN n E handler f g ≤ ε`.
* `DistCITreeN.refl`, `.symm`, `.triangle`, `.mono`, `.comp_right`, `.mapSum`
  — the pseudometric laws, right post-processing and parallel composition on
  `Sum`, inherited from `DistC`.
* `DistC_of_isPure_core`, `DistCITreeN_of_isPure_core` — two heap-independent
  cores in a common context `pre; core; k` are bounded, at every environment
  `Z`, by a game bound on the cores at the distinguisher
  `Env.coreReduction pre k Z` built from `Z`.
* `UCEmulatesConcurrentStatefulC_const_iff` — a constant bound is
  `UCEmulatesConcurrentStateful handler n ε π F`.
* `UCEmulatesConcurrentStatefulC_refl`, `UCEmulatesConcurrentStatefulC_trans`,
  `UCEmulatesConcurrentStatefulCSim_trans` — reflexivity and transitivity, the
  second bound of the `Sim` form evaluated at the simulator of the first.
* `UCEmulatesConcurrentStatefulCSim_of_DistCITreeN` — same interface, the
  adversary as simulator, the bound running the adversary inside the
  environment's distinguisher.
* `UCEmulatesConcurrentC_const_iff` — a constant bound of the state-free form is
  `UCEmulatesConcurrent handler n ε π F`.
* `UCEmulatesConcurrentC_iff_exists_sim`, `UCEmulatesConcurrentCSim.toC`,
  `UCEmulatesConcurrentC.mono`, `UCEmulatesConcurrentC_refl`,
  `UCEmulatesConcurrentCSim_of_DistCITreeN`,
  `UCEmulatesConcurrentC_of_DistCITreeN` — the state-free counterparts.
* `UCEmulatesConcurrentCSim_trans`, `UCEmulatesConcurrentC_trans_ofSim`,
  `UCEmulatesConcurrentC_trans` — transitivity of the state-free form: with both
  simulators named, with the first named, and with the second bound independent
  of the adversary.

## Simulator quantifier

`UCEmulatesConcurrentStatefulC` keeps the `∀ A ∃ Sim` shape of
`UCEmulatesConcurrentStateful`. Transitivity in that shape cannot name the
intermediate simulator, so its bound is charged the sup of the second bound
over intermediate adversaries, or the second bound is required to be
adversary-independent. `UCEmulatesConcurrentStatefulCSim` records the simulator
as a map and admits the general transitivity `b₁ A Z + b₂ (sim₁ A) Z`;
`UCEmulatesConcurrentStatefulC_iff_exists_sim` relates the two.
-/

namespace UCMonad.StateTITreeNCompose

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCConcrete
open UCMonad.ITreeNUC UCMonad.StateTITreeN
open scoped ENNReal

/-! ## Concrete distance on `ITreeN` -/

/-- Concrete distance between Kleisli morphisms into `ITreeN n E`: every
    environment `Z` distinguishes the flattenings of `f` and `g` with gap at
    most `bound Z`. -/
def DistCITreeN {α β : Type} (n : Nat) (E : EventSig)
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (f g : α → ITreeN n E β) (bound : Env α β → ℝ≥0∞) : Prop :=
  DistC (fun a => ITreeN.flattenAll handler n (f a))
    (fun a => ITreeN.flattenAll handler n (g a)) bound

/-- `DistCITreeN` is `DistC` at the flattened morphisms. -/
theorem distCITreeN_iff_distC {α β : Type} {n : Nat} {E : EventSig}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)}
    {f g : α → ITreeN n E β} {bound : Env α β → ℝ≥0∞} :
    DistCITreeN n E handler f g bound ↔
      DistC (fun a => ITreeN.flattenAll handler n (f a))
        (fun a => ITreeN.flattenAll handler n (g a)) bound :=
  Iff.rfl

/-- A constant concrete bound is the numeric bound `sdistITreeN f g ≤ ε`. -/
theorem DistCITreeN_const_iff {α β : Type} {n : Nat} {E : EventSig}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)}
    {f g : α → ITreeN n E β} {ε : ℝ≥0∞} :
    DistCITreeN n E handler f g (fun _ => ε) ↔ sdistITreeN n E handler f g ≤ ε :=
  DistC_const_iff

/-- Every morphism has concrete distance `0` from itself. -/
theorem DistCITreeN.refl {α β : Type} {n : Nat} {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) (f : α → ITreeN n E β) :
    DistCITreeN n E handler f f (fun _ => 0) :=
  DistC.refl _

/-- Symmetry. -/
theorem DistCITreeN.symm {α β : Type} {n : Nat} {E : EventSig}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)}
    {f g : α → ITreeN n E β} {b : Env α β → ℝ≥0∞}
    (h : DistCITreeN n E handler f g b) : DistCITreeN n E handler g f b :=
  DistC.symm h

/-- Game hop: concrete bounds add pointwise. -/
theorem DistCITreeN.triangle {α β : Type} {n : Nat} {E : EventSig}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)}
    {f g k : α → ITreeN n E β} {b₁ b₂ : Env α β → ℝ≥0∞}
    (h₁ : DistCITreeN n E handler f g b₁) (h₂ : DistCITreeN n E handler g k b₂) :
    DistCITreeN n E handler f k (fun Z => b₁ Z + b₂ Z) :=
  DistC.triangle h₁ h₂

/-- Monotonicity in the bound. -/
theorem DistCITreeN.mono {α β : Type} {n : Nat} {E : EventSig}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)}
    {f g : α → ITreeN n E β} {b₁ b₂ : Env α β → ℝ≥0∞}
    (h : DistCITreeN n E handler f g b₁) (hle : ∀ Z, b₁ Z ≤ b₂ Z) :
    DistCITreeN n E handler f g b₂ :=
  DistC.mono h hle

/-- Right post-processing: running `k` after both morphisms is bounded by the
    bound of the environment that runs the flattening of `k` inside its
    distinguisher. -/
theorem DistCITreeN.comp_right {α β γ : Type} (n : Nat) (E : EventSig)
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    {f g : α → ITreeN n E β} {b : Env α β → ℝ≥0∞}
    (k : β → ITreeN n E γ) (h : DistCITreeN n E handler f g b) :
    DistCITreeN n E handler
      (fun a => ITreeN.bind' handler n (f a) k)
      (fun a => ITreeN.bind' handler n (g a) k)
      (fun Z => b (Env.postcomp (fun x => ITreeN.flattenAll handler n (k x)) Z)) := by
  show DistC _ _ _
  simp only [flattenAll_bind]
  exact DistC.comp_right (fun x => ITreeN.flattenAll handler n (k x)) h

/-- Parallel composition on `Sum`: each input activates one component, so the
    bound is the component bound of the activated side. -/
theorem DistCITreeN.mapSum {α₁ α₂ β₁ β₂ : Type} (n : Nat) (E : EventSig)
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    {f₁ g₁ : α₁ → ITreeN n E β₁} {f₂ g₂ : α₂ → ITreeN n E β₂}
    {b₁ : Env α₁ β₁ → ℝ≥0∞} {b₂ : Env α₂ β₂ → ℝ≥0∞}
    (h₁ : DistCITreeN n E handler f₁ g₁ b₁) (h₂ : DistCITreeN n E handler f₂ g₂ b₂) :
    DistCITreeN n E handler (mapSumITreeN handler n f₁ f₂) (mapSumITreeN handler n g₁ g₂)
      (Env.sumCase b₁ b₂) := by
  have e : ∀ (f : α₁ → ITreeN n E β₁) (g : α₂ → ITreeN n E β₂),
      (fun x => ITreeN.flattenAll handler n (mapSumITreeN handler n f g x)) =
        CatCrypt.Crypto.mapSum (fun a => ITreeN.flattenAll handler n (f a))
          (fun c => ITreeN.flattenAll handler n (g c)) := by
    intro f g; funext x; rw [flattenAll_mapSumITreeN]; cases x <;> rfl
  show DistC _ _ _
  rw [e, e]
  exact DistC.mapSum h₁ h₂

/-! ## A heap-independent core in a common context -/

/-- The distinguisher that a game bound on a heap-independent core receives
    from an environment `Z` of the context `pre a; core; k a r`: it runs
    `pre` at the environment's input, then `k` on the core's output, then
    `Z.dist`, with the heap fixed to `Z.heap`. -/
noncomputable def Env.coreReduction {α β γ ρ : Type} (pre : α → SPComp ρ)
    (k : α → ρ → γ → SPComp β) (Z : Env α β) : γ → SPComp Bool :=
  fixHeap Z.heap (fun o => SPComp.bind (pre Z.input)
    (fun r => SPComp.bind (k Z.input r o) Z.dist))

/-- Concrete distance of two heap-independent cores placed in the common
    context `pre a; core; k a r`: the environment `Z` is charged the game bound
    at the distinguisher `Env.coreReduction pre k Z`. -/
theorem DistC_of_isPure_core {α β γ ρ : Type} (pre : α → SPComp ρ)
    {c₁ c₂ : SPComp γ} (k : α → ρ → γ → SPComp β) {gb : (γ → SPComp Bool) → ℝ≥0∞}
    (h₁ : SPComp.IsPure c₁) (h₂ : SPComp.IsPure c₂)
    (hAdv : ∀ D, AdvantageA c₁ c₂ D ≤ gb D) :
    DistC (fun a => SPComp.bind (pre a) (fun r => SPComp.bind c₁ (k a r)))
      (fun a => SPComp.bind (pre a) (fun r => SPComp.bind c₂ (k a r)))
      (fun Z => gb (Env.coreReduction pre k Z)) := by
  intro Z
  have hc := DistC_of_isPure_advantageA (f := fun _ : Unit => c₁) (g := fun _ : Unit => c₂)
    (gb := fun _ D => gb D) (fun _ => h₁) (fun _ => h₂) (fun _ D => hAdv D)
    ⟨(), Z.heap, fun o => SPComp.bind (pre Z.input)
      (fun r => SPComp.bind (k Z.input r o) Z.dist)⟩
  have e : ∀ c : SPComp γ, SPComp.IsPure c →
      SPComp.bind (SPComp.bind (pre Z.input) (fun r => SPComp.bind c (k Z.input r))) Z.dist =
        SPComp.bind c (fun o => SPComp.bind (pre Z.input)
          (fun r => SPComp.bind (k Z.input r o) Z.dist)) := by
    intro c hc
    simp only [SPComp.bind_assoc]
    exact (SPComp.isPure_bind_comm_left c (pre Z.input)
      (fun o r => SPComp.bind (k Z.input r o) Z.dist) hc).symm
  simp only [Env.gap] at hc ⊢
  rw [e c₁ h₁, e c₂ h₂]
  exact hc

/-- `DistC_of_isPure_core` through `ITreeN.flattenAll`: when the flattenings of
    `f` and `g` are two heap-independent cores in the common context
    `pre a; core; k a r`, the environment `Z` is charged the game bound at
    `Env.coreReduction pre k Z`. -/
theorem DistCITreeN_of_isPure_core {α β γ ρ : Type} (n : Nat) (E : EventSig)
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) {f g : α → ITreeN n E β}
    (pre : α → SPComp ρ) {c₁ c₂ : SPComp γ} (k : α → ρ → γ → SPComp β)
    {gb : (γ → SPComp Bool) → ℝ≥0∞}
    (hf : ∀ a, ITreeN.flattenAll handler n (f a) =
      SPComp.bind (pre a) (fun r => SPComp.bind c₁ (k a r)))
    (hg : ∀ a, ITreeN.flattenAll handler n (g a) =
      SPComp.bind (pre a) (fun r => SPComp.bind c₂ (k a r)))
    (h₁ : SPComp.IsPure c₁) (h₂ : SPComp.IsPure c₂)
    (hAdv : ∀ D, AdvantageA c₁ c₂ D ≤ gb D) :
    DistCITreeN n E handler f g (fun Z => gb (Env.coreReduction pre k Z)) := by
  show DistC _ _ _
  simp only [hf, hg]
  exact DistC_of_isPure_core pre k h₁ h₂ hAdv

/-! ## Concrete concurrent UC emulation for stateful protocols -/

/-- Concrete UC emulation over bounded `ITreeN` runs for stateful
    protocols (visible events answered by the fixed `handler` in both worlds,
    adversary applied to the final result): for every adversary `A` there is a
    simulator `Sim` such that every environment distinguishes the real run of `π` with `A` from the ideal
    run of `F` with `Sim` with gap at most `bound A Z`.

    The adversary receives `(out ⊕ leak) × S` and the simulator
    `(out ⊕ view) × S`, as in `UCEmulatesConcurrentStateful`; the environment
    supplies the honest input, the initial state, the initial heap and the
    final distinguisher on the adversary's Boolean output. -/
def UCEmulatesConcurrentStatefulC {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (n : Nat) {hon S out leak view : Type}
    (π : hon → StatefulITreeN S n E (out ⊕ leak))
    (F : hon → StatefulITreeN S n E (out ⊕ view))
    (bound : (((out ⊕ leak) × S) → ITreeN n E Bool) →
      Env (hon × S) Bool → ℝ≥0∞) : Prop :=
  ∀ A : ((out ⊕ leak) × S) → ITreeN n E Bool,
    ∃ Sim : ((out ⊕ view) × S) → ITreeN n E Bool,
      DistCITreeN n E handler
        (fun ps : hon × S => ITreeN.bind' handler n (π ps.1 ps.2) A)
        (fun ps : hon × S => ITreeN.bind' handler n (F ps.1 ps.2) Sim) (bound A)

/-- Concrete concurrent stateful UC emulation with the simulator given by the
    map `sim` of the adversary. -/
def UCEmulatesConcurrentStatefulCSim {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (n : Nat) {hon S out leak view : Type}
    (π : hon → StatefulITreeN S n E (out ⊕ leak))
    (F : hon → StatefulITreeN S n E (out ⊕ view))
    (sim : (((out ⊕ leak) × S) → ITreeN n E Bool) →
      (((out ⊕ view) × S) → ITreeN n E Bool))
    (bound : (((out ⊕ leak) × S) → ITreeN n E Bool) →
      Env (hon × S) Bool → ℝ≥0∞) : Prop :=
  ∀ A : ((out ⊕ leak) × S) → ITreeN n E Bool,
    DistCITreeN n E handler
      (fun ps : hon × S => ITreeN.bind' handler n (π ps.1 ps.2) A)
      (fun ps : hon × S => ITreeN.bind' handler n (F ps.1 ps.2) (sim A)) (bound A)

/-- The `∀ A ∃ Sim` form is the `Sim`-map form with the map existentially
    quantified. -/
theorem UCEmulatesConcurrentStatefulC_iff_exists_sim {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (n : Nat) {hon S out leak view : Type}
    (π : hon → StatefulITreeN S n E (out ⊕ leak))
    (F : hon → StatefulITreeN S n E (out ⊕ view))
    (bound : (((out ⊕ leak) × S) → ITreeN n E Bool) →
      Env (hon × S) Bool → ℝ≥0∞) :
    UCEmulatesConcurrentStatefulC handler n π F bound ↔
      ∃ sim, UCEmulatesConcurrentStatefulCSim handler n π F sim bound := by
  constructor
  · intro h
    exact ⟨fun A => (h A).choose, fun A => (h A).choose_spec⟩
  · rintro ⟨sim, h⟩ A
    exact ⟨sim A, h A⟩

/-- A `Sim`-map bound is a bound in the `∀ A ∃ Sim` form. -/
theorem UCEmulatesConcurrentStatefulCSim.toC {E : EventSig}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)}
    {n : Nat} {hon S out leak view : Type}
    {π : hon → StatefulITreeN S n E (out ⊕ leak)}
    {F : hon → StatefulITreeN S n E (out ⊕ view)}
    {sim : (((out ⊕ leak) × S) → ITreeN n E Bool) →
      (((out ⊕ view) × S) → ITreeN n E Bool)}
    {bound : (((out ⊕ leak) × S) → ITreeN n E Bool) →
      Env (hon × S) Bool → ℝ≥0∞}
    (h : UCEmulatesConcurrentStatefulCSim handler n π F sim bound) :
    UCEmulatesConcurrentStatefulC handler n π F bound :=
  fun A => ⟨sim A, h A⟩

/-- A constant concrete bound is the numeric notion
    `UCEmulatesConcurrentStateful handler n ε π F`. -/
theorem UCEmulatesConcurrentStatefulC_const_iff {E : EventSig}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)}
    {n : Nat} {hon S out leak view : Type} {ε : ℝ≥0∞}
    {π : hon → StatefulITreeN S n E (out ⊕ leak)}
    {F : hon → StatefulITreeN S n E (out ⊕ view)} :
    UCEmulatesConcurrentStatefulC handler n π F (fun _ _ => ε) ↔
      UCEmulatesConcurrentStateful handler n ε π F := by
  constructor
  · intro h A
    obtain ⟨Sim, hSim⟩ := h A
    exact ⟨Sim, DistCITreeN_const_iff.mp hSim⟩
  · intro h A
    obtain ⟨Sim, hSim⟩ := h A
    exact ⟨Sim, DistCITreeN_const_iff.mpr hSim⟩

/-- Same interface (composition plumbing): a concrete distance between `π`
    and `F` gives concrete concurrent UC emulation with the adversary as
    simulator; the bound runs the flattened adversary inside the environment's
    distinguisher. -/
theorem UCEmulatesConcurrentStatefulCSim_of_DistCITreeN {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (n : Nat) {hon S out leak : Type}
    {π F : hon → StatefulITreeN S n E (out ⊕ leak)}
    {b : Env (hon × S) ((out ⊕ leak) × S) → ℝ≥0∞}
    (h : DistCITreeN n E handler
      (fun ps : hon × S => π ps.1 ps.2)
      (fun ps : hon × S => F ps.1 ps.2) b) :
    UCEmulatesConcurrentStatefulCSim handler n π F id
      (fun A Z => b (Env.postcomp (fun x => ITreeN.flattenAll handler n (A x)) Z)) :=
  fun A => DistCITreeN.comp_right n E handler A h

/-- Reflexivity: any stateful protocol concretely UC-emulates itself with
    bound `0`. -/
theorem UCEmulatesConcurrentStatefulC_refl {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (n : Nat) {hon S out leak : Type}
    (π : hon → StatefulITreeN S n E (out ⊕ leak)) :
    UCEmulatesConcurrentStatefulC handler n π π (fun _ _ => 0) :=
  fun A => ⟨A, DistCITreeN.refl handler _⟩

/-- Transitivity in the `Sim`-map form: the second bound is evaluated at the
    simulator the first produces. -/
theorem UCEmulatesConcurrentStatefulCSim_trans {E : EventSig}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)}
    {n : Nat} {hon S out leak₁ leak₂ view₂ : Type}
    {π : hon → StatefulITreeN S n E (out ⊕ leak₁)}
    {Q : hon → StatefulITreeN S n E (out ⊕ leak₂)}
    {F : hon → StatefulITreeN S n E (out ⊕ view₂)}
    {sim₁ : (((out ⊕ leak₁) × S) → ITreeN n E Bool) →
      (((out ⊕ leak₂) × S) → ITreeN n E Bool)}
    {sim₂ : (((out ⊕ leak₂) × S) → ITreeN n E Bool) →
      (((out ⊕ view₂) × S) → ITreeN n E Bool)}
    {b₁ : (((out ⊕ leak₁) × S) → ITreeN n E Bool) → Env (hon × S) Bool → ℝ≥0∞}
    {b₂ : (((out ⊕ leak₂) × S) → ITreeN n E Bool) → Env (hon × S) Bool → ℝ≥0∞}
    (h₁ : UCEmulatesConcurrentStatefulCSim handler n π Q sim₁ b₁)
    (h₂ : UCEmulatesConcurrentStatefulCSim handler n Q F sim₂ b₂) :
    UCEmulatesConcurrentStatefulCSim handler n π F (fun A => sim₂ (sim₁ A))
      (fun A Z => b₁ A Z + b₂ (sim₁ A) Z) :=
  fun A => DistCITreeN.triangle (h₁ A) (h₂ (sim₁ A))

/-- Transitivity in the `∀ A ∃ Sim` form, with the second bound independent of
    the adversary. -/
theorem UCEmulatesConcurrentStatefulC_trans {E : EventSig}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)}
    {n : Nat} {hon S out leak₁ leak₂ view₂ : Type}
    {π : hon → StatefulITreeN S n E (out ⊕ leak₁)}
    {Q : hon → StatefulITreeN S n E (out ⊕ leak₂)}
    {F : hon → StatefulITreeN S n E (out ⊕ view₂)}
    {b₁ : (((out ⊕ leak₁) × S) → ITreeN n E Bool) → Env (hon × S) Bool → ℝ≥0∞}
    {b₂ : Env (hon × S) Bool → ℝ≥0∞}
    (h₁ : UCEmulatesConcurrentStatefulC handler n π Q b₁)
    (h₂ : UCEmulatesConcurrentStatefulC handler n Q F (fun _ Z => b₂ Z)) :
    UCEmulatesConcurrentStatefulC handler n π F (fun A Z => b₁ A Z + b₂ Z) := by
  intro A
  obtain ⟨S₁, hS₁⟩ := h₁ A
  obtain ⟨S₂, hS₂⟩ := h₂ S₁
  exact ⟨S₂, DistCITreeN.triangle hS₁ hS₂⟩

/-- Transitivity in the `∀ A ∃ Sim` form for an adversary-dependent second
    bound: the intermediate simulator is not nameable, so the second bound is
    charged at its supremum over intermediate adversaries. -/
theorem UCEmulatesConcurrentStatefulC_trans_iSup {E : EventSig}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)}
    {n : Nat} {hon S out leak₁ leak₂ view₂ : Type}
    {π : hon → StatefulITreeN S n E (out ⊕ leak₁)}
    {Q : hon → StatefulITreeN S n E (out ⊕ leak₂)}
    {F : hon → StatefulITreeN S n E (out ⊕ view₂)}
    {b₁ : (((out ⊕ leak₁) × S) → ITreeN n E Bool) → Env (hon × S) Bool → ℝ≥0∞}
    {b₂ : (((out ⊕ leak₂) × S) → ITreeN n E Bool) → Env (hon × S) Bool → ℝ≥0∞}
    (h₁ : UCEmulatesConcurrentStatefulC handler n π Q b₁)
    (h₂ : UCEmulatesConcurrentStatefulC handler n Q F b₂) :
    UCEmulatesConcurrentStatefulC handler n π F
      (fun A Z => b₁ A Z + ⨆ B, b₂ B Z) := by
  intro A
  obtain ⟨S₁, hS₁⟩ := h₁ A
  obtain ⟨S₂, hS₂⟩ := h₂ S₁
  exact ⟨S₂, DistCITreeN.mono (DistCITreeN.triangle hS₁ hS₂)
    (fun Z => add_le_add le_rfl (le_iSup (fun B => b₂ B Z) S₁))⟩

/-! ## Concrete concurrent UC emulation -/

/-- Concrete UC emulation over bounded `ITreeN` runs (visible events answered by
    the fixed `handler` in both worlds, adversary applied to the final result):
    for every
    adversary `A` there is a simulator `S` such that every environment
    distinguishes the real run of `π` with `A` from the ideal run of `F` with
    `S` with gap at most `bound A Z`.

    The adversary receives `out ⊕ leak` and the simulator `out ⊕ view`, as in
    `UCEmulatesConcurrent`; the environment supplies the honest input, the
    initial heap and the final distinguisher on the adversary's Boolean
    output. -/
def UCEmulatesConcurrentC {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (n : Nat) {hon out leak view : Type}
    (π : hon → ITreeN n E (out ⊕ leak))
    (F : hon → ITreeN n E (out ⊕ view))
    (bound : ((out ⊕ leak) → ITreeN n E Bool) → Env hon Bool → ℝ≥0∞) : Prop :=
  ∀ A : (out ⊕ leak) → ITreeN n E Bool,
    ∃ S : (out ⊕ view) → ITreeN n E Bool,
      DistCITreeN n E handler
        (fun a => ITreeN.bind' handler n (π a) A)
        (fun a => ITreeN.bind' handler n (F a) S) (bound A)

/-- Concrete concurrent UC emulation with the simulator given by the map `sim`
    of the adversary. -/
def UCEmulatesConcurrentCSim {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (n : Nat) {hon out leak view : Type}
    (π : hon → ITreeN n E (out ⊕ leak))
    (F : hon → ITreeN n E (out ⊕ view))
    (sim : ((out ⊕ leak) → ITreeN n E Bool) → ((out ⊕ view) → ITreeN n E Bool))
    (bound : ((out ⊕ leak) → ITreeN n E Bool) → Env hon Bool → ℝ≥0∞) : Prop :=
  ∀ A : (out ⊕ leak) → ITreeN n E Bool,
    DistCITreeN n E handler
      (fun a => ITreeN.bind' handler n (π a) A)
      (fun a => ITreeN.bind' handler n (F a) (sim A)) (bound A)

/-- The `∀ A ∃ S` form is the `sim`-map form with the map existentially
    quantified. -/
theorem UCEmulatesConcurrentC_iff_exists_sim {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (n : Nat) {hon out leak view : Type}
    (π : hon → ITreeN n E (out ⊕ leak))
    (F : hon → ITreeN n E (out ⊕ view))
    (bound : ((out ⊕ leak) → ITreeN n E Bool) → Env hon Bool → ℝ≥0∞) :
    UCEmulatesConcurrentC handler n π F bound ↔
      ∃ sim, UCEmulatesConcurrentCSim handler n π F sim bound := by
  constructor
  · intro h
    exact ⟨fun A => (h A).choose, fun A => (h A).choose_spec⟩
  · rintro ⟨sim, h⟩ A
    exact ⟨sim A, h A⟩

/-- A `sim`-map bound is a bound in the `∀ A ∃ S` form. -/
theorem UCEmulatesConcurrentCSim.toC {E : EventSig}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)}
    {n : Nat} {hon out leak view : Type}
    {π : hon → ITreeN n E (out ⊕ leak)}
    {F : hon → ITreeN n E (out ⊕ view)}
    {sim : ((out ⊕ leak) → ITreeN n E Bool) → ((out ⊕ view) → ITreeN n E Bool)}
    {bound : ((out ⊕ leak) → ITreeN n E Bool) → Env hon Bool → ℝ≥0∞}
    (h : UCEmulatesConcurrentCSim handler n π F sim bound) :
    UCEmulatesConcurrentC handler n π F bound :=
  fun A => ⟨sim A, h A⟩

/-- A constant concrete bound is the numeric notion
    `UCEmulatesConcurrent handler n ε π F`. -/
theorem UCEmulatesConcurrentC_const_iff {E : EventSig}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)}
    {n : Nat} {hon out leak view : Type} {ε : ℝ≥0∞}
    {π : hon → ITreeN n E (out ⊕ leak)}
    {F : hon → ITreeN n E (out ⊕ view)} :
    UCEmulatesConcurrentC handler n π F (fun _ _ => ε) ↔
      UCEmulatesConcurrent handler n ε π F := by
  constructor
  · intro h A
    obtain ⟨S, hS⟩ := h A
    exact ⟨S, DistCITreeN_const_iff.mp hS⟩
  · intro h A
    obtain ⟨S, hS⟩ := h A
    exact ⟨S, DistCITreeN_const_iff.mpr hS⟩

/-- Monotonicity in the bound. -/
theorem UCEmulatesConcurrentC.mono {E : EventSig}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)}
    {n : Nat} {hon out leak view : Type}
    {π : hon → ITreeN n E (out ⊕ leak)}
    {F : hon → ITreeN n E (out ⊕ view)}
    {b₁ b₂ : ((out ⊕ leak) → ITreeN n E Bool) → Env hon Bool → ℝ≥0∞}
    (h : UCEmulatesConcurrentC handler n π F b₁)
    (hle : ∀ A Z, b₁ A Z ≤ b₂ A Z) :
    UCEmulatesConcurrentC handler n π F b₂ := by
  intro A
  obtain ⟨S, hS⟩ := h A
  exact ⟨S, DistCITreeN.mono hS (hle A)⟩

/-- Same interface (composition plumbing): a concrete distance between `π`
    and `F` gives concrete concurrent UC emulation with the adversary as
    simulator; the bound runs the flattened adversary inside the environment's
    distinguisher. -/
theorem UCEmulatesConcurrentCSim_of_DistCITreeN {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (n : Nat) {hon out leak : Type}
    {π F : hon → ITreeN n E (out ⊕ leak)}
    {b : Env hon (out ⊕ leak) → ℝ≥0∞}
    (h : DistCITreeN n E handler π F b) :
    UCEmulatesConcurrentCSim handler n π F id
      (fun A Z => b (Env.postcomp (fun x => ITreeN.flattenAll handler n (A x)) Z)) :=
  fun A => DistCITreeN.comp_right n E handler A h

/-- Same interface (composition plumbing) in the `∀ A ∃ S` form. -/
theorem UCEmulatesConcurrentC_of_DistCITreeN {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (n : Nat) {hon out leak : Type}
    {π F : hon → ITreeN n E (out ⊕ leak)}
    {b : Env hon (out ⊕ leak) → ℝ≥0∞}
    (h : DistCITreeN n E handler π F b) :
    UCEmulatesConcurrentC handler n π F
      (fun A Z => b (Env.postcomp (fun x => ITreeN.flattenAll handler n (A x)) Z)) :=
  (UCEmulatesConcurrentCSim_of_DistCITreeN handler n h).toC

/-- Reflexivity: any protocol concretely UC-emulates itself with bound `0`. -/
theorem UCEmulatesConcurrentC_refl {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (n : Nat) {hon out leak : Type}
    (π : hon → ITreeN n E (out ⊕ leak)) :
    UCEmulatesConcurrentC handler n π π (fun _ _ => 0) :=
  fun A => ⟨A, DistCITreeN.refl handler _⟩

/-- Transitivity in the `sim`-map form: the second bound is evaluated at the
    simulator the first produces. -/
theorem UCEmulatesConcurrentCSim_trans {E : EventSig}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)}
    {n : Nat} {hon out leak₁ leak₂ view₂ : Type}
    {π : hon → ITreeN n E (out ⊕ leak₁)}
    {Q : hon → ITreeN n E (out ⊕ leak₂)}
    {F : hon → ITreeN n E (out ⊕ view₂)}
    {sim₁ : ((out ⊕ leak₁) → ITreeN n E Bool) → ((out ⊕ leak₂) → ITreeN n E Bool)}
    {sim₂ : ((out ⊕ leak₂) → ITreeN n E Bool) → ((out ⊕ view₂) → ITreeN n E Bool)}
    {b₁ : ((out ⊕ leak₁) → ITreeN n E Bool) → Env hon Bool → ℝ≥0∞}
    {b₂ : ((out ⊕ leak₂) → ITreeN n E Bool) → Env hon Bool → ℝ≥0∞}
    (h₁ : UCEmulatesConcurrentCSim handler n π Q sim₁ b₁)
    (h₂ : UCEmulatesConcurrentCSim handler n Q F sim₂ b₂) :
    UCEmulatesConcurrentCSim handler n π F (fun A => sim₂ (sim₁ A))
      (fun A Z => b₁ A Z + b₂ (sim₁ A) Z) :=
  fun A => DistCITreeN.triangle (h₁ A) (h₂ (sim₁ A))

/-- Transitivity with the first step in the `sim`-map form: the second bound is
    evaluated at the simulator of the first step, so it may depend on the
    adversary. -/
theorem UCEmulatesConcurrentC_trans_ofSim {E : EventSig}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)}
    {n : Nat} {hon out leak₁ leak₂ view₂ : Type}
    {π : hon → ITreeN n E (out ⊕ leak₁)}
    {Q : hon → ITreeN n E (out ⊕ leak₂)}
    {F : hon → ITreeN n E (out ⊕ view₂)}
    {sim₁ : ((out ⊕ leak₁) → ITreeN n E Bool) → ((out ⊕ leak₂) → ITreeN n E Bool)}
    {b₁ : ((out ⊕ leak₁) → ITreeN n E Bool) → Env hon Bool → ℝ≥0∞}
    {b₂ : ((out ⊕ leak₂) → ITreeN n E Bool) → Env hon Bool → ℝ≥0∞}
    (h₁ : UCEmulatesConcurrentCSim handler n π Q sim₁ b₁)
    (h₂ : UCEmulatesConcurrentC handler n Q F b₂) :
    UCEmulatesConcurrentC handler n π F (fun A Z => b₁ A Z + b₂ (sim₁ A) Z) := by
  intro A
  obtain ⟨S₂, hS₂⟩ := h₂ (sim₁ A)
  exact ⟨S₂, DistCITreeN.triangle (h₁ A) hS₂⟩

/-- Transitivity in the `∀ A ∃ S` form, with the second bound independent of
    the adversary. -/
theorem UCEmulatesConcurrentC_trans {E : EventSig}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)}
    {n : Nat} {hon out leak₁ leak₂ view₂ : Type}
    {π : hon → ITreeN n E (out ⊕ leak₁)}
    {Q : hon → ITreeN n E (out ⊕ leak₂)}
    {F : hon → ITreeN n E (out ⊕ view₂)}
    {b₁ : ((out ⊕ leak₁) → ITreeN n E Bool) → Env hon Bool → ℝ≥0∞}
    {b₂ : Env hon Bool → ℝ≥0∞}
    (h₁ : UCEmulatesConcurrentC handler n π Q b₁)
    (h₂ : UCEmulatesConcurrentC handler n Q F (fun _ Z => b₂ Z)) :
    UCEmulatesConcurrentC handler n π F (fun A Z => b₁ A Z + b₂ Z) := by
  intro A
  obtain ⟨S₁, hS₁⟩ := h₁ A
  obtain ⟨S₂, hS₂⟩ := h₂ S₁
  exact ⟨S₂, DistCITreeN.triangle hS₁ hS₂⟩

end UCMonad.StateTITreeNCompose
