/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCMonad.ITreeGeneric
public import CatCryptCore.Crypto.UCMonad.StateTMorphism

/-!
# Concurrent UC emulation over bounded interaction trees over a monad with a distance

`UCEmulatesConcurrentStatefulG` is concurrent UC emulation for stateful protocols written as
bounded interaction trees `ITreeGN M n E` over a monad `M` with a Kleisli distance
(`UCMonadMetric`). The events are answered by one handler in `M`, and the distance is the
flattening distance `sdistITreeGN`.

## Main results

* `UCEmulatesConcurrentStatefulG_of_sdistITreeGN`: a distance bound at one leak interface
  gives emulation.
* `UCEmulatesConcurrentStatefulG_refl`, `UCEmulatesConcurrentStatefulG_trans`: reflexivity
  at distance `0` and transitivity with the sum of the distances.
* `UCEmulatesConcurrentStatefulG_mono`: monotonicity in the distance.
* `UCEmulatesConcurrentStatefulG_multisession`: sessions indexed by the input, at the
  distance of one session.
* `sdistITreeGN_bind`, `sdistITreeGN_stateful_seq`, `UCEmulatesConcurrentStatefulG_seq`:
  sequential composition with the sum of the distances.
-/

@[expose] public section

namespace UCMonad.ITreeGNUC

open UCMonad
open UCMonad.ITreeNUC (EventSig)
open CatCrypt.Core CatCrypt.Crypto
open scoped ENNReal

variable {M : Type → Type} [UCMonadMetric M] {E : EventSig}

/-! ## Definition -/

/-- UC emulation over bounded interaction trees over `M` for stateful protocols: the events
are answered by one handler in `M` in both worlds, and the adversary and the simulator are
applied to the result of the run and the final state. -/
noncomputable def UCEmulatesConcurrentStatefulG (handler : ∀ e : E.Event, M (E.Resp e))
    (n : Nat) (ε : ℝ≥0∞) {hon S out leak view : Type}
    (π : hon → S → ITreeGN M n E ((out ⊕ leak) × S))
    (F : hon → S → ITreeGN M n E ((out ⊕ view) × S)) : Prop :=
  ∀ A : ((out ⊕ leak) × S) → ITreeGN M n E Bool,
  ∃ Sim : ((out ⊕ view) × S) → ITreeGN M n E Bool,
    sdistITreeGN n E handler
      (fun (ps : hon × S) => ITreeGN.bind' handler n (π ps.1 ps.2) A)
      (fun (ps : hon × S) => ITreeGN.bind' handler n (F ps.1 ps.2) Sim) ≤ ε

/-! ## Structural properties -/

/-- A distance bound at one leak interface gives emulation, with the adversary as
simulator. -/
theorem UCEmulatesConcurrentStatefulG_of_sdistITreeGN
    (handler : ∀ e : E.Event, M (E.Resp e)) (n : Nat)
    {hon S out leak : Type} {ε : ℝ≥0∞} {π F : hon → S → ITreeGN M n E ((out ⊕ leak) × S)}
    (h : sdistITreeGN n E handler (fun (ps : hon × S) => π ps.1 ps.2)
      (fun (ps : hon × S) => F ps.1 ps.2) ≤ ε) :
    UCEmulatesConcurrentStatefulG handler n ε π F :=
  fun A => ⟨A, le_trans (sdistITreeGN_comp_right n E handler _ _ A) h⟩

/-- Reflexivity at distance `0`. -/
theorem UCEmulatesConcurrentStatefulG_refl (handler : ∀ e : E.Event, M (E.Resp e)) (n : Nat)
    {hon S out leak : Type} (π : hon → S → ITreeGN M n E ((out ⊕ leak) × S)) :
    UCEmulatesConcurrentStatefulG handler n 0 π π :=
  fun A => ⟨A, le_of_eq (sdistITreeGN_self n E handler _)⟩

/-- Transitivity with the sum of the distances. -/
theorem UCEmulatesConcurrentStatefulG_trans (handler : ∀ e : E.Event, M (E.Resp e)) (n : Nat)
    {hon S out leak₁ leak₂ view₂ : Type}
    {π : hon → S → ITreeGN M n E ((out ⊕ leak₁) × S)}
    {Q : hon → S → ITreeGN M n E ((out ⊕ leak₂) × S)}
    {F : hon → S → ITreeGN M n E ((out ⊕ view₂) × S)} {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : UCEmulatesConcurrentStatefulG handler n ε₁ π Q)
    (h₂ : UCEmulatesConcurrentStatefulG handler n ε₂ Q F) :
    UCEmulatesConcurrentStatefulG handler n (ε₁ + ε₂) π F := by
  intro A
  obtain ⟨S₁, hS₁⟩ := h₁ A
  obtain ⟨S₂, hS₂⟩ := h₂ S₁
  exact ⟨S₂, le_trans (sdistITreeGN_triangle n E handler _ _ _) (add_le_add hS₁ hS₂)⟩

/-- Monotonicity in the distance. -/
theorem UCEmulatesConcurrentStatefulG_mono {handler : ∀ e : E.Event, M (E.Resp e)} {n : Nat}
    {hon S out leak view : Type} {π : hon → S → ITreeGN M n E ((out ⊕ leak) × S)}
    {F : hon → S → ITreeGN M n E ((out ⊕ view) × S)} {ε ε' : ℝ≥0∞}
    (h : UCEmulatesConcurrentStatefulG handler n ε π F) (hε : ε ≤ ε') :
    UCEmulatesConcurrentStatefulG handler n ε' π F :=
  fun A => (h A).imp fun _ hS => le_trans hS hε

/-! ## Multi-session -/

/-- The distance of two maps that read only the second component of their input is at most
their distance at the first component `Unit`. -/
theorem sdistITreeGN_project_snd_unit {α β γ : Type}
    (handler : ∀ e : E.Event, M (E.Resp e)) (n : Nat) (f g : β → ITreeGN M n E γ) :
    sdistITreeGN n E handler (fun (ps : α × β) => f ps.2) (fun (ps : α × β) => g ps.2) ≤
      sdistITreeGN n E handler (fun (ps : Unit × β) => f ps.2)
        (fun (ps : Unit × β) => g ps.2) :=
  ucSdist_precomp_le (T := M)
    (fun (ps : Unit × β) => ITreeGN.flattenAll handler n (f ps.2))
    (fun (ps : Unit × β) => ITreeGN.flattenAll handler n (g ps.2))
    (fun (ps : α × β) => ((), ps.2))

/-- Input-indexed multi-session: the stateful protocol whose input carries a session index
in `Fin k` emulates at the distance of one session. One session runs per execution. -/
theorem UCEmulatesConcurrentStatefulG_multisession (handler : ∀ e : E.Event, M (E.Resp e))
    (n : Nat) {S out leak view : Type} {ε : ℝ≥0∞}
    (π : S → ITreeGN M n E ((out ⊕ leak) × S)) (F : S → ITreeGN M n E ((out ⊕ view) × S))
    (h : UCEmulatesConcurrentStatefulG handler n ε (fun () => π) (fun () => F)) (k : Nat) :
    UCEmulatesConcurrentStatefulG handler n ε (fun (_ : Fin k) => π) (fun (_ : Fin k) => F) := by
  intro A
  obtain ⟨Sim, hSim⟩ := h A
  exact ⟨Sim, le_trans
    (sdistITreeGN_project_snd_unit handler n
      (fun s => ITreeGN.bind' handler n (π s) A)
      (fun s => ITreeGN.bind' handler n (F s) Sim))
    hSim⟩

/-! ## Sequential composition -/

/-- Sequential bind: the distance of two two-stage computations is at most the sum of the
distances of the stages. -/
theorem sdistITreeGN_bind {α β γ : Type} (handler : ∀ e : E.Event, M (E.Resp e)) (n : Nat)
    {ε₁ ε₂ : ℝ≥0∞} (π₁ F₁ : α → ITreeGN M n E β) (π₂ F₂ : β → ITreeGN M n E γ)
    (h₁ : sdistITreeGN n E handler π₁ F₁ ≤ ε₁)
    (h₂ : sdistITreeGN n E handler π₂ F₂ ≤ ε₂) :
    sdistITreeGN n E handler (fun a => ITreeGN.bind' handler n (π₁ a) π₂)
      (fun a => ITreeGN.bind' handler n (F₁ a) F₂) ≤ ε₁ + ε₂ :=
  sdistITreeGN_game_hop₂
    (le_trans (sdistITreeGN_comp_right n E handler π₁ F₁ π₂) h₁)
    (le_trans (sdistITreeGN_comp_left n E handler F₁ π₂ F₂) h₂)

/-- Sequential composition of two stateful protocols over one state type, with the sum of
the distances. -/
theorem sdistITreeGN_stateful_seq (handler : ∀ e : E.Event, M (E.Resp e)) (n : Nat)
    {hon S mid γ : Type} {ε₁ ε₂ : ℝ≥0∞}
    (π₁ F₁ : hon → S → ITreeGN M n E (mid × S)) (π₂ F₂ : mid → S → ITreeGN M n E (γ × S))
    (h₁ : sdistITreeGN n E handler (fun (ps : hon × S) => π₁ ps.1 ps.2)
      (fun (ps : hon × S) => F₁ ps.1 ps.2) ≤ ε₁)
    (h₂ : sdistITreeGN n E handler (fun (ps : mid × S) => π₂ ps.1 ps.2)
      (fun (ps : mid × S) => F₂ ps.1 ps.2) ≤ ε₂) :
    sdistITreeGN n E handler
      (fun (ps : hon × S) => ITreeGN.bind' handler n (π₁ ps.1 ps.2) fun p => π₂ p.1 p.2)
      (fun (ps : hon × S) => ITreeGN.bind' handler n (F₁ ps.1 ps.2) fun p => F₂ p.1 p.2) ≤
        ε₁ + ε₂ :=
  sdistITreeGN_bind handler n (fun (ps : hon × S) => π₁ ps.1 ps.2)
    (fun (ps : hon × S) => F₁ ps.1 ps.2) (fun (ps : mid × S) => π₂ ps.1 ps.2)
    (fun (ps : mid × S) => F₂ ps.1 ps.2) h₁ h₂

/-- Sequential composition at the level of emulation: two stateful stages over one state
type, each close to its ideal stage, compose with the sum of the distances. -/
theorem UCEmulatesConcurrentStatefulG_seq (handler : ∀ e : E.Event, M (E.Resp e)) (n : Nat)
    {hon S mid out leak : Type} {ε₁ ε₂ : ℝ≥0∞}
    (π₁ F₁ : hon → S → ITreeGN M n E (mid × S))
    (π₂ F₂ : mid → S → ITreeGN M n E ((out ⊕ leak) × S))
    (h₁ : sdistITreeGN n E handler (fun (ps : hon × S) => π₁ ps.1 ps.2)
      (fun (ps : hon × S) => F₁ ps.1 ps.2) ≤ ε₁)
    (h₂ : sdistITreeGN n E handler (fun (ps : mid × S) => π₂ ps.1 ps.2)
      (fun (ps : mid × S) => F₂ ps.1 ps.2) ≤ ε₂) :
    UCEmulatesConcurrentStatefulG handler n (ε₁ + ε₂)
      (fun a s => ITreeGN.bind' handler n (π₁ a s) fun p => π₂ p.1 p.2)
      (fun a s => ITreeGN.bind' handler n (F₁ a s) fun p => F₂ p.1 p.2) :=
  UCEmulatesConcurrentStatefulG_of_sdistITreeGN handler n
    (sdistITreeGN_stateful_seq handler n π₁ F₁ π₂ F₂ h₁ h₂)

end UCMonad.ITreeGNUC
