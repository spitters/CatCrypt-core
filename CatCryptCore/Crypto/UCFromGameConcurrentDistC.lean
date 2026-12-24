/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCFromGameConcurrent
public import CatCryptCore.Crypto.UCMonad.ConcurrentDistC

/-!
# Per-environment concurrent UC routes

The concurrent siblings of the `GameDistCBound` route of `UCFromGameRoutes`,
over `DistCITreeN` rather than `DistC`.

`DistCITreeN n E handler π F b` bounds the gap of each environment separately,
so `b` is a function of the environment and the UC conclusion it supports is
`UCEmulatesConcurrent{,Stateful}CSim` at a bound indexed by the adversary and
the environment. The numeric conclusion classes of `UCFromGameConcurrent` fix a
single `ε`, so each route here pairs a premise class with its own conclusion
class, in the manner of `SDistDBound` and `QuantumDistBound`.

## Separate module

`DistCITreeN` lives in `UCMonad.ConcurrentDistC`, whose import closure is
charged to every module that imports it. Of the modules importing
`UCFromGameConcurrent`, only the CLC per-environment layer uses these routes, so
they are carried here rather than in that registry.

## Main results

* `ConcurrentDistCBound handler n π F b`: premise class carrying a
  `DistCITreeN` bound on a state-free protocol pair.
* `ConcurrentStatefulDistCBound handler n π F b`: the same for a stateful pair.
* `UCFromConcurrentDistC` / `UCFromConcurrentStatefulDistC`: the conclusion
  classes, each indexed by the raw bound `b` that its premise class carries.
* `ucFromConcurrentDistC_of_distCITreeN`,
  `ucFromConcurrentStatefulDistC_of_distCITreeN`: the instances taking a
  premise to its conclusion, through
  `UCEmulatesConcurrent{,Stateful}CSim_of_DistCITreeN`.
* `ucEmulatesConcurrentCSim_of_UCFromConcurrentDistC`,
  `ucEmulatesConcurrentC_of_UCFromConcurrentDistC`,
  `ucEmulatesConcurrentStatefulCSim_of_UCFromConcurrentStatefulDistC`,
  `ucEmulatesConcurrentStatefulC_of_UCFromConcurrentStatefulDistC`: extract the
  concurrent UC statement from a registered instance.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCGame

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCConcrete
open UCMonad UCMonad.ITreeNUC UCMonad.StateTITreeN UCMonad.StateTITreeNCompose
open scoped ENNReal

/-! ## Premise classes -/

/-- Per-environment `DistCITreeN` bound on a same-interface pair of state-free
    `ITreeN` protocols.  `b` is an explicit index, fixed by the goal and
    provided by an assumption instance. -/
class ConcurrentDistCBound {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat)
    {hon out leak : Type} (π F : hon → ITreeN n E (out ⊕ leak))
    (b : Env hon (out ⊕ leak) → ℝ≥0∞) : Prop where
  bound : DistCITreeN n E handler π F b

/-- Per-environment `DistCITreeN` bound on a same-interface pair of stateful
    protocols, read at the uncurried pair of honest input and initial state. -/
class ConcurrentStatefulDistCBound {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat)
    {hon S out leak : Type} (π F : hon → StatefulITreeN S n E (out ⊕ leak))
    (b : Env (hon × S) ((out ⊕ leak) × S) → ℝ≥0∞) : Prop where
  bound : DistCITreeN n E handler
    (fun ps : hon × S => π ps.1 ps.2) (fun ps : hon × S => F ps.1 ps.2) b

/-! ## Conclusion classes -/

/-- Concrete emulation of the depth-`n` truncations of `π` and `F` under the fixed handler, with
    the adversary as simulator (of depth `n`) and the bound of `b` read at the environment that
    runs the flattened adversary inside its distinguisher. This compares the two worlds at equal
    step counts, so it is a bounded-depth relation, not UC emulation in Canetti's sense
    (ePrint 2000/067, §3.3.4). -/
class UCFromConcurrentDistC {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat)
    {hon out leak : Type} (π F : hon → ITreeN n E (out ⊕ leak))
    (b : Env hon (out ⊕ leak) → ℝ≥0∞) : Prop where
  uc : UCEmulatesConcurrentCSim handler n π F id
    (fun A Z => b (Env.postcomp (fun x => ITreeN.flattenAll handler n (A x)) Z))

/-- Concrete emulation of depth-`n` truncations for stateful protocols under the fixed handler,
    with the adversary as simulator (of depth `n`) and the bound of `b` read at the environment
    that runs the flattened adversary inside its distinguisher. It is a bounded-depth relation at
    equal step counts, not UC emulation in Canetti's sense (ePrint 2000/067, §3.3.4). -/
class UCFromConcurrentStatefulDistC {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat)
    {hon S out leak : Type} (π F : hon → StatefulITreeN S n E (out ⊕ leak))
    (b : Env (hon × S) ((out ⊕ leak) × S) → ℝ≥0∞) : Prop where
  uc : UCEmulatesConcurrentStatefulCSim handler n π F id
    (fun A Z => b (Env.postcomp (fun x => ITreeN.flattenAll handler n (A x)) Z))

/-! ## Routes -/

/-- Route via `UCEmulatesConcurrentCSim_of_DistCITreeN`. -/
instance ucFromConcurrentDistC_of_distCITreeN {E : EventSig}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)} {n : Nat}
    {hon out leak : Type} {π F : hon → ITreeN n E (out ⊕ leak)}
    {b : Env hon (out ⊕ leak) → ℝ≥0∞}
    [ConcurrentDistCBound handler n π F b] :
    UCFromConcurrentDistC handler n π F b :=
  ⟨UCEmulatesConcurrentCSim_of_DistCITreeN handler n ConcurrentDistCBound.bound⟩

/-- Stateful route via `UCEmulatesConcurrentStatefulCSim_of_DistCITreeN`. -/
instance ucFromConcurrentStatefulDistC_of_distCITreeN {E : EventSig}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)} {n : Nat}
    {hon S out leak : Type} {π F : hon → StatefulITreeN S n E (out ⊕ leak)}
    {b : Env (hon × S) ((out ⊕ leak) × S) → ℝ≥0∞}
    [ConcurrentStatefulDistCBound handler n π F b] :
    UCFromConcurrentStatefulDistC handler n π F b :=
  ⟨UCEmulatesConcurrentStatefulCSim_of_DistCITreeN handler n
    ConcurrentStatefulDistCBound.bound⟩

/-! ## Extraction helpers -/

/-- Extract the per-environment concurrent UC statement of a state-free
    protocol pair. -/
theorem ucEmulatesConcurrentCSim_of_UCFromConcurrentDistC {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat)
    {hon out leak : Type} (π F : hon → ITreeN n E (out ⊕ leak))
    (b : Env hon (out ⊕ leak) → ℝ≥0∞)
    [UCFromConcurrentDistC handler n π F b] :
    UCEmulatesConcurrentCSim handler n π F id
      (fun A Z => b (Env.postcomp (fun x => ITreeN.flattenAll handler n (A x)) Z)) :=
  UCFromConcurrentDistC.uc

/-- The state-free per-environment statement in the `∀ A ∃ S` form. -/
theorem ucEmulatesConcurrentC_of_UCFromConcurrentDistC {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat)
    {hon out leak : Type} (π F : hon → ITreeN n E (out ⊕ leak))
    (b : Env hon (out ⊕ leak) → ℝ≥0∞)
    [UCFromConcurrentDistC handler n π F b] :
    UCEmulatesConcurrentC handler n π F
      (fun A Z => b (Env.postcomp (fun x => ITreeN.flattenAll handler n (A x)) Z)) :=
  UCFromConcurrentDistC.uc.toC

/-- Extract the per-environment concurrent UC statement of a stateful protocol
    pair. -/
theorem ucEmulatesConcurrentStatefulCSim_of_UCFromConcurrentStatefulDistC
    {E : EventSig} (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat)
    {hon S out leak : Type} (π F : hon → StatefulITreeN S n E (out ⊕ leak))
    (b : Env (hon × S) ((out ⊕ leak) × S) → ℝ≥0∞)
    [UCFromConcurrentStatefulDistC handler n π F b] :
    UCEmulatesConcurrentStatefulCSim handler n π F id
      (fun A Z => b (Env.postcomp (fun x => ITreeN.flattenAll handler n (A x)) Z)) :=
  UCFromConcurrentStatefulDistC.uc

/-- The stateful per-environment statement in the `∀ A ∃ Sim` form. -/
theorem ucEmulatesConcurrentStatefulC_of_UCFromConcurrentStatefulDistC
    {E : EventSig} (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat)
    {hon S out leak : Type} (π F : hon → StatefulITreeN S n E (out ⊕ leak))
    (b : Env (hon × S) ((out ⊕ leak) × S) → ℝ≥0∞)
    [UCFromConcurrentStatefulDistC handler n π F b] :
    UCEmulatesConcurrentStatefulC handler n π F
      (fun A Z => b (Env.postcomp (fun x => ITreeN.flattenAll handler n (A x)) Z)) :=
  UCFromConcurrentStatefulDistC.uc.toC

/-! ## Self-tests: one worked `example` per route -/

section SelfTest

variable {E : EventSig} (handler : ∀ e : E.Event, SPComp (E.Resp e)) (n : Nat)
  (S : Type)

/-- The state-free route: from a `ConcurrentDistCBound` marker, the concrete
    concurrent UC statement is obtained by instance search. -/
example {hon out leak : Type} (π F : hon → ITreeN n E (out ⊕ leak))
    (b : Env hon (out ⊕ leak) → ℝ≥0∞) [ConcurrentDistCBound handler n π F b] :
    UCEmulatesConcurrentCSim handler n π F id
      (fun A Z =>
        b (Env.postcomp (fun x => ITreeN.flattenAll handler n (A x)) Z)) :=
  (inferInstance : UCFromConcurrentDistC handler n π F b).uc

/-- The stateful route, via the extraction helper. -/
example {hon out leak : Type} (π F : hon → StatefulITreeN S n E (out ⊕ leak))
    (b : Env (hon × S) ((out ⊕ leak) × S) → ℝ≥0∞)
    [ConcurrentStatefulDistCBound handler n π F b] :
    UCEmulatesConcurrentStatefulC handler n π F
      (fun A Z =>
        b (Env.postcomp (fun x => ITreeN.flattenAll handler n (A x)) Z)) :=
  ucEmulatesConcurrentStatefulC_of_UCFromConcurrentStatefulDistC handler n π F b

end SelfTest

end CatCrypt.Crypto.UCGame
