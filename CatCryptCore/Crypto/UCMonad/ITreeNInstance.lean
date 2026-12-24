/-
Copyright (c) 2024 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCMonad.ITreeN
public import CatCryptCore.Crypto.UCMonad.ITreeNCompose

/-!
# ITreeN Instance and Migration

This file provides:
- Canonical `UCMonadMetric (ITreeN n emptyEvSig)` instance
- Migration from `RoundM n` results to `ITreeN n emptyEvSig`

## Axiom status

**0 axioms**, **0 sorries**. All migration theorems fully proved.
-/

@[expose] public section

namespace UCMonad.ITreeNUC

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto UCMonad
open scoped ENNReal
open UCMonad.RoundMUC (RoundM sdistRoundM)

/-! ## Section 1: Canonical Instances for emptyEvSig -/

/-- `LawfulMonad` for ITreeN with empty events. -/
noncomputable instance instLawfulMonadITreeNEmpty (n : Nat) :
    LawfulMonad (ITreeN n emptyEvSig) :=
  instLawfulMonadITreeN n emptyEvSig emptyHandler

/-- `UCMonadMetric` for ITreeN with empty events.
    This is the canonical instance that works like RoundM. -/
noncomputable instance instUCMonadMetricITreeNEmpty (n : Nat) :
    UCMonadMetric (ITreeN n emptyEvSig) :=
  instUCMonadMetricITreeN n emptyEvSig emptyHandler

/-! ## Section 2: Migration -/

@[simp] theorem ofRoundM_zero {α : Type} (c : RoundM 0 α) :
    ofRoundM 0 c = c := rfl

/-- `ofRoundM` at `n + 1` rounds runs one layer of the `RoundM` computation and returns either its
final value or the translation of the remaining `n` rounds. -/
@[simp] theorem ofRoundM_succ {α : Type} (n : Nat) (c : RoundM (n + 1) α) :
    ofRoundM (n + 1) c = SPComp.bind c (fun
      | .inl a => SPComp.pure (Sum.inl a)
      | .inr k => SPComp.pure (Sum.inr (Sum.inl (ofRoundM n k)))) := rfl

/-- Helper: `ITreeN.flatten` commutes with `ofRoundM`. -/
theorem flatten_ofRoundM {α : Type} :
    (n : Nat) → (c : RoundM (n + 1) α) →
    ITreeN.flatten emptyHandler n (ofRoundM (n + 1) c) = ofRoundM n (RoundM.flatten n c)
  | 0, c => by
    change SPComp (α ⊕ RoundM 0 α) at c
    rw [ITreeN.flatten_zero]
    dsimp only [ofRoundM, RoundM.flatten]
    rw [SPComp.bind_assoc]
    congr 1; funext x; rcases x with a | k <;> simp only [SPComp.pure_bind]
    rfl
  | n + 1, c => by
    change SPComp (α ⊕ RoundM (n + 1) α) at c
    rw [ITreeN.flatten_succ]
    dsimp only [ofRoundM, RoundM.flatten]
    rw [SPComp.bind_assoc, SPComp.bind_assoc]
    congr 1; funext x; rcases x with a | k <;> simp only [SPComp.pure_bind]

/-- `flattenAll` commutes with `ofRoundM`:
    flattening the ITreeN embedding of a RoundM computation
    gives the same result as flattening the original RoundM. -/
theorem flattenAll_ofRoundM {α : Type} (n : Nat) (c : RoundM n α) :
    ITreeN.flattenAll emptyHandler n (ofRoundM n c) =
    UCMonad.RoundMUC.RoundM.flattenAll n c := by
  induction n generalizing α with
  | zero => rfl
  | succ n ih =>
    simp only [ITreeN.flattenAll_succ, UCMonad.RoundMUC.RoundM.flattenAll_succ]
    rw [flatten_ofRoundM n c, ih]

/-- The sdist of `ITreeN n emptyEvSig` equals sdist of `RoundM n`
    when applied through `ofRoundM`. This means all existing `RoundM`-based
    security bounds transfer to `ITreeN` automatically. -/
theorem sdistITreeN_ofRoundM {α β : Type} (n : Nat)
    (f g : α → RoundM n β) :
    sdistITreeN n emptyEvSig emptyHandler
      (fun a => ofRoundM n (f a)) (fun a => ofRoundM n (g a)) =
    sdistRoundM n f g := by
  (unfold UCMonad.ITreeNUC.sdistITreeN; unfold UCMonad.RoundMUC.sdistRoundM;
    simp_all [flattenAll_ofRoundM])

end UCMonad.ITreeNUC
