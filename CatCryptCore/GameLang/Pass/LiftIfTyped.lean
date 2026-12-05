/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.LocalTyped
public import CatCryptCore.GameLang.Pass.LiftIf

/-!
# `liftIf` keeps packages well typed

`liftIf F p` lifts the first application `F(b, t₁, t₂)` of the conditional symbol `F` out of the
assignment `x <- M` at the body path `p`: `if b then x <- M[t₁] else x <- M[t₂]`. When `F` takes a
Boolean and two arguments of its result type, the application found in a well-typed term is well
typed (`Exp.hasTy_firstApp`), so its branches have the type it replaces and the lifted body is
well typed.

## Main results

* `Exp.hasTy_firstApp` — the first application of a symbol in a well-typed term is well typed.
* `Body.wellTyped_liftIfNode`, `Body.wellTyped_liftIfAt` — lifted bodies are well typed.
* `liftIf_wellTyped` — well-typed in, well-typed out, for a conditional of type
  `bool × τ × τ → τ`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto.CryptoVerifLogic (CvIface)

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface} {T : TyEnv S}

mutual

/-- **The first application of a symbol in a well-typed term is well typed.** -/
theorem Exp.hasTy_firstApp (f : S.Fn) : ∀ (m : Exp S) (τ : S.Ty), Exp.HasTy T m τ →
    ∀ b t₁ t₂, m.firstApp f = some (b, t₁, t₂) → ∃ τ', Exp.HasTy T (.app f [b, t₁, t₂]) τ'
  | .var _ ix, _, h, b, t₁, t₂, hf => by
    cases h with
    | var hix _ => exact Exp.hasTyList_firstApp f ix _ hix b t₁ t₂ hf
  | .idx _, _, _, _, _, _, hf => by simp [Exp.firstApp] at hf
  | .cell _, _, _, _, _, _, hf => by simp [Exp.firstApp] at hf
  | .isDef _ ix, _, h, b, t₁, t₂, hf => by
    cases h with
    | isDef hix => exact Exp.hasTyList_firstApp f ix _ hix b t₁ t₂ hf
  | .app g args, τ, h, b, t₁, t₂, hf => by
    cases h with
    | app hargs =>
      unfold Exp.firstApp at hf
      split at hf
      · split_ifs at hf with hg
        · cases hf
          subst hg
          exact ⟨_, .app hargs⟩
        · exact Exp.hasTyList_firstApp f _ _ hargs b t₁ t₂ hf
      · exact Exp.hasTyList_firstApp f _ _ hargs b t₁ t₂ hf

/-- `Exp.hasTy_firstApp` in a list of terms. -/
theorem Exp.hasTyList_firstApp (f : S.Fn) : ∀ (ms : List (Exp S)) (ts : List S.Ty),
    Exp.HasTyList T ms ts → ∀ b t₁ t₂, Exp.firstAppList f ms = some (b, t₁, t₂) →
      ∃ τ', Exp.HasTy T (.app f [b, t₁, t₂]) τ'
  | [], _, _, _, _, _, hf => by simp [Exp.firstAppList] at hf
  | m :: ms, _, h, b, t₁, t₂, hf => by
    cases h with
    | cons hm hms =>
      rw [Exp.firstAppList] at hf
      rcases Option.or_eq_some_iff.1 hf with hf | ⟨-, hf⟩
      · exact Exp.hasTy_firstApp f m _ hm b t₁ t₂ hf
      · exact Exp.hasTyList_firstApp f ms _ hms b t₁ t₂ hf

end

section Lift

variable (F : IfSym S) (hF : S.dom F.fn = [S.boolTy, S.cod F.fn, S.cod F.fn])
include hF

/-- The arguments of a well-typed application of the conditional: a Boolean and two terms of its
result type. -/
theorem IfSym.hasTy_args {b t₁ t₂ : Exp S} {τ : S.Ty}
    (h : Exp.HasTy T (.app F.fn [b, t₁, t₂]) τ) :
    τ = S.cod F.fn ∧ Exp.HasTy T b S.boolTy ∧ Exp.HasTy T t₁ (S.cod F.fn) ∧
      Exp.HasTy T t₂ (S.cod F.fn) := by
  cases h with
  | app hargs =>
    rw [hF] at hargs
    cases hargs with
    | cons hb h₂ =>
      cases h₂ with
      | cons h₁ h₃ =>
        cases h₃ with
        | cons h₂ _ => exact ⟨rfl, hb, h₁, h₂⟩

/-- A branch of a well-typed application of the conditional has the type of the application. -/
theorem IfSym.hasTy_branch {b t₁ t₂ u : Exp S} (hu : Exp.HasTy T u (S.cod F.fn)) :
    ∀ τ, Exp.HasTy T (.app F.fn [b, t₁, t₂]) τ → Exp.HasTy T u τ := fun _ h =>
  (IfSym.hasTy_args F hF h).1 ▸ hu

/-- **A lifted assignment is well typed.** -/
theorem Body.wellTyped_liftIfNode {b b' : Body S Imp} (hw : b.WellTyped T)
    (h : Body.liftIfNode F b = some b') : b'.WellTyped T := by
  cases b with
  | assign x m k =>
    simp only [Body.liftIfNode] at h
    split at h
    · rename_i bc t₁ t₂ hfa
      cases h
      obtain ⟨τ, hm, hx⟩ := hw.1
      obtain ⟨τ', happ⟩ := Exp.hasTy_firstApp F.fn m τ hm bc t₁ t₂ hfa
      obtain ⟨-, hb, h₁, h₂⟩ := IfSym.hasTy_args F hF happ
      exact ⟨hb, ⟨⟨τ, Exp.hasTy_replT (IfSym.hasTy_branch F hF h₁) m τ hm, hx⟩, hw.2⟩,
        ⟨⟨τ, Exp.hasTy_replT (IfSym.hasTy_branch F hF h₂) m τ hm, hx⟩, hw.2⟩⟩
    · cases h
  | _ => simp [Body.liftIfNode] at h

/-- **A body lifted at a path is well typed.** -/
theorem Body.wellTyped_liftIfAt : ∀ (p : Path) (b : Body S Imp), b.WellTyped T →
    (b.liftIfAt F p).WellTyped T
  | [], b, hw => by
    rw [Body.liftIfAt, tryNode]
    cases h : Body.liftIfNode F b with
    | none => exact hw
    | some b' => exact Body.wellTyped_liftIfNode F hF hw h
  | n :: p, b, hw => by
    rw [Body.liftIfAt]
    split
    · rename_i c hc
      exact Body.wellTyped_setChild b hw n _
        (Body.wellTyped_liftIfAt p c (Body.wellTyped_child? b hw n c hc))
    · exact hw

/-- **`liftIf` keeps packages well typed**, for a conditional that takes a Boolean and two
arguments of its result type. -/
theorem liftIf_wellTyped {p : Path} {P P' : Pkg S Imp I} (h : liftIf F p P = some P')
    (hw : P.WellTyped T) : P'.WellTyped T := by
  unfold liftIf at h
  split_ifs at h
  cases h
  exact Pkg.wellTyped_mapBody _ (Body.wellTyped_liftIfAt F hF p) hw

end Lift

end CatCrypt.GameLang
