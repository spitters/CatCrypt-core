/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.ReplaceTyped
public import CatCryptCore.GameLang.Pass.Exact

/-!
# `removeAssign` and `moveDown` keep packages well typed

`moveDown xs` moves a binder of a variable of `xs` followed by an `if` into both branches; it keeps
every term and binder, so it keeps bodies well typed (`Body.wellTyped_mvD`). `removeAssign x`
substitutes the term `M` of the first definition `x <- M` for every read of `x` and removes the
definitions of `x`; in a well-typed package `M` has the type of `x` (`Pkg.hasTy_assignOf`), and a
substitution of terms of the types of the arrays they replace keeps types (`Exp.hasTy_subst`).

## Main results

* `Exp.hasTy_subst`, `Exp.hasTyList_subst` — substitutions that keep types.
* `Body.hasTy_assignOf`, `Pkg.hasTy_assignOf` — the first definition of a variable has its type.
* `Body.wellTyped_rmA`, `removeAssign_wellTyped` — `removeAssign` keeps packages well typed.
* `Body.wellTyped_mvD`, `moveDown_wellTyped` — `moveDown` keeps packages well typed.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto.CryptoVerifLogic (CvIface)

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface} {T : TyEnv S}

/-! ## Substitutions that keep types -/

section Subst

variable {σ : Var → List (Exp S) → Exp S} {τ : RepIdx → Exp S}

mutual

/-- **A substitution of terms of the types of the arrays they replace keeps types.** -/
theorem Exp.hasTy_subst
    (hσ : ∀ y ix t, Exp.HasTyList T ix (List.replicate ix.length S.idxTy) →
      T.var.lookup y = some t → Exp.HasTy T (σ y ix) t)
    (hτ : ∀ i, Exp.HasTy T (τ i) S.idxTy) :
    ∀ (m : Exp S) (t : S.Ty), Exp.HasTy T m t → Exp.HasTy T (m.subst σ τ) t
  | .var y ix, t, h => by
    cases h with
    | var hix hy =>
      rw [Exp.subst]
      refine hσ y _ t ?_ hy
      rw [Exp.substList_eq_map, List.length_map, ← Exp.substList_eq_map]
      exact Exp.hasTyList_subst hσ hτ ix _ hix
  | .idx i, t, h => by
    cases h
    exact hτ i
  | .cell c, t, h => by
    cases h with
    | cell hc => exact .cell hc
  | .isDef y ix, t, h => by
    cases h with
    | isDef hix =>
      rw [Exp.subst]
      refine .isDef ?_
      rw [Exp.substList_eq_map, List.length_map, ← Exp.substList_eq_map]
      exact Exp.hasTyList_subst hσ hτ ix _ hix
  | .app f args, t, h => by
    cases h with
    | app hargs => exact .app (Exp.hasTyList_subst hσ hτ args _ hargs)

/-- `Exp.hasTy_subst` on lists of terms. -/
theorem Exp.hasTyList_subst
    (hσ : ∀ y ix t, Exp.HasTyList T ix (List.replicate ix.length S.idxTy) →
      T.var.lookup y = some t → Exp.HasTy T (σ y ix) t)
    (hτ : ∀ i, Exp.HasTy T (τ i) S.idxTy) :
    ∀ (ms : List (Exp S)) (ts : List S.Ty), Exp.HasTyList T ms ts →
      Exp.HasTyList T (Exp.substList σ τ ms) ts
  | [], _, h => by cases h; exact .nil
  | m :: ms, _, h => by
    cases h with
    | cons hm hms => exact .cons (Exp.hasTy_subst hσ hτ m _ hm) (Exp.hasTyList_subst hσ hτ ms _ hms)

end

end Subst

/-- The substitution of `removeAssign` keeps types when `M` has the type of `x`. -/
theorem Exp.hasTy_raSubst {x : Var} {M : Exp S} (hM : ∃ t, Exp.HasTy T M t ∧ T.var.lookup x = some t)
    (m : Exp S) (t : S.Ty) (h : Exp.HasTy T m t) : Exp.HasTy T (m.subst (raSubst x M) .idx) t := by
  refine Exp.hasTy_subst (fun y ix u hix hy => ?_) (fun i => .idx i) m t h
  unfold raSubst
  split_ifs with hyx
  · subst hyx
    obtain ⟨u', hM, hx⟩ := hM
    rw [hx, Option.some.injEq] at hy
    exact hy ▸ hM
  · exact .var hix hy

/-! ## The first definition of a variable -/

mutual

/-- The first definition `x <- M` of a well-typed body has a term of the type of `x`. -/
theorem Body.hasTy_assignOf (x : Var) : ∀ (b : Body S Imp), b.WellTyped T → ∀ M : Exp S,
    b.assignOf x = some M → ∃ t, Exp.HasTy T M t ∧ T.var.lookup x = some t
  | .ret .., _, _, h => by simp [Body.assignOf] at h
  | .yield, _, _, h => by simp [Body.assignOf] at h
  | .abort _, _, _, h => by simp [Body.assignOf] at h
  | .assign y m k, hw, M, h => by
    rw [Body.assignOf] at h
    split_ifs at h with hy
    · cases h
      subst hy
      exact hw.1
    · exact Body.hasTy_assignOf x k hw.2 M h
  | .sample _ _ k, hw, M, h => Body.hasTy_assignOf x k hw.2 M h
  | .setCell _ _ k, hw, M, h => Body.hasTy_assignOf x k hw.2 M h
  | .event _ _ k, hw, M, h => Body.hasTy_assignOf x k hw.2 M h
  | .insert _ _ k, hw, M, h => Body.hasTy_assignOf x k hw.2 M h
  | .call _ _ _ k, hw, M, h => Body.hasTy_assignOf x k hw.2.2 M h
  | .letPat _ _ k₁ k₂, hw, M, h => by
    rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
    · exact Body.hasTy_assignOf x k₁ hw.2.1 M h
    · exact Body.hasTy_assignOf x k₂ hw.2.2 M h
  | .ite _ k₁ k₂, hw, M, h => by
    rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
    · exact Body.hasTy_assignOf x k₁ hw.2.1 M h
    · exact Body.hasTy_assignOf x k₂ hw.2.2 M h
  | .get _ _ _ k₁ k₂, hw, M, h => by
    rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
    · exact Body.hasTy_assignOf x k₁ hw.2.2.1 M h
    · exact Body.hasTy_assignOf x k₂ hw.2.2.2 M h
  | .hybrid _ _ k₁ k₂, hw, M, h => by
    rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
    · exact Body.hasTy_assignOf x k₁ hw.1 M h
    · exact Body.hasTy_assignOf x k₂ hw.2 M h
  | .find bs k, hw, M, h => by
    rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
    · exact Branches.hasTy_assignOf x bs hw.1 M h
    · exact Body.hasTy_assignOf x k hw.2 M h

/-- The first definition `x <- M` of well-typed branches has a term of the type of `x`. -/
theorem Branches.hasTy_assignOf (x : Var) : ∀ (bs : Branches S Imp), bs.WellTyped T →
    ∀ M : Exp S, Branches.assignOf x bs = some M → ∃ t, Exp.HasTy T M t ∧ T.var.lookup x = some t
  | .nil, _, _, h => by simp [Branches.assignOf] at h
  | .cons _ _ _ k rest, hw, M, h => by
    rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
    · exact Body.hasTy_assignOf x k hw.2.2.2.1 M h
    · exact Branches.hasTy_assignOf x rest hw.2.2.2.2 M h

end

/-- The first definition `x <- M` of a well-typed oracle set has a term of the type of `x`. -/
theorem OSet.hasTy_assignOf (x : Var) : ∀ (Q : OSet S Imp I), Q.WellTyped T → ∀ M : Exp S,
    Q.assignOf x = some M → ∃ t, Exp.HasTy T M t ∧ T.var.lookup x = some t
  | .nil, _, _, h => by simp [OSet.assignOf] at h
  | .par Q₁ Q₂, hw, M, h => by
    rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
    · exact OSet.hasTy_assignOf x Q₁ hw.1 M h
    · exact OSet.hasTy_assignOf x Q₂ hw.2 M h
  | .repl _ _ Q, hw, M, h => OSet.hasTy_assignOf x Q hw M h
  | .decl _ _ b _, hw, M, h => Body.hasTy_assignOf x b hw.2.1 M h

/-- **The first definition `x <- M` of a well-typed package has a term of the type of `x`.** -/
theorem Pkg.hasTy_assignOf (x : Var) {P : Pkg S Imp I} (hw : P.WellTyped T) {M : Exp S}
    (h : P.assignOf x = some M) : ∃ t, Exp.HasTy T M t ∧ T.var.lookup x = some t := by
  rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩
  · exact OSet.hasTy_assignOf x _ hw.oracles M h
  · obtain ⟨e, he, h⟩ := List.exists_of_findSome?_eq_some h
    exact OSet.hasTy_assignOf x _ (hw.sites e he) M h

/-! ## `removeAssign` -/

section RemoveAssign

variable {x : Var} {M : Exp S}

/-- Substituted terms that all have types still all have types. -/
theorem Exp.forall_hasTy_raSubst (hM : ∃ t, Exp.HasTy T M t ∧ T.var.lookup x = some t)
    (ms : List (Exp S)) (h : ∀ m ∈ ms, ∃ t, Exp.HasTy T m t) :
    ∀ m ∈ Exp.substList (raSubst x M) .idx ms, ∃ t, Exp.HasTy T m t := by
  rw [Exp.substList_eq_map]
  intro m hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
  obtain ⟨t, ht⟩ := h m' hm'
  exact ⟨t, Exp.hasTy_raSubst hM m' t ht⟩

/-- Substituted lists of terms keep their types. -/
theorem Exp.hasTyList_raSubst (hM : ∃ t, Exp.HasTy T M t ∧ T.var.lookup x = some t)
    (ms : List (Exp S)) (ts : List S.Ty) (h : Exp.HasTyList T ms ts) :
    Exp.HasTyList T (Exp.substList (raSubst x M) .idx ms) ts :=
  Exp.hasTyList_subst (fun y ix u hix hy => by
    unfold raSubst
    split_ifs with hyx
    · subst hyx
      obtain ⟨u', hM, hx⟩ := hM
      rw [hx, Option.some.injEq] at hy
      exact hy ▸ hM
    · exact .var hix hy) (fun i => .idx i) ms ts h

mutual

/-- **`removeAssign` keeps bodies well typed**, when `M` has the type of `x`. -/
theorem Body.wellTyped_rmA (hM : ∃ t, Exp.HasTy T M t ∧ T.var.lookup x = some t) :
    ∀ b : Body S Imp, b.WellTyped T → (b.rmA x M).WellTyped T
  | .ret ms _, hw => Exp.forall_hasTy_raSubst hM ms hw
  | .yield, _ => trivial
  | .abort _, _ => trivial
  | .sample _ _ k, hw => ⟨hw.1, Body.wellTyped_rmA hM k hw.2⟩
  | .assign y m k, hw => by
    rw [Body.rmA]
    split_ifs
    · exact Body.wellTyped_rmA hM k hw.2
    · obtain ⟨t, hm, hy⟩ := hw.1
      exact ⟨⟨t, Exp.hasTy_raSubst hM m t hm, hy⟩, Body.wellTyped_rmA hM k hw.2⟩
  | .letPat _ m k₁ k₂, hw => by
    obtain ⟨t, hp, hm⟩ := hw.1
    exact ⟨⟨t, hp, Exp.hasTy_raSubst hM m t hm⟩, Body.wellTyped_rmA hM k₁ hw.2.1,
      Body.wellTyped_rmA hM k₂ hw.2.2⟩
  | .setCell _ m k, hw => by
    obtain ⟨t, hm, hc⟩ := hw.1
    exact ⟨⟨t, Exp.hasTy_raSubst hM m t hm, hc⟩, Body.wellTyped_rmA hM k hw.2⟩
  | .ite c k₁ k₂, hw =>
    ⟨Exp.hasTy_raSubst hM c _ hw.1, Body.wellTyped_rmA hM k₁ hw.2.1,
      Body.wellTyped_rmA hM k₂ hw.2.2⟩
  | .find bs k, hw => ⟨Branches.wellTyped_rmA hM bs hw.1, Body.wellTyped_rmA hM k hw.2⟩
  | .event _ ms k, hw =>
    ⟨Exp.forall_hasTy_raSubst hM ms hw.1, Body.wellTyped_rmA hM k hw.2⟩
  | .insert _ ms k, hw => ⟨Exp.hasTyList_raSubst hM ms _ hw.1, Body.wellTyped_rmA hM k hw.2⟩
  | .get _ _ _ k₁ k₂, hw =>
    ⟨hw.1, hw.2.1, Body.wellTyped_rmA hM k₁ hw.2.2.1, Body.wellTyped_rmA hM k₂ hw.2.2.2⟩
  | .call _ _ ms k, hw =>
    ⟨Exp.hasTyList_raSubst hM ms _ hw.1, hw.2.1, Body.wellTyped_rmA hM k hw.2.2⟩
  | .hybrid _ _ b₁ b₀, hw => ⟨Body.wellTyped_rmA hM b₁ hw.1, Body.wellTyped_rmA hM b₀ hw.2⟩

/-- `Body.wellTyped_rmA` in the branches of a `find`. -/
theorem Branches.wellTyped_rmA (hM : ∃ t, Exp.HasTy T M t ∧ T.var.lookup x = some t) :
    ∀ bs : Branches S Imp, bs.WellTyped T → (Branches.rmA x M bs).WellTyped T
  | .nil, _ => trivial
  | .cons _ _ _ k rest, hw =>
    ⟨hw.1, hw.2.1, hw.2.2.1, Body.wellTyped_rmA hM k hw.2.2.2.1,
      Branches.wellTyped_rmA hM rest hw.2.2.2.2⟩

end

end RemoveAssign

/-- **`removeAssign` keeps packages well typed.** -/
theorem removeAssign_wellTyped {x : Var} {P P' : Pkg S Imp I} (h : removeAssign x P = some P')
    (hw : P.WellTyped T) : P'.WellTyped T := by
  unfold removeAssign at h
  split at h
  · cases h
  · rename_i M hM
    split_ifs at h
    cases h
    exact Pkg.wellTyped_mapBody _ (Body.wellTyped_rmA (Pkg.hasTy_assignOf x hw hM)) hw

/-! ## `moveDown` -/

mutual

/-- **`moveDown` keeps bodies well typed.** -/
theorem Body.wellTyped_mvD (xs : List Var) :
    ∀ b : Body S Imp, b.WellTyped T → (b.mvD xs).WellTyped T
  | .ret .., hw => hw
  | .yield, _ => trivial
  | .abort _, _ => trivial
  | .sample x t k, hw => by
    cases k with
    | ite c k₁ k₂ =>
      simp only [Body.mvD]
      split_ifs
      · exact ⟨hw.2.1, ⟨hw.1, Body.wellTyped_mvD xs k₁ hw.2.2.1⟩,
          ⟨hw.1, Body.wellTyped_mvD xs k₂ hw.2.2.2⟩⟩
      · exact ⟨hw.1, hw.2.1, Body.wellTyped_mvD xs k₁ hw.2.2.1,
          Body.wellTyped_mvD xs k₂ hw.2.2.2⟩
    | _ => exact ⟨hw.1, Body.wellTyped_mvD xs _ hw.2⟩
  | .assign x m k, hw => by
    cases k with
    | ite c k₁ k₂ =>
      simp only [Body.mvD]
      split_ifs
      · exact ⟨hw.2.1, ⟨hw.1, Body.wellTyped_mvD xs k₁ hw.2.2.1⟩,
          ⟨hw.1, Body.wellTyped_mvD xs k₂ hw.2.2.2⟩⟩
      · exact ⟨hw.1, hw.2.1, Body.wellTyped_mvD xs k₁ hw.2.2.1,
          Body.wellTyped_mvD xs k₂ hw.2.2.2⟩
    | _ => exact ⟨hw.1, Body.wellTyped_mvD xs _ hw.2⟩
  | .letPat _ _ k₁ k₂, hw =>
    ⟨hw.1, Body.wellTyped_mvD xs k₁ hw.2.1, Body.wellTyped_mvD xs k₂ hw.2.2⟩
  | .setCell _ _ k, hw => ⟨hw.1, Body.wellTyped_mvD xs k hw.2⟩
  | .ite _ k₁ k₂, hw =>
    ⟨hw.1, Body.wellTyped_mvD xs k₁ hw.2.1, Body.wellTyped_mvD xs k₂ hw.2.2⟩
  | .find bs k, hw => ⟨Branches.wellTyped_mvD xs bs hw.1, Body.wellTyped_mvD xs k hw.2⟩
  | .event _ _ k, hw => ⟨hw.1, Body.wellTyped_mvD xs k hw.2⟩
  | .insert _ _ k, hw => ⟨hw.1, Body.wellTyped_mvD xs k hw.2⟩
  | .get _ _ _ k₁ k₂, hw =>
    ⟨hw.1, hw.2.1, Body.wellTyped_mvD xs k₁ hw.2.2.1, Body.wellTyped_mvD xs k₂ hw.2.2.2⟩
  | .call _ _ _ k, hw => ⟨hw.1, hw.2.1, Body.wellTyped_mvD xs k hw.2.2⟩
  | .hybrid _ _ b₁ b₀, hw => ⟨Body.wellTyped_mvD xs b₁ hw.1, Body.wellTyped_mvD xs b₀ hw.2⟩

/-- `Body.wellTyped_mvD` in the branches of a `find`. -/
theorem Branches.wellTyped_mvD (xs : List Var) :
    ∀ bs : Branches S Imp, bs.WellTyped T → (Branches.mvD xs bs).WellTyped T
  | .nil, _ => trivial
  | .cons _ _ _ k rest, hw =>
    ⟨hw.1, hw.2.1, hw.2.2.1, Body.wellTyped_mvD xs k hw.2.2.2.1,
      Branches.wellTyped_mvD xs rest hw.2.2.2.2⟩

end

/-- **`moveDown` keeps packages well typed.** -/
theorem moveDown_wellTyped {xs : List Var} {P P' : Pkg S Imp I} (h : moveDown xs P = some P')
    (hw : P.WellTyped T) : P'.WellTyped T := by
  unfold moveDown at h
  split_ifs at h
  cases h
  exact Pkg.wellTyped_mapBody _ (Body.wellTyped_mvD xs) hw

end CatCrypt.GameLang
