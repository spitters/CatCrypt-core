/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.ExactTyped
public import CatCryptCore.GameLang.Pass.Local

/-!
# `insertAssign`, `inlineLocal` and `useVar` keep packages well typed

`insertAssign s p x M` precedes the body at a path by `x <- M`; when `M` has the type of `x` the
result is well typed when the package is. `inlineLocal x` substitutes the term of the first
definition of `x` for its reads, as `removeAssign` does (`GameLang/Pass/ExactTyped.lean`).
`useVar x M` replaces the occurrences of `M` after a definition `x <- M` by reads of `x`; in a
well-typed body `M` then has the type of `x`, and replacing a term by a term of its type keeps
types (`Exp.hasTy_replT`).

## Main results

* `insertAssign_wellTyped` — well-typed in, well-typed out, for a term of the type of the
  variable.
* `inlineLocal_wellTyped` — well-typed in, well-typed out.
* `Exp.hasTy_replT`, `Body.wellTyped_useV`, `useVar_wellTyped` — well-typed in, well-typed out.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto.CryptoVerifLogic (CvIface)

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface} {T : TyEnv S}

/-- **`insertAssign` keeps packages well typed**, for a term of the type of the variable. -/
theorem insertAssign_wellTyped {s : Option Site} {p : Path} {x : Var} {M : Exp S}
    {P P' : Pkg S Imp I} (h : insertAssign s p x M P = some P') (hw : P.WellTyped T)
    (hM : ∃ t, Exp.HasTy T M t ∧ T.var.lookup x = some t) : P'.WellTyped T := by
  unfold insertAssign at h
  split at h
  · cases h
  · rename_i b hb
    split_ifs at h
    cases h
    exact Pkg.wellTyped_replace hw s p ⟨hM, Pkg.wellTyped_at? hw hb⟩

/-- **`inlineLocal` keeps packages well typed.** -/
theorem inlineLocal_wellTyped {x : Var} {P P' : Pkg S Imp I} (h : inlineLocal x P = some P')
    (hw : P.WellTyped T) : P'.WellTyped T := by
  unfold inlineLocal at h
  split at h
  · cases h
  · rename_i M hM
    split_ifs at h
    cases h
    exact Pkg.wellTyped_mapBody _ (Body.wellTyped_rmA (Pkg.hasTy_assignOf x hw hM)) hw

/-! ## `useVar` -/

/-- `Exp.replTList` maps `Exp.replT`. -/
theorem Exp.replTList_eq_map (M t : Exp S) (ms : List (Exp S)) :
    Exp.replTList M t ms = ms.map (Exp.replT M t) := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [Exp.replTList, ih]

/-- `Exp.replTList` keeps the length of a list. -/
theorem Exp.replTList_length (M t : Exp S) (ms : List (Exp S)) :
    (Exp.replTList M t ms).length = ms.length := by
  rw [Exp.replTList_eq_map, List.length_map]

section ReplT

variable {M t : Exp S}

/-- A replacement at the head keeps the type of a term whose replaced form keeps it. -/
theorem Exp.hasTy_replHead (hMt : ∀ τ, Exp.HasTy T M τ → Exp.HasTy T t τ) {e e' : Exp S}
    {τ : S.Ty} (he : Exp.HasTy T e τ)
    (he' : Exp.HasTy T e' τ) : Exp.HasTy T (Exp.replHead M t e e') τ := by
  unfold Exp.replHead
  split_ifs with h
  · subst h
    exact hMt τ he
  · exact he'

mutual

/-- **Replacing a term by a term of its type keeps types.** -/
theorem Exp.hasTy_replT (hMt : ∀ τ, Exp.HasTy T M τ → Exp.HasTy T t τ) :
    ∀ (m : Exp S) (τ : S.Ty), Exp.HasTy T m τ →
    Exp.HasTy T (Exp.replT M t m) τ
  | .var y ix, τ, h => by
    cases h with
    | var hix hy =>
      refine Exp.hasTy_replHead hMt (.var hix hy) (.var ?_ hy)
      rw [Exp.replTList_length]
      exact Exp.hasTyList_replT hMt ix _ hix
  | .idx i, τ, h => by
    cases h
    exact Exp.hasTy_replHead hMt (.idx i) (.idx i)
  | .cell c, τ, h => by
    cases h with
    | cell hc => exact Exp.hasTy_replHead hMt (.cell hc) (.cell hc)
  | .isDef y ix, τ, h => by
    cases h with
    | isDef hix =>
      refine Exp.hasTy_replHead hMt (.isDef hix) (.isDef ?_)
      rw [Exp.replTList_length]
      exact Exp.hasTyList_replT hMt ix _ hix
  | .app f args, τ, h => by
    cases h with
    | app hargs => exact Exp.hasTy_replHead hMt (.app hargs) (.app (Exp.hasTyList_replT hMt args _ hargs))

/-- `Exp.hasTy_replT` on lists of terms. -/
theorem Exp.hasTyList_replT (hMt : ∀ τ, Exp.HasTy T M τ → Exp.HasTy T t τ) :
    ∀ (ms : List (Exp S)) (ts : List S.Ty), Exp.HasTyList T ms ts →
    Exp.HasTyList T (Exp.replTList M t ms) ts
  | [], _, h => by cases h; exact .nil
  | m :: ms, _, h => by
    cases h with
    | cons hm hms =>
      exact .cons (Exp.hasTy_replT hMt m _ hm) (Exp.hasTyList_replT hMt ms _ hms)

end

/-- Replaced terms that all have types still all have types. -/
theorem Exp.forall_hasTy_replT (hMt : ∀ τ, Exp.HasTy T M τ → Exp.HasTy T t τ) (ms : List (Exp S)) (h : ∀ m ∈ ms, ∃ τ, Exp.HasTy T m τ) :
    ∀ m ∈ Exp.replTList M t ms, ∃ τ, Exp.HasTy T m τ := by
  rw [Exp.replTList_eq_map]
  intro m hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
  obtain ⟨τ, h'⟩ := h m' hm'
  exact ⟨τ, Exp.hasTy_replT hMt m' τ h'⟩

end ReplT

section UseV

variable {x : Var} {M t : Exp S}

/-- The replacement term `t` has the type of `M` when `M` has the type of `x` and `t` reads `x`. -/
def UseVTyped (T : TyEnv S) (x : Var) (M t : Exp S) : Prop :=
  ∀ τ, Exp.HasTy T M τ → T.var.lookup x = some τ → Exp.HasTy T t τ

/-- The guarded replacement of a term keeps its type, when an active replacement replaces a term
of the type of `x` by a term of its type. -/
theorem Exp.hasTy_replT_if (ht : UseVTyped T x M t) {act : Bool}
    (hact : act = true → ∃ τ, Exp.HasTy T M τ ∧ T.var.lookup x = some τ) (m : Exp S) (τ : S.Ty)
    (h : Exp.HasTy T m τ) : Exp.HasTy T (if act then Exp.replT M t m else m) τ := by
  split_ifs with ha
  · obtain ⟨σ, hM, hx⟩ := hact ha
    refine Exp.hasTy_replT (fun τ' hM' => ?_) m τ h
    have e : τ' = σ := by
      rw [Exp.hasTy_iff] at hM hM'
      rw [hM'] at hM
      exact Option.some.inj hM
    subst e
    exact ht τ' hM' hx
  · exact h

mutual

/-- **`useVar` keeps bodies well typed**: where the replacement is active, `M` has the type of
`x`. -/
theorem Body.wellTyped_useV (ht : UseVTyped T x M t) :
    ∀ (act : Bool) (b : Body S Imp), (act = true → ∃ τ, Exp.HasTy T M τ ∧ T.var.lookup x = some τ) →
      b.WellTyped T → (b.useV x M t act).WellTyped T
  | act, .ret ms _, hact, hw => by
    simp only [Body.useV, Body.WellTyped]
    split_ifs with ha
    · obtain ⟨σ, hM, hx⟩ := hact ha
      exact Exp.forall_hasTy_replT (fun τ' hM' => by
        have e : τ' = σ := by
          rw [Exp.hasTy_iff] at hM hM'
          rw [hM'] at hM
          exact Option.some.inj hM
        subst e
        exact ht τ' hM' hx) ms hw
    · exact hw
  | _, .yield, _, _ => trivial
  | _, .abort _, _, _ => trivial
  | act, .sample _ _ k, hact, hw =>
    ⟨hw.1, Body.wellTyped_useV ht _ k (fun h => hact (Bool.and_eq_true _ _ ▸ h).1) hw.2⟩
  | act, .assign y m k, hact, hw => by
    by_cases hy : y = x
    · subst y
      simp only [Body.useV, ↓reduceIte]
      refine ⟨hw.1, Body.wellTyped_useV ht _ k (fun h => ?_) hw.2⟩
      have hm : m = M := of_decide_eq_true h
      subst hm
      obtain ⟨τ, hm, hx⟩ := hw.1
      exact ⟨τ, hm, hx⟩
    · simp only [Body.useV, hy, ↓reduceIte]
      obtain ⟨τ, hm, hy'⟩ := hw.1
      exact ⟨⟨τ, Exp.hasTy_replT_if ht hact m τ hm, hy'⟩,
        Body.wellTyped_useV ht _ k (fun h => hact (Bool.and_eq_true _ _ ▸ h).1) hw.2⟩
  | act, .letPat _ m k₁ k₂, hact, hw => by
    obtain ⟨τ, hp, hm⟩ := hw.1
    exact ⟨⟨τ, hp, Exp.hasTy_replT_if ht hact m τ hm⟩,
      Body.wellTyped_useV ht _ k₁ (fun h => hact (Bool.and_eq_true _ _ ▸ h).1) hw.2.1,
      Body.wellTyped_useV ht act k₂ hact hw.2.2⟩
  | act, .setCell _ m k, hact, hw => by
    obtain ⟨τ, hm, hc⟩ := hw.1
    exact ⟨⟨τ, Exp.hasTy_replT_if ht hact m τ hm, hc⟩,
      Body.wellTyped_useV ht _ k (fun h => hact (Bool.and_eq_true _ _ ▸ h).1) hw.2⟩
  | act, .ite c k₁ k₂, hact, hw =>
    ⟨Exp.hasTy_replT_if ht hact c _ hw.1, Body.wellTyped_useV ht act k₁ hact hw.2.1,
      Body.wellTyped_useV ht act k₂ hact hw.2.2⟩
  | act, .find bs k, hact, hw =>
    ⟨Branches.wellTyped_useV ht _ bs (fun h => hact (Bool.and_eq_true _ _ ▸ h).1) hw.1,
      Body.wellTyped_useV ht act k hact hw.2⟩
  | act, .event _ ms k, hact, hw => by
    refine ⟨?_, Body.wellTyped_useV ht act k hact hw.2⟩
    split_ifs with ha
    · obtain ⟨σ, hM, hx⟩ := hact ha
      exact Exp.forall_hasTy_replT (fun τ' hM' => by
        have e : τ' = σ := by
          rw [Exp.hasTy_iff] at hM hM'
          rw [hM'] at hM
          exact Option.some.inj hM
        subst e
        exact ht τ' hM' hx) ms hw.1
    · exact hw.1
  | act, .insert _ ms k, hact, hw => by
    refine ⟨?_, Body.wellTyped_useV ht act k hact hw.2⟩
    split_ifs with ha
    · obtain ⟨σ, hM, hx⟩ := hact ha
      exact Exp.hasTyList_replT (fun τ' hM' => by
        have e : τ' = σ := by
          rw [Exp.hasTy_iff] at hM hM'
          rw [hM'] at hM
          exact Option.some.inj hM
        subst e
        exact ht τ' hM' hx) ms _ hw.1
    · exact hw.1
  | act, .get _ _ _ k₁ k₂, hact, hw =>
    ⟨hw.1, hw.2.1,
      Body.wellTyped_useV ht _ k₁ (fun h => hact (Bool.and_eq_true _ _ ▸ h).1) hw.2.2.1,
      Body.wellTyped_useV ht act k₂ hact hw.2.2.2⟩
  | _, .call _ _ _ k, _, hw =>
    ⟨hw.1, hw.2.1, Body.wellTyped_useV ht false k (fun h => absurd h Bool.false_ne_true) hw.2.2⟩
  | act, .hybrid _ _ b₁ b₀, hact, hw =>
    ⟨Body.wellTyped_useV ht act b₁ hact hw.1, Body.wellTyped_useV ht act b₀ hact hw.2⟩

/-- `Body.wellTyped_useV` in the branches of a `find`. -/
theorem Branches.wellTyped_useV (ht : UseVTyped T x M t) :
    ∀ (act : Bool) (bs : Branches S Imp),
      (act = true → ∃ τ, Exp.HasTy T M τ ∧ T.var.lookup x = some τ) →
      bs.WellTyped T → (Branches.useV x M t act bs).WellTyped T
  | _, .nil, _, _ => trivial
  | act, .cons _ _ _ k rest, hact, hw =>
    ⟨hw.1, hw.2.1, hw.2.2.1, Body.wellTyped_useV ht act k hact hw.2.2.2.1,
      Branches.wellTyped_useV ht act rest hact hw.2.2.2.2⟩

end

end UseV

/-- A read of `x` at replication indices has the type of `x`. -/
theorem useVTyped_var (x : Var) (M : Exp S) (cur : List RepIdx) :
    UseVTyped T x M (.var x (cur.map .idx)) := by
  intro τ _ hx
  refine .var ?_ hx
  rw [List.length_map]
  induction cur with
  | nil => exact .nil
  | cons i cur ih => exact .cons (.idx i) ih

/-- `useVar` keeps the oracle sets of a well-typed package well typed. -/
theorem OSet.wellTyped_useV (x : Var) (M : Exp S) :
    ∀ (Q : OSet S Imp I) (cur : List RepIdx), Q.WellTyped T → (Q.useV x M cur).WellTyped T
  | .nil, _, _ => trivial
  | .par Q₁ Q₂, cur, hw => ⟨OSet.wellTyped_useV x M Q₁ cur hw.1, OSet.wellTyped_useV x M Q₂ cur hw.2⟩
  | .repl _ _ Q, _, hw => OSet.wellTyped_useV x M Q _ hw
  | .decl _ _ b _, cur, hw =>
    ⟨hw.1, Body.wellTyped_useV (useVTyped_var x M cur) false b
      (fun h => absurd h Bool.false_ne_true) hw.2.1, hw.2.2⟩

/-- **`useVar` keeps packages well typed.** -/
theorem useVar_wellTyped {x : Var} {M : Exp S} {P P' : Pkg S Imp I} (h : useVar x M P = some P')
    (hw : P.WellTyped T) : P'.WellTyped T := by
  unfold useVar at h
  split_ifs at h
  cases h
  refine ⟨hw.init, hw.cellTys, hw.cells, OSet.wellTyped_useV x M _ [] hw.oracles, fun e he => ?_⟩
  simp only [Pkg.useV, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he
  split
  · exact OSet.wellTyped_useV x M _ _ (hw.sites e' he')
  · exact hw.sites e' he'

end CatCrypt.GameLang
