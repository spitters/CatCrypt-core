/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.ReplaceTyped
public import CatCryptCore.GameLang.Pass.Simplify

/-!
# `simplify` keeps packages well typed

`simplify R h` rewrites the terms of every body and guard by the rules of `R`, under the facts of
their paths, and replaces a test the facts decide by the branch it takes. When every rule keeps
the type of its instances (`RuleSet.TyPreserving`), rewriting keeps the type of a term
(`Exp.hasTy_rw`, an instance of `Exp.rw_inv`), so the simplified package is well typed when the
package is (`simplify_wellTyped`).

## Main results

* `RuleSet.TyPreserving` — rules whose right side has the type of the left side at every
  instance.
* `Exp.hasTyList_map`, `Exp.hasTy_mapArgs`, `Exp.hasTy_rw` — rewriting keeps types.
* `Body.wellTyped_simp`, `Branches.wellTyped_simp` — simplified bodies are well typed.
* `OSet.wellTyped_mapGuard`, `Pkg.wellTyped_mapGuard` — rewritten guards.
* `simplify_wellTyped` — well-typed in, well-typed out, for type-preserving rules.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto.CryptoVerifLogic (CvIface)

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface} {T : TyEnv S}
  {Sd : Exp S → Exp S → PathFacts S → Prop}

/-- **Type-preserving rules**: at every instance whose left side has a type under `T`, the right
side has that type. -/
def RuleSet.TyPreserving (T : TyEnv S) (R : RuleSet S Sd) : Prop :=
  ∀ r ∈ R.rules, ∀ (θ : List (Var × Exp S)) (t : S.Ty), Exp.HasTy T (r.lhs.inst θ) t →
    Exp.HasTy T (r.rhs.inst θ) t

/-- Mapping a list of typed terms by a map that keeps types keeps their types. -/
theorem Exp.hasTyList_map {g : Exp S → Exp S} (hg : ∀ m t, Exp.HasTy T m t → Exp.HasTy T (g m) t) :
    ∀ (ms : List (Exp S)) (ts : List S.Ty), Exp.HasTyList T ms ts →
      Exp.HasTyList T (ms.map g) ts
  | [], _, h => by cases h; exact .nil
  | m :: ms, _, h => by
    cases h with
    | cons hm hms => exact .cons (hg m _ hm) (Exp.hasTyList_map hg ms _ hms)

/-- Mapping the arguments of a typed term by a map that keeps types keeps its type. -/
theorem Exp.hasTy_mapArgs {g : Exp S → Exp S} (hg : ∀ m t, Exp.HasTy T m t → Exp.HasTy T (g m) t)
    (m : Exp S) (t : S.Ty) (h : Exp.HasTy T m t) : Exp.HasTy T (m.mapArgs g) t := by
  cases h with
  | var hix hx =>
    exact .var (by rw [List.length_map]; exact Exp.hasTyList_map hg _ _ hix) hx
  | idx i => exact .idx i
  | cell hc => exact .cell hc
  | isDef hix => exact .isDef (by rw [List.length_map]; exact Exp.hasTyList_map hg _ _ hix)
  | app hargs => exact .app (Exp.hasTyList_map hg _ _ hargs)

section Rewrite

variable {R : RuleSet S Sd} (hR : R.TyPreserving T) (F : PathFacts S)
include hR

/-- A rewrite at the root by a type-preserving rule set keeps the type of a term. -/
theorem RuleSet.hasTy_step {t t' : Exp S} (h : R.step F t = some t') {τ : S.Ty}
    (ht : Exp.HasTy T t τ) : Exp.HasTy T t' τ := by
  obtain ⟨r, hr, ha⟩ := List.exists_of_findSome?_eq_some h
  unfold Rule.apply? at ha
  split at ha
  · rename_i θ _
    split_ifs at ha with hc
    cases ha
    exact hR r hr θ τ (hc.1 ▸ ht)
  · cases ha

/-- **Rewriting by a type-preserving rule set keeps the type of a term**: the instance of
`Exp.rw_inv` at the inclusion of types. -/
theorem Exp.hasTy_rw : ∀ (n : ℕ) (t : Exp S) (τ : S.Ty), Exp.HasTy T t τ →
    Exp.HasTy T (Exp.rw R F n t) τ
  | n, _, τ, h => (Exp.rw_inv (fun _ => True)
    (fun t u => ∀ τ, Exp.HasTy T t τ → Exp.HasTy T u τ) (fun _ _ h => h)
    (fun h₁ h₂ τ h => h₂ τ (h₁ τ h)) (fun _ hs => ⟨trivial, fun _ ht => R.hasTy_step hR F hs ht⟩)
    (fun _ t _ hg => ⟨trivial, fun τ ht => Exp.hasTy_mapArgs (fun _ _ hm => (hg trivial).2 _ hm)
      t τ ht⟩) n trivial).2 τ h

/-- Rewriting keeps the types of a list of terms. -/
theorem Exp.hasTyList_rw (n : ℕ) (ms : List (Exp S)) (ts : List S.Ty)
    (h : Exp.HasTyList T ms ts) : Exp.HasTyList T (ms.map (Exp.rw R F n)) ts :=
  Exp.hasTyList_map (Exp.hasTy_rw hR F n) ms ts h

end Rewrite

section Simp

variable {R : RuleSet S Sd}

/-- Rewritten terms that all have types still all have types. -/
theorem Exp.forall_hasTy_rw (hR : R.TyPreserving T) (n : ℕ) (F : PathFacts S) (ms : List (Exp S))
    (h : ∀ m ∈ ms, ∃ t, Exp.HasTy T m t) : ∀ m ∈ ms.map (Exp.rw R F n), ∃ t, Exp.HasTy T m t := by
  intro m hm
  obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
  obtain ⟨t, ht⟩ := h m' hm'
  exact ⟨t, Exp.hasTy_rw hR F n m' t ht⟩

mutual

/-- **A simplified well-typed body is well typed**, for type-preserving rules. -/
theorem Body.wellTyped_simp (hR : R.TyPreserving T) (n : ℕ) :
    ∀ (F : PathFacts S) (b : Body S Imp), b.WellTyped T →
    (Body.simp R n F b).WellTyped T
  | F, .ret ms _, hw => Exp.forall_hasTy_rw hR n F ms hw
  | _, .yield, _ => trivial
  | _, .abort _, _ => trivial
  | F, .sample _ _ k, hw => ⟨hw.1, Body.wellTyped_simp hR n _ k hw.2⟩
  | F, .assign _ m k, hw => by
    obtain ⟨t, hm, hx⟩ := hw.1
    exact ⟨⟨t, Exp.hasTy_rw hR F n m t hm, hx⟩, Body.wellTyped_simp hR n _ k hw.2⟩
  | F, .letPat _ m k₁ k₂, hw => by
    obtain ⟨t, hp, hm⟩ := hw.1
    exact ⟨⟨t, hp, Exp.hasTy_rw hR F n m t hm⟩, Body.wellTyped_simp hR n _ k₁ hw.2.1,
      Body.wellTyped_simp hR n _ k₂ hw.2.2⟩
  | F, .setCell _ m k, hw => by
    obtain ⟨t, hm, hc⟩ := hw.1
    exact ⟨⟨t, Exp.hasTy_rw hR F n m t hm, hc⟩, Body.wellTyped_simp hR n _ k hw.2⟩
  | F, .ite c k₁ k₂, hw => by
    rw [Body.simp]
    split_ifs
    · exact Body.wellTyped_simp hR n _ k₁ hw.2.1
    · exact Body.wellTyped_simp hR n _ k₂ hw.2.2
    · exact ⟨Exp.hasTy_rw hR F n c _ hw.1, Body.wellTyped_simp hR n _ k₁ hw.2.1,
        Body.wellTyped_simp hR n _ k₂ hw.2.2⟩
  | F, .find bs k, hw => ⟨Branches.wellTyped_simp hR n F bs hw.1, Body.wellTyped_simp hR n F k hw.2⟩
  | F, .event _ ms k, hw => ⟨Exp.forall_hasTy_rw hR n F ms hw.1, Body.wellTyped_simp hR n F k hw.2⟩
  | F, .insert _ ms k, hw =>
    ⟨Exp.hasTyList_rw hR F n ms _ hw.1, Body.wellTyped_simp hR n F k hw.2⟩
  | F, .get _ _ _ k₁ k₂, hw =>
    ⟨hw.1, hw.2.1, Body.wellTyped_simp hR n _ k₁ hw.2.2.1, Body.wellTyped_simp hR n F k₂ hw.2.2.2⟩
  | F, .call _ _ ms k, hw =>
    ⟨Exp.hasTyList_rw hR F n ms _ hw.1, hw.2.1, Body.wellTyped_simp hR n _ k hw.2.2⟩
  | F, .hybrid _ _ b₁ b₀, hw => ⟨Body.wellTyped_simp hR n F b₁ hw.1, Body.wellTyped_simp hR n F b₀ hw.2⟩

/-- **Simplified well-typed branches are well typed**, for type-preserving rules. -/
theorem Branches.wellTyped_simp (hR : R.TyPreserving T) (n : ℕ) :
    ∀ (F : PathFacts S) (bs : Branches S Imp), bs.WellTyped T →
    (Branches.simp R n F bs).WellTyped T
  | _, .nil, _ => trivial
  | F, .cons _ _ _ k rest, hw =>
    ⟨hw.1, hw.2.1, hw.2.2.1, Body.wellTyped_simp hR n _ k hw.2.2.2.1,
      Branches.wellTyped_simp hR n F rest hw.2.2.2.2⟩

end

end Simp

/-- Mapping the guards of a well-typed oracle set by a map that keeps Boolean terms Boolean keeps
it well typed. -/
theorem OSet.wellTyped_mapGuard (g : List (Exp S) → List (Exp S))
    (hg : ∀ cs : List (Exp S), (∀ c ∈ cs, Exp.HasTy T c S.boolTy) →
      ∀ c ∈ g cs, Exp.HasTy T c S.boolTy) :
    ∀ Q : OSet S Imp I, Q.WellTyped T → (Q.mapGuard g).WellTyped T
  | .nil, _ => trivial
  | .par Q₁ Q₂, hw => ⟨OSet.wellTyped_mapGuard g hg Q₁ hw.1, OSet.wellTyped_mapGuard g hg Q₂ hw.2⟩
  | .repl _ _ Q, hw => OSet.wellTyped_mapGuard g hg Q hw
  | .decl _ _ _ cs, hw => ⟨hw.1, hw.2.1, hg cs hw.2.2⟩

/-- Mapping the guards of a well-typed package by a map that keeps Boolean terms Boolean keeps it
well typed. -/
theorem Pkg.wellTyped_mapGuard (g : List (Exp S) → List (Exp S))
    (hg : ∀ cs : List (Exp S), (∀ c ∈ cs, Exp.HasTy T c S.boolTy) →
      ∀ c ∈ g cs, Exp.HasTy T c S.boolTy) {P : Pkg S Imp I} (hw : P.WellTyped T) :
    (P.mapGuard g).WellTyped T where
  init := hw.init
  cellTys := hw.cellTys
  cells := hw.cells
  oracles := OSet.wellTyped_mapGuard g hg _ hw.oracles
  sites e he := by
    simp only [Pkg.mapGuard, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact OSet.wellTyped_mapGuard g hg _ (hw.sites e' he')

/-- **`simplify` keeps packages well typed**, for type-preserving rules. -/
theorem simplify_wellTyped {R : RuleSet S Sd} (hR : R.TyPreserving T) {h : SimpHints}
    {P P' : Pkg S Imp I} (hs : simplify R h P = some P') (hw : P.WellTyped T) :
    P'.WellTyped T := by
  unfold simplify at hs
  split_ifs at hs
  cases hs
  refine Pkg.wellTyped_mapGuard _ (fun cs hcs c hc => ?_)
    (Pkg.wellTyped_mapBody _ (Body.wellTyped_simp hR h.fuel []) hw)
  obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
  exact Exp.hasTy_rw hR [] h.fuel c' _ (hcs c' hc')

end CatCrypt.GameLang
