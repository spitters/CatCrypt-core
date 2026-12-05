/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Local
public import CatCryptCore.GameLang.Pass.Normalize
public import CatCryptCore.GameLang.ArrNilMapSig
public import CatCryptCore.GameLang.Seq
public import CatCryptCore.GameLang.Code

/-!
# Passes along a signature map

The passes `removeAssign`, `inlineLocal`, `normalize`, `moveDown`, `dropDead`, `moveDownE` and
`simplify` commute with a signature map (`CvSig.Map`): the pass at the image of a package is the
image of the pass at the package. Their side conditions read variables, sites, replication indices
and the equality of terms, which a map preserves, since it is injective on function symbols and
type codes. The passes that compare a package with its result (`moveDown`, `dropDead`,
`simplify`) commute with a map that is injective on packages, which a left inverse gives
(`Pkg.mapSig_injective_of_leftInv`); `simplify` does at rule sets related by the map
(`RuleSet.MapRel`).

A step of the checker commutes with the map when the step over the target signature returns the
image of each result of the step over the source signature (`Step.MapsTo`); a sequence of such
steps is accepted at the image of each game where the source sequence is accepted
(`Seq.run_mapSig`). The constructors of `Step` with this property proved here are
`removeAssign`, `inlineLocal`, `exactHop`, `moveDown`, `dropDead`, `moveDownE`, `simplify` and
`cert`.

## Main results

* `Exp.subst_mapSig`, `Body.rmA_mapSig`, `Pkg.mapBody_mapSig`, `Pkg.allDecl_mapSig` — the
  substitution and the map of bodies along a signature map.
* `Pkg.assignOf_mapSig`, `Pkg.locB_mapSig`, `Body.raOk_mapSig`, `Body.ilB_mapSig` — the side
  conditions along a signature map.
* `removeAssign_mapSig`, `inlineLocal_mapSig`, `normalize_mapSig`, `moveDown_mapSig`,
  `dropDead_mapSig`, `moveDownE_mapSig`, `simplify_mapSig` — the passes along a signature map.
* `Exp.matchP_mapSig`, `Exp.inst_mapSig`, `RuleSet.step_mapSig`, `Exp.rw_mapSig`,
  `Body.simp_mapSig` — matching, instantiation and rewriting along a signature map.
* `Step.run_mapSig`, `Seq.run_mapSig`, `Seq.run_of_mapSig_eq` — the checker along a signature map.
* `Step.mapsTo_removeAssign`, `Step.mapsTo_inlineLocal`, `Step.mapsTo_exactHop`,
  `Step.mapsTo_moveDown`, `Step.mapsTo_dropDead`, `Step.mapsTo_moveDownE`,
  `Step.mapsTo_simplify`, `Step.mapsTo_cert` — steps that commute with a signature map.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S S' : CvSig} (m : CvSig.Map S S')

/-! ## Terms and patterns -/

/-- Terms are mapped injectively. -/
theorem Exp.mapSig_injective : Function.Injective (Exp.mapSig m) :=
  fun a b h => Exp.mapSig_inj m a b h

/-- Equality of mapped terms. -/
theorem Exp.mapSig_eq_iff (a b : Exp S) : a.mapSig m = b.mapSig m ↔ a = b :=
  (Exp.mapSig_injective m).eq_iff

/-- Equality of mapped lists of terms. -/
theorem Exp.mapSigList_eq_iff (a b : List (Exp S)) :
    Exp.mapSigList m a = Exp.mapSigList m b ↔ a = b :=
  ⟨Exp.mapSigList_inj m a b, fun h => h ▸ rfl⟩

/-- The replication indices `cur` as terms are their own image. -/
theorem Exp.mapSigList_idx (cur : List RepIdx) :
    Exp.mapSigList m (cur.map (Exp.idx (S := S))) = cur.map Exp.idx := by
  induction cur with
  | nil => rfl
  | cons i cur ih => simp only [List.map_cons, Exp.mapSigList, Exp.mapSig, ih]

/-- Comparison of a mapped list of terms with the replication indices `cur`. -/
theorem Exp.mapSigList_beq_idx (ix : List (Exp S)) (cur : List RepIdx) :
    (Exp.mapSigList m ix == cur.map Exp.idx) = (ix == cur.map Exp.idx) := by
  rw [← Exp.mapSigList_idx m cur]
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Exp.mapSigList_eq_iff]

mutual

theorem Exp.noDef_mapSig (x : Var) : ∀ e : Exp S, (e.mapSig m).noDef x = e.noDef x
  | .var _ ix => by simp only [Exp.mapSig, Exp.noDef, Exp.noDefList_mapSig x ix]
  | .idx _ => rfl
  | .cell _ => rfl
  | .isDef _ ix => by simp only [Exp.mapSig, Exp.noDef, Exp.noDefList_mapSig x ix]
  | .app _ args => by simp only [Exp.mapSig, Exp.noDef, Exp.noDefList_mapSig x args]

theorem Exp.noDefList_mapSig (x : Var) :
    ∀ es : List (Exp S), Exp.noDefList x (Exp.mapSigList m es) = Exp.noDefList x es
  | [] => rfl
  | e :: es => by
    simp only [Exp.mapSigList, Exp.noDefList, Exp.noDef_mapSig x e, Exp.noDefList_mapSig x es]

end

mutual

theorem Exp.readsCell_mapSig (c : CellId) : ∀ e : Exp S, (e.mapSig m).readsCell c = e.readsCell c
  | .var _ ix => by simp only [Exp.mapSig, Exp.readsCell, Exp.readsCellList_mapSig c ix]
  | .idx _ => rfl
  | .cell _ => rfl
  | .isDef _ ix => by simp only [Exp.mapSig, Exp.readsCell, Exp.readsCellList_mapSig c ix]
  | .app _ args => by simp only [Exp.mapSig, Exp.readsCell, Exp.readsCellList_mapSig c args]

theorem Exp.readsCellList_mapSig (c : CellId) :
    ∀ es : List (Exp S), Exp.readsCellList c (Exp.mapSigList m es) = Exp.readsCellList c es
  | [] => rfl
  | e :: es => by
    simp only [Exp.mapSigList, Exp.readsCellList, Exp.readsCell_mapSig c e,
      Exp.readsCellList_mapSig c es]

end

mutual

theorem Exp.closedIn_mapSig (V : List Var) : ∀ e : Exp S, (e.mapSig m).closedIn V = e.closedIn V
  | .var _ ix => by
    simp only [Exp.mapSig, Exp.closedIn, Exp.mapSigList_eq_map, List.isEmpty_map]
  | .idx _ => rfl
  | .cell _ => rfl
  | .isDef _ _ => rfl
  | .app _ args => by simp only [Exp.mapSig, Exp.closedIn, Exp.closedInList_mapSig V args]

theorem Exp.closedInList_mapSig (V : List Var) :
    ∀ es : List (Exp S), Exp.closedInList V (Exp.mapSigList m es) = Exp.closedInList V es
  | [] => rfl
  | e :: es => by
    simp only [Exp.mapSigList, Exp.closedInList, Exp.closedIn_mapSig V e,
      Exp.closedInList_mapSig V es]

end

mutual

theorem Exp.locOk_mapSig (X : List Var) (cur : List RepIdx) (L : List Var) :
    ∀ e : Exp S, (e.mapSig m).locOk X cur L = e.locOk X cur L
  | .var _ ix => by
    simp only [Exp.mapSig, Exp.locOk, locRd, Exp.mapSigList_beq_idx,
      Exp.locOkList_mapSig X cur L ix]
  | .idx _ => rfl
  | .cell _ => rfl
  | .isDef _ ix => by
    simp only [Exp.mapSig, Exp.locOk, locRd, Exp.mapSigList_beq_idx,
      Exp.locOkList_mapSig X cur L ix]
  | .app _ args => by simp only [Exp.mapSig, Exp.locOk, Exp.locOkList_mapSig X cur L args]

theorem Exp.locOkList_mapSig (X : List Var) (cur : List RepIdx) (L : List Var) :
    ∀ es : List (Exp S), Exp.locOkList X cur L (Exp.mapSigList m es) = Exp.locOkList X cur L es
  | [] => rfl
  | e :: es => by
    simp only [Exp.mapSigList, Exp.locOkList, Exp.locOk_mapSig X cur L e,
      Exp.locOkList_mapSig X cur L es]

end

/-- The read check of a term along a signature map. -/
theorem locRd_mapSig (X : List Var) (cur : List RepIdx) (L : List Var) (x : Var)
    (ix : List (Exp S)) : locRd X cur L x (Exp.mapSigList m ix) = locRd X cur L x ix := by
  simp only [locRd, Exp.mapSigList_beq_idx]

/-- **Substitution along a signature map**, for substitutions that commute with the map. -/
theorem Exp.subst_mapSig (σ : Var → List (Exp S) → Exp S) (τ : RepIdx → Exp S)
    (σ' : Var → List (Exp S') → Exp S') (τ' : RepIdx → Exp S')
    (hσ : ∀ x ix, σ' x (Exp.mapSigList m ix) = (σ x ix).mapSig m)
    (hτ : ∀ i, τ' i = (τ i).mapSig m) :
    ∀ e : Exp S, (e.mapSig m).subst σ' τ' = (e.subst σ τ).mapSig m := by
  intro e
  have hl : ∀ es : List (Exp S), (∀ e ∈ es, (e.mapSig m).subst σ' τ' = (e.subst σ τ).mapSig m) →
      Exp.substList σ' τ' (Exp.mapSigList m es) = Exp.mapSigList m (Exp.substList σ τ es) := by
    intro es h
    simp only [Exp.substList_eq_map, Exp.mapSigList_eq_map, List.map_map]
    exact List.map_congr_left fun e he => h e he
  induction e using Exp.rec (motive_2 := fun es =>
    ∀ e ∈ es, (e.mapSig m).subst σ' τ' = (e.subst σ τ).mapSig m) with
  | var x ix ih => simp only [Exp.mapSig, Exp.subst, hl ix ih, hσ]
  | idx i => simp only [Exp.mapSig, Exp.subst, hτ]
  | cell c => rfl
  | isDef x ix ih => simp only [Exp.mapSig, Exp.subst, hl ix ih]
  | app f args ih => simp only [Exp.mapSig, Exp.subst, hl args ih]
  | nil => grind
  | cons a es ihe ihes => grind

/-- Substitution in lists of terms along a signature map. -/
theorem Exp.substList_mapSig (σ : Var → List (Exp S) → Exp S) (τ : RepIdx → Exp S)
    (σ' : Var → List (Exp S') → Exp S') (τ' : RepIdx → Exp S')
    (hσ : ∀ x ix, σ' x (Exp.mapSigList m ix) = (σ x ix).mapSig m)
    (hτ : ∀ i, τ' i = (τ i).mapSig m) (es : List (Exp S)) :
    Exp.substList σ' τ' (Exp.mapSigList m es) = Exp.mapSigList m (Exp.substList σ τ es) := by
  simp only [Exp.substList_eq_map, Exp.mapSigList_eq_map, List.map_map]
  exact List.map_congr_left fun e _ => Exp.subst_mapSig m σ τ σ' τ' hσ hτ e

/-- The substitution of `removeAssign` commutes with a signature map. -/
theorem raSubst_mapSig (x : Var) (M : Exp S) (y : Var) (ix : List (Exp S)) :
    raSubst x (M.mapSig m) y (Exp.mapSigList m ix) = (raSubst x M y ix).mapSig m := by
  unfold raSubst
  split <;> rfl

/-- Substitution of `removeAssign` along a signature map. -/
theorem Exp.subst_raSubst_mapSig (x : Var) (M e : Exp S) :
    (e.mapSig m).subst (raSubst x (M.mapSig m)) .idx = (e.subst (raSubst x M) .idx).mapSig m :=
  Exp.subst_mapSig m _ Exp.idx _ Exp.idx (raSubst_mapSig m x M) (fun _ => rfl) e

/-- Substitution of `removeAssign` in lists of terms along a signature map. -/
theorem Exp.substList_raSubst_mapSig (x : Var) (M : Exp S) (es : List (Exp S)) :
    Exp.substList (raSubst x (M.mapSig m)) .idx (Exp.mapSigList m es) =
      Exp.mapSigList m (Exp.substList (raSubst x M) .idx es) :=
  Exp.substList_mapSig m _ Exp.idx _ Exp.idx (raSubst_mapSig m x M) (fun _ => rfl) es

mutual

theorem Pat.occurs_mapSig (x : Var) : ∀ p : Pat S, (p.mapSig m).occurs x = p.occurs x
  | .var _ _ => rfl
  | .app _ ps => by simp only [Pat.mapSig, Pat.occurs, Pat.occursList_mapSig x ps]
  | .eq e => by simp only [Pat.mapSig, Pat.occurs, Exp.occurs_mapSig]

theorem Pat.occursList_mapSig (x : Var) :
    ∀ ps : List (Pat S), Pat.occursList x (Pat.mapSigList m ps) = Pat.occursList x ps
  | [] => rfl
  | p :: ps => by
    simp only [Pat.mapSigList, Pat.occursList, Pat.occurs_mapSig x p, Pat.occursList_mapSig x ps]

end

/-- Occurrences in a mapped list of patterns. -/
theorem Pat.any_occurs_mapSigList (x : Var) (ps : List (Pat S)) :
    (Pat.mapSigList m ps).any (Pat.occurs x) = ps.any (Pat.occurs x) := by
  rw [← Pat.occursList_eq_any, ← Pat.occursList_eq_any, Pat.occursList_mapSig]

/-- The check of `Pat.offX` on a mapped pattern. -/
theorem Pat.offX_mapSig (X : List Var) (p : Pat S) : (p.mapSig m).offX X = p.offX X := by
  simp only [Pat.offX, Pat.occurs_mapSig]

/-- The check of `Pat.offX` on a mapped list of patterns. -/
theorem Pat.all_offX_mapSigList (X : List Var) (ps : List (Pat S)) :
    (Pat.mapSigList m ps).all (Pat.offX X) = ps.all (Pat.offX X) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [Pat.mapSigList, List.all_cons, Pat.offX_mapSig, ih]

/-! ## Bodies -/

variable {Imp : ImpSig S} {Imp' : ImpSig S'} (mi : ImpSig.Map m Imp Imp')

/-- The facts of the definedness tests of a mapped branch. -/
theorem Facts.any_mapSig (x : Var) (defd : List (Var × List (Exp S))) :
    (Facts.mapSig m defd).any (fun d => d.1 == x || Exp.occursList x d.2) =
      defd.any (fun d => d.1 == x || Exp.occursList x d.2) := by
  simp only [Facts.mapSig, List.any_map, mapFact, Function.comp_def, Exp.occursList_mapSig]

mutual

theorem Body.rmA_mapSig (x : Var) (M : Exp S) :
    ∀ b : Body S Imp, (b.mapSig m mi).rmA x (M.mapSig m) = (b.rmA x M).mapSig m mi
  | .ret ms _ => by simp only [Body.mapSig, Body.rmA, Exp.substList_raSubst_mapSig]
  | .yield => rfl
  | .abort _ => rfl
  | .sample _ _ k => by simp only [Body.mapSig, Body.rmA, Body.rmA_mapSig x M k]
  | .assign y e k => by
    by_cases h : y = x
    · simp only [Body.mapSig, Body.rmA, h, ↓reduceIte, Body.rmA_mapSig x M k]
    · simp only [Body.mapSig, Body.rmA, h, ↓reduceIte, Exp.subst_raSubst_mapSig,
        Body.rmA_mapSig x M k]
  | .letPat _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.rmA, Exp.subst_raSubst_mapSig, Body.rmA_mapSig x M k₁,
      Body.rmA_mapSig x M k₂]
  | .setCell _ _ k => by
    simp only [Body.mapSig, Body.rmA, Exp.subst_raSubst_mapSig, Body.rmA_mapSig x M k]
  | .ite _ k₁ k₂ => by
    simp only [Body.mapSig, Body.rmA, Exp.subst_raSubst_mapSig, Body.rmA_mapSig x M k₁,
      Body.rmA_mapSig x M k₂]
  | .find bs k => by
    simp only [Body.mapSig, Body.rmA, Branches.rmA_mapSig x M bs, Body.rmA_mapSig x M k]
  | .event _ _ k => by
    simp only [Body.mapSig, Body.rmA, Exp.substList_raSubst_mapSig, Body.rmA_mapSig x M k]
  | .insert _ _ k => by
    simp only [Body.mapSig, Body.rmA, Exp.substList_raSubst_mapSig, Body.rmA_mapSig x M k]
  | .get _ _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.rmA, Body.rmA_mapSig x M k₁, Body.rmA_mapSig x M k₂]
  | .call _ _ _ k => by
    simp only [Body.mapSig, Body.rmA, Exp.substList_raSubst_mapSig, Body.rmA_mapSig x M k]
  | .hybrid _ _ b₁ b₀ => by
    simp only [Body.mapSig, Body.rmA, Body.rmA_mapSig x M b₁, Body.rmA_mapSig x M b₀]

theorem Branches.rmA_mapSig (x : Var) (M : Exp S) :
    ∀ bs : Branches S Imp,
      Branches.rmA x (M.mapSig m) (bs.mapSig m mi) = (Branches.rmA x M bs).mapSig m mi
  | .nil => rfl
  | .cons _ _ _ k rest => by
    simp only [Branches.mapSig, Branches.rmA, Body.rmA_mapSig x M k, Branches.rmA_mapSig x M rest]

end

mutual

theorem Body.assignOf_mapSig (x : Var) :
    ∀ b : Body S Imp, (b.mapSig m mi).assignOf x = (b.assignOf x).map (Exp.mapSig m)
  | .ret .. => rfl
  | .yield => rfl
  | .abort _ => rfl
  | .assign y _ k => by
    by_cases h : y = x
    · simp [Body.mapSig, Body.assignOf, h]
    · simp only [Body.mapSig, Body.assignOf, h, ↓reduceIte, Body.assignOf_mapSig x k]
  | .sample _ _ k | .setCell _ _ k | .event _ _ k | .insert _ _ k | .call _ _ _ k => by
    simp only [Body.mapSig, Body.assignOf, Body.assignOf_mapSig x k]
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.assignOf, Body.assignOf_mapSig x k₁, Body.assignOf_mapSig x k₂,
      Option.map_or]
  | .find bs k => by
    simp only [Body.mapSig, Body.assignOf, Branches.assignOf_mapSig x bs, Body.assignOf_mapSig x k,
      Option.map_or]

theorem Branches.assignOf_mapSig (x : Var) :
    ∀ bs : Branches S Imp,
      Branches.assignOf x (bs.mapSig m mi) = (Branches.assignOf x bs).map (Exp.mapSig m)
  | .nil => rfl
  | .cons _ _ _ k rest => by
    simp only [Branches.mapSig, Branches.assignOf, Body.assignOf_mapSig x k,
      Branches.assignOf_mapSig x rest, Option.map_or]

end

/-- Comparison of mapped terms. -/
theorem Exp.decide_mapSig_eq (a b : Exp S) : decide (a.mapSig m = b.mapSig m) = decide (a = b) := by
  simp only [Exp.mapSig_eq_iff]

mutual

theorem Body.raOk_mapSig (x : Var) (M : Exp S) :
    ∀ b : Body S Imp, (b.mapSig m mi).raOk x (M.mapSig m) = b.raOk x M
  | .ret ms _ => by simp only [Body.mapSig, Body.raOk, Exp.noDefList_mapSig]
  | .yield => rfl
  | .abort _ => rfl
  | .sample _ _ k => by simp only [Body.mapSig, Body.raOk, Body.raOk_mapSig x M k]
  | .assign y e k => by
    by_cases h : y = x
    · simp only [Body.mapSig, Body.raOk, h, ↓reduceIte, Exp.decide_mapSig_eq,
        Body.raOk_mapSig x M k]
    · simp only [Body.mapSig, Body.raOk, h, ↓reduceIte, Exp.noDef_mapSig, Body.raOk_mapSig x M k]
  | .letPat _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.raOk, Pat.occurs_mapSig, Pat.vars_mapSig, Exp.noDef_mapSig,
      Body.raOk_mapSig x M k₁, Body.raOk_mapSig x M k₂]
  | .setCell _ _ k => by
    simp only [Body.mapSig, Body.raOk, Exp.noDef_mapSig, Body.raOk_mapSig x M k]
  | .ite _ k₁ k₂ => by
    simp only [Body.mapSig, Body.raOk, Exp.noDef_mapSig, Body.raOk_mapSig x M k₁,
      Body.raOk_mapSig x M k₂]
  | .find bs k => by
    simp only [Body.mapSig, Body.raOk, Branches.raOk_mapSig x M bs, Body.raOk_mapSig x M k]
  | .event _ _ k | .insert _ _ k => by
    simp only [Body.mapSig, Body.raOk, Exp.noDefList_mapSig, Body.raOk_mapSig x M k]
  | .get _ _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.raOk, Pat.any_occurs_mapSigList, Pat.varsList_mapSig,
      Exp.occurs_mapSig, Body.raOk_mapSig x M k₁, Body.raOk_mapSig x M k₂]
  | .call _ _ _ k => by
    simp only [Body.mapSig, Body.raOk, Exp.noDefList_mapSig, Body.raOk_mapSig x M k]
  | .hybrid _ _ b₁ b₀ => by
    simp only [Body.mapSig, Body.raOk, Body.raOk_mapSig x M b₁, Body.raOk_mapSig x M b₀]

theorem Branches.raOk_mapSig (x : Var) (M : Exp S) :
    ∀ bs : Branches S Imp, Branches.raOk x (M.mapSig m) (bs.mapSig m mi) = Branches.raOk x M bs
  | .nil => rfl
  | .cons _ _ _ k rest => by
    simp only [Branches.mapSig, Branches.raOk, Facts.any_mapSig, Exp.occurs_mapSig,
      Body.raOk_mapSig x M k, Branches.raOk_mapSig x M rest]

end

/-- The index variables of the branch conditions of mapped branches. -/
theorem Branches.query_all_fst_mapSig (p : List (Var × ParamId) → Bool) :
    ∀ bs : Branches S Imp,
      ((bs.mapSig m mi).query.all fun br => p br.1) = bs.query.all fun br => p br.1
  | .nil => rfl
  | .cons _ _ _ _ rest => by
    simp only [Branches.mapSig, Branches.query, List.all_cons,
      Branches.query_all_fst_mapSig p rest]

/-- The side condition of `inlineLocal` on a mapped list of terms. -/
theorem Exp.ilOkList_mapSig (x : Var) (act : Bool) (es : List (Exp S)) :
    Exp.ilOkList x act (Exp.mapSigList m es) = Exp.ilOkList x act es := by
  simp only [Exp.ilOkList, Exp.noDefList_mapSig, Exp.occursList_mapSig]

/-- The side condition of `inlineLocal` on a mapped term. -/
theorem Exp.ilOk_mapSig (x : Var) (act : Bool) (e : Exp S) :
    (e.mapSig m).ilOk x act = e.ilOk x act := by
  simp only [Exp.ilOk, Exp.noDef_mapSig, Exp.occurs_mapSig]

mutual

theorem Body.ilB_mapSig (x : Var) (M : Exp S) :
    ∀ (act : Bool) (b : Body S Imp), (b.mapSig m mi).ilB x (M.mapSig m) act = b.ilB x M act
  | _, .ret ms _ => by simp only [Body.mapSig, Body.ilB, Exp.ilOkList_mapSig]
  | _, .yield => rfl
  | _, .abort _ => rfl
  | act, .sample _ _ k => by
    simp only [Body.mapSig, Body.ilB, Exp.occurs_mapSig, Body.ilB_mapSig x M _ k]
  | act, .assign y e k => by
    by_cases h : y = x
    · simp only [Body.mapSig, Body.ilB, h, ↓reduceIte, Exp.decide_mapSig_eq,
        Body.ilB_mapSig x M _ k]
    · simp only [Body.mapSig, Body.ilB, h, ↓reduceIte, Exp.ilOk_mapSig, Exp.occurs_mapSig,
        Body.ilB_mapSig x M _ k]
  | act, .letPat _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.ilB, Pat.occurs_mapSig, Pat.vars_mapSig, Exp.ilOk_mapSig,
      Exp.occurs_mapSig, Body.ilB_mapSig x M _ k₁, Body.ilB_mapSig x M _ k₂]
  | act, .setCell _ _ k => by
    simp only [Body.mapSig, Body.ilB, Exp.ilOk_mapSig, Exp.readsCell_mapSig,
      Body.ilB_mapSig x M _ k]
  | act, .ite _ k₁ k₂ => by
    simp only [Body.mapSig, Body.ilB, Exp.ilOk_mapSig, Body.ilB_mapSig x M _ k₁,
      Body.ilB_mapSig x M _ k₂]
  | act, .find bs k => by
    simp only [Body.mapSig, Body.ilB, Branches.raOk_mapSig, Exp.occurs_mapSig,
      Branches.ilB_mapSig x M _ bs, Body.ilB_mapSig x M _ k]
    rw [Branches.query_all_fst_mapSig m mi (fun us => us.all fun u => !Exp.occurs u.1 M)]
  | act, .event _ _ k | act, .insert _ _ k => by
    simp only [Body.mapSig, Body.ilB, Exp.ilOkList_mapSig, Body.ilB_mapSig x M _ k]
  | act, .get _ _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.ilB, Pat.any_occurs_mapSigList, Pat.varsList_mapSig,
      Exp.occurs_mapSig, Body.ilB_mapSig x M _ k₁, Body.ilB_mapSig x M _ k₂]
  | _, .call .. => rfl
  | act, .hybrid _ _ b₁ b₀ => by
    simp only [Body.mapSig, Body.ilB, Body.ilB_mapSig x M _ b₁, Body.ilB_mapSig x M _ b₀]

theorem Branches.ilB_mapSig (x : Var) (M : Exp S) :
    ∀ (act : Bool) (bs : Branches S Imp),
      Branches.ilB x (M.mapSig m) act (bs.mapSig m mi) = Branches.ilB x M act bs
  | _, .nil => rfl
  | act, .cons _ _ _ k rest => by
    simp only [Branches.mapSig, Branches.ilB, Body.ilB_mapSig x M _ k,
      Branches.ilB_mapSig x M _ rest]

end

/-- The read check of a mapped branch condition. -/
theorem FindBr.locOk_mapSig (X : List Var) (cur : List RepIdx) (L : List Var)
    (us : List (Var × ParamId)) (defd : List (Var × List (Exp S))) (c : Exp S) :
    FindBr.locOk X cur L (us, Facts.mapSig m defd, c.mapSig m) =
      FindBr.locOk X cur L (us, defd, c) := by
  simp only [FindBr.locOk, Facts.mapSig, List.all_map, mapFact, Function.comp_def, locRd_mapSig,
    Exp.locOkList_mapSig, Exp.locOk_mapSig]

mutual

theorem Body.locB_mapSig (X : List Var) (cur : List RepIdx) :
    ∀ (L : List Var) (b : Body S Imp), (b.mapSig m mi).locB X cur L = b.locB X cur L
  | _, .ret ms _ => by simp only [Body.mapSig, Body.locB, Exp.locOkList_mapSig]
  | _, .yield => rfl
  | _, .abort _ => rfl
  | _, .sample _ _ k => by simp only [Body.mapSig, Body.locB, Body.locB_mapSig X cur _ k]
  | _, .assign _ _ k => by
    simp only [Body.mapSig, Body.locB, Exp.locOk_mapSig, Body.locB_mapSig X cur _ k]
  | _, .letPat _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.locB, Exp.locOk_mapSig, Pat.offX_mapSig,
      Body.locB_mapSig X cur _ k₁, Body.locB_mapSig X cur _ k₂]
  | _, .setCell _ _ k => by
    simp only [Body.mapSig, Body.locB, Exp.locOk_mapSig, Body.locB_mapSig X cur _ k]
  | _, .ite _ k₁ k₂ => by
    simp only [Body.mapSig, Body.locB, Exp.locOk_mapSig, Body.locB_mapSig X cur _ k₁,
      Body.locB_mapSig X cur _ k₂]
  | _, .find bs k => by
    simp only [Body.mapSig, Body.locB, Branches.locB_mapSig X cur _ bs, Body.locB_mapSig X cur _ k]
  | _, .event _ _ k | _, .insert _ _ k | _, .call _ _ _ k => by
    simp only [Body.mapSig, Body.locB, Exp.locOkList_mapSig, Body.locB_mapSig X cur _ k]
  | _, .get _ _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.locB, Pat.all_offX_mapSigList, Exp.locOk_mapSig,
      Body.locB_mapSig X cur _ k₁, Body.locB_mapSig X cur _ k₂]
  | _, .hybrid _ _ b₁ b₀ => by
    simp only [Body.mapSig, Body.locB, Body.locB_mapSig X cur _ b₁, Body.locB_mapSig X cur _ b₀]

theorem Branches.locB_mapSig (X : List Var) (cur : List RepIdx) :
    ∀ (L : List Var) (bs : Branches S Imp),
      Branches.locB X cur L (bs.mapSig m mi) = Branches.locB X cur L bs
  | _, .nil => rfl
  | _, .cons _ _ _ k rest => by
    simp only [Branches.mapSig, Branches.locB, FindBr.locOk_mapSig, Body.locB_mapSig X cur _ k,
      Branches.locB_mapSig X cur _ rest]

end

/-! ## Oracle sets and packages -/

variable {I I' : CvIface} (mo : I.Orc → I'.Orc)

/-- **Bodies mapped along a signature map**, for a map of bodies that commutes with it. -/
theorem OSet.mapBody_mapSig (T : Body S Imp → Body S Imp) (T' : Body S' Imp' → Body S' Imp')
    (hT : ∀ b, T' (b.mapSig m mi) = (T b).mapSig m mi) :
    ∀ Q : OSet S Imp I, (Q.mapSig m mi mo).mapBody T' = (Q.mapBody T).mapSig m mi mo
  | .nil => rfl
  | .par Q₁ Q₂ => by
    simp only [OSet.mapSig, OSet.mapBody, OSet.mapBody_mapSig T T' hT Q₁,
      OSet.mapBody_mapSig T T' hT Q₂]
  | .repl _ _ Q => by simp only [OSet.mapSig, OSet.mapBody, OSet.mapBody_mapSig T T' hT Q]
  | .decl _ _ b _ => by simp only [OSet.mapSig, OSet.mapBody, hT]

/-- **Packages with their bodies mapped along a signature map.** -/
theorem Pkg.mapBody_mapSig (T : Body S Imp → Body S Imp) (T' : Body S' Imp' → Body S' Imp')
    (hT : ∀ b, T' (b.mapSig m mi) = (T b).mapSig m mi) (P : Pkg S Imp I) :
    (P.mapSig m mi mo).mapBody T' = (P.mapBody T).mapSig m mi mo := by
  simp only [Pkg.mapSig, Pkg.mapBody, OSet.mapBody_mapSig m mi mo T T' hT, List.map_map,
    Function.comp_def]

/-- Declarations of an oracle set along a signature map. -/
theorem OSet.allDecl_mapSig (p : List (Var × S.Ty) → Body S Imp → List (Exp S) → Bool)
    (p' : List (Var × S'.Ty) → Body S' Imp' → List (Exp S') → Bool)
    (hp : ∀ xs b g, p' (xs.map (mapTyPair m)) (b.mapSig m mi) (Exp.mapSigList m g) = p xs b g) :
    ∀ Q : OSet S Imp I, (Q.mapSig m mi mo).allDecl p' = Q.allDecl p
  | .nil => rfl
  | .par Q₁ Q₂ => by
    simp only [OSet.mapSig, OSet.allDecl, OSet.allDecl_mapSig p p' hp Q₁,
      OSet.allDecl_mapSig p p' hp Q₂]
  | .repl _ _ Q => by simp only [OSet.mapSig, OSet.allDecl, OSet.allDecl_mapSig p p' hp Q]
  | .decl _ _ _ _ => by simp only [OSet.mapSig, OSet.allDecl, hp]

/-- **Declarations of a package along a signature map.** -/
theorem Pkg.allDecl_mapSig (p : List (Var × S.Ty) → Body S Imp → List (Exp S) → Bool)
    (p' : List (Var × S'.Ty) → Body S' Imp' → List (Exp S') → Bool)
    (hp : ∀ xs b g, p' (xs.map (mapTyPair m)) (b.mapSig m mi) (Exp.mapSigList m g) = p xs b g)
    (P : Pkg S Imp I) : (P.mapSig m mi mo).allDecl p' = P.allDecl p := by
  simp only [Pkg.mapSig, Pkg.allDecl, OSet.allDecl_mapSig m mi mo p p' hp, List.all_map,
    Function.comp_def]

theorem OSet.assignOf_mapSig (x : Var) :
    ∀ Q : OSet S Imp I, (Q.mapSig m mi mo).assignOf x = (Q.assignOf x).map (Exp.mapSig m)
  | .nil => rfl
  | .par Q₁ Q₂ => by
    simp only [OSet.mapSig, OSet.assignOf, OSet.assignOf_mapSig x Q₁, OSet.assignOf_mapSig x Q₂,
      Option.map_or]
  | .repl _ _ Q => by simp only [OSet.mapSig, OSet.assignOf, OSet.assignOf_mapSig x Q]
  | .decl _ _ b _ => by simp only [OSet.mapSig, OSet.assignOf, Body.assignOf_mapSig]

/-- The first definition of a variable in a mapped package. -/
theorem Pkg.assignOf_mapSig (x : Var) (P : Pkg S Imp I) :
    (P.mapSig m mi mo).assignOf x = (P.assignOf x).map (Exp.mapSig m) := by
  simp only [Pkg.mapSig, Pkg.assignOf, OSet.assignOf_mapSig, List.findSome?_map,
    Function.comp_def, Option.map_or]
  congr 1
  induction P.sites with
  | nil => rfl
  | cons e l ih =>
    simp only [List.findSome?_cons]
    cases e.2.assignOf x <;> simp [ih]

theorem OSet.retIdxs_mapSig :
    ∀ (cur : List RepIdx) (Q : OSet S Imp I), (Q.mapSig m mi mo).retIdxs cur = Q.retIdxs cur
  | _, .nil => rfl
  | _, .par Q₁ Q₂ => by
    simp only [OSet.mapSig, OSet.retIdxs, OSet.retIdxs_mapSig _ Q₁, OSet.retIdxs_mapSig _ Q₂]
  | _, .repl _ _ Q => by simp only [OSet.mapSig, OSet.retIdxs, OSet.retIdxs_mapSig _ Q]
  | _, .decl _ _ b _ => by simp only [OSet.mapSig, OSet.retIdxs, Body.retSites_mapSig]

/-- The returns of a mapped package with their replication indices. -/
theorem Pkg.retIdxs_mapSig (P : Pkg S Imp I) : (P.mapSig m mi mo).retIdxs = P.retIdxs := by
  simp only [Pkg.retIdxs, Pkg.mapSig, List.foldl_map, OSet.retIdxs_mapSig]

/-- The replication indices of a site of a mapped package. -/
theorem Pkg.siteIdx_mapSig (P : Pkg S Imp I) (s : Site) :
    (P.mapSig m mi mo).siteIdx s = P.siteIdx s := by
  simp only [Pkg.siteIdx, Pkg.retIdxs_mapSig]

theorem OSet.locB_mapSig (X : List Var) :
    ∀ (cur : List RepIdx) (Q : OSet S Imp I), (Q.mapSig m mi mo).locB X cur = Q.locB X cur
  | _, .nil => rfl
  | _, .par Q₁ Q₂ => by
    simp only [OSet.mapSig, OSet.locB, OSet.locB_mapSig X _ Q₁, OSet.locB_mapSig X _ Q₂]
  | _, .repl _ _ Q => by simp only [OSet.mapSig, OSet.locB, OSet.locB_mapSig X _ Q]
  | _, .decl _ xs b _ => by
    simp only [OSet.mapSig, OSet.locB, Body.locB_mapSig, map_fst_mapTyPair]

/-- **The check of call-local variables along a signature map.** -/
theorem Pkg.locB_mapSig (X : List Var) (P : Pkg S Imp I) :
    (P.mapSig m mi mo).locB X = P.locB X := by
  simp only [Pkg.locB, Pkg.siteIdx_mapSig]
  simp only [Pkg.mapSig, List.all_map, Function.comp_def, OSet.locB_mapSig]

/-! ## Passes -/

/-- **`removeAssign` along a signature map.** -/
theorem removeAssign_mapSig (x : Var) (P : Pkg S Imp I) :
    removeAssign x (P.mapSig m mi mo) = (removeAssign x P).map (Pkg.mapSig m mi mo) := by
  unfold removeAssign
  rw [Pkg.assignOf_mapSig]
  cases P.assignOf x with
  | none => rfl
  | some M =>
    have hD : (P.mapSig m mi mo).allDecl (raDeclOk x (M.mapSig m)) = P.allDecl (raDeclOk x M) :=
      Pkg.allDecl_mapSig m mi mo _ _ (fun xs b g => by
        simp only [raDeclOk, List.any_map, mapTyPair, Function.comp_def, Body.raOk_mapSig,
          Exp.mapSigList_eq_map, List.all_map, Exp.occurs_mapSig]) P
    have hV : (P.mapSig m mi mo).init.map Prod.fst = P.init.map Prod.fst :=
      map_fst_mapTyPair m P.init
    simp only [Option.map_some, hD, hV, Exp.closedIn_mapSig]
    split <;> simp [Pkg.mapBody_mapSig m mi mo _ _ (Body.rmA_mapSig m mi x M)]

/-- **`inlineLocal` along a signature map.** -/
theorem inlineLocal_mapSig (x : Var) (P : Pkg S Imp I) :
    inlineLocal x (P.mapSig m mi mo) = (inlineLocal x P).map (Pkg.mapSig m mi mo) := by
  unfold inlineLocal
  rw [Pkg.assignOf_mapSig]
  cases P.assignOf x with
  | none => rfl
  | some M =>
    have hD : (P.mapSig m mi mo).allDecl (ilDeclOk x (M.mapSig m)) = P.allDecl (ilDeclOk x M) :=
      Pkg.allDecl_mapSig m mi mo _ _ (fun xs b g => by
        simp only [ilDeclOk, List.any_map, mapTyPair, Function.comp_def, Body.ilB_mapSig,
          Exp.mapSigList_eq_map, List.all_map, Exp.occurs_mapSig]) P
    have hI : ((P.mapSig m mi mo).init.all fun y => y.1 != x) = P.init.all fun y => y.1 != x := by
      simp only [Pkg.mapSig, List.all_map, mapTyPair, Function.comp_def]
    simp only [Option.map_some, hD, hI, Exp.occurs_mapSig, Pkg.wfB_mapSig, Pkg.locB_mapSig]
    split <;> simp [Pkg.mapBody_mapSig m mi mo _ _ (Body.rmA_mapSig m mi x M)]

/-! ## Normalization -/

/-- A step of the inlining stage along a signature map. -/
theorem inlineStep_mapSig (P : Pkg S Imp I) (x : Var) :
    inlineStep (P.mapSig m mi mo) x = (inlineStep P x).mapSig m mi mo := by
  unfold inlineStep
  rw [removeAssign_mapSig]
  cases removeAssign x P with
  | none => rfl
  | some P' =>
    simp only [Option.map_some, Pkg.wfB_mapSig, Pkg.arrNilB_mapSig]
    split_ifs <;> rfl

/-- The inlining stage along a signature map. -/
theorem inlineAll_mapSig (P : Pkg S Imp I) :
    inlineAll (P.mapSig m mi mo) = (inlineAll P).mapSig m mi mo := by
  unfold inlineAll
  rw [Pkg.allDefs_mapSig]
  generalize P.allDefs = xs
  induction xs generalizing P with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, inlineStep_mapSig, ih]

section Rw

variable {f : Body S Imp → Option (Body S Imp)} {f' : Body S' Imp' → Option (Body S' Imp')}

/-- A partial node map tried at a mapped body, for node maps that commute with the map. -/
theorem tryNode_mapSig (hf : ∀ b, f' (b.mapSig m mi) = (f b).map (Body.mapSig m mi))
    (b : Body S Imp) : tryNode f' (b.mapSig m mi) = (tryNode f b).mapSig m mi := by
  unfold tryNode
  rw [hf]
  cases f b <;> rfl

mutual

/-- **The bottom-up rewrite of a body along a signature map**, for node maps that commute with
the map. -/
theorem Body.rw_mapSig (hf : ∀ b, f' (b.mapSig m mi) = (f b).map (Body.mapSig m mi)) :
    ∀ b : Body S Imp, (b.mapSig m mi).rw f' = (b.rw f).mapSig m mi
  | .ret ms s => tryNode_mapSig m mi hf (.ret ms s)
  | .yield => tryNode_mapSig m mi hf .yield
  | .abort e => tryNode_mapSig m mi hf (.abort e)
  | .sample x t k => by
    simp only [Body.mapSig, Body.rw, Body.rw_mapSig hf k]
    exact tryNode_mapSig m mi hf (.sample x t (k.rw f))
  | .assign x e k => by
    simp only [Body.mapSig, Body.rw, Body.rw_mapSig hf k]
    exact tryNode_mapSig m mi hf (.assign x e (k.rw f))
  | .letPat p e k₁ k₂ => by
    simp only [Body.mapSig, Body.rw, Body.rw_mapSig hf k₁, Body.rw_mapSig hf k₂]
    exact tryNode_mapSig m mi hf (.letPat p e (k₁.rw f) (k₂.rw f))
  | .setCell c e k => by
    simp only [Body.mapSig, Body.rw, Body.rw_mapSig hf k]
    exact tryNode_mapSig m mi hf (.setCell c e (k.rw f))
  | .ite c k₁ k₂ => by
    simp only [Body.mapSig, Body.rw, Body.rw_mapSig hf k₁, Body.rw_mapSig hf k₂]
    exact tryNode_mapSig m mi hf (.ite c (k₁.rw f) (k₂.rw f))
  | .find bs k => by
    simp only [Body.mapSig, Body.rw, Branches.rw_mapSig hf bs, Body.rw_mapSig hf k]
    exact tryNode_mapSig m mi hf (.find (Branches.rw f bs) (k.rw f))
  | .event e ms k => by
    simp only [Body.mapSig, Body.rw, Body.rw_mapSig hf k]
    exact tryNode_mapSig m mi hf (.event e ms (k.rw f))
  | .insert t ms k => by
    simp only [Body.mapSig, Body.rw, Body.rw_mapSig hf k]
    exact tryNode_mapSig m mi hf (.insert t ms (k.rw f))
  | .get t ps c k₁ k₂ => by
    simp only [Body.mapSig, Body.rw, Body.rw_mapSig hf k₁, Body.rw_mapSig hf k₂]
    exact tryNode_mapSig m mi hf (.get t ps c (k₁.rw f) (k₂.rw f))
  | .call xs q ms k => by
    simp only [Body.mapSig, Body.rw, Body.rw_mapSig hf k]
    exact tryNode_mapSig m mi hf (.call xs q ms (k.rw f))
  | .hybrid i n b₁ b₀ => by
    simp only [Body.mapSig, Body.rw, Body.rw_mapSig hf b₁, Body.rw_mapSig hf b₀]
    exact tryNode_mapSig m mi hf (.hybrid i n (b₁.rw f) (b₀.rw f))

/-- The bottom-up rewrite of the branches of a `find` along a signature map. -/
theorem Branches.rw_mapSig (hf : ∀ b, f' (b.mapSig m mi) = (f b).map (Body.mapSig m mi)) :
    ∀ bs : Branches S Imp, Branches.rw f' (bs.mapSig m mi) = (Branches.rw f bs).mapSig m mi
  | .nil => rfl
  | .cons _ _ _ k rest => by
    simp only [Branches.mapSig, Branches.rw, Body.rw_mapSig hf k, Branches.rw_mapSig hf rest]

end

end Rw

/-- A draw inserted into a mapped body. -/
theorem Body.insDraw_mapSig (x : Var) (t : S.Ty) :
    ∀ b : Body S Imp, (b.mapSig m mi).insDraw x (m.ty t) = (b.insDraw x t).mapSig m mi
  | .sample y u k => by
    simp only [Body.mapSig, Body.insDraw]
    split_ifs <;> simp only [Body.mapSig, Body.insDraw_mapSig x t k]
  | .assign y e k => by
    simp only [Body.mapSig, Body.insDraw, Exp.occurs_mapSig]
    split_ifs <;> simp only [Body.mapSig, Body.insDraw_mapSig x t k]
  | .ret .. | .yield | .abort _ | .letPat .. | .setCell .. | .ite .. | .find .. | .event ..
  | .insert .. | .get .. | .call .. | .hybrid .. => rfl

/-- An assignment inserted into a mapped body. -/
theorem Body.insAssign_mapSig (x : Var) (e : Exp S) :
    ∀ b : Body S Imp, (b.mapSig m mi).insAssign x (e.mapSig m) = (b.insAssign x e).mapSig m mi
  | .sample y u k => by
    simp only [Body.mapSig, Body.insAssign, Exp.occurs_mapSig]
    split_ifs <;> simp only [Body.mapSig, Body.insAssign_mapSig x e k]
  | .assign y e' k => by
    simp only [Body.mapSig, Body.insAssign, Exp.occurs_mapSig]
    split_ifs <;> simp only [Body.mapSig, Body.insAssign_mapSig x e k]
  | .ret .. | .yield | .abort _ | .letPat .. | .setCell .. | .ite .. | .find .. | .event ..
  | .insert .. | .get .. | .call .. | .hybrid .. => rfl

/-- The node map of the sorting stage along a signature map. -/
theorem Body.sortNode_mapSig (b : Body S Imp) :
    (b.mapSig m mi).sortNode = b.sortNode.map (Body.mapSig m mi) := by
  cases b with
  | sample x t k => simp only [Body.mapSig, Body.sortNode, Body.insDraw_mapSig, Option.map_some]
  | assign x e k => simp only [Body.mapSig, Body.sortNode, Body.insAssign_mapSig, Option.map_some]
  | _ => rfl

/-- The sorting stage along a signature map. -/
theorem Pkg.sortBodies_mapSig (P : Pkg S Imp I) :
    (P.mapSig m mi mo).sortBodies = P.sortBodies.mapSig m mi mo :=
  Pkg.mapBody_mapSig m mi mo _ _ (Body.rw_mapSig m mi (Body.sortNode_mapSig m mi)) P

/-- **`normalize` along a signature map.** -/
theorem normalize_mapSig (P : Pkg S Imp I) :
    normalize (P.mapSig m mi mo) = (normalize P).mapSig m mi mo := by
  rw [normalize, normalize, inlineAll_mapSig, Pkg.sortBodies_mapSig]

/-! ## Moving and dropping binders -/

mutual

/-- Occurrences of a variable in a mapped body. -/
theorem Body.occurs_mapSig (x : Var) : ∀ b : Body S Imp, (b.mapSig m mi).occurs x = b.occurs x
  | .ret ms _ => by simp only [Body.mapSig, Body.occurs, Exp.occursList_mapSig]
  | .yield => rfl
  | .abort _ => rfl
  | .sample _ _ k => by simp only [Body.mapSig, Body.occurs, Body.occurs_mapSig x k]
  | .assign _ _ k => by
    simp only [Body.mapSig, Body.occurs, Exp.occurs_mapSig, Body.occurs_mapSig x k]
  | .letPat _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.occurs, Pat.occurs_mapSig, Exp.occurs_mapSig,
      Body.occurs_mapSig x k₁, Body.occurs_mapSig x k₂]
  | .setCell _ _ k => by
    simp only [Body.mapSig, Body.occurs, Exp.occurs_mapSig, Body.occurs_mapSig x k]
  | .ite _ k₁ k₂ => by
    simp only [Body.mapSig, Body.occurs, Exp.occurs_mapSig, Body.occurs_mapSig x k₁,
      Body.occurs_mapSig x k₂]
  | .find bs k => by
    simp only [Body.mapSig, Body.occurs, Branches.occurs_mapSig x bs, Body.occurs_mapSig x k]
  | .event _ _ k | .insert _ _ k | .call _ _ _ k => by
    simp only [Body.mapSig, Body.occurs, Exp.occursList_mapSig, Body.occurs_mapSig x k]
  | .get _ _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.occurs, Pat.any_occurs_mapSigList, Exp.occurs_mapSig,
      Body.occurs_mapSig x k₁, Body.occurs_mapSig x k₂]
  | .hybrid _ _ b₁ b₀ => by
    simp only [Body.mapSig, Body.occurs, Body.occurs_mapSig x b₁, Body.occurs_mapSig x b₀]

/-- Occurrences of a variable in mapped branches. -/
theorem Branches.occurs_mapSig (x : Var) :
    ∀ bs : Branches S Imp, Branches.occurs x (bs.mapSig m mi) = Branches.occurs x bs
  | .nil => rfl
  | .cons _ _ _ k rest => by
    simp only [Branches.mapSig, Branches.occurs, Facts.any_mapSig, Exp.occurs_mapSig,
      Body.occurs_mapSig x k, Branches.occurs_mapSig x rest]

end

mutual

/-- `Body.dropD` along a signature map. -/
theorem Body.dropD_mapSig (xs : List Var) :
    ∀ b : Body S Imp, (b.mapSig m mi).dropD xs = (b.dropD xs).mapSig m mi
  | .ret .. | .yield | .abort _ => rfl
  | .sample _ _ k => by
    simp only [Body.mapSig, Body.dropD, Body.occurs_mapSig, Body.dropD_mapSig xs k]
    split_ifs <;> rfl
  | .assign _ _ k => by
    simp only [Body.mapSig, Body.dropD, Body.occurs_mapSig, Body.dropD_mapSig xs k]
    split_ifs <;> rfl
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.dropD, Body.dropD_mapSig xs k₁, Body.dropD_mapSig xs k₂]
  | .setCell _ _ k | .event _ _ k | .insert _ _ k | .call _ _ _ k => by
    simp only [Body.mapSig, Body.dropD, Body.dropD_mapSig xs k]
  | .find bs k => by
    simp only [Body.mapSig, Body.dropD, Branches.dropD_mapSig xs bs, Body.dropD_mapSig xs k]

/-- `Branches.dropD` along a signature map. -/
theorem Branches.dropD_mapSig (xs : List Var) :
    ∀ bs : Branches S Imp, Branches.dropD xs (bs.mapSig m mi) = (Branches.dropD xs bs).mapSig m mi
  | .nil => rfl
  | .cons _ _ _ k rest => by
    simp only [Branches.mapSig, Branches.dropD, Body.dropD_mapSig xs k,
      Branches.dropD_mapSig xs rest]

end

mutual

/-- `Body.mvD` along a signature map. -/
theorem Body.mvD_mapSig (xs : List Var) :
    ∀ b : Body S Imp, (b.mapSig m mi).mvD xs = (b.mvD xs).mapSig m mi
  | .ret .. | .yield | .abort _ => rfl
  | .sample x t k => by
    have ih := Body.mvD_mapSig xs k
    cases k with
    | ite c k₁ k₂ =>
      simp only [Body.mapSig, Body.mvD, Exp.occurs_mapSig, Body.mvD_mapSig xs k₁,
        Body.mvD_mapSig xs k₂]
      split_ifs <;> rfl
    | _ => exact congrArg (Body.sample x (m.ty t)) ih
  | .assign x e k => by
    have ih := Body.mvD_mapSig xs k
    cases k with
    | ite c k₁ k₂ =>
      simp only [Body.mapSig, Body.mvD, Exp.occurs_mapSig, Body.mvD_mapSig xs k₁,
        Body.mvD_mapSig xs k₂]
      split_ifs <;> rfl
    | _ => exact congrArg (Body.assign x (e.mapSig m)) ih
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.mvD, Body.mvD_mapSig xs k₁, Body.mvD_mapSig xs k₂]
  | .setCell _ _ k | .event _ _ k | .insert _ _ k | .call _ _ _ k => by
    simp only [Body.mapSig, Body.mvD, Body.mvD_mapSig xs k]
  | .find bs k => by
    simp only [Body.mapSig, Body.mvD, Branches.mvD_mapSig xs bs, Body.mvD_mapSig xs k]

/-- `Branches.mvD` along a signature map. -/
theorem Branches.mvD_mapSig (xs : List Var) :
    ∀ bs : Branches S Imp, Branches.mvD xs (bs.mapSig m mi) = (Branches.mvD xs bs).mapSig m mi
  | .nil => rfl
  | .cons _ _ _ k rest => by
    simp only [Branches.mapSig, Branches.mvD, Body.mvD_mapSig xs k, Branches.mvD_mapSig xs rest]

end

section Inj

variable (hinj : Function.Injective (Pkg.mapSig m mi mo : Pkg S Imp I → Pkg S' Imp' I'))
include hinj

/-- **`moveDown` along a signature map** that is injective on packages. -/
theorem moveDown_mapSig (xs : List Var) (P : Pkg S Imp I) :
    moveDown xs (P.mapSig m mi mo) = (moveDown xs P).map (Pkg.mapSig m mi mo) := by
  have h : (P.mapSig m mi mo).mapBody (Body.mvD xs) = (P.mapBody (Body.mvD xs)).mapSig m mi mo :=
    Pkg.mapBody_mapSig m mi mo _ _ (Body.mvD_mapSig m mi xs) P
  unfold moveDown
  simp only [h, hinj.eq_iff]
  split_ifs <;> rfl

/-- **`dropDead` along a signature map** that is injective on packages. -/
theorem dropDead_mapSig (xs : List Var) (P : Pkg S Imp I) :
    dropDead xs (P.mapSig m mi mo) = (dropDead xs P).map (Pkg.mapSig m mi mo) := by
  have h : (P.mapSig m mi mo).mapBody (Body.dropD xs) =
      (P.mapBody (Body.dropD xs)).mapSig m mi mo :=
    Pkg.mapBody_mapSig m mi mo _ _ (Body.dropD_mapSig m mi xs) P
  have hG : (P.mapSig m mi mo).allDecl (guardOffX xs) = P.allDecl (guardOffX xs) :=
    Pkg.allDecl_mapSig m mi mo _ _ (fun _ _ g => by
      simp only [guardOffX, Exp.mapSigList_eq_map, List.all_map, Function.comp_def,
        Exp.occurs_mapSig]) P
  have hI : ((P.mapSig m mi mo).init.all fun y => !xs.contains y.1) =
      P.init.all fun y => !xs.contains y.1 := by
    simp only [Pkg.mapSig, List.all_map, mapTyPair, Function.comp_def]
  unfold dropDead
  simp only [h, ne_eq, hinj.eq_iff, Pkg.wfB_mapSig, Pkg.locB_mapSig, hG, hI]
  split_ifs <;> rfl

/-- **`moveDownE` along a signature map** that is injective on packages. -/
theorem moveDownE_mapSig (xs : List Var) (P : Pkg S Imp I) :
    moveDownE xs (P.mapSig m mi mo) = (moveDownE xs P).map (Pkg.mapSig m mi mo) := by
  unfold moveDownE
  rw [moveDown_mapSig m mi mo hinj]
  cases moveDown xs P with
  | none => rfl
  | some P' => exact dropDead_mapSig m mi mo hinj xs P'

end Inj

/-! ## Guards -/

/-- Guards of an oracle set mapped along a signature map, by a map of guards that commutes with
it. -/
theorem OSet.mapGuard_mapSig {T : List (Exp S) → List (Exp S)}
    {T' : List (Exp S') → List (Exp S')}
    (hT : ∀ g, T' (Exp.mapSigList m g) = Exp.mapSigList m (T g)) :
    ∀ Q : OSet S Imp I, (Q.mapSig m mi mo).mapGuard T' = (Q.mapGuard T).mapSig m mi mo
  | .nil => rfl
  | .par Q₁ Q₂ => by
    simp only [OSet.mapSig, OSet.mapGuard, OSet.mapGuard_mapSig hT Q₁,
      OSet.mapGuard_mapSig hT Q₂]
  | .repl _ _ Q => by simp only [OSet.mapSig, OSet.mapGuard, OSet.mapGuard_mapSig hT Q]
  | .decl .. => by simp only [OSet.mapSig, OSet.mapGuard, hT]

/-- Guards of a package mapped along a signature map, by a map of guards that commutes with
it. -/
theorem Pkg.mapGuard_mapSig {T : List (Exp S) → List (Exp S)}
    {T' : List (Exp S') → List (Exp S')}
    (hT : ∀ g, T' (Exp.mapSigList m g) = Exp.mapSigList m (T g)) (P : Pkg S Imp I) :
    (P.mapSig m mi mo).mapGuard T' = (P.mapGuard T).mapSig m mi mo := by
  simp only [Pkg.mapSig, Pkg.mapGuard, OSet.mapGuard_mapSig m mi mo hT, List.map_map,
    Function.comp_def]

/-! ## Facts of a path and bindings of metavariables -/

/-- Facts of a path along a signature map. -/
def PathFacts.mapSig (F : PathFacts S) : PathFacts S' :=
  F.map fun cb => (cb.1.mapSig m, cb.2)

/-- A binding of metavariables along a signature map. -/
def bindMapSig (θ : List (Var × Exp S)) : List (Var × Exp S') :=
  θ.map fun p => (p.1, p.2.mapSig m)

/-- Unfolding of `PathFacts.mapSig` at a list with a head. -/
theorem PathFacts.mapSig_cons (cb : Exp S × Bool) (F : PathFacts S) :
    PathFacts.mapSig m (cb :: F) = (cb.1.mapSig m, cb.2) :: PathFacts.mapSig m F := by
  simp only [PathFacts.mapSig, List.map_cons]

/-- A mapped fact is a mapped fact of the path exactly when it is a fact of the path. -/
theorem PathFacts.mem_mapSig (F : PathFacts S) (c : Exp S) (b : Bool) :
    (c.mapSig m, b) ∈ PathFacts.mapSig m F ↔ (c, b) ∈ F := by
  have hinj : Function.Injective fun cb : Exp S × Bool => (cb.1.mapSig m, cb.2) :=
    fun a a' h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Exp.mapSig_injective m h.1) h.2
  unfold PathFacts.mapSig
  exact List.mem_map_of_injective (a := (c, b)) hinj

/-- A test of every mapped fact of a path. -/
theorem PathFacts.all_mapSig (F : PathFacts S) (p : Exp S' × Bool → Bool) :
    (PathFacts.mapSig m F).all p = F.all fun cb => p (cb.1.mapSig m, cb.2) := by
  simp only [PathFacts.mapSig, List.all_map, Function.comp_def]

/-- The lookup of a metavariable in a mapped binding. -/
theorem lookup_bindMapSig (θ : List (Var × Exp S)) (x : Var) :
    (bindMapSig m θ).lookup x = (θ.lookup x).map (Exp.mapSig m) := by
  induction θ with
  | nil => rfl
  | cons p θ ih =>
    simp only [bindMapSig, List.map_cons, List.lookup] at ih ⊢
    cases x == p.1 <;> simp_all

/-- The facts that mention no variable of `X`, along a signature map. -/
theorem PathFacts.kill_mapSig (X : List Var) (F : PathFacts S) :
    (PathFacts.mapSig m F).kill X = PathFacts.mapSig m (F.kill X) := by
  simp only [PathFacts.kill, PathFacts.mapSig, List.filter_map, Function.comp_def,
    Exp.occurs_mapSig]

/-- The facts that do not read a cell, along a signature map. -/
theorem PathFacts.killCell_mapSig (c : CellId) (F : PathFacts S) :
    (PathFacts.mapSig m F).killCell c = PathFacts.mapSig m (F.killCell c) := by
  simp only [PathFacts.killCell, PathFacts.mapSig, List.filter_map, Function.comp_def,
    Exp.readsCell_mapSig]

/-- The facts of a `find` branch along a signature map. -/
theorem brFacts_mapSig (F : PathFacts S) (us : List (Var × ParamId))
    (defd : List (Var × List (Exp S))) (c : Exp S) :
    brFacts (PathFacts.mapSig m F) us (Facts.mapSig m defd) (c.mapSig m) =
      PathFacts.mapSig m (brFacts F us defd c) := by
  rw [brFacts, brFacts, PathFacts.kill_mapSig]
  simp only [PathFacts.mapSig, Facts.mapSig, List.map_cons, List.map_append, List.map_map,
    Function.comp_def, mapFact, Exp.mapSig]

/-! ## Matching and instantiation -/

/-- **Matching along a signature map.** -/
theorem Exp.matchP_mapSig (p : Exp S) : ∀ (t : Exp S) (θ : List (Var × Exp S)),
    Exp.matchP (p.mapSig m) (t.mapSig m) (bindMapSig m θ) =
      (Exp.matchP p t θ).map (bindMapSig m) := by
  induction p using Exp.rec (motive_2 := fun ps => ∀ (ts : List (Exp S))
      (θ : List (Var × Exp S)), Exp.matchPList (Exp.mapSigList m ps) (Exp.mapSigList m ts)
        (bindMapSig m θ) = (Exp.matchPList ps ts θ).map (bindMapSig m)) with
  | var x ix ih =>
    intro t θ
    cases ix with
    | nil =>
      simp only [Exp.mapSig, Exp.mapSigList, Exp.matchP, lookup_bindMapSig]
      cases θ.lookup x with
      | none => rfl
      | some u =>
        simp only [Option.map_some, Exp.mapSig_eq_iff]
        split_ifs <;> rfl
    | cons i ix =>
      cases t with
      | var y iy =>
        simp only [Exp.mapSig, Exp.mapSigList, Exp.matchP]
        split_ifs
        · exact ih iy θ
        · rfl
      | _ => rfl
  | idx i => intro t θ; cases t <;> simp [Exp.mapSig, Exp.matchP]
  | cell c => intro t θ; cases t <;> simp [Exp.mapSig, Exp.matchP]
  | isDef x ix ih =>
    intro t θ
    cases t with
    | isDef y iy =>
      simp only [Exp.mapSig, Exp.matchP]
      split_ifs
      · exact ih iy θ
      · rfl
    | _ => rfl
  | app f as ih =>
    intro t θ
    cases t with
    | app g bs =>
      simp only [Exp.mapSig, Exp.matchP, (m.fn_inj).eq_iff]
      split_ifs
      · exact ih bs θ
      · rfl
    | _ => rfl
  | nil => rename_i ts θ; cases ts <;> rfl
  | cons p ps ihp ihps =>
    rename_i ts θ
    cases ts with
    | nil => rfl
    | cons t ts =>
      simp only [Exp.mapSigList, Exp.matchPList, ihp t θ]
      cases Exp.matchP p t θ with
      | none => rfl
      | some θ₁ => exact ihps ts θ₁

/-- **Instantiation along a signature map.** -/
theorem Exp.inst_mapSig (θ : List (Var × Exp S)) (t : Exp S) :
    (t.mapSig m).inst (bindMapSig m θ) = (t.inst θ).mapSig m :=
  Exp.subst_mapSig m (instσ θ) Exp.idx (instσ (bindMapSig m θ)) Exp.idx (fun x ix => by
    cases ix with
    | nil =>
      simp only [Exp.mapSigList, instσ, lookup_bindMapSig]
      cases θ.lookup x <;> rfl
    | cons i ix => rfl) (fun _ => rfl) t

/-- **Matching of premises along a signature map.** -/
theorem Exp.matchPrem_mapSig (F : PathFacts S) : ∀ (ps : PathFacts S) (θ : List (Var × Exp S)),
    Exp.matchPrem (PathFacts.mapSig m F) (PathFacts.mapSig m ps) (bindMapSig m θ) =
      (Exp.matchPrem F ps θ).map (bindMapSig m)
  | [], _ => rfl
  | (p, b) :: ps, θ => by
    have hf : ((PathFacts.mapSig m F).findSome? fun cb =>
          if cb.2 = b then Exp.matchP (p.mapSig m) cb.1 (bindMapSig m θ) else none) =
        (F.findSome? fun cb => if cb.2 = b then Exp.matchP p cb.1 θ else none).map
          (bindMapSig m) := by
      induction F with
      | nil => rfl
      | cons cb F ih =>
        rw [PathFacts.mapSig_cons, List.findSome?_cons, List.findSome?_cons]
        by_cases hb : cb.2 = b
        · simp only [hb, ↓reduceIte, Exp.matchP_mapSig]
          cases Exp.matchP p cb.1 θ with
          | none => exact ih
          | some θ₁ => rfl
        · simp only [hb, ↓reduceIte, ih]
    rw [PathFacts.mapSig_cons, Exp.matchPrem, Exp.matchPrem, hf]
    cases F.findSome? (fun cb => if cb.2 = b then Exp.matchP p cb.1 θ else none) with
    | none => rfl
    | some θ₁ => exact Exp.matchPrem_mapSig F ps θ₁

/-! ## Rule sets and rewriting -/

section Simplify

variable {Sd : Exp S → Exp S → PathFacts S → Prop} {Sd' : Exp S' → Exp S' → PathFacts S' → Prop}

/-- A rule over the target signature is the image of a rule over the source signature: its sides
and its premises are the images of those of the rule. -/
def Rule.MapRel (r : Rule S Sd) (r' : Rule S' Sd') : Prop :=
  r'.lhs = r.lhs.mapSig m ∧ r'.rhs = r.rhs.mapSig m ∧ r'.prem = PathFacts.mapSig m r.prem

/-- **Rule sets related by a signature map**: the rules of `R'` are the images of those of `R`,
in order, and the known terms of `R'` are the images of those of `R`. -/
structure RuleSet.MapRel (R : RuleSet S Sd) (R' : RuleSet S' Sd') : Prop where
  /-- The rules are images of the rules, in order. -/
  rules : List.Forall₂ (Rule.MapRel m) R.rules R'.rules
  /-- The known terms are the images of the known terms. -/
  known : R'.known = PathFacts.mapSig m R.known

variable {R : RuleSet S Sd} {R' : RuleSet S' Sd'} (hR : RuleSet.MapRel m R R')
include hR

/-- Known truth values along a signature map. -/
theorem RuleSet.knows_mapSig (F : PathFacts S) (c : Exp S) (b : Bool) :
    R'.knows (PathFacts.mapSig m F) (c.mapSig m) b = R.knows F c b := by
  simp only [RuleSet.knows, hR.known, PathFacts.mem_mapSig]

/-- **A rewrite at the root by a rule along a signature map.** -/
theorem Rule.apply?_mapSig {r : Rule S Sd} {r' : Rule S' Sd'} (hr : Rule.MapRel m r r')
    (F : PathFacts S) (t : Exp S) :
    r'.apply? R' (PathFacts.mapSig m F) (t.mapSig m) = (r.apply? R F t).map (Exp.mapSig m) := by
  obtain ⟨hl, hrh, hp⟩ := hr
  have hFK : PathFacts.mapSig m F ++ R'.known = PathFacts.mapSig m (F ++ R.known) := by
    rw [hR.known, PathFacts.mapSig, PathFacts.mapSig, PathFacts.mapSig, List.map_append]
  have hm : (Exp.matchP r'.lhs (t.mapSig m) []).bind
        (Exp.matchPrem (PathFacts.mapSig m F ++ R'.known) r'.prem) =
      ((Exp.matchP r.lhs t []).bind (Exp.matchPrem (F ++ R.known) r.prem)).map
        (bindMapSig m) := by
    rw [hl, hp, hFK, show ([] : List (Var × Exp S')) = bindMapSig m [] from rfl,
      Exp.matchP_mapSig]
    cases Exp.matchP r.lhs t [] with
    | none => rfl
    | some θ => exact Exp.matchPrem_mapSig m _ _ θ
  unfold Rule.apply?
  rw [hm]
  cases (Exp.matchP r.lhs t []).bind (Exp.matchPrem (F ++ R.known) r.prem) with
  | none => rfl
  | some θ =>
    simp only [Option.map_some, hl, hrh, hp, Exp.inst_mapSig, Exp.mapSig_eq_iff,
      PathFacts.all_mapSig, RuleSet.knows_mapSig m hR]
    split_ifs <;> rfl

/-- The first rule of a list that applies, along a signature map. -/
theorem findSome?_apply?_mapSig (F : PathFacts S) (t : Exp S) :
    ∀ {rs : List (Rule S Sd)} {rs' : List (Rule S' Sd')}, List.Forall₂ (Rule.MapRel m) rs rs' →
      (rs'.findSome? fun r' => r'.apply? R' (PathFacts.mapSig m F) (t.mapSig m)) =
        (rs.findSome? fun r => r.apply? R F t).map (Exp.mapSig m)
  | _, _, .nil => rfl
  | r :: _, _, .cons hr h => by
    simp only [List.findSome?_cons, Rule.apply?_mapSig m hR hr]
    cases r.apply? R F t with
    | none => exact findSome?_apply?_mapSig F t h
    | some t' => rfl

/-- **A rewrite at the root along a signature map.** -/
theorem RuleSet.step_mapSig (F : PathFacts S) (t : Exp S) :
    R'.step (PathFacts.mapSig m F) (t.mapSig m) = (R.step F t).map (Exp.mapSig m) :=
  findSome?_apply?_mapSig m hR F t hR.rules

omit hR in
/-- The arguments of a mapped term mapped by a map that commutes with the signature map. -/
theorem Exp.mapArgs_mapSig {g : Exp S → Exp S} {g' : Exp S' → Exp S'}
    (hg : ∀ u, g' (u.mapSig m) = (g u).mapSig m) (t : Exp S) :
    (t.mapSig m).mapArgs g' = (t.mapArgs g).mapSig m := by
  have hl : ∀ es : List (Exp S), (Exp.mapSigList m es).map g' = Exp.mapSigList m (es.map g) := by
    intro es
    simp only [Exp.mapSigList_eq_map, List.map_map, Function.comp_def, hg]
  cases t <;> first | rfl | simp only [Exp.mapSig, Exp.mapArgs, hl]

/-- **Rewriting of a term along a signature map.** -/
theorem Exp.rw_mapSig (F : PathFacts S) : ∀ (n : ℕ) (t : Exp S),
    Exp.rw R' (PathFacts.mapSig m F) n (t.mapSig m) = (Exp.rw R F n t).mapSig m
  | 0, _ => rfl
  | n + 1, t => by
    have hA := Exp.mapArgs_mapSig m (fun u => Exp.rw_mapSig F n u) t
    simp only [Exp.rw]
    rw [hA, RuleSet.step_mapSig m hR]
    cases R.step F (t.mapArgs (Exp.rw R F n)) with
    | none => rfl
    | some t₂ => exact Exp.rw_mapSig F n t₂

/-- Rewriting of a mapped list of terms. -/
theorem Exp.mapSigList_rw (F : PathFacts S) (n : ℕ) (es : List (Exp S)) :
    (Exp.mapSigList m es).map (Exp.rw R' (PathFacts.mapSig m F) n) =
      Exp.mapSigList m (es.map (Exp.rw R F n)) := by
  simp only [Exp.mapSigList_eq_map, List.map_map, Function.comp_def, Exp.rw_mapSig m hR]

omit hR

mutual

/-- **Simplification of a body along a signature map.** -/
theorem Body.simp_mapSig (hR : RuleSet.MapRel m R R') (n : ℕ) :
    ∀ (F : PathFacts S) (b : Body S Imp),
    (b.mapSig m mi).simp R' n (PathFacts.mapSig m F) = (b.simp R n F).mapSig m mi
  | F, .ret ms s => by simp only [Body.mapSig, Body.simp, Exp.mapSigList_rw m hR]
  | _, .yield => rfl
  | _, .abort _ => rfl
  | F, .sample x t k => by
    simp only [Body.mapSig, Body.simp, PathFacts.kill_mapSig, Body.simp_mapSig hR n (F.kill [x]) k]
  | F, .assign x e k => by
    simp only [Body.mapSig, Body.simp, PathFacts.kill_mapSig, Exp.rw_mapSig m hR,
      Body.simp_mapSig hR n (F.kill [x]) k]
  | F, .letPat p e k₁ k₂ => by
    simp only [Body.mapSig, Body.simp, Pat.vars_mapSig, PathFacts.kill_mapSig,
      Exp.rw_mapSig m hR, Body.simp_mapSig hR n (F.kill p.vars) k₁, Body.simp_mapSig hR n F k₂]
  | F, .setCell c e k => by
    simp only [Body.mapSig, Body.simp, PathFacts.killCell_mapSig, Exp.rw_mapSig m hR,
      Body.simp_mapSig hR n (F.killCell c) k]
  | F, .ite c k₁ k₂ => by
    have h₁ := Body.simp_mapSig hR n ((Exp.rw R F n c, true) :: F) k₁
    have h₂ := Body.simp_mapSig hR n ((Exp.rw R F n c, false) :: F) k₂
    rw [PathFacts.mapSig_cons] at h₁ h₂
    simp only [Body.mapSig, Body.simp, Exp.rw_mapSig m hR, RuleSet.knows_mapSig m hR]
    split_ifs
    · exact Body.simp_mapSig hR n F k₁
    · exact Body.simp_mapSig hR n F k₂
    · simp only [Body.mapSig, h₁, h₂]
  | F, .find bs k => by
    simp only [Body.mapSig, Body.simp, Branches.simp_mapSig hR n F bs,
      Body.simp_mapSig hR n F k]
  | F, .event e ms k => by
    simp only [Body.mapSig, Body.simp, Exp.mapSigList_rw m hR, Body.simp_mapSig hR n F k]
  | F, .insert t ms k => by
    simp only [Body.mapSig, Body.simp, Exp.mapSigList_rw m hR, Body.simp_mapSig hR n F k]
  | F, .get t ps c k₁ k₂ => by
    have h₁ := Body.simp_mapSig hR n ((c, true) :: F.kill (Pat.varsList ps)) k₁
    rw [PathFacts.mapSig_cons] at h₁
    simp only [Body.mapSig, Body.simp, Pat.varsList_mapSig, PathFacts.kill_mapSig, h₁,
      Body.simp_mapSig hR n F k₂]
  | F, .call xs q ms k => by
    simp only [Body.mapSig, Body.simp, PathFacts.kill_mapSig, Exp.mapSigList_rw m hR,
      Body.simp_mapSig hR n (F.kill xs) k]
  | F, .hybrid i p b₁ b₀ => by
    simp only [Body.mapSig, Body.simp, Body.simp_mapSig hR n F b₁, Body.simp_mapSig hR n F b₀]

/-- Simplification of the branches of a `find` along a signature map. -/
theorem Branches.simp_mapSig (hR : RuleSet.MapRel m R R') (n : ℕ) :
    ∀ (F : PathFacts S) (bs : Branches S Imp),
    Branches.simp R' n (PathFacts.mapSig m F) (bs.mapSig m mi) =
      (Branches.simp R n F bs).mapSig m mi
  | _, .nil => rfl
  | F, .cons us defd c k rest => by
    have h := Body.simp_mapSig hR n (brFacts F us defd c) k
    rw [← brFacts_mapSig] at h
    simp only [Branches.mapSig, Branches.simp, h, Branches.simp_mapSig hR n F rest]

end

include hR

/-- The rewriting of the terms of a guard along a signature map. -/
theorem simpGuard_mapSig (n : ℕ) (g : List (Exp S)) :
    simpGuard R' n (Exp.mapSigList m g) = Exp.mapSigList m (simpGuard R n g) :=
  Exp.mapSigList_rw m hR [] n g

/-- **The simplified package along a signature map.** -/
theorem Pkg.simplified_mapSig (h : SimpHints) (P : Pkg S Imp I) :
    (P.mapSig m mi mo).simplified R' h = (P.simplified R h).mapSig m mi mo := by
  have hB : ∀ b : Body S Imp,
      (b.mapSig m mi).simp R' h.fuel [] = (b.simp R h.fuel []).mapSig m mi :=
    fun b => Body.simp_mapSig m mi hR h.fuel [] b
  rw [Pkg.simplified, Pkg.simplified, Pkg.mapBody_mapSig m mi mo _ _ hB,
    Pkg.mapGuard_mapSig m mi mo (simpGuard_mapSig m hR h.fuel)]

/-- **`simplify` along a signature map** that is injective on packages, at related rule sets. -/
theorem simplify_mapSig
    (hinj : Function.Injective (Pkg.mapSig m mi mo : Pkg S Imp I → Pkg S' Imp' I'))
    (h : SimpHints) (P : Pkg S Imp I) :
    simplify R' h (P.mapSig m mi mo) = (simplify R h P).map (Pkg.mapSig m mi mo) := by
  unfold simplify
  simp only [Pkg.simplified_mapSig m mi mo hR, hinj.eq_iff]
  split_ifs <;> rfl

end Simplify

/-- **Injectivity of a signature map on packages**, from maps inverse on the symbols, the imports
and the oracle names. -/
theorem Pkg.mapSig_injective_of_leftInv {m₂ : CvSig.Map S' S} {mi₂ : ImpSig.Map m₂ Imp' Imp}
    {mo₂ : I'.Orc → I.Orc} (h : MapLeftInv m m₂ mi mi₂) (horc : ∀ o, mo₂ (mo o) = o) :
    Function.Injective (Pkg.mapSig m mi mo : Pkg S Imp I → Pkg S' Imp' I') :=
  Function.LeftInverse.injective (g := Pkg.mapSig m₂ mi₂ mo₂) fun P =>
    Pkg.mapSig_mapSig_of_leftInv h horc P

/-! ## Steps and sequences of the checker -/

section Steps

variable {Sd : Exp S → Exp S → PathFacts S → Prop} {Sd' : Exp S' → Exp S' → PathFacts S' → Prop}

/-- **A step along a signature map**: the step `st'` over the target signature returns the image
of each game the step `st` returns, at the image of the game of `st`. -/
def Step.MapsTo (st : Step S I Sd) (st' : Step S' I' Sd') : Prop :=
  ∀ G G' : Game S I, st.pass G = some G' →
    st'.pass (G.mapSig m (ImpSig.Map.empty m) mo) = some (G'.mapSig m (ImpSig.Map.empty m) mo)

/-- **A step of the checker along a signature map.** -/
theorem Step.run_mapSig {st : Step S I Sd} {st' : Step S' I' Sd'} (h : Step.MapsTo m mo st st')
    {G G' : Game S I} (hr : st.run G = some G') :
    st'.run (G.mapSig m (ImpSig.Map.empty m) mo) =
      some (G'.mapSig m (ImpSig.Map.empty m) mo) := by
  obtain ⟨hp, hw⟩ := Step.run_eq_some hr
  simp only [Step.run, h G G' hp, Option.bind_some, Pkg.wfB_mapSig, hw, ↓reduceIte]

/-- **The checker of a game sequence along a signature map**: a sequence whose steps are related
one by one to the steps of an accepted sequence (`Step.MapsTo`) is accepted at the image of the
first game, with the image of the last game. -/
theorem Seq.run_mapSig : ∀ {ss : List (Step S I Sd)} {ss' : List (Step S' I' Sd')},
    List.Forall₂ (Step.MapsTo m mo) ss ss' → ∀ {G G' : Game S I}, Seq.run ss G = some G' →
      Seq.run ss' (G.mapSig m (ImpSig.Map.empty m) mo) =
        some (G'.mapSig m (ImpSig.Map.empty m) mo)
  | _, _, .nil, _, _, hr => by
    simp only [Seq.run, Option.some.injEq] at hr
    subst hr
    rfl
  | _, _, .cons hs h, _, _, hr => by
    simp only [Seq.run, Option.bind_eq_some_iff] at hr
    obtain ⟨G₁, h₁, h₂⟩ := hr
    simp only [Seq.run, Step.run_mapSig m mo hs h₁, Option.bind_some]
    exact Seq.run_mapSig h h₂

/-- **An accepted sequence at a game equal to an image.** A sequence whose steps are related one
by one to the steps of a sequence accepted from `G₀` to `G₀'` is accepted from every game equal to
the image of `G₀`, with every game equal to the image of `G₀'`. -/
theorem Seq.run_of_mapSig_eq {ss : List (Step S I Sd)} {ss' : List (Step S' I' Sd')}
    (h : List.Forall₂ (Step.MapsTo m mo) ss ss') {G₀ G₀' : Game S I}
    (hr : Seq.run ss G₀ = some G₀') {G G' : Game S' I'}
    (hG : G = G₀.mapSig m (ImpSig.Map.empty m) mo)
    (hG' : G' = G₀'.mapSig m (ImpSig.Map.empty m) mo) :
    Seq.run ss' G = some G' := by
  subst hG hG'
  exact Seq.run_mapSig m mo h hr

/-- `removeAssign` along a signature map. -/
theorem Step.mapsTo_removeAssign (x : Var) :
    Step.MapsTo (Sd := Sd) (Sd' := Sd') m mo (.removeAssign x) (.removeAssign x) := by
  intro G G' h
  simp only [Step.pass] at h ⊢
  rw [removeAssign_mapSig, h]
  rfl

/-- `inlineLocal` along a signature map. -/
theorem Step.mapsTo_inlineLocal (x : Var) :
    Step.MapsTo (Sd := Sd) (Sd' := Sd') m mo (.inlineLocal x) (.inlineLocal x) := by
  intro G G' h
  simp only [Step.pass] at h ⊢
  rw [inlineLocal_mapSig, h]
  rfl

/-- `exactHop` along a signature map, towards the image of the target game. -/
theorem Step.mapsTo_exactHop {H : Game S I} {H' : Game S' I'}
    (hH : H' = H.mapSig m (ImpSig.Map.empty m) mo) :
    Step.MapsTo (Sd := Sd) (Sd' := Sd') m mo (.exactHop H) (.exactHop H') := by
  intro G G' h
  simp only [Step.pass] at h ⊢
  split_ifs at h with hc
  cases h
  obtain ⟨h₁, h₂, h₃⟩ := hc
  subst hH
  rw [ite_eq_left ⟨by rw [Pkg.wfB_mapSig]; exact h₁, by rw [Pkg.wfB_mapSig]; exact h₂,
    by rw [normalize_mapSig, normalize_mapSig, h₃]⟩]

/-- `cert` along a signature map, for certified passes whose passes commute with the map. -/
theorem Step.mapsTo_cert {c : PassCert S I} {c' : PassCert S' I'}
    (h : ∀ G G' : Game S I, c.pass G = some G' →
      c'.pass (G.mapSig m (ImpSig.Map.empty m) mo) =
        some (G'.mapSig m (ImpSig.Map.empty m) mo)) :
    Step.MapsTo (Sd := Sd) (Sd' := Sd') m mo (.cert c) (.cert c') := h

section Inj

variable (hinj : Function.Injective
  (Pkg.mapSig m (ImpSig.Map.empty m) mo : Game S I → Game S' I'))
include hinj

/-- `moveDown` along a signature map that is injective on games. -/
theorem Step.mapsTo_moveDown (xs : List Var) :
    Step.MapsTo (Sd := Sd) (Sd' := Sd') m mo (.moveDown xs) (.moveDown xs) := by
  intro G G' h
  simp only [Step.pass] at h ⊢
  rw [moveDown_mapSig m _ mo hinj, h]
  rfl

/-- `dropDead` along a signature map that is injective on games. -/
theorem Step.mapsTo_dropDead (xs : List Var) :
    Step.MapsTo (Sd := Sd) (Sd' := Sd') m mo (.dropDead xs) (.dropDead xs) := by
  intro G G' h
  simp only [Step.pass] at h ⊢
  rw [dropDead_mapSig m _ mo hinj, h]
  rfl

/-- `moveDownE` along a signature map that is injective on games. -/
theorem Step.mapsTo_moveDownE (xs : List Var) :
    Step.MapsTo (Sd := Sd) (Sd' := Sd') m mo (.moveDownE xs) (.moveDownE xs) := by
  intro G G' h
  simp only [Step.pass] at h ⊢
  rw [moveDownE_mapSig m _ mo hinj, h]
  rfl

/-- `simplify` along a signature map that is injective on games, at related rule sets. -/
theorem Step.mapsTo_simplify {R : RuleSet S Sd} {R' : RuleSet S' Sd'}
    (hR : RuleSet.MapRel m R R') (hs : SimpHints) :
    Step.MapsTo m mo (.simplify R hs) (.simplify R' hs) := by
  intro G G' h
  simp only [Step.pass] at h ⊢
  rw [simplify_mapSig m _ mo hR hinj, h]
  rfl

end Inj

end Steps

end CatCrypt.GameLang
