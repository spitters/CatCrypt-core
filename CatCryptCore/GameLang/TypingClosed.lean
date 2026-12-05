/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Typing
public import CatCryptCore.GameLang.SigMapWF

/-!
# The type checker at a closed instance

A game over a signature with free parameters is not evaluated by `decide`. When its syntax is the
image under a signature map of a game over a closed instance of the signature, its type check is
the type check of that game (`Pkg.typeCheck_mapSig`), which the kernel evaluates, as for the
well-formedness check (`Pkg.wfB_mapSig`, core `GameLang/SigMapClosed.lean`). A package equal to the
image of a package that passes the type checker under the types it infers is well typed under the
types it infers (`Pkg.wellTyped_of_mapSig_eq`).

## Main results

* `Body.typeCheck_mapSig`, `Branches.typeCheck_mapSig`, `OSet.typeCheck_mapSig`,
  `Pkg.typeCheck_mapSig` — the type checker along an injective signature map.
* `Pkg.wellTyped_of_mapSig_eq` — the image of a package passing the type checker is well typed.
* `typeCheck_closed` — the tactic closing `P.WellTyped P.tyEnv` from a closed instance.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto.CryptoVerifLogic (CvIface)

variable {S S' : CvSig} (m : CvSig.Map S S') {Imp : ImpSig S} {Imp' : ImpSig S'}
  (mi : ImpSig.Map m Imp Imp') (T : TyEnv S)

/-- Every mapped optional type code is present exactly when the original is. -/
theorem all_isSome_map_optMap (l : List (Option S.Ty)) :
    (l.map (Option.map m.ty)).all Option.isSome = l.all Option.isSome := by
  simp [List.all_map, Function.comp_def]

mutual

/-- **The type checker of bodies along an injective signature map.** -/
theorem Body.typeCheck_mapSig : ∀ b : Body S Imp,
    (b.mapSig m mi).typeCheck (T.mapSig m) = b.typeCheck T
  | .ret ms _ => by
    simp only [Body.mapSig, Body.typeCheck, Exp.retCheck, Exp.tyList_mapSig, all_isSome_map_optMap]
  | .yield => rfl
  | .abort _ => rfl
  | .sample x t k => by
    simp only [Body.mapSig, Body.typeCheck, TyEnv.var_lookup_mapSig, m.optMap_beq_some,
      Body.typeCheck_mapSig k]
  | .assign x e k => by
    simp only [Body.mapSig, Body.typeCheck, Exp.ty?_mapSig, Option.isSome_map,
      TyEnv.var_lookup_mapSig, m.optMap_beq, Body.typeCheck_mapSig k]
  | .letPat p e k₁ k₂ => by
    simp only [Body.mapSig, Body.typeCheck, Exp.ty?_mapSig, Pat.ty?_mapSig, Option.isSome_map,
      m.optMap_beq, Body.typeCheck_mapSig k₁, Body.typeCheck_mapSig k₂]
  | .setCell c e k => by
    simp only [Body.mapSig, Body.typeCheck, Exp.ty?_mapSig, Option.isSome_map,
      TyEnv.cell_lookup_mapSig, m.optMap_beq, Body.typeCheck_mapSig k]
  | .ite c k₁ k₂ => by
    simp only [Body.mapSig, Body.typeCheck, Exp.ty?_mapSig, m.boolTy_eq, m.optMap_beq_some,
      Body.typeCheck_mapSig k₁, Body.typeCheck_mapSig k₂]
  | .find bs k => by
    simp only [Body.mapSig, Body.typeCheck, Branches.typeCheck_mapSig bs, Body.typeCheck_mapSig k]
  | .event _ ms k => by
    simp only [Body.mapSig, Body.typeCheck, Exp.tyList_mapSig, all_isSome_map_optMap,
      Body.typeCheck_mapSig k]
  | .insert t ms k => by
    simp only [Body.mapSig, Body.typeCheck, Exp.tyList_mapSig, m.tblTy_tbl, m.map_some_map,
      m.listMap_beq, Body.typeCheck_mapSig k]
  | .get t ps c k₁ k₂ => by
    simp only [Body.mapSig, Body.typeCheck, Pat.tyList_mapSig, Exp.ty?_mapSig, m.tblTy_tbl,
      m.map_some_map, m.listMap_beq, m.boolTy_eq, m.optMap_beq_some, Body.typeCheck_mapSig k₁,
      Body.typeCheck_mapSig k₂]
  | .call xs q ms k => by
    have hx : xs.map (fun x => (T.mapSig m).var.lookup x) =
        (xs.map fun x => T.var.lookup x).map (Option.map m.ty) := by
      simp [TyEnv.var_lookup_mapSig, Function.comp_def]
    simp only [Body.mapSig, Body.typeCheck, Exp.tyList_mapSig, mi.argTy_op, mi.resTy_op,
      m.map_some_map, m.listMap_beq, hx, Body.typeCheck_mapSig k]
  | .hybrid _ _ b₁ b₀ => by
    simp only [Body.mapSig, Body.typeCheck, Body.typeCheck_mapSig b₁, Body.typeCheck_mapSig b₀]

/-- **The type checker of branches along an injective signature map.** -/
theorem Branches.typeCheck_mapSig : ∀ bs : Branches S Imp,
    (bs.mapSig m mi).typeCheck (T.mapSig m) = bs.typeCheck T
  | .nil => rfl
  | .cons us defd c k rest => by
    have hd : ∀ d : Var × List (Exp S),
        (Exp.tyList (T.mapSig m) (mapFact m d).2 ==
          List.replicate (mapFact m d).2.length (some (m.ty S.idxTy))) =
        (Exp.tyList T d.2 == List.replicate d.2.length (some S.idxTy)) := by
      intro d
      simp only [mapFact, Exp.tyList_mapSig, Exp.length_mapSigList, m.replicate_some,
        m.listMap_beq]
    simp only [Branches.mapSig, Branches.typeCheck, TyEnv.var_lookup_mapSig, m.idxTy_eq,
      m.optMap_beq_some, Facts.mapSig, List.all_map, Function.comp_def, hd, Exp.ty?_mapSig,
      m.boolTy_eq, Body.typeCheck_mapSig k, Branches.typeCheck_mapSig rest]

end

variable {I I' : CvIface} (mo : I.Orc → I'.Orc)

/-- **The type checker of oracle sets along an injective signature map.** -/
theorem OSet.typeCheck_mapSig : ∀ Q : OSet S Imp I,
    (Q.mapSig m mi mo).typeCheck (T.mapSig m) = Q.typeCheck T
  | .nil => rfl
  | .par Q₁ Q₂ => by
    simp only [OSet.mapSig, OSet.typeCheck, OSet.typeCheck_mapSig Q₁, OSet.typeCheck_mapSig Q₂]
  | .repl _ _ Q => by simp only [OSet.mapSig, OSet.typeCheck, OSet.typeCheck_mapSig Q]
  | .decl _ xs b g => by
    simp only [OSet.mapSig, OSet.typeCheck, List.all_map, Function.comp_def, mapTyPair,
      TyEnv.var_lookup_mapSig, m.optMap_beq_some, Body.typeCheck_mapSig, Exp.mapSigList_eq_map,
      Exp.ty?_mapSig, m.boolTy_eq]

/-- **The type checker of packages along an injective signature map.** -/
theorem Pkg.typeCheck_mapSig (P : Pkg S Imp I) :
    (P.mapSig m mi mo).typeCheck (T.mapSig m) = P.typeCheck T := by
  have hfind : ∀ c : CellId,
      ((P.mapSig m mi mo).cells.find? (·.1 == c)).map (·.2.1) =
        ((P.cells.find? (·.1 == c)).map (·.2.1)).map m.ty := by
    intro c
    simp only [Pkg.mapSig, List.find?_map, Option.map_map]
    rfl
  have hcells : (P.mapSig m mi mo).cells.map Prod.fst = P.cells.map Prod.fst := by
    simp [Pkg.mapSig, Function.comp_def]
  have hT : (T.mapSig m).cell.map Prod.fst = T.cell.map Prod.fst := map_fst_mapTyPair m T.cell
  simp only [Pkg.typeCheck, hfind, TyEnv.cell_lookup_mapSig, m.optMap_beq, hcells, hT]
  simp only [Pkg.mapSig, List.all_map, Function.comp_def, mapTyPair, TyEnv.var_lookup_mapSig,
    m.optMap_beq_some, Exp.ty?_mapSig, OSet.typeCheck_mapSig]

/-- **The type check at a closed instance.** A package equal to the image under a signature map of
a package passing the type checker under the types it infers is well typed under the types it
infers. -/
theorem Pkg.wellTyped_of_mapSig_eq {P₀ : Pkg S Imp I} {P : Pkg S' Imp' I'}
    (h : P = P₀.mapSig m mi mo) (h₀ : P₀.typeCheck P₀.tyEnv = true) : P.WellTyped P.tyEnv := by
  rw [← Pkg.typeCheck_iff, h, Pkg.tyEnv_mapSig, Pkg.typeCheck_mapSig]
  exact h₀

/-- `typeCheck_closed P₀ via m, mo` closes `G.WellTyped G.tyEnv` for a game `G` that is
definitionally the image of the game `P₀` over a closed signature under the signature map `m`, the
empty import map and the map of oracle names `mo`; the type check of `P₀` is evaluated by the
kernel. -/
macro "typeCheck_closed " P₀:term " via " m:term ", " mo:term : tactic =>
  `(tactic| exact Pkg.wellTyped_of_mapSig_eq $m (ImpSig.Map.empty $m) $mo (P₀ := $P₀) rfl
    (by decide +kernel))

end CatCrypt.GameLang
