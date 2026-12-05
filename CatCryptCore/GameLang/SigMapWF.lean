/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.SigMap
public import CatCryptCore.GameLang.WF

/-!
# Signature maps and the well-formedness check

The check `Pkg.wfB` reads only the data a signature map preserves (`SigMap`), so it is
invariant under signature maps. Facts, static contexts and typing environments are carried along
a map, and each component of the check (index terms, reads, types, binders, return contexts,
closedness) is shown invariant.

## Main results

* `Ctx.mapSig`, `TyEnv.mapSig` — contexts and typing environments along a map.
* `Pkg.wfB_mapSig` — **invariance of the check**: `(P.mapSig m mi mo).wfB = P.wfB`.
* `Pkg.wf_of_wfB_mapSig` — a package whose image under a signature map passes the check is
  well-formed.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S S' : CvSig} (m : CvSig.Map S S')

/-- A static context along the signature map `m`. -/
def Ctx.mapSig (c : Ctx S) : Ctx S' := ⟨c.cur, Facts.mapSig m c.facts, Facts.mapSig m c.arr⟩

/-- Types along the signature map `m`. -/
def TyEnv.mapSig (T : TyEnv S) : TyEnv S' :=
  ⟨T.var.map (mapTyPair m), T.cell.map (mapTyPair m)⟩

variable {Imp : ImpSig S} {Imp' : ImpSig S'} (mi : ImpSig.Map m Imp Imp')

variable {I I' : CvIface} (mo : I.Orc → I'.Orc)

theorem mapFact_injective : Function.Injective (mapFact m (S := S)) := by
  intro a b h
  simp only [mapFact, Prod.mk.injEq] at h
  exact Prod.ext h.1 (Exp.mapSigList_inj m _ _ h.2)

theorem Facts.mem_mapSig (F : Facts S) (f : Var × List (Exp S)) :
    mapFact m f ∈ Facts.mapSig m F ↔ f ∈ F :=
  List.mem_map_of_injective (mapFact_injective m)

theorem Facts.mem_mapSig_mk (F : Facts S) (x : Var) (ix : List (Exp S)) :
    (x, Exp.mapSigList m ix) ∈ Facts.mapSig m F ↔ (x, ix) ∈ F :=
  Facts.mem_mapSig m F (x, ix)

theorem Facts.mapSig_append (F G : Facts S) :
    Facts.mapSig m (F ++ G) = Facts.mapSig m F ++ Facts.mapSig m G :=
  List.map_append

theorem mapFact_defFact (cur : List RepIdx) (x : Var) :
    mapFact m (defFact cur x : Var × List (Exp S)) = defFact cur x := by
  simp [mapFact, defFact, Exp.mapSigList_eq_map, Exp.mapSig]

theorem Facts.cons_defFact (cur : List RepIdx) (x : Var) (F : Facts S) :
    (defFact cur x : Var × List (Exp S')) :: Facts.mapSig m F =
      Facts.mapSig m (defFact cur x :: F) := by
  simp [Facts.mapSig, mapFact_defFact]

theorem varFacts_mapSig (cur : List RepIdx) (xs : List Var) :
    (varFacts cur xs : Facts S') = Facts.mapSig m (varFacts cur xs) := by
  simp [varFacts, Facts.mapSig, mapFact_defFact]

theorem usFacts_mapSig (cur : List RepIdx) (us : List (Var × ParamId)) :
    (usFacts cur us : Facts S') = Facts.mapSig m (usFacts cur us) := by
  simp [usFacts, Facts.mapSig, Function.comp_def, mapFact_defFact]

theorem Facts.defOk_mapSig (F : Facts S) (x : Var) :
    Facts.defOk (Facts.mapSig m F) x = F.defOk x := by
  simp [Facts.defOk, Facts.mapSig, mapFact, Function.comp_def, Exp.occursList_mapSig]

theorem Facts.defOk_mapSig' (F : Facts S) : Facts.defOk (Facts.mapSig m F) = F.defOk :=
  funext (Facts.defOk_mapSig m F)

mutual

theorem Exp.isIdx_mapSig : ∀ e : Exp S, (e.mapSig m).isIdx = e.isIdx
  | .var _ ix => by simp only [Exp.mapSig, Exp.isIdx, Exp.isIdxList_mapSig ix]
  | .idx _ => rfl
  | .cell _ => rfl
  | .isDef _ _ => rfl
  | .app _ _ => rfl

theorem Exp.isIdxList_mapSig :
    ∀ es : List (Exp S), Exp.isIdxList (Exp.mapSigList m es) = Exp.isIdxList es
  | [] => rfl
  | e :: es => by
    simp only [Exp.mapSigList, Exp.isIdxList, Exp.isIdx_mapSig e, Exp.isIdxList_mapSig es]

end

theorem Exp.repIn_mapSig (cur : List RepIdx) (e : Exp S) :
    (e.mapSig m).repIn cur = e.repIn cur := by
  cases e <;> rfl

theorem Exp.repIn_mapSig' (cur : List RepIdx) :
    Exp.repIn cur ∘ Exp.mapSig m = (Exp.repIn cur : Exp S → Bool) :=
  funext (Exp.repIn_mapSig m cur)

mutual

theorem Exp.rdOk_mapSig (F : Facts S) (cur : List RepIdx) :
    ∀ e : Exp S, (e.mapSig m).rdOk (Facts.mapSig m F) cur = e.rdOk F cur
  | .var x ix => by
    simp only [Exp.mapSig, Exp.rdOk, Facts.mem_mapSig_mk, Exp.isIdxList_mapSig,
      Exp.rdOkList_mapSig F cur ix]
  | .idx _ => rfl
  | .cell _ => rfl
  | .isDef _ ix => by
    simp only [Exp.mapSig, Exp.rdOk, Exp.isIdxList_mapSig, Exp.rdOkList_mapSig F cur ix]
  | .app _ args => by simp only [Exp.mapSig, Exp.rdOk, Exp.rdOkList_mapSig F cur args]

theorem Exp.rdOkList_mapSig (F : Facts S) (cur : List RepIdx) :
    ∀ es : List (Exp S),
      Exp.rdOkList (Facts.mapSig m F) cur (Exp.mapSigList m es) = Exp.rdOkList F cur es
  | [] => rfl
  | e :: es => by
    simp only [Exp.mapSigList, Exp.rdOkList, Exp.rdOk_mapSig F cur e,
      Exp.rdOkList_mapSig F cur es]

end

theorem Exp.rdOk_mapSig_nil (cur : List RepIdx) (e : Exp S) :
    (e.mapSig m).rdOk ([] : Facts S') cur = e.rdOk [] cur :=
  Exp.rdOk_mapSig m [] cur e

theorem Facts.mem_map_mapFact (F : Facts S) (x : Var) (ix : List (Exp S)) :
    (x, Exp.mapSigList m ix) ∈ F.map (mapFact m) ↔ (x, ix) ∈ F :=
  Facts.mem_mapSig_mk m F x ix

theorem TyEnv.var_lookup_mapSig (T : TyEnv S) (x : Var) :
    (T.mapSig m).var.lookup x = (T.var.lookup x).map m.ty :=
  lookup_map_snd m.ty T.var x

theorem TyEnv.cell_lookup_mapSig (T : TyEnv S) (c : CellId) :
    (T.mapSig m).cell.lookup c = (T.cell.lookup c).map m.ty :=
  lookup_map_snd m.ty T.cell c

mutual

theorem Exp.ty?_mapSig (T : TyEnv S) :
    ∀ e : Exp S, (e.mapSig m).ty? (T.mapSig m) = (e.ty? T).map m.ty
  | .var x ix => by
    simp only [Exp.mapSig, Exp.ty?, Exp.tyList_mapSig T ix, Exp.length_mapSigList, m.idxTy_eq,
      m.replicate_some, m.listMap_eq, TyEnv.var_lookup_mapSig]
    split_ifs <;> rfl
  | .idx _ => by simp only [Exp.mapSig, Exp.ty?, m.idxTy_eq]; rfl
  | .cell c => by simp only [Exp.mapSig, Exp.ty?, TyEnv.cell_lookup_mapSig]
  | .isDef x ix => by
    simp only [Exp.mapSig, Exp.ty?, Exp.tyList_mapSig T ix, Exp.length_mapSigList, m.idxTy_eq,
      m.boolTy_eq, m.replicate_some, m.listMap_eq]
    split_ifs <;> rfl
  | .app f args => by
    simp only [Exp.mapSig, Exp.ty?, Exp.tyList_mapSig T args, m.dom_fn, m.cod_fn,
      m.map_some_map, m.listMap_eq]
    split_ifs <;> rfl

theorem Exp.tyList_mapSig (T : TyEnv S) :
    ∀ es : List (Exp S),
      Exp.tyList (T.mapSig m) (Exp.mapSigList m es) = (Exp.tyList T es).map (Option.map m.ty)
  | [] => rfl
  | e :: es => by
    simp only [Exp.mapSigList, Exp.tyList, Exp.ty?_mapSig T e, Exp.tyList_mapSig T es,
      List.map_cons]

end

mutual

theorem Pat.varTys_mapSig : ∀ p : Pat S, (p.mapSig m).varTys = p.varTys.map (mapTyPair m)
  | .var _ _ => rfl
  | .app _ ps => by simp only [Pat.mapSig, Pat.varTys, Pat.varTysList_mapSig ps]
  | .eq _ => rfl

theorem Pat.varTysList_mapSig :
    ∀ ps : List (Pat S),
      Pat.varTysList (Pat.mapSigList m ps) = (Pat.varTysList ps).map (mapTyPair m)
  | [] => rfl
  | p :: ps => by
    simp only [Pat.mapSigList, Pat.varTysList, Pat.varTys_mapSig p, Pat.varTysList_mapSig ps,
      List.map_append]

end

mutual

theorem Pat.ty?_mapSig (T : TyEnv S) :
    ∀ p : Pat S, (p.mapSig m).ty? (T.mapSig m) = (p.ty? T).map m.ty
  | .var x t => by
    simp only [Pat.mapSig, Pat.ty?, TyEnv.var_lookup_mapSig, m.optMap_eq_some]
    split_ifs <;> rfl
  | .app f ps => by
    simp only [Pat.mapSig, Pat.ty?, Pat.tyList_mapSig T ps, m.dom_fn, m.cod_fn,
      m.map_some_map, m.listMap_eq]
    split_ifs <;> rfl
  | .eq e => by simp only [Pat.mapSig, Pat.ty?, Exp.ty?_mapSig]

theorem Pat.tyList_mapSig (T : TyEnv S) :
    ∀ ps : List (Pat S),
      Pat.tyList (T.mapSig m) (Pat.mapSigList m ps) = (Pat.tyList T ps).map (Option.map m.ty)
  | [] => rfl
  | p :: ps => by
    simp only [Pat.mapSigList, Pat.tyList, Pat.ty?_mapSig T p, Pat.tyList_mapSig T ps,
      List.map_cons]

end

mutual

theorem Pat.rdOk_mapSig (F : Facts S) (cur : List RepIdx) :
    ∀ p : Pat S, (p.mapSig m).rdOk (Facts.mapSig m F) cur = p.rdOk F cur
  | .var _ _ => rfl
  | .app _ ps => by simp only [Pat.mapSig, Pat.rdOk, Pat.rdOkList_mapSig F cur ps]
  | .eq e => by simp only [Pat.mapSig, Pat.rdOk, Exp.rdOk_mapSig]

theorem Pat.rdOkList_mapSig (F : Facts S) (cur : List RepIdx) :
    ∀ ps : List (Pat S),
      Pat.rdOkList (Facts.mapSig m F) cur (Pat.mapSigList m ps) = Pat.rdOkList F cur ps
  | [] => rfl
  | p :: ps => by
    simp only [Pat.mapSigList, Pat.rdOkList, Pat.rdOk_mapSig F cur p,
      Pat.rdOkList_mapSig F cur ps]

end

/-! ## Bodies -/

/-! ## Bodies -/

/-- An optionally typed binder along the signature map `m`. -/
def mapOptPair (v : Var × Option S.Ty) : Var × Option S'.Ty := (v.1, v.2.map m.ty)

mutual

theorem Body.binderTys_mapSig (T : TyEnv S) :
    ∀ b : Body S Imp, (b.mapSig m mi).binderTys (T.mapSig m) = (b.binderTys T).map (mapOptPair m)
  | .ret .. | .yield | .abort _ => rfl
  | .sample x t k => by
    simp only [Body.mapSig, Body.binderTys, Body.binderTys_mapSig T k, List.map_cons]; rfl
  | .assign x e k => by
    simp only [Body.mapSig, Body.binderTys, Body.binderTys_mapSig T k, List.map_cons,
      Exp.ty?_mapSig]; rfl
  | .setCell _ _ k | .event _ _ k | .insert _ _ k => by
    simp only [Body.mapSig, Body.binderTys, Body.binderTys_mapSig T k]
  | .letPat p _ k₁ k₂ => by
    simp [Body.mapSig, Body.binderTys, Body.binderTys_mapSig T k₁, Body.binderTys_mapSig T k₂,
      Pat.varTys_mapSig, mapOptPair, mapTyPair, Function.comp_def]
  | .ite _ k₁ k₂ | .hybrid _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.binderTys, Body.binderTys_mapSig T k₁,
      Body.binderTys_mapSig T k₂, List.map_append]
  | .find bs k => by
    simp only [Body.mapSig, Body.binderTys, Branches.binderTys_mapSig T bs,
      Body.binderTys_mapSig T k, List.map_append]
  | .get _ ps _ k₁ k₂ => by
    simp [Body.mapSig, Body.binderTys, Body.binderTys_mapSig T k₁, Body.binderTys_mapSig T k₂,
      Pat.varTysList_mapSig, mapOptPair, mapTyPair, Function.comp_def]
  | .call xs q _ k => by
    simp [Body.mapSig, Body.binderTys, Body.binderTys_mapSig T k, mi.resTy_op, mapOptPair,
      List.zip_map_right, Function.comp_def]

theorem Branches.binderTys_mapSig (T : TyEnv S) :
    ∀ bs : Branches S Imp,
      (bs.mapSig m mi).binderTys (T.mapSig m) = (bs.binderTys T).map (mapOptPair m)
  | .nil => rfl
  | .cons us _ _ k rest => by
    simp [Branches.mapSig, Branches.binderTys, Body.binderTys_mapSig T k,
      Branches.binderTys_mapSig T rest, mapOptPair, m.idxTy_eq, Function.comp_def]

end

/-- A return context along the signature map `m`. -/
def mapRetCtx (e : Site × Ctx S) : Site × Ctx S' := (e.1, Ctx.mapSig m e.2)

mutual

theorem Body.retCtxs_mapSig (cur : List RepIdx) (F : Facts S) :
    ∀ b : Body S Imp,
      (b.mapSig m mi).retCtxs cur (Facts.mapSig m F) = (b.retCtxs cur F).map (mapRetCtx m)
  | .ret _ _ | .yield | .abort _ => rfl
  | .sample x _ k | .assign x _ k => by
    simp only [Body.mapSig, Body.retCtxs, Facts.cons_defFact, Body.retCtxs_mapSig cur _ k]
  | .letPat p _ k₁ k₂ => by
    simp only [Body.mapSig, Body.retCtxs, Pat.vars_mapSig, varFacts_mapSig m,
      ← Facts.mapSig_append, Body.retCtxs_mapSig cur _ k₁, Body.retCtxs_mapSig cur _ k₂,
      List.map_append]
  | .setCell _ _ k | .event _ _ k | .insert _ _ k => by
    simp only [Body.mapSig, Body.retCtxs, Body.retCtxs_mapSig cur _ k]
  | .ite _ k₁ k₂ | .hybrid _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.retCtxs, Body.retCtxs_mapSig cur _ k₁,
      Body.retCtxs_mapSig cur _ k₂, List.map_append]
  | .find bs k => by
    simp only [Body.mapSig, Body.retCtxs, Branches.retCtxs_mapSig cur _ bs,
      Body.retCtxs_mapSig cur _ k, List.map_append]
  | .get _ ps _ k₁ k₂ => by
    simp only [Body.mapSig, Body.retCtxs, Pat.varsList_mapSig, varFacts_mapSig m,
      ← Facts.mapSig_append, Body.retCtxs_mapSig cur _ k₁, Body.retCtxs_mapSig cur _ k₂,
      List.map_append]
  | .call xs _ _ k => by
    simp only [Body.mapSig, Body.retCtxs, varFacts_mapSig m, ← Facts.mapSig_append,
      Body.retCtxs_mapSig cur _ k]

theorem Branches.retCtxs_mapSig (cur : List RepIdx) (F : Facts S) :
    ∀ bs : Branches S Imp,
      (bs.mapSig m mi).retCtxs cur (Facts.mapSig m F) = (bs.retCtxs cur F).map (mapRetCtx m)
  | .nil => rfl
  | .cons us defd _ k rest => by
    simp only [Branches.mapSig, Branches.retCtxs, usFacts_mapSig m, ← Facts.mapSig_append,
      Body.retCtxs_mapSig cur _ k, Branches.retCtxs_mapSig cur _ rest, List.map_append]

end

section Check

variable (T : TyEnv S) (sc : Site → Option (Ctx S)) (sc' : Site → Option (Ctx S'))

mutual

/-- **The check of a body is invariant under a signature map**, with the site contexts mapped. -/
theorem Body.wfB_mapSig (hsc : ∀ s, sc' s = (sc s).map (Ctx.mapSig m)) (cur : List RepIdx)
    (F : Facts S) :
    ∀ b : Body S Imp,
      (b.mapSig m mi).wfB (T.mapSig m) sc' cur (Facts.mapSig m F) = b.wfB T sc cur F
  | .ret ms s => by
    simp only [Body.mapSig, Body.wfB, Exp.rdOkList_mapSig, Exp.tyList_mapSig, hsc]
    cases sc s <;> simp [Ctx.mapSig, Facts.mapSig, Function.comp_def,
      List.mem_map_of_injective (mapFact_injective m)]
  | .yield | .abort _ => rfl
  | .sample x t k => by
    simp only [Body.mapSig, Body.wfB, TyEnv.var_lookup_mapSig, m.optMap_beq_some,
      Facts.defOk_mapSig, Facts.cons_defFact, Body.wfB_mapSig hsc cur _ k]
  | .assign x e k => by
    simp only [Body.mapSig, Body.wfB, Exp.rdOk_mapSig, Exp.ty?_mapSig, Option.isSome_map,
      TyEnv.var_lookup_mapSig, m.optMap_beq, Facts.defOk_mapSig, Facts.cons_defFact,
      Body.wfB_mapSig hsc cur _ k]
  | .letPat p e k₁ k₂ => by
    simp only [Body.mapSig, Body.wfB, Exp.rdOk_mapSig, Pat.rdOk_mapSig, Exp.ty?_mapSig,
      Pat.ty?_mapSig, Option.isSome_map, m.optMap_beq, Pat.vars_mapSig, Facts.defOk_mapSig',
      varFacts_mapSig m, ← Facts.mapSig_append, Body.wfB_mapSig hsc cur _ k₁,
      Body.wfB_mapSig hsc cur _ k₂]
  | .setCell c e k => by
    simp only [Body.mapSig, Body.wfB, Exp.rdOk_mapSig, Exp.ty?_mapSig, Option.isSome_map,
      TyEnv.cell_lookup_mapSig, m.optMap_beq, Body.wfB_mapSig hsc cur _ k]
  | .ite c k₁ k₂ => by
    simp only [Body.mapSig, Body.wfB, Exp.rdOk_mapSig, Exp.ty?_mapSig, m.boolTy_eq,
      m.optMap_beq_some, Body.wfB_mapSig hsc cur _ k₁, Body.wfB_mapSig hsc cur _ k₂]
  | .find bs k => by
    simp only [Body.mapSig, Body.wfB, Branches.wfB_mapSig hsc cur _ bs, Body.wfB_mapSig hsc cur _ k]
  | .event _ ms k => by
    simp only [Body.mapSig, Body.wfB, Exp.rdOkList_mapSig, Exp.tyList_mapSig,
      Body.wfB_mapSig hsc cur _ k]
    simp [Function.comp_def]
  | .insert t ms k => by
    simp only [Body.mapSig, Body.wfB, Exp.rdOkList_mapSig, Exp.tyList_mapSig, m.tblTy_tbl,
      m.map_some_map, m.listMap_beq, Body.wfB_mapSig hsc cur _ k]
  | .get t ps c k₁ k₂ => by
    simp only [Body.mapSig, Body.wfB, Pat.rdOkList_mapSig, Pat.tyList_mapSig, m.tblTy_tbl,
      m.map_some_map, m.listMap_beq, Pat.varsList_mapSig, Facts.defOk_mapSig',
      varFacts_mapSig m, ← Facts.mapSig_append, Exp.rdOk_mapSig, Exp.ty?_mapSig, m.boolTy_eq,
      m.optMap_beq_some, Body.wfB_mapSig hsc cur _ k₁, Body.wfB_mapSig hsc cur _ k₂]
  | .call xs q ms k => by
    simp only [Body.mapSig, Body.wfB, Exp.rdOkList_mapSig, Exp.tyList_mapSig, mi.argTy_op,
      mi.resTy_op, m.map_some_map, m.listMap_beq, TyEnv.var_lookup_mapSig,
      Facts.defOk_mapSig', varFacts_mapSig m, ← Facts.mapSig_append,
      Body.wfB_mapSig hsc cur _ k]
    rw [show (fun x => Option.map m.ty (List.lookup x T.var)) =
      Option.map m.ty ∘ fun x => List.lookup x T.var from rfl, ← List.map_map, m.listMap_beq]
  | .hybrid i _ b₁ b₀ => by
    simp only [Body.mapSig, Body.wfB, Body.wfB_mapSig hsc cur _ b₁, Body.wfB_mapSig hsc cur _ b₀]

/-- The check of the branches of a `find` is invariant under a signature map. -/
theorem Branches.wfB_mapSig (hsc : ∀ s, sc' s = (sc s).map (Ctx.mapSig m)) (cur : List RepIdx)
    (F : Facts S) :
    ∀ bs : Branches S Imp,
      (bs.mapSig m mi).wfB (T.mapSig m) sc' cur (Facts.mapSig m F) = bs.wfB T sc cur F
  | .nil => rfl
  | .cons us defd c k rest => by
    simp only [Branches.mapSig, Branches.wfB, TyEnv.var_lookup_mapSig, m.idxTy_eq,
      m.optMap_beq_some, Facts.defOk_mapSig, usFacts_mapSig m, ← Facts.mapSig_append,
      Exp.rdOk_mapSig, Exp.ty?_mapSig, m.boolTy_eq, Body.wfB_mapSig hsc cur _ k,
      Branches.wfB_mapSig hsc cur _ rest]
    rw [Facts.mapSig, List.all_map]
    simp only [Function.comp_def, mapFact, Exp.isIdxList_mapSig, Exp.rdOkList_mapSig,
      Exp.tyList_mapSig, Exp.length_mapSigList, m.replicate_some, m.listMap_beq]

end

end Check

/-! ## Oracle sets and packages -/

theorem OSet.retCtxs_mapSig (cur : List RepIdx) (F : Facts S) :
    ∀ Q : OSet S Imp I, (Q.mapSig m mi mo).retCtxs cur (Facts.mapSig m F) =
      (Q.retCtxs cur F).map (mapRetCtx m)
  | .nil => rfl
  | .par Q₁ Q₂ => by
    simp only [OSet.mapSig, OSet.retCtxs, OSet.retCtxs_mapSig cur F Q₁,
      OSet.retCtxs_mapSig cur F Q₂, List.map_append]
  | .repl _ _ Q => by simp only [OSet.mapSig, OSet.retCtxs, OSet.retCtxs_mapSig _ F Q]
  | .decl _ xs b _ => by
    simp only [OSet.mapSig, OSet.retCtxs, map_fst_mapTyPair, varFacts_mapSig m,
      ← Facts.mapSig_append, Body.retCtxs_mapSig]

/-- **The check of an oracle set is invariant under a signature map**, with the site contexts
mapped. -/
theorem OSet.wfB_mapSig (T : TyEnv S) (sc : Site → Option (Ctx S))
    (sc' : Site → Option (Ctx S')) (hsc : ∀ s, sc' s = (sc s).map (Ctx.mapSig m)) :
    ∀ (Q : OSet S Imp I) (cur : List RepIdx) (F : Facts S),
      (Q.mapSig m mi mo).wfB (T.mapSig m) sc' cur (Facts.mapSig m F) = Q.wfB T sc cur F
  | .nil, _, _ => rfl
  | .par Q₁ Q₂, cur, F => by
    simp only [OSet.mapSig, OSet.wfB, OSet.wfB_mapSig T sc sc' hsc Q₁,
      OSet.wfB_mapSig T sc sc' hsc Q₂]
  | .repl _ _ Q, cur, F => by simp only [OSet.mapSig, OSet.wfB, OSet.wfB_mapSig T sc sc' hsc Q]
  | .decl _ xs b g, cur, F => by
    simp only [OSet.mapSig, OSet.wfB, map_fst_mapTyPair, varFacts_mapSig m,
      ← Facts.mapSig_append, Body.wfB_mapSig m mi T sc sc' hsc, Exp.mapSigList_eq_map,
      List.all_map, Function.comp_def, mapTyPair, TyEnv.var_lookup_mapSig, m.optMap_beq_some,
      Facts.defOk_mapSig, Exp.rdOk_mapSig, Exp.ty?_mapSig, m.boolTy_eq]

theorem Facts.closedB_mapSig (F : Facts S) (cur : List RepIdx) :
    Facts.closedB (Facts.mapSig m F) cur = Facts.closedB F cur := by
  simp only [Facts.closedB, Facts.mapSig, List.all_map]
  refine List.all_congr rfl fun f => ?_
  simp only [Function.comp_apply, mapFact]
  rw [Exp.isIdxList_mapSig, ← Facts.mapSig, Exp.rdOkList_mapSig]

theorem Facts.closedPart_mapSig (cur : List RepIdx) (G : Facts S) :
    ∀ (n : ℕ) (A : Facts S), Facts.closedPart cur (Facts.mapSig m G) n (Facts.mapSig m A) =
      Facts.mapSig m (Facts.closedPart cur G n A)
  | 0, _ => rfl
  | n + 1, A => by
    simp only [Facts.closedPart]
    rw [← Facts.closedPart_mapSig cur G n]
    congr 1
    rw [← Facts.mapSig_append, Facts.mapSig, Facts.mapSig, List.filter_map]
    congr 1
    refine List.filter_congr fun f _ => ?_
    simp only [Function.comp_apply, mapFact]
    rw [Exp.isIdxList_mapSig, ← Facts.mapSig, Exp.rdOkList_mapSig]

theorem siteCtxOf_mapSig (L : List (Site × Ctx S)) (s : Site) :
    siteCtxOf (L.map (mapRetCtx m)) s = (siteCtxOf L s).map (Ctx.mapSig m) := by
  unfold siteCtxOf
  rw [List.find?_map, Option.map_map, Option.map_map]
  refine congrArg₂ _ (funext fun e => ?_) rfl
  have key : ∀ (q : Bool → Bool), (Facts.mapSig m e.2.facts).filter (fun f =>
      q (f.2.all (Exp.repIn e.2.cur)) && (L.map (mapRetCtx m)).all fun e' =>
        e'.1 != s || decide (f ∈ e'.2.facts)) =
      Facts.mapSig m (e.2.facts.filter fun f => q (f.2.all (Exp.repIn e.2.cur)) &&
        L.all fun e' => e'.1 != s || decide (f ∈ e'.2.facts)) := by
    intro q
    rw [Facts.mapSig, Facts.mapSig, List.filter_map]
    refine congrArg _ (List.filter_congr fun f _ => ?_)
    simp only [Function.comp_apply, List.all_map, Function.comp_def]
    simp only [mapRetCtx, Ctx.mapSig, Facts.mapSig,
      List.mem_map_of_injective (mapFact_injective m)]
    simp [mapFact, Exp.mapSigList_eq_map, Function.comp_def, Exp.repIn_mapSig]
  have k1 := key id
  have k2 := key (!·)
  simp only [id] at k1 k2
  simp only [Function.comp_apply, mapRetCtx, Ctx.mapSig]
  have hl : (Facts.mapSig m e.2.facts).length = e.2.facts.length := List.length_map _
  simp only [k1, k2, hl, Facts.closedPart_mapSig, ← Facts.mapSig_append, Facts.closedB_mapSig]
  split <;> rfl

theorem Pkg.cellTys_mapSig (P : Pkg S Imp I) :
    (P.mapSig m mi mo).cellTys = P.cellTys.map (mapTyPair m) := by
  simp [Pkg.cellTys, Pkg.mapSig, mapTyPair, Function.comp_def]

theorem Pkg.binderTys_mapSig (P : Pkg S Imp I) (T : TyEnv S) :
    (P.mapSig m mi mo).binderTys (T.mapSig m) = (P.binderTys T).map (mapOptPair m) := by
  rw [Pkg.binderTys, Pkg.binderTys, Pkg.decls_mapSig]
  simp [Pkg.mapSig, List.map_flatMap, List.flatMap_map,
    mapDecl, Body.binderTys_mapSig, mapOptPair, mapTyPair, Function.comp_def]

theorem Pkg.tyIter_mapSig (P : Pkg S Imp I) (n : ℕ) :
    (P.mapSig m mi mo).tyIter n = (P.tyIter n).map (mapTyPair m) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Pkg.tyIter, Pkg.tyIter, ih, Pkg.cellTys_mapSig,
      show (⟨(P.tyIter n).map (mapTyPair m), P.cellTys.map (mapTyPair m)⟩ : TyEnv S') =
        TyEnv.mapSig m ⟨P.tyIter n, P.cellTys⟩ from rfl, Pkg.binderTys_mapSig]
    simp [List.filterMap_map, List.map_filterMap, Function.comp_def, mapOptPair, mapTyPair]

theorem Pkg.tyEnv_mapSig (P : Pkg S Imp I) :
    (P.mapSig m mi mo).tyEnv = P.tyEnv.mapSig m := by
  have h : ((P.mapSig m mi mo).binderTys ⟨[], []⟩).length = (P.binderTys ⟨[], []⟩).length := by
    rw [show (⟨[], []⟩ : TyEnv S') = TyEnv.mapSig m ⟨[], []⟩ from rfl, Pkg.binderTys_mapSig,
      List.length_map]
  rw [Pkg.tyEnv, Pkg.tyEnv, h, Pkg.tyIter_mapSig, Pkg.cellTys_mapSig]
  rfl

theorem declShape_mapDecl (d : I.Orc × List (Var × S.Ty) × Body S Imp) :
    declShape (mapDecl m mi mo d) = declShape d := by
  simp only [declShape, mapDecl, List.map_map, fst_comp_mapTyPair, Body.defs_mapSig,
    Body.retSites_mapSig]

theorem Pkg.shapes_mapSig (P : Pkg S Imp I) : (P.mapSig m mi mo).shapes = P.shapes := by
  simp only [Pkg.shapes, Pkg.mapSig, OSet.decls_mapSig, List.map_map, List.flatMap_map,
    Function.comp_def, declShape_mapDecl]

theorem Pkg.initFacts_mapSig (P : Pkg S Imp I) :
    (P.mapSig m mi mo).initFacts = Facts.mapSig m P.initFacts := by
  simp only [Pkg.initFacts, Pkg.mapSig, map_fst_mapTyPair, varFacts_mapSig m]

theorem Pkg.retCtxs_mapSig (P : Pkg S Imp I) :
    (P.mapSig m mi mo).retCtxs = P.retCtxs.map (mapRetCtx m) := by
  have h : ∀ (es : List (Site × OSet S Imp I)) (L : List (Site × Ctx S)),
      (es.map fun e => (e.1, e.2.mapSig m mi mo)).foldl (fun L e => match siteCtxOf L e.1 with
        | some c => L ++ e.2.retCtxs c.cur (c.facts ++ c.arr)
        | none => L) (L.map (mapRetCtx m)) =
      (es.foldl (fun L e => match siteCtxOf L e.1 with
        | some c => L ++ e.2.retCtxs c.cur (c.facts ++ c.arr)
        | none => L) L).map (mapRetCtx m) := by
    intro es
    induction es with
    | nil => intro L; rfl
    | cons e es ih =>
      intro L
      simp only [List.map_cons, List.foldl_cons]
      rw [siteCtxOf_mapSig]
      cases siteCtxOf L e.1 with
      | none => exact ih L
      | some c =>
        simp only [Option.map_some, Ctx.mapSig, ← Facts.mapSig_append, OSet.retCtxs_mapSig,
          ← List.map_append]
        exact ih _
  rw [Pkg.retCtxs, Pkg.retCtxs, Pkg.initFacts_mapSig, Pkg.mapSig, OSet.retCtxs_mapSig]
  exact h _ _

theorem Pkg.siteCtx_mapSig (P : Pkg S Imp I) (s : Site) :
    (P.mapSig m mi mo).siteCtx s = (P.siteCtx s).map (Ctx.mapSig m) := by
  rw [Pkg.siteCtx, Pkg.siteCtx, Pkg.retCtxs_mapSig, siteCtxOf_mapSig]

/-- **The check of a package is invariant under a signature map.** -/
theorem Pkg.wfB_mapSig (P : Pkg S Imp I) : (P.mapSig m mi mo).wfB = P.wfB := by
  have hsc := Pkg.siteCtx_mapSig m mi mo P
  have h1 : ((P.mapSig m mi mo).init.all fun x =>
      (TyEnv.mapSig m P.tyEnv).var.lookup x.1 == some x.2) =
      P.init.all fun x => P.tyEnv.var.lookup x.1 == some x.2 := by
    simp only [Pkg.mapSig, List.all_map, Function.comp_def, mapTyPair, TyEnv.var_lookup_mapSig,
      m.optMap_beq_some]
  have h2 : ((P.mapSig m mi mo).cells.all fun c =>
      c.2.2.rdOk [] [] && c.2.2.ty? (TyEnv.mapSig m P.tyEnv) == some c.2.1) =
      P.cells.all fun c => c.2.2.rdOk [] [] && c.2.2.ty? P.tyEnv == some c.2.1 := by
    simp only [Pkg.mapSig, List.all_map, Function.comp_def, Exp.rdOk_mapSig_nil,
      Exp.ty?_mapSig, m.optMap_beq_some]
  unfold Pkg.wfB Pkg.wfBWith
  rw [Pkg.tyEnv_mapSig, Pkg.shapes_mapSig, Pkg.initFacts_mapSig, h1, h2,
    show (P.mapSig m mi mo).oracles = P.oracles.mapSig m mi mo from rfl,
    OSet.wfB_mapSig m mi mo P.tyEnv P.siteCtx _ hsc]
  congr 1
  · simp [Pkg.mapSig, Function.comp_def, mapTyPair]
  · rw [show (P.mapSig m mi mo).sites = P.sites.map fun e => (e.1, e.2.mapSig m mi mo) from rfl,
      List.all_map]
    refine congrArg _ (funext fun e => ?_)
    simp only [Function.comp_apply, hsc]
    cases P.siteCtx e.1 with
    | none => rfl
    | some c =>
      simp only [Option.map_some, Ctx.mapSig, ← Facts.mapSig_append,
        OSet.wfB_mapSig m mi mo P.tyEnv P.siteCtx _ hsc]
      simp [Facts.mapSig, mapFact, Function.comp_def, Exp.mapSigList_eq_map, Exp.repIn_mapSig]

/-- A package whose image under a signature map passes the check is well-formed. -/
theorem Pkg.wf_of_wfB_mapSig (P : Pkg S Imp I) (h : (P.mapSig m mi mo).wfB = true) : P.WF :=
  P.wfB_sound (by rwa [Pkg.wfB_mapSig] at h)

end CatCrypt.GameLang
