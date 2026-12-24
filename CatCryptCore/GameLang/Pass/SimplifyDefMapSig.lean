/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.SimplifyDef
public import CatCryptCore.GameLang.SigMapPass
public import CatCryptCore.GameLang.SigMapSem

/-!
# `simplifyDef` along a signature map

`simplifyDef` (`Pass/SimplifyDef.lean`) commutes with a signature map (`CvSig.Map`) that is
injective on games, at related rule sets (`RuleSet.MapRel`) and with the facts at definitions
mapped one by one (`DefFact.mapSig`). The facts at definitions, the elsefind facts, the check
`Pkg.defFactOk` and the simplification of bodies read variables, replication indices, the
equality of terms and the cells of terms, which a map preserves. So a sequence of steps that uses
`Step.simplifyDef` is accepted at the image of each game where the source sequence is accepted
(`Seq.run_of_mapSig_eq`).

## Main definitions

* `DefFact.mapSig` — a fact at the definition of an array along a signature map.

## Main results

* `Exp.readsAt_mapSig`, `Exp.cellIds_mapSig` — the reads of a term at fixed indices and its cells
  along a signature map.
* `DefFact.wfB_mapSig`, `Body.dfOk_mapSig`, `Pkg.defFactOk_mapSig` — the check of a fact at a
  definition along a signature map.
* `DefFact.inst_mapSig`, `DefFacts.instAt_mapSig`, `brFactsD_mapSig` — the facts of a branch.
* `Body.simpDef_mapSig`, `Branches.simpDef_mapSig` — simplification with the facts at definitions.
* `Pkg.simplifiedDef_mapSig`, `simplifyDef_mapSig` — the pass along a signature map.
* `Step.mapsTo_simplifyDef` — the step `simplifyDef` along a signature map.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S S' : CvSig} (m : CvSig.Map S S')

/-! ## Terms -/

/-- A comparison of mapped lists of terms is the comparison of the lists. -/
theorem Exp.mapSigList_beq (a b : List (Exp S)) :
    (Exp.mapSigList m a == Exp.mapSigList m b) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Exp.mapSigList_eq_iff]

mutual

/-- **The reads of a term at fixed indices along a signature map.** -/
theorem Exp.readsAt_mapSig (V : List Var) (ix : List (Exp S)) :
    ∀ e : Exp S, (e.mapSig m).readsAt V (Exp.mapSigList m ix) = e.readsAt V ix
  | .var _ jx => by simp only [Exp.mapSig, Exp.readsAt, Exp.mapSigList_beq]
  | .idx _ => rfl
  | .cell _ => rfl
  | .isDef _ _ => rfl
  | .app _ args => by simp only [Exp.mapSig, Exp.readsAt, Exp.readsAtList_mapSig V ix args]

/-- The reads of a list of terms at fixed indices along a signature map. -/
theorem Exp.readsAtList_mapSig (V : List Var) (ix : List (Exp S)) :
    ∀ es : List (Exp S),
      Exp.readsAtList V (Exp.mapSigList m ix) (Exp.mapSigList m es) = Exp.readsAtList V ix es
  | [] => rfl
  | e :: es => by
    simp only [Exp.mapSigList, Exp.readsAtList, Exp.readsAt_mapSig V ix e,
      Exp.readsAtList_mapSig V ix es]

end

/-- The reads of a term at the replication indices `cur` along a signature map. -/
theorem Exp.readsAt_mapSig_idx (V : List Var) (cur : List RepIdx) (e : Exp S) :
    (e.mapSig m).readsAt V (cur.map Exp.idx) = e.readsAt V (cur.map Exp.idx) := by
  have h := Exp.readsAt_mapSig m V (cur.map Exp.idx) e
  rwa [Exp.mapSigList_idx] at h

mutual

/-- **The cells a term reads along a signature map.** -/
theorem Exp.cellIds_mapSig : ∀ e : Exp S, (e.mapSig m).cellIds = e.cellIds
  | .var _ ix => by simp only [Exp.mapSig, Exp.cellIds, Exp.cellIdsList_mapSig ix]
  | .idx _ => rfl
  | .cell _ => rfl
  | .isDef _ ix => by simp only [Exp.mapSig, Exp.cellIds, Exp.cellIdsList_mapSig ix]
  | .app _ args => by simp only [Exp.mapSig, Exp.cellIds, Exp.cellIdsList_mapSig args]

/-- The cells the terms of a list read along a signature map. -/
theorem Exp.cellIdsList_mapSig :
    ∀ es : List (Exp S), Exp.cellIdsList (Exp.mapSigList m es) = Exp.cellIdsList es
  | [] => rfl
  | e :: es => by
    simp only [Exp.mapSigList, Exp.cellIdsList, Exp.cellIds_mapSig e, Exp.cellIdsList_mapSig es]

end

/-- The index term of a replication index in the substitution of `ix` for `is`, along a signature
map. -/
theorem idxLookup_mapSig : ∀ (is : List RepIdx) (ix : List (Exp S)) (i : RepIdx),
    idxLookup is (Exp.mapSigList m ix) i = (idxLookup is ix i).mapSig m
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | j :: is, e :: ix, i => by
    have ih := idxLookup_mapSig is ix i
    unfold idxLookup at ih ⊢
    simp only [Exp.mapSigList, List.zip_cons_cons, List.lookup_cons]
    cases i == j
    · simpa using ih
    · rfl

/-! ## Facts at definitions -/

/-- A fact at the definition of an array along a signature map. -/
def DefFact.mapSig (D : DefFact S) : DefFact S' where
  y := D.y
  is := D.is
  defd := Facts.mapSig m D.defd
  facts := PathFacts.mapSig m D.facts

/-- The defined variable of a mapped fact: an unfolding lemma of `DefFact.mapSig`. -/
theorem DefFact.y_mapSig (D : DefFact S) : (D.mapSig m).y = D.y := rfl

/-- The replication indices of a mapped fact: an unfolding lemma of `DefFact.mapSig`. -/
theorem DefFact.is_mapSig (D : DefFact S) : (D.mapSig m).is = D.is := rfl

/-- The arrays defined with a mapped fact: an unfolding lemma of `DefFact.mapSig`. -/
theorem DefFact.defd_mapSig (D : DefFact S) : (D.mapSig m).defd = Facts.mapSig m D.defd := rfl

/-- The facts of a mapped fact: an unfolding lemma of `DefFact.mapSig`. -/
theorem DefFact.facts_mapSig (D : DefFact S) : (D.mapSig m).facts = PathFacts.mapSig m D.facts :=
  rfl

/-- The variables a mapped fact reads. -/
theorem DefFact.vars_mapSig (D : DefFact S) : (D.mapSig m).vars = D.vars := by
  simp only [DefFact.vars, DefFact.mapSig, Facts.mapSig, List.map_map, Function.comp_def, mapFact]

/-- **The check `DefFact.wfB` along a signature map.** -/
theorem DefFact.wfB_mapSig (D : DefFact S) : (D.mapSig m).wfB = D.wfB := by
  simp only [DefFact.wfB, DefFact.vars_mapSig, DefFact.is_mapSig, DefFact.defd_mapSig,
    DefFact.facts_mapSig, Facts.mapSig, PathFacts.mapSig, List.all_map, Function.comp_def, mapFact,
    Exp.mapSigList_beq_idx, Exp.readsAt_mapSig_idx]
  rfl

variable {Imp : ImpSig S} {Imp' : ImpSig S'} (mi : ImpSig.Map m Imp Imp')

/-- The check of a point where `y` is written along a signature map. -/
theorem DefFact.atDef_mapSig (D : DefFact S) (F : PathFacts S) (K : List Var) (k : Body S Imp) :
    (D.mapSig m).atDef (PathFacts.mapSig m F) K (k.mapSig m mi) = D.atDef F K k := by
  have hF : ∀ f : Exp S × Bool,
      decide ((f.1.mapSig m, f.2) ∈ PathFacts.mapSig m F) = decide (f ∈ F) := fun f => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    exact PathFacts.mem_mapSig m F f.1 f.2
  simp only [DefFact.atDef, DefFact.defd_mapSig, DefFact.facts_mapSig, DefFact.vars_mapSig,
    Body.defs_mapSig, PathFacts.all_mapSig, hF, Facts.mapSig, List.all_map, Function.comp_def,
    mapFact]

/-- The step of the check after a write along a signature map. -/
theorem DefFact.dfStep_mapSig (D : DefFact S) (Y : List Var) (F : PathFacts S) (K : List Var)
    (ok : Bool) (k : Body S Imp) :
    (D.mapSig m).dfStep Y (PathFacts.mapSig m F) K ok (k.mapSig m mi) = D.dfStep Y F K ok k := by
  simp only [DefFact.dfStep, DefFact.y_mapSig, DefFact.atDef_mapSig m mi]

/-- The arrays required at the indices `is` along a signature map. -/
theorem defdAt_mapSig (is : List RepIdx) (defd : List (Var × List (Exp S))) :
    defdAt is (Facts.mapSig m defd) = defdAt is defd := by
  have h : ∀ d : Var × List (Exp S),
      (Exp.mapSigList m d.2 = is.map Exp.idx) ↔ d.2 = is.map Exp.idx := fun d => by
    conv_lhs => rw [← Exp.mapSigList_idx m is]
    exact Exp.mapSigList_eq_iff m _ _
  simp only [defdAt, Facts.mapSig, List.filterMap_map, Function.comp_def, mapFact, h]

mutual

/-- **The facts at the writes of `y` in a body along a signature map.** -/
theorem Body.dfOk_mapSig (D : DefFact S) :
    ∀ (F : PathFacts S) (K : List Var) (b : Body S Imp),
      Body.dfOk (D.mapSig m) (PathFacts.mapSig m F) K (b.mapSig m mi) = Body.dfOk D F K b
  | _, _, .ret _ _ => rfl
  | _, _, .yield => rfl
  | _, _, .abort _ => rfl
  | F, K, .sample x _ k => by
    simp only [Body.mapSig, Body.dfOk, PathFacts.kill_mapSig, Body.dfOk_mapSig D (F.kill [x]) _ k,
      DefFact.dfStep_mapSig m mi]
  | F, K, .assign x _ k => by
    simp only [Body.mapSig, Body.dfOk, PathFacts.kill_mapSig, Body.dfOk_mapSig D (F.kill [x]) _ k,
      DefFact.dfStep_mapSig m mi]
  | F, K, .letPat p _ k₁ k₂ => by
    simp only [Body.mapSig, Body.dfOk, Pat.vars_mapSig, PathFacts.kill_mapSig,
      Body.dfOk_mapSig D (F.kill p.vars) _ k₁, Body.dfOk_mapSig D F K k₂,
      DefFact.dfStep_mapSig m mi]
  | F, K, .setCell c _ k => by
    simp only [Body.mapSig, Body.dfOk, PathFacts.killCell_mapSig,
      Body.dfOk_mapSig D (F.killCell c) K k]
  | F, K, .ite c k₁ k₂ => by
    have h₁ := Body.dfOk_mapSig D ((c, true) :: F) K k₁
    have h₂ := Body.dfOk_mapSig D ((c, false) :: F) K k₂
    simp only [PathFacts.mapSig_cons] at h₁ h₂
    simp only [Body.mapSig, Body.dfOk, h₁, h₂]
  | F, K, .find bs k => by
    simp only [Body.mapSig, Body.dfOk, Branches.dfOk_mapSig D F K bs, Body.dfOk_mapSig D F K k]
  | F, K, .event _ _ k => by simp only [Body.mapSig, Body.dfOk, Body.dfOk_mapSig D F K k]
  | F, K, .insert _ _ k => by simp only [Body.mapSig, Body.dfOk, Body.dfOk_mapSig D F K k]
  | F, K, .get _ ps c k₁ k₂ => by
    have h₁ := Body.dfOk_mapSig D ((c, true) :: F.kill (Pat.varsList ps))
      (Pat.varsList ps ++ K) k₁
    have h₃ := DefFact.dfStep_mapSig m mi D (Pat.varsList ps)
      ((c, true) :: F.kill (Pat.varsList ps)) (Pat.varsList ps ++ K)
      (Body.dfOk D ((c, true) :: F.kill (Pat.varsList ps)) (Pat.varsList ps ++ K) k₁) k₁
    simp only [PathFacts.mapSig_cons] at h₁ h₃
    simp only [Body.mapSig, Body.dfOk, Pat.varsList_mapSig, PathFacts.kill_mapSig, h₁, h₃,
      Body.dfOk_mapSig D F K k₂]
  | F, K, .call xs _ _ k => by
    simp only [Body.mapSig, Body.dfOk, DefFact.y_mapSig, PathFacts.kill_mapSig,
      Body.dfOk_mapSig D (F.kill xs) K k]
  | F, K, .hybrid _ _ b₁ b₀ => by
    simp only [Body.mapSig, Body.dfOk, Body.dfOk_mapSig D F K b₁, Body.dfOk_mapSig D F K b₀]

/-- **The facts at the writes of `y` in the branches of a `find` along a signature map.** -/
theorem Branches.dfOk_mapSig (D : DefFact S) :
    ∀ (F : PathFacts S) (K : List Var) (bs : Branches S Imp),
      Branches.dfOk (D.mapSig m) (PathFacts.mapSig m F) K (bs.mapSig m mi) =
        Branches.dfOk D F K bs
  | _, _, .nil => rfl
  | F, K, .cons us defd c k rest => by
    simp only [Branches.mapSig, Branches.dfOk, brFacts_mapSig, DefFact.is_mapSig, defdAt_mapSig,
      Body.dfOk_mapSig D (brFacts F us defd c) _ k, DefFact.dfStep_mapSig m mi,
      Branches.dfOk_mapSig D F K rest]

end

variable {I I' : CvIface} (mo : I.Orc → I'.Orc)

/-- The declarations of an oracle set with their replication indices along a signature map. -/
theorem OSet.declCurs_mapSig (cur : List RepIdx) :
    ∀ Q : OSet S Imp I, (Q.mapSig m mi mo).declCurs cur =
      (Q.declCurs cur).map fun dc => (mapDecl m mi mo dc.1, dc.2)
  | .nil => rfl
  | .par Q₁ Q₂ => by
    simp only [OSet.mapSig, OSet.declCurs, OSet.declCurs_mapSig cur Q₁,
      OSet.declCurs_mapSig cur Q₂, List.map_append]
  | .repl i _ Q => by simp only [OSet.mapSig, OSet.declCurs, OSet.declCurs_mapSig (cur ++ [i]) Q]
  | .decl _ _ _ _ => rfl

/-- The declarations of a package with their replication indices along a signature map. -/
theorem Pkg.declCurs_mapSig (P : Pkg S Imp I) :
    (P.mapSig m mi mo).declCurs = P.declCurs.map fun dc => (mapDecl m mi mo dc.1, dc.2) := by
  simp only [Pkg.declCurs, Pkg.siteCtx_mapSig]
  rw [List.map_append, ← OSet.declCurs_mapSig m mi mo [] P.oracles, List.map_flatMap]
  congr 1
  simp only [Pkg.mapSig, List.flatMap_map]
  refine List.flatMap_congr fun e _ => ?_
  cases P.siteCtx e.1 with
  | none => rfl
  | some c => exact OSet.declCurs_mapSig m mi mo c.cur e.2

/-- The check of a fact at a definition along a signature map. -/
theorem Body.dfOk_mapSig_nil (D : DefFact S) (K : List Var) (b : Body S Imp) :
    Body.dfOk (D.mapSig m) [] K (b.mapSig m mi) = Body.dfOk D [] K b :=
  Body.dfOk_mapSig m mi D [] K b

/-- **The check `Pkg.defFactOk` along a signature map.** -/
theorem Pkg.defFactOk_mapSig (D : DefFact S) (P : Pkg S Imp I) :
    (P.mapSig m mi mo).defFactOk (D.mapSig m) = P.defFactOk D := by
  have hi : (P.mapSig m mi mo).init.map Prod.fst = P.init.map Prod.fst :=
    map_fst_mapTyPair m P.init
  unfold Pkg.defFactOk
  rw [hi, Pkg.declCurs_mapSig, DefFact.wfB_mapSig]
  simp only [List.all_map, Function.comp_def, mapDecl, map_fst_mapTyPair, Body.defs_mapSig,
    DefFact.y_mapSig, DefFact.is_mapSig, Body.dfOk_mapSig_nil]
  rfl

/-! ## Elsefind facts -/

/-- Whether a mapped branch condition mentions a variable. -/
theorem FindBr.mentions_mapSig (x : Var) (br : FindBr S) :
    (FindBr.mapSig m br).mentions x = br.mentions x := by
  simp only [FindBr.mentions, FindBr.mapSig, Facts.any_mapSig, Exp.occurs_mapSig]

/-- The cells a mapped branch condition reads. -/
theorem FindBr.cellIds_mapSig (br : FindBr S) : (FindBr.mapSig m br).cellIds = br.cellIds := by
  simp only [FindBr.cellIds, FindBr.mapSig, Facts.mapSig, List.flatMap_map, mapFact,
    Exp.cellIdsList_mapSig, Exp.cellIds_mapSig]

/-- The elsefind facts that mention no variable of `X`, along a signature map. -/
theorem ElseFacts.kill_mapSig (X : List Var) (E : ElseFacts S) :
    ElseFacts.kill X (E.map (FindBr.mapSig m)) = (ElseFacts.kill X E).map (FindBr.mapSig m) := by
  simp only [ElseFacts.kill, List.filter_map, Function.comp_def, FindBr.mentions_mapSig]

/-- The elsefind facts that do not read a cell, along a signature map. -/
theorem ElseFacts.killCell_mapSig (c : CellId) (E : ElseFacts S) :
    ElseFacts.killCell c (E.map (FindBr.mapSig m)) =
      (ElseFacts.killCell c E).map (FindBr.mapSig m) := by
  simp only [ElseFacts.killCell, List.filter_map, Function.comp_def, FindBr.cellIds_mapSig]

/-- **The instance of the elsefind facts in a branch along a signature map.** -/
theorem ElseFacts.inst_mapSig (E : ElseFacts S) (us : List (Var × ParamId))
    (defd : List (Var × List (Exp S))) :
    ElseFacts.inst (E.map (FindBr.mapSig m)) us (Facts.mapSig m defd) =
      PathFacts.mapSig m (ElseFacts.inst E us defd) := by
  unfold ElseFacts.inst PathFacts.mapSig
  rw [List.filterMap_map, List.map_filterMap]
  refine List.filterMap_congr rfl fun br _ => ?_
  simp only [Function.comp_apply, FindBr.mapSig, Facts.mapSig, List.all_map, Function.comp_def,
    List.mem_map_of_injective (mapFact_injective m)]
  split_ifs <;> rfl

/-! ## The facts of a branch -/

/-- **The instance of a fact at the definition of `y` along a signature map.** -/
theorem DefFact.inst_mapSig (D : DefFact S) (ix : List (Exp S)) :
    (D.mapSig m).inst (Exp.mapSigList m ix) = PathFacts.mapSig m (D.inst ix) := by
  unfold DefFact.inst PathFacts.mapSig
  rw [List.map_append, List.map_map, List.map_map]
  congr 1
  · simp only [DefFact.defd_mapSig, Facts.mapSig, List.map_map, Function.comp_def, mapFact,
      Exp.mapSig]
  · simp only [DefFact.facts_mapSig, DefFact.is_mapSig, PathFacts.mapSig, List.map_map,
      Function.comp_def]
    refine List.map_congr_left fun f _ => ?_
    simp only [Prod.mk.injEq, and_true]
    exact Exp.subst_mapSig m (fun z jx => Exp.var z jx) (idxLookup D.is ix)
      (fun z jx => Exp.var z jx) (idxLookup D.is (Exp.mapSigList m ix))
      (fun _ _ => rfl) (idxLookup_mapSig m D.is ix) f.1

/-- **The instances of the facts at the required arrays of a branch along a signature map.** -/
theorem DefFacts.instAt_mapSig (Ds : List (DefFact S)) (W : List Var)
    (defd : List (Var × List (Exp S))) :
    DefFacts.instAt (Ds.map (DefFact.mapSig m)) W (Facts.mapSig m defd) =
      PathFacts.mapSig m (DefFacts.instAt Ds W defd) := by
  unfold DefFacts.instAt PathFacts.mapSig Facts.mapSig
  rw [List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun d _ => ?_
  simp only [mapFact, List.filter_map, List.flatMap_map, List.map_flatMap, Function.comp_def,
    DefFact.y_mapSig]
  refine List.flatMap_congr fun D _ => ?_
  exact DefFact.inst_mapSig m D d.2

/-- **The facts of the body of a branch of a `find` along a signature map.** -/
theorem brFactsD_mapSig (Ds : List (DefFact S)) (F : PathFacts S) (E : ElseFacts S) (W : List Var)
    (us : List (Var × ParamId)) (defd : List (Var × List (Exp S))) (c : Exp S) :
    brFactsD (Ds.map (DefFact.mapSig m)) (PathFacts.mapSig m F) (E.map (FindBr.mapSig m)) W us
        (Facts.mapSig m defd) (c.mapSig m) =
      PathFacts.mapSig m (brFactsD Ds F E W us defd c) := by
  unfold brFactsD
  rw [DefFacts.instAt_mapSig, ElseFacts.inst_mapSig, brFacts_mapSig]
  simp only [PathFacts.mapSig, List.map_append]

/-- The facts of the condition of a branch along a signature map. -/
theorem condFacts_mapSig (Ds : List (DefFact S)) (F : PathFacts S) (E : ElseFacts S)
    (W : List Var) (us : List (Var × ParamId)) (defd : List (Var × List (Exp S))) :
    condFacts (Ds.map (DefFact.mapSig m)) (PathFacts.mapSig m F) (E.map (FindBr.mapSig m)) W us
        (Facts.mapSig m defd) =
      PathFacts.mapSig m (condFacts Ds F E W us defd) := by
  unfold condFacts
  rw [DefFacts.instAt_mapSig, ElseFacts.inst_mapSig, PathFacts.kill_mapSig]
  simp only [PathFacts.mapSig, Facts.mapSig, List.map_append, List.map_map, Function.comp_def,
    mapFact, Exp.mapSig]

/-- The facts of a path with others appended, along a signature map. -/
theorem PathFacts.mapSig_append (A B : PathFacts S) :
    PathFacts.mapSig m (A ++ B) = PathFacts.mapSig m A ++ PathFacts.mapSig m B :=
  List.map_append

/-- The instance of the elsefind facts without branch variables or required arrays, along a
signature map. -/
theorem ElseFacts.inst_mapSig_nil (E : ElseFacts S) :
    ElseFacts.inst (E.map (FindBr.mapSig m)) [] [] = PathFacts.mapSig m (ElseFacts.inst E [] []) :=
  ElseFacts.inst_mapSig m E [] []

/-! ## Simplification with the facts at definitions -/

section Simp

variable {Sd : Exp S → Exp S → PathFacts S → Prop} {Sd' : Exp S' → Exp S' → PathFacts S' → Prop}
  {R : RuleSet S Sd} {R' : RuleSet S' Sd'}

/-- **The refutation of the branch conditions of a `find` along a signature map**, at related rule
sets. -/
theorem FindQ.refutedB_mapSig (hR : RuleSet.MapRel m R R') (Ds : List (DefFact S)) (n : ℕ)
    (F : PathFacts S) (E : ElseFacts S) (W : List Var) (q : FindQ S) :
    FindQ.refutedB (Ds.map (DefFact.mapSig m)) R' n (PathFacts.mapSig m F)
      (E.map (FindBr.mapSig m)) W (q.map (FindBr.mapSig m)) = FindQ.refutedB Ds R n F E W q := by
  simp only [FindQ.refutedB, List.all_map, Function.comp_def, FindBr.mapSig, brFactsD_mapSig,
    Exp.rw_mapSig m hR, RuleSet.knows_mapSig m hR]

mutual

/-- **Simplification of a body with the facts at definitions along a signature map**, at related
rule sets. -/
theorem Body.simpDef_mapSig (hR : RuleSet.MapRel m R R') (Ds : List (DefFact S)) (n : ℕ) :
    ∀ (F : PathFacts S) (E : ElseFacts S) (W : List Var) (b : Body S Imp),
      (b.mapSig m mi).simpDef (Ds.map (DefFact.mapSig m)) R' n (PathFacts.mapSig m F)
        (E.map (FindBr.mapSig m)) W = (b.simpDef Ds R n F E W).mapSig m mi
  | F, _, _, .ret ms s => by simp only [Body.mapSig, Body.simpDef, Exp.mapSigList_rw m hR]
  | _, _, _, .yield => rfl
  | _, _, _, .abort _ => rfl
  | F, E, W, .sample x t k => by
    simp only [Body.mapSig, Body.simpDef, PathFacts.kill_mapSig, ElseFacts.kill_mapSig,
      Body.simpDef_mapSig hR Ds n (F.kill [x]) (E.kill [x]) ([x] ++ W) k]
  | F, E, W, .assign x e k => by
    simp only [Body.mapSig, Body.simpDef, PathFacts.kill_mapSig, ElseFacts.kill_mapSig,
      Exp.rw_mapSig m hR, Body.simpDef_mapSig hR Ds n (F.kill [x]) (E.kill [x]) ([x] ++ W) k]
  | F, E, W, .letPat p e k₁ k₂ => by
    simp only [Body.mapSig, Body.simpDef, Pat.vars_mapSig, PathFacts.kill_mapSig,
      ElseFacts.kill_mapSig, Exp.rw_mapSig m hR,
      Body.simpDef_mapSig hR Ds n (F.kill p.vars) (E.kill p.vars) (p.vars ++ W) k₁,
      Body.simpDef_mapSig hR Ds n F E W k₂]
  | F, E, W, .setCell c e k => by
    simp only [Body.mapSig, Body.simpDef, PathFacts.killCell_mapSig, ElseFacts.killCell_mapSig,
      Exp.rw_mapSig m hR, Body.simpDef_mapSig hR Ds n (F.killCell c) (E.killCell c) W k]
  | F, E, W, .ite c k₁ k₂ => by
    have h₁ := Body.simpDef_mapSig hR Ds n ((Exp.rw R F n c, true) :: F) E W k₁
    have h₂ := Body.simpDef_mapSig hR Ds n ((Exp.rw R F n c, false) :: F) E W k₂
    simp only [PathFacts.mapSig_cons] at h₁ h₂
    simp only [Body.mapSig, Body.simpDef, Exp.rw_mapSig m hR, RuleSet.knows_mapSig m hR]
    split_ifs
    · exact Body.simpDef_mapSig hR Ds n F E W k₁
    · exact Body.simpDef_mapSig hR Ds n F E W k₂
    · simp only [Body.mapSig, h₁, h₂]
  | F, E, W, .find bs k => by
    have hk := Body.simpDef_mapSig hR Ds n (ElseFacts.inst bs.query [] [] ++ F) (bs.query ++ E) W k
    rw [PathFacts.mapSig_append, List.map_append] at hk
    simp only [Body.mapSig, Body.simpDef, Branches.query_mapSig, FindQ.refutedB_mapSig m hR,
      ElseFacts.inst_mapSig_nil]
    split_ifs
    · exact hk
    · simp only [Body.mapSig, hk, Branches.simpDef_mapSig hR Ds n F E W bs]
  | F, E, W, .event _ ms k => by
    simp only [Body.mapSig, Body.simpDef, Exp.mapSigList_rw m hR,
      Body.simpDef_mapSig hR Ds n F E W k]
  | F, E, W, .insert _ ms k => by
    simp only [Body.mapSig, Body.simpDef, Exp.mapSigList_rw m hR,
      Body.simpDef_mapSig hR Ds n F E W k]
  | F, E, W, .get _ ps c k₁ k₂ => by
    have h₁ := Body.simpDef_mapSig hR Ds n ((c, true) :: F.kill (Pat.varsList ps))
      (E.kill (Pat.varsList ps)) (Pat.varsList ps ++ W) k₁
    simp only [PathFacts.mapSig_cons] at h₁
    simp only [Body.mapSig, Body.simpDef, Pat.varsList_mapSig, PathFacts.kill_mapSig,
      ElseFacts.kill_mapSig, h₁, Body.simpDef_mapSig hR Ds n F E W k₂]
  | F, E, W, .call xs _ ms k => by
    simp only [Body.mapSig, Body.simpDef, PathFacts.kill_mapSig, ElseFacts.kill_mapSig,
      Exp.mapSigList_rw m hR, Body.simpDef_mapSig hR Ds n (F.kill xs) (E.kill xs) (xs ++ W) k]
  | F, E, W, .hybrid _ _ b₁ b₀ => by
    simp only [Body.mapSig, Body.simpDef, Body.simpDef_mapSig hR Ds n F E W b₁,
      Body.simpDef_mapSig hR Ds n F E W b₀]

/-- **Simplification of the branches of a `find` with the facts at definitions along a signature
map**, at related rule sets. -/
theorem Branches.simpDef_mapSig (hR : RuleSet.MapRel m R R') (Ds : List (DefFact S)) (n : ℕ) :
    ∀ (F : PathFacts S) (E : ElseFacts S) (W : List Var) (bs : Branches S Imp),
      Branches.simpDef (Ds.map (DefFact.mapSig m)) R' n (PathFacts.mapSig m F)
        (E.map (FindBr.mapSig m)) W (bs.mapSig m mi) =
          (Branches.simpDef Ds R n F E W bs).mapSig m mi
  | _, _, _, .nil => rfl
  | F, E, W, .cons us defd c k rest => by
    have h := Body.simpDef_mapSig hR Ds n (brFactsD Ds F E W us defd c)
      (E.kill (us.map Prod.fst)) (us.map Prod.fst ++ W) k
    simp only [Branches.mapSig, Branches.simpDef, brFactsD_mapSig, ElseFacts.kill_mapSig, h,
      condFacts_mapSig, Exp.rw_mapSig m hR, Branches.simpDef_mapSig hR Ds n F E W rest]

end

end Simp

/-! ## The pass -/

/-- **The package simplified with the facts at definitions along a signature map**, at related rule
sets. -/
theorem Pkg.simplifiedDef_mapSig {R : RuleSet S} {R' : RuleSet S'} (hR : RuleSet.MapRel m R R')
    (Ds : List (DefFact S)) (h : SimpHints) (P : Pkg S Imp I) :
    (P.mapSig m mi mo).simplifiedDef (Ds.map (DefFact.mapSig m)) R' h =
      (P.simplifiedDef Ds R h).mapSig m mi mo := by
  have hB : ∀ b : Body S Imp,
      (b.mapSig m mi).simpDef (Ds.map (DefFact.mapSig m)) R' h.fuel [] [] [] =
        (b.simpDef Ds R h.fuel [] [] []).mapSig m mi :=
    fun b => Body.simpDef_mapSig m mi hR Ds h.fuel [] [] [] b
  rw [Pkg.simplifiedDef, Pkg.simplifiedDef, Pkg.mapBody_mapSig m mi mo _ _ hB,
    Pkg.mapGuard_mapSig m mi mo (simpGuard_mapSig m hR h.fuel)]

/-- **`simplifyDef` along a signature map** that is injective on packages, at related rule sets and
with the facts mapped one by one. -/
theorem simplifyDef_mapSig {R : RuleSet S} {R' : RuleSet S'} (hR : RuleSet.MapRel m R R')
    (hinj : Function.Injective (Pkg.mapSig m mi mo : Pkg S Imp I → Pkg S' Imp' I'))
    (Ds : List (DefFact S)) (h : SimpHints) (P : Pkg S Imp I) :
    simplifyDef (Ds.map (DefFact.mapSig m)) R' h (P.mapSig m mi mo) =
      (simplifyDef Ds R h P).map (Pkg.mapSig m mi mo) := by
  have e : ((P.simplifiedDef Ds R h).mapSig m mi mo == P.mapSig m mi mo) =
      (P.simplifiedDef Ds R h == P) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact hinj.eq_iff
  unfold simplifyDef
  simp only [Pkg.simplifiedDef_mapSig m mi mo hR, e, List.all_map, Function.comp_def,
    Pkg.defFactOk_mapSig]
  split_ifs <;> rfl

/-! ## The step -/

variable {Sd : Exp S → Exp S → PathFacts S → Prop} {Sd' : Exp S' → Exp S' → PathFacts S' → Prop}

/-- **`simplifyDef` as a step along a signature map** that is injective on games, at related rule
sets and with the facts mapped one by one. -/
theorem Step.mapsTo_simplifyDef {R : RuleSet S} {R' : RuleSet S'} (hR : RuleSet.MapRel m R R')
    (hinj : Function.Injective
      (Pkg.mapSig m (ImpSig.Map.empty m) mo : Game S I → Game S' I'))
    (Ds : List (DefFact S)) (hs : SimpHints) :
    Step.MapsTo (Sd := Sd) (Sd' := Sd') m mo (.simplifyDef Ds R hs)
      (.simplifyDef (Ds.map (DefFact.mapSig m)) R' hs) :=
  Step.mapsTo_cert m mo fun G G' h => by
    have h' : GameLang.simplifyDef Ds R hs G = some G' := h
    change GameLang.simplifyDef _ R' hs _ = _
    rw [simplifyDef_mapSig m _ mo hR hinj, h']
    rfl

end CatCrypt.GameLang
