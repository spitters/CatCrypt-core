/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Runs

/-!
# Signature maps of the syntax

A map of signatures `CvSig.Map S S'` carries the type codes, function symbols, event names and
table names of `S` to those of `S'`, injectively on type codes and function symbols, and commutes
with the argument and result types of function symbols, the Boolean and index types and the entry
types of tables. With a map of import signatures `ImpSig.Map` and a map of oracle names, it carries
terms, patterns, bodies, oracle sets and packages over `S` to those over `S'` (`Exp.mapSig`, …,
`Pkg.mapSig`). Carriers, distributions and interpretations are not read by the map. The map
preserves the occurrences of variables, the variables bound by patterns, the definitions of
bodies, their return sites and the declarations of packages.

## Main results

* `CvSig.Map`, `ImpSig.Map` — maps of signatures and of import signatures; `ImpSig.Map.empty` —
  the map of the empty import signatures.
* `Exp.mapSig`, `Pat.mapSig`, `Body.mapSig`, `OSet.mapSig`, `Pkg.mapSig` — syntax along a map.
* `Exp.mapSig_inj` — terms are mapped injectively.
* `Exp.occurs_mapSig`, `Pat.vars_mapSig`, `Body.defs_mapSig`, `Body.retSites_mapSig`,
  `Pkg.decls_mapSig`, `Pkg.allDefs_mapSig` — the maps preserve variables, definitions, return
  sites and declarations.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

/-- **A map of signatures**: maps of type codes, function symbols, event names and table names,
injective on type codes and function symbols, that commute with the argument and result types of
function symbols, the Boolean and index types and the entry types of tables. -/
structure CvSig.Map (S S' : CvSig) where
  /-- The map of type codes. -/
  ty : S.Ty → S'.Ty
  /-- The map of function symbols. -/
  fn : S.Fn → S'.Fn
  /-- The map of event names. -/
  ev : S.EvName → S'.EvName
  /-- The map of table names. -/
  tbl : S.TblName → S'.TblName
  /-- Type codes are mapped injectively. -/
  ty_inj : Function.Injective ty
  /-- Function symbols are mapped injectively. -/
  fn_inj : Function.Injective fn
  /-- Argument types are mapped. -/
  dom_fn : ∀ f, S'.dom (fn f) = (S.dom f).map ty
  /-- Result types are mapped. -/
  cod_fn : ∀ f, S'.cod (fn f) = ty (S.cod f)
  /-- The Boolean type is mapped. -/
  boolTy_eq : S'.boolTy = ty S.boolTy
  /-- The index type is mapped. -/
  idxTy_eq : S'.idxTy = ty S.idxTy
  /-- Entry types of tables are mapped. -/
  tblTy_tbl : ∀ t, S'.tblTy (tbl t) = (S.tblTy t).map ty

variable {S S' : CvSig}

/-- A map of import signatures along the signature map `m`: a map of operations that commutes
with their argument and result types. -/
structure ImpSig.Map (m : CvSig.Map S S') (Imp : ImpSig S) (Imp' : ImpSig S') where
  /-- The map of operations. -/
  op : Imp.Op → Imp'.Op
  /-- Argument types are mapped. -/
  argTy_op : ∀ q, Imp'.argTy (op q) = (Imp.argTy q).map m.ty
  /-- Result types are mapped. -/
  resTy_op : ∀ q, Imp'.resTy (op q) = (Imp.resTy q).map m.ty

/-- The map of the empty import signatures along a signature map. -/
def ImpSig.Map.empty (m : CvSig.Map S S') : ImpSig.Map m (ImpSig.empty S) (ImpSig.empty S') where
  op q := q.elim
  argTy_op q := q.elim
  resTy_op q := q.elim

/-! ## Comparisons along injective maps -/

theorem beq_map_of_injective {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hf : Function.Injective f) (a b : α) : (f a == f b) = (a == b) := by
  grind

theorem lookup_map_snd {α β γ : Type} [BEq α] (f : β → γ) (l : List (α × β)) (x : α) :
    (l.map fun v => (v.1, f v.2)).lookup x = (l.lookup x).map f := by
  induction l with
  | nil => rfl
  | cons v l ih => grind [List.lookup]

variable (m : CvSig.Map S S')

namespace CvSig.Map

/-- Comparison of mapped optional type codes. -/
theorem optMap_beq (a b : Option S.Ty) :
    (Option.map m.ty a == Option.map m.ty b) = (a == b) :=
  beq_map_of_injective (Option.map_injective m.ty_inj) a b

/-- Comparison of a mapped optional type code with a mapped type code. -/
theorem optMap_beq_some (a : Option S.Ty) (t : S.Ty) :
    (Option.map m.ty a == some (m.ty t)) = (a == some t) :=
  beq_map_of_injective (Option.map_injective m.ty_inj) a (some t)

/-- Equality of a mapped optional type code with a mapped type code. -/
theorem optMap_eq_some (a : Option S.Ty) (t : S.Ty) :
    Option.map m.ty a = some (m.ty t) ↔ a = some t :=
  (Option.map_injective m.ty_inj).eq_iff (a := a) (b := some t)

/-- Comparison of mapped lists of optional type codes. -/
theorem listMap_beq (a b : List (Option S.Ty)) :
    (a.map (Option.map m.ty) == b.map (Option.map m.ty)) = (a == b) :=
  beq_map_of_injective (List.map_injective_iff.2 (Option.map_injective m.ty_inj)) a b

/-- Equality of mapped lists of optional type codes. -/
theorem listMap_eq (a b : List (Option S.Ty)) :
    a.map (Option.map m.ty) = b.map (Option.map m.ty) ↔ a = b :=
  (List.map_injective_iff.2 (Option.map_injective m.ty_inj)).eq_iff

theorem map_some_map (l : List S.Ty) :
    (l.map m.ty).map some = (l.map some).map (Option.map m.ty) := by
  simp

theorem replicate_some (n : ℕ) (a : S.Ty) :
    List.replicate n (some (m.ty a)) = (List.replicate n (some a)).map (Option.map m.ty) := by
  simp [List.map_replicate]

end CvSig.Map

/-! ## Syntax along a signature map -/

mutual

/-- A term along the signature map `m`. -/
def Exp.mapSig : Exp S → Exp S'
  | .var x ix => .var x (Exp.mapSigList ix)
  | .idx i => .idx i
  | .cell c => .cell c
  | .isDef x ix => .isDef x (Exp.mapSigList ix)
  | .app f args => .app (m.fn f) (Exp.mapSigList args)

/-- A list of terms along the signature map `m`. -/
def Exp.mapSigList : List (Exp S) → List (Exp S')
  | [] => []
  | e :: es => Exp.mapSig e :: Exp.mapSigList es

end

mutual

/-- A pattern along the signature map `m`. -/
def Pat.mapSig : Pat S → Pat S'
  | .var x t => .var x (m.ty t)
  | .app f ps => .app (m.fn f) (Pat.mapSigList ps)
  | .eq e => .eq (e.mapSig m)

/-- A list of patterns along the signature map `m`. -/
def Pat.mapSigList : List (Pat S) → List (Pat S')
  | [] => []
  | p :: ps => Pat.mapSig p :: Pat.mapSigList ps

end

/-- A fact along the signature map `m`. -/
def mapFact (f : Var × List (Exp S)) : Var × List (Exp S') := (f.1, Exp.mapSigList m f.2)

/-- Facts along the signature map `m`. -/
def Facts.mapSig (F : List (Var × List (Exp S))) : List (Var × List (Exp S')) :=
  F.map (mapFact m)

/-- A typed binder along the signature map `m`. -/
def mapTyPair {α : Type} (v : α × S.Ty) : α × S'.Ty := (v.1, m.ty v.2)

variable {Imp : ImpSig S} {Imp' : ImpSig S'} (mi : ImpSig.Map m Imp Imp')

mutual

/-- A body along the signature map `m` and the map of imports `mi`. -/
def Body.mapSig : Body S Imp → Body S' Imp'
  | .ret ms s => .ret (Exp.mapSigList m ms) s
  | .yield => .yield
  | .abort e => .abort (m.ev e)
  | .sample x t k => .sample x (m.ty t) (Body.mapSig k)
  | .assign x e k => .assign x (e.mapSig m) (Body.mapSig k)
  | .letPat p e k₁ k₂ => .letPat (p.mapSig m) (e.mapSig m) (Body.mapSig k₁) (Body.mapSig k₂)
  | .setCell c e k => .setCell c (e.mapSig m) (Body.mapSig k)
  | .ite c k₁ k₂ => .ite (c.mapSig m) (Body.mapSig k₁) (Body.mapSig k₂)
  | .find bs k => .find (Branches.mapSig bs) (Body.mapSig k)
  | .event e ms k => .event (m.ev e) (Exp.mapSigList m ms) (Body.mapSig k)
  | .insert t ms k => .insert (m.tbl t) (Exp.mapSigList m ms) (Body.mapSig k)
  | .get t ps c k₁ k₂ =>
    .get (m.tbl t) (Pat.mapSigList m ps) (c.mapSig m) (Body.mapSig k₁) (Body.mapSig k₂)
  | .call xs q ms k => .call xs (mi.op q) (Exp.mapSigList m ms) (Body.mapSig k)
  | .hybrid i n b₁ b₀ => .hybrid i n (Body.mapSig b₁) (Body.mapSig b₀)

/-- The branches of a `find` along the signature map `m` and the map of imports `mi`. -/
def Branches.mapSig : Branches S Imp → Branches S' Imp'
  | .nil => .nil
  | .cons us defd c k rest =>
    .cons us (Facts.mapSig m defd) (c.mapSig m) (Body.mapSig k) (Branches.mapSig rest)

end

variable {I I' : CvIface} (mo : I.Orc → I'.Orc)

/-- An oracle set along the signature map `m`, the map of imports `mi` and the map of oracle
names `mo`. -/
def OSet.mapSig : OSet S Imp I → OSet S' Imp' I'
  | .nil => .nil
  | .par Q₁ Q₂ => .par (OSet.mapSig Q₁) (OSet.mapSig Q₂)
  | .repl i n Q => .repl i n (OSet.mapSig Q)
  | .decl o xs b g => .decl (mo o) (xs.map (mapTyPair m)) (b.mapSig m mi) (Exp.mapSigList m g)

/-- A package along the signature map `m`, the map of imports `mi` and the map of oracle names
`mo`. -/
def Pkg.mapSig (P : Pkg S Imp I) : Pkg S' Imp' I' where
  init := P.init.map (mapTyPair m)
  cells := P.cells.map fun c => (c.1, m.ty c.2.1, c.2.2.mapSig m)
  oracles := P.oracles.mapSig m mi mo
  sites := P.sites.map fun e => (e.1, e.2.mapSig m mi mo)

/-! ## Terms and patterns -/

theorem Exp.mapSigList_eq_map (es : List (Exp S)) :
    Exp.mapSigList m es = es.map (Exp.mapSig m) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [Exp.mapSigList, ih]

theorem Exp.length_mapSigList (es : List (Exp S)) : (Exp.mapSigList m es).length = es.length := by
  simp [Exp.mapSigList_eq_map]

mutual

theorem Exp.mapSig_inj : ∀ a b : Exp S, a.mapSig m = b.mapSig m → a = b
  | .var x ix, b, h => by
    cases b with
    | var y iy =>
      simp only [Exp.mapSig, Exp.var.injEq] at h
      rw [h.1, Exp.mapSigList_inj ix iy h.2]
    | _ => simp [Exp.mapSig] at h
  | .idx i, b, h => by cases b <;> simp_all [Exp.mapSig]
  | .cell c, b, h => by cases b <;> simp_all [Exp.mapSig]
  | .isDef x ix, b, h => by
    cases b with
    | isDef y iy =>
      simp only [Exp.mapSig, Exp.isDef.injEq] at h
      rw [h.1, Exp.mapSigList_inj ix iy h.2]
    | _ => simp [Exp.mapSig] at h
  | .app f as, b, h => by
    cases b with
    | app g bs =>
      simp only [Exp.mapSig, Exp.app.injEq] at h
      rw [m.fn_inj h.1, Exp.mapSigList_inj as bs h.2]
    | _ => simp [Exp.mapSig] at h

theorem Exp.mapSigList_inj :
    ∀ as bs : List (Exp S), Exp.mapSigList m as = Exp.mapSigList m bs → as = bs
  | [], bs, h => by cases bs <;> simp_all [Exp.mapSigList]
  | a :: as, bs, h => by
    cases bs with
    | nil => simp [Exp.mapSigList] at h
    | cons b bs =>
      simp only [Exp.mapSigList, List.cons.injEq] at h
      rw [Exp.mapSig_inj a b h.1, Exp.mapSigList_inj as bs h.2]

end

mutual

theorem Exp.occurs_mapSig (x : Var) : ∀ e : Exp S, (e.mapSig m).occurs x = e.occurs x
  | .var _ ix => by simp only [Exp.mapSig, Exp.occurs, Exp.occursList_mapSig x ix]
  | .idx _ => rfl
  | .cell _ => rfl
  | .isDef _ ix => by simp only [Exp.mapSig, Exp.occurs, Exp.occursList_mapSig x ix]
  | .app _ args => by simp only [Exp.mapSig, Exp.occurs, Exp.occursList_mapSig x args]

theorem Exp.occursList_mapSig (x : Var) :
    ∀ es : List (Exp S), Exp.occursList x (Exp.mapSigList m es) = Exp.occursList x es
  | [] => rfl
  | e :: es => by
    simp only [Exp.mapSigList, Exp.occursList, Exp.occurs_mapSig x e, Exp.occursList_mapSig x es]

end

mutual

theorem Pat.vars_mapSig : ∀ p : Pat S, (p.mapSig m).vars = p.vars
  | .var _ _ => rfl
  | .app _ ps => by simp only [Pat.mapSig, Pat.vars, Pat.varsList_mapSig ps]
  | .eq _ => rfl

theorem Pat.varsList_mapSig :
    ∀ ps : List (Pat S), Pat.varsList (Pat.mapSigList m ps) = Pat.varsList ps
  | [] => rfl
  | p :: ps => by
    simp only [Pat.mapSigList, Pat.varsList, Pat.vars_mapSig p, Pat.varsList_mapSig ps]

end

/-! ## Bodies -/

mutual

theorem Body.defs_mapSig : ∀ b : Body S Imp, (b.mapSig m mi).defs = b.defs
  | .ret .. | .yield | .abort _ => rfl
  | .sample _ _ k | .assign _ _ k | .setCell _ _ k | .event _ _ k | .insert _ _ k => by
    simp only [Body.mapSig, Body.defs, Body.defs_mapSig k]
  | .letPat p _ k₁ k₂ => by
    simp only [Body.mapSig, Body.defs, Pat.vars_mapSig, Body.defs_mapSig k₁, Body.defs_mapSig k₂]
  | .ite _ k₁ k₂ | .hybrid _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.defs, Body.defs_mapSig k₁, Body.defs_mapSig k₂]
  | .find bs k => by simp only [Body.mapSig, Body.defs, Branches.defs_mapSig bs, Body.defs_mapSig k]
  | .get _ ps _ k₁ k₂ => by
    simp only [Body.mapSig, Body.defs, Pat.varsList_mapSig, Body.defs_mapSig k₁,
      Body.defs_mapSig k₂]
  | .call _ _ _ k => by simp only [Body.mapSig, Body.defs, Body.defs_mapSig k]

theorem Branches.defs_mapSig : ∀ bs : Branches S Imp, (bs.mapSig m mi).defs = bs.defs
  | .nil => rfl
  | .cons _ _ _ k rest => by
    simp only [Branches.mapSig, Branches.defs, Body.defs_mapSig k, Branches.defs_mapSig rest]

end

mutual

theorem Body.retSites_mapSig : ∀ b : Body S Imp, (b.mapSig m mi).retSites = b.retSites
  | .ret .. | .yield | .abort _ => rfl
  | .sample _ _ k | .assign _ _ k | .setCell _ _ k | .event _ _ k | .insert _ _ k
  | .call _ _ _ k => by simp only [Body.mapSig, Body.retSites, Body.retSites_mapSig k]
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .hybrid _ _ k₁ k₂ | .get _ _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.retSites, Body.retSites_mapSig k₁, Body.retSites_mapSig k₂]
  | .find bs k => by
    simp only [Body.mapSig, Body.retSites, Branches.retSites_mapSig bs, Body.retSites_mapSig k]

theorem Branches.retSites_mapSig : ∀ bs : Branches S Imp, (bs.mapSig m mi).retSites = bs.retSites
  | .nil => rfl
  | .cons _ _ _ k rest => by
    simp only [Branches.mapSig, Branches.retSites, Body.retSites_mapSig k,
      Branches.retSites_mapSig rest]

end

/-! ## Oracle sets and packages -/

/-- An oracle declaration along the maps `m`, `mi` and `mo`. -/
def mapDecl (d : I.Orc × List (Var × S.Ty) × Body S Imp) :
    I'.Orc × List (Var × S'.Ty) × Body S' Imp' :=
  (mo d.1, d.2.1.map (mapTyPair m), d.2.2.mapSig m mi)

/-- The unfolding of `mapTyPair` on first components. -/
theorem fst_comp_mapTyPair {α : Type} : Prod.fst ∘ mapTyPair m (α := α) = Prod.fst :=
  rfl

theorem map_fst_mapTyPair {α : Type} (xs : List (α × S.Ty)) :
    (xs.map (mapTyPair m)).map Prod.fst = xs.map Prod.fst := by
  simp [mapTyPair, Function.comp_def]

theorem OSet.decls_mapSig :
    ∀ Q : OSet S Imp I, (Q.mapSig m mi mo).decls = Q.decls.map (mapDecl m mi mo)
  | .nil => rfl
  | .par Q₁ Q₂ => by
    simp only [OSet.mapSig, OSet.decls, OSet.decls_mapSig Q₁, OSet.decls_mapSig Q₂,
      List.map_append]
  | .repl _ _ Q => by simp only [OSet.mapSig, OSet.decls, OSet.decls_mapSig Q]
  | .decl _ _ _ _ => rfl

theorem Pkg.decls_mapSig (P : Pkg S Imp I) :
    (P.mapSig m mi mo).decls = P.decls.map (mapDecl m mi mo) := by
  simp [Pkg.decls, Pkg.mapSig, OSet.decls_mapSig, List.map_flatMap, List.flatMap_map]

theorem Pkg.allDefs_mapSig (P : Pkg S Imp I) : (P.mapSig m mi mo).allDefs = P.allDefs := by
  rw [Pkg.allDefs, Pkg.allDefs, Pkg.decls_mapSig]
  simp [Pkg.mapSig, List.flatMap_map, mapDecl,
    Body.defs_mapSig, fst_comp_mapTyPair]

end CatCrypt.GameLang
