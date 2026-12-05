/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.CompDist
public import CatCryptCore.GameLang.SigMap
public import CatCryptCore.GameLang.WF

/-!
# A closed first-order encoding of games

A game over a signature whose types carry parameters (the primitives of a model, the schemes of
HPKE) is a term with free variables, which the kernel does not evaluate by `decide`. Its syntax
does not depend on the parameters: type codes, function symbols, event names, table names and
oracle names are finite and are named by numbers, which gives a closed encoding.

A table of a signature (`SigTab`) is closed data: the numbers of type codes, function symbols,
event names, table names and oracle names, and the argument types, result types, Boolean and index
types and entry types as numbers. It is a signature (`SigTab.sig`), whose type codes and symbols
are `Fin n` and whose carriers are the natural numbers, and an interface (`SigTab.iface`), whose
oracle names are `Fin n`. **The code of a game** (`Pkg.Code`) is a game over that signature and
interface: a first-order term of closed inductive types, without Lean functions.

A coding of a signature and an interface (`GameCoding`) is a table with the decoding of its numbers
(a signature map from the table to the signature and a map of oracle names) and their encoding,
inverse to the decoding. The code of a game is its image under the encoding (`GameCoding.enc`), a
code decodes to a game (`GameCoding.dec`), and decoding inverts encoding (`GameCoding.dec_enc`),
through the image of an image along maps inverse on the symbols (`Pkg.mapSig_mapSig_of_leftInv`).

## Main results

* `SigTab`, `SigTab.sig`, `SigTab.iface`, `Pkg.Code` — tables of signatures and codes of games.
* `GameCoding`, `GameCoding.encMap`, `GameCoding.enc`, `GameCoding.dec` — codings of a signature
  and an interface, and the encoding and decoding of games.
* `MapLeftInv`, `Exp.mapSig_mapSig_of_leftInv`, `Pat.mapSig_mapSig_of_leftInv`,
  `Body.mapSig_mapSig_of_leftInv`, `OSet.mapSig_mapSig_of_leftInv`,
  `Pkg.mapSig_mapSig_of_leftInv` — the image of an image along maps inverse on the symbols.
* `GameCoding.dec_enc`, `GameCoding.enc_injective` — decoding inverts encoding.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto.CryptoVerifLogic (CvIface)

/-! ## Tables of signatures and codes of games -/

/-- **The table of a signature** as closed data: the numbers of type codes, function symbols,
event names, table names and oracle names, the argument and result types of the function symbols,
the Boolean and index types, and the entry types of the tables. -/
structure SigTab where
  /-- The number of type codes. -/
  nTy : ℕ
  /-- The number of function symbols. -/
  nFn : ℕ
  /-- The number of event names. -/
  nEv : ℕ
  /-- The number of table names. -/
  nTbl : ℕ
  /-- The number of oracle names. -/
  nOrc : ℕ
  /-- The argument types of a function symbol. -/
  dom : Fin nFn → List (Fin nTy)
  /-- The result type of a function symbol. -/
  cod : Fin nFn → Fin nTy
  /-- The Boolean type. -/
  boolTy : Fin nTy
  /-- The index type. -/
  idxTy : Fin nTy
  /-- The entry types of a table. -/
  tblTy : Fin nTbl → List (Fin nTy)

/-- **The signature of a table**: type codes and symbols are numbers, every carrier is `ℕ`, and the
interpretation and the draws are constant, since a code is only syntax. -/
abbrev SigTab.sig (τ : SigTab) : CvSig where
  Ty := Fin τ.nTy
  Car _ := ℕ
  dist _ := cvPure 0
  Fn := Fin τ.nFn
  dom := τ.dom
  cod := τ.cod
  interp f _ := ⟨τ.cod f, 0⟩
  boolTy := τ.boolTy
  ofBool b := if b then 1 else 0
  idxTy := τ.idxTy
  ofIdx n := n
  toIdx n := n
  toIdx_ofIdx _ := rfl
  EvName := Fin τ.nEv
  TblName := Fin τ.nTbl
  tblTy := τ.tblTy

/-- The interface of a table: oracle names are numbers; the other components are trivial, since a
code is only syntax. -/
abbrev SigTab.iface (τ : SigTab) : CvIface where
  Orc := Fin τ.nOrc
  Idx _ := Unit
  fin _ := inferInstance
  decOrc := inferInstance
  decIdx _ := inferInstance
  Arg _ := Unit
  Res _ := Unit
  Ev := Unit
  decEv := inferInstance

/-- **The code of a game** at the table `τ`: a game over the signature and the interface of the
table, a first-order term whose type codes, symbols and oracle names are numbers. -/
abbrev Pkg.Code (τ : SigTab) := Game τ.sig τ.iface

/-! ## The image of an image along maps inverse on the symbols -/

section LeftInv

variable {S S' : CvSig} (m₁ : CvSig.Map S S') (m₂ : CvSig.Map S' S)

mutual

/-- The image of the image of a term along maps inverse on the function symbols is the term. -/
theorem Exp.mapSig_mapSig_of_leftInv (hfn : ∀ f, m₂.fn (m₁.fn f) = f) :
    ∀ e : Exp S, (e.mapSig m₁).mapSig m₂ = e
  | .var x ix => by rw [Exp.mapSig, Exp.mapSig, Exp.mapSigList_mapSigList_of_leftInv hfn ix]
  | .idx _ => rfl
  | .cell _ => rfl
  | .isDef x ix => by rw [Exp.mapSig, Exp.mapSig, Exp.mapSigList_mapSigList_of_leftInv hfn ix]
  | .app f args => by
    rw [Exp.mapSig, Exp.mapSig, Exp.mapSigList_mapSigList_of_leftInv hfn args, hfn]

/-- The image of the image of a list of terms along maps inverse on the function symbols. -/
theorem Exp.mapSigList_mapSigList_of_leftInv (hfn : ∀ f, m₂.fn (m₁.fn f) = f) :
    ∀ es : List (Exp S), Exp.mapSigList m₂ (Exp.mapSigList m₁ es) = es
  | [] => rfl
  | e :: es => by
    rw [Exp.mapSigList, Exp.mapSigList, Exp.mapSig_mapSig_of_leftInv hfn e,
      Exp.mapSigList_mapSigList_of_leftInv hfn es]

end

mutual

/-- The image of the image of a pattern along maps inverse on the symbols. -/
theorem Pat.mapSig_mapSig_of_leftInv (hfn : ∀ f, m₂.fn (m₁.fn f) = f)
    (hty : ∀ t, m₂.ty (m₁.ty t) = t) : ∀ p : Pat S, (p.mapSig m₁).mapSig m₂ = p
  | .var x t => by rw [Pat.mapSig, Pat.mapSig, hty]
  | .app f ps => by
    rw [Pat.mapSig, Pat.mapSig, Pat.mapSigList_mapSigList_of_leftInv hfn hty ps, hfn]
  | .eq e => by rw [Pat.mapSig, Pat.mapSig, Exp.mapSig_mapSig_of_leftInv m₁ m₂ hfn e]

/-- The image of the image of a list of patterns along maps inverse on the symbols. -/
theorem Pat.mapSigList_mapSigList_of_leftInv (hfn : ∀ f, m₂.fn (m₁.fn f) = f)
    (hty : ∀ t, m₂.ty (m₁.ty t) = t) :
    ∀ ps : List (Pat S), Pat.mapSigList m₂ (Pat.mapSigList m₁ ps) = ps
  | [] => rfl
  | p :: ps => by
    rw [Pat.mapSigList, Pat.mapSigList, Pat.mapSig_mapSig_of_leftInv hfn hty p,
      Pat.mapSigList_mapSigList_of_leftInv hfn hty ps]

end

/-- The image of the image of facts along maps inverse on the function symbols. -/
theorem Facts.mapSig_mapSig_of_leftInv (hfn : ∀ f, m₂.fn (m₁.fn f) = f) (F : Facts S) :
    Facts.mapSig m₂ (Facts.mapSig m₁ F) = F := by
  simp only [Facts.mapSig, List.map_map]
  conv_rhs => rw [← List.map_id F]
  refine List.map_congr_left fun f _ => ?_
  simp only [Function.comp_apply, mapFact, Exp.mapSigList_mapSigList_of_leftInv m₁ m₂ hfn, id]

/-- The image of the image of a typed binder along maps inverse on the type codes. -/
theorem mapTyPair_mapTyPair_of_leftInv (hty : ∀ t, m₂.ty (m₁.ty t) = t) {α : Type}
    (l : List (α × S.Ty)) :
    (l.map (mapTyPair m₁)).map (mapTyPair m₂) = l := by
  simp only [List.map_map]
  conv_rhs => rw [← List.map_id l]
  refine List.map_congr_left fun v _ => ?_
  simp only [Function.comp_apply, mapTyPair, hty, id]

variable {Imp : ImpSig S} {Imp' : ImpSig S'} (mi₁ : ImpSig.Map m₁ Imp Imp')
  (mi₂ : ImpSig.Map m₂ Imp' Imp)

/-- Maps of signatures and imports inverse on the symbols and the imports. -/
structure MapLeftInv : Prop where
  /-- Inverse on the function symbols. -/
  fn : ∀ f, m₂.fn (m₁.fn f) = f
  /-- Inverse on the type codes. -/
  ty : ∀ t, m₂.ty (m₁.ty t) = t
  /-- Inverse on the event names. -/
  ev : ∀ e, m₂.ev (m₁.ev e) = e
  /-- Inverse on the table names. -/
  tbl : ∀ t, m₂.tbl (m₁.tbl t) = t
  /-- Inverse on the imported operations. -/
  op : ∀ q, mi₂.op (mi₁.op q) = q

variable {m₁ m₂ mi₁ mi₂} (h : MapLeftInv m₁ m₂ mi₁ mi₂)
include h

mutual

/-- **The image of the image of a body** along maps inverse on the symbols and the imports. -/
theorem Body.mapSig_mapSig_of_leftInv : ∀ b : Body S Imp,
    (b.mapSig m₁ mi₁).mapSig m₂ mi₂ = b
  | .ret ms _ => by
    rw [Body.mapSig, Body.mapSig, Exp.mapSigList_mapSigList_of_leftInv m₁ m₂ h.fn]
  | .yield => rfl
  | .abort _ => by rw [Body.mapSig, Body.mapSig, h.ev]
  | .sample x t k => by rw [Body.mapSig, Body.mapSig, h.ty, Body.mapSig_mapSig_of_leftInv k]
  | .assign x e k => by
    rw [Body.mapSig, Body.mapSig, Exp.mapSig_mapSig_of_leftInv m₁ m₂ h.fn,
      Body.mapSig_mapSig_of_leftInv k]
  | .letPat p e k₁ k₂ => by
    rw [Body.mapSig, Body.mapSig, Pat.mapSig_mapSig_of_leftInv m₁ m₂ h.fn h.ty,
      Exp.mapSig_mapSig_of_leftInv m₁ m₂ h.fn, Body.mapSig_mapSig_of_leftInv k₁,
      Body.mapSig_mapSig_of_leftInv k₂]
  | .setCell c e k => by
    rw [Body.mapSig, Body.mapSig, Exp.mapSig_mapSig_of_leftInv m₁ m₂ h.fn,
      Body.mapSig_mapSig_of_leftInv k]
  | .ite c k₁ k₂ => by
    rw [Body.mapSig, Body.mapSig, Exp.mapSig_mapSig_of_leftInv m₁ m₂ h.fn,
      Body.mapSig_mapSig_of_leftInv k₁, Body.mapSig_mapSig_of_leftInv k₂]
  | .find bs k => by
    rw [Body.mapSig, Body.mapSig, Branches.mapSig_mapSig_of_leftInv bs,
      Body.mapSig_mapSig_of_leftInv k]
  | .event e ms k => by
    rw [Body.mapSig, Body.mapSig, h.ev, Exp.mapSigList_mapSigList_of_leftInv m₁ m₂ h.fn,
      Body.mapSig_mapSig_of_leftInv k]
  | .insert t ms k => by
    rw [Body.mapSig, Body.mapSig, h.tbl, Exp.mapSigList_mapSigList_of_leftInv m₁ m₂ h.fn,
      Body.mapSig_mapSig_of_leftInv k]
  | .get t ps c k₁ k₂ => by
    rw [Body.mapSig, Body.mapSig, h.tbl, Pat.mapSigList_mapSigList_of_leftInv m₁ m₂ h.fn h.ty,
      Exp.mapSig_mapSig_of_leftInv m₁ m₂ h.fn, Body.mapSig_mapSig_of_leftInv k₁,
      Body.mapSig_mapSig_of_leftInv k₂]
  | .call xs q ms k => by
    rw [Body.mapSig, Body.mapSig, h.op, Exp.mapSigList_mapSigList_of_leftInv m₁ m₂ h.fn,
      Body.mapSig_mapSig_of_leftInv k]
  | .hybrid _ _ b₁ b₀ => by
    rw [Body.mapSig, Body.mapSig, Body.mapSig_mapSig_of_leftInv b₁,
      Body.mapSig_mapSig_of_leftInv b₀]

/-- The image of the image of the branches of a `find` along maps inverse on the symbols and the
imports. -/
theorem Branches.mapSig_mapSig_of_leftInv : ∀ bs : Branches S Imp,
    (bs.mapSig m₁ mi₁).mapSig m₂ mi₂ = bs
  | .nil => rfl
  | .cons us defd c k rest => by
    rw [Branches.mapSig, Branches.mapSig, Facts.mapSig_mapSig_of_leftInv m₁ m₂ h.fn,
      Exp.mapSig_mapSig_of_leftInv m₁ m₂ h.fn, Body.mapSig_mapSig_of_leftInv k,
      Branches.mapSig_mapSig_of_leftInv rest]

end

variable {I I' : CvIface} {mo₁ : I.Orc → I'.Orc} {mo₂ : I'.Orc → I.Orc}
  (horc : ∀ o, mo₂ (mo₁ o) = o)
include horc

/-- The image of the image of an oracle set along maps inverse on the symbols, the imports and
the oracle names. -/
theorem OSet.mapSig_mapSig_of_leftInv : ∀ Q : OSet S Imp I,
    (Q.mapSig m₁ mi₁ mo₁).mapSig m₂ mi₂ mo₂ = Q
  | .nil => rfl
  | .par Q₁ Q₂ => by
    rw [OSet.mapSig, OSet.mapSig, OSet.mapSig_mapSig_of_leftInv Q₁,
      OSet.mapSig_mapSig_of_leftInv Q₂]
  | .repl _ _ Q => by rw [OSet.mapSig, OSet.mapSig, OSet.mapSig_mapSig_of_leftInv Q]
  | .decl o xs b g => by
    rw [OSet.mapSig, OSet.mapSig, horc, mapTyPair_mapTyPair_of_leftInv m₁ m₂ h.ty,
      Body.mapSig_mapSig_of_leftInv h,
      Exp.mapSigList_mapSigList_of_leftInv m₁ m₂ h.fn]

/-- **The image of the image of a package** along maps inverse on the symbols, the imports and the
oracle names is the package. -/
theorem Pkg.mapSig_mapSig_of_leftInv (P : Pkg S Imp I) :
    (P.mapSig m₁ mi₁ mo₁).mapSig m₂ mi₂ mo₂ = P := by
  obtain ⟨init, cells, oracles, sites⟩ := P
  simp only [Pkg.mapSig, Pkg.mk.injEq]
  refine ⟨mapTyPair_mapTyPair_of_leftInv m₁ m₂ h.ty init, ?_,
    OSet.mapSig_mapSig_of_leftInv h horc oracles, ?_⟩
  · simp only [List.map_map]
    conv_rhs => rw [← List.map_id cells]
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp_apply, h.ty, Exp.mapSig_mapSig_of_leftInv m₁ m₂ h.fn, id]
  · simp only [List.map_map]
    conv_rhs => rw [← List.map_id sites]
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp_apply,
      OSet.mapSig_mapSig_of_leftInv h horc, id]

end LeftInv

/-! ## Codings of signatures and interfaces -/

/-- **A coding of a signature and an interface**: a table, the decoding of its numbers (a signature
map from the table to the signature and a map of oracle names), and their encoding, inverse to the
decoding. -/
structure GameCoding (S : CvSig) (I : CvIface) where
  /-- The table. -/
  tab : SigTab
  /-- The decoding of type codes, symbols, event names and table names. -/
  map : CvSig.Map tab.sig S
  /-- The decoding of oracle names. -/
  orc : tab.iface.Orc → I.Orc
  /-- The encoding of type codes. -/
  encTy : S.Ty → Fin tab.nTy
  /-- The encoding of function symbols. -/
  encFn : S.Fn → Fin tab.nFn
  /-- The encoding of event names. -/
  encEv : S.EvName → Fin tab.nEv
  /-- The encoding of table names. -/
  encTbl : S.TblName → Fin tab.nTbl
  /-- The encoding of oracle names. -/
  encOrc : I.Orc → Fin tab.nOrc
  /-- Decoding inverts the encoding of type codes. -/
  ty_enc : ∀ t, map.ty (encTy t) = t
  /-- Decoding inverts the encoding of function symbols. -/
  fn_enc : ∀ f, map.fn (encFn f) = f
  /-- Decoding inverts the encoding of event names. -/
  ev_enc : ∀ e, map.ev (encEv e) = e
  /-- Decoding inverts the encoding of table names. -/
  tbl_enc : ∀ t, map.tbl (encTbl t) = t
  /-- Decoding inverts the encoding of oracle names. -/
  orc_enc : ∀ o, orc (encOrc o) = o

namespace GameCoding

variable {S : CvSig} {I : CvIface} (K : GameCoding S I)

/-- The encoding of type codes inverts their decoding. -/
theorem encTy_ty (a : Fin K.tab.nTy) : K.encTy (K.map.ty a) = a :=
  K.map.ty_inj (K.ty_enc _)

/-- The encoding of function symbols inverts their decoding. -/
theorem encFn_fn (a : Fin K.tab.nFn) : K.encFn (K.map.fn a) = a :=
  K.map.fn_inj (K.fn_enc _)

/-- A list of type codes is the encoding of its decoding. -/
theorem map_encTy_map (l : List (Fin K.tab.nTy)) : (l.map K.map.ty).map K.encTy = l := by
  simp [List.map_map, Function.comp_def, K.encTy_ty]

/-- **The encoding of a signature** as a signature map from the signature to the table. -/
def encMap : CvSig.Map S K.tab.sig where
  ty := K.encTy
  fn := K.encFn
  ev := K.encEv
  tbl := K.encTbl
  ty_inj a b h := by rw [← K.ty_enc a, ← K.ty_enc b, h]
  fn_inj a b h := by rw [← K.fn_enc a, ← K.fn_enc b, h]
  dom_fn f := by
    have h := K.map.dom_fn (K.encFn f)
    rw [K.fn_enc] at h
    rw [h, K.map_encTy_map]
  cod_fn f := by
    have h := K.map.cod_fn (K.encFn f)
    rw [K.fn_enc] at h
    rw [h, K.encTy_ty]
  boolTy_eq := by rw [K.map.boolTy_eq, K.encTy_ty]
  idxTy_eq := by rw [K.map.idxTy_eq, K.encTy_ty]
  tblTy_tbl t := by
    have h := K.map.tblTy_tbl (K.encTbl t)
    rw [K.tbl_enc] at h
    rw [h, K.map_encTy_map]

/-- **The code of a game**: its image under the encoding. -/
def enc (G : Game S I) : Pkg.Code K.tab :=
  G.mapSig K.encMap (ImpSig.Map.empty K.encMap) K.encOrc

/-- **The game of a code**: its image under the decoding. -/
def dec (c : Pkg.Code K.tab) : Game S I :=
  c.mapSig K.map (ImpSig.Map.empty K.map) K.orc

/-- **Decoding inverts encoding.** -/
theorem dec_enc (G : Game S I) : K.dec (K.enc G) = G :=
  Pkg.mapSig_mapSig_of_leftInv (mi₁ := ImpSig.Map.empty K.encMap) (mi₂ := ImpSig.Map.empty K.map)
    ⟨K.fn_enc, K.ty_enc, K.ev_enc, K.tbl_enc, fun q => q.elim⟩ K.orc_enc G

/-- The encoding of games is injective. -/
theorem enc_injective : Function.Injective K.enc := fun G G' h => by
  rw [← K.dec_enc G, ← K.dec_enc G', h]

end GameCoding

end CatCrypt.GameLang
