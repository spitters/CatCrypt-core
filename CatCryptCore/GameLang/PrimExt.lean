/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.PrimSigTot
public import CatCryptCore.GameLang.SigMapSem

/-!
# Conservative extensions of a signature of typed primitives

The carriers of the tables that the sides of a library equivalence read (`Fin n → D`, a table of
key pairs) depend on the replication bounds of a step, while the signature of an import depends on
the primitives only. An extension `X : PrimExt P` of a signature of typed primitives `P` gives new
type codes with carriers and distributions, and new function symbols whose argument and result
types are old or new type codes (`P.Ty ⊕ X.Ty`). The extended signature `P.ext X` has the type
codes `P.Ty ⊕ X.Ty` and the function symbols `P.Fn ⊕ X.Fn`; an old symbol keeps its typed
function.

The extension is conservative: the signature map `P.extMap X` of the coercing signatures
(`PrimSig.toCvSigTot`) has a value map `P.extVal X` that keeps carriers, distributions and
interpretations, so that a game and its image along the map realize one another with bound `0`
(`Pkg.indist_mapSig`, `GameLang/SigMapSem.lean`).

## Main definitions

* `PrimExt` — new type codes with carriers and distributions, and new symbols over `P.Ty ⊕ X.Ty`.
* `PrimSig.ext` — the extended signature of typed primitives.
* `PrimSig.extMap` — the signature map from the coercing signature of `P` into that of `P.ext X`.
* `PrimSig.extVal` — its value map: a value keeps its type code and element.
* `PrimSig.extUnV`, `PrimSig.extEnc` — values read back from the extension, and the encodings of
  an interface in the extension.

## Main results

* `PrimSig.coerce_ext`, `PrimSig.extLift_apply` — reading arguments and applying lifted typed
  functions commute with the extension.
* `PrimSig.extEnc_along` — the encodings in the extension are along the value map.
* `PrimSig.indist_ext`, `PrimSig.indist_extEnc` — a game and its image in the extension
  realize one another with bound `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent

/-- **An extension of a signature of typed primitives**: new type codes with carriers and
distributions (tables `Fin n → D`, key pairs, logs), and new function symbols whose argument and
result types are type codes of `P` or new type codes. -/
structure PrimExt (P : PrimSig) where
  /-- The new type codes. -/
  Ty : Type
  /-- New type codes have decidable equality. -/
  [decTy : DecidableEq Ty]
  /-- The carriers of the new type codes. -/
  Car : Ty → Type
  /-- New carriers have decidable equality. -/
  [decCar : ∀ t, DecidableEq (Car t)]
  /-- New carriers have a default element. -/
  [inhCar : ∀ t, Inhabited (Car t)]
  /-- The distributions of the new types. -/
  dist : (t : Ty) → PMF (Car t)
  /-- The new function symbols. -/
  Fn : Type
  /-- New function symbols have decidable equality. -/
  [decFn : DecidableEq Fn]
  /-- Argument types of a new symbol. -/
  dom : Fn → List (P.Ty ⊕ Ty)
  /-- Result type of a new symbol. -/
  cod : Fn → P.Ty ⊕ Ty
  /-- The typed function of a new symbol. -/
  fn : (f : Fn) → TFun (Sum.elim P.Car Car) (dom f) (cod f)

attribute [instance] PrimExt.decTy PrimExt.decCar PrimExt.inhCar PrimExt.decFn

namespace PrimSig

variable (P : PrimSig) (X : PrimExt P)

/-- Decidable equality of the carriers of the extended type codes. -/
instance extDecCar : ∀ t : P.Ty ⊕ X.Ty, DecidableEq (Sum.elim P.Car X.Car t)
  | .inl t => P.decCar t
  | .inr t => X.decCar t

/-- Default elements of the carriers of the extended type codes. -/
instance extInhCar : ∀ t : P.Ty ⊕ X.Ty, Inhabited (Sum.elim P.Car X.Car t)
  | .inl t => P.inhCar t
  | .inr t => X.inhCar t

/-- The distributions of the extended type codes. -/
def extDist : (t : P.Ty ⊕ X.Ty) → PMF (Sum.elim P.Car X.Car t)
  | .inl t => P.dist t
  | .inr t => X.dist t

/-- A typed function of `P` as a typed function over the extended type codes. -/
def extLift : (l : List P.Ty) → (t : P.Ty) → TFun P.Car l t →
    TFun (Sum.elim P.Car X.Car) (l.map .inl) (.inl t)
  | [], _, f => f
  | _ :: l, t, f => fun x => extLift l t (f x)

/-- Argument types of the extended symbols. -/
def extDom : P.Fn ⊕ X.Fn → List (P.Ty ⊕ X.Ty)
  | .inl f => (P.dom f).map .inl
  | .inr g => X.dom g

/-- Result types of the extended symbols. -/
def extCod : P.Fn ⊕ X.Fn → P.Ty ⊕ X.Ty
  | .inl f => .inl (P.cod f)
  | .inr g => X.cod g

/-- Typed functions of the extended symbols: an old symbol keeps its typed function. -/
def extFn : (f : P.Fn ⊕ X.Fn) → TFun (Sum.elim P.Car X.Car) (P.extDom X f) (P.extCod X f)
  | .inl f => P.extLift X (P.dom f) (P.cod f) (P.fn f)
  | .inr g => X.fn g

/-- **The extended signature of typed primitives**: type codes `P.Ty ⊕ X.Ty`, symbols
`P.Fn ⊕ X.Fn`, and the Booleans, indices, events and tables of `P`. -/
def ext : PrimSig where
  Ty := P.Ty ⊕ X.Ty
  Car := Sum.elim P.Car X.Car
  decCar := P.extDecCar X
  inhCar := P.extInhCar X
  dist := P.extDist X
  Fn := P.Fn ⊕ X.Fn
  dom := P.extDom X
  cod := P.extCod X
  fn := P.extFn X
  boolTy := .inl P.boolTy
  ofBool := P.ofBool
  idxTy := .inl P.idxTy
  ofIdx := P.ofIdx
  toIdx := P.toIdx
  toIdx_ofIdx := P.toIdx_ofIdx
  EvName := P.EvName
  TblName := P.TblName
  tblTy t := (P.tblTy t).map .inl

/-- **The signature map into the extension**: type codes and symbols are included, events and
tables are kept. -/
def extMap : CvSig.Map P.toCvSigTot (P.ext X).toCvSigTot where
  ty := Sum.inl
  fn := Sum.inl
  ev := id
  tbl := id
  ty_inj _ _ h := Sum.inl.inj h
  fn_inj _ _ h := Sum.inl.inj h
  dom_fn _ := rfl
  cod_fn _ := rfl
  boolTy_eq := rfl
  idxTy_eq := rfl
  tblTy_tbl _ := rfl

/-- A value of `P` as a value of the extension: its type code is included. -/
def extV (v : Val P.toCvSigTot) : Val (P.ext X).toCvSigTot := ⟨.inl v.1, v.2⟩

/-- A typed tuple of `P` as a typed tuple of the extension. -/
def extTup : (l : List P.Ty) → List.TProd P.Car l → List.TProd (Sum.elim P.Car X.Car) (l.map .inl)
  | [], _ => ⟨⟩
  | _ :: l, as => (as.1, extTup l as.2)

/-- Decoding the image of a value at an included type code is decoding the value. -/
theorem get?_extV (t : P.Ty) (v : Val P.toCvSigTot) :
    (P.ext X).get? (.inl t) (P.extV X v) = P.get? t v := by
  obtain ⟨t', x⟩ := v
  by_cases h : t' = t
  · subst h
    exact ((P.ext X).get?_mk (.inl t') x).trans (P.get?_mk t' x).symm
  · unfold PrimSig.get?
    split <;> rename_i e₁ <;> split <;> rename_i e₂ <;>
      first | rfl | exact absurd (Sum.inl.inj e₁) h | exact absurd e₂ h

/-- **Reading arguments commutes with the extension**: the images of values read at included
types give the image of the tuple read in `P`. -/
theorem coerce_ext : ∀ (l : List P.Ty) (vs : List (Val P.toCvSigTot)),
    (P.ext X).coerce (l.map .inl) (vs.map (P.extV X)) = P.extTup X l (P.coerce l vs)
  | [], _ => rfl
  | _ :: l, [] => Prod.ext rfl (coerce_ext l [])
  | t :: l, v :: vs =>
    Prod.ext (congrArg (fun o : Option (P.Car t) => o.getD default) (P.get?_extV X t v))
      (coerce_ext l vs)

/-- **A lifted typed function on a lifted tuple** is the typed function on the tuple. -/
theorem extLift_apply : ∀ (l : List P.Ty) (t : P.Ty) (f : TFun P.Car l t)
    (as : List.TProd P.Car l),
    TFun.apply (P.extLift X l t f) (P.extTup X l as) = TFun.apply f as
  | [], _, _, _ => rfl
  | _ :: l, t, f, as => extLift_apply l t (f as.1) as.2

/-- **The value map of the extension**: a value keeps its type code and element; carriers,
distributions and interpretations of `P` are kept. -/
def extVal : CvSig.ValMap (P.extMap X) where
  val := P.extV X
  fst_val _ := rfl
  val_inj a b h := by
    obtain ⟨t, x⟩ := a
    obtain ⟨t', x'⟩ := b
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
    cases Sum.inl.inj h₁
    cases h₂
    rfl
  dist_val _ := rfl
  interp_val f vs := by
    have h := congrArg (TFun.apply (P.extLift X (P.dom f) (P.cod f) (P.fn f)))
      (P.coerce_ext X (P.dom f) vs)
    rw [extLift_apply] at h
    exact Sigma.ext rfl (heq_of_eq h)
  boolVal_val _ := rfl
  idxVal_val _ := rfl
  valIdx_val v := by
    obtain ⟨t, x⟩ := v
    unfold CvSig.valIdx
    split <;> rename_i e₁ <;> split <;> rename_i e₂
    · cases e₂
      rfl
    · exact absurd (Sum.inl.inj e₁) e₂
    · exact absurd (congrArg Sum.inl e₂) e₁
    · rfl
  dfltVal_val := rfl
  tbl_inj _ _ h := h

/-- A value of the extension read back in `P`: a value of an included type keeps its element, any
other value is the default value. -/
def extUnV : Val (P.ext X).toCvSigTot → Val P.toCvSigTot
  | ⟨.inl t, x⟩ => ⟨t, x⟩
  | _ => P.toCvSigTot.dfltVal

/-- Reading back the images of values gives the values. -/
theorem extUnV_map_extV (vs : List (Val P.toCvSigTot)) :
    (vs.map (P.extV X)).map (P.extUnV X) = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨t, x⟩ := v
    exact congrArg (List.cons _) ih

/-- The encodings of an interface in the extension: the images of the arguments, and results and
events read back in `P`. -/
def extEnc {I : CvIface} (enc : ExportEnc P.toCvSigTot I) : ExportEnc (P.ext X).toCvSigTot I where
  idx := enc.idx
  arg o a := (enc.arg o a).map (P.extV X)
  res o vs := enc.res o (vs.map (P.extUnV X))
  ev e vs := enc.ev e (vs.map (P.extUnV X))

/-- **The encodings in the extension are along its value map.** -/
theorem extEnc_along {I : CvIface} (enc : ExportEnc P.toCvSigTot I) :
    ExportEnc.Along (P.extVal X) enc (P.extEnc X enc) where
  idx _ _ := rfl
  arg _ _ := rfl
  res o vs := congrArg (enc.res o) (P.extUnV_map_extV X vs)
  ev e vs := congrArg (enc.ev e) (P.extUnV_map_extV X vs)

/-- **The extension is conservative**: a game whose patterns bind or test realizes its image in
the extension with bound `0`, at encodings along the value map (`Pkg.indist_mapSig`). -/
theorem indist_ext {I : CvIface} (ρ : ParamVal) (G : Game P.toCvSigTot I)
    (enc : ExportEnc P.toCvSigTot I) (enc' : ExportEnc (P.ext X).toCvSigTot I)
    (henc : ExportEnc.Along (P.extVal X) enc enc')
    (hG : G.allDecl (fun _ b _ => b.noAppPat) = true) :
    Indist (G.game ρ enc).sys
      ((G.mapSig (P.extMap X) (ImpSig.Map.empty (P.extMap X)) id).game ρ enc').sys
      fun _ _ => 0 :=
  Pkg.indist_mapSig (P.extVal X) ρ G enc enc' henc hG

/-- **A game and its image in the extension realize one another** with bound `0`, at the
encodings `P.extEnc X enc`, when its patterns bind or test. -/
theorem indist_extEnc {I : CvIface} (ρ : ParamVal) (G : Game P.toCvSigTot I)
    (enc : ExportEnc P.toCvSigTot I) (hG : G.allDecl (fun _ b _ => b.noAppPat) = true) :
    Indist ((G.mapSig (P.extMap X) (ImpSig.Map.empty (P.extMap X)) id).game ρ
        (P.extEnc X enc)).sys (G.game ρ enc).sys (fun _ _ => 0) ∧
      Indist (G.game ρ enc).sys
        ((G.mapSig (P.extMap X) (ImpSig.Map.empty (P.extMap X)) id).game ρ
          (P.extEnc X enc)).sys (fun _ _ => 0) :=
  ⟨Pkg.mapSig_indist (P.extVal X) ρ G _ _ (P.extEnc_along X enc) hG,
    P.indist_ext X ρ G enc _ (P.extEnc_along X enc) hG⟩

end PrimSig

end CatCrypt.GameLang
