/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Syntax
public import Mathlib.Data.Prod.TProd

/-!
# Signatures of the game language from typed primitives

A signature `CvSig` interprets its function symbols on dynamically typed values. A signature of
typed primitives `PrimSig` has the same fields with the interpretation of each function symbol a
curried function of its argument carriers, `TFun Car [t₁, …, tₙ] t = Car t₁ → … → Car tₙ → Car t`.
`PrimSig.toCvSig` is the signature whose interpretation decodes the arguments at the argument
types of the symbol, applies the typed function, and returns the default element of the result
type when an argument has another type or the number of arguments differs.

## Main results

* `TFun`, `TFun.apply` — curried functions over a list of argument types, and their application
  to a typed argument tuple (`List.TProd`).
* `PrimSig`, `PrimSig.toCvSig` — signatures of typed primitives and their signatures of the game
  language.
* `PrimSig.get?`, `PrimSig.decode`, `PrimSig.vals` — decoding of values at a type and at a list of
  types, and the values of a typed argument tuple.
* `PrimSig.toCvSig_interp` — on the values of a typed argument tuple, the interpretation is the
  typed function applied to the tuple; `PrimSig.toCvSig_interp_of_decode_eq_none` — on ill-typed
  arguments, it is the default element.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

/-- Curried functions over the argument types `l` with result type `t`:
`TFun Car [t₁, …, tₙ] t = Car t₁ → … → Car tₙ → Car t`. -/
def TFun {Ty : Type} (Car : Ty → Type) : List Ty → Ty → Type
  | [], t => Car t
  | a :: l, t => Car a → TFun Car l t

/-- A curried function applied to a typed argument tuple. -/
def TFun.apply {Ty : Type} {Car : Ty → Type} :
    {l : List Ty} → {t : Ty} → TFun Car l t → List.TProd Car l → Car t
  | [], _, f, _ => f
  | _ :: _, _, f, as => TFun.apply (f as.1) as.2

/-- A signature of typed primitives: the fields of `CvSig`, with the interpretation of each
function symbol a curried function of its argument carriers. -/
structure PrimSig where
  /-- Type codes. -/
  Ty : Type
  /-- Type codes have decidable equality. -/
  [decTy : DecidableEq Ty]
  /-- The carrier of a type code. -/
  Car : Ty → Type
  /-- Carriers have decidable equality. -/
  [decCar : ∀ t, DecidableEq (Car t)]
  /-- Carriers have a default element. -/
  [inhCar : ∀ t, Inhabited (Car t)]
  /-- The default distribution of a type, drawn by `x <-R t`. -/
  dist : (t : Ty) → PMF (Car t)
  /-- Function symbols. -/
  Fn : Type
  /-- Function symbols have decidable equality. -/
  [decFn : DecidableEq Fn]
  /-- Argument types of a function symbol. -/
  dom : Fn → List Ty
  /-- Result type of a function symbol. -/
  cod : Fn → Ty
  /-- Interpretation of a function symbol as a curried function of its argument carriers. -/
  fn : (f : Fn) → TFun Car (dom f) (cod f)
  /-- The type of Booleans. -/
  boolTy : Ty
  /-- The encoding of Booleans. -/
  ofBool : Bool → Car boolTy
  /-- The type of replication indices. -/
  idxTy : Ty
  /-- The encoding of replication indices. -/
  ofIdx : ℕ → Car idxTy
  /-- The decoding of replication indices. -/
  toIdx : Car idxTy → ℕ
  /-- Decoding inverts encoding. -/
  toIdx_ofIdx : ∀ n, toIdx (ofIdx n) = n
  /-- Event names. -/
  EvName : Type
  /-- Event names have decidable equality. -/
  [decEv : DecidableEq EvName]
  /-- Table names. -/
  TblName : Type
  /-- Table names have decidable equality. -/
  [decTbl : DecidableEq TblName]
  /-- Types of the entries of a table. -/
  tblTy : TblName → List Ty

attribute [instance] PrimSig.decTy PrimSig.decCar PrimSig.inhCar PrimSig.decFn PrimSig.decEv
  PrimSig.decTbl

namespace PrimSig

variable (P : PrimSig)

/-- The element of the carrier of `t` held by a dynamically typed value whose type is `t`;
`none` for a value of another type. -/
def get? (t : P.Ty) (v : (t : P.Ty) × P.Car t) : Option (P.Car t) :=
  if h : v.1 = t then some (h ▸ v.2) else none

/-- Decoding of a list of dynamically typed values at the types `l`: the typed tuple when the
values have the types `l`, `none` otherwise. -/
def decode : (l : List P.Ty) → List ((t : P.Ty) × P.Car t) → Option (List.TProd P.Car l)
  | [], [] => some ⟨⟩
  | t :: l, v :: vs => (P.get? t v).bind fun a => (decode l vs).map fun as => (a, as)
  | _, _ => none

/-- The dynamically typed values of a typed tuple at the types `l`. -/
def vals : (l : List P.Ty) → List.TProd P.Car l → List ((t : P.Ty) × P.Car t)
  | [], _ => []
  | t :: l, as => ⟨t, as.1⟩ :: vals l as.2

/-- The signature of the game language of a signature of typed primitives: the interpretation
of a function symbol decodes its arguments at its argument types and applies its typed function,
and is the default element of its result type on ill-typed arguments. -/
def toCvSig : CvSig where
  Ty := P.Ty
  Car := P.Car
  dist := P.dist
  Fn := P.Fn
  dom := P.dom
  cod := P.cod
  interp f vs := ⟨P.cod f, match P.decode (P.dom f) vs with
    | some as => TFun.apply (P.fn f) as
    | none => default⟩
  boolTy := P.boolTy
  ofBool := P.ofBool
  idxTy := P.idxTy
  ofIdx := P.ofIdx
  toIdx := P.toIdx
  toIdx_ofIdx := P.toIdx_ofIdx
  EvName := P.EvName
  TblName := P.TblName
  tblTy := P.tblTy

/-- A value of type `t` decodes at `t` to its element. -/
@[simp] theorem get?_mk (t : P.Ty) (a : P.Car t) : P.get? t ⟨t, a⟩ = some a := by
  simp [get?]

/-- The values of a typed tuple decode to the tuple. -/
@[simp] theorem decode_vals : ∀ (l : List P.Ty) (as : List.TProd P.Car l),
    P.decode l (P.vals l as) = some as
  | [], _ => rfl
  | t :: l, as => by simp [decode, vals, decode_vals l as.2]; rfl

/-- The values of a typed tuple at the types `l` have the types `l`. -/
@[simp] theorem vals_map_fst : ∀ (l : List P.Ty) (as : List.TProd P.Car l),
    (P.vals l as).map (·.1) = l
  | [], _ => rfl
  | t :: l, as => by simp [vals, vals_map_fst l as.2]

/-- **Interpretation on typed arguments.** On the values of a typed tuple at the argument types
of a function symbol, the interpretation of `toCvSig` is the typed function applied to the
tuple. -/
@[simp] theorem toCvSig_interp (f : P.Fn) (as : List.TProd P.Car (P.dom f)) :
    P.toCvSig.interp f (P.vals (P.dom f) as) = ⟨P.cod f, TFun.apply (P.fn f) as⟩ := by
  simp [toCvSig]

/-- On arguments that do not decode at the argument types of a function symbol, the
interpretation of `toCvSig` is the default element of the result type. -/
theorem toCvSig_interp_of_decode_eq_none (f : P.Fn) (vs : List ((t : P.Ty) × P.Car t))
    (h : P.decode (P.dom f) vs = none) :
    P.toCvSig.interp f vs = ⟨P.cod f, (default : P.Car (P.cod f))⟩ := by
  simp [toCvSig, h]

end PrimSig

end CatCrypt.GameLang
