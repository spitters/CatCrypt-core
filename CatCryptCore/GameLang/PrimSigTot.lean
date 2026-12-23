/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.TypedPrims

/-!
# The coercing interpretation of a signature of typed primitives

`PrimSig.toCvSig P` interprets a function symbol at an ill-typed argument list as the default
element of its result type, so that a law of a symbol stated at every argument value has no
instance there. The signature `PrimSig.toCvSigTot P` has the types, carriers, distributions and
symbols of `PrimSig.toCvSig P`, and interprets a symbol by reading each argument at its expected
type (`PrimSig.coerce`): a value of that type is its element, any other value is the default
element. A law "symbol at values = the typed function at the elements read off the values" then
holds at every value (`PrimSig.toCvSigTot_interp₂`), which is the form of the laws of the symbol
structures of the library (`Lib.TdpSyms`, `Lib.CpaSyms`, `Lib.KemCcaSyms`). The two
interpretations agree on argument lists that decode at the argument types
(`PrimSig.toCvSigTot_interp_eq_toCvSig`), and the coercing signature has a typed interpretation
(`PrimSig.toCvSigTot_typed`).

Equality of raw values (`S.interp eqF [a, b] = S.boolVal (decide (a = b))`) is not of this form
and holds under neither interpretation.

## Main results

* `PrimSig.coerce`, `PrimSig.coerce_vals`, `PrimSig.coerce_of_decode` — the typed tuple read off a
  list of values, on the values of a tuple and on a decoding list.
* `PrimSig.toCvSigTot` — the coercing signature.
* `PrimSig.toCvSigTot_interp`, `PrimSig.toCvSigTot_interp₁`, `PrimSig.toCvSigTot_interp₂` — a
  symbol on the values of a tuple, and a unary and a binary symbol at every value.
* `PrimSig.toCvSigTot_interp_eq_toCvSig`, `PrimSig.toCvSigTot_interp_eq_toCvSig_of_types` — the
  agreement with `toCvSig` on decoding and on well-typed argument lists.
* `PrimSig.vals_toTProd_tot`, `PrimSig.toCvSigTot_typed` — the values of a heterogeneous list, and
  the typed interpretation of the coercing signature.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

namespace PrimSig

variable (P : PrimSig)

/-- The typed tuple read off a list of values at the types `l`: a value of the expected type is
its element, any other value and a missing value are the default element. -/
def coerce : (l : List P.Ty) → List ((t : P.Ty) × P.Car t) → List.TProd P.Car l
  | [], _ => ⟨⟩
  | t :: l, vs => (((vs.head?.bind (P.get? t)).getD default), coerce l vs.tail)

/-- The values of a typed tuple are read as the tuple. -/
theorem coerce_vals : ∀ (l : List P.Ty) (as : List.TProd P.Car l), P.coerce l (P.vals l as) = as
  | [], _ => rfl
  | t :: l, as => by
    simp [coerce, vals, coerce_vals l as.2]
    rfl

/-- A list of values that decodes at the types `l` is read as its decoding. -/
theorem coerce_of_decode : ∀ (l : List P.Ty) (vs : List ((t : P.Ty) × P.Car t))
    (as : List.TProd P.Car l), P.decode l vs = some as → P.coerce l vs = as
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [decode] at h
  | _ :: _, [], _, h => by simp [decode] at h
  | t :: l, v :: vs, as, h => by
    simp only [decode] at h
    rcases ha : P.get? t v with _ | a
    · simp [ha] at h
    · rcases hbs : P.decode l vs with _ | bs
      · simp [ha, hbs] at h
      · have h' : (a, bs) = as := by grind
        subst h'
        simp [coerce, ha, coerce_of_decode l vs bs hbs]

/-- A list of values whose types are `l` decodes at `l`. -/
theorem decode_isSome_of_types : ∀ (l : List P.Ty) (vs : List ((t : P.Ty) × P.Car t)),
    vs.map Sigma.fst = l → (P.decode l vs).isSome
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | t :: l, ⟨t', a⟩ :: vs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 (decode_isSome_of_types l vs h)
    simp [decode, hbs]

/-- **The coercing signature of a signature of typed primitives**: the types, carriers,
distributions and symbols of `toCvSig`, with each argument list of a function symbol read as a
typed tuple by `coerce`. A law of the primitives stated over the carriers holds at every value. -/
def toCvSigTot : CvSig where
  Ty := P.Ty
  Car := P.Car
  dist := P.dist
  Fn := P.Fn
  dom := P.dom
  cod := P.cod
  interp f vs := ⟨P.cod f, TFun.apply (P.fn f) (P.coerce (P.dom f) vs)⟩
  boolTy := P.boolTy
  ofBool := P.ofBool
  idxTy := P.idxTy
  ofIdx := P.ofIdx
  toIdx := P.toIdx
  toIdx_ofIdx := P.toIdx_ofIdx
  EvName := P.EvName
  TblName := P.TblName
  tblTy := P.tblTy

/-- On the values of a typed tuple the coercing interpretation is the typed function. -/
theorem toCvSigTot_interp (f : P.Fn) (as : List.TProd P.Car (P.dom f)) :
    P.toCvSigTot.interp f (P.vals (P.dom f) as) = ⟨P.cod f, TFun.apply (P.fn f) as⟩ := by
  simp [toCvSigTot, coerce_vals]

/-- A law of a unary symbol at every value: the typed function at the element read off the
value. -/
theorem toCvSigTot_interp₁ (f : P.Fn) (a : P.Ty) (g : P.Car a → P.Car (P.cod f))
    (hd : P.dom f = [a]) (hg : HEq (P.fn f) g) (v : (t : P.Ty) × P.Car t) :
    P.toCvSigTot.interp f [v] = ⟨P.cod f, g ((P.get? a v).getD default)⟩ := by
  simp only [toCvSigTot]
  congr 1
  generalize P.fn f = h at hg
  generalize P.dom f = d at hd h hg
  subst hd
  cases hg
  rfl

/-- A law of a binary symbol at every pair of values: the typed function at the elements read off
the two values. This is the form of the laws of the symbol structures of the library
(`Lib.TdpSyms.interp_f`, `Lib.CpaSyms.interp_at`, `Lib.KemCcaSyms.interp_pk`). -/
theorem toCvSigTot_interp₂ (f : P.Fn) (a b : P.Ty) (g : P.Car a → P.Car b → P.Car (P.cod f))
    (hd : P.dom f = [a, b]) (hg : HEq (P.fn f) g) (v w : (t : P.Ty) × P.Car t) :
    P.toCvSigTot.interp f [v, w] =
      ⟨P.cod f, g ((P.get? a v).getD default) ((P.get? b w).getD default)⟩ := by
  simp only [toCvSigTot]
  congr 1
  generalize P.fn f = h at hg
  generalize P.dom f = d at hd h hg
  subst hd
  cases hg
  rfl

/-- **Agreement with `toCvSig` on decoding arguments**: on an argument list that decodes at the
argument types of a symbol, the coercing interpretation is the interpretation of `toCvSig`. -/
theorem toCvSigTot_interp_eq_toCvSig (f : P.Fn) (vs : List ((t : P.Ty) × P.Car t))
    (h : (P.decode (P.dom f) vs).isSome) : P.toCvSigTot.interp f vs = P.toCvSig.interp f vs := by
  obtain ⟨as, has⟩ := Option.isSome_iff_exists.1 h
  simp [toCvSigTot, toCvSig, has, coerce_of_decode P _ vs as has]

/-- **Agreement with `toCvSig` on well-typed arguments**: on an argument list whose types are the
argument types of a symbol, the coercing interpretation is the interpretation of `toCvSig`. -/
theorem toCvSigTot_interp_eq_toCvSig_of_types (f : P.Fn) (vs : List ((t : P.Ty) × P.Car t))
    (h : vs.map Sigma.fst = P.dom f) : P.toCvSigTot.interp f vs = P.toCvSig.interp f vs :=
  P.toCvSigTot_interp_eq_toCvSig f vs (P.decode_isSome_of_types _ vs h)

/-- **The values of a heterogeneous list are the values of its tuple**, at the coercing
signature. -/
theorem vals_toTProd_tot :
    ∀ {ts : List P.toCvSigTot.Ty} (xs : HList P.toCvSigTot.Car ts),
      xs.vals = P.vals ts (HList.toTProd P xs)
  | [], .nil => rfl
  | _ :: _, .cons x xs => by
    rw [HList.vals, vals_toTProd_tot xs]
    rfl

end PrimSig

/-- **The typed interpretation of the coercing signature**: a function symbol is its typed
function at the tuple of a heterogeneous list of its argument carriers. -/
def PrimSig.toCvSigTot_typed (P : PrimSig) : (P.toCvSigTot).Typed where
  interpT f xs := TFun.apply (P.fn f) (HList.toTProd P xs)
  interp_vals f xs :=
    (congrArg ((P.toCvSigTot).interp f) (P.vals_toTProd_tot xs)).trans
      (P.toCvSigTot_interp f (HList.toTProd P xs))

end CatCrypt.GameLang
