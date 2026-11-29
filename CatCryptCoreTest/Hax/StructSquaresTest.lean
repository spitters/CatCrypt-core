/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Hax.StructSquares

/-!
# Tests of the transfer squares of extracted structures

Synthetic structures in the style of the hax emitter: `Inner` with two fields, `Rec` with five
fields (an `Option` field, a nested structure, a constant field and a pair as the last field),
and the one-field `Wrap`. Accessors are spelled `«T.f»`, `«.f»` and `«T.0»`; three
definitions of the shape of an accessor that read no field are not taken as accessors. Each
structure has a model with an encoding `M.enc`; `hax_struct_squares` adds the squares, and
`param_guard` closes goals through the accessor squares, the constructor rules and the update
rules.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.HaxStructSquaresTest

open Transfer

/-- Tuple-encoded type for a structure with an index and a key. -/
abbrev Inner_T := Int × Array Int

/-- Struct constructor. -/
def Inner (idx : Int) (key : Array Int) : Inner_T := (idx, key)

/-- Accessor of `idx`. -/
def «Inner.idx» (x : Inner_T) := x.1

/-- Accessor of `key`, unprefixed. -/
def «.key» (x : Inner_T) := x.2

/-- Tuple-encoded type for a structure with five fields, the last a pair. -/
abbrev Rec_T := Array Int × Option Int × Inner_T × Int × (Int × Int)

/-- Struct constructor. -/
def Rec (tag : Array Int) (opt : Option Int) (inner : Inner_T) (flag : Int) (pair : Int × Int) :
    Rec_T := (tag, opt, inner, flag, pair)

/-- Accessor of `tag`. -/
def «Rec.tag» (x : Rec_T) := x.1
/-- Accessor of `opt`, unprefixed. -/
def «.opt» (x : Rec_T) := x.2.1
/-- Accessor of `inner`. -/
def «Rec.inner» (x : Rec_T) := x.2.2.1
/-- Accessor of `flag`. -/
def «Rec.flag» (x : Rec_T) := x.2.2.2.1
/-- Accessor of `pair`, unprefixed. -/
def «.pair» (x : Rec_T) := x.2.2.2.2

/-- Not an accessor: a read into the last field. -/
def readIntoPair (x : Rec_T) := x.2.2.2.2.1
/-- Not an accessor: the tail of the tuple. -/
def readTail (x : Rec_T) := x.2
/-- Not an accessor: the argument type is not `Rec_T` as written. -/
def readUnnamed (x : Array Int × Option Int × Inner_T × Int × (Int × Int)) := x.1

/-- Tuple-encoded type of a one-field structure. -/
abbrev Wrap_T := Array Int
/-- Struct constructor of the one-field structure. -/
def Wrap (bytes : Array Int) : Wrap_T := bytes
/-- Accessor of the one field. -/
def «Wrap.0» (x : Wrap_T) := x

/-- Model of `Inner`. -/
structure MInner where
  /-- The index. -/
  idx : Nat
  /-- The key. -/
  key : List Int

/-- The encoding of `MInner`. -/
def MInner.enc (m : MInner) : Inner_T := Inner (m.idx : Int) m.key.toArray

/-- Model of `Rec`. -/
structure MRec where
  /-- The tag. -/
  tag : List Int
  /-- An optional value. -/
  opt : Option Nat
  /-- The inner structure. -/
  inner : MInner
  /-- A counter. -/
  cnt : Nat

/-- The encoding of `MRec`: a constant flag, and the counter twice. -/
def MRec.enc (m : MRec) : Rec_T :=
  Rec m.tag.toArray (m.opt.map Int.ofNat) m.inner.enc 0 ((m.cnt : Int), (m.cnt : Int) + 1)

/-- Model of `Wrap`. -/
structure MWrap where
  /-- The bytes. -/
  bytes : List Int

/-- The encoding of `MWrap`. -/
def MWrap.enc (m : MWrap) : Wrap_T := Wrap m.bytes.toArray

/--
info: hax_struct_squares CatCrypt.HaxStructSquaresTest.Inner CatCrypt.HaxStructSquaresTest.MInner: [CatCrypt.HaxStructSquaresTest.MInner.enc.relatedFun_idx,
 CatCrypt.HaxStructSquaresTest.MInner.enc.relatedFun_key,
 CatCrypt.HaxStructSquaresTest.MInner.enc.related_ctor,
 CatCrypt.HaxStructSquaresTest.MInner.enc.related_update_idx,
 CatCrypt.HaxStructSquaresTest.MInner.enc.related_update_key]
-/
#guard_msgs in
hax_struct_squares Inner MInner

/--
info: hax_struct_squares CatCrypt.HaxStructSquaresTest.Rec CatCrypt.HaxStructSquaresTest.MRec: [CatCrypt.HaxStructSquaresTest.MRec.enc.relatedFun_tag,
 CatCrypt.HaxStructSquaresTest.MRec.enc.relatedFun_opt,
 CatCrypt.HaxStructSquaresTest.MRec.enc.relatedFun_inner,
 CatCrypt.HaxStructSquaresTest.MRec.enc.relatedFun_pair,
 CatCrypt.HaxStructSquaresTest.MRec.enc.related_ctor,
 CatCrypt.HaxStructSquaresTest.MRec.enc.related_update_tag,
 CatCrypt.HaxStructSquaresTest.MRec.enc.related_update_opt,
 CatCrypt.HaxStructSquaresTest.MRec.enc.related_update_inner,
 CatCrypt.HaxStructSquaresTest.MRec.enc.related_update_pair]
-/
#guard_msgs in
hax_struct_squares Rec MRec

/--
info: hax_struct_squares CatCrypt.HaxStructSquaresTest.Wrap CatCrypt.HaxStructSquaresTest.MWrap: [CatCrypt.HaxStructSquaresTest.MWrap.enc.relatedFun_bytes,
 CatCrypt.HaxStructSquaresTest.MWrap.enc.related_ctor]
-/
#guard_msgs in
hax_struct_squares Wrap MWrap

/-- A model of `Inner` whose key is computed from the whole model. -/
structure MPair where
  /-- The index. -/
  a : Nat
  /-- A second number. -/
  b : Nat

/-- The key of a pair: both numbers. -/
def MPair.key (p : MPair) : List Int := [(p.a : Int), (p.b : Int)]

/-- The encoding of `MPair`: the key reads the whole model, so no update rule is added. -/
def MPair.enc (p : MPair) : Inner_T := Inner (p.a : Int) (MPair.key p).toArray

/--
info: hax_struct_squares CatCrypt.HaxStructSquaresTest.Inner CatCrypt.HaxStructSquaresTest.MPair: [CatCrypt.HaxStructSquaresTest.MPair.enc.relatedFun_idx,
 CatCrypt.HaxStructSquaresTest.MPair.enc.relatedFun_key,
 CatCrypt.HaxStructSquaresTest.MPair.enc.related_ctor]
-/
#guard_msgs in
hax_struct_squares Inner MPair

/-- A model whose encoding is not an application of the constructor. -/
structure MBad where
  /-- The model. -/
  val : MInner

/-- The encoding of `MBad`, through another definition. -/
def MBad.enc (w : MBad) : Inner_T := MInner.enc w.val

/--
error: hax_struct_squares: the body of CatCrypt.HaxStructSquaresTest.MBad.enc is not an application of CatCrypt.HaxStructSquaresTest.Inner
-/
#guard_msgs in
hax_struct_squares Inner MBad

/-- The accessor square of a nested structure. -/
example : RelatedFun MRec.enc MInner.enc MRec.inner «Rec.inner» := inferInstance

/-- The key square of `MPair` reads the whole model. -/
example : RelatedFun MPair.enc (fun p => (MPair.key p).toArray) id «.key» := inferInstance

/-- An accessor of a nested structure, by descent. -/
example (m : MRec) (x : Rec_T) [Related MRec.enc m x] :
    Related MInner.enc m.inner («Rec.inner» x) := by
  param_guard

/-- An accessor, from an equation goal across carriers. -/
example (m : MRec) (x : Rec_T) [Related MRec.enc m x] : m.tag.toArray = «Rec.tag» x := by
  param_guard

/-- The unprefixed accessor of an `Option` field. -/
example (m : MRec) (x : Rec_T) [Related MRec.enc m x] :
    Option.map Int.ofNat m.opt = «.opt» x := by
  param_guard

/-- The accessor of a one-field structure. -/
example (m : MWrap) (x : Wrap_T) [Related MWrap.enc m x] : m.bytes.toArray = «Wrap.0» x := by
  param_guard

/-- The constructor rule: the fields are related to abstract encoded fields, the constant
    field to its constant, the pair to its encoding. -/
example (a : List Int) (ta : Array Int) (o : Option Nat) (i : MInner) (xi : Inner_T) (c : Nat)
    [Related List.toArray a ta] [Related MInner.enc i xi] :
    MRec.enc ⟨a, o, i, c⟩ = Rec ta (o.map Int.ofNat) xi 0 ((c : Int), (c : Int) + 1) := by
  param_guard

/-- The update rule of a middle field. -/
example (m : MRec) (x : Rec_T) (i : MInner) (xi : Inner_T) [Related MRec.enc m x]
    [Related MInner.enc i xi] :
    MRec.enc { m with inner := i } =
      Hax.struct_update_snd x (Hax.struct_update_snd x.2 (Hax.struct_update_fst x.2.2 xi)) := by
  param_guard

/-- The update rule of the first field. -/
example (m : MRec) (x : Rec_T) (l : List Int) (tl : Array Int) [Related MRec.enc m x]
    [Related List.toArray l tl] :
    MRec.enc { m with tag := l } = Hax.struct_update_fst x tl := by
  param_guard

/-- The update of the last field, by the generated rule. -/
example (m : MRec) (x : Rec_T) (c : Nat) [Related MRec.enc m x] :
    Related MRec.enc { m with cnt := c }
      (Hax.struct_update_snd x (Hax.struct_update_snd x.2 (Hax.struct_update_snd x.2.2
        (Hax.struct_update_snd x.2.2.2 ((c : Int), (c : Int) + 1))))) :=
  MRec.enc.related_update_pair inferInstance ⟨rfl⟩ trivial

end CatCrypt.HaxStructSquaresTest
