/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.CollTerm
public import CatCryptCore.GameLang.PrimSigTot

/-!
# The equality tests of collision terms at a coercing signature

At the coercing signature `PrimSig.toCvSigTot P`, an equality symbol `eqF` of argument types
`[a, a]` reads its second argument at the type `a`: a value of another type is read as the
default element. The test of a draw against a value `y` is therefore decided at the reading
`PrimSig.readAt P a y` of `y`, and `CollSyms.EqFn` holds with that reading as its map, for the
draws themselves (`f = none`, `t = a`) and for the values of a symbol of result type `a`.

## Main results

* `PrimSig.readAt` — the reading of a value at a type.
* `PrimSig.interp_mk_eq_readAt`, `PrimSig.interp_eq_readAt` — an equality symbol at a value of
  its argument type and any value decides equality with the reading of the second value.
* `PrimSig.eqFn_tot_none`, `PrimSig.eqFn_tot_some`, `PrimSig.eqValid_drawVal_tot` — the law
  `CollSyms.EqFn` and the hypothesis `CollTerm.EqValid` of a `drawVal` term at the coercing
  signature.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

/-- The reading of a value at the type `a`: its element when it has type `a`, the default element
of `a` otherwise. -/
def PrimSig.readAt (P : PrimSig) (a : P.Ty) (y : Val P.toCvSigTot) : Val P.toCvSigTot :=
  ⟨a, (P.get? a y).getD default⟩

namespace PrimSig

variable (P : PrimSig) (sy : CollSyms P.toCvSigTot) (a : P.Ty)
  (g : P.Car a → P.Car a → P.Car (P.cod sy.eqF))

/-- An equality symbol of argument types `[a, a]` whose typed function decides equality decides
equality of a value of type `a` with the reading of any value at `a`. -/
theorem interp_mk_eq_readAt (hd : P.dom sy.eqF = [a, a]) (hg : HEq (P.fn sy.eqF) g)
    (law : ∀ x y, (⟨P.cod sy.eqF, g x y⟩ : Val P.toCvSigTot) =
      P.toCvSigTot.boolVal (decide (x = y)))
    (u : P.Car a) (y : Val P.toCvSigTot) :
    P.toCvSigTot.interp sy.eqF [⟨a, u⟩, y] =
      P.toCvSigTot.boolVal (decide ((⟨a, u⟩ : Val P.toCvSigTot) = P.readAt a y)) := by
  have hu : (P.get? a ⟨a, u⟩).getD default = u := by simp
  refine (P.toCvSigTot_interp₂ sy.eqF a a g hd hg _ _).trans
    ((congrArg (fun z => (⟨P.cod sy.eqF, g z ((P.get? a y).getD default)⟩ : Val P.toCvSigTot))
      hu).trans ((law _ _).trans ?_))
  exact congrArg P.toCvSigTot.boolVal (decide_eq_decide.2
    ⟨fun e => by rw [readAt, ← e], fun e => eq_of_heq (Sigma.mk.inj e).2⟩)

/-- `PrimSig.interp_mk_eq_readAt` at a first value given with its type `a`. -/
theorem interp_eq_readAt (hd : P.dom sy.eqF = [a, a]) (hg : HEq (P.fn sy.eqF) g)
    (law : ∀ x y, (⟨P.cod sy.eqF, g x y⟩ : Val P.toCvSigTot) =
      P.toCvSigTot.boolVal (decide (x = y)))
    (w y : Val P.toCvSigTot) (hw : w.1 = a) :
    P.toCvSigTot.interp sy.eqF [w, y] = P.toCvSigTot.boolVal (decide (w = P.readAt a y)) := by
  obtain ⟨t, u⟩ := w
  cases hw
  exact P.interp_mk_eq_readAt sy _ g hd hg law u y

/-- **The test of a draw at a coercing signature**: the draws of type `a` are tested by `eqF`
against the reading of the compared value at `a`. -/
theorem eqFn_tot_none (hd : P.dom sy.eqF = [a, a]) (hg : HEq (P.fn sy.eqF) g)
    (law : ∀ x y, (⟨P.cod sy.eqF, g x y⟩ : Val P.toCvSigTot) =
      P.toCvSigTot.boolVal (decide (x = y))) :
    sy.EqFn a none (P.readAt a) :=
  fun _ y => P.interp_eq_readAt sy a g hd hg law _ y rfl

/-- **The test of a symbol at a draw at a coercing signature**: the values of a symbol `fF` of
result type `a` at the draws of type `t` are tested by `eqF` against the reading of the compared
value at `a`. -/
theorem eqFn_tot_some (fF : P.Fn) (t : P.Ty) (hd : P.dom sy.eqF = [a, a])
    (hg : HEq (P.fn sy.eqF) g)
    (law : ∀ x y, (⟨P.cod sy.eqF, g x y⟩ : Val P.toCvSigTot) =
      P.toCvSigTot.boolVal (decide (x = y))) (hfc : P.cod fF = a) :
    sy.EqFn t (some fF) (P.readAt a) :=
  fun _ y => P.interp_eq_readAt sy a g hd hg law _ y hfc

/-- **The equality hypothesis of a `drawVal` term at a coercing signature**, for a draw of the
argument type of `eqF`. -/
theorem eqValid_drawVal_tot (x : Var) (hd : P.dom sy.eqF = [a, a]) (hg : HEq (P.fn sy.eqF) g)
    (law : ∀ x y, (⟨P.cod sy.eqF, g x y⟩ : Val P.toCvSigTot) =
      P.toCvSigTot.boolVal (decide (x = y))) :
    (CollTerm.drawVal x a none).EqValid sy :=
  ⟨_, P.eqFn_tot_none sy a g hd hg law⟩

end PrimSig

end CatCrypt.GameLang
