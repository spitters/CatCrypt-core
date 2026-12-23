/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.PrimSigTot
public import CatCryptCore.GameLang.Pass.Simplify

/-!
# Boolean rewrite rules at the coercing signature

Rules of CryptoVerif's `simplify` on Boolean terms, valid at every environment of the coercing
signature `PrimSig.toCvSigTot`: the reflexivity of an equality symbol, `eq(x, x) -> true`, and the
unit laws of a conjunction, `true && f(xs) -> f(xs)` and `f(xs) && true -> f(xs)`, at an
application of a symbol `f` with Boolean result. A unit law at a metavariable, `true && x -> x`,
is not valid at this signature: a value of another type is read as the default Boolean on the
left side only. The absorbing laws of a conjunction, `x && false -> false` and
`false && x -> false`, hold at every term `x`. Each law is stated with the typed function of the
symbol, as `PrimSig.toCvSigTot_interp₂` reads it.

## Main results

* `PrimSig.get?_self` — the element of a value of the expected type.
* `PrimSig.refl_valid` — the reflexivity rule of an equality symbol.
* `PrimSig.andTrue_valid`, `PrimSig.trueAnd_valid` — the unit laws of a conjunction at an
  application of a Boolean symbol.
* `PrimSig.andFalse_valid`, `PrimSig.falseAnd_valid` — the absorbing laws of a conjunction.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

namespace PrimSig

variable (P : PrimSig)

/-- The element of a value whose type is the expected type is its element. -/
theorem get?_self (t : P.Ty) (x : P.Car t) : P.get? t ⟨t, x⟩ = some x := by
  simp [get?]

/-- **The reflexivity rule of an equality symbol** `f(x, x) -> t()`: for a symbol `f` over two
arguments of type `a` whose typed function is true on equal elements, as the value of the
constant `t`. -/
theorem refl_valid (f t : P.Fn) (a : P.Ty) (g : P.Car a → P.Car a → P.Car (P.cod f))
    (hd : P.dom f = [a, a]) (hg : HEq (P.fn f) g)
    (law : ∀ x, (⟨P.cod f, g x x⟩ : (u : P.Ty) × P.Car u) = P.toCvSigTot.interp t []) :
    Rule.Valid (S := P.toCvSigTot) (.app f [.var 0 [], .var 0 []]) (.app t []) [] := by
  intro e _
  change P.toCvSigTot.interp f [(Exp.var 0 []).eval e, (Exp.var 0 []).eval e] =
    P.toCvSigTot.interp t []
  exact (P.toCvSigTot_interp₂ f a a g hd hg _ _).trans (law _)

/-- **The left unit law of a conjunction** `andF(t(), f(xs)) -> f(xs)`, for a conjunction over
two arguments of type `b`, a constant `t` of value `tt` in `b`, and a symbol `f` with result type
`b`, where `tt` is a left unit of the typed function of the conjunction. -/
theorem trueAnd_valid (andF t f : P.Fn) (b : P.Ty) (g : P.Car b → P.Car b → P.Car (P.cod andF))
    (hd : P.dom andF = [b, b]) (hg : HEq (P.fn andF) g) (tt : P.Car b)
    (ht : P.toCvSigTot.interp t [] = ⟨b, tt⟩) (hf : P.cod f = b)
    (law : ∀ y, (⟨P.cod andF, g tt y⟩ : (u : P.Ty) × P.Car u) = ⟨b, y⟩)
    (xs : List (Exp P.toCvSigTot)) :
    Rule.Valid (S := P.toCvSigTot) (.app andF [.app t [], .app f xs]) (.app f xs) [] := by
  intro e _
  change P.toCvSigTot.interp andF
      [P.toCvSigTot.interp t [], P.toCvSigTot.interp f (Exp.evalList e xs)] =
    P.toCvSigTot.interp f (Exp.evalList e xs)
  have key : ∀ v : (u : P.Ty) × P.Car u, v.1 = b →
      P.toCvSigTot.interp andF [P.toCvSigTot.interp t [], v] = v := by
    rintro ⟨c, y⟩ h1
    dsimp only at h1
    subst h1
    refine (P.toCvSigTot_interp₂ andF _ _ g hd hg _ _).trans ?_
    have ht' : P.get? c (P.toCvSigTot.interp t []) = some tt := by
      rw [ht]
      exact P.get?_self c tt
    rw [ht', get?_self, Option.getD_some, Option.getD_some]
    exact law y
  exact key _ hf

/-- **The right unit law of a conjunction** `andF(f(xs), t()) -> f(xs)`, for a conjunction over
two arguments of type `b`, a constant `t` of value `tt` in `b`, and a symbol `f` with result type
`b`, where `tt` is a right unit of the typed function of the conjunction. -/
theorem andTrue_valid (andF t f : P.Fn) (b : P.Ty) (g : P.Car b → P.Car b → P.Car (P.cod andF))
    (hd : P.dom andF = [b, b]) (hg : HEq (P.fn andF) g) (tt : P.Car b)
    (ht : P.toCvSigTot.interp t [] = ⟨b, tt⟩) (hf : P.cod f = b)
    (law : ∀ y, (⟨P.cod andF, g y tt⟩ : (u : P.Ty) × P.Car u) = ⟨b, y⟩)
    (xs : List (Exp P.toCvSigTot)) :
    Rule.Valid (S := P.toCvSigTot) (.app andF [.app f xs, .app t []]) (.app f xs) [] := by
  intro e _
  change P.toCvSigTot.interp andF
      [P.toCvSigTot.interp f (Exp.evalList e xs), P.toCvSigTot.interp t []] =
    P.toCvSigTot.interp f (Exp.evalList e xs)
  have key : ∀ v : (u : P.Ty) × P.Car u, v.1 = b →
      P.toCvSigTot.interp andF [v, P.toCvSigTot.interp t []] = v := by
    rintro ⟨c, y⟩ h1
    dsimp only at h1
    subst h1
    refine (P.toCvSigTot_interp₂ andF _ _ g hd hg _ _).trans ?_
    have ht' : P.get? c (P.toCvSigTot.interp t []) = some tt := by
      rw [ht]
      exact P.get?_self c tt
    rw [ht', get?_self, Option.getD_some, Option.getD_some]
    exact law y
  exact key _ hf

/-- **The right absorbing law of a conjunction** `andF(x, fa()) -> fa()`, for a conjunction over
two arguments of type `b` and a constant `fa` of value `ff` in `b`, where `ff` is right absorbing
for the typed function of the conjunction. The law holds at every term `x`: a value of another
type is read as the default element, and the result is `ff` at every element. -/
theorem andFalse_valid (andF fa : P.Fn) (b : P.Ty)
    (g : P.Car b → P.Car b → P.Car (P.cod andF))
    (hd : P.dom andF = [b, b]) (hg : HEq (P.fn andF) g) (ff : P.Car b)
    (hf : P.toCvSigTot.interp fa [] = ⟨b, ff⟩)
    (law : ∀ y, (⟨P.cod andF, g y ff⟩ : (u : P.Ty) × P.Car u) = ⟨b, ff⟩)
    (x : Exp P.toCvSigTot) :
    Rule.Valid (S := P.toCvSigTot) (.app andF [x, .app fa []]) (.app fa []) [] := by
  intro e _
  change P.toCvSigTot.interp andF [x.eval e, P.toCvSigTot.interp fa []] =
    P.toCvSigTot.interp fa []
  have hff : P.get? b (P.toCvSigTot.interp fa []) = some ff := by
    rw [hf]
    exact P.get?_self b ff
  refine (P.toCvSigTot_interp₂ andF b b g hd hg _ _).trans ?_
  rw [hff, Option.getD_some]
  exact (law _).trans hf.symm

/-- **The left absorbing law of a conjunction** `andF(fa(), x) -> fa()`, for a conjunction over
two arguments of type `b` and a constant `fa` of value `ff` in `b`, where `ff` is left absorbing
for the typed function of the conjunction. The law holds at every term `x`. -/
theorem falseAnd_valid (andF fa : P.Fn) (b : P.Ty)
    (g : P.Car b → P.Car b → P.Car (P.cod andF))
    (hd : P.dom andF = [b, b]) (hg : HEq (P.fn andF) g) (ff : P.Car b)
    (hf : P.toCvSigTot.interp fa [] = ⟨b, ff⟩)
    (law : ∀ y, (⟨P.cod andF, g ff y⟩ : (u : P.Ty) × P.Car u) = ⟨b, ff⟩)
    (x : Exp P.toCvSigTot) :
    Rule.Valid (S := P.toCvSigTot) (.app andF [.app fa [], x]) (.app fa []) [] := by
  intro e _
  change P.toCvSigTot.interp andF [P.toCvSigTot.interp fa [], x.eval e] =
    P.toCvSigTot.interp fa []
  have hff : P.get? b (P.toCvSigTot.interp fa []) = some ff := by
    rw [hf]
    exact P.get?_self b ff
  refine (P.toCvSigTot_interp₂ andF b b g hd hg _ _).trans ?_
  rw [hff, Option.getD_some]
  exact (law _).trans hf.symm

end PrimSig

end CatCrypt.GameLang
