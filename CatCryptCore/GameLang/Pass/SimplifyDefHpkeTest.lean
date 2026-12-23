/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public meta import CatCryptCore.GameLang.Pass.SimplifyDef
public meta import CatCryptCore.GameLang.BoolRules
public meta import CatCryptCore.Crypto.CryptoVerifLogic.Import.HPKEBase.Games_1_9
public meta import CatCryptCore.Crypto.CryptoVerifLogic.Import.HPKEBase.Games_17_22
public import CatCryptCore.GameLang.Pass.SimplifyDef
public import CatCryptCore.GameLang.BoolRules
public import CatCryptCore.Crypto.CryptoVerifLogic.Import.HPKEBase.Games_1_9
public import CatCryptCore.Crypto.CryptoVerifLogic.Import.HPKEBase.Games_17_22

/-!
# `simplifyDef` on the `find` conditions of HPKE Base games 5 and 21

CryptoVerif's `simplify` from game 5 to game 6 of the HPKE Base trace replaces `(i = i) && c` by
`c` in a condition of a `find` of `Oadec`, and from game 21 to game 22 it replaces
`e && (i = i) && c` by `e && c`. `simplifyDef` rewrites the conditions of `find` under the facts
of their branches with the reflexivity rule of `eq_idx` and the unit laws of `&&` at the Boolean
symbols (`PrimSig.refl_valid`, `PrimSig.trueAnd_valid`, `PrimSig.andTrue_valid`), and the exact
hop then accepts the target game. The checks are compiled evaluation (`native_decide`) at the
closed instance, as for the other step lists on the imported games.

## Main results

* `hpkeCvEqIdxRefl_valid`, `hpkeCvTrueAnd_valid`, `hpkeCvAndTrue_valid`,
  `hpkeCvAndFalse_valid`, `hpkeCvFalseAnd_valid` — the rules at the signature of HPKE Base.
* `hpkeCvContraCond_rw`, `hpkeCvContraCond_refuted` — a contradictory condition rewrites to
  `false` and is refuted.
* `hpkeCvFindRules` — the rule set.
* `hpkeCvFindSteps₅_run`, `hpkeCvFindSteps₂₁_run` — the checker accepts 5 → 6 and 21 → 22.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.HPKEBase

open CatCrypt.GameLang

/-- **Reflexivity of the equality of indices** at the signature of HPKE Base:
`eq_idx(x, x) -> true`. -/
theorem hpkeCvEqIdxRefl_valid (P : HpkeCvPrims) :
    Rule.Valid (S := hpkeCvSig P) (.app HpkeCvFn.eq_idx [.var 0 [], .var 0 []])
      (.app HpkeCvFn.ctrue []) [] :=
  (hpkeCvPrim P).refl_valid HpkeCvFn.eq_idx HpkeCvFn.ctrue HpkeCvTy.idx
    (fun a b : ℕ => decide (a = b)) rfl HEq.rfl fun (x : ℕ) =>
      congrArg (Sigma.mk _) (decide_eq_true (rfl : x = x))

/-- **The left unit law of `&&`** at an application of a Boolean symbol `f` of HPKE Base:
`true && f(xs) -> f(xs)`. -/
theorem hpkeCvTrueAnd_valid (P : HpkeCvPrims) (f : HpkeCvFn)
    (hf : (hpkeCvPrim P).cod f = HpkeCvTy.bool) (xs : List (Exp (hpkeCvSig P))) :
    Rule.Valid (S := hpkeCvSig P) (.app HpkeCvFn.band [.app HpkeCvFn.ctrue [], .app f xs])
      (.app f xs) [] :=
  (hpkeCvPrim P).trueAnd_valid HpkeCvFn.band HpkeCvFn.ctrue f HpkeCvTy.bool
    (fun a b : Bool => a && b) rfl HEq.rfl true rfl hf
    (fun y => congrArg (Sigma.mk _) (Bool.true_and y)) xs

/-- **The right unit law of `&&`** at an application of a Boolean symbol `f` of HPKE Base:
`f(xs) && true -> f(xs)`. -/
theorem hpkeCvAndTrue_valid (P : HpkeCvPrims) (f : HpkeCvFn)
    (hf : (hpkeCvPrim P).cod f = HpkeCvTy.bool) (xs : List (Exp (hpkeCvSig P))) :
    Rule.Valid (S := hpkeCvSig P) (.app HpkeCvFn.band [.app f xs, .app HpkeCvFn.ctrue []])
      (.app f xs) [] :=
  (hpkeCvPrim P).andTrue_valid HpkeCvFn.band HpkeCvFn.ctrue f HpkeCvTy.bool
    (fun a b : Bool => a && b) rfl HEq.rfl true rfl hf
    (fun y => congrArg (Sigma.mk _) (Bool.and_true y)) xs

/-- **The right absorbing law of `&&`** at HPKE Base: `x && false -> false`, at every term `x`. -/
theorem hpkeCvAndFalse_valid (P : HpkeCvPrims) (x : Exp (hpkeCvSig P)) :
    Rule.Valid (S := hpkeCvSig P) (.app HpkeCvFn.band [x, .app HpkeCvFn.cfalse []])
      (.app HpkeCvFn.cfalse []) [] :=
  (hpkeCvPrim P).andFalse_valid HpkeCvFn.band HpkeCvFn.cfalse HpkeCvTy.bool
    (fun a b : Bool => a && b) rfl HEq.rfl false rfl
    (fun y => congrArg (Sigma.mk _) (Bool.and_false y)) x

/-- **The left absorbing law of `&&`** at HPKE Base: `false && x -> false`, at every term `x`. -/
theorem hpkeCvFalseAnd_valid (P : HpkeCvPrims) (x : Exp (hpkeCvSig P)) :
    Rule.Valid (S := hpkeCvSig P) (.app HpkeCvFn.band [.app HpkeCvFn.cfalse [], x])
      (.app HpkeCvFn.cfalse []) [] :=
  (hpkeCvPrim P).falseAnd_valid HpkeCvFn.band HpkeCvFn.cfalse HpkeCvTy.bool
    (fun a b : Bool => a && b) rfl HEq.rfl false rfl
    (fun y => congrArg (Sigma.mk _) (Bool.false_and y)) x

/-- The two unit laws of `&&` at the Boolean symbol `f` over two metavariables. -/
def hpkeCvUnitRules (P : HpkeCvPrims) (f : HpkeCvFn) (hf : (hpkeCvPrim P).cod f = HpkeCvTy.bool) :
    List (Rule (hpkeCvSig P)) :=
  [⟨_, _, [], hpkeCvTrueAnd_valid P f hf [.var 0 [], .var 1 []]⟩,
   ⟨_, _, [], hpkeCvAndTrue_valid P f hf [.var 0 [], .var 1 []]⟩]

/-- The rules of the `find` simplifications of HPKE Base: reflexivity of `eq_idx`, the unit
laws of `&&` at the binary Boolean symbols `eq_idx`, `eq_bitstring`, `eq_kemciph_t` and `band`,
and the absorbing laws of `&&` at `false`; `true` and `false` are the known constants. -/
def hpkeCvFindRules (P : HpkeCvPrims) : RuleSet (hpkeCvSig P) where
  rules := ⟨_, _, [], hpkeCvEqIdxRefl_valid P⟩ ::
    (hpkeCvUnitRules P HpkeCvFn.eq_idx rfl ++ hpkeCvUnitRules P HpkeCvFn.eq_bitstring rfl ++
      hpkeCvUnitRules P HpkeCvFn.eq_kemciph_t rfl ++ hpkeCvUnitRules P HpkeCvFn.band rfl ++
      [⟨_, _, [], hpkeCvAndFalse_valid P (.var 0 [])⟩,
       ⟨_, _, [], hpkeCvFalseAnd_valid P (.var 0 [])⟩])
  known := [(.app HpkeCvFn.ctrue [], true), (.app HpkeCvFn.cfalse [], false)]
  known_sound kb hkb _ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkb
    rcases hkb with rfl | rfl <;> rfl

/-- A contradictory condition at HPKE Base, `(x = y) && false`, over two `bitstring`
variables. -/
def hpkeCvContraCond (P : HpkeCvPrims) : Exp (hpkeCvSig P) :=
  .app HpkeCvFn.band [.app HpkeCvFn.eq_bitstring [.var 0 [], .var 1 []],
    .app HpkeCvFn.cfalse []]

/-- **The contradictory condition rewrites to `false`** under the rules of the `find`
simplifications of HPKE Base, at the closed instance. -/
theorem hpkeCvContraCond_rw :
    Exp.rw (hpkeCvFindRules hpkeCvPrims₀) [] 2 (hpkeCvContraCond hpkeCvPrims₀) =
      .app HpkeCvFn.cfalse [] := by
  decide +kernel

/-- **The contradictory condition is refuted**: its rewrite has the known value `false`. -/
theorem hpkeCvContraCond_refuted :
    (hpkeCvFindRules hpkeCvPrims₀).knows []
      (Exp.rw (hpkeCvFindRules hpkeCvPrims₀) [] 2 (hpkeCvContraCond hpkeCvPrims₀)) false =
      true := by
  decide +kernel

/-- `simplify` from game 5 to game 6 of the HPKE Base trace: the condition `(i = i) && c` of a
`find` of `Oadec` rewritten to `c`. -/
def hpkeCvFindSteps₅ (P : HpkeCvPrims) (N Qdperuser Qcperuser : ℕ) :
    List (Step (hpkeCvSig P) (hpkeCvIface P N Qdperuser Qcperuser)) :=
  [.simplifyDef [] (hpkeCvFindRules P) {}, .exactHop (hpkeCvG₆ P N Qdperuser Qcperuser)]

/-- `simplify` from game 21 to game 22 of the HPKE Base trace: the condition
`e && (i = i) && c` of a `find` of `Oadec` rewritten to `e && c`. -/
def hpkeCvFindSteps₂₁ (P : HpkeCvPrims) (N Qdperuser Qcperuser : ℕ) :
    List (Step (hpkeCvSig P) (hpkeCvIface P N Qdperuser Qcperuser)) :=
  [.simplifyDef [] (hpkeCvFindRules P) {}, .exactHop (hpkeCvG₂₂ P N Qdperuser Qcperuser)]

/-- **The checker accepts `simplify` from HPKE Base game 5 to game 6**, evaluated by compiled
code at the closed instance. -/
theorem hpkeCvFindSteps₅_run :
    Seq.run (hpkeCvFindSteps₅ hpkeCvPrims₀ 0 0 0) (hpkeCvG₅ hpkeCvPrims₀ 0 0 0) =
      some (hpkeCvG₆ hpkeCvPrims₀ 0 0 0) := by
  native_decide

/-- **The checker accepts `simplify` from HPKE Base game 21 to game 22**, evaluated by compiled
code at the closed instance. -/
theorem hpkeCvFindSteps₂₁_run :
    Seq.run (hpkeCvFindSteps₂₁ hpkeCvPrims₀ 0 0 0) (hpkeCvG₂₁ hpkeCvPrims₀ 0 0 0) =
      some (hpkeCvG₂₂ hpkeCvPrims₀ 0 0 0) := by
  native_decide

end CatCrypt.Crypto.CryptoVerifLogic.Import.HPKEBase
