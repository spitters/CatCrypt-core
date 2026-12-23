/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public meta import CatCryptCore.GameLang.Pass.SplitDrawStep
public meta import CatCryptCore.GameLang.Pass.SplitDrawHpkeTest
public meta import CatCryptCore.GameLang.Pass.RemoveAssignArg
public meta import CatCryptCore.GameLang.Pass.DropImplied
public import CatCryptCore.GameLang.Pass.SplitDrawStep
public import CatCryptCore.GameLang.Pass.SplitDrawHpkeTest
public import CatCryptCore.GameLang.Pass.RemoveAssignArg
public import CatCryptCore.GameLang.Pass.DropImplied
public import CatCryptCore.GameLang.SeqTyped

/-!
# The hops of `equivalence splitter(tuple_key_nonce)` of HPKE Base, games 24 to 26

Step lists of the checker from game 24 to game 25 and from game 25 to game 26 of the HPKE Base
trace, at the closed instance mapped into the extension by `tuple_key_nonce` (`hpkeExtG`,
`SplitDrawHpkeTest.lean`). The projections `x1_proj(tuple_key_nonce(a, b)) → a` and
`x2_proj(tuple_key_nonce(a, b)) → b` hold only where `a` and `b` have the argument types of the
tuple, so they are typed rules (`Rule.SoundTyped`), and the step lists are over the steps at typed
rules.

From game 24 to game 25: `splitDraw` of `69` into `75` and `76`, `removeAssignArg 69` without a
kept definition (the requirements of `69` in the `find` of `Oadec` are dropped, since `75` is
defined only where `69` is and `Oadec` does not write `75`), the projections simplified, the draws
of `75` and `76` exchanged, the definition `69 <- cst_keys_t` of game 25 inserted, and the exact
hop to game 25.

From game 25 to game 26 the same steps at `72`, `77` and `78` reach a game that differs from
game 26 in one place: the branch of the `find` of `Oadec` that requires `77` and `78` also requires
`72`. With the kept definition `72 <- cst_keys_t`, `removeAssignArg` drops no requirement, and the
exact hop is refused (`hpkeSplitSteps₂₅_exact_refused`). Without it, `removeAssignArg 72` is refused
(`hpkeSplitSteps₂₅_removeAssignArg_refused`): `Oadec` writes `77` and `78` itself, so `dropT` keeps
the requirement of `72` there, and `dropDead` refuses the remaining test of the definedness of `72`.
The step `dropImplied 72` (`Pass/DropImplied.lean`) drops that requirement, since `77` and `78` are
defined with `72` and are written after the `find`; with it the checker accepts game 25 to game 26
(`hpkeSplitSteps₂₅D_run`).

The checks are compiled evaluation (`native_decide`) at the closed instance, as the other checks of
`splitDraw` at game 25. No security theorem depends on them.

## Main definitions

* `hpkeProj₁RuleT`, `hpkeProj₂RuleT`, `hpkeProjRulesT` — the projections of `tuple_key_nonce` as
  typed rules.
* `hpkeSplitSteps₂₄` — the steps from game 24 to game 25.
* `hpkeSplitSteps₂₅` — the steps from game 25 to game 26, with the kept definition of `72`.
* `hpkeSplitSteps₂₅D` — the same steps with `dropImplied 72`, up to the exact hop to game 26.

## Main results

* `hpkeProj₁_soundTyped`, `hpkeProj₂_soundTyped` — the projection rules are sound at well-typed
  instances.
* `hpkeSplitSteps₂₄_run` — the checker accepts game 24 to game 25.
* `hpkeSplitSteps₂₅_prefix_isSome`, `hpkeSplitSteps₂₅_exact_refused`,
  `hpkeSplitSteps₂₅_removeAssignArg_refused` — from game 25, the steps before the exact hop are
  accepted and the exact hop to game 26 is refused; without the kept definition, `removeAssignArg`
  is refused.
* `hpkeSplitSteps₂₅D_run` — with `dropImplied 72`, the checker accepts game 25 to game 26.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.HPKEBase

open CatCrypt.GameLang

/-- The left side of the first projection rule, `x1_proj(tuple_key_nonce(a, b))`. -/
def hpkeProj₁Lhs : Exp hpkeExtSig₀ :=
  .app (.inl HpkeCvFn.x1_proj_tuple_key_nonce) [.app (.inr ()) [.var 0 [], .var 1 []]]

/-- The left side of the second projection rule, `x2_proj(tuple_key_nonce(a, b))`. -/
def hpkeProj₂Lhs : Exp hpkeExtSig₀ :=
  .app (.inl HpkeCvFn.x2_proj_tuple_key_nonce) [.app (.inr ()) [.var 0 [], .var 1 []]]

/-- **The first projection rule is sound at well-typed instances**: where `a` has the type
`key_t` and a defined value, `x1_proj(tuple_key_nonce(a, b))` and `a` have equal values, since the
carrier of `key_t` is `Unit` at the closed instance. -/
theorem hpkeProj₁_soundTyped : Rule.SoundTyped hpkeProj₁Lhs (.var 0 []) [] := by
  intro T e θ t he ht hd _
  change Exp.HasTy T (.app (.inl HpkeCvFn.x1_proj_tuple_key_nonce)
    [.app (.inr ()) [instσ θ 0 [], instσ θ 1 []]]) t at ht
  change Exp.Defd e (.app (.inl HpkeCvFn.x1_proj_tuple_key_nonce)
    [.app (.inr ()) [instσ θ 0 [], instσ θ 1 []]]) at hd
  change Exp.HasTy T (instσ θ 0 []) t ∧ (instσ θ 0 []).Defd e ∧ _ = (instσ θ 0 []).eval e
  generalize instσ θ 0 [] = a at ht hd ⊢
  generalize instσ θ 1 [] = b at ht hd ⊢
  cases ht with
  | app hargs =>
    cases hargs with
    | cons htup _ =>
      cases htup with
      | app hvars =>
        cases hvars with
        | cons ha _ =>
          obtain ⟨⟨hda, -⟩, -⟩ := hd
          refine ⟨ha, hda, ?_⟩
          have h₀ := Exp.eval_hasTy (PrimSig.toCvSigTot_typed _) he a _ ha hda
          generalize a.eval e = v at h₀ ⊢
          obtain ⟨t₀, v⟩ := v
          subst h₀
          rfl

/-- **The second projection rule is sound at well-typed instances**: where `b` has the type
`nonce_t` and a defined value, `x2_proj(tuple_key_nonce(a, b))` and `b` have equal values, since
the carrier of `nonce_t` is `Unit` at the closed instance. -/
theorem hpkeProj₂_soundTyped : Rule.SoundTyped hpkeProj₂Lhs (.var 1 []) [] := by
  intro T e θ t he ht hd _
  change Exp.HasTy T (.app (.inl HpkeCvFn.x2_proj_tuple_key_nonce)
    [.app (.inr ()) [instσ θ 0 [], instσ θ 1 []]]) t at ht
  change Exp.Defd e (.app (.inl HpkeCvFn.x2_proj_tuple_key_nonce)
    [.app (.inr ()) [instσ θ 0 [], instσ θ 1 []]]) at hd
  change Exp.HasTy T (instσ θ 1 []) t ∧ (instσ θ 1 []).Defd e ∧ _ = (instσ θ 1 []).eval e
  generalize instσ θ 0 [] = a at ht hd ⊢
  generalize instσ θ 1 [] = b at ht hd ⊢
  cases ht with
  | app hargs =>
    cases hargs with
    | cons htup _ =>
      cases htup with
      | app hvars =>
        cases hvars with
        | cons _ hrest =>
          cases hrest with
          | cons hb _ =>
            obtain ⟨⟨-, hdb, -⟩, -⟩ := hd
            refine ⟨hb, hdb, ?_⟩
            have h₀ := Exp.eval_hasTy (PrimSig.toCvSigTot_typed _) he b _ hb hdb
            generalize b.eval e = v at h₀ ⊢
            obtain ⟨t₀, v⟩ := v
            subst h₀
            rfl

/-- The first projection of `tuple_key_nonce` as a typed rule. -/
def hpkeProj₁RuleT : Rule hpkeExtSig₀ Rule.SoundTyped :=
  ⟨hpkeProj₁Lhs, .var 0 [], [], hpkeProj₁_soundTyped⟩

/-- The second projection of `tuple_key_nonce` as a typed rule. -/
def hpkeProj₂RuleT : Rule hpkeExtSig₀ Rule.SoundTyped :=
  ⟨hpkeProj₂Lhs, .var 1 [], [], hpkeProj₂_soundTyped⟩

/-- **The typed rule set of the two projections of `tuple_key_nonce`**, with no known term. -/
def hpkeProjRulesT : RuleSet hpkeExtSig₀ Rule.SoundTyped :=
  ⟨[hpkeProj₁RuleT, hpkeProj₂RuleT], [], fun _ h => by cases h⟩

/-- The steps at typed rules over the extension by `tuple_key_nonce`. -/
abbrev HpkeExtStep := Step hpkeExtSig₀ (hpkeCvIface hpkeCvPrims₀ 0 0 0) Rule.SoundTyped

/-- The constant `cst_keys_t` of the extension. -/
def hpkeExtCstKeys : Exp hpkeExtSig₀ := .app (.inl HpkeCvFn.cst_keys_t) []

/-- **The steps from game 24 to game 25**: the split of `69` into `75` and `76`, the removal of
`69` with its requirements in `Oadec`, the projections simplified, the draws of `75` and `76`
exchanged in `Ochall`, the definition `69 <- cst_keys_t` inserted after them, and the exact hop. -/
def hpkeSplitSteps₂₄ : List HpkeExtStep :=
  [.splitDraw hpkeSplit₀ 69 [75, 76], .removeAssignArg 69 none, .simplify hpkeProjRulesT {},
   .swap [0, 0, 0, 0, 0, 0],
   .insertAssign (some 2) [1, 0, 0, 0, 0, 0, 0, 0, 0, 0] 69 hpkeExtCstKeys,
   .exactHop (hpkeExtG (hpkeCvG₂₅ hpkeCvPrims₀ 0 0 0))]

/-- **The checker accepts `equivalence splitter(tuple_key_nonce)` from HPKE Base game 24 to
game 25**, evaluated by compiled code at the closed instance. -/
theorem hpkeSplitSteps₂₄_run :
    Seq.run hpkeSplitSteps₂₄ (hpkeExtG (hpkeCvG₂₄ hpkeCvPrims₀ 0 0 0)) =
      some (hpkeExtG (hpkeCvG₂₅ hpkeCvPrims₀ 0 0 0)) := by
  native_decide

/-- The steps from game 25 before the exact hop: the split of `72` into `77` and `78`, the removal
of `72` with its definition kept as `72 <- cst_keys_t`, the projections simplified, and the draws
of `77` and `78` exchanged in `Oadec`. -/
def hpkeSplitSteps₂₅ : List HpkeExtStep :=
  [.splitDraw hpkeSplit₀ 72 [77, 78], .removeAssignArg 72 (some hpkeExtCstKeys),
   .simplify hpkeProjRulesT {}, .swap [1, 0, 2]]

/-- From game 25, the checker accepts the steps before the exact hop. -/
theorem hpkeSplitSteps₂₅_prefix_isSome :
    (Seq.run hpkeSplitSteps₂₅ (hpkeExtG (hpkeCvG₂₅ hpkeCvPrims₀ 0 0 0))).isSome = true := by
  native_decide

/-- **The first refused step from game 25 is the exact hop to game 26**: the branch of the `find`
of `Oadec` requiring `77` and `78` also requires `72`, which game 26 does not. -/
theorem hpkeSplitSteps₂₅_exact_refused :
    Seq.run (hpkeSplitSteps₂₅ ++ [.exactHop (hpkeExtG (hpkeCvG₂₆ hpkeCvPrims₀ 0 0 0))])
      (hpkeExtG (hpkeCvG₂₅ hpkeCvPrims₀ 0 0 0)) = none := by
  native_decide

/-- **Without the kept definition, `removeAssignArg 72` is refused** after the split at game 25:
`Oadec` writes `77` and `78`, so the requirement of `72` stays there, and `dropDead` refuses the
remaining test of the definedness of `72`. -/
theorem hpkeSplitSteps₂₅_removeAssignArg_refused :
    Seq.run ([.splitDraw hpkeSplit₀ 72 [77, 78], .removeAssignArg 72 none] : List HpkeExtStep)
      (hpkeExtG (hpkeCvG₂₅ hpkeCvPrims₀ 0 0 0)) = none := by
  native_decide

/-- The steps from game 25 to game 26 with `dropImplied 72` after `removeAssignArg 72` with the
kept definition. -/
def hpkeSplitSteps₂₅D : List HpkeExtStep :=
  [.splitDraw hpkeSplit₀ 72 [77, 78], .removeAssignArg 72 (some hpkeExtCstKeys), .dropImplied 72,
   .simplify hpkeProjRulesT {}, .swap [1, 0, 2],
   .exactHop (hpkeExtG (hpkeCvG₂₆ hpkeCvPrims₀ 0 0 0))]

/-- **The checker accepts game 25 to game 26** of the HPKE Base trace, CryptoVerif's
`splitter(tuple_key_nonce)`, at the closed instance of the extended signature. -/
theorem hpkeSplitSteps₂₅D_run :
    Seq.run hpkeSplitSteps₂₅D (hpkeExtG (hpkeCvG₂₅ hpkeCvPrims₀ 0 0 0)) =
      some (hpkeExtG (hpkeCvG₂₆ hpkeCvPrims₀ 0 0 0)) := by
  native_decide

end CatCrypt.Crypto.CryptoVerifLogic.Import.HPKEBase
