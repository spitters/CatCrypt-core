/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public meta import CatCryptCore.GameLang.Pass.SplitDraw
public meta import CatCryptCore.GameLang.PrimExt
public meta import CatCryptCore.GameLang.Pass.RemoveAssignArg
public import CatCryptCore.GameLang.Pass.RemoveAssignArg
public meta import CatCryptCore.Crypto.CryptoVerifLogic.Import.HPKEBase.Games_23_29
public import CatCryptCore.GameLang.Pass.SplitDraw
public import CatCryptCore.GameLang.PrimExt
public import CatCryptCore.Crypto.CryptoVerifLogic.Import.HPKEBase.Games_23_29

/-!
# `splitDraw` on HPKE Base games 24 and 25

CryptoVerif's `equivalence splitter(tuple_key_nonce)` from game 24 to game 25 of the HPKE Base
trace splits the draw `69 <-R keys_t` of `Ochall`, and from game 25 to game 26 the draw
`72 <-R keys_t` of `Oadec`. The signature of the import has the projections of `tuple_key_nonce`
but not the symbol itself, so the games are mapped into the extension of the closed instance by
`tuple_key_nonce : key_t → nonce_t → keys_t` (`hpkeTupExt₀`), where the split law holds since the
carriers are `Unit` (`hpkeSplit₀`).

In game 24 the variable `69` is drawn in `Ochall`, under the replication indices `[i₀, i₂]`, and
read in a `find` of `Oadec`, under `[i₀, i₁]`; the pass needs one index list over the declarations
that draw the variable only (`hpkeCvG₂₄_drawIdx`), and splits it (`hpkeCvG₂₄_splitDraw`). In game 25 the variable `72` is drawn and read in `Oadec` only, and the pass
splits it (`hpkeCvG₂₅_splitDraw_isSome`), and `removeAssignArg 72` with the kept constant
`cst_keys_t` then replaces the reads of `72` by `tuple_key_nonce(77[ĩ], 78[ĩ])`
(`hpkeCvG₂₅_splitDraw_removeAssignArg_isSome`). Game 26 further has the projections of these tuples
rewritten to the components, and `78` drawn before `77`.

The split at game 24 is checked by the kernel; the two acceptances at game 25 are compiled
evaluation (`native_decide`) at the closed instance. No security theorem depends on them.

## Main definitions

* `hpkeTupExt₀`, `hpkeExtSig₀` — the extension by `tuple_key_nonce` and its signature.
* `hpkeSplit₀` — the split of `keys_t` into `key_t` and `nonce_t`.
* `hpkeExtG` — a game of the trace mapped into the extension.

## Main results

* `hpkeCvG₂₄_drawIdx`, `hpkeCvG₂₄_splitDraw` — the index list of the draw site, and the split at
  game 24.
* `hpkeCvG₂₅_splitDraw_isSome`, `hpkeCvG₂₅_splitDraw_removeAssignArg_isSome` — the split at
  game 25, and the removal of the tuple variable after it.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.HPKEBase

open CatCrypt.GameLang

/-- **The extension by `tuple_key_nonce`** of the signature of the closed instance: no new type,
and the symbol `tuple_key_nonce : key_t → nonce_t → keys_t`. -/
def hpkeTupExt₀ : PrimExt (hpkeCvPrim hpkeCvPrims₀) where
  Ty := Empty
  Car := Empty.elim
  decCar t := t.elim
  inhCar t := t.elim
  dist t := t.elim
  Fn := Unit
  dom _ := [.inl HpkeCvTy.key_t, .inl HpkeCvTy.nonce_t]
  cod _ := .inl HpkeCvTy.keys_t
  fn _ := fun (_ : Unit) (_ : Unit) => ()

/-- The signature of the extension by `tuple_key_nonce`. -/
abbrev hpkeExtSig₀ : CvSig := ((hpkeCvPrim hpkeCvPrims₀).ext hpkeTupExt₀).toCvSigTot

/-- **The split of `keys_t`** into `key_t` and `nonce_t` by `tuple_key_nonce`, at the closed
instance. -/
def hpkeSplit₀ : Lib.SplitSyms hpkeExtSig₀ where
  tupTy := .inl HpkeCvTy.keys_t
  ts := [.inl HpkeCvTy.key_t, .inl HpkeCvTy.nonce_t]
  tupleFn := .inr ()
  dist_split := by
    have h₁ : (fun v => (⟨.inl HpkeCvTy.keys_t, v⟩ : Val hpkeExtSig₀)) =
        Function.const _ ⟨.inl HpkeCvTy.keys_t, ()⟩ := funext fun _ => rfl
    have h₂ : hpkeExtSig₀.interp (.inr ()) = Function.const _ ⟨.inl HpkeCvTy.keys_t, ()⟩ :=
      funext fun _ => rfl
    rw [h₁, h₂, PMF.map_const, PMF.map_const]

/-- A game of the trace at the closed instance, mapped into the extension by `tuple_key_nonce`. -/
def hpkeExtG (G : Game (hpkeCvSig hpkeCvPrims₀) (hpkeCvIface hpkeCvPrims₀ 0 0 0)) :
    Game hpkeExtSig₀ (hpkeCvIface hpkeCvPrims₀ 0 0 0) :=
  G.mapSig ((hpkeCvPrim hpkeCvPrims₀).extMap hpkeTupExt₀) (ImpSig.Map.empty _) id

/-- The only declaration of game 24 drawing `69` is `Ochall`, under `[i₀, i₂]`; the read of `69` in
a `find` of `Oadec`, under `[i₀, i₁]`, does not count. -/
theorem hpkeCvG₂₄_drawIdx :
    (hpkeCvG₂₄ hpkeCvPrims₀ 0 0 0).drawIdx 69 = [[0, 2]] := by
  decide +kernel

/-- **`splitDraw` splits the draw of `69` in game 24** into the components `75 : key_t` and
`76 : nonce_t` of game 25. -/
theorem hpkeCvG₂₄_splitDraw :
    (GameLang.splitDraw hpkeSplit₀ 69 [75, 76]
      (hpkeExtG (hpkeCvG₂₄ hpkeCvPrims₀ 0 0 0))).isSome = true := by
  decide +kernel

/-- **`splitDraw` splits the draw of `72` in game 25** into `77 : key_t` and `78 : nonce_t`. -/
theorem hpkeCvG₂₅_splitDraw_isSome :
    (GameLang.splitDraw hpkeSplit₀ 72 [77, 78]
      (hpkeExtG (hpkeCvG₂₅ hpkeCvPrims₀ 0 0 0))).isSome = true := by
  native_decide

/-- After the split at game 25, `removeAssignArg` replaces the reads of `72` by the tuple of the
components and keeps its definition with the constant `cst_keys_t`. -/
theorem hpkeCvG₂₅_splitDraw_removeAssignArg_isSome :
    ((GameLang.splitDraw hpkeSplit₀ 72 [77, 78]
      (hpkeExtG (hpkeCvG₂₅ hpkeCvPrims₀ 0 0 0))).bind
        (GameLang.removeAssignArg 72 (some (.app (.inl HpkeCvFn.cst_keys_t) [])))).isSome =
      true := by
  native_decide

end CatCrypt.Crypto.CryptoVerifLogic.Import.HPKEBase
