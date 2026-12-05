/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.EarlyTyped
public import CatCryptCore.GameLang.SyntaxTest

/-!
# Tests of the typed keyed game

The typed key of the initial FDH game of `CatCrypt.GameLang.SyntaxTest` has two components,
the hash key and the seed, both natural numbers in the fixture. Its value list is the list of
the two draws with their types, its distribution is the point mass at the default key, and the
lens onto the seed writes the seed only.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.EarlyTypedTest

open CatCrypt.GameLang.SyntaxTest

/-- A typed key of the FDH game is a hash key and a seed. -/
example : TKey fdhSig fdhGame.init = (ℕ × ℕ × Unit) := rfl

/-- The value list of a typed key of the FDH game: the hash key and the seed with their types. -/
example (k : TKey fdhSig fdhGame.init) :
    k.toList = [⟨FdhTy.key, k.get ⟨0, by decide⟩⟩, ⟨FdhTy.seed, k.get ⟨1, by decide⟩⟩] := rfl

/-- The typed keys of the FDH game are drawn as the point mass at the default key. -/
example : tkeyDist fdhGame.init =
    PMF.pure (show TKey fdhSig fdhGame.init from ((0 : ℕ), (0 : ℕ), ())) := by
  simp only [tkeyDist, fdhGame, fdhSig, PMF.pure_bind]
  exact (congrArg (PMF.map _) (PMF.pure_map _ _)).trans (PMF.pure_map _ _)

/-- The lens onto the seed writes the seed and keeps the hash key. -/
example (h s s' : ℕ) :
    (TKey.lens (S := fdhSig) fdhGame.init ⟨1, by decide⟩).set
      (show TKey fdhSig fdhGame.init from (h, s, ())) s' =
      (show TKey fdhSig fdhGame.init from (h, s', ())) := rfl

/-- The value lists of the typed keys of the FDH game are drawn from `initDist`. -/
example : (tkeyDist fdhGame.init).map TKey.toList = initDist (S := fdhSig) fdhGame.init :=
  tkeyDist_map_toList _

end CatCrypt.GameLang.EarlyTypedTest
