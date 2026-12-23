/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Reuse
public import CatCryptCore.Squirrel.CryptoRule.Side

/-!
# One-shot games of slot specifications

A slot specification `T` of a Squirrel side (`SlotSpec`, `CryptoRule/Side.lean`) gives a side
package `T.pkg nq` with one declaration per slot, replicated by the call index. Its one-shot game
`SlotSpec.game` has the same draws, cells and bodies with one unreplicated declaration per slot,
and its replication at the grade of `T` is the package (`SlotSpec.reuse_game`), so the stateful
sides of the Squirrel equivalences are replications of one-shot games.

## Main results

* `SlotSpec.oneShot`, `SlotSpec.game` — the one-shot oracle set and game of a slot
  specification.
* `SlotSpec.reuse_oneShot`, `SlotSpec.reuse_game` — their replications are the oracle set and the
  package of the slot specification.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.SlotSpec

open CatCrypt.GameLang

variable {N : NameSig} {F : FunSig N} {X : SqExt N F} {Orc : Type} {arity : Orc → ℕ}
  {Ix : Orc → Type} [DecidableEq Orc] [∀ o, DecidableEq (Ix o)] (T : SlotSpec X Orc arity Ix)

/-- The one-shot oracle set of the slots `l`: for each slot an unreplicated declaration with the
arguments and the body of the slot. -/
noncomputable def oneShot :
    List ((o : Orc) × Ix o) →
      OSet (sqSigX N F X) (ImpSig.empty _) (slotIface (sqSigX N F X) ((o : Orc) × Ix o) fun _ => 1)
  | [] => .nil
  | op :: l => .par (.decl op (T.argDecl op.1) (T.body op.1 op.2)) (oneShot l)

/-- **The one-shot game of a slot specification**: the draws of its names, its cells and the
one-shot oracle set of its slots. -/
noncomputable def game :
    Game (sqSigX N F X) (slotIface (sqSigX N F X) ((o : Orc) × Ix o) fun _ => 1) where
  init := nameKeys X 0 T.names
  cells := T.cells
  oracles := T.oneShot T.ops
  sites := []

/-- The replication of the one-shot oracle set of the slots `l` at the grade of `T` is the oracle
set of the slots of the package. -/
theorem reuse_oneShot (nq : ((o : Orc) × Ix o) → ParamId) :
    ∀ l : List ((o : Orc) × Ix o), (T.oneShot l).reuse T.grade 0 nq = T.oset nq l
  | [] => rfl
  | op :: l => by simp only [oneShot, OSet.reuse, oset, reuse_oneShot nq l]

/-- **The replication of the one-shot game of a slot specification is its package.** -/
theorem reuse_game (nq : ((o : Orc) × Ix o) → ParamId) : T.game.reuse T.grade 0 nq = T.pkg nq := by
  simp only [game, Pkg.reuse, pkg, List.map_nil, reuse_oneShot]

end CatCrypt.Crypto.SquirrelLogic.SlotSpec
