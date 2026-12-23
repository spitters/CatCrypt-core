/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.Slot
public import CatCryptCore.Squirrel.CryptoRule.Games.ODH

/-!
# The PRF-ODH game of the library

The snPRF-ODH assumption of a function `odh` with the public map `pub`, as a pair of one-shot
games through replication. The one-shot game of the bit `real` is the one-shot game
(`SlotSpec.game`) of the slot specification `odhSpec real q` of the Squirrel oracle
Diffie-Hellman side: the oracles `gu`, `gv`, the challenge `chal(m)` once and `odhU(S, m)` once
after it, with the cells of the challenge label and of the answered `odhU`. Its replication at the
grade of the specification is the package of the side (`SlotSpec.reuse_game`). Against every
adversary whose queries are calls and that asks at most `q` queries, the advantage between the
replications is the snPRF-ODH advantage (`snPrfOdhAdvantage`) of the reduction `snPrfOdhRed` of
`odhRed`, which decodes the raw queries and encodes the answers (`odh_adv`).

## Main results

* `odhGame1` — the one-shot game of a bit.
* `odhRed` — the reduction to the oracle game of the public values.
* `odh_adv` — the advantage between the replications is the snPRF-ODH advantage.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.SquirrelLogic
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {K X : Type} [Fintype X] [Nonempty X] [SampleableType K]
  (d : OdhSpot N F) (hab : d.a ≠ d.b) (hca : d.c ≠ d.a) (hcb : d.c ≠ d.b)

/-- **The one-shot game of the bit `real`** at the call bound `q`: the one-shot game of the slot
specification of the Squirrel oracle Diffie-Hellman side. -/
noncomputable def odhGame1 (real : Bool) (q : ℕ) :
    Game (sqSigX N F SqExt.none)
      (slotIface (sqSigX N F SqExt.none) ((_ : OdhOrc) × Unit) fun _ => 1) :=
  (odhSpec d hab hca hcb real q).game

/-- **The reduction to the oracle game of the public values**: the raw queries of `B` decoded as
queries of the game and its answers encoded by `odhEnc`. -/
noncomputable def odhRed (kMsg : K → SqMsg F)
    (B : OracleAdv (odhRawIface (N := N) (F := F)).Q (odhRawIface (N := N) (F := F)).A Bool) :=
  OracleAdv.mapQueryAnswer (GameIface.rawDec SqExt.none (odhIface kMsg)) (odhEnc kMsg) B

open Classical in
/-- **The advantage of the PRF-ODH game of the library.** Against every adversary whose queries
are calls and that asks at most `q` queries, the advantage between the replications of the
one-shot games of the two bits is the snPRF-ODH advantage of `pub` and `odh` against the
reduction `snPrfOdhRed` of `odhRed`. -/
theorem odh_adv (ea : X ≃ N.Val d.a) (eb : X ≃ N.Val d.b) (ec : K ≃ N.Val d.c)
    (pub : X → SqMsg F) (odh : X → SqMsg F → SqMsg F → K) (kMsg : K → SqMsg F)
    (hA : ∀ x, F.fn d.fexp (Msg.name d.a (ea x)) = pub x)
    (hB : ∀ y, F.fn d.fexp (Msg.name d.b (eb y)) = pub y)
    (hAB : ∀ x S m, F.hash d.hprf m (F.hash d.hexp S (Msg.name d.a (ea x))) = kMsg (odh x S m))
    (hC : ∀ r, F.fn d.femb (Msg.name d.c (ec r)) = kMsg r) (q : ℕ)
    (B : OracleAdv (odhRawIface (N := N) (F := F)).Q (odhRawIface (N := N) (F := F)).A Bool)
    (hwf : B.IsQueryBoundBy (fun x => if wfSlot (SqExt.none (N := N) (F := F)) OdhOrc.arity
      (Ix := fun _ => Unit) x = none then 1 else 0) 0)
    (hq : B.IsQueryBound q) :
    KeyedGame.advantage
      (((odhGame1 d hab hca hcb true q).reuse (odhSpec d hab hca hcb true q).grade 0
        fun _ => 0).repl (fun _ => q) [])
      (((odhGame1 d hab hca hcb false q).reuse (odhSpec d hab hca hcb false q).grade 0
        fun _ => 0).repl (fun _ => q) []) B =
      snPrfOdhAdvantage pub odh fun pu pv => snPrfOdhRed pu pv (odhRed kMsg B) := by
  rw [odhGame1, odhGame1, SlotSpec.reuse_game, SlotSpec.reuse_game]
  exact odhEquiv_adv d hab hca hcb ea eb ec pub odh kMsg hA hB hAB hC q B hwf hq

end CatCrypt.GameLang.Lib
