/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.Slot
public import CatCryptCore.Squirrel.CCA

/-!
# The IND-CCA1 game of the library

The IND-CCA1 assumption of a public-key scheme `S`, whose key generation is `kg` of a uniform
seed, as a pair of one-shot games through replication. The one-shot game of the challenge bit `b`
is the one-shot game (`SlotSpec.game`) of the slot specification `ccaSpec b q` of the Squirrel
IND-CCA1 side: the names `sk[isk]`, `r[ir]`, the oracles `pk`, `dec` and `chal`, and the flag
cell of the asked challenge, read by the conditions of `dec` and `chal`. Its replication at the
grade of the specification is the package of the side (`SlotSpec.reuse_game`). Against every
adversary whose queries are calls and that asks at most `q` queries, the advantage between the
replications is the IND-CCA advantage (`PKE.Games.indccaAdvantage`) of the two-stage adversary
`ccaSplit` of the reduction `ccaRed`, which decodes the raw queries and encodes the answers
(`cca1_adv`).

## Main results

* `ccaGame` — the one-shot game of a challenge bit.
* `ccaRed` — the reduction to the IND-CCA1 oracle game.
* `cca1_adv` — the advantage between the replications is the IND-CCA advantage.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.SquirrelLogic
open CatCrypt.Crypto.PKE.Games
open scoped ENNReal

variable {PK SK : Type} {N : NameSig} {F : FunSig N} (d : CCASpot N F) (hskr : d.sk ≠ d.r)

/-- **The one-shot game of the challenge bit `b`** at the call bound `q`: the one-shot game of
the slot specification of the Squirrel IND-CCA1 side. -/
noncomputable def ccaGame (b : Bool) (q : ℕ) :
    Game (sqSigX N F SqExt.none)
      (slotIface (sqSigX N F SqExt.none) ((_ : CCAOrc) × Unit) fun _ => 1) :=
  (ccaSpec d hskr b q).game

/-- **The reduction to the IND-CCA1 oracle game**: the raw queries of `B` decoded as queries of
the game and its answers encoded by `ccaEnc`. -/
noncomputable def ccaRed (pkMsg : PK → SqMsg F) (decMsg : Option (SqMsg F) → SqMsg F)
    (B : OracleAdv (ccaRawIface (N := N) (F := F)).Q (ccaRawIface (N := N) (F := F)).A Bool) :
    OracleAdv (CCAQuery (SqMsg F) (SqMsg F)) (CCAAns PK (SqMsg F) (SqMsg F)) Bool :=
  OracleAdv.mapQueryAnswer ((ccaIface (N := N) pkMsg decMsg).rawDec SqExt.none)
    (ccaEnc pkMsg decMsg) B

open Classical in
/-- **The advantage of the IND-CCA1 game of the library.** Against every adversary whose queries
are calls and that asks at most `q` queries, the advantage between the replications of the
one-shot games of the two challenge bits is the IND-CCA advantage of `ccaSplit S m` of the
reduction `ccaRed`, at any query bound `q'` of the reduction, when the key generation of `S` is
`kg` of a uniform seed. -/
theorem cca1_adv (S : Scheme PK SK (SqMsg F) (SqMsg F) (N.Val d.r)) (kg : N.Val d.sk → PK × SK)
    (pkMsg : PK → SqMsg F) (decMsg : Option (SqMsg F) → SqMsg F)
    (hpk : ∀ v, F.fn d.fpk (Msg.name d.sk v) = pkMsg (kg v).1)
    (hdec : ∀ v c, F.hash d.hdec c (Msg.name d.sk v) = decMsg (S.dec (kg v).2 c))
    (henc : ∀ v x w, F.hash d.henc x (Msg.pair (pkMsg (kg v).1) (Msg.name d.r w)) =
      S.enc (kg v).1 x w)
    [DecidableEq (SqMsg F)] (hkg : S.keygen = (PMF.uniformFintype (N.Val d.sk)).map kg)
    (m : SqMsg F) (q : ℕ)
    (B : OracleAdv (ccaRawIface (N := N) (F := F)).Q (ccaRawIface (N := N) (F := F)).A Bool)
    (hwf : B.IsQueryBoundBy (fun x => if wfSlot (SqExt.none (N := N) (F := F)) CCAOrc.arity
      (Ix := fun _ => Unit) x = none then 1 else 0) 0)
    (hq : B.IsQueryBound q) (q' : ℕ) (h' : (ccaRed pkMsg decMsg B).IsQueryBound q') :
    KeyedGame.advantage
      (((ccaGame d hskr true q).reuse (ccaSpec d hskr true q).grade 0 fun _ => 0).repl
        (fun _ => q) [])
      (((ccaGame d hskr false q).reuse (ccaSpec d hskr false q).grade 0 fun _ => 0).repl
        (fun _ => q) []) B =
      indccaAdvantage S (ccaSplit S m (ccaRed pkMsg decMsg B) q' h') := by
  rw [ccaGame, ccaGame, SlotSpec.reuse_game, SlotSpec.reuse_game]
  exact cca1Equiv_adv d hskr S kg pkMsg decMsg hpk hdec henc hkg m q B hwf hq _ rfl q' h'

end CatCrypt.GameLang.Lib
