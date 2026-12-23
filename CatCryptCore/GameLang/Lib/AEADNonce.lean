/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.Slot
public import CatCryptCore.Squirrel.CryptoRule.Games.AEADNonce

/-!
# The nonce-based AEAD game of the library

The IND-CPA assumption of a nonce-based stream-MAC AEAD scheme `S` at nonce-respecting
encryptions, as a pair of one-shot games through replication. The one-shot games are the one-shot
games (`SlotSpec.game`) of the slot specifications `aeadNonceSpecL q` and `aeadNonceSpecR q` of the
Squirrel nonce-based AEAD sides: one encryption oracle per offset, under the key `k` on the left
and the embedding of a uniform name on the right. Their replications at the grades of the
specifications are the packages of the sides (`SlotSpec.reuse_game`). The advantage between the
replications is the IND-CPA advantage (`AEAD.NonceBased.INDCPA_Advantage`) of `S` at the message
bound `ℓ` against `nonceRed` of the reduction `aeadNonceRed`, which cuts the adversary at `q` calls,
reads each call as its offset and each ciphertext as its message (`aeadNonce_adv`).

## Main results

* `aeadNonceGameL`, `aeadNonceGameR` — the one-shot games.
* `aeadNonceRed` — the reduction to the encryption oracle of the offsets.
* `aeadNonce_adv` — the advantage between the replications is the IND-CPA advantage.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.SquirrelLogic
open CatCrypt.Crypto.AEAD.NonceBased
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {K Nn AD Blk HK T : Type} [Fintype K] [Nonempty K]
  [CryptoWord Blk] [Fintype HK] [Nonempty HK] [AddCommGroup T] [Fintype T] [Nonempty T]
  (d : AEADNonceSpot N F)

/-- **The one-shot real game** at the call bound `q`: the one-shot game of the slot
specification of the left Squirrel side. -/
noncomputable def aeadNonceGameL (q : ℕ) :
    Game (sqSigX N F SqExt.none)
      (slotIface (sqSigX N F SqExt.none) ((_ : AEADNonceOrc) × N.Idx d.c) fun _ => 1) :=
  (aeadNonceSpecL d q).game

/-- **The one-shot ideal game** at the call bound `q`: the one-shot game of the slot
specification of the right Squirrel side. -/
noncomputable def aeadNonceGameR (q : ℕ) :
    Game (sqSigX N F SqExt.none)
      (slotIface (sqSigX N F SqExt.none) ((_ : AEADNonceOrc) × N.Idx d.c) fun _ => 1) :=
  (aeadNonceSpecR d q).game

/-- **The reduction to the encryption oracle of the offsets**: the adversary `B` cut at `q` calls
of each slot, with each call read as its offset and each ciphertext `c` as its message. -/
noncomputable def aeadNonceRed (ctMsg : List Blk × T → SqMsg F) (q : ℕ)
    (B : OracleAdv (aeadNonceRawIface d).Q (aeadNonceRawIface d).A Bool) :
    OracleAdv (N.Idx d.c) (List Blk × T) Bool :=
  OracleAdv.mapQueryAnswer (fun x => x.1.snd) (fun c => [msgVal (ctMsg c)])
    (B.cap (fun _ => q) Prod.fst [])

/-- **The advantage of the nonce-based AEAD game of the library.** At every adversary, the
advantage between the replications of the one-shot games is the IND-CPA advantage of `S` at the
message bound `ℓ` against `nonceRed` of the reduction `aeadNonceRed`. -/
theorem aeadNonce_adv (S : StreamMAC K Nn AD Blk HK T) (nc : N.Idx d.c → Nn)
    (ad : N.Idx d.c → AD) (msg : N.Idx d.c → List Blk) (ek : K ≃ N.Val d.k)
    (cut : N.Idx d.c → N.Val d.c → List Blk × T) (ctMsg : List Blk × T → SqMsg F)
    (henc : ∀ κ j, F.hash d.henc ((Msg.dat (d.nT j)).pair ((Msg.dat (d.mT j)).pair
      (Msg.dat (d.aT j)))) (Msg.name d.k (ek κ)) = ctMsg (S.encrypt κ (nc j) (ad j) (msg j)))
    (hemb : ∀ j w, F.fn (d.femb j) (Msg.name d.c w) = ctMsg (cut j w)) [DecidableEq Nn]
    (hnc : Function.Injective nc) (ℓ : ℕ) (hℓ : ∀ j, (msg j).length ≤ ℓ)
    (hcut : ∀ j, (PMF.uniformFintype (N.Val d.c)).map (cut j) = idealCt (msg j).length) (q : ℕ)
    (B : OracleAdv (aeadNonceRawIface d).Q (aeadNonceRawIface d).A Bool) :
    KeyedGame.advantage
      (((aeadNonceGameL d q).reuse (aeadNonceSpecL d q).grade 0 fun _ => 0).repl (fun _ => q) [])
      (((aeadNonceGameR d q).reuse (aeadNonceSpecR d q).grade 0 fun _ => 0).repl (fun _ => q) [])
        B =
      INDCPA_Advantage S ℓ (nonceRed nc ad msg (fun _ => none) (aeadNonceRed d ctMsg q B)) := by
  rw [aeadNonceGameL, aeadNonceGameR, SlotSpec.reuse_game, SlotSpec.reuse_game]
  exact aeadNonceEquiv_adv d S nc ad msg ek cut ctMsg henc hemb hnc ℓ hℓ hcut q B

end CatCrypt.GameLang.Lib
