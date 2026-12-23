/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Tactics.AutoOracleGame
public import CatCryptCore.Crypto.Messaging.MLKEMBraidHop

/-!
# Tests of the `catcrypt_auto` arms for one call of a keyed oracle game

Statements of the typed SCKA games of the ML-KEM Braid (`MLKEMBraidCopy`, `MLKEMBraidExpose`,
`MLKEMBraidHop`), restated and closed by `catcrypt_auto` with the shapes of
`CatCryptCore.Tactics.AutoOracleGame`.

* A call of the typed Braid game is a call of the relabelled hybrid `0` under the invariant
  (`sckaTKeyedHybR_zero_oracle_eq`), as stated and under binders.
* `Challenged` only grows along a call of a relabelled hybrid (`sckaTKeyedHybR_chal_mono`).
* The invariant of the typed Braid game is kept by a call (`braidTStInv_pres`):
  `keyed_oracle_support` closes every branch but the initialisation from the initial cells.
-/

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

open CatCrypt.GameLang CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent

section Braid

variable {KC EC DK ES SS W Ch Key : Type} [DecidableEq KC] [Inhabited KC] [DecidableEq EC]
  [Inhabited EC] [DecidableEq DK] [DecidableEq ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key]
  (K : IncrKEM KC EC DK ES SS W) (E : ErasureCode W Ch) (kdf : SS → ℕ → Key) (q : ℕ)

/-- Under the invariant, a call of the typed Braid game is a call of the relabelled
hybrid `0`. -/
example (hs : K.SplitLaw) (hc : K.Correct) (ideal : Bool)
    (s : SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)
    (h : BraidTStInv K E kdf q s)
    (a : CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) :
    (sckaTKeyed (mlkemBraid K E kdf) q ideal).oracle () s a =
      (sckaTKeyedHybR (mlkemBraid K E kdf) q 0 ideal).oracle () s a := by
  catcrypt_auto [braid_sckaTSendHybR_zero K E kdf hs hc, sckaTRecvCopy_eq_braid K E kdf,
    BraidTStInv, SckaTSt.avail]

/-- The call premise of `OracleAdv.run_eq_run_of_inv` in `sckaTKeyedHybR_zero_accept`. -/
example (hs : K.SplitLaw) (hc : K.Correct) (ideal : Bool) :
    ∀ (s : SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q) a,
      BraidTStInv K E kdf q s →
      (sckaTKeyedHybR (mlkemBraid K E kdf) q 0 ideal).oracle () s a =
        (sckaTKeyed (mlkemBraid K E kdf) q ideal).oracle () s a := by
  catcrypt_auto [braid_sckaTSendHybR_zero K E kdf hs hc, sckaTRecvCopy_eq_braid K E kdf,
    BraidTStInv, SckaTSt.avail]

/-- The invariant premise of `OracleAdv.run_eq_run_of_inv` in `sckaTKeyedHybR_zero_accept`.
`keyed_oracle_support` with the support lemmas of the bodies closes the blocked branch and
the send, receive, challenge and corruption branches; the initialisation branch is left, and
it is closed by hand: the invariant gives initial cells, whose initialisation keeps the
invariant of the Braid runs, or a used initialisation, which blocks the call. -/
example (hs : K.SplitLaw) (hc : K.Correct) (ideal : Bool) :
    ∀ (s : SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q) a,
      BraidTStInv K E kdf q s →
      ∀ x ∈ ((sckaTKeyed (mlkemBraid K E kdf) q ideal).oracle () s a).support,
        BraidTStInv K E kdf q x.2 := by
  keyed_oracle_support [braid_sckaTInit_support K E kdf, braid_sckaTSend_support K E kdf hs hc,
      braid_sckaTRecv_support K E kdf, sckaTChall_support (mlkemBraid K E kdf) ideal,
      sckaTCorr_support (mlkemBraid K E kdf), sckaTSt_used_update_init, BraidTStInv,
      SckaTSt.avail]
  rename_i s h x hb hz
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
  obtain ⟨hst, ⟨hu, hd⟩ | ⟨hu, hinv⟩⟩ := h
  · rw [hd] at hw
    obtain ⟨hab, hinv⟩ := braid_sckaTInit_support K E kdf w hw
    exact ⟨by simp [hst, hab], Or.inr ⟨by rfl, hinv⟩⟩
  · simp [hu] at hb

end Braid

section Generic

variable {IK St Msg Key Co : Type}
  [DecidableEq IK] [Inhabited IK] [DecidableEq St] [Inhabited St] [DecidableEq Msg]
  [Inhabited Msg] [DecidableEq Key] [Inhabited Key] [DecidableEq Co] [Inhabited Co]
  [Fintype Key] [Nonempty Key] (C : SCKADef IK St Msg Key Co) (q : ℕ)

/-- `Challenged` only grows along a call of a relabelled hybrid. -/
example (i : ℕ) (ideal : Bool) (s : SckaTSt IK St Msg Key Co q)
    (a : CvCall (sckaIface IK St Msg Key Co q)) :
    ∀ z ∈ ((sckaTKeyedHybR C q i ideal).oracle () s a).support,
      s.data.chal ⊆ z.2.data.chal := by
  catcrypt_auto [sckaTBodyHybR_chal_mono C i ideal]

end Generic

end CatCrypt.Crypto.Messaging
