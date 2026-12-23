/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.MLKEMBraidExpose

/-!
# The first relabelled hybrid of the ML-KEM Braid

Under the split law and the correctness of the incremental KEM, the relabelled hybrid `0` of
the typed SCKA game of the ML-KEM Braid accepts every adversary with the probability of the
typed Braid game: a send of the Braid that outputs a key `(t, I)` finds the peer's key of
epoch `t` equal to `I` when the peer has one, so the relabelling of sends is the identity on
the runs of the Braid.

* `braidSend_key_peer` — under `BraidInv`, the key a send outputs is the peer's key of its
  epoch when the peer has one.
* `sckaTSendTailR_eq_of_peer`, `braid_sckaTSendHybR_zero_local` — the relabelled send of the
  hybrid `0` is the send.
* `sckaTKeyedHybR_zero_oracle_eq` — under `BraidTStInv`, a call of the hybrid `0` is a call of
  the typed Braid game; correctness of the incremental KEM is not used.
* `sckaTKeyedHybR_zero_accept` — the hybrid `0` and the typed Braid game accept every adversary
  with the same probability.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

open CatCrypt.GameLang CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto CatCrypt.Core CatCrypt.Prob
open scoped ENNReal

section Generic

variable {IK St Msg Key Co : Type}
  [DecidableEq IK] [Inhabited IK] [DecidableEq St] [Inhabited St] [DecidableEq Msg]
  [Inhabited Msg] [DecidableEq Key] [Inhabited Key] [DecidableEq Co] [Inhabited Co]
  [Fintype Key] [Nonempty Key]

variable (C : SCKADef IK St Msg Key Co)

/-- The end of a relabelled send is the end of the send when the peer's key of the epoch of the
output, when the peer has one, is the output key. -/
theorem sckaTSendTailR_eq_of_peer (P : SCKAParty) (so : Option (ℕ × Key) × Msg × ℕ × St)
    (r : Co) (leak : Bool) (d : SckaData St Msg Key)
    (h : ∀ t I, so.1 = some (t, I) → ((d.keys P.other).lookup t).getD I = I) :
    sckaTSendTailR C P so r leak d = sckaTSendTail C P so r leak d := by
  rcases so with ⟨o, m, ts, s'⟩
  rcases o with _ | ⟨t, I⟩
  · rfl
  · have ht := h t I rfl
    simp only [sckaTSendTailR, sckaTSendTail, ht]

end Generic

section Braid

open BraidState

variable {KC EC DK ES SS W Ch Key : Type} [DecidableEq KC] [Inhabited KC] [DecidableEq EC]
  [Inhabited EC] [DecidableEq DK] [DecidableEq ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key]
  (K : IncrKEM KC EC DK ES SS W) (E : ErasureCode W Ch) (kdf : SS → ℕ → Key)

omit [DecidableEq KC] [Inhabited KC] [DecidableEq EC] [Inhabited EC] [DecidableEq DK]
  [DecidableEq ES] [DecidableEq W] [DecidableEq Ch] [DecidableEq Key] [Inhabited Key]
  [Fintype Key] [Nonempty Key] in
/-- **A send outputs the peer's key.** Under the invariant of the Braid runs, a key `(t, I)`
output by a send is the key of epoch `t` of the peer when the peer has one. The only send with
a key output is the first encapsulation of an epoch, whose peer has no key of that epoch yet. -/
theorem braidSend_key_peer
    {c : SCKAConf (BraidState DK ES W Ch) (BraidMsg Ch) Key} (hinv : BraidInv K E kdf c)
    (P : SCKAParty) (r : KC × EC) {t : ℕ} {I : Key}
    (hk : (braidSend K E kdf (c.st P) r).1 = some (t, I)) :
    ((c.keys P.other).lookup t).getD I = I := by
  obtain ⟨κ, -, hpos, -, hkeys, hpair, -⟩ := hinv
  have hpP := pairOr_party hpair P
  by_cases hhr : ∃ e hd dk ekv k, c.st P = .headerReceived e hd ∧
      c.st P.other = .keysSampled e dk hd ekv k
  · obtain ⟨e, hd, dk, ekv, k, ha, hb⟩ := hhr
    have hpe := hpos P
    rw [ha] at hk hpe
    simp only [braidSend, Option.some.injEq, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    rw [hkeys, hb, lookup_keyList]
    simp only [ep] at hpe
    have hne : ¬(1 ≤ e ∧ e < nk (BraidState.keysSampled e dk hd ekv k :
        BraidState DK ES W Ch) + 1) := by
      simp only [nk]
      omega
    simp only [hne, ite_false, Option.getD_none]
  obtain ⟨κ', -, hks⟩ := braidSend_pair_local (hpos P) hpP r fun e hd dk ekv k ha hb =>
    (hhr ⟨e, hd, dk, ekv, k, ha, hb⟩).elim
  rw [hk] at hks
  obtain ⟨-, -, -, hle, -⟩ := hks
  rw [hkeys, lookup_keyList]
  split_ifs with h
  · simp only [Option.getD_some]
    exact hle (by omega)
  · rfl

/-- **The relabelled send of the hybrid `0` is the send of the Braid**, under the invariant of
the Braid runs. -/
theorem braid_sckaTSendHybR_zero_local (P : SCKAParty)
    (leak : Bool) (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key)
    (hinv : BraidInv K E kdf d.conf) :
    sckaTSendHybR (mlkemBraid K E kdf) 0 P leak d = sckaTSend (mlkemBraid K E kdf) P leak d := by
  have hpeer : ∀ (r : KC × EC) (d' : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key),
      d'.keys = d.keys →
      ∀ t I, ((mlkemBraid K E kdf).send P (d.st P) r).1 = some (t, I) →
        ((d'.keys P.other).lookup t).getD I = I := by
    intro r d' hd' t I hk
    rw [hd']
    exact braidSend_key_peer K E kdf (c := d.conf) hinv P r hk
  simp only [sckaTSendHybR, sckaTSendHybRc, sckaTSend, sckaHybKey_zero, PMF.pure_bind]
  refine congrArg _ (funext fun r => ?_)
  cases leak
  · exact sckaTSendTailR_eq_of_peer _ P _ r false d (hpeer r d rfl)
  · simp only [ite_true]
    split_ifs
    · exact sckaTSendTailR_eq_of_peer _ P _ r true _ (hpeer r _ rfl)
    · rfl

/-- **The relabelled send of the hybrid `0` is the send of the Braid**, under the invariant of
the Braid runs; `braid_sckaTSendHybR_zero_local` without the unused hypotheses on the
incremental KEM. -/
theorem braid_sckaTSendHybR_zero (_hs : K.SplitLaw) (_hc : K.Correct) (P : SCKAParty)
    (leak : Bool) (d : SckaData (BraidState DK ES W Ch) (BraidMsg Ch) Key)
    (hinv : BraidInv K E kdf d.conf) :
    sckaTSendHybR (mlkemBraid K E kdf) 0 P leak d = sckaTSend (mlkemBraid K E kdf) P leak d :=
  braid_sckaTSendHybR_zero_local K E kdf P leak d hinv

variable (q : ℕ)

/-- Under the invariant of the typed Braid game, a call of the relabelled hybrid `0` is a call
of the typed Braid game. -/
theorem sckaTKeyedHybR_zero_oracle_eq (ideal : Bool)
    (s : SckaTSt Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)
    (h : BraidTStInv K E kdf q s)
    (a : CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) :
    (sckaTKeyed (mlkemBraid K E kdf) q ideal).oracle () s a =
      (sckaTKeyedHybR (mlkemBraid K E kdf) q 0 ideal).oracle () s a := by
  obtain ⟨o, i, arg⟩ := a
  simp only [sckaTKeyed, sckaTKeyedHybR, sckaTKeyedHybRc]
  by_cases hb : (s.stopped || s.used o i || !s.avail q o) = true
  · rw [ite_eq_left hb, ite_eq_left hb]
  · rw [ite_eq_right hb, ite_eq_right hb]
    rcases o with _ | P | P | _ | P
    · rfl
    · obtain ⟨-, ⟨hu, -⟩ | ⟨-, hinv⟩⟩ := h
      · exfalso
        apply hb
        simp only [SckaTSt.avail, hu, Bool.not_false, Bool.or_true]
      · change PMF.map _ (sckaTSend (mlkemBraid K E kdf) P arg s.data) =
          PMF.map _ (sckaTSendHybR (mlkemBraid K E kdf) 0 P arg s.data)
        rw [braid_sckaTSendHybR_zero_local K E kdf P arg s.data hinv]
    · obtain ⟨-, ⟨hu, -⟩ | ⟨-, hinv⟩⟩ := h
      · exfalso
        apply hb
        simp only [SckaTSt.avail, hu, Bool.not_false, Bool.or_true]
      · change PMF.map _ (sckaTRecv (mlkemBraid K E kdf) P arg s.data) =
          PMF.map _ (sckaTRecvCopy (mlkemBraid K E kdf) P arg s.data)
        rw [sckaTRecvCopy_eq_braid K E kdf P arg s.data hinv]
    · rfl
    · rfl

/-- **The first relabelled hybrid.** Under the split law and the correctness of the
incremental KEM, the typed Braid game and the relabelled hybrid `0` accept every adversary with
the same probability. -/
theorem sckaTKeyedHybR_zero_accept (hs : K.SplitLaw) (hc : K.Correct) (ideal : Bool)
    (B : OracleAdv (CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q))
      (CvOut (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key (KC × EC) q)) Bool) :
    (sckaTKeyed (mlkemBraid K E kdf) q ideal).accept B =
      (sckaTKeyedHybR (mlkemBraid K E kdf) q 0 ideal).accept B := by
  have hrun := (OracleAdv.run_eq_run_of_inv ((sckaTKeyed (mlkemBraid K E kdf) q ideal).oracle ())
    ((sckaTKeyedHybR (mlkemBraid K E kdf) q 0 ideal).oracle ()) (BraidTStInv K E kdf q)
    (fun s a h => braidTStInv_pres K E kdf q hs hc ideal s h a)
    (fun s a h => (sckaTKeyedHybR_zero_oracle_eq K E kdf q ideal s h a).symm) B _
    (braidTStInv_init K E kdf q ideal)).symm
  unfold KeyedGame.accept
  change ((PMF.pure ()).bind fun k =>
      (OracleAdv.run ((sckaTKeyed (mlkemBraid K E kdf) q ideal).oracle k) B
        (sckaTKeyed (mlkemBraid K E kdf) q ideal).init).map Prod.fst) true =
    ((PMF.pure ()).bind fun k =>
      (OracleAdv.run ((sckaTKeyedHybR (mlkemBraid K E kdf) q 0 ideal).oracle k) B
        (sckaTKeyed (mlkemBraid K E kdf) q ideal).init).map Prod.fst) true
  rw [PMF.pure_bind, PMF.pure_bind, hrun]
  rfl

end Braid

end CatCrypt.Crypto.Messaging
