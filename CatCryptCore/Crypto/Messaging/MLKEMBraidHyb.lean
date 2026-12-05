/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.MLKEMBraidCopy

/-!
# Hybrids over the epoch keys of the typed SCKA game

The hybrid `j` of the typed SCKA game with relabelled receives draws the keys that sends output
at the epochs below `j` uniformly. Receives record the peer's key of their epoch, so both
parties record the same uniform key.

* `braidRecv_key_le_peer` — under the invariant of the Braid runs, a key `(t, I)` output by a
  receive has an epoch the peer has reached (`t ≤ nk` of the peer's state): the peer has
  recorded the key of epoch `t` before the receive.
* `sckaHybKey`, `sckaTSendHyb`, `sckaTBodyHyb`, `sckaTKeyedHyb`, `sckaTSysHyb` — the hybrid `j`.
* `sckaTBodyHyb_zero`, `sckaTKeyedHyb_zero_accept` — the hybrid `0` is the game with
  relabelled receives.
* `braid_adv_sckaTSysHyb_zero` — under `K.SplitLaw` and `K.Correct`, no environment
  distinguishes the typed Braid system from the hybrid `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging

open CatCrypt.GameLang CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto CatCrypt.Core CatCrypt.Prob
open scoped ENNReal

section PeerKey

open BraidState

variable {KC EC DK ES SS W Ch Key : Type}
  {K : IncrKEM KC EC DK ES SS W} {E : ErasureCode W Ch} {kdf : SS → ℕ → Key}

/-- **The peer has recorded the key.** Under the invariant of the Braid runs, a key `(t, I)`
output by a receive of a recorded message has an epoch `t` the peer has reached: the receive
is the key generator's decoding of the second ciphertext of epoch `t`, whose sender has output
the key of epoch `t` at its first encapsulation step. -/
theorem braidRecv_key_le_peer {c : SCKAConf (BraidState DK ES W Ch) (BraidMsg Ch) Key}
    (hinv : BraidInv K E kdf c) (P : SCKAParty) {n : ℕ} {ρ : BraidMsg Ch} {ts t : ℕ} {I : Key}
    (hm : msgAt (c.msgs P.other) n = some (ρ, ts))
    (hk : (braidRecv K E kdf (c.st P) ρ).1 = some (t, I)) :
    t ≤ nk (c.st P.other) := by
  obtain ⟨κ, -, hpos, -, -, hpair, hmsgs⟩ := hinv
  have hmsg := hmsgs P.other _ (msgAt_mem_of_eq_some hm)
  rw [party_other_other] at hmsg
  have hp := hpos P
  have hpr := pairOr_party hpair P
  obtain ⟨-, -, -, hch⟩ := hmsg
  rcases ρ with ⟨e', body⟩
  simp only [braidRecv] at hk
  simp only at hch
  generalize c.st P = a at *
  generalize c.st P.other = b at *
  rcases hpr with h | h <;> cases h <;> rcases body with _ | ⟨kd, i, ch⟩ <;>
    (try cases kd) <;>
    simp only [braidRecvAt, ct2Step] at hk <;>
    (try split_ifs at hk) <;>
    simp_all [nk, ep, acc, payOf]

end PeerKey

section Hyb

variable {IK St Msg Key Co : Type}
  [DecidableEq IK] [Inhabited IK] [DecidableEq St] [Inhabited St] [DecidableEq Msg]
  [Inhabited Msg] [DecidableEq Key] [Inhabited Key] [DecidableEq Co] [Inhabited Co]
  [Fintype Key] [Nonempty Key]

variable (C : SCKADef IK St Msg Key Co)

/-- A send output with its key replaced by a uniform key when the key's epoch is below `j`. -/
noncomputable def sckaHybKey (j : ℕ) (so : Option (ℕ × Key) × Msg × ℕ × St) :
    PMF (Option (ℕ × Key) × Msg × ℕ × St) :=
  match so.1 with
  | some (t, _) =>
    if t < j then (PMF.uniformFintype Key).map fun u => (some (t, u), so.2) else PMF.pure so
  | none => PMF.pure so

omit [DecidableEq St] [Inhabited St] [DecidableEq Msg] [Inhabited Msg] [DecidableEq Key]
  [Inhabited Key] in
/-- At `j = 0` no key is replaced. -/
theorem sckaHybKey_zero (so : Option (ℕ × Key) × Msg × ℕ × St) :
    sckaHybKey 0 so = PMF.pure so := by
  rcases so with ⟨_ | ⟨t, I⟩, rest⟩ <;> simp [sckaHybKey]

/-- `Send-P(rleak)` of the hybrid `j`: the key a send outputs at an epoch below `j` is a
uniform key. -/
noncomputable def sckaTSendHyb (j : ℕ) (P : SCKAParty) (leak : Bool)
    (d : SckaData St Msg Key) : PMF (SckaTRes C) :=
  C.coins.bind fun r =>
    (sckaHybKey j (C.send P (d.st P) r)).bind fun so =>
      if leak then
        let nv := C.vuln so.2.2.2 \ C.vuln (d.st P)
        if nv ∩ d.chal = ∅ then
          sckaTSendTail C P so r true { d with exposed := d.exposed ∪ nv }
        else sckaTYield C d
      else sckaTSendTail C P so r false d

/-- The bodies of the hybrid `j`: sends with the keys below `j` uniform, relabelled
receives. -/
noncomputable def sckaTBodyHyb (j : ℕ) (ideal : Bool) : (o : SckaOrc) → sckaArg o →
    SckaData St Msg Key → PMF (SckaTRes C)
  | .init, _ => sckaTInit C
  | .send P, b => sckaTSendHyb C j P b
  | .recv P, n => sckaTRecvCopy C P n
  | .chall, t => sckaTChall C ideal t
  | .corr P, _ => sckaTCorr C P

/-- At `j = 0` the bodies of the hybrid are those of the game with relabelled receives. -/
theorem sckaTBodyHyb_zero (ideal : Bool) (o : SckaOrc) (x : sckaArg o)
    (d : SckaData St Msg Key) :
    sckaTBodyHyb C 0 ideal o x d = sckaTBodyCopy C ideal o x d := by
  rcases o with _ | P | P | _ | P
  · rfl
  · simp only [sckaTBodyHyb, sckaTBodyCopy, sckaTSendHyb, sckaTSend, sckaHybKey_zero,
      PMF.pure_bind]
  all_goals rfl

variable (q : ℕ)

/-- **The hybrid `j`** of the typed SCKA game: the game with relabelled receives in which the
keys that sends output at the epochs below `j` are uniform. -/
noncomputable def sckaTKeyedHyb (j : ℕ) (ideal : Bool) :
    KeyedGame (CvCall (sckaIface IK St Msg Key Co q)) (CvOut (sckaIface IK St Msg Key Co q)) where
  Key := Unit
  State := SckaTSt IK St Msg Key Co q
  keyDist := PMF.pure ()
  oracle _ s a :=
    if s.stopped || s.used a.1 a.2.1 || !s.avail q a.1 then PMF.pure ((none, []), s)
    else (sckaTBodyHyb C j ideal a.1 a.2.2 s.data).map fun x =>
      ((some ⟨a.1, x.1⟩, x.2.2),
        { used := Function.update s.used a.1 (Function.update (s.used a.1) a.2.1 true)
          stopped := s.stopped || x.1.isAbort
          data := x.2.1 })
  init := ⟨fun _ _ => false, false, sckaData0⟩

/-- The system of the hybrid `j`. -/
noncomputable def sckaTSysHyb (j : ℕ) (ideal : Bool) :=
  OProt.oracle.sys (sckaTKeyedHyb C q j ideal)

/-- **The first hybrid.** The hybrid `0` and the game with relabelled receives accept every
adversary with the same probability. -/
theorem sckaTKeyedHyb_zero_accept (ideal : Bool)
    (B : OracleAdv (CvCall (sckaIface IK St Msg Key Co q))
      (CvOut (sckaIface IK St Msg Key Co q)) Bool) :
    (sckaTKeyedHyb C q 0 ideal).accept B = (sckaTKeyedCopy C q ideal).accept B := by
  have hb : sckaTBodyHyb C 0 ideal = sckaTBodyCopy C ideal := by
    funext o x d
    exact sckaTBodyHyb_zero C ideal o x d
  have ho : (sckaTKeyedHyb C q 0 ideal).oracle = (sckaTKeyedCopy C q ideal).oracle := by
    simp only [sckaTKeyedHyb, sckaTKeyedCopy, hb]
  unfold KeyedGame.accept
  change ((PMF.pure ()).bind fun k =>
      (OracleAdv.run ((sckaTKeyedHyb C q 0 ideal).oracle k) B
        (sckaTKeyedHyb C q 0 ideal).init).map Prod.fst) true =
    ((PMF.pure ()).bind fun k =>
      (OracleAdv.run ((sckaTKeyedCopy C q ideal).oracle k) B
        (sckaTKeyedHyb C q 0 ideal).init).map Prod.fst) true
  rw [ho]
  rfl

end Hyb

section BraidHyb

variable {KC EC DK ES SS W Ch Key : Type} [DecidableEq KC] [Inhabited KC] [DecidableEq EC]
  [Inhabited EC] [DecidableEq DK] [DecidableEq ES] [DecidableEq W] [DecidableEq Ch]
  [DecidableEq Key] [Inhabited Key] [Fintype Key] [Nonempty Key]
  (K : IncrKEM KC EC DK ES SS W) (E : ErasureCode W Ch) (kdf : SS → ℕ → Key) (q : ℕ)

/-- **The typed Braid system is the hybrid `0`.** Under the split law and the correctness of
the incremental KEM, no environment distinguishes the typed Braid system from the hybrid `0`. -/
theorem braid_adv_sckaTSysHyb_zero (hs : K.SplitLaw) (hc : K.Correct) (ideal : Bool)
    {ζ : Type}
    (Z : Env (Strat ζ (CvCall (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key
      (KC × EC) q)) (CvOut (sckaIface Unit (BraidState DK ES W Ch) (BraidMsg Ch) Key
      (KC × EC) q))) ζ) :
    adv (sckaTSys (mlkemBraid K E kdf) q ideal) (sckaTSysHyb (mlkemBraid K E kdf) q 0 ideal)
      Z = 0 := by
  rw [sckaTSys, sckaTSysHyb, OProt.adv_sys, KeyedGame.advantage,
    sckaTKeyedCopy_accept K E kdf q hs hc ideal, sckaTKeyedHyb_zero_accept, absDiff_self]

end BraidHyb

end CatCrypt.Crypto.Messaging
