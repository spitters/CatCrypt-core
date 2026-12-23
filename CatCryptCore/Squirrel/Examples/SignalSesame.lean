/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.SignalAuthMain

/-!
# Signal as a key-level protocol for Sesame

The Sesame layer (`CatCrypt.Crypto.Signal.Sesame.Model`; Blanchet, Fromherz, Jacomme, Lipp,
Mera, "CV2F*", HAL hal-05741445, 2026, section 5) authenticates users over a key-level protocol
whose correspondence has the shape of `corresp_Recv1`: a receipt at `rpk` of `m` from `spk`, with
`spk` honest, follows a send of `m` from `spk` to `rpk`. This module states that correspondence at
Signal's histories and proves it at `signalRO` with the bound of `signalRO_auth`.

The identity keys of the key level are the two sides of a pair: Alice's key `ikA[i]` and Bob's
key `ikB[i]`. A receipt of Bob's session of pair `i` (blocks 3, 4 and 6) is a receipt at
`ikB[i]` from `ikA[i]` of the ciphertext it decrypts, and a receipt of Alice's session (block 4)
one at `ikA[i]` from `ikB[i]`; a sending block of the peer's session of the same pair and variant
(Alice's blocks 2, 3, 5, Bob's block 5) is the send of the ciphertext of its output. The leak's
switch block outputs every identity key: it corrupts every key, so a key is honest before it.
The key-level correspondence `sigKeyCorrS` is the part of the four correspondences of
`sigAuthS` that does not read the session keys, and so it holds at `signalRO` with the bound of
`signalRO_auth` (`signalRO_keyCorr`).

With `CatCrypt.Crypto.Signal.Sesame.FixA.userCorr` and `CatCrypt.Crypto.Signal.Sesame.FixB.userCorr`,
which hold over every key-level protocol with this correspondence, this is the key-level half of
the user-level authentication of Sesame over Signal. Joining the two halves in one probability
space takes Sesame as a process of the Squirrel model: sending blocks whose plaintexts (fix A) or
associated data (fix B) carry the user identifiers chosen by Sesame, where the flow of
`signalRO` sends fresh plaintext names under the associated data `(pk(ikA[i]), pk(ikB[i]))`.

## Main results

* `SignalAuth.sigKeyCorrS` — **the key-level correspondence of Signal** over histories: an executed
  receipt before the switch follows an executed sending block of the peer's session of the same
  pair and variant whose output carries the ciphertext received.
* `SignalAuth.sigKeyCorrS_of_sigAuthS` — the four correspondences imply it at every entry.
* `SignalAuth.signalRO_keyCorr` — **Signal is a key-level protocol for Sesame**: the key-level
  correspondence holds at `signalRO`, at the group instance, with the bound of `signalRO_auth`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.Assumptions (GapDHDef GapDH_Advantage)
open SignalFlow SignalRO
open scoped ENNReal

section Key

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V] (K q : ℕ) (D : Type)
  (I : SFn → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (H : SHs → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)

open Classical in
/-- **The key-level correspondence of Signal** (`corresp_Recv1` at Signal's histories). An
executed receipt before the switch, of Bob's session `(i, j)` of variant `o` (block 3, 4 or 6) or
of Alice's session (block 4), follows an executed sending block of a session `(i, j')` of the
peer of variant `o` (Alice's block 2, 3 or 5, Bob's block 5) whose output carries the ciphertext
received. -/
noncomputable def sigKeyCorrS
    (pre : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q))
    (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H))) : Bool :=
  match sigInst n m q x with
  | some (.bob o, b, (i, _)) => match sigSender b with
    | some b' => !(x.exec && !sigSwitched n m V K q D I H SPay.fresh pre) ||
        @decide (∃ y ∈ pre, y.exec = true ∧ ∃ j', sigInst n m q y = some (.alice o, b', (i, j')) ∧
          sigCipher Msg.snd (.alice o) b' y.out = sigCipher Msg.snd (.bob o) b x.inp)
          (Classical.propDecidable _)
    | none => true
  | some (.alice o, 4, (i, _)) => !(x.exec && !sigSwitched n m V K q D I H SPay.fresh pre) ||
      @decide (∃ y ∈ pre, y.exec = true ∧ ∃ j', sigInst n m q y = some (.bob o, 5, (i, j')) ∧
        sigCipher Msg.snd (.bob o) 5 y.out = sigCipher Msg.snd (.alice o) 4 x.inp)
          (Classical.propDecidable _)
  | _ => true

/-- **The four correspondences imply the key-level one** at every entry, at all cell values. -/
theorem sigKeyCorrS_of_sigAuthS
    (cv : CRef (signalFlow n m V D (synI n m V D) (synH n m V D) SPay.fresh).cellsP.withTbl →
      SqMsg (roFun n m V K q D I H))
    (pre : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q))
    (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H)))
    (h : sigAuthS n m V K q D I H SPay.fresh cv pre x = true) :
    sigKeyCorrS n m V K q D I H pre x = true := by
  simp only [sigAuthS, Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, -⟩, hB⟩, hA⟩ := h
  unfold sigKeyCorrS
  unfold msgAuthBS at hB
  unfold msgAuthAS at hA
  rcases hx : sigInst n m q x with _ | ⟨r, b, i, j⟩
  · rfl
  rcases r with o | o | _
  all_goals simp only [hx] at hA hB ⊢
  · by_cases hb : b = 4
    · subst hb
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hA ⊢
      rcases hA with h | ⟨y, hy, he, j', h1, h2, -⟩
      exacts [.inl h, .inr ⟨y, hy, he, j', h1, h2⟩]
    · split <;> simp_all
  · rcases hs : sigSender b with _ | b'
    · rfl
    · simp only [hs, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hB ⊢
      rcases hB with h | ⟨y, hy, he, j', h1, h2, -⟩
      exacts [.inl h, .inr ⟨y, hy, he, j', h1, h2⟩]

end Key

section Group

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V] (K q : ℕ) {G L : Type} [Inhabited G]
  [SampleableType G] (gpow : V → G) (dh : G → V → G) (ekey : V → L)
  (prf : SKdf → G ⊕ L → Msg (roNames n m V K q) (G ⊕ L) → L)
  (aux : SHs → Msg (roNames n m V K q) (G ⊕ L) → Msg (roNames n m V K q) (G ⊕ L) →
    Msg (roNames n m V K q) (G ⊕ L))

local instance : Fintype (sActs n m).Act := (sActs n m).actFin

/-- The function symbols of Signal at the group instance. -/
local notation "GI" => grpI (fun _ x => x) gpow

/-- The hash symbols of Signal at the group instance. -/
local notation "GH" => grpH (fun _ x => x) dh ekey prf aux

/-- Signal's rewritten cut at the oracle at the group instance. -/
local notation "GRO" => signalReplRO n m V K q (G ⊕ L) GI GH SPay.fresh

/-- The rewritten cut of Signal before the oracle at the group instance. -/
local notation "GP" => SqProtoS.replaceOut (SqProtoS.cut (signalSqR n m V K q (G ⊕ L) GI GH SPay.fresh)
  (sigPh n m V (G ⊕ L) SPay.fresh)) (sigOld n m V K q (G ⊕ L) GI GH SPay.fresh) (sigNew n m V K q (G ⊕ L) GI GH SPay.fresh)

/-- The oracle of Signal at the group instance. -/
local notation "GRd" => sigRO n m V K q (G ⊕ L) GI GH

/-- The spot of pair `i` at the group instance. -/
local notation "GSp" => sigGdh n m V K q (G ⊕ L) GI GH

open Classical in
/-- **Signal is a key-level protocol for Sesame.** The key-level correspondence `sigKeyCorrS`
(`corresp_Recv1` at Signal's histories) holds at `signalRO`, at the group instance, with the
bound of `signalRO_auth`: EUF-CMA advantages of the signature reductions, gap Diffie-Hellman
advantages, INT-CTXT advantages at the message-key sites and statistical terms. -/
theorem signalRO_keyCorr (cap : ℕ) (hK : 4 ≤ K) (Gd : GapDHDef G) (priv : V → G)
    (hkey : Gd.keygen = SPComp.bind (SPComp.sample V) fun x => SPComp.pure (priv x, gpow x))
    (hcdh : ∀ s y, dh s y = Gd.cdh s (gpow y)) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
    (hinj : ∀ y s s', Gd.cdh s (gpow y) = Gd.cdh s' (gpow y) → s = s') :
    SqHoldsHS (signalRO n m V K q (G ⊕ L) GI GH SPay.fresh cap)
      (fun _ pre x => sigKeyCorrS n m V K q (G ⊕ L) GI GH pre x) fun _ Z =>
        (∑ i₀ : Fin n, Signatures.eufcmaAdvantage
          (sgSpot n m V K q (G ⊕ L) GI GH).sch.toSigScheme
          (Signatures.toEUFAdversary ((signalCutRO n m V K q (G ⊕ L) GI GH SPay.fresh cap).eufSigRedS
            (sgSpot n m V K q (G ⊕ L) GI GH) i₀ Z))) +
        (((((∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
               (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z) +
             (((Z.input.rounds * (1 + K) * (Z.input.rounds * K) : ℕ) : ℝ≥0∞) / Fintype.card V +
               (((Z.input.rounds * K) ^ 2 : ℕ) : ℝ≥0∞) / Fintype.card V)) +
             ∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
               (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z)) +
           ∑ j, ((Z.input.rounds * Z.input.rounds : ℕ) : ℝ≥0∞) /
             Fintype.card ((roNames n m V K q).Val (Function.uncurry (GRd cap).ans j))) +
           valFailFrac (sigAdDistinct n m V K q (G ⊕ L) GI GH) +
           valFailFrac (sigDhDistinct n m V K q (G ⊕ L) GI GH)) +
         ∑ p ∈ sigMkSites n m K,
           (((∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
                (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z) +
              (((Z.input.rounds * (1 + K) * (Z.input.rounds * K) : ℕ) : ℝ≥0∞) / Fintype.card V +
                (((Z.input.rounds * K) ^ 2 : ℕ) : ℝ≥0∞) / Fintype.card V)) +
              ∑ i, GapDH_Advantage Gd ((GRO cap).gdhRedS (GSp i)
                (sigEnc n m V K q gpow dh ekey prf aux) (sigAdv n m q) sigSel Z)) +
            IntCtxt_Advantage (sigAd n m V K q (G ⊕ L) GI GH cap p.1 p.2).sch
              ((GP).intCtxtRoRed (GRd cap) (sigAd n m V K q (G ⊕ L) GI GH cap p.1 p.2) Z))) :=
  (signalRO_auth n m V K q gpow dh ekey prf aux SPay.fresh cap hK Gd priv hkey hcdh hdh hinj).weaken_reach
    fun _ pre x _ h => sigKeyCorrS_of_sigAuthS n m V K q (G ⊕ L) GI GH _ pre x h

end Group

end CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth
