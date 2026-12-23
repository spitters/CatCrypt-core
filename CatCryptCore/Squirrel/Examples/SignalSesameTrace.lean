/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.SignalSesame
public import CatCryptCore.Crypto.Signal.Sesame.Model

/-!
# Signal's key-level traces in the Sesame model

`CatCrypt.Crypto.SquirrelLogic.Examples.SignalSesame` states the key-level correspondence of
Signal over its histories (`sigKeyCorrS`, a formula of each entry with the history before it).
This module reads a history of Signal as a key-level trace of the Sesame model
(`CatCrypt.Crypto.Signal.Sesame.Model`; Blanchet, Fromherz, Jacomme, Lipp, Mera, "CV2F*", HAL
hal-05741445, 2026, section 5) and proves that the correspondence of the model, `KCorr`
(`corresp_Recv1`), holds of that trace at `signalRO` with the bound of `signalRO_auth`. This is
the predicate that `CatCrypt.Crypto.Signal.Sesame.FixA.userCorr` and
`CatCrypt.Crypto.Signal.Sesame.FixB.userCorr` consume.

The identity keys of the key level are `(i, true)`, Alice's key `ikA[i]`, and `(i, false)`, Bob's
key `ikB[i]`; the payloads are the ciphertexts. An executed entry contributes:

* Alice's sending blocks 2, 3, 5 of pair `i`: `send (i, true) (i, false) c` with `c` the
  ciphertext of the output; Bob's sending block 5: `send (i, false) (i, true) c`;
* Bob's receiving blocks 3, 4, 6: `recv (i, false) (i, true) c` with `c` the ciphertext of the
  input; Alice's receiving block 4: `recv (i, true) (i, false) c`;
* the switch block of the leak, after which the leak outputs every long-term key: `corrupt k`
  for every key `k`.

The key-level correspondence of the trace of a history follows from `sigKeyCorrS` at each entry
(`kCorr_sigKeyTrace`), and so holds with the bound of `signalRO_auth` at every entry of the run
(`signalRO_kCorr`).

## Main results

* `SignalAuth.sigKeyEvs`, `SignalAuth.sigKeyTrace` — the key-level events of an entry and the
  key-level trace of a history of Signal.
* `SignalAuth.kCorr_sigKeyTrace` — **the key-level correspondence of the trace**: a history
  each of whose entries satisfies `sigKeyCorrS` with the history before it has a key-level trace
  satisfying `KCorr`.
* `SignalAuth.signalRO_kCorr` — **Signal's key-level traces in the Sesame model**: at
  `signalRO`, at the group instance, the key-level trace of the history up to every executed
  entry satisfies `KCorr`, with the bound of `signalRO_auth`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.Assumptions (GapDHDef GapDH_Advantage)
open CatCrypt.Crypto.Signal.Sesame (KEv KCorr)
open SignalFlow SignalRO
open scoped ENNReal

section Key

variable (n m : ℕ) (V : Type) [Fintype V] [Nonempty V] (K q : ℕ) (D : Type)
  (I : SFn → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)
  (H : SHs → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D → Msg (roNames n m V K q) D)

/-- The key-level events of Signal: identity keys `(i, true)` (Alice's `ikA[i]`) and
`(i, false)` (Bob's `ikB[i]`), and ciphertexts as payloads. -/
abbrev SigKEv := KEv (Fin n × Bool) (SqMsg (roFun n m V K q D I H))

/-- The corruption of every identity key. -/
def sigCorruptAll : List (SigKEv n m V K q D I H) :=
  (List.finRange n).flatMap fun i => [.corrupt (i, true), .corrupt (i, false)]

/-- **The key-level events of an entry** of Signal. An executed entry of Alice's sending block 2,
3 or 5 of pair `i` sends the ciphertext of its output from `(i, true)` to `(i, false)`, one of
Bob's sending block 5 from `(i, false)` to `(i, true)`; an executed entry of a receiving block of
Bob (3, 4, 6) receives the ciphertext of its input at `(i, false)` from `(i, true)`, one of
Alice's block 4 at `(i, true)` from `(i, false)`; the executed switch block corrupts every key. -/
def sigKeyEvs (x : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H))) :
    List (SigKEv n m V K q D I H) :=
  (if sigSwitched n m V K q D I H SPay.fresh [x] then sigCorruptAll n m V K q D I H else []) ++
  if x.exec then
    match sigInst n m q x with
    | some (.alice o, b, (i, _)) =>
      (if b = 2 ∨ b = 3 ∨ b = 5 then
        [.send (i, true) (i, false) (sigCipher Msg.snd (.alice o) b x.out)] else []) ++
      (if b = 4 then [.recv (i, true) (i, false) (sigCipher Msg.snd (.alice o) 4 x.inp)] else [])
    | some (.bob o, b, (i, _)) =>
      (if b = 5 then [.send (i, false) (i, true) (sigCipher Msg.snd (.bob o) 5 x.out)] else []) ++
      (if (sigSender b).isSome then
        [.recv (i, false) (i, true) (sigCipher Msg.snd (.bob o) b x.inp)] else [])
    | _ => []
  else []

/-- **The key-level trace** of a history of Signal: the key-level events of its entries. -/
def sigKeyTrace (h : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q)) :
    List (SigKEv n m V K q D I H) :=
  h.flatMap (sigKeyEvs n m V K q D I H)

variable {n m V K q D I H}

/-- The senders of the receiving blocks of Bob are Alice's sending blocks 2, 3 and 5. -/
theorem sigSender_sends {b b' : ℕ} (h : sigSender b = some b') : b' = 2 ∨ b' = 3 ∨ b' = 5 := by
  unfold sigSender at h
  split at h <;> cases h <;> simp

/-- A history containing the entries of a switched history is switched. -/
theorem sigSwitched_mono {h h' : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q)}
    (hsub : ∀ y ∈ h', y ∈ h) (hs : sigSwitched n m V K q D I H SPay.fresh h' = true) :
    sigSwitched n m V K q D I H SPay.fresh h = true := by
  simp only [sigSwitched, FlowDescP.roSwitched, List.any_eq_true] at hs ⊢
  obtain ⟨y, hy, hy'⟩ := hs
  exact ⟨y, hsub y hy, hy'⟩

/-- Every key is corrupted in the trace of a switched history. -/
theorem corrupt_mem_sigKeyTrace {h : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q)}
    (hs : sigSwitched n m V K q D I H SPay.fresh h = true) (k : Fin n × Bool) :
    KEv.corrupt k ∈ sigKeyTrace n m V K q D I H h := by
  obtain ⟨x, hx, hsx⟩ : ∃ x ∈ h, sigSwitched n m V K q D I H SPay.fresh [x] = true := by
    simpa only [sigSwitched, FlowDescP.roSwitched, List.any_eq_true, List.mem_singleton,
      exists_eq_left, List.any_cons, List.any_nil, Bool.or_false] using hs
  refine List.mem_flatMap.2 ⟨x, hx, List.mem_append_left _ ?_⟩
  simp only [hsx, ite_true]
  obtain ⟨i, b⟩ := k
  cases b <;> simp [sigCorruptAll]

/-- An executed sending entry of Alice's session of pair `i` puts its send into the trace. -/
theorem send_mem_sigKeyEvs_alice
    {y : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H))} {o : Bool} {b : ℕ}
    {i : Fin n} {j : Fin m} (he : y.exec = true)
    (hy : sigInst n m q y = some (.alice o, b, (i, j))) (hb : b = 2 ∨ b = 3 ∨ b = 5) :
    KEv.send (i, true) (i, false) (sigCipher Msg.snd (.alice o) b y.out) ∈
      sigKeyEvs n m V K q D I H y := by
  rcases hb with rfl | rfl | rfl <;> simp [sigKeyEvs, he, hy]

/-- An executed entry of Bob's sending block 5 of pair `i` puts its send into the trace. -/
theorem send_mem_sigKeyEvs_bob
    {y : Entry ((sActs n m).withRO q) (SqMsg (roFun n m V K q D I H))} {o : Bool}
    {i : Fin n} {j : Fin m} (he : y.exec = true)
    (hy : sigInst n m q y = some (.bob o, 5, (i, j))) :
    KEv.send (i, false) (i, true) (sigCipher Msg.snd (.bob o) 5 y.out) ∈
      sigKeyEvs n m V K q D I H y := by
  simp [sigKeyEvs, he, hy]

/-- **The key-level correspondence of the trace.** If every entry of the history satisfies
`sigKeyCorrS` with the history before it, the key-level trace of the history satisfies `KCorr`:
every receipt follows the send of its ciphertext between the same keys, or the corruption of the
sender's key. -/
theorem kCorr_sigKeyTrace (h : SqHist (roFun n m V K q D I H) ((sActs n m).withRO q))
    (hh : ∀ y ∈ h, sigKeyCorrS n m V K q D I H (histBefore h y) y = true) :
    KCorr (sigKeyTrace n m V K q D I H h) := by
  intro r s p hr
  obtain ⟨x, hx, hrx⟩ := List.mem_flatMap.1 hr
  have hc := hh x hx
  have hsub : ∀ y ∈ histBefore h x, y ∈ h := fun y hy => mem_of_mem_histBefore hy
  simp only [sigKeyEvs, List.mem_append] at hrx
  rcases hrx with hcor | hrx
  · split at hcor <;> simp [sigCorruptAll] at hcor
  by_cases hex : x.exec = true
  swap
  · simp [hex] at hrx
  simp only [hex, ite_true] at hrx
  unfold sigKeyCorrS at hc
  rcases hxi : sigInst n m q x with _ | ⟨ro, b, i, j⟩
  · simp [hxi] at hrx
  rcases ro with o | o | _
  · simp only [hxi] at hrx hc
    by_cases hb : b = 4
    · subst hb
      simp only [List.mem_append] at hrx
      rcases hrx with hrx | hrx
      · simp at hrx
      simp only [ite_true, List.mem_singleton, KEv.recv.injEq] at hrx
      obtain ⟨rfl, rfl, rfl⟩ := hrx
      simp only [hex, Bool.true_and, Bool.not_not, Bool.or_eq_true, decide_eq_true_eq] at hc
      rcases hc with hsw | ⟨y, hy, hye, j', hyi, hyc⟩
      · exact .inr (corrupt_mem_sigKeyTrace (sigSwitched_mono hsub hsw) _)
      · refine .inl (List.mem_flatMap.2 ⟨y, hsub y hy, ?_⟩)
        rw [← hyc]
        exact send_mem_sigKeyEvs_bob hye hyi
    · simp [hb] at hrx
  · simp only [hxi] at hrx hc
    rcases hs : sigSender b with _ | b'
    · by_cases hb5 : b = 5
      · subst hb5
        simp [sigSender] at hrx
      · simp [hb5, hs] at hrx
    · have hrx' : r = (i, false) ∧ s = (i, true) ∧
          p = sigCipher Msg.snd (.bob o) b x.inp := by
        by_cases hb5 : b = 5
        · subst hb5
          simp [sigSender] at hs
        · simpa [hb5, hs] using hrx
      obtain ⟨rfl, rfl, rfl⟩ := hrx'
      simp only [hs, hex, Bool.true_and, Bool.not_not, Bool.or_eq_true,
        decide_eq_true_eq] at hc
      rcases hc with hsw | ⟨y, hy, hye, j', hyi, hyc⟩
      · exact .inr (corrupt_mem_sigKeyTrace (sigSwitched_mono hsub hsw) _)
      · refine .inl (List.mem_flatMap.2 ⟨y, hsub y hy, ?_⟩)
        rw [← hyc]
        exact send_mem_sigKeyEvs_alice hye hyi (sigSender_sends hs)
  · simp [hxi] at hrx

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
/-- **Signal's key-level traces in the Sesame model.** At `signalRO`, at the group instance, the
key-level trace of the history up to every executed entry satisfies the key-level correspondence
`KCorr` of the Sesame model (`corresp_Recv1`), with the bound of `signalRO_auth`. -/
theorem signalRO_kCorr (cap : ℕ) (hK : 4 ≤ K) (Gd : GapDHDef G) (priv : V → G)
    (hkey : Gd.keygen = SPComp.bind (SPComp.sample V) fun x => SPComp.pure (priv x, gpow x))
    (hcdh : ∀ s y, dh s y = Gd.cdh s (gpow y)) (hdh : ∀ x y, dh (gpow x) y = dh (gpow y) x)
    (hinj : ∀ y s s', Gd.cdh s (gpow y) = Gd.cdh s' (gpow y) → s = s') :
    SqHoldsHS (signalRO n m V K q (G ⊕ L) GI GH SPay.fresh cap)
      (fun _ pre x => decide (KCorr (sigKeyTrace n m V K q (G ⊕ L) GI GH (x :: pre)))) fun _ Z =>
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
  (signalRO_keyCorr n m V K q gpow dh ekey prf aux cap hK Gd priv hkey hcdh hdh hinj).weaken_hist
    fun _ _ _ _ hall => decide_eq_true (kCorr_sigKeyTrace _ hall)

end Group

end CatCrypt.Crypto.SquirrelLogic.Examples.SignalAuth
