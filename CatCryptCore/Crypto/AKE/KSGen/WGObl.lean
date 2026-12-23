/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.KSGen.WGUse
public import CatCryptCore.Crypto.AKE.KSGen.NoiseIKRecv

/-!
# WireGuard: the obligations of the generic square

The obligations of WireGuard (`WGProt.lean`) for `KRelX` with the protocol states related by
`WGEq` (equal up to the key values of the records) and the game states by `TRT` (equal up to the
honest table values of the transport keys `T1`, `T2`), as for Noise IK (`NoiseIKRecv.lean`): the
adversary programs at every event are of the same shape up to the values of the transport keys,
so their runs against two patched copies are coupled; `QuietObX` at every event that delivers no
key (with the corruption of a pre-shared key) and `HonObX` at every honest event; the square of
WireGuard from the coupling at its completing events `recv1`, `recv2`.

## Main results

* `relA_wgAdv` — the adversary programs of WireGuard at every event, from `WGEq`-related states.
* `wg_run_relT` — their runs against two patched copies from `TRT`-related states.
* `wg_quietObT`, `wg_honObT` — `QuietObX` and `HonObX` with `GRel := TRT`.
* `wg_gap_le_of_recv` — **the square of WireGuard from its completing events**: the distance of
  WireGuard over the split copy and the flagged simulated world is at most the flag bound, for
  every bad event at which `recv1` and `recv2` are coupled.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.KSGen

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.TLS.KeySchedule (IH)
open CatCrypt.XDijkstra (Couples Couples_pure Couples_bind Couples_same Couples_mono_rel)

/-! ## States equal up to the key values -/

section Eq

variable {W A Sec : Type}

/-- **Two states of WireGuard equal up to the key values**: the records with the key values
forgotten are equal, and so is every other component. -/
structure WGEq (s s' : WGSt W A Sec) : Prop where
  st : eraseSt s.st = eraseSt s'.st
  lt : s.lt = s'.lt
  eph : s.eph = s'.eph
  gen : s.gen = s'.gen
  ini : s.ini = s'.ini
  sent1 : s.sent1 = s'.sent1
  sent2 : s.sent2 = s'.sent2
  done : s.done = s'.done
  pskIx : s.pskIx = s'.pskIx
  pskBad : s.pskBad = s'.pskBad
  nPsk : s.nPsk = s'.nPsk

theorem WGEq.refl (s : WGSt W A Sec) : WGEq s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem wgEq_wgSetKey {s s' : WGSt W A Sec} (h : WGEq s s') (x : Inst) (k k' : Sec × Sec)
    (d : W × W) : WGEq (wgSetKey s x k d) (wgSetKey s' x k' d) := by
  refine ⟨?_, h.lt, h.eph, h.gen, h.ini, h.sent1, h.sent2, by simp only [wgSetKey, h.done],
    h.pskIx, h.pskBad, h.nPsk⟩
  have hr := eraseSt_recs h.st x
  simp only [wgSetKey]
  rcases h1 : s.st.recs x with _ | r <;> rcases h2 : s'.st.recs x with _ | r' <;>
    rw [h1, h2] at hr <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq] at hr
  · exact h.st
  · exact eraseSt_setRec_key h.st x hr k k'

theorem wgEq_regPsk {s s' : WGSt W A Sec} (h : WGEq s s') (i j : PartyId) (q : ℕ) :
    WGEq (wgRegPsk s i j q) (wgRegPsk s' i j q) :=
  ⟨h.st, h.lt, h.eph, h.gen, h.ini, h.sent1, h.sent2, h.done,
    by simp only [wgRegPsk, h.pskIx], h.pskBad, by simp only [wgRegPsk, h.nPsk]⟩

theorem wgEq_corruptPsk {s s' : WGSt W A Sec} (h : WGEq s s') (i j : PartyId) (v : Sec) :
    WGEq (wgCorruptPsk s i j v) (wgCorruptPsk s' i j v) := by
  unfold wgCorruptPsk
  rw [h.pskIx]
  rcases s'.pskIx i j with _ | q
  · exact ⟨h.st, h.lt, h.eph, h.gen, h.ini, h.sent1, h.sent2, h.done, rfl,
      by simp only [h.pskBad], h.nPsk⟩
  · exact h

theorem pendG_of_wgEq {s s' : WGSt W A Sec} (hs : WGEq s s') (pid : PartyId) :
    pendG s.st pid = pendG s'.st pid := by
  rw [← pendG_eraseSt s.st, hs.st, pendG_eraseSt]

end Eq

/-! ## The programs of WireGuard up to the values of the transport keys -/

section WGRelA

variable {Sc W A Hs Sec Tr VK SK Sig β β' : Type} [DecidableEq W] [DecidableEq Sec]
  {Rr : β → β' → Prop}

/-- The relation of the returned values of the adversary programs: equal outputs and states equal
up to the key values. -/
def WGR (p p' : WGSt W A Sec × IKOut Sc W Sec) : Prop := p.2 = p'.2 ∧ WGEq p.1 p'.1

omit [DecidableEq W] [DecidableEq Sec] in
theorem relA_wgGenProg {s s' : WGSt W A Sec} (hs : WGEq s s')
    {fail : WGProg Sc W A Hs Sec Tr VK SK Sig β} {fail' : WGProg Sc W A Hs Sec Tr VK SK Sig β'}
    {k : ℕ × W → WGSt W A Sec → WGProg Sc W A Hs Sec Tr VK SK Sig β}
    {k' : ℕ × W → WGSt W A Sec → WGProg Sc W A Hs Sec Tr VK SK Sig β'}
    (hf : GProg.RelA (AnsEqG wgSpec.keyNames) Rr fail fail')
    (hk : ∀ l s₁ s₁', WGEq s₁ s₁' → GProg.RelA (AnsEqG wgSpec.keyNames) Rr (k l s₁) (k' l s₁')) :
    GProg.RelA (AnsEqG wgSpec.keyNames) Rr (wgGenProg s fail k) (wgGenProg s' fail' k') := by
  refine ⟨rfl, fun r r' hr => ?_⟩
  obtain rfl := ansEqG_eq wgSpec.keyNames (by simp [isNsGet]) hr
  rcases r with ⟨_, c⟩
  rcases c with _ | _ | _ | (X | o) | _ | _ | _ | _ | _
  all_goals first
    | exact hf
    | exact hs.gen ▸ hk _ _ _ ⟨hs.st, hs.lt, hs.eph, by rw [hs.gen], hs.ini, hs.sent1, hs.sent2,
        hs.done, hs.pskIx, hs.pskBad, hs.nPsk⟩

omit [DecidableEq W] [DecidableEq Sec] in
theorem relA_wgLtProg {s s' : WGSt W A Sec} (hs : WGEq s s') (pid : PartyId)
    {fail : WGProg Sc W A Hs Sec Tr VK SK Sig β} {fail' : WGProg Sc W A Hs Sec Tr VK SK Sig β'}
    {k : ℕ × W → WGSt W A Sec → WGProg Sc W A Hs Sec Tr VK SK Sig β}
    {k' : ℕ × W → WGSt W A Sec → WGProg Sc W A Hs Sec Tr VK SK Sig β'}
    (hf : GProg.RelA (AnsEqG wgSpec.keyNames) Rr fail fail')
    (hk : ∀ l s₁ s₁', WGEq s₁ s₁' → GProg.RelA (AnsEqG wgSpec.keyNames) Rr (k l s₁) (k' l s₁')) :
    GProg.RelA (AnsEqG wgSpec.keyNames) Rr (wgLtProg s pid fail k) (wgLtProg s' pid fail' k') := by
  unfold wgLtProg
  rw [hs.lt]
  rcases s'.lt pid with _ | l
  · exact relA_wgGenProg hs hf fun l s₁ s₁' h1 => hk l _ _
      ⟨h1.st, by rw [h1.lt], h1.eph, h1.gen, h1.ini, h1.sent1, h1.sent2, h1.done, h1.pskIx,
        h1.pskBad, h1.nPsk⟩
  · exact hk l s s' hs

omit [DecidableEq W] [DecidableEq Sec] in
/-- **The pre-shared key of a pair** from states equal up to the key values: the same
registration, the same index, states equal up to the key values. -/
theorem relA_pskProg (pskOf : SK → Sec) {s s' : WGSt W A Sec} (hs : WGEq s s') (i j : PartyId)
    {fail : WGProg Sc W A Hs Sec Tr VK SK Sig β} {fail' : WGProg Sc W A Hs Sec Tr VK SK Sig β'}
    {k : ℕ → WGSt W A Sec → WGProg Sc W A Hs Sec Tr VK SK Sig β}
    {k' : ℕ → WGSt W A Sec → WGProg Sc W A Hs Sec Tr VK SK Sig β'}
    (hf : GProg.RelA (AnsEqG wgSpec.keyNames) Rr fail fail')
    (hk : ∀ q s₁ s₁', WGEq s₁ s₁' → GProg.RelA (AnsEqG wgSpec.keyNames) Rr (k q s₁) (k' q s₁')) :
    GProg.RelA (AnsEqG wgSpec.keyNames) Rr (pskProg pskOf s i j fail k)
      (pskProg pskOf s' i j fail' k') := by
  unfold pskProg
  rw [hs.pskIx, hs.pskBad, hs.nPsk]
  rcases s'.pskIx i j with _ | q
  · rcases s'.pskBad i j with _ | v
    · exact ⟨rfl, fun l => relA_askHdlG _ _ (by simp [isNsGet]) hf fun _ =>
        hk _ _ _ (wgEq_regPsk hs i j _)⟩
    · exact relA_askHdlG _ _ (by simp [isNsGet]) hf fun _ => hk _ _ _ (wgEq_regPsk hs i j _)
  · exact hk q s s' hs

omit [DecidableEq W] [DecidableEq Sec] in
theorem relA_wgMixP (a0 : A) (p ck c kn : WGName) (hs : GH WGName (IH W) A) (sh : IH W)
    {fail : WGProg Sc W A Hs Sec Tr VK SK Sig β} {fail' : WGProg Sc W A Hs Sec Tr VK SK Sig β'}
    {kk : GH WGName (IH W) A → GH WGName (IH W) A → WGProg Sc W A Hs Sec Tr VK SK Sig β}
    {kk' : GH WGName (IH W) A → GH WGName (IH W) A → WGProg Sc W A Hs Sec Tr VK SK Sig β'}
    (hf : GProg.RelA (AnsEqG wgSpec.keyNames) Rr fail fail')
    (hk : ∀ h₁ h₂, GProg.RelA (AnsEqG wgSpec.keyNames) Rr (kk h₁ h₂) (kk' h₁ h₂)) :
    GProg.RelA (AnsEqG wgSpec.keyNames) Rr (wgMixP a0 p ck c kn hs sh fail kk)
      (wgMixP a0 p ck c kn hs sh fail' kk') :=
  relA_stageProg _ _ _ _ _ hf fun _ outs => by
    rcases outs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    all_goals first | exact hf | exact hk _ _

omit [DecidableEq W] [DecidableEq Sec] in
theorem relA_wgPskP (a0 : A) (hs : GH WGName (IH W) A) (q : ℕ)
    {fail : WGProg Sc W A Hs Sec Tr VK SK Sig β} {fail' : WGProg Sc W A Hs Sec Tr VK SK Sig β'}
    {kk : GH WGName (IH W) A → GH WGName (IH W) A → WGProg Sc W A Hs Sec Tr VK SK Sig β}
    {kk' : GH WGName (IH W) A → GH WGName (IH W) A → WGProg Sc W A Hs Sec Tr VK SK Sig β'}
    (hf : GProg.RelA (AnsEqG wgSpec.keyNames) Rr fail fail')
    (hk : ∀ h₁ h₂, GProg.RelA (AnsEqG wgSpec.keyNames) Rr (kk h₁ h₂) (kk' h₁ h₂)) :
    GProg.RelA (AnsEqG wgSpec.keyNames) Rr (wgPskP a0 hs q fail kk) (wgPskP a0 hs q fail' kk') :=
  relA_stageProg _ _ _ _ _ hf fun _ outs => by
    rcases outs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
    all_goals first | exact hf | exact hk _ _

omit [DecidableEq W] [DecidableEq Sec] in
/-- A tag under a key that is no transport key. -/
theorem relA_wgTagP (h : GH WGName (IH W) A) (n : WGName) (t : Tr) (hn : n ∉ wgSpec.keyNames)
    {fail : WGProg Sc W A Hs Sec Tr VK SK Sig β} {fail' : WGProg Sc W A Hs Sec Tr VK SK Sig β'}
    {k : Sec → WGProg Sc W A Hs Sec Tr VK SK Sig β} {k' : Sec → WGProg Sc W A Hs Sec Tr VK SK Sig β'}
    (hf : GProg.RelA (AnsEqG wgSpec.keyNames) Rr fail fail')
    (hk : ∀ v, GProg.RelA (AnsEqG wgSpec.keyNames) Rr (k v) (k' v)) :
    GProg.RelA (AnsEqG wgSpec.keyNames) Rr (wgTagP h n t fail k) (wgTagP h n t fail' k') :=
  relA_askKeyG _ _ hf fun v v' b hv => by
    obtain rfl := hv (by simpa [isNsGet] using hn)
    exact ⟨rfl, rfl, fun w => hk w⟩

omit [DecidableEq W] [DecidableEq Sec] in
theorem relA_wgAskReveal (i : ℕ) {k : Option Sc → WGProg Sc W A Hs Sec Tr VK SK Sig β}
    {k' : Option Sc → WGProg Sc W A Hs Sec Tr VK SK Sig β'}
    (hk : ∀ o, GProg.RelA (AnsEqG wgSpec.keyNames) Rr (k o) (k' o)) :
    GProg.RelA (AnsEqG wgSpec.keyNames) Rr (wgAskReveal i k) (wgAskReveal i k') := by
  refine ⟨rfl, fun r r' hr => ?_⟩
  obtain rfl := ansEqG_eq wgSpec.keyNames (by simp [isNsGet]) hr
  rcases r with ⟨_, c⟩
  rcases c with _ | _ | _ | (X | o) | _ | _ | _ | _ | _
  all_goals exact hk _

omit [DecidableEq W] [DecidableEq Sec] in
/-- **`Split()`**: the continuations are related at every two values of the transport keys. -/
theorem relA_wgSplitP (a0 : A) (hs : GH WGName (IH W) A)
    {fail : WGProg Sc W A Hs Sec Tr VK SK Sig β} {fail' : WGProg Sc W A Hs Sec Tr VK SK Sig β'}
    {k : Sec × Sec → WGProg Sc W A Hs Sec Tr VK SK Sig β}
    {k' : Sec × Sec → WGProg Sc W A Hs Sec Tr VK SK Sig β'}
    (hf : GProg.RelA (AnsEqG wgSpec.keyNames) Rr fail fail')
    (hk : ∀ v v', GProg.RelA (AnsEqG wgSpec.keyNames) Rr (k v) (k' v')) :
    GProg.RelA (AnsEqG wgSpec.keyNames) Rr (wgSplitP a0 hs fail k) (wgSplitP a0 hs fail' k') :=
  relA_stageProg _ _ _ _ _ hf fun _ outs => by
    rcases outs with _ | ⟨h₁, _ | ⟨h₂, _ | _⟩⟩
    all_goals first
      | exact hf
      | exact relA_askKeyG _ _ hf fun _ _ _ _ => relA_askKeyG _ _ hf fun _ _ _ _ => hk _ _

variable (Tp : IKTr W Tr) (a0 : A) (pskOf : SK → Sec)

omit [DecidableEq W] [DecidableEq Sec] in
theorem relA_wgSend1 {s s' : WGSt W A Sec} (hs : WGEq s s') (x : Inst) :
    GProg.RelA (AnsEqG wgSpec.keyNames) WGR
      (wgSend1 (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 s x)
      (wgSend1 Tp a0 s' x) := by
  have hr := eraseSt_recs hs.st x
  have hF : GProg.RelA (AnsEqG wgSpec.keyNames) WGR
      (.ret (s, .msg1 none) : WGProg Sc W A Hs Sec Tr VK SK Sig (WGSt W A Sec × IKOut Sc W Sec))
      (.ret (s', .msg1 none)) := GProg.relA_ret ⟨rfl, hs⟩
  unfold wgSend1
  rcases h1 : s.st.recs x with _ | r <;> rcases h2 : s'.st.recs x with _ | r' <;>
    rw [h1, h2] at hr <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq] at hr
  · exact hF
  · obtain ⟨hpeer, hrole, -, hkey'⟩ := (by simpa [eraseRec] using hr :
      r.peer = r'.peer ∧ r.role = r'.role ∧ r.status = r'.status ∧
        r.key.map (fun _ => ()) = r'.key.map (fun _ => ()))
    have hkey : r.key.isNone = r'.key.isNone := by simpa using congrArg Option.isNone hkey'
    dsimp only
    rw [hpeer, hrole, hkey, hs.eph]
    split_ifs
    · refine relA_wgLtProg hs _ hF fun lr s₁ s₁' h1 => ?_
      refine relA_wgLtProg h1 _ hF fun li s₂ s₂' h2 => ?_
      refine relA_wgGenProg h2 hF fun le s₃ s₃' h3 => ?_
      refine relA_wgMixP a0 _ _ _ _ _ _ hF fun hc₁ hk₁ => ?_
      refine relA_wgTagP _ _ _ (by simp [wgSpec_keyNames]) hF fun c₁ => ?_
      refine relA_wgMixP a0 _ _ _ _ _ _ hF fun hc₂ hk₂ => ?_
      refine relA_wgTagP _ _ _ (by simp [wgSpec_keyNames]) hF fun c₂ => ?_
      exact GProg.relA_ret ⟨rfl, ⟨h3.st, h3.lt, by rw [h3.eph], h3.gen, by rw [h3.ini],
        by rw [h3.sent1], h3.sent2, h3.done, h3.pskIx, h3.pskBad, h3.nPsk⟩⟩
    · exact hF

/-- **`recv1` from states equal up to the key values.** -/
theorem relA_wgRecv1 {s s' : WGSt W A Sec} (hs : WGEq s s') (filt : Bool) (x : Inst) (E S : W)
    (c₁ c₂ : Sec) :
    GProg.RelA (AnsEqG wgSpec.keyNames) WGR
      (wgRecv1 (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf filt s x E S
        c₁ c₂)
      (wgRecv1 Tp a0 pskOf filt s' x E S c₁ c₂) := by
  have hr := eraseSt_recs hs.st x
  have hF : GProg.RelA (AnsEqG wgSpec.keyNames) WGR
      (.ret (s, .msg2 none) : WGProg Sc W A Hs Sec Tr VK SK Sig (WGSt W A Sec × IKOut Sc W Sec))
      (.ret (s', .msg2 none)) := GProg.relA_ret ⟨rfl, hs⟩
  unfold wgRecv1
  rcases h1 : s.st.recs x with _ | r <;> rcases h2 : s'.st.recs x with _ | r' <;>
    rw [h1, h2] at hr <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq] at hr
  · exact hF
  · obtain ⟨hpeer, hrole, -, hkey'⟩ := (by simpa [eraseRec] using hr :
      r.peer = r'.peer ∧ r.role = r'.role ∧ r.status = r'.status ∧
        r.key.map (fun _ => ()) = r'.key.map (fun _ => ()))
    have hkey : r.key.isNone = r'.key.isNone := by simpa using congrArg Option.isNone hkey'
    dsimp only
    rw [hpeer, hrole, hkey, hs.eph]
    split_ifs
    · refine relA_wgLtProg hs _ hF fun lr s₁ s₁' h1 => ?_
      refine relA_wgLtProg h1 _ hF fun li s₂ s₂' h2 => ?_
      have hc : s₂.st.corrupt = s₂'.st.corrupt := by
        simpa [eraseSt] using congrArg St.corrupt h2.st
      rw [hc, h2.sent1, h2.gen]
      split_ifs
      · refine relA_wgMixP a0 _ _ _ _ _ _ hF fun hc₁ hk₁ => ?_
        refine relA_wgTagP _ _ _ (by simp [wgSpec_keyNames]) hF fun v₁ => ?_
        refine relA_wgMixP a0 _ _ _ _ _ _ hF fun hc₂ hk₂ => ?_
        refine relA_wgTagP _ _ _ (by simp [wgSpec_keyNames]) hF fun v₂ => ?_
        split_ifs
        · refine relA_wgGenProg h2 hF fun le s₃ s₃' h3 => ?_
          refine relA_wgMixP a0 _ _ _ _ _ _ hF fun hc₃ _ => ?_
          refine relA_wgMixP a0 _ _ _ _ _ _ hF fun hc₄ _ => ?_
          refine relA_pskProg pskOf h3 _ _ hF fun q s₄ s₄' h4 => ?_
          refine relA_wgPskP a0 _ _ hF fun hc₅ hk₅ => ?_
          refine relA_wgTagP _ _ _ (by simp [wgSpec_keyNames]) hF fun c₅ => ?_
          refine relA_wgSplitP a0 _ hF fun kv kv' => ?_
          refine GProg.relA_ret ⟨rfl, wgEq_wgSetKey ?_ x kv kv' _⟩
          exact ⟨h4.st, h4.lt, by rw [h4.eph], h4.gen, h4.ini, h4.sent1, by rw [h4.sent2],
            h4.done, h4.pskIx, h4.pskBad, h4.nPsk⟩
        · exact hF
      · exact hF
    · exact hF

/-- **`recv2` from states equal up to the key values.** -/
theorem relA_wgRecv2 {s s' : WGSt W A Sec} (hs : WGEq s s') (filt : Bool) (x : Inst) (E : W)
    (c : Sec) :
    GProg.RelA (AnsEqG wgSpec.keyNames) WGR
      (wgRecv2 (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf filt s x E c)
      (wgRecv2 Tp a0 pskOf filt s' x E c) := by
  have hr := eraseSt_recs hs.st x
  have hc : s.st.corrupt = s'.st.corrupt := by simpa [eraseSt] using congrArg St.corrupt hs.st
  have hF : GProg.RelA (AnsEqG wgSpec.keyNames) WGR
      (.ret (s, .ack) : WGProg Sc W A Hs Sec Tr VK SK Sig (WGSt W A Sec × IKOut Sc W Sec))
      (.ret (s', .ack)) := GProg.relA_ret ⟨rfl, hs⟩
  unfold wgRecv2
  rw [hs.eph, hs.ini, hs.lt, hc, hs.sent2, hs.gen]
  rcases h1 : s.st.recs x with _ | r <;> rcases h2 : s'.st.recs x with _ | r' <;>
    rw [h1, h2] at hr <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq] at hr
  · exact hF
  · obtain ⟨hpeer, hrole, -, hkey'⟩ := (by simpa [eraseRec] using hr :
      r.peer = r'.peer ∧ r.role = r'.role ∧ r.status = r'.status ∧
        r.key.map (fun _ => ()) = r'.key.map (fun _ => ()))
    have hkey : r.key.isNone = r'.key.isNone := by simpa using congrArg Option.isNone hkey'
    dsimp only
    rw [hpeer, hrole, hkey]
    rcases s'.eph x with _ | le
    · exact hF
    rcases s'.ini x with _ | hc₂
    · exact hF
    rcases s'.lt x.2 with _ | li
    · exact hF
    rcases s'.lt r'.peer with _ | lr
    · exact hF
    dsimp only
    split_ifs
    · refine relA_wgMixP a0 _ _ _ _ _ _ hF fun hc₃ _ => ?_
      refine relA_wgMixP a0 _ _ _ _ _ _ hF fun hc₄ _ => ?_
      refine relA_pskProg pskOf hs _ _ hF fun q s₁ s₁' h1 => ?_
      refine relA_wgPskP a0 _ _ hF fun hc₅ hk₅ => ?_
      refine relA_wgTagP _ _ _ (by simp [wgSpec_keyNames]) hF fun v => ?_
      split_ifs
      · exact relA_wgSplitP a0 _ hF fun kv kv' =>
          GProg.relA_ret ⟨rfl, wgEq_wgSetKey h1 x kv kv' _⟩
      · exact hF
    · exact hF

/-- **The adversary programs of WireGuard at every event** from states equal up to the key values
are of the same shape up to the values of the transport keys. -/
theorem relA_wgAdv {s s' : WGSt W A Sec} (hs : WGEq s s') (a : WGEv W Sec) :
    GProg.RelA (AnsEqG wgSpec.keyNames) WGR
      (wgAdv (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf true s a)
      (wgAdv Tp a0 pskOf true s' a) := by
  cases a with
  | idle => exact GProg.relA_ret ⟨rfl, hs⟩
  | poll =>
    have h1 : eraseSt (pollStep s.st).1 = eraseSt (pollStep s'.st).1 := by
      have e1 := congrArg Prod.fst (pollStep_eraseSt s.st)
      have e2 := congrArg Prod.fst (pollStep_eraseSt s'.st)
      simp only at e1 e2
      rw [← e1, ← e2, hs.st]
    have h2 : (pollStep s.st).2 = (pollStep s'.st).2 := by
      have e1 := congrArg Prod.snd (pollStep_eraseSt s.st)
      have e2 := congrArg Prod.snd (pollStep_eraseSt s'.st)
      simp only at e1 e2
      rw [← e1, ← e2, hs.st]
    exact GProg.relA_ret ⟨congrArg IKOut.notice h2,
      ⟨h1, hs.lt, hs.eph, hs.gen, hs.ini, hs.sent1, hs.sent2, hs.done, hs.pskIx, hs.pskBad,
        hs.nPsk⟩⟩
  | pub pid =>
    dsimp only [wgAdv]
    refine relA_wgLtProg hs pid ?_ fun _ _ _ h1 => ?_
    · exact GProg.relA_ret ⟨rfl, hs⟩
    · exact GProg.relA_ret ⟨rfl, h1⟩
  | corrupt pid =>
    have hC : WGEq { s with st := corruptStep s.st pid, lt := s'.lt }
        { s' with st := corruptStep s'.st pid } :=
      ⟨by rw [eraseSt_corruptStep, eraseSt_corruptStep, hs.st], rfl, hs.eph, hs.gen, hs.ini,
        hs.sent1, hs.sent2, hs.done, hs.pskIx, hs.pskBad, hs.nPsk⟩
    dsimp only [wgAdv]
    rw [pendG_of_wgEq hs, hs.lt]
    split_ifs
    · exact GProg.relA_ret ⟨rfl, hs⟩
    · rcases s'.lt pid with _ | l
      · exact GProg.relA_ret ⟨rfl, hC⟩
      · exact relA_wgAskReveal _ fun _ => GProg.relA_ret ⟨rfl, hC⟩
  | corruptPsk i j v => exact GProg.relA_ret ⟨rfl, wgEq_corruptPsk hs i j v⟩
  | send1 sid pid => exact relA_wgSend1 Tp a0 hs _
  | recv1 sid pid E S c₁ c₂ => exact relA_wgRecv1 Tp a0 pskOf hs true _ E S c₁ c₂
  | recv2 sid pid E c => exact relA_wgRecv2 Tp a0 pskOf hs true _ E c

/-- **The records of the state after an adversary event that delivers no key** are those
before. -/
theorem allRet_wgAdv_recs (s : WGSt W A Sec) (a : WGEv W Sec)
    (ha : (wgHooks (A := A) (Sc := Sc)).deliverAt a = none) :
    GProg.AllRet (fun p : WGSt W A Sec × IKOut Sc W Sec => p.1.st.recs = s.st.recs)
      (wgAdv (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf true s a) := by
  cases a with
  | idle => exact rfl
  | poll =>
    show (pollStep s.st).1.recs = s.st.recs
    unfold pollStep
    split <;> rfl
  | pub pid =>
    dsimp only [wgAdv]
    refine allRet_wgLtProg s pid ?_ fun _ _ h1 _ => ?_
    · exact rfl
    · exact congrArg St.recs h1
  | corrupt pid =>
    dsimp only [wgAdv]
    split_ifs
    · exact rfl
    · rcases s.lt pid with _ | l
      · exact rfl
      · intro r
        rcases r with ⟨_, c⟩
        rcases c with _ | _ | _ | (X | o) | _ | _ | _ | _ | _ <;> exact rfl
  | corruptPsk i j v => exact congrArg St.recs (wgCorruptPsk_st s i j v).1
  | send1 sid pid =>
    exact GProg.allRet_mono (fun p h => by rw [h.1]) _ (allRet_wgSend1 Tp a0 s (sid, pid))
  | recv1 sid pid E S c₁ c₂ => simp [wgHooks] at ha
  | recv2 sid pid E c => simp [wgHooks] at ha

end WGRelA

/-! ## The obligations with the game states related by `TRT` -/

section ObT

variable {Sc W A Hs Sec Tr VK SK Sig : Type} [DecidableEq W] [DecidableEq Sec] (Tp : IKTr W Tr)
  (a0 : A) (pskOf : SK → Sec) [DecidableEq A] [DecidableEq Hs] [Fintype Sec] [Nonempty Sec]
  (I : KDInst WGName HLab (IH W) (Unit ⊕ ℕ) (W ⊕ Option Sc) W A Hs Sec) (Al : GAlg Tr VK SK Sig Sec)
  (imp : Rec (Sec × Sec) → Bool) (k : (gksSplit I wgSpec.keyNames).Key)

/-- The link of the functionality to the records and the completion data of the copy. -/
def WGInv (imp : Rec (Sec × Sec) → Bool) (s : WGSt W A Sec) (t : St (Sec × Sec)) : Prop :=
  LinkG imp s.st s.done t

omit [Fintype Sec] [Nonempty Sec] in
/-- **The runs of an adversary step of WireGuard against two patched copies** from states equal
up to the key values and `TRT`-related game states: equal outputs, states equal up to the key
values, `TRT`-related game states. -/
theorem wg_run_relT (hG : I.G = wgSpec.graph) (p p' : WGName → Option Sec)
    (hp : ∀ m, m ∉ wgSpec.keyNames → p m = none) (hp' : ∀ m, m ∉ wgSpec.keyNames → p' m = none)
    (a : WGEv W Sec) (s s' : WGSt W A Sec) (g g' : (gksSplit I wgSpec.keyNames).State)
    (hs : WGEq s s') (hg : TRT I wgSpec.keyNames g g') :
    Couples (OracleAdv.run (ovTop I wgSpec.keyNames p)
        (((wgProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf).step true s
          (.inr a)).toAdv Al) g)
      (OracleAdv.run (ovTop I wgSpec.keyNames p')
        (((wgProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf).step true s'
          (.inr a)).toAdv Al) g')
      (fun r q => r.1.2 = q.1.2 ∧ WGEq r.1.1 q.1.1 ∧ TRT I wgSpec.keyNames r.2 q.2) := by
  have hleaf : ∀ n m, I.G.keyName n = some m → m ∉ wgSpec.keyNames :=
    fun n m h => wgSpec_wf.key_leaf n m (hG ▸ h)
  refine Couples_mono_rel (fun x y h => ⟨h.1.1, h.1.2, h.2⟩)
    (GProg.run_couples_relA Al (ovTop I wgSpec.keyNames p) (ovTop I wgSpec.keyNames p')
      (AnsEqG wgSpec.keyNames) (TRT I wgSpec.keyNames)
      (fun g g' q hg => ovTop_rel I wgSpec.keyNames hleaf p p' hp hp' g g' q hg)
      (fun p p' : WGSt W A Sec × (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) =>
        p.2 = p'.2 ∧ WGEq p.1 p'.1) _ _ ?_ g g' hg)
  exact GProg.relA_bind _ _ _ _ (relA_wgAdv Tp a0 pskOf hs a) fun p p' (h : WGR p p') =>
    GProg.relA_ret ⟨congrArg Sum.inr h.1, h.2⟩

omit [Fintype Sec] [Nonempty Sec] in
/-- Every activation at an adversary event answers on the adversary port. -/
theorem wg_adv_out (a : WGEv W Sec) (s' : WGSt W A Sec)
    (g' : (gksSplit I wgSpec.keyNames).State) :
    ∀ x ∈ (runAct I wgSpec.keyNames
      (wgProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf) Al k s' (.inr a)
        g').support, ∃ o, x.1.2 = .inr o := by
  intro x hx
  exact GProg.run_support_allRet Al _
    (fun p : WGSt W A Sec × (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) => ∃ o, p.2 = .inr o)
    ((wgAdv Tp a0 pskOf true s' a).bind fun p => .ret (p.1, .inr p.2))
    (GProg.allRet_bind _ _ (GProg.allRet_of_forall (fun p => ⟨p.2, rfl⟩) _)) g' x hx

omit [Fintype Sec] [Nonempty Sec] in
/-- The run of an adversary event against the split copy, from `WGEq`-related states and
`TRT`-related game states. -/
theorem wg_runAct_relT (hG : I.G = wgSpec.graph) (a : WGEv W Sec) :
    ∀ s s' g g', WGEq s s' → TRT I wgSpec.keyNames g g' →
      Couples (runAct I wgSpec.keyNames (wgProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig)
          Tp a0 pskOf) Al k s (.inr a) g)
        (runAct I wgSpec.keyNames (wgProt Tp a0 pskOf) Al k s' (.inr a) g')
        (fun x y => x.1.2 = y.1.2 ∧ WGEq x.1.1 y.1.1 ∧ TRT I wgSpec.keyNames x.2 y.2) := by
  intro s s' g g' hs hg
  obtain rfl : k = () := rfl
  simp only [runAct]
  rw [← ovTop_none]
  exact wg_run_relT Tp a0 pskOf I Al hG _ _ (fun _ _ => rfl) (fun _ _ => rfl) a s s' g g' hs hg

omit [Fintype Sec] [Nonempty Sec] in
/-- The invariant at an event that keeps the records and the completion data and asks no call
of the functionality. -/
theorem wg_inv_of_keep (a : WGEv W Sec)
    (hreact : ∀ s₀ s₁ : WGSt W A Sec, (wgHooks (Sc := Sc)).react s₀ s₁ a = none)
    (hkeep : ∀ s : WGSt W A Sec, GProg.AllRet
      (fun p : WGSt W A Sec × IKOut Sc W Sec => p.1.st = s.st ∧ p.1.done = s.done)
      (wgAdv (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf true s a)) :
    ∀ s₀ t g', WGInv imp s₀ t → ∀ x ∈ (runAct I wgSpec.keyNames
        (wgProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf) Al k s₀ (.inr a)
          g').support,
      ∀ s, WGEq s x.1.1 →
        ((wgHooks (A := A) (Sc := Sc)).react s₀ x.1.1 a = none → WGInv imp x.1.1 t) ∧
        ∀ c, (wgHooks (A := A) (Sc := Sc)).react s₀ x.1.1 a = some c →
          WGEq s c.2 ∧ ∀ kf, WGInv imp c.2 (fStepF imp t (.inr c.1) kf).1 := by
  intro s₀ t g' hI x hx s _
  have hP := GProg.run_support_allRet Al _
    (fun p : WGSt W A Sec × (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) =>
      p.1.st = s₀.st ∧ p.1.done = s₀.done) _
    (GProg.allRet_bind _ _ (hkeep s₀)) g' x hx
  refine ⟨fun _ => ?_, fun c hc => by rw [hreact] at hc; cases hc⟩
  unfold WGInv
  rw [hP.1, hP.2]
  exact hI

omit [Fintype Sec] [Nonempty Sec] in
/-- **The obligation `QuietOb` at every adversary event of WireGuard that delivers no key**, with
`GRel := TRT`. -/
theorem wg_quietOb (hG : I.G = wgSpec.graph) (a : WGEv W Sec)
    (ha : (wgHooks (A := A) (Sc := Sc)).deliverAt a = none) :
    QuietOb I wgSpec.keyNames (wgProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf)
      Al wgHooks imp k WGEq (TRT I wgSpec.keyNames) (WGInv imp) a where
  run := wg_runAct_relT Tp a0 pskOf I Al k hG a
  adv := wg_adv_out Tp a0 pskOf I Al k a
  inv := by
    cases a with
    | idle =>
      exact wg_inv_of_keep Tp a0 pskOf I Al imp k .idle (fun _ _ => rfl) fun _ => ⟨rfl, rfl⟩
    | pub pid =>
      exact wg_inv_of_keep Tp a0 pskOf I Al imp k (.pub pid) (fun _ _ => rfl) fun s => by
        unfold wgAdv
        exact allRet_wgLtProg s pid (by exact ⟨rfl, rfl⟩) fun _ _ h1 h2 => by exact ⟨h1, h2⟩
    | corruptPsk i j v =>
      exact wg_inv_of_keep Tp a0 pskOf I Al imp k (.corruptPsk i j v) (fun _ _ => rfl)
        fun s => wgCorruptPsk_st s i j v
    | send1 sid pid =>
      exact wg_inv_of_keep Tp a0 pskOf I Al imp k (.send1 sid pid) (fun _ _ => rfl)
        fun s => allRet_wgSend1 Tp a0 s (sid, pid)
    | poll =>
      intro s₀ t g' hI x hx s hs
      simp only [runAct, wgProt, wgAdv, GProg.bind, GProg.toAdv, OracleAdv.run_ret,
        PMF.mem_support_pure_iff] at hx
      subst hx
      refine ⟨fun hc => (by simp [wgHooks] at hc), fun c hc => ?_⟩
      simp only [wgHooks, Option.some.injEq] at hc
      subst hc
      exact ⟨hs, fun kf => linkG_poll hI.poll_copy⟩
    | corrupt pid =>
      intro s₀ t g' hI x hx s hs
      by_cases hp : pendG s₀.st pid = true
      · simp only [runAct, wgProt, wgAdv, hp, ite_true, GProg.bind, GProg.toAdv,
          OracleAdv.run_ret, PMF.mem_support_pure_iff] at hx
        subst hx
        refine ⟨fun _ => hI, fun c hc => ?_⟩
        simp [wgHooks, hp] at hc
      · have hp' : pendG s₀.st pid = false := by simpa using hp
        have hP : ∀ y ∈ (runAct I wgSpec.keyNames (wgProt (Sc := Sc) (VK := VK) (SK := SK)
            (Sig := Sig) Tp a0 pskOf) Al k s₀ (.inr (.corrupt pid)) g').support,
            y.1.1 = { s₀ with st := corruptStep s₀.st pid } := by
          intro y hy
          refine GProg.run_support_allRet Al _
            (fun p : WGSt W A Sec × (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) =>
              p.1 = { s₀ with st := corruptStep s₀.st pid })
            ((wgAdv Tp a0 pskOf true s₀ (.corrupt pid)).bind fun p => .ret (p.1, .inr p.2)) ?_
            g' y hy
          refine GProg.allRet_bind _ _ ?_
          simp only [wgAdv, hp', Bool.false_eq_true, ite_false]
          rcases s₀.lt pid with _ | l
          · exact rfl
          · intro r
            rcases r with ⟨_, c⟩
            cases c <;> first | rfl | (rename_i a; rcases a with _ | o <;> rfl)
        have hx1 := hP x hx
        refine ⟨fun hc => (by simp [wgHooks, hp'] at hc), fun c hc => ?_⟩
        simp only [wgHooks, hp', Bool.false_eq_true, ite_false, Option.some.injEq] at hc
        subst hc
        refine ⟨hs, fun kf => ?_⟩
        rw [hx1]
        exact linkG_corrupt hI pid hp'
    | recv1 sid pid E S c₁ c₂ => simp [wgHooks] at ha
    | recv2 sid pid E c => simp [wgHooks] at ha

omit [Fintype Sec] [Nonempty Sec] in
/-- **`QuietObX` with `GRel := TRT`** at every adversary event of WireGuard that delivers no
key. -/
theorem wg_quietObT (hG : I.G = wgSpec.graph) (a : WGEv W Sec)
    (ha : (wgHooks (A := A) (Sc := Sc)).deliverAt a = none) :
    QuietObX I wgSpec.keyNames (wgProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf)
      Al wgHooks imp k WGEq (TRT I wgSpec.keyNames) (WGInv imp) a where
  base := wg_quietOb Tp a0 pskOf I Al imp k hG a ha
  keyL := by
    intro s g x hx z
    have hP := GProg.run_support_allRet Al _
      (fun p : WGSt W A Sec × (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) => p.1.st.recs = s.st.recs) _
      (GProg.allRet_bind _ _ (allRet_wgAdv_recs Tp a0 pskOf s a ha)) g x hx
    show FAKE.keyOf x.1.1.st z = FAKE.keyOf s.st z
    unfold FAKE.keyOf
    rw [hP]
  keyF := by
    intro s₀ s₁ c hc t kf z
    cases a with
    | idle => simp [wgHooks] at hc
    | poll =>
      simp only [wgHooks, Option.some.injEq] at hc
      subst hc
      simp only [fStepF, advStepF, FAKE.keyOf]
      unfold pollStep
      split <;> rfl
    | pub pid => simp [wgHooks] at hc
    | corrupt pid =>
      by_cases hp : pendG s₀.st pid = true
      · simp [wgHooks, hp] at hc
      · have hp' : pendG s₀.st pid = false := by simpa using hp
        simp only [wgHooks, hp', Bool.false_eq_true, ite_false, Option.some.injEq] at hc
        subst hc
        rfl
    | corruptPsk i j v => simp [wgHooks] at hc
    | send1 sid pid => simp [wgHooks] at hc
    | recv1 sid pid E S c₁ c₂ => simp [wgHooks] at ha
    | recv2 sid pid E c => simp [wgHooks] at ha

omit [Fintype Sec] [Nonempty Sec] in
/-- **`HonObX` with `GRel := TRT`** at every honest event of WireGuard: `newSession` adds the
session on every side; `getKey` answers the left key, which is the key of the functionality by
`KeyEq`. -/
theorem wg_honObT (h : HEv) :
    HonObX I wgSpec.keyNames (wgProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf)
      Al wgHooks k WGEq (TRT I wgSpec.keyNames) (WGInv imp) h := by
  cases h with
  | newSession sid pid peer role =>
    exact
      { run := by
          intro s s' g g' hs hg
          simp only [runAct, wgProt, wgHon, GProg.toAdv, OracleAdv.run_ret]
          exact Couples_pure ⟨⟨by rw [eraseSt_addSession, eraseSt_addSession, hs.st], hs.lt,
            hs.eph, hs.gen, hs.ini, hs.sent1, hs.sent2, hs.done, hs.pskIx, hs.pskBad, hs.nPsk⟩,
            hg⟩
        ansL := by
          intro s g t hK x hx
          simp only [runAct, wgProt, wgHon, GProg.toAdv, OracleAdv.run_ret,
            PMF.mem_support_pure_iff] at hx
          subst hx
          refine ⟨rfl, fun z => ?_⟩
          show FAKE.keyOf (addSession s.st (sid, pid) peer role) z =
            FAKE.keyOf (addSession t (sid, pid) peer role) z
          rw [keyOf_addSession_self, keyOf_addSession_self]
          exact hK z
        inv := by
          intro s₀ t g' hI x hx
          simp only [runAct, wgProt, wgHon, GProg.toAdv, OracleAdv.run_ret,
            PMF.mem_support_pure_iff] at hx
          subst hx
          exact linkG_addSession hI _ _ _ }
  | getKey sid pid =>
    exact
      { run := by
          intro s s' g g' hs hg
          simp only [runAct, wgProt, wgHon, GProg.toAdv, OracleAdv.run_ret]
          exact Couples_pure ⟨hs, hg⟩
        ansL := by
          intro s g t hK x hx
          simp only [runAct, wgProt, wgHon, GProg.toAdv, OracleAdv.run_ret,
            PMF.mem_support_pure_iff] at hx
          subst hx
          exact ⟨congrArg (fun o => (Sum.inl (HOut.key o) : HOut (Sec × Sec) ⊕ IKOut Sc W Sec))
            (hK (sid, pid)), hK⟩
        inv := by
          intro s₀ t g' hI x hx
          simp only [runAct, wgProt, wgHon, GProg.toAdv, OracleAdv.run_ret,
            PMF.mem_support_pure_iff] at hx
          subst hx
          exact hI }

/-- **The square of WireGuard from its completing events**: for `KRelX` (with `WGEq`, `TRT` and
the link `WGInv`), the distance between WireGuard over the split copy and the flagged simulated
world is at most a bound on the flag, for every bad event at which the completing events `recv1`
and `recv2` are coupled. -/
theorem wg_gap_le_of_recv {α : Type} (hG : I.G = wgSpec.graph)
    (bad : SimSt I wgSpec.keyNames (σ := WGSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec) →
      HEv ⊕ WGEv W Sec → (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) ×
        (SimSt I wgSpec.keyNames (σ := WGSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec)) →
          Prop)
    [∀ s d x, Decidable (bad s d x)]
    (hd : ∀ a x, (wgHooks (A := A) (Sc := Sc)).deliverAt a = some x →
      CoupleAtG (KRelX I wgSpec.keyNames wgHooks k WGEq (TRT I wgSpec.keyNames) (WGInv imp))
        (ostOverG (wgProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf) Al
          (gksSplit I wgSpec.keyNames) true k)
        (simOrcG I wgSpec.keyNames (wgProt Tp a0 pskOf) Al wgHooks imp) bad (.inr a))
    (B : OracleAdv (HEv ⊕ WGEv W Sec) (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) α)
    (s₁ : WGSt W A Sec × (gksSplit I wgSpec.keyNames).State)
    (s₂ : SimSt I wgSpec.keyNames (σ := WGSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec))
    (h0 : KRelX I wgSpec.keyNames wgHooks k WGEq (TRT I wgSpec.keyNames) (WGInv imp) s₁ s₂)
    (Ev : Set α) (ε : ENNReal)
    (hflag : (OracleAdv.run (OracleAdv.flagWhen bad
      (simOrcG I wgSpec.keyNames (wgProt Tp a0 pskOf) Al wgHooks imp)) B (s₂, false)).toOuterMeasure
        {y | y.2.2 = true} ≤ ε) :
    absDiff ((OracleAdv.run (ostOverG (wgProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0
        pskOf) Al (gksSplit I wgSpec.keyNames) true k) B s₁).toOuterMeasure {x | x.1 ∈ Ev})
      ((OracleAdv.run (OracleAdv.flagWhen bad
        (simOrcG I wgSpec.keyNames (wgProt Tp a0 pskOf) Al wgHooks imp)) B
          (s₂, false)).toOuterMeasure {x | x.1 ∈ Ev}) ≤ ε :=
  gap_le_of_obligationsX I wgSpec.keyNames (wgProt Tp a0 pskOf) Al wgHooks imp k WGEq
    (TRT I wgSpec.keyNames) (WGInv imp) bad
    (fun a ha => wg_quietObT Tp a0 pskOf I Al imp k hG a ha)
    (fun h => wg_honObT Tp a0 pskOf I Al imp k h) hd B s₁ s₂ h0 Ev ε hflag

end ObT

end CatCrypt.Crypto.AKE.KSGen
