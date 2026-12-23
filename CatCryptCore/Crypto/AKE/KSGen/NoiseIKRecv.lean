/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.KSGen.DelivG
public import CatCryptCore.Crypto.AKE.KSGen.NoiseIKX
public import CatCryptCore.Crypto.AKE.KSGen.NoiseIKUse

/-!
# Noise IK: the completing events

The obligations of Noise IK for `KRelX` with the game states related by `TRT` (equal up to the
honest table values of the transport keys `T1`, `T2`) in place of equality, as the completing
events `recv1`, `recv2` need: there the left table values of the transport keys are the keys of
the functionality and the copy's are its own.

## Main results

* `relA_ikAdv` — **the adversary programs of Noise IK at every event** from states equal up to the
  key values are of the same shape up to answers equal except for the values of the transport keys
  (`GProg.RelA` for `AnsEqG`), with equal outputs and states equal up to the key values.
* `ik_run_relT` — their runs against two patched copies from `TRT`-related states.
* `ik_quietObT`, `ik_honObT` — `QuietObX` and `HonObX` with `GRel := TRT`.
* `ik_hdT` — **the obligation at `recv1` and `recv2`** from the two pointwise facts of
  `coupleAtG_delivX` (`hExp`, `hFresh`): the use-once premises, the encoding of the session key and
  the coupling of the runs are discharged.
* `ik_gap_le_of_keyFacts` — the distance of Noise IK over the split copy and the flagged simulated
  world is at most the flag bound, from the two pointwise facts at `recv1`, `recv2`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.KSGen

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.TLS.KeySchedule (IH)
open CatCrypt.XDijkstra (Couples Couples_pure Couples_bind Couples_same Couples_mono_rel)

/-! ## States with a new key -/

section SetKey

variable {W A Sec : Type}

/-- **A new key at the same session keeps the states equal up to the key values.** -/
theorem eraseSt_setRec_key {K : Type} {t t' : St K} (h : eraseSt t = eraseSt t') (x : Inst)
    {r r' : Rec K} (hr : eraseRec r = eraseRec r') (k k' : K) :
    eraseSt (setRec t x { r with key := some k }) = eraseSt (setRec t' x { r' with key := some k' })
    := by
  have h1 := congrArg St.recs h
  have h2 := congrArg St.corrupt h
  have h3 := congrArg St.notices h
  have h4 := congrArg St.cursor h
  simp only [eraseSt] at h1 h2 h3 h4
  simp only [eraseRec, Rec.mk.injEq] at hr
  obtain ⟨hp, hro, hs, -⟩ := hr
  simp only [eraseSt, setRec, h2, h3, h4, St.mk.injEq, and_true]
  funext z
  by_cases hz : z = x
  · subst hz
    simp [eraseRec, hp, hro, hs]
  · simp only [Function.update_of_ne hz]
    exact congrFun h1 z

theorem ikEq_ikSetKey {s s' : IKSt W A Sec} (h : IKEq s s') (x : Inst) (k k' : Sec × Sec)
    (d : W × W) : IKEq (ikSetKey s x k d) (ikSetKey s' x k' d) := by
  refine ⟨?_, h.lt, h.eph, h.gen, h.ini, h.sent1, h.sent2, by simp only [ikSetKey, h.done]⟩
  have hr := eraseSt_recs h.st x
  simp only [ikSetKey]
  rcases h1 : s.st.recs x with _ | r <;> rcases h2 : s'.st.recs x with _ | r' <;>
    rw [h1, h2] at hr <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq] at hr
  · exact h.st
  · exact eraseSt_setRec_key h.st x hr k k'

end SetKey

/-! ## The programs of Noise IK up to the values of the transport keys -/

section IKRelA

variable {Sc W A Hs Sec Tr VK SK Sig β β' : Type} [DecidableEq W] [DecidableEq Sec]
  {Rr : β → β' → Prop}

omit [DecidableEq W] [DecidableEq Sec] in
theorem relA_genProg {s s' : IKSt W A Sec} (hs : IKEq s s')
    {fail : IKProg Sc W A Hs Sec Tr VK SK Sig β} {fail' : IKProg Sc W A Hs Sec Tr VK SK Sig β'}
    {k : ℕ × W → IKSt W A Sec → IKProg Sc W A Hs Sec Tr VK SK Sig β}
    {k' : ℕ × W → IKSt W A Sec → IKProg Sc W A Hs Sec Tr VK SK Sig β'}
    (hf : GProg.RelA (AnsEqG ikSpec.keyNames) Rr fail fail')
    (hk : ∀ l s₁ s₁', IKEq s₁ s₁' → GProg.RelA (AnsEqG ikSpec.keyNames) Rr (k l s₁) (k' l s₁')) :
    GProg.RelA (AnsEqG ikSpec.keyNames) Rr (genProg s fail k) (genProg s' fail' k') := by
  refine ⟨rfl, fun r r' hr => ?_⟩
  obtain rfl := ansEqG_eq ikSpec.keyNames (by simp [isNsGet]) hr
  rcases r with ⟨_, c⟩
  rcases c with _ | _ | _ | (X | o) | _ | _ | _ | _ | _
  all_goals first
    | exact hf
    | exact hs.gen ▸ hk _ _ _ ⟨hs.st, hs.lt, hs.eph, by rw [hs.gen], hs.ini, hs.sent1, hs.sent2,
        hs.done⟩

omit [DecidableEq W] [DecidableEq Sec] in
theorem relA_ltProg {s s' : IKSt W A Sec} (hs : IKEq s s') (pid : PartyId)
    {fail : IKProg Sc W A Hs Sec Tr VK SK Sig β} {fail' : IKProg Sc W A Hs Sec Tr VK SK Sig β'}
    {k : ℕ × W → IKSt W A Sec → IKProg Sc W A Hs Sec Tr VK SK Sig β}
    {k' : ℕ × W → IKSt W A Sec → IKProg Sc W A Hs Sec Tr VK SK Sig β'}
    (hf : GProg.RelA (AnsEqG ikSpec.keyNames) Rr fail fail')
    (hk : ∀ l s₁ s₁', IKEq s₁ s₁' → GProg.RelA (AnsEqG ikSpec.keyNames) Rr (k l s₁) (k' l s₁')) :
    GProg.RelA (AnsEqG ikSpec.keyNames) Rr (ltProg s pid fail k) (ltProg s' pid fail' k') := by
  unfold ltProg
  rw [hs.lt]
  rcases s'.lt pid with _ | l
  · exact relA_genProg hs hf fun l s₁ s₁' h1 => hk l _ _
      ⟨h1.st, by rw [h1.lt], h1.eph, h1.gen, h1.ini, h1.sent1, h1.sent2, h1.done⟩
  · exact hk l s s' hs

omit [DecidableEq W] [DecidableEq Sec] in
theorem relA_mixP (a0 : A) (p ck c kn : IKName) (hs : GH IKName (IH W) A) (sh : IH W)
    {fail : IKProg Sc W A Hs Sec Tr VK SK Sig β} {fail' : IKProg Sc W A Hs Sec Tr VK SK Sig β'}
    {kk : GH IKName (IH W) A → GH IKName (IH W) A → IKProg Sc W A Hs Sec Tr VK SK Sig β}
    {kk' : GH IKName (IH W) A → GH IKName (IH W) A → IKProg Sc W A Hs Sec Tr VK SK Sig β'}
    (hf : GProg.RelA (AnsEqG ikSpec.keyNames) Rr fail fail')
    (hk : ∀ h₁ h₂, GProg.RelA (AnsEqG ikSpec.keyNames) Rr (kk h₁ h₂) (kk' h₁ h₂)) :
    GProg.RelA (AnsEqG ikSpec.keyNames) Rr (mixP a0 p ck c kn hs sh fail kk)
      (mixP a0 p ck c kn hs sh fail' kk') :=
  relA_stageProg _ _ _ _ _ hf fun _ outs => by
    rcases outs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    all_goals first | exact hf | exact hk _ _

omit [DecidableEq W] [DecidableEq Sec] in
/-- A tag under a key that is no transport key. -/
theorem relA_tagP (h : GH IKName (IH W) A) (n : IKName) (t : Tr) (hn : n ∉ ikSpec.keyNames)
    {fail : IKProg Sc W A Hs Sec Tr VK SK Sig β} {fail' : IKProg Sc W A Hs Sec Tr VK SK Sig β'}
    {k : Sec → IKProg Sc W A Hs Sec Tr VK SK Sig β} {k' : Sec → IKProg Sc W A Hs Sec Tr VK SK Sig β'}
    (hf : GProg.RelA (AnsEqG ikSpec.keyNames) Rr fail fail')
    (hk : ∀ v, GProg.RelA (AnsEqG ikSpec.keyNames) Rr (k v) (k' v)) :
    GProg.RelA (AnsEqG ikSpec.keyNames) Rr (tagP h n t fail k) (tagP h n t fail' k') :=
  relA_askKeyG _ _ hf fun v v' b hv => by
    obtain rfl := hv (by simpa [isNsGet] using hn)
    exact ⟨rfl, rfl, fun w => hk w⟩

omit [DecidableEq W] [DecidableEq Sec] in
theorem relA_askReveal (i : ℕ) {k : Option Sc → IKProg Sc W A Hs Sec Tr VK SK Sig β}
    {k' : Option Sc → IKProg Sc W A Hs Sec Tr VK SK Sig β'}
    (hk : ∀ o, GProg.RelA (AnsEqG ikSpec.keyNames) Rr (k o) (k' o)) :
    GProg.RelA (AnsEqG ikSpec.keyNames) Rr (askReveal i k) (askReveal i k') := by
  refine ⟨rfl, fun r r' hr => ?_⟩
  obtain rfl := ansEqG_eq ikSpec.keyNames (by simp [isNsGet]) hr
  rcases r with ⟨_, c⟩
  rcases c with _ | _ | _ | (X | o) | _ | _ | _ | _ | _
  all_goals exact hk _

omit [DecidableEq W] [DecidableEq Sec] in
/-- **`Split()`**: the continuations are related at every two values of the transport keys. -/
theorem relA_splitP (a0 : A) (hs : GH IKName (IH W) A)
    {fail : IKProg Sc W A Hs Sec Tr VK SK Sig β} {fail' : IKProg Sc W A Hs Sec Tr VK SK Sig β'}
    {k : Sec × Sec → IKProg Sc W A Hs Sec Tr VK SK Sig β}
    {k' : Sec × Sec → IKProg Sc W A Hs Sec Tr VK SK Sig β'}
    (hf : GProg.RelA (AnsEqG ikSpec.keyNames) Rr fail fail')
    (hk : ∀ v v', GProg.RelA (AnsEqG ikSpec.keyNames) Rr (k v) (k' v')) :
    GProg.RelA (AnsEqG ikSpec.keyNames) Rr (splitP a0 hs fail k) (splitP a0 hs fail' k') :=
  relA_stageProg _ _ _ _ _ hf fun _ outs => by
    rcases outs with _ | ⟨h₁, _ | ⟨h₂, _ | _⟩⟩
    all_goals first
      | exact hf
      | exact relA_askKeyG _ _ hf fun _ _ _ _ => relA_askKeyG _ _ hf fun _ _ _ _ => hk _ _

variable (Tp : IKTr W Tr) (a0 : A)

omit [DecidableEq W] [DecidableEq Sec] in
theorem relA_ikSend1 {s s' : IKSt W A Sec} (hs : IKEq s s') (x : Inst) :
    GProg.RelA (AnsEqG ikSpec.keyNames) IKR
      (ikSend1 (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 s x)
      (ikSend1 Tp a0 s' x) := by
  have hr := eraseSt_recs hs.st x
  have hF : GProg.RelA (AnsEqG ikSpec.keyNames) IKR
      (.ret (s, .msg1 none) : IKProg Sc W A Hs Sec Tr VK SK Sig (IKSt W A Sec × IKOut Sc W Sec))
      (.ret (s', .msg1 none)) := GProg.relA_ret ⟨rfl, hs⟩
  unfold ikSend1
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
    · refine relA_ltProg hs _ hF fun lr s₁ s₁' h1 => ?_
      refine relA_ltProg h1 _ hF fun li s₂ s₂' h2 => ?_
      refine relA_genProg h2 hF fun le s₃ s₃' h3 => ?_
      refine relA_mixP a0 _ _ _ _ _ _ hF fun hc₁ hk₁ => ?_
      refine relA_tagP _ _ _ (by simp [ikSpec_keyNames]) hF fun c₁ => ?_
      refine relA_mixP a0 _ _ _ _ _ _ hF fun hc₂ hk₂ => ?_
      refine relA_tagP _ _ _ (by simp [ikSpec_keyNames]) hF fun c₂ => ?_
      exact GProg.relA_ret ⟨rfl, ⟨h3.st, h3.lt, by rw [h3.eph], h3.gen, by rw [h3.ini],
        by rw [h3.sent1], h3.sent2, h3.done⟩⟩
    · exact hF

/-- **`recv1` from states equal up to the key values.** -/
theorem relA_ikRecv1 {s s' : IKSt W A Sec} (hs : IKEq s s') (filt : Bool) (x : Inst) (E S : W)
    (c₁ c₂ : Sec) :
    GProg.RelA (AnsEqG ikSpec.keyNames) IKR
      (ikRecv1 (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 filt s x E S c₁ c₂)
      (ikRecv1 Tp a0 filt s' x E S c₁ c₂) := by
  have hr := eraseSt_recs hs.st x
  have hF : GProg.RelA (AnsEqG ikSpec.keyNames) IKR
      (.ret (s, .msg2 none) : IKProg Sc W A Hs Sec Tr VK SK Sig (IKSt W A Sec × IKOut Sc W Sec))
      (.ret (s', .msg2 none)) := GProg.relA_ret ⟨rfl, hs⟩
  unfold ikRecv1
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
    · refine relA_ltProg hs _ hF fun lr s₁ s₁' h1 => ?_
      refine relA_ltProg h1 _ hF fun li s₂ s₂' h2 => ?_
      have hc : s₂.st.corrupt = s₂'.st.corrupt := by
        simpa [eraseSt] using congrArg St.corrupt h2.st
      rw [hc, h2.sent1, h2.gen]
      split_ifs
      · refine relA_mixP a0 _ _ _ _ _ _ hF fun hc₁ hk₁ => ?_
        refine relA_tagP _ _ _ (by simp [ikSpec_keyNames]) hF fun v₁ => ?_
        refine relA_mixP a0 _ _ _ _ _ _ hF fun hc₂ hk₂ => ?_
        refine relA_tagP _ _ _ (by simp [ikSpec_keyNames]) hF fun v₂ => ?_
        split_ifs
        · refine relA_genProg h2 hF fun le s₃ s₃' h3 => ?_
          refine relA_mixP a0 _ _ _ _ _ _ hF fun hc₃ _ => ?_
          refine relA_mixP a0 _ _ _ _ _ _ hF fun hc₄ hk₄ => ?_
          refine relA_tagP _ _ _ (by simp [ikSpec_keyNames]) hF fun c₄ => ?_
          refine relA_splitP a0 _ hF fun kv kv' => ?_
          refine GProg.relA_ret ⟨rfl, ikEq_ikSetKey ?_ x kv kv' _⟩
          exact ⟨h3.st, h3.lt, by rw [h3.eph], h3.gen, h3.ini, h3.sent1, by rw [h3.sent2], h3.done⟩
        · exact hF
      · exact hF
    · exact hF

/-- **`recv2` from states equal up to the key values.** -/
theorem relA_ikRecv2 {s s' : IKSt W A Sec} (hs : IKEq s s') (filt : Bool) (x : Inst) (E : W)
    (c : Sec) :
    GProg.RelA (AnsEqG ikSpec.keyNames) IKR
      (ikRecv2 (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 filt s x E c)
      (ikRecv2 Tp a0 filt s' x E c) := by
  have hr := eraseSt_recs hs.st x
  have hc : s.st.corrupt = s'.st.corrupt := by simpa [eraseSt] using congrArg St.corrupt hs.st
  have hF : GProg.RelA (AnsEqG ikSpec.keyNames) IKR
      (.ret (s, .ack) : IKProg Sc W A Hs Sec Tr VK SK Sig (IKSt W A Sec × IKOut Sc W Sec))
      (.ret (s', .ack)) := GProg.relA_ret ⟨rfl, hs⟩
  unfold ikRecv2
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
    · refine relA_mixP a0 _ _ _ _ _ _ hF fun hc₃ _ => ?_
      refine relA_mixP a0 _ _ _ _ _ _ hF fun hc₄ hk₄ => ?_
      refine relA_tagP _ _ _ (by simp [ikSpec_keyNames]) hF fun v => ?_
      split_ifs
      · exact relA_splitP a0 _ hF fun kv kv' => GProg.relA_ret ⟨rfl, ikEq_ikSetKey hs x kv kv' _⟩
      · exact hF
    · exact hF

/-- **The adversary programs of Noise IK at every event** from states equal up to the key values
are of the same shape up to the values of the transport keys. -/
theorem relA_ikAdv {s s' : IKSt W A Sec} (hs : IKEq s s') (a : IKEv W Sec) :
    GProg.RelA (AnsEqG ikSpec.keyNames) IKR
      (ikAdv (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 true s a)
      (ikAdv Tp a0 true s' a) := by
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
      ⟨h1, hs.lt, hs.eph, hs.gen, hs.ini, hs.sent1, hs.sent2, hs.done⟩⟩
  | pub pid =>
    dsimp only [ikAdv]
    refine relA_ltProg hs pid ?_ fun _ _ _ h1 => ?_
    · exact GProg.relA_ret ⟨rfl, hs⟩
    · exact GProg.relA_ret ⟨rfl, h1⟩
  | corrupt pid =>
    have hC : IKEq { s with st := corruptStep s.st pid, lt := s'.lt }
        { s' with st := corruptStep s'.st pid } :=
      ⟨by rw [eraseSt_corruptStep, eraseSt_corruptStep, hs.st], rfl, hs.eph, hs.gen, hs.ini,
        hs.sent1, hs.sent2, hs.done⟩
    dsimp only [ikAdv]
    rw [pendG_of_ikEq hs, hs.lt]
    split_ifs
    · exact GProg.relA_ret ⟨rfl, hs⟩
    · rcases s'.lt pid with _ | l
      · exact GProg.relA_ret ⟨rfl, hC⟩
      · exact relA_askReveal _ fun _ => GProg.relA_ret ⟨rfl, hC⟩
  | send1 sid pid => exact relA_ikSend1 Tp a0 hs _
  | recv1 sid pid E S c₁ c₂ => exact relA_ikRecv1 Tp a0 hs true _ E S c₁ c₂
  | recv2 sid pid E c => exact relA_ikRecv2 Tp a0 hs true _ E c

end IKRelA

/-! ## The obligations with the game states related by `TRT` -/

section ObT

variable {Sc W A Hs Sec Tr VK SK Sig : Type} [DecidableEq W] [DecidableEq Sec] (Tp : IKTr W Tr)
  (a0 : A) [DecidableEq A] [DecidableEq Hs] [Fintype Sec] [Nonempty Sec]
  (I : KDInst IKName HLab (IH W) (Unit ⊕ ℕ) (W ⊕ Option Sc) W A Hs Sec) (Al : GAlg Tr VK SK Sig Sec)
  (imp : Rec (Sec × Sec) → Bool) (k : (gksSplit I ikSpec.keyNames).Key)

/-- **The runs of an adversary step of Noise IK against two patched copies** from states equal
up to the key values and `TRT`-related game states: equal outputs, states equal up to the key
values, `TRT`-related game states. -/
theorem ik_run_relT (hG : I.G = ikSpec.graph) (p p' : IKName → Option Sec)
    (hp : ∀ m, m ∉ ikSpec.keyNames → p m = none) (hp' : ∀ m, m ∉ ikSpec.keyNames → p' m = none)
    (a : IKEv W Sec) (s s' : IKSt W A Sec) (g g' : (gksSplit I ikSpec.keyNames).State)
    (hs : IKEq s s') (hg : TRT I ikSpec.keyNames g g') :
    Couples (OracleAdv.run (ovTop I ikSpec.keyNames p)
        (((ikProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0).step true s
          (.inr a)).toAdv Al) g)
      (OracleAdv.run (ovTop I ikSpec.keyNames p')
        (((ikProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0).step true s'
          (.inr a)).toAdv Al) g')
      (fun r q => r.1.2 = q.1.2 ∧ IKEq r.1.1 q.1.1 ∧ TRT I ikSpec.keyNames r.2 q.2) := by
  have hleaf : ∀ n m, I.G.keyName n = some m → m ∉ ikSpec.keyNames :=
    fun n m h => ikSpec_wf.key_leaf n m (hG ▸ h)
  refine Couples_mono_rel (fun x y h => ⟨h.1.1, h.1.2, h.2⟩)
    (GProg.run_couples_relA Al (ovTop I ikSpec.keyNames p) (ovTop I ikSpec.keyNames p')
      (AnsEqG ikSpec.keyNames) (TRT I ikSpec.keyNames)
      (fun g g' q hg => ovTop_rel I ikSpec.keyNames hleaf p p' hp hp' g g' q hg)
      (fun p p' : IKSt W A Sec × (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) =>
        p.2 = p'.2 ∧ IKEq p.1 p'.1) _ _ ?_ g g' hg)
  exact GProg.relA_bind _ _ _ _ (relA_ikAdv Tp a0 hs a) fun p p' (h : IKR p p') =>
    GProg.relA_ret ⟨congrArg Sum.inr h.1, h.2⟩

/-- Every adversary step answers on the adversary port, against every oracle. -/
theorem ik_adv_outO {S : Type} (O : S → HQ IKName HLab (IH W) (Unit ⊕ ℕ) W A Hs Sec →
      PMF (HA IKName (IH W) (W ⊕ Option Sc) A Hs Sec × S)) (a : IKEv W Sec)
    (s' : IKSt W A Sec) (g' : S) :
    ∀ x ∈ (OracleAdv.run O
      (((ikProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0).step true s'
        (.inr a)).toAdv Al) g').support, ∃ o, x.1.2 = .inr o := by
  intro x hx
  exact GProg.run_support_allRet Al _
    (fun p : IKSt W A Sec × (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) => ∃ o, p.2 = .inr o)
    ((ikAdv Tp a0 true s' a).bind fun p => .ret (p.1, .inr p.2))
    (GProg.allRet_bind _ _ (GProg.allRet_of_forall (fun p => ⟨p.2, rfl⟩) _)) g' x hx

/-- **`QuietObX` with `GRel := TRT`** at every adversary event of Noise IK that delivers no key. -/
theorem ik_quietObT (hG : I.G = ikSpec.graph) (a : IKEv W Sec)
    (ha : (ikHooks (A := A) (Sc := Sc)).deliverAt a = none) :
    QuietObX I ikSpec.keyNames (ikProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0) Al
      ikHooks imp k IKEq (TRT I ikSpec.keyNames) (IKInv imp) a where
  base :=
    { run := by
        intro s s' g g' hs hg
        obtain rfl : k = () := rfl
        simp only [runAct]
        rw [← ovTop_none]
        exact ik_run_relT Tp a0 I Al hG _ _ (fun _ _ => rfl) (fun _ _ => rfl) a s s' g g' hs hg
      adv := (ik_quietObX Tp a0 I Al imp k a ha).base.adv
      inv := (ik_quietObX Tp a0 I Al imp k a ha).base.inv }
  keyL := (ik_quietObX Tp a0 I Al imp k a ha).keyL
  keyF := (ik_quietObX Tp a0 I Al imp k a ha).keyF

/-- **`HonObX` with `GRel := TRT`** at every honest event of Noise IK. -/
theorem ik_honObT (h : HEv) :
    HonObX I ikSpec.keyNames (ikProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0) Al
      ikHooks k IKEq (TRT I ikSpec.keyNames) (IKInv imp) h where
  run := by
    intro s s' g g' hs hg
    cases h with
    | newSession sid pid peer role =>
      simp only [runAct, ikProt, ikHon, GProg.toAdv, OracleAdv.run_ret]
      exact Couples_pure ⟨⟨by rw [eraseSt_addSession, eraseSt_addSession, hs.st], hs.lt,
        hs.eph, hs.gen, hs.ini, hs.sent1, hs.sent2, hs.done⟩, hg⟩
    | getKey sid pid =>
      simp only [runAct, ikProt, ikHon, GProg.toAdv, OracleAdv.run_ret]
      exact Couples_pure ⟨hs, hg⟩
  ansL := (ik_honObX Tp a0 I Al imp k h).ansL
  inv := (ik_honObX Tp a0 I Al imp k h).inv

theorem ikPOf_off (w : Sec × Sec) (m : IKName) (hm : m ∉ ikSpec.keyNames) : ikPOf w m = none := by
  cases m <;> simp_all [ikPOf, ikSpec_keyNames, Function.update_apply]

/-- **The obligation at `recv1` and `recv2` from the two pointwise facts** of
`coupleAtG_delivX`: the use-once premises (`usesOnce_ikStep_recv1/2`), the encoding of the session
key (`ik_pOf_uniform`) and the coupling of the runs (`ik_run_relT`) are discharged. -/
theorem ik_hdT (hu : I.u = PMF.uniformFintype Sec) (hG : I.G = ikSpec.graph)
    (bad : SimSt I ikSpec.keyNames (σ := IKSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec) →
      HEv ⊕ IKEv W Sec → (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) ×
        (SimSt I ikSpec.keyNames (σ := IKSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec)) →
          Prop)
    [∀ s d x, Decidable (bad s d x)] (a : IKEv W Sec) (x : Inst)
    (hdel : (ikHooks (A := A) (Sc := Sc)).deliverAt a = some x)
    (hExp : ∀ st y, KRelX I ikSpec.keyNames ikHooks k IKEq (TRT I ikSpec.keyNames) (IKInv imp)
        st y →
      (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w kf r q,
        r ∈ (OracleAdv.run (ovTop I ikSpec.keyNames (ikPOf w))
          (((ikProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0).step true st.1
            (.inr a)).toAdv Al) st.2).support →
        q ∈ (OracleAdv.run (ovTop I ikSpec.keyNames (ikPOf w))
          (((ikProt Tp a0).step true y.1.1 (.inr a)).toAdv Al) y.1.2.1.2).support →
        IKEq r.1.1 q.1.1 → r.1.2 = q.1.2 → TRT I ikSpec.keyNames r.2 q.2 →
        bad y (.inr a) (delivNextG I ikSpec.keyNames ikHooks imp kf y x q) ∨
          (KeyEq (ikHooks (A := A) (Sc := Sc)) r.1.1 (delivNextG I ikSpec.keyNames ikHooks imp kf y x q).2.2 ∧
            IKInv imp q.1.1 (delivNextG I ikSpec.keyNames ikHooks imp kf y x q).2.2))
    (hFresh : ∀ st y, KRelX I ikSpec.keyNames ikHooks k IKEq (TRT I ikSpec.keyNames) (IKInv imp)
        st y →
      ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r q,
        r ∈ (OracleAdv.run (ovTop I ikSpec.keyNames (ikPOf w))
          (((ikProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0).step true st.1
            (.inr a)).toAdv Al) st.2).support →
        q ∈ (OracleAdv.run (ovTop I ikSpec.keyNames (fun _ => none))
          (((ikProt Tp a0).step true y.1.1 (.inr a)).toAdv Al) y.1.2.1.2).support →
        IKEq r.1.1 q.1.1 → r.1.2 = q.1.2 → TRT I ikSpec.keyNames r.2 q.2 →
        bad y (.inr a) (delivNextG I ikSpec.keyNames ikHooks imp w y x q) ∨
          (KeyEq (ikHooks (A := A) (Sc := Sc)) r.1.1 (delivNextG I ikSpec.keyNames ikHooks imp w y x q).2.2 ∧
            IKInv imp q.1.1 (delivNextG I ikSpec.keyNames ikHooks imp w y x q).2.2)) :
    CoupleAtG (KRelX I ikSpec.keyNames ikHooks k IKEq (TRT I ikSpec.keyNames) (IKInv imp))
      (ostOverG (ikProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0) Al
        (gksSplit I ikSpec.keyNames) true k)
      (simOrcG I ikSpec.keyNames (ikProt Tp a0) Al ikHooks imp) bad (.inr a) := by
  have hP : ∀ s, ∀ m ∈ ikSpec.keyNames, UsesOnce (nuL m) false
      (((ikProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0).step true s
        (.inr a)).toAdv Al) := by
    intro s
    cases a with
    | idle => simp [ikHooks] at hdel
    | poll => simp [ikHooks] at hdel
    | pub _ => simp [ikHooks] at hdel
    | corrupt _ => simp [ikHooks] at hdel
    | send1 _ _ => simp [ikHooks] at hdel
    | recv1 sid pid E S c₁ c₂ => exact usesOnce_ikStep_recv1 Al Tp a0 s sid pid E S c₁ c₂
    | recv2 sid pid E c => exact usesOnce_ikStep_recv2 Al Tp a0 s sid pid E c
  refine coupleAtG_delivX I ikSpec.keyNames (ikProt Tp a0) Al ikHooks imp
    (KSSpec.keyNames_nodup ikSpec_wf) (fun m hm => hG ▸ KSSpec.derived_of_key ikSpec_wf hm)
    ikPOf (by rw [hu]; exact ik_pOf_uniform) ikPOf_off k IKEq (IKInv imp) bad a x hdel hP
    (fun p p' hp hp' s s' g g' hs hg => ik_run_relT Tp a0 I Al hG p p' hp hp' a s s' g g' hs hg)
    (fun p s g => ik_adv_outO Tp a0 Al _ a s g) hExp hFresh

end ObT

end CatCrypt.Crypto.AKE.KSGen
