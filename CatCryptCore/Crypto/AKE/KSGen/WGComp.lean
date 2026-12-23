/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.KSGen.WGRecv
public import CatCryptCore.Crypto.AKE.KSGen.CoupleJ

/-!
# WireGuard: the completing events that complete nothing

As for Noise IK (`NoiseIKComp.lean`): at `recv1` and `recv2` the step of a session either changes
no record and no completion data, or sets the key of the session `x`, whose record had none
(`WGFrame`, `allRet_wgAdv_frame`). When the copy of the simulator does not complete `x`, the left
run does not complete it either, the functionality is not called, and the keys and the link are
kept (`wg_keyFacts_noComp`). The two pointwise facts of `coupleAtG_delivX` thus reduce to the
outcomes at which the copy completes `x` (`wg_gap_le_of_compFactsJ`, for the relation `KRelX ∧ J`
of `CoupleJ.lean`).

## Main results

* `allRet_wgAdv_frame` — the frame of the steps at `recv1`, `recv2`.
* `wgFrame_of_inr` — a step that the delivery decision forwards changes no record.
* `wg_keyFacts_noComp` — **the key facts at an outcome that completes nothing.**
* `wg_hdJ`, `wg_gap_le_of_compFactsJ` — the obligation at the completing events and the bound of
  the gap from the key facts at the outcomes at which the copy completes the session.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.KSGen

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.TLS.KeySchedule (IH)
open CatCrypt.XDijkstra (Couples Couples_pure Couples_bind Couples_same Couples_mono_rel)

/-! ## The frame of the completing events -/

section Frame

variable {Sc W A Hs Sec Tr VK SK Sig : Type} [DecidableEq W] [DecidableEq Sec]

omit [DecidableEq W] [DecidableEq Sec] in
theorem recs_wgSetKey_self {s : WGSt W A Sec} {x : Inst} {r : Rec (Sec × Sec)}
    (hr : s.st.recs x = some r) (kk : Sec × Sec) (d : W × W) :
    (wgSetKey s x kk d).st.recs x = some { r with key := some kk } := by
  simp [wgSetKey, hr, setRec]

omit [DecidableEq W] [DecidableEq Sec] in
theorem done_wgSetKey_self (s : WGSt W A Sec) (x : Inst) (kk : Sec × Sec) (d : W × W) :
    (wgSetKey s x kk d).done x = some d := by
  simp [wgSetKey]

variable (Tp : IKTr W Tr) (a0 : A) (pskOf : SK → Sec)

/-- **The frame of the steps of WireGuard at `recv1`, `recv2`.** -/
theorem allRet_wgAdv_frame (s : WGSt W A Sec) (a : WGEv W Sec) (x : Inst)
    (hdel : (wgHooks (A := A) (Sc := Sc)).deliverAt a = some x) :
    GProg.AllRet (fun p : WGSt W A Sec × (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) => WGFrame s x p.1)
      ((wgProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf).step true s
        (.inr a)) := by
  refine GProg.allRet_bind _ _ ?_
  cases a with
  | idle => simp [wgHooks] at hdel
  | poll => simp [wgHooks] at hdel
  | pub _ => simp [wgHooks] at hdel
  | corrupt _ => simp [wgHooks] at hdel
  | corruptPsk _ _ _ => simp [wgHooks] at hdel
  | send1 _ _ => simp [wgHooks] at hdel
  | recv1 sid pid E S c₁ c₂ =>
    simp only [wgHooks, Option.some.injEq] at hdel
    subst hdel
    exact GProg.allRet_mono (fun p h => h) _
      (allRet_wgRecv1_frame Tp a0 pskOf true s _ E S c₁ c₂)
  | recv2 sid pid E c =>
    simp only [wgHooks, Option.some.injEq] at hdel
    subst hdel
    exact GProg.allRet_mono (fun p h => h) _ (allRet_wgRecv2_frame Tp a0 pskOf true s _ E c)

omit [DecidableEq Sec] in
/-- **A step that the delivery decision forwards changes no record and no completion data.** -/
theorem wgFrame_of_inr {s₀ s₁ : WGSt W A Sec} {x : Inst} {o : IKOut Sc W Sec}
    (hF : WGFrame s₀ x s₁)
    (h : ∀ g, (deliverG WGSt.st WGSt.done s₀ s₁ x o).2 ≠ .inl g) :
    s₁.st = s₀.st ∧ s₁.done = s₀.done := by
  rcases hF with h1 | ⟨r, kk, d, s', hr, hk, hs', rfl⟩
  · exact h1
  · exfalso
    have hr' : s'.st.recs x = some r := by rw [hs']; exact hr
    have e1 : FAKE.keyOf (wgSetKey s' x kk d).st x = some kk := by
      simp [FAKE.keyOf, recs_wgSetKey_self hr']
    refine h (.inr (if Exposed s₀.st x r then .newKey x.1 x.2 kk
      else if ((wgSetKey s' x kk d).done (x.1, r.peer)).all (· = d) then .newKey x.1 x.2 kk
      else .newKeyUnlinked x.1 x.2 kk)) ?_
    unfold deliverG
    rw [hr, e1, done_wgSetKey_self]
    simp [hk]

end Frame

/-! ## The key facts at an outcome that completes nothing -/

section NoComp

variable {Sc W A Hs Sec Tr VK SK Sig : Type} [DecidableEq W] [DecidableEq Sec] (Tp : IKTr W Tr)
  (a0 : A) (pskOf : SK → Sec) [DecidableEq A] [DecidableEq Hs] [Fintype Sec] [Nonempty Sec]
  (I : KDInst WGName HLab (IH W) (Unit ⊕ ℕ) (W ⊕ Option Sc) W A Hs Sec) (Al : GAlg Tr VK SK Sig Sec)
  (imp : Rec (Sec × Sec) → Bool)

omit [DecidableEq A] [DecidableEq Hs] [Fintype Sec] [Nonempty Sec] in
/-- The frame along a run of the step at a completing event, against every oracle. -/
theorem run_wgFrame {S : Type} (O : S → HQ WGName HLab (IH W) (Unit ⊕ ℕ) W A Hs Sec →
      PMF (HA WGName (IH W) (W ⊕ Option Sc) A Hs Sec × S)) (a : WGEv W Sec) (x : Inst)
    (hdel : (wgHooks (A := A) (Sc := Sc)).deliverAt a = some x) (s : WGSt W A Sec) (g : S) :
    ∀ r ∈ (OracleAdv.run O
      (((wgProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf).step true s
        (.inr a)).toAdv Al) g).support, WGFrame s x r.1.1 :=
  fun r hr => GProg.run_support_allRet Al O _ _ (allRet_wgAdv_frame Tp a0 pskOf s a x hdel) g r hr

omit [Fintype Sec] [Nonempty Sec] in
/-- **The key facts at an outcome that completes nothing.** At a completing event of the session
`x`, for related outcomes `r` (left) and `q` (copy) of the runs from `KRelX`-related states, if the
delivery decision forwards the output of the copy, then the functionality is unchanged, the keys
of the left state are those of the functionality and the copy keeps the link. -/
theorem wg_keyFacts_noComp {S : Type}
    (O : S → HQ WGName HLab (IH W) (Unit ⊕ ℕ) W A Hs Sec →
      PMF (HA WGName (IH W) (W ⊕ Option Sc) A Hs Sec × S))
    (O' : (gksSplit I wgSpec.keyNames).State → HQ WGName HLab (IH W) (Unit ⊕ ℕ) W A Hs Sec →
      PMF (HA WGName (IH W) (W ⊕ Option Sc) A Hs Sec × (gksSplit I wgSpec.keyNames).State))
    (a : WGEv W Sec) (x : Inst) (hdel : (wgHooks (A := A) (Sc := Sc)).deliverAt a = some x)
    (st : WGSt W A Sec × (gksSplit I wgSpec.keyNames).State)
    (y : SimSt I wgSpec.keyNames (σ := WGSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec))
    (hR : KRelX I wgSpec.keyNames wgHooks () WGEq (TRT I wgSpec.keyNames) (WGInv imp) st y)
    (g : S) (g' : (gksSplit I wgSpec.keyNames).State)
    (r : (WGSt W A Sec × (HOut (Sec × Sec) ⊕ IKOut Sc W Sec)) × S)
    (q : (WGSt W A Sec × (HOut (Sec × Sec) ⊕ IKOut Sc W Sec)) ×
      (gksSplit I wgSpec.keyNames).State)
    (hr : r ∈ (OracleAdv.run O
      (((wgProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf).step true
        st.1 (.inr a)).toAdv Al) g).support)
    (hq : q ∈ (OracleAdv.run O'
      (((wgProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf).step true
        y.1.1 (.inr a)).toAdv Al) g').support)
    (hrq : WGEq r.1.1 q.1.1) (kf : Sec × Sec)
    (hn : ∀ e, (deliverG WGSt.st WGSt.done y.1.1 q.1.1 x
      (advOut (wgHooks (A := A) (Sc := Sc)).ack q.1.2)).2 ≠ .inl e) :
    (delivNextG I wgSpec.keyNames wgHooks imp kf y x q).2.2 = y.2 ∧
      KeyEq (wgHooks (A := A) (Sc := Sc)) r.1.1 y.2 ∧ WGInv imp q.1.1 y.2 := by
  have hqF : WGFrame y.1.1 x q.1.1 := run_wgFrame Tp a0 pskOf Al O' a x hdel y.1.1 g' q hq
  obtain ⟨hq1, hq2⟩ := wgFrame_of_inr hqF hn
  refine ⟨?_, ?_, ?_⟩
  · unfold delivNextG simNextG
    split
    · rename_i e he
      exact absurd he (hn e)
    · rfl
  · rcases run_wgFrame Tp a0 pskOf Al O a x hdel st.1 g r hr with
      h1 | ⟨r0, kk, d, s', h0, hk, hs', he⟩
    · intro z
      show keyOf r.1.1.st z = keyOf y.2 z
      rw [h1.1]
      exact hR.key z
    · exfalso
      have hr0 : s'.st.recs x = some r0 := by rw [hs']; exact h0
      have e1 := eraseSt_recs hrq.st x
      have e2 := eraseSt_recs hR.base.seq.st x
      rw [he, recs_wgSetKey_self hr0, hq1] at e1
      rw [h0, ← e1] at e2
      simp [eraseRec, hk] at e2
  · unfold WGInv
    rw [hq1, hq2]
    exact hR.base.inv

variable (k : (gksSplit I wgSpec.keyNames).Key)

/-- **The obligation of WireGuard at `recv1`, `recv2` for `KRelX ∧ J`**, from the key facts at
the outcomes at which the copy completes the session (`hExpC`, `hFreshC`) and the preservation of
`J` at the outcomes at which it completes nothing (`hJn`). -/
theorem wg_hdJ (hu : I.u = PMF.uniformFintype Sec) (hG : I.G = wgSpec.graph)
    (J : WGSt W A Sec × (gksSplit I wgSpec.keyNames).State →
      SimSt I wgSpec.keyNames (σ := WGSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec) → Prop)
    (bad : SimSt I wgSpec.keyNames (σ := WGSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec) →
      HEv ⊕ WGEv W Sec → (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) ×
        (SimSt I wgSpec.keyNames (σ := WGSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec)) →
          Prop)
    [∀ s d x, Decidable (bad s d x)] (a : WGEv W Sec) (x : Inst)
    (hdel : (wgHooks (A := A) (Sc := Sc)).deliverAt a = some x)
    (hJn : ∀ st y, KRelX I wgSpec.keyNames wgHooks k WGEq (TRT I wgSpec.keyNames) (WGInv imp)
        st y → J st y → ∀ (p p' : WGName → Option Sec) kf r q,
        r ∈ (OracleAdv.run (ovTop I wgSpec.keyNames p)
          (((wgProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf).step
            true st.1 (.inr a)).toAdv Al) st.2).support →
        q ∈ (OracleAdv.run (ovTop I wgSpec.keyNames p')
          (((wgProt Tp a0 pskOf).step true y.1.1 (.inr a)).toAdv Al) y.1.2.1.2).support →
        WGEq r.1.1 q.1.1 → r.1.2 = q.1.2 → TRT I wgSpec.keyNames r.2 q.2 →
        (∀ e, (deliverG WGSt.st WGSt.done y.1.1 q.1.1 x
          (advOut (wgHooks (A := A) (Sc := Sc)).ack q.1.2)).2 ≠ .inl e) →
        J (r.1.1, r.2) (delivNextG I wgSpec.keyNames wgHooks imp kf y x q).2)
    (hExpC : ∀ st y, KRelX I wgSpec.keyNames wgHooks k WGEq (TRT I wgSpec.keyNames) (WGInv imp)
        st y → J st y →
      (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w kf r q,
        r ∈ (OracleAdv.run (ovTop I wgSpec.keyNames (wgPOf w))
          (((wgProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf).step
            true st.1 (.inr a)).toAdv Al) st.2).support →
        q ∈ (OracleAdv.run (ovTop I wgSpec.keyNames (wgPOf w))
          (((wgProt Tp a0 pskOf).step true y.1.1 (.inr a)).toAdv Al) y.1.2.1.2).support →
        WGEq r.1.1 q.1.1 → r.1.2 = q.1.2 → TRT I wgSpec.keyNames r.2 q.2 →
        (∃ e, (deliverG WGSt.st WGSt.done y.1.1 q.1.1 x
          (advOut (wgHooks (A := A) (Sc := Sc)).ack q.1.2)).2 = .inl e) →
        bad y (.inr a) (delivNextG I wgSpec.keyNames wgHooks imp kf y x q) ∨
          (KeyEq (wgHooks (A := A) (Sc := Sc)) r.1.1
              (delivNextG I wgSpec.keyNames wgHooks imp kf y x q).2.2 ∧
            WGInv imp q.1.1 (delivNextG I wgSpec.keyNames wgHooks imp kf y x q).2.2 ∧
            J (r.1.1, r.2) (delivNextG I wgSpec.keyNames wgHooks imp kf y x q).2))
    (hFreshC : ∀ st y, KRelX I wgSpec.keyNames wgHooks k WGEq (TRT I wgSpec.keyNames) (WGInv imp)
        st y → J st y →
      ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r q,
        r ∈ (OracleAdv.run (ovTop I wgSpec.keyNames (wgPOf w))
          (((wgProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf).step
            true st.1 (.inr a)).toAdv Al) st.2).support →
        q ∈ (OracleAdv.run (ovTop I wgSpec.keyNames (fun _ => none))
          (((wgProt Tp a0 pskOf).step true y.1.1 (.inr a)).toAdv Al) y.1.2.1.2).support →
        WGEq r.1.1 q.1.1 → r.1.2 = q.1.2 → TRT I wgSpec.keyNames r.2 q.2 →
        (∃ e, (deliverG WGSt.st WGSt.done y.1.1 q.1.1 x
          (advOut (wgHooks (A := A) (Sc := Sc)).ack q.1.2)).2 = .inl e) →
        bad y (.inr a) (delivNextG I wgSpec.keyNames wgHooks imp w y x q) ∨
          (KeyEq (wgHooks (A := A) (Sc := Sc)) r.1.1
              (delivNextG I wgSpec.keyNames wgHooks imp w y x q).2.2 ∧
            WGInv imp q.1.1 (delivNextG I wgSpec.keyNames wgHooks imp w y x q).2.2 ∧
            J (r.1.1, r.2) (delivNextG I wgSpec.keyNames wgHooks imp w y x q).2)) :
    CoupleAtG (fun u v => KRelX I wgSpec.keyNames wgHooks k WGEq (TRT I wgSpec.keyNames)
        (WGInv imp) u v ∧ J u v)
      (ostOverG (wgProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf) Al
        (gksSplit I wgSpec.keyNames) true k)
      (simOrcG I wgSpec.keyNames (wgProt Tp a0 pskOf) Al wgHooks imp) bad (.inr a) := by
  obtain rfl : k = () := rfl
  have hP : ∀ s, ∀ m ∈ wgSpec.keyNames, UsesOnce (nuL m) false
      (((wgProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf).step true s
        (.inr a)).toAdv Al) := by
    intro s
    cases a with
    | idle => simp [wgHooks] at hdel
    | poll => simp [wgHooks] at hdel
    | pub _ => simp [wgHooks] at hdel
    | corrupt _ => simp [wgHooks] at hdel
    | corruptPsk _ _ _ => simp [wgHooks] at hdel
    | send1 _ _ => simp [wgHooks] at hdel
    | recv1 sid pid E S c₁ c₂ => exact usesOnce_wgStep_recv1 Al Tp a0 pskOf s sid pid E S c₁ c₂
    | recv2 sid pid E c => exact usesOnce_wgStep_recv2 Al Tp a0 pskOf s sid pid E c
  have noC : ∀ st y, KRelX I wgSpec.keyNames wgHooks () WGEq (TRT I wgSpec.keyNames)
      (WGInv imp) st y → J st y → ∀ (p p' : WGName → Option Sec) kf r q,
      r ∈ (OracleAdv.run (ovTop I wgSpec.keyNames p)
        (((wgProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf).step true
          st.1 (.inr a)).toAdv Al) st.2).support →
      q ∈ (OracleAdv.run (ovTop I wgSpec.keyNames p')
        (((wgProt Tp a0 pskOf).step true y.1.1 (.inr a)).toAdv Al) y.1.2.1.2).support →
      WGEq r.1.1 q.1.1 → r.1.2 = q.1.2 → TRT I wgSpec.keyNames r.2 q.2 →
      ¬ (∃ e, (deliverG WGSt.st WGSt.done y.1.1 q.1.1 x
        (advOut (wgHooks (A := A) (Sc := Sc)).ack q.1.2)).2 = .inl e) →
      KeyEq (wgHooks (A := A) (Sc := Sc)) r.1.1
          (delivNextG I wgSpec.keyNames wgHooks imp kf y x q).2.2 ∧
        WGInv imp q.1.1 (delivNextG I wgSpec.keyNames wgHooks imp kf y x q).2.2 ∧
        J (r.1.1, r.2) (delivNextG I wgSpec.keyNames wgHooks imp kf y x q).2 := by
    intro st y hR hJ p p' kf r q hr hq h1 h2 h3 hc
    have hn : ∀ e, (deliverG WGSt.st WGSt.done y.1.1 q.1.1 x
        (advOut (wgHooks (A := A) (Sc := Sc)).ack q.1.2)).2 ≠ .inl e := fun e he => hc ⟨e, he⟩
    obtain ⟨e1, e2, e3⟩ := wg_keyFacts_noComp Tp a0 pskOf I Al imp _ _ a x hdel st y hR st.2
      y.1.2.1.2 r q hr hq h1 kf hn
    refine ⟨?_, ?_, hJn st y hR hJ p p' kf r q hr hq h1 h2 h3 hn⟩
    · rw [e1]; exact e2
    · rw [e1]; exact e3
  refine coupleAtG_delivXJ I wgSpec.keyNames (wgProt Tp a0 pskOf) Al wgHooks imp
    (KSSpec.keyNames_nodup wgSpec_wf) (fun m hm => hG ▸ KSSpec.derived_of_key wgSpec_wf hm)
    wgPOf (by rw [hu]; exact wg_pOf_uniform) wgPOf_off () WGEq (WGInv imp) J bad a x hdel hP
    (fun p p' hp hp' s s' g g' hs hg =>
      wg_run_relT Tp a0 pskOf I Al hG p p' hp hp' a s s' g g' hs hg)
    (fun p s g => wg_adv_outO Tp a0 pskOf Al _ a s g) ?_ ?_
  · intro st y hR hJ hx w kf r q hr hq h1 h2 h3
    by_cases hc : ∃ e, (deliverG WGSt.st WGSt.done y.1.1 q.1.1 x
        (advOut (wgHooks (A := A) (Sc := Sc)).ack q.1.2)).2 = .inl e
    · exact hExpC st y hR hJ hx w kf r q hr hq h1 h2 h3 hc
    · exact Or.inr (noC st y hR hJ _ _ kf r q hr hq h1 h2 h3 hc)
  · intro st y hR hJ hx w r q hr hq h1 h2 h3
    by_cases hc : ∃ e, (deliverG WGSt.st WGSt.done y.1.1 q.1.1 x
        (advOut (wgHooks (A := A) (Sc := Sc)).ack q.1.2)).2 = .inl e
    · exact hFreshC st y hR hJ hx w r q hr hq h1 h2 h3 hc
    · exact Or.inr (noC st y hR hJ _ _ w r q hr hq h1 h2 h3 hc)

/-- **The gap of WireGuard from the key facts at the completing outcomes.** For the relation
`KRelX ∧ J`, the distance between WireGuard over the split copy and the flagged simulated world
is at most any bound `ε` on the flag, when `J` is kept at the events that complete nothing
(`hJq`, `hJh`, `hJn`) and, at the outcomes of `recv1`, `recv2` at which the copy completes the
session, the flag is set or the keys agree and the link and `J` hold after the step (`hExpC` for
an exposed session, `hFreshC` otherwise). -/
theorem wg_gap_le_of_compFactsJ {α : Type} (hu : I.u = PMF.uniformFintype Sec)
    (hG : I.G = wgSpec.graph)
    (J : WGSt W A Sec × (gksSplit I wgSpec.keyNames).State →
      SimSt I wgSpec.keyNames (σ := WGSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec) → Prop)
    (bad : SimSt I wgSpec.keyNames (σ := WGSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec) →
      HEv ⊕ WGEv W Sec → (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) ×
        (SimSt I wgSpec.keyNames (σ := WGSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec)) →
          Prop)
    [∀ s d x, Decidable (bad s d x)]
    (hJq : ∀ a, (wgHooks (A := A) (Sc := Sc)).deliverAt a = none → ∀ s₁ s₂,
      KRelX I wgSpec.keyNames wgHooks k WGEq (TRT I wgSpec.keyNames) (WGInv imp) s₁ s₂ →
      J s₁ s₂ → ∀ x ∈ (ostOverG (wgProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig)
          Tp a0 pskOf) Al (gksSplit I wgSpec.keyNames) true k s₁ (.inr a)).support,
        ∀ z ∈ (simOrcG I wgSpec.keyNames (wgProt Tp a0 pskOf) Al wgHooks imp s₂
            (.inr a)).support,
          ¬ bad s₂ (.inr a) z → x.1 = z.1 →
          KRelX I wgSpec.keyNames wgHooks k WGEq (TRT I wgSpec.keyNames) (WGInv imp) x.2 z.2 →
            J x.2 z.2)
    (hJh : ∀ h s₁ s₂,
      KRelX I wgSpec.keyNames wgHooks k WGEq (TRT I wgSpec.keyNames) (WGInv imp) s₁ s₂ →
      J s₁ s₂ → ∀ x ∈ (ostOverG (wgProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig)
          Tp a0 pskOf) Al (gksSplit I wgSpec.keyNames) true k s₁ (.inl h)).support,
        ∀ z ∈ (simOrcG I wgSpec.keyNames (wgProt Tp a0 pskOf) Al wgHooks imp s₂
            (.inl h)).support,
          ¬ bad s₂ (.inl h) z → x.1 = z.1 →
          KRelX I wgSpec.keyNames wgHooks k WGEq (TRT I wgSpec.keyNames) (WGInv imp) x.2 z.2 →
            J x.2 z.2)
    (hJn : ∀ a x, (wgHooks (A := A) (Sc := Sc)).deliverAt a = some x → ∀ st y,
      KRelX I wgSpec.keyNames wgHooks k WGEq (TRT I wgSpec.keyNames) (WGInv imp) st y →
      J st y → ∀ (p p' : WGName → Option Sec) kf r q,
        r ∈ (OracleAdv.run (ovTop I wgSpec.keyNames p)
          (((wgProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf).step
            true st.1 (.inr a)).toAdv Al) st.2).support →
        q ∈ (OracleAdv.run (ovTop I wgSpec.keyNames p')
          (((wgProt Tp a0 pskOf).step true y.1.1 (.inr a)).toAdv Al) y.1.2.1.2).support →
        WGEq r.1.1 q.1.1 → r.1.2 = q.1.2 → TRT I wgSpec.keyNames r.2 q.2 →
        (∀ e, (deliverG WGSt.st WGSt.done y.1.1 q.1.1 x
          (advOut (wgHooks (A := A) (Sc := Sc)).ack q.1.2)).2 ≠ .inl e) →
        J (r.1.1, r.2) (delivNextG I wgSpec.keyNames wgHooks imp kf y x q).2)
    (hExpC : ∀ a x, (wgHooks (A := A) (Sc := Sc)).deliverAt a = some x → ∀ st y,
      KRelX I wgSpec.keyNames wgHooks k WGEq (TRT I wgSpec.keyNames) (WGInv imp) st y →
      J st y → (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w kf r q,
        r ∈ (OracleAdv.run (ovTop I wgSpec.keyNames (wgPOf w))
          (((wgProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf).step
            true st.1 (.inr a)).toAdv Al) st.2).support →
        q ∈ (OracleAdv.run (ovTop I wgSpec.keyNames (wgPOf w))
          (((wgProt Tp a0 pskOf).step true y.1.1 (.inr a)).toAdv Al) y.1.2.1.2).support →
        WGEq r.1.1 q.1.1 → r.1.2 = q.1.2 → TRT I wgSpec.keyNames r.2 q.2 →
        (∃ e, (deliverG WGSt.st WGSt.done y.1.1 q.1.1 x
          (advOut (wgHooks (A := A) (Sc := Sc)).ack q.1.2)).2 = .inl e) →
        bad y (.inr a) (delivNextG I wgSpec.keyNames wgHooks imp kf y x q) ∨
          (KeyEq (wgHooks (A := A) (Sc := Sc)) r.1.1
              (delivNextG I wgSpec.keyNames wgHooks imp kf y x q).2.2 ∧
            WGInv imp q.1.1 (delivNextG I wgSpec.keyNames wgHooks imp kf y x q).2.2 ∧
            J (r.1.1, r.2) (delivNextG I wgSpec.keyNames wgHooks imp kf y x q).2))
    (hFreshC : ∀ a x, (wgHooks (A := A) (Sc := Sc)).deliverAt a = some x → ∀ st y,
      KRelX I wgSpec.keyNames wgHooks k WGEq (TRT I wgSpec.keyNames) (WGInv imp) st y →
      J st y → ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r q,
        r ∈ (OracleAdv.run (ovTop I wgSpec.keyNames (wgPOf w))
          (((wgProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf).step
            true st.1 (.inr a)).toAdv Al) st.2).support →
        q ∈ (OracleAdv.run (ovTop I wgSpec.keyNames (fun _ => none))
          (((wgProt Tp a0 pskOf).step true y.1.1 (.inr a)).toAdv Al) y.1.2.1.2).support →
        WGEq r.1.1 q.1.1 → r.1.2 = q.1.2 → TRT I wgSpec.keyNames r.2 q.2 →
        (∃ e, (deliverG WGSt.st WGSt.done y.1.1 q.1.1 x
          (advOut (wgHooks (A := A) (Sc := Sc)).ack q.1.2)).2 = .inl e) →
        bad y (.inr a) (delivNextG I wgSpec.keyNames wgHooks imp w y x q) ∨
          (KeyEq (wgHooks (A := A) (Sc := Sc)) r.1.1
              (delivNextG I wgSpec.keyNames wgHooks imp w y x q).2.2 ∧
            WGInv imp q.1.1 (delivNextG I wgSpec.keyNames wgHooks imp w y x q).2.2 ∧
            J (r.1.1, r.2) (delivNextG I wgSpec.keyNames wgHooks imp w y x q).2))
    (B : OracleAdv (HEv ⊕ WGEv W Sec) (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) α)
    (s₁ : WGSt W A Sec × (gksSplit I wgSpec.keyNames).State)
    (s₂ : SimSt I wgSpec.keyNames (σ := WGSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec))
    (h0 : KRelX I wgSpec.keyNames wgHooks k WGEq (TRT I wgSpec.keyNames) (WGInv imp) s₁ s₂ ∧
      J s₁ s₂) (Ev : Set α) (ε : ENNReal)
    (hflag : (OracleAdv.run (OracleAdv.flagWhen bad
      (simOrcG I wgSpec.keyNames (wgProt Tp a0 pskOf) Al wgHooks imp)) B (s₂, false)).toOuterMeasure
        {y | y.2.2 = true} ≤ ε) :
    absDiff ((OracleAdv.run (ostOverG (wgProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK)
        (Sig := Sig) Tp a0 pskOf) Al (gksSplit I wgSpec.keyNames) true k) B s₁).toOuterMeasure
          {x | x.1 ∈ Ev})
      ((OracleAdv.run (OracleAdv.flagWhen bad
        (simOrcG I wgSpec.keyNames (wgProt Tp a0 pskOf) Al wgHooks imp)) B
          (s₂, false)).toOuterMeasure {x | x.1 ∈ Ev}) ≤ ε :=
  gap_le_of_obligationsXJ I wgSpec.keyNames (wgProt Tp a0 pskOf) Al wgHooks imp k WGEq
    (TRT I wgSpec.keyNames) (WGInv imp) J bad
    (fun a ha => wg_quietObT Tp a0 pskOf I Al imp k hG a ha)
    (fun h => wg_honObT Tp a0 pskOf I Al imp k h) hJq hJh
    (fun a x hdel => wg_hdJ Tp a0 pskOf I Al imp k hu hG J bad a x hdel (hJn a x hdel)
      (hExpC a x hdel) (hFreshC a x hdel)) B s₁ s₂ h0 Ev ε hflag

end NoComp

end CatCrypt.Crypto.AKE.KSGen
