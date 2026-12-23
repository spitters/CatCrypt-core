/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.KSGen.WGObl

/-!
# WireGuard: the completing events

The obligation of WireGuard at its completing events `recv1`, `recv2` from the two pointwise
facts of `coupleAtG_delivX` (`hExp`: the session is exposed, both runs against the copy patched
with the same transport-key values; `hFresh`: it is not, the left run patched with the key of the
functionality), as for Noise IK (`ik_hdT`): the use-once premises (`usesOnce_wgStep_recv1/2`),
the encoding of the session key (`wg_pOf_uniform`) and the coupling of the runs (`wg_run_relT`)
are discharged. The square of WireGuard from the two facts.

## Main results

* `wg_hdT` — the obligation at `recv1` and `recv2` from `hExp` and `hFresh`.
* `wg_gap_le_of_keyFacts` — **the square of WireGuard from the two key facts** at its completing
  events: the distance of WireGuard over the split copy and the flagged simulated world is at
  most the flag bound.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.KSGen

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.TLS.KeySchedule (IH)
open CatCrypt.XDijkstra (Couples Couples_pure Couples_bind Couples_same Couples_mono_rel)

section Recv

variable {Sc W A Hs Sec Tr VK SK Sig : Type} [DecidableEq W] [DecidableEq Sec] (Tp : IKTr W Tr)
  (a0 : A) (pskOf : SK → Sec) [DecidableEq A] [DecidableEq Hs] [Fintype Sec] [Nonempty Sec]
  (I : KDInst WGName HLab (IH W) (Unit ⊕ ℕ) (W ⊕ Option Sc) W A Hs Sec) (Al : GAlg Tr VK SK Sig Sec)
  (imp : Rec (Sec × Sec) → Bool) (k : (gksSplit I wgSpec.keyNames).Key)

omit [DecidableEq A] [DecidableEq Hs] [Fintype Sec] [Nonempty Sec] in
/-- Every adversary step answers on the adversary port, against every oracle. -/
theorem wg_adv_outO {S : Type} (O : S → HQ WGName HLab (IH W) (Unit ⊕ ℕ) W A Hs Sec →
      PMF (HA WGName (IH W) (W ⊕ Option Sc) A Hs Sec × S)) (a : WGEv W Sec)
    (s' : WGSt W A Sec) (g' : S) :
    ∀ x ∈ (OracleAdv.run O
      (((wgProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf).step true s'
        (.inr a)).toAdv Al) g').support, ∃ o, x.1.2 = .inr o := by
  intro x hx
  exact GProg.run_support_allRet Al _
    (fun p : WGSt W A Sec × (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) => ∃ o, p.2 = .inr o)
    ((wgAdv Tp a0 pskOf true s' a).bind fun p => .ret (p.1, .inr p.2))
    (GProg.allRet_bind _ _ (GProg.allRet_of_forall (fun p => ⟨p.2, rfl⟩) _)) g' x hx

omit [DecidableEq W] [DecidableEq Sec] [DecidableEq A] [DecidableEq Hs] [Fintype Sec]
  [Nonempty Sec] in
theorem wgPOf_off (w : Sec × Sec) (m : WGName) (hm : m ∉ wgSpec.keyNames) : wgPOf w m = none := by
  cases m <;> simp_all [wgPOf, wgSpec_keyNames]

/-- **The obligation at `recv1` and `recv2` from the two pointwise facts** of
`coupleAtG_delivX`. -/
theorem wg_hdT (hu : I.u = PMF.uniformFintype Sec) (hG : I.G = wgSpec.graph)
    (bad : SimSt I wgSpec.keyNames (σ := WGSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec) →
      HEv ⊕ WGEv W Sec → (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) ×
        (SimSt I wgSpec.keyNames (σ := WGSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec)) →
          Prop)
    [∀ s d x, Decidable (bad s d x)] (a : WGEv W Sec) (x : Inst)
    (hdel : (wgHooks (A := A) (Sc := Sc)).deliverAt a = some x)
    (hExp : ∀ st y, KRelX I wgSpec.keyNames wgHooks k WGEq (TRT I wgSpec.keyNames) (WGInv imp)
        st y →
      (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w kf r q,
        r ∈ (OracleAdv.run (ovTop I wgSpec.keyNames (wgPOf w))
          (((wgProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf).step true st.1
            (.inr a)).toAdv Al) st.2).support →
        q ∈ (OracleAdv.run (ovTop I wgSpec.keyNames (wgPOf w))
          (((wgProt Tp a0 pskOf).step true y.1.1 (.inr a)).toAdv Al) y.1.2.1.2).support →
        WGEq r.1.1 q.1.1 → r.1.2 = q.1.2 → TRT I wgSpec.keyNames r.2 q.2 →
        bad y (.inr a) (delivNextG I wgSpec.keyNames wgHooks imp kf y x q) ∨
          (KeyEq (wgHooks (A := A) (Sc := Sc)) r.1.1
              (delivNextG I wgSpec.keyNames wgHooks imp kf y x q).2.2 ∧
            WGInv imp q.1.1 (delivNextG I wgSpec.keyNames wgHooks imp kf y x q).2.2))
    (hFresh : ∀ st y, KRelX I wgSpec.keyNames wgHooks k WGEq (TRT I wgSpec.keyNames) (WGInv imp)
        st y →
      ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r q,
        r ∈ (OracleAdv.run (ovTop I wgSpec.keyNames (wgPOf w))
          (((wgProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf).step true st.1
            (.inr a)).toAdv Al) st.2).support →
        q ∈ (OracleAdv.run (ovTop I wgSpec.keyNames (fun _ => none))
          (((wgProt Tp a0 pskOf).step true y.1.1 (.inr a)).toAdv Al) y.1.2.1.2).support →
        WGEq r.1.1 q.1.1 → r.1.2 = q.1.2 → TRT I wgSpec.keyNames r.2 q.2 →
        bad y (.inr a) (delivNextG I wgSpec.keyNames wgHooks imp w y x q) ∨
          (KeyEq (wgHooks (A := A) (Sc := Sc)) r.1.1
              (delivNextG I wgSpec.keyNames wgHooks imp w y x q).2.2 ∧
            WGInv imp q.1.1 (delivNextG I wgSpec.keyNames wgHooks imp w y x q).2.2)) :
    CoupleAtG (KRelX I wgSpec.keyNames wgHooks k WGEq (TRT I wgSpec.keyNames) (WGInv imp))
      (ostOverG (wgProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf) Al
        (gksSplit I wgSpec.keyNames) true k)
      (simOrcG I wgSpec.keyNames (wgProt Tp a0 pskOf) Al wgHooks imp) bad (.inr a) := by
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
  refine coupleAtG_delivX I wgSpec.keyNames (wgProt Tp a0 pskOf) Al wgHooks imp
    (KSSpec.keyNames_nodup wgSpec_wf) (fun m hm => hG ▸ KSSpec.derived_of_key wgSpec_wf hm)
    wgPOf (by rw [hu]; exact wg_pOf_uniform) wgPOf_off k WGEq (WGInv imp) bad a x hdel hP
    (fun p p' hp hp' s s' g g' hs hg =>
      wg_run_relT Tp a0 pskOf I Al hG p p' hp hp' a s s' g g' hs hg)
    (fun p s g => wg_adv_outO Tp a0 pskOf Al _ a s g) hExp hFresh

/-- **The square of WireGuard from the two key facts** at its completing events: for `KRelX`
(with `WGEq`, `TRT` and the link `WGInv`), the distance between WireGuard over the split copy and
the flagged simulated world is at most a bound on the flag, for every bad event at which the two
pointwise facts `hExp`, `hFresh` of `coupleAtG_delivX` hold at `recv1` and `recv2`. -/
theorem wg_gap_le_of_keyFacts {α : Type} (hu : I.u = PMF.uniformFintype Sec)
    (hG : I.G = wgSpec.graph)
    (bad : SimSt I wgSpec.keyNames (σ := WGSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec) →
      HEv ⊕ WGEv W Sec → (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) ×
        (SimSt I wgSpec.keyNames (σ := WGSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec)) →
          Prop)
    [∀ s d x, Decidable (bad s d x)]
    (hExp : ∀ a x, (wgHooks (A := A) (Sc := Sc)).deliverAt a = some x →
      ∀ st y, KRelX I wgSpec.keyNames wgHooks k WGEq (TRT I wgSpec.keyNames) (WGInv imp) st y →
      (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w kf r q,
        r ∈ (OracleAdv.run (ovTop I wgSpec.keyNames (wgPOf w))
          (((wgProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf).step true st.1
            (.inr a)).toAdv Al) st.2).support →
        q ∈ (OracleAdv.run (ovTop I wgSpec.keyNames (wgPOf w))
          (((wgProt Tp a0 pskOf).step true y.1.1 (.inr a)).toAdv Al) y.1.2.1.2).support →
        WGEq r.1.1 q.1.1 → r.1.2 = q.1.2 → TRT I wgSpec.keyNames r.2 q.2 →
        bad y (.inr a) (delivNextG I wgSpec.keyNames wgHooks imp kf y x q) ∨
          (KeyEq (wgHooks (A := A) (Sc := Sc)) r.1.1
              (delivNextG I wgSpec.keyNames wgHooks imp kf y x q).2.2 ∧
            WGInv imp q.1.1 (delivNextG I wgSpec.keyNames wgHooks imp kf y x q).2.2))
    (hFresh : ∀ a x, (wgHooks (A := A) (Sc := Sc)).deliverAt a = some x →
      ∀ st y, KRelX I wgSpec.keyNames wgHooks k WGEq (TRT I wgSpec.keyNames) (WGInv imp) st y →
      ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r q,
        r ∈ (OracleAdv.run (ovTop I wgSpec.keyNames (wgPOf w))
          (((wgProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 pskOf).step true st.1
            (.inr a)).toAdv Al) st.2).support →
        q ∈ (OracleAdv.run (ovTop I wgSpec.keyNames (fun _ => none))
          (((wgProt Tp a0 pskOf).step true y.1.1 (.inr a)).toAdv Al) y.1.2.1.2).support →
        WGEq r.1.1 q.1.1 → r.1.2 = q.1.2 → TRT I wgSpec.keyNames r.2 q.2 →
        bad y (.inr a) (delivNextG I wgSpec.keyNames wgHooks imp w y x q) ∨
          (KeyEq (wgHooks (A := A) (Sc := Sc)) r.1.1
              (delivNextG I wgSpec.keyNames wgHooks imp w y x q).2.2 ∧
            WGInv imp q.1.1 (delivNextG I wgSpec.keyNames wgHooks imp w y x q).2.2))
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
  wg_gap_le_of_recv Tp a0 pskOf I Al imp k hG bad
    (fun a x hdel => wg_hdT Tp a0 pskOf I Al imp k hu hG bad a x hdel (hExp a x hdel)
      (hFresh a x hdel)) B s₁ s₂ h0 Ev ε hflag

end Recv

end CatCrypt.Crypto.AKE.KSGen
