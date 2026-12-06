/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PKINIT.SquareCtxtLorH3Exp

/-!
# PKINIT: the KDC draw and the client openings

The coupling of `kdcRecv` in the mode `draw` at an uncorrupted KDC party, and the couplings of
the client openings of a reply, in the modes `find` and `read`.

## Main results

* `lorSim_kdc_drawHid_coupled`
* `cliFind_open_coupled`
* `cliRead_open_coupled`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.PKINIT

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.GameLang.Lib (CtxtQ)
open CatCrypt.Crypto.HPKE.BaseCCA (OTAEAD otctxtAdvantage)
open CatCrypt.Crypto.AKE.TLSSquareGDH (Coupled coupled_indep absDiff_le_of_coupled coupled_pure
  coupled_same coupled_bind coupled_map)
open scoped ENNReal

namespace H3

variable {S W N Tm M VK SK Sig Sec Ct : Type} [Fintype S] [Nonempty S] [Fintype N]
  [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] [DecidableEq Ct] [Inhabited Sec] [Inhabited N]
  (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

/-- `kdcRecv` in the mode `draw` at an uncorrupted KDC party (hidden). -/
theorem lorSim_kdc_drawHid_coupled (q : ℕ)
    (s₁ : LorSt A) (s₂ : LorSimSt A) (sid : SessionId) (pid : PartyId) (t : Tm) (n1 n2 : N)
    (X : W) (σ : Sig) (hI : LorSimRel A s₁ s₂) (hlt : s₂.1.1.1.ro.2.2 < q)
    (hm : slotMode (Ct := Ct) s₂.1.1.1 (.kdcRecv sid pid t n1 n2 X σ) = .draw)
    (hk : s₂.1.1.1.st.corrupt pid = false) :
    Coupled ((linkSlotLor A q).oracle () s₁ (.inr (.kdcRecv sid pid t n1 n2 X σ)))
      ((linkSlotSimLor A q).oracle () s₂ (.inr (.kdcRecv sid pid t n1 n2 X σ)))
      fun z₁ z₂ => z₁.1 = z₂.1 ∧ LorSimRel A z₁.2 z₂.2 := by
  rw [linkSlotLor_oracle, linkSlotSimLor_oracle]
  have hm₁ : slotMode (Ct := Ct) s₁.1 (.kdcRecv sid pid t n1 n2 X σ) = .draw := by
    rw [slotMode_congr (congrArg PRStT.skel hI.er)]
    exact hm
  obtain ⟨r₂, hr₂, hp₂⟩ : ∃ r, s₂.1.1.1.st.recs (sid, pid) = some r ∧
      s₂.1.1.1.st.corrupt r.peer = false := by
    rcases hr : s₂.1.1.1.st.recs (sid, pid) with _ | r
    · simp [slotMode, hr] at hm
    · refine ⟨r, rfl, ?_⟩
      simp only [slotMode, hr] at hm
      split_ifs at hm with hc
      simpa using hc
  obtain ⟨r₁, hr₁, hmk⟩ : ∃ r₁, s₁.1.st.recs (sid, pid) = some r₁ ∧
      Rec.mapKey (fun _ => (default : Sec)) r₁ = Rec.mapKey (fun _ => default) r₂ := by
    have h := recs_of_eraseK hI.er (sid, pid)
    rw [hr₂] at h
    rcases h1 : s₁.1.st.recs (sid, pid) with _ | r₁
    · simp [h1] at h
    · exact ⟨r₁, rfl, by simpa [h1] using h⟩
  have hro : r₁.role = r₂.role := by
    have h' := congrArg (fun r => r.role) hmk
    simpa [Rec.mapKey] using h'
  have hke : r₁.key.isNone = r₂.key.isNone := by
    have h' := congrArg (fun r => r.key.isNone) hmk
    simpa [Rec.mapKey] using h'
  have hak := akNone_of_eraseK hI.er (sid, pid)
  simp only [pkinitSlotProt, pkinitSlotSimProt, linkAdv, simCoreL, hm, hm₁, lkdcRecv, hr₂,
    hr₁, hro, hke, hak]
  by_cases hc : r₂.role = Role.responder ∧ r₂.key.isNone = true ∧
      (s₂.1.1.1.ak (sid, pid)).isNone = true
  · have hr : r₁ = r₂ := by
      have h' := congrArg Rec.key hmk
      cases r₁; cases r₂
      simp_all [Rec.mapKey]
    subst hr
    rw [ite_eq_left hc, ite_eq_left hc]
    have hC : s₁.1.ltC = s₂.1.1.1.ltC := by
      have h := congrArg PRStT.ltC hI.er
      exact h
    have hca : s₁.1.cache = s₂.1.1.1.cache := by
      have h := congrArg PRStT.cache hI.er
      exact h
    have hco : s₁.1.st.corrupt = s₂.1.1.1.st.corrupt := congrArg (fun v => v.st.corrupt) hI.er
    have hlC : s₁.1.logC = s₂.1.1.1.logC := by
      have h := congrArg PRStT.logC hI.er
      exact h
    have hK : s₁.1.ltK = s₂.1.1.1.ltK := by
      have h := congrArg PRStT.ltK hI.er
      exact h
    simp only [OracleAdv.bind, OracleAdv.run_rand, PMF.map_bind]
    refine coupled_bind (kdcCheck_coupled A true s₁.1 s₂.1.1.1 hC hca hco hlC (sid, pid) r₁ r₁
      rfl t n1 n2 X σ) fun c₁ c₂ hcc => ?_
    obtain ⟨hcb, l, hc₁, hc₂⟩ := hcc
    refine coupled_bind (ltKAt_coupled A c₁.2 c₂.2 (by rw [hc₁, hc₂]; exact hK) pid)
      fun z₁ z₂ hz => ?_
    obtain ⟨hzz, hz₁, hz₂⟩ := hz
    rw [← hcb]
    cases hb : c₁.1
    · have hna : newAK s₂.1.1.1 z₂.2 (sid, pid) = none := by
        rw [hz₂, hc₂]
        simp only [newAK]
        split <;> simp_all [Option.isNone_iff_eq_none]
      simp only [Bool.false_eq_true, ↓reduceIte, OracleAdv.bind, OracleAdv.run_ret,
        OracleAdv.run_rand, completeL_of_newAK _ _ _ _ hna, liftPDec, OracleGameUpToBad.driveP,
        PMF.pure_bind, PMF.pure_map]
      refine coupled_pure ⟨rfl, ?_⟩
      have her : eraseK z₁.2 = eraseK z₂.2 := by
        have e := hI.er
        rw [hz₁, hc₁, hz₂, hc₂]
        simp only [eraseK, PRStT.mk.injEq] at e ⊢
        grind
      obtain ⟨⟨⟨u₂, o₂⟩, F⟩, w₂⟩ := s₂
      obtain rfl : o₂ = none := hI.op
      exact hI.frame A (by simp [hz₁, hc₁]) (by simp [hz₂, hc₂]) her
    · simp only [↓reduceIte]
      have hna : s₂.1.1.1.ak (sid, pid) = z₂.2.ak (sid, pid) := by rw [hz₂, hc₂]
      simp only [completeL_congr hna]
      have her : eraseK z₁.2 = eraseK z₂.2 := by
        have e := hI.er
        rw [hz₁, hc₁, hz₂, hc₂]
        simp only [eraseK, PRStT.mk.injEq] at e ⊢
        grind
      have hst := hI.sfresh _ _ hr₁
      obtain ⟨⟨⟨u₂, o₂⟩, F⟩, w₂⟩ := s₂
      obtain rfl : o₂ = none := hI.op
      have hI' := hI.frame A (by simp [hz₁, hc₁]) (by simp [hz₂, hc₂]) her
      dsimp only at *
      exact drawHid_answer_coupled A q z₁.2 z₂.2 s₁.2 w₂ F sid pid r₁ t n1 n2 X σ z₁.1 hI'
        (by rw [hz₂, hc₂]; exact hlt) (by rw [hz₁]; simp) (by rw [hz₂, hzz]; simp)
        (by rw [hz₂, hc₂]; exact hr₂) hc.1 (by simpa using hc.2.1)
        (by rw [hz₂, hc₂]; simpa using hc.2.2) (by rw [hz₂, hc₂]; exact hp₂)
        (by rw [hz₂, hc₂]; exact hk) hst
  · rw [ite_eq_right hc, ite_eq_right hc]
    simp only [OracleAdv.bind, OracleAdv.run_ret, completeL_self, OracleAdv.run_rand,
      liftPDec, OracleGameUpToBad.driveP, PMF.pure_bind, PMF.pure_map]
    refine coupled_pure ⟨rfl, ?_⟩
    obtain ⟨⟨⟨u₂, o₂⟩, F⟩, w₂⟩ := s₂
    obtain rfl : o₂ = none := hI.op
    exact hI

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] [DecidableEq Ct]
  [Inhabited Sec] [Inhabited N] in
/-- A key found by `List.lookup` is paired with it in the list. -/
theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α}
    {b : β} (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    obtain ⟨x₁, x₂⟩ := x
    simp only [List.lookup] at h
    split at h <;> grind

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq Tm] in
/-- The opening of a hidden client session in the mode `find`: the slot of its input is read in
the slot world and in the copy alike; an accepted opening completes the session with the key of
its partner KDC session. -/
theorem cliFind_open_coupled (hmode : A.mode = .rfc8636) (hinj : ReqInj A) (q : ℕ)
    (v₁ v₂ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)) (w₁ w₂ : SealTab N Sec Ct × LorSess A)
    (F : St Sec) (sid : SessionId) (pid : PartyId) (r : Rec Sec) (xs : S) (n1 n2 : N) (rq : M)
    (ct : Ct) (i : KInp W M) (rp : M) (Z : W)
    (hI : LorSimRel A (v₁, w₁) (((v₂, none), F), w₂))
    (hr : v₂.st.recs (sid, pid) = some r) (hrole : r.role = .initiator) (hkey : r.key = none)
    (hc : v₂.cli (sid, pid) = some (xs, n1, n2, rq)) (hk : v₂.st.corrupt pid = false)
    (hp : v₂.st.corrupt r.peer = false) (hi : i = kdfIn A pid r.peer rq rp Z) :
    Coupled
      ((linkDerive .find v₂.ro i).bind fun h => PMF.map (fun x => (x.1.2, x.1.1, x.2))
        (OracleAdv.run (sealO A q) (((linkOpen A h.1 ct).bind fun o =>
          OracleAdv.ret (lcliOut v₁ (sid, pid) h.2 n1 r.peer o)).bind fun p =>
            OracleAdv.ret (p.2, Sum.inr p.1)) w₁))
      ((linkDerive .find v₂.ro i).bind fun h => PMF.map (fun x => (x.1.2, x.1.1, x.2))
        (OracleAdv.run (sealO A q) ((((linkOpen A h.1 ct).bind fun o =>
          OracleAdv.ret (lcliOut v₂ (sid, pid) h.2 n1 r.peer o)).bind fun p =>
            OracleAdv.ret (completeL v₂ p.2 (sid, pid) p.1)).bind fun q =>
          OracleAdv.rand (OracleGameUpToBad.driveP fStepP resFwd
            (finFwd (Messaging.SignalStackUC.fwdOut POut.ack)) 0 q.1 (liftPDec q.2) F)
            fun p => OracleAdv.ret ((p.1, p.2.1), p.2.2)) w₂))
      fun z₁ z₂ => z₁.1 = z₂.1 ∧ LorSimRel A z₁.2 z₂.2 := by
  have hro : v₁.ro = v₂.ro := by
    have h := congrArg PRStT.ro hI.er
    exact h
  have hak : v₂.ak (sid, pid) = none := by
    rw [← (hI.keyAk (sid, pid)).2]
    simp [keyOf, hr, hkey]
  have hca : v₁.cache = v₂.cache := by
    have h := congrArg PRStT.cache hI.er
    exact h
  have hna : ∀ ro', newAK v₂ { v₂ with ro := ro' } (sid, pid) = none := fun ro' => by
    simp [newAK, hak]
  have hv₁ : { v₁ with ro := v₂.ro } = v₁ := by
    rw [← hro]
  obtain ⟨t₁, m₁⟩ := w₁
  obtain ⟨t₂, m₂⟩ := w₂
  obtain rfl : m₁ = m₂ := hI.sess
  unfold linkDerive
  rcases hl : v₂.ro.2.1.lookup i with _ | j
  · have hj₁ : t₁ v₂.ro.2.2 = none := hI.tabNone _ le_rfl
    have hj₂ : t₂ v₂.ro.2.2 = none := by
      have h := hI.tab v₂.ro.2.2
      simp only [hj₁] at h
      simpa using h.symm
    simp only [linkNew, PMF.pure_bind, linkOpen, OracleAdv.bind, OracleAdv.run_query, sealO_dec,
      hj₁, hj₂, OracleAdv.run_ret, PMF.pure_map, lcliOut, completeL_of_newAK _ _ _ _ (hna _),
      liftPDec, OracleGameUpToBad.driveP, OracleAdv.run_rand, PMF.pure_bind]
    refine coupled_pure ⟨rfl, ?_⟩
    exact hI.sealNone A hj₁ _ _ hca i m₁
  simp only [PMF.pure_bind, linkOpen, OracleAdv.bind, OracleAdv.run_query, sealO_dec,
    OracleAdv.run_ret, PMF.pure_map]
  have ht := hI.tab j
  rcases h₂ : t₂ j with _ | ⟨u2, m2, c2⟩
  · have h₁ : t₁ j = none := by simpa [h₂] using ht
    simp only [h₁, lcliOut, hv₁, completeL_of_newAK _ _ _ _ (hna _), liftPDec,
      OracleGameUpToBad.driveP, OracleAdv.run_rand, PMF.pure_bind, PMF.pure_map, OracleAdv.run_ret]
    exact coupled_pure ⟨rfl, hI⟩
  obtain ⟨⟨u1, m1, c1⟩, h₁, hm⟩ : ∃ e, t₁ j = some e ∧
      (e.1, e.2.1.2, e.2.2) = (u2, m2.2, c2) := by
    rcases h₁ : t₁ j with _ | e
    · simp [h₁, h₂] at ht
    · exact ⟨e, rfl, by simpa [h₁, h₂] using ht⟩
  simp only [Prod.mk.injEq] at hm
  obtain ⟨-, hm2, rfl⟩ := hm
  simp only [h₁]
  by_cases hct : c1 = ct
  swap
  · simp only [hct, ↓reduceIte, lcliOut, hv₁, completeL_of_newAK _ _ _ _ (hna _),
      liftPDec, OracleGameUpToBad.driveP, OracleAdv.run_rand, PMF.pure_bind, PMF.pure_map,
      OracleAdv.run_ret]
    exact coupled_pure ⟨rfl, hI⟩
  subst hct
  obtain ⟨a1, n1a, sna⟩ := m1
  obtain ⟨a2, n1b, snb⟩ := m2
  simp only [Prod.mk.injEq] at hm2
  obtain ⟨rfl, rfl⟩ := hm2
  by_cases hacc : n1a = n1 ∧ sna = r.peer
  swap
  · simp only [↓reduceIte, lcliOut, hacc, hv₁, completeL_of_newAK _ _ _ _ (hna _),
      liftPDec, OracleGameUpToBad.driveP, OracleAdv.run_rand, PMF.pure_bind, PMF.pure_map,
      OracleAdv.run_ret]
    exact coupled_pure ⟨rfl, hI⟩
  obtain ⟨rfl, rfl⟩ := hacc
  simp only [↓reduceIte, lcliOut, and_self, OracleAdv.run_rand, OracleAdv.run_ret]
  have hcli : v₁.cli = v₂.cli := by
    have h := congrArg PRStT.cli hI.er
    exact h
  have hco : v₁.st.corrupt = v₂.st.corrupt := congrArg (fun v => v.st.corrupt) hI.er
  have hFc : F.corrupt = v₂.st.corrupt := hI.fcorrupt.trans hco
  have hr₁ : v₁.st.recs (sid, pid) = some r := by
    have h := recs_of_eraseK hI.er (sid, pid)
    rw [hr] at h
    rcases h1 : v₁.st.recs (sid, pid) with _ | r₁
    · simp [h1] at h
    · simp only [h1, Option.map_some, Option.some.injEq] at h
      cases r₁
      cases r
      simp_all [Rec.mapKey]
  have hst : r.status = .fresh := hI.sfresh _ _ hr₁
  obtain ⟨aq, σq, hrq⟩ := hI.cliReq (sid, pid) r xs n1a n2 rq hr₁ (by rw [hcli]; exact hc)
  obtain ⟨sid', kk, c, n1', aa, σ', rp', Z', hi', h1, h2, rK, hrK, hcK, hrlK⟩ :=
    hI.tabAk j _ _ h₁ h₂ i (by rw [hro]; exact mem_of_lookup_eq_some hl)
  rw [hi, hrq] at hi'
  obtain ⟨rfl, rfl, rfl⟩ := kdfIn_kdc_inj A hmode hinj hi'
  have hne : (sid, r.peer) ≠ (sid, pid) := by
    intro h
    rw [h, hr₁, Option.some.injEq] at hrK
    subst hrK
    rw [hrole] at hrlK
    cases hrlK
  obtain ⟨pF, hP, hPk⟩ : ∃ pF, F.recs (sid, r.peer) = some pF ∧ pF.key = some a1 := by
    have h : keyOf F (sid, r.peer) = some a1 := by
      have h' := hI.fkey (sid, r.peer)
      rw [(hI.keyAk (sid, r.peer)).1] at h'
      exact h'.trans h1
    simp only [keyOf] at h
    rcases hx : F.recs (sid, r.peer) with _ | pF
    · simp [hx] at h
    · exact ⟨pF, rfl, by simpa [hx] using h⟩
  have hPf := hI.frecs (sid, r.peer)
  rw [hP, hrK] at hPf
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hPf
  have hPp : pF.peer = pid := hPf.1.trans hcK
  have hPr : pF.role = .responder := hPf.2.trans hrlK
  have h2' : v₂.ak (sid, r.peer) = some a2 := h2
  have hPs : pF.status = .completed := by
    have hns : pF.status ≠ .fresh := fun h => by
      have h' := (hI.fstatus _ _ hP).1 h
      rw [hPk] at h'
      cases h'
    have hnc : pF.status ≠ .compromised := fun h => by
      have h' := hI.fcompr _ _ hP h
      simp only [hFc, hp, hPp, hk, Bool.false_eq_true, or_self] at h'
    cases hs : pF.status <;> simp_all
  obtain ⟨rF, hF, hFp, hFr⟩ : ∃ rF, F.recs (sid, pid) = some rF ∧ rF.peer = r.peer ∧
      rF.role = r.role := by
    have h := hI.frecs (sid, pid)
    rw [hr₁] at h
    rcases hx : F.recs (sid, pid) with _ | rF
    · simp [hx] at h
    · simp only [hx, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨rF, rfl, h.1, h.2⟩
  have hFk : rF.key = none := by
    have h := hI.fkey (sid, pid)
    simp only [keyOf, hF, hr₁, hkey, Option.bind_some] at h
    exact h
  have hFs : rF.status = .fresh := (hI.fstatus _ _ hF).2 hFk
  have he : ¬ Exposed F (sid, pid) rF := by simp [Exposed, hFc, hk, hFp, hp, hFs]
  rw [driveP_completeL_link v₂ (setKeyAK v₂ (sid, pid) a2 v₂.ro) sid pid _ F a2
    { r with key := some a2 } (setRec F (sid, pid) { rF with status := .completed, key := some a1 })
    (by simp [hak]) (by simp [setKeyAK]) (by simp [setKeyAK, hr, setRec])
    (by simp [Exposed, setKeyAK, hr, setRec, hk, hp, hst])
    (by simp [setKeyAK, Function.update_of_ne hne, h2'])
    (fun kf => by simp [newKeyStep, hF, hFk, newKeyVal, he, hFp, hP, Partner, hPp, hPr, hFr,
      hrole, hPs, hPk])]
  simp only [PMF.pure_bind, PMF.pure_map]
  refine coupled_pure ⟨rfl, ?_⟩
  have hO := hI.openSome A hr hrole hkey hp hF hFp hFr hFs hP hPp hPr hPs hPk h2'
  rw [hro] at hO
  exact hO

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq Tm] in
/-- The opening of an exposed client session in the mode `read`: the key of the table or the
slot of its input is read in the slot world and in the copy alike, and an accepted opening gives
the same AK in both, since the KDC session that sealed the slot is not hidden. -/
theorem cliRead_open_coupled (hmode : A.mode = .rfc8636) (hinj : ReqInj A) (q : ℕ)
    (v₁ v₂ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)) (w₁ w₂ : SealTab N Sec Ct × LorSess A)
    (F : St Sec) (sid : SessionId) (pid : PartyId) (r : Rec Sec) (xs : S) (n1 n2 : N) (rq : M)
    (ct : Ct) (i : KInp W M) (rp : M) (Z : W)
    (hI : LorSimRel A (v₁, w₁) (((v₂, none), F), w₂))
    (hr : v₂.st.recs (sid, pid) = some r) (hkey : r.key = none)
    (hc : v₂.cli (sid, pid) = some (xs, n1, n2, rq))
    (hexp : v₂.st.corrupt pid = true ∨ v₂.st.corrupt r.peer = true)
    (hi : i = kdfIn A pid r.peer rq rp Z) :
    Coupled
      ((linkDerive .read v₂.ro i).bind fun h => PMF.map (fun x => (x.1.2, x.1.1, x.2))
        (OracleAdv.run (sealO A q) (((linkOpen A h.1 ct).bind fun o =>
          OracleAdv.ret (lcliOut v₁ (sid, pid) h.2 n1 r.peer o)).bind fun p =>
            OracleAdv.ret (p.2, Sum.inr p.1)) w₁))
      ((linkDerive .read v₂.ro i).bind fun h => PMF.map (fun x => (x.1.2, x.1.1, x.2))
        (OracleAdv.run (sealO A q) ((((linkOpen A h.1 ct).bind fun o =>
          OracleAdv.ret (lcliOut v₂ (sid, pid) h.2 n1 r.peer o)).bind fun p =>
            OracleAdv.ret (completeL v₂ p.2 (sid, pid) p.1)).bind fun q =>
          OracleAdv.rand (OracleGameUpToBad.driveP fStepP resFwd
            (finFwd (Messaging.SignalStackUC.fwdOut POut.ack)) 0 q.1 (liftPDec q.2) F)
            fun p => OracleAdv.ret ((p.1, p.2.1), p.2.2)) w₂))
      fun z₁ z₂ => z₁.1 = z₂.1 ∧ LorSimRel A z₁.2 z₂.2 := by
  have hro : v₁.ro = v₂.ro := by
    have h := congrArg PRStT.ro hI.er
    exact h
  have hak : v₂.ak (sid, pid) = none := by
    rw [← (hI.keyAk (sid, pid)).2]
    simp [keyOf, hr, hkey]
  have hna : ∀ ro', newAK v₂ { v₂ with ro := ro' } (sid, pid) = none := fun ro' => by
    simp [newAK, hak]
  have hv₁ : { v₁ with ro := v₂.ro } = v₁ := by
    rw [← hro]
  have hcli : v₁.cli = v₂.cli := by
    have h := congrArg PRStT.cli hI.er
    exact h
  have hco : v₁.st.corrupt = v₂.st.corrupt := congrArg (fun v => v.st.corrupt) hI.er
  have hFc : F.corrupt = v₂.st.corrupt := hI.fcorrupt.trans hco
  have hr₁ : v₁.st.recs (sid, pid) = some r := by
    have h := recs_of_eraseK hI.er (sid, pid)
    rw [hr] at h
    rcases h1 : v₁.st.recs (sid, pid) with _ | r₁
    · simp [h1] at h
    · simp only [h1, Option.map_some, Option.some.injEq] at h
      cases r₁
      cases r
      simp_all [Rec.mapKey]
  obtain ⟨rF, hF, hFp, hFr⟩ : ∃ rF, F.recs (sid, pid) = some rF ∧ rF.peer = r.peer ∧
      rF.role = r.role := by
    have h := hI.frecs (sid, pid)
    rw [hr₁] at h
    rcases hx : F.recs (sid, pid) with _ | rF
    · simp [hx] at h
    · simp only [hx, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨rF, rfl, h.1, h.2⟩
  have hFk : rF.key = none := by
    have h := hI.fkey (sid, pid)
    simp only [keyOf, hF, hr₁, hkey, Option.bind_some] at h
    exact h
  have hexF : Exposed F (sid, pid) rF := by
    rcases hexp with h | h
    · exact Or.inl (by rw [hFc]; exact h)
    · exact Or.inr (Or.inl (by rw [hFc, hFp]; exact h))
  have hexv : ∀ (v : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)) (a : Sec),
      v.st = v₂.st → Exposed (setKeyAK v (sid, pid) a v.ro).st (sid, pid)
        { r with key := some a } := by
    intro v a hv
    simp only [Exposed, setKeyAK, hv, hr, setRec]
    rcases hexp with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  obtain ⟨t₁, m₁⟩ := w₁
  obtain ⟨t₂, m₂⟩ := w₂
  obtain rfl : m₁ = m₂ := hI.sess
  unfold linkDerive
  rcases hl : v₂.ro.2.1.lookup i with _ | j
  · simp only [PMF.bind_map, Function.comp_def]
    rw [← hro]
    refine coupled_bind (coupled_same _) fun p p' hp => ?_
    subst hp
    have hR := hI.roTab A p.2
    rw [← hro] at hR
    simp only [linkOpen, OracleAdv.bind, OracleAdv.run_ret, PMF.pure_map]
    rcases hd : A.decPart p.1 ct with _ | ⟨a, n1', sn⟩
    · simp only [lcliOut, completeL_of_newAK _ _ _ _ (hna _), liftPDec,
        OracleGameUpToBad.driveP, OracleAdv.run_rand, PMF.pure_bind, PMF.pure_map,
        OracleAdv.run_ret]
      exact coupled_pure ⟨rfl, hR⟩
    by_cases hacc : n1' = n1 ∧ sn = r.peer
    swap
    · simp only [lcliOut, hacc, ↓reduceIte, completeL_of_newAK _ _ _ _ (hna _), liftPDec,
        OracleGameUpToBad.driveP, OracleAdv.run_rand, PMF.pure_bind, PMF.pure_map,
        OracleAdv.run_ret]
      exact coupled_pure ⟨rfl, hR⟩
    obtain ⟨rfl, rfl⟩ := hacc
    simp only [lcliOut, and_self, ↓reduceIte, OracleAdv.run_rand, OracleAdv.run_ret]
    have hG : ∀ kf, newKeyStep F (sid, pid) a kf =
        setRec F (sid, pid) { rF with status := .compromised, key := some a } :=
      fun kf => newKey_exp hF hFk hexF a kf
    rw [driveP_completeL_exp v₂ (setKeyAK v₂ (sid, pid) a (p.2, v₁.ro.2)) sid pid _ F a
      { r with key := some a } _ (by simp [hak]) (by simp [setKeyAK])
      (by simp [setKeyAK, hr, setRec]) (hexv _ a rfl) hG]
    simp only [PMF.pure_bind, PMF.pure_map]
    exact coupled_pure ⟨rfl, hR.expKey A hr hkey hexp hF hFp hFr⟩
  simp only [PMF.pure_bind, linkOpen, OracleAdv.bind, OracleAdv.run_query, sealO_dec,
    OracleAdv.run_ret, PMF.pure_map]
  have ht := hI.tab j
  rcases h₂ : t₂ j with _ | ⟨u2, m2, c2⟩
  · have h₁ : t₁ j = none := by simpa [h₂] using ht
    simp only [h₁, lcliOut, hv₁, completeL_of_newAK _ _ _ _ (hna _), liftPDec,
      OracleGameUpToBad.driveP, OracleAdv.run_rand, PMF.pure_bind, PMF.pure_map, OracleAdv.run_ret]
    exact coupled_pure ⟨rfl, hI⟩
  obtain ⟨⟨u1, m1, c1⟩, h₁, hm⟩ : ∃ e, t₁ j = some e ∧
      (e.1, e.2.1.2, e.2.2) = (u2, m2.2, c2) := by
    rcases h₁ : t₁ j with _ | e
    · simp [h₁, h₂] at ht
    · exact ⟨e, rfl, by simpa [h₁, h₂] using ht⟩
  simp only [Prod.mk.injEq] at hm
  obtain ⟨-, hm2, rfl⟩ := hm
  simp only [h₁]
  by_cases hct : c1 = ct
  swap
  · simp only [hct, ↓reduceIte, lcliOut, hv₁, completeL_of_newAK _ _ _ _ (hna _),
      liftPDec, OracleGameUpToBad.driveP, OracleAdv.run_rand, PMF.pure_bind, PMF.pure_map,
      OracleAdv.run_ret]
    exact coupled_pure ⟨rfl, hI⟩
  subst hct
  obtain ⟨a1, n1a, sna⟩ := m1
  obtain ⟨a2, n1b, snb⟩ := m2
  simp only [Prod.mk.injEq] at hm2
  obtain ⟨rfl, rfl⟩ := hm2
  by_cases hacc : n1a = n1 ∧ sna = r.peer
  swap
  · simp only [↓reduceIte, lcliOut, hacc, hv₁, completeL_of_newAK _ _ _ _ (hna _),
      liftPDec, OracleGameUpToBad.driveP, OracleAdv.run_rand, PMF.pure_bind, PMF.pure_map,
      OracleAdv.run_ret]
    exact coupled_pure ⟨rfl, hI⟩
  obtain ⟨rfl, rfl⟩ := hacc
  simp only [↓reduceIte, lcliOut, and_self, OracleAdv.run_rand, OracleAdv.run_ret]
  obtain ⟨aq, σq, hrq⟩ := hI.cliReq (sid, pid) r xs n1a n2 rq hr₁ (by rw [hcli]; exact hc)
  obtain ⟨sid', kk, c, n1', aa, σ', rp', Z', hi', h1, h2, rK, hrK, hcK, hrlK⟩ :=
    hI.tabAk j _ _ h₁ h₂ i (by rw [hro]; exact mem_of_lookup_eq_some hl)
  rw [hi, hrq] at hi'
  obtain ⟨rfl, rfl, rfl⟩ := kdfIn_kdc_inj A hmode hinj hi'
  have hnc : ∀ pF, F.recs (sid, r.peer) = some pF → pF.status ≠ .completed := by
    intro pF hP hPs
    have hPf := hI.frecs (sid, r.peer)
    rw [hP, hrK] at hPf
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hPf
    have hPp : pF.peer = pid := hPf.1.trans hcK
    have hk0 : keyOf F (sid, pF.peer) = none := by
      rw [hPp, hI.fkey, (hI.keyAk (sid, pid)).1]
      have h := akNone_of_eraseK hI.er (sid, pid)
      simpa [hak] using h
    have hh := hI.hidden (sid, r.peer) pF hP hPs hk0
    rw [hFc, hPp] at hh
    rcases hexp with h | h
    · rw [h] at hh
      exact Bool.noConfusion hh.2
    · rw [h] at hh
      exact Bool.noConfusion hh.1
  have hae : a1 = a2 := by
    have h := hI.akOff (sid, r.peer) hnc
    have h2' : v₂.ak (sid, r.peer) = some a2 := h2
    rw [h1, h2'] at h
    exact Option.some.inj h
  subst hae
  have hG : ∀ kf, newKeyStep F (sid, pid) a1 kf =
      setRec F (sid, pid) { rF with status := .compromised, key := some a1 } :=
    fun kf => newKey_exp hF hFk hexF a1 kf
  rw [driveP_completeL_exp v₂ (setKeyAK v₂ (sid, pid) a1 v₂.ro) sid pid _ F a1
    { r with key := some a1 } _ (by simp [hak]) (by simp [setKeyAK])
    (by simp [setKeyAK, hr, setRec]) (hexv _ a1 rfl) hG]
  simp only [PMF.pure_bind, PMF.pure_map]
  refine coupled_pure ⟨rfl, ?_⟩
  have hO := hI.expKey A hr hkey hexp hF hFp hFr (a := a1)
  rw [hro] at hO
  exact hO

end H3

end CatCrypt.Crypto.PKINIT
