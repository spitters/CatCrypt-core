/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PKINIT.SquareCtxtLorH3Sess

/-!
# PKINIT: the content step of the slot distance

The equality of the acceptance probabilities of the right worlds `linkSlotLor A q` and
`linkSlotSimLor A q` at a `q`-query adversary, under the key derivation of RFC 8636 with
injective requests: each step of the two worlds is coupled so that `LorSimRel` holds after it,
and the slot counter of the simulated world stays below `q`. The instance at PKINIT over a
Diffie–Hellman group is the hypothesis `h3` of `SquareFinal`.

## Main results

* `linkSlotLor_accept_eq_simLor`
* `pkinitDH_h3`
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

/-- `cliRecv` in the mode `find` (hidden). -/
theorem lorSim_cli_find_coupled (hmode : A.mode = .rfc8636) (hinj : ReqInj A) (q : ℕ)
    (s₁ : LorSt A) (s₂ : LorSimSt A) (sid : SessionId) (pid : PartyId) (Y : W) (σ : Sig)
    (ct : Ct) (hI : LorSimRel A s₁ s₂) (hlt : s₂.1.1.1.ro.2.2 < q)
    (hm : slotMode (Sig := Sig) s₂.1.1.1 (.cliRecv sid pid Y σ ct) = .find) :
    Coupled ((linkSlotLor A q).oracle () s₁ (.inr (.cliRecv sid pid Y σ ct)))
      ((linkSlotSimLor A q).oracle () s₂ (.inr (.cliRecv sid pid Y σ ct)))
      fun z₁ z₂ => z₁.1 = z₂.1 ∧ LorSimRel A z₁.2 z₂.2 := by
  rw [linkSlotLor_oracle, linkSlotSimLor_oracle]
  have hm₁ : slotMode (Sig := Sig) s₁.1 (.cliRecv sid pid Y σ ct) = .find := by
    rw [slotMode_congr (congrArg PRStT.skel hI.er)]
    exact hm
  obtain ⟨⟨⟨u₂, o₂⟩, F⟩, w₂⟩ := s₂
  obtain rfl : o₂ = none := hI.op
  obtain ⟨u₁, w₁⟩ := s₁
  dsimp only at hm hm₁ hlt
  obtain ⟨r, hr, hk, hp⟩ : ∃ r, u₂.st.recs (sid, pid) = some r ∧
      u₂.st.corrupt pid = false ∧ u₂.st.corrupt r.peer = false := by
    rcases hr : u₂.st.recs (sid, pid) with _ | r
    · simp [slotMode, hr] at hm
    · refine ⟨r, rfl, ?_⟩
      simp only [slotMode, hr] at hm
      split_ifs at hm with hc
      simpa using hc
  obtain ⟨r₁, hr₁, hmk⟩ : ∃ r₁, u₁.st.recs (sid, pid) = some r₁ ∧
      Rec.mapKey (fun _ => (default : Sec)) r₁ = Rec.mapKey (fun _ => default) r := by
    have h := recs_of_eraseK hI.er (sid, pid)
    rw [hr] at h
    rcases h1 : u₁.st.recs (sid, pid) with _ | r₁
    · simp [h1] at h
    · exact ⟨r₁, rfl, by simpa [h1] using h⟩
  have hcli : u₁.cli = u₂.cli := by
    have h := congrArg PRStT.cli hI.er
    exact h
  simp only [pkinitSlotProt, pkinitSlotSimProt, linkAdv, simCoreL, hm, hm₁, lcliRecv, hr, hr₁,
    hcli]
  rcases hc : u₂.cli (sid, pid) with _ | ⟨xs, n1, n2, rq⟩
  · simp only [OracleAdv.bind, OracleAdv.run_ret, completeL_self, OracleAdv.run_rand, liftPDec,
      OracleGameUpToBad.driveP, PMF.pure_bind, PMF.pure_map]
    exact coupled_pure ⟨rfl, hI⟩
  have hro : r₁.role = r.role := by
    have h' := congrArg (fun r => r.role) hmk
    simpa [Rec.mapKey] using h'
  have hke : r₁.key.isNone = r.key.isNone := by
    have h' := congrArg (fun r => r.key.isNone) hmk
    simpa [Rec.mapKey] using h'
  simp only [hro, hke]
  by_cases hcnd : r.role = Role.initiator ∧ r.key.isNone = true
  swap
  · rw [ite_eq_right hcnd, ite_eq_right hcnd]
    simp only [OracleAdv.bind, OracleAdv.run_ret, completeL_self, OracleAdv.run_rand, liftPDec,
      OracleGameUpToBad.driveP, PMF.pure_bind, PMF.pure_map]
    exact coupled_pure ⟨rfl, hI⟩
  have hrr : r₁ = r := by
    have h' := congrArg Rec.key hmk
    cases r₁
    cases r
    simp_all [Rec.mapKey]
  subst hrr
  rw [ite_eq_left hcnd, ite_eq_left hcnd]
  have hK : u₁.ltK = u₂.ltK := by
    have h := congrArg PRStT.ltK hI.er
    exact h
  simp only [OracleAdv.bind, OracleAdv.run_rand, PMF.map_bind]
  refine coupled_bind (ltKAt_coupled A u₁ u₂ hK r₁.peer) fun z₁ z₂ hz => ?_
  obtain ⟨hzz, hz₁, hz₂⟩ := hz
  have her : eraseK z₁.2 = eraseK z₂.2 := by
    have e := hI.er
    rw [hz₁, hz₂, hzz]
    simp only [eraseK, PRStT.mk.injEq] at e ⊢
    grind
  have hI' := hI.frame A (by simp [hz₁]) (by simp [hz₂]) her
  have hcorr : z₁.2.st.corrupt = z₂.2.st.corrupt := by
    rw [hz₁, hz₂]
    exact congrArg (fun v => v.st.corrupt) hI.er
  have hlogK : z₁.2.logK = z₂.2.logK := by
    rw [hz₁, hz₂]
    have h := congrArg PRStT.logK hI.er
    exact h
  have hroz : z₁.2.ro = z₂.2.ro := by
    rw [hz₁, hz₂]
    have h := congrArg PRStT.ro hI.er
    exact h
  have hakz : u₂.ak (sid, pid) = z₂.2.ak (sid, pid) := by rw [hz₂]
  simp only [completeL_congr hakz]
  rw [← hzz, hcorr, hlogK, hroz]
  split_ifs with hv
  swap
  · simp only [OracleAdv.bind, OracleAdv.run_ret, completeL_self, OracleAdv.run_rand, liftPDec,
      OracleGameUpToBad.driveP, PMF.pure_bind, PMF.pure_map]
    exact coupled_pure ⟨rfl, hI'⟩
  simp only [OracleAdv.bind, OracleAdv.run_rand, PMF.map_bind]
  exact cliFind_open_coupled A hmode hinj q z₁.2 z₂.2 w₁ w₂ F sid pid r₁ xs n1 n2 rq ct _ _ _ hI'
    (by rw [hz₂]; exact hr) hcnd.1 (by simpa using hcnd.2)
    (by rw [hz₂]; exact hc) (by rw [hz₂]; exact hk) (by rw [hz₂]; exact hp) rfl

/-- `corrupt`: `Pending` agrees on the slot world and the copy; the clause `hidden` is kept
because `Pending` refuses the corruption of a party of a hidden session without partner key. -/
theorem lorSim_corrupt_coupled (q : ℕ) (s₁ : LorSt A) (s₂ : LorSimSt A) (pid : PartyId)
    (hI : LorSimRel A s₁ s₂) :
    Coupled ((linkSlotLor A q).oracle () s₁ (.inr (.corrupt pid)))
      ((linkSlotSimLor A q).oracle () s₂ (.inr (.corrupt pid)))
      fun z₁ z₂ => z₁.1 = z₂.1 ∧ LorSimRel A z₁.2 z₂.2 := by
  rw [linkSlotLor_oracle, linkSlotSimLor_oracle]
  obtain ⟨⟨⟨u₂, o₂⟩, F⟩, w₂⟩ := s₂
  obtain rfl : o₂ = none := hI.op
  obtain ⟨u₁, w₁⟩ := s₁
  have hPe : Pending u₁ pid = Pending u₂ pid := pending_congr hI.er pid
  simp only [pkinitSlotProt, pkinitSlotSimProt, linkAdv, simCoreL, realAdvK, corruptK, hPe]
  rcases hP : Pending u₂ pid
  · simp only [Bool.false_eq_true, ite_false, OracleAdv.bind, OracleAdv.run_rand,
      OracleAdv.run_ret, PMF.map_bind, PMF.bind_bind, PMF.bind_map]
    have hC : u₁.ltC = u₂.ltC := by
      have h := congrArg PRStT.ltC hI.er
      exact h
    refine coupled_bind (ltCAt_coupled A u₁ u₂ hC pid) fun c₁ c₂ hc => ?_
    obtain ⟨hc1, hc2, hc3⟩ := hc
    have hK : c₁.2.ltK = c₂.2.ltK := by
      rw [hc2, hc3]
      have h := congrArg PRStT.ltK hI.er
      exact h
    refine coupled_bind (ltKAt_coupled A c₁.2 c₂.2 hK pid) fun k₁ k₂ hk => ?_
    obtain ⟨hk1, hk2, hk3⟩ := hk
    have hI' := (hI.ltC A (Function.update u₁.ltC pid (some c₁.1))).ltK A
      (Function.update u₁.ltK pid (some k₁.1))
    have hKu : u₁.ltK = u₂.ltK := by
      have h := congrArg PRStT.ltK hI.er
      exact h
    have hc' : c₂.1 = c₁.1 := hc1.symm
    have hk' : k₂.1 = k₁.1 := hk1.symm
    simp only [Function.comp_apply, liftPDec, OracleGameUpToBad.driveP, fStepP_corrupt, finFwd,
      Messaging.SignalStackUC.fwdOut, PMF.pure_bind, PMF.pure_map, hk2, hk3, hc2, hc3,
      hc', hk']
    refine coupled_pure ⟨rfl, ?_⟩
    rw [← hC, ← hKu]
    exact LorSimRel.corrupt A hI' pid hP
  · simp only [ite_true, OracleAdv.bind, OracleAdv.run_ret, OracleAdv.run_rand, liftPDec,
      OracleGameUpToBad.driveP, PMF.pure_bind, PMF.pure_map]
    exact coupled_pure ⟨rfl, hI⟩

/-- `kdcRecv` in the mode `read` (corrupt peer, exposed): the AKs are coupled equal. -/
theorem lorSim_kdc_read_coupled (q : ℕ)
    (s₁ : LorSt A) (s₂ : LorSimSt A) (sid : SessionId) (pid : PartyId) (t : Tm) (n1 n2 : N)
    (X : W) (σ : Sig) (hI : LorSimRel A s₁ s₂) (hlt : s₂.1.1.1.ro.2.2 < q)
    (hm : slotMode (Ct := Ct) s₂.1.1.1 (.kdcRecv sid pid t n1 n2 X σ) = .read) :
    Coupled ((linkSlotLor A q).oracle () s₁ (.inr (.kdcRecv sid pid t n1 n2 X σ)))
      ((linkSlotSimLor A q).oracle () s₂ (.inr (.kdcRecv sid pid t n1 n2 X σ)))
      fun z₁ z₂ => z₁.1 = z₂.1 ∧ LorSimRel A z₁.2 z₂.2 := by
  rw [linkSlotLor_oracle, linkSlotSimLor_oracle]
  have hm₁ : slotMode (Ct := Ct) s₁.1 (.kdcRecv sid pid t n1 n2 X σ) = .read := by
    rw [slotMode_congr (congrArg PRStT.skel hI.er)]
    exact hm
  rcases hr₂ : s₂.1.1.1.st.recs (sid, pid) with _ | r₂
  · have hr₁ : s₁.1.st.recs (sid, pid) = none := by
      have h := recs_of_eraseK hI.er (sid, pid)
      rw [hr₂] at h
      simpa using h
    simp only [pkinitSlotProt, pkinitSlotSimProt, linkAdv, simCoreL, lkdcRecv, hr₂,
      hr₁, OracleAdv.bind, OracleAdv.run_ret, completeL_self, OracleAdv.run_rand, liftPDec,
      OracleGameUpToBad.driveP, PMF.pure_bind, PMF.pure_map]
    obtain ⟨⟨⟨u₂, o₂⟩, F⟩, w₂⟩ := s₂
    obtain rfl : o₂ = none := hI.op
    exact coupled_pure ⟨rfl, hI⟩
  have hp₂ : s₂.1.1.1.st.corrupt r₂.peer = true := by
    simp only [slotMode, hr₂] at hm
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
      obtain ⟨⟨⟨u₂, o₂⟩, F⟩, w₂⟩ := s₂
      obtain rfl : o₂ = none := hI.op
      have hI' := hI.frame A (by simp [hz₁, hc₁]) (by simp [hz₂, hc₂]) her
      dsimp only at *
      exact readExp_answer_coupled A q z₁.2 z₂.2 s₁.2 w₂ F sid pid r₁ t n1 n2 X σ z₁.1 hI'
        (by rw [hz₂, hc₂]; exact hlt) (by rw [hz₁]; simp) (by rw [hz₂, hzz]; simp)
        (by rw [hz₂, hc₂]; exact hr₂) hc.1 (by simpa using hc.2.1)
        (by rw [hz₂, hc₂]; simpa using hc.2.2) (by rw [hz₂, hc₂]; exact Or.inr hp₂)
  · rw [ite_eq_right hc, ite_eq_right hc]
    simp only [OracleAdv.bind, OracleAdv.run_ret, completeL_self, OracleAdv.run_rand,
      liftPDec, OracleGameUpToBad.driveP, PMF.pure_bind, PMF.pure_map]
    refine coupled_pure ⟨rfl, ?_⟩
    obtain ⟨⟨⟨u₂, o₂⟩, F⟩, w₂⟩ := s₂
    obtain rfl : o₂ = none := hI.op
    exact hI

/-- `kdcRecv` in the mode `draw` at a corrupt KDC party (exposed): the AKs are coupled equal
and the seal is the right seal in both worlds. -/
theorem lorSim_kdc_drawExp_coupled (q : ℕ)
    (s₁ : LorSt A) (s₂ : LorSimSt A) (sid : SessionId) (pid : PartyId) (t : Tm) (n1 n2 : N)
    (X : W) (σ : Sig) (hI : LorSimRel A s₁ s₂) (hlt : s₂.1.1.1.ro.2.2 < q)
    (hm : slotMode (Ct := Ct) s₂.1.1.1 (.kdcRecv sid pid t n1 n2 X σ) = .draw)
    (hk : s₂.1.1.1.st.corrupt pid = true) :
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
      obtain ⟨⟨⟨u₂, o₂⟩, F⟩, w₂⟩ := s₂
      obtain rfl : o₂ = none := hI.op
      have hI' := hI.frame A (by simp [hz₁, hc₁]) (by simp [hz₂, hc₂]) her
      dsimp only at *
      exact drawExp_answer_coupled A q z₁.2 z₂.2 s₁.2 w₂ F sid pid r₁ t n1 n2 X σ z₁.1 hI'
        (by rw [hz₂, hc₂]; exact hlt) (by rw [hz₁]; simp) (by rw [hz₂, hzz]; simp)
        (by rw [hz₂, hc₂]; exact hr₂) hc.1 (by simpa using hc.2.1)
        (by rw [hz₂, hc₂]; simpa using hc.2.2) (by rw [hz₂, hc₂]; exact hk)
  · rw [ite_eq_right hc, ite_eq_right hc]
    simp only [OracleAdv.bind, OracleAdv.run_ret, completeL_self, OracleAdv.run_rand,
      liftPDec, OracleGameUpToBad.driveP, PMF.pure_bind, PMF.pure_map]
    refine coupled_pure ⟨rfl, ?_⟩
    obtain ⟨⟨⟨u₂, o₂⟩, F⟩, w₂⟩ := s₂
    obtain rfl : o₂ = none := hI.op
    exact hI

/-- `kdcRecv`. -/
theorem lorSim_kdcRecv_coupled (q : ℕ)
    (s₁ : LorSt A) (s₂ : LorSimSt A) (sid : SessionId) (pid : PartyId) (t : Tm) (n1 n2 : N)
    (X : W) (σ : Sig) (hI : LorSimRel A s₁ s₂) (hlt : s₂.1.1.1.ro.2.2 < q) :
    Coupled ((linkSlotLor A q).oracle () s₁ (.inr (.kdcRecv sid pid t n1 n2 X σ)))
      ((linkSlotSimLor A q).oracle () s₂ (.inr (.kdcRecv sid pid t n1 n2 X σ)))
      fun z₁ z₂ => z₁.1 = z₂.1 ∧ LorSimRel A z₁.2 z₂.2 := by
  rcases hm : slotMode (Ct := Ct) s₂.1.1.1 (.kdcRecv sid pid t n1 n2 X σ) with _ | _ | _
  · exact lorSim_kdc_read_coupled A q s₁ s₂ sid pid t n1 n2 X σ hI hlt hm
  · by_cases hk : s₂.1.1.1.st.corrupt pid = true
    · exact lorSim_kdc_drawExp_coupled A q s₁ s₂ sid pid t n1 n2 X σ hI hlt hm hk
    · exact lorSim_kdc_drawHid_coupled A q s₁ s₂ sid pid t n1 n2 X σ hI hlt hm
        (by simpa using hk)
  · grind [slotMode]

/-- `cliRecv` in the mode `read` (exposed): the opening reads a slot or the table alike; an
accepted AK is equal in the slot world and the copy. -/
theorem lorSim_cli_read_coupled (hmode : A.mode = .rfc8636) (hinj : ReqInj A) (q : ℕ)
    (s₁ : LorSt A) (s₂ : LorSimSt A) (sid : SessionId) (pid : PartyId) (Y : W) (σ : Sig)
    (ct : Ct) (hI : LorSimRel A s₁ s₂) (hlt : s₂.1.1.1.ro.2.2 < q)
    (hm : slotMode (Sig := Sig) s₂.1.1.1 (.cliRecv sid pid Y σ ct) = .read) :
    Coupled ((linkSlotLor A q).oracle () s₁ (.inr (.cliRecv sid pid Y σ ct)))
      ((linkSlotSimLor A q).oracle () s₂ (.inr (.cliRecv sid pid Y σ ct)))
      fun z₁ z₂ => z₁.1 = z₂.1 ∧ LorSimRel A z₁.2 z₂.2 := by
  rw [linkSlotLor_oracle, linkSlotSimLor_oracle]
  have hm₁ : slotMode (Sig := Sig) s₁.1 (.cliRecv sid pid Y σ ct) = .read := by
    rw [slotMode_congr (congrArg PRStT.skel hI.er)]
    exact hm
  obtain ⟨⟨⟨u₂, o₂⟩, F⟩, w₂⟩ := s₂
  obtain rfl : o₂ = none := hI.op
  obtain ⟨u₁, w₁⟩ := s₁
  dsimp only at hm hm₁ hlt
  have hcli : u₁.cli = u₂.cli := by
    have h := congrArg PRStT.cli hI.er
    exact h
  rcases hr : u₂.st.recs (sid, pid) with _ | r
  · have hr₁ : u₁.st.recs (sid, pid) = none := by
      have h := recs_of_eraseK hI.er (sid, pid)
      rw [hr] at h
      simpa using h
    simp only [pkinitSlotProt, pkinitSlotSimProt, linkAdv, simCoreL, lcliRecv, hr,
      hr₁, OracleAdv.bind, OracleAdv.run_ret, completeL_self, OracleAdv.run_rand, liftPDec,
      OracleGameUpToBad.driveP, PMF.pure_bind, PMF.pure_map]
    exact coupled_pure ⟨rfl, hI⟩
  have hexp : u₂.st.corrupt pid = true ∨ u₂.st.corrupt r.peer = true := by
    simp only [slotMode, hr] at hm
    split_ifs at hm with hc
    simpa using hc
  obtain ⟨r₁, hr₁, hmk⟩ : ∃ r₁, u₁.st.recs (sid, pid) = some r₁ ∧
      Rec.mapKey (fun _ => (default : Sec)) r₁ = Rec.mapKey (fun _ => default) r := by
    have h := recs_of_eraseK hI.er (sid, pid)
    rw [hr] at h
    rcases h1 : u₁.st.recs (sid, pid) with _ | r₁
    · simp [h1] at h
    · exact ⟨r₁, rfl, by simpa [h1] using h⟩
  simp only [pkinitSlotProt, pkinitSlotSimProt, linkAdv, simCoreL, hm, hm₁, lcliRecv, hr, hr₁,
    hcli]
  rcases hc : u₂.cli (sid, pid) with _ | ⟨xs, n1, n2, rq⟩
  · simp only [OracleAdv.bind, OracleAdv.run_ret, completeL_self, OracleAdv.run_rand, liftPDec,
      OracleGameUpToBad.driveP, PMF.pure_bind, PMF.pure_map]
    exact coupled_pure ⟨rfl, hI⟩
  have hro : r₁.role = r.role := by
    have h' := congrArg (fun r => r.role) hmk
    simpa [Rec.mapKey] using h'
  have hke : r₁.key.isNone = r.key.isNone := by
    have h' := congrArg (fun r => r.key.isNone) hmk
    simpa [Rec.mapKey] using h'
  simp only [hro, hke]
  by_cases hcnd : r.role = Role.initiator ∧ r.key.isNone = true
  swap
  · rw [ite_eq_right hcnd, ite_eq_right hcnd]
    simp only [OracleAdv.bind, OracleAdv.run_ret, completeL_self, OracleAdv.run_rand, liftPDec,
      OracleGameUpToBad.driveP, PMF.pure_bind, PMF.pure_map]
    exact coupled_pure ⟨rfl, hI⟩
  have hrr : r₁ = r := by
    have h' := congrArg Rec.key hmk
    cases r₁
    cases r
    simp_all [Rec.mapKey]
  subst hrr
  rw [ite_eq_left hcnd, ite_eq_left hcnd]
  have hK : u₁.ltK = u₂.ltK := by
    have h := congrArg PRStT.ltK hI.er
    exact h
  simp only [OracleAdv.bind, OracleAdv.run_rand, PMF.map_bind]
  refine coupled_bind (ltKAt_coupled A u₁ u₂ hK r₁.peer) fun z₁ z₂ hz => ?_
  obtain ⟨hzz, hz₁, hz₂⟩ := hz
  have her : eraseK z₁.2 = eraseK z₂.2 := by
    have e := hI.er
    rw [hz₁, hz₂, hzz]
    simp only [eraseK, PRStT.mk.injEq] at e ⊢
    grind
  have hI' := hI.frame A (by simp [hz₁]) (by simp [hz₂]) her
  have hcorr : z₁.2.st.corrupt = z₂.2.st.corrupt := by
    rw [hz₁, hz₂]
    exact congrArg (fun v => v.st.corrupt) hI.er
  have hlogK : z₁.2.logK = z₂.2.logK := by
    rw [hz₁, hz₂]
    have h := congrArg PRStT.logK hI.er
    exact h
  have hroz : z₁.2.ro = z₂.2.ro := by
    rw [hz₁, hz₂]
    have h := congrArg PRStT.ro hI.er
    exact h
  have hakz : u₂.ak (sid, pid) = z₂.2.ak (sid, pid) := by rw [hz₂]
  simp only [completeL_congr hakz]
  rw [← hzz, hcorr, hlogK, hroz]
  split_ifs with hv
  swap
  · simp only [OracleAdv.bind, OracleAdv.run_ret, completeL_self, OracleAdv.run_rand, liftPDec,
      OracleGameUpToBad.driveP, PMF.pure_bind, PMF.pure_map]
    exact coupled_pure ⟨rfl, hI'⟩
  simp only [OracleAdv.bind, OracleAdv.run_rand, PMF.map_bind]
  exact cliRead_open_coupled A hmode hinj q z₁.2 z₂.2 w₁ w₂ F sid pid r₁ xs n1 n2 rq ct _ _ _ hI'
    (by rw [hz₂]; exact hr) (by simpa using hcnd.2) (by rw [hz₂]; exact hc)
    (by rw [hz₂]; exact hexp) rfl

/-- `cliRecv`. -/
theorem lorSim_cliRecv_coupled (hmode : A.mode = .rfc8636) (hinj : ReqInj A) (q : ℕ)
    (s₁ : LorSt A) (s₂ : LorSimSt A) (sid : SessionId) (pid : PartyId) (Y : W) (σ : Sig)
    (ct : Ct) (hI : LorSimRel A s₁ s₂) (hlt : s₂.1.1.1.ro.2.2 < q) :
    Coupled ((linkSlotLor A q).oracle () s₁ (.inr (.cliRecv sid pid Y σ ct)))
      ((linkSlotSimLor A q).oracle () s₂ (.inr (.cliRecv sid pid Y σ ct)))
      fun z₁ z₂ => z₁.1 = z₂.1 ∧ LorSimRel A z₁.2 z₂.2 := by
  rcases hm : slotMode (Sig := Sig) s₂.1.1.1 (.cliRecv sid pid Y σ ct) with _ | _ | _
  · exact lorSim_cli_read_coupled A hmode hinj q s₁ s₂ sid pid Y σ ct hI hlt hm
  · grind [slotMode]
  · exact lorSim_cli_find_coupled A hmode hinj q s₁ s₂ sid pid Y σ ct hI hlt hm

/-- **A step of the right worlds from related states** below the bound gives equal answers and
related states. -/
theorem lorSim_step_coupled (hmode : A.mode = .rfc8636) (hinj : ReqInj A) (q : ℕ)
    (s₁ : LorSt A) (s₂ : LorSimSt A) (d : POEv W N Tm M Sig Ct) (hI : LorSimRel A s₁ s₂)
    (hlt : s₂.1.1.1.ro.2.2 < q) :
    Coupled ((linkSlotLor A q).oracle () s₁ d) ((linkSlotSimLor A q).oracle () s₂ d)
      fun z₁ z₂ => z₁.1 = z₂.1 ∧ LorSimRel A z₁.2 z₂.2 := by
  rcases d with h | e
  · exact lorSim_hon_coupled A q s₁ s₂ h hI
  · cases e with
    | corrupt pid => exact lorSim_corrupt_coupled A q s₁ s₂ pid hI
    | kdcRecv sid pid t n1 n2 X σ =>
      exact lorSim_kdcRecv_coupled A q s₁ s₂ sid pid t n1 n2 X σ hI hlt
    | cliRecv sid pid Y σ ct =>
      exact lorSim_cliRecv_coupled A hmode hinj q s₁ s₂ sid pid Y σ ct hI hlt
    | _ => exact lorSim_nonDeriv_coupled A q s₁ s₂ _ rfl (by intro pid h; cases h) hI

/-- **The content step**: under RFC 8636 with `ReqInj A`, an adversary with at most `q` queries
accepts in the right world `linkSlotLor A q` as in the right world `linkSlotSimLor A q`. -/
theorem linkSlotLor_accept_eq_simLor (hmode : A.mode = .rfc8636) (hinj : ReqInj A) (q : ℕ)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool)
    (hB : B.IsQueryBound q) :
    (linkSlotLor A q).accept B = (linkSlotSimLor A q).accept B := by
  classical
  rw [accept_eq_run _ B () rfl, accept_eq_run _ B () rfl]
  exact map_fst_run_true_eq_of_coupled_bounded ((linkSlotLor A q).oracle ())
    ((linkSlotSimLor A q).oracle ()) (LorSimRel A)
    (fun s₂ : LorSimSt A => if SlotIdxInv s₂.1.1.1 then min s₂.1.1.1.ro.2.2 q else q) q
    (fun s₁ s₂ d hI hlt => lorSim_step_coupled A hmode hinj q s₁ s₂ d hI (by
      simp only [ite_eq_left hI.idx] at hlt
      omega))
    (fun s d z hz => by
      by_cases hs : SlotIdxInv s.1.1.1
      · obtain ⟨hz1, hz2⟩ := lorSim_counter_le A q s d hs z hz
        simp only [ite_eq_left hs, ite_eq_left hz1]
        omega
      · simp only [ite_eq_right hs]
        split_ifs <;> omega) B q hB _ _ (lorSimRel_init A q)
    (by simp [linkSlotSimLor, KeyedGame.over, pkinitSlotSimProt, pInitK, linkKDF, SlotIdxInv])

end H3

section DH

open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)

variable {S W N Tm M VK SK Sig Sec Ct : Type} [Field S] [Fintype S]
  [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] [DecidableEq Ct] [Inhabited Sec] [Inhabited N]

/-- **The content step of part (c) for PKINIT over the group `G`**: under the key derivation of
RFC 8636 with injective requests, an adversary with at most `q` queries accepts in the right
world `linkSlotLor` as in `linkSlotSimLor`. This is the hypothesis `h3` of the theorems of
`SquareFinal`. -/
theorem pkinitDH_h3 (G : DHGroup S W) (A₀ : PkinitAlg S W N Tm M VK SK Sig Sec Ct)
    (hM : A₀.mode = .rfc8636) (hR : ReqInj (pkinitDHAlg G A₀)) :
    ∀ (q : ℕ) (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool),
      B.IsQueryBound q →
        (linkSlotLor (pkinitDHAlg G A₀) q).accept B =
          (linkSlotSimLor (pkinitDHAlg G A₀) q).accept B :=
  fun q B hB => H3.linkSlotLor_accept_eq_simLor (pkinitDHAlg G A₀) hM hR q B hB

end DH

end CatCrypt.Crypto.PKINIT
