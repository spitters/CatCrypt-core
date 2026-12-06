/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PKINIT.SquareCtxtLorH3Open

/-!
# PKINIT: the simulator on completed sessions

The activations of the simulator on a step of the linked copy that completes a session, by the
kind of the session (hidden, linked to its peer, exposed), and the coupling of the answer of
the KDC in the mode `draw` at a hidden session.

## Main results

* `driveP_completeL_hid`
* `driveP_completeL_link`
* `driveP_completeL_exp`
* `drawHid_answer_coupled`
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

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] [DecidableEq Ct] [Inhabited Sec]
  [Inhabited N] in
/-- A step of the linked copy that gives the session no new AK completes no session. -/
theorem completeL_of_newAK (u u' : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)) (x : Inst)
    (o : POut W N VK SK Sig Sec Ct) (h : newAK u u' x = none) :
    completeL u u' x o = ((u', none), .inr o) := by
  simp only [newAK] at h
  simp only [completeL, completeS, newAK, PRStT.withRo, PRStT.skel]
  split <;> grind

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] [DecidableEq Ct] [Inhabited Sec]
  [Inhabited N] in
/-- The answer of the simulator to a step of the linked copy reads the state before the step
only through its AK at the session. -/
theorem completeL_congr {s s' : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)} {x : Inst}
    (h : s.ak x = s'.ak x) (u : PRStT S W N Tm M VK SK Sec (LinkT W M Sec))
    (o : POut W N VK SK Sig Sec Ct) : completeL s u x o = completeL s' u x o := by
  simp only [completeL, completeS, newAK, PRStT.withRo, PRStT.skel, h]
  rfl

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] [DecidableEq Ct] [Inhabited Sec]
  [Inhabited N] in
/-- A step of the linked copy that leaves its state unchanged completes no session. -/
theorem completeL_self (u : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)) (x : Inst)
    (o : POut W N VK SK Sig Sec Ct) : completeL u u x o = ((u, none), .inr o) :=
  completeL_of_newAK u u x o (by
    unfold newAK
    split <;> simp_all [Option.isNone_iff_eq_none])

omit [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] [Inhabited Sec] in
/-- A session of the functionality without a key that is neither exposed nor has a completed
partner receives the fresh sample from `newKey` and from `newKeyUnlinked`. -/
theorem newKey_hid {F : St Sec} {x : Inst} {rF : Rec Sec} (hr : F.recs x = some rF)
    (hk : rF.key = none) (he : ¬ Exposed F x rF)
    (hp : ∀ p, F.recs (x.1, rF.peer) = some p → ¬ Partner x rF p) (k kf : Sec) :
    newKeyStep F x k kf = setRec F x { rF with key := some kf, status := .completed } ∧
      newKeyFreshStep F x k kf = setRec F x { rF with key := some kf, status := .completed } := by
  have hv : newKeyVal F x rF k kf = kf := by
    unfold newKeyVal
    simp only [he, ↓reduceIte]
    split
    · next p hp' => simp only [hp p hp', ↓reduceIte]
    · rfl
  constructor
  · simp [newKeyStep, hr, hk, hv, he]
  · simp [newKeyFreshStep, hr, hk, he]

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [DecidableEq Ct] [Inhabited N] [Inhabited Sec] in
/-- The activation of the simulator on a step of the linked copy that completes a session that
is not exposed: the functionality draws the fresh key, the stored output is answered. -/
theorem driveP_completeL_hid (u v : PRStT S W N Tm M VK SK Sec (LinkT W M Sec))
    (sid : SessionId) (pid : PartyId) (o : POut W N VK SK Sig Sec Ct) (F : St Sec) (a' : Sec)
    (r' : Rec Sec) (G : Sec → St Sec) (hu : (u.ak (sid, pid)).isNone = true)
    (hv : v.ak (sid, pid) = some a') (hr : v.st.recs (sid, pid) = some r')
    (hne : ¬ Exposed v.st (sid, pid) r')
    (hG : ∀ kf, newKeyStep F (sid, pid) a' kf = G kf ∧ newKeyFreshStep F (sid, pid) a' kf = G kf) :
    OracleGameUpToBad.driveP fStepP resFwd (finFwd (Messaging.SignalStackUC.fwdOut POut.ack)) 0
        (completeL u v (sid, pid) o).1 (liftPDec (completeL u v (sid, pid) o).2) F =
      (PMF.uniformFintype Sec).map fun kf => ((v, none), G kf, .inr o) := by
  have hc : completeL u v (sid, pid) o = ((v, some o), .inl (.inr
      (if (v.ak (sid, r'.peer)).all (· = a') then .newKey sid pid a'
        else .newKeyUnlinked sid pid a'))) := by
    have hn : newAK (u.skel.withRo ([], []) : PRStT S W N Tm M VK SK Sec (SlotT W M Sec))
        (v.skel.withRo ([], [])) (sid, pid) = some a' := by
      simp only [newAK]
      exact ite_eq_left hu |>.trans hv
    unfold completeL completeS
    rw [hn]
    unfold deliverS
    dsimp only
    rw [show (v.skel.withRo ([], []) : PRStT S W N Tm M VK SK Sec (SlotT W M Sec)).st.recs
       (sid, pid) = some r' from hr]
    dsimp only
    rw [ite_eq_right (show ¬ Exposed
      (v.skel.withRo ([], []) : PRStT S W N Tm M VK SK Sec (SlotT W M Sec)).st
      (sid, pid) r' from hne)]
    rfl
  rw [hc]
  split_ifs <;> simp only [liftPDec, OracleGameUpToBad.driveP, fStepP_newKey,
    fStepP_newKeyUnlinked, finFwd, Messaging.SignalStackUC.fwdOut, (hG _).1, (hG _).2,
    PMF.bind_map, Function.comp_def, PMF.pure_map] <;> exact PMF.bind_pure_comp _ _

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [DecidableEq Ct] [Inhabited N] [Inhabited Sec] in
/-- The activation of the simulator on a step of the linked copy that completes a session that
is not exposed and whose peer session holds the same AK in the copy: the functionality takes
`newKey`, whose result does not depend on the fresh key. -/
theorem driveP_completeL_link (u v : PRStT S W N Tm M VK SK Sec (LinkT W M Sec))
    (sid : SessionId) (pid : PartyId) (o : POut W N VK SK Sig Sec Ct) (F : St Sec) (a' : Sec)
    (r' : Rec Sec) (G : St Sec) (hu : (u.ak (sid, pid)).isNone = true)
    (hv : v.ak (sid, pid) = some a') (hr : v.st.recs (sid, pid) = some r')
    (hne : ¬ Exposed v.st (sid, pid) r') (hall : (v.ak (sid, r'.peer)).all (· = a') = true)
    (hG : ∀ kf, newKeyStep F (sid, pid) a' kf = G) :
    OracleGameUpToBad.driveP fStepP resFwd (finFwd (Messaging.SignalStackUC.fwdOut POut.ack)) 0
        (completeL u v (sid, pid) o).1 (liftPDec (completeL u v (sid, pid) o).2) F =
      PMF.pure ((v, none), G, .inr o) := by
  have hc : completeL u v (sid, pid) o = ((v, some o), .inl (.inr
      (if (v.ak (sid, r'.peer)).all (· = a') then .newKey sid pid a'
        else .newKeyUnlinked sid pid a'))) := by
    have hn : newAK (u.skel.withRo ([], []) : PRStT S W N Tm M VK SK Sec (SlotT W M Sec))
        (v.skel.withRo ([], [])) (sid, pid) = some a' := by
      simp only [newAK]
      exact ite_eq_left hu |>.trans hv
    unfold completeL completeS
    rw [hn]
    unfold deliverS
    dsimp only
    rw [show (v.skel.withRo ([], []) : PRStT S W N Tm M VK SK Sec (SlotT W M Sec)).st.recs
      (sid, pid) = some r' from hr]
    dsimp only
    rw [ite_eq_right (show ¬ Exposed (v.skel.withRo ([], []) :
      PRStT S W N Tm M VK SK Sec (SlotT W M Sec)).st (sid, pid) r' from hne)]
    rfl
  rw [hc, ite_eq_left hall]
  simp only [liftPDec, OracleGameUpToBad.driveP, fStepP_newKey, finFwd,
    Messaging.SignalStackUC.fwdOut, hG, PMF.bind_map, Function.comp_def, PMF.pure_map,
    PMF.bind_const]

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [DecidableEq Sec] [DecidableEq Ct] [Inhabited N] in
/-- The relation is kept when the slot world and the copy take the same table of the key
derivation. -/
theorem LorSimRel.roTab {u₁ u₂ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)}
    {w₁ w₂ : SealTab N Sec Ct × LorSess A} {F : St Sec}
    (hI : LorSimRel A (u₁, w₁) (((u₂, none), F), w₂)) (T : List (KInp W M × Sec)) :
    LorSimRel A ({ u₁ with ro := (T, u₂.ro.2) }, w₁)
      ((({ u₂ with ro := (T, u₂.ro.2) }, none), F), w₂) := by
  have hro : u₁.ro = u₂.ro := by
    have h := congrArg PRStT.ro hI.er
    exact h
  exact { hI with
    er := by
      have e := hI.er
      simp only [eraseK, PRStT.mk.injEq] at e ⊢
      grind
    tabAk := fun j e e' he he' i hi => hI.tabAk j e e' he he' i (by rw [hro]; exact hi) }

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [DecidableEq Ct] [Inhabited N] [Inhabited Sec] in
/-- The activation of the simulator on a step of the linked copy that completes an exposed
session: the functionality takes `newKey` with the AK of the copy, the stored output is
answered. -/
theorem driveP_completeL_exp (u v : PRStT S W N Tm M VK SK Sec (LinkT W M Sec))
    (sid : SessionId) (pid : PartyId) (o : POut W N VK SK Sig Sec Ct) (F : St Sec) (a : Sec)
    (r' : Rec Sec) (G : St Sec) (hu : (u.ak (sid, pid)).isNone = true)
    (hv : v.ak (sid, pid) = some a) (hr : v.st.recs (sid, pid) = some r')
    (hex : Exposed v.st (sid, pid) r') (hG : ∀ kf, newKeyStep F (sid, pid) a kf = G) :
    OracleGameUpToBad.driveP fStepP resFwd (finFwd (Messaging.SignalStackUC.fwdOut POut.ack)) 0
        (completeL u v (sid, pid) o).1 (liftPDec (completeL u v (sid, pid) o).2) F =
      PMF.pure ((v, none), G, .inr o) := by
  have hc : completeL u v (sid, pid) o = ((v, some o), .inl (.inr (.newKey sid pid a))) := by
    have hn : newAK (u.skel.withRo ([], []) : PRStT S W N Tm M VK SK Sec (SlotT W M Sec))
        (v.skel.withRo ([], [])) (sid, pid) = some a := by
      simp only [newAK]
      exact ite_eq_left hu |>.trans hv
    unfold completeL completeS
    rw [hn]
    unfold deliverS
    dsimp only
    rw [show (v.skel.withRo ([], []) : PRStT S W N Tm M VK SK Sec (SlotT W M Sec)).st.recs
      (sid, pid) = some r' from hr]
    dsimp only
    rw [ite_eq_left (show Exposed (v.skel.withRo ([], []) :
      PRStT S W N Tm M VK SK Sec (SlotT W M Sec)).st (sid, pid) r' from hex)]
  rw [hc]
  simp only [liftPDec, OracleGameUpToBad.driveP, fStepP_newKey, finFwd,
    Messaging.SignalStackUC.fwdOut, hG, PMF.bind_map, Function.comp_def, PMF.pure_map,
    PMF.bind_const]

omit [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] [Inhabited Sec] in
/-- `newKey` at an exposed session without a key gives it the adversary key and marks it
compromised. -/
theorem newKey_exp {F : St Sec} {x : Inst} {rF : Rec Sec} (hF : F.recs x = some rF)
    (hk : rF.key = none) (hex : Exposed F x rF) (a kf : Sec) :
    newKeyStep F x a kf = setRec F x { rF with status := .compromised, key := some a } := by
  simp [newKeyStep, newKeyVal, hF, hk, hex]

omit [DecidableEq Ct] [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N]
  [DecidableEq Tm] [DecidableEq M] [DecidableEq W] [DecidableEq Sec] [Inhabited N] in
/-- The record of the functionality at a hidden KDC session of the copy without a key: fresh,
without a key, not exposed and without a completed partner. -/
theorem hid_F {u₁ u₂ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)}
    {w₁ w₂ : SealTab N Sec Ct × LorSess A} {F : St Sec} {x : Inst} {r : Rec Sec}
    (hI : LorSimRel A (u₁, w₁) (((u₂, none), F), w₂)) (hr : u₂.st.recs x = some r)
    (hkey : r.key = none) (hp : u₂.st.corrupt r.peer = false) (hk : u₂.st.corrupt x.2 = false)
    (hrole : r.role = .responder) :
    ∃ rF, F.recs x = some rF ∧ rF.peer = r.peer ∧ rF.role = r.role ∧ rF.key = none ∧
      rF.status = .fresh ∧ ¬ Exposed F x rF ∧
      ∀ p, F.recs (x.1, rF.peer) = some p → ¬ Partner x rF p := by
  have hr₁ : ∃ r₁, u₁.st.recs x = some r₁ ∧
      Rec.mapKey (fun _ => (default : Sec)) r₁ = Rec.mapKey (fun _ => default) r := by
    have h := recs_of_eraseK hI.er x
    rw [hr] at h
    rcases h1 : u₁.st.recs x with _ | r₁
    · simp [h1] at h
    · exact ⟨r₁, rfl, by simpa [h1] using h⟩
  obtain ⟨r₁, hr₁, hmk⟩ := hr₁
  have hkey₁ : r₁.key = none := by
    have h' := congrArg (fun r => r.key.isNone) hmk
    simp only [Rec.mapKey, Option.isNone_map, hkey, Option.isNone_none] at h'
    simpa using h'
  have hpe : r₁.peer = r.peer := by
    have h' := congrArg (fun r => r.peer) hmk
    simpa [Rec.mapKey] using h'
  have hrl : r₁.role = r.role := by
    have h' := congrArg (fun r => r.role) hmk
    simpa [Rec.mapKey] using h'
  have hco : u₁.st.corrupt = u₂.st.corrupt := by
    have h := congrArg (fun v => v.st.corrupt) hI.er
    exact h
  have hfr := hI.frecs x
  rcases hF : F.recs x with _ | rF
  · simp [hF, hr₁] at hfr
  simp only [hF, hr₁, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfr
  have hFk : rF.key = none := by
    have h := hI.fkey x
    simpa [keyOf, hF, hr₁, hkey₁] using h
  have hFs : rF.status = .fresh := (hI.fstatus x rF hF).2 hFk
  have hFc : F.corrupt = u₂.st.corrupt := hI.fcorrupt.trans hco
  refine ⟨rF, rfl, hfr.1.trans hpe, hfr.2.trans hrl, hFk, hFs, ?_, ?_⟩
  · simp [Exposed, hFc, hk, hfr.1, hpe, hp, hFs]
  · intro p hpF hP
    obtain ⟨hpp, hprl, hpst⟩ := hP
    have hinit : p.role = .initiator := by
      rw [hfr.2, hrl, hrole] at hprl
      cases h : p.role <;> simp_all
    obtain ⟨⟨p', hp', hP', -⟩, -⟩ := hI.hiddenInit _ p hpF hpst hinit
    rw [hpp] at hp'
    simp only [Prod.mk.eta, hF, Option.some.injEq] at hp'
    subst hp'
    simp [Partner, hFs] at hP'

omit [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm] in
/-- The answer of a hidden KDC session in the mode `draw`: the slot world seals under a new slot
with a uniform AK, the copy completes the session in the functionality with a uniform key. -/
theorem drawHid_answer_coupled (q : ℕ) (u₁ u₂ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec))
    (w₁ w₂ : SealTab N Sec Ct × LorSess A) (F : St Sec) (sid : SessionId) (pid : PartyId)
    (r : Rec Sec) (t : Tm) (n1 n2 : N) (X : W) (σ : Sig) (lk : VK × SK)
    (hI : LorSimRel A (u₁, w₁) (((u₂, none), F), w₂)) (hlt : u₂.ro.2.2 < q)
    (hl₁ : u₁.ltK pid = some lk) (hl₂ : u₂.ltK pid = some lk)
    (hr : u₂.st.recs (sid, pid) = some r) (hrole : r.role = .responder) (hkey : r.key = none)
    (hak : u₂.ak (sid, pid) = none) (hp : u₂.st.corrupt r.peer = false)
    (hk : u₂.st.corrupt pid = false) (hst : r.status = .fresh) :
    Coupled
      (PMF.map (fun x => (x.1.2, x.1.1, x.2)) (OracleAdv.run (sealO A q)
        ((lkdcAnswer A .draw u₁ (sid, pid) r t n1 n2 X σ).bind fun p =>
          .ret (p.2, Sum.inr p.1)) w₁))
      (PMF.map (fun x => (x.1.2, x.1.1, x.2)) (OracleAdv.run (sealO A q)
        (((lkdcAnswer A .draw u₂ (sid, pid) r t n1 n2 X σ).bind fun p =>
            .ret (completeL u₂ p.2 (sid, pid) p.1)).bind fun q =>
          .rand (OracleGameUpToBad.driveP fStepP resFwd
            (finFwd (Messaging.SignalStackUC.fwdOut POut.ack)) 0 q.1 (liftPDec q.2) F)
            fun p => .ret ((p.1, p.2.1), p.2.2)) w₂))
      fun z₁ z₂ => z₁.1 = z₂.1 ∧ LorSimRel A z₁.2 z₂.2 := by
  have hro : u₁.ro = u₂.ro := by
    have h := congrArg PRStT.ro hI.er
    exact h
  have hj : w₁.1 u₂.ro.2.2 = none := hI.tabNone _ le_rfl
  simp only [lkdcAnswer, ltKAt, hl₁, hl₂, linkDerive, linkNew, linkSeal, OracleAdv.bind,
    OracleAdv.run_rand, OracleAdv.run_query, PMF.pure_bind, PMF.map_bind, hro]
  have hj₂ : w₂.1 u₂.ro.2.2 = none := by
    have h := hI.tab u₂.ro.2.2
    rw [hj] at h
    simpa using h.symm
  have hs : w₁.2 = w₂.2 := hI.sess
  simp only [sealO_enc_none A q w₁ u₂.ro.2.2 hlt _ hj, sealO_enc_none A q w₂ u₂.ro.2.2 hlt _ hj₂,
    PMF.bind_map, hs]
  refine coupled_bind (coupled_same _) fun y y' hy => ?_
  subst hy
  refine coupled_bind (coupled_same _) fun σk σk' hσ => ?_
  subst hσ
  refine coupled_bind_right fun a' => ?_
  rw [PMF.bind_comm]
  refine coupled_bind (coupled_same _) fun e e' he => ?_
  subst he
  obtain ⟨_ | ct, m'⟩ := e
  · simp only [Function.comp_apply, Option.map, lkdcOut, OracleAdv.bind, OracleAdv.run_ret,
      OracleAdv.run_rand, PMF.pure_map, PMF.bind_const]
    rw [completeL_of_newAK _ _ _ _ (by simp [newAK, hak])]
    simp only [liftPDec, OracleGameUpToBad.driveP, PMF.pure_bind, PMF.pure_map]
    refine coupled_pure ⟨rfl, ?_⟩
    have hca : u₁.cache = u₂.cache := by
      have h := congrArg PRStT.cache hI.er
      exact h
    exact hI.sealNone A hj _ _ (by rw [hca]) _ m'
  · simp only [Function.comp_apply, Option.map, lkdcOut, OracleAdv.bind, OracleAdv.run_ret,
      OracleAdv.run_rand, PMF.pure_map]
    obtain ⟨rF, hF, hFp, hFr, hFk, hFs, hFe, hFP⟩ := hid_F A hI hr hkey hp hk hrole
    rw [driveP_completeL_hid u₂ _ sid pid _ F a' { r with key := some a' }
      (fun kf => setRec F (sid, pid) { rF with key := some kf, status := .completed })
      (by simp [hak]) ?_ ?_ ?_ fun kf => newKey_hid hF hFk hFe hFP a' kf]
    · simp only [PMF.bind_map, Function.comp_def, PMF.map_bind, PMF.pure_map]
      refine coupled_bind (coupled_same _) fun a kf hakf => ?_
      subst hakf
      refine coupled_pure ⟨rfl, ?_⟩
      have hca : u₁.cache = u₂.cache := by
        have h := congrArg PRStT.cache hI.er
        exact h
      exact hI.sealSome A hr hrole hkey hak hp hk hst hF hFp hFr hFs _ _ (by rw [hca]) _ n1 _ _ σ _
        a a' ct m'
    · simp [setKeyAK]
    · simp [setKeyAK, signedK, hr, setRec]
    · simp [Exposed, setKeyAK, signedK, hr, setRec, hk, hp, hst]

end H3

end CatCrypt.Crypto.PKINIT
