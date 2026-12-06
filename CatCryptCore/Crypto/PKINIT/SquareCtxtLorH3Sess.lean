/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PKINIT.SquareCtxtLorH3Find

/-!
# PKINIT: the counter, sessions and the steps without derivation

The bound of the slot counter of the simulated right world, the relation `LorSimRel` after a
corruption and after a new session, and the couplings of the honest steps and of the steps that
derive no key.

## Main results

* `lorSim_counter_le`
* `LorSimRel.corrupt`
* `LorSimRel.addSession`
* `lorSim_hon_coupled`
* `lorSim_nonDeriv_coupled`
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

/-- A step of the simulated right world from a state whose slots are below the counter keeps
the slots below the counter and raises the counter of the copy by at most one. -/
theorem lorSim_counter_le (q : ℕ) (s : LorSimSt A) (d : POEv W N Tm M Sig Ct)
    (hu : SlotIdxInv s.1.1.1) : ∀ z ∈ ((linkSlotSimLor A q).oracle () s d).support,
      SlotIdxInv z.2.1.1.1 ∧ z.2.1.1.1.ro.2.2 ≤ s.1.1.1.ro.2.2 + 1 := by
  intro z hz
  simp only [linkSlotSimLor, KeyedGame.over, OracleAdv.simOracle, PMF.support_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  exact ProgSat.mem_support (pkinitSlotSimProt_progSat A s.1 d hu) _ s.2 x hx

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [DecidableEq Sec] [DecidableEq Ct]
  [Inhabited N] in
omit [Fintype Sec] [Nonempty Sec] in
/-- States with equal erasures have a session key at the same sessions. -/
theorem keyOf_isSome_of_eraseK {T : Type} {u₁ u₂ : PRStT S W N Tm M VK SK Sec T}
    (h : eraseK u₁ = eraseK u₂) (x : Inst) :
    (keyOf u₁.st x).isSome = (keyOf u₂.st x).isSome := by
  have h' := congrArg (fun v => keyOf v.st x) h
  simp only [eraseK, keyOf_mapKey] at h'
  rcases h₁ : keyOf u₁.st x <;> rcases h₂ : keyOf u₂.st x <;> simp_all

omit [DecidableEq Ct] [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N]
  [DecidableEq Tm] [DecidableEq M] [DecidableEq W] [DecidableEq Sec] [Inhabited N] in
/-- Without a refusal of `corrupt pid`, `pid` is neither the party nor the peer of a completed
session of the functionality whose peer session has no key. -/
theorem LorSimRel.ne_of_not_pending {u₁ u₂ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)}
    {w₁ w₂ : SealTab N Sec Ct × LorSess A} {o : Option (POut W N VK SK Sig Sec Ct)} {F : St Sec}
    (hI : LorSimRel A (u₁, w₁) (((u₂, o), F), w₂)) {pid : PartyId} (hP : Pending u₂ pid = false)
    {x : Inst} {r : Rec Sec} (hr : F.recs x = some r) (hc : r.status = .completed)
    (hk : keyOf F (x.1, r.peer) = none) : x.2 ≠ pid ∧ r.peer ≠ pid := by
  have hFk : (keyOf F x).isSome := by
    rcases hrk : r.key with _ | a
    · have := (hI.fstatus x r hr).2 hrk
      rw [hc] at this
      cases this
    · simp [keyOf, hr, hrk]
  have h1 : (keyOf u₂.st x).isSome := by
    rw [← keyOf_isSome_of_eraseK hI.er, ← hI.fkey]
    exact hFk
  have hf := hI.frecs x
  have he := recs_of_eraseK hI.er x
  rw [hr] at hf
  obtain ⟨r₂, h2, hpe⟩ : ∃ r₂, u₂.st.recs x = some r₂ ∧ r₂.peer = r.peer := by
    rcases h2 : u₂.st.recs x with _ | r₂
    · simp [keyOf, h2] at h1
    rcases h1' : u₁.st.recs x with _ | r₁
    · simp [h1'] at hf
    rw [h1', h2] at he
    simp only [h1', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf he
    refine ⟨r₂, rfl, ?_⟩
    have := congrArg Rec.peer he
    simp only [Rec.mapKey] at this
    rw [← this, hf.1]
  have h3 : (keyOf u₂.st (x.1, r₂.peer)).isNone := by
    have := keyOf_isSome_of_eraseK hI.er (x.1, r.peer)
    rw [← hI.fkey, hk] at this
    rw [hpe]
    simpa using this.symm
  have h1k : r₂.key.isSome := by simpa [keyOf, h2] using h1
  obtain ⟨n, hn, hn1, hn2⟩ := hI.notice x (by simp [h2])
  have hn' := List.any_eq_false.1 hP n hn
  have hx : (n.sid, n.pid) = x := by rw [hn1, hn2]
  rw [hx, h2] at hn'
  simp only [h1k, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, not_and] at hn'
  rw [← hn1] at h3
  constructor
  · intro h
    exact hn' (Or.inl (hn2.trans h)) h3
  · intro h
    exact hn' (Or.inr (hpe.trans h)) h3

omit [DecidableEq Ct] [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N]
  [DecidableEq Tm] [DecidableEq M] [DecidableEq W] [DecidableEq Sec] [Inhabited N] in
/-- The relation is kept by `corrupt pid` at a party whose corruption is not refused. -/
theorem LorSimRel.corrupt {u₁ u₂ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)}
    {w₁ w₂ : SealTab N Sec Ct × LorSess A} {F : St Sec}
    (hI : LorSimRel A (u₁, w₁) (((u₂, none), F), w₂)) (pid : PartyId)
    (hP : Pending u₂ pid = false) :
    LorSimRel A ({ u₁ with st := corruptStep u₁.st pid }, w₁)
      ((({ u₂ with st := corruptStep u₂.st pid }, none), corruptStep F pid), w₂) :=
  { hI with
    er := by
      have e := hI.er
      simp only [eraseK, PRStT.mk.injEq] at e ⊢
      refine ⟨?_, e.2⟩
      rw [← corruptStep_mapKey, ← corruptStep_mapKey, e.1]
    fcorrupt := by
      change Function.update F.corrupt pid true = Function.update u₁.st.corrupt pid true
      rw [hI.fcorrupt]
    hidden := fun x r hr hc hk => by
      obtain ⟨h1, h2⟩ := LorSimRel.ne_of_not_pending A hI hP hr hc hk
      have := hI.hidden x r hr hc hk
      simp only [corruptStep, Function.update_of_ne h1, Function.update_of_ne h2]
      exact this
    fcompr := fun x r hr hs => by
      rcases hI.fcompr x r hr hs with h | h
      · left
        simp only [corruptStep, Function.update_apply]
        split_ifs <;> simp_all
      · right
        simp only [corruptStep, Function.update_apply]
        split_ifs <;> simp_all }

omit [DecidableEq Sec] [Inhabited Sec] in
/-- The honest port of the functionality is deterministic. -/
theorem fStepP_hon (F : St Sec) (h : HEv) :
    fStepP F (.inl h) = PMF.pure ((honStep F h).1, .inl (honStep F h).2) := by
  unfold fStepP
  refine AKE.X3DHSquareHops.pmf_eq_of_eq_liftPMF _ ?_
  simp only [F_AKEImp, F_AKEImpK, Sys.ofPorts_step_inl, honSys]
  rw [← liftPMF_pure]
  exact SPComp.map_pure _ _

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] [DecidableEq Ct]
  [Inhabited N] in
/-- Erasing the keys commutes with `addSession`. -/
theorem eraseK_addSession {T : Type} (u : PRStT S W N Tm M VK SK Sec T) (x : Inst)
    (peer : PartyId) (role : Role) :
    eraseK ({ u with st := addSession u.st x peer role } : PRStT S W N Tm M VK SK Sec T) =
      ({ eraseK u with st := addSession (eraseK u).st x peer role } :
        PRStT S W N Tm M VK SK Sec T) := by
  simp only [eraseK, addSession_mapKey]

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] [DecidableEq Ct]
  [Inhabited Sec] [Inhabited N] in
/-- A new session without a key keeps the keys of all sessions. -/
theorem keyOf_newRec (t t' : St Sec) (x y : Inst) (peer : PartyId) (role : Role)
    (hx : t.recs x = none)
    (ht : t'.recs = Function.update t.recs x (some ⟨peer, role, .fresh, none⟩)) :
    keyOf t' y = keyOf t y := by
  by_cases hy : y = x
  · subst hy
    simp [keyOf, hx, ht]
  · simp [keyOf, ht, Function.update_of_ne hy]

omit [DecidableEq Ct] [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N]
  [DecidableEq Tm] [DecidableEq M] [DecidableEq W] [DecidableEq Sec] [Inhabited N] in
/-- `newSession` at a session without a record keeps the relation. -/
theorem LorSimRel.addSession {u₁ u₂ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)}
    {w₁ w₂ : SealTab N Sec Ct × LorSess A} {F : St Sec}
    (hI : LorSimRel A (u₁, w₁) (((u₂, none), F), w₂)) (x : Inst) (peer : PartyId) (role : Role)
    (hr : u₂.st.recs x = none) :
    LorSimRel A ({ u₁ with st := FAKE.addSession u₁.st x peer role }, w₁)
      ((({ u₂ with st := FAKE.addSession u₂.st x peer role }, none),
        FAKE.addSession F x peer role), w₂) := by
  have hr₁ : u₁.st.recs x = none := by
    have h := recs_of_eraseK hI.er x
    rw [hr] at h
    simpa using h
  have hF : F.recs x = none := by
    have h := hI.frecs x
    rw [hr₁] at h
    simpa using h
  have ha₁ : u₁.ak x = none := by
    rw [← (hI.keyAk x).1]
    simp [keyOf, hr₁]
  have ha₂ : u₂.ak x = none := by
    rw [← (hI.keyAk x).2]
    simp [keyOf, hr]
  have her : eraseK (W := W) { u₁ with st := FAKE.addSession u₁.st x peer role } =
      eraseK (W := W) { u₂ with st := FAKE.addSession u₂.st x peer role } := by
    rw [eraseK_addSession, eraseK_addSession, hI.er]
  have hk₁ : ∀ y, keyOf (FAKE.addSession u₁.st x peer role) y = keyOf u₁.st y := fun y =>
    keyOf_newRec _ _ x y peer role hr₁ (by rw [AKE.X3DHSquareHops.addSession_of_isNone hr₁])
  have hk₂ : ∀ y, keyOf (FAKE.addSession u₂.st x peer role) y = keyOf u₂.st y := fun y =>
    keyOf_newRec _ _ x y peer role hr (by rw [AKE.X3DHSquareHops.addSession_of_isNone hr])
  have hkF : ∀ y, keyOf (FAKE.addSession F x peer role) y = keyOf F y := fun y =>
    keyOf_newRec _ _ x y peer role hF (by rw [AKE.X3DHSquareHops.addSession_of_isNone hF])
  rw [AKE.X3DHSquareHops.addSession_of_isNone hr₁, AKE.X3DHSquareHops.addSession_of_isNone hr,
    AKE.X3DHSquareHops.addSession_of_isNone hF] at *
  exact
  { sess := hI.sess
    op := rfl
    er := her
    idx := hI.idx
    sfresh := by
      intro y r h
      by_cases hy : y = x
      · subst hy
        simp only [Function.update_self, Option.some.injEq] at h
        rw [← h]
      · simp only [Function.update_of_ne hy] at h
        exact hI.sfresh y r h
    fcorrupt := hI.fcorrupt
    frecs := by
      intro y
      by_cases hy : y = x
      · subst hy
        simp
      · simp only [Function.update_of_ne hy]
        exact hI.frecs y
    keyAk := by
      intro y
      simp only [hk₁, hk₂]
      exact hI.keyAk y
    fkey := by
      intro y
      simp only [hkF, hk₁]
      exact hI.fkey y
    fstatus := by
      intro y r h
      by_cases hy : y = x
      · subst hy
        simp only [Function.update_self, Option.some.injEq] at h
        rw [← h]
        simp
      · simp only [Function.update_of_ne hy] at h
        exact hI.fstatus y r h
    akOff := by
      intro y hy'
      by_cases hy : y = x
      · subst hy
        rw [ha₁, ha₂]
      · refine hI.akOff y fun r h => hy' r ?_
        simp only [Function.update_of_ne hy]
        exact h
    hidden := by
      intro y r h hc hkey
      by_cases hy : y = x
      · subst hy
        simp only [Function.update_self, Option.some.injEq] at h
        rw [← h] at hc
        simp at hc
      · simp only [Function.update_of_ne hy] at h
        simp only [hkF] at hkey
        exact hI.hidden y r h hc hkey
    hiddenInit := by
      intro y r h hc hrole
      by_cases hy : y = x
      · subst hy
        simp only [Function.update_self, Option.some.injEq] at h
        rw [← h] at hc
        simp at hc
      · simp only [Function.update_of_ne hy] at h
        obtain ⟨⟨p, hp, hpar, hpk⟩, hak⟩ := hI.hiddenInit y r h hc hrole
        have hne : (y.1, r.peer) ≠ x := by
          rintro rfl
          rw [hF] at hp
          exact absurd hp (by simp)
        exact ⟨⟨p, by simp only [Function.update_of_ne hne]; exact hp, hpar, hpk⟩, hak⟩
    tab := hI.tab
    tabNone := hI.tabNone
    tabAk := by
      intro j e e' h1 h2 i hi
      obtain ⟨sid, kk, c, n1, a, σ, rp, Z, h1', h2', h3', r, hr', hp, hro⟩ :=
        hI.tabAk j e e' h1 h2 i hi
      have hne : (sid, kk) ≠ x := by
        rintro rfl
        rw [hr₁] at hr'
        exact absurd hr' (by simp)
      exact ⟨sid, kk, c, n1, a, σ, rp, Z, h1', h2', h3', r,
        by simp only [Function.update_of_ne hne]; exact hr', hp, hro⟩
    fcompr := by
      intro y r h hc
      by_cases hy : y = x
      · subst hy
        simp only [Function.update_self, Option.some.injEq] at h
        rw [← h] at hc
        simp at hc
      · simp only [Function.update_of_ne hy] at h
        exact hI.fcompr y r h hc
    cliReq := by
      intro y r xs n1 n2 rq h hc
      by_cases hy : y = x
      · subst hy
        have h' := hI.cliRec y (by rw [hc]; rfl)
        rw [hr₁] at h'
        exact absurd h' (by simp)
      · simp only [Function.update_of_ne hy] at h
        exact hI.cliReq y r xs n1 n2 rq h hc
    uniq := hI.uniq
    notice := by
      intro y hy'
      by_cases hy : y = x
      · subst hy
        exact ⟨⟨y.1, y.2, peer, role⟩, by simp, rfl, rfl⟩
      · simp only [Function.update_of_ne hy] at hy'
        obtain ⟨n, hn, h1, h2⟩ := hI.notice y hy'
        exact ⟨n, List.mem_append_left _ hn, h1, h2⟩
    cliRec := by
      intro y hy'
      by_cases hy : y = x
      · subst hy
        simp
      · simp only [Function.update_of_ne hy]
        exact hI.cliRec y hy' }

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [DecidableEq Sec] [DecidableEq Ct] [Inhabited N] in
/-- The relation is kept when the slot world and the copy move the notice cursor alike. -/
theorem LorSimRel.cursor {u₁ u₂ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)}
    {w₁ w₂ : SealTab N Sec Ct × LorSess A} {F : St Sec}
    (hI : LorSimRel A (u₁, w₁) (((u₂, none), F), w₂)) (c : ℕ) :
    LorSimRel A ({ u₁ with st := { u₁.st with cursor := c } }, w₁)
      ((({ u₂ with st := { u₂.st with cursor := c } }, none), F), w₂) :=
  { hI with
    er := by
      have e := hI.er
      simp only [eraseK, PRStT.mk.injEq, St.mapKey, St.mk.injEq] at e ⊢
      grind }

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [DecidableEq Sec] [DecidableEq Ct] [Inhabited N] in
/-- The relation is kept when the slot world and the copy take the same client states and
client logs, provided the new client states satisfy `cliReq` and `cliRec`. -/
theorem LorSimRel.cliLog {u₁ u₂ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)}
    {w₁ w₂ : SealTab N Sec Ct × LorSess A} {F : St Sec}
    (hI : LorSimRel A (u₁, w₁) (((u₂, none), F), w₂)) (C : type_of% u₁.cli)
    (Lg : type_of% u₁.logC)
    (hreq : ∀ x r xs n1 n2 rq, u₁.st.recs x = some r → C x = some (xs, n1, n2, rq) →
      ∃ (a : M) (σ : Sig), rq = A.asReq (A.body x.1 x.2 r.peer n1) a σ)
    (hrec : ∀ x, (C x).isSome → (u₁.st.recs x).isSome) :
    LorSimRel A ({ u₁ with cli := C, logC := Lg }, w₁)
      ((({ u₂ with cli := C, logC := Lg }, none), F), w₂) :=
  { hI with
    er := by
      have e := hI.er
      simp only [eraseK, PRStT.mk.injEq] at e ⊢
      grind
    cliReq := hreq
    cliRec := hrec }

omit [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W] [DecidableEq Sec]
  [DecidableEq Ct] [Inhabited N] in
/-- `asReq` at two related states: equal answers and related states. -/
theorem lorSim_asReq_coupled {u₁ u₂ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)}
    {w₁ w₂ : SealTab N Sec Ct × LorSess A} {F : St Sec}
    (hI : LorSimRel A (u₁, w₁) (((u₂, none), F), w₂)) (x : Inst) (tm : Tm) :
    Coupled (asReqStep (Ct := Ct) A u₁ x tm) (asReqStep (Ct := Ct) A u₂ x tm) fun z₁ z₂ =>
      z₁.1 = z₂.1 ∧ LorSimRel A (z₁.2, w₁) (((z₂.2, none), F), w₂) := by
  have h := recs_of_eraseK hI.er x
  have hcli : u₁.cli = u₂.cli := by
    have h := congrArg PRStT.cli hI.er
    exact h
  have hlog : u₁.logC = u₂.logC := by
    have h := congrArg PRStT.logC hI.er
    exact h
  have hC : u₁.ltC = u₂.ltC := by
    have h := congrArg PRStT.ltC hI.er
    exact h
  rcases hr : u₂.st.recs x with _ | r
  · have hr₁ : u₁.st.recs x = none := by
      rw [hr] at h
      simpa using h
    simp only [asReqStep, hr, hr₁]
    exact coupled_pure ⟨rfl, hI⟩
  rcases hr₁ : u₁.st.recs x with _ | r₁
  · rw [hr, hr₁] at h
    simp at h
  rw [hr, hr₁] at h
  simp only [Option.map_some, Option.some.injEq] at h
  have hpeer : r₁.peer = r.peer := by
    have := congrArg Rec.peer h
    simpa [Rec.mapKey] using this
  have hrole : r₁.role = r.role := by
    have := congrArg Rec.role h
    simpa [Rec.mapKey] using this
  have hkey : r₁.key.isNone = r.key.isNone := by
    have := congrArg (fun r => r.key.isNone) h
    simpa [Rec.mapKey] using this
  simp only [asReqStep, hr, hr₁, hpeer, hrole, hkey]
  rw [hcli]
  split_ifs with hc
  · refine coupled_bind (ltCAt_coupled A u₁ u₂ hC x.2) fun ⟨l₁, v₁⟩ ⟨l₂, v₂⟩ hl => ?_
    obtain ⟨h1, h2, h3⟩ := hl
    simp only at h1 h2 h3
    subst h1 h2 h3
    refine coupled_bind (coupled_same _) fun xs xs' hx => ?_
    subst hx
    refine coupled_bind (coupled_same _) fun n1 n1' hn => ?_
    subst hn
    refine coupled_bind (coupled_same _) fun n2 n2' hn => ?_
    subst hn
    refine coupled_map _ _ ((coupled_same _).mono fun σ σ' hs => ?_)
    subst hs
    refine ⟨rfl, ?_⟩
    rw [← hC, ← hlog, ← hcli]
    refine (hI.ltC A _).cliLog A _ _ ?_ ?_
    · intro y r' xs' n1' n2' rq hy hcy
      by_cases hxy : y = x
      · subst hxy
        rw [hr₁] at hy
        simp only [Option.some.injEq] at hy
        subst hy
        simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hcy
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hcy
        exact ⟨_, _, by rw [hpeer]⟩
      · simp only [Function.update_of_ne hxy] at hcy
        exact hI.cliReq y r' xs' n1' n2' rq hy hcy
    · intro y hy
      by_cases hxy : y = x
      · subst hxy
        simp [hr₁]
      · simp only [Function.update_of_ne hxy] at hy
        exact hI.cliRec y hy
  · exact coupled_pure ⟨rfl, hI⟩

/-- The honest port: `newSession` adds the record in the three states, `getKey` reads equal
keys by `LorSimRel.fkey`. -/
theorem lorSim_hon_coupled (q : ℕ) (s₁ : LorSt A) (s₂ : LorSimSt A) (h : HEv)
    (hI : LorSimRel A s₁ s₂) :
    Coupled ((linkSlotLor A q).oracle () s₁ (.inl h)) ((linkSlotSimLor A q).oracle () s₂ (.inl h))
      fun z₁ z₂ => z₁.1 = z₂.1 ∧ LorSimRel A z₁.2 z₂.2 := by
  rw [linkSlotLor_oracle, linkSlotSimLor_oracle]
  obtain ⟨⟨⟨u₂, o₂⟩, F⟩, w₂⟩ := s₂
  obtain rfl : o₂ = none := hI.op
  obtain ⟨u₁, w₁⟩ := s₁
  rcases h with ⟨sid, pid, peer, role⟩ | ⟨sid, pid⟩
  · have hr₁ : (u₁.st.recs (sid, pid)).isNone = (u₂.st.recs (sid, pid)).isNone := by
      have h := recs_of_eraseK hI.er (sid, pid)
      rcases h₁ : u₁.st.recs (sid, pid) <;> rcases h₂ : u₂.st.recs (sid, pid) <;>
        simp_all
    simp only [pkinitSlotProt, pkinitSlotSimProt, simCoreL, realHonK, OracleAdv.bind,
      OracleAdv.run_rand, OracleAdv.run_ret, PMF.map_bind, hr₁,
      linkKDF, PMF.pure_map]
    rcases hr : u₂.st.recs (sid, pid) with _ | r
    · simp only [Option.isNone_none, ite_true, PMF.pure_bind, PMF.pure_map, liftPDec,
        OracleGameUpToBad.driveP, fStepP_hon, honStep, finFwd, Messaging.SignalStackUC.fwdOut]
      exact coupled_pure ⟨rfl, hI.addSession A (sid, pid) peer role hr⟩
    · have hF : (F.recs (sid, pid)).isSome = true := by
        have h := hI.frecs (sid, pid)
        have h' := recs_of_eraseK hI.er (sid, pid)
        rw [hr] at h'
        rcases h₁ : u₁.st.recs (sid, pid) <;> rcases h₂ : F.recs (sid, pid) <;> simp_all
      simp only [Option.isNone_some, Bool.false_eq_true, ite_false, PMF.pure_bind, PMF.pure_map,
        liftPDec, OracleGameUpToBad.driveP, fStepP_hon, honStep, finFwd,
        Messaging.SignalStackUC.fwdOut, AKE.X3DHSquareHops.addSession_of_isSome hF]
      exact coupled_pure ⟨rfl, hI⟩
  · simp only [pkinitSlotProt, pkinitSlotSimProt, simCoreL, realHonK, OracleAdv.bind,
      OracleAdv.run_rand, OracleAdv.run_ret,
      PMF.pure_bind, PMF.pure_map, liftPDec, OracleGameUpToBad.driveP, fStepP_hon, honStep,
      finFwd, Messaging.SignalStackUC.fwdOut]
    refine coupled_pure ⟨?_, hI⟩
    simp only [hI.fkey]

/-- The adversary events off the derivations and off `corrupt`. -/
theorem lorSim_nonDeriv_coupled (q : ℕ) (s₁ : LorSt A) (s₂ : LorSimSt A)
    (e : PEv W N Tm M Sig Ct) (he : derivEv e = false) (hc : ∀ pid, e ≠ .corrupt pid)
    (hI : LorSimRel A s₁ s₂) :
    Coupled ((linkSlotLor A q).oracle () s₁ (.inr e)) ((linkSlotSimLor A q).oracle () s₂ (.inr e))
      fun z₁ z₂ => z₁.1 = z₂.1 ∧ LorSimRel A z₁.2 z₂.2 := by
  rw [linkSlotLor_oracle, linkSlotSimLor_oracle]
  obtain ⟨⟨⟨u₂, o₂⟩, F⟩, w₂⟩ := s₂
  obtain rfl : o₂ = none := hI.op
  obtain ⟨u₁, w₁⟩ := s₁
  have hlk := linkAdv_of_not_deriv A u₁ e he
  cases e with
  | corrupt pid => exact absurd rfl (hc pid)
  | kdcRecv => simp [derivEv] at he
  | cliRecv => simp [derivEv] at he
  | idle =>
    simp only [pkinitSlotProt, pkinitSlotSimProt, simCoreL, hlk, realAdvK, OracleAdv.bind,
      OracleAdv.run_rand, OracleAdv.run_ret,
      PMF.pure_bind, PMF.pure_map, liftPDec, OracleGameUpToBad.driveP]
    exact coupled_pure ⟨rfl, hI⟩
  | poll =>
    simp only [pkinitSlotProt, pkinitSlotSimProt, simCoreL, hlk, realAdvK, OracleAdv.bind,
      OracleAdv.run_rand, OracleAdv.run_ret,
      PMF.pure_bind, PMF.pure_map, liftPDec, OracleGameUpToBad.driveP]
    have hn : u₁.st.notices = u₂.st.notices ∧ u₁.st.cursor = u₂.st.cursor := by
      have e := congrArg PRStT.st hI.er
      simp only [eraseK, St.mapKey, St.mk.injEq] at e
      exact ⟨e.2.2.1, e.2.2.2⟩
    rcases hp : u₂.st.notices[u₂.st.cursor]? with _ | n
    · have hp₁ : u₁.st.notices[u₁.st.cursor]? = none := by rw [hn.1, hn.2, hp]
      simp only [pollStep, hp, hp₁]
      exact coupled_pure ⟨rfl, hI⟩
    · have hp₁ : u₁.st.notices[u₁.st.cursor]? = some n := by rw [hn.1, hn.2, hp]
      simp only [pollStep, hp, hp₁]
      refine coupled_pure ⟨rfl, ?_⟩
      rw [hn.2]
      exact hI.cursor A (u₂.st.cursor + 1)
  | pubC pid =>
    simp only [pkinitSlotProt, pkinitSlotSimProt, simCoreL, hlk, realAdvK, OracleAdv.bind,
      OracleAdv.run_rand, OracleAdv.run_ret, PMF.map_bind, PMF.bind_map,
      PMF.pure_bind, liftPDec, OracleGameUpToBad.driveP]
    have hC : u₁.ltC = u₂.ltC := by
      have h := congrArg PRStT.ltC hI.er
      exact h
    refine coupled_bind (ltCAt_coupled A u₁ u₂ hC pid) fun c₁ c₂ hc => ?_
    obtain ⟨hc1, hc2, hc3⟩ := hc
    simp only [Function.comp_apply, PMF.pure_map, hc2, hc3, hc1]
    refine coupled_pure ⟨rfl, ?_⟩
    rw [← hC]
    exact hI.ltC A _
  | pubK pid =>
    simp only [pkinitSlotProt, pkinitSlotSimProt, simCoreL, hlk, realAdvK, OracleAdv.bind,
      OracleAdv.run_rand, OracleAdv.run_ret, PMF.map_bind, PMF.bind_map,
      PMF.pure_bind, liftPDec, OracleGameUpToBad.driveP]
    have hC : u₁.ltK = u₂.ltK := by
      have h := congrArg PRStT.ltK hI.er
      exact h
    refine coupled_bind (ltKAt_coupled A u₁ u₂ hC pid) fun c₁ c₂ hc => ?_
    obtain ⟨hc1, hc2, hc3⟩ := hc
    simp only [Function.comp_apply, PMF.pure_map, hc2, hc3, hc1]
    refine coupled_pure ⟨rfl, ?_⟩
    rw [← hC]
    exact hI.ltK A _
  | asReq sid pid tm =>
    simp only [pkinitSlotProt, pkinitSlotSimProt, simCoreL, hlk, realAdvK, OracleAdv.bind,
      OracleAdv.run_rand, OracleAdv.run_ret, PMF.map_bind,
      PMF.pure_bind, PMF.pure_map, liftPDec, OracleGameUpToBad.driveP]
    exact coupled_bind (lorSim_asReq_coupled A hI (sid, pid) tm) fun a b hab =>
      coupled_pure ⟨by rw [hab.1], hab.2⟩
  | kdf i =>
    simp only [pkinitSlotProt, pkinitSlotSimProt, simCoreL, hlk, realAdvK, OracleAdv.bind,
      OracleAdv.run_rand, OracleAdv.run_ret, PMF.map_bind, PMF.bind_map,
      PMF.pure_bind, liftPDec, OracleGameUpToBad.driveP]
    have hro : u₁.ro = u₂.ro := by
      have h := congrArg PRStT.ro hI.er
      exact h
    simp only [linkKDF, hro, PMF.bind_map]
    refine coupled_bind (coupled_same _) fun a b hab => ?_
    subst hab
    simp only [Function.comp_apply, PMF.pure_map]
    exact coupled_pure ⟨rfl, hI.roTab A a.2⟩

end H3

end CatCrypt.Crypto.PKINIT
