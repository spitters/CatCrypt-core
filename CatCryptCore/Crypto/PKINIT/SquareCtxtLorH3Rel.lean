/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PKINIT.SquareCtxtLorH3Seal

/-!
# PKINIT: the relation of the right worlds

The relation `LorSimRel` between a state of `linkSlotLor A q` and a state of
`linkSlotSimLor A q`, its initial instance and the frame lemmas for steps that change no slot.

## Main results

* `LorSimRel`
* `lorSimRel_init`
* `LorSimRel.frame`
* `LorSimRel.sealNone`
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

/-! ## The relation of the right worlds -/

/-- The state of `linkSlotLor A q`: the slot world, the recorded seals, the sessions. -/
abbrev LorSt := PRStT S W N Tm M VK SK Sec (LinkT W M Sec) × (SealTab N Sec Ct × LorSess A)

/-- The state of `linkSlotSimLor A q`: the copy with the stored output, the functionality, the
recorded seals, the sessions. -/
abbrev LorSimSt :=
  (LinkSimSt S W N Tm M VK SK Sig Sec Ct × St Sec) × (SealTab N Sec Ct × LorSess A)

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] [DecidableEq Ct]
  [Inhabited N] in
/-- The state with the values of the keys and of the AKs erased to `default`. -/
def eraseK {T : Type} (s : PRStT S W N Tm M VK SK Sec T) : PRStT S W N Tm M VK SK Sec T :=
  { s with st := s.st.mapKey fun _ => default, ak := fun x => (s.ak x).map fun _ => default }

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] [DecidableEq Ct]
  [Inhabited N] in
/-- The mode of an event does not read the values of the keys. -/
theorem slotMode_eraseK {T : Type} (s : PRStT S W N Tm M VK SK Sec T)
    (e : PEv W N Tm M Sig Ct) : slotMode (eraseK s) e = slotMode s e := by
  cases e <;> simp only [slotMode, eraseK, St.mapKey] <;> grind [Rec.mapKey]

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] [DecidableEq Ct]
  [Inhabited N] in
/-- States equal up to the values of the keys have equal modes. -/
theorem slotMode_congr {T T' : Type} {s : PRStT S W N Tm M VK SK Sec T}
    {s' : PRStT S W N Tm M VK SK Sec T'} (h : (eraseK s).skel = (eraseK s').skel)
    (e : PEv W N Tm M Sig Ct) : slotMode s e = slotMode s' e := by
  rw [← slotMode_eraseK s, ← slotMode_eraseK s']
  have hst : (eraseK s).st = (eraseK s').st :=
    congrArg (fun u : PRStT S W N Tm M VK SK Sec Unit => u.st) h
  cases e <;> simp only [slotMode, hst]

/-- **The relation of the right worlds.** The sessions agree; the slot world `s₁.1` and the copy
`s₂.1.1.1` agree up to the values of the keys and AKs; the keys of the functionality are the keys
of the slot world; the AKs agree off the sessions the functionality completed; the recorded seals
agree up to the AK in the plaintext. -/
structure LorSimRel (s₁ : LorSt A) (s₂ : LorSimSt A) : Prop where
  /-- Equal sessions of the left-or-right game. -/
  sess : s₁.2.2 = s₂.2.2
  /-- No stored output between activations. -/
  op : s₂.1.1.2 = none
  /-- The slot world and the copy agree up to the values of the keys and AKs. -/
  er : eraseK s₁.1 = eraseK s₂.1.1.1
  /-- The slots are below the counter. -/
  idx : SlotIdxInv s₂.1.1.1
  /-- The records of the slot world are fresh. -/
  sfresh : ∀ x r, s₁.1.st.recs x = some r → r.status = .fresh
  /-- Equal corrupt marks in the functionality. -/
  fcorrupt : s₂.1.2.corrupt = s₁.1.st.corrupt
  /-- The records of the functionality agree with the slot world on peers and roles. -/
  frecs : ∀ x, (s₂.1.2.recs x).map (fun r => (r.peer, r.role)) =
    (s₁.1.st.recs x).map (fun r => (r.peer, r.role))
  /-- The session key of a record is the recorded AK, in the slot world and in the copy. -/
  keyAk : ∀ x, keyOf s₁.1.st x = s₁.1.ak x ∧ keyOf s₂.1.1.1.st x = s₂.1.1.1.ak x
  /-- **The keys of the functionality are the keys of the slot world.** -/
  fkey : ∀ x, keyOf s₂.1.2 x = keyOf s₁.1.st x
  /-- A record of the functionality is fresh exactly when it has no key. -/
  fstatus : ∀ x r, s₂.1.2.recs x = some r → (r.status = .fresh ↔ r.key = none)
  /-- Off the hidden sessions the AKs of the slot world and of the copy agree. -/
  akOff : ∀ x, (∀ r, s₂.1.2.recs x = some r → r.status ≠ .completed) →
    s₁.1.ak x = s₂.1.1.1.ak x
  /-- A hidden session whose peer session has no key has neither party corrupt. -/
  hidden : ∀ x r, s₂.1.2.recs x = some r → r.status = .completed →
    keyOf s₂.1.2 (x.1, r.peer) = none →
      s₂.1.2.corrupt x.2 = false ∧ s₂.1.2.corrupt r.peer = false
  /-- A hidden initiator has a hidden responder as partner, with its key, in the functionality
  and in the copy. -/
  hiddenInit : ∀ x r, s₂.1.2.recs x = some r → r.status = .completed → r.role = .initiator →
    (∃ p, s₂.1.2.recs (x.1, r.peer) = some p ∧ Partner x r p ∧ p.key = r.key) ∧
      s₂.1.1.1.ak (x.1, r.peer) = s₂.1.1.1.ak x
  /-- The recorded seals agree up to the AK of the plaintext. -/
  tab : ∀ j, (s₁.2.1 j).map (fun e => (e.1, e.2.1.2, e.2.2)) =
    (s₂.2.1 j).map (fun e => (e.1, e.2.1.2, e.2.2))
  /-- No seal is recorded at or above the counter. -/
  tabNone : ∀ j, s₂.1.1.1.ro.2.2 ≤ j → s₁.2.1 j = none
  /-- The AK of a recorded seal is the AK of the KDC session of the input of its slot, in the
  slot world and in the copy. -/
  tabAk : ∀ j e e', s₁.2.1 j = some e → s₂.2.1 j = some e' → ∀ i, (i, j) ∈ s₁.1.ro.2.1 →
    ∃ (sid : SessionId) (kk c : PartyId) (n1 : N) (a : M) (σ : Sig) (rp : M) (Z : W),
      i = kdfIn A c kk (A.asReq (A.body sid c kk n1) a σ) rp Z ∧
        s₁.1.ak (sid, kk) = some e.2.1.1 ∧ s₂.1.1.1.ak (sid, kk) = some e'.2.1.1 ∧
        ∃ r, s₁.1.st.recs (sid, kk) = some r ∧ r.peer = c ∧ r.role = .responder
  /-- A compromised record of the functionality has a corrupt party or a corrupt peer. -/
  fcompr : ∀ x r, s₂.1.2.recs x = some r → r.status = .compromised →
    s₂.1.2.corrupt x.2 = true ∨ s₂.1.2.corrupt r.peer = true
  /-- The AS-REQ bytes of a client session are the AS-REQ of its request body. -/
  cliReq : ∀ x r xs n1 n2 rq, s₁.1.st.recs x = some r → s₁.1.cli x = some (xs, n1, n2, rq) →
    ∃ (a : M) (σ : Sig), rq = A.asReq (A.body x.1 x.2 r.peer n1) a σ
  /-- Each slot index belongs to one input. -/
  uniq : ∀ i i' j, (i, j) ∈ s₂.1.1.1.ro.2.1 → (i', j) ∈ s₂.1.1.1.ro.2.1 → i = i'
  /-- Every record of the copy has a notice. -/
  notice : ∀ x, (s₂.1.1.1.st.recs x).isSome →
    ∃ n ∈ s₂.1.1.1.st.notices, n.sid = x.1 ∧ n.pid = x.2
  /-- A session with a client state has a record. -/
  cliRec : ∀ x, (s₁.1.cli x).isSome → (s₁.1.st.recs x).isSome

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] [DecidableEq Ct]
  [Inhabited Sec] [Inhabited N] in
/-- A new slot index above the slots of a list keeps the slot indices of the list unique. -/
theorem uniq_cons {l : List (KInp W M × ℕ)} {c : ℕ} (hidx : ∀ e ∈ l, e.2 < c)
    (hu : ∀ i i' j, (i, j) ∈ l → (i', j) ∈ l → i = i') (x : KInp W M) :
    ∀ i i' j, (i, j) ∈ (x, c) :: l → (i', j) ∈ (x, c) :: l → i = i' := by
  intro i i' j h h'
  simp only [List.mem_cons, Prod.mk.injEq] at h h'
  rcases h with ⟨rfl, rfl⟩ | h <;> rcases h' with ⟨rfl, h'⟩ | h'
  · rfl
  · exact absurd (hidx _ h') (lt_irrefl _)
  · subst h'
    exact absurd (hidx _ h) (lt_irrefl _)
  · exact hu _ _ _ h h'

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [DecidableEq Sec] [DecidableEq Ct]
  [Inhabited Sec] [Inhabited N] in
omit [Fintype Sec] [Nonempty Sec] in
/-- `setKeyAK` keeps the sessions that have a record. -/
theorem recs_isSome_setKeyAK {T : Type} (s : PRStT S W N Tm M VK SK Sec T) (x y : Inst) (a : Sec)
    (ro : T) : ((setKeyAK s x a ro).st.recs y).isSome = (s.st.recs y).isSome := by
  unfold setKeyAK
  rcases h : s.st.recs x with _ | r
  · rfl
  · by_cases hy : y = x
    · subst hy
      simp [setRec, h]
    · simp [setRec, Function.update_of_ne hy]

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [DecidableEq Sec] [DecidableEq Ct]
  [Inhabited Sec] [Inhabited N] in
omit [Fintype Sec] [Nonempty Sec] in
/-- `setKeyAK` keeps the notices. -/
theorem notices_setKeyAK {T : Type} (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (a : Sec)
    (ro : T) : (setKeyAK s x a ro).st.notices = s.st.notices := by
  unfold setKeyAK
  rcases s.st.recs x <;> rfl

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [DecidableEq Sec] [DecidableEq Ct]
  [Inhabited N] in
omit [Fintype Sec] [Nonempty Sec] in
/-- Refusal of a corruption does not read the values of the keys. -/
theorem pending_eraseK {T : Type} (s : PRStT S W N Tm M VK SK Sec T) (pid : PartyId) :
    Pending (eraseK s) pid = Pending s pid := by
  simp only [Pending, eraseK, keyOf_mapKey]
  congr 1
  funext n
  simp only [St.mapKey]
  rcases s.st.recs (n.sid, n.pid) with _ | r <;> simp [Rec.mapKey]

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [DecidableEq Sec] [DecidableEq Ct] [Inhabited N] [Fintype Sec]
  [Nonempty Sec] in
/-- States equal up to the values of the keys refuse the same corruptions. -/
theorem pending_congr {T : Type} {s s' : PRStT S W N Tm M VK SK Sec T}
    (h : eraseK s = eraseK s') (pid : PartyId) : Pending s pid = Pending s' pid := by
  rw [← pending_eraseK s, h, pending_eraseK]

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [DecidableEq Sec] [DecidableEq Ct] [Inhabited N] in
/-- The relation is kept when the slot world and the copy take the same KDC key pairs. -/
theorem LorSimRel.ltK {u₁ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)}
    {w₁ w₂ : SealTab N Sec Ct × LorSess A}
    {u₂ : LinkSimSt S W N Tm M VK SK Sig Sec Ct} {F : St Sec}
    (h : LorSimRel A (u₁, w₁) ((u₂, F), w₂))
    (L : PartyId → Option (VK × SK)) :
    LorSimRel A ({ u₁ with ltK := L }, w₁) ((({ u₂.1 with ltK := L }, u₂.2), F), w₂) :=
  { h with
    er := by
      have e := h.er
      simp only [eraseK, PRStT.mk.injEq] at e ⊢
      grind }

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [DecidableEq Sec] [DecidableEq Ct] [Inhabited N] in
/-- The relation is kept when the slot world and the copy take the same client key pairs. -/
theorem LorSimRel.ltC {u₁ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)}
    {w₁ w₂ : SealTab N Sec Ct × LorSess A}
    {u₂ : LinkSimSt S W N Tm M VK SK Sig Sec Ct} {F : St Sec}
    (h : LorSimRel A (u₁, w₁) ((u₂, F), w₂))
    (L : PartyId → Option (VK × SK)) :
    LorSimRel A ({ u₁ with ltC := L }, w₁) ((({ u₂.1 with ltC := L }, u₂.2), F), w₂) :=
  { h with
    er := by
      have e := h.er
      simp only [eraseK, PRStT.mk.injEq] at e ⊢
      grind }

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [DecidableEq Sec] [DecidableEq Ct] [Inhabited N] in
/-- The relation is kept when the slot world and the copy take the same replay caches. -/
theorem LorSimRel.cache {u₁ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)}
    {w₁ w₂ : SealTab N Sec Ct × LorSess A}
    {u₂ : LinkSimSt S W N Tm M VK SK Sig Sec Ct} {F : St Sec}
    (h : LorSimRel A (u₁, w₁) ((u₂, F), w₂))
    (L : PartyId → List (PartyId × Tm)) :
    LorSimRel A ({ u₁ with cache := L }, w₁) ((({ u₂.1 with cache := L }, u₂.2), F), w₂) :=
  { h with
    er := by
      have e := h.er
      simp only [eraseK, PRStT.mk.injEq] at e ⊢
      grind }

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [DecidableEq Sec] [DecidableEq Ct] [Inhabited N] in
/-- The relation is kept when the slot world and the copy change only off the records, the
AKs, the counters and the client states, with equal erasures. -/
theorem LorSimRel.frame {u₁ v₁ u₂ v₂ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)}
    {w₁ w₂ : SealTab N Sec Ct × LorSess A} {o : Option (POut W N VK SK Sig Sec Ct)} {F : St Sec}
    (h : LorSimRel A (u₁, w₁) (((u₂, o), F), w₂))
    (h1 : v₁.st = u₁.st ∧ v₁.ak = u₁.ak ∧ v₁.ro = u₁.ro ∧ v₁.cli = u₁.cli)
    (h2 : v₂.st = u₂.st ∧ v₂.ak = u₂.ak ∧ v₂.ro = u₂.ro) (her : eraseK v₁ = eraseK v₂) :
    LorSimRel A (v₁, w₁) (((v₂, o), F), w₂) := by
  have e1 : v₁ = { u₁ with
      ltC := v₁.ltC, ltK := v₁.ltK, logC := v₁.logC, logK := v₁.logK, cache := v₁.cache } := by
    cases v₁; cases u₁; simp_all
  have e2 : v₂ = { u₂ with
      ltC := v₂.ltC, ltK := v₂.ltK, cli := v₂.cli, logC := v₂.logC, logK := v₂.logK,
      cache := v₂.cache } := by
    cases v₂; cases u₂; grind
  rw [e1, e2] at her ⊢
  exact { h with er := her }

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [DecidableEq Sec] [DecidableEq Ct] [Inhabited N] in
/-- The relation is kept when a refused seal adds a slot to the slot world and to the copy. -/
theorem LorSimRel.sealNone {u₁ u₂ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)}
    {w₁ w₂ : SealTab N Sec Ct × LorSess A} {F : St Sec}
    (hI : LorSimRel A (u₁, w₁) (((u₂, none), F), w₂)) (hj : w₁.1 u₂.ro.2.2 = none)
    (L₁ L₂ : PartyId → List (PartyId × Tm)) (hL : L₁ = L₂) (i : KInp W M) (m' : LorSess A) :
    LorSimRel A ({ u₁ with cache := L₁, ro := (u₂.ro.1, (i, u₂.ro.2.2) :: u₂.ro.2.1,
        u₂.ro.2.2 + 1) }, (w₁.1, m'))
      ((({ u₂ with cache := L₂, ro := (u₂.ro.1, (i, u₂.ro.2.2) :: u₂.ro.2.1,
        u₂.ro.2.2 + 1) }, none), F), (w₂.1, m')) where
  sess := rfl
  op := rfl
  er := by
    have e := hI.er
    subst hL
    simp only [eraseK, PRStT.mk.injEq] at e ⊢
    grind
  idx := by
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · simp
    · have := hI.idx e he
      grind
  sfresh := hI.sfresh
  fcorrupt := hI.fcorrupt
  frecs := hI.frecs
  keyAk := hI.keyAk
  fkey := hI.fkey
  fstatus := hI.fstatus
  akOff := hI.akOff
  hidden := hI.hidden
  hiddenInit := hI.hiddenInit
  tab := hI.tab
  tabNone j hjj := hI.tabNone j (by simp only at hjj; grind)
  tabAk j e e' he he' i' hi' := by
    simp only [List.mem_cons, Prod.mk.injEq] at hi'
    rcases hi' with ⟨rfl, rfl⟩ | hi'
    · simp [hj] at he
    · have hro : u₁.ro = u₂.ro := by
        have h := congrArg PRStT.ro hI.er
        exact h
      exact hI.tabAk j e e' he he' i' (hro ▸ hi')
  fcompr := hI.fcompr
  cliReq := hI.cliReq
  uniq := uniq_cons hI.idx hI.uniq i
  notice := hI.notice
  cliRec := hI.cliRec

/-- The initial states are related. -/
theorem lorSimRel_init (q : ℕ) :
    LorSimRel A (linkSlotLor A q).init (linkSlotSimLor A q).init := by
  constructor <;> first | rfl |
    simp [linkSlotLor, linkSlotSimLor, KeyedGame.over, pkinitSlotProt, pkinitSlotSimProt,
      pInitK, linkKDF, initSt, keyOf, sealProt, SlotIdxInv]

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] [Inhabited N] in
/-- The records of two states with equal erasures agree up to their keys. -/
theorem recs_of_eraseK {T : Type} {u₁ u₂ : PRStT S W N Tm M VK SK Sec T}
    (h : eraseK u₁ = eraseK u₂) (x : Inst) :
    (u₁.st.recs x).map (Rec.mapKey fun _ => (default : Sec)) =
      (u₂.st.recs x).map (Rec.mapKey fun _ => default) :=
  congrArg (fun v => v.st.recs x) h

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] [Inhabited N] in
/-- Two states with equal erasures hold an AK at the same sessions. -/
theorem akNone_of_eraseK {T : Type} {u₁ u₂ : PRStT S W N Tm M VK SK Sec T}
    (h : eraseK u₁ = eraseK u₂) (x : Inst) : (u₁.ak x).isNone = (u₂.ak x).isNone := by
  have h' := congrArg (fun v => (v.ak x).isNone) h
  simpa [eraseK] using h'

end H3

end CatCrypt.Crypto.PKINIT
