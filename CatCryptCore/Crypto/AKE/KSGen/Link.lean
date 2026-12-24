/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.KSGen.Worlds

/-!
# Generic key-schedule square: erased states and the link of the functionality to the copy

The parts of the vertical chain of `TLSSquareKSVert` (sections `Erase`, `Prod`, `Link`,
`LinkHon`, `LinkTame`, `LinkCorrupt`, `LinkImp`, `LinkImp2`) that read only the record state
`St K` of the functionality and of the copy, restated at an arbitrary key type `K`, completion
data `D` and impersonation predicate `imp`.

* `eraseRecG`, `eraseTG`: the record state with every status set to `fresh`; it commutes with
  `pollStep`, `corruptStep`, `addSession`, and absorbs a change of status (`setRec` at a status,
  `impStepOf`).
* `pendG`: the refusal of `corrupt` (TLS `kPending`, which reads the record state only).
* `RecLinkG`, `OptLinkG`, `LinkG`: the invariant of the state `t` of the functionality against the
  record state `u` and the completion data `dn` of the copy. These are the fields of
  `TLSSquareKSVert.Link` that are not about the TLS message flow (`cli`, `doneSrv` are dropped:
  they are part of the instance invariant), with `copyComp` stated for the impersonation
  predicate: a compromised session of the copy satisfies `imp`.
* Frame lemmas (the events that complete no session): `linkG_addSession` (honest
  `newSession`), `LinkG.frame` (a copy step that changes no record, corrupt party or notice),
  `linkG_corrupt` (an accepted `corrupt`), `linkG_imp` (`impersonate`), `linkG_poll`,
  and `linkG_fStepF` for every call of the functionality other than `newKey` and
  `newKeyUnlinked`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.KSGen

open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE

/-! ## Erased states -/

section Erase

variable {K : Type}

/-- The record with the status `fresh`. -/
def eraseRecG (r : Rec K) : Rec K := { r with status := .fresh }

/-- The record state with every session status set to `fresh`. -/
def eraseTG (t : St K) : St K :=
  { t with recs := fun x => (t.recs x).map eraseRecG }

theorem pollStep_eraseTG (t : St K) :
    pollStep (eraseTG t) = (eraseTG (pollStep t).1, (pollStep t).2) := by
  unfold pollStep
  rcases h : t.notices[t.cursor]? with _ | n <;> simp [h, eraseTG]

theorem corruptStep_eraseTG (t : St K) (pid : PartyId) :
    corruptStep (eraseTG t) pid = eraseTG (corruptStep t pid) := rfl

theorem addSession_eraseTG (t : St K) (x : Inst) (peer : PartyId) (role : Role) :
    addSession (eraseTG t) x peer role = eraseTG (addSession t x peer role) := by
  unfold addSession eraseTG
  by_cases h : (t.recs x).isSome = true
  · simp [h]
  · have h' : ¬ (Option.map eraseRecG (t.recs x)).isSome = true := by simpa using h
    simp only [h, h', Bool.false_eq_true, ↓reduceIte]
    congr 1
    funext y
    by_cases hy : y = x <;> simp [Function.update, hy, eraseRecG]

theorem keyOf_eraseTG (t : St K) (x : Inst) : keyOf (eraseTG t) x = keyOf t x := by
  unfold keyOf eraseTG
  cases h : t.recs x <;> simp [h, eraseRecG]

theorem eraseTG_idem (t : St K) : eraseTG (eraseTG t) = eraseTG t := by
  unfold eraseTG
  congr 1
  funext x
  cases h : t.recs x <;> simp [h, eraseRecG]

/-- A change of the status of the record of a session does not change the erased state. -/
theorem eraseTG_setRec_status (t : St K) (x : Inst) (r : Rec K) (s : Status)
    (hr : t.recs x = some r) :
    eraseTG (setRec t x { r with status := s }) = eraseTG t := by
  unfold eraseTG setRec
  congr 1
  funext y
  by_cases hy : y = x
  · subst hy
    simp [Function.update, hr, eraseRecG]
  · simp [Function.update, hy]

/-- **The impersonation of the functionality writes only a status.** -/
theorem eraseTG_impStepOf (imp : Rec K → Bool) (t : St K) (x : Inst) :
    eraseTG (impStepOf imp t x) = eraseTG t := by
  unfold impStepOf
  rcases hr : t.recs x with _ | r
  · simp
  · by_cases h1 : imp r = true
    · simp only [h1, ↓reduceIte, impStep, hr]
      split_ifs
      · exact eraseTG_setRec_status t x r _ hr
      · rfl
    · simp [h1]

end Erase

/-! ## The link of the functionality to the copy -/

section Link

variable {K D : Type}

/-- **The refusal of `corrupt pid`** in the record state `u`: a session of the notices has a
key, has `pid` as its party or its peer, and the session of its peer in the same protocol
session has no key (`kPending` of TLS, which reads the record state only). -/
def pendG (u : St K) (pid : PartyId) : Bool :=
  u.notices.any fun n =>
    match u.recs (n.sid, n.pid) with
    | some r => r.key.isSome && (n.pid == pid || r.peer == pid) &&
        (keyOf u (n.sid, r.peer)).isNone
    | none => false

variable (imp : Rec K → Bool)

/-- The record `r` of a session of the copy and the record `r'` of the same session of the
functionality: same peer and role, key present in both or in neither, equal status while there
is no key, no status `completed` on the copy, the key of a compromised session of the
functionality is the key of the copy, a keyed session of the functionality is not fresh, and a
compromised session of the copy is one that `imp` allows to impersonate. -/
structure RecLinkG (r r' : Rec K) : Prop where
  peer : r'.peer = r.peer
  role : r'.role = r.role
  keyNone : r'.key.isNone = r.key.isNone
  status : r.key.isNone → r'.status = r.status
  copyStatus : r.status ≠ .completed
  compromised : r'.status = .compromised → r'.key = r.key
  keyed : r'.key.isSome → r'.status ≠ .fresh
  copyComp : r.status = .compromised → imp r = true

/-- The correspondence of two optional records. -/
def OptLinkG : Option (Rec K) → Option (Rec K) → Prop
  | none, none => True
  | some r, some r' => RecLinkG imp r r'
  | _, _ => False

/-- **The invariant of the functionality state against the copy of the simulator**, for the
record state `u` and the completion data `dn` of the copy and the state `t` of the functionality:
the corrupt parties agree; the records correspond; the copy has completion data exactly at the
sessions that hold a key; every session has a notice; a session completed in the functionality
whose peer session has no key has neither party corrupt; a compromised session of the
functionality has a corrupt party or a compromised copy; sessions of equal completion data that
both completed in the functionality hold one key; and sessions of equal completion data are
compromised together. -/
structure LinkG (u : St K) (dn : Inst → Option D) (t : St K) : Prop where
  corrupt : t.corrupt = u.corrupt
  recs : ∀ x, OptLinkG imp (u.recs x) (t.recs x)
  doneKey : ∀ x, (dn x).isSome = (keyOf u x).isSome
  notice : ∀ x r, u.recs x = some r → ∃ n ∈ u.notices, n.sid = x.1 ∧ n.pid = x.2
  pend : ∀ x r r', u.recs x = some r → t.recs x = some r' → r'.status = .completed →
    (keyOf u (x.1, r.peer)).isNone → u.corrupt x.2 = false ∧ u.corrupt r.peer = false
  cert : ∀ x r r', u.recs x = some r → t.recs x = some r' → r'.status = .compromised →
    u.corrupt x.2 = true ∨ u.corrupt r.peer = true ∨ r.status = .compromised
  partner : ∀ x y rx ry, t.recs x = some rx → t.recs y = some ry → rx.status = .completed →
    ry.status = .completed → dn x = dn y → (dn x).isSome → keyOf t x = keyOf t y
  expo : ∀ x y rx ry, t.recs x = some rx → t.recs y = some ry → dn x = dn y →
    (dn x).isSome → rx.status = .compromised → ry.status = .compromised

variable {imp}

theorem optLinkG_some {a b : Option (Rec K)} (h : OptLinkG imp a b) {r : Rec K}
    (ha : a = some r) : ∃ r', b = some r' ∧ RecLinkG imp r r' := by
  subst ha; cases b <;> simp [OptLinkG] at h ⊢; exact h

theorem optLinkG_some' {a b : Option (Rec K)} (h : OptLinkG imp a b) {r' : Rec K}
    (hb : b = some r') : ∃ r, a = some r ∧ RecLinkG imp r r' := by
  subst hb; cases a <;> simp [OptLinkG] at h ⊢; exact h

theorem optLinkG_none {a b : Option (Rec K)} (h : OptLinkG imp a b) (ha : a = none) :
    b = none := by
  subst ha; cases b <;> simp [OptLinkG] at h ⊢

theorem optLinkG_none' {a b : Option (Rec K)} (h : OptLinkG imp a b) (hb : b = none) :
    a = none := by
  subst hb; cases a <;> simp [OptLinkG] at h ⊢

theorem optLinkG_isSome {a b : Option (Rec K)} (h : OptLinkG imp a b) :
    a.isSome = b.isSome := by
  cases a <;> cases b <;> simp [OptLinkG] at h ⊢

theorem RecLinkG.completed_key {r r' : Rec K} (h : RecLinkG imp r r')
    (hc : r'.status = .completed) : r.key.isSome = true := by
  by_contra hn
  have : r.key.isNone = true := by simpa using hn
  exact h.copyStatus ((h.status this).symm.trans hc)

/-- A session of the copy without a record has no completion data. -/
theorem LinkG.done_none {u : St K} {dn : Inst → Option D} {t : St K} (hL : LinkG imp u dn t)
    {x : Inst} (hx : u.recs x = none) : dn x = none := by
  have := hL.doneKey x
  simp only [keyOf, hx, Option.bind_none, Option.isSome_none] at this
  simpa using this

/-- A session of the copy whose record has no key has no completion data. -/
theorem LinkG.done_none_of_key {u : St K} {dn : Inst → Option D} {t : St K}
    (hL : LinkG imp u dn t) {x : Inst} {r : Rec K} (hx : u.recs x = some r) (hk : r.key = none) :
    dn x = none := by
  have := hL.doneKey x
  simp only [keyOf, hx, Option.bind_some, hk, Option.isSome_none] at this
  simpa using this

/-! ### The initial state -/

/-- **The link holds at the initial states.** -/
theorem linkG_init : LinkG imp (initSt : St K) (fun _ => (none : Option D)) initSt where
  corrupt := rfl
  recs _ := trivial
  doneKey _ := rfl
  notice _ _ h := by cases h
  pend _ _ _ h := by cases h
  cert _ _ _ h := by cases h
  partner _ _ _ _ h := by cases h
  expo _ _ _ _ h := by cases h

/-! ### Frame: steps of the copy that change no record -/

/-- **A step of the copy that keeps its records, corrupt parties, notices and completion data
keeps the link** (`Link.tame` of TLS). -/
theorem LinkG.frame {u u' : St K} {dn : Inst → Option D} {t : St K} (hL : LinkG imp u dn t)
    (hr : u'.recs = u.recs) (hc : u'.corrupt = u.corrupt) (hn : u'.notices = u.notices) :
    LinkG imp u' dn t := by
  have hk : ∀ x, keyOf u' x = keyOf u x := fun x => by simp only [keyOf, hr]
  exact {
    corrupt := hc ▸ hL.corrupt
    recs := fun x => by rw [hr]; exact hL.recs x
    doneKey := fun x => by rw [hk]; exact hL.doneKey x
    notice := fun x r hx => by rw [hr] at hx; rw [hn]; exact hL.notice x r hx
    pend := fun x r r' hx hx' hcm hkey => by
      rw [hr] at hx; rw [hk] at hkey; rw [hc]; exact hL.pend x r r' hx hx' hcm hkey
    cert := fun x r r' hx hx' hcm => by rw [hr] at hx; rw [hc]; exact hL.cert x r r' hx hx' hcm
    partner := hL.partner
    expo := hL.expo }

/-- **A step of the functionality that changes only the cursor keeps the link.** -/
theorem LinkG.frameT {u : St K} {dn : Inst → Option D} {t t' : St K} (hL : LinkG imp u dn t)
    (hr : t'.recs = t.recs) (hc : t'.corrupt = t.corrupt) : LinkG imp u dn t' := by
  have hk : ∀ x, keyOf t' x = keyOf t x := fun x => by simp only [keyOf, hr]
  exact {
    corrupt := hc.trans hL.corrupt
    recs := fun x => by rw [hr]; exact hL.recs x
    doneKey := hL.doneKey
    notice := hL.notice
    pend := fun x r r' hx hx' => hL.pend x r r' hx (hr ▸ hx')
    cert := fun x r r' hx hx' => hL.cert x r r' hx (hr ▸ hx')
    partner := fun x y rx ry hx hy hrx hry hd hs => by
      rw [hk, hk]; exact hL.partner x y rx ry (hr ▸ hx) (hr ▸ hy) hrx hry hd hs
    expo := fun x y rx ry hx hy => hL.expo x y rx ry (hr ▸ hx) (hr ▸ hy) }

/-- **`poll` of the functionality keeps the link.** -/
theorem linkG_poll {u : St K} {dn : Inst → Option D} {t : St K} (hL : LinkG imp u dn t) :
    LinkG imp u dn (pollStep t).1 := by
  refine hL.frameT ?_ ?_ <;> (unfold pollStep; split <;> rfl)

/-- **`poll` of the copy keeps the link.** -/
theorem LinkG.poll_copy {u : St K} {dn : Inst → Option D} {t : St K} (hL : LinkG imp u dn t) :
    LinkG imp (pollStep u).1 dn t := by
  refine hL.frame ?_ ?_ ?_ <;> (unfold pollStep; split <;> rfl)

/-! ### Honest `newSession` -/

theorem keyOf_addSession_neG (t : St K) (x y : Inst) (peer : PartyId) (role : Role)
    (hx : t.recs x = none) :
    keyOf (addSession t x peer role) y = keyOf t y := by
  unfold addSession keyOf
  have : ¬ (t.recs x).isSome = true := by simp [hx]
  rw [ite_eq_right this]
  by_cases hy : y = x
  · subst hy; simp [hx]
  · simp [Function.update_of_ne hy]

/-- **An honest `newSession` on both sides keeps the link** (`link_newSession` of TLS). -/
theorem linkG_addSession {u : St K} {dn : Inst → Option D} {t : St K} (hL : LinkG imp u dn t)
    (x : Inst) (peer : PartyId) (role : Role) :
    LinkG imp (addSession u x peer role) dn (addSession t x peer role) := by
  by_cases hc : (u.recs x).isNone = true
  · have hs : u.recs x = none := by simpa using hc
    have ht : t.recs x = none := optLinkG_none (hL.recs _) hs
    have hd0 : dn x = none := hL.done_none hs
    have hkS := fun y => keyOf_addSession_neG u x y peer role hs
    have hkT := fun y => keyOf_addSession_neG t x y peer role ht
    have hsA : (addSession u x peer role).recs =
        Function.update u.recs x (some ⟨peer, role, .fresh, none⟩) := by
      unfold addSession; rw [ite_eq_right (by simp [hs])]
    have htA : (addSession t x peer role).recs =
        Function.update t.recs x (some ⟨peer, role, .fresh, none⟩) := by
      unfold addSession; rw [ite_eq_right (by simp [ht])]
    have hsC : (addSession u x peer role).corrupt = u.corrupt := by
      unfold addSession; split_ifs <;> rfl
    have htC : (addSession t x peer role).corrupt = t.corrupt := by
      unfold addSession; split_ifs <;> rfl
    have hsN : (addSession u x peer role).notices = u.notices ++ [⟨x.1, x.2, peer, role⟩] := by
      unfold addSession; rw [ite_eq_right (by simp [hs])]
    have hfr : RecLinkG imp (⟨peer, role, .fresh, none⟩ : Rec K) ⟨peer, role, .fresh, none⟩ :=
      ⟨rfl, rfl, rfl, fun _ => rfl, by simp, fun h => absurd h (by simp),
        fun h => by simp at h, fun h => by simp at h⟩
    have hOld : ∀ y, y ≠ x →
        (addSession u x peer role).recs y = u.recs y ∧
        (addSession t x peer role).recs y = t.recs y := fun y hy => by
      rw [hsA, htA]; simp [Function.update_of_ne hy]
    have hNewS : (addSession u x peer role).recs x = some ⟨peer, role, .fresh, none⟩ := by
      rw [hsA]; simp
    have hNewT : (addSession t x peer role).recs x = some ⟨peer, role, .fresh, none⟩ := by
      rw [htA]; simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact htC.trans (hL.corrupt.trans hsC.symm)
    · intro y
      by_cases hy : y = x
      · subst hy; rw [hNewS, hNewT]; exact hfr
      · rw [(hOld y hy).1, (hOld y hy).2]; exact hL.recs y
    · intro y; exact (hL.doneKey y).trans (by rw [hkS y])
    · intro y r hy
      by_cases hyx : y = x
      · subst hyx
        refine ⟨⟨y.1, y.2, peer, role⟩, ?_, rfl, rfl⟩
        rw [hsN]; simp
      · rw [(hOld y hyx).1] at hy
        obtain ⟨n, hn, h1, h2⟩ := hL.notice y r hy
        exact ⟨n, by rw [hsN]; exact List.mem_append_left _ hn, h1, h2⟩
    · intro y r r' hy hy' hcomp hk
      by_cases hyx : y = x
      · subst hyx
        rw [hNewT] at hy'
        obtain rfl := Option.some.inj hy'
        exact absurd hcomp (by simp)
      · rw [(hOld y hyx).1] at hy
        rw [(hOld y hyx).2] at hy'
        have := hL.pend y r r' hy hy' hcomp (by rw [← hkS]; exact hk)
        rw [hsC]; exact this
    · intro y r r' hy hy' hcomp
      by_cases hyx : y = x
      · subst hyx
        rw [hNewT] at hy'
        obtain rfl := Option.some.inj hy'
        exact absurd hcomp (by simp)
      · rw [(hOld y hyx).1] at hy
        rw [(hOld y hyx).2] at hy'
        rw [hsC]; exact hL.cert y r r' hy hy' hcomp
    · intro a b ra rb ha hb hra hrb hd hsome
      have han : a ≠ x := fun h => by subst h; simp [hd0] at hsome
      have hbn : b ≠ x := fun h => by subst h; rw [hd] at hsome; simp [hd0] at hsome
      rw [(hOld a han).2] at ha
      rw [(hOld b hbn).2] at hb
      rw [hkT, hkT]
      exact hL.partner a b ra rb ha hb hra hrb hd hsome
    · intro a b ra rb ha hb hd hsome
      have han : a ≠ x := fun h => by subst h; simp [hd0] at hsome
      have hbn : b ≠ x := fun h => by subst h; rw [hd] at hsome; simp [hd0] at hsome
      rw [(hOld a han).2] at ha
      rw [(hOld b hbn).2] at hb
      exact hL.expo a b ra rb ha hb hd hsome
  · have hs : (u.recs x).isSome = true := by
      cases h : u.recs x <;> simp_all
    have ht : (t.recs x).isSome = true := by rw [← optLinkG_isSome (hL.recs _)]; exact hs
    simp only [addSession, hs, ht, ite_true]
    exact hL

/-! ### `corrupt` -/

theorem pendG_of {u : St K} {pid : PartyId} {n : Notice}
    (hn : n ∈ u.notices) {r : Rec K} (hr : u.recs (n.sid, n.pid) = some r)
    (hk : r.key.isSome = true) (hp : n.pid = pid ∨ r.peer = pid)
    (hk2 : (keyOf u (n.sid, r.peer)).isNone = true) : pendG u pid = true := by
  unfold pendG
  rw [List.any_eq_true]
  refine ⟨n, hn, ?_⟩
  rw [hr]
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  exact ⟨⟨hk, hp⟩, hk2⟩

/-- **An accepted `corrupt` on both sides keeps the link** (`link_corrupt` of TLS): the copy
refuses `corrupt pid` while `pendG` holds, so an accepted corruption meets no completed session
whose peer has no key. -/
theorem linkG_corrupt {u : St K} {dn : Inst → Option D} {t : St K} (hL : LinkG imp u dn t)
    (pid : PartyId) (hp : pendG u pid = false) :
    LinkG imp (corruptStep u pid) dn (corruptStep t pid) := by
  have hk : ∀ x, keyOf (corruptStep u pid) x = keyOf u x := fun _ => rfl
  have hmono : ∀ q, u.corrupt q = true → (corruptStep u pid).corrupt q = true := fun q hq => by
    simp only [corruptStep]; by_cases hqp : q = pid
    · subst hqp; simp
    · simp [Function.update_of_ne hqp, hq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [corruptStep]; rw [hL.corrupt]
  · intro x; exact hL.recs x
  · intro x; rw [hk]; exact hL.doneKey x
  · intro x r hx; exact hL.notice x r hx
  · intro x r r' hx hx' hcomp hkey
    change u.recs x = some r at hx
    change t.recs x = some r' at hx'
    rw [hk] at hkey
    obtain ⟨c1, c2⟩ := hL.pend x r r' hx hx' hcomp hkey
    have hkk : r.key.isSome = true := by
      obtain ⟨r0, hr0, hl⟩ := optLinkG_some' (hL.recs x) hx'
      rw [hx] at hr0; obtain rfl := Option.some.inj hr0
      exact hl.completed_key hcomp
    obtain ⟨n, hn, h1, h2⟩ := hL.notice x r hx
    have hnx : (n.sid, n.pid) = x := Prod.ext h1 h2
    have hkey' : (keyOf u (n.sid, r.peer)).isNone = true := by rw [h1]; exact hkey
    have hpp : pid ≠ x.2 ∧ pid ≠ r.peer := by
      constructor
      · intro hpe
        have := pendG_of (u := u) (pid := pid) hn (by rw [hnx]; exact hx) hkk
          (Or.inl (by rw [h2]; exact hpe.symm)) hkey'
        rw [hp] at this; cases this
      · intro hpe
        have := pendG_of (u := u) (pid := pid) hn (by rw [hnx]; exact hx) hkk
          (Or.inr hpe.symm) hkey'
        rw [hp] at this; cases this
    simp only [corruptStep]
    exact ⟨by rw [Function.update_of_ne (Ne.symm hpp.1)]; exact c1,
      by rw [Function.update_of_ne (Ne.symm hpp.2)]; exact c2⟩
  · intro x r r' hx hx' hcomp
    rcases hL.cert x r r' hx hx' hcomp with c | c | c
    · exact Or.inl (hmono _ c)
    · exact Or.inr (Or.inl (hmono _ c))
    · exact Or.inr (Or.inr c)
  · intro x y rx ry hx hy hrx hry hd hs
    exact hL.partner x y rx ry hx hy hrx hry hd hs
  · intro x y rx ry hx hy hd hs
    exact hL.expo x y rx ry hx hy hd hs

/-! ### `impersonate` -/

theorem linkG_setComp {u : St K} {dn : Inst → Option D} {t : St K} (hL : LinkG imp u dn t)
    {x : Inst} {r r' : Rec K} (hr : u.recs x = some r) (hr' : t.recs x = some r')
    (hk : r.key = none) (hi : imp { r with status := .compromised } = true) :
    LinkG imp (setRec u x { r with status := .compromised })
      dn (setRec t x { r' with status := .compromised }) := by
  have hl : RecLinkG imp r r' := by
    obtain ⟨r0, h0, hl⟩ := optLinkG_some (hL.recs x) hr
    rw [hr'] at h0; obtain rfl := Option.some.inj h0; exact hl
  have hk' : r'.key = none := by
    have := hl.keyNone; rw [hk] at this; simpa using this
  have hd0 : dn x = none := hL.done_none_of_key hr hk
  have hkey : ∀ y, keyOf (setRec u x { r with status := .compromised }) y = keyOf u y := by
    intro y; simp only [keyOf, setRec]
    by_cases hy : y = x
    · subst hy; simp [hr]
    · simp [Function.update_of_ne hy]
  have hkeyT : ∀ y, keyOf (setRec t x { r' with status := .compromised }) y = keyOf t y := by
    intro y; simp only [keyOf, setRec]
    by_cases hy : y = x
    · subst hy; simp [hr']
    · simp [Function.update_of_ne hy]
  have hS : ∀ y, y ≠ x → (setRec u x { r with status := .compromised }).recs y = u.recs y :=
    fun y hy => by simp [setRec, Function.update_of_ne hy]
  have hT : ∀ y, y ≠ x → (setRec t x { r' with status := .compromised }).recs y = t.recs y :=
    fun y hy => by simp [setRec, Function.update_of_ne hy]
  have hS0 : (setRec u x { r with status := .compromised }).recs x =
      some { r with status := .compromised } := by simp [setRec]
  have hT0 : (setRec t x { r' with status := .compromised }).recs x =
      some { r' with status := .compromised } := by simp [setRec]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [setRec] using hL.corrupt
  · intro y
    by_cases hy : y = x
    · subst hy
      rw [hS0, hT0]
      exact ⟨hl.peer, hl.role, hl.keyNone, fun _ => rfl, by simp,
        fun _ => by simp [hk, hk'], fun h => by simp [hk'] at h, fun _ => hi⟩
    · rw [hS y hy, hT y hy]; exact hL.recs y
  · intro y; rw [hkey y]; exact hL.doneKey y
  · intro y r0 hy
    by_cases hyx : y = x
    · subst hyx; simpa [setRec] using hL.notice y r hr
    · have : u.recs y = some r0 := by rw [← hS y hyx]; exact hy
      simpa [setRec] using hL.notice y r0 this
  · intro y r0 r0' hy hy' hcomp hkk
    by_cases hyx : y = x
    · subst hyx; rw [hT0] at hy'; obtain rfl := Option.some.inj hy'; exact absurd hcomp (by simp)
    · rw [hS y hyx] at hy; rw [hT y hyx] at hy'
      simp only [setRec]
      exact hL.pend y r0 r0' hy hy' hcomp (by rw [← hkey]; exact hkk)
  · intro y r0 r0' hy hy' hcomp
    by_cases hyx : y = x
    · subst hyx; rw [hS0] at hy; obtain rfl := Option.some.inj hy
      exact Or.inr (Or.inr rfl)
    · rw [hS y hyx] at hy; rw [hT y hyx] at hy'
      simpa [setRec] using hL.cert y r0 r0' hy hy' hcomp
  · intro y z ry rz hy hz hrx hrz hd hs
    have hyx : y ≠ x := fun h => by subst h; simp [hd0] at hs
    have hzx : z ≠ x := fun h => by subst h; rw [hd] at hs; simp [hd0] at hs
    rw [hT y hyx] at hy; rw [hT z hzx] at hz
    rw [hkeyT, hkeyT]; exact hL.partner y z ry rz hy hz hrx hrz hd hs
  · intro y z ry rz hy hz hd hs
    have hyx : y ≠ x := fun h => by subst h; simp [hd0] at hs
    have hzx : z ≠ x := fun h => by subst h; rw [hd] at hs; simp [hd0] at hs
    rw [hT y hyx] at hy; rw [hT z hzx] at hz
    exact hL.expo y z ry rz hy hz hd hs

/-- An impersonation predicate that reads only the peer and the role of a record. -/
def ImpPR (imp : Rec K → Bool) : Prop :=
  ∀ r r' : Rec K, r.peer = r'.peer → r.role = r'.role → imp r = imp r'

/-- **`impersonate` on both sides keeps the link** (`link_imp` of TLS), for an impersonation
predicate that reads only the peer and the role. -/
theorem linkG_imp (himp : ImpPR imp) {u : St K} {dn : Inst → Option D} {t : St K}
    (hL : LinkG imp u dn t) (x : Inst) :
    LinkG imp (impStepOf imp u x) dn (impStepOf imp t x) := by
  cases hr : u.recs x with
  | none =>
    have ht := optLinkG_none (hL.recs x) hr
    simp only [impStepOf, hr, ht]; exact hL
  | some r =>
    obtain ⟨r', hr', hl⟩ := optLinkG_some (hL.recs x) hr
    by_cases hi : imp r = true
    · have hi' : imp r' = true := by rw [himp r' r hl.peer hl.role]; exact hi
      by_cases hc : r.status = .fresh ∧ r.key.isNone = true
      · have hc' : r'.status = .fresh ∧ r'.key.isNone = true :=
          ⟨(hl.status hc.2).trans hc.1, hl.keyNone.trans hc.2⟩
        simp only [impStepOf, hr, hr', hi, hi', ite_true, impStep, hc, hc', and_self]
        exact linkG_setComp hL hr hr' (by simpa using hc.2) ((himp { r with status := .compromised } r rfl rfl).trans hi)
      · have hc' : ¬ (r'.status = .fresh ∧ r'.key.isNone = true) := fun h =>
          hc ⟨(hl.status (hl.keyNone ▸ h.2)).symm.trans h.1, hl.keyNone ▸ h.2⟩
        simp only [impStepOf, hr, hr', hi, hi', ite_true, impStep, hc, hc', ite_false]
        exact hL
    · have hi' : ¬ imp r' = true := fun h => hi (by rw [← himp r' r hl.peer hl.role]; exact h)
      simp only [impStepOf, hr, hr', hi, hi', ite_false]
      exact hL

/-! ### The calls of the functionality that complete no session -/

/-- **The functionality calls that complete no session**: honest events, `idle`, `poll`,
`corrupt`, `impersonate`. -/
def NonDeliv : HEv ⊕ AEv K → Prop
  | .inr (.newKey _ _ _) => False
  | .inr (.newKeyUnlinked _ _ _) => False
  | _ => True

/-- **The copy's record state after a call that completes no session**: the matching step on the
record state of the copy (honest `getKey` and `idle` change nothing; `poll` is the poll of the
copy or nothing; `corrupt` is the corruption, accepted only when `pendG` fails;
`impersonate` is `impStepOf`). -/
def CopyMatch (imp : Rec K → Bool) (u u' : St K) : HEv ⊕ AEv K → Prop
  | .inl (.newSession sid pid peer role) => u' = addSession u (sid, pid) peer role
  | .inl (.getKey _ _) => u'.recs = u.recs ∧ u'.corrupt = u.corrupt ∧ u'.notices = u.notices
  | .inr .idle => u'.recs = u.recs ∧ u'.corrupt = u.corrupt ∧ u'.notices = u.notices
  | .inr .poll => u'.recs = u.recs ∧ u'.corrupt = u.corrupt ∧ u'.notices = u.notices
  | .inr (.corrupt pid) => pendG u pid = false ∧ u' = corruptStep u pid
  | .inr (.impersonate sid pid) => u' = impStepOf imp u (sid, pid)
  | .inr (.newKey _ _ _) => False
  | .inr (.newKeyUnlinked _ _ _) => False

/-- **Every call of the functionality that completes no session keeps the link**, when the copy
makes the matching step (`CopyMatch`) and keeps its completion data. The two completing calls
(`newKey`, `newKeyUnlinked`) are the instance's obligation (`link_complete` of TLS). -/
theorem linkG_fStepF (himp : ImpPR imp) {u u' : St K} {dn : Inst → Option D} {t : St K}
    (hL : LinkG imp u dn t) (g : HEv ⊕ AEv K) (hm : CopyMatch imp u u' g) (kf : K) :
    LinkG imp u' dn (fStepF imp t g kf).1 := by
  rcases g with h | a
  · cases h with
    | newSession sid pid peer role =>
      simp only [CopyMatch] at hm; subst hm
      exact linkG_addSession hL (sid, pid) peer role
    | getKey sid pid =>
      obtain ⟨h1, h2, h3⟩ := hm
      exact hL.frame h1 h2 h3
  · cases a with
    | idle => obtain ⟨h1, h2, h3⟩ := hm; exact hL.frame h1 h2 h3
    | poll => obtain ⟨h1, h2, h3⟩ := hm; exact (linkG_poll hL).frame h1 h2 h3
    | corrupt pid =>
      obtain ⟨hp, rfl⟩ := hm
      exact linkG_corrupt hL pid hp
    | impersonate sid pid =>
      simp only [CopyMatch] at hm; subst hm
      exact linkG_imp himp hL (sid, pid)
    | newKey _ _ _ => exact hm.elim
    | newKeyUnlinked _ _ _ => exact hm.elim

end Link

end CatCrypt.Crypto.AKE.KSGen
