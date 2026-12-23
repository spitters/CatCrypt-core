/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.TLSRevealCpl

/-!
# The TLS 1.3 handshake with an early state reveal, the invariant of rule E

InvT of the design note: in the simulated world with a reveal, a session with the status
`completed` in the functionality has a client that drew a share, and that share is not tainted.
It is the place where clause 4 of rule E is used: a reveal is refused when its client share is
untainted and a session with a key has it, so a reveal never taints the client share of a
completed session.

`SInv T t` is the invariant on the components of `TLSSquare`, for the list `T` of tainted shares,
together with the facts about the simulator's copy and the functionality that its preservation
needs: the two have the same corrupt parties and record shapes, a record without key has the
same status in both, no record of the copy is completed, every record of the copy has a notice,
a server of the copy that answered has a record, and a server that answered and is not
compromised has a client that drew a share.

## Main definitions

* `SInv`: the invariant.
* `IdxInv`: the index of the eager draw of `hOxR`, on its counter and the hello it replaced.

## Main results

* `sInv_simO`: off the completions, a step of the simulated world of `TLSSquareGDH` keeps
  `SInv T`.
* `sInvR_simOR`: every step of the simulated world with a reveal keeps `SInv` at the current
  tainted shares.
* `invT_reach`: InvT holds in every state of a run of the simulated world with a reveal.
* `bridge`: when the `j`-th key hit happens, the eager share `A.pub x` is not tainted.
* `keyProbR_le_untainted`: `keyProbR` is at most the sum over `j < n` of the average over `x`
  of the flag of the `j`-th key hit at an untainted eager share, in the world `hOxR`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.TLSRevealInv

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.AKE.X3DHSquare (KDFOp lazyKDF FEv FOut subView)
open CatCrypt.Crypto.AKE.TLSSquare
open CatCrypt.Crypto.AKE.TLSSquareGDH
open CatCrypt.Crypto.AKE.TLSReveal
open CatCrypt.Crypto.AKE.TLSRevealSigned
open CatCrypt.Crypto.AKE.TLSRevealCpl
open CatCrypt.Crypto.OracleGameUpToBad
open scoped ENNReal

/-! ## Steps of the functionality and of the copy -/

section Steps

variable {K : Type}

/-- The records after `impStep`. -/
theorem impStep_recs (t : St K) (x z : Inst) :
    (impStep t x).recs z = if z = x then (t.recs x).map fun r =>
      if r.status = .fresh ∧ r.key.isNone then { r with status := .compromised } else r
    else t.recs z := by
  by_cases hz : z = x
  · subst hz
    simp only [↓reduceIte]
    unfold impStep
    rcases hr : t.recs z with _ | r
    · simp only [Option.map_none]
      exact hr
    · simp only [Option.map_some]
      split_ifs with h1
      · simp [setRec]
      · rw [hr]
  · simp only [hz, ↓reduceIte]
    unfold impStep
    rcases hr : t.recs x with _ | r
    · rfl
    · dsimp only
      split_ifs
      · simp [setRec, Function.update_of_ne hz]
      · rfl

/-- `impStep` keeps the corrupt parties and the notices. -/
theorem impStep_corrupt_notices (t : St K) (x : Inst) :
    (impStep t x).corrupt = t.corrupt ∧ (impStep t x).notices = t.notices := by
  unfold impStep
  split
  · split_ifs <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- The records after `addSession`. -/
theorem addSession_recs (t : St K) (x : Inst) (peer : PartyId) (role : Role) :
    (addSession t x peer role).recs = if (t.recs x).isSome then t.recs else
      Function.update t.recs x (some ⟨peer, role, .fresh, none⟩) := by
  unfold addSession
  split_ifs <;> rfl

/-- `pollStep` keeps the records, the corrupt parties and the notices. -/
theorem pollStep_frame (t : St K) :
    (pollStep t).1.recs = t.recs ∧ (pollStep t).1.corrupt = t.corrupt ∧
      (pollStep t).1.notices = t.notices := by
  unfold pollStep
  split <;> exact ⟨rfl, rfl, rfl⟩

end Steps

/-! ## The invariant -/

section Inv

variable {S W Tr VK SK Sig Sec : Type} [Fintype S] [Nonempty S] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]
  (A : TLSAlg S W Tr VK SK Sig Sec)

/-- **The invariant of rule E** on a state of the simulated world of `TLSSquareGDH`, for the
tainted shares `T`. -/
structure SInv (T : List W) (t : TSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) : Prop where
  /-- The functionality and the copy have the same corrupt parties. -/
  fcor : t.2.corrupt = t.1.1.st.corrupt
  /-- The records of the functionality and of the copy have the same shape. -/
  rsh : ∀ z, (t.2.recs z).map shp = (t.1.1.st.recs z).map shp
  /-- A record without key has the same status in the copy and in the functionality. -/
  rst : ∀ z rc rf, t.1.1.st.recs z = some rc → t.2.recs z = some rf → rf.key = none →
    rc.status = rf.status
  /-- No record of the copy is completed. -/
  ncomp : ∀ z rc, t.1.1.st.recs z = some rc → rc.status ≠ .completed
  /-- Every record of the copy has a notice. -/
  noticed : RecNoticed t.1.1.st
  /-- A server of the copy that answered has a record. -/
  srvRec : ∀ z p, t.1.1.srv z = some p → (t.1.1.st.recs z).isSome
  /-- A server that answered and is not compromised has a client that drew a share. -/
  drew : ∀ z rc p, t.1.1.st.recs z = some rc → t.1.1.srv z = some p →
    rc.status ≠ .compromised → (t.1.1.eph (z.1, rc.peer)).isSome
  /-- **InvT**: a completed session of the functionality has an untainted client share. -/
  invT : ∀ z r, t.2.recs z = some r → r.status = .completed →
    ∃ X, cshare A t.1.1 z r = some X ∧ X ∉ T

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- The client share of a session reads only the client secrets. -/
theorem cshare_congr {T₁ T₂ : Type} {K : Type} {s : TRStT S W Tr VK SK Sec T₁}
    {s' : TRStT S W Tr VK SK Sec T₂} (h : s'.eph = s.eph) (z : Inst) (r : Rec K) :
    cshare A s' z r = cshare A s z r := by
  simp only [cshare, shareOf, h]

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- A drawn client share stays. -/
theorem cshare_mono {T₁ T₂ : Type} {K : Type} {s : TRStT S W Tr VK SK Sec T₁}
    {s' : TRStT S W Tr VK SK Sec T₂} (h : ∀ z, (s.eph z).isSome → s'.eph z = s.eph z)
    (z : Inst) (r : Rec K) {X : W} (hX : cshare A s z r = some X) :
    cshare A s' z r = some X := by
  simp only [cshare, shareOf] at hX ⊢
  rw [h _ (by cases he : s.eph (clientOf z r) <;> simp_all)]
  exact hX

omit [Fintype S] [Nonempty S] [DecidableEq Sec] [Inhabited Sec] in
/-- The initial state of the simulated world satisfies the invariant. -/
theorem sInv_init (T : List W) :
    SInv A T ((tInitK lazyKDF, fun _ => none, none), initSt) where
  fcor := rfl
  rsh _ := rfl
  rst _ _ _ h := by simp [tInitK, initSt] at h
  ncomp _ _ h := by simp [tInitK, initSt] at h
  noticed _ h := by simp [tInitK, initSt] at h
  srvRec _ _ h := by simp [tInitK] at h
  drew _ _ _ h := by simp [tInitK, initSt] at h
  invT _ _ h := by simp [initSt] at h

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- **A step that changes neither records, notices nor server flights, and draws client secrets
only where none was drawn, keeps the invariant**, when the corrupt parties agree after it. -/
theorem sInv_frame {T : List W} {t t' : TSimSt S W Tr VK SK Sig Sec × St (TKey Sec)}
    (h : SInv A T t) (hf : t'.2.recs = t.2.recs) (hcor : t'.2.corrupt = t'.1.1.st.corrupt)
    (hc : t'.1.1.st.recs = t.1.1.st.recs) (hn : t'.1.1.st.notices = t.1.1.st.notices)
    (he : ∀ z, (t.1.1.eph z).isSome → t'.1.1.eph z = t.1.1.eph z)
    (hs : t'.1.1.srv = t.1.1.srv) : SInv A T t' where
  fcor := hcor
  rsh z := by rw [hf, hc]; exact h.rsh z
  rst z rc rf := by rw [hf, hc]; exact h.rst z rc rf
  ncomp z rc := by rw [hc]; exact h.ncomp z rc
  noticed y hy := by rw [hn]; rw [hc] at hy; exact h.noticed y hy
  srvRec z p := by rw [hs, hc]; exact h.srvRec z p
  drew z rc p hz hp hst := by
    rw [hc] at hz
    rw [hs] at hp
    have h1 := h.drew z rc p hz hp hst
    rw [he _ h1]
    exact h1
  invT z r hr hcomp := by
    rw [hf] at hr
    obtain ⟨X, hX, hn⟩ := h.invT z r hr hcomp
    exact ⟨X, cshare_mono A he z r hX, hn⟩

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- The invariant for a smaller list of tainted shares. -/
theorem SInv.mono {T T' : List W} {t : TSimSt S W Tr VK SK Sig Sec × St (TKey Sec)}
    (h : SInv A T t) (hT : ∀ X ∈ T', X ∈ T) : SInv A T' t :=
  ⟨h.fcor, h.rsh, h.rst, h.ncomp, h.noticed, h.srvRec, h.drew, fun z r hr hc =>
    (h.invT z r hr hc).imp fun _ hX => ⟨hX.1, fun hm => hX.2 (hT _ hm)⟩⟩

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- `impStep` keeps the shapes of the records. -/
theorem impStep_shp {K : Type} (t : St K) (x z : Inst) :
    ((impStep t x).recs z).map shp = (t.recs z).map shp := by
  rw [impStep_recs]
  split_ifs with hz
  · subst hz
    cases t.recs z with
    | none => rfl
    | some r =>
      simp only [Option.map_some, Option.some.injEq]
      split_ifs <;> rfl
  · rfl

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- `impStepOf srvImp` at a responder is `impStep`. -/
theorem impStepOf_srvImp {K : Type} {t : St K} {x : Inst} {r : Rec K} (hr : t.recs x = some r)
    (hrole : r.role = .responder) : impStepOf srvImp t x = impStep t x := by
  simp [impStepOf, hr, srvImp, hrole]

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- The signing key pair changes no other component. -/
theorem ltAt_frame {T₀ : Type} (s : TRStT S W Tr VK SK Sec T₀) (pid : PartyId)
    (l : (VK × SK) × TRStT S W Tr VK SK Sec T₀) (hl : l ∈ (ltAt A s pid).support) :
    l.2.st = s.st ∧ l.2.eph = s.eph ∧ l.2.srv = s.srv := by
  unfold ltAt at hl
  split at hl
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hl
    subst hl
    exact ⟨rfl, rfl, rfl⟩
  · simp only [PMF.support_map, Set.mem_image] at hl
    obtain ⟨l', -, rfl⟩ := hl
    exact ⟨rfl, rfl, rfl⟩

omit [DecidableEq Sec] [Inhabited Sec] in
/-- The server step on its copy: no change and no impersonation, or a responder without key and
flight answers, keeping the records and the client secrets. -/
theorem srvRecvK_support (s : TRSt S W Tr VK SK Sec) (x : Inst) (X : W)
    (p : TOut W VK SK Sig Sec × TRSt S W Tr VK SK Sec)
    (hp : p ∈ (srvRecvK lazyKDF A s x X).support) :
    (p.2 = s ∧ Impersonated A s x X = false) ∨ ∃ r, s.st.recs x = some r ∧
      r.role = .responder ∧ r.key.isNone ∧ (s.srv x).isNone ∧ p.2.st = s.st ∧
      p.2.eph = s.eph ∧ ∀ z, z ≠ x → p.2.srv z = s.srv z := by
  unfold srvRecvK at hp
  split at hp
  · rename_i r hr
    split_ifs at hp with hc
    · simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hp
      obtain ⟨l, hl, y, -, σ, -, sf, -, cf, -, rfl⟩ := hp
      obtain ⟨h1, h2, h3⟩ := ltAt_frame A _ _ l hl
      refine Or.inr ⟨r, hr, hc.1, hc.2.1, hc.2.2, h1, h2, fun z hz => ?_⟩
      simp only [Function.update_of_ne hz, h3]
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hp
      subst hp
      refine Or.inl ⟨rfl, ?_⟩
      simp only [Impersonated, hr, decide_eq_false_iff_not]
      exact fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩
  · rename_i hr
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact Or.inl ⟨rfl, by simp [Impersonated, hr]⟩

/-- `srvRecv` keeps the invariant. -/
theorem sInv_srvRecv {T : List W} {t : TSimSt S W Tr VK SK Sig Sec × St (TKey Sec)}
    (h : SInv A T t) (x : Inst) (X : W) (y : TOOut W VK SK Sig Sec ×
      (TSimSt S W Tr VK SK Sig Sec × St (TKey Sec)))
    (hy : y ∈ (simO A t (.inr (.srvRecv x.1 x.2 X))).support) : SInv A T y.2 := by
  rw [simO_srvRecv] at hy
  simp only [PMF.support_map, Set.mem_image] at hy
  obtain ⟨p, hp, rfl⟩ := hy
  rcases srvRecvK_support A t.1.1 x X p hp with ⟨hp2, himp⟩ | ⟨r, hr, hrole, hkey, hsrv, hst, heph, hsz⟩
  · simp only [himp, Bool.false_eq_true, ↓reduceIte, hp2]
    exact sInv_frame A h rfl h.fcor rfl rfl (fun _ _ => rfl) rfl
  · have hrf : ∃ rf, t.2.recs x = some rf ∧ rf.role = .responder ∧ rf.key = none := by
      have h1 := h.rsh x
      rw [hr] at h1
      cases hf : t.2.recs x with
      | none => rw [hf] at h1; cases h1
      | some rf =>
        rw [hf] at h1
        simp only [Option.map_some, Option.some.injEq, shp, Prod.mk.injEq] at h1
        refine ⟨rf, rfl, h1.2.1.trans hrole, ?_⟩
        cases hk : rf.key with
        | none => rfl
        | some _ => exfalso; simp_all
    obtain ⟨rf, hf, hfrole, hfkey⟩ := hrf
    have hrkey : r.key = none := by simpa using hkey
    have hsta : r.status = rf.status := h.rst x r rf hr hf hfkey
    by_cases himp : Impersonated A t.1.1 x X = true
    · simp only [himp, ↓reduceIte, hst]
      rw [impStepOf_srvImp hr hrole, impStepOf_srvImp hf hfrole]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [(impStep_corrupt_notices _ _).1, h.fcor]
      · intro z
        rw [impStep_shp, impStep_shp]
        exact h.rsh z
      · intro z rc' rf' hc' hf' hk'
        rw [impStep_recs] at hc' hf'
        split_ifs at hc' hf' with hz
        · subst hz
          rw [hr, Option.map_some, Option.some.injEq] at hc'
          rw [hf, Option.map_some, Option.some.injEq] at hf'
          subst hc' hf'
          split_ifs <;> simp_all
        · exact h.rst z rc' rf' hc' hf' hk'
      · intro z rc' hc'
        rw [impStep_recs] at hc'
        split_ifs at hc' with hz
        · subst hz
          rw [hr, Option.map_some, Option.some.injEq] at hc'
          subst hc'
          split_ifs
          · simp
          · exact h.ncomp _ r hr
        · exact h.ncomp z rc' hc'
      · intro z hz
        rw [(impStep_corrupt_notices _ _).2]
        have : (t.1.1.st.recs z).isSome := by
          have h1 := impStep_shp t.1.1.st x z
          cases h2 : (impStep t.1.1.st x).recs z <;> cases h3 : t.1.1.st.recs z <;>
            simp_all
        exact h.noticed z this
      · intro z q hq
        have h1 := impStep_shp t.1.1.st x z
        by_cases hz : z = x
        · subst hz
          cases h2 : (impStep t.1.1.st z).recs z <;> simp_all
        · rw [hsz z hz] at hq
          have h3 := h.srvRec z q hq
          cases h2 : (impStep t.1.1.st x).recs z <;> cases h4 : t.1.1.st.recs z <;> simp_all
      · intro z rc' q hc' hq hst'
        rw [impStep_recs] at hc'
        split_ifs at hc' with hz
        · exfalso
          subst hz
          rw [hr, Option.map_some, Option.some.injEq] at hc'
          subst hc'
          apply hst'
          split_ifs with hfr
          · rfl
          · have hnc := h.ncomp _ r hr
            cases hs : r.status with
            | fresh => simp [hs, hrkey] at hfr
            | completed => exact absurd hs hnc
            | compromised => simp
        · rw [hsz z hz] at hq
          rw [heph]
          exact h.drew z rc' q hc' hq hst'
      · intro z r' hr' hc'
        rw [impStep_recs] at hr'
        split_ifs at hr' with hz
        · exfalso
          subst hz
          rw [hf, Option.map_some, Option.some.injEq] at hr'
          subst hr'
          split_ifs at hc' with hfr
          exact h.ncomp _ r hr (hsta.trans hc')
        · obtain ⟨X', hX, hn⟩ := h.invT z r' hr' hc'
          refine ⟨X', ?_, hn⟩
          simp only [cshare, shareOf] at hX ⊢
          simpa [heph] using hX
    · simp only [Bool.not_eq_true] at himp
      simp only [himp, Bool.false_eq_true, ↓reduceIte]
      have hsh : shareOf A t.1.1 (x.1, r.peer) = some X := by
        simp only [Impersonated, hr, hrole, hkey, hsrv, true_and, decide_eq_false_iff_not,
          not_not] at himp
        exact himp
      refine ⟨by rw [hst]; exact h.fcor, fun z => by rw [hst]; exact h.rsh z,
        fun z rc rf' => by rw [hst]; exact h.rst z rc rf', fun z rc => by rw [hst]; exact h.ncomp z rc,
        by rw [hst]; exact h.noticed, ?_, ?_, ?_⟩
      · intro z q hq
        rw [hst]
        by_cases hz : z = x
        · subst hz; simp [hr]
        · rw [hsz z hz] at hq; exact h.srvRec z q hq
      · intro z rc q hc hq hst'
        rw [hst] at hc
        rw [heph]
        by_cases hz : z = x
        · subst hz
          rw [hr, Option.some.injEq] at hc
          subst hc
          simp only [shareOf] at hsh
          cases he : t.1.1.eph (z.1, r.peer) <;> simp_all
        · rw [hsz z hz] at hq; exact h.drew z rc q hc hq hst'
      · intro z r' hr' hc'
        obtain ⟨X', hX, hn⟩ := h.invT z r' hr' hc'
        exact ⟨X', by rw [cshare_congr A heph]; exact hX, hn⟩

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- A new session at an instance without record in the copy and in the functionality keeps the
invariant. -/
theorem sInv_addSession {T : List W} {t : TSimSt S W Tr VK SK Sig Sec × St (TKey Sec)}
    (h : SInv A T t) (x : Inst) (peer : PartyId) (role : Role) (u : List (TInp Tr W × Sec))
    (hc : t.1.1.st.recs x = none) (hf : t.2.recs x = none) :
    SInv A T (({ t.1.1 with st := addSession t.1.1.st x peer role, ro := u }, t.1.2.1, none),
      addSession t.2 x peer role) := by
  simp only [addSession, hc, hf, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  refine ⟨h.fcor, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z = x
    · subst hz; simp
    · simp only [Function.update_of_ne hz]; exact h.rsh z
  · intro z rc rf hc' hf' hk
    by_cases hz : z = x
    · subst hz
      simp only [Function.update_self, Option.some.injEq] at hc' hf'
      rw [← hc', ← hf']
    · simp only [Function.update_of_ne hz] at hc' hf'
      exact h.rst z rc rf hc' hf' hk
  · intro z rc hc'
    by_cases hz : z = x
    · subst hz
      simp only [Function.update_self, Option.some.injEq] at hc'
      rw [← hc']
      simp
    · simp only [Function.update_of_ne hz] at hc'
      exact h.ncomp z rc hc'
  · intro y hy
    by_cases hyx : y = x
    · subst hyx
      exact ⟨⟨y.1, y.2, peer, role⟩, by simp, rfl, rfl⟩
    · simp only [Function.update_of_ne hyx] at hy
      obtain ⟨n, hn, h1⟩ := h.noticed y hy
      exact ⟨n, List.mem_append_left _ hn, h1⟩
  · intro z p hp
    by_cases hz : z = x
    · subst hz; simp
    · simp only [Function.update_of_ne hz]; exact h.srvRec z p hp
  · intro z rc p hc' hp hst
    by_cases hz : z = x
    · subst hz
      have := h.srvRec z p hp
      rw [hc] at this
      cases this
    · simp only [Function.update_of_ne hz] at hc'
      exact h.drew z rc p hc' hp hst
  · intro z r hr hcomp
    by_cases hz : z = x
    · subst hz
      simp only [Function.update_self, Option.some.injEq] at hr
      rw [← hr] at hcomp
      cases hcomp
    · simp only [Function.update_of_ne hz] at hr
      exact h.invT z r hr hcomp

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]
  [Inhabited Sec] in
/-- `hello` draws a client secret only where none was drawn and changes nothing else. -/
theorem helloStep_frame {T₀ : Type} (s : TRStT S W Tr VK SK Sec T₀) (x : Inst)
    (p : TOut W VK SK Sig Sec × TRStT S W Tr VK SK Sec T₀)
    (hp : p ∈ (helloStep A s x).support) :
    p.2.st = s.st ∧ p.2.srv = s.srv ∧ ∀ z, (s.eph z).isSome → p.2.eph z = s.eph z := by
  unfold helloStep at hp
  split at hp
  · split_ifs at hp
    · split at hp
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hp
        subst hp
        exact ⟨rfl, rfl, fun _ _ => rfl⟩
      · rename_i he
        simp only [PMF.support_map, Set.mem_image] at hp
        obtain ⟨xs, -, rfl⟩ := hp
        refine ⟨rfl, rfl, fun z hz => ?_⟩
        have hzx : z ≠ x := by rintro rfl; rw [he] at hz; cases hz
        exact Function.update_of_ne hzx _ _
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact ⟨rfl, rfl, fun _ _ => rfl⟩
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨rfl, rfl, fun _ _ => rfl⟩

/-- **Off the completions, a step of the simulated world keeps the invariant.** -/
theorem sInv_simO {T : List W} {t : TSimSt S W Tr VK SK Sig Sec × St (TKey Sec)}
    (h : SInv A T t) (e : TOEv W Tr Sig Sec) (he : isCompl e = false)
    (y : TOOut W VK SK Sig Sec × (TSimSt S W Tr VK SK Sig Sec × St (TKey Sec)))
    (hy : y ∈ (simO A t e).support) : SInv A T y.2 := by
  have hadv : ∀ e' : TEv W Tr Sig Sec,
      simCore A t.1 (.inr e') = (realAdvK lazyKDF A true t.1.1 e').map
        (fun p => ((p.2, t.1.2.1, none), .inr p.1)) →
      (∀ p ∈ (realAdvK lazyKDF A true t.1.1 e').support, p.2.st.recs = t.1.1.st.recs ∧
        p.2.st.corrupt = t.1.1.st.corrupt ∧ p.2.st.notices = t.1.1.st.notices ∧
        p.2.eph = t.1.1.eph ∧ p.2.srv = t.1.1.srv) →
      ∀ y ∈ (simO A t (.inr e')).support, SInv A T y.2 := by
    intro e' hc hfr y hy
    rw [simO_adv A t e' hc] at hy
    simp only [PMF.support_map, Set.mem_image] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨h1, h2, h3, h4, h5⟩ := hfr p hp
    exact sInv_frame A h rfl (by rw [h2]; exact h.fcor) h1 h3 (fun z _ => by rw [h4]) h5
  rcases e with (⟨sid, pid, peer, role⟩ | ⟨sid, pid⟩) |
    (_ | _ | pid | pid | ⟨sid, pid⟩ | ⟨sid, pid, X⟩ | ⟨sid, pid, Y, σ, sf⟩ | ⟨sid, pid, cfin⟩ | i)
  · rw [simO_hon] at hy
    simp only [PMF.support_map, Set.mem_image] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    simp only [realHonK] at hp
    simp only [honStep]
    split_ifs at hp with hx
    · simp only [PMF.support_map, Set.mem_image] at hp
      obtain ⟨u, -, rfl⟩ := hp
      have hc : t.1.1.st.recs (sid, pid) = none := by simpa using hx
      have hf : t.2.recs (sid, pid) = none := by
        have := h.rsh (sid, pid)
        rw [hc] at this
        cases hf : t.2.recs (sid, pid) <;> simp_all
      exact sInv_addSession A h (sid, pid) peer role u hc hf
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hp
      subst hp
      have hf : (t.2.recs (sid, pid)).isSome := by
        have := h.rsh (sid, pid)
        cases hc : t.1.1.st.recs (sid, pid) <;> cases hf : t.2.recs (sid, pid) <;> simp_all
      have ha : addSession t.2 (sid, pid) peer role = t.2 := by
        unfold addSession
        simp [hf]
      rw [ha]
      exact sInv_frame A h rfl h.fcor rfl rfl (fun _ _ => rfl) rfl
  · rw [simO_hon] at hy
    simp only [PMF.support_map, Set.mem_image] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    simp only [realHonK, PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact sInv_frame A h rfl h.fcor rfl rfl (fun _ _ => rfl) rfl
  · refine hadv .idle rfl (fun p hp => ?_) y hy
    simp only [realAdvK, PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · refine hadv .poll rfl (fun p hp => ?_) y hy
    simp only [realAdvK, PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨(pollStep_frame _).1, (pollStep_frame _).2.1, (pollStep_frame _).2.2, rfl, rfl⟩
  · refine hadv (.pub pid) rfl (fun p hp => ?_) y hy
    simp only [realAdvK, PMF.support_map, Set.mem_image] at hp
    obtain ⟨l, hl, rfl⟩ := hp
    obtain ⟨h1, h2, h3⟩ := ltAt_frame A _ _ l hl
    simp only [h1, h2, h3, and_self]
  · rw [simO_corrupt] at hy
    split_ifs at hy
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact sInv_frame A h rfl h.fcor rfl rfl (fun _ _ => rfl) rfl
    · simp only [PMF.support_map, Set.mem_image] at hy
      obtain ⟨l, hl, rfl⟩ := hy
      obtain ⟨h1, h2, h3⟩ := ltAt_frame A _ _ l hl
      refine sInv_frame A h rfl ?_ ?_ ?_ (fun z _ => by simp only [h2]) (by simp only [h3])
      · simp only [corruptStep, h1, h.fcor]
      · simp only [corruptStep, h1]
      · simp only [corruptStep, h1]
  · rw [simO_hello] at hy
    simp only [PMF.support_map, Set.mem_image] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨h1, h2, h3⟩ := helloStep_frame A _ _ p hp
    exact sInv_frame A h rfl (by rw [h1]; exact h.fcor) (by rw [h1]) (by rw [h1]) h3 h2
  · exact sInv_srvRecv A h (sid, pid) X y hy
  · simp [isCompl] at he
  · simp [isCompl] at he
  · refine hadv (.kdf i) rfl (fun p hp => ?_) y hy
    simp only [realAdvK, PMF.support_map, Set.mem_image] at hp
    obtain ⟨q, -, rfl⟩ := hp
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- **A completion keeps the invariant**: the copy sets the key of `x`, the functionality sets a
record with a key, the peer and the role of `x`, and, when it is completed, the client share of
`x` is untainted. -/
theorem sInv_setKey {T : List W} {rs : TRSt S W Tr VK SK Sec} {inp : Inst → Option (TInp Tr W)}
    {ph : Option (TOut W VK SK Sig Sec)} {f : St (TKey Sec)} (h : SInv A T ((rs, inp, ph), f))
    {x : Inst} {r : Rec (TKey Sec)} (hr : rs.st.recs x = some r) (rf' : Rec (TKey Sec))
    (hp : rf'.peer = r.peer) (hro : rf'.role = r.role) (hks : rf'.key.isSome)
    (hinv : rf'.status = .completed → ∃ X, cshare A rs x r = some X ∧ X ∉ T)
    (k : TKey Sec) (ro : List (TInp Tr W × Sec)) (inp' : Inst → Option (TInp Tr W))
    (ph' : Option (TOut W VK SK Sig Sec)) :
    SInv A T ((setKey rs x k ro, inp', ph'), setRec f x rf') := by
  rw [setKey_of hr]
  have hcl : clientOf x rf' = clientOf x r := by simp only [clientOf, hp, hro]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.fcor
  · intro z
    by_cases hz : z = x
    · subst hz
      simp only [setRec, Function.update_self, Option.map_some, shp, hp, hro, hks,
        Option.isSome_some]
    · simp only [setRec, Function.update_of_ne hz]
      exact h.rsh z
  · intro z rc rf hc hf hk
    by_cases hz : z = x
    · subst hz
      simp only [setRec, Function.update_self, Option.some.injEq] at hf
      subst hf
      simp [hk] at hks
    · simp only [setRec, Function.update_of_ne hz] at hc hf
      exact h.rst z rc rf hc hf hk
  · intro z rc hc
    by_cases hz : z = x
    · subst hz
      simp only [setRec, Function.update_self, Option.some.injEq] at hc
      subst hc
      exact h.ncomp z r hr
    · simp only [setRec, Function.update_of_ne hz] at hc
      exact h.ncomp z rc hc
  · intro y hy
    by_cases hyx : y = x
    · subst hyx
      exact h.noticed y (by simp [hr])
    · simp only [setRec, Function.update_of_ne hyx] at hy
      exact h.noticed y hy
  · intro z q hq
    by_cases hz : z = x
    · subst hz; simp [setRec]
    · simp only [setRec, Function.update_of_ne hz]; exact h.srvRec z q hq
  · intro z rc q hc hq hst
    by_cases hz : z = x
    · subst hz
      simp only [setRec, Function.update_self, Option.some.injEq] at hc
      subst hc
      exact h.drew z r q hr hq hst
    · simp only [setRec, Function.update_of_ne hz] at hc
      exact h.drew z rc q hc hq hst
  · intro z r' hr' hc
    by_cases hz : z = x
    · subst hz
      simp only [setRec, Function.update_self, Option.some.injEq] at hr'
      subst hr'
      obtain ⟨X, hX, hn⟩ := hinv hc
      refine ⟨X, ?_, hn⟩
      simp only [cshare, shareOf] at hX ⊢
      rw [hcl]
      exact hX
    · simp only [setRec, Function.update_of_ne hz] at hr'
      obtain ⟨X, hX, hn⟩ := h.invT z r' hr' hc
      exact ⟨X, hX, hn⟩

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- `newKeyStep` at a record without key. -/
theorem newKeyStep_of {K : Type} {f : St K} {x : Inst} {rf : Rec K} (hf : f.recs x = some rf)
    (hk : rf.key = none) (k kf : K) :
    newKeyStep f x k kf =
      setRec f x { rf with key := some (newKeyVal f x rf k kf),
                           status := if Exposed f x rf then .compromised else .completed } := by
  simp [newKeyStep, hf, hk]

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- `newKeyFreshStep` at a record without key. -/
theorem newKeyFreshStep_of {K : Type} {f : St K} {x : Inst} {rf : Rec K}
    (hf : f.recs x = some rf) (hk : rf.key = none) (k kf : K) :
    newKeyFreshStep f x k kf =
      setRec f x { rf with key := some (if Exposed f x rf then k else kf),
                           status := if Exposed f x rf then .compromised else .completed } := by
  simp [newKeyFreshStep, hf, hk]

omit [Fintype S] [Nonempty S] [DecidableEq Sec] in
/-- **The completion with a reveal keeps the invariant**: from a state of the invariant, at a
session `x` of the copy without key whose client share is drawn unless it is compromised, every
outcome of `deliverT` followed by the call of the functionality keeps the invariant and the state
of rule E. -/
theorem sInv_deliverT {xs : XSt W} {rs : TRSt S W Tr VK SK Sec}
    {inp : Inst → Option (TInp Tr W)} {ph : Option (TOut W VK SK Sig Sec)} {f : St (TKey Sec)}
    (h : SInv A xs.taint ((rs, inp, ph), f)) {x : Inst} {r : Rec (TKey Sec)}
    (hr : rs.st.recs x = some r) (hk : r.key = none)
    (hcs : r.status ≠ .compromised → (cshare A rs x r).isSome) (tSF : Tr) (Z : W) (cf : Sec)
    (o : TOut W VK SK Sig Sec)
    (y : TROOut S W VK SK Sig Sec × (TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)))
    (hy : y ∈ ((deliverT A rs inp xs x tSF Z cf o).bind fun q => match q.2 with
      | .inl g => (PMF.uniformFintype (TKey Sec)).map fun kf =>
          (fwdOutR q.1.1.2.2 (fStepDR f g kf).2, (simResetR q.1, (fStepDR f g kf).1))
      | .inr o => PMF.pure (.inr o, (q.1, f))).support) :
    SInv A y.2.1.2.taint (y.2.1.1, y.2.2) ∧ y.2.1.2 = xs := by
  obtain ⟨rf, hf, hpf, hrf, hkf⟩ : ∃ rf, f.recs x = some rf ∧ rf.peer = r.peer ∧
      rf.role = r.role ∧ rf.key = none := by
    have h1 := h.rsh x
    rw [hr] at h1
    cases hf : f.recs x with
    | none => rw [hf] at h1; cases h1
    | some rf =>
      rw [hf] at h1
      simp only [Option.map_some, Option.some.injEq, shp, Prod.mk.injEq] at h1
      refine ⟨rf, rfl, h1.1, h1.2.1, ?_⟩
      cases hk' : rf.key with
      | none => rfl
      | some _ => exfalso; simp_all
  have hst : r.status = rf.status := h.rst x r rf hr hf hkf
  have hnc : rf.status ≠ .completed := fun hc => h.ncomp x r hr (hst.trans hc)
  have hfc : f.corrupt = rs.st.corrupt := h.fcor
  have hEx : Exposed f x rf ↔ Exposed rs.st x r := by
    simp only [Exposed, hfc, hpf, hst]
  unfold deliverT at hy
  rw [hr] at hy
  dsimp only at hy
  split_ifs at hy with hTn
  · simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at hy
    obtain ⟨q, ⟨k, -, rfl⟩, hy⟩ := hy
    simp only [PMF.support_map, Set.mem_image] at hy
    obtain ⟨kf, -, rfl⟩ := hy
    refine ⟨?_, rfl⟩
    simp only [fStepDR, simResetR, simReset]
    rw [Prod.mk.eta, revealNewKey_step hf hkf hnc]
    exact sInv_setKey A h hr { rf with key := some k.1, status := .compromised } hpf hrf rfl
      (fun hc => by cases hc) _ _ _ _
  · have hinv : ¬ Exposed rs.st x r → ∃ X, cshare A rs x r = some X ∧ X ∉ xs.taint := by
      intro hE
      have hnt : ¬ (Tainted A rs xs x r = true) := fun ht => hTn ⟨hE, ht⟩
      have hsome := hcs (fun hc => hE (Or.inr (Or.inr hc)))
      cases hX : cshare A rs x r with
      | none => rw [hX] at hsome; cases hsome
      | some X =>
        refine ⟨X, rfl, fun hm => hnt ?_⟩
        simp only [Tainted, hX, decide_eq_true_eq]
        exact hm
    unfold deliver at hy
    rw [hr] at hy
    dsimp only at hy
    split_ifs at hy with hE hall
    · simp only [PMF.map_comp, PMF.support_bind, PMF.support_map, Set.mem_iUnion,
        Set.mem_image] at hy
      obtain ⟨q, ⟨k, -, rfl⟩, hy⟩ := hy
      simp only [Function.comp_apply, liftF, PMF.support_map, Set.mem_image] at hy
      obtain ⟨kf, -, rfl⟩ := hy
      refine ⟨?_, rfl⟩
      simp only [fStepDR, fStepD, fAdvD, simResetR, simReset]
      rw [Prod.mk.eta, newKeyStep_of hf hkf]
      refine sInv_setKey A h hr _ ?_ ?_ ?_ (fun hc => ?_) _ _ _ _
      · exact hpf
      · exact hrf
      · rfl
      · simp only [hEx.mpr hE, ↓reduceIte] at hc
        cases hc
    · simp only [PMF.pure_map, PMF.pure_bind, liftF, PMF.support_map, Set.mem_image] at hy
      obtain ⟨kf, -, rfl⟩ := hy
      refine ⟨?_, rfl⟩
      simp only [fStepDR, fStepD, fAdvD, simResetR, simReset]
      rw [Prod.mk.eta, newKeyStep_of hf hkf]
      refine sInv_setKey A h hr _ ?_ ?_ ?_ (fun _ => hinv hE) _ _ _ _
      · exact hpf
      · exact hrf
      · rfl
    · simp only [PMF.pure_map, PMF.pure_bind, liftF, PMF.support_map, Set.mem_image] at hy
      obtain ⟨kf, -, rfl⟩ := hy
      refine ⟨?_, rfl⟩
      simp only [fStepDR, fStepD, fAdvD, simResetR, simReset]
      rw [Prod.mk.eta, newKeyFreshStep_of hf hkf]
      refine sInv_setKey A h hr _ ?_ ?_ ?_ (fun _ => hinv hE) _ _ _ _
      · exact hpf
      · exact hrf
      · rfl

end Inv

/-! ## The invariant in the simulated world with a reveal -/

section InvR

variable {S W Tr VK SK Sig Sec : Type} [Fintype S] [Nonempty S] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]
  (A : TLSAlg S W Tr VK SK Sig Sec)

/-- **The invariant of rule E in the simulated world with a reveal**: `SInv` on the components
of `TLSSquare`, at the current tainted shares. -/
def SInvR (t : TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) : Prop :=
  SInv A t.1.2.taint (t.1.1, t.2)

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- The record of the received share keeps the tainted shares. -/
theorem updE_taint {T₀ : Type} (s s' : TRStT S W Tr VK SK Sec T₀) (xs : XSt W)
    (e : TOEv W Tr Sig Sec) : (updE s s' xs e).taint = xs.taint := by
  rcases e with _ | e
  · rfl
  · exact rcvUpd_taint s s' xs e

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [Fintype Sec] [Nonempty Sec]
  [Inhabited Sec] in
/-- The check of `srvFin` passes at a responder without key that answered. -/
theorem srvFinCheck_role {T₀ : Type} {s : TRStT S W Tr VK SK Sec T₀} {x : Inst} {cfin : Sec}
    {p : Tr × W × Sec} (h : srvFinCheck s x cfin = some p) :
    ∃ r, s.st.recs x = some r ∧ r.role = .responder ∧ r.key = none ∧ s.srv x = some p := by
  unfold srvFinCheck at h
  split at h
  · rename_i r q hr hq
    split_ifs at h with hc
    cases h
    exact ⟨r, hr, hc.1, by simpa using hc.2.1, hq⟩
  · cases h

omit [Fintype S] [Nonempty S] [Inhabited Sec] in
/-- The check of `cliRecv` keeps the records, the client secrets and the server flights, and passes
only at an initiator without key that drew its secret. -/
theorem cliCheckK_support (s : TRSt S W Tr VK SK Sec) (x : Inst) (Y : W) (σ : Sig) (sf : Sec)
    (c : Option (Tr × W × Sec) × TRSt S W Tr VK SK Sec)
    (hc : c ∈ (cliCheckK lazyKDF A true s x Y σ sf).support) :
    c.2.st = s.st ∧ c.2.eph = s.eph ∧ c.2.srv = s.srv ∧
      (c.1.isSome → ∃ r xs, s.st.recs x = some r ∧ s.eph x = some xs ∧ r.role = .initiator ∧
        r.key = none) := by
  unfold cliCheckK at hc
  split at hc
  · rename_i r xs hr he
    split_ifs at hc with hcond
    · simp only [PMF.support_bind, Set.mem_iUnion] at hc
      obtain ⟨l, hl, sv, -, hc⟩ := hc
      obtain ⟨h1, h2, h3⟩ := ltAt_frame A _ _ l hl
      split_ifs at hc
      · simp only [PMF.support_map, Set.mem_image] at hc
        obtain ⟨cf, -, rfl⟩ := hc
        exact ⟨h1, h2, h3, fun _ => ⟨r, xs, hr, he, hcond.1, by simpa using hcond.2⟩⟩
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hc
        subst hc
        exact ⟨h1, h2, h3, fun h => by simp at h⟩
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hc
      subst hc
      exact ⟨rfl, rfl, rfl, fun h => by simp at h⟩
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hc
    subst hc
    exact ⟨rfl, rfl, rfl, fun h => by simp at h⟩

omit [Fintype S] [Nonempty S] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]
  [Inhabited Sec] in
/-- **Clause 4 of rule E**: an answered reveal has a client share that is tainted already or that
no session with a key has. -/
theorem revealOf_clause4 {T₀ : Type} {s : TRStT S W Tr VK SK Sec T₀} {xs : XSt W} {w : Inst}
    {a : S ⊕ W} {X : W} (h : revealOf A s xs w = some (a, X)) :
    X ∈ xs.taint ∨ KeyedShare A s X = false := by
  unfold revealOf at h
  cases hr : s.st.recs w with
  | none => simp [hr] at h
  | some r =>
    simp only [hr] at h
    by_cases hk : r.key.isSome = true
    · simp only [hk, ↓reduceIte, reduceCtorEq] at h
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      cases hc : cshare A s w r with
      | none => simp [hc] at h
      | some X0 =>
        simp only [hc] at h
        by_cases h4 : X0 ∉ xs.taint ∧ KeyedShare A s X0 = true
        · simp only [h4, not_false_eq_true, and_self, ↓reduceIte, reduceCtorEq] at h
        · simp only [h4, ↓reduceIte] at h
          have hX : X = X0 := by
            by_cases hrole : r.role = .initiator
            · simp only [hrole, ↓reduceIte] at h
              cases he : s.eph w <;> simp [he] at h
              exact h.2.symm
            · simp only [hrole, ↓reduceIte] at h
              cases hs : s.srv w with
              | none => simp [hs] at h
              | some p =>
                simp only [hs] at h
                by_cases hrc : xs.rcv w = some X0
                · simp only [hrc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                  exact h.2.symm
                · simp [hrc] at h
          subst hX
          by_cases hm : X ∈ xs.taint
          · exact Or.inl hm
          · exact Or.inr (by simpa [hm] using h4)

omit [Fintype S] [Nonempty S] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]
  [Inhabited Sec] in
/-- **A reveal keeps the invariant**: by clause 4, the share it taints is no client share of a
completed session. -/
theorem sInv_reveal {T : List W} {t : TSimSt S W Tr VK SK Sig Sec × St (TKey Sec)}
    (h : SInv A T t) (xs : XSt W) (hT : xs.taint = T) (w : Inst) :
    SInv A (revealStep A t.1.1 xs w).2.taint ((t.1.1, t.1.2.1, none), t.2) := by
  have h0 : SInv A T ((t.1.1, t.1.2.1, none), t.2) :=
    sInv_frame A h rfl h.fcor rfl rfl (fun _ _ => rfl) rfl
  unfold revealStep
  cases hR : revealOf A t.1.1 xs w with
  | none => simpa [hT] using h0
  | some aX =>
    obtain ⟨a, X'⟩ := aX
    have h4 := revealOf_clause4 A hR
    rw [hT] at h4
    refine ⟨h0.fcor, h0.rsh, h0.rst, h0.ncomp, h0.noticed, h0.srvRec, h0.drew, ?_⟩
    intro z r hr hc
    obtain ⟨X, hX, hn⟩ := h.invT z r hr hc
    refine ⟨X, hX, ?_⟩
    simp only [List.mem_cons, not_or, hT]
    refine ⟨fun hXe => ?_, hn⟩
    subst hXe
    rcases h4 with hm | hK
    · exact hn hm
    · -- the completed session `z` has a key and the share `X`
      obtain ⟨rc, hrc, hpc, hroc, hkc⟩ : ∃ rc, t.1.1.st.recs z = some rc ∧ rc.peer = r.peer ∧
          rc.role = r.role ∧ rc.key.isSome := by
        have h1 := h.rsh z
        rw [hr] at h1
        cases hc' : t.1.1.st.recs z with
        | none => rw [hc'] at h1; cases h1
        | some rc =>
          rw [hc'] at h1
          simp only [Option.map_some, Option.some.injEq, shp, Prod.mk.injEq] at h1
          refine ⟨rc, rfl, h1.1.symm, h1.2.1.symm, ?_⟩
          rw [← h1.2.2]
          cases hk : r.key with
          | some _ => rfl
          | none => exact absurd (h.rst z rc r hc' hr hk) (fun he => h.ncomp z rc hc' (he.trans hc))
      obtain ⟨n, hn', hn1, hn2⟩ := h.noticed z (by simp [hrc])
      have hz : (n.sid, n.pid) = z := by rw [hn1, hn2]
      have hKS : KeyedShare A t.1.1 X = true := by
        unfold KeyedShare
        rw [List.any_eq_true]
        refine ⟨n, hn', ?_⟩
        rw [hz, hrc]
        simp only [hkc, Bool.true_and, decide_eq_true_eq]
        simp only [cshare, shareOf, clientOf, hpc, hroc] at hX ⊢
        exact hX
      rw [hKS] at hK
      cases hK

/-- **Every step of the simulated world with a reveal keeps the invariant of rule E.** -/
theorem sInvR_simOR (t : TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) (h : SInvR A t)
    (e : TROEv W Tr Sig Sec)
    (y : TROOut S W VK SK Sig Sec × (TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)))
    (hy : y ∈ (simOR A t e).support) : SInvR A y.2 := by
  have hemb : ∀ e' : TOEv W Tr Sig Sec, isCompl e' = false →
      ∀ y ∈ (simOR A t (embE e')).support, SInvR A y.2 := by
    intro e' he y hy
    rw [simOR_embE A t e' he] at hy
    simp only [PMF.support_map, Set.mem_image] at hy
    obtain ⟨y0, hy0, rfl⟩ := hy
    unfold SInvR
    simp only [liftS, updE_taint]
    exact sInv_simO A h e' he y0 hy0
  rcases e with h' | (a | ⟨sid, pid⟩)
  · exact hemb (.inl h') rfl y hy
  · rcases a with _ | _ | pid | pid | ⟨sid, pid⟩ | ⟨sid, pid, X⟩ | ⟨sid, pid, Y, σ, sf⟩ |
      ⟨sid, pid, cfin⟩ | i
    · exact hemb (.inr .idle) rfl y hy
    · exact hemb (.inr .poll) rfl y hy
    · exact hemb (.inr (.pub pid)) rfl y hy
    · exact hemb (.inr (.corrupt pid)) rfl y hy
    · exact hemb (.inr (.hello sid pid)) rfl y hy
    · exact hemb (.inr (.srvRecv sid pid X)) rfl y hy
    · rw [simOR_core] at hy
      simp only [simCoreR, PMF.bind_bind] at hy
      rw [PMF.mem_support_bind_iff] at hy
      obtain ⟨c, hc, hy⟩ := hy
      obtain ⟨h1, h2, h3, h4⟩ := cliCheckK_support A t.1.1.1 (sid, pid) Y σ sf c hc
      have hc0 : SInv A t.1.2.taint ((c.2, t.1.1.2.1, none), t.2) :=
        sInv_frame A h rfl (by rw [h1]; exact h.fcor) (by rw [h1]) (by rw [h1])
          (fun z _ => by rw [h2]) h3
      cases hc1 : c.1 with
      | none =>
        rw [hc1] at hy
        simp only [PMF.pure_bind, PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact hc0
      | some p =>
        rw [hc1] at hy
        obtain ⟨r, xs, hr, he, hrole, hk⟩ := h4 (by rw [hc1]; rfl)
        dsimp only at hy
        have hr' : c.2.st.recs (sid, pid) = some r := by rw [h1]; exact hr
        refine (sInv_deliverT A hc0 hr' hk (fun _ => ?_) p.1 p.2.1 p.2.2 _ y hy).1
        simp [cshare, shareOf, clientOf, hrole, h2, he]
    · rw [simOR_core] at hy
      simp only [simCoreR] at hy
      cases hsf : srvFinCheck t.1.1.1 (sid, pid) cfin with
      | none =>
        rw [hsf] at hy
        simp only [PMF.pure_bind, PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact sInv_frame A h rfl h.fcor rfl rfl (fun _ _ => rfl) rfl
      | some p =>
        rw [hsf] at hy
        dsimp only at hy
        obtain ⟨r, hr, hrole, hk, hsrv⟩ := srvFinCheck_role hsf
        refine (sInv_deliverT A h hr hk (fun hst => ?_) p.1 p.2.1 p.2.2 _ y hy).1
        have := h.drew (sid, pid) r p hr hsrv hst
        simp only [cshare, shareOf, clientOf, hrole, reduceCtorEq, ↓reduceIte]
        cases he : t.1.1.1.eph (sid, r.peer) <;> simp_all
    · exact hemb (.inr (.kdf i)) rfl y hy
  · rw [simOR_reveal] at hy
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact sInv_reveal A h t.1.2 rfl (sid, pid)

/-- The initial state of the simulated world with a reveal satisfies the invariant. -/
theorem sInvR_init : SInvR A (simInitR A) :=
  sInv_init A []

/-- **InvT in every reachable state of the simulated world with a reveal**: in every outcome of a
run of an oracle adversary `B` against `simOR A`, a completed session of the functionality has a
drawn client share that is not tainted. -/
theorem invT_reach {α : Type} (B : OracleAdv (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) α)
    (y : α × (TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)))
    (hy : y ∈ (OracleAdv.run (simOR A) B (simInitR A)).support) :
    ∀ z r, y.2.2.recs z = some r → r.status = .completed →
      ∃ X, cshare A y.2.1.1.1 z r = some X ∧ X ∉ y.2.1.2.taint :=
  (OracleAdv.run_support_inv (simOR A) (SInvR A) (fun s d x hs hx => sInvR_simOR A s hs d x hx)
    B (simInitR A) (sInvR_init A) y hy).invT

end InvR

/-! ## The bridge to the gap Diffie–Hellman hop -/

section Bridge

variable {S W Tr VK SK Sig Sec : Type} [Fintype S] [Nonempty S] [DecidableEq W]
  [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] [Inhabited Sec]
  (A : TLSAlg S W Tr VK SK Sig Sec)

/-- The client secrets after a step at `e`: a drawn secret stays, and a new secret is drawn only
by the `hello` of its session, at an initiator. -/
def EphStep {T₁ T₂ : Type} (C : TRStT S W Tr VK SK Sec T₁) (C' : TRStT S W Tr VK SK Sec T₂)
    (e : TOEv W Tr Sig Sec) : Prop :=
  (∀ z, (C.eph z).isSome → C'.eph z = C.eph z) ∧
    ∀ z, C.eph z = none → (C'.eph z).isSome →
      helloAt e = some z ∧ ∃ r, C.st.recs z = some r ∧ r.role = .initiator

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- Equal client secrets are a step of the client secrets. -/
theorem ephStep_of_eq {T₁ T₂ : Type} {C : TRStT S W Tr VK SK Sec T₁}
    {C' : TRStT S W Tr VK SK Sec T₂} (h : C'.eph = C.eph) (e : TOEv W Tr Sig Sec) :
    EphStep C C' e :=
  ⟨fun z _ => by rw [h], fun z hz hz' => by rw [h, hz] at hz'; cases hz'⟩

omit [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]
  [Inhabited Sec] in
/-- `hello` at `x` is a step of the client secrets. -/
theorem helloStep_eph {T₀ : Type} (s : TRStT S W Tr VK SK Sec T₀) (x : Inst)
    (p : TOut W VK SK Sig Sec × TRStT S W Tr VK SK Sec T₀)
    (hp : p ∈ (helloStep A s x).support) :
    EphStep s p.2 (.inr (.hello x.1 x.2) : TOEv W Tr Sig Sec) := by
  unfold helloStep at hp
  split at hp
  · rename_i r hr
    split_ifs at hp with hrole
    · split at hp
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hp
        subst hp
        exact ephStep_of_eq rfl _
      · rename_i he
        simp only [PMF.support_map, Set.mem_image] at hp
        obtain ⟨xs, -, rfl⟩ := hp
        refine ⟨fun z hz => ?_, fun z hz hz' => ?_⟩
        · have hzx : z ≠ x := by rintro rfl; rw [he] at hz; cases hz
          exact Function.update_of_ne hzx _ _
        · by_cases hzx : z = x
          · subst hzx
            exact ⟨rfl, r, hr, hrole⟩
          · simp only [Function.update_of_ne hzx, hz] at hz'
            cases hz'
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact ephStep_of_eq rfl _
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact ephStep_of_eq rfl _

/-- **Off the completions, a step of the simulated world is a step of the client secrets.** -/
theorem simO_eph (t : TSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) (e : TOEv W Tr Sig Sec)
    (he : isCompl e = false)
    (y : TOOut W VK SK Sig Sec × (TSimSt S W Tr VK SK Sig Sec × St (TKey Sec)))
    (hy : y ∈ (simO A t e).support) : EphStep t.1.1 y.2.1.1 e := by
  have hadv : ∀ e' : TEv W Tr Sig Sec,
      simCore A t.1 (.inr e') = (realAdvK lazyKDF A true t.1.1 e').map
        (fun p => ((p.2, t.1.2.1, none), .inr p.1)) →
      (∀ p ∈ (realAdvK lazyKDF A true t.1.1 e').support, p.2.eph = t.1.1.eph) →
      ∀ y ∈ (simO A t (.inr e')).support, EphStep t.1.1 y.2.1.1 (.inr e') := by
    intro e' hc hfr y hy
    rw [simO_adv A t e' hc] at hy
    simp only [PMF.support_map, Set.mem_image] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    exact ephStep_of_eq (hfr p hp) _
  rcases e with (⟨sid, pid, peer, role⟩ | ⟨sid, pid⟩) |
    (_ | _ | pid | pid | ⟨sid, pid⟩ | ⟨sid, pid, X⟩ | ⟨sid, pid, Y, σ, sf⟩ | ⟨sid, pid, cfin⟩ | i)
  · rw [simO_hon] at hy
    simp only [PMF.support_map, Set.mem_image] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    simp only [realHonK] at hp
    split_ifs at hp
    · simp only [PMF.support_map, Set.mem_image] at hp
      obtain ⟨u, -, rfl⟩ := hp
      exact ephStep_of_eq rfl _
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact ephStep_of_eq rfl _
  · rw [simO_hon] at hy
    simp only [PMF.support_map, Set.mem_image] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    simp only [realHonK, PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact ephStep_of_eq rfl _
  · refine hadv .idle rfl (fun p hp => ?_) y hy
    simp only [realAdvK, PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp
    rfl
  · refine hadv .poll rfl (fun p hp => ?_) y hy
    simp only [realAdvK, PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp
    rfl
  · refine hadv (.pub pid) rfl (fun p hp => ?_) y hy
    simp only [realAdvK, PMF.support_map, Set.mem_image] at hp
    obtain ⟨l, hl, rfl⟩ := hp
    exact (ltAt_frame A _ _ l hl).2.1
  · rw [simO_corrupt] at hy
    split_ifs at hy
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      exact ephStep_of_eq rfl _
    · simp only [PMF.support_map, Set.mem_image] at hy
      obtain ⟨l, hl, rfl⟩ := hy
      exact ephStep_of_eq (ltAt_frame A _ _ l hl).2.1 _
  · rw [simO_hello] at hy
    simp only [PMF.support_map, Set.mem_image] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    exact helloStep_eph A _ (sid, pid) p hp
  · rw [show (TEv.srvRecv sid pid X : TEv W Tr Sig Sec) = .srvRecv (sid, pid).1 (sid, pid).2 X
      from rfl, simO_srvRecv] at hy
    simp only [PMF.support_map, Set.mem_image] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    have heph : p.2.eph = t.1.1.eph := by
      rcases srvRecvK_support A t.1.1 (sid, pid) X p hp with ⟨h1, -⟩ | ⟨-, -, -, -, -, -, h2, -⟩
      · rw [h1]
      · exact h2
    split_ifs
    · exact ephStep_of_eq heph _
    · exact ephStep_of_eq heph _
  · simp [isCompl] at he
  · simp [isCompl] at he
  · refine hadv (.kdf i) rfl (fun p hp => ?_) y hy
    simp only [realAdvK, PMF.support_map, Set.mem_image] at hp
    obtain ⟨q, -, rfl⟩ := hp
    rfl

omit [Fintype S] [Nonempty S] [DecidableEq Sec] in
/-- The completion with a reveal keeps the client secrets. -/
theorem deliverT_eph {xs : XSt W} {rs : TRSt S W Tr VK SK Sec}
    {inp : Inst → Option (TInp Tr W)} {f : St (TKey Sec)} (x : Inst) (tSF : Tr) (Z : W)
    (cf : Sec) (o : TOut W VK SK Sig Sec)
    (y : TROOut S W VK SK Sig Sec × (TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)))
    (hy : y ∈ ((deliverT A rs inp xs x tSF Z cf o).bind fun q => match q.2 with
      | .inl g => (PMF.uniformFintype (TKey Sec)).map fun kf =>
          (fwdOutR q.1.1.2.2 (fStepDR f g kf).2, (simResetR q.1, (fStepDR f g kf).1))
      | .inr o => PMF.pure (.inr o, (q.1, f))).support) :
    y.2.1.1.1.eph = rs.eph := by
  rw [PMF.mem_support_bind_iff] at hy
  obtain ⟨q, hq, hy⟩ := hy
  have hq1 : q.1.1.1.eph = rs.eph := by
    unfold deliverT at hq
    split at hq
    · split_ifs at hq
      · simp only [PMF.support_map, Set.mem_image] at hq
        obtain ⟨k, -, rfl⟩ := hq
        simp [setKey]
      · simp only [PMF.support_map, Set.mem_image] at hq
        obtain ⟨q', hq', rfl⟩ := hq
        unfold deliver at hq'
        split at hq'
        · split_ifs at hq' <;> first
            | (simp only [PMF.support_map, Set.mem_image] at hq'
               obtain ⟨k, -, rfl⟩ := hq'
               simp [setKey])
            | (simp only [PMF.support_pure, Set.mem_singleton_iff] at hq'
               subst hq'
               simp [setKey])
        · simp only [PMF.support_pure, Set.mem_singleton_iff] at hq'
          subst hq'
          rfl
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      rfl
  rcases hq2 : q.2 with g | o'
  · rw [hq2] at hy
    simp only [PMF.support_map, Set.mem_image] at hy
    obtain ⟨kf, -, rfl⟩ := hy
    exact hq1
  · rw [hq2] at hy
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact hq1

/-- **Every step of the simulated world with a reveal is a step of the client secrets**, at the
event read in `TLSSquare`. -/
theorem simOR_eph (t : TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) (e : TROEv W Tr Sig Sec)
    (y : TROOut S W VK SK Sig Sec × (TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)))
    (hy : y ∈ (simOR A t e).support) : EphStep t.1.1.1 y.2.1.1.1 (projE e) := by
  have hemb : ∀ e' : TOEv W Tr Sig Sec, isCompl e' = false →
      ∀ y ∈ (simOR A t (embE e')).support, EphStep t.1.1.1 y.2.1.1.1 (projE (embE e')) := by
    intro e' he y hy
    rw [simOR_embE A t e' he] at hy
    simp only [PMF.support_map, Set.mem_image] at hy
    obtain ⟨y0, hy0, rfl⟩ := hy
    rw [projE_embE]
    exact simO_eph A (t.1.1, t.2) e' he y0 hy0
  rcases e with h' | (a | ⟨sid, pid⟩)
  · exact hemb (.inl h') rfl y hy
  · rcases a with _ | _ | pid | pid | ⟨sid, pid⟩ | ⟨sid, pid, X⟩ | ⟨sid, pid, Y, σ, sf⟩ |
      ⟨sid, pid, cfin⟩ | i
    · exact hemb (.inr .idle) rfl y hy
    · exact hemb (.inr .poll) rfl y hy
    · exact hemb (.inr (.pub pid)) rfl y hy
    · exact hemb (.inr (.corrupt pid)) rfl y hy
    · exact hemb (.inr (.hello sid pid)) rfl y hy
    · exact hemb (.inr (.srvRecv sid pid X)) rfl y hy
    · rw [simOR_core] at hy
      simp only [simCoreR, PMF.bind_bind] at hy
      rw [PMF.mem_support_bind_iff] at hy
      obtain ⟨c, hc, hy⟩ := hy
      obtain ⟨-, h2, -, -⟩ := cliCheckK_support A t.1.1.1 (sid, pid) Y σ sf c hc
      refine ephStep_of_eq ?_ _
      cases hc1 : c.1 with
      | none =>
        rw [hc1] at hy
        simp only [PMF.pure_bind, PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact h2
      | some p =>
        rw [hc1] at hy
        dsimp only at hy
        rw [deliverT_eph A _ _ _ _ _ y hy, h2]
    · rw [simOR_core] at hy
      simp only [simCoreR] at hy
      refine ephStep_of_eq ?_ _
      cases hsf : srvFinCheck t.1.1.1 (sid, pid) cfin with
      | none =>
        rw [hsf] at hy
        simp only [PMF.pure_bind, PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy
        rfl
      | some p =>
        rw [hsf] at hy
        dsimp only at hy
        exact deliverT_eph A _ _ _ _ _ y hy
    · exact hemb (.inr (.kdf i)) rfl y hy
  · rw [simOR_reveal] at hy
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ephStep_of_eq rfl _

/-- **The invariant of the indices** in the world with the `j`-th client share fixed to the share
of `x`: the client of index `j` has the secret `x`, a client has an index exactly when it drew,
and the indices are below the count. -/
structure IdxInv (j : ℕ) (x : S) (a : HStR S W Tr VK SK Sig Sec) : Prop where
  /-- The client of index `j` has the secret `x`. -/
  idx₁ : ∀ z, a.2.2 z = some j → a.1.1.1.1.1.eph z = some x
  /-- A client that drew has an index. -/
  idx₂ : ∀ z, (a.1.1.1.1.1.eph z).isSome → (a.2.2 z).isSome
  /-- A client with an index drew. -/
  idx₃ : ∀ z, (a.2.2 z).isSome → (a.1.1.1.1.1.eph z).isSome
  /-- The indices are below the count. -/
  cnt : ∀ z m, a.2.2 z = some m → m < a.2.1

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- The client session drawn by a step, through `helloAt`. -/
theorem drawAt_eq (t t' : TSimSt S W Tr VK SK Sig Sec × St (TKey Sec)) (e : TOEv W Tr Sig Sec) :
    drawAt t t' e = match helloAt e with
      | some z => if (t.1.1.eph z).isNone && (t'.1.1.eph z).isSome then some z else none
      | none => none := by
  rcases e with _ | (_ | _ | _ | _ | ⟨sid, pid⟩ | _ | _ | _ | _) <;> rfl

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- **A step of the client secrets keeps the invariant of the indices**, when a draw at the count
`j` draws `x`. -/
theorem idxInv_step {j : ℕ} {x : S} {a : HStR S W Tr VK SK Sig Sec}
    {t' : TRSimSt S W Tr VK SK Sig Sec × St (TKey Sec)} (fl' : Bool) {e : TROEv W Tr Sig Sec}
    (h : IdxInv j x a) (hE : EphStep a.1.1.1.1.1 t'.1.1.1 (projE e))
    (hj : ∀ z, helloAt (projE e) = some z → a.1.1.1.1.1.eph z = none →
      (t'.1.1.1.eph z).isSome → a.2.1 = j → t'.1.1.1.eph z = some x) :
    IdxInv j x ((t', fl'), idxStepR a.1.1 t' e a.2) := by
  obtain ⟨hgrow, hnew⟩ := hE
  have hsame : ∀ z, (a.1.1.1.1.1.eph z).isSome → t'.1.1.1.eph z = a.1.1.1.1.1.eph z := hgrow
  unfold idxStepR idxStep
  rw [drawAt_eq]
  cases hz0 : helloAt (projE e) with
  | none =>
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, h.cnt⟩
    · have h1 := h.idx₁ z hz
      rw [hsame z (by rw [h1]; rfl), h1]
    · cases he : a.1.1.1.1.1.eph z with
      | some _ => exact h.idx₂ z (by rw [he]; rfl)
      | none =>
        have := (hnew z he hz).1
        rw [hz0] at this
        cases this
    · have h1 := h.idx₃ z hz
      rw [hsame z h1]
      exact h1
  | some z0 =>
    dsimp only
    split_ifs with hd
    · dsimp only
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hd
      refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z m hz => ?_⟩
      · by_cases hzz : z = z0
        · subst hzz
          simp only [Function.update_self, Option.some.injEq] at hz
          exact hj z hz0 hd.1 hd.2 hz
        · simp only [Function.update_of_ne hzz] at hz
          have h1 := h.idx₁ z hz
          rw [hsame z (by rw [h1]; rfl), h1]
      · by_cases hzz : z = z0
        · subst hzz; simp
        · simp only [Function.update_of_ne hzz]
          cases he : a.1.1.1.1.1.eph z with
          | some _ => exact h.idx₂ z (by rw [he]; rfl)
          | none =>
            have := (hnew z he hz).1
            rw [hz0, Option.some.injEq] at this
            exact absurd this.symm hzz
      · by_cases hzz : z = z0
        · subst hzz; exact hd.2
        · simp only [Function.update_of_ne hzz] at hz
          have h1 := h.idx₃ z hz
          rw [hsame z h1]
          exact h1
      · by_cases hzz : z = z0
        · subst hzz
          simp only [Function.update_self, Option.some.injEq] at hz
          show m < a.2.1 + 1
          omega
        · simp only [Function.update_of_ne hzz] at hz
          have := h.cnt z m hz
          show m < a.2.1 + 1
          omega
    · dsimp only
      refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, h.cnt⟩
      · have h1 := h.idx₁ z hz
        rw [hsame z (by rw [h1]; rfl), h1]
      · cases he : a.1.1.1.1.1.eph z with
        | some _ => exact h.idx₂ z (by rw [he]; rfl)
        | none =>
          have := (hnew z he hz).1
          rw [hz0, Option.some.injEq] at this
          subst this
          simp [he, hz] at hd
      · have h1 := h.idx₃ z hz
        rw [hsame z h1]
        exact h1

/-- The outcomes of `hOR`: an outcome of the simulated world with a reveal and the indices. -/
theorem hOR_support {a : HStR S W Tr VK SK Sig Sec} {e : TROEv W Tr Sig Sec}
    {y : TROOut S W VK SK Sig Sec × HStR S W Tr VK SK Sig Sec} (hy : y ∈ (hOR A a e).support) :
    ∃ y0 ∈ (simOR A a.1.1 e).support, y.2.1.1 = y0.2 ∧ y.2.2 = idxStepR a.1.1 y0.2 e a.2 := by
  simp only [hOR, collOR, OracleAdv.flagWhen, PMF.map_comp, PMF.support_map, Set.mem_image] at hy
  obtain ⟨y0, hy0, rfl⟩ := hy
  exact ⟨y0, hy0, rfl, rfl⟩

/-- The outcomes of `hOxR j x` are outcomes of `hOR`. -/
theorem hOxR_sub {j : ℕ} {x : S} {a : HStR S W Tr VK SK Sig Sec} {e : TROEv W Tr Sig Sec}
    {y : TROOut S W VK SK Sig Sec × HStR S W Tr VK SK Sig Sec}
    (hy : y ∈ (hOxR A j x a e).support) : y ∈ (hOR A a e).support := by
  unfold hOxR at hy
  split at hy
  · rename_i z hz
    split_ifs at hy with hu
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      rw [helloAt_projE hz, hOR_hello_use A hu, PMF.support_map]
      exact ⟨x, by simp, rfl⟩
    · exact hy
  · exact hy

/-- **`hOxR j x` keeps the invariant of the indices.** -/
theorem idxInv_hOxR {j : ℕ} {x : S} {a : HStR S W Tr VK SK Sig Sec} {e : TROEv W Tr Sig Sec}
    (h : IdxInv j x a) (y : TROOut S W VK SK Sig Sec × HStR S W Tr VK SK Sig Sec)
    (hy : y ∈ (hOxR A j x a e).support) : IdxInv j x y.2 := by
  have hgen : (∀ z, helloAt (projE e) = some z → ¬ HUseR j a z.1 z.2) →
      ∀ y ∈ (hOR A a e).support, IdxInv j x y.2 := by
    intro hnu y hy
    obtain ⟨y0, hy0, h1, h2⟩ := hOR_support A hy
    have hE := simOR_eph A a.1.1 e y0 hy0
    have hyy : y.2 = ((y0.2, y.2.1.2), idxStepR a.1.1 y0.2 e a.2) := by
      rw [← h2, ← h1]
    rw [hyy]
    refine idxInv_step y.2.1.2 h hE fun z hz he he' hc => ?_
    exfalso
    obtain ⟨-, r, hr, hrole⟩ := hE.2 z he he'
    exact hnu z hz ⟨hc, r, hr, hrole, he⟩
  unfold hOxR at hy
  split at hy
  · rename_i z hz
    split_ifs at hy with hu
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      obtain ⟨hc, r, hr, hrole, heph⟩ := hu
      simp only [helloResR]
      refine idxInv_step _ h ⟨fun z' hz' => ?_, fun z' hz' hz'' => ?_⟩ fun z' hz' _ _ _ => ?_
      · have : z' ≠ z := by rintro rfl; simp only [projH] at heph; rw [heph] at hz'; cases hz'
        simp [liftS, Function.update_of_ne this]
      · by_cases hzz : z' = z
        · subst hzz
          exact ⟨rfl, r, hr, hrole⟩
        · simp [liftS, Function.update_of_ne hzz, hz'] at hz''
      · have : z' = z := by
          rw [projE_embE] at hz'
          simpa [helloAt] using hz'.symm
        subst this
        simp [liftS]
    · exact hgen (fun z' hz' hu' => by rw [hz, Option.some.injEq] at hz'; subst hz'; exact hu hu')
        y hy
  · rename_i hz
    exact hgen (fun z' hz' => by rw [hz] at hz'; cases hz') y hy

/-- The initial state satisfies the invariant of the indices. -/
theorem idxInv_init (j : ℕ) (x : S) : IdxInv j x (hInitR A) where
  idx₁ _ h := by simp [hInitR] at h
  idx₂ z h := by
    have h0 : (hInitR A).1.1.1.1.1.eph z = none := rfl
    rw [h0] at h
    cases h
  idx₃ _ h := by simp [hInitR] at h
  cnt _ _ h := by simp [hInitR] at h

/-- The invariant of rule E along `hOxR j x`. -/
theorem sInvR_hOxR {j : ℕ} {x : S} {a : HStR S W Tr VK SK Sig Sec} {e : TROEv W Tr Sig Sec}
    (h : SInvR A a.1.1) (y : TROOut S W VK SK Sig Sec × HStR S W Tr VK SK Sig Sec)
    (hy : y ∈ (hOxR A j x a e).support) : SInvR A y.2.1.1 := by
  obtain ⟨y0, hy0, h1, -⟩ := hOR_support A (hOxR_sub A hy)
  rw [h1]
  exact sInvR_simOR A a.1.1 h e y0 hy0

omit [Fintype S] [Nonempty S] [DecidableEq W] [DecidableEq Tr] [DecidableEq Sec] [Fintype Sec]
  [Nonempty Sec] [Inhabited Sec] in
/-- **The bridge**: in a state of both invariants of `hOxR j x`, a query at the key of a fresh
session of the `j`-th share leaves the share of `x` untainted. -/
theorem bridge {j : ℕ} {x : S} {a : HStR S W Tr VK SK Sig Sec} (hs : SInvR A a.1.1)
    (hi : IdxInv j x a) (hk : KeyHitJR A j a) : A.pub x ∉ a.1.1.1.2.taint := by
  obtain ⟨-, z, r, ip, i, k, hr, hc, -, -, -, hj⟩ := hk
  obtain ⟨X, hX, hn⟩ := hs.invT z r hr hc
  simp only [cshare, shareOf, Option.map_eq_some_iff] at hX
  obtain ⟨xs, he, rfl⟩ := hX
  have hidx := hi.idx₂ (clientOf z r) (by rw [he]; rfl)
  rcases hj with hj | ⟨hj, -⟩
  · have h1 := hi.idx₁ _ hj
    rw [he, Option.some.injEq] at h1
    subst h1
    exact hn
  · have hj' : a.2.2 (clientOf z r) = none := hj
    rw [hj'] at hidx
    cases hidx

open Classical in
/-- **A query at the key of a fresh session of the `j`-th share is a query while the share of
`x` is untainted**, in the world with the `j`-th share fixed to the share of `x`. -/
theorem keyHitJR_le_untainted (j : ℕ) (x : S)
    (B : OracleAdv (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) Bool) :
    (OracleAdv.run (OracleAdv.flagWhen (fun _ _ y => KeyHitJR A j y.2) (hOxR A j x)) B
        (hInitR A, false)).toOuterMeasure {y | y.2.2 = true} ≤
      (OracleAdv.run (OracleAdv.flagWhen
        (fun _ _ y => KeyHitJR A j y.2 ∧ A.pub x ∉ y.2.1.1.1.2.taint) (hOxR A j x)) B
        (hInitR A, false)).toOuterMeasure {y | y.2.2 = true} := by
  convert X3DHSquareSigned.run_flagWhen_le_of_inv_on (hOxR A j x) (fun _ => True)
    (fun a => SInvR A a.1.1 ∧ IdxInv j x a) (fun _ _ y => KeyHitJR A j y.2)
    (fun _ _ y => KeyHitJR A j y.2 ∧ A.pub x ∉ y.2.1.1.1.2.taint)
    (fun s d hs _ y hy => by
      have hI : SInvR A y.2.1.1 ∧ IdxInv j x y.2 :=
        ⟨sInvR_hOxR A hs.1 y hy, idxInv_hOxR A hs.2 y hy⟩
      by_cases hk : KeyHitJR A j y.2
      · exact Or.inl ⟨hk, bridge A hI.1 hI.2 hk⟩
      · exact Or.inr ⟨hk, hI⟩)
    B (OracleAdv.AllQ.true_pred B) (hInitR A) ⟨sInvR_init A, idxInv_init A j x⟩

open Classical in
/-- **The key term with a reveal, up to the untainted share.** For an oracle adversary `B` with at
most `n` queries, `keyProbR` is at most the sum over the indices `j < n` of the average over `x`
of the flag of a query at the key of a fresh session of the `j`-th share while the share of `x`
is untainted, in the world with the `j`-th share fixed to the share of `x`. This flag excludes the
dead states of the design (the share of `x` tainted): it is the bad event `bad₁` of the gap
Diffie–Hellman hop. -/
theorem keyProbR_le_untainted (n : ℕ)
    (B : OracleAdv (TROEv W Tr Sig Sec) (TROOut S W VK SK Sig Sec) Bool)
    (hB : B.IsQueryBound n) :
    keyProbR A B ≤ ∑ j ∈ Finset.range n, ∑' x, PMF.uniformFintype S x *
      (OracleAdv.run (OracleAdv.flagWhen
        (fun _ _ y => KeyHitJR A j y.2 ∧ A.pub x ∉ y.2.1.1.1.2.taint) (hOxR A j x)) B
        (hInitR A, false)).toOuterMeasure {y | y.2.2 = true} :=
  (keyProbR_le_sum A n B hB).trans (Finset.sum_le_sum fun j _ => by
    rw [keyHitJR_eager]
    exact tsum_le_tsum fun x =>
      mul_le_mul_of_nonneg_left (keyHitJR_le_untainted A j x B) zero_le)

end Bridge

end CatCrypt.Crypto.AKE.TLSRevealInv
