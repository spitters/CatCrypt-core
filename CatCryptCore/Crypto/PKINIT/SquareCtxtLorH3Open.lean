/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PKINIT.SquareCtxtLorH3Rel

/-!
# PKINIT: seals at recorded slots

The relation `LorSimRel` after a seal at a slot with a recorded seal, after an opening of a
recorded seal, and after the exposure of a key.

## Main results

* `LorSimRel.sealSome`
* `LorSimRel.openSome`
* `LorSimRel.expKey`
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

omit [DecidableEq Ct] [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N]
  [DecidableEq Tm] [DecidableEq M] [DecidableEq W] [DecidableEq Sec] [Inhabited N] in
/-- The relation is kept when a hidden KDC session seals its reply under a new slot: the slot
world records the AK `a`, the copy the AK `a'`, the functionality completes the session with the
key `a`. -/
theorem LorSimRel.sealSome {u₁ u₂ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)}
    {w₁ w₂ : SealTab N Sec Ct × LorSess A} {F : St Sec} {sid : SessionId} {pid : PartyId}
    {r rF : Rec Sec} (hI : LorSimRel A (u₁, w₁) (((u₂, none), F), w₂))
    (hr : u₂.st.recs (sid, pid) = some r) (hrole : r.role = .responder) (hkey : r.key = none)
    (hak : u₂.ak (sid, pid) = none) (hp : u₂.st.corrupt r.peer = false)
    (hk : u₂.st.corrupt pid = false) (hst : r.status = .fresh)
    (hF : F.recs (sid, pid) = some rF) (hFp : rF.peer = r.peer) (hFr : rF.role = r.role)
    (hFs : rF.status = .fresh) (L₁ L₂ : PartyId → List (PartyId × Tm)) (hL : L₁ = L₂) (D : M)
    (n1 : N) (aa rp : M) (σ : Sig) (Z : W) (a a' : Sec) (ct : Ct) (m' : LorSess A) :
    LorSimRel A
      (setKeyAK (signedK { u₁ with cache := L₁, ro := u₂.ro } pid D) (sid, pid) a
        (u₂.ro.1, (kdfIn A r.peer pid (A.asReq (A.body sid r.peer pid n1) aa σ) rp Z,
          u₂.ro.2.2) :: u₂.ro.2.1, u₂.ro.2.2 + 1),
        Function.update w₁.1 u₂.ro.2.2 (some ((), (a, n1, pid), ct)), m')
      (((setKeyAK (signedK { u₂ with cache := L₂ } pid D) (sid, pid) a'
        (u₂.ro.1, (kdfIn A r.peer pid (A.asReq (A.body sid r.peer pid n1) aa σ) rp Z,
          u₂.ro.2.2) :: u₂.ro.2.1, u₂.ro.2.2 + 1), none),
        setRec F (sid, pid) { rF with status := .completed, key := some a }),
        Function.update w₂.1 u₂.ro.2.2 (some ((), (a', n1, pid), ct)), m') := by
  have hro : u₁.ro = u₂.ro := by
    have h := congrArg PRStT.ro hI.er
    exact h
  have hco : u₁.st.corrupt = u₂.st.corrupt := by
    have h := congrArg (fun v => v.st.corrupt) hI.er
    exact h
  have hak₁ : u₁.ak (sid, pid) = none := by
    have h := akNone_of_eraseK hI.er (sid, pid)
    simpa [hak] using h
  have hr₁ : u₁.st.recs (sid, pid) = some r := by
    have h := recs_of_eraseK hI.er (sid, pid)
    rw [hr] at h
    rcases h1 : u₁.st.recs (sid, pid) with _ | r₁
    · simp [h1] at h
    · simp only [h1, Option.map_some, Option.some.injEq] at h
      cases r₁
      cases r
      simp_all [Rec.mapKey]
  have hFc : F.corrupt = u₂.st.corrupt := hI.fcorrupt.trans hco
  have hFk : rF.key = none := (hI.fstatus _ rF hF).1 hFs
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    uniq_cons hI.idx hI.uniq _, fun x hx => by
      rw [notices_setKeyAK]
      exact hI.notice x (by rw [recs_isSome_setKeyAK] at hx; exact hx),
    fun x hx => by
      rw [recs_isSome_setKeyAK]
      exact hI.cliRec x hx⟩
  · have e := hI.er
    have hakE : ∀ y, (u₁.ak y).map (fun _ => (default : Sec)) =
        (u₂.ak y).map (fun _ => default) := fun y => by
      have h := congrArg (fun v => v.ak y) hI.er
      exact h
    have hakU : (fun y => (Function.update u₁.ak (sid, pid) (some a) y).map
        (fun _ => (default : Sec))) =
        fun y => (Function.update u₂.ak (sid, pid) (some a') y).map (fun _ => default) := by
      funext y
      by_cases hy : y = (sid, pid)
      · subst hy
        simp
      · simp only [Function.update_of_ne hy]
        exact hakE y
    subst hL
    simp only [eraseK, PRStT.mk.injEq] at e
    simp only [eraseK, setKeyAK, signedK, hr₁, hr, setRec_mapKey, PRStT.mk.injEq]
    grind [Rec.mapKey]
  · intro e he
    simp only [setKeyAK, signedK, List.mem_cons] at he
    rcases he with rfl | he
    · simp [setKeyAK]
    · have := hI.idx e he
      simp only [setKeyAK]
      grind
  · intro x r' hx
    simp only [setKeyAK, signedK, hr₁, setRec, Function.update_apply] at hx
    split_ifs at hx
    · simp only [Option.some.injEq] at hx
      subst hx
      simp [hst]
    · exact hI.sfresh x r' hx
  · simp only [setKeyAK, signedK, hr₁, setRec]
    exact hI.fcorrupt
  · intro x
    simp only [setKeyAK, signedK, hr₁, setRec, Function.update_apply]
    split_ifs
    · simp [hFp, hFr]
    · exact hI.frecs x
  · intro x
    have h := hI.keyAk x
    simp only [setKeyAK, signedK, hr₁, hr, setRec, keyOf, Function.update_apply] at h ⊢
    split_ifs <;> simp_all
  · intro x
    have h := hI.fkey x
    simp only [setKeyAK, signedK, hr₁, setRec, keyOf, Function.update_apply] at h ⊢
    split_ifs <;> simp_all
  · intro x r' hx
    simp only [setRec, Function.update_apply] at hx
    split_ifs at hx
    · simp only [Option.some.injEq] at hx
      subst hx
      simp
    · exact hI.fstatus x r' hx
  · intro y hy
    have hyx : y ≠ (sid, pid) := by
      rintro rfl
      exact (hy { rF with status := .completed, key := some a } (by simp [setRec])) rfl
    have h := hI.akOff y fun r' hr' =>
      hy r' (by simpa [setRec, Function.update_of_ne hyx] using hr')
    simp only [setKeyAK, signedK, Function.update_of_ne hyx]
    exact h
  · intro y r' hy hc hk'
    have hold : keyOf F (y.1, r'.peer) = none := by
      by_cases hz : (y.1, r'.peer) = (sid, pid)
      · rw [hz]
        simp [keyOf, hF, hFk]
      · simpa [keyOf, setRec, Function.update_of_ne hz] using hk'
    by_cases hyx : y = (sid, pid)
    · subst hyx
      simp only [setRec, Function.update_self, Option.some.injEq] at hy
      subst hy
      simp [setRec, hFc, hk, hFp, hp]
    · have hy' : F.recs y = some r' := by simpa [setRec, Function.update_of_ne hyx] using hy
      simpa [setRec] using hI.hidden y r' hy' hc hold
  · intro y r' hy hc hi
    have hyx : y ≠ (sid, pid) := by
      rintro rfl
      simp only [setRec, Function.update_self, Option.some.injEq] at hy
      rw [← hy] at hi
      simp [hFr, hrole] at hi
    have hy' : F.recs y = some r' := by simpa [setRec, Function.update_of_ne hyx] using hy
    obtain ⟨⟨p, hp1, hp2, hp3⟩, hak2⟩ := hI.hiddenInit y r' hy' hc hi
    have hrk : r'.key ≠ none := fun h => by
      have h' := (hI.fstatus y r' hy').2 h
      rw [hc] at h'
      cases h'
    have hzx : (y.1, r'.peer) ≠ (sid, pid) := by
      intro hz
      rw [hz, hF, Option.some.injEq] at hp1
      subst hp1
      exact hrk (by rw [← hp3]; exact hFk)
    refine ⟨⟨p, ?_, hp2, hp3⟩, ?_⟩
    · simpa [setRec, Function.update_of_ne hzx] using hp1
    · simp only [setKeyAK, signedK, Function.update_of_ne hzx, Function.update_of_ne hyx]
      exact hak2
  · intro j
    have h := hI.tab j
    simp only [Function.update_apply]
    split_ifs <;> simp_all
  · intro j hjj
    simp only [setKeyAK, Function.update_apply] at hjj ⊢
    split_ifs with h
    · omega
    · exact hI.tabNone j (show u₂.ro.2.2 ≤ j by omega)
  · intro j e e' he he' i hi
    simp only [setKeyAK, signedK, List.mem_cons, Prod.mk.injEq] at hi
    by_cases hjc : j = u₂.ro.2.2
    · subst hjc
      simp only [Function.update_self, Option.some.injEq] at he he'
      subst he he'
      rcases hi with ⟨rfl, -⟩ | hi
      · refine ⟨sid, pid, r.peer, n1, aa, σ, rp, Z, rfl, ?_, ?_,
        { r with key := some a }, ?_, rfl, hrole⟩
        · simp [setKeyAK]
        · simp [setKeyAK]
        · simp [setKeyAK, signedK, hr₁, setRec]
      · exact absurd (hI.idx _ hi) (lt_irrefl _)
    · simp only [Function.update_of_ne hjc] at he he'
      rcases hi with ⟨-, rfl⟩ | hi
      · exact absurd rfl hjc
      · obtain ⟨sid', kk, c, n1', a₀, σ', rp', Z', hi', h1, h2, r'', hr'', hc', hrl⟩ :=
          hI.tabAk j e e' he he' i (by simpa only [hro] using hi)
        have hne : (sid', kk) ≠ (sid, pid) := by
          intro h
          rw [h, hak₁] at h1
          cases h1
        refine ⟨sid', kk, c, n1', a₀, σ', rp', Z', hi', ?_, ?_, r'', ?_, hc', hrl⟩
        · simp only [setKeyAK, signedK, Function.update_of_ne hne]
          exact h1
        · simp only [setKeyAK, signedK, Function.update_of_ne hne]
          exact h2
        · simp only [setKeyAK, signedK, hr₁, setRec, Function.update_of_ne hne]
          exact hr''
  · intro x r' hx
    simp only [setRec, Function.update_apply] at hx ⊢
    split_ifs at hx
    · simp only [Option.some.injEq] at hx
      subst hx
      simp
    · exact hI.fcompr x r' hx
  · intro x r' xs n1' n2' rq hx hc
    simp only [setKeyAK, signedK, hr₁, setRec, Function.update_apply] at hx hc
    split_ifs at hx with hxx
    · subst hxx
      simp only [Option.some.injEq] at hx
      subst hx
      exact hI.cliReq _ r xs n1' n2' rq hr₁ hc
    · exact hI.cliReq x r' xs n1' n2' rq hx hc

omit [DecidableEq Ct] [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N]
  [DecidableEq Tm] [DecidableEq M] [DecidableEq W] [DecidableEq Sec] [Inhabited N] in
/-- The relation is kept when a hidden client session opens the seal of its partner KDC session:
the slot world records the AK `a` of the partner, the copy the AK `a'` of the partner in the copy,
the functionality completes the session with the key `a` of the partner. -/
theorem LorSimRel.openSome {u₁ u₂ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)}
    {w₁ w₂ : SealTab N Sec Ct × LorSess A} {F : St Sec} {sid : SessionId} {pid : PartyId}
    {r rF p : Rec Sec} {a a' : Sec} (hI : LorSimRel A (u₁, w₁) (((u₂, none), F), w₂))
    (hr : u₂.st.recs (sid, pid) = some r) (hrole : r.role = .initiator) (hkey : r.key = none)
    (hp : u₂.st.corrupt r.peer = false)
    (hF : F.recs (sid, pid) = some rF) (hFp : rF.peer = r.peer) (hFr : rF.role = r.role)
    (hFs : rF.status = .fresh) (hP : F.recs (sid, r.peer) = some p) (hPp : p.peer = pid)
    (hPr : p.role = .responder) (hPs : p.status = .completed) (hPk : p.key = some a)
    (ha₂ : u₂.ak (sid, r.peer) = some a') :
    LorSimRel A (setKeyAK u₁ (sid, pid) a u₁.ro, w₁)
      (((setKeyAK u₂ (sid, pid) a' u₂.ro, none),
        setRec F (sid, pid) { rF with status := .completed, key := some a }), w₂) := by
  have hco : u₁.st.corrupt = u₂.st.corrupt := by
    have h := congrArg (fun v => v.st.corrupt) hI.er
    exact h
  have hak : u₂.ak (sid, pid) = none := by
    rw [← (hI.keyAk (sid, pid)).2]
    simp [keyOf, hr, hkey]
  have hak₁ : u₁.ak (sid, pid) = none := by
    have h := akNone_of_eraseK hI.er (sid, pid)
    simpa [hak] using h
  have hr₁ : u₁.st.recs (sid, pid) = some r := by
    have h := recs_of_eraseK hI.er (sid, pid)
    rw [hr] at h
    rcases h1 : u₁.st.recs (sid, pid) with _ | r₁
    · simp [h1] at h
    · simp only [h1, Option.map_some, Option.some.injEq] at h
      cases r₁
      cases r
      simp_all [Rec.mapKey]
  have hst : r.status = .fresh := hI.sfresh _ _ hr₁
  have hFc : F.corrupt = u₂.st.corrupt := hI.fcorrupt.trans hco
  have hFk : rF.key = none := (hI.fstatus _ rF hF).1 hFs
  have hne : (sid, r.peer) ≠ (sid, pid) := by
    intro h
    rw [h, hF, Option.some.injEq] at hP
    subst hP
    rw [hFr, hrole] at hPr
    cases hPr
  refine ⟨hI.sess, rfl, ?_, hI.idx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hI.tab, hI.tabNone, ?_,
    ?_, ?_, hI.uniq, fun x hx => by
      rw [notices_setKeyAK]
      exact hI.notice x (by rw [recs_isSome_setKeyAK] at hx; exact hx),
    fun x hx => by
      rw [recs_isSome_setKeyAK]
      exact hI.cliRec x hx⟩
  · have e := hI.er
    have hakE : ∀ y, (u₁.ak y).map (fun _ => (default : Sec)) =
        (u₂.ak y).map (fun _ => default) := fun y => by
      have h := congrArg (fun v => v.ak y) hI.er
      exact h
    have hakU : (fun y => (Function.update u₁.ak (sid, pid) (some a) y).map
        (fun _ => (default : Sec))) =
        fun y => (Function.update u₂.ak (sid, pid) (some a') y).map (fun _ => default) := by
      funext y
      by_cases hy : y = (sid, pid)
      · subst hy
        simp
      · simp only [Function.update_of_ne hy]
        exact hakE y
    simp only [eraseK, PRStT.mk.injEq] at e
    simp only [eraseK, setKeyAK, hr₁, hr, setRec_mapKey, PRStT.mk.injEq]
    grind [Rec.mapKey]
  · intro x r' hx
    simp only [setKeyAK, hr₁, setRec, Function.update_apply] at hx
    split_ifs at hx
    · simp only [Option.some.injEq] at hx
      subst hx
      simp [hst]
    · exact hI.sfresh x r' hx
  · simp only [setKeyAK, hr₁, setRec]
    exact hI.fcorrupt
  · intro x
    simp only [setKeyAK, hr₁, setRec, Function.update_apply]
    split_ifs
    · simp [hFp, hFr]
    · exact hI.frecs x
  · intro x
    have h := hI.keyAk x
    simp only [setKeyAK, hr₁, hr, setRec, keyOf, Function.update_apply] at h ⊢
    split_ifs <;> simp_all
  · intro x
    have h := hI.fkey x
    simp only [setKeyAK, hr₁, setRec, keyOf, Function.update_apply] at h ⊢
    split_ifs <;> simp_all
  · intro x r' hx
    simp only [setRec, Function.update_apply] at hx
    split_ifs at hx
    · simp only [Option.some.injEq] at hx
      subst hx
      simp
    · exact hI.fstatus x r' hx
  · intro y hy
    have hyx : y ≠ (sid, pid) := by
      rintro rfl
      exact (hy { rF with status := .completed, key := some a } (by simp [setRec])) rfl
    have h := hI.akOff y fun r' hr' =>
      hy r' (by simpa [setRec, Function.update_of_ne hyx] using hr')
    simp only [setKeyAK, Function.update_of_ne hyx]
    exact h
  · intro y r' hy hc hk'
    by_cases hyx : y = (sid, pid)
    · subst hyx
      simp only [setRec, Function.update_self, Option.some.injEq] at hy
      subst hy
      simp [keyOf, setRec, Function.update_of_ne hne, hFp, hP, hPk] at hk'
    · have hold : keyOf F (y.1, r'.peer) = none := by
        by_cases hz : (y.1, r'.peer) = (sid, pid)
        · rw [hz]
          simp [keyOf, hF, hFk]
        · simpa [keyOf, setRec, Function.update_of_ne hz] using hk'
      have hy' : F.recs y = some r' := by simpa [setRec, Function.update_of_ne hyx] using hy
      simpa [setRec] using hI.hidden y r' hy' hc hold
  · intro y r' hy hc hi
    by_cases hyx : y = (sid, pid)
    · subst hyx
      simp only [setRec, Function.update_self, Option.some.injEq] at hy
      subst hy
      refine ⟨⟨p, ?_, ⟨hPp, ?_, hPs⟩, hPk⟩, ?_⟩
      · simpa [setRec, Function.update_of_ne hne, hFp] using hP
      · rw [hPr, hFr, hrole]
        decide
      · simp [setKeyAK, Function.update_of_ne hne, hFp, ha₂]
    have hy' : F.recs y = some r' := by simpa [setRec, Function.update_of_ne hyx] using hy
    obtain ⟨⟨p', hp1, hp2, hp3⟩, hak2⟩ := hI.hiddenInit y r' hy' hc hi
    have hrk : r'.key ≠ none := fun h => by
      have h' := (hI.fstatus y r' hy').2 h
      rw [hc] at h'
      cases h'
    have hzx : (y.1, r'.peer) ≠ (sid, pid) := by
      intro hz
      rw [hz, hF, Option.some.injEq] at hp1
      subst hp1
      exact hrk (by rw [← hp3]; exact hFk)
    refine ⟨⟨p', ?_, hp2, hp3⟩, ?_⟩
    · simpa [setRec, Function.update_of_ne hzx] using hp1
    · simp only [setKeyAK, Function.update_of_ne hzx, Function.update_of_ne hyx]
      exact hak2
  · intro j e e' he he' i hi
    obtain ⟨sid', kk, c, n1', a₀, σ', rp', Z', hi', h1, h2, r'', hr'', hc', hrl⟩ :=
      hI.tabAk j e e' he he' i hi
    have hne' : (sid', kk) ≠ (sid, pid) := by
      intro h
      rw [h, hak₁] at h1
      cases h1
    refine ⟨sid', kk, c, n1', a₀, σ', rp', Z', hi', ?_, ?_, r'', ?_, hc', hrl⟩
    · simp only [setKeyAK, Function.update_of_ne hne']
      exact h1
    · simp only [setKeyAK, Function.update_of_ne hne']
      exact h2
    · simp only [setKeyAK, hr₁, setRec, Function.update_of_ne hne']
      exact hr''
  · intro x r' hx
    simp only [setRec, Function.update_apply] at hx ⊢
    split_ifs at hx
    · simp only [Option.some.injEq] at hx
      subst hx
      simp
    · exact hI.fcompr x r' hx
  · intro x r' xs n1' n2' rq hx hc
    simp only [setKeyAK, hr₁, setRec, Function.update_apply] at hx hc
    split_ifs at hx with hxx
    · subst hxx
      simp only [Option.some.injEq] at hx
      subst hx
      exact hI.cliReq _ r xs n1' n2' rq hr₁ hc
    · exact hI.cliReq x r' xs n1' n2' rq hx hc

omit [DecidableEq Ct] [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N]
  [DecidableEq Tm] [DecidableEq M] [DecidableEq W] [DecidableEq Sec] [Inhabited N] in
/-- The relation is kept when an exposed session takes the same AK `a` in the slot world and in
the copy: the functionality marks it compromised with the key `a`. -/
theorem LorSimRel.expKey {u₁ u₂ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)}
    {w₁ w₂ : SealTab N Sec Ct × LorSess A} {F : St Sec} {sid : SessionId} {pid : PartyId}
    {r rF : Rec Sec} {a : Sec} (hI : LorSimRel A (u₁, w₁) (((u₂, none), F), w₂))
    (hr : u₂.st.recs (sid, pid) = some r) (hkey : r.key = none)
    (hexp : u₂.st.corrupt pid = true ∨ u₂.st.corrupt r.peer = true)
    (hF : F.recs (sid, pid) = some rF) (hFp : rF.peer = r.peer) (hFr : rF.role = r.role) :
    LorSimRel A (setKeyAK u₁ (sid, pid) a u₁.ro, w₁)
      (((setKeyAK u₂ (sid, pid) a u₂.ro, none),
        setRec F (sid, pid) { rF with status := .compromised, key := some a }), w₂) := by
  have hco : u₁.st.corrupt = u₂.st.corrupt := by
    have h := congrArg (fun v => v.st.corrupt) hI.er
    exact h
  have hak : u₂.ak (sid, pid) = none := by
    rw [← (hI.keyAk (sid, pid)).2]
    simp [keyOf, hr, hkey]
  have hak₁ : u₁.ak (sid, pid) = none := by
    have h := akNone_of_eraseK hI.er (sid, pid)
    simpa [hak] using h
  have hr₁ : u₁.st.recs (sid, pid) = some r := by
    have h := recs_of_eraseK hI.er (sid, pid)
    rw [hr] at h
    rcases h1 : u₁.st.recs (sid, pid) with _ | r₁
    · simp [h1] at h
    · simp only [h1, Option.map_some, Option.some.injEq] at h
      cases r₁
      cases r
      simp_all [Rec.mapKey]
  have hst : r.status = .fresh := hI.sfresh _ _ hr₁
  have hFc : F.corrupt = u₂.st.corrupt := hI.fcorrupt.trans hco
  have hFk : rF.key = none := by
    have h := hI.fkey (sid, pid)
    rw [(hI.keyAk (sid, pid)).1] at h
    have h2 : u₁.ak (sid, pid) = none := hak₁
    simpa [keyOf, hF, h2] using h
  refine ⟨hI.sess, rfl, ?_, hI.idx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hI.tab, hI.tabNone, ?_,
    ?_, ?_, hI.uniq, fun x hx => by
      rw [notices_setKeyAK]
      exact hI.notice x (by rw [recs_isSome_setKeyAK] at hx; exact hx),
    fun x hx => by
      rw [recs_isSome_setKeyAK]
      exact hI.cliRec x hx⟩
  · have e := hI.er
    have hakE : ∀ y, (u₁.ak y).map (fun _ => (default : Sec)) =
        (u₂.ak y).map (fun _ => default) := fun y => by
      have h := congrArg (fun v => v.ak y) hI.er
      exact h
    have hakU : (fun y => (Function.update u₁.ak (sid, pid) (some a) y).map
        (fun _ => (default : Sec))) =
        fun y => (Function.update u₂.ak (sid, pid) (some a) y).map (fun _ => default) := by
      funext y
      by_cases hy : y = (sid, pid)
      · subst hy
        simp
      · simp only [Function.update_of_ne hy]
        exact hakE y
    simp only [eraseK, PRStT.mk.injEq] at e
    simp only [eraseK, setKeyAK, hr₁, hr, setRec_mapKey, PRStT.mk.injEq]
    grind [Rec.mapKey]
  · intro x r' hx
    simp only [setKeyAK, hr₁, setRec, Function.update_apply] at hx
    split_ifs at hx
    · simp only [Option.some.injEq] at hx
      subst hx
      simp [hst]
    · exact hI.sfresh x r' hx
  · simp only [setKeyAK, hr₁, setRec]
    exact hI.fcorrupt
  · intro x
    simp only [setKeyAK, hr₁, setRec, Function.update_apply]
    split_ifs
    · simp [hFp, hFr]
    · exact hI.frecs x
  · intro x
    have h := hI.keyAk x
    simp only [setKeyAK, hr₁, hr, setRec, keyOf, Function.update_apply] at h ⊢
    split_ifs <;> simp_all
  · intro x
    have h := hI.fkey x
    simp only [setKeyAK, hr₁, setRec, keyOf, Function.update_apply] at h ⊢
    split_ifs <;> simp_all
  · intro x r' hx
    simp only [setRec, Function.update_apply] at hx
    split_ifs at hx
    · simp only [Option.some.injEq] at hx
      subst hx
      simp
    · exact hI.fstatus x r' hx
  · intro y hy
    by_cases hyx : y = (sid, pid)
    · subst hyx
      simp [setKeyAK]
    have h := hI.akOff y fun r' hr' =>
      hy r' (by simpa [setRec, Function.update_of_ne hyx] using hr')
    simp only [setKeyAK, Function.update_of_ne hyx]
    exact h
  · intro y r' hy hc hk'
    by_cases hyx : y = (sid, pid)
    · subst hyx
      simp only [setRec, Function.update_self, Option.some.injEq] at hy
      subst hy
      simp at hc
    · have hold : keyOf F (y.1, r'.peer) = none := by
        by_cases hz : (y.1, r'.peer) = (sid, pid)
        · rw [hz]
          simp [keyOf, hF, hFk]
        · simpa [keyOf, setRec, Function.update_of_ne hz] using hk'
      have hy' : F.recs y = some r' := by simpa [setRec, Function.update_of_ne hyx] using hy
      simpa [setRec] using hI.hidden y r' hy' hc hold
  · intro y r' hy hc hi
    by_cases hyx : y = (sid, pid)
    · subst hyx
      simp only [setRec, Function.update_self, Option.some.injEq] at hy
      subst hy
      simp at hc
    have hy' : F.recs y = some r' := by simpa [setRec, Function.update_of_ne hyx] using hy
    obtain ⟨⟨p', hp1, hp2, hp3⟩, hak2⟩ := hI.hiddenInit y r' hy' hc hi
    have hrk : r'.key ≠ none := fun h => by
      have h' := (hI.fstatus y r' hy').2 h
      rw [hc] at h'
      cases h'
    have hzx : (y.1, r'.peer) ≠ (sid, pid) := by
      intro hz
      rw [hz, hF, Option.some.injEq] at hp1
      subst hp1
      exact hrk (by rw [← hp3]; exact hFk)
    refine ⟨⟨p', ?_, hp2, hp3⟩, ?_⟩
    · simpa [setRec, Function.update_of_ne hzx] using hp1
    · simp only [setKeyAK, Function.update_of_ne hzx, Function.update_of_ne hyx]
      exact hak2
  · intro j e e' he he' i hi
    obtain ⟨sid', kk, c, n1', a₀, σ', rp', Z', hi', h1, h2, r'', hr'', hc', hrl⟩ :=
      hI.tabAk j e e' he he' i hi
    have hne' : (sid', kk) ≠ (sid, pid) := by
      intro h
      rw [h, hak₁] at h1
      cases h1
    refine ⟨sid', kk, c, n1', a₀, σ', rp', Z', hi', ?_, ?_, r'', ?_, hc', hrl⟩
    · simp only [setKeyAK, Function.update_of_ne hne']
      exact h1
    · simp only [setKeyAK, Function.update_of_ne hne']
      exact h2
    · simp only [setKeyAK, hr₁, setRec, Function.update_of_ne hne']
      exact hr''
  · intro x r' hx
    simp only [setRec, Function.update_apply] at hx ⊢
    split_ifs at hx
    · simp only [Option.some.injEq] at hx
      subst hx
      rename_i hxx
      subst hxx
      rw [hFc, hFp]
      exact fun _ => hexp
    · exact hI.fcompr x r' hx
  · intro x r' xs n1' n2' rq hx hc
    simp only [setKeyAK, hr₁, setRec, Function.update_apply] at hx hc
    split_ifs at hx with hxx
    · subst hxx
      simp only [Option.some.injEq] at hx
      subst hx
      exact hI.cliReq _ r xs n1' n2' rq hr₁ hc
    · exact hI.cliReq x r' xs n1' n2' rq hx hc

end H3

end CatCrypt.Crypto.PKINIT
