/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PKINIT.SquareCtxtLorH3Drive

/-!
# PKINIT: answers at exposed sessions

The relation `LorSimRel` after a seal at an exposed session, and the couplings of the answers
of the KDC in the modes `draw` and `read` at an exposed session.

## Main results

* `LorSimRel.sealExp`
* `drawExp_answer_coupled`
* `readExp_answer_coupled`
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
  [DecidableEq M] [DecidableEq W] [DecidableEq Sec] [DecidableEq Ct] [Inhabited N] in
/-- The relation is kept when the slot world and the copy log the same KDC signature. -/
theorem LorSimRel.signed {u₁ u₂ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)}
    {w₁ w₂ : SealTab N Sec Ct × LorSess A} {F : St Sec}
    (hI : LorSimRel A (u₁, w₁) (((u₂, none), F), w₂)) (p : PartyId) (D : M) :
    LorSimRel A (signedK u₁ p D, w₁) (((signedK u₂ p D, none), F), w₂) :=
  { hI with
    er := by
      have e := hI.er
      simp only [signedK, eraseK, PRStT.mk.injEq] at e ⊢
      grind }

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [DecidableEq Sec] [DecidableEq Ct] [Inhabited N] in
/-- The relation is kept when the slot world and the copy record the same seal at a slot below
the counter whose input names a KDC session with that AK on both sides. -/
theorem LorSimRel.tabAdd {v₁ v₂ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)}
    {T₁ T₂ : SealTab N Sec Ct} {m : LorSess A} {G : St Sec}
    (hI : LorSimRel A (v₁, (T₁, m)) (((v₂, none), G), (T₂, m))) (j : ℕ)
    (p : Sec × N × PartyId) (ct : Ct) (hj : j < v₂.ro.2.2)
    (hak : ∀ i, (i, j) ∈ v₁.ro.2.1 →
      ∃ (sid : SessionId) (kk c : PartyId) (n1 : N) (a : M) (σ : Sig) (rp : M) (Z : W),
        i = kdfIn A c kk (A.asReq (A.body sid c kk n1) a σ) rp Z ∧
          v₁.ak (sid, kk) = some p.1 ∧ v₂.ak (sid, kk) = some p.1 ∧
          ∃ r, v₁.st.recs (sid, kk) = some r ∧ r.peer = c ∧ r.role = .responder) :
    LorSimRel A (v₁, (Function.update T₁ j (some ((), p, ct)), m))
      (((v₂, none), G), (Function.update T₂ j (some ((), p, ct)), m)) :=
  { hI with
    tab := by
      intro k
      by_cases hk : k = j
      · subst hk
        simp
      · simp only [Function.update_of_ne hk]
        exact hI.tab k
    tabNone := by
      intro k hk
      have hne : k ≠ j := by
        have : j < k := lt_of_lt_of_le hj hk
        omega
      simp only [Function.update_of_ne hne]
      exact hI.tabNone k hk
    tabAk := by
      intro k e e' h1 h2 i hi
      by_cases hk : k = j
      · subst hk
        simp only [Function.update_self, Option.some.injEq] at h1 h2
        subst h1 h2
        exact hak i hi
      · simp only [Function.update_of_ne hk] at h1 h2
        exact hI.tabAk k e e' h1 h2 i hi }

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [DecidableEq Sec] [DecidableEq Ct] [Inhabited N] in
/-- The relation is kept when both worlds take the same left-or-right sessions. -/
theorem LorSimRel.lorSess {v₁ v₂ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)}
    {T₁ T₂ : SealTab N Sec Ct} {m : LorSess A} {G : St Sec}
    (hI : LorSimRel A (v₁, (T₁, m)) (((v₂, none), G), (T₂, m))) (m' : LorSess A) :
    LorSimRel A (v₁, (T₁, m')) (((v₂, none), G), (T₂, m')) :=
  { hI with sess := rfl }

omit [DecidableEq Ct] [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N]
  [DecidableEq Tm] [DecidableEq M] [DecidableEq W] [DecidableEq Sec] [Inhabited N] in
/-- The relation is kept when an exposed KDC session seals its reply under a new slot with the
same AK in the slot world and in the copy: the functionality marks the session compromised
with that AK. -/
theorem LorSimRel.sealExp {u₁ u₂ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)}
    {w₁ w₂ : SealTab N Sec Ct × LorSess A} {F : St Sec} {sid : SessionId} {pid : PartyId}
    {r rF : Rec Sec} (hI : LorSimRel A (u₁, w₁) (((u₂, none), F), w₂))
    (hr : u₂.st.recs (sid, pid) = some r) (hkey : r.key = none)
    (hexp : u₂.st.corrupt pid = true ∨ u₂.st.corrupt r.peer = true)
    (hrole : r.role = .responder)
    (hF : F.recs (sid, pid) = some rF) (hFp : rF.peer = r.peer) (hFr : rF.role = r.role)
    (hj : w₁.1 u₂.ro.2.2 = none)
    (L₁ L₂ : PartyId → List (PartyId × Tm)) (hL : L₁ = L₂) (D : M)
    (n1 : N) (aa rp : M) (σ : Sig) (Z : W) (a : Sec) (ct : Ct) (m' : LorSess A) :
    LorSimRel A
      (setKeyAK (signedK { u₁ with cache := L₁, ro := u₂.ro } pid D) (sid, pid) a
        (u₂.ro.1, (kdfIn A r.peer pid (A.asReq (A.body sid r.peer pid n1) aa σ) rp Z,
          u₂.ro.2.2) :: u₂.ro.2.1, u₂.ro.2.2 + 1),
        Function.update w₁.1 u₂.ro.2.2 (some ((), (a, n1, pid), ct)), m')
      (((setKeyAK (signedK { u₂ with cache := L₂ } pid D) (sid, pid) a
        (u₂.ro.1, (kdfIn A r.peer pid (A.asReq (A.body sid r.peer pid n1) aa σ) rp Z,
          u₂.ro.2.2) :: u₂.ro.2.1, u₂.ro.2.2 + 1), none),
        setRec F (sid, pid) { rF with status := .compromised, key := some a }),
        Function.update w₂.1 u₂.ro.2.2 (some ((), (a, n1, pid), ct)), m') := by
  have hr₁ : u₁.st.recs (sid, pid) = some r := by
    have h := recs_of_eraseK hI.er (sid, pid)
    rw [hr] at h
    rcases h1 : u₁.st.recs (sid, pid) with _ | r₁
    · simp [h1] at h
    · simp only [h1, Option.map_some, Option.some.injEq] at h
      cases r₁
      cases r
      simp_all [Rec.mapKey]
  have h0 := hI.sealNone A hj L₁ L₂ hL
    (kdfIn A r.peer pid (A.asReq (A.body sid r.peer pid n1) aa σ) rp Z) m'
  have h1 := (h0.signed A pid D).expKey A (r := r) (rF := rF) (a := a) hr hkey hexp hF hFp hFr
  refine h1.tabAdd A u₂.ro.2.2 (a, n1, pid) ct (by simp [setKeyAK, signedK]) ?_
  intro i hi
  simp only [setKeyAK, signedK, List.mem_cons, Prod.mk.injEq] at hi
  rcases hi with ⟨rfl, -⟩ | hi
  · refine ⟨sid, pid, r.peer, n1, aa, σ, rp, Z, rfl, by simp [setKeyAK], by simp [setKeyAK],
      { r with key := some a }, by simp [setKeyAK, signedK, hr₁, setRec], rfl, hrole⟩
  · have := hI.idx _ hi
    simp at this

omit [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm] in
/-- The answer of an exposed KDC session in the mode `draw`: the slot world and the copy seal
under a new slot with the same uniform AK, which the functionality takes as the adversary key. -/
theorem drawExp_answer_coupled (q : ℕ) (u₁ u₂ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec))
    (w₁ w₂ : SealTab N Sec Ct × LorSess A) (F : St Sec) (sid : SessionId) (pid : PartyId)
    (r : Rec Sec) (t : Tm) (n1 n2 : N) (X : W) (σ : Sig) (lk : VK × SK)
    (hI : LorSimRel A (u₁, w₁) (((u₂, none), F), w₂)) (hlt : u₂.ro.2.2 < q)
    (hl₁ : u₁.ltK pid = some lk) (hl₂ : u₂.ltK pid = some lk)
    (hr : u₂.st.recs (sid, pid) = some r) (hrole : r.role = .responder) (hkey : r.key = none)
    (hak : u₂.ak (sid, pid) = none) (hk : u₂.st.corrupt pid = true) :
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
  refine coupled_bind (coupled_same _) fun a a' ha => ?_
  subst ha
  refine coupled_bind (coupled_same _) fun e e' he => ?_
  subst he
  obtain ⟨_ | ct, m'⟩ := e
  · simp only [Function.comp_apply, Option.map, lkdcOut, OracleAdv.bind, OracleAdv.run_ret,
      OracleAdv.run_rand, PMF.pure_map]
    rw [completeL_of_newAK _ _ _ _ (by simp [newAK, hak])]
    simp only [liftPDec, OracleGameUpToBad.driveP, PMF.pure_bind, PMF.pure_map]
    refine coupled_pure ⟨rfl, ?_⟩
    have hca : u₁.cache = u₂.cache := by
      have h := congrArg PRStT.cache hI.er
      exact h
    exact hI.sealNone A hj _ _ (by rw [hca]) _ m'
  · simp only [Function.comp_apply, Option.map, lkdcOut, OracleAdv.bind, OracleAdv.run_ret,
      OracleAdv.run_rand, PMF.pure_map]
    have hco : u₁.st.corrupt = u₂.st.corrupt := congrArg (fun v => v.st.corrupt) hI.er
    have hFc : F.corrupt = u₂.st.corrupt := hI.fcorrupt.trans hco
    have hr₁ : u₁.st.recs (sid, pid) = some r := by
      have h := recs_of_eraseK hI.er (sid, pid)
      rw [hr] at h
      rcases h1 : u₁.st.recs (sid, pid) with _ | r₁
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
    have hexF : Exposed F (sid, pid) rF := Or.inl (by rw [hFc]; exact hk)
    have hG : ∀ kf, newKeyStep F (sid, pid) a kf =
        setRec F (sid, pid) { rF with status := .compromised, key := some a } :=
      fun kf => newKey_exp hF hFk hexF a kf
    rw [driveP_completeL_exp u₂ _ sid pid _ F a { r with key := some a } _ (by simp [hak]) ?_ ?_ ?_
      hG]
    · simp only [PMF.pure_bind, PMF.pure_map]
      refine coupled_pure ⟨rfl, ?_⟩
      have hca : u₁.cache = u₂.cache := by
        have h := congrArg PRStT.cache hI.er
        exact h
      exact hI.sealExp A hr hkey (Or.inl hk) hrole hF hFp hFr hj _ _ (by rw [hca]) _ n1 _ _ σ _
        a ct m'
    · simp [setKeyAK]
    · simp [setKeyAK, signedK, hr, setRec]
    · simp [Exposed, setKeyAK, signedK, hr, setRec, hk]

omit [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm] in
/-- The answer of an exposed KDC session in the mode `read`: the slot world and the copy derive
the same key handle, draw the same AK and seal alike. -/
theorem readExp_answer_coupled (q : ℕ) (u₁ u₂ : PRStT S W N Tm M VK SK Sec (LinkT W M Sec))
    (w₁ w₂ : SealTab N Sec Ct × LorSess A) (F : St Sec) (sid : SessionId) (pid : PartyId)
    (r : Rec Sec) (t : Tm) (n1 n2 : N) (X : W) (σ : Sig) (lk : VK × SK)
    (hI : LorSimRel A (u₁, w₁) (((u₂, none), F), w₂)) (hlt : u₂.ro.2.2 < q)
    (hl₁ : u₁.ltK pid = some lk) (hl₂ : u₂.ltK pid = some lk)
    (hr : u₂.st.recs (sid, pid) = some r) (hrole : r.role = .responder) (hkey : r.key = none)
    (hak : u₂.ak (sid, pid) = none)
    (hexp : u₂.st.corrupt pid = true ∨ u₂.st.corrupt r.peer = true) :
    Coupled
      (PMF.map (fun x => (x.1.2, x.1.1, x.2)) (OracleAdv.run (sealO A q)
        ((lkdcAnswer A .read u₁ (sid, pid) r t n1 n2 X σ).bind fun p =>
          .ret (p.2, Sum.inr p.1)) w₁))
      (PMF.map (fun x => (x.1.2, x.1.1, x.2)) (OracleAdv.run (sealO A q)
        (((lkdcAnswer A .read u₂ (sid, pid) r t n1 n2 X σ).bind fun p =>
            .ret (completeL u₂ p.2 (sid, pid) p.1)).bind fun q =>
          .rand (OracleGameUpToBad.driveP fStepP resFwd
            (finFwd (Messaging.SignalStackUC.fwdOut POut.ack)) 0 q.1 (liftPDec q.2) F)
            fun p => .ret ((p.1, p.2.1), p.2.2)) w₂))
      fun z₁ z₂ => z₁.1 = z₂.1 ∧ LorSimRel A z₁.2 z₂.2 := by
  have hro : u₁.ro = u₂.ro := by
    have h := congrArg PRStT.ro hI.er
    exact h
  have hca : u₁.cache = u₂.cache := by
    have h := congrArg PRStT.cache hI.er
    exact h
  have hco : u₁.st.corrupt = u₂.st.corrupt := congrArg (fun v => v.st.corrupt) hI.er
  have hFc : F.corrupt = u₂.st.corrupt := hI.fcorrupt.trans hco
  have hr₁ : u₁.st.recs (sid, pid) = some r := by
    have h := recs_of_eraseK hI.er (sid, pid)
    rw [hr] at h
    rcases h1 : u₁.st.recs (sid, pid) with _ | r₁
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
  have hexv : ∀ (v : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)) (a : Sec) (ro' : LinkT W M Sec),
      v.st = u₂.st → Exposed (setKeyAK v (sid, pid) a ro').st (sid, pid)
        { r with key := some a } := by
    intro v a ro' hv
    simp only [Exposed, setKeyAK, hv, hr, setRec]
    rcases hexp with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hG : ∀ a kf, newKeyStep F (sid, pid) a kf =
      setRec F (sid, pid) { rF with status := .compromised, key := some a } :=
    fun a kf => newKey_exp hF hFk hexF a kf
  simp only [lkdcAnswer, ltKAt, hl₁, hl₂, OracleAdv.bind, OracleAdv.run_rand, PMF.pure_bind,
    PMF.map_bind, hro]
  refine coupled_bind (coupled_same _) fun y y' hy => ?_
  subst hy
  refine coupled_bind (coupled_same _) fun σk σk' hσ => ?_
  subst hσ
  unfold linkDerive
  rcases hl : u₂.ro.2.1.lookup (kdfIn A r.peer pid
      (A.asReq (A.body sid r.peer pid n1)
        (A.authPack t n2 (A.cksum (A.body sid r.peer pid n1)) X) σ)
      (A.asRep (A.dhKeyInfo (A.pub y) n2) σk) (A.dh y X)) with _ | j
  · dsimp only
    simp only [PMF.bind_map, Function.comp_def]
    refine coupled_bind (coupled_same _) fun p p' hp => ?_
    subst hp
    refine coupled_bind (coupled_same _) fun a a' ha => ?_
    subst ha
    simp only [linkSeal, OracleAdv.bind, OracleAdv.run_rand, PMF.map_bind]
    refine coupled_bind (coupled_same _) fun c c' hc => ?_
    subst hc
    simp only [lkdcOut, OracleAdv.bind, OracleAdv.run_ret,
      OracleAdv.run_rand, PMF.pure_map]
    rw [driveP_completeL_exp u₂ _ sid pid _ F a { r with key := some a } _ (by simp [hak])
      (by simp [setKeyAK]) (by simp [setKeyAK, signedK, hr, setRec]) ?_ (hG a)]
    · simp only [PMF.pure_bind, PMF.pure_map]
      refine coupled_pure ⟨rfl, ?_⟩
      rw [← hca]
      exact (((hI.roTab A p.2).cache A _).signed A pid _).expKey A hr hkey hexp hF hFp hFr
    · exact hexv _ _ _ rfl
  · dsimp only
    simp only [PMF.pure_bind]
    have hjm := mem_of_lookup_eq_some hl
    have hjq : j < u₂.ro.2.2 := hI.idx _ hjm
    have hv₁ : ({ u₁ with ro := u₂.ro } : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)) = u₁ := by
      rw [← hro]
    have hI₀ : LorSimRel A ({ u₁ with ro := u₂.ro }, w₁) (((u₂, none), F), w₂) := by
      rw [hv₁]
      exact hI
    obtain ⟨t₁, m₁⟩ := w₁
    obtain ⟨t₂, m₂⟩ := w₂
    obtain rfl : m₁ = m₂ := hI.sess
    refine coupled_bind (coupled_same _) fun a a' ha => ?_
    subst ha
    simp only [linkSeal, OracleAdv.bind, OracleAdv.run_query]
    have ht := hI.tab j
    rcases h₂ : t₂ j with _ | e₂
    · have h₁ : t₁ j = none := by simpa [h₂] using ht
      rw [sealO_enc_none A q _ j (by omega) _ h₁, sealO_enc_none A q _ j (by omega) _ h₂]
      simp only [PMF.bind_map, PMF.map_bind]
      refine coupled_bind (coupled_same _) fun e e' he => ?_
      subst he
      obtain ⟨_ | ct, m'⟩ := e
      · simp only [Function.comp_apply, Option.map, lkdcOut, OracleAdv.bind, OracleAdv.run_ret,
          OracleAdv.run_rand, PMF.pure_map]
        rw [completeL_of_newAK _ _ _ _ (by simp [newAK, hak])]
        simp only [liftPDec, OracleGameUpToBad.driveP, PMF.pure_bind, PMF.pure_map]
        refine coupled_pure ⟨rfl, ?_⟩
        rw [← hca]
        exact (hI₀.cache A _).lorSess A m'
      · simp only [Function.comp_apply, Option.map, lkdcOut, OracleAdv.bind, OracleAdv.run_ret,
          OracleAdv.run_rand, PMF.pure_map]
        rw [driveP_completeL_exp u₂ _ sid pid _ F a { r with key := some a } _ (by simp [hak])
      (by simp [setKeyAK]) (by simp [setKeyAK, signedK, hr, setRec]) ?_ (hG a)]
        · simp only [PMF.pure_bind, PMF.pure_map]
          refine coupled_pure ⟨rfl, ?_⟩
          rw [← hca]
          refine ((((hI₀.cache A _).signed A pid _).expKey A hr hkey hexp hF hFp hFr).lorSess A
            m').tabAdd A j (a, n1, pid) ct hjq ?_
          intro i hi
          have hii := hI.uniq _ _ _ hi hjm
          subst hii
          exact ⟨sid, pid, r.peer, n1, _, σ, _, _, rfl, by simp [setKeyAK], by simp [setKeyAK],
            { r with key := some a }, by simp [setKeyAK, signedK, hr₁, setRec], rfl, hrole⟩
        · exact hexv _ _ _ rfl
    · have h₁ : (t₁ j).isSome := by
        simp only [h₂] at ht
        rcases h : t₁ j <;> simp_all
      rw [sealO_enc_some A q _ j _ h₁, sealO_enc_some A q _ j _ (by simp [h₂])]
      simp only [lkdcOut, OracleAdv.bind, OracleAdv.run_ret,
        OracleAdv.run_rand, PMF.pure_map, PMF.pure_bind]
      rw [completeL_of_newAK _ _ _ _ (by simp [newAK, hak])]
      simp only [liftPDec, OracleGameUpToBad.driveP, PMF.pure_bind, PMF.pure_map]
      refine coupled_pure ⟨rfl, ?_⟩
      rw [← hca]
      exact hI₀.cache A _

end H3

end CatCrypt.Crypto.PKINIT
