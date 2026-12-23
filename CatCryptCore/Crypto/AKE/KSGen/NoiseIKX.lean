/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.KSGen.CoupleX
public import CatCryptCore.Crypto.AKE.KSGen.NoiseIKProt

/-!
# Noise IK: the obligations of the vertical remainder for `KRelX`

The obligations of Noise IK at every event that completes no session, for the relation `KRelX`
(the left keys are the keys of the functionality), with `SEq := IKEq` (the protocol states are
equal up to the values of the keys: the records under `eraseSt`, every other component equal) and
`GRel := Eq`.

## Main definitions

* `GProg.Rel`, `GProg.run_couples_rel` — two activation programs of the same shape with related
  returned values, and the coupling of their runs against the same oracle from the same state.
* `eraseRec`, `eraseSt`, `IKEq` — records with the key values forgotten; states equal up to the
  key values.

## Main results

* `ik_honObX` — **`HonObX` at every honest event**, `getKey` included.
* `ik_quietObX` — **`QuietObX` at every adversary event that delivers no key** (`idle`, `poll`,
  `pub`, `corrupt`, `send1`).
* `ik_coupleStepX` — **the vertical remainder of Noise IK from its completing events**: the
  per-step coupling for `KRelX` holds for every bad event at which `recv1` and `recv2` are coupled.
* `ik_gap_le_of_recv` — the same as a bound on the distance of the two worlds.

## What remains

The couplings at `recv1` and `recv2`. Their premises `hP` and `hK` of `couples_step_of_kfG` /
`couples_step_of_copyG` are `usesOnce_ikStep_recv1`, `usesOnce_ikStep_recv2` and `ik_pOf_uniform`
(`NoiseIKUse.lean`); the per-key couplings (the link at `newKey` / `newKeyUnlinked`, with the
partner criterion of `ikKeyH_inj`) and the bound on the bad event are open.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.KSGen

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.TLS.KeySchedule (IH)
open CatCrypt.XDijkstra (Couples Couples_pure Couples_bind Couples_same Couples_mono_rel)

/-! ## Programs of the same shape -/

namespace GProg

variable {Q R H T VK SK Sig Sec α β : Type}

/-- **Two programs of the same shape** (same queries, same signing and code inputs) whose
returned values are related by `Rr`. -/
def Rel (Rr : α → β → Prop) : GProg Q R H T VK SK Sig Sec α → GProg Q R H T VK SK Sig Sec β → Prop
  | .ret a, .ret b => Rr a b
  | .ret _, .ask _ _ => False
  | .ret _, .keygen _ _ => False
  | .ret _, .sign _ _ _ _ => False
  | .ret _, .mac _ _ _ _ _ => False
  | .ask _ _, .ret _ => False
  | .ask q k, .ask q' k' => q = q' ∧ ∀ r, Rel Rr (k r) (k' r)
  | .ask _ _, .keygen _ _ => False
  | .ask _ _, .sign _ _ _ _ => False
  | .ask _ _, .mac _ _ _ _ _ => False
  | .keygen _ _, .ret _ => False
  | .keygen _ _, .ask _ _ => False
  | .keygen p k, .keygen p' k' => p = p' ∧ ∀ l, Rel Rr (k l) (k' l)
  | .keygen _ _, .sign _ _ _ _ => False
  | .keygen _ _, .mac _ _ _ _ _ => False
  | .sign _ _ _ _, .ret _ => False
  | .sign _ _ _ _, .ask _ _ => False
  | .sign _ _ _ _, .keygen _ _ => False
  | .sign p sk t k, .sign p' sk' t' k' => p = p' ∧ sk = sk' ∧ t = t' ∧ ∀ s, Rel Rr (k s) (k' s)
  | .sign _ _ _ _, .mac _ _ _ _ _ => False
  | .mac _ _ _ _ _, .ret _ => False
  | .mac _ _ _ _ _, .ask _ _ => False
  | .mac _ _ _ _ _, .keygen _ _ => False
  | .mac _ _ _ _ _, .sign _ _ _ _ => False
  | .mac _ key _ t k, .mac _ key' _ t' k' => key = key' ∧ t = t' ∧ ∀ v, Rel Rr (k v) (k' v)

/-- **The runs of two programs of the same shape** against the same oracle from the same state are
coupled for related returned values and equal oracle states. -/
theorem run_couples_rel {S : Type} (Al : GAlg T VK SK Sig Sec) (O : S → Q → PMF (R × S))
    (Rr : α → β → Prop) (p : GProg Q R H T VK SK Sig Sec α) :
    ∀ (q : GProg Q R H T VK SK Sig Sec β), Rel Rr p q → ∀ g,
      Couples (OracleAdv.run O (p.toAdv Al) g) (OracleAdv.run O (q.toAdv Al) g)
        (fun x y => Rr x.1 y.1 ∧ x.2 = y.2) := by
  induction p with
  | ret a =>
    intro q h g
    cases q <;> simp only [Rel] at h
    simp only [toAdv, OracleAdv.run_ret]
    exact Couples_pure ⟨h, rfl⟩
  | ask d k ih =>
    intro q h g
    cases q <;> simp only [Rel] at h
    obtain ⟨rfl, hk⟩ := h
    simp only [toAdv, OracleAdv.run_query]
    refine Couples_bind (Couples_same _) fun y y' hy => ?_
    subst hy
    exact ih y.1 _ (hk y.1) y.2
  | keygen pid k ih =>
    intro q h g
    cases q <;> simp only [Rel] at h
    obtain ⟨-, hk⟩ := h
    simp only [toAdv, OracleAdv.run_rand]
    refine Couples_bind (Couples_same _) fun l l' hl => ?_
    subst hl
    exact ih l _ (hk l) g
  | sign pid sk t k ih =>
    intro q h g
    cases q <;> simp only [Rel] at h
    obtain ⟨-, rfl, rfl, hk⟩ := h
    simp only [toAdv, OracleAdv.run_rand]
    refine Couples_bind (Couples_same _) fun l l' hl => ?_
    subst hl
    exact ih l _ (hk l) g
  | mac hd key hon t k ih =>
    intro q h g
    cases q <;> simp only [Rel] at h
    obtain ⟨rfl, rfl, hk⟩ := h
    exact ih _ _ (hk _) g

end GProg

section RelGen

variable {N L SH SQ SA W A Hs Sec T VK SK Sig α β : Type} {Rr : α → β → Prop}

theorem rel_askHdlG (q : HQ N L SH SQ W A Hs Sec)
    {fail : KProg N L SH SQ SA W A Hs Sec T VK SK Sig α}
    {fail' : KProg N L SH SQ SA W A Hs Sec T VK SK Sig β}
    {k : GH N SH A → KProg N L SH SQ SA W A Hs Sec T VK SK Sig α}
    {k' : GH N SH A → KProg N L SH SQ SA W A Hs Sec T VK SK Sig β}
    (hf : GProg.Rel Rr fail fail') (hk : ∀ h, GProg.Rel Rr (k h) (k' h)) :
    GProg.Rel Rr (askHdlG q fail k) (askHdlG q fail' k') := by
  refine ⟨rfl, fun r => ?_⟩
  rcases r with ⟨_, c⟩
  cases c <;> first | exact hf | exact hk _

theorem rel_askKeyG (q : HQ N L SH SQ W A Hs Sec)
    {fail : KProg N L SH SQ SA W A Hs Sec T VK SK Sig α}
    {fail' : KProg N L SH SQ SA W A Hs Sec T VK SK Sig β}
    {k : Sec → Bool → KProg N L SH SQ SA W A Hs Sec T VK SK Sig α}
    {k' : Sec → Bool → KProg N L SH SQ SA W A Hs Sec T VK SK Sig β}
    (hf : GProg.Rel Rr fail fail') (hk : ∀ v b, GProg.Rel Rr (k v b) (k' v b)) :
    GProg.Rel Rr (askKeyG q fail k) (askKeyG q fail' k') := by
  refine ⟨rfl, fun r => ?_⟩
  rcases r with ⟨_, c⟩
  cases c <;> first | exact hf | exact hk _ _

theorem rel_xpdAll (hp : GH N SH A) (arg : N → A)
    {fail : KProg N L SH SQ SA W A Hs Sec T VK SK Sig α}
    {fail' : KProg N L SH SQ SA W A Hs Sec T VK SK Sig β} (hf : GProg.Rel Rr fail fail') :
    ∀ (ns : List N) {k : List (GH N SH A) → KProg N L SH SQ SA W A Hs Sec T VK SK Sig α}
      {k' : List (GH N SH A) → KProg N L SH SQ SA W A Hs Sec T VK SK Sig β},
      (∀ hs, GProg.Rel Rr (k hs) (k' hs)) →
        GProg.Rel Rr (xpdAll hp arg fail ns k) (xpdAll hp arg fail' ns k')
  | [], _, _, hk => hk []
  | _ :: ns, _, _, hk => rel_askHdlG _ hf fun _ => rel_xpdAll hp arg hf ns fun _ => hk _

theorem rel_stageProg (st : Stage N L) (hs hi : GH N SH A) (arg : N → A)
    {fail : KProg N L SH SQ SA W A Hs Sec T VK SK Sig α}
    {fail' : KProg N L SH SQ SA W A Hs Sec T VK SK Sig β}
    {k : GH N SH A → List (GH N SH A) → KProg N L SH SQ SA W A Hs Sec T VK SK Sig α}
    {k' : GH N SH A → List (GH N SH A) → KProg N L SH SQ SA W A Hs Sec T VK SK Sig β}
    (hf : GProg.Rel Rr fail fail') (hk : ∀ hp hs', GProg.Rel Rr (k hp hs') (k' hp hs')) :
    GProg.Rel Rr (stageProg st hs hi arg fail k) (stageProg st hs hi arg fail' k') :=
  rel_askHdlG _ hf fun _ => rel_xpdAll _ _ hf _ fun _ => hk _ _

end RelGen

/-! ## States equal up to the key values -/

section Erase

variable {W A Sec : Type}

/-- A record with its key value forgotten. -/
def eraseRec {K : Type} (r : Rec K) : Rec Unit := ⟨r.peer, r.role, r.status, r.key.map fun _ => ()⟩

/-- The record state with the key values forgotten. -/
def eraseSt {K : Type} (t : St K) : St Unit :=
  ⟨fun x => (t.recs x).map eraseRec, t.corrupt, t.notices, t.cursor⟩

/-- **Two protocol states equal up to the key values**: the records with the key values forgotten
are equal, and so is every other component. -/
structure IKEq (s s' : IKSt W A Sec) : Prop where
  st : eraseSt s.st = eraseSt s'.st
  lt : s.lt = s'.lt
  eph : s.eph = s'.eph
  gen : s.gen = s'.gen
  ini : s.ini = s'.ini
  sent1 : s.sent1 = s'.sent1
  sent2 : s.sent2 = s'.sent2
  done : s.done = s'.done

theorem IKEq.refl (s : IKSt W A Sec) : IKEq s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem IKEq.of_eq {s s' : IKSt W A Sec} (h : s = s') : IKEq s s' := h ▸ IKEq.refl s

theorem IKEq.trans_eq {s s' s'' : IKSt W A Sec} (h : IKEq s s') (h' : s' = s'') : IKEq s s'' :=
  h' ▸ h

theorem eraseSt_recs {K : Type} {t t' : St K} (h : eraseSt t = eraseSt t') (x : Inst) :
    (t.recs x).map eraseRec = (t'.recs x).map eraseRec :=
  congrFun (congrArg St.recs h) x

theorem eraseSt_corruptStep {K : Type} (t : St K) (pid : PartyId) :
    eraseSt (corruptStep t pid) = corruptStep (eraseSt t) pid := rfl

theorem pollStep_eraseSt {K : Type} (t : St K) :
    pollStep (eraseSt t) = (eraseSt (pollStep t).1, (pollStep t).2) := by
  unfold pollStep
  simp only [eraseSt]
  cases t.notices[t.cursor]? <;> rfl

theorem eraseSt_addSession {K : Type} (t : St K) (x : Inst) (peer : PartyId) (role : Role) :
    eraseSt (addSession t x peer role) = addSession (eraseSt t) x peer role := by
  simp only [addSession, eraseSt, Option.isSome_map]
  split_ifs with h
  · rfl
  · congr 1
    funext z
    simp only [Function.update_apply]
    split_ifs <;> rfl

theorem keyOf_addSession_self {K : Type} (t : St K) (x : Inst) (peer : PartyId) (role : Role)
    (z : Inst) : FAKE.keyOf (addSession t x peer role) z = FAKE.keyOf t z := by
  unfold addSession
  split_ifs with h
  · rfl
  · simp only [FAKE.keyOf, Function.update_apply]
    split_ifs with hz
    · subst hz
      simp_all
    · rfl

theorem keyOf_eraseSt {K : Type} (t : St K) (x : Inst) :
    FAKE.keyOf (eraseSt t) x = (FAKE.keyOf t x).map fun _ => () := by
  simp only [FAKE.keyOf, eraseSt]
  rcases t.recs x with _ | r <;> simp [eraseRec]

theorem pendG_eraseSt {K : Type} (t : St K) (pid : PartyId) :
    pendG (eraseSt t) pid = pendG t pid := by
  unfold pendG
  congr 1
  funext n
  simp only [keyOf_eraseSt, Option.isNone_map]
  simp only [eraseSt]
  rcases t.recs (n.sid, n.pid) with _ | r
  · rfl
  · simp [eraseRec]

end Erase

namespace GProg

variable {Q R H T VK SK Sig Sec α β α' β' : Type}

theorem rel_ret {Rr : α → β → Prop} {a : α} {b : β} (h : Rr a b) :
    Rel Rr (.ret a : GProg Q R H T VK SK Sig Sec α) (.ret b) := h

/-- The relation of two binds. -/
theorem rel_bind {Rr : α → β → Prop} {Rr' : α' → β' → Prop} (p : GProg Q R H T VK SK Sig Sec α) :
    ∀ (q : GProg Q R H T VK SK Sig Sec β) (f : α → GProg Q R H T VK SK Sig Sec α')
      (f' : β → GProg Q R H T VK SK Sig Sec β'), Rel Rr p q →
      (∀ a b, Rr a b → Rel Rr' (f a) (f' b)) → Rel Rr' (p.bind f) (q.bind f') := by
  induction p with
  | ret a =>
    intro q f f' h hf
    cases q <;> simp only [Rel] at h
    exact hf _ _ h
  | ask d k ih =>
    intro q f f' h hf
    cases q <;> simp only [Rel] at h
    exact ⟨h.1, fun r => ih r _ f f' (h.2 r) hf⟩
  | keygen pid k ih =>
    intro q f f' h hf
    cases q <;> simp only [Rel] at h
    exact ⟨h.1, fun l => ih l _ f f' (h.2 l) hf⟩
  | sign pid sk t k ih =>
    intro q f f' h hf
    cases q <;> simp only [Rel] at h
    exact ⟨h.1, h.2.1, h.2.2.1, fun s => ih s _ f f' (h.2.2.2 s) hf⟩
  | mac hd key hon t k ih =>
    intro q f f' h hf
    cases q <;> simp only [Rel] at h
    exact ⟨h.1, h.2.1, fun v => ih v _ f f' (h.2.2 v) hf⟩

/-- `AllRet` is monotone in the predicate. -/
theorem allRet_mono {P P' : α → Prop} (hP : ∀ a, P a → P' a) :
    ∀ p : GProg Q R H T VK SK Sig Sec α, AllRet P p → AllRet P' p
  | .ret a, h => hP a h
  | .ask _ k, h => fun r => allRet_mono hP (k r) (h r)
  | .keygen _ k, h => fun l => allRet_mono hP (k l) (h l)
  | .sign _ _ _ k, h => fun s => allRet_mono hP (k s) (h s)
  | .mac _ _ _ _ k, h => fun v => allRet_mono hP (k v) (h v)

end GProg

/-! ## The programs of Noise IK from states equal up to the key values -/

section IKRel

variable {Sc W A Hs Sec Tr VK SK Sig β β' : Type} [DecidableEq W] [DecidableEq Sec]
  {Rr : β → β' → Prop}

/-- The relation of the returned values of the adversary programs: equal outputs and states equal
up to the key values. -/
def IKR (p p' : IKSt W A Sec × IKOut Sc W Sec) : Prop := p.2 = p'.2 ∧ IKEq p.1 p'.1

omit [DecidableEq W] [DecidableEq Sec] in
theorem rel_genProg {s s' : IKSt W A Sec} (hs : IKEq s s')
    {fail : IKProg Sc W A Hs Sec Tr VK SK Sig β} {fail' : IKProg Sc W A Hs Sec Tr VK SK Sig β'}
    {k : ℕ × W → IKSt W A Sec → IKProg Sc W A Hs Sec Tr VK SK Sig β}
    {k' : ℕ × W → IKSt W A Sec → IKProg Sc W A Hs Sec Tr VK SK Sig β'}
    (hf : GProg.Rel Rr fail fail') (hk : ∀ l s₁ s₁', IKEq s₁ s₁' → GProg.Rel Rr (k l s₁) (k' l s₁')) :
    GProg.Rel Rr (genProg s fail k) (genProg s' fail' k') := by
  refine ⟨rfl, fun r => ?_⟩
  rcases r with ⟨_, c⟩
  rcases c with _ | _ | _ | (X | o) | _ | _ | _ | _ | _
  all_goals first
    | exact hf
    | exact hs.gen ▸ hk _ _ _ ⟨hs.st, hs.lt, hs.eph, by rw [hs.gen], hs.ini, hs.sent1, hs.sent2,
        hs.done⟩

omit [DecidableEq W] [DecidableEq Sec] in
theorem rel_ltProg {s s' : IKSt W A Sec} (hs : IKEq s s') (pid : PartyId)
    {fail : IKProg Sc W A Hs Sec Tr VK SK Sig β} {fail' : IKProg Sc W A Hs Sec Tr VK SK Sig β'}
    {k : ℕ × W → IKSt W A Sec → IKProg Sc W A Hs Sec Tr VK SK Sig β}
    {k' : ℕ × W → IKSt W A Sec → IKProg Sc W A Hs Sec Tr VK SK Sig β'}
    (hf : GProg.Rel Rr fail fail') (hk : ∀ l s₁ s₁', IKEq s₁ s₁' → GProg.Rel Rr (k l s₁) (k' l s₁')) :
    GProg.Rel Rr (ltProg s pid fail k) (ltProg s' pid fail' k') := by
  unfold ltProg
  rw [hs.lt]
  rcases s'.lt pid with _ | l
  · exact rel_genProg hs hf fun l s₁ s₁' h1 => hk l _ _
      ⟨h1.st, by rw [h1.lt], h1.eph, h1.gen, h1.ini, h1.sent1, h1.sent2, h1.done⟩
  · exact hk l s s' hs

omit [DecidableEq W] [DecidableEq Sec] in
theorem rel_mixP (a0 : A) (p ck c kn : IKName) (hs : GH IKName (IH W) A) (sh : IH W)
    {fail : IKProg Sc W A Hs Sec Tr VK SK Sig β} {fail' : IKProg Sc W A Hs Sec Tr VK SK Sig β'}
    {kk : GH IKName (IH W) A → GH IKName (IH W) A → IKProg Sc W A Hs Sec Tr VK SK Sig β}
    {kk' : GH IKName (IH W) A → GH IKName (IH W) A → IKProg Sc W A Hs Sec Tr VK SK Sig β'}
    (hf : GProg.Rel Rr fail fail') (hk : ∀ h₁ h₂, GProg.Rel Rr (kk h₁ h₂) (kk' h₁ h₂)) :
    GProg.Rel Rr (mixP a0 p ck c kn hs sh fail kk) (mixP a0 p ck c kn hs sh fail' kk') :=
  rel_stageProg _ _ _ _ hf fun _ outs => by
    rcases outs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    all_goals first | exact hf | exact hk _ _

omit [DecidableEq W] [DecidableEq Sec] in
theorem rel_tagP (h : GH IKName (IH W) A) (n : IKName) (t : Tr)
    {fail : IKProg Sc W A Hs Sec Tr VK SK Sig β} {fail' : IKProg Sc W A Hs Sec Tr VK SK Sig β'}
    {k : Sec → IKProg Sc W A Hs Sec Tr VK SK Sig β} {k' : Sec → IKProg Sc W A Hs Sec Tr VK SK Sig β'}
    (hf : GProg.Rel Rr fail fail') (hk : ∀ v, GProg.Rel Rr (k v) (k' v)) :
    GProg.Rel Rr (tagP h n t fail k) (tagP h n t fail' k') :=
  rel_askKeyG _ hf fun _ _ => ⟨rfl, rfl, fun v => hk v⟩

omit [DecidableEq W] [DecidableEq Sec] in
theorem rel_askReveal (i : ℕ) {k : Option Sc → IKProg Sc W A Hs Sec Tr VK SK Sig β}
    {k' : Option Sc → IKProg Sc W A Hs Sec Tr VK SK Sig β'} (hk : ∀ o, GProg.Rel Rr (k o) (k' o)) :
    GProg.Rel Rr (askReveal i k) (askReveal i k') := by
  refine ⟨rfl, fun r => ?_⟩
  rcases r with ⟨_, c⟩
  rcases c with _ | _ | _ | (X | o) | _ | _ | _ | _ | _
  all_goals exact hk _

variable (Tp : IKTr W Tr) (a0 : A)

omit [DecidableEq W] [DecidableEq Sec] in
theorem rel_ikSend1 {s s' : IKSt W A Sec} (hs : IKEq s s') (x : Inst) :
    GProg.Rel IKR (ikSend1 (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 s x)
      (ikSend1 Tp a0 s' x) := by
  have hr := eraseSt_recs hs.st x
  have hF : GProg.Rel IKR
      (.ret (s, .msg1 none) : IKProg Sc W A Hs Sec Tr VK SK Sig (IKSt W A Sec × IKOut Sc W Sec))
      (.ret (s', .msg1 none)) := GProg.rel_ret ⟨rfl, hs⟩
  unfold ikSend1
  rcases h1 : s.st.recs x with _ | r <;> rcases h2 : s'.st.recs x with _ | r' <;>
    rw [h1, h2] at hr <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq] at hr
  · exact hF
  · obtain ⟨hpeer, hrole, -, hkey'⟩ := (by simpa [eraseRec] using hr :
      r.peer = r'.peer ∧ r.role = r'.role ∧ r.status = r'.status ∧
        r.key.map (fun _ => ()) = r'.key.map (fun _ => ()))
    have hkey : r.key.isNone = r'.key.isNone := by simpa using congrArg Option.isNone hkey'
    dsimp only
    rw [hpeer, hrole, hkey, hs.eph]
    split_ifs
    · refine rel_ltProg hs _ hF fun lr s₁ s₁' h1 => ?_
      refine rel_ltProg h1 _ hF fun li s₂ s₂' h2 => ?_
      refine rel_genProg h2 hF fun le s₃ s₃' h3 => ?_
      refine rel_mixP a0 _ _ _ _ _ _ hF fun hc₁ hk₁ => ?_
      refine rel_tagP _ _ _ hF fun c₁ => ?_
      refine rel_mixP a0 _ _ _ _ _ _ hF fun hc₂ hk₂ => ?_
      refine rel_tagP _ _ _ hF fun c₂ => ?_
      exact GProg.rel_ret ⟨rfl, ⟨h3.st, h3.lt, by rw [h3.eph], h3.gen, by rw [h3.ini],
        by rw [h3.sent1], h3.sent2, h3.done⟩⟩
    · exact hF

omit [DecidableEq W] [DecidableEq Sec] in
theorem pendG_of_ikEq {s s' : IKSt W A Sec} (hs : IKEq s s') (pid : PartyId) :
    pendG s.st pid = pendG s'.st pid := by
  rw [← pendG_eraseSt s.st, hs.st, pendG_eraseSt]

/-- **The adversary programs of Noise IK at an event that delivers no key** from states equal up to
the key values are of the same shape, with equal outputs and states equal up to the key values. -/
theorem rel_ikAdv {s s' : IKSt W A Sec} (hs : IKEq s s') (a : IKEv W Sec)
    (ha : (ikHooks (A := A) (Sc := Sc)).deliverAt a = none) :
    GProg.Rel IKR (ikAdv (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 true s a)
      (ikAdv Tp a0 true s' a) := by
  cases a with
  | idle => exact GProg.rel_ret ⟨rfl, hs⟩
  | poll =>
    have h1 : eraseSt (pollStep s.st).1 = eraseSt (pollStep s'.st).1 := by
      have e1 := congrArg Prod.fst (pollStep_eraseSt s.st)
      have e2 := congrArg Prod.fst (pollStep_eraseSt s'.st)
      simp only at e1 e2
      rw [← e1, ← e2, hs.st]
    have h2 : (pollStep s.st).2 = (pollStep s'.st).2 := by
      have e1 := congrArg Prod.snd (pollStep_eraseSt s.st)
      have e2 := congrArg Prod.snd (pollStep_eraseSt s'.st)
      simp only at e1 e2
      rw [← e1, ← e2, hs.st]
    exact GProg.rel_ret ⟨congrArg IKOut.notice h2,
      ⟨h1, hs.lt, hs.eph, hs.gen, hs.ini, hs.sent1, hs.sent2, hs.done⟩⟩
  | pub pid =>
    dsimp only [ikAdv]
    refine rel_ltProg hs pid ?_ fun _ _ _ h1 => ?_
    · exact GProg.rel_ret ⟨rfl, hs⟩
    · exact GProg.rel_ret ⟨rfl, h1⟩
  | corrupt pid =>
    have hC : IKEq { s with st := corruptStep s.st pid, lt := s'.lt }
        { s' with st := corruptStep s'.st pid } :=
      ⟨by rw [eraseSt_corruptStep, eraseSt_corruptStep, hs.st], rfl, hs.eph, hs.gen, hs.ini,
        hs.sent1, hs.sent2, hs.done⟩
    dsimp only [ikAdv]
    rw [pendG_of_ikEq hs, hs.lt]
    split_ifs
    · exact GProg.rel_ret ⟨rfl, hs⟩
    · rcases s'.lt pid with _ | l
      · exact GProg.rel_ret ⟨rfl, hC⟩
      · exact rel_askReveal _ fun _ => GProg.rel_ret ⟨rfl, hC⟩
  | send1 sid pid => exact rel_ikSend1 Tp a0 hs _
  | recv1 sid pid E S c₁ c₂ => simp [ikHooks] at ha
  | recv2 sid pid E c => simp [ikHooks] at ha

/-- **The records of the state after an adversary event that delivers no key** are those
before. -/
theorem allRet_ikAdv_recs (s : IKSt W A Sec) (a : IKEv W Sec)
    (ha : (ikHooks (A := A) (Sc := Sc)).deliverAt a = none) :
    GProg.AllRet (fun p : IKSt W A Sec × IKOut Sc W Sec => p.1.st.recs = s.st.recs)
      (ikAdv (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 true s a) := by
  cases a with
  | idle => exact rfl
  | poll =>
    show (pollStep s.st).1.recs = s.st.recs
    unfold pollStep
    split <;> rfl
  | pub pid =>
    dsimp only [ikAdv]
    refine allRet_ltProg s pid ?_ fun _ _ h1 _ => ?_
    · exact rfl
    · exact congrArg St.recs h1
  | corrupt pid =>
    dsimp only [ikAdv]
    split_ifs
    · exact rfl
    · rcases s.lt pid with _ | l
      · exact rfl
      · intro r
        rcases r with ⟨_, c⟩
        rcases c with _ | _ | _ | (X | o) | _ | _ | _ | _ | _ <;> exact rfl
  | send1 sid pid =>
    exact GProg.allRet_mono (fun p h => by rw [h.1]) _ (allRet_ikSend1 Tp a0 s (sid, pid))
  | recv1 sid pid E S c₁ c₂ => simp [ikHooks] at ha
  | recv2 sid pid E c => simp [ikHooks] at ha

end IKRel

/-! ## The obligations for `KRelX` -/

section ObX

variable {Sc W A Hs Sec Tr VK SK Sig : Type} [DecidableEq W] [DecidableEq Sec] (Tp : IKTr W Tr)
  (a0 : A) [DecidableEq A] [DecidableEq Hs] [Fintype Sec] [Nonempty Sec]
  (I : KDInst IKName HLab (IH W) (Unit ⊕ ℕ) (W ⊕ Option Sc) W A Hs Sec) (Al : GAlg Tr VK SK Sig Sec)
  (imp : Rec (Sec × Sec) → Bool) (k : (gksSplit I ikSpec.keyNames).Key)

/-- **`QuietObX` at every adversary event of Noise IK that delivers no key**, for states equal up
to the key values (`IKEq`). -/
theorem ik_quietObX (a : IKEv W Sec) (ha : (ikHooks (A := A) (Sc := Sc)).deliverAt a = none) :
    QuietObX I ikSpec.keyNames (ikProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0) Al
      ikHooks imp k IKEq Eq (IKInv imp) a where
  base :=
    { run := by
        intro s s' g g' hs hg
        subst hg
        refine Couples_mono_rel (fun x y h => ⟨h.1.1, h.1.2, h.2⟩)
          (GProg.run_couples_rel Al _
            (fun p p' : IKSt W A Sec × (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) =>
              p.2 = p'.2 ∧ IKEq p.1 p'.1) _ _ ?_ g)
        exact GProg.rel_bind _ _ _ _ (rel_ikAdv Tp a0 hs a ha) fun p p' h =>
          GProg.rel_ret ⟨congrArg Sum.inr h.1, h.2⟩
      adv := ik_adv_out Tp a0 I Al k a
      inv := by
        intro s₀ t g' hI x hx s hs
        obtain ⟨h1, h2⟩ := (ik_quietOb Tp a0 I Al imp k a ha).inv s₀ t g' hI x hx x.1.1 rfl
        refine ⟨h1, fun c hc => ?_⟩
        obtain ⟨he, h3⟩ := h2 c hc
        exact ⟨he ▸ hs, h3⟩ }
  keyL := by
    intro s g x hx z
    have hP := GProg.run_support_allRet Al _
      (fun p : IKSt W A Sec × (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) => p.1.st.recs = s.st.recs) _
      (GProg.allRet_bind _ _ (allRet_ikAdv_recs Tp a0 s a ha)) g x hx
    show FAKE.keyOf x.1.1.st z = FAKE.keyOf s.st z
    unfold FAKE.keyOf
    rw [hP]
  keyF := by
    intro s₀ s₁ c hc t kf z
    cases a with
    | idle => simp [ikHooks] at hc
    | poll =>
      simp only [ikHooks, Option.some.injEq] at hc
      subst hc
      simp only [fStepF, advStepF, FAKE.keyOf]
      unfold pollStep
      split <;> rfl
    | pub pid => simp [ikHooks] at hc
    | corrupt pid =>
      by_cases hp : pendG s₀.st pid = true
      · simp [ikHooks, hp] at hc
      · have hp' : pendG s₀.st pid = false := by simpa using hp
        simp only [ikHooks, hp', Bool.false_eq_true, ite_false, Option.some.injEq] at hc
        subst hc
        rfl
    | send1 sid pid => simp [ikHooks] at hc
    | recv1 sid pid E S c₁ c₂ => simp [ikHooks] at ha
    | recv2 sid pid E c => simp [ikHooks] at ha

/-- **`HonObX` at every honest event of Noise IK**: `newSession` adds the session on every side
(`keyOf_addSession_self`, `linkG_addSession`); `getKey` answers the left key, which is the key of
the functionality by `KeyEq`. -/
theorem ik_honObX (h : HEv) :
    HonObX I ikSpec.keyNames (ikProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0) Al
      ikHooks k IKEq Eq (IKInv imp) h := by
  cases h with
  | newSession sid pid peer role =>
    exact
      { run := by
          intro s s' g g' hs hg
          subst hg
          simp only [runAct, ikProt, ikHon, GProg.toAdv, OracleAdv.run_ret]
          exact Couples_pure ⟨⟨by rw [eraseSt_addSession, eraseSt_addSession, hs.st], hs.lt,
            hs.eph, hs.gen, hs.ini, hs.sent1, hs.sent2, hs.done⟩, rfl⟩
        ansL := by
          intro s g t hK x hx
          simp only [runAct, ikProt, ikHon, GProg.toAdv, OracleAdv.run_ret,
            PMF.mem_support_pure_iff] at hx
          subst hx
          refine ⟨rfl, fun z => ?_⟩
          show FAKE.keyOf (addSession s.st (sid, pid) peer role) z =
            FAKE.keyOf (addSession t (sid, pid) peer role) z
          rw [keyOf_addSession_self, keyOf_addSession_self]
          exact hK z
        inv := fun s₀ t g' hI x hx =>
          ((ik_honOb_newSession Tp a0 I Al imp k sid pid peer role).ans s₀ t g' hI x hx).2 }
  | getKey sid pid =>
    exact
      { run := by
          intro s s' g g' hs hg
          subst hg
          simp only [runAct, ikProt, ikHon, GProg.toAdv, OracleAdv.run_ret]
          exact Couples_pure ⟨hs, rfl⟩
        ansL := by
          intro s g t hK x hx
          simp only [runAct, ikProt, ikHon, GProg.toAdv, OracleAdv.run_ret,
            PMF.mem_support_pure_iff] at hx
          subst hx
          exact ⟨congrArg (fun o => (Sum.inl (HOut.key o) : HOut (Sec × Sec) ⊕ IKOut Sc W Sec))
            (hK (sid, pid)), hK⟩
        inv := by
          intro s₀ t g' hI x hx
          simp only [runAct, ikProt, ikHon, GProg.toAdv, OracleAdv.run_ret,
            PMF.mem_support_pure_iff] at hx
          subst hx
          exact hI }

/-- **The vertical remainder of Noise IK from its completing events**: for `KRelX` (with `IKEq`,
equal game states and the link `IKInv`), the per-step coupling of Noise IK over the split copy
with the simulated world holds for every bad event at which the completing events `recv1` and
`recv2` are coupled. -/
theorem ik_coupleStepX
    (bad : SimSt I ikSpec.keyNames (σ := IKSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec) →
      HEv ⊕ IKEv W Sec → (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) ×
        (SimSt I ikSpec.keyNames (σ := IKSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec)) →
          Prop)
    [∀ s d x, Decidable (bad s d x)]
    (hd : ∀ a x, (ikHooks (A := A) (Sc := Sc)).deliverAt a = some x →
      CoupleAtG (KRelX I ikSpec.keyNames ikHooks k IKEq Eq (IKInv imp))
        (ostOverG (ikProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0) Al
          (gksSplit I ikSpec.keyNames) true k)
        (simOrcG I ikSpec.keyNames (ikProt Tp a0) Al ikHooks imp) bad (.inr a)) :
    CoupleStepG (KRelX I ikSpec.keyNames ikHooks k IKEq Eq (IKInv imp))
      (ostOverG (ikProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0) Al
        (gksSplit I ikSpec.keyNames) true k)
      (simOrcG I ikSpec.keyNames (ikProt Tp a0) Al ikHooks imp) bad :=
  coupleStepX_of_obligations I ikSpec.keyNames (ikProt Tp a0) Al ikHooks imp k IKEq Eq
    (IKInv imp) bad (fun a ha => ik_quietObX Tp a0 I Al imp k a ha)
    (fun h => ik_honObX Tp a0 I Al imp k h) hd

/-- **The gap of Noise IK from its completing events**: the distance between the protocol over
the split copy and the flagged simulated world is at most a bound on the flag, for every bad
event at which `recv1` and `recv2` are coupled. -/
theorem ik_gap_le_of_recv {α : Type}
    (bad : SimSt I ikSpec.keyNames (σ := IKSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec) →
      HEv ⊕ IKEv W Sec → (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) ×
        (SimSt I ikSpec.keyNames (σ := IKSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec)) →
          Prop)
    [∀ s d x, Decidable (bad s d x)]
    (hd : ∀ a x, (ikHooks (A := A) (Sc := Sc)).deliverAt a = some x →
      CoupleAtG (KRelX I ikSpec.keyNames ikHooks k IKEq Eq (IKInv imp))
        (ostOverG (ikProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0) Al
          (gksSplit I ikSpec.keyNames) true k)
        (simOrcG I ikSpec.keyNames (ikProt Tp a0) Al ikHooks imp) bad (.inr a))
    (B : OracleAdv (HEv ⊕ IKEv W Sec) (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) α)
    (s₁ : IKSt W A Sec × (gksSplit I ikSpec.keyNames).State)
    (s₂ : SimSt I ikSpec.keyNames (σ := IKSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec))
    (h0 : KRelX I ikSpec.keyNames ikHooks k IKEq Eq (IKInv imp) s₁ s₂) (Ev : Set α) (ε : ENNReal)
    (hflag : (OracleAdv.run (OracleAdv.flagWhen bad
      (simOrcG I ikSpec.keyNames (ikProt Tp a0) Al ikHooks imp)) B (s₂, false)).toOuterMeasure
        {y | y.2.2 = true} ≤ ε) :
    absDiff ((OracleAdv.run (ostOverG (ikProt (Sc := Sc) (VK := VK) (SK := SK) (Sig := Sig) Tp a0)
        Al (gksSplit I ikSpec.keyNames) true k) B s₁).toOuterMeasure {x | x.1 ∈ Ev})
      ((OracleAdv.run (OracleAdv.flagWhen bad
        (simOrcG I ikSpec.keyNames (ikProt Tp a0) Al ikHooks imp)) B (s₂, false)).toOuterMeasure
          {x | x.1 ∈ Ev}) ≤ ε :=
  gap_le_of_obligationsX I ikSpec.keyNames (ikProt Tp a0) Al ikHooks imp k IKEq Eq (IKInv imp) bad
    (fun a ha => ik_quietObX Tp a0 I Al imp k a ha) (fun h => ik_honObX Tp a0 I Al imp k h) hd B
    s₁ s₂ h0 Ev ε hflag

end ObX

end CatCrypt.Crypto.AKE.KSGen
