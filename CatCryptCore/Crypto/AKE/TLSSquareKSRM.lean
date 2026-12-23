/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.TLSSquareKSVert

/-!
# The resumption master secret in the relation of the keys of the copy to its table

`KeysAt` and `AppTab` of `TLSSquareKSVert` record the CAT, SAT and EAM components of the key
of a session in the table of the simulator's copy. This file adds the fourth component, the
resumption master secret, whose handle is at the transcript up to client Finished.

* `ChtAt`: the client Finished value `cf` of a completion `d` is `A.fin` of the client
  handshake traffic secret that the table records at the handle of `d`, at the transcript of
  `d`. `ChtAt_unique` shows that `d` determines `cf` under `TrInj`.
* `KeysAt4`, `AppTab4`, `SrvTab`, `KeyTab4`: the four keys of a completed session are in the
  table, the RM key at `appHdl a0 .RM (d.1, A.trCF d.2 cf)` with `ChtAt d cf`, and the expected
  client Finished of every server that answered satisfies `ChtAt`.
* `appKeys_post4`, `runPost_hsSecrets_cht`: the ten queries of `appKeys` record the RM key,
  and the seven queries of `hsSecrets` record the client handshake traffic secret at the handle
  `.xpd .CHT hHS t1`.
* `kSrvRecv_keyTab4`, `kCliRecv_keyTab4`, `kSrvFin_keyTab4` and the run-level forms
  `run_simOrc_keyTab4_init`, `run_Oprod_keyTab4_init`, `run_Oprod_world_keyTab4_init`.
* `appHdlRM_inj`, `appHdlRM_eq_partner`: equal RM handles are equal completions with equal
  client Finished values, hence partner sessions.
* `AppTab4.key_eq`: sessions of the copy with equal completions hold one key.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.TLSSquareKSVert

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.TLS.KeySchedule (Par KSName)
open CatCrypt.Crypto.AKE.TLSSquare
open CatCrypt.Crypto.AKE.TLSSquareKS
open scoped ENNReal

section RMInj

variable {W Tr Hs VK SK Sig Sec : Type} (A : KSAlg W Tr VK SK Sig Sec)

/-- **The RM handle determines the completion and the client Finished value.** -/
theorem appHdlRM_inj (hT : TLSSquareGDH.TrInj A.toTrOps) (a0 : Tr) {d d' : KHd W Tr × Tr}
    {cf cf' : Sec}
    (h : appHdl a0 .RM (d.1, A.trCF d.2 cf) = appHdl a0 .RM (d'.1, A.trCF d'.2 cf')) :
    d = d' ∧ cf = cf' := by
  have e := (appHdl_inj a0 .RM _ _).1 h
  simp only [Prod.mk.injEq] at e
  obtain ⟨h1, h2⟩ := hT.2.2.2.2 _ _ _ _ e.2
  exact ⟨Prod.ext e.1 h1, h2⟩

/-- **Equal RM handles give partner sessions.** -/
theorem appHdlRM_eq_partner (hT : TLSSquareGDH.TrInj A.toTrOps) (a0 : Tr)
    (s : KRSt W Tr VK SK Sec) (hI : DoneInv A s) {x y : Inst} {rx ry : Rec (TKey Sec)}
    (hx : s.st.recs x = some rx) (hy : s.st.recs y = some ry) {dx dy : KHd W Tr × Tr}
    (hdx : s.done x = some dx) (hdy : s.done y = some dy) {cx cy : Sec}
    (h : appHdl a0 .RM (dx.1, A.trCF dx.2 cx) = appHdl a0 .RM (dy.1, A.trCF dy.2 cy)) :
    x = y ∨ (y.1 = x.1 ∧ ry.peer = x.2 ∧ rx.peer = y.2 ∧ ry.role ≠ rx.role) := by
  obtain ⟨rfl, -⟩ := appHdlRM_inj A hT a0 h
  exact done_eq_partner A hT s hI hx hy hdx hdy

end RMInj

section KeyTab4

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- The table records at most one key at a handle. -/
theorem TabKey.unique {st : (ksCopy π).State} {g : KHd W Tr} {k k' : Sec} (h : TabKey π st g k)
    (h' : TabKey π st g k') : k = k' := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨b', hb'⟩ := h'
  rw [hb] at hb'
  exact (Prod.mk.inj (Option.some.inj hb')).1

/-- **The client Finished value of a completion**: `cf` is `A.fin` of the client handshake
traffic secret that the table of the copy records at `.xpd .CHT d.1 t1`, at the transcript
`d.2`, which extends `t1` by Certificate, CertificateVerify and server Finished. -/
def ChtAt (st : (ksCopy π).State) (d : KHd W Tr × Tr) (cf : Sec) : Prop :=
  ∃ (t1 : Tr) (vk : VK) (sg : Sig) (sf : Sec) (cht : Sec),
    d.2 = A.trSF (A.trCV (A.trCert t1 vk) sg) sf ∧ TabKey π st (.xpd .CHT d.1 t1) cht ∧
      cf = A.fin cht d.2

variable {A π}

theorem ChtAt.persist {st st' : (ksCopy π).State} {d : KHd W Tr × Tr} {cf : Sec}
    (h : ChtAt A π st d cf) (hp : ∀ g k, TabKey π st g k → TabKey π st' g k) :
    ChtAt A π st' d cf := by
  obtain ⟨t1, vk, sg, sf, cht, h1, h2, h3⟩ := h
  exact ⟨t1, vk, sg, sf, cht, h1, hp _ _ h2, h3⟩

/-- **A completion determines its client Finished value**: the transcript up to server Finished
determines the transcript `t1` up to ServerHello, so the handle of the client handshake traffic
secret, and the table records one key there. -/
theorem ChtAt.unique (hT : TLSSquareGDH.TrInj A.toTrOps) {st : (ksCopy π).State}
    {d : KHd W Tr × Tr} {cf cf' : Sec} (h : ChtAt A π st d cf) (h' : ChtAt A π st d cf') :
    cf = cf' := by
  obtain ⟨t1, vk, sg, sf, cht, e1, e2, rfl⟩ := h
  obtain ⟨t1', vk', sg', sf', cht', e1', e2', rfl⟩ := h'
  obtain ⟨h1, -⟩ := hT.2.2.2.1 _ _ _ _ (e1.symm.trans e1')
  obtain ⟨h2, -⟩ := hT.2.2.1 _ _ _ _ h1
  obtain ⟨rfl, -⟩ := hT.2.1 _ _ _ _ h2
  rw [e2.unique π e2']

variable (A π)

/-- **The four keys of a completion against the table of the copy**: CAT, SAT and EAM as in
`KeysAt`, and RM at the transcript up to client Finished with the client Finished value of
`ChtAt`. -/
def KeysAt4 (a0 : Tr) (d : KHd W Tr × Tr) (kk : TKey Sec) (st : (ksCopy π).State) : Prop :=
  KeysAt π a0 d kk st ∧
    ∃ cf, ChtAt A π st d cf ∧ TabKey π st (appHdl a0 .RM (d.1, A.trCF d.2 cf)) kk.2.2.2

/-- Every server that answered stores a client Finished value that satisfies `ChtAt` at its
transcript and handle of the handshake secret. -/
def SrvTab (s : KRSt W Tr VK SK Sec) (st : (ksCopy π).State) : Prop :=
  ∀ x q, s.srv x = some q → ChtAt A π st (q.2.1, q.1) q.2.2

/-- The four keys of every completed session of the copy are recorded in its table. -/
def AppTab4 (a0 : Tr) (s : KRSt W Tr VK SK Sec) (st : (ksCopy π).State) : Prop :=
  ∀ x d kk, s.done x = some d → keyOf s.st x = some kk → KeysAt4 A π a0 d kk st

/-- `KeyTab` with the RM component and the server invariant. -/
def KeyTab4 (a0 : Tr) (s : KRSt W Tr VK SK Sec) (st : (ksCopy π).State) : Prop :=
  SplitInv (tlsInst π) appKeyNames st ∧ AppTab4 A π a0 s st ∧ SrvTab A π s st

theorem KeyTab4.keyTab {a0 : Tr} {s : KRSt W Tr VK SK Sec} {st : (ksCopy π).State}
    (h : KeyTab4 A π a0 s st) : KeyTab π a0 s st :=
  ⟨h.1, fun x d kk hd hk => (h.2.1 x d kk hd hk).1⟩

variable {A π} {a0 : Tr} {s s' : KRSt W Tr VK SK Sec} {st st' : (ksCopy π).State}

theorem KeysAt4.persist {d : KHd W Tr × Tr} {kk : TKey Sec} (h : KeysAt4 A π a0 d kk st)
    (hp : ∀ g k, TabKey π st g k → TabKey π st' g k) : KeysAt4 A π a0 d kk st' := by
  obtain ⟨⟨h1, h2, h3⟩, cf, hc, h4⟩ := h
  exact ⟨⟨hp _ _ h1, hp _ _ h2, hp _ _ h3⟩, cf, hc.persist hp, hp _ _ h4⟩

theorem SrvTab.persist (h : SrvTab A π s st) (hp : ∀ g k, TabKey π st g k → TabKey π st' g k) :
    SrvTab A π s st' :=
  fun x q hq => (h x q hq).persist hp

theorem SrvTab.congr (h : SrvTab A π s st) (he : s'.srv = s.srv) : SrvTab A π s' st :=
  fun x q hq => h x q (by rw [← he]; exact hq)

theorem AppTab4.persist (h : AppTab4 A π a0 s st)
    (hp : ∀ g k, TabKey π st g k → TabKey π st' g k) : AppTab4 A π a0 s st' :=
  fun x d kk hd hk => (h x d kk hd hk).persist hp

theorem AppTab4.mono (h : AppTab4 A π a0 s st)
    (hd : ∀ x d, s'.done x = some d → s.done x = some d)
    (hk : ∀ x kk, keyOf s'.st x = some kk → keyOf s.st x = some kk) : AppTab4 A π a0 s' st :=
  fun x d kk h1 h2 => h x d kk (hd x d h1) (hk x kk h2)

theorem AppTab4.setKey (h : AppTab4 A π a0 s st) {x : Inst} {r : Rec (TKey Sec)}
    (hr : s.st.recs x = some r) {k : TKey Sec} {hh : KHd W Tr} {tr : Tr}
    (hK : KeysAt4 A π a0 (hh, tr) k st) : AppTab4 A π a0 (kSetKey s x k hh tr) st := by
  intro y d kk hd hk
  obtain ⟨hrn, -, -, hdn, -, -⟩ := kSetKey_recs s x r hr k hh tr
  by_cases hy : y = x
  · subst hy
    rw [hdn] at hd
    simp only [Function.update_self, Option.some.injEq] at hd
    subst hd
    simp only [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, hrn, Function.update_self,
      Option.bind_some, Option.some.injEq] at hk
    subst hk
    exact hK
  · rw [hdn, Function.update_of_ne hy] at hd
    simp only [CatCrypt.Crypto.UCTransparent.FAKE.keyOf, hrn, Function.update_of_ne hy] at hk
    exact h y d kk hd hk

end KeyTab4

section Programs

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec) (π : Par (ℕ × W) Unit W W Tr Hs Sec)

/-- **The ten queries of `appKeys` with the RM key**: as `appKeys_post`, and the fourth key is
recorded at the RM handle `appHdl a0 .RM (hHS, tCF)`. -/
theorem appKeys_post4 (hF : SplitFacts π) (a0 : Tr) (hHS : KHd W Tr) (tSF tCF : Tr) {α : Type}
    (fail : HProg W Tr Hs VK SK Sig Sec α) (k : TKey Sec → HProg W Tr Hs VK SK Sig Sec α)
    (Q : α × (ksCopy π).State → Prop) (T : KHd W Tr → Sec → Prop) (st : (ksCopy π).State)
    (hC : KCtx π T st)
    (hfail : ∀ st', KCtx π T st' → RunPost A ((ksCopy π).oracle ()) fail st' Q)
    (hk : ∀ st' kk, KCtx π T st' → KeysAt π a0 (hHS, tSF) kk st' →
      TabKey π st' (appHdl a0 .RM (hHS, tCF)) kk.2.2.2 →
      RunPost A ((ksCopy π).oracle ()) (k kk) st' Q) :
    RunPost A ((ksCopy π).oracle ()) (appKeys a0 hHS tSF tCF fail k) st Q := by
  unfold appKeys
  refine runPost_askHdl_ctx A π hF hC _ fail _ Q hfail fun z1 hz1 d1 hd1 hC1 => ?_
  obtain rfl := (gksSplit_xpd (tlsInst π) appKeyNames hC.1 .HSalt hHS a0 hz1).2 d1 hd1
  refine runPost_askHdl_ctx A π hF hC1 _ fail _ Q hfail fun z2 hz2 d2 hd2 hC2 => ?_
  obtain rfl := hF.xtr z1.2 _ hC1.1 z2 hz2 d2 hd2
  refine runPost_askHdl_ctx A π hF hC2 _ fail _ Q hfail fun z3 hz3 d3 hd3 hC3 => ?_
  obtain rfl := (gksSplit_xpd (tlsInst π) appKeyNames hC2.1 .CAT _ tSF hz3).2 d3 hd3
  refine runPost_askHdl_ctx A π hF hC3 _ fail _ Q hfail fun z4 hz4 d4 hd4 hC4 => ?_
  obtain rfl := (gksSplit_xpd (tlsInst π) appKeyNames hC3.1 .SAT _ tSF hz4).2 d4 hd4
  refine runPost_askHdl_ctx A π hF hC4 _ fail _ Q hfail fun z5 hz5 d5 hd5 hC5 => ?_
  obtain rfl := (gksSplit_xpd (tlsInst π) appKeyNames hC4.1 .EAM _ tSF hz5).2 d5 hd5
  refine runPost_askHdl_ctx A π hF hC5 _ fail _ Q hfail fun z6 hz6 d6 hd6 hC6 => ?_
  obtain rfl := (gksSplit_xpd (tlsInst π) appKeyNames hC5.1 .RM _ tCF hz6).2 d6 hd6
  refine runPost_askKey_ctx A π hF hC6 _ fail _ Q hfail fun y1 hy1 v1 b1 hv1 hD1 => ?_
  have t1 : TabKey π y1.2 (.xpd .CAT (.xtr .AS (.xpd .HSalt hHS a0) (.const .ZeroIKM)) tSF) v1 :=
    hF.get z6.2 _ hC6.1 y1 hy1 v1 b1 hv1
  have hE1 := hD1.add π t1
  refine runPost_askKey_ctx A π hF hE1 _ fail _ Q (fun st' h' => hfail st' (h'.mono π
    fun g k hg => Or.inl hg)) fun y2 hy2 v2 b2 hv2 hD2 => ?_
  have t2 : TabKey π y2.2 (.xpd .SAT (.xtr .AS (.xpd .HSalt hHS a0) (.const .ZeroIKM)) tSF) v2 :=
    hF.get y1.2 _ hE1.1 y2 hy2 v2 b2 hv2
  have hE2 := hD2.add π t2
  refine runPost_askKey_ctx A π hF hE2 _ fail _ Q (fun st' h' => hfail st' (h'.mono π
    fun g k hg => Or.inl (Or.inl hg))) fun y3 hy3 v3 b3 hv3 hD3 => ?_
  have t3 : TabKey π y3.2 (.xpd .EAM (.xtr .AS (.xpd .HSalt hHS a0) (.const .ZeroIKM)) tSF) v3 :=
    hF.get y2.2 _ hE2.1 y3 hy3 v3 b3 hv3
  have hE3 := hD3.add π t3
  refine runPost_askKey_ctx A π hF hE3 _ fail _ Q (fun st' h' => hfail st' (h'.mono π
    fun g k hg => Or.inl (Or.inl (Or.inl hg)))) fun y4 hy4 v4 b4 hv4 hD4 => ?_
  have t4 : TabKey π y4.2 (.xpd .RM (.xtr .AS (.xpd .HSalt hHS a0) (.const .ZeroIKM)) tCF) v4 :=
    hF.get y3.2 _ hE3.1 y4 hy4 v4 b4 hv4
  exact hk y4.2 (v1, v2, v3, v4) (hD4.mono π fun g k hg => Or.inl (Or.inl (Or.inl hg)))
    ⟨hD4.2 _ _ (Or.inl (Or.inl (Or.inr ⟨rfl, rfl⟩))),
      hD4.2 _ _ (Or.inl (Or.inr ⟨rfl, rfl⟩)), hD4.2 _ _ (Or.inr ⟨rfl, rfl⟩)⟩ t4

/-- A signature node: every outcome of the run satisfies `Q` when every signature in the support
leads to such outcomes. -/
theorem runPost_sign {S α : Type} (O : S → KQ W Tr Hs Sec → PMF (KA W Tr Hs Sec × S))
    (pid : PartyId) (sk : SK) (t : Tr) (k : Sig → HProg W Tr Hs VK SK Sig Sec α) (st : S)
    (Q : α × S → Prop) (h : ∀ σ ∈ (A.sig.sign sk t).support, RunPost A O (k σ) st Q) :
    RunPost A O (.sign pid sk t k) st Q := by
  intro z hz
  simp only [HProg.toAdv, OracleAdv.run_rand, PMF.mem_support_bind_iff] at hz
  obtain ⟨σ, hσ, hz⟩ := hz
  exact h σ hσ z hz

/-- **The seven queries of `hsSecrets` record the client handshake traffic secret**: the handle
of CHT is `.xpd .CHT hk.hs t1`, and the table records `hk.cht` there. -/
theorem runPost_hsSecrets_cht (hF : SplitFacts π) {T : KHd W Tr → Sec → Prop}
    {st : (ksCopy π).State} (hC : KCtx π T st) {α : Type} (a0 : Tr) (sh : ℕ × W) (t1 : Tr)
    (fail : HProg W Tr Hs VK SK Sig Sec α)
    (k : HsKeys W Tr Sec → HProg W Tr Hs VK SK Sig Sec α) (Q : α × (ksCopy π).State → Prop)
    (hfail : ∀ st', KCtx π T st' → RunPost A ((ksCopy π).oracle ()) fail st' Q)
    (hk : ∀ st' hk', KCtx π T st' → hk'.hC = .xpd .CHT hk'.hs t1 →
      TabKey π st' hk'.hC hk'.cht → RunPost A ((ksCopy π).oracle ()) (k hk') st' Q) :
    RunPost A ((ksCopy π).oracle ()) (hsSecrets a0 sh t1 fail k) st Q := by
  unfold hsSecrets
  refine runPost_askHdl_ctx A π hF hC _ fail _ Q hfail fun z1 hz1 d1 hd1 hC1 => ?_
  refine runPost_askHdl_ctx A π hF hC1 _ fail _ Q hfail fun z2 hz2 d2 hd2 hC2 => ?_
  refine runPost_askHdl_ctx A π hF hC2 _ fail _ Q hfail fun z3 hz3 d3 hd3 hC3 => ?_
  refine runPost_askHdl_ctx A π hF hC3 _ fail _ Q hfail fun z4 hz4 d4 hd4 hC4 => ?_
  obtain rfl := (gksSplit_xpd (tlsInst π) appKeyNames hC3.1 .CHT d3 t1 hz4).2 d4 hd4
  refine runPost_askHdl_ctx A π hF hC4 _ fail _ Q hfail fun z5 hz5 d5 hd5 hC5 => ?_
  refine runPost_askKey_ctx A π hF hC5 _ fail _ Q hfail fun z6 hz6 v6 b6 hv6 hC6 => ?_
  have t6 : TabKey π z6.2 (.xpd .CHT d3 t1) v6 := hF.get z5.2 _ hC5.1 z6 hz6 v6 b6 hv6
  have hE6 := hC6.add π t6
  refine runPost_askKey_ctx A π hF hE6 _ fail _ Q (fun st' h' => hfail st' (h'.mono π
    fun g k hg => Or.inl hg)) fun z7 hz7 v7 b7 hv7 hC7 => ?_
  exact hk z7.2 _ (hC7.mono π fun g k hg => Or.inl hg) rfl (hC7.2 _ _ (Or.inr ⟨rfl, rfl⟩))

end Programs

section Handlers4

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {π : Par (ℕ × W) Unit W W Tr Hs Sec} {a0 : Tr} {s : KRSt W Tr VK SK Sec}
  {st : (ksCopy π).State}

theorem kSrvFin_keyTab4 (hF : SplitFacts π) (x : Inst) (cfin : Sec) (hK : KeyTab4 A π a0 s st) :
    RunPost A ((ksCopy π).oracle ()) (kSrvFin (Hs := Hs) A a0 s x cfin) st
      (fun z => KeyTab4 A π a0 z.1.1 z.2) := by
  unfold kSrvFin
  rcases hr : s.st.recs x with _ | r
  · exact runPost_ret A _ _ _ _ hK
  rcases hs : s.srv x with _ | q
  · exact runPost_ret A _ _ _ _ hK
  simp only
  split_ifs with hg
  · refine appKeys_post4 A π hF a0 q.2.1 q.1 (A.trCF q.1 q.2.2) _ _ _ (fun g k => TabKey π st g k)
      st ⟨hK.1, fun _ _ h => h⟩
      (fun st' hC' => runPost_ret A _ _ _ _ ⟨hC'.1, hK.2.1.persist hC'.2, hK.2.2.persist hC'.2⟩)
      (fun st' kk hC' hKA hR => runPost_ret A _ _ _ _
        ⟨hC'.1, (hK.2.1.persist hC'.2).setKey hr ⟨hKA, q.2.2, (hK.2.2 x q hs).persist hC'.2, hR⟩,
          (hK.2.2.persist hC'.2).congr (kSetKey_srv _ _ _ _ _)⟩)
  · exact runPost_ret A _ _ _ _ hK

theorem kCliRecv_keyTab4 (hF : SplitFacts π) (f : Bool) (x : Inst) (Y : W) (sg : Sig) (sf : Sec)
    (hK : KeyTab4 A π a0 s st) :
    RunPost A ((ksCopy π).oracle ()) (kCliRecv (Hs := Hs) A a0 f s x Y sg sf) st
      (fun z => KeyTab4 A π a0 z.1.1 z.2) := by
  unfold kCliRecv
  rcases hr : s.st.recs x with _ | r
  · exact runPost_ret A _ _ _ _ hK
  rcases he : s.eph x with _ | pe
  · exact runPost_ret A _ _ _ _ hK
  simp only
  split_ifs with hg
  · refine runPost_ltProg A _ s r.peer _ st _ fun l s₁ hl hst hlog hsrv heph hcnt hdone => ?_
    have hA₁ : AppTab4 A π a0 s₁ st := hK.2.1.mono (fun x d hd => by rw [hdone] at hd; exact hd)
      (fun x kk hk => by rw [hst] at hk; exact hk)
    have hS₁ : SrvTab A π s₁ st := hK.2.2.congr hsrv
    refine runPost_hsSecrets_cht A π hF (T := fun g k => TabKey π st g k) ⟨hK.1, fun _ _ h => h⟩
      _ _ _ _ _ _ (fun st' hC' => runPost_ret A _ _ _ _
        ⟨hC'.1, hA₁.persist hC'.2, hS₁.persist hC'.2⟩)
      fun st' hk' hC' hhC hcht => ?_
    refine runPost_fin A _ _ _ _ _ _ _ _ ?_
    split_ifs with hv
    · refine runPost_fin A _ _ _ _ _ _ _ _ ?_
      refine appKeys_post4 A π hF a0 hk'.hs _ _ _ _ _
        (fun g k => TabKey π st g k ∨ (g = hk'.hC ∧ k = hk'.cht)) st' (hC'.add π hcht)
        (fun st'' hC'' => runPost_ret A _ _ _ _ ⟨hC''.1,
          hA₁.persist fun g k h => hC''.2 g k (Or.inl h),
          hS₁.persist fun g k h => hC''.2 g k (Or.inl h)⟩)
        (fun st'' kk hC'' hKA hR => runPost_ret A _ _ _ _ ⟨hC''.1,
          (hA₁.persist fun g k h => hC''.2 g k (Or.inl h)).setKey (by rw [hst]; exact hr)
            ⟨hKA, _, ⟨_, l.1, sg, sf, hk'.cht, rfl, hhC ▸ hC''.2 _ _ (Or.inr ⟨rfl, rfl⟩), rfl⟩,
              hR⟩,
          (hS₁.persist fun g k h => hC''.2 g k (Or.inl h)).congr (kSetKey_srv _ _ _ _ _)⟩)
    · exact runPost_ret A _ _ _ _ ⟨hC'.1, hA₁.persist hC'.2, hS₁.persist hC'.2⟩
  · exact runPost_ret A _ _ _ _ hK

theorem kSrvRecv_keyTab4 (hF : SplitFacts π) (x : Inst) (X : W) (hK : KeyTab4 A π a0 s st) :
    RunPost A ((ksCopy π).oracle ()) (kSrvRecv (Hs := Hs) A a0 s x X) st
      (fun z => KeyTab4 A π a0 z.1.1 z.2) := by
  unfold kSrvRecv
  rcases hr : s.st.recs x with _ | r
  · exact runPost_ret A _ _ _ _ hK
  simp only
  split_ifs with hg
  · refine runPost_ltProg A _ s x.2 _ st _ fun l s₁ hl hst hlog hsrv heph hcnt hdone => ?_
    have hA₁ : AppTab4 A π a0 s₁ st := hK.2.1.mono (fun x d hd => by rw [hdone] at hd; exact hd)
      (fun x kk hk => by rw [hst] at hk; exact hk)
    have hS₁ : SrvTab A π s₁ st := hK.2.2.congr hsrv
    have hC0 : KCtx π (fun g k => TabKey π st g k) st := ⟨hK.1, fun _ _ h => h⟩
    unfold askShare
    refine runPost_ask A _ _ _ st _ fun z hz => ?_
    have hCz := hC0.step π hF hz
    beta_reduce
    split
    · rename_i Y hY
      refine runPost_sign A _ _ _ _ _ _ _ fun sg _ => ?_
      refine runPost_hsSecrets_cht A π hF hCz _ _ _ _ _ _ (fun st' hC' => runPost_ret A _ _ _ _
          ⟨hC'.1, hA₁.persist hC'.2, hS₁.persist hC'.2⟩)
        fun st' hk' hC' hhC hcht => ?_
      refine runPost_fin A _ _ _ _ _ _ _ _ ?_
      refine runPost_fin A _ _ _ _ _ _ _ _ ?_
      refine runPost_ret A _ _ _ _ ⟨hC'.1, hA₁.persist hC'.2, ?_⟩
      intro y q hq
      by_cases hy : y = x
      · subst hy
        simp only [Function.update_self, Option.some.injEq] at hq
        subst hq
        exact ⟨_, l.1, sg, _, hk'.cht, rfl, hhC ▸ hcht, rfl⟩
      · simp only [Function.update_of_ne hy] at hq
        exact hS₁.persist hC'.2 y q hq
    · exact runPost_ret A _ _ _ _ ⟨hCz.1, hA₁.persist hCz.2, hS₁.persist hCz.2⟩
  · exact runPost_ret A _ _ _ _ hK

end Handlers4

section Runs4

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {π : Par (ℕ × W) Unit W W Tr Hs Sec} {a0 : Tr} {s s' : KRSt W Tr VK SK Sec}
  {st st' : (ksCopy π).State}

theorem KeyTab4.ctx (hK : KeyTab4 A π a0 s st) : KCtx π (fun g k => TabKey π st g k) st :=
  ⟨hK.1, fun _ _ h => h⟩

theorem KeyTab4.step (hK : KeyTab4 A π a0 s st) (hC : KCtx π (fun g k => TabKey π st g k) st')
    (hd : ∀ x d, s'.done x = some d → s.done x = some d)
    (hk : ∀ x kk, keyOf s'.st x = some kk → keyOf s.st x = some kk) (hs : s'.srv = s.srv) :
    KeyTab4 A π a0 s' st' :=
  ⟨hC.1, (hK.2.1.mono hd hk).persist hC.2, (hK.2.2.congr hs).persist hC.2⟩

/-- The honest port keeps the four keys of the copy that are recorded in the table. -/
theorem appTab4_kHon (hA : AppTab4 A π a0 s st) (h : HEv) : AppTab4 A π a0 (kHon s h).2 st := by
  cases h with
  | newSession sid pid peer role =>
    simp only [kHon]
    split_ifs with hn
    · refine hA.mono (fun x d hd => hd) (fun x kk hk => ?_)
      rw [← keyOf_addSession_ne s.st (sid, pid) x peer role (Option.isNone_iff_eq_none.mp hn)]
      exact hk
    · exact hA
  | getKey sid pid => exact hA

theorem keyTab4_rest (hF : SplitFacts π) (y : KSimSt π VK SK Sig)
    (hy : KeyTab4 A π π.F.a0 y.1 y.2.1.2) (e : TEv W Tr Sig Sec)
    (hc : ∀ pid, e ≠ .corrupt pid) (hs : ∀ sid pid X, e ≠ .srvRecv sid pid X)
    (hcl : ∀ sid pid Y sg sf, e ≠ .cliRecv sid pid Y sg sf)
    (hf : ∀ sid pid cfin, e ≠ .srvFin sid pid cfin) :
    ∀ p ∈ (runKS π y.2.1 ((kAdv A π.F.a0 true y.1 e).toAdv A)).support,
      KeyTab4 A π π.F.a0 p.1.1 p.2.2 := by
  intro p hp
  obtain ⟨ho, hC⟩ := runKS_aux A hF y.2.1 _ (fun r => Tame0 y.1 r.1)
    (allOK_mono' _ _ _ _ (kAdv_rest A π.F.a0 true y.1 e hc hs hcl hf) fun r hr => hr.1)
    (hy.ctx A) p hp
  exact hy.step A hC (fun x d hd => by rw [ho.done] at hd; exact hd)
    (fun x kk hk => by rw [ho.toTame.keyOf] at hk; exact hk) ho.srvEq

/-- **The four keys of the copy against its table over the start of an activation of the
simulator.** -/
theorem keyTab4_simCoreKS (hF : SplitFacts π) (y : KSimSt π VK SK Sig)
    (hy : KeyTab4 A π π.F.a0 y.1 y.2.1.2) (e : TOEv W Tr Sig Sec) :
    ∀ r ∈ (simCoreKS A π y e).support, KeyTab4 A π π.F.a0 r.1.1 r.1.2.1.2 := by
  intro r hr
  rcases e with h | e
  · simp only [simCoreKS, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨hy.1, appTab4_kHon A hy.2.1 h, hy.2.2.congr (kHon_srv _ _)⟩
  · cases e with
    | corrupt pid =>
      by_cases hp : kPending y.1 pid = true
      · simp only [simCoreKS, hp, ↓reduceIte, PMF.support_pure, Set.mem_singleton_iff] at hr
        subst hr
        exact hy
      · have hp' : kPending y.1 pid = false := by simpa using hp
        simp only [simCoreKS, hp, Bool.false_eq_true, ↓reduceIte, PMF.support_map,
          Set.mem_image] at hr
        obtain ⟨p, hp1, rfl⟩ := hr
        obtain ⟨ho, hc⟩ := runKS_aux A hF y.2.1 _ _ (kCorrupt_out A π.F.a0 true y.1 pid hp')
          (hy.ctx A) p hp1
        exact hy.step A hc (fun x d hd => by rw [ho.done] at hd; exact hd)
          (fun x kk hk => by rw [keyOf_congr_recs ho.recs] at hk; exact hk) ho.srv
    | srvRecv sid pid X =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      have h4 := runKS_post A y.2.1 _ _ (kSrvRecv_keyTab4 A hF (sid, pid) X hy) p hp1
      split_ifs
      · exact ⟨h4.1, h4.2.1.mono (fun x d hd => hd) (fun x kk hk => keyOf_impStepOf _ _ _ _ hk),
          h4.2.2.congr rfl⟩
      · exact h4
    | cliRecv sid pid Y sg sf =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      have := runKS_post A y.2.1 _ _ (kCliRecv_keyTab4 A hF true (sid, pid) Y sg sf hy) p hp1
      simp only [simDeliver_fst]
      exact this
    | srvFin sid pid cfin =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      have := runKS_post A y.2.1 _ _ (kSrvFin_keyTab4 A hF (sid, pid) cfin hy) p hp1
      simp only [simDeliver_fst]
      exact this
    | idle =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      exact keyTab4_rest A hF y hy .idle (by simp) (by simp) (by simp) (by simp) p hp1
    | poll =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      exact keyTab4_rest A hF y hy .poll (by simp) (by simp) (by simp) (by simp) p hp1
    | pub q =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      exact keyTab4_rest A hF y hy (.pub q) (by simp) (by simp) (by simp) (by simp) p hp1
    | hello sid pid =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      exact keyTab4_rest A hF y hy (.hello sid pid) (by simp) (by simp) (by simp) (by simp) p hp1
    | kdf z =>
      simp only [simCoreKS, PMF.support_map, Set.mem_image] at hr
      obtain ⟨p, hp1, rfl⟩ := hr
      exact keyTab4_rest A hF y hy (.kdf z) (by simp) (by simp) (by simp) (by simp) p hp1

theorem keyTab4_simWorldP (hF : SplitFacts π) (y : KSimSt π VK SK Sig × St (TKey Sec))
    (hy : KeyTab4 A π π.F.a0 y.1.1 y.1.2.1.2) (e : TOEv W Tr Sig Sec) :
    ∀ z ∈ (simWorldP A π y e).support, KeyTab4 A π π.F.a0 z.1.1.1 z.1.1.2.1.2 := by
  intro z hz
  simp only [simWorldP, PMF.support_bind, Set.mem_iUnion] at hz
  obtain ⟨r, hr, hz⟩ := hz
  have hW := keyTab4_simCoreKS A hF y.1 hy e r hr
  rcases r with ⟨r1, g | o⟩
  · simp only [PMF.support_map, Set.mem_image] at hz
    obtain ⟨kf, -, rfl⟩ := hz
    exact hW
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hW

theorem keyTab4_simOrc (hF : SplitFacts π) (y : KSimSt π VK SK Sig × St (TKey Sec))
    (hy : KeyTab4 A π π.F.a0 y.1.1 y.1.2.1.2) (e : TOEv W Tr Sig Sec) :
    ∀ z ∈ (simOrc A π y e).support, KeyTab4 A π π.F.a0 z.2.1.1 z.2.1.2.1.2 := by
  intro z hz
  simp only [simOrc, PMF.support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact keyTab4_simWorldP A hF y hy e w hw

theorem run_simOrc_keyTab4 (hF : SplitFacts π) {β : Type}
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) β)
    (y : KSimSt π VK SK Sig × St (TKey Sec)) (hy : KeyTab4 A π π.F.a0 y.1.1 y.1.2.1.2) :
    ∀ z ∈ (OracleAdv.run (simOrc A π) B y).support,
      KeyTab4 A π π.F.a0 z.2.1.1 z.2.1.2.1.2 :=
  run_support_inv (simOrc A π) (fun y => KeyTab4 A π π.F.a0 y.1.1 y.1.2.1.2)
    (fun s d hs x hx => keyTab4_simOrc A hF s hs d x hx) B y hy

variable (π) in
/-- The initial state of the handshake and of the copy satisfies `KeyTab4`. -/
theorem keyTab4_init : KeyTab4 A π π.F.a0 (kInit : KRSt W Tr VK SK Sec) (ksCopy π).init :=
  ⟨gksSplit_init (tlsInst π) appKeyNames, fun x d kk hd => by simp [kInit] at hd,
    fun x q hq => by simp [kInit] at hq⟩

theorem run_simOrc_keyTab4_init {β : Type}
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) β) :
    ∀ z ∈ (OracleAdv.run (simOrc A π) B (simInitW A π)).support,
      KeyTab4 A π π.F.a0 z.2.1.1 z.2.1.2.1.2 :=
  run_simOrc_keyTab4 A (splitFacts π) B _ (keyTab4_init A π)

theorem keyTab4_Oprod (hF : SplitFacts π) (key : (ksCopy π).Key)
    (x : CSt VK SK π × St (TKey Sec)) (hx : KeyTab4 A π π.F.a0 x.1.1 x.1.2)
    (e : TOEv W Tr Sig Sec) :
    ∀ z ∈ (Oprod A π key x e).support, KeyTab4 A π π.F.a0 z.2.1.1 z.2.1.2 := by
  intro z hz
  simp only [Oprod, PMF.support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact keyTab4_simOrc A hF ((x.1.1, (some key, x.1.2), none), x.2) hx e w hw

theorem run_Oprod_keyTab4_init {β : Type} (key : (ksCopy π).Key)
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) β) :
    ∀ z ∈ (OracleAdv.run (Oprod A π key) B ((kInit, (ksCopy π).init), initSt)).support,
      KeyTab4 A π π.F.a0 z.2.1.1 z.2.1.2 :=
  run_support_inv (Oprod A π key) (fun x => KeyTab4 A π π.F.a0 x.1.1 x.1.2)
    (fun s d hs x hx => keyTab4_Oprod A (splitFacts π) key s hs d x hx) B _ (keyTab4_init A π)

/-- **The joint invariant and the four keys of the copy against its table along every flagged run
of the product oracle**, the form of `run_Oprod_world_keyTab_init` with `KeyTab4`. -/
theorem run_Oprod_world_keyTab4_init (hT : TLSSquareGDH.TrInj A.toTrOps)
    {β : Type} (key : (ksCopy π).Key)
    (bad : CSt VK SK π × St (TKey Sec) → TOEv W Tr Sig Sec →
      TOOut W VK SK Sig Sec × (CSt VK SK π × St (TKey Sec)) → Prop)
    [∀ s d x, Decidable (bad s d x)]
    (hbad : ∀ s d x, ¬ bad s d x → FreshImp A s.1.1 x.2.1.1)
    (B : OracleAdv (TOEv W Tr Sig Sec) (TOOut W VK SK Sig Sec) β) :
    ∀ z ∈ (OracleAdv.run (OracleAdv.flagWhen bad (Oprod A π key)) B
      (((kInit, (ksCopy π).init), initSt), false)).support,
      z.2.2 = false → World A z.2.1.1.1 z.2.1.2 ∧ KeyTab4 A π π.F.a0 z.2.1.1.1 z.2.1.1.2 :=
  run_flagWhen_inv (Oprod A π key) bad
    (fun x => World A x.1.1 x.2 ∧ KeyTab4 A π π.F.a0 x.1.1 x.1.2)
    (fun s d hs x hx hb => ⟨world_Oprod A π hT key s hs.1 d x hx (hbad s d x hb),
      keyTab4_Oprod A (splitFacts π) key s hs.2 d x hx⟩) B _ ⟨world_init A, keyTab4_init A π⟩

end Runs4

section KeyEq

variable {W Tr Hs VK SK Sig Sec : Type} [DecidableEq W] [DecidableEq Tr] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype Sec] [Nonempty Sec] (A : KSAlg W Tr VK SK Sig Sec)
  {π : Par (ℕ × W) Unit W W Tr Hs Sec} {a0 : Tr} {s : KRSt W Tr VK SK Sec}
  {st : (ksCopy π).State}

/-- **Sessions with equal completions hold one key in the copy**: the four components of their
keys are recorded at the same four handles, the RM handle by `ChtAt.unique`. -/
theorem AppTab4.key_eq (hT : TLSSquareGDH.TrInj A.toTrOps) (hA : AppTab4 A π a0 s st)
    {x y : Inst} {d : KHd W Tr × Tr} {kx ky : TKey Sec} (hdx : s.done x = some d)
    (hdy : s.done y = some d) (hkx : keyOf s.st x = some kx) (hky : keyOf s.st y = some ky) :
    kx = ky := by
  obtain ⟨⟨x1, x2, x3⟩, cx, hcx, x4⟩ := hA x d kx hdx hkx
  obtain ⟨⟨y1, y2, y3⟩, cy, hcy, y4⟩ := hA y d ky hdy hky
  obtain rfl := hcx.unique hT hcy
  obtain ⟨k1, k2, k3, k4⟩ := kx
  obtain ⟨l1, l2, l3, l4⟩ := ky
  simp only at x1 x2 x3 x4 y1 y2 y3 y4
  rw [x1.unique π y1, x2.unique π y2, x3.unique π y3, x4.unique π y4]

end KeyEq

end CatCrypt.Crypto.AKE.TLSSquareKSVert
