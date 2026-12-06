/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PKINIT.SquareCtxt

/-!
# PKINIT against the key-exchange functionality: the simulated slot world over the reply-key AEAD

The simulated slot world `pkinitSlotSimGame A` runs the simulator over a slotted copy of the
protocol. The protocol `pkinitSlotSimProt A` runs the same simulator over the copy of the linked
slot world, whose reply keys of the slots are held in the sessions of a multi-key reply-key AEAD
game and whose seals and openings are queries; `linkSlotSimGame A i` is this protocol over the
hybrid world `i` of `ctxtGameLz`.

## Main results

* `slotSimGame_accept_eq_link`: the simulated slot world accepts as the linked simulated slot
  world over the real reply-key AEAD.
* `slotSim_ctxt_hop`: the advantage between the simulated slot world and the linked simulated slot
  world with ideal decryption at its first `q` sessions is at most the sum of the one-time
  INT-CTXT advantages of the reductions `slotSimCtxtRed`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.PKINIT

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.GameLang.Lib (CtxtQ)
open CatCrypt.Crypto.HPKE.BaseCCA (OTAEAD otctxtAdvantage)
open CatCrypt.Crypto.AKE.X3DHSquare (KDFOp FEv FOut)
open CatCrypt.Crypto.Messaging.SignalStackUC (fwdOut)
open CatCrypt.Crypto.AKE.TLSSquareGDH (Coupled coupled_pure coupled_same coupled_bind coupled_map)
open scoped ENNReal

section LinkedSim

variable {S W N Tm M VK SK Sig Sec Ct : Type} [Fintype S] [Nonempty S] [Fintype N]
  [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] [DecidableEq Sec]
  (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

/-- The state of the simulator over the copy of the linked slot world. -/
abbrev LinkSimSt (S W N Tm M VK SK Sig Sec Ct : Type) :=
  PRStT S W N Tm M VK SK Sec (LinkT W M Sec) × Option (POut W N VK SK Sig Sec Ct)

/-- The answer of the simulator to a step of the linked copy from `u` to `u'` at the session `x`:
the linked copy `u'`, with the stored output and the decision of `completeS` at the skeletons. -/
def completeL (u u' : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)) (x : Inst)
    (o : POut W N VK SK Sig Sec Ct) :
    LinkSimSt S W N Tm M VK SK Sig Sec Ct × (FEv Sec ⊕ POut W N VK SK Sig Sec Ct) :=
  ((u', (completeS (u.skel.withRo ([], [])) (u'.skel.withRo ([], [])) x o).1.2),
    (completeS (u.skel.withRo ([], [])) (u'.skel.withRo ([], [])) x o).2)

/-- **The simulator over the linked copy**: `slotSimCore A` with the steps of the copy taken in
the linked slot world, the seals and openings under the slots as queries. -/
noncomputable def simCoreL (v : LinkSimSt S W N Tm M VK SK Sig Sec Ct) :
    POEv W N Tm M Sig Ct → OracleAdv (RQ N Sec Ct) (RA N Sec Ct)
      (LinkSimSt S W N Tm M VK SK Sig Sec Ct × (FEv Sec ⊕ POut W N VK SK Sig Sec Ct))
  | .inl h => .rand (realHonK linkKDF v.1 h) fun p => .ret ((p.2, none), .inl (.inl h))
  | .inr (.corrupt pid) =>
      if Pending v.1 pid then .ret ((v.1, none), .inr .ack) else
        .rand (corruptK A v.1 pid) fun p => .ret ((p.2, some p.1), .inl (.inr (.corrupt pid)))
  | .inr (.kdcRecv sid pid t n1 n2 X σ) =>
      (lkdcRecv A (slotMode (Ct := Ct) v.1 (.kdcRecv sid pid t n1 n2 X σ)) v.1 (sid, pid) t n1
        n2 X σ).bind fun p => .ret (completeL v.1 p.2 (sid, pid) p.1)
  | .inr (.cliRecv sid pid Y σ ct) =>
      (lcliRecv A (slotMode (Sig := Sig) v.1 (.cliRecv sid pid Y σ ct)) v.1 (sid, pid) Y σ
        ct).bind fun p => .ret (completeL v.1 p.2 (sid, pid) p.1)
  | .inr e => .rand (realAdvK linkKDF A true v.1 e) fun p => .ret ((p.2, none), .inr p.1)

/-- **The simulated protocol over the reply-key AEAD**: the simulator over the linked copy,
running with `F_AKE (SPComp.sample Sec) true`. -/
noncomputable def pkinitSlotSimProt :
    OProt (LinkSimSt S W N Tm M VK SK Sig Sec Ct × St Sec) (POEv W N Tm M Sig Ct)
      (POOut W N VK SK Sig Sec Ct) (RQ N Sec Ct) (RA N Sec Ct) where
  init := ((pInitK linkKDF, none), initSt)
  step t e := (simCoreL A t.1 e).bind fun q =>
    .rand (OracleGameUpToBad.driveP fStepP resFwd (finFwd (fwdOut .ack)) 0 q.1 (liftPDec q.2)
      t.2) fun p => .ret ((p.1, p.2.1), p.2.2)

variable [DecidableEq Ct]

/-- **The linked simulated slot world at the hybrid `i`**: the protocol `pkinitSlotSimProt A`
over the multi-key reply-key AEAD whose sessions `j < i` decrypt ideally. -/
noncomputable def linkSlotSimGame (i : ℕ) :
    KeyedGame (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) :=
  (KeyedGame.hybGame (replyLz A false) (replyLz A true) i).over (pkinitSlotSimProt A)

/-! ### The simulated slot world and the linked simulated slot world -/

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] [DecidableEq Ct] in
/-- The decision and the stored output of `completeS` depend on the skeletons of the states
only. -/
theorem completeS_skel (s s' t t' : PRStT S W N Tm M VK SK Sec (SlotT W M Sec)) (x : Inst)
    (o : POut W N VK SK Sig Sec Ct) (hs : s.skel = t.skel) (hs' : s'.skel = t'.skel) :
    (completeS s s' x o).1.2 = (completeS t t' x o).1.2 ∧
      (completeS s s' x o).2 = (completeS t t' x o).2 := by
  have h1 : s.ak = t.ak := congrArg (fun q : PRStT S W N Tm M VK SK Sec Unit => q.ak) hs
  have h2 : s'.ak = t'.ak := congrArg (fun q : PRStT S W N Tm M VK SK Sec Unit => q.ak) hs'
  have h3 : s'.st = t'.st := congrArg (fun q : PRStT S W N Tm M VK SK Sec Unit => q.st) hs'
  unfold completeS deliverS newAK
  rw [h1, h2, h3]
  split <;> (try split) <;> (try split_ifs) <;> exact ⟨rfl, rfl⟩

variable [Inhabited Sec]

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq Sec] in
/-- An honest step of the slot copy and of the linked copy are coupled. -/
theorem hon_link_coupled (s : PRStT S W N Tm M VK SK Sec (SlotT W M Sec))
    (u : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)) (m : ℕ → LSess A)
    (hv : SlotLinkRel A s (u, m)) (h : HEv) :
    Coupled (realHonK (slotKDF .read) s h) (realHonK linkKDF u h)
      fun p p₂ => p.1 = p₂.1 ∧ SlotLinkRel A p.2 (p₂.2, m) := by
  obtain ⟨hsk, hr, hseal⟩ := hv
  refine (coupled_and_right (fun b => b.2.ak = u.ak ∧ b.2.ro = u.ro)
    (realHonK_coupled (ρ := LinkRel A m) (B := fun _ _ => False) (κ₁ := slotKDF .read)
      (κ₂ := linkKDF) (fun _ _ _ hr => coupled_pure (Or.inr hr)) s u hsk hr h) ?_).mono ?_
  · intro b hb
    rcases h with ⟨sid, pid, peer, role⟩ | ⟨sid, pid⟩
    · simp only [realHonK] at hb
      split_ifs at hb
      · simp only [linkKDF, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff] at hb
        subst hb
        exact ⟨rfl, rfl⟩
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hb
        subst hb
        exact ⟨rfl, rfl⟩
    · simp only [realHonK, PMF.support_pure, Set.mem_singleton_iff] at hb
      subst hb
      exact ⟨rfl, rfl⟩
  · rintro a b ⟨hab | ⟨h1, h2, h3⟩, hak, hro⟩
    · exact hab.elim
    · exact ⟨h1, h2, h3, sealInv_congr A hseal hak (by rw [hro])⟩

omit [DecidableEq Sec] in
/-- A step off the derivation events of the slot copy and of the linked copy are coupled. -/
theorem adv_link_coupled (s : PRStT S W N Tm M VK SK Sec (SlotT W M Sec))
    (u : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)) (m : ℕ → LSess A)
    (hv : SlotLinkRel A s (u, m)) (e : PEv W N Tm M Sig Ct) (he : derivEv e = false) :
    Coupled (realAdvK (slotKDF .read) A true s e) (realAdvK linkKDF A true u e)
      fun p p₂ => p.1 = p₂.1 ∧ SlotLinkRel A p.2 (p₂.2, m) := by
  obtain ⟨hsk, hr, hseal⟩ := hv
  obtain ⟨heq, hsup⟩ := realAdvK_link_of_not_deriv A m u e he
  have hc := coupled_and_right (fun b => b.2.ak = u.ak ∧ b.2.ro.2 = u.ro.2)
    (realAdvK_coupled A (slot_linkm_derive_coupled A m) (slot_linkm_query_coupled A m) true s u
      hsk hr e) (by rw [← heq]; exact hsup)
  rw [← heq] at hc
  refine hc.mono ?_
  rintro a b ⟨hab | ⟨h1, h2, h3⟩, hak, hro⟩
  · exact hab.elim
  · exact ⟨h1, h2, h3, sealInv_congr A hseal hak (by rw [hro])⟩

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] in
/-- The completions of the simulator over related copies are related. -/
theorem complete_link_rel (s : PRStT S W N Tm M VK SK Sec (SlotT W M Sec))
    (u : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)) (hs : s.skel = u.skel) (x : Inst)
    (p : POut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec (SlotT W M Sec))
    (p₂ : (POut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec (LinkT W M Sec)) ×
      (ℕ → LSess A)) (hp : p.1 = p₂.1.1 ∧ SlotLinkRel A p.2 (p₂.1.2, p₂.2)) :
    (completeS s p.2 x p.1).2 = (completeL u p₂.1.2 x p₂.1.1).2 ∧
      SlotLinkRel A (completeS s p.2 x p.1).1.1 ((completeL u p₂.1.2 x p₂.1.1).1.1, p₂.2) ∧
      (completeS s p.2 x p.1).1.2 = (completeL u p₂.1.2 x p₂.1.1).1.2 := by
  obtain ⟨h1, h2⟩ := completeS_skel s p.2 (u.skel.withRo ([], []))
    (p₂.1.2.skel.withRo ([], [])) x p.1 hs hp.2.1
  refine ⟨?_, by rw [completeS_fst]; exact hp.2, ?_⟩
  · rw [h2, hp.1]
    rfl
  · rw [h1, hp.1]
    rfl

/-- **The starts of the simulator over the slot copy and over the linked copy** are coupled:
the decisions and the stored outputs agree and the copies are related. -/
theorem simCore_link_coupled (hmode : A.mode = .rfc8636) (hinj : ReqInj A)
    (s : SlotSimSt S W N Tm M VK SK Sig Sec Ct) (v : LinkSimSt S W N Tm M VK SK Sig Sec Ct)
    (m : ℕ → LSess A) (hv : SlotLinkRel A s.1 (v.1, m)) (hop : s.2 = v.2)
    (e : POEv W N Tm M Sig Ct) :
    Coupled (slotSimCore A s e) (OracleAdv.run (realOrc A) (simCoreL A v e) m)
      fun q q₂ => q.2 = q₂.1.2 ∧ SlotLinkRel A q.1.1 (q₂.1.1.1, q₂.2) ∧
        q.1.2 = q₂.1.1.2 := by
  obtain ⟨s, op⟩ := s
  obtain ⟨u, op₂⟩ := v
  dsimp only at hv hop
  subst hop
  have hst : s.st = u.st := congrArg (fun q : PRStT S W N Tm M VK SK Sec Unit => q.st) hv.1
  rcases e with h | e
  · simp only [slotSimCore, simCoreL, OracleAdv.run_rand, OracleAdv.run_ret]
    rw [← PMF.bind_pure_comp]
    exact coupled_bind (hon_link_coupled A s u m hv h) fun p p₂ hp =>
      coupled_pure ⟨rfl, hp.2, rfl⟩
  · cases e with
    | corrupt pid =>
      have hP : Pending s pid = Pending u pid := by simp only [Pending, hst]
      simp only [slotSimCore, simCoreL, hP]
      split_ifs
      · exact coupled_pure ⟨rfl, hv, rfl⟩
      · simp only [OracleAdv.run_rand, OracleAdv.run_ret]
        rw [← PMF.bind_pure_comp]
        exact coupled_bind (adv_link_coupled A s u m hv (.corrupt pid) rfl) fun p p₂ hp =>
          coupled_pure ⟨by simp, hp.2, by simp [hp.1]⟩
    | kdcRecv sid pid t n1 n2 X σ =>
      have hmd : slotMode (Ct := Ct) s (.kdcRecv sid pid t n1 n2 X σ) =
          slotMode (Ct := Ct) u (.kdcRecv sid pid t n1 n2 X σ) := by
        simp only [slotMode, hst]
      simp only [slotSimCore, simCoreL, OracleAdv.run_bind, OracleAdv.run_ret, hmd]
      rw [← PMF.bind_pure_comp]
      refine coupled_bind (kdcRecv_link_coupled A hmode hinj s u m hv _ ?_ _ t n1 n2 X σ)
        fun p p₂ hp => coupled_pure (complete_link_rel A s u hv.1 _ p p₂ hp)
      simp only [slotMode]
      split <;> (try split_ifs) <;> simp
    | cliRecv sid pid Y σ ct =>
      have hmd : slotMode (Sig := Sig) s (.cliRecv sid pid Y σ ct) =
          slotMode (Sig := Sig) u (.cliRecv sid pid Y σ ct) := by
        simp only [slotMode, hst]
      simp only [slotSimCore, simCoreL, OracleAdv.run_bind, OracleAdv.run_ret, hmd]
      rw [← PMF.bind_pure_comp]
      refine coupled_bind (cliRecv_link_coupled A s u m hv _ ?_ _ Y σ ct)
        fun p p₂ hp => coupled_pure (complete_link_rel A s u hv.1 _ p p₂ hp)
      simp only [slotMode]
      split <;> (try split_ifs) <;> simp
    | _ =>
      simp only [slotSimCore, simCoreL, slotMode, OracleAdv.run_rand, OracleAdv.run_ret]
      rw [← PMF.bind_pure_comp]
      exact coupled_bind (adv_link_coupled A s u m hv _ rfl) fun p p₂ hp =>
        coupled_pure ⟨by simp [hp.1], hp.2, rfl⟩

omit [Inhabited Sec] in
/-- The oracle of a linked simulated slot world runs the step of `pkinitSlotSimProt A` against
the sessions of the reply-key AEAD. -/
theorem linkSlotSimGame_oracle (i : ℕ)
    (z : (LinkSimSt S W N Tm M VK SK Sig Sec Ct × St Sec) × (ℕ → LSess A))
    (e : POEv W N Tm M Sig Ct) :
    (linkSlotSimGame A i).oracle () z e =
      (OracleAdv.run (KeyedGame.multiOracle (KeyedGame.hybOrc (replyLz A false) (replyLz A true)
        i)) ((pkinitSlotSimProt A).step z.1 e) z.2).map fun x => (x.1.2, (x.1.1, x.2)) := by
  simp only [linkSlotSimGame, KeyedGame.over, OracleAdv.simOracle, OProt.impl,
    OracleAdv.run_bind, OracleAdv.run_ret, PMF.map_bind]
  rw [← PMF.bind_pure_comp]
  simp only [PMF.pure_map, Function.comp_def]
  rfl

omit [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq W] [DecidableEq Sec] [Inhabited Sec]
  [DecidableEq Ct] in
/-- An activation without resumption of the forwarding simulator from two states with the same
stored output keeps each first component and gives the same answers and functionality states. -/
theorem driveP_fin_coupled {X₁ X₂ : Type} (x₁ : X₁) (x₂ : X₂)
    (op : Option (POut W N VK SK Sig Sec Ct)) (d : PDec W N VK SK Sig Sec Ct) (f : St Sec) :
    Coupled (OracleGameUpToBad.driveP fStepP resFwd (finFwd (fwdOut .ack)) 0 (x₁, op) d f)
      (OracleGameUpToBad.driveP fStepP resFwd (finFwd (fwdOut .ack)) 0 (x₂, op) d f)
      fun p p₂ => p.1.1 = x₁ ∧ p₂.1.1 = x₂ ∧ p.1.2 = p₂.1.2 ∧ p.2 = p₂.2 := by
  rcases d with g | o
  · simp only [OracleGameUpToBad.driveP, finFwd, PMF.pure_map]
    refine coupled_bind (coupled_same _) fun q q' hq => ?_
    subst hq
    exact coupled_pure ⟨rfl, rfl, rfl, rfl⟩
  · simp only [OracleGameUpToBad.driveP]
    exact coupled_pure ⟨rfl, rfl, rfl, rfl⟩

/-- The relation of a state of the simulated slot world with a state of the linked simulated
slot world: related copies, equal stored outputs and equal states of the functionality. -/
def SimLinkRel (t : SlotSimSt S W N Tm M VK SK Sig Sec Ct × St Sec)
    (z : (LinkSimSt S W N Tm M VK SK Sig Sec Ct × St Sec) × (ℕ → LSess A)) : Prop :=
  SlotLinkRel A t.1.1 (z.1.1.1, z.2) ∧ t.1.2 = z.1.1.2 ∧ t.2 = z.1.2

/-- **A step of the simulated slot world and of the linked simulated slot world are coupled**
with equal answers and related states. -/
theorem slotSim_link_step_coupled (hmode : A.mode = .rfc8636) (hinj : ReqInj A)
    (t : SlotSimSt S W N Tm M VK SK Sig Sec Ct × St Sec)
    (z : (LinkSimSt S W N Tm M VK SK Sig Sec Ct × St Sec) × (ℕ → LSess A))
    (hz : SimLinkRel A t z) (e : POEv W N Tm M Sig Ct) :
    Coupled ((pkinitSlotSimGame A).oracle () t e) ((linkSlotSimGame A 0).oracle () z e)
      fun z₁ z₂ => z₁.1 = z₂.1 ∧ SimLinkRel A z₁.2 z₂.2 := by
  obtain ⟨h1, h2, h3⟩ := hz
  rw [linkSlotSimGame_oracle]
  change Coupled ((OracleGameUpToBad.withSubP (slotSimStartP A) fStepP resFwd
    (finFwd (fwdOut .ack)) 0 t e).map Prod.swap) _ _
  simp only [OracleGameUpToBad.withSubP, slotSimStartP, pkinitSlotSimProt,
    OracleAdv.run_bind, OracleAdv.run_rand, OracleAdv.run_ret, PMF.map_bind, PMF.bind_map]
  refine coupled_bind (simCore_link_coupled A hmode hinj t.1 z.1.1 z.2 h1 h2 e)
    fun q q₂ hq => ?_
  obtain ⟨⟨s', op⟩, d⟩ := q
  obtain ⟨⟨⟨u', op₂⟩, d₂⟩, m'⟩ := q₂
  obtain ⟨hq1, hq2, hq3⟩ := hq
  dsimp only at hq1 hq2 hq3
  subst hq1 hq3
  simp only [Function.comp_apply, PMF.pure_map]
  rw [← h3, ← PMF.bind_pure_comp, PMF.bind_map]
  refine coupled_bind (driveP_fin_coupled s' u' op (liftPDec d) t.2) fun p p₂ hp => ?_
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
  simp only [Function.comp_apply, Prod.swap_prod_mk]
  refine coupled_pure ⟨by simp [hp4], ?_, hp3, by simp [hp4]⟩
  change SlotLinkRel A p.1.1 (p₂.1.1, m')
  rw [hp1, hp2]
  exact hq2

/-- **The simulated slot world is the linked simulated slot world over the real reply-key
AEAD**: under RFC 8636 with `ReqInj A`, every adversary accepts in `pkinitSlotSimGame A` as in
`linkSlotSimGame A 0`. -/
theorem slotSimGame_accept_eq_link (hmode : A.mode = .rfc8636) (hinj : ReqInj A)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) :
    (pkinitSlotSimGame A).accept B = (linkSlotSimGame A 0).accept B := by
  rw [accept_eq_run _ B () rfl, accept_eq_run _ B () rfl]
  refine map_fst_run_true_eq_of_coupled _ _ (SimLinkRel A)
    (fun t z e hz => slotSim_link_step_coupled A hmode hinj t z hz e) B _ _ ?_
  refine ⟨⟨rfl, ⟨rfl, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero j), fun j _ => rfl⟩,
    ?_⟩, rfl, rfl⟩
  intro j k p _ i hi
  simp [linkSlotSimGame, KeyedGame.over, pkinitSlotSimProt, pInitK, linkKDF] at hi

/-! ### The ciphertext-integrity hop of the simulated slot world -/

omit [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Sec] [Inhabited Sec]
  [DecidableEq Ct] in
/-- `kdcRecv` in a linked slot world asks the reply-key AEAD at most once. -/
theorem lkdcRecv_isQueryBound (md : SlotMode) (u : PRStT S W N Tm M VK SK Sec (LinkT W M Sec))
    (x : Inst) (t : Tm) (n1 n2 : N) (X : W) (σ : Sig) :
    (lkdcRecv (Ct := Ct) A md u x t n1 n2 X σ).IsQueryBound 1 := by
  have hseal : ∀ (h : Sec ⊕ ℕ) (p : Sec × N × PartyId) {β : Type}
      (f : Option Ct → OracleAdv (RQ N Sec Ct) (RA N Sec Ct) β),
      (∀ x, (f x).IsQueryBound 0) → ((linkSeal A h p).bind f).IsQueryBound 1 := by
    intro h p β f hf
    cases h with
    | inl k => exact fun ct => (hf _).mono (Nat.zero_le _)
    | inr j => exact fun r => hf _
  simp only [lkdcRecv]
  split
  · split_ifs
    · intro c lk
      split_ifs
      · exact fun l y σk rk a => hseal _ _ _ fun x => by cases x <;> trivial
      · trivial
    · trivial
  · trivial

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq Tm] [DecidableEq Sec]
  [Inhabited Sec] [DecidableEq Ct] in
/-- `cliRecv` in a linked slot world asks the reply-key AEAD at most once. -/
theorem lcliRecv_isQueryBound (md : SlotMode) (u : PRStT S W N Tm M VK SK Sec (LinkT W M Sec))
    (x : Inst) (Y : W) (σ : Sig) (ct : Ct) :
    (lcliRecv (Sig := Sig) A md u x Y σ ct).IsQueryBound 1 := by
  simp only [lcliRecv]
  split
  · split_ifs
    · intro l
      dsimp only
      split_ifs
      · intro rk
        dsimp only
        generalize rk.1 = h
        cases h with
        | inl k => trivial
        | inr j => exact fun r => trivial
      · trivial
    · trivial
  · trivial

omit [Inhabited Sec] [DecidableEq Ct] in
/-- Every step of `pkinitSlotSimProt A` asks the reply-key AEAD at most once. -/
theorem pkinitSlotSimProt_impl_isQueryBound
    (v : LinkSimSt S W N Tm M VK SK Sig Sec Ct × St Sec) (e : POEv W N Tm M Sig Ct) :
    ((pkinitSlotSimProt A).impl v e).IsQueryBound 1 := by
  have hcore : (simCoreL A v.1 e).IsQueryBound 1 := by
    rcases e with h | e
    · exact fun _ => trivial
    · cases e with
      | corrupt pid =>
        simp only [simCoreL]
        split_ifs
        · trivial
        · exact fun _ => trivial
      | kdcRecv sid pid t n1 n2 X σ =>
        exact OracleAdv.isQueryBound_bind (n := 0)
          (f := fun p => OracleAdv.ret (completeL v.1.1 p.2 (sid, pid) p.1))
          (lkdcRecv_isQueryBound A _ _ _ t n1 n2 X σ) (fun _ => trivial)
      | cliRecv sid pid Y σ ct =>
        exact OracleAdv.isQueryBound_bind (n := 0)
          (f := fun p => OracleAdv.ret (completeL v.1.1 p.2 (sid, pid) p.1))
          (lcliRecv_isQueryBound A _ _ _ Y σ ct) (fun _ => trivial)
      | _ => exact fun _ => trivial
  have h := OracleAdv.isQueryBound_bind (n := 0) hcore
    (f := fun q => OracleAdv.rand (OracleGameUpToBad.driveP fStepP resFwd
      (finFwd (fwdOut .ack)) 0 q.1 (liftPDec q.2) v.2) fun p => .ret ((p.1, p.2.1), p.2.2))
    fun _ _ => trivial
  simpa [OProt.impl, pkinitSlotSimProt, OracleAdv.bind_assoc] using
    OracleAdv.isQueryBound_bind (n := 0)
      (f := fun p => (OracleAdv.ret (p.2, p.1) : OracleAdv (RQ N Sec Ct) (RA N Sec Ct)
        (_ × (LinkSimSt S W N Tm M VK SK Sig Sec Ct × St Sec))))
      h (fun _ => trivial)

omit [Inhabited Sec] [DecidableEq Ct] in
/-- The reduction through `pkinitSlotSimProt A` of a `q`-query adversary asks at most `q`
queries. -/
theorem pkinitSlotSimProt_simRed_isQueryBound {q : ℕ}
    {B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool}
    (hB : B.IsQueryBound q) : ((pkinitSlotSimProt A).simRed B).IsQueryBound q := by
  have h := OracleAdv.isQueryBound_bind (n := 0) (f := fun x => OracleAdv.ret x.1)
    (OracleAdv.isQueryBound_simulate_mul (pkinitSlotSimProt_impl_isQueryBound A) hB
      (pkinitSlotSimProt A).init) fun _ => trivial
  simpa [OProt.simRed] using h

variable [Inhabited N]

/-- **The reduction to one-time INT-CTXT of the reply-key AEAD at the slot `j` of the simulated
slot world**: the adversary `B` through the protocol `pkinitSlotSimProt A`, then `ctxtLzRed` at
the session `j`. -/
noncomputable def slotSimCtxtRed (q j : ℕ)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool)
    (hB : B.IsQueryBound q) :
    CatCrypt.Crypto.HPKE.BaseCCA.OTCTXTAdversary Unit (Sec × N × PartyId) Ct q :=
  ctxtLzRed (E := A.replyAEAD) (dec' := fun k _ ct => A.decPart k ct) q j
    ((pkinitSlotSimProt A).simRed B) (pkinitSlotSimProt_simRed_isQueryBound A hB)

/-- **The ciphertext-integrity hop of the simulated slot world.** Under RFC 8636 with
`ReqInj A` and a correct encryption of EncASRepPart, the advantage of a `q`-query adversary `B`
between the simulated slot world and the linked simulated slot world whose first `q` reply-key
sessions decrypt ideally is at most the sum over `j < q` of the one-time INT-CTXT advantages of
`slotSimCtxtRed`. -/
theorem slotSim_ctxt_hop (hmode : A.mode = .rfc8636) (hinj : ReqInj A)
    (henc : ∀ k cf p, A.decPart k (A.encPart k cf p) = some p) (q : ℕ)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool)
    (hB : B.IsQueryBound q) :
    KeyedGame.advantage (pkinitSlotSimGame A) (linkSlotSimGame A q) B ≤
      ∑ j ∈ Finset.range q, otctxtAdvantage A.replyAEAD (slotSimCtxtRed A q j B hB) := by
  have h := ctxtLz_hyb_le (E := A.replyAEAD) (dec' := fun k _ ct => A.decPart k ct)
    (replyAEAD_correct A henc) (fun _ _ _ _ => rfl) q q _
    (pkinitSlotSimProt_simRed_isQueryBound A hB)
  rw [← KeyedGame.advantage_over] at h
  simp only [KeyedGame.advantage] at h ⊢
  rw [slotSimGame_accept_eq_link A hmode hinj B]
  exact h

end LinkedSim

end CatCrypt.Crypto.PKINIT
