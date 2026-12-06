/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PKINIT.SquareCtxtSim

/-!
# PKINIT against the key-exchange functionality: the linked slot worlds over the LOR game

The one-time IND-CPA hop and the content step of the bound between the slot world and the
simulated slot world.

## Main results

* `linkSlot_accept_eq_lor`, `linkSlotSim_accept_eq_lor`: the linked slot worlds with ideal
  decryption at their first `q` sessions as the left worlds `linkSlotLor A 0` and
  `linkSlotSimLor A 0`.
* `slot_lor_hop`, `slotSim_lor_hop`: the left-or-right hops, bounded by the one-time IND-CPA
  advantages of `slotLorRed` and `slotSimLorRed`.
* `pkinit_slot_sim_le_of_content`: the bound between the slot world and the simulated slot world
  from the equality of the right worlds `linkSlotLor A q` and `linkSlotSimLor A q`.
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

/-! ## The linked slot worlds over the left-or-right game -/

section LorLink

open CatCrypt.Crypto.HPKE.BaseCCA (OTCPAAdversary otcpaAdvantage)

variable {S W N Tm M VK SK Sig Sec Ct : Type} [Fintype S] [Nonempty S] [Fintype N]
  [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] [DecidableEq Ct] [Inhabited Sec] [Inhabited N]
  (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

/-- The slots of a linked key-derivation state have session indices below the counter. -/
def SlotIdxInv (u : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)) : Prop :=
  ∀ e ∈ u.ro.2.1, e.2 < u.ro.2.2

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] [DecidableEq Ct]
  [Inhabited Sec] [Inhabited N] in
/-- Drawing a KDC signing key pair keeps the key-derivation state. -/
theorem ltKAt_ro {T : Type} (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId) :
    ∀ z ∈ (ltKAt A s p).support, z.2.ro = s.ro := by
  intro z hz
  unfold ltKAt at hz
  split at hz
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    rfl
  · simp only [PMF.support_map, Set.mem_image] at hz
    obtain ⟨l, -, rfl⟩ := hz
    rfl

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] [DecidableEq Ct] [Inhabited Sec] [Inhabited N] in
/-- The check of a KDC session keeps the key-derivation state. -/
theorem kdcCheck_ro {T : Type} (filt : Bool) (s : PRStT S W N Tm M VK SK Sec T) (x : Inst)
    (r : Rec Sec) (t : Tm) (n1 n2 : N) (X : W) (σ : Sig) :
    ∀ z ∈ (kdcCheck A filt s x r t n1 n2 X σ).support, z.2.ro = s.ro := by
  intro z hz
  simp only [kdcCheck, PMF.support_map, Set.mem_image] at hz
  obtain ⟨l, hl, rfl⟩ := hz
  unfold ltCAt at hl
  split at hl
  · simp only [PMF.support_pure, Set.mem_singleton_iff] at hl
    subst hl
    rfl
  · simp only [PMF.support_map, Set.mem_image] at hl
    obtain ⟨l', -, rfl⟩ := hl
    rfl

omit [DecidableEq Sec] [Inhabited Sec] in
/-- A key handle of a linked key derivation keeps the slots below the counter, raises the
counter by at most one, and is a slot at most the counter. -/
theorem linkDerive_inv (md : SlotMode) (t : LinkT W M Sec) (i : KInp W M)
    (ht : ∀ e ∈ t.2.1, e.2 < t.2.2) :
    ∀ z ∈ (linkDerive md t i).support, (∀ e ∈ z.2.2.1, e.2 < z.2.2.2) ∧
      z.2.2.2 ≤ t.2.2 + 1 ∧ ∀ j, z.1 = .inr j → j ≤ t.2.2 := by
  have hnew : (∀ e ∈ (linkNew t i).2.2.1, e.2 < (linkNew t i).2.2.2) ∧
      (linkNew t i).2.2.2 ≤ t.2.2 + 1 ∧ ∀ j, (linkNew t i).1 = .inr j → j ≤ t.2.2 := by
    refine ⟨fun e he => ?_, le_refl _, fun j hj => ?_⟩
    · simp only [linkNew, List.mem_cons] at he
      rcases he with rfl | he
      · simp [linkNew]
      · exact Nat.lt_succ_of_lt (ht e he)
    · simp only [linkNew, Sum.inr.injEq] at hj
      omega
  intro z hz
  cases md with
  | draw =>
    simp only [linkDerive, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact hnew
  | read =>
    simp only [linkDerive] at hz
    split at hz
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      rename_i j hj
      exact ⟨ht, Nat.le_succ _, fun j' hj' => by
        simp only [Sum.inr.injEq] at hj'
        subst hj'
        exact (ht _ (mem_of_lookup_eq_some hj)).le⟩
    · simp only [PMF.support_map, Set.mem_image] at hz
      obtain ⟨p, -, rfl⟩ := hz
      exact ⟨ht, Nat.le_succ _, fun j hj => by simp at hj⟩
  | find =>
    simp only [linkDerive] at hz
    split at hz
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      rename_i j hj
      exact ⟨ht, Nat.le_succ _, fun j' hj' => by
        simp only [Sum.inr.injEq] at hj'
        subst hj'
        exact (ht _ (mem_of_lookup_eq_some hj)).le⟩
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hnew

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq Sec] [DecidableEq Ct] [Inhabited Sec] [Inhabited N] in
/-- An honest step of a linked slot world keeps the key-derivation state. -/
theorem realHonK_link_ro (u : PRStT S W N Tm M VK SK Sec (LinkT W M Sec)) (h : HEv) :
    ∀ p ∈ (realHonK linkKDF u h).support, p.2.ro = u.ro := by
  intro p hp
  cases h with
  | newSession sid pid peer role =>
    simp only [realHonK] at hp
    split_ifs at hp
    · simp only [linkKDF, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff] at hp
      subst hp
      rfl
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hp
      subst hp
      rfl
  | getKey sid pid =>
    simp only [realHonK, PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp
    rfl

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] [DecidableEq Sec] [DecidableEq Ct]
  [Inhabited Sec] [Inhabited N] in
/-- A seal under a key handle that is a slot at most `c` queries only sessions at most `c`. -/
theorem linkSeal_progSat {β : Type} (h : Sec ⊕ ℕ) (p : Sec × N × PartyId) (c : ℕ)
    (hh : ∀ j, h = .inr j → j ≤ c) (Q : β → Prop)
    (f : Option Ct → OracleAdv (RQ N Sec Ct) (RA N Sec Ct) β)
    (hf : ∀ o, ProgSat (fun d : RQ N Sec Ct => d.1 ≤ c) Q (f o)) :
    ProgSat (fun d : RQ N Sec Ct => d.1 ≤ c) Q ((linkSeal A h p).bind f) := by
  cases h with
  | inl k => exact fun ct _ => hf _
  | inr j => exact ⟨hh j rfl, fun r => hf _⟩

omit [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Sec] [DecidableEq Ct]
  [Inhabited Sec] [Inhabited N] in
/-- `kdcRecv` in a linked slot world asks only slots at most the counter, keeps the slots below
the counter and raises the counter by at most one. -/
theorem lkdcRecv_progSat (md : SlotMode) (u : PRStT S W N Tm M VK SK Sec (LinkT W M Sec))
    (x : Inst) (t : Tm) (n1 n2 : N) (X : W) (σ : Sig) (hu : SlotIdxInv u) :
    ProgSat (fun d : RQ N Sec Ct => d.1 ≤ u.ro.2.2)
      (fun z : POut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec (LinkT W M Sec) =>
        SlotIdxInv z.2 ∧ z.2.ro.2.2 ≤ u.ro.2.2 + 1)
      (lkdcRecv A md u x t n1 n2 X σ) := by
  have hret : SlotIdxInv u ∧ u.ro.2.2 ≤ u.ro.2.2 + 1 := ⟨hu, Nat.le_succ _⟩
  unfold lkdcRecv
  split
  · split_ifs
    · intro c hc lk hlk
      have hro : lk.2.ro = u.ro :=
        (ltKAt_ro A c.2 x.2 lk hlk).trans (kdcCheck_ro A true u x _ t n1 n2 X σ c hc)
      split_ifs
      · intro l hl y _ σk _ rk hrk a _
        have hl' : l.2.ro = u.ro := (ltKAt_ro A _ x.2 l hl).trans hro
        have hd := linkDerive_inv md l.2.ro _ (by rw [hl']; exact hu) rk hrk
        rw [hl'] at hd
        refine linkSeal_progSat A rk.1 _ _ (fun j hj => hd.2.2 j hj) _ _ fun o => ?_
        cases o <;> exact ⟨hd.1, hd.2.1⟩
      · exact ⟨by unfold SlotIdxInv; rw [hro]; exact hu, by rw [hro]; omega⟩
    · exact hret
  · exact hret

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq Tm] [DecidableEq Sec]
  [DecidableEq Ct] [Inhabited Sec] [Inhabited N] in
/-- `cliRecv` in a linked slot world asks only slots at most the counter, keeps the slots below
the counter and raises the counter by at most one. -/
theorem lcliRecv_progSat (md : SlotMode) (u : PRStT S W N Tm M VK SK Sec (LinkT W M Sec))
    (x : Inst) (Y : W) (σ : Sig) (ct : Ct) (hu : SlotIdxInv u) :
    ProgSat (fun d : RQ N Sec Ct => d.1 ≤ u.ro.2.2)
      (fun z : POut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec (LinkT W M Sec) =>
        SlotIdxInv z.2 ∧ z.2.ro.2.2 ≤ u.ro.2.2 + 1)
      (lcliRecv A md u x Y σ ct) := by
  have hret : SlotIdxInv u ∧ u.ro.2.2 ≤ u.ro.2.2 + 1 := ⟨hu, Nat.le_succ _⟩
  unfold lcliRecv
  split
  · split_ifs
    · intro l hl
      have hl' : l.2.ro = u.ro := ltKAt_ro A u _ l hl
      dsimp only
      split_ifs
      · intro rk hrk
        have hd := linkDerive_inv md l.2.ro _ (by rw [hl']; exact hu) rk hrk
        rw [hl'] at hd
        have hout : ∀ (n1 : N) (pr : PartyId) (o : Option (Sec × N × PartyId)),
            (lcliOut (Sig := Sig) (Ct := Ct) l.2 x rk.2 n1 pr o).2.ro = rk.2 := by
          intro n1 pr o
          unfold lcliOut
          split
          · split_ifs <;> rfl
          · rfl
        rcases h : rk.1 with k | j
        · simp only [h, linkOpen, OracleAdv.bind]
          exact ⟨by unfold SlotIdxInv; rw [hout]; exact hd.1, by rw [hout]; exact hd.2.1⟩
        · simp only [h, linkOpen, OracleAdv.bind]
          exact ⟨hd.2.2 j h, fun r =>
            ⟨by unfold SlotIdxInv; rw [hout]; exact hd.1, by rw [hout]; exact hd.2.1⟩⟩
      · exact ⟨by unfold SlotIdxInv; rw [hl']; exact hu, by rw [hl']; omega⟩
    · exact hret
  · exact hret

omit [DecidableEq Sec] [DecidableEq Ct] [Inhabited N] in
/-- A step of the adversary port of a linked slot world asks only slots at most the counter,
keeps the slots below the counter and raises the counter by at most one. -/
theorem linkAdv_progSat (u : PRStT S W N Tm M VK SK Sec (LinkT W M Sec))
    (e : PEv W N Tm M Sig Ct) (hu : SlotIdxInv u) :
    ProgSat (fun d : RQ N Sec Ct => d.1 ≤ u.ro.2.2)
      (fun z : POut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec (LinkT W M Sec) =>
        SlotIdxInv z.2 ∧ z.2.ro.2.2 ≤ u.ro.2.2 + 1)
      (linkAdv A u e) := by
  classical
  have hnd : derivEv e = false → ProgSat (fun d : RQ N Sec Ct => d.1 ≤ u.ro.2.2)
      (fun z : POut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec (LinkT W M Sec) =>
        SlotIdxInv z.2 ∧ z.2.ro.2.2 ≤ u.ro.2.2 + 1)
      (linkAdv A u e) := fun he => by
    rw [linkAdv_of_not_deriv A u e he]
    intro z hz
    have h := ((realAdvK_link_of_not_deriv A (fun _ => (none, none)) u e he).2 z hz).2
    exact ⟨by unfold SlotIdxInv; rw [h]; exact hu, by rw [h]; omega⟩
  cases e with
  | kdcRecv sid pid t n1 n2 X σ => exact lkdcRecv_progSat A _ u _ t n1 n2 X σ hu
  | cliRecv sid pid Y σ ct => exact lcliRecv_progSat A _ u _ Y σ ct hu
  | _ => exact hnd rfl

omit [DecidableEq Sec] [DecidableEq Ct] [Inhabited N] in
/-- **The steps of the linked slot world query the slots below the counter**: each step asks
only sessions at most the counter, keeps the slots below the counter and raises the counter by
at most one. -/
theorem pkinitSlotProt_progSat (u : PRStT S W N Tm M VK SK Sec (LinkT W M Sec))
    (e : POEv W N Tm M Sig Ct) (hu : SlotIdxInv u) :
    ProgSat (fun d : RQ N Sec Ct => d.1 ≤ u.ro.2.2)
      (fun x : POOut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec (LinkT W M Sec) =>
        SlotIdxInv x.2 ∧ x.2.ro.2.2 ≤ u.ro.2.2 + 1)
      ((pkinitSlotProt A).impl u e) := by
  refine ProgSat.bind ?_ fun (p : PRStT S W N Tm M VK SK Sec (LinkT W M Sec) ×
    POOut W N VK SK Sig Sec Ct) (hp : SlotIdxInv p.1 ∧ p.1.ro.2.2 ≤ u.ro.2.2 + 1) => hp
  rcases e with h | e
  · intro p hp
    have := realHonK_link_ro u h p hp
    exact ⟨by unfold SlotIdxInv; rw [this]; exact hu, by rw [this]; omega⟩
  · exact ProgSat.bind (linkAdv_progSat A u e hu) fun p hp => hp

omit [DecidableEq Ct] [Inhabited N] in
/-- The steps of the linked simulated slot world query the slots below the counter of the
copy. -/
theorem pkinitSlotSimProt_progSat (v : LinkSimSt S W N Tm M VK SK Sig Sec Ct × St Sec)
    (e : POEv W N Tm M Sig Ct) (hu : SlotIdxInv v.1.1) :
    ProgSat (fun d : RQ N Sec Ct => d.1 ≤ v.1.1.ro.2.2)
      (fun x : POOut W N VK SK Sig Sec Ct × (LinkSimSt S W N Tm M VK SK Sig Sec Ct × St Sec) =>
        SlotIdxInv x.2.1.1 ∧ x.2.1.1.ro.2.2 ≤ v.1.1.ro.2.2 + 1)
      ((pkinitSlotSimProt A).impl v e) := by
  classical
  have hro : ∀ u' : PRStT S W N Tm M VK SK Sec (LinkT W M Sec), u'.ro.2 = v.1.1.ro.2 →
      SlotIdxInv u' ∧ u'.ro.2.2 ≤ v.1.1.ro.2.2 + 1 := fun u' h =>
    ⟨by unfold SlotIdxInv; rw [h]; exact hu, by rw [h]; omega⟩
  refine ProgSat.bind ?_ fun (p : (LinkSimSt S W N Tm M VK SK Sig Sec Ct × St Sec) ×
    POOut W N VK SK Sig Sec Ct) (hp : SlotIdxInv p.1.1.1 ∧ p.1.1.1.ro.2.2 ≤ v.1.1.ro.2.2 + 1) =>
      hp
  refine ProgSat.bind ?_ fun (q : LinkSimSt S W N Tm M VK SK Sig Sec Ct ×
    (CatCrypt.Crypto.AKE.X3DHSquare.FEv Sec ⊕ POut W N VK SK Sig Sec Ct))
      (hq : SlotIdxInv q.1.1 ∧ q.1.1.ro.2.2 ≤ v.1.1.ro.2.2 + 1) => ?_
  swap
  · intro p hp
    have h := driveP_finFwd_fst fStepP resFwd
      (CatCrypt.Crypto.Messaging.SignalStackUC.fwdOut .ack) q.1 (liftPDec q.2) v.2 p hp
    change SlotIdxInv p.1.1 ∧ p.1.1.ro.2.2 ≤ v.1.1.ro.2.2 + 1
    rw [h]
    exact hq
  rcases e with h | e
  · intro p hp
    exact hro _ (by rw [realHonK_link_ro v.1.1 h p hp])
  · have hnd : ∀ e' : PEv W N Tm M Sig Ct, derivEv e' = false →
        ∀ z ∈ (realAdvK linkKDF A true v.1.1 e').support,
          SlotIdxInv z.2 ∧ z.2.ro.2.2 ≤ v.1.1.ro.2.2 + 1 := fun e' he z hz =>
      hro _ ((realAdvK_link_of_not_deriv A (fun _ => (none, none)) v.1.1 e' he).2 z hz).2
    cases e with
    | corrupt pid =>
      simp only [simCoreL]
      split_ifs
      · exact hro _ rfl
      · exact fun z hz => hnd (.corrupt pid) rfl z hz
    | kdcRecv sid pid t n1 n2 X σ =>
      refine ProgSat.bind (lkdcRecv_progSat A _ v.1.1 _ t n1 n2 X σ hu) ?_
      intro p hp
      exact hp
    | cliRecv sid pid Y σ ct =>
      refine ProgSat.bind (lcliRecv_progSat A _ v.1.1 _ Y σ ct hu) ?_
      intro p hp
      exact hp
    | _ => exact fun z hz => hnd _ rfl z hz

/-- The multi-key left-or-right game of the reply-key AEAD at the hybrid `i`: the sessions
`j < i` seal their right message. -/
noncomputable def replyLor (i : ℕ) :
    KeyedGame (ℕ × (Unit × (Sec × N × PartyId) × (Sec × N × PartyId))) (Option Ct) :=
  KeyedGame.hybGame (otLorGame A.replyAEAD true) (otLorGame A.replyAEAD false) i

/-- **The linked slot world over the left-or-right game at the hybrid `i`**: the protocol
`pkinitSlotProt A` over the left-or-right game seen through `sealProt`. -/
noncomputable def linkSlotLor (i : ℕ) :
    KeyedGame (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) :=
  ((replyLor A i).over (sealProt Unit (Sec × N × PartyId) Ct)).over (pkinitSlotProt A)

/-- **The linked simulated slot world over the left-or-right game at the hybrid `i`**. -/
noncomputable def linkSlotSimLor (i : ℕ) :
    KeyedGame (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) :=
  ((replyLor A i).over (sealProt Unit (Sec × N × PartyId) Ct)).over (pkinitSlotSimProt A)

omit [DecidableEq Sec] in
/-- **Ideal decryption as seals in the linked slot world.** For an adversary with at most `q`
queries, the linked slot world with ideal decryption at its first `q` sessions accepts as the
left world of `linkSlotLor`. -/
theorem linkSlot_accept_eq_lor (q : ℕ)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool)
    (hB : B.IsQueryBound q) :
    (linkSlotGame A q).accept B = (linkSlotLor A 0).accept B :=
  ctxtHyb_accept_eq_lor A.replyAEAD _ (pkinitSlotProt A) (fun u => u.ro.2.2) SlotIdxInv
    (fun u e hu => pkinitSlotProt_progSat A u e hu)
    (fun _ h => by simp [pkinitSlotProt, pInitK, linkKDF] at h) rfl q B hB

/-- Ideal decryption as seals in the linked simulated slot world. -/
theorem linkSlotSim_accept_eq_lor (q : ℕ)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool)
    (hB : B.IsQueryBound q) :
    (linkSlotSimGame A q).accept B = (linkSlotSimLor A 0).accept B :=
  ctxtHyb_accept_eq_lor A.replyAEAD _ (pkinitSlotSimProt A) (fun v => v.1.1.ro.2.2)
    (fun v => SlotIdxInv v.1.1) (fun v e hu => pkinitSlotSimProt_progSat A v e hu)
    (fun _ h => by simp [pkinitSlotSimProt, pInitK, linkKDF] at h) rfl q B hB

/-- **The reduction to one-time IND-CPA of the reply-key AEAD at the slot `j`**: the adversary
`B` through `pkinitSlotProt A` and then `sealProt`, then `otLorRed` at the session `j`. -/
noncomputable def slotLorRed (j : ℕ)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) :
    OTCPAAdversary Unit (Sec × N × PartyId) Ct :=
  otLorRed (KeyedGame.sessReduction (otLorGame A.replyAEAD true) (otLorGame A.replyAEAD false) j
    ((sealProt Unit (Sec × N × PartyId) Ct).simRed ((pkinitSlotProt A).simRed B)))

/-- The reduction to one-time IND-CPA of the reply-key AEAD at the slot `j` of the simulated
slot world. -/
noncomputable def slotSimLorRed (j : ℕ)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) :
    OTCPAAdversary Unit (Sec × N × PartyId) Ct :=
  otLorRed (KeyedGame.sessReduction (otLorGame A.replyAEAD true) (otLorGame A.replyAEAD false) j
    ((sealProt Unit (Sec × N × PartyId) Ct).simRed ((pkinitSlotSimProt A).simRed B)))

omit [DecidableEq Sec] in
/-- **The left-or-right hop of the linked slot world**: the advantage between its left world
and its world whose first `q` sessions seal the right message is at most the sum of the
one-time IND-CPA advantages of `slotLorRed`. -/
theorem slot_lor_hop (q : ℕ)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) :
    KeyedGame.advantage (linkSlotLor A 0) (linkSlotLor A q) B ≤
      ∑ j ∈ Finset.range q, otcpaAdvantage A.replyAEAD (slotLorRed A j B) := by
  unfold linkSlotLor replyLor slotLorRed
  rw [KeyedGame.advantage_over, KeyedGame.advantage_over]
  exact otLor_hybrid_le A.replyAEAD q _

/-- The left-or-right hop of the linked simulated slot world. -/
theorem slotSim_lor_hop (q : ℕ)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) :
    KeyedGame.advantage (linkSlotSimLor A 0) (linkSlotSimLor A q) B ≤
      ∑ j ∈ Finset.range q, otcpaAdvantage A.replyAEAD (slotSimLorRed A j B) := by
  unfold linkSlotSimLor replyLor slotSimLorRed
  rw [KeyedGame.advantage_over, KeyedGame.advantage_over]
  exact otLor_hybrid_le A.replyAEAD q _

/-- **The bound between the slot world and the simulated slot world, given the content
step.** -/
theorem pkinit_slot_sim_le_of_content (hmode : A.mode = .rfc8636) (hinj : ReqInj A)
    (henc : ∀ k cf p, A.decPart k (A.encPart k cf p) = some p) (q : ℕ)
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool)
    (hB : B.IsQueryBound q)
    (h3 : (linkSlotLor A q).accept B = (linkSlotSimLor A q).accept B) :
    KeyedGame.advantage (pkinitSlotGame A) (pkinitSlotSimGame A) B ≤
      ∑ j ∈ Finset.range q, otctxtAdvantage A.replyAEAD (slotCtxtRed A q j B hB) +
      ∑ j ∈ Finset.range q, otctxtAdvantage A.replyAEAD (slotSimCtxtRed A q j B hB) +
      ∑ j ∈ Finset.range q, otcpaAdvantage A.replyAEAD (slotLorRed A j B) +
      ∑ j ∈ Finset.range q, otcpaAdvantage A.replyAEAD (slotSimLorRed A j B) := by
  have h1 := slot_ctxt_hop A hmode hinj henc q B hB
  have h2 := slotSim_ctxt_hop A hmode hinj henc q B hB
  have h4 := slot_lor_hop A q B
  have h5 := slotSim_lor_hop A q B
  simp only [KeyedGame.advantage] at h1 h2 h4 h5 ⊢
  rw [linkSlot_accept_eq_lor A q B hB] at h1
  rw [linkSlotSim_accept_eq_lor A q B hB, absDiff_comm] at h2
  rw [h3] at h4
  rw [absDiff_comm] at h5
  calc _ ≤ _ := absDiff_triangle _ ((linkSlotLor A 0).accept B) _
    _ ≤ _ := add_le_add h1 ((absDiff_triangle _ ((linkSlotSimLor A q).accept B) _).trans
      (add_le_add h4 ((absDiff_triangle _ ((linkSlotSimLor A 0).accept B) _).trans
        (add_le_add h5 h2))))
    _ = _ := by ring

/- Remaining step, as a plan.

The content step `(linkSlotLor A q).accept B = (linkSlotSimLor A q).accept B` for a `q`-query
adversary `B`, under `A.mode = .rfc8636` and `ReqInj A`, closes the main bound
`pkinit_slot_sim_le` through `pkinit_slot_sim_le_of_content`; it needs no further hypothesis.
Proof by `map_fst_run_true_eq_of_coupled_bounded` with the potential `u.ro.2.2` (the queries go
to sessions below `q`, which seal the right message, by `pkinitSlotProt_progSat` and
`pkinitSlotSimProt_progSat`), at a relation `LorSimRel` of the states
`((u, tab), m)` of the slot world and `((((u', op), f), tab'), m')` of the simulated slot world:

* `m = m'` (the left-or-right sessions), `op = none`;
* `u` and `u'` agree on `ltC`, `ltK`, `cli`, `logC`, `logK`, `cache`, `ro`, and on the corrupt
  marks, notices, cursor and the records of `st` up to the record keys; `keyOf st x = ak x` on
  both sides; `(u.ak x).isSome = (u'.ak x).isSome`;
* `f.corrupt = u.st.corrupt`, `f.notices = u.st.notices`, the records of `f` are those of `u.st`
  up to `status`, `status = .fresh` exactly at the records without key;
* off the sessions with `status = .completed` in `f` (the hidden sessions), `u.ak = u'.ak`;
* a hidden session `x` with record `r` whose session `(x.1, r.peer)` has no key has neither its
  party nor its peer corrupt (`Pending` keeps this);
* a hidden initiator has a sealed responder at `(x.1, r.peer)`;
* `tab j` and `tab' j` are both empty or both hold `(ad, p, ct)` and `(ad, p', ct)` with the same
  ciphertext and `p.2 = p'.2`, where `p.1` and `p'.1` are `u.ak` and `u'.ak` of the sealer, the
  KDC session of the input of the slot `j` (`kdfIn_kdc_inj`).

Step coupling: at `kdcRecv` of an unexposed KDC session in the mode `draw`, the AK of the slot
world is coupled with the fresh key of `fStepP` and the AK of the copy is drawn independently;
the ciphertext is the right seal in both worlds, so the draw of the AK commutes past the query
(`PMF.bind_comm` after the run of the query). At an exposed session the two AKs are coupled equal.
At `cliRecv` in the mode `find`, the opening reads `tab` at the slot of the client's input,
whose sealer is the partner session (`kdfIn_kdc_inj`, `slot_idx_unique`); `F_AKE` gives the
partner key (`newKeyStep_key_partner`) for an unexposed client and the copy key for an exposed
one, and `deliverS` never takes the `newKeyUnlinked` branch. The other events act on the
agreeing components alike. -/

end LorLink

end CatCrypt.Crypto.PKINIT
