/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.PKINIT.SquareGDH

/-!
# PKINIT against the key-exchange functionality: the slot worlds

The slot worlds of the PKINIT square and the two hops that replace the reply keys of the KDC
sessions with an uncorrupted peer by independent slot keys.

**Slots.** The key derivation of a slot world has a table and a list of slots, both of type
`List (KInp W M × Sec)` (`SlotT`). A KDC session whose peer is uncorrupted when its request is
checked draws its reply key uniformly and records it as a slot at its input, outside the table
(`slotKDF .draw`); a client session whose party and peer are uncorrupted when it receives the
reply reads the slot at its input, or draws one when there is none (`slotKDF .find`); every
other key derivation of a session reads the slots first and the table after (`slotDerive`); the
queries of the adversary read the table only (`slotMode` chooses the mode). The slot world
`pkinitSlotGame A` is the filtered protocol with this key derivation, and the simulated slot
world `pkinitSlotSimGame A` is the simulator `pkinitSim A` over a copy with this key derivation,
running with `F_AKE`.

**The bad event** `SlotBadT`, a transition of the key-derivation state: the table receives an
input that is a slot (a query of the adversary at the reply-key input of a slot), or a slot is
recorded at an input that the slots or the table already hold (a collision). Per slot index,
`slotBadT_imp`: a bad transition is a query at the `j`-th slot (`SlotHitJ j`) for some `j` below
the number of slots, or a collision (`SlotColl`).

**The hops.** The filtered and the slot world agree up to the bad event of the slot world
(`advantage_filt_slot_le`), and so do the simulated and the simulated slot world
(`advantage_sim_slotSim_le`). Both follow from one coupling of the protocol steps at two key
derivations (`kdcRecvK_coupled`, `cliRecvK_coupled`, `realAdvK_coupled`, `realHonK_coupled`):
the steps of the protocol read the key-derivation state only through the key derivation. The
slot world and the simulated slot world differ in the keys of the sessions, which the encryption
of EncASRepPart under a slot key hides; their advantage is the middle term of
`pkinit_filt_advantage_le_badGame`.

## Main definitions

* `PRStT.skel`, `PRStT.withRo`: a state without its key-derivation component, and back.
* `SlotT`, `slotDerive`, `slotFind`, `SlotMode`, `slotKDF`, `slotMode`: the slotted key
  derivation.
* `SlotRel`, `SlotBadT`: the relation of a table with a slotted state, and the bad transition.
* `SlotHitJ`, `SlotColl`: the bad transition at the `j`-th slot, and a collision of a slot.
* `pkinitSlotGame`, `slotBadProb`: the slot world and the probability of its bad event.
* `slotSimCore`, `pkinitSlotSimGame`, `slotSimBadProb`: the simulated slot world.

## Main results

* `realAdvK_coupled`, `realHonK_coupled`: the steps at two coupled key derivations.
* `slotBadT_imp`: the bad transition per slot index.
* `advantage_filt_slot_le`, `advantage_sim_slotSim_le`: the two hops.
* `pkinit_filt_advantage_le_badGame`: the advantage between the filtered and the simulated game
  is at most the two bad-event probabilities plus the advantage between the slot worlds.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.PKINIT

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.AKE.X3DHSquare (KDFOp lazyKDF FEv FOut)
open CatCrypt.Crypto.PAKE.CPaceSquare (roAt)
open CatCrypt.Crypto.AKE.TLSSquareGDH (Coupled coupled_pure coupled_same coupled_bind coupled_map
  coupled_indep absDiff_le_of_coupled)
open CatCrypt.Crypto.Messaging.SignalStackUC (fwdOut)
open scoped ENNReal

/-! ## Skeletons of states -/

section Skel

variable {S W N Tm M VK SK Sec : Type}

/-- The state without its key-derivation component. -/
def PRStT.skel {T : Type} (s : PRStT S W N Tm M VK SK Sec T) :
    PRStT S W N Tm M VK SK Sec Unit :=
  { s with ro := () }

/-- A state without key-derivation component, with the key-derivation state `r`. -/
def PRStT.withRo {T : Type} (s : PRStT S W N Tm M VK SK Sec Unit) (r : T) :
    PRStT S W N Tm M VK SK Sec T :=
  { s with ro := r }

/-- Two distributions that are images of one distribution of skeletons, with the key-derivation
states `r₁` and `r₂`, are coupled with equal outputs and equal skeletons. -/
theorem coupled_withRo {α T₁ T₂ : Type} (p : PMF (α × PRStT S W N Tm M VK SK Sec Unit))
    (r₁ : T₁) (r₂ : T₂) :
    Coupled (p.map fun q => (q.1, q.2.withRo r₁)) (p.map fun q => (q.1, q.2.withRo r₂))
      fun z z₂ => z.1 = z₂.1 ∧ z.2.skel = z₂.2.skel ∧ z.2.ro = r₁ ∧ z₂.2.ro = r₂ :=
  coupled_map _ _ ((coupled_same p).mono fun a b h => by subst h; exact ⟨rfl, rfl, rfl, rfl⟩)

end Skel

/-! ## Naturality of the steps that do not derive keys -/

section Nat

variable {S W N Tm M VK SK Sig Sec Ct T : Type} (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

/-- `ltCAt` reads and keeps the key-derivation state. -/
theorem ltCAt_nat (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId) :
    ltCAt A s p = (ltCAt A s.skel p).map fun q => (q.1, q.2.withRo s.ro) := by
  unfold ltCAt
  rcases h : s.ltC p with _ | l
  · have h' : s.skel.ltC p = none := h
    simp only [h', PMF.map_comp]
    rfl
  · have h' : s.skel.ltC p = some l := h
    simp only [h', PMF.pure_map]
    rfl

/-- `ltKAt` reads and keeps the key-derivation state. -/
theorem ltKAt_nat (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId) :
    ltKAt A s p = (ltKAt A s.skel p).map fun q => (q.1, q.2.withRo s.ro) := by
  unfold ltKAt
  rcases h : s.ltK p with _ | l
  · have h' : s.skel.ltK p = none := h
    simp only [h', PMF.map_comp]
    rfl
  · have h' : s.skel.ltK p = some l := h
    simp only [h', PMF.pure_map]
    rfl

/-- `ltCAt` at a skeleton with a key-derivation state. -/
theorem ltCAt_withRo (q : PRStT S W N Tm M VK SK Sec Unit) (r : T) (p : PartyId) :
    ltCAt A (q.withRo r) p = (ltCAt A q p).map fun z => (z.1, z.2.withRo r) :=
  ltCAt_nat A (q.withRo r) p

/-- `ltKAt` at a skeleton with a key-derivation state. -/
theorem ltKAt_withRo (q : PRStT S W N Tm M VK SK Sec Unit) (r : T) (p : PartyId) :
    ltKAt A (q.withRo r) p = (ltKAt A q p).map fun z => (z.1, z.2.withRo r) :=
  ltKAt_nat A (q.withRo r) p

/-- `asReqStep` reads and keeps the key-derivation state. -/
theorem asReqStep_nat [Fintype S] [Nonempty S] [Fintype N] [Nonempty N]
    (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (t : Tm) :
    asReqStep (Ct := Ct) A s x t =
      (asReqStep A s.skel x t).map fun q => (q.1, q.2.withRo s.ro) := by
  unfold asReqStep
  change _ = PMF.map _ (match s.st.recs x with
    | some r => if r.role = .initiator ∧ r.key.isNone ∧ (s.cli x).isNone then _ else _
    | none => _)
  rcases s.st.recs x with _ | r
  · simp only [PMF.pure_map]
    rfl
  · dsimp only
    split_ifs
    · simp only [ltCAt_nat A s, PMF.map_bind, PMF.bind_map, PMF.map_comp]
      rfl
    · simp only [PMF.pure_map]
      rfl

/-- `corruptK` reads and keeps the key-derivation state. -/
theorem corruptK_nat (s : PRStT S W N Tm M VK SK Sec T) (pid : PartyId) :
    corruptK (Ct := Ct) A s pid = (corruptK A s.skel pid).map fun q => (q.1, q.2.withRo s.ro) := by
  unfold corruptK
  change _ = PMF.map _ (if Pending s pid = true then _ else _)
  split_ifs
  · simp only [PMF.pure_map]
    rfl
  · simp only [ltCAt_nat A s, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def,
      ltKAt_withRo A]
    rfl

/-- `kdcCheck` reads and keeps the key-derivation state. -/
theorem kdcCheck_nat [DecidableEq Tm] [DecidableEq M] (filt : Bool)
    (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (r : Rec Sec)
    (t : Tm) (n1 n2 : N) (X : W) (σ : Sig) :
    kdcCheck A filt s x r t n1 n2 X σ =
      (kdcCheck A filt s.skel x r t n1 n2 X σ).map fun q => (q.1, q.2.withRo s.ro) := by
  simp only [kdcCheck, ltCAt_nat A s, PMF.map_comp]
  rfl

/-- The skeleton after `setKeyAK` (an unfolding lemma of `PRStT.skel`). -/
theorem skel_setKeyAK (s : PRStT S W N Tm M VK SK Sec T) (x : Inst) (a : Sec) (r : T) :
    (setKeyAK s x a r).skel = setKeyAK s.skel x a () :=
  rfl

/-- The skeleton after `signedK` (an unfolding lemma of `PRStT.skel`). -/
theorem skel_signedK (s : PRStT S W N Tm M VK SK Sec T) (p : PartyId) (m : M) :
    (signedK s p m).skel = signedK s.skel p m :=
  rfl

end Nat

/-! ## Couplings of the steps at two key derivations -/

section Couple

variable {S W N Tm M VK SK Sig Sec Ct T₁ T₂ : Type}

/-- Two images of one distribution of skeletons are coupled with equal outputs and skeletons. -/
theorem coupled_of_nat {α : Type} {p₁ : PMF (α × PRStT S W N Tm M VK SK Sec T₁)}
    {p₂ : PMF (α × PRStT S W N Tm M VK SK Sec T₂)} {q : PMF (α × PRStT S W N Tm M VK SK Sec Unit)}
    {r₁ : T₁} {r₂ : T₂} (h₁ : p₁ = q.map fun z => (z.1, z.2.withRo r₁))
    (h₂ : p₂ = q.map fun z => (z.1, z.2.withRo r₂)) :
    Coupled p₁ p₂ fun z z₂ => z.1 = z₂.1 ∧ z.2.skel = z₂.2.skel ∧ z.2.ro = r₁ ∧ z₂.2.ro = r₂ := by
  subst h₁ h₂
  exact coupled_withRo q r₁ r₂

/-- Every distribution is coupled with a distribution whose support satisfies `P`, for `P`. -/
theorem coupled_of_support {α β : Type} (p : PMF α) (q : PMF β) (P : β → Prop)
    (hq : ∀ b ∈ q.support, P b) : Coupled p q fun _ b => P b :=
  (coupled_indep p q).mono fun _ _ h => hq _ h.2

variable (ρ : T₁ → T₂ → Prop) (B : T₂ → T₂ → Prop)

/-- The relation after a step from a state with key-derivation state `r₂`: the key-derivation
state of the second step made a bad transition from `r₂`, or the outputs and the skeletons agree
and the key-derivation states are related. -/
def StepRel {α : Type} (r₂ : T₂) (z : α × PRStT S W N Tm M VK SK Sec T₁)
    (z₂ : α × PRStT S W N Tm M VK SK Sec T₂) : Prop :=
  B r₂ z₂.2.ro ∨ (z.1 = z₂.1 ∧ z.2.skel = z₂.2.skel ∧ ρ z.2.ro z₂.2.ro)

variable {W M Sec : Type} (κ₁ : KDFOp T₁ (KInp W M) Sec) (κ₂ : KDFOp T₂ (KInp W M) Sec)

/-- The key derivations of the sessions are coupled: from related states, the second makes a
bad transition or the keys agree and the states are related. -/
def DeriveCoupled : Prop :=
  ∀ t t₂ x i, ρ t t₂ → Coupled (κ₁.derive t x i) (κ₂.derive t₂ x i)
    fun p q => B t₂ q.2 ∨ (p.1 = q.1 ∧ ρ p.2 q.2)

/-- The queries of the adversary are coupled. -/
def QueryCoupled : Prop :=
  ∀ t t₂ i, ρ t t₂ → Coupled (κ₁.query t i) (κ₂.query t₂ i)
    fun p q => B t₂ q.2 ∨ (p.1 = q.1 ∧ ρ p.2 q.2)

/-- The starts of the sessions are coupled. -/
def StartCoupled : Prop :=
  ∀ t t₂ x, ρ t t₂ → Coupled (κ₁.start t x) (κ₂.start t₂ x) fun u u₂ => B t₂ u₂ ∨ ρ u u₂

end Couple

section CoupleSteps

variable {S W N Tm M VK SK Sig Sec Ct T₁ T₂ : Type} (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)
  {ρ : T₁ → T₂ → Prop} {B : T₂ → T₂ → Prop}
  {κ₁ : KDFOp T₁ (KInp W M) Sec} {κ₂ : KDFOp T₂ (KInp W M) Sec}

/-- **The answer of a KDC at two coupled key derivations.** -/
theorem kdcAnswer_coupled [Fintype S] [Nonempty S] [Fintype Sec] [Nonempty Sec]
    (hd : DeriveCoupled ρ B κ₁ κ₂) (s : PRStT S W N Tm M VK SK Sec T₁)
    (s₂ : PRStT S W N Tm M VK SK Sec T₂) (h : s.skel = s₂.skel) (hr : ρ s.ro s₂.ro) (x : Inst)
    (r : Rec Sec) (t : Tm) (n1 n2 : N) (X : W) (σ : Sig) :
    Coupled (kdcAnswer κ₁ A s x r t n1 n2 X σ) (kdcAnswer κ₂ A s₂ x r t n1 n2 X σ)
      (StepRel ρ B s₂.ro) := by
  unfold kdcAnswer
  have hc : ({ s with cache := Function.update s.cache x.2 ((r.peer, t) :: s.cache x.2) } :
      PRStT S W N Tm M VK SK Sec T₁).skel =
      ({ s₂ with cache := Function.update s₂.cache x.2 ((r.peer, t) :: s₂.cache x.2) } :
        PRStT S W N Tm M VK SK Sec T₂).skel :=
    congrArg (fun u : PRStT S W N Tm M VK SK Sec Unit =>
      ({ u with cache := Function.update u.cache x.2 ((r.peer, t) :: u.cache x.2) } :
        PRStT S W N Tm M VK SK Sec Unit)) h
  refine coupled_bind (coupled_of_nat (r₁ := s.ro) (r₂ := s₂.ro) (ltKAt_nat A _ x.2)
    (by rw [ltKAt_nat A _ x.2, ← hc])) fun l l₂ ⟨hl1, hl2, hl3, hl4⟩ => ?_
  refine coupled_bind (coupled_same _) fun y y' hy => ?_
  subst hy
  rw [← hl1]
  refine coupled_bind (coupled_same _) fun σk σk' hσ => ?_
  subst hσ
  refine coupled_bind (hd _ _ x _ (by rw [hl3, hl4]; exact hr)) fun rk rk₂ hrk => ?_
  rcases hrk with hb | ⟨h1, h2⟩
  · refine (coupled_of_support _ _ (fun z₂ => B s₂.ro z₂.2.ro) fun z hz => ?_).mono
      fun _ _ hz => Or.inl hz
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hz
    obtain ⟨a, -, ct, -, rfl⟩ := hz
    rw [← hl4]
    exact hb
  · rw [h1]
    refine coupled_bind (coupled_same _) fun a a' ha => ?_
    subst ha
    refine coupled_map _ _ ((coupled_same _).mono fun ct ct' hct => ?_)
    subst hct
    refine Or.inr ⟨rfl, ?_, h2⟩
    rw [skel_setKeyAK, skel_setKeyAK, skel_signedK, skel_signedK, hl2]

/-- **`kdcRecv` at two coupled key derivations.** -/
theorem kdcRecvK_coupled [Fintype S] [Nonempty S] [DecidableEq Tm] [DecidableEq M]
    [Fintype Sec] [Nonempty Sec] (hd : DeriveCoupled ρ B κ₁ κ₂) (filt : Bool)
    (s : PRStT S W N Tm M VK SK Sec T₁) (s₂ : PRStT S W N Tm M VK SK Sec T₂)
    (h : s.skel = s₂.skel) (hr : ρ s.ro s₂.ro) (x : Inst) (t : Tm) (n1 n2 : N) (X : W)
    (σ : Sig) :
    Coupled (kdcRecvK κ₁ A filt s x t n1 n2 X σ) (kdcRecvK κ₂ A filt s₂ x t n1 n2 X σ)
      (StepRel ρ B s₂.ro) := by
  have hst : s.st = s₂.st := congrArg PRStT.st h
  have hak : s.ak = s₂.ak := congrArg PRStT.ak h
  unfold kdcRecvK
  rw [hst, hak]
  rcases s₂.st.recs x with _ | r
  · exact coupled_pure (Or.inr ⟨rfl, h, hr⟩)
  · dsimp only
    split_ifs
    · refine coupled_bind (coupled_of_nat (r₁ := s.ro) (r₂ := s₂.ro)
        (kdcCheck_nat A filt s x r t n1 n2 X σ)
        (by rw [kdcCheck_nat A filt s₂, h])) fun c c₂ ⟨h1, h2, h3, h4⟩ => ?_
      refine coupled_bind (coupled_of_nat (r₁ := c.2.ro) (r₂ := c₂.2.ro) (ltKAt_nat A c.2 x.2)
        (by rw [ltKAt_nat A c₂.2, h2])) fun lk lk₂ ⟨k1, k2, k3, k4⟩ => ?_
      rw [h1]
      split_ifs
      · exact (kdcAnswer_coupled A hd lk.2 lk₂.2 k2 (by rw [k3, k4, h3, h4]; exact hr) x r t n1
          n2 X σ).mono fun _ _ hz => by rwa [k4, h4] at hz
      · exact coupled_pure (Or.inr ⟨rfl, k2, by rw [k3, k4, h3, h4]; exact hr⟩)
    · exact coupled_pure (Or.inr ⟨rfl, h, hr⟩)

/-- **`cliRecv` at two coupled key derivations.** -/
theorem cliRecvK_coupled [DecidableEq N] [DecidableEq M] (hd : DeriveCoupled ρ B κ₁ κ₂)
    (filt : Bool)
    (s : PRStT S W N Tm M VK SK Sec T₁) (s₂ : PRStT S W N Tm M VK SK Sec T₂)
    (h : s.skel = s₂.skel) (hr : ρ s.ro s₂.ro) (x : Inst) (Y : W) (σ : Sig) (ct : Ct) :
    Coupled (cliRecvK κ₁ A filt s x Y σ ct) (cliRecvK κ₂ A filt s₂ x Y σ ct)
      (StepRel ρ B s₂.ro) := by
  have hst : s.st = s₂.st := congrArg PRStT.st h
  have hcl : s.cli = s₂.cli := congrArg PRStT.cli h
  unfold cliRecvK
  rw [hst, hcl]
  rcases s₂.st.recs x with _ | r <;> rcases s₂.cli x with _ | ⟨xs, n1, n2, rq⟩
  · exact coupled_pure (Or.inr ⟨rfl, h, hr⟩)
  · exact coupled_pure (Or.inr ⟨rfl, h, hr⟩)
  · exact coupled_pure (Or.inr ⟨rfl, h, hr⟩)
  · dsimp only
    split_ifs
    · refine coupled_bind (coupled_of_nat (r₁ := s.ro) (r₂ := s₂.ro) (ltKAt_nat A s r.peer)
        (by rw [ltKAt_nat A s₂, h])) fun l l₂ ⟨h1, h2, h3, h4⟩ => ?_
      have hlst : l.2.st = l₂.2.st := congrArg PRStT.st h2
      have hlk : l.2.logK = l₂.2.logK := congrArg PRStT.logK h2
      rw [h1, hlst, hlk]
      split_ifs
      · refine coupled_map _ _ ((hd _ _ x _ (by rw [h3, h4]; exact hr)).mono
          fun rk rk₂ hrk => ?_)
        rcases hrk with hb | ⟨hk, hro⟩
        · refine Or.inl ?_
          rw [← h4]
          split
          · split_ifs <;> exact hb
          · exact hb
        · rw [hk]
          split
          · split_ifs
            · exact Or.inr ⟨rfl, by rw [skel_setKeyAK, skel_setKeyAK, h2], hro⟩
            · grind [= DeriveCoupled, = PRStT.skel, = StepRel]
          · grind [= DeriveCoupled, = PRStT.skel, = StepRel]
      · exact coupled_pure (Or.inr ⟨rfl, h2, by rw [h3, h4]; exact hr⟩)
    · exact coupled_pure (Or.inr ⟨rfl, h, hr⟩)

/-- **`corrupt` at two key derivations**: the step reads no key derivation. -/
theorem corruptK_coupled (s : PRStT S W N Tm M VK SK Sec T₁)
    (s₂ : PRStT S W N Tm M VK SK Sec T₂) (h : s.skel = s₂.skel) (hr : ρ s.ro s₂.ro)
    (pid : PartyId) :
    Coupled (corruptK (Ct := Ct) A s pid) (corruptK A s₂ pid) (StepRel ρ B s₂.ro) :=
  (coupled_of_nat (corruptK_nat A s pid) (by rw [corruptK_nat A s₂, h])).mono
    fun _ _ hz => Or.inr ⟨hz.1, hz.2.1, by rw [hz.2.2.1, hz.2.2.2]; exact hr⟩

/-- **A step of the adversary port at two coupled key derivations.** -/
theorem realAdvK_coupled [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N]
    [DecidableEq Tm] [DecidableEq M] [Fintype Sec] [Nonempty Sec] (hd : DeriveCoupled ρ B κ₁ κ₂)
    (hq : QueryCoupled ρ B κ₁ κ₂)
    (filt : Bool) (s : PRStT S W N Tm M VK SK Sec T₁) (s₂ : PRStT S W N Tm M VK SK Sec T₂)
    (h : s.skel = s₂.skel) (hr : ρ s.ro s₂.ro) (e : PEv W N Tm M Sig Ct) :
    Coupled (realAdvK κ₁ A filt s e) (realAdvK κ₂ A filt s₂ e) (StepRel ρ B s₂.ro) := by
  have hst : s.st = s₂.st := congrArg PRStT.st h
  rcases e with _ | _ | pid | pid | pid | ⟨sid, pid, t⟩ | ⟨sid, pid, t, n1, n2, X, σ⟩ |
    ⟨sid, pid, Y, σ, ct⟩ | i
  · exact coupled_pure (Or.inr ⟨rfl, h, hr⟩)
  · refine coupled_pure (Or.inr ⟨by simp only [hst], ?_, hr⟩)
    change ({ s.skel with st := (pollStep s.st).1 } : PRStT S W N Tm M VK SK Sec Unit) =
      { s₂.skel with st := (pollStep s₂.st).1 }
    rw [h, hst]
  · exact coupled_map _ _ ((coupled_of_nat (ltCAt_nat A s pid)
      (by rw [ltCAt_nat A s₂, h])).mono fun a b hz =>
        Or.inr ⟨by rw [hz.1], hz.2.1, by rw [hz.2.2.1, hz.2.2.2]; exact hr⟩)
  · exact coupled_map _ _ ((coupled_of_nat (ltKAt_nat A s pid)
      (by rw [ltKAt_nat A s₂, h])).mono fun a b hz =>
        Or.inr ⟨by rw [hz.1], hz.2.1, by rw [hz.2.2.1, hz.2.2.2]; exact hr⟩)
  · exact corruptK_coupled A s s₂ h hr pid
  · change Coupled (asReqStep A s (sid, pid) t) (asReqStep A s₂ (sid, pid) t) _
    exact (coupled_of_nat (asReqStep_nat A s (sid, pid) t)
      (by rw [asReqStep_nat A s₂, h])).mono
        fun _ _ hz => Or.inr ⟨hz.1, hz.2.1, by rw [hz.2.2.1, hz.2.2.2]; exact hr⟩
  · exact kdcRecvK_coupled A hd filt s s₂ h hr (sid, pid) t n1 n2 X σ
  · exact cliRecvK_coupled A hd filt s s₂ h hr (sid, pid) Y σ ct
  · refine coupled_map _ _ ((hq _ _ i hr).mono fun p q hpq => ?_)
    rcases hpq with hb | ⟨h1, h2⟩
    · exact Or.inl hb
    · exact Or.inr ⟨by rw [h1], h, h2⟩

/-- **A step of the honest port at two coupled key derivations.** -/
theorem realHonK_coupled (hs : StartCoupled ρ B κ₁ κ₂) (s : PRStT S W N Tm M VK SK Sec T₁)
    (s₂ : PRStT S W N Tm M VK SK Sec T₂) (h : s.skel = s₂.skel) (hr : ρ s.ro s₂.ro)
    (e : HEv) :
    Coupled (realHonK κ₁ s e) (realHonK κ₂ s₂ e) (StepRel ρ B s₂.ro) := by
  have hst : s.st = s₂.st := congrArg PRStT.st h
  rcases e with ⟨sid, pid, peer, role⟩ | ⟨sid, pid⟩
  · dsimp only [realHonK]
    rw [hst]
    split_ifs
    · refine coupled_map _ _ ((hs _ _ _ hr).mono fun u u₂ hu => ?_)
      rcases hu with hb | hu
      · exact Or.inl hb
      · refine Or.inr ⟨rfl, ?_, hu⟩
        change ({ s.skel with st := addSession s₂.st (sid, pid) peer role } :
          PRStT S W N Tm M VK SK Sec Unit) =
            { s₂.skel with st := addSession s₂.st (sid, pid) peer role }
        rw [h]
    · exact coupled_pure (Or.inr ⟨rfl, h, hr⟩)
  · exact coupled_pure (Or.inr ⟨by simp only [hst], h, hr⟩)

end CoupleSteps

/-! ## The slotted key derivation -/

section Slot

variable {W M Sec : Type} [DecidableEq W] [DecidableEq M] [Fintype Sec] [Nonempty Sec]

/-- The key-derivation state of a slot world: the table of the key derivation and the slots,
the reply keys of the KDC sessions with an uncorrupted peer at their inputs. -/
abbrev SlotT (W M Sec : Type) := List (KInp W M × Sec) × List (KInp W M × Sec)

/-- The key of a session at the input `i`: the slot at `i`, or the lazily sampled table. -/
noncomputable def slotDerive (t : SlotT W M Sec) (i : KInp W M) : PMF (Sec × SlotT W M Sec) :=
  match t.2.lookup i with
  | some k => PMF.pure (k, t)
  | none => (roAt t.1 i).map fun p => (p.1, p.2, t.2)

/-- A new slot at the input `i`: a uniform key, recorded outside the table. -/
noncomputable def slotDraw (t : SlotT W M Sec) (i : KInp W M) : PMF (Sec × SlotT W M Sec) :=
  (PMF.uniformFintype Sec).map fun k => (k, t.1, (i, k) :: t.2)

/-- The slot at the input `i`, or a new slot at `i` when there is none. -/
noncomputable def slotFind (t : SlotT W M Sec) (i : KInp W M) : PMF (Sec × SlotT W M Sec) :=
  match t.2.lookup i with
  | some k => PMF.pure (k, t)
  | none => slotDraw t i

/-- How a key derivation of a session uses the slots: `read` reads the slots and then the
table, `draw` records a new slot, `find` reads the slot at its input or records a new one. -/
inductive SlotMode
  /-- The slots, then the table. -/
  | read
  /-- A new slot. -/
  | draw
  /-- The slot at the input, or a new slot. -/
  | find
  deriving DecidableEq

/-- **The slotted key derivation**: in the mode `m`, the key derivation of a session reads the
slots and then the table (`read`), draws a new slot (`draw`), or reads the slot at its input and
draws one when there is none (`find`). The adversary's queries read the table only. -/
noncomputable def slotKDF (m : SlotMode) : KDFOp (SlotT W M Sec) (KInp W M) Sec where
  init := ([], [])
  start t _ := PMF.pure t
  derive t _ i := match m with
    | .read => slotDerive t i
    | .draw => slotDraw t i
    | .find => slotFind t i
  query t i := (roAt t.1 i).map fun p => (p.1, p.2, t.2)

/-- **The relation of a table with a slotted state**: the table is the slots followed by the
table of the slotted state, and no slot input is in that table. -/
def SlotRel (t : List (KInp W M × Sec)) (u : SlotT W M Sec) : Prop :=
  (∀ i, t.lookup i = (u.2 ++ u.1).lookup i) ∧ ∀ i, (u.2.lookup i).isSome → u.1.lookup i = none

/-- **The bad transition of a slotted state**: the table receives a slot input (`KeyHit`), or a
slot is recorded at an input that the slots or the table hold (a collision). -/
def SlotBadT (u u' : SlotT W M Sec) : Prop :=
  (∃ i k, u'.1 = (i, k) :: u.1 ∧ (u.2.lookup i).isSome) ∨
    ∃ i k, u'.2 = (i, k) :: u.2 ∧ ((u.2 ++ u.1).lookup i).isSome

/-- **The query at the `j`-th slot**: the table receives the input of the `j`-th slot, counted
from the first slot recorded. -/
def SlotHitJ (j : ℕ) (u u' : SlotT W M Sec) : Prop :=
  ∃ i k k', u'.1 = (i, k) :: u.1 ∧ u.2.reverse[j]? = some (i, k')

/-- **A collision of a slot**: a slot is recorded at an input that the slots or the table
hold. -/
def SlotColl (u u' : SlotT W M Sec) : Prop :=
  ∃ i k, u'.2 = (i, k) :: u.2 ∧ ((u.2 ++ u.1).lookup i).isSome

omit [Fintype Sec] [Nonempty Sec] in
/-- **The bad transition per slot index**: a bad transition is a query at the `j`-th slot for
some `j` below the number of slots, or a collision of a slot. -/
theorem slotBadT_imp {u u' : SlotT W M Sec} (h : SlotBadT u u') :
    (∃ j < u.2.length, SlotHitJ j u u') ∨ SlotColl u u' := by
  rcases h with ⟨i, k, h1, hs⟩ | hc
  · rw [List.lookup_isSome_iff] at hs
    obtain ⟨p, hp, hpi⟩ := hs
    have hpe : p = (i, p.2) := by
      rw [beq_iff_eq] at hpi
      rw [hpi]
    rw [hpe, ← List.mem_reverse, List.mem_iff_getElem?] at hp
    obtain ⟨j, hj⟩ := hp
    have hlt : j < u.2.length := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      simpa using this
    exact Or.inl ⟨j, hlt, i, k, p.2, h1, hj⟩
  · exact Or.inr hc

omit [Fintype Sec] [Nonempty Sec] in
/-- Outside the slots, the table agrees with the table of the slotted state. -/
theorem SlotRel.lookup_none {t : List (KInp W M × Sec)} {u : SlotT W M Sec} (hr : SlotRel t u)
    {i : KInp W M} (hs : u.2.lookup i = none) : t.lookup i = u.1.lookup i := by
  rw [hr.1 i, List.lookup_append, hs]
  rfl

omit [Fintype Sec] [Nonempty Sec] in
/-- At a slot, the table holds the slot key. -/
theorem SlotRel.lookup_some {t : List (KInp W M × Sec)} {u : SlotT W M Sec} (hr : SlotRel t u)
    {i : KInp W M} {k : Sec} (hs : u.2.lookup i = some k) : t.lookup i = some k := by
  rw [hr.1 i, List.lookup_append, hs]
  rfl

omit [Fintype Sec] [Nonempty Sec] in
/-- An entry of the table outside the slots keeps the relation. -/
theorem SlotRel.insert {t : List (KInp W M × Sec)} {u : SlotT W M Sec} (hr : SlotRel t u)
    {i : KInp W M} (hs : u.2.lookup i = none) (v : Sec) :
    SlotRel ((i, v) :: t) ((i, v) :: u.1, u.2) := by
  refine ⟨fun j => ?_, fun j hj => ?_⟩
  · simp only [List.lookup_cons, List.lookup_append]
    by_cases hji : j = i
    · subst hji
      simp [hs]
    · have hb : (j == i) = false := beq_false_of_ne hji
      simp only [hb]
      rw [hr.1 j, List.lookup_append]
  · have hji : j ≠ i := by
      rintro rfl
      simp [hs] at hj
    have hb : (j == i) = false := beq_false_of_ne hji
    simp only [List.lookup_cons, hb]
    exact hr.2 j hj

omit [Fintype Sec] [Nonempty Sec] in
/-- A slot at an input outside the table keeps the relation. -/
theorem SlotRel.slot {t : List (KInp W M × Sec)} {u : SlotT W M Sec} (hr : SlotRel t u)
    {i : KInp W M} (ht : t.lookup i = none) (v : Sec) :
    SlotRel ((i, v) :: t) (u.1, (i, v) :: u.2) := by
  have hu : (u.2 ++ u.1).lookup i = none := (hr.1 i).symm.trans ht
  rw [List.lookup_append, Option.or_eq_none_iff] at hu
  refine ⟨fun j => ?_, fun j hj => ?_⟩
  · simp only [List.lookup_cons, List.cons_append]
    by_cases hji : j = i
    · subst hji
      simp
    · have hb : (j == i) = false := beq_false_of_ne hji
      simp only [hb]
      exact hr.1 j
  · by_cases hji : j = i
    · subst hji
      exact hu.2
    · have hb : (j == i) = false := beq_false_of_ne hji
      simp only [List.lookup_cons, hb] at hj
      exact hr.2 j hj

/-- **The queries of the adversary at the slotted key derivation**: a query at a slot is bad,
any other query agrees with the table. -/
theorem slot_query_coupled (m : SlotMode) :
    QueryCoupled SlotRel SlotBadT (lazyKDF (D := KInp W M) (K := Sec)) (slotKDF m) := by
  intro t u i hr
  change Coupled (roAt t i) ((roAt u.1 i).map fun p => (p.1, p.2, u.2)) _
  rcases hs : u.2.lookup i with _ | k
  · have he : t.lookup i = u.1.lookup i := hr.lookup_none hs
    rcases hl : u.1.lookup i with _ | v
    · have ht : t.lookup i = none := he.trans hl
      simp only [roAt, ht, hl, PMF.map_comp]
      refine coupled_map _ _ ((coupled_same _).mono fun a b hab => ?_)
      subst hab
      exact Or.inr ⟨rfl, hr.insert hs a⟩
    · have ht : t.lookup i = some v := he.trans hl
      simp only [roAt, ht, hl, PMF.pure_map]
      exact coupled_pure (Or.inr ⟨rfl, hr⟩)
  · have hl : u.1.lookup i = none := hr.2 i (by simp [hs])
    refine (coupled_of_support _ _ (fun q => SlotBadT u q.2) fun q hq => ?_).mono
      fun _ _ h => Or.inl h
    simp only [roAt, hl, PMF.map_comp, PMF.mem_support_map_iff] at hq
    obtain ⟨v, -, rfl⟩ := hq
    exact Or.inl ⟨i, v, rfl, by simp [hs]⟩

/-- A new slot from related states: bad when the table holds its input; otherwise the keys
agree. -/
theorem slotDraw_coupled {t : List (KInp W M × Sec)} {u : SlotT W M Sec} (hr : SlotRel t u)
    (i : KInp W M) :
    Coupled (roAt t i) (slotDraw u i)
      fun p q => SlotBadT u q.2 ∨ (p.1 = q.1 ∧ SlotRel p.2 q.2) := by
  unfold slotDraw
  rcases ht : t.lookup i with _ | v
  · simp only [roAt, ht]
    refine coupled_map _ _ ((coupled_same _).mono fun a b hab => ?_)
    subst hab
    exact Or.inr ⟨rfl, hr.slot ht a⟩
  · refine (coupled_of_support _ _ (fun q => SlotBadT u q.2) fun q hq => ?_).mono
      fun _ _ h => Or.inl h
    simp only [PMF.mem_support_map_iff] at hq
    obtain ⟨k, -, rfl⟩ := hq
    exact Or.inr ⟨i, k, rfl, by rw [← hr.1 i, ht]; rfl⟩

/-- **The key derivations of the sessions at the slotted key derivation**: a new slot at an
input that the table holds is bad; otherwise the keys agree. -/
theorem slot_derive_coupled (m : SlotMode) :
    DeriveCoupled SlotRel SlotBadT (lazyKDF (D := KInp W M) (K := Sec)) (slotKDF m) := by
  intro t u x i hr
  change Coupled (roAt t i) (match m with
    | .read => slotDerive u i
    | .draw => slotDraw u i
    | .find => slotFind u i) _
  cases m
  · simp only [slotDerive]
    rcases hs : u.2.lookup i with _ | k
    · have he : t.lookup i = u.1.lookup i := hr.lookup_none hs
      rcases hl : u.1.lookup i with _ | v
      · have ht : t.lookup i = none := he.trans hl
        simp only [roAt, ht, hl, PMF.map_comp]
        refine coupled_map _ _ ((coupled_same _).mono fun a b hab => ?_)
        subst hab
        exact Or.inr ⟨rfl, hr.insert hs a⟩
      · have ht : t.lookup i = some v := he.trans hl
        simp only [roAt, ht, hl, PMF.pure_map]
        exact coupled_pure (Or.inr ⟨rfl, hr⟩)
    · have ht : t.lookup i = some k := hr.lookup_some hs
      simp only [roAt, ht]
      exact coupled_pure (Or.inr ⟨rfl, hr⟩)
  · exact slotDraw_coupled hr i
  · simp only [slotFind]
    rcases hs : u.2.lookup i with _ | k
    · exact slotDraw_coupled hr i
    · have ht : t.lookup i = some k := hr.lookup_some hs
      simp only [roAt, ht]
      exact coupled_pure (Or.inr ⟨rfl, hr⟩)

/-- The starts of the sessions at the slotted key derivation keep the relation. -/
theorem slot_start_coupled (m : SlotMode) :
    StartCoupled SlotRel SlotBadT (lazyKDF (D := KInp W M) (K := Sec)) (slotKDF m) :=
  fun _ _ _ hr => coupled_pure (Or.inr hr)

end Slot

/-! ## The slot world -/

section SlotWorld

variable {S W N Tm M VK SK Sig Sec Ct : Type} [Fintype S] [Nonempty S] [Fintype N]
  [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec]
  (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

/-- How an event of the adversary port uses the slots: `kdcRecv` at a KDC session whose peer is
uncorrupted draws a slot; `cliRecv` at a client session whose party and peer are uncorrupted
reads the slot at its input or draws one; every other event reads the slots and the table. -/
def slotMode {T : Type} (s : PRStT S W N Tm M VK SK Sec T) : PEv W N Tm M Sig Ct → SlotMode
  | .kdcRecv sid pid _ _ _ _ _ =>
    match s.st.recs (sid, pid) with
    | some r => if s.st.corrupt r.peer then .read else .draw
    | none => .read
  | .cliRecv sid pid _ _ _ =>
    match s.st.recs (sid, pid) with
    | some r => if s.st.corrupt pid || s.st.corrupt r.peer then .read else .find
    | none => .read
  | _ => .read

/-- **The slot world**: the filtered protocol whose KDC sessions with an uncorrupted peer draw
their reply keys as slots, and whose client sessions with an uncorrupted party and peer read or
draw theirs as slots, independent of the table that the adversary queries. -/
noncomputable def pkinitSlotGame :
    KeyedGame (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) where
  Key := Unit
  State := PRStT S W N Tm M VK SK Sec (SlotT W M Sec)
  keyDist := PMF.pure ()
  oracle _ s
    | .inl h => (realHonK (slotKDF .read) s h).map fun p => (.inl p.1, p.2)
    | .inr a => (realAdvK (slotKDF (slotMode s a)) A true s a).map fun p => (.inr p.1, p.2)
  init := pInitK (slotKDF .read)

open Classical in
/-- **The probability of the bad event in the slot world**: the oracle adversary `B` runs against
`pkinitSlotGame A`, and the flag records whether a step made the bad transition `SlotBadT`. -/
noncomputable def slotBadProb
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) : ℝ≥0∞ :=
  (OracleAdv.run (OracleAdv.flagWhen (fun s _ z => SlotBadT s.ro z.2.ro)
    ((pkinitSlotGame A).oracle ())) B ((pkinitSlotGame A).init, false)).toOuterMeasure
      {y | y.2.2 = true}

/-- The relation of the filtered and the slot world: equal skeletons and related key
derivations. -/
def FiltSlotRel (s : PRSt S W N Tm M VK SK Sec) (s₂ : PRStT S W N Tm M VK SK Sec (SlotT W M Sec)) :
    Prop :=
  s.skel = s₂.skel ∧ SlotRel s.ro s₂.ro

/-- **A step of the filtered and of the slot world from related states** is bad in the slot
world, or gives equal answers and related states. -/
theorem filt_slot_step_coupled (s : PRSt S W N Tm M VK SK Sec)
    (s₂ : PRStT S W N Tm M VK SK Sec (SlotT W M Sec)) (e : POEv W N Tm M Sig Ct)
    (h : FiltSlotRel s s₂) :
    Coupled ((pkinitFiltGameK lazyKDF A).oracle () s e) ((pkinitSlotGame A).oracle () s₂ e)
      fun z z₂ => SlotBadT s₂.ro z₂.2.ro ∨ (z.1 = z₂.1 ∧ FiltSlotRel z.2 z₂.2) := by
  rcases e with e | e
  · exact coupled_map _ _ ((realHonK_coupled (slot_start_coupled .read) s s₂ h.1 h.2 e).mono
      fun _ _ hz => hz.imp id fun hz => ⟨by rw [hz.1], hz.2⟩)
  · exact coupled_map _ _ ((realAdvK_coupled A (slot_derive_coupled _) (slot_query_coupled _)
      true s s₂ h.1 h.2 e).mono fun _ _ hz => hz.imp id fun hz => ⟨by rw [hz.1], hz.2⟩)

/-- The initial states of the filtered and of the slot world are related. -/
theorem filtSlotRel_init :
    FiltSlotRel (pInitK (lazyKDF (D := KInp W M) (K := Sec)) :
      PRSt S W N Tm M VK SK Sec) (pkinitSlotGame A).init :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- **The filtered and the slot world agree up to the bad event of the slot world.** -/
theorem advantage_filt_slot_le
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) :
    KeyedGame.advantage (pkinitFiltGameK lazyKDF A) (pkinitSlotGame A) B ≤ slotBadProb A B := by
  classical
  have h := absDiff_le_of_coupled ((pkinitFiltGameK lazyKDF A).oracle ())
    ((pkinitSlotGame A).oracle ()) (fun s _ z => SlotBadT s.ro z.2.ro) FiltSlotRel
    (fun s s₂ e hs => filt_slot_step_coupled A s s₂ e hs) B _ _ (filtSlotRel_init A)
  unfold KeyedGame.advantage slotBadProb
  rw [accept_eq_run _ B () rfl, accept_eq_run _ B () rfl]
  exact h

end SlotWorld

/-! ## Activations of a forwarding simulator over distributions -/

section Drive

variable {X₁ X₂ τ E O P EG OG : Type}

/-- The finish of a forwarding simulator: the stored output is cleared and the answer is
`f` of the stored output and the answer of the subroutine. -/
noncomputable def finFwd {X : Type} (f : Option P → OG → O) (s : X × Option P) (o : OG) :
    PMF ((X × Option P) × O) :=
  PMF.pure ((s.1, none), f s.2 o)

/-- An activation without resumption keeps the first component of the simulator state. -/
theorem driveP_finFwd_fst {X : Type} (step : τ → EG → PMF (τ × OG))
    (res : X × Option P → OG → PMF ((X × Option P) × (EG ⊕ O))) (f : Option P → OG → O)
    (s : X × Option P) (d : EG ⊕ O) (t : τ) :
    ∀ y ∈ (OracleGameUpToBad.driveP step res (finFwd f) 0 s d t).support, y.1.1 = s.1 := by
  intro y hy
  rcases d with g | o
  · simp only [OracleGameUpToBad.driveP, finFwd, PMF.support_bind, PMF.pure_map,
      PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
    obtain ⟨q, -, rfl⟩ := hy
    rfl
  · simp only [OracleGameUpToBad.driveP, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    rfl

/-- **Steps of two forwarding simulators over one subroutine**: coupled starts give coupled
steps, with the subroutine state carried along. -/
theorem withSubP_finFwd_coupled (step : τ → EG → PMF (τ × OG))
    (res₁ : X₁ × Option P → OG → PMF ((X₁ × Option P) × (EG ⊕ O)))
    (res₂ : X₂ × Option P → OG → PMF ((X₂ × Option P) × (EG ⊕ O))) (f : Option P → OG → O)
    (st₁ : X₁ × Option P → E → PMF ((X₁ × Option P) × (EG ⊕ O)))
    (st₂ : X₂ × Option P → E → PMF ((X₂ × Option P) × (EG ⊕ O)))
    (Rx : X₁ → X₂ → Prop) (bad : X₂ → Prop) (t₁ : (X₁ × Option P) × τ) (t₂ : (X₂ × Option P) × τ)
    (e : E)
    (hst : Coupled (st₁ t₁.1 e) (st₂ t₂.1 e)
      fun r r₂ => bad r₂.1.1 ∨ (r.2 = r₂.2 ∧ Rx r.1.1 r₂.1.1 ∧ r.1.2 = r₂.1.2))
    (ht : t₁.2 = t₂.2) :
    Coupled (OracleGameUpToBad.withSubP st₁ step res₁ (finFwd f) 0 t₁ e)
      (OracleGameUpToBad.withSubP st₂ step res₂ (finFwd f) 0 t₂ e)
      fun z z₂ => bad z₂.1.1.1 ∨
        (z.2 = z₂.2 ∧ Rx z.1.1.1 z₂.1.1.1 ∧ z.1.1.2 = z₂.1.1.2 ∧ z.1.2 = z₂.1.2) := by
  unfold OracleGameUpToBad.withSubP
  refine coupled_bind hst fun r r₂ hr => ?_
  rcases hr with hb | ⟨hd, hx, hp⟩
  · refine (coupled_of_support _ _ (fun z₂ => bad z₂.1.1.1) fun z hz => ?_).mono
      fun _ _ h => Or.inl h
    rw [PMF.mem_support_map_iff] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    change bad y.1.1
    rw [driveP_finFwd_fst step res₂ f r₂.1 r₂.2 t₂.2 y hy]
    exact hb
  · rw [hd, ht]
    rcases r₂.2 with g | o
    · simp only [OracleGameUpToBad.driveP, finFwd, PMF.pure_map, PMF.map_bind]
      refine coupled_bind (coupled_same _) fun q q' hq => ?_
      subst hq
      exact coupled_pure (Or.inr ⟨by rw [hp], hx, rfl, rfl⟩)
    · simp only [OracleGameUpToBad.driveP, PMF.pure_map]
      exact coupled_pure (Or.inr ⟨rfl, hx, hp, rfl⟩)

end Drive

/-! ## The simulated slot world -/

section SimSlot

variable {S W N Tm M VK SK Sig Sec Ct : Type} [Fintype S] [Nonempty S] [Fintype N]
  [Nonempty N] [DecidableEq N] [DecidableEq Tm] [DecidableEq M] [DecidableEq W]
  [Fintype Sec] [Nonempty Sec] [DecidableEq Sec]
  (A : PkinitAlg S W N Tm M VK SK Sig Sec Ct)

/-- The state of the simulator over a slotted copy. -/
abbrev SlotSimSt (S W N Tm M VK SK Sig Sec Ct : Type) :=
  PRStT S W N Tm M VK SK Sec (SlotT W M Sec) × Option (POut W N VK SK Sig Sec Ct)

/-- The delivery of the key of the session `x` completing on the slotted copy `rs` with the AK
`a`: `newKey` with `a` for an exposed session; otherwise `newKey` when the copy has no AK for the
peer session or has `a` there, and `newKeyUnlinked` otherwise. -/
def deliverS (rs : PRStT S W N Tm M VK SK Sec (SlotT W M Sec)) (x : Inst) (a : Sec)
    (o : POut W N VK SK Sig Sec Ct) :
    SlotSimSt S W N Tm M VK SK Sig Sec Ct × (FEv Sec ⊕ POut W N VK SK Sig Sec Ct) :=
  match rs.st.recs x with
  | some r =>
    if Exposed rs.st x r then ((rs, some o), .inl (.inr (.newKey x.1 x.2 a)))
    else ((rs, some o), .inl (.inr (if (rs.ak (x.1, r.peer)).all (· = a) then .newKey x.1 x.2 a
      else .newKeyUnlinked x.1 x.2 a)))
  | none => ((rs, none), .inr o)

/-- The answer of the simulator to a step of the slotted copy from `s` to `s'` at the session
`x`: `deliverS` when `x` completes, the output `o` otherwise. -/
def completeS (s s' : PRStT S W N Tm M VK SK Sec (SlotT W M Sec)) (x : Inst)
    (o : POut W N VK SK Sig Sec Ct) :
    SlotSimSt S W N Tm M VK SK Sig Sec Ct × (FEv Sec ⊕ POut W N VK SK Sig Sec Ct) :=
  match newAK s s' x with
  | some a => deliverS s' x a o
  | none => ((s', none), .inr o)

/-- **The simulator over a slotted copy**: `pkinitSimCore A` with the steps of the copy taken in
the slot world. -/
noncomputable def slotSimCore (s : SlotSimSt S W N Tm M VK SK Sig Sec Ct) :
    POEv W N Tm M Sig Ct →
      PMF (SlotSimSt S W N Tm M VK SK Sig Sec Ct × (FEv Sec ⊕ POut W N VK SK Sig Sec Ct))
  | .inl h => (realHonK (slotKDF .read) s.1 h).map fun p => ((p.2, none), .inl (.inl h))
  | .inr (.corrupt pid) =>
      if Pending s.1 pid then PMF.pure ((s.1, none), .inr .ack) else
        (corruptK A s.1 pid).map fun p => ((p.2, some p.1), .inl (.inr (.corrupt pid)))
  | .inr (.kdcRecv sid pid t n1 n2 X σ) =>
      (kdcRecvK (slotKDF (slotMode (Ct := Ct) s.1 (.kdcRecv sid pid t n1 n2 X σ))) A true s.1
        (sid, pid) t n1 n2 X σ).map fun p => completeS s.1 p.2 (sid, pid) p.1
  | .inr (.cliRecv sid pid Y σ ct) =>
      (cliRecvK (slotKDF (slotMode (Sig := Sig) s.1 (.cliRecv sid pid Y σ ct))) A true s.1
        (sid, pid) Y σ ct).map fun p => completeS s.1 p.2 (sid, pid) p.1
  | .inr e =>
      (realAdvK (slotKDF (slotMode s.1 e)) A true s.1 e).map fun p => ((p.2, none), .inr p.1)

/-- The step of `F_AKE (SPComp.sample Sec) true` as a distribution. -/
noncomputable def fStepP (t : St Sec) (g : FEv Sec) : PMF (St Sec × FOut Sec) :=
  (AKE.TLSSquare.F_AKEImp_pureNF (K := Sec) (fun _ => false) (unlinked := true) t g).pmf

/-- The resumption of a forwarding simulator. -/
noncomputable def resFwd {X : Type} (s : X × Option (POut W N VK SK Sig Sec Ct)) (o : FOut Sec) :
    PMF ((X × Option (POut W N VK SK Sig Sec Ct)) × (FEv Sec ⊕ POOut W N VK SK Sig Sec Ct)) :=
  PMF.pure ((s.1, none), .inr (fwdOut .ack s.2 o))

/-- The start of the PKINIT simulator as a distribution. -/
noncomputable def simStartP (s : PSimSt S W N Tm M VK SK Sig Sec Ct) (e : POEv W N Tm M Sig Ct) :
    PMF (PSimSt S W N Tm M VK SK Sig Sec Ct × PDec W N VK SK Sig Sec Ct) :=
  (pkinitSimCore A s e).map fun q => (q.1, liftPDec q.2)

/-- The start of the simulator over a slotted copy as a distribution. -/
noncomputable def slotSimStartP (s : SlotSimSt S W N Tm M VK SK Sig Sec Ct)
    (e : POEv W N Tm M Sig Ct) :
    PMF (SlotSimSt S W N Tm M VK SK Sig Sec Ct × PDec W N VK SK Sig Sec Ct) :=
  (slotSimCore A s e).map fun q => (q.1, liftPDec q.2)

/-- **The oracle of the simulated PKINIT game** as a step of the simulator over the
functionality, given by distributions. -/
theorem pkinitSimGame_oracle_eq (t : PSimSt S W N Tm M VK SK Sig Sec Ct × St Sec)
    (e : POEv W N Tm M Sig Ct) :
    (pkinitSimGame A).oracle () t e = (OracleGameUpToBad.withSubP (simStartP A) fStepP resFwd
      (finFwd (fwdOut .ack)) 0 t e).map Prod.swap := by
  have hstep := OracleGameUpToBad.withSub_step_eq_liftPMF (pkinitSimProt A)
    (F_AKE (SPComp.sample Sec) true) (simStartP A) fStepP resFwd (finFwd (fwdOut .ack))
    (fun s e => by
      change pkinitSimStart A s e = _
      unfold pkinitSimStart simStartP
      rw [map_liftPMF])
    (fun t g => (AKE.TLSSquare.F_AKEImp_pureNF (K := Sec) (fun _ => false) (unlinked := true)
      t g).eq_liftPMF)
    (fun _ _ => liftPMF_pure _) (fun _ _ => liftPMF_pure _) t e
  change (pkinitSimWorld_pureNF A t e).pmf.map Prod.swap = _
  rw [AKE.X3DHSquareHops.pmf_eq_of_eq_liftPMF (pkinitSimWorld_pureNF A t e) hstep]
  rfl

/-- **The simulated slot world**: the simulator over a slotted copy, running with
`F_AKE (SPComp.sample Sec) true`, as an oracle game. -/
noncomputable def pkinitSlotSimGame :
    KeyedGame (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) where
  Key := Unit
  State := SlotSimSt S W N Tm M VK SK Sig Sec Ct × St Sec
  keyDist := PMF.pure ()
  oracle _ t e := (OracleGameUpToBad.withSubP (slotSimStartP A) fStepP resFwd
    (finFwd (fwdOut .ack)) 0 t e).map Prod.swap
  init := ((pInitK (slotKDF .read), none), initSt)

open Classical in
/-- **The probability of the bad event in the simulated slot world**: the flag records whether
a step made the bad transition `SlotBadT` on the slotted copy. -/
noncomputable def slotSimBadProb
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) : ℝ≥0∞ :=
  (OracleAdv.run (OracleAdv.flagWhen (fun t _ z => SlotBadT t.1.1.ro z.2.1.1.ro)
    ((pkinitSlotSimGame A).oracle ())) B ((pkinitSlotSimGame A).init, false)).toOuterMeasure
      {y | y.2.2 = true}

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] in
/-- The answers of the simulator to related steps of the two copies agree. -/
theorem completeP_completeS (s s' : PRSt S W N Tm M VK SK Sec)
    (s₂ s₂' : PRStT S W N Tm M VK SK Sec (SlotT W M Sec)) (h : s.skel = s₂.skel)
    (h' : s'.skel = s₂'.skel) (x : Inst) (o : POut W N VK SK Sig Sec Ct) :
    (completeP s s' x o).2 = (completeS s₂ s₂' x o).2 ∧
      (completeP s s' x o).1.2 = (completeS s₂ s₂' x o).1.2 ∧
      (completeP s s' x o).1.1 = s' ∧ (completeS s₂ s₂' x o).1.1 = s₂' := by
  have hak : s.ak = s₂.ak := congrArg PRStT.ak h
  have hak' : s'.ak = s₂'.ak := congrArg PRStT.ak h'
  have hst' : s'.st = s₂'.st := congrArg PRStT.st h'
  unfold completeP completeS newAK deliverP deliverS
  rw [hak, hak', hst']
  split <;> split <;> (try split_ifs) <;> simp_all

omit [Fintype S] [Nonempty S] [Fintype N] [Nonempty N] [DecidableEq N] [DecidableEq Tm]
  [DecidableEq M] [DecidableEq W] [Fintype Sec] [Nonempty Sec] in
/-- The simulator over a slotted copy keeps the copy reached by the step. -/
theorem completeS_fst (s s' : PRStT S W N Tm M VK SK Sec (SlotT W M Sec)) (x : Inst)
    (o : POut W N VK SK Sig Sec Ct) : (completeS s s' x o).1.1 = s' := by
  unfold completeS deliverS
  split <;> (try split) <;> (try split_ifs) <;> rfl

/-- **The starts of the simulator over the two copies** from related copies are coupled: the
slotted copy makes a bad transition, or the decisions agree, the copies are related and the
stored outputs agree. -/
theorem simCore_coupled (s : PSimSt S W N Tm M VK SK Sig Sec Ct)
    (s₂ : SlotSimSt S W N Tm M VK SK Sig Sec Ct) (h : s.1.skel = s₂.1.skel)
    (hr : SlotRel s.1.ro s₂.1.ro) (e : POEv W N Tm M Sig Ct) :
    Coupled (pkinitSimCore A s e) (slotSimCore A s₂ e) fun q q₂ => SlotBadT s₂.1.ro q₂.1.1.ro ∨
      (q.2 = q₂.2 ∧ q.1.1.skel = q₂.1.1.skel ∧ SlotRel q.1.1.ro q₂.1.1.ro ∧ q.1.2 = q₂.1.2) := by
  have hst : s.1.st = s₂.1.st := congrArg PRStT.st h
  have hadv : ∀ E : PEv W N Tm M Sig Ct,
      Coupled ((realAdvK lazyKDF A true s.1 E).map fun p => ((p.2, none), .inr p.1))
        ((realAdvK (slotKDF (slotMode s₂.1 E)) A true s₂.1 E).map fun p =>
          (((p.2, none) : SlotSimSt S W N Tm M VK SK Sig Sec Ct),
            (.inr p.1 : FEv Sec ⊕ POut W N VK SK Sig Sec Ct)))
        fun q q₂ => SlotBadT s₂.1.ro q₂.1.1.ro ∨
          (q.2 = q₂.2 ∧ q.1.1.skel = q₂.1.1.skel ∧ SlotRel q.1.1.ro q₂.1.1.ro ∧
            q.1.2 = q₂.1.2) := fun E =>
    coupled_map _ _ ((realAdvK_coupled A (slot_derive_coupled _) (slot_query_coupled _) true s.1
      s₂.1 h hr E).mono fun _ _ hz => hz.imp id fun hz => ⟨by rw [hz.1], hz.2.1, hz.2.2, rfl⟩)
  have hfin : ∀ (z : POut W N VK SK Sig Sec Ct × PRSt S W N Tm M VK SK Sec)
      (z₂ : POut W N VK SK Sig Sec Ct × PRStT S W N Tm M VK SK Sec (SlotT W M Sec)) (x : Inst),
      StepRel SlotRel SlotBadT s₂.1.ro z z₂ →
        SlotBadT s₂.1.ro (completeS s₂.1 z₂.2 x z₂.1).1.1.ro ∨
          ((completeP s.1 z.2 x z.1).2 = (completeS s₂.1 z₂.2 x z₂.1).2 ∧
            (completeP s.1 z.2 x z.1).1.1.skel = (completeS s₂.1 z₂.2 x z₂.1).1.1.skel ∧
            SlotRel (completeP s.1 z.2 x z.1).1.1.ro (completeS s₂.1 z₂.2 x z₂.1).1.1.ro ∧
            (completeP s.1 z.2 x z.1).1.2 = (completeS s₂.1 z₂.2 x z₂.1).1.2) := by
    intro z z₂ x hz
    rcases hz with hb | ⟨h1, h2, h3⟩
    · exact Or.inl (by rw [completeS_fst]; exact hb)
    · have hc := completeP_completeS s.1 z.2 s₂.1 z₂.2 h h2 x z₂.1
      rw [h1]
      exact Or.inr ⟨hc.1, by rw [hc.2.2.1, hc.2.2.2]; exact h2,
        by rw [hc.2.2.1, hc.2.2.2]; exact h3, hc.2.1⟩
  rcases e with e | (_ | _ | pid | pid | pid | ⟨sid, pid, t⟩ | ⟨sid, pid, t, n1, n2, X, σ⟩ |
    ⟨sid, pid, Y, σ, ct⟩ | i)
  · exact coupled_map _ _ ((realHonK_coupled (slot_start_coupled .read) s.1 s₂.1 h hr e).mono
      fun _ _ hz => hz.imp id fun hz => ⟨rfl, hz.2.1, hz.2.2, rfl⟩)
  · exact hadv _
  · exact hadv _
  · exact hadv _
  · exact hadv _
  · have hP : Pending s.1 pid = Pending s₂.1 pid := by
      unfold Pending
      rw [hst]
    change Coupled (if Pending s.1 pid = true then _ else _)
      (if Pending s₂.1 pid = true then _ else _) _
    rw [hP]
    split_ifs
    · exact coupled_pure (Or.inr ⟨rfl, h, hr, rfl⟩)
    · exact coupled_map _ _ ((corruptK_coupled A s.1 s₂.1 h hr pid).mono fun _ _ hz =>
        hz.imp id fun hz => ⟨rfl, hz.2.1, hz.2.2, by rw [hz.1]⟩)
  · exact hadv _
  · exact coupled_map _ _ ((kdcRecvK_coupled A (slot_derive_coupled _) true s.1 s₂.1 h hr
      (sid, pid) t n1 n2 X σ).mono fun z z₂ hz => hfin z z₂ (sid, pid) hz)
  · exact coupled_map _ _ ((cliRecvK_coupled A (slot_derive_coupled _) true s.1 s₂.1 h hr
      (sid, pid) Y σ ct).mono fun z z₂ hz => hfin z z₂ (sid, pid) hz)
  · exact hadv _

/-- The relation of the simulated and the simulated slot world: related copies, equal stored
outputs and equal states of the functionality. -/
def SimSlotRel (t : PSimSt S W N Tm M VK SK Sig Sec Ct × St Sec)
    (t₂ : SlotSimSt S W N Tm M VK SK Sig Sec Ct × St Sec) : Prop :=
  t.1.1.skel = t₂.1.1.skel ∧ SlotRel t.1.1.ro t₂.1.1.ro ∧ t.1.2 = t₂.1.2 ∧ t.2 = t₂.2

/-- **A step of the simulated and of the simulated slot world from related states** is bad on
the slotted copy, or gives equal answers and related states. -/
theorem sim_slotSim_step_coupled (t : PSimSt S W N Tm M VK SK Sig Sec Ct × St Sec)
    (t₂ : SlotSimSt S W N Tm M VK SK Sig Sec Ct × St Sec) (e : POEv W N Tm M Sig Ct)
    (hI : SimSlotRel t t₂) :
    Coupled ((pkinitSimGame A).oracle () t e) ((pkinitSlotSimGame A).oracle () t₂ e)
      fun z z₂ => SlotBadT t₂.1.1.ro z₂.2.1.1.ro ∨ (z.1 = z₂.1 ∧ SimSlotRel z.2 z₂.2) := by
  rw [pkinitSimGame_oracle_eq]
  have hst : Coupled (simStartP A t.1 e) (slotSimStartP A t₂.1 e) fun r r₂ =>
      SlotBadT t₂.1.1.ro r₂.1.1.ro ∨
        (r.2 = r₂.2 ∧ (r.1.1.skel = r₂.1.1.skel ∧ SlotRel r.1.1.ro r₂.1.1.ro) ∧
          r.1.2 = r₂.1.2) :=
    coupled_map _ _ ((simCore_coupled A t.1 t₂.1 hI.1 hI.2.1 e).mono fun _ _ hz =>
      hz.imp id fun hz => ⟨by rw [hz.1], ⟨hz.2.1, hz.2.2.1⟩, hz.2.2.2⟩)
  exact coupled_map _ _ ((withSubP_finFwd_coupled fStepP resFwd resFwd (fwdOut .ack)
    (simStartP A) (slotSimStartP A) (fun c c₂ => c.skel = c₂.skel ∧ SlotRel c.ro c₂.ro)
    (fun c₂ => SlotBadT t₂.1.1.ro c₂.ro) t t₂ e hst hI.2.2.2).mono fun _ _ hz =>
      hz.imp id fun hz => ⟨hz.1, hz.2.1.1, hz.2.1.2, hz.2.2.1, hz.2.2.2⟩)

/-- The initial states of the simulated and of the simulated slot world are related. -/
theorem simSlotRel_init : SimSlotRel (pkinitSimGame A).init (pkinitSlotSimGame A).init :=
  ⟨rfl, ⟨fun _ => rfl, fun _ _ => rfl⟩, rfl, rfl⟩

/-- **The simulated and the simulated slot world agree up to the bad event of the simulated slot
world.** -/
theorem advantage_sim_slotSim_le
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) :
    KeyedGame.advantage (pkinitSimGame A) (pkinitSlotSimGame A) B ≤ slotSimBadProb A B := by
  classical
  have h := absDiff_le_of_coupled ((pkinitSimGame A).oracle ())
    ((pkinitSlotSimGame A).oracle ()) (fun t _ z => SlotBadT t.1.1.ro z.2.1.1.ro) SimSlotRel
    (fun t t₂ e hs => sim_slotSim_step_coupled A t t₂ e hs) B _ _ (simSlotRel_init A)
  unfold KeyedGame.advantage slotSimBadProb
  rw [accept_eq_run _ B () rfl, accept_eq_run _ B () rfl]
  exact h

/-- **The filtered and the simulated PKINIT game agree up to the bad events of the slot worlds
and the advantage between the slot worlds.** For every oracle adversary `B`, the advantage
between the filtered game `pkinitFiltGameK lazyKDF A` and the simulated game `pkinitSimGame A`
is at most the probability of `SlotBadT` in the slot world `pkinitSlotGame A`, plus the advantage
of `B` between the slot world and the simulated slot world `pkinitSlotSimGame A`, plus the
probability of `SlotBadT` in the simulated slot world. -/
theorem pkinit_filt_advantage_le_badGame
    (B : OracleAdv (POEv W N Tm M Sig Ct) (POOut W N VK SK Sig Sec Ct) Bool) :
    KeyedGame.advantage (pkinitFiltGameK lazyKDF A) (pkinitSimGame A) B ≤
      slotBadProb A B + KeyedGame.advantage (pkinitSlotGame A) (pkinitSlotSimGame A) B +
        slotSimBadProb A B := by
  have h₁ := advantage_filt_slot_le A B
  have h₃ := advantage_sim_slotSim_le A B
  unfold KeyedGame.advantage at h₁ h₃ ⊢
  rw [absDiff_comm] at h₃
  calc _ ≤ _ := absDiff_triangle _ ((pkinitSlotGame A).accept B) _
    _ ≤ _ := add_le_add_right (absDiff_triangle _ ((pkinitSlotSimGame A).accept B) _) _
    _ ≤ _ := by rw [add_assoc]; gcongr

end SimSlot

end CatCrypt.Crypto.PKINIT
