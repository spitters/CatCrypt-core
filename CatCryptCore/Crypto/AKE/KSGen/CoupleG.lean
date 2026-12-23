/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.KSGen.KeyTab
public import CatCryptCore.Crypto.AKE.KSGen.Rel

/-!
# Generic key-schedule square: the per-step coupling at the events that complete no session

`CoupleStepG` (`KSGen/Worlds.lean`) is the per-step coupling obligation of the vertical remainder:
the filtered protocol over the split copy `gksSplit I ns` against the simulated world `simOrcG`,
flagged by a bad event. This file splits it by events and proves the cases that are generic.

* `couples_pure_left`: a point mass is coupled with every distribution whose support is related
  to the point.
* `CoupleAtG`, `coupleStepG_of_cases`, `coupleAtG_of`: the obligation at one event; the
  obligation from the cases of a predicate of events; the flagged coupling from the unflagged one
  (`coupleStep_of` of TLS).
* `KRelG`: **the relation of the vertical remainder** at any protocol: the copy of the simulator
  holds the key `k` and no stored output, the protocol state on the left and the copy are related
  by an instance relation `SEq` (TLS: `StEq`, equal up to the stored key values and statuses), the
  two game states by `GRel` (TLS: `TRT`), and the copy and the functionality satisfy an invariant
  `Inv` (TLS: `World` with the key table).
* `coupleAt_quiet`: **every adversary event at which the simulator delivers no key** (the events
  with `deliverAt = none`; TLS: `hello`, `srvRecv`, `kdf`, `corrupt`, `impersonate`, `poll`,
  `idle`) satisfies the obligation, from a coupling of the two runs of the activation program
  for equal outputs and related states, and the preservation of `Inv` by the forwarded step or the
  call the instance asks for.
* `coupleAt_hon`: the same for an honest event whose answer the copy gives as the functionality
  does (TLS: `newSession`; `getKey` answers the key and is paired by early sampling in the
  instance).
* `QuietOb`, `HonOb`, `coupleStepG_of_obligations`, `gap_le_of_obligations`: **the vertical
  remainder from the obligations of an instance**: `QuietOb` at the events that deliver no key,
  `HonOb` or the coupling at the honest events, and the coupling at the events that may deliver a
  key (the named obligation) give `CoupleStepG` and the bound of the distance by the flag.
* `simNextG`, `simWorldG_eq_bind_kf`, `ostOverG_split_early`, `couples_step_of_kfG`, `coreK`,
  `simCoreG_eq_map`, `runCopy_early`, `simCoreGW`, `couples_step_of_copyG`: **the two pairings of
  the completing events** (`couples_step_of_kf`, `couples_step_of_copy` of TLS) at any protocol: for
  an encoding `pOf` of the session key as table values whose uniform image is the joint draw of
  the key names, the obligation at an event reduces to couplings at each fixed session key `w`,
  with the key of the functionality (a session completed at new handles) or the table values of the
  copy (an exposed session) equal to `w`.
* `WorldG`, `run_flagWhen_invG`, `linkG_react`: the joint invariant `Inv ∧ LinkG` along a flagged
  run, and the preservation of `LinkG` by a call of the functionality that completes no session
  (`linkG_fStepF`) as used for `Inv`.

The events at which the simulator may deliver a key (`deliverAt e = some x`) are the instance's
obligation (`CoupleAtG` at those events), as in TLS (`cliRecv`, `srvFin`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.KSGen

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.KeySchedule
open CatCrypt.XDijkstra (Couples Couples_pure Couples_bind Couples_same Couples_mono_rel)

section PureLeft

/-- **A point mass is coupled with every distribution** whose support is related to the point. -/
theorem couples_pure_left {X Y : Type} (a : X) (ν : PMF Y) (S : X → Y → Prop)
    (h : ∀ y ∈ ν.support, S a y) : Couples (PMF.pure a) ν S := by
  have h1 := couples_support
    (couples_of_forall_snd (PMF.pure a) ν (fun _ _ => True) (fun _ _ _ => trivial))
  refine Couples_mono_rel (fun x y hxy => ?_) h1
  obtain ⟨-, hx, hy⟩ := hxy
  rw [PMF.mem_support_pure_iff] at hx
  subst hx
  exact h y hy

end PureLeft

/-! ## The obligation by events -/

section ByEvent

variable {S₁ S₂ E O : Type}

/-- **The per-step coupling obligation at one event** `e`. -/
def CoupleAtG (Rel : S₁ → S₂ → Prop) (O₁ : S₁ → E → PMF (O × S₁))
    (O₂ : S₂ → E → PMF (O × S₂)) (bad : S₂ → E → O × S₂ → Prop)
    [∀ s d x, Decidable (bad s d x)] (e : E) : Prop :=
  ∀ s₁ s₂, Rel s₁ s₂ → Couples (O₁ s₁ e) (OracleAdv.flagWhen bad O₂ (s₂, false) e)
    (fun x y => y.2.2 = true ∨ (x.1 = y.1 ∧ y.2.2 = false ∧ Rel x.2 y.2.1))

/-- **The obligation from the cases of a predicate of events**: the obligation at the events of
`Q` and at the other events give `CoupleStepG`. -/
theorem coupleStepG_of_cases (Rel : S₁ → S₂ → Prop) (O₁ : S₁ → E → PMF (O × S₁))
    (O₂ : S₂ → E → PMF (O × S₂)) (bad : S₂ → E → O × S₂ → Prop)
    [∀ s d x, Decidable (bad s d x)] (Q : E → Prop)
    (hq : ∀ e, ¬ Q e → CoupleAtG Rel O₁ O₂ bad e) (hc : ∀ e, Q e → CoupleAtG Rel O₁ O₂ bad e) :
    CoupleStepG Rel O₁ O₂ bad := by
  intro s₁ s₂ e h
  by_cases hQ : Q e
  · exact hc e hQ s₁ s₂ h
  · exact hq e hQ s₁ s₂ h

/-- **The flagged coupling from the unflagged one**: a coupling of the two steps for a bad
transition or equal answers and related states is a coupling for `CoupleAtG`. -/
theorem coupleAtG_of (Rel : S₁ → S₂ → Prop) (O₁ : S₁ → E → PMF (O × S₁))
    (O₂ : S₂ → E → PMF (O × S₂)) (bad : S₂ → E → O × S₂ → Prop)
    [∀ s d x, Decidable (bad s d x)] (e : E)
    (h : ∀ s₁ s₂, Rel s₁ s₂ → Couples (O₁ s₁ e) (O₂ s₂ e)
      (fun x z => bad s₂ e z ∨ (x.1 = z.1 ∧ Rel x.2 z.2))) :
    CoupleAtG Rel O₁ O₂ bad e := by
  intro s₁ s₂ hR
  unfold OracleAdv.flagWhen
  refine couples_map_right (h s₁ s₂ hR) _ _ fun x z hxz => ?_
  by_cases hb : bad s₂ e z
  · left
    simp [hb]
  · rcases hxz with hc | ⟨he, hR'⟩
    · exact absurd hc hb
    · right
      exact ⟨he, by simp [hb], hR'⟩

/-- A coupling for equal answers and related states (no bad transition) is a coupling for
`CoupleAtG`, for every bad event. -/
theorem coupleAtG_of_eq (Rel : S₁ → S₂ → Prop) (O₁ : S₁ → E → PMF (O × S₁))
    (O₂ : S₂ → E → PMF (O × S₂)) (bad : S₂ → E → O × S₂ → Prop)
    [∀ s d x, Decidable (bad s d x)] (e : E)
    (h : ∀ s₁ s₂, Rel s₁ s₂ → Couples (O₁ s₁ e) (O₂ s₂ e) (fun x z => x.1 = z.1 ∧ Rel x.2 z.2)) :
    CoupleAtG Rel O₁ O₂ bad e :=
  coupleAtG_of Rel O₁ O₂ bad e fun s₁ s₂ hR =>
    Couples_mono_rel (fun _ _ h => Or.inr h) (h s₁ s₂ hR)

end ByEvent

/-! ## The relation and the events that complete no session -/

section Quiet

variable {N L SH SQ SA W A Hs Sec T VK SK Sig σ Ea Oa K D : Type} [DecidableEq N] [DecidableEq L]
  [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec] [Fintype N]
  [DecidableEq D]
  (I : KDInst N L SH SQ SA W A Hs Sec) (ns : List N)
  (P : GProt N L SH SQ SA W A Hs Sec T VK SK Sig σ (HEv ⊕ Ea) (HOut K ⊕ Oa))
  (Al : GAlg T VK SK Sig Sec) (Hk : SimHooks σ Ea Oa K D)

/-- **The relation of the vertical remainder**: the copy of the simulator holds the key `k` and no
stored output; the protocol states are related by `SEq`, the states of the two games by `GRel`;
the copy and the functionality satisfy `Inv`. -/
structure KRelG (k : (gksSplit I ns).Key) (SEq : σ → σ → Prop)
    (GRel : (gksSplit I ns).State → (gksSplit I ns).State → Prop) (Inv : σ → St K → Prop)
    (x : σ × (gksSplit I ns).State) (y : SimSt I ns (σ := σ) (Oa := Oa) × St K) : Prop where
  key : y.1.2.1.1 = some k
  out : y.1.2.2 = none
  seq : SEq x.1 y.1.1
  game : GRel x.2 y.1.2.1.2
  inv : Inv y.1.1 y.2

variable [Fintype K] [Nonempty K] (imp : Rec K → Bool)

/-- The run of the activation program of `e` from the protocol state `s` against the copy at the
key `k` from the game state `g`. -/
noncomputable abbrev runAct (k : (gksSplit I ns).Key) (s : σ) (e : HEv ⊕ Ea)
    (g : (gksSplit I ns).State) :
    PMF ((σ × (HOut K ⊕ Oa)) × (gksSplit I ns).State) :=
  OracleAdv.run ((gksSplit I ns).oracle k) ((P.step true s e).toAdv Al) g

/-- **The events at which the simulator delivers no key satisfy the per-step obligation.** For
an adversary event `a` with `deliverAt a = none`, from a coupling of the runs of the activation
program from `SEq`-related states over `GRel`-related game states for equal outputs and related
results, with adversary outputs on the right, and the preservation of `Inv` by the forwarded step
(no call) or by the call that the instance asks for (whose adjusted copy is again `SEq`-related to
the left), the two steps are coupled for `CoupleAtG` with the relation `KRelG`, at every bad
event. -/
theorem coupleAt_quiet (k : (gksSplit I ns).Key) (SEq : σ → σ → Prop)
    (GRel : (gksSplit I ns).State → (gksSplit I ns).State → Prop) (Inv : σ → St K → Prop)
    (bad : SimSt I ns (σ := σ) (Oa := Oa) × St K → HEv ⊕ Ea →
      (HOut K ⊕ Oa) × (SimSt I ns (σ := σ) (Oa := Oa) × St K) → Prop)
    [∀ s d x, Decidable (bad s d x)] (a : Ea) (hdel : Hk.deliverAt a = none)
    (hrun : ∀ s s' g g', SEq s s' → GRel g g' →
      Couples (runAct I ns P Al k s (.inr a) g) (runAct I ns P Al k s' (.inr a) g')
        (fun x y => x.1.2 = y.1.2 ∧ SEq x.1.1 y.1.1 ∧ GRel x.2 y.2))
    (hadv : ∀ s' g', ∀ x ∈ (runAct I ns P Al k s' (.inr a) g').support, ∃ o, x.1.2 = .inr o)
    (hinv : ∀ s₀ t g', Inv s₀ t → ∀ x ∈ (runAct I ns P Al k s₀ (.inr a) g').support,
      ∀ s, SEq s x.1.1 →
        (Hk.react s₀ x.1.1 a = none → Inv x.1.1 t) ∧
        ∀ c, Hk.react s₀ x.1.1 a = some c →
          SEq s c.2 ∧ ∀ kf, Inv c.2 (fStepF imp t (.inr c.1) kf).1) :
    CoupleAtG (KRelG I ns k SEq GRel Inv) (ostOverG P Al (gksSplit I ns) true k)
      (simOrcG I ns P Al Hk imp) bad (.inr a) := by
  refine coupleAtG_of_eq _ _ _ bad _ fun x y hR => ?_
  obtain ⟨s, g⟩ := x
  obtain ⟨⟨s', ⟨ko, g'⟩, oo⟩, t⟩ := y
  obtain ⟨hk, ho, hs, hg, hI⟩ := hR
  simp only at hk ho hs hg hI
  subst hk ho
  unfold ostOverG simOrcG simWorldG simCoreG
  simp only [runCopy, hdel]
  refine couples_map_right (Q := fun x z => x.1 = z.2 ∧ KRelG I ns k SEq GRel Inv x.2 z.1) ?_
    Prod.swap _ fun _ _ h => h
  rw [← PMF.bind_pure_comp, PMF.map_comp, PMF.bind_map]
  refine Couples_bind (couples_support (hrun s s' g g' hs hg)) fun x1 x2 hx => ?_
  obtain ⟨⟨he, hse, hge⟩, -, hx2⟩ := hx
  obtain ⟨o, hoo⟩ := hadv s' g' x2 hx2
  have hI2 := hinv s' t g' hI x2 hx2 x1.1.1 hse
  refine couples_pure_left _ _ _ fun z hz => ?_
  simp only [Function.comp_apply] at hz ⊢
  rcases hc : Hk.react s' x2.1.1 a with _ | c
  · rw [hc] at hz
    simp only [PMF.mem_support_pure_iff] at hz
    subst hz
    refine ⟨?_, ⟨rfl, rfl, hse, hge, hI2.1 hc⟩⟩
    rw [he, hoo]
    rfl
  · rw [hc] at hz
    simp only [PMF.support_map, Set.mem_image] at hz
    obtain ⟨kf, -, rfl⟩ := hz
    obtain ⟨h1, h2⟩ := hI2.2 c hc
    refine ⟨?_, ⟨rfl, rfl, h1, hge, h2 kf⟩⟩
    rw [he, hoo]
    rfl

/-- **An honest event whose answer the copy gives as the functionality does satisfies the
per-step obligation** (TLS: `newSession`). From the coupling of the two runs, answers of the copy
equal to the answer of the functionality, and the preservation of `Inv` by the step of the copy and
the step of the functionality. -/
theorem coupleAt_hon (k : (gksSplit I ns).Key) (SEq : σ → σ → Prop)
    (GRel : (gksSplit I ns).State → (gksSplit I ns).State → Prop) (Inv : σ → St K → Prop)
    (bad : SimSt I ns (σ := σ) (Oa := Oa) × St K → HEv ⊕ Ea →
      (HOut K ⊕ Oa) × (SimSt I ns (σ := σ) (Oa := Oa) × St K) → Prop)
    [∀ s d x, Decidable (bad s d x)] (h : HEv)
    (hrun : ∀ s s' g g', SEq s s' → GRel g g' →
      Couples (runAct I ns P Al k s (.inl h) g) (runAct I ns P Al k s' (.inl h) g')
        (fun x y => x.1.2 = y.1.2 ∧ SEq x.1.1 y.1.1 ∧ GRel x.2 y.2))
    (hans : ∀ s₀ t g', Inv s₀ t → ∀ x ∈ (runAct I ns P Al k s₀ (.inl h) g').support,
      x.1.2 = .inl (honStep t h).2 ∧ Inv x.1.1 (honStep t h).1) :
    CoupleAtG (KRelG I ns k SEq GRel Inv) (ostOverG P Al (gksSplit I ns) true k)
      (simOrcG I ns P Al Hk imp) bad (.inl h) := by
  refine coupleAtG_of_eq _ _ _ bad _ fun x y hR => ?_
  obtain ⟨s, g⟩ := x
  obtain ⟨⟨s', ⟨ko, g'⟩, oo⟩, t⟩ := y
  obtain ⟨hk, ho, hs, hg, hI⟩ := hR
  simp only at hk ho hs hg hI
  subst hk ho
  unfold ostOverG simOrcG simWorldG simCoreG
  simp only [runCopy]
  refine couples_map_right (Q := fun x z => x.1 = z.2 ∧ KRelG I ns k SEq GRel Inv x.2 z.1) ?_
    Prod.swap _ fun _ _ h => h
  rw [← PMF.bind_pure_comp, PMF.map_comp, PMF.bind_map]
  refine Couples_bind (couples_support (hrun s s' g g' hs hg)) fun x1 x2 hx => ?_
  obtain ⟨⟨he, hse, hge⟩, -, hx2⟩ := hx
  obtain ⟨h1, h2⟩ := hans s' t g' hI x2 hx2
  refine couples_pure_left _ _ _ fun z hz => ?_
  simp only [Function.comp_apply, PMF.support_map, Set.mem_image] at hz
  obtain ⟨kf, -, rfl⟩ := hz
  refine ⟨?_, ⟨rfl, rfl, hse, hge, ?_⟩⟩
  · show x1.1.2 = _
    rw [he, h1]
    rfl
  · exact h2

/-- **The obligation of an instance at an adversary event that delivers no key**: the premises of
`coupleAt_quiet`. -/
structure QuietOb (k : (gksSplit I ns).Key) (SEq : σ → σ → Prop)
    (GRel : (gksSplit I ns).State → (gksSplit I ns).State → Prop) (Inv : σ → St K → Prop)
    (a : Ea) : Prop where
  run : ∀ s s' g g', SEq s s' → GRel g g' →
    Couples (runAct I ns P Al k s (.inr a) g) (runAct I ns P Al k s' (.inr a) g')
      (fun x y => x.1.2 = y.1.2 ∧ SEq x.1.1 y.1.1 ∧ GRel x.2 y.2)
  adv : ∀ s' g', ∀ x ∈ (runAct I ns P Al k s' (.inr a) g').support, ∃ o, x.1.2 = .inr o
  inv : ∀ s₀ t g', Inv s₀ t → ∀ x ∈ (runAct I ns P Al k s₀ (.inr a) g').support,
    ∀ s, SEq s x.1.1 →
      (Hk.react s₀ x.1.1 a = none → Inv x.1.1 t) ∧
      ∀ c, Hk.react s₀ x.1.1 a = some c →
        SEq s c.2 ∧ ∀ kf, Inv c.2 (fStepF imp t (.inr c.1) kf).1

/-- **The obligation of an instance at an honest event answered as the functionality answers**:
the premises of `coupleAt_hon`. -/
structure HonOb (k : (gksSplit I ns).Key) (SEq : σ → σ → Prop)
    (GRel : (gksSplit I ns).State → (gksSplit I ns).State → Prop) (Inv : σ → St K → Prop)
    (h : HEv) : Prop where
  run : ∀ s s' g g', SEq s s' → GRel g g' →
    Couples (runAct I ns P Al k s (.inl h) g) (runAct I ns P Al k s' (.inl h) g')
      (fun x y => x.1.2 = y.1.2 ∧ SEq x.1.1 y.1.1 ∧ GRel x.2 y.2)
  ans : ∀ s₀ t g', Inv s₀ t → ∀ x ∈ (runAct I ns P Al k s₀ (.inl h) g').support,
    x.1.2 = .inl (honStep t h).2 ∧ Inv x.1.1 (honStep t h).1

/-- **The per-step coupling from the obligations of an instance**: every adversary event that
delivers no key meets `QuietOb`; every honest event meets `HonOb` or the coupling directly (the
`getKey` of TLS, by early sampling); at every adversary event that may deliver a key the coupling
is given (the named obligation of the completing events). -/
theorem coupleStepG_of_obligations (k : (gksSplit I ns).Key) (SEq : σ → σ → Prop)
    (GRel : (gksSplit I ns).State → (gksSplit I ns).State → Prop) (Inv : σ → St K → Prop)
    (bad : SimSt I ns (σ := σ) (Oa := Oa) × St K → HEv ⊕ Ea →
      (HOut K ⊕ Oa) × (SimSt I ns (σ := σ) (Oa := Oa) × St K) → Prop)
    [∀ s d x, Decidable (bad s d x)]
    (hq : ∀ a, Hk.deliverAt a = none → QuietOb I ns P Al Hk imp k SEq GRel Inv a)
    (hh : ∀ h, HonOb I ns P Al k SEq GRel Inv h ∨
      CoupleAtG (KRelG I ns k SEq GRel Inv) (ostOverG P Al (gksSplit I ns) true k)
        (simOrcG I ns P Al Hk imp) bad (.inl h))
    (hd : ∀ a x, Hk.deliverAt a = some x →
      CoupleAtG (KRelG I ns k SEq GRel Inv) (ostOverG P Al (gksSplit I ns) true k)
        (simOrcG I ns P Al Hk imp) bad (.inr a)) :
    CoupleStepG (KRelG I ns k SEq GRel Inv) (ostOverG P Al (gksSplit I ns) true k)
      (simOrcG I ns P Al Hk imp) bad := by
  intro s₁ s₂ e hR
  rcases e with h | a
  · rcases hh h with hO | hC
    · exact coupleAt_hon I ns P Al Hk imp k SEq GRel Inv bad h hO.run hO.ans s₁ s₂ hR
    · exact hC s₁ s₂ hR
  · rcases hx : Hk.deliverAt a with _ | x
    · have hO := hq a hx
      exact coupleAt_quiet I ns P Al Hk imp k SEq GRel Inv bad a hx hO.run hO.adv hO.inv s₁ s₂ hR
    · exact hd a x hx s₁ s₂ hR

/-- **The vertical remainder of the generic square from the obligations of an instance**: for an
adversary `B` of the joint ports, from related initial states, the output probabilities of `B`
against the protocol over the split copy and against the flagged simulated world differ by at most
any bound `ε` of the probability of the flag. -/
theorem gap_le_of_obligations {α : Type} (k : (gksSplit I ns).Key) (SEq : σ → σ → Prop)
    (GRel : (gksSplit I ns).State → (gksSplit I ns).State → Prop) (Inv : σ → St K → Prop)
    (bad : SimSt I ns (σ := σ) (Oa := Oa) × St K → HEv ⊕ Ea →
      (HOut K ⊕ Oa) × (SimSt I ns (σ := σ) (Oa := Oa) × St K) → Prop)
    [∀ s d x, Decidable (bad s d x)]
    (hq : ∀ a, Hk.deliverAt a = none → QuietOb I ns P Al Hk imp k SEq GRel Inv a)
    (hh : ∀ h, HonOb I ns P Al k SEq GRel Inv h ∨
      CoupleAtG (KRelG I ns k SEq GRel Inv) (ostOverG P Al (gksSplit I ns) true k)
        (simOrcG I ns P Al Hk imp) bad (.inl h))
    (hd : ∀ a x, Hk.deliverAt a = some x →
      CoupleAtG (KRelG I ns k SEq GRel Inv) (ostOverG P Al (gksSplit I ns) true k)
        (simOrcG I ns P Al Hk imp) bad (.inr a))
    (B : OracleAdv (HEv ⊕ Ea) (HOut K ⊕ Oa) α) (s₁ : σ × (gksSplit I ns).State)
    (s₂ : SimSt I ns (σ := σ) (Oa := Oa) × St K) (h0 : KRelG I ns k SEq GRel Inv s₁ s₂)
    (Ev : Set α) (ε : ENNReal)
    (hflag : (OracleAdv.run (OracleAdv.flagWhen bad (simOrcG I ns P Al Hk imp)) B
      (s₂, false)).toOuterMeasure {y | y.2.2 = true} ≤ ε) :
    absDiff ((OracleAdv.run (ostOverG P Al (gksSplit I ns) true k) B s₁).toOuterMeasure
        {x | x.1 ∈ Ev})
      ((OracleAdv.run (OracleAdv.flagWhen bad (simOrcG I ns P Al Hk imp)) B
        (s₂, false)).toOuterMeasure {x | x.1 ∈ Ev}) ≤ ε :=
  gap_le_of_coupleStep _ _ _ bad
    (coupleStepG_of_obligations I ns P Al Hk imp k SEq GRel Inv bad hq hh hd) B s₁ s₂ h0 Ev ε
    hflag

end Quiet

/-! ## The completing events: the key of the functionality paired with the table values -/

section Pairing

variable {N L SH SQ SA W A Hs Sec T VK SK Sig σ Ea Oa K D : Type} [DecidableEq N] [DecidableEq L]
  [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec] [Fintype N]
  [DecidableEq D]
  (I : KDInst N L SH SQ SA W A Hs Sec) (ns : List N)
  (P : GProt N L SH SQ SA W A Hs Sec T VK SK Sig σ (HEv ⊕ Ea) (HOut K ⊕ Oa))
  (Al : GAlg T VK SK Sig Sec) (Hk : SimHooks σ Ea Oa K D) [Fintype K] [Nonempty K]
  (imp : Rec K → Bool)

/-- The step of the simulated world after the start of the simulator, at the fresh key `kf` of
the functionality. -/
noncomputable def simNextG (kf : K) (t : SimSt I ns (σ := σ) (Oa := Oa) × St K)
    (r : SimSt I ns (σ := σ) (Oa := Oa) × ((HEv ⊕ AEv K) ⊕ Oa)) :
    (SimSt I ns (σ := σ) (Oa := Oa) × St K) × (HOut K ⊕ Oa) :=
  match r.2 with
  | .inl g => (((r.1.1, r.1.2.1, none), (fStepF imp t.2 g kf).1),
      fwdOutG Hk.ack r.1.2.2 (fStepF imp t.2 g kf).2)
  | .inr o => ((r.1, t.2), .inr o)

/-- **The key of the functionality drawn first** (`simWorldP_eq_bind_kf` of TLS): a step of the
simulated world is the average over a uniform fresh key of the start of the simulator followed by
the step at that key. -/
theorem simWorldG_eq_bind_kf (t : SimSt I ns (σ := σ) (Oa := Oa) × St K) (e : HEv ⊕ Ea) :
    simWorldG I ns P Al Hk imp t e = (PMF.uniformFintype K).bind fun kf =>
      (simCoreG I ns P Al Hk t.1 e).map (simNextG I ns Hk imp kf t) := by
  unfold simWorldG
  calc _ = (simCoreG I ns P Al Hk t.1 e).bind (fun r => (PMF.uniformFintype K).bind
          fun kf => PMF.pure (simNextG I ns Hk imp kf t r)) := by
        refine congrArg (fun f => (simCoreG I ns P Al Hk t.1 e).bind f) (funext fun r => ?_)
        rcases hr : r.2 with g | o
        · simp only [simNextG, hr]
          rw [← PMF.bind_pure_comp]
          rfl
        · simp only [simNextG, hr, PMF.bind_const]
    _ = _ := by
        rw [PMF.bind_comm]
        rfl

/-- **The table values of the key names drawn first** in a step of the protocol over the split
copy, for an encoding `pOf` of the session key as table values whose uniform image is the joint
draw of the key names (`ostOver_ksCopy_early` of TLS): from `run_split_early`. -/
theorem ostOverG_split_early (hnd : ns.Nodup) (hder : ∀ m ∈ ns, I.G.derived m = true)
    (pOf : K → N → Option Sec)
    (hK : (PMF.uniformFintype K).map pOf = patchDist I.u (fun _ => none) ns)
    (st : σ × (gksSplit I ns).State) (e : HEv ⊕ Ea)
    (hP : ∀ m ∈ ns, UsesOnce (nuL m) false ((P.step true st.1 e).toAdv Al)) :
    ostOverG P Al (gksSplit I ns) true () st e = (PMF.uniformFintype K).bind fun w =>
      (OracleAdv.run (ovTop I ns (pOf w)) ((P.step true st.1 e).toAdv Al) st.2).map
        fun x => (x.1.2, (x.1.1, x.2)) := by
  unfold ostOverG
  rw [run_split_early I ns hnd hder _ hP st.2, ← hK, PMF.bind_map, PMF.map_bind]
  rfl

/-- **The pairing of the table values with the key of the functionality, at one step**
(`couples_step_of_kf` of TLS): couplings, for every session key `w`, of the protocol step with the
table values `pOf w` and the simulated step with the fresh key `w` give a coupling of the two
steps. This is the form of the obligation at an event that completes a session at new handles. -/
theorem couples_step_of_kfG (hnd : ns.Nodup) (hder : ∀ m ∈ ns, I.G.derived m = true)
    (pOf : K → N → Option Sec)
    (hK : (PMF.uniformFintype K).map pOf = patchDist I.u (fun _ => none) ns)
    (st : σ × (gksSplit I ns).State) (y : SimSt I ns (σ := σ) (Oa := Oa) × St K) (e : HEv ⊕ Ea)
    (hP : ∀ m ∈ ns, UsesOnce (nuL m) false ((P.step true st.1 e).toAdv Al))
    (S : (HOut K ⊕ Oa) × (σ × (gksSplit I ns).State) →
      (HOut K ⊕ Oa) × (SimSt I ns (σ := σ) (Oa := Oa) × St K) → Prop)
    (h : ∀ w : K,
      Couples ((OracleAdv.run (ovTop I ns (pOf w)) ((P.step true st.1 e).toAdv Al) st.2).map
          fun x => (x.1.2, (x.1.1, x.2)))
        (((simCoreG I ns P Al Hk y.1 e).map (simNextG I ns Hk imp w y)).map Prod.swap) S) :
    Couples (ostOverG P Al (gksSplit I ns) true () st e) (simOrcG I ns P Al Hk imp y e) S := by
  rw [ostOverG_split_early I ns P Al hnd hder pOf hK st e hP, simOrcG, simWorldG_eq_bind_kf,
    PMF.map_bind]
  refine Couples_bind (Couples_same _) fun w w' hw => ?_
  obtain rfl : w = w' := hw
  exact h w

/-- The start of the simulator after the run of the activation program on the copy, as a function
of the result of the run. -/
noncomputable def coreK (s : SimSt I ns (σ := σ) (Oa := Oa)) :
    (HEv ⊕ Ea) → (σ × (HOut K ⊕ Oa)) × CopySt I ns →
      SimSt I ns (σ := σ) (Oa := Oa) × ((HEv ⊕ AEv K) ⊕ Oa)
  | .inl h => fun p => ((p.1.1, p.2, none), .inl (.inl h))
  | .inr e => fun p =>
      match Hk.deliverAt e with
      | some x =>
        (((deliverG Hk.st Hk.done s.1 p.1.1 x (advOut Hk.ack p.1.2)).1.1, p.2,
          (deliverG Hk.st Hk.done s.1 p.1.1 x (advOut Hk.ack p.1.2)).1.2),
          (deliverG Hk.st Hk.done s.1 p.1.1 x (advOut Hk.ack p.1.2)).2)
      | none =>
        match Hk.react s.1 p.1.1 e with
        | some c => ((c.2, p.2, some (advOut Hk.ack p.1.2)), .inl (.inr c.1))
        | none => ((p.1.1, p.2, none), .inr (advOut Hk.ack p.1.2))

/-- The start of the simulator is the image of the run on the copy. -/
theorem simCoreG_eq_map (s : SimSt I ns (σ := σ) (Oa := Oa)) (e : HEv ⊕ Ea) :
    simCoreG I ns P Al Hk s e =
      (runCopy I ns s.2.1 ((P.step true s.1 e).toAdv Al)).map (coreK I ns Hk s e) := by
  cases e <;> rfl

/-- **The table values of the copy drawn first**: the run on the copy holding its key is the
average over a session key `w` of its run with the table values `pOf w`. -/
theorem runCopy_early (hnd : ns.Nodup) (hder : ∀ m ∈ ns, I.G.derived m = true)
    (pOf : K → N → Option Sec)
    (hK : (PMF.uniformFintype K).map pOf = patchDist I.u (fun _ => none) ns) {β : Type}
    (g : CopySt I ns) (hg : g.1 = some ())
    (Pr : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) β)
    (hP : ∀ m ∈ ns, UsesOnce (nuL m) false Pr) :
    runCopy I ns g Pr = (PMF.uniformFintype K).bind fun w =>
      (OracleAdv.run (ovTop I ns (pOf w)) Pr g.2).map
        fun x => ((x.1, ((some () : Option (gksSplit I ns).Key), x.2)) : β × CopySt I ns) := by
  obtain ⟨k, g'⟩ := g
  simp only at hg
  subst hg
  simp only [runCopy]
  rw [run_split_early I ns hnd hder _ hP g', ← hK, PMF.bind_map, PMF.map_bind]
  rfl

/-- The start of the simulator with the table values of its copy fixed to `pOf w`. -/
noncomputable def simCoreGW (pOf : K → N → Option Sec) (w : K)
    (s : SimSt I ns (σ := σ) (Oa := Oa)) (e : HEv ⊕ Ea) :
    PMF (SimSt I ns (σ := σ) (Oa := Oa) × ((HEv ⊕ AEv K) ⊕ Oa)) :=
  (OracleAdv.run (ovTop I ns (pOf w)) ((P.step true s.1 e).toAdv Al) s.2.1.2).map
    fun x => coreK I ns Hk s e ((x.1, ((some () : Option (gksSplit I ns).Key), x.2)) :
      (σ × (HOut K ⊕ Oa)) × CopySt I ns)

/-- **The pairing of the table values of the left run with those of the copy, at one step**
(`couples_step_of_copy` of TLS): couplings, for every session key `w`, of the protocol step with
the table values `pOf w` and the simulated step whose copy has the table values `pOf w` give a
coupling of the two steps. This is the form of the obligation at an event that completes an
exposed session, which receives the table value of the copy. -/
theorem couples_step_of_copyG (hnd : ns.Nodup) (hder : ∀ m ∈ ns, I.G.derived m = true)
    (pOf : K → N → Option Sec)
    (hK : (PMF.uniformFintype K).map pOf = patchDist I.u (fun _ => none) ns)
    (st : σ × (gksSplit I ns).State) (y : SimSt I ns (σ := σ) (Oa := Oa) × St K) (e : HEv ⊕ Ea)
    (hy : y.1.2.1.1 = some ())
    (hP : ∀ m ∈ ns, UsesOnce (nuL m) false ((P.step true st.1 e).toAdv Al))
    (hP' : ∀ m ∈ ns, UsesOnce (nuL m) false ((P.step true y.1.1 e).toAdv Al))
    (S : (HOut K ⊕ Oa) × (σ × (gksSplit I ns).State) →
      (HOut K ⊕ Oa) × (SimSt I ns (σ := σ) (Oa := Oa) × St K) → Prop)
    (h : ∀ w : K,
      Couples ((OracleAdv.run (ovTop I ns (pOf w)) ((P.step true st.1 e).toAdv Al) st.2).map
          fun x => (x.1.2, (x.1.1, x.2)))
        (((PMF.uniformFintype K).bind fun kf =>
          (simCoreGW I ns P Al Hk pOf w y.1 e).map (simNextG I ns Hk imp kf y)).map Prod.swap) S) :
    Couples (ostOverG P Al (gksSplit I ns) true () st e) (simOrcG I ns P Al Hk imp y e) S := by
  have hc : simCoreG I ns P Al Hk y.1 e =
      (PMF.uniformFintype K).bind fun w => simCoreGW I ns P Al Hk pOf w y.1 e := by
    rw [simCoreG_eq_map, runCopy_early I ns hnd hder pOf hK _ hy _ hP', PMF.map_bind]
    simp only [PMF.map_comp]
    rfl
  rw [ostOverG_split_early I ns P Al hnd hder pOf hK st e hP, simOrcG, simWorldG_eq_bind_kf, hc]
  simp only [PMF.map_bind, PMF.bind_map]
  rw [PMF.bind_comm (PMF.uniformFintype K) (PMF.uniformFintype K)]
  refine Couples_bind (Couples_same _) fun w w' hw => ?_
  obtain rfl : w = w' := hw
  simpa only [PMF.map_bind, PMF.bind_map] using h w

end Pairing

/-! ## The joint invariant -/

section World

/-- **A flagged run keeps an invariant while the flag is unset.** If every transition that the
flag does not record keeps `W'`, then `W'` holds at the end of every run of `flagWhen bad O` that
ends with the flag unset (`run_flagWhen_inv` of TLS). -/
theorem run_flagWhen_invG {σ D R β : Type} (O : σ → D → PMF (R × σ))
    (bad : σ → D → R × σ → Prop) [∀ s d x, Decidable (bad s d x)] (W' : σ → Prop)
    (hstep : ∀ s d, W' s → ∀ x ∈ (O s d).support, ¬ bad s d x → W' x.2)
    (B : OracleAdv D R β) (s : σ) (hs : W' s) :
    ∀ z ∈ (OracleAdv.run (OracleAdv.flagWhen bad O) B (s, false)).support,
      z.2.2 = false → W' z.2.1 := by
  have h := OracleAdv.run_support_inv (OracleAdv.flagWhen bad O)
    (fun st => st.2 = false → W' st.1)
    (fun st d x hst hx hx2 => by
      simp only [OracleAdv.flagWhen, PMF.support_map, Set.mem_image] at hx
      obtain ⟨x₀, h₀, rfl⟩ := hx
      by_cases hb : st.2 = true
      · simp [hb] at hx2
      · have hb' : st.2 = false := by simpa using hb
        simp only [hb', Bool.false_or, decide_eq_false_iff_not] at hx2
        exact hstep st.1 d (hst hb') x₀ h₀ hx2) B (s, false) (fun _ => hs)
  exact fun z hz => h z hz

variable {σ Ea Oa K D : Type} [DecidableEq D]

/-- **The joint invariant of the copy and the functionality**: an instance invariant of the copy
state with the functionality state and the link of the functionality to the record state and the
completion data of the copy. -/
def WorldG (Inv : σ → St K → Prop) (imp : Rec K → Bool) (Hk : SimHooks σ Ea Oa K D) (s : σ)
    (t : St K) : Prop :=
  Inv s t ∧ LinkG imp (Hk.st s) (Hk.done s) t

/-- **A call of the functionality that completes no session keeps the link** when the copy after
the call makes the matching step and keeps its completion data (the use of `linkG_fStepF` for the
calls that `react` asks for). -/
theorem linkG_react {imp : Rec K → Bool} (himp : ImpPR imp) (Hk : SimHooks σ Ea Oa K D)
    {s₀ s₁ : σ} {t : St K} (hL : LinkG imp (Hk.st s₀) (Hk.done s₀) t) (g : HEv ⊕ AEv K)
    (hm : CopyMatch imp (Hk.st s₀) (Hk.st s₁) g) (hd : Hk.done s₁ = Hk.done s₀) (kf : K) :
    LinkG imp (Hk.st s₁) (Hk.done s₁) (fStepF imp t g kf).1 := by
  rw [hd]
  exact linkG_fStepF himp hL g hm kf

/-- **A forwarded step of the copy that changes no record keeps the link.** -/
theorem linkG_forward {imp : Rec K → Bool} (Hk : SimHooks σ Ea Oa K D) {s₀ s₁ : σ} {t : St K}
    (hL : LinkG imp (Hk.st s₀) (Hk.done s₀) t) (hr : (Hk.st s₁).recs = (Hk.st s₀).recs)
    (hc : (Hk.st s₁).corrupt = (Hk.st s₀).corrupt) (hn : (Hk.st s₁).notices = (Hk.st s₀).notices)
    (hd : Hk.done s₁ = Hk.done s₀) : LinkG imp (Hk.st s₁) (Hk.done s₁) t := by
  rw [hd]
  exact hL.frame hr hc hn

end World

end CatCrypt.Crypto.AKE.KSGen
