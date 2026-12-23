/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.KSGen.CoupleG

/-!
# The vertical relation with the keys of the functionality

`KRelG` (`CoupleG.lean`) relates the protocol over the split copy (left) to the simulated world
(right) by `SEq` between the left protocol state and the simulator's copy, `GRel` between the game
states and `Inv` between the copy and the functionality. It has no component that relates the
left protocol state to the functionality. The TLS relation `KRel` (`TLSSquareKSCouple`) has one,
`key : ∀ x, keyOf σ.1.st x = keyOf y.2 x`: the keys that the left world delivers are the keys of
the functionality. Without it the answer of `getKey` (the left key) cannot be compared with the
answer of the functionality (its key), and `SEq` cannot be equality: at a completion the left
session gets the key paired with the functionality's fresh key (`couples_step_of_kfG`), the
simulator's copy its own table value.

`KRelX` is `KRelG` with that component. The obligations of the honest events are restated so that
the left answer is compared with the functionality's answer (`HonObX`), which covers `getKey`;
the quiet events add the preservation of the keys (`QuietObX`).

## Main definitions

* `KeyEq`, `KRelX`, `HonObX`, `QuietObX`.

## Main results

* `coupleAtX_hon`, `coupleAtX_quiet` — the per-event couplings for `KRelX`.
* `coupleStepX_of_obligations`, `gap_le_of_obligationsX` — the assembly of the vertical remainder
  for `KRelX`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.KSGen

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.KeySchedule
open CatCrypt.XDijkstra (Couples Couples_pure Couples_bind Couples_same Couples_mono_rel)

section X

variable {N L SH SQ SA W A Hs Sec T VK SK Sig σ Ea Oa K D : Type} [DecidableEq N] [DecidableEq L]
  [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec] [Fintype N]
  [DecidableEq D]
  (I : KDInst N L SH SQ SA W A Hs Sec) (ns : List N)
  (P : GProt N L SH SQ SA W A Hs Sec T VK SK Sig σ (HEv ⊕ Ea) (HOut K ⊕ Oa))
  (Al : GAlg T VK SK Sig Sec) (Hk : SimHooks σ Ea Oa K D)

/-- The keys of the records of a protocol state are those of a functionality state. -/
def KeyEq (s : σ) (t : St K) : Prop := ∀ x, keyOf (Hk.st s) x = keyOf t x

/-- **The vertical relation with the keys of the functionality**: `KRelG`, and the keys of the
left protocol state are those of the functionality. -/
structure KRelX (k : (gksSplit I ns).Key) (SEq : σ → σ → Prop)
    (GRel : (gksSplit I ns).State → (gksSplit I ns).State → Prop) (Inv : σ → St K → Prop)
    (x : σ × (gksSplit I ns).State) (y : SimSt I ns (σ := σ) (Oa := Oa) × St K) : Prop where
  base : KRelG I ns k SEq GRel Inv x y
  key : KeyEq Hk x.1 y.2

variable [Fintype K] [Nonempty K] (imp : Rec K → Bool)

/-- **The obligation at an honest event for `KRelX`**: the runs from `SEq`-related states are
coupled; the left run answers as the functionality does and keeps the keys equal to those of the
functionality after its step; the run of the copy keeps `Inv`. -/
structure HonObX (k : (gksSplit I ns).Key) (SEq : σ → σ → Prop)
    (GRel : (gksSplit I ns).State → (gksSplit I ns).State → Prop) (Inv : σ → St K → Prop)
    (h : HEv) : Prop where
  run : ∀ s s' g g', SEq s s' → GRel g g' →
    Couples (runAct I ns P Al k s (.inl h) g) (runAct I ns P Al k s' (.inl h) g')
      (fun x y => SEq x.1.1 y.1.1 ∧ GRel x.2 y.2)
  ansL : ∀ s g t, KeyEq Hk s t → ∀ x ∈ (runAct I ns P Al k s (.inl h) g).support,
    x.1.2 = .inl (honStep t h).2 ∧ KeyEq Hk x.1.1 (honStep t h).1
  inv : ∀ s₀ t g', Inv s₀ t → ∀ x ∈ (runAct I ns P Al k s₀ (.inl h) g').support,
    Inv x.1.1 (honStep t h).1

/-- **The obligation at an adversary event that delivers no key for `KRelX`**: `QuietOb`, the
left run keeps its keys, and the call of the functionality keeps its keys. -/
structure QuietObX (k : (gksSplit I ns).Key) (SEq : σ → σ → Prop)
    (GRel : (gksSplit I ns).State → (gksSplit I ns).State → Prop) (Inv : σ → St K → Prop)
    (a : Ea) : Prop where
  base : QuietOb I ns P Al Hk imp k SEq GRel Inv a
  keyL : ∀ s g, ∀ x ∈ (runAct I ns P Al k s (.inr a) g).support,
    ∀ z, keyOf (Hk.st x.1.1) z = keyOf (Hk.st s) z
  keyF : ∀ s₀ s₁ c, Hk.react s₀ s₁ a = some c → ∀ t kf z,
    keyOf (fStepF imp t (.inr c.1) kf).1 z = keyOf t z

/-- **The per-event coupling at an honest event for `KRelX`.** -/
theorem coupleAtX_hon (k : (gksSplit I ns).Key) (SEq : σ → σ → Prop)
    (GRel : (gksSplit I ns).State → (gksSplit I ns).State → Prop) (Inv : σ → St K → Prop)
    (bad : SimSt I ns (σ := σ) (Oa := Oa) × St K → HEv ⊕ Ea →
      (HOut K ⊕ Oa) × (SimSt I ns (σ := σ) (Oa := Oa) × St K) → Prop)
    [∀ s d x, Decidable (bad s d x)] (h : HEv) (hO : HonObX I ns P Al Hk k SEq GRel Inv h) :
    CoupleAtG (KRelX I ns Hk k SEq GRel Inv) (ostOverG P Al (gksSplit I ns) true k)
      (simOrcG I ns P Al Hk imp) bad (.inl h) := by
  refine coupleAtG_of_eq _ _ _ bad _ fun x y hR => ?_
  obtain ⟨s, g⟩ := x
  obtain ⟨⟨s', ⟨ko, g'⟩, oo⟩, t⟩ := y
  obtain ⟨⟨hk, ho, hs, hg, hI⟩, hK⟩ := hR
  simp only at hk ho hs hg hI hK
  subst hk ho
  unfold ostOverG simOrcG simWorldG simCoreG
  simp only [runCopy]
  refine couples_map_right (Q := fun x z => x.1 = z.2 ∧ KRelX I ns Hk k SEq GRel Inv x.2 z.1) ?_
    Prod.swap _ fun _ _ h => h
  rw [← PMF.bind_pure_comp, PMF.map_comp, PMF.bind_map]
  refine Couples_bind (couples_support (hO.run s s' g g' hs hg)) fun x1 x2 hx => ?_
  obtain ⟨⟨hse, hge⟩, hx1, hx2⟩ := hx
  obtain ⟨h1, hK1⟩ := hO.ansL s g t hK x1 hx1
  have h2 := hO.inv s' t g' hI x2 hx2
  refine couples_pure_left _ _ _ fun z hz => ?_
  simp only [Function.comp_apply, PMF.support_map, Set.mem_image] at hz
  obtain ⟨kf, -, rfl⟩ := hz
  refine ⟨?_, ⟨⟨rfl, rfl, hse, hge, h2⟩, hK1⟩⟩
  show x1.1.2 = _
  rw [h1]
  rfl

/-- **The per-event coupling at an adversary event that delivers no key for `KRelX`.** -/
theorem coupleAtX_quiet (k : (gksSplit I ns).Key) (SEq : σ → σ → Prop)
    (GRel : (gksSplit I ns).State → (gksSplit I ns).State → Prop) (Inv : σ → St K → Prop)
    (bad : SimSt I ns (σ := σ) (Oa := Oa) × St K → HEv ⊕ Ea →
      (HOut K ⊕ Oa) × (SimSt I ns (σ := σ) (Oa := Oa) × St K) → Prop)
    [∀ s d x, Decidable (bad s d x)] (a : Ea) (hdel : Hk.deliverAt a = none)
    (hO : QuietObX I ns P Al Hk imp k SEq GRel Inv a) :
    CoupleAtG (KRelX I ns Hk k SEq GRel Inv) (ostOverG P Al (gksSplit I ns) true k)
      (simOrcG I ns P Al Hk imp) bad (.inr a) := by
  refine coupleAtG_of_eq _ _ _ bad _ fun x y hR => ?_
  obtain ⟨s, g⟩ := x
  obtain ⟨⟨s', ⟨ko, g'⟩, oo⟩, t⟩ := y
  obtain ⟨⟨hk, ho, hs, hg, hI⟩, hK⟩ := hR
  simp only at hk ho hs hg hI hK
  subst hk ho
  unfold ostOverG simOrcG simWorldG simCoreG
  simp only [runCopy, hdel]
  refine couples_map_right (Q := fun x z => x.1 = z.2 ∧ KRelX I ns Hk k SEq GRel Inv x.2 z.1) ?_
    Prod.swap _ fun _ _ h => h
  rw [← PMF.bind_pure_comp, PMF.map_comp, PMF.bind_map]
  refine Couples_bind (couples_support (hO.base.run s s' g g' hs hg)) fun x1 x2 hx => ?_
  obtain ⟨⟨he, hse, hge⟩, hx1, hx2⟩ := hx
  obtain ⟨o, hoo⟩ := hO.base.adv s' g' x2 hx2
  have hI2 := hO.base.inv s' t g' hI x2 hx2 x1.1.1 hse
  have hKL : KeyEq Hk x1.1.1 t := fun z => by rw [hO.keyL s g x1 hx1 z]; exact hK z
  refine couples_pure_left _ _ _ fun z hz => ?_
  simp only [Function.comp_apply] at hz ⊢
  rcases hc : Hk.react s' x2.1.1 a with _ | c
  · rw [hc] at hz
    simp only [PMF.mem_support_pure_iff] at hz
    subst hz
    refine ⟨?_, ⟨⟨rfl, rfl, hse, hge, hI2.1 hc⟩, hKL⟩⟩
    rw [he, hoo]
    rfl
  · rw [hc] at hz
    simp only [PMF.support_map, Set.mem_image] at hz
    obtain ⟨kf, -, rfl⟩ := hz
    obtain ⟨h1, h2⟩ := hI2.2 c hc
    refine ⟨?_, ⟨⟨rfl, rfl, h1, hge, h2 kf⟩, fun z => ?_⟩⟩
    · rw [he, hoo]
      rfl
    · show keyOf (Hk.st x1.1.1) z = keyOf (fStepF imp t (.inr c.1) kf).1 z
      rw [hO.keyF s' x2.1.1 c hc t kf z]
      exact hKL z

/-- **The per-step coupling for `KRelX` from the obligations of an instance.** -/
theorem coupleStepX_of_obligations (k : (gksSplit I ns).Key) (SEq : σ → σ → Prop)
    (GRel : (gksSplit I ns).State → (gksSplit I ns).State → Prop) (Inv : σ → St K → Prop)
    (bad : SimSt I ns (σ := σ) (Oa := Oa) × St K → HEv ⊕ Ea →
      (HOut K ⊕ Oa) × (SimSt I ns (σ := σ) (Oa := Oa) × St K) → Prop)
    [∀ s d x, Decidable (bad s d x)]
    (hq : ∀ a, Hk.deliverAt a = none → QuietObX I ns P Al Hk imp k SEq GRel Inv a)
    (hh : ∀ h, HonObX I ns P Al Hk k SEq GRel Inv h)
    (hd : ∀ a x, Hk.deliverAt a = some x →
      CoupleAtG (KRelX I ns Hk k SEq GRel Inv) (ostOverG P Al (gksSplit I ns) true k)
        (simOrcG I ns P Al Hk imp) bad (.inr a)) :
    CoupleStepG (KRelX I ns Hk k SEq GRel Inv) (ostOverG P Al (gksSplit I ns) true k)
      (simOrcG I ns P Al Hk imp) bad := by
  intro s₁ s₂ e hR
  rcases e with h | a
  · exact coupleAtX_hon I ns P Al Hk imp k SEq GRel Inv bad h (hh h) s₁ s₂ hR
  · rcases hx : Hk.deliverAt a with _ | x
    · exact coupleAtX_quiet I ns P Al Hk imp k SEq GRel Inv bad a hx (hq a hx) s₁ s₂ hR
    · exact hd a x hx s₁ s₂ hR

/-- **The vertical remainder for `KRelX` from the obligations of an instance.** -/
theorem gap_le_of_obligationsX {α : Type} (k : (gksSplit I ns).Key) (SEq : σ → σ → Prop)
    (GRel : (gksSplit I ns).State → (gksSplit I ns).State → Prop) (Inv : σ → St K → Prop)
    (bad : SimSt I ns (σ := σ) (Oa := Oa) × St K → HEv ⊕ Ea →
      (HOut K ⊕ Oa) × (SimSt I ns (σ := σ) (Oa := Oa) × St K) → Prop)
    [∀ s d x, Decidable (bad s d x)]
    (hq : ∀ a, Hk.deliverAt a = none → QuietObX I ns P Al Hk imp k SEq GRel Inv a)
    (hh : ∀ h, HonObX I ns P Al Hk k SEq GRel Inv h)
    (hd : ∀ a x, Hk.deliverAt a = some x →
      CoupleAtG (KRelX I ns Hk k SEq GRel Inv) (ostOverG P Al (gksSplit I ns) true k)
        (simOrcG I ns P Al Hk imp) bad (.inr a))
    (B : OracleAdv (HEv ⊕ Ea) (HOut K ⊕ Oa) α) (s₁ : σ × (gksSplit I ns).State)
    (s₂ : SimSt I ns (σ := σ) (Oa := Oa) × St K) (h0 : KRelX I ns Hk k SEq GRel Inv s₁ s₂)
    (Ev : Set α) (ε : ENNReal)
    (hflag : (OracleAdv.run (OracleAdv.flagWhen bad (simOrcG I ns P Al Hk imp)) B
      (s₂, false)).toOuterMeasure {y | y.2.2 = true} ≤ ε) :
    absDiff ((OracleAdv.run (ostOverG P Al (gksSplit I ns) true k) B s₁).toOuterMeasure
        {x | x.1 ∈ Ev})
      ((OracleAdv.run (OracleAdv.flagWhen bad (simOrcG I ns P Al Hk imp)) B
        (s₂, false)).toOuterMeasure {x | x.1 ∈ Ev}) ≤ ε :=
  gap_le_of_coupleStep _ _ _ bad
    (coupleStepX_of_obligations I ns P Al Hk imp k SEq GRel Inv bad hq hh hd) B s₁ s₂ h0 Ev ε
    hflag

end X

end CatCrypt.Crypto.AKE.KSGen
