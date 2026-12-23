/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.KSGen.DelivG

/-!
# Generic key-schedule square: the vertical relation with a further invariant

The key clause at a completing event (`hExp`, `hFresh` of `coupleAtG_delivX`) needs facts about
the joint state beyond `KRelX`: that the left table records the keys of the completed sessions at
their handles, that no handle of a key name is an orphan, and the like (TLS: the invariant `J` of
`splitGapKS_le_of_two_inv` and `splitGapKS_le_of_deliv`). This file adds an invariant `J` of the
joint state to the relation: `KRelX ∧ J`.

## Main results

* `coupleAtG_and_of` — an obligation for `R` whose outcomes keep `J` is an obligation for `R ∧ J`.
* `couples_delivXJ`, `coupleAtG_delivXJ` — the completing events for `KRelX ∧ J`, from the two
  pointwise facts with `J` as premise and as conclusion.
* `coupleStepXJ_of_obligations`, `gap_le_of_obligationsXJ` — the assembly for `KRelX ∧ J`: the
  quiet and honest obligations for `KRelX` with the preservation of `J` (`hJq`, `hJh`), and the two
  pointwise facts at the completing events.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.KSGen

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.KeySchedule
open CatCrypt.XDijkstra (Couples Couples_pure Couples_bind Couples_same Couples_mono_rel)

section AndInv

variable {S₁ S₂ E O : Type}

/-- The outcomes of a flagged step with the flag unset are unflagged outcomes of the step. -/
theorem mem_flagWhen_false (O₂ : S₂ → E → PMF (O × S₂)) (bad : S₂ → E → O × S₂ → Prop)
    [∀ s d x, Decidable (bad s d x)] (s : S₂) (e : E) (y : O × (S₂ × Bool))
    (hy : y ∈ (OracleAdv.flagWhen bad O₂ (s, false) e).support) (hf : y.2.2 = false) :
    ∃ z ∈ (O₂ s e).support, ¬ bad s e z ∧ y = (z.1, (z.2, false)) := by
  simp only [OracleAdv.flagWhen, PMF.support_map, Set.mem_image] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  simp only [Bool.false_or, decide_eq_false_iff_not] at hf
  exact ⟨z, hz, hf, by simp [hf]⟩

/-- **An obligation for `R` whose outcomes keep `J` is an obligation for `R ∧ J`.** -/
theorem coupleAtG_and_of (R J : S₁ → S₂ → Prop) (O₁ : S₁ → E → PMF (O × S₁))
    (O₂ : S₂ → E → PMF (O × S₂)) (bad : S₂ → E → O × S₂ → Prop)
    [∀ s d x, Decidable (bad s d x)] (e : E) (hC : CoupleAtG R O₁ O₂ bad e)
    (hJ : ∀ s₁ s₂, R s₁ s₂ → J s₁ s₂ → ∀ x ∈ (O₁ s₁ e).support, ∀ z ∈ (O₂ s₂ e).support,
      ¬ bad s₂ e z → x.1 = z.1 → R x.2 z.2 → J x.2 z.2) :
    CoupleAtG (fun a b => R a b ∧ J a b) O₁ O₂ bad e := by
  intro s₁ s₂ hR
  refine Couples_mono_rel (fun x y h => ?_) (couples_support (hC s₁ s₂ hR.1))
  obtain ⟨hxy, hx, hy⟩ := h
  rcases hxy with h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · obtain ⟨z, hz, hb, rfl⟩ := mem_flagWhen_false O₂ bad s₂ e y hy h2
    exact Or.inr ⟨h1, h2, h3, hJ s₁ s₂ hR.1 hR.2 x hx z hz hb h1 h3⟩

end AndInv

section DelivJ

variable {N L SH SQ SA W A Hs Sec T VK SK Sig σ Ea Oa K D : Type} [DecidableEq N] [DecidableEq L]
  [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec] [Fintype N]
  [DecidableEq D]
  (I : KDInst N L SH SQ SA W A Hs Sec) (ns : List N)
  (P : GProt N L SH SQ SA W A Hs Sec T VK SK Sig σ (HEv ⊕ Ea) (HOut K ⊕ Oa))
  (Al : GAlg T VK SK Sig Sec) (Hk : SimHooks σ Ea Oa K D) [Fintype K] [Nonempty K]
  (imp : Rec K → Bool)

/-- **A completing event at one pair of related states**, for `KRelX` and a predicate `Jn` of the
next joint states: from the two pointwise facts at these states, the steps couple for the flag or
equal outputs, `KRelX` and `Jn`. -/
theorem couples_delivXJ (hnd : ns.Nodup) (hder : ∀ m ∈ ns, I.G.derived m = true)
    (pOf : K → N → Option Sec)
    (hK : (PMF.uniformFintype K).map pOf = patchDist I.u (fun _ => none) ns)
    (hpOf : ∀ w m, m ∉ ns → pOf w m = none) (SEq : σ → σ → Prop) (Inv : σ → St K → Prop)
    (Jn : σ × (gksSplit I ns).State → SimSt I ns (σ := σ) (Oa := Oa) × St K → Prop)
    (bad : SimSt I ns (σ := σ) (Oa := Oa) × St K → HEv ⊕ Ea →
      (HOut K ⊕ Oa) × (SimSt I ns (σ := σ) (Oa := Oa) × St K) → Prop)
    (a : Ea) (x : Inst) (hdel : Hk.deliverAt a = some x)
    (hP : ∀ s, ∀ m ∈ ns, UsesOnce (nuL m) false ((P.step true s (.inr a)).toAdv Al))
    (hrun : ∀ p p' : N → Option Sec, (∀ m, m ∉ ns → p m = none) → (∀ m, m ∉ ns → p' m = none) →
      ∀ s s' g g', SEq s s' → TRT I ns g g' →
        Couples (OracleAdv.run (ovTop I ns p) ((P.step true s (.inr a)).toAdv Al) g)
          (OracleAdv.run (ovTop I ns p') ((P.step true s' (.inr a)).toAdv Al) g')
          (fun r q => r.1.2 = q.1.2 ∧ SEq r.1.1 q.1.1 ∧ TRT I ns r.2 q.2))
    (hadv : ∀ (p : N → Option Sec) s g,
      ∀ r ∈ (OracleAdv.run (ovTop I ns p) ((P.step true s (.inr a)).toAdv Al) g).support,
        ∃ o, r.1.2 = .inr o)
    (st : σ × (gksSplit I ns).State) (y : SimSt I ns (σ := σ) (Oa := Oa) × St K)
    (hR : KRelX I ns Hk () SEq (TRT I ns) Inv st y)
    (hExp : (∃ rr, (Hk.st y.1.1).recs x = some rr ∧ Exposed (Hk.st y.1.1) x rr) →
      ∀ w kf r q,
        r ∈ (OracleAdv.run (ovTop I ns (pOf w)) ((P.step true st.1 (.inr a)).toAdv Al)
          st.2).support →
        q ∈ (OracleAdv.run (ovTop I ns (pOf w)) ((P.step true y.1.1 (.inr a)).toAdv Al)
          y.1.2.1.2).support →
        SEq r.1.1 q.1.1 → r.1.2 = q.1.2 → TRT I ns r.2 q.2 →
        bad y (.inr a) (delivNextG I ns Hk imp kf y x q) ∨
          (KeyEq Hk r.1.1 (delivNextG I ns Hk imp kf y x q).2.2 ∧
            Inv q.1.1 (delivNextG I ns Hk imp kf y x q).2.2 ∧
            Jn (r.1.1, r.2) (delivNextG I ns Hk imp kf y x q).2))
    (hFresh : ¬ (∃ rr, (Hk.st y.1.1).recs x = some rr ∧ Exposed (Hk.st y.1.1) x rr) →
      ∀ w r q,
        r ∈ (OracleAdv.run (ovTop I ns (pOf w)) ((P.step true st.1 (.inr a)).toAdv Al)
          st.2).support →
        q ∈ (OracleAdv.run (ovTop I ns (fun _ => none)) ((P.step true y.1.1 (.inr a)).toAdv Al)
          y.1.2.1.2).support →
        SEq r.1.1 q.1.1 → r.1.2 = q.1.2 → TRT I ns r.2 q.2 →
        bad y (.inr a) (delivNextG I ns Hk imp w y x q) ∨
          (KeyEq Hk r.1.1 (delivNextG I ns Hk imp w y x q).2.2 ∧
            Inv q.1.1 (delivNextG I ns Hk imp w y x q).2.2 ∧
            Jn (r.1.1, r.2) (delivNextG I ns Hk imp w y x q).2)) :
    Couples (ostOverG P Al (gksSplit I ns) true () st (.inr a))
      (simOrcG I ns P Al Hk imp y (.inr a))
      (fun u v => bad y (.inr a) v ∨
        (u.1 = v.1 ∧ KRelX I ns Hk () SEq (TRT I ns) Inv u.2 v.2 ∧ Jn u.2 v.2)) := by
  have hy : y.1.2.1.1 = some () := hR.base.key
  let Q : (HOut K ⊕ Oa) × (σ × (gksSplit I ns).State) →
      (HOut K ⊕ Oa) × (SimSt I ns (σ := σ) (Oa := Oa) × St K) → Prop :=
    fun u v => bad y (.inr a) v ∨ (KeyEq Hk u.2.1 v.2.2 ∧ Inv v.2.1.1 v.2.2 ∧ Jn u.2 v.2)
  have fin : ∀ u v, (u.1 = v.1 ∧ v.2.1.2.2 = none ∧
      v.2.1.2.1.1 = (some () : Option (gksSplit I ns).Key) ∧ SEq u.2.1 v.2.1.1 ∧
      TRT I ns u.2.2 v.2.1.2.1.2) ∧ Q u v →
      bad y (.inr a) v ∨
        (u.1 = v.1 ∧ KRelX I ns Hk () SEq (TRT I ns) Inv u.2 v.2 ∧ Jn u.2 v.2) := by
    rintro u v ⟨⟨d1, d2, d3, d4, d5⟩, hq | ⟨hk, hi, hj⟩⟩
    · exact Or.inl hq
    · exact Or.inr ⟨d1, ⟨⟨d3, d2, d4, d5, hi⟩, hk⟩, hj⟩
  have hQv : ∀ kf q, Inv q.1.1 (delivNextG I ns Hk imp kf y x q).2.2 →
      Inv (delivNextG I ns Hk imp kf y x q).2.1.1 (delivNextG I ns Hk imp kf y x q).2.2 :=
    fun kf q h => by rw [(delivNextG_fst I ns Hk imp kf y x q).2]; exact h
  by_cases hx : ∃ rr, (Hk.st y.1.1).recs x = some rr ∧ Exposed (Hk.st y.1.1) x rr
  · refine Couples_mono_rel fin (couples_step_of_copyG I ns P Al Hk imp hnd hder pOf hK st y
      (.inr a) hy (hP st.1) (hP y.1.1) _ fun w => ?_)
    rw [PMF.map_bind]
    simp only [simCoreGW_deliv I ns P Al Hk imp pOf w _ y a x hdel]
    rw [← PMF.bind_const (PMF.uniformFintype K)
      ((OracleAdv.run (ovTop I ns (pOf w)) ((P.step true st.1 (.inr a)).toAdv Al) st.2).map
        fun x => (x.1.2, (x.1.1, x.2)))]
    refine Couples_bind (Couples_same _) fun kf kf' hk => ?_
    obtain rfl : kf = kf' := hk
    exact couple_deliver_coreG I ns P Al Hk imp (pOf w) (pOf w) kf st y a x SEq
      (hrun _ _ (hpOf w) (hpOf w) _ _ _ _ hR.base.seq hR.base.game) (hadv _ _ _) Q
      fun r q hr hq h1 h2 h3 => by
        rcases hExp hx w kf r q hr hq h1 h2 h3 with hb | ⟨hk, hi, hj⟩
        · exact Or.inl hb
        · exact Or.inr ⟨hk, hQv kf q hi, hj⟩
  · refine Couples_mono_rel fin (couples_step_of_kfG I ns P Al Hk imp hnd hder pOf hK st y
      (.inr a) (hP st.1) _ fun w => ?_)
    rw [simCoreG_deliv I ns P Al Hk imp w y a x hdel hy]
    exact couple_deliver_coreG I ns P Al Hk imp (pOf w) (fun _ => none) w st y a x SEq
      (hrun _ _ (hpOf w) (fun _ _ => rfl) _ _ _ _ hR.base.seq hR.base.game) (hadv _ _ _) Q
      fun r q hr hq h1 h2 h3 => by
        rcases hFresh hx w r q hr hq h1 h2 h3 with hb | ⟨hk, hi, hj⟩
        · exact Or.inl hb
        · exact Or.inr ⟨hk, hQv w q hi, hj⟩

/-- **The per-step coupling for `KRelX ∧ J`** from the obligations of an instance: `QuietObX` and
`HonObX` with the preservation of `J` by the related outcomes that the flag does not record
(`hJq`, `hJh`), and at every completing event the two pointwise facts with `J` (`hd`). -/
theorem coupleStepXJ_of_obligations (k : (gksSplit I ns).Key) (SEq : σ → σ → Prop)
    (GRel : (gksSplit I ns).State → (gksSplit I ns).State → Prop) (Inv : σ → St K → Prop)
    (J : σ × (gksSplit I ns).State → SimSt I ns (σ := σ) (Oa := Oa) × St K → Prop)
    (bad : SimSt I ns (σ := σ) (Oa := Oa) × St K → HEv ⊕ Ea →
      (HOut K ⊕ Oa) × (SimSt I ns (σ := σ) (Oa := Oa) × St K) → Prop)
    [∀ s d x, Decidable (bad s d x)]
    (hq : ∀ a, Hk.deliverAt a = none → QuietObX I ns P Al Hk imp k SEq GRel Inv a)
    (hh : ∀ h, HonObX I ns P Al Hk k SEq GRel Inv h)
    (hJq : ∀ a, Hk.deliverAt a = none → ∀ s₁ s₂, KRelX I ns Hk k SEq GRel Inv s₁ s₂ →
      J s₁ s₂ → ∀ x ∈ (ostOverG P Al (gksSplit I ns) true k s₁ (.inr a)).support,
        ∀ z ∈ (simOrcG I ns P Al Hk imp s₂ (.inr a)).support, ¬ bad s₂ (.inr a) z → x.1 = z.1 →
          KRelX I ns Hk k SEq GRel Inv x.2 z.2 → J x.2 z.2)
    (hJh : ∀ h s₁ s₂, KRelX I ns Hk k SEq GRel Inv s₁ s₂ →
      J s₁ s₂ → ∀ x ∈ (ostOverG P Al (gksSplit I ns) true k s₁ (.inl h)).support,
        ∀ z ∈ (simOrcG I ns P Al Hk imp s₂ (.inl h)).support, ¬ bad s₂ (.inl h) z → x.1 = z.1 →
          KRelX I ns Hk k SEq GRel Inv x.2 z.2 → J x.2 z.2)
    (hd : ∀ a x, Hk.deliverAt a = some x →
      CoupleAtG (fun u v => KRelX I ns Hk k SEq GRel Inv u v ∧ J u v)
        (ostOverG P Al (gksSplit I ns) true k) (simOrcG I ns P Al Hk imp) bad (.inr a)) :
    CoupleStepG (fun u v => KRelX I ns Hk k SEq GRel Inv u v ∧ J u v)
      (ostOverG P Al (gksSplit I ns) true k) (simOrcG I ns P Al Hk imp) bad := by
  intro s₁ s₂ e hR
  rcases e with h | a
  · exact coupleAtG_and_of _ J _ _ bad _
      (coupleAtX_hon I ns P Al Hk imp k SEq GRel Inv bad h (hh h)) (hJh h) s₁ s₂ hR
  · rcases hx : Hk.deliverAt a with _ | x
    · exact coupleAtG_and_of _ J _ _ bad _
        (coupleAtX_quiet I ns P Al Hk imp k SEq GRel Inv bad a hx (hq a hx)) (hJq a hx) s₁ s₂ hR
    · exact hd a x hx s₁ s₂ hR

/-- **The obligation at a completing event for `KRelX ∧ J`** (with `GRel := TRT`) from the two
pointwise facts, which may use `J` before the step and must give it after. -/
theorem coupleAtG_delivXJ (hnd : ns.Nodup) (hder : ∀ m ∈ ns, I.G.derived m = true)
    (pOf : K → N → Option Sec)
    (hK : (PMF.uniformFintype K).map pOf = patchDist I.u (fun _ => none) ns)
    (hpOf : ∀ w m, m ∉ ns → pOf w m = none) (k : (gksSplit I ns).Key) (SEq : σ → σ → Prop)
    (Inv : σ → St K → Prop)
    (J : σ × (gksSplit I ns).State → SimSt I ns (σ := σ) (Oa := Oa) × St K → Prop)
    (bad : SimSt I ns (σ := σ) (Oa := Oa) × St K → HEv ⊕ Ea →
      (HOut K ⊕ Oa) × (SimSt I ns (σ := σ) (Oa := Oa) × St K) → Prop)
    [∀ s d x, Decidable (bad s d x)] (a : Ea) (x : Inst) (hdel : Hk.deliverAt a = some x)
    (hP : ∀ s, ∀ m ∈ ns, UsesOnce (nuL m) false ((P.step true s (.inr a)).toAdv Al))
    (hrun : ∀ p p' : N → Option Sec, (∀ m, m ∉ ns → p m = none) → (∀ m, m ∉ ns → p' m = none) →
      ∀ s s' g g', SEq s s' → TRT I ns g g' →
        Couples (OracleAdv.run (ovTop I ns p) ((P.step true s (.inr a)).toAdv Al) g)
          (OracleAdv.run (ovTop I ns p') ((P.step true s' (.inr a)).toAdv Al) g')
          (fun r q => r.1.2 = q.1.2 ∧ SEq r.1.1 q.1.1 ∧ TRT I ns r.2 q.2))
    (hadv : ∀ (p : N → Option Sec) s g,
      ∀ r ∈ (OracleAdv.run (ovTop I ns p) ((P.step true s (.inr a)).toAdv Al) g).support,
        ∃ o, r.1.2 = .inr o)
    (hExp : ∀ st y, KRelX I ns Hk k SEq (TRT I ns) Inv st y → J st y →
      (∃ rr, (Hk.st y.1.1).recs x = some rr ∧ Exposed (Hk.st y.1.1) x rr) →
      ∀ w kf r q,
        r ∈ (OracleAdv.run (ovTop I ns (pOf w)) ((P.step true st.1 (.inr a)).toAdv Al)
          st.2).support →
        q ∈ (OracleAdv.run (ovTop I ns (pOf w)) ((P.step true y.1.1 (.inr a)).toAdv Al)
          y.1.2.1.2).support →
        SEq r.1.1 q.1.1 → r.1.2 = q.1.2 → TRT I ns r.2 q.2 →
        bad y (.inr a) (delivNextG I ns Hk imp kf y x q) ∨
          (KeyEq Hk r.1.1 (delivNextG I ns Hk imp kf y x q).2.2 ∧
            Inv q.1.1 (delivNextG I ns Hk imp kf y x q).2.2 ∧
            J (r.1.1, r.2) (delivNextG I ns Hk imp kf y x q).2))
    (hFresh : ∀ st y, KRelX I ns Hk k SEq (TRT I ns) Inv st y → J st y →
      ¬ (∃ rr, (Hk.st y.1.1).recs x = some rr ∧ Exposed (Hk.st y.1.1) x rr) →
      ∀ w r q,
        r ∈ (OracleAdv.run (ovTop I ns (pOf w)) ((P.step true st.1 (.inr a)).toAdv Al)
          st.2).support →
        q ∈ (OracleAdv.run (ovTop I ns (fun _ => none)) ((P.step true y.1.1 (.inr a)).toAdv Al)
          y.1.2.1.2).support →
        SEq r.1.1 q.1.1 → r.1.2 = q.1.2 → TRT I ns r.2 q.2 →
        bad y (.inr a) (delivNextG I ns Hk imp w y x q) ∨
          (KeyEq Hk r.1.1 (delivNextG I ns Hk imp w y x q).2.2 ∧
            Inv q.1.1 (delivNextG I ns Hk imp w y x q).2.2 ∧
            J (r.1.1, r.2) (delivNextG I ns Hk imp w y x q).2)) :
    CoupleAtG (fun u v => KRelX I ns Hk k SEq (TRT I ns) Inv u v ∧ J u v)
      (ostOverG P Al (gksSplit I ns) true k) (simOrcG I ns P Al Hk imp) bad (.inr a) := by
  obtain rfl : k = () := rfl
  refine coupleAtG_of _ _ _ bad _ fun st y hR => ?_
  refine Couples_mono_rel (fun u v h => ?_) (couples_delivXJ I ns P Al Hk imp hnd hder pOf hK
    hpOf SEq Inv J bad a x hdel hP hrun hadv st y hR.1 (hExp st y hR.1 hR.2)
    (hFresh st y hR.1 hR.2))
  rcases h with h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, h2, h3⟩

/-- **The vertical remainder for `KRelX ∧ J`** from the obligations of an instance. -/
theorem gap_le_of_obligationsXJ {α : Type} (k : (gksSplit I ns).Key) (SEq : σ → σ → Prop)
    (GRel : (gksSplit I ns).State → (gksSplit I ns).State → Prop) (Inv : σ → St K → Prop)
    (J : σ × (gksSplit I ns).State → SimSt I ns (σ := σ) (Oa := Oa) × St K → Prop)
    (bad : SimSt I ns (σ := σ) (Oa := Oa) × St K → HEv ⊕ Ea →
      (HOut K ⊕ Oa) × (SimSt I ns (σ := σ) (Oa := Oa) × St K) → Prop)
    [∀ s d x, Decidable (bad s d x)]
    (hq : ∀ a, Hk.deliverAt a = none → QuietObX I ns P Al Hk imp k SEq GRel Inv a)
    (hh : ∀ h, HonObX I ns P Al Hk k SEq GRel Inv h)
    (hJq : ∀ a, Hk.deliverAt a = none → ∀ s₁ s₂, KRelX I ns Hk k SEq GRel Inv s₁ s₂ →
      J s₁ s₂ → ∀ x ∈ (ostOverG P Al (gksSplit I ns) true k s₁ (.inr a)).support,
        ∀ z ∈ (simOrcG I ns P Al Hk imp s₂ (.inr a)).support, ¬ bad s₂ (.inr a) z → x.1 = z.1 →
          KRelX I ns Hk k SEq GRel Inv x.2 z.2 → J x.2 z.2)
    (hJh : ∀ h s₁ s₂, KRelX I ns Hk k SEq GRel Inv s₁ s₂ →
      J s₁ s₂ → ∀ x ∈ (ostOverG P Al (gksSplit I ns) true k s₁ (.inl h)).support,
        ∀ z ∈ (simOrcG I ns P Al Hk imp s₂ (.inl h)).support, ¬ bad s₂ (.inl h) z → x.1 = z.1 →
          KRelX I ns Hk k SEq GRel Inv x.2 z.2 → J x.2 z.2)
    (hd : ∀ a x, Hk.deliverAt a = some x →
      CoupleAtG (fun u v => KRelX I ns Hk k SEq GRel Inv u v ∧ J u v)
        (ostOverG P Al (gksSplit I ns) true k) (simOrcG I ns P Al Hk imp) bad (.inr a))
    (B : OracleAdv (HEv ⊕ Ea) (HOut K ⊕ Oa) α) (s₁ : σ × (gksSplit I ns).State)
    (s₂ : SimSt I ns (σ := σ) (Oa := Oa) × St K)
    (h0 : KRelX I ns Hk k SEq GRel Inv s₁ s₂ ∧ J s₁ s₂) (Ev : Set α) (ε : ENNReal)
    (hflag : (OracleAdv.run (OracleAdv.flagWhen bad (simOrcG I ns P Al Hk imp)) B
      (s₂, false)).toOuterMeasure {y | y.2.2 = true} ≤ ε) :
    absDiff ((OracleAdv.run (ostOverG P Al (gksSplit I ns) true k) B s₁).toOuterMeasure
        {x | x.1 ∈ Ev})
      ((OracleAdv.run (OracleAdv.flagWhen bad (simOrcG I ns P Al Hk imp)) B
        (s₂, false)).toOuterMeasure {x | x.1 ∈ Ev}) ≤ ε :=
  gap_le_of_coupleStep _ _ _ bad
    (coupleStepXJ_of_obligations I ns P Al Hk imp k SEq GRel Inv J bad hq hh hJq hJh hd) B s₁ s₂
    h0 Ev ε hflag

end DelivJ

end CatCrypt.Crypto.AKE.KSGen
