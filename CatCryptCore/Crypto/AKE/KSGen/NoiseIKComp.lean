/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.KSGen.NoiseIKRecv
public import CatCryptCore.Crypto.AKE.KSGen.CoupleJ

/-!
# Noise IK: the completing events that complete nothing

At `recv1` and `recv2` the step of a session either changes no record and no completion data, or
sets the key of the session `x`, whose record had none (`IKFrame`, `allRet_ikAdv_frame`). When the
copy of the simulator does not complete `x` (the delivery decision forwards the output), the left
run does not complete it either (the states are equal up to the key values), the functionality is
not called, and the keys and the link are kept (`ik_keyFacts_noComp`). The two pointwise facts of
`coupleAtG_delivX` thus reduce to the outcomes at which the copy completes `x`
(`ik_gap_le_of_compFactsJ`, for the relation `KRelX ∧ J` of `CoupleJ.lean`).

## Main results

* `allRet_ikAdv_frame` — the frame of the steps at `recv1`, `recv2`.
* `ikFrame_of_inr` — a step that the delivery decision forwards changes no record.
* `ik_keyFacts_noComp` — **the key facts at an outcome that completes nothing.**
* `ik_hdJ`, `ik_gap_le_of_compFactsJ` — the obligation at the completing events and the bound of
  the gap from the key facts at the outcomes at which the copy completes the session.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.KSGen

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.TLS.KeySchedule (IH)
open CatCrypt.XDijkstra (Couples Couples_pure Couples_bind Couples_same Couples_mono_rel)

/-! ## The frame of the completing events -/

section Frame

variable {Sc W A Hs Sec Tr VK SK Sig : Type} [DecidableEq W] [DecidableEq Sec]

/-- **The frame of a step at the session `x`**: no change of the records and the completion data,
or the key of `x`, whose record had none, set on a state with the records of `s`. -/
def IKFrame (s : IKSt W A Sec) (x : Inst) (s₁ : IKSt W A Sec) : Prop :=
  (s₁.st = s.st ∧ s₁.done = s.done) ∨
    ∃ (r : Rec (Sec × Sec)) (kk : Sec × Sec) (d : W × W) (s' : IKSt W A Sec), s.st.recs x = some r ∧ r.key = none ∧ s'.st = s.st ∧
      s₁ = ikSetKey s' x kk d

omit [DecidableEq W] [DecidableEq Sec] in
theorem recs_ikSetKey_self {s : IKSt W A Sec} {x : Inst} {r : Rec (Sec × Sec)}
    (hr : s.st.recs x = some r) (kk : Sec × Sec) (d : W × W) :
    (ikSetKey s x kk d).st.recs x = some { r with key := some kk } := by
  simp [ikSetKey, hr, setRec]

omit [DecidableEq W] [DecidableEq Sec] in
theorem done_ikSetKey_self (s : IKSt W A Sec) (x : Inst) (kk : Sec × Sec) (d : W × W) :
    (ikSetKey s x kk d).done x = some d := by
  simp [ikSetKey]

omit [DecidableEq W] [DecidableEq Sec] in
theorem allRet_splitP {β : Type} {P : β → Prop} (a0 : A) (hs : GH IKName (IH W) A)
    {fail : IKProg Sc W A Hs Sec Tr VK SK Sig β} {k : Sec × Sec → IKProg Sc W A Hs Sec Tr VK SK Sig β}
    (hf : GProg.AllRet P fail) (hk : ∀ v, GProg.AllRet P (k v)) :
    GProg.AllRet P (splitP a0 hs fail k) :=
  allRet_stageProg _ _ _ _ hf fun _ outs => by
    rcases outs with _ | ⟨h₁, _ | ⟨h₂, _ | _⟩⟩
    all_goals first
      | exact hf
      | exact allRet_askKeyG _ hf fun _ _ => allRet_askKeyG _ hf fun _ _ => hk _

variable (Tp : IKTr W Tr) (a0 : A)

theorem allRet_ikRecv1_frame (filt : Bool) (s : IKSt W A Sec) (x : Inst) (E S : W) (c₁ c₂ : Sec) :
    GProg.AllRet (fun p : IKSt W A Sec × IKOut Sc W Sec => IKFrame s x p.1)
      (ikRecv1 (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 filt s x E S c₁ c₂)
    := by
  have hF : IKFrame s x s := Or.inl ⟨rfl, rfl⟩
  unfold ikRecv1
  rcases hr : s.st.recs x with _ | r
  · exact hF
  · dsimp only
    split_ifs with h0
    · refine allRet_ltProg _ _ hF fun lr s₁ e1 e1' => ?_
      refine allRet_ltProg _ _ hF fun li s₂ e2 e2' => ?_
      split_ifs
      · refine allRet_mixP a0 _ _ _ _ _ _ hF fun _ _ => ?_
        refine allRet_tagP _ _ _ hF fun _ => ?_
        refine allRet_mixP a0 _ _ _ _ _ _ hF fun _ _ => ?_
        refine allRet_tagP _ _ _ hF fun _ => ?_
        split_ifs
        · refine allRet_genProg _ hF fun le s₃ e3 e3' => ?_
          refine allRet_mixP a0 _ _ _ _ _ _ hF fun _ _ => ?_
          refine allRet_mixP a0 _ _ _ _ _ _ hF fun _ _ => ?_
          refine allRet_tagP _ _ _ hF fun _ => ?_
          refine allRet_splitP a0 _ hF fun kk => ?_
          exact Or.inr ⟨r, kk, _, _, hr, by simpa using h0.2.1, by simp [e3, e2, e1], rfl⟩
        · exact hF
      · exact hF
    · exact hF

theorem allRet_ikRecv2_frame (filt : Bool) (s : IKSt W A Sec) (x : Inst) (E : W) (c : Sec) :
    GProg.AllRet (fun p : IKSt W A Sec × IKOut Sc W Sec => IKFrame s x p.1)
      (ikRecv2 (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0 filt s x E c) := by
  have hF : IKFrame s x s := Or.inl ⟨rfl, rfl⟩
  unfold ikRecv2
  rcases hr : s.st.recs x with _ | r
  · exact hF
  · dsimp only
    rcases s.eph x with _ | le
    · exact hF
    rcases s.ini x with _ | hc₂
    · exact hF
    rcases s.lt x.2 with _ | li
    · exact hF
    rcases s.lt r.peer with _ | lr
    · exact hF
    dsimp only
    split_ifs with h0
    · refine allRet_mixP a0 _ _ _ _ _ _ hF fun _ _ => ?_
      refine allRet_mixP a0 _ _ _ _ _ _ hF fun _ _ => ?_
      refine allRet_tagP _ _ _ hF fun _ => ?_
      split_ifs
      · exact allRet_splitP a0 _ hF fun kk =>
          Or.inr ⟨r, kk, _, s, hr, by simpa using h0.2.1, rfl, rfl⟩
      · exact hF
    · exact hF

/-- **The frame of the steps of Noise IK at `recv1`, `recv2`.** -/
theorem allRet_ikAdv_frame (s : IKSt W A Sec) (a : IKEv W Sec) (x : Inst)
    (hdel : (ikHooks (A := A) (Sc := Sc)).deliverAt a = some x) :
    GProg.AllRet (fun p : IKSt W A Sec × (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) => IKFrame s x p.1)
      ((ikProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0).step true s
        (.inr a)) := by
  refine GProg.allRet_bind _ _ ?_
  cases a with
  | idle => simp [ikHooks] at hdel
  | poll => simp [ikHooks] at hdel
  | pub _ => simp [ikHooks] at hdel
  | corrupt _ => simp [ikHooks] at hdel
  | send1 _ _ => simp [ikHooks] at hdel
  | recv1 sid pid E S c₁ c₂ =>
    simp only [ikHooks, Option.some.injEq] at hdel
    subst hdel
    exact GProg.allRet_mono (fun p h => h) _ (allRet_ikRecv1_frame Tp a0 true s _ E S c₁ c₂)
  | recv2 sid pid E c =>
    simp only [ikHooks, Option.some.injEq] at hdel
    subst hdel
    exact GProg.allRet_mono (fun p h => h) _ (allRet_ikRecv2_frame Tp a0 true s _ E c)

omit [DecidableEq Sec] in
/-- **A step that the delivery decision forwards changes no record and no completion data.** -/
theorem ikFrame_of_inr {s₀ s₁ : IKSt W A Sec} {x : Inst} {o : IKOut Sc W Sec}
    (hF : IKFrame s₀ x s₁)
    (h : ∀ g, (deliverG IKSt.st IKSt.done s₀ s₁ x o).2 ≠ .inl g) :
    s₁.st = s₀.st ∧ s₁.done = s₀.done := by
  rcases hF with h1 | ⟨r, kk, d, s', hr, hk, hs', rfl⟩
  · exact h1
  · exfalso
    have hr' : s'.st.recs x = some r := by rw [hs']; exact hr
    have e1 : FAKE.keyOf (ikSetKey s' x kk d).st x = some kk := by
      simp [FAKE.keyOf, recs_ikSetKey_self hr']
    refine h (.inr (if Exposed s₀.st x r then .newKey x.1 x.2 kk
      else if ((ikSetKey s' x kk d).done (x.1, r.peer)).all (· = d) then .newKey x.1 x.2 kk
      else .newKeyUnlinked x.1 x.2 kk)) ?_
    unfold deliverG
    rw [hr, e1, done_ikSetKey_self]
    simp [hk]

end Frame

/-! ## The key facts at an outcome that completes nothing -/

section NoComp

variable {Sc W A Hs Sec Tr VK SK Sig : Type} [DecidableEq W] [DecidableEq Sec] (Tp : IKTr W Tr)
  (a0 : A) [DecidableEq A] [DecidableEq Hs] [Fintype Sec] [Nonempty Sec]
  (I : KDInst IKName HLab (IH W) (Unit ⊕ ℕ) (W ⊕ Option Sc) W A Hs Sec) (Al : GAlg Tr VK SK Sig Sec)
  (imp : Rec (Sec × Sec) → Bool)

/-- The frame along a run of the step at a completing event, against every oracle. -/
theorem run_ikFrame {S : Type} (O : S → HQ IKName HLab (IH W) (Unit ⊕ ℕ) W A Hs Sec →
      PMF (HA IKName (IH W) (W ⊕ Option Sc) A Hs Sec × S)) (a : IKEv W Sec) (x : Inst)
    (hdel : (ikHooks (A := A) (Sc := Sc)).deliverAt a = some x) (s : IKSt W A Sec) (g : S) :
    ∀ r ∈ (OracleAdv.run O
      (((ikProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0).step true s
        (.inr a)).toAdv Al) g).support, IKFrame s x r.1.1 :=
  fun r hr => GProg.run_support_allRet Al O _ _ (allRet_ikAdv_frame Tp a0 s a x hdel) g r hr

/-- **The key facts at an outcome that completes nothing.** At a completing event of the session
`x`, for related outcomes `r` (left) and `q` (copy) of the runs from `KRelX`-related states, if the
delivery decision forwards the output of the copy, then the functionality is unchanged, the keys
of the left state are those of the functionality and the copy keeps the link. -/
theorem ik_keyFacts_noComp {S : Type}
    (O : S → HQ IKName HLab (IH W) (Unit ⊕ ℕ) W A Hs Sec →
      PMF (HA IKName (IH W) (W ⊕ Option Sc) A Hs Sec × S))
    (O' : (gksSplit I ikSpec.keyNames).State → HQ IKName HLab (IH W) (Unit ⊕ ℕ) W A Hs Sec →
      PMF (HA IKName (IH W) (W ⊕ Option Sc) A Hs Sec × (gksSplit I ikSpec.keyNames).State))
    (a : IKEv W Sec) (x : Inst) (hdel : (ikHooks (A := A) (Sc := Sc)).deliverAt a = some x)
    (st : IKSt W A Sec × (gksSplit I ikSpec.keyNames).State)
    (y : SimSt I ikSpec.keyNames (σ := IKSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec))
    (hR : KRelX I ikSpec.keyNames ikHooks () IKEq (TRT I ikSpec.keyNames) (IKInv imp) st y)
    (g : S) (g' : (gksSplit I ikSpec.keyNames).State)
    (r : (IKSt W A Sec × (HOut (Sec × Sec) ⊕ IKOut Sc W Sec)) × S)
    (q : (IKSt W A Sec × (HOut (Sec × Sec) ⊕ IKOut Sc W Sec)) × (gksSplit I ikSpec.keyNames).State)
    (hr : r ∈ (OracleAdv.run O
      (((ikProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0).step true st.1
        (.inr a)).toAdv Al) g).support)
    (hq : q ∈ (OracleAdv.run O'
      (((ikProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0).step true y.1.1
        (.inr a)).toAdv Al) g').support)
    (hrq : IKEq r.1.1 q.1.1) (kf : Sec × Sec)
    (hn : ∀ e, (deliverG IKSt.st IKSt.done y.1.1 q.1.1 x
      (advOut (ikHooks (A := A) (Sc := Sc)).ack q.1.2)).2 ≠ .inl e) :
    (delivNextG I ikSpec.keyNames ikHooks imp kf y x q).2.2 = y.2 ∧
      KeyEq (ikHooks (A := A) (Sc := Sc)) r.1.1 y.2 ∧ IKInv imp q.1.1 y.2 := by
  have hqF : IKFrame y.1.1 x q.1.1 := run_ikFrame Tp a0 Al O' a x hdel y.1.1 g' q hq
  obtain ⟨hq1, hq2⟩ := ikFrame_of_inr hqF hn
  refine ⟨?_, ?_, ?_⟩
  · unfold delivNextG simNextG
    split
    · rename_i e he
      exact absurd he (hn e)
    · rfl
  · rcases run_ikFrame Tp a0 Al O a x hdel st.1 g r hr with h1 | ⟨r0, kk, d, s', h0, hk, hs', he⟩
    · intro z
      show keyOf r.1.1.st z = keyOf y.2 z
      rw [h1.1]
      exact hR.key z
    · exfalso
      have hr0 : s'.st.recs x = some r0 := by rw [hs']; exact h0
      have e1 := eraseSt_recs hrq.st x
      have e2 := eraseSt_recs hR.base.seq.st x
      rw [he, recs_ikSetKey_self hr0, hq1] at e1
      rw [h0, ← e1] at e2
      simp [eraseRec, hk] at e2
  · unfold IKInv
    rw [hq1, hq2]
    exact hR.base.inv

variable (k : (gksSplit I ikSpec.keyNames).Key)

/-- **The obligation of Noise IK at `recv1`, `recv2` for `KRelX ∧ J`**, from the key facts at the
outcomes at which the copy completes the session (`hExpC`, `hFresh C`) and the preservation of
`J` at the outcomes at which it completes nothing (`hJn`); at the latter the keys and the link are
`ik_keyFacts_noComp`. -/
theorem ik_hdJ (hu : I.u = PMF.uniformFintype Sec) (hG : I.G = ikSpec.graph)
    (J : IKSt W A Sec × (gksSplit I ikSpec.keyNames).State →
      SimSt I ikSpec.keyNames (σ := IKSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec) → Prop)
    (bad : SimSt I ikSpec.keyNames (σ := IKSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec) →
      HEv ⊕ IKEv W Sec → (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) ×
        (SimSt I ikSpec.keyNames (σ := IKSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec)) →
          Prop)
    [∀ s d x, Decidable (bad s d x)] (a : IKEv W Sec) (x : Inst)
    (hdel : (ikHooks (A := A) (Sc := Sc)).deliverAt a = some x)
    (hJn : ∀ st y, KRelX I ikSpec.keyNames ikHooks k IKEq (TRT I ikSpec.keyNames) (IKInv imp)
        st y → J st y → ∀ (p p' : IKName → Option Sec) kf r q,
        r ∈ (OracleAdv.run (ovTop I ikSpec.keyNames p)
          (((ikProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0).step true st.1
            (.inr a)).toAdv Al) st.2).support →
        q ∈ (OracleAdv.run (ovTop I ikSpec.keyNames p')
          (((ikProt Tp a0).step true y.1.1 (.inr a)).toAdv Al) y.1.2.1.2).support →
        IKEq r.1.1 q.1.1 → r.1.2 = q.1.2 → TRT I ikSpec.keyNames r.2 q.2 →
        (∀ e, (deliverG IKSt.st IKSt.done y.1.1 q.1.1 x
          (advOut (ikHooks (A := A) (Sc := Sc)).ack q.1.2)).2 ≠ .inl e) →
        J (r.1.1, r.2) (delivNextG I ikSpec.keyNames ikHooks imp kf y x q).2)
    (hExpC : ∀ st y, KRelX I ikSpec.keyNames ikHooks k IKEq (TRT I ikSpec.keyNames) (IKInv imp)
        st y → J st y →
      (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w kf r q,
        r ∈ (OracleAdv.run (ovTop I ikSpec.keyNames (ikPOf w))
          (((ikProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0).step true st.1
            (.inr a)).toAdv Al) st.2).support →
        q ∈ (OracleAdv.run (ovTop I ikSpec.keyNames (ikPOf w))
          (((ikProt Tp a0).step true y.1.1 (.inr a)).toAdv Al) y.1.2.1.2).support →
        IKEq r.1.1 q.1.1 → r.1.2 = q.1.2 → TRT I ikSpec.keyNames r.2 q.2 →
        (∃ e, (deliverG IKSt.st IKSt.done y.1.1 q.1.1 x
          (advOut (ikHooks (A := A) (Sc := Sc)).ack q.1.2)).2 = .inl e) →
        bad y (.inr a) (delivNextG I ikSpec.keyNames ikHooks imp kf y x q) ∨
          (KeyEq (ikHooks (A := A) (Sc := Sc)) r.1.1
              (delivNextG I ikSpec.keyNames ikHooks imp kf y x q).2.2 ∧
            IKInv imp q.1.1 (delivNextG I ikSpec.keyNames ikHooks imp kf y x q).2.2 ∧
            J (r.1.1, r.2) (delivNextG I ikSpec.keyNames ikHooks imp kf y x q).2))
    (hFreshC : ∀ st y, KRelX I ikSpec.keyNames ikHooks k IKEq (TRT I ikSpec.keyNames) (IKInv imp)
        st y → J st y →
      ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r q,
        r ∈ (OracleAdv.run (ovTop I ikSpec.keyNames (ikPOf w))
          (((ikProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0).step true st.1
            (.inr a)).toAdv Al) st.2).support →
        q ∈ (OracleAdv.run (ovTop I ikSpec.keyNames (fun _ => none))
          (((ikProt Tp a0).step true y.1.1 (.inr a)).toAdv Al) y.1.2.1.2).support →
        IKEq r.1.1 q.1.1 → r.1.2 = q.1.2 → TRT I ikSpec.keyNames r.2 q.2 →
        (∃ e, (deliverG IKSt.st IKSt.done y.1.1 q.1.1 x
          (advOut (ikHooks (A := A) (Sc := Sc)).ack q.1.2)).2 = .inl e) →
        bad y (.inr a) (delivNextG I ikSpec.keyNames ikHooks imp w y x q) ∨
          (KeyEq (ikHooks (A := A) (Sc := Sc)) r.1.1
              (delivNextG I ikSpec.keyNames ikHooks imp w y x q).2.2 ∧
            IKInv imp q.1.1 (delivNextG I ikSpec.keyNames ikHooks imp w y x q).2.2 ∧
            J (r.1.1, r.2) (delivNextG I ikSpec.keyNames ikHooks imp w y x q).2)) :
    CoupleAtG (fun u v => KRelX I ikSpec.keyNames ikHooks k IKEq (TRT I ikSpec.keyNames)
        (IKInv imp) u v ∧ J u v)
      (ostOverG (ikProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0) Al
        (gksSplit I ikSpec.keyNames) true k)
      (simOrcG I ikSpec.keyNames (ikProt Tp a0) Al ikHooks imp) bad (.inr a) := by
  obtain rfl : k = () := rfl
  have hP : ∀ s, ∀ m ∈ ikSpec.keyNames, UsesOnce (nuL m) false
      (((ikProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0).step true s
        (.inr a)).toAdv Al) := by
    intro s
    cases a with
    | idle => simp [ikHooks] at hdel
    | poll => simp [ikHooks] at hdel
    | pub _ => simp [ikHooks] at hdel
    | corrupt _ => simp [ikHooks] at hdel
    | send1 _ _ => simp [ikHooks] at hdel
    | recv1 sid pid E S c₁ c₂ => exact usesOnce_ikStep_recv1 Al Tp a0 s sid pid E S c₁ c₂
    | recv2 sid pid E c => exact usesOnce_ikStep_recv2 Al Tp a0 s sid pid E c
  have noC : ∀ st y, KRelX I ikSpec.keyNames ikHooks () IKEq (TRT I ikSpec.keyNames) (IKInv imp)
      st y → J st y → ∀ (p p' : IKName → Option Sec) kf r q,
      r ∈ (OracleAdv.run (ovTop I ikSpec.keyNames p)
        (((ikProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0).step true st.1
          (.inr a)).toAdv Al) st.2).support →
      q ∈ (OracleAdv.run (ovTop I ikSpec.keyNames p')
        (((ikProt Tp a0).step true y.1.1 (.inr a)).toAdv Al) y.1.2.1.2).support →
      IKEq r.1.1 q.1.1 → r.1.2 = q.1.2 → TRT I ikSpec.keyNames r.2 q.2 →
      ¬ (∃ e, (deliverG IKSt.st IKSt.done y.1.1 q.1.1 x
        (advOut (ikHooks (A := A) (Sc := Sc)).ack q.1.2)).2 = .inl e) →
      KeyEq (ikHooks (A := A) (Sc := Sc)) r.1.1
          (delivNextG I ikSpec.keyNames ikHooks imp kf y x q).2.2 ∧
        IKInv imp q.1.1 (delivNextG I ikSpec.keyNames ikHooks imp kf y x q).2.2 ∧
        J (r.1.1, r.2) (delivNextG I ikSpec.keyNames ikHooks imp kf y x q).2 := by
    intro st y hR hJ p p' kf r q hr hq h1 h2 h3 hc
    have hn : ∀ e, (deliverG IKSt.st IKSt.done y.1.1 q.1.1 x
        (advOut (ikHooks (A := A) (Sc := Sc)).ack q.1.2)).2 ≠ .inl e := fun e he => hc ⟨e, he⟩
    obtain ⟨e1, e2, e3⟩ := ik_keyFacts_noComp Tp a0 I Al imp _ _ a x hdel st y hR st.2 y.1.2.1.2
      r q hr hq h1 kf hn
    refine ⟨?_, ?_, hJn st y hR hJ p p' kf r q hr hq h1 h2 h3 hn⟩
    · rw [e1]; exact e2
    · rw [e1]; exact e3
  refine coupleAtG_delivXJ I ikSpec.keyNames (ikProt Tp a0) Al ikHooks imp
    (KSSpec.keyNames_nodup ikSpec_wf) (fun m hm => hG ▸ KSSpec.derived_of_key ikSpec_wf hm)
    ikPOf (by rw [hu]; exact ik_pOf_uniform) ikPOf_off () IKEq (IKInv imp) J bad a x hdel hP
    (fun p p' hp hp' s s' g g' hs hg => ik_run_relT Tp a0 I Al hG p p' hp hp' a s s' g g' hs hg)
    (fun p s g => ik_adv_outO Tp a0 Al _ a s g) ?_ ?_
  · intro st y hR hJ hx w kf r q hr hq h1 h2 h3
    by_cases hc : ∃ e, (deliverG IKSt.st IKSt.done y.1.1 q.1.1 x
        (advOut (ikHooks (A := A) (Sc := Sc)).ack q.1.2)).2 = .inl e
    · exact hExpC st y hR hJ hx w kf r q hr hq h1 h2 h3 hc
    · exact Or.inr (noC st y hR hJ _ _ kf r q hr hq h1 h2 h3 hc)
  · intro st y hR hJ hx w r q hr hq h1 h2 h3
    by_cases hc : ∃ e, (deliverG IKSt.st IKSt.done y.1.1 q.1.1 x
        (advOut (ikHooks (A := A) (Sc := Sc)).ack q.1.2)).2 = .inl e
    · exact hFreshC st y hR hJ hx w r q hr hq h1 h2 h3 hc
    · exact Or.inr (noC st y hR hJ _ _ w r q hr hq h1 h2 h3 hc)

/-- **The gap of Noise IK from the key facts at the completing outcomes.** For the relation
`KRelX ∧ J` (states equal up to the key values, `TRT`-related game states, the link, the keys of
the functionality on the left, and an invariant `J`), the distance between Noise IK over the split
copy and the flagged simulated world is at most any bound `ε` on the flag, when `J` is kept at the
events that complete nothing (`hJq`, `hJh`, `hJn`) and, at the outcomes of `recv1`, `recv2` at
which the copy completes the session, the flag is set or the keys agree and the link and `J` hold
after the step (`hExpC` for an exposed session, `hFreshC` otherwise). -/
theorem ik_gap_le_of_compFactsJ {α : Type} (hu : I.u = PMF.uniformFintype Sec)
    (hG : I.G = ikSpec.graph)
    (J : IKSt W A Sec × (gksSplit I ikSpec.keyNames).State →
      SimSt I ikSpec.keyNames (σ := IKSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec) → Prop)
    (bad : SimSt I ikSpec.keyNames (σ := IKSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec) →
      HEv ⊕ IKEv W Sec → (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) ×
        (SimSt I ikSpec.keyNames (σ := IKSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec)) →
          Prop)
    [∀ s d x, Decidable (bad s d x)]
    (hJq : ∀ a, (ikHooks (A := A) (Sc := Sc)).deliverAt a = none → ∀ s₁ s₂,
      KRelX I ikSpec.keyNames ikHooks k IKEq (TRT I ikSpec.keyNames) (IKInv imp) s₁ s₂ →
      J s₁ s₂ → ∀ x ∈ (ostOverG (ikProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig)
          Tp a0) Al (gksSplit I ikSpec.keyNames) true k s₁ (.inr a)).support,
        ∀ z ∈ (simOrcG I ikSpec.keyNames (ikProt Tp a0) Al ikHooks imp s₂ (.inr a)).support,
          ¬ bad s₂ (.inr a) z → x.1 = z.1 →
          KRelX I ikSpec.keyNames ikHooks k IKEq (TRT I ikSpec.keyNames) (IKInv imp) x.2 z.2 →
            J x.2 z.2)
    (hJh : ∀ h s₁ s₂,
      KRelX I ikSpec.keyNames ikHooks k IKEq (TRT I ikSpec.keyNames) (IKInv imp) s₁ s₂ →
      J s₁ s₂ → ∀ x ∈ (ostOverG (ikProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig)
          Tp a0) Al (gksSplit I ikSpec.keyNames) true k s₁ (.inl h)).support,
        ∀ z ∈ (simOrcG I ikSpec.keyNames (ikProt Tp a0) Al ikHooks imp s₂ (.inl h)).support,
          ¬ bad s₂ (.inl h) z → x.1 = z.1 →
          KRelX I ikSpec.keyNames ikHooks k IKEq (TRT I ikSpec.keyNames) (IKInv imp) x.2 z.2 →
            J x.2 z.2)
    (hJn : ∀ a x, (ikHooks (A := A) (Sc := Sc)).deliverAt a = some x → ∀ st y,
      KRelX I ikSpec.keyNames ikHooks k IKEq (TRT I ikSpec.keyNames) (IKInv imp) st y →
      J st y → ∀ (p p' : IKName → Option Sec) kf r q,
        r ∈ (OracleAdv.run (ovTop I ikSpec.keyNames p)
          (((ikProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0).step true st.1
            (.inr a)).toAdv Al) st.2).support →
        q ∈ (OracleAdv.run (ovTop I ikSpec.keyNames p')
          (((ikProt Tp a0).step true y.1.1 (.inr a)).toAdv Al) y.1.2.1.2).support →
        IKEq r.1.1 q.1.1 → r.1.2 = q.1.2 → TRT I ikSpec.keyNames r.2 q.2 →
        (∀ e, (deliverG IKSt.st IKSt.done y.1.1 q.1.1 x
          (advOut (ikHooks (A := A) (Sc := Sc)).ack q.1.2)).2 ≠ .inl e) →
        J (r.1.1, r.2) (delivNextG I ikSpec.keyNames ikHooks imp kf y x q).2)
    (hExpC : ∀ a x, (ikHooks (A := A) (Sc := Sc)).deliverAt a = some x → ∀ st y,
      KRelX I ikSpec.keyNames ikHooks k IKEq (TRT I ikSpec.keyNames) (IKInv imp) st y →
      J st y → (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w kf r q,
        r ∈ (OracleAdv.run (ovTop I ikSpec.keyNames (ikPOf w))
          (((ikProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0).step true st.1
            (.inr a)).toAdv Al) st.2).support →
        q ∈ (OracleAdv.run (ovTop I ikSpec.keyNames (ikPOf w))
          (((ikProt Tp a0).step true y.1.1 (.inr a)).toAdv Al) y.1.2.1.2).support →
        IKEq r.1.1 q.1.1 → r.1.2 = q.1.2 → TRT I ikSpec.keyNames r.2 q.2 →
        (∃ e, (deliverG IKSt.st IKSt.done y.1.1 q.1.1 x
          (advOut (ikHooks (A := A) (Sc := Sc)).ack q.1.2)).2 = .inl e) →
        bad y (.inr a) (delivNextG I ikSpec.keyNames ikHooks imp kf y x q) ∨
          (KeyEq (ikHooks (A := A) (Sc := Sc)) r.1.1
              (delivNextG I ikSpec.keyNames ikHooks imp kf y x q).2.2 ∧
            IKInv imp q.1.1 (delivNextG I ikSpec.keyNames ikHooks imp kf y x q).2.2 ∧
            J (r.1.1, r.2) (delivNextG I ikSpec.keyNames ikHooks imp kf y x q).2))
    (hFreshC : ∀ a x, (ikHooks (A := A) (Sc := Sc)).deliverAt a = some x → ∀ st y,
      KRelX I ikSpec.keyNames ikHooks k IKEq (TRT I ikSpec.keyNames) (IKInv imp) st y →
      J st y → ¬ (∃ rr, y.1.1.st.recs x = some rr ∧ Exposed y.1.1.st x rr) →
      ∀ w r q,
        r ∈ (OracleAdv.run (ovTop I ikSpec.keyNames (ikPOf w))
          (((ikProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK) (Sig := Sig) Tp a0).step true st.1
            (.inr a)).toAdv Al) st.2).support →
        q ∈ (OracleAdv.run (ovTop I ikSpec.keyNames (fun _ => none))
          (((ikProt Tp a0).step true y.1.1 (.inr a)).toAdv Al) y.1.2.1.2).support →
        IKEq r.1.1 q.1.1 → r.1.2 = q.1.2 → TRT I ikSpec.keyNames r.2 q.2 →
        (∃ e, (deliverG IKSt.st IKSt.done y.1.1 q.1.1 x
          (advOut (ikHooks (A := A) (Sc := Sc)).ack q.1.2)).2 = .inl e) →
        bad y (.inr a) (delivNextG I ikSpec.keyNames ikHooks imp w y x q) ∨
          (KeyEq (ikHooks (A := A) (Sc := Sc)) r.1.1
              (delivNextG I ikSpec.keyNames ikHooks imp w y x q).2.2 ∧
            IKInv imp q.1.1 (delivNextG I ikSpec.keyNames ikHooks imp w y x q).2.2 ∧
            J (r.1.1, r.2) (delivNextG I ikSpec.keyNames ikHooks imp w y x q).2))
    (B : OracleAdv (HEv ⊕ IKEv W Sec) (HOut (Sec × Sec) ⊕ IKOut Sc W Sec) α)
    (s₁ : IKSt W A Sec × (gksSplit I ikSpec.keyNames).State)
    (s₂ : SimSt I ikSpec.keyNames (σ := IKSt W A Sec) (Oa := IKOut Sc W Sec) × St (Sec × Sec))
    (h0 : KRelX I ikSpec.keyNames ikHooks k IKEq (TRT I ikSpec.keyNames) (IKInv imp) s₁ s₂ ∧
      J s₁ s₂) (Ev : Set α) (ε : ENNReal)
    (hflag : (OracleAdv.run (OracleAdv.flagWhen bad
      (simOrcG I ikSpec.keyNames (ikProt Tp a0) Al ikHooks imp)) B (s₂, false)).toOuterMeasure
        {y | y.2.2 = true} ≤ ε) :
    absDiff ((OracleAdv.run (ostOverG (ikProt (Sc := Sc) (Hs := Hs) (VK := VK) (SK := SK)
        (Sig := Sig) Tp a0) Al (gksSplit I ikSpec.keyNames) true k) B s₁).toOuterMeasure
          {x | x.1 ∈ Ev})
      ((OracleAdv.run (OracleAdv.flagWhen bad
        (simOrcG I ikSpec.keyNames (ikProt Tp a0) Al ikHooks imp)) B (s₂, false)).toOuterMeasure
          {x | x.1 ∈ Ev}) ≤ ε :=
  gap_le_of_obligationsXJ I ikSpec.keyNames (ikProt Tp a0) Al ikHooks imp k IKEq
    (TRT I ikSpec.keyNames) (IKInv imp) J bad (fun a ha => ik_quietObT Tp a0 I Al imp k hG a ha)
    (fun h => ik_honObT Tp a0 I Al imp k h) hJq hJh
    (fun a x hdel => ik_hdJ Tp a0 I Al imp k hu hG J bad a x hdel (hJn a x hdel) (hExpC a x hdel)
      (hFreshC a x hdel)) B s₁ s₂ h0 Ev ε hflag

end NoComp

end CatCrypt.Crypto.AKE.KSGen
