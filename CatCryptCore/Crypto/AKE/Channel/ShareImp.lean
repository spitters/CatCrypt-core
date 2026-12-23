/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SignalStackShared

/-!
# The transcript functionality under an impersonation predicate

The memo of the transcript functionality keeps a shadow of the state of the key functionality
below it. Under an impersonation predicate `imp` the shadow advances by `wNextImp imp sp`, so that
an `impersonate` event that takes effect below takes effect in the shadow. The transcript
functionality under `imp` is the memo over `F_SCImpK imp`.

The sharing layer keys one transcript per context and session key. A context that holds a
completed session and a compromised session with one key (`Mixed`) reads one transcript in the
real stack and two in the memo. The hop from the sharing layer to the memo is therefore stated
up to the flag `mixedB` on the state of the key functionality, at the grade of the collisions of
fresh keys. It needs no condition on corruptions: a simulator that forwards the honest port
(`FwdHon`) suffices.

## Main definitions

- `memoPreImp`, `linkMemoImp`, `F_SC₁ImpK`, `F_SC₁Imp`: the memo and the transcript functionality
  under an impersonation predicate.
- `memoBoundImp`: the bound of the memo hop.
- `FwdHon`: a simulator that forwards honest events and calls none on an adversary event.
- `RelBImp`: the relation of the two stacks over the relation `RelFImp` of the sharing layer and
  the memo without a condition on corruptions (`SignalStackShared`).

## Main results

- `indist_of_couplingApprox_upto_bad`: a graded coupling of one activation up to a bad flag
  bounds the distinguishing gap by the grade times the number of activations plus the
  probability of the flag.
- `shareStackImp_step_couple`: one activation of the two stacks under `imp`, up to `mixedB`.
- `memoImp_indist`: the memo under `imp` over `FRImp imp sp.fresh` is indistinguishable from
  `F_SC₁ImpK imp`.
- `shareStackImp_indist`: sharing by key against sharing by link, up to `mixedB`.
- `shareStackImp_realizes_FSC₁_of`: key exchange, then sharing layer, realizes `F_SC₁ImpK imp`.

References: R. Canetti, P. Jain, M. Swanberg, M. Varia, *Universally composable end-to-end secure
messaging*, CRYPTO 2022, Figures 3 and 4; R. Canetti, H. Krawczyk, *Universally composable
notions of key exchange and secure channels*, Eurocrypt 2002, Section 2.5.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCChanSMTLS

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Relational
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.Messaging.SignalStackUC CatCrypt.Crypto.Messaging.SignalStackShared
open CatCrypt.Crypto.UCCoupling
open CatCrypt.Crypto.PAKE.CPaceSquare (PureNF pureNF_pure PureNF.map PureNF.bind withSub_pureNF
  pureNF_sample)
open CatCrypt.Crypto.AKE.X3DHSquare (FEv FOut subView)
open PubView (eqView)
open scoped ENNReal

/-! ## 1. The memo under an impersonation predicate -/

section Memo

variable {K V Ks D : Type} [Inhabited K] [Inhabited Ks]

/-- The memo before a call at the split `sp` under the impersonation predicate `imp`: as
`memoPreK sp`, with the shadow advanced by `wNextImp imp sp`. -/
def memoPreImp (imp : Rec K → Bool) (sp : KeySplit K Ks D) (m : MemoSt K V)
    (e : HEv ⊕ AEv K) : MemoSt K V × (HEv ⊕ AEv K) :=
  match e with
  | .inl (.getKey sid pid) =>
    match m.look (sid, pid) with
    | some v => ({ m with pend := .hit v :: m.pend }, .inr .idle)
    | none => ({ m with
        sh := wNextImp imp sp m.sh e (sp.ph (propOf e)),
        pend := m.pendOf (sid, pid) :: m.pend }, e)
  | _ => ({ m with sh := wNextImp imp sp m.sh e (sp.ph (propOf e)), pend := .pass :: m.pend }, e)

/-- At an honest event the memo under `imp` is the memo `memoPreK`: the shadow of an honest event
does not read the predicate. -/
theorem memoPreImp_inl (imp : Rec K → Bool) (sp : KeySplit K Ks D) (m : MemoSt K V) (e : HEv) :
    memoPreImp imp sp m (.inl e) = memoPreK sp m (.inl e) := by
  cases e <;> rfl

/-- **The memo of the ideal functionality at the split `sp` under the impersonation predicate
`imp`**: `linkMemoK sp` with the shadow of the hybrid worlds under `imp`. -/
noncomputable def linkMemoImp (imp : Rec K → Bool) (sp : KeySplit K Ks D) :
    Hybrid (MemoSt K V) (HEv ⊕ AEv K) (HOut V ⊕ AOut) (HEv ⊕ AEv K) (HOut V ⊕ AOut) where
  init := MemoSt.init
  pre m e := SPComp.pure (memoPreImp imp sp m e)
  post m o := SPComp.pure (memoPost m o)
  pre_noFail _ _ := SPComp.pure_noFail _
  post_noFail _ _ := SPComp.pure_noFail _

/-- **The transcript functionality with a datum and an impersonation predicate `F_SC₁ImpK`**: the
view functionality `F_SCImpK imp sp realV idealD` behind the memo `linkMemoImp imp sp`. A
session compromised by `impersonate` reads the real transcript of its context and adversary key,
once per context and key. -/
noncomputable def F_SC₁ImpK (imp : Rec K → Bool) (sp : KeySplit K Ks D) (realV : K → SPComp V)
    (idealD : D → SPComp V) : Sys (MemoSt K V × St K) (HEv ⊕ AEv K) (HOut V ⊕ AOut) :=
  (linkMemoImp (K := K) (V := V) imp sp).withSub (F_SCImpK imp sp realV idealD)

/-- **The transcript functionality with an impersonation predicate `F_SC₁Imp`**: `F_SC₁ImpK` at
the split without a datum. -/
noncomputable def F_SC₁Imp (imp : Rec K → Bool) (realV : K → SPComp V) (idealV : SPComp V) :
    Sys (MemoSt K V × St K) (HEv ⊕ AEv K) (HOut V ⊕ AOut) :=
  F_SC₁ImpK imp (KeySplit.trivial K) realV fun _ => idealV

/-- The memo under `imp` over a system idle at the idle event is idle at the idle event. -/
theorem linkMemoImp_idleAt (imp : Rec K → Bool) (sp : KeySplit K Ks D) {τ : Type}
    {X : Sys τ (HEv ⊕ AEv K) (HOut V ⊕ AOut)}
    (hX : MultiHybrid.IdleAt X (.inr .idle) (.inr .ack)) :
    MultiHybrid.IdleAt ((linkMemoImp (K := K) (V := V) imp sp).withSub X) (.inr .idle)
      (.inr .ack) :=
  fun t => by
    have hw : ∀ (w : WSt K) (kf : K), wNextImp imp sp w (.inr .idle) kf = w := fun _ _ => rfl
    simp only [Hybrid.withSub, linkMemoImp, memoPreImp, hX t.2, SPComp.pure_bind, memoPost, hw]

/-- `F_SC₁ImpK` is idle at the idle event of the adversary. -/
theorem F_SC₁ImpK_idleAt (imp : Rec K → Bool) (sp : KeySplit K Ks D) (realV : K → SPComp V)
    (idealD : D → SPComp V) :
    MultiHybrid.IdleAt (F_SC₁ImpK imp sp realV idealD) (.inr .idle) (.inr .ack) :=
  linkMemoImp_idleAt imp sp (F_SCImpK_idleAt imp sp realV idealD)

end Memo

/-! ## 2. The memo under `imp` reads each key index once -/

section MemoWorld

variable {K V Ks D : Type} [Inhabited K] [Inhabited Ks] (sp : KeySplit K Ks D)
  (fr : K → SPComp K) (realV : K → SPComp V) (idealD : D → SPComp V)

omit [Inhabited K] in
/-- The fields of the next state of a hybrid world under `imp` other than the keys depend on the
fields of the state other than the keys. -/
theorem wNextImp_fields (imp : Rec K → Bool) {a b : WSt K} (hst : a.st = b.st)
    (hix : a.ix = b.ix) (hs : a.steps = b.steps) (hrd : a.rd = b.rd) (e : HEv ⊕ AEv K)
    (k k' : K) :
    (wNextImp imp sp a e k).st = (wNextImp imp sp b e k').st ∧
      (wNextImp imp sp a e k).ix = (wNextImp imp sp b e k').ix ∧
      (wNextImp imp sp a e k).steps = (wNextImp imp sp b e k').steps ∧
      (wNextImp imp sp a e k).rd = (wNextImp imp sp b e k').rd := by
  obtain ⟨ast, aix, as, ard, akv⟩ := a
  obtain ⟨bst, bix, bs, brd, bkv⟩ := b
  simp only at hst hix hs hrd
  subst hst hix hs hrd
  refine ⟨rfl, ?_, rfl, ?_⟩
  · rcases e with _ | (_ | _ | _ | _ | _ | _) <;> rfl
  · rcases e with (_ | _) | _ <;> rfl

/-- A `getKey` of a session with a key gives a transcript in a hybrid world under `imp`. -/
theorem world_getKey_outImp (imp : Rec K → Bool) {i : ℕ} {cre : K → SPComp K}
    {rd1 rd2 : K → SPComp V} {w : WSt K} {x : Inst} {r : Rec K} {k : K}
    (hx : w.st.recs x = some r) (hk : r.key = some k) {q : WSt K × (HOut V ⊕ AOut)}
    (hq : IsOutcome ((worldImp sp imp fr realV idealD i cre rd1 rd2).step w
      (.inl (.getKey x.1 x.2))) q) :
    ∃ v, q.2 = .inl (.key (some v)) := by
  simp only [worldImp, wDrawK, isNewKey, Bool.false_eq_true, ite_false, SPComp.pure_bind, wOutK,
    Messaging.SignalStackUC.chanOut, hx, hk] at hq
  simp only [isOutcome_map_iff] at hq
  obtain ⟨o, ⟨o', ⟨v, _, rfl⟩, rfl⟩, rfl⟩ := hq
  exact ⟨v, rfl⟩

/-- The memo under `imp` over a hybrid world under `imp` keeps the invariant `MemoInvK sp`, for
kernels that keep the stand-in of the proposal. -/
theorem memoInv_stepImp (imp : Rec K → Bool)
    (hfr : ∀ p kf, IsOutcome (fr p) kf → sp.ph kf = sp.ph p)
    {cre : K → SPComp K} (hcre : ∀ p kf, IsOutcome (cre p) kf → sp.ph kf = sp.ph p) (i : ℕ)
    (rd1 rd2 : K → SPComp V) {p : MemoSt K V × WSt K} (hp : MemoInvK sp p) (e : HEv ⊕ AEv K)
    {q : (MemoSt K V × WSt K) × (HOut V ⊕ AOut)}
    (hq : IsOutcome (((linkMemoImp (K := K) (V := V) imp sp).withSub
      (worldImp sp imp fr realV idealD i cre rd1 rd2)).step p e) q) :
    MemoInvK sp q.1 := by
  obtain ⟨m, w⟩ := p
  obtain ⟨hpd, hst, hix, hs, hrd, hw, hle, htl⟩ := hp
  simp only at hpd hst hix hs hrd hw hle htl
  simp only [Hybrid.withSub, linkMemoImp, SPComp.pure_bind] at hq
  obtain ⟨q', hq', hqq⟩ := isOutcome_bind hq
  rw [← isOutcome_pure hqq]
  have hwI : WInvK sp q'.1 := world_invK sp fr realV idealD hfr hcre hw hq'
  obtain ⟨kf, -, hq1⟩ := world_outcomeK sp fr realV idealD hq'
  change q'.1 = wNextImp imp sp w _ kf at hq1
  have hrdq := world_rdK sp fr realV idealD hq'
  rcases e with (⟨sid, pid, peer, role⟩ | ⟨sid, pid⟩) | a
  · have hf := wNextImp_fields sp imp hst hix hs hrd (.inl (.newSession sid pid peer role))
      (sp.ph (propOf (.inl (.newSession sid pid peer role)))) kf
    simp only [memoPreImp, memoPost, hpd] at hq1 hrdq ⊢
    rw [← hq1] at hf
    exact ⟨rfl, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, hwI, fun j => by rw [hrdq]; exact hle j,
      fun j => by rw [hrdq]; exact htl j⟩
  · cases hlk : m.look (sid, pid) with
    | some v =>
      simp only [memoPreImp, hlk] at hq' ⊢
      rw [world_idleAtK sp fr realV idealD i cre rd1 rd2 w] at hq'
      obtain rfl := isOutcome_pure hq'
      simp only [memoPost, hpd]
      exact ⟨rfl, hst, hix, hs, hrd, hw, hle, htl⟩
    | none =>
      have hf := wNextImp_fields sp imp hst hix hs hrd (.inl (.getKey sid pid))
        (sp.ph (propOf (.inl (.getKey sid pid)))) kf
      simp only [memoPreImp, hlk] at hq1 hrdq hq' ⊢
      rw [← hq1] at hf
      cases hj : w.ix (sid, pid) with
      | none =>
        have hrd' : q'.1.rd = w.rd := by rw [hrdq]; simp [rdNext, hj]
        have hpne : ∀ j, m.pendOf (sid, pid) ≠ .link j := fun j h => by
          simp only [MemoSt.pendOf, hix, hj] at h
          split at h <;> (try split at h) <;> simp at h
        obtain ⟨h3, h2, h1⟩ := memoPost_cons (m := { m with
          sh := wNextImp imp sp m.sh (.inl (.getKey sid pid))
            (sp.ph (propOf (.inl (.getKey sid pid)))),
          pend := m.pendOf (sid, pid) :: m.pend }) q'.2 rfl
        refine ⟨by rw [h2, hpd], ?_, ?_, ?_, ?_, hwI, fun j => by rw [hrd']; exact hle j,
          fun j hj' => by rw [h1 hpne]; exact htl j (by rw [← hrd']; exact hj')⟩
        · rw [h3]; exact hf.1
        · rw [h3]; exact hf.2.1
        · rw [h3]; exact hf.2.2.1
        · rw [h3]; exact hf.2.2.2
      | some j =>
        obtain ⟨-, r, hr, hc⟩ := hw.1 _ j hj
        obtain ⟨j', hj', hk⟩ := hw.2 _ r hr hc
        rw [hj] at hj'
        obtain rfl : j = j' := Option.some.inj hj'
        have hlt : m.tl j = none := by
          simp only [MemoSt.look, hst, hr, hk, hix, hj] at hlk
          exact hlk
        have h0 : w.rd j = 0 := by
          have := hle j
          have h1 : w.rd j ≠ 1 := fun h => by simpa [hlt] using htl j h
          omega
        have hrd' : q'.1.rd = Function.update w.rd j 1 := by
          rw [hrdq]; simp [rdNext, hj, h0]
        obtain ⟨v, hv⟩ := world_getKey_outImp sp fr realV idealD imp (x := (sid, pid)) hr hk hq'
        have hpe : m.pendOf (sid, pid) = .link j := by
          simp [MemoSt.pendOf, hst, hr, hk, hix, hj]
        simp only [hpe, hv, memoPost, hpd]
        refine ⟨rfl, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, hwI, fun j' => ?_, fun j' hj' => ?_⟩
        · rw [hrd']
          by_cases h : j' = j
          · subst h; simp
          · rw [Function.update_of_ne h]; exact hle j'
        · by_cases h : j' = j
          · subst h; simp
          · change (Function.update m.tl j (some v) j').isSome = true
            rw [Function.update_of_ne h]
            change q'.1.rd j' = 1 at hj'
            rw [hrd', Function.update_of_ne h] at hj'
            exact htl j' hj'
  · have hpre : memoPreImp imp sp m (.inr a) = ({ m with
        sh := wNextImp imp sp m.sh (.inr a) (sp.ph (propOf (.inr a))), pend := .pass :: m.pend },
        .inr a) := by
      cases a <;> rfl
    have hf := wNextImp_fields sp imp hst hix hs hrd (.inr a) (sp.ph (propOf (.inr a))) kf
    rw [hpre] at hq1 hrdq ⊢
    simp only [memoPost, hpd]
    rw [← hq1] at hf
    exact ⟨rfl, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, hwI, fun j => by rw [hrdq]; exact hle j,
      fun j => by rw [hrdq]; exact htl j⟩

/-- **The memo under `imp` reads each key index of a hybrid world under `imp` at most once.** -/
theorem prBad_worldImp_memo (imp : Rec K → Bool)
    (hfr : ∀ p kf, IsOutcome (fr p) kf → sp.ph kf = sp.ph p)
    {cre : K → SPComp K} (hcre : ∀ p kf, IsOutcome (cre p) kf → sp.ph kf = sp.ph p) (i : ℕ)
    (rd1 rd2 : K → SPComp V) {ζ : Type} (Z : Env (Strat ζ (HEv ⊕ AEv K) (HOut V ⊕ AOut)) ζ) :
    prBad (worldImp sp imp fr realV idealD i cre rd1 rd2) (reuse i)
      ((linkMemoImp (K := K) (V := V) imp sp).reduceEnv Z) = 0 := by
  rw [prBad_reduceEnv]
  refine prBad_eq_zero_of_outcomeInv _ _ (MemoInvK sp) ?_ (fun t ht => ?_)
    (fun t e q ht hq => memoInv_stepImp sp fr realV idealD imp hfr hcre i rd1 rd2 ht e hq) Z
  · exact ⟨rfl, rfl, rfl, rfl, rfl, wInv_initK sp, fun _ => Nat.zero_le _,
      fun j h => (Nat.zero_ne_one h).elim⟩
  · have := ht.2.2.2.2.2.2.1 i
    simp only [reuse, decide_eq_false_iff_not, not_le]
    omega

/-- The memo under `imp` reads each key index of the hybrid world `hybImp sp imp` at most
once. -/
theorem prBad_hybImp_memo [Fintype Ks] [Nonempty Ks] (imp : Rec K → Bool) (i : ℕ) {ζ : Type}
    (Z : Env (Strat ζ (HEv ⊕ AEv K) (HOut V ⊕ AOut)) ζ) :
    prBad (hybImp sp imp realV idealD i) (reuse i)
      ((linkMemoImp (K := K) (V := V) imp sp).reduceEnv Z) = 0 :=
  prBad_worldImp_memo sp sp.fresh realV idealD imp sp.ph_of_fresh sp.ph_of_fresh i realV realV Z

/-- **The bound of the memo hop under `imp`** at an environment `Z`: over the keys `i` below the
number of activations of the environment `Z₁` reduced through the memo, the chosen-datum
advantage of the two-stage reduction `hopRedImp i Z₁` between the real view at a uniform secret
part and the ideal view. -/
noncomputable def memoBoundImp [Fintype Ks] [Nonempty Ks] (imp : Rec K → Bool) {ζ : Type}
    (Z : Env (Strat ζ (HEv ⊕ AEv K) (HOut V ⊕ AOut)) ζ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range ((linkMemoImp (K := K) (V := V) imp sp).reduceEnv Z).input.rounds,
    (hopRedImp sp imp realV idealD i
      ((linkMemoImp (K := K) (V := V) imp sp).reduceEnv Z)).advantage (sp.real realV) idealD

/-- **The memo under `imp` over `FRImp imp sp.fresh` realizes `F_SC₁ImpK imp`**, with
`memoBoundImp`: the bound `scBoundImp` at the environment reduced through the memo, whose reuse
terms are `0`. -/
theorem memoImp_indist [Fintype Ks] [Nonempty Ks] (imp : Rec K → Bool)
    (hR : ∀ k, SPComp.IsPure (realV k) ∧ SPComp.NoFail (realV k))
    (hI : ∀ d, SPComp.IsPure (idealD d) ∧ SPComp.NoFail (idealD d)) :
    Realizes ((linkMemoImp (K := K) (V := V) imp sp).withSub (FRImp imp sp.fresh realV))
      (F_SC₁ImpK imp sp realV idealD) (fun _ Z => memoBoundImp sp realV idealD imp Z) := by
  intro ζ Z
  have h := Hybrid.adv_withSub (linkMemoImp (K := K) (V := V) imp sp) (FRImp imp sp.fresh realV)
    (F_SCImpK imp sp realV idealD) Z
  unfold adv at h
  change Env.gap _
    (view ((linkMemoImp (K := K) (V := V) imp sp).withSub (F_SCImpK imp sp realV idealD))) Z ≤ _
  rw [h]
  refine (FRImp_realizes_F_SCImpK sp imp realV idealD hR hI _ _).trans (le_of_eq ?_)
  simp only [scBoundImp, memoBoundImp, prBad_hybImp_memo, add_zero]

/-- **The wrapper over the memo under `imp` over `FRImp imp sp.fresh` realizes the wrapper over
`F_SC₁ImpK imp`**, with `memoBoundImp` at the environment reduced through the wrapper. -/
theorem simSCOver_memoImp_indist {σ AE R : Type} [Fintype Ks] [Nonempty Ks]
    (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K)) (F : FwdData σ R)
    (imp : Rec K → Bool)
    (hR : ∀ k, SPComp.IsPure (realV k) ∧ SPComp.NoFail (realV k))
    (hI : ∀ d, SPComp.IsPure (idealD d) ∧ SPComp.NoFail (idealD d)) :
    Realizes ((simSCOver (V := V) π F).withSub
        ((linkMemoImp (K := K) (V := V) imp sp).withSub (FRImp imp sp.fresh realV)))
      ((simSCOver π F).withSub (F_SC₁ImpK imp sp realV idealD))
      (fun _ Z => memoBoundImp sp realV idealD imp
        ((simSCOver π F).reduceEnv (.inr .idle) Z)) := by
  intro ζ Z
  have h := MultiHybrid.adv_withSub (simSCOver (V := V) π F) (.inr .idle) (.inr .ack)
    (.inr .ack) ((linkMemoImp (K := K) (V := V) imp sp).withSub (FRImp imp sp.fresh realV))
    (F_SC₁ImpK imp sp realV idealD) (linkMemoImp_idleAt imp sp (FRImp_idleAt imp sp.fresh realV))
    (F_SC₁ImpK_idleAt imp sp realV idealD) Z
  unfold adv at h
  change Env.gap _ _ Z ≤ _
  rw [h]
  exact memoImp_indist sp realV idealD imp hR hI _ _

end MemoWorld

/-! ## 3. Sharing by key against sharing by link, up to a mixed context -/

section Rel

variable {K V : Type} [Inhabited K] {Ks D : Type} [Inhabited Ks] (sp : KeySplit K Ks D)

/-- The adversary port of `F_AKEImpK fr imp` with unlinked delivery, by its draw. -/
theorem advSysImp_step_eq (imp : Rec K → Bool) (fr : K → SPComp K) (t : St K) (ae : AEv K) :
    (advSysImp imp true fr).step t ae =
      SPComp.map (fun kf => (advStImp imp t ae kf, Messaging.SignalStackShared.advOut t ae))
        (drawOfK fr ae) := by
  cases ae <;>
    simp [advSysImp, advStImp, Messaging.SignalStackShared.advOut, drawOfK, SPComp.map,
      SPComp.pure_bind]

end Rel

section Couple

variable {K V AE R σ : Type} [Fintype K] [Nonempty K] [Inhabited K]

/-- **A simulator that forwards the honest port**: it forwards honest events unchanged with no
stored output, and it calls no honest event on an adversary event. These are the fields
`honest` and `advDec` of `StaticFwdK`. -/
structure FwdHon (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K))
    (F : FwdData σ R) : Prop where
  /-- Honest events are forwarded and their answers passed. -/
  honest : ∀ p h q, IsOutcome (π.start p (.inl h)) q → q.2 = .inl (.inl h) ∧ F.phase q.1 = none
  /-- An adversary event calls no honest event. -/
  advDec : ∀ p a q h, IsOutcome (π.start p (.inr a)) q → q.2 ≠ .inl (.inl h)

omit [Fintype K] [Nonempty K] [Inhabited K] in
/-- A forwarding simulator with static corruption forwards the honest port. -/
theorem fwdHon_of_staticFwdK {FA : Sys (St K) (HEv ⊕ AEv K) (HOut K ⊕ AOut)}
    {π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K)} {F : FwdData σ R}
    {Inv : σ → St K → Prop} (h : StaticFwdK FA π F Inv) : FwdHon π F :=
  ⟨h.honest, h.advDec⟩

/-- The relation at the split `sp` of the real stack with the sharing layer over `π` over
`F_AKEImpK` and of `π` over the memo over `FRImp`: equal states of `π` and of the key
functionality, and `RelFImp sp`. -/
def RelBImp {Ks D : Type} [Inhabited Ks] (sp : KeySplit K Ks D)
    (a : ShareSt K V × (σ × St K)) (b : σ × (MemoSt K V × St K)) : Prop :=
  a.2.1 = b.1 ∧ a.2.2 = b.2.2 ∧ RelFImp sp a.1 a.2.2 b.2.1

/-- **An approximate lifting up to bad restricts.** An `ε`-approximate lifting of `d₁` and `d₂`
whose pairs satisfy `B` on the left or `S` restricts to an approximate lifting of `S` whose grade
is `ε` plus the mass of `B` under `d₁`. -/
theorem liftRApprox_or_restrict {α β : Type} {d₁ : SDistr α} {d₂ : SDistr β} {ε : ℝ≥0∞}
    (B : α → Bool) (S : α → β → Prop)
    (h : liftRApprox ε (fun a b => B a = true ∨ S a b) d₁ d₂) :
    liftRApprox (ε + ∑' a, if B a then d₁ (some a) else 0) S d₁ d₂ := by
  classical
  obtain ⟨c, hc⟩ := h
  let w : SDistr (α × β) := c.joint.bind fun p => if B p.1 then SDistr.fail else SDistr.pure p
  have hw : ∀ p, w (some p) = if B p.1 then 0 else c.joint (some p) := by
    intro p
    rw [SDistr.bind_apply_some, tsum_eq_single p]
    · split_ifs <;> simp [SDistr.fail_apply_some, SDistr.pure_apply_some]
    · intro p' hp'
      split_ifs <;> simp [SDistr.fail_apply_some, SDistr.pure_apply_some, hp']
  have hwL : ∀ a, ∑' b, w (some (a, b)) = if B a then 0 else ∑' b, c.joint (some (a, b)) := by
    intro a
    simp only [hw]
    split_ifs <;> simp
  have hsplit : ∀ b, ∑' a, c.joint (some (a, b)) =
      ∑' a, w (some (a, b)) + ∑' a, if B a then c.joint (some (a, b)) else 0 := by
    intro b
    rw [← tsum_add]
    exact tsum_congr fun a => by rw [hw]; split_ifs <;> simp
  refine ⟨⟨w, fun a => ?_, fun b => ?_, ?_, ?_⟩, fun a b hab => ?_⟩
  · rw [hwL]
    split_ifs
    · exact zero_le
    · exact c.left_le a
  · refine le_trans (tsum_le_tsum fun a => ?_) (c.right_le b)
    rw [hw]
    split_ifs <;> simp
  · calc ∑' a, (d₁ (some a) - ∑' b, w (some (a, b)))
        ≤ ∑' a, ((d₁ (some a) - ∑' b, c.joint (some (a, b))) +
            if B a then d₁ (some a) else 0) :=
          tsum_le_tsum fun a => by
            rw [hwL]
            split_ifs <;> simp
      _ = (∑' a, (d₁ (some a) - ∑' b, c.joint (some (a, b)))) +
            ∑' a, if B a then d₁ (some a) else 0 := tsum_add
      _ ≤ ε + ∑' a, if B a then d₁ (some a) else 0 := add_le_add c.left_deficit le_rfl
  · calc ∑' b, (d₂ (some b) - ∑' a, w (some (a, b)))
        ≤ ∑' b, ((d₂ (some b) - ∑' a, c.joint (some (a, b))) +
            ∑' a, if B a then c.joint (some (a, b)) else 0) :=
          tsum_le_tsum fun b => by
            rw [tsub_le_iff_right, add_assoc, add_comm (∑' a, if B a then _ else 0), ← hsplit]
            exact le_tsub_add
      _ = (∑' b, (d₂ (some b) - ∑' a, c.joint (some (a, b)))) +
            ∑' b, ∑' a, if B a then c.joint (some (a, b)) else 0 := tsum_add
      _ ≤ ε + ∑' a, if B a then d₁ (some a) else 0 := by
          refine add_le_add c.right_deficit ?_
          rw [tsum_comm]
          refine tsum_le_tsum fun a => ?_
          by_cases hB : B a = true
          · simp only [hB, ite_true]
            exact c.left_le a
          · simp [hB]
  · rw [hw] at hab
    split_ifs at hab with hB
    · exact absurd rfl hab
    · exact (hc a b hab).resolve_left (by simpa using hB)

/-- **Graded runs coupled up to bad.** If from related good states the steps of the lossless
systems `R` and `I` are `rHoareApprox ε` judgments whose post is a bad new real state or
`stepPost rel`, then `n` activations of the joint runs of `Z` are an `rHoareApprox (n * ε)`
judgment with the invariant `badInv bad rel`. -/
theorem loop_rHoareApprox_upto {ζ τ υ E O : Type} (R : Sys τ E O) (I : Sys υ E O)
    (rel : τ → υ → Prop) (bad : τ → Bool) (ε : ℝ≥0∞)
    (hR : ∀ t e, SPComp.NoFail (R.step t e)) (hI : ∀ u e, SPComp.NoFail (I.step u e))
    (hstep : ∀ t u e, rel t u → bad t = false →
      rHoareApprox ε eqPre (R.step t e) (I.step u e)
        fun p h q h' => bad p.1 = true ∨ stepPost rel p h q h')
    (bad' : υ → Bool) (Z : Strat ζ E O) :
    ∀ (n : ℕ) (c : ζ × τ × Bool) (d : ζ × υ × Bool),
      rHoareApprox (n * ε) (fun h h' => badInv bad rel c h d h') (loop R bad Z n c)
        (loop I bad' Z n d) (badInv bad rel) := by
  intro n
  induction n with
  | zero =>
    intro c d
    exact rHoareApprox_mono_eps (zero_le)
      (rHoareApprox_of_rHoare (rHoare_ret fun h h' hh => hh))
  | succ n ih =>
    rintro ⟨z, t, b⟩ ⟨z', u, b'⟩
    have hle : (0 : ℝ≥0∞) + (ε + (0 + n * ε)) ≤ ((n + 1 : ℕ) : ℝ≥0∞) * ε := by
      push_cast
      rw [zero_add, zero_add, add_mul, one_mul, add_comm]
    simp only [loop]
    cases b with
    | true =>
      refine rHoareApprox_mono_eps (ε := (0 : ℝ≥0∞) + (0 + (0 + n * ε)))
        (le_trans (by simp only [zero_add]; exact le_add_self) hle) (rHoareApprox_bind (ε₁ := 0)
        (rHoareApprox_of_rHoare (rHoare_true_of_noFail (Z.next_noFail z) (Z.next_noFail z')))
        fun a a' => ?_)
      refine rHoareApprox_bind (ε₁ := 0)
        (rHoareApprox_of_rHoare (rHoare_true_of_noFail (hR _ _) (hI _ _))) fun p q => ?_
      refine rHoareApprox_bind (ε₁ := 0) (rHoareApprox_of_rHoare
        (rHoare_true_of_noFail (Z.obs_noFail _ _) (Z.obs_noFail _ _))) fun z₁ z₂ => ?_
      exact rHoareApprox_conseq (fun _ _ _ hf => by simp at hf) (fun _ _ _ _ => id) le_rfl
        (ih _ _)
    | false =>
      refine rHoareApprox_of_pre_fact (fun _ _ hh => (hh rfl).2) fun ⟨hz, hr, hbt⟩ => ?_
      subst hz
      refine rHoareApprox_mono_eps hle (rHoareApprox_bind
        (rHoareApprox_refl_of_pre (Z.next z) fun _ _ hh => (hh rfl).1) fun a a' => ?_)
      refine rHoareApprox_of_pre_fact (fun _ _ hh => hh.1) fun ha => ?_
      subst ha
      refine rHoareApprox_bind (rHoareApprox_conseq (fun _ _ hh => hh.2) (fun _ _ _ _ => id)
        le_rfl (hstep t u a.2 hr hbt)) fun p q => ?_
      by_cases hb : bad p.1 = true
      · refine rHoareApprox_bind (ε₁ := 0) (rHoareApprox_of_rHoare
          (rHoare_true_of_noFail (Z.obs_noFail _ _) (Z.obs_noFail _ _))) fun z₁ z₂ => ?_
        exact rHoareApprox_conseq (fun _ _ _ hf => by simp [hb] at hf) (fun _ _ _ _ => id) le_rfl
          (ih _ _)
      · refine rHoareApprox_of_pre_fact (fun _ _ hh => (hh.resolve_left hb).2)
          fun ⟨hrel, ho⟩ => ?_
        rw [← ho]
        refine rHoareApprox_bind (rHoareApprox_conseq (fun _ _ hh => (hh.resolve_left hb).1)
          (fun _ _ _ _ => id) le_rfl
          (rHoareApprox_refl_of_pre (Z.obs a.1 p.2) fun _ _ hh => hh)) fun z₁ z₂ => ?_
        refine rHoareApprox_of_pre_fact (fun _ _ hh => hh.1) fun hz => ?_
        subst hz
        exact rHoareApprox_conseq (fun _ _ hh _ => ⟨hh.2, rfl, hrel, by simpa using hb⟩)
          (fun _ _ _ _ => id) le_rfl (ih _ _)

/-- **Graded coupling bisimulation up to bad.** If the initial states are related and every
activation of the lossless systems from related states with a good real state is an
`rHoareApprox ε` judgment whose post is a bad new real state or `stepPost rel`, then `R`
realizes `I` with the bound `ε` times the number of activations plus the probability that the
run against `R` visits a bad state. -/
theorem indist_of_couplingApprox_upto_bad {τ υ E O : Type} (R : Sys τ E O) (I : Sys υ E O)
    (rel : τ → υ → Prop) (bad : τ → Bool) (ε : ℝ≥0∞) (hinit : rel R.init I.init)
    (hR : ∀ t e, SPComp.NoFail (R.step t e)) (hI : ∀ u e, SPComp.NoFail (I.step u e))
    (hstep : ∀ t u e, rel t u → bad t = false →
      rHoareApprox ε eqPre (R.step t e) (I.step u e)
        fun p h q h' => bad p.1 = true ∨ stepPost rel p h q h') :
    Realizes R I (fun _ Z => Z.input.rounds * ε + prBad R bad Z) := by
  intro ζ Z
  have hl := loop_rHoareApprox_upto R I rel bad ε hR hI hstep (fun _ => false) Z.input
    Z.input.rounds (Z.input.init, R.init, bad R.init) (Z.input.init, I.init, false)
  have hrun : rHoareApprox (Z.input.rounds * ε) eqPre (run R bad Z.input)
      (run I (fun _ => false) Z.input) fun c h d h' => c.2.2 = true ∨ eqPost c.1 h d.1 h' :=
    rHoareApprox_conseq (fun _ _ hh hb => ⟨hh, rfl, hinit, hb⟩) (fun c _ d _ hh => by
      cases hc : c.2.2
      · exact Or.inr ⟨(hh hc).2.1, (hh hc).1⟩
      · exact Or.inl rfl) le_rfl hl
  have h2 := liftRApprox_or_restrict (fun p : (ζ × τ × Bool) × Heap => p.1.2.2)
    (fun (p : (ζ × τ × Bool) × Heap) (q : (ζ × υ × Bool) × Heap) => eqPost p.1.1 p.2 q.1.1 q.2)
    (hrun Z.heap Z.heap rfl)
  have h3 : liftRApprox ((Z.input.rounds * ε + ∑' p : (ζ × τ × Bool) × Heap,
      if p.1.2.2 then (run R bad Z.input Z.heap) (some p) else 0) + 0)
      (fun (p q : ζ × Heap) => eqPost p.1 p.2 q.1 q.2)
      (SPComp.map Prod.fst (run R bad Z.input) Z.heap)
      (SPComp.map Prod.fst (run I (fun _ => false) Z.input) Z.heap) := by
    unfold SPComp.map
    simp only [SPComp.bind_def]
    exact liftRApprox_bind h2 fun ⟨a, ha⟩ ⟨b, hb⟩ hpq => liftRApprox_of_liftR (liftR_pure hpq)
  rw [add_zero] at h3
  have h4 := absDiff_prTrue_le_of_liftRApprox h3 Z.dist
  unfold Env.gap
  rw [view_eq_map_run R bad]
  refine h4.trans (le_of_eq ?_)
  congr 1
  exact (prTrue_bind_pure_eq (run R bad Z.input) (fun c => c.2.2) Z.heap).symm

omit [Fintype K] [Nonempty K] in
/-- The adversary port of `F_AKEImpK fr imp` with unlinked delivery never fails, for a kernel that
never fails. -/
theorem advSysImp_noFail (imp : Rec K → Bool) (fr : K → SPComp K)
    (hfn : ∀ p, SPComp.NoFail (fr p)) (t : St K) (ae : AEv K) :
    SPComp.NoFail ((advSysImp imp true fr).step t ae) := by
  rw [advSysImp_step_eq]
  refine map_noFail _ ?_
  cases ae <;> first | exact SPComp.pure_noFail _ | exact hfn _

omit [Fintype K] [Nonempty K] in
/-- `F_AKEImpK fr imp` with unlinked delivery never fails, for a kernel that never fails. -/
theorem F_AKEImpK_noFail (imp : Rec K → Bool) (fr : K → SPComp K)
    (hfn : ∀ p, SPComp.NoFail (fr p)) (t : St K) (g : HEv ⊕ AEv K) :
    SPComp.NoFail ((F_AKEImpK fr imp true).step t g) := by
  rcases g with h | a
  · rw [F_AKEImpK, Sys.ofPorts_step_inl]
    exact map_noFail _ (SPComp.pure_noFail _)
  · rw [F_AKEImpK, Sys.ofPorts_step_inr]
    exact map_noFail _ (advSysImp_noFail imp fr hfn t a)

omit [Fintype K] [Nonempty K] in
/-- `FRImp imp fr sm` never fails, for a kernel and views that never fail. -/
theorem FRImp_noFail (imp : Rec K → Bool) (fr : K → SPComp K)
    (hfn : ∀ p, SPComp.NoFail (fr p)) (sm : K → SPComp V) (hsm : ∀ k, SPComp.NoFail (sm k))
    (t : St K) (g : HEv ⊕ AEv K) : SPComp.NoFail ((FRImp imp fr sm).step t g) := by
  rcases g with h | a
  · rw [FRImp, Sys.ofPorts_step_inl]
    refine map_noFail _ ?_
    rcases h with _ | ⟨sid, pid⟩
    · exact SPComp.pure_noFail _
    · refine map_noFail _ ?_
      unfold Messaging.SignalStackUC.chanOut
      split
      · split
        · exact map_noFail _ (hsm _)
        · exact SPComp.pure_noFail _
      · exact SPComp.pure_noFail _
  · rw [FRImp, Sys.ofPorts_step_inr]
    exact map_noFail _ (advSysImp_noFail imp fr hfn t a)

omit [Fintype K] [Nonempty K] in
/-- The real stack with the sharing layer over `π` over `F_AKEImpK fr imp` never fails, for a
kernel that never fails. -/
theorem shareStackImp_noFail (imp : Rec K → Bool) (fr : K → SPComp K)
    (hfn : ∀ p, SPComp.NoFail (fr p)) (sm : K → SPComp V)
    (hsm : ∀ k, SPComp.IsPure (sm k) ∧ SPComp.NoFail (sm k))
    (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K)) (a : ShareSt K V × (σ × St K))
    (e : HEv ⊕ AE) :
    SPComp.NoFail (((shareLayer (AE := AE) (R := R) sm fun k => (hsm k).2).withSub
      (π.withSub (F_AKEImpK fr imp true))).step a e) :=
  Hybrid.withSub_noFail _ _ (MultiHybrid.withSub_noFail π _ (F_AKEImpK_noFail imp fr hfn)) a e

omit [Fintype K] [Nonempty K] in
/-- The simulator over the memo under `imp` over `FRImp imp fr sm` never fails, for a kernel
that never fails. -/
theorem memoStackImp_noFail {Ks D : Type} [Inhabited Ks] (imp : Rec K → Bool)
    (sp : KeySplit K Ks D) (fr : K → SPComp K) (hfn : ∀ p, SPComp.NoFail (fr p))
    (sm : K → SPComp V) (hsm : ∀ k, SPComp.IsPure (sm k) ∧ SPComp.NoFail (sm k))
    (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K)) (F : FwdData σ R)
    (b : σ × (MemoSt K V × St K)) (e : HEv ⊕ AE) :
    SPComp.NoFail (((simSCOver (V := V) π F).withSub
      ((linkMemoImp (K := K) (V := V) imp sp).withSub (FRImp imp fr sm))).step b e) :=
  MultiHybrid.withSub_noFail _ _ (Hybrid.withSub_noFail _ _ (FRImp_noFail imp fr hfn sm
    fun k => (hsm k).2)) b e

omit [Fintype K] [Nonempty K] [Inhabited K] in
/-- The step of the real stack with the sharing layer over `π` over `F_AKEImpK fr imp`. -/
theorem shareStackImp_step (imp : Rec K → Bool) (fr : K → SPComp K) (sm : K → SPComp V)
    (hsm : ∀ k, SPComp.NoFail (sm k))
    (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K)) (s : ShareSt K V) (p : σ)
    (t : St K) (e : HEv ⊕ AE) :
    ((shareLayer (AE := AE) (R := R) sm hsm).withSub
        (π.withSub (F_AKEImpK fr imp true))).step (s, (p, t)) e =
      SPComp.bind (π.start p e) fun q =>
        SPComp.bind (π.drive (F_AKEImpK fr imp true) π.fuel q.1 q.2 t) fun p' =>
          SPComp.bind (sharePost sm (shareIn s e) p'.2.2) fun r =>
            SPComp.pure ((r.1, (p'.1, p'.2.1)), r.2) := by
  simp only [Hybrid.withSub, MultiHybrid.withSub, shareLayer, SPComp.pure_bind, SPComp.bind_assoc]

omit [Fintype K] [Nonempty K] in
/-- The step of `π` over the memo under `imp` over `FRImp imp fr`. -/
theorem memoStackImp_step {Ks D : Type} [Inhabited Ks] (imp : Rec K → Bool) (sp : KeySplit K Ks D)
    (fr : K → SPComp K)
    (sm : K → SPComp V)
    (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K)) (F : FwdData σ R) (p : σ)
    (m : MemoSt K V) (t : St K) (e : HEv ⊕ AE) :
    ((simSCOver (V := V) π F).withSub ((linkMemoImp (K := K) (V := V) imp sp).withSub
        (FRImp imp fr sm))).step (p, (m, t)) e =
      SPComp.bind (π.start p e) fun q =>
        SPComp.bind ((simSCOver (V := V) π F).drive
            ((linkMemoImp (K := K) (V := V) imp sp).withSub (FRImp imp fr sm)) 0 q.1 (decK q.2)
            (m, t))
          fun p' => SPComp.pure ((p'.1, p'.2.1), p'.2.2) := by
  simp only [MultiHybrid.withSub, simSCOver, SPComp.map, SPComp.pure_bind, SPComp.bind_assoc]

omit [Fintype K] [Nonempty K] in
/-- **One activation of the two stacks under `imp`, up to a mixed context.** For a kernel `fr`
that keeps the stand-in of the proposal and avoids a fixed key at the grade `ε`, from related
states, an activation of the real stack with the sharing layer over `π` over `F_AKEImpK fr imp`
and an activation of `π` over the memo under `imp` over `FRImp imp fr sm` are coupled at the
grade `ε`, with a mixed context in the new real state or equal outputs and related states. -/
theorem shareStackImp_step_couple {Ks D : Type} [Inhabited Ks] (imp : Rec K → Bool)
    (sp : KeySplit K Ks D) (fr : K → SPComp K)
    (hfr : ∀ p kf, IsOutcome (fr p) kf → sp.ph kf = sp.ph p) {ε : ℝ≥0∞}
    (hav : Avoids fr ε) (sm : K → SPComp V)
    (hsm : ∀ k, SPComp.IsPure (sm k) ∧ SPComp.NoFail (sm k))
    (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K)) (F : FwdData σ R)
    (hF : IsFwd π F) (hS : FwdHon π F)
    (a : ShareSt K V × (σ × St K)) (b : σ × (MemoSt K V × St K)) (hab : RelBImp sp a b)
    (e : HEv ⊕ AE) :
    rHoareApprox ε eqPre
      (((shareLayer (AE := AE) (R := R) sm fun k => (hsm k).2).withSub
        (π.withSub (F_AKEImpK fr imp true))).step a e)
      (((simSCOver (V := V) π F).withSub ((linkMemoImp (K := K) (V := V) imp sp).withSub
        (FRImp imp fr sm))).step b e)
      (fun p h q h' => mixedB p.1.2.2 = true ∨ stepPost (RelBImp sp) p h q h') := by
  obtain ⟨s, p, t⟩ := a
  obtain ⟨p', m, t'⟩ := b
  obtain ⟨hp, ht, hR⟩ := hab
  simp only at hp ht hR
  subst hp ht
  rw [shareStackImp_step, memoStackImp_step, hF.fuel_eq]
  refine rHoareApprox_bind_outcome fun q hq => ?_
  obtain ⟨p₁, d⟩ := q
  rcases d with g | o
  · simp only [MultiHybrid.drive, hF.finish_eq, simSCOver, decK, SPComp.bind_assoc,
      SPComp.pure_bind]
    rcases g with hh | ae
    · obtain ⟨he, hph⟩ : e = .inl hh ∧ F.phase p₁ = none := by
        rcases e with h' | a'
        · obtain ⟨h1, h2⟩ := hS.honest p h' _ hq
          simp only [Sum.inl.injEq] at h1
          exact ⟨by rw [h1], h2⟩
        · exact absurd rfl (hS.advDec p a' _ hh hq)
      subst he
      obtain ⟨msh, mtl, mte, mpend⟩ := m
      obtain rfl : mpend = [] := hR.pend
      rcases hh with ⟨sid, pid, peer, role⟩ | ⟨sid, pid⟩
      · simp only [F_AKEImpK, Sys.ofPorts_step_inl, honSys, honStep,
          Hybrid.withSub, linkMemoImp, memoPreImp, FRImp, chanHon, memoPost, hph, fwdOut,
          sharePost, SPComp.pure_bind, SPComp.map]
        refine rHoareApprox_mono_eps bot_le
          (rHoareApprox_of_rHoare (rHoare_ret fun h h' hh => ?_))
        exact Or.inr ⟨hh, ⟨rfl, rfl, hR.newSession (AE := AE) imp sid pid peer role⟩, rfl⟩
      · simp only [F_AKEImpK, Sys.ofPorts_step_inl, honSys, honStep,
          Hybrid.withSub, linkMemoImp, FRImp, chanHon, hph, fwdOut,
          SPComp.pure_bind, SPComp.bind_assoc, SPComp.map]
        rcases hk : keyOf t (sid, pid) with _ | k
        · obtain ⟨hl, hpo⟩ := hR.look_none hk
          have hco : Messaging.SignalStackUC.chanOut (fun _ k => sm k) t (sid, pid) =
              SPComp.pure (.key none) := by
            unfold keyOf at hk
            rcases hx : t.recs (sid, pid) with _ | r
            · simp [Messaging.SignalStackUC.chanOut, hx]
            · rw [hx] at hk
              simp only [Option.bind_some] at hk
              simp [Messaging.SignalStackUC.chanOut, hx, hk]
          simp only [sharePost, memoPreImp, hl, hpo, Sys.ofPorts_step_inl, hco, SPComp.pure_bind,
            memoPost, shareIn, SPComp.map]
          refine rHoareApprox_mono_eps bot_le
            (rHoareApprox_of_rHoare (rHoare_ret fun h h' hh => ?_))
          exact Or.inr ⟨hh, ⟨rfl, rfl, hR.getKey_frame _ _ rfl
            (wInv_nextImp sp imp hR.winv _ _ fun h => by simp [isNewKey] at h) rfl
            (Nat.le_add_right _ _)⟩, rfl⟩
        · obtain ⟨r, hx, hkr⟩ : ∃ r, t.recs (sid, pid) = some r ∧ r.key = some k := by
            rcases hx : t.recs (sid, pid) with _ | r
            · simp [keyOf, hx] at hk
            · exact ⟨r, rfl, by simpa [keyOf, hx] using hk⟩
          have hco : Messaging.SignalStackUC.chanOut (fun _ k => sm k) t (sid, pid) =
              SPComp.map (fun v => HOut.key (some v)) (sm k) := by
            simp [Messaging.SignalStackUC.chanOut, hx, hkr]
          have hctx : (shareIn (AE := AE) s (.inl (.getKey sid pid))).ctx =
              some (rctx (sid, pid) r) := by
            simp [shareIn, ShareSt.ctx, hR.who, hx, rctx]
          have hstr : (shareIn (AE := AE) s (.inl (.getKey sid pid))).tr = s.tr := rfl
          have hlk := hR.look_eq hx hkr
          rcases hv : s.tr (rctx (sid, pid) r, k) with _ | v
          · rw [hv] at hlk
            have hpo := hR.pendOf_eq hx hkr
            simp only [sharePost, shareKey, hctx, hstr, hv, memoPreImp, hlk, Sys.ofPorts_step_inl,
              hco, SPComp.pure_bind, SPComp.map, SPComp.bind_assoc, memoPost, hpo]
            have hw := wInv_nextImp sp imp hR.winv (.inl (.getKey sid pid))
              (sp.ph (propOf (.inl (.getKey sid pid)))) fun h => by simp [isNewKey] at h
            rcases hj : msh.ix (sid, pid) with _ | j
            · have hc : r.status = .compromised := by
                by_cases hcc : r.status = .completed
                · obtain ⟨j, hj'⟩ := hR.ix_of_completed hx hcc
                  simp only at hj'
                  rw [hj] at hj'
                  cases hj'
                · exact hR.compromised_of_keyed hx hkr hcc
              refine rHoareApprox_bind_outcome fun v _ => rHoareApprox_mono_eps bot_le
                (rHoareApprox_of_rHoare (rHoare_ret fun h h' hh => ?_))
              exact Or.inr ⟨hh, ⟨rfl, rfl,
                hR.storeExp hx hkr hc v _ rfl hw rfl (Nat.le_add_right _ _)⟩, rfl⟩
            · refine rHoareApprox_bind_outcome fun v _ => rHoareApprox_mono_eps bot_le
                (rHoareApprox_of_rHoare (rHoare_ret fun h h' hh => ?_))
              exact Or.inr ⟨hh, ⟨rfl, rfl,
                hR.storeLink hx hkr hj v _ rfl hw rfl (Nat.le_add_right _ _)⟩, rfl⟩
          · rw [hv] at hlk
            simp only [sharePost, shareKey, hctx, hstr, hv, memoPreImp, hlk, Sys.ofPorts_step_inr,
              advSysImp, SPComp.pure_bind, SPComp.map, memoPost]
            refine rHoareApprox_mono_eps bot_le
              (rHoareApprox_of_rHoare (rHoare_ret fun h h' hh => ?_))
            exact Or.inr ⟨hh, ⟨rfl, rfl, hR.getKey_frame _ _ rfl hR.winv rfl le_rfl⟩, rfl⟩
    · obtain ⟨a', rfl⟩ : ∃ a', e = .inr a' := by
        rcases e with h' | a'
        · exact absurd (hS.honest p h' _ hq).1 (by simp)
        · exact ⟨a', rfl⟩
      have hpre : memoPreImp imp sp m (.inr ae) = ({ m with
          sh := wNextImp imp sp m.sh (.inr ae) (sp.ph (propOf (.inr ae))),
          pend := .pass :: m.pend },
          .inr ae) := by
        cases ae <;> rfl
      have hstepF : (F_AKEImpK fr imp true).step t (.inr ae) =
          SPComp.bind (drawOfK fr ae) fun kf =>
            SPComp.pure (advStImp imp t ae kf,
              .inr (Messaging.SignalStackShared.advOut t ae)) := by
        simp only [F_AKEImpK, Sys.ofPorts_step_inr, advSysImp_step_eq, SPComp.map,
          SPComp.bind_assoc, SPComp.pure_bind]
      have hstepR : (FRImp imp fr sm).step t (.inr ae) = SPComp.bind (drawOfK fr ae) fun kf =>
          SPComp.pure (advStImp imp t ae kf, .inr (Messaging.SignalStackShared.advOut t ae)) := by
        simp only [FRImp, Sys.ofPorts_step_inr, advSysImp_step_eq, SPComp.map,
          SPComp.bind_assoc, SPComp.pure_bind]
      have hph : ∀ (W : Type) (ph : Option R), ∃ rr,
          fwdOut (V := W) F.ack ph (.inr (Messaging.SignalStackShared.advOut t ae)) = .inr rr :=
        fun W ph => by cases ph <;> exact ⟨_, rfl⟩
      obtain ⟨rr, hrr⟩ := hph V (F.phase p₁)
      obtain ⟨rk, hrk⟩ := hph K (F.phase p₁)
      have hrkr : rk = rr := by
        cases hp : F.phase p₁ <;> simp only [hp, fwdOut, Sum.inr.injEq] at hrr hrk <;>
          rw [← hrr, ← hrk]
      subst hrkr
      simp only [hstepF, Hybrid.withSub, linkMemoImp, hpre, hstepR, SPComp.bind_assoc,
        SPComp.pure_bind, hrr, hrk, sharePost, memoPost, shareIn]
      refine rHoareApprox_map_drawK fr hav t ae ?_
      intro kf h hkf hc
      by_cases hmx : Mixed (advStImp imp t ae kf)
      · exact Or.inl (mixedB_eq_true.mpr hmx)
      · exact Or.inr ⟨rfl, ⟨rfl, rfl, hR.adv imp ae kf (drawOfK_ph sp hfr hkf) hc hmx⟩, rfl⟩
  · obtain ⟨rr, rfl⟩ : ∃ rr, o = .inr rr := by
      rcases o with h' | rr
      · exact absurd rfl (hF.start_noHon p e _ hq h')
      · exact ⟨rr, rfl⟩
    rcases e with h0 | a0
    · exact absurd (hS.honest p h0 _ hq).1 (by simp)
    simp only [MultiHybrid.drive, decK, SPComp.pure_bind, sharePost]
    refine rHoareApprox_mono_eps bot_le (rHoareApprox_of_rHoare (rHoare_ret fun h h' hh => ?_))
    exact Or.inr ⟨hh, ⟨rfl, rfl,
      hR.frame rfl hR.sh hR.winv rfl le_rfl rfl rfl hR.pend rfl rfl⟩, rfl⟩

omit [Fintype K] [Nonempty K] in
/-- **Sharing by key against sharing by link under `imp`, up to a mixed context.** For a kernel
`fr` that never fails, keeps the stand-in of the proposal and avoids a fixed key at the grade
`ε`, and a simulator `π` that forwards the honest port, the real stack with the sharing layer
over `π` over `F_AKEImpK fr imp` realizes `π` over the memo under `imp` over `FRImp imp fr sm`
with the bound `rounds * ε` plus the probability that the run of the real stack reaches a mixed
context. -/
theorem shareStackImp_indist {Ks D : Type} [Inhabited Ks] (imp : Rec K → Bool)
    (sp : KeySplit K Ks D) (fr : K → SPComp K)
    (hfr : ∀ p kf, IsOutcome (fr p) kf → sp.ph kf = sp.ph p)
    (hfn : ∀ p, SPComp.NoFail (fr p)) {ε : ℝ≥0∞}
    (hav : Avoids fr ε) (sm : K → SPComp V)
    (hsm : ∀ k, SPComp.IsPure (sm k) ∧ SPComp.NoFail (sm k))
    (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K)) (F : FwdData σ R)
    (hF : IsFwd π F) (hS : FwdHon π F) :
    Realizes ((shareLayer (AE := AE) (R := R) sm fun k => (hsm k).2).withSub
        (π.withSub (F_AKEImpK fr imp true)))
      ((simSCOver (V := V) π F).withSub
        ((linkMemoImp (K := K) (V := V) imp sp).withSub (FRImp imp fr sm)))
      (fun _ Z => Z.input.rounds * ε +
        prBad ((shareLayer (AE := AE) (R := R) sm fun k => (hsm k).2).withSub
          (π.withSub (F_AKEImpK fr imp true))) (fun u => mixedB u.2.2) Z) :=
  indist_of_couplingApprox_upto_bad _ _ (RelBImp sp) (fun u => mixedB u.2.2) ε
    ⟨rfl, rfl, relFImp_init sp⟩ (shareStackImp_noFail imp fr hfn sm hsm π)
    (memoStackImp_noFail imp sp fr hfn sm hsm π F)
    fun a b e hab _ => shareStackImp_step_couple imp sp fr hfr hav sm hsm π F hF hS a b hab e

omit [Fintype K] [Nonempty K] in
/-- **KE-then-channel composition with one transcript per context under `imp`, by the last
hop.** Let the key exchange `X` realize `F_AKEImpK fr imp` with unlinked delivery behind the
opaque forwarding simulator `π` with the bound `ε`, let `π` forward the honest port, let the
kernel `fr` never fail, keep the stand-in of the proposal at the split `sp` and avoid a fixed key
at the grade `ε₀`, and let the wrapper over the memo under `imp` over `FRImp imp fr realV`
realize the wrapper over the functionality `G` with the bound `δ`. Then `X` behind the sharing
layer realizes `G` behind `chanSim π F` with the bound `ε` at the environment reduced through
the sharing layer, `rounds * ε₀`, the probability of a mixed context, and `δ`. -/
theorem shareStackImp_realizes_of_memo {τ μ Ks D : Type} [Inhabited Ks] (imp : Rec K → Bool)
    (sp : KeySplit K Ks D) (fr : K → SPComp K)
    (hfr : ∀ p kf, IsOutcome (fr p) kf → sp.ph kf = sp.ph p)
    (hfn : ∀ p, SPComp.NoFail (fr p)) {ε₀ : ℝ≥0∞}
    (hav : Avoids fr ε₀) (X : Sys τ (HEv ⊕ AE) (HOut K ⊕ R))
    (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K))
    (hπ : π.Opaque ((keHonView (K := K)).sum (eqView (E := AE) (O := R))) subView)
    (F : FwdData σ R) (hF : IsFwd π F) (hS : FwdHon π F)
    {ε : (ζ : Type) → Env (Strat ζ (HEv ⊕ AE) (HOut K ⊕ R)) ζ → ℝ≥0∞}
    (hX : RealizesSim X (F_AKEImpK fr imp true) (Simulator.ofMultiHybrid π hπ) ε)
    (realV : K → SPComp V) (hR : ∀ k, SPComp.IsPure (realV k) ∧ SPComp.NoFail (realV k))
    (G : Sys μ (HEv ⊕ AEv K) (HOut V ⊕ AOut))
    {δ : (ζ : Type) → Env (Strat ζ (HEv ⊕ AE) (HOut V ⊕ R)) ζ → ℝ≥0∞}
    (hG : Realizes ((simSCOver (V := V) π F).withSub
        ((linkMemoImp (K := K) (V := V) imp sp).withSub (FRImp imp fr realV)))
      ((simSCOver π F).withSub G) δ) :
    RealizesSim ((shareLayer (AE := AE) (R := R) realV fun k => (hR k).2).withSub X) G
      (chanSim π F)
      (fun ζ Z => ε (ζ × ShareSt K V)
          ((shareLayer (AE := AE) (R := R) realV fun k => (hR k).2).reduceEnv Z) +
        (Z.input.rounds * ε₀ +
          prBad ((shareLayer (AE := AE) (R := R) realV fun k => (hR k).2).withSub
            (π.withSub (F_AKEImpK fr imp true))) (fun u => mixedB u.2.2) Z) + δ ζ Z) := by
  have hA : Realizes ((shareLayer (AE := AE) (R := R) realV fun k => (hR k).2).withSub X)
      ((shareLayer (AE := AE) (R := R) realV fun k => (hR k).2).withSub
        (π.withSub (F_AKEImpK fr imp true)))
      (fun ζ Z => ε (ζ × ShareSt K V)
          ((shareLayer (AE := AE) (R := R) realV fun k => (hR k).2).reduceEnv Z)) := by
    intro ζ Z
    have h := Hybrid.adv_withSub (shareLayer (AE := AE) (R := R) realV fun k => (hR k).2) X
      (π.withSub (F_AKEImpK fr imp true)) Z
    unfold adv at h
    change Env.gap _ _ Z ≤ _
    rw [h]
    exact hX _ _
  exact (hA.trans (shareStackImp_indist imp sp fr hfr hfn hav realV hR π F hF hS)).trans hG

omit [Fintype K] [Nonempty K] in
/-- **KE-then-channel composition with a public datum, an impersonation predicate and one
transcript per context.** Let the key `k` split into a secret part and a public datum by `sp`,
injectively in the secret part. Let the key exchange `X` realize `F_AKEImpK sp.fresh imp` with
unlinked delivery behind the opaque forwarding simulator `π` with the bound `ε`, let `π` forward
the honest port, and let the views `realV k` and `idealD d` neither touch the heap nor fail.

*Ideal functionality.* `F_SC₁ImpK imp sp realV idealD`.

*Real world.* `X` followed by the sharing layer `shareLayer realV`.

*Simulator.* `chanSim π F`.

*Bound.* For every environment `Z`: `ε` at the environment reduced through the sharing layer,
`rounds / |Ks|` for the collisions of fresh keys, the probability that the run of the sharing
layer over `π` over `F_AKEImpK sp.fresh imp` reaches a mixed context, and `memoBoundImp` at the
environment reduced through the simulator. -/
theorem shareStackImp_realizes_FSC₁_of {τ Ks D : Type} [Fintype Ks] [Nonempty Ks] [Inhabited Ks]
    (imp : Rec K → Bool) (sp : KeySplit K Ks D)
    (hinj : ∀ d, Function.Injective fun s => sp.key s d)
    (X : Sys τ (HEv ⊕ AE) (HOut K ⊕ R))
    (π : MultiHybrid σ (HEv ⊕ AE) (HOut K ⊕ R) (FEv K) (FOut K))
    (hπ : π.Opaque ((keHonView (K := K)).sum (eqView (E := AE) (O := R))) subView)
    (F : FwdData σ R) (hF : IsFwd π F) (hS : FwdHon π F)
    {ε : (ζ : Type) → Env (Strat ζ (HEv ⊕ AE) (HOut K ⊕ R)) ζ → ℝ≥0∞}
    (hX : RealizesSim X (F_AKEImpK sp.fresh imp true) (Simulator.ofMultiHybrid π hπ) ε)
    (realV : K → SPComp V) (idealD : D → SPComp V)
    (hR : ∀ k, SPComp.IsPure (realV k) ∧ SPComp.NoFail (realV k))
    (hI : ∀ d, SPComp.IsPure (idealD d) ∧ SPComp.NoFail (idealD d)) :
    RealizesSim ((shareLayer (AE := AE) (R := R) realV fun k => (hR k).2).withSub X)
      (F_SC₁ImpK imp sp realV idealD) (chanSim π F)
      (fun ζ Z => ε (ζ × ShareSt K V)
          ((shareLayer (AE := AE) (R := R) realV fun k => (hR k).2).reduceEnv Z) +
        (Z.input.rounds * (Fintype.card Ks : ℝ≥0∞)⁻¹ +
          prBad ((shareLayer (AE := AE) (R := R) realV fun k => (hR k).2).withSub
            (π.withSub (F_AKEImpK sp.fresh imp true))) (fun u => mixedB u.2.2) Z) +
        memoBoundImp sp realV idealD imp ((simSCOver π F).reduceEnv (.inr .idle) Z)) :=
  shareStackImp_realizes_of_memo imp sp sp.fresh sp.ph_of_fresh
    (fun p => (KeySplit.fresh_pureNF sp p).2) (avoids_fresh sp hinj) X π hπ F hF hS hX realV hR
    (F_SC₁ImpK imp sp realV idealD) (simSCOver_memoImp_indist sp realV idealD π F imp hR hI)

end Couple

end CatCrypt.Crypto.UCChanSMTLS
