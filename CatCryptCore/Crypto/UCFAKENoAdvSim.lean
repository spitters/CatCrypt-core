/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCX3DHDefer

/-!
# No simulator on the adversary port of `F_AKE` for X3DH

A simulator on the adversary port of `F_AKE` makes at most `fuel + 1` calls per activation,
and the only answer of the adversary port that depends on the honest sessions is `poll`, which
shows one notice per call. The environment `fakeEnv m tgt` starts the sessions `(i, i)` for
`i < m`, then asks the adversary port of the real protocol for the public session key of the
instance `(tgt, tgt)`, and records whether there is one. For `n` the fuel of the simulator,
`fakeEnv (n + 2) (n + 1)` and `fakeEnv (n + 1) (n + 1)` see a key and no key in the real
protocol with probability `1`, and in the ideal world the activation of the simulator has the
same law in both runs, since its calls see the same answers. One of the two environments has
gap at least `1/2`.

## Main definitions

* `fakeEnv`: the environment that starts `m` sessions and asks for one public session key.
* `sessSt`: the state of `F_AKE` after the first `m` sessions.
* `NoticeRel`: two states of `F_AKE` with the same cursor and the same notices below the
  cursor plus a number of calls.

## Main results

* `drive_noticeRel`: an activation of a hybrid on the adversary port of `F_AKE` has the same
  law from two states related by `NoticeRel` for its number of calls.
* `fake_adv_sim_gap`: for every hybrid `Sm` on the adversary port of `F_AKE`, one of the
  environments `fakeEnv (Sm.fuel + 2) (Sm.fuel + 1)` and `fakeEnv (Sm.fuel + 1) (Sm.fuel + 1)`
  distinguishes X3DH from `Sm` beside the forwarded honest port with gap at least `1/2`.
* `fake_not_ucRealizes`: no simulator on the adversary port gives `UCRealizes` of `F_AKE` by
  X3DH with a constant bound below `1/2`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.X3DHSquare

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.AKE.X3DHSquareGDH CatCrypt.Crypto.PAKE.CPaceSquare
open CatCrypt.Crypto.PAKE.DHExtract CatCrypt.Crypto.Assumptions
open scoped ENNReal

/-! ## The environments -/

/-- Whether an output of the adversary port of the real protocol is a public session key. -/
def ephSome {S W K : Type} : ROut S W K → Bool
  | .eph (some _) => true
  | _ => false

/-- **The environment of the distinguisher.** It starts the session of the party `i` in `i`
with peer `9` for `i < m`, then asks the adversary port for the public session key of the
instance `(tgt, tgt)`; its state is the number of rounds and whether the answer of the adversary
port is a key. -/
noncomputable def fakeEnv {S W K : Type} (m tgt : ℕ) : Strat (ℕ × Bool) (OEv W) (OOut S W K) where
  rounds := m + 1
  init := (0, false)
  next z := SPComp.pure ((z.1 + 1, z.2),
    if z.1 < m then .inl (.newSession z.1 z.1 9 .initiator) else .inr (.ephPub tgt tgt))
  obs z o := SPComp.pure (z.1, Sum.elim (fun _ => z.2) ephSome o)
  next_noFail _ := SPComp.pure_noFail _
  obs_noFail _ _ := SPComp.pure_noFail _

/-- Unfolding lemma of `fakeEnv`: the next event. -/
theorem fakeEnv_next {S W K : Type} (m tgt : ℕ) (z : ℕ × Bool) :
    (fakeEnv (S := S) (W := W) (K := K) m tgt).next z = SPComp.pure ((z.1 + 1, z.2),
      if z.1 < m then .inl (.newSession z.1 z.1 9 .initiator) else .inr (.ephPub tgt tgt)) :=
  rfl

/-- Unfolding lemma of `fakeEnv`: the observation of an output. -/
theorem fakeEnv_obs {S W K : Type} (m tgt : ℕ) (z : ℕ × Bool) (o : OOut S W K) :
    (fakeEnv (S := S) (W := W) (K := K) m tgt).obs z o =
      SPComp.pure (z.1, Sum.elim (fun _ => z.2) ephSome o) :=
  rfl

/-! ## The ideal world -/

/-- The state of `F_AKE` after the sessions `(i, i)` with peer `9` for `i < m`. -/
def sessSt (K : Type) : ℕ → St K
  | 0 => initSt
  | j + 1 => addSession (sessSt K j) (j, j) 9 .initiator

/-- The notice of the session `(i, i)` of `fakeEnv`. -/
def sessNotice (i : ℕ) : Notice := ⟨i, i, 9, .initiator⟩

/-- The sessions not yet started have no record. -/
theorem sessSt_recs (K : Type) : ∀ j i, j ≤ i → (sessSt K j).recs (i, i) = none := by
  intro j
  induction j with
  | zero => intro i _; rfl
  | succ j ih =>
    intro i hi
    have hne : (i, i) ≠ (j, j) := by grind
    simp only [sessSt, addSession]
    split <;> simp [Function.update_of_ne hne, ih i (by omega)]

/-- The notices after the first `m` sessions, and the cursor. -/
theorem sessSt_notices (K : Type) : ∀ j,
    (sessSt K j).notices = (List.range j).map sessNotice ∧ (sessSt K j).cursor = 0 := by
  intro j
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih => grind [sessSt, addSession, sessSt_recs, List.range_succ, sessNotice]

/-- Two states of `F_AKE` with the same cursor and the same notices at the positions below the
cursor plus `k`. -/
def NoticeRel {K : Type} (k : ℕ) (a b : St K) : Prop :=
  a.cursor = b.cursor ∧ ∀ i, i < a.cursor + k → a.notices[i]? = b.notices[i]?

/-- `poll` answers the same from related states, and its states are related for one call
less. -/
theorem pollStep_noticeRel {K : Type} {k : ℕ} {a b : St K} (h : NoticeRel (k + 1) a b) :
    (pollStep a).2 = (pollStep b).2 ∧ NoticeRel k (pollStep a).1 (pollStep b).1 := by
  obtain ⟨hc, hn⟩ := h
  have h0 := hn a.cursor (by omega)
  unfold pollStep
  rw [← hc, ← h0]
  cases a.notices[a.cursor]? with
  | none => exact ⟨rfl, hc, fun i hi => hn i (by grind)⟩
  | some _ => exact ⟨rfl, rfl, fun i hi => hn i (by simp only at hi; omega)⟩

/-- A relation of notices is one of states with the same notices and cursors. -/
theorem NoticeRel.congr {K : Type} {k : ℕ} {a b a' b' : St K} (h : NoticeRel k a b)
    (ha : a'.notices = a.notices ∧ a'.cursor = a.cursor)
    (hb : b'.notices = b.notices ∧ b'.cursor = b.cursor) : NoticeRel k a' b' := by
  unfold NoticeRel at *
  rw [ha.1, ha.2, hb.1, hb.2]
  exact h

/-- `newKeyStep` keeps the notices and the cursor. -/
theorem newKeyStep_notices {K : Type} (t : St K) (x : Inst) (k kf : K) :
    (newKeyStep t x k kf).notices = t.notices ∧ (newKeyStep t x k kf).cursor = t.cursor := by
  unfold newKeyStep
  split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- `newKeyFreshStep` keeps the notices and the cursor. -/
theorem newKeyFreshStep_notices {K : Type} (t : St K) (x : Inst) (k kf : K) :
    (newKeyFreshStep t x k kf).notices = t.notices ∧
      (newKeyFreshStep t x k kf).cursor = t.cursor := by
  unfold newKeyFreshStep
  split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- `impStepOf` keeps the notices and the cursor. -/
theorem impStepOf_notices {K : Type} (imp : Rec K → Bool) (t : St K) (x : Inst) :
    (impStepOf imp t x).notices = t.notices ∧ (impStepOf imp t x).cursor = t.cursor := by
  unfold impStepOf impStep
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

/-- A step of the adversary port of `F_AKE` from related states, followed by continuations
that agree on states related for one call less and equal outputs. -/
theorem advSysImp_bind_noticeRel {K β : Type} (imp : Rec K → Bool) (unlinked : Bool)
    (fresh : K → SPComp K) {k : ℕ} {a b : St K} (h : NoticeRel (k + 1) a b) (g : AEv K)
    (F G : St K × AOut → SPComp β) (hFG : ∀ a' b' o, NoticeRel k a' b' → F (a', o) = G (b', o)) :
    SPComp.bind ((advSysImp imp unlinked fresh).step a g) F =
      SPComp.bind ((advSysImp imp unlinked fresh).step b g) G := by
  have hk : NoticeRel k a b := ⟨h.1, fun i hi => h.2 i (by omega)⟩
  cases g with
  | idle =>
    simp only [advSysImp, SPComp.pure_bind]
    exact hFG _ _ _ hk
  | poll =>
    obtain ⟨h1, h2⟩ := pollStep_noticeRel h
    simp only [advSysImp, SPComp.pure_bind, h1]
    exact hFG _ _ _ h2
  | corrupt pid =>
    simp only [advSysImp, SPComp.pure_bind]
    exact hFG _ _ _ (hk.congr ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
  | impersonate sid pid =>
    simp only [advSysImp, SPComp.pure_bind]
    exact hFG _ _ _ (hk.congr (impStepOf_notices _ _ _) (impStepOf_notices _ _ _))
  | newKey sid pid k' =>
    simp only [advSysImp, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    exact congrArg _ (funext fun kf => hFG _ _ _
      (hk.congr (newKeyStep_notices _ _ _ _) (newKeyStep_notices _ _ _ _)))
  | newKeyUnlinked sid pid k' =>
    simp only [advSysImp, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    refine congrArg _ (funext fun kf => hFG _ _ _ ?_)
    cases unlinked
    · exact hk.congr (newKeyStep_notices _ _ _ _) (newKeyStep_notices _ _ _ _)
    · exact hk.congr (newKeyFreshStep_notices _ _ _ _) (newKeyFreshStep_notices _ _ _ _)

/-- **An activation from related states.** The rest of an activation of a hybrid against the
adversary port of `F_AKE`, with `n + 1` calls left, has the same law of hybrid state and
output from two states related for `n + 1` calls. -/
theorem drive_noticeRel {K σS EA OA : Type} (Sm : MultiHybrid σS EA OA (AEv K) AOut)
    (imp : Rec K → Bool) (unlinked : Bool) (fresh : K → SPComp K) :
    ∀ (n : ℕ) (s : σS) (d : AEv K ⊕ OA) (a b : St K), NoticeRel (n + 1) a b →
      SPComp.map (fun p => (p.1, p.2.2)) (Sm.drive (advSysImp imp unlinked fresh) n s d a) =
        SPComp.map (fun p => (p.1, p.2.2)) (Sm.drive (advSysImp imp unlinked fresh) n s d b) := by
  intro n
  induction n with
  | zero =>
    rintro s (g | o) a b h
    · simp only [MultiHybrid.drive, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
      exact advSysImp_bind_noticeRel imp unlinked fresh h g _ _ fun _ _ _ _ => rfl
    · simp only [MultiHybrid.drive, SPComp.map, SPComp.pure_bind]
  | succ n ih =>
    rintro s (g | o) a b h
    · simp only [MultiHybrid.drive, SPComp.map, SPComp.bind_assoc]
      refine advSysImp_bind_noticeRel imp unlinked fresh h g _ _ fun a' b' o h' =>
        congrArg _ (funext fun r => ?_)
      have := ih r.1 r.2 a' b' h'
      simpa only [SPComp.map] using this
    · simp only [MultiHybrid.drive, SPComp.map, SPComp.pure_bind]

/-- The real state after the sessions `(i, i)` for `i < j`: these have a secret, and the
others have neither a record nor a secret. -/
def RealSessInv {S W K : Type} (j : ℕ) (x : Option Unit × (Unit × RSt S W K)) : Prop :=
  ∀ i, (j ≤ i → x.2.2.st.recs (i, i) = none ∧ x.2.2.eph (i, i) = none) ∧
    (i < j → (x.2.2.eph (i, i)).isSome)

section

variable {S W K : Type} [Field S] [Fintype S] [SampleableType W] [Fintype K] [Nonempty K]
  [Inhabited K] (G : DHGroup S W)

/-- The ideal world of a hybrid `Sm` on the adversary port: `Sm` beside the forwarded honest
port, over `F_AKE`. -/
noncomputable abbrev fakeIdeal {σS : Type}
    (Sm : MultiHybrid σS (RAEv W) (ROut S W K) (AEv K) AOut) :
    Sys ((Unit × σS) × St K) (OEv W) (OOut S W K) :=
  ((MultiHybrid.idSim HEv (HOut K)).tensor Sm).withSub (F_AKE (SPComp.sample K) true)

omit [Field S] [Fintype S] [SampleableType W] [Inhabited K] in
/-- The view of `fakeEnv m tgt` in the ideal world: one activation of `Sm` from its initial
state over the adversary port of `F_AKE` after the `m` sessions. -/
theorem view_fakeIdeal {σS : Type} (Sm : MultiHybrid σS (RAEv W) (ROut S W K) (AEv K) AOut)
    (m tgt : ℕ) :
    view (fakeIdeal Sm) (fakeEnv m tgt) =
      SPComp.map (fun p => (m + 1, ephSome p.2))
        ((Sm.withSub (advSysImp (fun _ => false) true fun _ => SPComp.sample K)).step
          (Sm.init, sessSt K m) (.ephPub tgt tgt)) := by
  have hL : ∀ t h, (F_AKE (SPComp.sample K) true).step t (.inl h) =
      SPComp.map (fun q => (q.1, .inl q.2)) ((honSys (K := K)).step t h) := fun _ _ => rfl
  have hR : ∀ t e, (F_AKE (SPComp.sample K) true).step t (.inr e) =
      SPComp.map (fun q => (q.1, .inr q.2))
        ((advSysImp (fun _ => false) true fun _ => SPComp.sample K).step t e) := fun _ _ => rfl
  have hon : ∀ k j (b f : Bool), j + k = m →
      loop (fakeIdeal Sm) (fun _ => false) (fakeEnv m tgt) (k + 1)
          ((j, b), (((), Sm.init), sessSt K j), f) =
        loop (fakeIdeal Sm) (fun _ => false) (fakeEnv m tgt) 1
          ((m, b), (((), Sm.init), sessSt K m), f) := by
    intro k
    induction k with
    | zero =>
      intro j b f h
      obtain rfl : j = m := by omega
      rfl
    | succ k ih =>
      intro j b f h
      rw [loop]
      simp only [fakeEnv, show j < m by omega, ↓reduceIte, SPComp.pure_bind,
        tensor_idSim_withSub_step_inl Sm _ honSys hL, honSys, SPComp.map, Sum.elim_inl,
        Bool.or_false]
      exact ih (j + 1) b f (by omega)
  change SPComp.map Prod.fst (loop (fakeIdeal Sm) (fun _ => false) (fakeEnv m tgt) (m + 1)
    ((0, false), (((), Sm.init), sessSt K 0), false)) = _
  rw [hon m 0 false false (by omega)]
  simp only [loop, fakeEnv, lt_irrefl, ↓reduceIte, SPComp.pure_bind,
    tensor_idSim_withSub_step_inr Sm _ _ hR, SPComp.map, SPComp.bind_assoc, Sum.elim_inr]

omit [Field S] [Fintype S] [SampleableType W] [Inhabited K] in
/-- The answer of an activation of `Sm` on one event has the same law after `n + 2` and
after `n + 1` sessions, for `n` the fuel of `Sm`. -/
theorem fakeIdeal_out_eq {σS : Type} (Sm : MultiHybrid σS (RAEv W) (ROut S W K) (AEv K) AOut)
    (e : RAEv W) :
    SPComp.map Prod.snd ((Sm.withSub (advSysImp (fun _ => false) true
        fun _ => SPComp.sample K)).step (Sm.init, sessSt K (Sm.fuel + 2)) e) =
      SPComp.map Prod.snd ((Sm.withSub (advSysImp (fun _ => false) true
        fun _ => SPComp.sample K)).step (Sm.init, sessSt K (Sm.fuel + 1)) e) := by
  have hrel : NoticeRel (Sm.fuel + 1) (sessSt K (Sm.fuel + 2)) (sessSt K (Sm.fuel + 1)) := by
    obtain ⟨hA, hA'⟩ := sessSt_notices K (Sm.fuel + 2)
    obtain ⟨hB, hB'⟩ := sessSt_notices K (Sm.fuel + 1)
    refine ⟨hA'.trans hB'.symm, fun i hi => ?_⟩
    rw [hA'] at hi
    simp only [hA, hB, List.getElem?_map, List.getElem?_range, show i < Sm.fuel + 2 by omega,
      show i < Sm.fuel + 1 by omega]
  simp only [MultiHybrid.withSub, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
  refine congrArg _ (funext fun r => ?_)
  have h := congrArg (SPComp.map Prod.snd) (drive_noticeRel Sm (fun _ => false) true
    (fun _ => SPComp.sample K) Sm.fuel r.1 r.2 _ _ hrel)
  simpa only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind] using h

/-! ## The real world -/

/-- A step of the system of a protocol over a keyed game at a state with a key. -/
theorem oprotSys_step_some {τ E O Q A : Type} (P : OProt τ E O Q A) (Kg : KeyedGame Q A)
    (k : Kg.Key) (t : τ × Kg.State) (e : E) :
    (P.sys Kg).step (some k, t) e = SPComp.map (fun p => ((some k, p.1), p.2))
      (SPComp.map (fun x => ((x.1.1, x.2), x.1.2))
        (liftPMF (OracleAdv.run (Kg.oracle k) (P.step t.1 e) t.2))) := by
  simp only [OProt.sys, OProt.keyed, KeyedSys.lazy, KeyedSys.lazyStep, OProt.plugStep,
    sampleFrom_ofPMF_eq_liftPMF, SPComp.map]

/-- A step of the system of a protocol over a keyed game at a state without a key. -/
theorem oprotSys_step_none {τ E O Q A : Type} (P : OProt τ E O Q A) (Kg : KeyedGame Q A)
    (t : τ × Kg.State) (e : E) :
    (P.sys Kg).step (none, t) e =
      SPComp.bind (liftPMF Kg.keyDist) fun k => (P.sys Kg).step (some k, t) e := by
  simp only [OProt.sys, OProt.keyed, KeyedSys.lazy, KeyedSys.lazyStep, ↓reduceIte,
    sampleFrom_ofPMF_eq_liftPMF]

/-- A possible outcome of a lifted distribution is in its support. -/
theorem mem_support_of_isOutcome_liftPMF'' {α : Type} {p : PMF α} {a : α}
    (h : IsOutcome (liftPMF p) a) : a ∈ p.support := by
  obtain ⟨hp, hp', h⟩ := h
  have hm : some (a, hp') ∈ (p.map fun x => some (x, hp)).support := h
  rw [PMF.support_map] at hm
  obtain ⟨x, hx, e⟩ := hm
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  exact e.1 ▸ hx

/-- The steps of the system of a protocol over a keyed game do not fail. -/
theorem oprotSys_noFail {τ E O Q A : Type} (P : OProt τ E O Q A) (Kg : KeyedGame Q A)
    (x : Option Kg.Key × (τ × Kg.State)) (e : E) : SPComp.NoFail ((P.sys Kg).step x e) := by
  have hsome : ∀ k t, SPComp.NoFail ((P.sys Kg).step (some k, t) e) := fun k t => by
    rw [oprotSys_step_some]
    simp only [SPComp.map]
    exact Assumptions.SPComp.bind_noFail (Assumptions.SPComp.bind_noFail (liftPMF_noFail _)
      fun _ => SPComp.pure_noFail _) fun _ => SPComp.pure_noFail _
  obtain ⟨_ | k, t⟩ := x
  · rw [oprotSys_step_none]
    exact Assumptions.SPComp.bind_noFail (liftPMF_noFail _) fun k => hsome k t
  · exact hsome k t

omit [Inhabited K] in
/-- The possible outcomes of a new session `(j, j)` of the real protocol. -/
theorem real_step_newSession (j : ℕ) (x : Option Unit × (Unit × RSt S W K))
    (hx : RealSessInv j x) (y : (Option Unit × (Unit × RSt S W K)) × OOut S W K)
    (hy : IsOutcome ((x3dhRealOf (K := K) (x3dhAlg G)).step x
      (.inl (.newSession j j 9 .initiator))) y) :
    RealSessInv (j + 1) y.1 ∧ y.2 = .inl .ok := by
  have hsome : ∀ (k : Unit) (s : RSt S W K)
      (y : (Option Unit × (Unit × RSt S W K)) × OOut S W K),
      RealSessInv j (some k, ((), s)) →
      IsOutcome ((x3dhRealOf (K := K) (x3dhAlg G)).step (some k, ((), s))
        (.inl (.newSession j j 9 .initiator))) y →
      RealSessInv (j + 1) y.1 ∧ y.2 = .inl .ok := by
    intro k s y hs hy
    have h1 := ((hs j).1 le_rfl).1
    simp only at h1
    have e := oprotSys_step_some (OProt.oracle (Q := OEv W) (A := OOut S W K))
      (realGameK (lazyKDF (D := Inp W) (K := K)) (x3dhAlg G)) k ((), s)
      (.inl (.newSession j j 9 .initiator))
    replace hy := (congrArg (fun c => IsOutcome c y) e).mp hy
    obtain ⟨b, hb, rfl⟩ := isOutcome_map_iff.mp hy
    obtain ⟨a, ha, rfl⟩ := isOutcome_map_iff.mp hb
    have hm := mem_support_of_isOutcome_liftPMF'' ha
    simp only [lazyKDF, realGameK, realHonK, Option.isNone_iff_eq_none, OProt.oracle,
      OracleAdv.run_query, h1, ↓reduceIte, OracleAdv.run, PMF.bind_map, PMF.bind_bind,
      PMF.pure_bind, Function.comp_apply, PMF.support_bind, PMF.support_uniformFintype,
      Set.top_eq_univ, Set.mem_univ, PMF.support_pure, Set.iUnion_true,
      Set.iUnion_singleton_eq_range] at hm
    obtain ⟨yv, rfl⟩ := hm
    refine ⟨fun i => ⟨fun hi => ?_, fun hi => ?_⟩, rfl⟩
    · have hne : (i, i) ≠ (j, j) := by grind
      have h2 := (hs i).1 (by omega)
      simp only at h2 ⊢
      simp [addSession, h1, Function.update_of_ne hne, h2]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · have hne : (i, i) ≠ (j, j) := by grind
        simpa [Function.update_of_ne hne] using (hs i).2 hi
      · simp
  obtain ⟨_ | k, ⟨⟩, s⟩ := x
  · have e := oprotSys_step_none (OProt.oracle (Q := OEv W) (A := OOut S W K))
      (realGameK (lazyKDF (D := Inp W) (K := K)) (x3dhAlg G)) ((), s)
      (.inl (.newSession j j 9 .initiator))
    replace hy := (congrArg (fun c => IsOutcome c y) e).mp hy
    obtain ⟨k, -, hk⟩ := isOutcome_bind hy
    exact hsome k s y hx hk
  · exact hsome k s y hx hy

omit [Inhabited K] in
/-- The possible outcomes of the request of the public session key of `(tgt, tgt)` in the real
protocol after `m` sessions: a key exactly when `tgt < m`. -/
theorem real_step_ephPub (m tgt : ℕ) (x : Option Unit × (Unit × RSt S W K))
    (hx : RealSessInv m x) (y : (Option Unit × (Unit × RSt S W K)) × OOut S W K)
    (hy : IsOutcome ((x3dhRealOf (K := K) (x3dhAlg G)).step x
      (.inr (.ephPub tgt tgt))) y) :
    ∀ b : Bool, Sum.elim (fun _ => b) ephSome y.2 = decide (tgt < m) := by
  have hsome : ∀ (k : Unit) (s : RSt S W K)
      (y : (Option Unit × (Unit × RSt S W K)) × OOut S W K),
      RealSessInv m (some k, ((), s)) →
      IsOutcome ((x3dhRealOf (K := K) (x3dhAlg G)).step (some k, ((), s))
        (.inr (.ephPub tgt tgt))) y →
      ∀ b : Bool, Sum.elim (fun _ => b) ephSome y.2 = decide (tgt < m) := by
    intro k s y hs hy b
    have e := oprotSys_step_some (OProt.oracle (Q := OEv W) (A := OOut S W K))
      (realGameK (lazyKDF (D := Inp W) (K := K)) (x3dhAlg G)) k ((), s) (.inr (.ephPub tgt tgt))
    replace hy := (congrArg (fun c => IsOutcome c y) e).mp hy
    obtain ⟨b, hb, rfl⟩ := isOutcome_map_iff.mp hy
    obtain ⟨a, ha, rfl⟩ := isOutcome_map_iff.mp hb
    have hm := mem_support_of_isOutcome_liftPMF'' ha
    simp only [realGameK, realAdvK, OProt.oracle, OracleAdv.run_query, OracleAdv.run,
      PMF.bind_map, PMF.pure_bind, Function.comp_apply, PMF.support_pure] at hm
    subst hm
    by_cases htm : tgt < m
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((hs tgt).2 htm)
      simp only at hv
      simp [ephSome, ephPubOf, hv, htm]
    · have h2 := ((hs tgt).1 (by omega)).2
      simp only at h2
      simp [ephSome, ephPubOf, h2, htm]
  obtain ⟨_ | k, ⟨⟩, s⟩ := x
  · have e := oprotSys_step_none (OProt.oracle (Q := OEv W) (A := OOut S W K))
      (realGameK (lazyKDF (D := Inp W) (K := K)) (x3dhAlg G)) ((), s) (.inr (.ephPub tgt tgt))
    replace hy := (congrArg (fun c => IsOutcome c y) e).mp hy
    obtain ⟨k, -, hk⟩ := isOutcome_bind hy
    exact hsome k s y hx hk
  · exact hsome k s y hx hy

omit [Inhabited K] in
/-- The possible views of `fakeEnv m tgt` against the real protocol record `tgt < m`. -/
theorem view_real_isOutcome (m tgt : ℕ) (z : ℕ × Bool)
    (hz : IsOutcome (view (x3dhRealOf (K := K) (x3dhAlg G)) (fakeEnv m tgt)) z) :
    z.2 = decide (tgt < m) := by
  have key : ∀ k j (b f : Bool) (x : Option Unit × (Unit × RSt S W K))
      (y : (ℕ × Bool) × (Option Unit × (Unit × RSt S W K)) × Bool), j + k = m →
      RealSessInv j x →
      IsOutcome (loop (x3dhRealOf (K := K) (x3dhAlg G)) (fun _ => false) (fakeEnv m tgt)
        (k + 1) ((j, b), x, f)) y → y.1.2 = decide (tgt < m) := by
    intro k
    induction k with
    | zero =>
      intro j b f x y h hx hy
      obtain rfl : j = m := by omega
      rw [loop, fakeEnv_next] at hy
      simp only [lt_irrefl, ↓reduceIte, SPComp.pure_bind, fakeEnv_obs, loop] at hy
      obtain ⟨q, hq, hy⟩ := isOutcome_bind hy
      rw [← isOutcome_pure_iff.mp hy]
      exact real_step_ephPub G j tgt x hx q hq b
    | succ k ih =>
      intro j b f x y h hx hy
      rw [loop, fakeEnv_next] at hy
      simp only [show j < m by omega, ↓reduceIte, SPComp.pure_bind, fakeEnv_obs] at hy
      obtain ⟨q, hq, hy⟩ := isOutcome_bind hy
      obtain ⟨h1, h2⟩ := real_step_newSession G j x hx q hq
      simp only [h2, Sum.elim_inl] at hy
      exact ih (j + 1) b _ q.1 y (by omega) h1 hy
  obtain ⟨c, hc, rfl⟩ := isOutcome_map_iff.mp hz
  exact key m 0 false false _ c (by omega)
    (fun i => ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h (Nat.not_lt_zero _)⟩) hc

omit [Inhabited K] in
/-- The real protocol accepts `fakeEnv m tgt` with the distinguisher `d` with probability `1`
when `d` accepts every view with the flag `tgt < m`. -/
theorem prTrue_view_real (m tgt : ℕ) (d : ℕ × Bool → SPComp Bool)
    (hd : ∀ z : ℕ × Bool, z.2 = decide (tgt < m) → d z = SPComp.pure true) (h : Heap) :
    prTrue (SPComp.bind (view (x3dhRealOf (K := K) (x3dhAlg G)) (fakeEnv m tgt)) d) h = 1 := by
  rw [bind_congr_isOutcome (g := fun _ => SPComp.pure true)
    fun z hz => hd z (view_real_isOutcome G m tgt z hz)]
  refine prTrue_bind_const_true _ ?_ h
  simp only [view, run, SPComp.map]
  exact Assumptions.SPComp.bind_noFail (loop_noFail _ _ _ (oprotSys_noFail _ _) _ _)
    fun _ => SPComp.pure_noFail _

/-! ## The gap -/

/-- A computation followed by a test and by its negation accepts with total probability at most
`1`. -/
theorem prTrue_add_not_le {β : Type} (c : SPComp β) (q : β → Bool) (h : Heap) :
    prTrue (SPComp.bind c fun r => SPComp.pure (q r)) h +
      prTrue (SPComp.bind c fun r => SPComp.pure (!q r)) h ≤ 1 := by
  have hs := prTrue_bind_split c (fun _ => SPComp.pure true) q h
  have hA := prTrue_bind_le_of_le c (fun r => SPComp.pure (q r))
    (fun r => if q r then SPComp.pure true else SPComp.fail) h
    (fun r h' => by cases q r <;> simp [prTrue_pure, prTrue_fail])
  have hB := prTrue_bind_le_of_le c (fun r => SPComp.pure (!q r))
    (fun r => if q r then SPComp.fail else SPComp.pure true) h
    (fun r h' => by cases q r <;> simp [prTrue_pure, prTrue_fail])
  calc _ ≤ _ + _ := add_le_add hA hB
    _ = _ := by rw [add_comm, ← hs]
    _ ≤ 1 := prTrue_le_one _ _

/-- Two probabilities of total at most `1`: one of them is at distance at least `1/2` from `1`. -/
theorem half_le_absDiff_one {a b : ℝ≥0∞} (h : a + b ≤ 1) :
    1 / 2 ≤ absDiff 1 a ∨ 1 / 2 ≤ absDiff 1 b := by
  unfold absDiff
  have ha1 : a ≤ 1 := le_trans le_self_add h
  have hb : b ≤ 1 - a :=
    ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top ENNReal.one_ne_top ha1) h
  rcases le_total a (1 / 2) with ha | ha
  · left
    refine le_trans ?_ le_sup_left
    calc (1 : ℝ≥0∞) / 2 = 1 - 1 / 2 := by rw [one_div, ENNReal.one_sub_inv_two]
      _ ≤ 1 - a := tsub_le_tsub_left ha 1
  · right
    refine le_trans ?_ le_sup_left
    calc (1 : ℝ≥0∞) / 2 ≤ a := ha
      _ = 1 - (1 - a) := (ENNReal.sub_sub_cancel ENNReal.one_ne_top ha1).symm
      _ ≤ 1 - b := tsub_le_tsub_left hb 1

omit [Inhabited K] in
/-- **No simulator on the adversary port of `F_AKE` follows the honest port.** For every
hybrid `Sm` on the adversary port there is an environment with gap at least `1/2`: it starts
`Sm.fuel + 2` or `Sm.fuel + 1` sessions and asks for the ephemeral key of the instance
`Sm.fuel + 1`; `poll` shows one notice per call and every other answer of the adversary port is
an acknowledgement, so the activation of `Sm` has the same distribution in both runs. -/
theorem fake_adv_sim_gap {σS : Type}
    (Sm : MultiHybrid σS (RAEv W) (ROut S W K) (AEv K) AOut) :
    ∃ (ζ : Type) (Z : Env (Strat ζ (OEv W) (OOut S W K)) ζ),
      (1 / 2 : ℝ≥0∞) ≤ Env.gap (view (x3dhRealOf (K := K) (x3dhAlg G)))
        (view (((MultiHybrid.idSim HEv (HOut K)).tensor Sm).withSub
          (F_AKE (SPComp.sample K) true))) Z := by
  have hout := fakeIdeal_out_eq Sm (.ephPub (Sm.fuel + 1) (Sm.fuel + 1))
  have hpA : ∀ h, prTrue (SPComp.bind (view (fakeIdeal Sm) (fakeEnv (Sm.fuel + 2) (Sm.fuel + 1)))
      fun z => SPComp.pure z.2) h = prTrue (SPComp.bind (SPComp.map Prod.snd
        ((Sm.withSub (advSysImp (fun _ => false) true fun _ => SPComp.sample K)).step
          (Sm.init, sessSt K (Sm.fuel + 2)) (.ephPub (Sm.fuel + 1) (Sm.fuel + 1))))
        fun r => SPComp.pure (ephSome r)) h := by
    intro h
    rw [view_fakeIdeal]
    simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
  have hpB : ∀ h, prTrue (SPComp.bind (view (fakeIdeal Sm) (fakeEnv (Sm.fuel + 1) (Sm.fuel + 1)))
      fun z => SPComp.pure (!z.2)) h = prTrue (SPComp.bind (SPComp.map Prod.snd
        ((Sm.withSub (advSysImp (fun _ => false) true fun _ => SPComp.sample K)).step
          (Sm.init, sessSt K (Sm.fuel + 2)) (.ephPub (Sm.fuel + 1) (Sm.fuel + 1))))
        fun r => SPComp.pure (!ephSome r)) h := by
    intro h
    rw [view_fakeIdeal, hout]
    simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
  have hrA := prTrue_view_real (K := K) G (Sm.fuel + 2) (Sm.fuel + 1) (fun z => SPComp.pure z.2)
    (fun z hz => by simp [hz]) Heap.empty
  have hrB := prTrue_view_real (K := K) G (Sm.fuel + 1) (Sm.fuel + 1) (fun z => SPComp.pure (!z.2))
    (fun z hz => by simp [hz]) Heap.empty
  rcases half_le_absDiff_one (prTrue_add_not_le _ ephSome Heap.empty) with h | h
  · refine ⟨_, ⟨fakeEnv (Sm.fuel + 2) (Sm.fuel + 1), Heap.empty, fun z => SPComp.pure z.2⟩, ?_⟩
    simp only [Env.gap]
    rw [hrA, hpA]
    exact h
  · refine ⟨_, ⟨fakeEnv (Sm.fuel + 1) (Sm.fuel + 1), Heap.empty,
      fun z => SPComp.pure (!z.2)⟩, ?_⟩
    simp only [Env.gap]
    rw [hrB, hpB]
    exact h

omit [Inhabited K] in
/-- No simulator on the adversary port gives `UCRealizes` of `F_AKE` by X3DH, the honest port
forwarded, with a constant bound below `1/2`. -/
theorem fake_not_ucRealizes {σS : Type}
    (Sm : MultiHybrid σS (RAEv W) (ROut S W K) (AEv K) AOut)
    {VA : PubView (RAEv W) (ROut S W K)} {WA : PubView (AEv K) AOut} (hS : Sm.Opaque VA WA)
    (ε : ℝ≥0∞) (hε : ε < 1 / 2) :
    ¬ UCRealizes keHonView (x3dhRealOf (K := K) (x3dhAlg G)) (F_AKE (SPComp.sample K) true)
      Sm hS (fun _ _ => ε) := by
  intro h
  obtain ⟨ζ, Z, hZ⟩ := fake_adv_sim_gap G Sm
  exact absurd (le_trans hZ (h.2 ζ Z)) (not_le.mpr hε)

end

end CatCrypt.Crypto.AKE.X3DHSquare
