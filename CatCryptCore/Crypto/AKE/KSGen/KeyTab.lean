/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.KSGen.Link

/-!
# Generic key-schedule square: the table of the copy and the absence of orphan handles

The parts of `TLSSquareKSVert` (section `KeyTab`) and of `TLSSquareKSCouple` (sections
`TabFrame`, `TabFrameKS`, `NoOrphan`, `NoOrphanFrame`) that are about the split copy
`gksSplit I ns` and not about the TLS message flow, at an arbitrary instance `I` and list of
key names `ns`.

* `run_inv_usesOnceG`, `usesOnce_falseG`, `simOracle_inv_usesOnceG`, `keyStep_tabG`: an invariant
  of the oracle states that every step at a query off a coordinate keeps holds along a run that
  never asks the coordinate, through a protocol whose programs do the same; a query of a key
  package other than a registration keeps its table.
* `isumOracle_tab_offG`, `split_tab_off`, `split_latch_mono`: a query of `gksSplit I ns` other
  than an extract or expand step of a derived name `m` keeps the table of `m`; an ended latch stays
  ended.
* `tabOfG`, `TabKeyG`, `split_persist`, `split_get`, `KCtxG`: the key the table of the copy records
  at a handle; a recorded key stays recorded, and a `get` that answers a key leaves it recorded
  (`SplitFacts.persist`, `SplitFacts.get` of TLS, proved here at every instance).
* `AppTabG`: **the keys of the copy are recorded in its table** at the handles `hdl d n` of the
  completion data `d` (TLS `AppTab` with `appHdl`), with `AppTabG.persist` and `AppTabG.mono`.
* `NoOrphanG`, `noOrphanG_init`, `noOrphanG_frame`: **no orphan handles of key names**: every
  recorded handle at a key name belongs to the completion of a session that holds a key, or
  satisfies `Dead`, or the latch has ended. It holds initially when no key name has a zero key, and
  it is kept by every program that asks no extract or expand step of a key name and keeps the
  completed sessions (the events that complete no session).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.KSGen

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.TLS.KeySchedule (Pat)
open CatCrypt.GameLang

/-! ## Invariants along runs that avoid a coordinate -/

section TabFrame

/-- **A run that asks no query of a coordinate keeps an invariant** that the steps at the other
queries keep. -/
theorem run_inv_usesOnceG {Q R β S : Type} (O : S → Q → PMF (R × S)) (ν : Q → Bool)
    (M : S → Prop) (hO : ∀ s q, ν q = false → M s → ∀ z ∈ (O s q).support, M z.2)
    (P : OracleAdv Q R β) (hP : UsesOnce ν true P) (s : S) (hs : M s) :
    ∀ z ∈ (OracleAdv.run O P s).support, M z.2 := by
  induction P generalizing s with
  | ret a =>
    intro z hz
    rw [OracleAdv.run_ret, PMF.mem_support_pure_iff] at hz
    subst hz
    exact hs
  | rand p k ih =>
    intro z hz
    rw [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hz
    obtain ⟨b, -, hz⟩ := hz
    exact ih b (hP b) s hs z hz
  | query q k ih =>
    intro z hz
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hz
    obtain ⟨x, hx, hz⟩ := hz
    have hν : ν q = false := by
      cases h : ν q
      · rfl
      · exact absurd (hP.1 h) (by simp)
    exact ih x.1 (by simpa [hν] using hP.2 x.1) x.2 (hO s q hν hs x hx) z hz

/-- No query satisfies the empty coordinate. -/
theorem usesOnce_falseG {Q R β : Type} (P : OracleAdv Q R β) :
    UsesOnce (fun _ => false) true P := by
  induction P with
  | ret a => trivial
  | rand p k ih => exact fun x => ih x
  | query q k ih => exact ⟨fun h => absurd h (by simp), fun a => by simpa using ih a⟩

/-- **An invariant of the inner states passes through a protocol** at the outer queries whose
programs ask no query of the coordinate. -/
theorem simOracle_inv_usesOnceG {Q R Q' R' Su U : Type}
    (impl : Su → Q → OracleAdv Q' R' (R × Su))
    (O : U → Q' → PMF (R' × U)) (ν : Q' → Bool) (ν' : Q → Bool) (M : U → Prop)
    (himpl : ∀ u q, UsesOnce ν (!ν' q) (impl u q))
    (hO : ∀ s q, ν q = false → M s → ∀ z ∈ (O s q).support, M z.2) :
    ∀ s q, ν' q = false → M s.2 → ∀ z ∈ (OracleAdv.simOracle impl O s q).support, M z.2.2 := by
  intro s q hq hs z hz
  simp only [OracleAdv.simOracle, PMF.support_map, Set.mem_image] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact run_inv_usesOnceG O ν M hO (impl s.1 q) (by simpa [hq] using himpl s.1 q) s.2 hs y hy

/-- **A query of a key package other than a registration keeps its table.** -/
theorem keyStep_tabG {N L SH SQ SA W A Hs Sec : Type} [DecidableEq N] [DecidableEq L]
    [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec]
    (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool) (ideal evl : Bool)
    (pat : Pat) (σ : KPSt N L SH W A Hs Sec)
    (c : CQ N L SH SQ W A Hs Sec) (hc : ∀ h hon k, c ≠ .set h hon k) :
    ∀ z ∈ (keyStep (SA := SA) u f dom ideal evl pat σ c).support, z.2.tab = σ.tab := by
  intro z hz
  cases c with
  | set h hon k => exact absurd rfl (hc h hon k)
  | get h =>
    simp only [keyStep] at hz
    split at hz <;> simp_all
  | has h =>
    simp only [keyStep] at hz
    split at hz <;> simp_all
  | eval h x =>
    simp only [keyStep] at hz
    split at hz
    · simp_all
    · split_ifs at hz
      · split at hz
        · simp_all
        · rw [PMF.mem_support_map_iff] at hz
          obtain ⟨v, -, rfl⟩ := hz
          rfl
      · simp_all
      · simp_all
  | xtr h₁ h₂ => simp_all [keyStep]
  | xpd h a => simp_all [keyStep]
  | hash a => simp_all [keyStep]
  | srcOwn q => simp_all [keyStep]
  | srcXtr sh salt => simp_all [keyStep]

end TabFrame

/-! ## The tables of the split copy -/

section SplitTab

variable {N L SH SQ SA W A Hs Sec : Type} [DecidableEq N] [DecidableEq L] [DecidableEq SH]
  [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec] [Fintype N]
  (I : KDInst N L SH SQ SA W A Hs Sec) (ns : List N)

/-- **A query of the indexed sum that registers no key of `m` keeps the table of `m`.** -/
theorem isumOracle_tab_offG (m : N) (s : isumState (KCmpG I ns)) (d : HQ N L SH SQ W A Hs Sec)
    (hd : nuI m d = false) :
    ∀ z ∈ (isumOracle (KCmpG I ns) s d).support, (z.2 (.key m)).2.tab = (s (.key m)).2.tab := by
  intro z hz
  rw [isumOracle, PMF.mem_support_map_iff] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  rcases d with ⟨i, c⟩
  by_cases hi : i = .key m
  · subst hi
    simp only [Function.update_self]
    rw [lazyStep, PMF.mem_support_bind_iff] at hr
    obtain ⟨k, -, hr⟩ := hr
    rw [PMF.mem_support_map_iff] at hr
    obtain ⟨r', hr', rfl⟩ := hr
    have hc : ∀ h hon v, c ≠ .set h hon v := by
      rintro h hon v rfl
      simp [nuI] at hd
    simp only [KCmpG, compF, kpF] at hr'
    split_ifs at hr' with hsp
    · cases c <;> first
        | exact absurd rfl (hc _ _ _)
        | exact keyStep_tabG _ _ _ _ _ _ _ _ hc _ (by simpa [splitStep] using hr')
    · exact keyStep_tabG _ _ _ _ _ _ _ _ hc _ hr'
  · exact congrArg (fun x => x.2.tab) (Function.update_of_ne (Ne.symm hi) r.2 s)

/-- **A query of the copy other than an extract or expand step of a derived name `m`** keeps the
table of `m`. -/
theorem split_tab_off (m : N) (hder : I.G.derived m = true) (st : (gksSplit I ns).State)
    (q : HQ N L SH SQ W A Hs Sec) (hq : nuL m q = false) :
    ∀ z ∈ ((gksSplit I ns).oracle () st q).support,
      (z.2.2.2.2 (.key m)).2.tab = (st.2.2.2 (.key m)).2.tab := by
  rw [← ovTop_none]
  unfold ovTop
  have h0 : ∀ (s : isumState (KCmpG I ns)) (d : HQ N L SH SQ W A Hs Sec), nuI m d = false →
      (s (.key m)).2.tab = (st.2.2.2 (.key m)).2.tab →
      ∀ z ∈ (ovI I ns (fun _ => none) s d).support,
        (z.2 (.key m)).2.tab = (st.2.2.2 (.key m)).2.tab := by
    intro s d hd hs z hz
    rw [ovI_none] at hz
    rw [isumOracle_tab_offG I ns m s d hd z hz, hs]
  have h1 := simOracle_inv_usesOnceG
    (latchProt (Q := HQ N L SH SQ W A Hs Sec) endA deadA).impl
    (ovI I ns (fun _ => none)) (nuI m) (nuI m)
    (fun s : isumState (KCmpG I ns) => (s (.key m)).2.tab = (st.2.2.2 (.key m)).2.tab)
    (fun u q => usesOnce_latch (nuI m) u q) h0
  have h2 := simOracle_inv_usesOnceG (layer I allN).impl _ (nuI m) (nuL m)
    (fun s : Option Bool × isumState (KCmpG I ns) =>
      (s.2 (.key m)).2.tab = (st.2.2.2 (.key m)).2.tab)
    (fun u q => usesOnce_layer I m hder u q) h1
  have h3 := simOracle_inv_usesOnceG (outL I).impl _ (nuL m) (nuL m)
    (fun s : Unit × (Option Bool × isumState (KCmpG I ns)) =>
      (s.2.2 (.key m)).2.tab = (st.2.2.2 (.key m)).2.tab)
    (fun u q => usesOnce_outL I m u q) h2
  exact h3 st q hq rfl

/-- **An ended latch of the copy stays ended.** -/
theorem split_latch_mono (st : (gksSplit I ns).State) (q : HQ N L SH SQ W A Hs Sec)
    (hs : st.2.2.1.isSome = true) :
    ∀ z ∈ ((gksSplit I ns).oracle () st q).support, z.2.2.2.1.isSome = true := by
  rw [← ovTop_none]
  unfold ovTop
  have h1 : ∀ (s : Option Bool × isumState (KCmpG I ns)) (d : HQ N L SH SQ W A Hs Sec),
      (fun _ => false) d = false → s.1.isSome = true →
      ∀ z ∈ (OracleAdv.simOracle (latchProt (Q := HQ N L SH SQ W A Hs Sec) endA
        deadA).impl (ovI I ns (fun _ => none)) s d).support, z.2.1.isSome = true := by
    rintro ⟨b, s⟩ d - hb z hz
    obtain ⟨b, rfl⟩ := Option.isSome_iff_exists.mp hb
    rw [simOracle_latch_some, PMF.mem_support_pure_iff] at hz
    subst hz
    rfl
  have h2 := simOracle_inv_usesOnceG (layer I allN).impl _ (fun _ => false)
    (fun _ => false) (fun s : Option Bool × isumState (KCmpG I ns) => s.1.isSome = true)
    (fun u q => by simpa using usesOnce_falseG _) h1
  have h3 := simOracle_inv_usesOnceG (outL I).impl _ (fun _ => false) (fun _ => false)
    (fun s : Unit × (Option Bool × isumState (KCmpG I ns)) => s.2.1.isSome = true)
    (fun u q => by simpa using usesOnce_falseG _) h2
  exact h3 st q rfl hs

/-- The key and honesty that the key package at the name of `g` records at `g`, in the state
`st` of the copy. -/
def tabOfG (st : (gksSplit I ns).State) (g : GH N SH A) : Option (Sec × Bool) :=
  (tabAt I (cfgIdeal I) (inList ns) st.2.2.2 g.name).tab g

/-- The table of the copy records the key `k` at the handle `g`. -/
def TabKeyG (st : (gksSplit I ns).State) (g : GH N SH A) (k : Sec) : Prop :=
  ∃ b, tabOfG I ns st g = some (k, b)

/-- **A recorded key stays recorded under every query** (`SplitFacts.persist` of TLS). -/
theorem split_persist (st : (gksSplit I ns).State) (q : HQ N L SH SQ W A Hs Sec) :
    ∀ z ∈ ((gksSplit I ns).oracle () st q).support,
      ∀ g k, TabKeyG I ns st g k → TabKeyG I ns z.2 g k :=
  fun _ hz g k ⟨b, hb⟩ => ⟨b, gksSplit_persist (I := I) ns q g.name g (k, b) hb hz⟩

/-- **A `get` that answers a key leaves it recorded at its handle** (`SplitFacts.get` of TLS). -/
theorem split_get (st : (gksSplit I ns).State) (g : GH N SH A) :
    ∀ z ∈ ((gksSplit I ns).oracle () st (⟨.key g.name, .get g⟩ : HQ N L SH SQ W A Hs Sec)).support,
      ∀ k hon, z.1.2 = .key k hon → TabKeyG I ns z.2 g k :=
  fun _ hz k hon hk => ⟨hon, (gksSplit_get_recorded (I := I) ns g hz k hon hk).2⟩

/-- The entries of `T` are recorded in the table of the copy. -/
def KCtxG (T : GH N SH A → Sec → Prop) (st : (gksSplit I ns).State) : Prop :=
  ∀ g k, T g k → TabKeyG I ns st g k

theorem KCtxG.step {T : GH N SH A → Sec → Prop} {st : (gksSplit I ns).State}
    (h : KCtxG I ns T st) {q : HQ N L SH SQ W A Hs Sec} {z}
    (hz : z ∈ ((gksSplit I ns).oracle () st q).support) : KCtxG I ns T z.2 :=
  fun g k hT => split_persist I ns st q z hz g k (h g k hT)

/-- **Entries recorded at the start stay recorded along every run** against the copy. -/
theorem run_tabKey_persist {β : Type}
    (P : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) β)
    (st : (gksSplit I ns).State) :
    ∀ w ∈ (OracleAdv.run ((gksSplit I ns).oracle ()) P st).support,
      ∀ g k, TabKeyG I ns st g k → TabKeyG I ns w.2 g k := by
  intro w hw g k hk
  exact OracleAdv.run_support_inv _ (fun s => TabKeyG I ns s g k)
    (fun s d x hs hx => split_persist I ns s d x hx g k hs) P st hk w hw

end SplitTab

/-! ## The keys of the copy in its table -/

section AppTab

variable {N L SH SQ SA W A Hs Sec K D : Type} [DecidableEq N] [DecidableEq L] [DecidableEq SH]
  [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec] [Fintype N]
  (I : KDInst N L SH SQ SA W A Hs Sec) (ns : List N)
  (hdl : D → N → GH N SH A) (comp : K → N → Sec)

/-- **The keys of the copy are recorded in its table**: a session of the copy with completion
data `d` and key `kk` has the component `comp kk n` of its key recorded at the handle `hdl d n`,
for every name `n` of `ns'` (TLS `AppTab`: `ns'` = CAT, SAT, EAM, `hdl` = `appHdl`). -/
def AppTabG (ns' : List N) (u : St K) (dn : Inst → Option D) (st : (gksSplit I ns).State) :
    Prop :=
  ∀ x d kk, dn x = some d → keyOf u x = some kk → ∀ n ∈ ns', TabKeyG I ns st (hdl d n) (comp kk n)

variable {I ns hdl comp}

theorem AppTabG.persist {ns' : List N} {u : St K} {dn : Inst → Option D}
    {st st' : (gksSplit I ns).State} (h : AppTabG I ns hdl comp ns' u dn st)
    (hp : ∀ g k, TabKeyG I ns st g k → TabKeyG I ns st' g k) :
    AppTabG I ns hdl comp ns' u dn st' :=
  fun x d kk hd hk n hn => hp _ _ (h x d kk hd hk n hn)

theorem AppTabG.mono {ns' : List N} {u u' : St K} {dn dn' : Inst → Option D}
    {st : (gksSplit I ns).State} (h : AppTabG I ns hdl comp ns' u dn st)
    (hd : ∀ x d, dn' x = some d → dn x = some d)
    (hk : ∀ x kk, keyOf u' x = some kk → keyOf u x = some kk) :
    AppTabG I ns hdl comp ns' u' dn' st :=
  fun x d kk h1 h2 => h x d kk (hd x d h1) (hk x kk h2)

/-- **A step of the copy along a run keeps the table relation** when it changes neither the
completion data nor the keys of the copy (`AppTab.tame` with `AppTab.persist` of TLS). -/
theorem AppTabG.run {ns' : List N} {u : St K} {dn : Inst → Option D} {β : Type}
    {st : (gksSplit I ns).State} (h : AppTabG I ns hdl comp ns' u dn st)
    (P : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) β) :
    ∀ w ∈ (OracleAdv.run ((gksSplit I ns).oracle ()) P st).support,
      AppTabG I ns hdl comp ns' u dn w.2 :=
  fun w hw => h.persist (run_tabKey_persist I ns P st w hw)

end AppTab

/-! ## No orphan handles -/

section NoOrphan

variable {N L SH SQ SA W A Hs Sec K D : Type} [DecidableEq N] [DecidableEq L] [DecidableEq SH]
  [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec] [Fintype N]
  (I : KDInst N L SH SQ SA W A Hs Sec) (ns : List N)

/-- **No orphan handles of key names** in a state of the copy, for a predicate `Dead` of handles
and the handles `HdlOf st d` of a completion `d`: every recorded handle at a key name is a handle of
the completion of a session that holds a key, or satisfies `Dead`, or the latch of the copy has
ended (TLS `NoOrphan` with `HdlOf` = `AppHdlOf`). -/
def NoOrphanG (Dead : GH N SH A → Prop) (HdlOf : (gksSplit I ns).State → D → GH N SH A → Prop)
    (u : St K) (dn : Inst → Option D) (st : (gksSplit I ns).State) : Prop :=
  ∀ g kb, g.name ∈ ns → tabOfG I ns st g = some kb →
    st.2.2.1.isSome ∨ Dead g ∨ ∃ z d kk, dn z = some d ∧ keyOf u z = some kk ∧ HdlOf st d g

/-- **The initial state of the copy has no orphan handles** when no key name has a zero key:
the tables of the key names are empty. -/
theorem noOrphanG_init (Dead : GH N SH A → Prop)
    (HdlOf : (gksSplit I ns).State → D → GH N SH A → Prop) (u : St K) (dn : Inst → Option D)
    (hz : ∀ m ∈ ns, I.G.zeroH m = false) :
    NoOrphanG I ns Dead HdlOf u dn (gksSplit I ns).init := by
  intro g kb hg hk
  exfalso
  change (kpInit (I.zeroOf g.name)).tab g = some kb at hk
  simp [kpInit, KDInst.zeroOf, hz g.name hg] at hk

/-- The completion data and the keys of the sessions persist from `(u, dn)` to `(u', dn')`. -/
def KeepsKeyedG (u : St K) (dn : Inst → Option D) (u' : St K) (dn' : Inst → Option D) : Prop :=
  (∀ z d, dn z = some d → dn' z = some d) ∧ ∀ z kk, keyOf u z = some kk → keyOf u' z = some kk

/-- **`NoOrphanG` over a program that asks no extract or expand step of a key name** and keeps
the completed sessions (the events that complete no session; `noOrphan_frame` of TLS): the tables
of the key names are unchanged, an ended latch stays ended, and the completed sessions keep their
completion data and keys; the handles of a completion are kept by `hH`. -/
theorem noOrphanG_frame {β : Type} (hder : ∀ m ∈ ns, I.G.derived m = true)
    (Dead : GH N SH A → Prop) (HdlOf : (gksSplit I ns).State → D → GH N SH A → Prop)
    (u : St K) (dn : Inst → Option D) (st : (gksSplit I ns).State)
    (hJ : NoOrphanG I ns Dead HdlOf u dn st)
    (P : OracleAdv (HQ N L SH SQ W A Hs Sec) (HA N SH SA A Hs Sec) β)
    (hP : ∀ m ∈ ns, UsesOnce (nuL m) true P)
    (out : β → St K × (Inst → Option D))
    (hK : ∀ w ∈ (OracleAdv.run ((gksSplit I ns).oracle ()) P st).support,
      KeepsKeyedG u dn (out w.1).1 (out w.1).2)
    (hH : ∀ w ∈ (OracleAdv.run ((gksSplit I ns).oracle ()) P st).support,
      ∀ d g, HdlOf st d g → HdlOf w.2 d g) :
    ∀ w ∈ (OracleAdv.run ((gksSplit I ns).oracle ()) P st).support,
      NoOrphanG I ns Dead HdlOf (out w.1).1 (out w.1).2 w.2 := by
  intro w hw g kb hg hk
  have hT : (w.2.2.2.2 (.key g.name)).2.tab = (st.2.2.2 (.key g.name)).2.tab :=
    run_inv_usesOnceG _ (nuL g.name)
      (fun s => (s.2.2.2 (.key g.name)).2.tab = (st.2.2.2 (.key g.name)).2.tab)
      (fun s q hq hs z hz => (split_tab_off I ns g.name (hder _ hg) s q hq z hz).trans hs) _
      (hP g.name hg) st rfl w hw
  have hL : st.2.2.1.isSome = true → w.2.2.2.1.isSome = true := fun h =>
    OracleAdv.run_support_inv _ (fun s => s.2.2.1.isSome = true)
      (fun s d x hs hx => split_latch_mono I ns s d hs x hx) _ st h w hw
  have hk0 : tabOfG I ns st g = some kb := by
    have := congrFun hT g
    change (w.2.2.2.2 (.key g.name)).2.tab g = some kb at hk
    change (st.2.2.2 (.key g.name)).2.tab g = some kb
    rw [← this]
    exact hk
  rcases hJ g kb hg hk0 with h | h | ⟨z, d, kk, hd, hkk, ha⟩
  · exact Or.inl (hL h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨z, d, kk, (hK w hw).1 z d hd, (hK w hw).2 z kk hkk, hH w hw d g ha⟩)

end NoOrphan

end CatCrypt.Crypto.AKE.KSGen
