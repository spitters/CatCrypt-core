/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.KSGen.Interface
public import CatCryptCore.Crypto.OracleAllQ
public import CatCryptCore.XDijkstra.Rel.XRelQ0

/-!
# Generic key-schedule square: two copies equal up to the honest key values

The coupling of two runs of the split copy `gksSplit I ns` whose states agree except at the
honest table values of the key packages of the session-key names `ns`, at an arbitrary instance.
The TLS proof (`TLSSquareKSCouple`, sections ARel to TopRel) states it at `tlsInst π` and the
four application names, with the facts about the graph of TLS proved by computation; here the
only fact about the graph is that no session-key name keys a derivation (`KSSpec.WF.key_leaf`).

* `ARel`, `couples_map₂`, `run_arel`, `simOracle_arel`, `couples_support`, `ARel.bind_ret`,
  `arel_of_allQ`: **relational runs over two oracles**.
* `KPRel` and its lemmas, `regK_rel`, `CAEq`, `keyStep_rel`, `splitStep_rel`, `reTabO`: two states
  of a key package equal except at the honest table values.
* `TRIc`, `TRI`, `NoKeyEval`, `isNsGet`, `AnsEqG`, `ansEqG_eq`, `isum_rel_eq`, `isum_rel_app`,
  `patchI`, `ovI_set`, `TRI_patch`, `ovI_rel`: the indexed sum of the copy.
* `LGuard`, `allQ_doXpd`, `allQ_doXtr`, `arel_latch`, `arel_layer`, `arel_outL`: the programs of
  the latch, the layer and the interface ask no evaluation under and no read of a session-key name
  of their own, when session-key names key nothing.
* `TRT`, `TRT_refl`, `ovTop_rel`: **the patched copy oracles from related states**: `ovTop I ns p`
  and `ovTop I ns p'` (values only at session-key names) from states equal up to the honest table
  values of the session-key packages, at a query that evaluates under no session-key name, answer
  equally up to the value of a key read at a session-key name and keep the relation.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.KSGen

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.TLS.KeySchedule (Pat patAct)
open CatCrypt.GameLang
open CatCrypt.XDijkstra (Couples Couples_pure Couples_bind Couples_same Couples_mono_rel)

/-! ## Relational runs of programs over two oracles -/

section ARel

variable {D R : Type}

/-- **Two programs related at the answers `Rq`**: they ask the same queries, each satisfying
`G`, draw from the same distributions and continue in related ways from answers related by
`Rq`; the results are related by `Rout`. -/
inductive ARel (G : D → Prop) (Rq : D → R → R → Prop) {α β : Type} (Rout : α → β → Prop) :
    OracleAdv D R α → OracleAdv D R β → Prop where
  | ret {a b} : Rout a b → ARel G Rq Rout (.ret a) (.ret b)
  | rand {γ : Type} {p : PMF γ} {k k'} : (∀ c, ARel G Rq Rout (k c) (k' c)) →
      ARel G Rq Rout (.rand p k) (.rand p k')
  | query {d k k'} : G d → (∀ a a', Rq d a a' → ARel G Rq Rout (k a) (k' a')) →
      ARel G Rq Rout (.query d k) (.query d k')

/-- Images of coupled distributions under two maps are coupled. -/
theorem couples_map₂ {X Y X' Y' : Type} {μ : PMF X} {ν : PMF Y} {Q : X → Y → Prop}
    (h : Couples μ ν Q) (f : X → X') (g : Y → Y') (Q' : X' → Y' → Prop)
    (hfg : ∀ x y, Q x y → Q' (f x) (g y)) : Couples (μ.map f) (ν.map g) Q' := by
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  exact Couples_bind h fun x y hxy => Couples_pure (hfg x y hxy)

/-- **The run of two related programs** against two oracles whose answers to a query of `G`
are coupled for `Rq` and a relation `T` of the states. -/
theorem run_arel {S S' α β : Type} {G : D → Prop} {Rq : D → R → R → Prop}
    {Rout : α → β → Prop} (T : S → S' → Prop) (O : S → D → PMF (R × S))
    (O' : S' → D → PMF (R × S'))
    (hO : ∀ g g' d, G d → T g g' →
      Couples (O g d) (O' g' d) (fun x y => Rq d x.1 y.1 ∧ T x.2 y.2))
    {P : OracleAdv D R α} {P' : OracleAdv D R β} (hP : ARel G Rq Rout P P')
    (g : S) (g' : S') (hg : T g g') :
    Couples (OracleAdv.run O P g) (OracleAdv.run O' P' g')
      (fun x y => Rout x.1 y.1 ∧ T x.2 y.2) := by
  induction hP generalizing g g' with
  | ret h => exact Couples_pure ⟨h, hg⟩
  | rand _ ih =>
    simp only [OracleAdv.run_rand]
    refine Couples_bind (Couples_same _) fun c c' hc => ?_
    obtain rfl : c = c' := hc
    exact ih c g g' hg
  | query hd _ ih =>
    simp only [OracleAdv.run_query]
    exact Couples_bind (hO g g' _ hd hg) fun x y hxy => ih x.1 y.1 hxy.1 x.2 y.2 hxy.2

/-- **The relation through a protocol layer.** -/
theorem simOracle_arel {Su U U' D' R' : Type} (impl : Su → D → OracleAdv D' R' (R × Su))
    {G' : D' → Prop} {Rq' : D' → R' → R' → Prop} (G : D → Prop) (Rq : D → R → R → Prop)
    (T : U → U' → Prop) (O : U → D' → PMF (R' × U)) (O' : U' → D' → PMF (R' × U'))
    (hO : ∀ g g' q, G' q → T g g' →
      Couples (O g q) (O' g' q) (fun x y => Rq' q x.1 y.1 ∧ T x.2 y.2))
    (himpl : ∀ u d, G d → ARel G' Rq' (fun x y : R × Su => Rq d x.1 y.1 ∧ x.2 = y.2)
      (impl u d) (impl u d)) :
    ∀ (s : Su × U) (s' : Su × U') (d : D), G d → s.1 = s'.1 → T s.2 s'.2 →
      Couples (OracleAdv.simOracle impl O s d) (OracleAdv.simOracle impl O' s' d)
        (fun x y => Rq d x.1 y.1 ∧ (x.2.1 = y.2.1 ∧ T x.2.2 y.2.2)) := by
  rintro ⟨u, g⟩ ⟨u', g'⟩ d hd hu hg
  obtain rfl : u = u' := hu
  unfold OracleAdv.simOracle
  exact couples_map₂ (run_arel T O O' hO (himpl u d hd) g g' hg) _ _ _
    fun x y hxy => ⟨hxy.1.1, hxy.1.2, hxy.2⟩

/-- **Support strengthening**: a coupling for `S` is a coupling for `S` on the supports. -/
theorem couples_support {X Y : Type} {μ : PMF X} {ν : PMF Y} {S : X → Y → Prop}
    (h : Couples μ ν S) :
    Couples μ ν (fun x y => S x y ∧ x ∈ μ.support ∧ y ∈ ν.support) := by
  obtain ⟨κ, hκ⟩ := h
  refine ⟨κ, ?_⟩
  refine ⟨hκ.marg_fst, hκ.marg_snd, fun p hp => ⟨hκ.supp p hp, ?_, ?_⟩⟩
  · rw [← hκ.marg_fst]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨p, hp, rfl⟩
  · rw [← hκ.marg_snd]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨p, hp, rfl⟩

/-- A relation of two programs passes to their images under two maps of the results. -/
theorem ARel.bind_ret {α β α' β' : Type} {G : D → Prop} {Rq : D → R → R → Prop}
    {Rout : α → β → Prop} {Rout' : α' → β' → Prop} {P : OracleAdv D R α}
    {P' : OracleAdv D R β} (h : ARel G Rq Rout P P') (f : α → α') (g : β → β')
    (hfg : ∀ a b, Rout a b → Rout' (f a) (g b)) :
    ARel G Rq Rout' (P.bind fun a => .ret (f a)) (P'.bind fun b => .ret (g b)) := by
  induction h with
  | ret hab => exact .ret (hfg _ _ hab)
  | rand _ ih => exact .rand fun c => ih c
  | query hd _ ih => exact .query hd fun a a' h => ih a a' h

/-- A program whose queries are all answered equally under `Rq` is related to itself. -/
theorem arel_of_allQ {α : Type} {G G' : D → Prop} {Rq : D → R → R → Prop}
    (hG : ∀ d, G d → G' d) (hRq : ∀ d a a', G d → Rq d a a' → a = a') {P : OracleAdv D R α}
    (hP : OracleAdv.AllQ G P) : ARel G' Rq (· = ·) P P := by
  induction P with
  | ret a => exact .ret rfl
  | rand p k ih => exact .rand fun c => ih c (hP c)
  | query d k ih =>
    refine .query (hG d hP.1) fun a a' h => ?_
    obtain rfl := hRq d a a' hP.1 h
    exact ih a (hP.2 a)

end ARel

/-! ## Key packages equal up to the honest table values -/

section TabRel

variable {N L SH SQ SA W A Hs Sec : Type} [DecidableEq N] [DecidableEq L] [DecidableEq SH]
  [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec]

/-- **Two states of a key package equal up to the values of the honest table entries.** -/
structure KPRel (σ σ' : KPSt N L SH W A Hs Sec) : Prop where
  log : σ'.log = σ.log
  rf : σ'.rf = σ.rf
  hon : ∀ h, (σ'.tab h).map Prod.snd = (σ.tab h).map Prod.snd
  dis : ∀ h k, σ.tab h = some (k, false) → σ'.tab h = some (k, false)

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
theorem KPRel.refl (σ : KPSt N L SH W A Hs Sec) : KPRel σ σ :=
  ⟨rfl, rfl, fun _ => rfl, fun _ _ h => h⟩

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
theorem KPRel.tab_none {σ σ' : KPSt N L SH W A Hs Sec} (hR : KPRel σ σ') (h : GH N SH A)
    (e : σ.tab h = none) : σ'.tab h = none := by
  have := hR.hon h
  rw [e] at this
  simpa using this

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
theorem KPRel.tab_some {σ σ' : KPSt N L SH W A Hs Sec} (hR : KPRel σ σ') (h : GH N SH A)
    {v : Sec} {b : Bool} (e : σ.tab h = some (v, b)) :
    ∃ v', σ'.tab h = some (v', b) ∧ (b = false → v' = v) := by
  have := hR.hon h
  rw [e] at this
  rcases e' : σ'.tab h with _ | ⟨v', b'⟩
  · rw [e'] at this
    cases this
  · rw [e'] at this
    simp only [Option.map_some, Option.some.injEq] at this
    subst this
    refine ⟨v', rfl, fun hb => ?_⟩
    subst hb
    have := hR.dis h v e
    rw [e'] at this
    simpa using this

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
theorem KPRel.isNone {σ σ' : KPSt N L SH W A Hs Sec} (hR : KPRel σ σ') (h : GH N SH A) :
    (σ'.tab h).isNone = (σ.tab h).isNone := by
  have := hR.hon h
  rcases e : σ.tab h with _ | x <;> rcases e' : σ'.tab h with _ | x' <;> simp_all

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
/-- The replacement of an honest value keeps the honesty. -/
theorem snd_comp_reTabF (w : Sec) :
    (Prod.snd ∘ fun x : Sec × Bool => if x.2 then (w, true) else x) = Prod.snd :=
  funext fun x => by rcases x with ⟨a, _ | _⟩ <;> rfl

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- The relation survives a replacement of the honest value at a handle, by any two values. -/
theorem KPRel.reTab {σ σ' : KPSt N L SH W A Hs Sec} (hR : KPRel σ σ') (h : GH N SH A)
    (v v' : Sec) : KPRel (reTab h v σ) (reTab h v' σ') := by
  refine ⟨hR.log, hR.rf, fun g => ?_, fun g k hg => ?_⟩
  · by_cases e : g = h
    · subst e
      simp only [CatCrypt.Crypto.KeySchedule.reTab, Function.update_self, Option.map_map]
      rw [snd_comp_reTabF, snd_comp_reTabF]
      exact hR.hon g
    · simp only [CatCrypt.Crypto.KeySchedule.reTab, Function.update_of_ne e]
      exact hR.hon g
  · by_cases e : g = h
    · subst e
      simp only [CatCrypt.Crypto.KeySchedule.reTab, Function.update_self] at hg ⊢
      rcases e1 : σ.tab g with _ | ⟨y, b⟩
      · simp [e1] at hg
      · rw [e1] at hg
        cases b
        · simp only [Option.map_some, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at hg
          obtain ⟨rfl, -⟩ := hg
          rw [hR.dis g y e1]
          simp
        · simp at hg
    · simp only [CatCrypt.Crypto.KeySchedule.reTab, Function.update_of_ne e] at hg ⊢
      exact hR.dis g k hg

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] in
/-- A registration from related states answers equally and keeps the relation. -/
theorem regK_rel {σ σ' : KPSt N L SH W A Hs Sec} (hR : KPRel σ σ')
    (pat : Pat) (h : GH N SH A) (hon : Bool) (k : Sec) :
    (regK (SA := SA) pat σ' h hon k).1 = (regK (SA := SA) pat σ h hon k).1 ∧
      KPRel (regK (SA := SA) pat σ h hon k).2 (regK (SA := SA) pat σ' h hon k).2 := by
  have hput : KPRel
      ({ σ with tab := Function.update σ.tab h (some (k, hon)), log := σ.log ++ [(h, k, hon)] } :
        KPSt N L SH W A Hs Sec)
      { σ' with tab := Function.update σ'.tab h (some (k, hon)),
                log := σ.log ++ [(h, k, hon)] } := by
    refine ⟨rfl, hR.rf, fun g => ?_, fun g k' hg => ?_⟩
    · by_cases e : g = h
      · subst e
        simp
      · simp only [Function.update_of_ne e]
        exact hR.hon g
    · by_cases e : g = h
      · subst e
        simpa using hg
      · simp only [Function.update_of_ne e] at hg ⊢
        exact hR.dis g k' hg
  unfold regK
  simp only [hR.log]
  rcases logHonP σ.log k with _ | hon'
  · exact ⟨rfl, hput⟩
  · simp only
    rcases patAct pat hon hon' with _ | w
    · exact ⟨rfl, hput⟩
    · exact ⟨rfl, hR⟩

/-- The answers of a component agree, or the query reads a key and the answers differ in its
value only. -/
def CAEq (c : CQ N L SH SQ W A Hs Sec) (a a' : CA N SH SA A Hs Sec) : Prop :=
  a = a' ∨ ∃ (h : GH N SH A) (v v' : Sec) (hon : Bool), c = .get h ∧ a = .key v hon ∧
    a' = .key v' hon

/-- **A step of a key package from related states**, at a query other than an evaluation. -/
theorem keyStep_rel (u : PMF Sec) (f : Sec → DIn L W Hs → Sec) (dom : DIn L W Hs → Bool)
    (ideal evl : Bool) (pat : Pat)
    {σ σ' : KPSt N L SH W A Hs Sec} (hR : KPRel σ σ') (c : CQ N L SH SQ W A Hs Sec)
    (hc : ∀ h x, c ≠ .eval h x) :
    Couples (keyStep (SA := SA) u f dom ideal evl pat σ c)
      (keyStep (SA := SA) u f dom ideal evl pat σ' c)
      (fun x y => CAEq c x.1 y.1 ∧ KPRel x.2 y.2) := by
  cases c with
  | set h hon k =>
    rcases e : σ.tab h with _ | x
    · have e' := hR.tab_none h e
      simp only [keyStep, e, e']
      exact couples_map₂ (Couples_same _) _ _ _ fun a b hab => by
        subst hab
        obtain ⟨h1, h2⟩ := regK_rel (SA := SA) hR pat h hon a
        exact ⟨Or.inl h1.symm, h2⟩
    · obtain ⟨v, b⟩ := x
      obtain ⟨v', e', -⟩ := hR.tab_some h e
      simp only [keyStep, e, e']
      exact Couples_pure ⟨Or.inl rfl, hR⟩
  | get h =>
    rcases e : σ.tab h with _ | ⟨v, b⟩
    · have e' := hR.tab_none h e
      simp only [keyStep, e, e']
      exact Couples_pure ⟨Or.inl rfl, hR⟩
    · obtain ⟨v', e', hv⟩ := hR.tab_some h e
      simp only [keyStep, e, e']
      refine Couples_pure ⟨?_, hR⟩
      cases b
      · rw [hv rfl]
        exact Or.inl rfl
      · exact Or.inr ⟨h, v, v', true, rfl, rfl, rfl⟩
  | has h =>
    rcases e : σ.tab h with _ | ⟨v, b⟩
    · have e' := hR.tab_none h e
      simp only [keyStep, e, e']
      exact Couples_pure ⟨Or.inl rfl, hR⟩
    · obtain ⟨v', e', -⟩ := hR.tab_some h e
      simp only [keyStep, e, e']
      exact Couples_pure ⟨Or.inl rfl, hR⟩
  | eval h x => exact absurd rfl (hc h x)
  | xtr => exact Couples_pure ⟨Or.inl rfl, hR⟩
  | xpd => exact Couples_pure ⟨Or.inl rfl, hR⟩
  | hash => exact Couples_pure ⟨Or.inl rfl, hR⟩
  | srcOwn => exact Couples_pure ⟨Or.inl rfl, hR⟩
  | srcXtr => exact Couples_pure ⟨Or.inl rfl, hR⟩

/-- **A step of the split key package from related states**, at a query other than an
evaluation. -/
theorem splitStep_rel (u₁ u₂ : PMF Sec) (f : Sec → DIn L W Hs → Sec)
    (dom : DIn L W Hs → Bool) (evl : Bool) (pat : Pat)
    {σ σ' : KPSt N L SH W A Hs Sec} (hR : KPRel σ σ') (c : CQ N L SH SQ W A Hs Sec)
    (hc : ∀ h x, c ≠ .eval h x) :
    Couples (splitStep (SA := SA) u₁ u₂ f dom evl pat σ c)
      (splitStep (SA := SA) u₁ u₂ f dom evl pat σ' c)
      (fun x y => CAEq c x.1 y.1 ∧ KPRel x.2 y.2) := by
  cases c with
  | set h hon k =>
    simp only [splitStep]
    refine Couples_bind (Couples_same u₂) fun v v' hv => ?_
    obtain rfl : v = v' := hv
    rw [hR.isNone h]
    refine couples_map₂ (keyStep_rel u₁ f dom true evl pat hR _ hc) _ _ _ fun x y hxy => ?_
    refine ⟨hxy.1, ?_⟩
    split_ifs
    · exact hxy.2.reTab h v v
    · exact hxy.2
  | get h => exact keyStep_rel u₁ f dom true evl pat hR _ hc
  | has h => exact keyStep_rel u₁ f dom true evl pat hR _ hc
  | eval h x => exact absurd rfl (hc h x)
  | xtr => exact keyStep_rel u₁ f dom true evl pat hR _ hc
  | xpd => exact keyStep_rel u₁ f dom true evl pat hR _ hc
  | hash => exact keyStep_rel u₁ f dom true evl pat hR _ hc
  | srcOwn => exact keyStep_rel u₁ f dom true evl pat hR _ hc
  | srcXtr => exact keyStep_rel u₁ f dom true evl pat hR _ hc

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
theorem KPRel.symm {σ σ' : KPSt N L SH W A Hs Sec} (hR : KPRel σ σ') : KPRel σ' σ := by
  refine ⟨hR.log.symm, hR.rf.symm, fun h => (hR.hon h).symm, fun h k e => ?_⟩
  have := hR.hon h
  rw [e] at this
  rcases e' : σ.tab h with _ | ⟨v, b⟩
  · rw [e'] at this
    cases this
  · rw [e'] at this
    simp only [Option.map_some, Option.some.injEq] at this
    subst this
    have := hR.dis h v e'
    rw [e] at this
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at this
    rw [this]

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- The relation survives a replacement of an honest value on the right. -/
theorem KPRel.reTab_r {σ σ' : KPSt N L SH W A Hs Sec} (hR : KPRel σ σ') (h : GH N SH A)
    (v : Sec) : KPRel σ (CatCrypt.Crypto.KeySchedule.reTab h v σ') := by
  refine ⟨hR.log, hR.rf, fun g => ?_, fun g k hg => ?_⟩
  · by_cases e : g = h
    · subst e
      simp only [CatCrypt.Crypto.KeySchedule.reTab, Function.update_self, Option.map_map]
      rw [snd_comp_reTabF]
      exact hR.hon g
    · simp only [CatCrypt.Crypto.KeySchedule.reTab, Function.update_of_ne e]
      exact hR.hon g
  · have h' := hR.dis g k hg
    by_cases e : g = h
    · subst e
      simp only [CatCrypt.Crypto.KeySchedule.reTab, Function.update_self, h']
      simp
    · simp only [CatCrypt.Crypto.KeySchedule.reTab, Function.update_of_ne e]
      exact h'

/-- The replacement of the honest value at a handle by an optional value. -/
def reTabO (h : GH N SH A) (o : Option Sec) (σ : KPSt N L SH W A Hs Sec) :
    KPSt N L SH W A Hs Sec :=
  match o with
  | some v => reTab h v σ
  | none => σ

omit [DecidableEq L] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
theorem KPRel.reTabO {σ σ' : KPSt N L SH W A Hs Sec} (hR : KPRel σ σ') (h : GH N SH A)
    (o o' : Option Sec) : KPRel (reTabO h o σ) (reTabO h o' σ') := by
  rcases o with _ | v <;> rcases o' with _ | v'
  · exact hR
  · exact hR.reTab_r h v'
  · exact (hR.symm.reTab_r h v).symm
  · exact hR.reTab h v v'

end TabRel

/-! ## Answers equal up to the values of session keys -/

section AnsEq

variable {N L SH SQ SA W A Hs Sec : Type} (ns : List N)

/-- The queries other than an evaluation under a key of a session-key name. -/
def NoKeyEval : HQ N L SH SQ W A Hs Sec → Prop
  | ⟨.key m, .eval _ _⟩ => m ∉ ns
  | _ => True

/-- The query reads the value of the key at a session-key name. -/
def isNsGet : HQ N L SH SQ W A Hs Sec → Prop
  | ⟨.key n, .get _⟩ => n ∈ ns
  | _ => False

/-- **The answers to `q` are equal, or `q` reads the key at a session-key name and the answers
differ in the value of the key only** (`AnsEq True` of TLS at the names `ns`). -/
def AnsEqG (q : HQ N L SH SQ W A Hs Sec) (a a' : HA N SH SA A Hs Sec) : Prop :=
  a = a' ∨ (isNsGet ns q ∧ ∃ (n : N) (v v' : Sec) (hon : Bool),
    a = ⟨.key n, .key v hon⟩ ∧ a' = ⟨.key n, .key v' hon⟩)

theorem ansEqG_eq {q : HQ N L SH SQ W A Hs Sec} (hq : ¬ isNsGet ns q)
    {a a' : HA N SH SA A Hs Sec} (h : AnsEqG ns q a a') : a = a' :=
  h.elim id fun h => absurd h.1 hq

/-- The end of the game is the same after two answers equal up to key values. -/
theorem endA_ansEqG {q : HQ N L SH SQ W A Hs Sec} {a a' : HA N SH SA A Hs Sec}
    (h : AnsEqG ns q a a') : endA a = endA a' := by
  rcases h with rfl | ⟨-, n, v, v', hon, rfl, rfl⟩ <;> rfl

end AnsEq

/-! ## The indexed sum of the copy -/

section TabRelI

variable {N L SH SQ SA W A Hs Sec : Type} [DecidableEq N] [DecidableEq L] [DecidableEq SH]
  [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec] [Fintype N]
  (I : KDInst N L SH SQ SA W A Hs Sec) (ns : List N)

/-- The relation of the component `i` of the indexed sum of the copy: at a session-key name,
equal keys and `KPRel`; elsewhere equality. -/
def TRIc : (i : Ix N) → (Option (KCmpG I ns i).Key × (KCmpG I ns i).State) →
    (Option (KCmpG I ns i).Key × (KCmpG I ns i).State) → Prop
  | .key m, a, b => if m ∈ ns then a.1 = b.1 ∧ KPRel a.2 b.2 else a = b
  | .hash, a, b => a = b
  | .src _, a, b => a = b

/-- **Two states of the indexed sum of the copy equal up to the honest table values of the
session-key packages.** -/
def TRI (s s' : isumState (KCmpG I ns)) : Prop := ∀ i, TRIc I ns i (s i) (s' i)

theorem TRIc_refl (i : Ix N) (a : Option (KCmpG I ns i).Key × (KCmpG I ns i).State) :
    TRIc I ns i a a := by
  rcases i with _ | m | m
  · exact rfl
  · by_cases hm : m ∈ ns
    · simp only [TRIc, hm, ↓reduceIte, true_and]
      exact KPRel.refl _
    · simp only [TRIc, hm, ↓reduceIte]
  · exact rfl

theorem TRI_refl (s : isumState (KCmpG I ns)) : TRI I ns s s := fun i => TRIc_refl I ns i (s i)

theorem TRI_update {s s' : isumState (KCmpG I ns)} (hs : TRI I ns s s') (i : Ix N)
    (r r' : Option (KCmpG I ns i).Key × (KCmpG I ns i).State) (hr : TRIc I ns i r r') :
    TRI I ns (Function.update s i r) (Function.update s' i r') := by
  intro j
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    exact hr
  · simp only [Function.update_of_ne hj]
    exact hs j

omit [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A] [DecidableEq Hs]
  [DecidableEq Sec] [Fintype N] in
theorem caEq_ansEqG {m : N} (hm : m ∈ ns) {c : CQ N L SH SQ W A Hs Sec}
    {a a' : CA N SH SA A Hs Sec} (h : CAEq c a a') :
    AnsEqG ns (⟨.key m, c⟩ : HQ N L SH SQ W A Hs Sec) ⟨.key m, a⟩ ⟨.key m, a'⟩ := by
  rcases h with rfl | ⟨h, v, v', hon, rfl, rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hm, m, v, v', hon, rfl, rfl⟩

/-- A step of the indexed sum at a component where the two states agree. -/
theorem isum_rel_eq {s s' : isumState (KCmpG I ns)} (hs : TRI I ns s s') (i : Ix N)
    (c : CQ N L SH SQ W A Hs Sec) (he : s' i = s i) :
    Couples (isumOracle (KCmpG I ns) s ⟨i, c⟩) (isumOracle (KCmpG I ns) s' ⟨i, c⟩)
      (fun x y => AnsEqG ns (⟨i, c⟩ : HQ N L SH SQ W A Hs Sec) x.1 y.1 ∧ TRI I ns x.2 y.2) := by
  simp only [isumOracle]
  rw [he]
  exact couples_map₂ (Couples_same _) _ _ _ fun a b hab => by
    subst hab
    exact ⟨Or.inl rfl, TRI_update I ns hs i _ _ (TRIc_refl I ns i _)⟩

/-- A step of the indexed sum at a session-key package, at a query other than an evaluation. -/
theorem isum_rel_app {s s' : isumState (KCmpG I ns)} (hs : TRI I ns s s') (m : N)
    (hm : m ∈ ns) (c : CQ N L SH SQ W A Hs Sec) (hc : ∀ h x, c ≠ .eval h x) :
    Couples (isumOracle (KCmpG I ns) s ⟨.key m, c⟩) (isumOracle (KCmpG I ns) s' ⟨.key m, c⟩)
      (fun x y => AnsEqG ns (⟨.key m, c⟩ : HQ N L SH SQ W A Hs Sec) x.1 y.1 ∧
        TRI I ns x.2 y.2) := by
  have hsm := hs (.key m)
  simp only [TRIc, hm, ↓reduceIte] at hsm
  have hsp : inList ns m = true := by simpa [inList] using hm
  simp only [isumOracle, lazyStep]
  rw [← hsm.1]
  simp only [PMF.map_bind]
  refine Couples_bind (Couples_same _) fun k k' hk => ?_
  obtain rfl : k = k' := hk
  simp only [KCmpG, compF, kpF, hsp, ite_true, PMF.map_comp]
  refine couples_map₂ (splitStep_rel _ _ _ _ _ _ hsm.2 c hc) _ _ _ fun x y hxy =>
    ⟨caEq_ansEqG ns hm hxy.1, TRI_update I ns hs (.key m) _ _ ?_⟩
  simp only [TRIc, hm, ↓reduceIte, true_and]
  exact hxy.2

/-- The patch of `ovI` at a registration of the name `m` at `h` with the optional value `o`. -/
noncomputable def patchI (s : isumState (KCmpG I ns)) (m : N) (h : GH N SH A) (o : Option Sec)
    (t : isumState (KCmpG I ns)) : isumState (KCmpG I ns) :=
  Function.update t (.key m) ((t (.key m)).1,
    if ((s (.key m)).2.tab h).isNone then reTabO h o (t (.key m)).2 else (t (.key m)).2)

theorem ovI_set (p : N → Option Sec) (s : isumState (KCmpG I ns)) (m : N) (h : GH N SH A)
    (hon : Bool) (k : Sec) :
    ovI I ns p s ⟨.key m, .set h hon k⟩ =
      (isumOracle (KCmpG I ns) s ⟨.key m, .set h hon k⟩).map fun x =>
        (x.1, patchI I ns s m h (p m) x.2) := by
  rcases e : p m with _ | v
  · simp only [ovI, e, patchI, reTabO, ite_self, Function.update_eq_self]
    exact (PMF.map_id _).symm
  · simp only [ovI, e, patchI, reTabO]

theorem TRI_patch {s s' t t' : isumState (KCmpG I ns)} (ht : TRI I ns t t') (m : N)
    (hm : m ∈ ns) (h : GH N SH A)
    (hpre : ((s' (.key m)).2.tab h).isNone = ((s (.key m)).2.tab h).isNone)
    (o o' : Option Sec) : TRI I ns (patchI I ns s m h o t) (patchI I ns s' m h o' t') := by
  have htm := ht (.key m)
  simp only [TRIc, hm, ↓reduceIte] at htm
  refine TRI_update I ns ht (.key m) _ _ ?_
  simp only [TRIc, hm, ↓reduceIte]
  refine ⟨htm.1, ?_⟩
  rw [hpre]
  split_ifs
  · exact htm.2.reTabO h o o'
  · exact htm.2

/-- **The patched indexed sums from related states**: `ovI I ns p` and `ovI I ns p'` with values
only at session-key names, from `TRI`-related states, at a query other than an evaluation under
a session-key name. -/
theorem ovI_rel (p p' : N → Option Sec) (hp : ∀ m, m ∉ ns → p m = none)
    (hp' : ∀ m, m ∉ ns → p' m = none) {s s' : isumState (KCmpG I ns)} (hs : TRI I ns s s')
    (d : HQ N L SH SQ W A Hs Sec) (hd : NoKeyEval ns d) :
    Couples (ovI I ns p s d) (ovI I ns p' s' d)
      (fun x y => AnsEqG ns d x.1 y.1 ∧ TRI I ns x.2 y.2) := by
  rcases d with ⟨i, c⟩
  rcases i with _ | m | m
  · have := isum_rel_eq I ns hs .hash c (hs .hash).symm
    cases c <;> exact this
  · by_cases hm : m ∈ ns
    · cases c
      case set h hon k =>
        rw [ovI_set, ovI_set]
        have hsm := hs (.key m)
        simp only [TRIc, hm, ↓reduceIte] at hsm
        exact couples_map₂ (isum_rel_app I ns hs m hm _ (fun _ _ e => by cases e)) _ _ _
          fun x y hxy => ⟨hxy.1, TRI_patch I ns hxy.2 m hm h (hsm.2.isNone h) _ _⟩
      case eval h x => exact absurd hm hd
      all_goals exact isum_rel_app I ns hs m hm _ (fun _ _ e => by cases e)
    · have he : s' (.key m) = s (.key m) := by
        have := hs (.key m)
        simp only [TRIc, hm, ↓reduceIte] at this
        exact this.symm
      have := isum_rel_eq I ns hs (.key m) c he
      cases c
      case set h hon k =>
        have e1 : ovI I ns p s ⟨.key m, .set h hon k⟩ =
            isumOracle (KCmpG I ns) s ⟨.key m, .set h hon k⟩ := by simp only [ovI, hp m hm]
        have e2 : ovI I ns p' s' ⟨.key m, .set h hon k⟩ =
            isumOracle (KCmpG I ns) s' ⟨.key m, .set h hon k⟩ := by simp only [ovI, hp' m hm]
        rw [e1, e2]
        exact this
      all_goals exact this
  · have := isum_rel_eq I ns hs (.src m) c (hs (.src m)).symm
    cases c <;> exact this

end TabRelI

/-! ## The programs of the latch, the layer and the interface -/

section LayerRel

variable {N L SH SQ SA W A Hs Sec : Type} (ns : List N)

/-- The guard of the programs of the layer: no evaluation under and no read of a key of a
session-key name. -/
def LGuard (q : HQ N L SH SQ W A Hs Sec) : Prop := NoKeyEval ns q ∧ ¬ isNsGet ns q

/-- A program of the layer. -/
abbrev LPgG (N L SH SQ SA W A Hs Sec : Type) := Pg N L SH SQ SA W A Hs Sec

theorem allQ_hasK (h : GH N SH A) {k : LPgG N L SH SQ SA W A Hs Sec}
    (hk : OracleAdv.AllQ (LGuard ns) k) : OracleAdv.AllQ (LGuard ns) (hasK h k) := by
  refine ⟨⟨trivial, fun e => e⟩, fun r => ?_⟩
  dsimp only
  split
  · exact hk
  · trivial

theorem allQ_digK (a : A) {k : Hs → LPgG N L SH SQ SA W A Hs Sec}
    (hk : ∀ d, OracleAdv.AllQ (LGuard ns) (k d)) : OracleAdv.AllQ (LGuard ns) (digK a k) := by
  refine ⟨⟨trivial, fun e => e⟩, fun r => ?_⟩
  dsimp only
  split
  · exact hk _
  · trivial

theorem allQ_evalK (h : GH N SH A) (x : DIn L W Hs) (hh : h.name ∉ ns)
    {k : Sec → Bool → LPgG N L SH SQ SA W A Hs Sec}
    (hk : ∀ v hon, OracleAdv.AllQ (LGuard ns) (k v hon)) :
    OracleAdv.AllQ (LGuard ns) (evalK h x k) := by
  refine ⟨⟨hh, fun e => e⟩, fun r => ?_⟩
  dsimp only
  split
  · exact hk _ _
  · trivial

theorem allQ_getK (h : GH N SH A) (hh : h.name ∉ ns)
    {k : Sec → Bool → LPgG N L SH SQ SA W A Hs Sec}
    (hk : ∀ v hon, OracleAdv.AllQ (LGuard ns) (k v hon)) :
    OracleAdv.AllQ (LGuard ns) (getK h k) := by
  refine ⟨⟨trivial, fun e => hh e⟩, fun r => ?_⟩
  dsimp only
  split
  · exact hk _ _
  · trivial

theorem allQ_setK (h : GH N SH A) (hon : Bool) (v : Sec) :
    OracleAdv.AllQ (LGuard ns) (setK (L := L) (SQ := SQ) (SA := SA) (W := W) (Hs := Hs) h hon v) :=
  ⟨⟨trivial, fun e => e⟩, fun _ => trivial⟩

variable [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] (I : KDInst N L SH SQ SA W A Hs Sec)

/-- **The expand step of a name asks no evaluation under and no read of a session-key name**, when
no session-key name keys a derivation. -/
theorem allQ_doXpd (hleaf : ∀ n p, I.G.keyName n = some p → p ∉ ns) (n : N) (h : GH N SH A)
    (a : A) : OracleAdv.AllQ (LGuard ns) (doXpd I n h a) := by
  unfold doXpd
  rcases hk : I.G.kind n with _ | _ | _ | ⟨s, i, t⟩ | p | p
  · trivial
  · trivial
  · trivial
  · trivial
  · dsimp only
    split_ifs with hc
    · have hp : h.name ∉ ns := by
        rw [hc.1]
        exact hleaf n p (by simp [KDGraph.keyName, hk])
      refine allQ_hasK ns h (allQ_digK ns a fun d => ?_)
      split
      · exact allQ_evalK ns h _ hp fun v hon => allQ_setK ns _ hon v
      · trivial
    · trivial
  · dsimp only
    split_ifs with hc
    · have hp : h.name ∉ ns := by
        rw [hc.1]
        exact hleaf n p (by simp [KDGraph.keyName, hk])
      exact allQ_hasK ns h (allQ_digK ns a fun d =>
        allQ_evalK ns h _ hp fun v hon => allQ_setK ns _ hon v)
    · trivial

/-- **The extract step of a name asks no evaluation under and no read of a session-key name**,
when no session-key name keys a derivation. -/
theorem allQ_doXtr (hleaf : ∀ n p, I.G.keyName n = some p → p ∉ ns) (n : N)
    (h₁ h₂ : GH N SH A) : OracleAdv.AllQ (LGuard ns) (doXtr I n h₁ h₂) := by
  unfold doXtr
  rcases hk : I.G.kind n with _ | _ | _ | ⟨s, i, t⟩ | p | p
  · trivial
  · trivial
  · trivial
  · rcases t with _ | _ | _ <;> dsimp only
    · split_ifs with hc
      · exact allQ_evalK ns h₁ _ (by rw [hc.1]; exact hleaf n s (by simp [KDGraph.keyName, hk]))
          fun v hon => allQ_setK ns _ hon v
      · trivial
    · split_ifs with hc
      · exact allQ_evalK ns h₂ _ (by rw [hc.2]; exact hleaf n i (by simp [KDGraph.keyName, hk]))
          fun v hon => allQ_setK ns _ hon v
      · trivial
    · split
      · split_ifs with hc
        · refine allQ_getK ns h₁
            (by rw [hc.1]; exact hleaf n s (by simp [KDGraph.keyName, hk])) fun salt hon₁ => ?_
          refine ⟨⟨trivial, fun e => e⟩, fun r => ?_⟩
          dsimp only
          split
          · exact allQ_setK ns _ _ _
          · trivial
        · trivial
      · trivial
  · trivial
  · trivial

/-- The relation of the results of a program of the layer or of the interface at the outer query
`d`: answers related by `AnsEqG ns d`, equal states. -/
abbrev OutRelU (d : HQ N L SH SQ W A Hs Sec) (x y : HA N SH SA A Hs Sec × Unit) : Prop :=
  AnsEqG ns d x.1 y.1 ∧ x.2 = y.2

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
/-- A program of the layer whose queries satisfy `LGuard`, with its result swapped, is related
to itself for every outer query. -/
theorem arel_allQ_swap (d : HQ N L SH SQ W A Hs Sec)
    {P : LPgG N L SH SQ SA W A Hs Sec} (hP : OracleAdv.AllQ (LGuard ns) P) :
    ARel (NoKeyEval ns) (AnsEqG ns) (OutRelU ns d)
      (P.bind fun p => .ret (p.2, p.1)) (P.bind fun p => .ret (p.2, p.1)) :=
  (arel_of_allQ (fun _ h => h.1) (fun _ _ _ h hq => ansEqG_eq ns h.2 hq) hP).bind_ret _ _
    fun a b hab => by subst hab; exact ⟨Or.inl rfl, rfl⟩

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
/-- A forwarded query, with its result swapped, is related to itself. -/
theorem arel_fwd_swap (d : HQ N L SH SQ W A Hs Sec) (hd : NoKeyEval ns d) :
    ARel (NoKeyEval ns) (AnsEqG ns) (OutRelU ns d)
      ((fwd d : LPgG N L SH SQ SA W A Hs Sec).bind fun p => .ret (p.2, p.1))
      ((fwd d : LPgG N L SH SQ SA W A Hs Sec).bind fun p => .ret (p.2, p.1)) :=
  .query hd fun _ _ h => .ret ⟨h, rfl⟩

omit [DecidableEq N] [DecidableEq L] [DecidableEq SH] [DecidableEq W] [DecidableEq A]
  [DecidableEq Hs] [DecidableEq Sec] in
/-- The programs of the latch are related to themselves. -/
theorem arel_latch (u : Option Bool) (d : HQ N L SH SQ W A Hs Sec) (hd : NoKeyEval ns d) :
    ARel (NoKeyEval ns) (AnsEqG ns)
      (fun x y : HA N SH SA A Hs Sec × Option Bool => AnsEqG ns d x.1 y.1 ∧ x.2 = y.2)
      ((latchProt (Q := HQ N L SH SQ W A Hs Sec) endA deadA).impl u d)
      ((latchProt (Q := HQ N L SH SQ W A Hs Sec) endA deadA).impl u d) := by
  rcases u with _ | b
  · exact .query hd fun _ _ h => .ret ⟨h, endA_ansEqG ns h⟩
  · exact .ret ⟨Or.inl rfl, rfl⟩

/-- The programs of the layer of every name are related to themselves at the queries of
`NoKeyEval`. -/
theorem arel_layer (hleaf : ∀ n p, I.G.keyName n = some p → p ∉ ns) (u : Unit)
    (d : HQ N L SH SQ W A Hs Sec) (hd : NoKeyEval ns d) :
    ARel (NoKeyEval ns) (AnsEqG ns) (OutRelU ns d)
      ((layer I allN).impl u d) ((layer I allN).impl u d) := by
  rcases d with ⟨i, c⟩
  unfold OProt.impl
  rcases i with _ | n | n <;> cases c <;> simp only [layer, allN] <;> (try split_ifs) <;>
    first
      | exact arel_fwd_swap ns _ hd
      | exact arel_allQ_swap ns _ (allQ_doXtr ns I hleaf _ _ _)
      | exact arel_allQ_swap ns _ (allQ_doXpd ns I hleaf _ _ _)
      | (rename_i hc; simp only [hc, ↓reduceIte, Bool.false_eq_true]
         first | exact arel_fwd_swap ns _ hd | exact .ret ⟨Or.inl rfl, rfl⟩)

/-- The programs of the adversary's interface are related to themselves. -/
theorem arel_outL (u : Unit) (d : HQ N L SH SQ W A Hs Sec) :
    ARel (NoKeyEval ns) (AnsEqG ns) (OutRelU ns d) ((outL I).impl u d) ((outL I).impl u d) := by
  rcases d with ⟨i, c⟩
  unfold OProt.impl
  rcases i with _ | n | n <;> cases c <;> simp only [outL] <;> (try split) <;> (try split_ifs) <;>
    first
      | exact arel_fwd_swap ns _ trivial
      | exact .ret ⟨Or.inl rfl, rfl⟩

end LayerRel

/-! ## The patched copy oracles from related states -/

section TopRel

variable {N L SH SQ SA W A Hs Sec : Type} [DecidableEq N] [DecidableEq L] [DecidableEq SH]
  [DecidableEq W] [DecidableEq A] [DecidableEq Hs] [DecidableEq Sec] [Fintype N]
  (I : KDInst N L SH SQ SA W A Hs Sec) (ns : List N)

/-- **States of the copy equal up to the honest table values of the session-key packages**:
equal states of the interface, the layer and the latch, and `TRI` on the indexed sum. -/
def TRT (g g' : (gksSplit I ns).State) : Prop :=
  g.1 = g'.1 ∧ g.2.1 = g'.2.1 ∧ g.2.2.1 = g'.2.2.1 ∧ TRI I ns g.2.2.2 g'.2.2.2

theorem TRT_refl (g : (gksSplit I ns).State) : TRT I ns g g := ⟨rfl, rfl, rfl, TRI_refl I ns _⟩

/-- **The patched copy oracles from related states**: `ovTop I ns p` and `ovTop I ns p'`, for
patches with values only at session-key names, from `TRT`-related states, answer equally up to
the value of a key read at a session-key name and keep `TRT`, when no session-key name keys a
derivation (`ovTop_rel` of TLS). -/
theorem ovTop_rel (hleaf : ∀ n p, I.G.keyName n = some p → p ∉ ns) (p p' : N → Option Sec)
    (hp : ∀ m, m ∉ ns → p m = none) (hp' : ∀ m, m ∉ ns → p' m = none)
    (g g' : (gksSplit I ns).State) (q : HQ N L SH SQ W A Hs Sec) (hg : TRT I ns g g') :
    Couples (ovTop I ns p g q) (ovTop I ns p' g' q)
      (fun x y => AnsEqG ns q x.1 y.1 ∧ TRT I ns x.2 y.2) := by
  have h1 := simOracle_arel (latchProt (Q := HQ N L SH SQ W A Hs Sec) endA deadA).impl
    (NoKeyEval ns) (AnsEqG ns) (TRI I ns) (ovI I ns p) (ovI I ns p')
    (fun s s' d hd hs => ovI_rel I ns p p' hp hp' hs d hd) (fun u d hd => arel_latch ns u d hd)
  have h2 := simOracle_arel (layer I allN).impl (NoKeyEval ns) (AnsEqG ns)
    (fun a b => a.1 = b.1 ∧ TRI I ns a.2 b.2)
    (OracleAdv.simOracle (latchProt endA deadA).impl (ovI I ns p))
    (OracleAdv.simOracle (latchProt endA deadA).impl (ovI I ns p'))
    (fun g g' d hd hT => h1 g g' d hd hT.1 hT.2) (fun u d hd => arel_layer ns I hleaf u d hd)
  have h3 := simOracle_arel (outL I).impl (fun _ => True) (AnsEqG ns)
    (fun a b => a.1 = b.1 ∧ (a.2.1 = b.2.1 ∧ TRI I ns a.2.2 b.2.2))
    (OracleAdv.simOracle (layer I allN).impl
      (OracleAdv.simOracle (latchProt endA deadA).impl (ovI I ns p)))
    (OracleAdv.simOracle (layer I allN).impl
      (OracleAdv.simOracle (latchProt endA deadA).impl (ovI I ns p')))
    (fun g g' d hd hT => h2 g g' d hd hT.1 hT.2) (fun u d _ => arel_outL ns I u d)
  exact h3 g g' q trivial hg.1 hg.2

end TopRel

end CatCrypt.Crypto.AKE.KSGen
