/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Corr
public import CatCryptCore.GameLang.SeqHops
public import CatCryptCore.Crypto.UCGlobal
public import CatCryptCore.Crypto.TraceEqLaws

/-!
# The event view of a game

The log of executed events stays in the configuration of a game (`CvConf.log`). In the event view
the environment of a query receives the replies of the calls and no event: the system of the game
on the ports hidden by `hideEvents` is `CvGame.hidden`. A query `φ` on the log is the probability
that the log of a run of an environment against `G.hidden` violates it (`CvQueryBound`). A hop is
an inequality between two such probabilities at the same environment (`CvQueryLe`); it may change
the query. A realization of the systems with events gives a hop (`CvQueryLe.of_realizes`), so
`Seq.sound` applies to a game sequence unchanged (`Seq.query_run`), and the hops of a chain compose
by adding their bounds (`Seq.query_hops`).

Events with values are the events of an interface `Ev := ArgEv S`, with the encoding
`ExportEnc.ev := Prod.mk`. A correspondence with arguments (`nonInjArgs`, `injArgs`) reads the
arguments of an event through a decoding `dec` that the encoding keeps (`ExportEnc.KeepsArgs`).

## Main definitions

* `CvGame.hidden`, `hideEnv` — the game without its events on the ports, and the environment
  that reads no event.
* `CvQueryBound`, `CvQueryLe`, `CvLogRealizes` — the bound of a query, the hop between queries,
  and the realization that keeps the final log.
* `CvCorr.event`, `CvCorr.union`, `CvGame.keepEvents` — the query of an event, the union of two
  queries, and the game that keeps only some events.
* `ArgEv`, `ExportEnc.KeepsArgs`, `nonInjArgs`, `injArgs` — correspondences over events with
  values.

## Main results

* `CvGame.prBad_hidden`, `CvGame.prBad_hidden_logView` — a violating log of the hidden system as
  a violating log of the system with events, and as an acceptance probability.
* `CvQueryLe.of_realizes`, `CvLogRealizes.queryLe`, `CvQueryBound.transport` — transport of a
  query across a realization.
* `Seq.query_run`, `Seq.query_hops`, `Seq.query_realizes_hops`, `Seq.query_log_hops` — queries
  along a game sequence.
* `CvQueryLe.mono`, `CvQueryLe.of_step`, `CvQueryBound.of_event`, `CvQueryBound.union`,
  `CvQueryLe.keepEvents` — one-sided hops.
* `CvCorr.nonInj_viol_eq_false_iff`, `CvCorr.inj_viol_eq_false_iff` — the meaning of the two
  correspondences on a log.

Search words: event view, hidden events, correspondence, query bound, log realization.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {I : CvIface}

/-! ## Definitions -/

/-- The reply of a call: the oracle and the end of the call, or a refusal. -/
abbrev CvReply (I : CvIface) := Option ((o : I.Orc) × CvRet (I.Res o))

/-- The ports of a game with the events removed from its outputs. -/
noncomputable def hideEvents (I : CvIface) :
    Open (CvCall I) (CvReply I) (CvCall I) (CvOut I) :=
  Open.mapPorts (fun a => a) Prod.fst

/-- The system of a game whose outputs carry no event. -/
noncomputable def CvGame.hidden (G : CvGame I) : Sys (CvConf G) (CvCall I) (CvReply I) :=
  G.sys.mapPorts (fun a => a) Prod.fst

/-- A bound as a function of an environment that reads no event. -/
abbrev CvHiddenBound (I : CvIface) :=
  (ζ : Type) → Env (Strat ζ (CvCall I) (CvReply I)) ζ → ℝ≥0∞

/-- A bound as a function of an environment that reads the final log. -/
abbrev CvLogBound (I : CvIface) :=
  (ζ : Type) → Env (Strat ζ (CvCall I) (CvReply I)) (ζ × List I.Ev) → ℝ≥0∞

/-- The environment of the system with events that runs `Z` on the replies. -/
noncomputable def hideEnv {ζ : Type} (Z : Env (Strat ζ (CvCall I) (CvReply I)) ζ) :
    Env (Strat (ζ × Unit) (CvCall I) (CvOut I)) (ζ × Unit) :=
  (hideEvents I).reduceEnv Z

/-- The final state of the environment and the final log of a run against the hidden system. -/
noncomputable def CvGame.logView (G : CvGame I) {ζ : Type}
    (Z : Strat ζ (CvCall I) (CvReply I)) : SPComp (ζ × List I.Ev) :=
  SPComp.map (fun x => (x.1, x.2.1.log)) (run G.hidden (fun _ => false) Z)

/-- The environment of the system with events that runs `Z` on the replies and keeps the log. -/
noncomputable def openEnv {ζ : Type}
    (Z : Env (Strat ζ (CvCall I) (CvReply I)) (ζ × List I.Ev)) :
    Env (Strat ((ζ × Unit) × List I.Ev) (CvCall I) (CvOut I)) ((ζ × Unit) × List I.Ev) where
  input := logStrat ((hideEvents I).reduce Z.input)
  heap := Z.heap
  dist zl := Z.dist (zl.1.1, zl.2)

/-- The environment that runs `Z` and accepts when the final log violates the query `φ`. -/
noncomputable def queryEnv {ζ : Type} (Z : Env (Strat ζ (CvCall I) (CvReply I)) ζ)
    (φ : CvCorr I) : Env (Strat ζ (CvCall I) (CvReply I)) (ζ × List I.Ev) where
  input := Z.input
  heap := Z.heap
  dist zl := SPComp.pure (φ.viol zl.2)

/-- **The bound of a query in the event view**: in every run of every environment that reads no
event against `G`, the log violates `φ` with probability at most `δ`. -/
def CvQueryBound (G : CvGame I) (φ : CvCorr I) (δ : CvHiddenBound I) : Prop :=
  ∀ (ζ : Type) (Z : Env (Strat ζ (CvCall I) (CvReply I)) ζ),
    prBad G.hidden (fun c => φ.viol c.log) Z ≤ δ ζ Z

/-- **A hop between queries**: in every run of every environment that reads no event, the query
`φ` is violated in `G` with at most the probability that `φ'` is violated in `G'`, plus `ε`. -/
def CvQueryLe (G : CvGame I) (φ : CvCorr I) (G' : CvGame I) (φ' : CvCorr I)
    (ε : CvHiddenBound I) : Prop :=
  ∀ (ζ : Type) (Z : Env (Strat ζ (CvCall I) (CvReply I)) ζ),
    prBad G.hidden (fun c => φ.viol c.log) Z ≤
      prBad G'.hidden (fun c => φ'.viol c.log) Z + ε ζ Z

/-- **Realization with the final log**: the final states of the environments and the final logs
of the hidden systems are at concrete distance `ε`. -/
def CvLogRealizes (G G' : CvGame I) (ε : CvLogBound I) : Prop :=
  ∀ ζ : Type, DistC (G.logView (ζ := ζ)) (G'.logView (ζ := ζ)) (ε ζ)

/-- The query that an event `e` violates: the log contains `e`. -/
def CvCorr.event (e : I.Ev) : CvCorr I where
  violAt _ e' := decide (e = e')

/-- The query violated when one of `φ` and `ψ` is. -/
def CvCorr.union (φ ψ : CvCorr I) : CvCorr I where
  violAt pre e := φ.violAt pre e || ψ.violAt pre e

/-! ## Runs against the hidden system -/

/-- The run against a system on relabelled ports is the run of the reduced strategy against the
system. -/
theorem loop_mapPorts {τ E O EG OG ζ : Type} (X : Sys τ EG OG) (f : E → EG) (g : OG → O)
    (bad : τ → Bool) (Z : Strat ζ E O) :
    ∀ (n : ℕ) (z : ζ) (t : τ) (fl : Bool),
      SPComp.map (fun x => ((x.1, ()), x.2)) (loop (X.mapPorts f g) bad Z n (z, t, fl)) =
        loop X bad ((Open.mapPorts f g).reduce Z) n ((z, ()), t, fl) := by
  intro n
  induction n with
  | zero => intro z t fl; simp only [loop, SPComp.map, SPComp.pure_bind]; rfl
  | succ n ih =>
    intro z t fl
    simp only [loop, Sys.mapPorts, Sys.relabel, Open.mapPorts, Open.relabel, Hybrid.relabel,
      Hybrid.reduce, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind] at ih ⊢
    congr 1; funext a; congr 1; funext p; congr 1; funext z'
    exact ih _ _ _

/-- The run of the strategy that keeps the log is the run of the strategy, with the final log
the log of the final configuration. -/
theorem CvGame.loop_logStrat (G : CvGame I) (bad : CvConf G → Bool) {ζ : Type}
    (Z : Strat ζ (CvCall I) (CvOut I)) :
    ∀ (n : ℕ) (z : ζ) (c : CvConf G) (f : Bool),
      loop G.sys bad (logStrat Z) n ((z, c.log), c, f) =
        SPComp.map (fun x => ((x.1, x.2.1.log), x.2.1, x.2.2)) (loop G.sys bad Z n (z, c, f)) := by
  intro n
  induction n with
  | zero => intro z c f; simp [loop, SPComp.map]
  | succ n ih =>
    intro z c f
    have hn : ∀ zl, (logStrat Z).next zl =
        SPComp.map (fun a => ((a.1, zl.2), a.2)) (Z.next zl.1) := fun _ => rfl
    have ho : ∀ zl o, (logStrat Z).obs zl o =
        SPComp.map (fun z => (z, zl.2 ++ o.2)) (Z.obs zl.1 o) := fun _ _ => rfl
    have hS : ∀ c a, G.sys.step c a =
        SPComp.map (fun r => (G.next c a r, G.out r)) (G.kernel c a) := fun _ _ => rfl
    simp only [loop, hS, hn, ho, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    congr 1; funext a; congr 1; funext r; congr 1; funext z'
    rw [show c.log ++ (G.out r).2 = (G.next c a.2 r).log from (G.log_next c a.2 r).symm]
    exact ih _ _ _

/-- The hidden system is the system with events on the ports `hideEvents`: a run against it is a
run of the reduced environment. -/
theorem CvGame.prBad_hidden (G : CvGame I) (bad : CvConf G → Bool) {ζ : Type}
    (Z : Env (Strat ζ (CvCall I) (CvReply I)) ζ) :
    prBad G.hidden bad Z = prBad G.sys bad (hideEnv Z) := by
  unfold prBad run
  have h : SPComp.map (fun x => ((x.1, ()), x.2))
      (loop G.hidden bad Z.input Z.input.rounds (Z.input.init, G.hidden.init, bad G.hidden.init)) =
      loop G.sys bad (hideEnv Z).input (hideEnv Z).input.rounds
        ((hideEnv Z).input.init, G.sys.init, bad G.sys.init) :=
    loop_mapPorts G.sys (fun a => a) Prod.fst bad Z.input Z.input.rounds Z.input.init
      G.sys.init (bad G.sys.init)
  rw [← h]
  simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
  rfl

/-- The probability of a violating log does not depend on the log that the environment keeps. -/
theorem CvGame.prBad_corrEnv (G : CvGame I) (bad : CvConf G → Bool) (φ : CvCorr I) {ζ : Type}
    (Z : Env (Strat ζ (CvCall I) (CvOut I)) ζ) :
    prBad G.sys bad (corrEnv Z φ) = prBad G.sys bad Z := by
  unfold prBad run
  have h := G.loop_logStrat bad Z.input Z.input.rounds Z.input.init G.sys.init (bad G.sys.init)
  change prTrue (SPComp.bind (loop G.sys bad (logStrat Z.input) Z.input.rounds
    ((Z.input.init, G.sys.init.log), G.sys.init, bad G.sys.init)) _) _ = _
  rw [h]
  simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
  rfl

/-- The final log of the hidden system is the final log of the strategy that keeps the log,
against the system with events. -/
theorem CvGame.logView_eq (G : CvGame I) {ζ : Type} (Z : Strat ζ (CvCall I) (CvReply I)) :
    G.logView Z = SPComp.map (fun x => (x.1.1, x.2))
      (view G.sys (logStrat ((hideEvents I).reduce Z))) := by
  unfold logView view run
  have h := loop_mapPorts G.sys (fun a => a) Prod.fst (fun _ => false) Z Z.rounds Z.init
    G.sys.init false
  have h2 := G.loop_logStrat (fun _ => false) ((Open.mapPorts (fun a => a) Prod.fst).reduce Z)
    Z.rounds (Z.init, ()) G.sys.init false
  change _ = SPComp.map _ (SPComp.map Prod.fst (loop G.sys (fun _ => false) (logStrat
    ((Open.mapPorts (fun a => a) Prod.fst).reduce Z)) Z.rounds
    (((Z.init, ()), G.sys.init.log), G.sys.init, false)))
  rw [h2, ← h]
  erw [SPComp.map_comp, SPComp.map_comp, SPComp.map_comp]
  rfl

/-- **A violating log of the hidden system as an acceptance probability.** -/
theorem CvGame.prBad_hidden_logView (G : CvGame I) (φ : CvCorr I) {ζ : Type}
    (Z : Env (Strat ζ (CvCall I) (CvReply I)) ζ) :
    prBad G.hidden (fun c => φ.viol c.log) Z =
      prTrue (SPComp.bind (G.logView Z.input) (queryEnv Z φ).dist) Z.heap := by
  rw [G.prBad_hidden, G.prBad_corr_eq φ (hideEnv Z), G.logView_eq]
  simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind, queryEnv, corrEnv, hideEnv,
    Open.reduceEnv]
  rfl

/-! ## Realizations and hops -/

/-- The final log and the final state of an environment against the system with events are the
final log and the final state of the hidden system, at the environment `openEnv`. -/
theorem CvGame.bind_logView (G : CvGame I) {ζ : Type}
    (Z : Env (Strat ζ (CvCall I) (CvReply I)) (ζ × List I.Ev)) :
    SPComp.bind (G.logView Z.input) Z.dist =
      SPComp.bind (view G.sys (openEnv Z).input) (openEnv Z).dist := by
  rw [G.logView_eq]
  simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind, openEnv]
  rfl

/-- **A realization with events gives a realization with the final log.** -/
theorem CvLogRealizes.of_realizes {G G' : CvGame I} {ε : CvBound I}
    (h : Realizes G.sys G'.sys ε) :
    CvLogRealizes G G' fun ζ Z => ε ((ζ × Unit) × List I.Ev) (openEnv Z) := by
  intro ζ Z
  have h1 := h ((ζ × Unit) × List I.Ev) (openEnv Z)
  simpa only [Env.gap, CvGame.bind_logView, openEnv] using h1

/-- Realizations with the final log compose. -/
theorem CvLogRealizes.trans {G G' G'' : CvGame I} {ε ε' : CvLogBound I}
    (h : CvLogRealizes G G' ε) (h' : CvLogRealizes G' G'' ε') :
    CvLogRealizes G G'' fun ζ Z => ε ζ Z + ε' ζ Z :=
  fun ζ => DistC.triangle (h ζ) (h' ζ)

/-- **A realization with the final log gives a hop of every query.** -/
theorem CvLogRealizes.queryLe {G G' : CvGame I} {ε : CvLogBound I}
    (h : CvLogRealizes G G' ε) (φ : CvCorr I) :
    CvQueryLe G φ G' φ fun ζ Z => ε ζ (queryEnv Z φ) := by
  intro ζ Z
  have h1 := h ζ (queryEnv Z φ)
  simp only [Env.gap, queryEnv] at h1
  rw [G.prBad_hidden_logView, G'.prBad_hidden_logView]
  exact le_add_of_absDiff_le h1

/-- **A realization with the final log gives a realization of the hidden systems.** -/
theorem CvLogRealizes.hidden {G G' : CvGame I} {ε : CvLogBound I}
    (h : CvLogRealizes G G' ε) :
    Realizes G.hidden G'.hidden fun ζ Z =>
      ε ζ ⟨Z.input, Z.heap, fun zl => Z.dist zl.1⟩ := by
  intro ζ Z
  have h1 := h ζ ⟨Z.input, Z.heap, fun zl => Z.dist zl.1⟩
  simpa [Env.gap, CvGame.logView, view, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind] using h1

/-- **A realization with events gives a hop of every query.** -/
theorem CvQueryLe.of_realizes {G G' : CvGame I} {ε : CvBound I}
    (h : Realizes G.sys G'.sys ε) (φ : CvCorr I) :
    CvQueryLe G φ G' φ fun ζ Z => ε ((ζ × Unit) × List I.Ev) (corrEnv (hideEnv Z) φ) := by
  intro ζ Z
  have h1 := CvCorrBound.transport (φ := φ) (δ := fun ζ Z => prBad G'.sys (fun c => φ.viol c.log) Z)
    h (fun _ _ => le_rfl) (ζ × Unit) (hideEnv Z)
  rw [G.prBad_hidden, G'.prBad_hidden]
  exact h1

/-- A game hops to itself at bound `0`. -/
theorem CvQueryLe.refl (G : CvGame I) (φ : CvCorr I) : CvQueryLe G φ G φ fun _ _ => 0 :=
  fun _ _ => by simp

/-- Hops compose, adding their bounds. -/
theorem CvQueryLe.trans {G G' G'' : CvGame I} {φ φ' φ'' : CvCorr I} {ε ε' : CvHiddenBound I}
    (h : CvQueryLe G φ G' φ' ε) (h' : CvQueryLe G' φ' G'' φ'' ε') :
    CvQueryLe G φ G'' φ'' fun ζ Z => ε ζ Z + ε' ζ Z := by
  intro ζ Z
  calc _ ≤ _ := h ζ Z
    _ ≤ (prBad G''.hidden (fun c => φ''.viol c.log) Z + ε' ζ Z) + ε ζ Z := by
      gcongr; exact h' ζ Z
    _ = _ := by ring

/-- **Transport of the bound of a query across a hop.** -/
theorem CvQueryBound.transport {G G' : CvGame I} {φ φ' : CvCorr I} {ε δ : CvHiddenBound I}
    (h : CvQueryLe G φ G' φ' ε) (h' : CvQueryBound G' φ' δ) :
    CvQueryBound G φ fun ζ Z => δ ζ Z + ε ζ Z := by
  intro ζ Z
  exact (h ζ Z).trans (by change _ ≤ δ ζ Z + ε ζ Z; gcongr; exact h' ζ Z)

/-- A bound of a query on the log with events is a bound in the event view. -/
theorem CvQueryBound.of_corr {G : CvGame I} {φ : CvCorr I} {δ : CvBound I}
    (h : CvCorrBound G φ δ) : CvQueryBound G φ fun ζ Z => δ (ζ × Unit) (hideEnv Z) := by
  intro ζ Z
  rw [G.prBad_hidden]
  exact h _ _

/-- The query of an event has the violating logs that contain it. -/
theorem CvCorr.event_violFrom (e : I.Ev) (pre evs : List I.Ev) :
    (CvCorr.event e).violFrom pre evs = decide (e ∈ evs) := by
  induction evs generalizing pre with
  | nil => simp
  | cons e' evs ih =>
    simp only [CvCorr.violFrom, ih]
    by_cases h : e = e' <;> simp [CvCorr.event, h]

/-- A bound of the event `e` is a bound of its query in the event view. -/
theorem CvQueryBound.of_event_bound {G : CvGame I} {e : I.Ev} {δ : CvBound I}
    (h : CvEventBound G e δ) :
    CvQueryBound G (CvCorr.event e) fun ζ Z => δ (ζ × Unit) (hideEnv Z) := by
  intro ζ Z
  rw [G.prBad_hidden]
  have : (fun c : CvConf G => (CvCorr.event e).viol c.log) = G.evBad e := by
    funext c
    simp [CvCorr.viol, CvCorr.event_violFrom, CvGame.evBad]
  rw [this]
  exact h _ _

/-- A secret bit realizes in the event view. -/
theorem CvSecretBit.hidden {G : Bool → CvGame I} {ε : CvBound I} (h : CvSecretBit G ε) :
    Realizes (G false).hidden (G true).hidden fun ζ Z => ε (ζ × Unit) (hideEnv Z) :=
  (hideEvents I).realizes_withSub trivial trivial h

/-! ## One-sided hops -/

/-- Weakening a query. -/
theorem CvQueryLe.mono {G : CvGame I} {φ φ' : CvCorr I}
    (h : ∀ log, φ.viol log = true → φ'.viol log = true) :
    CvQueryLe G φ G φ' fun _ _ => 0 := by
  intro ζ Z
  simpa using prBad_mono G.hidden (fun c hc => h c.log hc) Z

/-- Replacing a query by one that is violated at every call at which the first is. -/
theorem CvQueryLe.of_step {G : CvGame I} {φ ψ : CvCorr I}
    (hcall : ∀ (c : CvConf G) (a : CvCall I) (q : CvConf G × CvOut I),
      IsOutcome (G.sys.step c a) q → φ.violFrom c.log q.2.2 = true →
        ψ.violFrom c.log q.2.2 = true) :
    CvQueryLe G φ G ψ fun _ _ => 0 := by
  intro ζ Z
  rw [G.prBad_hidden, G.prBad_hidden]
  have hinv := CatCrypt.GameLang.prBad_congr_inv G.sys
    (fun c => φ.viol c.log = true → ψ.viol c.log = true)
    (fun h => by simp [CvGame.sys] at h)
    (fun c a hc q hq => by
      intro hv
      have hq' := hq
      simp only [CvGame.sys, isOutcome_map_iff] at hq'
      obtain ⟨r, -, rfl⟩ := hq'
      rw [G.log_next, φ.viol_append] at hv
      rw [G.log_next, ψ.viol_append]
      rcases Bool.or_eq_true _ _ ▸ hv with hv | hv
      · simp [hc hv]
      · have := hcall c a _ hq hv
        simp [this])
    (bad := fun c => φ.viol c.log) (bad' := fun c => φ.viol c.log && ψ.viol c.log)
    (fun c hc => by
      by_cases hv : φ.viol c.log = true
      · simp [hv, hc hv]
      · simp [hv]) (hideEnv Z)
  rw [hinv]
  simpa using prBad_mono G.sys (fun c hc => by simp_all) (hideEnv Z)

/-- The event of the violation bounds the query. -/
theorem CvQueryBound.of_event {G : CvGame I} {φ : CvCorr I} {e : I.Ev} {δ : CvHiddenBound I}
    (hcall : ∀ (c : CvConf G) (a : CvCall I) (q : CvConf G × CvOut I),
      IsOutcome (G.sys.step c a) q → φ.violFrom c.log q.2.2 = true → e ∈ q.2.2)
    (h : CvQueryBound G (CvCorr.event e) δ) : CvQueryBound G φ δ := by
  intro ζ Z
  have h1 := CvQueryLe.of_step (G := G) (φ := φ) (ψ := CvCorr.event e)
    (fun c a q hq hv => by simpa [CvCorr.event_violFrom] using hcall c a q hq hv) ζ Z
  exact h1.trans (by simpa using h ζ Z)

/-- The union of two queries is violated by the events that violate one of them. -/
theorem CvCorr.union_violFrom (φ ψ : CvCorr I) (pre evs : List I.Ev) :
    (φ.union ψ).violFrom pre evs = (φ.violFrom pre evs || ψ.violFrom pre evs) := by
  induction evs generalizing pre with
  | nil => simp
  | cons e evs ih =>
    have hv : (φ.union ψ).violAt pre e = (φ.violAt pre e || ψ.violAt pre e) := rfl
    simp only [CvCorr.violFrom, ih, hv]
    cases φ.violAt pre e <;> cases ψ.violAt pre e <;> simp

/-- The union of two queries is bounded by the sum of their bounds. -/
theorem CvQueryBound.union {G : CvGame I} {φ ψ : CvCorr I} {δ δ' : CvHiddenBound I}
    (h : CvQueryBound G φ δ) (h' : CvQueryBound G ψ δ') :
    CvQueryBound G (φ.union ψ) fun ζ Z => δ ζ Z + δ' ζ Z := by
  intro ζ Z
  have : (fun c : CvConf G => (φ.union ψ).viol c.log) =
      fun c => φ.viol c.log || ψ.viol c.log := by
    funext c; simp [CvCorr.viol, CvCorr.union_violFrom]
  rw [this]
  exact (prBad_or_le G.hidden _ _ Z).trans (add_le_add (h ζ Z) (h' ζ Z))

/-- The game whose calls keep only the events satisfying `keep`. -/
noncomputable def CvGame.keepEvents (G : CvGame I) (keep : I.Ev → Bool) : CvGame I :=
  G.withCall fun s o i a =>
    SPComp.map (fun r => (r.1, r.2.1, r.2.2.filter keep)) (G.call s o i a)

/-- The configuration of `G` as a configuration of `G.keepEvents keep`: the log keeps the events
satisfying `keep`. -/
def CvGame.keepMap (G : CvGame I) (keep : I.Ev → Bool) (c : CvConf G) :
    CvConf (G.keepEvents keep) :=
  ⟨c.st, c.used, c.log.filter keep, c.stopped⟩

/-- A step of the hidden system of `G`, followed by `keepMap`, is a step of the hidden system of
`G.keepEvents keep`. -/
theorem CvGame.keepEvents_hidden_step (G : CvGame I) (keep : I.Ev → Bool) (c : CvConf G)
    (a : CvCall I) :
    SPComp.map (fun p => (G.keepMap keep p.1, p.2)) (G.hidden.step c a) =
      (G.keepEvents keep).hidden.step (G.keepMap keep c) a := by
  have hb : (G.keepEvents keep).blocked (G.keepMap keep c) a = G.blocked c a := rfl
  by_cases hbl : G.blocked c a = true
  · have hbl' : (G.keepEvents keep).blocked (G.keepMap keep c) a = true := by rw [hb]; exact hbl
    simp only [CvGame.hidden, Sys.mapPorts, Sys.relabel, CvGame.sys, G.kernel_blocked c a hbl,
      (G.keepEvents keep).kernel_blocked _ a hbl', SPComp.map, SPComp.bind_assoc,
      SPComp.pure_bind, CvGame.next, CvGame.out]
  · have hbl' : (G.keepEvents keep).blocked (G.keepMap keep c) a = false := by
      rw [hb]; simpa using hbl
    have hbl'' : G.blocked c a = false := by simpa using hbl
    simp only [CvGame.hidden, Sys.mapPorts, Sys.relabel, CvGame.sys, CvGame.kernel, hbl'', hbl',
      Bool.false_eq_true, ↓reduceIte]
    simp only [CvGame.keepEvents, CvGame.withCall, SPComp.map, SPComp.bind_assoc,
      SPComp.pure_bind, CvGame.next, CvGame.out]
    congr 1; funext r
    simp only [CvGame.keepMap, List.filter_append]
    rfl

/-- Removing events does not change the replies. -/
theorem CvGame.keepEvents_realizes_hidden (G : CvGame I) (keep : I.Ev → Bool) :
    Realizes G.hidden (G.keepEvents keep).hidden fun _ _ => 0 :=
  realizes_zero_of_stepMap G.hidden (G.keepEvents keep).hidden (G.keepMap keep) rfl
    (G.keepEvents_hidden_step keep)

/-- A query that reads no removed event is violated by a log exactly when it is violated by the
log of its kept events. -/
theorem CvCorr.violFrom_filter (φ : CvCorr I) (keep : I.Ev → Bool)
    (hdrop : ∀ pre e, keep e = false → φ.violAt pre e = false)
    (hpre : ∀ pre e, φ.violAt pre e = φ.violAt (pre.filter keep) e) :
    ∀ (evs pre : List I.Ev), φ.violFrom pre evs = φ.violFrom (pre.filter keep) (evs.filter keep)
  | [], pre => by simp
  | e :: evs, pre => by
    by_cases hk : keep e = true
    · simp only [CvCorr.violFrom, ← hpre, φ.violFrom_filter keep hdrop hpre evs (pre ++ [e]),
        List.filter_append, List.filter_cons_of_pos hk, List.filter_nil]
    · have hk' : keep e = false := by simpa using hk
      simp only [hdrop pre e hk', CvCorr.violFrom, Bool.false_or,
        φ.violFrom_filter keep hdrop hpre evs (pre ++ [e]), List.filter_append,
        List.filter_cons_of_neg hk, List.filter_nil, List.append_nil]

/-- A query that reads no removed event is not changed by removing events. -/
theorem CvQueryLe.keepEvents (G : CvGame I) (keep : I.Ev → Bool) (φ : CvCorr I)
    (hdrop : ∀ pre e, keep e = false → φ.violAt pre e = false)
    (hpre : ∀ pre e, φ.violAt pre e = φ.violAt (pre.filter keep) e) :
    CvQueryLe G φ (G.keepEvents keep) φ fun _ _ => 0 := by
  intro ζ Z
  rw [prBad_eq_of_stepMap G.hidden (G.keepEvents keep).hidden (G.keepMap keep)
    (fun c => φ.viol c.log) (fun c => φ.viol c.log) rfl (G.keepEvents_hidden_step keep)
    (fun c => (φ.violFrom_filter keep hdrop hpre c.log []).symm) Z]
  simp

/-! ## The meaning of the correspondences on a log -/

/-- A log does not violate a query when no event violates it after the events before it. -/
theorem CvCorr.violFrom_eq_false_iff (φ : CvCorr I) : ∀ (evs pre : List I.Ev),
    φ.violFrom pre evs = false ↔
      ∀ i : Fin evs.length, φ.violAt (pre ++ evs.take i) evs[i] = false
  | [], pre => by simp
  | e :: evs, pre => by
    rw [CvCorr.violFrom, Bool.or_eq_false_iff, φ.violFrom_eq_false_iff evs (pre ++ [e])]
    constructor
    · rintro ⟨h0, h1⟩ ⟨i, hi⟩
      cases i with
      | zero => simpa using h0
      | succ j => simpa [List.take_succ_cons, List.append_assoc] using h1 ⟨j, by simpa using hi⟩
    · intro h
      refine ⟨by simpa using h ⟨0, by simp⟩, fun ⟨j, hj⟩ => ?_⟩
      simpa [List.take_succ_cons, List.append_assoc] using h ⟨j + 1, by simpa using hj⟩

/-- **The non-injective correspondence on a log**: every end event has an earlier event that
justifies it. -/
theorem CvCorr.nonInj_viol_eq_false_iff (isEnd : I.Ev → Bool) (just : I.Ev → I.Ev → Bool)
    (log : List I.Ev) :
    (CvCorr.nonInj isEnd just).viol log = false ↔
      ∀ i : Fin log.length, isEnd log[i] = true →
        ∃ j : Fin log.length, j < i ∧ just log[i] log[j] = true := by
  rw [CvCorr.viol, CvCorr.violFrom_eq_false_iff]
  refine forall_congr' fun i => ?_
  simp only [CvCorr.nonInj, List.nil_append, Bool.and_eq_false_iff, Bool.not_eq_false',
    List.any_eq_true, List.mem_take_iff_getElem]
  constructor
  · intro h hend
    rcases h with h | ⟨x, ⟨k, hk, rfl⟩, hj⟩
    · grind
    · exact ⟨⟨k, by omega⟩, by simpa [Fin.lt_def] using hk, hj⟩
  · intro h
    by_cases hend : isEnd log[i] = true
    · obtain ⟨j, hji, hj⟩ := h hend
      exact Or.inr ⟨log[j], ⟨j, by grind, rfl⟩, hj⟩
    · exact Or.inl (by simpa using hend)

section Matching

variable {K : Type} [DecidableEq K]

/-- The number of the first `i` positions of `f` with value `some k`, as the count of a list. -/
theorem countP_take_eq_card {α : Type} (g : α → Option K) (k : K) (log : List α) :
    ∀ i, i ≤ log.length →
      (log.take i).countP (fun e' => decide (g e' = some k)) =
        ((Finset.range i).filter (fun j => (log[j]?).bind g = some k)).card
  | 0, _ => by simp
  | i + 1, hi => by
    have ih := countP_take_eq_card g k log i (by omega)
    have hlt : i < log.length := by omega
    rw [List.take_add_one, List.countP_append, ih, Finset.range_add_one, Finset.filter_insert,
      List.getElem?_eq_getElem hlt]
    by_cases h : g log[i] = some k
    · simp [h]
    · simp [h]

/-- **Matching from counts.** If before each position with an end key `k` there are more
positions with begin key `k` than positions with end key `k`, the end positions are matched
injectively to earlier positions with the same begin key. -/
theorem match_of_count (ek bk : ℕ → Option K) :
    ∀ N : ℕ, (∀ i < N, ∀ k, ek i = some k →
        ((Finset.range i).filter (fun j => ek j = some k)).card <
          ((Finset.range i).filter (fun j => bk j = some k)).card) →
      ∃ m : ℕ → ℕ, (∀ i < N, ∀ k, ek i = some k → m i < i ∧ bk (m i) = some k) ∧
        ∀ i < N, ∀ i' < N, ∀ k k', ek i = some k → ek i' = some k' → m i = m i' → i = i'
  | 0, _ => ⟨fun _ => 0, by simp, by simp⟩
  | N + 1, h => by
    obtain ⟨m, hm, hinj⟩ := match_of_count ek bk N fun i hi => h i (Nat.lt_succ_of_lt hi)
    cases hN : ek N with
    | none =>
      refine ⟨m, fun i hi k hk => ?_, fun i hi i' hi' k k' hk hk' hmm => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact hm i hi k hk
        · simp [hN] at hk
      · have hne : ∀ j, j < N + 1 → ∀ k, ek j = some k → j < N := fun j hj k hk => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          · exact hj
          · simp [hN] at hk
        exact hinj i (hne i hi k hk) i' (hne i' hi' k' hk') k k' hk hk' hmm
    | some k =>
      have hlt := h N (Nat.lt_succ_self N) k hN
      have hS : (((Finset.range N).filter (fun j => ek j = some k)).image m).card =
          ((Finset.range N).filter (fun j => ek j = some k)).card :=
        Finset.card_image_of_injOn fun a ha b hb hab => by
          obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ha)
          obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
          exact hinj a (Finset.mem_range.1 ha1) b (Finset.mem_range.1 hb1) k k ha2 hb2 hab
      have hsub : ((Finset.range N).filter (fun j => ek j = some k)).image m ⊆
          (Finset.range N).filter (fun j => bk j = some k) := by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
        have := hm a (Finset.mem_range.1 ha1) k ha2
        exact Finset.mem_filter.2
          ⟨Finset.mem_range.2 (lt_trans this.1 (Finset.mem_range.1 ha1)), this.2⟩
      obtain ⟨j, hjB, hjS⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := ((Finset.range N).filter (fun j => ek j = some k)).image m)
        (t := (Finset.range N).filter (fun j => bk j = some k)) (by rw [hS]; exact hlt)
      obtain ⟨hjN, hjk⟩ := Finset.mem_filter.1 hjB
      have hjN' := Finset.mem_range.1 hjN
      refine ⟨Function.update m N j, fun i hi k' hk' => ?_, fun i hi i' hi' k1 k2 h1 h2 heq => ?_⟩
      · by_cases hiN : i = N
        · subst hiN
          have hkk : k' = k := by rw [hN] at hk'; exact (Option.some.inj hk').symm
          subst hkk
          simpa [Function.update_self] using ⟨hjN', hjk⟩
        · have hiN' : i < N := by omega
          simpa only [Function.update_of_ne hiN] using hm i hiN' k' hk'
      · have key : ∀ i' < N, ∀ k2, ek i' = some k2 → j ≠ m i' := by
          intro i' hi' k2 h2 hj
          have h3 := hm i' hi' k2 h2
          have hk2 : k2 = k := by
            rw [← hj, hjk] at h3; exact (Option.some.inj h3.2).symm
          subst hk2
          exact hjS (Finset.mem_image.2 ⟨i', Finset.mem_filter.2 ⟨Finset.mem_range.2 hi', h2⟩,
            hj.symm⟩)
        by_cases hiN : i = N <;> by_cases hiN' : i' = N
        · omega
        · subst hiN
          exact absurd (by simpa [Function.update_of_ne hiN'] using heq)
            (key i' (by omega) k2 h2)
        · subst hiN'
          exact absurd (by simpa [Function.update_of_ne hiN] using heq.symm)
            (key i (by omega) k1 h1)
        · simp only [Function.update_of_ne hiN, Function.update_of_ne hiN'] at heq
          exact hinj i (by omega) i' (by omega) k1 k2 h1 h2 heq

/-- **Counts from a matching.** A matching of the end positions to earlier positions with the same
begin key gives more positions with begin key `k` than with end key `k` before an end position
with key `k`. -/
theorem count_of_match (ek bk : ℕ → Option K) (m : ℕ → ℕ) (N : ℕ)
    (hm : ∀ i < N, ∀ k, ek i = some k → m i < i ∧ bk (m i) = some k)
    (hinj : ∀ i < N, ∀ i' < N, ∀ k k', ek i = some k → ek i' = some k' → m i = m i' → i = i') :
    ∀ i < N, ∀ k, ek i = some k →
      ((Finset.range i).filter (fun j => ek j = some k)).card <
        ((Finset.range i).filter (fun j => bk j = some k)).card := by
  intro i hi k hk
  have hE : ((Finset.range (i + 1)).filter (fun j => ek j = some k)).card =
      ((Finset.range i).filter (fun j => ek j = some k)).card + 1 := by
    simp only [Finset.range_add_one, Finset.filter_insert, hk, ↓reduceIte]
    exact Finset.card_insert_of_notMem (by simp)
  have hle : ((Finset.range (i + 1)).filter (fun j => ek j = some k)).card ≤
      ((Finset.range i).filter (fun j => bk j = some k)).card := by
    refine Finset.card_le_card_of_injOn m (fun j hj => ?_) (fun j hj j' hj' hjj => ?_)
    · obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
      have hj1' := Finset.mem_range.1 hj1
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_of_lt_of_le
        (hm j (by omega) k hj2).1 (by omega)), (hm j (by omega) k hj2).2⟩
    · obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hj)
      obtain ⟨hj1', hj2'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hj')
      have h1 := Finset.mem_range.1 hj1
      have h2 := Finset.mem_range.1 hj1'
      exact hinj j (by omega) j' (by omega) k k hj2 hj2' hjj
  omega

end Matching

/-- **The injective correspondence on a log**: the end events with a key are matched to distinct
earlier events with the same begin key. -/
theorem CvCorr.inj_viol_eq_false_iff {K : Type} [DecidableEq K]
    (endKey beginKey : I.Ev → Option K) (log : List I.Ev) :
    (CvCorr.inj endKey beginKey).viol log = false ↔
      ∃ m : {i : Fin log.length // (endKey log[i]).isSome = true} ↪ Fin log.length,
        ∀ i, m i < i.1 ∧ beginKey log[m i] = endKey log[i.1] := by
  obtain ⟨ek, hek⟩ : ∃ ek : ℕ → Option K, ∀ i, ek i = (log[i]?).bind endKey := ⟨_, fun _ => rfl⟩
  obtain ⟨bk, hbk⟩ : ∃ bk : ℕ → Option K, ∀ i, bk i = (log[i]?).bind beginKey := ⟨_, fun _ => rfl⟩
  have hek' : ∀ (i : ℕ) (hi : i < log.length), ek i = endKey log[i] := fun i hi => by
    simp [hek, List.getElem?_eq_getElem hi]
  have hbk' : ∀ (i : ℕ) (hi : i < log.length), bk i = beginKey log[i] := fun i hi => by
    simp [hbk, List.getElem?_eq_getElem hi]
  have hC : (CvCorr.inj endKey beginKey).viol log = false ↔ ∀ i < log.length, ∀ k,
      ek i = some k → ((Finset.range i).filter (fun j => ek j = some k)).card <
        ((Finset.range i).filter (fun j => bk j = some k)).card := by
    rw [CvCorr.viol, CvCorr.violFrom_eq_false_iff]
    have hcnt : ∀ (i : ℕ) (hi : i < log.length) (k : K),
        (log.take i).countP (fun e' => decide (endKey e' = some k)) =
          ((Finset.range i).filter (fun j => ek j = some k)).card ∧
        (log.take i).countP (fun e' => decide (beginKey e' = some k)) =
          ((Finset.range i).filter (fun j => bk j = some k)).card := fun i hi k => by
      refine ⟨?_, ?_⟩
      · rw [countP_take_eq_card endKey k log i hi.le]; simp only [hek]
      · rw [countP_take_eq_card beginKey k log i hi.le]; simp only [hbk]
    constructor
    · intro h i hi k hk
      have h1 := h ⟨i, hi⟩
      have hk' : endKey log[i] = some k := by rw [← hek' i hi]; exact hk
      simp only [CvCorr.inj, List.nil_append, Fin.getElem_fin, hk', decide_eq_false_iff_not,
        not_le] at h1
      rw [(hcnt i hi k).1, (hcnt i hi k).2] at h1
      exact h1
    · intro h ⟨i, hi⟩
      simp only [CvCorr.inj, List.nil_append, Fin.getElem_fin]
      cases hk : endKey log[i] with
      | none => rfl
      | some k =>
        simp only [decide_eq_false_iff_not, not_le]
        rw [(hcnt i hi k).1, (hcnt i hi k).2]
        exact h i hi k (by rw [hek' i hi]; exact hk)
  rw [hC]
  constructor
  · intro h
    obtain ⟨m, hm, hinj⟩ := match_of_count ek bk log.length h
    have hiso : ∀ x : {i : Fin log.length // (endKey log[i]).isSome = true},
        ∃ k, ek x.1.1 = some k := fun x => by
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 x.2
      exact ⟨k, by rw [hek' _ x.1.2]; exact hk⟩
    have hmx : ∀ x : {i : Fin log.length // (endKey log[i]).isSome = true},
        m x.1.1 < x.1.1 ∧ bk (m x.1.1) = ek x.1.1 := fun x => by
      obtain ⟨k, hk⟩ := hiso x
      obtain ⟨hlt, hb⟩ := hm x.1.1 x.1.2 k hk
      exact ⟨hlt, by rw [hb, hk]⟩
    refine ⟨⟨fun x => ⟨m x.1.1, lt_trans (hmx x).1 x.1.2⟩, fun x y hxy => ?_⟩, fun x => ?_⟩
    · obtain ⟨k1, h1⟩ := hiso x
      obtain ⟨k2, h2⟩ := hiso y
      exact Subtype.ext (Fin.ext (hinj _ x.1.2 _ y.1.2 k1 k2 h1 h2 (congrArg Fin.val hxy)))
    · refine ⟨(hmx x).1, ?_⟩
      exact (hbk' (m x.1.1) (lt_trans (hmx x).1 x.1.2)).symm.trans
        ((hmx x).2.trans (hek' _ x.1.2))
  · rintro ⟨m, hm⟩
    let mf : ℕ → ℕ := fun i =>
      if h : ∃ hi : i < log.length, (endKey log[i]).isSome = true then (m ⟨⟨i, h.1⟩, h.2⟩).1 else 0
    have hmf : ∀ (i : ℕ) (hi : i < log.length) (h : (endKey log[i]).isSome = true),
        mf i = (m ⟨⟨i, hi⟩, h⟩).1 := fun i hi h => by simp [mf, hi, h]
    have hiso : ∀ i (hi : i < log.length) k, ek i = some k → (endKey log[i]).isSome = true :=
      fun i hi k hk => by rw [hek' i hi] at hk; simp [hk]
    have hm' : ∀ i < log.length, ∀ k, ek i = some k → mf i < i ∧ bk (mf i) = some k := by
      intro i hi k hk
      have h1 := hm ⟨⟨i, hi⟩, hiso i hi k hk⟩
      rw [hmf i hi (hiso i hi k hk)]
      refine ⟨Fin.lt_def.1 h1.1, ?_⟩
      rw [hbk' _ (m ⟨⟨i, hi⟩, hiso i hi k hk⟩).isLt]
      exact h1.2.trans ((hek' i hi).symm.trans hk)
    have hinj' : ∀ i < log.length, ∀ i' < log.length, ∀ k k', ek i = some k → ek i' = some k' →
        mf i = mf i' → i = i' := by
      intro i hi i' hi' k k' hk hk' hmm
      rw [hmf i hi (hiso i hi k hk), hmf i' hi' (hiso i' hi' k' hk')] at hmm
      exact congrArg (fun x => x.1.1) (m.injective (Fin.ext hmm))
    exact count_of_match ek bk mf log.length hm' hinj'


end CatCrypt.Crypto.CryptoVerifLogic

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {I : CvIface}

/-! ## Correspondences with arguments -/

/-- The events of an interface with values: the name of the event and the values of its
arguments. -/
abbrev ArgEv (S : CvSig) := S.EvName × List (Val S)

/-- The encoding `enc` of events keeps the arguments: the decoding `dec` recovers the name and the
values from an event built by `enc`. -/
def ExportEnc.KeepsArgs (enc : ExportEnc S I) (dec : I.Ev → ArgEv S) : Prop :=
  ∀ e vs, dec (enc.ev e vs) = (e, vs)

/-- The projection of the arguments of an event named `e` by `f`, when the event is named `e`. -/
def argsOf (dec : I.Ev → ArgEv S) (e : S.EvName) {X : Type} (f : List (Val S) → Option X)
    (x : I.Ev) : Option X :=
  if (dec x).1 = e then f (dec x).2 else none

/-- **The non-injective correspondence with arguments** `event(eEnd(x̃)) ==> event(eBegin(ỹ))`:
`bindEnd` binds the variables of the pattern of the end event, and `just` is the pattern of the
begin event, in which the remaining variables are existential. -/
def nonInjArgs (dec : I.Ev → ArgEv S) (eEnd eBegin : S.EvName) {X : Type}
    (bindEnd : List (Val S) → Option X) (just : X → List (Val S) → Bool) : CvCorr I :=
  CvCorr.nonInj (fun x => (argsOf dec eEnd bindEnd x).isSome) fun x y =>
    match argsOf dec eEnd bindEnd x with
    | some b => decide ((dec y).1 = eBegin) && just b (dec y).2
    | none => false

/-- **The injective correspondence with arguments**: the end and begin events project their
arguments to the key of the variables they share. -/
def injArgs (dec : I.Ev → ArgEv S) (eEnd eBegin : S.EvName) {K : Type} [DecidableEq K]
    (kEnd kBegin : List (Val S) → Option K) : CvCorr I :=
  CvCorr.inj (argsOf dec eEnd kEnd) (argsOf dec eBegin kBegin)

/-- The arguments of an event built by an encoding that keeps them. -/
theorem ExportEnc.KeepsArgs.argsOf_ev {enc : ExportEnc S I} {dec : I.Ev → ArgEv S}
    (h : enc.KeepsArgs dec) (e e' : S.EvName) {X : Type} (f : List (Val S) → Option X)
    (vs : List (Val S)) :
    argsOf dec e f (enc.ev e' vs) = if e' = e then f vs else none := by
  simp [argsOf, h e' vs]

/-- An end event after a begin event with other values violates the injective correspondence. -/
example (enc : ExportEnc S I) (dec : I.Ev → ArgEv S) (h : enc.KeepsArgs dec)
    (eb ee : S.EvName) (v w : List (Val S)) (hvw : v ≠ w) :
    (injArgs dec ee eb (fun vs => some vs) (fun vs => some vs)).viol
      [enc.ev eb v, enc.ev ee w] = true := by
  by_cases hbe : eb = ee
  · subst hbe
    simp [injArgs, CvCorr.inj, CvCorr.viol, CvCorr.violFrom, h.argsOf_ev]
  · simp [injArgs, CvCorr.inj, CvCorr.viol, CvCorr.violFrom, h.argsOf_ev, hbe, hvw]

/-! ## Game sequences -/

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **A game sequence run by the checker is a hop of every query.** -/
theorem Seq.query_run (ss : List (Step S I)) {G G' : Game S I} (hG : G.WF)
    (hH : Seq.Hyp ρ enc ss G) (h : Seq.run ss G = some G') (φ : CvCorr I) :
    CvQueryLe (G.game ρ enc) φ (G'.game ρ enc) φ fun ζ Z =>
      Seq.bound ρ enc ss G ((ζ × Unit) × List I.Ev) (corrEnv (hideEnv Z) φ) :=
  CvQueryLe.of_realizes (Seq.sound ρ enc ss hG hH h) φ

/-- **A chain of hops between queries composes**, adding the bounds. -/
theorem Seq.queryLe_hops (G : ℕ → Game S I) (Φ : ℕ → CvCorr I) (ε : ℕ → CvHiddenBound I) :
    ∀ n : ℕ, (∀ i < n,
        CvQueryLe ((G i).game ρ enc) (Φ i) ((G (i + 1)).game ρ enc) (Φ (i + 1)) (ε i)) →
      CvQueryLe ((G 0).game ρ enc) (Φ 0) ((G n).game ρ enc) (Φ n)
        fun ζ Z => ∑ i ∈ Finset.range n, ε i ζ Z
  | 0, _ => by
    simp only [Finset.range_zero, Finset.sum_empty]
    exact CvQueryLe.refl _ _
  | n + 1, h => by
    have hn := Seq.queryLe_hops G Φ ε n fun i hi => h i (Nat.lt_succ_of_lt hi)
    have hs := CvQueryLe.trans hn (h n (Nat.lt_succ_self n))
    simp only [Finset.sum_range_succ]
    exact hs

/-- **A bound of a query along a chain of hops between queries.** -/
theorem Seq.query_hops (G : ℕ → Game S I) (Φ : ℕ → CvCorr I) (ε : ℕ → CvHiddenBound I) (n : ℕ)
    (h : ∀ i < n,
      CvQueryLe ((G i).game ρ enc) (Φ i) ((G (i + 1)).game ρ enc) (Φ (i + 1)) (ε i))
    {δ : CvHiddenBound I} (hδ : CvQueryBound ((G n).game ρ enc) (Φ n) δ) :
    CvQueryBound ((G 0).game ρ enc) (Φ 0) fun ζ Z =>
      δ ζ Z + ∑ i ∈ Finset.range n, ε i ζ Z :=
  CvQueryBound.transport (Seq.queryLe_hops ρ enc G Φ ε n h) hδ

/-- **A bound of a query along a chain of realizations.** -/
theorem Seq.query_realizes_hops (G : ℕ → Game S I) (ε : ℕ → CvBound I) (n : ℕ)
    (h : ∀ i < n, Realizes ((G i).game ρ enc).sys ((G (i + 1)).game ρ enc).sys (ε i))
    {φ : CvCorr I} {δ : CvHiddenBound I} (hδ : CvQueryBound ((G n).game ρ enc) φ δ) :
    CvQueryBound ((G 0).game ρ enc) φ fun ζ Z =>
      δ ζ Z + ∑ i ∈ Finset.range n, ε i ((ζ × Unit) × List I.Ev) (corrEnv (hideEnv Z) φ) :=
  CvQueryBound.transport
    (CvQueryLe.of_realizes (Seq.realizes_hops ρ enc G ε n h) φ) hδ

/-- A chain of realizations with the final log composes, adding the bounds. -/
theorem Seq.log_realizes_hops (G : ℕ → Game S I) (ε : ℕ → CvLogBound I) :
    ∀ n : ℕ, (∀ i < n, CvLogRealizes ((G i).game ρ enc) ((G (i + 1)).game ρ enc) (ε i)) →
      CvLogRealizes ((G 0).game ρ enc) ((G n).game ρ enc)
        fun ζ Z => ∑ i ∈ Finset.range n, ε i ζ Z
  | 0, _ => by
    simp only [Finset.range_zero, Finset.sum_empty]
    exact fun ζ => DistC.refl _
  | n + 1, h => by
    have hn := Seq.log_realizes_hops G ε n fun i hi => h i (Nat.lt_succ_of_lt hi)
    have hs := CvLogRealizes.trans hn (h n (Nat.lt_succ_self n))
    simp only [Finset.sum_range_succ]
    exact hs

/-- **A bound of a query along a chain of realizations with the final log.** -/
theorem Seq.query_log_hops (G : ℕ → Game S I) (ε : ℕ → CvLogBound I) (n : ℕ)
    (h : ∀ i < n, CvLogRealizes ((G i).game ρ enc) ((G (i + 1)).game ρ enc) (ε i))
    {φ : CvCorr I} {δ : CvHiddenBound I} (hδ : CvQueryBound ((G n).game ρ enc) φ δ) :
    CvQueryBound ((G 0).game ρ enc) φ fun ζ Z =>
      δ ζ Z + ∑ i ∈ Finset.range n, ε i ζ (queryEnv Z φ) :=
  CvQueryBound.transport ((Seq.log_realizes_hops ρ enc G ε n h).queryLe φ) hδ

end CatCrypt.GameLang
