/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Seq

/-!
# Correspondence queries

CryptoVerif's correspondence queries `event(e₁(x̃)) ==> event(e₂(x̃))` and their injective form
`inj-event(e₁(x̃)) ==> inj-event(e₂(x̃))`, over the log of executed events of a game (`CvConf.log`).
A query is given by its violation at an event: `CvCorr.violAt pre e` says whether the event `e`,
executed after the events `pre`, violates the query. The log violates the query when one of its
events does (`CvCorr.viol`); a violation stays one when events are added (`CvCorr.viol_append`).

* The non-injective query (`CvCorr.nonInj`): an end event is violated when no earlier event
  justifies it.
* The injective query (`CvCorr.inj`): end and begin events carry keys (the arguments, or the
  pairs of session indices of CryptoVerif's `inj-event`); an end event with key `k` is violated
  when the log so far has as many end events with key `k` as begin events with key `k`, that is
  when the end events with key `k` cannot be matched to distinct earlier begin events: a counting
  event.

`CvCorrBound G φ δ` bounds the probability that a run of an environment against `G` reaches a
violating log. An environment that keeps the events of the outputs it observes
(`logStrat`, `corrEnv`) accepts with that probability (`CvGame.prBad_corr_eq`), so the bound moves
across `Realizes` at the cost of the step bound at that environment (`CvCorrBound.transport`), and
along a game sequence (`Seq.corr`). In the last game of a sequence, a game that executes the event
`ev` in every call whose events violate the query has the bound of the event `ev`
(`CvCorrBound.of_event`): the violation of the query is the event `ev` inserted at the end events.

## Main definitions

* `CvCorr`, `CvCorr.violFrom`, `CvCorr.viol` — queries on the log and their violation.
* `CvCorr.nonInj`, `CvCorr.inj` — the non-injective and the injective correspondence.
* `logStrat`, `corrEnv` — the environment that keeps the observed events.
* `CvCorrBound` — the bound of a query.

## Main results

* `CvCorr.viol_append` — violations of a log and of its extension.
* `CvGame.loop_corr`, `CvGame.prBad_corr_eq` — the probability of a violating log as an
  acceptance probability.
* `CvCorrBound.transport`, `Seq.corr` — transport across a realization and along a sequence.
* `CvCorrBound.of_event` — the bound of the event of the violation bounds the query.
* `Seq.corr_of_event` — a correspondence of the first game of a sequence from the event
  of its violation in the last game.

## References

* Blanchet, *Automatically verified mechanized proof of one-encryption key exchange*, CSF 2012
  (correspondence queries in CryptoVerif).

Search words: correspondence, authentication, injective correspondence, inj-event, event log,
violation event, query.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {I : CvIface}

/-! ## Queries on the log of events -/

/-- **A query on the log of events**, given by its violation at an event. -/
structure CvCorr (I : CvIface) where
  /-- Whether the event `e`, executed after the events `pre` (oldest first), violates the
  query. -/
  violAt : List I.Ev → I.Ev → Bool

namespace CvCorr

variable (φ : CvCorr I)

/-- Whether one of the events `evs`, executed after the events `pre`, violates the query. -/
def violFrom : List I.Ev → List I.Ev → Bool
  | _, [] => false
  | pre, e :: evs => φ.violAt pre e || violFrom (pre ++ [e]) evs

/-- Whether the log violates the query. -/
def viol (log : List I.Ev) : Bool := φ.violFrom [] log

/-- A violation of events appended to others is one of the first events or one of the last. -/
theorem violFrom_append : ∀ (pre a b : List I.Ev),
    φ.violFrom pre (a ++ b) = (φ.violFrom pre a || φ.violFrom (pre ++ a) b)
  | pre, [], b => by simp [violFrom]
  | pre, e :: a, b => by
    simp only [List.cons_append, violFrom]
    rw [violFrom_append (pre ++ [e]) a b, List.append_assoc, List.singleton_append,
      Bool.or_assoc]

/-- **A violation stays one.** The extension of a log violates the query when the log does or
the added events do. -/
theorem viol_append (log evs : List I.Ev) :
    φ.viol (log ++ evs) = (φ.viol log || φ.violFrom log evs) := by
  simp [viol, violFrom_append]

/-- The empty log does not violate a query. -/
@[simp] theorem viol_nil : φ.viol [] = false := rfl

/-- No added event, no violation. -/
@[simp] theorem violFrom_nil (pre : List I.Ev) : φ.violFrom pre [] = false := rfl

/-- **The non-injective correspondence** `event(e₁) ==> event(e₂)`: an end event (`isEnd`) is
violated when no earlier event justifies it (`just e e'`: `e'` justifies the end event `e`). -/
def nonInj (isEnd : I.Ev → Bool) (just : I.Ev → I.Ev → Bool) : CvCorr I where
  violAt pre e := isEnd e && !pre.any (just e)

/-- **The injective correspondence** `inj-event(e₁) ==> inj-event(e₂)`, by counting: an end event
with key `k` is violated when the earlier events have no more begin events with key `k` than end
events with key `k`. -/
def inj {K : Type} [DecidableEq K] (endKey beginKey : I.Ev → Option K) : CvCorr I where
  violAt pre e := match endKey e with
    | some k => decide (pre.countP (fun e' => decide (beginKey e' = some k)) ≤
        pre.countP (fun e' => decide (endKey e' = some k)))
    | none => false

end CvCorr

/-! ## The environment that keeps the observed events -/

section Watch

variable {ζ : Type}

/-- The strategy `Z` that also keeps the events of the outputs it observes, oldest first. -/
noncomputable def logStrat (Z : Strat ζ (CvCall I) (CvOut I)) :
    Strat (ζ × List I.Ev) (CvCall I) (CvOut I) where
  rounds := Z.rounds
  init := (Z.init, [])
  next zl := SPComp.map (fun a => ((a.1, zl.2), a.2)) (Z.next zl.1)
  obs zl o := SPComp.map (fun z => (z, zl.2 ++ o.2)) (Z.obs zl.1 o)
  next_noFail _ :=
    CatCrypt.Crypto.Assumptions.SPComp.bind_noFail (Z.next_noFail _) fun _ =>
      SPComp.pure_noFail _
  obs_noFail _ _ :=
    CatCrypt.Crypto.Assumptions.SPComp.bind_noFail (Z.obs_noFail _ _) fun _ =>
      SPComp.pure_noFail _

/-- The environment `Z` with the strategy `logStrat Z.input`, whose distinguisher accepts when the
kept events violate the query `φ`. -/
noncomputable def corrEnv (Z : Env (Strat ζ (CvCall I) (CvOut I)) ζ) (φ : CvCorr I) :
    Env (Strat (ζ × List I.Ev) (CvCall I) (CvOut I)) (ζ × List I.Ev) where
  input := logStrat Z.input
  heap := Z.heap
  dist zl := SPComp.pure (φ.viol zl.2)

/-- **The run of the strategy that keeps the events.** Its kept events are the log of the game,
so its final test of the query is the flag of the violating logs of the run of `Z`. -/
theorem CvGame.loop_corr (G : CvGame I) (φ : CvCorr I) (Z : Strat ζ (CvCall I) (CvOut I))
    {β : Type} :
    ∀ (n : ℕ) (z : ζ) (c : CvConf G) (f : Bool) (C : ζ × CvConf G × Bool → SPComp β),
      f = φ.viol c.log →
      SPComp.bind (loop G.sys (fun _ => false) (logStrat Z) n ((z, c.log), c, false))
          (fun x => C (x.1.1, x.2.1, φ.viol x.1.2)) =
        SPComp.bind (loop G.sys (fun c => φ.viol c.log) Z n (z, c, f)) C := by
  intro n
  induction n with
  | zero => intro z c f C hf; simp [loop, SPComp.pure_bind, hf]
  | succ n ih =>
    intro z c f C hf
    have hn : ∀ zl, (logStrat Z).next zl =
        SPComp.map (fun a => ((a.1, zl.2), a.2)) (Z.next zl.1) := fun _ => rfl
    have ho : ∀ zl o, (logStrat Z).obs zl o =
        SPComp.map (fun z => (z, zl.2 ++ o.2)) (Z.obs zl.1 o) := fun _ _ => rfl
    have hS : ∀ c a, G.sys.step c a =
        SPComp.map (fun r => (G.next c a r, G.out r)) (G.kernel c a) := fun _ _ => rfl
    simp only [loop, hS, hn, ho, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind, Bool.or_false]
    congr 1; funext a; congr 1; funext r; congr 1; funext z'
    rw [show c.log ++ (G.out r).2 = (G.next c a.2 r).log from (G.log_next c a.2 r).symm]
    refine ih _ _ _ _ ?_
    rw [G.log_next c a.2 r, φ.viol_append, ← hf]
    cases f <;> simp

/-- **A violating log as an acceptance probability.** The probability that a run of `Z` against
`G` reaches a log violating `φ` is the probability that `corrEnv Z φ` accepts against `G`. -/
theorem CvGame.prBad_corr_eq (G : CvGame I) (φ : CvCorr I)
    (Z : Env (Strat ζ (CvCall I) (CvOut I)) ζ) :
    prBad G.sys (fun c => φ.viol c.log) Z =
      prTrue (SPComp.bind (view G.sys (corrEnv Z φ).input) (corrEnv Z φ).dist) Z.heap := by
  unfold prBad run view
  rw [← G.loop_corr φ Z.input _ _ _ _ (fun c => SPComp.pure c.2.2) rfl]
  simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
  rfl

end Watch

/-! ## Bounds of queries -/

/-- **The bound of a query on the log**: in every run of every environment against `G`, the log
violates `φ` with probability at most `δ`. -/
def CvCorrBound (G : CvGame I) (φ : CvCorr I) (δ : CvBound I) : Prop :=
  ∀ (ζ : Type) (Z : Env (Strat ζ (CvCall I) (CvOut I)) ζ),
    prBad G.sys (fun c => φ.viol c.log) Z ≤ δ ζ Z

/-- **Transport of the bound of a query.** If `G ≈_ε G'` and `φ` is violated with probability at
most `δ` in `G'`, it is violated with probability at most `δ + ε` in `G`, with `ε` at the
environment that keeps the observed events. -/
theorem CvCorrBound.transport {G G' : CvGame I} {φ : CvCorr I} {ε δ : CvBound I}
    (h : Realizes G.sys G'.sys ε) (h' : CvCorrBound G' φ δ) :
    CvCorrBound G φ fun ζ Z => δ ζ Z + ε (ζ × List I.Ev) (corrEnv Z φ) := by
  intro ζ Z
  have hg := h (ζ × List I.Ev) (corrEnv Z φ)
  have hG := G.prBad_corr_eq φ Z
  have hG' := G'.prBad_corr_eq φ Z
  have hδ := h' ζ Z
  simp only [Env.gap] at hg
  rw [hG]
  rw [hG'] at hδ
  calc _ ≤ prTrue (SPComp.bind (view G'.sys (corrEnv Z φ).input) (corrEnv Z φ).dist) Z.heap +
        ε (ζ × List I.Ev) (corrEnv Z φ) := le_add_of_absDiff_le hg
    _ ≤ δ ζ Z + ε (ζ × List I.Ev) (corrEnv Z φ) := by gcongr

/-- **The event of the violation.** A game that executes the event `ev` in every call whose
events violate `φ` after the log has `φ` violated with at most the probability of `ev`. -/
theorem CvCorrBound.of_event {G : CvGame I} {φ : CvCorr I} {ev : I.Ev} {δ : CvBound I}
    (hcall : ∀ (c : CvConf G) (a : CvCall I) (q : CvConf G × CvOut I),
      IsOutcome (G.sys.step c a) q → φ.violFrom c.log q.2.2 = true → ev ∈ q.2.2)
    (h : CvEventBound G ev δ) : CvCorrBound G φ δ := by
  intro ζ Z
  have hinv := CatCrypt.GameLang.prBad_congr_inv G.sys (fun c => φ.viol c.log = true → ev ∈ c.log)
    (fun h => by simp [CvGame.sys] at h)
    (fun c a hc q hq => by
      intro hv
      have hq' := hq
      simp only [CvGame.sys, isOutcome_map_iff] at hq'
      obtain ⟨r, -, rfl⟩ := hq'
      rw [G.log_next, φ.viol_append] at hv
      rw [G.log_next]
      rcases Bool.or_eq_true _ _ ▸ hv with hv | hv
      · exact List.mem_append_left _ (hc hv)
      · exact List.mem_append_right _ (hcall c a _ hq hv))
    (bad := fun c => φ.viol c.log) (bad' := fun c => φ.viol c.log && G.evBad ev c)
    (fun c hc => by
      by_cases hv : φ.viol c.log = true
      · simp [hv, CvGame.evBad, hc hv]
      · simp [hv]) Z
  rw [hinv]
  exact (prBad_mono G.sys (fun c hc => by simp_all) Z).trans (h ζ Z)

end CatCrypt.Crypto.CryptoVerifLogic

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {I : CvIface} (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Correspondences along a game sequence.** If the query `φ` is violated with probability at
most `δ` in the game a sequence returns, it is violated with probability at most `δ` plus the
bound of the sequence, at the environment that keeps the observed events, in the first game. -/
theorem Seq.corr (ss : List (Step S I)) {G G' : Game S I} (hG : G.WF) (hH : Seq.Hyp ρ enc ss G)
    (h : Seq.run ss G = some G') {φ : CvCorr I} {δ : CvBound I}
    (hδ : CvCorrBound (G'.game ρ enc) φ δ) :
    CvCorrBound (G.game ρ enc) φ fun ζ Z =>
      δ ζ Z + Seq.bound ρ enc ss G (ζ × List I.Ev) (corrEnv Z φ) :=
  CvCorrBound.transport (Seq.sound ρ enc ss hG hH h) hδ

/-- **A correspondence from the event of its violation.** If the game a sequence returns executes
the event `ev` in every call whose events violate `φ`, the query is violated in the first game
with at most the probability of `ev` in the last game plus the bound of the sequence. -/
theorem Seq.corr_of_event (ss : List (Step S I)) {G G' : Game S I} (hG : G.WF)
    (hH : Seq.Hyp ρ enc ss G) (h : Seq.run ss G = some G') {φ : CvCorr I} {ev : I.Ev}
    {δ : CvBound I}
    (hcall : ∀ (c : CvConf (G'.game ρ enc)) (a : CvCall I) (q : CvConf (G'.game ρ enc) × CvOut I),
      IsOutcome ((G'.game ρ enc).sys.step c a) q → φ.violFrom c.log q.2.2 = true → ev ∈ q.2.2)
    (hδ : CvEventBound (G'.game ρ enc) ev δ) :
    CvCorrBound (G.game ρ enc) φ fun ζ Z =>
      δ ζ Z + Seq.bound ρ enc ss G (ζ × List I.Ev) (corrEnv Z φ) :=
  Seq.corr ρ enc ss hG hH h (CvCorrBound.of_event hcall hδ)

end CatCrypt.GameLang
