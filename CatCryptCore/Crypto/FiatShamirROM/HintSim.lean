/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.Reduction

/-!
# Fiat–Shamir in the random-oracle model with a hint stream

The signing-oracle simulation and the forking bound of `FiatShamirROM.StatHVZK` and
`FiatShamirROM.Reduction` for a simulator that reads a stream of hints. The key holder
samples a hint stream `hs : ℕ → Hint` together with the key pair; the simulated signing
oracle answers its `i`-th query from the hint `hs i` by the hinted simulator, programming
the random oracle at the simulated commitment. Zero knowledge with hints is computational:
the loss of the signing hop is the advantage of a constructed distinguisher in the
hint-HVZK game, in which the distinguisher asks a transcript oracle for its transcripts,
answered by the honest prover in one world and by the hinted simulator on consecutive hints
in the other. The relation reduction receives the statement and the hint stream.

## Main definitions

* `HintStream P` — a hint type, the law of the hint stream at a generated pair, and the
  hinted simulator; `HintStream.unhinted P` is the stream of `Unit` hints read by
  `P.simulate`
* `srcStep src` — the simulated oracle whose `i`-th signing query reads a transcript
  from `src i`
* `hintZKAdvantage H D` — the hint-HVZK advantage of a transcript-oracle distinguisher
* `hintSimAdvantage H A` — the advantage in the EUF-CMA game with the hinted simulator
* `hintDist A` — the distinguisher that runs the EUF-CMA game of `A` with the signing
  queries answered from the transcript oracle
* `hintRelAdvantage H B` — the relation advantage of a reduction given the hint stream
* `hintExtractReduction H A` — the forking reduction on the statement and the hints

## Main results

* `eufcmaAdvantage_le_hintSimAdvantage_perKey` — the EUF-CMA advantage is at most the
  hinted simulated-game advantage, plus `hintZKAdvantage H (hintDist A)`, plus the
  expectation over generated pairs of `qS·(qH + 1 + qS)·γ(x, w)`
* `hintSimAdvantage_sq_div_sub_le` — `ε²/(qH + 1) − ε/|Ch|` is at most the hinted
  relation advantage of `hintExtractReduction H A` for the hinted simulated-game
  advantage `ε`
* `hintSimAdvantage_unhinted`, `hintRelAdvantage_unhinted` — the stream of `Unit` hints
  gives the simulated game and the relation game of `FiatShamirROM.Reduction`

## References

* M. Bellare, G. Neven, *Multi-signatures in the plain public-key model and a
  general forking lemma*, CCS 2006.
* M. A. Aardal, A. Basso, L. De Feo, S. Patranabis, B. Wesolowski, *A complete security
  proof of SQIsign*, ePrint 2025/379 (hints in the Fiat–Shamir transform).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.OracleForking
open scoped ENNReal

/-! ## Hint streams -/

/-- A hint stream for the Σ-protocol `P`: the hint type, the law of the stream of hints
sampled by the key holder at a generated pair, and the hinted simulator, which outputs a
commitment and a response for a challenge from a hint and simulator randomness. -/
structure HintStream (P : Sigma) : Type 1 where
  /-- Hints. -/
  Hint : Type
  /-- The law of the hint stream at a statement–witness pair. -/
  hints : P.Stmt × P.Wit → PMF (ℕ → Hint)
  /-- The hinted simulator. -/
  sim : P.Stmt → Hint → P.Ch → P.SimRand → P.Com × P.Resp

namespace HintStream

/-- The stream of `Unit` hints, read by the simulator of `P`. -/
noncomputable def unhinted (P : Sigma) : HintStream P where
  Hint := Unit
  hints _ := PMF.pure fun _ => ()
  sim x _ e s := P.simulate x e s

end HintStream

variable {P : Sigma} {M : Type} [DecidableEq M]

/-! ## Transcript sources -/

namespace Sigma

variable (P)

/-- A transcript as the transcript oracle answers it: the challenge, commitment and
response when the response is accepted, and nothing otherwise. -/
def maskT (p : P.Ch × (P.Com × P.Resp)) : Option (P.Ch × P.Com × P.Resp) :=
  if P.accept p.2.2 then some (p.1, p.2) else none

/-- The view on `m` of an answer of the transcript oracle. -/
def maskView (m : M) : Option (P.Ch × P.Com × P.Resp) → (P.toProtocol M).View
  | some (e, az) => ([((az.1, m), e)], some az)
  | none => ([], none)

/-- The honest transcript source at `(x, w)`: a uniform challenge and the commitment and
response of the prover on uniform randomness. -/
noncomputable def honestSrc (x : P.Stmt) (w : P.Wit) : PMF (P.Ch × (P.Com × P.Resp)) :=
  (PMF.uniformFintype P.Ch).bind fun e =>
    (PMF.uniformFintype P.Rand).map fun r => (e, (P.commit x w r, P.respond x w r e))

/-- The Σ-protocol `P` with the honest prover at `w` as simulator. -/
def honestAt (w : P.Wit) : Sigma :=
  { P with
    SimRand := P.Rand
    finSimRand := P.finRand
    neSimRand := P.neRand
    simulate := fun x e r => (P.commit x w r, P.respond x w r e) }

end Sigma

/-- The view of a masked transcript is the view of the transcript. -/
theorem Sigma.maskView_maskT (m : M) (p : P.Ch × (P.Com × P.Resp)) :
    P.maskView m (P.maskT p) = P.transcriptView m p.1 p.2 := by
  unfold Sigma.maskT Sigma.transcriptView
  split <;> rfl

/-- The hinted transcript source at the statement `x` and the hint `h`: a uniform
challenge and the output of the hinted simulator on uniform simulator randomness. -/
noncomputable def HintStream.src (H : HintStream P) (x : P.Stmt) (h : H.Hint) :
    PMF (P.Ch × (P.Com × P.Resp)) :=
  (PMF.uniformFintype P.Ch).bind fun e =>
    (PMF.uniformFintype P.SimRand).map fun s => (e, H.sim x h e s)

/-! ## The oracle with a transcript source -/

/-- The signing answer on `m` with the transcript `(e, (a, z))`: the view of the
transcript is answered and programmed. -/
def srcOut (t : Tables P M) (b : Bool) (m : M) (p : P.Ch × (P.Com × P.Resp)) :
    Answer P × (Tables P M × Bool) :=
  traceOut t b m ([], P.transcriptView m p.1 p.2)

/-- The simulated oracle whose `i`-th signing query reads its transcript from `src i`;
the index is the number of signed messages. -/
noncomputable def srcStep (src : ℕ → PMF (P.Ch × (P.Com × P.Resp))) (s : Tables P M × Bool) :
    Query P M → Step (Answer P) (Tables P M × Bool) P.Ch
  | .inl k => hashStep s.1 s.2 k
  | .inr m => .plain ((src s.1.signed.length).map (srcOut s.1 s.2 m))

/-! ## The hint-HVZK game -/

/-- A distinguisher of the hint-HVZK game: on the statement, an oracle adversary asking
the transcript oracle for transcripts. -/
abbrev HintDistinguisher (P : Sigma) :=
  P.Stmt → OracleAdv Unit (Option (P.Ch × P.Com × P.Resp)) Bool

/-- The transcript oracle on the source `src`: its state counts the transcripts handed
out, and the `n`-th answer is drawn from `src n`. -/
noncomputable def trOracle (src : ℕ → PMF (P.Ch × (P.Com × P.Resp))) (n : ℕ) (_ : Unit) :
    PMF (Option (P.Ch × P.Com × P.Resp) × ℕ) :=
  (src n).map fun p => (P.maskT p, n + 1)

/-- The real hint-HVZK game: the transcripts are honest. -/
noncomputable def hintZKRealGame (D : HintDistinguisher P) : SPComp Bool :=
  liftPMF (P.gen.bind fun xw =>
    (OracleAdv.run (trOracle fun _ => P.honestSrc xw.1 xw.2) (D xw.1) 0).map Prod.fst)

/-- The simulated hint-HVZK game: the `n`-th transcript is simulated from the `n`-th hint
of the stream sampled at the generated pair. -/
noncomputable def hintZKSimGame (H : HintStream P) (D : HintDistinguisher P) : SPComp Bool :=
  liftPMF (P.gen.bind fun xw => (H.hints xw).bind fun hs =>
    (OracleAdv.run (trOracle fun n => H.src xw.1 (hs n)) (D xw.1) 0).map Prod.fst)

/-- **Hint-HVZK advantage** of the distinguisher `D`: the probability that it outputs
`true` on honest transcripts less the probability on hinted simulated transcripts. -/
noncomputable def hintZKAdvantage (H : HintStream P) (D : HintDistinguisher P) : ℝ≥0∞ :=
  prTrue (hintZKRealGame D) Heap.empty - prTrue (hintZKSimGame H D) Heap.empty

/-! ## The hinted simulated game and the relation game with hints -/

variable {qH qS : ℕ}

/-- The EUF-CMA game with the signing oracle simulated from the hint stream. -/
noncomputable def hintSimGame (H : HintStream P) (A : Adversary P M qH qS) : SPComp Bool :=
  liftPMF (P.gen.bind fun xw => (H.hints xw).bind fun hs =>
    (OracleAdv.run (toOracle (srcStep fun n => H.src xw.1 (hs n)))
      (withVerify xw.1 (A.run xw.1)) (Protocol.Tables.empty, false)).map (wins xw.1))

/-- The advantage in the hinted simulated game. -/
noncomputable def hintSimAdvantage (H : HintStream P) (A : Adversary P M qH qS) : ℝ≥0∞ :=
  prTrue (hintSimGame H A) Heap.empty

/-- The relation game with hints: sample `(x, w) ← P.gen` and the hint stream, run `B` on
`x` and the hints, and check that its output is a witness for `x`. -/
noncomputable def hintRelGame (H : HintStream P) (B : P.Stmt → (ℕ → H.Hint) → PMF P.Wit) :
    SPComp Bool :=
  liftPMF (P.gen.bind fun xw => (H.hints xw).bind fun hs =>
    (B xw.1 hs).map fun w' => decide (P.rel xw.1 w'))

/-- The advantage in the relation game with hints. -/
noncomputable def hintRelAdvantage (H : HintStream P)
    (B : P.Stmt → (ℕ → H.Hint) → PMF P.Wit) : ℝ≥0∞ :=
  prTrue (hintRelGame H B) Heap.empty

/-! ## The reductions -/

/-- The run of the EUF-CMA game against an oracle adversary as a transcript-oracle
adversary: hash queries are answered from the tables kept in its state and fresh uniform
values, signing queries by the next transcript of the transcript oracle; the final output
and tables are mapped by `out`. -/
noncomputable def inlineSign {β : Type} (out : Forgery P M × (Tables P M × Bool) → β) :
    OracleAdv (Query P M) (Answer P) (Forgery P M) → Tables P M × Bool →
      OracleAdv Unit (Option (P.Ch × P.Com × P.Resp)) β
  | .ret f, s => .ret (out (f, s))
  | .rand p k, s => .rand p fun b => inlineSign out (k b) s
  | .query (.inl key) k, s =>
    match s.1.lookup key with
    | some e => inlineSign out (k (.inl e)) s
    | none => .rand (PMF.uniformFintype P.Ch) fun e =>
        inlineSign out (k (.inl e)) ({ s.1 with hash := s.1.hash ++ [(key, e)] }, s.2)
  | .query (.inr m) k, s => .query () fun o =>
      inlineSign out (k (programOut s.1 s.2 m (P.maskView m o)).1)
        (programOut s.1 s.2 m (P.maskView m o)).2

/-- **The hint-HVZK distinguisher.** On the statement `x`, run the EUF-CMA game of `A`
with the signing queries answered from the transcript oracle and output whether the
forgery wins. -/
noncomputable def hintDist (A : Adversary P M qH qS) : HintDistinguisher P :=
  fun x => inlineSign (wins x) (withVerify x (A.run x)) (Protocol.Tables.empty, false)

/-- The forking run of the hinted simulated game on the statement `x` and the hints
`hs`. -/
noncomputable def hintForkGame (H : HintStream P) (A : Adversary P M qH qS) (x : P.Stmt)
    (hs : ℕ → H.Hint) :
    PMF ((Forgery P M × (Tables P M × Bool)) ×
      Option ((Forgery P M × (Tables P M × Bool)) × P.Ch × P.Ch)) :=
  forkRun (srcStep fun n => H.src x (hs n)) hashCount (hitAt x) (withVerify x (A.run x))
    (Protocol.Tables.empty, false)

/-- **The relation reduction with hints.** On the statement `x` and the hints `hs`, run
the hinted simulated game as a forking run and output the extracted witness. -/
noncomputable def hintExtractReduction (H : HintStream P) (A : Adversary P M qH qS) :
    P.Stmt → (ℕ → H.Hint) → PMF P.Wit :=
  fun x hs => (hintForkGame H A x hs).map (extractW x)

/-! ## The run of the distinguisher -/

section Inline

/-- Unfolding lemma of `srcOut`: the signed messages gain `m`. -/
theorem srcOut_signed (t : Tables P M) (b : Bool) (m : M) (p : P.Ch × (P.Com × P.Resp)) :
    (srcOut t b m p).2.1.signed = t.signed ++ [m] := rfl

/-- The distinguisher run against the transcript oracle on `src` is the run of the
adversary against the oracle `srcStep src`, from a state whose counter is the number of
signed messages. -/
theorem run_inlineSign {β : Type} (out : Forgery P M × (Tables P M × Bool) → β)
    (src : ℕ → PMF (P.Ch × (P.Com × P.Resp))) (A : OracleAdv (Query P M) (Answer P) (Forgery P M))
    (s : Tables P M × Bool) (n : ℕ) (hn : n = s.1.signed.length) :
    (OracleAdv.run (trOracle src) (inlineSign out A s) n).map Prod.fst =
      (OracleAdv.run (toOracle (srcStep src)) A s).map out := by
  induction A generalizing s n with
  | ret f => simp [inlineSign, OracleAdv.run, PMF.pure_map]
  | rand q k ih =>
    simp only [inlineSign, OracleAdv.run, PMF.map_bind]
    congr 1
    funext b
    exact ih b s n hn
  | query d k ih =>
    rcases d with key | m
    · cases hl : s.1.lookup key with
      | some e =>
        unfold inlineSign
        simp only [hl, OracleAdv.run, toOracle, srcStep, hashStep, Step.toPMF, PMF.pure_bind]
        exact ih (.inl e) s n hn
      | none =>
        unfold inlineSign
        simp only [hl, OracleAdv.run, toOracle, srcStep, hashStep, Step.toPMF,
          PMF.map_bind, PMF.bind_map, Function.comp_def]
        congr 1
        funext e
        exact ih (.inl e) _ n (by simpa using hn)
    · subst hn
      simp only [inlineSign, OracleAdv.run, trOracle, toOracle, srcStep, Step.toPMF, PMF.map_bind,
        PMF.bind_map, Function.comp_def]
      congr 1
      funext q
      rw [Sigma.maskView_maskT]
      have hs : programOut s.1 s.2 m (P.transcriptView m q.1 q.2) = srcOut s.1 s.2 m q := by
        simp only [srcOut, traceOut]
        rw [hashAll_nil]
      rw [hs]
      have := ih (srcOut s.1 s.2 m q).1 (srcOut s.1 s.2 m q).2 (s.1.signed.length + 1)
        (by rw [srcOut_signed]; simp)
      simpa [PMF.map_comp, Function.comp_def] using this

/-! ## The honest prover as simulator -/

/-- The tables of `P` as tables of the Σ-protocol `P` with the honest prover as
simulator: the same four lists. -/
def tablesCopy (w : P.Wit) (t : Tables P M) : Tables (P.honestAt w) M :=
  ⟨t.hash, t.prog, t.signed, t.rej⟩

/-- The state map of the oracles: the tables are copied and the flag is kept. -/
def stateCopy (w : P.Wit) (s : Tables P M × Bool) : Tables (P.honestAt w) M × Bool :=
  (tablesCopy w s.1, s.2)

/-- The honest prover as simulator has zero statistical HVZK distance at `(x, w)`. -/
theorem statHVZKAt_honestAt (x : P.Stmt) (w : P.Wit) : (P.honestAt w).StatHVZKAt x w 0 := by
  intro e g _ _
  rw [add_zero]
  exact le_rfl

/-- The copy of the tables commutes with programming the entries of a list. -/
theorem programAll_stateCopy (w : P.Wit) (t : Tables P M) (b : Bool)
    (l : List ((P.toProtocol M).Key × P.Ch)) :
    stateCopy w (programAll t b l) = programAll (tablesCopy w t) b l := by
  induction l generalizing t b with
  | nil => rfl
  | cons p l ih =>
    cases hl : t.lookup p.1 with
    | none =>
      have h2 : (tablesCopy w t).lookup p.1 = none := hl
      simp only [programAll, hl, h2]
      exact ih { t with prog := t.prog ++ [p] } b
    | some e =>
      have h2 : (tablesCopy w t).lookup p.1 = some e := hl
      simp only [programAll, hl, h2]
      exact ih t true

/-- The real oracle of `P` at `(x, w)` is mapped to the real oracle of the Σ-protocol with the
honest prover as simulator by the copy of the state. -/
theorem realStep_stateCopy (x : P.Stmt) (w : P.Wit) (s : Tables P M × Bool) (q : Query P M) :
    (toOracle (realStep (G := P.toProtocol M) (x, w)) s q).map (Prod.map id (stateCopy w)) =
      toOracle (realStep (G := (P.honestAt w).toProtocol M) (x, w)) (stateCopy w s) q := by
  rcases q with k | m
  · rcases hl : s.1.lookup k with _ | e
    · have h2 : (stateCopy w s).1.lookup k = none := hl
      rcases hr : lookupIn s.1.rej k with _ | e
      · have h3 : lookupIn (stateCopy w s).1.rej k = none := hr
        simp only [toOracle, realStep, realHashStep, Step.toPMF, hl, h2, hr, h3, PMF.map_comp]
        rfl
      · have h3 : lookupIn (stateCopy w s).1.rej k = some e := hr
        simp only [toOracle, realStep, realHashStep, Step.toPMF, hl, h2, hr, h3, PMF.pure_map]
        rfl
    · have h2 : (stateCopy w s).1.lookup k = some e := hl
      simp only [toOracle, realStep, realHashStep, Step.toPMF, hl, h2, PMF.pure_map]
      rfl
  · simp only [toOracle, realStep, Step.toPMF, sampleVec, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
    rfl

/-- The copy of the state commutes with answering a transcript of the honest source. -/
theorem srcOut_stateCopy (w : P.Wit) (t : Tables P M) (b : Bool) (m : M)
    (q : P.Ch × (P.Com × P.Resp)) :
    Prod.map id (stateCopy w) (srcOut t b m q) =
      traceOut (tablesCopy w t) b m ([], (P.honestAt w).transcriptView m q.1 q.2) := by
  have h := programAll_stateCopy w t b (P.transcriptView m q.1 q.2).1
  simp only [srcOut, traceOut, programOut]
  rw [hashAll_nil, hashAll_nil]
  have h' : programAll (tablesCopy w t) b ((P.honestAt w).transcriptView m q.1 q.2).1 =
      stateCopy w (programAll t b (P.transcriptView m q.1 q.2).1) := h.symm
  rw [h']
  rfl

/-- The oracle with the honest transcript source is mapped to the simulated oracle of the
Σ-protocol with the honest prover as simulator by the copy of the state. -/
theorem srcStep_honestSrc_stateCopy (x : P.Stmt) (w : P.Wit) (s : Tables P M × Bool)
    (q : Query P M) :
    (toOracle (srcStep fun _ => P.honestSrc x w) s q).map (Prod.map id (stateCopy w)) =
      toOracle (simStep (G := (P.honestAt w).toProtocol M) x) (stateCopy w s) q := by
  rcases q with k | m
  · rcases hl : s.1.lookup k with _ | e
    · have h2 : (stateCopy w s).1.lookup k = none := hl
      simp only [toOracle, srcStep, simStep, hashStep, Step.toPMF, hl, h2, PMF.map_comp]
      rfl
    · have h2 : (stateCopy w s).1.lookup k = some e := hl
      simp only [toOracle, srcStep, simStep, hashStep, Step.toPMF, hl, h2, PMF.pure_map]
      rfl
  · simp only [toOracle, srcStep, simStep, Step.toPMF, sampleVec, PMF.map_comp]
    rw [bind_uniformFintype_fin_one]
    unfold Sigma.honestSrc
    simp only [PMF.map_bind, PMF.map_comp]
    congr 1
    funext c
    congr 1
    funext r
    simp only [Function.comp_def, simSignOut]
    have hst := Sigma.simTrace_toProtocol (P := P.honestAt w) (M := M)
      (stateCopy w s).1.lookup x m (fun _ => c) r
    rw [hst]
    exact srcOut_stateCopy w s.1 s.2 m (c, P.commit x w r, P.respond x w r c)

/-- The verifier's values do not depend on the simulator. -/
theorem verifyVals_honestAt (w : P.Wit) (look : (P.toProtocol M).Key → Option P.Ch) (x : P.Stmt)
    (m : M) (σ : P.Com × P.Resp) (n : ℕ) (acc : List P.Ch) :
    verifyVals (G := (P.honestAt w).toProtocol M) look x m σ n acc =
      verifyVals (G := P.toProtocol M) look x m σ n acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih => exact congrArg (fun f => (look _).bind f) (funext fun e => ih _)

/-- The verification predicate does not depend on the simulator. -/
theorem verify_honestAt (w : P.Wit) (x : P.Stmt) (m : M) (σ : P.Com × P.Resp)
    (vs : List P.Ch) :
    ((P.honestAt w).toProtocol M).verify x m σ vs = (P.toProtocol M).verify x m σ vs := by
  rcases vs with _ | ⟨e, _ | ⟨e', vs⟩⟩ <;> rfl

/-- Winning does not see the copy of the state. -/
theorem wins_stateCopy (w : P.Wit) (x : P.Stmt) (y : Forgery P M × (Tables P M × Bool)) :
    wins (G := (P.honestAt w).toProtocol M) x (y.1, stateCopy w y.2) =
      wins (G := P.toProtocol M) x y := by
  unfold wins
  congr 1
  erw [verifyVals_honestAt]
  split <;> first | rfl | exact verify_honestAt w _ _ _ _

/-- Events related by a map have equal outer measures under a pushed-forward law. -/
theorem toOuterMeasure_eq_of_map {α β : Type} (p : PMF α) (q : PMF β) (f : α → β)
    (h : p.map f = q) (S : Set α) (S' : Set β) (hS : ∀ a, a ∈ S ↔ f a ∈ S') :
    p.toOuterMeasure S = q.toOuterMeasure S' := by
  have hS' : S = f ⁻¹' S' := Set.ext hS
  rw [← h, PMF.toOuterMeasure_map_apply, hS']

/-- The real run at one generated pair wins with probability at most the probability that the
hint distinguisher outputs `true` on honest transcripts, plus the key bound. -/
theorem real_wins_le_hintReal (x : P.Stmt) (w : P.Wit) {γ : ℝ≥0∞} (hγ : P.CommitBoundAt x w γ)
    {qH qS : ℕ} (A : Adversary P M qH qS) :
    (OracleAdv.run (toOracle (realStep (G := P.toProtocol M) (x, w)))
        (withVerify x (A.run x)) (Protocol.Tables.empty, false)).toOuterMeasure
        {y | wins x y = true} ≤
      (OracleAdv.run (trOracle fun _ => P.honestSrc x w) (hintDist A x) 0).map Prod.fst true +
        ((qS * (qH + 1 + qS) : ℕ) : ℝ≥0∞) * γ := by
  set B : OracleAdv (Query P M) (Answer P) (Forgery P M) := withVerify x (A.run x) with hBd
  have hB : IsQueryBound₂ B (qH + (P.toProtocol M).V) qS :=
    isQueryBound₂_withVerify x _ qH qS (A.isQueryBound x)
  have hT := OracleAdv.run_map_state _ _ (stateCopy w) (realStep_stateCopy x w) B
    (Protocol.Tables.empty, false)
  have hS := OracleAdv.run_map_state _ _ (stateCopy w) (srcStep_honestSrc_stateCopy x w) B
    (Protocol.Tables.empty, false)
  have h1 := run_real_wins_le_stat (G := (P.honestAt w).toProtocol M) (x, w)
    (Sigma.statHVZKAt_toProtocol (P.honestAt w) (statHVZKAt_honestAt x w)) B
    (qH + (P.toProtocol M).V) qS hB (stateCopy w (Protocol.Tables.empty, false)) x
  have h2 := run_real_flag_le (G := P.toProtocol M) (x, w) (P.keyBoundAt_toProtocol hγ)
    B _ qS hB Protocol.Tables.empty rfl
  have h3 := run_inlineSign (wins x) (fun _ => P.honestSrc x w) B
    (Protocol.Tables.empty, false) 0 rfl
  have e1 := toOuterMeasure_eq_of_map _ _ _ hT {y | wins x y = true}
    {y | wins (G := (P.honestAt w).toProtocol M) x y = true}
    fun a => iff_of_eq (congrArg (· = true) (wins_stateCopy w x a)).symm
  have e2 := toOuterMeasure_eq_of_map _ _ _ hS {y | wins x y = true}
    {y | wins (G := (P.honestAt w).toProtocol M) x y = true}
    fun a => iff_of_eq (congrArg (· = true) (wins_stateCopy w x a)).symm
  have e3 := toOuterMeasure_eq_of_map _ _ _ hT {y | y.2.2 = true}
    {y | y.2.2 = true} fun _ => Iff.rfl
  have e4 : (PMF.map Prod.fst (OracleAdv.run (trOracle fun _ => P.honestSrc x w)
      (hintDist A x) 0)) true = (OracleAdv.run (toOracle (srcStep fun _ => P.honestSrc x w))
        B (Protocol.Tables.empty, false)).toOuterMeasure {y | wins x y = true} := by
    have h4 : hintDist A x = inlineSign (wins x) B (Protocol.Tables.empty, false) := rfl
    rw [h4, h3, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  have hk : qS * ((Protocol.Tables.empty (G := P.toProtocol M)).hash.length +
      (Protocol.Tables.empty (G := P.toProtocol M)).prog.length +
      (qH + (P.toProtocol M).V) + (P.toProtocol M).μ * qS) = qS * (qH + 1 + qS) := by
    simp [Protocol.Tables.empty]
  rw [hk] at h2
  rw [e1]
  refine h1.trans ?_
  rw [mul_zero, add_zero]
  refine (add_le_add e2.symm.le e3.symm.le).trans ?_
  rw [e4]
  exact add_le_add le_rfl h2

/-- The EUF-CMA advantage is at most the hinted simulated advantage, plus the hint-HVZK advantage
of the distinguisher, plus the expectation of the key bound over the generated pairs. -/
theorem eufcmaAdvantage_le_hintSimAdvantage_perKey (H : HintStream P)
    {γ : P.Stmt × P.Wit → ℝ≥0∞}
    (hγ : ∀ xw ∈ P.gen.support, P.CommitBoundAt xw.1 xw.2 (γ xw)) {qH qS : ℕ}
    (A : Adversary P M qH qS) :
    eufcmaAdvantage A ≤ hintSimAdvantage H A + hintZKAdvantage H (hintDist A) +
      ∑' xw, P.gen xw * (((qS * (qH + 1 + qS) : ℕ) : ℝ≥0∞) * γ xw) := by
  have hReal : eufcmaAdvantage A ≤ prTrue (hintZKRealGame (hintDist A)) Heap.empty +
      ∑' xw, P.gen xw * (((qS * (qH + 1 + qS) : ℕ) : ℝ≥0∞) * γ xw) := by
    unfold eufcmaAdvantage eufcmaGame hintZKRealGame
    rw [prTrue_gameDist, prTrue_liftPMF, PMF.bind_apply, ← tsum_add]
    refine tsum_le_tsum fun xw => ?_
    rw [← mul_add]
    by_cases hxw : xw ∈ P.gen.support
    · exact mul_le_mul_right (real_wins_le_hintReal xw.1 xw.2 (hγ xw hxw) A) _
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hxw]
  have hZK : prTrue (hintZKRealGame (hintDist A)) Heap.empty ≤
      prTrue (hintZKSimGame H (hintDist A)) Heap.empty + hintZKAdvantage H (hintDist A) :=
    le_add_tsub
  have hSim : prTrue (hintZKSimGame H (hintDist A)) Heap.empty = hintSimAdvantage H A := by
    unfold hintSimAdvantage hintSimGame hintZKSimGame
    rw [prTrue_liftPMF, prTrue_liftPMF]
    refine congrArg (· true) (congrArg P.gen.bind
      (funext fun xw => congrArg (H.hints xw).bind (funext fun hs => ?_)))
    exact run_inlineSign (wins xw.1) (fun n => H.src xw.1 (hs n)) _
      (Protocol.Tables.empty, false) 0 rfl
  have h := hReal.trans (add_le_add_left hZK _)
  rw [hSim] at h
  exact h

end Inline

/-! ## Transitions of the transcript-source oracle -/

section Transitions

/-- A source-answered signing attempt keeps the hash entries. -/
theorem srcOut_hash (t : Tables P M) (b : Bool) (m : M) (p : P.Ch × (P.Com × P.Resp)) :
    (srcOut t b m p).2.1.hash = t.hash := by
  grind only [srcOut, traceOut, programOut, hashAll_nil, programAll_tables]

/-- The public entries programmed by a source-answered signing attempt on `m` are on `m`. -/
theorem srcOut_prog (t : Tables P M) (b : Bool) (m : M) (p : P.Ch × (P.Com × P.Resp))
    (q : (P.Com × M) × P.Ch) (hq : q ∈ (srcOut t b m p).2.1.prog) :
    q ∈ t.prog ∨ q.1.2 = m := by
  have hq' : q ∈ (programAll (hashAll t []) b (P.transcriptView m p.1 p.2).1).1.prog := by
    simpa [srcOut, traceOut, programOut] using hq
  rcases (programAll_tables (hashAll t []) b _).2.2.2.2 q hq' with hq | hq
  · exact Or.inl hq
  · refine Or.inr ?_
    change q ∈ (P.transcriptView m p.1 p.2).1 at hq
    unfold Sigma.transcriptView at hq
    split at hq
    · rw [List.mem_singleton] at hq
      subst hq
      rfl
    · simp at hq

theorem srcStep_plain (src : ℕ → PMF (P.Ch × (P.Com × P.Resp))) (s : Tables P M × Bool)
    (d : Query P M) (p : PMF (Answer P × (Tables P M × Bool))) (h : srcStep src s d = .plain p)
    (x : Answer P × (Tables P M × Bool)) (hx : x ∈ p.support) :
    hashCount x.2 = hashCount s := by
  cases d with
  | inl k =>
    simp only [srcStep, hashStep] at h
    cases hl : s.1.lookup k with
    | some e =>
      rw [hl] at h
      cases h
      rw [PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      rfl
    | none =>
      rw [hl] at h
      cases h
  | inr m =>
    simp only [srcStep] at h
    cases h
    obtain ⟨e, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    exact congrArg List.length (srcOut_hash s.1 s.2 m e)

theorem srcStep_fresh (src : ℕ → PMF (P.Ch × (P.Com × P.Resp))) (s : Tables P M × Bool)
    (d : Query P M) (f : P.Ch → Answer P × (Tables P M × Bool)) (h : srcStep src s d = .fresh f) :
    ∃ k, ∀ e, (f e).2.1.hash = s.1.hash ++ [(k, e)] ∧ (f e).2.1.prog = s.1.prog ∧
      (f e).2.1.signed = s.1.signed := by
  cases d with
  | inl k =>
    simp only [srcStep, hashStep] at h
    cases hl : s.1.lookup k with
    | some e =>
      rw [hl] at h
      cases h
    | none =>
      rw [hl] at h
      cases h
      exact ⟨k, fun e => ⟨rfl, rfl, rfl⟩⟩
  | inr m =>
    simp only [srcStep] at h
    cases h

theorem srcStep_hashCount_fresh (src : ℕ → PMF (P.Ch × (P.Com × P.Resp)))
    (s : Tables P M × Bool) (d : Query P M)
    (f : P.Ch → Answer P × (Tables P M × Bool)) (h : srcStep src s d = .fresh f)
    (e : P.Ch) : hashCount (f e).2 = hashCount s + 1 := by
  obtain ⟨k, hk⟩ := srcStep_fresh src s d f h
  simp [hashCount, (hk e).1]

/-- Every source-answered transition extends the hash list, keeps every signing entry on a
signed message, and adds at most one hash entry per hash query. -/
theorem srcStep_support (src : ℕ → PMF (P.Ch × (P.Com × P.Resp))) (s : Tables P M × Bool)
    (d : Query P M) (x : Answer P × (Tables P M × Bool))
    (hx : x ∈ (toOracle (srcStep src) s d).support) :
    s.1.hash <+: x.2.1.hash ∧
      ((∀ p ∈ s.1.prog, p.1.2 ∈ s.1.signed) → ∀ p ∈ x.2.1.prog, p.1.2 ∈ x.2.1.signed) ∧
      (d.isRight → x.2.1.hash = s.1.hash) ∧ x.2.1.hash.length ≤ s.1.hash.length + 1 := by
  cases d with
  | inl k =>
    simp only [toOracle, srcStep, hashStep] at hx
    cases hl : s.1.lookup k with
    | some e =>
      simp only [hl, Step.toPMF, PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨List.prefix_refl _, id, fun h => by simp at h, by simp⟩
    | none =>
      simp only [hl, Step.toPMF, PMF.support_map, Set.mem_image] at hx
      obtain ⟨e, _, rfl⟩ := hx
      exact ⟨List.prefix_append _ _, id, fun h => by simp at h, by simp⟩
  | inr m =>
    simp only [toOracle, srcStep, Step.toPMF] at hx
    obtain ⟨e, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
    refine ⟨by rw [srcOut_hash], ?_, fun _ => srcOut_hash _ _ _ _, by rw [srcOut_hash]; omega⟩
    intro hinv p hp
    change p.1.2 ∈ s.1.signed ++ [m]
    rcases srcOut_prog s.1 s.2 m e p hp with hp | hp
    · exact List.mem_append_left _ (hinv p hp)
    · exact List.mem_append_right _ (List.mem_singleton.mpr hp)

variable {α : Type}

/-- Along a source-answered run, the hash list is extended, every signing entry stays on a
signed message, and a run asking at most `h` hash queries adds at most `h` hash entries. -/
theorem run_src_support (src : ℕ → PMF (P.Ch × (P.Com × P.Resp)))
    (A : OracleAdv (Query P M) (Answer P) α) (h q : ℕ)
    (hA : IsQueryBound₂ A h q) (s : Tables P M × Bool) (y : α × (Tables P M × Bool))
    (hy : y ∈ (OracleAdv.run (toOracle (srcStep src)) A s).support) :
    s.1.hash <+: y.2.1.hash ∧
      ((∀ p ∈ s.1.prog, p.1.2 ∈ s.1.signed) → ∀ p ∈ y.2.1.prog, p.1.2 ∈ y.2.1.signed) ∧
      y.2.1.hash.length ≤ s.1.hash.length + h := by
  induction A generalizing h q s with
  | ret a =>
    rw [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨List.prefix_refl _, id, Nat.le_add_right _ _⟩
  | rand p k ih =>
    rw [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hy
    obtain ⟨b, _, hb⟩ := hy
    exact ih b h q (hA b) s hb
  | query d k ih =>
    rw [OracleAdv.run_query, PMF.mem_support_bind_iff] at hy
    obtain ⟨x, hx, hy⟩ := hy
    obtain ⟨hpx, hinvx, hrx, hlx⟩ := srcStep_support src s d x hx
    cases d with
    | inl key =>
      cases h with
      | zero => exact hA.elim
      | succ h =>
        obtain ⟨hpy, hinvy, hly⟩ := ih x.1 h q (hA x.1) x.2 hy
        exact ⟨hpx.trans hpy, fun hs => hinvy (hinvx hs), by omega⟩
    | inr m =>
      cases q with
      | zero => exact hA.elim
      | succ q =>
        obtain ⟨hpy, hinvy, hly⟩ := ih x.1 h q (hA x.1) x.2 hy
        have hlen := congrArg List.length (hrx rfl)
        exact ⟨hpx.trans hpy, fun hs => hinvy (hinvx hs), by omega⟩

end Transitions

/-! ## The forking bound with hints -/

section Bounds

/-- On a successful fork at any index, the hinted reduction outputs a witness for `x`. -/
theorem rel_extractW_of_hintForkSucc (hSS : P.SpecialSound) (H : HintStream P)
    (A : Adversary P M qH qS) (x : P.Stmt) (hs : ℕ → H.Hint)
    (r : (Forgery P M × (Tables P M × Bool)) ×
      Option ((Forgery P M × (Tables P M × Bool)) × P.Ch × P.Ch))
    (hr : r ∈ (hintForkGame H A x hs).support) (c : ℕ) (hc : forkSucc (hitAt x) c r = true) :
    P.rel x (extractW x r) := by
  rcases h2 : r.2 with _ | ⟨y₂, e₁, e₂⟩
  · simp [forkSucc, h2] at hc
  · simp only [forkSucc, h2, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨h₁, h₂⟩, hne⟩ := hc
    obtain ⟨s₀, d₀, f, hf, hh, hp₁, hp₂⟩ :=
      exists_fresh_of_mem_support_forkRun (srcStep fun n => H.src x (hs n)) hashCount (hitAt x)
        (fun s t => s.1.hash <+: t.1.hash) (fun _ => List.prefix_refl _)
        (fun _ _ _ h h' => h.trans h') (fun s d y hy => (srcStep_support _ s d y hy).1)
        _ _ r y₂ e₁ e₂ hr h2
    have hc0 : c = hashCount s₀ := hitAt_disj x _ _ _ h₁ hh
    obtain ⟨k, hk⟩ := srcStep_fresh _ s₀ d₀ f hf
    rw [(hk e₁).1] at hp₁
    rw [(hk e₂).1] at hp₂
    subst hc0
    obtain ⟨hk₁, hv₁⟩ := hitAt_prefix x s₀.1.hash k e₁ r.1 hp₁ h₁
    obtain ⟨hk₂, hv₂⟩ := hitAt_prefix x s₀.1.hash k e₂ y₂ hp₂ h₂
    have ha : y₂.1.2.1 = r.1.1.2.1 := (Prod.ext_iff.mp (hk₂.trans hk₁.symm)).1
    rw [ha] at hv₂
    simp only [extractW, h2]
    exact hSS x _ e₁ _ e₂ _ hv₁ hv₂ hne

/-- **Forking bound for one statement and one hint stream.** The probability `ε` that the
hinted simulated game is won satisfies `ε²/(qH + 1) − ε/|Ch|` at most the probability that
the hinted reduction outputs a witness for `x`. -/
theorem winProb_sq_div_sub_le_hint (hSS : P.SpecialSound) (H : HintStream P)
    (A : Adversary P M qH qS) (x : P.Stmt) (hs : ℕ → H.Hint) :
    (OracleAdv.run (toOracle (srcStep fun n => H.src x (hs n))) (withVerify x (A.run x))
          (Protocol.Tables.empty, false)).toOuterMeasure {y | wins x y = true} ^ 2 /
        ((qH + 1 : ℕ) : ℝ≥0∞) -
      (OracleAdv.run (toOracle (srcStep fun n => H.src x (hs n))) (withVerify x (A.run x))
          (Protocol.Tables.empty, false)).toOuterMeasure {y | wins x y = true} /
        Fintype.card P.Ch ≤
      (hintForkGame H A x hs).toOuterMeasure {r | P.rel x (extractW x r)} := by
  have hB : IsQueryBound₂ (withVerify x (A.run x)) (qH + 1) qS :=
    isQueryBound₂_withVerify x _ qH qS (A.isQueryBound x)
  have hsum : ∑ c : Fin (qH + 1), accProb (srcStep fun n => H.src x (hs n)) (hitAt x) c
      (withVerify x (A.run x)) (Protocol.Tables.empty, false) =
      (OracleAdv.run (toOracle (srcStep fun n => H.src x (hs n))) (withVerify x (A.run x))
        (Protocol.Tables.empty, false)).toOuterMeasure {y | wins x y = true} := by
    refine sum_fin_toOuterMeasure_eq _ _ (hitAt x) (wins x) (hitAt_disj x) fun y hy => ?_
    obtain ⟨_, hinv, hlen⟩ := run_src_support _ _ _ _ hB _ y hy
    rw [wins_iff_exists_hitAt x y (hinv (by simp [Protocol.Tables.empty]))]
    constructor
    · rintro ⟨c, hc⟩
      have hlt := hitAt_lt x c y hc
      simp only [hashCount, Protocol.Tables.empty, List.length_nil, zero_add] at hlt hlen
      exact ⟨⟨c, by omega⟩, hc⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, hc⟩
  have hBN := sum_accProb_sq_div_sub_le (srcStep fun n => H.src x (hs n)) hashCount (hitAt x)
    (srcStep_plain _) (srcStep_hashCount_fresh _) (hitAt_lt x) (hitAt_disj x) (qH + 1)
    (Nat.succ_pos _) (withVerify x (A.run x)) (Protocol.Tables.empty, false) rfl
  rw [hsum] at hBN
  refine hBN.trans (sum_forkProb_le (srcStep fun n => H.src x (hs n)) hashCount (hitAt x)
    (hitAt_disj x) (qH + 1) _ _ (fun r => P.rel x (extractW x r)) fun r hr c hc => ?_)
  exact rel_extractW_of_hintForkSucc hSS H A x hs r hr c hc

/-- **Forking bound with hints.** The hinted simulated advantage `ε` satisfies
`ε²/(qH + 1) − ε/|Ch|` at most the relation advantage of `hintExtractReduction H A`. -/
theorem hintSimAdvantage_sq_div_sub_le (hSS : P.SpecialSound) (H : HintStream P)
    (A : Adversary P M qH qS) :
    hintSimAdvantage H A ^ 2 / ((qH + 1 : ℕ) : ℝ≥0∞) -
        hintSimAdvantage H A / Fintype.card P.Ch ≤
      hintRelAdvantage H (hintExtractReduction H A) := by
  set Q : ℝ≥0∞ := ((qH + 1 : ℕ) : ℝ≥0∞) with hQ
  set N : ℝ≥0∞ := (Fintype.card P.Ch : ℝ≥0∞) with hN
  have hS : hintSimAdvantage H A = ∑' xw, P.gen xw * ∑' hs, (H.hints xw) hs *
      (OracleAdv.run (toOracle (srcStep fun n => H.src xw.1 (hs n))) (withVerify xw.1 (A.run xw.1))
        (Protocol.Tables.empty, false)).toOuterMeasure {y | wins xw.1 y = true} := by
    unfold hintSimAdvantage hintSimGame
    rw [prTrue_liftPMF_toOuterMeasure]
    simp only [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
    refine tsum_congr fun xw => ?_
    congr 1
  have hR : hintRelAdvantage H (hintExtractReduction H A) = ∑' xw, P.gen xw * ∑' hs,
      (H.hints xw) hs * (hintForkGame H A xw.1 hs).toOuterMeasure
        {r | P.rel xw.1 (extractW xw.1 r)} := by
    unfold hintRelAdvantage hintRelGame hintExtractReduction
    rw [prTrue_liftPMF_toOuterMeasure]
    simp only [PMF.toOuterMeasure_bind_apply, PMF.map_comp, PMF.toOuterMeasure_map_apply]
    refine tsum_congr fun xw => ?_
    congr 1
    refine tsum_congr fun hs => ?_
    congr 2
    ext r
    simp
  rw [hS, hR]
  refine (tsum_mul_sq_div_sub_le _ _ (le_of_eq (PMF.tsum_coe _)) (fun xw => ?_) Q N).trans
    (tsum_le_tsum fun xw => mul_le_mul_right ?_ _)
  · calc _ ≤ ∑' hs, (H.hints xw) hs :=
          tsum_le_tsum fun hs => mul_le_of_le_one_right zero_le
            (toOuterMeasure_le_one _ _)
      _ = 1 := PMF.tsum_coe _
  · refine (tsum_mul_sq_div_sub_le _ _ (le_of_eq (PMF.tsum_coe _))
      (fun _ => toOuterMeasure_le_one _ _) Q N).trans
      (tsum_le_tsum fun hs => mul_le_mul_right ?_ _)
    exact winProb_sq_div_sub_le_hint hSS H A xw.1 hs

end Bounds

end CatCrypt.Crypto.FiatShamirROM
