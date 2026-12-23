/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.PRF
public import CatCryptCore.Squirrel.BadTransfer
public import CatCryptCore.Crypto.RFCheck

/-!
# Guessing the random function at points not yet revealed

A lazily sampled random function answers two kinds of queries: a reveal `inl d`, which returns
the value at `d`, and a check `inr (d, g)`, which returns the value at `d` when its encoding is
`g` and nothing otherwise. A check at a point that no reveal has asked is a guess. The oracle
`RFCheck.oracle` keeps the table, the revealed points and the guesses; its bad event is that some
guess is the encoding of the value at its point.

The bound is proved by deferred sampling. From a state whose values at the points not revealed
are drawn afresh (`RFCheck.resample`), a reveal of such a point is a fresh uniform draw
(`RFCheck.resample_eq_bind`), and a failed check leaves the resampled distribution unchanged,
so that each check adds at most `1 / |R|` to the probability of the bad event. A successful
check is bad already, and the bad event persists (`RFCheck.run_bad_eq_one`), so the answer of a
check can be replaced by a failure (`RFCheck.run_le_run_none`).

For a protocol, the check sites are the terms `eq g (h(u, k[i]))`. The evaluation `STm.evalC`
asks a check at every check site and a reveal at every other hash under `k`; the system
`SqProto.hashToRFC` of the protocol over the random function with checks has the views of the
random-function world `SqProto.hashToRF` of `prf_rule`.

## Main results

* `RFCheck.oracle`, `RFCheck.bad` — the random function with reveals and checks, and the event
  that a guess succeeds.
* `RFCheck.run_bad_le` — an adversary that asks at most `n` checks makes a guess succeed with
  probability at most `n / |R|`, for an injective encoding. Every check counts in `n`, repeated
  checks at one point included.
* `prBad_plug_le` — a bad event of the oracle state of `P.plug orc s₀` that the oracle keeps is
  bounded by the probability that the oracle adversary `OProt.reduce` ends in a bad state.
* `STm.evalC`, `STm.chkCount`, `SqProto.toOProtC`, `SqProto.hashToRFC` — evaluation with checks,
  the number of check sites of a term, and the protocol and its system over the random function
  with checks.
* `SqProto.indist_hashToRF_hashToRFC` — `P.hashToRF k enc` and `P.hashToRFC k enc` have equal
  views.
* `SqProto.guess_rule` — against `P.hashToRFC k enc`, an environment of `t` activations makes a
  check at a point not revealed before it succeed with probability at most `t * c / |R|`, where
  `c` bounds the check sites of the condition and the output of each action.
* `Examples.basicHash_guess` — the reader's tests of BasicHash, with `c = k * m`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.PRPPRF CatCrypt.NonUniform
open scoped ENNReal

/-! ## The random-function world with checks -/

variable {N : NameSig} {F : FunSig N} {A : ActSig}

/-- Queries of the random-function world with checks: reveals and checks of the hash under the
names of symbol `k`. -/
abbrev CQuery (F : FunSig N) (k : N.Sym) := RFCheck.Query (HQuery F k) (SqMsg F)

namespace STm

variable {R V : Type} [Nonempty R]

open Classical in
/-- The value of a term with the hash `h(t, k[i])` asked of the random function with checks,
at the values `ρ` of the variables: a check site `eq g (h(t, k[i]))` asks the check
`((i, t), g)`, every other hash `h(t, k[i])` asks the reveal `(i, t)`. -/
noncomputable def evalC (k : N.Sym) (enc : R → SqMsg F) (ν : NameVal N) (inp : SqMsg F)
    (ρ : V → SqMsg F) : STm N F V → OracleAdv (CQuery F k) (Option R) (SqMsg F)
  | name s i => .ret (.name s (ν s i))
  | cst d => .ret (.dat d)
  | bool b => .ret (.bool b)
  | fn f t => (t.evalC k enc ν inp ρ).bind fun m => .ret (F.fn f m)
  | hash h t u => (t.evalC k enc ν inp ρ).bind fun m => match u.keyIdx k with
    | some i => .query (.inl (i, m)) fun o => .ret (enc (o.getD (Classical.arbitrary R)))
    | none => (u.evalC k enc ν inp ρ).bind fun m' => .ret (F.hash h m m')
  | pair t u => (t.evalC k enc ν inp ρ).bind fun m =>
      (u.evalC k enc ν inp ρ).bind fun m' => .ret (.pair m m')
  | fst t => (t.evalC k enc ν inp ρ).bind fun m => .ret m.fst
  | snd t => (t.evalC k enc ν inp ρ).bind fun m => .ret m.snd
  | ite c t e => (c.evalC k enc ν inp ρ).bind fun b =>
      if b.isTrue then t.evalC k enc ν inp ρ else e.evalC k enc ν inp ρ
  | eq t (hash h t' w) => (t.evalC k enc ν inp ρ).bind fun g => match w.keyIdx k with
    | some i => (t'.evalC k enc ν inp ρ).bind fun m =>
        .query (.inr ((i, m), g)) fun o => .ret (.bool o.isSome)
    | none => (t'.evalC k enc ν inp ρ).bind fun m => (w.evalC k enc ν inp ρ).bind fun m' =>
        .ret (.bool (decide (g = F.hash h m m')))
  | eq t u => (t.evalC k enc ν inp ρ).bind fun g =>
      (u.evalC k enc ν inp ρ).bind fun m' => .ret (.bool (decide (g = m')))
  | input => .ret inp
  | var x => .ret (ρ x)

/-- The number of check sites `eq g (h(t, k[i]))` of a term, counted in every branch. -/
def chkCount (k : N.Sym) : STm N F V → ℕ
  | fn _ t => t.chkCount k
  | hash _ t u => t.chkCount k + u.chkCount k
  | pair t u => t.chkCount k + u.chkCount k
  | fst t => t.chkCount k
  | snd t => t.chkCount k
  | ite c t e => c.chkCount k + t.chkCount k + e.chkCount k
  | eq t (hash _ t' w) =>
    t.chkCount k + t'.chkCount k + w.chkCount k + if (w.keyIdx k).isSome then 1 else 0
  | eq t u => t.chkCount k + u.chkCount k
  | _ => 0

variable [Fintype R]

open Classical in
/-- **The oracle forms agree.** Evaluation with checks projects to the program of the PRF
simulator term: the run of `evalC` against the random function with checks has the output and the
table of the run of the program of `t.prfSim k enc` against the random function. -/
theorem proj_evalC (k : N.Sym) (enc : R → SqMsg F) (ν : NameVal N) (inp : SqMsg F)
    (hist : SqHist F A) (env : List (SqMsg F)) :
    ∀ t : STm N F Empty,
      RFCheck.Proj enc (t.evalC k enc ν inp Empty.elim)
        ((t.prfSim (A := A) k enc).sim ν hist inp env) ∧
      ∀ h t' w, t = hash h t' w →
        RFCheck.Proj enc (t'.evalC k enc ν inp Empty.elim)
          ((t'.prfSim (A := A) k enc).sim ν hist inp env) ∧
        RFCheck.Proj enc (w.evalC k enc ν inp Empty.elim)
          ((w.prfSim (A := A) k enc).sim ν hist inp env) := by
  intro t
  induction t with
  | name s i => exact ⟨RFCheck.Proj.ret enc _, fun _ _ _ e => by cases e⟩
  | cst d => exact ⟨RFCheck.Proj.ret enc _, fun _ _ _ e => by cases e⟩
  | bool b => exact ⟨RFCheck.Proj.ret enc _, fun _ _ _ e => by cases e⟩
  | input => exact ⟨RFCheck.Proj.ret enc _, fun _ _ _ e => by cases e⟩
  | var x => exact x.elim
  | fn f t ih =>
    exact ⟨RFCheck.Proj.bind enc ih.1 fun _ => RFCheck.Proj.ret enc _, fun _ _ _ e => by cases e⟩
  | fst t ih =>
    exact ⟨RFCheck.Proj.bind enc ih.1 fun _ => RFCheck.Proj.ret enc _, fun _ _ _ e => by cases e⟩
  | snd t ih =>
    exact ⟨RFCheck.Proj.bind enc ih.1 fun _ => RFCheck.Proj.ret enc _, fun _ _ _ e => by cases e⟩
  | pair t u iht ihu =>
    exact ⟨RFCheck.Proj.bind enc iht.1 fun _ => RFCheck.Proj.bind enc ihu.1 fun _ =>
      RFCheck.Proj.ret enc _, fun _ _ _ e => by cases e⟩
  | ite c t e ihc iht ihe =>
    refine ⟨RFCheck.Proj.bind enc ihc.1 fun b => ?_, fun _ _ _ e => by cases e⟩
    split_ifs
    exacts [iht.1, ihe.1]
  | hash h t u iht ihu =>
    refine ⟨?_, fun h' t' w e => by cases e; exact ⟨iht.1, ihu.1⟩⟩
    rcases hu : u.keyIdx k with _ | i
    · simp only [evalC, prfSim, hu, DTm.sim]
      exact RFCheck.Proj.bind enc iht.1 fun _ =>
        RFCheck.Proj.bind enc ihu.1 fun _ => RFCheck.Proj.ret enc _
    · simp only [evalC, prfSim, hu, DTm.sim_call_prfIface]
      exact RFCheck.Proj.bind enc iht.1 fun m => RFCheck.Proj.reveal enc (i, m) enc
  | eq t u iht ihu =>
    refine ⟨?_, fun _ _ _ e => by cases e⟩
    cases u with
    | hash h t' w =>
      obtain ⟨ht', hw⟩ := ihu.2 h t' w rfl
      rcases hwk : w.keyIdx k with _ | i
      · simp only [evalC, prfSim, hwk, DTm.sim]
        refine RFCheck.Proj.bind enc iht.1 fun g => ?_
        rw [OracleAdv.bind_assoc]
        refine RFCheck.Proj.bind enc ht' fun m => ?_
        rw [OracleAdv.bind_assoc]
        exact RFCheck.Proj.bind enc hw fun _ => RFCheck.Proj.ret enc _
      · simp only [evalC, prfSim, hwk]
        rw [DTm.sim]
        refine RFCheck.Proj.bind enc iht.1 fun g => ?_
        rw [DTm.sim_call_prfIface, OracleAdv.bind_assoc]
        refine RFCheck.Proj.bind enc ht' fun m => ?_
        exact RFCheck.Proj.check enc (i, m) g Msg.bool
    | _ =>
      simp only [evalC, prfSim, DTm.sim]
      exact RFCheck.Proj.bind enc iht.1 fun _ => RFCheck.Proj.bind enc ihu.1 fun _ =>
        RFCheck.Proj.ret enc _

omit [Fintype R] in
/-- **Checks of an evaluation.** The evaluation of a term, at any values `ρ` of its variables,
asks at most `chkCount` checks. -/
theorem isQueryBoundBy_evalC (k : N.Sym) (enc : R → SqMsg F) (ν : NameVal N) (inp : SqMsg F)
    (ρ : V → SqMsg F) :
    ∀ t : STm N F V, (t.evalC k enc ν inp ρ).IsQueryBoundBy RFCheck.cost (t.chkCount k) ∧
      ∀ h t' w, t = hash h t' w →
        (t'.evalC k enc ν inp ρ).IsQueryBoundBy RFCheck.cost (t'.chkCount k) ∧
        (w.evalC k enc ν inp ρ).IsQueryBoundBy RFCheck.cost (w.chkCount k) := by
  have hb : ∀ {α β : Type} {A : OracleAdv (CQuery F k) (Option R) α}
      {f : α → OracleAdv (CQuery F k) (Option R) β} {a b n : ℕ},
      A.IsQueryBoundBy RFCheck.cost a → (∀ x, (f x).IsQueryBoundBy RFCheck.cost b) →
        a + b ≤ n → (A.bind f).IsQueryBoundBy RFCheck.cost n :=
    fun hA hf h => (OracleAdv.isQueryBoundBy_bind hA hf).mono h
  intro t
  induction t with
  | name s i => exact ⟨trivial, fun _ _ _ e => by cases e⟩
  | cst d => exact ⟨trivial, fun _ _ _ e => by cases e⟩
  | bool b => exact ⟨trivial, fun _ _ _ e => by cases e⟩
  | input => exact ⟨trivial, fun _ _ _ e => by cases e⟩
  | var x => exact ⟨trivial, fun _ _ _ e => by cases e⟩
  | fn f t ih => exact ⟨hb ih.1 (b := 0) (fun _ => trivial) (by simp [chkCount]),
      fun _ _ _ e => by cases e⟩
  | fst t ih => exact ⟨hb ih.1 (b := 0) (fun _ => trivial) (by simp [chkCount]),
      fun _ _ _ e => by cases e⟩
  | snd t ih => exact ⟨hb ih.1 (b := 0) (fun _ => trivial) (by simp [chkCount]),
      fun _ _ _ e => by cases e⟩
  | pair t u iht ihu =>
    exact ⟨hb iht.1 (fun _ => hb ihu.1 (b := 0) (fun _ => trivial) le_rfl)
      (by simp [chkCount]), fun _ _ _ e => by cases e⟩
  | ite c t e ihc iht ihe =>
    refine ⟨hb ihc.1 (b := t.chkCount k + e.chkCount k) (fun b => ?_)
      (by simp [chkCount, Nat.add_assoc]), fun _ _ _ e => by cases e⟩
    split_ifs
    · exact iht.1.mono (Nat.le_add_right _ _)
    · exact ihe.1.mono (Nat.le_add_left _ _)
  | hash h t u iht ihu =>
    refine ⟨?_, fun h' t' w e => by cases e; exact ⟨iht.1, ihu.1⟩⟩
    simp only [evalC, chkCount]
    refine hb iht.1 (b := u.chkCount k) (fun m => ?_) le_rfl
    rcases hu : u.keyIdx k with _ | i
    · exact hb ihu.1 (b := 0) (fun _ => trivial) le_rfl
    · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  | eq t u iht ihu =>
    refine ⟨?_, fun _ _ _ e => by cases e⟩
    cases u with
    | hash h t' w =>
      obtain ⟨ht', hw⟩ := ihu.2 h t' w rfl
      simp only [evalC, chkCount]
      rcases hwk : w.keyIdx k with _ | i
      · exact hb iht.1 (fun _ => hb ht' (fun _ => hb hw (b := 0) (fun _ => trivial) le_rfl)
          le_rfl) (by simp [Nat.add_assoc])
      · exact hb iht.1 (fun _ => hb ht' (b := 1) (fun _ => ⟨le_rfl, fun _ => trivial⟩) le_rfl)
          (by simp; omega)
    | _ =>
      simp only [evalC, chkCount]
      exact hb iht.1 (fun _ => hb ihu.1 (b := 0) (fun _ => trivial) le_rfl) le_rfl

end STm

namespace SqProto

variable {R : Type} [Nonempty R]

open Classical in
/-- One activation over the random function with checks: the program `SimProto.prog` of the PRF
simulator with `STm.evalC` for the programs of its terms. -/
noncomputable def stepC (P : SqProto N F A) (k : N.Sym) (enc : R → SqMsg F) (ν : NameVal N)
    (h : SqHist F A) (e : SqEv F A) : OracleAdv (CQuery F k) (Option R) (SqHist F A × SqOut F) :=
  if P.Enabled h e.act e.ix then
    ((P.cond e.act e.ix).evalC k enc ν e.inp Empty.elim).bind fun c =>
      if histExec h && c.isTrue then
        ((P.out e.act e.ix).evalC k enc ν e.inp Empty.elim).bind fun o =>
          .ret (⟨e.act, e.ix, e.inp, true, o⟩ :: h, (true, o))
      else .ret (⟨e.act, e.ix, e.inp, false, .empty⟩ :: h, (false, .empty))
  else .ret (h, (false, .empty))

/-- **The protocol over the random function with checks.** Its state is the valuation of the
names, drawn at the first activation, and the history; each activation runs `stepC`. -/
noncomputable def toOProtC (P : SqProto N F A) (k : N.Sym) (enc : R → SqMsg F) :
    OProt (Option (NameVal N) × SqHist F A) (SqEv F A) (SqOut F) (CQuery F k) (Option R) where
  init := (none, [])
  step t e := match t with
    | (some ν, h) => (P.stepC k enc ν h e).bind fun p => .ret ((some ν, p.1), p.2)
    | (none, h) => .rand (PMF.uniformFintype (NameVal N)) fun ν =>
        (P.stepC k enc ν h e).bind fun p => .ret ((some ν, p.1), p.2)

variable [Fintype R]

open Classical in
/-- **The random-function world with checks.** The system of `P` with every hash `h₀(_, k[i])`
answered by the random function with checks from the initial state: the random-function world
`P.hashToRF k enc` of `prf_rule` with the record of the revealed points and the guesses
(`indist_hashToRF_hashToRFC`). -/
noncomputable def hashToRFC (P : SqProto N F A) (k : N.Sym) (enc : R → SqMsg F) :
    Sys ((Option (NameVal N) × SqHist F A) × RFCheck.State (HQuery F k) R (SqMsg F))
      (SqEv F A) (SqOut F) :=
  (P.toOProtC k enc).plug (RFCheck.oracle enc) RFCheck.State.init

open Classical in
/-- The program of an activation with checks projects to that with the hash as an oracle. -/
theorem proj_step (P : SqProto N F A) (k : N.Sym) (enc : R → SqMsg F)
    (t : Option (NameVal N) × SqHist F A) (e : SqEv F A) :
    RFCheck.Proj enc ((P.toOProtC k enc).step t e) ((P.toOProt k enc).step t e) := by
  have hs : ∀ ν h, RFCheck.Proj enc (P.stepC k enc ν h e) ((P.prfSim k enc).prog ν h e) := by
    intro ν h
    have hen : (P.prfSim k enc).Enabled h e.act e.ix ↔ P.Enabled h e.act e.ix :=
      SimProto.enabled_iff rfl h _ _
    unfold stepC SimProto.prog
    by_cases he : P.Enabled h e.act e.ix
    · simp only [he, hen.2 he, ite_true]
      refine RFCheck.Proj.bind enc (STm.proj_evalC k enc ν e.inp h [] _).1 fun c => ?_
      split_ifs
      · exact RFCheck.Proj.bind enc (STm.proj_evalC k enc ν e.inp h [] _).1 fun _ =>
          RFCheck.Proj.ret enc _
      · exact RFCheck.Proj.ret enc _
    · simp only [he, mt hen.1 he, ite_false]
      exact RFCheck.Proj.ret enc _
  rcases t with ⟨_ | ν, h⟩
  · exact RFCheck.Proj.rand enc _ fun ν => RFCheck.Proj.bind enc (hs ν h) fun _ =>
      RFCheck.Proj.ret enc _
  · exact RFCheck.Proj.bind enc (hs ν h) fun _ => RFCheck.Proj.ret enc _

omit [Fintype R] in
/-- An activation with checks asks at most the check sites of its condition and output. -/
theorem isQueryBoundBy_step (P : SqProto N F A) (k : N.Sym) (enc : R → SqMsg F) (c : ℕ)
    (hc : ∀ a i, (P.cond a i).chkCount k + (P.out a i).chkCount k ≤ c)
    (t : Option (NameVal N) × SqHist F A) (e : SqEv F A) :
    ((P.toOProtC k enc).step t e).IsQueryBoundBy RFCheck.cost c := by
  have hs : ∀ ν h, (P.stepC k enc ν h e).IsQueryBoundBy RFCheck.cost c := by
    intro ν h
    unfold stepC
    split_ifs
    · refine isQueryBoundBy_bind_le (STm.isQueryBoundBy_evalC k enc ν e.inp Empty.elim _).1
        (b := (P.out e.act e.ix).chkCount k) (fun x => ?_) (hc e.act e.ix)
      split_ifs
      · exact isQueryBoundBy_bind_le (STm.isQueryBoundBy_evalC k enc ν e.inp Empty.elim _).1
          (b := 0) (fun _ => trivial) le_rfl
      · trivial
    · trivial
  rcases t with ⟨_ | ν, h⟩
  · exact fun ν => isQueryBoundBy_bind_le (hs ν h) (b := 0) (fun _ => trivial) le_rfl
  · exact isQueryBoundBy_bind_le (hs ν h) (b := 0) (fun _ => trivial) le_rfl

open Classical in
/-- **The world with checks is the random-function world.** The system `P.hashToRF k enc` of
`prf_rule` and the system with checks `P.hashToRFC k enc` have equal views. -/
theorem indist_hashToRF_hashToRFC (P : SqProto N F A) (k : N.Sym) (enc : R → SqMsg F) :
    Indist (P.hashToRF k enc) (P.hashToRFC k enc) fun _ _ => 0 := by
  have h1 : Indist (P.hashToRF k enc) ((P.toOProt k enc).plug rfOracle []) fun _ _ => 0 := by
    refine realizes_zero_of_stepMap _ _ (fun st => st.2) rfl fun st e => ?_
    rcases st with ⟨_ | u, x⟩
    · simp [hashToRF, OProt.sys, KeyedSys.lazy, KeyedSys.lazyStep, OProt.keyed, SPComp.map,
        SPComp.bind_assoc, SPComp.pure_bind, sampleFrom_ofPMF_pure, SPComp.bind_pure]
    · simp [hashToRF, OProt.sys, KeyedSys.lazy, KeyedSys.lazyStep, OProt.keyed, SPComp.map,
        SPComp.bind_assoc, SPComp.pure_bind, SPComp.bind_pure]
  have h2 : Indist (P.hashToRFC k enc) ((P.toOProt k enc).plug rfOracle []) fun _ _ => 0 := by
    refine realizes_zero_of_stepMap _ _ (fun st => (st.1, st.2.tab)) rfl fun st e => ?_
    rcases st with ⟨t, cs⟩
    simp only [hashToRFC, OProt.plug_step, OProt.plugStep]
    rw [← proj_step P k enc t e cs, ← PMF.bind_pure_comp, sampleFrom_ofPMF_bind]
    simp only [Function.comp_apply, sampleFrom_ofPMF_pure, SPComp.map, SPComp.bind_assoc,
      SPComp.pure_bind]
  have h := h1.trans fun ζ => (h2 ζ).symm
  intro ζ
  exact DistC.mono (h ζ) fun Z => by simp

open Classical in
/-- **The guessing rule.** In the random-function world with checks, an environment of `t`
activations makes some check succeed at a point that no reveal has asked before it with
probability at most `t * c / |R|`, where `c` bounds the number of check sites
`eq g (h₀(u, k[i]))` of the condition and the output of each action, for an injective
encoding `enc`. Repeated checks at one point each count once in `t * c`. -/
theorem guess_rule (P : SqProto N F A) (k : N.Sym) (enc : R → SqMsg F)
    (henc : Function.Injective enc) (c : ℕ)
    (hc : ∀ a i, (P.cond a i).chkCount k + (P.out a i).chkCount k ≤ c) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    prBad (P.hashToRFC k enc) (fun st => RFCheck.bad enc st.2) Z ≤
      ((Z.input.rounds * c : ℕ) : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ :=
  (prBad_plug_le _ _ _ _ rfl (fun _ _ _ hx h => RFCheck.bad_of_mem_support_oracle enc hx h)
    Z).trans (RFCheck.run_bad_le enc henc _ _
      (OProt.isQueryBoundBy_reduce _ _ _ _ (P.isQueryBoundBy_step k enc c hc) _ _ _ _))

end SqProto

/-- The check sites of a finite disjunction are those of its terms. -/
theorem STm.chkCount_anyOf {V α : Type} (k : N.Sym) (L : List α) (c : α → STm N F V) :
    (STm.anyOf L c).chkCount k = (L.map fun a => (c a).chkCount k).sum := by
  induction L with
  | nil => simp [STm.anyOf, STm.chkCount]
  | cons a L ih =>
    simp only [STm.anyOf, List.foldr_cons] at ih ⊢
    simp [STm.chkCount, ih]

/-! ## BasicHash -/

namespace Examples

variable {k m : ℕ} {V R : Type} [Fintype V] [Nonempty V]

/-- The reader's test of BasicHash is one check site. -/
theorem chkCount_bhCheck (H : V → Msg (bhNames k m V) R → R) (i : Fin k) :
    (bhCheck (F := bhFun k m V R H) () i).chkCount BHSym.key = 1 := by
  simp [bhCheck, STm.chkCount, STm.keyIdx]

/-- Each action of BasicHash has at most `k * m` check sites: the reader tests the input
against every pair `(i, j)`, and the tag has none. -/
theorem basicHash_chkCount (H : V → Msg (bhNames k m V) R → R) (a : BHAct) (i : bhIx k m a) :
    ((basicHash (bhFun k m V R H) ()).cond a i).chkCount BHSym.key +
      ((basicHash (bhFun k m V R H) ()).out a i).chkCount BHSym.key ≤ k * m := by
  cases a <;> simp [STm.chkCount, bhExists, STm.chkCount_anyOf, chkCount_bhCheck,
    List.length_product]

variable [Fintype R] [Nonempty R]

open Classical in
/-- **Guessing the reader's test of BasicHash.** In the random-function world of BasicHash with
checks, an environment of `t` activations passes a reader's test `snd(x) = h(fst(x), key[i])`
at a point `(i, fst(x))` that no tag has revealed with probability at most `t * k * m / |R|`. -/
theorem basicHash_guess (H : V → Msg (bhNames k m V) R → R) {ζ : Type}
    (Z : Env (Strat ζ (SqEv (bhFun k m V R H) (bhActs k m)) (SqOut (bhFun k m V R H))) ζ) :
    prBad ((basicHash (bhFun k m V R H) ()).hashToRFC BHSym.key Msg.dat)
        (fun st => RFCheck.bad Msg.dat st.2) Z ≤
      ((Z.input.rounds * (k * m) : ℕ) : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ :=
  SqProto.guess_rule _ _ _ (fun _ _ h => Msg.dat.inj h) _ (basicHash_chkCount H) Z

end Examples

end CatCrypt.Crypto.SquirrelLogic
