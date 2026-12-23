/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.Budget
public import CatCryptCore.Squirrel.State.CryptoS

/-!
# The call budget of a simulator with cells

The budget of a simulator for protocols with cells (`SimProtoS.budget`) is the sum over all
action instances of the calls of their condition, output and update terms. An activation runs
only at an instance not in the history and enters it into the history, so the reduction of every
environment asks at most the budget of queries, at any number of rounds
(`SimProtoS.isQueryBound_reduction_budget`), by the potential "calls of the instances not in the
history" (`histPot`).

Against the side of a slot specification whose call bounds are at least the budget, the counter
part and the reachability part of the side's precondition hold at every call of the simulator
(`SimProtoS.deduces_of_projS_budget`); what remains is the user part `SlotSpec.preU` at every
enabled activation. With the raw form of a simulator (`SimProtoS.toRaw`), the `crypto` rule at
raw sides gives the bound of a statement over the interface of the simulator
(`crypto_ruleS_toRaw`).

## Main results

* `SimProtoS.instCalls`, `SimProtoS.budget` — the calls of an instance and of all instances.
* `SimProtoS.isQueryBound_updProg` — the queries of the update programs.
* `SimProtoS.isQueryBound_reduction_budget` — the query bound of the reduction.
* `SimProtoS.budget_toRaw` — the raw form has the budget of the simulator.
* `SimProtoS.isQueryBoundBy_reduction_zero` — the queries of the reduction are calls.
* `SimProtoS.UpdPreP`, `SimProtoS.StepPrePS`, `SimProtoS.stepPreS_lift` — the precondition of
  an activation at a predicate in place of the side's `pre`, and the side's precondition from it
  under a state invariant and a counter.
* `SimProtoS.budgetInvS`, `SimProtoS.deduces_of_projS_pot` — the syntactic criterion with cells
  with the counter part of the precondition discharged by the budget.
* `SimProtoS.deduces_of_projS_budget` — the criterion against the side of a slot specification.
* `crypto_ruleS_toRaw` — the `crypto` rule with cells at raw sides.
* `Examples.twoCell_prf` — the two-cell protocol at the PRF equivalence at the call bound of the
  budget of its simulator.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {N : NameSig} {F : FunSig N}

namespace SimProtoS

variable {I : GameIface N F} {A : ActSig} {C : CellSig}

/-- The calls of the update term of the cell `r` at an action instance, `0` without update. -/
def updCalls (D : SimProtoS I A C) (x : (a : A.Act) × A.Ix a) (r : CRef C) : ℕ :=
  ((D.upd x.1 x.2 r).map DTm.calls).getD 0

/-- The calls of the condition, output and update terms of an action instance. -/
noncomputable def instCalls (D : SimProtoS I A C) (x : (a : A.Act) × A.Ix a) : ℕ :=
  (D.cond x.1 x.2).calls + (D.out x.1 x.2).calls + (C.refs.map (D.updCalls x)).sum

/-- **The budget of a simulator with cells**: the calls of all its action instances. -/
noncomputable def budget (D : SimProtoS I A C) : ℕ := ∑ x, D.instCalls x

/-- The update programs at the cells `rs` ask at most the calls of their update terms. -/
theorem isQueryBound_updProg (D : SimProtoS I A C) (ν : NameVal N) (h : SqHist F A)
    (e : SqEv F A) (env : List (SqMsg F)) :
    ∀ (rs : List (CRef C)) (w' : SqStore F C),
      (D.updProg ν h e env rs w').IsQueryBound ((rs.map (D.updCalls ⟨e.act, e.ix⟩)).sum)
  | [], _ => trivial
  | r :: rs, w' => by
    rw [List.map_cons, List.sum_cons]
    cases hd : D.upd e.act e.ix r with
    | none =>
      rw [show D.updCalls ⟨e.act, e.ix⟩ r = 0 by simp [updCalls, hd], Nat.zero_add]
      simp only [updProg, hd]
      exact isQueryBound_updProg D ν h e env rs w'
    | some d =>
      rw [show D.updCalls ⟨e.act, e.ix⟩ r = d.calls by simp [updCalls, hd]]
      simp only [updProg, hd]
      exact OracleAdv.isQueryBound_bind (DTm.isQueryBound_sim ν h e.inp d env) fun v =>
        isQueryBound_updProg D ν h e env rs (Function.update w' r (some v))

/-- One activation asks queries plus the potential of the new history at most the potential of
the history. -/
theorem isQueryBoundByRet_prog (D : SimProtoS I A C) (ν : NameVal N)
    (t : SqHist F A × SqStore F C) (e : SqEv F A) :
    (D.prog ν t e).IsQueryBoundByRet (fun _ => 1) (fun p => histPot D.instCalls p.1.1)
      (histPot D.instCalls t.1) := by
  unfold prog
  split
  · rename_i hen
    have hx : histPot D.instCalls (⟨e.act, e.ix, e.inp, true, .empty⟩ :: t.1) +
        ((D.cond e.act e.ix).calls + (D.out e.act e.ix).calls +
          (C.refs.map (D.updCalls ⟨e.act, e.ix⟩)).sum) = histPot D.instCalls t.1 :=
      histPot_cons D.instCalls ⟨e.act, e.ix, e.inp, true, .empty⟩ t.1 hen.1
    have hk : ∀ b o, histPot D.instCalls (⟨e.act, e.ix, e.inp, b, o⟩ :: t.1) =
        histPot D.instCalls (⟨e.act, e.ix, e.inp, true, .empty⟩ :: t.1) := fun _ _ => rfl
    refine OracleAdv.isQueryBoundByRet_bind
      (OracleAdv.isQueryBoundBy_of_isQueryBound (fun _ => le_rfl)
        (DTm.isQueryBound_sim ν t.1 e.inp _ _)) (m := (D.cond e.act e.ix).calls) (by omega)
      fun c => ?_
    split
    · refine OracleAdv.isQueryBoundByRet_bind
        (OracleAdv.isQueryBoundBy_of_isQueryBound (fun _ => le_rfl)
          (DTm.isQueryBound_sim ν t.1 e.inp _ _)) (m := (D.out e.act e.ix).calls) (by omega)
        fun o => ?_
      refine OracleAdv.isQueryBoundByRet_bind
        (OracleAdv.isQueryBoundBy_of_isQueryBound (fun _ => le_rfl)
          (D.isQueryBound_updProg ν t.1 e _ C.refs t.2))
        (m := (C.refs.map (D.updCalls ⟨e.act, e.ix⟩)).sum) (by omega) fun w' => ?_
      change histPot D.instCalls (_ :: t.1) ≤ _
      rw [hk]
      omega
    · change histPot D.instCalls (_ :: t.1) ≤ _
      rw [hk]
      omega
  · exact le_rfl

/-- **Queries of the reduction within the budget.** The reduction of every environment against
the simulator with cells asks at most `D.budget` queries, at every number of rounds. -/
theorem isQueryBound_reduction_budget (D : SimProtoS I A C) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    (D.oprot.reduction Z).IsQueryBound D.budget := by
  have hb : ∀ (ν : NameVal N) (t : SqHist F A × SqStore F C) (e : SqEv F A),
      ((D.prog ν t e).bind fun p => OracleAdv.ret ((some ν, p.1), p.2)).IsQueryBoundByRet
        (fun _ => 1)
        (fun p : (Option (NameVal N) × (SqHist F A × SqStore F C)) × SqOut F =>
          histPot D.instCalls p.1.2.1) (histPot D.instCalls t.1) := fun ν t e =>
    OracleAdv.IsQueryBoundByRet.bind_ret (D.isQueryBoundByRet_prog ν t e)
  have h := OProt.isQueryBound_reduce_pot D.oprot Z (fun t => histPot D.instCalls t.2.1) (by
    rintro ⟨_ | ν, t⟩ e
    · exact fun ν => hb ν t e
    · exact hb ν t e)
  have e : histPot D.instCalls D.oprot.init.2.1 = D.budget := histPot_nil _
  rwa [e] at h

/-- The update terms of the raw form have the calls of the update terms. -/
@[simp] theorem updCalls_toRaw (X : SqExt N F) (D : SimProtoS I A C)
    (x : (a : A.Act) × A.Ix a) : (D.toRaw X).updCalls x = D.updCalls x := by
  funext r
  simp only [updCalls, toRaw]
  cases D.upd x.1 x.2 r <;> simp

/-- The raw form of a simulator with cells has its budget. -/
@[simp] theorem budget_toRaw (X : SqExt N F) (D : SimProtoS I A C) :
    (D.toRaw X).budget = D.budget := by
  simp only [budget, instCalls, updCalls_toRaw]
  simp [toRaw]

/-! ### The queries of the reduction are calls -/

open Classical in
/-- The update programs ask only calls. -/
theorem isQueryBoundBy_updProg_zero (D : SimProtoS I A C) (c : I.Q → ℕ)
    (hc : ∀ o ix ms, c (I.query o ix ms) = 0) (ν : NameVal N) (h : SqHist F A) (e : SqEv F A)
    (env : List (SqMsg F)) :
    ∀ (rs : List (CRef C)) (w' : SqStore F C), (D.updProg ν h e env rs w').IsQueryBoundBy c 0
  | [], _ => trivial
  | r :: rs, w' => by
    unfold updProg
    cases D.upd e.act e.ix r with
    | none => exact isQueryBoundBy_updProg_zero D c hc ν h e env rs w'
    | some d =>
      exact DTm.isQueryBoundBy_bind_zero (DTm.isQueryBoundBy_sim_zero c hc ν h e.inp d env)
        fun v => isQueryBoundBy_updProg_zero D c hc ν h e env rs _

/-- The program of one activation asks only calls. -/
theorem isQueryBoundBy_prog_zero (D : SimProtoS I A C) (c : I.Q → ℕ)
    (hc : ∀ o ix ms, c (I.query o ix ms) = 0) (ν : NameVal N) (t : SqHist F A × SqStore F C)
    (e : SqEv F A) : (D.prog ν t e).IsQueryBoundBy c 0 := by
  unfold prog
  split
  · refine DTm.isQueryBoundBy_bind_zero (DTm.isQueryBoundBy_sim_zero c hc ν t.1 e.inp _ _)
      fun x => ?_
    split
    · refine DTm.isQueryBoundBy_bind_zero (DTm.isQueryBoundBy_sim_zero c hc ν t.1 e.inp _ _)
        fun _ => ?_
      exact DTm.isQueryBoundBy_bind_zero (D.isQueryBoundBy_updProg_zero c hc ν t.1 e _ _ _)
        fun _ => trivial
    · trivial
  · trivial

/-- **The queries of the reduction are calls.** A cost that is zero at the query of every call
bounds the reduction of every environment against the simulator with cells by zero. -/
theorem isQueryBoundBy_reduction_zero (D : SimProtoS I A C) (c : I.Q → ℕ)
    (hc : ∀ o ix ms, c (I.query o ix ms) = 0) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    (D.oprot.reduction Z).IsQueryBoundBy c 0 := by
  refine OProt.isQueryBoundBy_reduce_pot D.oprot Z.input Z.dist c (fun _ => 0) ?_ _ _ _ _
  rintro ⟨_ | ν, t⟩ e
  · exact fun ν => OracleAdv.isQueryBoundByRet_bind_ret (D.isQueryBoundBy_prog_zero c hc ν t e)
      le_rfl fun _ => le_rfl
  · exact OracleAdv.isQueryBoundByRet_bind_ret (D.isQueryBoundBy_prog_zero c hc ν t e)
      le_rfl fun _ => le_rfl

/-! ### The criterion with a budget -/

section Pot

variable (S : EquivSide I)

open Classical in
/-- The precondition at the predicate `p` of the update terms of the instance of `e` at the
cells `rs`: every term meets `p` at the state the earlier terms reach. -/
def UpdPreP (D : SimProtoS I A C)
    (p : S.game.Key → S.game.State → (o : I.Orc) → I.Ix o → (Fin (I.arity o) → SqMsg F) → Prop)
    (ν : NameVal N) (h : SqHist F A) (e : SqEv F A) (env : List (SqMsg F)) :
    List (CRef C) → S.game.State → Prop
  | [], _ => True
  | r :: rs, s => match D.upd e.act e.ix r with
    | some d => d.PreP S p ν h e.inp env s ∧ UpdPreP D p ν h e env rs (d.post S ν h e.inp env s)
    | none => UpdPreP D p ν h e env rs s

open Classical in
/-- The update terms raise a counter raised by at most one at each call by at most their
calls. -/
theorem updPost_le (D : SimProtoS I A C) (ν : NameVal N) (h : SqHist F A) (e : SqEv F A)
    (env : List (SqMsg F)) (μ : S.game.State → ℕ)
    (hμ : ∀ s o ix args, μ (S.next (S.lens.get ν) s o ix args) ≤ μ s + 1) :
    ∀ (rs : List (CRef C)) (s : S.game.State),
      μ (D.updPost S ν h e env rs s) ≤ μ s + (rs.map (D.updCalls ⟨e.act, e.ix⟩)).sum
  | [], s => by simp [updPost]
  | r :: rs, s => by
    rw [List.map_cons, List.sum_cons]
    cases hd : D.upd e.act e.ix r with
    | none =>
      have h1 := updPost_le D ν h e env μ hμ rs s
      have h2 : D.updCalls ⟨e.act, e.ix⟩ r = 0 := by simp [updCalls, hd]
      simp only [updPost, hd]
      omega
    | some d =>
      have h0 := DTm.post_le S ν h e.inp μ hμ d env s
      have h1 := updPost_le D ν h e env μ hμ rs (d.post S ν h e.inp env s)
      have h2 : D.updCalls ⟨e.act, e.ix⟩ r = d.calls := by simp [updCalls, hd]
      simp only [updPost, hd]
      omega

open Classical in
/-- The preconditions of the update terms from the predicate `p`, under a state invariant and a
counter bounded by `B`: `DTm.pre_lift` along the update terms. -/
theorem updPre_lift (D : SimProtoS I A C) (ν : NameVal N) (h : SqHist F A) (e : SqEv F A)
    (env : List (SqMsg F))
    (p : S.game.Key → S.game.State → (o : I.Orc) → I.Ix o → (Fin (I.arity o) → SqMsg F) → Prop)
    (Rs : S.game.State → Prop) (μ : S.game.State → ℕ) (B : ℕ)
    (hp : ∀ s o ix args, Rs s → μ s < B → p (S.lens.get ν) s o ix args →
      S.pre (S.lens.get ν) s o ix args)
    (hR : ∀ s o ix args, S.pre (S.lens.get ν) s o ix args → Rs s →
      Rs (S.next (S.lens.get ν) s o ix args))
    (hμ : ∀ s o ix args, μ (S.next (S.lens.get ν) s o ix args) ≤ μ s + 1) :
    ∀ (rs : List (CRef C)) (s : S.game.State), Rs s →
      μ s + (rs.map (D.updCalls ⟨e.act, e.ix⟩)).sum ≤ B → D.UpdPreP S p ν h e env rs s →
      D.UpdPre S ν h e env rs s ∧ Rs (D.updPost S ν h e env rs s)
  | [], s, hRs, _, _ => ⟨trivial, hRs⟩
  | r :: rs, s, hRs, hB, hP => by
    rw [List.map_cons, List.sum_cons] at hB
    cases hd : D.upd e.act e.ix r with
    | none =>
      have h2 : D.updCalls ⟨e.act, e.ix⟩ r = 0 := by simp [updCalls, hd]
      simp only [UpdPreP, hd] at hP
      simp only [UpdPre, updPost, hd]
      exact updPre_lift D ν h e env p Rs μ B hp hR hμ rs s hRs (by omega) hP
    | some d =>
      have h2 : D.updCalls ⟨e.act, e.ix⟩ r = d.calls := by simp [updCalls, hd]
      simp only [UpdPreP, hd] at hP
      simp only [UpdPre, updPost, hd]
      have h0 := DTm.post_le S ν h e.inp μ hμ d env s
      obtain ⟨hpd, hRd⟩ := DTm.pre_lift S ν h e.inp p Rs μ B hp hR hμ d env s hRs (by omega)
        hP.1
      obtain ⟨hpu, hRu⟩ := updPre_lift D ν h e env p Rs μ B hp hR hμ rs _ hRd (by omega) hP.2
      exact ⟨⟨hpd, hpu⟩, hRu⟩

/-- The precondition of one activation at the predicate `p`, at the store `w` from the game
state `s`. -/
def StepPrePS (D : SimProtoS I A C)
    (p : S.game.Key → S.game.State → (o : I.Orc) → I.Ix o → (Fin (I.arity o) → SqMsg F) → Prop)
    (ν : NameVal N) (h : SqHist F A) (w : SqStore F C) (e : SqEv F A) (s : S.game.State) :
    Prop :=
  (D.cond e.act e.ix).PreP S p ν h e.inp (D.env ν w) s ∧
    ((histExec h && ((D.cond e.act e.ix).val S ν h e.inp (D.env ν w)).isTrue) = true →
      (D.out e.act e.ix).PreP S p ν h e.inp (D.env ν w)
          ((D.cond e.act e.ix).post S ν h e.inp (D.env ν w) s) ∧
        D.UpdPreP S p ν h e (D.env ν w) C.refs
          ((D.out e.act e.ix).post S ν h e.inp (D.env ν w)
            ((D.cond e.act e.ix).post S ν h e.inp (D.env ν w) s)))

open Classical in
/-- The update terms meet a predicate that always holds. -/
theorem updPreP_of_forall (D : SimProtoS I A C)
    (p : S.game.Key → S.game.State → (o : I.Orc) → I.Ix o → (Fin (I.arity o) → SqMsg F) → Prop)
    (hp : ∀ k s o ix args, p k s o ix args) (ν : NameVal N) (h : SqHist F A) (e : SqEv F A)
    (env : List (SqMsg F)) :
    ∀ (rs : List (CRef C)) (s : S.game.State), D.UpdPreP S p ν h e env rs s
  | [], _ => trivial
  | r :: rs, s => by
    unfold UpdPreP
    cases D.upd e.act e.ix r with
    | none => exact updPreP_of_forall D p hp ν h e env rs s
    | some d =>
      exact ⟨DTm.preP_of_forall S p hp ν h e.inp d env s,
        updPreP_of_forall D p hp ν h e env rs _⟩

/-- An activation meets a predicate that always holds. -/
theorem stepPrePS_of_forall (D : SimProtoS I A C)
    (p : S.game.Key → S.game.State → (o : I.Orc) → I.Ix o → (Fin (I.arity o) → SqMsg F) → Prop)
    (hp : ∀ k s o ix args, p k s o ix args) (ν : NameVal N) (h : SqHist F A) (w : SqStore F C)
    (e : SqEv F A) (s : S.game.State) : D.StepPrePS S p ν h w e s :=
  ⟨DTm.preP_of_forall S p hp ν h e.inp _ _ _, fun _ =>
    ⟨DTm.preP_of_forall S p hp ν h e.inp _ _ _, D.updPreP_of_forall S p hp ν h e _ _ _⟩⟩

/-- One enabled activation from a game state of the invariant: the side's precondition, the
state invariant after it, and the counter raised by at most the calls of the instance. -/
theorem stepPreS_lift (D : SimProtoS I A C)
    (p : S.game.Key → S.game.State → (o : I.Orc) → I.Ix o → (Fin (I.arity o) → SqMsg F) → Prop)
    (Rs : S.game.State → Prop) (μ : S.game.State → ℕ) (B : ℕ) (ν : NameVal N)
    (hp : ∀ s o ix args, Rs s → μ s < B → p (S.lens.get ν) s o ix args →
      S.pre (S.lens.get ν) s o ix args)
    (hR : ∀ s o ix args, S.pre (S.lens.get ν) s o ix args → Rs s →
      Rs (S.next (S.lens.get ν) s o ix args))
    (hμ : ∀ s o ix args, μ (S.next (S.lens.get ν) s o ix args) ≤ μ s + 1)
    (h : SqHist F A) (w : SqStore F C) (e : SqEv F A) (s : S.game.State) (hRs : Rs s)
    (hB : μ s + D.instCalls ⟨e.act, e.ix⟩ ≤ B) (hP : D.StepPrePS S p ν h w e s) :
    D.StepPreS S ν h w e s ∧ Rs (D.stepPostS S ν h w e s) ∧
      μ (D.stepPostS S ν h w e s) ≤ μ s + D.instCalls ⟨e.act, e.ix⟩ := by
  have hc : D.instCalls ⟨e.act, e.ix⟩ = (D.cond e.act e.ix).calls + (D.out e.act e.ix).calls +
      (C.refs.map (D.updCalls ⟨e.act, e.ix⟩)).sum := rfl
  have hμc := DTm.post_le S ν h e.inp μ hμ (D.cond e.act e.ix) (D.env ν w) s
  obtain ⟨hpc, hRc⟩ := DTm.pre_lift S ν h e.inp p Rs μ B hp hR hμ (D.cond e.act e.ix)
    (D.env ν w) s hRs (by omega) hP.1
  by_cases hx : (histExec h && ((D.cond e.act e.ix).val S ν h e.inp (D.env ν w)).isTrue) = true
  · have hμo := DTm.post_le S ν h e.inp μ hμ (D.out e.act e.ix) (D.env ν w)
      ((D.cond e.act e.ix).post S ν h e.inp (D.env ν w) s)
    obtain ⟨hpo, hRo⟩ := DTm.pre_lift S ν h e.inp p Rs μ B hp hR hμ (D.out e.act e.ix)
      (D.env ν w) _ hRc (by omega) (hP.2 hx).1
    have hμu := D.updPost_le S ν h e (D.env ν w) μ hμ C.refs
      ((D.out e.act e.ix).post S ν h e.inp (D.env ν w)
        ((D.cond e.act e.ix).post S ν h e.inp (D.env ν w) s))
    obtain ⟨hpu, hRu⟩ := D.updPre_lift S ν h e (D.env ν w) p Rs μ B hp hR hμ C.refs _ hRo
      (by omega) (hP.2 hx).2
    refine ⟨⟨hpc, fun _ => ⟨hpo, hpu⟩⟩, ?_, ?_⟩
    · simpa only [stepPostS, hx, ↓reduceIte] using hRu
    · simp only [stepPostS, hx, ↓reduceIte]
      omega
  · refine ⟨⟨hpc, fun h' => absurd h' hx⟩, ?_, ?_⟩
    · simpa only [stepPostS, hx, Bool.false_eq_true, ↓reduceIte] using hRc
    · simp only [stepPostS, hx, Bool.false_eq_true, ↓reduceIte]
      omega

/-- The invariant of the budget criterion with cells: the invariant `Inv` of histories, the
counter of the replayed state plus the potential of the history at most `B`, and the state
invariant `Rs` at the replayed state. -/
def budgetInvS (D : SimProtoS I A C) (P : SqProtoS N F A C)
    (Rs : NameVal N → S.game.State → Prop) (μ : S.game.State → ℕ) (B : ℕ)
    (Inv : NameVal N → SqHist F A → Prop) (ν : NameVal N) (h : SqHist F A) : Prop :=
  Inv ν h ∧ μ (D.replayS S ν (P.storeOf ν) h) + histPot D.instCalls h ≤ B ∧
    Rs ν (D.replayS S ν (P.storeOf ν) h)

/-- **The syntactic criterion with cells and a budget.** Against a side `S` with a state
invariant `Rs` and a counter `μ` raised by at most one at each call, a simulator with cells
deduces `P` under the hypotheses of `deduces_of_projS_replay_inv` when the initial counter plus
the budget is at most `B`, the predicate `p` implies the side's precondition at the states of
`Rs` with counter below `B`, and under the invariant `Inv` every enabled activation meets `p`
from the replayed state. The invariant of the deduction is `budgetInvS`. -/
theorem deduces_of_projS_pot (D : SimProtoS I A C) (P : SqProtoS N F A C)
    (hT : DTm.TmplInputFree S)
    (hfree : ∀ a i, (D.cond a i).PrevFree ∧ (D.out a i).PrevFree ∧
      ∀ r d, D.upd a i r = some d → d.PrevFree)
    (hinit : D.init = P.init)
    (hc : ∀ a i, (D.cond a i).proj S (C.refs.map STm.var) = P.cond a i)
    (ho : ∀ a i, (D.out a i).proj S (C.refs.map STm.var) = P.out a i)
    (hu : ∀ a i r, (D.upd a i r).map (fun d => d.proj S (C.refs.map STm.var)) = P.upd a i r)
    (hdep : D.dep = P.dep)
    (hnames : ∀ a i, (D.cond a i).SimNames S ∧ (D.out a i).SimNames S ∧
      ∀ r d, D.upd a i r = some d → d.SimNames S)
    (hinitN : ∀ r s j, (P.init r).occurs s j = true → S.lens.owns s j = false)
    (p : S.game.Key → S.game.State → (o : I.Orc) → I.Ix o → (Fin (I.arity o) → SqMsg F) → Prop)
    (Rs : NameVal N → S.game.State → Prop) (μ : S.game.State → ℕ) (B : ℕ)
    (hp : ∀ ν s o ix args, Rs ν s → μ s < B → p (S.lens.get ν) s o ix args →
      S.pre (S.lens.get ν) s o ix args)
    (hR : ∀ ν s o ix args, S.pre (S.lens.get ν) s o ix args → Rs ν s →
      Rs ν (S.next (S.lens.get ν) s o ix args))
    (hμ : ∀ ν s o ix args, μ (S.next (S.lens.get ν) s o ix args) ≤ μ s + 1)
    (hR0 : ∀ ν, Rs ν S.game.init) (hμ0 : μ S.game.init + D.budget ≤ B)
    (Inv : NameVal N → SqHist F A → Prop) (hInv : ∀ ν, Inv ν [])
    (hpres : ∀ ν h e, Inv ν h → Inv ν (P.stepKS ν (h, P.storeOf ν h) e).1.1)
    (hpre : ∀ ν h e, Inv ν h → P.Enabled h e.act e.ix →
      D.StepPrePS S p ν h (P.storeOf ν h) e (D.replayS S ν (P.storeOf ν) h)) :
    D.DeducesS S P (fun ν t => t.2 = P.storeOf ν t.1 ∧ D.budgetInvS S P Rs μ B Inv ν t.1)
      fun ν t => D.replayS S ν (P.storeOf ν) t.1 := by
  have hstep : ∀ ν h e, D.budgetInvS S P Rs μ B Inv ν h → P.Enabled h e.act e.ix →
      D.StepPreS S ν h (P.storeOf ν h) e (D.replayS S ν (P.storeOf ν) h) ∧
        Rs ν (D.stepPostS S ν h (P.storeOf ν h) e (D.replayS S ν (P.storeOf ν) h)) ∧
        μ (D.stepPostS S ν h (P.storeOf ν h) e (D.replayS S ν (P.storeOf ν) h)) ≤
          μ (D.replayS S ν (P.storeOf ν) h) + D.instCalls ⟨e.act, e.ix⟩ := by
    intro ν h e hI hen
    have hle := le_histPot D.instCalls h ⟨e.act, e.ix⟩ hen.1
    exact D.stepPreS_lift S p (Rs ν) μ B ν (hp ν) (hR ν) (hμ ν) h _ e _ hI.2.2
      (by have := hI.2.1; omega) (hpre ν h e hI.1 hen)
  refine D.deduces_of_projS_replay_inv S P hT hfree hinit hc ho hu hdep hnames hinitN _ ?_ ?_
    fun ν h e hI hen => (hstep ν h e hI hen).1
  · intro ν
    refine ⟨hInv ν, ?_, hR0 ν⟩
    change μ S.game.init + histPot D.instCalls [] ≤ B
    rw [histPot_nil]
    exact hμ0
  · intro ν h e hI
    by_cases hen : P.Enabled h e.act e.ix
    · obtain ⟨-, hRs, hμs⟩ := hstep ν h e hI hen
      have hst : (P.stepKS ν (h, P.storeOf ν h) e).1.1 =
          ⟨e.act, e.ix, e.inp, histExec h && P.condVal ν (P.storeOf ν h) e.act e.ix e.inp,
            if histExec h && P.condVal ν (P.storeOf ν h) e.act e.ix e.inp then
              P.outVal ν (P.storeOf ν h) e.act e.ix e.inp else .empty⟩ :: h := by
        simp only [SqProtoS.stepKS, hen, ↓reduceIte]
      have hx := histPot_cons D.instCalls
        ⟨e.act, e.ix, e.inp, histExec h && P.condVal ν (P.storeOf ν h) e.act e.ix e.inp,
          if histExec h && P.condVal ν (P.storeOf ν h) e.act e.ix e.inp then
            P.outVal ν (P.storeOf ν h) e.act e.ix e.inp else .empty⟩ h hen.1
      have hI1 := hpres ν h e hI.1
      have hB := hI.2.1
      rw [hst] at hI1 ⊢
      refine ⟨hI1, ?_, hRs⟩
      change μ (D.stepPostS S ν h (P.storeOf ν h) e (D.replayS S ν (P.storeOf ν) h)) +
        histPot D.instCalls (_ :: h) ≤ B
      change _ + D.instCalls ⟨e.act, e.ix⟩ = _ at hx
      omega
    · have hst : (P.stepKS ν (h, P.storeOf ν h) e).1.1 = h := by
        simp only [SqProtoS.stepKS, hen, ↓reduceIte]
      refine ⟨hpres ν h e hI.1, ?_⟩
      rw [hst]
      exact hI.2

end Pot

section Tmpl

open CatCrypt.GameLang CatCrypt.Crypto.CryptoVerifLogic

variable {X : SqExt N F} {Orc : Type} {arity : Orc → ℕ} {Ix : Orc → Type}
  [DecidableEq Orc] [∀ o, DecidableEq (Ix o)]

/-- **The syntactic criterion with cells against the side of a slot specification.** If the
call bound of every oracle is at least the budget of the simulator, the counter and
reachability parts of the side's precondition hold at every call; what remains is the user part
`SlotSpec.preU` at every enabled activation under the invariant `Inv`, from the replayed state.
The invariant of the deduction is `budgetInvS` at the reachability facts and the counters of
the side. -/
theorem deduces_of_projS_budget (T : SlotSpec X Orc arity Ix) (ρ : ParamVal)
    (nq : ((o : Orc) × Ix o) → ParamId) (hρ : ∀ op, T.q op.1 ≤ ρ (nq op))
    (D : SimProtoS (GameIface.raw X Orc arity Ix) A C) (P : SqProtoS N F A C)
    (Inv : NameVal N → SqHist F A → Prop) (hq : ∀ o, D.budget ≤ T.q o)
    (hT : DTm.TmplInputFree (EquivSide.ofTmpl T ρ nq hρ))
    (hfree : ∀ a i, (D.cond a i).PrevFree ∧ (D.out a i).PrevFree ∧
      ∀ r d, D.upd a i r = some d → d.PrevFree)
    (hinit : D.init = P.init)
    (hc : ∀ a i, (D.cond a i).proj (EquivSide.ofTmpl T ρ nq hρ) (C.refs.map STm.var) =
      P.cond a i)
    (ho : ∀ a i, (D.out a i).proj (EquivSide.ofTmpl T ρ nq hρ) (C.refs.map STm.var) =
      P.out a i)
    (hu : ∀ a i r, (D.upd a i r).map
      (fun d => d.proj (EquivSide.ofTmpl T ρ nq hρ) (C.refs.map STm.var)) = P.upd a i r)
    (hdep : D.dep = P.dep)
    (hnames : ∀ a i, (D.cond a i).SimNames (EquivSide.ofTmpl T ρ nq hρ) ∧
      (D.out a i).SimNames (EquivSide.ofTmpl T ρ nq hρ) ∧
      ∀ r d, D.upd a i r = some d → d.SimNames (EquivSide.ofTmpl T ρ nq hρ))
    (hinitN : ∀ r s j, (P.init r).occurs s j = true →
      (EquivSide.ofTmpl T ρ nq hρ).lens.owns s j = false)
    (hInv : ∀ ν, Inv ν []) (hpres : ∀ ν h e, Inv ν h → Inv ν (P.stepKS ν (h, P.storeOf ν h) e).1.1)
    (hpre : ∀ ν h e, Inv ν h → P.Enabled h e.act e.ix →
      D.StepPrePS (EquivSide.ofTmpl T ρ nq hρ) (T.preU ρ nq) ν h (P.storeOf ν h) e
        (D.replayS (EquivSide.ofTmpl T ρ nq hρ) ν (P.storeOf ν) h)) :
    D.DeducesS (EquivSide.ofTmpl T ρ nq hρ) P
      (fun ν t => t.2 = P.storeOf ν t.1 ∧
        D.budgetInvS (EquivSide.ofTmpl T ρ nq hρ) P (fun ν => T.Reach ρ nq (T.lens.get ν))
          (T.cntSum ρ nq) D.budget Inv ν t.1)
      fun ν t => D.replayS (EquivSide.ofTmpl T ρ nq hρ) ν (P.storeOf ν) t.1 :=
  D.deduces_of_projS_pot _ P hT hfree hinit hc ho hu hdep hnames hinitN (T.preU ρ nq)
    (fun ν => T.Reach ρ nq (T.lens.get ν)) (T.cntSum ρ nq) D.budget
    (fun _ s o ix args hRs hlt hU => T.pre_of_preU ρ nq _ s o ix args hRs
      ((T.cnt_le_cntSum ρ nq s ⟨o, ix⟩).trans_lt (hlt.trans_le (hq o))) hU)
    (fun _ s o ix args hpre hRs => T.reach_next ρ nq _ s o ix args hpre hRs)
    (fun _ s o ix args => T.cntSum_next_le ρ nq _ s o ix args)
    (fun _ => T.reach_init ρ nq _)
    ((congrArg (· + D.budget) (T.cntSum_init ρ nq)).trans_le (by simp)) Inv hInv hpres hpre

end Tmpl

end SimProtoS

open SimProtoS in
/-- **The `crypto` rule for protocols with cells at raw sides, with the bound of a statement
over `I`.** Let `L` and `R` be sides over the raw form of `I`, against which the raw form of `D`
deduces `P` and `Q`. If the advantage between `L` and `R` of every adversary within the budget of
`D` is `bound` at the adversary with its raw queries decoded, then `P` and `Q` are equivalent
with bound at `Z` the bound at the reduction of `Z` against `D`. -/
theorem crypto_ruleS_toRaw {A : ActSig} {C : CellSig} {I : GameIface N F} (X : SqExt N F)
    (L R : EquivSide (I.toRaw X)) (P Q : SqProtoS N F A C) (D : SimProtoS I A C)
    {InvL InvR : NameVal N → SqHist F A × SqStore F C → Prop}
    {σL : NameVal N → SqHist F A × SqStore F C → L.game.State}
    {σR : NameVal N → SqHist F A × SqStore F C → R.game.State}
    (hL : (D.toRaw X).DeducesS L P InvL σL) (hR : (D.toRaw X).DeducesS R Q InvR σR)
    (bound : OracleAdv I.Q I.A Bool → ℝ≥0∞)
    (hadv : ∀ B : OracleAdv (I.toRaw X).Q (I.toRaw X).A Bool, B.IsQueryBound D.budget →
      KeyedGame.advantage L.game R.game B = bound (B.subst (I.rawImpl X))) :
    Indist P.sysS Q.sysS fun _ Z => bound (D.oprot.reduction Z) := by
  have h := crypto_ruleS ⟨I.toRaw X, L, R⟩ P Q (D.toRaw X) hL hR
  have e : (fun (ζ : Type) (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) =>
      GameEquiv.adv ⟨I.toRaw X, L, R⟩ ((D.toRaw X).oprot.reduction Z)) =
      fun _ Z => bound (D.oprot.reduction Z) := by
    funext ζ Z
    rw [SimProtoS.reduction_toRaw X D Z]
    refine hadv _ ?_
    simpa using (D.toRaw X).isQueryBound_reduction_budget Z
  exact e ▸ h

/-! ## Example: two cells at the PRF equivalence -/

namespace Examples

open CatCrypt.Crypto.PRPPRF

variable {A : ActSig}

/-- The simulator of `twoCell` for the PRF equivalence, over its raw interface: the hash is the
call of the oracle at the offset `i₀`, and the cells are slots. -/
noncomputable def twoCellSim [DecidableEq (SqMsg F)] {R : Type} [Fintype R] [Nonempty R]
    (k : N.Sym) (enc : R → SqMsg F) (i₀ : N.Idx k) :
    SimProtoS (prfRawIface k enc) A twoCells where
  init _ := .bool false
  cond _ _ := .bool true
  out _ _ := SimProtoS.cell twoCells ⟨1, ()⟩
  upd _ _ r := if r.1 = 0 then some (.call () i₀ fun _ => .input)
    else some (SimProtoS.cell twoCells ⟨0, ()⟩)
  dep _ _ _ _ := false

open Classical in
/-- **`crypto` with cells at the PRF equivalence.** The two-cell protocol realizes the oracle
protocol of its simulator over the random-function side of the PRF equivalence at the call bound
of the budget of the simulator, with bound at the environment `Z` the PRF advantage of `G`
against the reduction `prfRawAdv` of the reduction of `Z`. -/
theorem twoCell_prf {_ : DecidableEq F.Hs} {R : Type} [Fintype R] [Nonempty R] (k : N.Sym)
    (h₀ : F.Hs) (i₀ : N.Idx k) (enc : R → SqMsg F) (G : (N.Idx k → N.Val k) → HQuery F k → R)
    (hG : ∀ κ i m, F.hash h₀ m (.name k (κ i)) = enc (G κ (i, m))) :
    Indist (twoCell (A := A) k h₀ i₀).sysS
      ((twoCellSim (A := A) k enc i₀).oprot.sys
        (prfEquiv k h₀ enc (twoCellSim (A := A) k enc i₀).budget).R.game)
      fun _ Z => PRF_q_Advantage G
        (prfRawAdv k enc ((twoCellSim (A := A) k enc i₀).oprot.reduction Z)) := by
  have hfree : ∀ a i, ((twoCellSim (A := A) k enc i₀).cond a i).PrevFree ∧
      ((twoCellSim (A := A) k enc i₀).out a i).PrevFree ∧
      ∀ r d, (twoCellSim (A := A) k enc i₀).upd a i r = some d → d.PrevFree := by
    intro a i
    refine ⟨trivial, trivial, fun r d hd => ?_⟩
    simp only [twoCellSim] at hd
    split_ifs at hd <;> cases hd <;> simp [DTm.PrevFree, SimProtoS.cell]
  have hu : ∀ a i r, ((twoCellSim (A := A) k enc i₀).upd a i r).map
      (fun d => d.proj (prfEquiv k h₀ enc (twoCellSim (A := A) k enc i₀).budget).L
        (twoCells.refs.map STm.var)) = (twoCell (A := A) k h₀ i₀).upd a i r := by
    intro a i r
    simp only [twoCellSim, twoCell]
    split_ifs
    · simp [DTm.proj, prfEquiv, prfSpec, EquivSide.ofTmpl, prfTmpl, STm.bind]
    · exact congrArg some (SimProtoS.proj_cell _ _)
  have hnames : ∀ a i, ((twoCellSim (A := A) k enc i₀).cond a i).SimNames
        (prfEquiv k h₀ enc (twoCellSim (A := A) k enc i₀).budget).L ∧
      ((twoCellSim (A := A) k enc i₀).out a i).SimNames
        (prfEquiv k h₀ enc (twoCellSim (A := A) k enc i₀).budget).L ∧
      ∀ r d, (twoCellSim (A := A) k enc i₀).upd a i r = some d →
        d.SimNames (prfEquiv k h₀ enc (twoCellSim (A := A) k enc i₀).budget).L := by
    intro a i
    refine ⟨trivial, trivial, fun r d hd => ?_⟩
    simp only [twoCellSim] at hd
    split_ifs at hd <;> cases hd <;> simp [DTm.SimNames, SimProtoS.cell]
  have hD := SimProtoS.deduces_of_projS_budget
    (prfSpec (prfExt k enc) k h₀ (twoCellSim (A := A) k enc i₀).budget)
    (fun _ => (twoCellSim (A := A) k enc i₀).budget) (fun _ => 0) (fun _ => le_rfl)
    (twoCellSim (A := A) k enc i₀) (twoCell k h₀ i₀) (fun _ _ => True) (fun _ => le_rfl)
    (fun _ _ _ _ _ => rfl) hfree rfl (fun _ _ => rfl) (fun _ _ => SimProtoS.proj_cell _ _) hu
    rfl hnames (fun r s j h => by simp [twoCell, STm.occurs] at h) (fun _ => trivial)
    (fun _ _ _ _ => trivial)
    (fun ν h e _ _ => SimProtoS.stepPrePS_of_forall _ _ _ (fun _ _ _ _ _ => ⟨trivial, rfl⟩)
      ν h _ e _)
  have h := crypto_rule_leftS (prfEquiv k h₀ enc (twoCellSim (A := A) k enc i₀).budget)
    (twoCell k h₀ i₀) (twoCellSim k enc i₀) hD
  have hc : ∀ (o : Unit) (ix : N.Idx k) (ms : Fin 1 → SqMsg F),
      (fun x => if wfSlot (prfExt k enc) (fun _ : Unit => 1) x = none then 1 else 0)
        ((prfRawIface k enc).query o ix ms) = 0 := by
    intro o ix ms
    have := wfSlot_argVals (prfExt k enc) (fun _ : Unit => 1)
      (⟨o, ix⟩ : (_ : Unit) × N.Idx k) ms
    change (if wfSlot (prfExt k enc) (fun _ : Unit => 1)
      ((⟨o, ix⟩ : (_ : Unit) × N.Idx k), SlotSpec.argVals (prfExt k enc) ms) = none
      then 1 else 0) = 0
    erw [this]
    rfl
  intro ζ
  exact DistC.mono (h ζ) fun Z => (prfEquiv_adv k h₀ enc G hG _ _
    ((twoCellSim (A := A) k enc i₀).isQueryBoundBy_reduction_zero _ hc Z)
    ((twoCellSim (A := A) k enc i₀).isQueryBound_reduction_budget Z)).le

end Examples

end CatCrypt.Crypto.SquirrelLogic
