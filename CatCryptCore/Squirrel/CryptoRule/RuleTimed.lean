/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.Rule
public import CatCryptCore.Squirrel.CCA
public import CatCryptCore.Crypto.UCOracleGameTimed
public import CatCryptCore.Crypto.OracleAdversaryTimedBind
public import CatCryptCore.Tactics.DeriveTimed.Basic
import CatCryptCore.Tactics.DeriveTimed

/-!
# Running time of the reductions of the `crypto` rule

The program of a simulator term asks at most `calls` queries and samples nothing, so its oracle
program has node count `calls`; an activation of a simulator draws its valuation once and runs
the programs of a condition and an output. The time of the reduction `D.oprot.reduction Z` of an
environment `Z` against any simulator `D` follows from `OProt.reduction.timeBound_timed`, so
every instance of the rule (`prf`, `ddh`, `cca1`) gets the time certificate of its reduction by
one application.

## Main results

* `DTm.timeBound_ofAdv_sim` — the oracle program of a term has node count `calls`.
* `SimProto.timeBound_ofAdv_prog`, `SimProto.timeBound_ofAdv_step` — one activation of a
  simulator whose instances make at most `q` calls has node count `q`, and a step of its oracle
  protocol `1 + q`.
* `SimProto.reduction_timeBound` — the time of the costed reduction of an environment against
  the oracle protocol of a simulator; its instance at `cca1` is `ccaOProt_reduction_timeBound`
  (`CCATimed.lean`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.OracleAdv.Timed

variable {N : NameSig} {F : FunSig N}

namespace DTm

variable {I : GameIface N F} {A : ActSig}

/-- The node count of `seqArgs` is at most the sum of the node counts of the programs. -/
theorem timeBound_ofAdv_seqArgs {Q R M : Type} :
    ∀ (n : ℕ) (f : Fin n → OracleAdv Q R M) (c : Fin n → ℕ),
      (∀ j, (ofAdv (f j)).TimeBound (c j)) → (ofAdv (seqArgs n f)).TimeBound (∑ j, c j)
  | 0, _, _, _ => trivial
  | n + 1, f, c, hf => by
    have h := ofAdv_bind_nodeCount_le _ _ (hf 0) fun m =>
      ofAdv_bind_nodeCount_le (seqArgs n fun j => f j.succ)
        (fun ms => (OracleAdv.ret (Fin.cons m ms) : OracleAdv Q R (Fin (n + 1) → M))) (n := 0)
        (timeBound_ofAdv_seqArgs n (fun j => f j.succ) (fun j => c j.succ) fun j => hf j.succ)
        fun _ => trivial
    refine h.mono ?_
    simp [Fin.sum_univ_succ]

/-- **The node count of the program of a term.** The oracle program of a simulator term samples
nothing and asks at most `calls` queries. -/
theorem timeBound_ofAdv_sim (ν : NameVal N) (h : SqHist F A) (inp : SqMsg F) (d : DTm I A) :
    ∀ env, (ofAdv (d.sim ν h inp env)).TimeBound d.calls := by
  induction d with
  | ite c t e ihc iht ihe =>
    intro env
    refine ofAdv_bind_nodeCount_le _ _ (ihc env) fun b => ?_
    split
    · exact (iht env).mono (le_max_left _ _)
    · exact (ihe env).mono (le_max_right _ _)
  | call o ix args ih =>
    intro env
    exact ofAdv_bind_nodeCount_le _ _ (timeBound_ofAdv_seqArgs _ _ _ fun j => ih j env)
      fun _ => ⟨le_rfl, fun _ => ⟨Nat.zero_le _, trivial⟩⟩
  | letv d body ihd ihb =>
    intro env
    exact ofAdv_bind_nodeCount_le _ _ (ihd env) fun m => ihb (m :: env)
  | fn f t ih => intro env; exact ofAdv_bind_nodeCount_le _ _ (n := 0) (ih env) fun _ => trivial
  | fst t ih => intro env; exact ofAdv_bind_nodeCount_le _ _ (n := 0) (ih env) fun _ => trivial
  | snd t ih => intro env; exact ofAdv_bind_nodeCount_le _ _ (n := 0) (ih env) fun _ => trivial
  | hash g t k iht ihk =>
    intro env
    exact ofAdv_bind_nodeCount_le _ _ (iht env) fun _ =>
      ofAdv_bind_nodeCount_le _ _ (n := 0) (ihk env) fun _ => trivial
  | pair t u iht ihu =>
    intro env
    exact ofAdv_bind_nodeCount_le _ _ (iht env) fun _ =>
      ofAdv_bind_nodeCount_le _ _ (n := 0) (ihu env) fun _ => trivial
  | eq t u iht ihu =>
    intro env
    exact ofAdv_bind_nodeCount_le _ _ (iht env) fun _ =>
      ofAdv_bind_nodeCount_le _ _ (n := 0) (ihu env) fun _ => trivial
  | _ => intro _; trivial

end DTm

namespace SimProto

variable {I : GameIface N F} {A : ActSig}

/-- **Node count of one activation.** When the condition and the output terms of every instance
make at most `q` calls together, the program of an activation has node count `q`. -/
theorem timeBound_ofAdv_prog (D : SimProto I A) (q : ℕ)
    (hq : ∀ a i, (D.cond a i).calls + (D.out a i).calls ≤ q) (ν : NameVal N) (h : SqHist F A)
    (e : SqEv F A) : (ofAdv (D.prog ν h e)).TimeBound q := by
  unfold prog
  split
  · refine (ofAdv_bind_nodeCount_le _ _ (DTm.timeBound_ofAdv_sim ν h e.inp _ []) fun c => ?_).mono
      (hq e.act e.ix)
    split
    · exact ofAdv_bind_nodeCount_le _ _ (n := 0) (DTm.timeBound_ofAdv_sim ν h e.inp _ [])
        fun _ => trivial
    · trivial
  · trivial

/-- **Node count of a step of the oracle protocol.** A step draws the valuation at most once
and runs one activation: node count `1 + q`. -/
theorem timeBound_ofAdv_step (D : SimProto I A) (q : ℕ)
    (hq : ∀ a i, (D.cond a i).calls + (D.out a i).calls ≤ q)
    (t : Option (NameVal N) × SqHist F A) (e : SqEv F A) :
    (ofAdv (D.oprot.step t e)).TimeBound (1 + q) := by
  have H : ∀ ν, (ofAdv ((D.prog ν t.2 e).bind fun p =>
      (OracleAdv.ret ((some ν, p.1), p.2) :
        OracleAdv I.Q I.A ((Option (NameVal N) × SqHist F A) × SqOut F)))).TimeBound q :=
    fun ν => ofAdv_bind_nodeCount_le _ _ (n := 0) (D.timeBound_ofAdv_prog q hq ν t.2 e)
      fun _ => trivial
  rcases t with ⟨_ | ν, h⟩
  · exact ⟨by omega, fun ν => ⟨Nat.zero_le _, by simpa using H ν⟩⟩
  · exact (H ν).mono (by omega)

/-- **Running time of the reduction of the `crypto` rule.** If every instance of `D` makes at
most `q` calls, the distinguisher of `Z` costs at most `cd`, the steps `next` and `obs` of `Z` at
most `cn` and `co`, and the cost companion `stepCost` of the steps of `D.oprot` at most `cs`,
then the costed reduction takes `1 + Z.input.rounds * (cn + cs + (1 + q) + co + 12) + (cd + 7)`
steps. -/
theorem reduction_timeBound (D : SimProto I A) (q : ℕ)
    (hq : ∀ a i, (D.cond a i).calls + (D.out a i).calls ≤ q) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) (distCost nextCost : ζ → ℕ)
    (stepCost : Option (NameVal N) × SqHist F A → SqEv F A → ℕ)
    (obsCost : ζ → SqOut F → ℕ) {cd cn cs co : ℕ} (hd : ∀ z, distCost z ≤ cd)
    (hn : ∀ z, nextCost z ≤ cn) (hs : ∀ t e, stepCost t e ≤ cs) (ho : ∀ z o, obsCost z o ≤ co) :
    StepTimeBound (OProt.reduction.timed D.oprot Z distCost nextCost stepCost obsCost)
      (1 + (Z.input.rounds * (cn + cs + (1 + q) + co + 12) + (cd + 1 + 6))) :=
  OProt.reduction.timeBound_timed D.oprot Z distCost nextCost stepCost obsCost hd hn hs ho
    (D.timeBound_ofAdv_step q hq)

end SimProto

end CatCrypt.Crypto.SquirrelLogic
