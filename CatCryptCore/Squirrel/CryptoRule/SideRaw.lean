/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.Budget
public import CatCryptCore.Crypto.OracleAdversaryRelabelTimed

/-!
# Simulators over the raw interface

A query interface `I` has a raw form `GameIface.toRaw X I`, the raw interface of its oracles,
arities and offsets. A simulator term over `I` is a simulator term over the raw form
(`DTm.toRaw`), and its run over the raw form, with each raw query asked as the query of `I` it
encodes (`GameIface.rawImpl`), is its run over `I`. The reduction of an environment against a
simulator over `I` is therefore the reduction against its raw form with the raw queries decoded
(`SimProto.reduction_toRaw`), and the `crypto` rule at an equivalence of raw sides gives the bound
of a statement over `I` (`crypto_rule_toRaw`).

## Main results

* `GameIface.toRaw`, `GameIface.rawDec`, `GameIface.rawEnc`, `GameIface.rawImpl` — the raw form
  of an interface, the decoding of a raw query, the encoding of an answer and their program.
* `DTm.toRaw`, `SimProto.toRaw` — simulator terms and simulators over the raw form.
* `DTm.sim_toRaw`, `SimProto.prog_toRaw`, `SimProto.oprot_toRaw` — the runs over the raw form
  with the raw queries decoded are the runs over `I`.
* `SimProto.reduction_toRaw` — the reduction against `D` is the decoded reduction against its
  raw form.
* `crypto_rule_toRaw` — the `crypto` rule at raw sides, with the bound of a statement over `I`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.GameLang CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} (X : SqExt N F)

/-- **The raw form of an interface**: the raw interface of its oracles, arities and offsets. -/
abbrev GameIface.toRaw (I : GameIface N F) : GameIface N F :=
  GameIface.raw X I.Orc I.arity I.Ix

namespace GameIface

variable (I : GameIface N F)

/-- The query of `I` a raw query encodes: the query of its slot at the messages of its values,
the empty message past its values. -/
def rawDec (x : (I.toRaw X).Q) : I.Q :=
  I.query x.1.1 x.1.2 fun j => asMsg (x.2.getD j (msgVal .empty))

/-- The raw answer of an answer of `I`: the one value of the message it reads as. -/
def rawEnc (a : I.A) : (I.toRaw X).A := [msgVal (I.read a)]

/-- The program of a raw query over `I`: the query it encodes, with the answer encoded. -/
def rawImpl (x : (I.toRaw X).Q) : OracleAdv I.Q I.A (I.toRaw X).A :=
  .query (I.rawDec X x) fun a => .ret (I.rawEnc X a)

/-- A raw query of a call decodes to the query of the call. -/
@[simp] theorem rawDec_query (o : I.Orc) (ix : I.Ix o) (ms : Fin (I.arity o) → SqMsg F) :
    I.rawDec X ((I.toRaw X).query o ix ms) = I.query o ix ms := by
  simp only [rawDec]
  congr 1
  funext j
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [Fin.is_lt, Fin.eta]
  rfl

/-- An encoded answer reads as the answer. -/
@[simp] theorem read_rawEnc (a : I.A) : (I.toRaw X).read (I.rawEnc X a) = I.read a :=
  ansMsg_msgVal X _ []

/-- Substituting the programs of the raw queries relabels the queries and the answers. -/
theorem subst_rawImpl {α : Type} (B : OracleAdv (I.toRaw X).Q (I.toRaw X).A α) :
    B.subst (I.rawImpl X) = OracleAdv.mapQueryAnswer (I.rawDec X) (I.rawEnc X) B := by
  induction B with
  | ret a => rfl
  | rand p k ih => simp only [OracleAdv.subst_rand, OracleAdv.mapQueryAnswer, ih]
  | query d k ih =>
    simp only [OracleAdv.subst_query, OracleAdv.mapQueryAnswer, rawImpl, OracleAdv.bind,
      ih]

end GameIface

/-- Substitution into the sequenced programs is the sequence of the substituted programs. -/
theorem DTm.seqArgs_subst {Q R Q' R' M : Type} (impl : Q → OracleAdv Q' R' R) :
    ∀ (n : ℕ) (f : Fin n → OracleAdv Q R M),
      (DTm.seqArgs n f).subst impl = DTm.seqArgs n fun j => (f j).subst impl
  | 0, _ => rfl
  | n + 1, f => by
    simp only [DTm.seqArgs, OracleAdv.subst_bind, OracleAdv.subst_ret,
      DTm.seqArgs_subst impl n]

variable {A : ActSig} {I : GameIface N F}

/-- **A simulator term over the raw form** of its interface: the same term, with each call a
call of the raw interface. -/
def DTm.toRaw : DTm I A → DTm (I.toRaw X) A
  | .name s i => .name s i
  | .cst d => .cst d
  | .bool b => .bool b
  | .input => .input
  | .fn f t => .fn f t.toRaw
  | .hash g t k => .hash g t.toRaw k.toRaw
  | .pair t u => .pair t.toRaw u.toRaw
  | .fst t => .fst t.toRaw
  | .snd t => .snd t.toRaw
  | .eq t u => .eq t.toRaw u.toRaw
  | .ite c t e => .ite c.toRaw t.toRaw e.toRaw
  | .call o ix args => .call o ix fun j => (args j).toRaw
  | .letv d b => .letv d.toRaw b.toRaw
  | .slot n => .slot n
  | .prev a i => .prev a i

/-- **The run of a term over the raw form, with the raw queries decoded, is its run.** -/
theorem DTm.sim_toRaw (ν : NameVal N) (h : SqHist F A) (inp : SqMsg F) (d : DTm I A) :
    ∀ env : List (SqMsg F),
      ((d.toRaw X).sim ν h inp env).subst (I.rawImpl X) = d.sim ν h inp env := by
  induction d with
  | call o ix args ih =>
    intro env
    simp only [DTm.toRaw, DTm.sim, OracleAdv.subst_bind, DTm.seqArgs_subst, ih]
    congr 1
    funext ms
    have hq := GameIface.rawDec_query X I o ix ms
    simp only [OracleAdv.subst_query, GameIface.rawImpl, OracleAdv.bind] at hq ⊢
    rw [hq]
    rfl
  | ite c t e ihc iht ihe =>
    intro env
    simp only [DTm.toRaw, DTm.sim, OracleAdv.subst_bind, ihc]
    congr 1
    funext b
    split <;> simp only [iht, ihe]
  | _ => intro env; simp only [DTm.toRaw, DTm.sim, OracleAdv.subst_bind, OracleAdv.subst_ret, *]

/-- A term over the raw form has the calls of the term. -/
@[simp] theorem DTm.calls_toRaw (d : DTm I A) : (d.toRaw X).calls = d.calls := by
  induction d <;> simp only [DTm.toRaw, DTm.calls, *]

/-- A term that samples no name a side owns has a raw form that samples no name owned by a side
of the raw interface with the same owned names. -/
theorem simNames_toRaw_of_owns {X : SqExt N F} (S' : EquivSide I)
    (S'' : EquivSide (I.toRaw X)) (h : ∀ s i, S''.lens.owns s i = S'.lens.owns s i)
    (d : DTm I A) (hd : d.SimNames S') : (d.toRaw X).SimNames S'' := by
  induction d with
  | call o ix args ih => exact fun j => ih j (hd j)
  | _ => simp_all [DTm.toRaw, DTm.SimNames]

/-- **A simulator over the raw form** of its interface: its terms over the raw form. -/
def SimProto.toRaw (D : SimProto I A) : SimProto (I.toRaw X) A where
  cond a i := (D.cond a i).toRaw X
  out a i := (D.out a i).toRaw X
  dep := D.dep

namespace SimProto

variable (D : SimProto I A)

/-- The raw form of a simulator has its budget. -/
@[simp] theorem budget_toRaw : (D.toRaw X).budget = D.budget := by
  simp only [budget, instCalls, toRaw, DTm.calls_toRaw]

/-- The activation of the raw form, with the raw queries decoded, is the activation of `D`. -/
theorem prog_toRaw (ν : NameVal N) (h : SqHist F A) (e : SqEv F A) :
    ((D.toRaw X).prog ν h e).subst (I.rawImpl X) = D.prog ν h e := by
  have hen : (D.toRaw X).Enabled h e.act e.ix ↔ D.Enabled h e.act e.ix := Iff.rfl
  unfold prog
  by_cases he : D.Enabled h e.act e.ix
  · rw [ite_eq_left (hen.2 he), ite_eq_left he, OracleAdv.subst_bind]
    rw [show (D.toRaw X).cond e.act e.ix = (D.cond e.act e.ix).toRaw X from rfl, DTm.sim_toRaw]
    congr 1
    funext c
    split
    · rw [OracleAdv.subst_bind,
        show (D.toRaw X).out e.act e.ix = (D.out e.act e.ix).toRaw X from rfl, DTm.sim_toRaw]
      rfl
    · rfl
  · rw [ite_eq_right (fun h' => he (hen.1 h')), ite_eq_right he]
    rfl

/-- **The protocol of the raw form, with the raw queries decoded, is the protocol of `D`.** -/
theorem oprot_toRaw : (D.toRaw X).oprot.mapQA (I.rawDec X) (I.rawEnc X) = D.oprot := by
  have hstep : ∀ t e, ((D.toRaw X).oprot.mapQA (I.rawDec X) (I.rawEnc X)).step t e =
      D.oprot.step t e := by
    rintro ⟨_ | ν, h⟩ e
    · change OracleAdv.subst (I.rawImpl X) (.rand (nameDist N) fun ν =>
          ((D.toRaw X).prog ν h e).bind fun p => .ret ((some ν, p.1), p.2)) = _
      simp only [OracleAdv.subst_rand, OracleAdv.subst_bind, OracleAdv.subst_ret]
      refine (congrArg (OracleAdv.rand (nameDist N)) (funext fun ν => ?_)).trans rfl
      rw [prog_toRaw X D ν h e]
    · change OracleAdv.subst (I.rawImpl X) (((D.toRaw X).prog ν h e).bind
          fun p => .ret ((some ν, p.1), p.2)) = _
      simp only [OracleAdv.subst_bind, OracleAdv.subst_ret]
      rw [prog_toRaw X D ν h e]
      rfl
  change OProt.mk _ _ = OProt.mk D.oprot.init D.oprot.step
  exact congrArg _ (funext fun t => funext fun e => hstep t e)

/-- **The reduction against `D`** is the reduction against its raw form with the raw queries
decoded. -/
theorem reduction_toRaw {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    D.oprot.reduction Z = ((D.toRaw X).oprot.reduction Z).subst (I.rawImpl X) := by
  rw [← oprot_toRaw X D, OProt.reduction_mapQA]
  rfl

end SimProto

/-- **The `crypto` rule at raw sides, with the bound of a statement over `I`.** Let `L` and `R`
be sides over the raw form of `I`, against which the raw form of `D` deduces `P` and `Q`. If the
advantage between `L` and `R` of every adversary within the budget of `D` is `bound` at the
adversary with its raw queries decoded, then `P` realizes `Q` with bound at `Z` the bound at the
reduction of `Z` against `D`. -/
theorem crypto_rule_toRaw (L R : EquivSide (I.toRaw X)) (P Q : SqProto N F A) (D : SimProto I A)
    {InvL InvR : NameVal N → SqHist F A → Prop}
    (hL : (D.toRaw X).Deduces L P InvL) (hR : (D.toRaw X).Deduces R Q InvR)
    (bound : OracleAdv I.Q I.A Bool → ℝ≥0∞)
    (hadv : ∀ B : OracleAdv (I.toRaw X).Q (I.toRaw X).A Bool, B.IsQueryBound D.budget →
      KeyedGame.advantage L.game R.game B = bound (B.subst (I.rawImpl X))) :
    Indist P.sys Q.sys fun _ Z => bound (D.oprot.reduction Z) := by
  have h := crypto_rule ⟨I.toRaw X, L, R⟩ P Q (D.toRaw X) hL hR
  have e : (fun (ζ : Type) (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) =>
      GameEquiv.adv ⟨I.toRaw X, L, R⟩ ((D.toRaw X).oprot.reduction Z)) =
      fun _ Z => bound (D.oprot.reduction Z) := by
    funext ζ Z
    rw [SimProto.reduction_toRaw X D Z]
    refine hadv _ ?_
    simpa using (D.toRaw X).isQueryBound_reduction_budget Z
  exact e ▸ h

end CatCrypt.Crypto.SquirrelLogic
