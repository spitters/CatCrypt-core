/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.EarlyTyped
import CatCryptCore.Crypto.OracleAdversaryStateMap

/-!
# From the denotation of a package to a plain keyed game

The denotation of a package (`Pkg.den`) runs the lowering of a body (`Body.lower`) against the
memory handler (`memH`). This module states what that run computes, one equation per body
constructor, as a distribution over the outcome, the final memory and events, and the state of
the import oracle: a draw is a bind of the default distribution of its type, an assignment, a
cell write, an event and a table insertion continue from the updated handler state, a `find` and
a `get` bind their distributions, a call of an imported oracle binds one query of the import
oracle, and `return`, `yield` and `abort` are point masses.

On top of these equations, a step of the game of a package and a call of the oracle of its typed
keyed game (`Pkg.keyedGame`) at an answered call unfold once through the body of the called
instance. A state map from the configurations of the game to the states of a hand-written keyed
game, which sends the key distribution to the key distribution and commutes with one call of the
oracle on an invariant, gives equal acceptance probabilities, and so realizations at distance
`0` both ways between the game and the system of the hand-written keyed game over the
forwarding protocol.

## Main results

* `Body.run_lower_sample`, `Body.run_lower_assign`, `Body.run_lower_letPat`,
  `Body.run_lower_setCell`, `Body.run_lower_ite`, `Body.run_lower_find`,
  `Body.run_lower_event`, `Body.run_lower_insert`, `Body.run_lower_get`,
  `Body.run_lower_call`, `Body.run_lower_hybrid`, `Body.run_lower_ret`,
  `Body.run_lower_yield`, `Body.run_lower_abort` — the run of a lowered body, by constructor.
* `Body.runL_lower_sample` and its siblings — the same equations for the bodies of a game, at
  `runL`.
* `Pkg.run_callProg_started` — the call program from a state whose initial draws have run.
* `Pkg.sys_step_unblocked`, `Pkg.keyedOracle_unblocked` — a step of the game and a call of the
  oracle of its typed keyed game at an answered call, through the body of the instance.
* `Pkg.accept_keyedGame_of_stateMap` — a state map to a keyed game gives equal acceptance.
* `Pkg.realizes_of_stateMap` — the game and the system of the keyed game over the forwarding
  protocol realize one another at distance `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.UCConcrete CatCrypt.Core CatCrypt.Prob
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Runs of lowered bodies -/

section RunLower

variable {σ : Type} (ρ : ParamVal) (orc : σ → Imp.Q → PMF (Imp.A × σ)) (ι : IdxEnv)
  (s : HSt S) (u : σ)

/-- The run of a lowered draw: a bind of the default distribution of the type. -/
@[simp] theorem Body.run_lower_sample (x : Var) (t : S.Ty) (k : Body S Imp) :
    OracleAdv.run orc (Prog.run (memH ρ) ((Body.sample x t k).lower ρ ι) s) u =
      (S.dist t).bind fun v =>
        OracleAdv.run orc (Prog.run (memH ρ) (k.lower ρ ι)
          (s.1.write ι.vals [(x, ⟨t, v⟩)], s.2)) u := rfl

/-- The run of a lowered assignment: the continuation from the memory with the value written. -/
@[simp] theorem Body.run_lower_assign (x : Var) (M : Exp S) (k : Body S Imp) :
    OracleAdv.run orc (Prog.run (memH ρ) ((Body.assign x M k).lower ρ ι) s) u =
      OracleAdv.run orc (Prog.run (memH ρ) (k.lower ρ ι)
        (s.1.write ι.vals [(x, M.eval (s.1.env ι))], s.2)) u := rfl

/-- The run of a lowered pattern match: the first continuation from the memory with the bindings
of the match written, the second when the pattern does not match. -/
@[simp] theorem Body.run_lower_letPat (p : Pat S) (M : Exp S) (k₁ k₂ : Body S Imp) :
    OracleAdv.run orc (Prog.run (memH ρ) ((Body.letPat p M k₁ k₂).lower ρ ι) s) u =
      match Pat.matchIn (s.1.env ι) p (M.eval (s.1.env ι)) with
      | some bs => OracleAdv.run orc (Prog.run (memH ρ) (k₁.lower ρ ι)
          (s.1.write ι.vals bs, s.2)) u
      | none => OracleAdv.run orc (Prog.run (memH ρ) (k₂.lower ρ ι) s) u := by
  cases h : Pat.matchIn (s.1.env ι) p (M.eval (s.1.env ι)) <;>
    simp only [Body.lower, Prog.run, memH, OracleAdv.bind, Exp.evalList, List.headD, h]

/-- The run of a lowered cell write: the continuation from the memory with the cell updated. -/
@[simp] theorem Body.run_lower_setCell (c : CellId) (M : Exp S) (k : Body S Imp) :
    OracleAdv.run orc (Prog.run (memH ρ) ((Body.setCell c M k).lower ρ ι) s) u =
      OracleAdv.run orc (Prog.run (memH ρ) (k.lower ρ ι)
        ({ s.1 with cell := Function.update s.1.cell c (M.eval (s.1.env ι)) }, s.2)) u := rfl

/-- The run of a lowered conditional: the run of the branch the condition selects. -/
@[simp] theorem Body.run_lower_ite (M : Exp S) (k₁ k₂ : Body S Imp) :
    OracleAdv.run orc (Prog.run (memH ρ) ((Body.ite M k₁ k₂).lower ρ ι) s) u =
      if M.eval (s.1.env ι) = S.boolVal true then
        OracleAdv.run orc (Prog.run (memH ρ) (k₁.lower ρ ι) s) u
      else OracleAdv.run orc (Prog.run (memH ρ) (k₂.lower ρ ι) s) u := by
  change OracleAdv.run orc (Prog.run (memH ρ)
    (if M.eval (s.1.env ι) = S.boolVal true then k₁.lower ρ ι else k₂.lower ρ ι) s) u = _
  split <;> rfl

/-- The run of a lowered `find`: a bind of the distribution of the satisfying candidates, the
branch of the drawn candidate from the memory with its index variables written, and the
continuation when there is none. -/
@[simp] theorem Body.run_lower_find (bs : Branches S Imp) (k : Body S Imp) :
    OracleAdv.run orc (Prog.run (memH ρ) ((Body.find bs k).lower ρ ι) s) u =
      (bs.query.dist ρ s.1 ι).bind fun r =>
        match r with
        | some jv => OracleAdv.run orc (Prog.run (memH ρ) (Branches.lowerAt ρ ι bs jv.1)
            (s.1.write ι.vals (findBind (bs.vars jv.1) jv.2), s.2)) u
        | none => OracleAdv.run orc (Prog.run (memH ρ) (k.lower ρ ι) s) u := by
  simp only [Body.lower, Prog.run, memH, OracleAdv.bind, OracleAdv.run_rand]
  congr 1
  funext r
  cases r <;> rfl

/-- The run of a lowered event: the continuation with the event appended. -/
@[simp] theorem Body.run_lower_event (e : S.EvName) (ms : List (Exp S)) (k : Body S Imp) :
    OracleAdv.run orc (Prog.run (memH ρ) ((Body.event e ms k).lower ρ ι) s) u =
      OracleAdv.run orc (Prog.run (memH ρ) (k.lower ρ ι)
        (s.1, s.2 ++ [(e, Exp.evalList (s.1.env ι) ms)])) u := rfl

/-- The run of a lowered table insertion: the continuation with the entry appended. -/
@[simp] theorem Body.run_lower_insert (t : S.TblName) (ms : List (Exp S)) (k : Body S Imp) :
    OracleAdv.run orc (Prog.run (memH ρ) ((Body.insert t ms k).lower ρ ι) s) u =
      OracleAdv.run orc (Prog.run (memH ρ) (k.lower ρ ι)
        ({ s.1 with
            tbl := Function.update s.1.tbl t (s.1.tbl t ++ [Exp.evalList (s.1.env ι) ms]) },
          s.2)) u := rfl

/-- The run of a lowered `get`: a bind of the distribution of the matching entries, the first
continuation from the memory with the bindings of the drawn entry written, the second when there
is none. -/
@[simp] theorem Body.run_lower_get (t : S.TblName) (ps : List (Pat S)) (c : Exp S)
    (k₁ k₂ : Body S Imp) :
    OracleAdv.run orc (Prog.run (memH ρ) ((Body.get t ps c k₁ k₂).lower ρ ι) s) u =
      (getDist s.1 ι t ps c).bind fun r =>
        match r with
        | some bs => OracleAdv.run orc (Prog.run (memH ρ) (k₁.lower ρ ι)
            (s.1.write ι.vals bs, s.2)) u
        | none => OracleAdv.run orc (Prog.run (memH ρ) (k₂.lower ρ ι) s) u := by
  simp only [Body.lower, Prog.run, memH, OracleAdv.bind, OracleAdv.run_rand]
  congr 1
  funext r
  cases r <;> rfl

/-- The run of a lowered call of an imported oracle: one query of the import oracle on the
encoded arguments, then the continuation from the memory with the decoded answer written. -/
@[simp] theorem Body.run_lower_call (xs : List Var) (q : Imp.Op) (ms : List (Exp S))
    (k : Body S Imp) :
    OracleAdv.run orc (Prog.run (memH ρ) ((Body.call xs q ms k).lower ρ ι) s) u =
      (orc u (Imp.query q (Exp.evalList (s.1.env ι) ms))).bind fun y =>
        OracleAdv.run orc (Prog.run (memH ρ) (k.lower ρ ι)
          (s.1.write ι.vals (xs.zip (Imp.answer q y.1)), s.2)) y.2 := rfl

/-- The run of a lowered hybrid: the run of the body the replication index selects. -/
@[simp] theorem Body.run_lower_hybrid (i : RepIdx) (n : ParamId) (b₁ b₀ : Body S Imp) :
    OracleAdv.run orc (Prog.run (memH ρ) ((Body.hybrid i n b₁ b₀).lower ρ ι) s) u =
      if ι.get i < ρ n then OracleAdv.run orc (Prog.run (memH ρ) (b₁.lower ρ ι) s) u
      else OracleAdv.run orc (Prog.run (memH ρ) (b₀.lower ρ ι) s) u := by
  simp only [Body.lower]
  split <;> rfl

/-- The run of a lowered `return`: the point mass at the values of the returned terms. -/
@[simp] theorem Body.run_lower_ret (ms : List (Exp S)) (n : Site) :
    OracleAdv.run orc (Prog.run (memH ρ) ((Body.ret ms n : Body S Imp).lower ρ ι) s) u =
      PMF.pure (((.ret (Exp.evalList (s.1.env ι) ms), some n), s), u) := rfl

/-- The run of a lowered `yield`: the point mass at the end without values. -/
@[simp] theorem Body.run_lower_yield :
    OracleAdv.run orc (Prog.run (memH ρ) ((Body.yield : Body S Imp).lower ρ ι) s) u =
      PMF.pure (((.yield, none), s), u) := rfl

/-- The run of a lowered `abort`: the point mass at the abort with the event appended. -/
@[simp] theorem Body.run_lower_abort (e : S.EvName) :
    OracleAdv.run orc (Prog.run (memH ρ) ((Body.abort e : Body S Imp).lower ρ ι) s) u =
      PMF.pure (((.abort, none), (s.1, s.2 ++ [(e, [])])), u) := rfl

end RunLower

/-! ## Runs of lowered bodies of games

The same equations at `runL`, the run of a program of a game: the import oracle `noOracle Unit`
is fixed, so the equations rewrite runs of games, whose query type `Empty` does not unify with
`(ImpSig.empty S).Q` at reducible transparency. -/

section RunL

variable (ρ : ParamVal) (ι : IdxEnv) (s : HSt S)

/-- The run of a lowered draw of a game. -/
@[simp] theorem Body.runL_lower_sample (x : Var) (t : S.Ty) (k : Body S (ImpSig.empty S)) :
    runL ρ ((Body.sample x t k).lower ρ ι) s =
      (S.dist t).bind fun v => runL ρ (k.lower ρ ι) (s.1.write ι.vals [(x, ⟨t, v⟩)], s.2) :=
  Body.run_lower_sample (Imp := ImpSig.empty S) ρ (noOracle Unit) ι s () x t k

/-- The run of a lowered assignment of a game. -/
@[simp] theorem Body.runL_lower_assign (x : Var) (M : Exp S) (k : Body S (ImpSig.empty S)) :
    runL ρ ((Body.assign x M k).lower ρ ι) s =
      runL ρ (k.lower ρ ι) (s.1.write ι.vals [(x, M.eval (s.1.env ι))], s.2) :=
  Body.run_lower_assign (Imp := ImpSig.empty S) ρ (noOracle Unit) ι s () x M k

/-- The run of a lowered pattern match of a game. -/
@[simp] theorem Body.runL_lower_letPat (p : Pat S) (M : Exp S) (k₁ k₂ : Body S (ImpSig.empty S)) :
    runL ρ ((Body.letPat p M k₁ k₂).lower ρ ι) s =
      match Pat.matchIn (s.1.env ι) p (M.eval (s.1.env ι)) with
      | some bs => runL ρ (k₁.lower ρ ι) (s.1.write ι.vals bs, s.2)
      | none => runL ρ (k₂.lower ρ ι) s :=
  Body.run_lower_letPat (Imp := ImpSig.empty S) ρ (noOracle Unit) ι s () p M k₁ k₂

/-- The run of a lowered cell write of a game. -/
@[simp] theorem Body.runL_lower_setCell (c : CellId) (M : Exp S) (k : Body S (ImpSig.empty S)) :
    runL ρ ((Body.setCell c M k).lower ρ ι) s =
      runL ρ (k.lower ρ ι)
        ({ s.1 with cell := Function.update s.1.cell c (M.eval (s.1.env ι)) }, s.2) :=
  Body.run_lower_setCell (Imp := ImpSig.empty S) ρ (noOracle Unit) ι s () c M k

/-- The run of a lowered conditional of a game. -/
@[simp] theorem Body.runL_lower_ite (M : Exp S) (k₁ k₂ : Body S (ImpSig.empty S)) :
    runL ρ ((Body.ite M k₁ k₂).lower ρ ι) s =
      if M.eval (s.1.env ι) = S.boolVal true then runL ρ (k₁.lower ρ ι) s
      else runL ρ (k₂.lower ρ ι) s :=
  Body.run_lower_ite (Imp := ImpSig.empty S) ρ (noOracle Unit) ι s () M k₁ k₂

/-- The run of a lowered `find` of a game. -/
@[simp] theorem Body.runL_lower_find (bs : Branches S (ImpSig.empty S))
    (k : Body S (ImpSig.empty S)) :
    runL ρ ((Body.find bs k).lower ρ ι) s =
      (bs.query.dist ρ s.1 ι).bind fun r =>
        match r with
        | some jv => runL ρ (Branches.lowerAt ρ ι bs jv.1)
            (s.1.write ι.vals (findBind (bs.vars jv.1) jv.2), s.2)
        | none => runL ρ (k.lower ρ ι) s :=
  Body.run_lower_find (Imp := ImpSig.empty S) ρ (noOracle Unit) ι s () bs k

/-- The run of a lowered event of a game. -/
@[simp] theorem Body.runL_lower_event (e : S.EvName) (ms : List (Exp S))
    (k : Body S (ImpSig.empty S)) :
    runL ρ ((Body.event e ms k).lower ρ ι) s =
      runL ρ (k.lower ρ ι) (s.1, s.2 ++ [(e, Exp.evalList (s.1.env ι) ms)]) :=
  Body.run_lower_event (Imp := ImpSig.empty S) ρ (noOracle Unit) ι s () e ms k

/-- The run of a lowered table insertion of a game. -/
@[simp] theorem Body.runL_lower_insert (t : S.TblName) (ms : List (Exp S))
    (k : Body S (ImpSig.empty S)) :
    runL ρ ((Body.insert t ms k).lower ρ ι) s =
      runL ρ (k.lower ρ ι)
        ({ s.1 with
            tbl := Function.update s.1.tbl t (s.1.tbl t ++ [Exp.evalList (s.1.env ι) ms]) },
          s.2) :=
  Body.run_lower_insert (Imp := ImpSig.empty S) ρ (noOracle Unit) ι s () t ms k

/-- The run of a lowered `get` of a game. -/
@[simp] theorem Body.runL_lower_get (t : S.TblName) (ps : List (Pat S)) (c : Exp S)
    (k₁ k₂ : Body S (ImpSig.empty S)) :
    runL ρ ((Body.get t ps c k₁ k₂).lower ρ ι) s =
      (getDist s.1 ι t ps c).bind fun r =>
        match r with
        | some bs => runL ρ (k₁.lower ρ ι) (s.1.write ι.vals bs, s.2)
        | none => runL ρ (k₂.lower ρ ι) s :=
  Body.run_lower_get (Imp := ImpSig.empty S) ρ (noOracle Unit) ι s () t ps c k₁ k₂

/-- The run of a lowered hybrid of a game. -/
@[simp] theorem Body.runL_lower_hybrid (i : RepIdx) (n : ParamId)
    (b₁ b₀ : Body S (ImpSig.empty S)) :
    runL ρ ((Body.hybrid i n b₁ b₀).lower ρ ι) s =
      if ι.get i < ρ n then runL ρ (b₁.lower ρ ι) s else runL ρ (b₀.lower ρ ι) s :=
  Body.run_lower_hybrid (Imp := ImpSig.empty S) ρ (noOracle Unit) ι s () i n b₁ b₀

/-- The run of a lowered `return` of a game. -/
@[simp] theorem Body.runL_lower_ret (ms : List (Exp S)) (n : Site) :
    runL ρ ((Body.ret ms n : Body S (ImpSig.empty S)).lower ρ ι) s =
      PMF.pure (((.ret (Exp.evalList (s.1.env ι) ms), some n), s), ()) :=
  Body.run_lower_ret (Imp := ImpSig.empty S) ρ (noOracle Unit) ι s () ms n

/-- The run of a lowered `yield` of a game. -/
@[simp] theorem Body.runL_lower_yield :
    runL ρ ((Body.yield : Body S (ImpSig.empty S)).lower ρ ι) s =
      PMF.pure (((.yield, none), s), ()) :=
  Body.run_lower_yield (Imp := ImpSig.empty S) ρ (noOracle Unit) ι s ()

/-- The run of a lowered `abort` of a game. -/
@[simp] theorem Body.runL_lower_abort (e : S.EvName) :
    runL ρ ((Body.abort e : Body S (ImpSig.empty S)).lower ρ ι) s =
      PMF.pure (((.abort, none), (s.1, s.2 ++ [(e, [])])), ()) :=
  Body.run_lower_abort (Imp := ImpSig.empty S) ρ (noOracle Unit) ι s () e

end RunL

/-- The run of the call program from a state whose initial draws have run: the lowered body from
the memory with the arguments written. -/
theorem Pkg.run_callProg_started {σ : Type} (ρ : ParamVal) (P : Pkg S Imp I)
    (orc : σ → Imp.Q → PMF (Imp.A × σ)) (ι : IdxEnv) (xs : List (Var × S.Ty))
    (vs : List (Val S)) (b : Body S Imp) (m : Mem S) (ev : List (S.EvName × List (Val S)))
    (u : σ) :
    OracleAdv.run orc (Prog.run (memH ρ) (P.callProg ρ true ι xs vs b) (m, ev)) u =
      OracleAdv.run orc (Prog.run (memH ρ) (b.lower ρ ι)
        (m.write ι.vals ((xs.map Prod.fst).zip vs), ev)) u := rfl

/-! ## Steps of games and of keyed games -/

section Keyed

variable (ρ : ParamVal) (enc : ExportEnc S I) (G : Game S I)

/-- The configuration and output of an answered call `a` of the game of `G` from the
configuration `c`, from the outcome `r` of the run of the body of the instance `ι` from the
state `st`. -/
noncomputable def Pkg.ansOf (c : CvConf (G.game ρ enc)) (a : CvCall I) (st : DenSt S)
    (ι : IdxEnv) (r : (Out S × HSt S) × Unit) : CvConf (G.game ρ enc) × CvOut I :=
  (G.game ρ enc).ans c a ((st.after ι r.1.1.2 r.1.2.1, ()), r.1.1.1.map (enc.res a.1),
    r.1.2.2.map fun ev => enc.ev ev.1 ev.2)

/-- **A step of the game at an answered call.** It is the lift of the run of the call program of
the instance of the call from the memory of the configuration. -/
theorem Pkg.sys_step_unblocked (c : CvConf (G.game ρ enc)) (a : CvCall I)
    (hb : (G.game ρ enc).blocked c a = false) {ι : IdxEnv} {xs : List (Var × S.Ty)}
    {b : Body S (ImpSig.empty S)}
    (hi : G.inst? ρ c.st.1.avail a.1 (enc.idx a.1 a.2.1) = some (ι, xs, b)) :
    (G.game ρ enc).sys.step c a =
      liftPMF ((runL ρ (G.callProg ρ c.st.1.started ι xs (enc.arg a.1 a.2.2) b)
        (c.st.1.mem, [])).map (G.ansOf ρ enc c a c.st.1 ι)) := by
  rw [G.game_step_unblocked ρ enc c a hb]
  congr 1
  simp only [Pkg.gameBody, Pkg.den, hi]
  erw [run_bind_ret, PMF.map_comp, PMF.map_comp]
  rfl

/-- **A call of the typed keyed game at an answered call.** The oracle of the typed keyed game
with the key `k` is the run of the lowered body of the instance of the call from the memory with
the key and the arguments written. -/
theorem Pkg.keyedOracle_unblocked (k : TKey S G.init) (c : CvConf (G.game ρ enc))
    (a : CvCall I) (hb : (G.game ρ enc).blocked c a = false) {ι : IdxEnv}
    {xs : List (Var × S.Ty)} {b : Body S (ImpSig.empty S)}
    (hi : G.inst? ρ c.st.1.avail a.1 (enc.idx a.1 a.2.1) = some (ι, xs, b)) :
    (G.keyedGame ρ enc).oracle k c a =
      (runL ρ (b.lower ρ ι) ((c.st.1.fixKey G.init k.toList).mem.write ι.vals
          ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2)), [])).map
        fun r => (G.ansOf ρ enc c a (c.st.1.fixKey G.init k.toList) ι r).swap := by
  have hi' : G.inst? ρ (c.st.1.fixKey G.init k.toList).avail a.1 (enc.idx a.1 a.2.1) =
      some (ι, xs, b) := by
    grind [DenSt.fixKey_avail]
  have hs : (c.st.1.fixKey G.init k.toList).started = true := by
    unfold DenSt.fixKey
    grind
  change G.keyedOracle ρ enc k.toList c a = _
  simp only [Pkg.keyedOracle, hb, Bool.false_eq_true, ite_false, Pkg.gameBody, Pkg.den, hi', hs]
  erw [run_bind_ret, PMF.map_comp, PMF.map_comp]
  rfl

/-! ## State maps to keyed games -/

/-- **Acceptance through a state map.** Let `κ` send the typed keys of `G` to the keys of a
keyed game `K'`, with the key distribution of `K'` the image of `tkeyDist`, and let `f k` send
the configurations of the game to the states of `K'`, sending the initial configuration to the
initial state. If `f k` commutes with one call of the oracle with the key `k` from the
configurations of an invariant `Inv k`, which holds initially and which the calls preserve, the
typed keyed game of `G` and `K'` accept every adversary with the same probability. -/
theorem Pkg.accept_keyedGame_of_stateMap (K' : KeyedGame (CvCall I) (CvOut I))
    (κ : TKey S G.init → K'.Key) (hκ : K'.keyDist = (tkeyDist G.init).map κ)
    (f : TKey S G.init → CvConf (G.game ρ enc) → K'.State)
    (Inv : TKey S G.init → CvConf (G.game ρ enc) → Prop)
    (hInv : ∀ k, Inv k (G.game ρ enc).sys.init)
    (hinit : ∀ k, f k (G.game ρ enc).sys.init = K'.init)
    (hpres : ∀ k c a, Inv k c → ∀ z ∈ ((G.keyedGame ρ enc).oracle k c a).support, Inv k z.2)
    (hstep : ∀ k c a, Inv k c →
      ((G.keyedGame ρ enc).oracle k c a).map (Prod.map id (f k)) = K'.oracle (κ k) (f k c) a)
    (B : OracleAdv (CvCall I) (CvOut I) Bool) :
    (G.keyedGame ρ enc).accept B = K'.accept B := by
  unfold KeyedGame.accept
  rw [hκ, PMF.bind_map]
  congr 2
  funext (k : TKey S G.init)
  change PMF.map Prod.fst (OracleAdv.run ((G.keyedGame ρ enc).oracle k) B
      (G.game ρ enc).sys.init) = PMF.map Prod.fst (OracleAdv.run (K'.oracle (κ k)) B K'.init)
  rw [← hinit k, ← OracleAdv.run_map_state_of_inv _ _ (f k) (Inv k) (hpres k) (hstep k) B _
    (hInv k), PMF.map_comp]
  rfl

/-- Two keyed games that accept every adversary with the same probability give systems over any
protocol that realize one another at distance `0`. -/
theorem realizes_sys_of_accept_eq {Q A τ E O : Type} (K₁ K₂ : KeyedGame Q A)
    (h : ∀ B, K₁.accept B = K₂.accept B) (P : OProt τ E O Q A) :
    Realizes (P.sys K₁) (P.sys K₂) (fun _ _ => 0) ∧
      Realizes (P.sys K₂) (P.sys K₁) (fun _ _ => 0) := by
  refine ⟨fun _ Z => le_of_eq ?_, fun _ Z => le_of_eq ?_⟩
  · change adv _ _ Z = 0
    rw [P.adv_sys, KeyedGame.advantage, h, absDiff_self]
  · change adv _ _ Z = 0
    rw [P.adv_sys, KeyedGame.advantage, h, absDiff_self]

/-- **The game as a keyed game through a state map.** Under the hypotheses of
`Pkg.accept_keyedGame_of_stateMap`, the game of `G` and the system of the keyed game `K'` over
the forwarding protocol realize one another at distance `0`. -/
theorem Pkg.realizes_of_stateMap (K' : KeyedGame (CvCall I) (CvOut I))
    (κ : TKey S G.init → K'.Key) (hκ : K'.keyDist = (tkeyDist G.init).map κ)
    (f : TKey S G.init → CvConf (G.game ρ enc) → K'.State)
    (Inv : TKey S G.init → CvConf (G.game ρ enc) → Prop)
    (hInv : ∀ k, Inv k (G.game ρ enc).sys.init)
    (hinit : ∀ k, f k (G.game ρ enc).sys.init = K'.init)
    (hpres : ∀ k c a, Inv k c → ∀ z ∈ ((G.keyedGame ρ enc).oracle k c a).support, Inv k z.2)
    (hstep : ∀ k c a, Inv k c →
      ((G.keyedGame ρ enc).oracle k c a).map (Prod.map id (f k)) = K'.oracle (κ k) (f k c) a) :
    Realizes (G.game ρ enc).sys (OProt.oracle.sys K') (fun _ _ => 0) ∧
      Realizes (OProt.oracle.sys K') (G.game ρ enc).sys (fun _ _ => 0) := by
  obtain ⟨h₁, h₂⟩ := G.game_keyed ρ enc
  obtain ⟨h₃, h₄⟩ := realizes_sys_of_accept_eq _ _
    (G.accept_keyedGame_of_stateMap ρ enc K' κ hκ f Inv hInv hinit hpres hstep) OProt.oracle
  refine ⟨fun ζ => ?_, fun ζ => ?_⟩
  · simpa using (h₁.trans h₃) ζ
  · simpa using (h₄.trans h₂) ζ

end Keyed

end CatCrypt.GameLang
