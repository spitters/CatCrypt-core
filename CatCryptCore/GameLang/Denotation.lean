/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Syntax
public import CatCryptCore.CryptoVerif.Find
public import CatCryptCore.CryptoVerif.Ctx
public import CatCryptCore.Crypto.OracleSimulation
public import Cslib.Foundations.Data.PFunctor.Free

/-!
# Reference denotation of the game language

The bodies of the game language lower to one free monad, `Prog S Imp`, the free monad
`PFunctor.FreeM` over the effects `CvOp S Imp` of a body: draws, reads of terms against the
memory, writes of arrays and cells, events, pattern matches, `find`, table insertion and lookup,
and calls of imported oracles. The memory handler `memH` interprets each effect as an oracle
program (`OracleAdv`) over a state holding the memory and the events of the current call;
`Prog.run` runs a program by recursion on it. A package denotes a context over its import oracle
(`Pkg.den`, a `CvCtx`), whose state holds the memory, the oracle sets made available by the
returns so far, and whether the draws of the first activation have run. A game denotes the
context over the empty oracle (`Pkg.game`, a `CvGame`).

`OracleAdv D R : Type → Type 1` is not an endofunctor of `Type`, so it has no `Monad` instance
and `FreeM.liftM` does not apply; `Prog.run` is the handler composition written by recursion.

## Main results

* `Mem`, `Mem.env`, `Mem.write` — the memory (arrays, cells, tables), its evaluation environment
  at the current replication indices, and array writes.
* `Pat.matchIn`, `FindQ.dist`, `getDist` — pattern matching, the distribution of a `find` over
  the satisfying branches and index tuples (uniform, by `cvFind`), and of a table lookup.
* `Pat.matchIn_app_of_inj`, `Pat.matchIn_app_of_not_mem`, `Pat.matchIn_app_clash`,
  `Pat.matchList_vars_typed` — a pattern `f(p̃)` at a value of `f` at typed arguments on which `f`
  is injective, outside the typed image of `f`, and at a value of a symbol of disjoint image; typed
  variable patterns at values of their types.
* `CvOp`, `CvOp.Res`, `cvEff`, `Prog` — the effects, their results, their polynomial functor and
  the free monad over it.
* `Body.lower` — the lowering of a body at the current replication indices.
* `memH`, `Prog.run` — the memory handler and the run of a program against a handler.
* `OSet.inst?`, `Pkg.inst?` — the body of an available oracle instance; `OSet.guard?`,
  `Pkg.guard?`, `Pkg.argBinds`, `Pkg.guardOk` — its guard and whether the guard holds on the
  argument values against the memory with the draws of the first activation erased
  (`Mem.erase`) and the arguments written; `Pkg.guardOk_nil`, `Pkg.guardOk_write_init`.
* `initFold`, `Pkg.initProg` — the draws of the first activation.
* `Pkg.den`, `Pkg.game` — the denotation of a package as a context over its imports, and of a
  game as a CryptoVerif game.
* `runL`, `run_bind_ret`, `findSome?_map_option`, `Mem.erase_write` — the run of a program of a
  game from a handler state, runs of programs ending in a returned function of their result,
  `List.findSome?` of mapped options, and erasure commuting with writes.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic

/-- The end of a call with its result mapped by `f`. -/
def CvRet.map {α β : Type} (f : α → β) : CvRet α → CvRet β
  | .ret a => .ret (f a)
  | .yield => .yield
  | .abort => .abort

end CatCrypt.Crypto.CryptoVerifLogic

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open scoped ENNReal

variable {S : CvSig}

/-! ## Values and memories -/

/-- The default value: the default element of the Boolean carrier. -/
def CvSig.dfltVal (S : CvSig) : Val S := ⟨S.boolTy, default⟩

/-- A value read as a replication index: its decoding at the index type, `0` at any other
type. -/
def CvSig.valIdx (S : CvSig) (v : Val S) : ℕ :=
  if h : v.1 = S.idxTy then S.toIdx (cast (congrArg S.Car h) v.2) else 0

/-- Decoding an encoded replication index gives it back. -/
@[simp] theorem CvSig.valIdx_idxVal (S : CvSig) (n : ℕ) : S.valIdx (S.idxVal n) = n := by
  simp only [CvSig.valIdx, CvSig.idxVal, ↓reduceDIte]
  grind [cast_eq, CvSig.toIdx_ofIdx]

/-- The values of the replication indices in scope, outermost first. -/
abbrev IdxEnv := List (RepIdx × ℕ)

/-- The value of the replication index `i`: its first binding, `0` when unbound. -/
def IdxEnv.get (ι : IdxEnv) (i : RepIdx) : ℕ :=
  ((ι.find? fun b => b.1 == i).map Prod.snd).getD 0

/-- The index values of an environment: the array subscript of a definition. -/
def IdxEnv.vals (ι : IdxEnv) : List ℕ := ι.map Prod.snd

/-- The memory of a package: arrays `x[ĩ]` (undefined as `none`), the values of the cells, and
the entries of the tables. -/
structure Mem (S : CvSig) where
  /-- The arrays. -/
  arr : Var → List ℕ → Option (Val S)
  /-- The values of the cells. -/
  cell : CellId → Val S
  /-- The entries of the tables, oldest first. -/
  tbl : S.TblName → List (List (Val S))

/-- The memory with every array undefined, every cell at the default value and every table
empty. -/
def Mem.empty (S : CvSig) : Mem S := ⟨fun _ _ => none, fun _ => S.dfltVal, fun _ => []⟩

/-- The evaluation environment of a memory at the replication indices `ι`: an undefined read
gives the default value. -/
def Mem.env (m : Mem S) (ι : IdxEnv) : ExpEnv S where
  read x vs := (m.arr x (vs.map S.valIdx)).getD S.dfltVal
  defd x vs := (m.arr x (vs.map S.valIdx)).isSome
  idx := ι.get
  cell := m.cell

/-- The memory after the writes `x[ĩ] := v` of the bindings `bs`, in order. -/
def Mem.write (m : Mem S) (ĩ : List ℕ) : List (Var × Val S) → Mem S
  | [] => m
  | b :: bs => Mem.write
      { m with arr := Function.update m.arr b.1 (Function.update (m.arr b.1) ĩ (some b.2)) } ĩ bs

/-- Writes leave the arrays of the variables not written. -/
theorem Mem.write_arr_eq_of_not_mem (ĩ : List ℕ) (x : Var) :
    ∀ (bs : List (Var × Val S)) (m : Mem S), x ∉ bs.map Prod.fst →
      (m.write ĩ bs).arr x = m.arr x
  | [], _, _ => rfl
  | b :: bs, m, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [Mem.write, Mem.write_arr_eq_of_not_mem ĩ x bs _ h.2]
    simp [Function.update_of_ne h.1]

/-- A write leaves the cells. -/
@[simp] theorem Mem.write_cell (m : Mem S) (ĩ : List ℕ) (bs : List (Var × Val S)) :
    (m.write ĩ bs).cell = m.cell := by
  induction bs generalizing m with
  | nil => rfl
  | cons b bs ih => exact ih _

/-- The memory with the arrays of the variables `xs` undefined. -/
def Mem.erase (xs : List Var) (m : Mem S) : Mem S :=
  { m with arr := fun x => if x ∈ xs then fun _ => none else m.arr x }

/-- Erasing `xs`, then `ys`, is erasing `xs ++ ys`. -/
theorem Mem.erase_erase (xs ys : List Var) (m : Mem S) :
    (m.erase xs).erase ys = m.erase (xs ++ ys) := by
  simp only [Mem.erase, Mem.mk.injEq, and_true]
  funext x
  by_cases hx : x ∈ xs <;> by_cases hy : x ∈ ys <;> simp [hx, hy]

/-- Erasing the variables `xs` forgets writes of them. -/
theorem Mem.erase_write_of_mem (xs : List Var) (ĩ : List ℕ) :
    ∀ (bs : List (Var × Val S)) (m : Mem S), (∀ b ∈ bs, b.1 ∈ xs) →
      (m.write ĩ bs).erase xs = m.erase xs
  | [], _, _ => rfl
  | b :: bs, m, h => by
    rw [Mem.write, Mem.erase_write_of_mem xs ĩ bs _ fun b' hb' => h b' (by simp [hb'])]
    have hb : b.1 ∈ xs := h b (by simp)
    simp only [Mem.erase, Mem.mk.injEq, and_true]
    funext y
    by_cases hy : y = b.1
    · subst hy
      simp [hb]
    · simp [Function.update_of_ne hy]

/-! ## Patterns, `find` and tables -/

mutual

/-- The bindings of a pattern matching a value: a typed variable matches a value of its type, a
test `=M` matches the value of `M`, and `f(p̃)` matches a value of `f` at arguments of the types
`S.dom f` (a choice of them, the inverse of `f` when `f` is injective on argument lists of these
types) matched by the subpatterns; a value of `f` at no argument list of these types matches no
pattern `f(p̃)`. -/
noncomputable def Pat.matchIn (e : ExpEnv S) : Pat S → Val S → Option (List (Var × Val S))
  | .var x t, v => if v.1 = t then some [(x, v)] else none
  | .eq m, v => if m.eval e = v then some [] else none
  | .app f ps, v =>
    @dite _ (∃ args : List (Val S), args.map Sigma.fst = S.dom f ∧ S.interp f args = v)
      (Classical.propDecidable _) (fun h => Pat.matchList e ps (Classical.choose h)) fun _ => none

/-- The bindings of a list of patterns matching a list of values, componentwise. -/
noncomputable def Pat.matchList (e : ExpEnv S) :
    List (Pat S) → List (Val S) → Option (List (Var × Val S))
  | [], [] => some []
  | p :: ps, v :: vs =>
    match Pat.matchIn e p v, Pat.matchList e ps vs with
    | some b, some bs => some (b ++ bs)
    | _, _ => none
  | _, _ => none

end

/-- A pattern `f(p̃)` at a value of `f` at argument lists of the types `S.dom f`, on which `f` is
injective, matches as its subpatterns match the arguments. -/
theorem Pat.matchIn_app_of_inj (e : ExpEnv S) (f : S.Fn) (ps : List (Pat S)) (as : List (Val S))
    (has : as.map Sigma.fst = S.dom f)
    (hinj : ∀ bs : List (Val S), bs.map Sigma.fst = S.dom f → S.interp f bs = S.interp f as →
      bs = as) :
    Pat.matchIn e (.app f ps) (S.interp f as) = Pat.matchList e ps as := by
  have h : ∃ args : List (Val S), args.map Sigma.fst = S.dom f ∧
      S.interp f args = S.interp f as := ⟨as, has, rfl⟩
  rw [Pat.matchIn, dite_eq_left h, hinj _ (Classical.choose_spec h).1 (Classical.choose_spec h).2]

/-- A pattern `f(p̃)` matches no value outside the image of `f` on argument lists of the types
`S.dom f`. -/
theorem Pat.matchIn_app_of_not_mem (e : ExpEnv S) (f : S.Fn) (ps : List (Pat S)) (v : Val S)
    (hv : ¬∃ args : List (Val S), args.map Sigma.fst = S.dom f ∧ S.interp f args = v) :
    Pat.matchIn e (.app f ps) v = none := by
  rw [Pat.matchIn, dite_eq_right hv]

/-- A pattern `f(p̃)` matches no value of a symbol `g` whose image is disjoint from that of `f`. -/
theorem Pat.matchIn_app_clash (e : ExpEnv S) {f g : S.Fn} (ps : List (Pat S))
    (hfg : ∀ as bs : List (Val S), S.interp f as ≠ S.interp g bs) (vs : List (Val S)) :
    Pat.matchIn e (.app f ps) (S.interp g vs) = none :=
  Pat.matchIn_app_of_not_mem e f ps _ fun h => hfg _ vs (Classical.choose_spec h).2

/-- A list of typed variable patterns matches a list of values of their types with the bindings
of the variables to the values. -/
theorem Pat.matchList_vars_typed (e : ExpEnv S) :
    ∀ (xts : List (Var × S.Ty)) (vs : List (Val S)), vs.map Sigma.fst = xts.map Prod.snd →
      Pat.matchList e (xts.map fun xt => .var xt.1 xt.2) vs =
        some ((xts.map Prod.fst).zip vs)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | xt :: xts, v :: vs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.map_cons, Pat.matchList, Pat.matchIn, h.1, ↓reduceIte,
      Pat.matchList_vars_typed e xts vs h.2, List.zip_cons_cons, List.singleton_append]

/-- A branch condition of a `find`: the index variables with their bounds, the arrays required
to be defined, and the condition. -/
abbrev FindBr (S : CvSig) := List (Var × ParamId) × List (Var × List (Exp S)) × Exp S

/-- The branch conditions of a `find`. -/
abbrev FindQ (S : CvSig) := List (FindBr S)

variable {Imp : ImpSig S} {I : CvIface}

/-- The branch conditions of the branches of a `find`. -/
def Branches.query : Branches S Imp → FindQ S
  | .nil => []
  | .cons us defd c _ rest => (us, defd, c) :: rest.query

/-- All index tuples below the bounds `ns`, in lexicographic order. -/
def tuples : List ℕ → List (List ℕ)
  | [] => [[]]
  | n :: ns => (List.range n).flatMap fun v => (tuples ns).map (v :: ·)

/-- The candidates of a `find`: each branch number with each index tuple below its bounds. -/
def FindQ.cands (ρ : ParamVal) (q : FindQ S) : List (ℕ × List ℕ) :=
  q.zipIdx.flatMap fun bj => (tuples (bj.1.1.map fun u => ρ u.2)).map fun vs => (bj.2, vs)

/-- The bindings of the index variables `us` to the index values `vs`. -/
def findBind (us : List (Var × ParamId)) (vs : List ℕ) : List (Var × Val S) :=
  (us.zip vs).map fun uv => (uv.1.1, S.idxVal uv.2)

/-- Whether a branch condition holds at the index values `vs`: with the index variables bound to
`vs` at the current indices, the required arrays are defined and the condition is true. -/
def FindBr.holds (m : Mem S) (ι : IdxEnv) (br : FindBr S) (vs : List ℕ) : Bool :=
  let e := (m.write ι.vals (findBind br.1 vs)).env ι
  br.2.1.all (fun d => e.defd d.1 (Exp.evalList e d.2)) && decide (br.2.2.eval e = S.boolVal true)

/-- CryptoVerif's `find`: a satisfying candidate (branch number and index tuple), drawn uniformly
among the satisfying candidates, `none` when there is none. -/
noncomputable def FindQ.dist (ρ : ParamVal) (q : FindQ S) (m : Mem S) (ι : IdxEnv) :
    PMF (Option (ℕ × List ℕ)) :=
  (cvFind fun k : Fin (q.cands ρ).length =>
      match q[((q.cands ρ)[k]).1]? with
      | some br => br.holds m ι ((q.cands ρ)[k]).2
      | none => false).map
    (Option.map fun k => (q.cands ρ)[k])

/-- The bindings of the entries of the table `t` that match the patterns `ps` and satisfy the
condition `c`. -/
noncomputable def getMatches (m : Mem S) (ι : IdxEnv) (t : S.TblName) (ps : List (Pat S))
    (c : Exp S) : List (List (Var × Val S)) :=
  (m.tbl t).filterMap fun ent =>
    match Pat.matchList (m.env ι) ps ent with
    | some bs => if c.eval ((m.write ι.vals bs).env ι) = S.boolVal true then some bs else none
    | none => none

/-- CryptoVerif's `get`: the bindings of a matching entry, drawn uniformly among the matching
entries, `none` when there is none. -/
noncomputable def getDist (m : Mem S) (ι : IdxEnv) (t : S.TblName) (ps : List (Pat S))
    (c : Exp S) : PMF (Option (List (Var × Val S))) :=
  (cvFind fun _ : Fin (getMatches m ι t ps c).length => true).map
    (Option.map fun k => (getMatches m ι t ps c)[k])

/-! ## Effects and the free monad -/

variable (S Imp) in
/-- The effects of a body. -/
inductive CvOp : Type
  /-- Draw from the default distribution of `t`. -/
  | sample (t : S.Ty)
  /-- The values of terms against the memory at the indices `ι`. -/
  | read (ms : List (Exp S)) (ι : IdxEnv)
  /-- The writes `x[ĩ] := v` of the bindings `bs`. -/
  | write (ĩ : List ℕ) (bs : List (Var × Val S))
  /-- The cell `c` takes the value `v`. -/
  | setCell (c : CellId) (v : Val S)
  /-- The event `e` with arguments `vs`. -/
  | event (e : S.EvName) (vs : List (Val S))
  /-- The bindings of the pattern `p` matching `v`, against the memory at `ι`. -/
  | matchPat (p : Pat S) (v : Val S) (ι : IdxEnv)
  /-- A `find` over the branch conditions `q` at the indices `ι`. -/
  | find (q : FindQ S) (ι : IdxEnv)
  /-- Append the entry `vs` to the table `t`. -/
  | insert (t : S.TblName) (vs : List (Val S))
  /-- A `get` of the table `t` with patterns `ps` and condition `c` at the indices `ι`. -/
  | get (t : S.TblName) (ps : List (Pat S)) (c : Exp S) (ι : IdxEnv)
  /-- A call of the imported operation `q` on `vs`. -/
  | call (q : Imp.Op) (vs : List (Val S))

/-- The result type of an effect. -/
def CvOp.Res : CvOp S Imp → Type
  | .sample t => S.Car t
  | .read .. => List (Val S)
  | .write .. | .setCell .. | .event .. | .insert .. => Unit
  | .matchPat .. | .get .. => Option (List (Var × Val S))
  | .find .. => Option (ℕ × List ℕ)
  | .call .. => List (Val S)

variable (S Imp) in
/-- The polynomial functor of the effects of a body. -/
def cvEff : PFunctor.{0, 0} := ⟨CvOp S Imp, CvOp.Res⟩

variable (S Imp) in
/-- Programs: the free monad over the effects of a body. -/
abbrev Prog := PFunctor.FreeM (cvEff S Imp)

variable (S) in
/-- The outcome of a body: the end of the call with the returned values, and the site of a
`return`. -/
abbrev Out := CvRet (List (Val S)) × Option Site

/-! ## Lowering -/

/-- The index variables of the `j`-th branch of a `find`. -/
def Branches.vars (bs : Branches S Imp) (j : ℕ) : List (Var × ParamId) :=
  ((bs.query[j]?).map Prod.fst).getD []

mutual

/-- The lowering of a body at the replication indices `ι`: each instruction becomes its effects,
definitions write the arrays at the current indices, and the ends of the call are leaves. -/
noncomputable def Body.lower (ρ : ParamVal) (ι : IdxEnv) : Body S Imp → Prog S Imp (Out S)
  | .ret ms s => .liftBind (.read ms ι) fun vs => .pure (.ret vs, some s)
  | .yield => .pure (.yield, none)
  | .abort e => .liftBind (.event e []) fun _ => .pure (.abort, none)
  | .sample x t k =>
    .liftBind (.sample t) fun v => .liftBind (.write ι.vals [(x, ⟨t, v⟩)]) fun _ => k.lower ρ ι
  | .assign x m k =>
    .liftBind (.read [m] ι) fun vs =>
      .liftBind (.write ι.vals [(x, vs.headD S.dfltVal)]) fun _ => k.lower ρ ι
  | .letPat p m k₁ k₂ =>
    .liftBind (.read [m] ι) fun vs =>
      .liftBind (.matchPat p (vs.headD S.dfltVal) ι) fun r =>
        match r with
        | some bs => .liftBind (.write ι.vals bs) fun _ => k₁.lower ρ ι
        | none => k₂.lower ρ ι
  | .setCell c m k =>
    .liftBind (.read [m] ι) fun vs =>
      .liftBind (.setCell c (vs.headD S.dfltVal)) fun _ => k.lower ρ ι
  | .ite c k₁ k₂ =>
    .liftBind (.read [c] ι) fun vs =>
      if vs.headD S.dfltVal = S.boolVal true then k₁.lower ρ ι else k₂.lower ρ ι
  | .find bs k =>
    .liftBind (.find bs.query ι) fun r =>
      match r with
      | some jv =>
        .liftBind (.write ι.vals (findBind (bs.vars jv.1) jv.2)) fun _ =>
          Branches.lowerAt ρ ι bs jv.1
      | none => k.lower ρ ι
  | .event e ms k =>
    .liftBind (.read ms ι) fun vs => .liftBind (.event e vs) fun _ => k.lower ρ ι
  | .insert t ms k =>
    .liftBind (.read ms ι) fun vs => .liftBind (.insert t vs) fun _ => k.lower ρ ι
  | .get t ps c k₁ k₂ =>
    .liftBind (.get t ps c ι) fun r =>
      match r with
      | some bs => .liftBind (.write ι.vals bs) fun _ => k₁.lower ρ ι
      | none => k₂.lower ρ ι
  | .call xs q ms k =>
    .liftBind (.read ms ι) fun vs =>
      .liftBind (.call q vs) fun rs =>
        .liftBind (.write ι.vals (xs.zip rs)) fun _ => k.lower ρ ι
  | .hybrid i n b₁ b₀ => if ι.get i < ρ n then b₁.lower ρ ι else b₀.lower ρ ι

/-- The lowering of the body of the `j`-th branch of a `find`; `yield` when there is none. -/
noncomputable def Branches.lowerAt (ρ : ParamVal) (ι : IdxEnv) :
    Branches S Imp → ℕ → Prog S Imp (Out S)
  | .nil, _ => .pure (.yield, none)
  | .cons _ _ _ k _, 0 => k.lower ρ ι
  | .cons _ _ _ _ rest, n + 1 => Branches.lowerAt ρ ι rest n

end

/-! ## The memory handler -/

variable (S) in
/-- The state of the memory handler: the memory and the events of the current call. -/
abbrev HSt := Mem S × List (S.EvName × List (Val S))

/-- The memory handler: each effect as an oracle program over the memory and the events of the
call. Draws are `OracleAdv.rand`, `find` and `get` draw from `FindQ.dist` and `getDist`, and
calls of imported operations are oracle queries. -/
noncomputable def memH (ρ : ParamVal) :
    (op : CvOp S Imp) → HSt S → OracleAdv Imp.Q Imp.A (op.Res × HSt S)
  | .sample t, s => .rand (S.dist t) fun v => .ret (v, s)
  | .read ms ι, s => .ret (Exp.evalList (s.1.env ι) ms, s)
  | .write ĩ bs, s => .ret ((), (s.1.write ĩ bs, s.2))
  | .setCell c v, s => .ret ((), ({ s.1 with cell := Function.update s.1.cell c v }, s.2))
  | .event e vs, s => .ret ((), (s.1, s.2 ++ [(e, vs)]))
  | .matchPat p v ι, s => .ret (Pat.matchIn (s.1.env ι) p v, s)
  | .find q ι, s => .rand (q.dist ρ s.1 ι) fun r => .ret (r, s)
  | .insert t vs, s =>
    .ret ((), ({ s.1 with tbl := Function.update s.1.tbl t (s.1.tbl t ++ [vs]) }, s.2))
  | .get t ps c ι, s => .rand (getDist s.1 ι t ps c) fun r => .ret (r, s)
  | .call q vs, s => .query (Imp.query q vs) fun a => .ret (Imp.answer q a, s)

/-- The run of a program against a handler of its effects into oracle programs with a state. -/
def Prog.run {σ Q A : Type} (h : (op : CvOp S Imp) → σ → OracleAdv Q A (op.Res × σ))
    {α : Type} : Prog S Imp α → σ → OracleAdv Q A (α × σ)
  | .pure a, s => .ret (a, s)
  | .liftBind op k, s => (h op s).bind fun r => Prog.run h (k r.1) r.2

section Run

variable {σ Q A α : Type} (h : (op : CvOp S Imp) → σ → OracleAdv Q A (op.Res × σ))

/-- Running a returned value. -/
@[simp] theorem Prog.run_pure (a : α) (s : σ) :
    Prog.run h (.pure a : Prog S Imp α) s = .ret (a, s) := rfl

/-- Running an effect followed by a continuation. -/
@[simp] theorem Prog.run_liftBind (op : CvOp S Imp) (k : op.Res → Prog S Imp α) (s : σ) :
    Prog.run h (.liftBind op k : Prog S Imp α) s =
      (h op s).bind fun r => Prog.run h (k r.1) r.2 := rfl

end Run

/-! ## Instances, packages and games -/

/-- The instance of the oracle `o` at the remaining replication indices `ĩ` in an oracle set,
with the replication indices `ι` bound outside it: the indices bound inside, the arguments and
the body of its declaration. -/
def OSet.inst? (ρ : ParamVal) :
    OSet S Imp I → IdxEnv → I.Orc → List ℕ → Option (IdxEnv × List (Var × S.Ty) × Body S Imp)
  | .nil, _, _, _ => none
  | .par Q₁ Q₂, ι, o, ĩ => (Q₁.inst? ρ ι o ĩ).or (Q₂.inst? ρ ι o ĩ)
  | .repl i n Q, ι, o, v :: ĩ => if v < ρ n then Q.inst? ρ (ι ++ [(i, v)]) o ĩ else none
  | .repl .., _, _, [] => none
  | .decl o' xs b _, ι, o, ĩ => if o' = o ∧ ĩ = [] then some (ι, xs, b) else none

/-- The guard of the instance of the oracle `o` at the remaining replication indices `ĩ` in an
oracle set, with the replication indices `ι` bound outside it: the indices bound inside and the
guard of the declaration that `OSet.inst?` finds. -/
def OSet.guard? (ρ : ParamVal) :
    OSet S Imp I → IdxEnv → I.Orc → List ℕ → Option (IdxEnv × List (Exp S))
  | .nil, _, _, _ => none
  | .par Q₁ Q₂, ι, o, ĩ => (Q₁.guard? ρ ι o ĩ).or (Q₂.guard? ρ ι o ĩ)
  | .repl i n Q, ι, o, v :: ĩ => if v < ρ n then Q.guard? ρ (ι ++ [(i, v)]) o ĩ else none
  | .repl .., _, _, [] => none
  | .decl o' _ _ g, ι, o, ĩ => if o' = o ∧ ĩ = [] then some (ι, g) else none

/-- An oracle set has a guard for an instance exactly when it has the instance. -/
theorem OSet.guard?_isSome (ρ : ParamVal) : ∀ (Q : OSet S Imp I) (ι : IdxEnv) (o : I.Orc)
    (ĩ : List ℕ), (Q.guard? ρ ι o ĩ).isSome = (Q.inst? ρ ι o ĩ).isSome
  | .nil, _, _, _ => rfl
  | .par Q₁ Q₂, ι, o, ĩ => by
    simp only [OSet.guard?, OSet.inst?, Option.isSome_or, OSet.guard?_isSome ρ Q₁,
      OSet.guard?_isSome ρ Q₂]
  | .repl i n Q, ι, o, v :: ĩ => by
    simp only [OSet.guard?, OSet.inst?]
    split <;> simp [OSet.guard?_isSome ρ Q]
  | .repl .., _, _, [] => rfl
  | .decl o' _ _ g, ι, o, ĩ => by
    simp only [OSet.guard?, OSet.inst?]
    split <;> rfl

/-- The sites of a package: `none` for the initial oracle set, then the sites of its returns. -/
def Pkg.siteList (P : Pkg S Imp I) : List (Option Site) :=
  none :: P.sites.map fun e => some e.1

/-- Availability of oracle sets: the index environment at which the oracle set of a site was made
available, keyed by the site and the index values of the return. -/
abbrev AvailMap := Option Site → List ℕ → Option IdxEnv

/-- The instance of the oracle `o` at the replication indices `ĩ` under the availability `av`:
the first site and prefix of `ĩ` whose oracle set is available and has the instance. -/
def Pkg.inst? (ρ : ParamVal) (P : Pkg S Imp I) (av : AvailMap) (o : I.Orc) (ĩ : List ℕ) :
    Option (IdxEnv × List (Var × S.Ty) × Body S Imp) :=
  (P.siteList.flatMap fun s => ĩ.inits.map fun pre => (s, pre)).findSome? fun sp =>
    (av sp.1 sp.2).bind fun ι => (P.oset? sp.1).bind fun Q => Q.inst? ρ ι o (ĩ.drop sp.2.length)

/-- The guard of the instance of the oracle `o` at the replication indices `ĩ` under the
availability `av`, with the indices of the instance: the guard of the declaration that
`Pkg.inst?` finds. -/
def Pkg.guard? (ρ : ParamVal) (P : Pkg S Imp I) (av : AvailMap) (o : I.Orc) (ĩ : List ℕ) :
    Option (IdxEnv × List (Exp S)) :=
  (P.siteList.flatMap fun s => ĩ.inits.map fun pre => (s, pre)).findSome? fun sp =>
    (av sp.1 sp.2).bind fun ι => (P.oset? sp.1).bind fun Q => Q.guard? ρ ι o (ĩ.drop sp.2.length)

/-- Whether every term of a guard is true against the memory `m` at the indices `ι`. -/
def Mem.guardHolds (m : Mem S) (ι : IdxEnv) (g : List (Exp S)) : Bool :=
  g.all fun c => decide (c.eval (m.env ι) = S.boolVal true)

/-- The bindings of the argument variables of the instance of the oracle `o` at the replication
indices `ĩ` under the availability `av` to the values `vs`, in order; none when there is no
instance. -/
def Pkg.argBinds (ρ : ParamVal) (P : Pkg S Imp I) (av : AvailMap) (o : I.Orc) (ĩ : List ℕ)
    (vs : List (Val S)) : List (Var × Val S) :=
  match P.inst? ρ av o ĩ with
  | some (_, xs, _) => (xs.map Prod.fst).zip vs
  | none => []

/-- Whether the guard of the instance of the oracle `o` at the replication indices `ĩ` holds
against the memory `m` under the availability `av` on the argument values `vs`; false when there
is no instance. The guard reads the memory with the draws of the first activation undefined, so
that it does not depend on whether they have run, and with the arguments written at the indices
of the instance, as the call writes them. -/
def Pkg.guardOk (ρ : ParamVal) (P : Pkg S Imp I) (m : Mem S) (av : AvailMap) (o : I.Orc)
    (ĩ : List ℕ) (vs : List (Val S)) : Bool :=
  match P.guard? ρ av o ĩ with
  | some (ι, g) =>
    ((m.erase (P.init.map Prod.fst)).write ι.vals (P.argBinds ρ av o ĩ vs)).guardHolds ι g
  | none => false

/-- Without argument values, a guard is read against the memory with the draws of the first
activation erased. -/
theorem Pkg.guardOk_nil (ρ : ParamVal) (P : Pkg S Imp I) (m : Mem S) (av : AvailMap)
    (o : I.Orc) (ĩ : List ℕ) :
    P.guardOk ρ m av o ĩ [] = match P.guard? ρ av o ĩ with
      | some (ι, g) => (m.erase (P.init.map Prod.fst)).guardHolds ι g
      | none => false := by
  have h : P.argBinds ρ av o ĩ [] = [] := by
    unfold Pkg.argBinds
    split <;> simp
  simp only [Pkg.guardOk, h, Mem.write]

/-- Writes of the draws of the first activation keep whether a guard holds on given argument
values. -/
theorem Pkg.guardOk_write_init (ρ : ParamVal) (P : Pkg S Imp I) (m : Mem S) (ĩ : List ℕ)
    (bs : List (Var × Val S)) (hb : ∀ b ∈ bs, b.1 ∈ P.init.map Prod.fst) (av : AvailMap)
    (o : I.Orc) (ĩ' : List ℕ) (vs : List (Val S)) :
    P.guardOk ρ (m.write ĩ bs) av o ĩ' vs = P.guardOk ρ m av o ĩ' vs := by
  unfold Pkg.guardOk
  rw [Mem.erase_write_of_mem _ ĩ bs m hb]

/-- The initial memory of a package: its cells at their initial values, evaluated against the
empty memory. -/
def Pkg.initMem (P : Pkg S Imp I) : Mem S where
  arr _ _ := none
  cell c := match P.cells.find? (·.1 == c) with
    | some ctm => ctm.2.2.eval ((Mem.empty S).env [])
    | none => S.dfltVal
  tbl _ := []

/-- The draws of the variables `l`, each written at the empty index list, then `p`. -/
def initFold (l : List (Var × S.Ty)) (p : Prog S Imp Unit) : Prog S Imp Unit :=
  l.foldr (fun (xt : Var × S.Ty) (k : Prog S Imp Unit) =>
    .liftBind (CvOp.sample xt.2) fun (v : S.Car xt.2) =>
    .liftBind (.write [] [(xt.1, ⟨xt.2, v⟩)]) fun _ => k) p

/-- The draws of the first activation of a package, written at the empty index list. -/
def Pkg.initProg (P : Pkg S Imp I) : Prog S Imp Unit := initFold P.init (.pure ())

variable (S) in
/-- The state of the denotation of a package: the memory, the availability of oracle sets, and
whether the draws of the first activation have run. -/
structure DenSt where
  /-- The memory. -/
  mem : Mem S
  /-- The oracle sets made available, by site and index values of the return. -/
  avail : AvailMap
  /-- Whether the draws of the first activation have run. -/
  started : Bool

/-- The initial state of the denotation: the initial oracle set is available at the empty index
list. -/
def Pkg.initSt (P : Pkg S Imp I) : DenSt S where
  mem := P.initMem
  avail s pre := if s = none ∧ pre = [] then some [] else none
  started := false

/-- The state after a call of an instance at the indices `ι` that ended at the site `s?` with
the memory `m`: a `return` makes the oracle set of its site available at the indices of the
instance. -/
def DenSt.after (st : DenSt S) (ι : IdxEnv) (s? : Option Site) (m : Mem S) : DenSt S where
  mem := m
  avail := match s? with
    | some s => Function.update st.avail (some s)
        (Function.update (st.avail (some s)) ι.vals (some ι))
    | none => st.avail
  started := true

/-- The program of a call of an instance with indices `ι`, argument variables `xs` and body `b`
on the argument values `vs`: the draws of the first activation unless they have run, the writes
of the arguments, and the lowered body. -/
noncomputable def Pkg.callProg (ρ : ParamVal) (P : Pkg S Imp I) (started : Bool) (ι : IdxEnv)
    (xs : List (Var × S.Ty)) (vs : List (Val S)) (b : Body S Imp) : Prog S Imp (Out S) :=
  PFunctor.FreeM.bind (if started then .pure () else P.initProg) fun _ =>
    .liftBind (.write ι.vals ((xs.map Prod.fst).zip vs)) fun _ => b.lower ρ ι

/-- **Reference denotation of a package.** The context over the imports of `P` whose state is a
`DenSt`, whose available instances are those of `Pkg.inst?`, whose argument check is the guard
of the instance on the arguments (`Pkg.guardOk`), and whose body of an instance runs its call
program against the memory handler, decoding the result and the events by `enc`. A call whose
guard is false on its arguments is refused and leaves the state and the instance unused
(`CvGame.blocked`), so the instance can be called later. -/
noncomputable def Pkg.den (ρ : ParamVal) (enc : ExportEnc S I) (P : Pkg S Imp I) :
    CvCtx I Imp.Q Imp.A where
  State := DenSt S
  init := P.initSt
  avail st o i := (P.inst? ρ st.avail o (enc.idx o i)).isSome
  acc st o i a := P.guardOk ρ st.mem st.avail o (enc.idx o i) (enc.arg o a)
  body st o i a :=
    match P.inst? ρ st.avail o (enc.idx o i) with
    | none => .ret (st, .yield, [])
    | some (ι, xs, b) =>
      (Prog.run (memH ρ) (P.callProg ρ st.started ι xs (enc.arg o a) b) (st.mem, [])).bind
        fun r => .ret (st.after ι r.1.2 r.2.1, r.1.1.map (enc.res o),
          r.2.2.map fun ev => enc.ev ev.1 ev.2)

/-- The import oracle of a game: it has no query. -/
def noOracle (σ : Type) : σ → Empty → PMF (Empty × σ) := fun _ q => q.elim

/-- **Reference denotation of a game**: its context over the oracle without queries. -/
noncomputable abbrev Pkg.game (ρ : ParamVal) (enc : ExportEnc S I) (G : Game S I) : CvGame I :=
  (G.den ρ enc).over (noOracle Unit) ()

/-! ## Runs of programs of games -/

/-- The run of a program without imports from a handler state. -/
noncomputable def runL (ρ : ParamVal) {α : Type} (p : Prog S (ImpSig.empty S) α) (st : HSt S) :
    PMF ((α × HSt S) × Unit) :=
  OracleAdv.run (noOracle Unit) (Prog.run (memH ρ) p st) ()

/-- The run of a program followed by a returned function of its result. -/
theorem run_bind_ret {D R α β σ : Type} (O : σ → D → PMF (R × σ)) (A : OracleAdv D R α)
    (F : α → β) (st : σ) :
    OracleAdv.run O (A.bind fun r => .ret (F r)) st =
      (OracleAdv.run O A st).map fun x => (F x.1, x.2) := by
  rw [OracleAdv.run_bind]
  simp only [OracleAdv.run_ret]
  rfl

/-- `List.findSome?` of a mapped option is the map of `List.findSome?`. -/
theorem findSome?_map_option {α β γ : Type} (g : α → Option β) (h : β → γ) :
    ∀ l : List α, l.findSome? (fun a => (g a).map h) = (l.findSome? g).map h
  | [] => rfl
  | a :: l => by
    simp only [List.findSome?_cons]
    cases g a with
    | none => exact findSome?_map_option g h l
    | some b => rfl

/-- Erasing variables not written commutes with writes. -/
theorem Mem.erase_write (xs : List Var) (ĩ : List ℕ) :
    ∀ (bs : List (Var × Val S)) (m : Mem S), (∀ b ∈ bs, b.1 ∉ xs) →
      (m.write ĩ bs).erase xs = (m.erase xs).write ĩ bs
  | [], _, _ => rfl
  | b :: bs, m, h => by
    rw [Mem.write, Mem.write, Mem.erase_write xs ĩ bs _ fun b' hb' => h b' (by simp [hb'])]
    have hb : b.1 ∉ xs := h b (by simp)
    congr 1
    simp only [Mem.erase, Mem.mk.injEq, and_true]
    funext y
    by_cases hy : y = b.1
    · subst hy
      simp [hb]
    · simp [Function.update_of_ne hy]

end CatCrypt.GameLang
