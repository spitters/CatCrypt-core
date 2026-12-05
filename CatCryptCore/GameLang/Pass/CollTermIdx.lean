/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.CollTerm.Law

/-!
# Collision laws over replicated draws

The `law` term of `CollTerm` covers a `collision` statement whose draws are drawn once, at the
first activation. This module covers a statement over draws `xs` that a declaration draws under
replications, at the indices of each of its instances, and that tests may read at any index list,
for instance one found by a `find`.

**Statement.** A law `lhs = rhs` is stated with its sides closed over the variables `X` of `xs`
read at the empty index list (`Exp.lawClosed`). At a slot `ĩ` of a memory the variables of `X`
read their arrays at `ĩ` (`Mem.slotEnv`). The indexed statement (`CollTerm.LawIdxValid`) says
that fresh draws of `xs` at any slot of any memory make the sides equal with probability at most
`p`, and that the sides differ at the default values, which an undefined slot reads. The first
part follows from the statement of the `law` term (`CollTerm.LawIdxValid.of_lawValid`).

**Tests.** A test of the law at the index list `ix` is `eq(lhs[ix], rhs[ix])`, the sides with
every read of `X` placed at `ix` (`Exp.atIdx`); the check `lawIdxTest` recognises it. The result
replaces each such test by `false()` (`Body.lawIdxFalse`).

**Check.** `lawIdxCheck xs lhs rhs os P`: the variables of `xs` are distinct, are not drawn at the
first activation, and the sides are closed over them; in every declaration they are no argument,
are defined only by the consecutive draws of `xs` in order, after which the body defines none of
them (`Body.lawIdxOk`), and a declaration that defines them is one of an oracle of `os`. Reads of
the draws, by tests at any index list or by other terms, are not restricted.

**Event.** The event (`lawIdxL`) is a memory at some slot of which the two sides are equal. Every
run of a body writes arrays at the indices of its instance only (`Body.run_arr_eq`), so a call
from a memory outside the event reaches it only at the slot of its instance. Off the event a test
of the law, at whatever slot it reads, is `false()` (`evalList_lawIdxTest`), and a body and its
result have equal runs up to the event (`Body.gateEq_lawIdxFalse`, the case of
`Body.gateEq_mapTest` of `Pass/CollTerm/UpToBad.lean` at the test and the event of the law): once
the draws of a call are
made, the body defines no variable of `X`, so the event, when reached, is kept to the end of the
call. A call of a declaration that draws reaches the event with probability at most `p`, by the
statement at the slot of its instance (`Body.badLe_block`, `Body.badLe_lawIdx`); a call of any other
declaration does not reach it. Each instance is called at most once, so the probability of the
event is at most `p` times the number of instances of the oracles `os`
(`CvCtx.badBound_of_instance_over`, `Pkg.prBad_lawIdx_le`). The step is identical until bad from
states outside the event (`Pkg.realizes_sysOver_mapBody_upToBadMem_off_event`).

## Main results

* `CollTerm.LawIdxValid`, `CollTerm.LawIdxValid.of_lawValid` — the indexed statement, at the
  slots `Mem.slotEnv` of `Pass/CollTerm/Law.lean`.
* `Exp.atIdx`, `lawIdxTest`, `Body.lawIdxFalse`, `lawIdxCheck`, `simplifyLawIdx` — tests at an
  index list, the result, the check (on a body, `Body.lawIdxOk` of `Pass/CollTerm/UpToBad.lean`)
  and the pass.
* `lawIdxL`, `evalList_lawIdxTest`, `Body.gateEq_lawIdxFalse` — the event and the equal runs off
  it, by `Body.gateEq_mapTest` of `Pass/CollTerm/UpToBad.lean`.
* `Body.badLe_block`, `Body.badLe_lawIdx` — the probability that a call reaches the event.
* `Pkg.realizes_sysOver_mapBody_upToBadMem_off_event`, `CvCtx.badBound_of_instance_over` — identical
  until bad from good states, and the bound of a memory event by instances.
* `Pkg.prBad_lawIdx_le`, `Pkg.realizes_lawIdxFalse`, `simplifyLawIdx_sound_over`,
  `simplifyLawIdx_sound` — soundness over imports and on games.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig}

/-! ## Slots and the indexed statement -/

/-- **The indexed statement of a law.** Fresh draws of `xs` at any slot of any memory make the
two sides equal with probability at most `p`, and the sides differ at the default values. -/
def CollTerm.LawIdxValid (xs : List (Var × S.Ty)) (lhs rhs : Exp S) (p : ℝ≥0∞) : Prop :=
  (∀ (m : Mem S) (ĩ : List ℕ), (drawsDist xs).toOuterMeasure
      {vs | lhs.eval ((m.slotEnv ĩ).bindDraws xs vs) = rhs.eval ((m.slotEnv ĩ).bindDraws xs vs)} ≤
    p) ∧
  lhs.eval ((Mem.empty S).slotEnv []) ≠ rhs.eval ((Mem.empty S).slotEnv [])

/-- The statement of a `law` term and sides that differ at the default values give the indexed
statement. -/
theorem CollTerm.LawIdxValid.of_lawValid {xs : List (Var × S.Ty)} {lhs rhs : Exp S} {p : ℝ≥0∞}
    (h : CollTerm.LawValid xs lhs rhs p)
    (hd : lhs.eval ((Mem.empty S).slotEnv []) ≠ rhs.eval ((Mem.empty S).slotEnv [])) :
    CollTerm.LawIdxValid xs lhs rhs p :=
  ⟨fun _ _ => h _, hd⟩

/-! ## Tests at an index list -/

mutual

/-- A term with every read `y[]` of a variable `y` of `X` placed at the index list `ix`. -/
def Exp.atIdx (X : List Var) (ix : List (Exp S)) : Exp S → Exp S
  | .var y [] => if X.contains y then .var y ix else .var y []
  | .var y (m :: ms) => .var y (m :: ms)
  | .idx i => .idx i
  | .cell c => .cell c
  | .isDef y ms => .isDef y ms
  | .app f args => .app f (Exp.atIdxList X ix args)

/-- `Exp.atIdx` on every term of a list. -/
def Exp.atIdxList (X : List Var) (ix : List (Exp S)) : List (Exp S) → List (Exp S)
  | [] => []
  | e :: es => Exp.atIdx X ix e :: Exp.atIdxList X ix es

end

mutual

/-- The index list of the first read of a variable of `X` in a term. -/
def Exp.firstIdx (X : List Var) : Exp S → Option (List (Exp S))
  | .var y ix => if X.contains y then some ix else none
  | .idx _ => none
  | .cell _ => none
  | .isDef _ _ => none
  | .app _ args => Exp.firstIdxList X args

/-- `Exp.firstIdx` on a list of terms: the first one found. -/
def Exp.firstIdxList (X : List Var) : List (Exp S) → Option (List (Exp S))
  | [] => none
  | e :: es => (Exp.firstIdx X e).or (Exp.firstIdxList X es)

end

/-- **A test of a law**: a term `eq(lhs[ix], rhs[ix])`, with `ix` the index list of the first
read of `X` in its left side. -/
def lawIdxTest (sy : CollSyms S) (X : List Var) (lhs rhs : Exp S) : Exp S → Bool
  | .app f [a, b] => decide (f = sy.eqF) && match a.firstIdx X with
    | some ix => decide (a = lhs.atIdx X ix) && decide (b = rhs.atIdx X ix)
    | none => false
  | _ => false

/-- A test of a law is `eq(lhs[ix], rhs[ix])` at some index list. -/
theorem lawIdxTest_eq {sy : CollSyms S} {X : List Var} {lhs rhs m : Exp S}
    (h : lawIdxTest sy X lhs rhs m = true) :
    ∃ ix, m = .app sy.eqF [lhs.atIdx X ix, rhs.atIdx X ix] := by
  unfold lawIdxTest at h
  split at h
  · rename_i f a b
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · rename_i ix _
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨ix, by rw [h.1, h.2]⟩
    · cases h
  · cases h

/-! ## The result, the draws and the check -/

section Check

variable {Imp : ImpSig S} {I : CvIface}

/-- **The result on a body of an indexed law**: each test `z <- eq(lhs[ix], rhs[ix])` replaced by
`z <- false()`. -/
def Body.lawIdxFalse (sy : CollSyms S) (X : List Var) (lhs rhs : Exp S) :
    Body S Imp → Body S Imp :=
  Body.mapTest (lawIdxTest sy X lhs rhs) (.app sy.falseF [])

/-- `Body.lawIdxFalse` on the branches of a `find`. -/
def Branches.lawIdxFalse (sy : CollSyms S) (X : List Var) (lhs rhs : Exp S) :
    Branches S Imp → Branches S Imp :=
  Branches.mapTest (lawIdxTest sy X lhs rhs) (.app sy.falseF [])

/-- The draws of `xs`, in order, followed by `k`. -/
def drawBlock (xs : List (Var × S.Ty)) (k : Body S Imp) : Body S Imp :=
  xs.foldr (fun xt k => .sample xt.1 xt.2 k) k

/-- A body is the draws of `xs` followed by its continuation after them. -/
theorem Body.afterDraws_eq : ∀ (xs : List (Var × S.Ty)) (b k : Body S Imp),
    Body.afterDraws xs b = some k → b = drawBlock xs k
  | [], b, k, h => by simp only [Body.afterDraws, Option.some.injEq] at h; subst h; rfl
  | (x, t) :: xs, b, k, h => by
    cases b with
    | sample y u k' =>
      simp only [Body.afterDraws] at h
      split_ifs at h with hxy
      obtain ⟨rfl, rfl⟩ := hxy
      simp only [drawBlock, List.foldr_cons]
      exact congrArg _ (Body.afterDraws_eq xs k' k h)
    | _ => simp [Body.afterDraws] at h

/-- Whether every declaration of an oracle set satisfies `p` at its oracle, arguments, body and
guard. -/
def OSet.allDeclO (p : I.Orc → List (Var × S.Ty) → Body S Imp → List (Exp S) → Bool) :
    OSet S Imp I → Bool
  | .nil => true
  | .par Q₁ Q₂ => Q₁.allDeclO p && Q₂.allDeclO p
  | .repl _ _ Q => Q.allDeclO p
  | .decl o xs b g => p o xs b g

/-- Whether every declaration of a package satisfies `p` at its oracle. -/
def Pkg.allDeclO (p : I.Orc → List (Var × S.Ty) → Body S Imp → List (Exp S) → Bool)
    (P : Pkg S Imp I) : Bool :=
  P.oracles.allDeclO p && P.sites.all fun e => e.2.allDeclO p

/-- The side condition of an indexed law on a declaration of the oracle `o`: no argument is a
draw of the law, the body passes `Body.lawIdxOk`, and a body defining a draw of the law is one of
an oracle of `os`. -/
def lawIdxDeclOk (X : List Var) (xs : List (Var × S.Ty)) (os : List I.Orc) (o : I.Orc)
    (ys : List (Var × S.Ty)) (b : Body S Imp) (_ : List (Exp S)) : Bool :=
  noX X (ys.map Prod.fst) && b.lawIdxOk X xs && (decide (o ∈ os) || noX X b.defs)

/-- **The check of an indexed law**: the draws `xs` are distinct, not drawn at the first
activation, both sides are closed over them, and every declaration passes `lawIdxDeclOk`. -/
def lawIdxCheck (xs : List (Var × S.Ty)) (lhs rhs : Exp S) (os : List I.Orc) (P : Pkg S Imp I) :
    Bool :=
  decide (xs.map Prod.fst).Nodup && noX (xs.map Prod.fst) (P.init.map Prod.fst) &&
    lhs.lawClosed (xs.map Prod.fst) && rhs.lawClosed (xs.map Prod.fst) &&
    P.allDeclO (lawIdxDeclOk (xs.map Prod.fst) xs os)

/-- **The pass of an indexed law**: the package with the tests of the law replaced by `false()`
when the check accepts. -/
def simplifyLawIdx (sy : CollSyms S) (xs : List (Var × S.Ty)) (lhs rhs : Exp S)
    (os : List I.Orc) (P : Pkg S Imp I) : Option (Pkg S Imp I) :=
  if lawIdxCheck xs lhs rhs os P then
    some (P.mapBody (Body.lawIdxFalse sy (xs.map Prod.fst) lhs rhs))
  else none

end Check

/-! ## The event and the tests off it -/

section Event

open Classical in
/-- **The event of an indexed law**: at some slot of the memory the two sides are equal. -/
noncomputable def lawIdxL (lhs rhs : Exp S) (m : Mem S) : Bool :=
  decide (∃ ĩ : List ℕ, lhs.eval (m.slotEnv ĩ) = rhs.eval (m.slotEnv ĩ))

variable {X : List Var} {lhs rhs : Exp S}

/-- Off the event, the sides differ at every slot. -/
theorem lawIdxL_eq_false_iff {m : Mem S} :
    lawIdxL lhs rhs m = false ↔ ∀ ĩ, lhs.eval (m.slotEnv ĩ) ≠ rhs.eval (m.slotEnv ĩ) := by
  simp [lawIdxL]

/-- On the event, the sides are equal at some slot. -/
theorem lawIdxL_eq_true_iff {m : Mem S} :
    lawIdxL lhs rhs m = true ↔ ∃ ĩ, lhs.eval (m.slotEnv ĩ) = rhs.eval (m.slotEnv ĩ) := by
  simp [lawIdxL]

/-- The event of a law closed over `X` depends on the arrays of `X` only. -/
theorem lawIdxL_congr (hl : lhs.lawClosed X = true) (hr : rhs.lawClosed X = true) {m m' : Mem S}
    (h : ∀ y ∈ X, m.arr y = m'.arr y) : lawIdxL lhs rhs m = lawIdxL lhs rhs m' := by
  have hE : ∀ ĩ, ∀ y ∈ X, (m.slotEnv ĩ).read y [] = (m'.slotEnv ĩ).read y [] :=
    fun ĩ y hy => by simp only [Mem.slotEnv, h y hy]
  rw [Bool.eq_iff_iff, lawIdxL_eq_true_iff, lawIdxL_eq_true_iff]
  refine exists_congr fun ĩ => ?_
  rw [Exp.eval_lawClosed (hE ĩ) lhs hl, Exp.eval_lawClosed (hE ĩ) rhs hr]

/-- The initial memory of a package is outside the event of a law whose sides differ at the
default values. -/
theorem lawIdxL_initMem {Imp : ImpSig S} {I : CvIface} (hl : lhs.lawClosed X = true)
    (hr : rhs.lawClosed X = true)
    (hd : lhs.eval ((Mem.empty S).slotEnv []) ≠ rhs.eval ((Mem.empty S).slotEnv []))
    (P : Pkg S Imp I) : lawIdxL lhs rhs P.initMem = false := by
  rw [lawIdxL_eq_false_iff]
  intro ĩ
  have hE : ∀ y ∈ X, (P.initMem.slotEnv ĩ).read y [] = ((Mem.empty S).slotEnv []).read y [] :=
    fun _ _ => rfl
  rw [Exp.eval_lawClosed hE lhs hl, Exp.eval_lawClosed hE rhs hr]
  exact hd

mutual

/-- A closed term at the index list `ix` evaluates as the term in an environment reading each
variable of `X` at the values of `ix`. -/
theorem Exp.eval_atIdx (ix : List (Exp S)) {E E' : ExpEnv S}
    (hE : ∀ y ∈ X, E'.read y [] = E.read y (Exp.evalList E ix)) :
    ∀ e : Exp S, e.lawClosed X = true → (e.atIdx X ix).eval E = e.eval E'
  | .var y [], h => by
    simp only [Exp.lawClosed, List.contains_iff_mem] at h
    simp only [Exp.atIdx, List.contains_iff_mem, h, ↓reduceIte, Exp.eval, Exp.evalList]
    exact (hE y h).symm
  | .var _ (_ :: _), h => by simp [Exp.lawClosed] at h
  | .idx _, h => by simp [Exp.lawClosed] at h
  | .cell _, h => by simp [Exp.lawClosed] at h
  | .isDef _ _, h => by simp [Exp.lawClosed] at h
  | .app f args, h => by
    simp only [Exp.lawClosed] at h
    simp only [Exp.atIdx, Exp.eval, Exp.evalList_atIdx ix hE args h]

/-- `Exp.eval_atIdx` on a list of terms. -/
theorem Exp.evalList_atIdx (ix : List (Exp S)) {E E' : ExpEnv S}
    (hE : ∀ y ∈ X, E'.read y [] = E.read y (Exp.evalList E ix)) :
    ∀ es : List (Exp S), Exp.lawClosedList X es = true →
      Exp.evalList E (Exp.atIdxList X ix es) = Exp.evalList E' es
  | [], _ => rfl
  | e :: es, h => by
    simp only [Exp.lawClosedList, Bool.and_eq_true] at h
    simp only [Exp.atIdxList, Exp.evalList, Exp.eval_atIdx ix hE e h.1,
      Exp.evalList_atIdx ix hE es h.2]

end

/-- **Off the event of a law, its test at any index list is `false()`.** -/
theorem evalList_lawIdxTest {sy : CollSyms S} (hsy : sy.ValidOn lhs rhs)
    (hl : lhs.lawClosed X = true) (hr : rhs.lawClosed X = true) (m : Mem S) (ι : IdxEnv)
    (ix : List (Exp S)) (hL : lawIdxL lhs rhs m = false) :
    Exp.evalList (m.env ι) [.app sy.eqF [lhs.atIdx X ix, rhs.atIdx X ix]] =
      Exp.evalList (m.env ι) [.app sy.falseF []] := by
  set ĩ := (Exp.evalList (m.env ι) ix).map S.valIdx
  have hE : ∀ y ∈ X, (m.slotEnv ĩ).read y [] = (m.env ι).read y (Exp.evalList (m.env ι) ix) :=
    fun _ _ => rfl
  have hne := lawIdxL_eq_false_iff.1 hL ĩ
  have hq : S.interp sy.eqF [lhs.eval (m.slotEnv ĩ), rhs.eval (m.slotEnv ĩ)] = _ :=
    hsy.1 (m.slotEnv ĩ)
  simp only [Exp.evalList, Exp.eval, Exp.eval_atIdx ix hE lhs hl,
    Exp.eval_atIdx ix hE rhs hr, hq, hsy.2, hne, decide_false]

end Event

/-! ## Equal runs off the event -/

section Gate

variable {Imp : ImpSig S} {ρ : ParamVal} {X : List Var} {lhs rhs : Exp S}

/-- An effect writing no array of `X` keeps the event of a law closed over `X`. -/
theorem lawIdxL_after (hl : lhs.lawClosed X = true) (hr : rhs.lawClosed X = true)
    {op : CvOp S Imp} {s : HSt S} {r : op.Res × HSt S} (hret : (memH ρ op s).Returns r)
    (hop : ∀ y ∈ X, op.NoWr y) : lawIdxL lhs rhs r.2.1 = lawIdxL lhs rhs s.1 :=
  lawIdxL_congr hl hr fun y hy => memH_arr_noWr ρ y hret (hop y hy)

end Gate

/-! ## Facts about the check and the result -/

section CheckFacts

variable {Imp : ImpSig S} (sy : CollSyms S) {X : List Var} {lhs rhs : Exp S}

/-- The result of an indexed law keeps the definitions of a body. -/
theorem Body.defs_lawIdxFalse (b : Body S Imp) :
    (Body.lawIdxFalse sy X lhs rhs b).defs = b.defs :=
  Body.defs_mapTest _ _ b

/-- The result of an indexed law keeps the branch conditions of a `find`. -/
theorem Branches.query_lawIdxFalse :
    ∀ bs : Branches S Imp, (Branches.lawIdxFalse sy X lhs rhs bs).query = bs.query :=
  Branches.query_mapTest _ _

end CheckFacts

/-! ## The runs of a body and of its result -/

section RunsOff

variable {Imp : ImpSig S} {ρ : ParamVal} {ι : IdxEnv} (sy : CollSyms S) {X : List Var}
  {xs : List (Var × S.Ty)} {lhs rhs : Exp S}

/-- Off the event of a law, a term passing its test evaluates as `false()`. -/
theorem evalList_of_lawIdxTest (hsy : sy.ValidOn lhs rhs) (hl : lhs.lawClosed X = true)
    (hr : rhs.lawClosed X = true) (m : Mem S) (ι' : IdxEnv) (e : Exp S)
    (hm : lawIdxL lhs rhs m = false) (he : lawIdxTest sy X lhs rhs e = true) :
    Exp.evalList (m.env ι') [e] = Exp.evalList (m.env ι') [.app sy.falseF []] := by
  obtain ⟨ix, rfl⟩ := lawIdxTest_eq he
  exact evalList_lawIdxTest hsy hl hr m ι' ix hm

/-- **The runs of a body and of its result agree up to the event of the law**, from a state
off the event at a body passing the check, and from every state at a suffix of the draws of the
law followed by a body defining none of them. -/
theorem Body.gateEq_lawIdxFalse (hsy : sy.ValidOn lhs rhs) (hl : lhs.lawClosed X = true)
    (hr : rhs.lawClosed X = true) (hxs : ∀ z ∈ xs, X.contains z.1 = true) :
    ∀ (b : Body S Imp) (s : HSt S),
      (b.lawIdxOk X xs = true ∧ lawIdxL lhs rhs s.1 = false) ∨ b.drawTailOk X = true →
      GateEq ρ (lawIdxL lhs rhs) (b.lower ρ ι) ((Body.lawIdxFalse sy X lhs rhs b).lower ρ ι) s :=
  Body.gateEq_mapTest (fun _ _ => lawIdxL_congr hl hr) (evalList_of_lawIdxTest sy hsy hl hr) hxs

/-- `Body.gateEq_lawIdxFalse` on the branches of a `find`. -/
theorem Branches.gateEq_lawIdxFalse (hsy : sy.ValidOn lhs rhs) (hl : lhs.lawClosed X = true)
    (hr : rhs.lawClosed X = true) (hxs : ∀ z ∈ xs, X.contains z.1 = true) :
    ∀ (bs : Branches S Imp) (j : ℕ) (s : HSt S),
      Branches.lawIdxOk X xs bs = true ∧ lawIdxL lhs rhs s.1 = false →
      GateEq ρ (lawIdxL lhs rhs) (Branches.lowerAt ρ ι bs j)
        (Branches.lowerAt ρ ι (Branches.lawIdxFalse sy X lhs rhs bs) j) s :=
  Branches.gateEq_mapTest (fun _ _ => lawIdxL_congr hl hr) (evalList_of_lawIdxTest sy hsy hl hr)
    hxs

end RunsOff

/-! ## The probability that a call reaches the event -/

section Bad

variable {Imp : ImpSig S} {ρ : ParamVal} {ι : IdxEnv} {X : List Var} {lhs rhs : Exp S}
  {α : Type}

variable (ρ) in
/-- **A run reaches `L` with probability at most `q`** from the state `s`, when `s` is off `L`,
against every oracle. -/
def BadLe (L : Mem S → Bool) (q : ℝ≥0∞) (pr : Prog S Imp α) (s : HSt S) : Prop :=
  ∀ (τ : Type) (O : τ → Imp.Q → PMF (Imp.A × τ)) (u : τ), L s.1 = false →
    (OracleAdv.run O (Prog.run (memH ρ) pr s) u).toOuterMeasure {w | L w.1.2.1 = true} ≤ q

/-- An effect keeping `L`, followed by continuations reaching `L` with probability at most `q`
from its outcomes. -/
theorem badLe_liftBind {L : Mem S → Bool} (op : CvOp S Imp) {k : op.Res → Prog S Imp α}
    {q : ℝ≥0∞} {s : HSt S} (hpres : ∀ r, (memH ρ op s).Returns r → L r.2.1 = L s.1)
    (h : ∀ r, (memH ρ op s).Returns r → BadLe ρ L q (k r.1) r.2) :
    BadLe ρ L q (.liftBind op k) s := by
  intro τ O u hs
  rw [run_prog_liftBind, PMF.toOuterMeasure_bind_apply]
  calc ∑' x, (OracleAdv.run O (memH ρ op s) u) x *
        (OracleAdv.run O (Prog.run (memH ρ) (k x.1.1) x.1.2) x.2).toOuterMeasure
          {w | L w.1.2.1 = true}
      ≤ ∑' x, (OracleAdv.run O (memH ρ op s) u) x * q := by
        refine tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ (OracleAdv.run O (memH ρ op s) u).support
        · have hret := OracleAdv.returns_of_mem_support_run _ _ _ x hx
          gcongr
          exact h x.1 hret τ O x.2 (by rw [hpres x.1 hret, hs])
        · simp [(PMF.apply_eq_zero_iff _ _).2 hx]
    _ = q := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- A returned value is off `L` when its state is. -/
theorem badLe_pure {L : Mem S → Bool} (a : α) (q : ℝ≥0∞) (s : HSt S) :
    BadLe (Imp := Imp) ρ L q (.pure a) s := by
  intro τ O u hs
  change (OracleAdv.run O (OracleAdv.ret (a, s)) u).toOuterMeasure _ ≤ q
  rw [OracleAdv.run_ret, PMF.toOuterMeasure_pure_apply]
  simp [hs]

/-- An effect writing no array of `X` followed by continuations reaching the event with
probability at most `q`. -/
theorem badLe_liftBind_off (hl : lhs.lawClosed X = true) (hr : rhs.lawClosed X = true)
    (op : CvOp S Imp) {k : op.Res → Prog S Imp α} {q : ℝ≥0∞} {s : HSt S}
    (hop : ∀ y ∈ X, op.NoWr y)
    (h : ∀ r, (memH ρ op s).Returns r → BadLe ρ (lawIdxL lhs rhs) q (k r.1) r.2) :
    BadLe ρ (lawIdxL lhs rhs) q (.liftBind op k) s :=
  badLe_liftBind op (fun _ hret => lawIdxL_after hl hr hret hop) h

/-- A run writing no array of `X` does not reach the event. -/
theorem badLe_zero (hl : lhs.lawClosed X = true) (hr : rhs.lawClosed X = true)
    {pr : Prog S Imp α} {s : HSt S} (hp : SafeX ρ X pr s) : BadLe ρ (lawIdxL lhs rhs) 0 pr s := by
  intro τ O u hs
  refine le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2
    (Set.disjoint_left.2 fun x hx hxL => ?_))
  have hret := OracleAdv.returns_of_mem_support_run _ _ _ x hx
  have he : lawIdxL lhs rhs x.1.2.1 = lawIdxL lhs rhs s.1 :=
    lawIdxL_congr hl hr fun y hy => Prog.run_arr_noWr ρ y pr s (hp y hy) hret
  simp only [Set.mem_ofPred_eq] at hxL
  rw [he, hs] at hxL
  cases hxL

/-- A prefix writing no array of `X` followed by continuations reaching the event with
probability at most `q`. -/
theorem badLe_bind_off (hl : lhs.lawClosed X = true) (hr : rhs.lawClosed X = true)
    {γ : Type} {f : γ → Prog S Imp α} {q : ℝ≥0∞}
    (hf : ∀ a s, BadLe ρ (lawIdxL lhs rhs) q (f a) s) :
    ∀ (p : Prog S Imp γ) (s : HSt S), SafeX ρ X p s →
      BadLe ρ (lawIdxL lhs rhs) q (PFunctor.FreeM.bind p f) s := by
  intro p
  induction p with
  | pure a => exact fun s _ => hf a s
  | liftBind op k ih =>
    exact fun s hp => badLe_liftBind_off hl hr op (fun y hy => (hp y hy).1)
      fun r hret => ih r.1 r.2 fun y hy => (hp y hy).2 r hret

/-- The lowering of a block of draws is the draws at the indices of the instance. -/
theorem Body.lower_drawBlock (ι : IdxEnv) (k : Body S Imp) (l : List (Var × S.Ty)) :
    (drawBlock l k).lower ρ ι = drawsAt ι.vals l (k.lower ρ ι) := by
  induction l with
  | nil => rfl
  | cons xt l ih =>
    simp only [drawBlock, drawsAt, List.foldr_cons, Body.lower] at ih ⊢
    exact congrArg _ (funext fun v => congrArg _ (funext fun _ => ih))

/-- **The draws of a law at a slot.** After the draws of `l` at the indices of the instance,
followed by a body defining no variable of `X`, the two sides are equal at the slot of the
instance with at most the probability of their being equal over independent draws of `l`. -/
theorem Prog.toOuterMeasure_run_block_le (hl : lhs.lawClosed X = true) (hr : rhs.lawClosed X = true)
    {k : Body S Imp} (hk : noX X k.defs = true) {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) :
    ∀ (l : List (Var × S.Ty)), (l.map Prod.fst).Nodup → ∀ (s : HSt S) (u : τ),
      (OracleAdv.run O (Prog.run (memH ρ) ((drawBlock l k).lower ρ ι) s) u).toOuterMeasure
        {w | lhs.eval (w.1.2.1.slotEnv ι.vals) = rhs.eval (w.1.2.1.slotEnv ι.vals)} ≤
      (drawsDist l).toOuterMeasure {vs | lhs.eval ((s.1.slotEnv ι.vals).bindDraws l vs) =
        rhs.eval ((s.1.slotEnv ι.vals).bindDraws l vs)} := by
  intro l hnd s u
  rw [Body.lower_drawBlock]
  exact toOuterMeasure_run_drawsAt_le hl hr O ι.vals _ (fun s => safeX_lower hk s) l hnd s u

variable {xs : List (Var × S.Ty)} {p : ℝ≥0∞}

/-- **A block of draws reaches the event with at most the probability of the law.** From a
state off the event, the draws of `xs` at the indices of the instance followed by a body defining
none of them reach the event only at the slot of the instance, with probability at most `p`. -/
theorem Body.badLe_block (hl : lhs.lawClosed (xs.map Prod.fst) = true)
    (hr : rhs.lawClosed (xs.map Prod.fst) = true) (hnd : (xs.map Prod.fst).Nodup)
    (hv : CollTerm.LawIdxValid xs lhs rhs p) {k : Body S Imp}
    (hk : noX (xs.map Prod.fst) k.defs = true) (s : HSt S) :
    BadLe ρ (lawIdxL lhs rhs) p ((drawBlock xs k).lower ρ ι) s := by
  intro τ O u hs
  refine le_trans (PMF.toOuterMeasure_mono _ fun w hw => ?_)
    ((Prog.toOuterMeasure_run_block_le hl hr hk O xs hnd s u).trans (hv.1 s.1 ι.vals))
  obtain ⟨hwL, hws⟩ := hw
  have hret := OracleAdv.returns_of_mem_support_run _ _ _ w hws
  simp only [Set.mem_ofPred_eq, lawIdxL_eq_true_iff] at hwL
  obtain ⟨ĩ, hĩ⟩ := hwL
  by_cases hc : ĩ = ι.vals
  · rw [hc] at hĩ
    exact hĩ
  · exfalso
    have hagree : ∀ y ∈ xs.map Prod.fst, (w.1.2.1.slotEnv ĩ).read y [] =
        (s.1.slotEnv ĩ).read y [] := fun y _ => by
      simp only [Mem.slotEnv]
      rw [Body.run_arr_eq ρ (drawBlock xs k) ι s (o := w.1.1) (s' := w.1.2) hret y ĩ
        (Or.inr hc)]
    rw [Exp.eval_lawClosed hagree lhs hl, Exp.eval_lawClosed hagree rhs hr] at hĩ
    exact lawIdxL_eq_false_iff.1 hs ĩ hĩ

mutual

/-- **A body passing the check reaches the event with probability at most `p`** from every
state off it. -/
theorem Body.badLe_lawIdx (hl : lhs.lawClosed (xs.map Prod.fst) = true)
    (hr : rhs.lawClosed (xs.map Prod.fst) = true) (hnd : (xs.map Prod.fst).Nodup)
    (hv : CollTerm.LawIdxValid xs lhs rhs p) :
    ∀ b : Body S Imp, b.lawIdxOk (xs.map Prod.fst) xs = true → ∀ s : HSt S,
      BadLe ρ (lawIdxL lhs rhs) p (b.lower ρ ι) s
  | .ret _ _, _, _ => badLe_liftBind_off hl hr _ (fun _ _ => trivial) fun _ _ => badLe_pure _ _ _
  | .yield, _, _ => badLe_pure _ _ _
  | .abort _, _, _ =>
    badLe_liftBind_off hl hr _ (fun _ _ => trivial) fun _ _ => badLe_pure _ _ _
  | .sample y u k, h, s => by
    by_cases hy : (xs.map Prod.fst).contains y = true
    · simp only [Body.lawIdxOk, hy, ↓reduceIte] at h
      obtain ⟨k', hk', hf⟩ : ∃ k', Body.afterDraws xs (.sample y u k) = some k' ∧
          noX (xs.map Prod.fst) k'.defs = true := by
        cases h' : Body.afterDraws xs (.sample y u k) <;> simp_all
      rw [Body.afterDraws_eq xs _ _ hk']
      exact Body.badLe_block hl hr hnd hv hf s
    · simp only [Bool.not_eq_true] at hy
      simp only [Body.lawIdxOk, hy, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Body.lower]
      exact badLe_liftBind_off hl hr _ (fun _ _ => trivial) fun _ _ =>
        badLe_liftBind_off hl hr _ (noWr_write (l := [y]) (by simp [noX]; grind) (by simp))
          fun r _ => Body.badLe_lawIdx hl hr hnd hv k h r.2
  | .assign z _ k, h, s => by
    simp only [Body.lawIdxOk, Bool.and_eq_true] at h
    simp only [Body.lower]
    exact badLe_liftBind_off hl hr _ (fun _ _ => trivial) fun _ _ =>
      badLe_liftBind_off hl hr _ (noWr_write (l := [z]) (by simp [noX]; grind) (by simp))
        fun r _ => Body.badLe_lawIdx hl hr hnd hv k h.2 r.2
  | .letPat p' _ k₁ k₂, h, s => by
    simp only [Body.lawIdxOk, Bool.and_eq_true] at h
    simp only [Body.lower]
    refine badLe_liftBind_off hl hr _ (fun _ _ => trivial) fun _ _ =>
      badLe_liftBind_off hl hr _ (fun _ _ => trivial) fun r hret => ?_
    rcases r with ⟨_ | bs, s'⟩
    · exact Body.badLe_lawIdx hl hr hnd hv k₂ h.2 s'
    · have hm := Prod.mk.inj ((OracleAdv.returns_ret_iff _ _).1 hret)
      have hpv := Pat.matchIn_vars _ p' _ bs hm.1.symm
      exact badLe_liftBind_off hl hr _
        (noWr_write h.1.1 fun b hb => hpv ▸ List.mem_map_of_mem hb)
        fun r _ => Body.badLe_lawIdx hl hr hnd hv k₁ h.1.2 r.2
  | .setCell _ _ k, h, s => by
    simp only [Body.lawIdxOk] at h
    simp only [Body.lower]
    exact badLe_liftBind_off hl hr _ (fun _ _ => trivial) fun _ _ =>
      badLe_liftBind_off hl hr _ (fun _ _ => trivial) fun r _ =>
        Body.badLe_lawIdx hl hr hnd hv k h r.2
  | .event _ _ k, h, s => by
    simp only [Body.lawIdxOk] at h
    simp only [Body.lower]
    exact badLe_liftBind_off hl hr _ (fun _ _ => trivial) fun _ _ =>
      badLe_liftBind_off hl hr _ (fun _ _ => trivial) fun r _ =>
        Body.badLe_lawIdx hl hr hnd hv k h r.2
  | .insert _ _ k, h, s => by
    simp only [Body.lawIdxOk] at h
    simp only [Body.lower]
    exact badLe_liftBind_off hl hr _ (fun _ _ => trivial) fun _ _ =>
      badLe_liftBind_off hl hr _ (fun _ _ => trivial) fun r _ =>
        Body.badLe_lawIdx hl hr hnd hv k h r.2
  | .ite _ k₁ k₂, h, s => by
    simp only [Body.lawIdxOk, Bool.and_eq_true] at h
    simp only [Body.lower]
    refine badLe_liftBind_off hl hr _ (fun _ _ => trivial) fun r _ => ?_
    split_ifs
    · exact Body.badLe_lawIdx hl hr hnd hv k₁ h.1 r.2
    · exact Body.badLe_lawIdx hl hr hnd hv k₂ h.2 r.2
  | .hybrid _ _ k₁ k₂, h, s => by
    simp only [Body.lawIdxOk, Bool.and_eq_true] at h
    simp only [Body.lower]
    split_ifs
    · exact Body.badLe_lawIdx hl hr hnd hv k₁ h.1 s
    · exact Body.badLe_lawIdx hl hr hnd hv k₂ h.2 s
  | .find bs k, h, s => by
    simp only [Body.lawIdxOk, Bool.and_eq_true] at h
    simp only [Body.lower]
    refine badLe_liftBind_off hl hr _ (fun _ _ => trivial) fun r _ => ?_
    rcases r with ⟨_ | jv, s'⟩
    · exact Body.badLe_lawIdx hl hr hnd hv k h.2 s'
    · refine badLe_liftBind_off hl hr _ (noWr_write (Branches.vars_noX bs jv.1 h.1)
        fun b hb => ?_) fun r _ => Branches.badLe_lawIdx hl hr hnd hv bs jv.1 h.1 r.2
      obtain ⟨u, hu, hbu⟩ := mem_findBind hb
      rw [hbu]
      exact List.mem_map_of_mem hu
  | .get _ ps _ k₁ k₂, h, s => by
    simp only [Body.lawIdxOk, Bool.and_eq_true] at h
    simp only [Body.lower]
    refine badLe_liftBind_off hl hr _ (fun _ _ => trivial) fun r hret => ?_
    simp only [memH, OracleAdv.returns_rand_iff, OracleAdv.returns_ret_iff] at hret
    obtain ⟨o, ho, rfl⟩ := hret
    rcases o with _ | bs
    · exact Body.badLe_lawIdx hl hr hnd hv k₂ h.2 _
    · obtain ⟨ent, -, hm, -⟩ := getDist_mem_support _ _ _ _ _ _ ho
      have hpv := Pat.matchList_vars _ ps ent bs hm
      exact badLe_liftBind_off hl hr _
        (noWr_write h.1.1 fun b hb => hpv ▸ List.mem_map_of_mem hb)
        fun r _ => Body.badLe_lawIdx hl hr hnd hv k₁ h.1.2 r.2
  | .call _ _ _ k, h, s => by
    simp only [Body.lawIdxOk, Bool.and_eq_true] at h
    simp only [Body.lower]
    exact badLe_liftBind_off hl hr _ (fun _ _ => trivial) fun _ _ =>
      badLe_liftBind_off hl hr _ (fun _ _ => trivial) fun _ _ =>
        badLe_liftBind_off hl hr _ (noWr_write h.1 fun b hb => (List.of_mem_zip hb).1)
          fun r _ => Body.badLe_lawIdx hl hr hnd hv k h.2 r.2

/-- `Body.badLe_lawIdx` on the branches of a `find`. -/
theorem Branches.badLe_lawIdx (hl : lhs.lawClosed (xs.map Prod.fst) = true)
    (hr : rhs.lawClosed (xs.map Prod.fst) = true) (hnd : (xs.map Prod.fst).Nodup)
    (hv : CollTerm.LawIdxValid xs lhs rhs p) :
    ∀ (bs : Branches S Imp) (j : ℕ), Branches.lawIdxOk (xs.map Prod.fst) xs bs = true →
      ∀ s : HSt S, BadLe ρ (lawIdxL lhs rhs) p (Branches.lowerAt ρ ι bs j) s
  | .nil, _, _, _ => badLe_pure _ _ _
  | .cons _ _ _ k _, 0, h, s => by
    simp only [Branches.lawIdxOk, Bool.and_eq_true] at h
    exact Body.badLe_lawIdx hl hr hnd hv k h.1.2 s
  | .cons _ _ _ _ rest, j + 1, h, s => by
    simp only [Branches.lawIdxOk, Bool.and_eq_true] at h
    exact Branches.badLe_lawIdx hl hr hnd hv rest j h.2 s

end

end Bad

/-! ## Identical until bad from good states, and the bound by instances -/

section UpToBadOff

variable {Imp : ImpSig S} {I : CvIface} (ρ : ParamVal) (enc : ExportEnc S I)
  (L : Mem S → Bool)

/-- **The step programs up to configurations bad on the memory, from a good configuration.**
When the call programs of `P.mapBody T₁` and `P.mapBody T₂` have equal images under `gateMem L`
against `O` from every state off `L`, the step programs of the protocol of the context of
`P.mapBody T₁` and of its context with the bodies of `P.mapBody T₂` have, from a configuration
off `L`, the same distribution of outcomes whose memory is outside `L`. -/
theorem Pkg.prot_step_gateMem_off_event {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ))
    (P : Pkg S Imp I) (T₁ T₂ : Body S Imp → Body S Imp)
    (hagree : ∀ (st : DenSt S) (o : I.Orc) (i : I.Idx o) (a : I.Arg o) ι xs b u,
      L st.mem = false → P.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      (OracleAdv.run O (Prog.run (memH ρ)
          ((P.mapBody T₁).callProg ρ st.started ι xs (enc.arg o a) (T₁ b)) (st.mem, [])) u).map
          (gateMem L) =
        (OracleAdv.run O (Prog.run (memH ρ)
          ((P.mapBody T₂).callProg ρ st.started ι xs (enc.arg o a) (T₂ b)) (st.mem, [])) u).map
          (gateMem L))
    (c : CvConf ((P.mapBody T₁).den ρ enc).skel) (a : CvCall I) (u : τ)
    (hc : L c.st.mem = false) :
    (OracleAdv.run O (((P.mapBody T₁).den ρ enc).prot.step c a) u).map
        (gateBad fun c : CvConf ((P.mapBody T₁).den ρ enc).skel => L c.st.mem) =
      (OracleAdv.run O ((P.denWithBody ρ enc T₁ T₂).prot.step c a) u).map
        (gateBad fun c : CvConf ((P.mapBody T₁).den ρ enc).skel => L c.st.mem) :=
  Pkg.prot_step_gateAt ρ enc L (fun st => L st.mem) (fun _ _ _ _ => rfl)
    (fun st => L st.mem = false) O P T₁ T₂ hagree c a u hc

/-- **Identical until bad on the memory from good states, over imports.** A package and the
package with its bodies mapped by `T`, whose call programs have, against every oracle of `K` and
from every state off `L`, equal images under `gateMem L`, realize each other over `K` with bound
the probability that the run of the package reaches a configuration whose memory satisfies
`L`. -/
theorem Pkg.realizes_sysOver_mapBody_upToBadMem_off_event (P : Pkg S Imp I)
    (T : Body S Imp → Body S Imp) (K : KeyedGame Imp.Q Imp.A)
    (hagree : ∀ (k : K.Key) (st : DenSt S) (o : I.Orc) (i : I.Idx o) (a : I.Arg o) ι xs b u,
      L st.mem = false → P.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      (OracleAdv.run (K.oracle k) (Prog.run (memH ρ)
          (P.callProg ρ st.started ι xs (enc.arg o a) b) (st.mem, [])) u).map (gateMem L) =
        (OracleAdv.run (K.oracle k) (Prog.run (memH ρ)
          ((P.mapBody T).callProg ρ st.started ι xs (enc.arg o a) (T b)) (st.mem, [])) u).map
          (gateMem L)) :
    Realizes (P.sysOver ρ enc K) ((P.mapBody T).sysOver ρ enc K)
      fun _ Z => prBad (P.sysOver ρ enc K) (fun x => L x.2.1.st.mem) Z :=
  Pkg.realizes_sysOver_mapBody_upToBadAt ρ enc L (fun st => L st.mem) (fun _ _ _ _ => rfl) P T K
    hagree

end UpToBadOff

section BadBound

variable {I : CvIface} {Q A : Type}

/-- **A bound by instances on an event of the configurations, over a keyed game.** If the
initial configuration is off `bad` and every accepted step of the instance `⟨o, i⟩` of the
system of the protocol of a context over `K`, from a configuration off `bad`, reaches `bad` with
probability at most `εAt o i`, then the run of every environment reaches `bad` with probability at
most `∑' (o, i), εAt o i`. -/
theorem CvCtx.badBound_of_instance_over (C : CvCtx I Q A) (K : KeyedGame Q A)
    (bad : CvConf C.skel → Bool) (hgood : bad (C.prot.sys K).init.2.1 = false)
    (εAt : (o : I.Orc) → I.Idx o → ℝ≥0∞)
    (h : ∀ (x : Option K.Key × (CvConf C.skel × K.State)) (a : CvCall I) (hp : Heap),
      bad x.2.1 = false → C.skel.blocked x.2.1 a = false →
      prTrue (SPComp.bind ((C.prot.sys K).step x a) fun p =>
        SPComp.pure (bad p.1.2.1)) hp ≤ εAt a.1 a.2.1)
    {ζ : Type} (Z : Env (Strat ζ (CvCall I) (CvOut I)) ζ) :
    prBad (C.prot.sys K) (fun x => bad x.2.1) Z ≤
      ∑' x : (o : I.Orc) × I.Idx o, εAt x.1 x.2 := by
  let Φ : ℕ → Option K.Key × (CvConf C.skel × K.State) → ℝ≥0∞ := fun _ x =>
    ∑' y : (o : I.Orc) × I.Idx o, if x.2.1.used y.1 y.2 then 0 else εAt y.1 y.2
  let ε : ℕ → Option K.Key × (CvConf C.skel × K.State) → CvCall I → ℝ≥0∞ := fun _ x a =>
    if C.skel.blocked x.2.1 a then 0 else εAt a.1 a.2.1
  have hb := prBad_le_of_step_potential (C.prot.sys K) (fun x => bad x.2.1) Z
    (fun _ _ => True) ε Φ trivial hgood (fun _ _ _ _ _ _ _ _ _ => trivial)
    (fun k x a hp _ _ hx => by
      by_cases hbl : C.skel.blocked x.2.1 a = true
      · simp only [ε, hbl, ite_true]
        refine le_of_eq (prTrue_bind_pure_eq_zero_of_isOutcome _ _ _ fun r hr => ?_)
        rw [CvCtx.sys_step_blocked C K x a hbl r hr]
        exact hx
      · simp only [Bool.not_eq_true] at hbl
        simp only [ε, hbl, Bool.false_eq_true, ite_false]
        exact h x a hp hx hbl)
    (fun k x a _ _ _ => by
      by_cases hbl : C.skel.blocked x.2.1 a = true
      · simp [ε, hbl]
      · have hu : x.2.1.used a.1 a.2.1 = false := by
          simp only [CvGame.blocked, Bool.or_eq_true] at hbl
          simpa using fun h' => hbl (Or.inl (Or.inl (Or.inr h')))
        simp only [ε, Φ, Bool.not_eq_true] at hbl ⊢
        simp only [hbl, Bool.false_eq_true, ite_false]
        refine le_trans (le_of_eq ?_) (le_tsum _ ⟨a.1, a.2.1⟩)
        simp [hu])
    (fun k x a p _ _ _ hp _ => by
      by_cases hbl : C.skel.blocked x.2.1 a = true
      · simp only [ε, Φ, hbl, ite_true, zero_add, CvCtx.sys_step_blocked C K x a hbl p hp, le_rfl]
      · simp only [Bool.not_eq_true] at hbl
        have hu : x.2.1.used a.1 a.2.1 = false := by
          simp only [CvGame.blocked, Bool.or_eq_false_iff] at hbl
          exact hbl.1.1.2
        simp only [ε, Φ, hbl, Bool.false_eq_true, ite_false, CvCtx.sys_step_used C K x a hbl p hp,
          used_update_sigma]
        conv_rhs => rw [tsum_eq_add_tsum_ite (⟨a.1, a.2.1⟩ : (o : I.Orc) × I.Idx o)]
        simp only [hu, Bool.false_eq_true, ↓reduceIte]
        refine add_le_add le_rfl (le_of_eq (tsum_congr fun y => ?_))
        by_cases hy : y = ⟨a.1, a.2.1⟩ <;> simp [hy])
  refine hb.trans (le_of_eq ?_)
  simp [Φ, CvCtx.prot, OProt.sys, OProt.keyed, KeyedSys.lazy, CvGame.sys]

end BadBound

/-! ## Soundness of an indexed law -/

section LawIdxPkg

variable {Imp : ImpSig S} {I : CvIface} (ρ : ParamVal) (enc : ExportEnc S I)
  {xs : List (Var × S.Ty)} {lhs rhs : Exp S} {os : List I.Orc} {p : ℝ≥0∞}

/-- The instance of an oracle set all of whose declarations satisfy `p` at their oracle
satisfies `p` at the oracle of the call. -/
theorem OSet.allDeclO_inst? (q : I.Orc → List (Var × S.Ty) → Body S Imp → List (Exp S) → Bool) :
    ∀ (Q : OSet S Imp I) (ι : IdxEnv) (o : I.Orc) (ĩ : List ℕ) {ι' : IdxEnv}
      {ys : List (Var × S.Ty)} {b : Body S Imp},
    Q.allDeclO q = true → Q.inst? ρ ι o ĩ = some (ι', ys, b) → ∃ g, q o ys b g = true
  | .nil, _, _, _, _, _, _, _, h => by cases h
  | .par Q₁ Q₂, ι, o, ĩ, _, _, _, hp, h => by
    simp only [OSet.allDeclO, Bool.and_eq_true] at hp
    rw [OSet.inst?] at h
    cases h' : Q₁.inst? ρ ι o ĩ with
    | none =>
      rw [h', Option.none_or] at h
      exact OSet.allDeclO_inst? q Q₂ ι o ĩ hp.2 h
    | some r =>
      rw [h', Option.some_or] at h
      rw [h] at h'
      exact OSet.allDeclO_inst? q Q₁ ι o ĩ hp.1 h'
  | .repl i n Q, ι, o, v :: ĩ, _, _, _, hp, h => by
    rw [OSet.inst?] at h
    split at h
    · exact OSet.allDeclO_inst? q Q _ o ĩ hp h
    · cases h
  | .repl _ _ _, _, _, [], _, _, _, _, h => by cases h
  | .decl o' ys' b' g, ι, o, ĩ, _, _, _, hp, h => by
    rw [OSet.inst?] at h
    split at h
    · rename_i hc
      obtain ⟨rfl, -⟩ := hc
      cases h
      exact ⟨g, hp⟩
    · cases h

/-- The instance of a package all of whose declarations satisfy `p` at their oracle satisfies
`p` at the oracle of the call. -/
theorem Pkg.allDeclO_inst? (q : I.Orc → List (Var × S.Ty) → Body S Imp → List (Exp S) → Bool)
    (P : Pkg S Imp I) (hq : P.allDeclO q = true) {av : AvailMap} {o : I.Orc} {ĩ : List ℕ}
    {ι : IdxEnv} {ys : List (Var × S.Ty)} {b : Body S Imp}
    (h : P.inst? ρ av o ĩ = some (ι, ys, b)) : ∃ g, q o ys b g = true := by
  unfold Pkg.inst? at h
  obtain ⟨sp, -, hsp⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff] at hsp
  obtain ⟨ι₀, -, Q, hQ, hi⟩ := hsp
  refine OSet.allDeclO_inst? ρ q Q _ _ _ ?_ hi
  simp only [Pkg.allDeclO, Bool.and_eq_true, List.all_eq_true] at hq
  cases hs : sp.1 with
  | none =>
    rw [hs] at hQ
    simp only [Pkg.oset?, Option.some.injEq] at hQ
    exact hQ ▸ hq.1
  | some n =>
    rw [hs] at hQ
    simp only [Pkg.oset?, Option.map_eq_some_iff] at hQ
    obtain ⟨e, he, rfl⟩ := hQ
    exact hq.2 e (List.mem_of_find?_eq_some he)

/-- The unpacked check of an indexed law. -/
theorem lawIdxCheck_parts {P : Pkg S Imp I} (h : lawIdxCheck xs lhs rhs os P = true) :
    (xs.map Prod.fst).Nodup ∧ noX (xs.map Prod.fst) (P.init.map Prod.fst) = true ∧
      lhs.lawClosed (xs.map Prod.fst) = true ∧ rhs.lawClosed (xs.map Prod.fst) = true ∧
      P.allDeclO (lawIdxDeclOk (xs.map Prod.fst) xs os) = true := by
  simp only [lawIdxCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hnd, hi⟩, hl⟩, hr⟩, ha⟩ := h
  exact ⟨hnd, hi, hl, hr, ha⟩

variable {ρ}

/-- The draws of the first activation, when they are not variables of `X`, write no array of
`X`. -/
theorem safeX_init {X : List Var} (P : Pkg S Imp I) (hinit : noX X (P.init.map Prod.fst) = true)
    (started : Bool) (s : HSt S) :
    SafeX ρ X (if started then (.pure () : Prog S Imp Unit) else P.initProg) s := by
  intro y hy
  split
  · trivial
  · exact initFold_noWr ρ y _ s fun h => noX_iff.1 hinit y h hy

/-- **A call off the event reaches it with probability at most `p`.** -/
theorem Pkg.badLe_callProg (P : Pkg S Imp I) (hl : lhs.lawClosed (xs.map Prod.fst) = true)
    (hr : rhs.lawClosed (xs.map Prod.fst) = true) (hnd : (xs.map Prod.fst).Nodup)
    (hv : CollTerm.LawIdxValid xs lhs rhs p)
    (hinit : noX (xs.map Prod.fst) (P.init.map Prod.fst) = true) {started : Bool} {ι : IdxEnv}
    {ys : List (Var × S.Ty)} {vs : List (Val S)} {b : Body S Imp}
    (hys : noX (xs.map Prod.fst) (ys.map Prod.fst) = true)
    (hb : b.lawIdxOk (xs.map Prod.fst) xs = true) (s : HSt S) :
    BadLe ρ (lawIdxL lhs rhs) p (P.callProg ρ started ι ys vs b) s := by
  have hbody : ∀ s' : HSt S, BadLe ρ (lawIdxL lhs rhs) p (b.lower ρ ι) s' :=
    Body.badLe_lawIdx hl hr hnd hv b hb
  unfold Pkg.callProg
  refine badLe_bind_off hl hr (fun _ _ => ?_) _ s (safeX_init P hinit started s)
  exact badLe_liftBind_off hl hr _ (noWr_write hys fun bb hbb => (List.of_mem_zip hbb).1)
    fun r _ => hbody r.2

/-- **A call of a body defining no draw of the law does not reach the event.** -/
theorem Pkg.badLe_callProg_zero {X : List Var} (P : Pkg S Imp I) (hl : lhs.lawClosed X = true)
    (hr : rhs.lawClosed X = true) (hinit : noX X (P.init.map Prod.fst) = true) {started : Bool}
    {ι : IdxEnv} {ys : List (Var × S.Ty)} {vs : List (Val S)} {b : Body S Imp}
    (hys : noX X (ys.map Prod.fst) = true) (hb : noX X b.defs = true) (s : HSt S) :
    BadLe ρ (lawIdxL lhs rhs) 0 (P.callProg ρ started ι ys vs b) s := by
  unfold Pkg.callProg
  exact badLe_bind_off hl hr (fun _ s' => badLe_liftBind_off hl hr _
    (noWr_write hys fun bb hbb => (List.of_mem_zip hbb).1)
    fun r _ => badLe_zero hl hr (safeX_lower hb r.2)) _ s (safeX_init P hinit started s)

/-- **The call programs of a package and of its result agree up to the event**, from every
state off it. -/
theorem Pkg.gateEq_callProg (sy : CollSyms S) (hsy : sy.ValidOn lhs rhs) (P : Pkg S Imp I)
    (hl : lhs.lawClosed (xs.map Prod.fst) = true) (hr : rhs.lawClosed (xs.map Prod.fst) = true)
    (hinit : noX (xs.map Prod.fst) (P.init.map Prod.fst) = true) {started : Bool} {ι : IdxEnv}
    {ys : List (Var × S.Ty)} {vs : List (Val S)} {b : Body S Imp}
    (hys : noX (xs.map Prod.fst) (ys.map Prod.fst) = true)
    (hb : b.lawIdxOk (xs.map Prod.fst) xs = true) (s : HSt S)
    (hs : lawIdxL lhs rhs s.1 = false) :
    GateEq ρ (lawIdxL lhs rhs) (P.callProg ρ started ι ys vs b)
      ((P.mapBody (Body.lawIdxFalse sy (xs.map Prod.fst) lhs rhs)).callProg ρ started ι ys vs
        (Body.lawIdxFalse sy (xs.map Prod.fst) lhs rhs b)) s := by
  have hxs : ∀ z ∈ xs, (xs.map Prod.fst).contains z.1 = true := fun z hz => by
    simpa using List.mem_map_of_mem (f := Prod.fst) hz
  unfold Pkg.callProg
  have hc : ∀ m m' : Mem S, (∀ y ∈ xs.map Prod.fst, m.arr y = m'.arr y) →
      lawIdxL lhs rhs m = lawIdxL lhs rhs m' := fun _ _ => lawIdxL_congr hl hr
  exact GateEq.bind_off hc (fun _ s' hs' => GateEq.liftBind_off hc _
    (noWr_write hys fun bb hbb => (List.of_mem_zip hbb).1) hs'
    fun r _ hL => Body.gateEq_lawIdxFalse sy hsy hl hr hxs b r.2 (Or.inl ⟨hb, hL⟩))
    _ s (safeX_init P hinit started s) hs

variable (ρ)

/-- **A step reaches the event of an indexed law with probability at most `p`** when it calls
an oracle of `os`, and not at all otherwise, from a configuration off the event. -/
theorem Pkg.toOuterMeasure_step_lawIdx_le {P : Pkg S Imp I}
    (hok : lawIdxCheck xs lhs rhs os P = true) (hv : CollTerm.LawIdxValid xs lhs rhs p)
    {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) (c : CvConf (P.den ρ enc).skel) (a : CvCall I)
    (u : τ) (hc : lawIdxL lhs rhs c.st.mem = false) :
    (OracleAdv.run O ((P.den ρ enc).prot.step c a) u).toOuterMeasure
      {y | lawIdxL lhs rhs y.1.1.st.mem = true} ≤ if a.1 ∈ os then p else 0 := by
  obtain ⟨hnd, hinit, hl, hr, hall⟩ := lawIdxCheck_parts hok
  cases hb : (P.den ρ enc).skel.blocked c a with
  | true =>
    rw [CvCtx.prot_step_blocked _ c a hb, OracleAdv.run_ret, PMF.toOuterMeasure_pure_apply]
    simp [hc]
  | false =>
    obtain ⟨⟨ι, ys, b⟩, hi⟩ := Option.isSome_iff_exists.1
      (Pkg.inst?_isSome_of_unblocked ρ enc P c a hb)
    obtain ⟨g, hg⟩ := Pkg.allDeclO_inst? ρ _ P hall hi
    simp only [lawIdxDeclOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hg
    rw [Pkg.run_prot_step_inst ρ enc O P c a u hb hi, PMF.toOuterMeasure_map_apply]
    have key : (OracleAdv.run O (Prog.run (memH ρ)
        (P.callProg ρ c.st.started ι ys (enc.arg a.1 a.2.2) b) (c.st.mem, [])) u).toOuterMeasure
        {w | lawIdxL lhs rhs w.1.2.1 = true} ≤ if a.1 ∈ os then p else 0 := by
      split_ifs with ho
      · exact Pkg.badLe_callProg P hl hr hnd hv hinit hg.1.1 hg.1.2 _ τ O u hc
      · exact Pkg.badLe_callProg_zero P hl hr hinit hg.1.1 (hg.2.resolve_left ho) _ τ O u hc
    refine le_trans (le_of_eq (congrArg _ (Set.ext fun w => ?_))) key
    simp [CvGame.ans, CvGame.next, DenSt.after]

/-- **The event of an indexed law has at most `p` times the number of instances of the oracles
`os`.** -/
theorem Pkg.prBad_lawIdx_le {P : Pkg S Imp I} (hok : lawIdxCheck xs lhs rhs os P = true)
    (hv : CollTerm.LawIdxValid xs lhs rhs p) (K : KeyedGame Imp.Q Imp.A) {ζ : Type}
    (Z : Env (Strat ζ (CvCall I) (CvOut I)) ζ) :
    prBad (P.sysOver ρ enc K) (fun x => lawIdxL lhs rhs x.2.1.st.mem) Z ≤
      ∑' x : (o : I.Orc) × I.Idx o, if x.1 ∈ os then p else 0 := by
  obtain ⟨-, -, hl, hr, -⟩ := lawIdxCheck_parts hok
  exact CvCtx.badBound_of_instance_over (P.den ρ enc) K (fun c => lawIdxL lhs rhs c.st.mem)
    (lawIdxL_initMem hl hr hv.2 P) (fun o _ => if o ∈ os then p else 0)
    (fun x a h hx _ => OProt.prTrue_sys_step_le (P.den ρ enc).prot K
      (fun c => lawIdxL lhs rhs c.st.mem) x a h _ fun _ σ =>
        Pkg.toOuterMeasure_step_lawIdx_le ρ enc hok hv _ x.2.1 a σ hx) Z

/-- **Soundness of an indexed law over imports.** A package passing the check of an indexed law
valid with probability `p` and the package with the tests of the law replaced by `false()`
realize each other over every keyed game with bound `p` times the number of instances of the
oracles `os`, when `eqF` decides equality of the two sides. -/
theorem Pkg.realizes_lawIdxFalse (sy : CollSyms S) (hsy : sy.Valid) (heq : sy.EqOn lhs rhs)
    {P : Pkg S Imp I}
    (hok : lawIdxCheck xs lhs rhs os P = true) (hv : CollTerm.LawIdxValid xs lhs rhs p)
    (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P.sysOver ρ enc K)
      ((P.mapBody (Body.lawIdxFalse sy (xs.map Prod.fst) lhs rhs)).sysOver ρ enc K)
      fun _ _ => ∑' x : (o : I.Orc) × I.Idx o, if x.1 ∈ os then p else 0 := by
  obtain ⟨-, hinit, hl, hr, hall⟩ := lawIdxCheck_parts hok
  intro ζ
  refine (Pkg.realizes_sysOver_mapBody_upToBadMem_off_event ρ enc (lawIdxL lhs rhs) P _ K
    (fun k st o i a ι ys b u hst hi => ?_) ζ).mono fun Z => Pkg.prBad_lawIdx_le ρ enc hok hv K Z
  obtain ⟨g, hg⟩ := Pkg.allDeclO_inst? ρ _ P hall hi
  simp only [lawIdxDeclOk, Bool.and_eq_true] at hg
  exact Pkg.gateEq_callProg sy ⟨heq, hsy.2⟩ P hl hr hinit hg.1.1 hg.1.2 (st.mem, []) hst _
    (K.oracle k) u

/-- **Soundness of the pass of an indexed law over imports.** -/
theorem simplifyLawIdx_sound_over (sy : CollSyms S) (hsy : sy.Valid) (heq : sy.EqOn lhs rhs)
    (hv : CollTerm.LawIdxValid xs lhs rhs p) {P P' : Pkg S Imp I}
    (h : simplifyLawIdx sy xs lhs rhs os P = some P') (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K)
      fun _ _ => ∑' x : (o : I.Orc) × I.Idx o, if x.1 ∈ os then p else 0 := by
  simp only [simplifyLawIdx] at h
  split_ifs at h with hok
  cases h
  exact Pkg.realizes_lawIdxFalse ρ enc sy hsy heq hok hv K

/-- **Soundness of the pass of an indexed law on games.** -/
theorem simplifyLawIdx_sound (sy : CollSyms S) (hsy : sy.Valid) (heq : sy.EqOn lhs rhs)
    (hv : CollTerm.LawIdxValid xs lhs rhs p) {G G' : Game S I}
    (h : simplifyLawIdx sy xs lhs rhs os G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys
      fun _ _ => ∑' x : (o : I.Orc) × I.Idx o, if x.1 ∈ os then p else 0 := by
  have h₁ := Pkg.toGame_den ρ enc G emptyImpKeyed
  have h₂ := simplifyLawIdx_sound_over ρ enc sy hsy heq hv h emptyImpKeyed
  have h₃ := Pkg.toGame_den ρ enc G' emptyImpKeyed
  rw [Pkg.toGame_game] at h₁ h₃
  intro ζ
  simpa using ((h₁ ζ).symm.triangle (h₂ ζ)).triangle (h₃ ζ)

end LawIdxPkg

end CatCrypt.GameLang

