/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.DefFact
public import CatCryptCore.GameLang.TypeSound
public import CatCryptCore.GameLang.SigMapPass
public import CatCryptCore.GameLang.Pass.SimplifyDefMapSig
public import CatCryptCore.GameLang.Pass.EraseOver
public import CatCryptCore.GameLang.Pass.GameOfOver
public import CatCryptCore.GameLang.SeedInv

/-!
# `removeAssignArg`: an assignment whose reads at other indices are replaced

CryptoVerif's `remove_assign` of a definition `x <- M`, at the indices `is` of the first
declaration defining `x`, whose term `M` reads arguments and variables defined before it at a
prefix `js` of `is` (none for a closed term): every read `x[ix]`, at the current indices or at
other ones, in particular in the condition of a `find` at the indices it finds, becomes `M` with
`ix` for `is` (`rrSubst`, core `Pass/RemoveAssignRepl.lean`); a branch of a `find` requiring
`x[ix]` also requires the variables of `M` at the prefix of `ix` of the length of `js`
(`raDefd`). The definition is then removed (`dropDead`), or kept with a closed term `c` in place
of `M` when tests of the definedness of `x` remain.

The invariant (`RaInv`): every defined cell `x[w]` holds the value of `M` at the indices `w`, and
the variables of `M` are defined at the prefix of `w` of the length of `js`. The check
(`Body.argOk`) keeps it along a call: a variable of `M` is written only under the indices `js`
and while `x` is undefined at every extension of the current indices (the flag `xm`, false until
`x` is written); `x` is written only by `x <- M` under the indices `is`, where the variables of
`M` are defined since the term is read (`CvOp.ReadsDefd`, from `Pkg.den_readsDefd`). A read of
`x` in the condition of a `find` is at the indices of a required array `x[ix]` of its branch, or
at the current indices after `x <- M` on the path (`Exp.xCov`). Along the system of the game the
invariant holds with the configuration invariant `Pkg.ConfInv` (core `GameLang/ConfInv.lean`): an
instance whose call writes a variable of `M` finds `x` undefined at the extensions of its
indices, since that variable is undefined at them.

Before `dropDead`, a branch requiring both `x[ix]` and `z[ix]` for a variable `z` defined only
where `x` is loses the requirement of `x[ix]`, as CryptoVerif drops `x` from the defined
conditions it removes (`dropT`). The property of `z` is `XImp`: it holds between the calls when
every path of a declaration that writes `z` at its indices writes `x` there before it ends
(`Pkg.evOk`); a declaration writing `z` keeps its requirement of `x`.

The simulation relates the memory of the game to the memory with the values of `x` replaced by the
value of the closed term (`raMap`), or to the same memory when the definition stays `x <- M`.

The soundness theorems are stated for a package with imports, over every keyed game of its
imports. The pass reads `x` at indices other than the current ones, so its invariant `RaInv` is
kept by a call only at an unused instance, whose arguments and definitions are undefined: the
invariant of seeds and memories `Pkg.SeedInv` (`GameLang/SeedInv.lean`) gives this, and
`Pkg.realizes_sysOver_mapBody_conf` (core `Pass/OverImportsConf.lean`) asks the simulation only
there. The game form follows by `Pkg.realizes_game_of_over`.

## Main definitions

* `raDefd`, `Body.raS`, `Branches.raS` — the substituted bodies.
* `Exp.xCov`, `Body.argOk`, `Branches.argOk`, `Pkg.argOk` — the check.
* `RaInv`, `RaSt`, `raMap` — the invariant, the state of a call, the map of memories.
* `dropXDefd`, `Body.dropX`, `dropT`, `XImp` — the dropped requirements of `x` and their
  invariant.
* `Body.evOk`, `Pkg.evOk`, `EvSt` — the check that a variable is defined only where `x` is.
* `Pkg.defCur`, `readIx`, `Body.xWits` — the indices of the definition, of the reads of `M`, and
  the candidates for the dropped requirements.
* `removeAssignArg`, `PassCert.removeAssignArg`, `Step.removeAssignArg` — the pass, its
  certificate and its step.

## Main results

* `Exp.eval_raS`, `FindBr.holds_raS`, `FindQ.dist_raS` — the substituted terms and finds.
* `Body.simOver_raS`, `Body.lower_raSt` — the simulation of a body against an oracle and the
  invariant over its runs.
* `Pkg.simOver_callProg_raS`, `Pkg.raInv_step_over`, `Pkg.realizes_sysOver_raS` — a call, the
  invariant along an activation, and the realization by the substituted bodies over imports.
* `Body.simOver_dropX`, `Body.evPost`, `Pkg.xImp_step_over`, `Pkg.realizes_sysOver_dropX` — the
  bodies with the dropped requirements, the check `Body.evOk`, `XImp` along an activation, and the
  realization over imports.
* `removeAssignArg_sound_over`, `removeAssignArg_sound_over_all` — soundness over imports at
  distance `0` with the definition kept, and in both forms.
* `removeAssignArg_sound` — soundness on games at bound `0`, under properties of the encoding
  only.
* `removeAssignArg_mapSig`, `Step.mapsTo_removeAssignArg` — the pass along a signature map.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## The substituted bodies -/

/-- The required arrays of a branch preceded, for each required `x[ix]`, by the arrays of `V` at
the first `n` index terms of `ix`, in the order of CryptoVerif's defined conditions. -/
def raDefd (x : Var) (V : List Var) (n : ℕ) (defd : List (Var × List (Exp S))) :
    List (Var × List (Exp S)) :=
  (defd.flatMap fun d => if d.1 = x then V.map (fun z => (z, d.2.take n)) else []) ++ defd

mutual

/-- A body with `σ` substituted for the array reads of its terms, the required arrays `x[ix]` of
its branches preceded by the arrays of `V` at the first `n` index terms of `ix`, and the
definitions of `x` with the term `K`. Patterns and the conditions of `get` are kept. -/
def Body.raS (x : Var) (σ : Var → List (Exp S) → Exp S) (V : List Var) (n : ℕ) (K : Exp S) :
    Body S Imp → Body S Imp
  | .ret ms s => .ret (Exp.substList σ .idx ms) s
  | .yield => .yield
  | .abort e => .abort e
  | .sample y t k => .sample y t (k.raS x σ V n K)
  | .assign y m k =>
    if y = x then .assign x K (k.raS x σ V n K) else .assign y (m.subst σ .idx) (k.raS x σ V n K)
  | .letPat p m k₁ k₂ => .letPat p (m.subst σ .idx) (k₁.raS x σ V n K) (k₂.raS x σ V n K)
  | .setCell c m k => .setCell c (m.subst σ .idx) (k.raS x σ V n K)
  | .ite c k₁ k₂ => .ite (c.subst σ .idx) (k₁.raS x σ V n K) (k₂.raS x σ V n K)
  | .find bs k => .find (Branches.raS x σ V n K bs) (k.raS x σ V n K)
  | .event e ms k => .event e (Exp.substList σ .idx ms) (k.raS x σ V n K)
  | .insert t ms k => .insert t (Exp.substList σ .idx ms) (k.raS x σ V n K)
  | .get t ps c k₁ k₂ => .get t ps c (k₁.raS x σ V n K) (k₂.raS x σ V n K)
  | .call xs q ms k => .call xs q (Exp.substList σ .idx ms) (k.raS x σ V n K)
  | .hybrid i p b₁ b₀ => .hybrid i p (b₁.raS x σ V n K) (b₀.raS x σ V n K)

/-- `Body.raS` in the branches of a `find`, with the substitution in their conditions. -/
def Branches.raS (x : Var) (σ : Var → List (Exp S) → Exp S) (V : List Var) (n : ℕ) (K : Exp S) :
    Branches S Imp → Branches S Imp
  | .nil => .nil
  | .cons us defd c k rest =>
    .cons us (raDefd x V n defd) (c.subst σ .idx) (k.raS x σ V n K)
      (Branches.raS x σ V n K rest)

end

/-- `Branches.raS` maps the branch conditions. -/
theorem Branches.query_raS (x : Var) (σ : Var → List (Exp S) → Exp S) (V : List Var) (n : ℕ)
    (K : Exp S) : ∀ bs : Branches S Imp, (Branches.raS x σ V n K bs).query =
      bs.query.map fun br => (br.1, raDefd x V n br.2.1, br.2.2.subst σ .idx)
  | .nil => rfl
  | .cons us defd c k rest => by
    rw [Branches.raS, Branches.query, Branches.query, Branches.query_raS x σ V n K rest]
    rfl

/-- `Branches.raS` keeps the index variables of the branches. -/
theorem Branches.vars_raS (x : Var) (σ : Var → List (Exp S) → Exp S) (V : List Var) (n : ℕ)
    (K : Exp S) (bs : Branches S Imp) (j : ℕ) :
    (Branches.raS x σ V n K bs).vars j = bs.vars j := by
  unfold Branches.vars
  rw [Branches.query_raS, List.getElem?_map]
  cases bs.query[j]? <;> rfl

/-! ## The check -/

mutual

/-- Whether every read `x[ix]` of a term is at index terms `ix` of `D`. -/
def Exp.xCov (x : Var) (D : List (List (Exp S))) : Exp S → Bool
  | .var y ix => Exp.xCovList x D ix && (y != x || decide (ix ∈ D))
  | .idx _ => true
  | .cell _ => true
  | .isDef _ ix => Exp.xCovList x D ix
  | .app _ args => Exp.xCovList x D args

/-- `Exp.xCov` on a list of terms. -/
def Exp.xCovList (x : Var) (D : List (List (Exp S))) : List (Exp S) → Bool
  | [] => true
  | m :: ms => m.xCov x D && Exp.xCovList x D ms

end

/-- The index terms at which a branch requires `x`. -/
def defdIx (x : Var) (defd : List (Var × List (Exp S))) : List (List (Exp S)) :=
  defd.filterMap fun d => if d.1 = x then some d.2 else none

/-- The check of a write of the variables `Y`: none is `x`, and one of `V` only under the indices
`js` of the reads of `M` while `x` is undefined at every cell extending the current indices. -/
def argW (x : Var) (V Y : List Var) (atJs xm : Bool) : Bool :=
  !Y.contains x && (!Y.any V.contains || (atJs && !xm))

mutual

/-- **The check of `removeAssignArg` in a body** under replication indices that are the indices
`is` of the definition when `atIs` and the indices `js` at which `M` reads when `atJs`, with the
flag `xm` (`x` may be defined at a cell extending the current indices) and the variables `K`
defined at the current indices. Every read of `x` has as many indices as `is`; `x` is defined only
by `x <- M` under `is`; a variable of `V` is written only under `js` while `x` is undefined at
every cell extending the current indices (`argW`); the reads of `x` in the condition of a `find`
are covered (`Branches.argOk`); `x` occurs in no pattern and no `get`. -/
def Body.argOk (x : Var) (M : Exp S) (V : List Var) (is : List RepIdx) (atIs atJs : Bool) :
    Bool → List Var → Body S Imp → Bool
  | _, _, .ret ms _ => Exp.xLenList x is.length ms
  | _, _, .yield => true
  | _, _, .abort _ => true
  | xm, K, .sample y _ k => argW x V [y] atJs xm && k.argOk x M V is atIs atJs xm (y :: K)
  | xm, K, .assign y m k =>
    if y = x then decide (m = M) && atIs && k.argOk x M V is atIs atJs true (x :: K)
    else m.xLen x is.length && argW x V [y] atJs xm && k.argOk x M V is atIs atJs xm (y :: K)
  | xm, K, .letPat p m k₁ k₂ =>
    !p.occurs x && argW x V p.vars atJs xm && m.xLen x is.length &&
      k₁.argOk x M V is atIs atJs xm (p.vars ++ K) && k₂.argOk x M V is atIs atJs xm K
  | xm, K, .setCell _ m k => m.xLen x is.length && k.argOk x M V is atIs atJs xm K
  | xm, K, .ite c k₁ k₂ =>
    c.xLen x is.length && k₁.argOk x M V is atIs atJs xm K && k₂.argOk x M V is atIs atJs xm K
  | xm, K, .find bs k =>
    Branches.argOk x M V is atIs atJs xm K bs && k.argOk x M V is atIs atJs xm K
  | xm, K, .event _ ms k => Exp.xLenList x is.length ms && k.argOk x M V is atIs atJs xm K
  | xm, K, .insert _ ms k => Exp.xLenList x is.length ms && k.argOk x M V is atIs atJs xm K
  | xm, K, .get _ ps c k₁ k₂ =>
    !ps.any (Pat.occurs x) && !c.occurs x && argW x V (Pat.varsList ps) atJs xm &&
      k₁.argOk x M V is atIs atJs xm (Pat.varsList ps ++ K) && k₂.argOk x M V is atIs atJs xm K
  | xm, K, .call xs _ ms k =>
    !xs.contains x && !xs.any V.contains && Exp.xLenList x is.length ms &&
      k.argOk x M V is atIs atJs xm K
  | xm, K, .hybrid _ _ b₁ b₀ =>
    b₁.argOk x M V is atIs atJs xm K && b₀.argOk x M V is atIs atJs xm K

/-- The check of `removeAssignArg` in the branches of a `find`: the index variables are neither
`x` nor variables of `V`, the required arrays are read at index terms without `x`, and every read
of `x` in a condition is at the indices of a required `x[ix]` of the branch or at the current
indices after `x` on the path. -/
def Branches.argOk (x : Var) (M : Exp S) (V : List Var) (is : List RepIdx) (atIs atJs : Bool)
    (xm : Bool) (K : List Var) : Branches S Imp → Bool
  | .nil => true
  | .cons us defd c k rest =>
    !us.any (·.1 == x) && !us.any (fun u => V.contains u.1) &&
      defd.all (fun d => !Exp.occursList x d.2) && c.xLen x is.length &&
      c.xCov x (defdIx x defd ++ if atIs && K.contains x then [is.map Exp.idx] else []) &&
      k.argOk x M V is atIs atJs xm (us.map Prod.fst ++ K) &&
      Branches.argOk x M V is atIs atJs xm K rest

end

/-- **The check of `removeAssignArg` in a package**: at every declaration with its replication
indices, `x` is no argument, a declaration whose arguments or definitions meet `V` is under the
indices `js`, and the body passes `Body.argOk` from its arguments, with `x` undefined at every cell
extending the indices of the call at the start when the call writes a variable of `V`. -/
def Pkg.argOk (x : Var) (M : Exp S) (V : List Var) (is js : List RepIdx) (P : Pkg S Imp I) :
    Bool :=
  P.declCurs.all fun dc =>
    !(dc.1.2.1.map Prod.fst).contains x &&
      (!(dc.1.2.1.map Prod.fst ++ dc.1.2.2.defs).any V.contains || decide (dc.2 = js)) &&
      dc.1.2.2.argOk x M V is (decide (dc.2 = is)) (decide (dc.2 = js))
        (!(dc.1.2.1.map Prod.fst ++ dc.1.2.2.defs).any V.contains) (dc.1.2.1.map Prod.fst)

mutual

/-- Whether a term is closed: function symbols applied to closed terms. -/
def Exp.closedB : Exp S → Bool
  | .app _ args => Exp.closedBList args
  | _ => false

/-- `Exp.closedB` on a list of terms. -/
def Exp.closedBList : List (Exp S) → Bool
  | [] => true
  | m :: ms => m.closedB && Exp.closedBList ms

end

mutual

/-- A closed term has the same value at every environment. -/
theorem Exp.eval_closed (e e' : ExpEnv S) : ∀ m : Exp S, m.closedB = true → m.eval e = m.eval e'
  | .app f args, h => by
    rw [Exp.eval, Exp.eval, Exp.evalList_closed e e' args (by simpa only [Exp.closedB] using h)]
  | .var _ _, h => by simp [Exp.closedB] at h
  | .idx _, h => by simp [Exp.closedB] at h
  | .cell _, h => by simp [Exp.closedB] at h
  | .isDef _ _, h => by simp [Exp.closedB] at h

/-- `Exp.eval_closed` on lists of terms. -/
theorem Exp.evalList_closed (e e' : ExpEnv S) :
    ∀ ms : List (Exp S), Exp.closedBList ms = true → Exp.evalList e ms = Exp.evalList e' ms
  | [], _ => rfl
  | m :: ms, h => by
    simp only [Exp.closedBList, Bool.and_eq_true] at h
    rw [Exp.evalList, Exp.evalList, Exp.eval_closed e e' m h.1, Exp.evalList_closed e e' ms h.2]

end

/-! ## The map of memories -/

/-- The memory with the values of `x` replaced by `v` where defined, or the memory itself. -/
def raMap (x : Var) : Option (Val S) → Mem S → Mem S
  | none, m => m
  | some v, m =>
    { m with arr := fun y => if y = x then (fun l => (m.arr x l).map fun _ => v) else m.arr y }

section RaMap

variable (x : Var) (cv : Option (Val S))

/-- The map keeps the arrays other than `x`. -/
theorem raMap_arr_ne (m : Mem S) {y : Var} (h : y ≠ x) : (raMap x cv m).arr y = m.arr y := by
  cases cv <;> simp [raMap, h]

/-- The map keeps the definedness of `x`. -/
theorem raMap_isSome (m : Mem S) (w : List ℕ) :
    ((raMap x cv m).arr x w).isSome = (m.arr x w).isSome := by
  cases cv <;> simp [raMap]

/-- The map keeps the cells. -/
theorem raMap_cell (m : Mem S) : (raMap x cv m).cell = m.cell := by
  cases cv <;> rfl

/-- The map keeps the tables. -/
theorem raMap_tbl (m : Mem S) : (raMap x cv m).tbl = m.tbl := by
  cases cv <;> rfl

/-- A write of another variable commutes with the map. -/
theorem raMap_write_ne (m : Mem S) (ĩ : List ℕ) (y : Var) (v : Val S) (h : y ≠ x) :
    raMap x cv (m.write ĩ [(y, v)]) = (raMap x cv m).write ĩ [(y, v)] := by
  cases cv with
  | none => rfl
  | some c =>
    cases m
    simp only [Mem.write, raMap, Mem.mk.injEq, and_true]
    funext z
    by_cases hz : z = x
    · subst z
      simp [Function.update_of_ne (Ne.symm h)]
    · by_cases hzy : z = y
      · subst z
        simp [hz]
      · simp [hz, Function.update_of_ne hzy]

/-- Writes of other variables commute with the map. -/
theorem raMap_write (ĩ : List ℕ) :
    ∀ (bs : List (Var × Val S)) (m : Mem S), (∀ b ∈ bs, b.1 ≠ x) →
      raMap x cv (m.write ĩ bs) = (raMap x cv m).write ĩ bs
  | [], _, _ => rfl
  | b :: bs, m, h => by
    rw [show b :: bs = [b] ++ bs from rfl, Mem.write_append, Mem.write_append,
      raMap_write ĩ bs _ fun b' hb' => h b' (by simp [hb']),
      raMap_write_ne x cv m ĩ b.1 b.2 (h b (by simp))]

/-- A write of `x` is the write of its image under the map. -/
theorem raMap_write_self (m : Mem S) (ĩ : List ℕ) (v : Val S) :
    raMap x cv (m.write ĩ [(x, v)]) = (raMap x cv m).write ĩ [(x, cv.getD v)] := by
  cases cv with
  | none => rfl
  | some c =>
    cases m
    simp only [Mem.write, raMap, Mem.mk.injEq, and_true, Option.getD_some]
    funext z
    by_cases hz : z = x
    · subst z
      funext l
      by_cases hl : l = ĩ
      · subst l
        simp
      · simp [Function.update_of_ne hl]
    · simp [hz]

/-- The memory before the first call is its own image. -/
theorem raMap_initMem (P : Pkg S Imp I) : raMap x cv P.initMem = P.initMem := by
  cases cv with
  | none => rfl
  | some c =>
    simp only [raMap]
    congr
    funext y
    split_ifs <;> rfl

/-- The map and the memory agree after erasing `x`. -/
theorem raMap_erase (m : Mem S) : (raMap x cv m).erase [x] = m.erase [x] := by
  cases cv with
  | none => rfl
  | some c =>
    simp only [raMap, Mem.erase]
    congr 1
    funext y
    split_ifs <;> simp_all

end RaMap

/-! ## Values of substituted terms -/

mutual

/-- The reads of `x` of a term are defined at the environment. -/
def Exp.DefdX (x : Var) (e : ExpEnv S) : Exp S → Prop
  | .var y ix => Exp.DefdXList x e ix ∧ (y = x → e.defd y (Exp.evalList e ix) = true)
  | .idx _ => True
  | .cell _ => True
  | .isDef _ ix => Exp.DefdXList x e ix
  | .app _ args => Exp.DefdXList x e args

/-- `Exp.DefdX` on every term of a list. -/
def Exp.DefdXList (x : Var) (e : ExpEnv S) : List (Exp S) → Prop
  | [] => True
  | m :: ms => Exp.DefdX x e m ∧ Exp.DefdXList x e ms

end

mutual

/-- A term whose reads are defined has its reads of `x` defined. -/
theorem Exp.defdX_of_defd (x : Var) {e : ExpEnv S} : ∀ m : Exp S, m.Defd e → m.DefdX x e
  | .var _ ix, h => ⟨Exp.defdXList_of_defd x ix h.1, fun _ => h.2⟩
  | .idx _, _ => trivial
  | .cell _, _ => trivial
  | .isDef _ ix, h => Exp.defdXList_of_defd x ix h
  | .app _ args, h => Exp.defdXList_of_defd x args h

/-- `Exp.defdX_of_defd` on lists of terms. -/
theorem Exp.defdXList_of_defd (x : Var) {e : ExpEnv S} :
    ∀ ms : List (Exp S), Exp.DefdList e ms → Exp.DefdXList x e ms
  | [], _ => trivial
  | m :: ms, h => ⟨Exp.defdX_of_defd x m h.1, Exp.defdXList_of_defd x ms h.2⟩

end

mutual

/-- A term whose reads of `x` are at index terms where `x` is defined has its reads of `x`
defined. -/
theorem Exp.defdX_of_xCov {x : Var} {e : ExpEnv S} {D : List (List (Exp S))}
    (hD : ∀ ix ∈ D, e.defd x (Exp.evalList e ix) = true) :
    ∀ m : Exp S, m.xCov x D = true → m.DefdX x e
  | .var y ix, h => by
    simp only [Exp.xCov, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq] at h
    refine ⟨Exp.defdXList_of_xCov hD ix h.1, fun hy => ?_⟩
    rcases h.2 with hne | hm
    · exact absurd hy hne
    · subst hy
      exact hD ix hm
  | .idx _, _ => trivial
  | .cell _, _ => trivial
  | .isDef _ ix, h => Exp.defdXList_of_xCov hD ix (by simpa only [Exp.xCov] using h)
  | .app _ args, h => Exp.defdXList_of_xCov hD args (by simpa only [Exp.xCov] using h)

/-- `Exp.defdX_of_xCov` on lists of terms. -/
theorem Exp.defdXList_of_xCov {x : Var} {e : ExpEnv S} {D : List (List (Exp S))}
    (hD : ∀ ix ∈ D, e.defd x (Exp.evalList e ix) = true) :
    ∀ ms : List (Exp S), Exp.xCovList x D ms = true → Exp.DefdXList x e ms
  | [], _ => trivial
  | m :: ms, h => by
    simp only [Exp.xCovList, Bool.and_eq_true] at h
    exact ⟨Exp.defdX_of_xCov hD m h.1, Exp.defdXList_of_xCov hD ms h.2⟩

end

/-! ## Terms reading at a prefix of the indices -/

/-- The substitution of `ix` for distinct indices `js ++ t` maps the index terms of `js` to the
first index terms of `ix`. -/
theorem map_idxLookup_append : ∀ (js t : List RepIdx) (ix : List (Exp S)), (js ++ t).Nodup →
    (js ++ t).length = ix.length → js.map (idxLookup (js ++ t) ix) = ix.take js.length
  | [], _, _, _, _ => rfl
  | j :: js, t, m :: ix, hn, hl => by
    rw [List.cons_append, List.nodup_cons] at hn
    have hrest : js.map (idxLookup (j :: (js ++ t)) (m :: ix)) = js.map (idxLookup (js ++ t) ix) :=
      List.map_congr_left fun i hi => by
        have hji : (i == j) = false := by
          simp only [beq_eq_false_iff_ne]
          rintro rfl
          exact hn.1 (List.mem_append_left _ hi)
        simp [idxLookup, List.lookup, hji]
    have ih := map_idxLookup_append js t ix hn.2 (by simpa using hl)
    simp [idxLookup, ← ih, ← hrest]
  | _ :: _, _, [], _, hl => by simp at hl

/-- The substitution of `ix` for distinct indices `is` maps the index terms of a prefix `js` of
`is` to the first index terms of `ix`. -/
theorem map_idxLookup_prefix {is js : List RepIdx} (ix : List (Exp S)) (hjs : js <+: is)
    (hn : is.Nodup) (hl : is.length = ix.length) :
    js.map (idxLookup is ix) = ix.take js.length := by
  obtain ⟨t, rfl⟩ := hjs
  exact map_idxLookup_append js t ix hn hl

/-- The values of a prefix `js` of distinct indices `is` at the values `w` are the first values
of `w`. -/
theorem map_get_zip_prefix {is js : List RepIdx} (w : List ℕ) (hjs : js <+: is) (hn : is.Nodup)
    (hl : is.length = w.length) : js.map (IdxEnv.get (is.zip w)) = w.take js.length := by
  have h := IdxEnv.map_get_zip is w hn hl
  obtain ⟨t, rfl⟩ := hjs
  rw [List.map_append] at h
  conv_rhs => rw [← h]
  rw [List.take_left' (by simp)]

/-- The values of index terms taken from a list. -/
theorem Exp.evalList_take (e : ExpEnv S) (ix : List (Exp S)) (n : ℕ) :
    Exp.evalList e (ix.take n) = (Exp.evalList e ix).take n := by
  rw [Exp.evalList_eq_map, Exp.evalList_eq_map, List.map_take]

/-- Memories whose variables of `V` agree at the values of the indices `js` give a term reading
`V` at `js` the same value at the indices `is` with the values `w`. -/
theorem Exp.eval_zip_congr_at_prefix {M : Exp S} {V : List Var} {is js : List RepIdx}
    (hM : M.readsAt V (js.map .idx) = true) {m m' : Mem S} {w : List ℕ}
    (h : ∀ y ∈ V, m'.arr y (js.map (IdxEnv.get (is.zip w))) =
      m.arr y (js.map (IdxEnv.get (is.zip w)))) :
    M.eval (m'.env (is.zip w)) = M.eval (m.env (is.zip w)) :=
  Exp.eval_readsAt (fun y hy => by rw [Mem.read_env_idx, Mem.read_env_idx, h y hy]) M hM

mutual

/-- **The value of a substituted term reading at a prefix of the indices**: with `ix` for the
indices `is`, a term reading `V` at a prefix `js` reads `V` at the first index terms of `ix`. -/
theorem Exp.eval_subst_readsAt_at_prefix {V : List Var} {is js : List RepIdx} {ix : List (Exp S)}
    (hix : js.map (idxLookup is ix) = ix.take js.length) {e e' : ExpEnv S}
    (h : ∀ y ∈ V, e.read y (Exp.evalList e (ix.take js.length)) =
      e'.read y (Exp.evalList e' (js.map .idx))) :
    ∀ m : Exp S, m.readsAt V (js.map .idx) = true →
      (m.subst (fun z jx => .var z jx) (idxLookup is ix)).eval e = m.eval e'
  | .var y jx, hm => by
    simp only [Exp.readsAt, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hm
    obtain ⟨hy, rfl⟩ := hm
    rw [Exp.subst, Exp.substList_eq_map, List.map_map]
    have hc : (Exp.subst (fun z jx => .var z jx) (idxLookup is ix) ∘ Exp.idx) =
        idxLookup (S := S) is ix := by
      funext i
      simp [Exp.subst]
    rw [hc, hix]
    exact h y hy
  | .idx _, hm => by simp [Exp.readsAt] at hm
  | .cell _, hm => by simp [Exp.readsAt] at hm
  | .isDef _ _, hm => by simp [Exp.readsAt] at hm
  | .app f args, hm => by
    rw [Exp.subst, Exp.eval, Exp.eval,
      Exp.evalList_subst_readsAt_at_prefix hix h args (by simpa only [Exp.readsAt] using hm)]

/-- `Exp.eval_subst_readsAt_at_prefix` on lists of terms. -/
theorem Exp.evalList_subst_readsAt_at_prefix {V : List Var} {is js : List RepIdx}
    {ix : List (Exp S)}
    (hix : js.map (idxLookup is ix) = ix.take js.length) {e e' : ExpEnv S}
    (h : ∀ y ∈ V, e.read y (Exp.evalList e (ix.take js.length)) =
      e'.read y (Exp.evalList e' (js.map .idx))) :
    ∀ ms : List (Exp S), Exp.readsAtList V (js.map .idx) ms = true →
      Exp.evalList e (Exp.substList (fun z jx => .var z jx) (idxLookup is ix) ms) =
        Exp.evalList e' ms
  | [], _ => rfl
  | m :: ms, hm => by
    simp only [Exp.readsAtList, Bool.and_eq_true] at hm
    rw [Exp.substList, Exp.evalList, Exp.evalList, Exp.eval_subst_readsAt_at_prefix hix h m hm.1,
      Exp.evalList_subst_readsAt_at_prefix hix h ms hm.2]

end

mutual

/-- A term whose reads are defined reads each of its arrays at defined cells, when it reads them
at the index terms `ix`. -/
theorem Exp.defd_of_readsAt {V : List Var} {ix : List (Exp S)} {e : ExpEnv S} :
    ∀ m : Exp S, m.readsAt V ix = true → m.Defd e →
      ∀ z ∈ m.arrVars, e.defd z (Exp.evalList e ix) = true
  | .var y jx, hm, hd, z, hz => by
    simp only [Exp.readsAt, Bool.and_eq_true, beq_iff_eq] at hm
    simp only [Exp.arrVars, List.mem_singleton] at hz
    subst hz
    rw [← hm.2]
    exact hd.2
  | .idx _, hm, _, _, _ => by simp [Exp.readsAt] at hm
  | .cell _, hm, _, _, _ => by simp [Exp.readsAt] at hm
  | .isDef _ _, hm, _, _, _ => by simp [Exp.readsAt] at hm
  | .app _ args, hm, hd, z, hz =>
    Exp.defdList_of_readsAt args (by simpa only [Exp.readsAt] using hm) hd z
      (by simpa only [Exp.arrVars] using hz)

/-- `Exp.defd_of_readsAt` on lists of terms. -/
theorem Exp.defdList_of_readsAt {V : List Var} {ix : List (Exp S)} {e : ExpEnv S} :
    ∀ ms : List (Exp S), Exp.readsAtList V ix ms = true → Exp.DefdList e ms →
      ∀ z ∈ Exp.arrVarsList ms, e.defd z (Exp.evalList e ix) = true
  | [], _, _, _, hz => by simp [Exp.arrVarsList] at hz
  | m :: ms, hm, hd, z, hz => by
    simp only [Exp.readsAtList, Bool.and_eq_true] at hm
    simp only [Exp.arrVarsList, List.mem_append] at hz
    rcases hz with hz | hz
    · exact Exp.defd_of_readsAt m hm.1 hd.1 z hz
    · exact Exp.defdList_of_readsAt ms hm.2 hd.2 z hz

end

section EvalRa

variable {x : Var} {M : Exp S} {V : List Var} {is js : List RepIdx}

mutual

/-- **The value of a substituted term.** At a memory `mL` where every defined cell `x[w]` holds
the value of `M` at the indices `w`, and a memory `mR` that agrees with it outside `x` and on the
definedness of `x`, a term whose reads of `x` have as many indices as `is` and are defined
evaluates, with `M` at the read indices for `x`, at `mR` as at `mL`; `M` reads `V` at a prefix
`js` of `is`. -/
theorem Exp.eval_raS (hM : M.readsAt V (js.map .idx) = true) (hjs : js <+: is) (hxV : x ∉ V)
    (hn : is.Nodup)
    {mL mR : Mem S} (ha : ∀ y, y ≠ x → mR.arr y = mL.arr y)
    (hd : ∀ w, (mR.arr x w).isSome = (mL.arr x w).isSome) (hc : mR.cell = mL.cell)
    (hinv : RrInv x M is none mL) (ι : IdxEnv) :
    ∀ m : Exp S, m.xLen x is.length = true → m.DefdX x (mL.env ι) →
      (m.subst (rrSubst x M is) .idx).eval (mR.env ι) = m.eval (mL.env ι)
  | .var y ix, hl, hdx => by
    simp only [Exp.xLen, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hl
    have hix := Exp.evalList_raS hM hjs hxV hn ha hd hc hinv ι ix hl.2 hdx.1
    rw [Exp.subst]
    by_cases hy : y = x
    · subst hy
      have hlen : ix.length = is.length := hl.1.resolve_left (not_not.2 rfl)
      simp only [rrSubst, ↓reduceIte]
      have hd2 : (mL.arr y ((Exp.evalList (mL.env ι) ix).map S.valIdx)).isSome = true := hdx.2 rfl
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hd2
      obtain ⟨hlw, hvM⟩ := hinv _ v hv (by simp)
      have hl' : is.length = (Exp.substList (rrSubst y M is) .idx ix).length := by
        rw [Exp.substList_eq_map, List.length_map, hlen]
      rw [Exp.eval_subst_readsAt_at_prefix (map_idxLookup_prefix _ hjs hn hl') (e' := mL.env (is.zip
        ((Exp.evalList (mL.env ι) ix).map S.valIdx))) (fun z hz => ?_) M hM]
      · change _ = (mL.arr y _).getD S.dfltVal
        rw [hv, Option.getD_some, hvM]
      · rw [Mem.read_env_idx, map_get_zip_prefix _ hjs hn hlw.symm]
        change (mR.arr z ((Exp.evalList (mR.env ι)
          ((Exp.substList (rrSubst y M is) .idx ix).take js.length)).map S.valIdx)).getD
            S.dfltVal = _
        have hzy : z ≠ y := fun h => hxV (h ▸ hz)
        rw [Exp.evalList_take, hix, ha z hzy, List.map_take]
    · simp only [rrSubst, hy, ↓reduceIte]
      rw [Exp.eval, Exp.eval, hix]
      change (mR.arr y _).getD _ = (mL.arr y _).getD _
      rw [ha y hy]
  | .idx i, _, _ => by rw [Exp.subst, Exp.eval, Exp.eval]; rfl
  | .cell c, _, _ => by simp [Exp.subst, Exp.eval, Mem.env, hc]
  | .isDef y ix, hl, hdx => by
    rw [Exp.subst, Exp.eval, Exp.eval, Exp.evalList_raS hM hjs hxV hn ha hd hc hinv ι ix
      (by simpa only [Exp.xLen] using hl) hdx]
    by_cases hy : y = x
    · subst hy
      simp only [Mem.env, hd]
    · simp only [Mem.env, ha y hy]
  | .app f args, hl, hdx => by
    rw [Exp.subst, Exp.eval, Exp.eval, Exp.evalList_raS hM hjs hxV hn ha hd hc hinv ι args
      (by simpa only [Exp.xLen] using hl) hdx]

/-- `Exp.eval_raS` on lists of terms. -/
theorem Exp.evalList_raS (hM : M.readsAt V (js.map .idx) = true) (hjs : js <+: is) (hxV : x ∉ V)
    (hn : is.Nodup)
    {mL mR : Mem S} (ha : ∀ y, y ≠ x → mR.arr y = mL.arr y)
    (hd : ∀ w, (mR.arr x w).isSome = (mL.arr x w).isSome) (hc : mR.cell = mL.cell)
    (hinv : RrInv x M is none mL) (ι : IdxEnv) :
    ∀ ms : List (Exp S), Exp.xLenList x is.length ms = true → Exp.DefdXList x (mL.env ι) ms →
      Exp.evalList (mR.env ι) (Exp.substList (rrSubst x M is) .idx ms) =
        Exp.evalList (mL.env ι) ms
  | [], _, _ => rfl
  | m :: ms, hl, hdx => by
    simp only [Exp.xLenList, Bool.and_eq_true] at hl
    rw [Exp.substList, Exp.evalList, Exp.evalList,
      Exp.eval_raS hM hjs hxV hn ha hd hc hinv ι m hl.1 hdx.1,
      Exp.evalList_raS hM hjs hxV hn ha hd hc hinv ι ms hl.2 hdx.2]

end

end EvalRa

/-! ## The invariant -/

/-- **The invariant of `removeAssignArg`.** Every defined cell `x[w]` has as many indices as `is`
and holds the value of `M` at the indices `w`, and the variables of `V` are defined at the first
`js.length` values of `w`. -/
def RaInv (x : Var) (M : Exp S) (V : List Var) (is js : List RepIdx) (m : Mem S) : Prop :=
  RrInv x M is none m ∧
    ∀ w, (m.arr x w).isSome = true → ∀ z ∈ V, (m.arr z (w.take js.length)).isSome = true

/-- The state of a call at the indices `ι`: the invariant, the variables of `K` defined at `ι`, and
`x` undefined at every cell extending `ι` unless the flag `xm` is set. -/
def RaSt (x : Var) (M : Exp S) (V : List Var) (is js : List RepIdx) (ι : IdxEnv) (xm : Bool)
    (K : List Var) (m : Mem S) : Prop :=
  RaInv x M V is js m ∧ (∀ z ∈ K, (m.arr z ι.vals).isSome = true) ∧
    (xm = false → ∀ w, ι.vals <+: w → m.arr x w = none)

section Inv

variable {x : Var} {M : Exp S} {V : List Var} {is js : List RepIdx}

/-- Writes of variables other than `x` and those of `V` keep `RrInv` of a term reading `V` at a
prefix of the indices. -/
theorem RrInv.write_other_at_prefix (hM : M.readsAt V (js.map .idx) = true) {m : Mem S}
    (h : RrInv x M is none m) (ĩ : List ℕ) (bs : List (Var × Val S))
    (hb : ∀ b ∈ bs, b.1 ≠ x ∧ b.1 ∉ V) : RrInv x M is none (m.write ĩ bs) := by
  intro w v hv hw
  have hxb : x ∉ bs.map Prod.fst := fun hm => by
    obtain ⟨b, hb', he⟩ := List.mem_map.1 hm
    exact (hb b hb').1 he
  rw [Mem.write_arr_eq_of_not_mem ĩ x bs m hxb] at hv
  obtain ⟨hl, hv⟩ := h w v hv hw
  refine ⟨hl, hv.trans (Exp.eval_zip_congr_at_prefix hM fun y hy => ?_).symm⟩
  have hyb : y ∉ bs.map Prod.fst := fun hm => by
    obtain ⟨b, hb', he⟩ := List.mem_map.1 hm
    exact (hb b hb').2 (he ▸ hy)
  rw [Mem.write_arr_eq_of_not_mem ĩ y bs m hyb]

/-- **The definition `x <- M` under the indices `is`** keeps `RrInv` of a term reading `V` at a
prefix of the indices. -/
theorem RrInv.write_x_at_prefix (hM : M.readsAt V (js.map .idx) = true) (hxV : x ∉ V) {ι : IdxEnv}
    (hι : ι.map Prod.fst = is) {m : Mem S} (h : RrInv x M is none m) :
    RrInv x M is none (m.write ι.vals [(x, M.eval (m.env ι))]) := by
  have hz : is.zip ι.vals = ι := by
    rw [← hι, IdxEnv.vals, ← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]
  have hE : ∀ w, M.eval ((m.write ι.vals [(x, M.eval (m.env ι))]).env (is.zip w)) =
      M.eval (m.env (is.zip w)) := fun w => Exp.eval_zip_congr_at_prefix hM fun y hy => by
    have hyx : y ∉ [(x, M.eval (m.env ι))].map Prod.fst := by
      simp only [List.map_cons, List.map_nil, List.mem_singleton]
      rintro rfl
      exact hxV hy
    rw [Mem.write_arr_eq_of_not_mem _ y _ m hyx]
  intro w v hv _
  rw [hE]
  by_cases hw : w = ι.vals
  · subst hw
    simp only [Mem.write, Function.update_self, Option.some.injEq] at hv
    refine ⟨by rw [← hι, IdxEnv.vals, List.length_map, List.length_map], ?_⟩
    rw [← hv, hz]
  · rw [Mem.write_arr_of_not_mem m ι.vals _ x w (Or.inr hw)] at hv
    exact h w v hv (by simp)

/-- **A write of variables other than `x`** at the indices of the call keeps the state, the
written variables defined, when it writes a variable of `V` only while `x` is undefined at every
cell extending the indices of the call. -/
theorem RaSt.write (hM : M.readsAt V (js.map .idx) = true) (hjs : js <+: is) (hn : is.Nodup)
    {ι : IdxEnv} {xm : Bool} {K Y : List Var} {m : Mem S} (h : RaSt x M V is js ι xm K m)
    (bs : List (Var × Val S)) (hx : ∀ b ∈ bs, b.1 ≠ x) (hV : ∀ b ∈ bs, b.1 ∈ V → xm = false)
    (hY : ∀ z ∈ Y, z ∈ bs.map Prod.fst) :
    RaSt x M V is js ι xm (Y ++ K) (m.write ι.vals bs) := by
  obtain ⟨⟨hr, hdv⟩, hK, hxm⟩ := h
  have hxb : x ∉ bs.map Prod.fst := fun hm => by
    obtain ⟨b, hb, he⟩ := List.mem_map.1 hm
    exact hx b hb he
  have hxa : (m.write ι.vals bs).arr x = m.arr x := Mem.write_arr_eq_of_not_mem _ x bs m hxb
  refine ⟨⟨fun w v hv hw => ?_, fun w hw z hz => ?_⟩, fun z hz => ?_, fun hf => by
    rw [hxa]; exact hxm hf⟩
  · rw [hxa] at hv
    obtain ⟨hl, hv'⟩ := hr w v hv hw
    refine ⟨hl, hv'.trans (Exp.eval_zip_congr_at_prefix hM fun y hy => ?_).symm⟩
    rw [map_get_zip_prefix w hjs hn hl.symm]
    by_cases hyw : y ∈ bs.map Prod.fst ∧ w.take js.length = ι.vals
    · obtain ⟨b, hb, he⟩ := List.mem_map.1 hyw.1
      have hf := hV b hb (he ▸ hy)
      rw [hxm hf w (hyw.2 ▸ List.take_prefix _ _)] at hv
      cases hv
    · exact Mem.write_arr_of_not_mem m ι.vals bs y _ (by tauto)
  · rw [hxa] at hw
    exact Mem.write_isSome _ _ _ _ _ (hdv w hw z hz)
  · rcases List.mem_append.1 hz with hz | hz
    · exact Mem.write_isSome_of_mem _ _ _ _ (hY z hz)
    · exact Mem.write_isSome _ _ _ _ _ (hK z hz)

/-- **The definition `x <- M`** under the indices `is`, where the variables of `V` are defined at
the first values of the indices, keeps the state with `x` defined. -/
theorem RaSt.write_x (hM : M.readsAt V (js.map .idx) = true) (hxV : x ∉ V) {ι : IdxEnv}
    (hι : ι.map Prod.fst = is) {xm : Bool} {K : List Var} {m : Mem S}
    (h : RaSt x M V is js ι xm K m)
    (hVd : ∀ z ∈ V, (m.arr z (ι.vals.take js.length)).isSome = true) :
    RaSt x M V is js ι true (x :: K) (m.write ι.vals [(x, M.eval (m.env ι))]) := by
  obtain ⟨⟨hr, hdv⟩, hK, -⟩ := h
  refine ⟨⟨RrInv.write_x_at_prefix hM hxV hι hr, fun w hw z hz => ?_⟩, fun z hz => ?_,
    fun h => by cases h⟩
  · have hzx : z ≠ x := fun e => hxV (e ▸ hz)
    rw [Mem.write_arr_eq_of_not_mem _ z _ m (by simpa using hzx)]
    by_cases hwι : w = ι.vals
    · subst hwι
      exact hVd z hz
    · rw [Mem.write_arr_of_not_mem m ι.vals _ x w (Or.inr hwι)] at hw
      exact hdv w hw z hz
  · rcases List.mem_cons.1 hz with rfl | hz
    · exact Mem.write_isSome_of_mem _ _ _ _ (by simp)
    · exact Mem.write_isSome _ _ _ _ _ (hK z hz)

/-- A write at the indices of the call of variables other than `x` and those of `V` keeps the
invariant. -/
theorem RaInv.write (hM : M.readsAt V (js.map .idx) = true) {m : Mem S}
    (h : RaInv x M V is js m) (ĩ : List ℕ) (bs : List (Var × Val S))
    (hb : ∀ b ∈ bs, b.1 ≠ x ∧ b.1 ∉ V) : RaInv x M V is js (m.write ĩ bs) := by
  have hxb : x ∉ bs.map Prod.fst := fun hm => by
    obtain ⟨b, hb', he⟩ := List.mem_map.1 hm
    exact (hb b hb').1 he
  refine ⟨RrInv.write_other_at_prefix hM h.1 ĩ bs hb, fun w hw z hz => ?_⟩
  rw [Mem.write_arr_eq_of_not_mem _ x bs m hxb] at hw
  exact Mem.write_isSome _ _ _ _ _ (h.2 w hw z hz)

/-- The reads of `M` at the indices of a definition `x <- M` under the indices `is` are at the
first values of the indices. -/
theorem raVd_of_defd (hM : M.readsAt V (js.map .idx) = true) (hjs : js <+: is) (hn : is.Nodup)
    (hVM : ∀ z ∈ V, z ∈ M.arrVars) {ι : IdxEnv} (hι : ι.map Prod.fst = is) {m : Mem S}
    (hd : Exp.DefdList (m.env ι) [M]) :
    ∀ z ∈ V, (m.arr z (ι.vals.take js.length)).isSome = true := by
  intro z hz
  have h := Exp.defd_of_readsAt M hM hd.1 z (hVM z hz)
  have hl : is.length = ι.vals.length := by
    rw [← hι, IdxEnv.vals, List.length_map, List.length_map]
  have hz' : is.zip ι.vals = ι := by
    rw [← hι, IdxEnv.vals, ← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]
  change (m.arr z ((Exp.evalList (m.env ι) (js.map Exp.idx)).map S.valIdx)).isSome = true at h
  rw [evalList_map_idx] at h
  rw [← map_get_zip_prefix ι.vals hjs hn hl, hz']
  exact h

end Inv

/-! ## Finds with substituted conditions -/

/-- The required arrays with the arrays of `V` inserted are all defined where the required arrays
are, when the arrays of `V` are defined wherever `x` is. -/
theorem raDefd_all (x : Var) (V : List Var) (n : ℕ) (f g : Var × List (Exp S) → Bool) :
    ∀ defd : List (Var × List (Exp S)), (∀ d ∈ defd, f d = g d) →
      (∀ d ∈ defd, d.1 = x → g d = true → ∀ z ∈ V, f (z, d.2.take n) = true) →
      (raDefd x V n defd).all f = defd.all g := by
  intro defd hfg hV
  have hfg' : defd.all f = defd.all g := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact ⟨fun h d hd => by rw [← hfg d hd]; exact h d hd,
      fun h d hd => by rw [hfg d hd]; exact h d hd⟩
  rw [raDefd, List.all_append, hfg']
  cases hg : defd.all g
  · simp
  · rw [Bool.and_true, List.all_eq_true]
    intro p hp
    obtain ⟨d, hd, hp⟩ := List.mem_flatMap.1 hp
    split_ifs at hp with hdx
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp
      exact hV d hd hdx (List.all_eq_true.1 hg d hd) z hz
    · cases hp

/-- **Finds with the same candidates draw alike**: a list of branch conditions and its image
under a map that keeps the index variables draw alike at two memories where each condition and
its image hold at the same candidates. -/
theorem FindQ.dist_congr_holds (ρ : ParamVal) (q q' : FindQ S) (m m' : Mem S)
    (ι : IdxEnv) (hus : q.map Prod.fst = q'.map Prod.fst)
    (h : ∀ (j : ℕ) (br br' : FindBr S), q[j]? = some br → q'[j]? = some br' → ∀ vs,
      br.holds m ι vs = br'.holds m' ι vs) :
    q.dist ρ m ι = q'.dist ρ m' ι := by
  exact FindQ.dist_congr_holds_on ρ q q' m m' ι hus fun j br br' h₁ h₂ vs _ =>
    h j br br' h₁ h₂ vs

section HoldsRa

variable {x : Var} {M : Exp S} {V : List Var} {is js : List RepIdx}

/-- **A branch condition and its substitution hold at the same candidates**, at a memory of the
invariant and its image: the arrays of `V` required with `x[ix]` are defined where `x[ix]` is,
and the reads of `x` in the condition are defined where the required arrays are. -/
theorem FindBr.holds_raS (hM : M.readsAt V (js.map .idx) = true) (hjs : js <+: is) (hxV : x ∉ V)
    (hn : is.Nodup) {mL mR : Mem S} (ha : ∀ y, y ≠ x → mR.arr y = mL.arr y)
    (hd : ∀ w, (mR.arr x w).isSome = (mL.arr x w).isSome) (hc : mR.cell = mL.cell)
    (hinv : RaInv x M V is js mL) (ι : IdxEnv) {us : List (Var × ParamId)}
    {defd : List (Var × List (Exp S))} {c : Exp S} (hus : ∀ u ∈ us, u.1 ≠ x ∧ u.1 ∉ V)
    (hdefd : ∀ d ∈ defd, Exp.occursList x d.2 = false) (hl : c.xLen x is.length = true)
    {D : List (List (Exp S))} (hcov : c.xCov x (defdIx x defd ++ D) = true) (vs : List ℕ)
    (hD : ∀ ix ∈ D, ((mL.write ι.vals (findBind us vs)).env ι).defd x
      (Exp.evalList ((mL.write ι.vals (findBind us vs)).env ι) ix) = true) :
    FindBr.holds mR ι (us, raDefd x V js.length defd, c.subst (rrSubst x M is) .idx) vs =
      FindBr.holds mL ι (us, defd, c) vs := by
  have hb : ∀ b ∈ (findBind us vs : List (Var × Val S)), b.1 ≠ x ∧ b.1 ∉ V := fun b hb => by
    obtain ⟨u, hu, e⟩ := mem_findBind hb
    rw [e]
    exact hus u hu
  have hxb : x ∉ (findBind us vs : List (Var × Val S)).map Prod.fst := fun hm => by
    obtain ⟨b, hb', he⟩ := List.mem_map.1 hm
    exact (hb b hb').1 he
  set mL' := mL.write ι.vals (findBind us vs) with hmL'
  set mR' := mR.write ι.vals (findBind us vs) with hmR'
  have ha' : ∀ y, y ≠ x → mR'.arr y = mL'.arr y := fun y hy =>
    Mem.write_arr_congr_at _ _ _ _ _ (ha y hy)
  have hd' : ∀ w, (mR'.arr x w).isSome = (mL'.arr x w).isSome := fun w => by
    rw [hmR', hmL', Mem.write_arr_eq_of_not_mem _ x _ _ hxb,
      Mem.write_arr_eq_of_not_mem _ x _ _ hxb, hd]
  have hc' : mR'.cell = mL'.cell := by simp [hmR', hmL', hc]
  have hinv' : RaInv x M V is js mL' := RaInv.write hM hinv _ _ hb
  have hix : ∀ d ∈ defd, Exp.evalList (mR'.env ι) d.2 = Exp.evalList (mL'.env ι) d.2 :=
    fun d hdm => Exp.evalList_congr (e := mR'.env ι) (e' := mL'.env ι) rfl
      (by simp only [Mem.env, hc']) d.2 fun y hy =>
      Mem.env_congr ι (ha' y fun e => by rw [e, hdefd d hdm] at hy; cases hy)
  have hdy : ∀ (y : Var) (w : List (Val S)), (mR'.env ι).defd y w = (mL'.env ι).defd y w :=
    fun y w => by
      by_cases hy : y = x
      · subst hy
        exact hd' _
      · simp only [Mem.env, ha' y hy]
  simp only [FindBr.holds]
  rw [raDefd_all x V js.length (fun d => (mR'.env ι).defd d.1 (Exp.evalList (mR'.env ι) d.2))
    (fun d => (mL'.env ι).defd d.1 (Exp.evalList (mL'.env ι) d.2)) defd
    (fun d hdm => by rw [hix d hdm, hdy])
    (fun d hdm hdx hgd z hz => by
      change (mR'.env ι).defd z (Exp.evalList (mR'.env ι) (d.2.take js.length)) = true
      rw [Exp.evalList_take, hix d hdm, hdy]
      rw [hdx] at hgd
      change (mL'.arr z (((Exp.evalList (mL'.env ι) d.2).take js.length).map S.valIdx)).isSome
        = true
      rw [List.map_take]
      exact hinv'.2 _ hgd z hz)]
  cases hall : defd.all fun d => (mL'.env ι).defd d.1 (Exp.evalList (mL'.env ι) d.2)
  · rfl
  · simp only [Bool.true_and]
    congr 2
    refine Exp.eval_raS hM hjs hxV hn ha' hd' hc' hinv'.1 ι c hl
      (Exp.defdX_of_xCov (fun ix hix' => ?_) c hcov)
    rcases List.mem_append.1 hix' with hix' | hix'
    · simp only [defdIx, List.mem_filterMap, Option.ite_none_right_eq_some,
        Option.some.injEq] at hix'
      obtain ⟨d, hdm, hdx, rfl⟩ := hix'
      have := List.all_eq_true.1 hall d hdm
      rwa [hdx] at this
    · exact hD ix hix'

/-- The content of `Branches.argOk` at a branch condition. -/
theorem Branches.argOk_query {atIs atJs xm : Bool} {K : List Var} :
    ∀ bs : Branches S Imp, Branches.argOk x M V is atIs atJs xm K bs = true → ∀ br ∈ bs.query,
      (∀ u ∈ br.1, u.1 ≠ x ∧ u.1 ∉ V) ∧ (∀ d ∈ br.2.1, Exp.occursList x d.2 = false) ∧
        br.2.2.xLen x is.length = true ∧
        br.2.2.xCov x (defdIx x br.2.1 ++
          if atIs && K.contains x then [is.map Exp.idx] else []) = true
  | .nil, _, br, hbr => by simp [Branches.query] at hbr
  | .cons us defd c k rest, hok, br, hbr => by
    simp only [Branches.argOk, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨hux, huV⟩, hdd⟩, hl⟩, hcov⟩, -⟩, hrest⟩ := hok
    simp only [Branches.query, List.mem_cons] at hbr
    rcases hbr with rfl | hbr
    · refine ⟨fun u hu => ⟨fun e => ?_, fun hv => ?_⟩, fun d hd => ?_, hl,
        by simpa only [Bool.and_eq_true] using hcov⟩
      · simp only [Bool.not_eq_true', List.any_eq_false] at hux
        exact hux u hu (by simp [e])
      · simp only [Bool.not_eq_true', List.any_eq_false] at huV
        exact huV u hu (by simpa using hv)
      · simpa using List.all_eq_true.1 hdd d hd
    · exact Branches.argOk_query rest hrest br hbr

/-- The index variables of a branch of a `find` passing the check are neither `x` nor variables of
`V`. -/
theorem Branches.argOk_vars {atIs atJs xm : Bool} {K : List Var} (bs : Branches S Imp)
    (hok : Branches.argOk x M V is atIs atJs xm K bs = true) (j : ℕ) (u : Var × ParamId)
    (hu : u ∈ bs.vars j) : u.1 ≠ x ∧ u.1 ∉ V := by
  unfold Branches.vars at hu
  cases hq : bs.query[j]? with
  | none => simp [hq] at hu
  | some br =>
    simp only [hq, Option.map_some, Option.getD_some] at hu
    exact (Branches.argOk_query bs hok br (List.mem_of_getElem? hq)).1 u hu

/-- **The `find`s of a body and of its substitution draw alike**, at a state of a call and its
image under the map. -/
theorem FindQ.dist_raS (ρ : ParamVal) (hM : M.readsAt V (js.map .idx) = true) (hjs : js <+: is)
    (hxV : x ∉ V) (hn : is.Nodup) (cv : Option (Val S)) (Kt : Exp S) {ι : IdxEnv}
    {atIs atJs xm : Bool} (hcur : atIs = true → ι.map Prod.fst = is) {K : List Var} {ML : Mem S}
    (hst : RaSt x M V is js ι xm K ML) (bs : Branches S Imp)
    (hok : Branches.argOk x M V is atIs atJs xm K bs = true) :
    (Branches.raS x (rrSubst x M is) V js.length Kt bs).query.dist ρ (raMap x cv ML) ι =
      bs.query.dist ρ ML ι := by
  refine FindQ.dist_congr_holds ρ _ _ _ _ ι (by rw [Branches.query_raS, List.map_map]; rfl)
    fun j br br' h₁ h₂ vs => ?_
  rw [Branches.query_raS, List.getElem?_map, h₂, Option.map_some, Option.some.injEq] at h₁
  subst h₁
  obtain ⟨hus, hdefd, hl, hcov⟩ := Branches.argOk_query bs hok br' (List.mem_of_getElem? h₂)
  refine FindBr.holds_raS hM hjs hxV hn (fun y hy => raMap_arr_ne x cv ML hy)
    (raMap_isSome x cv ML)
    (raMap_cell x cv ML) hst.1 ι hus hdefd hl hcov vs fun ix hix => ?_
  split_ifs at hix with hK
  · simp only [List.mem_singleton] at hix
    subst hix
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hK
    have hι := hcur hK.1
    change ((ML.write ι.vals (findBind br'.1 vs)).arr x
      ((Exp.evalList _ (is.map Exp.idx)).map S.valIdx)).isSome = true
    rw [evalList_map_idx, ← hι, IdxEnv.map_get ι (hι ▸ hn)]
    exact Mem.write_isSome _ _ _ _ _ (hst.2.1 x hK.2)
  · simp at hix

end HoldsRa

section RaStMore

variable {x : Var} {M : Exp S} {V : List Var} {is js : List RepIdx}

/-- The content of `argW`. -/
theorem argW_spec {Y : List Var} {atJs xm : Bool} (h : argW x V Y atJs xm = true) :
    (∀ z ∈ Y, z ≠ x) ∧ ∀ z ∈ Y, z ∈ V → atJs = true ∧ xm = false := by
  simp only [argW, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_false,
    List.contains_iff_mem, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  refine ⟨fun z hz e => ?_, fun z hz hzV => ?_⟩
  · subst e
    simp [hz] at h
  · rcases h.2 with h | h
    · exact absurd hzV (by simpa using h z hz)
    · simpa using h

/-- A change of the memory that keeps the arrays keeps the state of a call. -/
theorem RaSt.of_arr_eq (hM : M.readsAt V (js.map .idx) = true) {ι : IdxEnv} {xm : Bool}
    {K : List Var} {m m' : Mem S} (h : RaSt x M V is js ι xm K m) (he : m'.arr = m.arr) :
    RaSt x M V is js ι xm K m' := by
  obtain ⟨⟨hr, hdv⟩, hK, hxm⟩ := h
  refine ⟨⟨fun w v hv hw => ?_, by rw [he]; exact hdv⟩, by rw [he]; exact hK,
    by rw [he]; exact hxm⟩
  rw [he] at hv
  obtain ⟨hl, hv⟩ := hr w v hv hw
  exact ⟨hl, hv.trans (Exp.eval_zip_congr_at_prefix hM fun y _ => by rw [he]).symm⟩

/-- The map commutes with a write of a cell. -/
theorem raMap_setCell (cv : Option (Val S)) (m : Mem S) (c : CellId) (v : Val S) :
    raMap x cv { m with cell := Function.update m.cell c v } =
      { raMap x cv m with cell := Function.update (raMap x cv m).cell c v } := by
  cases cv <;> rfl

/-- The map commutes with an insertion into a table. -/
theorem raMap_insert (cv : Option (Val S)) (m : Mem S) (t : S.TblName) (vs : List (Val S)) :
    raMap x cv { m with tbl := Function.update m.tbl t (m.tbl t ++ [vs]) } =
      { raMap x cv m with
        tbl := Function.update (raMap x cv m).tbl t ((raMap x cv m).tbl t ++ [vs]) } := by
  cases cv <;> rfl

/-- `Exp.evalList_raS` at a memory and its image under the map. -/
theorem Exp.evalList_raMap (hM : M.readsAt V (js.map .idx) = true) (hjs : js <+: is)
    (hxV : x ∉ V) (hn : is.Nodup) (cv : Option (Val S)) {m : Mem S} (hinv : RrInv x M is none m)
    (ι : IdxEnv)
    (ms : List (Exp S)) (hl : Exp.xLenList x is.length ms = true)
    (hd : Exp.DefdList (m.env ι) ms) :
    Exp.evalList ((raMap x cv m).env ι) (Exp.substList (rrSubst x M is) .idx ms) =
      Exp.evalList (m.env ι) ms :=
  Exp.evalList_raS hM hjs hxV hn (fun _ hy => raMap_arr_ne x cv m hy) (raMap_isSome x cv m)
    (raMap_cell x cv m) hinv ι ms hl (Exp.defdXList_of_defd x ms hd)

end RaStMore

/-! ## Simulation of bodies -/

section SimRa

variable (ρ : ParamVal) {x : Var} {M : Exp S} {V : List Var} {is js : List RepIdx}
  (cv : Option (Val S)) (Kt : Exp S)

/-- The state after the write of the index variables of the branch chosen by a `find`. -/
theorem RaSt.write_find (hM : M.readsAt V (js.map .idx) = true) (hjs : js <+: is)
    (hn : is.Nodup) {ι : IdxEnv} {atIs atJs xm : Bool} {K : List Var} {ML : Mem S}
    (hst : RaSt x M V is js ι xm K ML) {bs : Branches S Imp}
    (hok : Branches.argOk x M V is atIs atJs xm K bs = true) {jv : ℕ × List ℕ}
    (hr : some jv ∈ (bs.query.dist ρ ML ι).support) :
    ∀ br, bs.query[jv.1]? = some br →
      RaSt x M V is js ι xm (br.1.map Prod.fst ++ K)
        (ML.write ι.vals (findBind (bs.vars jv.1) jv.2)) :=
  fun br hbr => by
    obtain ⟨br', hbr', hlen⟩ := FindQ.length_of_mem_support ρ _ _ _ _ hr
    rw [hbr, Option.some.injEq] at hbr'
    subst hbr'
    have hv : bs.vars jv.1 = br.1 := by
      unfold Branches.vars
      rw [hbr]
      rfl
    rw [hv]
    have hb := (Branches.argOk_query bs hok br (List.mem_of_getElem? hbr)).1
    refine RaSt.write hM hjs hn hst _ (fun b hb' => ?_) (fun b hb' hbV => ?_) fun z hz => ?_
    · obtain ⟨u, hu, e⟩ := mem_findBind hb'
      rw [e]
      exact (hb u hu).1
    · obtain ⟨u, hu, e⟩ := mem_findBind hb'
      exact absurd (e ▸ hbV) (hb u hu).2
    · rwa [findBind_fst _ _ hlen]

end SimRa

section SimRaOver

variable (ρ : ParamVal) {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) {x : Var} {M : Exp S}
  {V : List Var} {is js : List RepIdx} (cv : Option (Val S)) (Kt : Exp S)

mutual

/-- **Simulation of `removeAssignArg` in a body against an oracle.** From a state of a call, a
run of a body passing the check whose reads are defined and the run of the substituted body from
the image of the memory under the map agree on the outcome, the events and the image of the
memory, against every oracle for the imports. -/
theorem Body.simOver_raS (hM : M.readsAt V (js.map .idx) = true) (hjs : js <+: is) (hxV : x ∉ V)
    (hn : is.Nodup) (hVM : ∀ z ∈ V, z ∈ M.arrVars)
    (hKt : ∀ (m : Mem S) (ι : IdxEnv),
      Kt.eval ((raMap x cv m).env ι) = cv.getD (M.eval (m.env ι)))
    (ι : IdxEnv) (atIs atJs : Bool) (hcur : atIs = true → ι.map Prod.fst = is) :
    ∀ (b : Body S Imp) (xm : Bool) (K : List Var),
    b.argOk x M V is atIs atJs xm K = true →
    ∀ (ML : Mem S) (e : List (S.EvName × List (Val S))) (post : Out S → HSt S → Prop),
    RaSt x M V is js ι xm K ML → Prog.Safe (memH ρ) CvOp.ReadsDefd post (b.lower ρ ι) (ML, e) →
    SimOver ρ O (raMap x cv) id (b.lower ρ ι)
      ((b.raS x (rrSubst x M is) V js.length Kt).lower ρ ι) (ML, e) (raMap x cv ML, e)
  | .ret ms n, _, _, hok, ML, e, post, hst, hs =>
    simOver_read (Exp.evalList_raMap hM hjs hxV hn cv hst.1.1 ι ms hok hs.1)
      (simOver_pure _ rfl rfl)
  | .yield, _, _, _, ML, e, _, _, _ => simOver_pure _ rfl rfl
  | .abort _, _, _, _, ML, e, _, _, _ => simOver_event (simOver_pure _ rfl rfl)
  | .sample y t k, xm, K, hok, ML, e, post, hst, hs => by
    simp only [Body.argOk, Bool.and_eq_true] at hok
    obtain ⟨hyx, hyV⟩ := argW_spec hok.1
    refine simOver_sample fun v hv => simOver_write ?_
    rw [← raMap_write x cv ι.vals _ ML (by simpa using hyx y (by simp))]
    exact Body.simOver_raS hM hjs hxV hn hVM hKt ι atIs atJs hcur k xm (y :: K) hok.2 _ e post
      (RaSt.write (Y := [y]) hM hjs hn hst _ (by simpa using hyx y (by simp))
        (by simpa using fun h => (hyV y (by simp) h).2) (by simp))
      ((hs.2 (v, (ML, e)) (.rand _ _ v _ hv (.ret _))).2 _ (.ret _))
  | .assign y m k, xm, K, hok, ML, e, post, hst, hs => by
    simp only [Body.argOk] at hok
    by_cases hy : y = x
    · have hy' : x = y := hy.symm
      subst hy'
      simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hm, hat⟩, hk⟩ := hok
      have hm' : M = m := hm.symm
      subst hm'
      have hT : Body.raS x (rrSubst x M is) V js.length Kt (.assign x M k : Body S Imp) =
          .assign x Kt (k.raS x (rrSubst x M is) V js.length Kt) := by
        simp [Body.raS]
      rw [hT]
      refine simOver_readL (simOver_readR (simOver_write ?_))
      have hv : (Exp.evalList (ML.env ι) [M]).headD S.dfltVal = M.eval (ML.env ι) := rfl
      have hv' : (Exp.evalList ((raMap x cv ML).env ι) [Kt]).headD S.dfltVal =
          cv.getD (M.eval (ML.env ι)) := hKt ML ι
      rw [hv, hv', ← raMap_write_self]
      exact Body.simOver_raS hM hjs hxV hn hVM hKt ι atIs atJs hcur k true (x :: K) hk _ e post
        (RaSt.write_x hM hxV (hcur hat) hst (raVd_of_defd hM hjs hn hVM (hcur hat) hs.1))
        (by rw [← hv]; exact (hs.2 _ (.ret _)).2 _ (.ret _))
    · have hT : Body.raS x (rrSubst x M is) V js.length Kt (.assign y m k : Body S Imp) =
          .assign y (m.subst (rrSubst x M is) .idx)
            (k.raS x (rrSubst x M is) V js.length Kt) := by
        simp [Body.raS, hy]
      rw [hT]
      simp only [hy, ↓reduceIte, Bool.and_eq_true] at hok
      obtain ⟨hyx, hyV⟩ := argW_spec hok.1.2
      refine simOver_read (Exp.evalList_raMap hM hjs hxV hn cv hst.1.1 ι [m]
        (by simpa [Exp.xLenList] using hok.1.1) hs.1) (simOver_write ?_)
      rw [← raMap_write x cv ι.vals _ ML (by simpa using hy)]
      exact Body.simOver_raS hM hjs hxV hn hVM hKt ι atIs atJs hcur k xm (y :: K) hok.2 _ e post
        (RaSt.write (Y := [y]) hM hjs hn hst _ (by simpa using hy)
          (by simpa using fun h => (hyV y (by simp) h).2) (by simp))
        ((hs.2 _ (.ret _)).2 _ (.ret _))
  | .letPat p m k₁ k₂, xm, K, hok, ML, e, post, hst, hs => by
    simp only [Body.argOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨⟨hpo, hpw⟩, hm⟩, hk₁⟩, hk₂⟩ := hok
    obtain ⟨hpx, hpV⟩ := argW_spec hpw
    refine simOver_read (Exp.evalList_raMap hM hjs hxV hn cv hst.1.1 ι [m]
      (by simpa [Exp.xLenList] using hm) hs.1) ?_
    have hs2 := (hs.2 _ (.ret _)).2 _ (.ret _)
    refine simOver_matchPat ?_ ?_
    · refine Pat.matchIn_congr (e := (raMap x cv ML).env ι) (e' := ML.env ι) rfl
        (by simp only [Mem.env, raMap_cell]) p _ fun y hy => Mem.env_congr ι
          (raMap_arr_ne x cv ML fun e' => by rw [e', hpo] at hy; cases hy)
    · dsimp only at hs2 ⊢
      split
      · rename_i bs hbs
        rw [hbs] at hs2
        have hv := Pat.matchIn_vars _ p _ bs hbs
        have hbx : ∀ b ∈ bs, b.1 ≠ x := fun b hb =>
          hpx b.1 (hv ▸ List.mem_map_of_mem hb)
        refine simOver_write ?_
        rw [← raMap_write x cv ι.vals bs ML hbx]
        exact Body.simOver_raS hM hjs hxV hn hVM hKt ι atIs atJs hcur k₁ xm (p.vars ++ K) hk₁ _ e
          post
          (RaSt.write hM hjs hn hst _ hbx
            (fun b hb hbV => (hpV b.1 (hv ▸ List.mem_map_of_mem hb) hbV).2)
            fun z hz => by rw [hv]; exact hz)
          (hs2.2 _ (.ret _))
      · rename_i hbs
        rw [hbs] at hs2
        exact Body.simOver_raS hM hjs hxV hn hVM hKt ι atIs atJs hcur k₂ xm K hk₂ _ e post hst hs2
  | .setCell c m k, xm, K, hok, ML, e, post, hst, hs => by
    simp only [Body.argOk, Bool.and_eq_true] at hok
    refine simOver_read (Exp.evalList_raMap hM hjs hxV hn cv hst.1.1 ι [m]
      (by simpa [Exp.xLenList] using hok.1) hs.1) (simOver_setCell ?_)
    rw [← raMap_setCell]
    exact Body.simOver_raS hM hjs hxV hn hVM hKt ι atIs atJs hcur k xm K hok.2 _ e post
      (RaSt.of_arr_eq hM hst rfl) ((hs.2 _ (.ret _)).2 _ (.ret _))
  | .ite c k₁ k₂, xm, K, hok, ML, e, post, hst, hs => by
    simp only [Body.argOk, Bool.and_eq_true] at hok
    refine simOver_read (Exp.evalList_raMap hM hjs hxV hn cv hst.1.1 ι [c]
      (by simpa [Exp.xLenList] using hok.1.1) hs.1) ?_
    have hs1 := hs.2 _ (.ret _)
    dsimp only at hs1 ⊢
    split_ifs at hs1 ⊢
    · exact Body.simOver_raS hM hjs hxV hn hVM hKt ι atIs atJs hcur k₁ xm K hok.1.2 _ e post hst
        hs1
    · exact Body.simOver_raS hM hjs hxV hn hVM hKt ι atIs atJs hcur k₂ xm K hok.2 _ e post hst hs1
  | .find bs k, xm, K, hok, ML, e, post, hst, hs => by
    simp only [Body.argOk, Bool.and_eq_true] at hok
    refine simOver_find (FindQ.dist_raS ρ hM hjs hxV hn cv Kt hcur hst bs hok.1) fun r hr => ?_
    have hs1 := hs.2 (r, (ML, e)) (.rand _ _ r _ hr (.ret _))
    cases r with
    | none =>
      exact Body.simOver_raS hM hjs hxV hn hVM hKt ι atIs atJs hcur k xm K hok.2 _ e post hst hs1
    | some jv =>
      dsimp only at hs1 ⊢
      rw [Branches.vars_raS]
      have hbx : ∀ b ∈ findBind (S := S) (bs.vars jv.1) jv.2, b.1 ≠ x := fun b hb => by
        obtain ⟨u, hu, hbu⟩ := mem_findBind hb
        rw [hbu]
        exact (Branches.argOk_vars bs hok.1 _ u hu).1
      refine simOver_write ?_
      rw [← raMap_write x cv ι.vals _ ML hbx]
      exact Branches.simOver_raS hM hjs hxV hn hVM hKt ι atIs atJs hcur bs jv.1 xm K hok.1 _ e
        post (RaSt.write_find ρ hM hjs hn hst hok.1 hr) (hs1.2 _ (.ret _))
  | .event ev ms k, xm, K, hok, ML, e, post, hst, hs => by
    simp only [Body.argOk, Bool.and_eq_true] at hok
    exact simOver_read (Exp.evalList_raMap hM hjs hxV hn cv hst.1.1 ι ms hok.1 hs.1)
      (simOver_event (Body.simOver_raS hM hjs hxV hn hVM hKt ι atIs atJs hcur k xm K hok.2 _ _
        post hst ((hs.2 _ (.ret _)).2 _ (.ret _))))
  | .insert t ms k, xm, K, hok, ML, e, post, hst, hs => by
    simp only [Body.argOk, Bool.and_eq_true] at hok
    refine simOver_read (Exp.evalList_raMap hM hjs hxV hn cv hst.1.1 ι ms hok.1 hs.1)
      (simOver_insert ?_)
    rw [← raMap_insert]
    exact Body.simOver_raS hM hjs hxV hn hVM hKt ι atIs atJs hcur k xm K hok.2 _ _ post
      (RaSt.of_arr_eq hM hst rfl) ((hs.2 _ (.ret _)).2 _ (.ret _))
  | .get t ps c k₁ k₂, xm, K, hok, ML, e, post, hst, hs => by
    simp only [Body.argOk, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hok
    obtain ⟨⟨⟨⟨hpo, hco⟩, hpw⟩, hk₁⟩, hk₂⟩ := hok
    obtain ⟨hpx, hpV⟩ := argW_spec hpw
    refine simOver_get ?_ fun r hr => ?_
    · refine getDist_congr (X := fun y => y ≠ x)
        ⟨fun y hy => raMap_arr_ne x cv ML hy, raMap_cell x cv ML, raMap_tbl x cv ML⟩ ι t ps c
        fun y hy e' => ?_
      subst e'
      simp only [hco, Bool.or_false, List.any_eq_true] at hy
      obtain ⟨p, hp, hpy⟩ := hy
      exact hpo p hp hpy
    · have hs1 := hs.2 (r, (ML, e)) (.rand _ _ r _ hr (.ret _))
      cases r with
      | none =>
        exact Body.simOver_raS hM hjs hxV hn hVM hKt ι atIs atJs hcur k₂ xm K hk₂ _ e post hst hs1
      | some bs =>
        dsimp only at hs1 ⊢
        obtain ⟨ent, -, hm, -⟩ := getDist_mem_support _ _ _ _ _ _ hr
        have hvs := Pat.matchList_vars _ ps ent bs hm
        have hbx : ∀ b ∈ bs, b.1 ≠ x := fun b hb =>
          hpx b.1 (hvs ▸ List.mem_map_of_mem hb)
        refine simOver_write ?_
        rw [← raMap_write x cv ι.vals bs ML hbx]
        exact Body.simOver_raS hM hjs hxV hn hVM hKt ι atIs atJs hcur k₁ xm (Pat.varsList ps ++ K)
          hk₁ _ e post
          (RaSt.write hM hjs hn hst _ hbx
            (fun b hb hbV => (hpV b.1 (hvs ▸ List.mem_map_of_mem hb) hbV).2)
            fun z hz => by rw [hvs]; exact hz)
          (hs1.2 _ (.ret _))
  | .call xs q ms k, xm, K, hok, ML, e, post, hst, hs => by
    simp only [Body.argOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨hxs, hxsV⟩, hms⟩, hk⟩ := hok
    refine simOver_read (Exp.evalList_raMap hM hjs hxV hn cv hst.1.1 ι ms hms hs.1)
      (simOver_call fun a => simOver_write ?_)
    have hbx : ∀ b ∈ xs.zip (Imp.answer q a), b.1 ≠ x ∧ b.1 ∉ V := fun b hb => by
      have hb' := (List.of_mem_zip hb).1
      grind
    rw [← raMap_write x cv ι.vals _ ML fun b hb => (hbx b hb).1]
    exact Body.simOver_raS hM hjs hxV hn hVM hKt ι atIs atJs hcur k xm K hk _ e post
      (RaSt.write (Y := []) hM hjs hn hst _ (fun b hb => (hbx b hb).1)
        (fun b hb hbV => absurd hbV (hbx b hb).2) (by simp))
      (((hs.2 _ (.ret _)).2 (Imp.answer q a, (ML, e))
        ((OracleAdv.returns_query_iff _ _ _).2 ⟨a, .ret _⟩)).2 _ (.ret _))
  | .hybrid i n b₁ b₀, xm, K, hok, ML, e, post, hst, hs => by
    simp only [Body.argOk, Bool.and_eq_true] at hok
    change SimOver ρ O _ _ (if ι.get i < ρ n then _ else _) (if ι.get i < ρ n then _ else _) _ _
    have hs' : Prog.Safe (memH ρ) CvOp.ReadsDefd post
        (if ι.get i < ρ n then b₁.lower ρ ι else b₀.lower ρ ι) (ML, e) := hs
    split_ifs at hs' ⊢
    · exact Body.simOver_raS hM hjs hxV hn hVM hKt ι atIs atJs hcur b₁ xm K hok.1 _ e post hst hs'
    · exact Body.simOver_raS hM hjs hxV hn hVM hKt ι atIs atJs hcur b₀ xm K hok.2 _ e post hst hs'

/-- **Simulation of `removeAssignArg` in the branches of a `find` against an oracle.** -/
theorem Branches.simOver_raS (hM : M.readsAt V (js.map .idx) = true) (hjs : js <+: is)
    (hxV : x ∉ V) (hn : is.Nodup) (hVM : ∀ z ∈ V, z ∈ M.arrVars)
    (hKt : ∀ (m : Mem S) (ι : IdxEnv),
      Kt.eval ((raMap x cv m).env ι) = cv.getD (M.eval (m.env ι)))
    (ι : IdxEnv) (atIs atJs : Bool) (hcur : atIs = true → ι.map Prod.fst = is) :
    ∀ (bs : Branches S Imp) (j : ℕ) (xm : Bool) (K : List Var),
    Branches.argOk x M V is atIs atJs xm K bs = true →
    ∀ (ML : Mem S) (e : List (S.EvName × List (Val S))) (post : Out S → HSt S → Prop),
    (∀ br, bs.query[j]? = some br → RaSt x M V is js ι xm (br.1.map Prod.fst ++ K) ML) →
    Prog.Safe (memH ρ) CvOp.ReadsDefd post (Branches.lowerAt ρ ι bs j) (ML, e) →
    SimOver ρ O (raMap x cv) id (Branches.lowerAt ρ ι bs j)
      (Branches.lowerAt ρ ι (Branches.raS x (rrSubst x M is) V js.length Kt bs) j) (ML, e)
      (raMap x cv ML, e)
  | .nil, _, _, _, _, ML, e, _, _, _ => simOver_pure _ rfl rfl
  | .cons us _ _ k _, 0, xm, K, hok, ML, e, post, hst, hs => by
    simp only [Branches.argOk, Bool.and_eq_true] at hok
    exact Body.simOver_raS hM hjs hxV hn hVM hKt ι atIs atJs hcur k xm (us.map Prod.fst ++ K)
      hok.1.2 ML e post (hst _ rfl) hs
  | .cons _ _ _ _ rest, j + 1, xm, K, hok, ML, e, post, hst, hs => by
    simp only [Branches.argOk, Bool.and_eq_true] at hok
    exact Branches.simOver_raS hM hjs hxV hn hVM hKt ι atIs atJs hcur rest j xm K hok.2 ML e post
      (fun br hbr => hst br (by simpa [Branches.query] using hbr)) hs

end

end SimRaOver

/-! ## The invariant over runs -/

section KeepRa

variable (ρ : ParamVal) {x : Var} {M : Exp S} {V : List Var} {is js : List RepIdx}

/-- An effect that writes no array keeps the state of a call. -/
theorem RaSt.step_nowrite (hM : M.readsAt V (js.map .idx) = true) {ι : IdxEnv} {xm : Bool}
    {K : List Var} {op : CvOp S Imp} {s : HSt S} {r : op.Res × HSt S}
    (hop : ∀ ĩ bs, op ≠ .write ĩ bs) (hr : (memH ρ op s).Returns r)
    (h : RaSt x M V is js ι xm K s.1) : RaSt x M V is js ι xm K r.2.1 :=
  RaSt.of_arr_eq hM h (memH_arr_eq_of_unit ρ hop hr)

/-- A property of the memory after a write holds at the state the write returns. -/
theorem Mem.pred_of_memH_write {ĩ : List ℕ} {bs : List (Var × Val S)} {s : HSt S} {r : Unit × HSt S}
    (hr : (memH (Imp := Imp) ρ (.write ĩ bs) s).Returns r) {P : Mem S → Prop}
    (h : P (s.1.write ĩ bs)) : P r.2.1 := by
  rw [memH_write_eq ρ hr]
  exact h

mutual

/-- **The runs of a body passing the check keep the invariant**: from a state of a call, every
outcome of a run whose reads are defined satisfies the invariant, at every import signature. -/
theorem Body.lower_raSt (hM : M.readsAt V (js.map .idx) = true) (hjs : js <+: is) (hxV : x ∉ V)
    (hn : is.Nodup) (hVM : ∀ z ∈ V, z ∈ M.arrVars) (ι : IdxEnv) (atIs atJs : Bool)
    (hcur : atIs = true → ι.map Prod.fst = is) :
    ∀ (b : Body S Imp) (xm : Bool) (K : List Var),
    b.argOk x M V is atIs atJs xm K = true → ∀ s : HSt S, RaSt x M V is js ι xm K s.1 →
    ∀ post : Out S → HSt S → Prop, Prog.Safe (memH ρ) CvOp.ReadsDefd post (b.lower ρ ι) s →
    Prog.Safe (memH ρ) (fun _ _ => True) (fun _ s' => RaInv x M V is js s'.1) (b.lower ρ ι) s
  | .ret _ _, _, _, _, s, hst, _, _ => ⟨trivial, fun r hr => by
      rw [(OracleAdv.returns_ret_iff _ _).1 hr]
      exact hst.1⟩
  | .yield, _, _, _, _, hst, _, _ => hst.1
  | .abort _, _, _, _, s, hst, _, _ => ⟨trivial, fun r hr =>
      (RaSt.step_nowrite ρ hM (fun _ _ h => by cases h) hr hst).1⟩
  | .sample y t k, xm, K, hok, s, hst, post, hs => by
    simp only [Body.argOk, Bool.and_eq_true] at hok
    obtain ⟨hyx, hyV⟩ := argW_spec hok.1
    refine ⟨trivial, fun r hr => ⟨trivial, fun r' hr' => ?_⟩⟩
    have hr0 := memH_sample_eq ρ hr
    exact Body.lower_raSt hM hjs hxV hn hVM ι atIs atJs hcur k xm (y :: K) hok.2 _
      (Mem.pred_of_memH_write ρ hr' (RaSt.write (Y := [y]) hM hjs hn (hr0 ▸ hst) _
        (by simpa using hyx y (by simp)) (by simpa using fun h => (hyV y (by simp) h).2)
        (by simp))) post ((hs.2 r hr).2 r' hr')
  | .assign y m k, xm, K, hok, s, hst, post, hs => by
    simp only [Body.argOk] at hok
    refine ⟨trivial, fun r hr => ?_⟩
    have hd := hs.1
    have hs1 := hs.2 r hr
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
    refine ⟨trivial, fun r' hr' => ?_⟩
    have hs2 := hs1.2 r' hr'
    by_cases hy : y = x
    · have hy' : x = y := hy.symm
      subst hy'
      simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hm, hat⟩, hk⟩ := hok
      have hm' : M = m := hm.symm
      subst hm'
      exact Body.lower_raSt hM hjs hxV hn hVM ι atIs atJs hcur k true (x :: K) hk _
        (Mem.pred_of_memH_write ρ hr' (RaSt.write_x hM hxV (hcur hat) hst
          (raVd_of_defd hM hjs hn hVM (hcur hat) hd))) post hs2
    · simp only [hy, ↓reduceIte, Bool.and_eq_true] at hok
      obtain ⟨hyx, hyV⟩ := argW_spec hok.1.2
      exact Body.lower_raSt hM hjs hxV hn hVM ι atIs atJs hcur k xm (y :: K) hok.2 _
        (Mem.pred_of_memH_write ρ hr' (RaSt.write (Y := [y]) hM hjs hn hst _ (by simpa using hy)
          (by simpa using fun h => (hyV y (by simp) h).2) (by simp))) post hs2
  | .letPat p m k₁ k₂, xm, K, hok, s, hst, post, hs => by
    simp only [Body.argOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨⟨-, hpw⟩, -⟩, hk₁⟩, hk₂⟩ := hok
    obtain ⟨hpx, hpV⟩ := argW_spec hpw
    refine ⟨trivial, fun r hr => ?_⟩
    have hs1 := hs.2 r hr
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
    refine ⟨trivial, fun r' hr' => ?_⟩
    have hs2 := hs1.2 r' hr'
    have hr'' := (OracleAdv.returns_ret_iff _ _).1 hr'
    rcases r' with ⟨_ | bs, s'⟩
    · obtain ⟨-, rfl⟩ := Prod.mk.inj hr''
      exact Body.lower_raSt hM hjs hxV hn hVM ι atIs atJs hcur k₂ xm K hk₂ _ hst post hs2
    · obtain ⟨hbs, rfl⟩ := Prod.mk.inj hr''
      refine ⟨trivial, fun r₂ hr₂ => ?_⟩
      have hv := Pat.matchIn_vars _ p _ bs hbs.symm
      exact Body.lower_raSt hM hjs hxV hn hVM ι atIs atJs hcur k₁ xm (p.vars ++ K) hk₁ _
        (Mem.pred_of_memH_write ρ hr₂ (RaSt.write hM hjs hn hst _
          (fun b hb => hpx b.1 (hv ▸ List.mem_map_of_mem hb))
          (fun b hb hbV => (hpV b.1 (hv ▸ List.mem_map_of_mem hb) hbV).2)
          fun z hz => by rw [hv]; exact hz)) post (hs2.2 r₂ hr₂)
  | .setCell _ _ k, xm, K, hok, s, hst, post, hs => by
    simp only [Body.argOk, Bool.and_eq_true] at hok
    refine ⟨trivial, fun r hr => ?_⟩
    have hs1 := hs.2 r hr
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
    exact ⟨trivial, fun r' hr' => Body.lower_raSt hM hjs hxV hn hVM ι atIs atJs hcur k xm K
      hok.2 _ (RaSt.step_nowrite ρ hM (fun _ _ h => by cases h) hr' hst) post (hs1.2 r' hr')⟩
  | .ite _ k₁ k₂, xm, K, hok, s, hst, post, hs => by
    simp only [Body.argOk, Bool.and_eq_true] at hok
    refine ⟨trivial, fun r hr => ?_⟩
    have hs1 := hs.2 r hr
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
    dsimp only at hs1 ⊢
    split
    · rename_i h
      simp only [h, ↓reduceIte] at hs1
      exact Body.lower_raSt hM hjs hxV hn hVM ι atIs atJs hcur k₁ xm K hok.1.2 _ hst post hs1
    · rename_i h
      simp only [h, ↓reduceIte] at hs1
      exact Body.lower_raSt hM hjs hxV hn hVM ι atIs atJs hcur k₂ xm K hok.2 _ hst post hs1
  | .find bs k, xm, K, hok, s, hst, post, hs => by
    simp only [Body.argOk, Bool.and_eq_true] at hok
    refine ⟨trivial, fun r hr => ?_⟩
    have hs1 := hs.2 r hr
    obtain ⟨o, ho, rfl⟩ := memH_find_eq ρ hr
    cases o with
    | none => exact Body.lower_raSt hM hjs hxV hn hVM ι atIs atJs hcur k xm K hok.2 _ hst post hs1
    | some jv =>
      refine ⟨trivial, fun r' hr' => ?_⟩
      have hbx : ∀ b ∈ findBind (S := S) (bs.vars jv.1) jv.2, b.1 ≠ x ∧ b.1 ∉ V :=
        fun b hb => by
          obtain ⟨u, hu, hbu⟩ := mem_findBind hb
          rw [hbu]
          exact Branches.argOk_vars bs hok.1 _ u hu
      exact Branches.lower_raSt hM hjs hxV hn hVM ι atIs atJs hcur bs jv.1 xm K hok.1 _
        (Mem.pred_of_memH_write ρ hr' (RaInv.write hM hst.1 _ _ hbx))
        (fun br hbr =>
          Mem.pred_of_memH_write ρ hr' (RaSt.write_find ρ hM hjs hn hst hok.1 ho br hbr))
        post (hs1.2 r' hr')
  | .event _ _ k, xm, K, hok, s, hst, post, hs => by
    simp only [Body.argOk, Bool.and_eq_true] at hok
    refine ⟨trivial, fun r hr => ?_⟩
    have hs1 := hs.2 r hr
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
    exact ⟨trivial, fun r' hr' => Body.lower_raSt hM hjs hxV hn hVM ι atIs atJs hcur k xm K
      hok.2 _ (RaSt.step_nowrite ρ hM (fun _ _ h => by cases h) hr' hst) post (hs1.2 r' hr')⟩
  | .insert _ _ k, xm, K, hok, s, hst, post, hs => by
    simp only [Body.argOk, Bool.and_eq_true] at hok
    refine ⟨trivial, fun r hr => ?_⟩
    have hs1 := hs.2 r hr
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
    exact ⟨trivial, fun r' hr' => Body.lower_raSt hM hjs hxV hn hVM ι atIs atJs hcur k xm K
      hok.2 _ (RaSt.step_nowrite ρ hM (fun _ _ h => by cases h) hr' hst) post (hs1.2 r' hr')⟩
  | .get t ps c k₁ k₂, xm, K, hok, s, hst, post, hs => by
    simp only [Body.argOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨-, hpw⟩, hk₁⟩, hk₂⟩ := hok
    obtain ⟨hpx, hpV⟩ := argW_spec hpw
    refine ⟨trivial, fun r hr => ?_⟩
    have hs1 := hs.2 r hr
    obtain ⟨o, ho, rfl⟩ := memH_get_eq ρ hr
    rcases o with _ | bs
    · exact Body.lower_raSt hM hjs hxV hn hVM ι atIs atJs hcur k₂ xm K hk₂ _ hst post hs1
    · refine ⟨trivial, fun r' hr' => ?_⟩
      obtain ⟨ent, -, hm, -⟩ := getDist_mem_support _ _ _ _ _ _ ho
      have hvs := Pat.matchList_vars _ ps ent bs hm
      exact Body.lower_raSt hM hjs hxV hn hVM ι atIs atJs hcur k₁ xm (Pat.varsList ps ++ K) hk₁ _
        (Mem.pred_of_memH_write ρ hr' (RaSt.write hM hjs hn hst _
          (fun b hb => hpx b.1 (hvs ▸ List.mem_map_of_mem hb))
          (fun b hb hbV => (hpV b.1 (hvs ▸ List.mem_map_of_mem hb) hbV).2)
          fun z hz => by rw [hvs]; exact hz)) post (hs1.2 r' hr')
  | .call xs q ms k, xm, K, hok, s, hst, post, hs => by
    simp only [Body.argOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨⟨hxs, hxsV⟩, -⟩, hk⟩ := hok
    refine ⟨trivial, fun r hr => ?_⟩
    have hs1 := hs.2 r hr
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
    refine ⟨trivial, fun r' hr' => ?_⟩
    have hs2 := hs1.2 r' hr'
    obtain ⟨a, rfl⟩ := memH_call_eq ρ hr'
    refine ⟨trivial, fun r'' hr'' => ?_⟩
    have hbx : ∀ b ∈ xs.zip (Imp.answer q a), b.1 ≠ x ∧ b.1 ∉ V := fun b hb => by
      have hb' := (List.of_mem_zip hb).1
      grind
    exact Body.lower_raSt hM hjs hxV hn hVM ι atIs atJs hcur k xm K hk _
      (Mem.pred_of_memH_write ρ hr''
        (RaSt.write (Y := []) hM hjs hn hst _ (fun b hb => (hbx b hb).1)
          (fun b hb hbV => absurd hbV (hbx b hb).2) (by simp))) post (hs2.2 r'' hr'')
  | .hybrid i n b₁ b₀, xm, K, hok, s, hst, post, hs => by
    simp only [Body.argOk, Bool.and_eq_true] at hok
    simp only [Body.lower] at hs ⊢
    split
    · rename_i h
      simp only [h, ↓reduceIte] at hs
      exact Body.lower_raSt hM hjs hxV hn hVM ι atIs atJs hcur b₁ xm K hok.1 _ hst post hs
    · rename_i h
      simp only [h, ↓reduceIte] at hs
      exact Body.lower_raSt hM hjs hxV hn hVM ι atIs atJs hcur b₀ xm K hok.2 _ hst post hs

/-- The runs of a branch of a `find` passing the check keep the invariant. -/
theorem Branches.lower_raSt (hM : M.readsAt V (js.map .idx) = true) (hjs : js <+: is)
    (hxV : x ∉ V) (hn : is.Nodup) (hVM : ∀ z ∈ V, z ∈ M.arrVars) (ι : IdxEnv) (atIs atJs : Bool)
    (hcur : atIs = true → ι.map Prod.fst = is) :
    ∀ (bs : Branches S Imp) (j : ℕ) (xm : Bool) (K : List Var),
    Branches.argOk x M V is atIs atJs xm K bs = true → ∀ s : HSt S, RaInv x M V is js s.1 →
    (∀ br, bs.query[j]? = some br → RaSt x M V is js ι xm (br.1.map Prod.fst ++ K) s.1) →
    ∀ post : Out S → HSt S → Prop,
    Prog.Safe (memH ρ) CvOp.ReadsDefd post (Branches.lowerAt ρ ι bs j) s →
    Prog.Safe (memH ρ) (fun _ _ => True) (fun _ s' => RaInv x M V is js s'.1)
      (Branches.lowerAt ρ ι bs j) s
  | .nil, _, _, _, _, _, hinv, _, _, _ => hinv
  | .cons us _ _ k _, 0, xm, K, hok, s, _, hst, post, hs => by
    simp only [Branches.argOk, Bool.and_eq_true] at hok
    exact Body.lower_raSt hM hjs hxV hn hVM ι atIs atJs hcur k xm (us.map Prod.fst ++ K) hok.1.2 s
      (hst _ rfl) post hs
  | .cons _ _ _ _ rest, j + 1, xm, K, hok, s, hinv, hst, post, hs => by
    simp only [Branches.argOk, Bool.and_eq_true] at hok
    exact Branches.lower_raSt hM hjs hxV hn hVM ι atIs atJs hcur rest j xm K hok.2 s hinv
      (fun br hbr => hst br (by simpa [Branches.query] using hbr)) post hs

end

end KeepRa

/-! ## Required arrays implied by others -/

/-- The required arrays of a branch without each `x[ix]` for which an array of `Z` is required at
the same index terms. -/
def dropXDefd (x : Var) (Z : List Var) (defd : List (Var × List (Exp S))) :
    List (Var × List (Exp S)) :=
  defd.filter fun d => !(d.1 == x && defd.any fun d' => Z.contains d'.1 && d'.2 == d.2)

mutual

/-- A body with, in each branch of a `find`, the required arrays `x[ix]` dropped for which an
array of `Z` is required at the same index terms (`dropXDefd`). -/
def Body.dropX (x : Var) (Z : List Var) : Body S Imp → Body S Imp
  | .ret ms n => .ret ms n
  | .yield => .yield
  | .abort e => .abort e
  | .sample y t k => .sample y t (k.dropX x Z)
  | .assign y m k => .assign y m (k.dropX x Z)
  | .letPat p m k₁ k₂ => .letPat p m (k₁.dropX x Z) (k₂.dropX x Z)
  | .setCell c m k => .setCell c m (k.dropX x Z)
  | .ite c k₁ k₂ => .ite c (k₁.dropX x Z) (k₂.dropX x Z)
  | .find bs k => .find (Branches.dropX x Z bs) (k.dropX x Z)
  | .event e ms k => .event e ms (k.dropX x Z)
  | .insert t ms k => .insert t ms (k.dropX x Z)
  | .get t ps c k₁ k₂ => .get t ps c (k₁.dropX x Z) (k₂.dropX x Z)
  | .call xs q ms k => .call xs q ms (k.dropX x Z)
  | .hybrid i n b₁ b₀ => .hybrid i n (b₁.dropX x Z) (b₀.dropX x Z)

/-- `Body.dropX` in the branches of a `find`, with `dropXDefd` in their required arrays. -/
def Branches.dropX (x : Var) (Z : List Var) : Branches S Imp → Branches S Imp
  | .nil => .nil
  | .cons us defd c k rest =>
    .cons us (dropXDefd x Z defd) c (k.dropX x Z) (Branches.dropX x Z rest)

end

/-- `Branches.dropX` maps the required arrays of the branch conditions. -/
theorem Branches.query_dropX (x : Var) (Z : List Var) :
    ∀ bs : Branches S Imp, (Branches.dropX x Z bs).query =
      bs.query.map fun br => (br.1, dropXDefd x Z br.2.1, br.2.2)
  | .nil => rfl
  | .cons us defd c k rest => by
    rw [Branches.dropX, Branches.query, Branches.query, Branches.query_dropX x Z rest]
    rfl

/-- `Branches.dropX` keeps the index variables of the branches. -/
theorem Branches.vars_dropX (x : Var) (Z : List Var) (bs : Branches S Imp) (j : ℕ) :
    (Branches.dropX x Z bs).vars j = bs.vars j := by
  unfold Branches.vars
  rw [Branches.query_dropX, List.getElem?_map]
  cases bs.query[j]? <;> rfl

/-- The body with the required arrays `x[ix]` dropped that an array of `Z` not written by the
body implies. -/
def dropT (x : Var) (Z : List Var) (b : Body S Imp) : Body S Imp :=
  b.dropX x (Z.filter fun z => !b.defs.contains z)

/-- The arrays of `Z` are defined only where `x` is. -/
def XImp (x : Var) (Z : List Var) (m : Mem S) : Prop :=
  ∀ z ∈ Z, ∀ w, (m.arr z w).isSome = true → (m.arr x w).isSome = true

section XImp

variable {x : Var} {Z : List Var}

/-- A write of variables outside `Z` keeps `XImp`. -/
theorem XImp.write {m : Mem S} (h : XImp x Z m) (ĩ : List ℕ) (bs : List (Var × Val S))
    (hb : ∀ b ∈ bs, b.1 ∉ Z) : XImp x Z (m.write ĩ bs) := by
  intro z hz w hw
  have hzb : z ∉ bs.map Prod.fst := fun hm => by
    obtain ⟨b, hb', he⟩ := List.mem_map.1 hm
    exact hb b hb' (he ▸ hz)
  rw [Mem.write_arr_eq_of_not_mem _ z bs m hzb] at hw
  exact Mem.write_isSome _ _ _ _ _ (h z hz w hw)

/-- `XImp` for fewer arrays. -/
theorem XImp.sub {m : Mem S} (h : XImp x Z m) {Z' : List Var} (hZ : ∀ z ∈ Z', z ∈ Z) :
    XImp x Z' m := fun z hz => h z (hZ z hz)

/-- **Dropping the implied required arrays keeps the test of definedness**, for a test `f` of
the cells that holds at `x[ix]` wherever it holds at `z[ix]` for `z` in `Z`. -/
theorem dropXDefd_all (hZ : x ∉ Z) (f : Var × List (Exp S) → Bool)
    (hf : ∀ z ∈ Z, ∀ ix, f (z, ix) = true → f (x, ix) = true)
    (defd : List (Var × List (Exp S))) : (dropXDefd x Z defd).all f = defd.all f := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine ⟨fun h d hd => ?_, fun h d hd => h d (List.mem_filter.1 hd).1⟩
  by_cases hk : (d.1 == x && defd.any fun d' => Z.contains d'.1 && d'.2 == d.2) = true
  · simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.contains_iff_mem] at hk
    obtain ⟨hdx, d', hd', hz, he⟩ := hk
    have hd'x : d'.1 ≠ x := fun e => hZ (e ▸ hz)
    have hd'k : d' ∈ dropXDefd x Z defd := by
      simp only [dropXDefd, List.mem_filter]
      exact ⟨hd', by simp [hd'x]⟩
    have h1 := hf d'.1 hz d'.2 (h d' hd'k)
    grind
  · exact h d (List.mem_filter.2 ⟨hd, by grind⟩)

/-- At a memory of `XImp` after the write of the index variables, a branch condition and its
required arrays with `dropXDefd` hold at the same candidates. -/
theorem FindBr.holds_dropX (hZ : x ∉ Z) {m : Mem S} (ι : IdxEnv) (us : List (Var × ParamId))
    (defd : List (Var × List (Exp S))) (c : Exp S) (vs : List ℕ)
    (h : XImp x Z (m.write ι.vals (findBind us vs))) :
    FindBr.holds m ι (us, dropXDefd x Z defd, c) vs = FindBr.holds m ι (us, defd, c) vs := by
  simp only [FindBr.holds]
  rw [dropXDefd_all hZ _ (fun z hz ix hd => h z hz _ hd)]

end XImp

section SimDrop

variable (ρ : ParamVal) {x : Var} {Z : List Var} (ι : IdxEnv)

/-- The index variables of a branch of a `find` are defined by the `find`. -/
theorem find_vars_defsX {bs : Branches S Imp} {k : Body S Imp} {j : ℕ} {u : Var × ParamId}
    (hu : u ∈ bs.vars j) : u.1 ∈ (Body.find bs k).defs := by
  simp [Body.defs, Branches.mem_vars_defs bs j u hu]

end SimDrop

section SimDropOver

variable (ρ : ParamVal) {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) {x : Var} {Z : List Var}
  (ι : IdxEnv)

mutual

/-- **Simulation of `Body.dropX` against an oracle**: a body and its image run alike from a memory
of `XImp`, when the body writes no array of `Z`, against every oracle for the imports. -/
theorem Body.simOver_dropX (hZ : x ∉ Z) :
    ∀ (b : Body S Imp) (s : HSt S), (∀ z ∈ Z, z ∉ b.defs) → XImp x Z s.1 →
      SimOver ρ O id id (b.lower ρ ι) ((b.dropX x Z).lower ρ ι) s s
  | .ret _ _, _, _, _ => simOver_read rfl (simOver_pure _ rfl rfl)
  | .yield, _, _, _ => simOver_pure _ rfl rfl
  | .abort _, _, _, _ => simOver_event (simOver_pure _ rfl rfl)
  | .sample y _ k, s, hd, h => simOver_sample fun _ _ => simOver_write
      (Body.simOver_dropX hZ k _ (fun z hz hk => hd z hz (by simp [Body.defs, hk]))
        (h.write _ _ fun b hb hbz => hd b.1 hbz (by simp_all [Body.defs])))
  | .assign y _ k, s, hd, h => simOver_read rfl (simOver_write
      (Body.simOver_dropX hZ k _ (fun z hz hk => hd z hz (by simp [Body.defs, hk]))
        (h.write _ _ fun b hb hbz => hd b.1 hbz (by simp_all [Body.defs]))))
  | .letPat p _ k₁ k₂, s, hd, h => by
    refine simOver_read rfl (simOver_matchPat rfl ?_)
    split
    · rename_i bs hbs
      have hv := Pat.matchIn_vars _ p _ bs hbs
      exact simOver_write (Body.simOver_dropX hZ k₁ _
        (fun z hz hk => hd z hz (by simp [Body.defs, hk]))
        (h.write _ _ fun b hb hbz => hd b.1 hbz (by
          simp only [Body.defs, List.mem_append]
          exact Or.inl (Or.inl (hv ▸ List.mem_map_of_mem hb)))))
    · exact Body.simOver_dropX hZ k₂ s (fun z hz hk => hd z hz (by simp [Body.defs, hk])) h
  | .setCell _ _ k, s, hd, h =>
    simOver_read rfl (simOver_setCell (Body.simOver_dropX hZ k _ (fun z hz hk => hd z hz
      (by simp [Body.defs, hk])) h))
  | .ite _ k₁ k₂, s, hd, h => by
    refine simOver_read rfl ?_
    split
    · exact Body.simOver_dropX hZ k₁ s (fun z hz hk => hd z hz (by simp [Body.defs, hk])) h
    · exact Body.simOver_dropX hZ k₂ s (fun z hz hk => hd z hz (by simp [Body.defs, hk])) h
  | .find bs k, s, hd, h => by
    refine simOver_find ?_ fun r _ => ?_
    · refine FindQ.dist_congr_holds ρ _ _ _ _ ι
        (by rw [Branches.query_dropX, List.map_map]; rfl) fun j br br' h₁ h₂ vs => ?_
      rw [Branches.query_dropX, List.getElem?_map, h₂, Option.map_some, Option.some.injEq] at h₁
      subst h₁
      refine FindBr.holds_dropX hZ ι br'.1 br'.2.1 br'.2.2 vs (h.write _ _ fun b hb hbz => ?_)
      obtain ⟨u, hu, e⟩ := mem_findBind hb
      have hv : u ∈ bs.vars j := by simp [Branches.vars, h₂, hu]
      exact hd b.1 hbz (e ▸ find_vars_defsX (k := k) hv)
    · cases r with
      | none =>
        exact Body.simOver_dropX hZ k s (fun z hz hk => hd z hz (by simp [Body.defs, hk])) h
      | some jv =>
        dsimp only
        rw [Branches.vars_dropX]
        refine simOver_write (Branches.simOver_dropX hZ bs jv.1 _
          (fun z hz hk => hd z hz (by simp [Body.defs, hk])) (h.write _ _ fun b hb hbz => ?_))
        obtain ⟨u, hu, e⟩ := mem_findBind hb
        exact hd b.1 hbz (e ▸ find_vars_defsX (k := k) hu)
  | .event _ _ k, s, hd, h =>
    simOver_read rfl (simOver_event (Body.simOver_dropX hZ k _ (fun z hz hk => hd z hz
      (by simp [Body.defs, hk])) h))
  | .insert _ _ k, s, hd, h =>
    simOver_read rfl (simOver_insert (Body.simOver_dropX hZ k _ (fun z hz hk => hd z hz
      (by simp [Body.defs, hk])) h))
  | .get t ps c k₁ k₂, s, hd, h => by
    refine simOver_get rfl fun r hr => ?_
    cases r with
    | none =>
      exact Body.simOver_dropX hZ k₂ s (fun z hz hk => hd z hz (by simp [Body.defs, hk])) h
    | some bs =>
      obtain ⟨ent, -, hm, -⟩ := getDist_mem_support s.1 ι t ps c bs hr
      have hv := Pat.matchList_vars _ ps ent bs hm
      exact simOver_write (Body.simOver_dropX hZ k₁ _
        (fun z hz hk => hd z hz (by simp [Body.defs, hk]))
        (h.write _ _ fun b hb hbz => hd b.1 hbz (by
          simp only [Body.defs, List.mem_append]
          exact Or.inl (Or.inl (hv ▸ List.mem_map_of_mem hb)))))
  | .call xs _ _ k, s, hd, h =>
    simOver_read rfl (simOver_call fun _ => simOver_write (Body.simOver_dropX hZ k _
      (fun z hz hk => hd z hz (by simp [Body.defs, hk]))
      (h.write _ _ fun b hb hbz => hd b.1 hbz (by
        simp only [Body.defs, List.mem_append]
        exact Or.inl (List.of_mem_zip hb).1))))
  | .hybrid i n b₁ b₀, s, hd, h => by
    change SimOver ρ O _ _ (if ι.get i < ρ n then _ else _) (if ι.get i < ρ n then _ else _) _ _
    split
    · exact Body.simOver_dropX hZ b₁ s (fun z hz hk => hd z hz (by simp [Body.defs, hk])) h
    · exact Body.simOver_dropX hZ b₀ s (fun z hz hk => hd z hz (by simp [Body.defs, hk])) h

/-- **Simulation of `Branches.dropX` against an oracle.** -/
theorem Branches.simOver_dropX (hZ : x ∉ Z) :
    ∀ (bs : Branches S Imp) (j : ℕ) (s : HSt S), (∀ z ∈ Z, z ∉ bs.defs) →
      XImp x Z s.1 →
      SimOver ρ O id id (Branches.lowerAt ρ ι bs j)
        (Branches.lowerAt ρ ι (Branches.dropX x Z bs) j) s s
  | .nil, _, _, _, _ => simOver_pure _ rfl rfl
  | .cons _ _ _ k _, 0, s, hd, h =>
    Body.simOver_dropX hZ k s (fun z hz hk => hd z hz (by simp [Branches.defs, hk])) h
  | .cons _ _ _ _ rest, j + 1, s, hd, h =>
    Branches.simOver_dropX hZ rest j s (fun z hz hk => hd z hz (by simp [Branches.defs, hk])) h

end

end SimDropOver

/-! ## Arrays defined only together with `x` -/

/-- The flags after a write of `y`: `p` (`z` written at the current indices since `x` was) and
`xw` (`x` written at the current indices). -/
def evW (x z y : Var) (p xw : Bool) : Bool × Bool :=
  if y = x then (false, true) else if y = z then (!xw, xw) else (p, xw)

mutual

/-- **The check that a call writing `z` writes `x`**: along every path of the body, after a write
of `z` at the current indices `x` is written there before the path ends. The variables written by
patterns, `find`s, `get`s and calls are not `z`. -/
def Body.evOk (x z : Var) : Bool → Bool → Body S Imp → Bool
  | p, _, .ret _ _ => !p
  | p, _, .yield => !p
  | p, _, .abort _ => !p
  | p, xw, .sample y _ k => k.evOk x z (evW x z y p xw).1 (evW x z y p xw).2
  | p, xw, .assign y _ k => k.evOk x z (evW x z y p xw).1 (evW x z y p xw).2
  | p, xw, .letPat pt _ k₁ k₂ => !pt.vars.contains z && k₁.evOk x z p xw && k₂.evOk x z p xw
  | p, xw, .setCell _ _ k => k.evOk x z p xw
  | p, xw, .event _ _ k => k.evOk x z p xw
  | p, xw, .insert _ _ k => k.evOk x z p xw
  | p, xw, .ite _ k₁ k₂ => k₁.evOk x z p xw && k₂.evOk x z p xw
  | p, xw, .hybrid _ _ k₁ k₂ => k₁.evOk x z p xw && k₂.evOk x z p xw
  | p, xw, .find bs k => Branches.evOk x z p xw bs && k.evOk x z p xw
  | p, xw, .get _ ps _ k₁ k₂ =>
    !(Pat.varsList ps).contains z && k₁.evOk x z p xw && k₂.evOk x z p xw
  | p, xw, .call xs _ _ k => !xs.contains z && k.evOk x z p xw

/-- `Body.evOk` in the branches of a `find`. -/
def Branches.evOk (x z : Var) (p xw : Bool) : Branches S Imp → Bool
  | .nil => true
  | .cons us _ _ k rest => !us.any (·.1 == z) && k.evOk x z p xw && Branches.evOk x z p xw rest

end

/-- **The check that `z` is defined only where `x` is**, between the calls of a package: `z` is
not `x`, no draw of the first activation and no argument, and every declaration passes
`Body.evOk`. -/
def Pkg.evOk (x z : Var) (P : Pkg S Imp I) : Bool :=
  x != z && !(P.init.map Prod.fst).contains z &&
    P.declCurs.all fun dc => !(dc.1.2.1.map Prod.fst).contains z && dc.1.2.2.evOk x z false false

/-- The state of a call at the indices `ι` for the flags of `Body.evOk`: `x` is defined at `ι`
when written, and `z` is undefined at `ι` when neither is written. -/
def EvSt (x z : Var) (ι : IdxEnv) (p xw : Bool) (m : Mem S) : Prop :=
  (xw = true → (m.arr x ι.vals).isSome = true) ∧
    (p = false → xw = false → m.arr z ι.vals = none)

section EvPost

variable (ρ : ParamVal) {x z : Var} {ι : IdxEnv}

/-- A write of variables other than `z` keeps the state. -/
theorem EvSt.write_other {p xw : Bool} {m : Mem S} (h : EvSt x z ι p xw m)
    (bs : List (Var × Val S)) (hb : ∀ b ∈ bs, b.1 ≠ z) : EvSt x z ι p xw (m.write ι.vals bs) := by
  have hzb : z ∉ bs.map Prod.fst := fun hm => by
    obtain ⟨b, hb', he⟩ := List.mem_map.1 hm
    exact hb b hb' he
  refine ⟨fun hx => Mem.write_isSome _ _ _ _ _ (h.1 hx), fun hp hx => ?_⟩
  rw [Mem.write_arr_eq_of_not_mem _ z bs m hzb]
  exact h.2 hp hx

/-- A write of one variable updates the flags. -/
theorem EvSt.write_one {p xw : Bool} {m : Mem S} (h : EvSt x z ι p xw m) (y : Var) (v : Val S) :
    EvSt x z ι (evW x z y p xw).1 (evW x z y p xw).2 (m.write ι.vals [(y, v)]) := by
  unfold evW
  split_ifs with hyx hyz
  · subst hyx
    exact ⟨fun _ => Mem.write_isSome_of_mem _ _ _ _ (by simp), fun _ h => by cases h⟩
  · subst hyz
    refine ⟨fun hx => Mem.write_isSome _ _ _ _ _ (h.1 hx), fun hp hx => ?_⟩
    cases xw <;> simp at hp hx
  · exact EvSt.write_other h _ (by simpa using hyz)

/-- At the end of a path, `z` defined at `ι` implies `x` defined there. -/
theorem EvSt.post {xw : Bool} {m : Mem S} (h : EvSt x z ι false xw m) :
    (m.arr z ι.vals).isSome = true → (m.arr x ι.vals).isSome = true := by
  intro hz
  cases xw
  · rw [h.2 rfl rfl] at hz
    cases hz
  · exact h.1 rfl

/-- The index variables of a branch passing `Branches.evOk` are not `z`. -/
theorem Branches.evOk_vars {p xw : Bool} :
    ∀ (bs : Branches S Imp), Branches.evOk x z p xw bs = true → ∀ (j : ℕ) (u : Var × ParamId),
      u ∈ bs.vars j → u.1 ≠ z
  | .nil, _, j, u, hu => by simp [Branches.vars, Branches.query] at hu
  | .cons us _ _ _ _, hok, 0, u, hu => by
    simp only [Branches.vars, Branches.query, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some] at hu
    simp only [Branches.evOk, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq] at hok
    exact hok.1.1 u hu
  | .cons _ _ _ _ rest, hok, j + 1, u, hu => by
    simp only [Branches.evOk, Bool.and_eq_true] at hok
    exact Branches.evOk_vars rest hok.2 j u (by simpa [Branches.vars, Branches.query] using hu)

mutual

/-- **A run of a body passing `Body.evOk` ends with `z[ι]` defined only if `x[ι]` is**, at every
import signature. -/
theorem Body.evPost :
    ∀ (b : Body S Imp) (p xw : Bool) (s : HSt S), b.evOk x z p xw = true →
      EvSt x z ι p xw s.1 →
      Prog.Safe (memH ρ) (fun _ _ => True)
        (fun _ s' => (s'.1.arr z ι.vals).isSome = true → (s'.1.arr x ι.vals).isSome = true)
        (b.lower ρ ι) s
  | .ret _ _, p, _, s, hok, h => by
      have hp : p = false := by simpa [Body.evOk] using hok
      subst hp
      exact ⟨trivial, fun r hr => by
        obtain rfl := memH_read_eq ρ hr
        exact EvSt.post h⟩
  | .yield, p, _, _, hok, h => by
      have hp : p = false := by simpa [Body.evOk] using hok
      subst hp
      exact EvSt.post h
  | .abort _, p, _, s, hok, h => by
      have hp : p = false := by simpa [Body.evOk] using hok
      subst hp
      exact ⟨trivial, fun r hr => by
        obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
        exact EvSt.post h⟩
  | .sample y _ k, p, xw, s, hok, h => ⟨trivial, fun r hr => by
      rcases r with ⟨v, s1⟩
      have e := memH_sample_eq ρ hr
      simp only at e
      subst e
      refine ⟨trivial, fun r' hr' => ?_⟩
      rcases r' with ⟨u, s2⟩
      have e2 := memH_write_eq ρ hr'
      simp only at e2
      subst e2
      exact Body.evPost k _ _ _ hok (EvSt.write_one h y _)⟩
  | .assign y m k, p, xw, s, hok, h => ⟨trivial, fun r hr => by
      obtain rfl := memH_read_eq ρ hr
      refine ⟨trivial, fun r' hr' => ?_⟩
      rcases r' with ⟨u, s2⟩
      have e2 := memH_write_eq ρ hr'
      simp only at e2
      subst e2
      exact Body.evPost k _ _ _ hok (EvSt.write_one h y _)⟩
  | .letPat pt m k₁ k₂, p, xw, s, hok, h => ⟨trivial, fun r hr => by
      obtain rfl := memH_read_eq ρ hr
      refine ⟨trivial, fun r' hr' => ?_⟩
      obtain rfl := memH_matchPat_eq ρ hr'
      simp only [Body.evOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
      dsimp only
      split
      · rename_i bs hbs
        have hv := Pat.matchIn_vars _ pt _ bs hbs
        refine ⟨trivial, fun r'' hr'' => ?_⟩
        rcases r'' with ⟨u, s2⟩
        have e2 := memH_write_eq ρ hr''
        simp only at e2
        subst e2
        have hz : z ∉ pt.vars := by simpa using hok.1.1
        exact Body.evPost k₁ _ _ _ hok.1.2 (EvSt.write_other h _ fun b hb e =>
          hz (e ▸ hv ▸ List.mem_map_of_mem hb))
      · exact Body.evPost k₂ _ _ _ hok.2 h⟩
  | .setCell c m k, p, xw, s, hok, h => ⟨trivial, fun r hr => by
      obtain rfl := memH_read_eq ρ hr
      refine ⟨trivial, fun r' hr' => ?_⟩
      obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
      exact Body.evPost k _ _ _ hok h⟩
  | .ite c k₁ k₂, p, xw, s, hok, h => ⟨trivial, fun r hr => by
      obtain rfl := memH_read_eq ρ hr
      simp only [Body.evOk, Bool.and_eq_true] at hok
      dsimp only
      split_ifs
      · exact Body.evPost k₁ _ _ s hok.1 h
      · exact Body.evPost k₂ _ _ s hok.2 h⟩
  | .find bs k, p, xw, s, hok, h => ⟨trivial, fun r hr => by
      obtain ⟨o, ho, rfl⟩ := memH_find_eq ρ hr
      simp only [Body.evOk, Bool.and_eq_true] at hok
      cases o with
      | none => exact Body.evPost k _ _ s hok.2 h
      | some jv =>
        refine ⟨trivial, fun r' hr' => ?_⟩
        rcases r' with ⟨u, s2⟩
        have e2 := memH_write_eq ρ hr'
        simp only at e2
        subst e2
        obtain ⟨br, hbr, -⟩ := FindQ.holds_of_mem_support ρ _ _ _ _ ho
        exact Branches.evPost bs _ _ jv.1 _ hok.1 (EvSt.write_other h _ fun b hb => by
          obtain ⟨u, hu, e⟩ := mem_findBind hb
          rw [e]
          exact Branches.evOk_vars bs hok.1 _ u hu) ⟨br, hbr⟩⟩
  | .event _ ms k, p, xw, s, hok, h => ⟨trivial, fun r hr => by
      obtain rfl := memH_read_eq ρ hr
      refine ⟨trivial, fun r' hr' => ?_⟩
      obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
      exact Body.evPost k _ _ _ hok h⟩
  | .insert _ ms k, p, xw, s, hok, h => ⟨trivial, fun r hr => by
      obtain rfl := memH_read_eq ρ hr
      refine ⟨trivial, fun r' hr' => ?_⟩
      obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
      exact Body.evPost k _ _ _ hok h⟩
  | .get t ps c k₁ k₂, p, xw, s, hok, h => ⟨trivial, fun r hr => by
      obtain ⟨o, ho, rfl⟩ := memH_get_eq ρ hr
      simp only [Body.evOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
      cases o with
      | none => exact Body.evPost k₂ _ _ s hok.2 h
      | some bs =>
        obtain ⟨ent, -, hm, -⟩ := getDist_mem_support s.1 ι t ps c bs ho
        have hv := Pat.matchList_vars _ ps ent bs hm
        refine ⟨trivial, fun r' hr' => ?_⟩
        rcases r' with ⟨u, s2⟩
        have e2 := memH_write_eq ρ hr'
        simp only at e2
        subst e2
        have hz : z ∉ Pat.varsList ps := by simpa using hok.1.1
        exact Body.evPost k₁ _ _ _ hok.1.2 (EvSt.write_other h _ fun b hb e =>
          hz (e ▸ hv ▸ List.mem_map_of_mem hb))⟩
  | .call xs q ms k, p, xw, s, hok, h => ⟨trivial, fun r hr => by
      obtain rfl := memH_read_eq ρ hr
      refine ⟨trivial, fun r' hr' => ?_⟩
      obtain ⟨a, rfl⟩ := memH_call_eq ρ hr'
      refine ⟨trivial, fun r'' hr'' => ?_⟩
      simp only [Body.evOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
      have hz : z ∉ xs := by simpa using hok.1
      exact Body.evPost k _ _ _ hok.2 (Mem.pred_of_memH_write ρ hr'' (EvSt.write_other h _
        fun b hb e => hz (e ▸ (List.of_mem_zip hb).1)))⟩
  | .hybrid i n b₁ b₀, p, xw, s, hok, h => by
      simp only [Body.evOk, Bool.and_eq_true] at hok
      simp only [Body.lower]
      split
      · exact Body.evPost b₁ _ _ s hok.1 h
      · exact Body.evPost b₀ _ _ s hok.2 h

/-- The run of the branch `j` of a `find` passing `Branches.evOk`. -/
theorem Branches.evPost :
    ∀ (bs : Branches S Imp) (p xw : Bool) (j : ℕ) (s : HSt S),
      Branches.evOk x z p xw bs = true → EvSt x z ι p xw s.1 → (∃ br, bs.query[j]? = some br) →
      Prog.Safe (memH ρ) (fun _ _ => True)
        (fun _ s' => (s'.1.arr z ι.vals).isSome = true → (s'.1.arr x ι.vals).isSome = true)
        (Branches.lowerAt ρ ι bs j) s
  | .nil, _, _, _, _, _, _, ⟨_, hbr⟩ => by simp [Branches.query] at hbr
  | .cons _ _ _ k _, _, _, 0, s, hok, h, _ => by
    simp only [Branches.evOk, Bool.and_eq_true] at hok
    exact Body.evPost k _ _ s hok.1.2 h
  | .cons _ _ _ _ rest, _, _, j + 1, s, hok, h, ⟨br, hbr⟩ => by
    simp only [Branches.evOk, Bool.and_eq_true] at hok
    exact Branches.evPost rest _ _ j s hok.2 h ⟨br, by simpa [Branches.query] using hbr⟩

end

/-- **A call that writes `z` at its indices writes `x` there**: a call of a declaration whose
body passes `Body.evOk`, where `z` is no draw and no argument and is undefined at the indices of
the call, at every import signature. -/
theorem Pkg.callProg_evPost (P : Pkg S Imp I) (started : Bool)
    (xs : List (Var × S.Ty)) (vs : List (Val S)) (b : Body S Imp) (s : HSt S)
    (hinit : z ∉ P.init.map Prod.fst) (hxs : z ∉ xs.map Prod.fst)
    (hlen : xs.length ≤ vs.length) (hok : b.evOk x z false false = true)
    (hy : s.1.arr z ι.vals = none) :
    Prog.Safe (memH ρ) (fun _ _ => True)
      (fun _ s' => (s'.1.arr z ι.vals).isSome = true → (s'.1.arr x ι.vals).isSome = true)
      (P.callProg ρ started ι xs vs b) s := by
  unfold Pkg.callProg
  refine Prog.Safe.bind _ _ _ (mid := fun _ s => s.1.arr z ι.vals = none) ?_ fun _ s' hs' => ?_
  · cases started
    · exact Prog.safe_post_region _ (fun m => m.arr z ι.vals = none)
        (fun m m' h hm => by rw [h _ _ fun hR => hinit hR.1]; exact hm) _ s
        (Prog.Safe.mono (fun _ _ h => h) (fun _ _ _ => trivial) _ _
          (initFold_writesR ρ (fun z w => z ∈ P.init.map Prod.fst ∧ w = []) P.init
            (fun y hy => ⟨List.mem_map_of_mem hy, rfl⟩) s)) hy
    · exact hy
  · refine ⟨trivial, fun r hr => ?_⟩
    rcases r with ⟨u, s2⟩
    have e2 := memH_write_eq ρ hr
    simp only at e2
    subst e2
    have hfst : ((xs.map Prod.fst).zip vs).map Prod.fst = xs.map Prod.fst :=
      List.map_fst_zip (by simpa using hlen)
    refine Body.evPost ρ b false false _ hok ⟨fun h => (by cases h), fun _ _ => ?_⟩
    rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl (by rw [hfst]; exact hxs))]
    exact hs'

end EvPost

section XImpKept

variable (ρ : ParamVal) (enc : ExportEnc S I) {x : Var}

/-- The content of `Pkg.evOk`. -/
theorem Pkg.evOk_spec {z : Var} {P : Pkg S Imp I} (h : P.evOk x z = true) :
    x ≠ z ∧ z ∉ P.init.map Prod.fst ∧ ∀ dc ∈ P.declCurs,
      z ∉ dc.1.2.1.map Prod.fst ∧ dc.1.2.2.evOk x z false false = true := by
  simp only [Pkg.evOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', bne_iff_ne] at h
  exact ⟨h.1.1, by simpa using h.1.2, fun dc hdc =>
    ⟨by simpa using (h.2 dc hdc).1, (h.2 dc hdc).2⟩⟩

end XImpKept

section DropXOver

variable (ρ : ParamVal) (enc : ExportEnc S I) (K : KeyedGame Imp.Q Imp.A) {x : Var}

/-- **An activation keeps `XImp`** for arrays `Z` passing `Pkg.evOk`: from a seed and memory of
`Pkg.SeedInv` at an unused instance before an abort, every outcome of an activation against a
keyed game of the imports has its memory in `XImp`. -/
theorem Pkg.xImp_step_over {P : Pkg S Imp I} (hP : P.WF) (hImp : Imp.WellSized)
    (henc : enc.ArgsSized P) (hpf : enc.IdxPrefixFree) {Z : List Var}
    (hZ : ∀ z ∈ Z, P.evOk x z = true) (k : K.Key) {s : TreeSt I} {m : Mem S} (σ : K.State)
    (a : CvCall I) (hc : P.SeedInv enc s m) (hH : XImp x Z m)
    (hsu : (s.stopped || s.used a.1 a.2.1) = false)
    {z : (TreeSt I × Mem S × K.State) × CvOut I}
    (hz : z ∈ (P.actDistK ρ enc K k s m σ a).support) : XImp x Z z.1.2.1 := by
  have hle := (Pkg.seedInv_step_and_le ρ enc hP hImp henc hpf K k σ a hc hsu hz).2
  intro y hy w hw
  obtain ⟨-, hinit, hall⟩ := Pkg.evOk_spec (hZ y hy)
  by_cases hold : (m.arr y w).isSome
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hH y hy w hold)
    rw [hle x w v hv]
    rfl
  rcases P.actDistK_support_cases ρ enc K k s m σ a hsu hz with
    ⟨-, hm⟩ | ⟨ι, xs, b, out, s', hinst, hx, -, hm⟩
  · rw [hm] at hw
    exact absurd hw hold
  rw [hm] at hw ⊢
  have hsafe := Pkg.callProg_safe ρ P s.started ι xs (enc.arg a.1 a.2.2) b (m, [])
  have hframe := Prog.run_arr_region ρ _ _ _ (Prog.Safe.mono (fun _ _ h => h)
    (fun _ _ _ => trivial) _ _ hsafe) hx
  rcases hframe y w with e | ⟨hy', -, -⟩ | ⟨hy', rfl⟩
  · rw [e] at hw
    exact absurd hw hold
  · exact absurd hy' hinit
  · obtain ⟨hxs, hok⟩ := hall _ (Pkg.inst?_declCurs ρ hc.den hinst)
    obtain ⟨-, -, hdec, -⟩ := Pkg.inst?_entry ρ hP hc.den hinst
    have hfresh := Pkg.SeedInv.fresh_inst ρ enc hc hP hpf (Bool.or_eq_false_iff.1 hsu).2 hinst
      y hy'
    exact Prog.returns_of_safe _ _ (Pkg.callProg_evPost ρ P s.started xs
        (enc.arg a.1 a.2.2) b _ hinit hxs (henc a.1 xs b hdec a.2.2) hok hfresh) hx hw

/-- The call programs of a package and of its bodies with the implied required arrays dropped are
simulated against an oracle from a memory of `XImp`, at an available instance. -/
theorem Pkg.simOver_callProg_dropX {P : Pkg S Imp I} {τ : Type}
    (O : τ → Imp.Q → PMF (Imp.A × τ)) {Z : List Var} (hZ : ∀ z ∈ Z, P.evOk x z = true)
    {ι : IdxEnv} {o : I.Orc} {xs : List (Var × S.Ty)} {b : Body S Imp}
    (hdc : ((o, xs, b), ι.map Prod.fst) ∈ P.declCurs) (started : Bool) (vs : List (Val S))
    (m1 : Mem S) (hH : XImp x Z m1) :
    SimOver ρ O id id (P.callProg ρ started ι xs vs b)
      (P.callProg ρ started ι xs vs (dropT x Z b)) (m1, []) (m1, []) := by
  have hspec := fun z hz => Pkg.evOk_spec (hZ z hz)
  have hxZ : x ∉ Z.filter fun z => !b.defs.contains z := fun h =>
    (hspec x (List.mem_filter.1 h).1).1 rfl
  have inner : ∀ (ML : Mem S) (e : List (S.EvName × List (Val S))), XImp x Z ML →
      SimOver ρ O id id
        (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip vs)) fun _ => b.lower ρ ι)
        (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip vs)) fun _ =>
          (dropT x Z b).lower ρ ι) (ML, e) (ML, e) := by
    intro ML e hL
    refine simOver_write (Body.simOver_dropX ρ O ι hxZ b _ (fun z hz hzb => ?_)
      ((hL.write _ _ fun bv hbv hbz => ?_).sub fun z hz => (List.mem_filter.1 hz).1))
    · simp only [List.mem_filter, Bool.not_eq_true'] at hz
      exact (by simpa using hz.2 : z ∉ b.defs) hzb
    · exact (hspec bv.1 hbz).2.2 _ hdc |>.1 (List.of_mem_zip hbv).1
  unfold Pkg.callProg
  cases started
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold Pkg.initProg
    exact simOver_initFold (P.init.map Prod.fst) (fun _ _ => True) (post := fun _ _ => True)
      (Rel := fun ML MR => ML = MR ∧ XImp x Z ML)
      (fun ML MR y v hy hr => ⟨by rw [hr.1], hr.2.write _ _ fun bv hbv hbz => by
        simp only [List.mem_singleton] at hbv
        subst hbv
        exact (hspec _ hbz).2.1 hy⟩)
      (fun ML MR e hr _ => by rw [← hr.1]; exact inner ML e hr.2)
      P.init m1 m1 [] (fun xt hxt => List.mem_map_of_mem hxt) ⟨rfl, hH⟩
      (Prog.safe_true (memH ρ) _ _)
  · exact inner m1 [] hH

/-- **Realization with the implied required arrays dropped, over imports.** In a well-formed
package with sized arguments and prefix-free indices, for arrays `Z` each defined only where `x`
is (`Pkg.evOk`), the package and the package whose `find`s omit the required `x[ix]` where they
require an array of `Z` at `ix` realize each other at distance `0` over every keyed game `K` of
the imports. -/
theorem Pkg.realizes_sysOver_dropX {P : Pkg S Imp I} (hP : P.WF) (hImp : Imp.WellSized)
    (henc : enc.ArgsSized P) (hpf : enc.IdxPrefixFree) {Z : List Var}
    (hZ : ∀ z ∈ Z, P.evOk x z = true) :
    Realizes (P.sysOver ρ enc K) ((P.mapBody (dropT x Z)).sysOver ρ enc K) fun _ _ => 0 := by
  refine P.realizes_sysOver_mapBody_conf ρ enc K (dropT x Z) id
    (fun s m => P.SeedInv enc s m ∧ XImp x Z m) ⟨P.seedInv_init enc, fun z _ w hw => ?_⟩ rfl
    (fun _ _ _ _ _ _ => rfl)
    (fun k s m σ a hc hsu z hz =>
      ⟨(Pkg.seedInv_step_and_le ρ enc hP hImp henc hpf K k σ a hc.1 hsu hz).1,
        Pkg.xImp_step_over ρ enc K hP hImp henc hpf hZ k σ a hc.1 hc.2 hsu hz⟩)
    fun k s m a ι xs b hc hsu hi => ?_
  · rw [(P.seedInv_init enc).unstarted rfl] at hw
    cases hw
  · exact Pkg.simOver_callProg_dropX ρ (K.oracle k) hZ (Pkg.inst?_declCurs ρ hc.1.den hi) _ _ _
      hc.2

end DropXOver

/-! ## The pass -/

/-- The value of the closed term that replaces `M` at the kept definitions. -/
noncomputable def keepVal (keep : Option (Exp S)) : Option (Val S) :=
  keep.map fun c => c.eval ((Mem.empty S).env [])

/-- The replication indices of the first declaration defining `x`. -/
def Pkg.defCur (x : Var) (P : Pkg S Imp I) : Option (List RepIdx) :=
  (P.declCurs.find? fun dc => dc.1.2.2.defs.contains x).map Prod.snd

/-- The replication indices at which a term reads its arrays: those of its first read, and none
for a term reading no array. -/
def readIx (M : Exp S) : Option (List RepIdx) :=
  match M.firstIx with
  | none => some []
  | some ix => idxVars? ix

mutual

/-- The variables required by a branch of a `find` at the same index terms as `x`. -/
def Body.xWits (x : Var) : Body S Imp → List Var
  | .ret .. | .yield | .abort _ => []
  | .sample _ _ k | .assign _ _ k | .setCell _ _ k | .event _ _ k | .insert _ _ k
  | .call _ _ _ k => k.xWits x
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ =>
    k₁.xWits x ++ k₂.xWits x
  | .find bs k => Branches.xWits x bs ++ k.xWits x

/-- `Body.xWits` in the branches of a `find`. -/
def Branches.xWits (x : Var) : Branches S Imp → List Var
  | .nil => []
  | .cons _ defd _ k rest =>
    defd.filterMap (fun d => if d.1 != x && defd.any (fun d' => d'.1 == x && d'.2 == d.2)
      then some d.1 else none) ++ k.xWits x ++ Branches.xWits x rest

end

/-- **CryptoVerif's `remove_assign` of a term reading arguments and variables defined before it.**
The term `M` of the first definition `x <- M`, at the replication indices `is` of the first
declaration defining `x`, reads the variables `V` it reads in arrays at a prefix `js` of `is`
(none for a term reading no array); every read `x[ix]`, in the conditions of `find`s too, becomes
`M` with `ix` for `is`, and a required `x[ix]` of a branch is preceded by the variables of `V` at
the prefix of `ix` of the length of `js`. With `keep = some c`, for a closed term `c`, the
definitions of `x` become `x <- c`. With `keep = none` they are removed by `dropDead`, which
refuses when a test of the definedness of `x` remains; before it, a required `x[ix]` is dropped
from a branch requiring at `ix` a variable `z` defined only where `x` is (`Pkg.evOk`) and not
written by the declaration. The side conditions: `js` a prefix of `is`, `is` distinct, `x` not in
`V` and no draw of the first activation, no draw of the first activation in `V`, `x` in no guard,
the check `Pkg.argOk`, and a well-formed substituted game when a required array is dropped;
`none` otherwise. -/
def removeAssignArg (x : Var) (keep : Option (Exp S)) (P : Pkg S Imp I) :
    Option (Pkg S Imp I) :=
  match P.assignOf x, P.defCur x with
  | some M, some is =>
    match readIx M with
    | none => none
    | some js =>
      if js.isPrefixOf is && M.readsAt M.arrVars (js.map .idx) && decide is.Nodup &&
          !M.arrVars.contains x &&
          !(P.init.map Prod.fst).contains x && (P.init.all fun y => !M.arrVars.contains y.1) &&
          keep.all Exp.closedB && P.allDecl (fun _ _ g => g.all fun c => !c.occurs x) &&
          P.argOk x M M.arrVars is js then
        match keep with
        | some c => some (P.mapBody (Body.raS x (rrSubst x M is) M.arrVars js.length c))
        | none =>
          let G1 := P.mapBody (Body.raS x (rrSubst x M is) M.arrVars js.length M)
          let Z := (G1.declCurs.flatMap fun dc => dc.1.2.2.xWits x).filter fun z => G1.evOk x z
          if Z.isEmpty then dropDead [x] G1
          else if G1.wfB then dropDead [x] (G1.mapBody (dropT x Z)) else none
      else none
  | _, _ => none

/-- The content of `Pkg.argOk` at a declaration. -/
theorem Pkg.argOk_spec {x : Var} {M : Exp S} {V : List Var} {is js : List RepIdx}
    {P : Pkg S Imp I} (h : P.argOk x M V is js = true) {dc} (hdc : dc ∈ P.declCurs) :
    x ∉ dc.1.2.1.map Prod.fst ∧
      ((!(dc.1.2.1.map Prod.fst ++ dc.1.2.2.defs).any V.contains) = false → dc.2 = js) ∧
      dc.1.2.2.argOk x M V is (decide (dc.2 = is)) (decide (dc.2 = js))
        (!(dc.1.2.1.map Prod.fst ++ dc.1.2.2.defs).any V.contains) (dc.1.2.1.map Prod.fst) =
          true := by
  have h' := List.all_eq_true.1 h dc hdc
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at h'
  refine ⟨by simpa using h'.1.1, fun hf => ?_, h'.2⟩
  rcases h'.1.2 with h1 | h1
  · rw [h1] at hf
    cases hf
  · exact h1

section Sound

variable (ρ : ParamVal) (enc : ExportEnc S I) {x : Var} {M : Exp S} {V : List Var}
  {is js : List RepIdx}

/-- The invariant depends only on the arrays of `x` and of `V`. -/
theorem RaInv.of_agree (hM : M.readsAt V (js.map .idx) = true) {m m' : Mem S}
    (h : ∀ z, (z = x ∨ z ∈ V) → m'.arr z = m.arr z) (hinv : RaInv x M V is js m) :
    RaInv x M V is js m' := by
  refine ⟨fun w v hv hw => ?_, fun w hw z hz => ?_⟩
  · rw [h x (Or.inl rfl)] at hv
    obtain ⟨hl, hv'⟩ := hinv.1 w v hv hw
    exact ⟨hl, hv'.trans (Exp.eval_zip_congr_at_prefix hM fun y hy => by rw [h y (Or.inr hy)]).symm⟩
  · rw [h x (Or.inl rfl)] at hw
    rw [h z (Or.inr hz)]
    exact hinv.2 w hw z hz

/-- A call at indices of the length of `js` whose declaration writes a variable of `V` finds `x`
undefined at every extension of its indices. -/
theorem raInv_fresh {m : Mem S} (hinv : RaInv x M V is js m) {ι : IdxEnv} {Z : List Var}
    (hfresh : ∀ z ∈ Z, m.arr z ι.vals = none) (hZ : (!Z.any V.contains) = false)
    (hl : ι.vals.length = js.length) : ∀ w, ι.vals <+: w → m.arr x w = none := by
  simp only [Bool.not_eq_false', List.any_eq_true, List.contains_iff_mem] at hZ
  obtain ⟨z, hz, hzV⟩ := hZ
  intro w hw
  cases hx : m.arr x w with
  | none => rfl
  | some v =>
    have := hinv.2 w (by simp [hx]) z hzV
    rw [← hl, ← List.prefix_iff_eq_take.1 hw, hfresh z hz] at this
    cases this

/-- **A call keeps the invariant**: a call of a declaration of a package with imports passing the
check from a memory of the invariant where its arguments and the variables its body defines are
undefined at its indices. -/
theorem Pkg.callProg_raInv {G : Pkg S Imp I} (hM : M.readsAt V (js.map .idx) = true)
    (hjs : js <+: is) (hxV : x ∉ V) (hn : is.Nodup) (hVM : ∀ z ∈ V, z ∈ M.arrVars)
    (hinitx : x ∉ G.init.map Prod.fst)
    (hinitV : ∀ y ∈ G.init, y.1 ∉ V) (hok : G.argOk x M V is js = true) {o : I.Orc}
    {ι : IdxEnv} {xs : List (Var × S.Ty)} {b : Body S Imp}
    (hdc : ((o, xs, b), ι.map Prod.fst) ∈ G.declCurs) (started : Bool) (vs : List (Val S))
    (hlen : xs.length ≤ vs.length) (m1 : Mem S) (hinv : RaInv x M V is js m1)
    (hfresh : ∀ z ∈ xs.map Prod.fst ++ b.defs, m1.arr z ι.vals = none)
    {post : Out S → HSt S → Prop}
    (hs : Prog.Safe (memH ρ) CvOp.ReadsDefd post (G.callProg ρ started ι xs vs b) (m1, [])) :
    Prog.Safe (memH ρ) (fun _ _ => True) (fun _ s' => RaInv x M V is js s'.1)
      (G.callProg ρ started ι xs vs b) (m1, []) := by
  obtain ⟨hxs, hcj, hb⟩ := Pkg.argOk_spec hok hdc
  set xm₀ := !(xs.map Prod.fst ++ b.defs).any V.contains with hxm₀
  have hx0 : xm₀ = false → ∀ w, ι.vals <+: w → m1.arr x w = none := fun h =>
    raInv_fresh hinv hfresh h (by
      have e := hcj h
      simp only at e
      simp [IdxEnv.vals, ← e])
  unfold Pkg.callProg at hs ⊢
  refine Prog.Safe.bind_of _ _ _
    (mid := fun _ s => RaInv x M V is js s.1 ∧
      (xm₀ = false → ∀ w, ι.vals <+: w → s.1.arr x w = none)) ?_ hs
    fun _ s hs hs' => ⟨trivial, fun r hr => ?_⟩
  · cases started
    · refine Prog.safe_post_region _
        (fun m => RaInv x M V is js m ∧ (xm₀ = false → ∀ w, ι.vals <+: w → m.arr x w = none))
        (fun m m' h hm => ⟨RaInv.of_agree hM (fun z hz => ?_) hm.1,
          fun hf w hw => by rw [h x w fun hR => hinitx hR.1]; exact hm.2 hf w hw⟩) _ _
        (Prog.Safe.mono (fun _ _ h => h) (fun _ _ _ => trivial) _ _
          (initFold_writesR ρ (fun z w => z ∈ G.init.map Prod.fst ∧ w = []) G.init
            (fun y hy => ⟨List.mem_map_of_mem hy, rfl⟩) _)) ⟨hinv, hx0⟩
      funext w
      refine h z w fun hR => ?_
      obtain ⟨yt, hyt, rfl⟩ := List.mem_map.1 hR.1
      rcases hz with hz | hz
      · exact hinitx (hz ▸ List.mem_map_of_mem hyt)
      · exact hinitV yt hyt hz
    · exact ⟨hinv, hx0⟩
  · have hs2 := hs'.2 r hr
    rcases r with ⟨u, s2⟩
    have e2 := memH_write_eq ρ hr
    simp only at e2
    subst e2
    have hfst : ((xs.map Prod.fst).zip vs).map Prod.fst = xs.map Prod.fst :=
      List.map_fst_zip (by simpa using hlen)
    have hst := RaSt.write (ι := ι) (xm := xm₀) (K := []) (Y := xs.map Prod.fst) hM hjs hn
      ⟨hs.1, by simp, hs.2⟩ ((xs.map Prod.fst).zip vs)
      (fun bv hbv he => hxs (he ▸ (List.of_mem_zip hbv).1))
      (fun bv hbv hbV => by
        rw [hxm₀]
        simp only [Bool.not_eq_false', List.any_eq_true, List.contains_iff_mem]
        exact ⟨bv.1, List.mem_append_left _ (List.of_mem_zip hbv).1, hbV⟩)
      fun z hz => by rw [hfst]; exact hz
    rw [List.append_nil] at hst
    exact Body.lower_raSt ρ hM hjs hxV hn hVM ι _ _ (fun h => by simpa using h) b xm₀ _ hb _ hst
      _ hs2

/-- **The call programs of a package and of its substituted bodies are simulated against an
oracle** from a memory of the invariant where the arguments and the variables the body defines
are undefined at the indices of the call, and its image under the map. -/
theorem Pkg.simOver_callProg_raS {P : Pkg S Imp I} {τ : Type}
    (O : τ → Imp.Q → PMF (Imp.A × τ)) (hM : M.readsAt V (js.map .idx) = true)
    (hjs : js <+: is) (hxV : x ∉ V) (hn : is.Nodup) (hVM : ∀ z ∈ V, z ∈ M.arrVars)
    (hinitx : x ∉ P.init.map Prod.fst)
    (hinitV : ∀ y ∈ P.init, y.1 ∉ V) (hok : P.argOk x M V is js = true) (cv : Option (Val S))
    (Kt : Exp S)
    (hKt : ∀ (m : Mem S) (ι : IdxEnv),
      Kt.eval ((raMap x cv m).env ι) = cv.getD (M.eval (m.env ι))) {o : I.Orc}
    {ι : IdxEnv} {xs : List (Var × S.Ty)} {b : Body S Imp}
    (hdc : ((o, xs, b), ι.map Prod.fst) ∈ P.declCurs) (started : Bool) (vs : List (Val S))
    (hlen : xs.length ≤ vs.length) (m1 : Mem S) (hinv : RaInv x M V is js m1)
    (hfresh : ∀ z ∈ xs.map Prod.fst ++ b.defs, m1.arr z ι.vals = none)
    {post : Out S → HSt S → Prop}
    (hs : Prog.Safe (memH ρ) CvOp.ReadsDefd post (P.callProg ρ started ι xs vs b) (m1, [])) :
    SimOver ρ O (raMap x cv) id (P.callProg ρ started ι xs vs b)
      (P.callProg ρ started ι xs vs (b.raS x (rrSubst x M is) V js.length Kt)) (m1, [])
      (raMap x cv m1, []) := by
  obtain ⟨hxs, hcj, hb⟩ := Pkg.argOk_spec hok hdc
  set xm₀ := !(xs.map Prod.fst ++ b.defs).any V.contains with hxm₀
  have hx0 : xm₀ = false → ∀ w, ι.vals <+: w → m1.arr x w = none := fun h =>
    raInv_fresh hinv hfresh h (by
      have e := hcj h
      simp only at e
      simp [IdxEnv.vals, ← e])
  have hfst : ((xs.map Prod.fst).zip vs).map Prod.fst = xs.map Prod.fst :=
    List.map_fst_zip (by simpa using hlen)
  have hbx : ∀ bv ∈ (xs.map Prod.fst).zip vs, bv.1 ≠ x :=
    fun bv hbv he => hxs (he ▸ (List.of_mem_zip hbv).1)
  have hcall : ∀ (ML : Mem S) (e : List (S.EvName × List (Val S)))
      (post : Out S → HSt S → Prop),
      RaInv x M V is js ML → (xm₀ = false → ∀ w, ι.vals <+: w → ML.arr x w = none) →
      Prog.Safe (memH ρ) CvOp.ReadsDefd post
        (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip vs)) fun _ => b.lower ρ ι)
        (ML, e) →
      SimOver ρ O (raMap x cv) id
        (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip vs)) fun _ => b.lower ρ ι)
        (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip vs)) fun _ =>
          (b.raS x (rrSubst x M is) V js.length Kt).lower ρ ι) (ML, e) (raMap x cv ML, e) := by
    intro ML e post hinvL hxL hs'
    refine simOver_write ?_
    rw [← raMap_write x cv ι.vals _ ML hbx]
    have hst := RaSt.write (ι := ι) (xm := xm₀) (K := []) (Y := xs.map Prod.fst) hM hjs hn
      ⟨hinvL, by simp, hxL⟩ ((xs.map Prod.fst).zip vs) hbx
      (fun bv hbv hbV => by
        rw [hxm₀]
        simp only [Bool.not_eq_false', List.any_eq_true, List.contains_iff_mem]
        exact ⟨bv.1, List.mem_append_left _ (List.of_mem_zip hbv).1, hbV⟩)
      fun z hz => by rw [hfst]; exact hz
    rw [List.append_nil] at hst
    exact Body.simOver_raS ρ O cv Kt hM hjs hxV hn hVM hKt ι _ _ (fun h => by simpa using h) b
      xm₀ _ hb _ e post hst (hs'.2 _ (.ret _))
  unfold Pkg.callProg at hs ⊢
  cases hstarted : started
  · simp only [hstarted, Bool.false_eq_true, ↓reduceIte] at hs ⊢
    unfold Pkg.initProg at hs ⊢
    exact simOver_initFold (P.init.map Prod.fst) CvOp.ReadsDefd
      (Rel := fun ML MR => MR = raMap x cv ML ∧ RaInv x M V is js ML ∧
        (xm₀ = false → ∀ w, ι.vals <+: w → ML.arr x w = none))
      (fun ML MR y v hy hr => by
        obtain ⟨yt, hyt, rfl⟩ := List.mem_map.1 hy
        have hyx : yt.1 ≠ x := fun he => hinitx (he ▸ hy)
        refine ⟨by rw [hr.1, raMap_write x cv [] _ ML (by simpa using hyx)],
          RaInv.write hM hr.2.1 _ _ (by simpa using ⟨hyx, hinitV yt hyt⟩), fun hf w hw => ?_⟩
        rw [Mem.write_arr_eq_of_not_mem _ x _ ML (by simpa using Ne.symm hyx)]
        exact hr.2.2 hf w hw)
      (fun ML MR e hr hs' => by
        rw [hr.1]
        exact hcall ML e _ hr.2.1 hr.2.2 hs')
      P.init m1 (raMap x cv m1) [] (fun xt hxt => List.mem_map_of_mem hxt)
      ⟨rfl, hinv, hx0⟩ hs
  · simp only [hstarted, ↓reduceIte] at hs ⊢
    exact hcall m1 [] _ hinv hx0 hs

/-- **An activation keeps the invariant of `removeAssignArg`**: from a seed and memory of the
invariant `Pkg.SeedInv` with the facts over array reads, at an unused instance before an abort,
every outcome of an activation against a keyed game of the imports has its memory in `RaInv`. -/
theorem Pkg.raInv_step_over {P : Pkg S Imp I} (hP : P.WF) (hImp : Imp.WellSized)
    (henc : enc.ArgsSized P) (hpf : enc.IdxPrefixFree) (hM : M.readsAt V (js.map .idx) = true)
    (hjs : js <+: is) (hxV : x ∉ V) (hn : is.Nodup) (hVM : ∀ z ∈ V, z ∈ M.arrVars)
    (hinitx : x ∉ P.init.map Prod.fst) (hinitV : ∀ y ∈ P.init, y.1 ∉ V)
    (hok : P.argOk x M V is js = true) (K : KeyedGame Imp.Q Imp.A) (k : K.Key) {s : TreeSt I}
    {m : Mem S} (σ : K.State) (a : CvCall I) (hc : P.SeedInv enc s m)
    (hd : P.DenArrInv (s.denSt m)) (hinv : RaInv x M V is js m)
    (hsu : (s.stopped || s.used a.1 a.2.1) = false)
    {z : (TreeSt I × Mem S × K.State) × CvOut I}
    (hz : z ∈ (P.actDistK ρ enc K k s m σ a).support) : RaInv x M V is js z.1.2.1 := by
  rcases P.actDistK_support_cases ρ enc K k s m σ a hsu hz with
    ⟨-, hm⟩ | ⟨ι, xs, b, out, s', hinst, hx, -, hm⟩
  · rw [hm]
    exact hinv
  rw [hm]
  obtain ⟨-, -, hdec, -⟩ := Pkg.inst?_entry ρ hP hc.den hinst
  exact Prog.returns_of_safe _ _ (Pkg.callProg_raInv ρ hM hjs hxV hn hVM hinitx hinitV hok
    (Pkg.inst?_declCurs ρ hc.den hinst) s.started (enc.arg a.1 a.2.2)
    (henc a.1 xs b hdec a.2.2) m hinv
    (Pkg.SeedInv.fresh_inst ρ enc hc hP hpf (Bool.or_eq_false_iff.1 hsu).2 hinst)
    (Pkg.den_readsDefd ρ hP hImp henc hc.den hd a.2.2 hinst)) hx

/-- **Realization by the substituted bodies over imports.** In a well-formed package with sized
arguments and prefix-free indices passing the side conditions, whose imported operations answer
with as many values as their result types, the package and the package with its bodies
substituted realize each other at distance `0` over every keyed game `K` of the imports, the
definitions of `x` taking the term `Kt` whose value at the image of a memory is the image of the
value of `M`. -/
theorem Pkg.realizes_sysOver_raS {P : Pkg S Imp I} (hP : P.WF) (hImp : Imp.WellSized)
    (henc : enc.ArgsSized P) (hpf : enc.IdxPrefixFree) (hM : M.readsAt V (js.map .idx) = true)
    (hjs : js <+: is) (hxV : x ∉ V) (hn : is.Nodup) (hVM : ∀ z ∈ V, z ∈ M.arrVars)
    (hinitx : x ∉ P.init.map Prod.fst) (hinitV : ∀ y ∈ P.init, y.1 ∉ V)
    (hg : P.allDecl (fun _ _ g => g.all fun c => !c.occurs x) = true)
    (hok : P.argOk x M V is js = true) (cv : Option (Val S)) (Kt : Exp S)
    (hKt : ∀ (m : Mem S) (ι : IdxEnv),
      Kt.eval ((raMap x cv m).env ι) = cv.getD (M.eval (m.env ι)))
    (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P.sysOver ρ enc K)
      ((P.mapBody (Body.raS x (rrSubst x M is) V js.length Kt)).sysOver ρ enc K)
      fun _ _ => 0 := by
  refine P.realizes_sysOver_mapBody_conf ρ enc K _ (raMap x cv)
    (fun s m => P.SeedInv enc s m ∧ P.DenArrInv (s.denSt m) ∧ RaInv x M V is js m)
    ⟨P.seedInv_init enc, P.denArrInv_initSt, fun w v hv => ?_, fun w hw => ?_⟩
    (raMap_initMem x cv P) (fun s m _ o ĩ vs => ?_)
    (fun k s m σ a hc hsu z hz =>
      ⟨(Pkg.seedInv_step_and_le ρ enc hP hImp henc hpf K k σ a hc.1 hsu hz).1,
        Pkg.denArrInv_step_over ρ enc hP hImp henc hpf K k σ a hc.1 hc.2.1 hsu hz,
        Pkg.raInv_step_over ρ enc hP hImp henc hpf hM hjs hxV hn hVM hinitx hinitV hok K k σ a
          hc.1 hc.2.1 hc.2.2 hsu hz⟩)
    fun k s m a ι xs b hc hsu hi => ?_
  · cases hv
  · cases hw
  · have hgx := P.guardOk_erase ρ [x] (fun av o ĩ ι g hgd c hc y hy => by
      obtain ⟨xs, b, hgb⟩ := Pkg.allDecl_guard? ρ _ P hg hgd
      simp only [List.mem_singleton] at hy
      subst hy
      simpa using List.all_eq_true.1 hgb c hc)
    rw [← hgx, raMap_erase, hgx]
  · obtain ⟨o, i, a'⟩ := a
    obtain ⟨-, -, hdec, -⟩ := Pkg.inst?_entry ρ hP hc.1.den hi
    exact Pkg.simOver_callProg_raS ρ (K.oracle k) hM hjs hxV hn hVM hinitx hinitV hok cv Kt hKt
      (Pkg.inst?_declCurs ρ hc.1.den hi) _ _ (henc o xs b hdec a') _ hc.2.2
      (Pkg.SeedInv.fresh_inst ρ enc hc.1 hP hpf (Bool.or_eq_false_iff.1 hsu).2 hi)
      (Pkg.den_readsDefd ρ hP hImp henc hc.1.den hc.2.1 a' hi)

/-- **Soundness of `removeAssignArg` over imports, the definition kept.** A well-formed package
with sized arguments and prefix-free indices whose imported operations answer with as many values
as their result types, and the package `removeAssignArg x keep` returns with a kept definition
(`keep = some c`, `c` a closed term), realize each other at distance `0` over every keyed game `K`
of the imports. The form `keep = none`, which removes the definition with `dropDead`, is not
covered. -/
theorem removeAssignArg_sound_over {keep : Option (Exp S)} {P P' : Pkg S Imp I} (hP : P.WF)
    (hImp : Imp.WellSized) (henc : enc.ArgsSized P) (hpf : enc.IdxPrefixFree)
    (hkeep : keep.isSome = true) (h : removeAssignArg x keep P = some P')
    (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K) fun _ _ => 0 := by
  unfold removeAssignArg at h
  split at h
  · rename_i M' is' _ _
    split at h
    · cases h
    rename_i js' _
    split_ifs at h with hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpre, hM⟩, hn⟩, hxV⟩, hxi⟩, hiV⟩, hkc⟩, hg⟩, hok⟩ := hc
    have hjs : js' <+: is' := List.isPrefixOf_iff_prefix.1 hpre
    have hxV' : x ∉ M'.arrVars := by simpa using hxV
    have hxi' : x ∉ P.init.map Prod.fst := by simpa using hxi
    have hiV' : ∀ y ∈ P.init, y.1 ∉ M'.arrVars := fun y hy => by
      simpa using List.all_eq_true.1 hiV y hy
    cases keep with
    | some c =>
      cases h
      refine Pkg.realizes_sysOver_raS ρ enc hP hImp henc hpf hM hjs hxV' hn (fun _ h => h) hxi'
        hiV' hg hok (keepVal (some c)) c (fun m ι => ?_) K
      simp only [keepVal, Option.map_some, Option.getD_some]
      exact Exp.eval_closed _ _ c (by simpa using hkc)
    | none => cases hkeep
  · cases h

end Sound

section SoundAll

variable (ρ : ParamVal) (enc : ExportEnc S I) (K : KeyedGame Imp.Q Imp.A) {x : Var}

/-- **Soundness of `removeAssignArg` over imports.** A well-formed package with sized arguments
and prefix-free indices whose imported operations answer with as many values as their result
types, and the package `removeAssignArg x keep` returns, realize each other at distance `0` over
every keyed game `K` of the imports. The form `keep = some c` is `Pkg.realizes_sysOver_raS`; the
form `keep = none` adds `Pkg.realizes_sysOver_dropX` and `dropDead_sound_over`. -/
theorem removeAssignArg_sound_over_all {keep : Option (Exp S)} {P P' : Pkg S Imp I} (hP : P.WF)
    (hImp : Imp.WellSized) (henc : enc.ArgsSized P) (hpf : enc.IdxPrefixFree)
    (h : removeAssignArg x keep P = some P') :
    Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K) fun _ _ => 0 := by
  unfold removeAssignArg at h
  split at h
  · rename_i M' is' _ _
    split at h
    · cases h
    rename_i js' _
    split_ifs at h with hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hpre, hM⟩, hn⟩, hxV⟩, hxi⟩, hiV⟩, hkc⟩, hg⟩, hok⟩ := hc
    have hjs : js' <+: is' := List.isPrefixOf_iff_prefix.1 hpre
    have hxV' : x ∉ M'.arrVars := by simpa using hxV
    have hxi' : x ∉ P.init.map Prod.fst := by simpa using hxi
    have hiV' : ∀ y ∈ P.init, y.1 ∉ M'.arrVars := fun y hy => by
      simpa using List.all_eq_true.1 hiV y hy
    cases keep with
    | some c =>
      cases h
      refine Pkg.realizes_sysOver_raS ρ enc hP hImp henc hpf hM hjs hxV' hn (fun _ h => h) hxi'
        hiV' hg hok (keepVal (some c)) c (fun m ι => ?_) K
      simp only [keepVal, Option.map_some, Option.getD_some]
      exact Exp.eval_closed _ _ c (by simpa using hkc)
    | none =>
      have h₂ := Pkg.realizes_sysOver_raS ρ enc hP hImp henc hpf hM hjs hxV' hn (fun _ h => h)
        hxi' hiV' hg hok none M' (fun _ _ => rfl) K
      have hs₁ : enc.ArgsSized (P.mapBody (Body.raS x (rrSubst x M' is') M'.arrVars js'.length
          M')) := ExportEnc.argsSized_mapBody _ henc
      simp only at h
      split_ifs at h with hZ hwf
      · have h₃ := h₂.trans (dropDead_sound_over ρ enc K [x] hImp hs₁ h)
        simp only [add_zero] at h₃
        exact h₃
      · have h₃ := h₂.trans (Pkg.realizes_sysOver_dropX ρ enc K (x := x)
          (Z := ((P.mapBody (Body.raS x (rrSubst x M' is') M'.arrVars js'.length M')).declCurs
            |>.flatMap fun dc => dc.1.2.2.xWits x).filter fun z =>
              (P.mapBody (Body.raS x (rrSubst x M' is') M'.arrVars js'.length M')).evOk x z)
          (Pkg.wfB_sound _ hwf) hImp hs₁ hpf fun z hz => (List.mem_filter.1 hz).2)
        have h₄ := h₃.trans (dropDead_sound_over ρ enc K [x] hImp
          (ExportEnc.argsSized_mapBody _ hs₁) h)
        simp only [add_zero] at h₄
        exact h₄
  · cases h

/-- **Soundness of `removeAssignArg`.** In a well-formed game with sized arguments and prefix-free
indices, the game and the game `removeAssignArg x keep` returns are indistinguishable with bound
`0`, from `removeAssignArg_sound_over_all` over the empty imports. -/
theorem removeAssignArg_sound {keep : Option (Exp S)} {G G' : Game S I} (hG : G.WF)
    (henc : enc.ArgsSized G) (hpf : enc.IdxPrefixFree) (h : removeAssignArg x keep G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 :=
  Pkg.realizes_game_of_over ρ enc
    (removeAssignArg_sound_over_all ρ enc emptyImpKeyed hG ImpSig.wellSized_empty henc hpf h)

end SoundAll

/-! ## The certified pass and the step -/

/-- The certified pass of `removeAssignArg x keep`: hypothesis the sized encoded arguments and the
prefix-free indices, bound `0` (`removeAssignArg_sound`). -/
def PassCert.removeAssignArg (x : Var) (keep : Option (Exp S)) : PassCert S I where
  pass := GameLang.removeAssignArg x keep
  Hyp _ enc G := enc.ArgsSized G ∧ enc.IdxPrefixFree
  bound _ _ _ _ _ := 0
  sound ρ enc _ _ hG hH hs := removeAssignArg_sound ρ enc hG hH.1 hH.2 hs

namespace Step

variable {Sd : Exp S → Exp S → PathFacts S → Prop}

/-- **The step `removeAssignArg x keep`**: CryptoVerif's `remove_assign` of `x`, whose reads at
other indices are replaced. -/
def removeAssignArg (x : Var) (keep : Option (Exp S)) : Step S I Sd :=
  .cert (.removeAssignArg x keep)

/-- The checker at the step `removeAssignArg`: the unfolding of `Step.run` at the step. -/
theorem removeAssignArg_run (x : Var) (keep : Option (Exp S)) (G : Game S I) :
    (removeAssignArg (Sd := Sd) x keep).run G =
      (GameLang.removeAssignArg x keep G).bind fun G' => if G'.wfB then some G' else none :=
  rfl

/-- The bound of the step `removeAssignArg` is `0`: the unfolding of `Step.bound` at the step. -/
theorem removeAssignArg_bound (ρ : ParamVal) (enc : ExportEnc S I) (x : Var)
    (keep : Option (Exp S)) (G : Game S I) :
    (removeAssignArg (Sd := Sd) x keep).bound ρ enc G = fun _ _ => 0 :=
  rfl

end Step

/-! ## Along a signature map -/

section Maps

variable {S' : CvSig} (m : CvSig.Map S S') {Imp' : ImpSig S'} (mi : ImpSig.Map m Imp Imp')

mutual

/-- `Exp.xCov` along a signature map. -/
theorem Exp.xCov_mapSig (x : Var) (D : List (List (Exp S))) :
    ∀ e : Exp S, (e.mapSig m).xCov x (D.map (Exp.mapSigList m)) = e.xCov x D
  | .var y ix => by
    have h : decide (Exp.mapSigList m ix ∈ D.map (Exp.mapSigList m)) = decide (ix ∈ D) :=
      decide_eq_decide.2 (List.mem_map_of_injective fun a b h => (Exp.mapSigList_eq_iff m a b).1 h)
    simp only [Exp.mapSig, Exp.xCov, Exp.xCovList_mapSig x D ix, h]
  | .idx _ => rfl
  | .cell _ => rfl
  | .isDef _ ix => by simp only [Exp.mapSig, Exp.xCov, Exp.xCovList_mapSig x D ix]
  | .app _ args => by simp only [Exp.mapSig, Exp.xCov, Exp.xCovList_mapSig x D args]

/-- `Exp.xCovList` along a signature map. -/
theorem Exp.xCovList_mapSig (x : Var) (D : List (List (Exp S))) :
    ∀ es : List (Exp S),
      Exp.xCovList x (D.map (Exp.mapSigList m)) (Exp.mapSigList m es) = Exp.xCovList x D es
  | [] => rfl
  | e :: es => by
    simp only [Exp.mapSigList, Exp.xCovList, Exp.xCov_mapSig x D e, Exp.xCovList_mapSig x D es]

end

mutual

/-- `Exp.xLen` along a signature map. -/
theorem Exp.xLen_mapSig (x : Var) (n : ℕ) : ∀ e : Exp S, (e.mapSig m).xLen x n = e.xLen x n
  | .var _ ix => by
    simp only [Exp.mapSig, Exp.xLen, Exp.xLenList_mapSig x n ix]
    rw [Exp.mapSigList_eq_map, List.length_map]
  | .idx _ => rfl
  | .cell _ => rfl
  | .isDef _ ix => by simp only [Exp.mapSig, Exp.xLen, Exp.xLenList_mapSig x n ix]
  | .app _ args => by simp only [Exp.mapSig, Exp.xLen, Exp.xLenList_mapSig x n args]

/-- `Exp.xLenList` along a signature map. -/
theorem Exp.xLenList_mapSig (x : Var) (n : ℕ) :
    ∀ es : List (Exp S), Exp.xLenList x n (Exp.mapSigList m es) = Exp.xLenList x n es
  | [] => rfl
  | e :: es => by
    simp only [Exp.mapSigList, Exp.xLenList, Exp.xLen_mapSig x n e, Exp.xLenList_mapSig x n es]

end

mutual

/-- `Exp.closedB` along a signature map. -/
theorem Exp.closedB_mapSig : ∀ e : Exp S, (e.mapSig m).closedB = e.closedB
  | .app _ args => by simp only [Exp.mapSig, Exp.closedB, Exp.closedBList_mapSig args]
  | .var _ _ => rfl
  | .idx _ => rfl
  | .cell _ => rfl
  | .isDef _ _ => rfl

/-- `Exp.closedBList` along a signature map. -/
theorem Exp.closedBList_mapSig :
    ∀ es : List (Exp S), Exp.closedBList (Exp.mapSigList m es) = Exp.closedBList es
  | [] => rfl
  | e :: es => by
    simp only [Exp.mapSigList, Exp.closedBList, Exp.closedB_mapSig e, Exp.closedBList_mapSig es]

end

mutual

/-- `Exp.arrVars` along a signature map. -/
theorem Exp.arrVars_mapSig : ∀ e : Exp S, (e.mapSig m).arrVars = e.arrVars
  | .var _ _ => rfl
  | .idx _ => rfl
  | .cell _ => rfl
  | .isDef _ _ => rfl
  | .app _ args => by simp only [Exp.mapSig, Exp.arrVars, Exp.arrVarsList_mapSig args]

/-- `Exp.arrVarsList` along a signature map. -/
theorem Exp.arrVarsList_mapSig :
    ∀ es : List (Exp S), Exp.arrVarsList (Exp.mapSigList m es) = Exp.arrVarsList es
  | [] => rfl
  | e :: es => by
    simp only [Exp.mapSigList, Exp.arrVarsList, Exp.arrVars_mapSig e, Exp.arrVarsList_mapSig es]

end

mutual

/-- `Exp.firstIx` along a signature map. -/
theorem Exp.firstIx_mapSig : ∀ e : Exp S, (e.mapSig m).firstIx = e.firstIx.map (Exp.mapSigList m)
  | .var _ _ => rfl
  | .idx _ => rfl
  | .cell _ => rfl
  | .isDef _ _ => rfl
  | .app _ args => by simp only [Exp.mapSig, Exp.firstIx, Exp.firstIxList_mapSig args]

/-- `Exp.firstIxList` along a signature map. -/
theorem Exp.firstIxList_mapSig :
    ∀ es : List (Exp S),
      Exp.firstIxList (Exp.mapSigList m es) = (Exp.firstIxList es).map (Exp.mapSigList m)
  | [] => rfl
  | e :: es => by
    simp only [Exp.mapSigList, Exp.firstIxList, Exp.firstIx_mapSig e, Exp.firstIxList_mapSig es,
      Option.map_or]

end

/-- `idxVars?` along a signature map. -/
theorem idxVars?_mapSig : ∀ ix : List (Exp S), idxVars? (Exp.mapSigList m ix) = idxVars? ix
  | [] => rfl
  | e :: ix => by
    have ih := idxVars?_mapSig ix
    unfold idxVars? at ih ⊢
    cases e <;> simp only [Exp.mapSigList, Exp.mapSig, List.mapM_cons, ih]

/-- The substitution of `removeAssignArg` commutes with a signature map. -/
theorem rrSubst_mapSig (x : Var) (M : Exp S) (is : List RepIdx) (y : Var) (ix : List (Exp S)) :
    rrSubst x (M.mapSig m) is y (Exp.mapSigList m ix) = (rrSubst x M is y ix).mapSig m := by
  unfold rrSubst
  split
  · exact Exp.subst_mapSig m _ _ _ _ (fun _ _ => rfl) (idxLookup_mapSig m is ix) M
  · rfl

/-- The substitution of `removeAssignArg` in a term along a signature map. -/
theorem Exp.subst_rrSubst_mapSig (x : Var) (M : Exp S) (is : List RepIdx) (e : Exp S) :
    (e.mapSig m).subst (rrSubst x (M.mapSig m) is) .idx =
      (e.subst (rrSubst x M is) .idx).mapSig m :=
  Exp.subst_mapSig m _ Exp.idx _ Exp.idx (rrSubst_mapSig m x M is) (fun _ => rfl) e

/-- The substitution of `removeAssignArg` in a list of terms along a signature map. -/
theorem Exp.substList_rrSubst_mapSig (x : Var) (M : Exp S) (is : List RepIdx)
    (es : List (Exp S)) :
    Exp.substList (rrSubst x (M.mapSig m) is) .idx (Exp.mapSigList m es) =
      Exp.mapSigList m (Exp.substList (rrSubst x M is) .idx es) :=
  Exp.substList_mapSig m _ Exp.idx _ Exp.idx (rrSubst_mapSig m x M is) (fun _ => rfl) es

/-- `raDefd` along a signature map. -/
theorem raDefd_mapSig (x : Var) (V : List Var) (n : ℕ) (defd : List (Var × List (Exp S))) :
    raDefd x V n (Facts.mapSig m defd) = Facts.mapSig m (raDefd x V n defd) := by
  simp only [raDefd, Facts.mapSig, List.map_append, List.flatMap_map, List.map_flatMap]
  congr 1
  refine List.flatMap_congr fun d _ => ?_
  by_cases h : d.1 = x <;>
    simp [h, mapFact, Function.comp_def, Exp.mapSigList_eq_map, List.map_take]

/-- `defdIx` along a signature map. -/
theorem defdIx_mapSig (x : Var) (defd : List (Var × List (Exp S))) :
    defdIx x (Facts.mapSig m defd) = (defdIx x defd).map (Exp.mapSigList m) := by
  simp only [defdIx, Facts.mapSig, List.filterMap_map, List.map_filterMap]
  congr 1
  funext d
  simp only [Function.comp_apply, mapFact]
  by_cases h : d.1 = x <;> simp [h]

/-- The index terms covering the reads of `x` in a condition along a signature map. -/
theorem covIx_mapSig (x : Var) (defd : List (Var × List (Exp S))) (is : List RepIdx)
    (c : Bool) :
    defdIx x (Facts.mapSig m defd) ++ (if c then [is.map Exp.idx] else []) =
      (defdIx x defd ++ if c then [is.map Exp.idx] else []).map (Exp.mapSigList m) := by
  rw [defdIx_mapSig, List.map_append]
  split_ifs <;> simp [Exp.mapSigList_idx]

mutual

/-- `Body.raS` along a signature map. -/
theorem Body.raS_mapSig (x : Var) (M : Exp S) (is : List RepIdx) (V : List Var) (n : ℕ)
    (Kt : Exp S) :
    ∀ b : Body S Imp, (b.mapSig m mi).raS x (rrSubst x (M.mapSig m) is) V n (Kt.mapSig m) =
      (b.raS x (rrSubst x M is) V n Kt).mapSig m mi
  | .ret _ _ => by simp only [Body.mapSig, Body.raS, Exp.substList_rrSubst_mapSig]
  | .yield => rfl
  | .abort _ => rfl
  | .sample _ _ k => by simp only [Body.mapSig, Body.raS, Body.raS_mapSig x M is V n Kt k]
  | .assign y _ k => by
    by_cases h : y = x
    · simp only [Body.mapSig, Body.raS, h, ↓reduceIte, Body.raS_mapSig x M is V n Kt k]
    · simp only [Body.mapSig, Body.raS, h, ↓reduceIte, Exp.subst_rrSubst_mapSig,
        Body.raS_mapSig x M is V n Kt k]
  | .letPat _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.raS, Exp.subst_rrSubst_mapSig, Body.raS_mapSig x M is V n Kt k₁,
      Body.raS_mapSig x M is V n Kt k₂]
  | .setCell _ _ k => by
    simp only [Body.mapSig, Body.raS, Exp.subst_rrSubst_mapSig, Body.raS_mapSig x M is V n Kt k]
  | .ite _ k₁ k₂ => by
    simp only [Body.mapSig, Body.raS, Exp.subst_rrSubst_mapSig, Body.raS_mapSig x M is V n Kt k₁,
      Body.raS_mapSig x M is V n Kt k₂]
  | .find bs k => by
    simp only [Body.mapSig, Body.raS, Branches.raS_mapSig x M is V n Kt bs,
      Body.raS_mapSig x M is V n Kt k]
  | .event _ _ k | .insert _ _ k | .call _ _ _ k => by
    simp only [Body.mapSig, Body.raS, Exp.substList_rrSubst_mapSig,
      Body.raS_mapSig x M is V n Kt k]
  | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.raS, Body.raS_mapSig x M is V n Kt k₁,
      Body.raS_mapSig x M is V n Kt k₂]

/-- `Branches.raS` along a signature map. -/
theorem Branches.raS_mapSig (x : Var) (M : Exp S) (is : List RepIdx) (V : List Var) (n : ℕ)
    (Kt : Exp S) :
    ∀ bs : Branches S Imp,
      Branches.raS x (rrSubst x (M.mapSig m) is) V n (Kt.mapSig m) (bs.mapSig m mi) =
        (Branches.raS x (rrSubst x M is) V n Kt bs).mapSig m mi
  | .nil => rfl
  | .cons _ _ _ k rest => by
    simp only [Branches.mapSig, Branches.raS, raDefd_mapSig, Exp.subst_rrSubst_mapSig,
      Body.raS_mapSig x M is V n Kt k, Branches.raS_mapSig x M is V n Kt rest]

end

mutual

/-- `Body.argOk` along a signature map. -/
theorem Body.argOk_mapSig (x : Var) (M : Exp S) (V : List Var) (is : List RepIdx)
    (atIs atJs : Bool) : ∀ (b : Body S Imp) (xm : Bool) (K : List Var),
      (b.mapSig m mi).argOk x (M.mapSig m) V is atIs atJs xm K = b.argOk x M V is atIs atJs xm K
  | .ret _ _, _, _ => by simp only [Body.mapSig, Body.argOk, Exp.xLenList_mapSig]
  | .yield, _, _ => rfl
  | .abort _, _, _ => rfl
  | .sample _ _ k, _, _ => by
    simp only [Body.mapSig, Body.argOk, Body.argOk_mapSig x M V is atIs atJs k]
  | .assign y _ k, _, _ => by
    by_cases h : y = x
    · simp only [Body.mapSig, Body.argOk, h, ↓reduceIte, Exp.decide_mapSig_eq,
        Body.argOk_mapSig x M V is atIs atJs k]
    · simp only [Body.mapSig, Body.argOk, h, ↓reduceIte, Exp.xLen_mapSig,
        Body.argOk_mapSig x M V is atIs atJs k]
  | .letPat _ _ k₁ k₂, _, _ => by
    simp only [Body.mapSig, Body.argOk, Pat.occurs_mapSig, Pat.vars_mapSig, Exp.xLen_mapSig,
      Body.argOk_mapSig x M V is atIs atJs k₁, Body.argOk_mapSig x M V is atIs atJs k₂]
  | .setCell _ _ k, _, _ => by
    simp only [Body.mapSig, Body.argOk, Exp.xLen_mapSig, Body.argOk_mapSig x M V is atIs atJs k]
  | .ite _ k₁ k₂, _, _ => by
    simp only [Body.mapSig, Body.argOk, Exp.xLen_mapSig,
      Body.argOk_mapSig x M V is atIs atJs k₁, Body.argOk_mapSig x M V is atIs atJs k₂]
  | .find bs k, _, _ => by
    simp only [Body.mapSig, Body.argOk, Branches.argOk_mapSig x M V is atIs atJs _ _ bs,
      Body.argOk_mapSig x M V is atIs atJs k]
  | .event _ _ k, _, _ | .insert _ _ k, _, _ | .call _ _ _ k, _, _ => by
    simp only [Body.mapSig, Body.argOk, Exp.xLenList_mapSig,
      Body.argOk_mapSig x M V is atIs atJs k]
  | .get _ _ _ k₁ k₂, _, _ => by
    simp only [Body.mapSig, Body.argOk, Pat.any_occurs_mapSigList, Pat.varsList_mapSig,
      Exp.occurs_mapSig, Body.argOk_mapSig x M V is atIs atJs k₁,
      Body.argOk_mapSig x M V is atIs atJs k₂]
  | .hybrid _ _ b₁ b₀, _, _ => by
    simp only [Body.mapSig, Body.argOk, Body.argOk_mapSig x M V is atIs atJs b₁,
      Body.argOk_mapSig x M V is atIs atJs b₀]

/-- `Branches.argOk` along a signature map. -/
theorem Branches.argOk_mapSig (x : Var) (M : Exp S) (V : List Var) (is : List RepIdx)
    (atIs atJs xm : Bool) (K : List Var) : ∀ bs : Branches S Imp,
      Branches.argOk x (M.mapSig m) V is atIs atJs xm K (bs.mapSig m mi) =
        Branches.argOk x M V is atIs atJs xm K bs
  | .nil => rfl
  | .cons _ defd _ k rest => by
    simp only [Branches.mapSig, Branches.argOk, Exp.xLen_mapSig, covIx_mapSig, Exp.xCov_mapSig,
      Body.argOk_mapSig x M V is atIs atJs k, Branches.argOk_mapSig x M V is atIs atJs xm K rest]
    simp only [Facts.mapSig, List.all_map, Function.comp_def, mapFact, Exp.occursList_mapSig]

end

/-- `dropXDefd` along a signature map. -/
theorem dropXDefd_mapSig (x : Var) (Z : List Var) (defd : List (Var × List (Exp S))) :
    dropXDefd x Z (Facts.mapSig m defd) = Facts.mapSig m (dropXDefd x Z defd) := by
  simp only [dropXDefd, Facts.mapSig, List.filter_map, List.any_map, Function.comp_def, mapFact,
    Exp.mapSigList_beq]

mutual

/-- `Body.dropX` along a signature map. -/
theorem Body.dropX_mapSig (x : Var) (Z : List Var) :
    ∀ b : Body S Imp, (b.mapSig m mi).dropX x Z = (b.dropX x Z).mapSig m mi
  | .ret _ _ | .yield | .abort _ => rfl
  | .sample _ _ k | .assign _ _ k | .setCell _ _ k | .event _ _ k | .insert _ _ k
  | .call _ _ _ k => by simp only [Body.mapSig, Body.dropX, Body.dropX_mapSig x Z k]
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.dropX, Body.dropX_mapSig x Z k₁, Body.dropX_mapSig x Z k₂]
  | .find bs k => by
    simp only [Body.mapSig, Body.dropX, Branches.dropX_mapSig x Z bs, Body.dropX_mapSig x Z k]

/-- `Branches.dropX` along a signature map. -/
theorem Branches.dropX_mapSig (x : Var) (Z : List Var) :
    ∀ bs : Branches S Imp, Branches.dropX x Z (bs.mapSig m mi) = (Branches.dropX x Z bs).mapSig m mi
  | .nil => rfl
  | .cons _ _ _ k rest => by
    simp only [Branches.mapSig, Branches.dropX, dropXDefd_mapSig, Body.dropX_mapSig x Z k,
      Branches.dropX_mapSig x Z rest]

end

/-- `dropT` along a signature map. -/
theorem dropT_mapSig (x : Var) (Z : List Var) (b : Body S Imp) :
    dropT x Z (b.mapSig m mi) = (dropT x Z b).mapSig m mi := by
  unfold dropT
  rw [Body.defs_mapSig, Body.dropX_mapSig]

mutual

/-- `Body.xWits` along a signature map. -/
theorem Body.xWits_mapSig (x : Var) : ∀ b : Body S Imp, (b.mapSig m mi).xWits x = b.xWits x
  | .ret _ _ | .yield | .abort _ => rfl
  | .sample _ _ k | .assign _ _ k | .setCell _ _ k | .event _ _ k | .insert _ _ k
  | .call _ _ _ k => by simp only [Body.mapSig, Body.xWits, Body.xWits_mapSig x k]
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.xWits, Body.xWits_mapSig x k₁, Body.xWits_mapSig x k₂]
  | .find bs k => by
    simp only [Body.mapSig, Body.xWits, Branches.xWits_mapSig x bs, Body.xWits_mapSig x k]

/-- `Branches.xWits` along a signature map. -/
theorem Branches.xWits_mapSig (x : Var) :
    ∀ bs : Branches S Imp, Branches.xWits x (bs.mapSig m mi) = Branches.xWits x bs
  | .nil => rfl
  | .cons _ defd _ k rest => by
    simp only [Branches.mapSig, Branches.xWits, Body.xWits_mapSig x k,
      Branches.xWits_mapSig x rest]
    simp only [Facts.mapSig, List.filterMap_map, List.any_map, Function.comp_def, mapFact,
      Exp.mapSigList_beq]

end

mutual

/-- `Body.evOk` along a signature map. -/
theorem Body.evOk_mapSig (x z : Var) :
    ∀ (b : Body S Imp) (p xw : Bool), (b.mapSig m mi).evOk x z p xw = b.evOk x z p xw
  | .ret _ _, _, _ | .yield, _, _ | .abort _, _, _ => rfl
  | .sample _ _ k, _, _ | .assign _ _ k, _, _ => by
    simp only [Body.mapSig, Body.evOk, Body.evOk_mapSig x z k]
  | .setCell _ _ k, _, _ | .event _ _ k, _, _ | .insert _ _ k, _, _ | .call _ _ _ k, _, _ => by
    simp only [Body.mapSig, Body.evOk, Body.evOk_mapSig x z k]
  | .letPat _ _ k₁ k₂, _, _ => by
    simp only [Body.mapSig, Body.evOk, Pat.vars_mapSig, Body.evOk_mapSig x z k₁,
      Body.evOk_mapSig x z k₂]
  | .get _ _ _ k₁ k₂, _, _ => by
    simp only [Body.mapSig, Body.evOk, Pat.varsList_mapSig, Body.evOk_mapSig x z k₁,
      Body.evOk_mapSig x z k₂]
  | .ite _ k₁ k₂, _, _ | .hybrid _ _ k₁ k₂, _, _ => by
    simp only [Body.mapSig, Body.evOk, Body.evOk_mapSig x z k₁, Body.evOk_mapSig x z k₂]
  | .find bs k, _, _ => by
    simp only [Body.mapSig, Body.evOk, Branches.evOk_mapSig x z _ _ bs, Body.evOk_mapSig x z k]

/-- `Branches.evOk` along a signature map. -/
theorem Branches.evOk_mapSig (x z : Var) (p xw : Bool) :
    ∀ bs : Branches S Imp, Branches.evOk x z p xw (bs.mapSig m mi) = Branches.evOk x z p xw bs
  | .nil => rfl
  | .cons _ _ _ k rest => by
    simp only [Branches.mapSig, Branches.evOk, Body.evOk_mapSig x z k,
      Branches.evOk_mapSig x z p xw rest]

end

variable {I' : CvIface} (mo : I.Orc → I'.Orc)

/-- `Pkg.argOk` along a signature map. -/
theorem Pkg.argOk_mapSig (x : Var) (M : Exp S) (V : List Var) (is js : List RepIdx)
    (P : Pkg S Imp I) :
    (P.mapSig m mi mo).argOk x (M.mapSig m) V is js = P.argOk x M V is js := by
  simp only [Pkg.argOk, Pkg.declCurs_mapSig, List.all_map, Function.comp_def, mapDecl,
    map_fst_mapTyPair, Body.defs_mapSig, Body.argOk_mapSig]

/-- `Pkg.evOk` along a signature map. -/
theorem Pkg.evOk_mapSig (x z : Var) (P : Pkg S Imp I) :
    (P.mapSig m mi mo).evOk x z = P.evOk x z := by
  have hV : (P.mapSig m mi mo).init.map Prod.fst = P.init.map Prod.fst :=
    map_fst_mapTyPair m P.init
  simp only [Pkg.evOk, hV, Pkg.declCurs_mapSig, List.all_map, Function.comp_def, mapDecl,
    map_fst_mapTyPair, Body.evOk_mapSig]

/-- `Pkg.defCur` along a signature map. -/
theorem Pkg.defCur_mapSig (x : Var) (P : Pkg S Imp I) :
    (P.mapSig m mi mo).defCur x = P.defCur x := by
  simp only [Pkg.defCur, Pkg.declCurs_mapSig, List.find?_map, Option.map_map, Function.comp_def,
    mapDecl, Body.defs_mapSig]

/-- `readIx` along a signature map. -/
theorem readIx_mapSig (M : Exp S) : readIx (M.mapSig m) = readIx M := by
  unfold readIx
  rw [Exp.firstIx_mapSig]
  cases M.firstIx <;> simp [idxVars?_mapSig]

/-- **`removeAssignArg` along a signature map** that is injective on packages. -/
theorem removeAssignArg_mapSig
    (hinj : Function.Injective (Pkg.mapSig m mi mo : Pkg S Imp I → Pkg S' Imp' I'))
    (x : Var) (keep : Option (Exp S)) (P : Pkg S Imp I) :
    removeAssignArg x (keep.map (Exp.mapSig m)) (P.mapSig m mi mo) =
      (removeAssignArg x keep P).map (Pkg.mapSig m mi mo) := by
  unfold removeAssignArg
  rw [Pkg.assignOf_mapSig, Pkg.defCur_mapSig]
  cases P.assignOf x with
  | none => rfl
  | some M =>
    cases P.defCur x with
    | none => rfl
    | some is =>
      simp only [Option.map_some, readIx_mapSig]
      cases readIx M with
      | none => rfl
      | some js =>
        have hD : (P.mapSig m mi mo).allDecl (fun _ _ g => g.all fun c => !c.occurs x) =
            P.allDecl (fun _ _ g => g.all fun c => !c.occurs x) :=
          Pkg.allDecl_mapSig m mi mo _ _ (fun xs b g => by
            simp only [Exp.mapSigList_eq_map, List.all_map, Function.comp_def,
              Exp.occurs_mapSig]) P
        have hV : (P.mapSig m mi mo).init.map Prod.fst = P.init.map Prod.fst :=
          map_fst_mapTyPair m P.init
        have hI : ((P.mapSig m mi mo).init.all fun y => !M.arrVars.contains y.1) =
            P.init.all fun y => !M.arrVars.contains y.1 := by
          simp only [Pkg.mapSig, List.all_map, mapTyPair, Function.comp_def]
        have hK : (keep.map (Exp.mapSig m)).all Exp.closedB = keep.all Exp.closedB := by
          cases keep <;> simp [Exp.closedB_mapSig]
        simp only [Exp.readsAt_mapSig_idx, Exp.arrVars_mapSig, hV, hI, hK, hD, Pkg.argOk_mapSig]
        cases keep with
        | some c =>
          simp only [Option.map_some]
          rw [Pkg.mapBody_mapSig m mi mo _ _ (Body.raS_mapSig m mi x M is M.arrVars js.length c)]
          split_ifs <;> rfl
        | none =>
          simp only [Option.map_none]
          rw [Pkg.mapBody_mapSig m mi mo _ _ (Body.raS_mapSig m mi x M is M.arrVars js.length M)]
          simp only [Pkg.evOk_mapSig, Pkg.wfB_mapSig, Pkg.declCurs_mapSig, List.flatMap_map,
            mapDecl, Body.xWits_mapSig]
          split_ifs
          · rw [dropDead_mapSig m mi mo hinj]
          · rw [Pkg.mapBody_mapSig m mi mo _ _ (dropT_mapSig m mi x _),
              dropDead_mapSig m mi mo hinj]
          · rfl
          · rfl

variable {Sd : Exp S → Exp S → PathFacts S → Prop} {Sd' : Exp S' → Exp S' → PathFacts S' → Prop}

/-- `removeAssignArg` as a step along a signature map that is injective on games. -/
theorem Step.mapsTo_removeAssignArg
    (hinj : Function.Injective
      (Pkg.mapSig m (ImpSig.Map.empty m) mo : Game S I → Game S' I'))
    (x : Var) (keep : Option (Exp S)) :
    Step.MapsTo (Sd := Sd) (Sd' := Sd') m mo (.removeAssignArg x keep)
      (.removeAssignArg x (keep.map (Exp.mapSig m))) :=
  Step.mapsTo_cert m mo fun G G' h => by
    have h' : GameLang.removeAssignArg x keep G = some G' := h
    change GameLang.removeAssignArg x _ _ = _
    rw [removeAssignArg_mapSig m _ mo hinj, h']
    rfl

end Maps

end CatCrypt.GameLang
