/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.CryptoPkg
public import CatCryptCore.Crypto.PRPPRFSwitching
public import CatCryptCore.Crypto.OracleAdversaryRelabelTimed

/-!
# The lazily sampled random function as a side package

The random function from `Off × D` to a uniform `R`, sampled lazily, as a side package
(`Pkg.SideB`): its table, a list of entries newest first, is the value of the cell `0`; the one
operation `hash(i, x)` looks `(i, x)` up in the table, returns the encoding of the recorded answer
on a hit, and on a miss draws `r`, writes the table extended by `((i, x), r)` back to the cell and
returns the encoding of `r`. The table is the state of `rfOracle` (`Crypto/PRPPRFSwitching.lean`).

The symbols of the signature are given by `RfSyms`: the decodings of offsets, arguments, answers
and tables from values, the encoding of answers, and the function symbols `mem(t, i, x)`,
`lookup(t, i, x)`, `cons(i, x, r, t)`, `enc(r)` and the empty table, with their interpretations.

The replication of the package, at a grade within the replication parameter, accepts every
adversary as the lazily sampled random function from the empty table accepts the cut of the
adversary at the grade, with its queries decoded by `rfDec` and its answers encoded by `rfEncA`
(`accept_rfPkg`). The equality is exact: the map from the configurations of the package to the
table read from the cell commutes with every call.

## Main results

* `RfSyms` — offsets, arguments, answers and tables of a random function in a signature.
* `rfPkg`, `rfPkg_sideB` — the side package of the random function.
* `rfDec`, `rfEncA` — the decoding of queries and the encoding of answers.
* `accept_rfPkg_of_isSlotBound`, `accept_rfPkg` — the replication of the package accepts as the
  lazily sampled random function.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.PRPPRF
open scoped ENNReal

/-! ## The random function in a signature -/

/-- **A random function from `Off × D` to `R` in the signature `S`.** Type codes of offsets,
arguments, answers and tables; the decodings of offsets, arguments, answers and tables from values
and the encoding of answers; the function symbols `mem(t, i, x)`, `lookup(t, i, x)`,
`cons(i, x, r, t)`, `enc(r)` and the empty table, with their interpretations. Answers are drawn
uniformly. -/
structure RfSyms (S : CvSig) (Off D R : Type) [DecidableEq Off] [DecidableEq D] [Fintype R]
    [Nonempty R] where
  /-- The type of offsets. -/
  offTy : S.Ty
  /-- The type of arguments. -/
  dTy : S.Ty
  /-- The type of answers. -/
  rTy : S.Ty
  /-- The type of tables. -/
  tabTy : S.Ty
  /-- The offset of a value. -/
  offOf : Val S → Off
  /-- The argument of a value. -/
  dOf : Val S → D
  /-- The answer of a value. -/
  rOf : Val S → R
  /-- The table of a value, newest entry first. -/
  tabOf : Val S → List ((Off × D) × R)
  /-- The encoding of answers returned by `hash`. -/
  encVal : R → Val S
  /-- Answers are drawn uniformly. -/
  dist_r : (S.dist rTy).map (fun v => rOf ⟨rTy, v⟩) = PMF.uniformFintype R
  /-- Whether an entry is in a table. -/
  memFn : S.Fn
  /-- The recorded answer of an entry. -/
  lookupFn : S.Fn
  /-- The table extended by an entry. -/
  consFn : S.Fn
  /-- The encoding of an answer. -/
  encFn : S.Fn
  /-- The empty table. -/
  emptyFn : S.Fn
  /-- `mem(t, i, x)` is true exactly when `(i, x)` is recorded in `t`. -/
  interp_mem : ∀ t i x, S.interp memFn [t, i, x] = S.boolVal true ↔
    ((tabOf t).lookup (offOf i, dOf x)).isSome
  /-- `lookup(t, i, x)` is the recorded answer of `(i, x)` in `t`. -/
  interp_lookup : ∀ t i x r, (tabOf t).lookup (offOf i, dOf x) = some r →
    rOf (S.interp lookupFn [t, i, x]) = r
  /-- `cons(i, x, r, t)` is `t` extended by the entry `((i, x), r)`. -/
  interp_cons : ∀ i x r t,
    tabOf (S.interp consFn [i, x, r, t]) = ((offOf i, dOf x), rOf r) :: tabOf t
  /-- `enc(r)` is the encoding of the answer of `r`. -/
  interp_enc : ∀ r, S.interp encFn [r] = encVal (rOf r)
  /-- The empty table has no entry. -/
  tabOf_empty : tabOf (S.interp emptyFn []) = []

variable {S : CvSig} {Off D R : Type} [DecidableEq Off] [DecidableEq D] [Fintype R] [Nonempty R]
  (Y : RfSyms S Off D R)

/-- The argument variable `a` read at the call index. -/
def rfArg (a : Var) : Exp S := .var a [.idx 0]

/-- The argument declarations of `hash`: the offset `0` and the argument `1`. -/
abbrev rfArgs : List (Var × S.Ty) := [(0, Y.offTy), (1, Y.dTy)]

/-- **The body of `hash(i, x)`.** On a hit of `(i, x)` in the table of the cell `0`, the encoding
of the recorded answer; on a miss, a draw `r`, the table extended by `((i, x), r)` written to the
cell, and the encoding of `r`. -/
def rfBody : Body S (ImpSig.empty S) :=
  .ite (.app Y.memFn [.cell 0, rfArg 0, rfArg 1])
    (.ret [.app Y.encFn [.app Y.lookupFn [.cell 0, rfArg 0, rfArg 1]]] 0)
    (.sample 2 Y.rTy
      (.setCell 0 (.app Y.consFn [rfArg 0, rfArg 1, rfArg 2, .cell 0])
        (.ret [.app Y.encFn [rfArg 2]] 0)))

/-- **The side package of the random function.** No draws at the first activation, the cell `0`
of the table, initially empty, and the operation `hash` under the replication `0` bounded by the
parameter `nq`. -/
def rfPkg (nq : ParamId) (q : Unit → ℕ) : Game S (slotIface S Unit q) where
  init := []
  cells := [(0, Y.tabTy, .app Y.emptyFn [])]
  oracles := .repl 0 nq (.decl () (rfArgs Y) (rfBody Y))
  sites := []

/-- The package of the random function is a side package. -/
theorem rfPkg_sideB (nq : ParamId) (q : Unit → ℕ) : (rfPkg Y nq q).SideB = true := rfl

/-- The query of the random function asked by `hash` on argument values. -/
def rfDec (e : Unit × List (Val S)) : Off × D :=
  (Y.offOf (e.2.getD 0 S.dfltVal), Y.dOf (e.2.getD 1 S.dfltVal))

/-- The answer of the random function as a list of values. -/
def rfEncA (r : R) : List (Val S) := [Y.encVal r]

/-! ## A call of the body -/

/-- **The run of the body of `hash`** from a memory `M₀` with no argument at the call index `n`,
with the arguments `vs` written there: the returned values and the memory after the call are
drawn from a distribution `out` whose image under the table of the cell `0` is the step of
`rfOracle` from the table of `M₀` at the decoded query, with the answer encoded; the arguments
are kept. -/
theorem rfBody_run (ρ : ParamVal) (M₀ : Mem S) (n : ℕ) (vs : List (Val S))
    (h0 : M₀.arr 0 [n] = none) (h1 : M₀.arr 1 [n] = none) :
    ∃ out : PMF (List (Val S) × Mem S),
      runL ρ ((rfBody Y).lower ρ [(0, n)]) (M₀.write [n] ([0, 1].zip vs), []) =
        out.map (fun p => (((.ret p.1, some 0), (p.2, [])), ())) ∧
      out.map (fun p => (p.1, Y.tabOf (p.2.cell 0))) =
        (rfOracle (Y.tabOf (M₀.cell 0)) (rfDec Y ((), vs))).map
          (fun x => (rfEncA Y x.1, x.2)) ∧
      ∀ p ∈ out.support, p.2.arr 0 = (M₀.write [n] ([0, 1].zip vs)).arr 0 ∧
        p.2.arr 1 = (M₀.write [n] ([0, 1].zip vs)).arr 1 := by
  have hr0 : ((M₀.write [n] ([0, 1].zip vs)).arr 0 [n]).getD S.dfltVal =
      vs.getD 0 S.dfltVal := by
    rcases vs with _ | ⟨v0, _ | ⟨v1, vs⟩⟩ <;>
      simp [Mem.write, h0]
  have hr1 : ((M₀.write [n] ([0, 1].zip vs)).arr 1 [n]).getD S.dfltVal =
      vs.getD 1 S.dfltVal := by
    rcases vs with _ | ⟨v0, _ | ⟨v1, vs⟩⟩ <;>
      simp [Mem.write, h1]
  have hcond : (Exp.app Y.memFn [.cell 0, rfArg 0, rfArg 1]).eval
      ((M₀.write [n] ([0, 1].zip vs)).env [(0, n)]) =
      S.interp Y.memFn [M₀.cell 0, vs.getD 0 S.dfltVal, vs.getD 1 S.dfltVal] := by
    simp [Exp.eval, Exp.evalList, rfArg, Mem.env, IdxEnv.get, hr0, hr1]
  simp only [rfBody, Body.runL_lower_ite, hcond, Body.runL_lower_ret, Body.runL_lower_sample,
    Body.runL_lower_setCell]
  cases hl : (Y.tabOf (M₀.cell 0)).lookup (rfDec Y ((), vs)) with
  | some r =>
    have hl' : (Y.tabOf (M₀.cell 0)).lookup
        (Y.offOf (vs.getD 0 S.dfltVal), Y.dOf (vs.getD 1 S.dfltVal)) = some r := hl
    have hm := (Y.interp_mem (M₀.cell 0) (vs.getD 0 S.dfltVal) (vs.getD 1 S.dfltVal)).2
      (by rw [hl']; rfl)
    have hlk : Y.rOf (S.interp Y.lookupFn
        [M₀.cell 0, vs[0]?.getD S.dfltVal, vs[1]?.getD S.dfltVal]) = r :=
      Y.interp_lookup _ _ _ r hl'
    simp only [hm, ↓reduceIte]
    refine ⟨PMF.pure ([Y.encVal r], M₀.write [n] ([0, 1].zip vs)), ?_, ?_, ?_⟩
    · rw [PMF.pure_map]
      simp [Exp.evalList, Exp.eval, rfArg, Mem.env, IdxEnv.get, hr0, hr1, Y.interp_enc, hlk]
    · simp [PMF.pure_map, rfOracle, hl, rfEncA]
    · simp
  | none =>
    have hl' : (Y.tabOf (M₀.cell 0)).lookup
        (Y.offOf (vs.getD 0 S.dfltVal), Y.dOf (vs.getD 1 S.dfltVal)) = none := hl
    have hm : ¬ S.interp Y.memFn [M₀.cell 0, vs.getD 0 S.dfltVal, vs.getD 1 S.dfltVal] =
        S.boolVal true := fun h => by
      have := (Y.interp_mem _ _ _).1 h
      rw [hl'] at this
      cases this
    simp only [hm, ↓reduceIte]
    let M := M₀.write [n] ([0, 1].zip vs)
    let M₁ (v : S.Car Y.rTy) := M.write [n] [(2, ⟨Y.rTy, v⟩)]
    have hw0 : ∀ v, (M₁ v).arr 0 = M.arr 0 := fun v =>
      Mem.write_arr_eq_of_not_mem _ _ _ _ (by simp)
    have hw1 : ∀ v, (M₁ v).arr 1 = M.arr 1 := fun v =>
      Mem.write_arr_eq_of_not_mem _ _ _ _ (by simp)
    have hw2 : ∀ v, (M₁ v).arr 2 [n] = some ⟨Y.rTy, v⟩ := fun v => by
      simp [M₁, Mem.write]
    have hc : ∀ v, (M₁ v).cell = M₀.cell := fun v => by
      simp [M₁, M]
    let t' (v : S.Car Y.rTy) : Val S :=
      S.interp Y.consFn [vs.getD 0 S.dfltVal, vs.getD 1 S.dfltVal, ⟨Y.rTy, v⟩, M₀.cell 0]
    refine ⟨(S.dist Y.rTy).map fun v => ([Y.encVal (Y.rOf ⟨Y.rTy, v⟩)],
      { M₁ v with cell := Function.update (M₁ v).cell 0 (t' v) }), ?_, ?_, ?_⟩
    · rw [PMF.map_comp]
      refine congrArg _ (funext fun v => ?_)
      have e0 : ((M₁ v).arr 0 [n]).getD S.dfltVal = vs.getD 0 S.dfltVal := by
        rw [hw0]
        exact hr0
      have e1 : ((M₁ v).arr 1 [n]).getD S.dfltVal = vs.getD 1 S.dfltVal := by
        rw [hw1]
        exact hr1
      have e2 : ((M₁ v).arr 2 [n]).getD S.dfltVal = ⟨Y.rTy, v⟩ := by
        rw [hw2]
        rfl
      have hcv : Exp.eval ((M₁ v).env [(0, n)])
          (Exp.app Y.consFn [rfArg 0, rfArg 1, rfArg 2, Exp.cell 0]) = t' v := by
        simp only [Exp.eval, Exp.evalList, rfArg, Mem.env, IdxEnv.get, hc, t']
        simp [e0, e1, e2]
      change PMF.pure _ = PMF.pure _
      congr 1
      change (((CvRet.ret (Exp.evalList ({ M₁ v with cell := (Function.update (M₁ v).cell 0
        (Exp.eval ((M₁ v).env [(0, n)]) (Exp.app Y.consFn [rfArg 0, rfArg 1, rfArg 2,
          Exp.cell 0]))) }.env [(0, n)]) [Exp.app Y.encFn [rfArg 2]]), some 0),
        { M₁ v with cell := (Function.update (M₁ v).cell 0 (Exp.eval ((M₁ v).env [(0, n)])
          (Exp.app Y.consFn [rfArg 0, rfArg 1, rfArg 2, Exp.cell 0]))) }, []), ()) = _
      rw [hcv]
      simp [Exp.evalList, Exp.eval, rfArg, Mem.env, IdxEnv.get, e2, Y.interp_enc]
    · simp only [rfOracle, hl]
      rw [← Y.dist_r, PMF.map_comp, PMF.map_comp, PMF.map_comp]
      refine congrArg (fun g => PMF.map g _) (funext fun v => ?_)
      simp [t', Y.interp_cons, rfEncA, rfDec]
    · intro p hp
      rw [PMF.support_map] at hp
      obtain ⟨v, -, rfl⟩ := hp
      exact ⟨hw0 v, hw1 v⟩

/-- Fixing no initial draws keeps the memory. -/
theorem DenSt.fixKey_nil_mem (k : List (Val S)) (st : DenSt S) :
    (st.fixKey [] k).mem = st.mem := by
  unfold DenSt.fixKey
  split <;> rfl

/-! ## A call of the replicated package -/

section Step

variable (nq : ParamId) (q : Unit → ℕ) (ρ : ParamVal)

/-- The table of a configuration of the package of the random function: the decoding of its
cell `0`. -/
def rfTable (c : CvConf ((rfPkg Y nq q).game ρ (slotEnc S Unit q))) : List ((Off × D) × R) :=
  Y.tabOf (c.st.1.mem.cell 0)

/-- **The invariant of the replicated package of the random function** with the count `cnt`:
the game has not aborted, the used instances are those below the count, the initial oracle set
is available, and the memory holds no argument at an index from the count on. -/
def RfInv (cnt : Unit → ℕ) (c : CvConf ((rfPkg Y nq q).game ρ (slotEnc S Unit q))) : Prop :=
  c.stopped = false ∧ (∀ o j, c.used o j = decide (j.val < cnt o)) ∧
    c.st.1.avail none [] = some [] ∧
    ∀ n, cnt () ≤ n → c.st.1.mem.arr 0 [n] = none ∧ c.st.1.mem.arr 1 [n] = none

/-- The invariant holds at the initial configuration with the count `0`, whose table is
empty. -/
theorem rfInv_init :
    RfInv Y nq q ρ (fun _ => 0) ((rfPkg Y nq q).game ρ (slotEnc S Unit q)).sys.init ∧
      rfTable Y nq q ρ ((rfPkg Y nq q).game ρ (slotEnc S Unit q)).sys.init = [] := by
  refine ⟨⟨rfl, fun _ _ => by simp [CvGame.sys], rfl, fun _ _ => ⟨rfl, rfl⟩⟩, ?_⟩
  simp [rfTable, CvGame.sys, Pkg.den, Pkg.initSt, Pkg.initMem, rfPkg, Exp.eval, Exp.evalList,
    Y.tabOf_empty]

/-- The oracle of the replication of the package of the random function, on its states as pairs
of counts and configurations of the game. -/
noncomputable def rfReplOracle (dflt : List (Val S)) (k : TKey S (rfPkg Y nq q).init) :
    (Unit → ℕ) × CvConf ((rfPkg Y nq q).game ρ (slotEnc S Unit q)) → Unit × List (Val S) →
      PMF (List (Val S) × ((Unit → ℕ) × CvConf ((rfPkg Y nq q).game ρ (slotEnc S Unit q)))) :=
  ((rfPkg Y nq q).repl ρ dflt).oracle k

/-- **One call of the replicated package of the random function** within the grade: its image
under the table is the step of `rfOracle` at the decoded query, with the answer encoded; every
state it reaches has the count incremented and satisfies the invariant. -/
theorem rfPkg_repl_oracle {nq : ParamId} {q : Unit → ℕ} {ρ : ParamVal} (hρ : q () ≤ ρ nq)
    (dflt : List (Val S)) (k : TKey S (rfPkg Y nq q).init) (cnt : Unit → ℕ)
    (c : CvConf ((rfPkg Y nq q).game ρ (slotEnc S Unit q))) (hinv : RfInv Y nq q ρ cnt c)
    (e : Unit × List (Val S)) (he : cnt e.1 < q e.1) :
    (rfReplOracle Y nq q ρ dflt k (cnt, c) e).map (Prod.map id fun p => rfTable Y nq q ρ p.2) =
        (rfOracle (rfTable Y nq q ρ c) (rfDec Y e)).map (fun x => (rfEncA Y x.1, x.2)) ∧
      ∀ z ∈ (rfReplOracle Y nq q ρ dflt k (cnt, c) e).support,
        z.2.1 = Function.update cnt e.1 (cnt e.1 + 1) ∧ RfInv Y nq q ρ z.2.1 z.2.2 := by
  obtain ⟨hst, hused, hav, hfresh⟩ := hinv
  have hv : cnt e.1 < ρ nq := lt_of_lt_of_le he hρ
  let a : CvCall (slotIface S Unit q) := ⟨e.1, ⟨cnt e.1, he⟩, e.2⟩
  have hi : (rfPkg Y nq q).inst? ρ c.st.1.avail a.1 ((slotEnc S Unit q).idx a.1 a.2.1) =
      some ([(0, cnt e.1)], rfArgs Y, rfBody Y) := by
    simp [Pkg.inst?, Pkg.siteList, rfPkg, Pkg.oset?, hav, a, slotEnc, OSet.inst?, hv]
  have hb : ((rfPkg Y nq q).game ρ (slotEnc S Unit q)).blocked c a = false := by
    have hg : (rfPkg Y nq q).guardOk ρ c.st.1.mem c.st.1.avail a.1
        ((slotEnc S Unit q).idx a.1 a.2.1) ((slotEnc S Unit q).arg a.1 a.2.2) = true := by
      simp [Pkg.guardOk, Pkg.guard?, Pkg.siteList, rfPkg, Pkg.oset?, hav, a, slotEnc,
        OSet.guard?, hv, Mem.guardHolds]
    simp [CvGame.blocked, Pkg.den, hst, hused, a, hi, hg]
  have hrepl : rfReplOracle Y nq q ρ dflt k (cnt, c) e =
      (((rfPkg Y nq q).keyedGame ρ (slotEnc S Unit q)).oracle k c a).map fun z =>
        (numDecode dflt z.1, (Function.update cnt e.1 (cnt e.1 + 1), z.2)) := by
    simp only [rfReplOracle, Pkg.repl, KeyedGame.over, OracleAdv.simOracle, OProt.impl,
      OProt.number, he, ↓reduceDIte, OracleAdv.bind]
    exact (PMF.bind_bind _ _ _).trans
      ((congrArg _ (funext fun z => PMF.pure_bind _ _)).trans rfl)
  have hmem := DenSt.fixKey_nil_mem k.toList c.st.1
  obtain ⟨out, hrun, hmap, harr⟩ := rfBody_run Y ρ (c.st.1.fixKey [] k.toList).mem (cnt e.1) e.2
    (by rw [hmem]; exact (hfresh _ le_rfl).1) (by rw [hmem]; exact (hfresh _ le_rfl).2)
  rw [hrepl, Pkg.keyedOracle_unblocked ρ _ _ k c a hb hi]
  erw [hrun]
  rw [hmem] at hmap harr
  refine ⟨?_, ?_⟩
  · rw [rfTable, show rfDec Y e = rfDec Y ((), e.2) from rfl, ← hmap]
    exact (PMF.map_comp _ _ _).trans ((PMF.map_comp _ _ _).trans
      ((PMF.map_comp _ _ _).trans rfl))
  · intro z hz
    obtain ⟨z', hz', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz'
    obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    refine ⟨rfl, ?_⟩
    obtain ⟨hp0, hp1⟩ := harr p hp
    simp only [RfInv, Pkg.ansOf, CvGame.ans, CvGame.next, Prod.swap, a, slotEnc]
    refine ⟨by simp [hst, CvRet.map, CvRet.isAbort], fun o j => ?_, ?_, fun n hn => ?_⟩
    · have ho : o = e.1 := rfl
      subst ho
      by_cases hj : j = ⟨cnt e.1, he⟩
      · subst hj
        simp
      · have hj' : j.val ≠ cnt e.1 := fun h => hj (Fin.ext h)
        simp only [Function.update_self, Function.update_of_ne hj, hused]
        grind
    · simp only [DenSt.after, ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne]
      exact (congrFun (congrFun (DenSt.fixKey_avail _ _ _) none) []).trans hav
    · have hn' : n ≠ cnt e.1 := by
        have : Function.update cnt e.1 (cnt e.1 + 1) () = cnt e.1 + 1 := by simp
        omega
      have hn'' : cnt () ≤ n := by
        have : Function.update cnt e.1 (cnt e.1 + 1) () = cnt e.1 + 1 := by simp
        grind
      simp only [DenSt.after]
      rw [hp0, hp1, Mem.write_arr_of_ne 0 [cnt e.1] [n] (by simpa using hn'),
        Mem.write_arr_of_ne 1 [cnt e.1] [n] (by simpa using hn')]
      exact hfresh n hn''

end Step

/-! ## The random function as a side package -/

/-- **The replication of the package of the random function within the grade.** At a grade
within the replication parameter, the replication accepts every adversary within the grade as the
lazily sampled random function `rfOracle` from the empty table accepts the adversary with its
queries decoded by `rfDec` and its answers encoded by `rfEncA`. -/
theorem accept_rfPkg_of_isSlotBound {nq : ParamId} {q : Unit → ℕ} {ρ : ParamVal}
    (hρ : q () ≤ ρ nq) (dflt : List (Val S))
    (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    ((rfPkg Y nq q).repl ρ dflt).accept B =
      ((OracleAdv.run rfOracle (OracleAdv.mapQueryAnswer (rfDec Y) (rfEncA Y) B) []).map
        Prod.fst) true := by
  unfold KeyedGame.accept
  change ((tkeyDist (rfPkg Y nq q).init).bind fun k => (OracleAdv.run
      (rfReplOracle Y nq q ρ dflt k) B
      ((fun _ => 0), ((rfPkg Y nq q).game ρ (slotEnc S Unit q)).sys.init)).map Prod.fst) true = _
  rw [show tkeyDist (rfPkg Y nq q).init =
      PMF.pure (show TKey S (rfPkg Y nq q).init from ()) from rfl, PMF.pure_bind,
    OracleAdv.run_mapQueryAnswer, ← (rfInv_init Y nq q ρ).2]
  congr 1
  have h := OracleAdv.run_map_state_budget Prod.fst (rfReplOracle Y nq q ρ dflt ())
    (fun t d => (rfOracle t (rfDec Y d)).map fun x => (rfEncA Y x.1, x.2))
    (fun p => rfTable Y nq q ρ p.2)
    (fun r p => (∀ o, p.1 o + r o ≤ q o) ∧ RfInv Y nq q ρ p.1 p.2)
    ?hstep ?hpres B q ((fun _ => 0), ((rfPkg Y nq q).game ρ (slotEnc S Unit q)).sys.init)
    hB ⟨by simp, (rfInv_init Y nq q ρ).1⟩
  · refine Eq.trans ?_ (congrArg (PMF.map Prod.fst) h)
    rw [PMF.map_comp]
    rfl
  case hstep =>
    rintro r ⟨cnt, c⟩ e ⟨hr, hinv⟩ hpos
    exact (rfPkg_repl_oracle Y hρ dflt () cnt c hinv e
      (by have := hr e.1; simp only at this; omega)).1
  case hpres =>
    rintro r ⟨cnt, c⟩ e ⟨hr, hinv⟩ hpos z hz
    obtain ⟨h1, h2⟩ := (rfPkg_repl_oracle Y hρ dflt () cnt c hinv e
      (by have := hr e.1; simp only at this; omega)).2 z hz
    refine ⟨fun o => ?_, h2⟩
    have := hr o
    rw [h1]
    simp only [Function.update_self] at this ⊢
    grind

/-- **The replication of the package of the random function is the random function.** At a
grade within the replication parameter, the replication accepts every adversary as the lazily
sampled random function `rfOracle` from the empty table accepts the cut of the adversary at the
grade, with its queries decoded by `rfDec` and its answers encoded by `rfEncA`. -/
theorem accept_rfPkg {nq : ParamId} {q : Unit → ℕ} {ρ : ParamVal} (hρ : q () ≤ ρ nq)
    (dflt : List (Val S)) (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool) :
    ((rfPkg Y nq q).repl ρ dflt).accept B =
      ((OracleAdv.run rfOracle
        (OracleAdv.mapQueryAnswer (rfDec Y) (rfEncA Y) (B.cap q Prod.fst dflt)) []).map
          Prod.fst) true := by
  rw [← accept_rfPkg_of_isSlotBound Y hρ dflt _ (OracleAdv.isSlotBound_cap Prod.fst dflt B q)]
  simp only [Pkg.repl, KeyedGame.accept_over, OProt.simRed_number_cap]

/-! ## Test T32: a repeated query is answered from the table -/

section Test

/-- The adversary of test T32: it asks `hash(i, x)` twice and `hash(i, x')` once, and outputs
whether the two answers at `(i, x)` agree. -/
def rfTestAdv (vi vx vx' : Val S) : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool :=
  .query ((), [vi, vx]) fun r₁ => .query ((), [vi, vx]) fun r₂ =>
    .query ((), [vi, vx']) fun _ => .ret (r₁ == r₂)

/-- The adversary of test T32 makes at most three calls. -/
theorem rfTestAdv_isSlotBound (vi vx vx' : Val S) :
    (rfTestAdv (S := S) vi vx vx').IsSlotBound Prod.fst fun _ => 3 := by
  intro s
  simp [rfTestAdv, OracleAdv.IsQueryBoundBy]

/-- `accept_rfPkg` at the adversary of test T32: the adversary within the grade is its own
cut. -/
example (nq : ParamId) (ρ : ParamVal) (hρ : 3 ≤ ρ nq) (dflt : List (Val S))
    (vi vx vx' : Val S) :
    ((rfPkg Y nq fun _ => 3).repl ρ dflt).accept (rfTestAdv vi vx vx') =
      ((OracleAdv.run rfOracle
        (OracleAdv.mapQueryAnswer (rfDec Y) (rfEncA Y) (rfTestAdv vi vx vx')) []).map
          Prod.fst) true := by
  rw [accept_rfPkg Y hρ dflt,
    OracleAdv.cap_eq_of_isSlotBound dflt (rfTestAdv_isSlotBound vi vx vx')]

/-- In test T32, the second query at `(i, x)` is answered from the table: the recorded answer,
with the table unchanged. -/
example (t : List ((Off × D) × R)) (r : R) (vi vx : Val S) :
    rfOracle (((rfDec Y ((), [vi, vx])), r) :: t) (rfDec Y ((), [vi, vx])) =
      PMF.pure (r, ((rfDec Y ((), [vi, vx])), r) :: t) := by
  simp [rfOracle]

end Test

end CatCrypt.GameLang
