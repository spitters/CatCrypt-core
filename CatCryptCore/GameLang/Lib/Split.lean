/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.Equiv

/-!
# The split of a fresh tuple in the library

CryptoVerif's PRFs with tuple outputs (`prf2`, `prf3`, `prf_fin_key_iv` of the TLS 1.3 models)
are the PRF game of the library (`prfLib`, `Lib/PRF.lean`) at an answer type of tuples: its ideal
side answers a fresh tuple. The macro `random_split_n` then replaces a fresh tuple by the tuple of
fresh components, at bound `0`, so that the components are independent keys. This module gives that
split as an equivalence of the library.

A signature of the split (`SplitSyms`) has a type of tuples, the list `ts` of the types of its
components, the symbol `tuple` of the tuple of the components, and the split itself: a fresh value
of the type of tuples is distributed as the tuple of fresh values of the components drawn in order.
The two one-shot games are the one-shot games of stateless sides (`Side.game`) with one oracle of
no argument:

```
splitReal:   r <-R tupTy;                    O() := r
splitIdeal:  r₀ <-R t₀; …; rₙ₋₁ <-R tₙ₋₁;    O() := tuple(r₀, …, rₙ₋₁)
```

The keyed game of a side depends on its keys only through the distribution of its answers
(`Side.accept_keyed_of_map_answer`), and the split makes those distributions equal
(`map_answer_splitReal`), so the advantage between the replications is `0` against every adversary
within the grade (`split_adv`); `splitLib` is the equivalence, with bound `0`.

## Main results

* `Side.accept_keyed_of_map_answer` — two sides with the same distribution of answers have the
  same keyed game acceptance.
* `length_of_mem_support_keyListDist`, `lookup_zip_range_offset` — the lengths of drawn key lists
  and the lookup of a variable written from a list.
* `SplitSyms`, `splitRealSide`, `splitIdealSide`, `splitReal`, `splitIdeal` — the signature, the
  sides and the one-shot games.
* `map_answer_splitReal` — the two sides have the same distribution of answers.
* `split_adv` — the advantage between the replications is `0`.
* `splitLib` — the split as an equivalence of the library, with bound `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig}

/-- **The keyed game of a side depends on its keys only through its answers.** Two sides whose
answer functions have the same distribution under their key distributions accept every adversary
with the same probability. -/
theorem Side.accept_keyed_of_map_answer {Op : Type} (s s' : Side S Op)
    (h : (keyListDist s.keys).map s.answer = (keyListDist s'.keys).map s'.answer)
    (B : OracleAdv (Op × List (Val S)) (List (Val S)) Bool) :
    s.keyed.accept B = s'.keyed.accept B := by
  have e : ∀ t : Side S Op, t.keyed.accept B = (((keyListDist t.keys).map t.answer).bind fun f =>
      (OracleAdv.run (fun (_ : Unit) q => PMF.pure (f q.1 q.2, ())) B ()).map Prod.fst) true := by
    intro t
    simp only [KeyedGame.accept, PMF.bind_map]
    rfl
  rw [e s, e s', h]

/-- Every list in the support of `keyListDist l` has the length of `l`. -/
theorem length_of_mem_support_keyListDist :
    ∀ (l : List (Var × S.Ty)) {k : List (Val S)}, k ∈ (keyListDist l).support → k.length = l.length
  | [], k, h => by
    simp only [keyListDist, PMF.support_pure, Set.mem_singleton_iff] at h
    simp [h]
  | xt :: l, k, h => by
    simp only [keyListDist, PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at h
    obtain ⟨_, _, k', hk', rfl⟩ := h
    simp [length_of_mem_support_keyListDist l hk']

/-- The `i`-th variable of `m, m + 1, …` paired with `k` looks up the `i`-th element of `k`. -/
theorem lookup_zip_range_offset {α : Type} : ∀ (k : List α) (m i : ℕ) (hi : i < k.length),
    ((List.range' m k.length).zip k).lookup (m + i) = some k[i]
  | [], _, _, hi => by simp at hi
  | a :: k, m, i, hi => by
    rcases i with _ | i
    · simp [List.range'_succ]
    · have h := lookup_zip_range_offset k (m + 1) i (by simpa using hi)
      have hne : (m + (i + 1) == m) = false := by simp
      simp only [List.length_cons, List.range'_succ, List.zip_cons_cons, List.lookup, hne,
        List.getElem_cons_succ]
      rw [show m + (i + 1) = m + 1 + i by omega, h]

namespace Lib

/-- The keys of a split into the component types `ts`: the variable `i` holds the `i`-th
component. -/
def splitKeys (ts : List S.Ty) : List (Var × S.Ty) := (List.range ts.length).zip ts

/-- The reads of the first `n` variables at the empty index list. -/
def splitVars (n : ℕ) : List (Exp S) := (List.range n).map fun i => .var i []

/-- **The signature of a split** of a type of tuples into the types `ts` of its components: the
symbol `tuple` of the tuple of the components, and the split: a fresh value of the type of tuples
is distributed as the tuple of fresh values of the components, drawn in order. -/
structure SplitSyms (S : CvSig) where
  /-- The type of tuples. -/
  tupTy : S.Ty
  /-- The types of the components. -/
  ts : List S.Ty
  /-- The symbol of the tuple of the components. -/
  tupleFn : S.Fn
  /-- A fresh tuple is the tuple of fresh components. -/
  dist_split : (S.dist tupTy).map (fun v => (⟨tupTy, v⟩ : Val S)) =
    (keyListDist (splitKeys ts)).map (S.interp tupleFn)

variable (Y : SplitSyms S)

/-- The oracle of the split has no argument. -/
abbrev splitArgTy (_ : Unit) : List S.Ty := []

/-- **The real side**: the tuple `0` and the oracle returning it. -/
def splitRealSide : Side S Unit where
  keys := [(0, Y.tupTy)]
  args _ := []
  res _ := [.var 0 []]

/-- **The ideal side**: the components `0, …, n - 1` and the oracle returning their tuple. -/
def splitIdealSide : Side S Unit where
  keys := splitKeys Y.ts
  args _ := []
  res _ := [.app Y.tupleFn (splitVars Y.ts.length)]

/-- The one-shot real game. -/
def splitReal : Game S (slotIface S Unit fun _ => 1) := (splitRealSide Y).game [()] splitArgTy

/-- The one-shot ideal game. -/
def splitIdeal : Game S (slotIface S Unit fun _ => 1) := (splitIdealSide Y).game [()] splitArgTy

/-- The variables of `splitVars n` are simple in the first `n` variables. -/
theorem simpleInList_splitVars (n : ℕ) :
    Exp.simpleInList (List.range n) (splitVars (S := S) n) = true := by
  suffices h : ∀ (vs : List Var) (l : List Var), (∀ i ∈ l, i ∈ vs) →
      Exp.simpleInList vs (l.map fun i => (.var i [] : Exp S)) = true from
    h _ _ fun _ hi => hi
  intro vs l hl
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, Exp.simpleInList, Exp.simpleIn, List.isEmpty_nil, Bool.true_and,
      Bool.and_eq_true, List.contains_iff_mem]
    exact ⟨hl a (by simp), ih fun i hi => hl i (by simp [hi])⟩

/-- The real side satisfies the side conditions of its package. -/
theorem splitRealSide_toPkgOk : (splitRealSide Y).toPkgOk [()] = true := by
  simp [Side.toPkgOk, splitRealSide, Side.keyVars, Exp.simpleInList, Exp.simpleIn]

/-- The ideal side satisfies the side conditions of its package. -/
theorem splitIdealSide_toPkgOk : (splitIdealSide Y).toPkgOk [()] = true := by
  have hk : (splitIdealSide Y).keyVars = List.range Y.ts.length := by
    simp [Side.keyVars, splitIdealSide, splitKeys, List.map_fst_zip]
  simp only [Side.toPkgOk, List.all_cons, List.all_nil, Bool.and_true, hk]
  simp [splitIdealSide, Exp.simpleInList, Exp.simpleIn, simpleInList_splitVars]

/-- The answer of the real side: the tuple. -/
theorem splitRealSide_answer (v : Val S) (o : Unit) (vs : List (Val S)) :
    (splitRealSide Y).answer [v] o vs = [v] := by
  simp [Side.answer, Side.keyMem, Side.keyVars, splitRealSide, Mem.write, Mem.env, Exp.evalList,
    Exp.eval, Mem.empty]

/-- Reading the first `n` variables after writing `k` of length `n` to them gives `k`. -/
theorem evalList_splitVars (k : List (Val S)) :
    Exp.evalList (((Mem.empty S).write [] ((List.range k.length).zip k)).env [])
      (splitVars k.length) = k := by
  rw [Exp.evalList_eq_map]
  have hrd : ∀ i (hi : i < k.length),
      (Exp.var i [] : Exp S).eval (((Mem.empty S).write [] ((List.range k.length).zip k)).env []) =
        k[i] := by
    intro i hi
    have h := Mem.write_zip_arr (S := S) id [] i (List.range k.length) k (Mem.empty S)
      List.nodup_range
    rw [List.map_id] at h
    have hl : ((List.range k.length).zip k).lookup i = some k[i] := by
      simpa [List.range_eq_range'] using lookup_zip_range_offset k 0 i hi
    simp only [Exp.eval, Exp.evalList, Mem.env, List.map_nil, h, hl, id, Option.getD_some]
  apply List.ext_getElem
  · simp [splitVars]
  · intro i h₁ h₂
    simp only [splitVars, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply]
    exact hrd i h₂

/-- The answer of the ideal side: the tuple of the components. -/
theorem splitIdealSide_answer (k : List (Val S)) (hk : k.length = Y.ts.length) (o : Unit)
    (vs : List (Val S)) :
    (splitIdealSide Y).answer k o vs = [S.interp Y.tupleFn k] := by
  have hkv : (splitIdealSide Y).keyVars = List.range k.length := by
    simp [Side.keyVars, splitIdealSide, splitKeys, List.map_fst_zip, hk]
  simp only [Side.answer, Side.keyMem, hkv]
  simp only [splitIdealSide, List.zip_nil_left, Mem.write, Exp.evalList, Exp.eval]
  rw [← hk, evalList_splitVars]

/-- **The two sides have the same distribution of answers**: the answer of the real side at a
fresh tuple is distributed as the answer of the ideal side at fresh components. -/
theorem map_answer_splitReal :
    (keyListDist (splitRealSide Y).keys).map (splitRealSide Y).answer =
      (keyListDist (splitIdealSide Y).keys).map (splitIdealSide Y).answer := by
  have hR : (keyListDist (splitRealSide Y).keys).map (splitRealSide Y).answer =
      ((S.dist Y.tupTy).map fun v => (⟨Y.tupTy, v⟩ : Val S)).map
        fun t (_ : Unit) (_ : List (Val S)) => [t] := by
    simp only [splitRealSide, keyListDist, PMF.pure_map, PMF.map_comp]
    rw [← PMF.bind_pure_comp, PMF.bind_bind, ← PMF.bind_pure_comp]
    simp only [PMF.pure_bind, Function.comp_apply]
    congr 1
  have hI : (keyListDist (splitIdealSide Y).keys).map (splitIdealSide Y).answer =
      ((keyListDist (splitKeys Y.ts)).map (S.interp Y.tupleFn)).map
        fun t (_ : Unit) (_ : List (Val S)) => [t] := by
    rw [PMF.map_comp, ← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    refine PMF.bind_congr_support _ _ _ fun k hk => ?_
    have hl := length_of_mem_support_keyListDist _ hk
    simp only [splitIdealSide, splitKeys, List.length_zip, List.length_range, min_self] at hl
    simp only [Function.comp_apply]
    congr 1
    funext o vs
    exact splitIdealSide_answer Y k hl o vs
  rw [hR, hI, Y.dist_split]

/-- **The advantage of the split.** Against every adversary within a grade admitted by the
replication parameter, the advantage between the replications of `splitReal` and `splitIdeal` is
`0`. -/
theorem split_adv (nq : ParamId) (q : Unit → ℕ) (ρ : ParamVal) (hρ : q () ≤ ρ nq)
    (dflt : List (Val S)) (B : OracleAdv (Unit × List (Val S)) (List (Val S)) Bool)
    (hB : B.IsSlotBound Prod.fst q) :
    KeyedGame.advantage (((splitReal Y).reuse q 0 fun _ => nq).repl ρ dflt)
      (((splitIdeal Y).reuse q 0 fun _ => nq).repl ρ dflt) B = 0 := by
  rw [KeyedGame.advantage, splitReal, splitIdeal, Side.reuse_game, Side.reuse_game,
    Side.accept_toPkg _ [()] _ _ q ρ (fun _ => hρ) (fun _ => List.mem_singleton.2 rfl)
      (splitRealSide_toPkgOk Y) dflt B hB,
    Side.accept_toPkg _ [()] _ _ q ρ (fun _ => hρ) (fun _ => List.mem_singleton.2 rfl)
      (splitIdealSide_toPkgOk Y) dflt B hB,
    Side.accept_keyed_of_map_answer _ _ (map_answer_splitReal Y), absDiff_self]

/-- **The split as an equivalence of the library**: the replications of `splitReal` and
`splitIdeal` with the replication parameter `nq`, at bound `0`. -/
noncomputable def splitLib (nq : ParamId) (dflt : List (Val S)) : CvEquiv S :=
  CvEquiv.ofReuse splitArgTy (fun _ => [Y.tupTy]) (splitReal Y) (splitIdeal Y) 0 (fun _ => nq)
    (fun _ _ _ => rfl) dflt (fun _ => rfl) (fun _ => rfl)
    (fun q => by
      rw [splitIdeal, Side.reuse_game]
      exact Side.sideB_toPkg _ _ _ _ _ (splitIdealSide_toPkgOk Y)) (fun _ => rfl)
    (fun _ _ => 0) (fun _ => monotone_const)
    fun q ρ hρ B hB => (split_adv Y nq q ρ (hρ ()).ge dflt B hB).le

end Lib

end CatCrypt.GameLang
