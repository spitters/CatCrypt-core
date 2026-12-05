/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Erase

/-!
# `removeAssign` across a site under replication

CryptoVerif's `remove_assign` of a definition `x <- M` whose term reads draws of the replication
at the current indices: `sk <- skgen(r[i])` under `foreach i <= N`, read as `sk[i]` in an oracle of
a site that the instance `i` made available (HPKE's `Osetup[i]` and `Oadec[i, iad]`). Core
`removeAssign` (`Pass/Exact.lean`) takes only terms of the draws of the first activation at the
empty indices; here `M` reads variables of a list `V` at the replication indices `is` of the
definition, and a read `x[ix]` becomes `M` with `ix` for `is`.

The invariant (`RrInv`): every defined cell `x[w]` holds the value of `M` at the indices `w`, except
the cell at the current indices while a variable of `V` has been written there and `x` not yet
(the flag `pend` of the check `Body.rrOk`). While pending, the body reads no `x`, and it does not
return. A write of a variable of `V` happens only under the indices `is` (at the indices `w` of
the instance, where it can change only the cell `x[w]`); a write of `x` is the definition
`x <- M` under the indices `is`.

## Main results

* `Exp.readsAt`, `rrSubst`, `Exp.eval_subst_readsAt` — terms reading variables at fixed indices,
  the substitution of a read of `x`, and its value.
* `Body.rmS` — the bodies with a substitution for the reads of `x` and its definitions removed.
* `RrInv`, `Body.rrOk`, `OSet.rrOk`, `Pkg.rrOk` — the invariant and the check.
* `Body.sim_rmS`, `Body.lower_rrInv` — the simulation of a body and the invariant over its runs.
* `removeAssignRepl`, `removeAssignRepl_sound` — the pass and its soundness at bound `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Terms reading variables at fixed indices -/

mutual

/-- Whether a term reads only variables of `V`, each at the index terms `ix`, under function
symbols. -/
def Exp.readsAt (V : List Var) (ix : List (Exp S)) : Exp S → Bool
  | .var y jx => V.contains y && jx == ix
  | .idx _ => false
  | .cell _ => false
  | .isDef _ _ => false
  | .app _ args => Exp.readsAtList V ix args

/-- `Exp.readsAt` on a list of terms. -/
def Exp.readsAtList (V : List Var) (ix : List (Exp S)) : List (Exp S) → Bool
  | [] => true
  | m :: ms => m.readsAt V ix && Exp.readsAtList V ix ms

end

/-- The index term of the replication index `i` in a substitution of the indices `is` by `ix`. -/
def idxLookup (is : List RepIdx) (ix : List (Exp S)) (i : RepIdx) : Exp S :=
  ((is.zip ix).lookup i).getD (.idx i)

/-- The substitution of `ix` for distinct indices `is` maps the index terms of `is` to `ix`. -/
theorem map_idxLookup : ∀ (is : List RepIdx) (ix : List (Exp S)), is.Nodup →
    is.length = ix.length → is.map (idxLookup is ix) = ix
  | [], [], _, _ => rfl
  | i :: is, m :: ix, hn, hl => by
    rw [List.nodup_cons] at hn
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have hrest : is.map (idxLookup (i :: is) (m :: ix)) = is.map (idxLookup is ix) :=
      List.map_congr_left fun j hj => by
        have hji : (j == i) = false := by
          simp only [beq_eq_false_iff_ne]
          rintro rfl
          exact hn.1 hj
        simp [idxLookup, List.lookup, hji]
    simp [idxLookup, hrest, map_idxLookup is ix hn.2 hl]
  | [], _ :: _, _, hl => by simp at hl
  | _ :: _, [], _, hl => by simp at hl

/-- The substitution of the read `x[ix]` by `M` with `ix` for the indices `is`. -/
def rrSubst (x : Var) (M : Exp S) (is : List RepIdx) (y : Var) (ix : List (Exp S)) : Exp S :=
  if y = x then M.subst (fun z jx => .var z jx) (idxLookup is ix) else .var y ix

section ReadsAt

variable {V : List Var}

mutual

/-- **The value of a term reading at fixed indices** depends only on the values of the variables
of `V` at those indices. -/
theorem Exp.eval_readsAt {ix : List (Exp S)} {e e' : ExpEnv S}
    (h : ∀ y ∈ V, e.read y (Exp.evalList e ix) = e'.read y (Exp.evalList e' ix)) :
    ∀ m : Exp S, m.readsAt V ix = true → m.eval e = m.eval e'
  | .var y jx, hm => by
    simp only [Exp.readsAt, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hm
    obtain ⟨hy, rfl⟩ := hm
    exact h y hy
  | .idx _, hm => by simp [Exp.readsAt] at hm
  | .cell _, hm => by simp [Exp.readsAt] at hm
  | .isDef _ _, hm => by simp [Exp.readsAt] at hm
  | .app f args, hm => by
    rw [Exp.eval, Exp.eval, Exp.evalList_readsAt h args (by simpa only [Exp.readsAt] using hm)]

/-- `Exp.eval_readsAt` on lists of terms. -/
theorem Exp.evalList_readsAt {ix : List (Exp S)} {e e' : ExpEnv S}
    (h : ∀ y ∈ V, e.read y (Exp.evalList e ix) = e'.read y (Exp.evalList e' ix)) :
    ∀ ms : List (Exp S), Exp.readsAtList V ix ms = true → Exp.evalList e ms = Exp.evalList e' ms
  | [], _ => rfl
  | m :: ms, hm => by
    simp only [Exp.readsAtList, Bool.and_eq_true] at hm
    rw [Exp.evalList, Exp.evalList, Exp.eval_readsAt h m hm.1, Exp.evalList_readsAt h ms hm.2]

end

mutual

/-- **The value of a substituted term reading at the indices `is`**: with `ix` for `is`, the
term reads the variables of `V` at `ix`. -/
theorem Exp.eval_subst_readsAt {is : List RepIdx} {ix : List (Exp S)} (hn : is.Nodup)
    (hl : is.length = ix.length) {e e' : ExpEnv S}
    (h : ∀ y ∈ V, e.read y (Exp.evalList e ix) = e'.read y (Exp.evalList e' (is.map .idx))) :
    ∀ m : Exp S, m.readsAt V (is.map .idx) = true →
      (m.subst (fun z jx => .var z jx) (idxLookup is ix)).eval e = m.eval e'
  | .var y jx, hm => by
    simp only [Exp.readsAt, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hm
    obtain ⟨hy, rfl⟩ := hm
    rw [Exp.subst, Exp.substList_eq_map, List.map_map]
    have hc : (Exp.subst (fun z jx => .var z jx) (idxLookup is ix) ∘ Exp.idx) =
        idxLookup (S := S) is ix := by
      funext i
      simp [Exp.subst]
    rw [hc, map_idxLookup is ix hn hl]
    exact h y hy
  | .idx _, hm => by simp [Exp.readsAt] at hm
  | .cell _, hm => by simp [Exp.readsAt] at hm
  | .isDef _ _, hm => by simp [Exp.readsAt] at hm
  | .app f args, hm => by
    rw [Exp.subst, Exp.eval, Exp.eval,
      Exp.evalList_subst_readsAt hn hl h args (by simpa only [Exp.readsAt] using hm)]

/-- `Exp.eval_subst_readsAt` on lists of terms. -/
theorem Exp.evalList_subst_readsAt {is : List RepIdx} {ix : List (Exp S)} (hn : is.Nodup)
    (hl : is.length = ix.length) {e e' : ExpEnv S}
    (h : ∀ y ∈ V, e.read y (Exp.evalList e ix) = e'.read y (Exp.evalList e' (is.map .idx))) :
    ∀ ms : List (Exp S), Exp.readsAtList V (is.map .idx) ms = true →
      Exp.evalList e (Exp.substList (fun z jx => .var z jx) (idxLookup is ix) ms) =
        Exp.evalList e' ms
  | [], _ => rfl
  | m :: ms, hm => by
    simp only [Exp.readsAtList, Bool.and_eq_true] at hm
    rw [Exp.substList, Exp.evalList, Exp.evalList, Exp.eval_subst_readsAt hn hl h m hm.1,
      Exp.evalList_subst_readsAt hn hl h ms hm.2]

end

end ReadsAt

/-- The index values of the zip of distinct indices with values of the same length. -/
theorem IdxEnv.map_get_zip (is : List RepIdx) (w : List ℕ) (hn : is.Nodup)
    (hl : is.length = w.length) : is.map (IdxEnv.get (is.zip w)) = w := by
  have h1 : (is.zip w).map Prod.fst = is := List.map_fst_zip hl.le
  have h2 := IdxEnv.map_get (is.zip w) (by rw [h1]; exact hn)
  rw [h1] at h2
  rw [h2, IdxEnv.vals, List.map_snd_zip hl.ge]

/-- The values of the index terms of the indices `is` at the environment of a memory are the
values of the indices. -/
theorem Mem.read_env_idx (m : Mem S) (ι : IdxEnv) (is : List RepIdx) (y : Var) :
    (m.env ι).read y (Exp.evalList (m.env ι) (is.map .idx)) =
      (m.arr y (is.map ι.get)).getD S.dfltVal := by
  change (m.arr y ((Exp.evalList (m.env ι) (is.map .idx)).map S.valIdx)).getD S.dfltVal = _
  rw [evalList_map_idx]

/-! ## Bodies with a substitution for the reads of `x` -/

mutual

/-- A body with `σ` substituted for the array reads in the terms it reads, and the definitions of
`x` removed. Patterns and the conditions of `find` and `get` are kept. -/
def Body.rmS (x : Var) (σ : Var → List (Exp S) → Exp S) : Body S Imp → Body S Imp
  | .ret ms n => .ret (Exp.substList σ .idx ms) n
  | .yield => .yield
  | .abort e => .abort e
  | .sample y t k => .sample y t (k.rmS x σ)
  | .assign y m k => if y = x then k.rmS x σ else .assign y (m.subst σ .idx) (k.rmS x σ)
  | .letPat p m k₁ k₂ => .letPat p (m.subst σ .idx) (k₁.rmS x σ) (k₂.rmS x σ)
  | .setCell c m k => .setCell c (m.subst σ .idx) (k.rmS x σ)
  | .ite c k₁ k₂ => .ite (c.subst σ .idx) (k₁.rmS x σ) (k₂.rmS x σ)
  | .find bs k => .find (Branches.rmS x σ bs) (k.rmS x σ)
  | .event e ms k => .event e (Exp.substList σ .idx ms) (k.rmS x σ)
  | .insert t ms k => .insert t (Exp.substList σ .idx ms) (k.rmS x σ)
  | .get t ps c k₁ k₂ => .get t ps c (k₁.rmS x σ) (k₂.rmS x σ)
  | .call xs q ms k => .call xs q (Exp.substList σ .idx ms) (k.rmS x σ)
  | .hybrid i n b₁ b₀ => .hybrid i n (b₁.rmS x σ) (b₀.rmS x σ)

/-- `Body.rmS` in the bodies of the branches of a `find`. -/
def Branches.rmS (x : Var) (σ : Var → List (Exp S) → Exp S) : Branches S Imp → Branches S Imp
  | .nil => .nil
  | .cons us defd c k rest => .cons us defd c (k.rmS x σ) (Branches.rmS x σ rest)

end

/-- `Branches.rmS` keeps the branch conditions. -/
theorem Branches.query_rmS (x : Var) (σ : Var → List (Exp S) → Exp S) :
    ∀ bs : Branches S Imp, (Branches.rmS x σ bs).query = bs.query
  | .nil => rfl
  | .cons us defd c k rest => by
    rw [Branches.rmS, Branches.query, Branches.query, Branches.query_rmS x σ rest]

/-! ## The check -/

mutual

/-- Whether every read `x[ix]` of a term has `n` index terms. -/
def Exp.xLen (x : Var) (n : ℕ) : Exp S → Bool
  | .var y ix => (y != x || ix.length == n) && Exp.xLenList x n ix
  | .idx _ => true
  | .cell _ => true
  | .isDef _ ix => Exp.xLenList x n ix
  | .app _ args => Exp.xLenList x n args

/-- `Exp.xLen` on a list of terms. -/
def Exp.xLenList (x : Var) (n : ℕ) : List (Exp S) → Bool
  | [] => true
  | m :: ms => m.xLen x n && Exp.xLenList x n ms

end

/-- The side condition on a term: no definedness test of `x`, every read of `x` at `n` index terms,
and no read of `x` unless the invariant holds at every cell (`act`). -/
def Exp.rrT (x : Var) (n : ℕ) (act : Bool) (m : Exp S) : Bool :=
  m.noDef x && m.xLen x n && (act || !m.occurs x)

/-- `Exp.rrT` on a list of terms. -/
def Exp.rrTList (x : Var) (n : ℕ) (act : Bool) (ms : List (Exp S)) : Bool :=
  Exp.noDefList x ms && Exp.xLenList x n ms && (act || !Exp.occursList x ms)

mutual

/-- **The check of `removeAssignRepl` in a body** under replication indices that are the indices
`is` of the definition when `atIs`, with `n` the length of `is`, and the flag `pend` of a write of a
variable of `V` at the current indices not yet followed by the definition of `x`. A variable of `V`
is written only by a draw or an assignment under the indices `is`, which sets `pend`; `x` only by
`x <- M` under the indices `is`, which clears it. While pending the body reads no `x` and does not
end. -/
def Body.rrOk (x : Var) (M : Exp S) (V : List Var) (n : ℕ) (atIs : Bool) :
    Bool → Body S Imp → Bool
  | pend, .ret ms _ => !pend && Exp.rrTList x n true ms
  | pend, .yield => !pend
  | pend, .abort _ => !pend
  | pend, .sample y _ k =>
    y != x && if V.contains y then atIs && k.rrOk x M V n atIs true else k.rrOk x M V n atIs pend
  | pend, .assign y m k =>
    if y = x then decide (m = M) && atIs && k.rrOk x M V n atIs false
    else m.rrT x n (!pend) &&
      if V.contains y then atIs && k.rrOk x M V n atIs true else k.rrOk x M V n atIs pend
  | pend, .letPat p m k₁ k₂ =>
    !p.occurs x && !p.vars.contains x && !p.vars.any V.contains && m.rrT x n (!pend) &&
      k₁.rrOk x M V n atIs pend && k₂.rrOk x M V n atIs pend
  | pend, .setCell _ m k => m.rrT x n (!pend) && k.rrOk x M V n atIs pend
  | pend, .ite c k₁ k₂ =>
    c.rrT x n (!pend) && k₁.rrOk x M V n atIs pend && k₂.rrOk x M V n atIs pend
  | pend, .find bs k => Branches.rrOk x M V n atIs pend bs && k.rrOk x M V n atIs pend
  | pend, .event _ ms k => Exp.rrTList x n (!pend) ms && k.rrOk x M V n atIs pend
  | pend, .insert _ ms k => Exp.rrTList x n (!pend) ms && k.rrOk x M V n atIs pend
  | pend, .get _ ps c k₁ k₂ => !ps.any (Pat.occurs x) && !(Pat.varsList ps).contains x &&
      !(Pat.varsList ps).any V.contains && !c.occurs x && k₁.rrOk x M V n atIs pend &&
      k₂.rrOk x M V n atIs pend
  | pend, .call xs _ ms k => !xs.contains x && !xs.any V.contains && Exp.rrTList x n (!pend) ms &&
      k.rrOk x M V n atIs pend
  | pend, .hybrid _ _ b₁ b₀ => b₁.rrOk x M V n atIs pend && b₀.rrOk x M V n atIs pend

/-- The check of `removeAssignRepl` in the branches of a `find`: neither `x` nor a variable of `V`
is an index variable, `x` does not occur in the conditions, and no cell is pending (the `find`
ends the body when its result names no branch). -/
def Branches.rrOk (x : Var) (M : Exp S) (V : List Var) (n : ℕ) (atIs : Bool) (pend : Bool) :
    Branches S Imp → Bool
  | .nil => !pend
  | .cons us defd c k rest =>
    !us.any (·.1 == x) && !us.any (fun u => V.contains u.1) &&
      !defd.any (fun d => d.1 == x || Exp.occursList x d.2) && !c.occurs x &&
      k.rrOk x M V n atIs pend && Branches.rrOk x M V n atIs pend rest

end

/-- The check of `removeAssignRepl` in the declarations of an oracle set under the replication
indices `cur`. -/
def OSet.rrOk (x : Var) (M : Exp S) (V : List Var) (is : List RepIdx) (cur : List RepIdx) :
    OSet S Imp I → Bool
  | .nil => true
  | .par Q₁ Q₂ => Q₁.rrOk x M V is cur && Q₂.rrOk x M V is cur
  | .repl i _ Q => Q.rrOk x M V is (cur ++ [i])
  | .decl _ _ b _ => b.rrOk x M V is.length (cur == is) false

/-- The check of `removeAssignRepl` in a package: the initial oracle set under no replication
index, and the oracle set of each site under the indices of the site. -/
def Pkg.rrOk (x : Var) (M : Exp S) (V : List Var) (is : List RepIdx) (P : Pkg S Imp I) : Bool :=
  P.oracles.rrOk x M V is [] && P.sites.all fun e => match P.siteCtx e.1 with
    | some c => e.2.rrOk x M V is c.cur
    | none => true

/-- The side condition of `removeAssignRepl` on a declaration: its arguments are neither `x` nor
variables of `V`, and `x` occurs in no term of its guard. -/
def rrDeclOk (x : Var) (V : List Var) (xs : List (Var × S.Ty)) (_ : Body S Imp)
    (g : List (Exp S)) : Bool :=
  !xs.any (·.1 == x) && !xs.any (fun y => V.contains y.1) && g.all fun c => !c.occurs x

section Inst

variable (ρ : ParamVal)

/-- The body of an instance of an oracle set passing the check, at the indices of the instance,
passes `Body.rrOk` with the indices `is` when they are the indices of the instance. -/
theorem OSet.rrOk_inst? (x : Var) (M : Exp S) (V : List Var) (is : List RepIdx) :
    ∀ (Q : OSet S Imp I) (ιo : IdxEnv) (o : I.Orc) (ĩ : List ℕ) (ι : IdxEnv)
      (xs : List (Var × S.Ty)) (b : Body S Imp),
    Q.rrOk x M V is (ιo.map Prod.fst) = true → Q.inst? ρ ιo o ĩ = some (ι, xs, b) →
    b.rrOk x M V is.length (ι.map Prod.fst == is) false = true
  | .nil, _, _, _, _, _, _, _, h => by simp [OSet.inst?] at h
  | .par Q₁ Q₂, ιo, o, ĩ, ι, xs, b, hc, h => by
    simp only [OSet.rrOk, Bool.and_eq_true] at hc
    simp only [OSet.inst?] at h
    cases h₁ : Q₁.inst? ρ ιo o ĩ with
    | some v =>
      rw [h₁, Option.some_or] at h
      cases h
      exact OSet.rrOk_inst? x M V is Q₁ ιo o ĩ ι xs b hc.1 h₁
    | none =>
      rw [h₁, Option.none_or] at h
      exact OSet.rrOk_inst? x M V is Q₂ ιo o ĩ ι xs b hc.2 h
  | .repl i n Q, ιo, o, [], _, _, _, _, h => by simp [OSet.inst?] at h
  | .repl i n Q, ιo, o, v :: ĩ, ι, xs, b, hc, h => by
    simp only [OSet.inst?] at h
    split_ifs at h
    exact OSet.rrOk_inst? x M V is Q (ιo ++ [(i, v)]) o ĩ ι xs b
      (by simpa [OSet.rrOk] using hc) h
  | .decl o' xs' b' g, ιo, o, ĩ, ι, xs, b, hc, h => by
    simp only [OSet.inst?] at h
    split_ifs at h
    cases h
    exact hc

/-- The body of an instance available at a state satisfying the invariant of the denotation, in a
package passing the check, passes `Body.rrOk` at the indices of the instance. -/
theorem Pkg.rrOk_inst? {x : Var} {M : Exp S} {V : List Var} {is : List RepIdx} {P : Pkg S Imp I}
    (hP : P.rrOk x M V is = true) {st : DenSt S} (hst : P.DenInv st) {o : I.Orc} {ĩ : List ℕ}
    {ι : IdxEnv} {xs : List (Var × S.Ty)} {b : Body S Imp}
    (h : P.inst? ρ st.avail o ĩ = some (ι, xs, b)) :
    b.rrOk x M V is.length (ι.map Prod.fst == is) false = true := by
  unfold Pkg.inst? at h
  obtain ⟨sp, -, hf⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff] at hf
  obtain ⟨ι0, hav, Q, hQ, hinst⟩ := hf
  simp only [Pkg.rrOk, Bool.and_eq_true, List.all_eq_true] at hP
  rcases sp with ⟨_ | n, pre⟩
  · obtain rfl := hst.initAvail _ _ hav
    simp only [Pkg.oset?, Option.some.injEq] at hQ
    subst hQ
    exact OSet.rrOk_inst? ρ x M V is P.oracles [] o _ ι xs b hP.1 hinst
  · obtain ⟨c, hc, hcur, -⟩ := hst.site n pre ι0 hav
    simp only [Pkg.oset?, Option.map_eq_some_iff] at hQ
    obtain ⟨e, he, rfl⟩ := hQ
    have heq := List.find?_some he
    simp only [beq_iff_eq] at heq
    have h2 := hP.2 e (List.mem_of_find?_eq_some he)
    rw [heq, hc] at h2
    exact OSet.rrOk_inst? ρ x M V is e.2 ι0 o _ ι xs b (by rw [hcur]; exact h2) hinst

end Inst

/-! ## The invariant -/

/-- **The invariant of `removeAssignRepl`.** Every defined cell `x[w]`, other than the pending
cell `w₀`, has as many indices as `is` and holds the value of `M` at the indices `w`. -/
def RrInv (x : Var) (M : Exp S) (is : List RepIdx) (w₀ : Option (List ℕ)) (m : Mem S) : Prop :=
  ∀ w v, m.arr x w = some v → w₀ ≠ some w → w.length = is.length ∧ v = M.eval (m.env (is.zip w))

/-- The pending cell of a body at the indices `ι` with the flag `pend`. -/
def pendAt (pend : Bool) (ι : IdxEnv) : Option (List ℕ) := if pend then some ι.vals else none

section Inv

variable {x : Var} {M : Exp S} {V : List Var} {is : List RepIdx}

/-- Memories whose variables of `V` agree at `w` give `M` the same value at the indices `w`. -/
theorem eval_zip_congr (hM : M.readsAt V (is.map .idx) = true) {m m' : Mem S} {w : List ℕ}
    (h : ∀ y ∈ V, m'.arr y (is.map (IdxEnv.get (is.zip w))) =
      m.arr y (is.map (IdxEnv.get (is.zip w)))) :
    M.eval (m'.env (is.zip w)) = M.eval (m.env (is.zip w)) :=
  Exp.eval_readsAt (fun y hy => by rw [Mem.read_env_idx, Mem.read_env_idx, h y hy]) M hM

/-- Writes of variables other than `x` and those of `V` keep the invariant. -/
theorem rrInv_write_other (hM : M.readsAt V (is.map .idx) = true) {w₀ : Option (List ℕ)}
    {m : Mem S} (h : RrInv x M is w₀ m) (ĩ : List ℕ) (bs : List (Var × Val S))
    (hb : ∀ b ∈ bs, b.1 ≠ x ∧ b.1 ∉ V) : RrInv x M is w₀ (m.write ĩ bs) := by
  intro w v hv hw
  have hxb : x ∉ bs.map Prod.fst := fun hm => by
    obtain ⟨b, hb', he⟩ := List.mem_map.1 hm
    exact (hb b hb').1 he
  rw [Mem.write_arr_eq_of_not_mem ĩ x bs m hxb] at hv
  obtain ⟨hl, hv⟩ := h w v hv hw
  refine ⟨hl, hv.trans (eval_zip_congr hM fun y hy => ?_).symm⟩
  have hyb : y ∉ bs.map Prod.fst := fun hm => by
    obtain ⟨b, hb', he⟩ := List.mem_map.1 hm
    exact (hb b hb').2 (he ▸ hy)
  rw [Mem.write_arr_eq_of_not_mem ĩ y bs m hyb]

/-- A memory change that keeps the arrays keeps the invariant. -/
theorem rrInv_of_arr_eq (hM : M.readsAt V (is.map .idx) = true) {w₀ : Option (List ℕ)}
    {m m' : Mem S} (h : RrInv x M is w₀ m) (he : m'.arr = m.arr) : RrInv x M is w₀ m' := by
  intro w v hv hw
  rw [he] at hv
  obtain ⟨hl, hv⟩ := h w v hv hw
  exact ⟨hl, hv.trans (eval_zip_congr hM fun y _ => by rw [he]).symm⟩

/-- **A write at the indices `ĩ`** keeps the invariant with the cell `ĩ`
pending, from the invariant with no cell or `ĩ` pending. -/
theorem rrInv_write_pend (hM : M.readsAt V (is.map .idx) = true) (hn : is.Nodup)
    {w₀ : Option (List ℕ)} {m : Mem S} {ĩ : List ℕ} (h : RrInv x M is w₀ m)
    (hw₀ : w₀ = none ∨ w₀ = some ĩ) (bs : List (Var × Val S)) :
    RrInv x M is (some ĩ) (m.write ĩ bs) := by
  intro w v hv hw
  have hwi : w ≠ ĩ := fun h' => hw (by rw [h'])
  rw [Mem.write_arr_of_not_mem m ĩ bs x w (Or.inr hwi)] at hv
  obtain ⟨hl, hv⟩ := h w v hv (by rcases hw₀ with rfl | rfl <;> simp [Ne.symm hwi])
  refine ⟨hl, hv.trans (eval_zip_congr hM fun y _ => ?_).symm⟩
  rw [IdxEnv.map_get_zip is w hn hl.symm, Mem.write_arr_of_not_mem m ĩ bs y w (Or.inr hwi)]

/-- **The definition `x <- M` under the indices `is`** restores the invariant at every cell. -/
theorem rrInv_write_x (hM : M.readsAt V (is.map .idx) = true) (hxV : x ∉ V) {ι : IdxEnv}
    (hι : ι.map Prod.fst = is) {w₀ : Option (List ℕ)} {m : Mem S} (h : RrInv x M is w₀ m)
    (hw₀ : w₀ = none ∨ w₀ = some ι.vals) :
    RrInv x M is none (m.write ι.vals [(x, M.eval (m.env ι))]) := by
  have hz : is.zip ι.vals = ι := by
    rw [← hι, IdxEnv.vals, ← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]
  have hE : ∀ w, M.eval ((m.write ι.vals [(x, M.eval (m.env ι))]).env (is.zip w)) =
      M.eval (m.env (is.zip w)) := fun w => eval_zip_congr hM fun y hy => by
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
    exact h w v hv (by rcases hw₀ with rfl | rfl <;> simp [Ne.symm hw])

end Inv

/-! ## Values of substituted terms -/

section EvalRr

variable {x : Var} {M : Exp S} {V : List Var} {is : List RepIdx}

mutual

/-- **The value of a term with the reads of `x` substituted.** A term without definedness test of
`x` whose reads of `x` have as many indices as `is` and are defined evaluates, with `M` at the read
indices substituted for `x`, at the memory with `x` erased as at the memory, where every defined
cell of `x` holds the value of `M` at its indices (when `x` occurs). -/
theorem Exp.eval_rr (hM : M.readsAt V (is.map .idx) = true) (hxV : x ∉ V) (hn : is.Nodup)
    {ML : Mem S} {act : Bool} (hinv : act = true → RrInv x M is none ML) (ι : IdxEnv) :
    ∀ m : Exp S, m.noDef x = true → m.xLen x is.length = true → (m.occurs x = true → act = true) →
      m.Defd (ML.env ι) →
      (m.subst (rrSubst x M is) .idx).eval ((ML.erase [x]).env ι) = m.eval (ML.env ι)
  | .var y ix, hnd, hl, ha, hd => by
    simp only [Exp.xLen, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hl
    have hix := Exp.evalList_rr hM hxV hn hinv ι ix (by simpa only [Exp.noDef] using hnd) hl.2
      (fun h => ha (by simp [Exp.occurs, h])) hd.1
    rw [Exp.subst]
    by_cases hy : y = x
    · subst hy
      have hact := ha (by simp [Exp.occurs])
      have hlen : ix.length = is.length := hl.1.resolve_left (not_not.2 rfl)
      simp only [rrSubst, ↓reduceIte]
      have hd2 : (ML.arr y ((Exp.evalList (ML.env ι) ix).map S.valIdx)).isSome = true := hd.2
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hd2
      obtain ⟨hlw, hvM⟩ := hinv hact _ v hv (by simp)
      have hl' : is.length = (Exp.substList (rrSubst y M is) .idx ix).length := by
        rw [Exp.substList_eq_map, List.length_map, hlen]
      rw [Exp.eval_subst_readsAt hn hl' (e' := ML.env (is.zip
        ((Exp.evalList (ML.env ι) ix).map S.valIdx))) (fun z hz => ?_) M hM]
      · change _ = (ML.arr y _).getD S.dfltVal
        rw [hv, Option.getD_some, hvM]
      · rw [Mem.read_env_idx, IdxEnv.map_get_zip is _ hn hlw.symm]
        change ((ML.erase [y]).arr z ((Exp.evalList ((ML.erase [y]).env ι)
          (Exp.substList (rrSubst y M is) .idx ix)).map S.valIdx)).getD S.dfltVal = _
        have hzy : z ∉ [y] := by
          simp only [List.mem_singleton]
          rintro rfl
          exact hxV hz
        rw [hix, Mem.erase_arr_of_not_mem _ _ _ hzy]
    · simp only [rrSubst, hy, ↓reduceIte]
      rw [Exp.eval, Exp.eval, hix]
      have hyx : y ∉ [x] := by simpa using hy
      simp [Mem.env, Mem.erase_arr_of_not_mem _ _ _ hyx]
  | .idx i, _, _, _, _ => by rw [Exp.subst, Exp.eval, Exp.eval]; rfl
  | .cell c, _, _, _, _ => rfl
  | .isDef y ix, hnd, hl, ha, hd => by
    simp only [Exp.noDef, Bool.and_eq_true, bne_iff_ne, ne_eq] at hnd
    rw [Exp.subst, Exp.eval, Exp.eval, Exp.evalList_rr hM hxV hn hinv ι ix hnd.2
      (by simpa only [Exp.xLen] using hl) (fun h => ha (by simp [Exp.occurs, h])) hd]
    have hyx : y ∉ [x] := by simpa using hnd.1
    simp [Mem.env, Mem.erase_arr_of_not_mem _ _ _ hyx]
  | .app f args, hnd, hl, ha, hd => by
    rw [Exp.subst, Exp.eval, Exp.eval, Exp.evalList_rr hM hxV hn hinv ι args hnd
      (by simpa only [Exp.xLen] using hl) (fun h => ha (by simpa [Exp.occurs] using h)) hd]

/-- `Exp.eval_rr` on lists of terms. -/
theorem Exp.evalList_rr (hM : M.readsAt V (is.map .idx) = true) (hxV : x ∉ V) (hn : is.Nodup)
    {ML : Mem S} {act : Bool} (hinv : act = true → RrInv x M is none ML) (ι : IdxEnv) :
    ∀ ms : List (Exp S), Exp.noDefList x ms = true → Exp.xLenList x is.length ms = true →
      (Exp.occursList x ms = true → act = true) → Exp.DefdList (ML.env ι) ms →
      Exp.evalList ((ML.erase [x]).env ι) (Exp.substList (rrSubst x M is) .idx ms) =
        Exp.evalList (ML.env ι) ms
  | [], _, _, _, _ => rfl
  | m :: ms, hnd, hl, ha, hd => by
    simp only [Exp.noDefList, Exp.xLenList, Bool.and_eq_true] at hnd hl
    rw [Exp.substList, Exp.evalList, Exp.evalList,
      Exp.eval_rr hM hxV hn hinv ι m hnd.1 hl.1 (fun h => ha (by simp [Exp.occursList, h])) hd.1,
      Exp.evalList_rr hM hxV hn hinv ι ms hnd.2 hl.2
        (fun h => ha (by simp [Exp.occursList, h])) hd.2]

end

/-- `Exp.evalList_rr` under the side condition `Exp.rrTList`. -/
theorem Exp.evalList_rrT (hM : M.readsAt V (is.map .idx) = true) (hxV : x ∉ V) (hn : is.Nodup)
    {ML : Mem S} {act : Bool} (hinv : act = true → RrInv x M is none ML) (ι : IdxEnv)
    (ms : List (Exp S)) (h : Exp.rrTList x is.length act ms = true)
    (hd : Exp.DefdList (ML.env ι) ms) :
    Exp.evalList ((ML.erase [x]).env ι) (Exp.substList (rrSubst x M is) .idx ms) =
      Exp.evalList (ML.env ι) ms := by
  simp only [Exp.rrTList, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine Exp.evalList_rr hM hxV hn hinv ι ms h.1.1 h.1.2 (fun ho => ?_) hd
  rcases h.2 with h | h
  · exact h
  · rw [ho] at h; cases h

/-- `Exp.evalList_rrT` on one term. -/
theorem Exp.eval_rrT (hM : M.readsAt V (is.map .idx) = true) (hxV : x ∉ V) (hn : is.Nodup)
    {ML : Mem S} {act : Bool} (hinv : act = true → RrInv x M is none ML) (ι : IdxEnv)
    (m : Exp S) (h : m.rrT x is.length act = true) (hd : Exp.DefdList (ML.env ι) [m]) :
    Exp.evalList ((ML.erase [x]).env ι) (Exp.substList (rrSubst x M is) .idx [m]) =
      Exp.evalList (ML.env ι) [m] := by
  refine Exp.evalList_rrT hM hxV hn hinv ι [m] ?_ hd
  simp only [Exp.rrT, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  simp only [Exp.rrTList, Exp.noDefList, Exp.xLenList, Exp.occursList, h.1.1, h.1.2,
    Bool.and_true, Bool.or_false, Bool.true_and]
  rcases h.2 with h | h <;> simp [h]

end EvalRr

/-! ## Simulation of bodies -/

/-- The conditions of the branches of a `find` passing the check do not read `x`, and neither `x`
nor a variable of `V` is an index variable of them. -/
theorem Branches.rrOk_query (x : Var) (M : Exp S) (V : List Var) (n : ℕ) (atIs pend : Bool) :
    ∀ bs : Branches S Imp, Branches.rrOk x M V n atIs pend bs = true → ∀ br ∈ bs.query,
      (∀ y, (br.2.1.any (fun d => d.1 == y || Exp.occursList y d.2) || br.2.2.occurs y) = true →
        y ≠ x) ∧ ∀ u ∈ br.1, u.1 ≠ x ∧ u.1 ∉ V
  | .nil, _, br, hbr => by simp [Branches.query] at hbr
  | .cons us defd c k rest, hok, br, hbr => by
    simp only [Branches.rrOk, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hok
    simp only [Branches.query, List.mem_cons] at hbr
    rcases hbr with rfl | hbr
    · grind
    · exact Branches.rrOk_query x M V n atIs pend rest hok.2 br hbr

/-- The index variables of a branch of a `find` passing the check are neither `x` nor variables of
`V`. -/
theorem Branches.rrOk_vars (x : Var) (M : Exp S) (V : List Var) (n : ℕ) (atIs pend : Bool)
    (bs : Branches S Imp) (hok : Branches.rrOk x M V n atIs pend bs = true) (j : ℕ)
    (u : Var × ParamId) (hu : u ∈ bs.vars j) : u.1 ≠ x ∧ u.1 ∉ V := by
  unfold Branches.vars at hu
  cases hq : bs.query[j]? with
  | none => simp [hq] at hu
  | some br =>
    simp only [hq, Option.map_some, Option.getD_some] at hu
    exact (Branches.rrOk_query x M V n atIs pend bs hok br (List.mem_of_getElem? hq)).2 u hu

section SimRr

variable (ρ : ParamVal) {x : Var} {M : Exp S} {V : List Var} {is : List RepIdx}

/-- A pending cell of a body is no cell or the current one. -/
theorem pendAt_cases (pend : Bool) (ι : IdxEnv) :
    pendAt pend ι = none ∨ pendAt pend ι = some ι.vals := by
  cases pend <;> simp [pendAt]

mutual

/-- **Simulation of `removeAssignRepl` in a body.** From a memory satisfying the invariant with
the pending cell of the body, a run of a body passing the check whose reads are defined and the
run of the body with the reads of `x` substituted from the memory with `x` erased agree on the
outcome, the events and the memory with `x` erased. -/
theorem Body.sim_rmS (hM : M.readsAt V (is.map .idx) = true) (hxV : x ∉ V) (hn : is.Nodup)
    (ι : IdxEnv) (atIs : Bool) (hcur : atIs = true → ι.map Prod.fst = is) :
    ∀ (b : Body S (ImpSig.empty S)) (pend : Bool), b.rrOk x M V is.length atIs pend = true →
    ∀ (ML : Mem S) (e : List (S.EvName × List (Val S))) (post : Out S → HSt S → Prop),
    RrInv x M is (pendAt pend ι) ML → Prog.Safe (memH ρ) CvOp.ReadsDefd post (b.lower ρ ι) (ML, e) →
    Sim ρ (Mem.erase [x]) id (b.lower ρ ι) ((b.rmS x (rrSubst x M is)).lower ρ ι) (ML, e)
      (ML.erase [x], e)
  | .ret ms n, pend, hok, ML, e, post, hinv, hs => by
    simp only [Body.rrOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    have hinv' : RrInv x M is none ML := by simpa [pendAt, hok.1] using hinv
    exact sim_read (Exp.evalList_rrT hM hxV hn (fun _ => hinv') ι ms hok.2 hs.1)
      (sim_pure _ rfl rfl)
  | .yield, _, _, ML, e, _, _, _ => sim_pure _ rfl rfl
  | .abort _, _, _, ML, e, _, _, _ => sim_event (sim_pure _ rfl rfl)
  | .sample y t k, pend, hok, ML, e, post, hinv, hs => by
    simp only [Body.rrOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
    refine sim_sample fun v hv => sim_write ?_
    rw [← Mem.erase_write [x] ι.vals _ ML (by simpa using hok.1)]
    have hs' := (hs.2 (v, (ML, e)) (.rand _ _ v _ hv (.ret _))).2 _ (.ret _)
    split at hok
    · rename_i hyV
      simp only [Bool.and_eq_true] at hok
      exact Body.sim_rmS hM hxV hn ι atIs hcur k true hok.2.2 _ e post
        (rrInv_write_pend hM hn hinv (pendAt_cases pend ι) _) hs'
    · rename_i hyV
      exact Body.sim_rmS hM hxV hn ι atIs hcur k pend hok.2 _ e post
        (rrInv_write_other hM hinv _ _ (by simpa using ⟨hok.1, by simpa using hyV⟩)) hs'
  | .assign y m k, pend, hok, ML, e, post, hinv, hs => by
    simp only [Body.rrOk] at hok
    by_cases hy : y = x
    · have hy' : x = y := hy.symm
      subst hy'
      simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hm, hat⟩, hk⟩ := hok
      have hm' : M = m := hm.symm
      subst hm'
      have hT : Body.rmS x (rrSubst x M is) (.assign x M k) = k.rmS x (rrSubst x M is) := by
        simp [Body.rmS]
      rw [hT]
      refine sim_readL (sim_writeL ?_)
      rw [← Mem.erase_write_of_mem [x] ι.vals
        [(x, (Exp.evalList (ML.env ι) [M]).headD S.dfltVal)] ML (by simp)]
      have hv : (Exp.evalList (ML.env ι) [M]).headD S.dfltVal = M.eval (ML.env ι) := rfl
      rw [hv]
      exact Body.sim_rmS hM hxV hn ι atIs hcur k false hk _ e post
        (rrInv_write_x hM hxV (hcur hat) hinv (pendAt_cases pend ι))
        (by rw [← hv]; exact (hs.2 _ (.ret _)).2 _ (.ret _))
    · have hT : Body.rmS x (rrSubst x M is) (.assign y m k) =
          .assign y (m.subst (rrSubst x M is) .idx) (k.rmS x (rrSubst x M is)) := by
        simp [Body.rmS, hy]
      rw [hT]
      simp only [hy, ↓reduceIte, Bool.and_eq_true] at hok
      have hinvR : (!pend) = true → RrInv x M is none ML := fun h => by
        simpa [pendAt, (by simpa using h : pend = false)] using hinv
      refine sim_read (Exp.eval_rrT hM hxV hn hinvR ι m hok.1 hs.1) (sim_write ?_)
      rw [← Mem.erase_write [x] ι.vals _ ML (by simpa using hy)]
      have hs' := (hs.2 _ (.ret _)).2 _ (.ret _)
      split at hok
      · simp only [Bool.and_eq_true] at hok
        exact Body.sim_rmS hM hxV hn ι atIs hcur k true hok.2.2 _ e post
          (rrInv_write_pend hM hn hinv (pendAt_cases pend ι) _) hs'
      · rename_i hyV
        exact Body.sim_rmS hM hxV hn ι atIs hcur k pend hok.2 _ e post
          (rrInv_write_other hM hinv _ _ (by simpa using ⟨hy, by simpa using hyV⟩)) hs'
  | .letPat p m k₁ k₂, pend, hok, ML, e, post, hinv, hs => by
    simp only [Body.rrOk, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hok
    obtain ⟨⟨⟨⟨⟨hpo, hpv⟩, hpV⟩, hm⟩, hk₁⟩, hk₂⟩ := hok
    have hinvR : (!pend) = true → RrInv x M is none ML := fun h => by
      simpa [pendAt, (by simpa using h : pend = false)] using hinv
    refine sim_read (Exp.eval_rrT hM hxV hn hinvR ι m hm hs.1) ?_
    have hs2 := (hs.2 _ (.ret _)).2 _ (.ret _)
    refine sim_matchPat ?_ ?_
    · refine Pat.matchIn_congr (e := (ML.erase [x]).env ι) (e' := ML.env ι) rfl rfl p _
        fun y hy => Mem.env_congr ι (Mem.erase_arr_of_not_mem [x] ML y ?_)
      simp only [List.mem_singleton]
      rintro rfl
      rw [hpo] at hy
      cases hy
    · dsimp only at hs2 ⊢
      split
      · rename_i bs hbs
        rw [hbs] at hs2
        have hb : ∀ b ∈ bs, b.1 ≠ x ∧ b.1 ∉ V := fun b hb => by
          have hbp : b.1 ∈ p.vars := Pat.matchIn_vars _ p _ bs hbs ▸ List.mem_map_of_mem hb
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rw [h] at hbp
            simp [hbp] at hpv
          · simpa [h] using hpV b.1 hbp
        refine sim_write ?_
        rw [← Mem.erase_write [x] ι.vals bs ML fun b hb' => by simpa using (hb b hb').1]
        exact Body.sim_rmS hM hxV hn ι atIs hcur k₁ pend hk₁ _ e post
          (rrInv_write_other hM hinv _ _ hb) (hs2.2 _ (.ret _))
      · rename_i hbs
        rw [hbs] at hs2
        exact Body.sim_rmS hM hxV hn ι atIs hcur k₂ pend hk₂ _ e post hinv hs2
  | .setCell c m k, pend, hok, ML, e, post, hinv, hs => by
    simp only [Body.rrOk, Bool.and_eq_true] at hok
    have hinvR : (!pend) = true → RrInv x M is none ML := fun h => by
      simpa [pendAt, (by simpa using h : pend = false)] using hinv
    exact sim_read (Exp.eval_rrT hM hxV hn hinvR ι m hok.1 hs.1)
      (sim_setCell (Body.sim_rmS hM hxV hn ι atIs hcur k pend hok.2 _ e post
        (rrInv_of_arr_eq hM hinv rfl) ((hs.2 _ (.ret _)).2 _ (.ret _))))
  | .ite c k₁ k₂, pend, hok, ML, e, post, hinv, hs => by
    simp only [Body.rrOk, Bool.and_eq_true] at hok
    have hinvR : (!pend) = true → RrInv x M is none ML := fun h => by
      simpa [pendAt, (by simpa using h : pend = false)] using hinv
    refine sim_read (Exp.eval_rrT hM hxV hn hinvR ι c hok.1.1 hs.1) ?_
    have hs1 := hs.2 _ (.ret _)
    dsimp only at hs1 ⊢
    split_ifs at hs1 ⊢
    · exact Body.sim_rmS hM hxV hn ι atIs hcur k₁ pend hok.1.2 _ e post hinv hs1
    · exact Body.sim_rmS hM hxV hn ι atIs hcur k₂ pend hok.2 _ e post hinv hs1
  | .find bs k, pend, hok, ML, e, post, hinv, hs => by
    simp only [Body.rrOk, Bool.and_eq_true] at hok
    have hq := Branches.rrOk_query x M V is.length atIs pend bs hok.1
    refine sim_find ?_ fun r hr => ?_
    · change (Branches.rmS x (rrSubst x M is) bs).query.dist ρ (ML.erase [x]) ι =
        bs.query.dist ρ ML ι
      rw [Branches.query_rmS]
      exact FindQ.dist_congr (Mem.erase_agree [x] ML) ρ bs.query ι fun br hbr y hy => by
        simpa using (hq br hbr).1 y hy
    · have hs1 := hs.2 (r, (ML, e)) (.rand _ _ r _ hr (.ret _))
      cases r with
      | none => exact Body.sim_rmS hM hxV hn ι atIs hcur k pend hok.2 _ e post hinv hs1
      | some jv =>
        dsimp only at hs1 ⊢
        have hv : (Branches.rmS x (rrSubst x M is) bs).vars jv.1 = bs.vars jv.1 := by
          unfold Branches.vars
          rw [Branches.query_rmS]
        rw [hv]
        have hb : ∀ b ∈ findBind (S := S) (bs.vars jv.1) jv.2, b.1 ≠ x ∧ b.1 ∉ V :=
          fun b hb => by
            obtain ⟨u, hu, hbu⟩ := mem_findBind hb
            rw [hbu]
            exact Branches.rrOk_vars x M V is.length atIs pend bs hok.1 _ u hu
        refine sim_write ?_
        rw [← Mem.erase_write [x] ι.vals _ ML fun b hb' => by simpa using (hb b hb').1]
        exact Branches.sim_rmS hM hxV hn ι atIs hcur bs jv.1 pend hok.1 _ e post
          (rrInv_write_other hM hinv _ _ hb) (hs1.2 _ (.ret _))
  | .event ev ms k, pend, hok, ML, e, post, hinv, hs => by
    simp only [Body.rrOk, Bool.and_eq_true] at hok
    have hinvR : (!pend) = true → RrInv x M is none ML := fun h => by
      simpa [pendAt, (by simpa using h : pend = false)] using hinv
    exact sim_read (Exp.evalList_rrT hM hxV hn hinvR ι ms hok.1 hs.1)
      (sim_event (Body.sim_rmS hM hxV hn ι atIs hcur k pend hok.2 _ _ post hinv
        ((hs.2 _ (.ret _)).2 _ (.ret _))))
  | .insert t ms k, pend, hok, ML, e, post, hinv, hs => by
    simp only [Body.rrOk, Bool.and_eq_true] at hok
    have hinvR : (!pend) = true → RrInv x M is none ML := fun h => by
      simpa [pendAt, (by simpa using h : pend = false)] using hinv
    exact sim_read (Exp.evalList_rrT hM hxV hn hinvR ι ms hok.1 hs.1)
      (sim_insert (Body.sim_rmS hM hxV hn ι atIs hcur k pend hok.2 _ _ post
        (rrInv_of_arr_eq hM hinv rfl) ((hs.2 _ (.ret _)).2 _ (.ret _))))
  | .get t ps c k₁ k₂, pend, hok, ML, e, post, hinv, hs => by
    simp only [Body.rrOk, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hok
    obtain ⟨⟨⟨⟨⟨hpo, hpv⟩, hpV⟩, hco⟩, hk₁⟩, hk₂⟩ := hok
    refine sim_get ?_ fun r hr => ?_
    · refine getDist_congr (Mem.erase_agree [x] ML) ι t ps c fun y hy => ?_
      simp only [List.mem_singleton]
      rintro rfl
      simp only [hco, Bool.or_false, List.any_eq_true] at hy
      obtain ⟨p, hp, hpy⟩ := hy
      exact hpo p hp hpy
    · have hs1 := hs.2 (r, (ML, e)) (.rand _ _ r _ hr (.ret _))
      cases r with
      | none => exact Body.sim_rmS hM hxV hn ι atIs hcur k₂ pend hk₂ _ e post hinv hs1
      | some bs =>
        dsimp only at hs1 ⊢
        obtain ⟨ent, -, hm, -⟩ := getDist_mem_support _ _ _ _ _ _ hr
        have hvs := Pat.matchList_vars _ ps ent bs hm
        have hb : ∀ b ∈ bs, b.1 ≠ x ∧ b.1 ∉ V := fun b hb => by
          have hbp : b.1 ∈ Pat.varsList ps := hvs ▸ List.mem_map_of_mem hb
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rw [h] at hbp
            simp [hbp] at hpv
          · simpa [h] using hpV b.1 hbp
        refine sim_write ?_
        rw [← Mem.erase_write [x] ι.vals bs ML fun b hb' => by simpa using (hb b hb').1]
        exact Body.sim_rmS hM hxV hn ι atIs hcur k₁ pend hk₁ _ e post
          (rrInv_write_other hM hinv _ _ hb) (hs1.2 _ (.ret _))
  | .call _ q _ _, _, _, _, _, _, _, _ => by cases q
  | .hybrid i n b₁ b₀, pend, hok, ML, e, post, hinv, hs => by
    simp only [Body.rrOk, Bool.and_eq_true] at hok
    change Sim ρ _ _ (if ι.get i < ρ n then _ else _) (if ι.get i < ρ n then _ else _) _ _
    have hs' : Prog.Safe (memH ρ) CvOp.ReadsDefd post
        (if ι.get i < ρ n then b₁.lower ρ ι else b₀.lower ρ ι) (ML, e) := hs
    split_ifs at hs' ⊢
    · exact Body.sim_rmS hM hxV hn ι atIs hcur b₁ pend hok.1 _ e post hinv hs'
    · exact Body.sim_rmS hM hxV hn ι atIs hcur b₀ pend hok.2 _ e post hinv hs'

/-- **Simulation of `removeAssignRepl` in the branches of a `find`.** -/
theorem Branches.sim_rmS (hM : M.readsAt V (is.map .idx) = true) (hxV : x ∉ V) (hn : is.Nodup)
    (ι : IdxEnv) (atIs : Bool) (hcur : atIs = true → ι.map Prod.fst = is) :
    ∀ (bs : Branches S (ImpSig.empty S)) (j : ℕ) (pend : Bool),
    Branches.rrOk x M V is.length atIs pend bs = true →
    ∀ (ML : Mem S) (e : List (S.EvName × List (Val S))) (post : Out S → HSt S → Prop),
    RrInv x M is (pendAt pend ι) ML →
    Prog.Safe (memH ρ) CvOp.ReadsDefd post (Branches.lowerAt ρ ι bs j) (ML, e) →
    Sim ρ (Mem.erase [x]) id (Branches.lowerAt ρ ι bs j)
      (Branches.lowerAt ρ ι (Branches.rmS x (rrSubst x M is) bs) j) (ML, e) (ML.erase [x], e)
  | .nil, _, _, _, ML, e, _, _, _ => sim_pure _ rfl rfl
  | .cons _ _ _ k _, 0, pend, hok, ML, e, post, hinv, hs => by
    simp only [Branches.rrOk, Bool.and_eq_true] at hok
    exact Body.sim_rmS hM hxV hn ι atIs hcur k pend hok.1.2 ML e post hinv hs
  | .cons _ _ _ _ rest, j + 1, pend, hok, ML, e, post, hinv, hs => by
    simp only [Branches.rrOk, Bool.and_eq_true] at hok
    exact Branches.sim_rmS hM hxV hn ι atIs hcur rest j pend hok.2 ML e post hinv hs

end

end SimRr

/-! ## The invariant over runs -/

section KeepRr

variable (ρ : ParamVal) {x : Var} {M : Exp S} {V : List Var} {is : List RepIdx}

/-- An effect that writes no array keeps the invariant. -/
theorem rrInv_step_nowrite (hM : M.readsAt V (is.map .idx) = true) {w₀ : Option (List ℕ)}
    {op : CvOp S (ImpSig.empty S)} {s : HSt S} {r : op.Res × HSt S}
    (hop : ∀ ĩ bs, op ≠ .write ĩ bs) (hr : (memH ρ op s).Returns r) (h : RrInv x M is w₀ s.1) :
    RrInv x M is w₀ r.2.1 :=
  rrInv_of_arr_eq hM h (memH_arr_eq_of_unit ρ hop hr)

/-- The state after a write. -/
theorem rrInv_step_write {ĩ : List ℕ} {bs : List (Var × Val S)} {s : HSt S} {r : Unit × HSt S}
    (hr : (memH (Imp := ImpSig.empty S) ρ (.write ĩ bs) s).Returns r) {P : Mem S → Prop}
    (h : P (s.1.write ĩ bs)) : P r.2.1 := by
  rw [memH_write_eq ρ hr]
  exact h

mutual

/-- **The runs of a body passing the check keep the invariant**: from the invariant with the
pending cell of the body, every outcome satisfies the invariant with no pending cell. -/
theorem Body.lower_rrInv (hM : M.readsAt V (is.map .idx) = true) (hxV : x ∉ V) (hn : is.Nodup)
    (ι : IdxEnv) (atIs : Bool) (hcur : atIs = true → ι.map Prod.fst = is) :
    ∀ (b : Body S (ImpSig.empty S)) (pend : Bool), b.rrOk x M V is.length atIs pend = true →
    ∀ s : HSt S, RrInv x M is (pendAt pend ι) s.1 →
    Prog.Safe (memH ρ) (fun _ _ => True) (fun _ s' => RrInv x M is none s'.1) (b.lower ρ ι) s
  | .ret _ _, pend, hok, s, hinv => by
    simp only [Body.rrOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
    refine ⟨trivial, fun r hr => ?_⟩
    rw [(OracleAdv.returns_ret_iff _ _).1 hr]
    exact (by simpa [pendAt, hok.1] using hinv : RrInv x M is none s.1)
  | .yield, pend, hok, s, hinv => by
    simp only [Body.rrOk, Bool.not_eq_true'] at hok
    exact (by simpa [pendAt, hok] using hinv : RrInv x M is none s.1)
  | .abort _, pend, hok, s, hinv => by
    simp only [Body.rrOk, Bool.not_eq_true'] at hok
    refine ⟨trivial, fun r hr => ?_⟩
    exact rrInv_step_nowrite ρ hM (fun _ _ h => by cases h) hr (by simpa [pendAt, hok] using hinv)
  | .sample y t k, pend, hok, s, hinv => by
    simp only [Body.rrOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
    refine ⟨trivial, fun r hr => ⟨trivial, fun r' hr' => ?_⟩⟩
    have hr0 := memH_sample_eq ρ hr
    split at hok
    · simp only [Bool.and_eq_true] at hok
      exact Body.lower_rrInv hM hxV hn ι atIs hcur k true hok.2.2 _
        (rrInv_step_write ρ hr' (rrInv_write_pend hM hn (hr0 ▸ hinv) (pendAt_cases pend ι) _))
    · rename_i hyV
      exact Body.lower_rrInv hM hxV hn ι atIs hcur k pend hok.2 _
        (rrInv_step_write ρ hr' (rrInv_write_other hM (hr0 ▸ hinv) _ _
          (by simpa using ⟨hok.1, by simpa using hyV⟩)))
  | .assign y m k, pend, hok, s, hinv => by
    simp only [Body.rrOk] at hok
    refine ⟨trivial, fun r hr => ?_⟩
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
    refine ⟨trivial, fun r' hr' => ?_⟩
    by_cases hy : y = x
    · have hy' : x = y := hy.symm
      subst hy'
      simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hm, hat⟩, hk⟩ := hok
      have hm' : M = m := hm.symm
      subst hm'
      exact Body.lower_rrInv hM hxV hn ι atIs hcur k false hk _
        (rrInv_step_write ρ hr' (rrInv_write_x hM hxV (hcur hat) hinv (pendAt_cases pend ι)))
    · simp only [hy, ↓reduceIte, Bool.and_eq_true] at hok
      split at hok
      · simp only [Bool.and_eq_true] at hok
        exact Body.lower_rrInv hM hxV hn ι atIs hcur k true hok.2.2 _
          (rrInv_step_write ρ hr' (rrInv_write_pend hM hn hinv (pendAt_cases pend ι) _))
      · rename_i hyV
        exact Body.lower_rrInv hM hxV hn ι atIs hcur k pend hok.2 _
          (rrInv_step_write ρ hr' (rrInv_write_other hM hinv _ _
            (by simpa using ⟨hy, by simpa using hyV⟩)))
  | .letPat p m k₁ k₂, pend, hok, s, hinv => by
    simp only [Body.rrOk, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hok
    obtain ⟨⟨⟨⟨⟨_, hpv⟩, hpV⟩, _⟩, hk₁⟩, hk₂⟩ := hok
    refine ⟨trivial, fun r hr => ?_⟩
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
    refine ⟨trivial, fun r' hr' => ?_⟩
    have hr'' := (OracleAdv.returns_ret_iff _ _).1 hr'
    rcases r' with ⟨_ | bs, s'⟩
    · obtain ⟨-, rfl⟩ := Prod.mk.inj hr''
      exact Body.lower_rrInv hM hxV hn ι atIs hcur k₂ pend hk₂ _ hinv
    · obtain ⟨hbs, rfl⟩ := Prod.mk.inj hr''
      refine ⟨trivial, fun r₂ hr₂ => ?_⟩
      have hb : ∀ b ∈ bs, b.1 ≠ x ∧ b.1 ∉ V := fun b hb => by
        have hbp : b.1 ∈ p.vars := Pat.matchIn_vars _ p _ bs hbs.symm ▸ List.mem_map_of_mem hb
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [h] at hbp
          simp [hbp] at hpv
        · simpa [h] using hpV b.1 hbp
      exact Body.lower_rrInv hM hxV hn ι atIs hcur k₁ pend hk₁ _
        (rrInv_step_write ρ hr₂ (rrInv_write_other hM hinv _ _ hb))
  | .setCell _ _ k, pend, hok, s, hinv => by
    simp only [Body.rrOk, Bool.and_eq_true] at hok
    refine ⟨trivial, fun r hr => ?_⟩
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
    exact ⟨trivial, fun r' hr' => Body.lower_rrInv hM hxV hn ι atIs hcur k pend hok.2 _
      (rrInv_step_nowrite ρ hM (fun _ _ h => by cases h) hr' hinv)⟩
  | .ite _ k₁ k₂, pend, hok, s, hinv => by
    simp only [Body.rrOk, Bool.and_eq_true] at hok
    refine ⟨trivial, fun r hr => ?_⟩
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
    dsimp only
    split
    · exact Body.lower_rrInv hM hxV hn ι atIs hcur k₁ pend hok.1.2 _ hinv
    · exact Body.lower_rrInv hM hxV hn ι atIs hcur k₂ pend hok.2 _ hinv
  | .find bs k, pend, hok, s, hinv => by
    simp only [Body.rrOk, Bool.and_eq_true] at hok
    refine ⟨trivial, fun r hr => ?_⟩
    have hinv' := rrInv_step_nowrite ρ hM (fun _ _ h => by cases h) hr hinv
    rcases r with ⟨_ | jv, s'⟩
    · exact Body.lower_rrInv hM hxV hn ι atIs hcur k pend hok.2 _ hinv'
    · refine ⟨trivial, fun r' hr' => ?_⟩
      have hb : ∀ b ∈ findBind (S := S) (bs.vars jv.1) jv.2, b.1 ≠ x ∧ b.1 ∉ V :=
        fun b hb => by
          obtain ⟨u, hu, hbu⟩ := mem_findBind hb
          rw [hbu]
          exact Branches.rrOk_vars x M V is.length atIs pend bs hok.1 _ u hu
      exact Branches.lower_rrInv hM hxV hn ι atIs hcur bs jv.1 pend hok.1 _
        (rrInv_step_write ρ hr' (rrInv_write_other hM hinv' _ _ hb))
  | .event _ _ k, pend, hok, s, hinv => by
    simp only [Body.rrOk, Bool.and_eq_true] at hok
    refine ⟨trivial, fun r hr => ?_⟩
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
    exact ⟨trivial, fun r' hr' => Body.lower_rrInv hM hxV hn ι atIs hcur k pend hok.2 _
      (rrInv_step_nowrite ρ hM (fun _ _ h => by cases h) hr' hinv)⟩
  | .insert _ _ k, pend, hok, s, hinv => by
    simp only [Body.rrOk, Bool.and_eq_true] at hok
    refine ⟨trivial, fun r hr => ?_⟩
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
    exact ⟨trivial, fun r' hr' => Body.lower_rrInv hM hxV hn ι atIs hcur k pend hok.2 _
      (rrInv_step_nowrite ρ hM (fun _ _ h => by cases h) hr' hinv)⟩
  | .get t ps c k₁ k₂, pend, hok, s, hinv => by
    simp only [Body.rrOk, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hok
    obtain ⟨⟨⟨⟨⟨_, hpv⟩, hpV⟩, _⟩, hk₁⟩, hk₂⟩ := hok
    refine ⟨trivial, fun r hr => ?_⟩
    have hinv' := rrInv_step_nowrite ρ hM (fun _ _ h => by cases h) hr hinv
    have hr2 := hr
    simp only [memH, OracleAdv.returns_rand_iff, OracleAdv.returns_ret_iff] at hr2
    obtain ⟨o, ho, rfl⟩ := hr2
    rcases o with _ | bs
    · exact Body.lower_rrInv hM hxV hn ι atIs hcur k₂ pend hk₂ _ hinv'
    · refine ⟨trivial, fun r' hr' => ?_⟩
      obtain ⟨ent, -, hm, -⟩ := getDist_mem_support _ _ _ _ _ _ ho
      have hb : ∀ b ∈ bs, b.1 ≠ x ∧ b.1 ∉ V := fun b hb => by
        have hbp : b.1 ∈ Pat.varsList ps :=
          Pat.matchList_vars _ ps ent bs hm ▸ List.mem_map_of_mem hb
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [h] at hbp
          simp [hbp] at hpv
        · simpa [h] using hpV b.1 hbp
      exact Body.lower_rrInv hM hxV hn ι atIs hcur k₁ pend hk₁ _
        (rrInv_step_write ρ hr' (rrInv_write_other hM hinv' _ _ hb))
  | .call _ q _ _, _, _, _, _ => by cases q
  | .hybrid i n b₁ b₀, pend, hok, s, hinv => by
    simp only [Body.rrOk, Bool.and_eq_true] at hok
    simp only [Body.lower]
    split
    · exact Body.lower_rrInv hM hxV hn ι atIs hcur b₁ pend hok.1 _ hinv
    · exact Body.lower_rrInv hM hxV hn ι atIs hcur b₀ pend hok.2 _ hinv

/-- The runs of a branch of a `find` passing the check keep the invariant. -/
theorem Branches.lower_rrInv (hM : M.readsAt V (is.map .idx) = true) (hxV : x ∉ V)
    (hn : is.Nodup) (ι : IdxEnv) (atIs : Bool) (hcur : atIs = true → ι.map Prod.fst = is) :
    ∀ (bs : Branches S (ImpSig.empty S)) (j : ℕ) (pend : Bool),
    Branches.rrOk x M V is.length atIs pend bs = true → ∀ s : HSt S,
    RrInv x M is (pendAt pend ι) s.1 →
    Prog.Safe (memH ρ) (fun _ _ => True) (fun _ s' => RrInv x M is none s'.1)
      (Branches.lowerAt ρ ι bs j) s
  | .nil, _, pend, hok, s, hinv => by
    simp only [Branches.rrOk, Bool.not_eq_true'] at hok
    change RrInv x M is none s.1
    simpa [pendAt, hok] using hinv
  | .cons _ _ _ k _, 0, pend, hok, s, hinv => by
    simp only [Branches.rrOk, Bool.and_eq_true] at hok
    exact Body.lower_rrInv hM hxV hn ι atIs hcur k pend hok.1.2 s hinv
  | .cons _ _ _ _ rest, j + 1, pend, hok, s, hinv => by
    simp only [Branches.rrOk, Bool.and_eq_true] at hok
    exact Branches.lower_rrInv hM hxV hn ι atIs hcur rest j pend hok.2 s hinv

end

end KeepRr

/-! ## The pass -/

mutual

/-- The index terms of the first array read of a term. -/
def Exp.firstIx : Exp S → Option (List (Exp S))
  | .var _ ix => some ix
  | .idx _ => none
  | .cell _ => none
  | .isDef _ _ => none
  | .app _ args => Exp.firstIxList args

/-- The index terms of the first array read of a list of terms. -/
def Exp.firstIxList : List (Exp S) → Option (List (Exp S))
  | [] => none
  | m :: ms => m.firstIx.or (Exp.firstIxList ms)

end

mutual

/-- The variables a term reads in arrays, outside index terms. -/
def Exp.arrVars : Exp S → List Var
  | .var y _ => [y]
  | .idx _ => []
  | .cell _ => []
  | .isDef _ _ => []
  | .app _ args => Exp.arrVarsList args

/-- `Exp.arrVars` of a list of terms. -/
def Exp.arrVarsList : List (Exp S) → List Var
  | [] => []
  | m :: ms => m.arrVars ++ Exp.arrVarsList ms

end

/-- The replication indices of a list of index terms that are all replication indices. -/
def idxVars? (ix : List (Exp S)) : Option (List RepIdx) :=
  ix.mapM fun
    | .idx i => some i
    | _ => none

/-- **CryptoVerif's `remove_assign` of a term reading draws of the replication.** The term `M` of
the first definition `x <- M` reads the variables `V` it reads in arrays, each at the replication
indices `is` of its first read; every read `x[ix]` becomes `M` with `ix` for `is`, and the
definitions of `x` are removed. The side conditions: `is` distinct, `x` neither in `V` nor drawn
at the first activation, no draw of the first activation in `V`, no argument `x` or in `V`, no
`x` in a guard, and the check `Pkg.rrOk`; `none` otherwise. -/
def removeAssignRepl (x : Var) (P : Pkg S Imp I) : Option (Pkg S Imp I) :=
  match P.assignOf x with
  | none => none
  | some M =>
    match M.firstIx.bind idxVars? with
    | none => none
    | some is =>
      if M.readsAt M.arrVars (is.map .idx) && decide is.Nodup && !M.arrVars.contains x &&
          !(P.init.map Prod.fst).contains x && (P.init.all fun y => !M.arrVars.contains y.1) &&
          P.allDecl (rrDeclOk x M.arrVars) && P.rrOk x M M.arrVars is then
        some (P.mapBody (Body.rmS x (rrSubst x M is)))
      else none

section RemoveAssignReplSound

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- The draws of the first activation of variables other than `x` and those of `V` keep the
invariant. -/
theorem initFold_rrInv {x : Var} {M : Exp S} {V : List Var} {is : List RepIdx}
    (hM : M.readsAt V (is.map .idx) = true) :
    ∀ (l : List (Var × S.Ty)) (s : HSt S), (∀ xt ∈ l, xt.1 ≠ x ∧ xt.1 ∉ V) →
      RrInv x M is none s.1 →
      Prog.Safe (memH ρ) (fun _ _ => True) (fun _ s' => RrInv x M is none s'.1)
        (initFold l (.pure ()) : Prog S (ImpSig.empty S) Unit) s
  | [], _, _, h => h
  | xt :: l, s, hl, h => by
    refine ⟨trivial, fun r hr => ⟨trivial, fun r' hr' => ?_⟩⟩
    have hr0 := memH_sample_eq ρ hr
    refine initFold_rrInv hM l _ (fun xt' h' => hl xt' (by simp [h'])) ?_
    exact rrInv_step_write ρ hr'
      (rrInv_write_other hM (hr0 ▸ h) _ _ (by simpa using hl xt (by simp)))

/-- **Soundness of `removeAssignRepl`.** A well-formed game whose facts over array reads are kept
along its system (`Pkg.DenArrKept`) and the game `removeAssignRepl x` returns are
indistinguishable with bound `0`. -/
theorem removeAssignRepl_sound {G G' : Game S I} (x : Var) (hG : G.WF) (henc : enc.ArgsSized G)
    (hA : G.DenArrKept ρ enc) (h : removeAssignRepl x G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  unfold removeAssignRepl at h
  split at h
  · cases h
  rename_i M _
  split at h
  · cases h
  rename_i is _
  split_ifs at h with hc
  cases h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hM, hn⟩, hxV⟩, hxi⟩, hiV⟩, hall⟩, hok⟩ := hc
  set V := M.arrVars
  have hxV' : x ∉ V := by simpa [V] using hxV
  have hxi' : ∀ y ∈ G.init.map Prod.fst, y ≠ x := by
    intro y hy he
    subst he
    simp_all
  have hiV' : ∀ xt ∈ G.init, xt.1 ≠ x ∧ xt.1 ∉ V := fun xt hxt =>
    ⟨hxi' _ (List.mem_map_of_mem hxt), by simpa [V] using hiV xt hxt⟩
  have hImp := ImpSig.wellSized_empty (S := S)
  -- the arguments of an instance are neither `x` nor variables of `V`
  have hdecl : ∀ (st : DenSt S) o ĩ ι (xs : List (Var × S.Ty)) b,
      G.inst? ρ st.avail o ĩ = some (ι, xs, b) → ∀ y ∈ xs.map Prod.fst, y ≠ x ∧ y ∉ V := by
    intro st o ĩ ι xs b hi y hy
    obtain ⟨g, hg⟩ := Pkg.allDecl_inst? ρ _ G hall hi
    simp only [rrDeclOk, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq] at hg
    obtain ⟨yt, hyt, rfl⟩ := List.mem_map.1 hy
    exact ⟨hg.1.1 yt hyt, by simpa using hg.1.2 yt hyt⟩
  refine Pkg.realizes_mapBody_arrKept ρ enc G hA (Body.rmS x (rrSubst x M is)) (Mem.erase [x])
    (fun st => G.DenInv st ∧ RrInv x M is none st.mem)
    ⟨G.denInv_initSt, fun w v h => (by cases h)⟩ (G.initMem_erase [x]) ?_ ?_ ?_
  · intro st _ o ĩ
    refine G.guardOk_erase ρ [x] (fun av o ĩ ι g hgd c hc y hy => ?_) _ _ o ĩ
    obtain ⟨xs, b, hg⟩ := Pkg.allDecl_guard? ρ _ G hall hgd
    simp only [rrDeclOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hg
    simp only [List.mem_singleton] at hy
    exact hy ▸ hg.2 c hc
  · intro st o i a r hst _ hr
    refine ⟨Pkg.den_body_inv ρ hG hImp henc hst.1 o i a r hr, ?_⟩
    simp only [Pkg.den] at hr
    split at hr
    · obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
      exact hst.2
    · rename_i ι xs b hi
      obtain ⟨⟨out, s'⟩, hx1, hr'⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
      obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
      obtain ⟨-, hnd, -⟩ := Pkg.inst?_entry ρ hG hst.1 hi
      have hb := Pkg.rrOk_inst? ρ hok hst.1 hi
      show RrInv x M is none s'.1
      refine Prog.returns_of_safe (P := fun _ _ => True)
        (post := fun (_ : Out S) (s'' : HSt S) => RrInv x M is none s''.1) _ _ ?_ hx1
      unfold Pkg.callProg
      refine Prog.Safe.bind _ _ _ (mid := fun _ s => RrInv x M is none s.1) ?_ fun _ s hs =>
        ⟨trivial, fun r hr => ?_⟩
      · cases st.started
        · exact initFold_rrInv ρ hM G.init _ hiV' hst.2
        · exact hst.2
      · refine Body.lower_rrInv ρ hM hxV' hn ι _ (fun h => by simpa using h) b false hb _ ?_
        exact rrInv_step_write ρ hr (rrInv_write_other hM hs _ _ fun bv hbv =>
          hdecl st o _ ι xs b hi _ (List.of_mem_zip hbv).1)
  · intro st o i a ι xs b hst hA' hi
    have hs := Pkg.den_readsDefd ρ hG hImp henc hst.1 hA' a hi
    have hb := Pkg.rrOk_inst? ρ hok hst.1 hi
    have hbs : ∀ bv ∈ (xs.map Prod.fst).zip (enc.arg o a), bv.1 ≠ x ∧ bv.1 ∉ V :=
      fun bv hbv => hdecl st o _ ι xs b hi _ (List.of_mem_zip hbv).1
    have hcall : ∀ (ML : Mem S) (e : List (S.EvName × List (Val S))) (post : Out S → HSt S → Prop),
        RrInv x M is none ML →
        Prog.Safe (memH ρ) CvOp.ReadsDefd post
          (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg o a)))
            fun _ => b.lower ρ ι) (ML, e) →
        Sim ρ (Mem.erase [x]) id
          (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg o a)))
            fun _ => b.lower ρ ι)
          (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg o a)))
            fun _ => (b.rmS x (rrSubst x M is)).lower ρ ι) (ML, e) (ML.erase [x], e) := by
      intro ML e post hinv hs'
      refine sim_write ?_
      rw [← Mem.erase_write [x] ι.vals _ ML fun bv hbv => by simpa using (hbs bv hbv).1]
      exact Body.sim_rmS ρ hM hxV' hn ι _ (fun h => by simpa using h) b false hb _ e post
        (rrInv_write_other hM hinv _ _ hbs) (hs'.2 _ (.ret _))
    unfold Pkg.callProg at hs ⊢
    cases hstarted : st.started
    · simp only [hstarted, Bool.false_eq_true, ↓reduceIte] at hs ⊢
      unfold Pkg.initProg at hs ⊢
      exact sim_initFold (G.init.map Prod.fst) CvOp.ReadsDefd
        (Rel := fun ML MR => MR = ML.erase [x] ∧ RrInv x M is none ML)
        (fun ML MR y v hy hr => ⟨by
          rw [hr.1, Mem.erase_write [x] [] _ ML (by
            simp only [List.mem_singleton, forall_eq]
            exact hxi' y hy)], by
          obtain ⟨yt, hyt, rfl⟩ := List.mem_map.1 hy
          exact rrInv_write_other hM hr.2 _ _ (by simpa using hiV' yt hyt)⟩)
        (fun ML MR e hr hs' => by
          rw [hr.1]
          exact hcall ML e _ hr.2 hs')
        G.init st.mem (st.mem.erase [x]) [] (fun xt hxt => List.mem_map_of_mem hxt)
        ⟨rfl, hst.2⟩ hs
    · simp only [hstarted, ↓reduceIte] at hs ⊢
      exact hcall st.mem [] _ hst.2 hs

end RemoveAssignReplSound

end CatCrypt.GameLang
