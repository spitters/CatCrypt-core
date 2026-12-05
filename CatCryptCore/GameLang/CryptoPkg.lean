/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Crypto
public import CatCryptCore.GameLang.Numbered
public import CatCryptCore.GameLang.Bridge
public import CatCryptCore.GameLang.Pass.LocB

/-!
# Equivalences between side packages

A side of an equivalence is a game in a checked fragment, `Pkg.SideB`: no sites, every
declaration is `repl j n (decl o xs b)` with one replication level (the call index) and no guard,
every body ends in `return` and has no `event`, `abort`, `yield`, `find`, `hybrid` or `call`, the
variables of the bodies are call-local (`Pkg.locB`) and distinct from the draws of the first
activation, and the initial values of the cells read no variable. State shared between calls is
in cells and tables.

A side of `Crypto.lean` is a side package (`Side.toPkg`): its keys are the draws of the first
activation, and each operation is a replicated declaration returning the returned terms of the
side, with the argument variables read at the call index. Under the side conditions
`Side.toPkgOk` the package is in the fragment (`Side.sideB_toPkg`) and its replication accepts
every adversary within the grade as the keyed game of the side (`Side.accept_toPkg`). The
equivalences between side packages and the `crypto` step are in `CryptoEquiv.lean`.

## Main results

* `OracleAdv.isSlotBound_cap` — the cut at a budget is within the budget.
* `OracleAdv.run_map_state_budget` — a state map that commutes with the calls within a budget
  commutes with every run of an adversary within the budget.
* `Body.sideB`, `OSet.sideB`, `OSet.temps`, `Pkg.SideB` — the fragment of side packages.
* `Side.toPkg`, `Side.toPkgOk`, `Side.sideB_toPkg`, `Side.accept_toPkg` — a side as a package.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.OracleAdv

open CatCrypt.Core CatCrypt.Prob

variable {Q A σ α : Type}

/-- **The cut is within its budget.** -/
theorem isSlotBound_cap [DecidableEq σ] (slot : Q → σ) (d : A) (B : OracleAdv Q A α) :
    ∀ q : σ → ℕ, (B.cap q slot d).IsSlotBound slot q := by
  induction B with
  | ret a => intro q s; trivial
  | rand p k ih => intro q s b; exact ih b q s
  | query x k ih =>
    intro q s
    by_cases h : 0 < q (slot x)
    · simp only [cap, h, ↓reduceIte]
      refine ⟨by grind, fun a => ?_⟩
      have h2 := ih a (Function.update q (slot x) (q (slot x) - 1)) s
      by_cases hs : slot x = s
      · subst hs
        simpa using h2
      · simpa [hs, Function.update_of_ne (Ne.symm hs)] using h2
    · simp only [cap, h, ↓reduceIte]
      exact ih d q s

/-- **State maps within a budget.** A state map `f` that commutes with one call of the oracle
from the states of the invariant `Inv r` at a budget `r` with room for the slot of the call, and
whose calls move the invariant to the budget less that call, commutes with every run of an
adversary within the budget. -/
theorem run_map_state_budget {D R σ' Sl : Type} [DecidableEq Sl] (slot : D → Sl)
    (O : σ → D → PMF (R × σ)) (O' : σ' → D → PMF (R × σ')) (f : σ → σ')
    (Inv : (Sl → ℕ) → σ → Prop)
    (hstep : ∀ r s d, Inv r s → 0 < r (slot d) → (O s d).map (Prod.map id f) = O' (f s) d)
    (hpres : ∀ r s d, Inv r s → 0 < r (slot d) → ∀ z ∈ (O s d).support,
      Inv (Function.update r (slot d) (r (slot d) - 1)) z.2)
    (B : OracleAdv D R α) : ∀ (r : Sl → ℕ) (s : σ), B.IsSlotBound slot r → Inv r s →
      (run O B s).map (Prod.map id f) = run O' B (f s) := by
  induction B with
  | ret a => intro r s _ _; simp [PMF.pure_map]
  | rand p k ih =>
    intro r s hB hs
    simp only [run_rand, PMF.map_bind]
    exact congrArg _ (funext fun b => ih b r s (fun t => hB t b) hs)
  | query d k ih =>
    intro r s hB hs
    have hpos : 0 < r (slot d) := by
      have h1 := (hB (slot d)).1
      simp only [↓reduceIte] at h1
      omega
    have hk : ∀ a, (k a).IsSlotBound slot (Function.update r (slot d) (r (slot d) - 1)) := by
      intro a t
      have h2 := (hB t).2 a
      by_cases ht : slot d = t
      · subst ht
        simpa using h2
      · simpa [ht, Function.update_of_ne (Ne.symm ht)] using h2
    rw [run_query, PMF.map_bind,
      PMF.bind_congr_support _ _ _ (fun z hz => ih z.1 _ z.2 (hk z.1) (hpres r s d hs hpos z hz)),
      run_query, ← hstep r s d hs hpos, PMF.bind_map]
    rfl

end CatCrypt.Crypto.OracleAdv

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig}

/-! ## The fragment of side packages -/

section SideB

variable {Imp : ImpSig S} {I : CvIface}

/-- Whether a body is in the fragment of side bodies: it ends in `return` on every path, and has
draws, assignments, pattern matches, cell writes, conditionals, table insertions and lookups
only. -/
def Body.sideB : Body S Imp → Bool
  | .ret _ _ => true
  | .sample _ _ k | .assign _ _ k | .setCell _ _ k | .insert _ _ k => k.sideB
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ => k₁.sideB && k₂.sideB
  | .yield | .abort _ | .find .. | .event .. | .call .. | .hybrid .. => false

/-- Whether an oracle set is in the fragment of side oracle sets: a parallel composition of
declarations under one replication each, without guards, whose bodies are side bodies. -/
def OSet.sideB : OSet S Imp I → Bool
  | .nil => true
  | .par Q₁ Q₂ => Q₁.sideB && Q₂.sideB
  | .repl _ _ (.decl _ _ b g) => g.isEmpty && b.sideB
  | _ => false

/-- The temporaries of an oracle set: the argument variables and the variables defined by the
bodies of its declarations. -/
def OSet.temps : OSet S Imp I → List Var
  | .nil => []
  | .par Q₁ Q₂ => Q₁.temps ++ Q₂.temps
  | .repl _ _ Q => Q.temps
  | .decl _ xs b _ => xs.map Prod.fst ++ b.defs

/-- **The fragment of side packages.** A game is a side package when it has no sites, its
oracle set is a side oracle set, its temporaries are call-local (`Pkg.locB`) and distinct from
the draws of the first activation, and the initial values of its cells read no variable. -/
def Pkg.SideB (G : Game S I) : Bool :=
  G.sites.isEmpty && G.oracles.sideB && G.locB G.oracles.temps &&
    G.oracles.temps.all (fun x => !(G.init.map Prod.fst).contains x) &&
    G.cells.all fun c => c.2.2.simpleIn []

end SideB

/-! ## Sides as side packages -/

/-- Writes at the indices `ĩ` leave the arrays at other indices. -/
theorem Mem.write_arr_of_ne (x : Var) (ĩ w : List ℕ) (h : w ≠ ĩ) :
    ∀ (bs : List (Var × Val S)) (m : Mem S), (m.write ĩ bs).arr x w = m.arr x w
  | [], _ => rfl
  | b :: bs, m => by
    rw [Mem.write, Mem.write_arr_of_ne x ĩ w h bs]
    by_cases hx : x = b.1
    · subst hx
      simp [h]
    · simp [hx]

mutual

/-- A term that reads only the variables `vs` at the empty index list evaluates equally at two
environments that read those variables equally there. -/
theorem Exp.eval_simple_congr {vs : List Var} {e e' : ExpEnv S}
    (h : ∀ x ∈ vs, e.read x [] = e'.read x []) :
    ∀ t : Exp S, t.simpleIn vs = true → t.eval e = t.eval e'
  | .var x ix, ht => by
    simp only [Exp.simpleIn, Bool.and_eq_true, List.isEmpty_iff, List.contains_iff_mem] at ht
    obtain ⟨rfl, hx⟩ := ht
    simp only [Exp.eval, Exp.evalList]
    exact h x hx
  | .app f args, ht => by
    rw [Exp.simpleIn] at ht
    rw [Exp.eval, Exp.eval, Exp.evalList_simple_congr h args ht]
  | .idx _, ht | .cell _, ht | .isDef _ _, ht => by simp [Exp.simpleIn] at ht

/-- `Exp.eval_simple_congr` on lists of terms. -/
theorem Exp.evalList_simple_congr {vs : List Var} {e e' : ExpEnv S}
    (h : ∀ x ∈ vs, e.read x [] = e'.read x []) :
    ∀ ts : List (Exp S), Exp.simpleInList vs ts = true → Exp.evalList e ts = Exp.evalList e' ts
  | [], _ => rfl
  | t :: ts, ht => by
    simp only [Exp.simpleInList, Bool.and_eq_true] at ht
    rw [Exp.evalList, Exp.evalList, Exp.eval_simple_congr h t ht.1,
      Exp.evalList_simple_congr h ts ht.2]

end

section ToPkg

variable {Op : Type} [DecidableEq Op]

/-- The returned terms of the operation `o` of a side in its package: the argument variables
read at the call index `0`. -/
def Side.retTerms (s : Side S Op) (o : Op) : List (Exp S) :=
  Exp.substList (argSubst (s.args o) ((s.args o).map fun a => .var a [.idx 0])) .idx (s.res o)

/-- The argument declarations of the operation `o` of a side: its argument variables with the
argument types, the boolean type past them. -/
def Side.argDecl (s : Side S Op) (argTy : Op → List S.Ty) (o : Op) : List (Var × S.Ty) :=
  (s.args o).zip (argTy o ++ List.replicate (s.args o).length S.boolTy)

/-- The oracle set of a side over the operations `ops`: for each operation, a declaration under
the replication `0` bounded by the parameter `nq o`, returning `Side.retTerms`. -/
def Side.oset (s : Side S Op) (argTy : Op → List S.Ty) (nq : Op → ParamId) (q : Op → ℕ) :
    List Op → OSet S (ImpSig.empty S) (slotIface S Op q)
  | [] => .nil
  | o :: os => .par (.repl 0 (nq o) (.decl o (s.argDecl argTy o) (.ret (s.retTerms o) 0)))
      (Side.oset s argTy nq q os)

/-- **A side as a package.** The keys of the side are the draws of the first activation, and the
oracle set is `Side.oset`. -/
def Side.toPkg (s : Side S Op) (ops : List Op) (argTy : Op → List S.Ty) (nq : Op → ParamId)
    (q : Op → ℕ) : Game S (slotIface S Op q) where
  init := s.keys
  cells := []
  oracles := s.oset argTy nq q ops
  sites := []

/-- The side conditions of `Side.toPkg` over the operations `ops`: the argument variables of an
operation are distinct, are not keys and are not argument variables of another operation, and
its returned terms read only its arguments and the keys. -/
def Side.toPkgOk (s : Side S Op) (ops : List Op) : Bool :=
  ops.all fun o => decide (s.args o).Nodup &&
    (s.args o).all (fun a => !s.keyVars.contains a) &&
    Exp.simpleInList (s.args o ++ s.keyVars) (s.res o) &&
    ops.all fun o' => decide (o' = o) || (s.args o).all fun a => !(s.args o').contains a

omit [DecidableEq Op] in
/-- The argument variables of the declaration of an operation are those of the side. -/
theorem Side.argDecl_fst (s : Side S Op) (argTy : Op → List S.Ty) (o : Op) :
    (s.argDecl argTy o).map Prod.fst = s.args o := by
  unfold Side.argDecl
  exact List.map_fst_zip (by simp)

/-- The temporaries of the oracle set of a side are the argument variables of its operations. -/
theorem Side.temps_oset (s : Side S Op) (argTy : Op → List S.Ty) (nq : Op → ParamId)
    (q : Op → ℕ) (ops : List Op) :
    (s.oset argTy nq q ops).temps = ops.flatMap s.args := by
  induction ops with
  | nil => rfl
  | cons o os ih => grind [Side.oset, OSet.temps, Body.defs, Side.argDecl_fst]

/-- The instance of an operation of the oracle set of a side at a call index below its bound. -/
theorem Side.oset_inst? (s : Side S Op) (argTy : Op → List S.Ty) (nq : Op → ParamId)
    (q : Op → ℕ) (ρ : ParamVal) (ι : IdxEnv) (o : Op) (v : ℕ) (hv : v < ρ (nq o)) :
    ∀ ops : List Op, o ∈ ops →
      (s.oset argTy nq q ops).inst? ρ ι o [v] =
        some (ι ++ [(0, v)], s.argDecl argTy o, .ret (s.retTerms o) 0)
  | [], h => by simp at h
  | o' :: os, h => by
    by_cases ho : o' = o
    · subst ho
      simp [Side.oset, OSet.inst?, hv]
    · have h' : o ∈ os := by grind
      simp [Side.oset, OSet.inst?, ho, Side.oset_inst? s argTy nq q ρ ι o v hv os h']

/-- The guard of an operation of the oracle set of a side at a call index below its bound is
empty. -/
theorem Side.oset_guard? (s : Side S Op) (argTy : Op → List S.Ty) (nq : Op → ParamId)
    (q : Op → ℕ) (ρ : ParamVal) (ι : IdxEnv) (o : Op) (v : ℕ) (hv : v < ρ (nq o)) :
    ∀ ops : List Op, o ∈ ops →
      (s.oset argTy nq q ops).guard? ρ ι o [v] = some (ι ++ [(0, v)], [])
  | [], h => by simp at h
  | o' :: os, h => by
    by_cases ho : o' = o
    · subst ho
      simp [Side.oset, OSet.guard?, hv]
    · have h' : o ∈ os := by grind
      simp [Side.oset, OSet.guard?, ho, Side.oset_guard? s argTy nq q ρ ι o v hv os h']

omit [DecidableEq Op] in
/-- A lookup in variables zipped with their images is the image of a variable of the list. -/
theorem lookup_zip_map {α : Type} (g : Var → α) (x : Var) :
    ∀ l : List Var, (l.zip (l.map g)).lookup x = if x ∈ l then some (g x) else none
  | [] => rfl
  | y :: l => by
    by_cases hx : x = y
    · subst hx
      simp
    · have hb : (x == y) = false := by simpa using hx
      simp [List.lookup, hb, hx, lookup_zip_map g x l]

mutual

/-- A returned term that reads only the arguments `as` and the variables `ks` at the empty index
list, with the arguments read at the call index `0`, reads the variables of `X` only at the
current index after their definition, when no variable of `ks` is in `X`. -/
theorem Exp.locOk_subst_simple (X as ks : List Var) (hks : ∀ y ∈ ks, y ∉ X) :
    ∀ t : Exp S, t.simpleIn (as ++ ks) = true →
      (t.subst (argSubst as (as.map fun a => .var a [.idx 0])) .idx).locOk X [0] as = true
  | .var y ix, h => by
    simp only [Exp.simpleIn, Bool.and_eq_true, List.isEmpty_iff, List.contains_iff_mem] at h
    obtain ⟨rfl, hy⟩ := h
    rw [Exp.subst, Exp.substList]
    unfold argSubst
    rw [lookup_zip_map]
    by_cases hya : y ∈ as
    · simp [hya, Exp.locOk, Exp.locOkList, locRd]
    · have hyk : y ∈ ks := by simpa [hya] using hy
      simp [hya, Exp.locOk, Exp.locOkList, locRd, hks y hyk]
  | .app f args, h => by
    rw [Exp.simpleIn] at h
    rw [Exp.subst, Exp.locOk, Exp.locOkList_subst_simple X as ks hks args h]
  | .idx _, h | .cell _, h | .isDef _ _, h => by simp [Exp.simpleIn] at h

/-- `Exp.locOk_subst_simple` on lists of terms. -/
theorem Exp.locOkList_subst_simple (X as ks : List Var) (hks : ∀ y ∈ ks, y ∉ X) :
    ∀ ts : List (Exp S), Exp.simpleInList (as ++ ks) ts = true →
      Exp.locOkList X [0] as
        (Exp.substList (argSubst as (as.map fun a => .var a [.idx 0])) .idx ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Exp.simpleInList, Bool.and_eq_true] at h
    rw [Exp.substList, Exp.locOkList, Exp.locOk_subst_simple X as ks hks t h.1,
      Exp.locOkList_subst_simple X as ks hks ts h.2, Bool.and_self]

end

/-- **The package of a side is a side package** under the side conditions `Side.toPkgOk`. -/
theorem Side.sideB_toPkg (s : Side S Op) (ops : List Op) (argTy : Op → List S.Ty)
    (nq : Op → ParamId) (q : Op → ℕ) (hs : s.toPkgOk ops = true) :
    (s.toPkg ops argTy nq q).SideB = true := by
  simp only [Side.toPkgOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hks : ∀ y ∈ s.keyVars, y ∉ ops.flatMap s.args := by
    intro y hy hm
    obtain ⟨o, ho, hyo⟩ := List.mem_flatMap.1 hm
    have := (hs o ho).1.1.2 y hyo
    simp_all
  have hosb : ∀ l : List Op, (s.oset argTy nq q l).sideB = true := by
    intro l
    induction l with
    | nil => rfl
    | cons o l ih => simp [Side.oset, OSet.sideB, Body.sideB, ih]
  have hloc : ∀ l : List Op, (∀ o ∈ l, o ∈ ops) →
      (s.oset argTy nq q l).locB (ops.flatMap s.args) [] = true := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons o l ih =>
      intro h
      simp only [Side.oset, OSet.locB, Body.locB, List.nil_append, Side.argDecl_fst,
        Bool.and_eq_true]
      exact ⟨Exp.locOkList_subst_simple _ _ _ hks _ (hs o (h o (by simp))).1.2,
        ih fun o' ho' => h o' (by simp [ho'])⟩
  simp only [Pkg.SideB, Side.toPkg, Side.temps_oset, Pkg.locB, hosb, hloc ops (fun _ h => h),
    List.isEmpty_nil, List.all_nil, Bool.and_true, Bool.true_and, List.all_eq_true,
    Bool.not_eq_true']
  intro x hx
  simpa [Side.keyVars] using fun h => hks x h hx

/-- The instance of an operation of the package of a side at a call index below its bound, when
the initial oracle set is available at the empty index list. -/
theorem Side.toPkg_inst? (s : Side S Op) (ops : List Op) (argTy : Op → List S.Ty)
    (nq : Op → ParamId) (q : Op → ℕ) (ρ : ParamVal) (av : AvailMap) (hav : av none [] = some [])
    (o : Op) (v : ℕ) (hv : v < ρ (nq o)) (ho : o ∈ ops) :
    (s.toPkg ops argTy nq q).inst? ρ av o [v] =
      some ([(0, v)], s.argDecl argTy o, .ret (s.retTerms o) 0) := by
  simp [Pkg.inst?, Pkg.siteList, Side.toPkg, Pkg.oset?, hav,
    Side.oset_inst? s argTy nq q ρ [] o v hv ops ho]

/-- The guard of an operation of the package of a side at a call index below its bound holds. -/
theorem Side.toPkg_guardOk (s : Side S Op) (ops : List Op) (argTy : Op → List S.Ty)
    (nq : Op → ParamId) (q : Op → ℕ) (ρ : ParamVal) (m : Mem S) (av : AvailMap)
    (hav : av none [] = some []) (o : Op) (v : ℕ) (hv : v < ρ (nq o)) (ho : o ∈ ops)
    (vs : List (Val S)) : (s.toPkg ops argTy nq q).guardOk ρ m av o [v] vs = true := by
  simp [Pkg.guardOk, Pkg.guard?, Pkg.siteList, Side.toPkg, Pkg.oset?, hav,
    Side.oset_guard? s argTy nq q ρ [] o v hv ops ho, Mem.guardHolds]

/-- **The answer of a side package.** The returned terms of an operation, after the writes of
the arguments at a fresh call index `n`, from a memory holding the keys at the empty index list,
evaluate to the answer of the side. -/
theorem Side.evalList_retTerms (s : Side S Op) (ops : List Op) (hs : s.toPkgOk ops = true)
    (o : Op) (ho : o ∈ ops) (kl : List (Val S)) (M : Mem S) (n : ℕ) (x : List (Val S))
    (hkey : ∀ y, M.arr y [] = (s.keyMem kl).arr y [])
    (hfresh : ∀ a ∈ s.args o, M.arr a [n] = none) :
    Exp.evalList ((M.write [n] ((s.args o).zip x)).env [(0, n)]) (s.retTerms o) =
      s.answer kl o x := by
  simp only [Side.toPkgOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨hn, hk⟩, hsim⟩, -⟩ := hs o ho
  have hkm : ∀ y, y ∉ s.keyVars → (s.keyMem kl).arr y [] = none := by
    intro y hy
    unfold Side.keyMem
    rw [Mem.write_arr_eq_of_not_mem [] y _ _ (fun h => hy (by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      exact (List.of_mem_zip hp).1))]
    rfl
  rw [Side.retTerms, Side.evalList_subst_simple s kl o _ _ hn (by simp) ?hk _ hsim]
  case hk =>
    intro y _ _
    simp only [Mem.env, List.map_nil]
    rw [Mem.write_arr_of_ne y [n] [] (by simp), hkey]
  unfold Side.answer
  refine Exp.evalList_simple_congr (vs := s.args o ++ s.keyVars) ?_ _ hsim
  intro y _
  have hev : Exp.evalList ((M.write [n] ((s.args o).zip x)).env [(0, n)])
      ((s.args o).map fun a => .var a [.idx 0]) =
      (s.args o).map fun a => ((M.write [n] ((s.args o).zip x)).arr a [n]).getD S.dfltVal := by
    rw [Exp.evalList_eq_map, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    simp [Exp.eval, Exp.evalList, Mem.env, IdxEnv.get]
  rw [hev]
  simp only [Mem.env, List.map_nil]
  have hz := Mem.write_zip_arr id [n] y (s.args o) x M hn
  have hz' := Mem.write_zip_arr id [] y (s.args o) x (s.keyMem kl) hn
  rw [List.map_id] at hz hz'
  by_cases hya : y ∈ s.args o
  · rw [Mem.write_zip_map_arr _ _ _ _ _ hya, hz', Option.getD_some, hz]
    have hyk : y ∉ s.keyVars := by grind
    cases ((s.args o).zip x).lookup y <;> simp [hfresh y hya, hkm y hyk]
  · have hnot : ∀ (vs : List (Val S)), y ∉ ((s.args o).zip vs).map Prod.fst := fun vs h => hya (by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
      exact (List.of_mem_zip hp).1)
    rw [Mem.write_arr_eq_of_not_mem [] y _ _ (hnot _),
      Mem.write_arr_eq_of_not_mem [] y _ _ (hnot _)]

/-- **The invariant of the replicated package of a side** with the key values `kl` and the
counts `cnt`: the game has not aborted, the used instances of an operation are those below its
count, the initial oracle set is available, and the memory with the keys fixed holds the keys at
the empty index list and no argument of an operation at an index from its count on. -/
def Side.ReplInv (s : Side S Op) (ops : List Op) (argTy : Op → List S.Ty) (nq : Op → ParamId)
    (q : Op → ℕ) (ρ : ParamVal) (kl : List (Val S)) (cnt : Op → ℕ)
    (c : CvConf ((s.toPkg ops argTy nq q).game ρ (slotEnc S Op q))) : Prop :=
  c.stopped = false ∧ (∀ o j, c.used o j = decide (j.val < cnt o)) ∧
    c.st.1.avail none [] = some [] ∧
    (∀ y, (c.st.1.fixKey (s.toPkg ops argTy nq q).init kl).mem.arr y [] =
      (s.keyMem kl).arr y []) ∧
    ∀ o, ∀ a ∈ s.args o, ∀ n, cnt o ≤ n →
      (c.st.1.fixKey (s.toPkg ops argTy nq q).init kl).mem.arr a [n] = none

/-- The oracle of the replication of the package of a side, on its states as pairs of counts and
configurations of the game. -/
noncomputable def Side.replOracle (s : Side S Op) (ops : List Op) (argTy : Op → List S.Ty)
    (nq : Op → ParamId) (q : Op → ℕ) (ρ : ParamVal) (dflt : List (Val S))
    (k : TKey S (s.toPkg ops argTy nq q).init) :
    (Op → ℕ) × CvConf ((s.toPkg ops argTy nq q).game ρ (slotEnc S Op q)) → Op × List (Val S) →
      PMF (List (Val S) ×
        ((Op → ℕ) × CvConf ((s.toPkg ops argTy nq q).game ρ (slotEnc S Op q)))) :=
  ((s.toPkg ops argTy nq q).repl ρ dflt).oracle k

/-- The invariant holds at the initial configuration with the counts `0`. -/
theorem Side.replInv_init (s : Side S Op) (ops : List Op) (argTy : Op → List S.Ty)
    (nq : Op → ParamId) (q : Op → ℕ) (ρ : ParamVal) (kl : List (Val S)) :
    s.ReplInv ops argTy nq q ρ kl (fun _ => 0)
      ((s.toPkg ops argTy nq q).game ρ (slotEnc S Op q)).sys.init := by
  refine ⟨rfl, fun _ _ => by simp [CvGame.sys], rfl, fun y => ?_, fun o a _ m _ => ?_⟩
  · unfold DenSt.fixKey Side.keyMem
    bool_cases <;> rfl
  · exact (Mem.write_arr_of_ne a [] [m] (by simp) _ _).trans rfl

/-- **One call of the replicated package of a side** within the grade: the point mass at the
answer of the side, with the count of the operation incremented, in a configuration of the
invariant. -/
theorem Side.repl_oracle_toPkg (s : Side S Op) {ops : List Op} {argTy : Op → List S.Ty}
    {nq : Op → ParamId} {q : Op → ℕ} {ρ : ParamVal} (hρ : ∀ o, q o ≤ ρ (nq o))
    (hops : ∀ o, o ∈ ops) (hs : s.toPkgOk ops = true) (dflt : List (Val S))
    (k : TKey S (s.toPkg ops argTy nq q).init) (cnt : Op → ℕ)
    (c : CvConf ((s.toPkg ops argTy nq q).game ρ (slotEnc S Op q)))
    (hinv : s.ReplInv ops argTy nq q ρ k.toList cnt c) (e : Op × List (Val S))
    (he : cnt e.1 < q e.1) :
    ∃ c', s.replOracle ops argTy nq q ρ dflt k (cnt, c) e =
        PMF.pure (s.answer k.toList e.1 e.2, (Function.update cnt e.1 (cnt e.1 + 1), c')) ∧
      s.ReplInv ops argTy nq q ρ k.toList (Function.update cnt e.1 (cnt e.1 + 1)) c' := by
  obtain ⟨hst, hused, hav, hkey, hfresh⟩ := hinv
  have hv : cnt e.1 < ρ (nq e.1) := lt_of_lt_of_le he (hρ e.1)
  let a : CvCall (slotIface S Op q) := ⟨e.1, ⟨cnt e.1, he⟩, e.2⟩
  have hi : (s.toPkg ops argTy nq q).inst? ρ c.st.1.avail a.1 ((slotEnc S Op q).idx a.1 a.2.1) =
      some ([(0, cnt e.1)], s.argDecl argTy e.1, .ret (s.retTerms e.1) 0) :=
    s.toPkg_inst? ops argTy nq q ρ _ hav e.1 _ hv (hops _)
  have hb : ((s.toPkg ops argTy nq q).game ρ (slotEnc S Op q)).blocked c a = false := by
    have hg : (s.toPkg ops argTy nq q).guardOk ρ c.st.1.mem c.st.1.avail a.1
        ((slotEnc S Op q).idx a.1 a.2.1) ((slotEnc S Op q).arg a.1 a.2.2) = true :=
      s.toPkg_guardOk ops argTy nq q ρ _ _ hav e.1 _ hv (hops _) _
    simp [CvGame.blocked, Pkg.den, hst, hused, a, hi, hg]
  have hrepl : s.replOracle ops argTy nq q ρ dflt k (cnt, c) e =
      (((s.toPkg ops argTy nq q).keyedGame ρ (slotEnc S Op q)).oracle k c a).map fun z =>
        (numDecode dflt z.1, (Function.update cnt e.1 (cnt e.1 + 1), z.2)) := by
    unfold Side.replOracle
    simp only [Pkg.repl, KeyedGame.over, OracleAdv.simOracle, OProt.impl, OProt.number, he,
      ↓reduceDIte, OracleAdv.bind]
    exact (PMF.bind_bind _ _ _).trans
      ((congrArg _ (funext fun z => PMF.pure_bind _ _)).trans rfl)
  rw [hrepl, Pkg.keyedOracle_unblocked ρ _ _ k c a hb hi, Body.runL_lower_ret]
  simp only [PMF.pure_map]
  refine ⟨_, Eq.trans (PMF.pure_map _ _) (congrArg PMF.pure (Prod.ext ?_ rfl)), ?_⟩
  · simp only [Pkg.ansOf, CvGame.ans, CvGame.out, Prod.swap, numDecode, CvRet.map,
      Side.argDecl_fst, IdxEnv.vals, List.map_cons, List.map_nil, a, slotEnc]
    exact s.evalList_retTerms ops hs e.1 (hops _) k.toList _ (cnt e.1) e.2 hkey
      fun b hb => hfresh e.1 b hb _ le_rfl
  · simp only [Pkg.ansOf, CvGame.ans, CvGame.next, Prod.swap, Side.argDecl_fst, IdxEnv.vals,
      List.map_cons, List.map_nil, a, slotEnc]
    have hdis : ∀ o', o' ≠ e.1 → ∀ b ∈ s.args o', b ∉ s.args e.1 := by
      intro o' ho' b hb hbe
      simp only [Side.toPkgOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
      have h1 := (hs e.1 (hops _)).2 o' (hops _)
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h1
      grind
    have hfix : ∀ st : DenSt S, st.started = true →
        st.fixKey (s.toPkg ops argTy nq q).init k.toList = st := fun st h => by
      simp [DenSt.fixKey, h]
    have hup : ∀ o, cnt o ≤ Function.update cnt e.1 (cnt e.1 + 1) o := fun o => by
      by_cases ho : o = e.1
      · subst ho
        simp
      · simp [Function.update_of_ne ho]
    refine ⟨by simp [hst, CvRet.map, CvRet.isAbort], fun o j => ?_, ?_, fun y => ?_,
      fun o b hb n hn => ?_⟩
    · by_cases ho : o = e.1
      · subst ho
        by_cases hj : j = ⟨cnt e.1, he⟩
        · subst hj
          simp
        · have hj' : j.val ≠ cnt e.1 := fun h => hj (Fin.ext h)
          simp only [Function.update_self, Function.update_of_ne hj, hused]
          grind
      · simp [Function.update_of_ne ho, hused]
    · simp only [DenSt.after, ne_eq, reduceCtorEq, not_false_eq_true,
        Function.update_of_ne]
      exact (congrFun (congrFun (DenSt.fixKey_avail _ _ _) none) []).trans hav
    · rw [hfix _ rfl]
      simp only [DenSt.after]
      rw [Mem.write_arr_of_ne y [cnt e.1] [] (by simp), hkey]
    · rw [hfix _ rfl]
      simp only [DenSt.after]
      by_cases hn' : n = cnt e.1
      · subst hn'
        have ho : o ≠ e.1 := by
          rintro rfl
          simp at hn
        rw [Mem.write_arr_eq_of_not_mem _ b _ _ (fun h => hdis o ho b hb (by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
          exact (List.of_mem_zip hp).1))]
        exact hfresh o b hb _ (by simpa [Function.update_of_ne ho] using hn)
      · rw [Mem.write_arr_of_ne b [cnt e.1] [n] (by simpa using hn')]
        exact hfresh o b hb n ((hup o).trans hn)

/-- `keyListDist` is `initDist`. -/
theorem keyListDist_eq_initDist : ∀ l : List (Var × S.Ty), keyListDist l = initDist l
  | [] => rfl
  | xt :: l => by simp only [keyListDist, initDist, keyListDist_eq_initDist l]

/-- **A side as a side package.** The replication of the package of a side over all of its
operations, at a grade `q` within the replication parameters, accepts every adversary within the
grade as the keyed game of the side. -/
theorem Side.accept_toPkg (s : Side S Op) (ops : List Op) (argTy : Op → List S.Ty)
    (nq : Op → ParamId) (q : Op → ℕ) (ρ : ParamVal) (hρ : ∀ o, q o ≤ ρ (nq o))
    (hops : ∀ o, o ∈ ops) (hs : s.toPkgOk ops = true) (dflt : List (Val S))
    (B : OracleAdv (Op × List (Val S)) (List (Val S)) Bool) (hB : B.IsSlotBound Prod.fst q) :
    ((s.toPkg ops argTy nq q).repl ρ dflt).accept B = s.keyed.accept B := by
  unfold KeyedGame.accept
  change ((tkeyDist (s.toPkg ops argTy nq q).init).bind fun k => (OracleAdv.run
      (s.replOracle ops argTy nq q ρ dflt k) B
      ((fun _ => 0), ((s.toPkg ops argTy nq q).game ρ (slotEnc S Op q)).sys.init)).map
        Prod.fst) true =
    ((keyListDist (s.toPkg ops argTy nq q).init).bind fun kl => (OracleAdv.run
      (fun _ e => PMF.pure (s.answer kl e.1 e.2, ())) B ()).map Prod.fst) true
  rw [keyListDist_eq_initDist, ← tkeyDist_map_toList, PMF.bind_map]
  congr 2
  funext k
  have h := OracleAdv.run_map_state_budget Prod.fst
    (s.replOracle ops argTy nq q ρ dflt k)
    (fun _ e => PMF.pure (s.answer k.toList e.1 e.2, ())) (fun _ => ())
    (fun r p => (∀ o, p.1 o + r o ≤ q o) ∧ s.ReplInv ops argTy nq q ρ k.toList p.1 p.2)
    ?hstep ?hpres B q ((fun _ => 0), ((s.toPkg ops argTy nq q).game ρ (slotEnc S Op q)).sys.init)
    hB ⟨by simp, s.replInv_init ops argTy nq q ρ k.toList⟩
  · refine Eq.trans ?_ (congrArg (PMF.map Prod.fst) h)
    rw [PMF.map_comp]
    rfl
  case hstep =>
    rintro r ⟨cnt, c⟩ e ⟨hr, hinv⟩ hpos
    obtain ⟨c', heq, -⟩ := s.repl_oracle_toPkg hρ hops hs dflt k cnt c hinv e
      (by have := hr e.1; simp only at this; omega)
    rw [heq, PMF.pure_map]
    rfl
  case hpres =>
    rintro r ⟨cnt, c⟩ e ⟨hr, hinv⟩ hpos z hz
    obtain ⟨c', heq, hinv'⟩ := s.repl_oracle_toPkg hρ hops hs dflt k cnt c hinv e
      (by have := hr e.1; simp only at this; omega)
    rw [heq, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    refine ⟨fun o => ?_, hinv'⟩
    have := hr o
    by_cases ho : o = e.1
    · subst ho
      simp only [Function.update_self] at this ⊢
      omega
    · simp only [Function.update_of_ne ho] at this ⊢
      omega

end ToPkg

end CatCrypt.GameLang
