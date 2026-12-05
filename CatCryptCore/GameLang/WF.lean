/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Runs

/-!
# Well-formedness of packages of the game language

A Boolean check `Pkg.wfB` of the well-formedness of a package, with its soundness
`Pkg.wfB_sound` against the declarative `Pkg.WF`, and the semantic facts about runs of bodies
that depend on the check. The run semantics that use no check (possible outputs, safety, writes,
frame, monotonicity, read sets, the variables and sites of a body) are in
`CatCryptCore.GameLang.Runs`.

The check threads a static context through a body: the replication indices in scope and the
*facts*, the array reads `x[Ĩ]` known to be defined. A definition `x` under the indices `ĩ` adds
the fact `x[ĩ]`; a `find` branch adds its index variables and its `defined(...)` conditions,
whose index expressions may read the other conditions of the branch (`defined(x[y[u]], y[u])`). A
read `x[Ĩ]` is accepted when it is a fact. A definition is accepted when its variable is not yet
known defined and is read by no index expression of a fact, so that facts stay true while the
body runs. The oracle set made available by a `return` of a site is checked against the facts
of that site whose index expressions are replication indices; these stay true for the rest of
the run, since writes never undefine an array.

## Main results

* `Exp.isIdx`, `Exp.rdOk`, `Exp.ty?`, `Pat.ty?` — index expressions, reads against the facts,
  typing of terms and patterns against the signature.
* `Body.wfB`, `Branches.wfB`, `OSet.wfB`, `Pkg.wfB` — the Boolean check; `Body.WF`,
  `Branches.WF`, `OSet.WF`, `Pkg.WF` — the declarative well-formedness; `Pkg.wfB_sound`.
* `declShape`, `Pkg.shapes`, `shapePath`, `shapesOkB`, `Pkg.Excl`, `Pkg.DefsApart`,
  `Pkg.shapesOk_sound` — definitions at exclusive sites: a variable may be defined by several
  declarations when they lie under different sites returned to by one body, as CryptoVerif
  allows after an `expand` copies the continuation of a test into both branches.
* `Body.lower_readsDefd` — **defined before use**: in a run of a well-formed body from a memory
  where its facts hold, every term read is defined, and a `return` reaches a memory where the
  facts of its site hold.
* `Pkg.DenInv`, `Pkg.denInv_initSt`, `Pkg.den_body_inv`, `Pkg.den_readsDefd` — the invariant of
  the states of the denotation of a well-formed package, holding initially and kept by every
  call, and the definedness of every read of a call.
* `Pkg.arrNilB`, `Pkg.ArrNil`, `Pkg.denArrInv_of_arrNil` — sites without facts over array
  reads, where `Pkg.DenArrInv` follows from `Pkg.DenInv`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Index expressions, reads and typing -/

mutual

/-- Whether a term is an index expression: a replication index, or an array read whose indices
are index expressions. -/
def Exp.isIdx : Exp S → Bool
  | .idx _ => true
  | .var _ ix => Exp.isIdxList ix
  | .cell _ | .isDef .. | .app .. => false

/-- Whether every term of a list is an index expression. -/
def Exp.isIdxList : List (Exp S) → Bool
  | [] => true
  | m :: ms => m.isIdx && Exp.isIdxList ms

end

/-- Whether a term is a replication index in scope. -/
def Exp.repIn (cur : List RepIdx) : Exp S → Bool
  | .idx i => cur.contains i
  | _ => false

/-- Facts: array reads `x[Ĩ]` known to be defined. -/
abbrev Facts (S : CvSig) := List (Var × List (Exp S))

/-- The fact of a definition of `x` under the replication indices `cur`. -/
def defFact (cur : List RepIdx) (x : Var) : Var × List (Exp S) := (x, cur.map .idx)

/-- A variable may be defined under the facts `F`: it is not known defined, and no index
expression of a fact reads it. -/
def Facts.defOk (F : Facts S) (x : Var) : Bool :=
  F.all fun f => f.1 != x && !Exp.occursList x f.2

mutual

/-- Whether every array read of a term is a fact of `F`, with index expressions as indices, and
every replication index is in scope. -/
def Exp.rdOk (F : Facts S) (cur : List RepIdx) : Exp S → Bool
  | .var x ix => decide ((x, ix) ∈ F) && Exp.isIdxList ix && Exp.rdOkList F cur ix
  | .idx i => cur.contains i
  | .cell _ => true
  | .isDef _ ix => Exp.isIdxList ix && Exp.rdOkList F cur ix
  | .app _ args => Exp.rdOkList F cur args

/-- `Exp.rdOk` on every term of a list. -/
def Exp.rdOkList (F : Facts S) (cur : List RepIdx) : List (Exp S) → Bool
  | [] => true
  | m :: ms => m.rdOk F cur && Exp.rdOkList F cur ms

end

/-- The types of the variables and of the cells of a package. -/
structure TyEnv (S : CvSig) where
  /-- The type of each variable. -/
  var : List (Var × S.Ty)
  /-- The type of each cell. -/
  cell : List (CellId × S.Ty)

mutual

/-- The type of a term: index expressions are of the index type, a function symbol is applied
to arguments of its argument types. -/
def Exp.ty? (T : TyEnv S) : Exp S → Option S.Ty
  | .var x ix =>
    if Exp.tyList T ix = List.replicate ix.length (some S.idxTy) then T.var.lookup x else none
  | .idx _ => some S.idxTy
  | .cell c => T.cell.lookup c
  | .isDef _ ix =>
    if Exp.tyList T ix = List.replicate ix.length (some S.idxTy) then some S.boolTy else none
  | .app f args => if Exp.tyList T args = (S.dom f).map some then some (S.cod f) else none

/-- The types of a list of terms. -/
def Exp.tyList (T : TyEnv S) : List (Exp S) → List (Option S.Ty)
  | [] => []
  | m :: ms => m.ty? T :: Exp.tyList T ms

end

mutual

/-- The variables bound by a pattern with their declared types, in order. -/
def Pat.varTys : Pat S → List (Var × S.Ty)
  | .var x t => [(x, t)]
  | .app _ ps => Pat.varTysList ps
  | .eq _ => []

/-- The variables bound by a list of patterns with their declared types, in order. -/
def Pat.varTysList : List (Pat S) → List (Var × S.Ty)
  | [] => []
  | p :: ps => p.varTys ++ Pat.varTysList ps

end

mutual

/-- The type of a pattern: a bound variable has its declared type, which is its type in `T`. -/
def Pat.ty? (T : TyEnv S) : Pat S → Option S.Ty
  | .var x t => if T.var.lookup x = some t then some t else none
  | .app f ps => if Pat.tyList T ps = (S.dom f).map some then some (S.cod f) else none
  | .eq m => m.ty? T

/-- The types of a list of patterns. -/
def Pat.tyList (T : TyEnv S) : List (Pat S) → List (Option S.Ty)
  | [] => []
  | p :: ps => p.ty? T :: Pat.tyList T ps

end

mutual

/-- Whether the terms of the equality tests of a pattern read only facts. -/
def Pat.rdOk (F : Facts S) (cur : List RepIdx) : Pat S → Bool
  | .var .. => true
  | .app _ ps => Pat.rdOkList F cur ps
  | .eq m => m.rdOk F cur

/-- `Pat.rdOk` on every pattern of a list. -/
def Pat.rdOkList (F : Facts S) (cur : List RepIdx) : List (Pat S) → Bool
  | [] => true
  | p :: ps => p.rdOk F cur && Pat.rdOkList F cur ps

end

/-! ## The check of bodies -/

/-- A static context: the replication indices in scope, outermost first, the facts, and (at a
site) the closed facts whose indices read arrays. -/
structure Ctx (S : CvSig) where
  /-- The replication indices in scope. -/
  cur : List RepIdx
  /-- The array reads known to be defined. -/
  facts : Facts S
  /-- The array reads known to be defined whose indices read arrays (`281[133[i]]`); empty at a
  `return`, computed for a site by `siteCtxOf`. -/
  arr : Facts S := []

/-- **Closed facts** under the replication indices `cur`: the indices of each fact are index
expressions whose array reads are facts of `F` and whose replication indices are in `cur`. -/
def Facts.Closed (F : Facts S) (cur : List RepIdx) : Prop :=
  ∀ f ∈ F, Exp.isIdxList f.2 = true ∧ Exp.rdOkList F cur f.2 = true

/-- The check of `Facts.Closed`. -/
def Facts.closedB (F : Facts S) (cur : List RepIdx) : Bool :=
  F.all fun f => Exp.isIdxList f.2 && Exp.rdOkList F cur f.2

theorem Facts.closed_of_closedB {F : Facts S} {cur : List RepIdx} (h : Facts.closedB F cur = true) :
    Facts.Closed F cur := by
  simpa [Facts.closedB, Facts.Closed] using h

/-- The facts of `A` that are closed together with the facts `G`, by `n` rounds of removing the
facts of `A` whose indices read a fact outside `G` and the remaining facts of `A`. -/
def Facts.closedPart (cur : List RepIdx) (G : Facts S) : ℕ → Facts S → Facts S
  | 0, A => A
  | n + 1, A => Facts.closedPart cur G n
      (A.filter fun f => Exp.isIdxList f.2 && Exp.rdOkList (G ++ A) cur f.2)

theorem Facts.closedPart_subset (cur : List RepIdx) (G : Facts S) :
    ∀ (n : ℕ) (A : Facts S), ∀ f ∈ Facts.closedPart cur G n A, f ∈ A
  | 0, _, _, h => h
  | n + 1, _, f, h => (List.mem_filter.1 (Facts.closedPart_subset cur G n _ f h)).1

/-- Facts whose indices are replication indices in scope are closed. -/
theorem Facts.closed_of_repIn {F : Facts S} {cur : List RepIdx}
    (hrep : ∀ f ∈ F, ∀ t ∈ f.2, t.repIn cur = true) : Facts.Closed F cur := by
  intro f hf
  have key : ∀ ts : List (Exp S), (∀ t ∈ ts, t.repIn cur = true) →
      Exp.isIdxList ts = true ∧ Exp.rdOkList F cur ts = true := by
    intro ts h
    induction ts with
    | nil => exact ⟨rfl, rfl⟩
    | cons t ts ih =>
      obtain ⟨h1, h2⟩ := ih fun u hu => h u (by simp [hu])
      have ht := h t (by simp)
      cases t <;> simp_all [Exp.repIn, Exp.isIdx, Exp.isIdxList, Exp.rdOk, Exp.rdOkList]
  exact key f.2 (hrep f hf)

/-- Index expressions whose reads are allowed and that are all replication indices are
replication indices in scope. -/
theorem Exp.all_repIn_of_rdOkList {F : Facts S} {cur : List RepIdx} :
    ∀ ts : List (Exp S), Exp.rdOkList F cur ts = true → (∀ t ∈ ts, ∃ i, t = Exp.idx i) →
      ts.all (Exp.repIn cur) = true
  | [], _, _ => rfl
  | t :: ts, h, hi => by
    simp only [Exp.rdOkList, Bool.and_eq_true] at h
    obtain ⟨i, rfl⟩ := hi t (by simp)
    simp only [Exp.rdOk] at h
    simp only [List.all_cons, Exp.repIn, h.1, Bool.true_and]
    exact Exp.all_repIn_of_rdOkList ts h.2 fun u hu => hi u (by simp [hu])

/-- The facts of the index variables of a `find` branch. -/
def usFacts (cur : List RepIdx) (us : List (Var × ParamId)) : Facts S :=
  us.map fun u => defFact cur u.1

/-- The facts of a list of defined variables. -/
def varFacts (cur : List RepIdx) (xs : List Var) : Facts S := xs.map (defFact cur)

section Check

variable (T : TyEnv S) (sc : Site → Option (Ctx S))

mutual

/-- **The check of a body** against the types `T` and the site contexts `sc`, under the indices
`cur` and the facts `F`: reads are facts, terms and patterns are typed, definitions are allowed
by `Facts.defOk`, binders are distinct, a `find` branch reads its index expressions and its
condition under its index variables and `defined` conditions, and a `return` of a site has the
indices of the site and its facts, those over replication indices and the closed facts over
array reads (`Ctx.arr`). -/
def Body.wfB (cur : List RepIdx) (F : Facts S) : Body S Imp → Bool
  | .ret ms s =>
    Exp.rdOkList F cur ms && (Exp.tyList T ms).all Option.isSome &&
      match sc s with
      | some c => c.cur == cur && (c.facts ++ c.arr).all fun f => decide (f ∈ F)
      | none => false
  | .yield => true
  | .abort _ => true
  | .sample x t k => T.var.lookup x == some t && F.defOk x && k.wfB cur (defFact cur x :: F)
  | .assign x m k =>
    m.rdOk F cur && (m.ty? T).isSome && m.ty? T == T.var.lookup x && F.defOk x &&
      k.wfB cur (defFact cur x :: F)
  | .letPat p m k₁ k₂ =>
    m.rdOk F cur && p.rdOk F cur && (m.ty? T).isSome && p.ty? T == m.ty? T &&
      decide p.vars.Nodup && p.vars.all F.defOk &&
      k₁.wfB cur (varFacts cur p.vars ++ F) && k₂.wfB cur F
  | .setCell c m k =>
    m.rdOk F cur && (m.ty? T).isSome && T.cell.lookup c == m.ty? T && k.wfB cur F
  | .ite c k₁ k₂ =>
    c.rdOk F cur && c.ty? T == some S.boolTy && k₁.wfB cur F && k₂.wfB cur F
  | .find bs k => Branches.wfB cur F bs && k.wfB cur F
  | .event _ ms k =>
    Exp.rdOkList F cur ms && (Exp.tyList T ms).all Option.isSome && k.wfB cur F
  | .insert t ms k =>
    Exp.rdOkList F cur ms && Exp.tyList T ms == (S.tblTy t).map some && k.wfB cur F
  | .get t ps c k₁ k₂ =>
    Pat.rdOkList F cur ps && Pat.tyList T ps == (S.tblTy t).map some &&
      decide (Pat.varsList ps).Nodup && (Pat.varsList ps).all F.defOk &&
      c.rdOk (varFacts cur (Pat.varsList ps) ++ F) cur && c.ty? T == some S.boolTy &&
      k₁.wfB cur (varFacts cur (Pat.varsList ps) ++ F) && k₂.wfB cur F
  | .call xs q ms k =>
    Exp.rdOkList F cur ms && Exp.tyList T ms == (Imp.argTy q).map some &&
      xs.map (fun x => T.var.lookup x) == (Imp.resTy q).map some && decide xs.Nodup &&
      xs.all F.defOk &&
      k.wfB cur (varFacts cur xs ++ F)
  | .hybrid i _ b₁ b₀ => cur.contains i && b₁.wfB cur F && b₀.wfB cur F

/-- The check of the branches of a `find`. -/
def Branches.wfB (cur : List RepIdx) (F : Facts S) : Branches S Imp → Bool
  | .nil => true
  | .cons us defd c k rest =>
    (us.all fun u => T.var.lookup u.1 == some S.idxTy && F.defOk u.1) &&
      decide (us.map Prod.fst).Nodup &&
      (defd.all fun d => Exp.isIdxList d.2 &&
        Exp.rdOkList (defd ++ usFacts cur us ++ F) cur d.2 &&
        Exp.tyList T d.2 == List.replicate d.2.length (some S.idxTy)) &&
      c.rdOk (defd ++ usFacts cur us ++ F) cur && c.ty? T == some S.boolTy &&
      k.wfB cur (defd ++ usFacts cur us ++ F) && Branches.wfB cur F rest

end

mutual

/-- **Well-formedness of a body**, the declarative form of `Body.wfB`. -/
def Body.WF (cur : List RepIdx) (F : Facts S) : Body S Imp → Prop
  | .ret ms s =>
    Exp.rdOkList F cur ms = true ∧ (∀ o ∈ Exp.tyList T ms, o.isSome) ∧
      ∃ c, sc s = some c ∧ c.cur = cur ∧ ∀ f ∈ c.facts ++ c.arr, f ∈ F
  | .yield => True
  | .abort _ => True
  | .sample x t k =>
    T.var.lookup x = some t ∧ F.defOk x = true ∧ k.WF cur (defFact cur x :: F)
  | .assign x m k =>
    m.rdOk F cur = true ∧ (m.ty? T).isSome ∧ m.ty? T = T.var.lookup x ∧ F.defOk x = true ∧
      k.WF cur (defFact cur x :: F)
  | .letPat p m k₁ k₂ =>
    m.rdOk F cur = true ∧ p.rdOk F cur = true ∧ (m.ty? T).isSome ∧ p.ty? T = m.ty? T ∧
      p.vars.Nodup ∧ (∀ x ∈ p.vars, F.defOk x = true) ∧
      k₁.WF cur (varFacts cur p.vars ++ F) ∧ k₂.WF cur F
  | .setCell c m k =>
    m.rdOk F cur = true ∧ (m.ty? T).isSome ∧ T.cell.lookup c = m.ty? T ∧ k.WF cur F
  | .ite c k₁ k₂ =>
    c.rdOk F cur = true ∧ c.ty? T = some S.boolTy ∧ k₁.WF cur F ∧ k₂.WF cur F
  | .find bs k => Branches.WF cur F bs ∧ k.WF cur F
  | .event _ ms k =>
    Exp.rdOkList F cur ms = true ∧ (∀ o ∈ Exp.tyList T ms, o.isSome) ∧ k.WF cur F
  | .insert t ms k =>
    Exp.rdOkList F cur ms = true ∧ Exp.tyList T ms = (S.tblTy t).map some ∧ k.WF cur F
  | .get t ps c k₁ k₂ =>
    Pat.rdOkList F cur ps = true ∧ Pat.tyList T ps = (S.tblTy t).map some ∧
      (Pat.varsList ps).Nodup ∧ (∀ x ∈ Pat.varsList ps, F.defOk x = true) ∧
      c.rdOk (varFacts cur (Pat.varsList ps) ++ F) cur = true ∧ c.ty? T = some S.boolTy ∧
      k₁.WF cur (varFacts cur (Pat.varsList ps) ++ F) ∧ k₂.WF cur F
  | .call xs q ms k =>
    Exp.rdOkList F cur ms = true ∧ Exp.tyList T ms = (Imp.argTy q).map some ∧
      xs.map (fun x => T.var.lookup x) = (Imp.resTy q).map some ∧ xs.Nodup ∧
      (∀ x ∈ xs, F.defOk x = true) ∧
      k.WF cur (varFacts cur xs ++ F)
  | .hybrid i _ b₁ b₀ => i ∈ cur ∧ b₁.WF cur F ∧ b₀.WF cur F

/-- Well-formedness of the branches of a `find`, the declarative form of `Branches.wfB`. -/
def Branches.WF (cur : List RepIdx) (F : Facts S) : Branches S Imp → Prop
  | .nil => True
  | .cons us defd c k rest =>
    (∀ u ∈ us, T.var.lookup u.1 = some S.idxTy ∧ F.defOk u.1 = true) ∧
      (us.map Prod.fst).Nodup ∧
      (∀ d ∈ defd, Exp.isIdxList d.2 = true ∧
        Exp.rdOkList (defd ++ usFacts cur us ++ F) cur d.2 = true ∧
        Exp.tyList T d.2 = List.replicate d.2.length (some S.idxTy)) ∧
      c.rdOk (defd ++ usFacts cur us ++ F) cur = true ∧ c.ty? T = some S.boolTy ∧
      k.WF cur (defd ++ usFacts cur us ++ F) ∧ Branches.WF cur F rest

end

mutual

/-- Soundness of the check of a body. -/
theorem Body.wf_of_wfB : ∀ (b : Body S Imp) (cur : List RepIdx) (F : Facts S),
    b.wfB T sc cur F = true → b.WF T sc cur F
  | .ret ms s, cur, F, h => by
    simp only [Body.wfB, Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨h.1.1, h.1.2, ?_⟩
    revert h
    cases sc s with
    | none => simp
    | some c => simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]; grind
  | .yield, _, _, _ => trivial
  | .abort _, _, _, _ => trivial
  | .sample x t k, cur, F, h => by
    simp only [Body.wfB, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1, h.1.2, Body.wf_of_wfB k _ _ h.2⟩
  | .assign x m k, cur, F, h => by
    simp only [Body.wfB, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, Body.wf_of_wfB k _ _ h.2⟩
  | .letPat p m k₁ k₂, cur, F, h => by
    simp only [Body.wfB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.all_eq_true] at h
    exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2,
      Body.wf_of_wfB k₁ _ _ h.1.2, Body.wf_of_wfB k₂ _ _ h.2⟩
  | .setCell c m k, cur, F, h => by
    simp only [Body.wfB, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, Body.wf_of_wfB k _ _ h.2⟩
  | .ite c k₁ k₂, cur, F, h => by
    simp only [Body.wfB, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, Body.wf_of_wfB k₁ _ _ h.1.2, Body.wf_of_wfB k₂ _ _ h.2⟩
  | .find bs k, cur, F, h => by
    simp only [Body.wfB, Bool.and_eq_true] at h
    exact ⟨Branches.wf_of_wfB bs _ _ h.1, Body.wf_of_wfB k _ _ h.2⟩
  | .event e ms k, cur, F, h => by
    simp only [Body.wfB, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨h.1.1, h.1.2, Body.wf_of_wfB k _ _ h.2⟩
  | .insert t ms k, cur, F, h => by
    simp only [Body.wfB, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1, h.1.2, Body.wf_of_wfB k _ _ h.2⟩
  | .get t ps c k₁ k₂, cur, F, h => by
    simp only [Body.wfB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.all_eq_true] at h
    exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2,
      Body.wf_of_wfB k₁ _ _ h.1.2, Body.wf_of_wfB k₂ _ _ h.2⟩
  | .call xs q ms k, cur, F, h => by
    simp only [Body.wfB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.all_eq_true] at h
    exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, Body.wf_of_wfB k _ _ h.2⟩
  | .hybrid i n b₁ b₀, cur, F, h => by
    simp only [Body.wfB, Bool.and_eq_true, List.contains_iff_mem] at h
    exact ⟨h.1.1, Body.wf_of_wfB b₁ _ _ h.1.2, Body.wf_of_wfB b₀ _ _ h.2⟩

/-- Soundness of the check of the branches of a `find`. -/
theorem Branches.wf_of_wfB : ∀ (bs : Branches S Imp) (cur : List RepIdx) (F : Facts S),
    bs.wfB T sc cur F = true → bs.WF T sc cur F
  | .nil, _, _, _ => trivial
  | .cons us defd c k rest, cur, F, h => by
    simp only [Branches.wfB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.all_eq_true] at h
    exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, fun d hd => and_assoc.mp (h.1.1.1.1.2 d hd),
      h.1.1.1.2, h.1.1.2, Body.wf_of_wfB k _ _ h.1.2, Branches.wf_of_wfB rest _ _ h.2⟩

end

/-- The check of an oracle set: a replication index is not already in scope, and a declaration
has typed, distinct arguments whose facts hold in its body, and a guard of Boolean terms whose
reads are facts or arguments, as the condition of an `if` after the arguments. -/
def OSet.wfB (cur : List RepIdx) (F : Facts S) : OSet S Imp I → Bool
  | .nil => true
  | .par Q₁ Q₂ => Q₁.wfB cur F && Q₂.wfB cur F
  | .repl i _ Q => !cur.contains i && Q.wfB (cur ++ [i]) F
  | .decl _ xs b g =>
    (xs.all fun x => T.var.lookup x.1 == some x.2 && F.defOk x.1) &&
      decide (xs.map Prod.fst).Nodup && b.wfB T sc cur (varFacts cur (xs.map Prod.fst) ++ F) &&
      g.all fun c => c.rdOk (varFacts cur (xs.map Prod.fst) ++ F) cur && c.ty? T == some S.boolTy

/-- Well-formedness of an oracle set, the declarative form of `OSet.wfB`. -/
def OSet.WF (cur : List RepIdx) (F : Facts S) : OSet S Imp I → Prop
  | .nil => True
  | .par Q₁ Q₂ => Q₁.WF cur F ∧ Q₂.WF cur F
  | .repl i _ Q => i ∉ cur ∧ Q.WF (cur ++ [i]) F
  | .decl _ xs b g =>
    (∀ x ∈ xs, T.var.lookup x.1 = some x.2 ∧ F.defOk x.1 = true) ∧ (xs.map Prod.fst).Nodup ∧
      b.WF T sc cur (varFacts cur (xs.map Prod.fst) ++ F) ∧
      ∀ c ∈ g, c.rdOk (varFacts cur (xs.map Prod.fst) ++ F) cur = true ∧
        c.ty? T = some S.boolTy

/-- Soundness of the check of an oracle set. -/
theorem OSet.wf_of_wfB : ∀ (Q : OSet S Imp I) (cur : List RepIdx) (F : Facts S),
    Q.wfB T sc cur F = true → Q.WF T sc cur F
  | .nil, _, _, _ => trivial
  | .par Q₁ Q₂, cur, F, h => by
    simp only [OSet.wfB, Bool.and_eq_true] at h
    exact ⟨OSet.wf_of_wfB Q₁ _ _ h.1, OSet.wf_of_wfB Q₂ _ _ h.2⟩
  | .repl i n Q, cur, F, h => by
    simp only [OSet.wfB, Bool.and_eq_true] at h
    exact ⟨by simpa using h.1, OSet.wf_of_wfB Q _ _ h.2⟩
  | .decl o xs b g, cur, F, h => by
    simp only [OSet.wfB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.all_eq_true] at h
    exact ⟨h.1.1.1, h.1.1.2, Body.wf_of_wfB T sc b _ _ h.1.2, h.2⟩

end Check

/-! ## Site contexts, types and definitions of a package -/

mutual

/-- The static contexts at the returns of a body, with their sites. -/
def Body.retCtxs (cur : List RepIdx) (F : Facts S) : Body S Imp → List (Site × Ctx S)
  | .ret _ s => [(s, { cur, facts := F })]
  | .yield | .abort _ => []
  | .sample x _ k | .assign x _ k => k.retCtxs cur (defFact cur x :: F)
  | .letPat p _ k₁ k₂ => k₁.retCtxs cur (varFacts cur p.vars ++ F) ++ k₂.retCtxs cur F
  | .setCell _ _ k | .event _ _ k | .insert _ _ k => k.retCtxs cur F
  | .ite _ k₁ k₂ | .hybrid _ _ k₁ k₂ => k₁.retCtxs cur F ++ k₂.retCtxs cur F
  | .find bs k => Branches.retCtxs cur F bs ++ k.retCtxs cur F
  | .get _ ps _ k₁ k₂ =>
    k₁.retCtxs cur (varFacts cur (Pat.varsList ps) ++ F) ++ k₂.retCtxs cur F
  | .call xs _ _ k => k.retCtxs cur (varFacts cur xs ++ F)

/-- The static contexts at the returns of the branches of a `find`. -/
def Branches.retCtxs (cur : List RepIdx) (F : Facts S) : Branches S Imp → List (Site × Ctx S)
  | .nil => []
  | .cons us defd _ k rest =>
    k.retCtxs cur (defd ++ usFacts cur us ++ F) ++ Branches.retCtxs cur F rest

end

/-- The static contexts at the returns of the bodies of an oracle set. -/
def OSet.retCtxs (cur : List RepIdx) (F : Facts S) : OSet S Imp I → List (Site × Ctx S)
  | .nil => []
  | .par Q₁ Q₂ => Q₁.retCtxs cur F ++ Q₂.retCtxs cur F
  | .repl i _ Q => Q.retCtxs (cur ++ [i]) F
  | .decl _ xs b _ => b.retCtxs cur (varFacts cur (xs.map Prod.fst) ++ F)

/-- The context of a site from the contexts of returns `L`: the indices of its first return,
the facts of that return over replication indices in scope that hold at every return of the
site in `L`, and, as `arr`, the other facts of that return that hold at every return of the site
and are closed together with them (`Facts.closedPart`, as many rounds as facts; none if the
result is not closed). -/
def siteCtxOf (L : List (Site × Ctx S)) (s : Site) : Option (Ctx S) :=
  (L.find? (·.1 == s)).map fun e =>
    let rep := e.2.facts.filter fun f => f.2.all (Exp.repIn e.2.cur) &&
      L.all fun e' => e'.1 != s || decide (f ∈ e'.2.facts)
    let A := Facts.closedPart e.2.cur rep e.2.facts.length
      (e.2.facts.filter fun f => !f.2.all (Exp.repIn e.2.cur) &&
        L.all fun e' => e'.1 != s || decide (f ∈ e'.2.facts))
    { cur := e.2.cur, facts := rep, arr := if Facts.closedB (rep ++ A) e.2.cur then A else [] }

/-- The facts of the draws of the first activation of a package. -/
def Pkg.initFacts (P : Pkg S Imp I) : Facts S := varFacts [] (P.init.map Prod.fst)

/-- The contexts of the returns of a package: those of its initial oracle set, then those of
the oracle set of each site under the context of the site found so far. -/
def Pkg.retCtxs (P : Pkg S Imp I) : List (Site × Ctx S) :=
  P.sites.foldl (fun L e => match siteCtxOf L e.1 with
    | some c => L ++ e.2.retCtxs c.cur (c.facts ++ c.arr)
    | none => L) (P.oracles.retCtxs [] P.initFacts)

/-- The context of a site of a package. A return to a site without an oracle set in the package
makes nothing available. -/
def Pkg.siteCtx (P : Pkg S Imp I) (s : Site) : Option (Ctx S) := siteCtxOf P.retCtxs s

/-- The facts of a site context have replication indices in scope as indices. -/
theorem siteCtxOf_repIn (L : List (Site × Ctx S)) (s : Site) (c : Ctx S)
    (h : siteCtxOf L s = some c) : ∀ f ∈ c.facts, ∀ t ∈ f.2, t.repIn c.cur = true := by
  unfold siteCtxOf at h
  obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.1 h
  intro f hf t ht
  simp only [List.mem_filter, Bool.and_eq_true, List.all_eq_true] at hf
  exact hf.2.1 t ht

/-- The facts of a site context of a package have replication indices in scope as indices. -/
theorem Pkg.siteCtx_repIn (P : Pkg S Imp I) (s : Site) (c : Ctx S) (h : P.siteCtx s = some c) :
    ∀ f ∈ c.facts, ∀ t ∈ f.2, t.repIn c.cur = true :=
  siteCtxOf_repIn _ _ _ h

/-- The facts of a site context, with its facts over array reads, are closed. -/
theorem siteCtxOf_closed (L : List (Site × Ctx S)) (s : Site) (c : Ctx S)
    (h : siteCtxOf L s = some c) : Facts.Closed (c.facts ++ c.arr) c.cur := by
  have hrep := siteCtxOf_repIn L s c h
  unfold siteCtxOf at h
  obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.1 h
  dsimp only at hrep ⊢
  split
  · exact Facts.closed_of_closedB (by assumption)
  · rw [List.append_nil]
    exact Facts.closed_of_repIn hrep

/-- The facts over array reads of a site context are not all over replication indices in
scope. -/
theorem siteCtxOf_arr (L : List (Site × Ctx S)) (s : Site) (c : Ctx S)
    (h : siteCtxOf L s = some c) : ∀ f ∈ c.arr, f.2.all (Exp.repIn c.cur) = false := by
  unfold siteCtxOf at h
  obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.1 h
  intro f hf
  dsimp only at hf ⊢
  split at hf
  · have h2 := (List.mem_filter.1 (Facts.closedPart_subset _ _ _ _ f hf)).2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
    exact h2.1
  · cases hf

/-- The facts over array reads of a site context of a package read an array in an index. -/
theorem Pkg.siteCtx_arr_not_idx (P : Pkg S Imp I) {s : Site} {c : Ctx S}
    (h : P.siteCtx s = some c) : ∀ f ∈ c.arr, ¬ ∀ t ∈ f.2, ∃ i, t = Exp.idx i := by
  intro f hf hi
  have h1 := siteCtxOf_arr _ _ _ h f hf
  rw [Exp.all_repIn_of_rdOkList _ ((siteCtxOf_closed _ _ _ h) f (List.mem_append_right _ hf)).2
    hi] at h1
  cases h1

mutual

/-- The binders of a body with their types; an assigned variable has the type of its term in
`T`, and a variable bound by a pattern its declared type. -/
def Body.binderTys (T : TyEnv S) : Body S Imp → List (Var × Option S.Ty)
  | .ret .. | .yield | .abort _ => []
  | .sample x t k => (x, some t) :: k.binderTys T
  | .assign x m k => (x, m.ty? T) :: k.binderTys T
  | .letPat p _ k₁ k₂ => p.varTys.map (fun b => (b.1, some b.2)) ++
      k₁.binderTys T ++ k₂.binderTys T
  | .setCell _ _ k | .event _ _ k | .insert _ _ k => k.binderTys T
  | .ite _ k₁ k₂ | .hybrid _ _ k₁ k₂ => k₁.binderTys T ++ k₂.binderTys T
  | .find bs k => Branches.binderTys T bs ++ k.binderTys T
  | .get _ ps _ k₁ k₂ => (Pat.varTysList ps).map (fun b => (b.1, some b.2)) ++
      k₁.binderTys T ++ k₂.binderTys T
  | .call xs q _ k => (xs.zip ((Imp.resTy q).map some)) ++ k.binderTys T

/-- The binders of the branches of a `find` with their types. -/
def Branches.binderTys (T : TyEnv S) : Branches S Imp → List (Var × Option S.Ty)
  | .nil => []
  | .cons us _ _ k rest =>
    us.map (fun u => (u.1, some S.idxTy)) ++ k.binderTys T ++ Branches.binderTys T rest

end

/-- The types of the cells of a package. -/
def Pkg.cellTys (P : Pkg S Imp I) : List (CellId × S.Ty) := P.cells.map fun c => (c.1, c.2.1)

/-- The binders of a package with their types under `T`: its draws, the arguments and binders
of its declarations. -/
def Pkg.binderTys (P : Pkg S Imp I) (T : TyEnv S) : List (Var × Option S.Ty) :=
  P.init.map (fun x => (x.1, some x.2)) ++
    P.decls.flatMap fun d => d.2.1.map (fun x => (x.1, some x.2)) ++ d.2.2.binderTys T

/-- The types of the variables after `n` rounds of inference, each round typing assignments
with the types of the previous one. -/
def Pkg.tyIter (P : Pkg S Imp I) : ℕ → List (Var × S.Ty)
  | 0 => []
  | n + 1 => (P.binderTys ⟨P.tyIter n, P.cellTys⟩).filterMap fun b => b.2.map (b.1, ·)

/-- The types of a package: its variables after as many rounds of inference as binders, and its
cells. -/
def Pkg.tyEnv (P : Pkg S Imp I) : TyEnv S :=
  ⟨P.tyIter ((P.binderTys ⟨[], []⟩).length + 1), P.cellTys⟩

/-! ## Definitions at exclusive sites

CryptoVerif lets a variable be defined at several places of a game when at most one of them
runs per replication index: the branches of one body, and the oracles that the returns of
different branches of one body make available (an `expand` of a test copies the continuation of
the test into both branches, with its oracles). The check of packages states this on the *shape*
of the declarations: for each declaration of the package, the site whose oracle set declares it
(none for the initial oracle set), the variables it defines and the sites its body returns to.

A run of a body ends at one `return`, so the oracle sets of two different sites returned to by
the same body, and only by it, are not both made available by one call of that body. The
*path* of a declaration lists the steps `(p, t)` from it up to the initial oracle set: `t` is the
site declaring the current declaration and `p` the position of the only declaration returning
to `t`. Two declarations are *exclusive* when their paths fork at a body: they contain steps
`(p, t)` and `(p, t')` with `t ≠ t'`. Distinct declarations of a package that define a common
variable must be exclusive, and no declaration defines a drawn variable. -/

/-- The shape of a declaration: the variables it defines (its arguments and the definitions of
its body) and the sites its body returns to. -/
def declShape (d : I.Orc × List (Var × S.Ty) × Body S Imp) : List Var × List Site :=
  (d.2.1.map Prod.fst ++ d.2.2.defs, d.2.2.retSites)

/-- The shapes of the declarations of a package, in the order of `Pkg.decls`, each with the site
whose oracle set declares it (`none` for the initial oracle set). -/
def Pkg.shapes (P : Pkg S Imp I) : List (Option Site × List Var × List Site) :=
  P.oracles.decls.map (fun d => (none, declShape d)) ++
    P.sites.flatMap fun e => e.2.decls.map fun d => (some e.1, declShape d)

/-- The position in `L` of the declaration returning to the site `t`, when exactly one does. -/
def shapeParent (L : List (Option Site × List Var × List Site)) (t : Site) : Option ℕ :=
  match L.zipIdx.filter (fun a => a.1.2.2.contains t) with
  | [a] => some a.2
  | _ => none

/-- The path of the declaration at position `k` of `L` with `n` steps of fuel: the steps
`(p, t)` from it upwards, `t` the site declaring the current declaration and `p` the position of
the only declaration returning to `t`. It stops at the initial oracle set, at a site returned to
by no or several declarations, and when the fuel runs out. -/
def shapePath (L : List (Option Site × List Var × List Site)) : ℕ → ℕ → List (ℕ × Site)
  | 0, _ => []
  | n + 1, k =>
    match L[k]? with
    | some (some t, _) =>
      match shapeParent L t with
      | some p => (p, t) :: shapePath L n p
      | none => []
    | _ => []

/-- Two paths fork at a body: they contain steps from one declaration to two different sites. -/
def pathsForkB (π π' : List (ℕ × Site)) : Bool :=
  π.any fun a => π'.any fun b => a.1 == b.1 && a.2 != b.2

/-- **The check of definitions at exclusive sites** of the declaration shapes `L`, against the
drawn variables `X`: no declaration defines a variable of `X`, and two declarations defining a
common variable have paths (with as much fuel as declarations) that fork at a body. -/
def shapesOkB (L : List (Option Site × List Var × List Site)) (X : List Var) : Bool :=
  (L.all fun a => a.2.1.all fun y => !X.contains y) &&
    L.zipIdx.all fun a => L.zipIdx.all fun b =>
      !decide (a.2 < b.2) || pathsForkB (shapePath L L.length a.2) (shapePath L L.length b.2) ||
        a.1.2.1.all fun y => !b.1.2.1.contains y

/-- The path of a declaration of a package, by its position in `Pkg.decls`. -/
def Pkg.declPath (P : Pkg S Imp I) (k : ℕ) : List (ℕ × Site) :=
  shapePath P.shapes P.shapes.length k

/-- **Exclusive declarations**: the declarations at positions `k` and `l` of a package lie under
two different sites returned to by one body, and only by it, so that one call of that body makes
at most one of them available. -/
def Pkg.Excl (P : Pkg S Imp I) (k l : ℕ) : Prop :=
  ∃ a ∈ P.declPath k, ∃ b ∈ P.declPath l, a.1 = b.1 ∧ a.2 ≠ b.2

/-- **Definitions at exclusive sites**, the declarative form of the second conjunct of
`shapesOkB`: two declarations of a package that define a common variable are exclusive. -/
def Pkg.DefsApart (P : Pkg S Imp I) : Prop :=
  ∀ a ∈ P.shapes.zipIdx, ∀ b ∈ P.shapes.zipIdx, a.2 < b.2 →
    (∃ y ∈ a.1.2.1, y ∈ b.1.2.1) → P.Excl a.2 b.2

/-- Every declaration of a package has its shape among the shapes of the package. -/
theorem Pkg.exists_shape_of_mem_decls (P : Pkg S Imp I) {d : I.Orc × List (Var × S.Ty) × Body S Imp}
    (hd : d ∈ P.decls) : ∃ t, (t, declShape d) ∈ P.shapes := by
  simp only [Pkg.decls, List.mem_append, List.mem_flatMap] at hd
  rcases hd with hd | ⟨e, he, hd⟩
  · exact ⟨none, List.mem_append_left _ (List.mem_map_of_mem (f := fun d => (none, declShape d)) hd)⟩
  · exact ⟨some e.1, List.mem_append_right _ (List.mem_flatMap.2
      ⟨e, he, List.mem_map_of_mem (f := fun d => (some e.1, declShape d)) hd⟩)⟩

/-- The check of definitions at exclusive sites of a package is sound: no declaration defines a
drawn variable, and the definitions are apart. -/
theorem Pkg.shapesOk_sound (P : Pkg S Imp I) (h : shapesOkB P.shapes (P.init.map Prod.fst) = true) :
    (∀ a ∈ P.shapes, ∀ y ∈ a.2.1, y ∉ P.init.map Prod.fst) ∧ P.DefsApart := by
  simp only [shapesOkB, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun a ha y hy hX => ?_, fun a ha b hb hab ⟨y, hya, hyb⟩ => ?_⟩
  · have := h.1 a ha y hy
    simp [hX] at this
  · have := h.2 a ha b hb
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.all_eq_true] at this
    rcases this with (h1 | h1) | h1
    · exact absurd hab h1
    · simp only [pathsForkB, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1
      obtain ⟨x, hx, z, hz, e1, e2⟩ := h1
      exact ⟨x, hx, z, hz, e1, e2⟩
    · have := h1 y hya
      simp [hyb] at this

/-! ## The check of packages -/

/-- **The check of a package**: typed, distinct draws; cells with closed typed initial values;
distinct sites; no declaration defining a drawn variable, and declarations defining a common
variable exclusive (`shapesOkB`); the initial oracle set
checked under the facts of the draws; and the oracle set of each site checked under the context
of the site, whose indices are distinct and whose facts have replication indices in scope as
indices, with its facts and its closed facts over array reads (`Ctx.arr`); the types are read
from the type environment `T`. -/
def Pkg.wfBWith (P : Pkg S Imp I) (T : TyEnv S) : Bool :=
  (P.init.all fun x => T.var.lookup x.1 == some x.2) &&
    decide (P.init.map Prod.fst).Nodup &&
    (P.cells.all fun c => c.2.2.rdOk [] [] && c.2.2.ty? T == some c.2.1) &&
    decide (P.sites.map Prod.fst).Nodup && shapesOkB P.shapes (P.init.map Prod.fst) &&
    P.oracles.wfB T P.siteCtx [] P.initFacts &&
    P.sites.all fun e => match P.siteCtx e.1 with
      | some c => decide c.cur.Nodup && (c.facts.all fun f => f.2.all (Exp.repIn c.cur)) &&
          e.2.wfB T P.siteCtx c.cur (c.facts ++ c.arr)
      | none => false

/-- **The check of a package** (`Pkg.wfBWith`) at its type environment `Pkg.tyEnv`, passed as an
argument so that compiled code evaluates it once. -/
def Pkg.wfB (P : Pkg S Imp I) : Bool := P.wfBWith P.tyEnv

/-- **Well-formedness of a package**, the declarative form of `Pkg.wfB`. -/
structure Pkg.WF (P : Pkg S Imp I) : Prop where
  /-- The draws have their types. -/
  initTy : ∀ x ∈ P.init, P.tyEnv.var.lookup x.1 = some x.2
  /-- The draws are distinct. -/
  initNodup : (P.init.map Prod.fst).Nodup
  /-- The initial values of the cells read nothing and have the types of the cells. -/
  cells : ∀ c ∈ P.cells, c.2.2.rdOk [] [] = true ∧ c.2.2.ty? P.tyEnv = some c.2.1
  /-- The sites are distinct. -/
  sitesNodup : (P.sites.map Prod.fst).Nodup
  /-- No declaration defines a drawn variable. -/
  initApart : ∀ a ∈ P.shapes, ∀ y ∈ a.2.1, y ∉ P.init.map Prod.fst
  /-- Declarations defining a common variable are exclusive. -/
  defsApart : P.DefsApart
  /-- The initial oracle set is well-formed under the facts of the draws. -/
  oracles : P.oracles.WF P.tyEnv P.siteCtx [] P.initFacts
  /-- The oracle set of each site is well-formed under the context of the site, its facts and
  its closed facts over array reads. -/
  sites : ∀ e ∈ P.sites, ∃ c, P.siteCtx e.1 = some c ∧ c.cur.Nodup ∧
    (∀ f ∈ c.facts, ∀ m ∈ f.2, m.repIn c.cur = true) ∧
    e.2.WF P.tyEnv P.siteCtx c.cur (c.facts ++ c.arr)

/-- **Soundness of the check of a package.** -/
theorem Pkg.wfB_sound (P : Pkg S Imp I) (h : P.wfB = true) : P.WF := by
  simp only [Pkg.wfB, Pkg.wfBWith, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at h
  refine ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, (P.shapesOk_sound h.1.1.2).1,
    (P.shapesOk_sound h.1.1.2).2, OSet.wf_of_wfB _ _ _ _ _ h.1.2, fun e he => ?_⟩
  have h2 := h.2 e he
  revert h2
  cases P.siteCtx e.1 with
  | none => simp
  | some c =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact fun h2 => ⟨c, rfl, h2.1.1, h2.1.2, OSet.wf_of_wfB _ _ _ _ _ h2.2⟩

variable (ρ : ParamVal)

/-! ## Facts and definedness -/

/-- The facts `F` hold at a memory and indices: each of their array reads is defined. -/
def Facts.Hold (m : Mem S) (ι : IdxEnv) (F : Facts S) : Prop :=
  ∀ f ∈ F, (m.env ι).defd f.1 (Exp.evalList (m.env ι) f.2) = true

/-- The facts `F` have index expressions as indices. -/
def Facts.IsIdx (F : Facts S) : Prop := ∀ f ∈ F, Exp.isIdxList f.2 = true

mutual

/-- Every array read of a term, outside the tests `isDef`, is defined in the environment. -/
def Exp.Defd (e : ExpEnv S) : Exp S → Prop
  | .var x ix => Exp.DefdList e ix ∧ e.defd x (Exp.evalList e ix) = true
  | .idx _ => True
  | .cell _ => True
  | .isDef _ ix => Exp.DefdList e ix
  | .app _ args => Exp.DefdList e args

/-- `Exp.Defd` on every term of a list. -/
def Exp.DefdList (e : ExpEnv S) : List (Exp S) → Prop
  | [] => True
  | m :: ms => m.Defd e ∧ Exp.DefdList e ms

end

section Facts

variable {m : Mem S} {ι : IdxEnv} {F : Facts S}

mutual

/-- A term whose reads are facts has its reads defined where the facts hold. -/
theorem Exp.defd_of_rdOk (cur : List RepIdx) (hF : Facts.Hold m ι F) :
    ∀ e : Exp S, e.rdOk F cur = true → e.Defd (m.env ι)
  | .var x ix, h => by
    simp only [Exp.rdOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨Exp.defdList_of_rdOk cur hF ix h.2, hF _ h.1.1⟩
  | .idx _, _ => trivial
  | .cell _, _ => trivial
  | .isDef _ ix, h => by
    simp only [Exp.rdOk, Bool.and_eq_true] at h
    exact Exp.defdList_of_rdOk cur hF ix h.2
  | .app _ args, h => Exp.defdList_of_rdOk cur hF args h

/-- `Exp.defd_of_rdOk` on lists of terms. -/
theorem Exp.defdList_of_rdOk (cur : List RepIdx) (hF : Facts.Hold m ι F) :
    ∀ ms : List (Exp S), Exp.rdOkList F cur ms = true → Exp.DefdList (m.env ι) ms
  | [], _ => trivial
  | e :: ms, h => by
    simp only [Exp.rdOkList, Bool.and_eq_true] at h
    exact ⟨Exp.defd_of_rdOk cur hF e h.1, Exp.defdList_of_rdOk cur hF ms h.2⟩

end

mutual

/-- An index expression evaluates equally at environments that agree on the arrays and the
replication indices, whatever the cells. -/
theorem Exp.eval_of_isIdx {e e' : ExpEnv S} (hr : e.read = e'.read) (hd : e.defd = e'.defd)
    (hi : e.idx = e'.idx) : ∀ t : Exp S, t.isIdx = true → t.eval e = t.eval e'
  | .var x ix, h => by
    rw [Exp.eval, Exp.eval, Exp.evalList_of_isIdx hr hd hi ix h, hr]
  | .idx i, _ => by rw [Exp.eval, Exp.eval, hi]
  | .cell _, h => by simp [Exp.isIdx] at h
  | .isDef _ _, h => by simp [Exp.isIdx] at h
  | .app _ _, h => by simp [Exp.isIdx] at h

/-- `Exp.eval_of_isIdx` on lists of terms. -/
theorem Exp.evalList_of_isIdx {e e' : ExpEnv S} (hr : e.read = e'.read) (hd : e.defd = e'.defd)
    (hi : e.idx = e'.idx) : ∀ ts : List (Exp S), Exp.isIdxList ts = true →
    Exp.evalList e ts = Exp.evalList e' ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Exp.isIdxList, Bool.and_eq_true] at h
    rw [Exp.evalList, Exp.evalList, Exp.eval_of_isIdx hr hd hi t h.1,
      Exp.evalList_of_isIdx hr hd hi ts h.2]

end

/-- Facts with index expressions as indices hold at a memory with the same arrays. -/
theorem Facts.Hold.of_arr_eq {m' : Mem S} (hF : Facts.Hold m ι F) (hI : Facts.IsIdx F)
    (h : m'.arr = m.arr) : Facts.Hold m' ι F := by
  intro f hf
  have he : Exp.evalList (m'.env ι) f.2 = Exp.evalList (m.env ι) f.2 :=
    Exp.evalList_of_isIdx (e := m'.env ι) (e' := m.env ι) (by funext x vs; simp [Mem.env, h])
      (by funext x vs; simp [Mem.env, h]) rfl f.2 (hI f hf)
  have hd : (m'.env ι).defd = (m.env ι).defd := by funext x vs; simp [Mem.env, h]
  rw [he, hd]
  exact hF f hf

/-- Facts hold after a write of variables they allow to define. -/
theorem Facts.Hold.write (hF : Facts.Hold m ι F) (ĩ : List ℕ) (bs : List (Var × Val S))
    (hbs : ∀ b ∈ bs, F.defOk b.1 = true) : Facts.Hold (m.write ĩ bs) ι F := by
  intro f hf
  have hocc : ∀ x, Exp.occursList x f.2 = true → x ∉ bs.map Prod.fst := by
    intro x hx hmem
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hmem
    have := hbs b hb
    simp only [Facts.defOk, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
      Bool.not_eq_true'] at this
    rw [(this f hf).2] at hx
    cases hx
  have he : Exp.evalList ((m.write ĩ bs).env ι) f.2 = Exp.evalList (m.env ι) f.2 := by
    refine Exp.evalList_congr (e := (m.write ĩ bs).env ι) (e' := m.env ι) rfl
      (by simp [Mem.env]) f.2 fun x hx => ?_
    have hw : (m.write ĩ bs).arr x = m.arr x :=
      funext fun w => Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl (hocc x hx))
    exact ⟨by funext vs; simp [Mem.env, hw], by funext vs; simp [Mem.env, hw]⟩
  rw [he]
  exact Mem.write_isSome _ _ _ _ _ (hF f hf)

/-- Facts hold for a subset of facts that hold. -/
theorem Facts.Hold.mono {G : Facts S} (hF : Facts.Hold m ι F) (h : ∀ f ∈ G, f ∈ F) :
    Facts.Hold m ι G := fun f hf => hF f (h f hf)

/-- Facts of a concatenation. -/
theorem Facts.hold_append {G : Facts S} :
    Facts.Hold m ι (G ++ F) ↔ Facts.Hold m ι G ∧ Facts.Hold m ι F := by
  simp only [Facts.Hold, List.mem_append]
  grind

/-- The facts of the variables of a write at the current indices hold after it. -/
theorem Facts.hold_varFacts (hι : (ι.map Prod.fst).Nodup) (bs : List (Var × Val S))
    (xs : List Var) (hxs : ∀ x ∈ xs, x ∈ bs.map Prod.fst) :
    Facts.Hold (m.write ι.vals bs) ι (varFacts (ι.map Prod.fst) xs) := by
  intro f hf
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hf
  simp only [defFact, Mem.env]
  have := evalList_map_idx (m := m.write ι.vals bs) (ι := ι) (ι.map Prod.fst)
  simp only [Mem.env] at this
  rw [this, IdxEnv.map_get ι hι]
  exact Mem.write_isSome_of_mem _ _ _ _ (hxs x hx)

/-- The facts of a list of definitions under the indices of the scope have index expressions as
indices. -/
theorem Facts.isIdx_varFacts (cur : List RepIdx) (xs : List Var) :
    Facts.IsIdx (varFacts cur xs : Facts S) := by
  intro f hf
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hf
  simp only [defFact]
  clear hf
  induction cur with
  | nil => rfl
  | cons i cur ih => simpa [Exp.isIdxList, Exp.isIdx] using ih

/-- Facts with index expressions as indices, concatenated. -/
theorem Facts.isIdx_append {G : Facts S} (hG : Facts.IsIdx G) (hF : Facts.IsIdx F) :
    Facts.IsIdx (G ++ F) := by
  intro f hf
  rcases List.mem_append.1 hf with h | h
  · exact hG f h
  · exact hF f h

end Facts

/-! ## Defined before use -/

/-- The terms an effect reads have their reads defined. -/
def CvOp.ReadsDefd : CvOp S Imp → HSt S → Prop
  | .read ms ι, s => Exp.DefdList (s.1.env ι) ms
  | _, _ => True

/-- An outcome of a call at the indices `ι` that returns at a site reaches a memory where the
facts of the site hold, those over replication indices and those over array reads, and the site
has the indices of `ι`. -/
def SiteHolds (sc : Site → Option (Ctx S)) (ι : IdxEnv) (o : Out S) (s : HSt S) : Prop :=
  ∀ n, o.2 = some n → ∃ c, sc n = some c ∧ c.cur = ι.map Prod.fst ∧
    Facts.Hold s.1 ι (c.facts ++ c.arr)

/-- The facts of `F` outside `A`. -/
def Facts.outside (A F : Facts S) : Facts S := F.filter fun f => decide (f ∉ A)

/-- An outcome of a call at the indices `ι` that returns at a site reaches a memory where the
facts of the site outside `A` hold, and the site has the indices of `ι`. -/
def SiteHoldsOn (A : Facts S) (sc : Site → Option (Ctx S)) (ι : IdxEnv) (o : Out S)
    (s : HSt S) : Prop :=
  ∀ n, o.2 = some n → ∃ c, sc n = some c ∧ c.cur = ι.map Prod.fst ∧
    Facts.Hold s.1 ι (Facts.outside A (c.facts ++ c.arr))

theorem Facts.mem_outside {A F : Facts S} {f : Var × List (Exp S)} :
    f ∈ Facts.outside A F ↔ f ∈ F ∧ f ∉ A := by
  simp [Facts.outside]

@[simp] theorem Facts.outside_nil (F : Facts S) : Facts.outside [] F = F := by
  simp [Facts.outside]

theorem Facts.outside_append (A F G : Facts S) :
    Facts.outside A (F ++ G) = Facts.outside A F ++ Facts.outside A G :=
  List.filter_append ..

theorem Facts.outside_mono {A F G : Facts S} (h : ∀ f ∈ G, f ∈ F) :
    ∀ f ∈ Facts.outside A G, f ∈ Facts.outside A F := fun _ hf =>
  Facts.mem_outside.2 ⟨h _ (Facts.mem_outside.1 hf).1, (Facts.mem_outside.1 hf).2⟩

theorem Facts.isIdx_outside {A F : Facts S} (h : Facts.IsIdx F) : Facts.IsIdx (Facts.outside A F) :=
  fun f hf => h f (Facts.mem_outside.1 hf).1

theorem Facts.defOk_outside {A F : Facts S} {x : Var} (h : F.defOk x = true) :
    (Facts.outside A F).defOk x = true := by
  simp only [Facts.defOk, List.all_eq_true] at h ⊢
  exact fun f hf => h f (Facts.mem_outside.1 hf).1

/-- Facts outside `A` that hold, with the facts `A`, are facts that hold. -/
theorem Facts.Hold.of_outside {m : Mem S} {ι : IdxEnv} {A F : Facts S}
    (h : Facts.Hold m ι (Facts.outside A F)) (hA : Facts.Hold m ι A) : Facts.Hold m ι F := by
  intro f hf
  by_cases hfA : f ∈ A
  · exact hA f hfA
  · exact h f (Facts.mem_outside.2 ⟨hf, hfA⟩)

theorem siteHolds_of_on_nil {sc : Site → Option (Ctx S)} {ι : IdxEnv} {o : Out S} {s : HSt S}
    (h : SiteHoldsOn [] sc ι o s) : SiteHolds sc ι o s := by
  simpa [SiteHoldsOn, SiteHolds] using h

/-- The facts of the variables of a write at the current indices, and the facts that allow it,
hold after it. -/
theorem Facts.hold_write_varFacts {m : Mem S} {ι : IdxEnv} {F : Facts S}
    (hι : (ι.map Prod.fst).Nodup) (hF : Facts.Hold m ι F) (bs : List (Var × Val S))
    (xs : List Var) (hxs : ∀ x ∈ xs, x ∈ bs.map Prod.fst)
    (hok : ∀ b ∈ bs, F.defOk b.1 = true) :
    Facts.Hold (m.write ι.vals bs) ι (varFacts (ι.map Prod.fst) xs ++ F) :=
  Facts.hold_append.2 ⟨Facts.hold_varFacts hι bs xs hxs, hF.write _ bs hok⟩

/-- The facts outside `A` of the variables of a write at the current indices, and the facts
outside `A` that allow it, hold after it. -/
theorem Facts.hold_write_varFacts_outside {m : Mem S} {ι : IdxEnv} {A F : Facts S}
    (hι : (ι.map Prod.fst).Nodup) (hF : Facts.Hold m ι (Facts.outside A F))
    (bs : List (Var × Val S)) (xs : List Var) (hxs : ∀ x ∈ xs, x ∈ bs.map Prod.fst)
    (hok : ∀ b ∈ bs, F.defOk b.1 = true) :
    Facts.Hold (m.write ι.vals bs) ι (Facts.outside A (varFacts (ι.map Prod.fst) xs ++ F)) := by
  rw [Facts.outside_append]
  exact Facts.hold_append.2 ⟨(Facts.hold_varFacts hι bs xs hxs).mono
    fun f hf => (Facts.mem_outside.1 hf).1, hF.write _ bs fun b hb => Facts.defOk_outside (hok b hb)⟩

/-- The facts of the index variables of a `find` branch are the facts of their names. -/
theorem varFacts_map_fst (cur : List RepIdx) (us : List (Var × ParamId)) :
    varFacts cur (us.map Prod.fst) = (usFacts cur us : Facts S) := by
  unfold varFacts usFacts
  rw [List.map_map]
  rfl

mutual

/-- **Defined before use, outside a set of facts.** In a run of a well-formed body at indices
`ι`, from a memory where its facts outside `A` hold, every term read has its reads defined
whenever the facts `A` hold, and a `return` reaches a memory where the facts of its site outside
`A` hold. -/
theorem Body.lower_readsDefdOn (hImp : Imp.WellSized) (T : TyEnv S)
    (sc : Site → Option (Ctx S)) (ι : IdxEnv) (hι : (ι.map Prod.fst).Nodup) (A : Facts S) :
    ∀ (b : Body S Imp) (F : Facts S) (s : HSt S), b.WF T sc (ι.map Prod.fst) F →
    Facts.IsIdx F → Facts.Hold s.1 ι (Facts.outside A F) →
    Prog.Safe (memH ρ) (fun op s => Facts.Hold s.1 ι A → CvOp.ReadsDefd op s)
      (SiteHoldsOn A sc ι) (b.lower ρ ι) s
  | .ret ms n, F, s, hw, _, hF => by
    refine ⟨fun hA => Exp.defdList_of_rdOk _ (hF.of_outside hA) ms hw.1, fun r hr => ?_⟩
    obtain rfl := memH_read_eq ρ hr
    intro n' hn'
    cases hn'
    obtain ⟨c, hc, hcur, hsub⟩ := hw.2.2
    exact ⟨c, hc, hcur, hF.mono (Facts.outside_mono hsub)⟩
  | .yield, _, _, _, _, _ => by
    intro n h
    cases h
  | .abort _, _, _, _, _, _ => ⟨fun _ => trivial, fun _ _ n h => by cases h⟩
  | .sample x t k, F, s, hw, hI, hF => by
    refine ⟨fun _ => trivial, fun r hr => ⟨fun _ => trivial, fun r' hr' => ?_⟩⟩
    rw [memH_write_eq ρ hr', memH_sample_eq ρ hr]
    exact Body.lower_readsDefdOn hImp T sc ι hι A k _ _ hw.2.2
      (Facts.isIdx_append (Facts.isIdx_varFacts _ [x]) hI)
      (Facts.hold_write_varFacts_outside hι hF _ [x] (by simp) (by simpa using hw.2.1))
  | .assign x m k, F, s, hw, hI, hF => by
    refine ⟨fun hA => ⟨Exp.defd_of_rdOk _ (hF.of_outside hA) m hw.1, trivial⟩, fun r hr => ⟨fun _ => trivial, fun r' hr' => ?_⟩⟩
    obtain rfl := memH_read_eq ρ hr
    rw [memH_write_eq ρ hr']
    exact Body.lower_readsDefdOn hImp T sc ι hι A k _ _ hw.2.2.2.2
      (Facts.isIdx_append (Facts.isIdx_varFacts _ [x]) hI)
      (Facts.hold_write_varFacts_outside hι hF _ [x] (by simp) (by simpa using hw.2.2.2.1))
  | .letPat p m k₁ k₂, F, s, hw, hI, hF => by
    refine ⟨fun hA => ⟨Exp.defd_of_rdOk _ (hF.of_outside hA) m hw.1, trivial⟩, fun r hr => ⟨fun _ => trivial, fun r' hr' => ?_⟩⟩
    obtain rfl := memH_read_eq ρ hr
    obtain rfl := memH_matchPat_eq ρ hr'
    dsimp only
    split
    · rename_i bs hbs
      refine ⟨fun _ => trivial, fun r'' hr'' => ?_⟩
      rw [memH_write_eq ρ hr'']
      have hv := Pat.matchIn_vars _ p _ bs hbs
      exact Body.lower_readsDefdOn hImp T sc ι hι A k₁ _ _ hw.2.2.2.2.2.2.1
        (Facts.isIdx_append (Facts.isIdx_varFacts _ _) hI)
        (Facts.hold_write_varFacts_outside hι hF bs p.vars (fun x hx => by rw [hv]; exact hx)
          (fun b hb => hw.2.2.2.2.2.1 b.1 (by rw [← hv]; exact List.mem_map_of_mem hb)))
    · exact Body.lower_readsDefdOn hImp T sc ι hι A k₂ F _ hw.2.2.2.2.2.2.2 hI hF
  | .setCell c m k, F, s, hw, hI, hF => by
    refine ⟨fun hA => ⟨Exp.defd_of_rdOk _ (hF.of_outside hA) m hw.1, trivial⟩, fun r hr => ⟨fun _ => trivial, fun r' hr' => ?_⟩⟩
    obtain rfl := memH_read_eq ρ hr
    exact Body.lower_readsDefdOn hImp T sc ι hι A k F _ hw.2.2.2 hI
      (hF.of_arr_eq (Facts.isIdx_outside hI) (memH_arr_eq_of_unit ρ (by intros; simp) hr'))
  | .ite c k₁ k₂, F, s, hw, hI, hF => by
    refine ⟨fun hA => ⟨Exp.defd_of_rdOk _ (hF.of_outside hA) c hw.1, trivial⟩, fun r hr => ?_⟩
    obtain rfl := memH_read_eq ρ hr
    dsimp only
    split
    · exact Body.lower_readsDefdOn hImp T sc ι hι A k₁ F s hw.2.2.1 hI hF
    · exact Body.lower_readsDefdOn hImp T sc ι hι A k₂ F s hw.2.2.2 hI hF
  | .find bs k, F, s, hw, hI, hF => by
    refine ⟨fun _ => trivial, fun r hr => ?_⟩
    obtain ⟨o, ho, rfl⟩ := memH_find_eq ρ hr
    rcases o with _ | jv
    · exact Body.lower_readsDefdOn hImp T sc ι hι A k F s hw.2 hI hF
    · refine ⟨fun _ => trivial, fun r' hr' => ?_⟩
      rw [memH_write_eq ρ hr']
      obtain ⟨br, hbr, hh⟩ := FindQ.holds_of_mem_support ρ _ _ _ _ ho
      obtain ⟨br', hbr', hlen⟩ := FindQ.length_of_mem_support ρ _ _ _ _ ho
      rw [hbr] at hbr'
      cases hbr'
      have hv : bs.vars jv.1 = br.1 := by simp [Branches.vars, hbr]
      rw [hv]
      exact Branches.lowerAt_readsDefdOn hImp T sc ι hι A bs F jv.1 br jv.2 s hw.1 hI hbr hlen hh hF
  | .event e ms k, F, s, hw, hI, hF => by
    refine ⟨fun hA => Exp.defdList_of_rdOk _ (hF.of_outside hA) ms hw.1, fun r hr => ⟨fun _ => trivial, fun r' hr' => ?_⟩⟩
    obtain rfl := memH_read_eq ρ hr
    exact Body.lower_readsDefdOn hImp T sc ι hι A k F _ hw.2.2 hI
      (hF.of_arr_eq (Facts.isIdx_outside hI) (memH_arr_eq_of_unit ρ (by intros; simp) hr'))
  | .insert t ms k, F, s, hw, hI, hF => by
    refine ⟨fun hA => Exp.defdList_of_rdOk _ (hF.of_outside hA) ms hw.1, fun r hr => ⟨fun _ => trivial, fun r' hr' => ?_⟩⟩
    obtain rfl := memH_read_eq ρ hr
    exact Body.lower_readsDefdOn hImp T sc ι hι A k F _ hw.2.2 hI
      (hF.of_arr_eq (Facts.isIdx_outside hI) (memH_arr_eq_of_unit ρ (by intros; simp) hr'))
  | .get t ps c k₁ k₂, F, s, hw, hI, hF => by
    refine ⟨fun _ => trivial, fun r hr => ?_⟩
    obtain ⟨o, ho, rfl⟩ := memH_get_eq ρ hr
    rcases o with _ | bs
    · exact Body.lower_readsDefdOn hImp T sc ι hι A k₂ F s hw.2.2.2.2.2.2.2 hI hF
    · refine ⟨fun _ => trivial, fun r' hr' => ?_⟩
      rw [memH_write_eq ρ hr']
      obtain ⟨ent, -, hm, -⟩ := getDist_mem_support _ _ _ _ _ _ ho
      have hv := Pat.matchList_vars _ ps ent bs hm
      exact Body.lower_readsDefdOn hImp T sc ι hι A k₁ _ _ hw.2.2.2.2.2.2.1
        (Facts.isIdx_append (Facts.isIdx_varFacts _ _) hI)
        (Facts.hold_write_varFacts_outside hι hF bs _ (fun x hx => by rw [hv]; exact hx)
          (fun b hb => hw.2.2.2.1 b.1 (by rw [← hv]; exact List.mem_map_of_mem hb)))
  | .call xs q ms k, F, s, hw, hI, hF => by
    refine ⟨fun hA => Exp.defdList_of_rdOk _ (hF.of_outside hA) ms hw.1,
      fun r hr => ⟨fun _ => trivial, fun r' hr' => ⟨fun _ => trivial, fun r'' hr'' => ?_⟩⟩⟩
    obtain rfl := memH_read_eq ρ hr
    obtain ⟨a, rfl⟩ := memH_call_eq ρ hr'
    rw [memH_write_eq ρ hr'']
    have hlen : xs.length ≤ (Imp.answer q a).length := by
      have := congrArg List.length hw.2.2.1
      simp only [List.length_map] at this
      rw [hImp]
      omega
    have hfst : (xs.zip (Imp.answer q a)).map Prod.fst = xs := List.map_fst_zip hlen
    exact Body.lower_readsDefdOn hImp T sc ι hι A k _ _ hw.2.2.2.2.2
      (Facts.isIdx_append (Facts.isIdx_varFacts _ _) hI)
      (Facts.hold_write_varFacts_outside hι hF _ xs (fun x hx => by rw [hfst]; exact hx)
        (fun b hb => hw.2.2.2.2.1 b.1 (by rw [← hfst]; exact List.mem_map_of_mem hb)))
  | .hybrid i n b₁ b₀, F, s, hw, hI, hF => by
    simp only [Body.lower]
    split
    · exact Body.lower_readsDefdOn hImp T sc ι hι A b₁ F s hw.2.1 hI hF
    · exact Body.lower_readsDefdOn hImp T sc ι hι A b₀ F s hw.2.2 hI hF

/-- Defined before use, outside a set of facts, in the branch of a `find` chosen with index
values at which its condition holds. -/
theorem Branches.lowerAt_readsDefdOn (hImp : Imp.WellSized) (T : TyEnv S)
    (sc : Site → Option (Ctx S)) (ι : IdxEnv) (hι : (ι.map Prod.fst).Nodup) (A : Facts S) :
    ∀ (bs : Branches S Imp) (F : Facts S) (j : ℕ) (br : FindBr S) (vs : List ℕ) (s : HSt S),
    bs.WF T sc (ι.map Prod.fst) F → Facts.IsIdx F → bs.query[j]? = some br →
    vs.length = br.1.length → br.holds s.1 ι vs = true → Facts.Hold s.1 ι (Facts.outside A F) →
    Prog.Safe (memH ρ) (fun op s => Facts.Hold s.1 ι A → CvOp.ReadsDefd op s)
      (SiteHoldsOn A sc ι) (Branches.lowerAt ρ ι bs j)
      (s.1.write ι.vals (findBind br.1 vs), s.2)
  | .nil, _, _, _, _, _, _, _, hq, _, _, _ => by simp [Branches.query] at hq
  | .cons us defd c k rest, F, 0, br, vs, s, hw, hI, hq, hlen, hh, hF => by
    simp only [Branches.query, List.getElem?_cons_zero, Option.some.injEq] at hq
    subst hq
    simp only [FindBr.holds, Bool.and_eq_true, List.all_eq_true] at hh
    have hus : Facts.Hold (s.1.write ι.vals (findBind us vs)) ι
        (Facts.outside A (usFacts (ι.map Prod.fst) us ++ F)) := by
      rw [← varFacts_map_fst]
      refine Facts.hold_write_varFacts_outside hι hF _ _ (by rw [findBind_fst us vs hlen]; exact
        fun x hx => hx) fun b hb => ?_
      obtain ⟨u, hu, e⟩ := mem_findBind hb
      rw [e]
      exact (hw.1 u hu).2
    have key : ∀ f, f ∈ defd ++ usFacts (ι.map Prod.fst) us ++ F ↔
        f ∈ defd ∨ f ∈ usFacts (ι.map Prod.fst) us ++ F := by
      intro f
      simp only [List.mem_append, or_assoc]
    refine Body.lower_readsDefdOn hImp T sc ι hι A k _ _ hw.2.2.2.2.2.1 (fun f hf => ?_)
      (fun f hf => ?_)
    · rcases (key f).1 hf with h | h
      · exact (hw.2.2.1 f h).1
      · rw [← varFacts_map_fst] at h
        exact Facts.isIdx_append (Facts.isIdx_varFacts _ _) hI f h
    · obtain ⟨hf, hfA⟩ := Facts.mem_outside.1 hf
      rcases (key f).1 hf with h | h
      · exact hh.1 f h
      · exact hus f (Facts.mem_outside.2 ⟨h, hfA⟩)
  | .cons _ _ _ _ rest, F, j + 1, br, vs, s, hw, hI, hq, hlen, hh, hF => by
    simp only [Branches.query, List.getElem?_cons_succ] at hq
    exact Branches.lowerAt_readsDefdOn hImp T sc ι hι A rest F j br vs s hw.2.2.2.2.2.2 hI hq hlen
      hh hF

end


/-- **Defined before use.** In a run of a well-formed body at indices `ι`, from a memory where
its facts hold, every term read has its reads defined, and a `return` reaches a memory where the
facts of its site hold. -/
theorem Body.lower_readsDefd (hImp : Imp.WellSized) (T : TyEnv S)
    (sc : Site → Option (Ctx S)) (ι : IdxEnv) (hι : (ι.map Prod.fst).Nodup) :
    ∀ (b : Body S Imp) (F : Facts S) (s : HSt S), b.WF T sc (ι.map Prod.fst) F →
    Facts.IsIdx F → Facts.Hold s.1 ι F →
    Prog.Safe (memH ρ) CvOp.ReadsDefd (SiteHolds sc ι) (b.lower ρ ι) s := fun b F s hw hI hF =>
  Prog.Safe.mono (fun _ _ h => h fun _ hf => nomatch hf) (fun _ _ h => siteHolds_of_on_nil h) _ _
    (Body.lower_readsDefdOn ρ hImp T sc ι hι [] b F s hw hI (by rwa [Facts.outside_nil]))

/-- Defined before use in the branch of a `find` chosen with index values at which its
condition holds. -/
theorem Branches.lowerAt_readsDefd (hImp : Imp.WellSized) (T : TyEnv S)
    (sc : Site → Option (Ctx S)) (ι : IdxEnv) (hι : (ι.map Prod.fst).Nodup) :
    ∀ (bs : Branches S Imp) (F : Facts S) (j : ℕ) (br : FindBr S) (vs : List ℕ) (s : HSt S),
    bs.WF T sc (ι.map Prod.fst) F → Facts.IsIdx F → bs.query[j]? = some br →
    vs.length = br.1.length → br.holds s.1 ι vs = true → Facts.Hold s.1 ι F →
    Prog.Safe (memH ρ) CvOp.ReadsDefd (SiteHolds sc ι) (Branches.lowerAt ρ ι bs j)
      (s.1.write ι.vals (findBind br.1 vs), s.2) := fun bs F j br vs s hw hI hq hlen hh hF =>
  Prog.Safe.mono (fun _ _ h => h fun _ hf => nomatch hf) (fun _ _ h => siteHolds_of_on_nil h) _ _
    (Branches.lowerAt_readsDefdOn ρ hImp T sc ι hι [] bs F j br vs s hw hI hq hlen hh
      (by rwa [Facts.outside_nil]))

/-! ## Instances and the invariant of the denotation -/

/-- Facts over replication indices in scope that hold at a memory and indices hold at a memory
with more defined arrays and at indices extending them. -/
theorem Facts.Hold.of_repIn {m m' : Mem S} {ι ext : IdxEnv} {F : Facts S}
    (hF : Facts.Hold m ι F) (hrep : ∀ f ∈ F, ∀ t ∈ f.2, t.repIn (ι.map Prod.fst) = true)
    (hg : ∀ x w, (m.arr x w).isSome → (m'.arr x w).isSome) : Facts.Hold m' (ι ++ ext) F := by
  intro f hf
  have he : Exp.evalList (m'.env (ι ++ ext)) f.2 = Exp.evalList (m.env ι) f.2 := by
    rw [Exp.evalList_eq_map, Exp.evalList_eq_map]
    apply List.map_congr_left
    intro t ht
    have := hrep f hf t ht
    cases t with
    | idx i =>
      simp only [Exp.repIn, List.contains_iff_mem] at this
      simp [Exp.eval, Mem.env, IdxEnv.get_append_of_mem _ _ _ this]
    | _ => simp [Exp.repIn] at this
  change (m'.env (ι ++ ext)).defd f.1 _ = true
  rw [he]
  exact hg _ _ (hF f hf)

section Mono

variable {m m' : Mem S} {ι ext : IdxEnv} {F : Facts S} {cur : List RepIdx}

mutual

/-- An index expression whose reads are facts that hold evaluates equally in an extending memory
and at extending indices. -/
theorem Exp.eval_mono (hF : Facts.Hold m ι F) (hcur : ∀ i ∈ cur, i ∈ ι.map Prod.fst)
    (hle : Mem.Le m m') : ∀ t : Exp S, t.isIdx = true → t.rdOk F cur = true →
      t.eval (m'.env (ι ++ ext)) = t.eval (m.env ι)
  | .var x ix, hi, hr => by
    simp only [Exp.isIdx] at hi
    simp only [Exp.rdOk, Bool.and_eq_true, decide_eq_true_eq] at hr
    have he := Exp.evalList_mono hF hcur hle ix hi hr.2
    have hd := hF _ hr.1.1
    simp only [Mem.env] at hd
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hd
    simp only [Exp.eval, Mem.env] at he ⊢
    rw [he, hv, hle _ _ _ hv]
  | .idx i, _, hr => by
    simp only [Exp.rdOk, List.contains_iff_mem] at hr
    simp [Exp.eval, Mem.env, IdxEnv.get_append_of_mem _ _ _ (hcur i hr)]
  | .cell _, hi, _ => by simp [Exp.isIdx] at hi
  | .isDef _ _, hi, _ => by simp [Exp.isIdx] at hi
  | .app _ _, hi, _ => by simp [Exp.isIdx] at hi

/-- **Index expressions under a growing memory.** Index expressions whose reads are facts that
hold evaluate equally in an extending memory and at extending indices. -/
theorem Exp.evalList_mono (hF : Facts.Hold m ι F) (hcur : ∀ i ∈ cur, i ∈ ι.map Prod.fst)
    (hle : Mem.Le m m') : ∀ ts : List (Exp S), Exp.isIdxList ts = true →
      Exp.rdOkList F cur ts = true →
      Exp.evalList (m'.env (ι ++ ext)) ts = Exp.evalList (m.env ι) ts
  | [], _, _ => rfl
  | t :: ts, hi, hr => by
    simp only [Exp.isIdxList, Bool.and_eq_true] at hi
    simp only [Exp.rdOkList, Bool.and_eq_true] at hr
    rw [Exp.evalList, Exp.evalList, Exp.eval_mono hF hcur hle t hi.1 hr.1,
      Exp.evalList_mono hF hcur hle ts hi.2 hr.2]

end

/-- **Closed facts under a growing memory.** Closed facts over replication indices in scope that
hold at a memory and indices hold at an extending memory and at extending indices. -/
theorem Facts.hold_mono (hF : Facts.Hold m ι F) (hc : Facts.Closed F (ι.map Prod.fst))
    (hle : Mem.Le m m') : Facts.Hold m' (ι ++ ext) F := by
  intro f hf
  have he : Exp.evalList (m'.env (ι ++ ext)) f.2 = Exp.evalList (m.env ι) f.2 :=
    Exp.evalList_mono hF (fun _ h => h) hle f.2 (hc f hf).1 (hc f hf).2
  have hd := hF f hf
  simp only [Mem.env] at hd he ⊢
  rw [he]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hd
  rw [hle _ _ _ hv]
  rfl

end Mono

/-- A list of index expressions. -/
theorem Exp.isIdxList_of_forall : ∀ (ts : List (Exp S)), (∀ t ∈ ts, t.isIdx = true) →
    Exp.isIdxList ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Exp.isIdxList, Bool.and_eq_true]
    exact ⟨h t (by simp), Exp.isIdxList_of_forall ts fun u hu => h u (by simp [hu])⟩

/-- The facts of the draws hold exactly when the draws are defined at the empty indices. -/
theorem Pkg.hold_initFacts_iff (P : Pkg S Imp I) (m : Mem S) (ι : IdxEnv) :
    Facts.Hold m ι P.initFacts ↔ ∀ y ∈ P.init, (m.arr y.1 []).isSome := by
  constructor
  · intro h y hy
    exact h (defFact [] y.1) (List.mem_map_of_mem (List.mem_map_of_mem hy))
  · intro h f hf
    simp only [Pkg.initFacts, varFacts, List.map_map, List.mem_map] at hf
    obtain ⟨y, hy, rfl⟩ := hf
    exact h y hy

/-- The facts of the draws have index expressions as indices. -/
theorem Pkg.isIdx_initFacts (P : Pkg S Imp I) : Facts.IsIdx P.initFacts :=
  Facts.isIdx_varFacts _ _

/-- The instance of an oracle in a well-formed oracle set: its indices extend the outer ones
with distinct new ones, it is a declaration of the set, its arguments may be defined under the
facts, and its body is well-formed under them and the facts of its arguments. -/
theorem OSet.inst?_wf (T : TyEnv S) (sc : Site → Option (Ctx S)) :
    ∀ (Q : OSet S Imp I) (F : Facts S) (ιo : IdxEnv) (o : I.Orc) (ĩ : List ℕ) (ι : IdxEnv)
      (xs : List (Var × S.Ty)) (b : Body S Imp),
    Q.WF T sc (ιo.map Prod.fst) F → (ιo.map Prod.fst).Nodup →
    Q.inst? ρ ιo o ĩ = some (ι, xs, b) →
    (∃ ext, ι = ιo ++ ext) ∧ (ι.map Prod.fst).Nodup ∧ (o, xs, b) ∈ Q.decls ∧
      (∀ x ∈ xs, F.defOk x.1 = true) ∧
      b.WF T sc (ι.map Prod.fst) (varFacts (ι.map Prod.fst) (xs.map Prod.fst) ++ F)
  | .nil, _, _, _, _, _, _, _, _, _, h => by simp [OSet.inst?] at h
  | .par Q₁ Q₂, F, ιo, o, ĩ, ι, xs, b, hw, hn, h => by
    simp only [OSet.inst?] at h
    cases h₁ : Q₁.inst? ρ ιo o ĩ with
    | some v =>
      rw [h₁, Option.some_or] at h
      cases h
      obtain ⟨h1, h2, h3, h4⟩ := OSet.inst?_wf T sc Q₁ F ιo o ĩ ι xs b hw.1 hn h₁
      exact ⟨h1, h2, by simp [OSet.decls, h3], h4⟩
    | none =>
      rw [h₁, Option.none_or] at h
      obtain ⟨h1, h2, h3, h4⟩ := OSet.inst?_wf T sc Q₂ F ιo o ĩ ι xs b hw.2 hn h
      exact ⟨h1, h2, by simp [OSet.decls, h3], h4⟩
  | .repl i n Q, F, ιo, o, [], _, _, _, _, _, h => by simp [OSet.inst?] at h
  | .repl i n Q, F, ιo, o, v :: ĩ, ι, xs, b, hw, hn, h => by
    simp only [OSet.inst?] at h
    split_ifs at h
    have hk : (ιo ++ [(i, v)]).map Prod.fst = ιo.map Prod.fst ++ [i] := by simp
    have hn' : ((ιo ++ [(i, v)]).map Prod.fst).Nodup := by
      rw [hk, List.nodup_append]
      refine ⟨hn, List.nodup_singleton i, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb
      subst hb
      exact fun h => hw.1 (h ▸ ha)
    obtain ⟨⟨ext, rfl⟩, h2, h3, h4⟩ :=
      OSet.inst?_wf T sc Q F (ιo ++ [(i, v)]) o ĩ ι xs b (hk ▸ hw.2) hn' h
    exact ⟨⟨(i, v) :: ext, by simp⟩, h2, by simpa [OSet.decls] using h3, h4⟩
  | .decl o' xs' b' g, F, ιo, o, ĩ, ι, xs, b, hw, hn, h => by
    simp only [OSet.inst?] at h
    split_ifs at h with hc
    cases h
    obtain ⟨rfl, -⟩ := hc
    exact ⟨⟨[], by simp⟩, hn, by simp [OSet.decls], fun x hx => (hw.1 x hx).2, hw.2.2.1⟩

/-- **The invariant of the states of the denotation of a package**: the initial oracle set is
available at the empty indices only; once the first activation has run, the draws are defined;
before it, no site is available; and the oracle set of a site is available at indices of the
scope of the site at which the facts of the site hold. -/
structure Pkg.DenInv (P : Pkg S Imp I) (st : DenSt S) : Prop where
  /-- The initial oracle set is available at the empty indices only. -/
  initAvail : ∀ pre ι, st.avail none pre = some ι → ι = []
  /-- The draws are defined once the first activation has run. -/
  init : st.started = true → ∀ y ∈ P.init, (st.mem.arr y.1 []).isSome
  /-- No site is available before the first activation. -/
  fresh : st.started = false → ∀ n pre, st.avail (some n) pre = none
  /-- The facts of an available site hold at its indices. -/
  site : ∀ n pre ι, st.avail (some n) pre = some ι →
    ∃ c, P.siteCtx n = some c ∧ ι.map Prod.fst = c.cur ∧ Facts.Hold st.mem ι c.facts

/-- The initial state of the denotation satisfies the invariant. -/
theorem Pkg.denInv_initSt (P : Pkg S Imp I) : P.DenInv P.initSt where
  initAvail pre ι h := by
    simp only [Pkg.initSt, true_and] at h
    split_ifs at h
    cases h
    rfl
  init h := by simp [Pkg.initSt] at h
  fresh _ n pre := by simp [Pkg.initSt]
  site n pre ι h := by simp [Pkg.initSt] at h

/-- **The facts over array reads of the available sites hold** (`Ctx.arr`). Unlike
`Pkg.DenInv`, a call of the denotation keeps it only when it extends the memory
(`Pkg.den_body_arrInv`): a second call of an instance may redefine an array that such a fact
reads. It is kept over the configurations of the system of a game, which call each instance
once. -/
def Pkg.DenArrInv (P : Pkg S Imp I) (st : DenSt S) : Prop :=
  ∀ n pre ι, st.avail (some n) pre = some ι →
    ∃ c, P.siteCtx n = some c ∧ Facts.Hold st.mem ι c.arr

/-- The initial state of the denotation satisfies `Pkg.DenArrInv`. -/
theorem Pkg.denArrInv_initSt (P : Pkg S Imp I) : P.DenArrInv P.initSt := by
  intro n pre ι h
  simp [Pkg.initSt] at h

/-- **No facts over array reads.** The site contexts of a package carry no facts over array
reads (`Ctx.arr`), checked on its contexts of returns (`Pkg.retCtxs`). -/
def Pkg.arrNilB (P : Pkg S Imp I) : Bool :=
  P.retCtxs.all fun e => (P.siteCtx e.1).all fun c => c.arr.isEmpty

/-- **No facts over array reads**, as a proposition: `Pkg.arrNilB` holds. -/
abbrev Pkg.ArrNil (P : Pkg S Imp I) : Prop := P.arrNilB = true

/-- Under `Pkg.ArrNil` no site context has facts over array reads. -/
theorem Pkg.ArrNil.arr_eq_nil {P : Pkg S Imp I} (h : P.ArrNil) {n : Site} {c : Ctx S}
    (hc : P.siteCtx n = some c) : c.arr = [] := by
  have hc' := hc
  unfold Pkg.siteCtx siteCtxOf at hc'
  obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.1 hc'
  have hmem := List.mem_of_find?_eq_some he
  have hn : e.1 = n := by simpa using List.find?_some he
  have := List.all_eq_true.1 h e hmem
  rw [hn, hc] at this
  simpa using this

/-- Under `Pkg.ArrNil` every state satisfying the invariant of the denotation satisfies
`Pkg.DenArrInv`. -/
theorem Pkg.denArrInv_of_arrNil {P : Pkg S Imp I} (h : P.ArrNil) {st : DenSt S}
    (hst : P.DenInv st) : P.DenArrInv st := fun n pre ι hι => by
  obtain ⟨d, hd, -, -⟩ := hst.site n pre ι hι
  exact ⟨d, hd, by rw [h.arr_eq_nil hd]; exact fun _ hf => nomatch hf⟩

/-- **The instance of an oracle available at a state satisfying the invariant.** In a
well-formed package, its indices are distinct and it is a declaration of the package (the
structural part, read by the callers that need only these); its body is well-formed under the
facts of its arguments and facts `F₀`; once the first activation has run, the facts of `F₀`
outside a list `A` hold, and before it `F₀` are the facts of the draws and `A` is empty; the
facts `A` (the facts over array reads of the site) hold under `Pkg.DenArrInv`, and each of them
reads an array in an index. -/
theorem Pkg.inst?_entry {P : Pkg S Imp I} (hP : P.WF) {st : DenSt S} (hst : P.DenInv st)
    {o : I.Orc} {ĩ : List ℕ} {ι : IdxEnv} {xs : List (Var × S.Ty)} {b : Body S Imp}
    (h : P.inst? ρ st.avail o ĩ = some (ι, xs, b)) :
    ∃ F₀ : Facts S, (ι.map Prod.fst).Nodup ∧ (o, xs, b) ∈ P.decls ∧ ∃ A : Facts S, Facts.IsIdx F₀ ∧
      (∀ x ∈ xs, F₀.defOk x.1 = true) ∧
      b.WF P.tyEnv P.siteCtx (ι.map Prod.fst) (varFacts (ι.map Prod.fst) (xs.map Prod.fst) ++ F₀) ∧
      (st.started = true → Facts.Hold st.mem ι (Facts.outside A F₀)) ∧
      (st.started = false → F₀ = P.initFacts ∧ A = []) ∧
      (P.DenArrInv st → Facts.Hold st.mem ι A) ∧
      (∀ f ∈ A, ¬ ∀ t ∈ f.2, ∃ i, t = Exp.idx i) := by
  unfold Pkg.inst? at h
  obtain ⟨sp, -, hf⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff] at hf
  obtain ⟨ι0, hav, Q, hQ, hinst⟩ := hf
  rcases sp with ⟨_ | n, pre⟩
  · obtain rfl := hst.initAvail _ _ hav
    simp only [Pkg.oset?, Option.some.injEq] at hQ
    subst hQ
    obtain ⟨⟨ext, rfl⟩, h2, h3, h4, h5⟩ :=
      OSet.inst?_wf ρ _ _ P.oracles P.initFacts [] o _ ι xs b hP.oracles List.nodup_nil hinst
    refine ⟨P.initFacts, h2, by simp [Pkg.decls, h3], [], P.isIdx_initFacts, h4, h5,
      fun hs => ?_, fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
    · rw [Facts.outside_nil]
      exact (P.hold_initFacts_iff _ _).2 (hst.init hs)
    · exact fun _ f hf => absurd hf List.not_mem_nil
    · exact fun f hf => absurd hf List.not_mem_nil
  · obtain ⟨c, hc, hcur, hF⟩ := hst.site n pre ι0 hav
    have hs : st.started = true := by
      cases hs : st.started
      · rw [hst.fresh hs n pre] at hav
        cases hav
      · rfl
    simp only [Pkg.oset?, Option.map_eq_some_iff] at hQ
    obtain ⟨e, he, rfl⟩ := hQ
    have heq := List.find?_some he
    simp only [beq_iff_eq] at heq
    obtain ⟨c', hc', hnd, -, hwQ⟩ := hP.sites e (List.mem_of_find?_eq_some he)
    rw [heq, hc] at hc'
    cases hc'
    have hrep := P.siteCtx_repIn n c hc
    have hcl := siteCtxOf_closed _ _ _ hc
    have hdisj := P.siteCtx_arr_not_idx hc
    rw [← hcur] at hwQ hnd hrep hcl
    obtain ⟨⟨ext, rfl⟩, h2, h3, h4, h5⟩ :=
      OSet.inst?_wf ρ _ _ e.2 (c.facts ++ c.arr) ι0 o _ ι xs b hwQ hnd hinst
    refine ⟨c.facts ++ c.arr, h2, ?_, c.arr, fun f hf => (hcl f hf).1, h4, h5,
      fun _ => ?_, fun h => (by rw [hs] at h; cases h), fun hA => ?_, hdisj⟩
    · simp only [Pkg.decls, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨e, List.mem_of_find?_eq_some he, h3⟩
    · refine (hF.of_repIn hrep fun _ _ h => h).mono fun f hf => ?_
      obtain ⟨hf, hfA⟩ := Facts.mem_outside.1 hf
      rcases List.mem_append.1 hf with hf | hf
      · exact hf
      · exact absurd hf hfA
    · obtain ⟨c', hc', hArr⟩ := hA n pre ι0 hav
      rw [hc] at hc'
      cases hc'
      exact (Facts.hold_mono (m' := st.mem) (Facts.hold_append.2 ⟨hF, hArr⟩) hcl
        fun _ _ _ h => h).mono fun f hf => List.mem_append_right _ hf

/-- The instance of an oracle available at a state satisfying the invariants, in a well-formed
package: its indices are distinct, it is a declaration of the package, and its body is
well-formed under the facts of its arguments and facts `F₀` that hold once the first activation
has run and are the facts of the draws before it. -/
theorem Pkg.inst?_entry_hold {P : Pkg S Imp I} (hP : P.WF) {st : DenSt S} (hst : P.DenInv st)
    (hA : P.DenArrInv st)
    {o : I.Orc} {ĩ : List ℕ} {ι : IdxEnv} {xs : List (Var × S.Ty)} {b : Body S Imp}
    (h : P.inst? ρ st.avail o ĩ = some (ι, xs, b)) :
    ∃ F₀ : Facts S, (ι.map Prod.fst).Nodup ∧ (o, xs, b) ∈ P.decls ∧ Facts.IsIdx F₀ ∧
      (∀ x ∈ xs, F₀.defOk x.1 = true) ∧
      b.WF P.tyEnv P.siteCtx (ι.map Prod.fst) (varFacts (ι.map Prod.fst) (xs.map Prod.fst) ++ F₀) ∧
      (st.started = true → Facts.Hold st.mem ι F₀) ∧ (st.started = false → F₀ = P.initFacts) := by
  obtain ⟨F₀, h1, h2, A, h3, h4, h5, h6, h7, h8, -⟩ := Pkg.inst?_entry ρ hP hst h
  exact ⟨F₀, h1, h2, h3, h4, h5, fun hs => (h6 hs).of_outside (h8 hA), fun hs => (h7 hs).1⟩

/-- The draws of a package are defined at the empty indices. -/
def Pkg.InitDef (P : Pkg S Imp I) (s : HSt S) : Prop := ∀ y ∈ P.init, (s.1.arr y.1 []).isSome

/-- The draws of the first activation define the draws and keep defined arrays defined. -/
theorem Pkg.initProg_safe (P : Pkg S Imp I) (s : HSt S) :
    Prog.Safe (memH ρ) CvOp.ReadsDefd (fun _ s' =>
      (∀ x w, (s.1.arr x w).isSome → (s'.1.arr x w).isSome) ∧ P.InitDef s') P.initProg s := by
  unfold Pkg.initProg initFold Pkg.InitDef
  generalize P.init = l
  induction l generalizing s with
  | nil => exact ⟨fun _ _ h => h, by simp⟩
  | cons y l ih =>
    refine ⟨trivial, fun r hr => ⟨trivial, fun r' hr' => ?_⟩⟩
    have e1 := memH_sample_eq ρ hr
    have e2 := memH_write_eq ρ hr'
    refine Prog.Safe.mono (fun _ _ h => h) ?_ _ _ (ih r'.2)
    rintro _ s'' ⟨hg, hl⟩
    refine ⟨fun x w hx => hg x w ?_, ?_⟩
    · rw [e2, e1]
      exact Mem.write_isSome _ _ _ _ _ hx
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hg _ _ (by rw [e2]; exact Mem.write_isSome_of_mem _ _ _ _ (by simp))
      · exact hl z hz

/-- **Defined before use in the denotation.** A call of an instance available at a state
satisfying the invariants, in a well-formed package, reads only defined terms; it ends with the
draws defined, and a `return` ends where the facts of its site hold. -/
theorem Pkg.den_readsDefd {P : Pkg S Imp I} (hP : P.WF) (hImp : Imp.WellSized)
    {enc : ExportEnc S I} (henc : enc.ArgsSized P) {st : DenSt S} (hst : P.DenInv st)
    (hA : P.DenArrInv st) {o : I.Orc} (a : I.Arg o) {ĩ : List ℕ} {ι : IdxEnv} {xs : List (Var × S.Ty)}
    {b : Body S Imp} (h : P.inst? ρ st.avail o ĩ = some (ι, xs, b)) :
    Prog.Safe (memH ρ) CvOp.ReadsDefd (fun out s' => SiteHolds P.siteCtx ι out s' ∧ P.InitDef s')
      (P.callProg ρ st.started ι xs (enc.arg o a) b) (st.mem, []) := by
  obtain ⟨F₀, hn, hdec, hI, hok, hw, hstart, hfresh⟩ := Pkg.inst?_entry_hold ρ hP hst hA h
  unfold Pkg.callProg
  refine Prog.Safe.bind _ _ _ (mid := fun _ s' => Facts.Hold s'.1 ι F₀ ∧ P.InitDef s') ?_ ?_
  · cases hs : st.started
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain rfl := hfresh hs
      refine Prog.Safe.mono (fun _ _ h => h) ?_ _ _ (Pkg.initProg_safe ρ P _)
      rintro _ s' ⟨-, hd⟩
      exact ⟨(P.hold_initFacts_iff _ _).2 hd, hd⟩
    · simp only [↓reduceIte]
      exact ⟨hstart hs, hst.init hs⟩
  · rintro _ s' ⟨hF, hinit⟩
    refine ⟨trivial, fun r hr => ?_⟩
    rw [memH_write_eq ρ hr]
    have hlen := henc o xs b hdec a
    have hfst : ((xs.map Prod.fst).zip (enc.arg o a)).map Prod.fst = xs.map Prod.fst :=
      List.map_fst_zip (by simpa using hlen)
    refine Prog.Safe.mono (fun _ _ h => h.1) (fun _ _ h => h) _ _ (Prog.Safe.and _ _
      (Body.lower_readsDefd ρ hImp _ _ ι hn b _ _ hw
        (Facts.isIdx_append (Facts.isIdx_varFacts _ _) hI)
        (Facts.hold_write_varFacts hn hF _ _ (fun x hx => by rw [hfst]; exact hx)
          fun b' hb' => ?_))
      (Prog.safe_grow ρ P.InitDef (fun _ _ hg h y hy => hg _ _ (h y hy)) _ _
        fun y hy => Mem.write_isSome _ _ _ _ _ (hinit y hy)))
    obtain ⟨x, hx, e⟩ := List.mem_map.1 (hfst ▸ List.mem_map_of_mem hb')
    rw [← e]
    exact hok x hx

/-- **The returns of a call, outside the facts over array reads.** A call of an instance
available at a state satisfying `Pkg.DenInv`, in a well-formed package, is safe for reads under
facts `A` over array reads; it ends with the draws defined, and a `return` ends where the facts
of its site outside `A` hold. -/
theorem Pkg.callProg_siteHoldsOn {P : Pkg S Imp I} (hP : P.WF) (hImp : Imp.WellSized)
    {enc : ExportEnc S I} (henc : enc.ArgsSized P) {st : DenSt S} (hst : P.DenInv st)
    {o : I.Orc} (a : I.Arg o) {ĩ : List ℕ} {ι : IdxEnv} {xs : List (Var × S.Ty)}
    {b : Body S Imp} (h : P.inst? ρ st.avail o ĩ = some (ι, xs, b)) :
    ∃ A : Facts S, (∀ f ∈ A, ¬ ∀ t ∈ f.2, ∃ i, t = Exp.idx i) ∧
      Prog.Safe (memH ρ) (fun op s => Facts.Hold s.1 ι A → CvOp.ReadsDefd op s)
        (fun out s' => SiteHoldsOn A P.siteCtx ι out s' ∧ P.InitDef s')
        (P.callProg ρ st.started ι xs (enc.arg o a) b) (st.mem, []) := by
  obtain ⟨F₀, hn, hdec, A, hI, hok, hw, hstart, hfresh, -, hdisj⟩ := Pkg.inst?_entry ρ hP hst h
  refine ⟨A, hdisj, ?_⟩
  unfold Pkg.callProg
  refine Prog.Safe.bind _ _ _
    (mid := fun _ s' => Facts.Hold s'.1 ι (Facts.outside A F₀) ∧ P.InitDef s') ?_ ?_
  · cases hs : st.started
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨rfl, rfl⟩ := hfresh hs
      refine Prog.Safe.mono (P' := fun op s => Facts.Hold s.1 ι [] → CvOp.ReadsDefd op s)
        (fun _ _ h _ => h) ?_ _ _ (Pkg.initProg_safe ρ P _)
      rintro _ s' ⟨-, hd⟩
      exact ⟨by rw [Facts.outside_nil]; exact (P.hold_initFacts_iff _ _).2 hd, hd⟩
    · simp only [↓reduceIte]
      exact ⟨hstart hs, hst.init hs⟩
  · rintro _ s' ⟨hF, hinit⟩
    refine ⟨fun _ => trivial, fun r hr => ?_⟩
    rw [memH_write_eq ρ hr]
    have hlen := henc o xs b hdec a
    have hfst : ((xs.map Prod.fst).zip (enc.arg o a)).map Prod.fst = xs.map Prod.fst :=
      List.map_fst_zip (by simpa using hlen)
    refine Prog.Safe.mono (fun _ _ h => h.1) (fun _ _ h => h) _ _ (Prog.Safe.and _ _
      (Body.lower_readsDefdOn ρ hImp _ _ ι hn A b _ _ hw
        (Facts.isIdx_append (Facts.isIdx_varFacts _ _) hI)
        (Facts.hold_write_varFacts_outside hn hF _ _ (fun x hx => by rw [hfst]; exact hx)
          fun b' hb' => ?_))
      (Prog.safe_grow ρ P.InitDef (fun _ _ hg h y hy => hg _ _ (h y hy)) _ _
        fun y hy => Mem.write_isSome _ _ _ _ _ (hinit y hy)))
    obtain ⟨x, hx, e⟩ := List.mem_map.1 (hfst ▸ List.mem_map_of_mem hb')
    rw [← e]
    exact hok x hx

/-- **The invariant of the denotation is kept by every call.** In a well-formed package, every
outcome of a call from a state satisfying `Pkg.DenInv` reaches a state satisfying it. -/
theorem Pkg.den_body_inv {P : Pkg S Imp I} (hP : P.WF) (hImp : Imp.WellSized)
    {enc : ExportEnc S I} (henc : enc.ArgsSized P) {st : DenSt S} (hst : P.DenInv st)
    (o : I.Orc) (i : I.Idx o) (a : I.Arg o)
    (r : DenSt S × CvRet (I.Res o) × List I.Ev)
    (hr : ((P.den ρ enc).body st o i a).Returns r) : P.DenInv r.1 := by
  simp only [Pkg.den] at hr
  split at hr
  · obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
    exact hst
  · rename_i ι xs b h
    obtain ⟨⟨out, s'⟩, hx, hr'⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
    obtain ⟨A, hdisj, hsafe⟩ := Pkg.callProg_siteHoldsOn ρ hP hImp henc hst a h
    obtain ⟨hsite, hinit⟩ := Prog.returns_of_safe _ _ hsafe hx
    have hg := Prog.run_isSome ρ _ _ hx
    have old : ∀ n pre ι', st.avail (some n) pre = some ι' →
        ∃ c, P.siteCtx n = some c ∧ ι'.map Prod.fst = c.cur ∧ Facts.Hold s'.1 ι' c.facts := by
      intro n pre ι' h0
      obtain ⟨c, hc, hcur, hF⟩ := hst.site n pre ι' h0
      refine ⟨c, hc, hcur, ?_⟩
      have := hF.of_repIn (ext := []) (hcur ▸ P.siteCtx_repIn n c hc) hg
      simpa using this
    refine ⟨fun pre ι' h' => hst.initAvail pre ι' ?_, fun _ => hinit, fun h => by
      simp [DenSt.after] at h, fun n pre ι' h' => ?_⟩
    · rcases hs : out.2 with _ | s0 <;> simp_all [DenSt.after]
    · rcases hs : out.2 with _ | s0
      · simp only [DenSt.after, hs] at h'
        exact old n pre ι' h'
      · by_cases hn : n = s0
        · subst hn
          by_cases hp : pre = ι.vals
          · subst hp
            simp only [DenSt.after, hs, Function.update_self, Option.some.injEq] at h'
            subst h'
            obtain ⟨c, hc, hcur, hF⟩ := hsite n hs
            refine ⟨c, hc, hcur.symm, hF.mono fun f hf => Facts.mem_outside.2
              ⟨List.mem_append_left _ hf, fun hfA => hdisj f hfA fun t ht => ?_⟩⟩
            have := P.siteCtx_repIn n c hc f hf t ht
            cases t with
            | idx i => exact ⟨i, rfl⟩
            | _ => simp [Exp.repIn] at this
          · simp only [DenSt.after, hs, Function.update_self, Function.update_of_ne hp] at h'
            exact old n pre ι' h'
        · have hne : (some n : Option Site) ≠ some s0 := by simpa using hn
          simp only [DenSt.after, hs, Function.update_of_ne hne] at h'
          exact old n pre ι' h'

/-- **The facts over array reads are kept by a call that extends the memory.** In a
well-formed package, an outcome of a call from a state satisfying `Pkg.DenInv` and
`Pkg.DenArrInv` whose memory extends the memory of the state (`Mem.Le`) satisfies
`Pkg.DenArrInv`. -/
theorem Pkg.den_body_arrInv {P : Pkg S Imp I} (hP : P.WF) (hImp : Imp.WellSized)
    {enc : ExportEnc S I} (henc : enc.ArgsSized P) {st : DenSt S} (hst : P.DenInv st)
    (hA : P.DenArrInv st) (o : I.Orc) (i : I.Idx o) (a : I.Arg o)
    (r : DenSt S × CvRet (I.Res o) × List I.Ev)
    (hr : ((P.den ρ enc).body st o i a).Returns r) (hle : Mem.Le st.mem r.1.mem) :
    P.DenArrInv r.1 := by
  simp only [Pkg.den] at hr
  split at hr
  · obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
    exact hA
  · rename_i ι xs b h
    obtain ⟨⟨out, s'⟩, hx, hr'⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
    obtain ⟨hsite, -⟩ :=
      Prog.returns_of_safe _ _ (Pkg.den_readsDefd ρ hP hImp henc hst hA a h) hx
    have hle' : Mem.Le st.mem s'.1 := hle
    have old : ∀ n pre ι', st.avail (some n) pre = some ι' →
        ∃ c, P.siteCtx n = some c ∧ Facts.Hold s'.1 ι' c.arr := by
      intro n pre ι' h0
      obtain ⟨c, hc, hcur, hF⟩ := hst.site n pre ι' h0
      obtain ⟨c', hc', hArr⟩ := hA n pre ι' h0
      rw [hc] at hc'
      cases hc'
      have hcl := siteCtxOf_closed _ _ _ hc
      rw [← hcur] at hcl
      have := Facts.hold_mono (ext := []) (Facts.hold_append.2 ⟨hF, hArr⟩) hcl hle'
      rw [List.append_nil] at this
      exact ⟨c, hc, this.mono fun f hf => List.mem_append_right _ hf⟩
    intro n pre ι' h'
    rcases hs : out.2 with _ | s0
    · simp only [DenSt.after, hs] at h'
      exact old n pre ι' h'
    · by_cases hn : n = s0
      · subst hn
        by_cases hp : pre = ι.vals
        · subst hp
          simp only [DenSt.after, hs, Function.update_self, Option.some.injEq] at h'
          subst h'
          obtain ⟨c, hc, -, hF⟩ := hsite n hs
          exact ⟨c, hc, hF.mono fun f hf => List.mem_append_right _ hf⟩
        · simp only [DenSt.after, hs, Function.update_self, Function.update_of_ne hp] at h'
          exact old n pre ι' h'
      · have hne : (some n : Option Site) ≠ some s0 := by simpa using hn
        simp only [DenSt.after, hs, Function.update_of_ne hne] at h'
        exact old n pre ι' h'

end CatCrypt.GameLang
