/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.CryptoVerif.Game

/-!
# First-order syntax of the game language

The syntax of a first-order game language for CryptoVerif's oracle calculus, SSProve packages
with imports and Squirrel protocols: terms, patterns, oracle bodies with syntactic continuations,
oracle sets and packages. Variables are names (`ℕ`); a variable defined under replication indices
is an array `x[ĩ]`. Values are dynamically typed, `Val S = (t : S.Ty) × S.Car t`. Replication
bounds are parameter names, valued at denotation by `ρ : ParamVal`.

## Main results

* `CvSig`, `Val` — a signature (type codes, carriers with decidable equality and a default
  element, default distributions, function symbols with interpretations, the Boolean and index
  types, event and table names) and its values.
* `ImpSig`, `ImpSig.empty`, `ExportEnc` — the imported oracles of a package, the empty import
  signature, and the encodings of an exported interface `CvIface` into values.
* `Exp`, `Pat`, `Body`, `Branches`, `OSet`, `Pkg`, `Game` — terms, patterns, oracle bodies with
  the branches of `find`, oracle sets (whose declarations carry a guard), packages and games, all
  with decidable equality; on terms
  and patterns it is a Boolean equality with `Exp.eq_of_beq` and `Exp.beq_self`.
* `ExpEnv`, `Exp.eval` — the value of a term at an environment, one equation per constructor.
* `Exp.subst`, `Exp.eval_subst` — substitution of terms for array reads and replication indices,
  and its evaluation lemma; `Body.subst` on bodies.
* `Exp.occurs`, `Exp.eval_congr`, `Exp.occurs_subst_eq_false`, `Body.occurs`, `Body.hasSample`,
  `Body.hasCall`, `OSet.hasSample` — occurrence checks and their meaning.
* `Path`, `Body.at?`, `Body.replace`, `Body.at?_replace`, `OSet.at?`, `OSet.replace`,
  `OSet.at?_replace`, `Pkg.at?`, `Pkg.replace` — positions in bodies, oracle sets and packages.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto.CryptoVerifLogic (CvIface)

/-! ## Names and signatures -/

/-- Variable names. A variable defined under replication indices is an array. -/
abbrev Var := ℕ

/-- Names of mutable cells (SSProve locations, Squirrel cells). -/
abbrev CellId := ℕ

/-- Names of replication indices. -/
abbrev RepIdx := ℕ

/-- Names of parameters, the replication bounds. -/
abbrev ParamId := ℕ

/-- A valuation of the parameters. -/
abbrev ParamVal := ParamId → ℕ

/-- Labels of the program points whose `return` makes an oracle set available. -/
abbrev Site := ℕ

/-- A signature of the game language: type codes and their carriers, a default distribution on
each carrier, function symbols with their argument and result types and their interpretation on
values, the type of Booleans and the type of replication indices with their encodings, event
names, and table names with the types of their entries. -/
structure CvSig where
  /-- Type codes. -/
  Ty : Type
  /-- Type codes have decidable equality. -/
  [decTy : DecidableEq Ty]
  /-- The carrier of a type code. -/
  Car : Ty → Type
  /-- Carriers have decidable equality. -/
  [decCar : ∀ t, DecidableEq (Car t)]
  /-- Carriers have a default element. -/
  [inhCar : ∀ t, Inhabited (Car t)]
  /-- The default distribution of a type, drawn by `x <-R t`. -/
  dist : (t : Ty) → PMF (Car t)
  /-- Function symbols. -/
  Fn : Type
  /-- Function symbols have decidable equality. -/
  [decFn : DecidableEq Fn]
  /-- Argument types of a function symbol. -/
  dom : Fn → List Ty
  /-- Result type of a function symbol. -/
  cod : Fn → Ty
  /-- Interpretation of a function symbol on dynamically typed values. -/
  interp : Fn → List ((t : Ty) × Car t) → (t : Ty) × Car t
  /-- The type of Booleans. -/
  boolTy : Ty
  /-- The encoding of Booleans. -/
  ofBool : Bool → Car boolTy
  /-- The type of replication indices. -/
  idxTy : Ty
  /-- The encoding of replication indices. -/
  ofIdx : ℕ → Car idxTy
  /-- The decoding of replication indices. -/
  toIdx : Car idxTy → ℕ
  /-- Decoding inverts encoding. -/
  toIdx_ofIdx : ∀ n, toIdx (ofIdx n) = n
  /-- Event names. -/
  EvName : Type
  /-- Event names have decidable equality. -/
  [decEv : DecidableEq EvName]
  /-- Table names. -/
  TblName : Type
  /-- Table names have decidable equality. -/
  [decTbl : DecidableEq TblName]
  /-- Types of the entries of a table. -/
  tblTy : TblName → List Ty

attribute [instance] CvSig.decTy CvSig.decCar CvSig.inhCar CvSig.decFn CvSig.decEv CvSig.decTbl

/-- Values of a signature: a type code and an element of its carrier. -/
abbrev Val (S : CvSig) := (t : S.Ty) × S.Car t

/-- The Boolean `b` as a value. -/
def CvSig.boolVal (S : CvSig) (b : Bool) : Val S := ⟨S.boolTy, S.ofBool b⟩

/-- The replication index `n` as a value. -/
def CvSig.idxVal (S : CvSig) (n : ℕ) : Val S := ⟨S.idxTy, S.ofIdx n⟩

/-- The imported oracles of a package: operation names with their argument and result types, and
the queries and answers of the import game with the encodings of calls and answers. -/
structure ImpSig (S : CvSig) where
  /-- Imported operations. -/
  Op : Type
  /-- Imported operations have decidable equality. -/
  [decOp : DecidableEq Op]
  /-- Argument types of an operation. -/
  argTy : Op → List S.Ty
  /-- Result types of an operation. -/
  resTy : Op → List S.Ty
  /-- Queries of the import game. -/
  Q : Type
  /-- Answers of the import game. -/
  A : Type
  /-- The query of a call of an operation on values. -/
  query : (q : Op) → List (Val S) → Q
  /-- The values of an answer to a call of an operation. -/
  answer : (q : Op) → A → List (Val S)

attribute [instance] ImpSig.decOp

/-- The empty import signature: a package with it is a game. -/
def ImpSig.empty (S : CvSig) : ImpSig S where
  Op := Empty
  argTy := Empty.elim
  resTy := Empty.elim
  Q := Empty
  A := Empty
  query := Empty.elim
  answer := Empty.elim

/-- The encodings of the exported interface `I` of a package into the values of `S`: the
replication indices of an instance, the arguments of a call, the result of a call and the events
with their arguments. -/
structure ExportEnc (S : CvSig) (I : CvIface) where
  /-- The replication indices of an instance. -/
  idx : (o : I.Orc) → I.Idx o → List ℕ
  /-- The arguments of a call as values. -/
  arg : (o : I.Orc) → I.Arg o → List (Val S)
  /-- The result of a call from the returned values. -/
  res : (o : I.Orc) → List (Val S) → I.Res o
  /-- An event from its name and arguments. -/
  ev : S.EvName → List (Val S) → I.Ev

/-! ## Terms, patterns, bodies, oracle sets and packages -/

/-- Terms over the signature `S`. Index expressions are terms; a well-formed index expression is a
replication index or a read of a variable of the index type. -/
inductive Exp (S : CvSig) where
  /-- The array read `x[Ĩ]`. -/
  | var (x : Var) (ix : List (Exp S))
  /-- A replication index. -/
  | idx (i : RepIdx)
  /-- The current value of a mutable cell. -/
  | cell (c : CellId)
  /-- Whether `x[Ĩ]` is defined, as a Boolean. -/
  | isDef (x : Var) (ix : List (Exp S))
  /-- A function symbol applied to terms. -/
  | app (f : S.Fn) (args : List (Exp S))

mutual

/-- Boolean equality of terms. -/
def Exp.beq {S : CvSig} : Exp S → Exp S → Bool
  | .var x ix, .var y iy => x == y && Exp.beqList ix iy
  | .idx i, .idx j => i == j
  | .cell c, .cell d => c == d
  | .isDef x ix, .isDef y iy => x == y && Exp.beqList ix iy
  | .app f as, .app g bs => f == g && Exp.beqList as bs
  | _, _ => false

/-- Boolean equality of lists of terms. -/
def Exp.beqList {S : CvSig} : List (Exp S) → List (Exp S) → Bool
  | [], [] => true
  | a :: as, b :: bs => Exp.beq a b && Exp.beqList as bs
  | _, _ => false

end

mutual

/-- Boolean equality of terms implies equality. -/
theorem Exp.eq_of_beq {S : CvSig} : ∀ a b : Exp S, Exp.beq a b = true → a = b
  | .var x ix, b, h => by
    cases b with
    | var y iy =>
      simp only [Exp.beq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, Exp.eq_of_beqList ix iy h.2]
    | _ => simp [Exp.beq] at h
  | .idx i, b, h => by cases b <;> simp_all [Exp.beq]
  | .cell c, b, h => by cases b <;> simp_all [Exp.beq]
  | .isDef x ix, b, h => by
    cases b with
    | isDef y iy =>
      simp only [Exp.beq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, Exp.eq_of_beqList ix iy h.2]
    | _ => simp [Exp.beq] at h
  | .app f as, b, h => by
    cases b with
    | app g bs =>
      simp only [Exp.beq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, Exp.eq_of_beqList as bs h.2]
    | _ => simp [Exp.beq] at h

/-- Boolean equality of lists of terms implies equality. -/
theorem Exp.eq_of_beqList {S : CvSig} :
    ∀ as bs : List (Exp S), Exp.beqList as bs = true → as = bs
  | [], bs, h => by cases bs <;> simp_all [Exp.beqList]
  | a :: as, bs, h => by
    cases bs with
    | nil => simp [Exp.beqList] at h
    | cons b bs =>
      simp only [Exp.beqList, Bool.and_eq_true] at h
      rw [Exp.eq_of_beq a b h.1, Exp.eq_of_beqList as bs h.2]

end

mutual

/-- Boolean equality of terms is reflexive. -/
theorem Exp.beq_self {S : CvSig} : ∀ a : Exp S, Exp.beq a a = true
  | .var _ ix => by simp [Exp.beq, Exp.beqList_self ix]
  | .idx _ => by simp [Exp.beq]
  | .cell _ => by simp [Exp.beq]
  | .isDef _ ix => by simp [Exp.beq, Exp.beqList_self ix]
  | .app _ as => by simp [Exp.beq, Exp.beqList_self as]

/-- Boolean equality of lists of terms is reflexive. -/
theorem Exp.beqList_self {S : CvSig} : ∀ as : List (Exp S), Exp.beqList as as = true
  | [] => rfl
  | a :: as => by simp [Exp.beqList, Exp.beq_self a, Exp.beqList_self as]

end

instance {S : CvSig} : DecidableEq (Exp S) := fun a b =>
  decidable_of_iff (Exp.beq a b = true) ⟨Exp.eq_of_beq a b, fun h => h ▸ Exp.beq_self a⟩

/-- Patterns of `let` and `get`: a typed variable, a function symbol applied to patterns, or a
test of equality with a term. -/
inductive Pat (S : CvSig) where
  /-- Binds the variable `x` of type `t`. -/
  | var (x : Var) (t : S.Ty)
  /-- A function symbol applied to patterns. -/
  | app (f : S.Fn) (ps : List (Pat S))
  /-- Matches a value equal to the term `m`. -/
  | eq (m : Exp S)

mutual

/-- Boolean equality of patterns. -/
def Pat.beq {S : CvSig} : Pat S → Pat S → Bool
  | .var x t, .var y u => x == y && t == u
  | .app f ps, .app g qs => f == g && Pat.beqList ps qs
  | .eq m, .eq n => m == n
  | _, _ => false

/-- Boolean equality of lists of patterns. -/
def Pat.beqList {S : CvSig} : List (Pat S) → List (Pat S) → Bool
  | [], [] => true
  | p :: ps, q :: qs => Pat.beq p q && Pat.beqList ps qs
  | _, _ => false

end

mutual

/-- Boolean equality of patterns implies equality. -/
theorem Pat.eq_of_beq {S : CvSig} : ∀ p q : Pat S, Pat.beq p q = true → p = q
  | .var x t, q, h => by cases q <;> simp_all [Pat.beq]
  | .app f ps, q, h => by
    cases q with
    | app g qs =>
      simp only [Pat.beq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, Pat.eq_of_beqList ps qs h.2]
    | _ => simp [Pat.beq] at h
  | .eq m, q, h => by cases q <;> simp_all [Pat.beq]

/-- Boolean equality of lists of patterns implies equality. -/
theorem Pat.eq_of_beqList {S : CvSig} :
    ∀ ps qs : List (Pat S), Pat.beqList ps qs = true → ps = qs
  | [], qs, h => by cases qs <;> simp_all [Pat.beqList]
  | p :: ps, qs, h => by
    cases qs with
    | nil => simp [Pat.beqList] at h
    | cons q qs =>
      simp only [Pat.beqList, Bool.and_eq_true] at h
      rw [Pat.eq_of_beq p q h.1, Pat.eq_of_beqList ps qs h.2]

end

mutual

/-- Boolean equality of patterns is reflexive. -/
theorem Pat.beq_self {S : CvSig} : ∀ p : Pat S, Pat.beq p p = true
  | .var _ _ => by simp [Pat.beq]
  | .app _ ps => by simp [Pat.beq, Pat.beqList_self ps]
  | .eq _ => by simp [Pat.beq]

/-- Boolean equality of lists of patterns is reflexive. -/
theorem Pat.beqList_self {S : CvSig} : ∀ ps : List (Pat S), Pat.beqList ps ps = true
  | [] => rfl
  | p :: ps => by simp [Pat.beqList, Pat.beq_self p, Pat.beqList_self ps]

end

instance {S : CvSig} : DecidableEq (Pat S) := fun p q =>
  decidable_of_iff (Pat.beq p q = true) ⟨Pat.eq_of_beq p q, fun h => h ▸ Pat.beq_self p⟩

mutual

/-- Oracle bodies over the signature `S` and the imports `Imp`, with syntactic continuations. -/
inductive Body (S : CvSig) (Imp : ImpSig S) where
  /-- `return(M̃)`, making the oracle set of the site `next` available. -/
  | ret (ms : List (Exp S)) (next : Site)
  /-- `yield`: the call ends without a result. -/
  | yield
  /-- `event_abort e`: the game ends. -/
  | abort (e : S.EvName)
  /-- `x <-R t; k`. -/
  | sample (x : Var) (t : S.Ty) (k : Body S Imp)
  /-- `x <- M; k`. -/
  | assign (x : Var) (m : Exp S) (k : Body S Imp)
  /-- `let p = M in kThen else kElse`. -/
  | letPat (p : Pat S) (m : Exp S) (kThen kElse : Body S Imp)
  /-- The cell `c` takes the value of `M`, then `k`. -/
  | setCell (c : CellId) (m : Exp S) (k : Body S Imp)
  /-- `if M then kThen else kElse`. -/
  | ite (c : Exp S) (kThen kElse : Body S Imp)
  /-- `find` over the branches `bs`, else `kElse`. -/
  | find (bs : Branches S Imp) (kElse : Body S Imp)
  /-- `event e(M̃); k`. -/
  | event (e : S.EvName) (ms : List (Exp S)) (k : Body S Imp)
  /-- `insert t(M̃); k`. -/
  | insert (t : S.TblName) (ms : List (Exp S)) (k : Body S Imp)
  /-- `get t(p̃) suchthat M in kThen else kElse`. -/
  | get (t : S.TblName) (ps : List (Pat S)) (c : Exp S) (kThen kElse : Body S Imp)
  /-- `x̃ <- call q(M̃); k`: a call of an imported oracle. -/
  | call (xs : List Var) (q : Imp.Op) (ms : List (Exp S)) (k : Body S Imp)
  /-- `if i < n then b₁ else b₀`, for the replication index `i` and the parameter `n`. -/
  | hybrid (i : RepIdx) (n : ParamId) (b₁ b₀ : Body S Imp)

/-- The branches of a `find`, as a list spine: each branch binds index variables `us` with their
bounds, requires the arrays `defd` to be defined and the condition `c` to hold, and continues with
`k`. -/
inductive Branches (S : CvSig) (Imp : ImpSig S) where
  /-- No branch. -/
  | nil
  /-- `orfind ū <= Ñ suchthat defined(defd) && c then k`, followed by the branches `rest`. -/
  | cons (us : List (Var × ParamId)) (defd : List (Var × List (Exp S))) (c : Exp S)
      (k : Body S Imp) (rest : Branches S Imp)

end

deriving instance DecidableEq for Body, Branches

/-- Oracle sets over the exported interface `I`: the empty set, two sets in parallel, a set
replicated `foreach i <= n`, and an oracle declaration with its typed arguments, its body and
its guard. -/
inductive OSet (S : CvSig) (Imp : ImpSig S) (I : CvIface) where
  /-- The empty oracle set. -/
  | nil
  /-- Two oracle sets in parallel. -/
  | par (Q₁ Q₂ : OSet S Imp I)
  /-- `foreach i <= n do Q`. -/
  | repl (i : RepIdx) (n : ParamId) (Q : OSet S Imp I)
  /-- `o(x̃ : t̃) [guard] := body`. The guard is a conjunction of Boolean terms, read against
  the memory at the indices of an instance with the arguments of the call written there; a call
  is accepted only when every term of its guard is true, and a refused call leaves the instance
  unused. The empty guard, the default, is true. -/
  | decl (o : I.Orc) (args : List (Var × S.Ty)) (body : Body S Imp) (guard : List (Exp S) := [])
  deriving DecidableEq

/-- A package with imports `Imp` and exports `I`: the draws of its first activation, its cells
with their types and initial values, the oracle set available at the start, and the oracle sets
made available by the returns of each site. -/
structure Pkg (S : CvSig) (Imp : ImpSig S) (I : CvIface) where
  /-- Variables drawn at the first activation, with their types. -/
  init : List (Var × S.Ty)
  /-- Cells with their types and initial values. -/
  cells : List (CellId × S.Ty × Exp S)
  /-- The oracle set available at the start. -/
  oracles : OSet S Imp I
  /-- The oracle set made available by a `return` of each site. -/
  sites : List (Site × OSet S Imp I)
  deriving DecidableEq

/-- A game: a package without imports. -/
abbrev Game (S : CvSig) (I : CvIface) := Pkg S (ImpSig.empty S) I

/-! ## Evaluation of terms -/

/-- An environment of evaluation: the arrays and their definedness, the current values of the
replication indices and the cells. -/
structure ExpEnv (S : CvSig) where
  /-- The value of `x[ṽ]`. -/
  read : Var → List (Val S) → Val S
  /-- Whether `x[ṽ]` is defined. -/
  defd : Var → List (Val S) → Bool
  /-- The current values of the replication indices. -/
  idx : RepIdx → ℕ
  /-- The current values of the cells. -/
  cell : CellId → Val S

variable {S : CvSig}

mutual

/-- The value of a term in an environment. -/
def Exp.eval (e : ExpEnv S) : Exp S → Val S
  | .var x ix => e.read x (Exp.evalList e ix)
  | .idx i => S.idxVal (e.idx i)
  | .cell c => e.cell c
  | .isDef x ix => S.boolVal (e.defd x (Exp.evalList e ix))
  | .app f args => S.interp f (Exp.evalList e args)

/-- The values of a list of terms in an environment. -/
def Exp.evalList (e : ExpEnv S) : List (Exp S) → List (Val S)
  | [] => []
  | m :: ms => m.eval e :: Exp.evalList e ms

end

/-- `Exp.evalList` maps `Exp.eval`. -/
theorem Exp.evalList_eq_map (e : ExpEnv S) (ms : List (Exp S)) :
    Exp.evalList e ms = ms.map (Exp.eval e) := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [Exp.evalList, ih]

/-! ## Substitution -/

mutual

/-- Substitution: every array read `x[Ĩ]` becomes `σ x Ĩ'`, where `Ĩ'` is the substituted index
list, and every replication index `i` becomes `τ i`. -/
def Exp.subst (σ : Var → List (Exp S) → Exp S) (τ : RepIdx → Exp S) : Exp S → Exp S
  | .var x ix => σ x (Exp.substList σ τ ix)
  | .idx i => τ i
  | .cell c => .cell c
  | .isDef x ix => .isDef x (Exp.substList σ τ ix)
  | .app f args => .app f (Exp.substList σ τ args)

/-- Substitution in a list of terms. -/
def Exp.substList (σ : Var → List (Exp S) → Exp S) (τ : RepIdx → Exp S) :
    List (Exp S) → List (Exp S)
  | [] => []
  | m :: ms => m.subst σ τ :: Exp.substList σ τ ms

end

/-- `Exp.substList` maps `Exp.subst`. -/
theorem Exp.substList_eq_map (σ : Var → List (Exp S) → Exp S) (τ : RepIdx → Exp S)
    (ms : List (Exp S)) : Exp.substList σ τ ms = ms.map (Exp.subst σ τ) := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [Exp.substList, ih]

section EvalSubst

variable {σ : Var → List (Exp S) → Exp S} {τ : RepIdx → Exp S} {e e' : ExpEnv S}

mutual

/-- Evaluation commutes with substitution: a substituted term evaluates at `e` as the term at an
environment `e'` that reads `σ` and `τ` at `e`. -/
theorem Exp.eval_subst (hσ : ∀ x ms, (σ x ms).eval e = e'.read x (Exp.evalList e ms))
    (hτ : ∀ i, (τ i).eval e = S.idxVal (e'.idx i)) (hd : e'.defd = e.defd)
    (hc : e'.cell = e.cell) : ∀ m : Exp S, (m.subst σ τ).eval e = m.eval e'
  | .var x ix => by
    rw [Exp.subst, hσ, Exp.eval, Exp.evalList_subst hσ hτ hd hc ix]
  | .idx i => by rw [Exp.subst, hτ, Exp.eval]
  | .cell c => by rw [Exp.subst, Exp.eval, Exp.eval, hc]
  | .isDef x ix => by
    rw [Exp.subst, Exp.eval, Exp.eval, Exp.evalList_subst hσ hτ hd hc ix, hd]
  | .app f args => by
    rw [Exp.subst, Exp.eval, Exp.eval, Exp.evalList_subst hσ hτ hd hc args]

/-- Evaluation commutes with substitution, on lists of terms. -/
theorem Exp.evalList_subst (hσ : ∀ x ms, (σ x ms).eval e = e'.read x (Exp.evalList e ms))
    (hτ : ∀ i, (τ i).eval e = S.idxVal (e'.idx i)) (hd : e'.defd = e.defd)
    (hc : e'.cell = e.cell) :
    ∀ ms : List (Exp S), Exp.evalList e (Exp.substList σ τ ms) = Exp.evalList e' ms
  | [] => rfl
  | m :: ms => by
    rw [Exp.substList, Exp.evalList, Exp.evalList, Exp.eval_subst hσ hτ hd hc m,
      Exp.evalList_subst hσ hτ hd hc ms]

end

end EvalSubst

/-! ## Occurrences -/

mutual

/-- Whether the variable `x` occurs in a term, read or tested for definedness. -/
def Exp.occurs (x : Var) : Exp S → Bool
  | .var y ix => y == x || Exp.occursList x ix
  | .idx _ => false
  | .cell _ => false
  | .isDef y ix => y == x || Exp.occursList x ix
  | .app _ args => Exp.occursList x args

/-- Whether the variable `x` occurs in a list of terms. -/
def Exp.occursList (x : Var) : List (Exp S) → Bool
  | [] => false
  | m :: ms => m.occurs x || Exp.occursList x ms

end

/-- `Exp.occursList` is `List.any` of `Exp.occurs`. -/
theorem Exp.occursList_eq_any (x : Var) (ms : List (Exp S)) :
    Exp.occursList x ms = ms.any (Exp.occurs x) := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [Exp.occursList, ih]

section Congr

variable {e e' : ExpEnv S}

mutual

/-- A term evaluates equally at two environments that agree on the indices, the cells, and the
arrays of the variables occurring in it. -/
theorem Exp.eval_congr (hi : e.idx = e'.idx) (hc : e.cell = e'.cell) : ∀ m : Exp S,
    (∀ x, m.occurs x = true → e.read x = e'.read x ∧ e.defd x = e'.defd x) →
    m.eval e = m.eval e'
  | .var y ix, h => by
    have hy := h y (by simp [Exp.occurs])
    have hix := Exp.evalList_congr hi hc ix fun x hx => h x (by simp [Exp.occurs, hx])
    rw [Exp.eval, Exp.eval, hix, hy.1]
  | .idx i, _ => by rw [Exp.eval, Exp.eval, hi]
  | .cell c, _ => by rw [Exp.eval, Exp.eval, hc]
  | .isDef y ix, h => by
    have hy := h y (by simp [Exp.occurs])
    have hix := Exp.evalList_congr hi hc ix fun x hx => h x (by simp [Exp.occurs, hx])
    rw [Exp.eval, Exp.eval, hix, hy.2]
  | .app f args, h => by
    have hargs := Exp.evalList_congr hi hc args fun x hx => h x (by simp [Exp.occurs, hx])
    rw [Exp.eval, Exp.eval, hargs]

/-- `Exp.eval_congr` on lists of terms. -/
theorem Exp.evalList_congr (hi : e.idx = e'.idx) (hc : e.cell = e'.cell) :
    ∀ ms : List (Exp S),
    (∀ x, Exp.occursList x ms = true → e.read x = e'.read x ∧ e.defd x = e'.defd x) →
    Exp.evalList e ms = Exp.evalList e' ms
  | [], _ => rfl
  | m :: ms, h => by
    have hm := Exp.eval_congr hi hc m fun x hx => h x (by simp [Exp.occursList, hx])
    have hms := Exp.evalList_congr hi hc ms fun x hx => h x (by simp [Exp.occursList, hx])
    rw [Exp.evalList, Exp.evalList, hm, hms]

end

end Congr

section OccursSubst

variable {x : Var} {σ : Var → List (Exp S) → Exp S} {τ : RepIdx → Exp S}

mutual

/-- A variable that occurs neither in a term nor in the terms substituted for it does not occur
in the substituted term. -/
theorem Exp.occurs_subst_eq_false
    (hσ : ∀ y ms, Exp.occursList x ms = false → y ≠ x → (σ y ms).occurs x = false)
    (hτ : ∀ i, (τ i).occurs x = false) :
    ∀ m : Exp S, m.occurs x = false → (m.subst σ τ).occurs x = false
  | .var y ix, h => by
    simp only [Exp.occurs, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
    rw [Exp.subst]
    exact hσ y _ (Exp.occursList_subst_eq_false hσ hτ ix h.2) h.1
  | .idx i, _ => by rw [Exp.subst]; exact hτ i
  | .cell c, _ => by rw [Exp.subst, Exp.occurs]
  | .isDef y ix, h => by
    simp only [Exp.occurs, Bool.or_eq_false_iff] at h
    rw [Exp.subst, Exp.occurs, h.1, Exp.occursList_subst_eq_false hσ hτ ix h.2, Bool.or_false]
  | .app f args, h => by
    rw [Exp.occurs] at h
    rw [Exp.subst, Exp.occurs, Exp.occursList_subst_eq_false hσ hτ args h]

/-- `Exp.occurs_subst_eq_false` on lists of terms. -/
theorem Exp.occursList_subst_eq_false
    (hσ : ∀ y ms, Exp.occursList x ms = false → y ≠ x → (σ y ms).occurs x = false)
    (hτ : ∀ i, (τ i).occurs x = false) :
    ∀ ms : List (Exp S), Exp.occursList x ms = false →
      Exp.occursList x (Exp.substList σ τ ms) = false
  | [], _ => rfl
  | m :: ms, h => by
    simp only [Exp.occursList, Bool.or_eq_false_iff] at h
    rw [Exp.substList, Exp.occursList, Exp.occurs_subst_eq_false hσ hτ m h.1,
      Exp.occursList_subst_eq_false hσ hτ ms h.2, Bool.or_false]

end

end OccursSubst

mutual

/-- Whether the variable `x` occurs in a pattern, bound or read. Defined by structural recursion,
so that `decide` and the kernel evaluate it; `Pat.occurs_app` states its equation at an
application through `List.attach`, as the definition by well-founded recursion had it. -/
def Pat.occurs (x : Var) : Pat S → Bool
  | .var y _ => y == x
  | .app _ ps => Pat.occursList x ps
  | .eq m => m.occurs x

/-- Whether the variable `x` occurs in a list of patterns. -/
def Pat.occursList (x : Var) : List (Pat S) → Bool
  | [] => false
  | p :: ps => p.occurs x || Pat.occursList x ps

end

/-- `Pat.occursList` is `List.any` of `Pat.occurs`. -/
theorem Pat.occursList_eq_any (x : Var) (ps : List (Pat S)) :
    Pat.occursList x ps = ps.any (Pat.occurs x) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (p.occurs x || ·) ih

/-- The equation of `Pat.occurs` at a function symbol applied to patterns. -/
theorem Pat.occurs_app (x : Var) (f : S.Fn) (ps : List (Pat S)) :
    (Pat.app f ps).occurs x = ps.attach.any fun ⟨p, _⟩ => p.occurs x := by
  change Pat.occursList x ps = _
  rw [Pat.occursList_eq_any]; simp

variable {Imp : ImpSig S} {I : CvIface}

mutual

/-- Whether the variable `x` occurs in a body: read in a term, or bound. -/
def Body.occurs (x : Var) : Body S Imp → Bool
  | .ret ms _ => Exp.occursList x ms
  | .yield => false
  | .abort _ => false
  | .sample y _ k => y == x || k.occurs x
  | .assign y m k => y == x || m.occurs x || k.occurs x
  | .letPat p m k₁ k₂ => p.occurs x || m.occurs x || k₁.occurs x || k₂.occurs x
  | .setCell _ m k => m.occurs x || k.occurs x
  | .ite c k₁ k₂ => c.occurs x || k₁.occurs x || k₂.occurs x
  | .find bs k => Branches.occurs x bs || k.occurs x
  | .event _ ms k => Exp.occursList x ms || k.occurs x
  | .insert _ ms k => Exp.occursList x ms || k.occurs x
  | .get _ ps c k₁ k₂ =>
    ps.any (Pat.occurs x) || c.occurs x || k₁.occurs x || k₂.occurs x
  | .call xs _ ms k => xs.contains x || Exp.occursList x ms || k.occurs x
  | .hybrid _ _ b₁ b₀ => b₁.occurs x || b₀.occurs x

/-- Whether the variable `x` occurs in the branches of a `find`. -/
def Branches.occurs (x : Var) : Branches S Imp → Bool
  | .nil => false
  | .cons us defd c k rest =>
    us.any (·.1 == x) || defd.any (fun d => d.1 == x || Exp.occursList x d.2) ||
      c.occurs x || k.occurs x || Branches.occurs x rest

end

mutual

/-- Whether a body draws a random value. -/
def Body.hasSample : Body S Imp → Bool
  | .ret _ _ | .yield | .abort _ => false
  | .sample .. => true
  | .assign _ _ k | .setCell _ _ k | .event _ _ k | .insert _ _ k | .call _ _ _ k => k.hasSample
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ =>
    k₁.hasSample || k₂.hasSample
  | .find bs k => Branches.hasSample bs || k.hasSample

/-- Whether a branch of a `find` draws a random value. -/
def Branches.hasSample : Branches S Imp → Bool
  | .nil => false
  | .cons _ _ _ k rest => k.hasSample || Branches.hasSample rest

end

mutual

/-- Whether a body calls an imported oracle. -/
def Body.hasCall : Body S Imp → Bool
  | .ret _ _ | .yield | .abort _ => false
  | .call .. => true
  | .sample _ _ k | .assign _ _ k | .setCell _ _ k | .event _ _ k | .insert _ _ k => k.hasCall
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ =>
    k₁.hasCall || k₂.hasCall
  | .find bs k => Branches.hasCall bs || k.hasCall

/-- Whether a branch of a `find` calls an imported oracle. -/
def Branches.hasCall : Branches S Imp → Bool
  | .nil => false
  | .cons _ _ _ k rest => k.hasCall || Branches.hasCall rest

end

/-- Whether an oracle set draws a random value in a body. -/
def OSet.hasSample : OSet S Imp I → Bool
  | .nil => false
  | .par Q₁ Q₂ => Q₁.hasSample || Q₂.hasSample
  | .repl _ _ Q => Q.hasSample
  | .decl _ _ b _ => b.hasSample

/-! ## Substitution in bodies -/

/-- Substitution in a pattern: in the terms of its equality tests. -/
def Pat.subst (σ : Var → List (Exp S) → Exp S) (τ : RepIdx → Exp S) : Pat S → Pat S
  | .var y t => .var y t
  | .app f ps => .app f (ps.attach.map fun ⟨p, _⟩ => p.subst σ τ)
  | .eq m => .eq (m.subst σ τ)

mutual

/-- Substitution in every term of a body. Binders are left unchanged. -/
def Body.subst (σ : Var → List (Exp S) → Exp S) (τ : RepIdx → Exp S) :
    Body S Imp → Body S Imp
  | .ret ms s => .ret (Exp.substList σ τ ms) s
  | .yield => .yield
  | .abort e => .abort e
  | .sample y t k => .sample y t (k.subst σ τ)
  | .assign y m k => .assign y (m.subst σ τ) (k.subst σ τ)
  | .letPat p m k₁ k₂ => .letPat (p.subst σ τ) (m.subst σ τ) (k₁.subst σ τ) (k₂.subst σ τ)
  | .setCell c m k => .setCell c (m.subst σ τ) (k.subst σ τ)
  | .ite c k₁ k₂ => .ite (c.subst σ τ) (k₁.subst σ τ) (k₂.subst σ τ)
  | .find bs k => .find (Branches.subst σ τ bs) (k.subst σ τ)
  | .event e ms k => .event e (Exp.substList σ τ ms) (k.subst σ τ)
  | .insert t ms k => .insert t (Exp.substList σ τ ms) (k.subst σ τ)
  | .get t ps c k₁ k₂ =>
    .get t (ps.map (Pat.subst σ τ)) (c.subst σ τ) (k₁.subst σ τ) (k₂.subst σ τ)
  | .call xs q ms k => .call xs q (Exp.substList σ τ ms) (k.subst σ τ)
  | .hybrid i n b₁ b₀ => .hybrid i n (b₁.subst σ τ) (b₀.subst σ τ)

/-- Substitution in every term of the branches of a `find`. -/
def Branches.subst (σ : Var → List (Exp S) → Exp S) (τ : RepIdx → Exp S) :
    Branches S Imp → Branches S Imp
  | .nil => .nil
  | .cons us defd c k rest =>
    .cons us (defd.map fun d => (d.1, Exp.substList σ τ d.2)) (c.subst σ τ) (k.subst σ τ)
      (Branches.subst σ τ rest)

end

/-! ## Paths -/

/-- A position in a body or an oracle set: the indices of the children on the way down. -/
abbrev Path := List ℕ

/-- The `n`-th branch body of a `find`. -/
def Branches.child? : Branches S Imp → ℕ → Option (Body S Imp)
  | .nil, _ => none
  | .cons _ _ _ k _, 0 => some k
  | .cons _ _ _ _ rest, n + 1 => rest.child? n

/-- The number of branches of a `find`. -/
def Branches.length : Branches S Imp → ℕ
  | .nil => 0
  | .cons _ _ _ _ rest => rest.length + 1

/-- The branches with the body of the `n`-th branch replaced. -/
def Branches.setChild : Branches S Imp → ℕ → Body S Imp → Branches S Imp
  | .nil, _, _ => .nil
  | .cons us defd c _ rest, 0, b => .cons us defd c b rest
  | .cons us defd c k rest, n + 1, b => .cons us defd c k (rest.setChild n b)

/-- The `n`-th continuation of a body. The continuations of `find bs k` are the branch bodies,
then `k`. -/
def Body.child? : Body S Imp → ℕ → Option (Body S Imp)
  | .sample _ _ k, 0 | .assign _ _ k, 0 | .setCell _ _ k, 0 | .event _ _ k, 0
  | .insert _ _ k, 0 | .call _ _ _ k, 0 => some k
  | .letPat _ _ k₁ _, 0 | .ite _ k₁ _, 0 | .get _ _ _ k₁ _, 0 | .hybrid _ _ k₁ _, 0 => some k₁
  | .letPat _ _ _ k₂, 1 | .ite _ _ k₂, 1 | .get _ _ _ _ k₂, 1 | .hybrid _ _ _ k₂, 1 => some k₂
  | .find bs k, n => if n = bs.length then some k else bs.child? n
  | _, _ => none

/-- The body with its `n`-th continuation replaced by `b`; the body itself when it has no
`n`-th continuation. -/
def Body.setChild : Body S Imp → ℕ → Body S Imp → Body S Imp
  | .sample x t _, 0, b => .sample x t b
  | .assign x m _, 0, b => .assign x m b
  | .setCell c m _, 0, b => .setCell c m b
  | .event e ms _, 0, b => .event e ms b
  | .insert t ms _, 0, b => .insert t ms b
  | .call xs q ms _, 0, b => .call xs q ms b
  | .letPat p m _ k₂, 0, b => .letPat p m b k₂
  | .ite c _ k₂, 0, b => .ite c b k₂
  | .get t ps c _ k₂, 0, b => .get t ps c b k₂
  | .hybrid i n' _ b₀, 0, b => .hybrid i n' b b₀
  | .letPat p m k₁ _, 1, b => .letPat p m k₁ b
  | .ite c k₁ _, 1, b => .ite c k₁ b
  | .get t ps c k₁ _, 1, b => .get t ps c k₁ b
  | .hybrid i n' b₁ _, 1, b => .hybrid i n' b₁ b
  | .find bs k, n, b => if n = bs.length then .find bs b else .find (bs.setChild n b) k
  | b', _, _ => b'

/-- The subbody at a path. -/
def Body.at? (b : Body S Imp) : Path → Option (Body S Imp)
  | [] => some b
  | n :: p => (b.child? n).bind fun c => c.at? p

/-- The body with the subbody at a path replaced by `b'`; the body itself when the path leads
nowhere. -/
def Body.replace (b : Body S Imp) (p : Path) (b' : Body S Imp) : Body S Imp :=
  match p with
  | [] => b'
  | n :: p => match b.child? n with
    | some c => b.setChild n (c.replace p b')
    | none => b

/-- Replacing the `n`-th branch body of a `find` makes it the new `n`-th branch body. -/
theorem Branches.child?_setChild : ∀ (bs : Branches S Imp) (n : ℕ) (b : Body S Imp),
    (bs.child? n).isSome → (bs.setChild n b).child? n = some b
  | .nil, _, _, h => by simp [Branches.child?] at h
  | .cons .., 0, _, _ => rfl
  | .cons _ _ _ _ rest, n + 1, b, h => Branches.child?_setChild rest n b h

/-- Replacing the `n`-th branch body keeps the number of branches. -/
theorem Branches.length_setChild : ∀ (bs : Branches S Imp) (n : ℕ) (b : Body S Imp),
    (bs.setChild n b).length = bs.length
  | .nil, _, _ => rfl
  | .cons .., 0, _ => rfl
  | .cons _ _ _ _ rest, n + 1, b => by
    simp only [Branches.setChild, Branches.length, Branches.length_setChild rest n b]

/-- A branch index has a branch body exactly below the number of branches. -/
theorem Branches.child?_isSome_iff : ∀ (bs : Branches S Imp) (n : ℕ),
    (bs.child? n).isSome ↔ n < bs.length
  | .nil, _ => by simp [Branches.child?, Branches.length]
  | .cons .., 0 => by simp [Branches.child?, Branches.length]
  | .cons _ _ _ _ rest, n + 1 => by
    simp [Branches.child?, Branches.length, Branches.child?_isSome_iff rest n]

/-- Replacing an existing continuation makes it the new continuation. -/
theorem Body.child?_setChild (b : Body S Imp) (n : ℕ) (c : Body S Imp)
    (h : (b.child? n).isSome) : (b.setChild n c).child? n = some c := by
  cases b with
  | find bs k =>
    simp only [Body.child?, Body.setChild] at h ⊢
    split_ifs at h ⊢ <;> simp_all [Branches.child?_setChild, Branches.length_setChild]
  | _ => rcases n with _ | _ | n <;> first | rfl | exact absurd h Bool.false_ne_true

/-- The subbody at the path of a replacement is the replacing body. -/
theorem Body.at?_replace (b : Body S Imp) (p : Path) (b' : Body S Imp) (h : (b.at? p).isSome) :
    (b.replace p b').at? p = some b' := by
  induction p generalizing b with
  | nil => rfl
  | cons n p ih =>
    cases hc : b.child? n with
    | none => simp [Body.at?, hc] at h
    | some c =>
      simp only [Body.at?, hc, Option.bind_some] at h
      simp [Body.replace, Body.at?, hc, Body.child?_setChild b n _ (by simp [hc]), ih c h]

/-- The body at a path of an oracle set: the path descends through `par` (children `0` and `1`)
and `repl` (child `0`) to a declaration, and continues as a path in its body. -/
def OSet.at? : OSet S Imp I → Path → Option (Body S Imp)
  | .par Q₁ _, 0 :: p => Q₁.at? p
  | .par _ Q₂, 1 :: p => Q₂.at? p
  | .repl _ _ Q, 0 :: p => Q.at? p
  | .decl _ _ b _, p => b.at? p
  | _, _ => none

/-- The oracle set with the body at a path replaced by `b'`; the set itself when the path leads
nowhere. -/
def OSet.replace : OSet S Imp I → Path → Body S Imp → OSet S Imp I
  | .par Q₁ Q₂, 0 :: p, b' => .par (Q₁.replace p b') Q₂
  | .par Q₁ Q₂, 1 :: p, b' => .par Q₁ (Q₂.replace p b')
  | .repl i n Q, 0 :: p, b' => .repl i n (Q.replace p b')
  | .decl o xs b g, p, b' => .decl o xs (b.replace p b') g
  | Q, _, _ => Q

/-- The body at the path of a replacement in an oracle set is the replacing body. -/
theorem OSet.at?_replace (Q : OSet S Imp I) (p : Path) (b' : Body S Imp)
    (h : (Q.at? p).isSome) : (Q.replace p b').at? p = some b' := by
  induction Q generalizing p with
  | nil => simp [OSet.at?] at h
  | par Q₁ Q₂ ih₁ ih₂ =>
    rcases p with _ | ⟨_ | _ | n, p⟩ <;> simp_all [OSet.at?, OSet.replace]
  | repl i n Q ih => rcases p with _ | ⟨_ | n, p⟩ <;> simp_all [OSet.at?, OSet.replace]
  | decl o xs b g => exact Body.at?_replace b p b' h

/-- The oracle set of a package at a site: the initial oracle set at `none`, the first set
recorded for the site otherwise. -/
def Pkg.oset? (P : Pkg S Imp I) : Option Site → Option (OSet S Imp I)
  | none => some P.oracles
  | some s => (P.sites.find? (·.1 == s)).map (·.2)

/-- The body at a path of the oracle set of a site of a package. -/
def Pkg.at? (P : Pkg S Imp I) (s : Option Site) (p : Path) : Option (Body S Imp) :=
  (P.oset? s).bind fun Q => Q.at? p

/-- The package with the body at a path of the oracle set of a site replaced by `b'`. -/
def Pkg.replace (P : Pkg S Imp I) (s : Option Site) (p : Path) (b' : Body S Imp) :
    Pkg S Imp I :=
  match s with
  | none => { P with oracles := P.oracles.replace p b' }
  | some s =>
    { P with sites := P.sites.map fun e => if e.1 == s then (e.1, e.2.replace p b') else e }

end CatCrypt.GameLang
