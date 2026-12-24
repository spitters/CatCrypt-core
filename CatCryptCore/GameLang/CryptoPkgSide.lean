/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.CryptoPkgPlug
public import CatCryptCore.GameLang.Pass.MapBody

/-!
# The side game of a side package and the relocation of its bodies

The inlining theorem for `Pkg.plugPkg` compares a plugged context with the context linked to the
replication `!_q L` of a side package. It goes through the side game `Pkg.sideKeyed`, a keyed game
without history: each call runs the body of its operation at the call index `0` from a memory
built from the keys, the cells and the tables of `L`, and keeps the cells and the tables only.

* The side conditions: `Pkg.sideOk` on the side alone (every declaration of an operation is
  replicated by the parameter of the operation; its body reads the call index only in the index
  list of an argument or a temporary, reads its arguments, its temporaries and the keys at the
  empty index list only, and reads and writes cells of `L` only; the arguments of an operation are
  not temporaries of another operation), and `Pkg.plugSepOk` on a context and a side (disjoint
  cells and tables, no guard reading a tagged temporary).
* The relocation lemma `Body.sim_reloc`: a side body with its arguments substituted and its
  temporaries renamed, run at host indices from a host memory, simulates the body run at side
  indices from a side memory related by `RelocRel`.
* `Body.run_retAssign`: a side body with its returns replaced by assignments runs as the body
  followed by the writes of the returned values.
* `Pkg.repl_oracle_sideKeyed`, `Pkg.accept_repl_sideKeyed`: within the grade, the replication of a
  side package accepts as its side game.

## Main results

* `OSet.sideDecl?`, `Exp.idxCur`, `Exp.readsIn`, `Exp.cellIds`, `Body.idxCur`, `Body.readsIn`,
  `Body.cellIds`, `Body.tblNames`, `Pkg.sideOk`, `Pkg.plugSepOk` — the side conditions.
* `Pkg.sideOk_decl`, `Pkg.inst?_sideOk` — their extraction at a declaration and an instance.
* `Pkg.sideMem`, `Pkg.sideKeyed`, `Pkg.sideKeyed_oracle` — the side game.
* `Reloc`, `RelocRel`, `Exp.eval_reloc`, `Body.sim_reloc` — relocation.
* `Body.run_retAssign` — returns as assignments.
* `Pkg.repl_oracle_sideKeyed`, `Pkg.accept_repl_sideKeyed` — replication and side game.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent

variable {S : CvSig}

/-! ## Checks on terms and patterns -/

section Checks

mutual

/-- Whether the replication index `i` occurs in a term only as the index list `[i]` of a read of
a variable of `as`: no bare index term, and every read of a variable of `as` at `[i]`. -/
def Exp.idxCur (as : List Var) (i : RepIdx) : Exp S → Bool
  | .var x ix => if as.contains x then ix == [.idx i] else Exp.idxCurList as i ix
  | .idx _ => false
  | .cell _ => true
  | .isDef x ix => if as.contains x then ix == [.idx i] else Exp.idxCurList as i ix
  | .app _ args => Exp.idxCurList as i args

/-- `Exp.idxCur` on every term of a list. -/
def Exp.idxCurList (as : List Var) (i : RepIdx) : List (Exp S) → Bool
  | [] => true
  | m :: ms => m.idxCur as i && Exp.idxCurList as i ms

end

mutual

/-- Whether a term reads only the variables `as`, and the variables `ks` at the empty index list;
a definedness test reads only the variables `ks` at the empty index list. -/
def Exp.readsIn (as ks : List Var) : Exp S → Bool
  | .var x ix => (as.contains x || (ks.contains x && ix.isEmpty)) && Exp.readsInList as ks ix
  | .idx _ => true
  | .cell _ => true
  | .isDef x ix => ks.contains x && ix.isEmpty
  | .app _ args => Exp.readsInList as ks args

/-- `Exp.readsIn` on every term of a list. -/
def Exp.readsInList (as ks : List Var) : List (Exp S) → Bool
  | [] => true
  | m :: ms => m.readsIn as ks && Exp.readsInList as ks ms

end

mutual

/-- The cells a term reads. -/
def Exp.cellIds : Exp S → List CellId
  | .var _ ix => Exp.cellIdsList ix
  | .idx _ => []
  | .cell c => [c]
  | .isDef _ ix => Exp.cellIdsList ix
  | .app _ args => Exp.cellIdsList args

/-- The cells the terms of a list read. -/
def Exp.cellIdsList : List (Exp S) → List CellId
  | [] => []
  | m :: ms => m.cellIds ++ Exp.cellIdsList ms

end

mutual

/-- `Exp.idxCur` on the terms of the equality tests of a pattern. -/
def Pat.idxCur (as : List Var) (i : RepIdx) : Pat S → Bool
  | .var _ _ => true
  | .app _ ps => Pat.idxCurList as i ps
  | .eq m => m.idxCur as i

/-- `Pat.idxCur` on every pattern of a list. -/
def Pat.idxCurList (as : List Var) (i : RepIdx) : List (Pat S) → Bool
  | [] => true
  | p :: ps => p.idxCur as i && Pat.idxCurList as i ps

end

mutual

/-- `Exp.readsIn` on the terms of the equality tests of a pattern. -/
def Pat.readsIn (as ks : List Var) : Pat S → Bool
  | .var _ _ => true
  | .app _ ps => Pat.readsInList as ks ps
  | .eq m => m.readsIn as ks

/-- `Pat.readsIn` on every pattern of a list. -/
def Pat.readsInList (as ks : List Var) : List (Pat S) → Bool
  | [] => true
  | p :: ps => p.readsIn as ks && Pat.readsInList as ks ps

end

mutual

/-- The cells the equality tests of a pattern read. -/
def Pat.cellIds : Pat S → List CellId
  | .var _ _ => []
  | .app _ ps => Pat.cellIdsList ps
  | .eq m => m.cellIds

/-- The cells the patterns of a list read. -/
def Pat.cellIdsList : List (Pat S) → List CellId
  | [] => []
  | p :: ps => p.cellIds ++ Pat.cellIdsList ps

end

end Checks

/-! ## Checks on bodies, oracle sets and packages -/

section BodyChecks

variable {Imp : ImpSig S} {I : CvIface}

/-- `Exp.idxCur` on every term of a side body; false outside the side fragment. -/
def Body.idxCur (as : List Var) (i : RepIdx) : Body S Imp → Bool
  | .ret ms _ => Exp.idxCurList as i ms
  | .sample _ _ k => k.idxCur as i
  | .assign _ m k => m.idxCur as i && k.idxCur as i
  | .setCell _ m k => m.idxCur as i && k.idxCur as i
  | .letPat p m k₁ k₂ => p.idxCur as i && m.idxCur as i && k₁.idxCur as i && k₂.idxCur as i
  | .ite c k₁ k₂ => c.idxCur as i && k₁.idxCur as i && k₂.idxCur as i
  | .insert _ ms k => Exp.idxCurList as i ms && k.idxCur as i
  | .get _ ps c k₁ k₂ =>
    Pat.idxCurList as i ps && c.idxCur as i && k₁.idxCur as i && k₂.idxCur as i
  | _ => false

/-- `Exp.readsIn` on every term of a side body; false outside the side fragment. -/
def Body.readsIn (as ks : List Var) : Body S Imp → Bool
  | .ret ms _ => Exp.readsInList as ks ms
  | .sample _ _ k => k.readsIn as ks
  | .assign _ m k => m.readsIn as ks && k.readsIn as ks
  | .setCell _ m k => m.readsIn as ks && k.readsIn as ks
  | .letPat p m k₁ k₂ => p.readsIn as ks && m.readsIn as ks && k₁.readsIn as ks && k₂.readsIn as ks
  | .ite c k₁ k₂ => c.readsIn as ks && k₁.readsIn as ks && k₂.readsIn as ks
  | .insert _ ms k => Exp.readsInList as ks ms && k.readsIn as ks
  | .get _ ps c k₁ k₂ =>
    Pat.readsInList as ks ps && c.readsIn as ks && k₁.readsIn as ks && k₂.readsIn as ks
  | _ => false

mutual

/-- The cells a body reads or writes. -/
def Body.cellIds : Body S Imp → List CellId
  | .ret ms _ => Exp.cellIdsList ms
  | .yield | .abort _ => []
  | .sample _ _ k => k.cellIds
  | .assign _ m k => m.cellIds ++ k.cellIds
  | .letPat p m k₁ k₂ => p.cellIds ++ m.cellIds ++ k₁.cellIds ++ k₂.cellIds
  | .setCell c m k => c :: m.cellIds ++ k.cellIds
  | .ite c k₁ k₂ => c.cellIds ++ k₁.cellIds ++ k₂.cellIds
  | .find bs k => Branches.cellIds bs ++ k.cellIds
  | .event _ ms k => Exp.cellIdsList ms ++ k.cellIds
  | .insert _ ms k => Exp.cellIdsList ms ++ k.cellIds
  | .get _ ps c k₁ k₂ => Pat.cellIdsList ps ++ c.cellIds ++ k₁.cellIds ++ k₂.cellIds
  | .call _ _ ms k => Exp.cellIdsList ms ++ k.cellIds
  | .hybrid _ _ b₁ b₀ => b₁.cellIds ++ b₀.cellIds

/-- The cells the branches of a `find` read or write. -/
def Branches.cellIds : Branches S Imp → List CellId
  | .nil => []
  | .cons _ defd c k rest =>
    (defd.flatMap fun d => Exp.cellIdsList d.2) ++ c.cellIds ++ k.cellIds ++
      Branches.cellIds rest

end

mutual

/-- The tables a body inserts into or looks up. -/
def Body.tblNames : Body S Imp → List S.TblName
  | .ret _ _ | .yield | .abort _ => []
  | .sample _ _ k | .assign _ _ k | .setCell _ _ k | .event _ _ k | .call _ _ _ k => k.tblNames
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .hybrid _ _ k₁ k₂ => k₁.tblNames ++ k₂.tblNames
  | .find bs k => Branches.tblNames bs ++ k.tblNames
  | .insert t _ k => t :: k.tblNames
  | .get t _ _ k₁ k₂ => t :: (k₁.tblNames ++ k₂.tblNames)

/-- The tables the branches of a `find` insert into or look up. -/
def Branches.tblNames : Branches S Imp → List S.TblName
  | .nil => []
  | .cons _ _ _ k rest => k.tblNames ++ Branches.tblNames rest

end

mutual

/-- The call sites of a body: the variables each call defines and its operation. -/
def Body.callSites : Body S Imp → List (List Var × Imp.Op)
  | .ret _ _ | .yield | .abort _ => []
  | .sample _ _ k | .assign _ _ k | .setCell _ _ k | .event _ _ k | .insert _ _ k => k.callSites
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ =>
    k₁.callSites ++ k₂.callSites
  | .find bs k => Branches.callSites bs ++ k.callSites
  | .call xs o _ k => (xs, o) :: k.callSites

/-- The call sites of the branches of a `find`. -/
def Branches.callSites : Branches S Imp → List (List Var × Imp.Op)
  | .nil => []
  | .cons _ _ _ k rest => k.callSites ++ Branches.callSites rest

end

/-- Whether a body reads and writes only the cells `Cs`. -/
def Body.cellsIn (Cs : List CellId) (b : Body S Imp) : Bool := b.cellIds.all (Cs.contains ·)

/-- The cells of the bodies and guards of an oracle set. -/
def OSet.cellIds : OSet S Imp I → List CellId
  | .nil => []
  | .par Q₁ Q₂ => Q₁.cellIds ++ Q₂.cellIds
  | .repl _ _ Q => Q.cellIds
  | .decl _ _ b g => b.cellIds ++ Exp.cellIdsList g

/-- The tables of the bodies of an oracle set. -/
def OSet.tblNames : OSet S Imp I → List S.TblName
  | .nil => []
  | .par Q₁ Q₂ => Q₁.tblNames ++ Q₂.tblNames
  | .repl _ _ Q => Q.tblNames
  | .decl _ _ b _ => b.tblNames

/-- The call sites of the bodies of an oracle set. -/
def OSet.callSites : OSet S Imp I → List (List Var × Imp.Op)
  | .nil => []
  | .par Q₁ Q₂ => Q₁.callSites ++ Q₂.callSites
  | .repl _ _ Q => Q.callSites
  | .decl _ _ b _ => b.callSites

/-- The guards of the declarations of an oracle set. -/
def OSet.guards : OSet S Imp I → List (Exp S)
  | .nil => []
  | .par Q₁ Q₂ => Q₁.guards ++ Q₂.guards
  | .repl _ _ Q => Q.guards
  | .decl _ _ _ g => g

/-- The cells of a package: its declared cells, and the cells of the bodies and guards of its
oracle sets. -/
def Pkg.cellIds (P : Pkg S Imp I) : List CellId :=
  P.cells.map Prod.fst ++ P.oracles.cellIds ++ P.sites.flatMap fun e => e.2.cellIds

/-- The tables of a package: the tables of the bodies of its oracle sets. -/
def Pkg.tblNames (P : Pkg S Imp I) : List S.TblName :=
  P.oracles.tblNames ++ P.sites.flatMap fun e => e.2.tblNames

/-- The guards of the oracle sets of a package. -/
def Pkg.guards (P : Pkg S Imp I) : List (Exp S) :=
  P.oracles.guards ++ P.sites.flatMap fun e => e.2.guards

/-- The call sites of the oracle sets of a package. -/
def Pkg.callSites (P : Pkg S Imp I) : List (List Var × Imp.Op) :=
  P.oracles.callSites ++ P.sites.flatMap fun e => e.2.callSites

end BodyChecks

/-! ## The side conditions -/

section SideOk

variable {Imp : ImpSig S} {Op : Type} [DecidableEq Op] {q : Op → ℕ}

/-- The replication index, the replication parameter, the arguments and the body of the first
declaration of the oracle `o` of the shape `repl i n (decl o xs b)` in an oracle set. -/
def OSet.sideDecl? {J : CvIface} (o : J.Orc) :
    OSet S Imp J → Option (RepIdx × ParamId × List (Var × S.Ty) × Body S Imp)
  | .nil => none
  | .par Q₁ Q₂ => (Q₁.sideDecl? o).or (Q₂.sideDecl? o)
  | .repl i n Q => match Q with
    | .decl o' xs b _ => if o' = o then some (i, n, xs, b) else none
    | _ => none
  | .decl .. => none

/-- The declarations of the shape `repl i n (decl o xs b)` of an oracle set, as operations with
their arguments and bodies. -/
def OSet.sideDecls {J : CvIface} : OSet S Imp J → List (J.Orc × List (Var × S.Ty) × Body S Imp)
  | .nil => []
  | .par Q₁ Q₂ => Q₁.sideDecls ++ Q₂.sideDecls
  | .repl _ _ Q => match Q with
    | .decl o xs b _ => [(o, xs, b)]
    | _ => []
  | .decl .. => []

/-- The side conditions of an oracle set: it is a parallel composition of declarations
`repl i (nq o) (decl o xs b)`, and each body `b` reads the index `i` only as the index list of a
read of an argument or a temporary (`Body.idxCur`), reads its arguments, its temporaries and the
variables `ks` at the empty index list only (`Body.readsIn`), and reads and writes the cells `Cs`
only (`Body.cellsIn`). -/
def OSet.sideOk (nq : Op → ParamId) (Cs ks : List ℕ) :
    OSet S Imp (slotIface S Op q) → Bool
  | .nil => true
  | .par Q₁ Q₂ => Q₁.sideOk nq Cs ks && Q₂.sideOk nq Cs ks
  | .repl i n Q => match Q with
    | .decl o xs b _ => decide (n = nq o) && b.idxCur (xs.map Prod.fst ++ b.defs) i &&
        b.readsIn (xs.map Prod.fst ++ b.defs) ks && b.cellsIn Cs
    | _ => false
  | .decl .. => false

/-- **The side conditions of a side package** with the replication parameters `nq`: the side
conditions of its oracle set (`OSet.sideOk`) with its cells and keys, and the arguments of the
declaration of an operation are not arguments or temporaries of a declaration of another
operation. -/
def Pkg.sideOk (L : Game S (slotIface S Op q)) (nq : Op → ParamId) : Bool :=
  L.oracles.sideOk nq (L.cells.map Prod.fst) (L.init.map Prod.fst) &&
    L.oracles.sideDecls.all fun d => L.oracles.sideDecls.all fun d' =>
      decide (d.1 = d'.1) ||
        (d.2.1.map Prod.fst).all fun a => !(d'.2.1.map Prod.fst ++ d'.2.2.defs).contains a

/-- The tagged temporaries of the call sites of a context: `plugTag xs t` for each call site
`xs <- call o(..)` and each temporary `t` of the declaration of `o` in `L`. -/
def Pkg.plugTags {I : CvIface} {q' : Imp.Op → ℕ} (C : Pkg S Imp I)
    (L : Game S (slotIface S Imp.Op q')) : List Var :=
  C.callSites.flatMap fun c => match L.oracles.declOf? c.2 with
    | some d => d.2.defs.map (plugTag c.1)
    | none => []

/-- **The separation conditions of a context and a side package.** The cells of the context are
not cells of `L`, the tables of the context are not tables of `L`, and no guard of the context
reads a tagged temporary of a call site. -/
def Pkg.plugSepOk {I : CvIface} {q' : Imp.Op → ℕ} (C : Pkg S Imp I)
    (L : Game S (slotIface S Imp.Op q')) : Bool :=
  C.cellIds.all (fun c => !(L.cells.map Prod.fst).contains c) &&
    C.tblNames.all (fun t => !L.tblNames.contains t) &&
    C.guards.all fun g => (C.plugTags L).all fun y => !g.occurs y

/-- A cell of a context passing `Pkg.plugSepOk` is not a cell of the side. -/
theorem Pkg.plugSepOk_cell {I : CvIface} {q' : Imp.Op → ℕ} {C : Pkg S Imp I}
    {L : Game S (slotIface S Imp.Op q')} (h : C.plugSepOk L = true) {c : CellId}
    (hc : c ∈ C.cellIds) : c ∉ L.cells.map Prod.fst := by
  simp only [Pkg.plugSepOk, Bool.and_eq_true, List.all_eq_true] at h
  simpa using h.1.1 c hc

/-- A table of a context passing `Pkg.plugSepOk` is not a table of the side. -/
theorem Pkg.plugSepOk_tbl {I : CvIface} {q' : Imp.Op → ℕ} {C : Pkg S Imp I}
    {L : Game S (slotIface S Imp.Op q')} (h : C.plugSepOk L = true) {t : S.TblName}
    (ht : t ∈ C.tblNames) : t ∉ L.tblNames := by
  simp only [Pkg.plugSepOk, Bool.and_eq_true, List.all_eq_true] at h
  simpa using h.1.2 t ht

/-- No guard of a context passing `Pkg.plugSepOk` reads a tagged temporary. -/
theorem Pkg.plugSepOk_guard {I : CvIface} {q' : Imp.Op → ℕ} {C : Pkg S Imp I}
    {L : Game S (slotIface S Imp.Op q')} (h : C.plugSepOk L = true) {g : Exp S}
    (hg : g ∈ C.guards) {y : Var} (hy : y ∈ C.plugTags L) : g.occurs y = false := by
  simp only [Pkg.plugSepOk, Bool.and_eq_true, List.all_eq_true] at h
  simpa using h.2 g hg y hy

/-- The declaration `OSet.sideDecl?` finds is one of `OSet.sideDecls`. -/
theorem OSet.sideDecl?_mem {J : CvIface} {o : J.Orc} {i : RepIdx} {n : ParamId}
    {xs : List (Var × S.Ty)} {b : Body S Imp} :
    ∀ Q : OSet S Imp J, Q.sideDecl? o = some (i, n, xs, b) → (o, xs, b) ∈ Q.sideDecls
  | .nil, h => by simp [OSet.sideDecl?] at h
  | .par Q₁ Q₂, h => by
    simp only [OSet.sideDecl?] at h
    cases h₁ : Q₁.sideDecl? o with
    | some v =>
      rw [h₁, Option.some_or] at h
      cases h
      simp [OSet.sideDecls, OSet.sideDecl?_mem Q₁ h₁]
    | none =>
      rw [h₁, Option.none_or] at h
      simp [OSet.sideDecls, OSet.sideDecl?_mem Q₂ h]
  | .repl i' n' Q, h => by
    cases Q <;> simp only [OSet.sideDecl?, reduceCtorEq] at h
    split_ifs at h with ho
    cases h
    subst ho
    simp [OSet.sideDecls]
  | .decl .., h => by simp [OSet.sideDecl?] at h

/-- The side conditions of an oracle set at the declaration `OSet.sideDecl?` finds. -/
theorem OSet.sideOk_decl {nq : Op → ParamId} {Cs ks : List ℕ} {o : Op} {i : RepIdx}
    {n : ParamId} {xs : List (Var × S.Ty)} {b : Body S Imp} :
    ∀ Q : OSet S Imp (slotIface S Op q), Q.sideOk nq Cs ks = true →
      Q.sideDecl? o = some (i, n, xs, b) →
      n = nq o ∧ b.idxCur (xs.map Prod.fst ++ b.defs) i = true ∧
        b.readsIn (xs.map Prod.fst ++ b.defs) ks = true ∧ b.cellsIn Cs = true
  | .nil, _, hd => by simp [OSet.sideDecl?] at hd
  | .par Q₁ Q₂, h, hd => by
    simp only [OSet.sideOk, Bool.and_eq_true] at h
    simp only [OSet.sideDecl?] at hd
    cases h₁ : Q₁.sideDecl? o with
    | some v =>
      rw [h₁, Option.some_or] at hd
      cases hd
      exact OSet.sideOk_decl Q₁ h.1 h₁
    | none =>
      rw [h₁, Option.none_or] at hd
      exact OSet.sideOk_decl Q₂ h.2 hd
  | .repl i' n' Q, h, hd => by
    cases Q <;> simp only [OSet.sideDecl?, OSet.sideOk, reduceCtorEq] at hd h
    split_ifs at hd with ho
    cases hd
    subst ho
    simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h
  | .decl .., _, hd => by simp [OSet.sideDecl?] at hd

/-- **The side conditions at a declaration.** The declaration of the operation `o` that
`OSet.sideDecl?` finds in a side package passing `Pkg.sideOk` is replicated by `nq o`, and its
body passes `Body.idxCur`, `Body.readsIn` and `Body.cellsIn`. -/
theorem Pkg.sideOk_decl {L : Game S (slotIface S Op q)} {nq : Op → ParamId}
    (h : L.sideOk nq = true) {o : Op} {i : RepIdx} {n : ParamId} {xs : List (Var × S.Ty)}
    {b : Body S (ImpSig.empty S)} (hd : L.oracles.sideDecl? o = some (i, n, xs, b)) :
    n = nq o ∧ b.idxCur ((xs.map Prod.fst) ++ b.defs) i = true ∧
      b.readsIn ((xs.map Prod.fst) ++ b.defs) (L.init.map Prod.fst) = true ∧
      b.cellsIn (L.cells.map Prod.fst) = true := by
  simp only [Pkg.sideOk, Bool.and_eq_true] at h
  exact OSet.sideOk_decl _ h.1 hd

/-- The instances of an oracle set passing the side conditions at a call index below the
parameter of the operation: the declaration `OSet.sideDecl?` finds, at the call index. -/
theorem OSet.inst?_sideOk {nq : Op → ParamId} {Cs ks : List ℕ} (ρ : ParamVal) (ι : IdxEnv)
    (o : Op) (j : ℕ) (hj : j < ρ (nq o)) :
    ∀ Q : OSet S Imp (slotIface S Op q), Q.sideOk nq Cs ks = true →
      Q.inst? ρ ι o [j] = (Q.sideDecl? o).map fun d => (ι ++ [(d.1, j)], d.2.2.1, d.2.2.2)
  | .nil, _ => rfl
  | .par Q₁ Q₂, h => by
    simp only [OSet.sideOk, Bool.and_eq_true] at h
    simp only [OSet.inst?, OSet.sideDecl?, OSet.inst?_sideOk ρ ι o j hj Q₁ h.1,
      OSet.inst?_sideOk ρ ι o j hj Q₂ h.2]
    cases Q₁.sideDecl? o <;> rfl
  | .repl i n Q, h => by
    cases Q <;> simp only [OSet.sideOk, reduceCtorEq] at h
    rename_i o' xs b g
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases ho : o' = o
    · subst ho
      simp [OSet.inst?, OSet.sideDecl?, h.1.1.1 ▸ hj]
    · simp [OSet.inst?, OSet.sideDecl?, ho]
  | .decl .., h => by simp [OSet.sideOk] at h

/-- **The instances of a side package passing the side conditions.** At a call index `j` below
the grade `q o = ρ (nq o)`, under an availability with the initial oracle set available at the
empty index list, the instance of `o` is the declaration `OSet.sideDecl?` finds at the index
`[(i, j)]`. -/
theorem Pkg.inst?_sideOk {L : Game S (slotIface S Op q)} {nq : Op → ParamId}
    (h : L.sideOk nq = true) (ρ : ParamVal) {o : Op} (hρ : ρ (nq o) = q o) {j : ℕ}
    (hj : j < q o) {av : AvailMap} (hav : av none [] = some []) {i : RepIdx} {n : ParamId}
    {xs : List (Var × S.Ty)} {b : Body S (ImpSig.empty S)}
    (hd : L.oracles.sideDecl? o = some (i, n, xs, b)) :
    L.inst? ρ av o [j] = some ([(i, j)], xs, b) := by
  simp only [Pkg.sideOk, Bool.and_eq_true] at h
  have hq := OSet.inst?_sideOk ρ [] o j (hρ ▸ hj) L.oracles h.1
  simp [Pkg.inst?, Pkg.siteList, Pkg.oset?, hav, hq, hd]

end SideOk

/-! ## The side game -/

section SideGame

variable {Op : Type} [DecidableEq Op] {q : Op → ℕ}

/-- The returned values of the outcome of a body: those of a `return`, otherwise `dflt`. -/
def retOf (dflt : List (Val S)) : Out S → List (Val S)
  | (.ret vs, _) => vs
  | _ => dflt

/-- A typed key has one value per draw. -/
theorem TKey.length_toList : ∀ {xs : List (Var × S.Ty)} (k : TKey S xs),
    k.toList.length = xs.length
  | [], _ => rfl
  | _ :: _, k => by simp [TKey.toList, TKey.length_toList k.2]

/-- The memory of the keys of a package: the key values `k` written at the empty index list of the
empty memory. -/
def Pkg.keyMem {J : CvIface} (L : Game S J) (k : TKey S L.init) : Mem S :=
  (Mem.empty S).write [] (keyBinds L.init k.toList)

/-- **The memory of a call of the side game**: the keys `k` at the empty index list, the cells
`σ.1` and the tables `σ.2`. -/
def Pkg.sideMem {J : CvIface} (L : Game S J) (k : TKey S L.init)
    (σ : (CellId → Val S) × (S.TblName → List (List (Val S)))) : Mem S :=
  { L.keyMem k with cell := σ.1, tbl := σ.2 }

/-- **The side game of a side package.** Its key is a typed key of the draws of the first
activation of `L`, its state the cells and the tables. A call `(o, x)` runs the body of the
declaration of `o` (`OSet.sideDecl?`) at the call index `0` from the memory `Pkg.sideMem` with the
arguments `x` written at `[0]`, answers the returned values (`dflt` otherwise), and keeps the
cells and the tables; an operation without a declaration is answered `dflt`. -/
noncomputable def Pkg.sideKeyed (ρ : ParamVal) (dflt : List (Val S))
    (L : Game S (slotIface S Op q)) : KeyedGame (Op × List (Val S)) (List (Val S)) where
  Key := TKey S L.init
  State := (CellId → Val S) × (S.TblName → List (List (Val S)))
  keyDist := tkeyDist L.init
  init := (L.initMem.cell, L.initMem.tbl)
  oracle k σ e := match L.oracles.sideDecl? e.1 with
    | some (i, _, xs, b) =>
      (runL ρ (b.lower ρ [(i, 0)]) ((L.sideMem k σ).write [0] ((xs.map Prod.fst).zip e.2),
        [])).map fun z => (retOf dflt z.1.1, (z.1.2.1.cell, z.1.2.1.tbl))
    | none => PMF.pure (dflt, σ)

/-- A call of the side game at an operation with a declaration (an unfolding lemma of
`Pkg.sideKeyed`). -/
theorem Pkg.sideKeyed_oracle (ρ : ParamVal) (dflt : List (Val S))
    (L : Game S (slotIface S Op q)) (k : TKey S L.init)
    (σ : (CellId → Val S) × (S.TblName → List (List (Val S)))) (e : Op × List (Val S))
    {i : RepIdx} {n : ParamId} {xs : List (Var × S.Ty)} {b : Body S (ImpSig.empty S)}
    (hd : L.oracles.sideDecl? e.1 = some (i, n, xs, b)) :
    (L.sideKeyed ρ dflt).oracle k σ e =
      (runL ρ (b.lower ρ [(i, 0)]) ((L.sideMem k σ).write [0] ((xs.map Prod.fst).zip e.2),
        [])).map fun z => (retOf dflt z.1.1, (z.1.2.1.cell, z.1.2.1.tbl)) := by
  simp only [Pkg.sideKeyed, hd]

end SideGame

/-! ## Relocation -/

section Reloc

/-- **The static data of a relocation.** A side body runs at the indices `ι₁`; its host copy has
the reads of the arguments `as` and of the temporaries `T` substituted by `σ` and its binders
renamed by `r`, and runs at the indices `ι₂`. The keys `ks` are read at the empty index list,
`X` are the call-local variables of the side, the host memory outside the variables `Y` is kept,
and `cs` and `ts` are the cells and tables of the side; `i` is the call index of the side. -/
structure Reloc (S : CvSig) where
  /-- The substitution of the reads. -/
  σ : Var → List (Exp S) → Exp S
  /-- The renaming of the binders. -/
  r : Var → Var
  /-- The substituted arguments. -/
  as : List Var
  /-- The temporaries. -/
  T : List Var
  /-- The variables the body reads at the call index. -/
  V : List Var
  /-- The keys. -/
  ks : List Var
  /-- The call-local variables of the side. -/
  X : List Var
  /-- The variables of the host the run may write. -/
  Y : List Var
  /-- The cells of the side. -/
  cs : CellId → Bool
  /-- The tables of the side. -/
  ts : S.TblName → Bool
  /-- The call index of the side. -/
  i : RepIdx
  /-- The indices of the side run. -/
  ι₁ : IdxEnv
  /-- The indices of the host run. -/
  ι₂ : IdxEnv

/-- **The conditions on the static data of a relocation.** The call index reads the indices of
the side run; the substitution keeps the keys at the empty index list, reads a temporary `t` as
the array of `r t` at the host indices, and reads an argument independently of the arrays of `Y`
and of the cells of the side; the renaming is injective on the temporaries and sends them into
`Y`; the keys are neither temporaries nor in `Y`; the arguments are not temporaries; the
variables the body reads at the call index are call-local. -/
structure Reloc.Ok (R : Reloc S) : Prop where
  ι₁ : [R.i].map R.ι₁.get = R.ι₁.vals
  σk : ∀ k ∈ R.ks, R.σ k [] = .var k []
  σt : ∀ t ∈ R.T, t ∉ R.as → ∀ m : Mem S,
    (R.σ t [.idx R.i]).eval (m.env R.ι₂) = (m.arr (R.r t) R.ι₂.vals).getD S.dfltVal
  σa : ∀ a ∈ R.as, ∀ m m' : Mem S, (∀ x, x ∉ R.Y → m.arr x = m'.arr x) →
    (∀ c, R.cs c = false → m.cell c = m'.cell c) →
    (R.σ a [.idx R.i]).eval (m.env R.ι₂) = (R.σ a [.idx R.i]).eval (m'.env R.ι₂)
  rinj : ∀ x ∈ R.T, ∀ y ∈ R.T, R.r x = R.r y → x = y
  rY : ∀ x ∈ R.T, R.r x ∈ R.Y
  kY : ∀ k ∈ R.ks, k ∉ R.Y
  kT : ∀ k ∈ R.ks, k ∉ R.T
  aT : ∀ a ∈ R.as, a ∉ R.T
  X : ∀ x ∈ R.V, x ∈ R.X

/-- The host memory a relocated run is compared at: the arrays of `H` outside `Y`, the cells and
tables of the side from the side memory `m`, the other cells and tables of `H`. -/
def relocMem (H : Mem S) (Y : List Var) (cs : CellId → Bool) (ts : S.TblName → Bool)
    (m : Mem S) : Mem S where
  arr := (H.erase Y).arr
  cell c := if cs c then m.cell c else H.cell c
  tbl t := if ts t then m.tbl t else H.tbl t

/-- **Memories related by a relocation** after the definitions `D` of the path, from the host
memory `H` at the start: the host memory with `Y` erased is `relocMem H` of the side memory, the
substituted arguments read the side arguments, the renamed temporaries of `D` at the host
indices are the temporaries at the side indices, the keys agree at the empty index list, and the
definitions of `D` other than arguments are temporaries. -/
structure RelocRel (R : Reloc S) (H : Mem S) (D : List Var) (m₁ m₂ : Mem S) : Prop where
  mem : m₂.erase R.Y = relocMem H R.Y R.cs R.ts m₁
  arg : ∀ a ∈ R.as, (R.σ a [.idx R.i]).eval (m₂.env R.ι₂) = (m₁.arr a R.ι₁.vals).getD S.dfltVal
  tmp : ∀ t ∈ D, t ∉ R.as → m₂.arr (R.r t) R.ι₂.vals = m₁.arr t R.ι₁.vals
  key : ∀ k ∈ R.ks, m₂.arr k [] = m₁.arr k []
  dom : ∀ t ∈ D, t ∉ R.as → t ∈ R.T

variable {R : Reloc S} {H : Mem S} {D : List Var} {m₁ m₂ : Mem S}

/-- Related memories agree on the cells of the side. -/
theorem RelocRel.cell (h : RelocRel R H D m₁ m₂) {c : CellId} (hc : R.cs c = true) :
    m₂.cell c = m₁.cell c := by
  have := congrFun (congrArg Mem.cell h.mem) c
  simpa [Mem.erase, relocMem, hc] using this

/-- Related memories agree on the tables of the side. -/
theorem RelocRel.tbl (h : RelocRel R H D m₁ m₂) {t : S.TblName} (ht : R.ts t = true) :
    m₂.tbl t = m₁.tbl t := by
  have := congrFun (congrArg Mem.tbl h.mem) t
  simpa [Mem.erase, relocMem, ht] using this

/-- Memories with equal fields are equal. -/
theorem Mem.ext_fields {m m' : Mem S} (ha : m.arr = m'.arr) (hc : m.cell = m'.cell)
    (ht : m.tbl = m'.tbl) : m = m' := by
  cases m
  cases m'
  simp_all

/-- Writes at the renamed variables of a list of bindings at the host indices read, at a renamed
variable, what the writes of the bindings read at the side indices, when the renaming
distinguishes the variable from the others written. -/
theorem Mem.write_ren_arr (r : Var → Var) (t : Var) (ĩ₁ ĩ₂ : List ℕ) :
    ∀ (bs : List (Var × Val S)) (m₁ m₂ : Mem S), (∀ b ∈ bs, r b.1 = r t ↔ b.1 = t) →
      (m₂.arr (r t) ĩ₂ = m₁.arr t ĩ₁ ∨ t ∈ bs.map Prod.fst) →
      (m₂.write ĩ₂ (bs.map fun b => (r b.1, b.2))).arr (r t) ĩ₂ = (m₁.write ĩ₁ bs).arr t ĩ₁
  | [], _, _, _, h => by
    simp only [List.map_nil, Mem.write]
    simpa using h
  | b :: bs, m₁, m₂, hb, h => by
    simp only [List.map_cons, Mem.write]
    have hb' : ∀ b' ∈ bs, r b'.1 = r t ↔ b'.1 = t := fun b' h' => hb b' (by simp [h'])
    by_cases hbt : b.1 = t
    · subst hbt
      exact Mem.write_ren_arr r b.1 ĩ₁ ĩ₂ bs _ _ hb' (Or.inl (by simp))
    · have hr : r b.1 ≠ r t := fun h' => hbt ((hb b (by simp)).1 h')
      refine Mem.write_ren_arr r t ĩ₁ ĩ₂ bs _ _ hb' ?_
      simp only [List.map_cons, List.mem_cons] at h
      rcases h with h | h | h
      · left
        simp [Function.update_of_ne (Ne.symm hr), Function.update_of_ne (Ne.symm hbt), h]
      · exact absurd h.symm hbt
      · exact Or.inr h

/-- `relocMem` reads no array of the side memory. -/
@[simp] theorem relocMem_write (Y : List Var) (cs : CellId → Bool) (ts : S.TblName → Bool)
    (m : Mem S) (ĩ : List ℕ) (bs : List (Var × Val S)) :
    relocMem H Y cs ts (m.write ĩ bs) = relocMem H Y cs ts m := by
  simp [relocMem, Mem.write_cell, Mem.write_tbl]

/-- **Writes keep related memories.** The side writes bindings of temporaries at its indices,
the host the renamed bindings at its indices. -/
theorem RelocRel.write (hR : R.Ok) (h : RelocRel R H D m₁ m₂) (bs : List (Var × Val S))
    (hbs : ∀ b ∈ bs, b.1 ∈ R.T) :
    RelocRel R H (bs.map Prod.fst ++ D) (m₁.write R.ι₁.vals bs)
      (m₂.write R.ι₂.vals (bs.map fun b => (R.r b.1, b.2))) := by
  have hY : ∀ b ∈ bs.map (fun b => (R.r b.1, b.2)), b.1 ∈ R.Y := by
    intro b hb
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
    exact hR.rY _ (hbs b' hb')
  have hout : ∀ x, x ∉ R.Y →
      (m₂.write R.ι₂.vals (bs.map fun b => (R.r b.1, b.2))).arr x = m₂.arr x := fun x hx =>
    Mem.write_arr_eq_of_not_mem _ _ _ _ fun hm => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
      exact hx (hY b hb)
  have hT : ∀ x, x ∉ R.T → (m₁.write R.ι₁.vals bs).arr x = m₁.arr x := fun x hx =>
    Mem.write_arr_eq_of_not_mem _ _ _ _ fun hm => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
      exact hx (hbs b hb)
  refine ⟨?_, fun a ha => ?_, fun t ht hta => ?_, fun k hk => ?_, fun t ht hta => ?_⟩
  · rw [Mem.erase_write_of_mem _ _ _ _ hY, h.mem, relocMem_write]
  · rw [hR.σa a ha _ m₂ hout (fun c _ => by simp [Mem.write_cell]), h.arg a ha,
      hT a (hR.aT a ha)]
  · have htT : t ∈ R.T := by
      rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ht
        exact hbs b hb
      · exact h.dom t ht hta
    refine Mem.write_ren_arr R.r t _ _ bs m₁ m₂
      (fun b hb => ⟨hR.rinj _ (hbs b hb) _ htT, fun e => e ▸ rfl⟩) ?_
    rcases List.mem_append.1 ht with ht | ht
    · exact Or.inr ht
    · exact Or.inl (h.tmp t ht hta)
  · rw [hout k (hR.kY k hk), hT k (hR.kT k hk), h.key k hk]
  · rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ht
      exact hbs b hb
    · exact h.dom t ht hta

/-- Writes of the same value to a cell of the side keep related memories. -/
theorem RelocRel.setCell (hR : R.Ok) (h : RelocRel R H D m₁ m₂) {c : CellId} (hc : R.cs c = true)
    (v : Val S) :
    RelocRel R H D { m₁ with cell := Function.update m₁.cell c v }
      { m₂ with cell := Function.update m₂.cell c v } := by
  refine ⟨?_, fun a ha => ?_, h.tmp, h.key, h.dom⟩
  · have hm := h.mem
    refine Mem.ext_fields (by simpa [Mem.erase, relocMem] using congrArg Mem.arr hm)
      (funext fun d => ?_) (by simpa [Mem.erase, relocMem] using congrArg Mem.tbl hm)
    by_cases hd : d = c
    · subst hd
      simp [Mem.erase, relocMem, hc]
    · have := congrFun (congrArg Mem.cell hm) d
      simpa [Mem.erase, relocMem, Function.update_of_ne hd] using this
  · exact (hR.σa a ha { m₂ with cell := Function.update m₂.cell c v } m₂ (fun _ _ => rfl)
      (fun d hd => by
      have hne : d ≠ c := fun e => by rw [e, hc] at hd; cases hd
      simp [Function.update_of_ne hne])).trans (h.arg a ha)

/-- Insertions of the same entry into a table of the side keep related memories. -/
theorem RelocRel.insert (h : RelocRel R H D m₁ m₂) {t : S.TblName} (ht : R.ts t = true)
    (vs : List (Val S)) :
    RelocRel R H D { m₁ with tbl := Function.update m₁.tbl t (m₁.tbl t ++ [vs]) }
      { m₂ with tbl := Function.update m₂.tbl t (m₂.tbl t ++ [vs]) } := by
  refine ⟨?_, h.arg, h.tmp, h.key, h.dom⟩
  have hm := h.mem
  refine Mem.ext_fields (by simpa [Mem.erase, relocMem] using congrArg Mem.arr hm)
    (by simpa [Mem.erase, relocMem] using congrArg Mem.cell hm) (funext fun d => ?_)
  by_cases hd : d = t
  · subst hd
    simp [Mem.erase, relocMem, ht, h.tbl ht]
  · have := congrFun (congrArg Mem.tbl hm) d
    simpa [Mem.erase, relocMem, Function.update_of_ne hd] using this

mutual

/-- **Relocation of a term.** A term of a side body passing the checks, substituted, evaluates at
the host memory and indices as the term at the side memory and indices. -/
theorem Exp.eval_reloc (hR : R.Ok) (h : RelocRel R H D m₁ m₂) {L : List Var}
    (hLD : ∀ x ∈ L, x ∈ D) :
    ∀ e : Exp S, e.locOk R.X [R.i] L = true → e.idxCur (R.V) R.i = true →
      e.readsIn (R.V) R.ks = true → (∀ c ∈ e.cellIds, R.cs c = true) →
      (e.subst R.σ .idx).eval (m₂.env R.ι₂) = e.eval (m₁.env R.ι₁)
  | .var x ix, hl, _, hr, _ => by
    simp only [Exp.locOk, locRd, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.contains_iff_mem, beq_iff_eq, List.map_cons, List.map_nil] at hl
    simp only [Exp.readsIn, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem,
      List.isEmpty_iff] at hr
    by_cases hx : x ∈ R.V
    · have hxX := hR.X x hx
      have hl1 : x ∈ L ∧ ix = [.idx R.i] := by
        rcases hl.1 with h1 | h1
        · simp [hxX] at h1
        · exact h1
      obtain ⟨hxL, rfl⟩ := hl1
      have hside : Exp.eval (m₁.env R.ι₁) (.var x [.idx R.i]) =
          (m₁.arr x R.ι₁.vals).getD S.dfltVal := by
        have h1 := hR.ι₁
        simp only [List.map_cons, List.map_nil] at h1
        simp [Exp.eval, Exp.evalList, Mem.env, ← h1]
      rw [hside]
      change (R.σ x [.idx R.i]).eval _ = _
      by_cases hxa : x ∈ R.as
      · exact h.arg x hxa
      · rw [hR.σt x (h.dom x (hLD x hxL) hxa) hxa, h.tmp x (hLD x hxL) hxa]
    · have hk : x ∈ R.ks ∧ ix = [] := by
        rcases hr.1 with h1 | h1
        · exact absurd h1 hx
        · exact h1
      obtain ⟨hk, rfl⟩ := hk
      change (R.σ x []).eval _ = _
      rw [hR.σk x hk]
      simp [Exp.eval, Exp.evalList, Mem.env, h.key x hk]
  | .idx _, _, hi, _, _ => by simp [Exp.idxCur] at hi
  | .cell c, _, _, _, hc => by
    simp only [Exp.subst, Exp.eval, Mem.env]
    exact h.cell (hc c (by simp [Exp.cellIds]))
  | .isDef x ix, _, _, hr, _ => by
    simp only [Exp.readsIn, Bool.and_eq_true, List.contains_iff_mem, List.isEmpty_iff] at hr
    obtain ⟨hk, rfl⟩ := hr
    simp [Exp.subst, Exp.substList, Exp.eval, Exp.evalList, Mem.env, h.key x hk]
  | .app f args, hl, hi, hr, hc => by
    simp only [Exp.locOk, Exp.idxCur, Exp.readsIn, Exp.cellIds] at hl hi hr hc
    simp only [Exp.subst, Exp.eval]
    rw [Exp.evalList_reloc hR h hLD args hl hi hr hc]

/-- `Exp.eval_reloc` on lists of terms. -/
theorem Exp.evalList_reloc (hR : R.Ok) (h : RelocRel R H D m₁ m₂) {L : List Var}
    (hLD : ∀ x ∈ L, x ∈ D) :
    ∀ ms : List (Exp S), Exp.locOkList R.X [R.i] L ms = true →
      Exp.idxCurList (R.V) R.i ms = true → Exp.readsInList (R.V) R.ks ms = true →
      (∀ c ∈ Exp.cellIdsList ms, R.cs c = true) →
      Exp.evalList (m₂.env R.ι₂) (Exp.substList R.σ .idx ms) = Exp.evalList (m₁.env R.ι₁) ms
  | [], _, _, _, _ => rfl
  | m :: ms, hl, hi, hr, hc => by
    simp only [Exp.locOkList, Exp.idxCurList, Exp.readsInList, Exp.cellIdsList,
      Bool.and_eq_true, List.mem_append] at hl hi hr hc
    simp only [Exp.substList, Exp.evalList]
    rw [Exp.eval_reloc hR h hLD m hl.1 hi.1 hr.1 fun c h' => hc c (Or.inl h'),
      Exp.evalList_reloc hR h hLD ms hl.2 hi.2 hr.2 fun c h' => hc c (Or.inr h')]

end

mutual

/-- A term in which no variable of `X` occurs passes `Exp.locOk`. -/
theorem Exp.locOk_of_not_occurs (X : List Var) (cur : List RepIdx) (L : List Var) :
    ∀ e : Exp S, (∀ x ∈ X, e.occurs x = false) → e.locOk X cur L = true
  | .var x ix, h => by
    have hx : x ∉ X := fun hx => by
      have := h x hx
      simp [Exp.occurs] at this
    have hl := Exp.locOkList_of_not_occurs X cur L ix fun y hy => by
      have := h y hy
      simp only [Exp.occurs, Bool.or_eq_false_iff] at this
      exact this.2
    simp [Exp.locOk, locRd, hx, hl]
  | .idx _, _ => rfl
  | .cell _, _ => rfl
  | .isDef x ix, h => by
    have hx : x ∉ X := fun hx => by
      have := h x hx
      simp [Exp.occurs] at this
    have hl := Exp.locOkList_of_not_occurs X cur L ix fun y hy => by
      have := h y hy
      simp only [Exp.occurs, Bool.or_eq_false_iff] at this
      exact this.2
    simp [Exp.locOk, locRd, hx, hl]
  | .app _ args, h => by
    simp only [Exp.locOk]
    exact Exp.locOkList_of_not_occurs X cur L args fun y hy => by
      simpa [Exp.occurs] using h y hy

/-- `Exp.locOk_of_not_occurs` on lists of terms. -/
theorem Exp.locOkList_of_not_occurs (X : List Var) (cur : List RepIdx) (L : List Var) :
    ∀ ms : List (Exp S), (∀ x ∈ X, Exp.occursList x ms = false) → Exp.locOkList X cur L ms = true
  | [], _ => rfl
  | m :: ms, h => by
    simp only [Exp.locOkList, Bool.and_eq_true]
    refine ⟨Exp.locOk_of_not_occurs X cur L m fun y hy => ?_,
      Exp.locOkList_of_not_occurs X cur L ms fun y hy => ?_⟩
    · have := h y hy
      simp only [Exp.occursList, Bool.or_eq_false_iff] at this
      exact this.1
    · have := h y hy
      simp only [Exp.occursList, Bool.or_eq_false_iff] at this
      exact this.2

end

/-- Substitution in a constructor pattern substitutes in its subpatterns (an unfolding lemma of
`Pat.subst`). -/
theorem Pat.subst_app (σ : Var → List (Exp S) → Exp S) (τ : RepIdx → Exp S) (f : S.Fn)
    (ps : List (Pat S)) : (Pat.app f ps).subst σ τ = .app f (ps.map (Pat.subst σ τ)) := by
  simp only [Pat.subst]
  simp_all

mutual

/-- **Relocation of a pattern match.** A pattern of a side body passing the checks, substituted
and renamed, matches a value at the host memory and indices as the pattern at the side memory
and indices, with its bindings renamed. -/
theorem Pat.matchIn_reloc (hR : R.Ok) (h : RelocRel R H D m₁ m₂) {L : List Var}
    (hLD : ∀ x ∈ L, x ∈ D) :
    ∀ (p : Pat S) (v : Val S), p.offX R.X = true → p.idxCur (R.V) R.i = true →
      p.readsIn (R.V) R.ks = true → (∀ c ∈ p.cellIds, R.cs c = true) →
      Pat.matchIn (m₂.env R.ι₂) ((p.subst R.σ .idx).renB R.r) v =
        (Pat.matchIn (m₁.env R.ι₁) p v).map (List.map fun b => (R.r b.1, b.2))
  | .var x t, v, _, _, _, _ => by
    simp only [Pat.subst, Pat.renB, Pat.matchIn]
    split_ifs <;> simp
  | .eq m, v, ho, hi, hr, hc => by
    simp only [Pat.idxCur, Pat.readsIn, Pat.cellIds] at hi hr hc
    have hl : m.locOk R.X [R.i] L = true := Exp.locOk_of_not_occurs _ _ _ m fun x hx => by
      simp only [Pat.offX, List.all_eq_true, Bool.not_eq_true'] at ho
      simpa [Pat.occurs] using ho x hx
    simp only [Pat.subst, Pat.renB, Pat.matchIn]
    rw [Exp.eval_reloc hR h hLD m hl hi hr hc]
    split_ifs <;> simp
  | .app f ps, v, ho, hi, hr, hc => by
    simp only [Pat.idxCur, Pat.readsIn, Pat.cellIds] at hi hr hc
    have ho' : ps.all (Pat.offX R.X) = true := by
      simp only [Pat.offX, Pat.occurs_app, List.all_eq_true, Bool.not_eq_true', List.any_eq_false,
        List.mem_attach, true_implies, Subtype.forall] at ho ⊢
      grind
    rw [Pat.subst_app]
    simp only [Pat.renB, Pat.matchIn]
    by_cases hv : ∃ args : List (Val S), args.map Sigma.fst = S.dom f ∧ S.interp f args = v
    · simp only [hv, ↓reduceDIte]
      exact Pat.matchList_reloc hR h hLD ps _ ho' hi hr hc
    · simp only [hv, ↓reduceDIte, Option.map_none]

/-- `Pat.matchIn_reloc` on lists of patterns. -/
theorem Pat.matchList_reloc (hR : R.Ok) (h : RelocRel R H D m₁ m₂) {L : List Var}
    (hLD : ∀ x ∈ L, x ∈ D) :
    ∀ (ps : List (Pat S)) (vs : List (Val S)), ps.all (Pat.offX R.X) = true →
      Pat.idxCurList (R.V) R.i ps = true → Pat.readsInList (R.V) R.ks ps = true →
      (∀ c ∈ Pat.cellIdsList ps, R.cs c = true) →
      Pat.matchList (m₂.env R.ι₂) (Pat.renBList R.r (ps.map (Pat.subst R.σ .idx))) vs =
        (Pat.matchList (m₁.env R.ι₁) ps vs).map (List.map fun b => (R.r b.1, b.2))
  | [], [], _, _, _, _ => rfl
  | p :: ps, v :: vs, ho, hi, hr, hc => by
    simp only [List.all_cons, Pat.idxCurList, Pat.readsInList, Pat.cellIdsList,
      Bool.and_eq_true, List.mem_append] at ho hi hr hc
    simp only [List.map_cons, Pat.renBList, Pat.matchList]
    rw [Pat.matchIn_reloc hR h hLD p v ho.1 hi.1 hr.1 fun c h' => hc c (Or.inl h'),
      Pat.matchList_reloc hR h hLD ps vs ho.2 hi.2 hr.2 fun c h' => hc c (Or.inr h')]
    cases Pat.matchIn (m₁.env R.ι₁) p v <;> cases Pat.matchList (m₁.env R.ι₁) ps vs <;> simp
  | [], _ :: _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _ => by simp [Pat.renBList, Pat.matchList]

end

/-- `find` over all indices of `Fin m` is the `find` over `Fin n` cast along `n = m`. -/
theorem cvFind_true_cast (n m : ℕ) (h : n = m) :
    (cvFind fun _ : Fin m => true) =
      (cvFind fun _ : Fin n => true).map (Option.map (Fin.cast h)) := by
  subst h
  simp [PMF.map_id]

/-- A uniform choice of an element of a mapped list is the mapped uniform choice. -/
theorem cvFind_map_list {α β : Type} (l : List α) (f : α → β) :
    (cvFind fun _ : Fin (l.map f).length => true).map (Option.map fun k => (l.map f)[k]) =
      ((cvFind fun _ : Fin l.length => true).map (Option.map fun k => l[k])).map
        (Option.map f) := by
  rw [cvFind_true_cast l.length (l.map f).length (List.length_map f).symm, PMF.map_comp,
    PMF.map_comp]
  congr 1
  funext o
  cases o <;> simp

/-- **Relocation of the entries of a `get`.** -/
theorem getMatches_reloc (hR : R.Ok) (h : RelocRel R H D m₁ m₂) {L : List Var}
    (hLD : ∀ x ∈ L, x ∈ D) (t : S.TblName) (ps : List (Pat S)) (c : Exp S) (ht : R.ts t = true)
    (ho : ps.all (Pat.offX R.X) = true) (hi : Pat.idxCurList (R.V) R.i ps = true)
    (hr : Pat.readsInList (R.V) R.ks ps = true) (hc : ∀ d ∈ Pat.cellIdsList ps, R.cs d = true)
    (hcl : c.locOk R.X [R.i] L = true) (hci : c.idxCur (R.V) R.i = true)
    (hcr : c.readsIn (R.V) R.ks = true) (hcc : ∀ d ∈ c.cellIds, R.cs d = true)
    (hvars : ∀ x ∈ Pat.varsList ps, x ∈ R.T) :
    getMatches m₂ R.ι₂ t (Pat.renBList R.r (ps.map (Pat.subst R.σ .idx))) (c.subst R.σ .idx) =
      (getMatches m₁ R.ι₁ t ps c).map (List.map fun b => (R.r b.1, b.2)) := by
  unfold getMatches
  rw [h.tbl ht, List.map_filterMap]
  refine List.filterMap_congr rfl fun ent _ => ?_
  rw [Pat.matchList_reloc hR h hLD ps ent ho hi hr hc]
  cases hm : Pat.matchList (m₁.env R.ι₁) ps ent with
  | none => rfl
  | some bs =>
    have hbs : ∀ b ∈ bs, b.1 ∈ R.T := fun b hb => hvars b.1 (by
      rw [← Pat.matchList_vars _ ps ent bs hm]
      exact List.mem_map_of_mem hb)
    have he := Exp.eval_reloc hR (h.write hR bs hbs) (L := L)
      (fun x hx => List.mem_append_right _ (hLD x hx)) c hcl hci hcr hcc
    simp only [Option.map_some]
    rw [he]
    split_ifs <;> rfl

/-- **Relocation of a `get`.** The `get` of the substituted and renamed patterns and condition
at the host memory draws the renamed bindings of the `get` at the side memory. -/
theorem getDist_reloc (hR : R.Ok) (h : RelocRel R H D m₁ m₂) {L : List Var}
    (hLD : ∀ x ∈ L, x ∈ D) (t : S.TblName) (ps : List (Pat S)) (c : Exp S) (ht : R.ts t = true)
    (ho : ps.all (Pat.offX R.X) = true) (hi : Pat.idxCurList (R.V) R.i ps = true)
    (hr : Pat.readsInList (R.V) R.ks ps = true) (hc : ∀ d ∈ Pat.cellIdsList ps, R.cs d = true)
    (hcl : c.locOk R.X [R.i] L = true) (hci : c.idxCur (R.V) R.i = true)
    (hcr : c.readsIn (R.V) R.ks = true) (hcc : ∀ d ∈ c.cellIds, R.cs d = true)
    (hvars : ∀ x ∈ Pat.varsList ps, x ∈ R.T) :
    getDist m₂ R.ι₂ t (Pat.renBList R.r (ps.map (Pat.subst R.σ .idx))) (c.subst R.σ .idx) =
      (getDist m₁ R.ι₁ t ps c).map (Option.map (List.map fun b => (R.r b.1, b.2))) := by
  have key : ∀ l l' : List (List (Var × Val S)), l = l' →
      (cvFind fun _ : Fin l.length => true).map (Option.map fun k => l[k]) =
        (cvFind fun _ : Fin l'.length => true).map (Option.map fun k => l'[k]) := by
    rintro l _ rfl
    rfl
  unfold getDist
  exact (key _ _ (getMatches_reloc hR h hLD t ps c ht ho hi hr hc hcl hci hcr hcc hvars)).trans
    (cvFind_map_list _ _)

/-- An entry of `getMatches` is the bindings of a match of the patterns. -/
theorem matchList_of_mem_getMatches {m : Mem S} {ι : IdxEnv} {t : S.TblName}
    {ps : List (Pat S)} {c : Exp S} {bs : List (Var × Val S)} (h : bs ∈ getMatches m ι t ps c) :
    ∃ ent, Pat.matchList (m.env ι) ps ent = some bs := by
  unfold getMatches at h
  rw [List.mem_filterMap] at h
  obtain ⟨ent, -, he⟩ := h
  split at he
  · split_ifs at he
    cases he
    exact ⟨ent, ‹_›⟩
  · cases he

/-- **The relocation lemma.** A side body passing the checks, with its reads substituted by `σ`
and its binders renamed by `r`, run at the host indices from a host memory, simulates the body run
at the side indices from a related side memory: equal outcomes and events, and the host memory
with `Y` erased is `relocMem H` of the final side memory (the host memory outside `Y` and the
cells and tables of the side is `H`'s, and the cells and tables of the side agree). -/
theorem Body.sim_reloc (ρ : ParamVal) (hR : R.Ok) :
    ∀ (b : Body S (ImpSig.empty S)) (L D' : List Var) (M₁ M₂ : Mem S)
      (evs : List (S.EvName × List (Val S))),
      b.sideB = true → b.locB R.X [R.i] L = true → b.idxCur (R.V) R.i = true →
      b.readsIn (R.V) R.ks = true → (∀ c ∈ b.cellIds, R.cs c = true) →
      (∀ t ∈ b.tblNames, R.ts t = true) → (∀ x ∈ b.defs, x ∈ R.T) → (∀ x ∈ L, x ∈ D') →
      RelocRel R H D' M₁ M₂ →
      Sim ρ (Mem.erase R.Y) (relocMem H R.Y R.cs R.ts)
        (((b.subst R.σ .idx).renB R.r).lower ρ R.ι₂) (b.lower ρ R.ι₁) (M₂, evs) (M₁, evs)
  | .ret ms n, L, D', M₁, M₂, evs, _, hl, hi, hr, hc, _, _, hLD, h => by
    unfold Sim
    change (runL ρ ((Body.ret (Exp.substList R.σ .idx ms) n).lower ρ R.ι₂) (M₂, evs)).map _ = _
    simp only [Body.locB, Body.idxCur, Body.readsIn, Body.cellIds] at hl hi hr hc
    rw [Body.runL_lower_ret, Body.runL_lower_ret, PMF.pure_map, PMF.pure_map,
      Exp.evalList_reloc hR h hLD ms hl hi hr hc, h.mem]
  | .sample x t k, L, D', M₁, M₂, evs, hb, hl, hi, hr, hc, hts, hd, hLD, h => by
    unfold Sim
    change (runL ρ ((Body.sample (R.r x) t ((k.subst R.σ .idx).renB R.r)).lower ρ R.ι₂)
      (M₂, evs)).map _ = _
    simp only [Body.sideB, Body.locB, Body.idxCur, Body.readsIn, Body.cellIds, Body.tblNames,
      Body.defs, List.mem_cons, forall_eq_or_imp] at hb hl hi hr hc hts hd
    rw [Body.runL_lower_sample, Body.runL_lower_sample, PMF.map_bind, PMF.map_bind]
    congr 1
    funext v
    exact Body.sim_reloc ρ hR k (x :: L) (x :: D') _ _ evs hb hl hi hr hc hts hd.2
      (fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hLD y hy))
      (h.write hR [(x, ⟨t, v⟩)] (by simpa using hd.1))
  | .assign x m k, L, D', M₁, M₂, evs, hb, hl, hi, hr, hc, hts, hd, hLD, h => by
    unfold Sim
    change (runL ρ ((Body.assign (R.r x) (m.subst R.σ .idx)
      ((k.subst R.σ .idx).renB R.r)).lower ρ R.ι₂) (M₂, evs)).map _ = _
    simp only [Body.sideB, Body.locB, Body.idxCur, Body.readsIn, Body.cellIds, Body.tblNames,
      Body.defs, List.mem_cons, Bool.and_eq_true, List.mem_append, or_imp,
      forall_and] at hb hl hi hr hc hts hd
    rw [Body.runL_lower_assign, Body.runL_lower_assign,
      Exp.eval_reloc hR h hLD m hl.1 hi.1 hr.1 hc.1]
    exact Body.sim_reloc ρ hR k (x :: L) (x :: D') _ _ evs hb hl.2 hi.2 hr.2 hc.2 hts hd.2
      (fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hLD y hy))
      (h.write hR [(x, m.eval (M₁.env R.ι₁))] (by simpa using hd.1))
  | .letPat p m k₁ k₂, L, D', M₁, M₂, evs, hb, hl, hi, hr, hc, hts, hd, hLD, h => by
    unfold Sim
    change (runL ρ ((Body.letPat ((p.subst R.σ .idx).renB R.r) (m.subst R.σ .idx)
      ((k₁.subst R.σ .idx).renB R.r) ((k₂.subst R.σ .idx).renB R.r)).lower ρ R.ι₂)
        (M₂, evs)).map _ = _
    simp only [Body.sideB, Body.locB, Body.idxCur, Body.readsIn, Body.cellIds, Body.tblNames,
      Body.defs, Bool.and_eq_true, List.mem_append, or_imp, forall_and, and_assoc]
      at hb hl hi hr hc hts hd
    rw [Body.runL_lower_letPat, Body.runL_lower_letPat,
      Exp.eval_reloc hR h hLD m hl.1 hi.2.1 hr.2.1 hc.2.1,
      Pat.matchIn_reloc hR h hLD p _ hl.2.1 hi.1 hr.1 hc.1]
    cases hm : Pat.matchIn (M₁.env R.ι₁) p (m.eval (M₁.env R.ι₁)) with
    | none =>
      exact Body.sim_reloc ρ hR k₂ L D' _ _ evs hb.2 hl.2.2.2 hi.2.2.2 hr.2.2.2
        hc.2.2.2 hts.2 hd.2.2 hLD h
    | some bs =>
      have hbs : ∀ b ∈ bs, b.1 ∈ R.T := fun b hb' => hd.1 b.1 (by
        rw [← Pat.matchIn_vars _ p _ bs hm]
        exact List.mem_map_of_mem hb')
      exact Body.sim_reloc ρ hR k₁ L (bs.map Prod.fst ++ D') _ _ evs hb.1 hl.2.2.1 hi.2.2.1
        hr.2.2.1 hc.2.2.1 hts.1 hd.2.1 (fun y hy => List.mem_append_right _ (hLD y hy))
        (h.write hR bs hbs)
  | .setCell c m k, L, D', M₁, M₂, evs, hb, hl, hi, hr, hc, hts, hd, hLD, h => by
    unfold Sim
    change (runL ρ ((Body.setCell c (m.subst R.σ .idx)
      ((k.subst R.σ .idx).renB R.r)).lower ρ R.ι₂) (M₂, evs)).map _ = _
    simp only [Body.sideB, Body.locB, Body.idxCur, Body.readsIn, Body.cellIds, Body.tblNames,
      Body.defs, List.mem_cons, Bool.and_eq_true, List.mem_append, or_imp,
      forall_and, forall_eq] at hb hl hi hr hc hts hd
    rw [Body.runL_lower_setCell, Body.runL_lower_setCell,
      Exp.eval_reloc hR h hLD m hl.1 hi.1 hr.1 hc.1.2]
    exact Body.sim_reloc ρ hR k L D' _ _ evs hb hl.2 hi.2 hr.2 hc.2 hts hd hLD
      (h.setCell hR hc.1.1 _)
  | .ite c k₁ k₂, L, D', M₁, M₂, evs, hb, hl, hi, hr, hc, hts, hd, hLD, h => by
    unfold Sim
    change (runL ρ ((Body.ite (c.subst R.σ .idx) ((k₁.subst R.σ .idx).renB R.r)
      ((k₂.subst R.σ .idx).renB R.r)).lower ρ R.ι₂) (M₂, evs)).map _ = _
    simp only [Body.sideB, Body.locB, Body.idxCur, Body.readsIn, Body.cellIds, Body.tblNames,
      Body.defs, Bool.and_eq_true, List.mem_append, or_imp, forall_and, and_assoc]
      at hb hl hi hr hc hts hd
    rw [Body.runL_lower_ite, Body.runL_lower_ite, Exp.eval_reloc hR h hLD c hl.1 hi.1 hr.1 hc.1]
    split_ifs
    · exact Body.sim_reloc ρ hR k₁ L D' _ _ evs hb.1 hl.2.1 hi.2.1 hr.2.1 hc.2.1 hts.1 hd.1
        hLD h
    · exact Body.sim_reloc ρ hR k₂ L D' _ _ evs hb.2 hl.2.2 hi.2.2 hr.2.2 hc.2.2 hts.2 hd.2
        hLD h
  | .insert t ms k, L, D', M₁, M₂, evs, hb, hl, hi, hr, hc, hts, hd, hLD, h => by
    unfold Sim
    change (runL ρ ((Body.insert t (Exp.substList R.σ .idx ms)
      ((k.subst R.σ .idx).renB R.r)).lower ρ R.ι₂) (M₂, evs)).map _ = _
    simp only [Body.sideB, Body.locB, Body.idxCur, Body.readsIn, Body.cellIds, Body.tblNames,
      Body.defs, List.mem_cons, Bool.and_eq_true, List.mem_append, or_imp,
      forall_and, forall_eq] at hb hl hi hr hc hts hd
    rw [Body.runL_lower_insert, Body.runL_lower_insert,
      Exp.evalList_reloc hR h hLD ms hl.1 hi.1 hr.1 hc.1]
    exact Body.sim_reloc ρ hR k L D' _ _ evs hb hl.2 hi.2 hr.2 hc.2 hts.2 hd hLD
      (h.insert hts.1 _)
  | .get t ps c k₁ k₂, L, D', M₁, M₂, evs, hb, hl, hi, hr, hc, hts, hd, hLD, h => by
    unfold Sim
    change (runL ρ ((Body.get t (Pat.renBList R.r (ps.map (Pat.subst R.σ .idx)))
      (c.subst R.σ .idx) ((k₁.subst R.σ .idx).renB R.r)
      ((k₂.subst R.σ .idx).renB R.r)).lower ρ R.ι₂) (M₂, evs)).map _ = _
    simp only [Body.sideB, Body.locB, Body.idxCur, Body.readsIn, Body.cellIds, Body.tblNames,
      Body.defs, Bool.and_eq_true, List.mem_append, List.mem_cons, or_imp, forall_and,
      forall_eq, and_assoc] at hb hl hi hr hc hts hd
    rw [Body.runL_lower_get, Body.runL_lower_get,
      getDist_reloc hR h hLD t ps c hts.1 hl.1 hi.1 hr.1 hc.1 hl.2.1 hi.2.1 hr.2.1 hc.2.1 hd.1,
      PMF.bind_map, PMF.map_bind, PMF.map_bind]
    refine pmf_bind_congr_on_support _ fun r hr' => ?_
    cases r with
    | none =>
      exact Body.sim_reloc ρ hR k₂ L D' _ _ evs hb.2 hl.2.2.2 hi.2.2.2 hr.2.2.2
        hc.2.2.2 hts.2.2 hd.2.2 hLD h
    | some bs =>
      have hbs : ∀ b ∈ bs, b.1 ∈ R.T := fun b hb' => by
        obtain ⟨ent, hent⟩ := matchList_of_mem_getMatches (mem_getMatches_of_support hr')
        refine hd.1 b.1 ?_
        rw [← Pat.matchList_vars _ ps ent bs hent]
        exact List.mem_map_of_mem hb'
      exact Body.sim_reloc ρ hR k₁ L (bs.map Prod.fst ++ D') _ _ evs hb.1 hl.2.2.1 hi.2.2.1
        hr.2.2.1 hc.2.2.1 hts.2.1 hd.2.1 (fun y hy => List.mem_append_right _ (hLD y hy))
        (h.write hR bs hbs)
  | .yield, _, _, _, _, _, hb, _, _, _, _, _, _, _, _
  | .abort _, _, _, _, _, _, hb, _, _, _, _, _, _, _, _
  | .find .., _, _, _, _, _, hb, _, _, _, _, _, _, _, _
  | .event .., _, _, _, _, _, hb, _, _, _, _, _, _, _, _
  | .call .., _, _, _, _, _, hb, _, _, _, _, _, _, _, _
  | .hybrid .., _, _, _, _, _, hb, _, _, _, _, _, _, _, _ => by simp [Body.sideB] at hb

end Reloc

/-! ## Returns as assignments -/

section RetAssign

/-- A term of a list of terms in which `x` does not occur does not read `x`. -/
theorem Exp.occurs_of_mem_occursList {x : Var} {ms : List (Exp S)} {m : Exp S} (hm : m ∈ ms)
    (h : Exp.occursList x ms = false) : m.occurs x = false := by
  rw [Exp.occursList_eq_any] at h
  simp only [List.any_eq_false] at h
  simpa using h m hm

/-- **Returns as assignments.** A side body with every `return` replaced by the assignments of the
returned terms to the variables `xs`, which the body does not mention, followed by `K`, runs as
the body followed by the writes of its returned values to `xs` and the run of `K`. -/
theorem Body.run_retAssign (ρ : ParamVal) (ι : IdxEnv) (xs : List Var)
    (K : Body S (ImpSig.empty S)) :
    ∀ (b : Body S (ImpSig.empty S)) (s : HSt S), b.sideB = true →
      (∀ x ∈ xs, b.occurs x = false) →
      runL ρ ((b.retAssign xs K).lower ρ ι) s =
        (runL ρ (b.lower ρ ι) s).bind fun z =>
          runL ρ (K.lower ρ ι) (z.1.2.1.write ι.vals (xs.zip (retOf [] z.1.1)), z.1.2.2)
  | .ret ms n, s, _, hx => by
    rw [Body.runL_lower_ret, PMF.pure_bind]
    have hocc : ∀ y ∈ xs.zip ms, ∀ y' ∈ xs.zip ms, y'.2.occurs y.1 = false := by
      intro y hy y' hy'
      have h1 := hx y.1 (List.of_mem_zip hy).1
      simp only [Body.occurs] at h1
      exact Exp.occurs_of_mem_occursList (List.of_mem_zip hy').2 h1
    change OracleAdv.run (noOracle Unit) (Prog.run (memH ρ)
      (((xs.zip ms).foldr (fun xm b => Body.assign xm.1 xm.2 b) K).lower ρ ι) (s.1, s.2)) () = _
    rw [run_lower_assigns ρ ι K (xs.zip ms) s.1 s.2 hocc]
    simp only [retOf, Exp.evalList_eq_map, List.zip_map_right]
    rfl
  | .sample y t k, s, hb, hx => by
    simp only [Body.sideB] at hb
    simp only [Body.occurs, Bool.or_eq_false_iff, imp_and, forall_and] at hx
    change runL ρ ((Body.sample y t (k.retAssign xs K)).lower ρ ι) s = _
    rw [Body.runL_lower_sample, Body.runL_lower_sample, PMF.bind_bind]
    congr 1
    funext v
    exact Body.run_retAssign ρ ι xs K k _ hb hx.2
  | .assign y m k, s, hb, hx => by
    simp only [Body.sideB] at hb
    simp only [Body.occurs, Bool.or_eq_false_iff, imp_and, forall_and] at hx
    change runL ρ ((Body.assign y m (k.retAssign xs K)).lower ρ ι) s = _
    rw [Body.runL_lower_assign, Body.runL_lower_assign]
    exact Body.run_retAssign ρ ι xs K k _ hb hx.2
  | .letPat p m k₁ k₂, s, hb, hx => by
    simp only [Body.sideB, Bool.and_eq_true] at hb
    simp only [Body.occurs, Bool.or_eq_false_iff, imp_and, forall_and] at hx
    change runL ρ ((Body.letPat p m (k₁.retAssign xs K) (k₂.retAssign xs K)).lower ρ ι) s = _
    rw [Body.runL_lower_letPat, Body.runL_lower_letPat]
    cases Pat.matchIn (s.1.env ι) p (m.eval (s.1.env ι)) with
    | none => exact Body.run_retAssign ρ ι xs K k₂ _ hb.2 hx.2
    | some bs => exact Body.run_retAssign ρ ι xs K k₁ _ hb.1 hx.1.2
  | .setCell c m k, s, hb, hx => by
    simp only [Body.sideB] at hb
    simp only [Body.occurs, Bool.or_eq_false_iff, imp_and, forall_and] at hx
    change runL ρ ((Body.setCell c m (k.retAssign xs K)).lower ρ ι) s = _
    rw [Body.runL_lower_setCell, Body.runL_lower_setCell]
    exact Body.run_retAssign ρ ι xs K k _ hb hx.2
  | .ite c k₁ k₂, s, hb, hx => by
    simp only [Body.sideB, Bool.and_eq_true] at hb
    simp only [Body.occurs, Bool.or_eq_false_iff, imp_and, forall_and] at hx
    change runL ρ ((Body.ite c (k₁.retAssign xs K) (k₂.retAssign xs K)).lower ρ ι) s = _
    rw [Body.runL_lower_ite, Body.runL_lower_ite]
    split_ifs
    · exact Body.run_retAssign ρ ι xs K k₁ _ hb.1 hx.1.2
    · exact Body.run_retAssign ρ ι xs K k₂ _ hb.2 hx.2
  | .insert t ms k, s, hb, hx => by
    simp only [Body.sideB] at hb
    simp only [Body.occurs, Bool.or_eq_false_iff, imp_and, forall_and] at hx
    change runL ρ ((Body.insert t ms (k.retAssign xs K)).lower ρ ι) s = _
    rw [Body.runL_lower_insert, Body.runL_lower_insert]
    exact Body.run_retAssign ρ ι xs K k _ hb hx.2
  | .get t ps c k₁ k₂, s, hb, hx => by
    simp only [Body.sideB, Bool.and_eq_true] at hb
    simp only [Body.occurs, Bool.or_eq_false_iff, imp_and, forall_and] at hx
    change runL ρ ((Body.get t ps c (k₁.retAssign xs K) (k₂.retAssign xs K)).lower ρ ι) s = _
    rw [Body.runL_lower_get, Body.runL_lower_get, PMF.bind_bind]
    congr 1
    funext r
    cases r with
    | none => exact Body.run_retAssign ρ ι xs K k₂ _ hb.2 hx.2
    | some bs => exact Body.run_retAssign ρ ι xs K k₁ _ hb.1 hx.1.2
  | .yield, _, hb, _ | .abort _, _, hb, _ | .find .., _, hb, _ | .event .., _, hb, _
  | .call .., _, hb, _ | .hybrid .., _, hb, _ => by simp [Body.sideB] at hb

end RetAssign

/-! ## Runs of side bodies -/

section SideRun

mutual

/-- The identity substitution leaves a term. -/
theorem Exp.subst_var_idx : ∀ e : Exp S, e.subst (fun x ix => .var x ix) .idx = e
  | .var x ix => by rw [Exp.subst, Exp.substList_var_idx ix]
  | .idx _ => rfl
  | .cell _ => rfl
  | .isDef x ix => by rw [Exp.subst, Exp.substList_var_idx ix]
  | .app f args => by rw [Exp.subst, Exp.substList_var_idx args]

/-- The identity substitution leaves a list of terms. -/
theorem Exp.substList_var_idx :
    ∀ ms : List (Exp S), Exp.substList (fun x ix => .var x ix) .idx ms = ms
  | [] => rfl
  | m :: ms => by rw [Exp.substList, Exp.subst_var_idx m, Exp.substList_var_idx ms]

end

mutual

/-- The identity substitution leaves a pattern. -/
theorem Pat.subst_var_idx : ∀ p : Pat S, p.subst (fun x ix => .var x ix) .idx = p
  | .var _ _ => by rw [Pat.subst]
  | .app f ps => by rw [Pat.subst_app, Pat.substList_var_idx ps]
  | .eq m => by simp only [Pat.subst, Exp.subst_var_idx]

/-- The identity substitution leaves a list of patterns. -/
theorem Pat.substList_var_idx :
    ∀ ps : List (Pat S), ps.map (Pat.subst (fun x ix => .var x ix) .idx) = ps
  | [] => rfl
  | p :: ps => by rw [List.map_cons, Pat.subst_var_idx p, Pat.substList_var_idx ps]

end

mutual

/-- The identity renaming leaves a pattern. -/
theorem Pat.renB_id : ∀ p : Pat S, p.renB id = p
  | .var _ _ => rfl
  | .app f ps => by rw [Pat.renB, Pat.renBList_id ps]
  | .eq _ => rfl

/-- The identity renaming leaves a list of patterns. -/
theorem Pat.renBList_id : ∀ ps : List (Pat S), Pat.renBList id ps = ps
  | [] => rfl
  | p :: ps => by rw [Pat.renBList, Pat.renB_id p, Pat.renBList_id ps]

end

/-- The identity substitution and renaming leave a side body. -/
theorem Body.subst_renB_id {Imp : ImpSig S} :
    ∀ b : Body S Imp, b.sideB = true → (b.subst (fun x ix => .var x ix) .idx).renB id = b
  | .ret ms n, _ => by simp only [Body.subst, Body.renB, Exp.substList_var_idx]
  | .sample y t k, hb => by
    simp only [Body.sideB] at hb
    simp only [Body.subst, Body.renB, Body.subst_renB_id k hb, id]
  | .assign y m k, hb => by
    simp only [Body.sideB] at hb
    simp only [Body.subst, Body.renB, Body.subst_renB_id k hb, Exp.subst_var_idx, id]
  | .letPat p m k₁ k₂, hb => by
    simp only [Body.sideB, Bool.and_eq_true] at hb
    simp only [Body.subst, Body.renB, Body.subst_renB_id k₁ hb.1, Body.subst_renB_id k₂ hb.2,
      Exp.subst_var_idx, Pat.subst_var_idx, Pat.renB_id]
  | .setCell c m k, hb => by
    simp only [Body.sideB] at hb
    simp only [Body.subst, Body.renB, Body.subst_renB_id k hb, Exp.subst_var_idx]
  | .ite c k₁ k₂, hb => by
    simp only [Body.sideB, Bool.and_eq_true] at hb
    simp only [Body.subst, Body.renB, Body.subst_renB_id k₁ hb.1, Body.subst_renB_id k₂ hb.2,
      Exp.subst_var_idx]
  | .insert t ms k, hb => by
    simp only [Body.sideB] at hb
    simp only [Body.subst, Body.renB, Body.subst_renB_id k hb, Exp.substList_var_idx]
  | .get t ps c k₁ k₂, hb => by
    simp only [Body.sideB, Bool.and_eq_true] at hb
    simp only [Body.subst, Body.renB, Body.subst_renB_id k₁ hb.1, Body.subst_renB_id k₂ hb.2,
      Exp.subst_var_idx, Pat.substList_var_idx, Pat.renBList_id]
  | .yield, hb | .abort _, hb | .find .., hb | .event .., hb | .call .., hb | .hybrid .., hb => by
    simp [Body.sideB] at hb

/-- **The outcomes of a side body.** Every outcome of the run of a side body is a `return`, and
the run writes only the variables the body defines, at the current indices. -/
theorem Body.runL_sideB_support (ρ : ParamVal) (ι : IdxEnv) :
    ∀ (b : Body S (ImpSig.empty S)) (s : HSt S), b.sideB = true →
      ∀ z ∈ (runL ρ (b.lower ρ ι) s).support, (∃ vs n, z.1.1 = (.ret vs, some n)) ∧
        ∀ y w, (y ∉ b.defs ∨ w ≠ ι.vals) → z.1.2.1.arr y w = s.1.arr y w
  | .ret ms n, s, _, z, hz => by
    rw [Body.runL_lower_ret, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨⟨_, n, rfl⟩, fun _ _ _ => rfl⟩
  | .sample x t k, s, hb, z, hz => by
    simp only [Body.sideB] at hb
    rw [Body.runL_lower_sample, PMF.mem_support_bind_iff] at hz
    obtain ⟨v, -, hz⟩ := hz
    obtain ⟨h1, h2⟩ := Body.runL_sideB_support ρ ι k _ hb z hz
    refine ⟨h1, fun y w hw => ?_⟩
    simp only [Body.defs, List.mem_cons, not_or] at hw
    rw [h2 y w (by tauto)]
    exact Mem.write_arr_of_not_mem _ _ _ _ _ (by
      simp only [List.map_cons, List.map_nil, List.mem_singleton]
      tauto)
  | .assign x m k, s, hb, z, hz => by
    simp only [Body.sideB] at hb
    rw [Body.runL_lower_assign] at hz
    obtain ⟨h1, h2⟩ := Body.runL_sideB_support ρ ι k _ hb z hz
    refine ⟨h1, fun y w hw => ?_⟩
    simp only [Body.defs, List.mem_cons, not_or] at hw
    rw [h2 y w (by tauto)]
    exact Mem.write_arr_of_not_mem _ _ _ _ _ (by
      simp only [List.map_cons, List.map_nil, List.mem_singleton]
      tauto)
  | .letPat p m k₁ k₂, s, hb, z, hz => by
    simp only [Body.sideB, Bool.and_eq_true] at hb
    rw [Body.runL_lower_letPat] at hz
    cases hm : Pat.matchIn (s.1.env ι) p (m.eval (s.1.env ι)) with
    | none =>
      rw [hm] at hz
      obtain ⟨h1, h2⟩ := Body.runL_sideB_support ρ ι k₂ _ hb.2 z hz
      refine ⟨h1, fun y w hw => h2 y w ?_⟩
      simp only [Body.defs, List.mem_append, not_or] at hw
      tauto
    | some bs =>
      rw [hm] at hz
      obtain ⟨h1, h2⟩ := Body.runL_sideB_support ρ ι k₁ _ hb.1 z hz
      refine ⟨h1, fun y w hw => ?_⟩
      simp only [Body.defs, List.mem_append, not_or] at hw
      rw [h2 y w (by tauto)]
      refine Mem.write_arr_of_not_mem _ _ _ _ _ ?_
      rw [Pat.matchIn_vars _ p _ bs hm]
      tauto
  | .setCell c m k, s, hb, z, hz => by
    simp only [Body.sideB] at hb
    rw [Body.runL_lower_setCell] at hz
    obtain ⟨h1, h2⟩ := Body.runL_sideB_support ρ ι k _ hb z hz
    exact ⟨h1, fun y w hw => h2 y w (by simpa [Body.defs] using hw)⟩
  | .ite c k₁ k₂, s, hb, z, hz => by
    simp only [Body.sideB, Bool.and_eq_true] at hb
    rw [Body.runL_lower_ite] at hz
    split_ifs at hz
    · obtain ⟨h1, h2⟩ := Body.runL_sideB_support ρ ι k₁ _ hb.1 z hz
      refine ⟨h1, fun y w hw => h2 y w ?_⟩
      simp only [Body.defs, List.mem_append, not_or] at hw
      tauto
    · obtain ⟨h1, h2⟩ := Body.runL_sideB_support ρ ι k₂ _ hb.2 z hz
      refine ⟨h1, fun y w hw => h2 y w ?_⟩
      simp only [Body.defs, List.mem_append, not_or] at hw
      tauto
  | .insert t ms k, s, hb, z, hz => by
    simp only [Body.sideB] at hb
    rw [Body.runL_lower_insert] at hz
    obtain ⟨h1, h2⟩ := Body.runL_sideB_support ρ ι k _ hb z hz
    exact ⟨h1, fun y w hw => h2 y w (by simpa [Body.defs] using hw)⟩
  | .get t ps c k₁ k₂, s, hb, z, hz => by
    simp only [Body.sideB, Bool.and_eq_true] at hb
    rw [Body.runL_lower_get, PMF.mem_support_bind_iff] at hz
    obtain ⟨r, hr, hz⟩ := hz
    cases r with
    | none =>
      obtain ⟨h1, h2⟩ := Body.runL_sideB_support ρ ι k₂ _ hb.2 z hz
      refine ⟨h1, fun y w hw => h2 y w ?_⟩
      simp only [Body.defs, List.mem_append, not_or] at hw
      tauto
    | some bs =>
      obtain ⟨h1, h2⟩ := Body.runL_sideB_support ρ ι k₁ _ hb.1 z hz
      refine ⟨h1, fun y w hw => ?_⟩
      simp only [Body.defs, List.mem_append, not_or] at hw
      rw [h2 y w (by tauto)]
      refine Mem.write_arr_of_not_mem _ _ _ _ _ ?_
      obtain ⟨ent, hent⟩ := matchList_of_mem_getMatches (mem_getMatches_of_support hr)
      rw [Pat.matchList_vars _ ps ent bs hent]
      tauto
  | .yield, _, hb, _, _ | .abort _, _, hb, _, _ | .find .., _, hb, _, _
  | .event .., _, hb, _, _ | .call .., _, hb, _, _ | .hybrid .., _, hb, _, _ => by
    simp [Body.sideB] at hb

end SideRun

/-! ## Replication and the side game -/

section Repl

variable {Op : Type} [DecidableEq Op] {q : Op → ℕ}

/-- The guards of an oracle set in the side fragment passing the side conditions, at a call index
below the parameter of the operation: empty, at the indices of the declaration `OSet.sideDecl?`
finds. -/
theorem OSet.guard?_sideOk {nq : Op → ParamId} {Cs ks : List ℕ} (ρ : ParamVal) (ι : IdxEnv)
    (o : Op) (j : ℕ) (hj : j < ρ (nq o)) :
    ∀ Q : OSet S (ImpSig.empty S) (slotIface S Op q), Q.sideB = true →
      Q.sideOk nq Cs ks = true →
      Q.guard? ρ ι o [j] = (Q.sideDecl? o).map fun d => (ι ++ [(d.1, j)], [])
  | .nil, _, _ => rfl
  | .par Q₁ Q₂, hb, h => by
    simp only [OSet.sideOk, OSet.sideB, Bool.and_eq_true] at h hb
    simp only [OSet.guard?, OSet.sideDecl?, OSet.guard?_sideOk ρ ι o j hj Q₁ hb.1 h.1,
      OSet.guard?_sideOk ρ ι o j hj Q₂ hb.2 h.2]
    cases Q₁.sideDecl? o <;> rfl
  | .repl i n Q, hb, h => by
    cases Q <;> simp only [OSet.sideOk, OSet.sideB, reduceCtorEq] at h hb
    rename_i o' xs b g
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h hb
    obtain ⟨rfl, -⟩ := hb
    by_cases ho : o' = o
    · subst ho
      simp [OSet.guard?, OSet.sideDecl?, h.1.1.1 ▸ hj]
    · simp [OSet.guard?, OSet.sideDecl?, ho]
  | .decl .., _, h => by simp [OSet.sideOk] at h

/-- The declaration `OSet.sideDecl?` finds in an oracle set passing `OSet.locB` under the indices
`cur` passes `Body.locB` under `cur` and its index, with its arguments defined. -/
theorem OSet.locB_sideDecl {Imp : ImpSig S} {J : CvIface} {X : List Var} {o : J.Orc}
    {i : RepIdx} {n : ParamId} {xs : List (Var × S.Ty)} {b : Body S Imp} :
    ∀ (Q : OSet S Imp J) (cur : List RepIdx), Q.locB X cur = true →
      Q.sideDecl? o = some (i, n, xs, b) → b.locB X (cur ++ [i]) (xs.map Prod.fst) = true
  | .nil, _, _, hd => by simp [OSet.sideDecl?] at hd
  | .par Q₁ Q₂, cur, h, hd => by
    simp only [OSet.locB, Bool.and_eq_true] at h
    simp only [OSet.sideDecl?] at hd
    cases h₁ : Q₁.sideDecl? o with
    | some v =>
      rw [h₁, Option.some_or] at hd
      cases hd
      exact OSet.locB_sideDecl Q₁ cur h.1 h₁
    | none =>
      rw [h₁, Option.none_or] at hd
      exact OSet.locB_sideDecl Q₂ cur h.2 hd
  | .repl i' n' Q, cur, h, hd => by
    cases Q <;> simp only [OSet.sideDecl?, reduceCtorEq] at hd
    split_ifs at hd
    cases hd
    simpa [OSet.locB] using h
  | .decl .., _, _, hd => by simp [OSet.sideDecl?] at hd

/-- The arguments and temporaries of the declaration `OSet.sideDecl?` finds are temporaries of the
oracle set. -/
theorem OSet.temps_sideDecl {Imp : ImpSig S} {J : CvIface} {o : J.Orc} {i : RepIdx}
    {n : ParamId} {xs : List (Var × S.Ty)} {b : Body S Imp} :
    ∀ Q : OSet S Imp J, Q.sideDecl? o = some (i, n, xs, b) →
      ∀ x ∈ xs.map Prod.fst ++ b.defs, x ∈ Q.temps
  | .nil, hd => by simp [OSet.sideDecl?] at hd
  | .par Q₁ Q₂, hd => by
    simp only [OSet.sideDecl?] at hd
    cases h₁ : Q₁.sideDecl? o with
    | some v =>
      rw [h₁, Option.some_or] at hd
      cases hd
      exact fun x hx => List.mem_append_left _ (OSet.temps_sideDecl Q₁ h₁ x hx)
    | none =>
      rw [h₁, Option.none_or] at hd
      exact fun x hx => List.mem_append_right _ (OSet.temps_sideDecl Q₂ hd x hx)
  | .repl i' n' Q, hd => by
    cases Q <;> simp only [OSet.sideDecl?, reduceCtorEq] at hd
    split_ifs at hd
    cases hd
    simp [OSet.temps]
  | .decl .., hd => by simp [OSet.sideDecl?] at hd

/-- **The invariant of the replication of a side package** with the key `k` and the counts
`cnt`: the game has not aborted, the used instances of an operation are those below its count,
the initial oracle set is available, the memory with the key fixed holds the keys at the empty
index list as `Pkg.keyMem`, and no argument of an operation is defined at an index from its count
on. -/
def Pkg.SideReplInv (ρ : ParamVal) (L : Game S (slotIface S Op q)) (k : TKey S L.init)
    (cnt : Op → ℕ) (c : CvConf (L.game ρ (slotEnc S Op q))) : Prop :=
  c.stopped = false ∧ (∀ o j, c.used o j = decide (j.val < cnt o)) ∧
    c.st.1.avail none [] = some [] ∧
    (∀ y, (c.st.1.fixKey L.init k.toList).mem.arr y [] = (L.keyMem k).arr y []) ∧
    ∀ o i n xs b, L.oracles.sideDecl? o = some (i, n, xs, b) → ∀ a ∈ xs.map Prod.fst, ∀ j,
      cnt o ≤ j → (c.st.1.fixKey L.init k.toList).mem.arr a [j] = none

/-- The invariant holds at the initial configuration with the counts `0`. -/
theorem Pkg.sideReplInv_init (ρ : ParamVal) (L : Game S (slotIface S Op q))
    (k : TKey S L.init) :
    L.SideReplInv ρ k (fun _ => 0) (L.game ρ (slotEnc S Op q)).sys.init := by
  refine ⟨rfl, fun _ _ => by simp [CvGame.sys], rfl, fun y => ?_,
    fun o i n xs b _ a _ m _ => ?_⟩
  · unfold DenSt.fixKey Pkg.keyMem
    exact congrFun (Mem.write_arr_congr_at L.initMem (Mem.empty S) [] _ y rfl) []
  · exact (Mem.write_arr_of_ne a [] [m] (by simp) _ _).trans rfl

/-- Fixing the key keeps the cells and the tables of the memory. -/
theorem DenSt.fixKey_mem_cell_tbl (xs : List (Var × S.Ty)) (k : List (Val S)) (st : DenSt S) :
    (st.fixKey xs k).mem.cell = st.mem.cell ∧ (st.fixKey xs k).mem.tbl = st.mem.tbl := by
  unfold DenSt.fixKey
  split
  · exact ⟨rfl, rfl⟩
  · exact ⟨Mem.write_cell _ _ _, Mem.write_tbl _ _ _⟩

/-- **One call of the replication of a side package** within the grade, as the run of the body of
the declaration of the operation at the call index `cnt o`, from the memory with the key fixed
and the arguments written. -/
theorem Pkg.repl_oracle_run (ρ : ParamVal) (L : Game S (slotIface S Op q)) (nq : Op → ParamId)
    (hside : L.sideOk nq = true) (hL : L.SideB = true) (hρ : ∀ o, ρ (nq o) = q o)
    (dflt : List (Val S)) (k : TKey S L.init) (cnt : Op → ℕ)
    (c : CvConf (L.game ρ (slotEnc S Op q))) (hinv : L.SideReplInv ρ k cnt c)
    (e : Op × List (Val S)) (he : cnt e.1 < q e.1) {i : RepIdx} {n : ParamId}
    {xs : List (Var × S.Ty)} {b : Body S (ImpSig.empty S)}
    (hd : L.oracles.sideDecl? e.1 = some (i, n, xs, b)) :
    (L.repl ρ dflt).oracle k (cnt, c) e =
      (runL ρ (b.lower ρ [(i, cnt e.1)]) ((c.st.1.fixKey L.init k.toList).mem.write [cnt e.1]
          ((xs.map Prod.fst).zip e.2), [])).map fun z =>
        (retOf dflt z.1.1, (Function.update cnt e.1 (cnt e.1 + 1),
          (L.ansOf ρ (slotEnc S Op q) c ⟨e.1, ⟨cnt e.1, he⟩, e.2⟩
            (c.st.1.fixKey L.init k.toList) [(i, cnt e.1)] z).1)) := by
  obtain ⟨hst, hused, hav, -, -⟩ := hinv
  let a : CvCall (slotIface S Op q) := ⟨e.1, ⟨cnt e.1, he⟩, e.2⟩
  have hi : L.inst? ρ c.st.1.avail a.1 ((slotEnc S Op q).idx a.1 a.2.1) =
      some ([(i, cnt e.1)], xs, b) := Pkg.inst?_sideOk hside ρ (hρ e.1) he hav hd
  have hb : (L.game ρ (slotEnc S Op q)).blocked c a = false := by
    simp only [Pkg.SideB, Bool.and_eq_true] at hL
    simp only [Pkg.sideOk, Bool.and_eq_true] at hside
    have hg : L.guardOk ρ c.st.1.mem c.st.1.avail a.1 ((slotEnc S Op q).idx a.1 a.2.1)
        ((slotEnc S Op q).arg a.1 a.2.2) = true := by
      have hq := OSet.guard?_sideOk ρ [] e.1 (cnt e.1) ((hρ e.1).symm ▸ he) L.oracles
        hL.1.1.1.2 hside.1
      simp [Pkg.guardOk, Pkg.guard?, Pkg.siteList, Pkg.oset?, hav, hq, hd, Mem.guardHolds, a,
        slotEnc]
    simp [CvGame.blocked, Pkg.den, hst, hused, a, hi, hg]
  have hrepl : (L.repl ρ dflt).oracle k (cnt, c) e =
      ((L.keyedGame ρ (slotEnc S Op q)).oracle k c a).map fun z =>
        (numDecode dflt z.1, (Function.update cnt e.1 (cnt e.1 + 1), z.2)) := by
    simp only [Pkg.repl, KeyedGame.over, OracleAdv.simOracle, OProt.impl, OProt.number, he,
      ↓reduceDIte, OracleAdv.bind]
    exact (PMF.bind_bind _ _ _).trans
      ((congrArg _ (funext fun z => PMF.pure_bind _ _)).trans rfl)
  rw [hrepl, Pkg.keyedOracle_unblocked ρ _ _ k c a hb hi]
  refine (PMF.map_comp _ _ _).trans ?_
  congr 1
  funext z
  obtain ⟨⟨⟨r, s⟩, h⟩, u⟩ := z
  cases r <;> rfl

/-- The body of the declaration `OSet.sideDecl?` finds in a side oracle set is a side body. -/
theorem OSet.sideB_sideDecl {J : CvIface} {o : J.Orc} {i : RepIdx} {n : ParamId}
    {xs : List (Var × S.Ty)} {b : Body S (ImpSig.empty S)} :
    ∀ Q : OSet S (ImpSig.empty S) J, Q.sideB = true → Q.sideDecl? o = some (i, n, xs, b) →
      b.sideB = true
  | .nil, _, hd => by simp [OSet.sideDecl?] at hd
  | .par Q₁ Q₂, h, hd => by
    simp only [OSet.sideB, Bool.and_eq_true] at h
    simp only [OSet.sideDecl?] at hd
    cases h₁ : Q₁.sideDecl? o with
    | some v =>
      rw [h₁, Option.some_or] at hd
      cases hd
      exact OSet.sideB_sideDecl Q₁ h.1 h₁
    | none =>
      rw [h₁, Option.none_or] at hd
      exact OSet.sideB_sideDecl Q₂ h.2 hd
  | .repl i' n' Q, h, hd => by
    cases Q <;> simp only [OSet.sideDecl?, reduceCtorEq] at hd
    split_ifs at hd
    cases hd
    simp only [OSet.sideB, Bool.and_eq_true] at h
    exact h.2
  | .decl .., _, hd => by simp [OSet.sideDecl?] at hd

/-- **The relocation of the call `j` of the replication** to the call index `0` of the side
game: no substitution and no renaming, the temporaries of `L` as temporaries, call-local
variables and written variables, all cells and tables, the indices `[(i, 0)]` of the side and
`[(i, j)]` of the replication. -/
def Pkg.replReloc {J : CvIface} (L : Game S J) (V : List Var) (i : RepIdx) (j : ℕ) :
    Reloc S where
  σ x ix := .var x ix
  r := id
  as := []
  T := L.oracles.temps
  V := V
  ks := L.init.map Prod.fst
  X := L.oracles.temps
  Y := L.oracles.temps
  cs _ := true
  ts _ := true
  i := i
  ι₁ := [(i, 0)]
  ι₂ := [(i, j)]

/-- The relocation of a call of the replication of a side package satisfies the conditions when
the variables read at the call index are temporaries. -/
theorem Pkg.replReloc_ok {J : CvIface} (L : Game S J) (hL : L.SideB = true) (V : List Var)
    (hV : ∀ x ∈ V, x ∈ L.oracles.temps) (i : RepIdx) (j : ℕ) : (L.replReloc V i j).Ok := by
  simp only [Pkg.SideB, Bool.and_eq_true, List.all_eq_true] at hL
  have hkT : ∀ k ∈ L.init.map Prod.fst, k ∉ L.oracles.temps := fun k hk ht => by
    have := hL.1.2 k ht
    simp [hk] at this
  refine ⟨?_, fun _ _ => rfl, fun t _ _ m => ?_, fun a ha => by simp [Pkg.replReloc] at ha,
    fun _ _ _ _ h => h, fun _ h => h, hkT, hkT, fun a ha => by simp [Pkg.replReloc] at ha, hV⟩
  · simp [Pkg.replReloc, IdxEnv.get, IdxEnv.vals]
  · simp [Pkg.replReloc, Exp.eval, Exp.evalList, Mem.env, IdxEnv.get, IdxEnv.vals]

/-- **One call of the replication within the grade, as a call of the side game.** In a
configuration of the invariant, a call within the grade answers as the side game from the cells
and tables of the configuration, and leaves the cells and tables the side game leaves. -/
theorem Pkg.repl_oracle_sideKeyed (ρ : ParamVal) (L : Game S (slotIface S Op q))
    (nq : Op → ParamId) (hside : L.sideOk nq = true) (hL : L.SideB = true)
    (hρ : ∀ o, ρ (nq o) = q o) (hdecl : ∀ o, (L.oracles.sideDecl? o).isSome = true)
    (dflt : List (Val S)) (k : TKey S L.init) (cnt : Op → ℕ)
    (c : CvConf (L.game ρ (slotEnc S Op q))) (hinv : L.SideReplInv ρ k cnt c)
    (e : Op × List (Val S)) (he : cnt e.1 < q e.1) :
    ((L.repl ρ dflt).oracle k (cnt, c) e).map
        (Prod.map id fun p => (p.2.st.1.mem.cell, p.2.st.1.mem.tbl)) =
      (L.sideKeyed ρ dflt).oracle k (c.st.1.mem.cell, c.st.1.mem.tbl) e := by
  obtain ⟨⟨i, n, xs, b⟩, hd⟩ := Option.isSome_iff_exists.1 (hdecl e.1)
  have hL' := hL
  simp only [Pkg.SideB, Bool.and_eq_true] at hL'
  obtain ⟨hst, hused, hav, hkey, hfresh⟩ := hinv
  have hb : b.sideB = true := OSet.sideB_sideDecl _ hL'.1.1.1.2 hd
  have hlocO : L.oracles.locB L.oracles.temps [] = true := by
    have h := hL'.1.1.2
    simp only [Pkg.locB, Bool.and_eq_true] at h
    exact h.1
  obtain ⟨-, hi, hr, -⟩ := Pkg.sideOk_decl hside hd
  have hT := OSet.temps_sideDecl _ hd
  have hR := L.replReloc_ok hL _ hT i (cnt e.1)
  set H := (c.st.1.fixKey L.init k.toList).mem.write [cnt e.1] ((xs.map Prod.fst).zip e.2)
    with hH
  set M := (L.sideMem k (c.st.1.mem.cell, c.st.1.mem.tbl)).write [0]
    ((xs.map Prod.fst).zip e.2) with hM
  have hcell := DenSt.fixKey_mem_cell_tbl L.init k.toList c.st.1
  have hrel : RelocRel (L.replReloc ((xs.map Prod.fst) ++ b.defs) i (cnt e.1)) H
      (xs.map Prod.fst) M H := by
    refine ⟨?_, fun a ha => by simp [Pkg.replReloc] at ha, fun t ht _ => ?_, fun y hy => ?_,
      fun t ht _ => hT t (List.mem_append_left _ ht)⟩
    · refine Mem.ext_fields rfl (funext fun d => ?_) (funext fun d => ?_)
      · simp [Mem.erase, relocMem, Pkg.replReloc, hH, hM, Mem.write_cell, Pkg.sideMem, hcell.1]
      · simp [Mem.erase, relocMem, Pkg.replReloc, hH, hM, Mem.write_tbl, Pkg.sideMem, hcell.2]
    · have hw := Mem.write_ren_arr id t [0] [cnt e.1] ((xs.map Prod.fst).zip e.2)
        (L.sideMem k (c.st.1.mem.cell, c.st.1.mem.tbl)) (c.st.1.fixKey L.init k.toList).mem
        (fun _ _ => Iff.rfl) (Or.inl ?_)
      · simpa [Pkg.replReloc, IdxEnv.vals] using hw
      · refine (hfresh e.1 i n xs b hd t ht (cnt e.1) le_rfl).trans ?_
        exact (Mem.write_arr_of_ne t [] [0] (by simp) (keyBinds L.init k.toList)
          (Mem.empty S)).symm
    · simp only [Pkg.replReloc] at hy ⊢
      rw [hH, hM, Mem.write_arr_of_ne y [cnt e.1] [] (by simp),
        Mem.write_arr_of_ne y [0] [] (by simp), hkey y]
      rfl
  have hsim := Body.sim_reloc ρ hR b (xs.map Prod.fst) (xs.map Prod.fst) M H [] hb
    (OSet.locB_sideDecl _ [] hlocO hd) hi hr (fun _ _ => rfl)
    (fun _ _ => rfl) (fun x hx => hT x (List.mem_append_right _ hx)) (fun _ h => h) hrel
  simp only [Pkg.replReloc, Body.subst_renB_id b hb] at hsim
  unfold Sim at hsim
  rw [Pkg.repl_oracle_run ρ L nq hside hL hρ dflt k cnt c ⟨hst, hused, hav, hkey, hfresh⟩ e he hd,
    Pkg.sideKeyed_oracle ρ dflt L k _ e hd]
  refine (PMF.map_comp _ _ _).trans ?_
  have h2 := congrArg (PMF.map fun w : Out S × Mem S × List (S.EvName × List (Val S)) =>
    (retOf dflt w.1, (w.2.1.cell, w.2.1.tbl))) hsim
  rw [PMF.map_comp, PMF.map_comp] at h2
  exact h2

/-- **The invariant is kept** by a call of the replication within the grade, which increments
the count of the operation. -/
theorem Pkg.repl_oracle_sideReplInv (ρ : ParamVal) (L : Game S (slotIface S Op q))
    (nq : Op → ParamId) (hside : L.sideOk nq = true) (hL : L.SideB = true)
    (hρ : ∀ o, ρ (nq o) = q o) (hdecl : ∀ o, (L.oracles.sideDecl? o).isSome = true)
    (dflt : List (Val S)) (k : TKey S L.init) (cnt : Op → ℕ)
    (c : CvConf (L.game ρ (slotEnc S Op q))) (hinv : L.SideReplInv ρ k cnt c)
    (e : Op × List (Val S)) (he : cnt e.1 < q e.1) :
    ∀ z ∈ ((L.repl ρ dflt).oracle k (cnt, c) e).support,
      z.2.1 = Function.update cnt e.1 (cnt e.1 + 1) ∧ L.SideReplInv ρ k z.2.1 z.2.2 := by
  obtain ⟨⟨i, n, xs, b⟩, hd⟩ := Option.isSome_iff_exists.1 (hdecl e.1)
  intro z hz
  rw [Pkg.repl_oracle_run ρ L nq hside hL hρ dflt k cnt c hinv e he hd] at hz
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
  have hL' := hL
  simp only [Pkg.SideB, Bool.and_eq_true] at hL'
  have hb : b.sideB = true := OSet.sideB_sideDecl _ hL'.1.1.1.2 hd
  obtain ⟨⟨vs, n', hret⟩, hframe⟩ := Body.runL_sideB_support ρ [(i, cnt e.1)] b _ hb w hw
  obtain ⟨hst, hused, hav, hkey, hfresh⟩ := hinv
  have hdis : ∀ o i₀ n₀ xs₀ b₀, L.oracles.sideDecl? o = some (i₀, n₀, xs₀, b₀) → o ≠ e.1 →
      ∀ a ∈ xs₀.map Prod.fst, a ∉ xs.map Prod.fst ++ b.defs := by
    intro o i₀ n₀ xs₀ b₀ hd₀ ho a ha
    simp only [Pkg.sideOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hside
    rcases hside.2 _ (OSet.sideDecl?_mem _ hd₀) _ (OSet.sideDecl?_mem _ hd) with h | h
    · exact absurd h ho
    · simpa using h a ha
  obtain ⟨⟨⟨r, site⟩, s'⟩, u⟩ := w
  have hframe' : ∀ y w, (y ∉ b.defs ∨ w ≠ [cnt e.1]) → s'.1.arr y w =
      ((c.st.1.fixKey L.init k.toList).mem.write [cnt e.1] ((xs.map Prod.fst).zip e.2)).arr y w :=
    hframe
  simp only [Prod.mk.injEq] at hret
  obtain ⟨rfl, rfl⟩ := hret
  refine ⟨rfl, ?_⟩
  have hfix : ∀ st : DenSt S, st.started = true → st.fixKey L.init k.toList = st := fun st h => by
    simp [DenSt.fixKey, h]
  have hup : ∀ o, cnt o ≤ Function.update cnt e.1 (cnt e.1 + 1) o := fun o => by
    by_cases ho : o = e.1
    · subst ho
      simp
    · simp [Function.update_of_ne ho]
  simp only [Pkg.ansOf, CvGame.ans, CvGame.next]
  refine ⟨by simp [hst, CvRet.map, CvRet.isAbort], fun o j => ?_, ?_, fun y => ?_,
    fun o i₀ n₀ xs₀ b₀ hd₀ a ha j hj => ?_⟩
  · by_cases ho : o = e.1
    · subst ho
      by_cases hj : j = ⟨cnt e.1, he⟩
      · subst hj
        simp
      · have hj' : j.val ≠ cnt e.1 := fun h => hj (Fin.ext h)
        simp only [Function.update_self, Function.update_of_ne hj, hused]
        grind
    · simp [Function.update_of_ne ho, hused]
  · simp only [DenSt.after, ne_eq, reduceCtorEq, not_false_eq_true, Function.update_of_ne]
    exact (congrFun (congrFun (DenSt.fixKey_avail _ _ _) none) []).trans hav
  · rw [hfix _ rfl]
    simp only [DenSt.after]
    rw [hframe' y [] (Or.inr (by simp)), Mem.write_arr_of_ne y [cnt e.1] [] (by simp), hkey]
  · rw [hfix _ rfl]
    simp only [DenSt.after]
    by_cases hj' : j = cnt e.1
    · subst hj'
      have ho : o ≠ e.1 := by
        rintro rfl
        simp at hj
      have hnot := hdis o i₀ n₀ xs₀ b₀ hd₀ ho a ha
      rw [hframe' a _ (Or.inl fun h => hnot (List.mem_append_right _ h)),
        Mem.write_arr_eq_of_not_mem _ a _ _ (fun h => hnot (List.mem_append_left _ (by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
          exact (List.of_mem_zip hp).1)))]
      exact hfresh o i₀ n₀ xs₀ b₀ hd₀ a ha _ (by simpa [Function.update_of_ne ho] using hj)
    · rw [hframe' a [j] (Or.inr (by simpa using hj')),
        Mem.write_arr_of_ne a [cnt e.1] [j] (by simpa using hj')]
      exact hfresh o i₀ n₀ xs₀ b₀ hd₀ a ha j ((hup o).trans hj)

/-- **The replication of a side package accepts as its side game.** Under the side conditions,
with the grade `q o = ρ (nq o)` and a declaration for every operation, the replication `!_q L`
accepts every adversary within the grade with the probability of the side game of `L`. -/
theorem Pkg.accept_repl_sideKeyed (ρ : ParamVal) (L : Game S (slotIface S Op q))
    (nq : Op → ParamId) (hside : L.sideOk nq = true) (hL : L.SideB = true)
    (hρ : ∀ o, ρ (nq o) = q o) (hdecl : ∀ o, (L.oracles.sideDecl? o).isSome = true)
    (dflt : List (Val S)) (B : OracleAdv (Op × List (Val S)) (List (Val S)) Bool)
    (hB : B.IsSlotBound Prod.fst q) :
    (L.repl ρ dflt).accept B = (L.sideKeyed ρ dflt).accept B := by
  unfold KeyedGame.accept
  change ((tkeyDist L.init).bind fun k => (OracleAdv.run ((L.repl ρ dflt).oracle k) B
      ((fun _ => 0), (L.game ρ (slotEnc S Op q)).sys.init)).map Prod.fst) true =
    ((tkeyDist L.init).bind fun k => (OracleAdv.run ((L.sideKeyed ρ dflt).oracle k) B
      (L.initMem.cell, L.initMem.tbl)).map Prod.fst) true
  congr 2
  funext k
  have h := OracleAdv.run_map_state_budget Prod.fst ((L.repl ρ dflt).oracle k)
    ((L.sideKeyed ρ dflt).oracle k)
    (fun p : (Op → ℕ) × CvConf (L.game ρ (slotEnc S Op q)) =>
      (p.2.st.1.mem.cell, p.2.st.1.mem.tbl))
    (fun r p => (∀ o, p.1 o + r o ≤ q o) ∧ L.SideReplInv ρ k p.1 p.2) ?hstep ?hpres B q
    ((fun _ => 0), (L.game ρ (slotEnc S Op q)).sys.init) hB ⟨by simp, L.sideReplInv_init ρ k⟩
  · refine Eq.trans ?_ (congrArg (PMF.map Prod.fst) h)
    rw [PMF.map_comp]
    rfl
  case hstep =>
    rintro r ⟨cnt, c⟩ e ⟨hr, hinv⟩ hpos
    exact L.repl_oracle_sideKeyed ρ nq hside hL hρ hdecl dflt k cnt c hinv e
      (by have := hr e.1; simp only at this; omega)
  case hpres =>
    rintro r ⟨cnt, c⟩ e ⟨hr, hinv⟩ hpos z hz
    obtain ⟨hz1, hz2⟩ := L.repl_oracle_sideReplInv ρ nq hside hL hρ hdecl dflt k cnt c hinv e
      (by have := hr e.1; simp only at this; omega) z hz
    refine ⟨fun o => ?_, hz2⟩
    rw [hz1]
    have := hr o
    by_cases ho : o = e.1
    · subst ho
      simp only [Function.update_self] at this ⊢
      omega
    · simp only [Function.update_of_ne ho] at this ⊢
      omega

end Repl

end CatCrypt.GameLang
