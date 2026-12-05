/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.RemoveAssignArg
public import CatCryptCore.GameLang.Pass.InsertFind
public import CatCryptCore.GameLang.GetDefd

/-!
# `expandTable`: CryptoVerif's `expand get, insert` for one table

CryptoVerif's expansion of the table `t` (Blanchet, *A computationally sound mechanized prover
for security protocols*, IEEE TDSC 2008, the expansion of `insert` and `get`): every
`insert t(M̃); k` becomes `x̃ <- M̃; k`, the entry kept in fresh arrays `x̃` of its insert site,
indexed by the replication indices of the site; every `get t(=N₁, …, =Nₙ) suchthat c in P else Q`
becomes a `find` with one branch per insert site, over fresh index variables `ũ` bounded as the
replication indices of the site, requiring the arrays `x̃[ũ]` and testing
`eq(x₁[ũ], N₁) && … && eq(xₙ[ũ], Nₙ) && c`, every branch continuing with `P` and the else branch
with `Q`. The equality and conjunction symbols of the signature and the constant `true` are given
with the pass (`TblSyms`), with their laws as a hypothesis (`TblSyms.Laws`). The patterns of a
`get` of `t` are equality tests; a pattern binding a variable is refused.

The pass builds the intermediate game `Gm` (`midNode`): each `insert t(M̃); k` becomes
`insert t(M̃); x̃ <- M̃; k`, and each `get` of `t` keeps its table lookup and continues, in its
then branch, with the `find` over the insert sites whose branches and else branch all continue
with `P`. It checks that `Gm` maps back to the game (`Body.bindSame` of the index variables, then
`dropDead` of the arrays), and returns `Gm` with every `insert t` removed and every
`get t … (find … P) Q` replaced by `find … else Q` (`nodeB`).

**Soundness** (`expandTable_sound`), at bound `0`, in three realizations:

* the game and `Gm` with the `find`s removed: `dropDead` of the arrays (`dropDead_sound`);
* that game and `Gm`: the inverse of the insertion of `find`s whose branches continue alike
  (`Pkg.simOver_callProg_bindSame`);
* `Gm` and the result (`Pkg.realizes_tblB`): the memory map empties the table, and the simulation
  holds on the invariant `TblInv` tying each entry of the table to the arrays of an insert site at
  index values in the bounds of the site, and each defined array of a site to an entry. A `get`
  of `Gm` finds a matching entry exactly when the `find` has a candidate (`exists_entry_iff_cand`),
  which uses the types of the entries (from `Pkg.den_wellTyped`), the bounds of the index values
  of the available instances (`AvailIn`) and that each array of a site is undefined at the
  indices of a call until its chain (`Pkg.ConfInv.fresh_inst`).

## Main definitions

* `TblSyms`, `TblSyms.Laws`, `TblSyms.conj` — the symbols of the expansion and their laws.
* `tblTests`, `siteBr`, `getQ` — the branch conditions of the `find` of a `get`.
* `Body.insertsOf`, `Body.getsOf`, `Pkg.insSites`, `Pkg.getSites` — the insert and get sites.
* `chain`, `midNode`, `nodeB`, `Pkg.replBound`, `Body.tblOk`, `Pkg.tblCheck` — the intermediate
  game, the final node map, the bounds of the replication indices and the check.
* `expandTable`, `PassCert.expandTable`, `Step.expandTable` — the pass, its certificate, its step.
* `TblInv`, `AvailIn`, `dropTbl` — the invariant and the map of memories.
* `TblSyms.mapSig`, `InsSite.mapSig` — the symbols and the insert sites along a signature map.

## Main results

* `Pkg.realizes_tblB` — `Gm` and the result realize each other with bound `0`.
* `expandTable_sound` — soundness at bound `0`.
* `expandTable_mapSig`, `Step.mapsTo_expandTable` — the pass along a signature map injective on
  games and on bodies.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## The symbols of the expansion -/

/-- The symbols of the expansion of a table: an equality symbol for each type of entry, the
conjunction and the constant `true` (a `get` condition equal to it is dropped). -/
structure TblSyms (S : CvSig) where
  /-- The equality symbol of each type. -/
  eqs : List (S.Ty × S.Fn)
  /-- The conjunction. -/
  andF : S.Fn
  /-- The constant `true`. -/
  trueC : Exp S

/-- **The laws of the symbols.** An equality symbol at two arguments of its type is true exactly
at equal arguments; the conjunction is true exactly when both arguments are true; the constant
`true` is true. -/
structure TblSyms.Laws (Y : TblSyms S) : Prop where
  /-- The equality symbols. -/
  eq_iff : ∀ t f, (t, f) ∈ Y.eqs → ∀ a b : Val S, a.1 = t → b.1 = t →
    (S.interp f [a, b] = S.boolVal true ↔ a = b)
  /-- The conjunction. -/
  and_iff : ∀ a b : Val S,
    S.interp Y.andF [a, b] = S.boolVal true ↔ a = S.boolVal true ∧ b = S.boolVal true
  /-- The constant `true`. -/
  true_eval : ∀ e : ExpEnv S, Y.trueC.eval e = S.boolVal true

/-- The right-nested conjunction of a list of conditions; `true` for none. -/
def TblSyms.conj (Y : TblSyms S) : List (Exp S) → Exp S
  | [] => Y.trueC
  | [c] => c
  | c :: cs => .app Y.andF [c, TblSyms.conj Y cs]

/-! ## The branch conditions of the `find` of a `get` -/

/-- An insert site: the replication indices of its declaration, the inserted terms and the
arrays of the entry. -/
abbrev InsSite (S : CvSig) := List RepIdx × List (Exp S) × List Var

/-- The equality tests `eq(xᵢ[ix], Nᵢ)` of the patterns `=Nᵢ` against the arrays `xᵢ` at the index
terms `ix`, at the entry types `ts`; `none` at a pattern that is not an equality test, at a type
without an equality symbol, or at lists of different lengths. -/
def tblTests (Y : TblSyms S) (ix : List (Exp S)) :
    List S.Ty → List Var → List (Pat S) → Option (List (Exp S))
  | [], [], [] => some []
  | t :: ts, x :: xs, .eq m :: ps =>
    match Y.eqs.lookup t, tblTests Y ix ts xs ps with
    | some f, some es => some (.app f [.var x ix, m] :: es)
    | _, _ => none
  | _, _, _ => none

/-- The branch condition of the insert site with replication indices `cur` and arrays `xs`, for a
`get` at the replication indices `gc` with patterns `ps` and condition `c`, over the index
variables `us`, innermost first, bounded as `cur`. -/
def siteBr (Y : TblSyms S) (B : RepIdx → Option ParamId) (ts : List S.Ty) (gc : List RepIdx)
    (ps : List (Pat S)) (c : Exp S) (cur : List RepIdx) (xs : List Var) (us : List Var) :
    Option (FindBr S) :=
  if us.length = cur.length then
    match cur.reverse.mapM B with
    | none => none
    | some bnds =>
      let ix : List (Exp S) := us.reverse.map fun u => .var u (gc.map .idx)
      match tblTests Y ix ts xs ps with
      | none => none
      | some es =>
        some (us.zip bnds, xs.map fun x => (x, ix),
          Y.conj (es ++ if c = Y.trueC then [] else [c]))
  else none

/-- The branch conditions of the `find` of a `get`, one per insert site, the index variables
`us` taken in turn by the sites. -/
def getQ (Y : TblSyms S) (B : RepIdx → Option ParamId) (ts : List S.Ty) (gc : List RepIdx)
    (ps : List (Pat S)) (c : Exp S) : List (InsSite S) → List Var → Option (FindQ S)
  | [], [] => some []
  | s :: ins, us =>
    match siteBr Y B ts gc ps c s.1 s.2.2 (us.take s.1.length),
      getQ Y B ts gc ps c ins (us.drop s.1.length) with
    | some br, some q => some (br :: q)
    | _, _ => none
  | [], _ :: _ => none

/-! ## Insert and get sites -/

mutual

/-- The inserted terms of the `insert`s of the table `t` of a body, in order. -/
def Body.insertsOf (t : S.TblName) : Body S Imp → List (List (Exp S))
  | .ret .. | .yield | .abort _ => []
  | .insert t' ms k => (if t' = t then [ms] else []) ++ k.insertsOf t
  | .sample _ _ k | .assign _ _ k | .setCell _ _ k | .event _ _ k | .call _ _ _ k =>
    k.insertsOf t
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ =>
    k₁.insertsOf t ++ k₂.insertsOf t
  | .find bs k => Branches.insertsOf t bs ++ k.insertsOf t

/-- `Body.insertsOf` in the branches of a `find`. -/
def Branches.insertsOf (t : S.TblName) : Branches S Imp → List (List (Exp S))
  | .nil => []
  | .cons _ _ _ k rest => k.insertsOf t ++ Branches.insertsOf t rest

end

mutual

/-- The patterns and conditions of the `get`s of the table `t` of a body, in order. -/
def Body.getsOf (t : S.TblName) : Body S Imp → List (List (Pat S) × Exp S)
  | .ret .. | .yield | .abort _ => []
  | .get t' ps c k₁ k₂ => (if t' = t then [(ps, c)] else []) ++ k₁.getsOf t ++ k₂.getsOf t
  | .sample _ _ k | .assign _ _ k | .setCell _ _ k | .event _ _ k | .call _ _ _ k
  | .insert _ _ k => k.getsOf t
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .hybrid _ _ k₁ k₂ => k₁.getsOf t ++ k₂.getsOf t
  | .find bs k => Branches.getsOf t bs ++ k.getsOf t

/-- `Body.getsOf` in the branches of a `find`. -/
def Branches.getsOf (t : S.TblName) : Branches S Imp → List (List (Pat S) × Exp S)
  | .nil => []
  | .cons _ _ _ k rest => k.getsOf t ++ Branches.getsOf t rest

end

/-- The insert sites of the table `t` of a package, with the replication indices of their
declarations, in the order of `Pkg.declCurs`. -/
def Pkg.insSites (t : S.TblName) (P : Pkg S Imp I) : List (List RepIdx × List (Exp S)) :=
  P.declCurs.flatMap fun dc => (dc.1.2.2.insertsOf t).map fun ms => (dc.2, ms)

/-- The get sites of the table `t` of a package, with the replication indices of their
declarations, in the order of `Pkg.declCurs`. -/
def Pkg.getSites (t : S.TblName) (P : Pkg S Imp I) :
    List (List RepIdx × List (Pat S) × Exp S) :=
  P.declCurs.flatMap fun dc => (dc.1.2.2.getsOf t).map fun pc => (dc.2, pc)

/-! ## The bounds of the replication indices -/

/-- The replication indices of the `foreach` nodes of an oracle set with their bounds. -/
def OSet.repls : OSet S Imp I → List (RepIdx × ParamId)
  | .nil => []
  | .par Q₁ Q₂ => Q₁.repls ++ Q₂.repls
  | .repl i n Q => (i, n) :: Q.repls
  | .decl .. => []

/-- The replication indices of the `foreach` nodes of a package with their bounds. -/
def Pkg.repls (P : Pkg S Imp I) : List (RepIdx × ParamId) :=
  P.oracles.repls ++ P.sites.flatMap fun e => e.2.repls

/-- The bound of a replication index: that of its first `foreach` node. -/
def Pkg.replBound (P : Pkg S Imp I) (i : RepIdx) : Option ParamId := P.repls.lookup i

/-- Whether every `foreach` node of a replication index has the bound of its first one. -/
def Pkg.replsOk (P : Pkg S Imp I) : Bool := P.repls.all fun r => P.replBound r.1 == some r.2

/-! ## The intermediate game and the result -/

/-- The assignments `x₁ <- M₁; …; xₙ <- Mₙ` before `k`. -/
def chain (xs : List Var) (ms : List (Exp S)) (k : Body S Imp) : Body S Imp :=
  (xs.zip ms).foldr (fun xm k => .assign xm.1 xm.2 k) k

/-- **The node map of the intermediate game.** An `insert t(M̃); k` of an insert site with arrays
`x̃` (looked up by its terms in `iq`) becomes `insert t(M̃); x̃ <- M̃; k`; a
`get t(p̃) suchthat c in P else Q` with branch conditions `q` (looked up in `gq`) becomes
`get t(p̃) suchthat c in (find q, every branch and the else branch P) else Q`. -/
def midNode (t : S.TblName) (iq : List (List (Exp S) × List Var))
    (gq : List ((List (Pat S) × Exp S) × FindQ S)) : Body S Imp → Option (Body S Imp)
  | .insert t' ms k =>
    if t' = t then (iq.lookup ms).map fun xs => .insert t ms (chain xs ms k) else none
  | .get t' ps c kT kE =>
    if t' = t then (gq.lookup (ps, c)).map fun q => .get t ps c (insFind q kT) kE else none
  | _ => none

/-- **The node map of the result.** An `insert t(M̃); k` becomes `k`; a
`get t(p̃) suchthat c in (find bs else P) else Q` becomes `find bs else Q`. -/
def nodeB (t : S.TblName) : Body S Imp → Option (Body S Imp)
  | .insert t' _ k => if t' = t then some k else none
  | .get t' _ _ (.find bs _) kE => if t' = t then some (.find bs kE) else none
  | _ => none

/-- Whether a pattern is an equality test. -/
def Pat.isEq : Pat S → Bool
  | .eq _ => true
  | _ => false

/-- Whether the variable `u` does not occur in the term of an equality test. -/
def Pat.eqFree (u : Var) : Pat S → Bool
  | .eq m => !m.occurs u
  | _ => true

/-- The chain `x₁ <- M₁; …; xₙ <- Mₙ` at the head of a body: its continuation, when the body starts
with it. -/
def unchain : List Var → List (Exp S) → Body S Imp → Option (Body S Imp)
  | [], [], k => some k
  | x :: xs, m :: ms, .assign y m' k => if x = y ∧ m = m' then unchain xs ms k else none
  | _, _, _ => none

mutual

/-- **The check of the intermediate game at a body** at the replication indices `cur`, the arrays
`al` of a chain being assigned. Every `insert t(M̃); k` is an insert site of `ins` at `cur`
followed by its chain, whose arrays the rest of the body does not define; every `get` of `t` has
equality patterns and continues in its then branch with the `find` of the branch conditions
`getQ` gives, every branch and the else branch alike; no binder outside the chains defines a
variable of `X`, the arrays of the sites. -/
def Body.tblOk (t : S.TblName) (Y : TblSyms S) (B : RepIdx → Option ParamId)
    (ins : List (InsSite S)) (X : List Var) (cur : List RepIdx) (al : List Var) :
    Body S Imp → Bool
  | .ret .. | .yield | .abort _ => true
  | .sample x _ k => !X.contains x && k.tblOk t Y B ins X cur []
  | .assign x _ k => (al.head? == some x || !X.contains x) && k.tblOk t Y B ins X cur al.tail
  | .letPat p _ k₁ k₂ =>
    p.vars.all (fun x => !X.contains x) && k₁.tblOk t Y B ins X cur [] &&
      k₂.tblOk t Y B ins X cur []
  | .setCell _ _ k | .event _ _ k => k.tblOk t Y B ins X cur []
  | .ite _ k₁ k₂ | .hybrid _ _ k₁ k₂ =>
    k₁.tblOk t Y B ins X cur [] && k₂.tblOk t Y B ins X cur []
  | .find bs k => Branches.tblOk t Y B ins X cur bs && k.tblOk t Y B ins X cur []
  | .call xs _ _ k => xs.all (fun x => !X.contains x) && k.tblOk t Y B ins X cur []
  | .insert t' ms k =>
    if t' = t then
      match ins.find? (fun s => s.1 == cur && s.2.1 == ms) with
      | some s =>
        (match unchain s.2.2 ms k with
          | some k' => s.2.2.all (fun x => !k'.defs.contains x)
          | none => false) && k.tblOk t Y B ins X cur s.2.2
      | none => false
    else k.tblOk t Y B ins X cur []
  | .get t' ps c kT kE =>
    (Pat.varsList ps).all (fun x => !X.contains x) &&
    (if t' = t then
      ps.all Pat.isEq &&
        match kT with
        | .find bs k₁ =>
          bs == Branches.ofQuery k₁ bs.query &&
            getQ Y B (S.tblTy t) cur ps c ins (FindQ.vars bs.query) == some bs.query &&
            decide (FindQ.vars bs.query).Nodup &&
            (FindQ.vars bs.query).all fun u => !c.occurs u && ps.all (Pat.eqFree u)
        | _ => false
    else true) &&
    kT.tblOk t Y B ins X cur [] && kE.tblOk t Y B ins X cur []

/-- `Body.tblOk` in the branches of a `find`: no index variable in `X`. -/
def Branches.tblOk (t : S.TblName) (Y : TblSyms S) (B : RepIdx → Option ParamId)
    (ins : List (InsSite S)) (X : List Var) (cur : List RepIdx) : Branches S Imp → Bool
  | .nil => true
  | .cons us _ _ k rest =>
    us.all (fun u => !X.contains u.1) && k.tblOk t Y B ins X cur [] &&
      Branches.tblOk t Y B ins X cur rest

end

/-- **The check of the intermediate game**: bounds of the replication indices, distinct arrays of
the sites, no cell, entries with at least one component, one array and one term of the entry type
per entry at each site, terms that
do not read the arrays, no array of a site among the draws, the arguments or read by a guard, and
every declaration passes `Body.tblOk`. -/
def Pkg.tblCheck (t : S.TblName) (Y : TblSyms S) (ins : List (InsSite S)) (P : Pkg S Imp I) :
    Bool :=
  let X := ins.flatMap fun s => s.2.2
  P.replsOk && decide X.Nodup && P.cells.isEmpty && !(S.tblTy t).isEmpty &&
    ins.all (fun s =>
      s.2.2.length == (S.tblTy t).length && s.2.1.length == (S.tblTy t).length &&
        Exp.tyList P.tyEnv s.2.1 == (S.tblTy t).map some &&
        X.all fun x => !Exp.occursList x s.2.1) &&
    P.init.all (fun y => !X.contains y.1) && P.allDecl (guardOffX X) &&
    P.declCurs.all fun dc =>
      (dc.1.2.1.all fun a => !X.contains a.1) && dc.1.2.2.tblOk t Y P.replBound ins X dc.2 []

/-- The insert sites of `t` of a package with their arrays `X`, one list per site. -/
def Pkg.insOf (t : S.TblName) (X : List (List Var)) (P : Pkg S Imp I) : List (InsSite S) :=
  ((P.insSites t).zip X).map fun p => (p.1.1, p.1.2, p.2)

/-- The branch conditions of the `find` of each get site of `t`, keyed by its patterns and
condition, the index variables `U` one list per get site. -/
def Pkg.getQs (t : S.TblName) (Y : TblSyms S) (X U : List (List Var)) (P : Pkg S Imp I) :
    Option (List ((List (Pat S) × Exp S) × FindQ S)) :=
  ((P.getSites t).zip U).mapM fun p =>
    (getQ Y P.replBound (S.tblTy t) p.1.1 p.1.2.1 p.1.2.2 (P.insOf t X) p.2).map
      fun q => ((p.1.2.1, p.1.2.2), q)

/-- The intermediate game of the expansion, from the branch conditions `gq`. -/
def Pkg.tblMid (t : S.TblName) (X : List (List Var))
    (gq : List ((List (Pat S) × Exp S) × FindQ S)) (P : Pkg S Imp I) : Pkg S Imp I :=
  P.mapBody (Body.rw (midNode t ((P.insOf t X).map fun s => (s.2.1, s.2.2)) gq))

/-- **CryptoVerif's `expand get, insert` of the table `t`.** The arrays `X` of the insert sites
and the index variables `U` of the get sites are given, one list per site in the order of
`Pkg.declCurs`; the index variables of a get site are taken in turn by the insert sites,
innermost first. `none` when the numbers of sites do not match, when a condition of a `find`
cannot be formed, or when the intermediate game fails its checks. -/
def expandTable (t : S.TblName) (Y : TblSyms S) (X U : List (List Var)) (P : Pkg S Imp I) :
    Option (Pkg S Imp I) :=
  if (P.insSites t).length = X.length ∧ (P.getSites t).length = U.length then
    match P.getQs t Y X U with
    | none => none
    | some gq =>
      let Gm := P.tblMid t X gq
      let G1 := Gm.mapBody (Body.rw (Body.bindSame U.flatten))
      if dropDead X.flatten G1 = some P ∧ U.flatten.all (fun u => G1.freshB u) = true ∧
          Gm.wfB = true ∧ Gm.tblCheck t Y (P.insOf t X) = true then
        some (Gm.mapBody (Body.rw (nodeB t)))
      else none
  else none

/-- The content of `expandTable` when it returns a package. -/
theorem expandTable_spec {t : S.TblName} {Y : TblSyms S} {X U : List (List Var)}
    {P P' : Pkg S Imp I} (h : expandTable t Y X U P = some P') :
    ∃ gq, P.getQs t Y X U = some gq ∧
      dropDead X.flatten ((P.tblMid t X gq).mapBody (Body.rw (Body.bindSame U.flatten))) =
        some P ∧
      (∀ u ∈ U.flatten,
        ((P.tblMid t X gq).mapBody (Body.rw (Body.bindSame U.flatten))).freshB u = true) ∧
      (P.tblMid t X gq).wfB = true ∧ (P.tblMid t X gq).tblCheck t Y (P.insOf t X) = true ∧
      P' = (P.tblMid t X gq).mapBody (Body.rw (nodeB t)) := by
  unfold expandTable at h
  split_ifs at h with h1
  split at h
  · cases h
  · rename_i gq hgq
    dsimp only at h
    split_ifs at h with h2
    cases h
    obtain ⟨h3, h4, h5, h6⟩ := h2
    exact ⟨gq, hgq, h3, fun u hu => List.all_eq_true.1 h4 u hu, h5, h6, rfl⟩

/-! ## The invariant of the intermediate game -/

section Inv

variable (ρ : ParamVal)

/-- Index values within the bounds of the replication indices `cur`. -/
def InRange (B : RepIdx → Option ParamId) (cur : List RepIdx) (w : List ℕ) : Prop :=
  List.Forall₂ (fun i v => ∃ n, B i = some n ∧ v < ρ n) cur w

/-- The arrays `xs` of a memory at the index values `w`. -/
def siteVals (m : Mem S) (xs : List Var) (w : List ℕ) : List (Option (Val S)) :=
  xs.map fun x => m.arr x w

/-- **The invariant of the table `t`.** Every entry has the entry types and is the value of the
arrays of an insert site at index values within the bounds of the site; every insert site with a
defined array at index values within the bounds has all its arrays there equal to an entry. -/
structure TblInv (B : RepIdx → Option ParamId) (t : S.TblName) (ins : List (InsSite S))
    (m : Mem S) : Prop where
  /-- Entries are the arrays of a site. -/
  entry : ∀ e ∈ m.tbl t, e.map Sigma.fst = S.tblTy t ∧
    ∃ s ∈ ins, ∃ w, InRange ρ B s.1 w ∧ siteVals m s.2.2 w = e.map some
  /-- Defined arrays of a site are an entry. -/
  site : ∀ s ∈ ins, ∀ w, ∀ x ∈ s.2.2, (m.arr x w).isSome →
    ∃ e ∈ m.tbl t, siteVals m s.2.2 w = e.map some

/-- The indices of every available oracle set are within the bounds of the replication
indices. -/
def AvailIn (B : RepIdx → Option ParamId) (av : AvailMap) : Prop :=
  ∀ s π ι, av s π = some ι → InRange ρ B (ι.map Prod.fst) ι.vals

end Inv

/-- The memory with the table `t` emptied. -/
def dropTbl (t : S.TblName) (m : Mem S) : Mem S :=
  { m with tbl := Function.update m.tbl t [] }

/-- Emptying a table keeps the initial memory. -/
theorem dropTbl_initMem (t : S.TblName) (P : Pkg S Imp I) : dropTbl t P.initMem = P.initMem := by
  simp [dropTbl, Pkg.initMem]

/-- Emptying a table commutes with writes. -/
theorem dropTbl_write (t : S.TblName) (ĩ : List ℕ) :
    ∀ (bs : List (Var × Val S)) (m : Mem S), dropTbl t (m.write ĩ bs) = (dropTbl t m).write ĩ bs
  | [], _ => rfl
  | b :: bs, m => by
    rw [Mem.write, Mem.write, dropTbl_write t ĩ bs]
    rfl

/-- Emptying a table keeps whether a guard holds. -/
theorem Pkg.guardOk_dropTbl (ρ : ParamVal) (P : Pkg S Imp I) (t : S.TblName) (m : Mem S)
    (av : AvailMap) (o : I.Orc) (ĩ : List ℕ) (vs : List (Val S)) :
    P.guardOk ρ (dropTbl t m) av o ĩ vs = P.guardOk ρ m av o ĩ vs := by
  unfold Pkg.guardOk
  split
  · have e : (dropTbl t m).erase (P.init.map Prod.fst) =
        dropTbl t (m.erase (P.init.map Prod.fst)) := rfl
    rw [e, ← dropTbl_write]
    rfl
  · rfl

/-! ## The `find` of a `get` against the table -/

section GetFind

/-- An index tuple below the bounds componentwise is a tuple of `tuples`. -/
theorem mem_tuples_of_forall₂ : ∀ {vs ns : List ℕ}, List.Forall₂ (· < ·) vs ns → vs ∈ tuples ns
  | _, _, .nil => by simp [tuples]
  | v :: vs, _ :: _, .cons h hs => by
    simp only [tuples, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨v, h, vs, mem_tuples_of_forall₂ hs, rfl⟩

/-- A list of `List.lookup` has the pair it finds. -/
theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List (α × β)) (a : α) (b : β), l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp at h
  | (a', b') :: l, a, b, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hab
      have : a = a' := by simpa using hab
      subst this
      cases h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some l a b h)

/-- The variables of equality tests: none. -/
theorem Pat.varsList_of_isEq : ∀ ps : List (Pat S), ps.all Pat.isEq = true → Pat.varsList ps = []
  | [], _ => rfl
  | .eq _ :: ps, h => by
    simp only [List.all_cons, Pat.isEq, Bool.true_and] at h
    simp [Pat.varsList, Pat.vars, Pat.varsList_of_isEq ps h]
  | .var .. :: _, h => by simp [Pat.isEq] at h
  | .app .. :: _, h => by simp [Pat.isEq] at h

/-- The value of a conjunction: true exactly when every conjunct is true. -/
theorem TblSyms.conj_eval {Y : TblSyms S} (hY : Y.Laws) (e : ExpEnv S) :
    ∀ l : List (Exp S), (Y.conj l).eval e = S.boolVal true ↔ ∀ c ∈ l, c.eval e = S.boolVal true
  | [] => by simp [TblSyms.conj, hY.true_eval]
  | [c] => by simp [TblSyms.conj]
  | c :: c' :: cs => by
    have h : Y.conj (c :: c' :: cs) = .app Y.andF [c, Y.conj (c' :: cs)] := rfl
    rw [h, Exp.eval]
    simp only [Exp.evalList, hY.and_iff, TblSyms.conj_eval hY e (c' :: cs)]
    simp

/-- A list of `Option.mapM` results is related componentwise to its arguments. -/
theorem forall₂_of_mapM {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM f = some r → List.Forall₂ (fun a b => f a = some b) l r
  | [], r, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    exact .nil
  | a :: l, r, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    exact .cons hb (forall₂_of_mapM f l bs hbs)

/-- A write of distinct variables writes each binding. -/
theorem Mem.write_arr_of_mem (m : Mem S) (w : List ℕ) :
    ∀ (bs : List (Var × Val S)), (bs.map Prod.fst).Nodup → ∀ b ∈ bs,
      (m.write w bs).arr b.1 w = some b.2
  | [], _, b, hb => by cases hb
  | b' :: bs, hn, b, hb => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [Mem.write]
    rcases List.mem_cons.1 hb with rfl | hb
    · rw [Mem.write_arr_eq_of_not_mem w b.1 bs _ hn.1]
      simp
    · exact Mem.write_arr_of_mem _ w bs hn.2 b hb

variable {Y : TblSyms S}

/-- **The equality tests of a site against an entry.** The tests of `tblTests` are true at an
environment where the arrays hold the entry exactly when the entry matches the patterns, when the
patterns have the entry types and their equality tests are defined at a well-typed environment. -/
theorem tblTests_iff (TS : S.Typed) (hY : Y.Laws) {T : TyEnv S} (e e₀ : ExpEnv S)
    (he₀ : e₀.WellTyped T) (ix : List (Exp S)) :
    ∀ (ts : List S.Ty) (xs : List Var) (ps : List (Pat S)) (es : List (Exp S))
      (ent : List (Val S)), tblTests Y ix ts xs ps = some es → ent.map Sigma.fst = ts →
      xs.map (fun x => e.read x (Exp.evalList e ix)) = ent →
      (∀ m, Pat.eq m ∈ ps → m.eval e = m.eval e₀) →
      Pat.HasTyList T ps ts → Pat.DefdList e₀ ps →
      ((∀ c ∈ es, c.eval e = S.boolVal true) ↔ Pat.matchList e₀ ps ent = some []) := by
  intro ts
  induction ts with
  | nil =>
    intro xs ps es ent h hent hx _ _ _
    match xs, ps with
    | [], [] =>
      simp only [tblTests, Option.some.injEq] at h
      subst h
      simp only [List.map_nil] at hx
      subst hx
      simp [Pat.matchList]
    | _ :: _, _ => simp [tblTests] at h
    | [], _ :: _ => simp [tblTests] at h
  | cons t ts ih =>
    intro xs ps es ent h hent hx hm hpsT hd
    match xs, ps with
    | x :: xs, .eq m :: ps =>
      have hpT : Pat.HasTy T (.eq m) t ∧ Pat.HasTyList T ps ts := by
        cases hpsT
        constructor <;> assumption
      have hmT : Exp.HasTy T m t := by
        cases hpT.1
        assumption
      have hmd : m.Defd e₀ := hd.1
      simp only [tblTests] at h
      split at h
      · rename_i f es' hf hes
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨v, ent', rfl⟩ : ∃ v ent', ent = v :: ent' := by
          cases ent with
          | nil => simp at hx
          | cons v ent' => exact ⟨v, ent', rfl⟩
        simp only [List.map_cons, List.cons.injEq] at hent hx
        have ih' := ih xs ps es' ent' hes hent.2 hx.2
          (fun m' hm' => hm m' (List.mem_cons_of_mem _ hm')) hpT.2 hd.2
        have heq := hY.eq_iff t f (mem_of_lookup_eq_some _ _ _ hf) v (m.eval e₀) hent.1
          (Exp.eval_hasTy TS he₀ m t hmT hmd)
        simp only [List.mem_cons, forall_eq_or_imp, ih', Exp.eval, Exp.evalList, hx.1,
          hm m List.mem_cons_self, heq, Pat.matchList, Pat.matchIn]
        by_cases hv : m.eval e₀ = v
        · subst hv
          simp only [true_and, ↓reduceIte]
          cases Pat.matchList e₀ ps ent' <;> simp
        · simp only [Ne.symm hv, false_and, hv, ↓reduceIte, reduceCtorEq]
      · cases h
    | [], _ => simp [tblTests] at h
    | _ :: _, [] => simp [tblTests] at h
    | _ :: _, .var .. :: _ => simp [tblTests] at h
    | _ :: _, .app .. :: _ => simp [tblTests] at h

/-- The branch conditions `getQ` forms, one per insert site, over sublists of the index
variables. -/
theorem getQ_forall₂ {B : RepIdx → Option ParamId} {ts : List S.Ty} {gc : List RepIdx}
    {ps : List (Pat S)} {c : Exp S} :
    ∀ (ins : List (InsSite S)) (us : List Var) (q : FindQ S),
      getQ Y B ts gc ps c ins us = some q →
      List.Forall₂ (fun s br => ∃ us', us'.Sublist us ∧
        siteBr Y B ts gc ps c s.1 s.2.2 us' = some br) ins q
  | [], [], q, h => by
    simp only [getQ, Option.some.injEq] at h
    subst h
    exact .nil
  | [], _ :: _, q, h => by simp [getQ] at h
  | s :: ins, us, q, h => by
    simp only [getQ] at h
    split at h
    · rename_i br q' hbr hq'
      simp only [Option.some.injEq] at h
      subst h
      refine .cons ⟨_, List.take_sublist _ _, hbr⟩ ?_
      exact (getQ_forall₂ ins _ q' hq').imp fun _ _ ⟨us', h1, h2⟩ =>
        ⟨us', h1.trans (List.drop_sublist _ _), h2⟩
    · cases h

/-- The content of a branch condition `siteBr` forms. -/
theorem siteBr_spec {B : RepIdx → Option ParamId} {ts : List S.Ty} {gc : List RepIdx}
    {ps : List (Pat S)} {c : Exp S} {cur : List RepIdx} {xs us : List Var} {br : FindBr S}
    (h : siteBr Y B ts gc ps c cur xs us = some br) :
    ∃ bnds es, us.length = cur.length ∧ cur.reverse.mapM B = some bnds ∧
      tblTests Y (us.reverse.map fun u => .var u (gc.map .idx)) ts xs ps = some es ∧
      br = (us.zip bnds, xs.map (fun x => (x, us.reverse.map fun u => .var u (gc.map .idx))),
        Y.conj (es ++ if c = Y.trueC then [] else [c])) := by
  unfold siteBr at h
  by_cases hl : us.length = cur.length
  · rw [ite_eq_left hl] at h
    split at h
    · cases h
    · rename_i bnds hb
      dsimp only at h
      split at h
      · cases h
      · rename_i es hes
        cases h
        exact ⟨bnds, es, hl, hb, hes, rfl⟩
  · rw [ite_eq_right hl] at h
    cases h

/-- Two relations over a common list combine into a relation between the other lists. -/
theorem forall₂_comb {α β γ : Type} {R₁ : α → β → Prop} {R₂ : α → γ → Prop} {R₃ : β → γ → Prop}
    (H : ∀ a b c, R₁ a b → R₂ a c → R₃ b c) :
    ∀ {l : List α} {l₁ : List β} {l₂ : List γ}, List.Forall₂ R₁ l l₁ → List.Forall₂ R₂ l l₂ →
      List.Forall₂ R₃ l₁ l₂
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h₁ hs₁, .cons h₂ hs₂ => .cons (H _ _ _ h₁ h₂) (forall₂_comb H hs₁ hs₂)

/-- A term in which no variable of the bindings occurs evaluates alike after the writes. -/
theorem Exp.eval_write_of_not_occurs (m : Mem S) (ι : IdxEnv) (w : List ℕ)
    (bs : List (Var × Val S)) (e : Exp S) (h : ∀ x ∈ bs.map Prod.fst, e.occurs x = false) :
    e.eval ((m.write w bs).env ι) = e.eval (m.env ι) := by
  refine Exp.eval_congr (e := (m.write w bs).env ι) (e' := m.env ι) rfl (by simp [Mem.env]) e
    fun x hx => ?_
  have hxb : x ∉ bs.map Prod.fst := fun hm => by simp [h x hm] at hx
  have harr := Mem.write_arr_eq_of_not_mem w x bs m hxb
  exact ⟨by simp only [Mem.env, harr], by simp only [Mem.env, harr]⟩

/-- The index terms of a branch condition of a site evaluate, after the bindings of the index
variables at the current indices, to the index values, innermost last. -/
theorem evalList_ix (m : Mem S) (ι : IdxEnv) (hn : (ι.map Prod.fst).Nodup) (us : List Var)
    (bnds : List ParamId) (vs : List ℕ) (hu : us.Nodup) (hb : bnds.length = us.length)
    (hv : vs.length = us.length) :
    Exp.evalList ((m.write ι.vals (findBind (us.zip bnds) vs)).env ι)
      (us.reverse.map fun u => .var u ((ι.map Prod.fst).map .idx)) =
      vs.reverse.map S.idxVal := by
  have hfst : (findBind (S := S) (us.zip bnds) vs).map Prod.fst = us := by
    rw [findBind_fst _ _ (by simp [hb, hv]), List.map_fst_zip (by omega)]
  have harr : ∀ k (hk : k < us.length), (m.write ι.vals (findBind (us.zip bnds) vs)).arr us[k]
      ι.vals = some (S.idxVal (vs[k]'(by omega))) := by
    intro k hk
    have hmem : (us[k], S.idxVal (vs[k]'(by omega))) ∈ findBind (S := S) (us.zip bnds) vs := by
      unfold findBind
      refine List.mem_map.2 ⟨((us[k], bnds[k]'(by omega)), vs[k]'(by omega)), ?_, rfl⟩
      have : ((us.zip bnds).zip vs)[k]'(by simp [hb, hv, hk]) =
          ((us[k], bnds[k]'(by omega)), vs[k]'(by omega)) := by simp
      rw [← this]
      exact List.getElem_mem _
    exact Mem.write_arr_of_mem m ι.vals _ (by rw [hfst]; exact hu) _ hmem
  have hix : (Exp.evalList ((m.write ι.vals (findBind (us.zip bnds) vs)).env ι)
      ((ι.map Prod.fst).map .idx)).map S.valIdx = ι.vals := by
    conv_rhs => rw [← IdxEnv.map_get ι hn]
    simp [Exp.evalList_eq_map, Exp.eval, Mem.env]
  have hread : ∀ u, Exp.eval ((m.write ι.vals (findBind (us.zip bnds) vs)).env ι)
      (.var u ((ι.map Prod.fst).map .idx)) =
      ((m.write ι.vals (findBind (us.zip bnds) vs)).arr u ι.vals).getD S.dfltVal := by
    intro u
    change ((m.write ι.vals (findBind (us.zip bnds) vs)).arr u
      ((Exp.evalList ((m.write ι.vals (findBind (us.zip bnds) vs)).env ι)
        ((ι.map Prod.fst).map .idx)).map S.valIdx)).getD S.dfltVal = _
    rw [hix]
  rw [Exp.evalList_eq_map, List.map_map]
  refine List.ext_getElem (by simp [hv]) fun i h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_reverse, Function.comp_apply]
  rw [hread, harr _ (by simp at h₁; omega)]
  simp [hv]

/-- **A branch condition of a site at index values `vs`**: it holds exactly when the arrays of the
site are defined at the reversed values and a proposition `P` holds, and `P` holds, where the
arrays hold an entry, exactly when the entry matches the patterns and the condition of the `get`
is true, at a well-typed memory where the patterns have the entry types and their equality tests
are defined. -/
theorem holds_site (TS : S.Typed) (hY : Y.Laws) {T : TyEnv S} {t : S.TblName}
    {B : RepIdx → Option ParamId}
    {ps : List (Pat S)} {c : Exp S} {cur : List RepIdx} {xs us : List Var} {br : FindBr S}
    {m : Mem S} {ι : IdxEnv} (hn : (ι.map Prod.fst).Nodup) (hmT : m.WellTyped T)
    (hpsT : Pat.HasTyList T ps (S.tblTy t)) (hd : Pat.DefdList (m.env ι) ps)
    (hbr : siteBr Y B (S.tblTy t) (ι.map Prod.fst) ps c cur xs us = some br)
    (hu : us.Nodup) (hUx : ∀ u ∈ us, u ∉ xs)
    (hUc : ∀ u ∈ us, c.occurs u = false ∧ ps.all (Pat.eqFree u) = true)
    (vs : List ℕ) (hv : vs.length = us.length) :
    ∃ P : Prop, (br.holds m ι vs = true ↔
      (∀ x ∈ xs, (m.arr x vs.reverse).isSome = true) ∧ P) ∧
      ∀ ent : List (Val S), ent.map Sigma.fst = S.tblTy t →
        xs.map (fun x => m.arr x vs.reverse) = ent.map some →
        (P ↔ Pat.matchList (m.env ι) ps ent = some [] ∧ c.eval (m.env ι) = S.boolVal true) := by
  obtain ⟨bnds, es, hl, hb, hes, rfl⟩ := siteBr_spec hbr
  have hbl : bnds.length = us.length := by
    rw [← (forall₂_of_mapM B _ _ hb).length_eq, List.length_reverse, hl]
  have hfst : (findBind (S := S) (us.zip bnds) vs).map Prod.fst = us := by
    rw [findBind_fst _ _ (by simp [hbl, hv]), List.map_fst_zip (by omega)]
  have hixv : (Exp.evalList ((m.write ι.vals (findBind (us.zip bnds) vs)).env ι)
      (us.reverse.map fun u => .var u ((ι.map Prod.fst).map .idx))).map S.valIdx =
      vs.reverse := by
    rw [evalList_ix m ι hn us bnds vs hu hbl hv, List.map_map]
    simp [Function.comp_def]
  have hxarr : ∀ x ∈ xs, (m.write ι.vals (findBind (us.zip bnds) vs)).arr x = m.arr x :=
    fun x hx => Mem.write_arr_eq_of_not_mem _ x _ m (by rw [hfst]; exact fun hu' => hUx x hu' hx)
  have hcong : ∀ e : Exp S, (∀ u ∈ us, e.occurs u = false) →
      e.eval ((m.write ι.vals (findBind (us.zip bnds) vs)).env ι) = e.eval (m.env ι) :=
    fun e he => Exp.eval_write_of_not_occurs m ι ι.vals _ e (by rw [hfst]; exact he)
  have hdef : ∀ x ∈ xs, ((m.write ι.vals (findBind (us.zip bnds) vs)).env ι).defd x
      (Exp.evalList ((m.write ι.vals (findBind (us.zip bnds) vs)).env ι)
        (us.reverse.map fun u => .var u ((ι.map Prod.fst).map .idx))) =
      (m.arr x vs.reverse).isSome := fun x hx => by
    change (Option.isSome (Mem.arr _ x (List.map S.valIdx (Exp.evalList _ _)))) = _
    rw [hixv, hxarr x hx]
  have hrd : ∀ x ∈ xs, ((m.write ι.vals (findBind (us.zip bnds) vs)).env ι).read x
      (Exp.evalList ((m.write ι.vals (findBind (us.zip bnds) vs)).env ι)
        (us.reverse.map fun u => .var u ((ι.map Prod.fst).map .idx))) =
      (m.arr x vs.reverse).getD S.dfltVal := fun x hx => by
    change (Option.getD (Mem.arr _ x (List.map S.valIdx (Exp.evalList _ _))) S.dfltVal) = _
    rw [hixv, hxarr x hx]
  refine ⟨(Y.conj (es ++ if c = Y.trueC then [] else [c])).eval
    ((m.write ι.vals (findBind (us.zip bnds) vs)).env ι) = S.boolVal true, ?_, ?_⟩
  · simp only [FindBr.holds, Bool.and_eq_true, decide_eq_true_eq, List.all_map,
      List.all_eq_true, Function.comp_apply]
    exact and_congr_left fun _ => forall₂_congr fun x hx => by rw [hdef x hx]
  · intro ent hent hx
    have hread : xs.map (fun x => ((m.write ι.vals (findBind (us.zip bnds) vs)).env ι).read x
        (Exp.evalList ((m.write ι.vals (findBind (us.zip bnds) vs)).env ι)
          (us.reverse.map fun u => .var u ((ι.map Prod.fst).map .idx)))) = ent := by
      refine (List.map_congr_left hrd).trans ?_
      have := congrArg (List.map fun o => o.getD S.dfltVal) hx
      simpa [List.map_map, Function.comp_def] using this
    have hN : ∀ m', Pat.eq m' ∈ ps → m'.eval ((m.write ι.vals (findBind (us.zip bnds) vs)).env ι) =
        m'.eval (m.env ι) := fun m' hm' => hcong m' fun u hu' => by
      have := List.all_eq_true.1 (hUc u hu').2 _ hm'
      simpa [Pat.eqFree] using this
    rw [TblSyms.conj_eval hY, List.forall_mem_append,
      tblTests_iff TS hY _ (m.env ι) (Mem.env_wellTyped hmT ι) _ _ xs ps es ent hes hent hread hN
        hpsT hd]
    refine and_congr_right fun _ => ?_
    by_cases hc : c = Y.trueC
    · simp [hc, hY.true_eval]
    · simp [hc, hcong c fun u hu' => (hUc u hu').1]

/-- **The `find` of a `get` has a candidate exactly when the table has a matching entry**, at a
well-typed memory of the invariant where the patterns have the entry types and their equality
tests are defined. -/
theorem exists_entry_iff_cand (ρ : ParamVal) (TS : S.Typed) (hY : Y.Laws) {T : TyEnv S}
    {t : S.TblName}
    {B : RepIdx → Option ParamId} {ins : List (InsSite S)} {ps : List (Pat S)} {c : Exp S}
    {us : List Var} {q : FindQ S} {m : Mem S} {ι : IdxEnv}
    (hq : getQ Y B (S.tblTy t) (ι.map Prod.fst) ps c ins us = some q)
    (hn : (ι.map Prod.fst).Nodup) (hmT : m.WellTyped T)
    (hpsT : Pat.HasTyList T ps (S.tblTy t)) (hd : Pat.DefdList (m.env ι) ps)
    (hinv : TblInv ρ B t ins m)
    (hlen : ∀ s ∈ ins, s.2.2.length = (S.tblTy t).length) (hne : S.tblTy t ≠ [])
    (hU : us.Nodup) (hUX : ∀ u ∈ us, u ∉ ins.flatMap fun s => s.2.2)
    (hUc : ∀ u ∈ us, c.occurs u = false ∧ ps.all (Pat.eqFree u) = true) :
    (∃ ent ∈ m.tbl t, Pat.matchList (m.env ι) ps ent = some [] ∧
        c.eval (m.env ι) = S.boolVal true) ↔
      ∃ jv ∈ q.cands ρ, ∃ br, q[jv.1]? = some br ∧ br.holds m ι jv.2 = true := by
  have hF := List.forall₂_iff_get.1 (getQ_forall₂ ins us q hq)
  have hF' : ∀ j (h₁ : j < ins.length) (h₂ : j < q.length), ∃ us', us'.Sublist us ∧
      siteBr Y B (S.tblTy t) (ι.map Prod.fst) ps c ins[j].1 ins[j].2.2 us' = some q[j] :=
    fun j h₁ h₂ => by simpa using hF.2 j h₁ h₂
  have hsite : ∀ s ∈ ins, ∀ us' : List Var, us'.Sublist us → us'.Nodup ∧
      (∀ u ∈ us', u ∉ s.2.2) ∧ ∀ u ∈ us', c.occurs u = false ∧ ps.all (Pat.eqFree u) = true :=
    fun s hs us' hsub => ⟨hsub.nodup hU,
      fun u hu hx => hUX u (hsub.subset hu) (List.mem_flatMap.2 ⟨s, hs, hx⟩),
      fun u hu => hUc u (hsub.subset hu)⟩
  constructor
  · rintro ⟨ent, hent, hmatch, hc⟩
    obtain ⟨hty, s, hs, w, hw, hsv⟩ := hinv.entry ent hent
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
    have hjq : j < q.length := hF.1 ▸ hj
    obtain ⟨us', hsub, hbr⟩ := hF' j hj hjq
    obtain ⟨hu', hux, huc⟩ := hsite _ hs us' hsub
    obtain ⟨bnds, es, hl, hb, -, hbr'⟩ := siteBr_spec hbr
    have hbF := forall₂_of_mapM B _ _ hb
    have hbl : bnds.length = us'.length := by rw [← hbF.length_eq, List.length_reverse, hl]
    have hwl : w.reverse.length = us'.length := by rw [List.length_reverse, ← hw.length_eq, hl]
    refine ⟨(j, w.reverse), ?_, q[j], List.getElem?_eq_getElem hjq, ?_⟩
    · refine FindQ.mem_cands (List.getElem?_eq_getElem hjq) ?_
      rw [hbr']
      refine mem_tuples_of_forall₂ ?_
      have hz : (us'.zip bnds).map (fun u => ρ u.2) = bnds.map ρ := by
        rw [show (fun u : Var × ParamId => ρ u.2) = ρ ∘ Prod.snd from rfl, ← List.map_map,
          List.map_snd_zip (by omega)]
      rw [hz, List.forall₂_map_right_iff]
      exact forall₂_comb (fun _ _ _ ⟨n', hn', hv⟩ hb' => by rw [hb'] at hn'; cases hn'; exact hv)
        (List.forall₂_reverse_iff.2 hw) hbF
    · obtain ⟨P, hP, hPent⟩ := holds_site TS hY hn hmT hpsT hd hbr hu' hux huc w.reverse hwl
      have hx : ins[j].2.2.map (fun x => m.arr x w.reverse.reverse) = ent.map some := by
        simpa [siteVals] using hsv
      rw [hP]
      refine ⟨fun x hx' => ?_, (hPent ent hty hx).2 ⟨hmatch, hc⟩⟩
      have : m.arr x w.reverse.reverse ∈ ent.map some := hx ▸ List.mem_map_of_mem hx'
      obtain ⟨v, -, hv⟩ := List.mem_map.1 this
      rw [← hv]
      rfl
  · rintro ⟨jv, hjv, br, hbr, hh⟩
    obtain ⟨j, vs⟩ := jv
    have hjq : j < q.length := (List.getElem?_eq_some_iff.1 hbr).1
    have hj : j < ins.length := hF.1 ▸ hjq
    have hqj : q[j] = br := (List.getElem?_eq_some_iff.1 hbr).2
    obtain ⟨us', hsub, hbr'⟩ := hF' j hj hjq
    rw [hqj] at hbr'
    obtain ⟨hu', hux, huc⟩ := hsite _ (List.getElem_mem hj) us' hsub
    have hvs := FindQ.mem_tuples_of_mem_cands ρ q hjv hbr
    obtain ⟨bnds, es, hl, hb, -, rfl⟩ := siteBr_spec hbr'
    have hbl : bnds.length = us'.length := by
      rw [← (forall₂_of_mapM B _ _ hb).length_eq, List.length_reverse, hl]
    have hvl : vs.length = us'.length := by
      rw [length_of_mem_tuples _ _ hvs]
      simp [hbl]
    obtain ⟨P, hP, hPent⟩ := holds_site TS hY hn hmT hpsT hd hbr' hu' hux huc vs hvl
    obtain ⟨hdefd, hPv⟩ := hP.1 hh
    obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil ins[j].2.2 (by
      intro h0
      have := hlen _ (List.getElem_mem hj)
      rw [h0] at this
      exact hne (List.length_eq_zero_iff.1 this.symm))
    obtain ⟨ent, hent, hsv⟩ := hinv.site _ (List.getElem_mem hj) vs.reverse x₀ hx₀ (hdefd x₀ hx₀)
    have hx : ins[j].2.2.map (fun x => m.arr x vs.reverse) = ent.map some := by
      simpa [siteVals] using hsv
    exact ⟨ent, hent, (hPent ent (hinv.entry ent hent).1 hx).1 hPv⟩

/-- The matching entries of a `get` with equality tests: one empty binding per entry that
matches and satisfies the condition. -/
theorem getMatches_eq_nil_of_mem {m : Mem S} {ι : IdxEnv} {t : S.TblName} {ps : List (Pat S)}
    {c : Exp S} (hps : ps.all Pat.isEq = true) {bs : List (Var × Val S)}
    (h : bs ∈ getMatches m ι t ps c) : bs = [] := by
  unfold getMatches at h
  obtain ⟨ent, -, hent⟩ := List.mem_filterMap.1 h
  split at hent
  · rename_i bs' hbs'
    split at hent
    · cases hent
      have := Pat.matchList_vars _ ps ent bs hbs'
      rw [Pat.varsList_of_isEq ps hps] at this
      exact List.map_eq_nil_iff.1 this
    · cases hent
  · cases hent

/-- A `get` with equality tests has a matching entry exactly when an entry matches the patterns
with no binding and the condition is true. -/
theorem getMatches_ne_nil_iff {m : Mem S} {ι : IdxEnv} {t : S.TblName} {ps : List (Pat S)}
    {c : Exp S} (hps : ps.all Pat.isEq = true) :
    getMatches m ι t ps c ≠ [] ↔ ∃ ent ∈ m.tbl t, Pat.matchList (m.env ι) ps ent = some [] ∧
      c.eval (m.env ι) = S.boolVal true := by
  constructor
  · intro h
    obtain ⟨bs, hbs⟩ := List.exists_mem_of_ne_nil _ h
    have h0 := getMatches_eq_nil_of_mem hps hbs
    subst h0
    unfold getMatches at hbs
    obtain ⟨ent, hent, he⟩ := List.mem_filterMap.1 hbs
    split at he
    · rename_i bs' hbs'
      split at he
      · rename_i hc
        cases he
        exact ⟨ent, hent, hbs', hc⟩
      · cases he
    · cases he
  · rintro ⟨ent, hent, hmatch, hc⟩ h
    have : ([] : List (Var × Val S)) ∈ getMatches m ι t ps c := by
      unfold getMatches
      refine List.mem_filterMap.2 ⟨ent, hent, ?_⟩
      simp only [hmatch, Mem.write]
      grind
    rw [h] at this
    cases this

/-- A `get` with a matching entry and equality tests returns the empty binding. -/
theorem getDist_of_ne_nil {m : Mem S} {ι : IdxEnv} {t : S.TblName} {ps : List (Pat S)}
    {c : Exp S} (hps : ps.all Pat.isEq = true) (h : getMatches m ι t ps c ≠ []) :
    getDist m ι t ps c = PMF.pure (some []) := by
  have hf : (Option.map fun k : Fin (getMatches m ι t ps c).length =>
      (getMatches m ι t ps c)[k]) =
      (fun b : Bool => if b then some [] else none) ∘ Option.isSome := by
    funext o
    cases o with
    | none => rfl
    | some k =>
      simp only [Option.map_some, Function.comp_apply, Option.isSome_some, ↓reduceIte,
        Fin.getElem_fin]
      rw [getMatches_eq_nil_of_mem hps (List.getElem_mem k.2)]
  unfold getDist
  rw [hf, ← PMF.map_comp, cvFind_map_isSome, PMF.pure_map]
  have : ∃ i : Fin (getMatches m ι t ps c).length, true = true :=
    ⟨⟨0, List.length_pos_iff.2 h⟩, rfl⟩
  grind

/-- A `get` without a matching entry returns `none`. -/
theorem getDist_of_nil {m : Mem S} {ι : IdxEnv} {t : S.TblName} {ps : List (Pat S)}
    {c : Exp S} (h : getMatches m ι t ps c = []) : getDist m ι t ps c = PMF.pure none := by
  unfold getDist
  rw [cvFind_of_none _ fun j => absurd j.2 (by simp [h]), PMF.pure_map]
  rfl

/-- A `find` without a candidate whose condition holds returns `none`. -/
theorem FindQ.dist_of_no_cand (ρ : ParamVal) {q : FindQ S} {m : Mem S} {ι : IdxEnv}
    (h : ¬∃ jv ∈ q.cands ρ, ∃ br, q[jv.1]? = some br ∧ br.holds m ι jv.2 = true) :
    q.dist ρ m ι = PMF.pure none := by
  unfold FindQ.dist
  rw [cvFind_of_none _ fun k => ?_, PMF.pure_map]
  · rfl
  · split
    · rename_i br hbr
      by_contra hk
      exact h ⟨_, List.getElem_mem _, br, hbr, by simpa using hk⟩
    · rfl

/-- A `find` with a candidate whose condition holds does not return `none`. -/
theorem FindQ.none_not_mem_support_of_cand (ρ : ParamVal) {q : FindQ S} {m : Mem S} {ι : IdxEnv}
    (h : ∃ jv ∈ q.cands ρ, ∃ br, q[jv.1]? = some br ∧ br.holds m ι jv.2 = true) :
    none ∉ (q.dist ρ m ι).support := by
  intro hn
  unfold FindQ.dist at hn
  rw [PMF.support_map] at hn
  obtain ⟨o, ho, he⟩ := hn
  rw [Option.map_eq_none_iff] at he
  subst he
  rw [PMF.mem_support_iff, cvFind_none_apply] at ho
  obtain ⟨jv, hjv, br, hbr, hh⟩ := h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hjv
  refine ho (ite_eq_left ⟨⟨k, hk⟩, ?_⟩)
  simp only [Fin.getElem_fin, hbr, hh]

end GetFind

/-! ## Chains, inserted `find`s and the emptied table -/

section Aux

/-- Two members of a list whose images share an element are equal, when the concatenation of the
images has no duplicate. -/
theorem eq_of_nodup_flatMap {α β : Type} {f : α → List β} :
    ∀ {l : List α}, (l.flatMap f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → ∀ {x : β},
      x ∈ f a → x ∈ f b → a = b
  | [], _, _, _, ha, _, _, _, _ => by cases ha
  | c :: l, h, a, b, ha, hb, x, hxa, hxb => by
    rw [List.flatMap_cons, List.nodup_append] at h
    rcases List.mem_cons.1 ha with rfl | ha <;> rcases List.mem_cons.1 hb with rfl | hb
    · rfl
    · exact absurd rfl (h.2.2 x hxa x (List.mem_flatMap.2 ⟨b, hb, hxb⟩))
    · grind
    · exact eq_of_nodup_flatMap h.2.1 ha hb hxa hxb

/-- `unchain` finds a chain. -/
theorem unchain_spec : ∀ (xs : List Var) (ms : List (Exp S)) (k k' : Body S Imp),
    unchain xs ms k = some k' → k = chain xs ms k' ∧ xs.length = ms.length
  | [], [], k, k', h => by
    simp only [unchain, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩
  | x :: xs, m :: ms, .assign y m' k, k', h => by
    simp only [unchain] at h
    split_ifs at h with hxy
    obtain ⟨rfl, rfl⟩ := hxy
    obtain ⟨rfl, hl⟩ := unchain_spec xs ms k k' h
    exact ⟨rfl, by simp [hl]⟩
  | [], _ :: _, _, _, h => by simp [unchain] at h
  | _ :: _, [], _, _, h => by simp [unchain] at h
  | _ :: _, _ :: _, .ret .., _, h | _ :: _, _ :: _, .yield, _, h
  | _ :: _, _ :: _, .abort _, _, h | _ :: _, _ :: _, .sample .., _, h
  | _ :: _, _ :: _, .letPat .., _, h | _ :: _, _ :: _, .setCell .., _, h
  | _ :: _, _ :: _, .ite .., _, h | _ :: _, _ :: _, .find .., _, h
  | _ :: _, _ :: _, .event .., _, h | _ :: _, _ :: _, .insert .., _, h
  | _ :: _, _ :: _, .get .., _, h | _ :: _, _ :: _, .call .., _, h
  | _ :: _, _ :: _, .hybrid .., _, h => by simp [unchain] at h

/-- The continuation of a well-typed chain is well typed. -/
theorem wellTyped_of_chain (T : TyEnv S) :
    ∀ (xs : List Var) (ms : List (Exp S)) (k : Body S Imp),
      (chain xs ms k).WellTyped T → k.WellTyped T
  | [], _, _, h => h
  | _ :: _, [], _, h => h
  | _ :: xs, _ :: ms, k, h => wellTyped_of_chain T xs ms k h.2

/-- The definitions of a chain. -/
theorem chain_defs : ∀ (xs : List Var) (ms : List (Exp S)) (k : Body S Imp),
    xs.length = ms.length → (chain xs ms k).defs = xs ++ k.defs
  | [], [], _, _ => rfl
  | x :: xs, m :: ms, k, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    change (Body.assign x m (chain xs ms k)).defs = _
    simp [Body.defs, chain_defs xs ms k h]

/-- A body is no larger than a chain ending with it. -/
theorem sizeOf_le_chain : ∀ (xs : List Var) (ms : List (Exp S)) (k : Body S Imp),
    sizeOf k ≤ sizeOf (chain xs ms k)
  | [], _, _ => le_rfl
  | _ :: _, [], _ => le_rfl
  | x :: xs, m :: ms, k => by
    change sizeOf k ≤ sizeOf (Body.assign x m (chain xs ms k))
    have := sizeOf_le_chain xs ms k
    simp only [Body.assign.sizeOf_spec]
    omega

/-- The node map of the result keeps a chain. -/
theorem chain_rw (t : S.TblName) : ∀ (xs : List Var) (ms : List (Exp S)) (k : Body S Imp),
    (chain xs ms k).rw (nodeB t) = chain xs ms (k.rw (nodeB t))
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, m :: ms, k => by
    change (Body.assign x m (chain xs ms k)).rw (nodeB t) =
      Body.assign x m (chain xs ms (k.rw (nodeB t)))
    rw [Body.rw, chain_rw t xs ms k]
    rfl

/-- `Body.tblOk` of a chain whose arrays it assigns gives `Body.tblOk` of its continuation. -/
theorem tblOk_chain {t : S.TblName} {Y : TblSyms S} {B : RepIdx → Option ParamId}
    {ins : List (InsSite S)} {X : List Var} {cur : List RepIdx} :
    ∀ (xs : List Var) (ms : List (Exp S)) (k : Body S Imp), xs.length = ms.length →
      (chain xs ms k).tblOk t Y B ins X cur xs = true → k.tblOk t Y B ins X cur [] = true
  | [], [], _, _, h => h
  | x :: xs, m :: ms, k, hl, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    change (Body.assign x m (chain xs ms k)).tblOk t Y B ins X cur (x :: xs) = true at h
    simp only [Body.tblOk, Bool.and_eq_true] at h
    exact tblOk_chain xs ms k hl h.2

/-- The branch conditions of the branches of `Branches.ofQuery`. -/
theorem Branches.query_ofQuery (k : Body S Imp) :
    ∀ q : FindQ S, (Branches.ofQuery k q).query = q
  | [] => rfl
  | br :: q => by simp [Branches.ofQuery, Branches.query, Branches.query_ofQuery k q]

/-- `Branches.rw` of `Branches.ofQuery`. -/
theorem Branches.rw_ofQuery (f : Body S Imp → Option (Body S Imp)) (k : Body S Imp) :
    ∀ q : FindQ S, Branches.rw f (Branches.ofQuery k q) = Branches.ofQuery (k.rw f) q
  | [] => rfl
  | br :: q => by simp [Branches.ofQuery, Branches.rw, Branches.rw_ofQuery f k q]

/-- The lowering of a branch of `Branches.ofQuery`. -/
theorem Branches.lowerAt_ofQuery (ρ : ParamVal) (ι : IdxEnv) (k : Body S Imp) :
    ∀ (q : FindQ S) (j : ℕ), j < q.length → Branches.lowerAt ρ ι (Branches.ofQuery k q) j =
      k.lower ρ ι
  | [], _, h => by simp at h
  | _ :: _, 0, _ => rfl
  | _ :: q, j + 1, h => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at h
    exact Branches.lowerAt_ofQuery ρ ι k q j h

/-- Emptying a table keeps the environments: the unfolding of `Mem.env` at `dropTbl`. -/
theorem dropTbl_env (t : S.TblName) (m : Mem S) (ι : IdxEnv) : (dropTbl t m).env ι = m.env ι :=
  rfl

/-- Emptying a table keeps the distributions of `find`. -/
theorem FindQ.dist_dropTbl (ρ : ParamVal) (t : S.TblName) (q : FindQ S) (m : Mem S)
    (ι : IdxEnv) : q.dist ρ (dropTbl t m) ι = q.dist ρ m ι := by
  simp only [FindQ.dist, FindBr.holds, ← dropTbl_write, dropTbl_env]

/-- Emptying a table keeps the distributions of `get` on other tables. -/
theorem getDist_dropTbl_of_ne {t t' : S.TblName} (h : t' ≠ t) (m : Mem S) (ι : IdxEnv)
    (ps : List (Pat S)) (c : Exp S) : getDist (dropTbl t m) ι t' ps c = getDist m ι t' ps c := by
  have h2 : (dropTbl t m).tbl t' = m.tbl t' := by simp [dropTbl, Function.update_of_ne h]
  have h3 : getMatches (dropTbl t m) ι t' ps c = getMatches m ι t' ps c := by
    simp only [getMatches, h2, ← dropTbl_write, dropTbl_env]
  have key : ∀ m' : Mem S, getDist m' ι t' ps c =
      (fun l : List (List (Var × Val S)) =>
        (cvFind fun _ : Fin l.length => true).map (Option.map fun k => l[k]))
        (getMatches m' ι t' ps c) := fun _ => rfl
  rw [key, key, h3]

/-- The invariant depends on the arrays and the table only. -/
theorem TblInv.of_eq {ρ : ParamVal} {B : RepIdx → Option ParamId} {t : S.TblName}
    {ins : List (InsSite S)} {m m' : Mem S} (h : TblInv ρ B t ins m) (ha : m'.arr = m.arr)
    (ht : m'.tbl t = m.tbl t) : TblInv ρ B t ins m' := by
  have hv : ∀ xs w, siteVals m' xs w = siteVals m xs w := fun _ _ => by simp [siteVals, ha]
  refine ⟨fun e he => ?_, fun s hs w x hx hd => ?_⟩
  · rw [ht] at he
    obtain ⟨hty, s, hs, w, hw, hsv⟩ := h.entry e he
    exact ⟨hty, s, hs, w, hw, by rw [hv]; exact hsv⟩
  · rw [ha] at hd
    obtain ⟨e, he, hsv⟩ := h.site s hs w x hx hd
    exact ⟨e, by rw [ht]; exact he, by rw [hv]; exact hsv⟩

/-- Writes of variables outside the arrays of the sites keep the invariant. -/
theorem TblInv.write {ρ : ParamVal} {B : RepIdx → Option ParamId} {t : S.TblName}
    {ins : List (InsSite S)} {m : Mem S} (h : TblInv ρ B t ins m)
    (ĩ : List ℕ) (bs : List (Var × Val S))
    (hbs : ∀ b ∈ bs, b.1 ∉ ins.flatMap fun s => s.2.2) : TblInv ρ B t ins (m.write ĩ bs) := by
  have harr : ∀ s ∈ ins, ∀ x ∈ s.2.2, (m.write ĩ bs).arr x = m.arr x := fun s hs x hx => by
    funext w
    refine Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl fun hm => ?_)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
    exact hbs b hb (List.mem_flatMap.2 ⟨s, hs, hx⟩)
  have hv : ∀ s ∈ ins, ∀ w, siteVals (m.write ĩ bs) s.2.2 w = siteVals m s.2.2 w :=
    fun s hs w => List.map_congr_left fun x hx => by rw [harr s hs x hx]
  have htbl : (m.write ĩ bs).tbl = m.tbl := by
    clear h harr hv hbs
    induction bs generalizing m <;> simp_all [Mem.write]
  refine ⟨fun e he => ?_, fun s hs w x hx hd => ?_⟩
  · rw [htbl] at he
    obtain ⟨hty, s, hs, w, hw, hsv⟩ := h.entry e he
    exact ⟨hty, s, hs, w, hw, by rw [hv s hs]; exact hsv⟩
  · rw [harr s hs x hx] at hd
    obtain ⟨e, he, hsv⟩ := h.site s hs w x hx hd
    exact ⟨e, by rw [htbl]; exact he, by rw [hv s hs]; exact hsv⟩

end Aux

section SimAux

variable {ρ : ParamVal} {FL FR : Mem S → Mem S} {α : Type}

/-- Simulation at an insertion of the left program only. -/
theorem sim_insertL {t : S.TblName} {vs : List (Val S)}
    {kL : Unit → Prog S (ImpSig.empty S) α} {pR : Prog S (ImpSig.empty S) α} {sL sR : HSt S}
    (h : Sim ρ FL FR (kL ()) pR
      ({ sL.1 with tbl := Function.update sL.1.tbl t (sL.1.tbl t ++ [vs]) }, sL.2) sR) :
    Sim ρ FL FR (.liftBind (CvOp.insert t vs) kL) pR sL sR := h

/-- Simulation at a `get` of the left program only with a certain result. -/
theorem sim_getL_pure {t : S.TblName} {ps : List (Pat S)} {c : Exp S} {ι : IdxEnv}
    {r : Option (List (Var × Val S))}
    {kL : Option (List (Var × Val S)) → Prog S (ImpSig.empty S) α}
    {pR : Prog S (ImpSig.empty S) α} {sL sR : HSt S} (hg : getDist sL.1 ι t ps c = PMF.pure r)
    (h : Sim ρ FL FR (kL r) pR sL sR) :
    Sim ρ FL FR (.liftBind (CvOp.get t ps c ι) kL) pR sL sR := by
  have h1 : runL ρ (.liftBind (CvOp.get t ps c ι) kL : Prog S (ImpSig.empty S) α) sL =
      (getDist sL.1 ι t ps c).bind fun r => runL ρ (kL r) sL := rfl
  unfold Sim at h ⊢
  rw [h1, hg, PMF.pure_bind]
  exact h

/-- Simulation at a `find` of the right program only with a certain result. -/
theorem sim_findR_pure {q : FindQ S} {ι : IdxEnv} {r : Option (ℕ × List ℕ)}
    {kR : Option (ℕ × List ℕ) → Prog S (ImpSig.empty S) α}
    {pL : Prog S (ImpSig.empty S) α} {sL sR : HSt S} (hq : q.dist ρ sR.1 ι = PMF.pure r)
    (h : Sim ρ FL FR pL (kR r) sL sR) :
    Sim ρ FL FR pL (.liftBind (CvOp.find q ι) kR) sL sR := by
  have h1 : runL ρ (.liftBind (CvOp.find q ι) kR : Prog S (ImpSig.empty S) α) sR =
      (q.dist ρ sR.1 ι).bind fun r => runL ρ (kR r) sR := rfl
  unfold Sim at h ⊢
  rw [h1, hq, PMF.pure_bind]
  exact h

end SimAux

/-! ## Runs of chains -/

section Chain

variable {ρ : ParamVal} (ι : IdxEnv)

/-- The terms of a chain whose arrays they do not read keep their values along the chain. -/
theorem occursList_tail {x : Var} {m : Exp S} {ms : List (Exp S)}
    (h : Exp.occursList x (m :: ms) = false) : Exp.occursList x ms = false := by
  simp only [Exp.occursList, Bool.or_eq_false_iff] at h
  exact h.2

/-- **Simulation of a chain** on both sides, from the simulation after its writes. -/
theorem sim_chain (t : S.TblName) {K₁ K₂ : Body S (ImpSig.empty S)} :
    ∀ (xs : List Var) (ms : List (Exp S)) (sL : HSt S), (∀ x ∈ xs, Exp.occursList x ms = false) →
      Sim ρ (dropTbl t) id (K₁.lower ρ ι) (K₂.lower ρ ι)
        (sL.1.write ι.vals (xs.zip (Exp.evalList (sL.1.env ι) ms)), sL.2)
        (dropTbl t (sL.1.write ι.vals (xs.zip (Exp.evalList (sL.1.env ι) ms))), sL.2) →
      Sim ρ (dropTbl t) id ((chain xs ms K₁).lower ρ ι) ((chain xs ms K₂).lower ρ ι) sL
        (dropTbl t sL.1, sL.2)
  | [], _, _, _, h => h
  | _ :: _, [], _, _, h => h
  | x :: xs, m :: ms, sL, hx, h => by
    change Sim ρ _ _ ((Body.assign x m (chain xs ms K₁)).lower ρ ι)
      ((Body.assign x m (chain xs ms K₂)).lower ρ ι) _ _
    refine sim_read rfl (sim_write ?_)
    rw [← dropTbl_write]
    have he : Exp.evalList ((sL.1.write ι.vals
        [(x, (Exp.evalList (sL.1.env ι) [m]).headD S.dfltVal)]).env ι) ms =
        Exp.evalList (sL.1.env ι) ms :=
      Exp.evalList_write_other _ _ _ _ _ ms (occursList_tail (hx x List.mem_cons_self))
    refine sim_chain t xs ms _ (fun x' hx' => occursList_tail (hx x' (List.mem_cons_of_mem _ hx')))
      ?_
    simp only [he]
    exact h

/-- Safety of a chain from safety after its writes. -/
theorem safe_chain {Q : Out S → HSt S → Prop} {K : Body S (ImpSig.empty S)} :
    ∀ (xs : List Var) (ms : List (Exp S)) (sL : HSt S), (∀ x ∈ xs, Exp.occursList x ms = false) →
      Prog.Safe (memH ρ) (fun _ _ => True) Q (K.lower ρ ι)
        (sL.1.write ι.vals (xs.zip (Exp.evalList (sL.1.env ι) ms)), sL.2) →
      Prog.Safe (memH ρ) (fun _ _ => True) Q ((chain xs ms K).lower ρ ι) sL
  | [], _, _, _, h => h
  | _ :: _, [], _, _, h => h
  | x :: xs, m :: ms, sL, hx, h => by
    change Prog.Safe _ _ _ ((Body.assign x m (chain xs ms K)).lower ρ ι) _
    refine ⟨trivial, fun r hr => ?_⟩
    obtain rfl := memH_read_eq ρ hr
    refine ⟨trivial, fun r' hr' => ?_⟩
    rw [memH_write_eq ρ hr']
    have he : Exp.evalList ((sL.1.write ι.vals
        [(x, (Exp.evalList (sL.1.env ι) [m]).headD S.dfltVal)]).env ι) ms =
        Exp.evalList (sL.1.env ι) ms :=
      Exp.evalList_write_other _ _ _ _ _ ms (occursList_tail (hx x List.mem_cons_self))
    refine safe_chain xs ms _ (fun x' hx' => occursList_tail (hx x' (List.mem_cons_of_mem _ hx')))
      ?_
    simp only [he]
    exact h

/-- Safety after a chain from safety of the chain. -/
theorem safe_chain_inv {P : CvOp S (ImpSig.empty S) → HSt S → Prop} {Q : Out S → HSt S → Prop}
    {K : Body S (ImpSig.empty S)} :
    ∀ (xs : List Var) (ms : List (Exp S)) (sL : HSt S), (∀ x ∈ xs, Exp.occursList x ms = false) →
      Prog.Safe (memH ρ) P Q ((chain xs ms K).lower ρ ι) sL →
      Prog.Safe (memH ρ) P Q (K.lower ρ ι)
        (sL.1.write ι.vals (xs.zip (Exp.evalList (sL.1.env ι) ms)), sL.2)
  | [], _, _, _, h => h
  | _ :: _, [], _, _, h => h
  | x :: xs, m :: ms, sL, hx, h => by
    change Prog.Safe _ _ _ ((Body.assign x m (chain xs ms K)).lower ρ ι) _ at h
    have h' := (h.2 _ (.ret _)).2 _ (.ret _)
    have he : Exp.evalList ((sL.1.write ι.vals
        [(x, (Exp.evalList (sL.1.env ι) [m]).headD S.dfltVal)]).env ι) ms =
        Exp.evalList (sL.1.env ι) ms :=
      Exp.evalList_write_other _ _ _ _ _ ms (occursList_tail (hx x List.mem_cons_self))
    have := safe_chain_inv xs ms _
      (fun x' hx' => occursList_tail (hx x' (List.mem_cons_of_mem _ hx'))) h'
    simp only [he] at this
    exact this

end Chain

/-! ## The simulation of the bodies of the intermediate game -/

/-- The arrays of the insert sites. -/
abbrev insX (ins : List (InsSite S)) : List Var := ins.flatMap fun s => s.2.2

/-- Emptying a table forgets an insertion into it. -/
theorem dropTbl_insert_self (t : S.TblName) (m : Mem S) (vs : List (Val S)) :
    dropTbl t ({ m with tbl := Function.update m.tbl t (m.tbl t ++ [vs]) } : Mem S) =
      dropTbl t m := by
  simp [dropTbl]

/-- Emptying a table commutes with an insertion into another table. -/
theorem dropTbl_insert_of_ne {t t' : S.TblName} (h : t' ≠ t) (m : Mem S) (vs : List (Val S)) :
    dropTbl t ({ m with tbl := Function.update m.tbl t' (m.tbl t' ++ [vs]) } : Mem S) =
      ({ dropTbl t m with
        tbl := Function.update (dropTbl t m).tbl t' ((dropTbl t m).tbl t' ++ [vs]) } : Mem S) := by
  simp only [dropTbl, Mem.mk.injEq, true_and, Function.update_of_ne h]
  exact Function.update_comm h _ _ _

/-- **The invariant after an insertion and its chain**: the entry inserted at a site whose arrays
are undefined at the index values `w` within its bounds, written at `w`. -/
theorem TblInv.insert_chain {ρ : ParamVal} {B : RepIdx → Option ParamId} {t : S.TblName}
    {ins : List (InsSite S)} {m : Mem S} (hinv : TblInv ρ B t ins m) {s : InsSite S}
    (hs : s ∈ ins) (hX : (insX ins).Nodup) {w : List ℕ} (hw : InRange ρ B s.1 w)
    (vs : List (Val S)) (hty : vs.map Sigma.fst = S.tblTy t) (hlen : s.2.2.length = vs.length)
    (hfr : ∀ x ∈ s.2.2, m.arr x w = none) :
    TblInv ρ B t ins
      (({ m with tbl := Function.update m.tbl t (m.tbl t ++ [vs]) } : Mem S).write w
        (s.2.2.zip vs)) := by
  have hzip : (s.2.2.zip vs).map Prod.fst = s.2.2 := List.map_fst_zip (by omega)
  have hnd : s.2.2.Nodup := (List.nodup_flatMap.1 hX).1 s hs
  have hA : ∀ x w', (x ∉ s.2.2 ∨ w' ≠ w) →
      (({ m with tbl := Function.update m.tbl t (m.tbl t ++ [vs]) } : Mem S).write w
        (s.2.2.zip vs)).arr x w' = m.arr x w' := fun x w' h => by
    rw [Mem.write_arr_of_not_mem _ _ _ _ _ (by rw [hzip]; exact h.imp id id)]
  have hB : siteVals (({ m with tbl := Function.update m.tbl t (m.tbl t ++ [vs]) } : Mem S).write
      w (s.2.2.zip vs)) s.2.2 w = vs.map some := by
    unfold siteVals
    refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
    simp only [List.getElem_map]
    have hm : (s.2.2[i]'(by simpa using h₁), vs[i]'(by simpa using h₂)) ∈ s.2.2.zip vs := by
      have : (s.2.2.zip vs)[i]'(by simp [hlen]; simpa using h₂) =
          (s.2.2[i]'(by simpa using h₁), vs[i]'(by simpa using h₂)) := by simp
      rw [← this]
      exact List.getElem_mem _
    exact Mem.write_arr_of_mem _ w _ (by rw [hzip]; exact hnd) _ hm
  have htbl : (({ m with tbl := Function.update m.tbl t (m.tbl t ++ [vs]) } : Mem S).write w
      (s.2.2.zip vs)).tbl t = m.tbl t ++ [vs] := by
    rw [Mem.write_tbl]
    simp
  have hold : ∀ s' ∈ ins, ∀ w', (∀ x ∈ s'.2.2, (m.arr x w').isSome = true) →
      siteVals (({ m with tbl := Function.update m.tbl t (m.tbl t ++ [vs]) } : Mem S).write w
        (s.2.2.zip vs)) s'.2.2 w' = siteVals m s'.2.2 w' := fun s' _ w' hd =>
    List.map_congr_left fun x hx => hA x w' (by
      by_cases hxs : x ∈ s.2.2
      · refine Or.inr fun hww => ?_
        subst hww
        have := hd x hx
        rw [hfr x hxs] at this
        cases this
      · exact Or.inl hxs)
  refine ⟨fun e he => ?_, fun s' hs' w' x hx hd => ?_⟩
  · rw [htbl, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · obtain ⟨hty', s', hs', w', hw', hsv⟩ := hinv.entry e he
      refine ⟨hty', s', hs', w', hw', ?_⟩
      rw [hold s' hs' w' fun x hx => ?_, hsv]
      have : m.arr x w' ∈ e.map some := by
        rw [← hsv]
        exact List.mem_map_of_mem hx
      obtain ⟨v, -, hv⟩ := List.mem_map.1 this
      rw [← hv]
      rfl
    · exact ⟨hty, s, hs, w, hw, hB⟩
  · by_cases hss : s' = s ∧ w' = w
    · obtain ⟨rfl, rfl⟩ := hss
      exact ⟨vs, by rw [htbl]; simp, hB⟩
    · have hsame : ∀ y ∈ s'.2.2, (({ m with tbl := Function.update m.tbl t (m.tbl t ++ [vs]) } :
          Mem S).write w (s.2.2.zip vs)).arr y w' = m.arr y w' := fun y hy => hA y w' (by
        by_cases hww : w' = w
        · refine Or.inl fun hys => hss ⟨eq_of_nodup_flatMap hX hs' hs hy hys, hww⟩
        · exact Or.inr hww)
      rw [hsame x hx] at hd
      obtain ⟨e, he, hsv⟩ := hinv.site s' hs' w' x hx hd
      refine ⟨e, by rw [htbl]; exact List.mem_append_left _ he, ?_⟩
      rw [← hsv]
      exact List.map_congr_left fun y hy => hsame y hy

/-- Writes of variables outside `X` keep arrays of `X` undefined. -/
theorem fresh_write {X D : List Var} {m : Mem S} {w w' : List ℕ} {bs : List (Var × Val S)}
    (h : ∀ x ∈ X, x ∈ D → m.arr x w = none) (hbs : ∀ b ∈ bs, b.1 ∉ X) :
    ∀ x ∈ X, x ∈ D → (m.write w' bs).arr x w = none := fun x hx hD => by
  rw [Mem.write_arr_eq_of_not_mem w' x bs m fun hm => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
    exact hbs b hb hx]
  exact h x hx hD

section BodySim

variable (ρ : ParamVal) (t : S.TblName) (Y : TblSyms S) (T : TyEnv S)
  (B : RepIdx → Option ParamId) (ins : List (InsSite S)) (ι : IdxEnv)

/-- **The simulation statement of a body**: for a well-typed body, from a memory of the invariant
where the arrays of the sites the body defines are undefined at the indices of the call, and every
effect of the run reads defined arrays, has defined equality tests at a `get` and runs at a
well-typed memory, the body and its image under `nodeB` are simulated with the table emptied, and
every outcome of the body satisfies the invariant. -/
def TblB (b : Body S (ImpSig.empty S)) : Prop :=
  b.WellTyped T → b.tblOk t Y B ins (insX ins) (ι.map Prod.fst) [] = true →
  ∀ (sL : HSt S) (post : Out S → HSt S → Prop), TblInv ρ B t ins sL.1 →
    (∀ x ∈ insX ins, x ∈ b.defs → sL.1.arr x ι.vals = none) →
    Prog.Safe (memH ρ) (fun op s => (op.ReadsDefd s ∧ op.GetDefd s) ∧ s.1.WellTyped T) post
      (b.lower ρ ι) sL →
    Sim ρ (dropTbl t) id (b.lower ρ ι) ((b.rw (nodeB t)).lower ρ ι) sL (dropTbl t sL.1, sL.2) ∧
    Prog.Safe (memH ρ) (fun _ _ => True) (fun _ s => TblInv ρ B t ins s.1) (b.lower ρ ι) sL

/-- `TblB` for every branch of a `find`. -/
def TblBr (bs : Branches S (ImpSig.empty S)) : Prop :=
  bs.WellTyped T → Branches.tblOk t Y B ins (insX ins) (ι.map Prod.fst) bs = true →
  ∀ (j : ℕ) (sL : HSt S) (post : Out S → HSt S → Prop), TblInv ρ B t ins sL.1 →
    (∀ x ∈ insX ins, x ∈ Branches.defs bs → sL.1.arr x ι.vals = none) →
    Prog.Safe (memH ρ) (fun op s => (op.ReadsDefd s ∧ op.GetDefd s) ∧ s.1.WellTyped T) post
      (Branches.lowerAt ρ ι bs j) sL →
    Sim ρ (dropTbl t) id (Branches.lowerAt ρ ι bs j)
      (Branches.lowerAt ρ ι (Branches.rw (nodeB t) bs) j) sL (dropTbl t sL.1, sL.2) ∧
    Prog.Safe (memH ρ) (fun _ _ => True) (fun _ s => TblInv ρ B t ins s.1)
      (Branches.lowerAt ρ ι bs j) sL

variable {ρ t Y T B ins ι}

/-- `TblB` at `return`. -/
theorem tblB_ret (ms : List (Exp S)) (n : Site) : TblB ρ t Y T B ins ι (.ret ms n) := by
  intro _ _ sL post hinv _ _
  refine ⟨sim_read rfl (sim_pure _ rfl rfl), trivial, fun r hr => ?_⟩
  obtain rfl := memH_read_eq ρ hr
  exact hinv

/-- `TblB` at `yield`. -/
theorem tblB_yield : TblB ρ t Y T B ins ι .yield := by
  intro _ _ sL post hinv _ _
  exact ⟨sim_pure _ rfl rfl, hinv⟩

/-- `TblB` at `abort`. -/
theorem tblB_abort (e : S.EvName) : TblB ρ t Y T B ins ι (.abort e) := by
  intro _ _ sL post hinv _ _
  refine ⟨sim_event (sim_pure _ rfl rfl), trivial, fun r hr => ?_⟩
  obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
  exact hinv

/-- `TblB` at a draw. -/
theorem tblB_sample (x : Var) (ty : S.Ty) (k : Body S (ImpSig.empty S))
    (ih : TblB ρ t Y T B ins ι k) : TblB ρ t Y T B ins ι (.sample x ty k) := by
  intro hT hok sL post hinv hfr hS
  simp only [Body.tblOk, Bool.and_eq_true] at hok
  have hx : x ∉ insX ins := by simpa using hok.1
  have hbs : ∀ v : S.Car ty, ∀ b ∈ [(x, (⟨ty, v⟩ : Val S))], b.1 ∉ insX ins := by simpa using hx
  have hfr' : ∀ v : S.Car ty, ∀ y ∈ insX ins, y ∈ k.defs →
      (sL.1.write ι.vals [(x, ⟨ty, v⟩)]).arr y ι.vals = none := fun v =>
    fresh_write (fun y hy hk => hfr y hy (by simp [Body.defs, hk])) (hbs v)
  refine ⟨?_, trivial, fun r hr => ⟨trivial, fun r' hr' => ?_⟩⟩
  · simp only [Body.rw, tryNode, nodeB, Option.getD_none, Body.lower]
    refine sim_sample fun v hv => sim_write ?_
    rw [← dropTbl_write]
    exact (ih hT.2 hok.2 _ post (hinv.write _ _ (hbs v)) (hfr' v)
      ((hS.2 _ (.rand _ _ v _ hv (.ret _))).2 _ (.ret _))).1
  · have hS' := (hS.2 r hr).2 r' hr'
    rw [memH_write_eq ρ hr', memH_sample_eq ρ hr] at hS' ⊢
    exact (ih hT.2 hok.2 _ post (hinv.write _ _ (hbs _)) (hfr' _) hS').2

/-- `TblB` at an assignment outside a chain. -/
theorem tblB_assign (x : Var) (m : Exp S) (k : Body S (ImpSig.empty S))
    (ih : TblB ρ t Y T B ins ι k) : TblB ρ t Y T B ins ι (.assign x m k) := by
  intro hT hok sL post hinv hfr hS
  simp only [Body.tblOk, Bool.and_eq_true, List.head?_nil, List.tail_nil] at hok
  have hx : x ∉ insX ins := by simpa using hok.1
  have hbs : ∀ v : Val S, ∀ b ∈ [(x, v)], b.1 ∉ insX ins := fun _ b hb => by
    rw [List.mem_singleton] at hb
    subst hb
    exact hx
  have hfr' : ∀ v : Val S, ∀ y ∈ insX ins, y ∈ k.defs →
      (sL.1.write ι.vals [(x, v)]).arr y ι.vals = none := fun v =>
    fresh_write (fun y hy hk => hfr y hy (by simp [Body.defs, hk])) (hbs v)
  refine ⟨?_, trivial, fun r hr => ?_⟩
  · simp only [Body.rw, tryNode, nodeB, Option.getD_none, Body.lower]
    refine sim_read rfl (sim_write ?_)
    rw [← dropTbl_write]
    exact (ih hT.2 hok.2 _ post (hinv.write _ _ (hbs _)) (hfr' _)
      ((hS.2 _ (.ret _)).2 _ (.ret _))).1
  · obtain rfl := memH_read_eq ρ hr
    refine ⟨trivial, fun r' hr' => ?_⟩
    have hS' := (hS.2 _ (.ret _)).2 r' hr'
    rw [memH_write_eq ρ hr'] at hS' ⊢
    exact (ih hT.2 hok.2 _ post (hinv.write _ _ (hbs _)) (hfr' _) hS').2

/-- `TblB` at a write of a cell. -/
theorem tblB_setCell (c : CellId) (m : Exp S) (k : Body S (ImpSig.empty S))
    (ih : TblB ρ t Y T B ins ι k) : TblB ρ t Y T B ins ι (.setCell c m k) := by
  intro hT hok sL post hinv hfr hS
  simp only [Body.tblOk] at hok
  have hinv' : ∀ v : Val S, TblInv ρ B t ins { sL.1 with cell := Function.update sL.1.cell c v } :=
    fun _ => hinv.of_eq rfl rfl
  set v := (Exp.evalList (sL.1.env ι) [m]).headD S.dfltVal with hv
  have h := ih hT.2 hok (({ sL.1 with cell := Function.update sL.1.cell c v } : Mem S), sL.2) post
    (hinv' _) hfr
    ((hS.2 _ (.ret _)).2 _ (.ret _))
  refine ⟨?_, trivial, fun r hr => ?_⟩
  · simp only [Body.rw, tryNode, nodeB, Option.getD_none, Body.lower]
    exact sim_read rfl (sim_setCell h.1)
  · obtain rfl := memH_read_eq ρ hr
    refine ⟨trivial, fun r' hr' => ?_⟩
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
    exact h.2

/-- `TblB` at an event. -/
theorem tblB_event (e : S.EvName) (ms : List (Exp S)) (k : Body S (ImpSig.empty S))
    (ih : TblB ρ t Y T B ins ι k) : TblB ρ t Y T B ins ι (.event e ms k) := by
  intro hT hok sL post hinv hfr hS
  simp only [Body.tblOk] at hok
  have h := ih hT.2 hok (sL.1, sL.2 ++ [(e, Exp.evalList (sL.1.env ι) ms)]) post hinv hfr
    ((hS.2 _ (.ret _)).2 _ (.ret _))
  refine ⟨?_, trivial, fun r hr => ?_⟩
  · simp only [Body.rw, tryNode, nodeB, Option.getD_none, Body.lower]
    exact sim_read rfl (sim_event h.1)
  · obtain rfl := memH_read_eq ρ hr
    refine ⟨trivial, fun r' hr' => ?_⟩
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
    exact h.2

/-- `TblB` at a call of an import: there is none. -/
theorem tblB_call (xs : List Var) (q : (ImpSig.empty S).Op) (ms : List (Exp S))
    (k : Body S (ImpSig.empty S)) : TblB ρ t Y T B ins ι (.call xs q ms k) :=
  (q : Empty).elim

/-- `TblB` at a test. -/
theorem tblB_ite (c : Exp S) (k₁ k₂ : Body S (ImpSig.empty S)) (ih₁ : TblB ρ t Y T B ins ι k₁)
    (ih₂ : TblB ρ t Y T B ins ι k₂) : TblB ρ t Y T B ins ι (.ite c k₁ k₂) := by
  intro hT hok sL post hinv hfr hS
  simp only [Body.tblOk, Bool.and_eq_true] at hok
  have hfr₁ : ∀ x ∈ insX ins, x ∈ k₁.defs → sL.1.arr x ι.vals = none :=
    fun x hx hk => hfr x hx (by simp [Body.defs, hk])
  have hfr₂ : ∀ x ∈ insX ins, x ∈ k₂.defs → sL.1.arr x ι.vals = none :=
    fun x hx hk => hfr x hx (by simp [Body.defs, hk])
  have hS' := hS.2 _ (.ret _)
  dsimp only at hS'
  refine ⟨?_, trivial, fun r hr => ?_⟩
  · simp only [Body.rw, tryNode, nodeB, Option.getD_none, Body.lower]
    refine sim_read rfl ?_
    by_cases hc : (Exp.evalList (sL.1.env ι) [c]).headD S.dfltVal = S.boolVal true
    · rw [ite_eq_left hc] at hS'
      rw [ite_eq_left hc, ite_eq_left hc]
      exact (ih₁ hT.2.1 hok.1 _ post hinv hfr₁ hS').1
    · rw [ite_eq_right hc] at hS'
      rw [ite_eq_right hc, ite_eq_right hc]
      exact (ih₂ hT.2.2 hok.2 _ post hinv hfr₂ hS').1
  · obtain rfl := memH_read_eq ρ hr
    dsimp only
    split_ifs with hc
    · rw [ite_eq_left hc] at hS'
      exact (ih₁ hT.2.1 hok.1 _ post hinv hfr₁ hS').2
    · rw [ite_eq_right hc] at hS'
      exact (ih₂ hT.2.2 hok.2 _ post hinv hfr₂ hS').2

/-- `TblB` at a hybrid. -/
theorem tblB_hybrid (i : RepIdx) (n : ParamId) (b₁ b₀ : Body S (ImpSig.empty S))
    (ih₁ : TblB ρ t Y T B ins ι b₁) (ih₀ : TblB ρ t Y T B ins ι b₀) :
    TblB ρ t Y T B ins ι (.hybrid i n b₁ b₀) := by
  intro hT hok sL post hinv hfr hS
  simp only [Body.tblOk, Bool.and_eq_true] at hok
  have hfr₁ : ∀ x ∈ insX ins, x ∈ b₁.defs → sL.1.arr x ι.vals = none :=
    fun x hx hk => hfr x hx (by simp [Body.defs, hk])
  have hfr₀ : ∀ x ∈ insX ins, x ∈ b₀.defs → sL.1.arr x ι.vals = none :=
    fun x hx hk => hfr x hx (by simp [Body.defs, hk])
  simp only [Body.rw, tryNode, nodeB, Option.getD_none, Body.lower] at hS ⊢
  by_cases hc : ι.get i < ρ n
  · rw [ite_eq_left hc] at hS
    rw [ite_eq_left hc, ite_eq_left hc]
    exact ih₁ hT.1 hok.1 _ post hinv hfr₁ hS
  · rw [ite_eq_right hc] at hS
    rw [ite_eq_right hc, ite_eq_right hc]
    exact ih₀ hT.2 hok.2 _ post hinv hfr₀ hS

/-- `TblB` at a pattern match. -/
theorem tblB_letPat (p : Pat S) (m : Exp S) (k₁ k₂ : Body S (ImpSig.empty S))
    (ih₁ : TblB ρ t Y T B ins ι k₁) (ih₂ : TblB ρ t Y T B ins ι k₂) :
    TblB ρ t Y T B ins ι (.letPat p m k₁ k₂) := by
  intro hT hok sL post hinv hfr hS
  simp only [Body.tblOk, Bool.and_eq_true] at hok
  have hp : ∀ x ∈ p.vars, x ∉ insX ins := by simpa using hok.1.1
  have hbs : ∀ v bs, Pat.matchIn (sL.1.env ι) p v = some bs → ∀ b ∈ bs, b.1 ∉ insX ins :=
    fun v bs h b hb => hp _ (by
      rw [← Pat.matchIn_vars _ p v bs h]
      exact List.mem_map_of_mem hb)
  have hfr₁ : ∀ (w : List ℕ) (bs : List (Var × Val S)), (∀ b ∈ bs, b.1 ∉ insX ins) →
      ∀ x ∈ insX ins, x ∈ k₁.defs → (sL.1.write w bs).arr x ι.vals = none := fun w bs hb =>
    fresh_write (fun x hx hk => hfr x hx (by simp [Body.defs, hk])) hb
  have hfr₂ : ∀ x ∈ insX ins, x ∈ k₂.defs → sL.1.arr x ι.vals = none :=
    fun x hx hk => hfr x hx (by simp [Body.defs, hk])
  have hS' := (hS.2 _ (.ret _)).2 _ (.ret _)
  refine ⟨?_, trivial, fun r hr => ?_⟩
  · simp only [Body.rw, tryNode, nodeB, Option.getD_none, Body.lower]
    refine sim_read rfl (sim_matchPat rfl ?_)
    rcases hm : Pat.matchIn (sL.1.env ι) p ((Exp.evalList (sL.1.env ι) [m]).headD S.dfltVal)
      with _ | bs
    · rw [hm] at hS'
      exact (ih₂ hT.2.2 hok.2 _ post hinv hfr₂ hS').1
    · rw [hm] at hS'
      refine sim_write ?_
      rw [← dropTbl_write]
      exact (ih₁ hT.2.1 hok.1.2 _ post (hinv.write _ _ (hbs _ _ hm)) (hfr₁ _ _ (hbs _ _ hm))
        (hS'.2 _ (.ret _))).1
  · obtain rfl := memH_read_eq ρ hr
    refine ⟨trivial, fun r' hr' => ?_⟩
    obtain rfl := memH_matchPat_eq ρ hr'
    dsimp only
    rcases hm : Pat.matchIn (sL.1.env ι) p ((Exp.evalList (sL.1.env ι) [m]).headD S.dfltVal)
      with _ | bs
    · rw [hm] at hS'
      exact (ih₂ hT.2.2 hok.2 _ post hinv hfr₂ hS').2
    · rw [hm] at hS'
      refine ⟨trivial, fun r'' hr'' => ?_⟩
      have hS'' := hS'.2 r'' hr''
      rw [memH_write_eq ρ hr''] at hS'' ⊢
      exact (ih₁ hT.2.1 hok.1.2 _ post (hinv.write _ _ (hbs _ _ hm)) (hfr₁ _ _ (hbs _ _ hm)) hS'').2

/-- `TblBr` at no branch. -/
theorem tblBr_nil : TblBr ρ t Y T B ins ι .nil := by
  intro _ _ j sL post hinv _ _
  exact ⟨sim_pure _ rfl rfl, hinv⟩

/-- `TblBr` at a branch and further branches. -/
theorem tblBr_cons (us : List (Var × ParamId)) (defd : List (Var × List (Exp S))) (c : Exp S)
    (k : Body S (ImpSig.empty S)) (rest : Branches S (ImpSig.empty S))
    (ih : TblB ρ t Y T B ins ι k) (ihr : TblBr ρ t Y T B ins ι rest) :
    TblBr ρ t Y T B ins ι (.cons us defd c k rest) := by
  intro hT hok j sL post hinv hfr hS
  simp only [Branches.tblOk, Bool.and_eq_true] at hok
  cases j with
  | zero =>
    exact ih hT.2.2.2.1 hok.1.2 sL post hinv
      (fun x hx hk => hfr x hx (by simp [Branches.defs, hk])) hS
  | succ j =>
    exact ihr hT.2.2.2.2 hok.2 j sL post hinv
      (fun x hx hk => hfr x hx (by simp [Branches.defs, hk])) hS

/-- The index variables of the branches of a `find` passing `Branches.tblOk` are outside `X`. -/
theorem Branches.tblOk_vars {X : List Var} {cur : List RepIdx} :
    ∀ (bs : Branches S (ImpSig.empty S)), Branches.tblOk t Y B ins X cur bs = true →
      ∀ j, ∀ u ∈ bs.vars j, u.1 ∉ X
  | .nil, _, j, u, hu => by simp [Branches.vars, Branches.query] at hu
  | .cons us defd c k rest, h, j, u, hu => by
    simp only [Branches.tblOk, Bool.and_eq_true, List.all_eq_true] at h
    cases j with
    | zero =>
      simp only [Branches.vars, Branches.query, List.getElem?_cons_zero, Option.map_some,
        Option.getD_some] at hu
      simpa using h.1.1 u hu
    | succ j =>
      have : (Branches.cons us defd c k rest).vars (j + 1) = rest.vars j := by
        simp [Branches.vars, Branches.query]
      rw [this] at hu
      exact Branches.tblOk_vars rest h.2 j u hu

/-- `TblB` at a `find`. -/
theorem tblB_find (bs : Branches S (ImpSig.empty S)) (k : Body S (ImpSig.empty S))
    (ihb : TblBr ρ t Y T B ins ι bs) (ih : TblB ρ t Y T B ins ι k) :
    TblB ρ t Y T B ins ι (.find bs k) := by
  intro hT hok sL post hinv hfr hS
  simp only [Body.tblOk, Bool.and_eq_true] at hok
  have hvars : ∀ j vs, ∀ b ∈ (findBind (bs.vars j) vs : List (Var × Val S)), b.1 ∉ insX ins :=
    fun j vs b hb => by
      obtain ⟨u, hu, he⟩ := List.mem_map.1 (findBind_fst_mem _ vs b hb)
      rw [← he]
      exact Branches.tblOk_vars bs hok.1 j u hu
  have hfrb : ∀ j vs, ∀ x ∈ insX ins, x ∈ Branches.defs bs →
      (sL.1.write ι.vals (findBind (bs.vars j) vs)).arr x ι.vals = none := fun j vs =>
    fresh_write (fun x hx hk => hfr x hx (by simp [Body.defs, hk])) (hvars j vs)
  have hfrk : ∀ x ∈ insX ins, x ∈ k.defs → sL.1.arr x ι.vals = none :=
    fun x hx hk => hfr x hx (by simp [Body.defs, hk])
  refine ⟨?_, trivial, fun r hr => ?_⟩
  · simp only [Body.rw, tryNode, nodeB, Option.getD_none, Body.lower]
    refine sim_find (by rw [Branches.query_rw, FindQ.dist_dropTbl]) fun r hr => ?_
    have hS' := hS.2 (r, sL) (.rand _ _ r _ hr (.ret _))
    rcases r with _ | ⟨j, vs⟩
    · exact (ih hT.2 hok.2 sL post hinv hfrk hS').1
    · refine sim_write ?_
      rw [Branches.vars_rw, ← dropTbl_write]
      exact (ihb hT.1 hok.1 j _ post (hinv.write _ _ (hvars j vs)) (hfrb j vs)
        (hS'.2 _ (.ret _))).1
  · obtain ⟨o, ho, rfl⟩ := memH_find_eq ρ hr
    have hS' := hS.2 (o, sL) hr
    rcases o with _ | ⟨j, vs⟩
    · exact (ih hT.2 hok.2 sL post hinv hfrk hS').2
    · refine ⟨trivial, fun r' hr' => ?_⟩
      have hS'' := hS'.2 r' hr'
      rw [memH_write_eq ρ hr'] at hS'' ⊢
      exact (ihb hT.1 hok.1 j _ post (hinv.write _ _ (hvars j vs)) (hfrb j vs) hS'').2

/-- `TblB` at an insertion: an insertion into another table on both sides, or an insertion into
`t` followed by its chain on the left against the chain on the right. -/
theorem tblB_insert (TS : S.Typed)
    (hins : ∀ s ∈ ins, Exp.tyList T s.2.1 = (S.tblTy t).map some ∧
      s.2.2.length = (S.tblTy t).length ∧ ∀ x ∈ insX ins, Exp.occursList x s.2.1 = false)
    (hX : (insX ins).Nodup) (hι : InRange ρ B (ι.map Prod.fst) ι.vals)
    (t' : S.TblName) (ms : List (Exp S)) (k : Body S (ImpSig.empty S))
    (ih : ∀ k' : Body S (ImpSig.empty S), sizeOf k' ≤ sizeOf k → TblB ρ t Y T B ins ι k') :
    TblB ρ t Y T B ins ι (.insert t' ms k) := by
  intro hT hok sL post hinv hfr hS
  by_cases ht : t' = t
  · have ht' := ht.symm
    subst ht'
    rw [Body.tblOk, ite_eq_left rfl] at hok
    rcases hf : ins.find? (fun s => s.1 == ι.map Prod.fst && s.2.1 == ms) with _ | s
    · rw [hf] at hok
      cases hok
    rw [hf] at hok
    rcases hu : unchain s.2.2 ms k with _ | k'
    · simp [hu] at hok
    simp only [hu, Bool.and_eq_true, List.all_eq_true] at hok
    have hs : s ∈ ins := List.mem_of_find?_eq_some hf
    have hsc := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hsc
    obtain ⟨hs1, hs2⟩ := hsc
    obtain ⟨rfl, hlen⟩ := unchain_spec _ _ _ _ hu
    have hk' := tblOk_chain _ _ _ hlen hok.2
    have hxs : ∀ x ∈ s.2.2, x ∈ insX ins := fun x hx => List.mem_flatMap.2 ⟨s, hs, hx⟩
    obtain ⟨hty, hl, hocc⟩ := hins s hs
    have hocc' : ∀ x ∈ s.2.2, Exp.occursList x ms = false := fun x hx => hs2 ▸ hocc x (hxs x hx)
    have hdefs : (Body.insert t ms (chain s.2.2 ms k')).defs = s.2.2 ++ k'.defs :=
      chain_defs _ _ _ hlen
    have hS2 := (hS.2 _ (.ret _)).2 _ (.ret _)
    have hvty : (Exp.evalList (sL.1.env ι) ms).map Sigma.fst = S.tblTy t :=
      Exp.evalList_hasTyList TS (Mem.env_wellTyped hS.1.2 ι) ms (S.tblTy t)
        ((Exp.hasTyList_iff T ms _).2 (hs2 ▸ hty)) hS.1.1.1
    have hinvF := TblInv.insert_chain hinv hs hX (hs1 ▸ hι) _ hvty
      (by rw [hl, ← hvty, List.length_map])
      (fun x hx => hfr x (hxs x hx) (by rw [hdefs]; exact List.mem_append_left _ hx))
    set vs := Exp.evalList (sL.1.env ι) ms with hvs
    have hfrF : ∀ x ∈ insX ins, x ∈ k'.defs →
        (({ sL.1 with tbl := Function.update sL.1.tbl t (sL.1.tbl t ++ [vs]) } : Mem S).write
          ι.vals (s.2.2.zip vs)).arr x ι.vals = none := fun x hx hk => by
      have hxn : x ∉ s.2.2 := fun hxs' => by
        have := hok.1 x hxs'
        simp [hk] at this
      rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl (by
        rw [List.map_fst_zip (by rw [hl, ← hvty, List.length_map])]
        exact hxn))]
      exact hfr x hx (by rw [hdefs]; exact List.mem_append_right _ hk)
    have h := ih k' (sizeOf_le_chain _ _ _) (wellTyped_of_chain T _ _ _ hT.2) hk' _ post hinvF
      hfrF
      (safe_chain_inv ι s.2.2 ms _ hocc' hS2)
    refine ⟨?_, ⟨trivial, fun r hr => ?_⟩⟩
    · simp only [Body.rw, tryNode, nodeB, ↓reduceIte, Option.getD_some, chain_rw, Body.lower]
      refine sim_readL (sim_insertL ?_)
      rw [← dropTbl_insert_self t sL.1 vs]
      exact sim_chain ι t s.2.2 ms _ hocc' h.1
    · obtain rfl := memH_read_eq ρ hr
      refine ⟨trivial, fun r' hr' => ?_⟩
      obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
      exact safe_chain ι s.2.2 ms _ hocc' h.2
  · rw [Body.tblOk, ite_eq_right ht] at hok
    set vs := Exp.evalList (sL.1.env ι) ms with hvs
    have hinv' : TblInv ρ B t ins
        ({ sL.1 with tbl := Function.update sL.1.tbl t' (sL.1.tbl t' ++ [vs]) } : Mem S) :=
      hinv.of_eq rfl (Function.update_of_ne (Ne.symm ht) _ _)
    have h := ih k le_rfl hT.2 hok
      (({ sL.1 with tbl := Function.update sL.1.tbl t' (sL.1.tbl t' ++ [vs]) } : Mem S), sL.2)
      post hinv' hfr ((hS.2 _ (.ret _)).2 _ (.ret _))
    refine ⟨?_, ⟨trivial, fun r hr => ?_⟩⟩
    · simp only [Body.rw, tryNode, nodeB, ht, ↓reduceIte, Option.getD_none, Body.lower]
      refine sim_read rfl (sim_insert ?_)
      rw [← dropTbl_insert_of_ne ht]
      exact h.1
    · obtain rfl := memH_read_eq ρ hr
      refine ⟨trivial, fun r' hr' => ?_⟩
      obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
      exact h.2

/-- The node map of the result leaves a `get` of another table. -/
theorem nodeB_get_of_ne {t' : S.TblName} (h : t' ≠ t) (ps : List (Pat S)) (c : Exp S)
    (k₁ k₂ : Body S Imp) : nodeB t (.get t' ps c k₁ k₂) = none := by
  cases k₁ <;> simp [nodeB, h]

/-- The index variables of the branches of `Branches.ofQuery` passing `Branches.tblOk` are
outside `X`. -/
theorem Branches.tblOk_ofQuery_vars {X : List Var} {cur : List RepIdx} (k : Body S Imp) :
    ∀ q : FindQ S, Branches.tblOk t Y B ins X cur (Branches.ofQuery k q) = true →
      ∀ u ∈ FindQ.vars q, u ∉ X
  | [], _, u, hu => by simp [FindQ.vars] at hu
  | br :: q, h, u, hu => by
    simp only [Branches.ofQuery, Branches.tblOk, Bool.and_eq_true, List.all_eq_true] at h
    simp only [FindQ.vars, List.flatMap_cons, List.mem_append] at hu
    rcases hu with hu | hu
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
      simpa using h.1.1 v hv
    · exact Branches.tblOk_ofQuery_vars k q h.2 u hu

/-- `TblB` at a `get`: a `get` of another table on both sides, or a `get` of `t` against the
`find` of its branch conditions. -/
theorem tblB_get (TS : S.Typed) (hY : Y.Laws) (hne : S.tblTy t ≠ [])
    (hlen : ∀ s ∈ ins, s.2.2.length = (S.tblTy t).length) (hn : (ι.map Prod.fst).Nodup)
    (t' : S.TblName) (ps : List (Pat S)) (c : Exp S) (kT kE : Body S (ImpSig.empty S))
    (ihT : TblB ρ t Y T B ins ι kT) (ihE : TblB ρ t Y T B ins ι kE)
    (ih₁ : ∀ bs k₁, kT = .find bs k₁ → TblB ρ t Y T B ins ι k₁) :
    TblB ρ t Y T B ins ι (.get t' ps c kT kE) := by
  intro hT hok sL post hinv hfr hS
  have hok' := hok
  simp only [Body.tblOk, Bool.and_eq_true] at hok'
  obtain ⟨⟨⟨hpv, hmid⟩, hokT⟩, hokE⟩ := hok'
  have hbsX : ∀ bs, some bs ∈ (getDist sL.1 ι t' ps c).support → ∀ b ∈ bs, b.1 ∉ insX ins :=
    fun bs hbs b hb => by
      obtain ⟨ent, -, hm, -⟩ := getDist_mem_support _ _ _ _ _ _ hbs
      have hv : b.1 ∈ Pat.varsList ps := by
        rw [← Pat.matchList_vars _ ps ent bs hm]
        exact List.mem_map_of_mem hb
      simpa using List.all_eq_true.1 hpv _ hv
  have hfrT : ∀ (bs : List (Var × Val S)), (∀ b ∈ bs, b.1 ∉ insX ins) →
      ∀ x ∈ insX ins, x ∈ kT.defs → (sL.1.write ι.vals bs).arr x ι.vals = none := fun bs hb =>
    fresh_write (fun x hx hk => hfr x hx (by simp [Body.defs, hk])) hb
  have hfrE : ∀ x ∈ insX ins, x ∈ kE.defs → sL.1.arr x ι.vals = none :=
    fun x hx hk => hfr x hx (by simp [Body.defs, hk])
  have hsafe : Prog.Safe (memH ρ) (fun _ _ => True) (fun _ s => TblInv ρ B t ins s.1)
      ((Body.get t' ps c kT kE).lower ρ ι) sL := by
    refine ⟨trivial, fun r hr => ?_⟩
    obtain ⟨o, ho, rfl⟩ := memH_get_eq ρ hr
    have hS' := hS.2 (o, sL) hr
    rcases o with _ | bs
    · exact (ihE hT.2.2.2 hokE sL post hinv hfrE hS').2
    · refine ⟨trivial, fun r' hr' => ?_⟩
      have hS'' := hS'.2 r' hr'
      rw [memH_write_eq ρ hr'] at hS'' ⊢
      exact (ihT hT.2.2.1 hokT _ post (hinv.write _ _ (hbsX bs ho)) (hfrT bs (hbsX bs ho)) hS'').2
  refine ⟨?_, hsafe⟩
  have hpsT : Pat.HasTyList T ps (S.tblTy t') := hT.1
  have hd : Pat.DefdList (sL.1.env ι) ps := hS.1.1.2
  have hmT : sL.1.WellTyped T := hS.1.2
  by_cases ht : t' = t
  · have ht' := ht.symm
    subst ht'
    rw [ite_eq_left rfl, Bool.and_eq_true] at hmid
    obtain ⟨hps, hmid⟩ := hmid
    cases kT with
    | find bs k₁ =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hmid
      obtain ⟨⟨⟨hbs, hq⟩, hU⟩, hUc⟩ := hmid
      generalize hqdef : bs.query = q at hbs hq hU hUc
      subst hbs
      have hokT' := hokT
      simp only [Body.tblOk, Bool.and_eq_true] at hokT'
      have hUX := Branches.tblOk_ofQuery_vars k₁ q hokT'.1
      have hUc' : ∀ u ∈ q.vars, c.occurs u = false ∧ ps.all (Pat.eqFree u) = true := fun u hu => by
        have := hUc u hu
        simp only [Bool.not_eq_true'] at this
        grind
      have hiff := exists_entry_iff_cand ρ TS hY hq hn hmT hpsT hd hinv hlen hne hU hUX hUc'
      have hvX : ∀ j vs, ∀ b ∈ (findBind ((Branches.ofQuery k₁ q).vars j) vs :
          List (Var × Val S)), b.1 ∉ insX ins := fun j vs b hb => by
        obtain ⟨u, hu, he⟩ := List.mem_map.1 (findBind_fst_mem _ vs b hb)
        rw [← he]
        exact Branches.tblOk_vars _ hokT'.1 j u hu
      simp only [Body.rw, tryNode, nodeB, ↓reduceIte, Option.getD_some, Option.getD_none,
        Body.lower, Branches.rw_ofQuery]
      by_cases hm : getMatches sL.1 ι t ps c = []
      · have hnc : ¬∃ jv ∈ q.cands ρ, ∃ br, q[jv.1]? = some br ∧ br.holds sL.1 ι jv.2 = true :=
          fun h => (getMatches_ne_nil_iff hps).2 (hiff.2 h) hm
        refine sim_getL_pure (getDist_of_nil hm) (sim_findR_pure (r := none) ?_ ?_)
        · rw [FindQ.dist_dropTbl, Branches.query_ofQuery]
          exact FindQ.dist_of_no_cand ρ hnc
        · exact (ihE hT.2.2.2 hokE sL post hinv hfrE (hS.2 (none, sL)
            (.rand _ _ none _ (by rw [getDist_of_nil hm]; simp) (.ret _)))).1
      · have hc := hiff.1 ((getMatches_ne_nil_iff hps).1 hm)
        refine sim_getL_pure (getDist_of_ne_nil hps hm) (sim_writeL ?_)
        have hS1 := (hS.2 (some [], sL) (.rand _ _ (some []) _
          (by rw [getDist_of_ne_nil hps hm]; simp) (.ret _))).2 _ (.ret _)
        change Prog.Safe _ _ _ _ sL at hS1
        change Sim ρ _ _ _ _ sL _
        refine sim_find (by rw [FindQ.dist_dropTbl, Branches.query_ofQuery,
          Branches.query_ofQuery]) fun r hr => ?_
        have hr' := hr
        rw [Branches.query_ofQuery] at hr'
        rcases r with _ | ⟨j, vs⟩
        · exact absurd hr' (FindQ.none_not_mem_support_of_cand ρ hc)
        · obtain ⟨br, hbr, -⟩ := FindQ.holds_of_mem_support ρ q sL.1 ι (j, vs) hr'
          have hj : j < q.length := (List.getElem?_eq_some_iff.1 hbr).1
          have hS2 := (hS1.2 (some (j, vs), sL) (.rand _ _ _ _ hr (.ret _))).2 _ (.ret _)
          simp only at hS2
          rw [Branches.lowerAt_ofQuery _ _ _ q j hj] at hS2
          refine sim_write ?_
          simp only [Branches.vars, Branches.query_ofQuery] at hS2 hvX ⊢
          rw [← dropTbl_write, Branches.lowerAt_ofQuery _ _ _ q j hj,
            Branches.lowerAt_ofQuery _ _ _ q j hj]
          exact (ih₁ _ k₁ rfl hT.2.2.1.2 hokT'.2 _ post (hinv.write _ _ (hvX j vs))
            (fresh_write (fun x hx hk => hfr x hx (by simp [Body.defs, hk])) (hvX j vs)) hS2).1
    | _ => simp at hmid
  · simp only [Body.rw, tryNode, nodeB_get_of_ne ht, Option.getD_none, Body.lower]
    refine sim_get (getDist_dropTbl_of_ne ht _ _ _ _) fun r hr => ?_
    have hS' := hS.2 (r, sL) (.rand _ _ r _ hr (.ret _))
    rcases r with _ | bs
    · exact (ihE hT.2.2.2 hokE sL post hinv hfrE hS').1
    · refine sim_write ?_
      rw [← dropTbl_write]
      exact (ihT hT.2.2.1 hokT _ post (hinv.write _ _ (hbsX bs hr)) (hfrT bs (hbsX bs hr))
        (hS'.2 _ (.ret _))).1

end BodySim

/-! ## Soundness -/

section Sound

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- Typed arguments of a package are typed arguments of the package with its bodies mapped. -/
theorem ExportEnc.argsTyped_mapBody {P : Pkg S Imp I} (T : Body S Imp → Body S Imp)
    (h : enc.ArgsTyped P) : enc.ArgsTyped (P.mapBody T) := by
  intro o xs b hd a
  rw [Pkg.decls_mapBody] at hd
  obtain ⟨d, hd, he⟩ := List.mem_map.1 hd
  grind [ExportEnc.ArgsTyped]

/-- **The inverse of the insertion of `find`s, for games.** A game whose bodies map by
`Body.bindSame U` to a game in which the variables `U` are fresh realizes it with bound `0`. -/
theorem realizes_bindSame_inv {Gm G1 : Game S I} {U : List Var}
    (hT : Gm.mapBody (Body.rw (Body.bindSame U)) = G1) (hX : ∀ y ∈ U, G1.freshB y = true) :
    Realizes (G1.game ρ enc).sys (Gm.game ρ enc).sys fun _ _ => 0 := by
  have hr := Gm.realizes_mapBody ρ enc (Body.rw (Body.bindSame U)) (Mem.erase U)
    (fun _ => True) trivial (Gm.initMem_erase U)
    (fun st _ o ĩ vs => Pkg.guardOk_erase_bindSame ρ hT hX st.mem st.avail o ĩ vs)
    (fun _ _ _ _ _ _ _ => trivial) fun st o i a ι xs b _ hi =>
      SimOver.sim ρ (Pkg.simOver_callProg_bindSame ρ enc hT hX (noOracle Unit) st o i a ι xs b hi)
  rw [hT] at hr
  exact fun ζ => (hr ζ).symm

variable {t : S.TblName} {Y : TblSyms S} {ins : List (InsSite S)}

/-- **`TblB` and `TblBr` for every body and list of branches up to a size**, by induction on the
size, under the laws of the symbols and the facts of the check on the sites. -/
theorem tblB_of_size (TS : S.Typed) (hY : Y.Laws) {T : TyEnv S} {B : RepIdx → Option ParamId}
    (hins : ∀ s ∈ ins, Exp.tyList T s.2.1 = (S.tblTy t).map some ∧
      s.2.2.length = (S.tblTy t).length ∧ ∀ x ∈ insX ins, Exp.occursList x s.2.1 = false)
    (hX : (insX ins).Nodup) (hne : S.tblTy t ≠ []) {ι : IdxEnv}
    (hι : InRange ρ B (ι.map Prod.fst) ι.vals) (hn : (ι.map Prod.fst).Nodup) :
    ∀ n : ℕ, (∀ b : Body S (ImpSig.empty S), sizeOf b ≤ n → TblB ρ t Y T B ins ι b) ∧
      (∀ bs : Branches S (ImpSig.empty S), sizeOf bs ≤ n → TblBr ρ t Y T B ins ι bs)
  | 0 => ⟨fun b h => by cases b <;> simp at h,
      fun bs h => by cases bs <;> simp at h⟩
  | n + 1 => by
    have ih := tblB_of_size TS hY hins hX hne hι hn n
    have hlen : ∀ s ∈ ins, s.2.2.length = (S.tblTy t).length := fun s hs => (hins s hs).2.1
    refine ⟨fun b h => ?_, fun bs h => ?_⟩
    · cases b with
      | ret ms s => exact tblB_ret ms s
      | yield => exact tblB_yield
      | abort e => exact tblB_abort e
      | sample x ty k => exact tblB_sample x ty k (ih.1 k (by simp at h; omega))
      | assign x m k => exact tblB_assign x m k (ih.1 k (by simp at h; omega))
      | letPat p m k₁ k₂ =>
        exact tblB_letPat p m k₁ k₂ (ih.1 _ (by simp at h; omega)) (ih.1 _ (by simp at h; omega))
      | setCell c m k => exact tblB_setCell c m k (ih.1 k (by simp at h; omega))
      | ite c k₁ k₂ =>
        exact tblB_ite c k₁ k₂ (ih.1 _ (by simp at h; omega)) (ih.1 _ (by simp at h; omega))
      | find bs k =>
        exact tblB_find bs k (ih.2 bs (by simp at h; omega)) (ih.1 k (by simp at h; omega))
      | event e ms k => exact tblB_event e ms k (ih.1 k (by simp at h; omega))
      | insert t' ms k =>
        exact tblB_insert TS hins hX hι t' ms k fun k' hk' => ih.1 k' (by simp at h; omega)
      | get t' ps c kT kE =>
        exact tblB_get TS hY hne hlen hn t' ps c kT kE (ih.1 _ (by simp at h; omega))
          (ih.1 _ (by simp at h; omega)) fun bs k₁ he => ih.1 k₁ (by subst he; simp at h; omega)
      | call xs q ms k => exact tblB_call xs q ms k
      | hybrid i m b₁ b₀ =>
        exact tblB_hybrid i m b₁ b₀ (ih.1 _ (by simp at h; omega)) (ih.1 _ (by simp at h; omega))
    · cases bs with
      | nil => exact tblBr_nil
      | cons us defd c k rest =>
        exact tblBr_cons us defd c k rest (ih.1 k (by simp at h; omega))
          (ih.2 rest (by simp at h; omega))

/-- **The simulation of a body of the intermediate game** by its image under `nodeB`, from a
memory of the invariant and its image with the table emptied, when the arrays of the sites the
body defines are undefined at the indices of the call and every effect of the run reads defined
arrays at a well-typed memory; every outcome of the body satisfies the invariant (`TblB`). -/
theorem Body.sim_tblB (TS : S.Typed) (hY : Y.Laws) {T : TyEnv S} {B : RepIdx → Option ParamId}
    (hins : ∀ s ∈ ins, Exp.tyList T s.2.1 = (S.tblTy t).map some ∧
      s.2.2.length = (S.tblTy t).length ∧ ∀ x ∈ insX ins, Exp.occursList x s.2.1 = false)
    (hX : (insX ins).Nodup) (hne : S.tblTy t ≠ []) {ι : IdxEnv}
    (hι : InRange ρ B (ι.map Prod.fst) ι.vals) (hn : (ι.map Prod.fst).Nodup)
    (b : Body S (ImpSig.empty S)) : TblB ρ t Y T B ins ι b :=
  (tblB_of_size ρ TS hY hins hX hne hι hn (sizeOf b)).1 b le_rfl

/-- Safety of a bind from safety of its prefix with the predicate `P` and safety of the whole bind
against other predicates. -/
theorem Prog.Safe.bind_pre {σ D R : Type}
    {h : (op : CvOp S Imp) → σ → OracleAdv D R (op.Res × σ)} {P P' : CvOp S Imp → σ → Prop}
    {α β : Type} {mid : α → σ → Prop} {post post' : β → σ → Prop}
    (prog : Prog S Imp α) (f : α → Prog S Imp β) (s : σ) (hs : Prog.Safe h P mid prog s)
    (hs' : Prog.Safe h P' post' (PFunctor.FreeM.bind prog f) s)
    (hf : ∀ a s', mid a s' → Prog.Safe h P' post' (f a) s' → Prog.Safe h P post (f a) s') :
    Prog.Safe h P post (PFunctor.FreeM.bind prog f) s := by
  induction prog generalizing s with
  | pure x => exact hf x s hs hs'
  | liftBind op k ih => exact ⟨hs.1, fun r hr => ih r.1 r.2 (hs.2 r hr) (hs'.2 r hr)⟩

/-- The draws of the first activation run at well-typed memories and keep them well typed. -/
theorem Pkg.initProg_wtPre {T : TyEnv S} {P : Pkg S Imp I}
    (hinit : ∀ x ∈ P.init, T.var.lookup x.1 = some x.2) :
    ∀ s : HSt S, s.1.WellTyped T →
      Prog.Safe (memH ρ) (fun _ s' => s'.1.WellTyped T) (fun _ s' => s'.1.WellTyped T)
        P.initProg s := by
  unfold Pkg.initProg initFold
  generalize P.init = l at hinit
  induction l with
  | nil => exact fun s hs => hs
  | cons y l ih =>
    intro s hs
    refine ⟨hs, fun r hr => ?_⟩
    have e₁ := memH_sample_eq ρ hr
    refine ⟨by rw [e₁]; exact hs, fun r' hr' => ?_⟩
    have e₂ := memH_write_eq ρ hr'
    refine ih (fun x hx => hinit x (List.mem_cons_of_mem _ hx)) r'.2 ?_
    rw [e₂, e₁]
    refine Mem.write_wellTyped _ _ hs fun b hb t' ht' => ?_
    simp only [List.mem_singleton] at hb
    subst hb
    rw [hinit y List.mem_cons_self, Option.some.injEq] at ht'
    exact ht'

section WtPre

variable (ι : IdxEnv) {T : TyEnv S}

mutual

/-- **Runs of well-typed bodies run every effect at a well-typed memory**: `Body.lower_wellTyped`
with the memory well typed before every effect. -/
theorem Body.lower_wtPre (TS : S.Typed) (hImp : Imp.Typed) :
    ∀ (b : Body S Imp), b.WellTyped T →
    ∀ {post : Out S → HSt S → Prop} (s : HSt S), s.1.WellTyped T →
    Prog.Safe (memH ρ) CvOp.ReadsDefd post (b.lower ρ ι) s →
    Prog.Safe (memH ρ) (fun _ s' => s'.1.WellTyped T) (fun _ s' => s'.1.WellTyped T)
      (b.lower ρ ι) s
  | .ret ms n, _, _, s, hs, _ =>
    ⟨hs, fun r hr => by obtain rfl := memH_read_eq ρ hr; exact hs⟩
  | .yield, _, _, _, hs, _ => hs
  | .abort _, _, _, _, hs, _ =>
    ⟨hs, fun r hr => by obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr; exact hs⟩
  | .sample x t k, hw, _, s, hs, hS =>
    ⟨hs, fun r hr => ⟨by rw [memH_sample_eq ρ hr]; exact hs, fun r' hr' => by
      have e₁ := memH_sample_eq ρ hr
      have e₂ := memH_write_eq ρ hr'
      refine Body.lower_wtPre TS hImp k hw.2 r'.2 ?_ ((hS.2 r hr).2 r' hr')
      rw [e₂, e₁]
      refine Mem.write_wellTyped _ _ hs fun b hb t' ht' => ?_
      simp only [List.mem_singleton] at hb
      subst hb
      rw [hw.1, Option.some.injEq] at ht'
      exact ht'⟩⟩
  | .assign x m k, hw, _, s, hs, hS =>
    ⟨hs, fun r hr => by
      have hd := hS.1
      obtain rfl := memH_read_eq ρ hr
      refine ⟨hs, fun r' hr' => ?_⟩
      have e₂ := memH_write_eq ρ hr'
      refine Body.lower_wtPre TS hImp k hw.2 r'.2 ?_ ((hS.2 _ hr).2 r' hr')
      rw [e₂]
      obtain ⟨t, hm, hx⟩ := hw.1
      refine Mem.write_wellTyped _ _ hs fun b hb t' ht' => ?_
      simp only [List.mem_singleton] at hb
      subst hb
      rw [hx, Option.some.injEq] at ht'
      subst ht'
      exact Exp.eval_hasTy TS (Mem.env_wellTyped hs ι) m t hm hd.1⟩
  | .letPat p m k₁ k₂, hw, _, s, hs, hS =>
    ⟨hs, fun r hr => by
      obtain rfl := memH_read_eq ρ hr
      refine ⟨hs, fun r' hr' => ?_⟩
      obtain rfl := memH_matchPat_eq ρ hr'
      have hS' := (hS.2 _ hr).2 _ hr'
      obtain ⟨t, hp, -⟩ := hw.1
      dsimp only at hS' ⊢
      split
      · rename_i bs hbs
        simp only [hbs] at hS'
        refine ⟨hs, fun r'' hr'' => ?_⟩
        have e₃ := memH_write_eq ρ hr''
        refine Body.lower_wtPre TS hImp k₁ hw.2.1 r''.2 ?_ (hS'.2 r'' hr'')
        rw [e₃]
        exact Mem.write_wellTyped _ _ hs (Pat.matchIn_typed _ p t hp _ bs hbs)
      · rename_i hbs
        simp only [hbs] at hS'
        exact Body.lower_wtPre TS hImp k₂ hw.2.2 _ hs hS'⟩
  | .setCell c m k, hw, _, s, hs, hS =>
    ⟨hs, fun r hr => by
      have hd := hS.1
      obtain rfl := memH_read_eq ρ hr
      refine ⟨hs, fun r' hr' => ?_⟩
      obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
      refine Body.lower_wtPre TS hImp k hw.2 _ ?_ ((hS.2 _ hr).2 _ hr')
      obtain ⟨t, hm, hc⟩ := hw.1
      refine Mem.setCell_wellTyped hs c _ fun t' ht' => ?_
      rw [hc, Option.some.injEq] at ht'
      subst ht'
      exact Exp.eval_hasTy TS (Mem.env_wellTyped hs ι) m t hm hd.1⟩
  | .ite c k₁ k₂, hw, _, s, hs, hS =>
    ⟨hs, fun r hr => by
      obtain rfl := memH_read_eq ρ hr
      have hS' := hS.2 _ hr
      dsimp only at hS' ⊢
      split
      · rename_i hc
        simp only [hc, ↓reduceIte] at hS'
        exact Body.lower_wtPre TS hImp k₁ hw.2.1 _ hs hS'
      · rename_i hc
        simp only [hc, ↓reduceIte] at hS'
        exact Body.lower_wtPre TS hImp k₂ hw.2.2 _ hs hS'⟩
  | .find bs k, hw, _, s, hs, hS =>
    ⟨hs, fun r hr => by
      obtain ⟨o, -, rfl⟩ := memH_find_eq ρ hr
      have hS' := hS.2 _ hr
      dsimp only at hS' ⊢
      rcases o with _ | jv
      · exact Body.lower_wtPre TS hImp k hw.2 _ hs hS'
      · refine ⟨hs, fun r' hr' => ?_⟩
        have e₂ := memH_write_eq ρ hr'
        refine Branches.lowerAt_wtPre TS hImp bs hw.1 jv.1 r'.2 ?_ (hS'.2 r' hr')
        rw [e₂]
        exact Mem.write_wellTyped _ _ hs
          (bindsTyped_findBind _ (Branches.vars_typed bs hw.1 jv.1) _)⟩
  | .event _ ms k, hw, _, s, hs, hS =>
    ⟨hs, fun r hr => by
      obtain rfl := memH_read_eq ρ hr
      refine ⟨hs, fun r' hr' => ?_⟩
      obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
      exact Body.lower_wtPre TS hImp k hw.2 _ hs ((hS.2 _ hr).2 _ hr')⟩
  | .insert _ ms k, hw, _, s, hs, hS =>
    ⟨hs, fun r hr => by
      obtain rfl := memH_read_eq ρ hr
      refine ⟨hs, fun r' hr' => ?_⟩
      obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
      exact Body.lower_wtPre TS hImp k hw.2 _ ⟨hs.arr, hs.cell⟩ ((hS.2 _ hr).2 _ hr')⟩
  | .get t ps c k₁ k₂, hw, _, s, hs, hS =>
    ⟨hs, fun r hr => by
      obtain ⟨o, ho, rfl⟩ := memH_get_eq ρ hr
      have hS' := hS.2 _ hr
      dsimp only at hS' ⊢
      rcases o with _ | bs
      · exact Body.lower_wtPre TS hImp k₂ hw.2.2.2 _ hs hS'
      · refine ⟨hs, fun r' hr' => ?_⟩
        have e₂ := memH_write_eq ρ hr'
        refine Body.lower_wtPre TS hImp k₁ hw.2.2.1 r'.2 ?_ (hS'.2 r' hr')
        rw [e₂]
        obtain ⟨ent, -, hm, -⟩ := getDist_mem_support _ _ _ _ _ _ ho
        exact Mem.write_wellTyped _ _ hs (Pat.matchList_typed _ ps _ hw.1 ent bs hm)⟩
  | .call xs q ms k, hw, _, s, hs, hS =>
    ⟨hs, fun r hr => by
      obtain rfl := memH_read_eq ρ hr
      refine ⟨hs, fun r' hr' => ?_⟩
      obtain ⟨a, rfl⟩ := memH_call_eq ρ hr'
      refine ⟨hs, fun r'' hr'' => ?_⟩
      have e₃ := memH_write_eq ρ hr''
      refine Body.lower_wtPre TS hImp k hw.2.2 r''.2 ?_ (((hS.2 _ hr).2 _ hr').2 r'' hr'')
      rw [e₃]
      exact Mem.write_wellTyped _ _ hs (bindsTyped_zip xs _ _ hw.2.1 (hImp q a))⟩
  | .hybrid i n b₁ b₀, hw, _, s, hs, hS => by
    simp only [Body.lower] at hS ⊢
    split
    · rename_i hi
      simp only [hi, ↓reduceIte] at hS
      exact Body.lower_wtPre TS hImp b₁ hw.1 s hs hS
    · rename_i hi
      simp only [hi, ↓reduceIte] at hS
      exact Body.lower_wtPre TS hImp b₀ hw.2 s hs hS

/-- `Body.lower_wtPre` for the branches of a `find`. -/
theorem Branches.lowerAt_wtPre (TS : S.Typed) (hImp : Imp.Typed) :
    ∀ (bs : Branches S Imp), bs.WellTyped T → ∀ (j : ℕ)
    {post : Out S → HSt S → Prop} (s : HSt S), s.1.WellTyped T →
    Prog.Safe (memH ρ) CvOp.ReadsDefd post (Branches.lowerAt ρ ι bs j) s →
    Prog.Safe (memH ρ) (fun _ s' => s'.1.WellTyped T) (fun _ s' => s'.1.WellTyped T)
      (Branches.lowerAt ρ ι bs j) s
  | .nil, _, _, _, _, hs, _ => hs
  | .cons _ _ _ k _, hw, 0, _, s, hs, hS => Body.lower_wtPre TS hImp k hw.2.2.2.1 s hs hS
  | .cons _ _ _ _ rest, hw, j + 1, _, s, hs, hS =>
    Branches.lowerAt_wtPre TS hImp rest hw.2.2.2.2 j s hs hS

end

end WtPre

/-- **Runs of well-formed games read defined arrays at well-typed memories**: at a configuration
of the invariants of the denotation with a well-typed memory, every effect of the call program of
an instance reads defined arrays, has defined equality tests at a `get` and runs at a well-typed
memory. -/
theorem Pkg.callProg_safeWT (TS : S.Typed) {G : Game S I} (hG : G.WF) (henc : enc.ArgsSized G)
    (hencT : enc.ArgsTyped G) {st : DenSt S} (hst : G.DenInv st) (hA : G.DenArrInv st)
    (hm : st.mem.WellTyped G.tyEnv) {o : I.Orc} {i : I.Idx o} (a : I.Arg o) {ι : IdxEnv}
    {xs : List (Var × S.Ty)} {b : Body S (ImpSig.empty S)}
    (h : G.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b)) :
    Prog.Safe (memH ρ) (fun op s => (op.ReadsDefd s ∧ op.GetDefd s) ∧ s.1.WellTyped G.tyEnv)
      (fun _ _ => True) (G.callProg ρ st.started ι xs (enc.arg o a) b) (st.mem, []) := by
  have hT := Pkg.wellTyped_of_wf hG
  obtain ⟨-, -, hdec, -⟩ := Pkg.inst?_entry ρ hG hst h
  obtain ⟨hxs, hb⟩ := hT.decl _ hdec
  have hR := Pkg.den_readsDefd ρ hG ImpSig.wellSized_empty henc hst hA a h
  have hD := Pkg.den_getDefd ρ hG ImpSig.wellSized_empty henc hst hA a h
  have hW : Prog.Safe (memH ρ) (fun _ s => s.1.WellTyped G.tyEnv)
      (fun _ s => s.1.WellTyped G.tyEnv) (G.callProg ρ st.started ι xs (enc.arg o a) b)
      (st.mem, []) := by
    unfold Pkg.callProg at hR ⊢
    refine Prog.Safe.bind_pre _ _ _ (mid := fun _ s' => s'.1.WellTyped G.tyEnv) ?_ hR ?_
    · cases st.started
      · exact Pkg.initProg_wtPre ρ hT.init _ hm
      · exact hm
    · intro _ s'' hs'' hR'
      refine ⟨hs'', fun r' hr' => ?_⟩
      have e := memH_write_eq ρ hr'
      refine Body.lower_wtPre ρ ι TS ImpSig.empty_typed b hb r'.2 ?_ (hR'.2 r' hr')
      rw [e]
      refine Mem.write_wellTyped _ _ hs'' fun bnd hbnd t ht => ?_
      rw [List.zip_map_left, List.mem_map] at hbnd
      obtain ⟨p, hp, rfl⟩ := hbnd
      simp only [Prod.map_fst] at ht
      rw [hxs p.1 (List.of_mem_zip hp).1, Option.some.injEq] at ht
      exact (hencT o xs b hdec a p hp).trans ht
  exact Prog.Safe.mono (fun _ _ h => h) (fun _ _ _ => trivial) _ _
    (Prog.Safe.and _ _ (Prog.Safe.and _ _ hR hD) hW)

/-- An instance of an oracle set from indices within the bounds has its indices within the
bounds, when every `foreach` node of the oracle set has the bound `B` gives its index. -/
theorem OSet.inst?_inRange {B : RepIdx → Option ParamId} :
    ∀ (Q : OSet S Imp I), (∀ r ∈ Q.repls, B r.1 = some r.2) →
    ∀ (ιo : IdxEnv) (o : I.Orc) (ĩ : List ℕ) (ι : IdxEnv) (xs : List (Var × S.Ty))
      (b : Body S Imp), InRange ρ B (ιo.map Prod.fst) ιo.vals →
      Q.inst? ρ ιo o ĩ = some (ι, xs, b) → InRange ρ B (ι.map Prod.fst) ι.vals
  | .nil, _, _, _, _, _, _, _, _, h => by simp [OSet.inst?] at h
  | .par Q₁ Q₂, hQ, ιo, o, ĩ, ι, xs, b, hι, h => by
    simp only [OSet.inst?, Option.or_eq_some_iff] at h
    rcases h with h | ⟨-, h⟩
    · exact OSet.inst?_inRange Q₁ (fun r hr => hQ r (by simp [OSet.repls, hr])) ιo o ĩ ι xs b hι h
    · exact OSet.inst?_inRange Q₂ (fun r hr => hQ r (by simp [OSet.repls, hr])) ιo o ĩ ι xs b hι h
  | .repl i n Q, hQ, ιo, o, [], ι, xs, b, hι, h => by simp [OSet.inst?] at h
  | .repl i n Q, hQ, ιo, o, v :: ĩ, ι, xs, b, hι, h => by
    simp only [OSet.inst?] at h
    split_ifs at h with hv
    refine OSet.inst?_inRange Q (fun r hr => hQ r (by simp [OSet.repls, hr])) _ o ĩ ι xs b ?_ h
    simp only [IdxEnv.vals, List.map_append, List.map_cons, List.map_nil] at hι ⊢
    exact List.rel_append hι (.cons ⟨n, hQ (i, n) (by simp [OSet.repls]), hv⟩ .nil)
  | .decl o' xs' b' g, _, ιo, o, ĩ, ι, xs, b, hι, h => by
    simp only [OSet.inst?] at h
    split_ifs at h
    cases h
    exact hι

/-- An instance found from an availability map within the bounds has its indices within the
bounds, when every `foreach` node has the bound of the first one of its replication index. -/
theorem Pkg.inst?_inRange {G : Game S I} (hr : G.replsOk = true) {av : AvailMap}
    (hav : AvailIn ρ G.replBound av) {o : I.Orc} {ĩ : List ℕ} {ι : IdxEnv}
    {xs : List (Var × S.Ty)} {b : Body S (ImpSig.empty S)}
    (h : G.inst? ρ av o ĩ = some (ι, xs, b)) : InRange ρ G.replBound (ι.map Prod.fst) ι.vals := by
  have hB : ∀ r ∈ G.repls, G.replBound r.1 = some r.2 := fun r hr' => by
    have := List.all_eq_true.1 hr r hr'
    simpa using this
  unfold Pkg.inst? at h
  obtain ⟨sp, -, hf⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff] at hf
  obtain ⟨ι0, hav0, Q, hQ, hinst⟩ := hf
  refine OSet.inst?_inRange ρ Q (fun r hr' => hB r ?_) ι0 o _ ι xs b (hav _ _ _ hav0) hinst
  rcases sp with ⟨_ | n, pre⟩
  · simp only [Pkg.oset?, Option.some.injEq] at hQ
    subst hQ
    exact List.mem_append_left _ hr'
  · simp only [Pkg.oset?, Option.map_eq_some_iff] at hQ
    obtain ⟨e, he, rfl⟩ := hQ
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨e, List.mem_of_find?_eq_some he, hr'⟩)

/-- The content of `Pkg.tblCheck`. -/
theorem Pkg.tblCheck_spec {P : Pkg S Imp I} (h : P.tblCheck t Y ins = true) :
    P.replsOk = true ∧ (ins.flatMap fun s => s.2.2).Nodup ∧ P.cells = [] ∧ S.tblTy t ≠ [] ∧
      (∀ s ∈ ins, s.2.2.length = (S.tblTy t).length ∧ s.2.1.length = (S.tblTy t).length ∧
        Exp.tyList P.tyEnv s.2.1 = (S.tblTy t).map some ∧
        ∀ x ∈ ins.flatMap (fun s => s.2.2), Exp.occursList x s.2.1 = false) ∧
      (∀ y ∈ P.init, y.1 ∉ ins.flatMap fun s => s.2.2) ∧
      P.allDecl (guardOffX (ins.flatMap fun s => s.2.2)) = true ∧
      ∀ dc ∈ P.declCurs, (∀ a ∈ dc.1.2.1, a.1 ∉ ins.flatMap fun s => s.2.2) ∧
        dc.1.2.2.tblOk t Y P.replBound ins (ins.flatMap fun s => s.2.2) dc.2 [] = true := by
  simp only [Pkg.tblCheck, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    List.all_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.isEmpty_eq_false_iff] at h
  refine ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, fun s hs => ?_,
    fun y hy => ?_, h.1.2, fun dc hdc => ?_⟩
  · have := h.1.1.1.2 s hs
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  · have := h.1.1.2 y hy
    simpa using this
  · have := h.2 dc hdc
    exact ⟨fun a ha => by simpa using this.1 a ha, this.2⟩

/-- An outcome of a call of the denotation of a game keeps the state, or ends a call program of
the instance `Pkg.inst?` finds. -/
theorem Pkg.den_body_returns {G : Game S I} {st : DenSt S} {o : I.Orc} {i : I.Idx o}
    {a : I.Arg o} {y : DenSt S × CvRet (I.Res o) × List I.Ev}
    (hy : ((G.den ρ enc).body st o i a).Returns y) :
    y.1 = st ∨ ∃ ι xs b, G.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) ∧
      ∃ out s', (Prog.run (memH ρ) (G.callProg ρ st.started ι xs (enc.arg o a) b)
        (st.mem, [])).Returns (out, s') ∧ y.1 = st.after ι out.2 s'.1 := by
  simp only [Pkg.den] at hy
  split at hy
  · left
    rw [(OracleAdv.returns_ret_iff _ _).1 hy]
  · rename_i ι xs b h
    right
    obtain ⟨⟨out, s'⟩, hx, hr'⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hy
    rw [(OracleAdv.returns_ret_iff _ _).1 hr']
    exact ⟨ι, xs, b, h, out, s', hx, rfl⟩

/-- The configuration after an answered call has the state of an outcome of the body. -/
theorem Pkg.ans_st_of_mem {G : Game S I} {c : CvConf (G.game ρ enc)} {a : CvCall I}
    {r : (G.game ρ enc).State × CvRet (I.Res a.1) × List I.Ev}
    (hr : r ∈ ((OracleAdv.run (noOracle Unit) ((G.den ρ enc).body c.st.1 a.1 a.2.1 a.2.2)
      c.st.2).map fun x => ((x.1.1, x.2), x.1.2)).support) :
    ∃ y, ((G.den ρ enc).body c.st.1 a.1 a.2.1 a.2.2).Returns y ∧
      ((G.game ρ enc).ans c a r).1.st.1 = y.1 := by
  rw [PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  exact ⟨y.1, OracleAdv.returns_of_mem_support_run _ _ _ y hy, rfl⟩

/-- The draws of the first activation keep a property of memories kept by writes of the drawn
variables at the empty index list. -/
theorem initFold_safe_inv {Q : Mem S → Prop} {Ys : List Var}
    (hQ : ∀ (M : Mem S) (y : Var) (v : Val S), y ∈ Ys → Q M → Q (M.write [] [(y, v)])) :
    ∀ (l : List (Var × S.Ty)), (∀ yt ∈ l, yt.1 ∈ Ys) → ∀ s : HSt S, Q s.1 →
      Prog.Safe (memH (Imp := ImpSig.empty S) ρ) (fun _ _ => True) (fun _ s' => Q s'.1)
        (initFold l (.pure ())) s
  | [], _, _, hs => hs
  | y :: l, hl, s, hs => ⟨trivial, fun r hr => ⟨trivial, fun r' hr' => by
      rw [memH_write_eq ρ hr', memH_sample_eq ρ hr]
      exact initFold_safe_inv hQ l (fun yt h => hl yt (List.mem_cons_of_mem _ h)) _
        (hQ _ _ _ (hl y List.mem_cons_self) hs)⟩⟩

/-- **The call programs of the intermediate game and of the result**: simulated from a memory of
the invariant and its image with the table emptied, every outcome satisfying the invariant. -/
theorem Pkg.callProg_tblB (TS : S.Typed) (hY : Y.Laws) {G : Game S I}
    (hok : G.tblCheck t Y ins = true)
    {o : I.Orc} {ι : IdxEnv} {xs : List (Var × S.Ty)} {b : Body S (ImpSig.empty S)}
    (hdc : ((o, xs, b), ι.map Prod.fst) ∈ G.declCurs)
    (hι : InRange ρ G.replBound (ι.map Prod.fst) ι.vals) (hn : (ι.map Prod.fst).Nodup)
    (started : Bool) (vs : List (Val S)) (m : Mem S) (hinv : TblInv ρ G.replBound t ins m)
    (hfresh : ∀ z ∈ xs.map Prod.fst ++ b.defs, m.arr z ι.vals = none)
    (hbT : b.WellTyped G.tyEnv)
    (hs : Prog.Safe (memH ρ)
      (fun op s => (op.ReadsDefd s ∧ op.GetDefd s) ∧ s.1.WellTyped G.tyEnv) (fun _ _ => True)
      (G.callProg ρ started ι xs vs b) (m, [])) :
    Sim ρ (dropTbl t) id (G.callProg ρ started ι xs vs b)
      (G.callProg ρ started ι xs vs (b.rw (nodeB t))) (m, []) (dropTbl t m, []) ∧
    Prog.Safe (memH ρ) (fun _ _ => True) (fun _ s => TblInv ρ G.replBound t ins s.1)
      (G.callProg ρ started ι xs vs b) (m, []) := by
  obtain ⟨-, hX, -, hne, hsites, hinit, -, hdcs⟩ := Pkg.tblCheck_spec hok
  have hins : ∀ s ∈ ins, Exp.tyList G.tyEnv s.2.1 = (S.tblTy t).map some ∧
      s.2.2.length = (S.tblTy t).length ∧ ∀ x ∈ insX ins, Exp.occursList x s.2.1 = false :=
    fun s hs => ⟨(hsites s hs).2.2.1, (hsites s hs).1, (hsites s hs).2.2.2⟩
  obtain ⟨hargs, hbok⟩ := hdcs _ hdc
  have hTB := Body.sim_tblB ρ TS hY hins hX hne hι hn b
  have hab : ∀ a ∈ (xs.map Prod.fst).zip vs, a.1 ∉ insX ins := fun a ha => by
    obtain ⟨a', ha', he⟩ := List.mem_map.1 (List.of_mem_zip ha).1
    rw [← he]
    exact hargs a' ha'
  have hfr0 : ∀ x ∈ insX ins, x ∈ b.defs → m.arr x ι.vals = none :=
    fun x _ hx => hfresh x (List.mem_append_right _ hx)
  have hrest : ∀ (M : Mem S) (e : List (S.EvName × List (Val S))),
      TblInv ρ G.replBound t ins M → (∀ x ∈ insX ins, x ∈ b.defs → M.arr x ι.vals = none) →
      Prog.Safe (memH ρ) (fun op s => (op.ReadsDefd s ∧ op.GetDefd s) ∧ s.1.WellTyped G.tyEnv)
        (fun _ _ => True)
        (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip vs)) fun _ => b.lower ρ ι) (M, e) →
      Sim ρ (dropTbl t) id
        (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip vs)) fun _ => b.lower ρ ι)
        (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip vs)) fun _ =>
          (b.rw (nodeB t)).lower ρ ι) (M, e) (dropTbl t M, e) ∧
      Prog.Safe (memH ρ) (fun _ _ => True) (fun _ s => TblInv ρ G.replBound t ins s.1)
        (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip vs)) fun _ => b.lower ρ ι)
        (M, e) := by
    intro M e hM hfM hsM
    have h := hTB hbT hbok (M.write ι.vals ((xs.map Prod.fst).zip vs), e) _ (hM.write _ _ hab)
      (fresh_write hfM hab) (hsM.2 _ (.ret _))
    exact ⟨sim_write (by rw [← dropTbl_write]; exact h.1), trivial, fun r hr => by
      rw [memH_write_eq ρ hr]
      exact h.2⟩
  have hyX : ∀ y ∈ G.init.map Prod.fst, y ∉ insX ins := fun y hy => by
    obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
    exact hinit y' hy'
  have hQ : ∀ (M : Mem S) (y : Var) (v : Val S), y ∈ G.init.map Prod.fst →
      (TblInv ρ G.replBound t ins M ∧ ∀ x ∈ insX ins, x ∈ b.defs → M.arr x ι.vals = none) →
      (TblInv ρ G.replBound t ins (M.write [] [(y, v)]) ∧
        ∀ x ∈ insX ins, x ∈ b.defs → (M.write [] [(y, v)]).arr x ι.vals = none) :=
    fun M y v hy h => by
      have hb : ∀ c ∈ [(y, v)], c.1 ∉ insX ins := fun c hc => by
        rw [List.mem_singleton] at hc
        subst hc
        exact hyX y hy
      exact ⟨h.1.write _ _ hb, fresh_write h.2 hb⟩
  cases started
  · simp only [Pkg.callProg, Pkg.initProg, Bool.false_eq_true, ↓reduceIte] at hs ⊢
    refine ⟨sim_initFold (G.init.map Prod.fst) _
      (Rel := fun ML MR => MR = dropTbl t ML ∧ TblInv ρ G.replBound t ins ML ∧
        ∀ x ∈ insX ins, x ∈ b.defs → ML.arr x ι.vals = none)
      (fun ML MR y v hy h => ⟨by rw [h.1, dropTbl_write], hQ ML y v hy h.2⟩)
      (fun ML MR e h hsafe => by
        obtain ⟨rfl, h₂, h₃⟩ := h
        exact (hrest ML e h₂ h₃ hsafe).1)
      G.init m (dropTbl t m) [] (fun xt h => List.mem_map_of_mem h) ⟨rfl, hinv, hfr0⟩ hs, ?_⟩
    exact Prog.Safe.bind_pre _ _ _
      (initFold_safe_inv ρ (Q := fun M => TblInv ρ G.replBound t ins M ∧
        ∀ x ∈ insX ins, x ∈ b.defs → M.arr x ι.vals = none) hQ G.init
        (fun xt h => List.mem_map_of_mem h) _ ⟨hinv, hfr0⟩) hs
      fun _ s' hmid hs' => (hrest s'.1 s'.2 hmid.1 hmid.2 hs').2
  · exact hrest m [] hinv hfr0 hs

/-- **The invariant over the calls of the intermediate game**: a call from a memory of the
invariant where the arrays of the sites the body defines are undefined at the indices of the
call ends at a memory of the invariant. -/
theorem Pkg.callProg_tblInv (TS : S.Typed) (hY : Y.Laws) {G : Game S I}
    (hok : G.tblCheck t Y ins = true)
    {o : I.Orc} {ι : IdxEnv} {xs : List (Var × S.Ty)} {b : Body S (ImpSig.empty S)}
    (hdc : ((o, xs, b), ι.map Prod.fst) ∈ G.declCurs)
    (hι : InRange ρ G.replBound (ι.map Prod.fst) ι.vals) (hn : (ι.map Prod.fst).Nodup)
    (started : Bool) (vs : List (Val S)) (m : Mem S) (hinv : TblInv ρ G.replBound t ins m)
    (hfresh : ∀ z ∈ xs.map Prod.fst ++ b.defs, m.arr z ι.vals = none)
    (hbT : b.WellTyped G.tyEnv)
    (hs : Prog.Safe (memH ρ)
      (fun op s => (op.ReadsDefd s ∧ op.GetDefd s) ∧ s.1.WellTyped G.tyEnv) (fun _ _ => True)
      (G.callProg ρ started ι xs vs b) (m, [])) :
    Prog.Safe (memH ρ) (fun _ _ => True) (fun _ s => TblInv ρ G.replBound t ins s.1)
      (G.callProg ρ started ι xs vs b) (m, []) :=
  (Pkg.callProg_tblB ρ TS hY hok hdc hι hn started vs m hinv hfresh hbT hs).2

/-- **The call programs of the intermediate game and of the result are simulated** from a memory
of the invariant and its image with the table emptied. -/
theorem Pkg.sim_callProg_tblB (TS : S.Typed) (hY : Y.Laws) {G : Game S I}
    (hok : G.tblCheck t Y ins = true)
    {o : I.Orc} {ι : IdxEnv} {xs : List (Var × S.Ty)} {b : Body S (ImpSig.empty S)}
    (hdc : ((o, xs, b), ι.map Prod.fst) ∈ G.declCurs)
    (hι : InRange ρ G.replBound (ι.map Prod.fst) ι.vals) (hn : (ι.map Prod.fst).Nodup)
    (started : Bool) (vs : List (Val S)) (m : Mem S) (hinv : TblInv ρ G.replBound t ins m)
    (hfresh : ∀ z ∈ xs.map Prod.fst ++ b.defs, m.arr z ι.vals = none)
    (hbT : b.WellTyped G.tyEnv)
    (hs : Prog.Safe (memH ρ)
      (fun op s => (op.ReadsDefd s ∧ op.GetDefd s) ∧ s.1.WellTyped G.tyEnv) (fun _ _ => True)
      (G.callProg ρ started ι xs vs b) (m, [])) :
    Sim ρ (dropTbl t) id (G.callProg ρ started ι xs vs b)
      (G.callProg ρ started ι xs vs (b.rw (nodeB t))) (m, []) (dropTbl t m, []) :=
  (Pkg.callProg_tblB ρ TS hY hok hdc hι hn started vs m hinv hfresh hbT hs).1

/-- **The intermediate game realizes the result.** A well-formed game passing `Pkg.tblCheck`,
with sized, typed arguments and prefix-free indices, and the game with its bodies mapped by
`nodeB t` realize each other with bound `0`. -/
theorem Pkg.realizes_tblB (TS : S.Typed) (hY : Y.Laws) {G : Game S I} (hG : G.WF)
    (henc : enc.ArgsSized G) (hencT : enc.ArgsTyped G) (hpf : enc.IdxPrefixFree)
    (hok : G.tblCheck t Y ins = true) :
    Realizes (G.game ρ enc).sys ((G.mapBody (Body.rw (nodeB t))).game ρ enc).sys
      fun _ _ => 0 := by
  obtain ⟨hr, -, hcells, -, -, -, -⟩ := Pkg.tblCheck_spec hok
  have hImp := ImpSig.wellSized_empty (S := S)
  have hT := Pkg.wellTyped_of_wf hG
  refine Pkg.realizes_mapBody_conf ρ enc G _ (dropTbl t)
    (fun c => G.ConfInv ρ enc c ∧ G.DenArrInv c.st.1 ∧ c.st.1.mem.WellTyped G.tyEnv ∧
      TblInv ρ G.replBound t ins c.st.1.mem ∧ AvailIn ρ G.replBound c.st.1.avail)
    ⟨G.confInv_init, G.denArrInv_initSt,
      Pkg.initMem_wellTyped TS hG hT (by simp [hcells]), ?_, ?_⟩ (dropTbl_initMem t G)
    (fun c _ o ĩ vs => G.guardOk_dropTbl ρ t _ _ o ĩ vs) (fun c a hc hb r hr' => ?_)
    fun c a ι xs b hc hb hi => ?_
  · exact ⟨fun e he => by simp [CvGame.sys, Pkg.den, Pkg.initSt, Pkg.initMem] at he,
      fun s _ w x _ hd => by simp [CvGame.sys, Pkg.den, Pkg.initSt, Pkg.initMem] at hd⟩
  · intro s π ι h
    simp only [CvGame.sys, Pkg.den, Pkg.initSt] at h
    split_ifs at h
    cases h
    exact .nil
  · obtain ⟨o, i, a'⟩ := a
    have hb' := hb
    simp only [CvGame.blocked, Bool.or_eq_false_iff, Bool.not_eq_false'] at hb'
    obtain ⟨⟨⟨-, hu⟩, -⟩, -⟩ := hb'
    obtain ⟨y, hy, hst⟩ := Pkg.ans_st_of_mem ρ enc hr'
    refine ⟨Pkg.confInv_step hG henc hpf hc.1 _ hb hr',
      Pkg.denArrInv_step hG henc hpf hc.1 hc.2.1 _ hb hr', ?_, ?_⟩
    · rw [hst]
      exact Pkg.den_wellTyped ρ TS hG hT hImp ImpSig.empty_typed henc hencT hc.1.den hc.2.1
        hc.2.2.1 o i a' y hy
    · rw [hst]
      rcases Pkg.den_body_returns ρ enc hy with h | ⟨ι, xs, b, hi, out, s', hx, he⟩
      · rw [h]
        exact hc.2.2.2
      · have hιr := Pkg.inst?_inRange ρ hr hc.2.2.2.2 hi
        obtain ⟨-, hn, hdec, -⟩ := Pkg.inst?_entry ρ hG hc.1.den hi
        have htbl := Prog.returns_of_safe _ _ (Pkg.callProg_tblInv ρ TS hY hok
          (Pkg.inst?_declCurs ρ hc.1.den hi) hιr hn c.st.1.started (enc.arg o a') c.st.1.mem
          hc.2.2.2.1 (hc.1.fresh_inst hG hpf hu hi) (hT.decl _ hdec).2
          (Pkg.callProg_safeWT ρ enc TS hG henc hencT hc.1.den hc.2.1 hc.2.2.1 a' hi)) hx
        rw [he]
        refine ⟨htbl, fun s π ι' h => ?_⟩
        rcases hout : out.2 with _ | n
        · simp only [DenSt.after, hout] at h
          exact hc.2.2.2.2 _ _ _ h
        · simp only [DenSt.after, hout] at h
          by_cases hs : s = some n
          · subst hs
            rw [Function.update_self] at h
            by_cases hπ : π = ι.vals
            · subst hπ
              rw [Function.update_self, Option.some.injEq] at h
              subst h
              exact hιr
            · rw [Function.update_of_ne hπ] at h
              exact hc.2.2.2.2 _ _ _ h
          · rw [Function.update_of_ne hs] at h
            exact hc.2.2.2.2 _ _ _ h
  · obtain ⟨o, i, a'⟩ := a
    have hb' := hb
    simp only [CvGame.blocked, Bool.or_eq_false_iff, Bool.not_eq_false'] at hb'
    obtain ⟨⟨⟨-, hu⟩, -⟩, -⟩ := hb'
    obtain ⟨-, hn, hdec, -⟩ := Pkg.inst?_entry ρ hG hc.1.den hi
    exact Pkg.sim_callProg_tblB ρ TS hY hok (Pkg.inst?_declCurs ρ hc.1.den hi)
      (Pkg.inst?_inRange ρ hr hc.2.2.2.2 hi) hn c.st.1.started (enc.arg o a') c.st.1.mem
      hc.2.2.2.1 (hc.1.fresh_inst hG hpf hu hi) (hT.decl _ hdec).2
      (Pkg.callProg_safeWT ρ enc TS hG henc hencT hc.1.den hc.2.1 hc.2.2.1 a' hi)

/-- **Soundness of `expandTable`.** In a game with sized, typed arguments and prefix-free
indices, under a typed interpretation and the laws of the symbols, the game and the game
`expandTable t Y X U` returns are indistinguishable with bound `0`; the pass checks the
well-formedness of its intermediate game itself. -/
theorem expandTable_sound (TS : S.Typed) (hY : Y.Laws) {X U : List (List Var)} {G G' : Game S I}
    (henc : enc.ArgsSized G) (hencT : enc.ArgsTyped G) (hpf : enc.IdxPrefixFree)
    (h : expandTable t Y X U G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  obtain ⟨gq, -, hd, hfr, hw, hc, rfl⟩ := expandTable_spec h
  have hsm : enc.ArgsSized (G.tblMid t X gq) := ExportEnc.argsSized_mapBody _ henc
  have h1 := dropDead_sound ρ enc X.flatten (ExportEnc.argsSized_mapBody _ hsm) hd
  have h2 := realizes_bindSame_inv ρ enc rfl hfr
  have h3 := Pkg.realizes_tblB ρ enc TS hY (Pkg.wfB_sound _ hw) hsm
    (ExportEnc.argsTyped_mapBody enc _ hencT) hpf hc
  have h4 := ((UCCoupling.realizes_symm h1).trans h2).trans h3
  simpa using h4

end Sound

/-! ## The certified pass and the step -/

/-- The certified pass of `expandTable t Y X U`: hypothesis the sized and typed encoded arguments,
the prefix-free indices, a typed interpretation and the laws of the symbols, bound `0`
(`expandTable_sound`). -/
def PassCert.expandTable (t : S.TblName) (Y : TblSyms S) (X U : List (List Var)) :
    PassCert S I where
  pass := GameLang.expandTable t Y X U
  Hyp _ enc G := enc.ArgsSized G ∧ enc.IdxPrefixFree ∧ enc.ArgsTyped G ∧ Nonempty S.Typed ∧
    Y.Laws
  bound _ _ _ _ _ := 0
  sound ρ enc _ _ _ hH h :=
    expandTable_sound ρ enc hH.2.2.2.1.some hH.2.2.2.2 hH.1 hH.2.2.1 hH.2.1 h

namespace Step

variable {Sd : Exp S → Exp S → PathFacts S → Prop}

/-- **The step `expandTable t Y X U`**: CryptoVerif's `expand get, insert` of the table `t`. -/
def expandTable (t : S.TblName) (Y : TblSyms S) (X U : List (List Var)) : Step S I Sd :=
  .cert (.expandTable t Y X U)

/-- The checker at the step `expandTable`: the unfolding of `Step.run` at the step. -/
theorem expandTable_run (t : S.TblName) (Y : TblSyms S) (X U : List (List Var)) (G : Game S I) :
    (expandTable (Sd := Sd) t Y X U).run G =
      (GameLang.expandTable t Y X U G).bind fun G' => if G'.wfB then some G' else none :=
  rfl

/-- The bound of the step `expandTable` is `0`: the unfolding of `Step.bound` at the step. -/
theorem expandTable_bound (ρ : ParamVal) (enc : ExportEnc S I) (t : S.TblName) (Y : TblSyms S)
    (X U : List (List Var)) (G : Game S I) :
    (expandTable (Sd := Sd) t Y X U).bound ρ enc G = fun _ _ => 0 :=
  rfl

end Step

/-! ## Along a signature map -/

section MapSig

variable {S' : CvSig} (m : CvSig.Map S S') {Imp' : ImpSig S'} (mi : ImpSig.Map m Imp Imp')
  {I' : CvIface} (mo : I.Orc → I'.Orc)

/-- The symbols of the expansion along a signature map. -/
def TblSyms.mapSig (Y : TblSyms S) : TblSyms S' where
  eqs := Y.eqs.map fun p => (m.ty p.1, m.fn p.2)
  andF := m.fn Y.andF
  trueC := Y.trueC.mapSig m

/-- An insert site along a signature map. -/
def InsSite.mapSig (s : InsSite S) : InsSite S' := (s.1, Exp.mapSigList m s.2.1, s.2.2)

/-- The key of a get site, its patterns and its condition, along a signature map. -/
def pcMap (pc : List (Pat S) × Exp S) : List (Pat S') × Exp S' :=
  (Pat.mapSigList m pc.1, pc.2.mapSig m)

/-- An entry of the branch conditions of the get sites along a signature map. -/
def gqMap (e : (List (Pat S) × Exp S) × FindQ S) : (List (Pat S') × Exp S') × FindQ S' :=
  (pcMap m e.1, e.2.map (FindBr.mapSig m))

/-- Lookup in a list whose keys are mapped injectively. -/
theorem lookup_map_of_injective {α β γ δ : Type*} [BEq α] [LawfulBEq α] [BEq γ] [LawfulBEq γ]
    {f : α → γ} (hf : Function.Injective f) (g : β → δ) (l : List (α × β)) (a : α) :
    (l.map fun p => (f p.1, g p.2)).lookup (f a) = (l.lookup a).map g := by
  induction l with
  | nil => rfl
  | cons p l ih => grind [List.lookup]

/-- `mapM` of the option monad over a mapped list. -/
theorem mapM_map_option {α β γ δ : Type*} {f : α → Option β} {g : γ → Option δ} {φ : α → γ}
    {ψ : β → δ} (h : ∀ a, g (φ a) = (f a).map ψ) :
    ∀ l : List α, (l.map φ).mapM g = (l.mapM f).map (List.map ψ)
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.mapM_cons, h, mapM_map_option h l]
    cases f a <;> cases l.mapM f <;> rfl

section Inj

variable {m mi}
variable (hinjB : Function.Injective (Body.mapSig m mi : Body S Imp → Body S' Imp'))
include hinjB

/-- Table names are mapped injectively when bodies are. -/
theorem tbl_injective_of_body : Function.Injective m.tbl := fun a b h => by
  have := @hinjB (.insert a [] .yield) (.insert b [] .yield) (by simp [Body.mapSig, h])
  simpa using this

/-- Keys of get sites are mapped injectively when bodies are. -/
theorem pcMap_injective_of_body (t : S.TblName) : Function.Injective (pcMap (S := S) m) :=
  fun a b h => by
    simp only [pcMap, Prod.mk.injEq] at h
    have := @hinjB (.get t a.1 a.2 .yield .yield) (.get t b.1 b.2 .yield .yield)
      (by simp [Body.mapSig, h.1, h.2])
    simp only [Body.get.injEq] at this
    exact Prod.ext this.2.1 this.2.2.1

/-- Branches are mapped injectively when bodies are. -/
theorem branches_injective_of_body :
    Function.Injective (Branches.mapSig m mi : Branches S Imp → Branches S' Imp') :=
  fun a b h => by
    have := @hinjB (.find a .yield) (.find b .yield) (by simp [Body.mapSig, h])
    simpa using this

end Inj

/-- The right-nested conjunction along a signature map. -/
theorem TblSyms.conj_mapSig (Y : TblSyms S) : ∀ cs : List (Exp S),
    (Y.mapSig m).conj (cs.map (Exp.mapSig m)) = (Y.conj cs).mapSig m
  | [] => rfl
  | [_] => rfl
  | c :: c' :: cs => by
    have h1 : Y.conj (c :: c' :: cs) = .app Y.andF [c, Y.conj (c' :: cs)] := rfl
    have h2 : (Y.mapSig m).conj ((c :: c' :: cs).map (Exp.mapSig m)) =
        .app (m.fn Y.andF) [c.mapSig m, (Y.mapSig m).conj ((c' :: cs).map (Exp.mapSig m))] := rfl
    rw [h1, h2, TblSyms.conj_mapSig Y (c' :: cs)]
    rfl

/-- The equality tests of the patterns along a signature map. -/
theorem tblTests_mapSig (Y : TblSyms S) (ix : List (Exp S)) (ts : List S.Ty) :
    ∀ (xs : List Var) (ps : List (Pat S)),
      tblTests (Y.mapSig m) (Exp.mapSigList m ix) (ts.map m.ty) xs (Pat.mapSigList m ps) =
        (tblTests Y ix ts xs ps).map (List.map (Exp.mapSig m)) := by
  induction ts with
  | nil => intro xs ps; cases xs <;> cases ps <;> rfl
  | cons t ts ih =>
    intro xs ps
    cases xs with
    | nil => cases ps <;> rfl
    | cons x xs =>
      cases ps with
      | nil => rfl
      | cons p ps =>
        cases p
        case eq e =>
          have hl : (Y.mapSig m).eqs.lookup (m.ty t) = (Y.eqs.lookup t).map m.fn :=
            lookup_map_of_injective m.ty_inj m.fn Y.eqs t
          simp only [List.map_cons, Pat.mapSigList, Pat.mapSig, tblTests, ih, hl]
          cases Y.eqs.lookup t <;> cases tblTests Y ix ts xs ps <;> rfl
        all_goals rfl

/-- The branch condition of an insert site along a signature map. -/
theorem siteBr_mapSig (Y : TblSyms S) (B : RepIdx → Option ParamId) (ts : List S.Ty)
    (gc : List RepIdx) (ps : List (Pat S)) (c : Exp S) (cur : List RepIdx) (xs us : List Var) :
    siteBr (Y.mapSig m) B (ts.map m.ty) gc (Pat.mapSigList m ps) (c.mapSig m) cur xs us =
      (siteBr Y B ts gc ps c cur xs us).map (FindBr.mapSig m) := by
  rw [siteBr, siteBr]
  by_cases hl : us.length = cur.length
  · rw [ite_eq_left hl, ite_eq_left hl]
    cases cur.reverse.mapM B with
    | none => rfl
    | some bnds =>
      have hix : (us.reverse.map fun u => (Exp.var u (gc.map Exp.idx) : Exp S')) =
          Exp.mapSigList m (us.reverse.map fun u => (Exp.var u (gc.map Exp.idx) : Exp S)) := by
        simp [Exp.mapSigList_eq_map, Exp.mapSig]
      simp only
      rw [hix, tblTests_mapSig]
      cases tblTests Y _ ts xs ps with
      | none => rfl
      | some es =>
        simp only [Option.map_some, FindBr.mapSig, Facts.mapSig, List.map_map, Function.comp_def,
          mapFact, Option.some.injEq, Prod.mk.injEq, true_and]
        rw [← TblSyms.conj_mapSig]
        by_cases hc : c = Y.trueC
        · simp [hc, TblSyms.mapSig]
        · have hc' : c.mapSig m ≠ Y.trueC.mapSig m := fun h => hc ((Exp.mapSig_eq_iff m _ _).1 h)
          simp [hc, hc', TblSyms.mapSig]
  · rw [ite_eq_right hl, ite_eq_right hl]
    rfl

/-- The branch conditions of the `find` of a get site along a signature map. -/
theorem getQ_mapSig (Y : TblSyms S) (B : RepIdx → Option ParamId) (ts : List S.Ty)
    (gc : List RepIdx) (ps : List (Pat S)) (c : Exp S) :
    ∀ (ins : List (InsSite S)) (us : List Var),
      getQ (Y.mapSig m) B (ts.map m.ty) gc (Pat.mapSigList m ps) (c.mapSig m)
          (ins.map (InsSite.mapSig m)) us =
        (getQ Y B ts gc ps c ins us).map (List.map (FindBr.mapSig m))
  | [], [] => rfl
  | [], _ :: _ => rfl
  | s :: ins, us => by
    simp only [List.map_cons, getQ, InsSite.mapSig, siteBr_mapSig,
      getQ_mapSig Y B ts gc ps c ins]
    cases siteBr Y B ts gc ps c s.1 s.2.2 (us.take s.1.length) <;>
      cases getQ Y B ts gc ps c ins (us.drop s.1.length) <;> rfl

/-- The branches of `Branches.ofQuery` along a signature map. -/
theorem Branches.ofQuery_mapSig (k : Body S Imp) : ∀ q : FindQ S,
    (Branches.ofQuery k q).mapSig m mi = Branches.ofQuery (k.mapSig m mi) (q.map (FindBr.mapSig m))
  | [] => rfl
  | br :: q => by
    simp only [Branches.ofQuery, Branches.mapSig, List.map_cons, FindBr.mapSig,
      Branches.ofQuery_mapSig k q]

/-- The chain of assignments along a signature map. -/
theorem chain_mapSig (xs : List Var) : ∀ (ms : List (Exp S)) (k : Body S Imp),
    (chain xs ms k).mapSig m mi = chain xs (Exp.mapSigList m ms) (k.mapSig m mi) := by
  induction xs with
  | nil => intro ms k; rfl
  | cons x xs ih =>
    intro ms k
    cases ms with
    | nil => rfl
    | cons e ms =>
      change Body.assign x (e.mapSig m) ((chain xs ms k).mapSig m mi) =
        Body.assign x (e.mapSig m) (chain xs (Exp.mapSigList m ms) (k.mapSig m mi))
      rw [ih]

/-- The chain at the head of a body along a signature map. -/
theorem unchain_mapSig (xs : List Var) : ∀ (ms : List (Exp S)) (k : Body S Imp),
    unchain xs (Exp.mapSigList m ms) (k.mapSig m mi) =
      (unchain xs ms k).map (Body.mapSig m mi) := by
  induction xs with
  | nil => intro ms k; cases ms <;> rfl
  | cons x xs ih =>
    intro ms k
    cases ms with
    | nil => rfl
    | cons e ms =>
      cases k
      case assign y e' k =>
        simp only [Exp.mapSigList, Body.mapSig, unchain, Exp.mapSig_eq_iff, ih]
        split_ifs <;> rfl
      all_goals rfl

section Sites

variable {m}

mutual

/-- The inserted terms of a body along a signature map injective on table names. -/
theorem Body.insertsOf_mapSig (ht : Function.Injective m.tbl) (t : S.TblName) :
    ∀ b : Body S Imp, (b.mapSig m mi).insertsOf (m.tbl t) = (b.insertsOf t).map (Exp.mapSigList m)
  | .ret .. | .yield | .abort _ => rfl
  | .insert t' ms k => by
    simp only [Body.mapSig, Body.insertsOf, ht.eq_iff, Body.insertsOf_mapSig ht t k,
      List.map_append]
    split_ifs <;> rfl
  | .sample _ _ k | .assign _ _ k | .setCell _ _ k | .event _ _ k | .call _ _ _ k => by
    simp only [Body.mapSig, Body.insertsOf, Body.insertsOf_mapSig ht t k]
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.insertsOf, Body.insertsOf_mapSig ht t k₁,
      Body.insertsOf_mapSig ht t k₂, List.map_append]
  | .find bs k => by
    simp only [Body.mapSig, Body.insertsOf, Branches.insertsOf_mapSig ht t bs,
      Body.insertsOf_mapSig ht t k, List.map_append]

/-- `Body.insertsOf_mapSig` in the branches of a `find`. -/
theorem Branches.insertsOf_mapSig (ht : Function.Injective m.tbl) (t : S.TblName) :
    ∀ bs : Branches S Imp,
    Branches.insertsOf (m.tbl t) (bs.mapSig m mi) = (Branches.insertsOf t bs).map (Exp.mapSigList m)
  | .nil => rfl
  | .cons _ _ _ k rest => by
    simp only [Branches.mapSig, Branches.insertsOf, Body.insertsOf_mapSig ht t k,
      Branches.insertsOf_mapSig ht t rest, List.map_append]

end

mutual

/-- The patterns and conditions of the `get`s of a body along a signature map injective on table
names. -/
theorem Body.getsOf_mapSig (ht : Function.Injective m.tbl) (t : S.TblName) :
    ∀ b : Body S Imp, (b.mapSig m mi).getsOf (m.tbl t) = (b.getsOf t).map (pcMap m)
  | .ret .. | .yield | .abort _ => rfl
  | .get t' _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.getsOf, ht.eq_iff, Body.getsOf_mapSig ht t k₁,
      Body.getsOf_mapSig ht t k₂, List.map_append]
    split_ifs <;> rfl
  | .sample _ _ k | .assign _ _ k | .setCell _ _ k | .event _ _ k | .call _ _ _ k
  | .insert _ _ k => by
    simp only [Body.mapSig, Body.getsOf, Body.getsOf_mapSig ht t k]
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .hybrid _ _ k₁ k₂ => by
    simp only [Body.mapSig, Body.getsOf, Body.getsOf_mapSig ht t k₁, Body.getsOf_mapSig ht t k₂,
      List.map_append]
  | .find bs k => by
    simp only [Body.mapSig, Body.getsOf, Branches.getsOf_mapSig ht t bs,
      Body.getsOf_mapSig ht t k, List.map_append]

/-- `Body.getsOf_mapSig` in the branches of a `find`. -/
theorem Branches.getsOf_mapSig (ht : Function.Injective m.tbl) (t : S.TblName) :
    ∀ bs : Branches S Imp,
    Branches.getsOf (m.tbl t) (bs.mapSig m mi) = (Branches.getsOf t bs).map (pcMap m)
  | .nil => rfl
  | .cons _ _ _ k rest => by
    simp only [Branches.mapSig, Branches.getsOf, Body.getsOf_mapSig ht t k,
      Branches.getsOf_mapSig ht t rest, List.map_append]

end

/-- The insert sites of a package along a signature map injective on table names. -/
theorem Pkg.insSites_mapSig (ht : Function.Injective m.tbl) (t : S.TblName) (P : Pkg S Imp I) :
    (P.mapSig m mi mo).insSites (m.tbl t) =
      (P.insSites t).map fun s => (s.1, Exp.mapSigList m s.2) := by
  simp only [Pkg.insSites, Pkg.declCurs_mapSig, List.flatMap_map, List.map_flatMap, mapDecl,
    Body.insertsOf_mapSig mi ht t, List.map_map, Function.comp_def]

/-- The get sites of a package along a signature map injective on table names. -/
theorem Pkg.getSites_mapSig (ht : Function.Injective m.tbl) (t : S.TblName) (P : Pkg S Imp I) :
    (P.mapSig m mi mo).getSites (m.tbl t) =
      (P.getSites t).map fun s => (s.1, pcMap m s.2) := by
  simp only [Pkg.getSites, Pkg.declCurs_mapSig, List.flatMap_map, List.map_flatMap, mapDecl,
    Body.getsOf_mapSig mi ht t, List.map_map, Function.comp_def]

/-- The insert sites with their arrays along a signature map injective on table names. -/
theorem Pkg.insOf_mapSig (ht : Function.Injective m.tbl) (t : S.TblName) (X : List (List Var))
    (P : Pkg S Imp I) :
    (P.mapSig m mi mo).insOf (m.tbl t) X = (P.insOf t X).map (InsSite.mapSig m) := by
  simp only [Pkg.insOf, Pkg.insSites_mapSig mi mo ht t, List.zip_map_left, List.map_map,
    Function.comp_def, InsSite.mapSig, Prod.map, id]

end Sites

/-- The replication indices of an oracle set along a signature map. -/
theorem OSet.repls_mapSig : ∀ Q : OSet S Imp I, (Q.mapSig m mi mo).repls = Q.repls
  | .nil => rfl
  | .par Q₁ Q₂ => by simp only [OSet.mapSig, OSet.repls, OSet.repls_mapSig Q₁, OSet.repls_mapSig Q₂]
  | .repl _ _ Q => by simp only [OSet.mapSig, OSet.repls, OSet.repls_mapSig Q]
  | .decl .. => rfl

/-- The bounds of the replication indices along a signature map. -/
theorem Pkg.replBound_mapSig (P : Pkg S Imp I) : (P.mapSig m mi mo).replBound = P.replBound := by
  have h : (P.mapSig m mi mo).repls = P.repls := by
    simp only [Pkg.repls, Pkg.mapSig, List.flatMap_map, OSet.repls_mapSig]
  funext i
  simp only [Pkg.replBound, h]

/-- The check of the bounds along a signature map. -/
theorem Pkg.replsOk_mapSig (P : Pkg S Imp I) : (P.mapSig m mi mo).replsOk = P.replsOk := by
  have h : (P.mapSig m mi mo).repls = P.repls := by
    simp only [Pkg.repls, Pkg.mapSig, List.flatMap_map, OSet.repls_mapSig]
  simp only [Pkg.replsOk, h, Pkg.replBound_mapSig]

/-- The branch conditions of the get sites along a signature map injective on table names. -/
theorem Pkg.getQs_mapSig (ht : Function.Injective m.tbl) (t : S.TblName) (Y : TblSyms S)
    (X U : List (List Var)) (P : Pkg S Imp I) :
    (P.mapSig m mi mo).getQs (m.tbl t) (Y.mapSig m) X U =
      (P.getQs t Y X U).map (List.map (gqMap m)) := by
  unfold Pkg.getQs
  rw [Pkg.getSites_mapSig mi mo ht t, List.zip_map_left]
  refine mapM_map_option (fun p => ?_) _
  simp only [Prod.map, id, Pkg.replBound_mapSig, m.tblTy_tbl, Pkg.insOf_mapSig mi mo ht t, pcMap,
    getQ_mapSig, Option.map_map]
  rfl

/-- A list of patterns along a signature map is the map of its patterns. -/
theorem Pat.mapSigList_eq_map : ∀ ps : List (Pat S), Pat.mapSigList m ps = ps.map (Pat.mapSig m)
  | [] => rfl
  | p :: ps => by simp only [Pat.mapSigList, List.map_cons, Pat.mapSigList_eq_map ps]

/-- The index variables of branch conditions along a signature map. -/
theorem FindQ.vars_mapSig (q : FindQ S) : FindQ.vars (q.map (FindBr.mapSig m)) = q.vars := by
  simp only [FindQ.vars, List.flatMap_map, FindBr.mapSig]

/-- The node map of the result along a signature map injective on table names. -/
theorem nodeB_mapSig {m} (ht : Function.Injective m.tbl) (mi : ImpSig.Map m Imp Imp')
    (t : S.TblName) (b : Body S Imp) :
    nodeB (m.tbl t) (b.mapSig m mi) = (nodeB t b).map (Body.mapSig m mi) := by
  cases b
  case insert t' ms k =>
    simp only [Body.mapSig, nodeB, ht.eq_iff]
    split_ifs <;> rfl
  case get t' ps c kT kE =>
    cases kT
    case find bs k =>
      simp only [Body.mapSig, nodeB, ht.eq_iff]
      split_ifs <;> rfl
    all_goals rfl
  all_goals rfl

section Inj

variable {m mi}
variable (hinjB : Function.Injective (Body.mapSig m mi : Body S Imp → Body S' Imp'))
include hinjB

/-- Branch conditions are mapped injectively when bodies are. -/
theorem findQ_injective_of_body :
    Function.Injective (List.map (FindBr.mapSig m) : FindQ S → FindQ S') := fun a b h => by
  have h' : (Branches.ofQuery (.yield : Body S Imp) a).mapSig m mi =
      (Branches.ofQuery (.yield : Body S Imp) b).mapSig m mi := by
    rw [Branches.ofQuery_mapSig, Branches.ofQuery_mapSig, h]
  have := congrArg Branches.query (branches_injective_of_body hinjB h')
  rwa [Branches.query_ofQuery, Branches.query_ofQuery] at this

/-- The check of equal continuations along a signature map injective on bodies. -/
theorem Branches.sameCont_mapSig (X : List Var) (k : Body S Imp) :
    ∀ bs : Branches S Imp, (bs.mapSig m mi).sameCont X (k.mapSig m mi) = bs.sameCont X k
  | .nil => rfl
  | .cons _ _ _ _ rest => by
    simp only [Branches.mapSig, Branches.sameCont, hinjB.eq_iff,
      Branches.sameCont_mapSig X k rest]

/-- The inverse node map of `insertFind` along a signature map injective on bodies. -/
theorem bindSame_mapSig (X : List Var) (b : Body S Imp) :
    Body.bindSame X (b.mapSig m mi) = (Body.bindSame X b).map (Body.mapSig m mi) := by
  have hsc : ∀ (k : Body S Imp) (bs : Branches S Imp),
      (bs.mapSig m mi).sameCont X (k.mapSig m mi) = bs.sameCont X k :=
    Branches.sameCont_mapSig hinjB X
  cases b
  case find bs k =>
    simp only [Body.mapSig, Body.bindSame, hsc]
    split_ifs <;> rfl
  case letPat p e k₁ k₂ =>
    simp only [Body.mapSig, Body.bindSame, hinjB.eq_iff, Pat.vars_mapSig]
    split_ifs <;> rfl
  all_goals rfl

/-- The node map of the intermediate game along a signature map injective on bodies. -/
theorem midNode_mapSig (t : S.TblName) (iq : List (List (Exp S) × List Var))
    (gq : List ((List (Pat S) × Exp S) × FindQ S)) (b : Body S Imp) :
    midNode (m.tbl t) (iq.map fun p => (Exp.mapSigList m p.1, p.2)) (gq.map (gqMap m))
        (b.mapSig m mi) = (midNode t iq gq b).map (Body.mapSig m mi) := by
  have ht := tbl_injective_of_body hinjB
  cases b
  case insert t' ms k =>
    simp only [Body.mapSig, midNode, ht.eq_iff]
    split_ifs with h
    · subst h
      have hl := lookup_map_of_injective (fun a b h => Exp.mapSigList_inj m a b h) id iq ms
      simp only [id, Option.map_id_fun] at hl
      rw [hl]
      cases iq.lookup ms <;> simp [chain_mapSig, Body.mapSig]
    · rfl
  case get t' ps c kT kE =>
    simp only [Body.mapSig, midNode, ht.eq_iff]
    split_ifs with h
    · subst t'
      have hl := lookup_map_of_injective (pcMap_injective_of_body hinjB t)
        (List.map (FindBr.mapSig m)) gq (ps, c)
      rw [show gq.map (gqMap m) = gq.map (fun p => (pcMap m p.1, p.2.map (FindBr.mapSig m)))
        from rfl, show (Pat.mapSigList m ps, c.mapSig m) = pcMap m (ps, c) from rfl, hl]
      cases gq.lookup (ps, c) <;>
        simp [insFind, Body.mapSig, Branches.ofQuery_mapSig]
    · rfl
  all_goals rfl

end Inj

/-- The freshness of a variable along a signature map. -/
theorem Pkg.freshB_mapSig (z : Var) (P : Pkg S Imp I) :
    (P.mapSig m mi mo).freshB z = P.freshB z := by
  have hI : ((P.mapSig m mi mo).init.map Prod.fst) = P.init.map Prod.fst := by
    simp only [Pkg.mapSig, List.map_map, Function.comp_def, mapTyPair]
  unfold Pkg.freshB
  rw [hI, Pkg.allDecl_mapSig m mi mo
    (fun xs b g => !(xs.map Prod.fst).contains z && !b.occurs z && !b.defs.contains z &&
      !Exp.occursList z g)
    (fun xs b g => !(xs.map Prod.fst).contains z && !b.occurs z && !b.defs.contains z &&
      !Exp.occursList z g) (fun xs b g => by
    simp only [List.map_map, Function.comp_def, mapTyPair, Body.occurs_mapSig, Body.defs_mapSig,
      Exp.occursList_mapSig]) P]

/-- Whether a pattern is an equality test, along a signature map. -/
theorem Pat.isEq_mapSig (p : Pat S) : (p.mapSig m).isEq = p.isEq := by
  cases p <;> rfl

/-- `Pat.eqFree` along a signature map. -/
theorem Pat.eqFree_mapSig (u : Var) (p : Pat S) : (p.mapSig m).eqFree u = p.eqFree u := by
  cases p <;> simp only [Pat.mapSig, Pat.eqFree, Exp.occurs_mapSig]

/-- Comparison of a mapped option with a mapped value, for an injective map. -/
theorem option_map_beq_some {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hf : Function.Injective f) (o : Option α) (a : α) :
    (o.map f == some (f a)) = (o == some a) := by
  cases o <;> simp [hf.eq_iff]

section Inj

variable {m mi}

mutual

/-- The check of the intermediate game at a body along a signature map injective on bodies. -/
theorem Body.tblOk_mapSig
    (hinjB : Function.Injective (Body.mapSig m mi : Body S Imp → Body S' Imp')) (t : S.TblName)
    (Y : TblSyms S) (B : RepIdx → Option ParamId)
    (ins : List (InsSite S)) (X : List Var) (cur : List RepIdx) :
    ∀ (b : Body S Imp) (al : List Var),
      (b.mapSig m mi).tblOk (m.tbl t) (Y.mapSig m) B (ins.map (InsSite.mapSig m)) X cur al =
        b.tblOk t Y B ins X cur al
  | .ret .., _ | .yield, _ | .abort _, _ => rfl
  | .sample _ _ k, _ | .setCell _ _ k, _ | .event _ _ k, _ | .call _ _ _ k, _ => by
    simp only [Body.mapSig, Body.tblOk, Body.tblOk_mapSig hinjB t Y B ins X cur k]
  | .assign _ _ k, _ => by
    simp only [Body.mapSig, Body.tblOk, Body.tblOk_mapSig hinjB t Y B ins X cur k]
  | .letPat _ _ k₁ k₂, _ => by
    simp only [Body.mapSig, Body.tblOk, Pat.vars_mapSig, Body.tblOk_mapSig hinjB t Y B ins X cur k₁,
      Body.tblOk_mapSig hinjB t Y B ins X cur k₂]
  | .ite _ k₁ k₂, _ | .hybrid _ _ k₁ k₂, _ => by
    simp only [Body.mapSig, Body.tblOk, Body.tblOk_mapSig hinjB t Y B ins X cur k₁,
      Body.tblOk_mapSig hinjB t Y B ins X cur k₂]
  | .find bs k, _ => by
    simp only [Body.mapSig, Body.tblOk, Branches.tblOk_mapSig hinjB t Y B ins X cur bs,
      Body.tblOk_mapSig hinjB t Y B ins X cur k]
  | .insert t' ms k, _ => by
    have ht := tbl_injective_of_body hinjB
    simp only [Body.mapSig, Body.tblOk, ht.eq_iff, Body.tblOk_mapSig hinjB t Y B ins X cur k]
    split_ifs with h
    · rw [List.find?_map]
      have hp : ((fun s : InsSite S' => s.1 == cur && s.2.1 == Exp.mapSigList m ms) ∘
          InsSite.mapSig m) = fun s => s.1 == cur && s.2.1 == ms := by
        funext s
        simp only [Function.comp_apply, InsSite.mapSig,
          beq_map_of_injective (fun a b h => Exp.mapSigList_inj m a b h)]
      rw [hp]
      cases ins.find? (fun s => s.1 == cur && s.2.1 == ms) with
      | none => rfl
      | some s =>
        simp only [Option.map_some, InsSite.mapSig, unchain_mapSig]
        cases unchain s.2.2 ms k <;> simp [Body.defs_mapSig]
    · rfl
  | .get t' ps c kT kE, _ => by
    have ht := tbl_injective_of_body hinjB
    have hps : (Pat.mapSigList m ps).all Pat.isEq = ps.all Pat.isEq := by
      simp only [Pat.mapSigList_eq_map, List.all_map, Function.comp_def, Pat.isEq_mapSig]
    simp only [Body.mapSig, Body.tblOk, Pat.varsList_mapSig, ht.eq_iff,
      Body.tblOk_mapSig hinjB t Y B ins X cur kT, Body.tblOk_mapSig hinjB t Y B ins X cur kE]
    split_ifs with h
    · subst t'
      rw [hps]
      cases kT
      case find bs k₁ =>
        simp only [Body.mapSig, Branches.query_mapSig, FindQ.vars_mapSig, m.tblTy_tbl,
          getQ_mapSig, ← Branches.ofQuery_mapSig,
          beq_map_of_injective (branches_injective_of_body hinjB),
          option_map_beq_some (findQ_injective_of_body hinjB), Exp.occurs_mapSig]
        simp only [Pat.mapSigList_eq_map, List.all_map, Function.comp_def, Pat.eqFree_mapSig]
      all_goals rfl
    · rfl

/-- `Body.tblOk_mapSig` in the branches of a `find`. -/
theorem Branches.tblOk_mapSig
    (hinjB : Function.Injective (Body.mapSig m mi : Body S Imp → Body S' Imp')) (t : S.TblName)
    (Y : TblSyms S) (B : RepIdx → Option ParamId) (ins : List (InsSite S)) (X : List Var)
    (cur : List RepIdx) :
    ∀ bs : Branches S Imp,
      Branches.tblOk (m.tbl t) (Y.mapSig m) B (ins.map (InsSite.mapSig m)) X cur
          (bs.mapSig m mi) = Branches.tblOk t Y B ins X cur bs
  | .nil => rfl
  | .cons _ _ _ k rest => by
    simp only [Branches.mapSig, Branches.tblOk, Body.tblOk_mapSig hinjB t Y B ins X cur k,
      Branches.tblOk_mapSig hinjB t Y B ins X cur rest]

end

variable (hinjB : Function.Injective (Body.mapSig m mi : Body S Imp → Body S' Imp'))
include hinjB

/-- The check of the intermediate game along a signature map injective on bodies. -/
theorem Pkg.tblCheck_mapSig (t : S.TblName) (Y : TblSyms S) (ins : List (InsSite S))
    (P : Pkg S Imp I) :
    (P.mapSig m mi mo).tblCheck (m.tbl t) (Y.mapSig m) (ins.map (InsSite.mapSig m)) =
      P.tblCheck t Y ins := by
  have hX : ((ins.map (InsSite.mapSig m)).flatMap fun s => s.2.2) = ins.flatMap fun s => s.2.2 := by
    simp only [List.flatMap_map, InsSite.mapSig]
  have hc : (P.mapSig m mi mo).cells.isEmpty = P.cells.isEmpty := by
    simp only [Pkg.mapSig, List.isEmpty_map]
  have hi : ∀ X : List Var, ((P.mapSig m mi mo).init.all fun y => !X.contains y.1) =
      P.init.all fun y => !X.contains y.1 := fun X => by
    simp only [Pkg.mapSig, List.all_map, mapTyPair, Function.comp_def]
  have hG : ∀ X : List Var,
      (P.mapSig m mi mo).allDecl (guardOffX X) = P.allDecl (guardOffX X) := fun X =>
    Pkg.allDecl_mapSig m mi mo _ _ (fun _ _ g => by
      simp only [guardOffX, Exp.mapSigList_eq_map, List.all_map, Function.comp_def,
        Exp.occurs_mapSig]) P
  unfold Pkg.tblCheck
  simp only [hX, hc, hi, hG, Pkg.replsOk_mapSig, m.tblTy_tbl, List.isEmpty_map, List.all_map,
    Function.comp_def, InsSite.mapSig, Exp.length_mapSigList, Pkg.tyEnv_mapSig,
    Exp.tyList_mapSig, m.map_some_map, m.listMap_beq, Exp.occursList_mapSig,
    Pkg.declCurs_mapSig, mapDecl, mapTyPair, Pkg.replBound_mapSig, List.length_map,
    Body.tblOk_mapSig hinjB]

/-- The intermediate game along a signature map injective on bodies. -/
theorem Pkg.tblMid_mapSig (t : S.TblName) (X : List (List Var))
    (gq : List ((List (Pat S) × Exp S) × FindQ S)) (P : Pkg S Imp I) :
    (P.mapSig m mi mo).tblMid (m.tbl t) X (gq.map (gqMap m)) =
      (P.tblMid t X gq).mapSig m mi mo := by
  have ht := tbl_injective_of_body hinjB
  have hiq : ((P.mapSig m mi mo).insOf (m.tbl t) X).map (fun s => (s.2.1, s.2.2)) =
      ((P.insOf t X).map fun s => (s.2.1, s.2.2)).map fun p => (Exp.mapSigList m p.1, p.2) := by
    rw [Pkg.insOf_mapSig mi mo ht t]
    simp only [List.map_map, Function.comp_def, InsSite.mapSig]
  unfold Pkg.tblMid
  rw [hiq]
  exact Pkg.mapBody_mapSig m mi mo _ _ (Body.rw_mapSig m mi (midNode_mapSig hinjB t _ gq)) P

/-- **`expandTable` along a signature map** injective on packages and on bodies. -/
theorem expandTable_mapSig
    (hinj : Function.Injective (Pkg.mapSig m mi mo : Pkg S Imp I → Pkg S' Imp' I'))
    (t : S.TblName) (Y : TblSyms S) (X U : List (List Var)) (P : Pkg S Imp I) :
    expandTable (m.tbl t) (Y.mapSig m) X U (P.mapSig m mi mo) =
      (expandTable t Y X U P).map (Pkg.mapSig m mi mo) := by
  have ht := tbl_injective_of_body hinjB
  unfold expandTable
  simp only [Pkg.insSites_mapSig mi mo ht t, Pkg.getSites_mapSig mi mo ht t, List.length_map,
    Pkg.getQs_mapSig m mi mo ht t]
  split_ifs with hlen
  · cases P.getQs t Y X U with
    | none => rfl
    | some gq =>
      simp only [Option.map_some]
      rw [Pkg.tblMid_mapSig mo hinjB t X gq P]
      have h1 : ((P.tblMid t X gq).mapSig m mi mo).mapBody (Body.rw (Body.bindSame U.flatten)) =
          ((P.tblMid t X gq).mapBody (Body.rw (Body.bindSame U.flatten))).mapSig m mi mo :=
        Pkg.mapBody_mapSig m mi mo _ _ (Body.rw_mapSig m mi (bindSame_mapSig hinjB _)) _
      have h2 : ((P.tblMid t X gq).mapSig m mi mo).mapBody (Body.rw (nodeB (m.tbl t))) =
          ((P.tblMid t X gq).mapBody (Body.rw (nodeB t))).mapSig m mi mo :=
        Pkg.mapBody_mapSig m mi mo _ _ (Body.rw_mapSig m mi (nodeB_mapSig ht mi t)) _
      have hd : ∀ G : Pkg S Imp I, (dropDead X.flatten G).map (Pkg.mapSig m mi mo) =
          some (P.mapSig m mi mo) ↔ dropDead X.flatten G = some P := fun G => by
        cases dropDead X.flatten G <;> simp [hinj.eq_iff]
      rw [h1, h2, dropDead_mapSig m mi mo hinj, Pkg.wfB_mapSig, Pkg.insOf_mapSig mi mo ht t,
        Pkg.tblCheck_mapSig mo hinjB]
      simp only [Pkg.freshB_mapSig, hd]
      split_ifs <;> rfl
  · rfl

end Inj

/-- **The step `expandTable` along a signature map** injective on games and on bodies, with the
table name and the symbols mapped. -/
theorem Step.mapsTo_expandTable {Sd : Exp S → Exp S → PathFacts S → Prop}
    {Sd' : Exp S' → Exp S' → PathFacts S' → Prop}
    (hinj : Function.Injective
      (Pkg.mapSig m (ImpSig.Map.empty m) mo : Game S I → Game S' I'))
    (hinjB : Function.Injective
      (Body.mapSig m (ImpSig.Map.empty m) : Body S (ImpSig.empty S) → Body S' (ImpSig.empty S')))
    (t : S.TblName) (Y : TblSyms S) (X U : List (List Var)) :
    Step.MapsTo (Sd := Sd) (Sd' := Sd') m mo (Step.expandTable t Y X U)
      (Step.expandTable (m.tbl t) (Y.mapSig m) X U) :=
  Step.mapsTo_cert m mo fun G G' h => by
    have h' : GameLang.expandTable t Y X U G = some G' := h
    change GameLang.expandTable _ _ _ _ _ = _
    rw [expandTable_mapSig mo hinjB hinj, h']
    rfl

end MapSig

end CatCrypt.GameLang
