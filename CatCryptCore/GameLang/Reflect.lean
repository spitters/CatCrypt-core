/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Syntax

/-!
# Reading a Lean `do` block as an oracle body

The elaborator `gameBody% do …` reads a Lean `do` block of a fragment and produces the
corresponding `Body S Imp` of the game language, where `Body S Imp` is the expected type. The
block is read as syntax and never elaborated as a monadic program: its statements are the
statements of the game language, its terms are terms `Exp S`.

## Names

A name in the block is a Lean term that the elaborator elaborates and classifies by the head
of its declared type:

* a term of type `Var` is a variable, read as `Exp.var x []` and bound by `let x := …`,
  `let x ← …` and `find`;
* a term of type `RepIdx` is a replication index, read as `Exp.idx i`;
* a term of type `CellId` is a cell, read as `Exp.cell c` and written by `c := …`;
* a term whose type is `S.Fn` up to definitional unfolding is a function symbol, and a term
  whose type is `Imp.Op` is an imported oracle.

The identifiers `sample`, `defined`, `find`, `event`, `abort`, `yield` and `returnAt` are read
as the statements and terms below and are not elaborated.

## The fragment

| `do` element | `Body` |
|---|---|
| `let x ← sample t; k` | `.sample x t k` |
| `let x := m; k` | `.assign x m k`, the write of the array `x` at the current indices |
| `let x ← q m̃; k`, `let (x₁, …, xₖ) ← q m̃; k`, `q m̃; k` | `.call [x…] q [m̃] k` |
| `c := m; k` | `.setCell c m k` |
| `event e m₁ … mₙ; k` | `.event e [m…] k` |
| `if m then b₁ else b₀; k` | `.ite m (b₁; k) (b₀; k)` (without `else`, `b₀` is empty) |
| `if let some u := find n (defined x[ĩ] && m) then b₁ else b₀; k` | `.find` of one branch |
| `return m`, `return (m₁, …, mₙ)`, `return ()` | `.ret [m…] 0` |
| `returnAt s m₁ … mₙ` | `.ret [m…] s` |
| `yield` | `.yield` |
| `abort e` | `.abort e` |

The `find` row reads as `.find (.cons [(u, n)] [(x, ĩ)] m (b₁; k) .nil) (b₀; k)`; its condition
has any number of conjuncts `defined x[ĩ]` and exactly one other conjunct `m`. A `find` binds a
tuple `some (u₁, …, uₖ) := find (n₁, …, nₖ) …` of index variables with their
bounds. The terms are names, array reads `x[m₁]…[mₖ]` (read as `Exp.var x [m₁, …, mₖ]`),
`defined x[m₁]…[mₖ]` (read as `Exp.isDef`), and applications `f m₁ … mₙ` of a function
symbol `f` (read as `Exp.app f [m₁, …, mₙ]`). The continuation of an `if` is copied into both
branches. Any other element or term is rejected with an error at its position.

## Main results

* `gameBody%` — the elaborator.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Reflect

open Lean Meta Elab Term

meta section

/-- The signature and the imports of the body being read. -/
structure Ctx where
  /-- The signature `S`. -/
  sig : Expr
  /-- The imports `Imp`. -/
  imp : Expr

/-- The type `Exp S`. -/
def Ctx.expTy (c : Ctx) : Expr := mkApp (mkConst ``CatCrypt.GameLang.Exp) c.sig

/-- The type `S.Fn`. -/
def Ctx.fnTy (c : Ctx) : Expr := mkApp (mkConst ``CatCrypt.GameLang.CvSig.Fn) c.sig

/-- The type `Imp.Op`. -/
def Ctx.opTy (c : Ctx) : Expr := mkApp2 (mkConst ``CatCrypt.GameLang.ImpSig.Op) c.sig c.imp

/-- The type `Var`. -/
def varTy : Expr := mkConst ``CatCrypt.GameLang.Var

/-- An identifier read as a keyword of the fragment rather than elaborated. -/
def isKw (stx : Syntax) (kw : Name) : Bool := stx.isIdent && stx.getId == kw

/-- The keywords of the fragment. -/
def keywords : List Name :=
  [`sample, `defined, `find, `event, `abort, `yield, `returnAt]

/-- The kinds of names. -/
inductive NameKind where
  /-- A variable. -/
  | var
  /-- A replication index. -/
  | idx
  /-- A cell. -/
  | cell
  /-- A function symbol. -/
  | fn
  /-- An imported oracle. -/
  | op

/-- Elaborate a name and classify it by its type. -/
def readName (c : Ctx) (stx : Syntax) : TermElabM (Expr × NameKind) := do
  if keywords.any (isKw stx ·) then
    throwErrorAt stx "gameBody%: the keyword `{stx}` is not a term of the fragment"
  let e ← instantiateMVars (← elabTerm stx none)
  let ty ← instantiateMVars (← inferType e)
  if ty.isConstOf ``CatCrypt.GameLang.Var then return (e, .var)
  if ty.isConstOf ``CatCrypt.GameLang.RepIdx then return (e, .idx)
  if ty.isConstOf ``CatCrypt.GameLang.CellId then return (e, .cell)
  if ← isDefEq ty c.fnTy then return (e, .fn)
  if ← isDefEq ty c.opTy then return (e, .op)
  throwErrorAt stx m!"gameBody%: `{stx}` of type{indentExpr ty}\nis not a variable (`Var`), \
    a replication index (`RepIdx`), a cell (`CellId`), a function symbol or an imported oracle"

/-- Elaborate a name that must have the given kind. -/
def readNameOf (c : Ctx) (stx : Syntax) (k : NameKind) (what : String) : TermElabM Expr := do
  let (e, k') ← readName c stx
  match k, k' with
  | .var, .var | .idx, .idx | .cell, .cell | .fn, .fn | .op, .op => return e
  | _, _ => throwErrorAt stx "gameBody%: `{stx}` is not {what}"

/-- Split an array read `x[m₁]…[mₖ]` into the array and its index terms. -/
partial def splitRead (stx : Syntax) : TermElabM (Syntax × List Syntax) := do
  match stx with
  | `($a[$i]) => do
    let (x, ix) ← splitRead a
    return (x, ix ++ [i.raw])
  | `(($a)) => splitRead a
  | _ => return (stx, [])

/-- The term of a name of the given kind. -/
def nameExp (c : Ctx) (stx : Syntax) (e : Expr) : NameKind → TermElabM Expr
  | .var => do
    let nil ← mkListLit c.expTy []
    return mkApp3 (mkConst ``CatCrypt.GameLang.Exp.var) c.sig e nil
  | .idx => return mkApp2 (mkConst ``CatCrypt.GameLang.Exp.idx) c.sig e
  | .cell => return mkApp2 (mkConst ``CatCrypt.GameLang.Exp.cell) c.sig e
  | .fn => do
    let nil ← mkListLit c.expTy []
    return mkApp3 (mkConst ``CatCrypt.GameLang.Exp.app) c.sig e nil
  | .op => throwErrorAt stx "gameBody%: the imported oracle `{stx}` is not a term; \
      call it with `let x ← {stx} …`"

mutual

/-- Read a term of the fragment as an `Exp S`. -/
partial def readExp (c : Ctx) (stx : Syntax) : TermElabM Expr := do
  match stx with
  | `(($a)) => readExp c a
  | `($_[$_]) => do
    let (x, ix) ← splitRead stx
    let xe ← readNameOf c x .var "a variable"
    return mkApp3 (mkConst ``CatCrypt.GameLang.Exp.var) c.sig xe (← readExps c ix)
  | `($f:ident) => do
    let (e, k) ← readName c f
    nameExp c f e k
  | `($f $args*) => do
    if isKw f `defined then
      let #[a] := args | throwErrorAt stx "gameBody%: `defined` takes one array read"
      let (x, ix) ← splitRead a
      let xe ← readNameOf c x .var "a variable"
      return mkApp3 (mkConst ``CatCrypt.GameLang.Exp.isDef) c.sig xe (← readExps c ix)
    let fe ← readNameOf c f .fn "a function symbol"
    return mkApp3 (mkConst ``CatCrypt.GameLang.Exp.app) c.sig fe
      (← readExps c (args.map (·.raw)).toList)
  | _ => throwErrorAt stx "gameBody%: this term is outside the fragment (names, \
      array reads `x[m]`, `defined x[m]`, applications of function symbols)"

/-- Read a list of terms as a list literal of `Exp S`. -/
partial def readExps (c : Ctx) (stxs : List Syntax) : TermElabM Expr := do
  mkListLit c.expTy (← stxs.mapM (readExp c))

end

/-- The components of a tuple `(m₁, …, mₙ)`; `()` has none and any other term is one. -/
def tupleElems (stx : Syntax) : List Syntax :=
  match stx with
  | `(()) => []
  | `(($a, $as,*)) => a.raw :: as.getElems.toList.map (·.raw)
  | _ => [stx]

/-- The elements of a `do` sequence. -/
def doSeqElems (stx : Syntax) : List Syntax :=
  if stx.getKind == ``Lean.Parser.Term.doSeqBracketed then
    stx[1].getArgs.toList.map (·[0])
  else if stx.getKind == ``Lean.Parser.Term.doSeqIndent then
    stx[0].getArgs.toList.map (·[0])
  else []

/-- A pair `(a, b)` of the given types. -/
def mkPair (α β a b : Expr) : Expr :=
  mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) α β a b

/-- Split a conjunction `a && b && …` into its conjuncts. -/
partial def conjuncts (stx : Syntax) : List Syntax :=
  match stx with
  | `($a && $b) => conjuncts a ++ conjuncts b
  | `(($a)) => conjuncts a
  | _ => [stx]

/-- Fail at `stx` when a terminal element is followed by more elements. -/
def endsHere (stx : Syntax) (rest : List Syntax) : TermElabM Unit := do
  unless rest.isEmpty do
    throwErrorAt stx "gameBody%: this element ends the body, and elements follow it"

/-- `Body.ret ms s`. -/
def mkRet (c : Ctx) (ms : List Syntax) (s : Expr) : TermElabM Expr := do
  return mkApp4 (mkConst ``CatCrypt.GameLang.Body.ret) c.sig c.imp (← readExps c ms) s

mutual

/-- Read the elements of a `do` sequence as a `Body S Imp`. -/
partial def readBody (c : Ctx) (elems : List Syntax) : TermElabM Expr := do
  match elems with
  | [] => throwError "gameBody%: the body ends without `return`, `returnAt`, `yield`, \
      `abort` or a branch"
  | el :: rest =>
    if el.getKind == ``Lean.Parser.Term.doIf then
      return ← readIf c el rest
    match el with
    | `(doElem| let $x:ident ← $rhs:doElem) => do
      let `(doElem| $e:term) := rhs
        | throwErrorAt rhs "gameBody%: the right side of `←` is outside the fragment"
      let xe ← readNameOf c x .var "a variable"
      readArrow c e [xe] rest
    | `(doElem| let ($y, $ys,*) ← $rhs:doElem) => do
      let `(doElem| $e:term) := rhs
        | throwErrorAt rhs "gameBody%: the right side of `←` is outside the fragment"
      let xs ← (y.raw :: ys.getElems.toList.map (·.raw)).mapM
        (readNameOf c · .var "a variable")
      readArrow c e xs rest
    | `(doElem| let $x:ident := $m) => do
      let xe ← readNameOf c x .var "a variable"
      return mkApp5 (mkConst ``CatCrypt.GameLang.Body.assign) c.sig c.imp xe (← readExp c m)
        (← readBody c rest)
    | `(doElem| $x:ident := $m) => do
      let ce ← readNameOf c x .cell "a cell"
      return mkApp5 (mkConst ``CatCrypt.GameLang.Body.setCell) c.sig c.imp ce (← readExp c m)
        (← readBody c rest)
    | `(doElem| return $m) => do
      endsHere el rest
      mkRet c (tupleElems m) (mkNatLit 0)
    | `(doElem| $e:term) => readStmt c e rest
    | _ => throwErrorAt el "gameBody%: this element is outside the fragment"

/-- Read the right side of `let x̃ ← e` as a draw or a call. -/
partial def readArrow (c : Ctx) (e : Syntax) (xs : List Expr) (rest : List Syntax) :
    TermElabM Expr := do
  match e with
  | `($f $args*) => do
    if isKw f `sample then
      let (#[t], [x]) := (args, xs)
        | throwErrorAt e "gameBody%: `sample` takes one type and binds one variable"
      let te ← elabTermEnsuringType t (mkApp (mkConst ``CatCrypt.GameLang.CvSig.Ty) c.sig)
      return mkApp5 (mkConst ``CatCrypt.GameLang.Body.sample) c.sig c.imp x
        (← instantiateMVars te) (← readBody c rest)
    readCall c f (args.map (·.raw)).toList xs rest
  | `($f:ident) => readCall c f [] xs rest
  | _ => throwErrorAt e "gameBody%: the right side of `←` is outside the fragment \
      (`sample t`, a call of an imported oracle)"

/-- `Body.call xs q args rest`. -/
partial def readCall (c : Ctx) (q : Syntax) (args : List Syntax) (xs : List Expr)
    (rest : List Syntax) : TermElabM Expr := do
  let qe ← readNameOf c q .op "an imported oracle"
  return mkApp6 (mkConst ``CatCrypt.GameLang.Body.call) c.sig c.imp (← mkListLit varTy xs) qe
    (← readExps c args) (← readBody c rest)

/-- Read a term in statement position: `yield`, `abort e`, `returnAt s m̃`, `event e m̃`, or
a call whose results are discarded. -/
partial def readStmt (c : Ctx) (e : Syntax) (rest : List Syntax) : TermElabM Expr := do
  let (f, args) := match e with
    | `($f $args*) => (f.raw, (args.map (·.raw)).toList)
    | _ => (e, [])
  let evTy := mkApp (mkConst ``CatCrypt.GameLang.CvSig.EvName) c.sig
  if isKw f `yield then
    endsHere e rest
    unless args.isEmpty do throwErrorAt e "gameBody%: `yield` takes no argument"
    return mkApp2 (mkConst ``CatCrypt.GameLang.Body.yield) c.sig c.imp
  if isKw f `abort then
    endsHere e rest
    let [a] := args | throwErrorAt e "gameBody%: `abort` takes one event name"
    let ev ← instantiateMVars (← elabTermEnsuringType a evTy)
    return mkApp3 (mkConst ``CatCrypt.GameLang.Body.abort) c.sig c.imp ev
  if isKw f `returnAt then
    endsHere e rest
    let s :: ms := args | throwErrorAt e "gameBody%: `returnAt` takes a site and terms"
    let se ← instantiateMVars (← elabTermEnsuringType s (mkConst ``CatCrypt.GameLang.Site))
    return ← mkRet c ms se
  if isKw f `event then
    let a :: ms := args | throwErrorAt e "gameBody%: `event` takes an event name and terms"
    let ev ← instantiateMVars (← elabTermEnsuringType a evTy)
    return mkApp5 (mkConst ``CatCrypt.GameLang.Body.event) c.sig c.imp ev (← readExps c ms)
      (← readBody c rest)
  if f.isIdent && !keywords.any (isKw f ·) then
    readCall c f args [] rest
  else
    throwErrorAt e "gameBody%: this statement is outside the fragment"

/-- Read an `if` element, whose continuation `rest` is copied into both branches. -/
partial def readIf (c : Ctx) (el : Syntax) (rest : List Syntax) : TermElabM Expr := do
  let cond := el[1]
  let thenElems := doSeqElems el[3] ++ rest
  unless el[4].getArgs.isEmpty do
    throwErrorAt el "gameBody%: `else if` is outside the fragment; nest the `if` in `else`"
  let elseElems := (if el[5].isNone then [] else doSeqElems el[5][1]) ++ rest
  if cond.getKind == ``Lean.Parser.Term.doIfLet then
    readFind c cond (← readBody c thenElems) (← readBody c elseElems)
  else
    -- `doIfProp`: an optional `h :` and the condition.
    unless cond[0].isNone do
      throwErrorAt cond "gameBody%: a named condition `h : m` is outside the fragment"
    let ce ← readExp c cond[1]
    return mkApp5 (mkConst ``CatCrypt.GameLang.Body.ite) c.sig c.imp ce
      (← readBody c thenElems) (← readBody c elseElems)

/-- Read `let some ũ := find ñ cond` with its two branches as a `Body.find`. -/
partial def readFind (c : Ctx) (cond : Syntax) (kThen kElse : Expr) : TermElabM Expr := do
  let pat := cond[1]
  let rhs := cond[2][1]
  let us ← match pat with
    | `(some $p) => (tupleElems p).mapM (readNameOf c · .var "a variable")
    | _ => throwErrorAt pat "gameBody%: a `find` binds `some u` or `some (u₁, …, uₖ)`"
  let `($f $args*) := rhs
    | throwErrorAt rhs "gameBody%: `if let` reads `find n (defined … && m)`"
  unless isKw f `find do throwErrorAt rhs "gameBody%: `if let` reads `find n (defined … && m)`"
  let #[bnds, body] := args
    | throwErrorAt rhs "gameBody%: `find` takes the bounds and the condition"
  let paramTy := Expr.const ``CatCrypt.GameLang.ParamId []
  let ns ← (tupleElems bnds).mapM fun n => do
    instantiateMVars (← elabTermEnsuringType n paramTy)
  unless ns.length == us.length do
    throwErrorAt bnds "gameBody%: `find` binds {us.length} indices and has {ns.length} bounds"
  let usE ← mkListLit (← mkAppM ``Prod #[varTy, paramTy])
    ((us.zip ns).map fun (u, n) => mkPair varTy paramTy u n)
  let (defs, conds) := (conjuncts body).partition fun t =>
    match t with
    | `($g $_) => isKw g `defined
    | _ => false
  let [m] := conds
    | throwErrorAt body "gameBody%: the condition of `find` is `defined x[ĩ] && … && m` \
        with one term `m`"
  let ixListTy ← mkAppM ``List #[c.expTy]
  let defE ← defs.mapM fun d => do
    let `($_ $a) := d | throwErrorAt d "gameBody%: `defined` takes one array read"
    let (x, ix) ← splitRead a
    let xe ← readNameOf c x .var "a variable"
    return mkPair varTy ixListTy xe (← readExps c ix)
  let defdE ← mkListLit (← mkAppM ``Prod #[varTy, ixListTy]) defE
  let bs := mkApp7 (mkConst ``CatCrypt.GameLang.Branches.cons) c.sig c.imp usE defdE
    (← readExp c m) kThen (mkApp2 (mkConst ``CatCrypt.GameLang.Branches.nil) c.sig c.imp)
  return mkApp4 (mkConst ``CatCrypt.GameLang.Body.find) c.sig c.imp bs kElse

end

/-- `gameBody% do …` reads the `do` block as a `Body S Imp`, the expected type. -/
elab "gameBody% " t:term : term <= expectedTy => do
  let ty ← whnfR (← instantiateMVars expectedTy)
  let some (sig, imp) := (match ty.getAppFnArgs with
      | (``CatCrypt.GameLang.Body, #[s, i]) => some (s, i)
      | _ => none)
    | throwError "gameBody%: the expected type{indentExpr ty}\nis not `Body S Imp`"
  let `(do $seq) := t
    | throwErrorAt t "gameBody%: expected a `do` block"
  readBody ⟨sig, imp⟩ (doSeqElems seq)

end

end CatCrypt.GameLang.Reflect
