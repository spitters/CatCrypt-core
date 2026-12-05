/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.CollOverKeyed
public import CatCryptCore.GameLang.Pass.CollRep
public import CatCryptCore.GameLang.Pass.GameOfOver
public import CatCryptCore.GameLang.SigMapPass
public import CatCryptCore.GameLang.Pass.InlineSeq
public import CatCryptCore.GameLang.Pass.EventFelOver

/-!
# Collision terms: definitions, pass and bound

The collision terms (`CollTerm`) with their symbols and probabilities, the test import, the
context and the result of a `drawVal` term and its check, the result and the check of a `law`
term, and the pass `simplifyColls` with its count and its bound `collBound`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig}

/-! ## Collision terms -/

/-- The symbols of equality and of the constant `false` that the tests and their replacement
use. -/
structure CollSyms (S : CvSig) where
  /-- The equality symbol. -/
  eqF : S.Fn
  /-- The constant `false`. -/
  falseF : S.Fn

/-- **The meaning of the symbols**: `eqF` decides equality of values of its argument types and
`falseF` is `false`. Values of other types are not constrained, so a signature that reads an
ill-typed argument as a default element (`PrimSig.toCvSigTot`) has instances. -/
def CollSyms.Valid (sy : CollSyms S) : Prop :=
  (∀ a b : Val S, S.dom sy.eqF = [a.1, b.1] → S.interp sy.eqF [a, b] = S.boolVal (decide (a = b))) ∧
    S.interp sy.falseF [] = S.boolVal false

/-- `eqF` decides equality of the values `a` and `b`. -/
def CollSyms.EqAt (sy : CollSyms S) (a b : Val S) : Prop :=
  S.interp sy.eqF [a, b] = S.boolVal (decide (a = b))

/-- `eqF` decides equality of the two terms in every environment. -/
def CollSyms.EqOn (sy : CollSyms S) (lhs rhs : Exp S) : Prop :=
  ∀ E : ExpEnv S, sy.EqAt (lhs.eval E) (rhs.eval E)

/-- The meaning of the symbols at the tests of a law: `eqF` decides equality of its two sides and
`falseF` is `false`. -/
def CollSyms.ValidOn (sy : CollSyms S) (lhs rhs : Exp S) : Prop :=
  sy.EqOn lhs rhs ∧ S.interp sy.falseF [] = S.boolVal false

/-- Valid symbols decide equality of two values of the argument types of `eqF`. -/
theorem CollSyms.Valid.eqAt {sy : CollSyms S} (hsy : sy.Valid) {a b : Val S}
    (h : S.dom sy.eqF = [a.1, b.1]) : sy.EqAt a b :=
  hsy.1 a b h

/-- Valid symbols decide equality of two terms whose values have the argument types of `eqF` in
every environment. -/
theorem CollSyms.Valid.eqOn {sy : CollSyms S} (hsy : sy.Valid) {lhs rhs : Exp S}
    (h : ∀ E : ExpEnv S, S.dom sy.eqF = [(lhs.eval E).1, (rhs.eval E).1]) : sy.EqOn lhs rhs :=
  fun E => hsy.eqAt (h E)

/-- **A collision term.** `drawVal x t f`: a test `eq(f(x[ĩ]), M)` of a draw `x` of type `t`
against a term `M` that does not read `x` (`f = none` for `x[ĩ]` itself); `drawDraw x t f n`: a
test between `f` at two draws of `x` under the replication bound `n`; `law xs lhs rhs p`: a
`collision` statement of the model over the draws `xs` with probability `p`. -/
inductive CollTerm (S : CvSig) where
  /-- `eq(f(x[ĩ]), M)` with `M` independent of `x`. -/
  | drawVal (x : Var) (t : S.Ty) (f : Option S.Fn)
  /-- `eq(f(x[ĩ]), f(x[j̃]))`, rewritten to an equality of indices. -/
  | drawDraw (x : Var) (t : S.Ty) (f : Option S.Fn) (n : ParamId)
  /-- A `collision` statement of the model. -/
  | law (xs : List (Var × S.Ty)) (lhs rhs : Exp S) (p : ℝ≥0∞)

/-- The value of `f` at a draw `v` of type `t`, `v` itself when `f` is `none`. -/
def fnVal (t : S.Ty) : Option S.Fn → S.Car t → Val S
  | none, v => ⟨t, v⟩
  | some fF, v => S.interp fF [⟨t, v⟩]

/-- `eqF` decides equality of the value of `f` at every draw of type `t` with the reading `c y`
of every value `y`. A signature that reads an argument of another type as a default element
(`PrimSig.toCvSigTot`) has instances with `c` that reading. -/
def CollSyms.EqFn (sy : CollSyms S) (t : S.Ty) (f : Option S.Fn) (c : Val S → Val S) : Prop :=
  ∀ (v : S.Car t) (y : Val S),
    S.interp sy.eqF [fnVal t f v, y] = S.boolVal (decide (fnVal t f v = c y))

/-- The environment `e` with the variables `xs` bound at the empty indices to the values `vs`. -/
def ExpEnv.bindDraws (e : ExpEnv S) (xs : List (Var × S.Ty)) (vs : List (Val S)) : ExpEnv S :=
  { e with read := fun y ix =>
      match ix, (xs.map Prod.fst).zip vs |>.lookup y with
      | [], some v => v
      | _, _ => e.read y ix }

/-- The independent draws of the variables `xs`, as a list of values. -/
noncomputable def drawsDist : List (Var × S.Ty) → PMF (List (Val S))
  | [] => PMF.pure []
  | (_, t) :: xs => (S.dist t).bind fun v => (drawsDist xs).map fun vs => ⟨t, v⟩ :: vs

/-- **The meaning of a `collision` statement**: at every environment, the two sides are equal
with probability at most `p` over the draws of `xs`. -/
def CollTerm.LawValid (xs : List (Var × S.Ty)) (lhs rhs : Exp S) (p : ℝ≥0∞) : Prop :=
  ∀ e : ExpEnv S, (drawsDist xs).toOuterMeasure
    {vs | lhs.eval (e.bindDraws xs vs) = rhs.eval (e.bindDraws xs vs)} ≤ p

/-- The semantic hypothesis of a collision term: the statement of a `law` holds. -/
def CollTerm.Valid : CollTerm S → Prop
  | .drawVal .. => True
  | .drawDraw .. => True
  | .law xs lhs rhs p => CollTerm.LawValid xs lhs rhs p

/-- **The equality tests of a collision term are decided by `eqF`**: for `drawVal x t f`, at the
values of `f` at the draws against the reading of every value by some map (`CollSyms.EqFn`);
for a `law`, at its two sides (`CollSyms.EqOn`, which valid symbols give for sides of the argument
types of `eqF`). -/
def CollTerm.EqValid (sy : CollSyms S) : CollTerm S → Prop
  | .drawVal _ t f => ∃ c : Val S → Val S, sy.EqFn t f c
  | .drawDraw .. => True
  | .law _ lhs rhs _ => sy.EqOn lhs rhs

/-- The collision probability of a term: `P_f` of the draws for `drawVal` and `drawDraw`, the
stated probability for `law`. -/
noncomputable def CollTerm.prob : CollTerm S → ℝ≥0∞
  | .drawVal _ t f => collProb (S.dist t) (fnVal t f)
  | .drawDraw _ t f _ => collProb (S.dist t) (fnVal t f)
  | .law _ _ _ p => p

/-! ## The test import -/

/-- The operations of the test import: a draw at an index list, and a test. -/
inductive CollTOp where
  /-- `draw(ĩ)`. -/
  | draw
  /-- `test(ĩ, y)`. -/
  | test
  deriving DecidableEq

/-- The queries of the test import: a draw at a slot, and a test of a slot against a value. -/
inductive CollTQ (S : CvSig) where
  /-- Draw the slot. -/
  | draw (slot : List ℕ)
  /-- Test the slot against `y`. -/
  | test (slot : List ℕ) (y : Val S)

variable (S) in
/-- **The test import**: `draw(ĩ)` answers nothing, `test(ĩ, y)` answers a Boolean. The slot is
read off the index values of the call; the compared value is the last argument. -/
def collTImp : ImpSig S where
  Op := CollTOp
  argTy _ := []
  resTy
    | .draw => []
    | .test => [S.boolTy]
  Q := CollTQ S
  A := Bool
  query
    | .draw, vs => .draw (vs.map S.valIdx)
    | .test, vs => .test (vs.dropLast.map S.valIdx) (vs.getLastD S.dfltVal)
  answer
    | .draw, _ => []
    | .test, b => [S.boolVal b]

/-- The weight of a query of the test import: `1` for a test, `0` for a draw. -/
def collTW : CollTQ S → ℕ
  | .draw _ => 0
  | .test .. => 1

/-! ## The context and the result of a `drawVal` term -/

section Ctx

variable {Imp : ImpSig S} {I : CvIface} (sy : CollSyms S) (x : Var) (f : Option S.Fn)

/-- The index terms and the compared term of a test `eq(f(x[ĩ]), M)`. -/
def testArg? : Exp S → Option (List (Exp S) × Exp S)
  | .app e [a, M] =>
    if e = sy.eqF then
      match f, a with
      | none, .var y ix => if y = x then some (ix, M) else none
      | some fF, .app g [.var y ix] => if g = fF ∧ y = x then some (ix, M) else none
      | _, _ => none
    else none
  | _ => none

mutual

/-- **The context of a body**: each draw of `x` becomes the call `draw(cur)`, each test
`z <- eq(f(x[ĩ]), M)` the call `z <- test(ĩ, M)`, and each call of the imports is kept. -/
def Body.collTCtx (cur : List RepIdx) : Body S Imp → Body S (Imp.sum (collTImp S))
  | .ret ms n => .ret ms n
  | .yield => .yield
  | .abort e => .abort e
  | .sample y t k =>
    if y = x then .call [] (.inr .draw) (cur.map .idx) (Body.collTCtx cur k)
    else .sample y t (Body.collTCtx cur k)
  | .assign z m k =>
    match testArg? sy x f m with
    | some (ix, M) => .call [z] (.inr .test) (ix ++ [M]) (Body.collTCtx cur k)
    | none => .assign z m (Body.collTCtx cur k)
  | .letPat p m k₁ k₂ => .letPat p m (Body.collTCtx cur k₁) (Body.collTCtx cur k₂)
  | .setCell cl m k => .setCell cl m (Body.collTCtx cur k)
  | .ite b k₁ k₂ => .ite b (Body.collTCtx cur k₁) (Body.collTCtx cur k₂)
  | .find bs k => .find (Branches.collTCtx cur bs) (Body.collTCtx cur k)
  | .event e ms k => .event e ms (Body.collTCtx cur k)
  | .insert t ms k => .insert t ms (Body.collTCtx cur k)
  | .get t ps b k₁ k₂ => .get t ps b (Body.collTCtx cur k₁) (Body.collTCtx cur k₂)
  | .call xs q ms k => .call xs (.inl q) ms (Body.collTCtx cur k)
  | .hybrid i n b₁ b₀ => .hybrid i n (Body.collTCtx cur b₁) (Body.collTCtx cur b₀)

/-- `Body.collTCtx` on the branches of a `find`. -/
def Branches.collTCtx (cur : List RepIdx) : Branches S Imp → Branches S (Imp.sum (collTImp S))
  | .nil => .nil
  | .cons us defd b k rest => .cons us defd b (Body.collTCtx cur k) (Branches.collTCtx cur rest)

end

/-- `Body.collTCtx` on the bodies of an oracle set, under the replication indices `cur`. -/
def OSet.collTCtx (cur : List RepIdx) : OSet S Imp I → OSet S (Imp.sum (collTImp S)) I
  | .nil => .nil
  | .par Q₁ Q₂ => .par (OSet.collTCtx cur Q₁) (OSet.collTCtx cur Q₂)
  | .repl i n Q => .repl i n (OSet.collTCtx (cur ++ [i]) Q)
  | .decl o xs b g => .decl o xs (Body.collTCtx sy x f cur b) g

/-- **The context of a package for a `drawVal` term**: the initial oracle set under no index, the
oracle set of each site under the indices of the site. -/
def collTCtx (P : Pkg S Imp I) : Pkg S (Imp.sum (collTImp S)) I where
  init := P.init
  cells := P.cells
  oracles := OSet.collTCtx sy x f [] P.oracles
  sites := P.sites.map fun e => (e.1, OSet.collTCtx sy x f ((P.siteIdx e.1).getD []) e.2)

mutual

/-- **The result on a body**: the draws of `x` removed and each test `z <- eq(f(x[ĩ]), M)`
replaced by `z <- false()`. -/
def Body.collTFalse : Body S Imp → Body S Imp
  | .ret ms n => .ret ms n
  | .yield => .yield
  | .abort e => .abort e
  | .sample y t k => if y = x then Body.collTFalse k else .sample y t (Body.collTFalse k)
  | .assign z m k =>
    match testArg? sy x f m with
    | some _ => .assign z (.app sy.falseF []) (Body.collTFalse k)
    | none => .assign z m (Body.collTFalse k)
  | .letPat p m k₁ k₂ => .letPat p m (Body.collTFalse k₁) (Body.collTFalse k₂)
  | .setCell cl m k => .setCell cl m (Body.collTFalse k)
  | .ite b k₁ k₂ => .ite b (Body.collTFalse k₁) (Body.collTFalse k₂)
  | .find bs k => .find (Branches.collTFalse bs) (Body.collTFalse k)
  | .event e ms k => .event e ms (Body.collTFalse k)
  | .insert t ms k => .insert t ms (Body.collTFalse k)
  | .get t ps b k₁ k₂ => .get t ps b (Body.collTFalse k₁) (Body.collTFalse k₂)
  | .call xs q ms k => .call xs q ms (Body.collTFalse k)
  | .hybrid i n b₁ b₀ => .hybrid i n (Body.collTFalse b₁) (Body.collTFalse b₀)

/-- `Body.collTFalse` on the branches of a `find`. -/
def Branches.collTFalse : Branches S Imp → Branches S Imp
  | .nil => .nil
  | .cons us defd b k rest => .cons us defd b (Body.collTFalse k) (Branches.collTFalse rest)

end

/-- The result of a `drawVal` term on a package. -/
def collTFalse (P : Pkg S Imp I) : Pkg S Imp I := P.mapBody (Body.collTFalse sy x f)

variable (t : S.Ty)

mutual

/-- **The side condition on a body**: `x` is defined only by draws of type `t`, and read only as
`f(x[ĩ])` in tests `z <- eq(f(x[ĩ]), M)` whose index terms and compared term do not read `x`. -/
def Body.collTOk : Body S Imp → Bool
  | .ret ms _ => !Exp.occursList x ms
  | .yield => true
  | .abort _ => true
  | .sample y u k => (y != x || u == t) && Body.collTOk k
  | .assign z m k =>
    z != x && (match testArg? sy x f m with
      | some (ix, M) => !Exp.occursList x ix && !M.occurs x
      | none => !m.occurs x) && Body.collTOk k
  | .letPat p m k₁ k₂ => !p.occurs x && !p.vars.contains x && !m.occurs x &&
      Body.collTOk k₁ && Body.collTOk k₂
  | .setCell _ m k => !m.occurs x && Body.collTOk k
  | .ite b k₁ k₂ => !b.occurs x && Body.collTOk k₁ && Body.collTOk k₂
  | .find bs k => Branches.collTOk bs && Body.collTOk k
  | .event _ ms k => !Exp.occursList x ms && Body.collTOk k
  | .insert _ ms k => !Exp.occursList x ms && Body.collTOk k
  | .get _ ps b k₁ k₂ => !ps.any (Pat.occurs x) && !(Pat.varsList ps).contains x &&
      !b.occurs x && Body.collTOk k₁ && Body.collTOk k₂
  | .call xs _ ms k => !xs.contains x && !Exp.occursList x ms && Body.collTOk k
  | .hybrid _ _ b₁ b₀ => Body.collTOk b₁ && Body.collTOk b₀

/-- The side condition on the branches of a `find`. -/
def Branches.collTOk : Branches S Imp → Bool
  | .nil => true
  | .cons us defd b k rest =>
    !us.any (·.1 == x) && !defd.any (fun d => d.1 == x || Exp.occursList x d.2) &&
      !b.occurs x && Body.collTOk k && Branches.collTOk rest

end

/-- The side condition on a declaration: the body passes `Body.collTOk`, no argument is `x`, and
the guard does not read `x`. -/
def collTDeclOk (xs : List (Var × S.Ty)) (b : Body S Imp) (g : List (Exp S)) : Bool :=
  Body.collTOk sy x f t b && !xs.any (·.1 == x) && !Exp.occursList x g

/-- **The first refusing condition** of a `drawVal` term on a package, `none` when it accepts. -/
def drawValRefusal (P : Pkg S Imp I) : Option String :=
  if !P.wfB then some "the package is not well-formed"
  else if P.init.any (·.1 == x) then some "x is drawn at the first activation"
  else if P.cells.any (fun c => c.2.2.occurs x) then some "x is read by a cell initializer"
  else if !P.allDecl (collTDeclOk sy x f t) then
    some "x is read outside a test, or defined other than by a draw of its type"
  else if !P.locB [x] then some "x is not call-local"
  else none

/-- **The check of a `drawVal` term**: the package is well-formed, `x` is not drawn at the first
activation nor read by a cell initializer, every declaration passes `collTDeclOk`, and `x` is
call-local. -/
def drawValOk (P : Pkg S Imp I) : Bool :=
  P.wfB && P.init.all (·.1 != x) && P.cells.all (fun c => !c.2.2.occurs x) &&
    P.allDecl (collTDeclOk sy x f t) && P.locB [x]

end Ctx

/-! ## The result and the check of a `law` term -/

section LawCtx

variable {Imp : ImpSig S} {I : CvIface} (sy : CollSyms S)

mutual

/-- Whether a term reads only the variables `X`, at the empty index list, through function
symbols: a closed term over the draws `X`. -/
def Exp.lawClosed (X : List Var) : Exp S → Bool
  | .var y [] => X.contains y
  | .app _ args => Exp.lawClosedList X args
  | _ => false

/-- `Exp.lawClosed` on every term of a list. -/
def Exp.lawClosedList (X : List Var) : List (Exp S) → Bool
  | [] => true
  | e :: es => Exp.lawClosed X e && Exp.lawClosedList X es

end

/-- The test of a law at a memory: whether its two sides are equal at the empty indices. -/
def lawL (lhs rhs : Exp S) (m : Mem S) : Bool :=
  decide (lhs.eval (m.env []) = rhs.eval (m.env []))

mutual

/-- The body with the term of each assignment that passes the test `t` replaced by `r`. -/
def Body.mapTest (t : Exp S → Bool) (r : Exp S) : Body S Imp → Body S Imp
  | .ret ms n => .ret ms n
  | .yield => .yield
  | .abort e => .abort e
  | .sample y u k => .sample y u (Body.mapTest t r k)
  | .assign z m k =>
    if t m then .assign z r (Body.mapTest t r k) else .assign z m (Body.mapTest t r k)
  | .letPat p m k₁ k₂ => .letPat p m (Body.mapTest t r k₁) (Body.mapTest t r k₂)
  | .setCell cl m k => .setCell cl m (Body.mapTest t r k)
  | .ite b k₁ k₂ => .ite b (Body.mapTest t r k₁) (Body.mapTest t r k₂)
  | .find bs k => .find (Branches.mapTest t r bs) (Body.mapTest t r k)
  | .event e ms k => .event e ms (Body.mapTest t r k)
  | .insert tb ms k => .insert tb ms (Body.mapTest t r k)
  | .get tb ps b k₁ k₂ => .get tb ps b (Body.mapTest t r k₁) (Body.mapTest t r k₂)
  | .call xs q ms k => .call xs q ms (Body.mapTest t r k)
  | .hybrid i n b₁ b₀ => .hybrid i n (Body.mapTest t r b₁) (Body.mapTest t r b₀)

/-- `Body.mapTest` on the branches of a `find`. -/
def Branches.mapTest (t : Exp S → Bool) (r : Exp S) : Branches S Imp → Branches S Imp
  | .nil => .nil
  | .cons us defd b k rest => .cons us defd b (Body.mapTest t r k) (Branches.mapTest t r rest)

end

/-- `Body.mapTest` keeps the branch conditions of a `find`. -/
theorem Branches.query_mapTest (t : Exp S → Bool) (r : Exp S) :
    ∀ bs : Branches S Imp, (Branches.mapTest t r bs).query = bs.query
  | .nil => rfl
  | .cons us defd b _ rest => by
    simp only [Branches.mapTest, Branches.query, Branches.query_mapTest t r rest]

/-- `Body.mapTest` keeps the definitions of a body. -/
theorem Body.defs_mapTest (t : Exp S → Bool) (r : Exp S) (b : Body S Imp) :
    (Body.mapTest t r b).defs = b.defs := by
  induction b using Body.rec
    (motive_2 := fun bs => (Branches.mapTest t r bs).defs = bs.defs) with
  | assign z m k ih =>
    by_cases hm : t m = true <;> simp_all [Body.mapTest, Body.defs]
  | _ => simp_all [Body.mapTest, Branches.mapTest, Body.defs, Branches.defs]

/-- **The result on a body of a `law` term**: each test `z <- eq(lhs, rhs)` replaced by
`z <- false()`. -/
def Body.lawFalse (lhs rhs : Exp S) : Body S Imp → Body S Imp :=
  Body.mapTest (fun m => decide (m = .app sy.eqF [lhs, rhs])) (.app sy.falseF [])

/-- `Body.lawFalse` on the branches of a `find`. -/
def Branches.lawFalse (lhs rhs : Exp S) : Branches S Imp → Branches S Imp :=
  Branches.mapTest (fun m => decide (m = .app sy.eqF [lhs, rhs])) (.app sy.falseF [])

/-- The side condition of a `law` term on a declaration: no argument and no definition of its
body is a draw of the law. -/
def lawDeclOk (X : List Var) (xs : List (Var × S.Ty)) (b : Body S Imp) (_ : List (Exp S)) :
    Bool :=
  xs.all (fun y => !X.contains y.1) && b.defs.all fun y => !X.contains y

/-- **The check of a `law` term**: the draws `xs` of the law, distinct, are the first draws of
the first activation, the later draws of the first activation and the arguments and definitions
of every declaration are not among them, and both sides are closed terms over them. -/
def lawOk (xs : List (Var × S.Ty)) (lhs rhs : Exp S) (P : Pkg S Imp I) : Bool :=
  decide (xs.map Prod.fst).Nodup && decide (P.init.take xs.length = xs) &&
    (P.init.drop xs.length).all (fun y => !(xs.map Prod.fst).contains y.1) &&
    lhs.lawClosed (xs.map Prod.fst) && rhs.lawClosed (xs.map Prod.fst) &&
    P.allDecl (lawDeclOk (xs.map Prod.fst))

end LawCtx

/-! ## The pass, its count and its bound -/

section Pass

variable {Imp : ImpSig S} {I : CvIface}

/-- **Collision elimination for one term**: for `drawVal x t f`, the package with the draws of
`x` removed and its tests replaced by `false()` when the check accepts; `none` otherwise and for
the other terms. -/
def simplifyCollTerm (sy : CollSyms S) : CollTerm S → Pkg S Imp I → Option (Pkg S Imp I)
  | .drawVal x t f, P => if drawValOk sy x f t P then some (collTFalse sy x f P) else none
  | .drawDraw .., _ => none
  | .law xs lhs rhs _, P =>
    if lawOk xs lhs rhs P then some (P.mapBody (Body.lawFalse sy lhs rhs)) else none

/-- **The count of a term**: the call bound of the test operation of its context, the sum over
the exported instances of the tests of their bodies, which is the sum over the test sites of the
product of the replication bounds above them. -/
def CollTerm.count (ρ : ParamVal) (enc : ExportEnc S I) [Fintype I.Orc] (sy : CollSyms S) :
    CollTerm S → Pkg S Imp I → ℕ
  | .drawVal x _ f, P => (collTCtx sy x f P).callBound ρ enc (.inr CollTOp.test)
  | .drawDraw .., _ => 0
  | .law .., _ => 1

/-- **Collision elimination for a list of terms**, in order. -/
def simplifyColls (sy : CollSyms S) : List (CollTerm S) → Pkg S Imp I → Option (Pkg S Imp I)
  | [], P => some P
  | c :: cs, P => (simplifyCollTerm sy c P).bind (simplifyColls sy cs)

/-- **The bound of a list of terms**: the sum over the terms of the count of each term, at the
package it is applied to, times its probability. -/
noncomputable def collBound (ρ : ParamVal) (enc : ExportEnc S I) [Fintype I.Orc]
    (sy : CollSyms S) : List (CollTerm S) → Pkg S Imp I → ℝ≥0∞
  | [], _ => 0
  | c :: cs, P => match simplifyCollTerm sy c P with
    | some P' => (c.count ρ enc sy P : ℝ≥0∞) * c.prob + collBound ρ enc sy cs P'
    | none => 0

end Pass

end CatCrypt.GameLang
