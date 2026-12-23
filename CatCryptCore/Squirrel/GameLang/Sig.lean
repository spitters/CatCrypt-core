/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Syntax
public import CatCryptCore.Squirrel.History
public import CatCryptCore.Squirrel.State.Syntax

/-!
# Squirrel messages as a signature of the game language

The signature `sqSigX N F X` of the game language whose values are the messages of Squirrel's
computational logic over the names `N` and the function signature `F`, extended by `X`, and
the translations between Squirrel terms and game-language expressions over it. The signature
`sqSig N F` is `sqSigX` at the empty extension.

## Main results

* `SqExt`, `SqExt.none` — an extension: extra type codes with finite nonempty carriers, drawn
  uniformly, and extra function symbols with message results; the empty extension.
* `SqTy`, `SqFn`, `sqSigX`, `sqSig` — the type codes (messages, replication indices, the values
  of a name symbol, the extension codes), the function symbols (those of `F`, the hashes of `F`,
  pairing, projections, conditional, equality, constants, the embedding of name values into
  messages, and the extra symbols) and the signature, each symbol interpreted as `STm.eval`
  interprets it or as the extension interprets it.
* `STm.toExp`, `STm.eval_toExp` — a Squirrel term as an expression, at a choice of expressions for
  its names, its input and its variables; evaluation commutes with the translation.
* `Exp.toSTm`, `Exp.eval_toSTm` — an expression as a Squirrel term, where defined, at a reading
  of array reads as terms and of index expressions as name indices; evaluation commutes with the
  translation.
* `STm.toSTm_toExp` — translating a term to an expression and back gives the term.
* `ActSig.instCode`, `ActSig.varCode`, `sqExecCell`, `CellSig.valCode`, `CellSig.setCode` —
  codes, by `Fintype.equivFin`, of the action instances, of the history variables of an
  instance as game variables, and of the protocol cells (value and assignment flag) and the
  `exec` value as package cells; each code is injective and the cell codes are pairwise
  distinct.
* `Body.returnsTemplates`, `OSet.returnsTemplates`, `Pkg.returnsTemplates` — every path of every
  oracle body reaches a `return` of admitted terms, a `yield` or an abort without a draw, a
  `find`, a `get` or a call; `Body.hasSample_eq_false_of_returnsTemplates`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.GameLang

variable {N : NameSig} {F : FunSig N}

/-! ## The signature -/

/-- Type codes of `sqSigX`: messages, replication indices, the values of a name symbol, and the
extension codes `E` (none by default). -/
inductive SqTy (N : NameSig) (E : Type := Empty) where
  /-- Messages. -/
  | msg
  /-- Replication indices. -/
  | idx
  /-- The values of the name symbol `s`. -/
  | name (s : N.Sym)
  /-- The extension code `e`. -/
  | ext (e : E)
  deriving DecidableEq

/-- The carrier of a type code, at the carriers `C` of the extension codes (the unit type by
default). -/
def SqTy.Car (F : FunSig N) {E : Type} (C : E → Type := fun _ => Unit) : SqTy N E → Type
  | .msg => SqMsg F
  | .idx => ℕ
  | .name s => N.Val s
  | .ext e => C e

/-- **An extension of the Squirrel signature**: extra type codes with finite nonempty carriers,
drawn uniformly, and extra function symbols whose result is a message. -/
structure SqExt (N : NameSig) (F : FunSig N) where
  /-- The extra type codes. -/
  Ty : Type
  /-- The extra type codes have decidable equality. -/
  [decTy : DecidableEq Ty]
  /-- The carrier of an extra type code. -/
  Car : Ty → Type
  /-- The carriers of the extra type codes are finite. -/
  [fintypeCar : ∀ t, Fintype (Car t)]
  /-- The carriers of the extra type codes are nonempty. -/
  [nonemptyCar : ∀ t, Nonempty (Car t)]
  /-- The extra function symbols. -/
  Fn : Type
  /-- The argument types of an extra function symbol. -/
  dom : Fn → List (SqTy N Ty)
  /-- The interpretation of an extra function symbol, a message. -/
  interp : Fn → List ((t : SqTy N Ty) × t.Car F Car) → SqMsg F

attribute [instance] SqExt.decTy SqExt.fintypeCar SqExt.nonemptyCar

/-- The empty extension: no extra type code and no extra function symbol. -/
def SqExt.none : SqExt N F where
  Ty := Empty
  Car _ := Unit
  Fn := Empty
  dom f := f.elim
  interp f := f.elim

/-- Function symbols of `sqSigX`, at the extension `X` (the empty extension by default). -/
inductive SqFn (N : NameSig) (F : FunSig N) (X : SqExt N F := SqExt.none) where
  /-- A function symbol of `F`. -/
  | fn (f : F.Fn)
  /-- A hash symbol of `F`: message, then key. -/
  | hash (h : F.Hs)
  /-- Pairing. -/
  | pair
  /-- First projection. -/
  | fst
  /-- Second projection. -/
  | snd
  /-- `if c then t else e`. -/
  | ite
  /-- The Boolean `t = u`. -/
  | eq
  /-- A constant datum. -/
  | cst (d : F.D)
  /-- A Boolean constant. -/
  | bool (b : Bool)
  /-- The value of a name of symbol `s` as a message. -/
  | nameMsg (s : N.Sym)
  /-- The extra function symbol `g` of the extension. -/
  | ext (g : X.Fn)

noncomputable instance {X : SqExt N F} : DecidableEq (SqFn N F X) := Classical.decEq _

/-- A value as a message; the empty message at a value of another type. -/
def asMsg {E : Type} {C : E → Type} : (t : SqTy N E) × t.Car F C → SqMsg F
  | ⟨.msg, m⟩ => m
  | _ => .empty

/-- A value of a name type as a message; the empty message at a value of another type. -/
def asName {E : Type} {C : E → Type} : (t : SqTy N E) × t.Car F C → SqMsg F
  | ⟨.name s, v⟩ => .name s v
  | _ => .empty

open Classical in
/-- The interpretation of the function symbols on values, as `STm.eval` interprets the
constructors of terms, and an extra function symbol as the extension interprets it; the empty
message at arguments of another arity. -/
noncomputable def sqInterp {X : SqExt N F} :
    SqFn N F X → List ((t : SqTy N X.Ty) × t.Car F X.Car) → SqMsg F
  | .fn f, [a] => F.fn f (asMsg a)
  | .hash h, [a, k] => F.hash h (asMsg a) (asMsg k)
  | .pair, [a, b] => .pair (asMsg a) (asMsg b)
  | .fst, [a] => (asMsg a).fst
  | .snd, [a] => (asMsg a).snd
  | .ite, [c, a, b] => if (asMsg c).isTrue then asMsg a else asMsg b
  | .eq, [a, b] => .bool (decide (asMsg a = asMsg b))
  | .cst d, [] => .dat d
  | .bool b, [] => .bool b
  | .nameMsg _, [a] => asName a
  | .ext g, args => X.interp g args
  | _, _ => .empty

/-- The default element of a carrier. -/
noncomputable instance SqTy.inhCar {E : Type} {C : E → Type} [∀ e, Nonempty (C e)]
    (t : SqTy N E) : Inhabited (t.Car F C) :=
  match t with
  | .msg => ⟨Msg.empty⟩
  | .idx => ⟨(0 : ℕ)⟩
  | .name s => ⟨Classical.arbitrary (N.Val s)⟩
  | .ext e => ⟨Classical.arbitrary (C e)⟩

/-- The default distribution of a carrier: the uniform distribution on the values of a name
symbol and on the carrier of an extension code, a point mass on the other types. -/
noncomputable def SqTy.dist {E : Type} {C : E → Type} [∀ e, Fintype (C e)]
    [∀ e, Nonempty (C e)] (t : SqTy N E) : PMF (t.Car F C) :=
  match t with
  | .msg => PMF.pure Msg.empty
  | .idx => PMF.pure (0 : ℕ)
  | .name s => PMF.uniformFintype (N.Val s)
  | .ext e => PMF.uniformFintype (C e)

/-- **The signature of Squirrel messages extended by `X`**: the values of type `msg` are the
messages of `F`, the values of type `name s` are the values of the name symbol `s`, the values
of an extension code are its carrier, and the function symbols are interpreted as Squirrel
interprets them and as `X` interprets its extra symbols. Booleans are messages; there is one
event name, and there are no tables. -/
noncomputable def sqSigX (N : NameSig) (F : FunSig N) (X : SqExt N F) : CvSig where
  Ty := SqTy N X.Ty
  Car := SqTy.Car F X.Car
  decCar := fun _ => Classical.decEq _
  inhCar := SqTy.inhCar
  dist := SqTy.dist
  Fn := SqFn N F X
  dom
    | .fn _ | .fst | .snd => [.msg]
    | .hash _ | .pair | .eq => [.msg, .msg]
    | .ite => [.msg, .msg, .msg]
    | .cst _ | .bool _ => []
    | .nameMsg s => [.name s]
    | .ext g => X.dom g
  cod _ := .msg
  interp f args := ⟨.msg, sqInterp f args⟩
  boolTy := .msg
  ofBool b := Msg.bool b
  idxTy := .idx
  ofIdx n := n
  toIdx n := n
  toIdx_ofIdx _ := rfl
  EvName := Unit
  TblName := Empty
  tblTy := Empty.elim

/-- **The signature of Squirrel messages**: `sqSigX` at the empty extension. -/
noncomputable abbrev sqSig (N : NameSig) (F : FunSig N) : CvSig := sqSigX N F SqExt.none

variable {X : SqExt N F}

/-- A message as a value of `sqSigX`. -/
abbrev msgVal (m : SqMsg F) : Val (sqSigX N F X) := ⟨SqTy.msg, m⟩

/-- Unfolding lemma of `asMsg` at the value of a message. -/
@[simp] theorem asMsg_msgVal (m : SqMsg F) : asMsg (msgVal m : Val (sqSigX N F X)) = m :=
  rfl

/-- The values of messages are equal exactly when the messages are. -/
@[simp] theorem msgVal_inj {m m' : SqMsg F} :
    (msgVal m : Val (sqSigX N F X)) = msgVal m' ↔ m = m' :=
  ⟨fun h => eq_of_heq (Sigma.mk.inj h).2, fun h => h ▸ rfl⟩

/-- The interpretation of a function symbol of `sqSigX`. -/
@[simp] theorem sqSig_interp (f : SqFn N F X) (args : List (Val (sqSigX N F X))) :
    (sqSigX N F X).interp f args = msgVal (sqInterp f args) := rfl

/-! ## Terms as expressions -/

/-- A Squirrel term as an expression of `sqSigX`, at the expressions `nameE s i` of the names,
`inpE` of the input and `varE x` of the variables. -/
def STm.toExp {V : Type} (nameE : (s : N.Sym) → N.Idx s → Exp (sqSigX N F X))
    (inpE : Exp (sqSigX N F X)) (varE : V → Exp (sqSigX N F X)) :
    STm N F V → Exp (sqSigX N F X)
  | .name s i => .app (SqFn.nameMsg s) [nameE s i]
  | .cst d => .app (SqFn.cst d) []
  | .bool b => .app (SqFn.bool b) []
  | .fn f t => .app (SqFn.fn f) [t.toExp nameE inpE varE]
  | .hash h t k => .app (SqFn.hash h) [t.toExp nameE inpE varE, k.toExp nameE inpE varE]
  | .pair t u => .app SqFn.pair [t.toExp nameE inpE varE, u.toExp nameE inpE varE]
  | .fst t => .app SqFn.fst [t.toExp nameE inpE varE]
  | .snd t => .app SqFn.snd [t.toExp nameE inpE varE]
  | .ite c t u =>
    .app SqFn.ite [c.toExp nameE inpE varE, t.toExp nameE inpE varE, u.toExp nameE inpE varE]
  | .eq t u => .app SqFn.eq [t.toExp nameE inpE varE, u.toExp nameE inpE varE]
  | .input => inpE
  | .var x => varE x

/-- **Evaluation commutes with `STm.toExp`**: at an environment where the expression of each
name evaluates to the name's value, the expression of the input to the input and the expression
of each variable to its message, the translated term evaluates to the term's value. -/
theorem STm.eval_toExp {V : Type} (e : ExpEnv (sqSigX N F X)) (ν : NameVal N) (inp : SqMsg F)
    (ρ : V → SqMsg F) (nameE : (s : N.Sym) → N.Idx s → Exp (sqSigX N F X))
    (inpE : Exp (sqSigX N F X)) (varE : V → Exp (sqSigX N F X))
    (hn : ∀ s i, (nameE s i).eval e = (⟨SqTy.name s, ν s i⟩ : Val (sqSigX N F X)))
    (hi : inpE.eval e = msgVal inp) (hv : ∀ x, (varE x).eval e = msgVal (ρ x))
    (t : STm N F V) : (t.toExp nameE inpE varE).eval e = msgVal (t.eval ν inp ρ) := by
  induction t <;> simp only [STm.toExp, Exp.eval, Exp.evalList, sqSig_interp, *] <;> rfl

/-- **Evaluation commutes with `STm.toExp`** at the names that occur: at an environment where
the expression of each name occurring in `t` evaluates to the name's value, the expression of the
input to the input and the expression of each variable to its message, the translated term
evaluates to the term's value. -/
theorem STm.eval_toExp_of_occurs {V : Type}
    (e : ExpEnv (sqSigX N F X)) (ν : NameVal N) (inp : SqMsg F)
    (ρ : V → SqMsg F) (nameE : (s : N.Sym) → N.Idx s → Exp (sqSigX N F X))
    (inpE : Exp (sqSigX N F X)) (varE : V → Exp (sqSigX N F X))
    (hi : inpE.eval e = msgVal inp) (hv : ∀ x, (varE x).eval e = msgVal (ρ x))
    (t : STm N F V)
    (hn : ∀ s i, t.occurs s i = true →
      (nameE s i).eval e = (⟨SqTy.name s, ν s i⟩ : Val (sqSigX N F X))) :
    (t.toExp nameE inpE varE).eval e = msgVal (t.eval ν inp ρ) := by
  induction t <;>
    simp_all [STm.toExp, STm.occurs, STm.eval, Exp.eval, Exp.evalList] <;> rfl

/-! ## Expressions as terms -/

/-- The term of a function symbol of `sqSigX` applied to terms, at its arity; `none` at the
embedding of names, which `Exp.toSTm` reads separately, at an extra function symbol and at
another arity. -/
def sqApp {V : Type} : SqFn N F X → List (STm N F V) → Option (STm N F V)
  | .fn f, [a] => some (.fn f a)
  | .hash h, [a, k] => some (.hash h a k)
  | .pair, [a, b] => some (.pair a b)
  | .fst, [a] => some (.fst a)
  | .snd, [a] => some (.snd a)
  | .ite, [c, a, b] => some (.ite c a b)
  | .eq, [a, b] => some (.eq a b)
  | .cst d, [] => some (.cst d)
  | .bool b, [] => some (.bool b)
  | _, _ => none

/-- The interpretation of a function symbol at the values of terms is the value of the term
`sqApp` builds. -/
theorem sqInterp_of_sqApp {V : Type} (ν : NameVal N) (inp : SqMsg F) (ρ : V → SqMsg F)
    (f : SqFn N F X) (us : List (STm N F V)) (u : STm N F V) (h : sqApp f us = some u) :
    sqInterp f (us.map fun u => msgVal (X := X) (u.eval ν inp ρ)) = u.eval ν inp ρ := by
  cases f <;> rcases us with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, us⟩⟩⟩⟩ <;>
    simp only [sqApp, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> rfl

end CatCrypt.Crypto.SquirrelLogic

namespace CatCrypt.GameLang

open CatCrypt.Crypto.SquirrelLogic

variable {N : NameSig} {F : FunSig N} {X : SqExt N F} {V : Type}

mutual

/-- An expression of `sqSigX` as a Squirrel term, where defined: an array read by `varT`, the
embedding of a name value at the index `nameT` reads from its argument, a function symbol by
`sqApp`; `none` at replication indices, cells, definedness tests and extra function symbols. -/
def Exp.toSTm (varT : Var → List (Exp (sqSigX N F X)) → Option (STm N F V))
    (nameT : (s : N.Sym) → Exp (sqSigX N F X) → Option (N.Idx s)) :
    Exp (sqSigX N F X) → Option (STm N F V)
  | .var x ix => varT x ix
  | .idx _ => none
  | .cell _ => none
  | .isDef _ _ => none
  | .app f args =>
    match (f : SqFn N F X), args with
    | .nameMsg s, [a] => (nameT s a).map (STm.name s)
    | f, args => (Exp.toSTmList varT nameT args).bind (sqApp f)

/-- A list of expressions as Squirrel terms, where each is defined. -/
def Exp.toSTmList (varT : Var → List (Exp (sqSigX N F X)) → Option (STm N F V))
    (nameT : (s : N.Sym) → Exp (sqSigX N F X) → Option (N.Idx s)) :
    List (Exp (sqSigX N F X)) → Option (List (STm N F V))
  | [] => some []
  | m :: ms =>
    (m.toSTm varT nameT).bind fun u => (Exp.toSTmList varT nameT ms).map (u :: ·)

end

section EvalToSTm

variable {varT : Var → List (Exp (sqSigX N F X)) → Option (STm N F V)}
  {nameT : (s : N.Sym) → Exp (sqSigX N F X) → Option (N.Idx s)}
  {e : ExpEnv (sqSigX N F X)} {ν : NameVal N} {inp : SqMsg F} {ρ : V → SqMsg F}

mutual

/-- **Evaluation commutes with `Exp.toSTm`**: at an environment where each array read that
`varT` reads as a term evaluates to the term's value, and each argument from which `nameT` reads
a name index evaluates to the value of that name, an expression translated to a term evaluates
to the term's value. -/
theorem Exp.eval_toSTm
    (hv : ∀ x ix u, varT x ix = some u → (Exp.var x ix).eval e = msgVal (u.eval ν inp ρ))
    (hn : ∀ s a i, nameT s a = some i →
      a.eval e = (⟨SqTy.name s, ν s i⟩ : Val (sqSigX N F X))) :
    ∀ (m : Exp (sqSigX N F X)) (u : STm N F V), m.toSTm varT nameT = some u →
      m.eval e = msgVal (u.eval ν inp ρ)
  | .var x ix, u, h => hv x ix u h
  | .idx _, _, h => by simp [Exp.toSTm] at h
  | .cell _, _, h => by simp [Exp.toSTm] at h
  | .isDef _ _, _, h => by simp [Exp.toSTm] at h
  | .app f args, u, h => by
    by_cases hna : ∃ s a, (f : SqFn N F X) = .nameMsg s ∧ args = [a]
    · obtain ⟨s, a, rfl, rfl⟩ := hna
      simp only [Exp.toSTm, Option.map_eq_some_iff] at h
      obtain ⟨i, hi, rfl⟩ := h
      simp only [Exp.eval, Exp.evalList, hn _ _ _ hi, sqSig_interp]
      rfl
    · rw [Exp.toSTm] at h
      · obtain ⟨us, hus, hu⟩ := Option.bind_eq_some_iff.mp h
        rw [Exp.eval, Exp.evalList_toSTm hv hn _ us hus]
        exact congrArg msgVal (sqInterp_of_sqApp ν inp ρ _ us u hu)
      · exact fun s a hs ha => hna ⟨s, a, hs, ha⟩

/-- `Exp.eval_toSTm` on lists of expressions. -/
theorem Exp.evalList_toSTm
    (hv : ∀ x ix u, varT x ix = some u → (Exp.var x ix).eval e = msgVal (u.eval ν inp ρ))
    (hn : ∀ s a i, nameT s a = some i →
      a.eval e = (⟨SqTy.name s, ν s i⟩ : Val (sqSigX N F X))) :
    ∀ (ms : List (Exp (sqSigX N F X))) (us : List (STm N F V)),
      Exp.toSTmList varT nameT ms = some us →
      Exp.evalList e ms = us.map fun u => msgVal (u.eval ν inp ρ)
  | [], us, h => by
    simp only [Exp.toSTmList, Option.some.injEq] at h
    subst h; rfl
  | m :: ms, us, h => by
    simp only [Exp.toSTmList, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, us', hus', rfl⟩ := h
    rw [Exp.evalList, Exp.eval_toSTm hv hn m u hu, Exp.evalList_toSTm hv hn ms us' hus',
      List.map_cons]

end

end EvalToSTm

end CatCrypt.GameLang

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.GameLang

variable {N : NameSig} {F : FunSig N} {X : SqExt N F}

/-- **Round trip**: when `varT` reads each variable expression back as its variable and the
input expression as the input, and `nameT` reads each name expression back as its index,
translating a term to an expression and back gives the term. -/
theorem STm.toSTm_toExp {V : Type} (nameE : (s : N.Sym) → N.Idx s → Exp (sqSigX N F X))
    (inpE : Exp (sqSigX N F X)) (varE : V → Exp (sqSigX N F X))
    (varT : Var → List (Exp (sqSigX N F X)) → Option (STm N F V))
    (nameT : (s : N.Sym) → Exp (sqSigX N F X) → Option (N.Idx s))
    (hv : ∀ x, (varE x).toSTm varT nameT = some (.var x))
    (hi : inpE.toSTm varT nameT = some .input)
    (hn : ∀ s i, nameT s (nameE s i) = some i) (t : STm N F V) :
    (t.toExp nameE inpE varE).toSTm varT nameT = some t := by
  induction t <;> simp_all [STm.toExp, Exp.toSTm, Exp.toSTmList, sqApp]

/-! ## Codes of action instances, history variables and cells -/

/-- The history variables of an action instance: the marker of its execution, its input, its
output and its `exec` value. -/
inductive SqHistVar where
  /-- The marker of the execution of the instance. -/
  | done
  /-- The input of the instance. -/
  | input
  /-- The output of the instance. -/
  | output
  /-- The `exec` value of the instance. -/
  | exec
  deriving DecidableEq

/-- The four history variables. -/
instance : Fintype SqHistVar :=
  ⟨{.done, .input, .output, .exec}, fun x => by cases x <;> simp⟩

/-- The code of an action instance: its position in an enumeration of the finite type of
action instances. -/
noncomputable def ActSig.instCode (A : ActSig) (x : (a : A.Act) × A.Ix a) : ℕ :=
  Fintype.equivFin ((a : A.Act) × A.Ix a) x

/-- The variable of the history variable `k` of the action instance `x`: the position of
`(k, x)` in an enumeration of the finite type of such pairs. -/
noncomputable def ActSig.varCode (A : ActSig) (k : SqHistVar) (x : (a : A.Act) × A.Ix a) :
    Var :=
  Fintype.equivFin (SqHistVar × ((a : A.Act) × A.Ix a)) (k, x)

/-- The package cell of the `exec` value: the cell `0`. -/
abbrev sqExecCell : CellId := 0

/-- The package cell of the value of the protocol cell `r`: `1 + 2 · n` for the position `n` of
`r` in an enumeration of the cell references. -/
noncomputable def CellSig.valCode (C : CellSig) (r : CRef C) : CellId :=
  1 + 2 * (Fintype.equivFin (CRef C) r : ℕ)

/-- The package cell of the flag that the protocol cell `r` has been assigned: `2 + 2 · n` for
the position `n` of `r` in an enumeration of the cell references. -/
noncomputable def CellSig.setCode (C : CellSig) (r : CRef C) : CellId :=
  2 + 2 * (Fintype.equivFin (CRef C) r : ℕ)

/-- Distinct action instances have distinct codes. -/
theorem ActSig.instCode_injective (A : ActSig) : Function.Injective A.instCode :=
  fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h)

/-- Equal variables have the same history variable and the same action instance. -/
theorem ActSig.varCode_injective (A : ActSig) {k k' : SqHistVar}
    {x x' : (a : A.Act) × A.Ix a} (h : A.varCode k x = A.varCode k' x') : k = k' ∧ x = x' :=
  Prod.ext_iff.mp ((Fintype.equivFin _).injective (Fin.ext h))

/-- Distinct cell references have distinct value cells. -/
theorem CellSig.valCode_injective (C : CellSig) : Function.Injective C.valCode := by
  intro r r' h
  exact (Fintype.equivFin _).injective (Fin.ext (by unfold valCode at h; grind))

/-- Distinct cell references have distinct flag cells. -/
theorem CellSig.setCode_injective (C : CellSig) : Function.Injective C.setCode := by
  intro r r' h
  exact (Fintype.equivFin _).injective (Fin.ext (by unfold setCode at h; grind))

/-- A value cell is not a flag cell. -/
theorem CellSig.valCode_ne_setCode (C : CellSig) (r r' : CRef C) : C.valCode r ≠ C.setCode r' := by
  unfold valCode setCode; grind

/-- A value cell is not the `exec` cell. -/
theorem CellSig.valCode_ne_exec (C : CellSig) (r : CRef C) : C.valCode r ≠ sqExecCell := by
  unfold valCode; grind

/-- A flag cell is not the `exec` cell. -/
theorem CellSig.setCode_ne_exec (C : CellSig) (r : CRef C) : C.setCode r ≠ sqExecCell := by
  unfold setCode; grind

end CatCrypt.Crypto.SquirrelLogic

/-! ## Bodies that return templates -/

namespace CatCrypt.GameLang

open CatCrypt.Crypto.CryptoVerifLogic (CvIface)

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-- Whether every path of a body ends in a `return` of terms admitted by `ok`, a `yield` or an
abort, with no draw, `find`, `get` or call of an imported oracle on the way: the body computes
its result deterministically from the arguments, the arrays and the cells. -/
def Body.returnsTemplates (ok : Exp S → Bool) : Body S Imp → Bool
  | .ret ms _ => ms.all ok
  | .yield => true
  | .abort _ => true
  | .sample .. => false
  | .find .. => false
  | .get .. => false
  | .call .. => false
  | .assign _ _ k => k.returnsTemplates ok
  | .setCell _ _ k => k.returnsTemplates ok
  | .event _ _ k => k.returnsTemplates ok
  | .insert _ _ k => k.returnsTemplates ok
  | .letPat _ _ k₁ k₂ => k₁.returnsTemplates ok && k₂.returnsTemplates ok
  | .ite _ k₁ k₂ => k₁.returnsTemplates ok && k₂.returnsTemplates ok
  | .hybrid _ _ k₁ k₂ => k₁.returnsTemplates ok && k₂.returnsTemplates ok

/-- Whether every oracle body of an oracle set returns templates (`Body.returnsTemplates`). -/
def OSet.returnsTemplates (ok : Exp S → Bool) : OSet S Imp I → Bool
  | .nil => true
  | .par Q₁ Q₂ => Q₁.returnsTemplates ok && Q₂.returnsTemplates ok
  | .repl _ _ Q => Q.returnsTemplates ok
  | .decl _ _ b _ => b.returnsTemplates ok

/-- Whether every oracle body of a package, in its initial oracle set and in the oracle set of
each site, returns templates (`Body.returnsTemplates`). The draws of the first activation are
not oracle bodies. -/
def Pkg.returnsTemplates (ok : Exp S → Bool) (P : Pkg S Imp I) : Bool :=
  P.oracles.returnsTemplates ok && P.sites.all fun s => s.2.returnsTemplates ok

/-- A body that returns templates draws no random value. -/
theorem Body.hasSample_eq_false_of_returnsTemplates (ok : Exp S → Bool) :
    ∀ b : Body S Imp, b.returnsTemplates ok = true → b.hasSample = false
  | .ret .., _ => by simp [Body.hasSample]
  | .yield, _ => by simp [Body.hasSample]
  | .abort _, _ => by simp [Body.hasSample]
  | .sample .., h => by simp [Body.returnsTemplates] at h
  | .find .., h => by simp [Body.returnsTemplates] at h
  | .get .., h => by simp [Body.returnsTemplates] at h
  | .call .., h => by simp [Body.returnsTemplates] at h
  | .assign _ _ k, h => by
    simp [Body.hasSample, Body.hasSample_eq_false_of_returnsTemplates ok k h]
  | .setCell _ _ k, h => by
    simp [Body.hasSample, Body.hasSample_eq_false_of_returnsTemplates ok k h]
  | .event _ _ k, h => by
    simp [Body.hasSample, Body.hasSample_eq_false_of_returnsTemplates ok k h]
  | .insert _ _ k, h => by
    simp [Body.hasSample, Body.hasSample_eq_false_of_returnsTemplates ok k h]
  | .letPat _ _ k₁ k₂, h => by
    simp only [Body.returnsTemplates, Bool.and_eq_true] at h
    simp [Body.hasSample, Body.hasSample_eq_false_of_returnsTemplates ok k₁ h.1,
      Body.hasSample_eq_false_of_returnsTemplates ok k₂ h.2]
  | .ite _ k₁ k₂, h => by
    simp only [Body.returnsTemplates, Bool.and_eq_true] at h
    simp [Body.hasSample, Body.hasSample_eq_false_of_returnsTemplates ok k₁ h.1,
      Body.hasSample_eq_false_of_returnsTemplates ok k₂ h.2]
  | .hybrid _ _ k₁ k₂, h => by
    simp only [Body.returnsTemplates, Bool.and_eq_true] at h
    simp [Body.hasSample, Body.hasSample_eq_false_of_returnsTemplates ok k₁ h.1,
      Body.hasSample_eq_false_of_returnsTemplates ok k₂ h.2]

/-- An oracle set whose bodies return templates draws no random value. -/
theorem OSet.hasSample_eq_false_of_returnsTemplates (ok : Exp S → Bool) (Q : OSet S Imp I)
    (h : Q.returnsTemplates ok = true) : Q.hasSample = false := by
  induction Q with
  | nil => rfl
  | par Q₁ Q₂ ih₁ ih₂ =>
    simp only [OSet.returnsTemplates, Bool.and_eq_true] at h
    simp [OSet.hasSample, ih₁ h.1, ih₂ h.2]
  | repl i n Q ih => exact ih h
  | decl o xs b g => exact Body.hasSample_eq_false_of_returnsTemplates ok b h

end CatCrypt.GameLang

