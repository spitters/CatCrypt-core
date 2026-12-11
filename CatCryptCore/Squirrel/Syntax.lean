/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Logic.Function.Basic

/-!
# Terms and protocols of Squirrel's computational logic

The syntax of the logic of the Squirrel prover (Baelde, Delaune, Jacomme, Koutsos, Moreau,
IEEE S&P 2021; Baelde, Koutsos, Lallemand, LICS 2023): messages and terms over finitely many
names, whose values are drawn uniformly, and protocols given by a condition, an output and
dependencies for every action instance.

## Main results

* `NameSig`, `NameVal` — name symbols, the finite index type of each symbol and the finite
  nonempty type of its values. A name `n[i]` is a symbol with an index; `NameVal N` assigns a value to every
  name.
* `Msg N D` — messages: name values, data of type `D`, Booleans, pairs and the empty message.
* `FunSig N` — function symbols and keyed hash symbols with their interpretations on messages.
* `STm N F V` — terms over names, function symbols, hashes, pairs, projections, conditionals,
  equality, the input of the current action and variables of type `V`. Protocol terms have
  `V = Empty`; a context with one hole has `V = Unit`.
* `STm.eval` — the value of a term at a valuation of the names, an input and a valuation of the
  variables, one equation per constructor.
* `STm.bind` — substitution of terms for variables; `STm.eval_bind`.
* `STm.occurs`, `STm.nameFree` — occurrence of a name; terms reading no name. A name-free term
  evaluates independently of the valuation (`STm.eval_nameFree`), and a term evaluates equally at
  two valuations that agree on the names occurring in it (`STm.eval_congr`). A name that occurs
  in no term of a substitution nor in the term does not occur in the substituted term
  (`STm.occurs_bind_eq_false`).
* `ActSig`, `SqProto` — an action signature (finitely many actions and the finite index type of
  each action, with decidable equality) and a
  protocol: a condition and an output for every action instance, and a dependency relation
  between action instances.
* `SqProto.mapOut`, `SqProto.withOut` — the protocol with every output put into a context, and
  the protocol with the outputs of one action replaced.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

/-! ## Names and messages -/

/-- A name signature: name symbols `Sym`, the index type `Idx s` of the symbol `s` and the type
`Val s` of its values. The index types are finite, so that a valuation of all names is drawn
uniformly at once. -/
structure NameSig where
  /-- Name symbols. -/
  Sym : Type
  /-- Index type of a symbol. -/
  Idx : Sym → Type
  /-- Value type of a symbol. -/
  Val : Sym → Type
  /-- Finitely many symbols. -/
  [symFin : Fintype Sym]
  /-- Decidable equality of symbols. -/
  [symDec : DecidableEq Sym]
  /-- Finitely many indices. -/
  [idxFin : ∀ s, Fintype (Idx s)]
  /-- Decidable equality of indices. -/
  [idxDec : ∀ s, DecidableEq (Idx s)]
  /-- Finitely many values. -/
  [valFin : ∀ s, Fintype (Val s)]
  /-- At least one value. -/
  [valNe : ∀ s, Nonempty (Val s)]

attribute [instance] NameSig.symFin NameSig.symDec NameSig.idxFin NameSig.idxDec NameSig.valFin
  NameSig.valNe

/-- A valuation of the names: a value for every symbol and index. -/
abbrev NameVal (N : NameSig) := (s : N.Sym) → N.Idx s → N.Val s

/-- Messages over the name values of `N` and data of type `D`. -/
inductive Msg (N : NameSig) (D : Type) where
  /-- The value of a name of symbol `s`. -/
  | name (s : N.Sym) (v : N.Val s)
  /-- A datum. -/
  | dat (d : D)
  /-- A Boolean. -/
  | bool (b : Bool)
  /-- A pair. -/
  | pair (a b : Msg N D)
  /-- The empty message. -/
  | empty

namespace Msg

variable {N : NameSig} {D : Type}

/-- First projection; the empty message on a message that is not a pair. -/
def fst : Msg N D → Msg N D
  | pair a _ => a
  | _ => empty

/-- Second projection; the empty message on a message that is not a pair. -/
def snd : Msg N D → Msg N D
  | pair _ b => b
  | _ => empty

/-- Whether a message is the Boolean `true`. -/
def isTrue : Msg N D → Bool
  | bool b => b
  | _ => false

end Msg

/-- A function signature over the names `N`: the data type `D` of messages, function symbols
`Fn` and hash symbols `Hs`, with their interpretations on messages. A hash takes a message and a
key. -/
structure FunSig (N : NameSig) where
  /-- Data type of messages. -/
  D : Type
  /-- Function symbols. -/
  Fn : Type
  /-- Hash symbols. -/
  Hs : Type
  /-- Interpretation of a function symbol. -/
  fn : Fn → Msg N D → Msg N D
  /-- Interpretation of a hash symbol: message, then key. -/
  hash : Hs → Msg N D → Msg N D → Msg N D

/-! ## Terms -/

/-- Terms over the names `N`, the function signature `F` and variables of type `V`. -/
inductive STm (N : NameSig) (F : FunSig N) (V : Type) where
  /-- The name `s[i]`. -/
  | name (s : N.Sym) (i : N.Idx s)
  /-- A constant datum. -/
  | cst (d : F.D)
  /-- A Boolean constant. -/
  | bool (b : Bool)
  /-- A function symbol applied to a term. -/
  | fn (f : F.Fn) (t : STm N F V)
  /-- The hash `h(t, k)` of `t` under the key `k`. -/
  | hash (h : F.Hs) (t k : STm N F V)
  /-- A pair. -/
  | pair (t u : STm N F V)
  /-- First projection. -/
  | fst (t : STm N F V)
  /-- Second projection. -/
  | snd (t : STm N F V)
  /-- `if c then t else e`. -/
  | ite (c t e : STm N F V)
  /-- The Boolean `t = u`. -/
  | eq (t u : STm N F V)
  /-- The input of the current action. -/
  | input
  /-- A variable. -/
  | var (x : V)

namespace STm

variable {N : NameSig} {F : FunSig N} {V W : Type}

open Classical in
/-- The value of a term at the valuation `ν` of the names, the input `inp` and the valuation
`ρ` of the variables. -/
noncomputable def eval (ν : NameVal N) (inp : Msg N F.D) (ρ : V → Msg N F.D) :
    STm N F V → Msg N F.D
  | name s i => .name s (ν s i)
  | cst d => .dat d
  | bool b => .bool b
  | fn f t => F.fn f (t.eval ν inp ρ)
  | hash h t k => F.hash h (t.eval ν inp ρ) (k.eval ν inp ρ)
  | pair t u => .pair (t.eval ν inp ρ) (u.eval ν inp ρ)
  | fst t => (t.eval ν inp ρ).fst
  | snd t => (t.eval ν inp ρ).snd
  | ite c t e => if (c.eval ν inp ρ).isTrue then t.eval ν inp ρ else e.eval ν inp ρ
  | eq t u => .bool (decide (t.eval ν inp ρ = u.eval ν inp ρ))
  | input => inp
  | var x => ρ x

/-- Substitution of the term `σ x` for every variable `x`. -/
def bind (σ : V → STm N F W) : STm N F V → STm N F W
  | name s i => name s i
  | cst d => cst d
  | bool b => bool b
  | fn f t => fn f (t.bind σ)
  | hash h t k => hash h (t.bind σ) (k.bind σ)
  | pair t u => pair (t.bind σ) (u.bind σ)
  | fst t => fst (t.bind σ)
  | snd t => snd (t.bind σ)
  | ite c t e => ite (c.bind σ) (t.bind σ) (e.bind σ)
  | eq t u => eq (t.bind σ) (u.bind σ)
  | input => input
  | var x => σ x

/-- Whether the name `s[x]` occurs in a term. -/
def occurs (s : N.Sym) (x : N.Idx s) : STm N F V → Bool
  | name s' x' => decide ((⟨s', x'⟩ : (s : N.Sym) × N.Idx s) = ⟨s, x⟩)
  | cst _ => false
  | bool _ => false
  | fn _ t => t.occurs s x
  | hash _ t k => t.occurs s x || k.occurs s x
  | pair t u => t.occurs s x || u.occurs s x
  | fst t => t.occurs s x
  | snd t => t.occurs s x
  | ite c t e => c.occurs s x || t.occurs s x || e.occurs s x
  | eq t u => t.occurs s x || u.occurs s x
  | input => false
  | var _ => false

/-- Whether a term reads no name. -/
def nameFree : STm N F V → Bool
  | name _ _ => false
  | cst _ => true
  | bool _ => true
  | fn _ t => t.nameFree
  | hash _ t k => t.nameFree && k.nameFree
  | pair t u => t.nameFree && u.nameFree
  | fst t => t.nameFree
  | snd t => t.nameFree
  | ite c t e => c.nameFree && t.nameFree && e.nameFree
  | eq t u => t.nameFree && u.nameFree
  | input => true
  | var _ => true

/-- Evaluation commutes with substitution. -/
theorem eval_bind (σ : V → STm N F W) (ν : NameVal N) (inp : Msg N F.D) (ρ : W → Msg N F.D)
    (t : STm N F V) :
    (t.bind σ).eval ν inp ρ = t.eval ν inp (fun x => (σ x).eval ν inp ρ) := by
  induction t <;> simp_all [bind, eval]

/-- A term evaluates equally at two valuations that agree on the names occurring in it. -/
theorem eval_congr {ν ν' : NameVal N} (inp : Msg N F.D) (ρ : V → Msg N F.D) (t : STm N F V)
    (h : ∀ s x, t.occurs s x = true → ν s x = ν' s x) :
    t.eval ν inp ρ = t.eval ν' inp ρ := by
  induction t <;> simp_all [eval, occurs]

/-- No name occurs in a name-free term. -/
theorem occurs_eq_false_of_nameFree {t : STm N F V} (ht : t.nameFree = true) (s : N.Sym)
    (x : N.Idx s) : t.occurs s x = false := by
  induction t <;> simp_all [nameFree, occurs]

/-- A name-free term evaluates independently of the valuation of the names. -/
theorem eval_nameFree {t : STm N F V} (ht : t.nameFree = true) (ν ν' : NameVal N)
    (inp : Msg N F.D) (ρ : V → Msg N F.D) : t.eval ν inp ρ = t.eval ν' inp ρ :=
  eval_congr inp ρ t fun s x hx => by simp [occurs_eq_false_of_nameFree ht s x] at hx

/-- A name that occurs neither in a term nor in the terms substituted for its variables does not
occur in the substituted term. -/
theorem occurs_bind_eq_false (s : N.Sym) (y : N.Idx s) (σ : V → STm N F W)
    (hσ : ∀ x, (σ x).occurs s y = false) (t : STm N F V) (ht : t.occurs s y = false) :
    (t.bind σ).occurs s y = false := by
  induction t <;> simp_all [bind, occurs]

end STm

/-! ## Protocols -/

/-- An action signature: actions and the index type of each action, both finite with decidable
equality. -/
structure ActSig where
  /-- Actions. -/
  Act : Type
  /-- Index type of an action. -/
  Ix : Act → Type
  /-- Finitely many actions. -/
  [actFin : Fintype Act]
  /-- Decidable equality of actions. -/
  [actDec : DecidableEq Act]
  /-- Finitely many indices of each action. -/
  [ixFin : ∀ a, Fintype (Ix a)]
  /-- Decidable equality of the indices of each action. -/
  [ixDec : ∀ a, DecidableEq (Ix a)]

attribute [instance] ActSig.actFin ActSig.actDec ActSig.ixFin ActSig.ixDec

/-- A protocol of Squirrel: for every action instance `(a, i)` a condition `cond a i` and an
output `out a i`, terms that read the input of the action, and the dependency relation:
`dep a i b j = true` when the instance `(b, j)` precedes `(a, i)` in every trace. -/
structure SqProto (N : NameSig) (F : FunSig N) (A : ActSig) where
  /-- Condition of an action instance. -/
  cond : (a : A.Act) → A.Ix a → STm N F Empty
  /-- Output of an action instance. -/
  out : (a : A.Act) → A.Ix a → STm N F Empty
  /-- Dependencies: `(b, j)` precedes `(a, i)`. -/
  dep : (a : A.Act) → A.Ix a → (b : A.Act) → A.Ix b → Bool

namespace SqProto

variable {N : NameSig} {F : FunSig N} {A : ActSig}

/-- The protocol with every output put into the context `C`, whose variable is the output. -/
def mapOut (P : SqProto N F A) (C : STm N F Unit) : SqProto N F A where
  cond := P.cond
  out a i := C.bind fun _ => P.out a i
  dep := P.dep

open Classical in
/-- The protocol with the outputs of the action `a` replaced by `t`. -/
noncomputable def withOut (P : SqProto N F A) (a : A.Act) (t : A.Ix a → STm N F Empty) :
    SqProto N F A where
  cond := P.cond
  out := Function.update P.out a t
  dep := P.dep

end SqProto

end CatCrypt.Crypto.SquirrelLogic
