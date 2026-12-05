/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.CryptoEquiv

/-!
# First-order matching and the matching of a context against an equivalence

A class `FOTerm` describes terms with a head symbol, arguments and variables. The matcher
`FOTerm.matchT` takes a pattern, a term and a predicate for the variables of the pattern that may
be bound, and returns a list of bindings; a bound variable occurring twice must meet equal terms.
`FOTerm.matchT_sound` states that the returned bindings instantiate the pattern to the term. The
instance for the expressions of the game language reads a variable at the empty index list as a
variable and every other expression as a head symbol with arguments.

`matchCtx` proposes a context for the `crypto` step: given the equivalence `E`, a list of its
operations and a game `G`, it keeps the draws and cells of `G` after the keys and cells of the
left side package of `E` at grade `0`, and replaces each piece of a body of `G` that has the form
of the body of the declaration of an operation at a call site (`Body.callAt`), with the
arguments `M̃` for the argument variables, by the call of that operation on `M̃`. The body matcher
`Body.matchCall` follows the draws, assignments, cell writes and tests of the declaration; the
temporaries are tagged by the variables read off its first return, and every return meets the
assignments to these variables followed by one continuation, equal in all branches. In the
package the arguments are read at the call index; the matcher reads them as pattern variables.
The result is a proposal: `crypto` checks that the context plugged with the left side is `G`, so
the matcher is outside the trusted base.

## Main results

* `FOView`, `FOTerm` — the view of a term, and terms with a head symbol, arguments and variables.
* `FOTerm.matchT`, `FOTerm.matchList`, `FOTerm.matchTerm` — the matcher on terms and on lists.
* `FOTerm.matchT_sound`, `FOTerm.matchTerm_sound` — a returned list of bindings instantiates the
  pattern to the term.
* `ExpHead`, `instFOTermExp` — the instance for the expressions of the game language.
* `Body.retVars`, `Body.matchSide`, `Body.matchCall`, `callOfB` — the body matcher.
* `ctxBodyF`, `ctxBody`, `ctxOSet`, `matchCtx` — the proposal of a context.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

/-! ## Terms with a head symbol, arguments and variables -/

/-- The view of a term: a variable, or a head symbol with arguments. -/
inductive FOView (T Head : Type) where
  /-- A variable. -/
  | var (x : ℕ)
  /-- A head symbol with its arguments. -/
  | app (h : Head) (args : List T)

/-- **Terms with a head symbol, arguments and variables.** `view` reads a term, `mkApp` builds
the term of a head symbol and arguments, and `inst` replaces the variables that a map assigns. -/
class FOTerm (T : Type) where
  /-- Head symbols. -/
  Head : Type
  /-- Head symbols have decidable equality. -/
  [decHead : DecidableEq Head]
  /-- Terms have decidable equality. -/
  [decT : DecidableEq T]
  /-- The size of a term; the matcher descends at most this many levels. -/
  size : T → ℕ
  /-- The view of a term. -/
  view : T → FOView T Head
  /-- The term of a head symbol and arguments. -/
  mkApp : Head → List T → T
  /-- The replacement of the variables that `σ` assigns. -/
  inst : (ℕ → Option T) → T → T
  /-- A term viewed as a head symbol with arguments is built from them. -/
  mkApp_view : ∀ (t : T) (h : Head) (ts : List T), view t = .app h ts → mkApp h ts = t
  /-- `inst` at a variable. -/
  inst_var : ∀ (σ : ℕ → Option T) (t : T) (x : ℕ), view t = .var x → inst σ t = (σ x).getD t
  /-- `inst` at a head symbol with arguments. -/
  inst_app : ∀ (σ : ℕ → Option T) (t : T) (h : Head) (ts : List T), view t = .app h ts →
    inst σ t = mkApp h (ts.map (inst σ))

set_option warn.classDefReducibility false in
attribute [instance] FOTerm.decHead FOTerm.decT

namespace FOTerm

variable {T : Type} [FOTerm T]

/-- A list of bindings of variables to terms. -/
abbrev Bindings (T : Type) := List (ℕ × T)

/-- A matcher `f` of terms applied along two lists of terms of equal length, threading the
bindings. -/
def matchListWith (f : T → T → Bindings T → Option (Bindings T)) :
    List T → List T → Bindings T → Option (Bindings T)
  | [], [], σ => some σ
  | p :: ps, t :: ts, σ =>
    match f p t σ with
    | some σ' => matchListWith f ps ts σ'
    | none => none
  | _, _, _ => none

/-- The matcher: the pattern `p` against the term `t` with at most `n` levels, extending the
bindings `σ`. The variables `x` with `isPV x` are bound; another variable of the pattern must
equal the term. -/
def matchT (isPV : ℕ → Bool) : ℕ → T → T → Bindings T → Option (Bindings T)
  | 0, _, _, _ => none
  | n + 1, p, t, σ =>
    match view p with
    | .var x =>
      if isPV x then
        match σ.lookup x with
        | some u => if u = t then some σ else none
        | none => some ((x, t) :: σ)
      else if p = t then some σ else none
    | .app h ps =>
      match view t with
      | .app h' ts => if h = h' then matchListWith (matchT isPV n) ps ts σ else none
      | .var _ => none

/-- The matcher on lists of terms of equal length. -/
def matchList (isPV : ℕ → Bool) (n : ℕ) : List T → List T → Bindings T → Option (Bindings T) :=
  matchListWith (matchT isPV n)

/-- The matcher with as many levels as the size of the pattern, from the empty bindings. -/
def matchTerm (isPV : ℕ → Bool) (p t : T) : Option (Bindings T) :=
  matchT isPV (size p + 1) p t []

/-- The bindings keep no binding of a variable that is not bound. -/
def Inv (isPV : ℕ → Bool) (σ : Bindings T) : Prop :=
  ∀ x, isPV x = false → σ.lookup x = none

/-- The bindings `σ'` keep every binding of `σ`. -/
def Ext (σ σ' : Bindings T) : Prop :=
  ∀ x u, σ.lookup x = some u → σ'.lookup x = some u

omit [FOTerm T] in
theorem Ext.refl (σ : Bindings T) : Ext σ σ := fun _ _ h => h

omit [FOTerm T] in
theorem Ext.trans {σ σ' σ'' : Bindings T} (h : Ext σ σ') (h' : Ext σ' σ'') : Ext σ σ'' :=
  fun x u hu => h' x u (h x u hu)

/-- The map `ρ` assigns every binding of `σ`. -/
def Agree (σ : Bindings T) (ρ : ℕ → Option T) : Prop :=
  ∀ x u, σ.lookup x = some u → ρ x = some u

omit [FOTerm T] in
theorem Agree.of_ext {σ σ' : Bindings T} {ρ : ℕ → Option T} (h : Ext σ σ') (h' : Agree σ' ρ) :
    Agree σ ρ := fun x u hu => h' x u (h x u hu)

/-- The map `ρ` assigns nothing to a variable that is not bound. -/
def NoPV (isPV : ℕ → Bool) (ρ : ℕ → Option T) : Prop :=
  ∀ x, isPV x = false → ρ x = none

/-- The soundness statement of the matcher at `n` levels: the bindings extend the earlier ones,
and every map that assigns them, and nothing to a variable that is not bound, instantiates the
pattern to the term. -/
def TSound (isPV : ℕ → Bool) (n : ℕ) : Prop :=
  ∀ (p t : T) (σ σ' : Bindings T), Inv isPV σ → matchT isPV n p t σ = some σ' →
    Ext σ σ' ∧ Inv isPV σ' ∧ ∀ ρ, Agree σ' ρ → NoPV isPV ρ → inst ρ p = t

/-- The soundness statement of the list matcher at `n` levels. -/
def LSound (isPV : ℕ → Bool) (n : ℕ) : Prop :=
  ∀ (ps ts : List T) (σ σ' : Bindings T), Inv isPV σ → matchList isPV n ps ts σ = some σ' →
    Ext σ σ' ∧ Inv isPV σ' ∧ ∀ ρ, Agree σ' ρ → NoPV isPV ρ → ps.map (inst ρ) = ts

theorem lsound_of_tsound (isPV : ℕ → Bool) (n : ℕ) (h : TSound (T := T) isPV n) :
    LSound (T := T) isPV n := by
  intro ps
  induction ps with
  | nil =>
    intro ts σ σ' hi hm
    cases ts with
    | nil =>
      simp only [matchList, matchListWith, Option.some.injEq] at hm
      subst hm
      exact ⟨Ext.refl _, hi, fun _ _ _ => rfl⟩
    | cons => simp [matchList, matchListWith] at hm
  | cons p ps ih =>
    intro ts σ σ' hi hm
    cases ts with
    | nil => simp [matchList, matchListWith] at hm
    | cons t ts =>
      simp only [matchList, matchListWith] at hm
      rcases hmt : matchT isPV n p t σ with _ | σ₁
      · simp [hmt] at hm
      · rw [hmt] at hm
        simp only at hm
        obtain ⟨e₁, i₁, h₁⟩ := h p t σ σ₁ hi hmt
        obtain ⟨e₂, i₂, h₂⟩ := ih ts σ₁ σ' i₁ hm
        refine ⟨e₁.trans e₂, i₂, fun ρ hρ hn => ?_⟩
        simp only [List.map_cons]
        rw [h₁ ρ (hρ.of_ext e₂) hn, h₂ ρ hρ hn]

/-- **Soundness of the matcher.** The bindings returned at any number of levels extend the
earlier ones, keep no binding of a variable that is not bound, and instantiate the pattern to
the term under every map that assigns them and nothing to a variable that is not bound. -/
theorem tsound (isPV : ℕ → Bool) (n : ℕ) : TSound (T := T) isPV n := by
  induction n with
  | zero => intro p t σ σ' _ hm; simp [matchT] at hm
  | succ n ih =>
    have hl := lsound_of_tsound isPV n ih
    intro p t σ σ' hi hm
    rw [matchT] at hm
    rcases hv : view p with x | ⟨h, ps⟩
    · rw [hv] at hm
      dsimp only at hm
      by_cases hp : isPV x = true
      · simp only [hp, ↓reduceIte] at hm
        rcases hl : σ.lookup x with _ | u
        · rw [hl] at hm
          simp only [Option.some.injEq] at hm
          subst hm
          refine ⟨?_, ?_, ?_⟩
          · intro y w hw
            have hyx : (y == x) = false := by
              by_contra hc
              simp only [Bool.not_eq_false, beq_iff_eq] at hc
              subst hc
              rw [hl] at hw
              cases hw
            simp [List.lookup, hyx, hw]
          · intro y hy
            have hyx : (y == x) = false := by
              by_contra hc
              simp only [Bool.not_eq_false, beq_iff_eq] at hc
              subst hc
              simp_all
            simp [List.lookup, hyx, hi y hy]
          · intro ρ hρ _
            rw [inst_var ρ p x hv, hρ x t (by simp [List.lookup])]
            rfl
        · rw [hl] at hm
          by_cases hu : u = t
          · simp only [hu, ↓reduceIte, Option.some.injEq] at hm
            subst hm
            subst hu
            refine ⟨Ext.refl _, hi, fun ρ hρ _ => ?_⟩
            rw [inst_var ρ p x hv, hρ x u hl]
            rfl
          · simp [hu] at hm
      · have hp' : isPV x = false := by simpa using hp
        simp only [hp', Bool.false_eq_true, ↓reduceIte] at hm
        by_cases hpt : p = t
        · simp only [hpt, ↓reduceIte, Option.some.injEq] at hm
          subst hm
          refine ⟨Ext.refl _, hi, fun ρ _ hn => ?_⟩
          rw [inst_var ρ p x hv, hn x hp']
          simp [hpt]
        · simp [hpt] at hm
    · rw [hv] at hm
      rcases hw : view t with y | ⟨h', ts⟩
      · rw [hw] at hm; simp at hm
      · rw [hw] at hm
        by_cases hh : h = h'
        · subst hh
          simp only [↓reduceIte] at hm
          obtain ⟨e, i, hs⟩ := hl ps ts σ σ' hi hm
          refine ⟨e, i, fun ρ hρ hn => ?_⟩
          rw [inst_app ρ p h ps hv, hs ρ hρ hn]
          exact mkApp_view t h ts hw
        · simp [hh] at hm

/-- **Soundness of `matchTerm`.** The bindings returned instantiate the pattern to the term
under every map that assigns them and nothing to a variable that is not bound. -/
theorem matchTerm_sound (isPV : ℕ → Bool) (p t : T) (σ : Bindings T)
    (h : matchTerm isPV p t = some σ) (ρ : ℕ → Option T) (hρ : Agree σ ρ) (hn : NoPV isPV ρ) :
    inst ρ p = t :=
  (tsound isPV _ p t [] σ (fun _ _ => rfl) h).2.2 ρ hρ hn

/-- The matcher on lists of terms, with as many levels as the total size of the patterns. -/
def matchTerms (isPV : ℕ → Bool) (ps ts : List T) : Option (Bindings T) :=
  matchList isPV ((ps.map size).sum + 1) ps ts []

/-- **Soundness of `matchTerms`.** The bindings returned instantiate the patterns to the
terms under every map that assigns them and nothing to a variable that is not bound. -/
theorem matchTerms_sound (isPV : ℕ → Bool) (ps ts : List T) (σ : Bindings T)
    (h : matchTerms isPV ps ts = some σ) (ρ : ℕ → Option T) (hρ : Agree σ ρ)
    (hn : NoPV isPV ρ) : ps.map (inst ρ) = ts :=
  (lsound_of_tsound isPV _ (tsound isPV _) ps ts [] σ (fun _ _ => rfl) h).2.2 ρ hρ hn

end FOTerm

/-! ## The instance for the expressions of the game language -/

/-- Head symbols of the expressions of the game language. A variable read at a non-empty index
list, a replication index, a cell, a definedness test and a function application have a head
symbol. -/
inductive ExpHead (S : CvSig) where
  /-- A function symbol. -/
  | fn (f : S.Fn)
  /-- A variable read at an index list. -/
  | varIx (x : Var)
  /-- A replication index. -/
  | idx (i : RepIdx)
  /-- A cell. -/
  | cell (c : CellId)
  /-- A definedness test of a variable. -/
  | isDef (x : Var)
  deriving DecidableEq

variable {S : CvSig}

mutual

/-- The size of an expression: the number of its nodes. -/
def Exp.sz : Exp S → ℕ
  | .var _ ix => Exp.szList ix + 1
  | .idx _ => 1
  | .cell _ => 1
  | .isDef _ ix => Exp.szList ix + 1
  | .app _ args => Exp.szList args + 1

/-- The sum of the sizes of a list of expressions. -/
def Exp.szList : List (Exp S) → ℕ
  | [] => 0
  | m :: ms => m.sz + Exp.szList ms

end

/-- The view of an expression: a variable read at the empty index list is a variable. -/
def Exp.foView : Exp S → FOView (Exp S) (ExpHead S)
  | .var x [] => .var x
  | .var x (i :: ix) => .app (.varIx x) (i :: ix)
  | .idx i => .app (.idx i) []
  | .cell c => .app (.cell c) []
  | .isDef x ix => .app (.isDef x) ix
  | .app f args => .app (.fn f) args

/-- The expression of a head symbol and arguments. -/
def Exp.foMk : ExpHead S → List (Exp S) → Exp S
  | .fn f, args => .app f args
  | .varIx x, ix => .var x ix
  | .idx i, _ => .idx i
  | .cell c, _ => .cell c
  | .isDef x, ix => .isDef x ix

/-- The replacement of the variables read at the empty index list that `σ` assigns. -/
def Exp.foInst (σ : ℕ → Option (Exp S)) : Exp S → Exp S :=
  Exp.subst (fun x ix => match ix with
    | [] => (σ x).getD (.var x [])
    | i :: is => .var x (i :: is)) .idx

/-- **The first-order structure of expressions.** -/
instance instFOTermExp : FOTerm (Exp S) where
  Head := ExpHead S
  decHead := inferInstance
  decT := inferInstance
  size := Exp.sz
  view := Exp.foView
  mkApp := Exp.foMk
  inst := Exp.foInst
  mkApp_view t h ts hv := by
    cases t with
    | var x ix =>
      cases ix with
      | nil => simp [Exp.foView] at hv
      | cons i is =>
        simp only [Exp.foView, FOView.app.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        rfl
    | idx i =>
      simp only [Exp.foView, FOView.app.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      rfl
    | cell c =>
      simp only [Exp.foView, FOView.app.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      rfl
    | isDef x ix =>
      simp only [Exp.foView, FOView.app.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      rfl
    | app f args =>
      simp only [Exp.foView, FOView.app.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      rfl
  inst_var σ t x hv := by
    cases t with
    | var y ix => cases ix <;> simp_all [Exp.foView, Exp.foInst, Exp.subst, Exp.substList]
    | idx i => simp [Exp.foView] at hv
    | cell c => simp [Exp.foView] at hv
    | isDef y ix => simp [Exp.foView] at hv
    | app f args => simp [Exp.foView] at hv
  inst_app σ t h ts hv := by
    cases t with
    | var y ix =>
      cases ix with
      | nil => simp [Exp.foView] at hv
      | cons i is =>
        simp only [Exp.foView, FOView.app.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        simp [Exp.foInst, Exp.foMk, Exp.subst, Exp.substList_eq_map]
    | idx i =>
      simp only [Exp.foView, FOView.app.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      simp [Exp.foInst, Exp.foMk, Exp.subst]
    | cell c =>
      simp only [Exp.foView, FOView.app.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      simp [Exp.foInst, Exp.foMk, Exp.subst]
    | isDef y ix =>
      simp only [Exp.foView, FOView.app.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      simp [Exp.foInst, Exp.foMk, Exp.subst, Exp.substList_eq_map]
    | app f args =>
      simp only [Exp.foView, FOView.app.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      simp [Exp.foInst, Exp.foMk, Exp.subst, Exp.substList_eq_map]

/-! ## The proposal of a context -/

open CatCrypt.Crypto.CryptoVerifLogic (CvIface)

/-- The first `n` assignments of a body, as their variables and terms, and the rest. -/
def peelAssigns {Imp : ImpSig S} : ℕ → Body S Imp → Option (List Var × List (Exp S) × Body S Imp)
  | 0, b => some ([], [], b)
  | n + 1, .assign x m k => (peelAssigns n k).map fun r => (x :: r.1, m :: r.2.1, r.2.2)
  | _, _ => none

section MatchCall

variable {Imp : ImpSig S}

/-- The variables that the first return of the side body `b` is assigned to in the game body
`g`. The walk follows `b` and `g` through draws, assignments, cell writes and tests, the first
branch of a test first, and at the first `return(Ñ)` of `b` reads the variables of the next
`|Ñ|` assignments of `g`. -/
def Body.retVars : Body S Imp → Body S Imp → Option (List Var)
  | .ret rs _, g => (peelAssigns rs.length g).map (·.1)
  | .sample _ _ b, .sample _ _ g => Body.retVars b g
  | .assign _ _ b, .assign _ _ g => Body.retVars b g
  | .setCell _ _ b, .setCell _ _ g => Body.retVars b g
  | .ite _ b₁ b₂, .ite _ g₁ g₂ => (Body.retVars b₁ g₁).or (Body.retVars b₂ g₂)
  | _, _ => none

/-- The matcher on lists of expressions, extending the bindings `σ`, with as many levels as the
total size of the patterns. -/
def matchExps (isPV : ℕ → Bool) (ps ts : List (Exp S)) (σ : FOTerm.Bindings (Exp S)) :
    Option (FOTerm.Bindings (Exp S)) :=
  FOTerm.matchList isPV ((ps.map Exp.sz).sum + 1) ps ts σ

/-- The continuation of two branches: the continuation of the branch that has one, and the
common continuation when both have one and they are equal. -/
def mergeCont (k₁ k₂ : Option (Body S Imp)) : Option (Option (Body S Imp)) :=
  match k₁, k₂ with
  | some k₁, some k₂ => if k₁ = k₂ then some (some k₁) else none
  | some k, none | none, some k => some (some k)
  | none, none => some none

/-- **The walk of the body matcher.** The side body `b` against the game body `g`: draws,
assignments, cell writes, tests, `yield` and `abort` of `b` meet the same constructor of `g`,
with the defined variables renamed by `ren` and the terms of `b` substituted by `sub` and matched
against those of `g`, binding the variables `x` with `isPV x`; every `return(Ñ)` of `b` meets
the assignments of `Ñ` to `xs` (as many as `Body.retAssign` makes) followed by a continuation.
The result is the bindings and the continuation, `none` for a body without return; the
continuations of the branches of a test are equal (`mergeCont`). -/
def Body.matchSide (isPV : ℕ → Bool) (sub : Exp S → Exp S) (ren : Var → Var) (xs : List Var) :
    Body S Imp → Body S Imp → FOTerm.Bindings (Exp S) →
      Option (FOTerm.Bindings (Exp S) × Option (Body S Imp))
  | .ret rs _, g, σ =>
    let n := min xs.length rs.length
    match peelAssigns n g with
    | some (ys, ms, k) =>
      if ys = xs.take n then
        (matchExps isPV ((rs.take n).map sub) ms σ).map fun σ' => (σ', some k)
      else none
    | none => none
  | .yield, .yield, σ => some (σ, none)
  | .abort e, .abort e', σ => if e = e' then some (σ, none) else none
  | .sample x t b, .sample x' t' g, σ =>
    if ren x = x' ∧ t = t' then Body.matchSide isPV sub ren xs b g σ else none
  | .assign x m b, .assign x' m' g, σ =>
    if ren x = x' then
      (matchExps isPV [sub m] [m'] σ).bind (Body.matchSide isPV sub ren xs b g)
    else none
  | .setCell c m b, .setCell c' m' g, σ =>
    if c = c' then
      (matchExps isPV [sub m] [m'] σ).bind (Body.matchSide isPV sub ren xs b g)
    else none
  | .ite c b₁ b₂, .ite c' g₁ g₂, σ =>
    (matchExps isPV [sub c] [c'] σ).bind fun σ₁ =>
      (Body.matchSide isPV sub ren xs b₁ g₁ σ₁).bind fun r₁ =>
        (Body.matchSide isPV sub ren xs b₂ g₂ r₁.1).bind fun r₂ =>
          (mergeCont r₁.2 r₂.2).map fun k => (r₂.1, k)
  | _, _, _ => none

end MatchCall

/-- **The body matcher.** The call site of the operation `q` of `E` under the replication
indices `cur` that the game body `g` comes from: `g` is the body `b` of the declaration of `q`
in the left side at grade `0` at the call `xs <- call q(M̃); k` (`Body.callAt`), for the
variables `xs` read off the first return of `b` (`Body.retVars`), the arguments `M̃` bound by the
matcher with the argument variables as pattern variables, and one continuation `k`. The result
is `xs`, `M̃` and `k`. A declaration whose body is `return()` gives `none`. -/
def Body.matchCall (E : CvEquiv S) (q : E.Op) (cur : List RepIdx) (g : Body S (ImpSig.empty S)) :
    Option (List Var × List (Exp S) × Body S (ImpSig.empty S)) :=
  match (E.lhs 0).oracles.declOf? q with
  | none => none
  | some (_, .ret [] _) => none
  | some (ys, b) =>
    let as := ys.map Prod.fst
    match b.retVars g with
    | none => none
    | some xs =>
      let sub : Exp S → Exp S := fun m =>
        m.subst (plugSubst xs as (as.map fun a => .var a []) b.defs cur) .idx
      match Body.matchSide (fun v => as.contains v) sub (plugRen xs b.defs) xs b g [] with
      | some (σ, some k) => (as.mapM fun a => σ.lookup a).map fun vs => (xs, vs, k)
      | _ => none

/-- The call of the operation `q` that the game body `g` comes from (`Body.matchCall`), with the
continuation transformed by `f`. -/
def callOfB (E : CvEquiv S) (q : E.Op) (cur : List RepIdx) (g : Body S (ImpSig.empty S))
    (f : Body S (ImpSig.empty S) → Body S E.imp) : Option (Body S E.imp) :=
  (Body.matchCall E q cur g).map fun r => .call r.1 q r.2.1 (f r.2.2)

section NodeCount

variable {Imp : ImpSig S}

mutual

/-- The number of nodes of a body. -/
def Body.nodeCount : Body S Imp → ℕ
  | .ret .. | .yield | .abort _ => 1
  | .sample _ _ k | .assign _ _ k | .setCell _ _ k | .event _ _ k | .insert _ _ k
  | .call _ _ _ k => k.nodeCount + 1
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ =>
    k₁.nodeCount + k₂.nodeCount + 1
  | .find bs k => Branches.nodeCount bs + k.nodeCount + 1

/-- The number of nodes of the branches of a `find`. -/
def Branches.nodeCount : Branches S Imp → ℕ
  | .nil => 1
  | .cons _ _ _ k rest => k.nodeCount + Branches.nodeCount rest + 1

end

end NodeCount

mutual

/-- `ctxBody` with at most `n` levels: at each node the call of the first operation of `ops`
that the body comes from (`callOfB`), otherwise the node with its children transformed. -/
def ctxBodyF (E : CvEquiv S) (ops : List E.Op) (cur : List RepIdx) :
    ℕ → Body S (ImpSig.empty S) → Body S E.imp
  | 0, _ => .yield
  | n + 1, g =>
    match ops.findSome? (fun q => callOfB E q cur g (ctxBodyF E ops cur n)) with
    | some b => b
    | none =>
      match g with
      | .ret ms m => .ret ms m
      | .yield => .yield
      | .abort e => .abort e
      | .sample x t k => .sample x t (ctxBodyF E ops cur n k)
      | .assign x m k => .assign x m (ctxBodyF E ops cur n k)
      | .letPat p m k₁ k₂ => .letPat p m (ctxBodyF E ops cur n k₁) (ctxBodyF E ops cur n k₂)
      | .setCell c m k => .setCell c m (ctxBodyF E ops cur n k)
      | .ite c k₁ k₂ => .ite c (ctxBodyF E ops cur n k₁) (ctxBodyF E ops cur n k₂)
      | .find bs k => .find (ctxBranchesF E ops cur n bs) (ctxBodyF E ops cur n k)
      | .event e ms k => .event e ms (ctxBodyF E ops cur n k)
      | .insert t ms k => .insert t ms (ctxBodyF E ops cur n k)
      | .get t ps c k₁ k₂ => .get t ps c (ctxBodyF E ops cur n k₁) (ctxBodyF E ops cur n k₂)
      | .call _ q _ _ => nomatch q
      | .hybrid i m b₁ b₀ => .hybrid i m (ctxBodyF E ops cur n b₁) (ctxBodyF E ops cur n b₀)

/-- `ctxBodyF` on the branches of a `find`. -/
def ctxBranchesF (E : CvEquiv S) (ops : List E.Op) (cur : List RepIdx) :
    ℕ → Branches S (ImpSig.empty S) → Branches S E.imp
  | 0, _ => .nil
  | _ + 1, .nil => .nil
  | n + 1, .cons us defd c k rest =>
    .cons us defd c (ctxBodyF E ops cur n k) (ctxBranchesF E ops cur n rest)

end

/-- The body of a game under the replication indices `cur` with each piece of the form of a call
of an operation of `ops` (`Body.matchCall`) replaced by the call. The walk is from the root: at
each node the first operation of `ops` whose call the body comes from is taken, and the walk goes
on in its continuation. -/
def ctxBody (E : CvEquiv S) (ops : List E.Op) (cur : List RepIdx) (g : Body S (ImpSig.empty S)) :
    Body S E.imp :=
  ctxBodyF E ops cur g.nodeCount g

variable {I : CvIface}

/-- `ctxBody` on the bodies of an oracle set under the replication indices `cur`, extended at
each replication. -/
def ctxOSet (E : CvEquiv S) (ops : List E.Op) (cur : List RepIdx) :
    OSet S (ImpSig.empty S) I → OSet S E.imp I
  | .nil => .nil
  | .par Q₁ Q₂ => .par (ctxOSet E ops cur Q₁) (ctxOSet E ops cur Q₂)
  | .repl i n Q => .repl i n (ctxOSet E ops (cur ++ [i]) Q)
  | .decl o xs b g => .decl o xs (ctxBody E ops cur b) g

/-- Whether an oracle set calls an imported oracle. -/
def OSet.hasCall {Imp : ImpSig S} : OSet S Imp I → Bool
  | .nil => false
  | .par Q₁ Q₂ => Q₁.hasCall || Q₂.hasCall
  | .repl _ _ Q => Q.hasCall
  | .decl _ _ b _ => b.hasCall

/-- **The proposal of a context.** For the equivalence `E`, a list `ops` of its operations and a
game `G` that draws the keys of the left side of `E` (at grade `0`) first and declares its cells
first: the context with the remaining draws and cells of `G`, the sites of `G`, and every
piece of a body of the form of a call of an operation of `ops` (`Body.matchCall`, at the
replication indices of the body) replaced by the call. It is `none` when `G` does not begin with
the keys and cells of the left side or the context has no call. `crypto` checks the proposal. -/
def matchCtx (E : CvEquiv S) (ops : List E.Op) (G : Game S I) : Option (CryptoCtx S E I) :=
  if G.init.take (E.lhs 0).init.length = (E.lhs 0).init ∧
      G.cells.take (E.lhs 0).cells.length = (E.lhs 0).cells then
    let C : CryptoCtx S E I :=
      { init := G.init.drop (E.lhs 0).init.length
        cells := G.cells.drop (E.lhs 0).cells.length
        oracles := ctxOSet E ops [] G.oracles
        sites := G.sites.map fun e => (e.1, ctxOSet E ops (G.siteCur (some e.1)) e.2) }
    if C.oracles.hasCall || C.sites.any fun e => e.2.hasCall then some C else none
  else none

end CatCrypt.GameLang
