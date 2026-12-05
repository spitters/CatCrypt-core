/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.WF

/-!
# Extrinsic typing of the game language

The syntax of the game language is untyped and its values are dynamically typed
(`Val S = (t : S.Ty) × S.Car t`), so passes, matching and decidable equality need no types. This
file adds typing beside the syntax, in Curry style: a typing context gives the types of the
arrays and of the cells, and declarative judgments say that a term has a type, that a pattern
matches values of a type, and that a body, an oracle set and a package are well typed. A
replication index has the index type in every context, so the context does not list the
indices in scope; the context is `TyEnv S` (`GameLang/WF.lean`), the types of the variables and
cells that the well-formedness check `Pkg.wfB` already threads.

The judgments are decided by a checker (`Exp.hasTy_iff`, `Pat.hasTy_iff`, `Body.typeCheck_iff`,
`OSet.typeCheck_iff`, `Pkg.typeCheck_iff`). A well-formed package is well typed under the types
it infers (`Pkg.wellTyped_of_wf`), so every game the checker of a game sequence reaches is well
typed.

The semantic side is a typed interpretation of the signature: `CvSig.Typed S` gives each function
symbol a function on the carriers of its argument types (on a heterogeneous list, `HList`), with
the coherence that the dynamically typed interpretation agrees with it at embedded arguments
(`CvSig.Typed.interp_vals`); a function symbol applied to values of its argument types then has a
value of its result type (`CvSig.Typed.interp_fst`).

## Main results

* `HList`, `HList.vals`, `HList.exists_vals` — heterogeneous lists over a list of type codes, as
  lists of values.
* `CvSig.Typed`, `CvSig.Typed.interp_fst` — typed interpretations of a signature.
* `Exp.HasTy`, `Exp.HasTyList`, `Exp.hasTy_iff`, `Exp.hasTyList_iff` — the typing of terms and
  its decision by `Exp.ty?`.
* `Pat.HasTy`, `Pat.HasTyList`, `Pat.hasTy_iff`, `Pat.hasTyList_iff` — the typing of patterns.
* `Exp.RetTyped`, `Exp.retCheck`, `Exp.retCheck_iff` — returned terms at the result types of
  their oracle.
* `Body.WellTyped`, `Branches.WellTyped`, `Body.typeCheck`, `Branches.typeCheck`,
  `Body.typeCheck_iff` — well-typed bodies, at the result types of their oracle.
* `OSet.WellTyped`, `OSet.typeCheck`, `OSet.typeCheck_iff` — well-typed oracle sets, at result
  types of their oracles (by default none).
* `Pkg.WellTyped`, `Pkg.typeCheck`, `Pkg.typeCheck_iff` — well-typed packages.
* `Body.wellTyped_of_wf`, `OSet.wellTyped_of_wf`, `Pkg.wellTyped_of_wf` — well-formed packages
  are well typed under the types they infer.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto.CryptoVerifLogic (CvIface)

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Heterogeneous lists and typed interpretations -/

/-- A heterogeneous list: an element of `β a` for each `a` of a list. -/
inductive HList {α : Type} (β : α → Type) : List α → Type
  /-- The empty list. -/
  | nil : HList β []
  /-- An element followed by a heterogeneous list. -/
  | cons {a : α} {as : List α} : β a → HList β as → HList β (a :: as)

/-- A heterogeneous list of carriers as a list of values. -/
def HList.vals : {ts : List S.Ty} → HList S.Car ts → List (Val S)
  | [], .nil => []
  | _ :: _, .cons x xs => ⟨_, x⟩ :: xs.vals

/-- The types of the values of a heterogeneous list are its type codes. -/
theorem HList.map_fst_vals : ∀ {ts : List S.Ty} (xs : HList S.Car ts), xs.vals.map Sigma.fst = ts
  | [], .nil => rfl
  | _ :: _, .cons _ xs => by simp only [HList.vals, List.map_cons, HList.map_fst_vals xs]

/-- A list of values whose types are `ts` is the list of values of a heterogeneous list over
`ts`. -/
theorem HList.exists_vals : ∀ (vs : List (Val S)) (ts : List S.Ty), vs.map Sigma.fst = ts →
    ∃ xs : HList S.Car ts, xs.vals = vs
  | [], [], _ => ⟨.nil, rfl⟩
  | v :: vs, t :: ts, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨xs, hxs⟩ := HList.exists_vals vs ts h
    exact ⟨.cons v.2 xs, by simp [HList.vals, hxs]⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **A typed interpretation of a signature**: each function symbol as a function on the carriers
of its argument types, with which the dynamically typed interpretation agrees at embedded
arguments. -/
structure CvSig.Typed (S : CvSig) where
  /-- The typed interpretation of a function symbol. -/
  interpT : (f : S.Fn) → HList S.Car (S.dom f) → S.Car (S.cod f)
  /-- The dynamically typed interpretation at embedded arguments. -/
  interp_vals : ∀ (f : S.Fn) (xs : HList S.Car (S.dom f)),
    S.interp f xs.vals = ⟨S.cod f, interpT f xs⟩

/-- Under a typed interpretation, a function symbol applied to values of its argument types has
a value of its result type. -/
theorem CvSig.Typed.interp_fst (TS : S.Typed) (f : S.Fn) (vs : List (Val S))
    (h : vs.map Sigma.fst = S.dom f) : (S.interp f vs).1 = S.cod f := by
  obtain ⟨xs, rfl⟩ := HList.exists_vals vs (S.dom f) h
  rw [TS.interp_vals]

/-! ## Typing of terms -/

mutual

/-- **The typing of terms** under the types `T` of the arrays and cells: an array read has the
type of its array when its indices have the index type, a replication index has the index type,
a cell the type of the cell, a definedness test the Boolean type, and a function symbol applied
to terms of its argument types its result type. -/
inductive Exp.HasTy (T : TyEnv S) : Exp S → S.Ty → Prop
  /-- `x[Ĩ]` has the type of `x`. -/
  | var {x : Var} {ix : List (Exp S)} {t : S.Ty} :
      Exp.HasTyList T ix (List.replicate ix.length S.idxTy) → T.var.lookup x = some t →
      Exp.HasTy T (.var x ix) t
  /-- A replication index has the index type. -/
  | idx (i : RepIdx) : Exp.HasTy T (.idx i) S.idxTy
  /-- A cell has its type. -/
  | cell {c : CellId} {t : S.Ty} : T.cell.lookup c = some t → Exp.HasTy T (.cell c) t
  /-- `defined(x[Ĩ])` is a Boolean. -/
  | isDef {x : Var} {ix : List (Exp S)} :
      Exp.HasTyList T ix (List.replicate ix.length S.idxTy) → Exp.HasTy T (.isDef x ix) S.boolTy
  /-- `f(M̃)` has the result type of `f`. -/
  | app {f : S.Fn} {args : List (Exp S)} :
      Exp.HasTyList T args (S.dom f) → Exp.HasTy T (.app f args) (S.cod f)

/-- The typing of lists of terms, componentwise. -/
inductive Exp.HasTyList (T : TyEnv S) : List (Exp S) → List S.Ty → Prop
  /-- The empty list. -/
  | nil : Exp.HasTyList T [] []
  /-- A typed term followed by a typed list. -/
  | cons {m : Exp S} {ms : List (Exp S)} {t : S.Ty} {ts : List S.Ty} :
      Exp.HasTy T m t → Exp.HasTyList T ms ts → Exp.HasTyList T (m :: ms) (t :: ts)

end

/-- The types of a list of terms are the types of its terms. -/
theorem Exp.tyList_eq_map (T : TyEnv S) (ms : List (Exp S)) :
    Exp.tyList T ms = ms.map (Exp.ty? T) := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [Exp.tyList, ih]

mutual

/-- **The checker decides the typing of terms.** -/
theorem Exp.hasTy_iff (T : TyEnv S) : ∀ (m : Exp S) (t : S.Ty), Exp.HasTy T m t ↔ m.ty? T = some t
  | .var x ix, t => by
    rw [Exp.ty?]
    constructor
    · intro h
      cases h with
      | var hix hx =>
        rw [(Exp.hasTyList_iff T ix _).mp hix, List.map_replicate]
        simpa using hx
    · intro h
      by_cases hix : Exp.tyList T ix = List.replicate ix.length (some S.idxTy)
      · simp only [hix, ↓reduceIte] at h
        rw [← List.map_replicate, ← Exp.hasTyList_iff] at hix
        exact .var hix h
      · simp only [hix, ↓reduceIte, reduceCtorEq] at h
  | .idx i, t => by
    simp only [Exp.ty?, Option.some.injEq]
    constructor
    · intro h
      cases h
      rfl
    · rintro rfl; exact .idx i
  | .cell c, t => by
    simp only [Exp.ty?]
    constructor
    · intro h
      cases h with
      | cell h => exact h
    · exact .cell
  | .isDef x ix, t => by
    rw [Exp.ty?]
    constructor
    · intro h
      cases h with
      | isDef hix =>
        rw [(Exp.hasTyList_iff T ix _).mp hix, List.map_replicate]
        simp
    · intro h
      by_cases hix : Exp.tyList T ix = List.replicate ix.length (some S.idxTy)
      · simp only [hix, ↓reduceIte, Option.some.injEq] at h
        subst h
        rw [← List.map_replicate, ← Exp.hasTyList_iff] at hix
        exact .isDef hix
      · simp only [hix, ↓reduceIte, reduceCtorEq] at h
  | .app f args, t => by
    rw [Exp.ty?]
    constructor
    · intro h
      cases h with
      | app hargs =>
        rw [(Exp.hasTyList_iff T args _).mp hargs]
        simp
    · intro h
      by_cases hargs : Exp.tyList T args = (S.dom f).map some
      · simp only [hargs, ↓reduceIte, Option.some.injEq] at h
        subst h
        rw [← Exp.hasTyList_iff] at hargs
        exact .app hargs
      · simp only [hargs, ↓reduceIte, reduceCtorEq] at h

/-- **The checker decides the typing of lists of terms.** -/
theorem Exp.hasTyList_iff (T : TyEnv S) : ∀ (ms : List (Exp S)) (ts : List S.Ty),
    Exp.HasTyList T ms ts ↔ Exp.tyList T ms = ts.map some
  | [], [] => by simp only [Exp.tyList, List.map_nil, iff_true]; exact .nil
  | [], _ :: _ => by
    simp only [Exp.tyList, List.map_cons, reduceCtorEq, iff_false]
    rintro ⟨⟩
  | _ :: _, [] => by
    simp only [Exp.tyList, List.map_nil, reduceCtorEq, iff_false]
    rintro ⟨⟩
  | m :: ms, t :: ts => by
    simp only [Exp.tyList, List.map_cons, List.cons.injEq, ← Exp.hasTy_iff T m t,
      ← Exp.hasTyList_iff T ms ts]
    constructor
    · rintro ⟨⟩; constructor <;> assumption
    · rintro ⟨h₁, h₂⟩; exact .cons h₁ h₂

end

instance (T : TyEnv S) (m : Exp S) (t : S.Ty) : Decidable (Exp.HasTy T m t) :=
  decidable_of_iff _ (Exp.hasTy_iff T m t).symm

instance (T : TyEnv S) (ms : List (Exp S)) (ts : List S.Ty) : Decidable (Exp.HasTyList T ms ts) :=
  decidable_of_iff _ (Exp.hasTyList_iff T ms ts).symm

/-- A term has a type exactly when the checker gives it one. -/
theorem Exp.exists_hasTy_iff (T : TyEnv S) (m : Exp S) :
    (∃ t, Exp.HasTy T m t) ↔ (m.ty? T).isSome := by
  simp only [Exp.hasTy_iff, Option.isSome_iff_exists]

/-! ## Typing of patterns -/

mutual

/-- **The typing of patterns**: a typed variable matches values of its type when the context
gives the variable that type, `f(p̃)` matches values of the result type of `f` when the
subpatterns have its argument types, and a test `=M` matches values of the type of `M`. -/
inductive Pat.HasTy (T : TyEnv S) : Pat S → S.Ty → Prop
  /-- A typed variable. -/
  | var {x : Var} {t : S.Ty} : T.var.lookup x = some t → Pat.HasTy T (.var x t) t
  /-- A function symbol applied to patterns. -/
  | app {f : S.Fn} {ps : List (Pat S)} :
      Pat.HasTyList T ps (S.dom f) → Pat.HasTy T (.app f ps) (S.cod f)
  /-- An equality test. -/
  | eq {m : Exp S} {t : S.Ty} : Exp.HasTy T m t → Pat.HasTy T (.eq m) t

/-- The typing of lists of patterns, componentwise. -/
inductive Pat.HasTyList (T : TyEnv S) : List (Pat S) → List S.Ty → Prop
  /-- The empty list. -/
  | nil : Pat.HasTyList T [] []
  /-- A typed pattern followed by a typed list. -/
  | cons {p : Pat S} {ps : List (Pat S)} {t : S.Ty} {ts : List S.Ty} :
      Pat.HasTy T p t → Pat.HasTyList T ps ts → Pat.HasTyList T (p :: ps) (t :: ts)

end

mutual

/-- **The checker decides the typing of patterns.** -/
theorem Pat.hasTy_iff (T : TyEnv S) : ∀ (p : Pat S) (t : S.Ty), Pat.HasTy T p t ↔ p.ty? T = some t
  | .var x u, t => by
    rw [Pat.ty?]
    constructor
    · intro h
      cases h with
      | var hx => simp [hx]
    · intro h
      by_cases hx : T.var.lookup x = some u
      · simp only [hx, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact .var hx
      · simp only [hx, ↓reduceIte, reduceCtorEq] at h
  | .app f ps, t => by
    rw [Pat.ty?]
    constructor
    · intro h
      cases h with
      | app hps =>
        rw [(Pat.hasTyList_iff T ps _).mp hps]
        simp
    · intro h
      by_cases hps : Pat.tyList T ps = (S.dom f).map some
      · simp only [hps, ↓reduceIte, Option.some.injEq] at h
        subst h
        rw [← Pat.hasTyList_iff] at hps
        exact .app hps
      · simp only [hps, ↓reduceIte, reduceCtorEq] at h
  | .eq m, t => by
    rw [Pat.ty?, ← Exp.hasTy_iff]
    constructor
    · intro h
      cases h with
      | eq h => exact h
    · exact .eq

/-- **The checker decides the typing of lists of patterns.** -/
theorem Pat.hasTyList_iff (T : TyEnv S) : ∀ (ps : List (Pat S)) (ts : List S.Ty),
    Pat.HasTyList T ps ts ↔ Pat.tyList T ps = ts.map some
  | [], [] => by simp only [Pat.tyList, List.map_nil, iff_true]; exact .nil
  | [], _ :: _ => by
    simp only [Pat.tyList, List.map_cons, reduceCtorEq, iff_false]
    rintro ⟨⟩
  | _ :: _, [] => by
    simp only [Pat.tyList, List.map_nil, reduceCtorEq, iff_false]
    rintro ⟨⟩
  | p :: ps, t :: ts => by
    simp only [Pat.tyList, List.map_cons, List.cons.injEq, ← Pat.hasTy_iff T p t,
      ← Pat.hasTyList_iff T ps ts]
    constructor
    · rintro ⟨⟩; constructor <;> assumption
    · rintro ⟨h₁, h₂⟩; exact .cons h₁ h₂

end

instance (T : TyEnv S) (p : Pat S) (t : S.Ty) : Decidable (Pat.HasTy T p t) :=
  decidable_of_iff _ (Pat.hasTy_iff T p t).symm

/-! ## Well-typed bodies, oracle sets and packages -/

section Bodies

variable (T : TyEnv S)

/-- **Typed returns**: the returned terms have the result types `ts` of the oracle when it has
result types (`some ts`), and each has a type otherwise (`none`). -/
def Exp.RetTyped : Option (List S.Ty) → List (Exp S) → Prop
  | none, ms => ∀ m ∈ ms, ∃ t, Exp.HasTy T m t
  | some ts, ms => Exp.HasTyList T ms ts

/-- The checker of typed returns. -/
def Exp.retCheck : Option (List S.Ty) → List (Exp S) → Bool
  | none, ms => (Exp.tyList T ms).all Option.isSome
  | some ts, ms => Exp.tyList T ms == ts.map some

variable (rt : Option (List S.Ty) := none)

mutual

/-- **Well-typed bodies** under the types `T`, for an oracle with the result types `rt` (`none`
when its results are not typed): returned values have the result types (`Exp.RetTyped`) and event
arguments have types, a draw, an assignment, a pattern match and a call define variables of the
types `T` gives them, a cell takes values of its type, tests are Booleans, tables receive and
match entries of their types, and calls pass arguments of the argument types of the imported
operation. -/
def Body.WellTyped : Body S Imp → Prop
  | .ret ms _ => Exp.RetTyped T rt ms
  | .yield => True
  | .abort _ => True
  | .sample x t k => T.var.lookup x = some t ∧ k.WellTyped
  | .assign x m k => (∃ t, Exp.HasTy T m t ∧ T.var.lookup x = some t) ∧ k.WellTyped
  | .letPat p m k₁ k₂ => (∃ t, Pat.HasTy T p t ∧ Exp.HasTy T m t) ∧ k₁.WellTyped ∧ k₂.WellTyped
  | .setCell c m k => (∃ t, Exp.HasTy T m t ∧ T.cell.lookup c = some t) ∧ k.WellTyped
  | .ite c k₁ k₂ => Exp.HasTy T c S.boolTy ∧ k₁.WellTyped ∧ k₂.WellTyped
  | .find bs k => Branches.WellTyped bs ∧ k.WellTyped
  | .event _ ms k => (∀ m ∈ ms, ∃ t, Exp.HasTy T m t) ∧ k.WellTyped
  | .insert t ms k => Exp.HasTyList T ms (S.tblTy t) ∧ k.WellTyped
  | .get t ps c k₁ k₂ =>
    Pat.HasTyList T ps (S.tblTy t) ∧ Exp.HasTy T c S.boolTy ∧ k₁.WellTyped ∧ k₂.WellTyped
  | .call xs q ms k =>
    Exp.HasTyList T ms (Imp.argTy q) ∧ xs.map (fun x => T.var.lookup x) = (Imp.resTy q).map some ∧
      k.WellTyped
  | .hybrid _ _ b₁ b₀ => b₁.WellTyped ∧ b₀.WellTyped

/-- Well-typed branches of a `find`: index variables of the index type, `defined` conditions
with indices of the index type, a Boolean condition and well-typed bodies. -/
def Branches.WellTyped : Branches S Imp → Prop
  | .nil => True
  | .cons us defd c k rest =>
    (∀ u ∈ us, T.var.lookup u.1 = some S.idxTy) ∧
      (∀ d ∈ defd, Exp.HasTyList T d.2 (List.replicate d.2.length S.idxTy)) ∧
      Exp.HasTy T c S.boolTy ∧ k.WellTyped ∧ Branches.WellTyped rest

end

mutual

/-- **The type checker of bodies.** -/
def Body.typeCheck : Body S Imp → Bool
  | .ret ms _ => Exp.retCheck T rt ms
  | .yield => true
  | .abort _ => true
  | .sample x t k => T.var.lookup x == some t && k.typeCheck
  | .assign x m k => (m.ty? T).isSome && m.ty? T == T.var.lookup x && k.typeCheck
  | .letPat p m k₁ k₂ =>
    (m.ty? T).isSome && p.ty? T == m.ty? T && k₁.typeCheck && k₂.typeCheck
  | .setCell c m k => (m.ty? T).isSome && m.ty? T == T.cell.lookup c && k.typeCheck
  | .ite c k₁ k₂ => c.ty? T == some S.boolTy && k₁.typeCheck && k₂.typeCheck
  | .find bs k => Branches.typeCheck bs && k.typeCheck
  | .event _ ms k => (Exp.tyList T ms).all Option.isSome && k.typeCheck
  | .insert t ms k => Exp.tyList T ms == (S.tblTy t).map some && k.typeCheck
  | .get t ps c k₁ k₂ =>
    Pat.tyList T ps == (S.tblTy t).map some && c.ty? T == some S.boolTy && k₁.typeCheck &&
      k₂.typeCheck
  | .call xs q ms k =>
    Exp.tyList T ms == (Imp.argTy q).map some &&
      xs.map (fun x => T.var.lookup x) == (Imp.resTy q).map some && k.typeCheck
  | .hybrid _ _ b₁ b₀ => b₁.typeCheck && b₀.typeCheck

/-- The type checker of the branches of a `find`. -/
def Branches.typeCheck : Branches S Imp → Bool
  | .nil => true
  | .cons us defd c k rest =>
    (us.all fun u => T.var.lookup u.1 == some S.idxTy) &&
      (defd.all fun d => Exp.tyList T d.2 == List.replicate d.2.length (some S.idxTy)) &&
      c.ty? T == some S.boolTy && k.typeCheck && Branches.typeCheck rest

end

/-- Every term of a list has a type exactly when the checker types them all. -/
theorem Exp.forall_hasTy_iff (ms : List (Exp S)) :
    (∀ m ∈ ms, ∃ t, Exp.HasTy T m t) ↔ (Exp.tyList T ms).all Option.isSome = true := by
  simp only [Exp.tyList_eq_map, List.all_map, List.all_eq_true, Function.comp_apply,
    Exp.exists_hasTy_iff]

/-- A term has the type of a variable exactly when the checker says so. -/
theorem Exp.exists_hasTy_lookup_iff (m : Exp S) (o : Option S.Ty) :
    (∃ t, Exp.HasTy T m t ∧ o = some t) ↔ ((m.ty? T).isSome ∧ m.ty? T = o) := by
  simp only [Exp.hasTy_iff]
  constructor
  · rintro ⟨t, h₁, rfl⟩; simp [h₁]
  · rintro ⟨h₁, rfl⟩
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h₁
    exact ⟨t, ht, ht⟩

/-- **The checker decides typed returns.** -/
theorem Exp.retCheck_iff : ∀ (rt : Option (List S.Ty)) (ms : List (Exp S)),
    Exp.retCheck T rt ms = true ↔ Exp.RetTyped T rt ms
  | none, ms => by simp only [Exp.retCheck, Exp.RetTyped, Exp.forall_hasTy_iff]
  | some ts, ms => by simp only [Exp.retCheck, Exp.RetTyped, beq_iff_eq, Exp.hasTyList_iff]

mutual

/-- **The type checker decides well-typed bodies.** -/
theorem Body.typeCheck_iff : ∀ b : Body S Imp, b.typeCheck T rt = true ↔ b.WellTyped T rt
  | .ret ms _ => by simp only [Body.typeCheck, Body.WellTyped, Exp.retCheck_iff]
  | .yield => by simp only [Body.typeCheck, Body.WellTyped]
  | .abort _ => by simp only [Body.typeCheck, Body.WellTyped]
  | .sample x t k => by
    simp only [Body.typeCheck, Body.WellTyped, Bool.and_eq_true, beq_iff_eq,
      Body.typeCheck_iff k]
  | .assign x m k => by
    simp only [Body.typeCheck, Body.WellTyped, Bool.and_eq_true, beq_iff_eq,
      Body.typeCheck_iff k, Exp.exists_hasTy_lookup_iff]
  | .letPat p m k₁ k₂ => by
    simp only [Body.typeCheck, Body.WellTyped, Bool.and_eq_true, beq_iff_eq,
      Body.typeCheck_iff k₁, Body.typeCheck_iff k₂, Pat.hasTy_iff, Exp.hasTy_iff]
    constructor
    · rintro ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h₁
      exact ⟨⟨t, h₂.trans ht, ht⟩, h₃, h₄⟩
    · rintro ⟨⟨t, h₁, h₂⟩, h₃, h₄⟩
      exact ⟨⟨⟨by simp [h₂], h₁.trans h₂.symm⟩, h₃⟩, h₄⟩
  | .setCell c m k => by
    simp only [Body.typeCheck, Body.WellTyped, Bool.and_eq_true, beq_iff_eq,
      Body.typeCheck_iff k, Exp.exists_hasTy_lookup_iff]
  | .ite c k₁ k₂ => by
    simp only [Body.typeCheck, Body.WellTyped, Bool.and_eq_true, beq_iff_eq,
      Body.typeCheck_iff k₁, Body.typeCheck_iff k₂, Exp.hasTy_iff, and_assoc]
  | .find bs k => by
    simp only [Body.typeCheck, Body.WellTyped, Bool.and_eq_true, Branches.typeCheck_iff bs,
      Body.typeCheck_iff k]
  | .event _ ms k => by
    simp only [Body.typeCheck, Body.WellTyped, Bool.and_eq_true, Exp.forall_hasTy_iff,
      Body.typeCheck_iff k]
  | .insert t ms k => by
    simp only [Body.typeCheck, Body.WellTyped, Bool.and_eq_true, beq_iff_eq,
      Exp.hasTyList_iff, Body.typeCheck_iff k]
  | .get t ps c k₁ k₂ => by
    simp only [Body.typeCheck, Body.WellTyped, Bool.and_eq_true, beq_iff_eq,
      Pat.hasTyList_iff, Exp.hasTy_iff, Body.typeCheck_iff k₁, Body.typeCheck_iff k₂, and_assoc]
  | .call xs q ms k => by
    simp only [Body.typeCheck, Body.WellTyped, Bool.and_eq_true, beq_iff_eq,
      Exp.hasTyList_iff, Body.typeCheck_iff k, and_assoc]
  | .hybrid _ _ b₁ b₀ => by
    simp only [Body.typeCheck, Body.WellTyped, Bool.and_eq_true, Body.typeCheck_iff b₁,
      Body.typeCheck_iff b₀]

/-- **The type checker decides well-typed branches.** -/
theorem Branches.typeCheck_iff : ∀ bs : Branches S Imp, bs.typeCheck T rt = true ↔
    bs.WellTyped T rt
  | .nil => by simp only [Branches.typeCheck, Branches.WellTyped]
  | .cons us defd c k rest => by
    simp only [Branches.typeCheck, Branches.WellTyped, Bool.and_eq_true, List.all_eq_true,
      beq_iff_eq, Exp.hasTyList_iff, List.map_replicate, Exp.hasTy_iff,
      Body.typeCheck_iff k, Branches.typeCheck_iff rest, and_assoc]

end

end Bodies

section OSets

variable (T : TyEnv S) (R : I.Orc → Option (List S.Ty) := fun _ => none)

/-- **Well-typed oracle sets**, for the result types `R` of the oracles (`none` where the results
of an oracle are not typed): every declaration has arguments of the types `T` gives them, a body
well typed at the result types of its oracle and a guard of Booleans. -/
def OSet.WellTyped : OSet S Imp I → Prop
  | .nil => True
  | .par Q₁ Q₂ => Q₁.WellTyped ∧ Q₂.WellTyped
  | .repl _ _ Q => Q.WellTyped
  | .decl o xs b g =>
    (∀ x ∈ xs, T.var.lookup x.1 = some x.2) ∧ b.WellTyped T (R o) ∧
      ∀ c ∈ g, Exp.HasTy T c S.boolTy

/-- The type checker of oracle sets. -/
def OSet.typeCheck : OSet S Imp I → Bool
  | .nil => true
  | .par Q₁ Q₂ => Q₁.typeCheck && Q₂.typeCheck
  | .repl _ _ Q => Q.typeCheck
  | .decl o xs b g =>
    (xs.all fun x => T.var.lookup x.1 == some x.2) && b.typeCheck T (R o) &&
      g.all fun c => c.ty? T == some S.boolTy

/-- **The type checker decides well-typed oracle sets.** -/
theorem OSet.typeCheck_iff : ∀ Q : OSet S Imp I, Q.typeCheck T R = true ↔ Q.WellTyped T R
  | .nil => by simp only [OSet.typeCheck, OSet.WellTyped]
  | .par Q₁ Q₂ => by
    simp only [OSet.typeCheck, OSet.WellTyped, Bool.and_eq_true, OSet.typeCheck_iff Q₁,
      OSet.typeCheck_iff Q₂]
  | .repl _ _ Q => by simp only [OSet.typeCheck, OSet.WellTyped, OSet.typeCheck_iff Q]
  | .decl _ xs b g => by
    simp only [OSet.typeCheck, OSet.WellTyped, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
      Body.typeCheck_iff, Exp.hasTy_iff, and_assoc]

end OSets

/-- **Well-typed packages** under the types `T`, for the result types `R` of the oracles (by
default none): the draws have the types `T` gives their variables; the cells `T` types are the
cells of the package, each with the type of its first declaration, and the initial values have
the types of their cells; the oracle sets are well typed at `R`. -/
structure Pkg.WellTyped (T : TyEnv S) (P : Pkg S Imp I)
    (R : I.Orc → Option (List S.Ty) := fun _ => none) : Prop where
  /-- The draws have the types of their variables. -/
  init : ∀ x ∈ P.init, T.var.lookup x.1 = some x.2
  /-- The typed cells are the cells of the package, with the types of their first
  declarations. -/
  cellTys : ∀ c, T.cell.lookup c = (P.cells.find? (·.1 == c)).map (·.2.1)
  /-- The initial values have the types of their cells. -/
  cells : ∀ c ∈ P.cells, Exp.HasTy T c.2.2 c.2.1
  /-- The initial oracle set is well typed. -/
  oracles : P.oracles.WellTyped T R
  /-- The oracle set of each site is well typed. -/
  sites : ∀ e ∈ P.sites, e.2.WellTyped T R

/-- **The type checker of packages.** -/
def Pkg.typeCheck (T : TyEnv S) (P : Pkg S Imp I)
    (R : I.Orc → Option (List S.Ty) := fun _ => none) : Bool :=
  (P.init.all fun x => T.var.lookup x.1 == some x.2) &&
    ((P.cells.map Prod.fst ++ T.cell.map Prod.fst).all fun c =>
      T.cell.lookup c == (P.cells.find? (·.1 == c)).map (·.2.1)) &&
    (P.cells.all fun c => c.2.2.ty? T == some c.2.1) && P.oracles.typeCheck T R &&
    P.sites.all fun e => e.2.typeCheck T R

/-- **The type checker decides well-typed packages.** -/
theorem Pkg.typeCheck_iff (T : TyEnv S) (P : Pkg S Imp I)
    (R : I.Orc → Option (List S.Ty) := fun _ => none) :
    P.typeCheck T R = true ↔ P.WellTyped T R := by
  simp only [Pkg.typeCheck, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, OSet.typeCheck_iff]
  constructor
  · rintro ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
    refine ⟨h₁, fun c => ?_, fun c hc => (Exp.hasTy_iff _ _ _).mpr (h₃ c hc), h₄, h₅⟩
    by_cases hc : c ∈ P.cells.map Prod.fst ++ T.cell.map Prod.fst
    · exact h₂ c hc
    · simp only [List.mem_append, not_or] at hc
      rw [List.lookup_eq_none_iff.mpr fun p hp => bne_iff_ne.mpr fun hcp =>
        hc.2 (List.mem_map.mpr ⟨p, hp, hcp.symm⟩)]
      have : P.cells.find? (·.1 == c) = none := by
        simp only [List.find?_eq_none, beq_iff_eq]
        exact fun e he hec => hc.1 (List.mem_map.mpr ⟨e, he, hec⟩)
      rw [this, Option.map_none]
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨⟨⟨⟨h₁, fun c _ => h₂ c⟩, fun c hc => (Exp.hasTy_iff _ _ _).mp (h₃ c hc)⟩, h₄⟩, h₅⟩

instance (T : TyEnv S) (P : Pkg S Imp I) (R : I.Orc → Option (List S.Ty)) :
    Decidable (P.WellTyped T R) :=
  decidable_of_iff _ (Pkg.typeCheck_iff T P R)

/-! ## Well-formed packages are well typed -/

section OfWF

variable (T : TyEnv S) (sc : Site → Option (Ctx S))

mutual

/-- A well-formed body is well typed. -/
theorem Body.wellTyped_of_wf : ∀ (b : Body S Imp) (cur : List RepIdx) (F : Facts S),
    b.WF T sc cur F → b.WellTyped T
  | .ret ms _, _, _, h => (Exp.forall_hasTy_iff T ms).mpr (by simpa using h.2.1)
  | .yield, _, _, _ => trivial
  | .abort _, _, _, _ => trivial
  | .sample _ _ k, _, _, h => ⟨h.1, Body.wellTyped_of_wf k _ _ h.2.2⟩
  | .assign x m k, _, _, h =>
    ⟨(Exp.exists_hasTy_lookup_iff T m _).mpr ⟨h.2.1, h.2.2.1⟩, Body.wellTyped_of_wf k _ _ h.2.2.2.2⟩
  | .letPat p m k₁ k₂, _, _, h => by
    obtain ⟨_, _, hm, hp, _, _, h₁, h₂⟩ := h
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hm
    exact ⟨⟨t, (Pat.hasTy_iff T p t).mpr (hp.trans ht), (Exp.hasTy_iff T m t).mpr ht⟩,
      Body.wellTyped_of_wf k₁ _ _ h₁, Body.wellTyped_of_wf k₂ _ _ h₂⟩
  | .setCell c m k, _, _, h =>
    ⟨(Exp.exists_hasTy_lookup_iff T m _).mpr ⟨h.2.1, h.2.2.1.symm⟩,
      Body.wellTyped_of_wf k _ _ h.2.2.2⟩
  | .ite c k₁ k₂, _, _, h =>
    ⟨(Exp.hasTy_iff T c _).mpr h.2.1, Body.wellTyped_of_wf k₁ _ _ h.2.2.1,
      Body.wellTyped_of_wf k₂ _ _ h.2.2.2⟩
  | .find bs k, _, _, h => ⟨Branches.wellTyped_of_wf bs _ _ h.1, Body.wellTyped_of_wf k _ _ h.2⟩
  | .event _ ms k, _, _, h =>
    ⟨(Exp.forall_hasTy_iff T ms).mpr (by simpa using h.2.1), Body.wellTyped_of_wf k _ _ h.2.2⟩
  | .insert t ms k, _, _, h =>
    ⟨(Exp.hasTyList_iff T ms _).mpr h.2.1, Body.wellTyped_of_wf k _ _ h.2.2⟩
  | .get t ps c k₁ k₂, _, _, h =>
    ⟨(Pat.hasTyList_iff T ps _).mpr h.2.1, (Exp.hasTy_iff T c _).mpr h.2.2.2.2.2.1,
      Body.wellTyped_of_wf k₁ _ _ h.2.2.2.2.2.2.1, Body.wellTyped_of_wf k₂ _ _ h.2.2.2.2.2.2.2⟩
  | .call xs q ms k, _, _, h =>
    ⟨(Exp.hasTyList_iff T ms _).mpr h.2.1, h.2.2.1, Body.wellTyped_of_wf k _ _ h.2.2.2.2.2⟩
  | .hybrid _ _ b₁ b₀, _, _, h =>
    ⟨Body.wellTyped_of_wf b₁ _ _ h.2.1, Body.wellTyped_of_wf b₀ _ _ h.2.2⟩

/-- Well-formed branches are well typed. -/
theorem Branches.wellTyped_of_wf : ∀ (bs : Branches S Imp) (cur : List RepIdx) (F : Facts S),
    bs.WF T sc cur F → bs.WellTyped T
  | .nil, _, _, _ => trivial
  | .cons us defd c k rest, _, _, h =>
    ⟨fun u hu => (h.1 u hu).1,
      fun d hd => (Exp.hasTyList_iff T d.2 _).mpr (by
        rw [List.map_replicate]; exact (h.2.2.1 d hd).2.2),
      (Exp.hasTy_iff T c _).mpr h.2.2.2.2.1, Body.wellTyped_of_wf k _ _ h.2.2.2.2.2.1,
      Branches.wellTyped_of_wf rest _ _ h.2.2.2.2.2.2⟩

end

/-- A well-formed oracle set is well typed. -/
theorem OSet.wellTyped_of_wf : ∀ (Q : OSet S Imp I) (cur : List RepIdx) (F : Facts S),
    Q.WF T sc cur F → Q.WellTyped T
  | .nil, _, _, _ => trivial
  | .par Q₁ Q₂, _, _, h => ⟨OSet.wellTyped_of_wf Q₁ _ _ h.1, OSet.wellTyped_of_wf Q₂ _ _ h.2⟩
  | .repl _ _ Q, _, _, h => OSet.wellTyped_of_wf Q _ _ h.2
  | .decl _ _ b _, _, _, h =>
    ⟨fun x hx => (h.1 x hx).1, Body.wellTyped_of_wf T sc b _ _ h.2.2.1,
      fun c hc => (Exp.hasTy_iff T c _).mpr (h.2.2.2 c hc).2⟩

end OfWF

/-- The types of the cells of a package are those of their first declarations. -/
theorem Pkg.lookup_cellTys (P : Pkg S Imp I) (c : CellId) :
    P.cellTys.lookup c = (P.cells.find? (·.1 == c)).map (·.2.1) := by
  unfold Pkg.cellTys
  induction P.cells with
  | nil => rfl
  | cons e l ih =>
    by_cases h : e.1 = c
    · simp [h]
    · have h₁ : (c == e.1) = false := beq_false_of_ne (Ne.symm h)
      have h₂ : (e.1 == c) = false := beq_false_of_ne h
      simp only [List.map_cons, List.lookup, h₁, List.find?_cons, h₂, ih]

/-- **A well-formed package is well typed** under the types it infers. -/
theorem Pkg.wellTyped_of_wf {P : Pkg S Imp I} (h : P.WF) : P.WellTyped P.tyEnv where
  init := h.initTy
  cellTys := Pkg.lookup_cellTys P
  cells c hc := (Exp.hasTy_iff _ _ _).mpr (h.cells c hc).2
  oracles := OSet.wellTyped_of_wf _ _ _ _ _ h.oracles
  sites e he := by
    obtain ⟨c, _, _, _, hw⟩ := h.sites e he
    exact OSet.wellTyped_of_wf _ _ e.2 _ _ hw

end CatCrypt.GameLang
