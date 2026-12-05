/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Crypto
public import CatCryptCore.GameLang.Link
public import CatCryptCore.Crypto.OracleSubst

/-!
# The `inline` pass: a stateless import replaced by its body

`inline q f P` replaces every call `x̃ <- call q(M̃); k` of the import `q` in the package `P` by the
assignments of the returned terms of the keyless side `f` at `q`, with `M̃` substituted for its
argument variables (`Side.callBody`), and removes `q` from the imports (`ImpSig.erase`). The pass
checks that `f` has no keys and that every call of `q` can take `f` (`Side.callOk`).

The import `f` is stateless: as a protocol over the remaining imports (`OProt.ofImpl` of
`GameLang/Link.lean`, at `CallDec.impl`) it answers a query of `q` by the values of its returned terms on the arguments of
the query, and forwards every other query. The inlined package over a keyed game `K` of the
imports realizes, at distance `0`, the package linked with `f` over `K` (`inline_sound`), and the
package over `K` seen through `f` (`inline_sound_over`). The proof is the substitution of the
program of `f` for the queries of `q` (`OracleAdv.subst`): the body of every instance of the
inlined package is the body of the package with the queries substituted (`Body.run_inline`).

## Main results

* `ImpSig.erase`, `CallDec`, `CallDec.impl` — the imports without one operation, a recognition of
  the queries of that operation, and the stateless import of a side over the remaining imports.
* `Body.inline`, `OSet.inline`, `Pkg.inline`, `Pkg.inlineOk`, `inline` — the pass and its side
  conditions.
* `Side.run_callBody` — the run of the assignments of a side at a call.
* `Body.run_inline`, `Pkg.den_body_inline` — the inlined bodies run as the bodies with the
  queries of `q` substituted.
* `inline_sound`, `inline_sound_over` — soundness of `inline`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Imports without an operation and the stateless import of a side -/

/-- The imports `Imp` without the operation `q`, over the same import game. -/
abbrev ImpSig.erase (Imp : ImpSig S) (q : Imp.Op) : ImpSig S where
  Op := {o : Imp.Op // o ≠ q}
  argTy o := Imp.argTy o.1
  resTy o := Imp.resTy o.1
  Q := Imp.Q
  A := Imp.A
  query o := Imp.query o.1
  answer o := Imp.answer o.1

/-- A recognition of the queries of the operation `q` among the queries of the imports, with an
encoding of results as answers. -/
structure CallDec (Imp : ImpSig S) (q : Imp.Op) where
  /-- The arguments of a query of `q`, `none` for a query of another operation. -/
  dec : Imp.Q → Option (List (Val S))
  /-- The answer encoding the results of a call of `q`. -/
  ans : List (Val S) → Imp.A
  /-- A query of `q` is recognised with its arguments. -/
  dec_query : ∀ vs, dec (Imp.query q vs) = some vs
  /-- A query of another operation is not recognised. -/
  dec_other : ∀ o, o ≠ q → ∀ vs, dec (Imp.query o vs) = none
  /-- The encoded answer decodes to the results. -/
  answer_ans : ∀ ws, Imp.answer q (ans ws) = ws

/-- **The stateless import of a keyless side over the remaining imports.** A query of `q` is
answered by the values of the returned terms of `f` at `q` on its arguments; any other query is
forwarded. -/
def CallDec.impl {q : Imp.Op} (D : CallDec Imp q) (f : Side S Imp.Op) (d : Imp.Q) :
    OracleAdv Imp.Q Imp.A Imp.A :=
  match D.dec d with
  | some vs => .ret (D.ans (f.answer [] q vs))
  | none => .query d .ret

/-! ## The pass -/

section Pass

variable (q : Imp.Op) (f : Side S Imp.Op)

mutual

/-- The body with every call of `q` replaced by the assignments of the returned terms of `f`. -/
def Body.inline : Body S Imp → Body S (Imp.erase q)
  | .ret ms n => .ret ms n
  | .yield => .yield
  | .abort e => .abort e
  | .sample x t k => .sample x t (k.inline)
  | .assign x m k => .assign x m (k.inline)
  | .letPat p m k₁ k₂ => .letPat p m (k₁.inline) (k₂.inline)
  | .setCell c m k => .setCell c m (k.inline)
  | .ite c k₁ k₂ => .ite c (k₁.inline) (k₂.inline)
  | .find bs k => .find (Branches.inline bs) (k.inline)
  | .event e ms k => .event e ms (k.inline)
  | .insert t ms k => .insert t ms (k.inline)
  | .get t ps c k₁ k₂ => .get t ps c (k₁.inline) (k₂.inline)
  | .call xs o ms k =>
    if h : o = q then f.callBody xs q ms (k.inline) else .call xs ⟨o, h⟩ ms (k.inline)
  | .hybrid i n b₁ b₀ => .hybrid i n (b₁.inline) (b₀.inline)

/-- `Body.inline` in the branches of a `find`. -/
def Branches.inline : Branches S Imp → Branches S (Imp.erase q)
  | .nil => .nil
  | .cons us defd c k rest => .cons us defd c (k.inline) (Branches.inline rest)

end

mutual

/-- Whether every call of `q` in a body can take `f` (`Side.callOk`). -/
def Body.inlineOk : Body S Imp → Bool
  | .ret .. | .yield | .abort _ => true
  | .sample _ _ k | .assign _ _ k | .setCell _ _ k | .event _ _ k | .insert _ _ k => k.inlineOk
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ =>
    k₁.inlineOk && k₂.inlineOk
  | .find bs k => Branches.inlineOk bs && k.inlineOk
  | .call xs o ms k => (if o = q then f.callOk xs q ms else true) && k.inlineOk

/-- `Body.inlineOk` in the branches of a `find`. -/
def Branches.inlineOk : Branches S Imp → Bool
  | .nil => true
  | .cons _ _ _ k rest => k.inlineOk && Branches.inlineOk rest

end

/-- `Body.inline` in the bodies of an oracle set. -/
def OSet.inline : OSet S Imp I → OSet S (Imp.erase q) I
  | .nil => .nil
  | .par Q₁ Q₂ => .par Q₁.inline Q₂.inline
  | .repl i n Q => .repl i n Q.inline
  | .decl o xs b g => .decl o xs (b.inline q f) g

/-- `Body.inlineOk` in the bodies of an oracle set. -/
def OSet.inlineOk : OSet S Imp I → Bool
  | .nil => true
  | .par Q₁ Q₂ => Q₁.inlineOk && Q₂.inlineOk
  | .repl _ _ Q => Q.inlineOk
  | .decl _ _ b _ => b.inlineOk q f

/-- The package with every call of `q` replaced by the assignments of the returned terms of `f`,
over the imports without `q`. -/
def Pkg.inline (P : Pkg S Imp I) : Pkg S (Imp.erase q) I where
  init := P.init
  cells := P.cells
  oracles := P.oracles.inline q f
  sites := P.sites.map fun e => (e.1, e.2.inline q f)

/-- **The side conditions of `inline`.** The side `f` has no keys, and every call of `q` can take
it. -/
def Pkg.inlineOk (P : Pkg S Imp I) : Bool :=
  f.keys.isEmpty && P.oracles.inlineOk q f && P.sites.all fun e => e.2.inlineOk q f

/-- **The `inline` pass.** The package `P` with the calls of `q` replaced by the body of the
stateless import `f`, over the imports without `q`, when the side conditions hold. -/
def inline (P : Pkg S Imp I) : Option (Pkg S (Imp.erase q) I) :=
  if P.inlineOk q f then some (P.inline q f) else none

/-- Inlining keeps the branch conditions of a `find`. -/
theorem Branches.query_inline : ∀ bs : Branches S Imp, (Branches.inline q f bs).query = bs.query
  | .nil => rfl
  | .cons us defd c _ rest => by
    simp only [Branches.inline, Branches.query, Branches.query_inline rest]

/-- Inlining keeps the index variables of the branches of a `find`. -/
theorem Branches.vars_inline (bs : Branches S Imp) (j : ℕ) :
    (Branches.inline q f bs).vars j = bs.vars j := by
  simp only [Branches.vars, Branches.query_inline]

end Pass

/-! ## The run of an inlined body -/

section Run

variable (ρ : ParamVal) {q : Imp.Op} (D : CallDec Imp q) (f : Side S Imp.Op)

mutual

/-- **The run of an inlined body.** A body whose calls of `q` take the keyless side `f` runs,
inlined, as the body with the program of the stateless import substituted for the queries. -/
theorem Body.run_inline (hf : f.keys = []) (ι : IdxEnv) :
    ∀ b : Body S Imp, b.inlineOk q f = true → ∀ s : HSt S,
      Prog.run (memH ρ) ((b.inline q f).lower ρ ι) s =
        OracleAdv.subst (D.impl f) (Prog.run (memH ρ) (b.lower ρ ι) s)
  | .ret .., _, s => by simp only [Body.inline, Body.lower, Prog.run, memH, OracleAdv.bind]; rfl
  | .yield, _, s => by simp only [Body.inline, Body.lower, Prog.run]; rfl
  | .abort _, _, s => by simp only [Body.inline, Body.lower, Prog.run, memH, OracleAdv.bind]; rfl
  | .sample x t k, h, s => by
    simp only [Body.inline, Body.lower, Prog.run, memH, OracleAdv.bind, OracleAdv.subst_rand,
      Body.run_inline hf ι k h]
  | .assign x m k, h, s => by
    simp only [Body.inline, Body.lower, Prog.run, memH, OracleAdv.bind, Body.run_inline hf ι k h]
  | .setCell c m k, h, s => by
    simp only [Body.inline, Body.lower, Prog.run, memH, OracleAdv.bind, Body.run_inline hf ι k h]
  | .event e ms k, h, s => by
    simp only [Body.inline, Body.lower, Prog.run, memH, OracleAdv.bind, Body.run_inline hf ι k h]
  | .insert t ms k, h, s => by
    simp only [Body.inline, Body.lower, Prog.run, memH, OracleAdv.bind, Body.run_inline hf ι k h]
  | .letPat p m k₁ k₂, h, s => by
    simp only [Body.inlineOk, Bool.and_eq_true] at h
    simp only [Body.inline, Body.lower, Prog.run, memH, OracleAdv.bind]
    split <;> simp only [Prog.run, memH, OracleAdv.bind, Body.run_inline hf ι _ h.1,
      Body.run_inline hf ι _ h.2]
  | .ite c k₁ k₂, h, s => by
    simp only [Body.inlineOk, Bool.and_eq_true] at h
    simp only [Body.inline, Body.lower, Prog.run, memH, OracleAdv.bind]
    split <;> simp only [Body.run_inline hf ι _ h.1, Body.run_inline hf ι _ h.2]
  | .hybrid i n k₁ k₂, h, s => by
    simp only [Body.inlineOk, Bool.and_eq_true] at h
    simp only [Body.inline, Body.lower]
    split <;> simp only [Body.run_inline hf ι _ h.1, Body.run_inline hf ι _ h.2]
  | .get t ps c k₁ k₂, h, s => by
    simp only [Body.inlineOk, Bool.and_eq_true] at h
    simp only [Body.inline, Body.lower, Prog.run, memH, OracleAdv.bind, OracleAdv.subst_rand]
    congr 1
    funext r
    cases r <;> simp only [Prog.run, memH, OracleAdv.bind, Body.run_inline hf ι _ h.1,
      Body.run_inline hf ι _ h.2]
  | .find bs k, h, s => by
    simp only [Body.inlineOk, Bool.and_eq_true] at h
    simp only [Body.inline, Body.lower, Prog.run, memH, OracleAdv.bind, OracleAdv.subst_rand,
      Branches.query_inline]
    congr 1
    funext r
    cases r <;> simp only [Prog.run, memH, OracleAdv.bind, Branches.run_inline hf ι _ h.1,
      Body.run_inline hf ι _ h.2, Branches.vars_inline]
  | .call xs o ms k, h, s => by
    obtain ⟨m, evs⟩ := s
    simp only [Body.inlineOk, Bool.and_eq_true] at h
    have ih := Body.run_inline hf ι k h.2
    by_cases ho : o = q
    · subst ho
      simp only [ite_true] at h
      have hk : ∀ x ∈ f.keyVars, x ∉ f.args o →
          (m.env ι).read x [] = ((f.keyMem []).arr x []).getD S.dfltVal := by
        simp [Side.keyVars, hf]
      have hxs : ∀ x ∈ xs, x ∉ f.keyVars := by simp [Side.keyVars, hf]
      simp only [Body.inline, dite_true]
      rw [Side.run_callBody ρ ι f [] xs o ms _ m evs h.1 hk hxs]
      simp only [ih, Body.lower, Prog.run, memH, OracleAdv.bind, OracleAdv.subst_query,
        CallDec.impl, D.dec_query, OracleAdv.bind_ret, D.answer_ans]
    · simp only [Body.inline, ho, dite_false, Body.lower, Prog.run, memH, OracleAdv.bind,
        OracleAdv.subst_query, CallDec.impl, D.dec_other o ho, ih]

/-- `Body.run_inline` in the branches of a `find`. -/
theorem Branches.run_inline (hf : f.keys = []) (ι : IdxEnv) :
    ∀ bs : Branches S Imp, Branches.inlineOk q f bs = true → ∀ (j : ℕ) (s : HSt S),
      Prog.run (memH ρ) (Branches.lowerAt ρ ι (Branches.inline q f bs) j) s =
        OracleAdv.subst (D.impl f) (Prog.run (memH ρ) (Branches.lowerAt ρ ι bs j) s)
  | .nil, _, _, s => by simp only [Branches.inline, Branches.lowerAt, Prog.run]; rfl
  | .cons _ _ _ k _, h, 0, s => by
    simp only [Branches.inlineOk, Bool.and_eq_true] at h
    simp only [Branches.inline, Branches.lowerAt, Body.run_inline hf ι k h.1]
  | .cons _ _ _ _ rest, h, j + 1, s => by
    simp only [Branches.inlineOk, Bool.and_eq_true] at h
    simp only [Branches.inline, Branches.lowerAt, Branches.run_inline hf ι rest h.2 j]

end

end Run

/-! ## Instances, guards and call programs of the inlined package -/

section Den

variable (ρ : ParamVal) (q : Imp.Op) (f : Side S Imp.Op)

/-- The instances of an inlined oracle set are those of the oracle set, inlined. -/
theorem OSet.inst?_inline : ∀ (Q : OSet S Imp I) (ι : IdxEnv) (o : I.Orc) (ĩ : List ℕ),
    (Q.inline q f).inst? ρ ι o ĩ = (Q.inst? ρ ι o ĩ).map fun r => (r.1, r.2.1, r.2.2.inline q f)
  | .nil, _, _, _ => rfl
  | .par Q₁ Q₂, ι, o, ĩ => by
    rw [OSet.inline, OSet.inst?, OSet.inst?, OSet.inst?_inline Q₁, OSet.inst?_inline Q₂]
    cases Q₁.inst? ρ ι o ĩ <;> rfl
  | .repl i n Q, ι, o, v :: ĩ => by
    rw [OSet.inline, OSet.inst?, OSet.inst?]
    split
    · exact OSet.inst?_inline Q _ o ĩ
    · rfl
  | .repl _ _ _, _, _, [] => rfl
  | .decl o' xs b g, ι, o, ĩ => by
    rw [OSet.inline, OSet.inst?, OSet.inst?]
    split <;> rfl

/-- Inlining keeps the guards of an oracle set. -/
theorem OSet.guard?_inline : ∀ (Q : OSet S Imp I) (ι : IdxEnv) (o : I.Orc) (ĩ : List ℕ),
    (Q.inline q f).guard? ρ ι o ĩ = Q.guard? ρ ι o ĩ
  | .nil, _, _, _ => rfl
  | .par Q₁ Q₂, ι, o, ĩ => by
    rw [OSet.inline, OSet.guard?, OSet.guard?, OSet.guard?_inline Q₁, OSet.guard?_inline Q₂]
  | .repl i n Q, ι, o, v :: ĩ => by
    rw [OSet.inline, OSet.guard?, OSet.guard?]
    split
    · exact OSet.guard?_inline Q _ o ĩ
    · rfl
  | .repl _ _ _, _, _, [] => rfl
  | .decl o' xs b g, ι, o, ĩ => by
    rw [OSet.inline, OSet.guard?, OSet.guard?]

/-- The body of an instance of an oracle set whose calls take `f` takes `f`. -/
theorem OSet.inlineOk_inst? : ∀ (Q : OSet S Imp I) (ι : IdxEnv) (o : I.Orc) (ĩ : List ℕ)
    (r : IdxEnv × List (Var × S.Ty) × Body S Imp), Q.inst? ρ ι o ĩ = some r →
      Q.inlineOk q f = true → r.2.2.inlineOk q f = true
  | .nil, _, _, _, _, h, _ => by simp [OSet.inst?] at h
  | .par Q₁ Q₂, ι, o, ĩ, r, h, hQ => by
    simp only [OSet.inlineOk, Bool.and_eq_true] at hQ
    rw [OSet.inst?] at h
    cases h₁ : Q₁.inst? ρ ι o ĩ with
    | none =>
      rw [h₁, Option.none_or] at h
      exact OSet.inlineOk_inst? Q₂ ι o ĩ r h hQ.2
    | some r₁ =>
      rw [h₁, Option.some_or] at h
      exact OSet.inlineOk_inst? Q₁ ι o ĩ r (h₁.trans h) hQ.1
  | .repl i n Q, ι, o, v :: ĩ, r, h, hQ => by
    rw [OSet.inst?] at h
    split at h
    · exact OSet.inlineOk_inst? Q _ o ĩ r h hQ
    · cases h
  | .repl _ _ _, _, _, [], _, h, _ => by simp [OSet.inst?] at h
  | .decl o' xs b g, ι, o, ĩ, r, h, hQ => by
    rw [OSet.inst?] at h
    split at h
    · cases h
      exact hQ
    · cases h

/-- The oracle sets of the sites of an inlined package are those of the package, inlined. -/
theorem Pkg.oset?_inline (P : Pkg S Imp I) (st : Option Site) :
    (P.inline q f).oset? st = (P.oset? st).map (OSet.inline q f) := by
  cases st with
  | none => rfl
  | some n =>
    simp only [Pkg.oset?, Pkg.inline, List.find?_map, Option.map_map]
    rfl

/-- Inlining keeps the sites of a package. -/
theorem Pkg.siteList_inline (P : Pkg S Imp I) : (P.inline q f).siteList = P.siteList := by
  simp [Pkg.siteList, Pkg.inline, List.map_map, Function.comp_def]

/-- The instances of an inlined package are those of the package, inlined. -/
theorem Pkg.inst?_inline (P : Pkg S Imp I) (av : AvailMap) (o : I.Orc) (ĩ : List ℕ) :
    (P.inline q f).inst? ρ av o ĩ =
      (P.inst? ρ av o ĩ).map fun r => (r.1, r.2.1, r.2.2.inline q f) := by
  unfold Pkg.inst?
  rw [Pkg.siteList_inline, ← findSome?_map_option]
  congr 1
  funext sp
  rw [Pkg.oset?_inline]
  cases av sp.1 sp.2 with
  | none => rfl
  | some ι =>
    cases P.oset? sp.1 with
    | none => rfl
    | some Q => exact OSet.inst?_inline ρ q f Q ι o _

/-- Inlining keeps the guards of a package. -/
theorem Pkg.guardOk_inline (P : Pkg S Imp I) (m : Mem S) (av : AvailMap) (o : I.Orc)
    (ĩ : List ℕ) (vs : List (Val S)) :
    (P.inline q f).guardOk ρ m av o ĩ vs = P.guardOk ρ m av o ĩ vs := by
  have ha : (P.inline q f).argBinds ρ av o ĩ vs = P.argBinds ρ av o ĩ vs := by
    unfold Pkg.argBinds
    rw [Pkg.inst?_inline]
    cases P.inst? ρ av o ĩ <;> rfl
  have hg : (P.inline q f).guard? ρ av o ĩ = P.guard? ρ av o ĩ := by
    unfold Pkg.guard?
    rw [Pkg.siteList_inline]
    congr 1
    funext sp
    rw [Pkg.oset?_inline]
    cases av sp.1 sp.2 with
    | none => rfl
    | some ι =>
      cases P.oset? sp.1 with
      | none => rfl
      | some Q => exact OSet.guard?_inline ρ q f Q ι o _
  unfold Pkg.guardOk
  rw [hg, ha]
  rfl

/-- The body of an instance of a package whose calls take `f` takes `f`. -/
theorem Pkg.inlineOk_inst? (P : Pkg S Imp I) (hP : P.inlineOk q f = true) (av : AvailMap)
    (o : I.Orc) (ĩ : List ℕ) (r : IdxEnv × List (Var × S.Ty) × Body S Imp)
    (h : P.inst? ρ av o ĩ = some r) : r.2.2.inlineOk q f = true := by
  simp only [Pkg.inlineOk, Bool.and_eq_true, List.all_eq_true] at hP
  obtain ⟨sp, -, hsp⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨ι, -, hι⟩ := Option.bind_eq_some_iff.1 hsp
  obtain ⟨Q, hQ, hr⟩ := Option.bind_eq_some_iff.1 hι
  refine OSet.inlineOk_inst? ρ q f Q _ o _ r hr ?_
  cases hs : sp.1 with
  | none =>
    rw [hs, Pkg.oset?] at hQ
    cases hQ
    exact hP.1.2
  | some n =>
    rw [hs, Pkg.oset?] at hQ
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hQ
    exact hP.2 e (List.mem_of_find?_eq_some he)

end Den

section Prot

variable (ρ : ParamVal) {q : Imp.Op} (D : CallDec Imp q) (f : Side S Imp.Op)

/-- The draws of the first activation run alike before and after inlining. -/
theorem run_initFold_inline : ∀ (l : List (Var × S.Ty)) (s : HSt S),
    Prog.run (memH ρ) (initFold (Imp := Imp.erase q) l (.pure ())) s =
      OracleAdv.subst (D.impl f) (Prog.run (memH ρ) (initFold (Imp := Imp) l (.pure ())) s)
  | [], s => rfl
  | xt :: l, s => by
    simp only [initFold, List.foldr_cons] at *
    simp only [Prog.run, memH, OracleAdv.bind, OracleAdv.subst_rand]
    congr 1
    funext b
    exact run_initFold_inline l _

/-- **The call program of an inlined package.** It runs as the call program of the package with
the program of the stateless import substituted for the queries. -/
theorem Pkg.run_callProg_inline (hf : f.keys = []) (P : Pkg S Imp I) (started : Bool)
    (ι : IdxEnv) (xs : List (Var × S.Ty)) (vs : List (Val S)) (b : Body S Imp)
    (hb : b.inlineOk q f = true) (s : HSt S) :
    Prog.run (memH ρ) ((P.inline q f).callProg ρ started ι xs vs (b.inline q f)) s =
      OracleAdv.subst (D.impl f) (Prog.run (memH ρ) (P.callProg ρ started ι xs vs b) s) := by
  unfold Pkg.callProg
  rw [Prog.run_freeBind, Prog.run_freeBind, OracleAdv.subst_bind]
  have hI : Prog.run (memH ρ) (if started then .pure () else (P.inline q f).initProg) s =
      OracleAdv.subst (D.impl f)
        (Prog.run (memH ρ) (if started then .pure () else P.initProg) s) := by
    cases started
    · exact run_initFold_inline ρ D f P.init s
    · rfl
  rw [hI]
  congr 1
  funext r
  simp only [Prog.run, memH, OracleAdv.bind, Body.run_inline ρ D f hf ι b hb]

/-- **The bodies of an inlined package.** The body of an instance of the inlined package is the
body of the package with the program of the stateless import substituted for the queries. -/
theorem Pkg.den_body_inline (hf : f.keys = []) (enc : ExportEnc S I) (P : Pkg S Imp I)
    (hP : P.inlineOk q f = true) (st : DenSt S) (o : I.Orc) (i : I.Idx o) (a : I.Arg o) :
    ((P.inline q f).den ρ enc).body st o i a =
      OracleAdv.subst (D.impl f) ((P.den ρ enc).body st o i a) := by
  simp only [Pkg.den]
  rw [Pkg.inst?_inline]
  cases h : P.inst? ρ st.avail o (enc.idx o i) with
  | none => rfl
  | some r =>
    obtain ⟨ι, xs, b⟩ := r
    have hb := Pkg.inlineOk_inst? ρ q f P hP _ o _ _ h
    simp only [Option.map_some]
    rw [OracleAdv.subst_bind, Pkg.run_callProg_inline ρ D f hf P _ ι xs _ b hb]
    rfl

/-- Inlining keeps the available instances of the denotation. -/
theorem Pkg.den_avail_inline (enc : ExportEnc S I) (P : Pkg S Imp I) (st : DenSt S) (o : I.Orc)
    (i : I.Idx o) : ((P.inline q f).den ρ enc).avail st o i = (P.den ρ enc).avail st o i := by
  simp only [Pkg.den, Pkg.inst?_inline, Option.isSome_map]

/-- Inlining keeps the argument check of the denotation. -/
theorem Pkg.den_acc_inline (enc : ExportEnc S I) (P : Pkg S Imp I) (st : DenSt S) (o : I.Orc)
    (i : I.Idx o) (a : I.Arg o) :
    ((P.inline q f).den ρ enc).acc st o i a = (P.den ρ enc).acc st o i a := by
  simp only [Pkg.den, Pkg.guardOk_inline]

/-- A configuration of the denotation of a package as one of the inlined package. -/
def Pkg.inlineConf (enc : ExportEnc S I) (P : Pkg S Imp I) (c : CvConf (P.den ρ enc).skel) :
    CvConf ((P.inline q f).den ρ enc).skel :=
  ⟨c.st, c.used, c.log, c.stopped⟩

/-- **A step of the protocol of an inlined package** is a step of the protocol of the package
with the program of the stateless import substituted for the queries. -/
theorem Pkg.prot_step_inline (hf : f.keys = []) (enc : ExportEnc S I) (P : Pkg S Imp I)
    (hP : P.inlineOk q f = true) (c : CvConf (P.den ρ enc).skel) (a : CvCall I) :
    ((P.inline q f).den ρ enc).prot.step (P.inlineConf ρ f enc c) a =
      OracleAdv.subst (D.impl f) (((P.den ρ enc).prot.step c a).bind
        fun p => .ret (P.inlineConf ρ f enc p.1, p.2)) := by
  have hb : ((P.inline q f).den ρ enc).skel.blocked (P.inlineConf ρ f enc c) a =
      (P.den ρ enc).skel.blocked c a := by
    simp only [CvGame.blocked, Pkg.inlineConf]
    rw [Pkg.den_avail_inline ρ f enc P c.st a.1 a.2.1,
      Pkg.den_acc_inline ρ f enc P c.st a.1 a.2.1 a.2.2]
  simp only [CvCtx.prot, hb]
  split
  · rfl
  · refine (congrArg (fun A => OracleAdv.bind A _)
      (Pkg.den_body_inline ρ D f hf enc P hP c.st a.1 a.2.1 a.2.2)).trans ?_
    rw [OracleAdv.bind_assoc]
    simp only [OracleAdv.bind_ret, OracleAdv.subst_bind, OracleAdv.subst_ret]
    rfl

end Prot

/-! ## Soundness -/

/-- **Soundness of `inline`.** The package `P` linked with the stateless import `f` over a keyed
game `K` of the imports realizes the inlined package over `K` at distance `0`. -/
theorem inline_sound (ρ : ParamVal) (enc : ExportEnc S I) {q : Imp.Op} (D : CallDec Imp q)
    (f : Side S Imp.Op) {P : Pkg S Imp I} {P' : Pkg S (Imp.erase q) I}
    (h : inline q f P = some P') (K : KeyedGame Imp.Q Imp.A) :
    Realizes (((P.den ρ enc).prot.link (OProt.ofImpl (D.impl f))).sys K) (P'.sysOver ρ enc K)
      fun _ _ => 0 := by
  unfold inline at h
  split at h
  · rename_i hP
    cases h
    have hf : f.keys = [] := by
      simp only [Pkg.inlineOk, Bool.and_eq_true, List.isEmpty_iff] at hP
      exact hP.1.1
    exact OProt.link_ofImpl_realizes _ _ _ (P.inlineConf ρ f enc) rfl
      (fun c a => Pkg.prot_step_inline ρ D f hf enc P hP c a) K
  · cases h

/-- **Soundness of `inline` over the imports seen through `f`.** The inlined package over a keyed
game `K` realizes the package over `K` seen through the stateless import `f` at distance `0`. -/
theorem inline_sound_over (ρ : ParamVal) (enc : ExportEnc S I) {q : Imp.Op} (D : CallDec Imp q)
    (f : Side S Imp.Op) {P : Pkg S Imp I} {P' : Pkg S (Imp.erase q) I}
    (h : inline q f P = some P') (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P'.sysOver ρ enc K) (P.sysOver ρ enc (K.over (OProt.ofImpl (D.impl f))))
      fun _ _ => 0 := by
  have h₁ := inline_sound ρ enc D f h K
  have h₂ := OProt.link_realizes (P.den ρ enc).prot (OProt.ofImpl (D.impl f)) K
  simpa using Realizes.trans (fun ζ => (h₁ ζ).symm) h₂

end CatCrypt.GameLang
