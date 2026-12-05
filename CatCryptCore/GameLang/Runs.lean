/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Denotation

/-!
# Runs of programs of the game language

Semantic facts about runs of lowered bodies against the memory handler that use no
well-formedness check: the possible outputs of oracle programs, safety of runs, writes of
memories, frame and monotonicity of runs, and the read sets of runs.

## Main results

* `Pat.vars`, `Body.defs`, `Branches.defs`, `Body.retSites`, `OSet.decls`, `Pkg.decls`,
  `Pkg.allDefs` — the variables bound by a pattern, the variables a body defines, the sites it
  returns to, and the declarations and definitions of a package.
* `OracleAdv.Returns`, `OracleAdv.returns_of_mem_support_run` — the possible outputs of an
  oracle program, which contain the support of every run.
* `Prog.Safe`, `Prog.returns_of_safe` — every effect of a run satisfies a predicate at the state
  it runs from, and every outcome satisfies a postcondition.
* `Mem.write_arr_of_not_mem`, `Mem.write_isSome`, `Mem.write_tbl`, `Mem.write_append` — writes
  of memories; `memH_arr`, `Prog.run_arr` — the arrays after a run whose effects write only at
  given indices and variables.
* `Body.lower_writes` — **frame**: a run of a body writes, among the arrays, only those its body
  defines and only at the current indices; `Body.run_frame`, `Body.run_mono` — the arrays
  outside, and **memory monotonicity**: a run from a memory where the arrays of its body are
  undefined at the current indices redefines no defined array cell.
* `Body.run_congr` — **read sets**: runs of a body from memories that agree on the arrays
  occurring in it, the cells and the tables are related step by step, with equal outcomes and
  final memories that agree on the same arrays.
* `OracleAdv.Rel`, `OracleAdv.Rel.run_map_eq` — oracle programs related step by step, and the
  equality of the images of their runs.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Variables of patterns -/

mutual

/-- The variables bound by a pattern, in order. -/
def Pat.vars : Pat S → List Var
  | .var x _ => [x]
  | .app _ ps => Pat.varsList ps
  | .eq _ => []

/-- The variables bound by a list of patterns, in order. -/
def Pat.varsList : List (Pat S) → List Var
  | [] => []
  | p :: ps => p.vars ++ Pat.varsList ps

end

/-! ## Definitions of a body -/

mutual

/-- The variables a body defines: drawn, assigned, bound by a pattern, a `find` or a call. -/
def Body.defs : Body S Imp → List Var
  | .ret .. | .yield | .abort _ => []
  | .sample x _ k | .assign x _ k => x :: k.defs
  | .letPat p _ k₁ k₂ => p.vars ++ k₁.defs ++ k₂.defs
  | .setCell _ _ k | .event _ _ k | .insert _ _ k => k.defs
  | .ite _ k₁ k₂ | .hybrid _ _ k₁ k₂ => k₁.defs ++ k₂.defs
  | .find bs k => Branches.defs bs ++ k.defs
  | .get _ ps _ k₁ k₂ => Pat.varsList ps ++ k₁.defs ++ k₂.defs
  | .call xs _ _ k => xs ++ k.defs

/-- The variables the branches of a `find` define: their index variables and the definitions
of their bodies. -/
def Branches.defs : Branches S Imp → List Var
  | .nil => []
  | .cons us _ _ k rest => us.map Prod.fst ++ k.defs ++ Branches.defs rest

end

mutual

/-- The sites a body returns to. -/
def Body.retSites : Body S Imp → List Site
  | .ret _ n => [n]
  | .yield | .abort _ => []
  | .sample _ _ k | .assign _ _ k | .setCell _ _ k | .event _ _ k | .insert _ _ k
  | .call _ _ _ k => k.retSites
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ =>
    k₁.retSites ++ k₂.retSites
  | .find bs k => Branches.retSites bs ++ k.retSites

/-- The sites the branches of a `find` return to. -/
def Branches.retSites : Branches S Imp → List Site
  | .nil => []
  | .cons _ _ _ k rest => k.retSites ++ Branches.retSites rest

end

/-! ## Declarations and definitions of a package -/

/-- The oracle declarations of an oracle set: name, arguments and body. -/
def OSet.decls : OSet S Imp I → List (I.Orc × List (Var × S.Ty) × Body S Imp)
  | .nil => []
  | .par Q₁ Q₂ => Q₁.decls ++ Q₂.decls
  | .repl _ _ Q => Q.decls
  | .decl o xs b _ => [(o, xs, b)]

/-- The oracle declarations of a package. -/
def Pkg.decls (P : Pkg S Imp I) : List (I.Orc × List (Var × S.Ty) × Body S Imp) :=
  P.oracles.decls ++ P.sites.flatMap fun e => e.2.decls

/-- The definitions of a package: its draws, then for each declaration its arguments and the
variables its body defines, without repetition. -/
def Pkg.allDefs (P : Pkg S Imp I) : List Var :=
  P.init.map Prod.fst ++ P.decls.flatMap fun d => (d.2.1.map Prod.fst ++ d.2.2.defs).eraseDups

end CatCrypt.GameLang

/-! ## Possible outputs of oracle programs -/

namespace CatCrypt.Crypto.OracleAdv

variable {D R α β : Type}

/-- The possible outputs of an oracle program: a draw takes a value in the support of its
distribution, a query takes any answer. -/
inductive Returns : OracleAdv D R α → α → Prop
  /-- A returned value is a possible output. -/
  | ret (a : α) : Returns (.ret a) a
  /-- A possible output after a value of the support of a draw. -/
  | rand {γ : Type} (p : PMF γ) (k : γ → OracleAdv D R α) (b : γ) (a : α) :
      b ∈ p.support → Returns (k b) a → Returns (.rand p k) a
  /-- A possible output after an answer to a query. -/
  | query (d : D) (k : R → OracleAdv D R α) (r : R) (a : α) :
      Returns (k r) a → Returns (.query d k) a

/-- The possible output of a returned value is that value. -/
@[simp] theorem returns_ret_iff (a x : α) : (OracleAdv.ret a : OracleAdv D R α).Returns x ↔ x = a :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .ret a⟩

/-- The possible outputs of a draw. -/
@[simp] theorem returns_rand_iff {γ : Type} (p : PMF γ) (k : γ → OracleAdv D R α) (x : α) :
    (OracleAdv.rand p k).Returns x ↔ ∃ b ∈ p.support, (k b).Returns x :=
  ⟨fun h => by cases h with | rand _ _ b _ hb h => exact ⟨b, hb, h⟩,
    fun ⟨b, hb, h⟩ => .rand p k b x hb h⟩

/-- The possible outputs of a query. -/
@[simp] theorem returns_query_iff (d : D) (k : R → OracleAdv D R α) (x : α) :
    (OracleAdv.query d k).Returns x ↔ ∃ r, (k r).Returns x :=
  ⟨fun h => by cases h with | query _ _ r _ h => exact ⟨r, h⟩, fun ⟨r, h⟩ => .query d k r x h⟩

/-- A possible output of `A.bind f` is a possible output of `f` at a possible output of `A`. -/
theorem returns_bind_iff (A : OracleAdv D R α) (f : α → OracleAdv D R β) (c : β) :
    (A.bind f).Returns c ↔ ∃ a, A.Returns a ∧ (f a).Returns c := by
  induction A with
  | ret a => simp [bind]
  | rand p k ih => simp only [bind, returns_rand_iff, ih]; grind
  | query d k ih => simp only [bind, returns_query_iff, ih]; grind

/-- Every output in the support of a run of an oracle program is a possible output. -/
theorem returns_of_mem_support_run {σ : Type} (O : σ → D → PMF (R × σ)) (A : OracleAdv D R α)
    (s : σ) (x : α × σ) (hx : x ∈ (run O A s).support) : A.Returns x.1 := by
  induction A generalizing s with
  | ret a =>
    rw [run_ret, PMF.mem_support_pure_iff] at hx
    subst hx
    exact .ret a
  | rand p k ih =>
    rw [run_rand, PMF.mem_support_bind_iff] at hx
    obtain ⟨b, hb, hx⟩ := hx
    exact .rand p k b _ hb (ih b s hx)
  | query d k ih =>
    rw [run_query, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, -, hx⟩ := hx
    exact .query d k y.1 _ (ih y.1 y.2 hx)

end CatCrypt.Crypto.OracleAdv

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Safety of runs of programs -/

namespace Prog

variable {σ D R : Type} (h : (op : CvOp S Imp) → σ → OracleAdv D R (op.Res × σ))

/-- **Safety of a run.** Every effect of a run of a program against the handler `h` satisfies
`P` at the state it runs from, and every outcome satisfies `post`. -/
def Safe (P : CvOp S Imp → σ → Prop) {α : Type} (post : α → σ → Prop) :
    Prog S Imp α → σ → Prop
  | .pure a, s => post a s
  | .liftBind op k, s => P op s ∧ ∀ r, (h op s).Returns r → Safe P post (k r.1) r.2

variable {h}

/-- The outcome of a safe run satisfies the postcondition. -/
theorem returns_of_safe {P : CvOp S Imp → σ → Prop} {α : Type} {post : α → σ → Prop}
    (prog : Prog S Imp α) (s : σ) (hs : Safe h P post prog s) {a : α} {s' : σ}
    (hr : (run h prog s).Returns (a, s')) : post a s' := by
  induction prog generalizing s with
  | pure x =>
    have := (OracleAdv.returns_ret_iff _ _).1 hr
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    exact hs
  | liftBind op k ih =>
    obtain ⟨r, hr1, hr2⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
    exact ih r.1 r.2 (hs.2 r hr1) hr2

/-- Safety is monotone in the predicate and the postcondition. -/
theorem Safe.mono {P P' : CvOp S Imp → σ → Prop} {α : Type} {post post' : α → σ → Prop}
    (hP : ∀ op s, P op s → P' op s) (hpost : ∀ a s, post a s → post' a s)
    (prog : Prog S Imp α) (s : σ) (hs : Safe h P post prog s) : Safe h P' post' prog s := by
  induction prog generalizing s with
  | pure x => exact hpost _ _ hs
  | liftBind op k ih => exact ⟨hP _ _ hs.1, fun r hr => ih r.1 r.2 (hs.2 r hr)⟩

/-- A program followed by a continuation is safe when the program is safe with a postcondition
from which the continuation is safe. -/
theorem Safe.bind {P : CvOp S Imp → σ → Prop} {α β : Type} {mid : α → σ → Prop}
    {post : β → σ → Prop} (prog : Prog S Imp α) (f : α → Prog S Imp β) (s : σ)
    (hs : Safe h P mid prog s) (hf : ∀ a s', mid a s' → Safe h P post (f a) s') :
    Safe h P post (PFunctor.FreeM.bind prog f) s := by
  induction prog generalizing s with
  | pure x => exact hf _ _ hs
  | liftBind op k ih => exact ⟨hs.1, fun r hr => ih r.1 r.2 (hs.2 r hr)⟩

end Prog

/-! ## Writes of memories -/

namespace Mem

variable (m : Mem S) (ĩ : List ℕ)

/-- A write leaves the arrays of other variables, and other indices. -/
theorem write_arr_of_not_mem (bs : List (Var × Val S)) (x : Var) (w : List ℕ)
    (hx : x ∉ bs.map Prod.fst ∨ w ≠ ĩ) : (m.write ĩ bs).arr x w = m.arr x w := by
  induction bs generalizing m with
  | nil => rfl
  | cons b bs ih =>
    simp only [Mem.write]
    rw [ih]
    · by_cases hb : x = b.1
      · subst hb
        simp only [List.map_cons, List.mem_cons, true_or, not_true_eq_false, false_or] at hx
        simp [Function.update, hx]
      · simp [Function.update, hb]
    · simp only [List.map_cons, List.mem_cons, not_or] at hx
      tauto

/-- A write keeps defined arrays defined. -/
theorem write_isSome (bs : List (Var × Val S)) (x : Var) (w : List ℕ)
    (hx : (m.arr x w).isSome) : ((m.write ĩ bs).arr x w).isSome := by
  induction bs generalizing m with
  | nil => exact hx
  | cons b bs ih =>
    apply ih
    by_cases hb : x = b.1
    · subst hb
      by_cases hw : w = ĩ <;> simp [Function.update, hw, hx]
    · simp [Function.update, hb, hx]

/-- A write defines its variables at its indices. -/
theorem write_isSome_of_mem (bs : List (Var × Val S)) (x : Var) (hx : x ∈ bs.map Prod.fst) :
    ((m.write ĩ bs).arr x ĩ).isSome := by
  induction bs generalizing m with
  | nil => simp at hx
  | cons b bs ih =>
    simp only [List.map_cons, List.mem_cons] at hx
    simp only [Mem.write]
    rcases hx with rfl | hx
    · apply write_isSome
      simp
    · exact ih _ hx

/-- A write leaves the tables. -/
@[simp] theorem write_tbl (bs : List (Var × Val S)) : (m.write ĩ bs).tbl = m.tbl := by
  induction bs generalizing m with
  | nil => rfl
  | cons b bs ih => exact ih _

/-- The arrays after a write depend only on the arrays before it. -/
theorem write_arr_congr (m' : Mem S) (bs : List (Var × Val S)) (h : m.arr = m'.arr) :
    (m.write ĩ bs).arr = (m'.write ĩ bs).arr := by
  induction bs generalizing m m' with
  | nil => exact h
  | cons b bs ih => exact ih _ _ (by simp [h])

/-- Two writes at the same indices are one write. -/
theorem write_append (bs bs' : List (Var × Val S)) :
    m.write ĩ (bs ++ bs') = (m.write ĩ bs).write ĩ bs' := by
  induction bs generalizing m with
  | nil => rfl
  | cons b bs ih => exact ih _

end Mem

/-! ## Effects of the memory handler -/

/-- An effect writes arrays only at the indices `ĩ` and only variables of `X`. -/
def CvOp.WritesIn (ĩ : List ℕ) (X : List Var) : CvOp S Imp → Prop
  | .write w bs => w = ĩ ∧ ∀ b ∈ bs, b.1 ∈ X
  | _ => True

variable (ρ : ParamVal)

/-- The arrays after an effect of the memory handler that writes only at `ĩ` and only variables
of `X` are the arrays before it after a write of such variables at `ĩ`. -/
theorem memH_arr {op : CvOp S Imp} {s : HSt S} {r : op.Res × HSt S}
    (hr : (memH ρ op s).Returns r) {ĩ : List ℕ} {X : List Var} (hw : op.WritesIn ĩ X) :
    ∃ bs : List (Var × Val S), (∀ b ∈ bs, b.1 ∈ X) ∧ r.2.1.arr = (s.1.write ĩ bs).arr := by
  cases op <;> simp only [memH, OracleAdv.returns_ret_iff, OracleAdv.returns_rand_iff,
    OracleAdv.returns_query_iff] at hr
  case write w bs =>
    subst hr
    obtain ⟨rfl, hX⟩ := hw
    exact ⟨bs, hX, rfl⟩
  all_goals refine ⟨[], by simp, ?_⟩
  all_goals first
    | (subst hr; rfl)
    | (obtain ⟨_, _, rfl⟩ := hr; rfl)

/-- The arrays after a run whose effects write only at `ĩ` and only variables of `X` are the
arrays before it after a write of such variables at `ĩ`. -/
theorem Prog.run_arr {α : Type} (prog : Prog S Imp α) (s : HSt S) {ĩ : List ℕ} {X : List Var}
    (hs : Prog.Safe (memH ρ) (fun op _ => op.WritesIn ĩ X) (fun _ _ => True) prog s)
    {a : α} {s' : HSt S} (hr : (Prog.run (memH ρ) prog s).Returns (a, s')) :
    ∃ bs : List (Var × Val S), (∀ b ∈ bs, b.1 ∈ X) ∧ s'.1.arr = (s.1.write ĩ bs).arr := by
  induction prog generalizing s with
  | pure x =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj ((OracleAdv.returns_ret_iff _ _).1 hr)
    exact ⟨[], by simp, rfl⟩
  | liftBind op k ih =>
    obtain ⟨r, hr1, hr2⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
    obtain ⟨bs₁, h₁, e₁⟩ := memH_arr ρ hr1 hs.1
    obtain ⟨bs₂, h₂, e₂⟩ := ih r.1 r.2 (hs.2 r hr1) hr2
    refine ⟨bs₁ ++ bs₂, fun b hb => ?_, ?_⟩
    · rcases List.mem_append.1 hb with hb | hb
      · exact h₁ b hb
      · exact h₂ b hb
    · rw [e₂, Mem.write_append]
      exact Mem.write_arr_congr _ _ _ _ e₁

/-! ## Patterns, `find` and `get` -/

mutual

/-- The bindings of a successful match bind the variables of the pattern. -/
theorem Pat.matchIn_vars (e : ExpEnv S) : ∀ (p : Pat S) (v : Val S) (bs : List (Var × Val S)),
    Pat.matchIn e p v = some bs → bs.map Prod.fst = p.vars
  | .var x t, v, bs, h => by
    simp only [Pat.matchIn] at h
    split_ifs at h
    cases h
    rfl
  | .eq m, v, bs, h => by
    simp only [Pat.matchIn] at h
    split_ifs at h
    cases h
    rfl
  | .app f ps, v, bs, h => by
    simp only [Pat.matchIn] at h
    split at h
    · exact Pat.matchList_vars e ps _ bs h
    · cases h

/-- The bindings of a successful match of a list of patterns bind their variables. -/
theorem Pat.matchList_vars (e : ExpEnv S) :
    ∀ (ps : List (Pat S)) (vs : List (Val S)) (bs : List (Var × Val S)),
    Pat.matchList e ps vs = some bs → bs.map Prod.fst = Pat.varsList ps
  | [], [], bs, h => by
    simp only [Pat.matchList, Option.some.injEq] at h
    subst h
    rfl
  | p :: ps, v :: vs, bs, h => by
    simp only [Pat.matchList] at h
    split at h
    · rename_i b bs' h₁ h₂
      cases h
      rw [List.map_append, Pat.matchIn_vars e p v b h₁, Pat.matchList_vars e ps vs bs' h₂]
      rfl
    · cases h
  | [], _ :: _, _, h => by simp [Pat.matchList] at h
  | _ :: _, [], _, h => by simp [Pat.matchList] at h

end

/-- A value chosen by `find` satisfies the condition. -/
theorem cvFind_cond_of_mem_support {ι : Type} [Fintype ι] (cond : ι → Bool) (i : ι)
    (h : some i ∈ (cvFind cond).support) : cond i = true := by
  rw [PMF.mem_support_iff, cvFind_eq_uniform] at h
  split_ifs at h with hc
  · exact hc
  · exact absurd rfl h

/-- A candidate chosen by the `find` of the branch conditions `q` names a branch whose condition
holds at the chosen indices. -/
theorem FindQ.holds_of_mem_support (q : FindQ S) (m : Mem S) (ι : IdxEnv) (jv : ℕ × List ℕ)
    (h : some jv ∈ (q.dist ρ m ι).support) : ∃ br, q[jv.1]? = some br ∧ br.holds m ι jv.2 := by
  unfold FindQ.dist at h
  rw [PMF.support_map] at h
  obtain ⟨o, ho, he⟩ := h
  cases o with
  | none => cases he
  | some k =>
    simp only [Option.map_some, Option.some.injEq] at he
    subst he
    have hc := cvFind_cond_of_mem_support _ _ ho
    split at hc
    · exact ⟨_, by assumption, hc⟩
    · cases hc

/-- The bindings chosen by a `get` are the bindings of a matching entry. -/
theorem getDist_mem_support (m : Mem S) (ι : IdxEnv) (t : S.TblName) (ps : List (Pat S))
    (c : Exp S) (bs : List (Var × Val S)) (h : some bs ∈ (getDist m ι t ps c).support) :
    ∃ ent ∈ m.tbl t, Pat.matchList (m.env ι) ps ent = some bs ∧
      c.eval ((m.write ι.vals bs).env ι) = S.boolVal true := by
  unfold getDist at h
  rw [PMF.support_map] at h
  obtain ⟨o, -, he⟩ := h
  cases o with
  | none => cases he
  | some k =>
    simp only [Option.map_some, Option.some.injEq] at he
    have hmem : bs ∈ getMatches m ι t ps c := he ▸ List.getElem_mem _
    unfold getMatches at hmem
    obtain ⟨ent, hent, hf⟩ := List.mem_filterMap.1 hmem
    split at hf
    · rename_i bs' hm
      split_ifs at hf with hc
      cases hf
      exact ⟨ent, hent, hm, hc⟩
    · cases hf

/-- The index variables of a branch of a `find` are defined by the branches. -/
theorem Branches.mem_vars_defs : ∀ (bs : Branches S Imp) (j : ℕ) (u : Var × ParamId),
    u ∈ bs.vars j → u.1 ∈ bs.defs
  | .nil, j, u, h => by simp [Branches.vars, Branches.query] at h
  | .cons us _ _ _ _, 0, u, h => by
    simp only [Branches.vars, Branches.query, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some] at h
    simp only [Branches.defs, List.mem_append, List.mem_map]
    exact Or.inl (Or.inl ⟨u, h, rfl⟩)
  | .cons _ _ _ _ rest, j + 1, u, h => by
    have h' : u ∈ rest.vars j := by
      simpa [Branches.vars, Branches.query] using h
    simp only [Branches.defs, List.mem_append]
    exact Or.inr (Branches.mem_vars_defs rest j u h')

/-- The variables bound by `findBind` are index variables of the branch. -/
theorem mem_findBind {us : List (Var × ParamId)} {vs : List ℕ} {b : Var × Val S}
    (h : b ∈ findBind us vs) : ∃ u ∈ us, b.1 = u.1 := by
  unfold findBind at h
  obtain ⟨uv, huv, rfl⟩ := List.mem_map.1 h
  exact ⟨uv.1, List.of_mem_zip huv |>.1, rfl⟩

/-! ## Frame and monotonicity -/

mutual

/-- **Frame of a body.** Every write of a run of a body is at the current indices and of
variables the body defines. -/
theorem Body.lower_writes (ι : IdxEnv) (X : List Var) : ∀ (b : Body S Imp),
    (∀ x ∈ b.defs, x ∈ X) → ∀ s : HSt S,
    Prog.Safe (memH ρ) (fun op _ => op.WritesIn ι.vals X) (fun _ _ => True) (b.lower ρ ι) s
  | .ret ms n, _, s => ⟨trivial, fun _ _ => trivial⟩
  | .yield, _, s => trivial
  | .abort e, _, s => ⟨trivial, fun _ _ => trivial⟩
  | .sample x t k, hX, s =>
    ⟨trivial, fun _ _ => ⟨⟨rfl, by simpa using hX x (by simp [Body.defs])⟩,
      fun _ _ => Body.lower_writes ι X k (fun y hy => hX y (by simp [Body.defs, hy])) _⟩⟩
  | .assign x m k, hX, s =>
    ⟨trivial, fun _ _ => ⟨⟨rfl, by simpa using hX x (by simp [Body.defs])⟩,
      fun _ _ => Body.lower_writes ι X k (fun y hy => hX y (by simp [Body.defs, hy])) _⟩⟩
  | .letPat p m k₁ k₂, hX, s => by
    refine ⟨trivial, fun _ _ => ⟨trivial, fun r hr => ?_⟩⟩
    rcases r with ⟨_ | bs, s'⟩
    · exact Body.lower_writes ι X k₂ (fun y hy => hX y (by simp [Body.defs, hy])) _
    · have hr := Prod.mk.inj ((OracleAdv.returns_ret_iff _ _).1 hr)
      refine ⟨⟨rfl, fun b hb => hX _ ?_⟩, fun _ _ =>
        Body.lower_writes ι X k₁ (fun y hy => hX y (by simp [Body.defs, hy])) _⟩
      have := Pat.matchIn_vars _ p _ bs hr.1.symm
      simp only [Body.defs, List.mem_append]
      exact Or.inl (Or.inl (this ▸ List.mem_map_of_mem hb))
  | .setCell c m k, hX, s =>
    ⟨trivial, fun _ _ => ⟨trivial,
      fun _ _ => Body.lower_writes ι X k (fun y hy => hX y (by simp [Body.defs, hy])) _⟩⟩
  | .ite c k₁ k₂, hX, s => by
    refine ⟨trivial, fun r _ => ?_⟩
    dsimp only
    split
    · exact Body.lower_writes ι X k₁ (fun y hy => hX y (by simp [Body.defs, hy])) _
    · exact Body.lower_writes ι X k₂ (fun y hy => hX y (by simp [Body.defs, hy])) _
  | .find bs k, hX, s => by
    refine ⟨trivial, fun r _ => ?_⟩
    rcases r with ⟨_ | jv, s'⟩
    · exact Body.lower_writes ι X k (fun y hy => hX y (by simp [Body.defs, hy])) _
    · refine ⟨⟨rfl, fun b hb => ?_⟩, fun _ _ => Branches.lowerAt_writes ι X bs
        (fun y hy => hX y (by simp [Body.defs, hy])) jv.1 _⟩
      obtain ⟨u, hu, hbu⟩ := mem_findBind hb
      exact hX _ (by simp [Body.defs, hbu, Branches.mem_vars_defs bs _ u hu])
  | .event e ms k, hX, s =>
    ⟨trivial, fun _ _ => ⟨trivial,
      fun _ _ => Body.lower_writes ι X k (fun y hy => hX y (by simp [Body.defs, hy])) _⟩⟩
  | .insert t ms k, hX, s =>
    ⟨trivial, fun _ _ => ⟨trivial,
      fun _ _ => Body.lower_writes ι X k (fun y hy => hX y (by simp [Body.defs, hy])) _⟩⟩
  | .get t ps c k₁ k₂, hX, s => by
    refine ⟨trivial, fun r hr => ?_⟩
    simp only [memH, OracleAdv.returns_rand_iff, OracleAdv.returns_ret_iff] at hr
    obtain ⟨o, ho, rfl⟩ := hr
    rcases o with _ | bs
    · exact Body.lower_writes ι X k₂ (fun y hy => hX y (by simp [Body.defs, hy])) _
    · refine ⟨⟨rfl, fun b hb => hX _ ?_⟩, fun _ _ =>
        Body.lower_writes ι X k₁ (fun y hy => hX y (by simp [Body.defs, hy])) _⟩
      obtain ⟨ent, -, hm, -⟩ := getDist_mem_support _ _ _ _ _ _ ho
      have := Pat.matchList_vars _ ps ent bs hm
      simp only [Body.defs, List.mem_append]
      exact Or.inl (Or.inl (this ▸ List.mem_map_of_mem hb))
  | .call xs q ms k, hX, s =>
    ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨⟨rfl, fun b hb =>
      hX _ (by simp [Body.defs, (List.of_mem_zip hb).1])⟩,
      fun _ _ => Body.lower_writes ι X k (fun y hy => hX y (by simp [Body.defs, hy])) _⟩⟩⟩
  | .hybrid i n b₁ b₀, hX, s => by
    simp only [Body.lower]
    split
    · exact Body.lower_writes ι X b₁ (fun y hy => hX y (by simp [Body.defs, hy])) _
    · exact Body.lower_writes ι X b₀ (fun y hy => hX y (by simp [Body.defs, hy])) _

/-- The frame of the branches of a `find`. -/
theorem Branches.lowerAt_writes (ι : IdxEnv) (X : List Var) : ∀ (bs : Branches S Imp),
    (∀ x ∈ bs.defs, x ∈ X) → ∀ (j : ℕ) (s : HSt S),
    Prog.Safe (memH ρ) (fun op _ => op.WritesIn ι.vals X) (fun _ _ => True)
      (Branches.lowerAt ρ ι bs j) s
  | .nil, _, _, _ => trivial
  | .cons _ _ _ k _, hX, 0, s =>
    Body.lower_writes ι X k (fun y hy => hX y (by simp [Branches.defs, hy])) s
  | .cons _ _ _ _ rest, hX, j + 1, s =>
    Branches.lowerAt_writes ι X rest (fun y hy => hX y (by simp [Branches.defs, hy])) j s

end

/-- **Frame of a run.** The arrays after a run of a body are the arrays before it after a write,
at the current indices, of variables the body defines. -/
theorem Body.run_frame (b : Body S Imp) (ι : IdxEnv) (s : HSt S) {o : Out S} {s' : HSt S}
    (hr : (Prog.run (memH ρ) (b.lower ρ ι) s).Returns (o, s')) :
    ∃ bs : List (Var × Val S), (∀ p ∈ bs, p.1 ∈ b.defs) ∧ s'.1.arr = (s.1.write ι.vals bs).arr :=
  Prog.run_arr ρ _ s (Body.lower_writes ρ ι b.defs b (fun _ h => h) s) hr

/-- A run of a body leaves the arrays of the variables it does not define, and every array at
other indices than the current ones. -/
theorem Body.run_arr_eq (b : Body S Imp) (ι : IdxEnv) (s : HSt S) {o : Out S} {s' : HSt S}
    (hr : (Prog.run (memH ρ) (b.lower ρ ι) s).Returns (o, s')) (x : Var) (w : List ℕ)
    (h : x ∉ b.defs ∨ w ≠ ι.vals) : s'.1.arr x w = s.1.arr x w := by
  obtain ⟨bs, hbs, e⟩ := Body.run_frame ρ b ι s hr
  rw [e]
  apply Mem.write_arr_of_not_mem
  rcases h with h | h
  · refine Or.inl fun hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact h (hbs p hp)
  · exact Or.inr h

/-- A memory extends another: every defined array cell keeps its value. -/
def Mem.Le (m m' : Mem S) : Prop := ∀ x w v, m.arr x w = some v → m'.arr x w = some v

/-- **Memory monotonicity.** A run of a body from a memory where the variables it defines are
undefined at the current indices extends the memory: no defined array cell is redefined. -/
theorem Body.run_mono (b : Body S Imp) (ι : IdxEnv) (s : HSt S) {o : Out S} {s' : HSt S}
    (hr : (Prog.run (memH ρ) (b.lower ρ ι) s).Returns (o, s'))
    (hfresh : ∀ x ∈ b.defs, s.1.arr x ι.vals = none) : Mem.Le s.1 s'.1 := by
  intro x w v hv
  rw [Body.run_arr_eq ρ b ι s hr x w]
  · exact hv
  · by_contra hc
    simp only [not_or, not_not] at hc
    rw [hc.2, hfresh x hc.1] at hv
    cases hv

/-- A run of a body keeps defined arrays defined. -/
theorem Body.run_isSome (b : Body S Imp) (ι : IdxEnv) (s : HSt S) {o : Out S} {s' : HSt S}
    (hr : (Prog.run (memH ρ) (b.lower ρ ι) s).Returns (o, s')) (x : Var) (w : List ℕ)
    (h : (s.1.arr x w).isSome) : (s'.1.arr x w).isSome := by
  obtain ⟨bs, -, e⟩ := Body.run_frame ρ b ι s hr
  rw [e]
  exact Mem.write_isSome _ _ _ _ _ h

/-! ## Replication indices -/

section Index

variable {m : Mem S} {ι : IdxEnv}

/-- The value of a replication index bound once in the indices is its value. -/
theorem IdxEnv.map_get (ι : IdxEnv) (h : (ι.map Prod.fst).Nodup) :
    (ι.map Prod.fst).map ι.get = ι.vals := by
  induction ι with
  | nil => rfl
  | cons b ι ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h ⊢
    simp only [IdxEnv.vals, List.map_cons] at ih ⊢
    refine List.cons_eq_cons.2 ⟨by simp [IdxEnv.get], ?_⟩
    rw [← ih h.2]
    apply List.map_congr_left
    intro j hj
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hj
    have hne : (b.1 == c.1) = false := by
      simp only [beq_eq_false_iff_ne]
      rintro he
      exact h.1 ⟨c, hc, he.symm⟩
    simp [IdxEnv.get, hne]

/-- The values of the replication indices of the scope, read by `defFact`. -/
theorem evalList_map_idx (cur : List RepIdx) :
    (Exp.evalList (m.env ι) (cur.map Exp.idx)).map S.valIdx = cur.map ι.get := by
  rw [Exp.evalList_eq_map, List.map_map, List.map_map]
  apply List.map_congr_left
  intro i _
  simp [Exp.eval, Mem.env]

end Index

/-! ## Results of the effects of the memory handler -/

section MemH

variable {s : HSt S}

/-- The result of a `read`. -/
theorem memH_read_eq {ms : List (Exp S)} {ι : IdxEnv} {r : List (Val S) × HSt S}
    (hr : (memH (Imp := Imp) ρ (.read ms ι) s).Returns r) :
    r = (Exp.evalList (s.1.env ι) ms, s) := (OracleAdv.returns_ret_iff _ _).1 hr

/-- The state after a write. -/
theorem memH_write_eq {ĩ : List ℕ} {bs : List (Var × Val S)} {r : Unit × HSt S}
    (hr : (memH (Imp := Imp) ρ (.write ĩ bs) s).Returns r) : r.2 = (s.1.write ĩ bs, s.2) := by
  rw [(OracleAdv.returns_ret_iff _ _).1 hr]

/-- The state after a draw. -/
theorem memH_sample_eq {t : S.Ty} {r : S.Car t × HSt S}
    (hr : (memH (Imp := Imp) ρ (.sample t) s).Returns r) : r.2 = s := by
  obtain ⟨_, _, h⟩ := (OracleAdv.returns_rand_iff _ _ _).1 hr
  rw [(OracleAdv.returns_ret_iff _ _).1 h]

/-- The result of a pattern match. -/
theorem memH_matchPat_eq {p : Pat S} {v : Val S} {ι : IdxEnv}
    {r : Option (List (Var × Val S)) × HSt S}
    (hr : (memH (Imp := Imp) ρ (.matchPat p v ι) s).Returns r) :
    r = (Pat.matchIn (s.1.env ι) p v, s) := (OracleAdv.returns_ret_iff _ _).1 hr

/-- The result of a `find`. -/
theorem memH_find_eq {q : FindQ S} {ι : IdxEnv} {r : Option (ℕ × List ℕ) × HSt S}
    (hr : (memH (Imp := Imp) ρ (.find q ι) s).Returns r) :
    ∃ o ∈ (q.dist ρ s.1 ι).support, r = (o, s) := by
  obtain ⟨o, ho, h⟩ := (OracleAdv.returns_rand_iff _ _ _).1 hr
  exact ⟨o, ho, (OracleAdv.returns_ret_iff _ _).1 h⟩

/-- The result of a `get`. -/
theorem memH_get_eq {t : S.TblName} {ps : List (Pat S)} {c : Exp S} {ι : IdxEnv}
    {r : Option (List (Var × Val S)) × HSt S}
    (hr : (memH (Imp := Imp) ρ (.get t ps c ι) s).Returns r) :
    ∃ o ∈ (getDist s.1 ι t ps c).support, r = (o, s) := by
  obtain ⟨o, ho, h⟩ := (OracleAdv.returns_rand_iff _ _ _).1 hr
  exact ⟨o, ho, (OracleAdv.returns_ret_iff _ _).1 h⟩

/-- The result of a call of an imported operation. -/
theorem memH_call_eq {q : Imp.Op} {vs : List (Val S)} {r : List (Val S) × HSt S}
    (hr : (memH (Imp := Imp) ρ (.call q vs) s).Returns r) :
    ∃ a, r = (Imp.answer q a, s) := by
  obtain ⟨a, h⟩ := (OracleAdv.returns_query_iff _ _ _).1 hr
  exact ⟨a, (OracleAdv.returns_ret_iff _ _).1 h⟩

/-- The state after a cell update, an event or a table insertion keeps the arrays. -/
theorem memH_arr_eq_of_unit {op : CvOp S Imp} {r : op.Res × HSt S}
    (hop : ∀ ĩ bs, op ≠ .write ĩ bs) (hr : (memH ρ op s).Returns r) : r.2.1.arr = s.1.arr := by
  obtain ⟨bs, hbs, e⟩ :=
    memH_arr ρ hr (ĩ := []) (X := []) (by cases op <;> simp_all [CvOp.WritesIn])
  rw [e]
  cases bs with
  | nil => rfl
  | cons b _ => exact absurd (hbs b (by simp)) (by simp)

end MemH

/-! ## Sizes of the answers and of the index tuples -/

/-- The answers of the imported operations have as many values as their result types. -/
def ImpSig.WellSized (Imp : ImpSig S) : Prop :=
  ∀ q a, (Imp.answer q a).length = (Imp.resTy q).length

/-- The variables bound by `findBind` at as many values as index variables. -/
theorem findBind_fst (us : List (Var × ParamId)) (vs : List ℕ) (h : vs.length = us.length) :
    (findBind (S := S) us vs).map Prod.fst = us.map Prod.fst := by
  unfold findBind
  rw [List.map_map]
  change (us.zip vs).map (Prod.fst ∘ Prod.fst) = _
  rw [← List.map_map, List.map_fst_zip (by omega)]

/-- An index tuple below the bounds `ns` has their length. -/
theorem length_of_mem_tuples : ∀ (ns vs : List ℕ), vs ∈ tuples ns → vs.length = ns.length
  | [], vs, h => by simp only [tuples, List.mem_singleton] at h; simp [h]
  | n :: ns, vs, h => by
    simp only [tuples, List.mem_flatMap, List.mem_map] at h
    obtain ⟨v, -, ws, hws, rfl⟩ := h
    simp [length_of_mem_tuples ns ws hws]

/-- A candidate chosen by a `find` names a branch and has an index value per index variable. -/
theorem FindQ.length_of_mem_support (q : FindQ S) (m : Mem S) (ι : IdxEnv) (jv : ℕ × List ℕ)
    (h : some jv ∈ (q.dist ρ m ι).support) :
    ∃ br, q[jv.1]? = some br ∧ jv.2.length = br.1.length := by
  unfold FindQ.dist at h
  rw [PMF.support_map] at h
  obtain ⟨o, -, he⟩ := h
  cases o with
  | none => cases he
  | some k =>
    simp only [Option.map_some, Option.some.injEq] at he
    have hmem : jv ∈ q.cands ρ := he ▸ List.getElem_mem _
    simp only [FindQ.cands, List.mem_flatMap, List.mem_map] at hmem
    obtain ⟨⟨br, j⟩, hbj, vs, hvs, rfl⟩ := hmem
    exact ⟨br, List.mem_zipIdx_iff_getElem?.1 hbj, by simpa using length_of_mem_tuples _ _ hvs⟩

/-! ## Runs only define arrays -/

/-- An effect of the memory handler keeps defined arrays defined. -/
theorem memH_isSome {op : CvOp S Imp} {s : HSt S} {r : op.Res × HSt S}
    (hr : (memH ρ op s).Returns r) (x : Var) (w : List ℕ) (h : (s.1.arr x w).isSome) :
    (r.2.1.arr x w).isSome := by
  cases op with
  | write ĩ bs =>
    rw [memH_write_eq ρ hr]
    exact Mem.write_isSome _ _ _ _ _ h
  | _ =>
    rw [memH_arr_eq_of_unit ρ (by intros; simp) hr]
    exact h

/-- A property of states kept when arrays only become defined holds at every outcome of a run
from a state that has it. -/
theorem Prog.safe_grow {α : Type} (Q : HSt S → Prop)
    (hQ : ∀ s s', (∀ x w, (s.1.arr x w).isSome → (s'.1.arr x w).isSome) → Q s → Q s')
    (prog : Prog S Imp α) (s : HSt S) (hs : Q s) :
    Prog.Safe (memH ρ) (fun _ _ => True) (fun _ s' => Q s') prog s := by
  induction prog generalizing s with
  | pure x => exact hs
  | liftBind op k ih => exact ⟨trivial, fun r hr => ih r.1 r.2 (hQ _ _ (memH_isSome ρ hr) hs)⟩

/-- A run keeps defined arrays defined. -/
theorem Prog.run_isSome {α : Type} (prog : Prog S Imp α) (s : HSt S) {a : α} {s' : HSt S}
    (hr : (Prog.run (memH ρ) prog s).Returns (a, s')) (x : Var) (w : List ℕ)
    (h : (s.1.arr x w).isSome) : (s'.1.arr x w).isSome :=
  Prog.returns_of_safe _ _ (Prog.safe_grow ρ (fun s' => ∀ x w, (s.1.arr x w).isSome →
    (s'.1.arr x w).isSome) (fun _ _ hg h x w hx => hg x w (h x w hx)) prog s
    (fun _ _ h => h)) hr x w h

/-- Two safety statements of one run. -/
theorem Prog.Safe.and {σ D R : Type} {h : (op : CvOp S Imp) → σ → OracleAdv D R (op.Res × σ)}
    {P P' : CvOp S Imp → σ → Prop} {α : Type} {post post' : α → σ → Prop}
    (prog : Prog S Imp α) (s : σ) (h₁ : Prog.Safe h P post prog s)
    (h₂ : Prog.Safe h P' post' prog s) :
    Prog.Safe h (fun op s => P op s ∧ P' op s) (fun a s => post a s ∧ post' a s) prog s := by
  induction prog generalizing s with
  | pure x => exact ⟨h₁, h₂⟩
  | liftBind op k ih => exact ⟨⟨h₁.1, h₂.1⟩, fun r hr => ih r.1 r.2 (h₁.2 r hr) (h₂.2 r hr)⟩

/-! ## Indices of extended environments -/

/-- The value of a replication index bound in a prefix of the indices. -/
theorem IdxEnv.get_append_of_mem (ι ext : IdxEnv) (i : RepIdx) (h : i ∈ ι.map Prod.fst) :
    IdxEnv.get (ι ++ ext) i = ι.get i := by
  unfold IdxEnv.get
  rw [List.find?_append]
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
  have : (ι.find? fun c => c.1 == b.1).isSome := List.find?_isSome.2 ⟨b, hb, by simp⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 this
  simp [hc]

/-- The values of the argument of an oracle are at least as many as the arguments of each of its
declarations. -/
def ExportEnc.ArgsSized (enc : ExportEnc S I) (P : Pkg S Imp I) : Prop :=
  ∀ o xs b, (o, xs, b) ∈ P.decls → ∀ a, xs.length ≤ (enc.arg o a).length

end CatCrypt.GameLang

/-! ## Oracle programs related step by step -/

namespace CatCrypt.Crypto.OracleAdv

variable {D R α β : Type}

/-- Two oracle programs of the same shape, step by step: the same draws and queries, and outputs
related by `E`. -/
inductive Rel {α β : Type} (E : α → β → Prop) : OracleAdv D R α → OracleAdv D R β → Prop
  /-- Related outputs. -/
  | ret (a : α) (b : β) : E a b → Rel E (.ret a) (.ret b)
  /-- The same draw, with related continuations. -/
  | rand {γ : Type} (p : PMF γ) (k₁ : γ → OracleAdv D R α) (k₂ : γ → OracleAdv D R β) :
      (∀ x, Rel E (k₁ x) (k₂ x)) → Rel E (.rand p k₁) (.rand p k₂)
  /-- The same query, with related continuations. -/
  | query (d : D) (k₁ : R → OracleAdv D R α) (k₂ : R → OracleAdv D R β) :
      (∀ r, Rel E (k₁ r) (k₂ r)) → Rel E (.query d k₁) (.query d k₂)

/-- Related programs followed by continuations related at related outputs are related. -/
theorem Rel.bind {γ δ : Type} {E : α → β → Prop} {E' : γ → δ → Prop} {A : OracleAdv D R α}
    {B : OracleAdv D R β} {f : α → OracleAdv D R γ} {g : β → OracleAdv D R δ}
    (h : Rel E A B) (hf : ∀ a b, E a b → Rel E' (f a) (g b)) : Rel E' (A.bind f) (B.bind g) := by
  induction h with
  | ret a b hab => exact hf a b hab
  | rand p k₁ k₂ _ ih => exact .rand p _ _ fun x => ih x
  | query d k₁ k₂ _ ih => exact .query d _ _ fun r => ih r

/-- Related programs run against one oracle give equal distributions of the images of their
outputs, when related outputs have equal images. -/
theorem Rel.run_map_eq {σ γ : Type} (O : σ → D → PMF (R × σ)) {E : α → β → Prop}
    {f : α → γ} {g : β → γ} (hE : ∀ a b, E a b → f a = g b) {A : OracleAdv D R α}
    {B : OracleAdv D R β} (h : Rel E A B) (s : σ) :
    (run O A s).map (fun x => (f x.1, x.2)) = (run O B s).map (fun x => (g x.1, x.2)) := by
  induction h generalizing s with
  | ret a b hab => simp [run_ret, PMF.pure_map, hE a b hab]
  | rand p k₁ k₂ _ ih => simp only [run_rand, PMF.map_bind, ih]
  | query d k₁ k₂ _ ih => simp only [run_query, PMF.map_bind, ih]

end CatCrypt.Crypto.OracleAdv

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Read sets -/

/-- Every effect of a program, at every result of the effects before it, satisfies `P`. -/
def Prog.AllOps (P : CvOp S Imp → Prop) {α : Type} : Prog S Imp α → Prop
  | .pure _ => True
  | .liftBind op k => P op ∧ ∀ r, Prog.AllOps P (k r)

/-- Runs of a program from related states are related step by step, when every effect of the
program, run from related states, is. -/
theorem Prog.run_rel {σ D R : Type} (h : (op : CvOp S Imp) → σ → OracleAdv D R (op.Res × σ))
    (Rs : σ → σ → Prop) (P : CvOp S Imp → Prop)
    (hop : ∀ op s₁ s₂, P op → Rs s₁ s₂ →
      OracleAdv.Rel (fun r₁ r₂ => r₁.1 = r₂.1 ∧ Rs r₁.2 r₂.2) (h op s₁) (h op s₂))
    {α : Type} (prog : Prog S Imp α) (hP : Prog.AllOps P prog) (s₁ s₂ : σ) (hs : Rs s₁ s₂) :
    OracleAdv.Rel (fun x y => x.1 = y.1 ∧ Rs x.2 y.2) (Prog.run h prog s₁)
      (Prog.run h prog s₂) := by
  induction prog generalizing s₁ s₂ with
  | pure x => exact .ret _ _ ⟨rfl, hs⟩
  | liftBind op k ih =>
    refine OracleAdv.Rel.bind (hop op s₁ s₂ hP.1 hs) fun r₁ r₂ hr => ?_
    obtain ⟨he, hr⟩ := hr
    rw [← he]
    exact ih r₁.1 (hP.2 _) _ _ hr

/-- Two memories agree on the arrays of the variables of `X`, on the cells and on the tables. -/
def Mem.AgreeOn (X : Var → Prop) (m m' : Mem S) : Prop :=
  (∀ x, X x → m.arr x = m'.arr x) ∧ m.cell = m'.cell ∧ m.tbl = m'.tbl

/-- The variables an effect reads are in `X`. -/
def CvOp.ReadsIn (X : Var → Prop) : CvOp S Imp → Prop
  | .read ms _ => ∀ x, Exp.occursList x ms = true → X x
  | .matchPat p _ _ => ∀ x, p.occurs x = true → X x
  | .find q _ => ∀ br ∈ q, ∀ x,
      (br.2.1.any (fun d => d.1 == x || Exp.occursList x d.2) || br.2.2.occurs x) = true → X x
  | .get _ ps c _ => ∀ x, (ps.any (Pat.occurs x) || c.occurs x) = true → X x
  | _ => True

/-- A write at the same indices of the same bindings keeps an agreement on the array of `x`. -/
theorem Mem.write_arr_congr_at (m m' : Mem S) (ĩ : List ℕ) (bs : List (Var × Val S)) (x : Var)
    (h : m.arr x = m'.arr x) : (m.write ĩ bs).arr x = (m'.write ĩ bs).arr x := by
  induction bs generalizing m m' with
  | nil => exact h
  | cons b bs ih =>
    apply ih
    by_cases hb : x = b.1
    · subst hb
      simp [h]
    · simp [Function.update, hb, h]

/-- The environments of memories agreeing on the array of `x` read `x` equally. -/
theorem Mem.env_congr {m m' : Mem S} (ι : IdxEnv) {x : Var} (h : m.arr x = m'.arr x) :
    (m.env ι).read x = (m'.env ι).read x ∧ (m.env ι).defd x = (m'.env ι).defd x :=
  ⟨by funext vs; simp [Mem.env, h], by funext vs; simp [Mem.env, h]⟩

section Congr

variable {e e' : ExpEnv S}

mutual

/-- A pattern matches equally in environments that agree on the indices, the cells, and the
arrays of the variables occurring in it. -/
theorem Pat.matchIn_congr (hi : e.idx = e'.idx) (hc : e.cell = e'.cell) :
    ∀ (p : Pat S) (v : Val S),
    (∀ x, p.occurs x = true → e.read x = e'.read x ∧ e.defd x = e'.defd x) →
    Pat.matchIn e p v = Pat.matchIn e' p v
  | .var _ _, _, _ => by simp only [Pat.matchIn]
  | .eq m, v, h => by
    simp only [Pat.matchIn]
    rw [Exp.eval_congr hi hc m fun x hx => h x (by simpa [Pat.occurs] using hx)]
  | .app f ps, v, h => by
    simp only [Pat.matchIn]
    by_cases hv : ∃ args : List (Val S), args.map Sigma.fst = S.dom f ∧ S.interp f args = v
    · simp only [hv, ↓reduceDIte]
      refine Pat.matchList_congr hi hc ps _ fun x hx => h x ?_
      simp only [Pat.occurs_app, List.any_eq_true] at hx ⊢
      obtain ⟨p, hp, hpx⟩ := hx
      exact ⟨⟨p, hp⟩, List.mem_attach _ _, hpx⟩
    · simp only [hv, ↓reduceDIte]

/-- `Pat.matchIn_congr` on lists of patterns. -/
theorem Pat.matchList_congr (hi : e.idx = e'.idx) (hc : e.cell = e'.cell) :
    ∀ (ps : List (Pat S)) (vs : List (Val S)),
    (∀ x, ps.any (Pat.occurs x) = true → e.read x = e'.read x ∧ e.defd x = e'.defd x) →
    Pat.matchList e ps vs = Pat.matchList e' ps vs
  | [], [], _ => rfl
  | p :: ps, v :: vs, h => by
    simp only [Pat.matchList]
    rw [Pat.matchIn_congr hi hc p v fun x hx => h x (by simp [hx]),
      Pat.matchList_congr hi hc ps vs fun x hx => h x (by simp [hx])]
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl

end

end Congr

/-- `List.all` of functions agreeing on the list. -/
theorem list_all_congr {γ : Type} (l : List γ) (f g : γ → Bool) (h : ∀ a ∈ l, f a = g a) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons]
    rw [h a (by simp), ih fun b hb => h b (by simp [hb])]

/-- The condition of a `find` branch holds equally at memories that agree on the arrays it
reads. -/
theorem FindBr.holds_congr {m m' : Mem S} {X : Var → Prop} (hm : Mem.AgreeOn X m m')
    (ι : IdxEnv) (br : FindBr S) (vs : List ℕ)
    (hX : ∀ x, (br.2.1.any (fun d => d.1 == x || Exp.occursList x d.2) ||
      br.2.2.occurs x) = true → X x) :
    br.holds m ι vs = br.holds m' ι vs := by
  have hw : ∀ x, X x → (m.write ι.vals (findBind br.1 vs)).arr x =
      (m'.write ι.vals (findBind br.1 vs)).arr x :=
    fun x hx => Mem.write_arr_congr_at _ _ _ _ _ (hm.1 x hx)
  have hcell : ((m.write ι.vals (findBind br.1 vs)).env ι).cell =
      ((m'.write ι.vals (findBind br.1 vs)).env ι).cell := by simp [Mem.env, hm.2.1]
  simp only [FindBr.holds]
  rw [Exp.eval_congr (e := (m.write ι.vals (findBind br.1 vs)).env ι)
      (e' := (m'.write ι.vals (findBind br.1 vs)).env ι) rfl hcell br.2.2
      fun x hx => Mem.env_congr ι (hw x (hX x (by simp [hx]))),
    list_all_congr _ _ _ fun d hd => ?_]
  have h1 : X d.1 := hX d.1 (by simp only [Bool.or_eq_true, List.any_eq_true]; grind)
  rw [Exp.evalList_congr (e := (m.write ι.vals (findBind br.1 vs)).env ι)
      (e' := (m'.write ι.vals (findBind br.1 vs)).env ι) rfl hcell d.2
      fun x hx => Mem.env_congr ι (hw x (hX x (by
      simp only [Bool.or_eq_true, List.any_eq_true]; exact Or.inl ⟨d, hd, by simp [hx]⟩))),
    (Mem.env_congr ι (hw d.1 h1)).2]

/-- The `find` of branch conditions draws equally at memories that agree on the arrays the
conditions read. -/
theorem FindQ.dist_congr {m m' : Mem S} {X : Var → Prop} (hm : Mem.AgreeOn X m m')
    (ρ : ParamVal) (q : FindQ S) (ι : IdxEnv)
    (hX : ∀ br ∈ q, ∀ x, (br.2.1.any (fun d => d.1 == x || Exp.occursList x d.2) ||
      br.2.2.occurs x) = true → X x) :
    q.dist ρ m ι = q.dist ρ m' ι := by
  unfold FindQ.dist
  congr 2
  funext k
  rcases hq : q[((q.cands ρ)[k]).1]? with _ | br
  · rfl
  · exact FindBr.holds_congr hm ι br _ (hX br (List.mem_of_getElem? hq))

/-- A `get` draws equally at memories that agree on the arrays its patterns and its condition
read and on the tables. -/
theorem getDist_congr {m m' : Mem S} {X : Var → Prop} (hm : Mem.AgreeOn X m m') (ι : IdxEnv)
    (t : S.TblName) (ps : List (Pat S)) (c : Exp S)
    (hX : ∀ x, (ps.any (Pat.occurs x) || c.occurs x) = true → X x) :
    getDist m ι t ps c = getDist m' ι t ps c := by
  have hg : getMatches m ι t ps c = getMatches m' ι t ps c := by
    unfold getMatches
    rw [hm.2.2]
    congr 1
    funext ent
    rw [Pat.matchList_congr (e := m.env ι) (e' := m'.env ι) rfl (by simp [Mem.env, hm.2.1]) ps
      ent fun x hx => Mem.env_congr ι (hm.1 x (hX x (by simp [hx])))]
    split
    · rename_i bs _
      rw [Exp.eval_congr (e := (m.write ι.vals bs).env ι) (e' := (m'.write ι.vals bs).env ι) rfl
        (by simp [Mem.env, hm.2.1]) c fun x hx => Mem.env_congr ι
          (Mem.write_arr_congr_at _ _ _ _ _ (hm.1 x (hX x (by simp [hx]))))]
    · rfl
  have key : ∀ l l' : List (List (Var × Val S)), l = l' →
      (cvFind fun _ : Fin l.length => true).map (Option.map fun k => l[k]) =
        (cvFind fun _ : Fin l'.length => true).map (Option.map fun k => l'[k]) := by
    rintro l _ rfl
    rfl
  exact key _ _ hg

variable (ρ : ParamVal)

/-- An effect of the memory handler that reads in `X`, run from states agreeing on `X` with the
same events, gives equal results and states agreeing on `X` with the same events, step by
step. -/
theorem memH_rel (X : Var → Prop) (op : CvOp S Imp) (s₁ s₂ : HSt S) (hP : op.ReadsIn X)
    (hs : Mem.AgreeOn X s₁.1 s₂.1 ∧ s₁.2 = s₂.2) :
    OracleAdv.Rel (fun r₁ r₂ => r₁.1 = r₂.1 ∧ (Mem.AgreeOn X r₁.2.1 r₂.2.1 ∧ r₁.2.2 = r₂.2.2))
      (memH ρ op s₁) (memH ρ op s₂) := by
  obtain ⟨⟨ha, hc, ht⟩, he⟩ := hs
  cases op with
  | sample t => exact .rand _ _ _ fun v => .ret _ _ ⟨rfl, ⟨ha, hc, ht⟩, he⟩
  | read ms ι =>
    refine .ret _ _ ⟨?_, ⟨ha, hc, ht⟩, he⟩
    exact Exp.evalList_congr (e := s₁.1.env ι) (e' := s₂.1.env ι) rfl (by simp [Mem.env, hc]) ms
      fun x hx => Mem.env_congr ι (ha x (hP x hx))
  | write ĩ bs =>
    exact .ret _ _ ⟨rfl, ⟨fun x hx => Mem.write_arr_congr_at _ _ _ _ _ (ha x hx),
      by simp [hc], by simp [ht]⟩, he⟩
  | setCell c v => exact .ret _ _ ⟨rfl, ⟨ha, by simp [hc], ht⟩, he⟩
  | event e vs => exact .ret _ _ ⟨rfl, ⟨ha, hc, ht⟩, by simp [he]⟩
  | matchPat p v ι =>
    exact .ret _ _ ⟨Pat.matchIn_congr (e := s₁.1.env ι) (e' := s₂.1.env ι) rfl
      (by simp [Mem.env, hc]) p v fun x hx => Mem.env_congr ι (ha x (hP x hx)), ⟨ha, hc, ht⟩, he⟩
  | find q ι =>
    change OracleAdv.Rel _ (.rand (q.dist ρ s₁.1 ι) _) (.rand (q.dist ρ s₂.1 ι) _)
    rw [FindQ.dist_congr ⟨ha, hc, ht⟩ ρ q ι hP]
    exact .rand _ _ _ fun o => .ret _ _ ⟨rfl, ⟨ha, hc, ht⟩, he⟩
  | insert t vs => exact .ret _ _ ⟨rfl, ⟨ha, hc, by simp [ht]⟩, he⟩
  | get t ps c ι =>
    change OracleAdv.Rel _ (.rand (getDist s₁.1 ι t ps c) _) (.rand (getDist s₂.1 ι t ps c) _)
    rw [getDist_congr ⟨ha, hc, ht⟩ ι t ps c hP]
    exact .rand _ _ _ fun o => .ret _ _ ⟨rfl, ⟨ha, hc, ht⟩, he⟩
  | call q vs => exact .query _ _ _ fun a => .ret _ _ ⟨rfl, ⟨ha, hc, ht⟩, he⟩

/-- The variables read by the condition of a branch of a `find` occur in its branches. -/
theorem Branches.occurs_of_mem_query : ∀ (bs : Branches S Imp) (br : FindBr S), br ∈ bs.query →
    ∀ x, (br.2.1.any (fun d => d.1 == x || Exp.occursList x d.2) || br.2.2.occurs x) = true →
    Branches.occurs x bs = true
  | .nil, _, h, _, _ => by simp [Branches.query] at h
  | .cons us defd c k rest, br, h, x, hx => by
    simp only [Branches.query, List.mem_cons] at h
    simp only [Branches.occurs, Bool.or_eq_true]
    rcases h with rfl | h
    · simp only [Bool.or_eq_true] at hx
      tauto
    · exact Or.inr (Branches.occurs_of_mem_query rest br h x hx)

mutual

/-- Every effect of a lowered body reads only variables occurring in the body. -/
theorem Body.lower_allOps (X : Var → Prop) (ι : IdxEnv) : ∀ (b : Body S Imp),
    (∀ x, b.occurs x = true → X x) → Prog.AllOps (CvOp.ReadsIn X) (b.lower ρ ι)
  | .ret ms n, hX => ⟨fun x hx => hX x (by simp [Body.occurs, hx]), fun _ => trivial⟩
  | .yield, _ => trivial
  | .abort _, _ => ⟨trivial, fun _ => trivial⟩
  | .sample x t k, hX => ⟨trivial, fun _ => ⟨trivial, fun _ =>
      Body.lower_allOps X ι k fun y hy => hX y (by simp [Body.occurs, hy])⟩⟩
  | .assign x m k, hX => ⟨fun y hy => hX y (by simp_all [Exp.occursList, Body.occurs]),
      fun _ => ⟨trivial, fun _ => Body.lower_allOps X ι k fun y hy => hX y (by
        simp [Body.occurs, hy])⟩⟩
  | .letPat p m k₁ k₂, hX => ⟨fun y hy => hX y (by simp_all [Exp.occursList, Body.occurs]),
      fun _ => ⟨fun y hy => hX y (by simp [Body.occurs, hy]), fun r => by
        rcases r with _ | bs
        · exact Body.lower_allOps X ι k₂ fun y hy => hX y (by simp [Body.occurs, hy])
        · exact ⟨trivial, fun _ =>
            Body.lower_allOps X ι k₁ fun y hy => hX y (by simp [Body.occurs, hy])⟩⟩⟩
  | .setCell c m k, hX => ⟨fun y hy => hX y (by simp_all [Exp.occursList, Body.occurs]),
      fun _ => ⟨trivial, fun _ => Body.lower_allOps X ι k fun y hy => hX y (by
        simp [Body.occurs, hy])⟩⟩
  | .ite c k₁ k₂, hX => ⟨fun y hy => hX y (by simp_all [Exp.occursList, Body.occurs]),
      fun vs => by
        dsimp only
        split
        · exact Body.lower_allOps X ι k₁ fun y hy => hX y (by simp [Body.occurs, hy])
        · exact Body.lower_allOps X ι k₂ fun y hy => hX y (by simp [Body.occurs, hy])⟩
  | .find bs k, hX => ⟨fun br hbr y hy => hX y (by
        simp [Body.occurs, Branches.occurs_of_mem_query bs br hbr y hy]), fun r => by
      rcases r with _ | jv
      · exact Body.lower_allOps X ι k fun y hy => hX y (by simp [Body.occurs, hy])
      · exact ⟨trivial, fun _ => Branches.lowerAt_allOps X ι bs
          (fun y hy => hX y (by simp [Body.occurs, hy])) jv.1⟩⟩
  | .event e ms k, hX => ⟨fun y hy => hX y (by simp [Body.occurs, hy]),
      fun _ => ⟨trivial, fun _ => Body.lower_allOps X ι k fun y hy => hX y (by
        simp [Body.occurs, hy])⟩⟩
  | .insert t ms k, hX => ⟨fun y hy => hX y (by simp [Body.occurs, hy]),
      fun _ => ⟨trivial, fun _ => Body.lower_allOps X ι k fun y hy => hX y (by
        simp [Body.occurs, hy])⟩⟩
  | .get t ps c k₁ k₂, hX => ⟨fun y hy => hX y (by
        simp only [Body.occurs, Bool.or_eq_true] at hy ⊢
        tauto), fun r => by
      rcases r with _ | bs
      · exact Body.lower_allOps X ι k₂ fun y hy => hX y (by simp [Body.occurs, hy])
      · exact ⟨trivial, fun _ =>
          Body.lower_allOps X ι k₁ fun y hy => hX y (by simp [Body.occurs, hy])⟩⟩
  | .call xs q ms k, hX => ⟨fun y hy => hX y (by simp [Body.occurs, hy]),
      fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => Body.lower_allOps X ι k fun y hy => hX y (by
        simp [Body.occurs, hy])⟩⟩⟩
  | .hybrid i n b₁ b₀, hX => by
    simp only [Body.lower]
    split
    · exact Body.lower_allOps X ι b₁ fun y hy => hX y (by simp [Body.occurs, hy])
    · exact Body.lower_allOps X ι b₀ fun y hy => hX y (by simp [Body.occurs, hy])

/-- Every effect of a lowered branch of a `find` reads only variables occurring in the
branches. -/
theorem Branches.lowerAt_allOps (X : Var → Prop) (ι : IdxEnv) : ∀ (bs : Branches S Imp),
    (∀ x, Branches.occurs x bs = true → X x) → ∀ j,
    Prog.AllOps (CvOp.ReadsIn X) (Branches.lowerAt ρ ι bs j)
  | .nil, _, _ => trivial
  | .cons _ _ _ k _, hX, 0 =>
    Body.lower_allOps X ι k fun y hy => hX y (by simp [Branches.occurs, hy])
  | .cons _ _ _ _ rest, hX, j + 1 =>
    Branches.lowerAt_allOps X ι rest (fun y hy => hX y (by simp [Branches.occurs, hy])) j

end

/-- **Read sets.** Runs of a body from states that agree on the arrays of the variables
occurring in it (a set `X` containing them), on the cells and tables, and on the events, are
related step by step: they draw and query alike, and reach equal outcomes and states agreeing in
the same way. -/
theorem Body.run_congr (b : Body S Imp) (ι : IdxEnv) (X : Var → Prop)
    (hX : ∀ x, b.occurs x = true → X x) (s₁ s₂ : HSt S)
    (hs : Mem.AgreeOn X s₁.1 s₂.1 ∧ s₁.2 = s₂.2) :
    OracleAdv.Rel (fun x y => x.1 = y.1 ∧ (Mem.AgreeOn X x.2.1 y.2.1 ∧ x.2.2 = y.2.2))
      (Prog.run (memH ρ) (b.lower ρ ι) s₁) (Prog.run (memH ρ) (b.lower ρ ι) s₂) :=
  Prog.run_rel (memH ρ) (fun s₁ s₂ => Mem.AgreeOn X s₁.1 s₂.1 ∧ s₁.2 = s₂.2)
    (CvOp.ReadsIn X) (fun op s₁ s₂ hP hs => memH_rel ρ X op s₁ s₂ hP hs) _
    (Body.lower_allOps ρ X ι b hX) s₁ s₂ hs


/-! ## Agreement of memories under writes -/

/-- Writes of the same bindings keep the agreement of an array cell, and make the cells of the
variables written agree at the indices of the write. -/
theorem Mem.write_arr_eq_of (mL mR : Mem S) (ĩ : List ℕ) (bs : List (Var × Val S)) (v : Var)
    (w : List ℕ) (h : mL.arr v w = mR.arr v w ∨ (w = ĩ ∧ v ∈ bs.map Prod.fst)) :
    (mL.write ĩ bs).arr v w = (mR.write ĩ bs).arr v w := by
  induction bs generalizing mL mR with
  | nil =>
    rcases h with h | ⟨-, h⟩
    · exact h
    · simp at h
  | cons b bs ih =>
    apply ih
    by_cases hv : v = b.1
    · subst hv
      by_cases hw : w = ĩ
      · subst hw
        left
        simp [Function.update]
      · left
        rcases h with h | ⟨h, _⟩
        · simp [Function.update, hw, h]
        · exact absurd h hw
    · simp only [List.map_cons, List.mem_cons, hv, false_or] at h
      rcases h with h | h
      · left
        simp [Function.update, hv, h]
      · right
        exact h

/-- Agreement on a set of variables restricts to a smaller set. -/
theorem Mem.AgreeOn.mono {P Q : Var → Prop} {mL mR : Mem S} (h : Mem.AgreeOn P mL mR)
    (hPQ : ∀ y, Q y → P y) : Mem.AgreeOn Q mL mR :=
  ⟨fun y hy => h.1 y (hPQ y hy), h.2.1, h.2.2⟩

/-- Writes of the same bindings keep an agreement. -/
theorem Mem.AgreeOn.write {P : Var → Prop} {mL mR : Mem S} (h : Mem.AgreeOn P mL mR)
    (ĩ : List ℕ) (bs : List (Var × Val S)) : Mem.AgreeOn P (mL.write ĩ bs) (mR.write ĩ bs) :=
  ⟨fun y hy => Mem.write_arr_congr_at _ _ _ _ _ (h.1 y hy), by simp [h.2.1], by simp [h.2.2]⟩

/-- Terms whose variables are in `P` have the same values at memories agreeing on `P`. -/
theorem Mem.AgreeOn.evalList {P : Var → Prop} {mL mR : Mem S} (h : Mem.AgreeOn P mL mR)
    (ι : IdxEnv) (ms : List (Exp S)) (hP : ∀ x, Exp.occursList x ms = true → P x) :
    Exp.evalList (mR.env ι) ms = Exp.evalList (mL.env ι) ms :=
  (Exp.evalList_congr (e := mL.env ι) (e' := mR.env ι) rfl (by simp [Mem.env, h.2.1]) ms
    fun x hx => Mem.env_congr ι (h.1 x (hP x hx))).symm

end CatCrypt.GameLang
