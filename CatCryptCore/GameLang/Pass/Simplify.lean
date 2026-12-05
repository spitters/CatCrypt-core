/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.MapBody
public import CatCryptCore.GameLang.Pass.ReadsCell

/-!
# The pass `simplify` of the game language

CryptoVerif's transformation `simplify` as a pass of the game language: the terms of the bodies are
rewritten by oriented rules of the signature, under the facts known on the path to them, and a test
`if` whose condition the facts decide is replaced by the branch it takes. The terms of the guards
are rewritten under no fact.

A rule `lhs → rhs` with premises carries its soundness, a parameter `Sd` of the structure of
rules: by default the soundness at every environment (`Rule.Valid`: at every environment where the
premises have their truth values, the two sides have equal values), and for typed rules the
soundness at well-typed environments (`GameLang/SeqTyped.lean`). The rewriting does not depend
on the soundness, and what rewriting keeps is proved once (`Exp.rw_inv`): an invariant of terms
and a relation between a term and its rewrite that the rewrites at the root keep; the value at
every environment (`Exp.eval_rw`) is its instance at the equality of values. A premise is a Boolean term with the truth value it must have, so
a rule may require a term to be false. The metavariables of a rule
are its array reads `x[]` at the empty index list; an instance of the rule substitutes terms for
them (`Exp.inst`). The lhs is matched against a term, each premise against the facts of the path
of its truth value, and the instance is checked syntactically, so the matcher needs no proof.

The facts of a path are Boolean terms with their known truth value: the conditions of the
dominating tests (true in the then-branch, false in the else-branch), the condition and the
definedness requirements of a `find` branch, and the condition of a `get`. A fact is dropped at a
write of a variable it mentions or of a cell it reads, so the facts hold at every point of a run
(`PathFacts.Holds`).

The soundness proof is an instance of `Pkg.realizes_mapBody` with the identity state map: the
run of a body and of its simplification agree from every state where the facts hold. Rewriting
the guards keeps whether they hold, hence the denotation.

## Main results

* `Rule.Valid`, `Rule`, `RuleSet` — oriented rewrite rules with premises and their soundness, a
  parameter (by default `Rule.Valid`, at every environment), and constants of known truth value.
* `Exp.inst`, `Exp.eval_inst` — instances of rule terms and their values.
* `PathFacts`, `PathFacts.Holds`, `PathFacts.kill`, `PathFacts.killCell` — facts of a path.
* `Exp.rw`, `Exp.rw_inv`, `Exp.eval_rw` — rewriting of a term, the invariants and relations it
  keeps, and its value.
* `Body.simp`, `Body.sim_simp` — simplification of a body and its simulation.
* `Pkg.mapGuard`, `Pkg.den_mapGuard` — packages with their guards mapped, and their denotation.
* `simplify`, `simplify_sound`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Instances of rule terms -/

/-- The substitution of an instance: a metavariable `x[]` bound by `θ` becomes its term; every
other array read is kept. -/
def instσ (θ : List (Var × Exp S)) (x : Var) : List (Exp S) → Exp S
  | [] => (θ.lookup x).getD (.var x [])
  | ix => .var x ix

/-- The instance of a rule term at the binding `θ` of its metavariables. -/
def Exp.inst (θ : List (Var × Exp S)) (t : Exp S) : Exp S := t.subst (instσ θ) Exp.idx

/-- The environment of an instance: the metavariables bound by `θ` read the values of their
terms at `e`. -/
def ExpEnv.inst (e : ExpEnv S) (θ : List (Var × Exp S)) : ExpEnv S :=
  { e with read := fun x vs => match vs with
      | [] => ((θ.lookup x).map (Exp.eval e)).getD (e.read x [])
      | vs => e.read x vs }

/-- The value of an instance of a rule term is the value of the term at the environment of the
instance. -/
theorem Exp.eval_inst (θ : List (Var × Exp S)) (e : ExpEnv S) (t : Exp S) :
    (t.inst θ).eval e = t.eval (e.inst θ) := by
  refine Exp.eval_subst (σ := instσ θ) (τ := Exp.idx) (e := e) (e' := e.inst θ) ?_
    (fun _ => rfl) rfl rfl t
  intro x ms
  cases ms with
  | nil =>
    cases h : θ.lookup x <;> simp [instσ, ExpEnv.inst, h, Exp.eval, Exp.evalList]
  | cons m ms => simp [instσ, ExpEnv.inst, Exp.eval, Exp.evalList]

/-! ## Matching -/

mutual

/-- Matching of a rule term against a term, extending the binding `θ` of the metavariables. -/
def Exp.matchP : Exp S → Exp S → List (Var × Exp S) → Option (List (Var × Exp S))
  | .var x [], t, θ => match θ.lookup x with
    | some u => if u = t then some θ else none
    | none => some ((x, t) :: θ)
  | .var x ix, .var y iy, θ => if x = y then Exp.matchPList ix iy θ else none
  | .idx i, .idx j, θ => if i = j then some θ else none
  | .cell c, .cell d, θ => if c = d then some θ else none
  | .isDef x ix, .isDef y iy, θ => if x = y then Exp.matchPList ix iy θ else none
  | .app f as, .app g bs, θ => if f = g then Exp.matchPList as bs θ else none
  | _, _, _ => none

/-- Matching of lists of rule terms against lists of terms. -/
def Exp.matchPList : List (Exp S) → List (Exp S) → List (Var × Exp S) →
    Option (List (Var × Exp S))
  | [], [], θ => some θ
  | p :: ps, t :: ts, θ => (Exp.matchP p t θ).bind (Exp.matchPList ps ts)
  | _, _, _ => none

end

/-! ## Rules and facts -/

/-- Facts of a path: Boolean terms with their truth value. -/
abbrev PathFacts (S : CvSig) := List (Exp S × Bool)

/-- The facts hold at an environment. -/
def PathFacts.Holds (e : ExpEnv S) (F : PathFacts S) : Prop :=
  ∀ cb ∈ F, decide (cb.1.eval e = S.boolVal true) = cb.2

variable {Sd : Exp S → Exp S → PathFacts S → Prop}

/-- Matching of premises against facts of the same truth value, each premise against the first
fact it matches. -/
def Exp.matchPrem (facts : PathFacts S) :
    PathFacts S → List (Var × Exp S) → Option (List (Var × Exp S))
  | [], θ => some θ
  | (p, b) :: ps, θ =>
    (facts.findSome? fun cb => if cb.2 = b then Exp.matchP p cb.1 θ else none).bind
      (Exp.matchPrem facts ps)

/-- **The soundness of a rule at every environment**: at every environment where the premises
have their truth values, the two sides have equal values. -/
def Rule.Valid (lhs rhs : Exp S) (prem : PathFacts S) : Prop :=
  ∀ e : ExpEnv S, prem.Holds e → lhs.eval e = rhs.eval e

/-- **An oriented rewrite rule with premises**, sound in the sense `Sd`, by default at every
environment (`Rule.Valid`); a typed rule is the instance at the soundness at well-typed
environments. Its metavariables are its reads `x[]`. -/
structure Rule (S : CvSig) (Sd : Exp S → Exp S → PathFacts S → Prop := Rule.Valid) where
  /-- The left side. -/
  lhs : Exp S
  /-- The right side. -/
  rhs : Exp S
  /-- The premises, Boolean terms with the truth value each must have. -/
  prem : PathFacts S
  /-- Soundness of the rule at the interpretation of the signature, in the sense `Sd`. -/
  sound : Sd lhs rhs prem

/-- A rule set: rewrite rules sound in the sense `Sd`, and Boolean terms with their truth value at
every environment. -/
structure RuleSet (S : CvSig) (Sd : Exp S → Exp S → PathFacts S → Prop := Rule.Valid) where
  /-- The rewrite rules, tried in order. -/
  rules : List (Rule S Sd)
  /-- Boolean terms of known truth value. -/
  known : List (Exp S × Bool)
  /-- The truth values of the known terms. -/
  known_sound : ∀ kb ∈ known, ∀ e : ExpEnv S, decide (kb.1.eval e = S.boolVal true) = kb.2

/-- The facts that mention no variable of `X`. -/
def PathFacts.kill (X : List Var) (F : PathFacts S) : PathFacts S :=
  F.filter fun cb => X.all fun x => !cb.1.occurs x

/-- The facts that do not read the cell `c`. -/
def PathFacts.killCell (c : CellId) (F : PathFacts S) : PathFacts S :=
  F.filter fun cb => !cb.1.readsCell c

/-- Whether the facts or the known terms of a rule set give `c` the truth value `b`. -/
def RuleSet.knows (R : RuleSet S Sd) (F : PathFacts S) (c : Exp S) (b : Bool) : Bool :=
  decide ((c, b) ∈ F ∨ (c, b) ∈ R.known)

/-- The rewrite of a term at the root by a rule: the instance of the rhs, when the lhs matches,
the premises match facts of their truth value, and the instance of the lhs is the term. -/
def Rule.apply? (r : Rule S Sd) (R : RuleSet S Sd) (F : PathFacts S) (t : Exp S) : Option (Exp S) :=
  match (Exp.matchP r.lhs t []).bind (Exp.matchPrem (F ++ R.known) r.prem) with
  | some θ =>
    if r.lhs.inst θ = t ∧ (r.prem.all fun pb => R.knows F (pb.1.inst θ) pb.2) = true then
      some (r.rhs.inst θ)
    else none
  | none => none

/-- The rewrite of a term at the root by the first rule that applies. -/
def RuleSet.step (R : RuleSet S Sd) (F : PathFacts S) (t : Exp S) : Option (Exp S) :=
  R.rules.findSome? fun r => r.apply? R F t

/-- The term with each argument mapped by `g`. -/
def Exp.mapArgs (g : Exp S → Exp S) : Exp S → Exp S
  | .var x ix => .var x (ix.map g)
  | .isDef x ix => .isDef x (ix.map g)
  | .app f as => .app f (as.map g)
  | t => t

/-- Rewriting of a term to depth `n`: the arguments, then the root, repeatedly. -/
def Exp.rw (R : RuleSet S Sd) (F : PathFacts S) : ℕ → Exp S → Exp S
  | 0, t => t
  | n + 1, t =>
    match R.step F (t.mapArgs (Exp.rw R F n)) with
    | some t₂ => Exp.rw R F n t₂
    | none => t.mapArgs (Exp.rw R F n)

/-- **Rewriting keeps an invariant and a relation**, proved once for every soundness of rules: if
the rewrites at the root keep the invariant `V` of terms and relate a term to its rewrite by `Q`,
and mapping the arguments of a term of `V` by a map keeping `V` and relating each argument to its
image keeps `V` and relates the term to its image, then rewriting keeps `V` and relates a term to
its rewrite, for a reflexive and transitive `Q`. At the equality of values at an environment it is
the value of a rewritten term (`Exp.eval_rw`); at the inclusion of types, its type. -/
theorem Exp.rw_inv {R : RuleSet S Sd} {F : PathFacts S} (V : Exp S → Prop)
    (Q : Exp S → Exp S → Prop) (hrefl : ∀ t, Q t t) (htrans : ∀ {a b c}, Q a b → Q b c → Q a c)
    (hstep : ∀ {t t' : Exp S}, V t → R.step F t = some t' → V t' ∧ Q t t')
    (hargs : ∀ (g : Exp S → Exp S) {t : Exp S}, V t →
      (∀ {u : Exp S}, V u → V (g u) ∧ Q u (g u)) → V (t.mapArgs g) ∧ Q t (t.mapArgs g)) :
    ∀ (n : ℕ) {t : Exp S}, V t → V (Exp.rw R F n t) ∧ Q t (Exp.rw R F n t)
  | 0, t, h => ⟨h, hrefl t⟩
  | n + 1, t, h => by
    have ih : ∀ {u : Exp S}, V u → V (Exp.rw R F n u) ∧ Q u (Exp.rw R F n u) :=
      fun hu => Exp.rw_inv V Q hrefl htrans hstep hargs n hu
    obtain ⟨h₁, h₂⟩ := hargs (Exp.rw R F n) h ih
    rw [Exp.rw]
    split
    · rename_i t₂ hs
      obtain ⟨h₃, h₄⟩ := hstep h₁ hs
      obtain ⟨h₅, h₆⟩ := ih h₃
      exact ⟨h₅, htrans h₂ (htrans h₄ h₆)⟩
    · exact ⟨h₁, h₂⟩

section Facts

variable {e : ExpEnv S} {F : PathFacts S}

section Known

variable {R : RuleSet S Sd}

/-- A truth value the facts or the known terms give is the truth value of the term. -/
theorem RuleSet.knows_sound (hF : F.Holds e) {c : Exp S} {b : Bool}
    (h : R.knows F c b = true) : decide (c.eval e = S.boolVal true) = b := by
  simp only [RuleSet.knows, decide_eq_true_eq] at h
  rcases h with h | h
  · exact hF _ h
  · exact R.known_sound _ h e

/-- A term the facts or the known terms make true is true. -/
theorem RuleSet.eval_of_knows_true (hF : F.Holds e) {c : Exp S}
    (h : R.knows F c true = true) : c.eval e = S.boolVal true := by
  simpa using R.knows_sound hF h

/-- A term the facts or the known terms make false is not true. -/
theorem RuleSet.eval_of_knows_false (hF : F.Holds e) {c : Exp S}
    (h : R.knows F c false = true) : c.eval e ≠ S.boolVal true := by
  simpa using R.knows_sound hF h

end Known

variable {R : RuleSet S}

/-- A rewrite at the root keeps the value of the term. -/
theorem Rule.eval_apply? (hF : F.Holds e) (r : Rule S) {t t' : Exp S}
    (h : r.apply? R F t = some t') : t.eval e = t'.eval e := by
  unfold Rule.apply? at h
  split at h
  · rename_i θ _
    split_ifs at h with hc
    cases h
    rw [← hc.1, Exp.eval_inst, Exp.eval_inst]
    refine r.sound _ fun pb hpb => ?_
    rw [← Exp.eval_inst]
    exact R.knows_sound hF (List.all_eq_true.1 hc.2 pb hpb)
  · cases h

/-- A rewrite at the root by a rule set keeps the value of the term. -/
theorem RuleSet.eval_step (hF : F.Holds e) {t t' : Exp S} (h : R.step F t = some t') :
    t.eval e = t'.eval e := by
  obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some h
  exact r.eval_apply? hF hr

/-- Mapping the arguments by a function that keeps values keeps the value of the term. -/
theorem Exp.eval_mapArgs {g : Exp S → Exp S} (hg : ∀ u, (g u).eval e = u.eval e) (t : Exp S) :
    (t.mapArgs g).eval e = t.eval e := by
  cases t <;> simp [Exp.mapArgs, Exp.eval, Exp.evalList_eq_map, Function.comp_def, hg]

/-- **Rewriting keeps the value of a term** at an environment where the facts hold: the instance
of `Exp.rw_inv` at the invariant `True` and the equality of values at `e`. -/
theorem Exp.eval_rw (hF : F.Holds e) : ∀ (n : ℕ) (t : Exp S), (Exp.rw R F n t).eval e = t.eval e
  | n, _ => ((Exp.rw_inv (fun _ => True) (fun t u => u.eval e = t.eval e) (fun _ => rfl)
    (fun h₁ h₂ => h₂.trans h₁) (fun _ h => ⟨trivial, (R.eval_step hF h).symm⟩)
    (fun _ t _ hg => ⟨trivial, Exp.eval_mapArgs (fun _ => (hg trivial).2) t⟩) n trivial).2)

/-- Rewriting keeps the values of a list of terms. -/
theorem Exp.evalList_rw (hF : F.Holds e) (n : ℕ) (ms : List (Exp S)) :
    Exp.evalList e (ms.map (Exp.rw R F n)) = Exp.evalList e ms := by
  simp [Exp.evalList_eq_map, Exp.eval_rw hF]

/-- The facts that mention no written variable hold after a write. -/
theorem PathFacts.holds_kill_write {m : Mem S} {ι : IdxEnv} {F : PathFacts S}
    (hF : F.Holds (m.env ι)) (X : List Var) (ĩ : List ℕ) (bs : List (Var × Val S))
    (hX : ∀ y ∈ bs.map Prod.fst, y ∈ X) : (F.kill X).Holds ((m.write ĩ bs).env ι) := by
  intro cb hcb
  simp only [PathFacts.kill, List.mem_filter, List.all_eq_true, Bool.not_eq_true'] at hcb
  rw [Exp.eval_congr (e := (m.write ĩ bs).env ι) (e' := m.env ι) rfl
    (Mem.write_cell m ĩ bs) cb.1 fun y hy => Mem.env_congr ι (funext fun w =>
      Mem.write_arr_of_not_mem m ĩ bs y w (Or.inl fun hy' => by
        rw [hcb.2 y (hX y hy')] at hy
        cases hy))]
  exact hF cb hcb.1

/-- The facts that do not read a cell hold after a write of the cell. -/
theorem PathFacts.holds_killCell {m : Mem S} {ι : IdxEnv} {F : PathFacts S}
    (hF : F.Holds (m.env ι)) (c : CellId) (v : Val S) :
    (F.killCell c).Holds ({ m with cell := Function.update m.cell c v }.env ι) := by
  intro cb hcb
  simp only [PathFacts.killCell, List.mem_filter, Bool.not_eq_true'] at hcb
  have h : cb.1.eval ({ m with cell := Function.update m.cell c v }.env ι) =
      cb.1.eval (m.env ι) :=
    Exp.eval_of_readsCell (by rfl) (by rfl) (by rfl) (fun d hd => Function.update_of_ne hd _ _)
      cb.1 hcb.2
  rw [h]
  exact hF cb hcb.1

end Facts

/-! ## Simplification of bodies -/

/-- The facts of a `find` branch with index variables `us`, required definitions `defd` and
condition `c`: the condition, the definitions, and the facts `F` not mentioning `us`. -/
def brFacts (F : PathFacts S) (us : List (Var × ParamId)) (defd : List (Var × List (Exp S)))
    (c : Exp S) : PathFacts S :=
  (c, true) :: defd.map (fun d => (Exp.isDef d.1 d.2, true)) ++ F.kill (us.map Prod.fst)

mutual

/-- Simplification of a body under the facts `F`: its terms are rewritten to depth `n`, and a
test the facts decide is replaced by the branch it takes. -/
def Body.simp (R : RuleSet S Sd) (n : ℕ) : PathFacts S → Body S Imp → Body S Imp
  | F, .ret ms s => .ret (ms.map (Exp.rw R F n)) s
  | _, .yield => .yield
  | _, .abort e => .abort e
  | F, .sample x t k => .sample x t (Body.simp R n (F.kill [x]) k)
  | F, .assign x m k => .assign x (Exp.rw R F n m) (Body.simp R n (F.kill [x]) k)
  | F, .letPat p m k₁ k₂ =>
    .letPat p (Exp.rw R F n m) (Body.simp R n (F.kill p.vars) k₁) (Body.simp R n F k₂)
  | F, .setCell c m k => .setCell c (Exp.rw R F n m) (Body.simp R n (F.killCell c) k)
  | F, .ite c k₁ k₂ =>
    if R.knows F (Exp.rw R F n c) true then Body.simp R n F k₁
    else if R.knows F (Exp.rw R F n c) false then Body.simp R n F k₂
    else .ite (Exp.rw R F n c) (Body.simp R n ((Exp.rw R F n c, true) :: F) k₁)
      (Body.simp R n ((Exp.rw R F n c, false) :: F) k₂)
  | F, .find bs k => .find (Branches.simp R n F bs) (Body.simp R n F k)
  | F, .event e ms k => .event e (ms.map (Exp.rw R F n)) (Body.simp R n F k)
  | F, .insert t ms k => .insert t (ms.map (Exp.rw R F n)) (Body.simp R n F k)
  | F, .get t ps c k₁ k₂ =>
    .get t ps c (Body.simp R n ((c, true) :: F.kill (Pat.varsList ps)) k₁) (Body.simp R n F k₂)
  | F, .call xs q ms k => .call xs q (ms.map (Exp.rw R F n)) (Body.simp R n (F.kill xs) k)
  | F, .hybrid i p b₁ b₀ => .hybrid i p (Body.simp R n F b₁) (Body.simp R n F b₀)

/-- Simplification of the bodies of the branches of a `find`, each under its branch facts. -/
def Branches.simp (R : RuleSet S Sd) (n : ℕ) : PathFacts S → Branches S Imp → Branches S Imp
  | _, .nil => .nil
  | F, .cons us defd c k rest =>
    .cons us defd c (Body.simp R n (brFacts F us defd c) k) (Branches.simp R n F rest)

end

/-- `Branches.simp` keeps the branch conditions. -/
theorem Branches.query_simp (R : RuleSet S Sd) (n : ℕ) (F : PathFacts S) :
    ∀ bs : Branches S Imp, (Branches.simp R n F bs).query = bs.query
  | .nil => rfl
  | .cons us defd c k rest => by
    rw [Branches.simp, Branches.query, Branches.query, Branches.query_simp R n F rest]

/-! ## Guards -/

/-- An oracle set with every guard of a declaration mapped by `T`; the bodies are kept. -/
def OSet.mapGuard (T : List (Exp S) → List (Exp S)) : OSet S Imp I → OSet S Imp I
  | .nil => .nil
  | .par Q₁ Q₂ => .par (Q₁.mapGuard T) (Q₂.mapGuard T)
  | .repl i n Q => .repl i n (Q.mapGuard T)
  | .decl o xs b g => .decl o xs b (T g)

/-- A package with every guard of a declaration mapped by `T`. -/
def Pkg.mapGuard (T : List (Exp S) → List (Exp S)) (P : Pkg S Imp I) : Pkg S Imp I where
  init := P.init
  cells := P.cells
  oracles := P.oracles.mapGuard T
  sites := P.sites.map fun e => (e.1, e.2.mapGuard T)

section MapGuard

variable (T : List (Exp S) → List (Exp S)) (ρ : ParamVal)

/-- Mapping the guards keeps the instances of an oracle set. -/
theorem OSet.inst?_mapGuard : ∀ (Q : OSet S Imp I) (ι : IdxEnv) (o : I.Orc) (ĩ : List ℕ),
    (Q.mapGuard T).inst? ρ ι o ĩ = Q.inst? ρ ι o ĩ
  | .nil, _, _, _ => rfl
  | .par Q₁ Q₂, ι, o, ĩ => by
    rw [OSet.mapGuard, OSet.inst?, OSet.inst?, OSet.inst?_mapGuard Q₁, OSet.inst?_mapGuard Q₂]
  | .repl i n Q, ι, o, v :: ĩ => by
    rw [OSet.mapGuard, OSet.inst?, OSet.inst?]
    split
    · exact OSet.inst?_mapGuard Q _ o ĩ
    · rfl
  | .repl _ _ _, _, _, [] => rfl
  | .decl o' xs b g, ι, o, ĩ => by
    rw [OSet.mapGuard, OSet.inst?, OSet.inst?]

/-- The guards of an oracle set with its guards mapped. -/
theorem OSet.guard?_mapGuard : ∀ (Q : OSet S Imp I) (ι : IdxEnv) (o : I.Orc) (ĩ : List ℕ),
    (Q.mapGuard T).guard? ρ ι o ĩ = (Q.guard? ρ ι o ĩ).map fun r => (r.1, T r.2)
  | .nil, _, _, _ => rfl
  | .par Q₁ Q₂, ι, o, ĩ => by
    rw [OSet.mapGuard, OSet.guard?, OSet.guard?, OSet.guard?_mapGuard Q₁,
      OSet.guard?_mapGuard Q₂]
    cases Q₁.guard? ρ ι o ĩ <;> rfl
  | .repl i n Q, ι, o, v :: ĩ => by
    rw [OSet.mapGuard, OSet.guard?, OSet.guard?]
    split
    · exact OSet.guard?_mapGuard Q _ o ĩ
    · rfl
  | .repl _ _ _, _, _, [] => rfl
  | .decl o' xs b g, ι, o, ĩ => by
    rw [OSet.mapGuard, OSet.guard?, OSet.guard?]
    split <;> rfl

/-- The oracle sets of the sites of a package with its guards mapped. -/
theorem Pkg.oset?_mapGuard (P : Pkg S Imp I) (st : Option Site) :
    (P.mapGuard T).oset? st = (P.oset? st).map (OSet.mapGuard T) := by
  cases st with
  | none => rfl
  | some n =>
    simp only [Pkg.oset?, Pkg.mapGuard, List.find?_map, Option.map_map]
    rfl

/-- The sites of a package with its guards mapped. -/
theorem Pkg.siteList_mapGuard (P : Pkg S Imp I) : (P.mapGuard T).siteList = P.siteList := by
  simp [Pkg.siteList, Pkg.mapGuard, List.map_map, Function.comp_def]

/-- Mapping the guards keeps the instances of a package. -/
theorem Pkg.inst?_mapGuard (P : Pkg S Imp I) (av : AvailMap) (o : I.Orc) (ĩ : List ℕ) :
    (P.mapGuard T).inst? ρ av o ĩ = P.inst? ρ av o ĩ := by
  unfold Pkg.inst?
  rw [Pkg.siteList_mapGuard]
  congr 1
  funext sp
  rw [Pkg.oset?_mapGuard]
  cases av sp.1 sp.2 with
  | none => rfl
  | some ι =>
    cases P.oset? sp.1 with
    | none => rfl
    | some Q => exact OSet.inst?_mapGuard T ρ Q ι o _

/-- The guards of a package with its guards mapped. -/
theorem Pkg.guard?_mapGuard (P : Pkg S Imp I) (av : AvailMap) (o : I.Orc) (ĩ : List ℕ) :
    (P.mapGuard T).guard? ρ av o ĩ = (P.guard? ρ av o ĩ).map fun r => (r.1, T r.2) := by
  unfold Pkg.guard?
  rw [Pkg.siteList_mapGuard, ← findSome?_map_option]
  congr 1
  funext sp
  rw [Pkg.oset?_mapGuard]
  cases av sp.1 sp.2 with
  | none => rfl
  | some ι =>
    cases P.oset? sp.1 with
    | none => rfl
    | some Q => exact OSet.guard?_mapGuard T ρ Q ι o _

/-- **Mapping the guards by a map that keeps whether they hold keeps the denotation.** -/
theorem Pkg.den_mapGuard (enc : ExportEnc S I) (P : Pkg S Imp I)
    (hT : ∀ (m : Mem S) (ι : IdxEnv) (g : List (Exp S)),
      m.guardHolds ι (T g) = m.guardHolds ι g) :
    (P.mapGuard T).den ρ enc = P.den ρ enc := by
  have hg : ∀ m av o ĩ vs,
      (P.mapGuard T).guardOk ρ m av o ĩ vs = P.guardOk ρ m av o ĩ vs := by
    intro m av o ĩ vs
    have ha : (P.mapGuard T).argBinds ρ av o ĩ vs = P.argBinds ρ av o ĩ vs := by
      unfold Pkg.argBinds
      rw [Pkg.inst?_mapGuard]
    unfold Pkg.guardOk
    rw [Pkg.guard?_mapGuard, ha]
    cases P.guard? ρ av o ĩ with
    | none => rfl
    | some r => exact hT _ _ _
  unfold Pkg.den
  simp only [Pkg.inst?_mapGuard, hg]
  rfl

end MapGuard

/-- The rewriting of the terms of a guard, under no fact. -/
def simpGuard (R : RuleSet S Sd) (n : ℕ) (g : List (Exp S)) : List (Exp S) :=
  g.map (Exp.rw R [] n)

/-- Rewriting the terms of a guard keeps whether it holds. -/
theorem guardHolds_simpGuard (R : RuleSet S) (n : ℕ) (m : Mem S) (ι : IdxEnv)
    (g : List (Exp S)) : m.guardHolds ι (simpGuard R n g) = m.guardHolds ι g := by
  have h0 : PathFacts.Holds (m.env ι) ([] : PathFacts S) := fun _ h => by cases h
  simp [Mem.guardHolds, simpGuard, Function.comp_def, Exp.eval_rw h0]

/-- The hints of `simplify`: the depth of rewriting. -/
structure SimpHints where
  /-- The depth of rewriting of each term. -/
  fuel : ℕ := 8

/-- The package with its bodies simplified and the terms of its guards rewritten. -/
def Pkg.simplified (R : RuleSet S Sd) (h : SimpHints) (P : Pkg S Imp I) : Pkg S Imp I :=
  (P.mapBody (Body.simp R h.fuel [])).mapGuard (simpGuard R h.fuel)

/-- **CryptoVerif's `simplify`.** The terms of every body are rewritten by the rules under the
facts of their path, tests the facts decide are pruned, and the terms of the guards are
rewritten; `none` when nothing changes. -/
def simplify (R : RuleSet S Sd) (h : SimpHints) (P : Pkg S Imp I) : Option (Pkg S Imp I) :=
  if P.simplified R h = P then none else some (P.simplified R h)

/-! ## Soundness -/

section SimplifySound

variable (ρ : ParamVal) (R : RuleSet S) (n : ℕ)

/-- The variables bound by a `find` are its index variables. -/
theorem findBind_vars (us : List (Var × ParamId)) (vs : List ℕ) :
    ∀ y ∈ (findBind (S := S) us vs).map Prod.fst, y ∈ us.map Prod.fst := by
  intro y hy
  simp only [findBind, List.map_map, List.mem_map, Function.comp_apply] at hy ⊢
  obtain ⟨uv, huv, rfl⟩ := hy
  exact ⟨uv.1, (List.of_mem_zip huv).1, rfl⟩

/-- The facts of the branch a `find` chooses hold after the write of its index variables. -/
theorem holds_brFacts {m : Mem S} {ι : IdxEnv} {F : PathFacts S} (hF : F.Holds (m.env ι))
    (br : FindBr S) (vs : List ℕ) (hh : br.holds m ι vs = true) :
    (brFacts F br.1 br.2.1 br.2.2).Holds ((m.write ι.vals (findBind br.1 vs)).env ι) := by
  simp only [FindBr.holds, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hh
  intro cb hcb
  simp only [brFacts, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hcb
  rcases hcb with rfl | ⟨d, hd, rfl⟩ | hcb
  · simpa using hh.2
  · simp [Exp.eval, hh.1 d hd, CvSig.boolVal]
  · exact PathFacts.holds_kill_write hF _ _ _ (findBind_vars _ _) cb hcb

mutual

/-- **Simulation of `simplify` in a body**, from equal states where the facts hold. -/
theorem Body.sim_simp (ι : IdxEnv) :
    ∀ (b : Body S (ImpSig.empty S)) (F : PathFacts S) (s : HSt S), F.Holds (s.1.env ι) →
      Sim ρ id id (b.lower ρ ι) ((b.simp R n F).lower ρ ι) s s
  | .ret ms _, F, s, hF => sim_read (Exp.evalList_rw hF n ms) (sim_pure _ rfl rfl)
  | .yield, _, _, _ => sim_pure _ rfl rfl
  | .abort _, _, _, _ => sim_event (sim_pure _ rfl rfl)
  | .sample x t k, F, s, hF => sim_sample fun v _ => sim_write
      (Body.sim_simp ι k _ _ (PathFacts.holds_kill_write hF _ _ _ (by simp)))
  | .assign x m k, F, s, hF => sim_read (Exp.evalList_rw hF n [m]) (sim_write
      (Body.sim_simp ι k _ _ (PathFacts.holds_kill_write hF _ _ _ (by simp))))
  | .letPat p m k₁ k₂, F, s, hF => by
    refine sim_read (Exp.evalList_rw hF n [m]) (sim_matchPat rfl ?_)
    split
    · rename_i bs hbs
      exact sim_write (Body.sim_simp ι k₁ _ _ (PathFacts.holds_kill_write hF _ _ _
        (by rw [Pat.matchIn_vars _ p _ bs hbs]; exact fun _ h => h)))
    · exact Body.sim_simp ι k₂ F s hF
  | .setCell c m k, F, s, hF => sim_read (Exp.evalList_rw hF n [m])
      (sim_setCell (Body.sim_simp ι k _ _ (PathFacts.holds_killCell hF c _)))
  | .ite c k₁ k₂, F, s, hF => by
    have hc : (Exp.rw R F n c).eval (s.1.env ι) = c.eval (s.1.env ι) := Exp.eval_rw hF n c
    rw [Body.simp]
    split_ifs with h₁ h₂
    · refine sim_readL ?_
      change Sim ρ id id (if c.eval (s.1.env ι) = S.boolVal true then _ else _) _ _ _
      rw [ite_eq_left_of_eq_true _ _ (eq_true (hc ▸ R.eval_of_knows_true hF h₁))]
      exact Body.sim_simp ι k₁ F s hF
    · refine sim_readL ?_
      change Sim ρ id id (if c.eval (s.1.env ι) = S.boolVal true then _ else _) _ _ _
      rw [ite_eq_right_of_eq_false _ _ (eq_false (hc ▸ R.eval_of_knows_false hF h₂))]
      exact Body.sim_simp ι k₂ F s hF
    · refine sim_read (Exp.evalList_rw hF n [c]) ?_
      change Sim ρ id id (if c.eval (s.1.env ι) = S.boolVal true then _ else _)
        (if c.eval (s.1.env ι) = S.boolVal true then _ else _) _ _
      split_ifs with h
      · refine Body.sim_simp ι k₁ _ s fun cb hcb => ?_
        rcases List.mem_cons.1 hcb with rfl | hcb
        · simpa [hc] using h
        · exact hF cb hcb
      · refine Body.sim_simp ι k₂ _ s fun cb hcb => ?_
        rcases List.mem_cons.1 hcb with rfl | hcb
        · simpa [hc] using h
        · exact hF cb hcb
  | .find bs k, F, s, hF => by
    refine sim_find (by rw [Branches.query_simp]) fun r hr => ?_
    cases r with
    | none => exact Body.sim_simp ι k F s hF
    | some jv =>
      obtain ⟨br, hbr, hh⟩ := FindQ.holds_of_mem_support ρ _ _ _ _ hr
      have hv : bs.vars jv.1 = br.1 := by
        unfold Branches.vars
        rw [hbr]
        rfl
      have hv' : (Branches.simp R n F bs).vars jv.1 = br.1 := by
        unfold Branches.vars
        rw [Branches.query_simp, hbr]
        rfl
      dsimp only
      rw [hv, hv']
      refine sim_write (Branches.sim_simp ι bs F jv.1 _ fun br' hbr' => ?_)
      rw [hbr, Option.some.injEq] at hbr'
      subst hbr'
      exact holds_brFacts hF br jv.2 hh
  | .event _ ms k, F, s, hF =>
    sim_read (Exp.evalList_rw hF n ms) (sim_event (Body.sim_simp ι k F _ hF))
  | .insert _ ms k, F, s, hF =>
    sim_read (Exp.evalList_rw hF n ms) (sim_insert (Body.sim_simp ι k F _ hF))
  | .get t ps c k₁ k₂, F, s, hF => by
    refine sim_get rfl fun r hr => ?_
    cases r with
    | none => exact Body.sim_simp ι k₂ F s hF
    | some bs =>
      obtain ⟨ent, -, hm, hc⟩ := getDist_mem_support s.1 ι t ps c bs hr
      refine sim_write (Body.sim_simp ι k₁ _ _ fun cb hcb => ?_)
      rcases List.mem_cons.1 hcb with rfl | hcb
      · simpa using hc
      · exact PathFacts.holds_kill_write hF _ _ _
          (by rw [Pat.matchList_vars _ ps ent bs hm]; exact fun _ h => h) cb hcb
  | .call _ q _ _, _, _, _ => by cases q
  | .hybrid i p b₁ b₀, F, s, hF => by
    change Sim ρ _ _ (if ι.get i < ρ p then _ else _) (if ι.get i < ρ p then _ else _) _ _
    split
    · exact Body.sim_simp ι b₁ F s hF
    · exact Body.sim_simp ι b₀ F s hF

/-- **Simulation of `simplify` in the branches of a `find`**, from equal states where the facts
of the chosen branch hold. -/
theorem Branches.sim_simp (ι : IdxEnv) :
    ∀ (bs : Branches S (ImpSig.empty S)) (F : PathFacts S) (j : ℕ) (s : HSt S),
      (∀ br, bs.query[j]? = some br → (brFacts F br.1 br.2.1 br.2.2).Holds (s.1.env ι)) →
      Sim ρ id id (Branches.lowerAt ρ ι bs j) (Branches.lowerAt ρ ι (Branches.simp R n F bs) j)
        s s
  | .nil, _, _, _, _ => sim_pure _ rfl rfl
  | .cons us defd c k _, F, 0, s, h => Body.sim_simp ι k _ s (h (us, defd, c) rfl)
  | .cons _ _ _ _ rest, F, j + 1, s, h =>
    Branches.sim_simp ι rest F j s fun br hbr => h br (by simpa [Branches.query] using hbr)

end

/-- **Soundness of `simplify`.** A game and the game `simplify R h` returns are
indistinguishable with bound `0`. -/
theorem simplify_sound (enc : ExportEnc S I) {G G' : Game S I} (h : SimpHints)
    (hs : simplify R h G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  unfold simplify at hs
  split_ifs at hs
  cases hs
  have hden : (G.simplified R h).den ρ enc = (G.mapBody (Body.simp R h.fuel [])).den ρ enc :=
    Pkg.den_mapGuard (simpGuard R h.fuel) ρ enc _ (guardHolds_simpGuard R h.fuel)
  have hgame : (G.simplified R h).game ρ enc = (G.mapBody (Body.simp R h.fuel [])).game ρ enc :=
    congrArg (fun C => C.over (noOracle Unit) ()) hden
  rw [hgame]
  refine Pkg.realizes_mapBody ρ enc G (Body.simp R h.fuel []) id (fun _ => True) trivial rfl
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => trivial) fun st o i a ι ys b _ _ => ?_
  exact sim_bind_same ρ _ (fun _ s => sim_write
    (Body.sim_simp ρ R h.fuel ι b [] _ fun _ hcb => by cases hcb)) _

end SimplifySound

end CatCrypt.GameLang
