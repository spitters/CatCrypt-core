/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Complexity.D.FreeNI
public import CatCryptCore.Complexity.D.GenericGroup
public import CatCryptCore.Relational.Rules

/-!
# Oracle-independent game steps as a free theorem of D

A term of D reaches an oracle in two ways, and the abstraction theorem of D with cost
(`Tm.abstraction_cost`) says something different about each.

**The oracle as a function variable.** The oracle is a variable of type `base d → base r` of the
context (`orTy`), as the group operations of `GenericGroup`. The base relation `oracleRel r S`
is a given relation `S` at the answer type `r` and equality at every other finite ground type.
Two oracles are related (`OracleRel`) when at every query their trees have the same effect
nodes and ticks and `S`-related answers. A term that respects `oracleRel r S`, that is, a term
that treats the answers as values of an abstract type, gives related trees at equal cost on the
two oracles (`oracle_free`). The hypothesis `OracleRel` is the exact lifting `CTree.Lift`, so
the two oracles sample, read, write and query at the same places: the statement covers a
relabelling of the answers and excludes a change of the oracle's own effects (lazy against eager
sampling, a programmed entry).

**The oracle behind query nodes.** The evaluation tree of a term (`Tm.eval`) does not mention
the oracle; the oracle enters when the tree is run (`CTree.run O`). Every term of D uses this
oracle only through calls, so the abstraction theorem relates the two trees and is silent about a
change of the oracle. The change of oracle is a property of trees: for trees related by the exact
lifting, and two oracles whose answers are coupled to equal values under a relational invariant
`Φ` of the two heaps that the state nodes of the tree keep (`OracleInv`), the runs are coupled
with related results and the invariant kept (`CTree.Lift.run_rHoare`). This is the adversary rule
of probabilistic relational Hoare logic, and the statement that two equivalent random systems
are indistinguishable to every environment. With the abstraction theorem it gives the statement
for terms (`oracle_commute`, and `oracle_hybrid` at one environment for every term).

The relation of the answers at a query node is the identity: `CTree.Lift` relates the
continuations of two query nodes at the same answer, and `Tm.RespB` asks the base relation to be
reflexive at the answer type of a query. A relation `S` other than equality between the answers
of the two oracles is available only in the first form. The two forms meet when a term over an
oracle variable is run at the variable that issues a query node (`queryOracle`) and at an
implementation of the oracle as trees of D, and `oracle_link` states that the two runs agree at
first-order types. Its proof is a logical relation (`relI`) whose lifting to trees
(`ImplLift`) relates a call of the implementation followed by a continuation to a query node
followed by a related continuation, the handler step of Plotkin and Pretnar; the fundamental
lemma (`eval_implLift`) follows the abstraction theorem `Tm.eval_lift`, related trees at a
relation contained in equality have equal runs (`ImplLift.run_eq`), and at first-order types the
relation is equality (`relI_iff_eq_of_FO`).

## Main definitions

* `orTy`, `oracleRel`, `OracleRel` — the oracle as a function variable and the relation of two
  oracles at a relation of the answers;
* `OracleInv` — a relational invariant of two heaps kept by the state nodes of D and under
  which two oracles give equal answers;
* `queryOracle` — the oracle variable that issues a query node;
* `ImplLift`, `relI`, `fldRelI`, `ifldRelI`, `EnvRelI` — the logical relation between an
  implementation of the oracle and the variable that issues query nodes.

## Main results

* `oracleRel_val` — related oracles are related values of the function type;
* `oracle_free` — a respecting term gives related trees at equal cost on related oracles;
* `CTree.Lift.run_rHoare` — related trees run against coupled oracles are coupled;
* `oracle_commute`, `oracle_commute_denote`, `oracle_hybrid` — a term run against two coupled
  oracles gives coupled runs;
* `ImplLift.run_eq` — trees related by `ImplLift` at equality have equal runs;
* `relI_iff_eq_of_FO` — at first-order types the relation `relI` is equality;
* `eval_implLift` — the fundamental lemma of `relI`;
* `oracle_link` — a term over an oracle variable has the same run at the query node and at an
  implementation of the oracle.

## References

* J. C. Reynolds, *Types, abstraction and parametric polymorphism*, IFIP Congress 1983;
* P. Wadler, *Theorems for free!*, FPCA 1989;
* U. Maurer, *Indistinguishability of random systems*, EUROCRYPT 2002, and *Abstract models of
  computation in cryptography*, IMA Cryptography and Coding 2005;
* M. Bellare, P. Rogaway, *The security of triple encryption and a framework for code-based
  game-playing proofs*, EUROCRYPT 2006;
* G. Barthe, B. Grégoire, S. Zanella Béguelin, *Formal certification of code-based cryptographic
  proofs*, POPL 2009;
* G. Plotkin, M. Pretnar, *Handlers of algebraic effects*, ESOP 2009.

Search words: oracle independence, adversary rule, lazy sampling, eager sampling, random oracle
programming, hybrid argument, free theorem, parametricity, random systems.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Complexity.D

namespace OracleFree

open CatCrypt.Core CatCrypt.Relational

/-! ## The oracle as a function variable -/

/-- The type of D of an oracle with queries in `d` and answers in `r`. -/
abbrev orTy (d r : FTy) : Ty := .arr (.base d) (.base r)

/-- The relation `S` at the answer type `r` and equality at every other finite ground type. -/
def oracleRel (r : FTy) (S : r.den → r.den → Prop) : BRel := BRel.ofBase fun f a b =>
  if h : f = r then S (cast (congrArg FTy.den h) a) (cast (congrArg FTy.den h) b) else a = b

variable {d r : FTy} {S : r.den → r.den → Prop}

/-- At the answer type, the base relation is `S`. -/
theorem oracleRel_self {a b : r.den} : oracleRel r S r a b ↔ S a b := by
  simp [oracleRel]

/-- Away from the answer type, the base relation is equality. -/
theorem oracleRel_of_ne {f : FTy} (hf : f ≠ r) {a b : f.den} : oracleRel r S f a b ↔ a = b := by
  simp [oracleRel, hf]

/-- Two oracles as values of D are related at `S`: at every query their trees have the same
effect nodes and ticks, and `S`-related answers. -/
def OracleRel (d r : FTy) (S : r.den → r.den → Prop) (O O' : Val (orTy d r)) : Prop :=
  ∀ x : d.den, CTree.Lift S (O x) (O' x)

/-- Related oracles are related values of the function type, when the query type is not the
answer type. -/
theorem oracleRel_val (hd : d ≠ r) {O O' : Val (orTy d r)} (h : OracleRel d r S O O') :
    Ty.relB (oracleRel r S) (orTy d r) O O' := by
  intro (x : d.den) (y : d.den) hxy
  obtain rfl : x = y := (oracleRel_of_ne hd).1 hxy
  exact (h x).mono fun _ _ hab => oracleRel_self.2 hab

/-- The free theorem of a term over an oracle variable: a term that respects the relation of the
answers gives related trees at equal cost on two related oracles. -/
theorem oracle_free (hd : d ≠ r) {Γ : List Ty} {τ : Ty} (t : Tm (orTy d r :: Γ) τ)
    (ht : t.RespB (oracleRel r S)) {ρ δ : Env Γ} (hρ : EnvRelB (oracleRel r S) ρ δ)
    {O O' : Val (orTy d r)} (hO : OracleRel d r S O O') :
    CTree.Lift (Ty.relB (oracleRel r S) τ) (t.eval (ρ.cons (τ := orTy d r) O))
        (t.eval (δ.cons (τ := orTy d r) O')) ∧
      (t.eval (ρ.cons (τ := orTy d r) O)).cost = (t.eval (δ.cons (τ := orTy d r) O')).cost :=
  t.abstraction_cost ht (hρ.cons (τ := orTy d r) (oracleRel_val hd hO))

/-! ## The oracle behind query nodes -/

/-- A relational invariant `Φ` of two heaps for two oracles: under `Φ` the answers of the two
oracles are coupled to equal values and `Φ` is kept, the two heaps agree at every location that
a tree of D reads, and `Φ` is kept by equal writes at these locations. -/
structure OracleInv (Φ : RPre) (O O' : CTree.Oracle) : Prop where
  /-- The answers are coupled to equal values, and the invariant is kept. -/
  query : ∀ (d r : FTy) (x : d.den),
    rHoare Φ (O d r x) (O' d r x) (fun a h₁ b h₂ => Φ h₁ h₂ ∧ a = b)
  /-- The two heaps agree at the locations of D. -/
  get : ∀ (n : ℕ) (f : FTy) (h₁ h₂ : Heap), Φ h₁ h₂ → h₁.get (f.loc n) = h₂.get (f.loc n)
  /-- Equal writes at the locations of D keep the invariant. -/
  set : ∀ (n : ℕ) (f : FTy) (v : f.den) (h₁ h₂ : Heap), Φ h₁ h₂ →
    Φ (h₁.set (f.loc n) v) (h₂.set (f.loc n) v)

/-- A judgment whose precondition carries an equation of two values holds when it holds under
the equation. -/
theorem rHoare_pre_eq {α β γ : Type} {Φ : RPre} {a b : γ} {c₁ : SPComp α} {c₂ : SPComp β}
    {Ψ : RPost α β} (h : a = b → rHoare Φ c₁ c₂ Ψ) :
    rHoare (fun h₁ h₂ => Φ h₁ h₂ ∧ a = b) c₁ c₂ Ψ :=
  fun h₁ h₂ hp => h hp.2 h₁ h₂ hp.1

/-- The adversary rule for trees of D: trees related by the exact lifting, run against two
oracles with a relational invariant, are coupled with related results, and the invariant is
kept. -/
theorem _root_.CatCrypt.Complexity.D.CTree.Lift.run_rHoare {α β : Type} {R : α → β → Prop}
    {Φ : RPre} {O O' : CTree.Oracle} (hI : OracleInv Φ O O') {t : CTree α} {m : CTree β}
    (h : CTree.Lift R t m) :
    rHoare Φ (t.run O) (m.run O') (fun a h₁ b h₂ => Φ h₁ h₂ ∧ R a b) := by
  induction h with
  | ret hab => exact rHoare_ret fun _ _ hΦ => ⟨hΦ, hab⟩
  | tick _ ih => exact ih
  | sample f _ ih =>
    exact rHoare_bind (rHoare_sample_same f.den) fun a b =>
      rHoare_pre_eq fun hab => by subst hab; exact ih a
  | get n f _ ih =>
    exact rHoare_bind (rHoare_get_sync (f.loc n) (hI.get n f)) fun a b =>
      rHoare_pre_eq fun hab => by subst hab; exact ih a
  | set n f v _ ih =>
    exact rHoare_bind (rHoare_set_sync (f.loc n) v (hI.set n f v)) fun _ _ => ih
  | query d r x _ ih =>
    exact rHoare_bind (hI.query d r x) fun a b =>
      rHoare_pre_eq fun hab => by subst hab; exact ih a
  | fail => simp [CTree.run, rHoare_fail]

/-- A term that respects a base relation, run in related environments against two oracles with a
relational invariant, gives coupled runs with related results. -/
theorem oracle_commute {R : BRel} {Φ : RPre} {O O' : CTree.Oracle} (hI : OracleInv Φ O O')
    {Γ : List Ty} {τ : Ty} (t : Tm Γ τ) (ht : t.RespB R) {ρ δ : Env Γ} (hρ : EnvRelB R ρ δ) :
    rHoare Φ ((t.eval ρ).run O) ((t.eval δ).run O')
      (fun a h₁ b h₂ => Φ h₁ h₂ ∧ Ty.relB R τ a b) :=
  (t.eval_lift ht hρ).run_rHoare hI

/-- Every term, run in one environment against two oracles with a relational invariant, gives
runs coupled to equal results: a term of D uses the oracle only through calls. -/
theorem oracle_hybrid {Φ : RPre} {O O' : CTree.Oracle} (hI : OracleInv Φ O O')
    {Γ : List Ty} {τ : Ty} (t : Tm Γ τ) (ρ : Env Γ) :
    rHoare Φ ((t.eval ρ).run O) ((t.eval ρ).run O') (fun a h₁ b h₂ => Φ h₁ h₂ ∧ a = b) :=
  ((CTree.Lift.iff_eq (fun _ _ => Iff.rfl) _ _).2 rfl).run_rHoare hI

/-- `oracle_hybrid` at the denotation in `SPComp`, for a term of first-order type in a
first-order context. -/
theorem oracle_commute_denote {Φ : RPre} {O O' : CTree.Oracle} (hI : OracleInv Φ O O')
    {Γ : List Ty} {τ : Ty} (t : Tm Γ τ) (hτ : τ.FO) (hΓ : ∀ σ ∈ Γ, σ.FO) (ρ : Env Γ) :
    rHoare Φ (t.denote O ρ) (t.denote O' ρ) (fun a h₁ b h₂ => Φ h₁ h₂ ∧ a = b) := by
  rw [← t.run_eval O hτ hΓ ρ, ← t.run_eval O' hτ hΓ ρ]
  exact oracle_hybrid hI t ρ

/-! ## The two forms of an oracle -/

/-- The oracle variable that issues a query node at each call. -/
def queryOracle (d r : FTy) : Val (orTy d r) := fun x : d.den => .query d r x .ret

/-- The lifting of `R` to trees that relates an implementation `impl` of the oracle to query
nodes: the effect nodes and the ticks agree, the leaves are related, and a call of `impl`
followed by a continuation on the left matches a query node at `d` and `r` on the right. -/
inductive ImplLift (impl : Val (orTy d r)) {α β : Type} (R : α → β → Prop) :
    CTree α → CTree β → Prop where
  | ret {a : α} {b : β} : R a b → ImplLift impl R (.ret a) (.ret b)
  | tick {t : CTree α} {m : CTree β} : ImplLift impl R t m → ImplLift impl R (.tick t) (.tick m)
  | sample (f : FTy) {k : f.den → CTree α} {k' : f.den → CTree β} :
      (∀ x, ImplLift impl R (k x) (k' x)) → ImplLift impl R (.sample f k) (.sample f k')
  | get (n : ℕ) (f : FTy) {k : f.den → CTree α} {k' : f.den → CTree β} :
      (∀ x, ImplLift impl R (k x) (k' x)) → ImplLift impl R (.get n f k) (.get n f k')
  | set (n : ℕ) (f : FTy) (v : f.den) {k : CTree α} {k' : CTree β} :
      ImplLift impl R k k' → ImplLift impl R (.set n f v k) (.set n f v k')
  | query (d' r' : FTy) (x : d'.den) {k : r'.den → CTree α} {k' : r'.den → CTree β} :
      (∀ y, ImplLift impl R (k y) (k' y)) → ImplLift impl R (.query d' r' x k) (.query d' r' x k')
  | fail : ImplLift impl R .fail .fail
  | handle (x : d.den) {k : r.den → CTree α} {k' : r.den → CTree β} :
      (∀ y, ImplLift impl R (k y) (k' y)) →
        ImplLift impl R ((impl x).bind k) (.query d r x k')

section ImplLift

variable {impl : Val (orTy d r)} {α β α' β' : Type}

/-- The lifting `ImplLift` is preserved by `bind` at related continuations. -/
theorem ImplLift.bind {R : α → β → Prop} {R' : α' → β' → Prop} {t : CTree α} {m : CTree β}
    (h : ImplLift impl R t m) {g : α → CTree α'} {g' : β → CTree β'}
    (hg : ∀ a b, R a b → ImplLift impl R' (g a) (g' b)) :
    ImplLift impl R' (t.bind g) (m.bind g') := by
  induction h with
  | ret hab => exact hg _ _ hab
  | tick _ ih => exact .tick ih
  | sample f _ ih => exact .sample f ih
  | get n f _ ih => exact .get n f ih
  | set n f v _ ih => exact .set n f v ih
  | query d' r' x _ ih => exact .query d' r' x ih
  | fail => exact .fail
  | @handle x k k' _ ih =>
    exact (congrArg (fun s => ImplLift impl R' s ((CTree.query d r x k').bind g'))
      (CTree.bind_assoc (impl x) k g)).mpr (.handle x ih)

/-- Trees related by `ImplLift` at a relation contained in equality have the same run against an
oracle `O` that `impl` implements at `d` and `r`. -/
theorem ImplLift.run_eq {R : α → α → Prop} (hR : ∀ a b, R a b → a = b) (O : CTree.Oracle)
    (himpl : ∀ x : d.den, (impl x).run O = O d r x) {t m : CTree α}
    (h : ImplLift impl R t m) : t.run O = m.run O := by
  induction h with
  | ret hab => obtain rfl := hR _ _ hab; rfl
  | tick _ ih => exact ih
  | sample f _ ih => simp only [CTree.run]; exact congrArg _ (funext ih)
  | get n f _ ih => simp only [CTree.run]; exact congrArg _ (funext ih)
  | set n f v _ ih => simp only [CTree.run]; exact congrArg _ (funext fun _ => ih)
  | query d' r' x _ ih => simp only [CTree.run]; exact congrArg _ (funext ih)
  | fail => rfl
  | @handle x k k' _ ih =>
    exact (CTree.run_bind O (impl x) k).trans (congrArg₂ SPComp.bind (himpl x) (funext ih))

/-- The same number of ticks in front of trees related by `ImplLift`. -/
theorem stepN_implLift {R : α → β → Prop} {t : CTree α} {m : CTree β}
    (h : ImplLift impl R t m) (n : ℕ) :
    ImplLift impl R (stepN CTree.tick n t) (stepN CTree.tick n m) := by
  induction n with
  | zero => exact h
  | succ n ih => exact .tick ih

end ImplLift

mutual

/-- The relation of a type of D for an implementation `impl` of the oracle: equality at the
ground types, componentwise at products, sums, lists, dependent products and sums, the relator
of the fields at inductive types, and the lifting `ImplLift` at function types. -/
def relI (impl : Val (orTy d r)) : (τ : Ty) → Val τ → Val τ → Prop
  | .base _, u, v => u = v
  | .nat, u, v => u = v
  | .abs _, u, v => u = v
  | .prod a b, u, v => relI impl a u.1 v.1 ∧ relI impl b u.2 v.2
  | .sum a b, u, v => Sum.LiftRel (relI impl a) (relI impl b) u v
  | .arr a b, f, g => ∀ x y, relI impl a x y → ImplLift impl (relI impl b) (f x) (g y)
  | .list a, u, v => List.Forall₂ (relI impl a) u v
  | .mu S, u, v => Container.WLift (P := S.Pos) (fldRelI impl S) u v
  | .pi _ B, u, v => ∀ j, relI impl (B j) (u j) (v j)
  | .sig _ B, u, v => ∃ e : u.1 = v.1, relI impl (B v.1) (e ▸ u.2) v.2
  | .imu _ S _, u, v => Container.IWLift (C := fun j => (S j).Ctor) (P := fun j c => (S j).Pos c)
      (nx := fun j c p => (S j).nx c p) (fun j c x y => ifldRelI impl (S j) c x y) u v

/-- The relation `relI` at the fields of the constructors of a signature. -/
def fldRelI (impl : Val (orTy d r)) : (S : Sig) → (c : S.Ctor) → S.Fld c → S.Fld c → Prop
  | .base a, _, x, y => relI impl a x y
  | .ext S _ _, .inl c, x, y => fldRelI impl S c x y
  | .ext _ a _, .inr _, x, y => relI impl a x y

/-- The relation `relI` at the fields of the constructors of an indexed signature. -/
def ifldRelI (impl : Val (orTy d r)) {f : FTy} :
    (S : ISig f) → (c : S.Ctor) → S.Fld c → S.Fld c → Prop
  | .base a => fun _ x y => relI impl a x y
  | .ext S a _ _ => fun c => match c with
    | .inl c => ifldRelI impl S c
    | .inr _ => fun x y => relI impl a x y

end

/-- Environments related pointwise by `relI`. -/
def EnvRelI (impl : Val (orTy d r)) {Γ : List Ty} (ρ δ : Env Γ) : Prop :=
  ∀ τ (x : Var Γ τ), relI impl τ (ρ τ x) (δ τ x)

section Fundamental

variable {impl : Val (orTy d r)}

/-- Related environments extended by related values are related. -/
theorem EnvRelI.cons {Γ : List Ty} {τ : Ty} {ρ δ : Env Γ} (h : EnvRelI impl ρ δ)
    {u v : Val τ} (huv : relI impl τ u v) : EnvRelI impl (ρ.cons u) (δ.cons v) := by
  intro σ x
  cases x with
  | here => exact huv
  | there y => exact h σ y

mutual

/-- At first-order types the relation `relI` is equality. -/
theorem relI_iff_eq_of_FO : (τ : Ty) → τ.FO → ∀ u v : Val τ, relI impl τ u v ↔ u = v
  | .base _, _, _, _ => Iff.rfl
  | .nat, _, _, _ => Iff.rfl
  | .abs _, _, _, _ => Iff.rfl
  | .prod a b, h, u, v => by
    have ha := relI_iff_eq_of_FO a h.1
    have hb := relI_iff_eq_of_FO b h.2
    change relI impl a u.1 v.1 ∧ relI impl b u.2 v.2 ↔ u = v
    rw [ha, hb]
    exact Prod.ext_iff.symm
  | .sum a b, h, u, v => by
    have ha := relI_iff_eq_of_FO a h.1
    have hb := relI_iff_eq_of_FO b h.2
    change Val a ⊕ Val b at u v
    change Sum.LiftRel (relI impl a) (relI impl b) u v ↔ u = v
    constructor
    · rintro (⟨hx⟩ | ⟨hy⟩)
      · exact congrArg Sum.inl ((ha _ _).1 hx)
      · exact congrArg Sum.inr ((hb _ _).1 hy)
    · rintro rfl
      cases u with
      | inl x => exact .inl ((ha x x).2 rfl)
      | inr y => exact .inr ((hb y y).2 rfl)
  | .arr _ _, h, _, _ => h.elim
  | .list a, h, u, v => by
    have ha := relI_iff_eq_of_FO a h
    change List.Forall₂ (relI impl a) u v ↔ u = v
    have hab : relI impl a = (· = ·) := funext fun x => funext fun y => propext (ha x y)
    rw [hab, List.forall₂_eq_eq_eq]
    exact Iff.rfl
  | .mu S, h, u, v => Container.WLift.iff_eq (fun c x y => fldRelI_iff_eq_of_FO S h c x y) u v
  | .imu _ S _, h, u, v =>
    Container.IWLift.iff_eq (fun j c x y => ifldRelI_iff_eq_of_FO (S j) (h j) c x y) u v
  | .pi f B, h, u, v => by
    change (j : f.den) → Val (B j) at u v
    change (∀ j, relI impl (B j) (u j) (v j)) ↔ u = v
    rw [funext_iff]
    exact forall_congr' fun j => relI_iff_eq_of_FO (B j) (h j) (u j) (v j)
  | .sig f B, h, u, v => by
    change (j : f.den) × Val (B j) at u v
    obtain ⟨i, x⟩ := u
    obtain ⟨j, y⟩ := v
    change (∃ e : i = j, relI impl (B j) (e ▸ x) y) ↔ _
    constructor
    · rintro ⟨rfl, hxy⟩
      rw [(relI_iff_eq_of_FO (B i) (h i) x y).1 hxy]
    · intro he
      obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.1 he
      cases hx
      exact ⟨rfl, (relI_iff_eq_of_FO (B i) (h i) x x).2 rfl⟩

/-- At the fields of a first-order signature the relation `fldRelI` is equality. -/
theorem fldRelI_iff_eq_of_FO : (S : Sig) → S.FO → ∀ (c : S.Ctor) (x y : S.Fld c),
    fldRelI impl S c x y ↔ x = y
  | .base a, h, _, x, y => relI_iff_eq_of_FO a h x y
  | .ext S _ _, h, .inl c, x, y => fldRelI_iff_eq_of_FO S h.1 c x y
  | .ext _ a _, h, .inr _, x, y => relI_iff_eq_of_FO a h.2 x y

/-- At the fields of a first-order indexed signature the relation `ifldRelI` is equality. -/
theorem ifldRelI_iff_eq_of_FO {f : FTy} : (S : ISig f) → S.FO → ∀ (c : S.Ctor)
    (x y : S.Fld c), ifldRelI impl S c x y ↔ x = y
  | .base a, h, _, x, y => relI_iff_eq_of_FO a h x y
  | .ext S a _ _, h, c, x, y => by
    cases c with
    | inl c => exact ifldRelI_iff_eq_of_FO S h.1 c x y
    | inr _ => exact relI_iff_eq_of_FO a h.2 x y

end

/-- An implementation of the oracle and the variable that issues query nodes are related at the
type of the oracle. -/
theorem relI_queryOracle : relI impl (orTy d r) impl (queryOracle d r) := by
  intro x y hxy
  change x = y at hxy
  subst hxy
  have h := ImplLift.handle (impl := impl) (R := relI impl (.base r)) x (k := CTree.ret)
    (k' := CTree.ret) fun y => .ret rfl
  exact (congrArg (fun s => ImplLift impl (relI impl (.base r)) s (queryOracle d r x))
    (CTree.bind_ret_right (impl x))).mp h

/-- A left fold at related step functions, lists and accumulators gives related trees. -/
theorem foldT_implLift {a c : Ty} {g g' : Val (.arr (.prod c a) c)} (hg : relI impl _ g g')
    {l l' : List (Val a)} (hl : List.Forall₂ (relI impl a) l l') :
    ∀ {acc acc' : Val c}, relI impl c acc acc' →
      ImplLift impl (relI impl c) (foldT CTree.tick g acc l) (foldT CTree.tick g' acc' l') := by
  induction hl with
  | nil => intro acc acc' h; exact .ret h
  | cons hx _ ih =>
    intro acc acc' h
    exact (ImplLift.tick (hg _ _ ⟨h, hx⟩)).bind fun _ _ hc => ih hc

/-- An iteration at related step functions and accumulators gives related trees. -/
theorem iterT_implLift {c : Ty} {g g' : Val (.arr c c)} (hg : relI impl _ g g') (n : ℕ) :
    ∀ {acc acc' : Val c}, relI impl c acc acc' →
      ImplLift impl (relI impl c) (iterT CTree.tick g acc n) (iterT CTree.tick g' acc' n) := by
  induction n with
  | zero => intro acc acc' h; exact .ret h
  | succ n ih =>
    intro acc acc' h
    exact (ImplLift.tick (hg _ _ h)).bind fun _ _ hc => ih hc

/-- Tabulations over `Fin n` of related trees are related pointwise. -/
theorem tabFin_implLift {X Y : Type} : ∀ (n : ℕ) {Q : Fin n → X → Y → Prop}
    {g : Fin n → CTree X} {g' : Fin n → CTree Y}, (∀ i, ImplLift impl (Q i) (g i) (g' i)) →
      ImplLift impl (fun h h' => ∀ i, Q i (h i) (h' i)) (tabFin n g) (tabFin n g')
  | 0, _, _, _, _ => .ret fun i => i.elim0
  | n + 1, Q, _, _, hg => (hg 0).bind fun _ _ hx =>
      (tabFin_implLift n (Q := fun i => Q i.succ) fun i => hg i.succ).bind
      fun _ _ hh => .ret fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hx
        · simpa using hh j

/-- Tabulations over `Fin q → r.den` of related trees are related pointwise. -/
theorem tabTab_implLift (r₀ : FTy) (tr : ∀ {Y : Type}, (r₀.den → CTree Y) → CTree (r₀.den → Y))
    (htr : ∀ {X Y : Type} {Q : r₀.den → X → Y → Prop} {g : r₀.den → CTree X}
      {g' : r₀.den → CTree Y}, (∀ a, ImplLift impl (Q a) (g a) (g' a)) →
        ImplLift impl (fun h h' => ∀ a, Q a (h a) (h' a)) (tr g) (tr g'))
    {X Y : Type} : ∀ (q : ℕ) {Q : (Fin q → r₀.den) → X → Y → Prop}
      {g : (Fin q → r₀.den) → CTree X} {g' : (Fin q → r₀.den) → CTree Y},
      (∀ v, ImplLift impl (Q v) (g v) (g' v)) →
      ImplLift impl (fun h h' => ∀ v, Q v (h v) (h' v)) (tabTab r₀ tr q g)
        (tabTab r₀ tr q g')
  | 0, _, _, _, hg => (hg Fin.elim0).bind fun _ _ hx => .ret fun v => by
      have hv : v = Fin.elim0 := funext fun i => i.elim0
      subst hv
      exact hx
  | q + 1, Q, _, _, hg =>
    (htr (Q := fun a T T' => ∀ h, Q (Fin.cons a h) (T h) (T' h)) fun a =>
      tabTab_implLift r₀ tr htr q (Q := fun h => Q (Fin.cons a h)) fun _ => hg _).bind
      fun _ _ hT => .ret fun v => by
        have hv : Q (Fin.cons (v 0) (Fin.tail v)) _ _ := hT (v 0) (Fin.tail v)
        rwa [Fin.cons_self_tail] at hv

/-- Tabulations of related trees are related pointwise. -/
theorem tabT_implLift : ∀ (f : FTy) {X Y : Type} {Q : f.den → X → Y → Prop}
    {g : f.den → CTree X} {g' : f.den → CTree Y}, (∀ j, ImplLift impl (Q j) (g j) (g' j)) →
      ImplLift impl (fun h h' => ∀ j, Q j (h j) (h' j)) (tabT f g) (tabT f g')
  | .unit, _, _, _, _, _, hg => (hg ()).bind fun _ _ hx => .ret fun _ => hx
  | .bool, _, _, _, _, _, hg => (hg false).bind fun _ _ hx => (hg true).bind fun _ _ hy =>
      .ret fun b => by
        cases b with
        | false => exact hx
        | true => exact hy
  | .word w, _, _, Q, _, _, hg =>
    (tabFin_implLift (2 ^ w) (Q := fun i => Q (BitVec.ofFin i)) fun _ => hg _).bind
      fun _ _ hh => .ret fun v => hh v.toFin
  | .fin n, _, _, _, _, _, hg => tabFin_implLift (n + 1) hg
  | .tab q r₀, _, _, _, _, _, hg =>
    tabTab_implLift r₀ (fun g' => tabT r₀ g') (fun h => tabT_implLift r₀ h) q hg

/-- Dependent tabulations of related trees are related pointwise. -/
theorem tabDep_implLift (f : FTy) {X Y : f.den → Type} {Q : (j : f.den) → X j → Y j → Prop}
    {e : (j : f.den) → X j} {e' : (j : f.den) → Y j} {g : (j : f.den) → CTree (X j)}
    {g' : (j : f.den) → CTree (Y j)} (hg : ∀ j, ImplLift impl (Q j) (g j) (g' j)) :
    ImplLift impl (fun h h' => ∀ j, Q j (h j) (h' j)) (tabDep f e g) (tabDep f e' g') := by
  refine (tabT_implLift f (Q := fun j s s' => ∃ x y, s = ⟨j, x⟩ ∧ s' = ⟨j, y⟩ ∧ Q j x y)
    fun j => (hg j).bind fun x y hxy => .ret ⟨x, y, rfl, rfl, hxy⟩).bind fun h h' hh => ?_
  refine .ret fun j => ?_
  obtain ⟨x, y, hx, hy, hxy⟩ := hh j
  simp only [hx, hy, sigmaAt_mk]
  exact hxy

/-- A constructor at related arguments builds related nodes. -/
theorem conAt_relI {X : Ty} {Q : Val X → Val X → Prop} : ∀ (S : Sig)
    (mk mk' : (a : (Sig.den S).A) → ((Sig.den S).B a → Val X) → Val X),
    (∀ (c : S.Ctor) (x y : S.Fld c) (k k' : S.Pos c → Val X), fldRelI impl S c x y →
      (∀ p, relI impl X (k p) (k' p)) → Q (mk ⟨c, x⟩ k) (mk' ⟨c, y⟩ k')) →
    ∀ {u v : Val (S.conTy X)}, relI impl (S.conTy X) u v → Q (conAt S mk u) (conAt S mk' v)
  | .base _, _, _, hmk, _, _, huv => hmk () _ _ _ _ huv fun p => p.elim
  | .ext S a none, mk, mk', hmk, u, v, huv => by
    have h' : Sum.LiftRel (relI impl (S.conTy X)) (relI impl a) u v := huv
    cases h' with
    | inl h =>
      exact conAt_relI S (fun a k => mk ⟨.inl a.1, a.2⟩ k) (fun a k => mk' ⟨.inl a.1, a.2⟩ k)
        (fun c x y k k' hxy hk => hmk (.inl c) x y k k' hxy hk) h
    | inr h => exact hmk (.inr ()) _ _ _ _ h fun p => p.elim
  | .ext S a (some f), mk, mk', hmk, u, v, huv => by
    have h' : Sum.LiftRel (relI impl (S.conTy X)) (relI impl (.prod a (.pi f fun _ => X)))
      u v := huv
    cases h' with
    | inl h =>
      exact conAt_relI S (fun a k => mk ⟨.inl a.1, a.2⟩ k) (fun a k => mk' ⟨.inl a.1, a.2⟩ k)
        (fun c x y k k' hxy hk => hmk (.inl c) x y k k' hxy hk) h
    | inr h => exact hmk (.inr ()) _ _ _ _ h.1 h.2

/-- A step of an eliminator at related step functions, fields, children and recursive results
gives related trees. -/
theorem stepAt_implLift {X c : Ty} : ∀ (S : Sig) {g g' : Val (S.stepsTy X c)},
    relI impl _ g g' → ∀ {c₀ : S.Ctor} {x y : S.Fld c₀}, fldRelI impl S c₀ x y →
    ∀ {kids kids' : S.Pos c₀ → Val X}, (∀ p, relI impl X (kids p) (kids' p)) →
    ∀ {rec rec' : S.Pos c₀ → CTree (Val c)},
      (∀ j, ImplLift impl (relI impl c) (rec j) (rec' j)) →
      ImplLift impl (relI impl c) (stepAt S g ⟨c₀, x⟩ kids rec)
        (stepAt S g' ⟨c₀, y⟩ kids' rec')
  | .base _, _, _, hg, _, _, _, hxy, _, _, _, _, _, _ => hg _ _ hxy
  | .ext S _ _, _, _, hg, .inl _, _, _, hxy, _, _, hk, _, _, hr =>
    stepAt_implLift S hg.1 (c₀ := _) hxy hk hr
  | .ext _ _ none, _, _, hg, .inr _, _, _, hxy, _, _, _, _, _, _ => hg.2 _ _ hxy
  | .ext _ _ (some _), _, _, hg, .inr _, _, _, hxy, _, _, hk, _, _, hr =>
    hg.2 _ _ ⟨hxy, hk, fun j j' hj => by subst hj; exact hr j⟩

/-- The eliminator of `mu S` at related step functions and values gives related trees. -/
theorem foldW_implLift {S : Sig} {c : Ty} {g g' : Val (S.stepsTy (.mu S) c)}
    (hg : relI impl _ g g') {w w' : Val (.mu S)} (hw : relI impl (.mu S) w w') :
    ImplLift impl (relI impl c) (foldW g w) (foldW g' w') := by
  change Container.WLift (P := S.Pos) (fldRelI impl S) w w' at hw
  induction hw with
  | mk hxy hk ih => exact stepAt_implLift (X := .mu S) S hg hxy hk ih

/-- A constructor of an indexed signature at related arguments builds related nodes. -/
theorem conAtI_relI {f : FTy} {X : f.den → Ty} {T : Type} {Q : T → T → Prop} : ∀ (S : ISig f)
    (mk mk' : (a : (c : S.Ctor) × S.Fld c) → ((p : S.Pos a.1) → Val (X (S.nx a.1 p))) → T),
    (∀ (c : S.Ctor) (x y : S.Fld c) (k k' : (p : S.Pos c) → Val (X (S.nx c p))),
      ifldRelI impl S c x y → (∀ p, relI impl _ (k p) (k' p)) →
        Q (mk ⟨c, x⟩ k) (mk' ⟨c, y⟩ k')) →
    ∀ {u v : Val (S.conTy X)}, relI impl (S.conTy X) u v →
      Q (conAtI S mk u) (conAtI S mk' v)
  | .base _, _, _, hmk, _, _, huv => hmk () _ _ _ _ huv fun p => p.elim
  | .ext S a none nx, mk, mk', hmk, u, v, huv => by
    have h' : Sum.LiftRel (relI impl (S.conTy X)) (relI impl a) u v := huv
    cases h' with
    | inl h =>
      exact conAtI_relI S (fun a k => mk ⟨.inl a.1, a.2⟩ k) (fun a k => mk' ⟨.inl a.1, a.2⟩ k)
        (fun c x y k k' hxy hk => hmk (.inl c) x y k k' hxy hk) h
    | inr h => exact hmk (.inr ()) _ _ _ _ h fun p => p.elim
  | .ext S a (some g) nx, mk, mk', hmk, u, v, huv => by
    have h' : Sum.LiftRel (relI impl (S.conTy X))
        (relI impl (.prod a (.pi g fun p => X (nx p)))) u v := huv
    cases h' with
    | inl h =>
      exact conAtI_relI S (fun a k => mk ⟨.inl a.1, a.2⟩ k) (fun a k => mk' ⟨.inl a.1, a.2⟩ k)
        (fun c x y k k' hxy hk => hmk (.inl c) x y k k' hxy hk) h
    | inr h => exact hmk (.inr ()) _ _ _ _ h.1 h.2

/-- A step of an eliminator of an indexed family at related step functions, fields, children
and recursive results gives related trees. -/
theorem stepAtI_implLift {f : FTy} {X c : f.den → Ty} {r₀ : Ty} : ∀ (S : ISig f)
    {g g' : Val (S.stepsTy X c r₀)}, relI impl _ g g' →
    ∀ {c₀ : S.Ctor} {x y : S.Fld c₀}, ifldRelI impl S c₀ x y →
    ∀ {kids kids' : (p : S.Pos c₀) → Val (X (S.nx c₀ p))},
      (∀ p, relI impl _ (kids p) (kids' p)) →
    ∀ {rec rec' : (p : S.Pos c₀) → CTree (Val (c (S.nx c₀ p)))},
      (∀ p, ImplLift impl (relI impl _) (rec p) (rec' p)) →
      ImplLift impl (relI impl r₀) (stepAtI S g ⟨c₀, x⟩ kids rec)
        (stepAtI S g' ⟨c₀, y⟩ kids' rec')
  | .base _, _, _, hg, _, _, _, hxy, _, _, _, _, _, _ => hg _ _ hxy
  | .ext S _ none _, _, _, hg, c₀, _, _, hxy, _, _, hk, _, _, hr => by
    cases c₀ with
    | inl c₀ => exact stepAtI_implLift S hg.1 (c₀ := c₀) hxy hk hr
    | inr _ => exact hg.2 _ _ hxy
  | .ext S _ (some _) _, _, _, hg, c₀, _, _, hxy, _, _, hk, _, _, hr => by
    cases c₀ with
    | inl c₀ => exact stepAtI_implLift S hg.1 (c₀ := c₀) hxy hk hr
    | inr _ => exact hg.2 _ _ ⟨hxy, hk, fun p _ _ _ => hr p⟩

/-- The eliminator of an indexed family at related step functions and values gives related
trees. -/
theorem foldIW_implLift {f : FTy} {S : f.den → ISig f} {c : f.den → Ty}
    {g g' : (j : f.den) → Val ((S j).stepsTy (fun j' => .imu f S j') c (c j))}
    (hg : relI impl (.pi f fun j => (S j).stepsTy (fun j' => .imu f S j') c (c j)) g g')
    {i : f.den} {w w' : Val (.imu f S i)} (hw : relI impl (.imu f S i) w w') :
    ImplLift impl (relI impl (c i)) (foldIW g w) (foldIW g' w') := by
  change Container.IWLift (C := fun j => (S j).Ctor) (P := fun j c => (S j).Pos c)
    (nx := fun j c p => (S j).nx c p) (fun j c x y => ifldRelI impl (S j) c x y) w w' at hw
  induction hw with
  | mk hxy hk ih => exact stepAtI_implLift (S _) (hg _) hxy hk ih

/-- The fundamental lemma of `relI`: in related environments the evaluator gives trees related
by `ImplLift` at the relation of the type. -/
theorem eval_implLift {Γ : List Ty} {τ : Ty} (t : Tm Γ τ) :
    ∀ {ρ δ : Env Γ}, EnvRelI impl ρ δ → ImplLift impl (relI impl τ) (t.eval ρ) (t.eval δ) := by
  induction t with
  | var x => intro ρ δ h; exact .ret (h _ x)
  | lam b ih => intro ρ δ h; exact .ret fun u v huv => ih (h.cons huv)
  | app f x ihf ihx =>
    intro ρ δ h
    exact (ihf h).bind fun g g' hg => (ihx h).bind fun u v huv => .tick (hg u v huv)
  | letE e b ihe ihb =>
    intro ρ δ h; exact (ihe h).bind fun u v huv => .tick (ihb (h.cons huv))
  | seq e b ihe ihb => intro ρ δ h; exact (ihe h).bind fun _ _ _ => .tick (ihb h)
  | natLit n => intro ρ δ h; exact .ret rfl
  | lit f v => intro ρ δ h; exact .ret rfl
  | prim p x ih =>
    intro ρ δ h
    refine (ih h).bind fun u v huv => ?_
    rw [relI_iff_eq_of_FO _ p.fo.1] at huv
    subst huv
    change ImplLift impl _ (stepN CTree.tick (p.cost u) (.ret (p.apply u)))
      (stepN CTree.tick (p.cost u) (.ret (p.apply u)))
    exact stepN_implLift (.ret ((relI_iff_eq_of_FO _ p.fo.2 _ _).2 rfl)) _
  | pair x y ihx ihy =>
    intro ρ δ h
    exact (ihx h).bind fun u u' hu => (ihy h).bind fun v v' hv => .ret ⟨hu, hv⟩
  | fst p ih => intro ρ δ h; exact (ih h).bind fun u v huv => .ret huv.1
  | snd p ih => intro ρ δ h; exact (ih h).bind fun u v huv => .ret huv.2
  | inl x ih => intro ρ δ h; exact (ih h).bind fun u v huv => .ret (Sum.LiftRel.inl huv)
  | inr x ih => intro ρ δ h; exact (ih h).bind fun u v huv => .ret (Sum.LiftRel.inr huv)
  | case s l r ihs ihl ihr =>
    intro ρ δ h
    refine (ihs h).bind fun u v huv => .tick ?_
    cases huv with
    | inl hx => exact ihl (h.cons hx)
    | inr hy => exact ihr (h.cons hy)
  | ite c t e ihc iht ihe =>
    intro ρ δ h
    refine (ihc h).bind fun u v huv => ?_
    change u = v at huv
    subst huv
    cases u
    · exact .tick (ihe h)
    · exact .tick (iht h)
  | nil => intro ρ δ h; exact .ret List.Forall₂.nil
  | cons x xs ihx ihxs =>
    intro ρ δ h
    exact (ihx h).bind fun u v huv =>
      (ihxs h).bind fun l l' hl => .ret (List.Forall₂.cons huv hl)
  | lcase xs n c ihxs ihn ihc =>
    intro ρ δ h
    refine (ihxs h).bind fun l l' hl => .tick ?_
    cases hl with
    | nil => exact ihn h
    | cons hx hxs => exact ihc ((h.cons (τ := .list _) hxs).cons hx)
  | foldl f i xs ihf ihi ihxs =>
    intro ρ δ h
    exact (ihf h).bind fun g g' hg => (ihi h).bind fun a a' ha =>
      (ihxs h).bind fun l l' hl => foldT_implLift hg hl ha
  | iter n f i ihn ihf ihi =>
    intro ρ δ h
    refine (ihn h).bind fun k k' hk => ?_
    change k = k' at hk
    subst hk
    exact (ihf h).bind fun g g' hg => (ihi h).bind fun a a' ha => iterT_implLift hg k ha
  | sample f => intro ρ δ h; exact .sample f fun x => .ret rfl
  | get n f => intro ρ δ h; exact .get n f fun x => .ret rfl
  | set n f x ih =>
    intro ρ δ h
    refine (ih h).bind fun u v huv => ?_
    change u = v at huv
    subst huv
    exact .set n f u (.ret rfl)
  | query d' r' x ih =>
    intro ρ δ h
    refine (ih h).bind fun u v huv => ?_
    change u = v at huv
    subst huv
    exact .query d' r' u fun y => .ret rfl
  | fail => intro ρ δ h; exact .fail
  | @con _ S x ih =>
    intro ρ δ h
    exact (ih h).bind fun u v huv => .ret (conAt_relI (Q := relI impl (.mu S)) S _ _
      (fun _ _ _ _ _ hxy hk => Container.WLift.mk hxy hk) huv)
  | @fold _ S c g x ihg ihx =>
    intro ρ δ h
    exact (ihg h).bind fun gv gv' hg => (ihx h).bind fun w w' hw =>
      .tick (foldW_implLift hg hw)
  | @icon _ f S i x ih =>
    intro ρ δ h
    exact (ih h).bind fun u v huv => .ret (conAtI_relI (X := fun j => .imu f S j)
      (Q := relI impl (.imu f S i)) (S i)
      (fun a k => (Container.IPW.mk i a k : Val (.imu f S i)))
      (fun a k => (Container.IPW.mk i a k : Val (.imu f S i)))
      (fun _ _ _ _ _ hxy hk => Container.IWLift.mk (C := fun j => (S j).Ctor)
        (P := fun j c => (S j).Pos c) (nx := fun j c p => (S j).nx c p)
        (R := fun j c x y => ifldRelI impl (S j) c x y) hxy hk)
      huv)
  | @ifold _ f S c i g x ihg ihx =>
    intro ρ δ h
    exact (ihg h).bind fun gv gv' hg => (ihx h).bind fun w w' hw =>
      .tick (foldIW_implLift hg hw)
  | @ptab _ f B ts ih =>
    intro ρ δ h
    exact tabDep_implLift f fun j => ih j h
  | papp t j ih => intro ρ δ h; exact (ih h).bind fun u v huv => .ret (huv j)
  | spair j x ih => intro ρ δ h; exact (ih h).bind fun u v huv => .ret ⟨rfl, huv⟩
  | @scase _ f B c s ks ihs ihks =>
    intro ρ δ h
    refine (ihs h).bind fun u v huv => ?_
    change (j : f.den) × Val (B j) at u v
    obtain ⟨i, x⟩ := u
    obtain ⟨j, y⟩ := v
    change ∃ e : i = j, relI impl (B j) (e ▸ x) y at huv
    obtain ⟨rfl, hxy⟩ := huv
    exact .tick (ihks i (h.cons hxy))
  | fcase i ks ihi ihks =>
    intro ρ δ h
    refine (ihi h).bind fun u v huv => ?_
    change u = v at huv
    subst huv
    exact .tick (ihks u h)

end Fundamental

/-- A term of first-order type over an oracle variable and a first-order context, run against
the oracle `O`, has the same meaning at an implementation of `O` at `d` and `r` as trees of D
and at the variable that issues query nodes. -/
theorem oracle_link (O : CTree.Oracle) {Γ : List Ty} {τ : Ty} (t : Tm (orTy d r :: Γ) τ)
    (hτ : τ.FO) (hΓ : ∀ σ ∈ Γ, σ.FO) (ρ : Env Γ) (impl : Val (orTy d r))
    (himpl : ∀ x : d.den, (impl x).run O = O d r x) :
    (t.eval (ρ.cons (τ := orTy d r) impl)).run O =
      (t.eval (ρ.cons (τ := orTy d r) (queryOracle d r))).run O := by
  have hρ : EnvRelI impl (ρ.cons (τ := orTy d r) impl)
      (ρ.cons (τ := orTy d r) (queryOracle d r)) :=
    EnvRelI.cons (fun σ x => (relI_iff_eq_of_FO σ (hΓ σ x.mem) _ _).2 rfl) relI_queryOracle
  exact (eval_implLift t hρ).run_eq (fun a b hab => (relI_iff_eq_of_FO τ hτ a b).1 hab) O himpl

end OracleFree

end CatCrypt.Complexity.D
