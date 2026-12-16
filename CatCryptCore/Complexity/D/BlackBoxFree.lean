/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Complexity.D.GenericGroup
public import CatCryptCore.Complexity.D.OracleFree

/-!
# Black-box reductions as a free theorem of D

A reduction is a term of D over an adversary variable of function type. This module states what
the abstraction theorem of D says about the cost of the reduction at an adversary, in two forms.

**Adversaries of equal shape.** The relation of D at a function type (`Ty.relB` at `arr`) is the
exact lifting `CTree.Lift`: two functions are related when, at related arguments, their trees have
the same ticks and effect nodes and related leaves. A base relation (`BRel`) varies only the
relation at the finite ground types. With `Tm.abstraction_cost` this gives `blackBox_cost_eq`: a
reduction costs the same at two adversaries related in this way. The relation "equal results, cost
bounded by `B`" between two adversaries is not of the form `Ty.relB R` for any base relation `R`,
since `CTree.Lift` forces equal cost. The bound `cost (R A) ≤ overhead + calls * cost A` is
therefore not an instance of `Tm.abstraction_cost`.

**The adversary against its call node.** The bound is the abstraction theorem at another relation
of trees. `CTree.Linked impl S t m` holds when `m` is `t` with some of its query nodes at `(d, r)`
replaced by the tree of `impl` at the query, bound into the continuation, and with `S`-related
leaves. The adversary variable that issues a query node (`queryAdv`) is related to every adversary
`impl` at this relation (`queryAdv_linked`). The relation is closed under the nodes of trees and
under `bind` (`CTree.Linked.bind`), which is what the proof of the abstraction theorem
(`Tm.eval_lift`) uses of `CTree.Lift`. The abstraction theorem at `CTree.Linked` is `blackBox_link`:
the tree of the reduction at `impl` is linked to its tree at `queryAdv`. It is the fundamental
lemma `OracleFree.eval_implLift` read from right to left, since `OracleFree.ImplLift` is
`CTree.Linked` with the two trees exchanged (`linked_of_implLift`).
The consequences are proved from it:

* `blackBox_free`: the cost of the reduction at `impl` is at most its cost at `queryAdv` (the
  overhead, in which a call is one step) plus the number of calls on a path (`CTree.calls`) times
  a bound on the cost of `impl`;
* `blackBox_run`: the reduction at `impl` and at `queryAdv` have the same meaning against an
  oracle that `impl` implements.

The bound is an inequality: the cost of a tree is a maximum over its branches, and the branch of
maximal overhead need not be the branch of the most calls.

The adversary has type `base d → base r`, since the query nodes of D carry finite ground types. The
context of the reduction is first-order, so that the values of the environment do not depend on
the adversary.

## Main definitions

* `advTy`, `queryAdv` — the type of an adversary variable and the adversary that issues a query
  node at each call;
* `CTree.calls` — the largest number of query nodes at `(d, r)` on a path of a tree;
* `CTree.Linked` — the relation of a tree with call nodes and the tree with the adversary linked
  in.

## Main results

* `blackBox_cost_eq` — a reduction costs the same at two adversaries related by the exact lifting;
* `CTree.Linked.bind`, `CTree.Linked.mono`, `CTree.Linked.of_lift` — the linking relation is a
  relator of trees that contains the exact lifting;
* `CTree.Linked.cost_le` — linking adds at most the number of calls times the cost of the
  adversary;
* `CTree.Linked.run_eq` — linked trees have the same meaning against an oracle that the
  adversary implements;
* `queryAdv_linked` — the adversary relation: a call node against an adversary;
* `linked_of_implLift` — `OracleFree.ImplLift` read from right to left is the linking relation;
* `blackBox_link` — the abstraction theorem at the linking relation;
* `blackBox_free`, `blackBox_run` — the cost bound and the equality of meaning of a black-box
  reduction.

## References

* J. C. Reynolds, *Types, abstraction and parametric polymorphism*, IFIP Congress 1983;
* P. Wadler, *Theorems for free!*, FPCA 1989;
* M. Bellare, P. Rogaway, *The security of triple encryption and a framework for code-based
  game-playing proofs*, EUROCRYPT 2006;
* O. Reingold, L. Trevisan, S. Vadhan, *Notions of reducibility between cryptographic
  primitives*, TCC 2004;
* E. Çiçek, G. Barthe, M. Gaboardi, D. Garg, J. Hoffmann, *Relational cost analysis*, POPL 2017.

Search words: black-box reduction, oracle access, number of calls, reduction overhead, tightness,
free theorem, parametricity, linking, time certificate.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Complexity.D

/-! ## Linking an adversary into a tree -/

namespace CTree

variable {α β α' β' : Type}

/-- The largest number of query nodes at `(d, r)` on a path of a tree. -/
def calls (d r : FTy) : CTree α → ℕ
  | ret _ => 0
  | tick t => t.calls d r
  | sample _ k => Finset.univ.sup fun x => (k x).calls d r
  | get _ _ k => Finset.univ.sup fun x => (k x).calls d r
  | set _ _ _ k => k.calls d r
  | query d' r' _ k => (if d' = d ∧ r' = r then 1 else 0) + Finset.univ.sup fun y => (k y).calls d r
  | fail => 0

/-- The linking relation: `Linked impl S t m` holds when `m` is `t` with some of its query nodes
at `(d, r)` replaced by the tree of `impl` at the query, bound into the continuation; the other
nodes agree and the leaves are related by `S`. -/
inductive Linked {d r : FTy} (impl : d.den → CTree r.den) (S : α → β → Prop) :
    CTree α → CTree β → Prop where
  | ret {a : α} {b : β} : S a b → Linked impl S (ret a) (ret b)
  | tick {t : CTree α} {m : CTree β} : Linked impl S t m → Linked impl S (tick t) (tick m)
  | sample (f : FTy) {k : f.den → CTree α} {k' : f.den → CTree β} :
      (∀ x, Linked impl S (k x) (k' x)) → Linked impl S (sample f k) (sample f k')
  | get (n : ℕ) (f : FTy) {k : f.den → CTree α} {k' : f.den → CTree β} :
      (∀ x, Linked impl S (k x) (k' x)) → Linked impl S (get n f k) (get n f k')
  | set (n : ℕ) (f : FTy) (v : f.den) {k : CTree α} {k' : CTree β} :
      Linked impl S k k' → Linked impl S (set n f v k) (set n f v k')
  | query (d' r' : FTy) (x : d'.den) {k : r'.den → CTree α} {k' : r'.den → CTree β} :
      (∀ y, Linked impl S (k y) (k' y)) → Linked impl S (query d' r' x k) (query d' r' x k')
  | link (x : d.den) {k : r.den → CTree α} {k' : r.den → CTree β} :
      (∀ y, Linked impl S (k y) (k' y)) → Linked impl S (query d r x k) ((impl x).bind k')
  | fail : Linked impl S fail fail

variable {d r : FTy} {impl : d.den → CTree r.den}

/-- The exact lifting is contained in the linking relation. -/
theorem Linked.of_lift {S : α → β → Prop} {t : CTree α} {m : CTree β} (h : Lift S t m) :
    Linked impl S t m := by
  induction h with
  | ret hab => exact .ret hab
  | tick _ ih => exact .tick ih
  | sample f _ ih => exact .sample f ih
  | get n f _ ih => exact .get n f ih
  | set n f v _ ih => exact .set n f v ih
  | query d' r' x _ ih => exact .query d' r' x ih
  | fail => exact .fail

/-- The linking relation is monotone in the relation of the leaves. -/
theorem Linked.mono {S S' : α → β → Prop} (hS : ∀ a b, S a b → S' a b) {t : CTree α}
    {m : CTree β} (h : Linked impl S t m) : Linked impl S' t m := by
  induction h with
  | ret hab => exact .ret (hS _ _ hab)
  | tick _ ih => exact .tick ih
  | sample f _ ih => exact .sample f ih
  | get n f _ ih => exact .get n f ih
  | set n f v _ ih => exact .set n f v ih
  | query d' r' x _ ih => exact .query d' r' x ih
  | link x _ ih => exact .link x ih
  | fail => exact .fail

/-- The linking relation is preserved by `bind` at related continuations. -/
theorem Linked.bind {S : α → β → Prop} {S' : α' → β' → Prop} {t : CTree α} {m : CTree β}
    (h : Linked impl S t m) {g : α → CTree α'} {g' : β → CTree β'}
    (hg : ∀ a b, S a b → Linked impl S' (g a) (g' b)) : Linked impl S' (t.bind g) (m.bind g') := by
  induction h with
  | ret hab => exact hg _ _ hab
  | tick _ ih => exact .tick ih
  | sample f _ ih => exact .sample f ih
  | get n f _ ih => exact .get n f ih
  | set n f v _ ih => exact .set n f v ih
  | query d' r' x _ ih => exact .query d' r' x ih
  | link x _ ih =>
    rw [CTree.bind_assoc]
    exact .link x ih
  | fail => exact .fail

/-- A bound on a maximum by a maximum plus a maximum times a constant. -/
theorem sup_le_sup_add_sup_mul {ι : Type} [Fintype ι] (a b c : ι → ℕ) (B : ℕ)
    (h : ∀ x, a x ≤ b x + c x * B) :
    Finset.univ.sup a ≤ Finset.univ.sup b + Finset.univ.sup c * B :=
  Finset.sup_le fun x _ => (h x).trans (Nat.add_le_add (Finset.le_sup (f := b) (Finset.mem_univ x))
    (Nat.mul_le_mul_right B (Finset.le_sup (f := c) (Finset.mem_univ x))))

/-- Linking adds at most the number of calls times the cost of the adversary: if every tree of
`impl` costs at most `B`, the linked tree costs at most the tree with call nodes plus `B` for
each call on a path. -/
theorem Linked.cost_le {B : ℕ} (hB : ∀ x, (impl x).cost ≤ B) {S : α → β → Prop} {t : CTree α}
    {m : CTree β} (h : Linked impl S t m) : m.cost ≤ t.cost + t.calls d r * B := by
  induction h with
  | ret _ => simp [cost]
  | tick _ ih => simp only [cost, calls]; omega
  | sample f _ ih =>
    have := sup_le_sup_add_sup_mul _ _ _ B ih
    simp only [cost, calls]; omega
  | get n f _ ih =>
    have := sup_le_sup_add_sup_mul _ _ _ B ih
    simp only [cost, calls]; omega
  | set n f v _ ih => simp only [cost, calls]; omega
  | query d' r' x _ ih =>
    have := sup_le_sup_add_sup_mul _ _ _ B ih
    simp only [cost, calls, Nat.add_mul]; omega
  | @link x k k' _ ih =>
    have hs := sup_le_sup_add_sup_mul _ _ _ B ih
    have hk : ∀ y, (k' y).cost ≤ (Finset.univ.sup fun y => (k y).cost) +
        (Finset.univ.sup fun y => (k y).calls d r) * B := fun y =>
      (Finset.le_sup (f := fun y => (k' y).cost) (Finset.mem_univ y)).trans hs
    have hb := cost_bind_le (impl x) k' _ (AllRet.of_forall hk _)
    have := hB x
    simp only [cost, calls, and_self, ite_true, Nat.add_mul, Nat.one_mul]; omega
  | fail => simp [cost]

/-- Linked trees with equal leaves have the same meaning against an oracle that `impl`
implements at `(d, r)`. -/
theorem Linked.run_eq {O : Oracle} (himpl : ∀ x, (impl x).run O = O d r x) {t m : CTree α}
    (h : Linked impl (· = ·) t m) : m.run O = t.run O := by
  induction h with
  | ret hab => grind
  | tick _ ih => exact ih
  | sample f _ ih => simp only [run]; exact congrArg _ (funext ih)
  | get n f _ ih => simp only [run]; exact congrArg _ (funext ih)
  | set n f v _ ih => simp only [run]; exact congrArg _ (funext fun _ => ih)
  | query d' r' x _ ih => simp only [run]; exact congrArg _ (funext ih)
  | link x _ ih => rw [run_bind, himpl]; simp only [run]; exact congrArg _ (funext ih)
  | fail => rfl

end CTree

/-! ## Reductions over an adversary variable -/

namespace BlackBox

/-- The type of D of an adversary with inputs in `d` and outputs in `r`. -/
abbrev advTy (d r : FTy) : Ty := .arr (.base d) (.base r)

/-- The adversary variable that issues a query node at each call. -/
def queryAdv (d r : FTy) : Val (advTy d r) := fun x : d.den => .query d r x .ret

variable {d r : FTy}

/-- The adversary relation: at every input, the call node is linked to the tree of the
adversary. -/
theorem queryAdv_linked (impl : Val (advTy d r)) (x : d.den) :
    CTree.Linked (d := d) (r := r) impl (· = ·) (queryAdv d r x) (impl x) := by
  have h := CTree.Linked.link (impl := impl) (S := (· = ·)) x (k := .ret) (k' := .ret)
    fun y => .ret rfl
  exact CTree.bind_ret_right (impl x) ▸ h

/-- The lifting `OracleFree.ImplLift` of an implementation against query nodes, read from right
to left, is the linking relation at the converse relation of the leaves. -/
theorem linked_of_implLift {impl : Val (advTy d r)} {α β : Type} {R : α → β → Prop}
    {t : CTree β} {m : CTree α} (h : OracleFree.ImplLift impl R m t) :
    CTree.Linked (d := d) (r := r) impl (fun b a => R a b) t m := by
  induction h with
  | ret hab => exact .ret hab
  | tick _ ih => exact .tick ih
  | sample f _ ih => exact .sample f ih
  | get n f _ ih => exact .get n f ih
  | set n f v _ ih => exact .set n f v ih
  | query d' r' x _ ih => exact .query d' r' x ih
  | fail => exact .fail
  | handle x _ ih => exact .link x ih

/-- A reduction over an adversary variable of function type, respecting a base relation, costs the
same at two adversaries related at this base relation: adversaries whose trees have the same ticks
and effect nodes at related inputs. -/
theorem blackBox_cost_eq {R : BRel} {a b : Ty} {Γ : List Ty} {τ : Ty} (t : Tm (.arr a b :: Γ) τ)
    (ht : t.RespB R) {ρ δ : Env Γ} (hρ : EnvRelB R ρ δ) {A A' : Val (.arr a b)}
    (hA : Ty.relB R (.arr a b) A A') :
    (t.eval (ρ.cons (τ := .arr a b) A)).cost = (t.eval (δ.cons (τ := .arr a b) A')).cost :=
  (t.abstraction_cost ht (hρ.cons (τ := .arr a b) hA)).2

/-- The abstraction theorem of D at the linking relation, for a reduction over an adversary
variable in a first-order context: the tree of the reduction at an adversary `impl` is the tree at
the call node with `impl` linked in, with equal leaves at a first-order result type. -/
theorem blackBox_link {Γ : List Ty} {τ : Ty} (t : Tm (advTy d r :: Γ) τ)
    (hΓ : ∀ σ ∈ Γ, σ.FO) (ρ : Env Γ) (impl : Val (advTy d r)) :
    CTree.Linked (d := d) (r := r) impl (fun u v => τ.FO → u = v)
      (t.eval (ρ.cons (τ := advTy d r) (queryAdv d r)))
      (t.eval (ρ.cons (τ := advTy d r) impl)) := by
  have hρ : OracleFree.EnvRelI impl (ρ.cons (τ := advTy d r) impl)
      (ρ.cons (τ := advTy d r) (queryAdv d r)) :=
    OracleFree.EnvRelI.cons
      (fun σ x => (OracleFree.relI_iff_eq_of_FO σ (hΓ σ x.mem) _ _).2 rfl)
      OracleFree.relI_queryOracle
  exact (linked_of_implLift (OracleFree.eval_implLift t hρ)).mono fun u v h hτ =>
    ((OracleFree.relI_iff_eq_of_FO τ hτ v u).1 h).symm

/-- The free theorem of a black-box reduction: its cost at an adversary whose trees cost at most
`B` is at most its cost at the call node, in which a call is one step, plus `B` for each call on a
path. -/
theorem blackBox_free {Γ : List Ty} {τ : Ty} (t : Tm (advTy d r :: Γ) τ)
    (hΓ : ∀ σ ∈ Γ, σ.FO) (ρ : Env Γ) (impl : Val (advTy d r)) {B : ℕ}
    (hB : ∀ x : d.den, (impl x).cost ≤ B) :
    (t.eval (ρ.cons (τ := advTy d r) impl)).cost ≤
      (t.eval (ρ.cons (τ := advTy d r) (queryAdv d r))).cost +
        (t.eval (ρ.cons (τ := advTy d r) (queryAdv d r))).calls d r * B :=
  (blackBox_link t hΓ ρ impl).cost_le hB

/-- A black-box reduction of first-order result type has the same meaning at an adversary and at
the call node, against an oracle that the adversary implements. -/
theorem blackBox_run {Γ : List Ty} {τ : Ty} (t : Tm (advTy d r :: Γ) τ) (hτ : τ.FO)
    (hΓ : ∀ σ ∈ Γ, σ.FO) (ρ : Env Γ) (impl : Val (advTy d r)) (O : CTree.Oracle)
    (himpl : ∀ x : d.den, (impl x).run O = O d r x) :
    (t.eval (ρ.cons (τ := advTy d r) impl)).run O =
      (t.eval (ρ.cons (τ := advTy d r) (queryAdv d r))).run O :=
  ((blackBox_link t hΓ ρ impl).mono fun _ _ h => h hτ).run_eq himpl

end BlackBox

end CatCrypt.Complexity.D
