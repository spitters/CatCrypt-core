/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Complexity.D.AGMFree
public import CatCryptCore.Complexity.D.FreeNI
public import CatCryptCore.Complexity.D.GenericGroup
public import CatCryptCore.Complexity.D.OracleFree

/-!
# Simulators independent of the message, and adaptive generic adversaries

A term of D with a variable of a secret message type gives, at any two messages, trees related by
the exact lifting `CTree.Lift` at equal cost (`message_free`, an instance of
`Tm.abstraction_cost`). The exact lifting relates two query nodes only at the same question and
relates their continuations at the same answer. The lifting `LiftQ B` relates two query nodes at
`B`-related questions and their continuations at `B`-related answers. The logical relation `relQ`
uses `LiftQ` at function types, as `OracleFree.relI` uses `OracleFree.ImplLift`, and its
fundamental lemma is `eval_liftQ`.

Two consequences are stated: independence of the message for a simulator that forwards secret
values to an ideal functionality (`message_freeQ`), and the adaptive form of "a generic algorithm
is algebraic" (`agm_adaptive_of_generic`), where the oracle answers are group elements related by
the graph of the combination of the answers.

## Main definitions

* `QueryFree.LiftQ` — the lifting of a relation to trees with query nodes at related questions and
  answers;
* `QueryFree.relQ`, `QueryFree.EnvRelQ`, `QueryFree.RespQ` — the logical relation, its environments
  and the terms that respect it;
* `QueryFree.FamInv` — the invariant of two oracles over a family of base relations.

## Main results

* `QueryFree.eval_liftQ` — the fundamental lemma;
* `QueryFree.message_free`, `QueryFree.message_freeQ` — independence of the message at equal cost;
* `QueryFree.LiftQ.run_rHoare_fam` — the adversary rule for related oracles;
* `QueryFree.adaptive_free`, `QueryFree.agm_adaptive_of_generic` — an adaptive generic algorithm
  is algebraic.

## References

* J. C. Reynolds, *Types, abstraction and parametric polymorphism*, IFIP Congress 1983;
* P. Wadler, *Theorems for free!*, FPCA 1989;
* U. Maurer, *Abstract models of computation in cryptography*, IMA Cryptography and Coding 2005;
* G. Fuchsbauer, E. Kiltz, J. Loss, *The algebraic group model and its applications*, CRYPTO 2018;
* A. Pitts, I. Stark, *Operational reasoning for functions with local state*, HOOTS 1998.

Search words: parametricity, free theorem, simulator, ideal functionality, adaptive adversary,
algebraic group model, generic group.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Complexity.D

namespace QueryFree

open CatCrypt.Core CatCrypt.Relational

/-! ## The lifting with related questions and answers -/

/-- The lifting of `R` to trees at a base relation `B`: the ticks and the sample, read, write and
failure nodes agree, the leaves are related by `R`, and two query nodes are related when their
questions are related by `B` and their continuations are related at answers related by `B`. -/
inductive LiftQ (B : BRel) {α β : Type} (R : α → β → Prop) : CTree α → CTree β → Prop where
  | ret {a : α} {b : β} : R a b → LiftQ B R (.ret a) (.ret b)
  | tick {t : CTree α} {m : CTree β} : LiftQ B R t m → LiftQ B R (.tick t) (.tick m)
  | sample (f : FTy) {k : f.den → CTree α} {k' : f.den → CTree β} :
      (∀ x, LiftQ B R (k x) (k' x)) → LiftQ B R (.sample f k) (.sample f k')
  | get (n : ℕ) (f : FTy) {k : f.den → CTree α} {k' : f.den → CTree β} :
      (∀ x, LiftQ B R (k x) (k' x)) → LiftQ B R (.get n f k) (.get n f k')
  | set (n : ℕ) (f : FTy) (v : f.den) {k : CTree α} {k' : CTree β} :
      LiftQ B R k k' → LiftQ B R (.set n f v k) (.set n f v k')
  | query (d r : FTy) {x x' : d.den} {k : r.den → CTree α} {k' : r.den → CTree β} :
      B d x x' → (∀ y y', B r y y' → LiftQ B R (k y) (k' y')) →
        LiftQ B R (.query d r x k) (.query d r x' k')
  | fail : LiftQ B R .fail .fail

/-- The inversion of `LiftQ` at two query nodes. -/
theorem liftQ_query_inv {B : BRel} {α β : Type} {R : α → β → Prop} {d r : FTy} {x x' : d.den}
    {k : r.den → CTree α} {k' : r.den → CTree β}
    (h : LiftQ B R (.query d r x k) (.query d r x' k')) :
    B d x x' ∧ ∀ y y', B r y y' → LiftQ B R (k y) (k' y') := by
  cases h
  exact ⟨‹_›, ‹_›⟩

section LiftQ

variable {B : BRel} {α β α' β' : Type}

/-- The lifting is monotone in the relation of the leaves. -/
theorem LiftQ.mono {R S : α → β → Prop} (hRS : ∀ a b, R a b → S a b) {t : CTree α}
    {m : CTree β} (h : LiftQ B R t m) : LiftQ B S t m := by
  induction h with
  | ret hab => exact .ret (hRS _ _ hab)
  | tick _ ih => exact .tick ih
  | sample f _ ih => exact .sample f ih
  | get n f _ ih => exact .get n f ih
  | set n f v _ ih => exact .set n f v ih
  | query d r hx _ ih => exact .query d r hx ih
  | fail => exact .fail

/-- The lifting is preserved by `bind` at related continuations. -/
theorem LiftQ.bind {R : α → β → Prop} {R' : α' → β' → Prop} {t : CTree α} {m : CTree β}
    (h : LiftQ B R t m) {g : α → CTree α'} {g' : β → CTree β'}
    (hg : ∀ a b, R a b → LiftQ B R' (g a) (g' b)) : LiftQ B R' (t.bind g) (m.bind g') := by
  induction h with
  | ret hab => exact hg _ _ hab
  | tick _ ih => exact .tick ih
  | sample f _ ih => exact .sample f ih
  | get n f _ ih => exact .get n f ih
  | set n f v _ ih => exact .set n f v ih
  | query d r hx _ ih => exact .query d r hx ih
  | fail => exact .fail

/-- The same number of ticks in front of related trees. -/
theorem stepN_liftQ {R : α → β → Prop} {t : CTree α} {m : CTree β} (h : LiftQ B R t m) (n : ℕ) :
    LiftQ B R (stepN CTree.tick n t) (stepN CTree.tick n m) := by
  induction n with
  | zero => exact h
  | succ n ih => exact .tick ih

/-- Conservativity: at a base relation that is equality, the lifting is the exact lifting. -/
theorem liftQ_iff_lift (hB : ∀ f a b, B f a b ↔ a = b) {R : α → β → Prop} (t : CTree α)
    (m : CTree β) : LiftQ B R t m ↔ CTree.Lift R t m := by
  constructor
  · intro h
    induction h with
    | ret hab => exact .ret hab
    | tick _ ih => exact .tick ih
    | sample f _ ih => exact .sample f ih
    | get n f _ ih => exact .get n f ih
    | set n f v _ ih => exact .set n f v ih
    | query d r hx _ ih =>
      obtain rfl := (hB _ _ _).1 hx
      exact .query d r _ fun y => ih y y ((hB _ _ _).2 rfl)
    | fail => exact .fail
  · intro h
    induction h with
    | ret hab => exact .ret hab
    | tick _ ih => exact .tick ih
    | sample f _ ih => exact .sample f ih
    | get n f _ ih => exact .get n f ih
    | set n f v _ ih => exact .set n f v ih
    | query d r x _ ih =>
      exact .query d r ((hB _ _ _).2 rfl) fun y y' hy => by
        obtain rfl := (hB _ _ _).1 hy
        exact ih y
    | fail => exact .fail

/-- The cost of the left tree is at most the cost of the right tree when every answer on the
left has a related answer on the right. -/
theorem LiftQ.cost_le (hT : ∀ f (y : f.den), ∃ y', B f y y') {R : α → β → Prop} {t : CTree α}
    {m : CTree β} (h : LiftQ B R t m) : t.cost ≤ m.cost := by
  induction h with
  | ret _ => simp [CTree.cost]
  | tick _ ih => simp only [CTree.cost]; omega
  | sample f _ ih =>
    simp only [CTree.cost]
    exact Nat.add_le_add_left (Finset.sup_mono_fun fun x _ => ih x) 1
  | get n f _ ih =>
    simp only [CTree.cost]
    exact Nat.add_le_add_left (Finset.sup_mono_fun fun x _ => ih x) 1
  | set n f v _ ih => simp only [CTree.cost]; omega
  | query d r hx _ ih =>
    simp only [CTree.cost]
    refine Nat.add_le_add_left (Finset.sup_le fun y _ => ?_) 1
    obtain ⟨y', hy'⟩ := hT r y
    exact (ih y y' hy').trans
      (Finset.le_sup (f := fun y => (_ : CTree β).cost) (Finset.mem_univ y'))
  | fail => simp [CTree.cost]

/-- The costs are equal when the relation of the answers is total in both directions. -/
theorem LiftQ.cost_eq (hT : ∀ f (y : f.den), ∃ y', B f y y')
    (hT' : ∀ f (y' : f.den), ∃ y, B f y y') {R : α → β → Prop} {t : CTree α} {m : CTree β}
    (h : LiftQ B R t m) : t.cost = m.cost := by
  induction h with
  | ret _ => simp [CTree.cost]
  | tick _ ih => simp only [CTree.cost, ih]
  | sample f _ ih => simp only [CTree.cost, ih]
  | get n f _ ih => simp only [CTree.cost, ih]
  | set n f v _ ih => simp only [CTree.cost, ih]
  | query d r hx _ ih =>
    simp only [CTree.cost]
    congr 1
    apply le_antisymm
    · refine Finset.sup_le fun y _ => ?_
      obtain ⟨y', hy'⟩ := hT r y
      exact (ih y y' hy').le.trans
        (Finset.le_sup (f := fun y => (_ : CTree β).cost) (Finset.mem_univ y'))
    · refine Finset.sup_le fun y' _ => ?_
      obtain ⟨y, hy⟩ := hT' r y'
      exact (ih y y' hy).ge.trans
        (Finset.le_sup (f := fun y => (_ : CTree α).cost) (Finset.mem_univ y))
  | fail => simp [CTree.cost]

end LiftQ

/-! ## The logical relation -/

mutual

/-- The relation of a type of D at a base relation `B` with the lifting `LiftQ B` at function
types: `B` at the finite ground types, equality at `nat`, componentwise at products, sums, lists,
dependent products and sums, and the relator of the fields at inductive types. -/
def relQ (B : BRel) : (τ : Ty) → Val τ → Val τ → Prop
  | .base f, u, v => B f u v
  | .nat, u, v => u = v
  | .abs k, u, v => B.abs k u v
  | .prod a b, u, v => relQ B a u.1 v.1 ∧ relQ B b u.2 v.2
  | .sum a b, u, v => Sum.LiftRel (relQ B a) (relQ B b) u v
  | .arr a b, f, g => ∀ x y, relQ B a x y → LiftQ B (relQ B b) (f x) (g y)
  | .list a, u, v => List.Forall₂ (relQ B a) u v
  | .mu S, u, v => Container.WLift (P := S.Pos) (fldRelQ B S) u v
  | .pi _ C, u, v => ∀ j, relQ B (C j) (u j) (v j)
  | .sig _ C, u, v => ∃ e : u.1 = v.1, relQ B (C v.1) (e ▸ u.2) v.2
  | .imu _ S _, u, v => Container.IWLift (C := fun j => (S j).Ctor) (P := fun j c => (S j).Pos c)
      (nx := fun j c p => (S j).nx c p) (fun j c x y => ifldRelQ B (S j) c x y) u v

/-- The relation `relQ` at the fields of the constructors of a signature. -/
def fldRelQ (B : BRel) : (S : Sig) → (c : S.Ctor) → S.Fld c → S.Fld c → Prop
  | .base a, _, x, y => relQ B a x y
  | .ext S _ _, .inl c, x, y => fldRelQ B S c x y
  | .ext _ a _, .inr _, x, y => relQ B a x y

/-- The relation `relQ` at the fields of the constructors of an indexed signature. -/
def ifldRelQ (B : BRel) {f : FTy} : (S : ISig f) → (c : S.Ctor) → S.Fld c → S.Fld c → Prop
  | .base a => fun _ x y => relQ B a x y
  | .ext S a _ _ => fun c => match c with
    | .inl c => ifldRelQ B S c
    | .inr _ => fun x y => relQ B a x y

end

/-- Environments related pointwise by `relQ`. -/
def EnvRelQ (B : BRel) {Γ : List Ty} (ρ δ : Env Γ) : Prop :=
  ∀ τ (x : Var Γ τ), relQ B τ (ρ τ x) (δ τ x)

/-- Related environments extended by related values are related. -/
theorem EnvRelQ.cons {B : BRel} {Γ : List Ty} {τ : Ty} {ρ δ : Env Γ} (h : EnvRelQ B ρ δ)
    {u v : Val τ} (huv : relQ B τ u v) : EnvRelQ B (ρ.cons u) (δ.cons v) := by
  intro σ x
  cases x with
  | here => exact huv
  | there y => exact h σ y

mutual

/-- Auxiliary form of `relQ_iff_relB_of_FO` by recursion on the type. -/
theorem relQ_iff_relB_aux (B : BRel) : (τ : Ty) → τ.FO → ∀ u v : Val τ,
    relQ B τ u v ↔ Ty.relB B τ u v
  | .base _, _, _, _ => Iff.rfl
  | .nat, _, _, _ => Iff.rfl
  | .abs _, _, _, _ => Iff.rfl
  | .prod a b, h, u, v => by
    change relQ B a u.1 v.1 ∧ relQ B b u.2 v.2 ↔ Ty.relB B a u.1 v.1 ∧ Ty.relB B b u.2 v.2
    rw [relQ_iff_relB_aux B a h.1, relQ_iff_relB_aux B b h.2]
  | .sum a b, h, u, v => by
    have ha : relQ B a = Ty.relB B a :=
      funext fun x => funext fun y => propext (relQ_iff_relB_aux B a h.1 x y)
    have hb : relQ B b = Ty.relB B b :=
      funext fun x => funext fun y => propext (relQ_iff_relB_aux B b h.2 x y)
    change Sum.LiftRel (relQ B a) (relQ B b) u v ↔ Sum.LiftRel (Ty.relB B a) (Ty.relB B b) u v
    rw [ha, hb]
  | .arr _ _, h, _, _ => h.elim
  | .list a, h, u, v => by
    have ha : relQ B a = Ty.relB B a :=
      funext fun x => funext fun y => propext (relQ_iff_relB_aux B a h x y)
    change List.Forall₂ (relQ B a) u v ↔ List.Forall₂ (Ty.relB B a) u v
    rw [ha]
  | .mu S, h, u, v => by
    have hS : fldRelQ B S = Sig.fldRelB B S :=
      funext fun c => funext fun x => funext fun y =>
        propext (fldRelQ_iff_fldRelB_aux B S h c x y)
    change Container.WLift (P := S.Pos) (fldRelQ B S) u v ↔
      Container.WLift (P := S.Pos) (Sig.fldRelB B S) u v
    rw [hS]
  | .imu _ S _, h, u, v => by
    have hS : (fun j c x y => ifldRelQ B (S j) c x y) =
        (fun j c x y => ISig.fldRelB B (S j) c x y) :=
      funext fun j => funext fun c => funext fun x => funext fun y =>
        propext (ifldRelQ_iff_ifldRelB_aux B (S j) (h j) c x y)
    change Container.IWLift (C := fun j => (S j).Ctor) (P := fun j c => (S j).Pos c)
        (nx := fun j c p => (S j).nx c p) (fun j c x y => ifldRelQ B (S j) c x y) u v ↔
      Container.IWLift (C := fun j => (S j).Ctor) (P := fun j c => (S j).Pos c)
        (nx := fun j c p => (S j).nx c p) (fun j c x y => ISig.fldRelB B (S j) c x y) u v
    rw [hS]
  | .pi f C, h, u, v => by
    change (j : f.den) → Val (C j) at u v
    change (∀ j, relQ B (C j) (u j) (v j)) ↔ ∀ j, Ty.relB B (C j) (u j) (v j)
    exact forall_congr' fun j => relQ_iff_relB_aux B (C j) (h j) (u j) (v j)
  | .sig f C, h, u, v => by
    change (j : f.den) × Val (C j) at u v
    obtain ⟨i, x⟩ := u
    obtain ⟨j, y⟩ := v
    change (∃ e : i = j, relQ B (C j) (e ▸ x) y) ↔ (∃ e : i = j, Ty.relB B (C j) (e ▸ x) y)
    exact exists_congr fun e => relQ_iff_relB_aux B (C j) (h j) _ _

/-- Auxiliary form of `relQ_iff_relB_of_FO` at the fields of a signature. -/
theorem fldRelQ_iff_fldRelB_aux (B : BRel) : (S : Sig) → S.FO → ∀ (c : S.Ctor) (x y : S.Fld c),
    fldRelQ B S c x y ↔ Sig.fldRelB B S c x y
  | .base a, h, _, x, y => relQ_iff_relB_aux B a h x y
  | .ext S _ _, h, .inl c, x, y => fldRelQ_iff_fldRelB_aux B S h.1 c x y
  | .ext _ a _, h, .inr _, x, y => relQ_iff_relB_aux B a h.2 x y

/-- Auxiliary form of `relQ_iff_relB_of_FO` at the fields of an indexed signature. -/
theorem ifldRelQ_iff_ifldRelB_aux (B : BRel) {f : FTy} :
    (S : ISig f) → S.FO → ∀ (c : S.Ctor) (x y : S.Fld c),
    ifldRelQ B S c x y ↔ ISig.fldRelB B S c x y
  | .base a, h, _, x, y => relQ_iff_relB_aux B a h x y
  | .ext S a _ _, h, c, x, y => by
    cases c with
    | inl c => exact ifldRelQ_iff_ifldRelB_aux B S h.1 c x y
    | inr _ => exact relQ_iff_relB_aux B a h.2 x y

end

/-- At first-order types the relation `relQ` is the relation `Ty.relB`. -/
theorem relQ_iff_relB_of_FO (B : BRel) (τ : Ty) (hτ : τ.FO) (u v : Val τ) :
    relQ B τ u v ↔ Ty.relB B τ u v :=
  relQ_iff_relB_aux B τ hτ u v

/-- A term respects a base relation for the lifting `LiftQ`: the conditions of `Tm.RespB`,
without the two conditions on the question and the answer of a query. -/
def RespQ (B : BRel) : {Γ : List Ty} → {τ : Ty} → Tm Γ τ → Prop
  | _, _, .var _ => True
  | _, _, .lam b => RespQ B b
  | _, _, .app f x => RespQ B f ∧ RespQ B x
  | _, _, .letE e b => RespQ B e ∧ RespQ B b
  | _, _, .seq e b => RespQ B e ∧ RespQ B b
  | _, _, .natLit _ => True
  | _, _, .lit f v => B f v v
  | _, _, .prim p x => p.RespB B ∧ RespQ B x
  | _, _, .pair x y => RespQ B x ∧ RespQ B y
  | _, _, .fst p => RespQ B p
  | _, _, .snd p => RespQ B p
  | _, _, .inl x => RespQ B x
  | _, _, .inr x => RespQ B x
  | _, _, .case s l r => RespQ B s ∧ RespQ B l ∧ RespQ B r
  | _, _, .ite c t e => (∀ b b', B .bool b b' → b = b') ∧ RespQ B c ∧ RespQ B t ∧ RespQ B e
  | _, _, .nil => True
  | _, _, .cons x xs => RespQ B x ∧ RespQ B xs
  | _, _, .lcase xs n c => RespQ B xs ∧ RespQ B n ∧ RespQ B c
  | _, _, .foldl f i xs => RespQ B f ∧ RespQ B i ∧ RespQ B xs
  | _, _, .iter n f i => RespQ B n ∧ RespQ B f ∧ RespQ B i
  | _, _, .sample f => ∀ x, B f x x
  | _, _, .get _ f => ∀ x, B f x x
  | _, _, .set _ f x => (∀ v v', B f v v' → v = v') ∧ B .unit () () ∧ RespQ B x
  | _, _, .query _ _ x => RespQ B x
  | _, _, .fail => True
  | _, _, .con x => RespQ B x
  | _, _, .fold (S := S) g x => S.PosEq B ∧ RespQ B g ∧ RespQ B x
  | _, _, .icon x => RespQ B x
  | _, _, .ifold (c := _) g x => RespQ B g ∧ RespQ B x
  | _, _, .ptab ts => ∀ j, RespQ B (ts j)
  | _, _, .papp (B := _) t _ => RespQ B t
  | _, _, .spair _ x => RespQ B x
  | _, _, .scase s ks => RespQ B s ∧ ∀ j, RespQ B (ks j)
  | _, _, .fcase (f := f) i ks => (∀ j j', B f j j' → j = j') ∧ RespQ B i ∧ ∀ j, RespQ B (ks j)

section Fundamental

variable {B : BRel}

/-- A left fold at related step functions, lists and accumulators gives trees related by
`LiftQ`. -/
theorem foldT_liftQ {a c : Ty} {g g' : Val (.arr (.prod c a) c)} (hg : relQ B _ g g')
    {l l' : List (Val a)} (hl : List.Forall₂ (relQ B a) l l') :
    ∀ {acc acc' : Val c}, relQ B c acc acc' →
      LiftQ B (relQ B c) (foldT CTree.tick g acc l) (foldT CTree.tick g' acc' l') := by
  induction hl with
  | nil => intro acc acc' h; exact .ret h
  | cons hx _ ih =>
    intro acc acc' h
    exact (LiftQ.tick (hg _ _ ⟨h, hx⟩)).bind fun _ _ hc => ih hc

/-- An iteration at related step functions and accumulators gives trees related by `LiftQ`. -/
theorem iterT_liftQ {c : Ty} {g g' : Val (.arr c c)} (hg : relQ B _ g g') (n : ℕ) :
    ∀ {acc acc' : Val c}, relQ B c acc acc' →
      LiftQ B (relQ B c) (iterT CTree.tick g acc n) (iterT CTree.tick g' acc' n) := by
  induction n with
  | zero => intro acc acc' h; exact .ret h
  | succ n ih =>
    intro acc acc' h
    exact (LiftQ.tick (hg _ _ h)).bind fun _ _ hc => ih hc

/-- Tabulations over `Fin n` of related trees are related pointwise. -/
theorem tabFin_liftQ {X Y : Type} : ∀ (n : ℕ) {Q : Fin n → X → Y → Prop} {g : Fin n → CTree X}
    {g' : Fin n → CTree Y}, (∀ i, LiftQ B (Q i) (g i) (g' i)) →
      LiftQ B (fun h h' => ∀ i, Q i (h i) (h' i)) (tabFin n g) (tabFin n g')
  | 0, _, _, _, _ => .ret fun i => i.elim0
  | n + 1, Q, _, _, hg => (hg 0).bind fun _ _ hx =>
      (tabFin_liftQ n (Q := fun i => Q i.succ) fun i => hg i.succ).bind
      fun _ _ hh => .ret fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hx
        · simpa using hh j

/-- Tabulations over `Fin q → r.den` of related trees are related pointwise. -/
theorem tabTab_liftQ (r : FTy) (tr : ∀ {Y : Type}, (r.den → CTree Y) → CTree (r.den → Y))
    (htr : ∀ {X Y : Type} {Q : r.den → X → Y → Prop} {g : r.den → CTree X}
      {g' : r.den → CTree Y}, (∀ a, LiftQ B (Q a) (g a) (g' a)) →
        LiftQ B (fun h h' => ∀ a, Q a (h a) (h' a)) (tr g) (tr g'))
    {X Y : Type} : ∀ (q : ℕ) {Q : (Fin q → r.den) → X → Y → Prop}
      {g : (Fin q → r.den) → CTree X} {g' : (Fin q → r.den) → CTree Y},
      (∀ v, LiftQ B (Q v) (g v) (g' v)) →
      LiftQ B (fun h h' => ∀ v, Q v (h v) (h' v)) (tabTab r tr q g) (tabTab r tr q g')
  | 0, _, _, _, hg => (hg Fin.elim0).bind fun _ _ hx => .ret fun v => by
      have hv : v = Fin.elim0 := funext fun i => i.elim0
      subst hv
      exact hx
  | q + 1, Q, _, _, hg =>
    (htr (Q := fun a T T' => ∀ h, Q (Fin.cons a h) (T h) (T' h)) fun a =>
      tabTab_liftQ r tr htr q (Q := fun h => Q (Fin.cons a h)) fun _ => hg _).bind fun _ _ hT =>
      .ret fun v => by
        have hv : Q (Fin.cons (v 0) (Fin.tail v)) _ _ := hT (v 0) (Fin.tail v)
        rwa [Fin.cons_self_tail] at hv

/-- Tabulations of trees related by `LiftQ` are related pointwise. -/
theorem tabT_liftQ : ∀ (f : FTy) {X Y : Type} {Q : f.den → X → Y → Prop} {g : f.den → CTree X}
    {g' : f.den → CTree Y}, (∀ j, LiftQ B (Q j) (g j) (g' j)) →
      LiftQ B (fun h h' => ∀ j, Q j (h j) (h' j)) (tabT f g) (tabT f g')
  | .unit, _, _, _, _, _, hg => (hg ()).bind fun _ _ hx => .ret fun _ => hx
  | .bool, _, _, _, _, _, hg => (hg false).bind fun _ _ hx => (hg true).bind fun _ _ hy =>
      .ret fun b => by
        cases b with
        | false => exact hx
        | true => exact hy
  | .word w, _, _, Q, _, _, hg =>
    (tabFin_liftQ (2 ^ w) (Q := fun i => Q (BitVec.ofFin i)) fun _ => hg _).bind fun _ _ hh =>
      .ret fun v => hh v.toFin
  | .fin n, _, _, _, _, _, hg => tabFin_liftQ (n + 1) hg
  | .tab q r, _, _, _, _, _, hg =>
    tabTab_liftQ r (fun g' => tabT r g') (fun h => tabT_liftQ r h) q hg

/-- Dependent tabulations of trees related by `LiftQ` are related pointwise. -/
theorem tabDep_liftQ (f : FTy) {X Y : f.den → Type} {Q : (j : f.den) → X j → Y j → Prop}
    {d : (j : f.den) → X j} {d' : (j : f.den) → Y j} {g : (j : f.den) → CTree (X j)}
    {g' : (j : f.den) → CTree (Y j)} (hg : ∀ j, LiftQ B (Q j) (g j) (g' j)) :
    LiftQ B (fun h h' => ∀ j, Q j (h j) (h' j)) (tabDep f d g) (tabDep f d' g') := by
  refine (tabT_liftQ f (Q := fun j s s' => ∃ x y, s = ⟨j, x⟩ ∧ s' = ⟨j, y⟩ ∧ Q j x y)
    fun j => (hg j).bind fun x y hxy => .ret ⟨x, y, rfl, rfl, hxy⟩).bind fun h h' hh => ?_
  refine .ret fun j => ?_
  obtain ⟨x, y, hx, hy, hxy⟩ := hh j
  simp only [hx, hy, sigmaAt_mk]
  exact hxy

/-- A constructor at arguments related at a base relation builds related nodes. -/
theorem conAt_relQ {X : Ty} {Q : Val X → Val X → Prop} : ∀ (S : Sig)
    (mk mk' : (a : (Sig.den S).A) → ((Sig.den S).B a → Val X) → Val X),
    (∀ (c : S.Ctor) (x y : S.Fld c) (k k' : S.Pos c → Val X), fldRelQ B S c x y →
      (∀ p, relQ B X (k p) (k' p)) → Q (mk ⟨c, x⟩ k) (mk' ⟨c, y⟩ k')) →
    ∀ {u v : Val (S.conTy X)}, relQ B (S.conTy X) u v → Q (conAt S mk u) (conAt S mk' v)
  | .base _, _, _, hmk, _, _, huv => hmk () _ _ _ _ huv fun p => p.elim
  | .ext S a none, mk, mk', hmk, u, v, huv => by
    have h' : Sum.LiftRel (relQ B (S.conTy X)) (relQ B a) u v := huv
    cases h' with
    | inl h =>
      exact conAt_relQ S (fun a k => mk ⟨.inl a.1, a.2⟩ k) (fun a k => mk' ⟨.inl a.1, a.2⟩ k)
        (fun c x y k k' hxy hk => hmk (.inl c) x y k k' hxy hk) h
    | inr h => exact hmk (.inr ()) _ _ _ _ h fun p => p.elim
  | .ext S a (some f), mk, mk', hmk, u, v, huv => by
    have h' : Sum.LiftRel (relQ B (S.conTy X)) (relQ B (.prod a (.pi f fun _ => X)))
      u v := huv
    cases h' with
    | inl h =>
      exact conAt_relQ S (fun a k => mk ⟨.inl a.1, a.2⟩ k) (fun a k => mk' ⟨.inl a.1, a.2⟩ k)
        (fun c x y k k' hxy hk => hmk (.inl c) x y k k' hxy hk) h
    | inr h => exact hmk (.inr ()) _ _ _ _ h.1 h.2

/-- A step of an eliminator at related step functions, fields, children and recursive results
gives trees related by `LiftQ`. -/
theorem stepAt_liftQ {X c : Ty} : ∀ (S : Sig), S.PosEq B → ∀ {g g' : Val (S.stepsTy X c)},
    relQ B _ g g' → ∀ {c₀ : S.Ctor} {x y : S.Fld c₀}, fldRelQ B S c₀ x y →
    ∀ {kids kids' : S.Pos c₀ → Val X}, (∀ p, relQ B X (kids p) (kids' p)) →
    ∀ {rec rec' : S.Pos c₀ → CTree (Val c)}, (∀ j, LiftQ B (relQ B c) (rec j) (rec' j)) →
      LiftQ B (relQ B c) (stepAt S g ⟨c₀, x⟩ kids rec) (stepAt S g' ⟨c₀, y⟩ kids' rec')
  | .base _, _, _, _, hg, _, _, _, hxy, _, _, _, _, _, _ => hg _ _ hxy
  | .ext S _ none, hS, _, _, hg, .inl _, _, _, hxy, _, _, hk, _, _, hr =>
    stepAt_liftQ S hS hg.1 (c₀ := _) hxy hk hr
  | .ext S _ (some _), hS, _, _, hg, .inl _, _, _, hxy, _, _, hk, _, _, hr =>
    stepAt_liftQ S hS.2 hg.1 (c₀ := _) hxy hk hr
  | .ext _ _ none, _, _, _, hg, .inr _, _, _, hxy, _, _, _, _, _, _ => hg.2 _ _ hxy
  | .ext _ _ (some _), hS, _, _, hg, .inr _, _, _, hxy, _, _, hk, _, _, hr =>
    hg.2 _ _ ⟨hxy, hk, fun j j' hj => by obtain rfl := hS.1 j j' hj; exact hr j⟩

/-- The eliminator of `mu S` at related step functions and values gives trees related by
`LiftQ`, when the recursive positions of `S` are discrete. -/
theorem foldW_liftQ {S : Sig} (hS : S.PosEq B) {c : Ty} {g g' : Val (S.stepsTy (.mu S) c)}
    (hg : relQ B _ g g') {w w' : Val (.mu S)} (hw : relQ B (.mu S) w w') :
    LiftQ B (relQ B c) (foldW g w) (foldW g' w') := by
  change Container.WLift (P := S.Pos) (fldRelQ B S) w w' at hw
  induction hw with
  | mk hxy hk ih => exact stepAt_liftQ (X := .mu S) S hS hg hxy hk ih

/-- A constructor of an indexed signature at related arguments builds related nodes. -/
theorem conAtI_relQ {f : FTy} {X : f.den → Ty} {T : Type} {Q : T → T → Prop} : ∀ (S : ISig f)
    (mk mk' : (a : (c : S.Ctor) × S.Fld c) → ((p : S.Pos a.1) → Val (X (S.nx a.1 p))) → T),
    (∀ (c : S.Ctor) (x y : S.Fld c) (k k' : (p : S.Pos c) → Val (X (S.nx c p))),
      ifldRelQ B S c x y → (∀ p, relQ B _ (k p) (k' p)) →
        Q (mk ⟨c, x⟩ k) (mk' ⟨c, y⟩ k')) →
    ∀ {u v : Val (S.conTy X)}, relQ B (S.conTy X) u v → Q (conAtI S mk u) (conAtI S mk' v)
  | .base _, _, _, hmk, _, _, huv => hmk () _ _ _ _ huv fun p => p.elim
  | .ext S a none nx, mk, mk', hmk, u, v, huv => by
    have h' : Sum.LiftRel (relQ B (S.conTy X)) (relQ B a) u v := huv
    cases h' with
    | inl h =>
      exact conAtI_relQ S (fun a k => mk ⟨.inl a.1, a.2⟩ k) (fun a k => mk' ⟨.inl a.1, a.2⟩ k)
        (fun c x y k k' hxy hk => hmk (.inl c) x y k k' hxy hk) h
    | inr h => exact hmk (.inr ()) _ _ _ _ h fun p => p.elim
  | .ext S a (some g) nx, mk, mk', hmk, u, v, huv => by
    have h' : Sum.LiftRel (relQ B (S.conTy X))
        (relQ B (.prod a (.pi g fun p => X (nx p)))) u v := huv
    cases h' with
    | inl h =>
      exact conAtI_relQ S (fun a k => mk ⟨.inl a.1, a.2⟩ k) (fun a k => mk' ⟨.inl a.1, a.2⟩ k)
        (fun c x y k k' hxy hk => hmk (.inl c) x y k k' hxy hk) h
    | inr h => exact hmk (.inr ()) _ _ _ _ h.1 h.2

/-- A step of an eliminator of an indexed family at related step functions, fields, children
and recursive results gives trees related by `LiftQ`. -/
theorem stepAtI_liftQ {f : FTy} {X c : f.den → Ty} {r : Ty} : ∀ (S : ISig f)
    {g g' : Val (S.stepsTy X c r)}, relQ B _ g g' →
    ∀ {c₀ : S.Ctor} {x y : S.Fld c₀}, ifldRelQ B S c₀ x y →
    ∀ {kids kids' : (p : S.Pos c₀) → Val (X (S.nx c₀ p))},
      (∀ p, relQ B _ (kids p) (kids' p)) →
    ∀ {rec rec' : (p : S.Pos c₀) → CTree (Val (c (S.nx c₀ p)))},
      (∀ p, LiftQ B (relQ B _) (rec p) (rec' p)) →
      LiftQ B (relQ B r) (stepAtI S g ⟨c₀, x⟩ kids rec) (stepAtI S g' ⟨c₀, y⟩ kids' rec')
  | .base _, _, _, hg, _, _, _, hxy, _, _, _, _, _, _ => hg _ _ hxy
  | .ext S _ none _, _, _, hg, c₀, _, _, hxy, _, _, hk, _, _, hr => by
    cases c₀ with
    | inl c₀ => exact stepAtI_liftQ S hg.1 (c₀ := c₀) hxy hk hr
    | inr _ => exact hg.2 _ _ hxy
  | .ext S _ (some _) _, _, _, hg, c₀, _, _, hxy, _, _, hk, _, _, hr => by
    cases c₀ with
    | inl c₀ => exact stepAtI_liftQ S hg.1 (c₀ := c₀) hxy hk hr
    | inr _ => exact hg.2 _ _ ⟨hxy, hk, fun p _ _ _ => hr p⟩

/-- The eliminator of an indexed family at related step functions and values gives trees related
by `LiftQ`. -/
theorem foldIW_liftQ {f : FTy} {S : f.den → ISig f} {c : f.den → Ty}
    {g g' : (j : f.den) → Val ((S j).stepsTy (fun j' => .imu f S j') c (c j))}
    (hg : relQ B (.pi f fun j => (S j).stepsTy (fun j' => .imu f S j') c (c j)) g g')
    {i : f.den} {w w' : Val (.imu f S i)} (hw : relQ B (.imu f S i) w w') :
    LiftQ B (relQ B (c i)) (foldIW g w) (foldIW g' w') := by
  change Container.IWLift (C := fun j => (S j).Ctor) (P := fun j c => (S j).Pos c)
    (nx := fun j c p => (S j).nx c p) (fun j c x y => ifldRelQ B (S j) c x y) w w' at hw
  induction hw with
  | mk hxy hk ih => exact stepAtI_liftQ (S _) (hg _) hxy hk ih


end Fundamental

/-- The abstraction theorem for `LiftQ`: in environments related by `relQ` at a base relation that
the term respects, the evaluator gives trees related by `LiftQ` at the relation of the type. -/
theorem eval_liftQ {B : BRel} {Γ : List Ty} {τ : Ty} (t : Tm Γ τ) (ht : RespQ B t)
    {ρ δ : Env Γ} (h : EnvRelQ B ρ δ) : LiftQ B (relQ B τ) (t.eval ρ) (t.eval δ) := by
  revert ht ρ δ h
  induction t with
  | var x => intro _ ρ δ h; exact .ret (h _ x)
  | lam b ih => intro ht ρ δ h; exact .ret fun u v huv => ih ht (h.cons huv)
  | app f x ihf ihx =>
    intro ht ρ δ h
    exact (ihf ht.1 h).bind fun g g' hg => (ihx ht.2 h).bind fun u v huv => .tick (hg u v huv)
  | letE e b ihe ihb =>
    intro ht ρ δ h; exact (ihe ht.1 h).bind fun u v huv => .tick (ihb ht.2 (h.cons huv))
  | seq e b ihe ihb => intro ht ρ δ h; exact (ihe ht.1 h).bind fun _ _ _ => .tick (ihb ht.2 h)
  | natLit n => intro _ ρ δ h; exact .ret rfl
  | lit f v => intro ht ρ δ h; exact .ret ht
  | prim p x ih =>
    intro ht ρ δ h
    refine (ih ht.2 h).bind fun u v huv => ?_
    obtain ⟨hr, hc⟩ := ht.1 u v ((relQ_iff_relB_of_FO B _ p.fo.1 u v).1 huv)
    change LiftQ B _ (stepN CTree.tick (p.cost u) (.ret (p.apply u)))
      (stepN CTree.tick (p.cost v) (.ret (p.apply v)))
    rw [hc]
    exact stepN_liftQ (.ret ((relQ_iff_relB_of_FO B _ p.fo.2 _ _).2 hr)) _
  | pair x y ihx ihy =>
    intro ht ρ δ h
    exact (ihx ht.1 h).bind fun u u' hu => (ihy ht.2 h).bind fun v v' hv => .ret ⟨hu, hv⟩
  | fst p ih => intro ht ρ δ h; exact (ih ht h).bind fun u v huv => .ret huv.1
  | snd p ih => intro ht ρ δ h; exact (ih ht h).bind fun u v huv => .ret huv.2
  | inl x ih => intro ht ρ δ h; exact (ih ht h).bind fun u v huv => .ret (Sum.LiftRel.inl huv)
  | inr x ih => intro ht ρ δ h; exact (ih ht h).bind fun u v huv => .ret (Sum.LiftRel.inr huv)
  | case s l r ihs ihl ihr =>
    intro ht ρ δ h
    refine (ihs ht.1 h).bind fun u v huv => .tick ?_
    cases huv with
    | inl hx => exact ihl ht.2.1 (h.cons hx)
    | inr hy => exact ihr ht.2.2 (h.cons hy)
  | ite c t e ihc iht ihe =>
    intro ht ρ δ h
    refine (ihc ht.2.1 h).bind fun u v huv => ?_
    obtain rfl := ht.1 u v huv
    cases u
    · exact .tick (ihe ht.2.2.2 h)
    · exact .tick (iht ht.2.2.1 h)
  | nil => intro _ ρ δ h; exact .ret List.Forall₂.nil
  | cons x xs ihx ihxs =>
    intro ht ρ δ h
    exact (ihx ht.1 h).bind fun u v huv =>
      (ihxs ht.2 h).bind fun l l' hl => .ret (List.Forall₂.cons huv hl)
  | lcase xs n c ihxs ihn ihc =>
    intro ht ρ δ h
    refine (ihxs ht.1 h).bind fun l l' hl => .tick ?_
    cases hl with
    | nil => exact ihn ht.2.1 h
    | cons hx hxs => exact ihc ht.2.2 ((h.cons (τ := .list _) hxs).cons hx)
  | foldl f i xs ihf ihi ihxs =>
    intro ht ρ δ h
    exact (ihf ht.1 h).bind fun g g' hg => (ihi ht.2.1 h).bind fun a a' ha =>
      (ihxs ht.2.2 h).bind fun l l' hl => foldT_liftQ hg hl ha
  | iter n f i ihn ihf ihi =>
    intro ht ρ δ h
    refine (ihn ht.1 h).bind fun k k' hk => ?_
    change k = k' at hk
    subst hk
    exact (ihf ht.2.1 h).bind fun g g' hg => (ihi ht.2.2 h).bind fun a a' ha =>
      iterT_liftQ hg k ha
  | sample f => intro ht ρ δ h; exact .sample f fun x => .ret (ht x)
  | get n f => intro ht ρ δ h; exact .get n f fun x => .ret (ht x)
  | set n f x ih =>
    intro ht ρ δ h
    refine (ih ht.2.2 h).bind fun u v huv => ?_
    obtain rfl := ht.1 u v huv
    exact .set n f u (.ret ht.2.1)
  | query d r x ih =>
    intro ht ρ δ h
    exact (ih ht h).bind fun u v huv => .query d r huv fun y y' hy => .ret hy
  | fail => intro _ ρ δ h; exact .fail
  | @con _ S x ih =>
    intro ht ρ δ h
    exact (ih ht h).bind fun u v huv => .ret (conAt_relQ (Q := relQ B (.mu S)) S _ _
      (fun _ _ _ _ _ hxy hk => Container.WLift.mk hxy hk) huv)
  | @fold _ S c g x ihg ihx =>
    intro ht ρ δ h
    exact (ihg ht.2.1 h).bind fun gv gv' hg => (ihx ht.2.2 h).bind fun w w' hw =>
      .tick (foldW_liftQ ht.1 hg hw)
  | @icon _ f S i x ih =>
    intro ht ρ δ h
    exact (ih ht h).bind fun u v huv => .ret (conAtI_relQ (X := fun j => .imu f S j)
      (Q := relQ B (.imu f S i)) (S i)
      (fun a k => (Container.IPW.mk i a k : Val (.imu f S i)))
      (fun a k => (Container.IPW.mk i a k : Val (.imu f S i)))
      (fun _ _ _ _ _ hxy hk => Container.IWLift.mk (C := fun j => (S j).Ctor)
        (P := fun j c => (S j).Pos c) (nx := fun j c p => (S j).nx c p)
        (R := fun j c x y => ifldRelQ B (S j) c x y) hxy hk)
      huv)
  | @ifold _ f S c i g x ihg ihx =>
    intro ht ρ δ h
    exact (ihg ht.1 h).bind fun gv gv' hg => (ihx ht.2 h).bind fun w w' hw =>
      .tick (foldIW_liftQ hg hw)
  | @ptab _ f B' ts ih =>
    intro ht ρ δ h
    exact tabDep_liftQ f fun j => ih j (ht j) h
  | papp t j ih => intro ht ρ δ h; exact (ih ht h).bind fun u v huv => .ret (huv j)
  | spair j x ih => intro ht ρ δ h; exact (ih ht h).bind fun u v huv => .ret ⟨rfl, huv⟩
  | @scase _ f B' c s ks ihs ihks =>
    intro ht ρ δ h
    refine (ihs ht.1 h).bind fun u v huv => ?_
    change (j : f.den) × Val (B' j) at u v
    obtain ⟨i, x⟩ := u
    obtain ⟨j, y⟩ := v
    change ∃ e : i = j, relQ B (B' j) (e ▸ x) y at huv
    obtain ⟨rfl, hxy⟩ := huv
    exact .tick (ihks i (ht.2 i) (h.cons hxy))
  | fcase i ks ihi ihks =>
    intro ht ρ δ h
    refine (ihi ht.2.1 h).bind fun u v huv => ?_
    obtain rfl := ht.1 u v huv
    exact .tick (ihks u (ht.2.2 u) h)

/-! ## Independence of the message -/

/-- A simulator with a variable of a secret message type in front of a public context, which
respects the relation of the secret types, gives at any two messages trees with the same nodes
and related leaves, at equal cost. -/
theorem message_free {Sec : FTy → Prop} {s : FTy} (hs : Sec s) {Γ : List Ty} {τ : Ty}
    (t : Tm (.base s :: Γ) τ) (ht : t.RespB (BRel.secret Sec)) (hΓ : ∀ σ ∈ Γ, σ.Pub Sec)
    (ρ : Env Γ) (k k' : s.den) :
    CTree.Lift (Ty.relB (BRel.secret Sec) τ) (t.eval (ρ.cons (τ := .base s) k))
        (t.eval (ρ.cons (τ := .base s) k')) ∧
      (t.eval (ρ.cons (τ := .base s) k)).cost = (t.eval (ρ.cons (τ := .base s) k')).cost :=
  t.abstraction_cost ht ((EnvRelB.refl_of_pub hΓ ρ).cons (Or.inl hs))

/-- An environment of a public context is related to itself by `relQ` at the relation of the
secret types. -/
theorem EnvRelQ.refl_of_pub {Sec : FTy → Prop} {Γ : List Ty} (hΓ : ∀ σ ∈ Γ, σ.Pub Sec)
    (ρ : Env Γ) : EnvRelQ (BRel.secret Sec) ρ ρ := by
  have hfo : ∀ τ : Ty, τ.Pub Sec → τ.FO := by
    intro τ hτ
    induction hτ <;> simp_all [Ty.FO]
  intro σ x
  have hp := hΓ σ x.mem
  exact (relQ_iff_relB_of_FO _ σ (hfo σ hp) _ _).2 ((hp.relB_iff _ _).2 rfl)

/-- The relation of the secret types is total in both directions. -/
theorem secret_total (Sec : FTy → Prop) (f : FTy) (y : f.den) :
    ∃ y', BRel.secret Sec f y y' :=
  ⟨y, Or.inr rfl⟩

/-- A simulator that may send secret values to an ideal functionality and receive secret answers
gives at any two messages trees related by `LiftQ` at the relation of the secret types, at equal
cost: the two transcripts differ only in the secret parts of the questions and answers. -/
theorem message_freeQ {Sec : FTy → Prop} {s : FTy} (hs : Sec s) {Γ : List Ty} {τ : Ty}
    (t : Tm (.base s :: Γ) τ) (ht : RespQ (BRel.secret Sec) t) (hΓ : ∀ σ ∈ Γ, σ.Pub Sec)
    (ρ : Env Γ) (k k' : s.den) :
    LiftQ (BRel.secret Sec) (relQ (BRel.secret Sec) τ) (t.eval (ρ.cons (τ := .base s) k))
        (t.eval (ρ.cons (τ := .base s) k')) ∧
      (t.eval (ρ.cons (τ := .base s) k)).cost = (t.eval (ρ.cons (τ := .base s) k')).cost := by
  have hρ : EnvRelQ (BRel.secret Sec) (ρ.cons (τ := .base s) k) (ρ.cons (τ := .base s) k') :=
    (EnvRelQ.refl_of_pub hΓ ρ).cons (τ := .base s) (Or.inl hs)
  have h := eval_liftQ t ht hρ
  exact ⟨h, h.cost_eq (secret_total Sec) (fun f y => ⟨y, Or.inr rfl⟩)⟩

/-! ## Runs against two oracles with related answers -/

/-- A relational invariant for two oracles and a family `B p` of base relations. The invariant
`Φ w` is indexed by the set `w` of the parameters that are consistent with the answers given so
far. A query at questions related for every parameter of `w` gives answers related for every
parameter of a subset `w'` of `w`, and `Φ w'` holds afterwards. -/
structure FamInv {P : Type} (B : P → BRel) (Φ : Set P → RPre) (O O' : CTree.Oracle) : Prop where
  /-- The invariant holds only at a set with an element. -/
  nonempty : ∀ (w : Set P) (h₁ h₂ : Heap), Φ w h₁ h₂ → w.Nonempty
  /-- The answers at related questions are related on a subset, and the invariant is kept
  there. -/
  query : ∀ (w : Set P) (d r : FTy) (x x' : d.den), (∀ p ∈ w, B p d x x') →
    rHoare (Φ w) (O d r x) (O' d r x')
      (fun a h₁ b h₂ => ∃ w', w' ⊆ w ∧ Φ w' h₁ h₂ ∧ ∀ p ∈ w', B p r a b)
  /-- The two heaps agree at the locations of D. -/
  get : ∀ (w : Set P) (n : ℕ) (f : FTy) (h₁ h₂ : Heap), Φ w h₁ h₂ →
    h₁.get (f.loc n) = h₂.get (f.loc n)
  /-- Equal writes at the locations of D keep the invariant. -/
  set : ∀ (w : Set P) (n : ℕ) (f : FTy) (v : f.den) (h₁ h₂ : Heap), Φ w h₁ h₂ →
    Φ w (h₁.set (f.loc n) v) (h₂.set (f.loc n) v)

/-- A judgment holds when it holds under each pair of heaps that meets its precondition. -/
theorem rHoare_of_pre {α β : Type} {Φ : RPre} {c₁ : SPComp α} {c₂ : SPComp β} {Ψ : RPost α β}
    (h : ∀ h₁ h₂, Φ h₁ h₂ → rHoare Φ c₁ c₂ Ψ) : rHoare Φ c₁ c₂ Ψ :=
  fun h₁ h₂ hp => h h₁ h₂ hp h₁ h₂ hp

/-- The adversary rule for `LiftQ` at a family of base relations: two trees related by `LiftQ`
at every parameter of `w`, run against two oracles with a relational invariant of the family,
are coupled, and the results are related at every parameter of the remaining set. -/
theorem LiftQ.run_rHoare_fam {P : Type} {B : P → BRel} {Φ : Set P → RPre} {O O' : CTree.Oracle}
    (hI : FamInv B Φ O O') {α β : Type} {R : P → α → β → Prop} {t : CTree α} {m : CTree β}
    (w : Set P) (h : ∀ p ∈ w, LiftQ (B p) (R p) t m) :
    rHoare (Φ w) (t.run O) (m.run O')
      (fun a h₁ b h₂ => ∃ w', w' ⊆ w ∧ Φ w' h₁ h₂ ∧ ∀ p ∈ w', R p a b) := by
  induction t generalizing m w with
  | ret a =>
    refine rHoare_of_pre fun h₁ h₂ hΦ => ?_
    obtain ⟨p₀, hp₀⟩ := hI.nonempty w h₁ h₂ hΦ
    obtain ⟨b, rfl⟩ : ∃ b, m = .ret b := by cases h p₀ hp₀; exact ⟨_, rfl⟩
    have hR : ∀ p ∈ w, R p a b := fun p hp => by cases h p hp with | ret hab => exact hab
    exact rHoare_ret fun _ _ hΦ' => ⟨w, subset_rfl, hΦ', hR⟩
  | tick t ih =>
    refine rHoare_of_pre fun h₁ h₂ hΦ => ?_
    obtain ⟨p₀, hp₀⟩ := hI.nonempty w h₁ h₂ hΦ
    obtain ⟨m', rfl⟩ : ∃ m', m = .tick m' := by cases h p₀ hp₀; exact ⟨_, rfl⟩
    exact ih (m := m') w fun p hp => by cases h p hp with | tick h' => exact h'
  | sample f k ih =>
    refine rHoare_of_pre fun h₁ h₂ hΦ => ?_
    obtain ⟨p₀, hp₀⟩ := hI.nonempty w h₁ h₂ hΦ
    obtain ⟨k', rfl⟩ : ∃ k', m = .sample f k' := by cases h p₀ hp₀; exact ⟨_, rfl⟩
    have hk : ∀ x, ∀ p ∈ w, LiftQ (B p) (R p) (k x) (k' x) := fun x p hp => by
      cases h p hp with | sample _ h' => exact h' x
    exact rHoare_bind (rHoare_sample_same f.den) (fun a b => OracleFree.rHoare_pre_eq fun hab => by
      subst hab; exact ih a (m := k' a) w (hk a))
  | get n f k ih =>
    refine rHoare_of_pre fun h₁ h₂ hΦ => ?_
    obtain ⟨p₀, hp₀⟩ := hI.nonempty w h₁ h₂ hΦ
    obtain ⟨k', rfl⟩ : ∃ k', m = .get n f k' := by cases h p₀ hp₀; exact ⟨_, rfl⟩
    have hk : ∀ x, ∀ p ∈ w, LiftQ (B p) (R p) (k x) (k' x) := fun x p hp => by
      cases h p hp with | get _ _ h' => exact h' x
    exact rHoare_bind (rHoare_get_sync (f.loc n) (hI.get w n f)) (fun a b =>
      OracleFree.rHoare_pre_eq fun hab => by subst hab; exact ih a (m := k' a) w (hk a))
  | set n f v k ih =>
    refine rHoare_of_pre fun h₁ h₂ hΦ => ?_
    obtain ⟨p₀, hp₀⟩ := hI.nonempty w h₁ h₂ hΦ
    obtain ⟨k', rfl⟩ : ∃ k', m = .set n f v k' := by cases h p₀ hp₀; exact ⟨_, rfl⟩
    have hk : ∀ p ∈ w, LiftQ (B p) (R p) k k' := fun p hp => by
      cases h p hp with | set _ _ _ h' => exact h'
    exact rHoare_bind (rHoare_set_sync (f.loc n) v (hI.set w n f v)) fun _ _ => ih (m := k') w hk
  | query d r x k ih =>
    refine rHoare_of_pre fun h₁ h₂ hΦ => ?_
    obtain ⟨p₀, hp₀⟩ := hI.nonempty w h₁ h₂ hΦ
    obtain ⟨x', k', rfl⟩ : ∃ x' k', m = .query d r x' k' := by
      cases h p₀ hp₀; exact ⟨_, _, rfl⟩
    have hx : ∀ p ∈ w, B p d x x' := fun p hp => by
      cases h p hp with | query _ _ hx _ => exact hx
    have hk : ∀ p ∈ w, ∀ y y', B p r y y' → LiftQ (B p) (R p) (k y) (k' y') := fun p hp => by
      cases h p hp with | query _ _ _ h' => exact h'
    refine rHoare_bind (hI.query w d r x x' hx) fun a b => ?_
    intro h₁' h₂' hpre
    obtain ⟨w', hw', hΦ', hB⟩ := hpre
    have H : rHoare (Φ w') ((k a).run O) ((k' b).run O')
        (fun a h₁ b h₂ => ∃ w'', w'' ⊆ w ∧ Φ w'' h₁ h₂ ∧ ∀ p ∈ w'', R p a b) :=
      rHoare_mono_post (ih a (m := k' b) w' fun p hp => hk p (hw' hp) a b (hB p hp))
        fun _ _ _ _ ⟨w'', hw'', hΦ'', hR⟩ => ⟨w'', hw''.trans hw', hΦ'', hR⟩
    exact H h₁' h₂' hΦ'
  | fail =>
    refine rHoare_of_pre fun h₁ h₂ hΦ => ?_
    obtain ⟨p₀, hp₀⟩ := hI.nonempty w h₁ h₂ hΦ
    obtain rfl : m = .fail := by cases h p₀ hp₀; rfl
    exact rHoare_fail

/-! ## Runs that touch a given set of locations -/

/-- A tree touches only the locations of `L`: every read node and every write node of the tree,
after any samples, reads and answers, is at a location of `L`. -/
inductive LocsIn (L : Set Location) {α : Type} : CTree α → Prop where
  | ret (a : α) : LocsIn L (.ret a)
  | tick {t : CTree α} : LocsIn L t → LocsIn L (.tick t)
  | sample (f : FTy) {k : f.den → CTree α} : (∀ x, LocsIn L (k x)) → LocsIn L (.sample f k)
  | get (n : ℕ) (f : FTy) {k : f.den → CTree α} : f.loc n ∈ L → (∀ x, LocsIn L (k x)) →
      LocsIn L (.get n f k)
  | set (n : ℕ) (f : FTy) (v : f.den) {k : CTree α} : f.loc n ∈ L → LocsIn L k →
      LocsIn L (.set n f v k)
  | query (d r : FTy) (x : d.den) {k : r.den → CTree α} : (∀ y, LocsIn L (k y)) →
      LocsIn L (.query d r x k)
  | fail : LocsIn L .fail

/-- Every tree touches only locations of the set of all locations. -/
theorem LocsIn.univ {α : Type} (t : CTree α) : LocsIn Set.univ t := by
  induction t with
  | ret a => exact .ret a
  | tick _ ih => exact .tick ih
  | sample f _ ih => exact .sample f ih
  | get n f _ ih => exact .get n f (Set.mem_univ _) ih
  | set n f v _ ih => exact .set n f v (Set.mem_univ _) ih
  | query d r x _ ih => exact .query d r x ih
  | fail => exact .fail

/-- The trees that touch only locations of `L` are closed under `bind`. -/
theorem LocsIn.bind {L : Set Location} {α β : Type} {t : CTree α} (ht : LocsIn L t)
    {g : α → CTree β} (hg : ∀ a, LocsIn L (g a)) : LocsIn L (t.bind g) := by
  induction ht with
  | ret a => exact hg a
  | tick _ ih => exact .tick ih
  | sample f _ ih => exact .sample f ih
  | get n f hn _ ih => exact .get n f hn ih
  | set n f v hn _ ih => exact .set n f v hn ih
  | query d r x _ ih => exact .query d r x ih
  | fail => exact .fail

/-- The location discipline passes along `LiftQ` from the right tree to the left tree, when every
answer on the left has a related answer on the right. -/
theorem LiftQ.locsIn_of_right {B : BRel} (hT : ∀ f (y : f.den), ∃ y', B f y y')
    {L : Set Location} {α β : Type} {R : α → β → Prop} {t : CTree α} {m : CTree β}
    (h : LiftQ B R t m) (hm : LocsIn L m) : LocsIn L t := by
  induction h with
  | ret _ => exact .ret _
  | tick _ ih => cases hm with | tick hm => exact .tick (ih hm)
  | sample f _ ih => cases hm with | sample _ hm => exact .sample f fun x => ih x (hm x)
  | get n f _ ih => cases hm with | get _ _ hn hm => exact .get n f hn fun x => ih x (hm x)
  | set n f v _ ih => cases hm with | set _ _ _ hn hm => exact .set n f v hn (ih hm)
  | query d r _ _ ih =>
    cases hm with
    | query _ _ _ hm =>
      exact .query d r _ fun y => (hT r y).elim fun y' hy => ih y y' hy (hm y')
  | fail => exact .fail

/-- The relational invariant `FamInv` restricted to a set `L` of locations: the two heaps agree
at the locations of `L`, and equal writes at the locations of `L` keep the invariant. The heaps
may differ elsewhere, for example at locations where an oracle keeps its own state. -/
structure FamInvL {P : Type} (B : P → BRel) (Φ : Set P → RPre) (L : Set Location)
    (O O' : CTree.Oracle) : Prop where
  /-- The invariant holds only at a set with an element. -/
  nonempty : ∀ (w : Set P) (h₁ h₂ : Heap), Φ w h₁ h₂ → w.Nonempty
  /-- The answers at related questions are related on a subset, and the invariant is kept
  there. -/
  query : ∀ (w : Set P) (d r : FTy) (x x' : d.den), (∀ p ∈ w, B p d x x') →
    rHoare (Φ w) (O d r x) (O' d r x')
      (fun a h₁ b h₂ => ∃ w', w' ⊆ w ∧ Φ w' h₁ h₂ ∧ ∀ p ∈ w', B p r a b)
  /-- The two heaps agree at the locations of `L`. -/
  get : ∀ (w : Set P) (n : ℕ) (f : FTy), f.loc n ∈ L → ∀ (h₁ h₂ : Heap), Φ w h₁ h₂ →
    h₁.get (f.loc n) = h₂.get (f.loc n)
  /-- Equal writes at the locations of `L` keep the invariant. -/
  set : ∀ (w : Set P) (n : ℕ) (f : FTy) (v : f.den), f.loc n ∈ L → ∀ (h₁ h₂ : Heap),
    Φ w h₁ h₂ → Φ w (h₁.set (f.loc n) v) (h₂.set (f.loc n) v)

/-- An invariant over all locations is an invariant over any set of locations. -/
theorem FamInv.toFamInvL {P : Type} {B : P → BRel} {Φ : Set P → RPre} {O O' : CTree.Oracle}
    (hI : FamInv B Φ O O') (L : Set Location) : FamInvL B Φ L O O' :=
  ⟨hI.nonempty, hI.query, fun w n f _ => hI.get w n f, fun w n f v _ => hI.set w n f v⟩

/-- The adversary rule `LiftQ.run_rHoare_fam` for an invariant restricted to the locations of
`L`: two trees related by `LiftQ` at every parameter of `w`, the left one touching only
locations of `L`, run against two oracles with a relational invariant of the family over `L`,
are coupled, and the results are related at every parameter of the remaining set. -/
theorem LiftQ.run_rHoare_famL {P : Type} {B : P → BRel} {Φ : Set P → RPre} {L : Set Location}
    {O O' : CTree.Oracle} (hI : FamInvL B Φ L O O') {α β : Type} {R : P → α → β → Prop}
    {t : CTree α} {m : CTree β} (w : Set P) (hL : LocsIn L t)
    (h : ∀ p ∈ w, LiftQ (B p) (R p) t m) :
    rHoare (Φ w) (t.run O) (m.run O')
      (fun a h₁ b h₂ => ∃ w', w' ⊆ w ∧ Φ w' h₁ h₂ ∧ ∀ p ∈ w', R p a b) := by
  induction t generalizing m w with
  | ret a =>
    refine rHoare_of_pre fun h₁ h₂ hΦ => ?_
    obtain ⟨p₀, hp₀⟩ := hI.nonempty w h₁ h₂ hΦ
    obtain ⟨b, rfl⟩ : ∃ b, m = .ret b := by cases h p₀ hp₀; exact ⟨_, rfl⟩
    have hR : ∀ p ∈ w, R p a b := fun p hp => by cases h p hp with | ret hab => exact hab
    exact rHoare_ret fun _ _ hΦ' => ⟨w, subset_rfl, hΦ', hR⟩
  | tick t ih =>
    refine rHoare_of_pre fun h₁ h₂ hΦ => ?_
    obtain ⟨p₀, hp₀⟩ := hI.nonempty w h₁ h₂ hΦ
    obtain ⟨m', rfl⟩ : ∃ m', m = .tick m' := by cases h p₀ hp₀; exact ⟨_, rfl⟩
    cases hL with | tick hL =>
    exact ih (m := m') w hL fun p hp => by cases h p hp with | tick h' => exact h'
  | sample f k ih =>
    refine rHoare_of_pre fun h₁ h₂ hΦ => ?_
    obtain ⟨p₀, hp₀⟩ := hI.nonempty w h₁ h₂ hΦ
    obtain ⟨k', rfl⟩ : ∃ k', m = .sample f k' := by cases h p₀ hp₀; exact ⟨_, rfl⟩
    have hk : ∀ x, ∀ p ∈ w, LiftQ (B p) (R p) (k x) (k' x) := fun x p hp => by
      cases h p hp with | sample _ h' => exact h' x
    cases hL with | sample _ hLk =>
    exact rHoare_bind (rHoare_sample_same f.den) (fun a b => OracleFree.rHoare_pre_eq fun hab => by
      subst hab; exact ih a (m := k' a) w (hLk a) (hk a))
  | get n f k ih =>
    refine rHoare_of_pre fun h₁ h₂ hΦ => ?_
    obtain ⟨p₀, hp₀⟩ := hI.nonempty w h₁ h₂ hΦ
    obtain ⟨k', rfl⟩ : ∃ k', m = .get n f k' := by cases h p₀ hp₀; exact ⟨_, rfl⟩
    have hk : ∀ x, ∀ p ∈ w, LiftQ (B p) (R p) (k x) (k' x) := fun x p hp => by
      cases h p hp with | get _ _ h' => exact h' x
    cases hL with | get _ _ hn hLk =>
    exact rHoare_bind (rHoare_get_sync (f.loc n) (hI.get w n f hn)) (fun a b =>
      OracleFree.rHoare_pre_eq fun hab => by subst hab; exact ih a (m := k' a) w (hLk a) (hk a))
  | set n f v k ih =>
    refine rHoare_of_pre fun h₁ h₂ hΦ => ?_
    obtain ⟨p₀, hp₀⟩ := hI.nonempty w h₁ h₂ hΦ
    obtain ⟨k', rfl⟩ : ∃ k', m = .set n f v k' := by cases h p₀ hp₀; exact ⟨_, rfl⟩
    have hk : ∀ p ∈ w, LiftQ (B p) (R p) k k' := fun p hp => by
      cases h p hp with | set _ _ _ h' => exact h'
    cases hL with | set _ _ _ hn hLk =>
    exact rHoare_bind (rHoare_set_sync (f.loc n) v (hI.set w n f v hn)) fun _ _ =>
      ih (m := k') w hLk hk
  | query d r x k ih =>
    refine rHoare_of_pre fun h₁ h₂ hΦ => ?_
    obtain ⟨p₀, hp₀⟩ := hI.nonempty w h₁ h₂ hΦ
    obtain ⟨x', k', rfl⟩ : ∃ x' k', m = .query d r x' k' := by
      cases h p₀ hp₀; exact ⟨_, _, rfl⟩
    have hx : ∀ p ∈ w, B p d x x' := fun p hp => by
      cases h p hp with | query _ _ hx _ => exact hx
    have hk : ∀ p ∈ w, ∀ y y', B p r y y' → LiftQ (B p) (R p) (k y) (k' y') := fun p hp => by
      cases h p hp with | query _ _ _ h' => exact h'
    cases hL with | query _ _ _ hLk =>
    refine rHoare_bind (hI.query w d r x x' hx) fun a b => ?_
    intro h₁' h₂' hpre
    obtain ⟨w', hw', hΦ', hB⟩ := hpre
    have H : rHoare (Φ w') ((k a).run O) ((k' b).run O')
        (fun a h₁ b h₂ => ∃ w'', w'' ⊆ w ∧ Φ w'' h₁ h₂ ∧ ∀ p ∈ w'', R p a b) :=
      rHoare_mono_post (ih a (m := k' b) w' (hLk a) fun p hp => hk p (hw' hp) a b (hB p hp))
        fun _ _ _ _ ⟨w'', hw'', hΦ'', hR⟩ => ⟨w'', hw''.trans hw', hΦ'', hR⟩
    exact H h₁' h₂' hΦ'
  | fail =>
    refine rHoare_of_pre fun h₁ h₂ hΦ => ?_
    obtain ⟨p₀, hp₀⟩ := hI.nonempty w h₁ h₂ hΦ
    obtain rfl : m = .fail := by cases h p₀ hp₀; rfl
    exact rHoare_fail

/-! ## The adaptive generic adversary is algebraic -/

section Adaptive

open GenericGroup AGMFree

variable {g s : FTy} {φ : g.den → g.den} {M M' : ModOps g.den s.den}

/-- The group operations of two representations are related by `relQ` at the graph of a
homomorphism. -/
theorem homEnv_relQ {N N' : GrpOps g.den} (hφ : N.IsHom N' φ) (c : OpCost) :
    EnvRelQ (homRel g φ) (homEnv g N c) (homEnv g N' c) := by
  intro τ x
  cases x with
  | here =>
    intro (u : g.den × g.den) (v : g.den × g.den) huv
    obtain ⟨h1, h2⟩ := huv
    have e1 : φ u.1 = v.1 := homRel_self.1 h1
    have e2 : φ u.2 = v.2 := homRel_self.1 h2
    exact stepN_liftQ (.ret (homRel_self.2 (show φ (N.mul u.1 u.2) = N'.mul v.1 v.2 by
      rw [hφ.map_mul, e1, e2]))) _
  | there x =>
    cases x with
    | here =>
      intro (u : g.den) (v : g.den) huv
      have e : φ u = v := homRel_self.1 huv
      exact stepN_liftQ (.ret (homRel_self.2 (show φ (N.inv u) = N'.inv v by
        rw [hφ.map_inv, e]))) _
    | there x =>
      cases x with
      | here => exact homRel_self.2 hφ.map_one
      | there x => cases x

/-- The operations with a scalar action of two representations are related by `relQ` at the graph
of a homomorphism, when the scalars are not the group. -/
theorem modEnv_relQ (hφ : M.IsHom M' φ) (hs : s ≠ g) (c : OpCost) (cs : ℕ) :
    EnvRelQ (homRel g φ) (modEnv g s M c cs) (modEnv g s M' c cs) := by
  refine EnvRelQ.cons (homEnv_relQ hφ.hom c) ?_
  intro (u : s.den × g.den) (v : s.den × g.den) huv
  obtain ⟨h1, h2⟩ := huv
  have e1 : u.1 = v.1 := (homRel_of_ne hs).1 h1
  have e2 : φ u.2 = v.2 := homRel_self.1 h2
  exact stepN_liftQ (.ret (homRel_self.2 (show φ (M.smul u.1 u.2) = M'.smul v.1 v.2 by
    rw [hφ.map_smul, e1, e2]))) _

/-- Every value has a related value at the graph of a map. -/
theorem homRel_total (f : FTy) (y : f.den) : ∃ y', homRel g φ f y y' := by
  by_cases hf : f = g
  · subst hf
    exact ⟨φ y, homRel_self.2 rfl⟩
  · exact ⟨y, (homRel_of_ne hf).2 rfl⟩

variable {X : Type} [CommGroup X] {N q : ℕ} {enc : X → Coeff N q} {dec : Coeff N q → X}

/-- The free theorem of an adaptive generic adversary. The adversary is a term over the group
operations and the scalar action whose group elements all arrive as answers of queries. Its tree
on the free module of formal sums and its tree on the group are related by `LiftQ` at the graph of
the combination of any `N + 1` elements `pk`: at related answers the continuations are related,
and the cost of the formal tree is at most the cost of the tree on the group. -/
theorem adaptive_free (hed : Function.LeftInverse dec enc) (hX : ∀ x : X, x ^ (q + 1) = 1)
    (c : OpCost) (cs : ℕ) {τ : Ty} (t : Tm (modCtx (coeffTy N q) (scalTy q)) τ)
    (ht : ∀ φ, RespQ (homRel (coeffTy N q) φ) t) (pk : Fin (N + 1) → X) :
    LiftQ (homRel (coeffTy N q) fun a => enc (comb pk a))
        (relQ (homRel (coeffTy N q) fun a => enc (comb pk a)) τ)
        (t.eval (modEnv (coeffTy N q) (scalTy q) (formalOps N q) c cs))
        (t.eval (modEnv (coeffTy N q) (scalTy q) (encOps enc dec q) c cs)) ∧
      (t.eval (modEnv (coeffTy N q) (scalTy q) (formalOps N q) c cs)).cost ≤
        (t.eval (modEnv (coeffTy N q) (scalTy q) (encOps enc dec q) c cs)).cost := by
  have h := eval_liftQ t (ht _)
    (modEnv_relQ (ev_isHom hed hX pk) (scalTy_ne_coeffTy N q) c cs)
  exact ⟨h, h.cost_le homRel_total⟩

/-- An adaptive generic adversary is algebraic. The formal run answers the queries by an oracle
`O` on formal sums, the run on the group by an oracle `O'`, and the two oracles keep an invariant
of the family of the graphs of the combinations: the answer of `O'` is the combination, by the
elements consistent with the answers so far, of the answer of `O`. Then the two runs are coupled,
and the output on the group is the combination of the formal output for every remaining choice of
the elements. -/
theorem agm_adaptive_of_generic (hed : Function.LeftInverse dec enc)
    (hX : ∀ x : X, x ^ (q + 1) = 1) (c : OpCost) (cs : ℕ)
    (t : Tm (modCtx (coeffTy N q) (scalTy q)) (el (coeffTy N q)))
    (ht : ∀ φ, RespQ (homRel (coeffTy N q) φ) t) {Φ : Set (Fin (N + 1) → X) → RPre}
    {O O' : CTree.Oracle}
    (hI : FamInv (fun pk => homRel (coeffTy N q) fun a => enc (comb pk a)) Φ O O')
    (w : Set (Fin (N + 1) → X)) :
    rHoare (Φ w) ((t.eval (modEnv (coeffTy N q) (scalTy q) (formalOps N q) c cs)).run O)
      ((t.eval (modEnv (coeffTy N q) (scalTy q) (encOps enc dec q) c cs)).run O')
      (fun a h₁ b h₂ => ∃ w', w' ⊆ w ∧ Φ w' h₁ h₂ ∧ ∀ pk ∈ w', enc (comb pk a) = b) := by
  have h := LiftQ.run_rHoare_fam hI (R := fun pk a b => enc (comb pk a) = b) w
    fun pk _ => (adaptive_free hed hX c cs t ht pk).1.mono fun _ _ hab => homRel_self.1 hab
  exact h

/-- The free theorem of an adaptive generic adversary with the location discipline: when the tree
on the group touches only locations of `L`, so does the tree on the free module of formal sums,
besides the conclusions of `adaptive_free`. -/
theorem adaptive_freeL (hed : Function.LeftInverse dec enc) (hX : ∀ x : X, x ^ (q + 1) = 1)
    (c : OpCost) (cs : ℕ) {τ : Ty} (t : Tm (modCtx (coeffTy N q) (scalTy q)) τ)
    (ht : ∀ φ, RespQ (homRel (coeffTy N q) φ) t) (pk : Fin (N + 1) → X) {L : Set Location}
    (hL : LocsIn L (t.eval (modEnv (coeffTy N q) (scalTy q) (encOps enc dec q) c cs))) :
    LiftQ (homRel (coeffTy N q) fun a => enc (comb pk a))
        (relQ (homRel (coeffTy N q) fun a => enc (comb pk a)) τ)
        (t.eval (modEnv (coeffTy N q) (scalTy q) (formalOps N q) c cs))
        (t.eval (modEnv (coeffTy N q) (scalTy q) (encOps enc dec q) c cs)) ∧
      (t.eval (modEnv (coeffTy N q) (scalTy q) (formalOps N q) c cs)).cost ≤
        (t.eval (modEnv (coeffTy N q) (scalTy q) (encOps enc dec q) c cs)).cost ∧
      LocsIn L (t.eval (modEnv (coeffTy N q) (scalTy q) (formalOps N q) c cs)) := by
  obtain ⟨h, hc⟩ := adaptive_free hed hX c cs t ht pk
  exact ⟨h, hc, h.locsIn_of_right homRel_total hL⟩

/-- An adaptive generic adversary is algebraic, for oracles whose invariant constrains only the
locations of `L` and an adversary whose tree on the group touches only locations of `L`. The two
runs are coupled, and the output on the group is the combination of the formal output for every
remaining choice of the elements. -/
theorem agm_adaptive_of_genericL (hed : Function.LeftInverse dec enc)
    (hX : ∀ x : X, x ^ (q + 1) = 1) (c : OpCost) (cs : ℕ)
    (t : Tm (modCtx (coeffTy N q) (scalTy q)) (el (coeffTy N q)))
    (ht : ∀ φ, RespQ (homRel (coeffTy N q) φ) t) {Φ : Set (Fin (N + 1) → X) → RPre}
    {L : Set Location} {O O' : CTree.Oracle}
    (hI : FamInvL (fun pk => homRel (coeffTy N q) fun a => enc (comb pk a)) Φ L O O')
    (hL : LocsIn L (t.eval (modEnv (coeffTy N q) (scalTy q) (encOps enc dec q) c cs)))
    (w : Set (Fin (N + 1) → X)) :
    rHoare (Φ w) ((t.eval (modEnv (coeffTy N q) (scalTy q) (formalOps N q) c cs)).run O)
      ((t.eval (modEnv (coeffTy N q) (scalTy q) (encOps enc dec q) c cs)).run O')
      (fun a h₁ b h₂ => ∃ w', w' ⊆ w ∧ Φ w' h₁ h₂ ∧ ∀ pk ∈ w', enc (comb pk a) = b) := by
  have hL' := (adaptive_freeL hed hX c cs t ht (fun _ => 1) hL).2.2
  exact LiftQ.run_rHoare_famL hI (R := fun pk a b => enc (comb pk a) = b) w hL'
    fun pk _ => (adaptive_free hed hX c cs t ht pk).1.mono fun _ _ hab => homRel_self.1 hab

end Adaptive

/-! ## Small runs -/

section Runs

/-- The secret type of the runs: the messages `Fin 3`. -/
def SecMsg : FTy → Prop := fun f => f = .fin 2

/-- A simulator that sends two fixed messages and ignores the secret message. -/
def twoMsg : Tm [.base (.fin 2)] (.base .bool) :=
  .seq (.query .bool .bool (.lit .bool true)) (.query .bool .bool (.lit .bool false))

/-- The two-message simulator respects the relation of the secret types. -/
theorem twoMsg_respB : twoMsg.RespB (BRel.secret SecMsg) := by
  simp only [twoMsg, Tm.RespB, BRel.secret, SecMsg, reduceCtorEq, false_or, imp_self, implies_true,
    or_true, true_and]
  exact ⟨rfl, rfl⟩

/-- The two-message simulator gives the same nodes at any two messages, at equal cost. -/
example (k k' : Fin 3) :
    CTree.Lift (Ty.relB (BRel.secret SecMsg) (.base .bool))
        (twoMsg.eval (Env.nil.cons (τ := .base (.fin 2)) k))
        (twoMsg.eval (Env.nil.cons (τ := .base (.fin 2)) k')) ∧
      (twoMsg.eval (Env.nil.cons (τ := .base (.fin 2)) k)).cost =
        (twoMsg.eval (Env.nil.cons (τ := .base (.fin 2)) k')).cost :=
  message_free (Sec := SecMsg) rfl twoMsg twoMsg_respB (by simp) Env.nil k k'

/-- A simulator that forwards the secret message to the ideal functionality and returns the
secret answer. -/
def fwdMsg : Tm [.base (.fin 2)] (.base (.fin 2)) :=
  .query (.fin 2) (.fin 2) (.var .here)

/-- The forwarding simulator respects the relation of the secret types in the sense of
`RespQ`. -/
theorem fwdMsg_respQ : RespQ (BRel.secret SecMsg) fwdMsg := by
  simp [fwdMsg, RespQ]

/-- The forwarding simulator does not respect the relation of the secret types in the sense of
`Tm.RespB`: its question is secret. -/
theorem fwdMsg_not_respB : ¬ fwdMsg.RespB (BRel.secret SecMsg) := by
  intro h
  have h01 : (0 : Fin 3) = 1 := h.1 (0 : Fin 3) (1 : Fin 3) (Or.inl rfl)
  simp at h01

/-- The trees of the forwarding simulator at two messages are related by `LiftQ`, by the
constructors. -/
example (k k' : Fin 3) :
    LiftQ (BRel.secret SecMsg) (BRel.secret SecMsg (.fin 2))
      (fwdMsg.eval (Env.nil.cons (τ := .base (.fin 2)) k))
      (fwdMsg.eval (Env.nil.cons (τ := .base (.fin 2)) k')) :=
  LiftQ.query (.fin 2) (.fin 2) (Or.inl rfl) fun _ _ h => LiftQ.ret h

/-- The same statement from the abstraction theorem for `LiftQ`, with equal cost. -/
example (k k' : Fin 3) :
    LiftQ (BRel.secret SecMsg) (relQ (BRel.secret SecMsg) (.base (.fin 2)))
        (fwdMsg.eval (Env.nil.cons (τ := .base (.fin 2)) k))
        (fwdMsg.eval (Env.nil.cons (τ := .base (.fin 2)) k')) ∧
      (fwdMsg.eval (Env.nil.cons (τ := .base (.fin 2)) k)).cost =
        (fwdMsg.eval (Env.nil.cons (τ := .base (.fin 2)) k')).cost :=
  message_freeQ (Sec := SecMsg) rfl fwdMsg fwdMsg_respQ (by simp) Env.nil k k'

end Runs

end QueryFree

end CatCrypt.Complexity.D
