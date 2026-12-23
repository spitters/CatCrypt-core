/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CostCoreK
public import CatCryptCore.Crypto.UCCostSys
public import CatCryptCore.Container.DNGraded
public import PolyFun.PFunctor.Comonoid
public import PolyFun.PFunctor.Dynamical.Basic
public import PolyFun.PFunctor.Lens.Composite
import all CatCryptCore.Core.SPTreeTimed
import all CatCryptCore.Core.SPTreeTimedOps

/-!
# Costed systems as comonoid machines: demand grades and step grades

A costed reactive system is a dynamical system on a polynomial of costed trees (`toDyn`), and
the cost certificate `CostCert` is a grading of that dynamical system by the depth of a vertex
(`GradedDyn`). A lens out of the substitution power `P ◃^ k` demands a run of `k` steps of a
system, which the system answers by the `k`-step system `nStepL`, the `k`-fold
comultiplication of its state comonoid followed by `k` copies of the system. The restriction of
a run-demand to constant positions is a Diller–Nahm lens of demand grade `k` with the same
price. Demand grades multiply along composition and step grades add along a run; the grade of
`CostCert.withSubMulti` is the cost of the composite clock.

## Main results

* `CostCert.ofGraded`, `CostCert.graded`: a cost certificate is a graded dynamical system of its
  costed mirror.
* `diagN`, `shadow`, `usesLE_shadow`, `price_shadow`: the diagonal from the graded exponential
  `bangLE k P` to the substitution power `P ◃^ k`, and the Diller–Nahm lens of demand grade `k`
  of a run-demand, with its price.
* `nStepL_eq_diagN_of_stateless`: for a system that keeps its state, the `n`-step system
  factors through `bangLE n P`.
* `priceN_nStepL_le`, `price_useN_le`, `GradedDyn.run_le`: a run of `n` steps of a system of
  grade `(a, b)` from a state of depth `j` costs at most `n * (a + b * (j + n))`.
* `clock_grade`, `CostCert.withSubClock`: the grade of `CostCert.withSubMulti` as the cost of
  the composite clock `wrapClock k a c` after `stepClock t`.

## References

* N. Niu, D. Spivak, *Polynomial Functors: A Mathematical Theory of Interaction*, 2024.
* S. Katsumata, *A double category theoretic analysis of graded linear exponential comonads*,
  FoSSaCS 2018.
* J.-Y. Girard, A. Scedrov, P. Scott, *Bounded linear logic*, TCS 1992.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCCostSys CatCrypt.Container PFunctor

namespace CatCrypt.Crypto.CostCoreMachine
noncomputable section
variable {σ τ E O EG OG : Type}

/-! ## 0. The example -/

/-- The example: a costed multi-call machine `π` (a simulator) over the function system of a
keyed function `F` (a PRF at a fixed key), which a call costs `1`. With at most `π.fuel + 1` calls
per activation the simulated world has the constant grade
`a + 2 + (π.fuel + 1) * (1 + max r c + 4)`: the cost of `start`, plus the number of calls times
the cost of a call and of the step of the machine that follows it. -/
def prfExample (F : EG → OG) (π : MultiHybrid σ E O EG OG) {πT : MultiHybrid.Timed σ E O EG OG}
    {a r c : ℕ} (hE : πT.Erases π) (hT : πT.TimeBound a r c) (hTb : πT.TimeBdd) :
    CostCert (π.withSub (Sys.ofFun F)) (a + 2 + (π.fuel + 1) * (1 + max r c + 4)) 0 :=
  (CostCert.withSubMulti π hE hT hTb (CostCert.ofFun F)).mono (by simp) (by simp)

/-! ## 1. A costed system as a dynamical system and as a retrofunctor -/

/-- **(a), coalgebra form.** The step of a system is a coalgebra of `X ↦ (E → SPComp (X × O))`. -/
def sysCoalg (S : Sys τ E O) : τ → E → SPComp (τ × O) := S.step

/-- The coalgebra of a certified system is the erasure of the step trees of its mirror. -/
theorem sysCoalg_eq_erase {S : Sys τ E O} {a b : ℕ} (c : CostCert S a b) (s : τ) (e : E) :
    (c.timed.step s e).erase.compile = sysCoalg S s e :=
  c.erases_step s e

/-- The tree with its leaves relabelled along `f`; step costs are kept. -/
def outTree {α β : Type} (f : α → β) : SPTree.Timed α → SPTree.Timed β
  | .ret a => .ret (f a)
  | .sample γ fin ne c k => .sample γ fin ne c fun b => outTree f (k b)
  | .sampleDist γ μ c k => .sampleDist γ μ c fun b => outTree f (k b)
  | .get l c k => .get l c fun v => outTree f (k v)
  | .set l v c t => .set l v c (outTree f t)
  | .fail => .fail
  | .load h c t => .load h c (outTree f t)

/-- The leaves of a costed tree: one choice of a branch at each node. -/
def Leaf {α : Type} : SPTree.Timed α → Type
  | .ret _ => Unit
  | .sample γ _ _ _ k => Σ b : γ, Leaf (k b)
  | .sampleDist γ _ _ k => Σ b : γ, Leaf (k b)
  | .get l _ k => Σ v : l.ty, Leaf (k v)
  | .set _ _ _ t => Leaf t
  | .fail => Empty
  | .load _ _ t => Leaf t

/-- The value at a leaf of the relabelled tree, read in the original tree. -/
def leafVal {α β : Type} (f : α → β) : (t : SPTree.Timed α) → Leaf (outTree f t) → α
  | .ret a, _ => a
  | .sample _ _ _ _ k, ⟨b, l⟩ => leafVal f (k b) l
  | .sampleDist _ _ _ k, ⟨b, l⟩ => leafVal f (k b) l
  | .get _ _ k, ⟨v, l⟩ => leafVal f (k v) l
  | .set _ _ _ t, l => leafVal f t l
  | .fail, l => nomatch l
  | .load _ _ t, l => leafVal f t l

/-- Relabelling the leaves keeps the time. -/
theorem time_outTree {α β : Type} (f : α → β) (t : SPTree.Timed α) :
    (outTree f t).time = t.time := by
  induction t <;> simp_all [outTree, SPTree.Timed.time]

/-- A leaf predicate holds on a tree exactly when it holds at every leaf. -/
theorem allRet_iff_leaves {α β : Type} (f : α → β) (Q : α → Prop) (t : SPTree.Timed α) :
    SPTree.Timed.AllRet Q t ↔ ∀ l, Q (leafVal f t l) := by
  induction t with
  | ret a => rw [SPTree.Timed.AllRet.eq_1]; exact ⟨fun h _ => h, fun h => h ()⟩
  | sample γ fin ne c k ih =>
    simp only [SPTree.Timed.AllRet]
    exact ⟨fun h l => (ih l.1).1 (h l.1) l.2, fun h b => (ih b).2 fun l => h ⟨b, l⟩⟩
  | sampleDist γ μ c k ih =>
    simp only [SPTree.Timed.AllRet]
    exact ⟨fun h l => (ih l.1).1 (h l.1) l.2, fun h b => (ih b).2 fun l => h ⟨b, l⟩⟩
  | get l c k ih =>
    simp only [SPTree.Timed.AllRet]
    exact ⟨fun h l => (ih l.1).1 (h l.1) l.2, fun h b => (ih b).2 fun l => h ⟨b, l⟩⟩
  | set l v c t ih => simp only [SPTree.Timed.AllRet]; exact ih
  | fail => simp only [SPTree.Timed.AllRet]; exact ⟨fun _ l => (nomatch l), fun _ => trivial⟩
  | load h c t ih => simp only [SPTree.Timed.AllRet]; exact ih

/-- The interface polynomial of costed systems with events `E` and outputs `O`: a position is
a family of costed output trees with the costs of computing them, one per event; a direction is
an event and a leaf of its tree, lifted to the universe of the positions. -/
def treePoly (E O : Type) : PFunctor.{1, 1} :=
  ⟨E → ℕ × SPTree.Timed O, fun p => ULift.{1} (Σ e, Leaf (p e).2)⟩

/-- The price of a direction of `treePoly`: the step time of the tree of its event. -/
def treePrice (p : (treePoly E O).A) (d : (treePoly E O).B p) : ℕ :=
  SPTree.Timed.stepTime (p d.down.1)

/-- **(a), Moore form.** A costed system as a dynamical system on `treePoly E O`: a state
exposes its output trees, and an event with a leaf gives the state at that leaf. The state type is
lifted because `SPTree.Timed` is a type of universe `1`. -/
def toDyn (T : Sys.Timed τ E O) : DynSystem (ULift.{1} τ) (treePoly E O) :=
  (fun s e => (T.stepCost s.down e, outTree Prod.snd (T.step s.down e))) ⇆
    (fun s d => ⟨(leafVal Prod.snd (T.step s.down d.down.1) d.down.2).1⟩)

/-- The interface of deterministic systems: a response table and an event. -/
abbrev mealy (E O : Type) : PFunctor.{0, 0} := monomial (E → O) E

/-- A deterministic step function as a dynamical system on `mealy E O`. -/
def detDyn (f : τ → E → τ × O) : DynSystem τ (mealy E O) :=
  (fun s e => (f s e).2) ⇆ (fun s e => (f s e).1)

/-! ## 2. The cost certificate as a grading -/

/-- **(b).** The grade `(a, b)` of a costed system, stated on its dynamical system: the price of
the exposed position at an event, with the cost of computing it, is at most `a + b * i` at a
state of `Inv i`, and every direction leads to a state of `Inv (i + 1)`. The index `i` is the
depth of the vertex of the behaviour tree. -/
structure GradedDyn (T : Sys.Timed τ E O) (Inv : ℕ → τ → Prop) (a b : ℕ) : Prop where
  init : Inv 0 T.init
  step : ∀ i s e, Inv i s → SPTree.Timed.stepTime ((toDyn T).expose ⟨s⟩ e) ≤ a + b * i
  next : ∀ i s (d : (treePoly E O).B ((toDyn T).expose ⟨s⟩)), Inv i s →
    Inv (i + 1) ((toDyn T).update ⟨s⟩ d).down

/-- **(b).** A graded dynamical system of a mirror gives the cost certificate. -/
def CostCert.ofGraded {S : Sys τ E O} {T : Sys.Timed τ E O} {Inv : ℕ → τ → Prop} {a b : ℕ}
    (hE : T.Erases S) (g : GradedDyn T Inv a b)
    (hb : ∀ i s e, Inv i s → (T.step s e).TimeBdd) : CostCert S a b where
  timed := T
  erases := hE
  Inv := Inv
  bound := ⟨g.init, fun i s e h => ⟨by
    have := g.step i s e h
    simpa [toDyn, DynSystem.expose, time_outTree, SPTree.Timed.stepTime] using this,
    (allRet_iff_leaves Prod.snd _ _).2 fun l => g.next i s ⟨e, l⟩ h⟩⟩
  timeBdd := hb

/-- **(b).** The mirror of a cost certificate is a graded dynamical system at its invariant. -/
theorem CostCert.graded {S : Sys τ E O} {a b : ℕ} (c : CostCert S a b) :
    GradedDyn c.timed c.Inv a b where
  init := c.bound.1
  step i s e h := by
    have := (c.bound.2 i s e h).1
    simpa [toDyn, DynSystem.expose, time_outTree, SPTree.Timed.stepTime] using this
  next i s d h := (allRet_iff_leaves Prod.snd _ _).1 (c.bound.2 i s d.down.1 h).2 d.down.2

/-! ## 3. Demands: runs of `k` steps and multisets of at most `k` directions -/

universe u

variable {P Q : PFunctor.{u, u}}

/-- The position of `P ◃^ n` that exposes `a` at every vertex. -/
def constTree (a : P.A) : (n : ℕ) → (P ◃^ n).A
  | 0 => PUnit.unit
  | n + 1 => ⟨a, fun _ => constTree a n⟩

/-- The directions along a path of the constant position, as a multiset. -/
def pathMs (a : P.A) : (n : ℕ) → (P ◃^ n).B (constTree a n) → Multiset (P.B a)
  | 0, _ => 0
  | n + 1, ⟨b, p⟩ => b ::ₘ pathMs a n p

/-- A path of length `n` has `n` directions. -/
theorem card_pathMs (a : P.A) (n : ℕ) (p : (P ◃^ n).B (constTree a n)) :
    (pathMs a n p).card = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b, p⟩ := p
    exact (Multiset.card_cons _ _).trans (congrArg (· + 1) (ih p))

/-- **(c).** The comparison lens from the graded exponential to the substitution power: a
position is repeated at every vertex, and a path goes to the multiset of its directions. -/
def diagN (P : PFunctor.{u, u}) (n : ℕ) : Lens (bangLE n P) (P ◃^ n) where
  toFunA a := constTree (P := P) a n
  toFunB a p := ⟨pathMs (P := P) a n p, le_of_eq (congrArg _ (card_pathMs (P := P) a n p))⟩

/-- **(c).** The Diller–Nahm lens of a lens that demands a run of `k` steps: its restriction
to constant positions, `w ∘ₗ diagN P k` read through `DNLens`. -/
def shadow {k : ℕ} (w : Lens (P ◃^ k) Q) : DNLens P Q where
  toFunA a := w.toFunA (constTree a k)
  toFunB a y := pathMs a k (w.toFunB _ y)

/-- **(c).** The Diller–Nahm lens of a `k`-step demand has demand grade `k`. -/
theorem usesLE_shadow {k : ℕ} (w : Lens (P ◃^ k) Q) : (shadow w).UsesLE fun _ => k := by
  intro a y; simp [shadow, card_pathMs]

/-- **(d), steps add.** A price of the directions of `P` extended to `P ◃^ n`: the sum of the
prices along a path. -/
def priceN (p : ∀ a, P.B a → ℕ) : (n : ℕ) → (a : (P ◃^ n).A) → (P ◃^ n).B a → ℕ
  | 0, _, _ => 0
  | n + 1, ⟨a, f⟩, ⟨b, q⟩ => p a b + priceN p n (f b) q

/-- **(d).** On a constant position the price of a path is the Diller–Nahm price of its
multiset of directions. -/
theorem priceN_constTree (p : ∀ a, P.B a → ℕ) (a : P.A) (n : ℕ)
    (q : (P ◃^ n).B (constTree a n)) :
    priceN p n (constTree a n) q = ((pathMs a n q).map (p a)).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b, q⟩ := q
    exact ((congrArg (p a b + ·) (ih q)).trans (Multiset.sum_cons _ _).symm).trans
      (congrArg Multiset.sum (Multiset.map_cons (p a) b (pathMs a n q)).symm)

/-- **(d).** The Diller–Nahm price of the shadow is the price of the demanded run. -/
theorem price_shadow {k : ℕ} (w : Lens (P ◃^ k) Q) (p : ∀ a, P.B a → ℕ) (a : P.A)
    (y : Q.B ((shadow w).toFunA a)) :
    (shadow w).price p a y = priceN p k (constTree a k) (w.toFunB _ y) := by
  simp [DNLens.price, shadow, priceN_constTree]

/-- The `n`-step system: the comultiplication of the state comonoid followed by `n` copies of
the system (PolyFun's `DynSystem.nStep`, of `PolyFun.PFunctor.Dynamical.RunN`). -/
def nStepL {S : Type u} (D : DynSystem S P) (n : ℕ) : DynSystem S (P ◃^ n) :=
  D.compNthMap n ∘ₗ (stateComonoid S).comulN n

/-- A system whose state does not change answers a multiset of demands at its state. -/
def statelessBang {S : Type u} (D : DynSystem S P) (n : ℕ) : Lens (selfMonomial S) (bangLE n P) :=
  D.expose ⇆ fun s _ => s

/-- Unfolding lemma of `nStepL` at a successor, on positions: the position of one step,
followed at each direction by the position of the `n`-step system at the updated state. -/
theorem nStepL_succ_expose {S : Type u} (D : DynSystem S P) (n : ℕ) (s : S) :
    (nStepL D (n + 1)).expose s = ⟨D.expose s, fun d => (nStepL D n).expose (D.update s d)⟩ :=
  rfl

/-- Unfolding lemma of `nStepL` at a successor, on directions: one update, then the update of
the `n`-step system along the rest of the path. -/
theorem nStepL_succ_update {S : Type u} (D : DynSystem S P) (n : ℕ) (s : S)
    (d : P.B (D.expose s)) (q : (P ◃^ n).B ((nStepL D n).expose (D.update s d))) :
    (nStepL D (n + 1)).update s ⟨d, q⟩ = (nStepL D n).update (D.update s d) q :=
  rfl

/-- A lens out of `selfMonomial S` whose position map is `f` and whose direction map returns
its state is the lens `f ⇆ fun s _ => s`. -/
theorem lens_eq_mk_of_toFunB_eq {S : Type u} (l : Lens (selfMonomial S) Q) (f : S → Q.A)
    (hA : ∀ s, l.toFunA s = f s) (hB : ∀ s q, l.toFunB s q = s) :
    l = (f ⇆ fun s _ => s) := by
  obtain ⟨fa, fb⟩ := l
  obtain rfl : fa = f := funext hA
  congr
  funext s q
  exact hB s q

/-- **(c).** For a system that does not change its state (a keyed function at a fixed key) the
`n`-step system factors through the graded exponential: it is the diagonal `diagN` after the
lens that answers a multiset of demands at the state (Niu and Spivak, Example 7.19). -/
theorem nStepL_eq_diagN_of_stateless {S : Type u} (D : DynSystem S P)
    (h : ∀ s d, D.update s d = s) (n : ℕ) :
    nStepL D n = diagN P n ∘ₗ statelessBang D n := by
  have hB : ∀ s q, (nStepL D n).update s q = s := by
    induction n with
    | zero => intro s q; rfl
    | succ n ih =>
      intro s q
      obtain ⟨d, q⟩ := q
      exact (ih (D.update s d) q).trans (h s d)
  have hA : ∀ s, (nStepL D n).expose s = constTree (D.expose s) n := by
    clear hB
    induction n with
    | zero => intro s; rfl
    | succ n ih =>
      intro s
      rw [nStepL_succ_expose]
      simp only [h, ih]
      rfl
  exact lens_eq_mk_of_toFunB_eq _ _ hA hB

/-- **(d).** Step grades add along a run: from a state of `Inv j` every run of `n` steps of a
system of grade `(a, b)` costs at most `n * (a + b * (j + n))`. -/
theorem priceN_nStepL_le {S : Type u} (D : DynSystem S P) (p : ∀ a, P.B a → ℕ)
    (Inv : ℕ → S → Prop) (a b : ℕ)
    (hstep : ∀ j s d, Inv j s → p (D.expose s) d ≤ a + b * j ∧ Inv (j + 1) (D.update s d))
    (n j : ℕ) (s : S) (hs : Inv j s) (q : (P ◃^ n).B ((nStepL D n).expose s)) :
    priceN p n ((nStepL D n).expose s) q ≤ n * (a + b * (j + n)) := by
  induction n generalizing j s with
  | zero => simp [priceN]
  | succ n ih =>
    obtain ⟨d, q⟩ := q
    obtain ⟨h1, h2⟩ := hstep j s d hs
    have h3 := ih (j + 1) (D.update s d) h2 q
    change p (D.expose s) d + priceN p n ((nStepL D n).expose (D.update s d)) q ≤ _
    have h4 : b * j ≤ b * (j + (n + 1)) := Nat.mul_le_mul_left _ (by omega)
    have h5 : j + 1 + n = j + (n + 1) := by omega
    rw [h5] at h3
    calc p (D.expose s) d + priceN p n ((nStepL D n).expose (D.update s d)) q
        ≤ (a + b * (j + (n + 1))) + n * (a + b * (j + (n + 1))) :=
          Nat.add_le_add (h1.trans (Nat.add_le_add_left h4 a)) h3
      _ = (n + 1) * (a + b * (j + (n + 1))) := by rw [Nat.succ_mul, Nat.add_comm]

/-- **(d).** A lens that demands a run of `k` steps, composed with a graded system: each
direction of the composite `w ∘ₗ nStepL D k` costs at most `k` times the bound of a step. -/
theorem price_useN_le {S : Type u} (D : DynSystem S P) {k : ℕ} (w : Lens (P ◃^ k) Q)
    (p : ∀ a, P.B a → ℕ) (Inv : ℕ → S → Prop) (a b : ℕ)
    (hstep : ∀ j s d, Inv j s → p (D.expose s) d ≤ a + b * j ∧ Inv (j + 1) (D.update s d))
    (j : ℕ) (s : S) (hs : Inv j s) (y : Q.B (w.toFunA ((nStepL D k).expose s))) :
    priceN p k ((nStepL D k).expose s) (w.toFunB _ y) ≤ k * (a + b * (j + k)) :=
  priceN_nStepL_le D p Inv a b hstep k j s hs _

/-- **(b) to (d).** The hypothesis of `priceN_nStepL_le` at the dynamical system of a graded
costed system: runs of `n` activations of a system of grade `(a, b)` cost at most
`n * (a + b * (j + n))` from a state of `Inv j`. -/
theorem GradedDyn.run_le {T : Sys.Timed τ E O} {Inv : ℕ → τ → Prop} {a b : ℕ}
    (g : GradedDyn T Inv a b) (n j : ℕ) (s : ULift.{1} τ) (hs : Inv j s.down)
    (q : (treePoly E O ◃^ n).B ((nStepL (toDyn T) n).expose s)) :
    priceN treePrice n ((nStepL (toDyn T) n).expose s) q ≤ n * (a + b * (j + n)) :=
  priceN_nStepL_le (toDyn T) treePrice (fun i s => Inv i s.down) a b
    (fun i s d h => ⟨g.step i s.down d.down.1 h, g.next i s.down d h⟩) n j s hs q

/-- **(c).** The shadow of a `k`-step demand is cost sound at the constant size `k`, given the
times of the demanded directions. -/
theorem costSound_shadow {k : ℕ} (w : Lens (P ◃^ k) Q) (σ' : TimeOf P) (τ' : TimeOf Q)
    (p : ℕ → ℕ)
    (ht : ∀ a y n, τ' ((shadow w).toFunA a) y n → ∀ x ∈ (shadow w).toFunB a y, σ' a x (p n)) :
    CostSound σ' τ' p (fun _ => k) (shadow w) :=
  fun a y n h => ⟨le_of_eq (card_pathMs _ _ _), ht a y n h⟩

/-! ## 4. The law on clocks and the grade of `CostCert.withSubMulti` -/

/-- The clock of a multi-call machine: `k` uses of the subroutine, and its own cost. -/
def wrapClock (k a c : ℕ) : Clocked Unit Unit := ⟨id, fun _ => k, fun _ => a + 2 + k * (c + 4)⟩
/-- The clock of one step of the subroutine at cost `t`. -/
def stepClock (t : ℕ) : Clocked Unit Unit := ⟨id, fun _ => 1, fun _ => t⟩

/-- **(d), the law.** The grade of `CostCert.withSubMulti` at the activation `i` is the cost of
the composite clock: demand grades multiply (`Clocked.comp`, `clockMat_mul`) and the cost is
the cost of the machine plus its uses times the cost of a subroutine step, taken at the
subroutine activation `(fuel + 1) * i + fuel`. -/
theorem clock_grade (fuel a a' b' c i : ℕ) :
    ((wrapClock (fuel + 1) a c).comp (stepClock (a' + b' * ((fuel + 1) * i + fuel)))).cost () =
      (a + 2 + (fuel + 1) * (a' + b' * fuel + c + 4)) + b' * (fuel + 1) ^ 2 * i := by
  simp [Clocked.comp, wrapClock, stepClock]; ring

/-- **(c).** The composite clock is the composite of Diller–Nahm lenses. -/
theorem clock_toDN (k a c t : ℕ) :
    ((wrapClock k a c).comp (stepClock t)).toDN = (wrapClock k a c).toDN.comp (stepClock t).toDN :=
  Clocked.toDN_comp_of_countMat _ _

/-- The composite clock uses the resource of the subroutine `k` times. -/
theorem clock_uses (k a c t : ℕ) : ((wrapClock k a c).comp (stepClock t)).uses () = k := by
  simp [Clocked.comp, wrapClock, stepClock]

/-- **(c) and (d).** `CostCert.withSubMulti` with its grade written as the composite clock. -/
def CostCert.withSubClock (π : MultiHybrid σ E O EG OG) {X : Sys τ EG OG}
    {πT : MultiHybrid.Timed σ E O EG OG} {a r c a' b' : ℕ} (hE : πT.Erases π)
    (hT : πT.TimeBound a r c) (hTb : πT.TimeBdd) (cX : CostCert X a' b') :
    CostCert (π.withSub X)
      (((wrapClock (π.fuel + 1) a (max r c)).comp (stepClock (a' + b' * π.fuel))).cost ())
      (b' * (π.fuel + 1) ^ 2) :=
  (CostCert.withSubMulti π hE hT hTb cX).mono
    (le_of_eq (by simp [Clocked.comp, wrapClock, stepClock]; ring)) le_rfl

end
end CatCrypt.Crypto.CostCoreMachine
