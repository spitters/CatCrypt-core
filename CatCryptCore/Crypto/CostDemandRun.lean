/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CostCoreMachine
public import PolyFun.PFunctor.Lens.Coherence
public import PolyFun.PFunctor.Lens.Duoidal
import all CatCryptCore.Core.SPTreeTimed
import all CatCryptCore.Core.SPTreeTimedOps

/-!
# Demand grades and run splitting

The diagonal `diagN` from the graded exponential `bangLE n P` to the substitution power
`P ◃^ n` relates the two structure maps of the graded exponential to the two regroupings of
runs. Contraction at grade `l + m` goes to the splitting of a run of `m + l` steps, and the
comultiplication at grade `m * k` goes to the regrouping of a run of `k * m` steps into `m`
blocks of `k` steps. A machine answers both regroupings, and a user with demand `k` run for
`l` steps is a user with demand `k * l`.

## Main definitions

* `diagObj`, `mulIso`, `demandComp`.

## Main results

* `diagN_add`, `diagN_mul`: contraction and comultiplication against the two regroupings.
* `nStepL_add`, `nStepL_mul`, `run_demand`, `shadow_demandComp`.
* `priceN_add`, `priceN_mul`, `price_run_blocks`: prices along the regroupings.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCCostSys CatCrypt.Container PFunctor
open CatCrypt.Crypto.CostCoreMachine CategoryTheory

namespace CatCrypt.Crypto.CostDemandDouble
noncomputable section

universe u

variable {P Q R : PFunctor.{u, u}}

/-- Composition of lenses, written so that it does not overlap the notation of linear maps. -/
local infixr:75 " ⊚ " => PFunctor.Lens.comp

/-! ## 1. The diagonal and the two regroupings of a run -/

/-- The diagonal at a position, as an element of the extension of `P ◃^ n`: the constant
position, with a path sent to the multiset of its directions. -/
def diagObj (a : P.A) (n : ℕ) : (P ◃^ n).Obj (Multiset (P.B a)) :=
  ⟨constTree a n, pathMs a n⟩

/-- **Contraction and splitting, pointwise.** The splitting of the constant position of length
`m + l` is a constant position of length `l` followed by constant positions of length
`m`, and the multiset of a split path is the sum of the multisets of its two parts. -/
theorem diagObj_add (a : P.A) (m l : ℕ) :
    (Lens.Equiv.compNthAdd P m l).toLens.mapObj (diagObj a (m + l)) =
      (⟨⟨constTree a l, fun _ => constTree a m⟩, fun q => pathMs a l q.1 + pathMs a m q.2⟩ :
        (P ◃^ l ◃ P ◃^ m).Obj (Multiset (P.B a))) := by
  induction l with
  | zero => exact congrArg (Sigma.mk _) (funext fun q => (zero_add _).symm)
  | succ l ih =>
    refine (congrArg (fun X : (P ◃^ l ◃ P ◃^ m).Obj (Multiset (P.B a)) =>
      (⟨⟨⟨a, fun _ => X.1.1⟩, fun q => X.1.2 q.2⟩, fun q => q.1.1 ::ₘ X.2 ⟨q.1.2, q.2⟩⟩ :
        (P ◃^ (l + 1) ◃ P ◃^ m).Obj (Multiset (P.B a)))) ih).trans ?_
    exact congrArg (Sigma.mk _) (funext fun q => (Multiset.cons_add _ _ _).symm)

/-- The regrouping of a run of `k * m` steps into `m` blocks of `k` steps, by iterated
splitting. -/
def mulIso (P : PFunctor.{u, u}) (k : ℕ) : (m : ℕ) → P ◃^ (k * m) ≃ₗ (P ◃^ k) ◃^ m
  | 0 => Lens.Equiv.refl _
  | m + 1 => (Lens.Equiv.compNthAdd P (k * m) k).trans
      (Lens.Equiv.compCongr (Lens.Equiv.refl (P ◃^ k)) (mulIso P k m))

/-- **Comultiplication and regrouping, pointwise.** The regrouping of the constant position of
length `k * m` is the constant position of length `m` at the constant position of length
`k`, and the multiset of a path of blocks is the bind of the multisets of its blocks. -/
theorem diagObj_mul (a : P.A) (k m : ℕ) :
    (mulIso P k m).toLens.mapObj (diagObj a (k * m)) =
      (⟨constTree (constTree a k) m, fun q => (pathMs (constTree a k) m q).bind (pathMs a k)⟩ :
        ((P ◃^ k) ◃^ m).Obj (Multiset (P.B a))) := by
  induction m with
  | zero => exact congrArg (Sigma.mk _) (funext fun q => (Multiset.zero_bind _).symm)
  | succ m ih =>
    refine (congrArg (Lens.mapObj (Lens.id (P ◃^ k) ◃ₗ (mulIso P k m).toLens))
      (diagObj_add a (k * m) k)).trans ?_
    refine (congrArg (fun Z : ((P ◃^ k) ◃^ m).Obj (Multiset (P.B a)) =>
      (⟨⟨constTree a k, fun _ => Z.1⟩, fun q => pathMs a k q.1 + Z.2 q.2⟩ :
        ((P ◃^ k) ◃^ (m + 1)).Obj (Multiset (P.B a)))) ih).trans ?_
    exact congrArg (Sigma.mk _) (funext fun q => (Multiset.cons_bind _ _ _).symm)

/-- Two elements of an extension with payloads in a subtype are equal when their images under
the inclusion of the subtype are. -/
theorem obj_val_inj {α : Type u} {p : α → Prop} (X Y : Q.Obj (Subtype p))
    (h : Q.map Subtype.val X = Q.map Subtype.val Y) : X = Y := by
  obtain ⟨t, f⟩ := X
  obtain ⟨t', f'⟩ := Y
  obtain rfl : t = t' := congrArg Sigma.fst h
  have h2 : Subtype.val ∘ f = Subtype.val ∘ f' := eq_of_heq (Sigma.mk.inj h).2
  exact congrArg (Sigma.mk t) (funext fun x => Subtype.ext (congrFun h2 x))

/-- **Contraction and splitting.** The diagonal sends contraction at grade `l + m`, followed by
the ordering lens from the tensor to the substitution product, to the splitting of a run of
`m + l` steps into `l` steps followed by `m` steps. -/
theorem diagN_add (m l : ℕ) :
    (Lens.Equiv.compNthAdd P m l).toLens ⊚ diagN P (m + l) =
      (diagN P l ◃ₗ diagN P m) ⊚ Lens.orderingLens (bangLE l P) (bangLE m P) ⊚
        Lens.bangLEContr l m P ⊚
          Lens.bangLESub (by simp [add_comm] : (l : ℕ∞) + (m : ℕ∞) ≤ ((m + l : ℕ) : ℕ∞)) P :=
  Lens.ext_mapObj _ _ fun a => obj_val_inj _ _ (diagObj_add (P := P) a m l)

/-- **Comultiplication and regrouping.** The diagonal sends the comultiplication at grade
`m * k` to the regrouping of a run of `k * m` steps into `m` blocks of `k` steps. -/
theorem diagN_mul (k m : ℕ) :
    diagN (P ◃^ k) m ⊚ Lens.bangLEMap m (diagN P k) ⊚ Lens.bangLEComult m k P =
      (mulIso P k m).toLens ⊚ diagN P (k * m) ⊚
        Lens.bangLESub (by simp [mul_comm] : ((k * m : ℕ) : ℕ∞) ≤ (m : ℕ∞) * (k : ℕ∞)) P := by
  refine Lens.ext_mapObj _ _ fun a => obj_val_inj _ _ ?_
  refine Eq.trans ?_ (diagObj_mul (P := P) a k m).symm
  exact congrArg (Sigma.mk _) (funext fun q => Multiset.bind_map _ _ _)

/-! ## 2. A machine answers both regroupings -/

/-- **Splitting of a run, pointwise.** A run of `m + l` steps from `s` is a run of `l` steps
from `s` followed by a run of `m` steps from the state reached. -/
theorem nStepL_add_obj {S : Type u} (D : DynSystem S P) (m l : ℕ) (s : S) :
    (Lens.Equiv.compNthAdd P m l).toLens.mapObj
        (⟨(nStepL D (m + l)).expose s, (nStepL D (m + l)).update s⟩ : (P ◃^ (m + l)).Obj S) =
      (⟨⟨(nStepL D l).expose s, fun u => (nStepL D m).expose ((nStepL D l).update s u)⟩,
        fun q => (nStepL D m).update ((nStepL D l).update s q.1) q.2⟩ :
        (P ◃^ l ◃ P ◃^ m).Obj S) := by
  induction l generalizing s with
  | zero => rfl
  | succ l ih =>
    exact congrArg (fun Z : (d : P.B (D.expose s)) → (P ◃^ l ◃ P ◃^ m).Obj S =>
      (⟨⟨⟨D.expose s, fun d => (Z d).1.1⟩, fun q => (Z q.1).1.2 q.2⟩,
        fun q => (Z q.1.1).2 ⟨q.1.2, q.2⟩⟩ : (P ◃^ (l + 1) ◃ P ◃^ m).Obj S))
      (funext fun d => ih (D.update s d))

/-- **Splitting of a run.** The run of `m + l` steps, split, is the comultiplication of the state
comonoid followed by the run of `l` steps and the run of `m` steps. -/
theorem nStepL_add {S : Type u} (D : DynSystem S P) (m l : ℕ) :
    (Lens.Equiv.compNthAdd P m l).toLens ⊚ nStepL D (m + l) =
      (nStepL D l ◃ₗ nStepL D m) ⊚ (stateComonoid S).comul :=
  Lens.ext_mapObj _ _ fun s => nStepL_add_obj D m l s

/-- **Regrouping of a run, pointwise.** -/
theorem nStepL_mul_obj {S : Type u} (D : DynSystem S P) (k m : ℕ) (s : S) :
    (mulIso P k m).toLens.mapObj
        (⟨(nStepL D (k * m)).expose s, (nStepL D (k * m)).update s⟩ : (P ◃^ (k * m)).Obj S) =
      (⟨(nStepL (nStepL D k) m).expose s, (nStepL (nStepL D k) m).update s⟩ :
        ((P ◃^ k) ◃^ m).Obj S) := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    refine (congrArg (Lens.mapObj (Lens.id (P ◃^ k) ◃ₗ (mulIso P k m).toLens))
      (nStepL_add_obj D (k * m) k s)).trans ?_
    exact congrArg (fun Z : (u : (P ◃^ k).B ((nStepL D k).expose s)) → ((P ◃^ k) ◃^ m).Obj S =>
      (⟨⟨(nStepL D k).expose s, fun u => (Z u).1⟩, fun q => (Z q.1).2 q.2⟩ :
        ((P ◃^ k) ◃^ (m + 1)).Obj S))
      (funext fun u => ih ((nStepL D k).update s u))

/-- **Regrouping of a run.** The run of `k * m` steps, regrouped, is the run of `m` steps of
the `k`-step system. -/
theorem nStepL_mul {S : Type u} (D : DynSystem S P) (k m : ℕ) :
    (mulIso P k m).toLens ⊚ nStepL D (k * m) = nStepL (nStepL D k) m :=
  Lens.ext_mapObj _ _ fun s => nStepL_mul_obj D k m s

/-- The run of a system seen through a lens is the run of the system seen through the power of
the lens. -/
theorem nStepL_comp {S : Type u} (E : DynSystem S P) (w : Lens P Q) (l : ℕ) :
    nStepL (w ⊚ E) l = Lens.compNthMap w l ⊚ nStepL E l := by
  unfold nStepL
  rw [Lens.compNthMap_comp]
  rfl

/-- **The interchange law, on lenses.** A user with demand `k` on a machine, run for `l`
steps, is `l` copies of the user on the run of `k * l` steps of the machine, regrouped into
`l` blocks of `k` steps. -/
theorem run_demand {S : Type u} (D : DynSystem S P) {k : ℕ} (w : Lens (P ◃^ k) Q) (l : ℕ) :
    nStepL (w ⊚ nStepL D k) l =
      Lens.compNthMap w l ⊚ (mulIso P k l).toLens ⊚ nStepL D (k * l) := by
  rw [nStepL_comp, ← nStepL_mul]

/-- **The diagonal is natural.** The power of a lens sends the constant position to the constant
position, and the multiset of a path to the image of the multiset of the path above it. -/
theorem diagObj_map (w : Lens P Q) (t : P.A) (l : ℕ) :
    (Lens.compNthMap w l).mapObj (diagObj t l) =
      (⟨constTree (w.toFunA t) l, fun q => (pathMs (w.toFunA t) l q).map (w.toFunB t)⟩ :
        (Q ◃^ l).Obj (Multiset (P.B t))) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    refine (congrArg (fun Z : (Q ◃^ l).Obj (Multiset (P.B t)) =>
      (⟨⟨w.toFunA t, fun _ => Z.1⟩, fun q => w.toFunB t q.1 ::ₘ Z.2 q.2⟩ :
        (Q ◃^ (l + 1)).Obj (Multiset (P.B t)))) ih).trans ?_
    exact congrArg (Sigma.mk _) (funext fun q => (Multiset.map_cons _ _ _).symm)

/-- Two Diller–Nahm lenses are equal when they agree at every position, as elements of the
extension of the target. -/
theorem dnLens_ext_obj {f g : DNLens P R}
    (h : ∀ a, (⟨f.toFunA a, f.toFunB a⟩ : R.Obj (Multiset (P.B a))) = ⟨g.toFunA a, g.toFunB a⟩) :
    f = g := by
  obtain ⟨fA, fB⟩ := f
  obtain ⟨gA, gB⟩ := g
  obtain rfl : fA = gA := funext fun a => congrArg Sigma.fst (h a)
  exact congrArg (DNLens.mk fA) (funext fun a => eq_of_heq (Sigma.mk.inj (h a)).2)

/-- The composite of two run-demands: demand `l` on a user with demand `k` is demand
`k * l`. -/
def demandComp {k l : ℕ} (v : Lens (Q ◃^ l) R) (w : Lens (P ◃^ k) Q) : Lens (P ◃^ (k * l)) R :=
  v ⊚ Lens.compNthMap w l ⊚ (mulIso P k l).toLens

/-- **Demands compose, and the grades multiply.** Using a machine at demand `k` and the result
at demand `l` is using the machine at demand `k * l` through the composite demand. -/
theorem use_comp {S : Type u} (D : DynSystem S P) {k l : ℕ} (w : Lens (P ◃^ k) Q)
    (v : Lens (Q ◃^ l) R) :
    v ⊚ nStepL (w ⊚ nStepL D k) l = demandComp v w ⊚ nStepL D (k * l) := by
  rw [run_demand]
  rfl

/-- **The shadow is a functor.** The Diller–Nahm lens of a composite demand is the composite of
the Diller–Nahm lenses, whose composition is the comultiplication of the exponential. -/
theorem shadow_demandComp {k l : ℕ} (v : Lens (Q ◃^ l) R) (w : Lens (P ◃^ k) Q) :
    shadow (demandComp v w) = DNLens.comp (shadow v) (shadow w) := by
  refine dnLens_ext_obj fun a => ?_
  refine (congrArg (Lens.mapObj (v ⊚ Lens.compNthMap w l)) (diagObj_mul (P := P) a k l)).trans ?_
  refine (congrArg (fun Z : (Q ◃^ l).Obj (Multiset ((P ◃^ k).B (constTree a k))) =>
    v.mapObj ((Q ◃^ l).map (fun s => Multiset.bind s (pathMs a k)) Z))
    (diagObj_map w (constTree a k) l)).trans ?_
  exact congrArg (Sigma.mk _) (funext fun z => Multiset.bind_map _ _ _)

/-! ## 3. Prices along the two regroupings -/

/-- The price of a split run is the sum of the prices of its two parts. -/
theorem priceN_add (p : ∀ a, P.B a → ℕ) (m l : ℕ) (t : (P ◃^ (m + l)).A)
    (q : (P ◃^ l ◃ P ◃^ m).B ((Lens.Equiv.compNthAdd P m l).toLens.toFunA t)) :
    priceN p (m + l) t ((Lens.Equiv.compNthAdd P m l).toLens.toFunB t q) =
      priceN p l ((Lens.Equiv.compNthAdd P m l).toLens.toFunA t).1 q.1 +
        priceN p m (((Lens.Equiv.compNthAdd P m l).toLens.toFunA t).2 q.1) q.2 := by
  induction l with
  | zero => exact (Nat.zero_add _).symm
  | succ l ih =>
    obtain ⟨a, f⟩ := t
    obtain ⟨⟨b, x⟩, y⟩ := q
    exact (congrArg (p a b + ·) (ih (f b) ⟨x, y⟩)).trans (Nat.add_assoc _ _ _).symm

/-- The price of a regrouped run is the price of its blocks at the price of a block. -/
theorem priceN_mul (p : ∀ a, P.B a → ℕ) (k m : ℕ) (t : (P ◃^ (k * m)).A)
    (q : ((P ◃^ k) ◃^ m).B ((mulIso P k m).toLens.toFunA t)) :
    priceN p (k * m) t ((mulIso P k m).toLens.toFunB t q) =
      priceN (priceN p k) m ((mulIso P k m).toLens.toFunA t) q := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨x, y⟩ := q
    exact (priceN_add p (k * m) k t ⟨x, (mulIso P k m).toLens.toFunB _ y⟩).trans
      (congrArg (priceN p k _ x + ·) (ih _ y))

/-- **The bound of a run of blocks.** A run of `l` steps of the `k`-step system of a machine of
grade `(a, b)` costs, at the price of a block, at most the bound of a run of `k * l` steps. -/
theorem price_run_blocks {S : Type u} (D : DynSystem S P) (p : ∀ a, P.B a → ℕ)
    (Inv : ℕ → S → Prop) (a b : ℕ)
    (hstep : ∀ j s d, Inv j s → p (D.expose s) d ≤ a + b * j ∧ Inv (j + 1) (D.update s d))
    (k l j : ℕ) (s : S) (hs : Inv j s)
    (q : ((P ◃^ k) ◃^ l).B ((nStepL (nStepL D k) l).expose s)) :
    priceN (priceN p k) l ((nStepL (nStepL D k) l).expose s) q ≤
      (k * l) * (a + b * (j + k * l)) := by
  have key : ∀ L : DynSystem S ((P ◃^ k) ◃^ l), L = (mulIso P k l).toLens ⊚ nStepL D (k * l) →
      ∀ q : ((P ◃^ k) ◃^ l).B (L.expose s),
        priceN (priceN p k) l (L.expose s) q ≤ (k * l) * (a + b * (j + k * l)) := by
    rintro L rfl q
    exact (priceN_mul p k l _ q).symm.le.trans
      (priceN_nStepL_le D p Inv a b hstep (k * l) j s hs _)
  exact key _ (nStepL_mul D k l).symm q


end
end CatCrypt.Crypto.CostDemandDouble
