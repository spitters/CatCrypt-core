/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CostDemandDouble
import all CatCryptCore.Core.SPTreeTimed
import all CatCryptCore.Core.SPTreeTimedOps

/-!
# The double category of machines and demand lenses

A demand of a user interface `Q` on a subroutine interface `P` is a lens `P ◃^ k ⇆ Q`: one use
of `Q` runs `k` steps of a machine on `P`. Demands compose by `demandComp`, where the grades
multiply, and the category laws hold on the nose once the exponents are moved along the
equalities `k * 1 = k`, `1 * k = k` and `(k * l) * m = k * (l * m)` (`powCast`). The
associativity law is the coherence of the regrouping `mulIso` along associativity of
multiplication (`mulIso_assoc`), together with its naturality (`mulIso_natural`).

The coherence and unit laws are proved by running machines: two lenses out of `P ◃^ N` are
equal when they agree after the `N`-step system of every machine on `P`
(`lens_eq_of_nStepL`), because the tracing machine (`traceSys`) realises every position of
`P ◃^ N` and records its path.

Demands with a clock cost form the vertical category of a thin double category on polynomials
(`DPoly`) whose horizontal arrows are runs `(length, cost)`. A square is a square of grades of
`CostDemandDouble` between the clocks of its two demands, so the double category is the pullback
of the double category of runs and clocks along the clock map, a thin double functor. Every clock
is the clock of a demand on the polynomial with no directions, so every square of grades lifts.
The content of a square on machines is in two theorems: the run of the user is the power of the
demand lens on the regrouped run of the subroutine (`sq_run_demand`), and for a priced demand a
bound on the price of the runs of the subroutine gives the bound of the square on the price of
the runs of the user (`sq_price`).

## Main definitions

* `powCast`: the substitution powers at two equal exponents.
* `traceSys`: the tracing machine.
* `unitDemand`, `Demand`, `Demand.comp`, `Demand.clock`: demands with a clock cost.
* `Demand.Priced`: a demand whose price is its cost plus the price of the demanded run.
* `DPoly`: polynomials, with the category of demands and the thin double category of runs and
  demands; `clockFunctor`: the thin double functor to `Pt`.

## Main results

* `lens_eq_of_nStepL`: lenses out of a substitution power are determined by runs.
* `compNthAdd_natural`, `mulIso_natural`: naturality of the splitting and of the regrouping.
* `mulIso_assoc`: coherence of the regrouping along associativity of multiplication.
* `demandComp_assoc`, `demandComp_unitDemand`, `unitDemand_demandComp`: the laws of
  composition of demands.
* `Demand.clock_comp`, `clockFunctor`, `clock_surjective`, `sq_lift`: the price image.
* `priceN_compNthMap`, `Demand.Priced.comp`, `Demand.priced_id`: priced demands compose.
* `sq_run_demand`, `sq_price`: the interchange law and the transfer of price bounds in a
  square.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCCostSys CatCrypt.Container PFunctor
open CatCrypt.Crypto.CostCoreMachine CategoryTheory

namespace CatCrypt.Crypto.CostDemandDouble
noncomputable section

universe u

variable {P Q R T : PFunctor.{u, u}}

/-- Composition of lenses, written so that it does not overlap the notation of linear maps. -/
local infixr:75 " ⊚ " => PFunctor.Lens.comp

/-! ## 1. Moving an exponent along an equality -/

/-- The identity of `P ◃^ m`, read as a lens into `P ◃^ n` along `m = n`. -/
def powCast (P : PFunctor.{u, u}) {m n : ℕ} (h : m = n) : Lens (P ◃^ m) (P ◃^ n) :=
  h ▸ Lens.id (P ◃^ m)

/-- Along a reflexive equality the cast is the identity. -/
@[simp] theorem powCast_rfl (P : PFunctor.{u, u}) {n : ℕ} (h : n = n) :
    powCast P h = Lens.id (P ◃^ n) :=
  rfl

/-- The cast after the `m`-step system is the `n`-step system. -/
theorem powCast_comp_nStepL {S : Type u} (D : DynSystem S P) {m n : ℕ} (h : m = n) :
    powCast P h ⊚ nStepL D m = nStepL D n := by
  subst h
  rfl

/-! ## 2. Lenses out of a substitution power are determined by runs -/

/-- Two elements of an extension are equal when their images along an injective map are. -/
theorem obj_map_injective {X Y : Type u} {f : X → Y} (hf : Function.Injective f)
    (x x' : R.Obj X) (h : R.map f x = R.map f x') : x = x' := by
  obtain ⟨a, φ⟩ := x
  obtain ⟨a', φ'⟩ := x'
  obtain rfl : a = a' := congrArg Sigma.fst h
  have h2 : f ∘ φ = f ∘ φ' := eq_of_heq (Sigma.mk.inj h).2
  exact congrArg (Sigma.mk a) (funext fun b => hf (congrFun h2 b))

/-- A letter of the history of a run: a position with one of its directions. -/
abbrev TraceStep (P : PFunctor.{u, u}) : Type u := (a : P.A) × P.B a

/-- A state of the tracing machine: a depth, a position of the power at that depth, and the
history of the run so far, last letter first. -/
abbrev TraceState (P : PFunctor.{u, u}) : Type u := (j : ℕ) × (P ◃^ j).A × List (TraceStep P)

/-- The position the tracing machine exposes: the root of its tree, or `a₀` at depth `0`. -/
def traceExpose (a₀ : P.A) : TraceState P → P.A
  | ⟨0, _, _⟩ => a₀
  | ⟨_ + 1, t, _⟩ => t.1

/-- The update of the tracing machine: descend into the subtree of the direction and record the
letter. -/
def traceUpdate (a₀ : P.A) : (s : TraceState P) → P.B (traceExpose a₀ s) → TraceState P
  | ⟨0, t, h⟩, d => ⟨0, t, ⟨a₀, d⟩ :: h⟩
  | ⟨j + 1, t, h⟩, d => ⟨j, t.2 d, ⟨t.1, d⟩ :: h⟩

/-- The tracing machine: it walks down a given position of a substitution power of `P` and
records the path it takes. -/
def traceSys (a₀ : P.A) : DynSystem (TraceState P) P :=
  traceExpose a₀ ⇆ traceUpdate a₀

/-- The `n`-step system of the tracing machine started at a tree of depth `n` exposes the
tree. -/
theorem traceSys_expose (a₀ : P.A) (n : ℕ) (t : (P ◃^ n).A) (h : List (TraceStep P)) :
    (nStepL (traceSys a₀) n).expose ⟨n, t, h⟩ = t := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [nStepL_succ_expose]
    exact congrArg (Sigma.mk t.1) (funext fun d => ih (t.2 d) _)

/-- A run of `n` steps of the tracing machine adds `n` letters to the history. -/
theorem traceSys_hist (a₀ : P.A) (n : ℕ) (t : (P ◃^ n).A) (h : List (TraceStep P))
    (q : (P ◃^ n).B ((nStepL (traceSys a₀) n).expose ⟨n, t, h⟩)) :
    ∃ L : List (TraceStep P), L.length = n ∧
      ((nStepL (traceSys a₀) n).update ⟨n, t, h⟩ q).2.2 = L ++ h := by
  induction n generalizing h with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ n ih =>
    obtain ⟨d, q⟩ := q
    obtain ⟨L, hL, he⟩ := ih (t.2 d) (⟨t.1, d⟩ :: h) q
    exact ⟨L ++ [⟨t.1, d⟩], by simp [hL], he.trans (by simp)⟩

/-- The run of `n` steps of the tracing machine from a tree of depth `n` sends distinct paths
to distinct states. -/
theorem traceSys_update_injective (a₀ : P.A) (n : ℕ) (t : (P ◃^ n).A)
    (h : List (TraceStep P)) :
    Function.Injective ((nStepL (traceSys a₀) n).update ⟨n, t, h⟩) := by
  induction n generalizing h with
  | zero => intro q q' _; rfl
  | succ n ih =>
    rintro ⟨d, q⟩ ⟨d', q'⟩ hq
    obtain ⟨L, hL, he⟩ := traceSys_hist a₀ n (t.2 d) (⟨t.1, d⟩ :: h) q
    obtain ⟨L', hL', he'⟩ := traceSys_hist a₀ n (t.2 d') (⟨t.1, d'⟩ :: h) q'
    have hh : L ++ (⟨t.1, d⟩ :: h) = L' ++ (⟨t.1, d'⟩ :: h) :=
      he.symm.trans ((congrArg (fun s : TraceState P => s.2.2) hq).trans he')
    have hd : d = d' := by
      have := (List.append_inj hh (hL.trans hL'.symm)).2
      grind
    subst hd
    exact congrArg (Sigma.mk d) (ih (t.2 d) _ hq)

/-- A position of a nonzero power of `P` has a position of `P` at its root. -/
theorem nonempty_of_compNth {N : ℕ} (hN : N ≠ 0) (t : (P ◃^ N).A) : Nonempty P.A := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  exact ⟨t.1⟩

/-- **Lenses out of a power are determined by runs.** Two lenses out of `P ◃^ N` that agree
after the `N`-step system of every machine on `P` are equal, when `P` has a position or
`N ≠ 0`. -/
theorem lens_eq_of_nStepL {N : ℕ} (f g : Lens (P ◃^ N) R) (hP : Nonempty P.A ∨ N ≠ 0)
    (h : ∀ (S : Type u) (D : DynSystem S P), f ⊚ nStepL D N = g ⊚ nStepL D N) : f = g := by
  refine Lens.ext_mapObj _ _ fun t => ?_
  obtain ⟨a₀⟩ : Nonempty P.A := hP.elim id fun hN => nonempty_of_compNth hN t
  have hh := congrArg (fun e => Lens.mapObj e (Obj.mk (⟨N, t, []⟩ : TraceState P) id))
    (h _ (traceSys a₀))
  have key := obj_map_injective (R := R) (traceSys_update_injective a₀ N t [])
    (f.mapObj (Obj.mk _ id)) (g.mapObj (Obj.mk _ id)) hh
  rwa [traceSys_expose] at key

/-- Over a polynomial with at most one position, every power has at most one position. -/
theorem subsingleton_compNth_A (h : Subsingleton P.A) (n : ℕ) : Subsingleton (P ◃^ n).A := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl⟩
  | succ n ih =>
    refine ⟨fun ⟨a, f⟩ ⟨a', f'⟩ => ?_⟩
    obtain rfl : a = a' := Subsingleton.elim a a'
    exact congrArg (Sigma.mk a) (funext fun _ => Subsingleton.elim _ _)

/-- Over a polynomial with no position, lenses out of a power into a polynomial with at most one
position are equal. -/
theorem lens_eq_of_isEmpty (hP : IsEmpty P.A) {N : ℕ} (hT : Subsingleton T.A)
    (f g : Lens (P ◃^ N) T) : f = g := by
  cases N with
  | zero =>
    obtain ⟨fa, fb⟩ := f
    obtain ⟨ga, gb⟩ := g
    obtain rfl : fa = ga := funext fun _ => Subsingleton.elim _ _
    congr 1
    funext a b
    rfl
  | succ n => exact Lens.ext_mapObj _ _ fun t => (hP.false t.1).elim

/-! ## 3. Naturality of the splitting and of the regrouping -/

/-- **Naturality of the splitting.** The splitting of a power commutes with the powers of a
lens. -/
theorem compNthAdd_natural (w : Lens P Q) (m l : ℕ) :
    (Lens.Equiv.compNthAdd Q m l).toLens ⊚ Lens.compNthMap w (m + l) =
      (Lens.compNthMap w l ◃ₗ Lens.compNthMap w m) ⊚ (Lens.Equiv.compNthAdd P m l).toLens := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change (Lens.Equiv.compAssoc (P := Q) (Q := Q ◃^ l) (R := Q ◃^ m)).symm.toLens ⊚
        (w ◃ₗ ((Lens.Equiv.compNthAdd Q m l).toLens ⊚ Lens.compNthMap w (m + l))) = _
    rw [ih]
    rfl

/-- **Naturality of the regrouping.** The regrouping of a power commutes with the powers of a
lens. -/
theorem mulIso_natural (w : Lens P Q) (k m : ℕ) :
    (mulIso Q k m).toLens ⊚ Lens.compNthMap w (k * m) =
      Lens.compNthMap (Lens.compNthMap w k) m ⊚ (mulIso P k m).toLens := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (Lens.id (Q ◃^ k) ◃ₗ (mulIso Q k m).toLens) ⊚
        ((Lens.Equiv.compNthAdd Q (k * m) k).toLens ⊚ Lens.compNthMap w (k * m + k)) = _
    rw [compNthAdd_natural]
    change (Lens.compNthMap w k ◃ₗ ((mulIso Q k m).toLens ⊚ Lens.compNthMap w (k * m))) ⊚
        (Lens.Equiv.compNthAdd P (k * m) k).toLens = _
    rw [ih]
    rfl

/-! ## 4. Coherence and the laws of composition of demands -/

/-- **Coherence of the regrouping.** Regrouping `(k * l) * m` steps into `m` blocks of `l` blocks
of `k` steps in two ways agrees, along `(k * l) * m = k * (l * m)`. -/
theorem mulIso_assoc (k l m : ℕ) :
    Lens.compNthMap (mulIso P k l).toLens m ⊚ (mulIso P (k * l) m).toLens =
      (mulIso (P ◃^ k) l m).toLens ⊚ (mulIso P k (l * m)).toLens ⊚
        powCast P (Nat.mul_assoc k l m) := by
  rcases isEmpty_or_nonempty P.A with hP | hP
  · exact lens_eq_of_isEmpty hP (subsingleton_compNth_A (subsingleton_compNth_A
      (subsingleton_compNth_A (by have := hP; infer_instance) k) l) m) _ _
  refine lens_eq_of_nStepL _ _ (Or.inl hP) fun S D => ?_
  change Lens.compNthMap (mulIso P k l).toLens m ⊚ ((mulIso P (k * l) m).toLens ⊚
      nStepL D (k * l * m)) = (mulIso (P ◃^ k) l m).toLens ⊚ ((mulIso P k (l * m)).toLens ⊚
        (powCast P (Nat.mul_assoc k l m) ⊚ nStepL D (k * l * m)))
  rw [powCast_comp_nStepL, nStepL_mul, nStepL_mul, nStepL_mul, ← nStepL_comp, nStepL_mul]

/-- The unit demand: one step of `P`, read as one use of `P`. -/
def unitDemand (P : PFunctor.{u, u}) : Lens (P ◃^ 1) P :=
  (Lens.Equiv.compY (P := P)).toLens

/-- The unit demand after the one-step system is the machine. -/
theorem unitDemand_nStepL {S : Type u} (D : DynSystem S P) : unitDemand P ⊚ nStepL D 1 = D :=
  rfl

/-- **Right unit law.** Demand `l` on the unit demand is the demand itself, along `1 * l = l`. -/
theorem demandComp_unitDemand {l : ℕ} (v : Lens (Q ◃^ l) R) :
    demandComp v (unitDemand Q) = v ⊚ powCast Q (Nat.one_mul l) := by
  cases l with
  | zero => rfl
  | succ l =>
    refine lens_eq_of_nStepL _ _ (Or.inr (Nat.succ_ne_zero _)) fun S D => ?_
    rw [← use_comp, unitDemand_nStepL]
    exact congrArg (v ⊚ ·) (powCast_comp_nStepL D (Nat.one_mul (l + 1))).symm

/-- **Left unit law.** The unit demand on demand `k` is the demand itself, along `k * 1 = k`. -/
theorem unitDemand_demandComp {k : ℕ} (w : Lens (P ◃^ k) Q) :
    demandComp (unitDemand Q) w = w ⊚ powCast P (Nat.mul_one k) := by
  cases k with
  | zero => rfl
  | succ k =>
    refine lens_eq_of_nStepL _ _ (Or.inr (Nat.succ_ne_zero _)) fun S D => ?_
    rw [← use_comp, unitDemand_nStepL]
    exact congrArg (w ⊚ ·) (powCast_comp_nStepL D (Nat.mul_one (k + 1))).symm

/-- **Associativity of composition of demands**, along `(k * l) * m = k * (l * m)`. -/
theorem demandComp_assoc {k l m : ℕ} (u : Lens (R ◃^ m) T) (v : Lens (Q ◃^ l) R)
    (w : Lens (P ◃^ k) Q) :
    demandComp u (demandComp v w) =
      demandComp (demandComp u v) w ⊚ powCast P (Nat.mul_assoc k l m) := by
  calc demandComp u (demandComp v w)
      = (u ⊚ Lens.compNthMap v m ⊚ Lens.compNthMap (Lens.compNthMap w l) m) ⊚
          (Lens.compNthMap (mulIso P k l).toLens m ⊚ (mulIso P (k * l) m).toLens) := by
        simp only [demandComp, Lens.compNthMap_comp]
        rfl
    _ = (u ⊚ Lens.compNthMap v m) ⊚ (Lens.compNthMap (Lens.compNthMap w l) m ⊚
          (mulIso (P ◃^ k) l m).toLens) ⊚ (mulIso P k (l * m)).toLens ⊚
            powCast P (Nat.mul_assoc k l m) := by
        rw [mulIso_assoc]
        rfl
    _ = (u ⊚ Lens.compNthMap v m) ⊚ ((mulIso Q l m).toLens ⊚ Lens.compNthMap w (l * m)) ⊚
          (mulIso P k (l * m)).toLens ⊚ powCast P (Nat.mul_assoc k l m) := by
        rw [mulIso_natural]
    _ = _ := rfl

/-! ## 5. Demands with a clock -/

/-- A demand of a user interface `Q` on a subroutine interface `P`: a lens out of the power
`P ◃^ grade`, so that one use of `Q` runs `grade` steps of `P`, and the clock ticks `cost` of one
use of `Q` spent outside the subroutine. -/
structure Demand (Q P : PFunctor.{u, u}) where
  /-- The number of steps of the subroutine run by one use of the user. -/
  grade : ℕ
  /-- The clock ticks of one use of the user spent outside the subroutine. -/
  cost : ℕ
  /-- The demand lens. -/
  lens : Lens (P ◃^ grade) Q

namespace Demand

/-- Two demands are equal when their grades and costs are, and their lenses agree along the
equality of the grades. -/
theorem ext' {f g : Demand Q P} (h₁ : f.grade = g.grade) (h₂ : f.cost = g.cost)
    (h₃ : f.lens = g.lens ⊚ powCast P h₁) : f = g := by
  obtain ⟨k, c, w⟩ := f
  obtain ⟨k', c', w'⟩ := g
  obtain rfl : k = k' := h₁
  obtain rfl : c = c' := h₂
  obtain rfl : w = w' := h₃
  rfl

/-- The unit demand: one step of the interface per use, at no cost. -/
def id (P : PFunctor.{u, u}) : Demand P P := ⟨1, 0, unitDemand P⟩

/-- The composite demand of the user `f` of `Q` over the user `g` of `P`: the grades multiply,
and the cost is the cost of `f` plus its grade times the cost of `g`. -/
def comp (f : Demand R Q) (g : Demand Q P) : Demand R P :=
  ⟨g.grade * f.grade, f.cost + f.grade * g.cost, demandComp f.lens g.lens⟩

/-- The unit demand is a left unit. -/
theorem id_comp (f : Demand R Q) : comp (id R) f = f :=
  ext' (Nat.mul_one _) (by simp [comp, id]) (unitDemand_demandComp f.lens)

/-- The unit demand is a right unit. -/
theorem comp_id (f : Demand R Q) : comp f (id Q) = f :=
  ext' (Nat.one_mul _) (by simp [comp, id]) (demandComp_unitDemand f.lens)

/-- Composition of demands is associative. -/
theorem assoc (f : Demand T R) (g : Demand R Q) (h : Demand Q P) :
    comp (comp f g) h = comp f (comp g h) :=
  (ext' (Nat.mul_assoc _ _ _) (by simp only [comp]; ring)
    (demandComp_assoc f.lens g.lens h.lens)).symm

/-- The clock of a demand: its grade as the number of uses and its cost. -/
def clock (f : Demand Q P) : Clocked Unit Unit := ⟨fun _ => (), fun _ => f.grade, fun _ => f.cost⟩

/-- The clock of the unit demand is the identity clock. -/
theorem clock_id (P : PFunctor.{u, u}) : (id P).clock = Clocked.id Unit := by
  ext <;> rfl

/-- **The clock map is a functor.** The clock of a composite demand is the composite clock. -/
theorem clock_comp (f : Demand R Q) (g : Demand Q P) :
    (comp f g).clock = Clocked.comp f.clock g.clock :=
  Clocked.ext (funext fun _ => rfl) (funext fun _ => Nat.mul_comm _ _) (funext fun _ => rfl)

/-- Vertical pasting of squares of grades between clocks of demands. -/
theorem dSq_clock_comp {A B C D C' D' : PFunctor.{u, u}} {x y z : ℕ × ℕ} {f : Demand A C}
    {g : Demand B D} {f' : Demand C C'} {g' : Demand D D'} (s : DSq x f.clock g.clock y)
    (t : DSq y f'.clock g'.clock z) : DSq x (comp f f').clock (comp g g').clock z := by
  rw [clock_comp, clock_comp]
  exact DSq.vcomp s t

/-- The identity square of a run, between clocks of unit demands. -/
theorem dSq_clock_id (A B : PFunctor.{u, u}) (x : ℕ × ℕ) :
    DSq x (id A).clock (id B).clock x := by
  rw [clock_id, clock_id]
  exact DSq.vid x

end Demand

/-! ## 6. The double category of runs and demands -/

/-- Polynomials, carrying the category of demands and the thin double category of runs and
demands. -/
def DPoly : Type (u + 1) := PFunctor.{u, u}

/-- The vertical category: demands from a user to its subroutine, where grades multiply. -/
instance : Category DPoly.{u} where
  Hom Q P := Demand Q P
  id P := Demand.id P
  comp f g := Demand.comp f g
  id_comp f := Demand.id_comp f
  comp_id f := Demand.comp_id f
  assoc f g h := Demand.assoc f g h

/-- The horizontal category: runs `(length, cost)` under concatenation, where both add. -/
instance : Category (Hor DPoly.{u}) where
  Hom _ _ := ℕ × ℕ
  id _ := (0, 0)
  comp x y := (x.1 + y.1, x.2 + y.2)
  id_comp _ := Prod.ext (Nat.zero_add _) (Nat.zero_add _)
  comp_id _ := Prod.ext (Nat.add_zero _) (Nat.add_zero _)
  assoc _ _ _ := Prod.ext (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)

/-- **The double category of runs and demands.** A square over a run `x` of the user and a run `z`
of the subroutine is a square of grades between the clocks of its two demands: the pullback of
the squares of `Pt` along the clock map. `sq_run_demand` and `sq_price` give its content on
machines. -/
instance : ThinDoubleCategory DPoly.{u} where
  Sq x f g z := DSq x (Demand.clock f) (Demand.clock g) z
  vcomp s t := Demand.dSq_clock_comp s t
  hcomp s t := DSq.hcomp s t
  vid {a b} x := Demand.dSq_clock_id a b x
  hid _ := DSq.hid _

/-- **The price map.** The clock of a demand and the grade of a run form a thin double functor
onto the double category of runs and clocks. -/
def clockFunctor : ThinDoubleFunctor DPoly.{u} Pt where
  obj _ := Pt.pt
  mapV f := Demand.clock f
  mapH x := x
  mapV_id P := Demand.clock_id P
  mapV_comp f g := Demand.clock_comp f g
  mapH_id _ := rfl
  mapH_comp _ _ := rfl
  map_sq s := s

/-- The polynomial with one position and no direction. -/
def trivPoly : PFunctor.{u, u} := ⟨PUnit, fun _ => PEmpty⟩

/-- The demand on the polynomial with no direction whose clock is `c`. -/
def ofClock (c : Clocked Unit Unit) : Demand trivPoly.{u} trivPoly.{u} :=
  ⟨c.uses (), c.cost (), (fun _ => PUnit.unit) ⇆ fun _ e => PEmpty.elim e⟩

/-- The clock of `ofClock c` is `c`. -/
theorem clock_ofClock (c : Clocked Unit Unit) : (ofClock.{u} c).clock = c := by
  ext x <;> rfl

/-- **Every clock is the clock of a demand.** -/
theorem clock_surjective (c : Clocked Unit Unit) : ∃ f : Demand trivPoly.{u} trivPoly.{u},
    f.clock = c :=
  ⟨ofClock c, clock_ofClock c⟩

/-- **Every square of grades lifts** to a square of runs and demands. -/
theorem sq_lift {x z : ℕ × ℕ} {f g : Clocked Unit Unit} (s : DSq x f g z) :
    ThinDoubleCategory.Sq (C := DPoly.{u}) (a := trivPoly) (b := trivPoly) (c := trivPoly)
      (d := trivPoly) x (ofClock f) (ofClock g) z := by
  change DSq x (ofClock f).clock (ofClock g).clock z
  rw [clock_ofClock, clock_ofClock]
  exact s

/-- **A square carries the interchange law.** In a square over a run of `l` steps of the user,
the subroutine runs `grade * l` steps, and the run of the user over a machine is the power of
the demand lens on the regrouped run of the machine. -/
theorem sq_run_demand {x z : ℕ × ℕ} {f : Demand Q P} {g : Clocked Unit Unit}
    (s : DSq x f.clock g z) {S : Type u} (D : DynSystem S P) :
    ∃ h : z.1 = f.grade * x.1, nStepL (f.lens ⊚ nStepL D f.grade) x.1 =
      Lens.compNthMap f.lens x.1 ⊚ (mulIso P f.grade x.1).toLens ⊚ powCast P h ⊚ nStepL D z.1 := by
  have h : z.1 = f.grade * x.1 := by
    obtain ⟨-, h, -⟩ := s
    exact h
  refine ⟨h, ?_⟩
  rw [powCast_comp_nStepL]
  exact run_demand D f.lens x.1

/-! ## 7. Prices of demands and of the runs in a square -/

/-- A demand is priced at `pQ` over `pP` when the price of a direction of the user is the cost of
the demand plus the price of the run of the subroutine it demands. -/
def Demand.Priced (f : Demand Q P) (pQ : ∀ a, Q.B a → ℕ) (pP : ∀ a, P.B a → ℕ) : Prop :=
  ∀ t y, pQ (f.lens.toFunA t) y = f.cost + priceN pP f.grade t (f.lens.toFunB t y)

/-- The price of a run of `l` uses of a priced demand: `l` times its cost plus the price of the
demanded runs, at the price of a block. -/
theorem priceN_compNthMap {f : Demand Q P} {pQ : ∀ a, Q.B a → ℕ} {pP : ∀ a, P.B a → ℕ}
    (hf : f.Priced pQ pP) (l : ℕ) (t : ((P ◃^ f.grade) ◃^ l).A)
    (y : (Q ◃^ l).B ((Lens.compNthMap f.lens l).toFunA t)) :
    priceN pQ l ((Lens.compNthMap f.lens l).toFunA t) y =
      l * f.cost + priceN (priceN pP f.grade) l t ((Lens.compNthMap f.lens l).toFunB t y) := by
  induction l with
  | zero => simp [priceN]
  | succ l ih =>
    obtain ⟨a, g⟩ := t
    obtain ⟨b, y⟩ := y
    refine (congrArg₂ (· + ·) (hf a b) (ih (g (f.lens.toFunB a b)) y)).trans ?_
    change _ = (l + 1) * f.cost + (priceN pP f.grade a (f.lens.toFunB a b) +
      priceN (priceN pP f.grade) l (g (f.lens.toFunB a b))
        ((Lens.compNthMap f.lens l).toFunB _ y))
    ring

/-- **Priced demands compose.** The composite of priced demands is priced. -/
theorem Demand.Priced.comp {f : Demand R Q} {g : Demand Q P} {pR : ∀ a, R.B a → ℕ}
    {pQ : ∀ a, Q.B a → ℕ} {pP : ∀ a, P.B a → ℕ} (hf : f.Priced pR pQ) (hg : g.Priced pQ pP) :
    (Demand.comp f g).Priced pR pP := by
  intro t y
  refine (hf _ y).trans ?_
  refine (congrArg (f.cost + ·) ((priceN_compNthMap hg f.grade _ _).trans
    (congrArg (_ + ·) (priceN_mul pP g.grade f.grade t _).symm))).trans ?_
  exact (Nat.add_assoc _ _ _).symm

/-- The unit demand is priced. -/
theorem Demand.priced_id (p : ∀ a, P.B a → ℕ) : (Demand.id P).Priced p p := by
  intro t y
  exact (Nat.zero_add _).symm.trans (congrArg (0 + ·) (Nat.add_zero _).symm)

/-- **A square transfers a bound on the price of runs.** In a square over a run `x` of the user
and a run `z` of the subroutine, with a priced demand, a machine whose runs of `z.1` steps
from `s` cost at most `z.2` makes the user's runs of `x.1` steps from `s` cost at most `x.2`. -/
theorem sq_price {x z : ℕ × ℕ} {f : Demand Q P} {g : Clocked Unit Unit}
    (s : DSq x f.clock g z) {pQ : ∀ a, Q.B a → ℕ} {pP : ∀ a, P.B a → ℕ} (hf : f.Priced pQ pP)
    {S : Type u} (D : DynSystem S P) (s₀ : S)
    (hD : ∀ q, priceN pP z.1 ((nStepL D z.1).expose s₀) q ≤ z.2)
    (q : (Q ◃^ x.1).B ((nStepL (f.lens ⊚ nStepL D f.grade) x.1).expose s₀)) :
    priceN pQ x.1 ((nStepL (f.lens ⊚ nStepL D f.grade) x.1).expose s₀) q ≤ x.2 := by
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨z₁, z₂⟩ := z
  obtain ⟨-, h₁, h₂⟩ := s
  change z₁ = f.grade * x₁ at h₁
  change x₂ = x₁ * f.cost + z₂ at h₂
  subst h₁ h₂
  have key : ∀ L : DynSystem S (Q ◃^ x₁),
      L = Lens.compNthMap f.lens x₁ ⊚ (mulIso P f.grade x₁).toLens ⊚ nStepL D (f.grade * x₁) →
      ∀ q : (Q ◃^ x₁).B (L.expose s₀), priceN pQ x₁ (L.expose s₀) q ≤ x₁ * f.cost + z₂ := by
    rintro L rfl q
    refine (priceN_compNthMap hf x₁ ((mulIso P f.grade x₁).toLens.toFunA
      ((nStepL D (f.grade * x₁)).expose s₀)) q).trans_le ?_
    rw [← priceN_mul]
    exact Nat.add_le_add_left (hD _) _
  exact key _ (run_demand D f.lens x₁) q

end
end CatCrypt.Crypto.CostDemandDouble
