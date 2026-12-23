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
# Multi-call hybrids as demand lenses composed with runs

A deterministic multi-call hybrid `π` with at most `π.fuel + 1` calls per activation, run
against a deterministic costed subroutine `X` (`MultiHybrid.withSub`), is a lens out of the
`(π.fuel + 1)`-th substitution power of the interface of `X`, composed with the run of
`π.fuel + 1` steps of the machine of `X`. The interface `callPoly ρ EG OG` of a costed
subroutine exposes a stored state `ρ` and a table of answers with their costs, and takes a new
stored state with a call or an idle move. The stored state carries the state of the hybrid along
the run, and the idle move pads an activation that makes fewer calls. The sequential composite
of two multi-call hybrids is the composite demand `demandComp` at the product of the numbers of
calls, and the grade of a costed subroutine is carried to the grade of the composite with the
numbers of calls multiplied.

## Main definitions

* `callPoly`, `callPrice`, `DetSub`, `DetSub.machine`: the interface of a costed deterministic
  subroutine, the price of a direction, and the machine of a subroutine.
* `DetSub.ofFun`: the subroutine of a function at cost `1` per call.
* `DetMulti`, `DetMulti.toMulti`, `DetMulti.withSubDet`: deterministic multi-call hybrids, as
  multi-call hybrids, and the subroutine they form with a subroutine.
* `idlePath`, `DetMulti.runOut`, `DetMulti.runPath`, `DetMulti.demandLens`: the lens of a
  multi-call hybrid, demanding `fuel + 1` steps.
* `assocL`, `demandClock`, `DetSub.Graded`.

## Main results

* `toMulti_withSub`: `MultiHybrid.withSub` of a deterministic hybrid over a deterministic
  subroutine is the system of `DetMulti.withSubDet`.
* `demandLens_run`, `withSub_step_eq_run`: the machine of `π.withSubDet X` is `demandLens π ρ`
  after the run of `fuel + 1` steps of the machine of `X`, and so is an activation of
  `MultiHybrid.withSub`.
* `nStepL_comp_assocL`, `machine_hstep`, `inv_nStepL_update`, `cost_withSubDet_le`.
* `run_withSubDet`, `price_withSubDet_run_le`, `sq_withSubDet`: runs of `l` activations are runs
  of `(fuel + 1) * l` subroutine steps, their price, and the square of the clock.
* `withSub_ofFun`: the keyed-function example of `sq_prf`.
* `toMulti_withSub_seq`, `seq_demandComp`: the composite of two multi-call hybrids is
  `demandComp` after the run of
  `(fuel₁ + 1) * (fuel₂ + 1)` subroutine steps.
* `graded_withSubDet`, `graded_seq`: the grade of `π.withSubDet X`, and of the composite of two
  hybrids, from the grade of `X`.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCCostSys CatCrypt.Container PFunctor
open CatCrypt.Crypto.CostCoreMachine CategoryTheory

namespace CatCrypt.Crypto.CostDemandDouble
noncomputable section

/-- Composition of lenses, written so that it does not overlap the notation of linear maps. -/
local infixr:75 " ⊚ " => PFunctor.Lens.comp

variable {ρ σ τ E O EG OG : Type}

/-! ## 1. Costed deterministic subroutines and their machines -/

/-- The interface of a costed subroutine with a stored state `ρ`: a position is the stored
state and a table of answers with their costs; a direction is a new stored state and a call
(`some g`) or an idle move (`none`). -/
def callPoly (ρ EG OG : Type) : PFunctor.{0, 0} :=
  ⟨ρ × (EG → OG × ℕ), fun _ => ρ × Option EG⟩

/-- The price of a direction of `callPoly`: the cost of the call, and `0` for an idle move. -/
def callPrice (a : (callPoly ρ EG OG).A) (d : (callPoly ρ EG OG).B a) : ℕ :=
  d.2.elim 0 fun g => (a.2 g).2

/-- A deterministic subroutine with state `τ` and a cost per call. -/
structure DetSub (τ EG OG : Type) where
  /-- Initial state. -/
  init : τ
  /-- One call: new state and answer. -/
  step : τ → EG → τ × OG
  /-- The cost of a call. -/
  cost : τ → EG → ℕ

/-- The probabilistic system of a deterministic subroutine. -/
def DetSub.toSys (X : DetSub τ EG OG) : Sys τ EG OG where
  init := X.init
  step t g := SPComp.pure (X.step t g)

/-- The machine of a subroutine with a stored state `ρ`: it exposes the stored state and the
table of answers with their costs; a direction stores its state and makes its call, or keeps the
state of the subroutine on an idle move. -/
def DetSub.machine (ρ : Type) (X : DetSub τ EG OG) : DynSystem (ρ × τ) (callPoly ρ EG OG) :=
  (fun st => (st.1, fun g => ((X.step st.2 g).2, X.cost st.2 g))) ⇆
    fun st d => (d.1, d.2.elim st.2 fun g => (X.step st.2 g).1)

/-- The grade `(a, b)` of a subroutine at the invariant `Inv`: a call from a state of `Inv j`
costs at most `a + b * j` and leads to a state of `Inv (j + 1)`. -/
def DetSub.Graded (X : DetSub τ EG OG) (Inv : ℕ → τ → Prop) (a b : ℕ) : Prop :=
  Inv 0 X.init ∧ ∀ j t g, Inv j t → X.cost t g ≤ a + b * j ∧ Inv (j + 1) (X.step t g).1

/-- The subroutine of a function, at cost `1` per call. -/
def DetSub.ofFun (F : EG → OG) : DetSub Unit EG OG where
  init := ()
  step t g := (t, F g)
  cost _ _ := 1

/-- The subroutine of a function has the grade `(1, 0)`. -/
theorem DetSub.graded_ofFun (F : EG → OG) : (DetSub.ofFun F).Graded (fun _ _ => True) 1 0 :=
  ⟨trivial, fun _ _ _ _ => ⟨by simp [DetSub.ofFun], trivial⟩⟩

/-! ## 2. Deterministic multi-call hybrids -/

/-- A deterministic multi-call hybrid: the data of `MultiHybrid` with point-mass steps. -/
structure DetMulti (σ E O EG OG : Type) where
  /-- Initial state. -/
  init : σ
  /-- The number of calls per activation is at most `fuel + 1`. -/
  fuel : ℕ
  /-- From an outer event, the first call or the outer output. -/
  start : σ → E → σ × (EG ⊕ O)
  /-- From an answer, the next call or the outer output. -/
  resume : σ → OG → σ × (EG ⊕ O)
  /-- From the answer to the last allowed call, the outer output. -/
  finish : σ → OG → σ × O

namespace DetMulti

/-- The multi-call hybrid of a deterministic one. -/
def toMulti (π : DetMulti σ E O EG OG) : MultiHybrid σ E O EG OG where
  init := π.init
  fuel := π.fuel
  start s e := SPComp.pure (π.start s e)
  resume s o := SPComp.pure (π.resume s o)
  finish s o := SPComp.pure (π.finish s o)
  start_noFail _ _ := SPComp.pure_noFail _
  resume_noFail _ _ := SPComp.pure_noFail _
  finish_noFail _ _ := SPComp.pure_noFail _

/-- The rest of an activation from the decision `d`, with `n` calls allowed after the next one:
final hybrid state, subroutine state and output (the deterministic `MultiHybrid.drive`). -/
def drive (π : DetMulti σ E O EG OG) (X : DetSub τ EG OG) :
    ℕ → σ → EG ⊕ O → τ → σ × τ × O
  | _, s, .inr o, t => (s, t, o)
  | 0, s, .inl g, t =>
    ((π.finish s (X.step t g).2).1, (X.step t g).1, (π.finish s (X.step t g).2).2)
  | n + 1, s, .inl g, t =>
    drive π X n (π.resume s (X.step t g).2).1 (π.resume s (X.step t g).2).2 (X.step t g).1

/-- The cost of the rest of an activation: the sum of the costs of its calls. -/
def driveCost (π : DetMulti σ E O EG OG) (X : DetSub τ EG OG) : ℕ → σ → EG ⊕ O → τ → ℕ
  | _, _, .inr _, _ => 0
  | 0, _, .inl g, t => X.cost t g
  | n + 1, s, .inl g, t =>
    X.cost t g + driveCost π X n (π.resume s (X.step t g).2).1 (π.resume s (X.step t g).2).2
      (X.step t g).1

/-- The subroutine formed by `π` running with `X`: an activation is a run of `π` with at most
`fuel + 1` calls of `X`, and its cost is the sum of the costs of the calls. -/
def withSubDet (π : DetMulti σ E O EG OG) (X : DetSub τ EG OG) : DetSub (σ × τ) E O where
  init := (π.init, X.init)
  step st e :=
    (((π.drive X π.fuel (π.start st.1 e).1 (π.start st.1 e).2 st.2).1,
      (π.drive X π.fuel (π.start st.1 e).1 (π.start st.1 e).2 st.2).2.1),
      (π.drive X π.fuel (π.start st.1 e).1 (π.start st.1 e).2 st.2).2.2)
  cost st e := π.driveCost X π.fuel (π.start st.1 e).1 (π.start st.1 e).2 st.2

/-- The rest of an activation of `π.toMulti` over `X.toSys` is the point mass at `π.drive`. -/
theorem toMulti_drive (π : DetMulti σ E O EG OG) (X : DetSub τ EG OG) :
    ∀ n s d t, π.toMulti.drive X.toSys n s d t = SPComp.pure (π.drive X n s d t) := by
  intro n
  induction n with
  | zero => rintro s (g | o) t <;> simp [MultiHybrid.drive, drive, toMulti, DetSub.toSys]
  | succ n ih =>
    rintro s (g | o) t
    · change SPComp.bind (SPComp.pure (X.step t g)) (fun q => SPComp.bind
        (SPComp.pure (π.resume s q.2)) fun r => π.toMulti.drive X.toSys n r.1 r.2 q.1) = _
      simp only [SPComp.pure_bind]
      exact ih _ _ _
    · simp [MultiHybrid.drive, drive]

/-- **`withSub` of a deterministic hybrid.** The multi-call hybrid of `π` running with the system
of `X` is the system of the subroutine `π.withSubDet X`. -/
theorem toMulti_withSub (π : DetMulti σ E O EG OG) (X : DetSub τ EG OG) :
    π.toMulti.withSub X.toSys = (π.withSubDet X).toSys := by
  simp only [MultiHybrid.withSub, toMulti_drive]
  simp [toMulti, withSubDet, DetSub.toSys, SPComp.pure_bind]

end DetMulti

/-! ## 3. The demand lens of a multi-call hybrid -/

/-- The path of idle moves that store `(r, s)` at every step. -/
def idlePath (r : ρ) (s : σ) :
    (m : ℕ) → (T : (callPoly (ρ × σ) EG OG ◃^ m).A) → (callPoly (ρ × σ) EG OG ◃^ m).B T
  | 0, _ => ⟨⟩
  | m + 1, ⟨_, f⟩ => ⟨((r, s), none), idlePath r s m (f ((r, s), none))⟩

namespace DetMulti

/-- The output of the rest of an activation from the decision `d`, read off a position of the
run of `m + 1` steps, along the path that stores `r`. -/
def runOut (π : DetMulti σ E O EG OG) (r : ρ) :
    (m : ℕ) → σ → EG ⊕ O → (callPoly (ρ × σ) EG OG ◃^ (m + 1)).A → O
  | _, _, .inr o, _ => o
  | 0, s, .inl g, ⟨a, _⟩ => (π.finish s (a.2 g).1).2
  | m + 1, s, .inl g, ⟨a, f⟩ =>
    runOut π r m (π.resume s (a.2 g).1).1 (π.resume s (a.2 g).1).2
      (f ((r, (π.resume s (a.2 g).1).1), some g))

/-- The path of the rest of an activation from the decision `d`: each call stores `r` and the
state of the hybrid after its answer, and the moves after the output are idle. -/
def runPath (π : DetMulti σ E O EG OG) (r : ρ) :
    (m : ℕ) → σ → EG ⊕ O → (T : (callPoly (ρ × σ) EG OG ◃^ (m + 1)).A) →
      (callPoly (ρ × σ) EG OG ◃^ (m + 1)).B T
  | m, s, .inr _, T => idlePath r s (m + 1) T
  | 0, s, .inl g, ⟨a, _⟩ => ⟨((r, (π.finish s (a.2 g).1).1), some g), ⟨⟩⟩
  | m + 1, s, .inl g, ⟨a, f⟩ =>
    ⟨((r, (π.resume s (a.2 g).1).1), some g),
      runPath π r m (π.resume s (a.2 g).1).1 (π.resume s (a.2 g).1).2
        (f ((r, (π.resume s (a.2 g).1).1), some g))⟩

/-- **The demand lens of a multi-call hybrid.** A lens that demands a run of `fuel + 1` steps of
a costed subroutine whose stored state is `ρ × σ`, and offers a costed subroutine whose stored
state is `ρ`. At a run with stored state `(r, s)` at its root, the table answers the event `e`
with the output of the hybrid from `s` and the price of its path; the direction `(r', some e)`
is the path of the activation on `e` storing `r'`, and `(r', none)` is the idle path. -/
def demandLens (π : DetMulti σ E O EG OG) (ρ : Type) :
    Lens (callPoly (ρ × σ) EG OG ◃^ (π.fuel + 1)) (callPoly ρ E O) :=
  (fun T => (T.1.1.1, fun e =>
      (π.runOut T.1.1.1 π.fuel (π.start T.1.1.2 e).1 (π.start T.1.1.2 e).2 T,
        priceN callPrice (π.fuel + 1) T
          (π.runPath T.1.1.1 π.fuel (π.start T.1.1.2 e).1 (π.start T.1.1.2 e).2 T)))) ⇆
    fun T d => d.2.elim (idlePath d.1 T.1.1.2 (π.fuel + 1) T) fun e =>
      π.runPath d.1 π.fuel (π.start T.1.1.2 e).1 (π.start T.1.1.2 e).2 T

end DetMulti

/-- The reassociation of states `(ρ × σ) × τ ≃ ρ × (σ × τ)`, as a lens of state systems. -/
def assocL (ρ σ τ : Type) : Lens (selfMonomial ((ρ × σ) × τ)) (selfMonomial (ρ × (σ × τ))) :=
  (fun x => (x.1.1, x.1.2, x.2)) ⇆ fun _ y => ((y.1, y.2.1), y.2.2)

/-- An idle path leaves the subroutine in its state and stores `(r, s)`. -/
theorem update_idlePath (X : DetSub τ EG OG) (r : ρ) (s : σ) :
    ∀ (m : ℕ) (st : (ρ × σ) × τ),
      (nStepL (X.machine (ρ × σ)) (m + 1)).update st
        (idlePath r s (m + 1) ((nStepL (X.machine (ρ × σ)) (m + 1)).expose st)) =
          ((r, s), st.2) := by
  intro m
  induction m with
  | zero => intro st; rfl
  | succ m ih => intro st; exact ih _

/-- An idle path costs nothing. -/
theorem price_idlePath (X : DetSub τ EG OG) (r : ρ) (s : σ) :
    ∀ (m : ℕ) (st : (ρ × σ) × τ),
      priceN callPrice m ((nStepL (X.machine (ρ × σ)) m).expose st)
        (idlePath r s m ((nStepL (X.machine (ρ × σ)) m).expose st)) = 0 := by
  intro m
  induction m with
  | zero => intro st; rfl
  | succ m ih => intro st; exact (Nat.zero_add _).trans (ih _)

namespace DetMulti

variable (π : DetMulti σ E O EG OG) (X : DetSub τ EG OG) (r : ρ)

/-- The output read off the run of the machine is the output of `π.drive`. -/
theorem runOut_nStepL : ∀ (m : ℕ) (s : σ) (d : EG ⊕ O) (st : (ρ × σ) × τ),
    π.runOut r m s d ((nStepL (X.machine (ρ × σ)) (m + 1)).expose st) =
      (π.drive X m s d st.2).2.2 := by
  intro m
  induction m with
  | zero => rintro s (g | o) st <;> rfl
  | succ m ih => rintro s (g | o) st
                 · exact ih _ _ _
                 · rfl

/-- The run of the machine along the path of an activation ends at the state of `π.drive`. -/
theorem update_runPath : ∀ (m : ℕ) (s : σ) (d : EG ⊕ O) (st : (ρ × σ) × τ),
    (nStepL (X.machine (ρ × σ)) (m + 1)).update st
        (π.runPath r m s d ((nStepL (X.machine (ρ × σ)) (m + 1)).expose st)) =
      ((r, (π.drive X m s d st.2).1), (π.drive X m s d st.2).2.1) := by
  intro m
  induction m with
  | zero => rintro s (g | o) st
            · rfl
            · exact update_idlePath X r s 0 st
  | succ m ih => rintro s (g | o) st
                 · exact ih _ _ _
                 · exact update_idlePath X r s (m + 1) st

/-- The price of the path of an activation is the cost of `π.drive`. -/
theorem price_runPath : ∀ (m : ℕ) (s : σ) (d : EG ⊕ O) (st : (ρ × σ) × τ),
    priceN callPrice (m + 1) ((nStepL (X.machine (ρ × σ)) (m + 1)).expose st)
        (π.runPath r m s d ((nStepL (X.machine (ρ × σ)) (m + 1)).expose st)) =
      π.driveCost X m s d st.2 := by
  intro m
  induction m with
  | zero => rintro s (g | o) st
            · exact Nat.add_zero _
            · exact price_idlePath X r s 1 st
  | succ m ih => rintro s (g | o) st
                 · exact congrArg (X.cost st.2 g + ·) (ih _ _ _)
                 · exact price_idlePath X r s (m + 2) st

/-- **A multi-call hybrid is a demand lens composed with a run.** The machine of the subroutine
`π.withSubDet X` with stored state `ρ`, read through the reassociation of states, is the demand
lens of `π` after the run of `fuel + 1` steps of the machine of `X` with stored state
`ρ × σ`. -/
theorem demandLens_run :
    π.demandLens ρ ⊚ nStepL (X.machine (ρ × σ)) (π.fuel + 1) =
      (π.withSubDet X).machine ρ ⊚ assocL ρ σ τ := by
  refine Lens.ext_mapObj _ _ fun st => ?_
  obtain ⟨⟨r, s⟩, t⟩ := st
  refine Sigma.ext ?_ (heq_of_eq (funext fun d => ?_))
  · exact congrArg (Prod.mk r) (funext fun e => Prod.ext (π.runOut_nStepL X r _ _ _ ((r, s), t))
      (π.price_runPath X r _ _ _ ((r, s), t)))
  · obtain ⟨r', _ | e⟩ := d
    · exact update_idlePath X r' s π.fuel ((r, s), t)
    · exact π.update_runPath X r' _ _ _ ((r, s), t)

/-- **`withSub` as a demand lens after a run.** An activation of the multi-call hybrid of `π` over
the system of `X`, from the state `(s, t)` on the event `e`, is the point mass at the output and
the state of the demand lens of `π` after the run of `fuel + 1` steps of the machine of `X`, at
any stored state `r`. -/
theorem withSub_step_eq_run (r : ρ) (s : σ) (t : τ) (e : E) :
    (π.toMulti.withSub X.toSys).step (s, t) e =
      SPComp.pure
        ((((π.demandLens ρ ⊚ nStepL (X.machine (ρ × σ)) (π.fuel + 1)).toFunB ((r, s), t)
            (r, some e)).1.2,
          ((π.demandLens ρ ⊚ nStepL (X.machine (ρ × σ)) (π.fuel + 1)).toFunB ((r, s), t)
            (r, some e)).2),
         (((π.demandLens ρ ⊚ nStepL (X.machine (ρ × σ)) (π.fuel + 1)).toFunA ((r, s), t)).2
            e).1) := by
  rw [toMulti_withSub, demandLens_run]
  rfl

end DetMulti

/-! ## 4. Runs, prices and grades -/

/-- The clock of a demand of `k` steps at cost `c` of its own. -/
def demandClock (k c : ℕ) : Clocked Unit Unit := ⟨id, fun _ => k, fun _ => c⟩

/-- The reassociation of states commutes with runs. -/
theorem nStepL_comp_assocL {α β γ : Type} {P : PFunctor.{0, 0}} (D : DynSystem (α × (β × γ)) P)
    (n : ℕ) : nStepL (D ⊚ assocL α β γ) n = nStepL D n ⊚ assocL α β γ := by
  have key : ∀ (n : ℕ) (x : (α × β) × γ),
      (⟨(nStepL (D ⊚ assocL α β γ) n).expose x, (nStepL (D ⊚ assocL α β γ) n).update x⟩ :
        (P ◃^ n).Obj ((α × β) × γ)) =
      ⟨(nStepL D n).expose (x.1.1, x.1.2, x.2), fun q =>
        (fun y : α × (β × γ) => ((y.1, y.2.1), y.2.2))
          ((nStepL D n).update (x.1.1, x.1.2, x.2) q)⟩ := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      exact congrArg
        (fun Z : (d : P.B (D.expose (x.1.1, x.1.2, x.2))) → (P ◃^ n).Obj ((α × β) × γ) =>
        (⟨⟨D.expose (x.1.1, x.1.2, x.2), fun d => (Z d).1⟩, fun q => (Z q.1).2 q.2⟩ :
          (P ◃^ (n + 1)).Obj ((α × β) × γ)))
        (funext fun d => ih _)
  exact Lens.ext_mapObj _ _ fun x => key n x

/-- The machine of a subroutine of grade `(a, b)` meets the hypothesis of `priceN_nStepL_le` at
the price `callPrice`, at the invariant `∃ i ≤ j, Inv i` that idle moves keep. -/
theorem machine_hstep {X : DetSub τ EG OG} {Inv : ℕ → τ → Prop} {a b : ℕ}
    (hX : X.Graded Inv a b) :
    ∀ j (st : ρ × τ) (d : (callPoly ρ EG OG).B ((X.machine ρ).expose st)),
      (∃ i ≤ j, Inv i st.2) →
        callPrice ((X.machine ρ).expose st) d ≤ a + b * j ∧
          ∃ i ≤ j + 1, Inv i ((X.machine ρ).update st d).2 := by
  rintro j st ⟨r, _ | g⟩ ⟨i, hi, h⟩
  · exact ⟨Nat.zero_le _, i, by omega, h⟩
  · obtain ⟨hc, hn⟩ := hX.2 i st.2 g h
    exact ⟨hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left b hi) a), i + 1, by omega, hn⟩

/-- An invariant kept by every step is reached after `n` steps at index `j + n`. -/
theorem inv_nStepL_update {S : Type} {P : PFunctor.{0, 0}} (D : DynSystem S P)
    (Inv : ℕ → S → Prop) (hstep : ∀ j s d, Inv j s → Inv (j + 1) (D.update s d)) :
    ∀ (n j : ℕ) (s : S), Inv j s → ∀ q, Inv (j + n) ((nStepL D n).update s q) := by
  intro n
  induction n with
  | zero => intro j s hs q; exact hs
  | succ n ih =>
    intro j s hs q
    obtain ⟨d, q⟩ := q
    have h := ih (j + 1) (D.update s d) (hstep j s d hs) q
    rw [show j + 1 + n = j + (n + 1) by omega] at h
    exact h

namespace DetMulti

variable (π : DetMulti σ E O EG OG) (X : DetSub τ EG OG)

/-- **Runs of a multi-call hybrid.** A run of `l` activations of `π.withSubDet X` is the run of
`(fuel + 1) * l` steps of the machine of `X`, regrouped into `l` blocks of `fuel + 1` steps and
read through `l` copies of the demand lens (`run_demand`). -/
theorem run_withSubDet (l : ℕ) :
    nStepL ((π.withSubDet X).machine ρ ⊚ assocL ρ σ τ) l =
      Lens.compNthMap (π.demandLens ρ) l ⊚ (mulIso _ (π.fuel + 1) l).toLens ⊚
        nStepL (X.machine (ρ × σ)) ((π.fuel + 1) * l) := by
  rw [← demandLens_run]
  exact run_demand _ _ _

/-- **The price of a run of activations.** Over a subroutine of grade `(a, b)`, a run of `l`
blocks of `fuel + 1` steps of its machine costs at most the bound of a run of
`(fuel + 1) * l` steps (`price_run_blocks`). -/
theorem price_withSubDet_run_le {Inv : ℕ → τ → Prop} {a b : ℕ} (hX : X.Graded Inv a b)
    (l j : ℕ) (st : (ρ × σ) × τ) (hs : ∃ i ≤ j, Inv i st.2)
    (q : ((callPoly (ρ × σ) EG OG ◃^ (π.fuel + 1)) ◃^ l).B
      ((nStepL (nStepL (X.machine (ρ × σ)) (π.fuel + 1)) l).expose st)) :
    priceN (priceN callPrice (π.fuel + 1)) l
        ((nStepL (nStepL (X.machine (ρ × σ)) (π.fuel + 1)) l).expose st) q ≤
      ((π.fuel + 1) * l) * (a + b * (j + (π.fuel + 1) * l)) :=
  price_run_blocks _ _ (fun j st => ∃ i ≤ j, Inv i st.2) a b (machine_hstep hX) _ _ j st hs q

/-- **The cost of an activation as a composite clock.** Over a subroutine of grade `(a, b)`, an
activation of `π.withSubDet X` from a subroutine state of `Inv i`, `i ≤ j`, costs at most the
cost of the clock of `fuel + 1` calls after the clock of a call at the bound at `j + fuel + 1`. -/
theorem cost_withSubDet_le {Inv : ℕ → τ → Prop} {a b : ℕ} (hX : X.Graded Inv a b)
    (j i : ℕ) (hi : i ≤ j) (s : σ) (t : τ) (ht : Inv i t) (e : E) :
    (π.withSubDet X).cost (s, t) e ≤
      ((demandClock (π.fuel + 1) 0).comp (stepClock (a + b * (j + (π.fuel + 1))))).cost () := by
  have h := priceN_nStepL_le (X.machine (PUnit × σ)) callPrice (fun j st => ∃ i ≤ j, Inv i st.2)
    a b (machine_hstep hX) (π.fuel + 1) j ((PUnit.unit, s), t) ⟨i, hi, ht⟩
    (π.runPath PUnit.unit π.fuel (π.start s e).1 (π.start s e).2 _)
  rw [price_runPath] at h
  change π.driveCost X π.fuel (π.start s e).1 (π.start s e).2 t ≤ _
  simpa [Clocked.comp, demandClock, stepClock] using h

/-- **The square of a run of activations.** `l` activations at the clock of `fuel + 1` calls
make `(fuel + 1) * l` calls of the subroutine, whose run has the price bound of
`price_withSubDet_run_le`. -/
theorem sq_withSubDet (c a b j l : ℕ) :
    DSq (l, l * c + ((π.fuel + 1) * l) * (a + b * (j + (π.fuel + 1) * l)))
      (demandClock (π.fuel + 1) c) (demandClock (π.fuel + 1) c)
      ((π.fuel + 1) * l, ((π.fuel + 1) * l) * (a + b * (j + (π.fuel + 1) * l))) :=
  sq_run (demandClock (π.fuel + 1) c) l _

/-- **The grade of a multi-call hybrid.** Over a subroutine of grade `(a, b)`, the subroutine
`π.withSubDet X` has the grade `(k * (a + b * k), k * k * b)` with `k = fuel + 1`, at the
invariant that the subroutine has made at most `k * j` calls after `j` activations. -/
theorem graded_withSubDet {Inv : ℕ → τ → Prop} {a b : ℕ} (hX : X.Graded Inv a b) :
    (π.withSubDet X).Graded (fun j st => ∃ i ≤ (π.fuel + 1) * j, Inv i st.2)
      ((π.fuel + 1) * (a + b * (π.fuel + 1))) ((π.fuel + 1) * (π.fuel + 1) * b) := by
  refine ⟨⟨0, Nat.zero_le _, hX.1⟩, ?_⟩
  rintro j ⟨s, t⟩ e ⟨i, hi, h⟩
  constructor
  · have hc := π.cost_withSubDet_le X hX i i le_rfl s t h e
    simp only [Clocked.comp, demandClock, stepClock] at hc
    nlinarith [Nat.mul_le_mul_left ((π.fuel + 1) * b) hi]
  · have hn := inv_nStepL_update (X.machine (PUnit × σ)) (fun j st => ∃ i ≤ j, Inv i st.2)
      (fun j st d hs => (machine_hstep hX j st d hs).2) (π.fuel + 1) i ((PUnit.unit, s), t)
      ⟨i, le_rfl, h⟩ (π.runPath PUnit.unit π.fuel (π.start s e).1 (π.start s e).2 _)
    rw [update_runPath] at hn
    obtain ⟨i', hi', h'⟩ := hn
    exact ⟨i', by grind, h'⟩

/-- **The grade of the composite of two multi-call hybrids.** Over a subroutine of grade
`(a, b)`, the composite of `π₁` and `π₂` has the grade of `graded_withSubDet` applied twice:
the coefficient of the activation index is `(k₁ * k₂) ^ 2 * b`, with the multiplied number of
calls `k₁ * k₂`. -/
theorem graded_seq {σ₂ E₂ O₂ : Type} (π₂ : DetMulti σ₂ E₂ O₂ E O) {Inv : ℕ → τ → Prop} {a b : ℕ}
    (hX : X.Graded Inv a b) :
    (π₂.withSubDet (π.withSubDet X)).Graded
      (fun j st => ∃ i ≤ (π₂.fuel + 1) * j, ∃ i' ≤ (π.fuel + 1) * i, Inv i' st.2.2)
      ((π₂.fuel + 1) * ((π.fuel + 1) * (a + b * (π.fuel + 1)) +
        (π.fuel + 1) * (π.fuel + 1) * b * (π₂.fuel + 1)))
      ((π₂.fuel + 1) * (π₂.fuel + 1) * ((π.fuel + 1) * (π.fuel + 1) * b)) :=
  π₂.graded_withSubDet _ (π.graded_withSubDet X hX)

/-- **`withSub` of the composite.** The multi-call hybrid of `π₂` over the multi-call hybrid of
`π₁` over the system of `X` is the system of `π₂.withSubDet (π₁.withSubDet X)`. -/
theorem toMulti_withSub_seq {σ₂ E₂ O₂ : Type} (π₂ : DetMulti σ₂ E₂ O₂ E O) :
    π₂.toMulti.withSub (π.toMulti.withSub X.toSys) = (π₂.withSubDet (π.withSubDet X)).toSys := by
  rw [toMulti_withSub, toMulti_withSub]

/-- **The keyed-function example.** Over the function system `Sys.ofFun F` with a call at cost
`1`, the multi-call hybrid of `π` is the system of `π.withSubDet (DetSub.ofFun F)`, and an
activation costs at most the composite clock of `fuel + 1` calls at cost `1`, the right edge of
`sq_prf`. -/
theorem withSub_ofFun (F : EG → OG) (s : σ) (e : E) :
    π.toMulti.withSub (Sys.ofFun F) = (π.withSubDet (DetSub.ofFun F)).toSys ∧
      (π.withSubDet (DetSub.ofFun F)).cost (s, ()) e ≤
        ((demandClock (π.fuel + 1) 0).comp (stepClock 1)).cost () := by
  refine ⟨π.toMulti_withSub (DetSub.ofFun F), ?_⟩
  have h := π.cost_withSubDet_le (DetSub.ofFun F) (DetSub.graded_ofFun F) 0 0 le_rfl s () trivial e
  simpa using h

/-- **The composite of two multi-call hybrids is a composite demand.** The machine of the
composite of `π₁` over `X` and `π₂` over the result, read through the reassociations of states,
is `demandComp` of the two demand lenses after the run of `(fuel₁ + 1) * (fuel₂ + 1)` steps of the
machine of `X`. -/
theorem seq_demandComp {σ₂ E₂ O₂ : Type} (π₂ : DetMulti σ₂ E₂ O₂ E O) :
    ((π₂.withSubDet (π.withSubDet X)).machine ρ ⊚ assocL ρ σ₂ (σ × τ)) ⊚ assocL (ρ × σ₂) σ τ =
      demandComp (π₂.demandLens ρ) (π.demandLens (ρ × σ₂)) ⊚
        nStepL (X.machine ((ρ × σ₂) × σ)) ((π.fuel + 1) * (π₂.fuel + 1)) := by
  rw [← π₂.demandLens_run (π.withSubDet X), Lens.comp_assoc, ← nStepL_comp_assocL,
    ← π.demandLens_run X, use_comp]

end DetMulti

end
end CatCrypt.Crypto.CostDemandDouble
