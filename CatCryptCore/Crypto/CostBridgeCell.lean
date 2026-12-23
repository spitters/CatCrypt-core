/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCCostSys
public import CatCryptCore.Crypto.ProtBicatTimed
public import CatCryptCore.Category.ProtBicatSys
import all CatCryptCore.Core.SPTreeTimed
import all CatCryptCore.Core.SPTreeTimedOps

/-!
# Efficient 2-cells of the protocol bicategory as costed systems

An exact 2-cell `f : ProtMor P Q` of `ProtBicat SPComp` is efficient (`ProtMor.Eff`) when its
simulator `f.sim` has a cost bound in the query-cost model. By `spKleisliTime_iff_costBounded`
such a bound `t` gives a time certificate `SPKleisliCert f.sim` of time at most `t`, whose
costed trees have bounded families of continuation times (`SPTree.Timed.TimeBdd`). This file
turns that certificate into cost certificates `CostCert` of the reactive systems of
`UCCostSys`, so that the 2-cell gives morphisms of `SysCat` in `costedAt`.

The simulator `simWrapSim ev f.sim hsim` of `ProtMor.realizesSim_toSys` acts on the output of
the system below it by `leakMap f.sim`. Its simulated world over a system `X` is step equivalent
to the cascade of `X` with the one-state system `leakSys f.sim`, whose step is `leakMap f.sim`.

## Main results

* `SPKleisliCert.leakStep`: a certificate of `sim` gives a certificate of the step of
  `leakSys sim` at the same time.
* `CostCert.leakSys`, `CostCert.stateless`: the certificates of `leakSys sim` and of
  `Sys.stateless π` at the grade `(t, 0)`.
* `costedAt_leakSys_of_costBounded`, `UCMonad.ProtMor.Eff.costed_leakSys`,
  `UCMonad.ProtMorε.Timed.costedAt_leakSys`: the leak map of an efficient 2-cell of time `t` is a
  morphism of `SysCat` in `costedAt t 0`.
* `costedAt_simWrap_withSub`: the simulated world of `simWrap sim` over a system certified at
  `(a, b)` is in `costedAt (a + t + kSeq) b`.
* `UCMonad.ProtObj.costedAt_toSys`: the system of a 1-cell whose protocol has a certificate.

## Scope

The second component of the grade is `0`: the systems have one state and the certificate
bounds every input uniformly. The field `CostCert.timeBdd` is discharged by
`SPKleisliCert.timeBdd`, which the query-cost bound of `SPComp` contains, so no hypothesis
beyond `ProtMor.Eff` is needed. Realization behind the simulator with a costed form
(`RealizesSimC`) needs the costed form `simWrapSim.timed` of `ProtBicatReactiveTimed.lean`, outside
the import closure of this file; `CostBridgeSim.lean` states it.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCCostSys

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent
open CategoryTheory

variable {hon out L L' τ : Type}

/-- The one-state system that applies `sim` to the leak branch of an optional one-shot
result. -/
noncomputable def leakSys (sim : L → SPComp L') :
    Sys Unit (Option (out ⊕ L)) (Option (out ⊕ L')) where
  init := ()
  step _ o := SPComp.map (fun r => ((), r)) (leakMap sim o)

/-- The certificate of a precomposite `fun a => f (h a)`: the tree of `f` at `h a`. -/
def _root_.CatCrypt.Core.SPKleisliCert.comap {α β γ : Type} {f : α → SPComp β}
    (c : SPKleisliCert f) (h : γ → α) : SPKleisliCert (fun a => f (h a)) where
  tree a := c.tree (h a)
  erases a := c.erases (h a)
  time := c.time
  time_le a := c.time_le (h a)
  timeBdd a := c.timeBdd (h a)

/-- The certificate of the step of `leakSys sim` from a certificate of `sim`: leaves at time
`0` on the branches without a leak, the tree of `sim` on the leak branch. -/
noncomputable def _root_.CatCrypt.Core.SPKleisliCert.leakStep {sim : L → SPComp L'} (c : SPKleisliCert sim) :
    SPKleisliCert (fun p : Unit × Option (out ⊕ L) =>
      SPComp.map (fun r => ((), r)) (leakMap sim p.2)) where
  tree p := match p.2 with
    | none => (0, .ret ((), none))
    | some (.inl x) => (0, .ret ((), some (.inl x)))
    | some (.inr l) => SPTree.Timed.delay (c.tree l).1
        ((c.tree l).2.bind fun r => (0, .ret ((), some (.inr r))))
  erases p := by
    rcases p with ⟨u, _ | x | l⟩
    · simp [leakMap, SPComp.map, SPComp.pure_bind, SPTree.Timed.erase_ret, SPTree.compile_ret]
    · simp [leakMap, mapSum_inl, SPComp.map, SPComp.pure_bind, SPTree.Timed.erase_ret,
        SPTree.compile_ret]
    · simp only [SPTree.Timed.delay]
      rw [SPTree.Timed.erase_bind, SPTree.compile_bind, c.erases]
      simp [leakMap, mapSum_inr, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind,
        SPTree.Timed.erase_ret, SPTree.compile_ret]
  time := c.time
  time_le p := by
    rcases p with ⟨u, _ | x | l⟩
    · simp [SPTree.Timed.stepTime, SPTree.Timed.time_ret]
    · simp [SPTree.Timed.stepTime, SPTree.Timed.time_ret]
    · have h1 := SPTree.Timed.bind_ret_stepTime_le (c.tree l)
        (fun r : L' => ((), (some (.inr r) : Option (out ⊕ L'))))
      have h2 := c.time_le l
      simp only [SPTree.Timed.stepTime_delay]
      omega
  timeBdd p := by
    rcases p with ⟨u, _ | x | l⟩
    · exact SPTree.Timed.timeBdd_ret _
    · exact SPTree.Timed.timeBdd_ret _
    · exact SPTree.Timed.TimeBdd.bind (T := 0) (c.timeBdd l) (fun _ => SPTree.Timed.timeBdd_ret _)
        (fun _ => by simp [SPTree.Timed.stepTime, SPTree.Timed.time_ret])

namespace CostCert

/-- The certificate of `leakSys sim` at the grade `(c.time, 0)`. -/
noncomputable def leakSys {sim : L → SPComp L'} (c : SPKleisliCert sim) :
    CostCert (UCCostSys.leakSys (out := out) sim) c.time 0 :=
  ofKleisliCert () c.leakStep

/-- The certificate of the stateless system of `π` at the grade `(c.time, 0)`. -/
noncomputable def stateless {α : Type} {π : hon → SPComp α} (c : SPKleisliCert π) :
    CostCert (Sys.stateless π) c.time 0 :=
  ofKleisliCert () ((c.comap Prod.snd).bind (SPKleisliCert.pureMap fun r => ((), some r)))

end CostCert

/-- A cost bound `t` of `sim` puts the leak map in `costedAt t 0`. -/
theorem costedAt_leakSys_of_costBounded {sim : L → SPComp L'} {t : ℕ}
    (h : UCMonad.costBounded (T := SPComp) t sim) :
    costedAt t 0 (⟦⟨Unit, leakSys (out := out) sim⟩⟧ :
      (⟨Option (out ⊕ L)⟩ : SysCat) ⟶ ⟨Option (out ⊕ L')⟩) := by
  obtain ⟨c, hc⟩ := spKleisliTime_iff.1 ((spKleisliTime_iff_costBounded sim t).2 h)
  exact ⟨_, rfl, ⟨(CostCert.leakSys c).mono hc le_rfl⟩⟩

/-- The simulated world of `simWrap sim` over `X` is step equivalent to the cascade of `X`
with `leakSys sim`. -/
theorem simWrap_withSub_stepEq (sim : L → SPComp L') (hsim : ∀ l, SPComp.NoFail (sim l))
    (X : Sys τ hon (Option (out ⊕ L))) :
    Sys.StepEq (⟨Unit × τ, (simWrap sim hsim).withSub X⟩ : SysObj _ _)
      ⟨τ × Unit, X.seq (leakSys sim)⟩ :=
  (Sys.StepMapOn.of_step (fun t => (t.2, ())) rfl fun t e => by
    rw [simWrap_withSub_step, Sys.seq_step]
    simp [leakSys, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]).stepEq

/-- **The simulated world is costed.** Over a system certified at `(a, b)`, the simulated world
of `simWrap sim` for a simulator of cost bound `t` is in `costedAt (a + t + kSeq) b`. -/
theorem costedAt_simWrap_withSub {sim : L → SPComp L'} (hsim : ∀ l, SPComp.NoFail (sim l))
    {X : Sys τ hon (Option (out ⊕ L))} {a b t : ℕ} (cX : CostCert X a b)
    (h : UCMonad.costBounded (T := SPComp) t sim) :
    costedAt (a + t + CostCert.kSeq) b
      (⟦⟨Unit × τ, (simWrap sim hsim).withSub X⟩⟧ :
        (⟨hon⟩ : SysCat) ⟶ ⟨Option (out ⊕ L')⟩) := by
  obtain ⟨c, hc⟩ := spKleisliTime_iff.1 ((spKleisliTime_iff_costBounded sim t).2 h)
  refine ⟨⟨τ × Unit, X.seq (leakSys sim)⟩,
    (Quotient.sound (simWrap_withSub_stepEq sim hsim X)).symm, ⟨?_⟩⟩
  simpa using (cX.seq ((CostCert.leakSys c).mono hc le_rfl))

end CatCrypt.Crypto.UCCostSys

namespace UCMonad

open CatCrypt.Core CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCCostSys

variable {hon out : Type}

/-- **An efficient 2-cell gives a costed system.** The leak map of the simulator of an efficient
exact 2-cell is a cost-bounded morphism of `SysCat`. -/
theorem ProtMor.Eff.costed_leakSys {P Q : ProtObj SPComp hon out} {f : ProtMor P Q}
    (h : f.Eff) :
    costed (⟦⟨Unit, leakSys (out := out) f.sim⟩⟧ :
      (⟨Option (out ⊕ P.iface)⟩ : SysCat) ⟶ ⟨Option (out ⊕ Q.iface)⟩) := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, 0, costedAt_leakSys_of_costBounded ht⟩

/-- The leak map of the simulator of an approximate 2-cell of time `t` is in `costedAt t 0`. -/
theorem ProtMorε.Timed.costedAt_leakSys {P Q : ProtObj SPComp hon out} {ε : ENNReal}
    {f : ProtMorε P Q ε} {t : ℕ} (h : f.Timed t) :
    costedAt t 0 (⟦⟨Unit, leakSys (out := out) f.sim⟩⟧ :
      (⟨Option (out ⊕ P.iface)⟩ : SysCat) ⟶ ⟨Option (out ⊕ Q.iface)⟩) :=
  costedAt_leakSys_of_costBounded h

/-- The system of a 1-cell whose protocol has a certificate is in `costedAt c.time 0`. -/
theorem ProtObj.costedAt_toSys {b : Type} (P : ProtObj SPComp hon b)
    (c : SPKleisliCert P.prot) :
    costedAt c.time 0 (⟦⟨Unit, P.toSys⟩⟧ :
      (⟨hon⟩ : SysCat) ⟶ ⟨Option (b ⊕ P.iface)⟩) :=
  ⟨_, rfl, ⟨CostCert.stateless c⟩⟩

end UCMonad
