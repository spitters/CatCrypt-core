/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Concurrent.ChoreoReal2Costs
public import CatCryptCore.Crypto.UCSimulatorCostPot

/-!
# The potential time bound of the simulator of the asynchronous real system

The costed simulator `asyncSim.timed` (`ChoreoReal2Timed.lean`) has a potential time bound in
the sense of `MultiHybrid.Timed.PotentialBound` (`CatCryptCore/Crypto/UCSimulatorCostPot.lean`):
Canetti's polynomial time relative to import, stated with a potential on the states.

The invariant of a costed state is the shape with companion bounds
`AsyncStT.ShapeC s R i P` for some activation count `i` and price bound `P`
(`ChoreoReal2Costs.lean`), and its potential `asyncPot s R` is the least `i + P` over these
witnesses. An event `e` imports `1 + e.price`, the declared price `o.price` of an activation
`activate o` and `0` for every other event, and an answer `o` of the subroutine imports
`1 + o.length`. Every read price of `activate o` is at most `o.price` (`o.cost_le`), so the
event declares read prices at most its import (`ConcEv.priceLe_price`). By
`asyncSim.start_potential` and `asyncSim.answer_potential`, a step on `x` from a state of
potential `Φ` costs at most `a + b * (Φ + g x)` and returns states of potential at most
`Φ + g x`, where, with the cost parameters at most `T₀`, an operation at most `te`, appends at
most `t` and the look-ups in the initial environment at most `R`,

* `a = 20 * (s.stepW (T₀ + 2) te 4 (R + 2) + T₀ + R + 12) + 100 + (t + 5)`,
* `b = 20 * (s.stepWT + 3 * s.stepWQ + 10) + (2 * T₀ + 15)`.

The simulator passes on no import (`h = 0`). The size of an event is `1 + e.price` and that of
an output `1`, the values of the local language counted as atoms (`ConcEv.importSize`,
`ConcOut.importSize`); the imports are then linear in the size with the constant `1`
(`asyncSim.importLinear`). No module imports this file.

## Main definitions

* `ConcEv.price`: the price an event declares.
* `ConcEv.importSize`, `ConcOut.importSize`: the sizes of events and outputs.
* `asyncPot`: the potential of a costed state.
* `asyncSim.potentialBound`: the potential time bound of the costed simulator.

## Main results

* `ConcEv.priceLe_price`: an event declares read prices at most its price.
* `asyncSim.importLinear`: the imports are linear in the size.
* `asyncSim.actRun_le`: the time of a run of activations.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.SecureSynthesis

open CatCrypt.Core
open CatCrypt.Crypto.UCTransparent (MultiHybrid ImportSize ImportLinear)

variable {LL : LocalLang} {H K C : Type}

/-! ### Prices and sizes -/

/-- The price the event `e` declares: `o.price` for an activation `activate o`, `0` for every
other event. -/
def ConcEv.price : ConcEv LL H K → ℕ
  | .ev (.inr (.activate o)) => o.price
  | _ => 0

/-- An event declares read prices at most its price: every read price of an activation is at
most its declared price (`CostedOv.cost_le`). -/
theorem ConcEv.priceLe_price (e : ConcEv LL H K) : e.PriceLe e.price := by
  rcases e with (_ | _ | _ | o) | _ | _ | _ | _
  all_goals first | trivial | exact o.cost_le

/-- The size of an event: `1` plus its declared price, counted in unary; the values of the local
language it carries are atoms. -/
instance ConcEv.importSize : ImportSize (ConcEv LL H K) :=
  ⟨fun e => 1 + e.price, fun _ => Nat.le_add_right 1 _⟩

/-- The size of an output of the concurrent choreography: `1`, its values being atoms. -/
instance ConcOut.importSize : ImportSize (ConcOut LL H K C) :=
  ⟨fun _ => 1, fun _ => le_rfl⟩

/-- The size of a list of outputs is `1` plus its length. -/
theorem ConcOut.importSize_list (o : List (ConcOut LL H K C)) :
    ImportSize.size o = 1 + o.length := by
  change 1 + (o.map fun _ => 1).sum = 1 + o.length
  simp

/-! ### The potential -/

/-- The potential of a costed state of `asyncSim.timed`: the least `i + P` over the activation
counts `i` and price bounds `P` of its shapes with companion bounds `AsyncStT.ShapeC s R i P`. -/
noncomputable def asyncPot (s : CStmt LL H K C) (R : ℕ) (sp : AsyncStT LL H K C) : ℕ :=
  sInf {n | ∃ i P, i + P = n ∧ sp.ShapeC s R i P}

/-- A state with a shape has a potential at most `i + P`. -/
theorem asyncPot_le {s : CStmt LL H K C} {R i P : ℕ} {sp : AsyncStT LL H K C}
    (hs : sp.ShapeC s R i P) : asyncPot s R sp ≤ i + P :=
  Nat.sInf_le ⟨i, P, rfl, hs⟩

/-- A state with a shape has a shape whose `i + P` is its potential. -/
theorem asyncPot_spec {s : CStmt LL H K C} {R : ℕ} {sp : AsyncStT LL H K C}
    (hs : ∃ i P, sp.ShapeC s R i P) :
    ∃ i P, i + P = asyncPot s R sp ∧ sp.ShapeC s R i P := by
  obtain ⟨i, P, h⟩ := hs
  exact Nat.sInf_mem (s := {n | ∃ i P, i + P = n ∧ sp.ShapeC s R i P}) ⟨i + P, i, P, rfl, h⟩

section Pot

variable (w : PartyCorruption H K) (corrupt : H → Bool) (corruptCost : H → ℕ)
  (malicious : H → Bool) (maliciousCost : H → ℕ) (pc : Party H K → Bool)
  (pcCost : Party H K → ℕ) (untr : Label H → Bool) (untrCost : Label H → ℕ)
  (mal : Party H K → Bool) (malCost : Party H K → ℕ) [DecidableEq H] [DecidableEq K]
  (s : CStmt LL H K C) (ρ : Env LL) (ρCost : Var → ℕ)
  (hAppend : List (ConcOut LL H K C) → List (ConcOut LL H K C) → List (ConcOut LL H K C))
  (hAppendCost : List (ConcOut LL H K C) → List (ConcOut LL H K C) → ℕ)
  (evalCost : LL.Op → List LL.Val → ℕ) (choosesCost leaksCost : Party H K → ℕ)
  (pubCost : Label H → ℕ) (toBoolCost : LL.Val → ℕ)

/-- **The potential time bound of the simulator of the asynchronous real system.** With the
cost parameters at most `T₀`, an operation at most `te`, appends at most `t` and the look-ups
in the initial environment at most `R`, the costed simulator has the potential time bound with
the invariant `∃ i P, AsyncStT.ShapeC s R i P`, the potential `asyncPot s R`, the import
`1 + e.price` of an event `e` and `1 + o.length` of an answer `o`, no import passed on, and the
constants `a = 20 * (s.stepW (T₀ + 2) te 4 (R + 2) + T₀ + R + 12) + 100 + (t + 5)` and
`b = 20 * (s.stepWT + 3 * s.stepWQ + 10) + (2 * T₀ + 15)`. -/
noncomputable def asyncSim.potentialBound {T₀ te R t : ℕ} (hc : ∀ a, corruptCost a ≤ T₀)
    (hmal : ∀ a, maliciousCost a ≤ T₀) (hp : ∀ a, pcCost a ≤ T₀) (hu : ∀ a, untrCost a ≤ T₀)
    (hm : ∀ a, malCost a ≤ T₀) (hv : ∀ a, ρCost a ≤ R) (ht : ∀ a b, hAppendCost a b ≤ t)
    (he : ∀ a b, evalCost a b ≤ te) (hch : ∀ a, choosesCost a ≤ T₀) (hl : ∀ a, leaksCost a ≤ T₀)
    (hpu : ∀ a, pubCost a ≤ T₀) (hb : ∀ a, toBoolCost a ≤ T₀) :
    (asyncSim.timed w corrupt corruptCost malicious maliciousCost pc pcCost untr untrCost mal
        malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost pubCost
        toBoolCost).PotentialBound (fun e => 1 + e.price) (fun o => 1 + o.length) 0 0
      (20 * (s.stepW (T₀ + 2) te 4 (R + 2) + T₀ + R + 12) + 100 + (t + 5))
      (20 * (s.stepWT + 3 * s.stepWQ + 10) + (2 * T₀ + 15)) :=
  have hl₁ : ∀ a₀ a₁ b₀ b₁ x : ℕ, a₀ + b₀ * x ≤ a₀ + a₁ + (b₀ + b₁) * x :=
    fun _ _ _ _ _ => by rw [Nat.add_mul]; omega
  have hl₂ : ∀ a₀ a₁ b₀ b₁ x : ℕ, a₀ + b₀ * x ≤ a₁ + a₀ + (b₁ + b₀) * x :=
    fun _ _ _ _ _ => by rw [Nat.add_mul]; omega
  MultiHybrid.Timed.PotentialBound.ofZero (fun sp : AsyncStT LL H K C => ∃ i P, sp.ShapeC s R i P)
    (asyncPot s R)
    ⟨0, 0, asyncSim.init_shapeC w corrupt corruptCost malicious maliciousCost pc pcCost untr
      untrCost mal malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost pubCost
      toBoolCost hv⟩
    (fun sp e hs => by
      obtain ⟨i, P, hΦ, hsh⟩ := asyncPot_spec hs
      obtain ⟨hT, hR⟩ := asyncSim.start_potential w corrupt corruptCost malicious maliciousCost
        pc pcCost untr untrCost mal malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost
        leaksCost pubCost toBoolCost hc hmal hp hu hm hv ht he hch hl hpu hb sp hsh e e.price
        e.priceLe_price
      rw [hΦ] at hT hR
      refine ⟨hT.trans (hl₁ _ _ _ _ _), SPTree.Timed.allRet_mono (fun y hy => ?_) _ hR⟩
      obtain ⟨i', P', hy, hle⟩ := hy
      exact ⟨⟨i', P', hy⟩, (asyncPot_le hy).trans hle⟩)
    (fun sp o hs => by
      obtain ⟨i, P, hΦ, hsh⟩ := asyncPot_spec hs
      obtain ⟨⟨hT, hR⟩, -⟩ := asyncSim.answer_potential w corrupt corruptCost malicious
        maliciousCost pc pcCost untr untrCost mal malCost s ρ ρCost hAppend hAppendCost evalCost
        choosesCost leaksCost pubCost toBoolCost hc hmal hp hu hm hv ht sp hsh o
      rw [hΦ, show T₀ + T₀ + 15 = 2 * T₀ + 15 by omega] at hT
      rw [hΦ] at hR
      refine ⟨hT.trans (hl₂ _ _ _ _ _), SPTree.Timed.allRet_mono (fun y hy => ?_) _ hR⟩
      obtain ⟨i', P', hy, hle⟩ := hy
      exact ⟨⟨i', P', hy⟩, (asyncPot_le hy).trans hle⟩)
    (fun sp o hs => by
      obtain ⟨i, P, hΦ, hsh⟩ := asyncPot_spec hs
      obtain ⟨-, hT, hR⟩ := asyncSim.answer_potential w corrupt corruptCost malicious
        maliciousCost pc pcCost untr untrCost mal malCost s ρ ρCost hAppend hAppendCost evalCost
        choosesCost leaksCost pubCost toBoolCost hc hmal hp hu hm hv ht sp hsh o
      rw [hΦ, show T₀ + T₀ + 15 = 2 * T₀ + 15 by omega] at hT
      rw [hΦ] at hR
      refine ⟨hT.trans (hl₂ _ _ _ _ _), SPTree.Timed.allRet_mono (fun y hy => ?_) _ hR⟩
      obtain ⟨i', P', hy, hle⟩ := hy
      exact ⟨⟨i', P', hy⟩, (asyncPot_le hy).trans hle⟩)

omit [DecidableEq H] [DecidableEq K] in
/-- **The imports are linear in the size.** The import `1 + e.price` of an event is its size,
and the import `1 + o.length` of an answer is its size: the constant is `1`. -/
theorem asyncSim.importLinear :
    ImportLinear (fun e : ConcEv LL H K => 1 + e.price)
      (fun o : List (ConcOut LL H K C) => 1 + o.length) 1 :=
  ⟨fun _ => by rw [Nat.one_mul]; rfl, fun o => by rw [Nat.one_mul, ConcOut.importSize_list]⟩

/-- **The time of a run of the simulator.** With the constants of `asyncSim.potentialBound`, if
the `j`-th activation of the schedule `next` has a message of size at most `M j`, a run of `k`
activations from the initial state costs at most `k * a + b * k * (Φ₀ + ∑ j < k, M j)`, where
`Φ₀ = 0` is the potential of the initial state. -/
theorem asyncSim.actRun_le {T₀ te R t : ℕ} (hc : ∀ a, corruptCost a ≤ T₀)
    (hmal : ∀ a, maliciousCost a ≤ T₀) (hp : ∀ a, pcCost a ≤ T₀) (hu : ∀ a, untrCost a ≤ T₀)
    (hm : ∀ a, malCost a ≤ T₀) (hv : ∀ a, ρCost a ≤ R) (ht : ∀ a b, hAppendCost a b ≤ t)
    (he : ∀ a b, evalCost a b ≤ te) (hch : ∀ a, choosesCost a ≤ T₀) (hl : ∀ a, leaksCost a ≤ T₀)
    (hpu : ∀ a, pubCost a ≤ T₀) (hb : ∀ a, toBoolCost a ≤ T₀)
    (next : ℕ → AsyncStT LL H K C → Option (IEv LL H K ⊕ List (ConcOut LL H K C)) →
      ConcEv LL H K ⊕ List (ConcOut LL H K C) ⊕ List (ConcOut LL H K C))
    (M : ℕ → ℕ)
    (hM : ∀ j sp o, Sum.elim ImportSize.size (Sum.elim ImportSize.size ImportSize.size)
      (next j sp o) ≤ M j) (k : ℕ) (o : Option (IEv LL H K ⊕ List (ConcOut LL H K C))) :
    SPTree.Timed.stepTime ((asyncSim.timed w corrupt corruptCost malicious maliciousCost pc
        pcCost untr untrCost mal malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost
        leaksCost pubCost toBoolCost).actRun next 0 k
        (asyncSim.timed w corrupt corruptCost malicious maliciousCost pc pcCost untr untrCost mal
          malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost pubCost
          toBoolCost).init o) ≤
      k * (20 * (s.stepW (T₀ + 2) te 4 (R + 2) + T₀ + R + 12) + 100 + (t + 5)) +
        (20 * (s.stepWT + 3 * s.stepWQ + 10) + (2 * T₀ + 15)) * k *
          (0 + 1 * ∑ j ∈ Finset.range k, M j) := by
  have h0 : asyncPot s R (asyncSim.timed w corrupt corruptCost malicious maliciousCost pc pcCost
      untr untrCost mal malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost
      pubCost toBoolCost).init = 0 :=
    Nat.le_zero.1 (asyncPot_le (asyncSim.init_shapeC w corrupt corruptCost malicious
      maliciousCost pc pcCost untr untrCost mal malCost s ρ ρCost hAppend hAppendCost evalCost
      choosesCost leaksCost pubCost toBoolCost hv))
  have h := (asyncSim.potentialBound w corrupt corruptCost malicious maliciousCost pc pcCost
    untr untrCost mal malCost s ρ ρCost hAppend hAppendCost evalCost choosesCost leaksCost
    pubCost toBoolCost hc hmal hp hu hm hv ht he hch hl hpu hb).actRun_le_of_importLinear
    asyncSim.importLinear next M hM k o
  change _ ≤ _ + _ * _ * (asyncPot s R _ + _) at h
  rwa [h0] at h

end Pot

end CatCrypt.SecureSynthesis
