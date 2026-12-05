/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.OracleSimulation

/-!
# Oracle adversaries whose queries satisfy a predicate

`AllQ P A` states that every query of the oracle adversary `A`, on every path, satisfies `P`.
The predicate is kept by sequential composition and by simulation whose programs at the queries
of `P` ask queries of `P'`; a run of such an adversary keeps an invariant of the oracle state
that the calls at `P` keep, and two oracles that agree at the queries of `P` give the same run.

## Main definitions

* `OracleAdv.AllQ` — every query on every path satisfies a predicate

## Main results

* `OracleAdv.AllQ.true_pred`, `OracleAdv.AllQ.bind`, `OracleAdv.AllQ.simulate`
* `OracleAdv.AllQ.run_inv` — a run keeps an invariant kept by the calls at the predicate
* `OracleAdv.AllQ.run_eq` — oracles that agree at the predicate give the same run
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.OracleAdv

variable {Q R Q' R' β σ : Type}

/-- Every query of the oracle adversary, on every path, satisfies `P`. -/
def AllQ (P : Q → Prop) : OracleAdv Q R β → Prop
  | .ret _ => True
  | .rand _ k => ∀ b, AllQ P (k b)
  | .query q k => P q ∧ ∀ a, AllQ P (k a)

namespace AllQ

/-- Every adversary satisfies the predicate that holds of all queries. -/
theorem true_pred (A : OracleAdv Q R β) : AllQ (fun _ => True) A := by
  induction A with
  | ret a => trivial
  | rand p k ih => exact ih
  | query q k ih => exact ⟨trivial, ih⟩

/-- The queries of a sequential composition. -/
theorem bind {P : Q → Prop} {β' : Type} {X : OracleAdv Q R β} {f : β → OracleAdv Q R β'}
    (hX : AllQ P X) (hf : ∀ b, AllQ P (f b)) : AllQ P (X.bind f) := by
  induction X with
  | ret a => exact hf a
  | rand p k ih => exact fun c => ih c (hX c)
  | query d k ih => exact ⟨hX.1, fun r => ih r (hX.2 r)⟩

/-- The queries of a simulation whose programs at the queries of `P` ask queries of `P'`. -/
theorem simulate {P : Q → Prop} {P' : Q' → Prop} {impl : σ → Q → OracleAdv Q' R' (R × σ)}
    (himpl : ∀ s d, P d → AllQ P' (impl s d)) {X : OracleAdv Q R β} (hX : AllQ P X) (s : σ) :
    AllQ P' (OracleAdv.simulate impl X s) := by
  induction X generalizing s with
  | ret a => trivial
  | rand p k ih => exact fun c => ih c (hX c) s
  | query d k ih => exact bind (himpl s d hX.1) fun x => ih x.1 (hX.2 x.1) x.2

/-- A program whose queries satisfy `P` keeps an invariant kept by the calls at `P`. -/
theorem run_inv {S : Type} (O : S → Q → PMF (R × S)) (Inv : S → Prop) (P : Q → Prop)
    (hO : ∀ s q, Inv s → P q → ∀ x ∈ (O s q).support, Inv x.2) (X : OracleAdv Q R β)
    (hX : AllQ P X) (s : S) (hs : Inv s) : ∀ x ∈ (OracleAdv.run O X s).support, Inv x.2 := by
  induction X generalizing s with
  | ret a =>
    intro x hx
    simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    exact hs
  | rand p f ih =>
    intro x hx
    simp only [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hx
    obtain ⟨b, -, hb⟩ := hx
    exact ih b (hX b) s hs x hb
  | query q f ih =>
    intro x hx
    simp only [OracleAdv.run_query, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    exact ih y.1 (hX.2 y.1) y.2 (hO s q hs hX.1 y hy) x hx

/-- Two oracles that agree on every query satisfying `P` give the same run of an adversary
whose queries all satisfy `P`. -/
theorem run_eq {S : Type} (P : Q → Prop) (O O' : S → Q → PMF (R × S))
    (hO : ∀ s d, P d → O s d = O' s d) (A : OracleAdv Q R β) (hA : AllQ P A) (s : S) :
    OracleAdv.run O A s = OracleAdv.run O' A s := by
  induction A generalizing s with
  | ret a => rfl
  | rand p k ih =>
    simp only [OracleAdv.run_rand]
    exact congrArg p.bind (funext fun b => ih b (hA b) s)
  | query d k ih =>
    simp only [OracleAdv.run_query, hO s d hA.1]
    exact congrArg (O' s d).bind (funext fun x => ih x.1 (hA.2 x.1) x.2)

end AllQ

end CatCrypt.Crypto.OracleAdv
