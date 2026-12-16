/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Complexity.D.FreeNI
public import CatCryptCore.Complexity.D.FreeThmApps
public import CatCryptCore.Complexity.D.RespB

/-!
# Constant time as a free theorem of D

A term of D is constant time with respect to a set of secret finite ground types when its cost is
the same in any two environments that agree on the public variables, that is, in any two
environments related by the relation of the secret types (`BRel.secret`). The predicate states
the timing half of `Tm.free_noninterference` as a property of a term. A term that respects the
relation (`Tm.RespB`) satisfies it, and the predicate says no more than `Tm.RespB` states: the
cost is the number of ticks of the tree of D, and the secret reaches a primitive only through
operations that send related arguments to related results at equal cost.

## Main definitions

* `IsConstantTime` — the cost of a term agrees on environments related by the secret relation.

## Main results

* `IsConstantTime.of_respB` — a term that respects the secret relation is constant time;
* `Tm.cost_indep_of_secret` — a term with one secret variable in front of a public context has a
  cost that does not depend on the secret;
* `xdblT_isConstantTime` — x-only doubling is constant time.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Complexity.D

/-- A term is constant time with respect to the secret types `Sec`: its cost is the same in any
two environments related by the relation of the secret types, that is, environments that agree on
the public variables. -/
def IsConstantTime {Γ : List Ty} {τ : Ty} (Sec : FTy → Prop) (t : Tm Γ τ) : Prop :=
  ∀ {ρ δ : Env Γ}, EnvRelB (BRel.secret Sec) ρ δ → (t.eval ρ).cost = (t.eval δ).cost

/-- A term that respects the relation of the secret types is constant time. -/
theorem IsConstantTime.of_respB {Sec : FTy → Prop} {Γ : List Ty} {τ : Ty} {t : Tm Γ τ}
    (ht : t.RespB (BRel.secret Sec)) : IsConstantTime Sec t :=
  fun h => t.cost_eq_of_secret ht h

/-- The cost of a term that respects the relation of the secret types and has one secret variable
in front of a public context does not depend on the secret. -/
theorem Tm.cost_indep_of_secret {Sec : FTy → Prop} {s : FTy} (hs : Sec s) {Γ : List Ty}
    {τ : Ty} (t : Tm (.base s :: Γ) τ) (ht : t.RespB (BRel.secret Sec))
    (hΓ : ∀ σ ∈ Γ, σ.Pub Sec) (ρ : Env Γ) (k k' : s.den) :
    (t.eval (ρ.cons (τ := .base s) k)).cost = (t.eval (ρ.cons (τ := .base s) k')).cost :=
  (t.free_noninterference hs ht hΓ ρ k k').1

/-- Constant-time form of the same statement: for a term with one secret variable, the cost is a
function of the public context alone. -/
theorem IsConstantTime.cost_indep_secret {Sec : FTy → Prop} {s : FTy} (hs : Sec s)
    {Γ : List Ty} {τ : Ty} {t : Tm (.base s :: Γ) τ} (ht : IsConstantTime Sec t)
    (hΓ : ∀ σ ∈ Γ, σ.Pub Sec) (ρ : Env Γ) (k k' : s.den) :
    (t.eval (ρ.cons (τ := .base s) k)).cost = (t.eval (ρ.cons (τ := .base s) k')).cost :=
  ht ((EnvRelB.refl_of_pub hΓ ρ).cons (Or.inl hs))

/-- X-only doubling is constant time: its cost is the same in any two environments related by
the relation of the secret types, whichever finite ground types are secret. -/
theorem xdblT_isConstantTime {Sec : FTy → Prop} {g : FTy} :
    IsConstantTime Sec (FreeThmApps.xdblT g) := by
  refine IsConstantTime.of_respB ?_
  unfold FreeThmApps.xdblT
  resp_b

end CatCrypt.Complexity.D
