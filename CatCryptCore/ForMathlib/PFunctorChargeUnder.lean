/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import PolyFun.PFunctor.Free.WP.Charge

/-!
# The charge reading restricted to allowed answers

PolyFun's `OpSpec.chargeUnder c allows` is the worst-case charge reading of `FreeM P` in which a
call at `a` costs `c a` and is followed by the worst continuation over the answers `b` with
`allows a b`, the answers a handler of the call can return; with `allows` true everywhere it is
`OpSpec.charge c` (`OpSpec.chargeUnder_true`). PolyFun proves its fold rule at a call, at a leaf and
at a conditional (`PFunctor.FreeM.wpFold_chargeUnder_liftBind_le_iff`,
`PFunctor.FreeM.wpFold_chargeUnder_pure_le`, `PFunctor.FreeM.wpFold_chargeUnder_liftBind_le`,
`PFunctor.FreeM.wpFold_chargeUnder_bind_le_add`, `PFunctor.FreeM.wpFold_ite_le_max_enat`,
`PFunctor.FreeM.wpFold_dite_le_max_enat`) and the roll bound
(`PFunctor.FreeM.isRollBound_iff_wpFold_chargeUnder_true`). The results below are the bind clause
with a demonic invariant and the arithmetic on `ℕ∞` of the clauses.

## Main results

* `PFunctor.FreeM.wpFold_chargeUnder_le_add_of_demonicUnder` — a postcondition bounded by `k` at the
  allowed returns adds at most `k` to the charge fold
* `PFunctor.FreeM.wpFold_chargeUnder_bind_le` — the bind clause: bounds on `x` and, at the returns
  of `x` satisfying a demonic invariant, on `f`, add to a bound on `x.bind f`
* `PFunctor.FreeM.wpFold_demonicUnder_true` — the trivial leaf invariant
-/

@[expose] public section

set_option autoImplicit false

universe uA uB w uX uY

namespace PFunctor

namespace FreeM

variable {P : PFunctor.{uA, uB}} {α : Type uB}

/-- A postcondition bounded by `k` at the returns satisfying `I`, where every allowed return of
`x` satisfies `I`, adds at most `k` to the charge fold of `x`. -/
theorem wpFold_chargeUnder_le_add_of_demonicUnder {X : Type*} (c : P.A → ℕ∞)
    (allows : (a : P.A) → P.B a → Prop) {x : FreeM P X} {post : X → ℕ∞} {I : X → Prop}
    {k : ℕ∞} (hI : wpFold (OpSpec.demonicUnder allows) x I) (hpost : ∀ a, I a → post a ≤ k) :
    wpFold (OpSpec.chargeUnder c allows) x post ≤
      wpFold (OpSpec.chargeUnder c allows) x (fun _ => 0) + k :=
  (wpFold_chargeUnder_le_costUnder_add hI post).trans (add_le_add le_rfl (iSup₂_le hpost))

/-- The bind clause of the charge fold: bounds `m` on `x` and `n` on `f a` at every return `a`
satisfying `I`, where every allowed return of `x` satisfies `I`, bound `x.bind f` by `m + n`. -/
theorem wpFold_chargeUnder_bind_le {X Y : Type*} (c : P.A → ℕ∞)
    (allows : (a : P.A) → P.B a → Prop) {x : FreeM P X} {f : X → FreeM P Y} {I : X → Prop}
    {m n : ℕ∞} (hx : wpFold (OpSpec.chargeUnder c allows) x (fun _ => 0) ≤ m)
    (hf : ∀ a, I a → wpFold (OpSpec.chargeUnder c allows) (f a) (fun _ => 0) ≤ n)
    (hI : wpFold (OpSpec.demonicUnder allows) x I) :
    wpFold (OpSpec.chargeUnder c allows) (x.bind f) (fun _ => 0) ≤ m + n :=
  (costUnder_bind_le_of_wpFold (f := f) hI).trans (add_le_add hx (iSup₂_le hf))

/-! ## The clauses of the fold rule

Each clause bounds the charge fold of a program by a natural number cast to `ℕ∞` from the
bounds of its parts, so that a bound computed clause by clause is a term of `ℕ`. -/

section Rule

variable {X Y : Type uX}

/-- The cast of naturals into `ℕ∞` is monotone. -/
theorem enat_natCast_le {m n : ℕ} (h : m ≤ n) : (m : ℕ∞) ≤ (n : ℕ∞) := by
  exact_mod_cast h

/-- Every return satisfies the trivial invariant. -/
theorem wpFold_demonicUnder_true (allows : (a : P.A) → P.B a → Prop) (x : FreeM P X) :
    wpFold (OpSpec.demonicUnder allows) x (fun _ => True) := by
  induction x with
  | pure a => trivial
  | lift_bind a r ih => exact fun b _ => ih b

/-- A natural number below a fold bounded by `m` is at most `m`. -/
theorem natCast_le_of_le_trans {a m : ℕ} {w' : ℕ∞} (h₁ : (a : ℕ∞) ≤ w') (h₂ : w' ≤ (m : ℕ∞)) :
    a ≤ m := by
  exact_mod_cast h₁.trans h₂

/-- A summand of a fold bounded by `n` is bounded by `n`: `s = d + w` and `s ≤ n` give `w ≤ n`
(the charge fold of the tree of a step-prefixed tree is at most the charge fold of the step-prefixed
tree). -/
theorem enat_le_of_add_eq {s w' : ℕ∞} {d n : ℕ} (hs : s = (d : ℕ∞) + w') (h : s ≤ (n : ℕ∞)) :
    w' ≤ (n : ℕ∞) :=
  le_trans (by rw [hs]; exact le_add_self) h

/-- The arithmetic of a step: `X = ca + w` with `ca ≤ m` and `w ≤ n` gives `X ≤ m + n`. -/
theorem enat_eq_add_le {X' w' : ℕ∞} {ca m n : ℕ} (hX : X' = (ca : ℕ∞) + w') (hc : ca ≤ m)
    (hn : w' ≤ (n : ℕ∞)) : X' ≤ ((m + n : ℕ) : ℕ∞) := by
  rw [hX, Nat.cast_add]
  exact add_le_add (enat_natCast_le hc) hn

/-- A bound `m ≤ n` weakens a bound of a fold. -/
theorem wpFold_le_natCast_of_le {w' : ℕ∞} {m n : ℕ} (h : w' ≤ (m : ℕ∞))
    (hmn : m ≤ n) : w' ≤ (n : ℕ∞) :=
  h.trans (enat_natCast_le hmn)

/-- The arithmetic of a split tick: `X = ca + w` and `s = d + w` with `ca = e + d`, `e ≤ m` and
`s ≤ n` give `X ≤ m + n`. -/
theorem enat_split_le {X' s w' : ℕ∞} {ca e d m n : ℕ} (hX : X' = (ca : ℕ∞) + w')
    (hs : s = (d : ℕ∞) + w') (hc : ca = e + d) (he : e ≤ m) (hn : s ≤ (n : ℕ∞)) :
    X' ≤ ((m + n : ℕ) : ℕ∞) := by
  rw [hX, hc, Nat.cast_add, add_assoc, ← hs, Nat.cast_add]
  exact add_le_add (enat_natCast_le he) hn

/-- The arithmetic of a tick split twice: `X = ca + w`, `s = d + w`, `s = u`, `v = d' + u`
with `ca = e + d' + d`, `e ≤ m` and `v ≤ n` give `X ≤ m + n`. -/
theorem enat_split₂_le {X' s w' u v : ℕ∞} {ca e d d' m n : ℕ} (hX : X' = (ca : ℕ∞) + w')
    (hs : s = (d : ℕ∞) + w') (hsu : s = u) (hv : v = (d' : ℕ∞) + u) (hc : ca = e + d' + d)
    (he : e ≤ m) (hn : v ≤ (n : ℕ∞)) : X' ≤ ((m + n : ℕ) : ℕ∞) := by
  rw [hX, hc, Nat.cast_add, Nat.cast_add, add_assoc, add_assoc, ← hs, hsu, ← hv, Nat.cast_add]
  exact add_le_add (enat_natCast_le he) hn

end Rule

end FreeM

end PFunctor
