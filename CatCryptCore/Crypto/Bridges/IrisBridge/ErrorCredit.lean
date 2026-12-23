/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Iris.Instances.IProp.Instance
public import Iris.BI.Algebra
public import Iris.Algebra.Auth
public import Iris.Algebra.Numbers
public import Mathlib.Basic.NNReal.Basic
public import CatCryptCore.Crypto.Bridges.IrisBridge.HeapAlgebra

@[expose] public section

set_option autoImplicit false

/-!
# Error credits as an iris resource (the Eris construction)

The error-credit resource `↯ ε` of Eris (also used by Approxis), built in iris-lean: a
splittable, spendable budget of nonnegative reals, with an authoritative
supply. Mirrors the later-credit construction
(`Iris.Instances.Lib.LaterCredits`) with carrier `ℝ≥0` instead of `Nat`:
the camera is the auth of the additive monoid of credits; the "credits sum
below 1" discipline of Eris is enforced against the *supply* (an
`ec_supply εs ∗ ↯ε ⊢ ⌜ε ≤ εs⌝` bound consumed at adequacy time), not by
camera validity — which is also how the budget behaves in the Approxis
adequacy statement.

CatCrypt's grades (`liftRApprox`, `rHoareApprox`) live in `ℝ≥0∞`; credits
are deliberately `ℝ≥0` (the camera needs cancellative addition, which `∞`
breaks), with the coercion `ℝ≥0 → ℝ≥0∞` applied at the adequacy interface.

## Main definitions

* `ErrCredit` (= `ℝ≥0`), its `UCMRA` via `CommMonoidLike`
* `ErrGpreS` / `ErrGS` — ghost-state classes; `↯ ε` (scoped) and `ec_supply`

## Main results

* `ec_split` (`↯(ε₁+ε₂) ⊣⊢ ↯ε₁ ∗ ↯ε₂`), `ec_zero`, `ec_weaken`
* `ec_supply_bound` — the fragment is bounded by the supply
* `ec_decrease_supply` / `ec_increase_supply` — spending and minting

## References

* Aguirre, Haselwarter, de Medeiros, Li, Gregersen, Tassarotti, Birkedal,
  *Error Credits: Resourceful Reasoning about Error Bounds for Higher-Order
  Probabilistic Programs* (Eris), ICFP 2024, doi:10.1145/3674635 — the `↯` resource
* Haselwarter, Li, Aguirre, Gregersen, Tassarotti, Birkedal, *Approximate Relational
  Reasoning for Higher-Order Probabilistic Programs* (Approxis), POPL 2025,
  doi:10.1145/3704877 — the relational use of the same resource
* `Iris.Instances.Lib.LaterCredits` — the construction mirrored here
-/

namespace CatCrypt.Crypto.IrisBridge

open _root_.Std (Associative Commutative LeftIdentity LawfulLeftIdentity)
open Iris OFE COFE Iris.BI Auth CommMonoidLike
open scoped NNReal

/-! ## The credit carrier and its camera -/

/-- Error credits: nonnegative reals under addition. -/
abbrev ErrCredit : Type := ℝ≥0

scoped instance : Associative (Add.add (α := ErrCredit)) := ⟨add_assoc⟩
scoped instance : Commutative (Add.add (α := ErrCredit)) := ⟨add_comm⟩
scoped instance : LeftIdentity (Add.add (α := ErrCredit)) (0 : ErrCredit) where
scoped instance : LawfulLeftIdentity (Add.add (α := ErrCredit)) (0 : ErrCredit) := ⟨zero_add⟩
scoped instance : LeftCancelAdd ErrCredit := ⟨fun h => add_left_cancel h⟩

scoped instance : COFE ErrCredit := COFE.ofDiscrete _
scoped instance : OFE.Discrete ErrCredit := ⟨fun h => h⟩
scoped instance : CMRA ErrCredit := CommMonoidLike.instCMRA
scoped instance : UCMRA ErrCredit := CommMonoidLike.instUCMRA
scoped instance : CMRA.Discrete ErrCredit := CommMonoidLike.instDiscrete

/-! ## Ghost-state classes -/

/-- `GF` contains the error-credit camera. -/
class ErrGpreS (GF : BundledGFunctors) where
  err_elem : ElemG GF (AuthURF (constOF ErrCredit))

attribute [reducible, instance] ErrGpreS.err_elem

/-- Error-credit ghost state: the camera plus a fixed supply name. -/
class ErrGS (GF : BundledGFunctors) extends ErrGpreS GF where
  err_name : GName

section Definitions

variable {GF : BundledGFunctors} [EC : ErrGS GF]

/-- Ownership of `ε` error credits. -/
def ec (ε : ErrCredit) : IProp GF :=
  iOwn (E := EC.err_elem) EC.err_name (◯ ε)

@[inherit_doc] scoped notation:max "↯ " ε:40 => ec ε

/-- The authoritative credit supply (lives in the adequacy plumbing, not in
program specifications). -/
def ec_supply (εs : ErrCredit) : IProp GF :=
  iOwn (E := EC.err_elem) EC.err_name (● εs)

end Definitions

/-! ## Operations -/

section Operations

variable {GF : BundledGFunctors} [EC : ErrGS GF]

/-- Credits split and join along addition. -/
theorem ec_split {ε₁ ε₂ : ErrCredit} :
    ↯ (ε₁ + ε₂) ⊣⊢@{IProp GF} ↯ ε₁ ∗ ↯ ε₂ := by
  simp only [ec]
  refine .trans ?_ iOwn_op
  exact .rfl

/-- Zero credits are free. -/
theorem ec_zero : ⊢@{IProp GF} |==> ↯ 0 :=
  iOwn_unit (ε := UCMRA.unit)

/-- Credits weaken: `ε' ≤ ε` credits can be carved out of `ε`. -/
theorem ec_weaken {ε : ErrCredit} (ε' : ErrCredit) (h : ε' ≤ ε) :
    ⊢@{IProp GF} ↯ ε -∗ ↯ ε' := by
  obtain ⟨k, rfl⟩ := exists_add_of_le h
  iintro H
  ihave ⟨H, _⟩ := ec_split $$ H
  iexact H

/-- The fragment is bounded by the supply: owning `↯ε` against supply `εs`
forces `ε ≤ εs`. This is the bound the adequacy theorem consumes (and the
Eris "credits stay below 1" discipline: keep `εs < 1` in the supply). -/
theorem ec_supply_bound {ε εs : ErrCredit} :
    ⊢@{IProp GF} ec_supply εs -∗ ↯ ε -∗ ⌜ε ≤ εs⌝ := by
  iintro Hsupp Hcred
  icases iOwn_op $$ [Hsupp Hcred] with H
  · unfold ec ec_supply
    isplitl [Hsupp] <;> iassumption
  ihave H := iOwn_cmraValid $$ H
  ihave ⟨%H, H2⟩ := auth_both_validI εs ε $$ H
  ipureintro
  obtain ⟨k, rfl⟩ := H
  exact le_add_right le_rfl

/-- Spending: `ε` credits are consumed from a supply of `ε + εs`. -/
theorem ec_decrease_supply {ε εs : ErrCredit} :
    ⊢@{IProp GF} ec_supply (ε + εs) -∗ ↯ ε -∗ |==> ec_supply εs := by
  iintro H1 H2
  imod iOwn_update_op (E := EC.err_elem)
    (auth_update (leftCancelAdd_local_update
      (show (ε + εs) + 0 = εs + ε by rw [add_zero, add_comm])))
    $$ [H1 H2] with H
  · unfold ec ec_supply
    isplitl [H1] <;> iassumption
  icases iOwn_op $$ H with ⟨H, _⟩
  imodintro
  unfold ec_supply; iexact H

/-- Minting: the supply can grow by `ε`, handing out `↯ ε`. -/
theorem ec_increase_supply (ε εs : ErrCredit) :
    ec_supply εs ⊢@{IProp GF} |==> (ec_supply (ε + εs) ∗ ↯ ε) := by
  unfold ec ec_supply
  iintro H
  imod iOwn_update $$ H with Hown
  · exact auth_update_alloc (leftCancelAdd_local_update (y := 0)
      (x' := (ε + εs)) (y' := ε)
      (show εs + ε = (ε + εs) + 0 by rw [add_zero, add_comm]))
  icases iOwn_op $$ Hown with ⟨Hm, _⟩
  iframe

end Operations

end CatCrypt.Crypto.IrisBridge
