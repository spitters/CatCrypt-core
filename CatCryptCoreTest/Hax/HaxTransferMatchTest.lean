/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Hax.HaxTransferMatch

/-!
# Tests of the descent rules for extracted case analysis and runtime helpers

One goal per leaf rule of `CatCryptCore.Hax.HaxTransferMatch`, each closed by `param_guard`
alone: a `match` on an `Option`, an `Except` and a pair on the extracted side against a model
`match` or projection, the identity helpers `Hax.clone`, `Hax.deref`, `Hax.to_vec`, the
Boolean helpers `Hax.band`, `Hax.bor`, `Hax.bnot`, and the comparisons `Hax.lt`, `Hax.le`,
`Hax.gt`, `Hax.ge` along the identity and along `Int.ofNat`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.HaxTransfer.MatchTest

open Transfer

variable (enc : ℕ → ℤ)

/-! ## Case analysis -/

/-- A `match` on an `Option`. -/
example (m : Option ℕ) (d : Option ℤ) [Related (Option.map enc) m d] (k : ℕ) (k' : ℤ)
    [Related enc k k'] :
    Related enc (match m with | some a => a | none => k)
      (match d with | some a => a | none => k') := by
  param_guard

/-- A `match` on an `Except`. -/
example (m : Except String ℕ) (d : Except String ℤ) [Related (Except.map enc) m d]
    (k : ℕ) (k' : ℤ) [Related enc k k'] :
    Related enc (match m with | .ok a => a | .error _ => k)
      (match d with | .ok a => a | .error _ => k') := by
  param_guard

/-- A destructuring `let` of a pair against a model `match`. -/
example (m : ℕ × ℕ) (d : ℤ × ℤ) [Related (Prod.map enc enc) m d] :
    Related enc (match m with | (_, b) => b) (match d with | (_, b) => b) := by
  param_guard

/-- A destructuring `let` of a pair against a model projection. -/
example (m : ℕ × ℕ) (d : ℤ × ℤ) [Related (Prod.map enc enc) m d] :
    Related enc m.1 (match d with | (a, _) => a) := by
  param_guard

/-! ## Identity helpers -/

/-- `Hax.clone`. -/
example (a : ℕ) (x : ℤ) [Related enc a x] : Related enc a (Hax.clone x) := by
  param_guard

/-- `Hax.deref`. -/
example (a : ℕ) (x : ℤ) [Related enc a x] : Related enc a (Hax.deref x) := by
  param_guard

/-- `Hax.to_vec`. -/
example (a : List ℕ) (x : List ℤ) [Related (List.map enc) a x] :
    Related (List.map enc) a (Hax.to_vec x) := by
  param_guard

/-! ## Boolean helpers -/

/-- `Hax.band`. -/
example (a b x y : Bool) [Related id a x] [Related id b y] :
    Related id (a && b) (Hax.band x y) := by
  param_guard

/-- `Hax.bor`. -/
example (a b x y : Bool) [Related id a x] [Related id b y] :
    Related id (a || b) (Hax.bor x y) := by
  param_guard

/-- `Hax.bnot`. -/
example (a x : Bool) [Related id a x] : Related id (!a) (Hax.bnot x) := by
  param_guard

/-! ## Comparisons -/

/-- `Hax.lt` along the identity. -/
example (a b x y : ℤ) [Related id a x] [Related id b y] :
    Related id (decide (a < b)) (Hax.lt x y) := by
  param_guard

/-- `Hax.le` along the identity. -/
example (a b x y : ℤ) [Related id a x] [Related id b y] :
    Related id (decide (a ≤ b)) (Hax.le x y) := by
  param_guard

/-- `Hax.gt` along the identity. -/
example (a b x y : ℤ) [Related id a x] [Related id b y] :
    Related id (decide (b < a)) (Hax.gt x y) := by
  param_guard

/-- `Hax.ge` along the identity. -/
example (a b x y : ℤ) [Related id a x] [Related id b y] :
    Related id (decide (b ≤ a)) (Hax.ge x y) := by
  param_guard

/-- `Hax.lt` along `Int.ofNat`. -/
example (a b : ℕ) (x y : ℤ) [Related Int.ofNat a x] [Related Int.ofNat b y] :
    Related id (decide (a < b)) (Hax.lt x y) := by
  param_guard

/-- `Hax.le` along `Int.ofNat`. -/
example (a b : ℕ) (x y : ℤ) [Related Int.ofNat a x] [Related Int.ofNat b y] :
    Related id (decide (a ≤ b)) (Hax.le x y) := by
  param_guard

/-- `Hax.gt` along `Int.ofNat`. -/
example (a b : ℕ) (x y : ℤ) [Related Int.ofNat a x] [Related Int.ofNat b y] :
    Related id (decide (b < a)) (Hax.gt x y) := by
  param_guard

/-- `Hax.ge` along `Int.ofNat`. -/
example (a b : ℕ) (x y : ℤ) [Related Int.ofNat a x] [Related Int.ofNat b y] :
    Related id (decide (b ≤ a)) (Hax.ge x y) := by
  param_guard

end CatCrypt.HaxTransfer.MatchTest
