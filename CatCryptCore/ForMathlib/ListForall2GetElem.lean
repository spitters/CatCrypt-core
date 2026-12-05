/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.Data.List.Forall2

/-!
# Lists related entry by entry, read at an index

`List.forall₂_getElem?` states that two lists related by `List.Forall₂ R` have `Option.Rel R`
related entries `l₁[j]?` and `l₂[j]?` at every index `j`, including the indices beyond both
lengths. It belongs next to `List.forall₂_iff_get` in `Mathlib/Data/List/Forall2.lean`.

## Main results

* `List.forall₂_getElem?` — entries of `Forall₂`-related lists are `Option.Rel`-related
-/

@[expose] public section

set_option autoImplicit false

namespace List

/-- Lists related entry by entry have related entries at every index. -/
theorem forall₂_getElem? {α α' : Type*} {R : α → α' → Prop} {l₁ : List α} {l₂ : List α'}
    (h : List.Forall₂ R l₁ l₂) : ∀ j : ℕ, Option.Rel R l₁[j]? l₂[j]? := by
  induction h with
  | nil => exact fun j => by simp only [List.getElem?_nil]; exact Option.Rel.none
  | cons hab _ ih =>
    intro j
    cases j with
    | zero => exact Option.Rel.some hab
    | succ j => simpa using ih j

end List
