/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.CategoryTheory.Equivalence

/-!
# Wide subcategories on equal morphism properties

Wide subcategories on equal multiplicative morphism properties are equivalent.

## Main definitions

* `CatCrypt.Crypto.wideSubcategoryEquivOfEq`: the equivalence
  `WideSubcategory P ≌ WideSubcategory Q` from `P = Q`.
-/

set_option autoImplicit false

@[expose] public section

universe u v

namespace CatCrypt.Crypto

open CategoryTheory

/-- Wide subcategories on equal properties of morphisms are equivalent. -/
def wideSubcategoryEquivOfEq {C : Type u} [Category.{v} C] {P Q : MorphismProperty C}
    [P.IsMultiplicative] [Q.IsMultiplicative] (h : P = Q) :
    WideSubcategory P ≌ WideSubcategory Q := by
  subst h
  exact CategoryTheory.Equivalence.refl

end CatCrypt.Crypto
