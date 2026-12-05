/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCoreTest.Tactics.DeriveCsimpTest

/-!
# Test of `derive_csimp` on an auxiliary axiom of `native_decide` of an imported module

The specification below carries a proof by the theorem `DeriveCsimpTest.specNdDouble_csimp` of
the imported module `CatCryptCoreTest.Tactics.DeriveCsimpTest`, whose axioms include the
auxiliary axiom of the `native_decide` proof in `DeriveCsimpTest.specNdDouble`. That axiom is
private to its module and this module does not hold its declaration. `derive_csimp` accepts it,
and its warning names it and says that its statement was not read.
-/

public section

set_option autoImplicit false

namespace DeriveCsimpImportedNativeTest

open DeriveCsimpTest

/-- A doubling whose definition carries a proof that depends on an auxiliary axiom of
`native_decide` of an imported module. -/
def specNdHidden (n : ℕ) : ℕ :=
  (⟨n + n, specNdDouble_csimp⟩ : {_m : ℕ // @specNdDouble = @specNdDouble.csimpImpl}).val

/--
warning: derive_csimp DeriveCsimpImportedNativeTest.specNdHidden: `DeriveCsimpImportedNativeTest.specNdHidden_csimp` depends on the axioms [_private.CatCryptCoreTest.Tactics.DeriveCsimpTest.0.DeriveCsimpTest.specNdDouble._native.native_decide.ax_1] of `native_decide`, which trust the compiled evaluation of a Boolean term; the axioms of compiled callers of `DeriveCsimpImportedNativeTest.specNdHidden` do not record them. The statements of [_private.CatCryptCoreTest.Tactics.DeriveCsimpTest.0.DeriveCsimpTest.specNdDouble._native.native_decide.ax_1] are private to imported modules and were not read; these axioms are recognised by name.
-/
#guard_msgs (warning, drop info) in
derive_csimp specNdHidden via eq Nat.two_mul

example : @specNdHidden = @specNdHidden.csimpImpl := specNdHidden_csimp

end DeriveCsimpImportedNativeTest
