/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.ReplaceTyped
public import CatCryptCore.GameLang.Pass.InsertTest

/-!
# `insertTest` keeps packages well typed

`insertTest s p c` replaces the body `b` at a path by `if c then b else b`; with a Boolean test
the result is well typed when the package is.

## Main results

* `insertTest_wellTyped` — well-typed in, well-typed out, for a Boolean test.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto.CryptoVerifLogic (CvIface)

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface} {T : TyEnv S}

/-- **`insertTest` keeps packages well typed**, for a Boolean test. -/
theorem insertTest_wellTyped {s : Option Site} {p : Path} {c : Exp S} {P P' : Pkg S Imp I}
    (h : insertTest s p c P = some P') (hw : P.WellTyped T) (hc : Exp.HasTy T c S.boolTy) :
    P'.WellTyped T := by
  unfold insertTest at h
  split at h
  · cases h
  · rename_i b hb
    split_ifs at h
    cases h
    have hbw := Pkg.wellTyped_at? hw hb
    exact Pkg.wellTyped_replace hw s p ⟨hc, hbw, hbw⟩

end CatCrypt.GameLang
