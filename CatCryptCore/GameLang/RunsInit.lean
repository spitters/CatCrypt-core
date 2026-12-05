/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Runs

/-!
# Initial availability of the denotation of a package

The initial oracle set of a package is available only at the empty indices in its initial state
`Pkg.initSt`.

## Main results

* `Pkg.initSt_initAvail` — the `initAvail` field of the invariant of the initial state, from the
  definition of `Pkg.initSt` alone.
-/

@[expose] public section

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-- In the initial state of the denotation of a package, the initial oracle set is available at
the empty indices only. -/
theorem Pkg.initSt_initAvail (P : Pkg S Imp I) :
    ∀ pre ι, P.initSt.avail none pre = some ι → ι = [] := by
  intro pre ι h
  simp only [Pkg.initSt, true_and] at h
  split_ifs at h
  cases h
  rfl

end CatCrypt.GameLang
