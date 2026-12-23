/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.HPKE.BaseCCA
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction

/-!
# The costed mirror of HPKE adversaries

`HPKEAdversary.Timed`, the costed mirror of the two-stage HPKE IND-CCA adversary of
`BaseCCA.lean`, defined by `derive_timed_structure`. A reduction that returns an
`HPKEAdversary` takes its time certificate from `derive_reduction` over this mirror; the
mirror is defined here once, so that two such reductions can be imported together.

## Main definitions

* `HPKEAdversary.Timed`: the costed mirror.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.HPKE.BaseCCA

time_cert_try derive_timed_structure HPKEAdversary

end CatCrypt.Crypto.HPKE.BaseCCA
