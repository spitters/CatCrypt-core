/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.MLKEMBraidROM
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction

/-!
# Time certificates of the reductions of `CatCryptCore.Crypto.Messaging.MLKEMBraidROM`

The costed forms of `braidRedRO` and `braidKdfRedRO`, the split CPA reduction and the KDF
reduction of one epoch of the ML-KEM Braid in the random-oracle model. Each derivation is
wrapped in `time_cert_try`, so that a derivation the existing tactic does not complete is
recorded as a time-certificate exception and adds no declaration. No module imports this one.

`derive_timed_structure` gives `SplitROMCPAAdversary` its costed mirror. The two reductions are
recorded exceptions:

* `braidRedRO`: `derive_reduction: the first attempt fails:`, with the costed mirror of
  `SplitROMCPAAdversary` in scope. The body runs the Braid simulator program `braidSimRunRO`.
* `braidKdfRedRO`: `derive_reduction: unpriced computation: the subterm`. The body is
  `liftPMF` of an `OracleAdv.run` against the lazily sampled oracle `ro2Oracle`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging.MLKEMBraidROM

time_cert_try derive_timed_structure CatCrypt.Crypto.Messaging.MLKEMBraidCPA.SplitROMCPAAdversary

time_cert_try derive_reduction braidRedRO

time_cert_try derive_reduction braidKdfRedRO

end CatCrypt.Crypto.Messaging.MLKEMBraidROM
