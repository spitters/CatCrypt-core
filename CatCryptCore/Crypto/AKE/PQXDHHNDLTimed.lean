/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.PQXDHHNDL
public import CatCryptCore.Crypto.AKE.PQXDHSquareKEMTimed
public import CatCryptCore.GameLang.LinkTimed
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction

/-!
# Time certificates of the harvest-now-decrypt-later reductions of PQXDH

The costed forms of the reductions of `CatCryptCore.Crypto.AKE.PQXDHHNDL`, derived by the
existing tactics: `hndlRed`, the adversary of the PQXDH square that runs the adversary of the
harvest-now-decrypt-later game through the delivery filter `hndlProt` (an instance of
`OProt.simRed`, whose costed form is in `CatCryptCore.GameLang.LinkTimed`), and `hndlKemRed`, the
IND-CCA adversary built from it by `kemRed`. Each derivation is wrapped in `time_cert_try`, so
that a derivation the tactic does not complete is recorded as a time-certificate exception and
adds no declaration. No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AKE.PQXDHHNDL

time_cert_try derive_reduction hndlRed

time_cert_try derive_reduction hndlKemRed

end CatCrypt.Crypto.AKE.PQXDHHNDL
