/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.GuardFilter
public import CatCryptCore.GameLang.LinkTimed
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction

/-!
# Time certificate of the guard filter

The costed form of `OProt.guardFilter`, the protocol that forwards a query whose guard holds and
answers a fixed value otherwise, derived by the existing tactic. The reduction of an adversary
through the filter is `OProt.simRed`, whose costed form and time bound are in
`CatCryptCore.GameLang.LinkTimed`. The derivation is wrapped in `time_cert_try`, so that a
derivation the tactic does not complete is recorded as a time-certificate exception and adds no
declaration. No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent.OProt

time_cert_try derive_timed guardFilter

end CatCrypt.Crypto.UCTransparent.OProt
