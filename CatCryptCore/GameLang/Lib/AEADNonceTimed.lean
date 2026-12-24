/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.AEADNonce
public import CatCryptCore.Tactics.TimeCertTry
public import CatCryptCore.GameLang.NumberedTimed
import CatCryptCore.Tactics.DeriveReduction

/-!
# Time certificate of the reduction of the nonce-based AEAD game of the library

The costed form of `aeadNonceRed`, the adversary of the encryption oracle of the offsets that
relabels the raw queries and the answers of an adversary of the replication (an instance of
`OracleAdv.mapQueryAnswer`), derived by the existing tactic. The derivation is wrapped in
`time_cert_try`, so that a derivation the tactic does not complete is recorded as a time-certificate
exception and adds no declaration. No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang.Lib

time_cert_try derive_reduction aeadNonceRed

end CatCrypt.GameLang.Lib
