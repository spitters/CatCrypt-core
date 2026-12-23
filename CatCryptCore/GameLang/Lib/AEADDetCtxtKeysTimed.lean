/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.AEADDetCtxtKeys
public import CatCryptCore.GameLang.Lib.AEADKeysTimed
public import CatCryptCore.Crypto.UCRoundHybridTimed
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction
/-!
# Time certificates of the reductions of the deterministic INT-CTXT games over a key table

The costed forms of the reduction `ctxtDetRed` of the single-key deterministic games, of the
relabelling `aeadDetCtxtRelabel` of an adversary of the replication and of the reduction
`aeadDetCtxtKeyRed` at a slot, derived by the existing tactic. Each derivation is wrapped in
`time_cert_try`, so that a derivation the tactic does not complete is recorded as a
time-certificate exception and adds no declaration. No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AEAD.NonceCtxt

time_cert_try derive_reduction ctxtDetRed

end CatCrypt.Crypto.AEAD.NonceCtxt

namespace CatCrypt.GameLang.Lib

time_cert_try derive_reduction aeadDetCtxtRelabel

time_cert_try derive_reduction aeadDetCtxtKeyRed

end CatCrypt.GameLang.Lib
