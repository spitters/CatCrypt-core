/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.AEADNonceCtxtPrim
public import CatCryptCore.GameLang.Lib.AEADNonceCtxt
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction
/-!
# Time certificates of the reductions of the ciphertext-integrity games of the library

The costed forms of the reductions of the nonce-based AEAD ciphertext-integrity games: the
forwarding `ctxtForward`, the reduction `ctxtRed`, the single-forgery adversary `ctxtGuess`, the
relabelling `aeadCtxtRelabel` of an adversary of the replication and the reduction `aeadCtxtLibRed`,
derived by the existing tactic. Each derivation is wrapped in `time_cert_try`, so that a derivation
the tactic does not complete is recorded as a time-certificate exception and adds no declaration.
No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.AEAD.NonceCtxt

time_cert_try derive_reduction ctxtForward
time_cert_try derive_reduction ctxtRed
time_cert_try derive_reduction ctxtGuess

end CatCrypt.Crypto.AEAD.NonceCtxt

namespace CatCrypt.GameLang.Lib

time_cert_try derive_reduction aeadCtxtRelabel
time_cert_try derive_reduction aeadCtxtLibRed

end CatCrypt.GameLang.Lib
