/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.FiatShamirROM.Impl
public import CatCryptCore.Crypto.FiatShamirROM.Timed
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction

/-!
# Time certificate of the adversary built from an adversary against an implementation

The costed mirror of `Protocol.Adversary` and the costed form of `Protocol.Impl.comap`, the adversary against a Fiat–Shamir protocol that
encodes signing answers and decodes the forgery of an adversary against an implementation. The
derivation is wrapped in `time_cert_try`, so that a derivation the tactic does not complete is
recorded as a time-certificate exception and adds no declaration. No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.FiatShamirROM

time_cert_try derive_timed_structure Protocol.Adversary

time_cert_try derive_reduction Protocol.Impl.comap

end CatCrypt.Crypto.FiatShamirROM
