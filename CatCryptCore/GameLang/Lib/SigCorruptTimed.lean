/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.SigCorrupt
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction
/-!
# Time certificates of the reductions of the signature games with corruption

The costed forms of the forger `sigCorruptForger`, which forwards the signing queries of an
adversary of the keyed corruption games and computes its checks by the verification, of the
reduction `sigCorruptRed`, the forger from the empty log, of the relabelled adversary
`sigCorruptRelabel` (an instance of `OracleAdv.mapQueryAnswer`) and of the reduction of the
library `sigCorruptLibRed`, derived by the existing tactic. Each derivation is wrapped in
`time_cert_try`, so that a derivation the tactic does not complete is recorded as a
time-certificate exception and adds no declaration. No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Signatures

time_cert_try derive_reduction sigCorruptForger

time_cert_try derive_reduction sigCorruptRed

end CatCrypt.Crypto.Signatures

namespace CatCrypt.GameLang.Lib

time_cert_try derive_reduction sigCorruptRelabel

time_cert_try derive_reduction sigCorruptLibRed

end CatCrypt.GameLang.Lib
