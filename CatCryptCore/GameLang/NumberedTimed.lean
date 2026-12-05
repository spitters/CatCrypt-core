/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Numbered
public import CatCryptCore.GameLang.GuardFilterTimed
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction

/-!
# Time certificates of the cut and the query renaming

The costed forms of `OracleAdv.cap`, the cut of an adversary at a bound per slot, and of
`OProt.mapQA`, the renaming of the queries and answers of a protocol, derived by the existing
tactic. Each derivation is wrapped in `time_cert_try`, so that a derivation the tactic does not
complete is recorded as a time-certificate exception and adds no declaration. No module imports
this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto

namespace OracleAdv

time_cert_try derive_timed cap

end OracleAdv

namespace UCTransparent.OProt

time_cert_try derive_timed mapQA

end UCTransparent.OProt

end CatCrypt.Crypto
