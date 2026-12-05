/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.KeySchedule.Node
public import CatCryptCore.GameLang.LinkTimed
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DeriveReduction.Basic

/-!
# Running time of the collision finders of a key-derivation graph

The costed forms of the collision finders `hashAdv` and `collAdv` and of the reductions
`prfRed` and `evalRed` of `Node.lean`, derived by `derive_reduction`. Each derivation is wrapped
in `time_cert_try`, so that a derivation the tactic does not complete is recorded as a
time-certificate exception and adds no declaration. The certificate of the oracle `OProt.impl`
they call comes from `CatCrypt.GameLang.LinkTimed`.

No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.KeySchedule

time_cert_try derive_reduction hashAdv

time_cert_try derive_reduction collAdv

time_cert_try derive_reduction prfRed

time_cert_try derive_reduction evalRed

end CatCrypt.Crypto.KeySchedule
