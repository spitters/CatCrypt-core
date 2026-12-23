/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.IntCtxtRO
public import CatCryptCore.Squirrel.IntCtxtTimed
public import CatCryptCore.Crypto.UCOracleGameTimed
public import CatCryptCore.Crypto.UCConcreteTimed
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveTimed
public import CatCryptCore.Tactics.DeriveTimed.Basic
import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DeriveReduction.Basic
public import CatCryptCore.Tactics.DeriveTimeBound.Basic
public import CatCryptCore.Crypto.OracleAdversaryFree
public import CatCryptCore.Core.SPTreeTimedFree
public import CatCryptCore.Crypto.OracleAdversaryPotential
public import CatCryptCore.ForMathlib.ListLength

/-!
# Time certificate of the INT-CTXT reduction at random-oracle answers

The costed forms of `SqProtoS.intCtxtRoRedFrom` and of `SqProtoS.intCtxtRoRed` of
`IntCtxtRO.lean`, the INT-CTXT adversary that runs an environment against the protocol at the
random oracle over the INT-CTXT oracle with symbolic message keys. Each derivation is wrapped in
`time_cert_try`, so that a derivation the existing tactic does not complete is recorded as a
time-certificate exception and adds no declaration. No module imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Crypto OracleAdv OracleAdv.Timed

time_cert_try derive_timed SqProtoS.intCtxtRoRedFrom

time_cert_try derive_reduction SqProtoS.intCtxtRoRed

end CatCrypt.Crypto.SquirrelLogic
