/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.GdhRO
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction
public import CatCryptCore.Tactics.DeriveReduction.Basic
public import CatCryptCore.Tactics.DeriveSimulator

/-!
# Time certificate of the gap Diffie-Hellman reduction over cells

The costed form of `SqProtoS.gdhRedS` of `GdhRO.lean`, the gap Diffie-Hellman adversary that
runs an environment against the symbolic simulation of the protocol.
Each derivation is wrapped in `time_cert_try`, so that a derivation the existing tactic does
not complete is recorded as a time-certificate exception and adds no declaration. No module
imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

time_cert_try derive_reduction SqProtoS.gdhRedS

end CatCrypt.Crypto.SquirrelLogic
