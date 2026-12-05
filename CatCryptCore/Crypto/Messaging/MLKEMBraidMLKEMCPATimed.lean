/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.MLKEMBraidMLKEMCPA
public import CatCryptCore.Tactics.TimeCertTry
import CatCryptCore.Tactics.DeriveReduction

/-!
# Time certificates of the reductions of `CatCryptCore.Crypto.Messaging.MLKEMBraidMLKEMCPA`

The costed form of `splitCPARed`, the reduction from the split CPA game of ML-KEM to its IND-CCA game in the random-oracle model. Each derivation is wrapped in `time_cert_try`, so that a derivation the existing tactic does
not complete is recorded as a time-certificate exception and adds no declaration. No module
imports this one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Messaging.MLKEMBraidCPA

time_cert_try derive_timed_structure CatCrypt.Crypto.KEM.Games.ROM2INDCCAAdversary

time_cert_try derive_reduction splitCPARed

end CatCrypt.Crypto.Messaging.MLKEMBraidCPA
