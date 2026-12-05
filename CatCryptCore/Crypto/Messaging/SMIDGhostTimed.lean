/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.SMIDGhost
public import CatCryptCore.Tactics.DeriveReduction
import CatCryptCore.Tactics.DeriveTimeBound
public import CatCryptCore.Tactics.StdCostsMem
public import CatCryptCore.Tactics.TimeCertTry

/-!
# Running time of the reduction with a ghost state

The costed form of the reduction `smIDRedG` of `CatCrypt.Crypto.Messaging.SMIDGhost`, the oracle
tree `smIDRedG.tree` of the simulation of the interaction of the adversary by `smIDImplG`. The
derivation is wrapped in `time_cert_try`, so that a derivation the existing tactic does not
complete is recorded as a time-certificate exception and adds no declaration. No module imports
this one.
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto

section Time

variable {Γ St Pub Rand W Ct Leak Hdr K W₀ Pub₀ Leak₀ : Type}
  [DecidableEq Pub] [DecidableEq W] [DecidableEq Hdr] [DecidableEq Ct]

/-- The oracle tree of `smIDRedG` for the interaction `play` of the adversary at the base public
value `pub`. -/
def smIDRedG.tree (M : SMIDScheme St Pub Rand W Ct Leak Hdr K)
    (V : SMIDViewG Γ W Pub Hdr Ct Leak W₀ Pub₀ Leak₀) (ΔFS ΔPCS : ℕ) (pub : Pub₀)
    (play : OracleAdv (SMIDQuery W Hdr Ct) (SMIDAns Pub Hdr Ct Leak W) Bool) :
    OracleAdv (SMQuery W₀) (SMSchemeAns Pub₀ Ct Leak₀) Bool :=
  (OracleAdv.simulate (smIDImplG M V ΔFS ΔPCS) play
    ((CKAGameSt.init () () (), SMIDAux.init (V.pubInit pub)), V.γ₀)).bind fun r => .ret r.1

time_cert_try derive_timed smIDRedG.tree

end Time

end CatCrypt.Crypto.Messaging
