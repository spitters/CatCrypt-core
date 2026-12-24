/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.EPPCorrectness
public import CatCryptCore.Crypto.PrivacyPass.Scheme

/-!
# Privacy Pass as a Broadcast Choreography

This file expresses the Privacy Pass token issuance protocol as a broadcast
choreography, connecting the choreographic framework to the issuance run
`PrivacyPass.Scheme.pp_game_real`.

## Protocol Structure (as Choreography)

1. **Broadcast (Client)**: Client blinds token and issuer evaluates,
   producing a (blindedToken, issuedToken) pair. All parties learn the result.

Privacy Pass is modeled as a single broadcast step because the real game
(`pp_game_real`) is deterministic (`SPComp.pure`). The VOPRF blind/evaluate/
unblind chain is encapsulated in the `issue` function.

## Main results

* `privacyPassChor` — Privacy Pass as 1-step `BroadcastChor`
* `privacyPassChor_denote_eq` — centralized semantics = `pp_game_real`
* `privacyPass_epp_sdist_zero` — EPP projection has sdist 0
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.PrivacyPassChor

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Choreography
open CatCrypt.Crypto.PrivacyPass.Scheme
open CatCrypt.Crypto.PrivacyPass
open UCMonad.ITreeNUC UCMonad.StateTITreeN
open scoped ENNReal

/-! ## Configuration -/

variable (P : PrivacyPassParams)

/-- Choreographic configuration for Privacy Pass: 2 parties, token pairs. -/
@[reducible] def ppChorCfg : ChoreoConfig where
  numParties := 2
  Val := P.BlindedToken × P.Token

/-- The client is party 0. -/
def ppClient : Party (ppChorCfg P) :=
  ⟨0, by show 0 < 2; omega⟩

/-! ## Privacy Pass Choreography -/

/-- Privacy Pass issuance as a 1-step broadcast choreography.

    The client blinds the token and the issuer evaluates, producing
    a (blindedToken, issuedToken) pair. The VOPRF operations
    (blind, evaluate, unblind) are encapsulated in `pp_game_real`. -/
noncomputable def privacyPassChor (k : P.Key) (input : P.Nonce × P.Token) :
    BroadcastChor (ppChorCfg P) (P.BlindedToken × P.Token) :=
  .act (ppClient P) (pp_game_real P k input) fun result => .ret result

/-! ## Semantic Equivalence -/

/-- The centralized semantics of the choreographic Privacy Pass matches
    the direct protocol. Both compute `pp_game_real P k input`. -/
theorem privacyPassChor_denote_eq (k : P.Key) (input : P.Nonce × P.Token) :
    (privacyPassChor P k input).denote = pp_game_real P k input := by
  simp only [privacyPassChor, BroadcastChor.denote]
  exact SPComp.bind_pure _

/-! ## EPP Correctness -/

set_option linter.unusedSectionVars false in
/-- The ITreeN-projected Privacy Pass has sdist 0 from the embedded
    centralized semantics. -/
theorem privacyPass_epp_sdist_zero (k : P.Key) (input : P.Nonce × P.Token)
    (n : Nat) (party : Party (ppChorCfg P)) :
    sdistITreeN n choreoEventSig choreoHandler
      (fun () => (privacyPassChor P k input).projectITreeN party n)
      (fun () => embedSPComp n (privacyPassChor P k input).denote) = 0 := by
  simp_all [epp_sdist_zero]

end CatCrypt.Crypto.Choreography.PrivacyPassChor
