/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.ZK.SigmaUCZK

/-!
# Witness of the Σ-protocol zero-knowledge theorem

`sigma_uc_zk_secure` at the Σ-protocol `unitSigmaProt` whose statements, witnesses, messages,
challenges and responses are all `Unit`. The relation is total, the prover returns `()` at both
moves and the simulator returns `((), ())`, so `SHVZK` holds by computation.

## Main results

* `unitSigmaProt_shvzk` — `SHVZK unitSigmaProt`.
* `sigma_uc_zk_secure_witness` — the honest-verifier UC zero-knowledge statement of
  `unitSigmaProt` with the unit environment output, at distance `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.ZK.SigmaUCZK

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Examples.Sigma (SigmaProtocol)

/-- The Σ-protocol on `Unit` at every position, with the total relation. -/
noncomputable def unitSigmaProt : SigmaProtocol where
  Statement := Unit
  Witness := Unit
  Message := Unit
  Challenge := Unit
  Response := Unit
  relation _ _ := True
  commit _ _ := SPComp.pure ()
  respond _ _ _ _ := SPComp.pure ()
  verify _ _ _ _ := true
  simulate _ _ := SPComp.pure ((), ())

/-- The honest run of `unitSigmaProt` is the simulator's output. -/
theorem unitSigmaProt_shvzk : SHVZK unitSigmaProt := by
  intro x w e _
  simp only [unitSigmaProt]
  simp only [SPComp.monad_bind_eq]
  bind_swap_nf

/-- **`sigma_uc_zk_secure` at `unitSigmaProt` and `V = Unit`.** -/
theorem sigma_uc_zk_secure_witness :
    UCEmulates 0 (sigmaUCZKSpec unitSigmaProt Unit) (sigma_real unitSigmaProt)
      (sigma_ideal unitSigmaProt) :=
  sigma_uc_zk_secure unitSigmaProt unitSigmaProt_shvzk Unit

end CatCrypt.Crypto.ZK.SigmaUCZK
