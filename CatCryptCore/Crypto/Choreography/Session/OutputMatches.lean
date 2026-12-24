/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Session.BlockConsistency
public import CatCryptCore.Crypto.Choreography.Session.AsyncBlockConsistency
public import CatCryptCore.Crypto.Choreography.Atomic.RunOutput

/-!
# The centralised output of a choreography matching a given computation

`OutputMatches D globalH c real` states that the centralised endpoint-projection
output of the atomic choreography `c`, with the channel state forgotten, is the
computation `real`. It is the hypothesis under which a statement about `real`
transfers to the per-party scheduled execution of `c`
(`chorEPP_runOutput_eq_scheduled`).

Deadlock freedom of the projected family of a matched-fragment choreography is
`linearL_consistent`, and `linearL_aconsistent` over buffered channels.

## Main definitions

* `OutputMatches` — `chorEPP_runOutput D globalH c = real`.

## References

* Hinrichsen, Jacobs, Krebbers. *Multris: Functional Verification of Multiparty
  Message Passing in Separation Logic.* OOPSLA 2024.
* Acay, Gancher, Recto, Myers. *Secure Synthesis of Distributed Cryptographic
  Applications.* CSF 2024.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Session

open CatCrypt.Crypto.Choreography.Atomic
open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto

variable {cfg : ChoreoConfig'} [DecidableEq (Party' cfg)] (D : Defaults cfg)

/-- The centralised endpoint-projection output of `c`, channel state forgotten,
is the computation `real`. -/
def OutputMatches
    (globalH : ∀ q : Party' cfg, ∀ o : (cfg.LocalSig q).Shape,
                 SPComp ((cfg.LocalSig q).Pos o))
    {Out : Type} (c : ChoreoProg cfg Out) (real : SPComp Out) : Prop :=
  chorEPP_runOutput D globalH c = real

end CatCrypt.Crypto.Choreography.Session
