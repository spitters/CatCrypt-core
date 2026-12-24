/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

import all Init.Data.Repr
public import CatCryptCore.Crypto.Choreography.Atomic
public import CatCryptCore.Examples.OTP_UC

/-!
# One-Time Pad as an Atomic Choreography

Native atomic-container version of the OTP choreography.  Demonstrates
the migration pattern from the legacy `BroadcastChor`-based
`Choreography/OTP.lean` to the atomic `ChoreoProg cfg'`
infrastructure.

## Atomic version of the protocol

Alice (the only party) samples a Bool `k` via a `localOp`, then
broadcasts the ciphertext `xor k m`.  The configuration carries a
single party with `Msg = Bool` and a one-shape local signature
representing "sample a Bool".

The migration adds explicit atomic structure:
* The local computation (`SPComp.sample Bool`) is named via the
  `SampleBool` shape rather than embedded in a constructor;
* The broadcast becomes a separate atomic step rather than an
  implicit "all-parties-see" effect of `BroadcastChor.act`.

The legacy `Choreography/OTP.lean` continues to work unchanged.
This file complements it as a demonstration of the native atomic
pattern.

## References

* `Atomic/Op.lean` — atomic ChoreoOp signature
* `Atomic/Centralised.lean` — centralised handler
* `Atomic/Morphism.lean` — chorEPP packaging
* `Atomic/RunOutput.lean` — channel-state extraction
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.OTPAtomic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Choreography.Atomic
open CatCrypt.Crypto.Choreography.ContainerChor (Container)
open CatCrypt.Examples.OTP_UC
open scoped ENNReal

/-! ## Section 1: Local-effect signature for OTP

Alice's only local capability is "sample a `Bool`".  We model this as
a one-shape container whose single `localOp` returns a `Bool`. -/

/-- Local-effect signature for OTP: a single `sample` operation
    returning a `Bool`. -/
def otpLocalSig : Container where
  Shape := Unit
  Pos   := fun _ => Bool

/-! ## Section 2: Atomic configuration -/

/-- Single-party atomic configuration: one party (Alice), `Msg = Bool`,
    one local-effect signature `otpLocalSig` for that party. -/
@[reducible] def otpCfgAtomic : ChoreoConfig' where
  numParties := 1
  Msg        := Bool
  LocalSig   := fun _ => otpLocalSig

/-- Alice — the encrypting party. -/
def encryptor : Party' otpCfgAtomic := ⟨0, by simp [otpCfgAtomic]⟩

/-! ## Section 3: The atomic choreography

Sample a key `k`, then broadcast the ciphertext `xor k m`.  Both
steps are atomic operations of `chorContainer otpCfgAtomic`. -/

/-- The OTP as an atomic choreography parameterised by the
    plaintext `m : Bool`.  The output is `Unit ⊕ Bool` — leakage on
    the right matches the legacy convention. -/
noncomputable def otpChorAtomic (m : Bool) :
    ChoreoProg otpCfgAtomic (Unit ⊕ Bool) :=
  Container.FreeM.bind (localOp encryptor ()) fun k =>
  Container.FreeM.bind (broadcast encryptor (xor k m)) fun _ =>
  Container.FreeM.ret (.inr (xor k m))

/-! ## Section 4: Defaults and global handler

The defaults supply placeholders for non-active parties (vacuous
here, since OTP has only one party).  The global handler implements
the `sample Bool` local operation via `SPComp.sample Bool`. -/

/-- Default placeholder bundle for OTP. -/
noncomputable def otpDefaults : Defaults otpCfgAtomic where
  msg := false
  local_resp := fun _ _ => false

/-- The global per-party local handler for OTP: `sample` returns a
    uniformly random `Bool` via `SPComp.sample`. -/
noncomputable def otpGlobalH :
    ∀ q : Party' otpCfgAtomic, ∀ o : (otpCfgAtomic.LocalSig q).Shape,
      SPComp ((otpCfgAtomic.LocalSig q).Pos o) :=
  fun _ _ => SPComp.sample Bool

/-! ## Section 5: Centralised execution

`chorEPP_runOutput` runs the atomic choreography from the empty
channel state and projects out the output.  The result is a plain
`SPComp (Unit ⊕ Bool)` that can compose with the rest of the OTP
security infrastructure. -/

/-- The centralised execution of the atomic OTP choreography. -/
noncomputable def otpAtomicReal (m : Bool) : SPComp (Unit ⊕ Bool) :=
  chorEPP_runOutput (cfg := otpCfgAtomic)
    otpDefaults otpGlobalH (otpChorAtomic m)

end CatCrypt.Crypto.Choreography.OTPAtomic
