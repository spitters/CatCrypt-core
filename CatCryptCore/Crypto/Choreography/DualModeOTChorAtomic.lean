/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Atomic
public import CatCryptCore.Crypto.OT.DualModeOT
public import CatCryptCore.Examples.SchnorrSigma

/-!
# Dual-Mode OT as an Atomic Choreography

Native atomic-container version of the Dual-Mode OT (Peikert-Vaikuntanathan-
Waters) choreography.  This is the migration of the legacy
`PointToPointEPP`-based `Choreography/DualModeOTChor.lean` to the atomic
`ChoreoProg cfg'` infrastructure.

## Atomic version of the protocol

Dual-Mode OT is a 2-party OT with statistical hiding/binding modes obtained
by sampling the CRS from one of two indistinguishable distributions
(`dualGenMessages` or `dualGenDecryption`) and instantiating a lossy
encryption scheme on each branch of the CRS.  At the abstract level captured
by `dualOT_real` the sender's role decomposes into two atomic local effects:

* sample fresh randomness `r₀` for encrypting `m₀`;
* sample fresh randomness `r₁` for encrypting `m₁`.

The sender then computes the ciphertext pair
`(dualEnc gp pk₀ m₀ r₀, dualEnc gp pk₁ m₁ r₁)` deterministically and ships
it to the receiver, who selects `m_σ` via the CRS trapdoor.

In the legacy `DualModeOTChor` the two random samples were exposed directly
as constructors of `Chor`, but the wire-level send was implicit in the
`comm` constructor.  The atomic version makes both sides explicit:

* the two `sample gp.Scalar` draws are named via the sender's
  local-effect signature `dualOTSenderSig`;
* the ciphertext pair becomes a single *directed* `send` from sender to
  receiver (matching the actual one-flight Dual-Mode OT wire protocol).

The output of the choreography is `Unit ⊕ (gp.G × gp.G)`, matching the
legacy `dualOTChor` and `dualOT_real`.

The legacy `Choreography/DualModeOTChor.lean` continues to work
unchanged.  This file complements it as a demonstration of the native
atomic pattern.

## References

* Peikert, Vaikuntanathan, Waters --- *A Framework for Efficient and
  Composable Oblivious Transfer*, CRYPTO 2008.
* `Atomic/Op.lean` --- atomic ChoreoOp signature
* `Atomic/Centralised.lean` --- centralised handler
* `Atomic/Morphism.lean` --- chorEPP packaging
* `Atomic/RunOutput.lean` --- channel-state extraction
* `DualModeOTChor.lean` --- legacy `PointToPointEPP` version
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.DualModeOTChorAtomic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Choreography.Atomic
open CatCrypt.Crypto.Choreography.ContainerChor (Container)
open CatCrypt.Crypto.OT.DualModeOT
open CatCrypt.Examples.Schnorr
open scoped ENNReal

variable (gp : GroupParam)

/-! ## Section 1: Local-effect signature for Dual-Mode OT

We expose a single named local capability per party: "sample a fresh
scalar from `gp.Scalar`".  The shape is `Unit` and the response is a
`gp.Scalar`.  Only the sender invokes this in the choreography (twice,
once per ciphertext), but giving every party the same uniform local
signature mirrors the OPRF/FROST/MuSig2 pattern. -/

/-- Local-effect signature for Dual-Mode OT: a single `sample`
    operation returning a fresh `gp.Scalar`. -/
def dualOTLocalSig : Container where
  Shape := Unit
  Pos   := fun _ => gp.Scalar

/-! ## Section 2: Atomic configuration

Two parties (sender = 0, receiver = 1).  The wire-message type is the
ciphertext pair `gp.G × gp.G`: the sender→receiver flight carries the
two ciphertexts `(ct₀, ct₁)`, from which the receiver selects `m_σ` via
the CRS trapdoor. -/

/-- Two-party atomic configuration for Dual-Mode OT: sender and
    receiver exchanging `gp.G × gp.G` ciphertext-pair messages, each
    with the `dualOTLocalSig` local signature. -/
@[reducible] def cfgAtomic : ChoreoConfig' where
  numParties := 2
  Msg        := gp.G × gp.G
  LocalSig   := fun _ => dualOTLocalSig gp

/-- The sender (party 0) --- samples randomness and computes the
    ciphertext pair. -/
def sender : Party' (cfgAtomic gp) := ⟨0, by show 0 < 2; omega⟩

/-- The receiver (party 1) --- receives the ciphertext pair and
    decrypts `m_σ` via the CRS trapdoor. -/
def receiver : Party' (cfgAtomic gp) := ⟨1, by show 1 < 2; omega⟩

/-! ## Section 3: The atomic choreography

The full Dual-Mode OT flow:

1. The sender locally samples `r₀ : gp.Scalar`.
2. The sender locally samples `r₁ : gp.Scalar`.
3. The sender deterministically computes the ciphertext pair
   `(dualEnc gp crs.pk₀ m₀ r₀, dualEnc gp crs.pk₁ m₁ r₁)` and sends
   it to the receiver.
4. The receiver receives the pair and the choreography returns the
   pair on the right-injection (matching the legacy `dualOTChor`
   convention; the `Unit ⊕ _` shape leaves room for an explicit
   leakage / abort case). -/

/-- Dual-Mode OT as an atomic choreography parameterised by the CRS
    `crs` and the sender's `(m₀, m₁)` input.  The output is
    `Unit ⊕ (gp.G × gp.G)`, the right-injection carrying the
    ciphertext pair. -/
noncomputable def chorAtomic
    (crs : DualModeCRS gp) (input : OTInput gp) :
    ChoreoProg (cfgAtomic gp) (Unit ⊕ (gp.G × gp.G)) :=
  -- 1. Sender locally samples r₀.
  Container.FreeM.bind (localOp (cfg := cfgAtomic gp) (sender gp) ()) fun r₀ =>
  -- 2. Sender locally samples r₁.
  Container.FreeM.bind (localOp (cfg := cfgAtomic gp) (sender gp) ()) fun r₁ =>
  -- 3. Sender deterministically computes ciphertexts and sends.
  let ct₀ := dualEnc gp crs.pk₀ input.m₀ r₀
  let ct₁ := dualEnc gp crs.pk₁ input.m₁ r₁
  Container.FreeM.bind
      (send (cfg := cfgAtomic gp) (sender gp) (receiver gp) (ct₀, ct₁))
      fun _ =>
  -- 4. Receiver receives the pair.
  Container.FreeM.bind
      (receive (cfg := cfgAtomic gp) (sender gp) (receiver gp)) fun msgIn =>
    let pair : gp.G × gp.G :=
      match msgIn with
      | (a, b) => (a, b)
    let _ := pair
    Container.FreeM.ret (.inr (ct₀, ct₁))

/-! ## Section 4: Defaults and global handler

The defaults supply placeholders for non-active parties.  The global
handler implements every party's `sample` local op via
`SPComp.sample gp.Scalar`. -/

/-- Default placeholder bundle for atomic Dual-Mode OT.  The default
    message is an arbitrary ciphertext pair; the default local
    response is an arbitrary scalar.

    Because the protocol is well-projected (every `localOp p` is
    only consumed in `p`'s continuation, every directed `send` is
    consumed only by its addressed `receive`), correctness theorems
    about this choreography do not depend on the particular
    placeholder values. -/
noncomputable def defaults
    [Nonempty gp.G] [Nonempty gp.Scalar] :
    Defaults (cfgAtomic gp) where
  msg        := (Classical.arbitrary gp.G, Classical.arbitrary gp.G)
  local_resp := fun _ _ => Classical.arbitrary gp.Scalar

/-- Global per-party local handler for atomic Dual-Mode OT: every
    party's `sample` shape executes via `SPComp.sample gp.Scalar`. -/
noncomputable def globalH :
    ∀ q : Party' (cfgAtomic gp),
      ∀ o : ((cfgAtomic gp).LocalSig q).Shape,
        SPComp (((cfgAtomic gp).LocalSig q).Pos o) :=
  fun _ _ => SPComp.sample gp.Scalar

/-! ## Section 5: Centralised execution

`chorEPP_runOutput` runs the atomic choreography from the empty
channel state and projects out the output.  The result is a plain
`SPComp (Unit ⊕ (gp.G × gp.G))` that can compose with the Dual-Mode OT
UC infrastructure (`dualOT_uc_secure_zero`). -/

/-- Centralised execution of the atomic Dual-Mode OT choreography. -/
noncomputable def realAtomic
    [Nonempty gp.G] [Nonempty gp.Scalar]
    (crs : DualModeCRS gp) (input : OTInput gp) :
    SPComp (Unit ⊕ (gp.G × gp.G)) :=
  chorEPP_runOutput (cfg := cfgAtomic gp)
    (defaults gp) (globalH gp) (chorAtomic gp crs input)

end CatCrypt.Crypto.Choreography.DualModeOTChorAtomic
