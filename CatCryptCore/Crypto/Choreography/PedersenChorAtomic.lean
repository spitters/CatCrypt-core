/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Atomic
public import CatCryptCore.Crypto.Commitment.PedersenUC

/-!
# Pedersen Commitment as an Atomic Choreography

Native atomic-container version of the Pedersen commitment
choreography.  Demonstrates the migration pattern from the legacy
`Chor`-based `Choreography/PedersenChor.lean` to the atomic
`ChoreoProg cfg'` infrastructure.

## Atomic version of the protocol

Pedersen commitment in the choreographic view has two parties (the
committer and the verifier).  The protocol consists of two atomic
phases:

1. **Commit phase.**  The committer locally samples a fresh blinding
   factor `r` via the `sample` local operation, then broadcasts the
   commitment payload `(s, r)` where `s = m + t·r` is the exponent of
   the commitment `C = g^s = g^m · h^r` (with `h = g^t`).  In the real
   protocol, only `C` (equivalently `s`) is broadcast; the
   `(s, r)`-tuple here matches the leakage convention of
   `pedersen_real`, where the open-phase opening `(m, r)` is implicit.
2. **Output.**  The output is `Sum.inr (s, r)` matching the
   `Unit ⊕ (Scalar × Scalar)` leakage type of the legacy `Chor` form.

The migration adds explicit atomic structure relative to the legacy
single-step `Chor.comm`:

* The local sampling `SPComp.sample gp.Scalar` is named via the
  `Sample` shape of the per-party local signature rather than embedded
  in a `Chor.comm` payload;
* The committer-to-verifier message becomes a separate atomic
  `broadcast` step rather than an implicit "all-parties-see" effect of
  `Chor.comm`.

The legacy `Choreography/PedersenChor.lean` continues to work
unchanged.  This file complements it as a demonstration of the native
atomic pattern.

## Structural differences from `OTPAtomic.lean` and `CoinTossAtomic.lean`

* Two parties (committer, verifier), but only the committer performs a
  local sample and a broadcast — the verifier is purely a recipient.
* The message type is `gp.Scalar × gp.Scalar` (the `(s, r)` payload)
  rather than a single scalar, reflecting that the broadcast carries
  both the exponent and the opening randomness.
* The output type is `Unit ⊕ (gp.Scalar × gp.Scalar)`, matching the
  legacy `pedersenCommitChor` and `pedersen_real` signatures so that
  this atomic form composes with the existing UC infrastructure
  (`pedersen_uc_commit_open`).

## References

* `Atomic/Op.lean` — atomic ChoreoOp signature
* `Atomic/Centralised.lean` — centralised handler
* `Atomic/Morphism.lean` — chorEPP packaging
* `Atomic/RunOutput.lean` — channel-state extraction
* Pedersen, *Non-Interactive and Information-Theoretic Secure
  Verifiable Secret Sharing*, CRYPTO '91.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.PedersenChorAtomic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Choreography.Atomic
open CatCrypt.Crypto.Choreography.ContainerChor (Container)
open CatCrypt.Crypto.Commitment.PedersenUC
open CatCrypt.Examples
open scoped ENNReal

variable (gp : GroupParam)

/-! ## Section 1: Local-effect signature for Pedersen

The committer's only local capability is "sample a fresh blinding
factor" — a `gp.Scalar`.  We model this as a one-shape container
whose single `localOp` returns a `gp.Scalar`.  The verifier shares
the same signature (it is unused on its side, since the verifier
performs no local sampling). -/

/-- Local-effect signature for Pedersen: a single `sample` operation
    returning a `gp.Scalar`. -/
@[reducible] def pedersenLocalSig : Container where
  Shape := Unit
  Pos   := fun _ => gp.Scalar

/-! ## Section 2: Atomic configuration -/

/-- Two-party atomic configuration for Pedersen: parties committer and
    verifier, message type `gp.Scalar × gp.Scalar` carrying the
    `(exponent s, randomness r)` payload of the commit broadcast, and
    a one-shape `pedersenLocalSig` for each party. -/
@[reducible] def pedersenCfgAtomic : ChoreoConfig' where
  numParties := 2
  Msg        := gp.Scalar × gp.Scalar
  LocalSig   := fun _ => pedersenLocalSig gp

/-- The committer is party 0. -/
def committer : Party' (pedersenCfgAtomic gp) :=
  ⟨0, by show 0 < 2; omega⟩

/-- The verifier is party 1. -/
def verifier : Party' (pedersenCfgAtomic gp) :=
  ⟨1, by show 1 < 2; omega⟩

/-! ## Section 3: The atomic choreography

The committer locally samples `r`, then broadcasts the
`(s, r)`-tuple where `s = m + t·r`.  All steps are atomic operations
of `chorContainer (pedersenCfgAtomic gp)`. -/

/-- Pedersen commit phase as an atomic choreography parameterised by
    the CRS and the message `m`.  The committer samples a blinding
    factor `r`, broadcasts `(s, r)` with `s = m + t·r`, and the
    program returns `Sum.inr (s, r)` to match the leakage type of
    `pedersen_real`. -/
noncomputable def pedersenChorAtomic
    (crs : PedersenCRS gp) (m : gp.Scalar) :
    ChoreoProg (pedersenCfgAtomic gp) (Unit ⊕ (gp.Scalar × gp.Scalar)) :=
  Container.FreeM.bind (localOp (committer gp) ()) fun r =>
  let s := gp.scalarAdd m (gp.scalarMul crs.trapdoor r)
  Container.FreeM.bind (broadcast (committer gp) (s, r)) fun _ =>
  Container.FreeM.ret (.inr (s, r))

/-! ## Section 4: Defaults and global handler

The defaults supply placeholder values for non-active parties.  The
global handler implements the per-party `sample` local operation via
`SPComp.sample gp.Scalar`. -/

/-- Default placeholder bundle for Pedersen.  The default message and
    default local response are the zero scalar (paired with itself for
    the message).  Because the protocol is well-projected — the only
    `localOp` belongs to the committer and the broadcast is consumed
    identically by every party — correctness theorems about this
    choreography do not depend on the particular placeholder values. -/
noncomputable def pedersenDefaults : Defaults (pedersenCfgAtomic gp) where
  msg := (gp.scalarZero, gp.scalarZero)
  local_resp := fun _ _ => gp.scalarZero

/-- The global per-party local handler for Pedersen: every party's
    `sample` operation returns a uniformly random `gp.Scalar` via
    `SPComp.sample`. -/
noncomputable def pedersenGlobalH :
    ∀ q : Party' (pedersenCfgAtomic gp),
      ∀ o : ((pedersenCfgAtomic gp).LocalSig q).Shape,
        SPComp (((pedersenCfgAtomic gp).LocalSig q).Pos o) :=
  fun _ _ => SPComp.sample gp.Scalar

/-! ## Section 5: Centralised execution

`chorEPP_runOutput` runs the atomic choreography from the empty
channel state and projects out the output.  The result is a plain
`SPComp (Unit ⊕ (gp.Scalar × gp.Scalar))` that can compose with the
rest of the Pedersen security infrastructure (`pedersen_uc_commit_open`). -/

/-- The centralised execution of the atomic Pedersen commit
    choreography. -/
noncomputable def pedersenAtomicReal
    (crs : PedersenCRS gp) (m : gp.Scalar) :
    SPComp (Unit ⊕ (gp.Scalar × gp.Scalar)) :=
  chorEPP_runOutput (cfg := pedersenCfgAtomic gp)
    (pedersenDefaults gp) (pedersenGlobalH gp) (pedersenChorAtomic gp crs m)

end CatCrypt.Crypto.Choreography.PedersenChorAtomic
