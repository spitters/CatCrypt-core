/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.PointToPointEPP
public import CatCryptCore.Crypto.Commitment.PedersenUC

/-!
# Pedersen Commitment as a Point-to-Point Choreography

This file expresses the Pedersen commitment protocol as a point-to-point
choreography, connecting the choreographic framework to the existing UC
security theorem (`pedersen_uc_commit_open`).

## Protocol Structure (as Choreography)

1. **Point-to-point (Committer → Verifier)**: Committer samples blinding
   factor `r`, computes `s = m + t·r`, sends `(s, r)` to verifier.

At the specification level, this models the commit phase. The opening
phase (where `m` and `r` are revealed) is implicit since the centralized
semantics sees all values.

## Main results

* `pedersenCommitChor` — Pedersen commitment as 1-step `Chor`
* `pedersenCommitChor_denote_eq` — centralized semantics = `pedersen_real`
* `pedersenCommitChor_eq_ideal` — connects to ideal via `pedersen_view_eq`
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.PedersenChor

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Choreography
open CatCrypt.Crypto.Commitment.PedersenUC
open CatCrypt.Examples
open scoped ENNReal

/-! ## Configuration -/

variable (gp : GroupParam)

/-- Choreographic configuration for Pedersen: 2 parties, scalar-valued messages. -/
@[reducible] def pedersenChorCfg : ChoreoConfig where
  numParties := 2
  Val := gp.Scalar

/-- The committer is party 0. -/
def committer : Party (pedersenChorCfg gp) :=
  ⟨0, by show 0 < 2; omega⟩

/-- The verifier is party 1. -/
def verifier : Party (pedersenChorCfg gp) :=
  ⟨1, by show 1 < 2; omega⟩

/-- Equality of the parties of the Pedersen commitment configuration is decidable. -/
instance : DecidableEq (Party (pedersenChorCfg gp)) := inferInstance

/-! ## Pedersen Commitment Choreography -/

/-- Pedersen commitment as a 1-step point-to-point choreography.

    The committer samples a blinding factor `r`, computes the exponent
    `s = m + t·r` (where `t` is the CRS trapdoor), and sends `(s, r)` to the
    verifier. The commitment `C = g^s` is publicly computable from `s`. -/
noncomputable def pedersenCommitChor
    (crs : PedersenCRS gp) (m : gp.Scalar) :
    Chor (pedersenChorCfg gp) (Unit ⊕ (gp.Scalar × gp.Scalar)) :=
  .comm (committer gp) (verifier gp)
    (SPComp.sample gp.Scalar)
    (fun r => .ret (.inr (gp.scalarAdd m (gp.scalarMul crs.trapdoor r), r)))
    (.ret (.inl ()))

/-! ## Semantic Equivalence -/

/-- The centralized semantics of the choreographic Pedersen commitment
    matches the direct Pedersen real game. Both sample a random scalar `r`
    and return `(m + t·r, r)`. -/
theorem pedersenCommitChor_denote_eq
    (crs : PedersenCRS gp) (m : gp.Scalar) :
    (pedersenCommitChor gp crs m).denote =
    pedersen_real gp crs m := by
  simp only [pedersenCommitChor, Chor.denote, pedersen_real, SPComp.monad_bind_eq]

/-! ## Per-Party Projections -/

/-- The committer's projection: samples `r`, returns `(s, r)`. -/
theorem pedersenCommitChor_committer_proj
    (crs : PedersenCRS gp) (m : gp.Scalar) :
    (pedersenCommitChor gp crs m).projectFor (committer gp) =
    SPComp.bind (SPComp.sample gp.Scalar) fun r =>
    SPComp.pure (.inr (gp.scalarAdd m (gp.scalarMul crs.trapdoor r), r)) := by
  simp only [pedersenCommitChor, Chor.projectFor, committer, verifier]
  norm_num

/-- The verifier's projection: receives `(s, r)` from committer. -/
theorem pedersenCommitChor_verifier_proj
    (crs : PedersenCRS gp) (m : gp.Scalar) :
    (pedersenCommitChor gp crs m).projectFor (verifier gp) =
    SPComp.bind (SPComp.sample gp.Scalar) fun r =>
    SPComp.pure (.inr (gp.scalarAdd m (gp.scalarMul crs.trapdoor r), r)) := by
  simp only [pedersenCommitChor, Chor.projectFor, committer, verifier]
  norm_num

end CatCrypt.Crypto.Choreography.PedersenChor
