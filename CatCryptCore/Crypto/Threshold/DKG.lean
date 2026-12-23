/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UC
public import CatCryptCore.Crypto.MPC.Config
public import CatCryptCore.Crypto.UCFromGame

/-!
# Generic Distributed Key Generation (DKG) Framework

Generic DKG ideal functionality and UC security definition, parameterized
over key types and party configuration. Instantiated by FROST (Feldman VSS)
and Threshold ML-DSA.

NIST IR 8214C (2026-01-20) requires threshold schemes to specify DKG security
separately from signing security, enabling modular composition.

## Corrupted view

A static adversary corrupting the parties `C : Fin d → Fin n` sees the group
public key, the broadcast data `aux` (for Feldman VSS: the commitments to the
sharing polynomial) and the key shares of `C` (`DKGView`). DKG secrecy (Gennaro,
Jarecki, Krawczyk, Rabin) is the statement that this view is produced by a
simulator from the public key alone, while the honest parties' outputs come from
the functionality `F_DKG`.

## Main Definitions

* `DKGConfig` -- generic DKG parameters (n parties, threshold t, key types)
* `F_DKG` -- ideal DKG functionality (outputs group PK + individual shares)
* `DKGView` -- the corrupted parties' view `(pk, aux, shares of C)`
* `DKGSpec` -- UC specification for DKG, leaking the corrupted view
* `dkg_real` / `dkg_ideal` -- real view of `C` and its simulation from the public key
* `DKGUCSecure` -- DKG UC security; `dkg_uc_of_view_eq` proves it at error `0`
  from an equality of the real and simulated views

## References

* NIST IR 8214C -- *Initial Public Draft: Threshold Cryptography*. 2026-01-20.
* Gennaro, Jarecki, Krawczyk, Rabin -- *Secure Distributed Key Generation for
  Discrete-Log Based Cryptosystems*. J. Cryptology, 2007.
* Feldman -- *A Practical Scheme for Non-interactive Verifiable Secret Sharing*.
  FOCS 1987.
-/

@[expose] public section

namespace CatCrypt.Crypto.Threshold

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open scoped ENNReal

/-! ## DKG Configuration -/

/-- Generic DKG configuration.

    Parameterized by:
    - `n` : total number of parties
    - `t` : corruption/reconstruction threshold
    - `PK` : public key type (group public key)
    - `SK` : individual share type (per-party secret)
    - `Aux` : auxiliary data type (e.g., verification shares, commitments) -/
structure DKGConfig where
  /-- Total number of parties. -/
  n : Nat
  /-- Threshold (corruption bound / reconstruction threshold). -/
  t : Nat
  /-- Public key type (group public key). -/
  PK : Type
  /-- Secret share type (per-party). -/
  SK : Type
  /-- Auxiliary data (e.g., verification shares). -/
  Aux : Type
  /-- At least one party. -/
  hn : n ≥ 1 := by omega
  /-- Threshold at most n. -/
  htn : t ≤ n := by omega

variable (dcfg : DKGConfig)

/-! ## DKG Output -/

/-- Output of a DKG protocol: group public key + per-party shares + auxiliary data. -/
structure DKGOutput where
  /-- Group public key (jointly computed). -/
  groupPK : dcfg.PK
  /-- Individual secret shares (one per party). -/
  shares : Fin dcfg.n → dcfg.SK
  /-- Auxiliary data (verification shares, commitments, etc.). -/
  aux : dcfg.Aux

/-! ## Ideal DKG Functionality -/

/-- Ideal DKG functionality F_DKG.

    The ideal functionality:
    1. Samples keys with the honest key generation `keyGen`
    2. Distributes shares to parties
    3. Leaks only the public key and auxiliary data to the adversary

    The `keyGen` parameter captures the honest key generation algorithm. -/
noncomputable def F_DKG (keyGen : SPComp (DKGOutput dcfg)) :
    Unit → SPComp (DKGOutput dcfg) :=
  fun () => keyGen

/-! ## Corrupted view and UC Specification -/

/-- The view of a static adversary corrupting `d` parties: the group public key,
    the broadcast data and the corrupted parties' key shares. -/
abbrev DKGView (d : Nat) : Type := dcfg.PK × dcfg.Aux × (Fin d → dcfg.SK)

/-- UC specification for DKG against `d` corrupted parties.

    - Honest input: `Unit` (DKG is initiated, not parameterized)
    - Honest output: `DKGOutput` (public key + shares)
    - Leak: `DKGView dcfg d`, the corrupted parties' view
    - Sim_if: same shape as leak -/
noncomputable def DKGSpec (d : Nat) (V : Type) : UCSpec where
  hon := Unit
  out := DKGOutput dcfg
  leak := DKGView dcfg d
  sim_if := DKGView dcfg d
  view := V

/-! ## Real and Ideal DKG Protocols -/

variable {d : Nat}

/-- DKG real protocol: runs `keyGen` and leaks the view of the corrupted parties
    `C`, i.e. the public key, the broadcast data and their key shares. -/
noncomputable def dkg_real (keyGen : SPComp (DKGOutput dcfg)) (C : Fin d → Fin dcfg.n) :
    Unit → SPComp (DKGOutput dcfg ⊕ DKGView dcfg d) :=
  fun u => SPComp.bind (F_DKG dcfg keyGen u) (fun out =>
    SPComp.pure (Sum.inr (out.groupPK, out.aux, fun j => out.shares (C j))))

/-- DKG ideal protocol: `F_DKG` generates the keys, and the simulator `sim`
    produces the broadcast data and the corrupted shares from the public key. -/
noncomputable def dkg_ideal (keyGen : SPComp (DKGOutput dcfg))
    (sim : dcfg.PK → SPComp (dcfg.Aux × (Fin d → dcfg.SK))) :
    Unit → SPComp (DKGOutput dcfg ⊕ DKGView dcfg d) :=
  fun u => SPComp.bind (F_DKG dcfg keyGen u) (fun out =>
    SPComp.bind (sim out.groupPK) (fun v => SPComp.pure (Sum.inr (out.groupPK, v.1, v.2))))

/-! ## DKG UC Security -/

/-- DKG UC security against the corrupted parties `C` with simulator `sim`: the
    real DKG protocol UC-emulates the ideal DKG with error `ε`. -/
def DKGUCSecure (ε : ℝ≥0∞) (V : Type) (keyGen : SPComp (DKGOutput dcfg))
    (C : Fin d → Fin dcfg.n) (sim : dcfg.PK → SPComp (dcfg.Aux × (Fin d → dcfg.SK))) : Prop :=
  UCEmulates ε (DKGSpec dcfg d V) (dkg_real dcfg keyGen C) (dkg_ideal dcfg keyGen sim)

open CatCrypt.Crypto.UCGame in
/-- DKG UC security at error `0`, through `UCFromProtocol.uc`, when the simulator
    reproduces the corrupted view exactly. -/
theorem dkg_uc_of_view_eq (V : Type) (keyGen : SPComp (DKGOutput dcfg))
    (C : Fin d → Fin dcfg.n) (sim : dcfg.PK → SPComp (dcfg.Aux × (Fin d → dcfg.SK)))
    (h : dkg_real dcfg keyGen C = dkg_ideal dcfg keyGen sim) :
    DKGUCSecure dcfg 0 V keyGen C sim :=
  UCFromProtocol.uc (self := @ucFromProtocol_of_eq _ _ _ _ _ _ ⟨h⟩)

end CatCrypt.Crypto.Threshold
