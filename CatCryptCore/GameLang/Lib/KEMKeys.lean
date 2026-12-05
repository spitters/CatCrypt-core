/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Lib.MultiKey
public import CatCryptCore.Crypto.KEM.Games
public import CatCryptCore.ForMathlib.PMFPi
public import CatCryptCore.ForMathlib.PMFUniform
/-!
# Keys of the multi-user KEM games

The key of a single-user KEM hybrid is a key pair, the encapsulations of its challenge slots
and the independent keys of the slots. The slots of `N` users with `Qc` slots each are indexed
by `Fin (N * Qc)`. The joint draw of the key pairs, the encapsulations and the keys of the slots
is the independent draw over the users of the KEM keys.

## Main results

* `KemKey`, `kemKeyDist` — the keys of the single-user hybrids and their eager distribution.
* `hpkeIdx`, `hpkeOmega`, `hpkeKeyA` — the index of a slot, the draw of the key pairs and
  encapsulations of all users, and the map from slot keys to KEM keys.
* `hpke_keyDist_A` — the image of the joint draw under `hpkeKeyA` is the independent draw of
  the KEM keys.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.KEM.Games
open scoped ENNReal

variable {PK SK K C : Type}

/-- The keys of the single-user hybrids: a key pair, the encapsulations of the slots, and the
independent keys of the slots. -/
abbrev KemKey (PK SK K C : Type) (Qe : ℕ) :=
  (PK × SK) × (Fin Qe → K × C) × (Fin Qe → K)

variable (N Qc : ℕ) [Fintype K] [Nonempty K] (S : Scheme PK SK K C) (Qe : ℕ)

/-- The eager distribution of the keys of the single-user hybrids. -/
noncomputable def kemKeyDist : PMF (KemKey PK SK K C Qe) :=
  S.keygen.bind fun ks => (PMF.piFin fun _ => S.encaps ks.1).bind fun xs =>
    (PMF.uniformFintype (Fin Qe → K)).map fun rs => (ks, xs, rs)

/-- The index of a slot of a user among the `N * Qc` keys. -/
def hpkeIdx {N Qc : ℕ} (u : Fin N) (j : Fin Qc) : Fin (N * Qc) := finProdFinEquiv (u, j)

/-- The draw of the key pairs and encapsulations of all the users. -/
noncomputable def hpkeOmega (S : Scheme PK SK K C) (N Qc : ℕ) :
    PMF (Fin N → (PK × SK) × (Fin Qc → K × C)) :=
  PMF.piFin fun _ => S.keygen.bind fun ks =>
    (PMF.piFin fun _ => S.encaps ks.1).map fun xs => (ks, xs)

/-- The key map of the hop from the PRF world to the eager ideal KEM world: the keys of the slots
are the keys of the PRF. -/
def hpkeKeyA (k : (Fin N → (PK × SK) × (Fin Qc → K × C)) × (Fin (N * Qc) → K)) :
    Unit × (Fin N → KemKey PK SK K C Qc) :=
  ((), fun u => ((k.1 u).1, (k.1 u).2, fun j => k.2 (hpkeIdx u j)))

/-- The joint draw of the key pairs, the encapsulations and the keys of the slots is the
independent draw over the users of the KEM keys. -/
theorem hpke_keyDist_A :
    ((hpkeOmega S N Qc).bind fun w =>
        (PMF.uniformFintype (Fin (N * Qc) → K)).map fun φ => (w, φ)).map (hpkeKeyA N Qc) =
      (PMF.pure ()).bind fun w =>
        (PMF.piFin fun _ : Fin N => kemKeyDist S Qc).map fun κ => (w, κ) := by
  let ωD : PMF ((PK × SK) × (Fin Qc → K × C)) :=
    S.keygen.bind fun ks => (PMF.piFin fun _ => S.encaps ks.1).map fun xs => (ks, xs)
  let q : (PK × SK) × (Fin Qc → K × C) → PMF (KemKey PK SK K C Qc) :=
    fun w => (PMF.uniformFintype (Fin Qc → K)).map fun rs => (w.1, w.2, rs)
  have hk : kemKeyDist S Qc = ωD.bind q := by
    simp only [kemKeyDist, ωD, q, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  have hω : hpkeOmega S N Qc = PMF.piFin fun _ : Fin N => ωD := rfl
  let e : (Fin (N * Qc) → K) ≃ (Fin N → Fin Qc → K) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl K)).trans (Equiv.curry (Fin N) (Fin Qc) K)
  rw [PMF.pure_bind, hk, hω, piFin_bind (fun _ => ωD) (fun _ => q), PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun w => ?_)
  simp only [q]
  rw [piFin_uniform_map (fun i (rs : Fin Qc → K) => (((w i).1, (w i).2, rs) : KemKey PK SK K C Qc)),
    ← PMF.uniformFintype_map_equiv e, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  rfl

end CatCrypt.Crypto.CryptoVerifLogic
