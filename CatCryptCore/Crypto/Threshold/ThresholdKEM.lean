/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Threshold.DKG
public import CatCryptCore.Crypto.UC
public import CatCryptCore.Crypto.UCFromGame

/-!
# Generic Threshold KEM Framework

A threshold KEM scheme consists of:
1. **DKG**: distributed key generation producing group PK + per-party SK shares
2. **Encapsulation**: standard (non-threshold) — anyone can encapsulate
3. **Threshold decapsulation**: ≥ t parties jointly decapsulate

This is the KEM analogue of `ThresholdSigScheme`. It enables threshold
versions of ML-KEM (NIST IR 8214C Class N) and threshold ElGamal.

## Corrupted view

A threshold KEM with explicit shares (`ThresholdKEMShared`) gives each party `i`
a key share and a partial decryption `partDec (share i) ct`. A static adversary
corrupting the parties `C : Fin d → Fin n` sees the public key, the challenge
ciphertext, the key, the corrupted key shares and the decryption shares of every
party for the challenge ciphertext (`ThresholdKEMShared.realView`). Threshold
security of decryption (Shoup and Gennaro, TDH1) is the statement that this view
is produced by a simulator given only the public key, the ciphertext and the key
(`ThresholdKEMShared.idealView`): the decryption shares reveal nothing beyond the
key they combine to.

## Main Definitions

* `ThresholdKEMScheme` -- generic threshold KEM structure
* `ThresholdKEMScheme.Correct` -- decapsulation correctness
* `ThresholdKEMShared` -- a threshold KEM with key shares and decryption shares
* `ThresholdKEMShared.realView` / `idealView` -- the corrupted parties' view and
  its simulation from `(pk, ct, key)`
* `ThresholdKEMSpec` -- UC specification: the leakage is the corrupted view
* `threshold_kem_uc` -- UC emulation at error `0` from an equality of the real
  and simulated views

## References

* NIST IR 8214C -- *Initial Public Draft: Threshold Cryptography*. 2026-01-20.
* Shoup, Gennaro -- *Securing Threshold Cryptosystems against Chosen Ciphertext
  Attack*. J. Cryptology 15(2), 2002.
* Boneh, Gennaro, Goldfeder, et al. -- *Threshold Cryptosystems From Threshold
  Fully Homomorphic Encryption*. CRYPTO 2018.
-/

@[expose] public section

namespace CatCrypt.Crypto.Threshold

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open scoped ENNReal

/-! ## Threshold KEM Scheme -/

/-- Generic threshold KEM scheme.

    Parameterized by:
    - `PK`  : public key type (group public key)
    - `SK`  : secret key type (full key for abstract decapsulation)
    - `Key` : shared secret type
    - `CT`  : ciphertext type
    - `n`   : number of parties
    - `t`   : threshold -/
structure ThresholdKEMScheme (PK SK Key CT : Type) (n t : Nat) where
  /-- Distributed key generation. -/
  dkg : SPComp (PK × SK)
  /-- Encapsulation: standard (non-threshold). -/
  encaps : PK → SPComp (CT × Key)
  /-- Threshold decapsulation: abstract multi-party decapsulation. -/
  threshDecaps : SK → CT → SPComp (Option Key)

namespace ThresholdKEMScheme

variable {PK SK Key CT : Type} {n t : Nat}

/-- Correctness: honest encaps then decaps recovers the shared secret. -/
def Correct (K : ThresholdKEMScheme PK SK Key CT n t) : Prop :=
  ∀ (pk : PK) (sk : SK),
    SPComp.bind (K.encaps pk) (fun (ct', key') =>
      SPComp.bind (K.threshDecaps sk ct') (fun res =>
        SPComp.pure (res = some key'))) =
    SPComp.bind (K.encaps pk) (fun _ =>
      SPComp.pure true)

/-- DKG is heap-independent. -/
def DKGIsPure (K : ThresholdKEMScheme PK SK Key CT n t) : Prop :=
  SPComp.IsPure K.dkg

/-- Encapsulation is heap-independent. -/
def EncapsIsPure (K : ThresholdKEMScheme PK SK Key CT n t) : Prop :=
  ∀ pk, SPComp.IsPure (K.encaps pk)

end ThresholdKEMScheme

/-! ## Threshold KEM with key shares and decryption shares -/

/-- A threshold KEM whose secret key is the vector of the `n` parties' key shares,
    with the partial decryption `partDec` each party computes from its share. -/
structure ThresholdKEMShared (PK Key CT Share DShare : Type) (n t : Nat) extends
    ThresholdKEMScheme PK (Fin n → Share) Key CT n t where
  /-- Partial decryption of a ciphertext under one party's key share. -/
  partDec : Share → CT → DShare

/-- The view of a static adversary corrupting `d` parties: public key,
    ciphertext, key, the corrupted parties' key shares and all decryption shares
    for the ciphertext. -/
abbrev CorruptKEMView (PK Key CT Share DShare : Type) (n d : Nat) : Type :=
  PK × CT × Key × (Fin d → Share) × (Fin n → DShare)

namespace ThresholdKEMShared

variable {PK Key CT Share DShare : Type} {n t d : Nat}

/-- The real view of the parties `C`: key generation, encapsulation under the
    public key, the key shares of `C` and the decryption shares of all parties
    for the ciphertext. -/
noncomputable def realView (K : ThresholdKEMShared PK Key CT Share DShare n t)
    (C : Fin d → Fin n) : SPComp (CorruptKEMView PK Key CT Share DShare n d) :=
  SPComp.bind K.dkg (fun ks =>
    SPComp.bind (K.encaps ks.1) (fun ck =>
      SPComp.pure (ks.1, ck.1, ck.2, fun j => ks.2 (C j), fun i => K.partDec (ks.2 i) ck.1)))

/-- The simulated view: the functionality generates the keys and encapsulates, and
    the simulator `sim` produces the corrupted shares and the decryption shares
    from the public key, the ciphertext and the key alone. -/
noncomputable def idealView (K : ThresholdKEMShared PK Key CT Share DShare n t)
    (sim : PK → CT → Key → SPComp ((Fin d → Share) × (Fin n → DShare))) :
    SPComp (CorruptKEMView PK Key CT Share DShare n d) :=
  SPComp.bind K.dkg (fun ks =>
    SPComp.bind (K.encaps ks.1) (fun ck =>
      SPComp.bind (sim ks.1 ck.1 ck.2) (fun v =>
        SPComp.pure (ks.1, ck.1, ck.2, v.1, v.2))))

end ThresholdKEMShared

/-! ## UC Specification for Threshold KEM -/

/-- UC specification for threshold decryption against the corrupted set: the
    honest channel carries the key, the leakage is the corrupted view. -/
noncomputable def ThresholdKEMSpec (PK Key CT Share DShare : Type) (n d : Nat) (V : Type) :
    UCSpec where
  hon := Unit
  out := Key
  leak := CorruptKEMView PK Key CT Share DShare n d
  sim_if := CorruptKEMView PK Key CT Share DShare n d
  view := V

variable {PK Key CT Share DShare : Type} {n t d : Nat}

/-- Threshold KEM real protocol: the corrupted view of `C`. -/
noncomputable def threshold_kem_real (K : ThresholdKEMShared PK Key CT Share DShare n t)
    (C : Fin d → Fin n) :
    Unit → SPComp (Key ⊕ CorruptKEMView PK Key CT Share DShare n d) :=
  fun _ => SPComp.bind (K.realView C) (fun v => SPComp.pure (Sum.inr v))

/-- Threshold KEM ideal protocol: the view produced by the simulator `sim`. -/
noncomputable def threshold_kem_ideal (K : ThresholdKEMShared PK Key CT Share DShare n t)
    (sim : PK → CT → Key → SPComp ((Fin d → Share) × (Fin n → DShare))) :
    Unit → SPComp (Key ⊕ CorruptKEMView PK Key CT Share DShare n d) :=
  fun _ => SPComp.bind (K.idealView sim) (fun v => SPComp.pure (Sum.inr v))

open CatCrypt.Crypto.UCGame in
/-- Threshold KEM UC emulation at error `0` for the corrupted set `C`, through
    `UCFromProtocol.uc`, when the simulator `sim` reproduces the corrupted view
    exactly. -/
theorem threshold_kem_uc (K : ThresholdKEMShared PK Key CT Share DShare n t)
    (C : Fin d → Fin n) (sim : PK → CT → Key → SPComp ((Fin d → Share) × (Fin n → DShare)))
    (V : Type) (h : K.realView C = K.idealView sim) :
    UCEmulates 0 (ThresholdKEMSpec PK Key CT Share DShare n d V)
      (threshold_kem_real K C) (threshold_kem_ideal K sim) := by
  have hp : threshold_kem_real K C = threshold_kem_ideal K sim := by
    funext u; simp only [threshold_kem_real, threshold_kem_ideal, h]
  exact UCFromProtocol.uc (self := @ucFromProtocol_of_eq _ _ _ _ _ _ ⟨hp⟩)

end CatCrypt.Crypto.Threshold
