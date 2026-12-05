/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.KEMRatchet
public import CatCryptCore.Crypto.Libcrux.Bridge_MLKEM
public import CatCryptCore.Crypto.Signal.DoubleRatchet.SurfaceDeps

/-!
# The KEM ratchet at ML-KEM-768, HKDF-SHA256 and the one-time pad

The module has no counterpart in ACD19, which treats a Diffie-Hellman CKA; it instantiates the
KEM ratchet of `KEMRatchet` at concrete primitives.

The theorems of `CatCrypt.Crypto.Messaging.KEMRatchet` at concrete primitives over 32-byte
strings:

* the KEM is ML-KEM-768, `concreteMLKEM_768`, with the explicit randomness `mlkemCoins768`:
  key generation from the two 32-byte seeds `(d, z)` and encapsulation from the 32-byte message;
* the root step is `hkdfRoot libcruxKdfRk`, HKDF-SHA256 extract of the root key and the KEM key,
  expanded to 64 bytes and split into the next root key and the chain key;
* the chain generator is `libcrux_prg.core`, the two HMAC-SHA256 values of the chain key;
* the AEAD is `libcruxAEAD`, the XOR of a 32-byte message key and a 32-byte block.

`kemRatchetMLKEM768` abbreviates the scheme `acdSM (kemCKA concreteMLKEM_768) ...`.

## Main results

* `mlkem768_kemRatchet_advantage_le` — confidentiality without corruption, with no hypothesis.
* `mlkem768_kemRatchet_corruptAdvantage_le` — security with state corruption and randomness
  leakage, under perfect correctness of ML-KEM-768 at its explicit randomness, a named
  hypothesis: the deployed algorithm fails to decapsulate with a small nonzero probability.
* `mlkem768_kemRatchet_hkdf_corruptAdvantage_le` — the same bound with the PRF-PRNG terms of
  the root step at the dual-PRF advantages of `libcruxKdfRk`.
* `mlkem768_kemRatchet_honest_deliver` — agreement and honest delivery.

Every bound is a sum of advantages at reductions defined in the core library.
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.Messaging.KEMRatchetConcrete

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
  CatCrypt.Examples.KEMDEM CatCrypt.Crypto.Messaging
  CatCrypt.Crypto.Libcrux.Bridge_MLKEM CatCrypt.Crypto.Signal.DoubleRatchet.SurfaceDeps
open scoped ENNReal

/-- 32-byte strings: keys, seeds and blocks. -/
abbrev B32 : Type := Vector UInt8 32

/-- ML-KEM-768 with explicit randomness: key generation from the seeds `(d, z)` and
encapsulation from the 32-byte message `m`. -/
instance mlkemCoins768 : KEMCoins concreteMLKEM_768 (B32 × B32) B32 where
  kgenR := mlkem768_keygen
  encapR := mlkem768_encaps

/-- The algorithms of `concreteMLKEM_768` draw uniform randomness and run `mlkem768_keygen` and
`mlkem768_encaps`. -/
theorem mlkemCoins768_sound : KEMCoins.Sound concreteMLKEM_768 :=
  ⟨rfl, fun _ => rfl⟩

/-- The KEM ratchet at ML-KEM-768, the HKDF-SHA256 root step `hkdfRoot libcruxKdfRk`, the
HMAC-SHA256 chain `libcrux_prg.core` and the one-time-pad AEAD `libcruxAEAD`. -/
noncomputable abbrev kemRatchetMLKEM768 :=
  acdSM (kemCKA concreteMLKEM_768) (hkdfRoot libcruxKdfRk) libcrux_prg.core (libcruxAEAD B32)

/-- **Confidentiality of the concrete KEM ratchet.** For every adversary `A` against the
secure-messaging game over the epochs with messages `msgs`, the advantage of the double ratchet
over ML-KEM-768 with the HKDF-SHA256 root step, the HMAC-SHA256 chain and the one-time-pad AEAD
is at most the sums over the epochs of the KEM-CPA advantages of ML-KEM-768 at `kemCKARed`, the
PRG advantages of the root step at `smRootRed` and the FS-AEAD advantages at `smAEADRed`. -/
theorem mlkem768_kemRatchet_advantage_le {AD : Type} (msgs : List (List (B32 × AD)))
    (A : SMView (Option (Vector UInt8 1088) × Vector UInt8 1184) B32 → SPComp Bool) :
    SM_Advantage (kemCKA concreteMLKEM_768) (hkdfRoot libcruxKdfRk) libcrux_prg.core
        (libcruxAEAD AD) msgs A ≤
      ∑ t ∈ Finset.range msgs.length,
          KEM_CPA_Advantage concreteMLKEM_768
            (kemCKARed concreteMLKEM_768 t (msgs.length - (t + 1))
              (smCKARed (hkdfRoot libcruxKdfRk) libcrux_prg.core (libcruxAEAD AD) msgs t A)) +
        ∑ t ∈ Finset.range msgs.length,
          PRG_Advantage (hkdfRoot libcruxKdfRk)
            (smRootRed (kemCKA concreteMLKEM_768) (hkdfRoot libcruxKdfRk) libcrux_prg.core
              (libcruxAEAD AD) msgs t (msgs.length - (t + 1)) A) +
        ∑ t ∈ Finset.range msgs.length,
          FSAEAD_Advantage libcrux_prg.core (libcruxAEAD AD) (msgs.getD t [])
            (smAEADRed (kemCKA concreteMLKEM_768) libcrux_prg.core (libcruxAEAD AD) msgs t
              (msgs.length - (t + 1)) A) :=
  sm_kem_advantage_le concreteMLKEM_768 concreteMLKEM_768_kgen_isPure
    concreteMLKEM_768_encap_isPure (hkdfRoot libcruxKdfRk) libcrux_prg.core (libcruxAEAD AD)
    msgs A

/-- **The concrete KEM ratchet with state corruption and randomness leakage.** For the delays
`2 ≤ ΔFS`, `2 ≤ ΔPCS`, perfect correctness `hC` of ML-KEM-768 at the randomness of
`mlkemCoins768`, and every adversary `A`, the advantage is at most, for the two challenge modes,
the KEM-CPA advantage of ML-KEM-768 at `kemCorruptRed` and the PRF-PRNG advantage of the root
step at `smcRootRed`, plus the FS-AEAD advantage with corruption at `smcFSRed`. -/
theorem mlkem768_kemRatchet_corruptAdvantage_le (hC : KEMCoins.Correct concreteMLKEM_768)
    {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 2 ≤ ΔPCS)
    (A : SMSchemeAdv (Option (Vector UInt8 1088) × Vector UInt8 1184) B32 B32
      (SMPartySt (Vector UInt8 1184 × Vector UInt8 2400) B32 B32)) :
    kemRatchetMLKEM768.corruptAdvantage ΔFS ΔPCS A ≤
      ∑ b : Bool, KEM_CPA_Advantage concreteMLKEM_768 (kemCorruptRed concreteMLKEM_768 ΔFS ΔPCS
          (smcCKARed (hkdfRoot libcruxKdfRk) libcrux_prg.core (libcruxAEAD B32) b A.toSM)) +
        ∑ b : Bool, PRFPRNG_Advantage (hkdfRoot libcruxKdfRk)
          (smcRootRed (kemCKA concreteMLKEM_768) (hkdfRoot libcruxKdfRk) libcrux_prg.core
            (libcruxAEAD B32) ΔFS ΔPCS b (kemInitP concreteMLKEM_768) A.toSM) +
        FSAEAD_Corrupt_Advantage libcrux_prg.core (libcruxAEAD B32)
          (smcFSRed (kemCKA concreteMLKEM_768) (hkdfRoot libcruxKdfRk) libcrux_prg.core
            (libcruxAEAD B32) ΔFS ΔPCS (kemInitP concreteMLKEM_768) A.toSM) :=
  kemRatchet_corruptAdvantage_le concreteMLKEM_768 mlkemCoins768_sound hC
    (hkdfRoot libcruxKdfRk) libcrux_prg.core (libcruxAEAD B32) hFS hPCS A

/-- **The concrete KEM ratchet with corruption, from the dual-PRF property of HKDF.** Under the
hypotheses of `mlkem768_kemRatchet_corruptAdvantage_le`, the PRF-PRNG terms are replaced by the
dual-PRF advantages of `libcruxKdfRk` at the reductions `ppRedR` and `ppRedL`. -/
theorem mlkem768_kemRatchet_hkdf_corruptAdvantage_le (hC : KEMCoins.Correct concreteMLKEM_768)
    {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS) (hPCS : 2 ≤ ΔPCS)
    (A : SMSchemeAdv (Option (Vector UInt8 1088) × Vector UInt8 1184) B32 B32
      (SMPartySt (Vector UInt8 1184 × Vector UInt8 2400) B32 B32)) :
    kemRatchetMLKEM768.corruptAdvantage ΔFS ΔPCS A ≤
      ∑ b : Bool, KEM_CPA_Advantage concreteMLKEM_768 (kemCorruptRed concreteMLKEM_768 ΔFS ΔPCS
          (smcCKARed (hkdfRoot libcruxKdfRk) libcrux_prg.core (libcruxAEAD B32) b A.toSM)) +
        ∑ b : Bool, (DualPRF_Right_Advantage libcruxKdfRk (ppRedR libcruxKdfRk
            (smcRootRed (kemCKA concreteMLKEM_768) (hkdfRoot libcruxKdfRk) libcrux_prg.core
              (libcruxAEAD B32) ΔFS ΔPCS b (kemInitP concreteMLKEM_768) A.toSM)) +
          DualPRF_Left_Advantage libcruxKdfRk (ppRedL (Key := B32)
            (smcRootRed (kemCKA concreteMLKEM_768) (hkdfRoot libcruxKdfRk) libcrux_prg.core
              (libcruxAEAD B32) ΔFS ΔPCS b (kemInitP concreteMLKEM_768) A.toSM))) +
        FSAEAD_Corrupt_Advantage libcrux_prg.core (libcruxAEAD B32)
          (smcFSRed (kemCKA concreteMLKEM_768) (hkdfRoot libcruxKdfRk) libcrux_prg.core
            (libcruxAEAD B32) ΔFS ΔPCS (kemInitP concreteMLKEM_768) A.toSM) :=
  kemRatchet_hkdf_corruptAdvantage_le concreteMLKEM_768 mlkemCoins768_sound hC libcruxKdfRk
    libcrux_prg.core (libcruxAEAD B32) hFS hPCS A

/-- Decryption of the one-time-pad AEAD inverts encryption. -/
theorem libcruxAEAD_decrypt_encrypt (k m ad : B32) :
    (libcruxAEAD B32).decrypt k ((libcruxAEAD B32).encrypt k m ad) ad = some m := by
  exact congrArg some (CryptoWord.wxor_left_cancel k m)

/-- **Honest delivery in the concrete KEM ratchet.** Under perfect correctness of ML-KEM-768 at
the randomness of `mlkemCoins768`, from a sender state `s` and a receiver state `r` related by
`kemCKARel` with equal root keys, after the sender opens an epoch with the randomness `x` and the
receiver receives its public value, the root keys agree, the receiving chain is the sending
chain, `kemCKARel` holds with the roles exchanged, and the first message the sender encrypts
decrypts to its plaintext. -/
theorem mlkem768_kemRatchet_honest_deliver (hC : KEMCoins.Correct concreteMLKEM_768)
    (s r : SMPartySt (Vector UInt8 1184 × Vector UInt8 2400) B32 B32)
    (hsr : kemCKARel concreteMLKEM_768 s.ck r.ck) (hrk : s.rk = r.rk) (x : B32 × (B32 × B32))
    (m : B32 × B32) :
    (kemRatchetMLKEM768.recv r (kemRatchetMLKEM768.ratchet s x).2).rk =
        (kemRatchetMLKEM768.ratchet s x).1.rk ∧
      (kemRatchetMLKEM768.recv r (kemRatchetMLKEM768.ratchet s x).2).rcv =
        (kemRatchetMLKEM768.ratchet s x).1.snd ∧
      kemCKARel concreteMLKEM_768
        (kemRatchetMLKEM768.recv r (kemRatchetMLKEM768.ratchet s x).2).ck
        (kemRatchetMLKEM768.ratchet s x).1.ck ∧
      ∃ sa s' c,
        (kemRatchetMLKEM768.recv r (kemRatchetMLKEM768.ratchet s x).2).rcv = some sa ∧
        kemRatchetMLKEM768.send (kemRatchetMLKEM768.ratchet s x).1 m = some (s', c) ∧
        (libcruxAEAD B32).decrypt (libcrux_prg.core.stretch sa).1 c m.2 = some m.1 :=
  kemRatchet_honest_deliver concreteMLKEM_768 hC (hkdfRoot libcruxKdfRk) libcrux_prg.core
    (libcruxAEAD B32) libcruxAEAD_decrypt_encrypt s r hsr hrk x m

end CatCrypt.Crypto.Messaging.KEMRatchetConcrete
