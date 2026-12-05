/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Messaging.KEMCKACorrupt
public import CatCryptCore.Crypto.Messaging.SMScheme
public import CatCryptCore.Crypto.Messaging.SMCorrupt
public import CatCryptCore.Crypto.Messaging.DoubleRatchet

/-!
# The KEM ratchet

The KEM ratchet is the double ratchet of Alwen, Coretti and Dodis over the KEM CKA: the
secure-messaging scheme `acdSM (kemCKA KEM) R G D` of the core library, with the CKA
`kemCKA KEM` of a KEM, the root KDF `R`, the chain generator `G` and the AEAD `D`. A send
encapsulates under the peer's last encapsulation key and sends a fresh encapsulation key, the
KEM key enters the root step `R`, and the chain `G` gives one message key per message. This
model is the specification of the KEM ratchet of our own design, of which the former Rust crate
`kem-ratchet-model-hax` was an implementation; it is distinct from the SPQR ratchet of Signal.

## Main results

* `sm_kem_advantage_le` — confidentiality without corruption: the secure-messaging advantage of
  the KEM ratchet is at most the KEM-CPA advantages of `kemCKARed` at the CKA reductions
  `smCKARed`, plus the PRG terms of the root KDF and the FS-AEAD terms of the messages.
* `kemRatchet_corruptAdvantage_le` — security with state corruption and randomness leakage, for
  the delays `2 ≤ ΔFS` and `2 ≤ ΔPCS` and a sound and correct KEM with explicit randomness: the
  KEM-CPA advantages of `kemCorruptRed`, the PRF-PRNG terms of the root KDF and the FS-AEAD
  term with corruption.
* `kemRatchet_hkdf_corruptAdvantage_le` — the same bound for the root step `hkdfRoot H`, with
  the PRF-PRNG terms bounded by the dual-PRF advantages of `H`.
* `acdSM_honest_step`, `acdSM_honest_deliver`, `kemRatchet_honest_deliver` — agreement: after an
  honest ratchet step and its receipt, the receiver holds the root key and the receiving chain
  equal to the sender's root key and sending chain, and a message delivered without interference
  decrypts to its plaintext.

Every bound is a sum of advantages at reductions defined in the core library; none assumes a
bound on the advantage of all adversaries.
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.Messaging

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
  CatCrypt.Examples.KEMDEM
open scoped ENNReal

section Passive

variable {PK SK K E RK Sa W Ct AD : Type} [Fintype K] [Nonempty K] [Finite E] [Nonempty E]
  [Inhabited K] [Fintype RK] [Nonempty RK] [Fintype Sa] [Nonempty Sa] [SampleableType W]
  [SampleableType Ct]

/-- **Confidentiality of the KEM ratchet.** For a KEM whose key generation and encapsulation do
not touch the heap and every adversary `A` against the secure-messaging game over the epochs with
messages `msgs`, the advantage of the double ratchet over `kemCKA KEM` is at most the sum over
the epochs `t` of the KEM-CPA advantage of `kemCKARed` at the CKA reduction `smCKARed`, the PRG
advantage of the root KDF `R` at `smRootRed` and the FS-AEAD advantage at `smAEADRed`. -/
theorem sm_kem_advantage_le (KEM : KEMScheme PK SK K E) (hkgen : SPComp.IsPure KEM.kgen)
    (hencap : ∀ pk, SPComp.IsPure (KEM.encap pk)) (R : PRGDef (RK × K) (RK × Sa))
    (G : PRGDef Sa (W × Sa)) (D : AEADDef W Ct AD) (msgs : List (List (W × AD)))
    (A : SMView (Option E × PK) Ct → SPComp Bool) :
    SM_Advantage (kemCKA KEM) R G D msgs A ≤
      ∑ t ∈ Finset.range msgs.length,
          KEM_CPA_Advantage KEM
            (kemCKARed KEM t (msgs.length - (t + 1)) (smCKARed R G D msgs t A)) +
        ∑ t ∈ Finset.range msgs.length,
          PRG_Advantage R (smRootRed (kemCKA KEM) R G D msgs t (msgs.length - (t + 1)) A) +
        ∑ t ∈ Finset.range msgs.length,
          FSAEAD_Advantage G D (msgs.getD t [])
            (smAEADRed (kemCKA KEM) G D msgs t (msgs.length - (t + 1)) A) := by
  have := Fintype.ofFinite E
  have h := sm_advantage_le (kemCKA KEM) R G D msgs A
  simp only [kemCKA_advantage_eq KEM hkgen hencap] at h
  exact h

end Passive

section Corrupt

variable {PK SK K E Rg Re RK Sa W Ct : Type} [Fintype Rg] [Nonempty Rg] [Fintype Re]
  [Nonempty Re] [Fintype K] [Nonempty K] [Inhabited K] [DecidableEq K] [Fintype RK]
  [Nonempty RK] [DecidableEq RK] [Fintype Sa] [Nonempty Sa] [SampleableType W]
  [SampleableType Ct]

/-- **The KEM ratchet with state corruption and randomness leakage.** Let `KEM` be a sound and
correct KEM with explicit randomness. For the delays `2 ≤ ΔFS`, `2 ≤ ΔPCS` and every adversary
`A` against `acdSM (kemCKA KEM) R G D`, the advantage is at most, for the two challenge modes
`b`, the KEM-CPA advantage of `kemCorruptRed KEM ΔFS ΔPCS (smcCKARed R G D b A.toSM)` and the
PRF-PRNG advantage of the root KDF `R` at `smcRootRed`, plus the FS-AEAD advantage with
corruption of `G` and `D` at `smcFSRed`. -/
theorem kemRatchet_corruptAdvantage_le (KEM : KEMScheme PK SK K E) [KEMCoins KEM Rg Re]
    (hS : KEMCoins.Sound KEM) (hC : KEMCoins.Correct KEM) (R : PRGDef (RK × K) (RK × Sa))
    (G : PRGDef Sa (W × Sa)) (D : AEADDef W Ct) {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS)
    (hPCS : 2 ≤ ΔPCS) (A : SMSchemeAdv (Option E × PK) W Ct (SMPartySt (PK × SK) RK Sa)) :
    (acdSM (kemCKA KEM) R G D).corruptAdvantage ΔFS ΔPCS A ≤
      ∑ b : Bool, KEM_CPA_Advantage KEM (kemCorruptRed KEM ΔFS ΔPCS (smcCKARed R G D b A.toSM)) +
        ∑ b : Bool, PRFPRNG_Advantage R
          (smcRootRed (kemCKA KEM) R G D ΔFS ΔPCS b (kemInitP KEM) A.toSM) +
        FSAEAD_Corrupt_Advantage G D
          (smcFSRed (kemCKA KEM) R G D ΔFS ΔPCS (kemInitP KEM) A.toSM) := by
  refine (acdSM_corruptAdvantage_le (kemCKA KEM) (kemCKACoins_sound KEM hS)
    (kemCKA_ckaCorrect KEM hC) (kemInitP KEM) (kemCKA_init_eq KEM hS) (kemInitP_rel KEM) R G D
    hFS (by omega) A).trans ?_
  gcongr with b _
  exact kemCKA_corrupt_advantage_le KEM hS (by omega) hPCS _

/-- **The KEM ratchet with the HKDF-shaped root step.** With the root step `hkdfRoot H` of a
dual PRF `H`, the PRF-PRNG terms of `kemRatchet_corruptAdvantage_le` are at most the dual-PRF
advantages of `H` at the reductions `ppRedR` and `ppRedL` (`hkdfRoot_prfprng_le`). -/
theorem kemRatchet_hkdf_corruptAdvantage_le (KEM : KEMScheme PK SK K E) [KEMCoins KEM Rg Re]
    (hS : KEMCoins.Sound KEM) (hC : KEMCoins.Correct KEM) (H : RK → K → RK × Sa)
    (G : PRGDef Sa (W × Sa)) (D : AEADDef W Ct) {ΔFS ΔPCS : ℕ} (hFS : 2 ≤ ΔFS)
    (hPCS : 2 ≤ ΔPCS) (A : SMSchemeAdv (Option E × PK) W Ct (SMPartySt (PK × SK) RK Sa)) :
    (acdSM (kemCKA KEM) (hkdfRoot H) G D).corruptAdvantage ΔFS ΔPCS A ≤
      ∑ b : Bool, KEM_CPA_Advantage KEM
          (kemCorruptRed KEM ΔFS ΔPCS (smcCKARed (hkdfRoot H) G D b A.toSM)) +
        ∑ b : Bool, (DualPRF_Right_Advantage H (ppRedR H
            (smcRootRed (kemCKA KEM) (hkdfRoot H) G D ΔFS ΔPCS b (kemInitP KEM) A.toSM)) +
          DualPRF_Left_Advantage H (ppRedL (Key := K)
            (smcRootRed (kemCKA KEM) (hkdfRoot H) G D ΔFS ΔPCS b (kemInitP KEM) A.toSM))) +
        FSAEAD_Corrupt_Advantage G D
          (smcFSRed (kemCKA KEM) (hkdfRoot H) G D ΔFS ΔPCS (kemInitP KEM) A.toSM) := by
  refine (kemRatchet_corruptAdvantage_le KEM hS hC (hkdfRoot H) G D hFS hPCS A).trans ?_
  gcongr with b
  exact hkdfRoot_prfprng_le H _

end Corrupt

section Honest

variable {Sc Msg Key Rand RK Sa W Ct : Type} [SampleableType W] [SampleableType Ct] [Fintype RK]
  [Nonempty RK]

/-- **An honest step of the ACD construction.** For a CKA correct along `J`, a sender state `s`
and a receiver state `r` whose CKA states are related by `J` and whose root keys agree, after the
sender opens an epoch with the randomness `x` and the receiver receives its public value, the
receiver's root key and receiving chain are the sender's root key and sending chain, and `J`
relates the receiver's CKA state to the sender's with the roles exchanged. -/
theorem acdSM_honest_step (C : CKADef Sc Msg Key) [CKACoins C Rand] {J : Sc → Sc → Prop}
    (hJ : CKACorrect C J) (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (W × Sa))
    (D : AEADDef W Ct) (s r : SMPartySt Sc RK Sa) (hsr : J s.ck r.ck) (hrk : s.rk = r.rk)
    (x : Rand) :
    ((acdSM C R G D).recv r ((acdSM C R G D).ratchet s x).2).rk =
        ((acdSM C R G D).ratchet s x).1.rk ∧
      ((acdSM C R G D).recv r ((acdSM C R G D).ratchet s x).2).rcv =
        ((acdSM C R G D).ratchet s x).1.snd ∧
      J ((acdSM C R G D).recv r ((acdSM C R G D).ratchet s x).2).ck
        ((acdSM C R G D).ratchet s x).1.ck := by
  have hk := hJ.key s.ck r.ck x hsr
  have hn := hJ.next s.ck r.ck x hsr
  simp only [acdSM, acdSMAD]
  refine ⟨?_, ?_, hn⟩
  · grind
  · grind

/-- **Honest delivery in the ACD construction.** Under the hypotheses of `acdSM_honest_step` and
for an AEAD `D` whose decryption inverts encryption, the first message `m` the sender encrypts
after opening the epoch decrypts under the next key of the receiver's receiving chain to its
plaintext. -/
theorem acdSM_honest_deliver (C : CKADef Sc Msg Key) [CKACoins C Rand] {J : Sc → Sc → Prop}
    (hJ : CKACorrect C J) (R : PRGDef (RK × Key) (RK × Sa)) (G : PRGDef Sa (W × Sa))
    (D : AEADDef W Ct) (hD : ∀ k m ad, D.decrypt k (D.encrypt k m ad) ad = some m)
    (s r : SMPartySt Sc RK Sa) (hsr : J s.ck r.ck) (hrk : s.rk = r.rk) (x : Rand) (m : W × W) :
    ∃ sa s' c, ((acdSM C R G D).recv r ((acdSM C R G D).ratchet s x).2).rcv = some sa ∧
      (acdSM C R G D).send ((acdSM C R G D).ratchet s x).1 m = some (s', c) ∧
      D.decrypt (G.stretch sa).1 c m.2 = some m.1 := by
  obtain ⟨-, hrcv, -⟩ := acdSM_honest_step C hJ R G D s r hsr hrk x
  rw [hrcv]
  simp only [acdSM, acdSMAD, Option.map_some]
  exact ⟨_, _, _, rfl, rfl, hD _ _ _⟩

end Honest

section HonestKEM

variable {PK SK K E Rg Re RK Sa W Ct : Type} [Inhabited K] [SampleableType W]
  [SampleableType Ct] [Fintype RK] [Nonempty RK]

/-- **Honest delivery in the KEM ratchet.** For a correct KEM with explicit randomness, a sender
state `s` and a receiver state `r` whose CKA states are related by `kemCKARel` (the sender holds
the encapsulation key of a generated key pair whose decapsulation key the receiver holds) and
whose root keys agree, after the sender opens an epoch and the receiver receives its public
value, the two root keys agree, the receiver's receiving chain is the sender's sending chain,
`kemCKARel` holds with the roles exchanged, and the first message the sender encrypts decrypts
to its plaintext under an AEAD whose decryption inverts encryption. -/
theorem kemRatchet_honest_deliver (KEM : KEMScheme PK SK K E) [KEMCoins KEM Rg Re]
    (hC : KEMCoins.Correct KEM) (R : PRGDef (RK × K) (RK × Sa)) (G : PRGDef Sa (W × Sa))
    (D : AEADDef W Ct) (hD : ∀ k m ad, D.decrypt k (D.encrypt k m ad) ad = some m)
    (s r : SMPartySt (PK × SK) RK Sa) (hsr : kemCKARel KEM s.ck r.ck) (hrk : s.rk = r.rk)
    (x : Re × Rg) (m : W × W) :
    ((acdSM (kemCKA KEM) R G D).recv r ((acdSM (kemCKA KEM) R G D).ratchet s x).2).rk =
        ((acdSM (kemCKA KEM) R G D).ratchet s x).1.rk ∧
      ((acdSM (kemCKA KEM) R G D).recv r ((acdSM (kemCKA KEM) R G D).ratchet s x).2).rcv =
        ((acdSM (kemCKA KEM) R G D).ratchet s x).1.snd ∧
      kemCKARel KEM
        ((acdSM (kemCKA KEM) R G D).recv r ((acdSM (kemCKA KEM) R G D).ratchet s x).2).ck
        ((acdSM (kemCKA KEM) R G D).ratchet s x).1.ck ∧
      ∃ sa s' c,
        ((acdSM (kemCKA KEM) R G D).recv r ((acdSM (kemCKA KEM) R G D).ratchet s x).2).rcv =
          some sa ∧
        (acdSM (kemCKA KEM) R G D).send ((acdSM (kemCKA KEM) R G D).ratchet s x).1 m =
          some (s', c) ∧
        D.decrypt (G.stretch sa).1 c m.2 = some m.1 :=
  ⟨(acdSM_honest_step (kemCKA KEM) (kemCKA_ckaCorrect KEM hC) R G D s r hsr hrk x).1,
    (acdSM_honest_step (kemCKA KEM) (kemCKA_ckaCorrect KEM hC) R G D s r hsr hrk x).2.1,
    (acdSM_honest_step (kemCKA KEM) (kemCKA_ckaCorrect KEM hC) R G D s r hsr hrk x).2.2,
    acdSM_honest_deliver (kemCKA KEM) (kemCKA_ckaCorrect KEM hC) R G D hD s r hsr hrk x m⟩

end HonestKEM

end CatCrypt.Crypto.Messaging
