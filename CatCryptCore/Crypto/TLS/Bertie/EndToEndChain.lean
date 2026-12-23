/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.EndToEndAuth
public import CatCryptCore.Crypto.TLS.Bertie.HandleChainSum
public import CatCryptCore.Crypto.TLS.Bertie.EndToEndWhole

/-!
# TLS 1.3 over Bertie, end to end, at the whole handshake

The contract `chainThreaded` of the whole handshake chain of Bertie (server and client hello,
`get_server_signature_no_psk`, `put_server_signature` and the Finished functions) is a contract at
the provider with signing and MAC queries whose guard is `CGuard ks e dE R`, which is the guard
`sGuardOn (LMGuard e dE R) ks e` of `tls_bertie_e2e_auth`. The end-to-end bound therefore holds
at the contract `chainAuth`, the contract `authP` of the chain at a key table.

## Main definitions

* `chainAuth` — the contract of the whole chain at the provider `bStepL` with reads at `RA R`
* `rngFSpec`, `chainAuthSpec` — the random fill and the contract at the specification
  dependencies

## Main results

* `tls_bertie_e2e_chain` — the end-to-end bound at the whole handshake chain
* `hashTotal_spec`, `hashTr_fin` — the hypotheses `HashTotal` and `HashTr` at the specification
  dependencies
* `fill_rngFSpec` — the hypothesis on the random fill at the specification dependencies
* `tls_bertie_e2e_chain_spec` — the end-to-end bound at the whole handshake chain and the
  specification dependencies, with the coin term `nd * Δ25519`
-/

@[expose] public section

set_option autoImplicit false
set_option linter.concreteInstances false

open CatCrypt.Hax.ReprBridge (vecToArrayInt)
open Bertie

namespace CatCrypt.Crypto.TLS.Bertie

open CatCrypt.Core CatCrypt.Prob CatCrypt.NonUniform CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.HandleContract
open CatCrypt.Crypto.AKE.RecordView
open CatCrypt.Crypto.TLS.Bertie.HandleProbe CatCrypt.Crypto.TLS.Bertie.HandleStep
open CatCrypt.Crypto.TLS.Bertie.HandleKem CatCrypt.Crypto.TLS.Bertie.HandleLink
open CatCrypt.Crypto.TLS.Bertie.HandleHub CatCrypt.Crypto.TLS.Bertie.HandleBytes
open CatCrypt.Crypto.TLS.Bertie.RecordBound CatCrypt.Crypto.TLS.Bertie.RecordLink
open CatCrypt.Crypto.TLS.Bertie.RecordMulti CatCrypt.Crypto.TLS.Bertie.RecordMultiLink
open CatCrypt.Crypto.TLS.Bertie.E2E
open CatCrypt.Crypto.TLS.Bertie.HandleWhole CatCrypt.Crypto.TLS.Bertie.HandleChain
open CatCrypt.Crypto.TLS.Bertie.HandleMac CatCrypt.Crypto.TLS.Bertie.HandleSig
open CatCrypt.Crypto.TLS.Bertie.HandleChainSig CatCrypt.Crypto.TLS.Bertie.AuthModel
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open CatCrypt.Crypto.TLS.KeySchedule (KSName sodhReps)
open CatCrypt.Crypto.KeySchedule
open Spec
open scoped ENNReal

section General

variable {S Sc W Tr Hs VK SK Sig Sec Rng C : Type}
variable {Pt Ct N Hd Kt V β : Type} [SampleableType Pt] [SampleableType Ct] [SampleableType N]
  [SampleableType Kt] [Fintype Sec] [Nonempty Sec] [DecidableEq Hd]
  [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec]
  [BertieDeps] [Inhabited Rng] [Fintype C] [Nonempty C] {G : DHGroup Sc W} {f : S → Sc}
  {Sg : PSigScheme Tr VK SK Sig} {ks : TlsKS W Tr Hs Sec}
  {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C} {Out : Type}

/-- **The contract of the whole handshake chain at `bStepL`**: `authP` of `chainThreaded` at the
key table `tbl`, with reads at `RA R`. The guard of `chainThreaded` is `CGuard ks e dE R`, the
guard `sGuardOn (LMGuard e dE R) ks e` of `authP`. -/
noncomputable abbrev chainAuth [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e)
    (hR : HashTr ks e) (hT : HashTotal) (hX : ExpandTotal) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (R : TLSnames → Prop)
    (rngF : Array Int → S → Rng) (rngK : S → Rng)
    (hfill : ∀ (v : Vector UInt8 32) x, fill_bytes (rngF (vecToArrayInt v) x)
      (Hax.repeat_ (0 : Int) (32 : Int)) = (rngK x, vecToArrayInt v))
    (n : ℕ) (oS : Except Int HandshakeData_T → Out) (o₁ : Except Int Unit → Out)
    (o₂ : ClOut → Out) (oG : Except Int SigMsgs → Out) (oP : Except Int Unit → Out)
    (tbl : List Bytes_T) :=
  authP (R := R) (fun _ h => h)
    (chainThreaded hH hR hT hX dE hdE R rngF rngK hfill n oS o₁ o₂ oG oP) tbl

/-- **TLS 1.3 over Bertie, end to end, at the whole handshake.** For the contract `chainAuth` of
Bertie's whole handshake chain (`get_server_hello`, `put_server_hello`, the client operations,
`get_server_signature_no_psk`, `put_server_signature` and the Finished functions) at a key table
`tbl`: the bound of `tls_bertie_e2e`, whose reads are at `RA R`.

The statement claims no authentication. Its deviations from BDEFKK and RFC 8446:
* no PSK modes and no 0-RTT; the ciphersuite is SHA-256 with ECDSA-P256 and X25519;
* the signatures are real ones, sampled from `bSign e tbl` under the keys of the table `tbl` in
  both games, and the MACs are real HMACs under the finished keys of the secrets at `CHT` and
  `SHT`, which the read set `RA R` reveals to the adversary, so `CHT` and `SHT` are output names
  of `O` (`hOh`);
* the order of the operations is not constrained by the contract: the local state has one slot
  per stage, a hello operation resets the later slots, and a run that interleaves client and
  server in one local state reaches the Finished functions with an empty slot;
* SHA-256 enters as the hypotheses `HashTr` (every digest is the Transcript-Hash of a transcript of
  the model) and `HashTotal` (SHA-256 answers every input), and HKDF-Expand-Label as
  `ExpandTotal`; `ExpandTotal` holds at the specification dependencies (`expandTotal_spec`), and
  `HashTr` follows from the hash law and a transcript encoding onto the byte strings
  (`hashTr_of_tr_surj`). -/
theorem tls_bertie_e2e_chain [Fintype S] [Nonempty S] [Fintype Hs] [Nonempty Hs]
    (hH : BertieHom G f Sg ks e) (hwE : WExpResp G e) (hR : HashTr ks e) (hT : HashTotal)
    (hX : ExpandTotal) (dE : Bytes_T) (hdE : BertieDeps.hash .SHA256 #[] = .ok dE)
    (rngF : Array Int → S → Rng) (rngK : S → Rng)
    (hfill : ∀ (v : Vector UInt8 32) x, fill_bytes (rngF (vecToArrayInt v) x)
      (Hax.repeat_ (0 : Int) (32 : Int)) = (rngK x, vecToArrayInt v))
    (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    (zero : Sec) (a0 : Hs) (O : KSName → Bool) (hO : O .CAT = true ∧ O .SAT = true)
    (hOh : O .CHT = true ∧ O .SHT = true) {R : TLSnames → Prop}
    (hRO : ∀ n, R n → O (nm n) = true) (hRn : ∀ n, R n → nm n ≠ .CAT ∧ nm n ≠ .SAT)
    {D : AEADDef Pt Ct (N × Hd) Kt} {hd : Hd} {tk : Sec → Kt × N}
    {er : BertieRecEnc Pt Ct N Hd Kt} (hRec : BertieRecordHom D hd tk e er) (nce : N → ℕ → N)
    (L : ℕ) (hn : ∀ iv, Set.InjOn (nce iv) (Set.Iio L))
    (hhd : er.hd hd = recHdr (er.plen + 17)) (hnE : NonceEnc er nce L)
    (hL : L < 2 ^ 64) (q : ℕ) (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V)
    (dist : β → V → Bool) (k : ℕ) (oS : Except Int HandshakeData_T → Out)
    (o₁ : Except Int Unit → Out) (o₂ : ClOut → Out) (oG : Except Int SigMsgs → Out)
    (oP : Except Int Unit → Out) (tbl : List Bytes_T)
    (Adv : OracleAdv (ChIn e k ⊕ Unit) ((Out ⊕ FinOut) ⊕ Bool) β) (l : ChH)
    {n : ℕ} (hq : (bytesRedQ a0 (chainAuth hH hR hT hX dE hdE R rngF rngK hfill k oS o₁ o₂ oG oP
      tbl) Adv l).IsQueryBound n)
    {nd : ℕ} (hnd : (handleFormQ (chainAuth hH hR hT hX dE hdE R rngF rngK hfill k oS o₁ o₂ oG oP
      tbl) Adv l).IsQueryBoundBy drawsQ nd)
    (m₀ : TLSkeyscheduler_T)
    (hm₀ : KRel e m₀ (⟨fun _ => Option.none, Option.none⟩ : KSt W Sec)) :
    absDiff ((recRealBytesQ q er hd L Sch dist a0
          (chainAuth hH hR hT hX dE hdE R rngF rngK hfill k oS o₁ o₂ oG oP tbl) Adv l m₀) true)
        ((hubIdealQ G ks e zero a0 (PMF.uniformFintype Sec) O).accept
          (recRedQ q D tk nce hd L Sch dist (some q) (bytesRedQ a0
            (chainAuth hH hR hT hX dE hdE R rngF rngK hfill k oS o₁ o₂ oG oP tbl) Adv l))) ≤
      nd * tvDist (ofPMF ((PMF.uniformFintype S).map f)) (ofPMF (PMF.uniformFintype Sc)) +
        (tlsT45Bound (bertiePar G ks zero a0 (PMF.uniformFintype Sec) O)
          (sodhReps G ks.ext (PMF.uniformFintype Sec))
          ((nameLQ e a0).simRed
            (recRedQ q D tk nce hd L Sch dist Option.none (bytesRedQ a0
              (chainAuth hH hR hT hX dE hdE R rngF rngK hfill k oS o₁ o₂ oG oP tbl) Adv l))) +
        freshTermQ Sec (n + 2 * q) +
        ∑ i ∈ Finset.range q, recBound D tk nce hd L
          (recSchQ q D tk nce hd L Sch
            (outDist (hubIdealQ G ks e zero a0 (PMF.uniformFintype Sec) O)
              (readRedQ q (bytesRedQ a0
                (chainAuth hH hR hT hX dE hdE R rngF rngK hfill k oS o₁ o₂ oG oP tbl) Adv l))) i)
          (recDistQ q D tk nce hd L Sch dist i)) :=
  tls_bertie_e2e_auth hH hwE dE hdE rngK hkg hen zero a0 O hO hOh hRO hRn hRec nce L hn hhd hnE
    hL q Sch dist (fun _ h => h)
    (chainThreaded hH hR hT hX dE hdE R rngF rngK hfill k oS o₁ o₂ oG oP) tbl Adv l hq hnd m₀ hm₀

end General

section Spec

open CatCrypt.Crypto.TLS.Bertie.SurfaceDeps CatCrypt.Crypto.TLS.Bertie.SurfaceDepsFin

/-- **`HashTotal` at the specification dependencies**: SHA-256 answers every input. -/
theorem hashTotal_spec : HashTotal := fun _ => ⟨_, rfl⟩

/-- **`HashTr` at the specification dependencies on 32-byte secrets and hashes**, for a
transcript encoding onto the byte strings. -/
theorem hashTr_fin {Tr : Type} (encTr : Tr → Array Int) (hello : Tr → Tr)
    (hs : Function.Surjective encTr) : HashTr (ksFin encTr hello) (bertieEncFin encTr) :=
  hashTr_of_tr_surj (bertieHomFin encTr hello).hash hs

open CatCrypt.Crypto.TLS.Bertie.RecordSpecFin CatCrypt.Crypto.ECC
open CatCrypt.Crypto.TLS.Bertie.EndToEndWhole (expandTotal_spec)
/-- The RNG state before a random fill at the specification dependencies: the 32 bytes that `a`
encodes (zero bytes if it encodes none) followed by the signed stream `rngSpec x`. -/
def rngFSpec (a : Array Int) (x : Vector UInt8 32 × Bool) : SignedStream :=
  (prepend32 ((decVec 32 a).getD (Vector.replicate 32 0)) (rngSpec x).1, (rngSpec x).2)

/-- Filling 32 bytes from `rngFSpec (vecToArrayInt v) x` returns `v` and the state
`rngSpec x`. -/
theorem fill_rngFSpec (v : Vector UInt8 32) (x : Vector UInt8 32 × Bool) :
    fill_bytes (rngFSpec (vecToArrayInt v) x) (Hax.repeat_ (0 : Int) (32 : Int)) =
      (rngSpec x, vecToArrayInt v) := by
  rw [rngFSpec, decVec_vecToArrayInt, Option.getD_some]
  exact fill_bytes_prepend32 _ _ _

variable (plen : ℕ) (hplen : plen ≤ 16384) {Tr : Type} (encTr : Tr → Array Int)
  (hello : Tr → Tr)

/-- The contract `chainAuth` of the whole handshake chain at the specification dependencies, with
the hypotheses `HashTr`, `HashTotal`, `ExpandTotal` and the random fill discharged. -/
noncomputable abbrev chainAuthSpec (hs : Function.Surjective encTr) (R : TLSnames → Prop)
    {Out : Type} (k : ℕ) (oS : Except Int HandshakeData_T → Out) (o₁ : Except Int Unit → Out)
    (o₂ : ClOut → Out) (oG : Except Int SigMsgs → Out) (oP : Except Int Unit → Out)
    (tbl : List Bytes_T) :=
  chainAuth (bertieHomFin encTr hello) (hashTr_fin encTr hello hs) hashTotal_spec
    expandTotal_spec (Libcrux_specs.sha256 #[]) rfl R rngFSpec rngSpec fill_rngFSpec k oS o₁ o₂
    oG oP tbl

open Classical in
/-- **TLS 1.3 over Bertie, end to end, at the whole handshake and the specification
dependencies.** The bound of `tls_bertie_e2e_chain` at the instance of `tls_bertie_e2e_spec`:
X25519 on `g25519DHGroup B9` with the signed clamped scalars as coin map, HKDF-SHA256 and
AES-128-GCM of libcrux-specs, 32-byte secrets and transcript hashes, records of `plen` plaintext
bytes, the store `store0` of the three public constants, and the random fill `rngFSpec`. The
hypotheses `HashTr`, `HashTotal` and `ExpandTotal` are discharged by `hashTr_fin`,
`hashTotal_spec` and `expandTotal_spec`. The remaining hypotheses are the surjectivity `hs` of the
transcript encoding, the output names `hO`, `hOh` of `O`, the read set conditions `hRO`, `hRn`,
the nonce range `hL` and the query bounds `hq`, `hnd`. The coin term is `nd * Δ25519`. -/
theorem tls_bertie_e2e_chain_spec {V β Out : Type} (hs : Function.Surjective encTr)
    (O : KSName → Bool) (hO : O .CAT = true ∧ O .SAT = true)
    (hOh : O .CHT = true ∧ O .SHT = true) {R : TLSnames → Prop}
    (hRO : ∀ n, R n → O (nm n) = true) (hRn : ∀ n, R n → nm n ≠ .CAT ∧ nm n ≠ .SAT)
    (L : ℕ) (hL : L < 2 ^ 64) (q : ℕ)
    (Sch : β → OracleAdv (ℕ × RecQ (Vector UInt8 plen) (BN (plen + 17)))
      (RecA (Vector UInt8 plen) (BN (plen + 17))) V)
    (dist : β → V → Bool) (k : ℕ) (oS : Except Int HandshakeData_T → Out)
    (o₁ : Except Int Unit → Out) (o₂ : ClOut → Out) (oG : Except Int SigMsgs → Out)
    (oP : Except Int Unit → Out) (tbl : List Bytes_T)
    (Adv : OracleAdv (ChIn (bertieEncFin encTr) k ⊕ Unit) ((Out ⊕ FinOut) ⊕ Bool) β) (l : ChH)
    {n : ℕ} (hq : (bytesRedQ a032
      (chainAuthSpec encTr hello hs R k oS o₁ o₂ oG oP tbl) Adv l).IsQueryBound n)
    {nd : ℕ} (hnd : (handleFormQ
      (chainAuthSpec encTr hello hs R k oS o₁ o₂ oG oP tbl) Adv l).IsQueryBoundBy drawsQ nd) :
    absDiff ((recRealBytesQ q (recEncFin plen hplen) () L Sch dist a032
          (chainAuthSpec encTr hello hs R k oS o₁ o₂ oG oP tbl) Adv l store0) true)
        ((hubIdealQ (g25519DHGroup B9) (ksFin encTr hello) (bertieEncFin encTr) zero32 a032
          (PMF.uniformFintype B32) O).accept
          (recRedQ q (aesGcmRecFin plen) tkFin nceFin () L Sch dist (some q)
            (bytesRedQ a032 (chainAuthSpec encTr hello hs R k oS o₁ o₂ oG oP tbl) Adv l))) ≤
      tlsT45Bound (bertiePar (g25519DHGroup B9) (ksFin encTr hello) zero32 a032
            (PMF.uniformFintype B32) O)
          (sodhReps (g25519DHGroup B9) (ksFin encTr hello).ext (PMF.uniformFintype B32))
          ((nameLQ (bertieEncFin encTr) a032).simRed
            (recRedQ q (aesGcmRecFin plen) tkFin nceFin () L Sch dist Option.none
              (bytesRedQ a032 (chainAuthSpec encTr hello hs R k oS o₁ o₂ oG oP tbl) Adv l))) +
        freshTermQ B32 (n + 2 * q) +
        ∑ i ∈ Finset.range q, recBound (aesGcmRecFin plen) tkFin nceFin () L
          (recSchQ q (aesGcmRecFin plen) tkFin nceFin () L Sch
            (outDist (hubIdealQ (g25519DHGroup B9) (ksFin encTr hello) (bertieEncFin encTr)
              zero32 a032 (PMF.uniformFintype B32) O)
              (readRedQ q (bytesRedQ a032
                (chainAuthSpec encTr hello hs R k oS o₁ o₂ oG oP tbl) Adv l))) i)
          (recDistQ q (aesGcmRecFin plen) tkFin nceFin () L Sch dist i) +
        nd * Δ25519 := by
  refine (tls_bertie_e2e_chain (bertieHomFin encTr hello) wEnc_exp (hashTr_fin encTr hello hs)
    hashTotal_spec expandTotal_spec _ rfl rngFSpec rngSpec fill_rngFSpec drawKem_rngSpec
    drawKem_rngSpec zero32 a032 O hO hOh hRO hRn
    (bertieRecordHomFin plen hplen encTr padlen_trailing) nceFin L
    (fun iv => nceFin_injOn iv L hL.le) rfl (nonceEncFin plen hplen L) hL q Sch dist k oS o₁ o₂
    oG oP tbl Adv l hq hnd store0 (kRel_store0 encTr)).trans ?_
  rw [add_comm, tvDist_map_uniform]
  gcongr
  exact tvDist_signedClamp_le

end Spec

end CatCrypt.Crypto.TLS.Bertie
