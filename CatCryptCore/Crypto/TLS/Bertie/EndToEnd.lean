/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.RecordMultiLinkNu
public import CatCryptCore.Crypto.TLS.Bertie.RecordSpecFin
public import CatCryptCore.Crypto.TLS.Bertie.HandleBytesSpec

/-!
# TLS 1.3 over Bertie, end to end

For key operations `op` of the extracted Bertie code under the handle contract `ThreadedViaP`,
every adversary `Adv` of the operations and of opens of connections, and every record schedule
`Sch`: the extracted key operations followed by Bertie's record layer at the keys that
`derive_app_keys` derives, with `q` connections, output `true` with a probability within a
stated bound of the acceptance of the ideal key schedule followed by ideal record views.

The bound is the sum of

* the bound `tlsT45Bound` of Theorem 4.5 of Brzuska, Delignat-Lavaud, Egger, Fournet, Kohbrok,
  Kohlweiss, *Key-schedule security for the TLS 1.3 standard* (ePrint 2021/467), at the
  explicit reduction `(nameLQ e a0).simRed (recRedQ … (bytesRedQ a0 T Adv l))`;
* the collision term `freshTermQ Sec (n + 2 q)`, with `n` a query bound of `bytesRedQ`;
* per connection, the PRG advantage and the two AEAD advantages of `recBound` (core
  `AKE/RecordView`) at the explicit reductions `recSchQ`, `recDistQ`;
* `nd` times the statistical distance of the image of the uniform coins under the coin map from
  the uniform scalars, with `nd` a bound on the scalars drawn by the handle form of `Adv`.

At X25519, HKDF-SHA256 and AES-128-GCM of libcrux-specs the last term is at most `nd · 2^-126`
and the collision term is `4 (n + 2q + 1)² / 2^256`.

Deviations from the setting of BDEFKK and of RFC 8446:

1. Two phases: no key query or open after the first record query.
2. The handshake is the key operations under the contract, not Bertie's handshake functions:
   handshake traffic keys, Finished MACs, signatures and certificate checks are outside. The
   hypothesis `T` asks for `ThreadedViaP` at the empty read set; `kemThreaded` of `HandleLink`
   is an instance (`EndToEndWitness`). The whole-function instances of `HandleWhole` are
   `ThreadedViaI` at an invariant and read `CHT` and `SHT`, so they are not instances of `T`.
3. Records: fixed plaintext length `plen ≤ 16384`, constant header, content type application
   data, padding 0, sequence numbers below `L < 2^64`, no KeyUpdate.
4. The ideal game is a game, not a UC functionality: the statement is an indistinguishability
   bound against the ideal key schedule with ideal record views.
5. A connection with a dishonest key is real at the keys read, on both sides.
6. The key schedule has the labels `bertieLab`, SHA-256 and X25519 only, no PSK and one
   resumption level; the adversary has no `SET` query, and `GET` only as the reads of the
   opened connections at `CAT` and `SAT`.

## Main results

* `tls_bertie_e2e`: the end-to-end bound at an arbitrary coin map.
* `tls_bertie_e2e_unif`: the bound without the coin term, for coins that map to uniform
  scalars.
* `tls_bertie_e2e_spec`, `tls_bertie_e2e_spec_num`: the instance at the specification
  dependencies, with the coin term `nd · Δ25519` and its numeric form `nd · 2^-126`.
* `card_B32`: there are `2^256` arrays of 32 bytes.
-/

@[expose] public section

set_option autoImplicit false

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
open CatCrypt.Crypto.TLS.Bertie.SurfaceDeps CatCrypt.Crypto.TLS.Bertie.SurfaceDepsFin
open CatCrypt.Crypto.TLS.Bertie.RecordSpecFin
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open CatCrypt.Crypto.TLS.KeySchedule (KSName sodhReps)
open CatCrypt.Crypto.KeySchedule
open CatCrypt.Crypto.ECC
open CatCrypt.Hax.ReprBridge (vecToArrayInt arrayIntToVec arrayIntToVec_vecToArrayInt)
open Spec
open scoped ENNReal

section General

variable {S Sc W Tr Hs VK SK Sig Sec Rng C : Type}
variable {Pt Ct N Hd Kt V β : Type} [SampleableType Pt] [SampleableType Ct] [SampleableType N]
  [SampleableType Kt] [Fintype Sec] [Nonempty Sec] [DecidableEq Hd]
  [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec]
  [BertieDeps] [Inhabited Rng] [Fintype C] [Nonempty C] {G : DHGroup Sc W} {f : S → Sc}
  {Sg : PSigScheme Tr VK SK Sig} {ks : TlsKS W Tr Hs Sec}
  {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C} {In Out L₁ L₂ : Type} {R : TLSnames → Prop}

set_option linter.concreteInstances false in
/-- **TLS 1.3 over Bertie, end to end.** For key operations `op` of the extracted code under the
contract `ThreadedViaP` at the provider of the extraction with reads at the names of the read set
`R`, every adversary `Adv` of the
operations and of opens whose reduction `bytesRedQ` asks at most `n` queries and whose handle
form draws at most `nd` scalars, and every record schedule `Sch` with output bit `dist`: the
probability that the extracted key operations followed by Bertie's record layer at the derived
keys of `q` connections output `true` differs from the acceptance of the ideal key-schedule game
followed by the ideal record views by at most `nd` times the distance of the image of the
uniform coins from the uniform scalars, the bound of Theorem 4.5 of BDEFKK at the reduction
`nameLQ`, the freshness term, and the PRG and AEAD advantages of `recBound` at each
connection. A read at a name of `R` reveals that key to the adversary, so every name of `R` is an
output name of `O` (`hRO`) and none is `CAT` or `SAT` (`hRn`). -/
theorem tls_bertie_e2e [Fintype S] [Nonempty S] [Fintype Hs] [Nonempty Hs]
    (hH : BertieHom G f Sg ks e) (hwE : WExpResp G e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (rngK : S → Rng)
    (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    (zero : Sec) (a0 : Hs)
    (O : KSName → Bool) (hO : O .CAT = true ∧ O .SAT = true)
    (hRO : ∀ n, R n → O (nm n) = true) (hRn : ∀ n, R n → nm n ≠ .CAT ∧ nm n ≠ .SAT)
    {D : AEADDef Pt Ct (N × Hd) Kt} {hd : Hd} {tk : Sec → Kt × N}
    {er : BertieRecEnc Pt Ct N Hd Kt} (hR : BertieRecordHom D hd tk e er) (nce : N → ℕ → N)
    (L : ℕ) (hn : ∀ iv, Set.InjOn (nce iv) (Set.Iio L))
    (hhd : er.hd hd = recHdr (er.plen + 17)) (hnE : NonceEnc er nce L)
    (hL : L < 2 ^ 64) (q : ℕ) (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V)
    (dist : β → V → Bool)
    {rd : BSt → L₂ → L₁} {op : In → L₁ → BSt → PMF ((Out × L₁) × BSt)}
    (T : ThreadedViaP (bStepL rngK) (LPGuard e dE R) rd op)
    (Adv : OracleAdv (In ⊕ Unit) (Out ⊕ Bool) β) (l : L₂)
    {n : ℕ} (hq : (bytesRedQ a0 T Adv l).IsQueryBound n)
    {nd : ℕ} (hnd : (handleFormQ T Adv l).IsQueryBoundBy drawsQ nd) (m₀ : TLSkeyscheduler_T)
    (hm₀ : KRel e m₀ (⟨fun _ => Option.none, Option.none⟩ : KSt W Sec)) :
    absDiff ((recRealBytesQ q er hd L Sch dist a0 T Adv l m₀) true)
        ((hubIdealQ G ks e zero a0 (PMF.uniformFintype Sec) O).accept
          (recRedQ q D tk nce hd L Sch dist (some q) (bytesRedQ a0 T Adv l))) ≤
      nd * tvDist (ofPMF ((PMF.uniformFintype S).map f)) (ofPMF (PMF.uniformFintype Sc)) +
        (tlsT45Bound (bertiePar G ks zero a0 (PMF.uniformFintype Sec) O)
          (sodhReps G ks.ext (PMF.uniformFintype Sec))
          ((nameLQ e a0).simRed
            (recRedQ q D tk nce hd L Sch dist Option.none (bytesRedQ a0 T Adv l))) +
        freshTermQ Sec (n + 2 * q) +
        ∑ i ∈ Finset.range q, recBound D tk nce hd L
          (recSchQ q D tk nce hd L Sch
            (outDist (hubIdealQ G ks e zero a0 (PMF.uniformFintype Sec) O)
              (readRedQ q (bytesRedQ a0 T Adv l))) i)
          (recDistQ q D tk nce hd L Sch dist i)) :=
  bertie_e2e_nu hH hwE dE hdE rngK hkg hen zero a0 O hO hRO hRn hR nce L hn hhd hnE hL q Sch
    dist T Adv l hq hnd m₀ hm₀

set_option linter.concreteInstances false in
/-- **TLS 1.3 over Bertie, end to end, at coins that map to uniform scalars.** The bound of
`tls_bertie_e2e` without the term of the coin map, when the image of the uniform coins under the
coin map `f` is the uniform distribution on scalars. -/
theorem tls_bertie_e2e_unif [Fintype S] [Nonempty S] [Fintype Hs] [Nonempty Hs]
    (hH : BertieHom G f Sg ks e) (hwE : WExpResp G e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (rngK : S → Rng)
    (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    (hν : (PMF.uniformFintype S).map f = PMF.uniformFintype Sc) (zero : Sec) (a0 : Hs)
    (O : KSName → Bool) (hO : O .CAT = true ∧ O .SAT = true)
    (hRO : ∀ n, R n → O (nm n) = true) (hRn : ∀ n, R n → nm n ≠ .CAT ∧ nm n ≠ .SAT)
    {D : AEADDef Pt Ct (N × Hd) Kt} {hd : Hd} {tk : Sec → Kt × N}
    {er : BertieRecEnc Pt Ct N Hd Kt} (hR : BertieRecordHom D hd tk e er) (nce : N → ℕ → N)
    (L : ℕ) (hn : ∀ iv, Set.InjOn (nce iv) (Set.Iio L))
    (hhd : er.hd hd = recHdr (er.plen + 17)) (hnE : NonceEnc er nce L)
    (hL : L < 2 ^ 64) (q : ℕ) (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V)
    (dist : β → V → Bool)
    {rd : BSt → L₂ → L₁} {op : In → L₁ → BSt → PMF ((Out × L₁) × BSt)}
    (T : ThreadedViaP (bStepL rngK) (LPGuard e dE R) rd op)
    (Adv : OracleAdv (In ⊕ Unit) (Out ⊕ Bool) β) (l : L₂)
    {n : ℕ} (hq : (bytesRedQ a0 T Adv l).IsQueryBound n) (m₀ : TLSkeyscheduler_T)
    (hm₀ : KRel e m₀ (⟨fun _ => Option.none, Option.none⟩ : KSt W Sec)) :
    absDiff ((recRealBytesQ q er hd L Sch dist a0 T Adv l m₀) true)
        ((hubIdealQ G ks e zero a0 (PMF.uniformFintype Sec) O).accept
          (recRedQ q D tk nce hd L Sch dist (some q) (bytesRedQ a0 T Adv l))) ≤
      tlsT45Bound (bertiePar G ks zero a0 (PMF.uniformFintype Sec) O)
          (sodhReps G ks.ext (PMF.uniformFintype Sec))
          ((nameLQ e a0).simRed
            (recRedQ q D tk nce hd L Sch dist Option.none (bytesRedQ a0 T Adv l))) +
        freshTermQ Sec (n + 2 * q) +
        ∑ i ∈ Finset.range q, recBound D tk nce hd L
          (recSchQ q D tk nce hd L Sch
            (outDist (hubIdealQ G ks e zero a0 (PMF.uniformFintype Sec) O)
              (readRedQ q (bytesRedQ a0 T Adv l))) i)
          (recDistQ q D tk nce hd L Sch dist i) :=
  bertie_e2e hH hwE dE hdE rngK hkg hen hν zero a0 O hO hRO hRn hR nce L hn hhd hnE hL q Sch
    dist T Adv l hq m₀ hm₀

end General

section Spec

/-- There are `2^256` arrays of 32 bytes. -/
theorem card_B32 : Fintype.card B32 = 2 ^ 256 := by
  have hb : Function.Bijective B32.toVec :=
    ⟨B32.toVec_injective, fun v =>
      ⟨⟨vecToArrayInt v, by grind [IsBytes32, vecToArrayInt]⟩, arrayIntToVec_vecToArrayInt v⟩⟩
  rw [Fintype.card_of_bijective hb]
  exact card_bytes

variable (plen : ℕ) (hplen : plen ≤ 16384) {Tr : Type} (encTr : Tr → Array Int)
  (hello : Tr → Tr)

open Classical in
/-- **TLS 1.3 over Bertie, end to end, at the specification dependencies.** X25519 on
`g25519DHGroup B9` with the signed clamped scalars as coin map, HKDF-SHA256 and AES-128-GCM of
libcrux-specs, 32-byte secrets and transcript hashes, 16-byte write keys, 12-byte IVs, records of
`plen` plaintext bytes, and the store of the three public constants. The bound is that of
`tls_bertie_e2e` with `nd * Δ25519` for the scalars drawn. -/
theorem tls_bertie_e2e_spec {In Out L₁ L₂ V β : Type} (O : KSName → Bool)
    (hO : O .CAT = true ∧ O .SAT = true) (L : ℕ) (hL : L < 2 ^ 64) (q : ℕ)
    (Sch : β → OracleAdv (ℕ × RecQ (Vector UInt8 plen) (BN (plen + 17)))
      (RecA (Vector UInt8 plen) (BN (plen + 17))) V)
    (dist : β → V → Bool)
    {rd : BSt → L₂ → L₁} {op : In → L₁ → BSt → PMF ((Out × L₁) × BSt)}
    (T : ThreadedViaP (bStepL rngSpec)
      (LPGuard (bertieEncFin encTr) (Libcrux_specs.sha256 #[]) fun _ => False) rd op)
    (Adv : OracleAdv (In ⊕ Unit) (Out ⊕ Bool) β) (l : L₂)
    {n : ℕ} (hq : (bytesRedQ a032 T Adv l).IsQueryBound n)
    {nd : ℕ} (hnd : (handleFormQ T Adv l).IsQueryBoundBy drawsQ nd) :
    absDiff ((recRealBytesQ q (recEncFin plen hplen) () L Sch dist a032 T Adv l store0) true)
        ((hubIdealQ (g25519DHGroup B9) (ksFin encTr hello) (bertieEncFin encTr) zero32 a032
          (PMF.uniformFintype B32) O).accept
          (recRedQ q (aesGcmRecFin plen) tkFin nceFin () L Sch dist (some q)
            (bytesRedQ a032 T Adv l))) ≤
      tlsT45Bound (bertiePar (g25519DHGroup B9) (ksFin encTr hello) zero32 a032
            (PMF.uniformFintype B32) O)
          (sodhReps (g25519DHGroup B9) (ksFin encTr hello).ext (PMF.uniformFintype B32))
          ((nameLQ (bertieEncFin encTr) a032).simRed
            (recRedQ q (aesGcmRecFin plen) tkFin nceFin () L Sch dist Option.none
              (bytesRedQ a032 T Adv l))) +
        freshTermQ B32 (n + 2 * q) +
        ∑ i ∈ Finset.range q, recBound (aesGcmRecFin plen) tkFin nceFin () L
          (recSchQ q (aesGcmRecFin plen) tkFin nceFin () L Sch
            (outDist (hubIdealQ (g25519DHGroup B9) (ksFin encTr hello) (bertieEncFin encTr)
              zero32 a032 (PMF.uniformFintype B32) O) (readRedQ q (bytesRedQ a032 T Adv l))) i)
          (recDistQ q (aesGcmRecFin plen) tkFin nceFin () L Sch dist i) +
        nd * Δ25519 := by
  refine (tls_bertie_e2e (bertieHomFin encTr hello) wEnc_exp _ rfl rngSpec drawKem_rngSpec
    drawKem_rngSpec zero32 a032 O hO (fun _ h => h.elim) (fun _ h => h.elim)
    (bertieRecordHomFin plen hplen encTr padlen_trailing)
    nceFin L (fun iv => nceFin_injOn iv L hL.le) rfl (nonceEncFin plen hplen L) hL q Sch dist
    T Adv l hq hnd store0 (kRel_store0 encTr)).trans ?_
  rw [add_comm, tvDist_map_uniform]
  gcongr
  exact tvDist_signedClamp_le

open Classical in
/-- **TLS 1.3 over Bertie, end to end, numeric form.** The bound of `tls_bertie_e2e_spec` with
the freshness term `4 (n + 2q + 1)² / 2^256` and `nd * 2^-126` for the scalars drawn. -/
theorem tls_bertie_e2e_spec_num {In Out L₁ L₂ V β : Type} (O : KSName → Bool)
    (hO : O .CAT = true ∧ O .SAT = true) (L : ℕ) (hL : L < 2 ^ 64) (q : ℕ)
    (Sch : β → OracleAdv (ℕ × RecQ (Vector UInt8 plen) (BN (plen + 17)))
      (RecA (Vector UInt8 plen) (BN (plen + 17))) V)
    (dist : β → V → Bool)
    {rd : BSt → L₂ → L₁} {op : In → L₁ → BSt → PMF ((Out × L₁) × BSt)}
    (T : ThreadedViaP (bStepL rngSpec)
      (LPGuard (bertieEncFin encTr) (Libcrux_specs.sha256 #[]) fun _ => False) rd op)
    (Adv : OracleAdv (In ⊕ Unit) (Out ⊕ Bool) β) (l : L₂)
    {n : ℕ} (hq : (bytesRedQ a032 T Adv l).IsQueryBound n)
    {nd : ℕ} (hnd : (handleFormQ T Adv l).IsQueryBoundBy drawsQ nd) :
    absDiff ((recRealBytesQ q (recEncFin plen hplen) () L Sch dist a032 T Adv l store0) true)
        ((hubIdealQ (g25519DHGroup B9) (ksFin encTr hello) (bertieEncFin encTr) zero32 a032
          (PMF.uniformFintype B32) O).accept
          (recRedQ q (aesGcmRecFin plen) tkFin nceFin () L Sch dist (some q)
            (bytesRedQ a032 T Adv l))) ≤
      tlsT45Bound (bertiePar (g25519DHGroup B9) (ksFin encTr hello) zero32 a032
            (PMF.uniformFintype B32) O)
          (sodhReps (g25519DHGroup B9) (ksFin encTr hello).ext (PMF.uniformFintype B32))
          ((nameLQ (bertieEncFin encTr) a032).simRed
            (recRedQ q (aesGcmRecFin plen) tkFin nceFin () L Sch dist Option.none
              (bytesRedQ a032 T Adv l))) +
        4 * (((n + 2 * q : ℕ) : ℝ≥0∞) + 1) ^ 2 / 2 ^ 256 +
        ∑ i ∈ Finset.range q, recBound (aesGcmRecFin plen) tkFin nceFin () L
          (recSchQ q (aesGcmRecFin plen) tkFin nceFin () L Sch
            (outDist (hubIdealQ (g25519DHGroup B9) (ksFin encTr hello) (bertieEncFin encTr)
              zero32 a032 (PMF.uniformFintype B32) O) (readRedQ q (bytesRedQ a032 T Adv l))) i)
          (recDistQ q (aesGcmRecFin plen) tkFin nceFin () L Sch dist i) +
        nd * (2 ^ 126 : ℝ≥0∞)⁻¹ := by
  refine (tls_bertie_e2e_spec plen hplen encTr hello O hO L hL q Sch dist T Adv l hq hnd).trans ?_
  rw [freshTermQ, card_B32]
  gcongr
  · exact le_of_eq (by norm_num)
  · exact Δ25519_le

end Spec

end CatCrypt.Crypto.TLS.Bertie
