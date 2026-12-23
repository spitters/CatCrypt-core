/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.HandleContractLift
public import CatCryptCore.Crypto.TLS.Bertie.HandleMac
public import CatCryptCore.Crypto.TLS.Bertie.EndToEnd

/-!
# TLS 1.3 over Bertie, end to end, at the whole hello functions

The end-to-end bound `tls_bertie_e2e` takes key operations under the contract `ThreadedViaP` at
the provider `bStepL` and the guard without reads. Its game at the extracted code runs the handle
form of the adversary, so it uses the programs of the contract and their guard only. A contract
with an invariant (`ThreadedViaI`) therefore gives a contract without invariant for the runs of
its programs (`ThreadedViaI.handleP`), and the bound holds at it. The tie of the programs to the
extracted operations is the field `sim` of the contract, from the states of the invariant
(`ThreadedViaI.game_link_self`).

At the whole hello functions of Bertie (`get_server_hello`, `put_server_hello`, `client_init` and
the decapsulation line, `wholeThreadedRd`) this is `tls_bertie_e2e_hello`.

The combinators `ThreadedViaI.handleP`, `ThreadedViaI.game_link_self` and the lift and focus
combinators for a sum of contracts are in `HandleContractLift`.

## Main results

* `tls_bertie_e2e_threadedI` — the end-to-end bound at a contract with an invariant
* `tls_bertie_e2e_hello` — the end-to-end bound at the whole hello functions
* `vrfCode_spec`, `expandTotal_spec` — the hypotheses `VrfCode` and `ExpandTotal` at the
  specification dependencies
-/

@[expose] public section

set_option autoImplicit false

/-! ## The end-to-end bound at a contract with an invariant -/

open CatCrypt.Hax.ReprBridge (vecToArrayInt)
open Bertie

namespace CatCrypt.Crypto.TLS.Bertie.EndToEndWhole

open CatCrypt.Core CatCrypt.Prob CatCrypt.NonUniform CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.HandleContract
open CatCrypt.Crypto.AKE.RecordView
open CatCrypt.Crypto.TLS.Bertie
open CatCrypt.Crypto.TLS.Bertie.HandleProbe CatCrypt.Crypto.TLS.Bertie.HandleStep
open CatCrypt.Crypto.TLS.Bertie.HandleKem CatCrypt.Crypto.TLS.Bertie.HandleLink
open CatCrypt.Crypto.TLS.Bertie.HandleHub CatCrypt.Crypto.TLS.Bertie.HandleBytes
open CatCrypt.Crypto.TLS.Bertie.RecordBound CatCrypt.Crypto.TLS.Bertie.RecordLink
open CatCrypt.Crypto.TLS.Bertie.RecordMulti CatCrypt.Crypto.TLS.Bertie.RecordMultiLink
open CatCrypt.Crypto.TLS.Bertie.E2E
open CatCrypt.Crypto.TLS.Bertie.HandleWhole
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
  {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C} {In Out L₁ L₂ : Type}

set_option linter.concreteInstances false in
/-- **TLS 1.3 over Bertie, end to end, at a contract with an invariant.** The bound of
`tls_bertie_e2e` for key operations under `ThreadedViaI` at the provider of the extraction and the
guard without reads, at the contract `T.handleP` of the runs of their programs. The games of the
bound run the handle form of `Adv`; the operations `op` are the runs of the programs at the
states of the invariant (`ThreadedViaI.game_link_self`). -/
theorem tls_bertie_e2e_threadedI [Fintype S] [Nonempty S] [Fintype Hs] [Nonempty Hs]
    (hH : BertieHom G f Sg ks e) (hwE : WExpResp G e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (rngK : S → Rng)
    (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    (zero : Sec) (a0 : Hs)
    (O : KSName → Bool) (hO : O .CAT = true ∧ O .SAT = true)
    {D : AEADDef Pt Ct (N × Hd) Kt} {hd : Hd} {tk : Sec → Kt × N}
    {er : BertieRecEnc Pt Ct N Hd Kt} (hR : BertieRecordHom D hd tk e er) (nce : N → ℕ → N)
    (L : ℕ) (hn : ∀ iv, Set.InjOn (nce iv) (Set.Iio L))
    (hhd : er.hd hd = recHdr (er.plen + 17)) (hnE : NonceEnc er nce L)
    (hL : L < 2 ^ 64) (q : ℕ) (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V)
    (dist : β → V → Bool) {Inv : BSt → L₂ → Prop}
    {rd : BSt → L₂ → L₁} {op : In → L₁ → BSt → PMF ((Out × L₁) × BSt)}
    (T : ThreadedViaI (bStepL rngK) (LPGuard e dE fun _ => False) Inv rd op)
    (Adv : OracleAdv (In ⊕ Unit) (Out ⊕ Bool) β) (l : L₂)
    {n : ℕ} (hq : (bytesRedQ a0 T.handleP Adv l).IsQueryBound n)
    {nd : ℕ} (hnd : (handleFormQ T.handleP Adv l).IsQueryBoundBy drawsQ nd)
    (m₀ : TLSkeyscheduler_T)
    (hm₀ : KRel e m₀ (⟨fun _ => Option.none, Option.none⟩ : KSt W Sec)) :
    absDiff ((recRealBytesQ q er hd L Sch dist a0 T.handleP Adv l m₀) true)
        ((hubIdealQ G ks e zero a0 (PMF.uniformFintype Sec) O).accept
          (recRedQ q D tk nce hd L Sch dist (some q) (bytesRedQ a0 T.handleP Adv l))) ≤
      nd * tvDist (ofPMF ((PMF.uniformFintype S).map f)) (ofPMF (PMF.uniformFintype Sc)) +
        (tlsT45Bound (bertiePar G ks zero a0 (PMF.uniformFintype Sec) O)
          (sodhReps G ks.ext (PMF.uniformFintype Sec))
          ((nameLQ e a0).simRed
            (recRedQ q D tk nce hd L Sch dist Option.none (bytesRedQ a0 T.handleP Adv l))) +
        freshTermQ Sec (n + 2 * q) +
        ∑ i ∈ Finset.range q, recBound D tk nce hd L
          (recSchQ q D tk nce hd L Sch
            (outDist (hubIdealQ G ks e zero a0 (PMF.uniformFintype Sec) O)
              (readRedQ q (bytesRedQ a0 T.handleP Adv l))) i)
          (recDistQ q D tk nce hd L Sch dist i)) :=
  tls_bertie_e2e hH hwE dE hdE rngK hkg hen zero a0 O hO (fun _ h => h.elim) (fun _ h => h.elim) hR nce L hn hhd hnE hL q Sch dist
    T.handleP Adv l hq hnd m₀ hm₀

set_option linter.concreteInstances false in
/-- **TLS 1.3 over Bertie, end to end, at the whole hello functions.** The bound of
`tls_bertie_e2e` for an adversary of `get_server_hello`, `put_server_hello` at a ServerHello of
`ShareEnc`, `client_init` and the decapsulation line, under the contract `wholeThreadedRd` with
the state after ServerHello as local state, the guard without reads, and opens of connections.

Deviations from the setting of BDEFKK and of RFC 8446:

1. Two phases: no key query or open after the first record query.
2. The handshake is the hello functions with the key operations of `client_init`: the signature
   (`get_server_signature_no_psk`, `put_server_signature`), the certificate checks and the four
   Finished functions are outside. Their contracts (`sigThreadedM`, `finThreaded`) are at
   providers with signing and MAC queries, which the game of the bound does not answer.
3. Records: fixed plaintext length `plen ≤ 16384`, constant header, content type application
   data, padding 0, sequence numbers below `L < 2^64`, no KeyUpdate.
4. The ideal game is a game, not a UC functionality: the statement is an indistinguishability
   bound against the ideal key schedule with ideal record views.
5. A connection with a dishonest key is real at the keys read, on both sides.
6. The key schedule has the labels `bertieLab`, SHA-256 and X25519 only, no PSK and one
   resumption level; the adversary has no `SET` query, and `GET` only as the reads of the
   opened connections at `CAT` and `SAT`.
7. The hello functions run at SHA-256, X25519 and without PSK, at a ServerHello whose share is
   the encoding of a group element (`ShareEnc`), under the hypotheses `HashRange`, `HashTotal`
   and `ExpandTotal` on SHA-256 and HKDF-Expand-Label. -/
theorem tls_bertie_e2e_hello [Fintype S] [Nonempty S] [Fintype Hs] [Nonempty Hs]
    (hH : BertieHom G f Sg ks e) (hwE : WExpResp G e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (hHR : HashRange e) (hT : HashTotal)
    (hX : ExpandTotal) (rngF : Array Int → S → Rng) (rngK : S → Rng)
    (hfill : ∀ (v : Vector UInt8 32) x, fill_bytes (rngF (vecToArrayInt v) x)
      (Hax.repeat_ (0 : Int) (32 : Int)) = (rngK x, vecToArrayInt v))
    (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    (zero : Sec) (a0 : Hs)
    (O : KSName → Bool) (hO : O .CAT = true ∧ O .SAT = true)
    {D : AEADDef Pt Ct (N × Hd) Kt} {hd : Hd} {tk : Sec → Kt × N}
    {er : BertieRecEnc Pt Ct N Hd Kt} (hR : BertieRecordHom D hd tk e er) (nce : N → ℕ → N)
    (L : ℕ) (hn : ∀ iv, Set.InjOn (nce iv) (Set.Iio L))
    (hhd : er.hd hd = recHdr (er.plen + 17)) (hnE : NonceEnc er nce L)
    (hL : L < 2 ^ 64) (q : ℕ) (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V)
    (dist : β → V → Bool)
    (Adv : OracleAdv (((SrvIn W ⊕ {sh : HandshakeData_T // ShareEnc e sh}) ⊕ ClIn W) ⊕ Unit)
      (WholeOutRd ⊕ Bool) β) (l : WStH)
    {n : ℕ}
    (hq : (bytesRedQ a0 (wholeThreadedRd hH dE hdE hHR hT hX (fun _ => False) rngF rngK
      hfill).handleP Adv l).IsQueryBound n)
    {nd : ℕ}
    (hnd : (handleFormQ (wholeThreadedRd hH dE hdE hHR hT hX (fun _ => False) rngF rngK
      hfill).handleP Adv l).IsQueryBoundBy drawsQ nd)
    (m₀ : TLSkeyscheduler_T)
    (hm₀ : KRel e m₀ (⟨fun _ => Option.none, Option.none⟩ : KSt W Sec)) :
    absDiff ((recRealBytesQ q er hd L Sch dist a0
          (wholeThreadedRd hH dE hdE hHR hT hX (fun _ => False) rngF rngK hfill).handleP
          Adv l m₀) true)
        ((hubIdealQ G ks e zero a0 (PMF.uniformFintype Sec) O).accept
          (recRedQ q D tk nce hd L Sch dist (some q) (bytesRedQ a0
            (wholeThreadedRd hH dE hdE hHR hT hX (fun _ => False) rngF rngK hfill).handleP
            Adv l))) ≤
      nd * tvDist (ofPMF ((PMF.uniformFintype S).map f)) (ofPMF (PMF.uniformFintype Sc)) +
        (tlsT45Bound (bertiePar G ks zero a0 (PMF.uniformFintype Sec) O)
          (sodhReps G ks.ext (PMF.uniformFintype Sec))
          ((nameLQ e a0).simRed
            (recRedQ q D tk nce hd L Sch dist Option.none (bytesRedQ a0
              (wholeThreadedRd hH dE hdE hHR hT hX (fun _ => False) rngF rngK hfill).handleP
              Adv l))) +
        freshTermQ Sec (n + 2 * q) +
        ∑ i ∈ Finset.range q, recBound D tk nce hd L
          (recSchQ q D tk nce hd L Sch
            (outDist (hubIdealQ G ks e zero a0 (PMF.uniformFintype Sec) O)
              (readRedQ q (bytesRedQ a0
                (wholeThreadedRd hH dE hdE hHR hT hX (fun _ => False) rngF rngK hfill).handleP
                Adv l))) i)
          (recDistQ q D tk nce hd L Sch dist i)) :=
  tls_bertie_e2e_threadedI hH hwE dE hdE rngK hkg hen zero a0 O hO hR nce L hn hhd hnE hL q Sch
    dist _ Adv l hq hnd m₀ hm₀

end General

/-! ## The hypotheses on HMAC and HKDF at the specification dependencies -/

section Spec

open CatCrypt.Crypto.TLS.Bertie.SurfaceDeps

/-- **`VrfCode` at the specification dependencies**: HMAC verification at SHA-256 fails with the
code `0` only. -/
theorem vrfCode_spec {S W Tr Hs VK SK Sig Sec Rng C : Type}
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) : HandleMac.VrfCode e 0 := by
  intro k h v r hv
  change specHmacVerify .SHA256 (e.sec k) (e.hs h) v = .error r at hv
  grind [specHmacVerify]

/-- **`ExpandTotal` at the specification dependencies**: HKDF-Expand-Label at SHA-256 answers the
finished, key and IV labels at every key. -/
theorem expandTotal_spec : ExpandTotal := by
  intro ae c s
  have hE : ∀ k i n, hkdf_expand .SHA256 k i n = .ok (Libcrux_specs.hkdf_expand k i n) :=
    fun _ _ _ => rfl
  cases ae <;> simp [hE, hkMsV, fkV, kivV, hkdf_expand_label, encode_length_u8, Hax.ge,
    Hax.array_len, LABEL_TLS13, LABEL_FINISHED, LABEL_KEY, LABEL_IV, bytes, Bytes_from_slice,
    Bytes_concat, Bytes_as_raw, Bytes_new, HashAlgorithm_hmac_tag_len, HashAlgorithm_hash_len,
    AeadAlgorithm_key_len, AeadAlgorithm_iv_len, Hax.deref, «Bytes.0», concat_inner, Hax.into,
    hash_len, Bytes_extend_from_slice, specHashLen, Hax.extend_from_slice, «Bytes.mk»]

end Spec

end CatCrypt.Crypto.TLS.Bertie.EndToEndWhole
