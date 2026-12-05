/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.HomSteps

/-!
# The server flight and the client's second step of the Bertie handshake at encodings

The steps of the extracted Bertie handshake without PSK that produce and consume the server
flight (EncryptedExtensions, Certificate, CertificateVerify, Finished): the server's
ClientHello processing with the server database (`put_client_hello_enc`), its signature
(`get_server_signature_enc`), and the client's processing of the flight
(`put_server_signature_enc`, `put_server_finished_enc`, `get_client_finished_enc`), at the
encodings of a hom record `BertieHom`.

The certificate is data of the server database. `CertKey cert pk` says that Bertie's ASN.1
functions `verification_key_from_cert` and `cert_public_key` extract the key `pk` from it.

## Main definitions

* `CertKey`: the verification key of a certificate, as Bertie extracts it.

## Main results

* `eq_slice_self`: byte comparison accepts equal strings.
* `prefix_server_signature`: Bertie's signed content is `Spec.tlsCVContent`.
* `put_client_hello_enc`, `get_server_signature_enc`: server steps.
* `put_server_signature_enc`, `put_server_finished_enc`, `get_client_finished_enc`: client
  steps.
* `BertieHom.verify_ok`, `BertieHom.hmac_verify_ok`: verification succeeds at the
  specification's signatures and tags.
* `server_init_enc`: the server step from ClientHello to its flight.
* `client_finish_enc`: the client step from the server flight to its Finished.
-/

@[expose] public section

set_option autoImplicit false

open Bertie

namespace CatCrypt.Crypto.TLS.Bertie

open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open CatCrypt.Crypto.AKE.TLSSquare (TInp TLabel)
open Spec

variable [BertieDeps]

/-! ## Byte strings -/

omit [BertieDeps] in
/-- `eq_slice` accepts equal byte strings. -/
theorem eq_slice_self (b : Array Int) : eq_slice b b = true := by
  unfold eq_slice
  have hb : Hax.bne (Hax.array_len b) (Hax.array_len b) = false := by
    simp [Hax.bne, Hax.array_len]
  rw [hb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Hax.foldRange_induct (P := fun _ (x : Bool) => x = true) (by simp [Hax.array_len])
    rfl ?_
  intro i a _ _ ha
  simp only [eq1, Declassify_u8_declassify, Hax.beq, beq_self_eq_true]
  rw [show ((true : Bool) == (0 : Bool)) = false from rfl]
  simpa using ha

omit [BertieDeps] in
/-- Bertie's signed content of a CertificateVerify at the transcript hash `h` is
`Spec.tlsCVContent h`. -/
theorem prefix_server_signature (h : Bytes_T) :
    Bytes_concat (Bytes_from_slice PREFIX_SERVER_SIGNATURE) h = tlsCVContent h := by
  have hp : PREFIX_SERVER_SIGNATURE =
      Array.replicate 64 0x20 ++ strBytes "TLS 1.3, server CertificateVerify" ++ #[0] := by
    simp only [PREFIX_SERVER_SIGNATURE, strBytes, String.toUTF8_eq_toByteArray]
    decide +kernel
  simp only [Bytes_concat, concat_inner, Bytes_extend_from_slice, Bytes_from_slice, Hax.into,
    Hax.extend_from_slice, Hax.deref, «Bytes.0», tlsCVContent, hp]

/-- The verification key `pk` of the certificate `cert`, as Bertie's ASN.1 functions extract
it. -/
def CertKey (cert : Bytes_T) (pk : PublicVerificationKey) : Prop :=
  ∃ spki, verification_key_from_cert cert = .ok spki ∧ cert_public_key cert spki = .ok pk

/-! ## Steps -/

section Steps

variable {S Sc W Tr Hs VK SK Sig Sec Rng C : Type} [Field Sc] [Inhabited Rng] [Fintype C]
  [Nonempty C] {G : DHGroup Sc W} {f : S → Sc} {Sg : PSigScheme Tr VK SK Sig}
  {ks : TlsKS W Tr Hs Sec} {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}

/-- **The server receives ClientHello.** Without PSK mode, at a ClientHello that parses to the
client random `cr`, the session id `sid`, the server name `sn`, the share `gx`, no ticket and no
binder, with a truncated transcript hash, a server database entry for `sn`, and a ClientHello
whose transcript is the encoding of `t0`, `put_client_hello` returns the server state with the
certificate and signing key of the database and leaves the store unchanged. -/
theorem put_client_hello_enc (hH : BertieHom G f Sg ks e) (ae : AeadAlgorithm)
    (sa : SignatureScheme) (kem : KemScheme) (zr : Bool) (ch : HandshakeData_T)
    (cr sid sn gx cert skey h0 : Bytes_T) (pso : Option (Bytes_T × Bytes_T)) (tl : Int) (t0 : Tr)
    (m : TLSkeyscheduler_T)
    (hp : parse_client_hello (.SHA256, ae, sa, kem, false, zr) ch =
      .ok (cr, sid, sn, gx, none, none, tl))
    (hth0 : Transcript_transcript_hash_without_client_hello (Transcript_new .SHA256) ch tl =
      .ok h0)
    (htx : Transcript_add (Transcript_new .SHA256) ch = (.SHA256, e.tr t0)) :
    put_client_hello (.SHA256, ae, sa, kem, false, zr) ch (sn, cert, skey, pso) m =
      (.ok (none, ServerPostClientHello cr (.SHA256, ae, sa, kem, false, zr) sid gx
        (cert, skey, none) (.SHA256, e.tr t0)), m) := by
  simp only [put_client_hello, hp, hH.algs_hash, hth0, htx, Transcript_transcript_hash,
    «.hash_algorithm», «Transcript.transcript», «HandshakeData.0», hH.hash, lookup_db,
    tls13utils_eq, eq_inner, Hax.deref, «Bytes.0», «ServerDB.server_name», eq_slice_self,
    ↓reduceIte, Algorithms_psk_mode, «.psk_mode», «ServerDB.cert», «ServerDB.sk», ServerInfo,
    Hax.clone, «ServerInfo.psk_opt», process_psk_binder_zero_rtt]

/-- **The server signs.** Without PSK mode, at ECDSA-P256, with EncryptedExtensions `ee` and the
Certificate `sc` of the certificate `cert` that extend the transcript to the encoding of `tc`,
`get_server_signature` signs the CertificateVerify content of the transcript hash of `tc` under
the signing key and returns the flight messages and the server state. -/
theorem get_server_signature_enc (hH : BertieHom G f Sg ks e) (ae : AeadAlgorithm)
    (kem : KemScheme) (zr : Bool) (cr sr cert skey cfk sfk : Bytes_T) (pso : Option Bytes_T)
    (msh : TLSnames × HashAlgorithm × Int) (tx : HashAlgorithm × HandshakeData_T)
    (ee sc : HandshakeData_T) (tc : Tr) (r : Rng)
    (hee : encrypted_extensions (.SHA256, ae, .EcdsaSecp256r1Sha256, kem, false, zr) = .ok ee)
    (hsc : server_certificate (.SHA256, ae, .EcdsaSecp256r1Sha256, kem, false, zr) cert =
      .ok sc)
    (htc : Transcript_add (Transcript_add tx ee) sc = (.SHA256, e.tr tc)) :
    get_server_signature (cr, sr, (.SHA256, ae, .EcdsaSecp256r1Sha256, kem, false, zr),
        (cert, skey, pso), msh, cfk, sfk, tx) r =
      ((match (BertieDeps.sign .EcdsaSecp256r1Sha256 skey (tlsCVContent (e.hs (ks.th tc)))
          r).1 with
        | .ok sig =>
          match certificate_verify (.SHA256, ae, .EcdsaSecp256r1Sha256, kem, false, zr) sig with
          | .ok scv => .ok (ee, sc, scv, ServerPostCertificateVerify cr sr
              (.SHA256, ae, .EcdsaSecp256r1Sha256, kem, false, zr) msh cfk sfk
              (Transcript_add (.SHA256, e.tr tc) scv))
          | .error err => .error err
        | .error err => .error err),
        (BertieDeps.sign .EcdsaSecp256r1Sha256 skey (tlsCVContent (e.hs (ks.th tc))) r).2) := by
  simp only [get_server_signature, Algorithms_psk_mode, «.psk_mode»,
    «ServerPostServerHello.ciphersuite», Bool.not_false, ↓reduceIte, get_server_signature_no_psk,
    hee, «ServerPostServerHello.transcript», hsc, «ServerInfo.cert», «ServerPostServerHello.server»,
    htc, Transcript_transcript_hash, «.hash_algorithm», «Transcript.transcript», «HandshakeData.0»,
    hH.hash, prefix_server_signature, Algorithms_signature, «.signature», «ServerInfo.sk»,
    «.client_random», «.server_random», «.master_secret», «.cfk», «.sfk»]
  grind only [Except.ok.injEq]

/-- **The client verifies the server signature.** Without PSK mode, at ECDSA-P256, with
EncryptedExtensions `ee` that the client parses, the Certificate `sc` of a certificate `cert`
with key `pk`, the two extending the transcript to the encoding of `tc`, and the
CertificateVerify `scv` of the signature `sig`, `put_server_signature` verifies `sig` on the
CertificateVerify content of the transcript hash of `tc` under `pk` and on success returns the
client state with the certificate and its key. -/
theorem put_server_signature_enc (hH : BertieHom G f Sg ks e) (ae : AeadAlgorithm)
    (kem : KemScheme) (zr : Bool) (cr sr cfk sfk cert sig : Bytes_T)
    (si : Bytes_T × Option Bytes_T × Option PublicVerificationKey × Option Bytes_T)
    (msh : TLSnames × HashAlgorithm × Int) (tx : HashAlgorithm × HandshakeData_T)
    (ee sc scv : HandshakeData_T) (u : Unit) (pk : PublicVerificationKey) (tc : Tr)
    (hpe : parse_encrypted_extensions (.SHA256, ae, .EcdsaSecp256r1Sha256, kem, false, zr) ee =
      .ok u)
    (hsc : server_certificate (.SHA256, ae, .EcdsaSecp256r1Sha256, kem, false, zr) cert =
      .ok sc)
    (hk : CertKey cert pk)
    (htc : Transcript_add (Transcript_add tx ee) sc = (.SHA256, e.tr tc))
    (hcv : certificate_verify (.SHA256, ae, .EcdsaSecp256r1Sha256, kem, false, zr) sig = .ok scv) :
    put_server_signature ee sc scv
        (cr, sr, (.SHA256, ae, .EcdsaSecp256r1Sha256, kem, false, zr), si, msh, cfk, sfk, tx) =
      match BertieDeps.verify .EcdsaSecp256r1Sha256 pk (tlsCVContent (e.hs (ks.th tc))) sig with
      | .ok _ => .ok (ClientPostCertificateVerify cr sr
          (.SHA256, ae, .EcdsaSecp256r1Sha256, kem, false, zr)
          (ServerPubInfo si.1 (some cert) (some pk) si.2.2.2) msh cfk sfk
          (Transcript_add (.SHA256, e.tr tc) scv))
      | .error err => .error err := by
  obtain ⟨spki, hk1, hk2⟩ := hk
  have hpc := parse_server_certificate_of_server_certificate _ _ _ hsc
  have hpv := parse_certificate_verify_of_certificate_verify _ _ _ hcv
  simp only [put_server_signature, «ClientPostServerHello.0», «ClientPostServerHello.1»,
    «ClientPostServerHello.2», «ClientPostServerHello.3», «ClientPostServerHello.4»,
    «ClientPostServerHello.5», «ClientPostServerHello.6», «ClientPostServerHello.7»,
    Algorithms_psk_mode, «.psk_mode», hpe, hpc, htc, Transcript_transcript_hash,
    «.hash_algorithm», «Transcript.transcript», «HandshakeData.0», hH.hash, hk1, hk2, hpv,
    prefix_server_signature, Algorithms_signature, «.signature», «ServerPubInfo.server_name»,
    «.session_ticket»]
  cases BertieDeps.verify .EcdsaSecp256r1Sha256 pk (tlsCVContent (e.hs (ks.th tc))) sig <;> rfl

/-- **The client receives the server Finished.** With the server finished key `sfk`, the
transcript buffer the encoding of `tcv`, a Finished message `sf` formatted from `vd` that
extends the transcript to the encoding of `tsf`, and the master secret `ms` stored under the
handle of `AS`, `put_server_finished` verifies `vd` against HMAC under `sfk` at the transcript
hash of `tcv`; on success it stores the application traffic secrets at `tsf` and returns the
application cipher state with Bertie's exporter master secret and the client state. -/
theorem put_server_finished_enc (hH : BertieHom G f Sg ks e) (cr sr cfk vd : Bytes_T)
    (ae : AeadAlgorithm) (sa : SignatureScheme) (kem : KemScheme) (pm zr : Bool)
    (si : Bytes_T × Option Bytes_T × Option PublicVerificationKey × Option Bytes_T)
    (sfk ms : Sec) (tcv tsf : Tr) (sf : HandshakeData_T) (m : TLSkeyscheduler_T)
    (hms : BertieDeps.get m (hdl .AS) = some (e.sec ms))
    (hfin : finished vd = .ok sf)
    (htx : Transcript_add (.SHA256, e.tr tcv) sf = (.SHA256, e.tr tsf)) :
    ∃ m', put_server_finished sf (cr, sr, (.SHA256, ae, sa, kem, pm, zr), si, hdl .AS, cfk,
        e.sec sfk, (.SHA256, e.tr tcv)) m =
      (match hmac_verify .SHA256 (e.sec sfk) (e.hs (ks.th tcv)) vd with
        | .ok _ => ((do
            let cak ← derive_aead_key_iv .SHA256 ae (hdl .CAT) m'
            let sak ← derive_aead_key_iv .SHA256 ae (hdl .SAT) m'
            pure (duplex_cipher_state1 ae cak 0 sak 0
                (.SHA256, .EAM, e.sec (ks.ds ms "e exp master" (ks.th tsf))),
              ClientPostServerFinished cr sr (.SHA256, ae, sa, kem, pm, zr) si (hdl .AS) cfk
                (.SHA256, e.tr tsf))), m')
        | .error err => (.error err, m)) ∧
      BertieDeps.get m' (hdl .CAT) = some (e.sec (ks.ds ms "c ap traffic" (ks.th tsf))) ∧
      BertieDeps.get m' (hdl .SAT) = some (e.sec (ks.ds ms "s ap traffic" (ks.th tsf))) ∧
      BertieDeps.get m' (hdl .AS) = some (e.sec ms) := by
  obtain ⟨m', h1, hca, hsa, hea, has⟩ := derive_app_handles_enc hH m ms (ks.th tsf) hms
  refine ⟨m', ?_, hca, hsa, has⟩
  have hpf := parse_finished_of_finished _ _ hfin
  simp only [hdl] at h1 hea ⊢
  simp only [put_server_finished, «ClientPostCertificateVerify.0»,
    «ClientPostCertificateVerify.1», «ClientPostCertificateVerify.2»,
    «ClientPostCertificateVerify.3», «ClientPostCertificateVerify.4»,
    «ClientPostCertificateVerify.5», «ClientPostCertificateVerify.6»,
    «ClientPostCertificateVerify.7», «.hash», «.aead», Transcript_transcript_hash,
    «.hash_algorithm», «Transcript.transcript»,
    «HandshakeData.0», hH.hash, hpf, htx, h1, derive_app_keys, tagkey_from_handle,
    get_by_handle, KeySchedule_get, «.name», «Handle.alg», «.level», «.keys», hH.cloned, hea,
    Option.elim, TagKey]
  cases hmac_verify .SHA256 (e.sec sfk) (e.hs (ks.th tcv)) vd <;>
    cases derive_aead_key_iv .SHA256 ae (TLSnames.CAT, .SHA256, 0) m' <;>
    cases derive_aead_key_iv .SHA256 ae (TLSnames.SAT, .SHA256, 0) m' <;> rfl

/-- **The client sends its Finished.** With the client finished key `cfk`, the transcript
buffer the encoding of `tsf`, the master secret `ms` stored under the handle of `AS`, and a
Finished message `cf` formatted from the HMAC under `cfk` at the transcript hash of `tsf` that
extends the transcript to the encoding of `tcf`, `get_client_finished` stores the resumption
master secret at `tcf` and returns `cf` and the client state. -/
theorem get_client_finished_enc (hH : BertieHom G f Sg ks e) (cr sr : Bytes_T)
    (ae : AeadAlgorithm) (sa : SignatureScheme) (kem : KemScheme) (pm zr : Bool)
    (si : Bytes_T × Option Bytes_T × Option PublicVerificationKey × Option Bytes_T)
    (cfk ms : Sec) (tsf tcf : Tr) (cf : HandshakeData_T) (m : TLSkeyscheduler_T)
    (hms : BertieDeps.get m (hdl .AS) = some (e.sec ms))
    (hfin : finished (e.sec (ks.hmac cfk (ks.th tsf))) = .ok cf)
    (htx : Transcript_add (.SHA256, e.tr tsf) cf = (.SHA256, e.tr tcf)) :
    get_client_finished (cr, sr, (.SHA256, ae, sa, kem, pm, zr), si, hdl .AS, e.sec cfk,
        (.SHA256, e.tr tsf)) m =
      (.ok (cf, ClientPostClientFinished cr sr (.SHA256, ae, sa, kem, pm, zr) si (hdl .RM)
          (.SHA256, e.tr tcf)),
        (HashMap_insert m (hdl .RM) (e.sec (ks.ds ms "res master" (ks.th tcf)))).2) := by
  have hr := derive_rms_enc hH m ms (ks.th tcf) hms
  simp only [hdl] at hr ⊢
  simp only [get_client_finished, «ClientPostServerFinished.0», «ClientPostServerFinished.1»,
    «ClientPostServerFinished.2», «ClientPostServerFinished.3», «ClientPostServerFinished.4»,
    «ClientPostServerFinished.5», «ClientPostServerFinished.6», Transcript_transcript_hash,
    «.hash_algorithm», «Transcript.transcript», «HandshakeData.0», hH.hash, hH.algs_hash,
    hH.hmac, hfin, htx, hr]

/-- Verification at encodings succeeds when `Sg` verifies. -/
theorem BertieHom.verify_ok (hH : BertieHom G f Sg ks e) (vk : VK) (t : Tr) (σ : Sig)
    (h : Sg.verify vk t σ = true) :
    BertieDeps.verify .EcdsaSecp256r1Sha256 (e.vk vk) (tlsCVContent (e.hs (ks.th t)))
      (e.sig σ) = .ok () := by
  have := hH.verify vk t σ
  rw [h] at this
  cases hx : BertieDeps.verify .EcdsaSecp256r1Sha256 (e.vk vk) (tlsCVContent (e.hs (ks.th t)))
    (e.sig σ) with
  | error r => simp [hx, Except.toBool] at this
  | ok u => rfl

/-- HMAC verification at encodings accepts the HMAC of the specification. -/
theorem BertieHom.hmac_verify_ok (hH : BertieHom G f Sg ks e) (k : Sec) (h : Hs) :
    BertieDeps.hmac_verify .SHA256 (e.sec k) (e.hs h) (e.sec (ks.hmac k h)) = .ok () := by
  have := hH.hmac_verify k h (e.sec (ks.hmac k h))
  simp only [decide_true] at this
  cases hx : BertieDeps.hmac_verify .SHA256 (e.sec k) (e.hs h) (e.sec (ks.hmac k h)) with
  | error r => simp [hx, Except.toBool] at this
  | ok u => rfl

/-- **The client receives the server flight and sends its Finished.** Without PSK mode, at
ECDSA-P256: the flight `payload` splits into EncryptedExtensions `ee` that the client parses,
the Certificate of a certificate with key `e.vk vk`, the CertificateVerify of the signature
`e.sig σ` that `Sg` verifies under `vk` at the transcript `tc` after the Certificate, and the
server Finished of the specification's HMAC at the transcript `tcv` after the CertificateVerify.
With the master secret `ms` stored under the handle of `AS` and record keys `cak`, `sak` of
the application traffic secrets, `client_finish` returns the client Finished `cf` of the
specification's HMAC at the transcript `tsf`, the application cipher state and the client
state, and stores the resumption master secret at the transcript `tcf` after `cf`. -/
theorem client_finish_enc (hH : BertieHom G f Sg ks e) (ae : AeadAlgorithm) (kem : KemScheme)
    (zr : Bool) (cr sr cert : Bytes_T)
    (si : Bytes_T × Option Bytes_T × Option PublicVerificationKey × Option Bytes_T)
    (cfk sfk ms : Sec) (tx : HashAlgorithm × HandshakeData_T)
    (payload ee sc scv sf cf : HandshakeData_T) (u : Unit) (vk : VK) (σ : Sig)
    (tc tcv tsf tcf : Tr) (cak sak : (Bytes_T × AeadAlgorithm) × Bytes_T)
    (m : TLSkeyscheduler_T)
    (h4 : HandshakeData_to_four payload = .ok (ee, sc, scv, sf))
    (hpe : parse_encrypted_extensions (.SHA256, ae, .EcdsaSecp256r1Sha256, kem, false, zr) ee =
      .ok u)
    (hsc : server_certificate (.SHA256, ae, .EcdsaSecp256r1Sha256, kem, false, zr) cert =
      .ok sc)
    (hk : CertKey cert (e.vk vk))
    (htc : Transcript_add (Transcript_add tx ee) sc = (.SHA256, e.tr tc))
    (hcv : certificate_verify (.SHA256, ae, .EcdsaSecp256r1Sha256, kem, false, zr) (e.sig σ) =
      .ok scv)
    (hver : Sg.verify vk tc σ = true)
    (htcv : Transcript_add (.SHA256, e.tr tc) scv = (.SHA256, e.tr tcv))
    (hsf : finished (e.sec (ks.hmac sfk (ks.th tcv))) = .ok sf)
    (htsf : Transcript_add (.SHA256, e.tr tcv) sf = (.SHA256, e.tr tsf))
    (hms : BertieDeps.get m (hdl .AS) = some (e.sec ms))
    (hcak : ∀ m0, BertieDeps.get m0 (hdl .CAT) =
      some (e.sec (ks.ds ms "c ap traffic" (ks.th tsf))) →
        derive_aead_key_iv .SHA256 ae (hdl .CAT) m0 = .ok cak)
    (hsak : ∀ m0, BertieDeps.get m0 (hdl .SAT) =
      some (e.sec (ks.ds ms "s ap traffic" (ks.th tsf))) →
        derive_aead_key_iv .SHA256 ae (hdl .SAT) m0 = .ok sak)
    (hcf : finished (e.sec (ks.hmac cfk (ks.th tsf))) = .ok cf)
    (htcf : Transcript_add (.SHA256, e.tr tsf) cf = (.SHA256, e.tr tcf)) :
    ∃ m', client_finish payload
        (cr, sr, (.SHA256, ae, .EcdsaSecp256r1Sha256, kem, false, zr), si, hdl .AS, e.sec cfk,
          e.sec sfk, tx) m =
      (.ok (cf, duplex_cipher_state1 ae cak 0 sak 0
          (.SHA256, .EAM, e.sec (ks.ds ms "e exp master" (ks.th tsf))),
        ClientPostClientFinished cr sr (.SHA256, ae, .EcdsaSecp256r1Sha256, kem, false, zr)
          (ServerPubInfo si.1 (some cert) (some (e.vk vk)) si.2.2.2) (hdl .RM)
          (.SHA256, e.tr tcf)), m') ∧
      BertieDeps.get m' (hdl .RM) = some (e.sec (ks.ds ms "res master" (ks.th tcf))) := by
  have hps := put_server_signature_enc hH ae kem zr cr sr (e.sec cfk) (e.sec sfk) cert
    (e.sig σ) si (hdl .AS) tx ee sc scv u (e.vk vk) tc hpe hsc hk htc hcv
  rw [hH.verify_ok vk tc σ hver] at hps
  obtain ⟨m1, hpf, hca, hsa, has⟩ := put_server_finished_enc hH cr sr (e.sec cfk)
    (e.sec (ks.hmac sfk (ks.th tcv))) ae .EcdsaSecp256r1Sha256 kem false zr
    (ServerPubInfo si.1 (some cert) (some (e.vk vk)) si.2.2.2) sfk ms tcv tsf sf m hms hsf htsf
  rw [hH.hmac_verify_ok, hcak m1 hca, hsak m1 hsa] at hpf
  have hgc := get_client_finished_enc hH cr sr ae .EcdsaSecp256r1Sha256 kem false zr
    (ServerPubInfo si.1 (some cert) (some (e.vk vk)) si.2.2.2) cfk ms tsf tcf cf m1 has hcf htcf
  refine ⟨(HashMap_insert m1 (hdl .RM) (e.sec (ks.ds ms "res master" (ks.th tcf)))).2, ?_, ?_⟩
  · simp only [ClientPostCertificateVerify, ClientPostServerFinished, hdl, bind, Except.bind,
      pure, Except.pure] at hps hpf hgc ⊢
    simp only [client_finish, algs_post_server_hello, «ClientPostServerHello.2»,
      Algorithms_psk_mode, «.psk_mode», h4, hps, htcv, hpf, hgc]
  · simp [hH.get_insert]

/-- **The server receives ClientHello and sends its flight.** Without PSK mode, at
ECDSA-P256 and X25519: at a ClientHello that parses to the client random `cr`, the session id
`sid`, the server name `sn` of the database entry and the share `X` (no ticket, no binder),
with the RNG fill giving the server random `srand`, the encapsulation scalar
`y = e.encCoins r1`, the ServerHello `sh`, the flight messages `ee`, `sc`, `scv` and the server
Finished of the specification's HMAC, the signature `sig` that `sign` returns on the
CertificateVerify content of the transcript `tc`, and record keys of the handshake and
application traffic secrets, `server_init` returns `sh`, the flight, the cipher states and the
server state, and stores the key schedule of the (EC)DHE value `X^y`. -/
theorem server_init_enc (hH : BertieHom G f Sg ks e) (ae : AeadAlgorithm) (zr : Bool)
    (ch : HandshakeData_T) (cr sid sn cert skey h0 sig : Bytes_T)
    (pso : Option (Bytes_T × Bytes_T)) (tl : Int) (X : W) (r r1 r2 : Rng) (srand : Array Int)
    (sh ee sc scv sf : HandshakeData_T) (t0 t1 tc tcv tsf : Tr)
    (chk shk cak sak : (Bytes_T × AeadAlgorithm) × Bytes_T) (m : TLSkeyscheduler_T)
    (hp : parse_client_hello (.SHA256, ae, .EcdsaSecp256r1Sha256, .X25519, false, zr) ch =
      .ok (cr, sid, sn, e.w X, none, none, tl))
    (hth0 : Transcript_transcript_hash_without_client_hello (Transcript_new .SHA256) ch tl =
      .ok h0)
    (htx0 : Transcript_add (Transcript_new .SHA256) ch = (.SHA256, e.tr t0))
    (hfill : fill_bytes r (Hax.repeat_ (0 : Int) (32 : Int)) = (r1, srand))
    (hsh : server_hello (.SHA256, ae, .EcdsaSecp256r1Sha256, .X25519, false, zr) (bytes srand)
      sid (e.w (G.pub (f (e.encCoins r1)))) = .ok sh)
    (htx1 : Transcript_add (.SHA256, e.tr t0) sh = (.SHA256, e.tr t1))
    (hchk : ∀ m0, BertieDeps.get m0 (hdl .CHT) =
      some (e.sec (tlsHSpec ks ⟨.chs, t1, G.exp X (f (e.encCoins r1))⟩)) →
        derive_aead_key_iv .SHA256 ae (hdl .CHT) m0 = .ok chk)
    (hshk : ∀ m0, BertieDeps.get m0 (hdl .SHT) =
      some (e.sec (tlsHSpec ks ⟨.shs, t1, G.exp X (f (e.encCoins r1))⟩)) →
        derive_aead_key_iv .SHA256 ae (hdl .SHT) m0 = .ok shk)
    (hee : encrypted_extensions (.SHA256, ae, .EcdsaSecp256r1Sha256, .X25519, false, zr) =
      .ok ee)
    (hsc : server_certificate (.SHA256, ae, .EcdsaSecp256r1Sha256, .X25519, false, zr) cert =
      .ok sc)
    (htc : Transcript_add (Transcript_add (.SHA256, e.tr t1) ee) sc = (.SHA256, e.tr tc))
    (hsg : BertieDeps.sign .EcdsaSecp256r1Sha256 skey (tlsCVContent (e.hs (ks.th tc)))
      (e.encNext r1) = (.ok sig, r2))
    (hcv : certificate_verify (.SHA256, ae, .EcdsaSecp256r1Sha256, .X25519, false, zr) sig =
      .ok scv)
    (htcv : Transcript_add (.SHA256, e.tr tc) scv = (.SHA256, e.tr tcv))
    (hsf : finished (e.sec (ks.hmac (ks.fk (tlsHSpec ks ⟨.shs, t1, G.exp X (f (e.encCoins r1))⟩))
      (ks.th tcv))) = .ok sf)
    (htsf : Transcript_add (.SHA256, e.tr tcv) sf = (.SHA256, e.tr tsf))
    (hcak : ∀ m0, BertieDeps.get m0 (hdl .CAT) =
      some (e.sec (ks.ds (msOf ks (G.exp X (f (e.encCoins r1)))) "c ap traffic" (ks.th tsf))) →
        derive_aead_key_iv .SHA256 ae (hdl .CAT) m0 = .ok cak)
    (hsak : ∀ m0, BertieDeps.get m0 (hdl .SAT) =
      some (e.sec (ks.ds (msOf ks (G.exp X (f (e.encCoins r1)))) "s ap traffic" (ks.th tsf))) →
        derive_aead_key_iv .SHA256 ae (hdl .SAT) m0 = .ok sak) :
    ∃ m', server_init (.SHA256, ae, .EcdsaSecp256r1Sha256, .X25519, false, zr) ch
        (sn, cert, skey, pso) r m =
      (.ok (sh, HandshakeData_concat (HandshakeData_concat (HandshakeData_concat ee sc) scv) sf,
        none, DuplexCipherStateH_new shk 0 chk 0,
        duplex_cipher_state1 ae sak 0 cak 0
          (.SHA256, .EAM, e.sec (ks.ds (msOf ks (G.exp X (f (e.encCoins r1)))) "e exp master"
            (ks.th tsf))),
        ServerPostServerFinished cr (Hax.into srand)
          (.SHA256, ae, .EcdsaSecp256r1Sha256, .X25519, false, zr) (hdl .AS)
          (e.sec (ks.fk (tlsHSpec ks ⟨.chs, t1, G.exp X (f (e.encCoins r1))⟩)))
          (.SHA256, e.tr tsf)),
        r2, m') ∧
      BertieDeps.get m' (hdl .CAT) =
        some (e.sec (ks.ds (msOf ks (G.exp X (f (e.encCoins r1)))) "c ap traffic"
          (ks.th tsf))) ∧
      BertieDeps.get m' (hdl .SAT) =
        some (e.sec (ks.ds (msOf ks (G.exp X (f (e.encCoins r1)))) "s ap traffic"
          (ks.th tsf))) := by
  have hpc := put_client_hello_enc hH ae .EcdsaSecp256r1Sha256 .X25519 zr ch cr sid sn (e.w X)
    cert skey h0 pso tl t0 m hp hth0 htx0
  obtain ⟨m1, hgs, hc1, hs1, ha1⟩ := get_server_hello_enc hH cr sid ae .EcdsaSecp256r1Sha256
    false zr cert skey X (.SHA256, e.tr t0) r r1 srand sh t1 m hfill hsh htx1
  rw [hchk m1 hc1, hshk m1 hs1] at hgs
  have hss := get_server_signature_enc hH ae .X25519 zr cr (Hax.into srand) cert skey
    (e.sec (ks.fk (tlsHSpec ks ⟨.chs, t1, G.exp X (f (e.encCoins r1))⟩)))
    (e.sec (ks.fk (tlsHSpec ks ⟨.shs, t1, G.exp X (f (e.encCoins r1))⟩))) none (hdl .AS)
    (.SHA256, e.tr t1) ee sc tc (e.encNext r1) hee hsc htc
  rw [hsg] at hss
  obtain ⟨m2, hgf, hc2, hs2, -⟩ := get_server_finished_enc hH cr (Hax.into srand)
    (e.sec (ks.fk (tlsHSpec ks ⟨.chs, t1, G.exp X (f (e.encCoins r1))⟩))) ae .EcdsaSecp256r1Sha256
    .X25519 false zr (ks.fk (tlsHSpec ks ⟨.shs, t1, G.exp X (f (e.encCoins r1))⟩))
    (msOf ks (G.exp X (f (e.encCoins r1)))) tcv tsf sf m1 ha1 hsf htsf
  rw [hcak m2 hc2, hsak m2 hs2] at hgf
  refine ⟨m2, ?_, hc2, hs2⟩
  simp only [ServerPostClientHello, ServerPostServerHello, ServerPostCertificateVerify,
    ServerPostServerFinished, hdl, bind, Except.bind, pure, Except.pure, hcv, htcv]
    at hpc hgs hss hgf ⊢
  simp only [server_init, Algorithms_psk_mode, «.psk_mode», server_init_no_psk, hpc, hgs, hss,
    hgf]

end Steps

end CatCrypt.Crypto.TLS.Bertie
