/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.ExtractedGame
public import CatCryptCore.Crypto.TLS.Bertie.RecordCorrespondence
public import CatCryptCore.Crypto.TLS.TLSSquareCoins

/-!
# The extracted Bertie handshake simulates the model

The model side and the Bertie step lemmas that the simulation of `bertieHs` uses.

`tlsHSpecBertie ks` is the key schedule `tlsHSpec ks` with Bertie's exporter label.
`tlsHsOfR A H` is the model scheme `tlsHsOf A H` with the server state reduced to the transcript
up to server Finished and the (EC)DHE value; `tlsHsOf A H` simulates it
(`tlsHsOf_sim_tlsHsOfR`).

The key-schedule stores `hkStore` and `appStore` are Bertie's handshake and application key
schedules as functions of the store, and the server steps (`get_server_hello_store`,
`get_server_finished_store`, `server_init_store`) and the client steps
(`put_server_finished_store`, `client_finish_store`, with the error outcomes) are stated with
these stores.

Under the hom record `BertieHom` and the data hypotheses `BertieData` (decoders, RNG states,
formatters, parsers, transcript encodings, the flight split and the record keys), the extracted
scheme `bertieHs` with the key derivation `tlsHSpecBertie ks` simulates `tlsHsOfR` of the model
algorithms with the coin map `f` of `BertieHom` (`TLSAlg.comap`) at the client states
`bertieEncC` and the server states `bertieEncS` (`bertieHs_sim`). With the simulation of
`tlsHsOfR` by `tlsHsOf` and `hsGame_tlsHsOf`, every environment has advantage `0` between the
system of the extracted game and the real system `tlsRealOfK` of those algorithms
(`tlsBertieSys_adv`).

## Main definitions

* `tlsHSpecBertie`, `tlsHsOfR`, `hkStore`, `appStore`.
* `trCtx`, `bertieEncS`, `BertieData`.

## Main results

* `tlsHsOf_sim_tlsHsOfR`, `hkStore_spec`, `appStore_spec`.
* `put_client_hello_buf`, `get_server_hello_store`, `get_server_finished_store`,
  `server_init_store`, `put_server_finished_store`, `client_finish_store`.
* `bSRespond_eq`, `bertieHs_sRespond`, `bertieHs_cFinish`, `bertieHs_sFinish`.
* `bertieHs_sim`, `tlsBertieSys_adv`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Bertie

namespace CatCrypt.Crypto.TLS.Bertie

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Relational
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCTransparent.FAKE
open CatCrypt.Crypto.AKE.TLSSquare
open CatCrypt.Crypto.AKE.X3DHSquare (fixedKDF)
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open Spec
open scoped ENNReal

/-! ## The key schedule with Bertie's exporter label -/

/-- **The key schedule of the specification with Bertie's exporter label.** Bertie derives the
exporter master secret under the label `"e exp master"`, the label RFC 8446 §7.1 gives the early
exporter master secret, where §7.1 derives the exporter master secret under `"exp master"`.
`tlsHSpecBertie ks` is `tlsHSpec ks` with that label at `.exp`. -/
def tlsHSpecBertie {W Tr Hs Sec : Type} (ks : TlsKS W Tr Hs Sec) (x : TInp Tr W) : Sec :=
  match x.lbl with
  | .exp => ks.ds (msOf ks x.dhe) "e exp master" (ks.th x.tr)
  | _ => tlsHSpec ks x

/-! ## The model scheme with the server state reduced -/

section Reduced

variable {S W Tr VK SK Sig Sec : Type} [DecidableEq Sec]

/-- **The model's algorithms as a scheme with reduced server state.** As `tlsHsOf A H`, with the
server state the transcript up to server Finished and the (EC)DHE value; the server accepts the
client Finished value of `H` at them. -/
def tlsHsOfR (A : TLSAlg S W Tr VK SK Sig Sec) (H : TInp Tr W → Sec) :
    HsScheme S W Tr VK SK Sig Sec (SessionId × PartyId × PartyId × S) (Tr × W) where
  keyDist := A.sig.keyDist
  kdf := H
  cHello sid c s x := (A.pub x, (sid, c, s, x))
  sRespond sid c s y sk vk X :=
    (A.sig.sign sk (A.trCert (A.tr1 sid c s X (A.pub y)) vk)).map fun σ =>
      some ((A.pub y, vk, σ,
          H ⟨.sfin, A.trCV (A.trCert (A.tr1 sid c s X (A.pub y)) vk) σ, A.dh y X⟩),
        (A.trSF (A.trCV (A.trCert (A.tr1 sid c s X (A.pub y)) vk) σ)
            (H ⟨.sfin, A.trCV (A.trCert (A.tr1 sid c s X (A.pub y)) vk) σ, A.dh y X⟩),
          A.dh y X))
  cFinish cs vk Y σ sf := (tlsHsOf A H).cFinish cs vk Y σ sf
  sFinish ss cfin := if cfin = H ⟨.cfin, ss.1, ss.2⟩ then
    some (tlsKeys A H ss.1 ss.2 (H ⟨.cfin, ss.1, ss.2⟩)) else none

/-- The model scheme simulates its reduced form: its server state extends the reduced one by the
client Finished value of `H`. -/
theorem tlsHsOf_sim_tlsHsOfR (A : TLSAlg S W Tr VK SK Sig Sec) (H : TInp Tr W → Sec) :
    (tlsHsOf A H).Sim (tlsHsOfR A H) id fun ss => (ss.1, ss.2, H ⟨.cfin, ss.1, ss.2⟩) where
  keyDist := rfl
  kdf := rfl
  cHello _ _ _ _ := rfl
  sRespond _ _ _ _ _ _ _ := by
    simp only [tlsHsOf, tlsHsOfR, PMF.map_comp]
    rfl
  cFinish _ _ _ _ _ := rfl
  sFinish _ _ := by
    simp only [tlsHsOf, tlsHsOfR]

end Reduced

/-! ## The key-schedule stores -/

variable [BertieDeps]

section Stores

variable {S Sc W Tr Hs VK SK Sig Sec Rng C : Type} [Field Sc] [Inhabited Rng] [Fintype C]
  [Nonempty C] {G : DHGroup Sc W} {f : S → Sc} {Sg : PSigScheme Tr VK SK Sig}
  {ks : TlsKS W Tr Hs Sec} {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}

/-- The store after the handshake key schedule of the (EC)DHE value `Z` at the transcript hash
`h`: `Z` stored under the KEM handle, then `derive_hk_handles`. -/
def hkStore (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (m : TLSkeyscheduler_T) (Z : W)
    (h : Hs) : TLSkeyscheduler_T :=
  (derive_hk_handles .SHA256 (hdl .KEM) none (e.hs h)
    (HashMap_insert m (hdl .KEM) (e.w Z)).2).2

/-- The store after the application key schedule at the transcript hash `h`. -/
def appStore (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (m : TLSkeyscheduler_T) (h : Hs) :
    TLSkeyscheduler_T :=
  (derive_app_handles .SHA256 (hdl .AS) (e.hs h) m).2

/-- The handshake key schedule and its store. -/
theorem hkStore_spec (hH : BertieHom G f Sg ks e) (m : TLSkeyscheduler_T) (Z : W) (h : Hs) :
    derive_hk_handles .SHA256 (hdl .KEM) none (e.hs h) (HashMap_insert m (hdl .KEM) (e.w Z)).2 =
        (.ok (hdl .CHT, hdl .SHT, hdl .AS), hkStore e m Z h) ∧
      BertieDeps.get (hkStore e m Z h) (hdl .CHT) =
        some (e.sec (ks.ds (hsOf ks Z) "c hs traffic" h)) ∧
      BertieDeps.get (hkStore e m Z h) (hdl .SHT) =
        some (e.sec (ks.ds (hsOf ks Z) "s hs traffic" h)) ∧
      BertieDeps.get (hkStore e m Z h) (hdl .AS) = some (e.sec (msOf ks Z)) := by
  obtain ⟨m', h1, hc, hs, ha⟩ :=
    derive_hk_handles_enc hH (HashMap_insert m (hdl .KEM) (e.w Z)).2 Z h
      (hH.get_insert_self _ _ _)
  have hm : hkStore e m Z h = m' := by simp only [hkStore, h1]
  rw [hm]
  exact ⟨h1, hc, hs, ha⟩

/-- The application key schedule and its store. -/
theorem appStore_spec (hH : BertieHom G f Sg ks e) (m : TLSkeyscheduler_T) (ms : Sec) (h : Hs)
    (hms : BertieDeps.get m (hdl .AS) = some (e.sec ms)) :
    derive_app_handles .SHA256 (hdl .AS) (e.hs h) m =
        (.ok (hdl .CAT, hdl .SAT, hdl .EAM), appStore e m h) ∧
      BertieDeps.get (appStore e m h) (hdl .CAT) = some (e.sec (ks.ds ms "c ap traffic" h)) ∧
      BertieDeps.get (appStore e m h) (hdl .SAT) = some (e.sec (ks.ds ms "s ap traffic" h)) ∧
      BertieDeps.get (appStore e m h) (hdl .EAM) = some (e.sec (ks.ds ms "e exp master" h)) ∧
      BertieDeps.get (appStore e m h) (hdl .AS) = some (e.sec ms) := by
  obtain ⟨m', h1, hca, hsa, hea, has⟩ := derive_app_handles_enc hH m ms h hms
  have hm : appStore e m h = m' := by simp only [appStore, h1]
  rw [hm]
  exact ⟨h1, hca, hsa, hea, has⟩

/-! ## Server steps with explicit stores -/

/-- `put_client_hello_enc` at a transcript buffer `b0` of ClientHello. -/
theorem put_client_hello_buf (hH : BertieHom G f Sg ks e) (ae : AeadAlgorithm)
    (sa : SignatureScheme) (kem : KemScheme) (zr : Bool) (ch : HandshakeData_T)
    (cr sid sn gx cert skey h0 : Bytes_T) (pso : Option (Bytes_T × Bytes_T)) (tl : Int)
    (b0 : HandshakeData_T) (m : TLSkeyscheduler_T)
    (hp : parse_client_hello (.SHA256, ae, sa, kem, false, zr) ch =
      .ok (cr, sid, sn, gx, none, none, tl))
    (hth0 : Transcript_transcript_hash_without_client_hello (Transcript_new .SHA256) ch tl =
      .ok h0)
    (htx : Transcript_add (Transcript_new .SHA256) ch = (.SHA256, b0)) (d0 : Bytes_T)
    (hb0 : BertieDeps.hash .SHA256 b0 = .ok d0) :
    put_client_hello (.SHA256, ae, sa, kem, false, zr) ch (sn, cert, skey, pso) m =
      (.ok (none, ServerPostClientHello cr (.SHA256, ae, sa, kem, false, zr) sid gx
        (cert, skey, none) (.SHA256, b0)), m) := by
  simp only [put_client_hello, hp, hH.algs_hash, hth0, htx, Transcript_transcript_hash,
    «.hash_algorithm», «Transcript.transcript», «HandshakeData.0», hb0, lookup_db,
    tls13utils_eq, eq_inner, Hax.deref, «Bytes.0», «ServerDB.server_name», eq_slice_self,
    ↓reduceIte, Algorithms_psk_mode, «.psk_mode», «ServerDB.cert», «ServerDB.sk», ServerInfo,
    Hax.clone, «ServerInfo.psk_opt», process_psk_binder_zero_rtt]

/-- `get_server_hello_enc` with the store `hkStore`. -/
theorem get_server_hello_store (hH : BertieHom G f Sg ks e) (crand sid : Bytes_T)
    (ae : AeadAlgorithm) (sa : SignatureScheme) (pm zr : Bool) (cert skey : Bytes_T) (X : W)
    (tx : HashAlgorithm × HandshakeData_T) (r r1 : Rng) (srand : Array Int) (sh : HandshakeData_T)
    (t : Tr) (m : TLSkeyscheduler_T)
    (hfill : fill_bytes r (Hax.repeat_ (0 : Int) (32 : Int)) = (r1, srand))
    (hsh : server_hello (.SHA256, ae, sa, .X25519, pm, zr) (bytes srand) sid
      (e.w (G.pub (f (e.encCoins r1)))) = .ok sh)
    (htx : Transcript_add tx sh = (.SHA256, e.tr t)) :
    get_server_hello (crand, (.SHA256, ae, sa, .X25519, pm, zr), sid, e.w X,
        (cert, skey, none), tx) r m =
      ((do
          let ck ← derive_aead_key_iv .SHA256 ae (hdl .CHT)
            (hkStore e m (G.exp X (f (e.encCoins r1))) (ks.th t))
          let sk ← derive_aead_key_iv .SHA256 ae (hdl .SHT)
            (hkStore e m (G.exp X (f (e.encCoins r1))) (ks.th t))
          pure (sh, DuplexCipherStateH_new sk 0 ck 0,
            ServerPostServerHello crand (Hax.into srand) (.SHA256, ae, sa, .X25519, pm, zr)
              (cert, skey, none) (hdl .AS)
              (e.sec (ks.fk (tlsHSpec ks ⟨.chs, t, G.exp X (f (e.encCoins r1))⟩)))
              (e.sec (ks.fk (tlsHSpec ks ⟨.shs, t, G.exp X (f (e.encCoins r1))⟩)))
              (.SHA256, e.tr t))), e.encNext r1,
        hkStore e m (G.exp X (f (e.encCoins r1))) (ks.th t)) := by
  obtain ⟨h1, hc, hs, -⟩ := hkStore_spec hH m (G.exp X (f (e.encCoins r1))) (ks.th t)
  set m' := hkStore e m (G.exp X (f (e.encCoins r1))) (ks.th t)
  have hms := derive_hk_ms_enc hH m' ae _ _ hc hs
  simp only [hdl] at h1 hms ⊢
  simp only [get_server_hello, hfill, «.kem», «ServerPostClientHello.ciphersuite», «.gx»,
    hH.encap, «.hash», «.aead», «.session_id», hsh, «ServerPostClientHello.transcript», htx,
    Transcript_transcript_hash, «.hash_algorithm», «Transcript.transcript», «HandshakeData.0»,
    hH.hash, set_by_handle, KeySchedule_set, Handle, «.name», «Handle.alg», «.level», «.keys»,
    «ServerInfo.psk_opt», «ServerPostClientHello.server», Hax.clone, «.client_randomness», h1,
    hms]
  cases derive_aead_key_iv .SHA256 ae (TLSnames.CHT, .SHA256, 0) m' <;>
    cases derive_aead_key_iv .SHA256 ae (TLSnames.SHT, .SHA256, 0) m' <;> rfl

/-- `get_server_finished_enc` with the store `appStore`. -/
theorem get_server_finished_store (hH : BertieHom G f Sg ks e) (cr sr cfk : Bytes_T)
    (ae : AeadAlgorithm) (sa : SignatureScheme) (kem : KemScheme) (pm zr : Bool)
    (sfk ms : Sec) (t1 t2 : Tr) (sfin : HandshakeData_T) (m : TLSkeyscheduler_T)
    (hms : BertieDeps.get m (hdl .AS) = some (e.sec ms))
    (hfin : finished (e.sec (ks.hmac sfk (ks.th t1))) = .ok sfin)
    (htx : Transcript_add (.SHA256, e.tr t1) sfin = (.SHA256, e.tr t2)) :
    get_server_finished (cr, sr, (.SHA256, ae, sa, kem, pm, zr), hdl .AS, cfk,
        e.sec sfk, (.SHA256, e.tr t1)) m =
      ((do
          let cak ← derive_aead_key_iv .SHA256 ae (hdl .CAT) (appStore e m (ks.th t2))
          let sak ← derive_aead_key_iv .SHA256 ae (hdl .SAT) (appStore e m (ks.th t2))
          pure (sfin, duplex_cipher_state1 ae sak 0 cak 0
              (.SHA256, .EAM, e.sec (ks.ds ms "e exp master" (ks.th t2))),
            ServerPostServerFinished cr sr (.SHA256, ae, sa, kem, pm, zr) (hdl .AS) cfk
              (.SHA256, e.tr t2))), appStore e m (ks.th t2)) := by
  obtain ⟨h1, -, -, hea, -⟩ := appStore_spec hH m ms (ks.th t2) hms
  set m' := appStore e m (ks.th t2)
  simp only [hdl] at h1 hea ⊢
  simp only [get_server_finished, «ServerPostCertificateVerify.0»,
    «ServerPostCertificateVerify.1», «ServerPostCertificateVerify.2»,
    «ServerPostCertificateVerify.3», «ServerPostCertificateVerify.4»,
    «ServerPostCertificateVerify.5», «ServerPostCertificateVerify.6», «.hash», «.aead»,
    Transcript_transcript_hash, «.hash_algorithm», «Transcript.transcript», «HandshakeData.0»,
    hH.hash, hH.hmac, hfin, htx, h1, derive_app_keys, tagkey_from_handle, get_by_handle,
    KeySchedule_get, «.name», «Handle.alg», «.level», «.keys», hH.cloned, hea, Option.elim,
    TagKey]
  cases derive_aead_key_iv .SHA256 ae (TLSnames.CAT, .SHA256, 0) m' <;>
    cases derive_aead_key_iv .SHA256 ae (TLSnames.SAT, .SHA256, 0) m' <;> rfl

/-- **`server_init_enc` with explicit store**, at a transcript buffer `b0` of ClientHello whose
hash succeeds: the store after `server_init` is the application key schedule at `tsf` of the
handshake key schedule at `t1` of the (EC)DHE value `X^y`. -/
theorem server_init_store (hH : BertieHom G f Sg ks e) (ae : AeadAlgorithm) (zr : Bool)
    (ch : HandshakeData_T) (cr sid sn cert skey h0 sig : Bytes_T)
    (pso : Option (Bytes_T × Bytes_T)) (tl : Int) (X : W) (r r1 r2 : Rng) (srand : Array Int)
    (sh ee sc scv sf : HandshakeData_T) (b0 d0 : HandshakeData_T) (t1 tc tcv tsf : Tr)
    (chk shk cak sak : (Bytes_T × AeadAlgorithm) × Bytes_T) (m : TLSkeyscheduler_T)
    (hp : parse_client_hello (.SHA256, ae, .EcdsaSecp256r1Sha256, .X25519, false, zr) ch =
      .ok (cr, sid, sn, e.w X, none, none, tl))
    (hth0 : Transcript_transcript_hash_without_client_hello (Transcript_new .SHA256) ch tl =
      .ok h0)
    (htx0 : Transcript_add (Transcript_new .SHA256) ch = (.SHA256, b0))
    (hb0 : BertieDeps.hash .SHA256 b0 = .ok d0)
    (hfill : fill_bytes r (Hax.repeat_ (0 : Int) (32 : Int)) = (r1, srand))
    (hsh : server_hello (.SHA256, ae, .EcdsaSecp256r1Sha256, .X25519, false, zr) (bytes srand)
      sid (e.w (G.pub (f (e.encCoins r1)))) = .ok sh)
    (htx1 : Transcript_add (.SHA256, b0) sh = (.SHA256, e.tr t1))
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
    server_init (.SHA256, ae, .EcdsaSecp256r1Sha256, .X25519, false, zr) ch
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
        r2, appStore e (hkStore e m (G.exp X (f (e.encCoins r1))) (ks.th t1)) (ks.th tsf)) := by
  have hpc := put_client_hello_buf hH ae .EcdsaSecp256r1Sha256 .X25519 zr ch cr sid sn (e.w X)
    cert skey h0 pso tl b0 m hp hth0 htx0 d0 hb0
  obtain ⟨-, hc1, hs1, ha1⟩ := hkStore_spec hH m (G.exp X (f (e.encCoins r1))) (ks.th t1)
  have hgs := get_server_hello_store hH cr sid ae .EcdsaSecp256r1Sha256 false zr cert skey X
    (.SHA256, b0) r r1 srand sh t1 m hfill hsh htx1
  rw [hchk _ hc1, hshk _ hs1] at hgs
  have hss := get_server_signature_enc hH ae .X25519 zr cr (Hax.into srand) cert skey
    (e.sec (ks.fk (tlsHSpec ks ⟨.chs, t1, G.exp X (f (e.encCoins r1))⟩)))
    (e.sec (ks.fk (tlsHSpec ks ⟨.shs, t1, G.exp X (f (e.encCoins r1))⟩))) none (hdl .AS)
    (.SHA256, e.tr t1) ee sc tc (e.encNext r1) hee hsc htc
  rw [hsg] at hss
  obtain ⟨-, hc2, hs2, -, -⟩ :=
    appStore_spec hH (hkStore e m (G.exp X (f (e.encCoins r1))) (ks.th t1))
    _ (ks.th tsf) ha1
  have hgf := get_server_finished_store hH cr (Hax.into srand)
    (e.sec (ks.fk (tlsHSpec ks ⟨.chs, t1, G.exp X (f (e.encCoins r1))⟩))) ae .EcdsaSecp256r1Sha256
    .X25519 false zr (ks.fk (tlsHSpec ks ⟨.shs, t1, G.exp X (f (e.encCoins r1))⟩))
    (msOf ks (G.exp X (f (e.encCoins r1)))) tcv tsf sf _ ha1 hsf htsf
  rw [hcak _ hc2, hsak _ hs2] at hgf
  simp only [ServerPostClientHello, ServerPostServerHello, ServerPostCertificateVerify,
    ServerPostServerFinished, hdl, bind, Except.bind, pure, Except.pure, hcv, htcv]
    at hpc hgs hss hgf ⊢
  simp only [server_init, Algorithms_psk_mode, «.psk_mode», server_init_no_psk, hpc, hgs, hss,
    hgf]

/-! ## Client steps with explicit stores -/

/-- `put_server_finished_enc` with the store `appStore`. -/
theorem put_server_finished_store (hH : BertieHom G f Sg ks e) (cr sr cfk vd : Bytes_T)
    (ae : AeadAlgorithm) (sa : SignatureScheme) (kem : KemScheme) (pm zr : Bool)
    (si : Bytes_T × Option Bytes_T × Option PublicVerificationKey × Option Bytes_T)
    (sfk ms : Sec) (tcv tsf : Tr) (sf : HandshakeData_T) (m : TLSkeyscheduler_T)
    (hms : BertieDeps.get m (hdl .AS) = some (e.sec ms))
    (hfin : finished vd = .ok sf)
    (htx : Transcript_add (.SHA256, e.tr tcv) sf = (.SHA256, e.tr tsf)) :
    put_server_finished sf (cr, sr, (.SHA256, ae, sa, kem, pm, zr), si, hdl .AS, cfk,
        e.sec sfk, (.SHA256, e.tr tcv)) m =
      match hmac_verify .SHA256 (e.sec sfk) (e.hs (ks.th tcv)) vd with
      | .ok _ => ((do
          let cak ← derive_aead_key_iv .SHA256 ae (hdl .CAT) (appStore e m (ks.th tsf))
          let sak ← derive_aead_key_iv .SHA256 ae (hdl .SAT) (appStore e m (ks.th tsf))
          pure (duplex_cipher_state1 ae cak 0 sak 0
              (.SHA256, .EAM, e.sec (ks.ds ms "e exp master" (ks.th tsf))),
            ClientPostServerFinished cr sr (.SHA256, ae, sa, kem, pm, zr) si (hdl .AS) cfk
              (.SHA256, e.tr tsf))), appStore e m (ks.th tsf))
      | .error err => (.error err, m) := by
  obtain ⟨h1, -, -, hea, -⟩ := appStore_spec hH m ms (ks.th tsf) hms
  set m' := appStore e m (ks.th tsf)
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

/-- **The client step on the server flight, with explicit store and both outcomes.** At a flight
of EncryptedExtensions, the Certificate of a certificate with key `e.vk vk`, the CertificateVerify
of `e.sig σ` and the Finished of `e.sec sfv`: when `Sg` verifies `σ` and `sfv` is the server
Finished value of the specification, `client_finish` returns the client Finished, the cipher
state and the client state, with the store `appStore` at `tsf` extended by the resumption master
secret at `tcf`; otherwise it returns an error. -/
theorem client_finish_store (hH : BertieHom G f Sg ks e) (hinj : Function.Injective e.sec)
    (ae : AeadAlgorithm) (kem : KemScheme)
    (zr : Bool) (cr sr cert : Bytes_T)
    (si : Bytes_T × Option Bytes_T × Option PublicVerificationKey × Option Bytes_T)
    (cfk sfk ms sfv : Sec) (tx : HashAlgorithm × HandshakeData_T)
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
    (htcv : Transcript_add (.SHA256, e.tr tc) scv = (.SHA256, e.tr tcv))
    (hsf : finished (e.sec sfv) = .ok sf)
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
    (Sg.verify vk tc σ = true ∧ sfv = ks.hmac sfk (ks.th tcv) →
      client_finish payload
          (cr, sr, (.SHA256, ae, .EcdsaSecp256r1Sha256, kem, false, zr), si, hdl .AS, e.sec cfk,
            e.sec sfk, tx) m =
        (.ok (cf, duplex_cipher_state1 ae cak 0 sak 0
            (.SHA256, .EAM, e.sec (ks.ds ms "e exp master" (ks.th tsf))),
          ClientPostClientFinished cr sr (.SHA256, ae, .EcdsaSecp256r1Sha256, kem, false, zr)
            (ServerPubInfo si.1 (some cert) (some (e.vk vk)) si.2.2.2) (hdl .RM)
            (.SHA256, e.tr tcf)),
          (HashMap_insert (appStore e m (ks.th tsf)) (hdl .RM)
            (e.sec (ks.ds ms "res master" (ks.th tcf)))).2)) ∧
    (¬ (Sg.verify vk tc σ = true ∧ sfv = ks.hmac sfk (ks.th tcv)) →
      ∃ r m', client_finish payload
          (cr, sr, (.SHA256, ae, .EcdsaSecp256r1Sha256, kem, false, zr), si, hdl .AS, e.sec cfk,
            e.sec sfk, tx) m = (.error r, m')) := by
  have hps := put_server_signature_enc hH ae kem zr cr sr (e.sec cfk) (e.sec sfk) cert
    (e.sig σ) si (hdl .AS) tx ee sc scv u (e.vk vk) tc hpe hsc hk htc hcv
  have hpf := put_server_finished_store hH cr sr (e.sec cfk) (e.sec sfv) ae
    .EcdsaSecp256r1Sha256 kem false zr (ServerPubInfo si.1 (some cert) (some (e.vk vk)) si.2.2.2)
    sfk ms tcv tsf sf m hms hsf htsf
  obtain ⟨-, hca, hsa, -, has⟩ := appStore_spec hH m ms (ks.th tsf) hms
  refine ⟨fun ⟨hver, hsfv⟩ => ?_, fun hn => ?_⟩
  · subst hsfv
    rw [hH.verify_ok vk tc σ hver] at hps
    rw [hH.hmac_verify_ok, hcak _ hca, hsak _ hsa] at hpf
    have hgc := get_client_finished_enc hH cr sr ae .EcdsaSecp256r1Sha256 kem false zr
      (ServerPubInfo si.1 (some cert) (some (e.vk vk)) si.2.2.2) cfk ms tsf tcf cf
      (appStore e m (ks.th tsf)) has hcf htcf
    simp only [ClientPostCertificateVerify, ClientPostServerFinished, hdl, bind, Except.bind,
      pure, Except.pure] at hps hpf hgc ⊢
    simp only [client_finish, algs_post_server_hello, «ClientPostServerHello.2»,
      Algorithms_psk_mode, «.psk_mode», h4, hps, htcv, hpf, hgc]
  · by_cases hver : Sg.verify vk tc σ = true
    · have hsfv : sfv ≠ ks.hmac sfk (ks.th tcv) := fun h => hn ⟨hver, h⟩
      rw [hH.verify_ok vk tc σ hver] at hps
      cases hx : hmac_verify .SHA256 (e.sec sfk) (e.hs (ks.th tcv)) (e.sec sfv) with
      | ok _ =>
        exfalso
        have hb := hH.hmac_verify sfk (ks.th tcv) (e.sec sfv)
        simp only [hx, Except.toBool] at hb
        grind
      | error r =>
        simp only [hx] at hpf
        refine ⟨r, m, ?_⟩
        simp only [ClientPostCertificateVerify, hdl] at hps hpf
        simp only [client_finish, algs_post_server_hello, «ClientPostServerHello.2»,
          Algorithms_psk_mode, «.psk_mode», h4, hps, htcv, hpf]
    · cases hx : BertieDeps.verify .EcdsaSecp256r1Sha256 (e.vk vk)
          (tlsCVContent (e.hs (ks.th tc))) (e.sig σ) with
      | ok _ =>
        exfalso
        have hb := hH.verify vk tc σ
        simp only [hx, Except.toBool] at hb
        exact hver hb.symm
      | error r =>
        simp only [hx] at hps
        refine ⟨r, m, ?_⟩
        simp only [client_finish, algs_post_server_hello, «ClientPostServerHello.2»,
          Algorithms_psk_mode, «.psk_mode», h4, hps]

end Stores

/-! ## The data of the extracted scheme -/

/-- The session, the client and the server of a free transcript. -/
def trCtx {W VK Sig Sec : Type} : TrF W VK Sig Sec → SessionId × PartyId × PartyId
  | .init sid c s _ _ => (sid, c, s)
  | .cert t _ => trCtx t
  | .cv t _ => trCtx t
  | .sf t _ => trCtx t
  | .cf t _ => trCtx t

section Sim

variable {S Sc W VK SK Sig Sec Hs Rng C : Type} [Field Sc] [Inhabited Rng] [Fintype C]
  [Nonempty C] {G : DHGroup Sc W} {f : S → Sc} {Sg : PSigScheme (TrF W VK Sig Sec) VK SK Sig}
  {ks : TlsKS W (TrF W VK Sig Sec) Hs Sec}
  {e : BertieEnc S W (TrF W VK Sig Sec) Hs VK SK Sig Sec Rng C}
  {E : BertieSess S W VK Sig Sec Rng C}

/-- The server state of the extracted scheme at the reduced server state `(tsf, Z)` of the model:
Bertie's state after the server Finished with the randoms of the session, the client finished
key and the transcript `tsf`, and the store of the key schedules of `Z` at `tsf`. -/
def bertieEncS (ks : TlsKS W (TrF W VK Sig Sec) Hs Sec)
    (e : BertieEnc S W (TrF W VK Sig Sec) Hs VK SK Sig Sec Rng C)
    (E : BertieSess S W VK Sig Sec Rng C) (ss : TrF W VK Sig Sec × W) : BSs :=
  (ServerPostServerFinished (bytes (E.crand (trCtx ss.1).1 (trCtx ss.1).2.1 (trCtx ss.1).2.2))
      (Hax.into (E.srand (trCtx ss.1).1 (trCtx ss.1).2.2)) (bAlgs E.ae E.zr) (hdl .AS)
      (e.sec (ks.fk (tlsHSpec ks ⟨.chs, ss.1.helloPart, ss.2⟩))) (.SHA256, e.tr ss.1),
    appStore e (hkStore e E.ks0 ss.2 (ks.th ss.1.helloPart)) (ks.th ss.1))

/-- **The data hypotheses of the extracted scheme**: the decoders invert the encodings, the
key schedule's ClientHello...ServerHello prefix is that of free transcripts, the RNG states
yield the randoms and coins of the session, Bertie's formatters succeed on the encodings, its
parsers return the fields, its message buffers are the encodings of the free transcripts, the
flight splits into its messages, and the record keys of a stored secret are derived. -/
structure BertieData (G : DHGroup Sc W) (f : S → Sc) (ks : TlsKS W (TrF W VK Sig Sec) Hs Sec)
    (e : BertieEnc S W (TrF W VK Sig Sec) Hs VK SK Sig Sec Rng C)
    (E : BertieSess S W VK Sig Sec Rng C) : Prop where
  /-- The decoder of shares at the coins `x` inverts the encoding of the share of `f x`. -/
  decW : ∀ x, E.decW x (e.w (G.pub (f x))) = G.pub (f x)
  /-- The decoder of signatures. -/
  decSig : ∀ σ, E.decSig (e.sig σ) = σ
  /-- The decoder of stage values. -/
  decSec : ∀ v, E.decSec (e.sec v) = v
  /-- The ClientHello...ServerHello prefix. -/
  hello : ∀ t, ks.hello t = t.helloPart
  /-- The client's RNG state yields the client random and the coins. -/
  rngC : ∀ sid c s x, ∃ r1,
    fill_bytes (E.rngC sid c s x) (Hax.repeat_ (0 : Int) (32 : Int)) = (r1, E.crand sid c s) ∧
      e.kgCoins r1 = x
  /-- The server's RNG state yields the server random, the coins and the signing coins. -/
  rngS : ∀ sid c s y k, ∃ r1,
    fill_bytes (E.rngS sid c s y k) (Hax.repeat_ (0 : Int) (32 : Int)) = (r1, E.srand sid s) ∧
      e.encCoins r1 = y ∧ e.encNext r1 = e.sgRng k
  /-- ClientHello: formatted, parsed without ticket and binder, hashed, and with ServerHello
  the encoding of the first transcript. -/
  ch : ∀ sid c s (X : W), ∃ ch tl h0 d0,
    client_hello (bAlgs E.ae E.zr) (bytes (E.crand sid c s)) (e.w X) (E.sn s) none =
        .ok (ch, tl) ∧
      parse_client_hello (bAlgs E.ae E.zr) ch =
        .ok (bytes (E.crand sid c s), E.lsid, E.sn s, e.w X, none, none, tl) ∧
      Transcript_transcript_hash_without_client_hello (Transcript_new .SHA256) ch tl = .ok h0 ∧
      BertieDeps.hash .SHA256 (Transcript_add (Transcript_new .SHA256) ch).2 = .ok d0 ∧
      ∀ Y sh, server_hello (bAlgs E.ae E.zr) (bytes (E.srand sid s)) E.lsid (e.w Y) = .ok sh →
        Transcript_add (Transcript_add (Transcript_new .SHA256) ch) sh =
          (.SHA256, e.tr (.init sid c s X Y))
  /-- ServerHello is formatted. -/
  sh : ∀ sid s (Y : W), ∃ sh,
    server_hello (bAlgs E.ae E.zr) (bytes (E.srand sid s)) E.lsid (e.w Y) = .ok sh
  /-- EncryptedExtensions is formatted and parsed. -/
  ee : ∃ ee, encrypted_extensions (bAlgs E.ae E.zr) = .ok ee ∧
    parse_encrypted_extensions (bAlgs E.ae E.zr) ee = .ok ()
  /-- The Certificate of a verification key is formatted. -/
  sc : ∀ vk, ∃ sc, server_certificate (bAlgs E.ae E.zr) (E.cert vk) = .ok sc
  /-- The certificate of a verification key carries its encoding. -/
  certKey : ∀ vk, CertKey (E.cert vk) (e.vk vk)
  /-- EncryptedExtensions and Certificate extend the transcript encoding. -/
  trCert : ∀ t vk ee sc, encrypted_extensions (bAlgs E.ae E.zr) = .ok ee →
    server_certificate (bAlgs E.ae E.zr) (E.cert vk) = .ok sc →
    Transcript_add (Transcript_add (.SHA256, e.tr t) ee) sc = (.SHA256, e.tr (.cert t vk))
  /-- CertificateVerify is formatted. -/
  cv : ∀ σ, ∃ scv, certificate_verify (bAlgs E.ae E.zr) (e.sig σ) = .ok scv
  /-- CertificateVerify extends the transcript encoding. -/
  trCV : ∀ t σ scv, certificate_verify (bAlgs E.ae E.zr) (e.sig σ) = .ok scv →
    Transcript_add (.SHA256, e.tr t) scv = (.SHA256, e.tr (.cv t σ))
  /-- Finished is formatted. -/
  fin : ∀ v, ∃ f, finished (e.sec v) = .ok f
  /-- The server Finished extends the transcript encoding. -/
  trSF : ∀ t v f, finished (e.sec v) = .ok f →
    Transcript_add (.SHA256, e.tr t) f = (.SHA256, e.tr (.sf t v))
  /-- The client Finished extends the transcript encoding. -/
  trCF : ∀ t v f, finished (e.sec v) = .ok f →
    Transcript_add (.SHA256, e.tr t) f = (.SHA256, e.tr (.cf t v))
  /-- The flight splits into its four formatted messages. -/
  split : ∀ vk σ v ee sc scv f, encrypted_extensions (bAlgs E.ae E.zr) = .ok ee →
    server_certificate (bAlgs E.ae E.zr) (E.cert vk) = .ok sc →
    certificate_verify (bAlgs E.ae E.zr) (e.sig σ) = .ok scv → finished (e.sec v) = .ok f →
    HandshakeData_to_four
      (HandshakeData_concat (HandshakeData_concat (HandshakeData_concat ee sc) scv) f) =
      .ok (ee, sc, scv, f)
  /-- The record keys of a stored secret are derived. -/
  kiv : ∀ s : Sec, ∃ kv, ∀ m n, BertieDeps.get m (hdl n) = some (e.sec s) →
    derive_aead_key_iv .SHA256 E.ae (hdl n) m = .ok kv

/-- **The server step at the coins `k` of a signature `σ`.** When Bertie's signature on the
coins `k` is the encoding of `σ`, `bSRespond` returns the flight of the model and the server
state `bertieEncS` of the model's reduced state. -/
theorem bSRespond_eq (hH : BertieHom G f Sg ks e) (hD : BertieData G f ks e E) (sid : SessionId)
    (c s : PartyId) (y : S) (sk : SK) (vk : VK) (X : W) (k : C) (σ : Sig)
    (hσ : (BertieDeps.sign .EcdsaSecp256r1Sha256 (e.sk sk)
      (tlsCVContent (e.hs (ks.th (.cert (.init sid c s X (G.pub (f y))) vk)))) (e.sgRng k)).1 =
        .ok (e.sig σ)) :
    bSRespond e E sid c s y sk vk X k =
      some ((G.pub (f y), vk, σ,
          tlsHSpecBertie ks ⟨.sfin, .cv (.cert (.init sid c s X (G.pub (f y))) vk) σ,
            G.exp X (f y)⟩),
        bertieEncS ks e E (.sf (.cv (.cert (.init sid c s X (G.pub (f y))) vk) σ)
          (tlsHSpecBertie ks ⟨.sfin, .cv (.cert (.init sid c s X (G.pub (f y))) vk) σ,
            G.exp X (f y)⟩), G.exp X (f y))) := by
  obtain ⟨ch, tl, h0, d0, hch, hp, hth0, hb0, htr1⟩ := hD.ch sid c s X
  obtain ⟨r1, hfill, hy, hk⟩ := hD.rngS sid c s y k
  subst hy
  obtain ⟨sh, hsh⟩ := hD.sh sid s (G.pub (f (e.encCoins r1)))
  obtain ⟨ee, hee, -⟩ := hD.ee
  obtain ⟨sc, hsc⟩ := hD.sc vk
  obtain ⟨scv, hcv⟩ := hD.cv σ
  have hv : tlsHSpecBertie ks
      ⟨.sfin, .cv (.cert (.init sid c s X (G.pub (f (e.encCoins r1)))) vk) σ,
        G.exp X (f (e.encCoins r1))⟩ = ks.hmac (ks.fk (tlsHSpec ks
        ⟨.shs, .init sid c s X (G.pub (f (e.encCoins r1))), G.exp X (f (e.encCoins r1))⟩))
        (ks.th (.cv (.cert (.init sid c s X (G.pub (f (e.encCoins r1)))) vk) σ)) := by
    simp [tlsHSpecBertie, tlsHSpec, hD.hello, TrF.helloPart]
  rw [hv]
  obtain ⟨sf, hsf⟩ := hD.fin (ks.hmac (ks.fk (tlsHSpec ks
    ⟨.shs, .init sid c s X (G.pub (f (e.encCoins r1))), G.exp X (f (e.encCoins r1))⟩))
    (ks.th (.cv (.cert (.init sid c s X (G.pub (f (e.encCoins r1)))) vk) σ)))
  obtain ⟨chk, hchk⟩ := hD.kiv (tlsHSpec ks
    ⟨.chs, .init sid c s X (G.pub (f (e.encCoins r1))), G.exp X (f (e.encCoins r1))⟩)
  obtain ⟨shk, hshk⟩ := hD.kiv (tlsHSpec ks
    ⟨.shs, .init sid c s X (G.pub (f (e.encCoins r1))), G.exp X (f (e.encCoins r1))⟩)
  obtain ⟨cak, hcak⟩ := hD.kiv (ks.ds (msOf ks (G.exp X (f (e.encCoins r1)))) "c ap traffic"
    (ks.th (.sf (.cv (.cert (.init sid c s X (G.pub (f (e.encCoins r1)))) vk) σ) (ks.hmac (ks.fk
      (tlsHSpec ks
        ⟨.shs, .init sid c s X (G.pub (f (e.encCoins r1))), G.exp X (f (e.encCoins r1))⟩))
      (ks.th (.cv (.cert (.init sid c s X (G.pub (f (e.encCoins r1)))) vk) σ))))))
  obtain ⟨sak, hsak⟩ := hD.kiv (ks.ds (msOf ks (G.exp X (f (e.encCoins r1)))) "s ap traffic"
    (ks.th (.sf (.cv (.cert (.init sid c s X (G.pub (f (e.encCoins r1)))) vk) σ) (ks.hmac (ks.fk
      (tlsHSpec ks
        ⟨.shs, .init sid c s X (G.pub (f (e.encCoins r1))), G.exp X (f (e.encCoins r1))⟩))
      (ks.th (.cv (.cert (.init sid c s X (G.pub (f (e.encCoins r1)))) vk) σ))))))
  have htx0 : Transcript_add (Transcript_new .SHA256) ch =
      (.SHA256, (Transcript_add (Transcript_new .SHA256) ch).2) := rfl
  have hsi := server_init_store hH E.ae E.zr ch (bytes (E.crand sid c s)) E.lsid (E.sn s)
    (E.cert vk) (e.sk sk) h0 (e.sig σ) none tl X (E.rngS sid c s (e.encCoins r1) k) r1
    (BertieDeps.sign .EcdsaSecp256r1Sha256 (e.sk sk)
      (tlsCVContent (e.hs (ks.th (.cert (.init sid c s X (G.pub (f (e.encCoins r1)))) vk))))
      (e.sgRng k)).2 (E.srand sid s) sh ee sc scv sf _ d0 _ _ _ _ chk shk cak sak E.ks0 hp hth0
    htx0 hb0 hfill hsh (by rw [← htx0]; exact htr1 _ _ hsh) (fun m0 h => hchk m0 _ h)
    (fun m0 h => hshk m0 _ h) hee hsc (hD.trCert _ _ _ _ hee hsc)
    (by rw [hk]; exact Prod.ext hσ rfl) hcv (hD.trCV _ _ _ hcv) hsf (hD.trSF _ _ _ hsf)
    (fun m0 h => hcak m0 _ h) (fun m0 h => hsak m0 _ h)
  simp only [bSRespond, bChBytes, hch, Except.map, hsi, bDecFlight,
    parse_server_hello_of_server_hello _ _ _ _ _ hsh, hD.split _ _ _ _ _ _ _ hee hsc hcv hsf,
    bertieEncS, trCtx, TrF.helloPart]
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure,
    parse_certificate_verify_of_certificate_verify _ _ _ hcv, parse_finished_of_finished _ _ hsf,
    hD.decW, hD.decSig, hD.decSec]

/-- **The server step of the extracted scheme** is the server step of the reduced model at the
encoding `bertieEncS`: the signing coins drawn uniformly give Bertie's signature with the
distribution of `Sg`. -/
theorem bertieHs_sRespond [DecidableEq Sec] (hH : BertieHom G f Sg ks e)
    (hD : BertieData G f ks e E) (sid : SessionId) (c s : PartyId) (y : S) (sk : SK) (vk : VK)
    (X : W) :
    (bertieHs e E (tlsHSpecBertie ks) Sg).sRespond sid c s y sk vk X =
      ((tlsHsOfR ((tlsDHAlg G Sg trsFree).comap f) (tlsHSpecBertie ks)).sRespond
        sid c s y sk vk X).map (Option.map (Prod.map id (bertieEncS ks e E))) := by
  have hg := hH.sign sk (.cert (.init sid c s X (G.pub (f y))) vk)
  have hk : ∀ k, bSRespond e E sid c s y sk vk X k =
      ((BertieDeps.sign .EcdsaSecp256r1Sha256 (e.sk sk)
        (tlsCVContent (e.hs (ks.th (.cert (.init sid c s X (G.pub (f y))) vk))))
          (e.sgRng k)).1.toOption
        ).bind fun b => some ((G.pub (f y), vk, E.decSig b,
          tlsHSpecBertie ks ⟨.sfin, .cv (.cert (.init sid c s X (G.pub (f y))) vk) (E.decSig b),
            G.exp X (f y)⟩),
          bertieEncS ks e E (.sf (.cv (.cert (.init sid c s X (G.pub (f y))) vk) (E.decSig b))
            (tlsHSpecBertie ks ⟨.sfin, .cv (.cert (.init sid c s X (G.pub (f y))) vk) (E.decSig b),
              G.exp X (f y)⟩), G.exp X (f y))) := by
    intro k
    have hmem : (BertieDeps.sign .EcdsaSecp256r1Sha256 (e.sk sk)
        (tlsCVContent (e.hs (ks.th (.cert (.init sid c s X (G.pub (f y))) vk))))
          (e.sgRng k)).1.toOption
        ∈ ((Sg.sign sk (.cert (.init sid c s X (G.pub (f y))) vk)).map
          (fun σ => some (e.sig σ))).support := by
      rw [← hg]
      exact (PMF.mem_support_map_iff _ _ _).2 ⟨k, by simp, rfl⟩
    obtain ⟨σ, -, hσ⟩ := (PMF.mem_support_map_iff _ _ _).1 hmem
    have hσ' : (BertieDeps.sign .EcdsaSecp256r1Sha256 (e.sk sk)
        (tlsCVContent (e.hs (ks.th (.cert (.init sid c s X (G.pub (f y))) vk)))) (e.sgRng k)).1 =
          .ok (e.sig σ) := by
      revert hσ
      cases (BertieDeps.sign .EcdsaSecp256r1Sha256 (e.sk sk)
        (tlsCVContent (e.hs (ks.th (.cert (.init sid c s X (G.pub (f y))) vk)))) (e.sgRng k)).1 <;>
        simp [Except.toOption, eq_comm]
    rw [bSRespond_eq hH hD sid c s y sk vk X k σ hσ', ← hσ]
    simp only [Option.bind_some, hD.decSig]
  have h2 := congrArg (PMF.map fun o : Option Bytes_T => o.bind fun b =>
    some ((G.pub (f y), vk, E.decSig b,
      tlsHSpecBertie ks ⟨.sfin, .cv (.cert (.init sid c s X (G.pub (f y))) vk) (E.decSig b),
        G.exp X (f y)⟩),
      bertieEncS ks e E (.sf (.cv (.cert (.init sid c s X (G.pub (f y))) vk) (E.decSig b))
        (tlsHSpecBertie ks ⟨.sfin, .cv (.cert (.init sid c s X (G.pub (f y))) vk) (E.decSig b),
          G.exp X (f y)⟩), G.exp X (f y)))) hg
  rw [PMF.map_comp, PMF.map_comp] at h2
  simp only [bertieHs, tlsHsOfR, TLSAlg.comap, Function.comp_apply, trsFree, PMF.map_comp]
  rw [show bSRespond e E sid c s y sk vk X = _ from funext hk]
  refine h2.trans ?_
  congr 1
  funext σ
  simp only [Function.comp_apply, Option.bind_some, hD.decSig, Option.map_some]
  rfl

omit [Fintype C] [Nonempty C] in
/-- The encoding of stage values is injective. -/
theorem BertieData.sec_injective (hD : BertieData G f ks e E) : Function.Injective e.sec :=
  fun a b h => by rw [← hD.decSec a, h, hD.decSec]

/-- **The server's completion of the extracted scheme** at the encoding `bertieEncS` of a
reduced model state is the completion of the reduced model. -/
theorem bertieHs_sFinish [DecidableEq Sec] (hH : BertieHom G f Sg ks e) (hD : BertieData G f ks e E)
    (ss : TrF W VK Sig Sec × W) (cf : Sec) :
    (bertieHs e E (tlsHSpecBertie ks) Sg).sFinish (bertieEncS ks e E ss) cf =
      (tlsHsOfR ((tlsDHAlg G Sg trsFree).comap f) (tlsHSpecBertie ks)).sFinish ss cf := by
  obtain ⟨tsf, Z⟩ := ss
  obtain ⟨-, -, -, ha⟩ := hkStore_spec hH E.ks0 Z (ks.th tsf.helloPart)
  obtain ⟨-, hca, hsa, hea, has⟩ := appStore_spec hH _ (msOf ks Z) (ks.th tsf) ha
  obtain ⟨cfm, hcfm⟩ := hD.fin cf
  have hsf := server_finish_enc hH cfm
    (bytes (E.crand (trCtx tsf).1 (trCtx tsf).2.1 (trCtx tsf).2.2))
    (Hax.into (E.srand (trCtx tsf).1 (trCtx tsf).2.2)) (bAlgs E.ae E.zr) rfl
    (ks.fk (tlsHSpec ks ⟨.chs, tsf.helloPart, Z⟩)) (msOf ks Z) tsf (.cf tsf cf) (e.sec cf) _
    (parse_finished_of_finished _ _ hcfm) (hD.trCF _ _ _ hcfm) has
  have hcf : tlsHSpecBertie ks ⟨.cfin, tsf, Z⟩ =
      ks.hmac (ks.fk (tlsHSpec ks ⟨.chs, tsf.helloPart, Z⟩)) (ks.th tsf) := by
    simp [tlsHSpecBertie, tlsHSpec, hD.hello]
  simp only [bertieHs, bSFinish, hcfm, bertieEncS, ServerPostServerFinished] at hsf ⊢
  rw [hsf]
  simp only [tlsHsOfR, hcf]
  by_cases hc : cf = ks.hmac (ks.fk (tlsHSpec ks ⟨.chs, tsf.helloPart, Z⟩)) (ks.th tsf)
  · subst hc
    rw [hH.hmac_verify_ok]
    simp only [storeKey, hH.get_insert, hca, hsa, hea, ite_true]
    simp [tlsKeys, tlsHSpecBertie, tlsHSpec, TLSAlg.comap, trsFree, hD.decSec, hdl]
  · cases hx : hmac_verify .SHA256 (e.sec (ks.fk (tlsHSpec ks ⟨.chs, tsf.helloPart, Z⟩)))
        (e.hs (ks.th tsf)) (e.sec cf) with
    | ok _ =>
      exfalso
      have hb := hH.hmac_verify (ks.fk (tlsHSpec ks ⟨.chs, tsf.helloPart, Z⟩)) (ks.th tsf)
        (e.sec cf)
      simp only [hx, Except.toBool] at hb
      exact hc (hD.sec_injective (of_decide_eq_true hb.symm))
    | error r => simp [hc]

/-- **The client's completion of the extracted scheme** at the client state `bertieEncC` of a
model client state is the completion of the model. -/
theorem bertieHs_cFinish [DecidableEq Sec] (hH : BertieHom G f Sg ks e) (hD : BertieData G f ks e E)
    (cs : SessionId × PartyId × PartyId × S) (vk : VK) (Y : W) (σ : Sig) (sf : Sec) :
    (bertieHs e E (tlsHSpecBertie ks) Sg).cFinish (bertieEncC E cs) vk Y σ sf =
      (tlsHsOfR ((tlsDHAlg G Sg trsFree).comap f) (tlsHSpecBertie ks)).cFinish cs vk Y σ sf := by
  obtain ⟨sid, c, s, x⟩ := cs
  obtain ⟨r1, hfill, hkx⟩ := hD.rngC sid c s x
  obtain ⟨ch, tl, -, -, hch, -, -, -, htr1⟩ := hD.ch sid c s (G.pub (f x))
  have hi := client_init_enc hH E.ae .EcdsaSecp256r1Sha256 E.zr (E.sn s) (E.rngC sid c s x) r1
    (E.crand sid c s) E.ks0 ch tl hfill (by rw [hkx]; exact hch)
  rw [hkx] at hi
  obtain ⟨sh, hsh⟩ := hD.sh sid s Y
  obtain ⟨ee, hee, hpe⟩ := hD.ee
  obtain ⟨sc, hsc⟩ := hD.sc vk
  obtain ⟨scv, hcv⟩ := hD.cv σ
  obtain ⟨sfm, hsfm⟩ := hD.fin sf
  obtain ⟨m1, hcsp, hc1, hs1, ha1⟩ := client_set_params_enc' hH sh (Hax.into (E.crand sid c s))
    (bytes (E.srand sid s)) E.lsid E.ae .EcdsaSecp256r1Sha256 false E.zr
    (ServerPubInfo (E.sn s) none none none) x Y (Transcript_add (Transcript_new .SHA256) ch)
    (.init sid c s (G.pub (f x)) Y) E.ks0 hsh (htr1 Y sh hsh)
  obtain ⟨chk, hchk⟩ := hD.kiv (tlsHSpec ks ⟨.chs, .init sid c s (G.pub (f x)) Y, G.exp Y (f x)⟩)
  obtain ⟨shk, hshk⟩ := hD.kiv (tlsHSpec ks ⟨.shs, .init sid c s (G.pub (f x)) Y, G.exp Y (f x)⟩)
  rw [hchk _ _ hc1, hshk _ _ hs1] at hcsp
  obtain ⟨cfm, hcfm⟩ := hD.fin (ks.hmac (ks.fk (tlsHSpec ks ⟨.chs, .init sid c s (G.pub (f x)) Y,
    G.exp Y (f x)⟩)) (ks.th (.sf (.cv (.cert (.init sid c s (G.pub (f x)) Y) vk) σ) sf)))
  obtain ⟨cak, hcak⟩ := hD.kiv (ks.ds (msOf ks (G.exp Y (f x))) "c ap traffic"
    (ks.th (.sf (.cv (.cert (.init sid c s (G.pub (f x)) Y) vk) σ) sf)))
  obtain ⟨sak, hsak⟩ := hD.kiv (ks.ds (msOf ks (G.exp Y (f x))) "s ap traffic"
    (ks.th (.sf (.cv (.cert (.init sid c s (G.pub (f x)) Y) vk) σ) sf)))
  have hcfs := client_finish_store hH hD.sec_injective E.ae .X25519 E.zr
    (Hax.into (E.crand sid c s)) (bytes (E.srand sid s)) (E.cert vk)
    (ServerPubInfo (E.sn s) none none none)
    (ks.fk (tlsHSpec ks ⟨.chs, .init sid c s (G.pub (f x)) Y, G.exp Y (f x)⟩))
    (ks.fk (tlsHSpec ks ⟨.shs, .init sid c s (G.pub (f x)) Y, G.exp Y (f x)⟩))
    (msOf ks (G.exp Y (f x))) sf
    (.SHA256, e.tr (.init sid c s (G.pub (f x)) Y))
    (HandshakeData_concat (HandshakeData_concat (HandshakeData_concat ee sc) scv) sfm)
    ee sc scv sfm cfm () vk σ _ _ _ (.cf (.sf (.cv (.cert (.init sid c s (G.pub (f x)) Y) vk) σ) sf)
      (ks.hmac (ks.fk (tlsHSpec ks ⟨.chs, .init sid c s (G.pub (f x)) Y, G.exp Y (f x)⟩))
        (ks.th (.sf (.cv (.cert (.init sid c s (G.pub (f x)) Y) vk) σ) sf))))
    cak sak m1 (hD.split _ _ _ _ _ _ _ hee hsc hcv hsfm) hpe hsc (hD.certKey vk)
    (hD.trCert _ _ _ _ hee hsc) hcv (hD.trCV _ _ _ hcv) hsfm (hD.trSF _ _ _ hsfm) ha1
    (fun m0 h => hcak m0 _ h) (fun m0 h => hsak m0 _ h) hcfm (hD.trCF _ _ _ hcfm)
  have hfl : bFlight e E vk σ sf =
      .ok (HandshakeData_concat (HandshakeData_concat (HandshakeData_concat ee sc) scv) sfm) := by
    simp only [bFlight, hee, hsc, hcv, hsfm]
    rfl
  have hsfin : tlsHSpecBertie ks
      ⟨.sfin, .cv (.cert (.init sid c s (G.pub (f x)) Y) vk) σ, G.exp Y (f x)⟩
      = ks.hmac (ks.fk (tlsHSpec ks ⟨.shs, .init sid c s (G.pub (f x)) Y, G.exp Y (f x)⟩))
        (ks.th (.cv (.cert (.init sid c s (G.pub (f x)) Y) vk) σ)) := by
    simp [tlsHSpecBertie, tlsHSpec, hD.hello, TrF.helloPart]
  simp only [bertieHs, bertieEncC, bCHello, hi, bCFinish, hsh, hfl, ClientPostClientHello,
    ClientPostServerHello, bind, Except.bind, pure, Except.pure] at hcsp ⊢
  simp only [hcsp]
  dsimp only [tlsHsOfR, tlsHsOf, TLSAlg.comap, tlsDHAlg, trsFree, Function.comp_apply]
  simp only [hsfin]
  by_cases hc : Sg.verify vk (.cert (.init sid c s (G.pub (f x)) Y) vk) σ = true ∧
      sf = ks.hmac (ks.fk (tlsHSpec ks ⟨.shs, .init sid c s (G.pub (f x)) Y, G.exp Y (f x)⟩))
        (ks.th (.cv (.cert (.init sid c s (G.pub (f x)) Y) vk) σ))
  · rw [hcfs.1 hc, ite_eq_left_of_eq_true _ _ (eq_true hc)]
    obtain ⟨-, hca, hsa, hea, -⟩ := appStore_spec hH m1 (msOf ks (G.exp Y (f x)))
      (ks.th (.sf (.cv (.cert (.init sid c s (G.pub (f x)) Y) vk) σ) sf)) ha1
    simp only [ClientPostClientFinished, ServerPubInfo, parse_finished_of_finished _ _ hcfm,
      storeKey, hH.get_insert, hca, hsa, hea]
    simp [tlsKeys, tlsHSpecBertie, tlsHSpec, hD.decSec, hD.hello, TrF.helloPart, hdl]
  · obtain ⟨r, m', hr⟩ := hcfs.2 hc
    rw [hr, ite_eq_right_of_eq_false _ _ (eq_false hc)]

/-- **The extracted Bertie handshake simulates the model.** Under the hom record `BertieHom` and
the data hypotheses `BertieData`, the extracted scheme simulates the reduced model scheme of
TLS 1.3 over `G` and `Sg` with the coin map `f` (`TLSAlg.comap`) and the key schedule
`tlsHSpecBertie ks`, at the client states `bertieEncC` and the server states `bertieEncS`. -/
theorem bertieHs_sim [DecidableEq Sec] (hH : BertieHom G f Sg ks e) (hD : BertieData G f ks e E) :
    (bertieHs e E (tlsHSpecBertie ks) Sg).Sim
      (tlsHsOfR ((tlsDHAlg G Sg trsFree).comap f) (tlsHSpecBertie ks)) (bertieEncC E)
      (bertieEncS ks e E) where
  keyDist := rfl
  kdf := rfl
  cHello sid c s x := (bertieHs_cHello hH _ hD.decW hD.rngC
    (fun sid c s x => by
      obtain ⟨ch, tl, -, -, h, -⟩ := hD.ch sid c s (G.pub (f x))
      exact ⟨ch, tl, h⟩) sid c s x).trans rfl
  sRespond := bertieHs_sRespond hH hD
  cFinish := bertieHs_cFinish hH hD
  sFinish := bertieHs_sFinish hH hD

/-- **The extracted system is the real system.** Under the hom record `BertieHom` and the data
hypotheses `BertieData`, every environment has advantage `0` between the system of the game of
the extracted Bertie handshake and the real TLS 1.3 system over `G` and `Sg` with the coin map
`f` and the fixed key
derivation `tlsHSpecBertie ks`. -/
theorem tlsBertieSys_adv [Fintype S] [Nonempty S] [DecidableEq (TrF W VK Sig Sec)]
    [DecidableEq Sec] (hH : BertieHom G f Sg ks e) (hD : BertieData G f ks e E) {ζ : Type}
    (Z : Env (Strat ζ (TOEv W (TrF W VK Sig Sec) Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    adv ((OProt.oracle (Q := TOEv W (TrF W VK Sig Sec) Sig Sec)
        (A := TOOut W VK SK Sig Sec)).sys (tlsBertieGame e E (tlsHSpecBertie ks) Sg))
      (tlsRealOfK (fixedKDF (tlsHSpecBertie ks)) ((tlsDHAlg G Sg trsFree).comap f)) Z = 0 := by
  rw [tlsRealOfK, OProt.adv_sys, KeyedGame.advantage, tlsBertieGame,
    hsGame_sim (bertieHs_sim hH hD), ← hsGame_sim (tlsHsOf_sim_tlsHsOfR _ _), hsGame_tlsHsOf]
  simp [absDiff]

end Sim

end CatCrypt.Crypto.TLS.Bertie
