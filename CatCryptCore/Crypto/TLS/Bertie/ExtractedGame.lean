/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.HomSteps2
public import CatCryptCore.Crypto.TLS.Bertie.HsScheme

/-!
# The extracted Bertie handshake as a scheme and its game

`bertieHs H Sg e E` is the TLS 1.3 handshake scheme (`HsScheme`) whose four steps are the
extracted Bertie functions at the ciphersuite `(SHA256, ae, ECDSA-P256, X25519, no PSK, zr)`:
* `cHello`: `client_init`, on the RNG state `E.rngC sid c s x` of the session and the coins; the
  share is the KEM public key of the ClientHello;
* `sRespond`: `server_init` on the ClientHello that Bertie's formatter builds from the client
  random of the session and the delivered share, on the server database entry of the server
  (name, the certificate of the verification key, the encoded signing key) and on the RNG state
  `E.rngS sid c s y k` of the coins `y` and the signing coins `k`, drawn uniformly; the flight
  is decoded from ServerHello, CertificateVerify and Finished;
* `cFinish`: `client_set_params` on the ServerHello formatted from the server random of the
  session and the delivered share, then `client_finish` on the flight formatted from the
  certificate of the peer's registered key, the delivered signature and the delivered Finished
  value; the client accepts only when the key of the certificate in its final state is the
  peer's registered key; the session key is read from the key-schedule
  store;
* `sFinish`: `server_finish` on the formatted client Finished, the session key read from the
  store.
A step that returns `.error` is `none`. Signing keys are drawn by `Sg.keyDist` and the key
derivation queried by the adversary is `H`.

`tlsBertieGame H Sg e E` is `hsGame` of this scheme. Whenever the scheme simulates the model
scheme `tlsHsOf A H`, the system of the game and the real system `tlsRealOfK (fixedKDF H) A`
are indistinguishable to every environment (`tlsBertieSys_adv_of_sim`).

## Main definitions

* `bAlgs`, `BertieSess`: the ciphersuite and the session data of the extracted scheme.
* `bertieHs`, `tlsBertieGame`: the extracted scheme and its game.
* `bertieEncC`: the client state of the extracted scheme at a client state of the model.

## Main results

* `bertieHs_cHello`: the ClientHello step computes the model's share and the client state
  `bertieEncC`.
* `tlsBertieAccept_of_sim`, `tlsBertieSys_adv_of_sim`: the transfer from a simulation to the
  real system.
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

deriving instance DecidableEq for _root_.Bertie.PublicVerificationKey

variable [BertieDeps]

/-! ## The ciphersuite and the session data -/

/-- The ciphersuite of the extracted scheme: SHA-256, the AEAD `ae`, ECDSA-P256, X25519, no PSK
mode, and the zero-RTT flag `zr`. -/
abbrev bAlgs (ae : AeadAlgorithm) (zr : Bool) :
    HashAlgorithm × AeadAlgorithm × SignatureScheme × KemScheme × Bool × Bool :=
  (.SHA256, ae, .EcdsaSecp256r1Sha256, .X25519, false, zr)

/-- The session data of the extracted scheme over coins `S`, shares `W`, verification keys
`VK`, signatures `Sig`, stage values `Sec`, RNG states `Rng` and signing coins `C`: the
ciphersuite, the server name of a party and the certificate of a verification key, the legacy
session id of ClientHello, the client random of a session and the server random of a server in
a session, the RNG state of a client on its coins and of a server on its coins and signing
coins, the initial key-schedule store, and the decoders of shares, signatures and stage
values. -/
structure BertieSess (S W VK Sig Sec Rng C : Type) where
  /-- The AEAD of the ciphersuite. -/
  ae : AeadAlgorithm
  /-- The zero-RTT flag of the ciphersuite. -/
  zr : Bool
  /-- The server name of a party. -/
  sn : PartyId → Bytes_T
  /-- The certificate of a verification key. -/
  cert : VK → Bytes_T
  /-- The legacy session id of ClientHello. -/
  lsid : Bytes_T
  /-- The client random of the client `c` of the session `sid` with the server `s`. -/
  crand : SessionId → PartyId → PartyId → Array Int
  /-- The server random of the server `s` in the session `sid`. -/
  srand : SessionId → PartyId → Array Int
  /-- The RNG state of a client on its coins. -/
  rngC : SessionId → PartyId → PartyId → S → Rng
  /-- The RNG state of a server on its coins and its signing coins. -/
  rngS : SessionId → PartyId → PartyId → S → C → Rng
  /-- The initial key-schedule store. -/
  ks0 : TLSkeyscheduler_T
  /-- The decoder of shares, at the coins of the draw of the share. -/
  decW : S → Bytes_T → W
  /-- The decoder of signatures. -/
  decSig : Bytes_T → Sig
  /-- The decoder of stage values. -/
  decSec : Bytes_T → Sec

/-- The client state of the extracted scheme: Bertie's state after ClientHello (`none` after an
error), the key-schedule store, and the session, the client and the server. -/
abbrev BCs : Type :=
  Option ClientPostClientHello_T × TLSkeyscheduler_T × (SessionId × PartyId × PartyId)

/-- The server state of the extracted scheme: Bertie's state after the server Finished and the
key-schedule store. -/
abbrev BSs : Type := ServerPostServerFinished_T × TLSkeyscheduler_T

section Scheme

variable {S W VK SK Sig Sec Hs Rng C : Type} [Inhabited Rng] [Fintype C] [Nonempty C]

/-- The session key stored in the key-schedule store `m`: the client and server application
traffic secrets, Bertie's exporter master secret and the resumption master secret, decoded. -/
def storeKey (dec : Bytes_T → Sec) (m : TLSkeyscheduler_T) : Option (TKey Sec) := do
  let cat ← BertieDeps.get m (hdl .CAT)
  let sat ← BertieDeps.get m (hdl .SAT)
  let eam ← BertieDeps.get m (hdl .EAM)
  let rm ← BertieDeps.get m (hdl .RM)
  pure (dec cat, dec sat, dec eam, dec rm)

variable (e : BertieEnc S W (TrF W VK Sig Sec) Hs VK SK Sig Sec Rng C)
  (E : BertieSess S W VK Sig Sec Rng C)

/-- The ClientHello the server receives in the session `sid` of the client `c` with the server
`s` on the share `X`: Bertie's formatter at the client random of the session. -/
def bChBytes (sid : SessionId) (c s : PartyId) (X : W) : Except Int HandshakeData_T :=
  (client_hello (bAlgs E.ae E.zr) (bytes (E.crand sid c s)) (e.w X) (E.sn s) none).map
    Prod.fst

/-- The server flight the client receives: EncryptedExtensions, the Certificate of the
certificate of `vk`, the CertificateVerify of the signature `σ` and the Finished of `sf`, by
Bertie's formatters. -/
def bFlight (vk : VK) (σ : Sig) (sf : Sec) : Except Int HandshakeData_T := do
  let ee ← encrypted_extensions (bAlgs E.ae E.zr)
  let sc ← server_certificate (bAlgs E.ae E.zr) (E.cert vk)
  let scv ← certificate_verify (bAlgs E.ae E.zr) (e.sig σ)
  let sfm ← finished (e.sec sf)
  pure (HandshakeData_concat (HandshakeData_concat (HandshakeData_concat ee sc) scv) sfm)

/-- The server's flight decoded: the share of ServerHello (decoded at the server's coins `y`),
the verification key `vk`, the signature of CertificateVerify and the value of the server
Finished. -/
def bDecFlight (y : S) (vk : VK) (sh fl : HandshakeData_T) :
    Except Int (W × VK × Sig × Sec) := do
  let (_, ct) ← parse_server_hello (bAlgs E.ae E.zr) sh
  let (_, _, scv, sfm) ← HandshakeData_to_four fl
  let sig ← parse_certificate_verify (bAlgs E.ae E.zr) scv
  let vd ← parse_finished sfm
  pure (E.decW y ct, vk, E.decSig sig, E.decSec vd)

/-- The share of a ClientHello, decoded at the client's coins `x`; the empty share decoded on a
parse error. -/
def bChShare (x : S) (ch : HandshakeData_T) : W :=
  match parse_client_hello (bAlgs E.ae E.zr) ch with
  | .ok v => E.decW x v.2.2.2.1
  | .error _ => E.decW x #[]

/-- The client's ClientHello step: `client_init` on the RNG state of the session and the
coins. -/
def bCHello (sid : SessionId) (c s : PartyId) (x : S) : W × BCs :=
  match client_init (bAlgs E.ae E.zr) (E.sn s) none none (E.rngC sid c s x) E.ks0 with
  | (.ok (ch, _, st), _, m) => (bChShare E x ch, (some st, m, (sid, c, s)))
  | (.error _, _, m) => (E.decW x #[], (none, m, (sid, c, s)))

/-- The server's step on the client share `X`: `server_init` on the formatted ClientHello and
the database entry of the server on the RNG state of the coins and the signing coins; the
decoded flight and the server state. -/
def bSRespond (sid : SessionId) (c s : PartyId) (y : S) (sk : SK) (vk : VK) (X : W) (k : C) :
    Option ((W × VK × Sig × Sec) × BSs) :=
  match bChBytes e E sid c s X with
  | .ok ch =>
    match server_init (bAlgs E.ae E.zr) ch (E.sn s, E.cert vk, e.sk sk, none)
        (E.rngS sid c s y k) E.ks0 with
    | (.ok (sh, fl, _, _, _, st), _, m) =>
      match bDecFlight E y vk sh fl with
      | .ok f => some (f, (st, m))
      | .error _ => none
    | (.error _, _, _) => none
  | .error _ => none

/-- The client's step on the server flight `(Y, σ, sf)` and the peer's registered key `vk`:
`client_set_params` on the formatted ServerHello, `client_finish` on the formatted flight, the
key of the certificate pinned to `e.vk vk`; the decoded client Finished value and the session
key of the store. -/
def bCFinish (cs : BCs) (vk : VK) (Y : W) (σ : Sig) (sf : Sec) : Option (Sec × TKey Sec) :=
  match cs with
  | (some st, m, (sid, _, s)) =>
    match server_hello (bAlgs E.ae E.zr) (bytes (E.srand sid s)) E.lsid (e.w Y),
        bFlight e E vk σ sf with
    | .ok sh, .ok fl =>
      match client_set_params sh st m with
      | (.ok (_, st1), m1) =>
        match client_finish fl st1 m1 with
        | (.ok (cf, _, st2), m2) =>
          if st2.2.2.2.1.2.2.1 = some (e.vk vk) then
            match parse_finished cf, storeKey E.decSec m2 with
            | .ok vd, some key => some (E.decSec vd, key)
            | _, _ => none
          else none
        | (.error _, _) => none
      | (.error _, _) => none
    | _, _ => none
  | (none, _, _) => none

/-- The server's step on the client Finished value `cf`: `server_finish` on the formatted
Finished; the session key of the store. -/
def bSFinish (ss : BSs) (cf : Sec) : Option (TKey Sec) :=
  match finished (e.sec cf) with
  | .ok cfm =>
    match server_finish cfm ss.1 ss.2 with
    | (.ok _, m) => storeKey E.decSec m
    | (.error _, _) => none
  | .error _ => none

/-- **The extracted Bertie handshake as a scheme**, with the key derivation `H` queried by the
adversary and the signing keys of `Sg`; the steps are `bCHello`, `bSRespond` (on uniform
signing coins), `bCFinish` and `bSFinish`. -/
noncomputable def bertieHs (H : TInp (TrF W VK Sig Sec) W → Sec)
    (Sg : PSigScheme (TrF W VK Sig Sec) VK SK Sig) :
    HsScheme S W (TrF W VK Sig Sec) VK SK Sig Sec BCs BSs where
  keyDist := Sg.keyDist
  kdf := H
  cHello := bCHello E
  sRespond sid c s y sk vk X := (PMF.uniformFintype C).map (bSRespond e E sid c s y sk vk X)
  cFinish := bCFinish e E
  sFinish := bSFinish e E

/-- **The game of the extracted Bertie handshake**: `hsGame` of `bertieHs H Sg e E`. -/
noncomputable def tlsBertieGame [Fintype S] [Nonempty S] (H : TInp (TrF W VK Sig Sec) W → Sec)
    (Sg : PSigScheme (TrF W VK Sig Sec) VK SK Sig) :
    KeyedGame (TOEv W (TrF W VK Sig Sec) Sig Sec) (TOOut W VK SK Sig Sec) :=
  hsGame (bertieHs e E H Sg)

/-- The client state of the extracted scheme at the client state `(sid, c, s, x)` of the
model: the state of `bCHello`. -/
def bertieEncC (cs : SessionId × PartyId × PartyId × S) : BCs :=
  (bCHello E cs.1 cs.2.1 cs.2.2.1 cs.2.2.2).2

end Scheme

/-! ## The steps at encodings -/

section Steps

variable {S Sc W VK SK Sig Sec Hs Rng C : Type} [Field Sc] [Inhabited Rng] [Fintype C]
  [Nonempty C] {G : DHGroup Sc W} {f : S → Sc} {Sg : PSigScheme (TrF W VK Sig Sec) VK SK Sig}
  {ks : TlsKS W (TrF W VK Sig Sec) Hs Sec}
  {e : BertieEnc S W (TrF W VK Sig Sec) Hs VK SK Sig Sec Rng C}
  {E : BertieSess S W VK Sig Sec Rng C} [DecidableEq Sec]

omit [DecidableEq Sec] in
/-- **ClientHello at encodings.** When the random fill of the client's RNG state gives the
client random of the session and a state whose key generation draws the coins `x`, the decoder
of shares at `x` inverts `e.w` at the share of `f x`, and the formatter builds a ClientHello,
`bCHello` returns the share `G.pub (f x)` and the state `bertieEncC`. -/
theorem bertieHs_cHello (hH : BertieHom G f Sg ks e) (H : TInp (TrF W VK Sig Sec) W → Sec)
    (hW : ∀ x, E.decW x (e.w (G.pub (f x))) = G.pub (f x))
    (hfill : ∀ sid c s x, ∃ r1,
      fill_bytes (E.rngC sid c s x) (Hax.repeat_ (0 : Int) (32 : Int)) = (r1, E.crand sid c s) ∧
        e.kgCoins r1 = x)
    (hch : ∀ sid c s (x : S), ∃ ch tl, client_hello (bAlgs E.ae E.zr) (bytes (E.crand sid c s))
      (e.w (G.pub (f x))) (E.sn s) none = .ok (ch, tl))
    (sid : SessionId) (c s : PartyId) (x : S) :
    (bertieHs e E H Sg).cHello sid c s x = (G.pub (f x), bertieEncC E (sid, c, s, x)) := by
  obtain ⟨r1, hf, hk⟩ := hfill sid c s x
  obtain ⟨ch, tl, hc⟩ := hch sid c s x
  have hi := client_init_enc hH E.ae .EcdsaSecp256r1Sha256 E.zr (E.sn s) (E.rngC sid c s x) r1
    (E.crand sid c s) E.ks0 ch tl hf (by rw [hk]; exact hc)
  obtain ⟨sid', bd, tl', hp⟩ := parse_client_hello_of_client_hello _ _ _ _ _ _ _ hc
  simp only [bertieHs, bertieEncC]
  refine Prod.ext ?_ rfl
  simp only [bCHello, hi, bChShare, hk, hp, hW]

end Steps

/-! ## Transfer to the real system -/

section Transfer

variable {S W VK SK Sig Sec Hs Rng C : Type} [Fintype S] [Nonempty S] [Inhabited Rng]
  [Fintype C] [Nonempty C] [DecidableEq (TrF W VK Sig Sec)] [DecidableEq Sec]
  {e : BertieEnc S W (TrF W VK Sig Sec) Hs VK SK Sig Sec Rng C}
  {E : BertieSess S W VK Sig Sec Rng C}

/-- **The extracted game accepts as the real game.** When the extracted scheme simulates the
model scheme of `A` with the key derivation `H`, the game of the extracted Bertie handshake
accepts every adversary with the probability of the real game `realGameK (fixedKDF H) A`. -/
theorem tlsBertieAccept_of_sim {A : TLSAlg S W (TrF W VK Sig Sec) VK SK Sig Sec}
    {H : TInp (TrF W VK Sig Sec) W → Sec} {Sg : PSigScheme (TrF W VK Sig Sec) VK SK Sig}
    {encC : SessionId × PartyId × PartyId × S → BCs}
    {encS : TrF W VK Sig Sec × W × Sec → BSs}
    (h : (bertieHs e E H Sg).Sim (tlsHsOf A H) encC encS)
    (B : OracleAdv (TOEv W (TrF W VK Sig Sec) Sig Sec) (TOOut W VK SK Sig Sec) Bool) :
    (tlsBertieGame e E H Sg).accept B = (realGameK (fixedKDF H) A).accept B := by
  rw [tlsBertieGame, hsGame_sim h, hsGame_tlsHsOf]

/-- **The extracted system is the real system.** When the extracted scheme simulates the model
scheme of `A` with the key derivation `H`, every environment has advantage `0` between the
system of the extracted game and the real system `tlsRealOfK (fixedKDF H) A`. -/
theorem tlsBertieSys_adv_of_sim {A : TLSAlg S W (TrF W VK Sig Sec) VK SK Sig Sec}
    {H : TInp (TrF W VK Sig Sec) W → Sec} {Sg : PSigScheme (TrF W VK Sig Sec) VK SK Sig}
    {encC : SessionId × PartyId × PartyId × S → BCs}
    {encS : TrF W VK Sig Sec × W × Sec → BSs}
    (h : (bertieHs e E H Sg).Sim (tlsHsOf A H) encC encS) {ζ : Type}
    (Z : Env (Strat ζ (TOEv W (TrF W VK Sig Sec) Sig Sec) (TOOut W VK SK Sig Sec)) ζ) :
    adv ((OProt.oracle (Q := TOEv W (TrF W VK Sig Sec) Sig Sec)
        (A := TOOut W VK SK Sig Sec)).sys (tlsBertieGame e E H Sg))
      (tlsRealOfK (fixedKDF H) A) Z = 0 := by
  rw [tlsRealOfK, OProt.adv_sys, KeyedGame.advantage, tlsBertieAccept_of_sim h]
  simp [absDiff]

end Transfer

end CatCrypt.Crypto.TLS.Bertie
