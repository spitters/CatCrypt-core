/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.Hom
public import HaxLean.FoldRange

/-!
# Parse after format for the Bertie handshake messages

Bertie's message formatters `client_hello`, `server_hello`, `server_certificate`,
`certificate_verify` and `finished` parse the message they build and compare the parsed fields
with their inputs (`check_eq`), returning the message only when the comparison succeeds. A
`check_eq` that succeeds compares equal byte strings (`check_eq_ok`), so each parser returns
the formatter's inputs on the formatter's output.

## Main results

* `eq_slice_eq`, `check_eq_ok`, `check_eq_option_ok`: a successful byte comparison compares
  equal strings.
* `parse_client_hello_of_client_hello`, `parse_server_hello_of_server_hello`,
  `parse_finished_of_finished`, `parse_certificate_verify_of_certificate_verify`,
  `parse_server_certificate_of_server_certificate`: parse after format.
* `client_init_enc`: the client step that sends ClientHello.
* `client_set_params_enc'`: the client step on a ServerHello built by `server_hello`.
* `get_server_hello_enc`, `get_server_finished_enc`: the server's key share with the handshake
  key schedule, and its Finished with the application key schedule.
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

/-! ## Byte comparison -/

omit [BertieDeps] in
/-- A successful `eq_slice` compares equal byte strings. -/
theorem eq_slice_eq (b1 b2 : Array Int) (h : eq_slice b1 b2 = true) : b1 = b2 := by
  unfold eq_slice at h
  by_cases hs : b1.size = b2.size
  · have hb : Hax.bne (Hax.array_len b1) (Hax.array_len b2) = false := by
      simp [Hax.bne, Hax.array_len, hs]
    rw [hb] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Hax.array_len] at h
    have key := Hax.foldRange_induct
      (P := fun (i : Int) (b : Bool) =>
        b = true → ∀ j : ℕ, (j : Int) < i → Hax.index b1 (j : Int) = Hax.index b2 (j : Int))
      (lo := 0) (hi := b1.size) (init := true)
      (f := fun i b => if Hax.beq (eq1 (Hax.index b1 i) (Hax.index b2 i)) 0 = true
        then false else b)
      (by omega) (by intro _ j hj; omega) (by
        intro i a hi0 _ ih ha j hj
        simp only [eq1, Declassify_u8_declassify] at ha
        by_cases hq : Hax.index b1 i = Hax.index b2 i
        · have ha' : a = true := by
            simpa [Hax.beq, hq] using ha
          rcases lt_or_eq_of_le (show (j : Int) ≤ i by omega) with hlt | heq
          · exact ih ha' j hlt
          · rw [heq]; exact hq
        · exfalso
          have : Hax.beq (Hax.beq (Hax.index b1 i) (Hax.index b2 i)) (0 : Bool) = true := by
            simp only [Hax.beq]
            rw [show (Hax.index b1 i == Hax.index b2 i) = false by simp [hq]]
            rfl
          simp [this] at ha) h
    apply Array.ext hs
    intro j hj1 hj2
    have := key j (by omega)
    simpa [Hax.index, hj1, hj2] using this
  · have hb : Hax.bne (Hax.array_len b1) (Hax.array_len b2) = true := by
      simp [Hax.bne, Hax.array_len, hs]
    rw [hb] at h
    simp at h

omit [BertieDeps] in
/-- A successful `check_eq` compares equal byte strings. -/
theorem check_eq_ok (b1 b2 : Bytes_T) (u : Unit) (h : check_eq b1 b2 = .ok u) : b1 = b2 := by
  simp only [check_eq, check_eq_inner, check_eq_slice, Bytes_as_raw, Hax.deref, «Bytes.0»] at h
  by_cases hb : eq_slice b1 b2 = true
  · exact eq_slice_eq _ _ hb
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h

/-! ## Parse after format -/

/-- Splits the `Except` matches of the hypothesis `h : … = .ok _` down to the branches in which
every step succeeds, closing the error branches. -/
local macro "peel_ok " h:ident : tactic => `(tactic| repeat' (first
    | (split at $h:ident <;> try (simp only [reduceCtorEq] at $h:ident))
    | (dsimp only at $h:ident; split at $h:ident <;>
        try (simp only [reduceCtorEq] at $h:ident))))

/-- **ServerHello.** The parser returns the server random and the KEM ciphertext of a
ServerHello built by `server_hello`. -/
theorem parse_server_hello_of_server_hello
    (algs : HashAlgorithm × AeadAlgorithm × SignatureScheme × KemScheme × Bool × Bool)
    (sr sid ct : Bytes_T) (sh : HandshakeData_T) (h : server_hello algs sr sid ct = .ok sh) :
    parse_server_hello algs sh = .ok (sr, ct) := by
  unfold server_hello at h
  peel_ok h
  all_goals
    rename_i hp _ _ hc1 _ _ hc2
    cases h
    rw [hp]
    exact congrArg Except.ok (Prod.ext (check_eq_ok _ _ _ hc1) (check_eq_ok _ _ _ hc2))

omit [BertieDeps] in
/-- **Finished.** The parser returns the verify data of a Finished message built by
`finished`. -/
theorem parse_finished_of_finished (vd : Bytes_T) (fm : HandshakeData_T)
    (h : finished vd = .ok fm) : parse_finished fm = .ok vd := by
  unfold finished at h
  rcases h1 : HandshakeData_from_bytes .Finished vd with r | fm0 <;> rw [h1] at h <;>
    try dsimp only at h
  · cases h
  rcases h2 : parse_finished fm0 with r | p <;> rw [h2] at h <;> try dsimp only at h
  · cases h
  rcases h3 : check_eq p vd with r | u <;> rw [h3] at h <;> try dsimp only at h
  · cases h
  cases h
  rw [h2, check_eq_ok _ _ _ h3]

/-- **CertificateVerify.** The parser returns the signature of a CertificateVerify message
built by `certificate_verify`. -/
theorem parse_certificate_verify_of_certificate_verify
    (algs : HashAlgorithm × AeadAlgorithm × SignatureScheme × KemScheme × Bool × Bool)
    (cv : Bytes_T) (cm : HandshakeData_T) (h : certificate_verify algs cv = .ok cm) :
    parse_certificate_verify algs cm = .ok cv := by
  unfold certificate_verify at h
  peel_ok h
  all_goals grind only [check_eq_ok]

/-- **Certificate.** The parser returns the certificate of a Certificate message built by
`server_certificate`. -/
theorem parse_server_certificate_of_server_certificate
    (algs : HashAlgorithm × AeadAlgorithm × SignatureScheme × KemScheme × Bool × Bool)
    (cert : Bytes_T) (cm : HandshakeData_T) (h : server_certificate algs cert = .ok cm) :
    parse_server_certificate cm = .ok cert := by
  unfold server_certificate at h
  peel_ok h
  all_goals grind only [Except.ok.injEq, check_eq_ok]

omit [BertieDeps] in
/-- A successful `check_eq_option` compares equal optional byte strings. -/
theorem check_eq_option_ok (b1 b2 : Option Bytes_T) (u : Unit)
    (h : check_eq_option b1 b2 = .ok u) : b1 = b2 := by
  unfold check_eq_option at h
  split at h
  · grind
  · rename_i x y hxy
    have := check_eq_ok x y u h
    grind
  · simp only [reduceCtorEq] at h

/-- **ClientHello.** The parser returns the client random, the server name, the KEM public key
and the session ticket of a ClientHello built by `client_hello`. -/
theorem parse_client_hello_of_client_hello
    (algs : HashAlgorithm × AeadAlgorithm × SignatureScheme × KemScheme × Bool × Bool)
    (cr pk sn : Bytes_T) (st : Option Bytes_T) (ch : HandshakeData_T) (tl : Int)
    (h : client_hello algs cr pk sn st = .ok (ch, tl)) :
    ∃ sid bd tl', parse_client_hello algs ch = .ok (cr, sid, sn, pk, st, bd, tl') := by
  unfold client_hello at h
  peel_ok h
  rename_i v hp _ _ h1 _ _ h2 _ _ h3 _ _ h4
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := v
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  have e1 := check_eq_ok _ _ _ h1
  have e2 := check_eq_ok _ _ _ h2
  have e3 := check_eq_ok _ _ _ h3
  have e4 := check_eq_option_ok _ _ _ h4
  simp only [Hax.clone] at e1 e2 e3 e4
  subst e1 e2 e3 e4
  exact ⟨_, _, _, hp⟩

/-- Without PSK mode and session ticket, `client_hello` returns the truncation length `0`. -/
theorem client_hello_trunc_len (h0 : HashAlgorithm) (ae : AeadAlgorithm) (sa : SignatureScheme)
    (kem : KemScheme) (zr : Bool) (cr pk sn : Bytes_T) (ch : HandshakeData_T) (tl : Int)
    (h : client_hello (h0, ae, sa, kem, false, zr) cr pk sn none = .ok (ch, tl)) : tl = 0 := by
  unfold client_hello at h
  peel_ok h
  rename_i v hv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  simp only [Algorithms_psk_mode, «.psk_mode», Except.ok.injEq] at hv
  rw [← hv]

/-! ## Step lemmas at formatted messages -/

section Steps

variable {S Sc W Tr Hs VK SK Sig Sec Rng C : Type} [Field Sc] [Inhabited Rng] [Fintype C]
  [Nonempty C] {G : DHGroup Sc W} {f : S → Sc} {Sg : PSigScheme Tr VK SK Sig}
  {ks : TlsKS W Tr Hs Sec} {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}

/-- **The client receives a formatted ServerHello.** `client_set_params_enc` at a ServerHello
built by `server_hello` from the server random `sr`, a session id and the share `Y`. -/
theorem client_set_params_enc' (hH : BertieHom G f Sg ks e) (sh : HandshakeData_T)
    (cr sr sid : Bytes_T) (ae : AeadAlgorithm) (sa : SignatureScheme) (pm zr : Bool)
    (si : Bytes_T × Option Bytes_T × Option PublicVerificationKey × Option Bytes_T) (x : S)
    (Y : W) (tx : HashAlgorithm × HandshakeData_T) (t : Tr) (m : TLSkeyscheduler_T)
    (hsh : server_hello (.SHA256, ae, sa, .X25519, pm, zr) sr sid (e.w Y) = .ok sh)
    (htx : Transcript_add tx sh = (.SHA256, e.tr t)) :
    ∃ m', client_set_params sh (cr, (.SHA256, ae, sa, .X25519, pm, zr), si, e.ksk x, none, tx)
        m = ((do
          let ck ← derive_aead_key_iv .SHA256 ae (hdl .CHT) m'
          let sk ← derive_aead_key_iv .SHA256 ae (hdl .SHT) m'
          pure (DuplexCipherStateH_new ck 0 sk 0,
            ClientPostServerHello cr sr (.SHA256, ae, sa, .X25519, pm, zr) si (hdl .AS)
              (e.sec (ks.fk (tlsHSpec ks ⟨.chs, t, G.exp Y (f x)⟩)))
              (e.sec (ks.fk (tlsHSpec ks ⟨.shs, t, G.exp Y (f x)⟩))) (.SHA256, e.tr t))), m') ∧
      BertieDeps.get m' (hdl .CHT) = some (e.sec (tlsHSpec ks ⟨.chs, t, G.exp Y (f x)⟩)) ∧
      BertieDeps.get m' (hdl .SHT) = some (e.sec (tlsHSpec ks ⟨.shs, t, G.exp Y (f x)⟩)) ∧
      BertieDeps.get m' (hdl .AS) = some (e.sec (msOf ks (G.exp Y (f x)))) :=
  client_set_params_enc hH sh cr sr ae sa pm zr si x Y tx t m
    (parse_server_hello_of_server_hello _ _ _ _ _ hsh) htx

/-- **The client sends ClientHello.** At the ciphersuite `(SHA256, ae, sa, X25519, false, zr)`
without session ticket and PSK, with an RNG state `r` whose random fill gives the state `r1` and
the client random `cr`, and a ClientHello `ch` formatted from `cr`, the share of the scalar
`e.kgCoins r1` and the server name, `client_init` returns `ch` and the client state with the KEM
secret key of that scalar and the transcript of `ch`; the store is unchanged. -/
theorem client_init_enc (hH : BertieHom G f Sg ks e) (ae : AeadAlgorithm) (sa : SignatureScheme)
    (zr : Bool) (sn : Bytes_T) (r r1 : Rng) (cr : Array Int) (m : TLSkeyscheduler_T)
    (ch : HandshakeData_T) (tl : Int)
    (hfill : fill_bytes r (Hax.repeat_ (0 : Int) (32 : Int)) = (r1, cr))
    (hch : client_hello (.SHA256, ae, sa, .X25519, false, zr) (bytes cr)
      (e.w (G.pub (f (e.kgCoins r1)))) sn none = .ok (ch, tl)) :
    client_init (.SHA256, ae, sa, .X25519, false, zr) sn none none r m =
      (.ok (ch, none, ClientPostClientHello (Hax.into cr) (.SHA256, ae, sa, .X25519, false, zr)
        (ServerPubInfo sn none none none) (e.ksk (e.kgCoins r1)) none
        (Transcript_add (Transcript_new .SHA256) ch)), e.kgNext r1, m) := by
  have htl := client_hello_trunc_len _ _ _ _ _ _ _ _ _ _ hch
  subst htl
  simp only [client_init, build_client_hello, hfill, Algorithms_kem, «.kem», hH.keygen,
    hH.algs_hash, hch, compute_psk_binder_zero_rtt, «.hash», «.aead», «.psk_mode»,
    «.zero_rtt», Hax.castVal_w, Hax.mod2w, Hax.clone]
  rfl

/-- **The server key share and handshake keys.** At the ciphersuite
`(SHA256, ae, sa, X25519, pm, zr)`, a server entry without PSK, the client share `X`, an RNG
state `r` whose random fill gives `r1` and the server random `srand`, and a ServerHello `sh`
formatted from `srand` and the share of the scalar `y = e.encCoins r1`, that extends the
transcript to the encoding of `t`, `get_server_hello` stores the handshake traffic secrets and
the master secret of the (EC)DHE value `X^y` at `t`, and returns `sh`, the record keys of the
handshake traffic secrets and the server state with the finished keys. -/
theorem get_server_hello_enc (hH : BertieHom G f Sg ks e) (crand sid : Bytes_T)
    (ae : AeadAlgorithm) (sa : SignatureScheme) (pm zr : Bool) (cert skey : Bytes_T) (X : W)
    (tx : HashAlgorithm × HandshakeData_T) (r r1 : Rng) (srand : Array Int) (sh : HandshakeData_T)
    (t : Tr) (m : TLSkeyscheduler_T)
    (hfill : fill_bytes r (Hax.repeat_ (0 : Int) (32 : Int)) = (r1, srand))
    (hsh : server_hello (.SHA256, ae, sa, .X25519, pm, zr) (bytes srand) sid
      (e.w (G.pub (f (e.encCoins r1)))) = .ok sh)
    (htx : Transcript_add tx sh = (.SHA256, e.tr t)) :
    ∃ m', get_server_hello (crand, (.SHA256, ae, sa, .X25519, pm, zr), sid, e.w X,
        (cert, skey, none), tx) r m =
      ((do
          let ck ← derive_aead_key_iv .SHA256 ae (hdl .CHT) m'
          let sk ← derive_aead_key_iv .SHA256 ae (hdl .SHT) m'
          pure (sh, DuplexCipherStateH_new sk 0 ck 0,
            ServerPostServerHello crand (Hax.into srand) (.SHA256, ae, sa, .X25519, pm, zr)
              (cert, skey, none) (hdl .AS)
              (e.sec (ks.fk (tlsHSpec ks ⟨.chs, t, G.exp X (f (e.encCoins r1))⟩)))
              (e.sec (ks.fk (tlsHSpec ks ⟨.shs, t, G.exp X (f (e.encCoins r1))⟩)))
              (.SHA256, e.tr t))), e.encNext r1, m') ∧
      BertieDeps.get m' (hdl .CHT) =
        some (e.sec (tlsHSpec ks ⟨.chs, t, G.exp X (f (e.encCoins r1))⟩)) ∧
      BertieDeps.get m' (hdl .SHT) =
        some (e.sec (tlsHSpec ks ⟨.shs, t, G.exp X (f (e.encCoins r1))⟩)) ∧
      BertieDeps.get m' (hdl .AS) = some (e.sec (msOf ks (G.exp X (f (e.encCoins r1))))) := by
  obtain ⟨m', h1, hc, hs, ha⟩ := derive_hk_handles_enc hH
    (HashMap_insert m (hdl .KEM) (e.w (G.exp X (f (e.encCoins r1))))).2
    (G.exp X (f (e.encCoins r1))) (ks.th t) (hH.get_insert_self _ _ _)
  refine ⟨m', ?_, hc, hs, ha⟩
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

/-- **The server Finished and the application keys.** With the server finished key `sfk`, the
transcript buffer the encoding of `t1`, the master secret `ms` stored under the handle of
`AS`, and a Finished message `sfin` formatted from the HMAC under `sfk` at the transcript hash
of `t1` that extends the transcript to the encoding of `t2`, `get_server_finished` stores the
application traffic secrets at `t2` and returns `sfin`, the application cipher state with
Bertie's exporter master secret, and the server state. -/
theorem get_server_finished_enc (hH : BertieHom G f Sg ks e) (cr sr cfk : Bytes_T)
    (ae : AeadAlgorithm) (sa : SignatureScheme) (kem : KemScheme) (pm zr : Bool)
    (sfk ms : Sec) (t1 t2 : Tr) (sfin : HandshakeData_T) (m : TLSkeyscheduler_T)
    (hms : BertieDeps.get m (hdl .AS) = some (e.sec ms))
    (hfin : finished (e.sec (ks.hmac sfk (ks.th t1))) = .ok sfin)
    (htx : Transcript_add (.SHA256, e.tr t1) sfin = (.SHA256, e.tr t2)) :
    ∃ m', get_server_finished (cr, sr, (.SHA256, ae, sa, kem, pm, zr), hdl .AS, cfk,
        e.sec sfk, (.SHA256, e.tr t1)) m =
      ((do
          let cak ← derive_aead_key_iv .SHA256 ae (hdl .CAT) m'
          let sak ← derive_aead_key_iv .SHA256 ae (hdl .SAT) m'
          pure (sfin, duplex_cipher_state1 ae sak 0 cak 0
              (.SHA256, .EAM, e.sec (ks.ds ms "e exp master" (ks.th t2))),
            ServerPostServerFinished cr sr (.SHA256, ae, sa, kem, pm, zr) (hdl .AS) cfk
              (.SHA256, e.tr t2))), m') ∧
      BertieDeps.get m' (hdl .CAT) = some (e.sec (ks.ds ms "c ap traffic" (ks.th t2))) ∧
      BertieDeps.get m' (hdl .SAT) = some (e.sec (ks.ds ms "s ap traffic" (ks.th t2))) ∧
      BertieDeps.get m' (hdl .AS) = some (e.sec ms) := by
  obtain ⟨m', h1, hca, hsa, hea, has⟩ := derive_app_handles_enc hH m ms (ks.th t2) hms
  refine ⟨m', ?_, hca, hsa, has⟩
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

end Steps

end CatCrypt.Crypto.TLS.Bertie
