/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.HandleLink
public import CatCryptCore.Crypto.HandleContractInv

/-!
# The whole `get_server_hello` and `put_server_hello` of Bertie under the contract

The extracted functions `get_server_hello` and `put_server_hello` end with `derive_hk_ms`, which
reads the keys of `CHT` and `SHT` from the store and expands them into finished keys and record
keys. In the handle form the read of a key by name is a query of the interface `LQG` (its third
summand), so each whole function is the run of a program: one KEM query, the program `hkProg` of
`derive_hk_handles`, the reads of `CHT` and `SHT`, and a function of the answers.

`derive_finished_key` and `derive_aead_key_iv` depend on the store through the value under their
handle only (`fk_factors`, `kiv_factors`); `hkMsV` is `derive_hk_ms` as a function of the two
values read. The expand queries of `hkProg` are at the hash of a transcript that contains bytes
of the peer; their guard clause holds by the hypothesis `HashRange`: every SHA-256 output is the
encoding of a digest.

The client function reads its KEM secret key from the local state. Its handle form holds the
index of the key in the table of the provider, and the contract is `ThreadedViaI` at the
invariant `CInv`: the index is inside the table, the ciphersuite is at SHA-256 and X25519, there
is no PSK and the transcript is at SHA-256. `put_server_hello` decapsulates before it hashes the
transcript and stores the shared value after; its instance assumes that SHA-256 answers every
input (`HashTotal`).

## Main definitions

* `HashRange`, `HashTotal` — the hypotheses on SHA-256
* `fkV`, `kivV`, `hkMsV` — the finished key, the record key and the result of `derive_hk_ms` as
  functions of the values read
* `hkGetProg` — the program of `derive_hk_handles` followed by the reads of `CHT` and `SHT`
* `SrvIn`, `srvOp`, `srvProg` — the whole `get_server_hello`: inputs, operation, program
* `ShareEnc`, `CInv`, `cliOp`, `cliProg` — the whole `put_server_hello`: the guard of its input,
  the invariant, operation, program
* `srvThreaded`, `cliThreaded` — the two instances of `ThreadedViaI`
* `WholeOut`, `wholeOp` — the two whole functions and the client operations of `HandleLink`
  (`client_init` and the decapsulation line) as one operation on the sum of their inputs
* `wholeThreaded` — the sum of the three contracts, at the invariant `CInv`

## Main results

* `fk_factors`, `kiv_factors`, `hkMs_factors` — the factorisation through the read
* `hkGet_run` — the run of `hkGetProg` is `derive_hk_handles` followed by `derive_hk_ms`
* `bertie_game_linkI` — the game link of Bertie for a contract with an invariant
* `client_pres` — the runs of the client programs keep `CInv`
* `bertie_whole_game_link` — the game link at the two whole functions and the client operations
-/

@[expose] public section

set_option autoImplicit false
set_option linter.concreteInstances false

open Bertie

namespace CatCrypt.Crypto.TLS.Bertie.HandleWhole

open CatCrypt.Crypto.OracleAdv (AllQ)

open CatCrypt.Crypto CatCrypt.Crypto.HandleContract
open CatCrypt.Crypto.TLS.Bertie.HandleProbe CatCrypt.Crypto.TLS.Bertie.HandleStep
open CatCrypt.Crypto.TLS.Bertie.HandleKem CatCrypt.Crypto.TLS.Bertie.HandleLink
open CatCrypt.Crypto.TLS.Bertie.HandleThread (Kiv)
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open CatCrypt.XDijkstra (Couples)
open Spec

variable [BertieDeps]

variable {S Sc W Tr Hs VK SK Sig Sec Rng C : Type}

/-! ## The hypotheses on SHA-256 -/

/-- Every SHA-256 output is the encoding of a digest. -/
def HashRange (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) : Prop :=
  ∀ x d, BertieDeps.hash .SHA256 x = .ok d → ∃ h, d = e.hs h

/-- SHA-256 answers every input. -/
def HashTotal : Prop :=
  ∀ x, ∃ d, BertieDeps.hash .SHA256 x = .ok d

/-- The hash of a transcript at SHA-256 is the encoding of a digest. -/
theorem transcript_hash_range {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C} (hR : HashRange e)
    (tx : HashAlgorithm × HandshakeData_T) (htx : tx.1 = .SHA256) (th : Bytes_T)
    (h : Transcript_transcript_hash tx = .ok th) : ∃ h, th = e.hs h := by
  obtain ⟨a, d⟩ := tx
  obtain rfl : a = .SHA256 := htx
  simp only [Transcript_transcript_hash, «.hash_algorithm», «Transcript.transcript»,
    «HandshakeData.0»] at h
  grind [HashRange]

/-! ## `derive_hk_ms` as a function of the values read -/

/-- The handshake keys: two record keys and two finished keys. -/
abbrev HkMs : Type := Kiv × Kiv × Bytes_T × Bytes_T

/-- The finished key of the value read under a handle. -/
noncomputable def fkV (k : Option Bytes_T) : Except Int Bytes_T :=
  match k with
  | some k =>
    hkdf_expand_label .SHA256 k (bytes LABEL_FINISHED) Bytes_new
      (HashAlgorithm_hmac_tag_len .SHA256)
  | none => .error INCORRECT_STATE

/-- The record key and IV of the value read under a handle. -/
noncomputable def kivV (ae : AeadAlgorithm) (k : Option Bytes_T) : Except Int Kiv :=
  match k with
  | some k =>
    match hkdf_expand_label .SHA256 k (bytes LABEL_KEY) Bytes_new (AeadAlgorithm_key_len ae) with
    | .ok wk =>
      match hkdf_expand_label .SHA256 k (bytes LABEL_IV) Bytes_new (AeadAlgorithm_iv_len ae) with
      | .ok iv => .ok (AeadKeyIV_new (AeadKey_new wk ae) iv)
      | .error r => .error r
    | .error r => .error r
  | none => .error INCORRECT_STATE

/-- The result of `derive_hk_ms` at the values read under the two handles. -/
noncomputable def hkMsV (ae : AeadAlgorithm) (c s : Option Bytes_T) : Except Int HkMs :=
  match fkV c with
  | .ok cfk =>
    match fkV s with
    | .ok sfk =>
      match kivV ae c with
      | .ok ck =>
        match kivV ae s with
        | .ok sk => .ok (ck, sk, cfk, sfk)
        | .error r => .error r
      | .error r => .error r
    | .error r => .error r
  | .error r => .error r

variable [Field Sc] [Inhabited Rng] [Fintype C]
  [Nonempty C] {G : DHGroup Sc W} {f : S → Sc} {Sg : PSigScheme Tr VK SK Sig}
  {ks : TlsKS W Tr Hs Sec} {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}

/-- `derive_finished_key` at SHA-256 depends on the store through the value under its handle. -/
theorem fk_factors (hH : BertieHom G f Sg ks e) (m : TLSkeyscheduler_T) (n : TLSnames) :
    derive_finished_key .SHA256 (hdl n) m = fkV (BertieDeps.get m (hdl n)) := by
  simp only [hdl, derive_finished_key, tagkey_from_handle, get_by_handle, KeySchedule_get,
    «.name», «Handle.alg», «.level», «.keys», hH.cloned, fkV]
  cases BertieDeps.get m (n, .SHA256, 0) <;> simp [Option.elim, TagKey, «.val»]

/-- `derive_aead_key_iv` at SHA-256 depends on the store through the value under its handle. -/
theorem kiv_factors (hH : BertieHom G f Sg ks e) (ae : AeadAlgorithm) (m : TLSkeyscheduler_T)
    (n : TLSnames) :
    derive_aead_key_iv .SHA256 ae (hdl n) m = kivV ae (BertieDeps.get m (hdl n)) := by
  simp only [hdl, derive_aead_key_iv, tagkey_from_handle, get_by_handle, KeySchedule_get,
    «.name», «Handle.alg», «.level», «.keys», hH.cloned, kivV]
  cases BertieDeps.get m (n, .SHA256, 0) <;> simp [Option.elim, TagKey, «.val»]
  rfl

/-- `derive_hk_ms` at SHA-256 is `hkMsV` at the values under its two handles. -/
theorem hkMs_factors (hH : BertieHom G f Sg ks e) (ae : AeadAlgorithm) (m : TLSkeyscheduler_T)
    (a b : TLSnames) :
    derive_hk_ms .SHA256 ae (hdl a) (hdl b) m =
      hkMsV ae (BertieDeps.get m (hdl a)) (BertieDeps.get m (hdl b)) := by
  simp only [derive_hk_ms, fk_factors hH, kiv_factors hH, hkMsV]
  grind

/-! ## The handshake keys: `derive_hk_handles`, then the reads -/

/-- The key read of an answer of the interface. -/
def getAns : LAG → Option Bytes_T
  | .inr b => b
  | _ => none

/-- **The program of the handshake keys**: the program of `derive_hk_handles` without PSK at
the KEM handle, the reads of `CHT` and `SHT`, and `hkMsV` at the answers, with the result mapped
by `g`. -/
noncomputable def hkGetProg {γ : Type} (dE : Bytes_T) (ae : AeadAlgorithm) (th : Bytes_T)
    (g : Except Int (HkMs × Handle_T) → γ) : OracleAdv LQG LAG γ :=
  (liftK (.error INCORRECT_STATE) id (hkProg dE th)).bind fun r =>
    match r with
    | .ok v => .query (.inr .CHT) fun c => .query (.inr .SHT) fun s =>
        .ret (g ((hkMsV ae (getAns c) (getAns s)).map fun k => (k, v.2.2)))
    | .error x => .ret (g (.error x))

/-- The extracted code of the handshake keys: `derive_hk_handles` without PSK at the KEM handle,
then `derive_hk_ms` at the handles it returns. -/
noncomputable def hkWhole (ae : AeadAlgorithm) (th : Bytes_T) (m : TLSkeyscheduler_T) :
    Except Int (HkMs × Handle_T) × TLSkeyscheduler_T :=
  match derive_hk_handles .SHA256 (hdl .KEM) none th m with
  | (.ok v, m') => ((derive_hk_ms .SHA256 ae v.1 v.2.1 m').map fun k => (k, v.2.2), m')
  | (.error r, m') => (.error r, m')

/-- A successful run of `hkProg` returns the handles of `CHT`, `SHT` and `AS`. -/
theorem hkProg_ok (dE t : Bytes_T) (m : TLSkeyscheduler_T) (v : Handle_T × Handle_T × Handle_T)
    (h : ((hkProg dE t).run lStep m).1 = .ok v) : v = (hdl .CHT, hdl .SHT, hdl .AS) := by
  simp only [hkProg, KProg.run, onOk] at h
  repeat' (split at h <;> simp only [KProg.run] at h)
  all_goals grind

/-- **The run of the program of the handshake keys** is the extracted code. -/
theorem hkGet_run {γ : Type} [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e)
    (dE : Bytes_T) (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (rngK : S → Rng)
    (ae : AeadAlgorithm) (th : Bytes_T) (g : Except Int (HkMs × Handle_T) → γ)
    (m : TLSkeyscheduler_T) (tbl : List Bytes_T) :
    OracleAdv.run (bStepL rngK) (hkGetProg dE ae th g) (m, tbl) =
      PMF.pure (g (hkWhole ae th m).1, ((hkWhole ae th m).2, tbl)) := by
  simp only [hkGetProg, OracleAdv.run_bind, run_liftK, PMF.pure_bind, hkWhole, hk_run dE hdE, id]
  rcases hr : (hkProg dE th).run lStep m with ⟨r | v, m'⟩
  · simp only [OracleAdv.run_ret]
  · obtain rfl := hkProg_ok dE th m v (by rw [hr])
    simp only [OracleAdv.run_query, OracleAdv.run_ret, bStepOn, PMF.pure_bind, getAns, bGet,
      hkMs_factors hH]

omit [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- The program of the handshake keys at the encoding of a digest asks queries of the guard, at
a set of readable names that holds `CHT` and `SHT`. -/
theorem allQ_hkGetProg {γ : Type} (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (dE : Bytes_T)
    {R : TLSnames → Prop} (hR : R .CHT ∧ R .SHT) (ae : AeadAlgorithm) (h : Hs)
    (g : Except Int (HkMs × Handle_T) → γ) :
    AllQ (LPGuard e dE R) (hkGetProg dE ae (e.hs h) g) := by
  refine AllQ.bind (allQ_liftK e R _ id _ (all_hkProg e dE h)) fun r => ?_
  cases r with
  | error x => trivial
  | ok v =>
    exact ⟨⟨⟨rfl, by decide⟩, hR.1⟩, fun _ => ⟨⟨⟨rfl, by decide⟩, hR.2⟩, fun _ => trivial⟩⟩

/-! ## The whole `get_server_hello` -/

/-- Inputs of the whole `get_server_hello` at SHA-256 and X25519 without PSK: the fields of the
server state after ClientHello, with the client share `X`, and the server random. -/
structure SrvIn (W : Type) where
  /-- The client random. -/
  crand : Bytes_T
  /-- The session identifier. -/
  sid : Bytes_T
  /-- The AEAD algorithm of the ciphersuite. -/
  ae : AeadAlgorithm
  /-- The signature scheme of the ciphersuite. -/
  sa : SignatureScheme
  /-- The PSK mode of the ciphersuite. -/
  pm : Bool
  /-- The 0-RTT flag of the ciphersuite. -/
  zr : Bool
  /-- The client share. -/
  X : W
  /-- The server certificate. -/
  cert : Bytes_T
  /-- The server signing key. -/
  skey : Bytes_T
  /-- The transcript after ClientHello. -/
  tx : HandshakeData_T
  /-- The server random. -/
  srand : Array Int

/-- The ciphersuite of an input. -/
def SrvIn.cs (i : SrvIn W) :
    HashAlgorithm × AeadAlgorithm × SignatureScheme × KemScheme × Bool × Bool :=
  (.SHA256, i.ae, i.sa, .X25519, i.pm, i.zr)

/-- The server state after ClientHello of an input. -/
def SrvIn.state (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (i : SrvIn W) :
    ServerPostClientHello_T :=
  (i.crand, i.cs, i.sid, e.w i.X, (i.cert, i.skey, none), (.SHA256, i.tx))

/-- The cipher states of the handshake: two record keys with their counters. -/
abbrev Duplex : Type := Kiv × Int × Kiv × Int

/-- Outputs of the whole `get_server_hello`: the ServerHello, the cipher states and the server
state after ServerHello. -/
abbrev SrvOut : Type := Except Int (HandshakeData_T × Duplex × ServerPostServerHello_T)

/-- Outputs of the whole `put_server_hello`: the cipher states and the client state after
ServerHello. -/
abbrev CliOut : Type := Except Int (Duplex × ClientPostServerHello_T)

variable {Out : Type}

/-- **The whole `get_server_hello` of the extraction** at the RNG state `rngF srand y` of
uniform coins `y`, with its output injected by `o`; the local state is unchanged. -/
noncomputable def srvOp [Fintype S] [Nonempty S] (rngF : Array Int → S → Rng)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (o : SrvOut → Out) {L₁ : Type} (i : SrvIn W)
    (l : L₁) (s : BSt) : PMF ((Out × L₁) × BSt) :=
  (PMF.uniformFintype S).map fun y =>
    ((o (get_server_hello (i.state e) (rngF i.srand y) s.1).1, l),
      ((get_server_hello (i.state e) (rngF i.srand y) s.1).2.2, s.2))

/-- The output of `get_server_hello` from the ServerHello and the handshake keys. -/
noncomputable def srvFin (i : SrvIn W) (sh : HandshakeData_T)
    (r : Except Int (HkMs × Handle_T)) : SrvOut :=
  r.map fun x => (sh, DuplexCipherStateH_new x.1.2.1 0 x.1.1 0,
    ServerPostServerHello i.crand (Hax.into i.srand) i.cs (i.cert, i.skey, none) x.2 x.1.2.2.1
      x.1.2.2.2 (Transcript_add (.SHA256, i.tx) sh))

/-- The program of `get_server_hello` after the answer to its encapsulation query. -/
noncomputable def srvK (dE : Bytes_T) (o : SrvOut → Out) {L₂ : Type} (i : SrvIn W) (l : L₂)
    (a : LAG) : OracleAdv LQG LAG (Out × L₂) :=
  match kemAns a with
  | .enc (.ok (_, ct)) =>
    match server_hello i.cs (bytes i.srand) i.sid ct with
    | .ok sh =>
      match Transcript_transcript_hash (Transcript_add (.SHA256, i.tx) sh) with
      | .ok th => hkGetProg dE i.ae th fun r => (o (srvFin i sh r), l)
      | .error r => .ret (o (.error r), l)
    | .error r => .ret (o (.error r), l)
  | .enc (.error r) => .ret (o (.error r), l)
  | _ => .ret (o (.error INCORRECT_STATE), l)

/-- **The program of the whole `get_server_hello`**: the encapsulation query at the client share,
the ServerHello from the ciphertext, and the program of the handshake keys at the hash of the
transcript. -/
noncomputable def srvProg (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (dE : Bytes_T)
    (o : SrvOut → Out) {L₂ : Type} (i : SrvIn W) (l : L₂) : OracleAdv LQG LAG (Out × L₂) :=
  .query (.inl (.inr (.encap (e.w i.X)))) (srvK dE o i l)

/-- The run of the program of `get_server_hello` after the encapsulation step at the coins `y`
is `get_server_hello` at the RNG state of `y`. -/
theorem srv_step [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (rngF : Array Int → S → Rng) (rngK : S → Rng)
    (hfill : ∀ cr x, fill_bytes (rngF cr x) (Hax.repeat_ (0 : Int) (32 : Int)) = (rngK x, cr))
    (o : SrvOut → Out) {L₂ : Type} (i : SrvIn W) (l : L₂) (s : BSt) (y : S) :
    OracleAdv.run (bStepL rngK)
        (srvK dE o i l (.inl (.inr (bKemStep rngK s y (.encap (e.w i.X))).1)))
        (bKemStep rngK s y (.encap (e.w i.X))).2 =
      PMF.pure ((o (get_server_hello (i.state e) (rngF i.srand y) s.1).1, l),
        ((get_server_hello (i.state e) (rngF i.srand y) s.1).2.2, s.2)) := by
  rcases hk : (kem_encap .X25519 (e.w i.X) (rngK y)).1 with r | ⟨ss, ct⟩
  · simp [srvK, kemAns, bKemStep, hk, get_server_hello, hfill, SrvIn.state, SrvIn.cs, «.kem»,
      «ServerPostClientHello.ciphersuite», «.gx»]
  · rcases hs : server_hello (.SHA256, i.ae, i.sa, .X25519, i.pm, i.zr) (bytes i.srand) i.sid ct
      with r | sh
    · simp [srvK, kemAns, bKemStep, hk, hs, get_server_hello, hfill, SrvIn.state, SrvIn.cs,
        «.kem», «ServerPostClientHello.ciphersuite», «.gx», «.session_id», «.hash», Handle]
    · rcases ht : Transcript_transcript_hash (Transcript_add (.SHA256, i.tx) sh) with r | th
      · simp [srvK, kemAns, bKemStep, hk, hs, ht, get_server_hello, hfill, SrvIn.state,
          SrvIn.cs, «.kem», «ServerPostClientHello.ciphersuite», «.gx», «.session_id», «.hash»,
          «ServerPostClientHello.transcript», Handle]
      · rcases hd : derive_hk_handles .SHA256 (hdl .KEM) none th
          (set_by_handle s.1 (hdl .KEM) ss) with ⟨r | v, m'⟩
        · simp [srvK, kemAns, bKemStep, hk, hs, ht, hd, get_server_hello, hfill, SrvIn.state,
            SrvIn.cs, «.kem», «ServerPostClientHello.ciphersuite», «.gx», «.session_id»,
            «.hash», «ServerPostClientHello.transcript», «ServerInfo.psk_opt»,
            «ServerPostClientHello.server», Hax.clone, Handle, hkGet_run hH dE hdE, hkWhole,
            srvFin, Except.map]
        · rcases hm : derive_hk_ms .SHA256 i.ae v.1 v.2.1 m' with r | k
          · simp [srvK, kemAns, bKemStep, hk, hs, ht, hd, hm, get_server_hello, hfill,
              SrvIn.state, SrvIn.cs, «.kem», «ServerPostClientHello.ciphersuite», «.gx»,
              «.session_id», «.hash», «.aead», «ServerPostClientHello.transcript»,
              «ServerInfo.psk_opt», «ServerPostClientHello.server», Hax.clone, Handle,
              hkGet_run hH dE hdE, hkWhole, srvFin, Except.map]
          · simp [srvK, kemAns, bKemStep, hk, hs, ht, hd, hm, get_server_hello, hfill,
              SrvIn.state, SrvIn.cs, «.kem», «ServerPostClientHello.ciphersuite», «.gx»,
              «.session_id», «.hash», «.aead», «ServerPostClientHello.transcript»,
              «ServerInfo.psk_opt», «ServerPostClientHello.server», Hax.clone,
              «.client_randomness», Handle, hkGet_run hH dE hdE, hkWhole, srvFin, Except.map]

/-- **The run of the program of the whole `get_server_hello`.** -/
theorem srv_run [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (rngF : Array Int → S → Rng) (rngK : S → Rng)
    (hfill : ∀ cr x, fill_bytes (rngF cr x) (Hax.repeat_ (0 : Int) (32 : Int)) = (rngK x, cr))
    (o : SrvOut → Out) {L₂ : Type} (i : SrvIn W) (l : L₂) (s : BSt) :
    OracleAdv.run (bStepL rngK) (srvProg e dE o i l) s =
      (PMF.uniformFintype S).map fun y =>
        ((o (get_server_hello (i.state e) (rngF i.srand y) s.1).1, l),
          ((get_server_hello (i.state e) (rngF i.srand y) s.1).2.2, s.2)) := by
  simp only [srvProg, OracleAdv.run_query, bStepOn, PMF.bind_map, Function.comp_def,
    srv_step hH dE hdE rngF rngK hfill]
  rw [← PMF.bind_pure_comp]
  rfl

omit [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- The program of `get_server_hello` after its encapsulation query asks queries of the guard. -/
theorem allQ_srvK (hHR : HashRange e) (dE : Bytes_T) {R : TLSnames → Prop}
    (hR : R .CHT ∧ R .SHT) (o : SrvOut → Out) {L₂ : Type} (i : SrvIn W) (l : L₂) (a : LAG) :
    AllQ (LPGuard e dE R) (srvK dE o i l a) := by
  unfold srvK
  split
  · split
    · split
      · next th hth =>
        obtain ⟨h, rfl⟩ := transcript_hash_range hHR _ rfl th hth
        exact allQ_hkGetProg e dE hR _ h _
      · trivial
    · trivial
  · trivial
  · trivial

/-- **The whole `get_server_hello` under the contract with an invariant.** At an RNG state
`rngF srand y` whose random fill gives the server random `srand` and the state `rngK y`, and at a
local state whose read and invariant depend on the table of secret keys only, the function is the
run of its program. -/
noncomputable def srvThreaded [Fintype S] [Nonempty S] {L₁ L₂ : Type}
    (hH : BertieHom G f Sg ks e) (dE : Bytes_T) (hdE : BertieDeps.hash .SHA256 #[] = .ok dE)
    (hHR : HashRange e) {R : TLSnames → Prop} (hR : R .CHT ∧ R .SHT)
    (rngF : Array Int → S → Rng) (rngK : S → Rng)
    (hfill : ∀ cr x, fill_bytes (rngF cr x) (Hax.repeat_ (0 : Int) (32 : Int)) = (rngK x, cr))
    (o : SrvOut → Out) {Inv : BSt → L₂ → Prop} {rd : BSt → L₂ → L₁}
    (hrd : ∀ m m' tbl l, rd (m, tbl) l = rd (m', tbl) l)
    (hInv : ∀ m m' tbl l, Inv (m, tbl) l → Inv (m', tbl) l) :
    ThreadedViaI (bStepL rngK) (LPGuard e dE R) Inv rd (srvOp rngF e o) where
  prog := srvProg e dE o
  guard i l := ⟨⟨i.X, rfl⟩, fun a => allQ_srvK hHR dE hR o i l a⟩
  sim i l s _ := by
    obtain ⟨m, tbl⟩ := s
    simp only [srvOp, srv_run hH dE hdE rngF rngK hfill, PMF.map_comp, Function.comp_def,
      hrd _ m tbl l]
  pres i l s hI x hx := by
    obtain ⟨m, tbl⟩ := s
    rw [srv_run hH dE hdE rngF rngK hfill, PMF.mem_support_map_iff] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact hInv m _ tbl l hI

/-! ## The whole `put_server_hello` -/

/-- **The guard of a ServerHello**: the key share that `parse_server_hello` returns is the
encoding of a share. -/
def ShareEnc (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (sh : HandshakeData_T) : Prop :=
  ∀ algs sr ct, parse_server_hello algs sh = .ok (sr, ct) → ∃ Y : W, ct = e.w Y

/-- **The invariant of the client state**: the index of the secret key is inside the table of
the provider, the ciphersuite is at SHA-256 and X25519, there is no PSK and the transcript is at
SHA-256. -/
def CInv (s : BSt) (l : Option CSt₂) : Prop :=
  ∀ c, l = some c → c.1 < s.2.length ∧ c.2.2.1.1 = .SHA256 ∧ c.2.2.1.2.2.2.1 = .X25519 ∧
    c.2.2.2.2.1 = none ∧ c.2.2.2.2.2.1 = .SHA256

/-- **The whole `put_server_hello` of the extraction** at the client state of the local state,
with its output injected by `o`; the local state is unchanged. -/
noncomputable def cliOp (o : CliOut → Out) (sh : HandshakeData_T) :
    Option ClientPostClientHello_T → BSt → PMF ((Out × Option ClientPostClientHello_T) × BSt)
  | some c, s =>
    PMF.pure ((o (put_server_hello sh c s.1).1, some c), ((put_server_hello sh c s.1).2, s.2))
  | none, s => PMF.pure ((o (.error INCORRECT_STATE), none), s)

/-- The output of `put_server_hello` from the server random and the handshake keys. -/
noncomputable def cliFin (l : CSt₂) (sr : Bytes_T) (sh : HandshakeData_T)
    (r : Except Int (HkMs × Handle_T)) : CliOut :=
  r.map fun x => (DuplexCipherStateH_new x.1.1 0 x.1.2.1 0,
    ClientPostServerHello l.2.1 sr l.2.2.1 l.2.2.2.1 x.2 x.1.2.2.1 x.1.2.2.2
      (Transcript_add (.SHA256, l.2.2.2.2.2.2) sh))

/-- The program of `put_server_hello` after the answer to its decapsulation query. -/
noncomputable def cliK (dE : Bytes_T) (o : CliOut → Out) (l : CSt₂) (sr : Bytes_T)
    (sh : HandshakeData_T) (a : LAG) : OracleAdv LQG LAG (Out × Option CSt₂) :=
  match kemAns a with
  | .dec (.ok _) =>
    match Transcript_transcript_hash (Transcript_add (.SHA256, l.2.2.2.2.2.2) sh) with
    | .ok th => hkGetProg dE l.2.2.1.2.1 th fun r => (o (cliFin l sr sh r), some l)
    | .error r => .ret (o (.error r), some l)
  | .dec (.error r) => .ret (o (.error r), some l)
  | _ => .ret (o (.error INCORRECT_STATE), some l)

/-- **The program of the whole `put_server_hello`**: the parse of the ServerHello, the
decapsulation query at the index of the handle form, and the program of the handshake keys at
the hash of the transcript. -/
noncomputable def cliProg (dE : Bytes_T) (o : CliOut → Out) (sh : HandshakeData_T) :
    Option CSt₂ → OracleAdv LQG LAG (Out × Option CSt₂)
  | some l =>
    match parse_server_hello l.2.2.1 sh with
    | .ok (sr, ct) => .query (.inl (.inr (.decap l.1 ct))) (cliK dE o l sr sh)
    | .error r => .ret (o (.error r), some l)
  | none => .ret (o (.error INCORRECT_STATE), none)

/-- At a SHA-256 that answers every input, the hash of a transcript at SHA-256 succeeds. -/
theorem transcript_hash_total (hT : HashTotal) (tx : HashAlgorithm × HandshakeData_T)
    (htx : tx.1 = .SHA256) : ∃ th, Transcript_transcript_hash tx = .ok th := by
  obtain ⟨a, d⟩ := tx
  obtain rfl : a = .SHA256 := htx
  obtain ⟨th, hth⟩ := hT d
  exact ⟨th, by simp only [Transcript_transcript_hash, «.hash_algorithm»,
    «Transcript.transcript», «HandshakeData.0», hth]⟩

/-- **The run of the program of the whole `put_server_hello`** at a client state of the
invariant is `put_server_hello` at the secret key of the index. -/
theorem cli_run [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (hT : HashTotal) (rngK : S → Rng)
    (o : CliOut → Out) (sh : HandshakeData_T) (l : CSt₂) (s : BSt) (hI : CInv s (some l)) :
    ∃ sk, s.2[l.1]? = some sk ∧
      OracleAdv.run (bStepL rngK) (cliProg dE o sh (some l)) s =
        PMF.pure ((o (put_server_hello sh (ClientPostClientHello l.2.1 l.2.2.1 l.2.2.2.1 sk
            l.2.2.2.2.1 l.2.2.2.2.2) s.1).1, some l),
          ((put_server_hello sh (ClientPostClientHello l.2.1 l.2.2.1 l.2.2.2.1 sk l.2.2.2.2.1
            l.2.2.2.2.2) s.1).2, s.2)) := by
  obtain ⟨j, cr, ⟨ha, ae, sa, kem, pm, zr⟩, si, psk, ⟨ta, td⟩⟩ := l
  obtain ⟨hj, h1, h2, h3, h4⟩ := hI _ rfl
  dsimp only at hj h1 h2 h3 h4
  subst h1 h2 h3 h4
  refine ⟨_, List.getElem?_eq_getElem hj, ?_⟩
  have hsk := List.getElem?_eq_getElem hj
  rcases hp : parse_server_hello (.SHA256, ae, sa, .X25519, pm, zr) sh with r | ⟨sr, ct⟩
  · simp [cliProg, hp, put_server_hello, ClientPostClientHello, «ClientPostClientHello.1»]
  · rcases hd : kem_decap .X25519 ct s.2[j] with r | ss
    · simp [cliProg, cliK, kemAns, bKemStep, bStepOn, Function.comp_def, PMF.bind_const, hsk,
        hp, hd, put_server_hello, ClientPostClientHello, «ClientPostClientHello.1»,
        «ClientPostClientHello.3», «.kem»]
    · obtain ⟨th, ht⟩ := transcript_hash_total hT (Transcript_add (.SHA256, td) sh) rfl
      rcases hdh : derive_hk_handles .SHA256 (hdl .KEM) none th
        (set_by_handle s.1 (hdl .KEM) ss) with ⟨r | v, m'⟩
      · simp [cliProg, cliK, kemAns, bKemStep, bStepOn, Function.comp_def, PMF.bind_const, hsk,
          hp, hd, ht, hdh, put_server_hello, ClientPostClientHello, «ClientPostClientHello.1»,
          «ClientPostClientHello.3», «ClientPostClientHello.4», «ClientPostClientHello.5»,
          «.kem», «.hash», Handle, hkGet_run hH dE hdE, hkWhole, cliFin, Except.map]
      · rcases hm : derive_hk_ms .SHA256 ae v.1 v.2.1 m' with r | k
        · simp [cliProg, cliK, kemAns, bKemStep, bStepOn, Function.comp_def, PMF.bind_const,
            hsk, hp, hd, ht, hdh, hm, put_server_hello, ClientPostClientHello,
            «ClientPostClientHello.1», «ClientPostClientHello.3», «ClientPostClientHello.4»,
            «ClientPostClientHello.5», «.kem», «.hash», «.aead», Handle, hkGet_run hH dE hdE,
            hkWhole, cliFin, Except.map]
        · simp [cliProg, cliK, kemAns, bKemStep, bStepOn, Function.comp_def, PMF.bind_const,
            hsk, hp, hd, ht, hdh, hm, put_server_hello, ClientPostClientHello,
            «ClientPostClientHello.0», «ClientPostClientHello.1», «ClientPostClientHello.2»,
            «ClientPostClientHello.3», «ClientPostClientHello.4», «ClientPostClientHello.5»,
            «.kem», «.hash», «.aead», Handle, hkGet_run hH dE hdE, hkWhole, cliFin, Except.map]

omit [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- The program of `put_server_hello` after its decapsulation query asks queries of the guard. -/
theorem allQ_cliK (hHR : HashRange e) (dE : Bytes_T) {R : TLSnames → Prop}
    (hR : R .CHT ∧ R .SHT) (o : CliOut → Out) (l : CSt₂) (sr : Bytes_T) (sh : HandshakeData_T)
    (a : LAG) : AllQ (LPGuard e dE R) (cliK dE o l sr sh a) := by
  unfold cliK
  split
  · split
    · next th hth =>
      obtain ⟨h, rfl⟩ := transcript_hash_range hHR _ rfl th hth
      exact allQ_hkGetProg e dE hR _ h _
    · trivial
  · trivial
  · trivial

/-- **The whole `put_server_hello` under the contract with an invariant.** At a ServerHello of
`ShareEnc` and the invariant `CInv`, the function at the client state read from the table of the
provider is the run of its program. -/
noncomputable def cliThreaded [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e)
    (dE : Bytes_T) (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (hHR : HashRange e)
    (hT : HashTotal) {R : TLSnames → Prop} (hR : R .CHT ∧ R .SHT) (rngK : S → Rng)
    (o : CliOut → Out) :
    ThreadedViaI (bStepL rngK) (LPGuard e dE R) CInv rdC
      (fun (sh : {sh : HandshakeData_T // ShareEnc e sh}) => cliOp o sh.1) where
  prog sh := cliProg dE o sh.1
  guard sh l := by
    cases l with
    | none => trivial
    | some l =>
      simp only [cliProg]
      split
      · next sr ct hp => exact ⟨sh.2 _ sr ct hp, fun a => allQ_cliK hHR dE hR o l sr sh.1 a⟩
      · trivial
  sim sh l s hI := by
    cases l with
    | none => simp [cliOp, cliProg, rdC, PMF.pure_map]
    | some l =>
      obtain ⟨sk, hsk, hrun⟩ := cli_run hH dE hdE hT rngK o sh.1 l s hI
      simp [hrun, PMF.pure_map, cliOp, rdC, hsk]
  pres sh l s hI x hx := by
    cases l with
    | none =>
      simp only [cliProg, OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      exact hI
    | some l =>
      obtain ⟨sk, hsk, hrun⟩ := cli_run hH dE hdE hT rngK o sh.1 l s hI
      rw [hrun, PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      exact hI

/-! ## The game link at the whole functions -/

/-- **The game link of Bertie for a contract with an invariant.** Every adversary of operations
under the contract `ThreadedViaI` at the provider of the extraction `bStepL` and the guard
`LPGuard e dE R` has, at provider states related by `PRel f e` and a local state of the
invariant, the output distribution of its handle form at the model provider `mStepL` with the
scalars of uniform coins. -/
theorem bertie_game_linkI {In L₁ L₂ β : Type} [Fintype S] [Nonempty S]
    (hH : BertieHom G f Sg ks e) (hwE : WExpResp G e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (rngK : S → Rng)
    (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    {R : TLSnames → Prop} {Inv : BSt → L₂ → Prop} {rd : BSt → L₂ → L₁}
    {op : In → L₁ → BSt → PMF ((Out × L₁) × BSt)}
    (T : ThreadedViaI (bStepL rngK) (LPGuard e dE R) Inv rd op) (Adv : OracleAdv In Out β)
    (l : L₂) (s : BSt) (st : PSt Sc W Sec) (hR : PRel f e s st) (hI : Inv s l) :
    (OracleAdv.run (fun (t : L₁ × BSt) i => (op i t.1 t.2).map fun x => (x.1.1, (x.1.2, x.2)))
        Adv (rd s l, s)).map Prod.fst =
      (OracleAdv.run (mStepL G ks e ((PMF.uniformFintype S).map f))
        ((Adv.simulate (fun l i => T.prog i l) l).bind fun x => .ret x.1) st).map Prod.fst :=
  T.game_link (fun s₁ s₂ q hq hR' => lpStepSim hH hwE dE hdE rngK hkg hen s₁ s₂ q hq hR') Adv l s
    st hR hI

omit [Field Sc] [Fintype C] [Nonempty C] in
/-- **The runs of the client programs keep the invariant `CInv`.** `init` returns the index of
the key it appends to the table, at SHA-256 and X25519, without PSK and at a transcript of
SHA-256; `decap` leaves the table and the client state unchanged. -/
theorem client_pres [Fintype S] [Nonempty S] (rngK : S → Rng) (i : ClIn W) (l : Option CSt₂)
    (s : BSt) (hI : CInv s l) :
    ∀ x ∈ (OracleAdv.run (bStepL rngK) (clientProg e i l) s).support, CInv x.2 x.1.2 := by
  intro x hx
  cases i with
  | init ae sa zr sn cr =>
    simp only [clientProg, OracleAdv.run_query, OracleAdv.run_ret, bStepOn, PMF.bind_map,
      Function.comp_def, PMF.mem_support_bind_iff, PMF.support_pure,
      Set.mem_singleton_iff] at hx
    obtain ⟨y, -, rfl⟩ := hx
    rcases hk : (kem_keygen .X25519 (rngK y)).1 with r | ⟨sk, pk⟩
    · simp [bKemStep, hk, CInv]
    · rcases hc : client_hello (.SHA256, ae, sa, .X25519, false, zr) (bytes cr) pk sn none
        with c | ⟨ch, tl⟩
      · simp [bKemStep, hk, hc, CInv]
      · simp [bKemStep, hk, hc, CInv, Transcript_add, Transcript_new, Transcript,
          Hax.struct_update_snd]
  | decap Y =>
    cases l with
    | none =>
      simp only [clientProg, OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      exact hI
    | some l =>
      simp only [clientProg, OracleAdv.run_query, OracleAdv.run_ret, bStepOn, PMF.bind_map,
        Function.comp_def, PMF.mem_support_bind_iff, PMF.support_pure,
        Set.mem_singleton_iff] at hx
      obtain ⟨y, -, rfl⟩ := hx
      grind [bKemStep, CInv]

/-- Outputs of the whole functions and the client operations: the output of `get_server_hello`,
of `put_server_hello`, or of a client operation. -/
abbrev WholeOut : Type := (SrvOut ⊕ CliOut) ⊕ ClOut

/-- **The operations of the join**: `get_server_hello`, `put_server_hello` at a ServerHello of
`ShareEnc`, and the client operations `clientOp`, on the sum of their inputs, with the outputs
injected into `WholeOut`. -/
noncomputable def wholeOp [Fintype S] [Nonempty S] (rngF : Array Int → S → Rng) (rngK : S → Rng)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) :
    (SrvIn W ⊕ {sh : HandshakeData_T // ShareEnc e sh}) ⊕ ClIn W →
      Option ClientPostClientHello_T → BSt →
        PMF ((WholeOut × Option ClientPostClientHello_T) × BSt) :=
  Sum.elim
    (Sum.elim (srvOp rngF e fun o => .inl (.inl o))
      (fun (sh : {sh : HandshakeData_T // ShareEnc e sh}) => cliOp (fun o => .inl (.inr o)) sh.1))
    (fun i l s => (clientOp rngF rngK e i l s).map fun x => ((.inr x.1.1, x.1.2), x.2))

/-- **The whole functions and the client operations under one contract**: the sum of the
contract of `get_server_hello`, the contract of `put_server_hello` and the contract of the client
operations (`client_init` and the decapsulation line), at the invariant `CInv` and the client
state as the local state. -/
noncomputable def wholeThreaded [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e)
    (dE : Bytes_T) (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (hHR : HashRange e)
    (hT : HashTotal) {R : TLSnames → Prop} (hR : R .CHT ∧ R .SHT)
    (rngF : Array Int → S → Rng) (rngK : S → Rng)
    (hfill : ∀ cr x, fill_bytes (rngF cr x) (Hax.repeat_ (0 : Int) (32 : Int)) = (rngK x, cr)) :
    ThreadedViaI (bStepL rngK) (LPGuard e dE R) CInv rdC (wholeOp rngF rngK e) :=
  ((srvThreaded hH dE hdE hHR hR rngF rngK hfill (fun o => Sum.inl (Sum.inl o))
    (fun _ _ _ _ => rfl) (fun _ _ _ _ h => h)).sum
      (cliThreaded hH dE hdE hHR hT hR rngK fun o => Sum.inl (Sum.inr o))).sum
    (((ThreadedViaI.ofP (clientThreaded hH dE R rngF rngK hfill)).strengthen
      (fun _ _ _ => trivial) (fun i l s hI => client_pres rngK i l s hI)).mapOut Sum.inr)

/-- **The game link at the whole `get_server_hello` and `put_server_hello` and the client
operations.** Every adversary of the two extracted functions and of the client operations has,
at provider states related by `PRel f e` and a client state of the invariant `CInv`, the output
distribution of its handle form at the model provider `mStepL` with the scalars of uniform
coins. -/
theorem bertie_whole_game_link {β : Type} [Fintype S] [Nonempty S]
    (hH : BertieHom G f Sg ks e) (hwE : WExpResp G e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (hHR : HashRange e) (hT : HashTotal)
    {R : TLSnames → Prop} (hR : R .CHT ∧ R .SHT) (rngF : Array Int → S → Rng) (rngK : S → Rng)
    (hfill : ∀ cr x, fill_bytes (rngF cr x) (Hax.repeat_ (0 : Int) (32 : Int)) = (rngK x, cr))
    (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    (Adv : OracleAdv ((SrvIn W ⊕ {sh : HandshakeData_T // ShareEnc e sh}) ⊕ ClIn W) WholeOut β)
    (l : Option CSt₂) (s : BSt) (st : PSt Sc W Sec) (hP : PRel f e s st) (hI : CInv s l) :
    (OracleAdv.run (fun (t : Option ClientPostClientHello_T × BSt) i =>
        (wholeOp rngF rngK e i t.1 t.2).map
          fun x => (x.1.1, (x.1.2, x.2))) Adv (rdC s l, s)).map Prod.fst =
      (OracleAdv.run (mStepL G ks e ((PMF.uniformFintype S).map f))
        ((Adv.simulate (fun l i =>
          (wholeThreaded hH dE hdE hHR hT hR rngF rngK hfill).prog i l) l).bind
            fun x => .ret x.1) st).map Prod.fst :=
  bertie_game_linkI hH hwE dE hdE rngK hkg hen
    (wholeThreaded hH dE hdE hHR hT hR rngF rngK hfill) Adv l s st hP hI

end CatCrypt.Crypto.TLS.Bertie.HandleWhole
