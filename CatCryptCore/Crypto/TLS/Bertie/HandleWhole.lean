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
* `ExpandTotal` — the hypothesis that HKDF-Expand-Label at SHA-256 answers the finished, key and
  IV labels at every key
* `PostHello`, `rdP`, `WSt`, `rdW`, `WInv` — the state after ServerHello as local state, filled
  by the read of the values at `CHT` and `SHT` from the store
* `srvOpRd`, `srvProgRd`, `cliOpRd`, `cliProgRd`, `clientOpRd`, `clientProgRd` — the whole
  functions and the client operations with that local state; the programs ask no read
* `wholeThreadedRd` — the sum of their contracts, at every read set

In the second form the state after ServerHello is one slot of the local state. The store holds
one value per name, so each hello function replaces the slot, and an error empties it.

## Main results

* `fk_factors`, `kiv_factors`, `hkMs_factors` — the factorisation through the read
* `hkGet_run` — the run of `hkGetProg` is `derive_hk_handles` followed by `derive_hk_ms`
* `bertie_game_linkI` — the game link of Bertie for a contract with an invariant
* `client_pres` — the runs of the client programs keep `CInv`
* `bertie_whole_game_link` — the game link at the two whole functions and the client operations
* `hkProg_get`, `hkRd_ok` — the values at `CHT` and `SHT` after `derive_hk_handles`, and
  `derive_hk_ms` at its store
* `bertie_whole_game_link_rd` — the game link at the whole functions under the guard with the
  empty read set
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
open CatCrypt.Hax.ReprBridge (vecToArrayInt)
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
  /-- The server random of 32 bytes, entering the extraction as `vecToArrayInt srand`. -/
  srand : Vector UInt8 32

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

/-- **The whole `get_server_hello` of the extraction** at the RNG state
`rngF (vecToArrayInt srand) y` of
uniform coins `y`, with its output injected by `o`; the local state is unchanged. -/
noncomputable def srvOp [Fintype S] [Nonempty S] (rngF : Array Int → S → Rng)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (o : SrvOut → Out) {L₁ : Type} (i : SrvIn W)
    (l : L₁) (s : BSt) : PMF ((Out × L₁) × BSt) :=
  (PMF.uniformFintype S).map fun y =>
    ((o (get_server_hello (i.state e) (rngF (vecToArrayInt i.srand) y) s.1).1, l),
      ((get_server_hello (i.state e) (rngF (vecToArrayInt i.srand) y) s.1).2.2, s.2))

/-- The output of `get_server_hello` from the ServerHello and the handshake keys. -/
noncomputable def srvFin (i : SrvIn W) (sh : HandshakeData_T)
    (r : Except Int (HkMs × Handle_T)) : SrvOut :=
  r.map fun x => (sh, DuplexCipherStateH_new x.1.2.1 0 x.1.1 0,
    ServerPostServerHello i.crand (Hax.into (vecToArrayInt i.srand)) i.cs (i.cert, i.skey, none)
      x.2 x.1.2.2.1 x.1.2.2.2 (Transcript_add (.SHA256, i.tx) sh))

/-- The program of `get_server_hello` after the answer to its encapsulation query. -/
noncomputable def srvK (dE : Bytes_T) (o : SrvOut → Out) {L₂ : Type} (i : SrvIn W) (l : L₂)
    (a : LAG) : OracleAdv LQG LAG (Out × L₂) :=
  match kemAns a with
  | .enc (.ok (_, ct)) =>
    match server_hello i.cs (bytes (vecToArrayInt i.srand)) i.sid ct with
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
is `get_server_hello` at the RNG state of `y`. The random fill is asked of the server random
`vecToArrayInt i.srand` of the input only. -/
theorem srv_step [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (rngF : Array Int → S → Rng) (rngK : S → Rng)
    (o : SrvOut → Out) {L₂ : Type} (i : SrvIn W)
    (hfill : ∀ x, fill_bytes (rngF (vecToArrayInt i.srand) x) (Hax.repeat_ (0 : Int) (32 : Int)) =
      (rngK x, vecToArrayInt i.srand))
    (l : L₂) (s : BSt) (y : S) :
    OracleAdv.run (bStepL rngK)
        (srvK dE o i l (.inl (.inr (bKemStep rngK s y (.encap (e.w i.X))).1)))
        (bKemStep rngK s y (.encap (e.w i.X))).2 =
      PMF.pure ((o (get_server_hello (i.state e) (rngF (vecToArrayInt i.srand) y) s.1).1, l),
        ((get_server_hello (i.state e) (rngF (vecToArrayInt i.srand) y) s.1).2.2, s.2)) := by
  rcases hk : (kem_encap .X25519 (e.w i.X) (rngK y)).1 with r | ⟨ss, ct⟩
  · simp [srvK, kemAns, bKemStep, hk, get_server_hello, hfill, SrvIn.state, SrvIn.cs, «.kem»,
      «ServerPostClientHello.ciphersuite», «.gx»]
  · rcases hs : server_hello (.SHA256, i.ae, i.sa, .X25519, i.pm, i.zr)
      (bytes (vecToArrayInt i.srand)) i.sid ct with r | sh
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

/-- **The run of the program of the whole `get_server_hello`**, at an RNG state whose random fill
gives the server random `vecToArrayInt i.srand` of the input. -/
theorem srv_run [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (rngF : Array Int → S → Rng) (rngK : S → Rng)
    (o : SrvOut → Out) {L₂ : Type} (i : SrvIn W)
    (hfill : ∀ x, fill_bytes (rngF (vecToArrayInt i.srand) x) (Hax.repeat_ (0 : Int) (32 : Int)) =
      (rngK x, vecToArrayInt i.srand))
    (l : L₂) (s : BSt) :
    OracleAdv.run (bStepL rngK) (srvProg e dE o i l) s =
      (PMF.uniformFintype S).map fun y =>
        ((o (get_server_hello (i.state e) (rngF (vecToArrayInt i.srand) y) s.1).1, l),
          ((get_server_hello (i.state e) (rngF (vecToArrayInt i.srand) y) s.1).2.2, s.2)) := by
  simp only [srvProg, OracleAdv.run_query, bStepOn, PMF.bind_map, Function.comp_def,
    srv_step hH dE hdE rngF rngK o i hfill]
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
`rngF (vecToArrayInt v) y` whose random fill gives the server random `vecToArrayInt v` of a
32-byte vector `v` and the state `rngK y`, and at a local state whose read and invariant depend
on the table of secret keys only, the function is the run of its program. -/
noncomputable def srvThreaded [Fintype S] [Nonempty S] {L₁ L₂ : Type}
    (hH : BertieHom G f Sg ks e) (dE : Bytes_T) (hdE : BertieDeps.hash .SHA256 #[] = .ok dE)
    (hHR : HashRange e) {R : TLSnames → Prop} (hR : R .CHT ∧ R .SHT)
    (rngF : Array Int → S → Rng) (rngK : S → Rng)
    (hfill : ∀ (v : Vector UInt8 32) x, fill_bytes (rngF (vecToArrayInt v) x)
      (Hax.repeat_ (0 : Int) (32 : Int)) = (rngK x, vecToArrayInt v))
    (o : SrvOut → Out) {Inv : BSt → L₂ → Prop} {rd : BSt → L₂ → L₁}
    (hrd : ∀ m m' tbl l, rd (m, tbl) l = rd (m', tbl) l)
    (hInv : ∀ m m' tbl l, Inv (m, tbl) l → Inv (m', tbl) l) :
    ThreadedViaI (bStepL rngK) (LPGuard e dE R) Inv rd (srvOp rngF e o) where
  prog := srvProg e dE o
  guard i l := ⟨⟨i.X, rfl⟩, fun a => allQ_srvK hHR dE hR o i l a⟩
  sim i l s _ := by
    obtain ⟨m, tbl⟩ := s
    simp only [srvOp, srv_run hH dE hdE rngF rngK o i (hfill i.srand), PMF.map_comp,
      Function.comp_def, hrd _ m tbl l]
  pres i l s hI x hx := by
    obtain ⟨m, tbl⟩ := s
    rw [srv_run hH dE hdE rngF rngK o i (hfill i.srand), PMF.mem_support_map_iff] at hx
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
    · rcases hc : client_hello (.SHA256, ae, sa, .X25519, false, zr) (bytes (vecToArrayInt cr))
        pk sn none with c | ⟨ch, tl⟩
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
    (hfill : ∀ (v : Vector UInt8 32) x, fill_bytes (rngF (vecToArrayInt v) x)
      (Hax.repeat_ (0 : Int) (32 : Int)) = (rngK x, vecToArrayInt v)) :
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
    (hfill : ∀ (v : Vector UInt8 32) x, fill_bytes (rngF (vecToArrayInt v) x)
      (Hax.repeat_ (0 : Int) (32 : Int)) = (rngK x, vecToArrayInt v))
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

/-! ## The store after `derive_hk_handles` -/

/-- An expand step leaves the value at the handle of another name. -/
theorem XPD_get_ne (hH : BertieHom G f Sg ks e) (m : TLSkeyscheduler_T) (n a k : TLSnames)
    (args : Bytes_T) (hk : k ≠ n) :
    BertieDeps.get (XPD m n 0 (hdl a) true args).2 (hdl k) = BertieDeps.get m (hdl k) := by
  simp only [XPD, xpd_angle, Handle, KeySchedule_set, «.keys», «.name», «Handle.alg», «.level»]
  repeat' split
  all_goals simp [hH.get_insert, hk]

/-- A successful expand step stores a value at the handle of its name. -/
theorem XPD_get_self (hH : BertieHom G f Sg ks e) (m : TLSkeyscheduler_T) (n a : TLSnames)
    (args : Bytes_T) (v : Handle_T) (h : (XPD m n 0 (hdl a) true args).1 = .ok v) :
    ∃ b, BertieDeps.get (XPD m n 0 (hdl a) true args).2 (hdl n) = some b := by
  simp only [XPD, xpd_angle, Handle, KeySchedule_set, «.keys», «.name», «Handle.alg»,
    «.level»] at h ⊢
  repeat' split at h
  all_goals simp_all [hH.get_insert]

/-- An extract step leaves the value at the handle of another name. -/
theorem XTR_get_ne (hH : BertieHom G f Sg ks e) (m : TLSkeyscheduler_T) (n a b k : TLSnames)
    (hk : k ≠ n) :
    BertieDeps.get (XTR m 0 n (hdl a) (hdl b)).2 (hdl k) = BertieDeps.get m (hdl k) := by
  simp only [XTR, xtr_angle, Handle, KeySchedule_set, «.keys», «.name», «Handle.alg», «.level»,
    Hax.clone]
  repeat' split
  all_goals simp [hH.get_insert, hk]

/-- The write of a public constant leaves the value at the handle of another name. -/
theorem pubStep_get_ne (hH : BertieHom G f Sg ks e) (m : TLSkeyscheduler_T)
    (c : HandleThread.PubC)
    (k : TLSnames) (hk : k ≠ pubName c) :
    BertieDeps.get (HandleThread.pubStep c .SHA256 m).2 (hdl k) = BertieDeps.get m (hdl k) := by
  cases c <;> simp_all [HandleThread.pubStep, zero_salt, no_psk, zero_ikm, set_by_handle,
    KeySchedule_set, Handle, «.keys», «.name», «Handle.alg», «.level», hH.get_insert, pubName]

/-- The run of a program after a check of an answer. -/
theorem run_onOk {β : Type} (a : Except Int Handle_T)
    (k : KProg LQ (Except Int Handle_T) (Except Int β)) (m : TLSkeyscheduler_T) :
    KProg.run lStep (onOk a k) m = match a with
      | .ok _ => KProg.run lStep k m
      | .error r => (.error r, m) := by
  cases a <;> rfl

/-- **The keys of `CHT` and `SHT` after `derive_hk_handles`.** A successful run of the program of
`derive_hk_handles` leaves values at the handles of `CHT` and `SHT`. -/
theorem hkProg_get (hH : BertieHom G f Sg ks e) (dE t : Bytes_T) (m : TLSkeyscheduler_T)
    (v : Handle_T × Handle_T × Handle_T) (h : ((hkProg dE t).run lStep m).1 = .ok v) :
    (∃ c, bGet (((hkProg dE t).run lStep m).2, []) .CHT = some c) ∧
      ∃ c, bGet (((hkProg dE t).run lStep m).2, []) .SHT = some c := by
  simp only [hkProg, KProg.run, lStep, bStep, run_onOk, bGet] at h ⊢
  rcases h1 : XTR (HandleThread.pubStep .zeroSalt .SHA256
      (HandleThread.pubStep .noPsk .SHA256 m).2).2 0 .ES (hdl .PSK) (hdl .ZeroSalt)
    with ⟨a1 | a1, m3⟩ <;> simp only [h1] at h ⊢
  · simp at h
  rcases h2 : XPD m3 .ESalt 0 (hdl .ES) true dE with ⟨a2 | a2, m4⟩ <;>
    simp only [h2] at h ⊢
  · simp at h
  rcases h3 : XTR m4 0 .HS (hdl .KEM) (hdl .ESalt) with ⟨a3 | a3, m5⟩ <;>
    simp only [h3] at h ⊢
  · simp at h
  rcases h4 : XPD m5 .CHT 0 (hdl .HS) true t with ⟨a4 | a4, m6⟩ <;>
    simp only [h4] at h ⊢
  · simp at h
  rcases h5 : XPD m6 .SHT 0 (hdl .HS) true t with ⟨a5 | a5, m7⟩ <;>
    simp only [h5] at h ⊢
  · simp at h
  rcases h6 : XPD m7 .HSalt 0 (hdl .HS) true dE with ⟨a6 | a6, m8⟩ <;>
    simp only [h6] at h ⊢
  · simp at h
  rcases h8 : XTR (HandleThread.pubStep .zeroIkm .SHA256 m8).2 0 .AS (hdl .ZeroIKM) (hdl .HSalt)
    with ⟨a8 | a8, m10⟩ <;> simp only [h8] at h ⊢
  · simp at h
  have g8c := XTR_get_ne hH (HandleThread.pubStep .zeroIkm .SHA256 m8).2 .AS .ZeroIKM .HSalt
    .CHT (by decide)
  have g8s := XTR_get_ne hH (HandleThread.pubStep .zeroIkm .SHA256 m8).2 .AS .ZeroIKM .HSalt
    .SHT (by decide)
  have g7c := pubStep_get_ne hH m8 .zeroIkm .CHT (by decide)
  have g7s := pubStep_get_ne hH m8 .zeroIkm .SHT (by decide)
  have g6c := XPD_get_ne hH m7 .HSalt .HS .CHT dE (by decide)
  have g6s := XPD_get_ne hH m7 .HSalt .HS .SHT dE (by decide)
  have g5c := XPD_get_ne hH m6 .SHT .HS .CHT t (by decide)
  have g5s := XPD_get_self hH m6 .SHT .HS t a5 (by rw [h5])
  have g4c := XPD_get_self hH m5 .CHT .HS t a4 (by rw [h4])
  rw [h8] at g8c g8s
  rw [h6] at g6c g6s
  rw [h5] at g5c g5s
  rw [h4] at g4c
  refine ⟨?_, ?_⟩
  · rw [g8c, g7c, g6c, g5c]
    exact g4c
  · rw [g8s, g7s, g6s]
    exact g5s

/-! ## The whole functions with the state after ServerHello as local state -/

/-- **HKDF-Expand-Label at SHA-256 answers the finished, key and IV labels** at every key. -/
def ExpandTotal : Prop :=
  ∀ (ae : AeadAlgorithm) (c s : Bytes_T), ∃ k, hkMsV ae (some c) (some s) = .ok k

/-- **The handshake keys after `derive_hk_handles`.** At a HKDF-Expand-Label that answers every
key, a successful `derive_hk_handles` returns the handles of `CHT`, `SHT` and `AS`, and
`derive_hk_ms` at its store succeeds with the handshake keys of the values at `CHT` and `SHT`. -/
theorem hkRd_ok (hH : BertieHom G f Sg ks e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (hX : ExpandTotal) (ae : AeadAlgorithm)
    (t : Bytes_T) (m : TLSkeyscheduler_T) (v : Handle_T × Handle_T × Handle_T)
    (m' : TLSkeyscheduler_T) (tbl : List Bytes_T)
    (h : derive_hk_handles .SHA256 (hdl .KEM) none t m = (.ok v, m')) :
    ∃ k, derive_hk_ms .SHA256 ae v.1 v.2.1 m' = .ok k ∧
      hkMsV ae (bGet (m', tbl) .CHT) (bGet (m', tbl) .SHT) = .ok k ∧
      v = (hdl .CHT, hdl .SHT, hdl .AS) := by
  rw [hk_run dE hdE] at h
  have hv := hkProg_ok dE t m v (by rw [h])
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hkProg_get hH dE t m v (by rw [h])
  rw [h] at hc hd
  simp only [bGet] at hc hd ⊢
  obtain ⟨k, hk⟩ := hX ae c d
  subst hv
  exact ⟨k, by rw [hkMs_factors hH, hc, hd, hk], by rw [hc, hd, hk], rfl⟩

/-- The state after ServerHello: the cipher states, and the server state or the client state. -/
abbrev PostHello : Type := Duplex × (ServerPostServerHello_T ⊕ ClientPostServerHello_T)

/-- The handle form of the state after ServerHello: the AEAD algorithm of the ciphersuite and the
assembly of the state from the handshake keys. -/
abbrev PostHelloH : Type := AeadAlgorithm × (HkMs → PostHello)

/-- **The read of the state after ServerHello**: the handshake keys of the values at `CHT` and
`SHT`, assembled by the handle form; no state if the keys fail. -/
noncomputable def rdP (s : BSt) : Option PostHelloH → Option PostHello
  | some h => (hkMsV h.1 (bGet s .CHT) (bGet s .SHT)).toOption.map h.2
  | none => none

/-- The local state of the whole functions: the client state after ClientHello and the state
after ServerHello. -/
abbrev WSt : Type := Option ClientPostClientHello_T × Option PostHello

/-- The handle form of `WSt`. -/
abbrev WStH : Type := Option CSt₂ × Option PostHelloH

/-- **The read of the local state**: `rdC` for the client state, `rdP` for the state after
ServerHello. -/
noncomputable def rdW (s : BSt) (l : WStH) : WSt := (rdC s l.1, rdP s l.2)

/-- The invariant of the local state: `CInv` of the client state. -/
def WInv (s : BSt) (l : WStH) : Prop := CInv s l.1

/-- The server state after ServerHello from the handshake keys. -/
noncomputable def srvFill (i : SrvIn W) (sh : HandshakeData_T) (ms : Handle_T) (k : HkMs) :
    PostHello :=
  (DuplexCipherStateH_new k.2.1 0 k.1 0, .inl (ServerPostServerHello i.crand
    (Hax.into (vecToArrayInt i.srand)) i.cs (i.cert, i.skey, none) ms k.2.2.1 k.2.2.2
    (Transcript_add (.SHA256, i.tx) sh)))

/-- **The whole `get_server_hello` with its state as local state.** At the RNG state
`rngF (vecToArrayInt srand) y` of uniform coins `y`, the ServerHello or the error goes to the
output through `o`; the cipher states and the server state after ServerHello replace the state
after ServerHello of
the local state, which is empty after an error. -/
noncomputable def srvOpRd [Fintype S] [Nonempty S] (rngF : Array Int → S → Rng)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (o : Except Int HandshakeData_T → Out)
    (i : SrvIn W) (l : WSt) (s : BSt) : PMF ((Out × WSt) × BSt) :=
  (PMF.uniformFintype S).map fun y =>
    ((o ((get_server_hello (i.state e) (rngF (vecToArrayInt i.srand) y) s.1).1.map (·.1)),
      (l.1, (get_server_hello (i.state e) (rngF (vecToArrayInt i.srand) y) s.1).1.toOption.map
        fun x => (x.2.1, .inl x.2.2))),
      ((get_server_hello (i.state e) (rngF (vecToArrayInt i.srand) y) s.1).2.2, s.2))

/-- The program of `get_server_hello` with its state as local state, after the answer to its
encapsulation query. -/
noncomputable def srvKRd (dE : Bytes_T) (o : Except Int HandshakeData_T → Out) (i : SrvIn W)
    (c : Option CSt₂) (a : LAG) : OracleAdv LQG LAG (Out × WStH) :=
  match kemAns a with
  | .enc (.ok (_, ct)) =>
    match server_hello i.cs (bytes (vecToArrayInt i.srand)) i.sid ct with
    | .ok sh =>
      match Transcript_transcript_hash (Transcript_add (.SHA256, i.tx) sh) with
      | .ok th => liftK (.error INCORRECT_STATE) (fun r => match r with
          | .ok v => (o (.ok sh), (c, some (i.ae, srvFill i sh v.2.2)))
          | .error x => (o (.error x), (c, none))) (hkProg dE th)
      | .error r => .ret (o (.error r), (c, none))
    | .error r => .ret (o (.error r), (c, none))
  | .enc (.error r) => .ret (o (.error r), (c, none))
  | _ => .ret (o (.error INCORRECT_STATE), (c, none))

/-- **The program of the whole `get_server_hello` with its state as local state**: the
encapsulation query, the ServerHello from the ciphertext, and the program of `derive_hk_handles`
at the hash of the transcript; it asks no read. -/
noncomputable def srvProgRd (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (dE : Bytes_T)
    (o : Except Int HandshakeData_T → Out) (i : SrvIn W) (l : WStH) :
    OracleAdv LQG LAG (Out × WStH) :=
  .query (.inl (.inr (.encap (e.w i.X)))) (srvKRd dE o i l.1)

/-- The program of `get_server_hello` after its encapsulation step at the coins `y`, read by
`rdW`, is `srvOpRd` at `y`. The random fill is asked of the server random `vecToArrayInt i.srand`
of the input only. -/
theorem srvRd_step [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (hX : ExpandTotal) (rngF : Array Int → S → Rng)
    (rngK : S → Rng) (o : Except Int HandshakeData_T → Out) (i : SrvIn W)
    (hfill : ∀ x, fill_bytes (rngF (vecToArrayInt i.srand) x) (Hax.repeat_ (0 : Int) (32 : Int)) =
      (rngK x, vecToArrayInt i.srand))
    (l : WStH) (s : BSt) (y : S) :
    (OracleAdv.run (bStepL rngK)
        (srvKRd dE o i l.1 (.inl (.inr (bKemStep rngK s y (.encap (e.w i.X))).1)))
        (bKemStep rngK s y (.encap (e.w i.X))).2).map (fun x => ((x.1.1, rdW x.2 x.1.2), x.2)) =
      PMF.pure ((o ((get_server_hello (i.state e) (rngF (vecToArrayInt i.srand) y)
          s.1).1.map (·.1)),
        (rdC s l.1, (get_server_hello (i.state e) (rngF (vecToArrayInt i.srand) y)
          s.1).1.toOption.map fun x => (x.2.1, .inl x.2.2))),
        ((get_server_hello (i.state e) (rngF (vecToArrayInt i.srand) y) s.1).2.2, s.2)) := by
  rcases hk : (kem_encap .X25519 (e.w i.X) (rngK y)).1 with r | ⟨ss, ct⟩
  · simp [srvKRd, kemAns, bKemStep, hk, get_server_hello, hfill, SrvIn.state, SrvIn.cs, «.kem»,
      «ServerPostClientHello.ciphersuite», «.gx», rdW, rdP, rdC, PMF.pure_map, Except.map,
      Except.toOption]
  · rcases hs : server_hello (.SHA256, i.ae, i.sa, .X25519, i.pm, i.zr)
      (bytes (vecToArrayInt i.srand)) i.sid ct with r | sh
    · simp [srvKRd, kemAns, bKemStep, hk, hs, get_server_hello, hfill, SrvIn.state, SrvIn.cs,
        «.kem», «ServerPostClientHello.ciphersuite», «.gx», «.session_id», «.hash», Handle,
        rdW, rdP, rdC, PMF.pure_map, Except.map, Except.toOption]
    · rcases ht : Transcript_transcript_hash (Transcript_add (.SHA256, i.tx) sh) with r | th
      · simp [srvKRd, kemAns, bKemStep, hk, hs, ht, get_server_hello, hfill, SrvIn.state,
          SrvIn.cs, «.kem», «ServerPostClientHello.ciphersuite», «.gx», «.session_id», «.hash»,
          «ServerPostClientHello.transcript», Handle, rdW, rdP, rdC, PMF.pure_map, Except.map,
          Except.toOption]
      · rcases hd : derive_hk_handles .SHA256 (hdl .KEM) none th
          (set_by_handle s.1 (hdl .KEM) ss) with ⟨r | v, m'⟩
        · simp [srvKRd, kemAns, bKemStep, hk, hs, ht, hd, get_server_hello, hfill, SrvIn.state,
            SrvIn.cs, «.kem», «ServerPostClientHello.ciphersuite», «.gx», «.session_id»,
            «.hash», «ServerPostClientHello.transcript», «ServerInfo.psk_opt»,
            «ServerPostClientHello.server», Hax.clone, Handle, run_liftK, ← hk_run dE hdE,
            rdW, rdP, rdC, PMF.pure_map, Except.map, Except.toOption]
        · obtain ⟨k, hm, hr, rfl⟩ := hkRd_ok hH dE hdE hX i.ae th _ v m' s.2 hd
          simp [srvKRd, kemAns, bKemStep, hk, hs, ht, hd, hm, hr, get_server_hello, hfill,
            SrvIn.state, SrvIn.cs, «.kem», «ServerPostClientHello.ciphersuite», «.gx»,
            «.session_id», «.hash», «.aead», «ServerPostClientHello.transcript»,
            «ServerInfo.psk_opt», «ServerPostClientHello.server», Hax.clone,
            «.client_randomness», Handle, run_liftK, ← hk_run dE hdE, rdW, rdP, rdC,
            PMF.pure_map, Except.map, Except.toOption, srvFill]

omit [Field Sc] [Fintype C] [Nonempty C] in
/-- The runs of the program of `get_server_hello` after its encapsulation query keep the table
of secret keys and the client state. -/
theorem srvKRd_support [Fintype S] [Nonempty S] (dE : Bytes_T) (rngK : S → Rng)
    (o : Except Int HandshakeData_T → Out) (i : SrvIn W) (c : Option CSt₂) (a : LAG) (s : BSt) :
    ∀ x ∈ (OracleAdv.run (bStepL rngK) (srvKRd dE o i c a) s).support,
      x.2.2 = s.2 ∧ x.1.2.1 = c := by
  intro x hx
  unfold srvKRd at hx
  repeat' split at hx
  all_goals simp_all [run_liftK]
  split <;> rfl

omit [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- The program of `get_server_hello` after its encapsulation query asks queries of the guard at
every read set. -/
theorem allQ_srvKRd (hHR : HashRange e) (dE : Bytes_T) (R : TLSnames → Prop)
    (o : Except Int HandshakeData_T → Out) (i : SrvIn W) (c : Option CSt₂) (a : LAG) :
    AllQ (LPGuard e dE R) (srvKRd dE o i c a) := by
  unfold srvKRd
  split
  · split
    · split
      · next th hth =>
        obtain ⟨h, rfl⟩ := transcript_hash_range hHR _ rfl th hth
        exact allQ_liftK e R _ _ _ (all_hkProg e dE h)
      · trivial
    · trivial
  · trivial
  · trivial

/-- **The whole `get_server_hello` under the contract with its state as local state.** The
program asks no read of a key by name, so the contract holds at every read set `R`. -/
noncomputable def srvThreadedRd [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e)
    (dE : Bytes_T) (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (hHR : HashRange e)
    (hX : ExpandTotal) (R : TLSnames → Prop) (rngF : Array Int → S → Rng) (rngK : S → Rng)
    (hfill : ∀ (v : Vector UInt8 32) x, fill_bytes (rngF (vecToArrayInt v) x)
      (Hax.repeat_ (0 : Int) (32 : Int)) = (rngK x, vecToArrayInt v))
    (o : Except Int HandshakeData_T → Out) :
    ThreadedViaI (bStepL rngK) (LPGuard e dE R) WInv rdW (srvOpRd rngF e o) where
  prog := srvProgRd e dE o
  guard i l := ⟨⟨i.X, rfl⟩, fun a => allQ_srvKRd hHR dE R o i l.1 a⟩
  sim i l s _ := by
    simp only [srvProgRd, OracleAdv.run_query, bStepOn, PMF.bind_map, PMF.map_bind,
      Function.comp_def, srvRd_step hH dE hdE hX rngF rngK o i (hfill i.srand)]
    simp only [srvOpRd, rdW]
    rw [← PMF.bind_pure_comp]
    rfl
  pres i l s hI x hx := by
    simp only [srvProgRd, OracleAdv.run_query, bStepOn, PMF.bind_map, Function.comp_def,
      PMF.mem_support_bind_iff] at hx
    obtain ⟨y, -, hx⟩ := hx
    obtain ⟨h1, h2⟩ := srvKRd_support dE rngK o i l.1 _ _ x hx
    have h3 : (bKemStep rngK s y (.encap (e.w i.X))).2.2 = s.2 := by
      simp only [bKemStep]
      split <;> rfl
    simp only [WInv, CInv] at hI ⊢
    grind

/-- The client state after ServerHello from the handshake keys. -/
noncomputable def cliFill (l : CSt₂) (sr : Bytes_T) (sh : HandshakeData_T) (ms : Handle_T)
    (k : HkMs) : PostHello :=
  (DuplexCipherStateH_new k.1 0 k.2.1 0, .inr (ClientPostServerHello l.2.1 sr l.2.2.1 l.2.2.2.1
    ms k.2.2.1 k.2.2.2 (Transcript_add (.SHA256, l.2.2.2.2.2.2) sh)))

/-- **The whole `put_server_hello` with its state as local state**, at the client state of the
local state: success or the error goes to the output through `o`; the cipher states and the
client state after ServerHello replace the state after ServerHello of the local state, which is
empty after an error. Without a client state the local state is unchanged. -/
noncomputable def cliOpRd (o : Except Int Unit → Out) (sh : HandshakeData_T) :
    WSt → BSt → PMF ((Out × WSt) × BSt)
  | (some c, _), s =>
    PMF.pure ((o ((put_server_hello sh c s.1).1.map fun _ => ()),
      (some c, (put_server_hello sh c s.1).1.toOption.map fun x => (x.1, .inr x.2))),
      ((put_server_hello sh c s.1).2, s.2))
  | (none, p), s => PMF.pure ((o (.error INCORRECT_STATE), (none, p)), s)

/-- The program of `put_server_hello` with its state as local state, after the answer to its
decapsulation query. -/
noncomputable def cliKRd (dE : Bytes_T) (o : Except Int Unit → Out) (l : CSt₂) (sr : Bytes_T)
    (sh : HandshakeData_T) (a : LAG) : OracleAdv LQG LAG (Out × WStH) :=
  match kemAns a with
  | .dec (.ok _) =>
    match Transcript_transcript_hash (Transcript_add (.SHA256, l.2.2.2.2.2.2) sh) with
    | .ok th => liftK (.error INCORRECT_STATE) (fun r => match r with
        | .ok v => (o (.ok ()), (some l, some (l.2.2.1.2.1, cliFill l sr sh v.2.2)))
        | .error x => (o (.error x), (some l, none))) (hkProg dE th)
    | .error r => .ret (o (.error r), (some l, none))
  | .dec (.error r) => .ret (o (.error r), (some l, none))
  | _ => .ret (o (.error INCORRECT_STATE), (some l, none))

/-- **The program of the whole `put_server_hello` with its state as local state**: the parse of
the ServerHello, the decapsulation query at the index of the handle form, and the program of
`derive_hk_handles` at the hash of the transcript; it asks no read. -/
noncomputable def cliProgRd (dE : Bytes_T) (o : Except Int Unit → Out) (sh : HandshakeData_T) :
    WStH → OracleAdv LQG LAG (Out × WStH)
  | (some l, _) =>
    match parse_server_hello l.2.2.1 sh with
    | .ok (sr, ct) => .query (.inl (.inr (.decap l.1 ct))) (cliKRd dE o l sr sh)
    | .error r => .ret (o (.error r), (some l, none))
  | (none, p) => .ret (o (.error INCORRECT_STATE), (none, p))

/-- **The run of the program of the whole `put_server_hello`**, read by `rdW`, at a client state
of the invariant is `cliOpRd` at the client state read from the table. -/
theorem cliRd_run [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (hT : HashTotal) (hX : ExpandTotal)
    (rngK : S → Rng) (o : Except Int Unit → Out) (sh : HandshakeData_T) (l : WStH) (s : BSt)
    (hI : WInv s l) :
    cliOpRd o sh (rdW s l) s =
      (OracleAdv.run (bStepL rngK) (cliProgRd dE o sh l) s).map
        fun x => ((x.1.1, rdW x.2 x.1.2), x.2) := by
  obtain ⟨c, p⟩ := l
  cases c with
  | none => simp [cliOpRd, cliProgRd, rdW, rdC, PMF.pure_map]
  | some l =>
    obtain ⟨j, cr, ⟨ha, ae, sa, kem, pm, zr⟩, si, psk, ⟨ta, td⟩⟩ := l
    obtain ⟨hj, h1, h2, h3, h4⟩ := hI _ rfl
    dsimp only at hj h1 h2 h3 h4
    subst h1 h2 h3 h4
    have hsk := List.getElem?_eq_getElem hj
    rcases hp : parse_server_hello (.SHA256, ae, sa, .X25519, pm, zr) sh with r | ⟨sr, ct⟩
    · simp [cliOpRd, cliProgRd, rdW, rdC, rdP, hsk, hp, put_server_hello,
        ClientPostClientHello, «ClientPostClientHello.1», PMF.pure_map, Except.map,
        Except.toOption]
    · rcases hd : kem_decap .X25519 ct s.2[j] with r | ss
      · simp [cliOpRd, cliProgRd, cliKRd, kemAns, bKemStep, bStepOn, Function.comp_def,
          PMF.bind_const, hsk, hp, hd, put_server_hello, ClientPostClientHello,
          «ClientPostClientHello.1», «ClientPostClientHello.3», «.kem», rdW, rdC, rdP,
          PMF.pure_map, Except.map, Except.toOption]
      · obtain ⟨th, ht⟩ := transcript_hash_total hT (Transcript_add (.SHA256, td) sh) rfl
        rcases hdh : derive_hk_handles .SHA256 (hdl .KEM) none th
          (set_by_handle s.1 (hdl .KEM) ss) with ⟨r | v, m'⟩
        · simp [cliOpRd, cliProgRd, cliKRd, kemAns, bKemStep, bStepOn, Function.comp_def,
            PMF.bind_const, hsk, hp, hd, ht, hdh, put_server_hello, ClientPostClientHello,
            «ClientPostClientHello.1», «ClientPostClientHello.3», «ClientPostClientHello.4»,
            «ClientPostClientHello.5», «.kem», «.hash», Handle, run_liftK, ← hk_run dE hdE,
            rdW, rdC, rdP, PMF.pure_map, Except.map, Except.toOption]
        · obtain ⟨k, hm, hr, rfl⟩ := hkRd_ok hH dE hdE hX ae th _ v m' s.2 hdh
          simp [cliOpRd, cliProgRd, cliKRd, kemAns, bKemStep, bStepOn, Function.comp_def,
            PMF.bind_const, hsk, hp, hd, ht, hdh, hm, hr, put_server_hello,
            ClientPostClientHello, «ClientPostClientHello.0», «ClientPostClientHello.1»,
            «ClientPostClientHello.2», «ClientPostClientHello.3», «ClientPostClientHello.4»,
            «ClientPostClientHello.5», «.kem», «.hash», «.aead», Handle, run_liftK,
            ← hk_run dE hdE, rdW, rdC, rdP, PMF.pure_map, Except.map, Except.toOption, cliFill]

omit [Field Sc] [Fintype C] [Nonempty C] in
/-- The runs of the program of `put_server_hello` keep the table of secret keys and the client
state. -/
theorem cliProgRd_support [Fintype S] [Nonempty S] (dE : Bytes_T) (rngK : S → Rng)
    (o : Except Int Unit → Out) (sh : HandshakeData_T) (l : WStH) (s : BSt) :
    ∀ x ∈ (OracleAdv.run (bStepL rngK) (cliProgRd dE o sh l) s).support,
      x.2.2 = s.2 ∧ x.1.2.1 = l.1 := by
  intro x hx
  obtain ⟨c, p⟩ := l
  cases c with
  | none =>
    simp only [cliProgRd, OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨rfl, rfl⟩
  | some l =>
    simp only [cliProgRd] at hx
    split at hx
    · simp only [OracleAdv.run_query, bStepOn, PMF.bind_map, Function.comp_def,
        PMF.mem_support_bind_iff] at hx
      obtain ⟨y, -, hx⟩ := hx
      have h3 : ∀ ct, (bKemStep rngK s y (.decap l.1 ct)).2.2 = s.2 := by
        intro ct
        simp only [bKemStep]
        repeat' split
        all_goals rfl
      unfold cliKRd at hx
      repeat' split at hx
      all_goals simp_all [run_liftK]
      split <;> rfl
    · simp_all

omit [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- The program of `put_server_hello` after its decapsulation query asks queries of the guard at
every read set. -/
theorem allQ_cliKRd (hHR : HashRange e) (dE : Bytes_T) (R : TLSnames → Prop)
    (o : Except Int Unit → Out) (l : CSt₂) (sr : Bytes_T) (sh : HandshakeData_T) (a : LAG) :
    AllQ (LPGuard e dE R) (cliKRd dE o l sr sh a) := by
  unfold cliKRd
  split
  · split
    · next th hth =>
      obtain ⟨h, rfl⟩ := transcript_hash_range hHR _ rfl th hth
      exact allQ_liftK e R _ _ _ (all_hkProg e dE h)
    · trivial
  · trivial
  · trivial

/-- **The whole `put_server_hello` under the contract with its state as local state**, at a
ServerHello of `ShareEnc`. The program asks no read of a key by name, so the contract holds at
every read set `R`. -/
noncomputable def cliThreadedRd [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e)
    (dE : Bytes_T) (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (hHR : HashRange e)
    (hT : HashTotal) (hX : ExpandTotal) (R : TLSnames → Prop) (rngK : S → Rng)
    (o : Except Int Unit → Out) :
    ThreadedViaI (bStepL rngK) (LPGuard e dE R) WInv rdW
      (fun (sh : {sh : HandshakeData_T // ShareEnc e sh}) => cliOpRd o sh.1) where
  prog sh := cliProgRd dE o sh.1
  guard sh l := by
    obtain ⟨c, p⟩ := l
    cases c with
    | none => trivial
    | some l =>
      simp only [cliProgRd]
      split
      · next sr ct hp => exact ⟨sh.2 _ sr ct hp, fun a => allQ_cliKRd hHR dE R o l sr sh.1 a⟩
      · trivial
  sim sh l s hI := cliRd_run hH dE hdE hT hX rngK o sh.1 l s hI
  pres sh l s hI x hx := by
    obtain ⟨h1, h2⟩ := cliProgRd_support dE rngK o sh.1 l s x hx
    simp only [WInv, CInv] at hI ⊢
    grind

/-- The client operations with the state after ServerHello as a further local state, which they
leave unchanged. -/
noncomputable def clientOpRd [Fintype S] [Nonempty S] (rngF : Array Int → S → Rng)
    (rngK : S → Rng) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (o : ClOut → Out)
    (i : ClIn W) (l : WSt) (s : BSt) : PMF ((Out × WSt) × BSt) :=
  (clientOp rngF rngK e i l.1 s).map fun x => ((o x.1.1, (x.1.2, l.2)), x.2)

/-- The programs of the client operations with the handle form of the state after ServerHello as
a further local state. -/
noncomputable def clientProgRd (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (o : ClOut → Out)
    (i : ClIn W) (l : WStH) : OracleAdv LQG LAG (Out × WStH) :=
  (clientProg e i l.1).bind fun x => .ret (o x.1, (x.2, l.2))

/-- The runs of the client programs leave the values at `CHT` and `SHT`. -/
theorem client_get [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e) (rngK : S → Rng)
    (i : ClIn W) (l : Option CSt₂) (s : BSt) :
    ∀ x ∈ (OracleAdv.run (bStepL rngK) (clientProg e i l) s).support,
      bGet x.2 .CHT = bGet s .CHT ∧ bGet x.2 .SHT = bGet s .SHT := by
  intro x hx
  cases i with
  | init ae sa zr sn cr =>
    simp only [clientProg, OracleAdv.run_query, OracleAdv.run_ret, bStepOn, PMF.bind_map,
      Function.comp_def, PMF.mem_support_bind_iff, PMF.support_pure,
      Set.mem_singleton_iff] at hx
    obtain ⟨y, -, rfl⟩ := hx
    simp only [bKemStep]
    split <;> simp [bGet]
  | decap Y =>
    cases l with
    | none =>
      simp only [clientProg, OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨rfl, rfl⟩
    | some l =>
      simp only [clientProg, OracleAdv.run_query, OracleAdv.run_ret, bStepOn, PMF.bind_map,
        Function.comp_def, PMF.mem_support_bind_iff, PMF.support_pure,
        Set.mem_singleton_iff] at hx
      obtain ⟨y, -, rfl⟩ := hx
      simp only [bKemStep]
      repeat' split
      all_goals simp [bGet, set_by_handle, KeySchedule_set, «.keys», «.name», «Handle.alg»,
        «.level», hH.get_insert]

/-- **The client operations under the contract with the state after ServerHello as local
state.** -/
noncomputable def clientThreadedRd [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e)
    (dE : Bytes_T) (R : TLSnames → Prop) (rngF : Array Int → S → Rng) (rngK : S → Rng)
    (hfill : ∀ (v : Vector UInt8 32) x, fill_bytes (rngF (vecToArrayInt v) x)
      (Hax.repeat_ (0 : Int) (32 : Int)) = (rngK x, vecToArrayInt v))
    (o : ClOut → Out) :
    ThreadedViaI (bStepL rngK) (LPGuard e dE R) WInv rdW (clientOpRd rngF rngK e o) where
  prog := clientProgRd e o
  guard i l := AllQ.bind ((clientThreaded hH dE R rngF rngK hfill).guard i l.1) fun _ => trivial
  sim i l s _ := by
    have hs := (clientThreaded hH dE R rngF rngK hfill).sim i l.1 s
    simp only [clientThreaded] at hs
    simp only [clientOpRd, clientProgRd, rdW, hs, run_bind_ret_map, PMF.map_comp,
      Function.comp_def]
    simp only [PMF.map]
    refine PMF.bind_congr_support _ _ _ fun x hx => ?_
    obtain ⟨h1, h2⟩ := client_get hH rngK i l.1 s x hx
    simp [rdP, h1, h2]
  pres i l s hI x hx := by
    rw [clientProgRd, run_bind_ret_map, PMF.mem_support_map_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact client_pres rngK i l.1 s hI y hy

/-- Outputs of the whole functions with their states as local state: the ServerHello, the
success of `put_server_hello`, or the output of a client operation. -/
abbrev WholeOutRd : Type := (Except Int HandshakeData_T ⊕ Except Int Unit) ⊕ ClOut

/-- **The operations of the join with the state after ServerHello as local state**:
`get_server_hello`, `put_server_hello` at a ServerHello of `ShareEnc`, and the client operations,
on the sum of their inputs. -/
noncomputable def wholeOpRd [Fintype S] [Nonempty S] (rngF : Array Int → S → Rng)
    (rngK : S → Rng) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) :
    (SrvIn W ⊕ {sh : HandshakeData_T // ShareEnc e sh}) ⊕ ClIn W → WSt → BSt →
      PMF ((WholeOutRd × WSt) × BSt) :=
  Sum.elim
    (Sum.elim (srvOpRd rngF e fun o => .inl (.inl o))
      (fun (sh : {sh : HandshakeData_T // ShareEnc e sh}) => cliOpRd (fun o => .inl (.inr o)) sh.1))
    (clientOpRd rngF rngK e Sum.inr)

/-- **The whole functions and the client operations under one contract without reads**: the sum
of the contracts of `get_server_hello`, `put_server_hello` and the client operations, with the
state after ServerHello as local state read by `rdW`, at the invariant `WInv` and every read set
`R`. -/
noncomputable def wholeThreadedRd [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e)
    (dE : Bytes_T) (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (hHR : HashRange e)
    (hT : HashTotal) (hX : ExpandTotal) (R : TLSnames → Prop) (rngF : Array Int → S → Rng)
    (rngK : S → Rng)
    (hfill : ∀ (v : Vector UInt8 32) x, fill_bytes (rngF (vecToArrayInt v) x)
      (Hax.repeat_ (0 : Int) (32 : Int)) = (rngK x, vecToArrayInt v)) :
    ThreadedViaI (bStepL rngK) (LPGuard e dE R) WInv rdW (wholeOpRd rngF rngK e) :=
  ((srvThreadedRd hH dE hdE hHR hX R rngF rngK hfill fun o => Sum.inl (Sum.inl o)).sum
    (cliThreadedRd hH dE hdE hHR hT hX R rngK fun o => Sum.inl (Sum.inr o))).sum
    (clientThreadedRd hH dE R rngF rngK hfill Sum.inr)

/-- **The game link at the whole functions without reads.** Every adversary of
`get_server_hello`, `put_server_hello` and the client operations with the state after
ServerHello as local state has, at provider states related by `PRel f e` and a local state of the
invariant, the output distribution of its handle form at the model provider `mStepL`, under the
guard with the empty read set. -/
theorem bertie_whole_game_link_rd {β : Type} [Fintype S] [Nonempty S]
    (hH : BertieHom G f Sg ks e) (hwE : WExpResp G e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (hHR : HashRange e) (hT : HashTotal)
    (hX : ExpandTotal) (rngF : Array Int → S → Rng) (rngK : S → Rng)
    (hfill : ∀ (v : Vector UInt8 32) x, fill_bytes (rngF (vecToArrayInt v) x)
      (Hax.repeat_ (0 : Int) (32 : Int)) = (rngK x, vecToArrayInt v))
    (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    (Adv : OracleAdv ((SrvIn W ⊕ {sh : HandshakeData_T // ShareEnc e sh}) ⊕ ClIn W) WholeOutRd β)
    (l : WStH) (s : BSt) (st : PSt Sc W Sec) (hP : PRel f e s st) (hI : WInv s l) :
    (OracleAdv.run (fun (t : WSt × BSt) i =>
        (wholeOpRd rngF rngK e i t.1 t.2).map
          fun x => (x.1.1, (x.1.2, x.2))) Adv (rdW s l, s)).map Prod.fst =
      (OracleAdv.run (mStepL G ks e ((PMF.uniformFintype S).map f))
        ((Adv.simulate (fun l i =>
          (wholeThreadedRd hH dE hdE hHR hT hX (fun _ => False) rngF rngK hfill).prog i l)
            l).bind fun x => .ret x.1) st).map Prod.fst :=
  bertie_game_linkI hH hwE dE hdE rngK hkg hen
    (wholeThreadedRd hH dE hdE hHR hT hX (fun _ => False) rngF rngK hfill) Adv l s st hP hI

/-! ## The random-fill condition at a byte stream

A fill function that reads the buffer from a byte stream, as the specification dependencies do,
returns an array of the buffer's length with entries in `0..255`. The condition on the random fill
of the contracts, over the randoms `vecToArrayInt v` of 32-byte vectors `v`, holds for such a fill;
the condition over every array of integers fails at a random of another length for every choice
of RNG states. -/

/-- The fill of a buffer from a byte stream: the rest of the stream and the first bytes of the
stream, as many as the buffer has entries. -/
def streamFill (r : ℕ → UInt8) (b : Array Int) : (ℕ → UInt8) × Array Int :=
  (fun n => r (n + b.size), Array.ofFn fun i : Fin b.size => ((r i.val).toNat : Int))

/-- The byte stream of a random `cr` followed by the stream `r`. -/
def streamPrepend (cr : Array Int) (r : ℕ → UInt8) : ℕ → UInt8 :=
  fun n => if n < 32 then UInt8.ofNat (cr.getD n 0).toNat else r (n - 32)

omit [BertieDeps] in
/-- **The random-fill condition at 32-byte randoms is satisfiable** at the stream fill: the RNG
state `streamPrepend cr (rngK x)` fills the 32-byte buffer with `cr` and leaves `rngK x`, at every
random `cr` of 32 entries in the byte range. -/
theorem streamFill_prepend {T : Type} (rngK : T → ℕ → UInt8) (cr : Array Int) (x : T)
    (hs : cr.size = 32) (hb : ∀ b ∈ cr, 0 ≤ b ∧ b < 256) :
    streamFill (streamPrepend cr (rngK x)) (Hax.repeat_ (0 : Int) (32 : Int)) = (rngK x, cr) := by
  have hz : (Hax.repeat_ (0 : Int) (32 : Int)).size = 32 := by grind
  refine Prod.ext ?_ ?_
  · funext n
    simp [streamFill, streamPrepend, hz]
  · apply Array.ext
    · simp [streamFill, hz, hs]
    · intro i h1 h2
      have hi := hb cr[i] (Array.getElem_mem h2)
      simp [streamFill, streamPrepend, hz]
      grind

omit [BertieDeps] in
/-- **The random-fill condition of the contracts holds at the stream fill**: at the RNG states
`rngF cr x = streamPrepend cr (rngK x)`, the fill of the 32-byte buffer gives `vecToArrayInt v`
and leaves `rngK x`, at every vector `v` of 32 bytes. -/
theorem streamFill_vec {T : Type} (rngK : T → ℕ → UInt8) :
    ∀ (v : Vector UInt8 32) x, streamFill (streamPrepend (vecToArrayInt v) (rngK x))
      (Hax.repeat_ (0 : Int) (32 : Int)) = (rngK x, vecToArrayInt v) := by
  intro v x
  refine streamFill_prepend rngK _ x ?_ ?_
  · simp [vecToArrayInt]
  · simp only [vecToArrayInt, Array.mem_map]
    grind

omit [BertieDeps] in
/-- **The random-fill condition over every array is unsatisfiable** at the stream fill: no RNG
states fill the 32-byte buffer with the empty random. The contracts quantify over 32-byte vectors
instead (`streamFill_vec`). -/
theorem streamFill_all_false {T : Type} [Nonempty T] (rngF : Array Int → T → ℕ → UInt8)
    (rngK : T → ℕ → UInt8) :
    ¬ ∀ cr x, streamFill (rngF cr x) (Hax.repeat_ (0 : Int) (32 : Int)) = (rngK x, cr) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty T›
  have := congrArg (fun p => p.2.size) (h #[] x)
  have hz : (Hax.repeat_ (0 : Int) (32 : Int)).size = 32 := by grind
  simp [streamFill, hz] at this

end CatCrypt.Crypto.TLS.Bertie.HandleWhole
