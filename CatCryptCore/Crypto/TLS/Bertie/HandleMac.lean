/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.HandleWhole
public import CatCryptCore.Crypto.TLS.Bertie.HandleSig

/-!
# The Finished functions of Bertie under the contract, with MAC queries

The four Finished functions of Bertie (`get_server_finished`, `put_client_finished`,
`put_server_finished`, `get_client_finished`) compute or verify an HMAC under a finished key and
derive the application keys. The finished keys are HKDF-Expand-Label of the values at `CHT` and
`SHT` (`fkV`), and the application keys are the record keys of the values at `CAT` and `SAT` and
the value at `EAM`.

The provider gets two MAC queries (`MacQ`): `tag n th` and `vrf n th vd` compute the finished key
of the value at the store name `n` and then `hmac_tag` or `hmac_verify` at SHA-256. The finished
key is named by the store name and not by a slot of the local state: the provider sees the store
and not the local state, and the finished key is a function of the value at `CHT` or `SHT` only,
the same read that `rdP` of `HandleWhole` makes. The model step answers with
`ks.hmac (ks.fk k) h` at the secret `k` of the name (`mMac`), so the square (`mac_square`) comes
from the `fk`, `hmac` and `hmac_verify` fields of `BertieHom`; for verification it assumes that
`hmac_verify` fails with one code (`VrfCode`).

The state of the Finished functions is local state in handle form (`FinPh`): the public fields of
the handshake state at SHA-256 and the master-secret handle `hdl .AS`. The read `rdF` fills in the
finished keys and the application cipher state from the store, so no key crosses the interface and
the contracts hold at every read set. Each program asks one MAC query and the expand queries of
`derive_app_handles` or `derive_rms`; the functions that compute or verify the server Finished move
the state to the next phase, and an error empties it.

## Main definitions

* `MacQ`, `MacA` — the MAC queries and their answer
* `bMac`, `bStepM`, `mMac`, `mStepM` — the MAC steps and the providers with MAC queries over a
  base provider, of the extraction and of the model
* `MacGuard`, `mGuardOn`, `VrfCode` — the guard (MAC queries at `CHT` and `SHT` only) and the
  hypothesis on the failure code
* `liftL`, `threadedM` — a contract at the base provider as a contract with MAC queries
* `bStepLM`, `mStepLM`, `LMGuard` — the providers and the guard on `LQG ⊕ MacQ`
* `FinH`, `FinPh`, `FinSt`, `rdF`, `FInv` — the handle form of the state, its read and the
  invariant
* `gsfProg`, `pcfProg`, `psfProg`, `gcfProg`, `gsfOp`, `pcfOp`, `psfOp`, `gcfOp` — the programs
  and the operations of the four Finished functions
* `gsfThreaded`, `pcfThreaded`, `psfThreaded`, `gcfThreaded`, `finThreaded` — the four contracts
  and their sum
* `wholeThreadedM`, `sigThreadedM` — the hello functions and the signature function over the
  provider with MAC queries

## Main results

* `mac_square` — the two MAC steps give equal answers at guarded queries
* `mStepSimOn`, `lmStepSim` — per-query couplings at equal answers and related states
* `appProg_get` — the values in the store after `derive_app_handles`
* `bertie_fin_game_link` — the game link at the Finished functions, at the empty read set
-/

@[expose] public section

set_option autoImplicit false
set_option linter.concreteInstances false

open CatCrypt.Hax.ReprBridge (vecToArrayInt)
open Bertie

namespace CatCrypt.Crypto.TLS.Bertie.HandleMac

open CatCrypt.Crypto.OracleAdv (AllQ)
open CatCrypt.Crypto CatCrypt.Crypto.HandleContract
open CatCrypt.Crypto.TLS.Bertie.HandleProbe CatCrypt.Crypto.TLS.Bertie.HandleStep
open CatCrypt.Crypto.TLS.Bertie.HandleKem CatCrypt.Crypto.TLS.Bertie.HandleLink
open CatCrypt.Crypto.TLS.Bertie.HandleWhole
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open CatCrypt.XDijkstra (Couples Couples_pure)
open Spec

/-! ## The MAC queries -/

/-- The MAC queries of the provider, under the finished key of the value at a name. -/
inductive MacQ where
  /-- The HMAC tag of `th` under the finished key of the value at `n`. -/
  | tag (n : TLSnames) (th : Bytes_T)
  /-- The HMAC verification of `vd` on `th` under the finished key of the value at `n`. -/
  | vrf (n : TLSnames) (th vd : Bytes_T)

/-- The answer to a MAC query: a tag, the success of a verification, or an error. -/
abbrev MacA : Type := Except Int (Option Bytes_T)

variable [BertieDeps]

variable {S Sc W Tr Hs VK SK Sig Sec Rng C T₁ T₂ Q₀ A₀ : Type}

/-- **The MAC step of the extraction** at a read of values by name: the finished key of the value
at the name at SHA-256 (`fkV`), then `hmac_tag` or `hmac_verify` at SHA-256. -/
noncomputable def bMac (g : TLSnames → Option Bytes_T) : MacQ → MacA
  | .tag n th =>
    match fkV (g n) with
    | .ok k => (hmac_tag .SHA256 k th).map some
    | .error r => .error r
  | .vrf n th vd =>
    match fkV (g n) with
    | .ok k => (hmac_verify .SHA256 k th vd).map fun _ => none
    | .error r => .error r

/-- **The provider of the extraction with MAC queries** over a base provider `b₀` and a read `g`
of the values by name: the base step, and the MAC step at the values read; a MAC query keeps
the state. -/
noncomputable def bStepM (b₀ : T₁ → Q₀ → PMF (A₀ × T₁)) (g : T₁ → TLSnames → Option Bytes_T)
    (s : T₁) : Q₀ ⊕ MacQ → PMF ((A₀ ⊕ MacA) × T₁)
  | .inl q => (b₀ s q).map fun x => (.inl x.1, x.2)
  | .inr q => PMF.pure (.inr (bMac (g s) q), s)

/-- **The MAC step of the model** at the secrets `σ` by name: the tag `ks.hmac (ks.fk k) h` of
the transcript hash `h` with encoding `th` under the finished key of the secret `k` at the name;
the verification accepts that tag and fails with the code `c` otherwise. -/
noncomputable def mMac (ks : TlsKS W Tr Hs Sec) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C)
    (c : Int) (σ : TLSnames → Option Sec) : MacQ → MacA
  | .tag n th =>
    match σ n, hsDec e th with
    | some k, some h => .ok (some (e.sec (ks.hmac (ks.fk k) h)))
    | _, _ => .error INCORRECT_STATE
  | .vrf n th vd =>
    match σ n, hsDec e th with
    | some k, some h => if vd = e.sec (ks.hmac (ks.fk k) h) then .ok none else .error c
    | _, _ => .error INCORRECT_STATE

/-- **The model provider with MAC queries** over a base provider `m₀` and a read `g` of the
secrets by name. -/
noncomputable def mStepM (m₀ : T₂ → Q₀ → PMF (A₀ × T₂)) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (c : Int) (g : T₂ → TLSnames → Option Sec)
    (st : T₂) : Q₀ ⊕ MacQ → PMF ((A₀ ⊕ MacA) × T₂)
  | .inl q => (m₀ st q).map fun x => (.inl x.1, x.2)
  | .inr q => PMF.pure (.inr (mMac ks e c (g st) q), st)

/-- **The guard of the MAC queries**: a handshake traffic secret (`CHT` or `SHT`) and the
encoding of a transcript hash. -/
def MacGuard (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) : MacQ → Prop
  | .tag n th => (n = .CHT ∨ n = .SHT) ∧ ∃ h, th = e.hs h
  | .vrf n th _ => (n = .CHT ∨ n = .SHT) ∧ ∃ h, th = e.hs h

omit [BertieDeps] in
/-- The names of `MacGuard` are names of `GetGuard`. -/
theorem getGuard_of_mac {n : TLSnames} (hn : n = .CHT ∨ n = .SHT) : GetGuard n := by
  rcases hn with rfl | rfl <;> exact ⟨rfl, by decide⟩

/-- **The guard over a base guard** `G₀`: the base guard, and `MacGuard` at the MAC queries. -/
def mGuardOn (G₀ : Q₀ → Prop) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) :
    Q₀ ⊕ MacQ → Prop
  | .inl q => G₀ q
  | .inr q => MacGuard e q

/-- **HMAC verification fails with one code** `c` at the encodings of a secret and a transcript
hash. -/
def VrfCode (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (c : Int) : Prop :=
  ∀ (k : Sec) (h : Hs) (v : Bytes_T) (r : Int),
    hmac_verify .SHA256 (e.sec k) (e.hs h) v = .error r → r = c

/-! ## The MAC square -/

section Square

variable [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] {G : DHGroup Sc W} {f : S → Sc}
  {Sg : PSigScheme Tr VK SK Sig} {ks : TlsKS W Tr Hs Sec}
  {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}

/-- The finished key of the encoding of a secret is the encoding of its finished key. -/
theorem fkV_enc (hH : BertieHom G f Sg ks e) (k : Sec) :
    fkV (some (e.sec k)) = .ok (e.sec (ks.fk k)) := by
  have h := derive_finished_key_enc hH (set_by_handle #[] (hdl .CHT) (e.sec k)) .CHT k
    (by simp [set_by_handle, KeySchedule_set, «.keys», «.name», «Handle.alg», «.level»,
      hH.get_insert, hdl])
  rw [fk_factors hH] at h
  simpa [set_by_handle, KeySchedule_set, «.keys», «.name», «Handle.alg», «.level»,
    hH.get_insert, hdl] using h

/-- **The MAC square.** At the hom record, a verification that fails with the code `c`, and
reads related by the encoding of secrets at the names of `GetGuard`, the MAC step of the
extraction and the MAC step of the model give equal answers at the queries of `MacGuard`. -/
theorem mac_square (hH : BertieHom G f Sg ks e) {c : Int} (hc : VrfCode e c)
    (g₁ : TLSnames → Option Bytes_T) (g₂ : TLSnames → Option Sec)
    (hg : ∀ n, GetGuard n → g₁ n = (g₂ n).map e.sec) (q : MacQ) (hq : MacGuard e q) :
    bMac g₁ q = mMac ks e c g₂ q := by
  rcases q with ⟨n, th⟩ | ⟨n, th, vd⟩
  · obtain ⟨hn, h, rfl⟩ := hq
    obtain ⟨h', hd, he⟩ := hsDec_hs (e := e) h
    simp only [bMac, mMac, hg n (getGuard_of_mac hn), hd]
    rcases g₂ n with _ | k
    · rfl
    · simp only [Option.map_some, fkV_enc hH, ← he, hH.hmac, Except.map]
  · obtain ⟨hn, h, rfl⟩ := hq
    obtain ⟨h', hd, he⟩ := hsDec_hs (e := e) h
    simp only [bMac, mMac, hg n (getGuard_of_mac hn), hd]
    rcases g₂ n with _ | k
    · rfl
    · simp only [Option.map_some, fkV_enc hH, ← he]
      have hb := hH.hmac_verify (ks.fk k) h' vd
      cases hx : hmac_verify .SHA256 (e.sec (ks.fk k)) (e.hs h') vd with
      | ok u => simp_all [Except.toBool, Except.map]
      | error r =>
        obtain rfl := hc _ _ _ _ hx
        simp_all [Except.toBool, Except.map]

/-- **The step simulation over a base step.** At per-query couplings of the base providers along
`R₀` at the queries of `G₀`, and reads related by the encoding of secrets at the names of
`GetGuard`, each query of `mGuardOn G₀` has a coupling of the providers with MAC queries at equal
answers and related states. -/
theorem mStepSimOn (hH : BertieHom G f Sg ks e) {c : Int} (hc : VrfCode e c) {G₀ : Q₀ → Prop}
    {R₀ : T₁ → T₂ → Prop} {b₀ : T₁ → Q₀ → PMF (A₀ × T₁)} {m₀ : T₂ → Q₀ → PMF (A₀ × T₂)}
    {g₁ : T₁ → TLSnames → Option Bytes_T} {g₂ : T₂ → TLSnames → Option Sec}
    (h₀ : ∀ s₁ s₂ q, G₀ q → R₀ s₁ s₂ →
      Couples (b₀ s₁ q) (m₀ s₂ q) (fun x y => x.1 = y.1 ∧ R₀ x.2 y.2))
    (hg : ∀ s₁ s₂, R₀ s₁ s₂ → ∀ n, GetGuard n → g₁ s₁ n = (g₂ s₂ n).map e.sec)
    (s₁ : T₁) (s₂ : T₂) (q : Q₀ ⊕ MacQ) (hq : mGuardOn G₀ e q) (hR : R₀ s₁ s₂) :
    Couples (bStepM b₀ g₁ s₁ q) (mStepM m₀ ks e c g₂ s₂ q)
      (fun x y => x.1 = y.1 ∧ R₀ x.2 y.2) := by
  rcases q with q | q
  · exact couples_map (h₀ s₁ s₂ q hq hR) _ _ _ fun x y hxy => ⟨congrArg Sum.inl hxy.1, hxy.2⟩
  · simp only [bStepM, mStepM]
    rw [mac_square hH hc (g₁ s₁) (g₂ s₂) (hg s₁ s₂ hR) q hq]
    exact Couples_pure ⟨rfl, hR⟩

end Square

/-! ## A contract at the base provider as a contract with MAC queries -/

/-- A program of the base interface as a program of the interface with MAC queries; a MAC answer
to a base query is read as `d`. -/
def liftL {β : Type} (d : A₀) : OracleAdv Q₀ A₀ β → OracleAdv (Q₀ ⊕ MacQ) (A₀ ⊕ MacA) β
  | .ret b => .ret b
  | .rand p k => .rand p fun x => liftL d (k x)
  | .query q k => .query (.inl q) fun a => liftL d (k (a.elim id fun _ => d))

/-- The run of a lifted program at the provider with MAC queries is the run of the program at
the base provider. -/
theorem run_liftL {β : Type} (b₀ : T₁ → Q₀ → PMF (A₀ × T₁))
    (g : T₁ → TLSnames → Option Bytes_T) (d : A₀) (p : OracleAdv Q₀ A₀ β) (s : T₁) :
    OracleAdv.run (bStepM b₀ g) (liftL d p) s = OracleAdv.run b₀ p s := by
  induction p generalizing s with
  | ret b => rfl
  | rand p k ih => simp only [liftL, OracleAdv.run_rand, ih]
  | query q k ih =>
    simp only [liftL, OracleAdv.run_query, bStepM, PMF.bind_map, Function.comp_def, Sum.elim_inl,
      id, ih]

omit [BertieDeps] in
/-- A lifted program asks the base queries of the program. -/
theorem allQ_liftL {β : Type} {G₀ : Q₀ → Prop} (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C)
    (d : A₀) (p : OracleAdv Q₀ A₀ β) (hp : AllQ G₀ p) : AllQ (mGuardOn G₀ e) (liftL d p) := by
  induction p with
  | ret b => trivial
  | rand p k ih => exact fun x => ih x (hp x)
  | query q k ih => exact ⟨hp.1, fun a => ih _ (hp.2 _)⟩

/-- **A contract at the base provider is a contract with MAC queries**: the programs lifted by
`liftL`, at the same invariant and read. -/
def threadedM {In Out L₁ L₂ : Type} {b₀ : T₁ → Q₀ → PMF (A₀ × T₁)} {G₀ : Q₀ → Prop}
    {Inv : T₁ → L₂ → Prop} {rd : T₁ → L₂ → L₁} {op : In → L₁ → T₁ → PMF ((Out × L₁) × T₁)}
    (T : ThreadedViaI b₀ G₀ Inv rd op) (g : T₁ → TLSnames → Option Bytes_T)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (d : A₀) :
    ThreadedViaI (bStepM b₀ g) (mGuardOn G₀ e) Inv rd op where
  prog i l := liftL d (T.prog i l)
  guard i l := allQ_liftL e d _ (T.guard i l)
  sim i l s hI := by rw [run_liftL]; exact T.sim i l s hI
  pres i l s hI x hx := by rw [run_liftL] at hx; exact T.pres i l s hI x hx

/-! ## The providers on `LQG ⊕ MacQ` -/

section Providers

variable [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] {G : DHGroup Sc W} {f : S → Sc}
  {Sg : PSigScheme Tr VK SK Sig} {ks : TlsKS W Tr Hs Sec}
  {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}

/-- **The provider of the extraction** on `LQG ⊕ MacQ`: `bStepL` with MAC queries at the values
of the store. -/
noncomputable abbrev bStepLM [Fintype S] [Nonempty S] (rngK : S → Rng) :
    BSt → LQG ⊕ MacQ → PMF ((LAG ⊕ MacA) × BSt) :=
  bStepM (bStepL rngK) bGet

/-- **The model provider** on `LQG ⊕ MacQ`: `mStepL` with MAC queries at the secrets of the
real packages. -/
noncomputable abbrev mStepLM (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (ν : PMF Sc) (c : Int) :
    PSt Sc W Sec → LQG ⊕ MacQ → PMF ((LAG ⊕ MacA) × PSt Sc W Sec) :=
  mStepM (mStepL G ks e ν) ks e c fun st n => st.1.σ n

/-- **The guard** on `LQG ⊕ MacQ`: `LPGuard` and `MacGuard`. -/
abbrev LMGuard (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (dE : Bytes_T)
    (R : TLSnames → Prop) : LQG ⊕ MacQ → Prop :=
  mGuardOn (LPGuard e dE R) e

/-- **The step simulation on `LQG ⊕ MacQ`.** At the guard and the relation `PRel f e`, each
query has a coupling of the provider of the extraction with the model provider at the scalars
of uniform coins, at equal answers and related states. -/
theorem lmStepSim [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e) (hwE : WExpResp G e)
    {c : Int} (hc : VrfCode e c) (dE : Bytes_T) (hdE : BertieDeps.hash .SHA256 #[] = .ok dE)
    (rngK : S → Rng) (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    {R : TLSnames → Prop} (s : BSt) (st : PSt Sc W Sec) (q : LQG ⊕ MacQ)
    (hq : LMGuard e dE R q) (hR : PRel f e s st) :
    Couples (bStepLM rngK s q) (mStepLM G ks e ((PMF.uniformFintype S).map f) c st q)
      (fun x y => x.1 = y.1 ∧ PRel f e x.2 y.2) :=
  mStepSimOn hH hc (fun s₁ s₂ q hq hR => lpStepSim hH hwE dE hdE rngK hkg hen s₁ s₂ q hq hR)
    (fun s₁ s₂ hR n hn => get_square s₁ s₂ hR n hn) s st q hq hR

end Providers

/-! ## The state after CertificateVerify in handle form -/

/-- The server information of the client state. -/
abbrev SInfo : Type := Bytes_T × Option Bytes_T × Option PublicVerificationKey × Option Bytes_T

/-- The handle form of a handshake state from CertificateVerify on, at SHA-256 and the
master-secret handle `hdl .AS`: the finished keys and the application keys are values of the
store, so the handle form holds the public fields only. -/
structure FinH (X : Type) where
  /-- The client random. -/
  cr : Bytes_T
  /-- The server random. -/
  sr : Bytes_T
  /-- The AEAD algorithm of the ciphersuite. -/
  ae : AeadAlgorithm
  /-- The signature scheme of the ciphersuite. -/
  sa : SignatureScheme
  /-- The KEM of the ciphersuite. -/
  kem : KemScheme
  /-- The PSK flag of the ciphersuite. -/
  pm : Bool
  /-- The zero-RTT flag of the ciphersuite. -/
  zr : Bool
  /-- The server information (the client side) or nothing (the server side). -/
  info : X
  /-- The transcript at SHA-256. -/
  tx : HandshakeData_T

/-- The ciphersuite of a handle form, at SHA-256. -/
def FinH.algs {X : Type} (h : FinH X) :
    HashAlgorithm × AeadAlgorithm × SignatureScheme × KemScheme × Bool × Bool :=
  (.SHA256, h.ae, h.sa, h.kem, h.pm, h.zr)

/-- The handle form of the state of the Finished functions: the server after CertificateVerify
or after its Finished, the client after CertificateVerify or after the server Finished. -/
inductive FinPh where
  /-- The server after CertificateVerify. -/
  | sCV (h : FinH Unit)
  /-- The server after its Finished. -/
  | sSF (h : FinH Unit)
  /-- The client after CertificateVerify. -/
  | cCV (h : FinH SInfo)
  /-- The client after the server Finished. -/
  | cSF (h : FinH SInfo)

/-- The state of the Finished functions: the server state after CertificateVerify, the cipher
state and the server state after its Finished, the client state after CertificateVerify, the
cipher state and the client state after the server Finished. -/
abbrev FinSt : Type :=
  (ServerPostCertificateVerify_T ⊕ (DuplexCipherState1_T × ServerPostServerFinished_T)) ⊕
    (ClientPostCertificateVerify_T ⊕ (DuplexCipherState1_T × ClientPostServerFinished_T))

/-- The transcript at SHA-256 with a message appended. -/
noncomputable def txAdd (t m : HandshakeData_T) : HandshakeData_T :=
  (Transcript_add (.SHA256, t) m).2

/-- **The application cipher state of the store**: the record keys of the values at `CAT` and
`SAT` and the exporter value at `EAM`, sender first (`srv` for the server). -/
noncomputable def cipherV (srv : Bool) (ae : AeadAlgorithm) (s : BSt) :
    Option DuplexCipherState1_T :=
  match kivV ae (bGet s .CAT), kivV ae (bGet s .SAT), bGet s .EAM with
  | .ok cak, .ok sak, some x =>
    some (if srv then duplex_cipher_state1 ae sak 0 cak 0 (TagKey .SHA256 .EAM x)
      else duplex_cipher_state1 ae cak 0 sak 0 (TagKey .SHA256 .EAM x))
  | _, _, _ => none

/-- **The read of the state of the Finished functions**: the finished keys of the values at
`CHT` and `SHT` and the application cipher state of the store, assembled with the handle form;
no state if a key fails. -/
noncomputable def rdF (s : BSt) : Option FinPh → Option FinSt
  | some (.sCV h) =>
    match fkV (bGet s .CHT), fkV (bGet s .SHT) with
    | .ok cfk, .ok sfk => some (.inl (.inl
        (ServerPostCertificateVerify h.cr h.sr h.algs (hdl .AS) cfk sfk (.SHA256, h.tx))))
    | _, _ => none
  | some (.sSF h) =>
    match fkV (bGet s .CHT), cipherV true h.ae s with
    | .ok cfk, some c => some (.inl (.inr
        (c, ServerPostServerFinished h.cr h.sr h.algs (hdl .AS) cfk (.SHA256, h.tx))))
    | _, _ => none
  | some (.cCV h) =>
    match fkV (bGet s .CHT), fkV (bGet s .SHT) with
    | .ok cfk, .ok sfk => some (.inr (.inl (ClientPostCertificateVerify h.cr h.sr h.algs h.info
        (hdl .AS) cfk sfk (.SHA256, h.tx))))
    | _, _ => none
  | some (.cSF h) =>
    match fkV (bGet s .CHT), cipherV false h.ae s with
    | .ok cfk, some c => some (.inr (.inr
        (c, ClientPostServerFinished h.cr h.sr h.algs h.info (hdl .AS) cfk (.SHA256, h.tx))))
    | _, _ => none
  | none => none

/-- **The invariant**: a handle form is read to a state. -/
def FInv (s : BSt) (l : Option FinPh) : Prop :=
  ∀ x, l = some x → (rdF s (some x)).isSome

/-! ## The programs of the Finished functions -/

/-- The MAC answer of an answer of the interface. -/
def macAns : LAG ⊕ MacA → MacA
  | .inr a => a
  | .inl _ => .error INCORRECT_STATE

/-- The handle answer of an answer of the interface. -/
def hAns : LAG ⊕ MacA → Except Int Handle_T
  | .inl (.inl (.inl r)) => r
  | _ => .error INCORRECT_STATE

/-- The tag of a MAC answer. -/
def asTag : MacA → Except Int Bytes_T
  | .ok (some t) => .ok t
  | .ok none => .error INCORRECT_STATE
  | .error r => .error r

/-- The success of a MAC answer. -/
def asOk (a : MacA) : Except Int Unit := a.map fun _ => ()

/-- A program of the key interface as a program of `LQG ⊕ MacQ`, with its result mapped by
`g`. -/
def liftKM {β γ : Type} (g : β → γ) (p : KProg LQ (Except Int Handle_T) β) :
    OracleAdv (LQG ⊕ MacQ) (LAG ⊕ MacA) γ :=
  liftL (.inr none) (liftK (.error INCORRECT_STATE) g p)

variable {Out : Type}

/-- **The program of `get_server_finished`**: the transcript hash, the tag query at `SHT`, the
Finished message, and the program of `derive_app_handles` at the hash after it; the handle form
moves to the server after its Finished, and an error empties it. -/
noncomputable def gsfProg (o : Except Int HandshakeData_T → Out) (_ : Unit) (l : Option FinPh) :
    OracleAdv (LQG ⊕ MacQ) (LAG ⊕ MacA) (Out × Option FinPh) :=
  match l with
  | some (.sCV h) =>
    match Transcript_transcript_hash (.SHA256, h.tx) with
    | .error r => .ret (o (.error r), none)
    | .ok th => .query (.inr (.tag .SHT th)) fun a =>
      match asTag (macAns a) with
      | .error r => .ret (o (.error r), none)
      | .ok vd =>
        match finished vd with
        | .error r => .ret (o (.error r), none)
        | .ok sfin =>
          match Transcript_transcript_hash (.SHA256, txAdd h.tx sfin) with
          | .error r => .ret (o (.error r), none)
          | .ok th' => liftKM (fun r => match r with
              | .ok _ => (o (.ok sfin), some (.sSF { h with tx := txAdd h.tx sfin }))
              | .error r => (o (.error r), none)) (appProg th')
  | _ => .ret (o (.error INCORRECT_STATE), l)

/-- **The program of `put_client_finished`**: the transcript hash, the verification query at
`CHT`, and the expand query of `derive_rms`; the handle form is kept. -/
noncomputable def pcfProg (o : Except Int ServerPostClientFinished_T → Out) (cf : HandshakeData_T)
    (l : Option FinPh) : OracleAdv (LQG ⊕ MacQ) (LAG ⊕ MacA) (Out × Option FinPh) :=
  match l with
  | some (.sSF h) =>
    match Transcript_transcript_hash (.SHA256, h.tx) with
    | .error r => .ret (o (.error r), l)
    | .ok th =>
      match parse_finished cf with
      | .error r => .ret (o (.error r), l)
      | .ok vd => .query (.inr (.vrf .CHT th vd)) fun a =>
        match asOk (macAns a) with
        | .error r => .ret (o (.error r), l)
        | .ok _ =>
          match Transcript_transcript_hash (.SHA256, txAdd h.tx cf) with
          | .error r => .ret (o (.error r), l)
          | .ok th' => .query (.inl (.inl (.inl (.key (.xpd .RM (hdl .AS) th'))))) fun a' =>
            match hAns a' with
            | .ok rms => .ret (o (.ok (ServerPostClientFinished h.cr h.sr h.algs rms
                (.SHA256, txAdd h.tx cf))), l)
            | .error r => .ret (o (.error r), l)
  | _ => .ret (o (.error INCORRECT_STATE), l)

/-- **The program of `put_server_finished`**: the transcript hash, the verification query at
`SHT`, and the program of `derive_app_handles` at the hash after the server Finished; the handle
form moves to the client after the server Finished, and an error empties it. -/
noncomputable def psfProg (o : Except Int Unit → Out) (sf : HandshakeData_T) (l : Option FinPh) :
    OracleAdv (LQG ⊕ MacQ) (LAG ⊕ MacA) (Out × Option FinPh) :=
  match l with
  | some (.cCV h) =>
    match Transcript_transcript_hash (.SHA256, h.tx) with
    | .error r => .ret (o (.error r), none)
    | .ok th =>
      match parse_finished sf with
      | .error r => .ret (o (.error r), none)
      | .ok vd => .query (.inr (.vrf .SHT th vd)) fun a =>
        match asOk (macAns a) with
        | .error r => .ret (o (.error r), none)
        | .ok _ =>
          match Transcript_transcript_hash (.SHA256, txAdd h.tx sf) with
          | .error r => .ret (o (.error r), none)
          | .ok th' => liftKM (fun r => match r with
              | .ok _ => (o (.ok ()), some (.cSF { h with tx := txAdd h.tx sf }))
              | .error r => (o (.error r), none)) (appProg th')
  | _ => .ret (o (.error INCORRECT_STATE), l)

/-- **The program of `get_client_finished`**: the transcript hash, the tag query at `CHT`, the
Finished message, and the expand query of `derive_rms`; the handle form is kept. -/
noncomputable def gcfProg (o : Except Int (HandshakeData_T × ClientPostClientFinished_T) → Out)
    (_ : Unit) (l : Option FinPh) : OracleAdv (LQG ⊕ MacQ) (LAG ⊕ MacA) (Out × Option FinPh) :=
  match l with
  | some (.cSF h) =>
    match Transcript_transcript_hash (.SHA256, h.tx) with
    | .error r => .ret (o (.error r), l)
    | .ok th => .query (.inr (.tag .CHT th)) fun a =>
      match asTag (macAns a) with
      | .error r => .ret (o (.error r), l)
      | .ok vd =>
        match finished vd with
        | .error r => .ret (o (.error r), l)
        | .ok cfin =>
          match Transcript_transcript_hash (.SHA256, txAdd h.tx cfin) with
          | .error r => .ret (o (.error r), l)
          | .ok th' => .query (.inl (.inl (.inl (.key (.xpd .RM (hdl .AS) th'))))) fun a' =>
            match hAns a' with
            | .ok rms => .ret (o (.ok (cfin, ClientPostClientFinished h.cr h.sr h.algs h.info rms
                (.SHA256, txAdd h.tx cfin))), l)
            | .error r => .ret (o (.error r), l)
  | _ => .ret (o (.error INCORRECT_STATE), l)

/-! ## The operations of the Finished functions -/

/-- **The operation of `get_server_finished`**: at the server state after CertificateVerify, the
Finished message or the error goes to the output through `o`; the cipher state and the server
state after the Finished replace the state, which is empty after an error. -/
noncomputable def gsfOp (o : Except Int HandshakeData_T → Out) (_ : Unit) (l : Option FinSt)
    (s : BSt) : PMF ((Out × Option FinSt) × BSt) :=
  match l with
  | some (.inl (.inl st)) =>
    PMF.pure ((o ((get_server_finished st s.1).1.map (·.1)),
      (get_server_finished st s.1).1.toOption.map fun x => .inl (.inr x.2)),
      ((get_server_finished st s.1).2, s.2))
  | _ => PMF.pure ((o (.error INCORRECT_STATE), l), s)

/-- **The operation of `put_client_finished`** at the client Finished `cf`: at the server state
after its Finished, the result goes to the output through `o`; the state is kept. -/
noncomputable def pcfOp (o : Except Int ServerPostClientFinished_T → Out) (cf : HandshakeData_T)
    (l : Option FinSt) (s : BSt) : PMF ((Out × Option FinSt) × BSt) :=
  match l with
  | some (.inl (.inr (_, st))) =>
    PMF.pure ((o (put_client_finished cf st s.1).1, l), ((put_client_finished cf st s.1).2, s.2))
  | _ => PMF.pure ((o (.error INCORRECT_STATE), l), s)

/-- **The operation of `put_server_finished`** at the server Finished `sf`: at the client state
after CertificateVerify, the success or the error goes to the output through `o`; the cipher
state and the client state after the server Finished replace the state, which is empty after an
error. -/
noncomputable def psfOp (o : Except Int Unit → Out) (sf : HandshakeData_T) (l : Option FinSt)
    (s : BSt) : PMF ((Out × Option FinSt) × BSt) :=
  match l with
  | some (.inr (.inl st)) =>
    PMF.pure ((o ((put_server_finished sf st s.1).1.map fun _ => ()),
      (put_server_finished sf st s.1).1.toOption.map fun x => .inr (.inr x)),
      ((put_server_finished sf st s.1).2, s.2))
  | _ => PMF.pure ((o (.error INCORRECT_STATE), l), s)

/-- **The operation of `get_client_finished`**: at the client state after the server Finished,
the result goes to the output through `o`; the state is kept. -/
noncomputable def gcfOp (o : Except Int (HandshakeData_T × ClientPostClientFinished_T) → Out)
    (_ : Unit) (l : Option FinSt) (s : BSt) : PMF ((Out × Option FinSt) × BSt) :=
  match l with
  | some (.inr (.inr (_, st))) =>
    PMF.pure ((o (get_client_finished st s.1).1, l), ((get_client_finished st s.1).2, s.2))
  | _ => PMF.pure ((o (.error INCORRECT_STATE), l), s)

/-! ## The Finished functions under the contract -/

section Instances

variable [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] {G : DHGroup Sc W} {f : S → Sc}
  {Sg : PSigScheme Tr VK SK Sig} {ks : TlsKS W Tr Hs Sec}
  {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}

omit [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- The program of `get_server_finished` asks queries of the guard at every read set. -/
theorem allQ_gsfProg (hHR : HashRange e) (dE : Bytes_T) (R : TLSnames → Prop)
    (o : Except Int HandshakeData_T → Out) (l : Option FinPh) :
    AllQ (LMGuard e dE R) (gsfProg o () l) := by
  unfold gsfProg
  split
  · split
    · trivial
    · next th hth =>
      obtain ⟨d, rfl⟩ := transcript_hash_range hHR _ rfl th hth
      refine ⟨⟨by decide, d, rfl⟩, fun a => ?_⟩
      dsimp only
      split
      · trivial
      split
      · trivial
      split
      · trivial
      rename_i th' hth'
      obtain ⟨d', rfl⟩ := transcript_hash_range hHR _ rfl th' hth'
      exact allQ_liftL e _ _ (allQ_liftK e R _ _ _ (all_appProg e dE d'))
  · trivial

omit [Field Sc] [Fintype C] [Nonempty C] in
/-- The run of a lifted program of the key interface at the provider with MAC queries. -/
theorem run_liftKM [Fintype S] [Nonempty S] {β γ : Type} (rngK : S → Rng) (g : β → γ)
    (p : KProg LQ (Except Int Handle_T) β) (s : BSt) :
    OracleAdv.run (bStepLM rngK) (liftKM g p) s =
      PMF.pure (g (p.run lStep s.1).1, ((p.run lStep s.1).2, s.2)) := by
  rw [liftKM, run_liftL, run_liftK]

omit [BertieDeps] in
/-- The tag of a tag answer. -/
@[simp] theorem asTag_map (x : Except Int Bytes_T) : asTag (x.map some) = x := by
  cases x <;> rfl

omit [BertieDeps] in
/-- The success of a verification answer. -/
@[simp] theorem asOk_map (x : Except Int Unit) : asOk (x.map fun _ => none) = x := by
  cases x <;> rfl

omit [BertieDeps] in
/-- The unfolding lemma of `txAdd`: the transcript at SHA-256 with a message appended is at
SHA-256. -/
theorem transcript_add_eq (t m : HandshakeData_T) :
    Transcript_add (.SHA256, t) m = (.SHA256, txAdd t m) := rfl

omit [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- At a HKDF-Expand-Label that answers every key, the finished key and the record key of every
value exist. -/
theorem expand_ok (hX : ExpandTotal) (ae : AeadAlgorithm) (x : Bytes_T) :
    (∃ k, fkV (some x) = .ok k) ∧ ∃ k, kivV ae (some x) = .ok k := by
  obtain ⟨k, hk⟩ := hX ae x x
  unfold hkMsV at hk
  grind

/-- **The keys after `derive_app_handles`.** A successful run of the program of
`derive_app_handles` leaves values at the handles of `CAT`, `SAT` and `EAM`, and the values at
the handles of the other names. -/
theorem appProg_get (hH : BertieHom G f Sg ks e) (t : Bytes_T) (m : TLSkeyscheduler_T)
    (v : Handle_T × Handle_T × Handle_T) (m' : TLSkeyscheduler_T)
    (h : (HandleLink.appProg t).run lStep m = (.ok v, m')) :
    v = (hdl .CAT, hdl .SAT, hdl .EAM) ∧ (∃ a, BertieDeps.get m' (hdl .CAT) = some a) ∧
      (∃ b, BertieDeps.get m' (hdl .SAT) = some b) ∧
      (∃ x, BertieDeps.get m' (hdl .EAM) = some x) ∧
      ∀ k, k ≠ .CAT → k ≠ .SAT → k ≠ .EAM →
        BertieDeps.get m' (hdl k) = BertieDeps.get m (hdl k) := by
  simp only [HandleLink.appProg, KProg.run, lStep, bStep, run_onOk] at h
  rcases h1 : XPD m .CAT 0 (hdl .AS) true t with ⟨a1 | a1, m1⟩ <;> simp only [h1] at h
  · simp at h
  rcases h2 : XPD m1 .SAT 0 (hdl .AS) true t with ⟨a2 | a2, m2⟩ <;> simp only [h2] at h
  · simp at h
  rcases h3 : XPD m2 .EAM 0 (hdl .AS) true t with ⟨a3 | a3, m3⟩ <;> simp only [h3] at h
  · simp at h
  obtain rfl : m3 = m' := (Prod.mk.inj h).2
  have hv : v = (hdl .CAT, hdl .SAT, hdl .EAM) := (Except.ok.inj (Prod.mk.inj h).1).symm
  have g1 := XPD_get_self hH m .CAT .AS t a1 (by rw [h1])
  have g2 := XPD_get_self hH m1 .SAT .AS t a2 (by rw [h2])
  have g3 := XPD_get_self hH m2 .EAM .AS t a3 (by rw [h3])
  have n1 := fun k hk => XPD_get_ne hH m .CAT .AS k t hk
  have n2 := fun k hk => XPD_get_ne hH m1 .SAT .AS k t hk
  have n3 := fun k hk => XPD_get_ne hH m2 .EAM .AS k t hk
  rw [h1] at g1 n1
  rw [h2] at g2 n2
  rw [h3] at g3 n3
  refine ⟨hv, ?_, ?_, g3, fun k a b c => ?_⟩
  · rw [n3 .CAT (by decide), n2 .CAT (by decide)]
    exact g1
  · rw [n3 .SAT (by decide)]
    exact g2
  · rw [n3 k c, n2 k b, n1 k a]

/-- `tagkey_from_handle` at the handle of a name is the tag key of the value at the name. -/
theorem tagkey_eq (hH : BertieHom G f Sg ks e) (m : TLSkeyscheduler_T) (n : TLSnames) :
    tagkey_from_handle m (hdl n) = match BertieDeps.get m (hdl n) with
      | some x => .ok (TagKey .SHA256 n x)
      | none => .error INCORRECT_STATE := by
  simp only [hdl, tagkey_from_handle, get_by_handle, KeySchedule_get, «.name», «Handle.alg»,
    «.level», «.keys», hH.cloned]
  cases BertieDeps.get m (n, .SHA256, 0) <;> rfl

omit [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- The read of the state of the Finished functions depends on the store through the values at
`CHT`, `SHT`, `CAT`, `SAT` and `EAM` only. -/
theorem rdF_congr (s s' : BSt) (h1 : bGet s' .CHT = bGet s .CHT)
    (h2 : bGet s' .SHT = bGet s .SHT) (h3 : bGet s' .CAT = bGet s .CAT)
    (h4 : bGet s' .SAT = bGet s .SAT) (h5 : bGet s' .EAM = bGet s .EAM) (l : Option FinPh) :
    rdF s' l = rdF s l := by
  rcases l with _ | (h | h | h | h) <;> simp only [rdF, cipherV, h1, h2, h3, h4, h5]

/-- The expand step into `RM` leaves the read of the state of the Finished functions. -/
theorem rdF_xpd_rm (hH : BertieHom G f Sg ks e) (s : BSt) (t : Bytes_T) (l : Option FinPh) :
    rdF ((XPD s.1 .RM 0 (hdl .AS) true t).2, s.2) l = rdF s l := by
  have key : ∀ k, k ≠ .RM → bGet ((XPD s.1 .RM 0 (hdl .AS) true t).2, s.2) k = bGet s k :=
    fun k hk => XPD_get_ne hH s.1 .RM .AS k t hk
  exact rdF_congr _ _ (key _ (by decide)) (key _ (by decide)) (key _ (by decide))
    (key _ (by decide)) (key _ (by decide)) l

/-- **`get_server_finished` under the contract.** -/
noncomputable def gsfThreaded [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e)
    (hHR : HashRange e) (hX : ExpandTotal) (dE : Bytes_T) (R : TLSnames → Prop) (rngK : S → Rng)
    (o : Except Int HandshakeData_T → Out) :
    ThreadedViaI (bStepLM rngK) (LMGuard e dE R) FInv rdF (gsfOp o) where
  prog := gsfProg o
  guard _ l := allQ_gsfProg hHR dE R o l
  sim i l s hI := by
    rcases l with _ | (h | h | h | h)
    · simp [gsfProg, gsfOp, rdF, PMF.pure_map]
    · obtain ⟨cfk, sfk, hc, hs⟩ : ∃ cfk sfk, fkV (bGet s .CHT) = .ok cfk ∧
          fkV (bGet s .SHT) = .ok sfk := by
        have := hI _ rfl
        simp only [rdF] at this
        split at this <;> simp_all
      have hrd : rdF s (some (.sCV h)) = some (.inl (.inl (ServerPostCertificateVerify h.cr h.sr
          h.algs (hdl .AS) cfk sfk (.SHA256, h.tx)))) := by simp [rdF, hc, hs]
      rw [hrd]
      simp only [gsfOp, gsfProg]
      rcases ht : Transcript_transcript_hash (.SHA256, h.tx) with r | th
      · simp [get_server_finished, ServerPostCertificateVerify, «ServerPostCertificateVerify.6»,
          ht, rdF, PMF.pure_map, Except.map, Except.toOption]
      have hq : bMac (bGet s) (.tag .SHT th) = (hmac_tag .SHA256 sfk th).map some := by
        simp only [bMac, hs]
      simp only [OracleAdv.run_query, bStepM, PMF.pure_bind, macAns, hq, asTag_map]
      rcases hm : hmac_tag .SHA256 sfk th with r | vd
      · simp [get_server_finished, ServerPostCertificateVerify, «ServerPostCertificateVerify.2»,
          «ServerPostCertificateVerify.5», «ServerPostCertificateVerify.6», FinH.algs, «.hash»,
          ht, hm, rdF, PMF.pure_map, Except.map, Except.toOption]
      rcases hf : finished vd with r | sfin
      · simp [get_server_finished, ServerPostCertificateVerify, «ServerPostCertificateVerify.2»,
          «ServerPostCertificateVerify.5», «ServerPostCertificateVerify.6», FinH.algs, «.hash»,
          ht, hm, hf, rdF, PMF.pure_map, Except.map, Except.toOption]
      rcases ht' : Transcript_transcript_hash (.SHA256, txAdd h.tx sfin) with r | th'
      · simp [get_server_finished, ServerPostCertificateVerify, «ServerPostCertificateVerify.2»,
          «ServerPostCertificateVerify.5», «ServerPostCertificateVerify.6», FinH.algs, «.hash»,
          ht, hm, hf, transcript_add_eq, ht', rdF, PMF.pure_map, Except.map, Except.toOption]
      rcases ha : (HandleLink.appProg th').run lStep s.1 with ⟨r | v, m'⟩
      · simp [get_server_finished, ServerPostCertificateVerify, «ServerPostCertificateVerify.2»,
          «ServerPostCertificateVerify.3», «ServerPostCertificateVerify.5»,
          «ServerPostCertificateVerify.6», FinH.algs, «.hash», ht, hm, hf, transcript_add_eq, ht',
          app_run, ha, run_liftKM, rdF, PMF.pure_map, Except.map, Except.toOption]
      obtain ⟨rfl, ⟨a, ha1⟩, ⟨b, hb1⟩, ⟨x, hx1⟩, hne⟩ := appProg_get hH th' s.1 v m' ha
      obtain ⟨-, ⟨cak, hcak⟩⟩ := expand_ok hX h.ae a
      obtain ⟨-, ⟨sak, hsak⟩⟩ := expand_ok hX h.ae b
      have hc' : fkV (bGet (m', s.2) .CHT) = .ok cfk := by
        rw [← hc]
        exact congrArg fkV (hne .CHT (by decide) (by decide) (by decide))
      have ga : bGet (m', s.2) .CAT = some a := ha1
      have gb : bGet (m', s.2) .SAT = some b := hb1
      have gx : bGet (m', s.2) .EAM = some x := hx1
      simp [get_server_finished, ServerPostCertificateVerify, «ServerPostCertificateVerify.0»,
        «ServerPostCertificateVerify.1», «ServerPostCertificateVerify.2»,
        «ServerPostCertificateVerify.3», «ServerPostCertificateVerify.4»,
        «ServerPostCertificateVerify.5», «ServerPostCertificateVerify.6», FinH.algs, «.hash»,
        «.aead», ht, hm, hf, transcript_add_eq, ht', app_run, ha, run_liftKM, derive_app_keys,
        kiv_factors hH, tagkey_eq hH, ha1, hb1, hx1, hcak, hsak, rdF, cipherV, hc', ga, gb, gx,
        PMF.pure_map, Except.map, Except.toOption]
    all_goals simp only [gsfProg, OracleAdv.run_ret, PMF.pure_map, rdF]
    all_goals split <;> rfl
  pres i l s hI x hx := by
    rcases l with _ | (h | h | h | h)
    · simp only [gsfProg, OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      exact hI
    · obtain ⟨cfk, sfk, hc, hs⟩ : ∃ cfk sfk, fkV (bGet s .CHT) = .ok cfk ∧
          fkV (bGet s .SHT) = .ok sfk := by
        have := hI _ rfl
        simp only [rdF] at this
        split at this <;> simp_all
      simp only [gsfProg] at hx
      rcases ht : Transcript_transcript_hash (.SHA256, h.tx) with r | th
      · simp [ht] at hx
        simp [hx, FInv]
      have hq : bMac (bGet s) (.tag .SHT th) = (hmac_tag .SHA256 sfk th).map some := by
        simp only [bMac, hs]
      rcases hm : hmac_tag .SHA256 sfk th with r | vd
      · simp [ht, hq, hm, bStepM, macAns] at hx
        simp [hx, FInv]
      rcases hf : finished vd with r | sfin
      · simp [ht, hq, hm, hf, bStepM, macAns] at hx
        simp [hx, FInv]
      rcases ht' : Transcript_transcript_hash (.SHA256, txAdd h.tx sfin) with r | th'
      · simp [ht, hq, hm, hf, ht', bStepM, macAns] at hx
        simp [hx, FInv]
      rcases ha : (HandleLink.appProg th').run lStep s.1 with ⟨r | v, m'⟩
      · simp [ht, hq, hm, hf, ht', ha, run_liftKM, bStepM, macAns] at hx
        simp [hx, FInv]
      obtain ⟨rfl, ⟨a, ha1⟩, ⟨b, hb1⟩, ⟨x, hx1⟩, hne⟩ := appProg_get hH th' s.1 v m' ha
      obtain ⟨-, ⟨cak, hcak⟩⟩ := expand_ok hX h.ae a
      obtain ⟨-, ⟨sak, hsak⟩⟩ := expand_ok hX h.ae b
      have hc' : fkV (bGet (m', s.2) .CHT) = .ok cfk := by
        rw [← hc]
        exact congrArg fkV (hne .CHT (by decide) (by decide) (by decide))
      have ga : bGet (m', s.2) .CAT = some a := ha1
      have gb : bGet (m', s.2) .SAT = some b := hb1
      have gx : bGet (m', s.2) .EAM = some x := hx1
      simp [ht, hq, hm, hf, ht', ha, run_liftKM, bStepM, macAns] at hx
      simp [hx, FInv, rdF, hc', cipherV, ga, gb, gx, hcak, hsak]
    all_goals simp only [gsfProg, OracleAdv.run_ret, PMF.support_pure,
      Set.mem_singleton_iff] at hx
    all_goals subst hx; exact hI

omit [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- The program of `put_server_finished` asks queries of the guard at every read set. -/
theorem allQ_psfProg (hHR : HashRange e) (dE : Bytes_T) (R : TLSnames → Prop)
    (o : Except Int Unit → Out) (sf : HandshakeData_T) (l : Option FinPh) :
    AllQ (LMGuard e dE R) (psfProg o sf l) := by
  unfold psfProg
  split
  · split
    · trivial
    · next th hth =>
      obtain ⟨d, rfl⟩ := transcript_hash_range hHR _ rfl th hth
      split
      · trivial
      refine ⟨⟨by decide, d, rfl⟩, fun a => ?_⟩
      dsimp only
      split
      · trivial
      split
      · trivial
      rename_i th' hth'
      obtain ⟨d', rfl⟩ := transcript_hash_range hHR _ rfl th' hth'
      exact allQ_liftL e _ _ (allQ_liftK e R _ _ _ (all_appProg e dE d'))
  · trivial

/-- **`put_server_finished` under the contract.** -/
noncomputable def psfThreaded [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e)
    (hHR : HashRange e) (hX : ExpandTotal) (dE : Bytes_T) (R : TLSnames → Prop) (rngK : S → Rng)
    (o : Except Int Unit → Out) :
    ThreadedViaI (bStepLM rngK) (LMGuard e dE R) FInv rdF (psfOp o) where
  prog := psfProg o
  guard sf l := allQ_psfProg hHR dE R o sf l
  sim sf l s hI := by
    rcases l with _ | (h | h | h | h)
    · simp [psfProg, psfOp, rdF, PMF.pure_map]
    rotate_left 2
    · obtain ⟨cfk, sfk, hc, hs⟩ : ∃ cfk sfk, fkV (bGet s .CHT) = .ok cfk ∧
          fkV (bGet s .SHT) = .ok sfk := by
        have := hI _ rfl
        simp only [rdF] at this
        split at this <;> simp_all
      have hrd : rdF s (some (.cCV h)) = some (.inr (.inl (ClientPostCertificateVerify h.cr h.sr
          h.algs h.info (hdl .AS) cfk sfk (.SHA256, h.tx)))) := by simp [rdF, hc, hs]
      rw [hrd]
      simp only [psfOp, psfProg]
      rcases ht : Transcript_transcript_hash (.SHA256, h.tx) with r | th
      · simp [put_server_finished, ClientPostCertificateVerify, «ClientPostCertificateVerify.7»,
          ht, rdF, PMF.pure_map, Except.map, Except.toOption]
      rcases hp : parse_finished sf with r | vd
      · simp [put_server_finished, ClientPostCertificateVerify, «ClientPostCertificateVerify.7»,
          ht, hp, rdF, PMF.pure_map, Except.map, Except.toOption]
      have hq : bMac (bGet s) (.vrf .SHT th vd) =
          (hmac_verify .SHA256 sfk th vd).map fun _ => none := by
        simp only [bMac, hs]
      simp only [OracleAdv.run_query, bStepM, PMF.pure_bind, macAns, hq, asOk_map]
      rcases hm : hmac_verify .SHA256 sfk th vd with r | u
      · simp [put_server_finished, ClientPostCertificateVerify, «ClientPostCertificateVerify.2»,
          «ClientPostCertificateVerify.6», «ClientPostCertificateVerify.7», FinH.algs, «.hash»,
          ht, hp, hm, rdF, PMF.pure_map, Except.map, Except.toOption]
      rcases ht' : Transcript_transcript_hash (.SHA256, txAdd h.tx sf) with r | th'
      · simp [put_server_finished, ClientPostCertificateVerify, «ClientPostCertificateVerify.2»,
          «ClientPostCertificateVerify.6», «ClientPostCertificateVerify.7», FinH.algs, «.hash»,
          ht, hp, hm, transcript_add_eq, ht', rdF, PMF.pure_map, Except.map, Except.toOption]
      rcases ha : (HandleLink.appProg th').run lStep s.1 with ⟨r | v, m'⟩
      · simp [put_server_finished, ClientPostCertificateVerify, «ClientPostCertificateVerify.2»,
          «ClientPostCertificateVerify.4», «ClientPostCertificateVerify.6»,
          «ClientPostCertificateVerify.7», FinH.algs, «.hash», ht, hp, hm, transcript_add_eq, ht',
          app_run, ha, run_liftKM, rdF, PMF.pure_map, Except.map, Except.toOption]
      obtain ⟨rfl, ⟨a, ha1⟩, ⟨b, hb1⟩, ⟨x, hx1⟩, hne⟩ := appProg_get hH th' s.1 v m' ha
      obtain ⟨-, ⟨cak, hcak⟩⟩ := expand_ok hX h.ae a
      obtain ⟨-, ⟨sak, hsak⟩⟩ := expand_ok hX h.ae b
      have hc' : fkV (bGet (m', s.2) .CHT) = .ok cfk := by
        rw [← hc]
        exact congrArg fkV (hne .CHT (by decide) (by decide) (by decide))
      have ga : bGet (m', s.2) .CAT = some a := ha1
      have gb : bGet (m', s.2) .SAT = some b := hb1
      have gx : bGet (m', s.2) .EAM = some x := hx1
      simp [put_server_finished, ClientPostCertificateVerify, «ClientPostCertificateVerify.0»,
        «ClientPostCertificateVerify.1», «ClientPostCertificateVerify.2»,
        «ClientPostCertificateVerify.3», «ClientPostCertificateVerify.4»,
        «ClientPostCertificateVerify.5», «ClientPostCertificateVerify.6»,
        «ClientPostCertificateVerify.7», FinH.algs, «.hash», «.aead», ht, hp, hm,
        transcript_add_eq, ht', app_run, ha, run_liftKM, derive_app_keys, kiv_factors hH,
        tagkey_eq hH, ha1, hb1, hx1, hcak, hsak, rdF, cipherV, hc', ga, gb, gx, PMF.pure_map,
        Except.map, Except.toOption]
    all_goals simp only [psfProg, OracleAdv.run_ret, PMF.pure_map, rdF]
    all_goals split <;> rfl
  pres sf l s hI x hx := by
    rcases l with _ | (h | h | h | h)
    · simp only [psfProg, OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      exact hI
    rotate_left 2
    · obtain ⟨cfk, sfk, hc, hs⟩ : ∃ cfk sfk, fkV (bGet s .CHT) = .ok cfk ∧
          fkV (bGet s .SHT) = .ok sfk := by
        have := hI _ rfl
        simp only [rdF] at this
        split at this <;> simp_all
      simp only [psfProg] at hx
      rcases ht : Transcript_transcript_hash (.SHA256, h.tx) with r | th
      · simp [ht] at hx
        simp [hx, FInv]
      rcases hp : parse_finished sf with r | vd
      · simp [ht, hp] at hx
        simp [hx, FInv]
      have hq : bMac (bGet s) (.vrf .SHT th vd) =
          (hmac_verify .SHA256 sfk th vd).map fun _ => none := by
        simp only [bMac, hs]
      rcases hm : hmac_verify .SHA256 sfk th vd with r | u
      · simp [ht, hp, hq, hm, bStepM, macAns] at hx
        simp [hx, FInv]
      rcases ht' : Transcript_transcript_hash (.SHA256, txAdd h.tx sf) with r | th'
      · simp [ht, hp, hq, hm, ht', bStepM, macAns] at hx
        simp [hx, FInv]
      rcases ha : (HandleLink.appProg th').run lStep s.1 with ⟨r | v, m'⟩
      · simp [ht, hp, hq, hm, ht', ha, run_liftKM, bStepM, macAns] at hx
        simp [hx, FInv]
      obtain ⟨rfl, ⟨a, ha1⟩, ⟨b, hb1⟩, ⟨x, hx1⟩, hne⟩ := appProg_get hH th' s.1 v m' ha
      obtain ⟨-, ⟨cak, hcak⟩⟩ := expand_ok hX h.ae a
      obtain ⟨-, ⟨sak, hsak⟩⟩ := expand_ok hX h.ae b
      have hc' : fkV (bGet (m', s.2) .CHT) = .ok cfk := by
        rw [← hc]
        exact congrArg fkV (hne .CHT (by decide) (by decide) (by decide))
      have ga : bGet (m', s.2) .CAT = some a := ha1
      have gb : bGet (m', s.2) .SAT = some b := hb1
      have gx : bGet (m', s.2) .EAM = some x := hx1
      simp [ht, hp, hq, hm, ht', ha, run_liftKM, bStepM, macAns] at hx
      simp [hx, FInv, rdF, hc', cipherV, ga, gb, gx, hcak, hsak]
    all_goals simp only [psfProg, OracleAdv.run_ret, PMF.support_pure,
      Set.mem_singleton_iff] at hx
    all_goals subst hx; exact hI

omit [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- The program of `put_client_finished` asks queries of the guard at every read set. -/
theorem allQ_pcfProg (hHR : HashRange e) (dE : Bytes_T) (R : TLSnames → Prop)
    (o : Except Int ServerPostClientFinished_T → Out) (cf : HandshakeData_T)
    (l : Option FinPh) : AllQ (LMGuard e dE R) (pcfProg o cf l) := by
  unfold pcfProg
  split
  · split
    · trivial
    · next th hth =>
      obtain ⟨d, rfl⟩ := transcript_hash_range hHR _ rfl th hth
      split
      · trivial
      refine ⟨⟨by decide, d, rfl⟩, fun a => ?_⟩
      dsimp only
      split
      · trivial
      split
      · trivial
      rename_i th' hth'
      obtain ⟨d', rfl⟩ := transcript_hash_range hHR _ rfl th' hth'
      refine ⟨lGuard_xpd_label e dE _ _ _ d' rfl rfl (by decide) rfl, fun a' => ?_⟩
      dsimp only
      split <;> trivial
  · trivial

/-- **`put_client_finished` under the contract.** -/
noncomputable def pcfThreaded [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e)
    (hHR : HashRange e) (dE : Bytes_T) (R : TLSnames → Prop) (rngK : S → Rng)
    (o : Except Int ServerPostClientFinished_T → Out) :
    ThreadedViaI (bStepLM rngK) (LMGuard e dE R) FInv rdF (pcfOp o) where
  prog := pcfProg o
  guard cf l := allQ_pcfProg hHR dE R o cf l
  sim cf l s hI := by
    rcases l with _ | (h | h | h | h)
    · simp [pcfProg, pcfOp, rdF, PMF.pure_map]
    rotate_left 1
    · obtain ⟨cfk, c, hc, hcv⟩ : ∃ cfk c, fkV (bGet s .CHT) = .ok cfk ∧
          cipherV true h.ae s = some c := by
        have := hI _ rfl
        simp only [rdF] at this
        split at this <;> simp_all
      have hrd : rdF s (some (.sSF h)) = some (.inl (.inr (c, ServerPostServerFinished h.cr h.sr
          h.algs (hdl .AS) cfk (.SHA256, h.tx)))) := by simp [rdF, hc, hcv]
      simp only [pcfOp, pcfProg, hrd]
      rcases ht : Transcript_transcript_hash (.SHA256, h.tx) with r | th
      · simp [put_client_finished, ServerPostServerFinished, «ServerPostServerFinished.5», ht,
          hrd, PMF.pure_map]
      rcases hp : parse_finished cf with r | vd
      · simp [put_client_finished, ServerPostServerFinished, «ServerPostServerFinished.5», ht,
          hp, hrd, PMF.pure_map]
      have hq : bMac (bGet s) (.vrf .CHT th vd) =
          (hmac_verify .SHA256 cfk th vd).map fun _ => none := by
        simp only [bMac, hc]
      simp only [OracleAdv.run_query, bStepM, PMF.pure_bind, macAns, hq, asOk_map]
      rcases hm : hmac_verify .SHA256 cfk th vd with r | u
      · simp [put_client_finished, ServerPostServerFinished, «ServerPostServerFinished.2»,
          «ServerPostServerFinished.4», «ServerPostServerFinished.5», FinH.algs, hH.algs_hash, ht,
          hp, hm, hrd, PMF.pure_map]
      rcases ht' : Transcript_transcript_hash (.SHA256, txAdd h.tx cf) with r | th'
      · simp [put_client_finished, ServerPostServerFinished, «ServerPostServerFinished.2»,
          «ServerPostServerFinished.4», «ServerPostServerFinished.5», FinH.algs, hH.algs_hash, ht,
          hp, hm, transcript_add_eq, ht', hrd, PMF.pure_map]
      have hr := rdF_xpd_rm hH s th' (some (.sSF h))
      rcases hx : XPD s.1 .RM 0 (hdl .AS) true th' with ⟨r | rms, m'⟩
      all_goals rw [hx] at hr
      all_goals simp [put_client_finished, ServerPostServerFinished, «ServerPostServerFinished.0»,
          «ServerPostServerFinished.1», «ServerPostServerFinished.2»,
          «ServerPostServerFinished.3», «ServerPostServerFinished.4»,
          «ServerPostServerFinished.5», FinH.algs, hH.algs_hash, ht, hp, hm, transcript_add_eq,
          ht', derive_rms, bStepM, bStepOn, lStep, bStep, hAns, hx, hr, hrd, PMF.pure_map]
    all_goals simp only [pcfProg, OracleAdv.run_ret, PMF.pure_map, rdF]
    all_goals split <;> rfl
  pres cf l s hI x hx := by
    rcases l with _ | (h | h | h | h)
    rotate_left 2
    · revert hx
      simp only [pcfProg]
      rcases ht : Transcript_transcript_hash (.SHA256, h.tx) with r | th
      · simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff]
        rintro rfl
        exact hI
      rcases hp : parse_finished cf with r | vd
      · simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff]
        rintro rfl
        exact hI
      rcases hm : asOk (bMac (bGet s) (.vrf .CHT th vd)) with r | u
      · simp only [OracleAdv.run_query, bStepM, PMF.pure_bind, macAns, hm, OracleAdv.run_ret,
          PMF.support_pure, Set.mem_singleton_iff]
        rintro rfl
        exact hI
      rcases ht' : Transcript_transcript_hash (.SHA256, txAdd h.tx cf) with r | th'
      · simp only [OracleAdv.run_query, bStepM, PMF.pure_bind, macAns, hm, OracleAdv.run_ret,
          PMF.support_pure, Set.mem_singleton_iff]
        rintro rfl
        exact hI
      have hr := rdF_xpd_rm hH s th' (some (.sSF h))
      rcases hx : XPD s.1 .RM 0 (hdl .AS) true th' with ⟨r | rms, m'⟩
      all_goals rw [hx] at hr
      all_goals simp [bStepM, macAns, hm, bStepOn, lStep, bStep, hAns, hx]
      all_goals simp_all [FInv]
    all_goals simp only [pcfProg, OracleAdv.run_ret, PMF.support_pure,
      Set.mem_singleton_iff] at hx
    all_goals subst hx; exact hI

omit [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- The program of `get_client_finished` asks queries of the guard at every read set. -/
theorem allQ_gcfProg (hHR : HashRange e) (dE : Bytes_T) (R : TLSnames → Prop)
    (o : Except Int (HandshakeData_T × ClientPostClientFinished_T) → Out) (l : Option FinPh) :
    AllQ (LMGuard e dE R) (gcfProg o () l) := by
  unfold gcfProg
  split
  · split
    · trivial
    · next th hth =>
      obtain ⟨d, rfl⟩ := transcript_hash_range hHR _ rfl th hth
      refine ⟨⟨by decide, d, rfl⟩, fun a => ?_⟩
      dsimp only
      split
      · trivial
      split
      · trivial
      split
      · trivial
      rename_i th' hth'
      obtain ⟨d', rfl⟩ := transcript_hash_range hHR _ rfl th' hth'
      refine ⟨lGuard_xpd_label e dE _ _ _ d' rfl rfl (by decide) rfl, fun a' => ?_⟩
      dsimp only
      split <;> trivial
  · trivial

/-- **`get_client_finished` under the contract.** -/
noncomputable def gcfThreaded [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e)
    (hHR : HashRange e) (dE : Bytes_T) (R : TLSnames → Prop) (rngK : S → Rng)
    (o : Except Int (HandshakeData_T × ClientPostClientFinished_T) → Out) :
    ThreadedViaI (bStepLM rngK) (LMGuard e dE R) FInv rdF (gcfOp o) where
  prog := gcfProg o
  guard _ l := allQ_gcfProg hHR dE R o l
  sim i l s hI := by
    rcases l with _ | (h | h | h | h)
    · simp [gcfProg, gcfOp, rdF, PMF.pure_map]
    rotate_left 3
    · obtain ⟨cfk, c, hc, hcv⟩ : ∃ cfk c, fkV (bGet s .CHT) = .ok cfk ∧
          cipherV false h.ae s = some c := by
        have := hI _ rfl
        simp only [rdF] at this
        split at this <;> simp_all
      have hrd : rdF s (some (.cSF h)) = some (.inr (.inr (c, ClientPostServerFinished h.cr h.sr
          h.algs h.info (hdl .AS) cfk (.SHA256, h.tx)))) := by simp [rdF, hc, hcv]
      simp only [gcfOp, gcfProg, hrd]
      rcases ht : Transcript_transcript_hash (.SHA256, h.tx) with r | th
      · simp [get_client_finished, ClientPostServerFinished, «ClientPostServerFinished.6», ht,
          hrd, PMF.pure_map]
      have hq : bMac (bGet s) (.tag .CHT th) = (hmac_tag .SHA256 cfk th).map some := by
        simp only [bMac, hc]
      simp only [OracleAdv.run_query, bStepM, PMF.pure_bind, macAns, hq, asTag_map]
      rcases hm : hmac_tag .SHA256 cfk th with r | vd
      · simp [get_client_finished, ClientPostServerFinished, «ClientPostServerFinished.2»,
          «ClientPostServerFinished.5», «ClientPostServerFinished.6», FinH.algs, hH.algs_hash, ht,
          hm, hrd, PMF.pure_map]
      rcases hf : finished vd with r | cfin
      · simp [get_client_finished, ClientPostServerFinished, «ClientPostServerFinished.2»,
          «ClientPostServerFinished.5», «ClientPostServerFinished.6», FinH.algs, hH.algs_hash, ht,
          hm, hf, hrd, PMF.pure_map]
      rcases ht' : Transcript_transcript_hash (.SHA256, txAdd h.tx cfin) with r | th'
      · simp [get_client_finished, ClientPostServerFinished, «ClientPostServerFinished.2»,
          «ClientPostServerFinished.5», «ClientPostServerFinished.6», FinH.algs, hH.algs_hash, ht,
          hm, hf, transcript_add_eq, ht', hrd, PMF.pure_map]
      have hr := rdF_xpd_rm hH s th' (some (.cSF h))
      rcases hx : XPD s.1 .RM 0 (hdl .AS) true th' with ⟨r | rms, m'⟩
      all_goals rw [hx] at hr
      all_goals simp [get_client_finished, ClientPostServerFinished, «ClientPostServerFinished.0»,
          «ClientPostServerFinished.1», «ClientPostServerFinished.2»,
          «ClientPostServerFinished.3», «ClientPostServerFinished.4»,
          «ClientPostServerFinished.5», «ClientPostServerFinished.6», FinH.algs, hH.algs_hash, ht,
          hm, hf, transcript_add_eq, ht', derive_rms, bStepM, bStepOn, lStep, bStep, hAns, hx, hr,
          hrd, PMF.pure_map]
    all_goals simp only [gcfProg, OracleAdv.run_ret, PMF.pure_map, rdF]
    all_goals split <;> rfl
  pres i l s hI x hx := by
    rcases l with _ | (h | h | h | h)
    rotate_left 4
    · revert hx
      simp only [gcfProg]
      rcases ht : Transcript_transcript_hash (.SHA256, h.tx) with r | th
      · simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff]
        rintro rfl
        exact hI
      rcases hm : asTag (bMac (bGet s) (.tag .CHT th)) with r | vd
      · simp only [OracleAdv.run_query, bStepM, PMF.pure_bind, macAns, hm, OracleAdv.run_ret,
          PMF.support_pure, Set.mem_singleton_iff]
        rintro rfl
        exact hI
      rcases hf : finished vd with r | cfin
      · simp only [OracleAdv.run_query, bStepM, PMF.pure_bind, macAns, hm, hf, OracleAdv.run_ret,
          PMF.support_pure, Set.mem_singleton_iff]
        rintro rfl
        exact hI
      rcases ht' : Transcript_transcript_hash (.SHA256, txAdd h.tx cfin) with r | th'
      · simp only [OracleAdv.run_query, bStepM, PMF.pure_bind, macAns, hm, hf, ht',
          OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff]
        rintro rfl
        exact hI
      have hr := rdF_xpd_rm hH s th' (some (.cSF h))
      rcases hx : XPD s.1 .RM 0 (hdl .AS) true th' with ⟨r | rms, m'⟩
      all_goals rw [hx] at hr
      all_goals simp only [OracleAdv.run_query, bStepM, PMF.pure_bind, macAns, hm, hf, ht',
        bStepOn, lStep, bStep, hx, PMF.pure_map, hAns, OracleAdv.run_ret, PMF.support_pure,
        Set.mem_singleton_iff]
      all_goals rintro rfl
      all_goals simp_all [FInv]
    all_goals simp only [gcfProg, OracleAdv.run_ret, PMF.support_pure,
      Set.mem_singleton_iff] at hx
    all_goals subst hx; exact hI

/-- Inputs of the Finished functions: `get_server_finished`, `put_client_finished` at a client
Finished, `put_server_finished` at a server Finished, `get_client_finished`. -/
abbrev FinIn : Type := ((Unit ⊕ HandshakeData_T) ⊕ HandshakeData_T) ⊕ Unit

/-- Outputs of the Finished functions. -/
abbrev FinOut : Type :=
  ((Except Int HandshakeData_T ⊕ Except Int ServerPostClientFinished_T) ⊕ Except Int Unit) ⊕
    Except Int (HandshakeData_T × ClientPostClientFinished_T)

/-- **The four Finished functions as one operation** on the sum of their inputs. -/
noncomputable def finOp : FinIn → Option FinSt → BSt → PMF ((FinOut × Option FinSt) × BSt) :=
  Sum.elim
    (Sum.elim
      (Sum.elim (gsfOp fun o => .inl (.inl (.inl o))) (pcfOp fun o => .inl (.inl (.inr o))))
      (psfOp fun o => .inl (.inr o)))
    (gcfOp .inr)

/-- **The four Finished functions under one contract**: the sum of the contracts of
`get_server_finished`, `put_client_finished`, `put_server_finished` and `get_client_finished` at
the provider with MAC queries, the invariant `FInv` and the read `rdF`, at every read set `R`. -/
noncomputable def finThreaded [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e)
    (hHR : HashRange e) (hX : ExpandTotal) (dE : Bytes_T) (R : TLSnames → Prop)
    (rngK : S → Rng) : ThreadedViaI (bStepLM rngK) (LMGuard e dE R) FInv rdF finOp :=
  (((gsfThreaded (Out := FinOut) hH hHR hX dE R rngK fun o => .inl (.inl (.inl o))).sum
    (pcfThreaded (Out := FinOut) hH hHR dE R rngK fun o => .inl (.inl (.inr o)))).sum
    (psfThreaded (Out := FinOut) hH hHR hX dE R rngK fun o => .inl (.inr o))).sum
    (gcfThreaded (Out := FinOut) hH hHR dE R rngK .inr)

/-- **The game link at the Finished functions.** Every adversary of the four Finished functions
with the state of the Finished functions as local state has, at provider states related by
`PRel f e` and a local state of the invariant, the output distribution of its handle form at the
model provider with MAC queries `mStepLM`, under the guard with the empty read set. -/
theorem bertie_fin_game_link {β : Type} [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e)
    (hwE : WExpResp G e) {c : Int} (hc : VrfCode e c) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (hHR : HashRange e) (hX : ExpandTotal)
    (rngK : S → Rng) (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    (Adv : OracleAdv FinIn FinOut β) (l : Option FinPh) (s : BSt) (st : PSt Sc W Sec)
    (hP : PRel f e s st) (hI : FInv s l) :
    (OracleAdv.run (fun (t : Option FinSt × BSt) i =>
        (finOp i t.1 t.2).map fun x => (x.1.1, (x.1.2, x.2))) Adv (rdF s l, s)).map Prod.fst =
      (OracleAdv.run (mStepLM G ks e ((PMF.uniformFintype S).map f) c)
        ((Adv.simulate (fun l i =>
          (finThreaded hH hHR hX dE (fun _ => False) rngK).prog i l) l).bind
            fun x => .ret x.1) st).map Prod.fst :=
  (finThreaded hH hHR hX dE (fun _ => False) rngK).game_link
    (fun s₁ s₂ q hq hR => lmStepSim hH hwE hc dE hdE rngK hkg hen s₁ s₂ q hq hR) Adv l s st hP hI

/-- **The whole hello functions on the provider with MAC queries**: `wholeThreadedRd` lifted by
`threadedM`. -/
noncomputable abbrev wholeThreadedM [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e)
    (dE : Bytes_T) (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (hHR : HashRange e)
    (hT : HashTotal) (hX : ExpandTotal) (R : TLSnames → Prop) (rngF : Array Int → S → Rng)
    (rngK : S → Rng)
    (hfill : ∀ (v : Vector UInt8 32) x, fill_bytes (rngF (vecToArrayInt v) x)
      (Hax.repeat_ (0 : Int) (32 : Int)) = (rngK x, vecToArrayInt v)) :
    ThreadedViaI (bStepLM rngK) (LMGuard e dE R) WInv rdW (wholeOpRd rngF rngK e) :=
  threadedM (wholeThreadedRd hH dE hdE hHR hT hX R rngF rngK hfill) bGet e (.inr none)

/-- **`get_server_signature_no_psk` over the provider with MAC queries**: `sigThreaded` at the
base provider `bStepLM`, so that the signing table extends the provider with MAC queries. -/
noncomputable abbrev sigThreadedM [Fintype S] [Nonempty S] (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (dE : Bytes_T) (R : TLSnames → Prop)
    (rngK : S → Rng) :
    ThreadedViaI (HandleSig.bStepS (bStepLM rngK) e)
      (HandleSig.sGuardOn (LMGuard e dE R) ks e) (HandleSig.SigInv ks e) HandleSig.rdS
      (HandleSig.sigOp e) :=
  HandleSig.sigThreaded ks e (bStepLM rngK) (LMGuard e dE R)

end Instances

end CatCrypt.Crypto.TLS.Bertie.HandleMac
