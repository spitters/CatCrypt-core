/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.HandleMac
public import CatCryptCore.Crypto.HandleContractLift

/-!
# The local state of the handshake functions of Bertie under one contract

The provider of the chain (`bStepC`) is Bertie's store with KEM queries, reads and MAC queries,
extended by the table of signing keys with the signing query. The local state of the chain
(`ChH`) has three slots: the hello slots of `HandleWhole`, the server state after ServerHello
with the signing key named by its index in the key table (`SrvPH`), and the slot of the Finished
functions (`FinPh`). The server state after ServerHello is read by `rdPS` from the values at
`CHT` and `SHT` and the key table; the master-secret handle is `hdl .AS`.

## Main definitions

* `ThreadedViaI.focusSnd` — a contract on the second slot of a product local state
* `HashTr` — every SHA-256 output is the encoding of the Transcript-Hash of a model transcript
* `bStepC`, `CGuard` — the provider and the guard of the chain
* `SrvPH`, `rdPS`, `SrvInI` — the server state after ServerHello with the signing key by index,
  its read, and the inputs of `get_server_hello` with the key by index
* `CPForm`, `CPInv`, `WInvP`, `SPInv`, `ChInv`, `rdCh` — the invariant and the read of the
  local state of the chain

## Main results

* `hashRange_of_tr`, `transcript_hash_tr` — consequences of `HashTr`
* `hkMsV_fk` — the finished keys of a successful `hkMsV`
* `htEq_slots` — the hello and server slots at states that agree at `CHT`, `SHT` and the tables
-/

@[expose] public section

set_option autoImplicit false
set_option linter.concreteInstances false

namespace CatCrypt.Crypto.HandleContract

open CatCrypt.Crypto.OracleAdv (AllQ)

variable {Q A S₁ L₁ L₂ M₁ M₂ In Out : Type}

/-- **A contract on the second slot of a product local state.** The first slot has its own read
`rdM` and invariant `InvM`; the operation replaces it by `uV` of its value and the program by
`uH` of its handles. The runs of the programs must keep `InvM` at the updated slot and read it to
the updated value. -/
def ThreadedViaI.focusSnd {st : S₁ → Q → PMF (A × S₁)} {G : Q → Prop} {Inv : S₁ → L₂ → Prop}
    {rd : S₁ → L₂ → L₁} {op : In → L₁ → S₁ → PMF ((Out × L₁) × S₁)}
    (T : ThreadedViaI st G Inv rd op) (InvM : S₁ → M₂ → Prop) (rdM : S₁ → M₂ → M₁)
    (uH : M₂ → M₂) (uV : M₁ → M₁)
    (hkeep : ∀ i l m s, Inv s l → InvM s m → ∀ x ∈ (OracleAdv.run st (T.prog i l) s).support,
      InvM x.2 (uH m) ∧ rdM x.2 (uH m) = uV (rdM s m)) :
    ThreadedViaI st G (fun s (l : M₂ × L₂) => InvM s l.1 ∧ Inv s l.2)
      (fun s (l : M₂ × L₂) => (rdM s l.1, rd s l.2))
      (fun i (l : M₁ × L₁) s => (op i l.2 s).map fun x => ((x.1.1, (uV l.1, x.1.2)), x.2)) where
  prog i l := (T.prog i l.2).bind fun x => .ret (x.1, (uH l.1, x.2))
  guard i l := AllQ.bind (T.guard i l.2) fun _ => trivial
  sim i l s hI := by
    rw [T.sim i l.2 s hI.2, run_bind_ret_map, PMF.map_comp, PMF.map_comp]
    simp only [← PMF.bind_pure_comp]
    exact PMF.bind_congr_support _ _ _ fun x hx => by
      simp [(hkeep i l.2 l.1 s hI.2 hI.1 x hx).2, Function.comp_def]
  pres i l s hI x hx := by
    rw [run_bind_ret_map, PMF.mem_support_map_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨(hkeep i l.2 l.1 s hI.2 hI.1 y hy).1, T.pres i l.2 s hI.2 y hy⟩

end CatCrypt.Crypto.HandleContract

open Bertie
open CatCrypt.Hax.ReprBridge (vecToArrayInt)

namespace CatCrypt.Crypto.TLS.Bertie.HandleChain

open CatCrypt.Crypto.OracleAdv (AllQ)
open CatCrypt.Crypto CatCrypt.Crypto.HandleContract
open CatCrypt.Crypto.TLS.Bertie.HandleProbe CatCrypt.Crypto.TLS.Bertie.HandleStep
open CatCrypt.Crypto.TLS.Bertie.HandleKem CatCrypt.Crypto.TLS.Bertie.HandleLink
open CatCrypt.Crypto.TLS.Bertie.HandleWhole CatCrypt.Crypto.TLS.Bertie.HandleMac
open CatCrypt.Crypto.TLS.Bertie.HandleSig
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open Spec

variable [BertieDeps]

variable {S Sc W Tr Hs VK SK Sig Sec Rng C : Type}

/-! ## The hypothesis on SHA-256 and the provider -/

/-- Every SHA-256 output is the encoding of the Transcript-Hash of a transcript of the model. -/
def HashTr (ks : TlsKS W Tr Hs Sec) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) : Prop :=
  ∀ x d, BertieDeps.hash .SHA256 x = .ok d → ∃ t, d = e.hs (ks.th t)

/-- `HashTr` gives `HashRange`. -/
theorem hashRange_of_tr {ks : TlsKS W Tr Hs Sec} {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}
    (h : HashTr ks e) : HashRange e := fun x d hd => by
  obtain ⟨t, rfl⟩ := h x d hd
  exact ⟨_, rfl⟩

/-- `HashTr` from the hash law of the hom record and a transcript encoding onto the byte
strings. -/
theorem hashTr_of_tr_surj {ks : TlsKS W Tr Hs Sec} {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}
    (hh : ∀ t : Tr, BertieDeps.hash .SHA256 (e.tr t) = .ok (e.hs (ks.th t)))
    (hs : Function.Surjective e.tr) : HashTr ks e := fun x d hd => by
  obtain ⟨t, rfl⟩ := hs x
  rw [hh t] at hd
  injection hd with hd
  exact ⟨t, hd.symm⟩

/-- The hash of a transcript at SHA-256 is the encoding of the Transcript-Hash of a transcript of
the model. -/
theorem transcript_hash_tr {ks : TlsKS W Tr Hs Sec} {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}
    (hR : HashTr ks e) (tx : HashAlgorithm × HandshakeData_T) (htx : tx.1 = .SHA256)
    (th : Bytes_T) (h : Transcript_transcript_hash tx = .ok th) : ∃ t, th = e.hs (ks.th t) := by
  obtain ⟨a, d⟩ := tx
  obtain rfl : a = .SHA256 := htx
  simp only [Transcript_transcript_hash, «.hash_algorithm», «Transcript.transcript»,
    «HandshakeData.0»] at h
  grind [HashTr]

/-- **The provider of the chain**: Bertie's store with KEM queries, reads and MAC queries
(`bStepLM`), and the table of signing keys with the signing query. -/
noncomputable abbrev bStepC [Inhabited Rng] [Fintype C] [Nonempty C] [Fintype S] [Nonempty S]
    (rngK : S → Rng) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) :
    BSt × List Bytes_T → (LQG ⊕ MacQ) ⊕ SigQ →
      PMF (((LAG ⊕ MacA) ⊕ SigA) × (BSt × List Bytes_T)) :=
  bStepS (bStepLM rngK) e

/-- **The guard of the chain**: `LMGuard` and `SigGuard`. -/
abbrev CGuard (ks : TlsKS W Tr Hs Sec) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C)
    (dE : Bytes_T) (R : TLSnames → Prop) : (LQG ⊕ MacQ) ⊕ SigQ → Prop :=
  sGuardOn (LMGuard e dE R) ks e

/-! ## The server state after ServerHello with the signing key by index -/

/-- The handle form of the server state after ServerHello at the ciphersuite
`(SHA256, ae, ECDSA-P256, X25519, false, zr)` without PSK: the public fields and the index of the
signing key in the key table. The finished keys are the values read at `CHT` and `SHT`, and the
master-secret handle is `hdl .AS`. -/
structure SrvPH where
  /-- The client random. -/
  cr : Bytes_T
  /-- The server random. -/
  sr : Bytes_T
  /-- The AEAD algorithm of the ciphersuite. -/
  ae : AeadAlgorithm
  /-- The zero-RTT flag of the ciphersuite. -/
  zr : Bool
  /-- The certificate of the server. -/
  cert : Bytes_T
  /-- The index of the signing key in the key table. -/
  idx : ℕ
  /-- The transcript at SHA-256. -/
  tx : HandshakeData_T

/-- The handle form of `HandleSig` of a server handle form at the finished keys `cfk`, `sfk`. -/
def SrvPH.toH (h : SrvPH) (cfk sfk : Bytes_T) : SrvH where
  cr := h.cr
  sr := h.sr
  ae := h.ae
  kem := .X25519
  zr := h.zr
  cert := h.cert
  idx := h.idx
  pso := none
  ms := hdl .AS
  cfk := cfk
  sfk := sfk
  tx := (.SHA256, h.tx)

/-- The server state after ServerHello with its cipher states. -/
abbrev SrvPost : Type := Duplex × ServerPostServerHello_T

/-- **The read of the server state after ServerHello**: the handshake keys of the values at `CHT`
and `SHT`, and the signing key at the index in the key table; no state if a key fails. -/
noncomputable def rdPS (s : BSt × List Bytes_T) : Option SrvPH → Option SrvPost
  | some h =>
    match hkMsV h.ae (bGet s.1 .CHT) (bGet s.1 .SHT), s.2[h.idx]? with
    | .ok k, some sk =>
      some (DuplexCipherStateH_new k.2.1 0 k.1 0, srvSt (h.toH k.2.2.1 k.2.2.2) sk)
    | _, _ => none
  | none => none

/-- Inputs of the whole `get_server_hello` at SHA-256, X25519 and ECDSA-P256 without PSK, with
the signing key named by its index in the key table. -/
structure SrvInI (W : Type) where
  /-- The client random. -/
  crand : Bytes_T
  /-- The session identifier. -/
  sid : Bytes_T
  /-- The AEAD algorithm of the ciphersuite. -/
  ae : AeadAlgorithm
  /-- The 0-RTT flag of the ciphersuite. -/
  zr : Bool
  /-- The client share. -/
  X : W
  /-- The server certificate. -/
  cert : Bytes_T
  /-- The index of the signing key in the key table. -/
  idx : ℕ
  /-- The transcript after ClientHello. -/
  tx : HandshakeData_T
  /-- The server random. -/
  srand : Vector UInt8 32

/-- The ciphersuite of an input. -/
def SrvInI.cs (i : SrvInI W) :
    HashAlgorithm × AeadAlgorithm × SignatureScheme × KemScheme × Bool × Bool :=
  (.SHA256, i.ae, .EcdsaSecp256r1Sha256, .X25519, false, i.zr)

/-- The input of `HandleWhole` at the signing key `sk`. -/
def SrvInI.toIn (i : SrvInI W) (sk : Bytes_T) : SrvIn W where
  crand := i.crand
  sid := i.sid
  ae := i.ae
  sa := .EcdsaSecp256r1Sha256
  pm := false
  zr := i.zr
  X := i.X
  cert := i.cert
  skey := sk
  tx := i.tx
  srand := i.srand

/-- The server handle form after the ServerHello `sh`. -/
noncomputable def SrvInI.ph (i : SrvInI W) (sh : HandshakeData_T) : SrvPH where
  cr := i.crand
  sr := Hax.into (vecToArrayInt i.srand)
  ae := i.ae
  zr := i.zr
  cert := i.cert
  idx := i.idx
  tx := txAdd i.tx sh

/-! ## The local state of the chain and its invariant -/

/-- The client state after ServerHello in the form `cliFill` writes: the master-secret handle is
`hdl .AS`, the hash algorithm is SHA-256, and the finished keys are those of the handshake keys. -/
def CPForm (h : PostHelloH) : Prop :=
  ∃ cr sr a info tx, a.1 = HashAlgorithm.SHA256 ∧ ∀ k : HkMs,
    (h.2 k).2 = .inr (ClientPostServerHello cr sr a info (hdl .AS) k.2.2.1 k.2.2.2 (.SHA256, tx))

/-- The invariant of the client slot after ServerHello: it reads to a state, in the form of
`CPForm`. -/
def CPInv (s : BSt) (p : Option PostHelloH) : Prop :=
  ∀ h, p = some h → (∃ k, hkMsV h.1 (bGet s .CHT) (bGet s .SHT) = .ok k) ∧ CPForm h

/-- The invariant of the hello slots: `WInv` and `CPInv`. -/
def WInvP (s : BSt) (l : WStH) : Prop := WInv s l ∧ CPInv s l.2

/-- The invariant of the server slot after ServerHello: the key table has at least `n` entries,
and a server handle form has its index in the table and reads to handshake keys. -/
def SPInv (n : ℕ) (s : BSt × List Bytes_T) (p : Option SrvPH) : Prop :=
  n ≤ s.2.length ∧ ∀ h, p = some h →
    h.idx < s.2.length ∧ ∃ k, hkMsV h.ae (bGet s.1 .CHT) (bGet s.1 .SHT) = .ok k

/-- The local state of the chain in handle form: the hello slots, the server slot after
ServerHello, and the slot of the Finished functions. -/
abbrev ChH : Type := (WStH × Option SrvPH) × Option FinPh

/-- The local state of the chain. -/
abbrev ChSt : Type := (WSt × Option SrvPost) × Option FinSt

/-- **The invariant of the chain.** -/
def ChInv (n : ℕ) (s : BSt × List Bytes_T) (l : ChH) : Prop :=
  (WInvP s.1 l.1.1 ∧ SPInv n s l.1.2) ∧ FInv s.1 l.2

/-- **The read of the local state of the chain**: `rdW`, `rdPS` and `rdF`. -/
noncomputable def rdCh (s : BSt × List Bytes_T) (l : ChH) : ChSt :=
  ((rdW s.1 l.1.1, rdPS s l.1.2), rdF s.1 l.2)

/-! ## Facts on the reads -/

/-- A successful `hkMsV` has the finished keys of the two values. -/
theorem hkMsV_fk {ae : AeadAlgorithm} {c d : Option Bytes_T} {k : HkMs}
    (h : hkMsV ae c d = .ok k) : fkV c = .ok k.2.2.1 ∧ fkV d = .ok k.2.2.2 := by
  unfold hkMsV at h
  grind

/-- Two provider states that agree at `CHT`, `SHT` and the tables. -/
def HTEq (s' s : BSt × List Bytes_T) : Prop :=
  bGet s'.1 .CHT = bGet s.1 .CHT ∧ bGet s'.1 .SHT = bGet s.1 .SHT ∧ s'.1.2 = s.1.2 ∧ s'.2 = s.2

/-- The hello and server slots read the same and keep their invariant at states of `HTEq`. -/
theorem htEq_slots {n : ℕ} {s' s : BSt × List Bytes_T} (h : HTEq s' s) (m : WStH × Option SrvPH)
    (hm : WInvP s.1 m.1 ∧ SPInv n s m.2) :
    (WInvP s'.1 m.1 ∧ SPInv n s' m.2) ∧
      (rdW s'.1 m.1, rdPS s' m.2) = (rdW s.1 m.1, rdPS s m.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨⟨c, p⟩, q⟩ := m
  simp only [WInvP, WInv, CInv, CPInv, SPInv, rdW, rdC, rdP, rdPS, h1, h2, h3, h4] at hm ⊢
  grind

end CatCrypt.Crypto.TLS.Bertie.HandleChain
