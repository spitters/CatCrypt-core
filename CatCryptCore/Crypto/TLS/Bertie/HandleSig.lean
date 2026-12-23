/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.HandleLink
public import CatCryptCore.Crypto.TLS.Bertie.HomSteps2
public import CatCryptCore.Crypto.HandleContractInv

/-!
# The server signature of Bertie as a provider query

The signing keys of the server are held in a table of the provider. The query `sign i msg`
signs `msg` at ECDSA-P256 under the key at index `i` of the table, on coins the provider draws;
the answer is the signature or an error. The provider of the extraction (`bStepS`) and the
model provider (`mStepS`) extend a base provider by this query: the extraction signs with
`BertieDeps.sign` at the key bytes of the table, the model with the signature scheme `Sg` at
the signing key of the table and the transcript whose CertificateVerify content is `msg`. At a
message that is the CertificateVerify content of a transcript hash, the two signing steps are
equal distributions (`sign_square`), and per-query couplings of the base providers extend to the
providers with the signing query (`sStepSimOn`).

The extracted `get_server_signature_no_psk` at ECDSA-P256 without PSK is under the extraction
contract with an invariant (`sigThreaded`): its local state is the server state after
ServerHello with the signing key replaced by its index in the table (`SrvH`), read back by
`rdS`; its program computes the EncryptedExtensions, the Certificate and the transcript hash
from the local state and asks one `sign` query. The signing key never crosses the interface: the
program asks no read of a key. The invariant states that the index is in the table and that the
transcript hash, when it is computed, is the hash of a transcript.

## Main definitions

* `SigQ`, `SigA` — the signing query and its answer
* `bSign`, `bStepS` — the signing step and the provider of the extraction with a key table
* `tDec`, `mSign`, `mStepS` — the signing step and the model provider with a key table
* `SRel`, `SigGuard`, `sGuardOn` — the relation of the providers and the guard
* `SrvH`, `rdS`, `sigOp`, `sigProg`, `SigInv` — the handle form of the server state, its read,
  the operation of `get_server_signature_no_psk`, its program and the invariant
* `bStepLS`, `mStepLS`, `LSGuard` — the providers and the guard on `LQG ⊕ SigQ`

## Main results

* `sign_ok` — signing a CertificateVerify content at a key of the hom record succeeds
* `sign_square` — the two signing steps are equal distributions at guarded queries
* `sStepSimOn`, `lsStepSim` — per-query couplings at equal answers and related states
* `get_server_signature_no_psk_eq` — the extracted function at the read state as one call of
  `BertieDeps.sign`
* `sigThreaded`, `sigThreadedL` — `get_server_signature_no_psk` under the contract
-/

@[expose] public section

set_option autoImplicit false
set_option linter.concreteInstances false

open Bertie

namespace CatCrypt.Crypto.TLS.Bertie.HandleSig

open CatCrypt.Crypto.OracleAdv (AllQ)
open CatCrypt.Crypto CatCrypt.Crypto.HandleContract
open CatCrypt.Crypto.TLS.Bertie.HandleProbe CatCrypt.Crypto.TLS.Bertie.HandleStep
open CatCrypt.Crypto.TLS.Bertie.HandleKem CatCrypt.Crypto.TLS.Bertie.HandleLink
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open CatCrypt.XDijkstra (Couples Couples_pure)
open Spec

/-! ## The signing query -/

/-- The signing query of the provider. -/
inductive SigQ where
  /-- Sign `msg` under the signing key at index `i` of the table. -/
  | sign (i : ℕ) (msg : Bytes_T)

/-- The answer to the signing query: the signature, or an error. -/
abbrev SigA : Type := Except Int Bytes_T

variable [BertieDeps]

variable {S Sc W Tr Hs VK SK Sig Sec Rng C T₁ T₂ Q₀ A₀ : Type}

/-- **The signing step of the extraction**: `BertieDeps.sign` at ECDSA-P256 under the key bytes
at the index, on the RNG state of uniform coins; an index outside the table is an error. -/
noncomputable def bSign [Inhabited Rng] [Fintype C] [Nonempty C]
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (tbl : List Bytes_T) : SigQ → PMF SigA
  | .sign i msg =>
    match tbl[i]? with
    | some sk => (PMF.uniformFintype C).map fun c =>
        (BertieDeps.sign .EcdsaSecp256r1Sha256 sk msg (e.sgRng c)).1
    | none => PMF.pure (.error INCORRECT_STATE)

/-- **The provider of the extraction with a key table** over a base provider `b₀`: the base
step on the first component, the signing step on the table. -/
noncomputable def bStepS [Inhabited Rng] [Fintype C] [Nonempty C]
    (b₀ : T₁ → Q₀ → PMF (A₀ × T₁)) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C)
    (s : T₁ × List Bytes_T) : Q₀ ⊕ SigQ → PMF ((A₀ ⊕ SigA) × (T₁ × List Bytes_T))
  | .inl q => (b₀ s.1 q).map fun x => (.inl x.1, (x.2, s.2))
  | .inr q => (bSign e s.2 q).map fun a => (.inr a, s)

open Classical in
/-- The transcript whose CertificateVerify content is `msg`, when there is one. -/
noncomputable def tDec (ks : TlsKS W Tr Hs Sec) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C)
    (msg : Bytes_T) : Option Tr :=
  if h : ∃ t, msg = tlsCVContent (e.hs (ks.th t)) then some h.choose else none

omit [BertieDeps] in
/-- At a CertificateVerify content, `tDec` returns a transcript whose content it is. -/
theorem tDec_spec (ks : TlsKS W Tr Hs Sec) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C)
    (msg : Bytes_T) (h : ∃ t, msg = tlsCVContent (e.hs (ks.th t))) :
    ∃ t, tDec ks e msg = some t ∧ msg = tlsCVContent (e.hs (ks.th t)) :=
  ⟨h.choose, by simp [tDec, h], h.choose_spec⟩

/-- **The signing step of the model**: the signature of `Sg` under the signing key at the index
on the transcript whose CertificateVerify content is the message; an error at an index outside
the table or a message that is no such content. -/
noncomputable def mSign (Sg : PSigScheme Tr VK SK Sig) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (tbl : List SK) : SigQ → PMF SigA
  | .sign i msg =>
    match tbl[i]?, tDec ks e msg with
    | some sk, some t => (Sg.sign sk t).map fun g => .ok (e.sig g)
    | _, _ => PMF.pure (.error INCORRECT_STATE)

/-- **The model provider with a key table** over a base provider `m₀`: the base step on the
first component, the signing step of the model on the table. -/
noncomputable def mStepS (m₀ : T₂ → Q₀ → PMF (A₀ × T₂)) (Sg : PSigScheme Tr VK SK Sig)
    (ks : TlsKS W Tr Hs Sec) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C)
    (st : T₂ × List SK) : Q₀ ⊕ SigQ → PMF ((A₀ ⊕ SigA) × (T₂ × List SK))
  | .inl q => (m₀ st.1 q).map fun x => (.inl x.1, (x.2, st.2))
  | .inr q => (mSign Sg ks e st.2 q).map fun a => (.inr a, st)

/-- **The relation** of the providers with key tables: the base relation, and the table of the
extraction is the encoding of the table of the model. -/
def SRel (R₀ : T₁ → T₂ → Prop) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C)
    (s : T₁ × List Bytes_T) (st : T₂ × List SK) : Prop :=
  R₀ s.1 st.1 ∧ s.2 = st.2.map e.sk

/-- **The guard of the signing query**: the message is the CertificateVerify content of the
hash of a transcript. -/
def SigGuard (ks : TlsKS W Tr Hs Sec) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) :
    SigQ → Prop
  | .sign _ msg => ∃ t, msg = tlsCVContent (e.hs (ks.th t))

/-- **The guard over a base guard** `G₀`: the base guard, and `SigGuard` at the signing query. -/
def sGuardOn (G₀ : Q₀ → Prop) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) : Q₀ ⊕ SigQ → Prop
  | .inl q => G₀ q
  | .inr q => SigGuard ks e q

/-! ## The signing square -/

section Square

variable [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] {G : DHGroup Sc W} {f : S → Sc}
  {Sg : PSigScheme Tr VK SK Sig} {ks : TlsKS W Tr Hs Sec}
  {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}

/-- **Signing succeeds.** At the hom record, `BertieDeps.sign` at the encoding of a signing key
and the CertificateVerify content of a transcript hash returns the encoding of a signature on
every coins. -/
theorem sign_ok (hH : BertieHom G f Sg ks e) (sk : SK) (t : Tr) (c : C) :
    ∃ g, (BertieDeps.sign .EcdsaSecp256r1Sha256 (e.sk sk) (tlsCVContent (e.hs (ks.th t)))
      (e.sgRng c)).1 = .ok (e.sig g) := by
  have hmem : (BertieDeps.sign .EcdsaSecp256r1Sha256 (e.sk sk) (tlsCVContent (e.hs (ks.th t)))
      (e.sgRng c)).1.toOption ∈ ((Sg.sign sk t).map fun g => some (e.sig g)).support := by
    rw [← hH.sign sk t, PMF.mem_support_map_iff]
    exact ⟨c, PMF.mem_support_uniformFintype c, rfl⟩
  rw [PMF.mem_support_map_iff] at hmem
  obtain ⟨g, -, hg⟩ := hmem
  refine ⟨g, ?_⟩
  revert hg
  cases (BertieDeps.sign .EcdsaSecp256r1Sha256 (e.sk sk) (tlsCVContent (e.hs (ks.th t)))
    (e.sgRng c)).1 <;> simp only [Except.toOption, reduceCtorEq, Option.some.injEq,
      false_imp_iff, Except.ok.injEq]
  exact fun h => h.symm

/-- **The signing square.** At the hom record, a table of the extraction that is the encoding of
the table of the model, and a query of `SigGuard`, the two signing steps are equal
distributions. -/
theorem sign_square (hH : BertieHom G f Sg ks e) (sks : List SK) (q : SigQ)
    (hq : SigGuard ks e q) : bSign e (sks.map e.sk) q = mSign Sg ks e sks q := by
  obtain ⟨i, msg⟩ := q
  obtain ⟨t, htd, rfl⟩ := tDec_spec ks e msg hq
  simp only [bSign, mSign, htd, List.getElem?_map]
  rcases sks[i]? with _ | sk
  · rfl
  · have hfun : (fun c => (BertieDeps.sign .EcdsaSecp256r1Sha256 (e.sk sk)
          (tlsCVContent (e.hs (ks.th t))) (e.sgRng c)).1) =
        (fun o : Option Bytes_T => o.elim (Except.error INCORRECT_STATE) Except.ok) ∘
          (fun c => (BertieDeps.sign .EcdsaSecp256r1Sha256 (e.sk sk)
            (tlsCVContent (e.hs (ks.th t))) (e.sgRng c)).1.toOption) := by
      funext c
      obtain ⟨g, hg⟩ := sign_ok hH sk t c
      simp [hg, Except.toOption]
    simp only [Option.map_some]
    rw [hfun, ← PMF.map_comp, hH.sign, PMF.map_comp]
    rfl

/-- **The step simulation over a base step.** At per-query couplings of the base providers along
`R₀` at the queries of `G₀`, each query of `sGuardOn G₀` has a coupling of the providers with key
tables at equal answers and related states. -/
theorem sStepSimOn (hH : BertieHom G f Sg ks e) {G₀ : Q₀ → Prop} {R₀ : T₁ → T₂ → Prop}
    {b₀ : T₁ → Q₀ → PMF (A₀ × T₁)} {m₀ : T₂ → Q₀ → PMF (A₀ × T₂)}
    (h₀ : ∀ s₁ s₂ q, G₀ q → R₀ s₁ s₂ →
      Couples (b₀ s₁ q) (m₀ s₂ q) (fun x y => x.1 = y.1 ∧ R₀ x.2 y.2))
    (s : T₁ × List Bytes_T) (st : T₂ × List SK) (q : Q₀ ⊕ SigQ) (hq : sGuardOn G₀ ks e q)
    (hR : SRel R₀ e s st) :
    Couples (bStepS b₀ e s q) (mStepS m₀ Sg ks e st q)
      (fun x y => x.1 = y.1 ∧ SRel R₀ e x.2 y.2) := by
  rcases q with q | q
  · exact couples_map (h₀ s.1 st.1 q hq hR.1) _ _ _ fun x y hxy =>
      ⟨congrArg Sum.inl hxy.1, hxy.2, hR.2⟩
  · simp only [bStepS, mStepS]
    rw [hR.2, sign_square hH st.2 q hq]
    exact couples_map_same _ _ _ _ fun _ => ⟨rfl, hR.1, hR.2⟩

end Square

/-! ## The server state after ServerHello in handle form -/

/-- The handle form of the server state after ServerHello at the ciphersuite
`(SHA256, ae, ECDSA-P256, kem, false, zr)`: the signing key is replaced by its index in the key
table of the provider. -/
structure SrvH where
  /-- The client random. -/
  cr : Bytes_T
  /-- The server random. -/
  sr : Bytes_T
  /-- The AEAD algorithm of the ciphersuite. -/
  ae : AeadAlgorithm
  /-- The KEM of the ciphersuite. -/
  kem : KemScheme
  /-- The zero-RTT flag of the ciphersuite. -/
  zr : Bool
  /-- The certificate of the server. -/
  cert : Bytes_T
  /-- The index of the signing key in the key table. -/
  idx : ℕ
  /-- The PSK of the server entry. -/
  pso : Option Bytes_T
  /-- The master-secret handle. -/
  ms : TLSnames × HashAlgorithm × Int
  /-- The client finished key. -/
  cfk : Bytes_T
  /-- The server finished key. -/
  sfk : Bytes_T
  /-- The transcript. -/
  tx : HashAlgorithm × HandshakeData_T

/-- The ciphersuite of a server state in handle form. -/
def sigCs (l : SrvH) :
    HashAlgorithm × AeadAlgorithm × SignatureScheme × KemScheme × Bool × Bool :=
  (.SHA256, l.ae, .EcdsaSecp256r1Sha256, l.kem, false, l.zr)

/-- The server state after ServerHello of a handle form and a signing key. -/
def srvSt (l : SrvH) (sk : Bytes_T) : ServerPostServerHello_T :=
  ServerPostServerHello l.cr l.sr (sigCs l) (l.cert, sk, l.pso) l.ms l.cfk l.sfk l.tx

/-- **The read of the server state**: the signing key is the entry of the key table at the index
of the handle form; there is no server state at an index outside the table. -/
def rdS (s : T₁ × List Bytes_T) (l : Option SrvH) : Option ServerPostServerHello_T :=
  l.bind fun l => s.2[l.idx]?.map (srvSt l)

/-- The output of `get_server_signature_no_psk`: EncryptedExtensions, Certificate,
CertificateVerify and the server state after CertificateVerify. -/
abbrev SigOut : Type :=
  HandshakeData_T × HandshakeData_T × HandshakeData_T × ServerPostCertificateVerify_T

/-- The EncryptedExtensions, the Certificate and the transcript hash after both, computed from a
server state in handle form, as in the lines of `get_server_signature_no_psk` before signing. -/
noncomputable def sigHash (l : SrvH) : Except Int (HandshakeData_T × HandshakeData_T × Bytes_T) :=
  match encrypted_extensions (sigCs l) with
  | .ok ee =>
    match server_certificate (sigCs l) l.cert with
    | .ok sc =>
      match Transcript_transcript_hash (Transcript_add (Transcript_add l.tx ee) sc) with
      | .ok th => .ok (ee, sc, th)
      | .error r => .error r
    | .error r => .error r
  | .error r => .error r

/-- The signed content at a transcript hash, as `get_server_signature_no_psk` forms it. -/
noncomputable def cvMsg (th : Bytes_T) : Bytes_T :=
  Bytes_concat (Bytes_from_slice PREFIX_SERVER_SIGNATURE) th

/-- The lines of `get_server_signature_no_psk` after signing: the CertificateVerify of the
signature and the server state after it. -/
noncomputable def sigFin (l : SrvH) (ee sc : HandshakeData_T) : SigA → Except Int SigOut
  | .ok sig =>
    match certificate_verify (sigCs l) sig with
    | .ok scv => .ok (ee, sc, scv, ServerPostCertificateVerify l.cr l.sr (sigCs l) l.ms l.cfk
        l.sfk (Transcript_add (Transcript_add (Transcript_add l.tx ee) sc) scv))
    | .error r => .error r
  | .error r => .error r

/-- **`get_server_signature_no_psk` as one call of `BertieDeps.sign`.** At the server state of a
handle form and a signing key, the extracted function computes `sigHash`, signs its signed
content under the key, and finishes with `sigFin`. -/
theorem get_server_signature_no_psk_eq [Inhabited Rng] (l : SrvH) (sk : Bytes_T) (r : Rng) :
    get_server_signature_no_psk (srvSt l sk) r =
      match sigHash l with
      | .error c => (.error c, r)
      | .ok (ee, sc, th) =>
        (sigFin l ee sc (BertieDeps.sign .EcdsaSecp256r1Sha256 sk (cvMsg th) r).1,
          (BertieDeps.sign .EcdsaSecp256r1Sha256 sk (cvMsg th) r).2) := by
  simp only [get_server_signature_no_psk, srvSt, sigHash, sigCs, ServerPostServerHello,
    «ServerPostServerHello.ciphersuite», «ServerPostServerHello.transcript», «ServerInfo.cert»,
    «ServerPostServerHello.server», Algorithms_signature, «.signature», «ServerInfo.sk»,
    «.client_random», «.server_random», «.master_secret», «.cfk», «.sfk», sigFin, cvMsg]
  repeat' split
  all_goals grind

/-! ## `get_server_signature_no_psk` under the contract -/

/-- The signing answer of an answer of the interface. -/
def sigAns : A₀ ⊕ SigA → SigA
  | .inr a => a
  | .inl _ => .error INCORRECT_STATE

open Classical in
/-- **The program of `get_server_signature_no_psk`** without its local state: compute `sigHash`,
ask the signing query at the index and the signed content, finish with `sigFin`. -/
noncomputable def sigCore (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) :
    Option SrvH → OracleAdv (Q₀ ⊕ SigQ) (A₀ ⊕ SigA) (Except Int SigOut)
  | none => .ret (.error INCORRECT_STATE)
  | some l =>
    match sigHash l with
    | .error r => .ret (.error r)
    | .ok (ee, sc, th) =>
      if SigGuard ks e (.sign l.idx (cvMsg th)) then
        .query (.inr (.sign l.idx (cvMsg th))) fun a => .ret (sigFin l ee sc (sigAns a))
      else .ret (.error INCORRECT_STATE)

/-- **The program of `get_server_signature_no_psk`**: `sigCore`, with the local state kept. -/
noncomputable def sigProg (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (_ : Unit) (l : Option SrvH) :
    OracleAdv (Q₀ ⊕ SigQ) (A₀ ⊕ SigA) (Except Int SigOut × Option SrvH) :=
  (sigCore ks e l).bind fun o => .ret (o, l)

/-- **The operation of `get_server_signature_no_psk`** at the RNG state of uniform coins; the
provider state and the server state are kept. -/
noncomputable def sigOp [Inhabited Rng] [Fintype C] [Nonempty C]
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) :
    Unit → Option ServerPostServerHello_T → T₁ × List Bytes_T →
      PMF ((Except Int SigOut × Option ServerPostServerHello_T) × (T₁ × List Bytes_T))
  | _, some st, s => (PMF.uniformFintype C).map fun c =>
      (((get_server_signature_no_psk st (e.sgRng c)).1, some st), s)
  | _, none, s => PMF.pure ((.error INCORRECT_STATE, none), s)

/-- The transcript hash of a handle form, when it is computed, is the hash of a transcript. -/
def SrvDec (ks : TlsKS W Tr Hs Sec) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (l : SrvH) :
    Prop :=
  ∀ ee sc th, sigHash l = .ok (ee, sc, th) → ∃ t, th = e.hs (ks.th t)

/-- **The invariant**: the index of the handle form is in the key table, and its transcript hash
is the hash of a transcript. -/
def SigInv (ks : TlsKS W Tr Hs Sec) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C)
    (s : T₁ × List Bytes_T) (l : Option SrvH) : Prop :=
  ∀ l', l = some l' → l'.idx < s.2.length ∧ SrvDec ks e l'

/-- `sigCore` asks signing queries of `SigGuard` only. -/
theorem allQ_sigCore (ks : TlsKS W Tr Hs Sec) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C)
    (P : Q₀ ⊕ SigQ → Prop) (hP : ∀ q, SigGuard ks e q → P (.inr q)) (l : Option SrvH) :
    AllQ P (sigCore (A₀ := A₀) ks e l) := by
  rcases l with _ | l
  · trivial
  · unfold sigCore
    repeat' split
    all_goals first | trivial | exact ⟨hP _ ‹_›, fun _ => trivial⟩

/-- A run at the provider with a key table of a program that asks only signing queries keeps
the provider state. -/
theorem run_bStepS_state [Inhabited Rng] [Fintype C] [Nonempty C] {β : Type}
    (b₀ : T₁ → Q₀ → PMF (A₀ × T₁)) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C)
    (p : OracleAdv (Q₀ ⊕ SigQ) (A₀ ⊕ SigA) β) (hp : AllQ (fun q => q.isRight = true) p)
    (s : T₁ × List Bytes_T) :
    ∀ x ∈ (OracleAdv.run (bStepS b₀ e) p s).support, x.2 = s := by
  induction p generalizing s with
  | ret b => grind [OracleAdv.run_ret, PMF.support_pure]
  | rand p k ih =>
    intro x hx
    simp only [OracleAdv.run_rand, PMF.mem_support_bind_iff] at hx
    obtain ⟨b, -, hx⟩ := hx
    exact ih b (hp b) s x hx
  | query q k ih =>
    rcases q with q | q
    · exact absurd hp.1 (by simp)
    · intro x hx
      simp only [OracleAdv.run_query, bStepS, PMF.bind_map, PMF.mem_support_bind_iff,
        Function.comp_apply] at hx
      obtain ⟨a, -, hx⟩ := hx
      exact ih _ (hp.2 _) s x hx

/-- **`get_server_signature_no_psk` under the contract.** At the provider with a key table over
any base provider, the guard `sGuardOn G₀`, the invariant `SigInv` and the read `rdS`, the
extracted function at ECDSA-P256 is the run of its program, which asks one signing query and no
read of a key. -/
noncomputable def sigThreaded [Inhabited Rng] [Fintype C] [Nonempty C]
    (ks : TlsKS W Tr Hs Sec) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C)
    (b₀ : T₁ → Q₀ → PMF (A₀ × T₁)) (G₀ : Q₀ → Prop) :
    ThreadedViaI (bStepS b₀ e) (sGuardOn G₀ ks e) (SigInv ks e) rdS (sigOp e) where
  prog := sigProg ks e
  guard _ l := AllQ.bind (allQ_sigCore ks e _ (fun _ h => h) l) fun _ => trivial
  sim _ l s hI := by
    rcases l with _ | l
    · simp [sigProg, sigCore, sigOp, rdS, PMF.pure_map]
    · obtain ⟨hidx, hdec⟩ := hI l rfl
      obtain ⟨sk, hsk⟩ : ∃ sk, s.2[l.idx]? = some sk := ⟨_, List.getElem?_eq_getElem hidx⟩
      have hrd : rdS s (some l) = some (srvSt l sk) := by simp [rdS, hsk]
      rw [hrd]
      simp only [sigOp, get_server_signature_no_psk_eq, sigProg, run_bind_ret_map, PMF.map_comp]
      rcases hh : sigHash l with r | ⟨ee, sc, th⟩
      · simp only [sigCore, hh, OracleAdv.run_ret, PMF.pure_map, Function.comp_apply, hrd]
        exact PMF.map_const _ _
      · obtain ⟨t, rfl⟩ := hdec ee sc th hh
        have hg : SigGuard ks e (.sign l.idx (cvMsg (e.hs (ks.th t)))) :=
          ⟨t, prefix_server_signature _⟩
        simp only [sigCore, hh, hg, ↓reduceIte, OracleAdv.run_query, OracleAdv.run_ret, bStepS,
          bSign, hsk, sigAns, PMF.bind_map, PMF.map_comp, Function.comp_def]
        rw [PMF.map_bind, ← PMF.bind_pure_comp]
        simp only [PMF.pure_map, hrd, Function.comp_def]
  pres _ l s hI x hx := by
    rw [sigProg, run_bind_ret_map, PMF.mem_support_map_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    dsimp only
    rw [run_bStepS_state b₀ e _ (allQ_sigCore ks e _ (fun _ _ => rfl) l) s y hy]
    exact hI

/-! ## The providers on `LQG` with a key table -/

variable [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] {G : DHGroup Sc W} {f : S → Sc}
  {Sg : PSigScheme Tr VK SK Sig} {ks : TlsKS W Tr Hs Sec}
  {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}

/-- **The provider of the extraction** on `LQG ⊕ SigQ`: `bStepL` with a key table. -/
noncomputable abbrev bStepLS [Fintype S] [Nonempty S] (rngK : S → Rng)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) :
    BSt × List Bytes_T → LQG ⊕ SigQ → PMF ((LAG ⊕ SigA) × (BSt × List Bytes_T)) :=
  bStepS (bStepL rngK) e

/-- **The model provider** on `LQG ⊕ SigQ`: `mStepL` with a key table. -/
noncomputable abbrev mStepLS (G : DHGroup Sc W) (Sg : PSigScheme Tr VK SK Sig)
    (ks : TlsKS W Tr Hs Sec) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (ν : PMF Sc) :
    PSt Sc W Sec × List SK → LQG ⊕ SigQ → PMF ((LAG ⊕ SigA) × (PSt Sc W Sec × List SK)) :=
  mStepS (mStepL G ks e ν) Sg ks e

/-- **The guard** on `LQG ⊕ SigQ`: `LPGuard` and `SigGuard`. -/
abbrev LSGuard (ks : TlsKS W Tr Hs Sec) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C)
    (dE : Bytes_T) (R : TLSnames → Prop) : LQG ⊕ SigQ → Prop :=
  sGuardOn (LPGuard e dE R) ks e

/-- **The step simulation on `LQG ⊕ SigQ`.** At the guard and the relation, each query has a
coupling of the provider of the extraction with the model provider at the scalars of uniform
coins, at equal answers and related states. -/
theorem lsStepSim [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e)
    (hwE : WExpResp G e) (dE : Bytes_T) (hdE : BertieDeps.hash .SHA256 #[] = .ok dE)
    (rngK : S → Rng) (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    {R : TLSnames → Prop} (s : BSt × List Bytes_T) (st : PSt Sc W Sec × List SK)
    (q : LQG ⊕ SigQ) (hq : LSGuard ks e dE R q) (hR : SRel (PRel f e) e s st) :
    Couples (bStepLS rngK e s q) (mStepLS G Sg ks e ((PMF.uniformFintype S).map f) st q)
      (fun x y => x.1 = y.1 ∧ SRel (PRel f e) e x.2 y.2) :=
  sStepSimOn hH (fun s₁ s₂ q hq hR => lpStepSim hH hwE dE hdE rngK hkg hen s₁ s₂ q hq hR)
    s st q hq hR

/-- **`get_server_signature_no_psk` under the contract on `LQG ⊕ SigQ`.** -/
noncomputable abbrev sigThreadedL [Fintype S] [Nonempty S] (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (dE : Bytes_T) (R : TLSnames → Prop)
    (rngK : S → Rng) :
    ThreadedViaI (bStepLS rngK e) (LSGuard ks e dE R) (SigInv ks e) rdS (sigOp e) :=
  sigThreaded ks e (bStepL rngK) (LPGuard e dE R)

end CatCrypt.Crypto.TLS.Bertie.HandleSig
