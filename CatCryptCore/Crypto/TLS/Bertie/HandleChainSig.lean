/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.HandleChain

/-!
# The server signature and its verification on the local state of the chain

`get_server_signature_no_psk` and `put_server_signature` as contracts at the provider of the
chain (`bStepC`), its guard (`CGuard`), its invariant (`ChInv`) and its read (`rdCh`). The server
signature reads the server slot after ServerHello, asks one signing query at the index of the
signing key, and writes the server state after CertificateVerify into the slot of the Finished
functions. The verification of the signature by the client is a pure program on the client slot
after ServerHello; it writes the client state after CertificateVerify into the slot of the
Finished functions.

## Main definitions

* `sigProgC`, `sigOpC` — the program and the operation of `get_server_signature_no_psk` on the
  local state of the chain
* `pssH`, `pssOp` — the program and the operation of `put_server_signature` on the local state of
  the chain

## Main results

* `sigHash_tr` — the transcript hash of the server slot is the hash of a model transcript
* `sigThreadedC` — `get_server_signature_no_psk` under the contract of the chain
* `pss_eq` — `put_server_signature` depends on the master-secret handle and the finished keys only
  through the same fields of its result
* `pssThreaded` — `put_server_signature` under the contract of the chain
-/

@[expose] public section

set_option autoImplicit false
set_option linter.concreteInstances false

open Bertie

namespace CatCrypt.Crypto.TLS.Bertie.HandleChainSig

open CatCrypt.Crypto.OracleAdv (AllQ)
open CatCrypt.Crypto CatCrypt.Crypto.HandleContract
open CatCrypt.Crypto.TLS.Bertie.HandleProbe CatCrypt.Crypto.TLS.Bertie.HandleStep
open CatCrypt.Crypto.TLS.Bertie.HandleKem CatCrypt.Crypto.TLS.Bertie.HandleLink
open CatCrypt.Crypto.TLS.Bertie.HandleWhole CatCrypt.Crypto.TLS.Bertie.HandleMac
open CatCrypt.Crypto.TLS.Bertie.HandleSig CatCrypt.Crypto.TLS.Bertie.HandleChain
open Spec

variable [BertieDeps]

variable {S Sc W Tr Hs VK SK Sig Sec Rng C Out : Type}

/-! ## The server signature -/

/-- The transcript hash of the server slot, when it is computed, is the hash of a transcript of
the model. -/
theorem sigHash_tr {ks : TlsKS W Tr Hs Sec} {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}
    (hR : HashTr ks e) (h : SrvPH) (a b : Bytes_T) {ee sc : HandshakeData_T} {th : Bytes_T}
    (hs : sigHash (h.toH a b) = .ok (ee, sc, th)) : ∃ t, th = e.hs (ks.th t) := by
  unfold sigHash at hs
  repeat' split at hs
  all_goals cases hs
  exact transcript_hash_tr hR _ rfl _ ‹_›

/-- The messages of the server signature: EncryptedExtensions, Certificate and
CertificateVerify. -/
abbrev SigMsgs : Type := HandshakeData_T × HandshakeData_T × HandshakeData_T

/-- The handle form of the server state after CertificateVerify, from the server slot and the
three messages. -/
noncomputable def sigWr (h : SrvPH) (ee sc scv : HandshakeData_T) : FinPh :=
  .sCV ⟨h.cr, h.sr, h.ae, .EcdsaSecp256r1Sha256, .X25519, false, h.zr, (),
    txAdd (txAdd (txAdd h.tx ee) sc) scv⟩

/-- The output and the local state of the chain after the server signature of the server slot
`h`: the messages and the server state after CertificateVerify, and both slots emptied on an
error. -/
noncomputable def sigNextC (o : Except Int SigMsgs → Out) (l : ChH) (h : SrvPH) :
    Except Int SigOut → Out × ChH
  | .ok r => (o (.ok (r.1, r.2.1, r.2.2.1)), ((l.1.1, none), some (sigWr h r.1 r.2.1 r.2.2.1)))
  | .error c => (o (.error c), ((l.1.1, none), none))

/-- **The program of `get_server_signature_no_psk` on the local state of the chain**: `sigCore`
at the server slot, with the finished keys left open; the result goes to `sigNextC`. -/
noncomputable def sigProgC (ks : TlsKS W Tr Hs Sec) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C)
    (o : Except Int SigMsgs → Out) (_ : Unit) (l : ChH) :
    OracleAdv ((LQG ⊕ MacQ) ⊕ SigQ) ((LAG ⊕ MacA) ⊕ SigA) (Out × ChH) :=
  match l.1.2 with
  | none => .ret (o (.error INCORRECT_STATE), l)
  | some h => (sigCore ks e (some (h.toH Bytes_new Bytes_new))).bind fun r =>
      .ret (sigNextC o l h r)

/-- The output and the local state of the chain after `get_server_signature_no_psk`. -/
noncomputable def sigNextS (o : Except Int SigMsgs → Out) (l : ChSt) :
    Except Int SigOut → Out × ChSt
  | .ok r => (o (.ok (r.1, r.2.1, r.2.2.1)), ((l.1.1, none), some (.inl (.inl r.2.2.2))))
  | .error c => (o (.error c), ((l.1.1, none), none))

/-- **The operation of `get_server_signature_no_psk` on the local state of the chain** at the RNG
state of uniform coins: the server state after ServerHello goes to the server state after
CertificateVerify; the provider state is kept. -/
noncomputable def sigOpC [Inhabited Rng] [Fintype C] [Nonempty C]
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (o : Except Int SigMsgs → Out) (_ : Unit)
    (l : ChSt) (s : BSt × List Bytes_T) :
    PMF ((Out × ChSt) × (BSt × List Bytes_T)) :=
  match l.1.2 with
  | some p => (PMF.uniformFintype C).map fun c =>
      (sigNextS o l (get_server_signature_no_psk p.2 (e.sgRng c)).1, s)
  | none => PMF.pure ((o (.error INCORRECT_STATE), l), s)

/-- The read of the server state after CertificateVerify of `sigWr`. -/
theorem rdF_sigWr {s : BSt} {cfk sfk : Bytes_T} (hc : fkV (bGet s .CHT) = .ok cfk)
    (hs : fkV (bGet s .SHT) = .ok sfk) (h : SrvPH) (ee sc scv : HandshakeData_T) :
    rdF s (some (sigWr h ee sc scv)) = some (.inl (.inl (ServerPostCertificateVerify h.cr h.sr
      (sigCs (h.toH cfk sfk)) (hdl .AS) cfk sfk
      (.SHA256, txAdd (txAdd (txAdd h.tx ee) sc) scv)))) := by
  simp [rdF, sigWr, hc, hs, FinH.algs, sigCs, SrvPH.toH]

/-- `sigNextC` read off the provider is `sigNextS` at the finished keys of the provider. -/
theorem sigNext_rd (o : Except Int SigMsgs → Out) {s : BSt × List Bytes_T} {cfk sfk : Bytes_T}
    (hc : fkV (bGet s.1 .CHT) = .ok cfk) (hs : fkV (bGet s.1 .SHT) = .ok sfk) (l : ChH) (h : SrvPH)
    (ee sc : HandshakeData_T) (a : SigA) :
    sigNextS o (rdCh s l) (sigFin (h.toH cfk sfk) ee sc a) =
      ((sigNextC o l h (sigFin (h.toH Bytes_new Bytes_new) ee sc a)).1,
        rdCh s (sigNextC o l h (sigFin (h.toH Bytes_new Bytes_new) ee sc a)).2) := by
  rcases a with c | sig
  · simp [sigFin, sigNextS, sigNextC, rdCh, rdPS, rdF]
  · have hcs : sigCs (h.toH cfk sfk) = sigCs (h.toH Bytes_new Bytes_new) := rfl
    simp only [sigFin]
    rw [hcs]
    rcases certificate_verify (sigCs (h.toH Bytes_new Bytes_new)) sig with c | scv
    · simp [sigNextS, sigNextC, rdCh, rdPS, rdF]
    · simp only [sigNextS, sigNextC, rdCh, rdPS, rdF_sigWr hc hs, hcs]
      rfl

/-- The program of the server signature asks queries of the guard of the chain only. -/
theorem allQ_sigProgC {ks : TlsKS W Tr Hs Sec} {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}
    (dE : Bytes_T) (R : TLSnames → Prop) (o : Except Int SigMsgs → Out) (i : Unit) (l : ChH) :
    AllQ (CGuard ks e dE R) (sigProgC ks e o i l) := by
  unfold sigProgC
  split
  · trivial
  · exact AllQ.bind (allQ_sigCore ks e _ (fun _ h => h) _) fun _ => trivial

/-- The program of the server signature asks signing queries only. -/
theorem allQ_sigProgC_right {ks : TlsKS W Tr Hs Sec}
    {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}
    (o : Except Int SigMsgs → Out) (i : Unit) (l : ChH) :
    AllQ (fun q => q.isRight = true) (sigProgC ks e o i l) := by
  unfold sigProgC
  split
  · trivial
  · exact AllQ.bind (allQ_sigCore ks e _ (fun _ _ => rfl) _) fun _ => trivial

/-- At the invariant of the chain, the operation of the server signature is the run of its
program, with the local state read off the provider. -/
theorem sigC_sim [Inhabited Rng] [Fintype C] [Nonempty C] [Fintype S] [Nonempty S]
    {ks : TlsKS W Tr Hs Sec} {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C} (hR : HashTr ks e)
    (rngK : S → Rng) (n : ℕ) (o : Except Int SigMsgs → Out) (i : Unit) (l : ChH)
    (s : BSt × List Bytes_T) (hI : ChInv n s l) :
    sigOpC e o i (rdCh s l) s =
      (OracleAdv.run (bStepC rngK e) (sigProgC ks e o i l) s).map
        fun x => ((x.1.1, rdCh x.2 x.1.2), x.2) := by
  obtain ⟨⟨w, p⟩, q⟩ := l
  rcases p with _ | h
  · simp [sigOpC, sigProgC, rdCh, rdPS, PMF.pure_map]
  · obtain ⟨hidx, k, hk⟩ := hI.1.2.2 h rfl
    obtain ⟨hc, hs⟩ := hkMsV_fk hk
    obtain ⟨sk, hsk⟩ : ∃ sk, s.2[h.idx]? = some sk := ⟨_, List.getElem?_eq_getElem hidx⟩
    have hl : (rdCh s ((w, some h), q)).1.2 =
        some (DuplexCipherStateH_new k.2.1 0 k.1 0, srvSt (h.toH k.2.2.1 k.2.2.2) sk) := by
      simp [rdCh, rdPS, hk, hsk]
    unfold sigOpC
    rw [hl]
    have hh : sigHash (h.toH k.2.2.1 k.2.2.2) = sigHash (h.toH Bytes_new Bytes_new) := rfl
    simp only [get_server_signature_no_psk_eq, hh, sigProgC]
    rcases hs' : sigHash (h.toH Bytes_new Bytes_new) with r | ⟨ee, sc, th⟩
    · simp only [sigCore, hs', OracleAdv.bind_ret, OracleAdv.run_ret, PMF.pure_map]
      exact PMF.map_const _ _
    · obtain ⟨t, rfl⟩ := sigHash_tr hR h _ _ hs'
      have hg : SigGuard ks e (.sign (h.toH Bytes_new Bytes_new).idx (cvMsg (e.hs (ks.th t)))) :=
        ⟨t, prefix_server_signature _⟩
      have hsk' : s.2[(h.toH Bytes_new Bytes_new).idx]? = some sk := hsk
      simp only [sigCore, hs', hg, ↓reduceIte, sigNext_rd o hc hs, run_bind_ret_map,
        OracleAdv.run_query, OracleAdv.run_ret, bStepS, bSign, hsk', sigAns, PMF.bind_map,
        PMF.map_comp, Function.comp_def]
      rw [PMF.map_bind, ← PMF.bind_pure_comp]
      simp only [PMF.pure_map, Function.comp_def]

/-- The local state after the server signature keeps the invariant of the chain. -/
theorem chInv_sigNextC (o : Except Int SigMsgs → Out) {n : ℕ} {s : BSt × List Bytes_T}
    {w : WStH} {h : SrvPH} {q : Option FinPh} (hI : ChInv n s ((w, some h), q))
    (r : Except Int SigOut) : ChInv n s (sigNextC o ((w, some h), q) h r).2 := by
  obtain ⟨-, k, hk⟩ := hI.1.2.2 h rfl
  obtain ⟨hc, hs⟩ := hkMsV_fk hk
  rcases r with c | r
  · simp_all [ChInv, SPInv, FInv, sigNextC]
  · simp_all [ChInv, SPInv, FInv, sigNextC, rdF_sigWr hc hs]

/-- The runs of the program of the server signature keep the invariant of the chain. -/
theorem sigC_pres [Inhabited Rng] [Fintype C] [Nonempty C] [Fintype S] [Nonempty S]
    {ks : TlsKS W Tr Hs Sec} {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}
    (rngK : S → Rng) (n : ℕ) (o : Except Int SigMsgs → Out) (i : Unit) (l : ChH)
    (s : BSt × List Bytes_T) (hI : ChInv n s l)
    (x : (Out × ChH) × (BSt × List Bytes_T))
    (hx : x ∈ (OracleAdv.run (bStepC rngK e) (sigProgC ks e o i l) s).support) :
    ChInv n x.2 x.1.2 := by
  rw [run_bStepS_state _ e _ (allQ_sigProgC_right o i l) s x hx]
  obtain ⟨⟨w, p⟩, q⟩ := l
  rcases p with _ | h
  · simp only [sigProgC, OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hx
    simp_all
  · simp only [sigProgC, run_bind_ret_map, PMF.mem_support_map_iff] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact chInv_sigNextC o hI _

/-- **`get_server_signature_no_psk` under the contract of the chain.** At the provider
`bStepC`, the guard `CGuard`, the invariant `ChInv` and the read `rdCh`, the extracted function at
the server slot after ServerHello is the run of its program, which asks one signing query at the
index of the signing key; the server state after CertificateVerify goes to the slot of the
Finished functions. -/
noncomputable def sigThreadedC [Inhabited Rng] [Fintype C] [Nonempty C] [Fintype S] [Nonempty S]
    {ks : TlsKS W Tr Hs Sec} {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C} (hR : HashTr ks e)
    (dE : Bytes_T) (R : TLSnames → Prop) (rngK : S → Rng) (n : ℕ)
    (o : Except Int SigMsgs → Out) :
    ThreadedViaI (bStepC rngK e) (CGuard ks e dE R) (ChInv n) rdCh (sigOpC e o) where
  prog := sigProgC ks e o
  guard := allQ_sigProgC dE R o
  sim := sigC_sim hR rngK n o
  pres := sigC_pres rngK n o

/-! ## The verification of the server signature -/

/-- **`put_server_signature` and the keys of its state.** The result at the master-secret handle
`ms` and the finished keys `cfk`, `sfk` is the result at any other such fields, with these fields
replaced and the transcript extended by the three messages. -/
theorem pss_eq (ee sc scv : HandshakeData_T) (cr sr : Bytes_T)
    (a : HashAlgorithm × AeadAlgorithm × SignatureScheme × KemScheme × Bool × Bool)
    (info : SInfo) (ms ms' : TLSnames × HashAlgorithm × Int) (cfk sfk cfk' sfk' : Bytes_T)
    (tx : HashAlgorithm × HandshakeData_T) :
    put_server_signature ee sc scv (ClientPostServerHello cr sr a info ms cfk sfk tx) =
      (put_server_signature ee sc scv (ClientPostServerHello cr sr a info ms' cfk' sfk' tx)).map
        fun r => ClientPostCertificateVerify cr sr a r.2.2.2.1 ms cfk sfk
          (Transcript_add (Transcript_add (Transcript_add tx ee) sc) scv) := by
  simp only [put_server_signature, ClientPostServerHello, «ClientPostServerHello.0»,
    «ClientPostServerHello.1», «ClientPostServerHello.2», «ClientPostServerHello.3»,
    «ClientPostServerHello.4», «ClientPostServerHello.5», «ClientPostServerHello.6»,
    «ClientPostServerHello.7»]
  by_cases hp : Hax.beq (Algorithms_psk_mode a) 0 = true
  · simp only [hp, ↓reduceIte]
    repeat' split
    all_goals simp_all [Except.map, ClientPostCertificateVerify]
  · simp only [hp]
    rfl

/-- The handle form of the client state after CertificateVerify, from the client state after
ServerHello, the three messages and the server information of the result. -/
noncomputable def pssWr : ClientPostServerHello_T → SigMsgs → SInfo → FinPh
  | (cr, sr, (_, ae, sa, kem, pm, zr), _, _, _, _, (_, tx)), (ee, sc, scv), info =>
    .cCV ⟨cr, sr, ae, sa, kem, pm, zr, info, txAdd (txAdd (txAdd tx ee) sc) scv⟩

/-- The output and the local state of the chain after `put_server_signature` at the client state
`cps`: success and the client state after CertificateVerify, and the client slot emptied. -/
noncomputable def pssNextC (o : Except Int Unit → Out) (l : ChH) (cps : ClientPostServerHello_T)
    (m : SigMsgs) : Except Int ClientPostCertificateVerify_T → Out × ChH
  | .ok r => (o (.ok ()), (((l.1.1.1, none), l.1.2), some (pssWr cps m r.2.2.2.1)))
  | .error c => (o (.error c), (((l.1.1.1, none), l.1.2), none))

/-- **The program of `put_server_signature` on the local state of the chain**, as a function: the
client slot after ServerHello is assembled at the default keys, and the result goes to
`pssNextC`. -/
noncomputable def pssH (o : Except Int Unit → Out) (m : SigMsgs) (l : ChH) : Out × ChH :=
  match l.1.1.2 with
  | some p =>
    match (p.2 default).2 with
    | .inr cps => pssNextC o l cps m (put_server_signature m.1 m.2.1 m.2.2 cps)
    | .inl _ => (o (.error INCORRECT_STATE), l)
  | none => (o (.error INCORRECT_STATE), l)

/-- The output and the local state of the chain after `put_server_signature`. -/
noncomputable def pssNextS (o : Except Int Unit → Out) (l : ChSt) :
    Except Int ClientPostCertificateVerify_T → Out × ChSt
  | .ok r => (o (.ok ()), (((l.1.1.1, none), l.1.2), some (.inr (.inl r))))
  | .error c => (o (.error c), (((l.1.1.1, none), l.1.2), none))

/-- **The operation of `put_server_signature` on the local state of the chain** at the messages
`m`: the client state after ServerHello goes to the client state after CertificateVerify; the
provider state is kept. -/
noncomputable def pssOp {T : Type} (o : Except Int Unit → Out) (m : SigMsgs) (l : ChSt) (s : T) :
    PMF ((Out × ChSt) × T) :=
  PMF.pure (match l.1.1.2 with
    | some (_, .inr cps) => (pssNextS o l (put_server_signature m.1 m.2.1 m.2.2 cps), s)
    | _ => ((o (.error INCORRECT_STATE), l), s))

/-- At the invariant of the chain, the operation of `put_server_signature` is the program read
off the provider. -/
theorem pss_sim (n : ℕ) (o : Except Int Unit → Out) (m : SigMsgs) (l : ChH)
    (s : BSt × List Bytes_T) (hI : ChInv n s l) :
    pssOp o m (rdCh s l) s = PMF.pure (((pssH o m l).1, rdCh s (pssH o m l).2), s) := by
  obtain ⟨⟨⟨c, p⟩, sp⟩, q⟩ := l
  rcases p with _ | ph
  · simp [pssOp, pssH, rdCh, rdW, rdP]
  · obtain ⟨⟨k, hk⟩, cr, sr, a, info, tx, ha, hf⟩ := hI.1.1.2 ph rfl
    obtain ⟨hc, hs⟩ := hkMsV_fk hk
    obtain ⟨ee, sc, scv⟩ := m
    have hl : (rdCh s (((c, some ph), sp), q)).1.1.2 = some (ph.2 k) := by
      simp only [rdCh, rdW, rdP, hk]
      rfl
    have hd : ph.2 k = ((ph.2 k).1, .inr (ClientPostServerHello cr sr a info (hdl .AS) k.2.2.1
        k.2.2.2 (.SHA256, tx))) := Prod.ext rfl (hf k)
    unfold pssOp pssH
    rw [hl, hd]
    simp only [hf default]
    rw [pss_eq ee sc scv cr sr a info (hdl .AS) (hdl .AS) k.2.2.1 k.2.2.2
      (default : HkMs).2.2.1 (default : HkMs).2.2.2]
    rcases hr : put_server_signature ee sc scv (ClientPostServerHello cr sr a info (hdl .AS)
      (default : HkMs).2.2.1 (default : HkMs).2.2.2 (.SHA256, tx)) with e | r
    · simp [Except.map, pssNextS, pssNextC, rdCh, rdW, rdP, rdF]
    · obtain ⟨a1, a2⟩ := a
      simp only at ha
      subst ha
      simp [Except.map, pssNextS, pssNextC, pssWr, rdCh, rdW, rdP, rdF, FinH.algs, hc, hs,
        txAdd, Transcript_add, Hax.struct_update_snd, ClientPostServerHello]

/-- The program of `put_server_signature` keeps the invariant of the chain. -/
theorem pss_pres (n : ℕ) (o : Except Int Unit → Out) (m : SigMsgs) (l : ChH)
    (s : BSt × List Bytes_T) (hI : ChInv n s l) : ChInv n s (pssH o m l).2 := by
  obtain ⟨⟨⟨c, p⟩, sp⟩, q⟩ := l
  rcases p with _ | ph
  · simpa [pssH] using hI
  · obtain ⟨⟨k, hk⟩, cr, sr, a, info, tx, ha, hf⟩ := hI.1.1.2 ph rfl
    obtain ⟨hc, hs⟩ := hkMsV_fk hk
    obtain ⟨ee, sc, scv⟩ := m
    unfold pssH
    simp only [hf default]
    rcases hr : put_server_signature ee sc scv (ClientPostServerHello cr sr a info (hdl .AS)
      (default : HkMs).2.2.1 (default : HkMs).2.2.2 (.SHA256, tx)) with e | r
    · simp_all [ChInv, WInvP, WInv, CPInv, FInv, pssNextC]
    · simp_all [ChInv, WInvP, WInv, CPInv, FInv, pssNextC, pssWr, rdF, ClientPostServerHello]

/-- **`put_server_signature` under the contract of the chain.** At the provider `bStepC`, the
guard `CGuard`, the invariant `ChInv` and the read `rdCh`, the extracted function at the client
slot after ServerHello is a program without queries; the client state after CertificateVerify
goes to the slot of the Finished functions. -/
noncomputable def pssThreaded [Inhabited Rng] [Fintype C] [Nonempty C] [Fintype S] [Nonempty S]
    {ks : TlsKS W Tr Hs Sec} {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}
    (dE : Bytes_T) (R : TLSnames → Prop) (rngK : S → Rng) (n : ℕ) (o : Except Int Unit → Out) :
    ThreadedViaI (bStepC rngK e) (CGuard ks e dE R) (ChInv n) rdCh (pssOp o) where
  prog m l := .ret (pssH o m l)
  guard _ _ := trivial
  sim m l s hI := by
    rw [pss_sim n o m l s hI, OracleAdv.run_ret, PMF.pure_map]
  pres m l s hI x hx := by
    simp only [OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    exact pss_pres n o m l s hI

end CatCrypt.Crypto.TLS.Bertie.HandleChainSig
