/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.HandleChain

/-!
# The whole `get_server_hello` under the contract of the chain

The server hello of Bertie at SHA-256, X25519 and ECDSA-P256 without PSK, with the signing key
named by its index in the key table, under the contract at the provider of the chain (`bStepC`).
The program is the encapsulation query and the program of `derive_hk_handles`; it writes the
server handle form `SrvPH` of the ServerHello, which `rdPS` reads to the cipher states and the
server state after ServerHello. The hello slot after ServerHello is reset to `none`.

## Main definitions

* `srvKI`, `srvProgI` — the program of `get_server_hello` writing the server handle form
* `srvOpI` — the whole `get_server_hello` with the signing key from the key table
* `srvThreadedI`, `srvThreadedICh` — the contract at the provider of the chain, and its form on
  the local state of the chain with the slot of the Finished functions reset

## Main results

* `hkMsV_of_hkProg` — a successful `derive_hk_handles` program leaves handshake keys at `CHT`
  and `SHT`
* `srvI_step` — the program after its encapsulation step, read by `rdW` and `rdPS`, is the
  whole `get_server_hello` at the coins of the step
* `srvKI_support`, `allQ_srvKI` — the runs keep the tables and the client slot, and the program
  asks queries of the guard
-/

@[expose] public section

set_option autoImplicit false
set_option linter.concreteInstances false

open CatCrypt.Hax.ReprBridge (vecToArrayInt)
open Bertie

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

variable [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] {G : DHGroup Sc W} {f : S → Sc}
  {Sg : PSigScheme Tr VK SK Sig} {ks : TlsKS W Tr Hs Sec}
  {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}

variable {Out : Type}

/-- **The handshake keys after the program of `derive_hk_handles`.** At a HKDF-Expand-Label that
answers every key, a successful run of the program leaves handshake keys at the values of `CHT`
and `SHT`, at every key table. -/
theorem hkMsV_of_hkProg (hH : BertieHom G f Sg ks e) (hX : ExpandTotal) (dE t : Bytes_T)
    (m : TLSkeyscheduler_T) (v : Handle_T × Handle_T × Handle_T)
    (h : ((hkProg dE t).run lStep m).1 = .ok v) (ae : AeadAlgorithm) (tbl : List Bytes_T) :
    ∃ k, hkMsV ae (bGet (((hkProg dE t).run lStep m).2, tbl) .CHT)
      (bGet (((hkProg dE t).run lStep m).2, tbl) .SHT) = .ok k := by
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hkProg_get hH dE t m v h
  simp only [bGet] at hc hd ⊢
  rw [hc, hd]
  exact hX ae c d

/-- The program of `get_server_hello` with the server handle form as local state, after the
answer to its encapsulation query: the hello slot after ServerHello is reset, and the server
slot holds `i.ph sh` after a successful `derive_hk_handles`, nothing after an error. -/
noncomputable def srvKI (dE : Bytes_T) (o : Except Int HandshakeData_T → Out) (i : SrvInI W)
    (c : Option CSt₂) (a : LAG) : OracleAdv LQG LAG (Out × (WStH × Option SrvPH)) :=
  match kemAns a with
  | .enc (.ok (_, ct)) =>
    match server_hello i.cs (bytes (vecToArrayInt i.srand)) i.sid ct with
    | .ok sh =>
      match Transcript_transcript_hash (Transcript_add (.SHA256, i.tx) sh) with
      | .ok th => liftK (.error INCORRECT_STATE) (fun r => match r with
          | .ok _ => (o (.ok sh), ((c, none), some (i.ph sh)))
          | .error x => (o (.error x), ((c, none), none))) (hkProg dE th)
      | .error r => .ret (o (.error r), ((c, none), none))
    | .error r => .ret (o (.error r), ((c, none), none))
  | .enc (.error r) => .ret (o (.error r), ((c, none), none))
  | _ => .ret (o (.error INCORRECT_STATE), ((c, none), none))

/-- **The program of `get_server_hello` with the server handle form as local state**: the
encapsulation query, then `srvKI`. -/
noncomputable def srvProgI (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (dE : Bytes_T)
    (o : Except Int HandshakeData_T → Out) (i : SrvInI W) (l : WStH × Option SrvPH) :
    OracleAdv LQG LAG (Out × (WStH × Option SrvPH)) :=
  .query (.inl (.inr (.encap (e.w i.X)))) (srvKI dE o i l.1.1)

/-- **The whole `get_server_hello` with the signing key from the key table.** At the RNG state
`rngF srand y` of uniform coins `y` and the signing key at the index of the input, the
ServerHello or the error goes to the output through `o`; the hello slot after ServerHello is
reset, and the server slot holds the cipher states and the server state after ServerHello. -/
noncomputable def srvOpI [Fintype S] [Nonempty S] {n : ℕ} (rngF : Array Int → S → Rng)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (o : Except Int HandshakeData_T → Out)
    (i : {i : SrvInI W // i.idx < n}) (l : WSt × Option SrvPost) (s : BSt × List Bytes_T) :
    PMF ((Out × (WSt × Option SrvPost)) × (BSt × List Bytes_T)) :=
  match s.2[i.1.idx]? with
  | some sk => (PMF.uniformFintype S).map fun y =>
      ((o ((get_server_hello ((i.1.toIn sk).state e) (rngF (vecToArrayInt i.1.srand) y) s.1.1).1.map (·.1)),
        ((l.1.1, none),
          (get_server_hello ((i.1.toIn sk).state e) (rngF (vecToArrayInt i.1.srand) y) s.1.1).1.toOption.map
            (·.2))),
        (((get_server_hello ((i.1.toIn sk).state e) (rngF (vecToArrayInt i.1.srand) y) s.1.1).2.2, s.1.2), s.2))
  | none => PMF.pure ((o (.error INCORRECT_STATE), ((l.1.1, none), none)), s)

/-- The program of `get_server_hello` after its encapsulation step at the coins `y`, read by
`rdW` and `rdPS` at the key table, is the whole `get_server_hello` at `y` and the signing key at
the index of the input. -/
theorem srvI_step [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (hX : ExpandTotal) (rngF : Array Int → S → Rng)
    (rngK : S → Rng)
    (hfill : ∀ (v : Vector UInt8 32) x, fill_bytes (rngF (vecToArrayInt v) x)
      (Hax.repeat_ (0 : Int) (32 : Int)) = (rngK x, vecToArrayInt v))
    (o : Except Int HandshakeData_T → Out) (i : SrvInI W) (c : Option CSt₂)
    (s : BSt × List Bytes_T) (sk : Bytes_T) (hsk : s.2[i.idx]? = some sk) (y : S) :
    (OracleAdv.run (bStepL rngK)
        (srvKI dE o i c (.inl (.inr (bKemStep rngK s.1 y (.encap (e.w i.X))).1)))
        (bKemStep rngK s.1 y (.encap (e.w i.X))).2).map
        (fun x => ((x.1.1, (rdW x.2 x.1.2.1, rdPS (x.2, s.2) x.1.2.2)), (x.2, s.2))) =
      PMF.pure ((o ((get_server_hello ((i.toIn sk).state e) (rngF (vecToArrayInt i.srand) y) s.1.1).1.map (·.1)),
        ((rdC s.1 c, none),
          (get_server_hello ((i.toIn sk).state e) (rngF (vecToArrayInt i.srand) y) s.1.1).1.toOption.map (·.2))),
        (((get_server_hello ((i.toIn sk).state e) (rngF (vecToArrayInt i.srand) y) s.1.1).2.2, s.1.2), s.2)) := by
  rcases hk : (kem_encap .X25519 (e.w i.X) (rngK y)).1 with r | ⟨ss, ct⟩
  · simp [srvKI, kemAns, bKemStep, hk, get_server_hello, hfill, SrvIn.state, SrvIn.cs,
      SrvInI.toIn, «.kem», «ServerPostClientHello.ciphersuite», «.gx», rdW, rdP, rdC, rdPS,
      PMF.pure_map, Except.map, Except.toOption]
  · rcases hs : server_hello (.SHA256, i.ae, .EcdsaSecp256r1Sha256, .X25519, false, i.zr)
      (bytes (vecToArrayInt i.srand)) i.sid ct with r | sh
    · simp [srvKI, kemAns, bKemStep, hk, hs, get_server_hello, hfill, SrvIn.state, SrvIn.cs,
        SrvInI.toIn, SrvInI.cs, «.kem», «ServerPostClientHello.ciphersuite», «.gx»,
        «.session_id», «.hash», Handle, rdW, rdP, rdC, rdPS, PMF.pure_map, Except.map,
        Except.toOption]
    · rcases ht : Transcript_transcript_hash (Transcript_add (.SHA256, i.tx) sh) with r | th
      · simp [srvKI, kemAns, bKemStep, hk, hs, ht, get_server_hello, hfill, SrvIn.state,
          SrvIn.cs, SrvInI.toIn, SrvInI.cs, «.kem», «ServerPostClientHello.ciphersuite», «.gx»,
          «.session_id», «.hash», «ServerPostClientHello.transcript», Handle, rdW, rdP, rdC,
          rdPS, PMF.pure_map, Except.map, Except.toOption]
      · rcases hd : derive_hk_handles .SHA256 (hdl .KEM) none th
          (set_by_handle s.1.1 (hdl .KEM) ss) with ⟨r | v, m'⟩
        · simp [srvKI, kemAns, bKemStep, hk, hs, ht, hd, get_server_hello, hfill, SrvIn.state,
            SrvIn.cs, SrvInI.toIn, SrvInI.cs, «.kem», «ServerPostClientHello.ciphersuite», «.gx»,
            «.session_id», «.hash», «ServerPostClientHello.transcript», «ServerInfo.psk_opt»,
            «ServerPostClientHello.server», Hax.clone, Handle, run_liftK, ← hk_run dE hdE,
            rdW, rdP, rdC, rdPS, PMF.pure_map, Except.map, Except.toOption]
        · obtain ⟨k, hm, hr, rfl⟩ := hkRd_ok hH dE hdE hX i.ae th _ v m' s.1.2 hd
          have htx : ((.SHA256, (Transcript_add (.SHA256, i.tx) sh).2) :
              HashAlgorithm × HandshakeData_T) = Transcript_add (.SHA256, i.tx) sh := rfl
          simp [srvKI, kemAns, bKemStep, hk, hs, ht, hd, hm, hr, hsk, htx, get_server_hello, hfill,
            SrvIn.state, SrvIn.cs, SrvInI.toIn, SrvInI.cs, «.kem»,
            «ServerPostClientHello.ciphersuite», «.gx», «.session_id», «.hash», «.aead»,
            «ServerPostClientHello.transcript», «ServerInfo.psk_opt»,
            «ServerPostClientHello.server», Hax.clone, «.client_randomness», Handle, run_liftK,
            ← hk_run dE hdE, rdW, rdP, rdC, rdPS, SrvInI.ph, SrvPH.toH, srvSt, sigCs, txAdd,
            PMF.pure_map, Except.map, Except.toOption]

/-- The runs of the program of `get_server_hello` after its encapsulation query keep the table
of secret keys and the client state, reset the hello slot after ServerHello, and write a server
handle form at the index and the AEAD algorithm of the input with handshake keys at `CHT` and
`SHT`. -/
theorem srvKI_support [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e) (hX : ExpandTotal)
    (dE : Bytes_T) (rngK : S → Rng) (o : Except Int HandshakeData_T → Out) (i : SrvInI W)
    (c : Option CSt₂) (a : LAG) (s : BSt) :
    ∀ x ∈ (OracleAdv.run (bStepL rngK) (srvKI dE o i c a) s).support,
      x.2.2 = s.2 ∧ x.1.2.1 = (c, none) ∧ ∀ h, x.1.2.2 = some h →
        h.idx = i.idx ∧ h.ae = i.ae ∧ ∃ k, hkMsV h.ae (bGet x.2 .CHT) (bGet x.2 .SHT) = .ok k := by
  intro x hx
  unfold srvKI at hx
  repeat' split at hx
  all_goals simp only [OracleAdv.run_ret, run_liftK, PMF.support_pure,
    Set.mem_singleton_iff] at hx
  all_goals subst hx
  case h_1 =>
    split
    · next v hv =>
      refine ⟨rfl, rfl, fun h hh => ?_⟩
      cases hh
      obtain ⟨k, hk⟩ := hkMsV_of_hkProg hH hX dE _ _ v hv i.ae s.2
      exact ⟨rfl, rfl, k, hk⟩
    · simp
  all_goals simp

omit [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- The program of `get_server_hello` after its encapsulation query asks queries of the guard at
every read set. -/
theorem allQ_srvKI (hHR : HashRange e) (dE : Bytes_T) (R : TLSnames → Prop)
    (o : Except Int HandshakeData_T → Out) (i : SrvInI W) (c : Option CSt₂) (a : LAG) :
    AllQ (LPGuard e dE R) (srvKI dE o i c a) := by
  unfold srvKI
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

/-- **The whole `get_server_hello` under the contract of the chain** with the hello slots and
the server slot as local state, at inputs whose key index is below `n`. -/
noncomputable def srvThreadedI [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e)
    (dE : Bytes_T) (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (hHR : HashRange e)
    (hX : ExpandTotal) (R : TLSnames → Prop) (rngF : Array Int → S → Rng) (rngK : S → Rng)
    (hfill : ∀ (v : Vector UInt8 32) x, fill_bytes (rngF (vecToArrayInt v) x)
      (Hax.repeat_ (0 : Int) (32 : Int)) = (rngK x, vecToArrayInt v))
    (o : Except Int HandshakeData_T → Out) (n : ℕ) :
    ThreadedViaI (bStepC rngK e) (CGuard ks e dE R)
      (fun s (l : WStH × Option SrvPH) => WInvP s.1 l.1 ∧ SPInv n s l.2)
      (fun s l => (rdW s.1 l.1, rdPS s l.2)) (srvOpI (n := n) rngF e o) where
  prog i l := liftInl (.inr (.ok none)) (liftL (.inr none) (srvProgI e dE o i.1 l))
  guard i l := allQ_liftInl (fun _ h => h) _ _
    (allQ_liftL e _ _ ⟨⟨i.1.X, rfl⟩, fun a => allQ_srvKI hHR dE R o i.1 l.1.1 a⟩)
  sim i l s hI := by
    obtain ⟨s, t⟩ := s
    obtain ⟨sk, hsk⟩ : ∃ sk, t[i.1.idx]? = some sk :=
      ⟨_, List.getElem?_eq_getElem (lt_of_lt_of_le i.2 hI.2.1)⟩
    rw [run_liftInl (bStepLM rngK) (bStepC rngK e) (fun _ _ _ => rfl), run_liftL, PMF.map_comp]
    simp only [srvProgI, OracleAdv.run_query, bStepOn, PMF.bind_map, PMF.map_bind,
      Function.comp_def, srvI_step hH dE hdE hX rngF rngK hfill o i.1 l.1.1 (s, t) sk hsk]
    simp only [srvOpI, hsk, rdW]
    rw [← PMF.bind_pure_comp]
    rfl
  pres i l s hI x hx := by
    obtain ⟨s, t⟩ := s
    rw [run_liftInl (bStepLM rngK) (bStepC rngK e) (fun _ _ _ => rfl), run_liftL,
      PMF.mem_support_map_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simp only [srvProgI, OracleAdv.run_query, bStepOn, PMF.bind_map, Function.comp_def,
      PMF.mem_support_bind_iff] at hy
    obtain ⟨z, -, hy⟩ := hy
    obtain ⟨h1, h2, h3⟩ := srvKI_support hH hX dE rngK o i.1 l.1.1 _ _ y hy
    have h4 : (bKemStep rngK s z (.encap (e.w i.1.X))).2.2 = s.2 := by
      simp only [bKemStep]
      split <;> rfl
    have hi := i.2
    simp only [WInvP, WInv, CInv, CPInv, SPInv, h2] at hI ⊢
    grind

/-- **The whole `get_server_hello` on the local state of the chain**: `srvThreadedI` with the
slot of the Finished functions reset to `none`. -/
noncomputable def srvThreadedICh [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e)
    (dE : Bytes_T) (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (hHR : HashRange e)
    (hX : ExpandTotal) (R : TLSnames → Prop) (rngF : Array Int → S → Rng) (rngK : S → Rng)
    (hfill : ∀ (v : Vector UInt8 32) x, fill_bytes (rngF (vecToArrayInt v) x)
      (Hax.repeat_ (0 : Int) (32 : Int)) = (rngK x, vecToArrayInt v))
    (o : Except Int HandshakeData_T → Out) (n : ℕ) :
    ThreadedViaI (bStepC rngK e) (CGuard ks e dE R) (ChInv n) rdCh
      (fun i (l : (WSt × Option SrvPost) × Option FinSt) s =>
        (srvOpI (n := n) rngF e o i l.1 s).map fun x => ((x.1.1, (x.1.2, none)), x.2)) :=
  (srvThreadedI hH dE hdE hHR hX R rngF rngK hfill o n).focusFst
    (fun s m => FInv s.1 m) (fun s m => rdF s.1 m) (fun _ => none) (fun _ => none)
    (fun _ _ _ _ _ _ _ _ => ⟨fun _ h => (nomatch h), rfl⟩)

end CatCrypt.Crypto.TLS.Bertie.HandleChain
