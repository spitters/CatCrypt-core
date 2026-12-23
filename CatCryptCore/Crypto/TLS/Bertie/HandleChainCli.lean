/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.HandleChainSrv

/-!
# The client side of the hello under the contract of the chain

The whole `put_server_hello` and the client operations of Bertie at SHA-256, X25519 and
ECDSA-P256 without PSK, under the contract at the provider of the chain (`bStepC`). The sum of
their contracts with the state after ServerHello as local state holds at the invariant `WInvP`:
a client state after ServerHello written by `put_server_hello` reads to handshake keys and has
the form `CPForm`. The contract is lifted to the MAC queries and the signing queries of the chain,
and the server slot after ServerHello and the slot of the Finished functions are reset to `none`.

## Main definitions

* `cliThreadedP` — the sum of the contracts of `put_server_hello` and the client operations at
  the invariant `WInvP`
* `cliOpCh`, `cliThreadedICh` — the client operations on the local state of the chain, and their
  contract at the provider of the chain

## Main results

* `cliProgRd_post` — the runs of the program of `put_server_hello` keep `CPInv`
* `clientProgRd_post` — the runs of the programs of the client operations keep `CPInv`
* `run_liftInl_bStepC_snd` — the lifted programs keep the table of signing keys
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

/-- The runs of the program of `put_server_hello` keep the invariant `CPInv` of the client slot
after ServerHello: a written client state reads to handshake keys and has the form `CPForm`. -/
theorem cliProgRd_post [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e) (hX : ExpandTotal)
    (dE : Bytes_T) (rngK : S → Rng) (o : Except Int Unit → Out) (sh : HandshakeData_T)
    (l : WStH) (s : BSt) (hI : WInvP s l) :
    ∀ x ∈ (OracleAdv.run (bStepL rngK) (cliProgRd dE o sh l) s).support, CPInv x.2 x.1.2.2 := by
  intro x hx
  obtain ⟨c, p⟩ := l
  cases c with
  | none =>
    simp only [cliProgRd, OracleAdv.run_ret, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    exact hI.2
  | some c =>
    have hsha : c.2.2.1.1 = .SHA256 := (hI.1 c rfl).2.1
    simp only [cliProgRd] at hx
    split at hx
    · next sr ct hp =>
      simp only [OracleAdv.run_query, bStepOn, PMF.bind_map, Function.comp_def,
        PMF.mem_support_bind_iff] at hx
      obtain ⟨y, -, hx⟩ := hx
      unfold cliKRd at hx
      repeat' split at hx
      all_goals simp only [OracleAdv.run_ret, run_liftK, PMF.support_pure,
        Set.mem_singleton_iff] at hx
      all_goals subst hx
      case h_1 =>
        split
        · next v hv =>
          intro h hh
          cases hh
          obtain ⟨k, hk⟩ := hkMsV_of_hkProg hH hX dE _ _ v hv c.2.2.1.2.1 _
          refine ⟨⟨k, hk⟩, c.2.1, sr, c.2.2.1, c.2.2.2.1,
            (Transcript_add (.SHA256, c.2.2.2.2.2.2) sh).2, hsha, fun k => ?_⟩
          rw [hkProg_ok dE _ _ v hv]
          rfl
        · simp [CPInv]
      all_goals simp [CPInv]
    · simp_all [CPInv]

/-- The runs of the programs of the client operations keep the invariant `CPInv` of the client
slot after ServerHello: they keep the slot and the values at `CHT` and `SHT`. -/
theorem clientProgRd_post [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e) (rngK : S → Rng)
    (o : ClOut → Out) (i : ClIn W) (l : WStH) (s : BSt) (hI : WInvP s l) :
    ∀ x ∈ (OracleAdv.run (bStepL rngK) (clientProgRd e o i l) s).support,
      CPInv x.2 x.1.2.2 := by
  intro x hx
  rw [clientProgRd, run_bind_ret_map, PMF.mem_support_map_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨h1, h2⟩ := client_get hH rngK i l.1 s y hy
  simp only [CPInv, h1, h2]
  exact hI.2

/-- **`put_server_hello` and the client operations under one contract at `WInvP`**: the sum of
`cliThreadedRd` and `clientThreadedRd`, with the state after ServerHello as local state read by
`rdW`, at the invariant `WInvP` and every read set `R`. -/
noncomputable def cliThreadedP [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e)
    (dE : Bytes_T) (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (hHR : HashRange e)
    (hT : HashTotal) (hX : ExpandTotal) (R : TLSnames → Prop) (rngF : Array Int → S → Rng)
    (rngK : S → Rng)
    (hfill : ∀ (v : Vector UInt8 32) x, fill_bytes (rngF (vecToArrayInt v) x)
      (Hax.repeat_ (0 : Int) (32 : Int)) = (rngK x, vecToArrayInt v))
    (o₁ : Except Int Unit → Out) (o₂ : ClOut → Out) :
    ThreadedViaI (bStepL rngK) (LPGuard e dE R) WInvP rdW
      (Sum.elim (fun (sh : {sh : HandshakeData_T // ShareEnc e sh}) => cliOpRd o₁ sh.1)
        (clientOpRd rngF rngK e o₂)) :=
  ((cliThreadedRd hH dE hdE hHR hT hX R rngK o₁).sum
    (clientThreadedRd hH dE R rngF rngK hfill o₂)).strengthen (fun _ _ h => h.1)
    fun i l s hI x hx => by
      cases i with
      | inl sh =>
        exact ⟨(cliThreadedRd hH dE hdE hHR hT hX R rngK o₁).pres sh l s hI.1 x hx,
          cliProgRd_post hH hX dE rngK o₁ sh.1 l s hI x hx⟩
      | inr i =>
        exact ⟨(clientThreadedRd hH dE R rngF rngK hfill o₂).pres i l s hI.1 x hx,
          clientProgRd_post hH rngK o₂ i l s hI x hx⟩

omit [Field Sc] in
/-- The runs of a program lifted along the left summand, at the provider of the chain, keep the
table of signing keys. -/
theorem run_liftInl_bStepC_snd {β : Type} [Fintype S] [Nonempty S] (rngK : S → Rng)
    (d : LAG ⊕ MacA) (p : OracleAdv (LQG ⊕ MacQ) (LAG ⊕ MacA) β) (s : BSt) (t : List Bytes_T) :
    ∀ x ∈ (OracleAdv.run (bStepC rngK e) (liftInl (Q' := SigQ) (A' := SigA) d p) (s, t)).support,
      x.2.2 = t := by
  intro x hx
  rw [run_liftInl (bStepLM rngK) (bStepC rngK e) (fun _ _ _ => rfl),
    PMF.mem_support_map_iff] at hx
  obtain ⟨y, -, rfl⟩ := hx
  rfl

/-- **The client operations on the local state of the chain**: `put_server_hello` at a
ServerHello of `ShareEnc` and the client operations, on the hello slots, with the table of
signing keys kept and the server slot after ServerHello and the slot of the Finished functions
reset to `none`. -/
noncomputable def cliOpCh [Fintype S] [Nonempty S] (rngF : Array Int → S → Rng) (rngK : S → Rng)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (o₁ : Except Int Unit → Out)
    (o₂ : ClOut → Out) (i : {sh : HandshakeData_T // ShareEnc e sh} ⊕ ClIn W) (l : ChSt)
    (s : BSt × List Bytes_T) : PMF ((Out × ChSt) × (BSt × List Bytes_T)) :=
  ((((Sum.elim (fun (sh : {sh : HandshakeData_T // ShareEnc e sh}) => cliOpRd o₁ sh.1)
      (clientOpRd rngF rngK e o₂) i l.1.1 s.1).map fun x => (x.1, (x.2, s.2))).map
      fun x => ((x.1.1, (x.1.2, none)), x.2)).map fun x => ((x.1.1, (x.1.2, none)), x.2))

/-- **`put_server_hello` and the client operations on the local state of the chain**:
`cliThreadedP` lifted to the MAC queries and the signing queries of the chain, with the server
slot after ServerHello and the slot of the Finished functions reset to `none`. -/
noncomputable def cliThreadedICh [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e)
    (dE : Bytes_T) (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (hHR : HashRange e)
    (hT : HashTotal) (hX : ExpandTotal) (R : TLSnames → Prop) (rngF : Array Int → S → Rng)
    (rngK : S → Rng)
    (hfill : ∀ (v : Vector UInt8 32) x, fill_bytes (rngF (vecToArrayInt v) x)
      (Hax.repeat_ (0 : Int) (32 : Int)) = (rngK x, vecToArrayInt v))
    (o₁ : Except Int Unit → Out) (o₂ : ClOut → Out) (n : ℕ) :
    ThreadedViaI (bStepC rngK e) (CGuard ks e dE R) (ChInv n) rdCh
      (cliOpCh rngF rngK e o₁ o₂) :=
  (((threadedM (cliThreadedP hH dE hdE hHR hT hX R rngF rngK hfill o₁ o₂) bGet e
      (.inr none)).liftFst (bStepC rngK e) (fun _ _ _ => rfl) (CGuard ks e dE R) (fun _ h => h)
      (.inr (.ok none))).focusFst (SPInv n) rdPS (fun _ => none) (fun _ => none)
      fun _ _ _ s _ hm x hx =>
        ⟨⟨(run_liftInl_bStepC_snd rngK _ _ s.1 s.2 x hx) ▸ hm.1, fun _ h => nomatch h⟩,
          rfl⟩).focusFst
    (fun s m => FInv s.1 m) (fun s m => rdF s.1 m) (fun _ => none) (fun _ => none)
    (fun _ _ _ _ _ _ _ _ => ⟨fun _ h => (nomatch h), rfl⟩)

end CatCrypt.Crypto.TLS.Bertie.HandleChain
