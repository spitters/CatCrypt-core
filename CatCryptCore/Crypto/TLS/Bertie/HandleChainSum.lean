/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.HandleChainCli
public import CatCryptCore.Crypto.TLS.Bertie.HandleChainSig
public import CatCryptCore.Crypto.TLS.Bertie.HandleChainKeep

/-!
# The whole handshake chain of Bertie under one contract

The five contracts of the chain at the provider `bStepC`, the guard `CGuard`, the invariant
`ChInv` and the read `rdCh` (`get_server_hello`, `put_server_hello` with the client operations,
`get_server_signature_no_psk`, `put_server_signature` and the Finished functions) summed by
`ThreadedViaI.sum` into one contract on the sum of their input types. The outputs of the first
four pieces go to the left summand of `Out ⊕ FinOut` through injections into `Out`; the outputs
of the Finished functions go to the right summand.

## Operation order

The local state `ChSt` has one store and one slot per stage: the hello slot, the server slot after
ServerHello and the slot of the Finished functions. Each hello operation resets the other
post-hello slot and the Finished slot, and `put_server_hello` rewrites the values at the handles
`CHT` and `SHT`. A run that interleaves the client and the server in one local state therefore
evicts the server state `.sSF` of the Finished slot. The operation and its program agree at every
local state of the invariant, so the contract holds for every order of the operations; the order
constrains which runs reach the Finished functions with a filled slot.

## Main definitions

* `ChIn` — the inputs of the chain, the sum of the inputs of the five pieces
* `chainOp` — the operation of the whole chain, the sum of the five operations
* `chainThreaded` — the contract of the whole chain
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Hax.ReprBridge (vecToArrayInt)
open Bertie

namespace CatCrypt.Crypto.TLS.Bertie.HandleChain

open CatCrypt.Crypto CatCrypt.Crypto.HandleContract
open CatCrypt.Crypto.TLS.Bertie.HandleProbe CatCrypt.Crypto.TLS.Bertie.HandleStep
open CatCrypt.Crypto.TLS.Bertie.HandleKem CatCrypt.Crypto.TLS.Bertie.HandleLink
open CatCrypt.Crypto.TLS.Bertie.HandleWhole CatCrypt.Crypto.TLS.Bertie.HandleMac
open CatCrypt.Crypto.TLS.Bertie.HandleSig CatCrypt.Crypto.TLS.Bertie.HandleChainSig
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open Spec

variable [BertieDeps]

variable {S Sc W Tr Hs VK SK Sig Sec Rng C : Type}

variable [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] {G : DHGroup Sc W} {f : S → Sc}
  {Sg : PSigScheme Tr VK SK Sig} {ks : TlsKS W Tr Hs Sec}

variable {Out : Type}

/-- The inputs of the chain: a server input at an index below `n`, a ServerHello of `ShareEnc`
or a client input, the unit input of the signature, the messages of `put_server_signature`, and
an input of the Finished functions. -/
abbrev ChIn (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (n : ℕ) : Type :=
  {i : SrvInI W // i.idx < n} ⊕ (({sh : HandshakeData_T // ShareEnc e sh} ⊕ ClIn W) ⊕
    (Unit ⊕ (SigMsgs ⊕ FinIn)))

set_option linter.concreteInstances false in
/-- **The operation of the whole chain**: the sum of the five operations on the local state
`ChSt`, with the outputs of the first four in the left summand through the injections `oS`,
`o₁`, `o₂`, `oG`, `oP`. -/
noncomputable def chainOp [Fintype S] [Nonempty S] (rngF : Array Int → S → Rng) (rngK : S → Rng)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (n : ℕ)
    (oS : Except Int HandshakeData_T → Out) (o₁ : Except Int Unit → Out) (o₂ : ClOut → Out)
    (oG : Except Int SigMsgs → Out) (oP : Except Int Unit → Out) :
    ChIn e n → ChSt → BSt × List Bytes_T →
      PMF (((Out ⊕ FinOut) × ChSt) × (BSt × List Bytes_T)) :=
  Sum.elim
    (fun i (l : ChSt) s =>
      (srvOpI (n := n) rngF e (fun x => Sum.inl (oS x)) i l.1 s).map
        fun x => ((x.1.1, (x.1.2, none)), x.2))
    (Sum.elim (cliOpCh rngF rngK e (fun x => Sum.inl (o₁ x)) (fun x => Sum.inl (o₂ x)))
      (Sum.elim (sigOpC e (fun x => Sum.inl (oG x)))
        (Sum.elim (pssOp (fun x => Sum.inl (oP x))) finOpCh)))

set_option linter.concreteInstances false in
/-- **The contract of the whole chain.** At the provider `bStepC`, the guard `CGuard`, the
invariant `ChInv` and the read `rdCh`, the operation `chainOp` of the five pieces is the run of
its program; the hash law `HashTr` gives the `HashRange` of the hello pieces. -/
noncomputable def chainThreaded [Fintype S] [Nonempty S]
    {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C} (hH : BertieHom G f Sg ks e)
    (hR : HashTr ks e) (hT : HashTotal) (hX : ExpandTotal) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (R : TLSnames → Prop)
    (rngF : Array Int → S → Rng) (rngK : S → Rng)
    (hfill : ∀ (v : Vector UInt8 32) x, fill_bytes (rngF (vecToArrayInt v) x)
      (Hax.repeat_ (0 : Int) (32 : Int)) = (rngK x, vecToArrayInt v))
    (n : ℕ) (oS : Except Int HandshakeData_T → Out) (o₁ : Except Int Unit → Out)
    (o₂ : ClOut → Out) (oG : Except Int SigMsgs → Out) (oP : Except Int Unit → Out) :
    ThreadedViaI (bStepC rngK e) (CGuard ks e dE R) (ChInv n) rdCh
      (chainOp rngF rngK e n oS o₁ o₂ oG oP) :=
  (srvThreadedICh hH dE hdE (hashRange_of_tr hR) hX R rngF rngK hfill
      (fun x => Sum.inl (oS x)) n).sum
    ((cliThreadedICh hH dE hdE (hashRange_of_tr hR) hT hX R rngF rngK hfill
        (fun x => Sum.inl (o₁ x)) (fun x => Sum.inl (o₂ x)) n).sum
      ((sigThreadedC hR dE R rngK n (fun x => Sum.inl (oG x))).sum
        ((pssThreaded dE R rngK n (fun x => Sum.inl (oP x))).sum
          (finChThreaded hH (hashRange_of_tr hR) hX dE R rngK n))))

end CatCrypt.Crypto.TLS.Bertie.HandleChain
