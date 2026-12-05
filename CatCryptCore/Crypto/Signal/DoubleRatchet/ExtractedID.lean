/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Signal.DoubleRatchet.ExtractedScheme
public import CatCryptCore.Crypto.Signal.DoubleRatchet.ExtractedIDCorrect
public import CatCryptCore.Crypto.Signal.DoubleRatchet.ExtractedStore
public import CatCryptCore.Crypto.Messaging.SMIDSimBad
public import CatCryptCore.Crypto.Messaging.SMIDHdrACD
public import CatCryptCore.Crypto.Messaging.SMIDAuthHdrFS

/-!
# The extracted double ratchet as a scheme with immediate decryption

The state functions of the haxpipeT extraction of `doubleratchet-hax` as an instance
`drExtractedIDSM` of the record `SMIDScheme` of schemes with headers and immediate decryption,
with the headers `((T, PN), N)` and the ciphertexts of the model (`ACDHdr G` and `Ct`).

## The scheme

A party state is a `RatchetState_T` of the crate with the record of the public values `(T, PN)`
it has received, the latest first.

* `init`, `ratchet`, `send`, `expose` are those of `drExtractedSM`; the public value of an
  opening is `(g ^ decE y, Ns)`, the value `PN` of the headers of the new epoch; the crate's
  ciphertext is decoded by `decC`;
* `recv x (T, PN)` runs the crate's order of the first receipt of a new epoch:
  `skip_message_keys` to `PN`, then the receiving half `drRecv` at `T`. When the skip is refused
  (more than `MAX_SKIP = 16` positions, or a store of `MAX_STORED = 32` keys without room for
  them), the crate keeps its state and reports a failed decryption; the scheme drops the old
  receiving chain without storing keys, as the header-aware ACD construction `acdIDHdrSM` with
  the skip check `ACDIDSt.recvSkipOk 16 32` does. The value `(T, PN)` is added to the record;
* `hdr` decodes the crate's header `(dhs_pk, pn, ns)` by `decG`;
* `rkey` is `ratchet_receive_key` at a header whose key is stored or whose ratchet key is the
  remote ratchet key `DHr`, the receipts that run no Diffie–Hellman step
  (`ratchet_receive_key_old`); every other header is refused;
* `decrypt` is `aead_decrypt` at the associated data `concat_ad (encAD (adOf ad)) h` of the
  crate, with the plaintext decoded by `decPt`.

The crate looks up a header by its ratchet key `T` and binds `PN` into the associated data of
the AEAD only. The game refuses a header whose public value `(T, PN)` no party sent
(`SMIDAux.epochOf`), which stands for the integrity of the AEAD over associated data that binds
`PN`. Malformed byte headers are outside the model: headers are model headers, encoded by
`drEncH`.

## The capacity check of the crate

`skip_message_keys` from a state with a receiving chain succeeds exactly when the target is at
most `MAX_SKIP` positions ahead and the store has room for the skipped keys
(`skip_message_keys_isSome_iff`), the check `ACDIDSt.recvSkipOk 16 32` of the model at a store
of the same size.

## The simulation

`DrIDRel` relates a party state of the extracted scheme to a party state of the header-aware
ACD construction `drIDModel` (`acdIDHdrSM` over `dhCKAOf G decE` with the crate's layout
`drHdrAD adOf` of the associated data, the bounds 16 and 32 and the skip check
`ACDIDSt.recvSkipOk 16 32`): the key material and the counters of the ratchet state encode those
of the model state, the receiving chain key standing `nr` steps into the receiving chain; the
store holds the encoded stored keys under the encoded public values of their epochs; the record
is the received public values. It also carries invariants of the model state: the received
epochs have distinct epochs and distinct public values `T`, the stored epochs and positions are
distinct, and the receiving epoch is the latest received one, with the public value of the CKA
state. Each step keeps the relation; receiving needs a public value `T` that the receiver has
not received and that is not the ratchet key `T₀` of the public value of the initialisation,
since the crate's store is keyed by the ratchet key `T` and the model's by the epoch. The
invariant `DrIDInv` of the game over the model ties the received epochs of each party to the
opened epochs of the bookkeeping, which end with the epoch `0` at `T₀`; a header that the game
resolves to an epoch of the receiver then has the public value of a received epoch, or the
ratchet key `T₀`, which the receiver has not received, so that the crate's lookup by `T` and the
model's lookup by `(T, PN)` agree (`drIDInv_res`, `drID_rkey`). The scheme simulates the model
up to a receipt at a stale public value (`drExtracted_simUpTo`), under the hypotheses on
encodings:

* `DrHom` at the header encoding `drEncH encG`: the primitives of the crate at encoded
  arguments are those of the model;
* `decG` is a left inverse of `encG`: the crate's header is decoded, and the encoding of group
  elements is injective, so that distinct ratchet keys stay distinct in the store;
* `encG` gives 32-byte arrays: `eq32` decides equality of encoded ratchet keys;
* `decC`, `decPt` are left inverses of `encC`, `encPt`: ciphertexts and plaintexts of the
  scheme are those of the model.

The bound (`drExtracted_idAdvantage_le`) composes the transfer up to the bad event
(`SMIDScheme.SimUpTo.idAdvantage_le`), the bound of the model (`acdIDHdrSM_idAdvantage_le`) and
the probability `N (N + 1) δ` of a stale receipt in each of the two games
(`smIDBadRecvGame_le_init_once` with the starting record `[T₀]`): the advantage against the
extracted ratchet is at most the integrity advantage over the model, the corruption advantage
over `acdHdrSM` at the reduction `smIDRedG`, and `2 N (N + 1) δ`, whose part `2 N δ` beyond
`2 N² δ` counts a received ratchet key equal to `T₀`. With
`δ = 1 / |Sk|` it needs `x ↦ g ^ decE x` injective (`dhCKAOf_msgUnpredictable`). When the skip
check fails, the receipt of the scheme and of the model drops the old receiving chain, whereas
the crate rejects the message and keeps its state. Headers are those of the model's header type.

The bound from the primitives (`drExtracted_idAdvantage_le_prim`) replaces the integrity term
by the bound `acdIDHdrSM_intAdvantage_le` (a sum over the epochs `k < N` of CKA, PRF-PRNG and
forward-secure AEAD integrity advantages at explicit reductions) and the corruption term by
`acdHdrSM_corruptAdvantage_le_prim`, with the same query bound `N`. It needs in addition an
injective encoding `adOf` of the associated data, so that `drHdrAD adOf` is injective, and
`2 ≤ ΔFS`, `2 ≤ ΔPCS` and a sampler certificate `c` of the exponents, by which each CKA
corruption term is bounded by the DDH advantage of `ckaCorruptDDHRedOf` plus `4 c.δ`
(`dhCKAOf_corrupt_advantage_le`).

## References

* J. Alwen, S. Coretti, Y. Dodis, "The Double Ratchet: Security Notions, Proofs, and
  Modularization for the Signal Protocol", EUROCRYPT 2019. The construction with headers is
  `acdIDHdrSM`; the secure-messaging game is Definition 6 with the advantage of Definition 8; the
  CKA, forward-secure AEAD and PRF-PRNG games of the bound from the primitives are Definitions 12
  to 17 (numbering of the authors' copy of 27 March 2019, as in
  `CatCrypt.Crypto.Messaging.ACD19.Definitions`).
* The Double Ratchet Algorithm, revision 1, 2016 (Perrin and Marlinspike): the bounds
  `MAX_SKIP = 16` and `MAX_STORED = 32` on skipped and stored message keys.

## Main definitions

* `drExtractedIDSM` — the extracted ratchet as a scheme with immediate decryption
* `drIDKnown` — the headers on which a receipt runs no Diffie–Hellman step
* `drIDModel` — the header-aware ACD construction at the crate's parameters
* `drPubOf`, `drEncEl`, `DrIDRel` — the relation of the states
* `drEncIDLeak`, `drEncIDInit`, `drIDRecvKeys` — the encodings of the simulation
* `DrIDInv` — the invariant of the game over the model along the simulation

## Main results

* `card_storeOf_le`, `skip_message_keys_none_of_card`, `skip_message_keys_isSome_iff` — the
  capacity check of `skip_message_keys`
* `drExtractedIDSM_recordsRecv` — the scheme records the received public values
* `acdIDRKey_rpubs`, `acdIDRKey_ep`, `acdIDHdrSM_recordsRecv` — so does the header-aware ACD
  construction
* `drID_ratchet`, `drID_recv`, `drID_send`, `drID_rkey`, `drID_expose`, `drID_hdr`,
  `drID_decrypt` — the steps of the simulation
* `drIDInv_step`, `drIDInv_res` — the invariant and the headers the game resolves
* `drExtracted_simUpTo` — the simulation up to a stale receipt
* `drExtracted_idAdvantage_le` — the bound of immediate decryption
* `drExtracted_idAdvantage_le_prim` — the bound of immediate decryption from the primitives
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.Signal.DoubleRatchet.ExtractedID

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Messaging
open CatCrypt.Crypto.Assumptions CatCryptCore.Examples.CyclicGroupDDH
open CatCrypt.Crypto.Signal.DoubleRatchet.ExtractedCorrespondence
open CatCrypt.Crypto.Signal.DoubleRatchet.ExtractedStore
open CatCrypt.Crypto.Signal.DoubleRatchet.ExtractedIDCorrect
open CatCrypt.Crypto.Signal.DoubleRatchet.ExtractedScheme
open Doubleratchet

/-! ## The capacity check of `skip_message_keys` -/

section Capacity

/-- The store of a state holds at most `MAX_STORED = 32` triples. -/
theorem card_storeOf_le (s : RatchetState_T) : (storeOf s).card ≤ 32 := by
  unfold storeOf
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))

variable {Dp : Type} [Inhabited Dp] [DoubleRatchetDeps Dp]
  {RK Sa W Ct Sk A Hd : Type} [SampleableType W] {G : Type} [CG : CyclicGroup G]
  {R : PRGDef (RK × G) (RK × Sa)} {F : PRGDef Sa (W × Sa)} {D : AEADDef W Ct (A × Hd)}
  {ptLen : Int} {encR : RK → Array Int} {encG : G → Array Int} {encSk : Sk → Array Int}
  {decE : Sk → CG.Exp} {encS : Sa → Array Int} {encW : W → Array Int}
  {encPt : W → Array Int} {encC : Ct → Array Int} {encAD : A → Array Int}
  {encH : Hd → MessageHeader_T}

/-- **Skipping without room in the store is refused.** At a state whose receiving chain key is
the encoding of `σ`, whose stored keys under the remote ratchet key `d` lie below `nr`, and
whose store has no room for the `untl - nr` skipped keys, `skip_message_keys` returns
nothing. -/
theorem skip_message_keys_none_of_card
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD encH)
    (σ : Sa) (sk pk rk d : Array Int) (cks : Option (Array Int)) (ns nr pn : Int)
    (u : Array Bool) (sd : Array (Array Int)) (sn : Array Int) (sm : Array (Array Int))
    (hu : u.size = 32) (hd : sd.size = 32) (hn : sn.size = 32) (hm : sm.size = 32)
    (hlt : ∀ e ∈ storeOf (sk, pk, some d, rk, cks, some (encS σ), ns, nr, pn, u, sd, sn, sm),
      e.1 = d → e.2.1 < nr)
    (untl : Int)
    (hcap : 32 < (storeOf (sk, pk, some d, rk, cks, some (encS σ), ns, nr, pn, u, sd, sn,
      sm)).card + (untl - nr).toNat) :
    skip_message_keys (D := Dp) (sk, pk, some d, rk, cks, some (encS σ), ns, nr, pn, u, sd, sn,
      sm) untl = none := by
  cases hs : skip_message_keys (D := Dp) (sk, pk, some d, rk, cks, some (encS σ), ns, nr, pn, u,
    sd, sn, sm) untl with
  | none => rfl
  | some s' =>
    exfalso
    obtain ⟨-, u', sd', sn', sm', rfl, -, -, -, -, hst⟩ :=
      skip_message_keys_enc h σ sk pk rk (some d) cks ns nr pn u sd sn sm hu hd hn hm untl _ hs
    have hle := card_storeOf_le (sk, pk, some d, rk, cks,
      some (encS ((fun s => (F.stretch s).2)^[(untl - nr).toNat] σ)), ns,
      nr + (((untl - nr).toNat : ℕ) : Int), pn, u', sd', sn', sm')
    have hinj : Function.Injective fun k : ℕ =>
        ((some d).getD (Hax.repeat_ 0 32), nr + (k : Int), encW (chainKey F σ k)) := by
      intro a b hab
      simp only [Prod.mk.injEq] at hab
      omega
    have hdis : Disjoint (storeOf (sk, pk, some d, rk, cks, some (encS σ), ns, nr, pn, u, sd, sn,
        sm)) ((Finset.range (untl - nr).toNat).image fun k : ℕ =>
          ((some d).getD (Hax.repeat_ 0 32), nr + (k : Int), encW (chainKey F σ k))) := by
      rw [Finset.disjoint_left]
      intro e he hmem
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hmem
      have := hlt _ he (by simp)
      simp only at this
      omega
    rw [hst, Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ hinj,
      Finset.card_range] at hle
    omega

/-- **The capacity check of `skip_message_keys`.** At a state with distinct triples in its
store of 32 slots, whose receiving chain key is the encoding of `σ` and whose stored keys under
the remote ratchet key `d` lie below `nr`, skipping to `untl` succeeds exactly when `untl` is at
most `MAX_SKIP = 16` positions ahead of `nr` and the store has room for the skipped keys. -/
theorem skip_message_keys_isSome_iff
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD encH)
    (σ : Sa) (sk pk rk d : Array Int) (cks : Option (Array Int)) (ns nr pn : Int)
    (u : Array Bool) (sd : Array (Array Int)) (sn : Array Int) (sm : Array (Array Int))
    (hu : u.size = 32) (hd : sd.size = 32) (hn : sn.size = 32) (hm : sm.size = 32)
    (hinj : SlotsInj (sk, pk, some d, rk, cks, some (encS σ), ns, nr, pn, u, sd, sn, sm))
    (hlt : ∀ e ∈ storeOf (sk, pk, some d, rk, cks, some (encS σ), ns, nr, pn, u, sd, sn, sm),
      e.1 = d → e.2.1 < nr)
    (untl : Int) :
    (skip_message_keys (D := Dp) (sk, pk, some d, rk, cks, some (encS σ), ns, nr, pn, u, sd, sn,
      sm) untl).isSome ↔ untl - nr ≤ 16 ∧
      (storeOf (sk, pk, some d, rk, cks, some (encS σ), ns, nr, pn, u, sd, sn, sm)).card +
        (untl - nr).toNat ≤ 32 := by
  constructor
  · intro hs
    obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 hs
    have h16 := (skip_message_keys_enc h σ sk pk rk (some d) cks ns nr pn u sd sn sm hu hd hn hm
      untl s' hs').1
    refine ⟨by omega, ?_⟩
    by_contra hc
    rw [skip_message_keys_none_of_card h σ sk pk rk d cks ns nr pn u sd sn sm hu hd hn hm hlt
      untl (by omega)] at hs'
    exact absurd hs' (by simp)
  · rintro ⟨hb, hcap⟩
    obtain ⟨s', hs', -⟩ := skip_message_keys_some_key (Dp := Dp) sk pk rk d cks (encS σ) ns nr pn
      u sd sn sm hu hd hn hm hinj hlt untl hb hcap
    rw [hs']
    rfl

end Capacity

/-! ## The scheme -/

section Scheme

variable (Dp : Type) [Inhabited Dp] [DoubleRatchetDeps Dp]
variable {RK W Ct Sk A : Type} {G : Type} [CG : CyclicGroup G] [DecidableEq G] [Fintype RK]
  [Nonempty RK] [Fintype Sk] [Nonempty Sk] [SampleableType Ct]

/-- The headers on which a receipt of the crate at the state `x` runs no Diffie–Hellman step:
the key of the encoded header is stored, or its ratchet key is the remote ratchet key `DHr`
under `eq32`. -/
def drIDKnown (encG : G → Array Int) (x : RatchetState_T) (h : ACDHdr G) : Bool :=
  (try_skipped_message_keys x (drEncH encG h)).isSome ||
    match «.dhr» x with
    | some r => eq32 r (encG h.1.1)
    | none => false

variable (RK) in
/-- **The extracted double ratchet as a scheme with immediate decryption.** Party states are
ratchet states of the crate with the record of the received public values. The secret keys are
the uniform elements of `Sk`, encoded by `encSk`, with exponents `decE`; group elements are
encoded by `encG` and decoded by `decG`, root keys are encoded by `encR`, plaintexts by `encPt`
and decoded by `decPt`, model ciphertexts are encoded by `encC` and decoded by `decC`; the
associated data `ad` of a message is passed to the crate as `encAD (adOf ad)`; the plaintext
length is `ptLen`. -/
noncomputable def drExtractedIDSM (ptLen : Int) (encR : RK → Array Int) (encG : G → Array Int)
    (decG : Array Int → G) (encSk : Sk → Array Int) (decE : Sk → CG.Exp)
    (encPt : W → Array Int) (decPt : Array Int → W) (encC : Ct → Array Int)
    (decC : Array Int → Ct) (encAD : A → Array Int) (adOf : W → A) :
    SMIDScheme (RatchetState_T × List (G × ℕ)) (G × ℕ) Sk W Ct
      (DrLeak × Int × Int × Int × Set (Array Int × Int × Array Int) × List (G × ℕ))
      (ACDHdr G) (Array Int) where
  init := SPComp.bind (SPComp.sample Sk) fun x => SPComp.bind (SPComp.sample RK) fun rk =>
    SPComp.pure ((CG.pow (decE x), 0),
      (drInitState (encR rk) (encSk x) (encG (CG.pow (decE x))) (encG (CG.pow (decE x))), []),
      (drInitState (encR rk) (encSk x) (encG (CG.pow (decE x))) (encG (CG.pow (decE x))), []))
  ratchet x y := ((drOpen Dp x.1 (encSk y) (encG (CG.pow (decE y))), x.2),
    (CG.pow (decE y), («.ns» x.1).toNat))
  recv x T := (drRecv Dp ((skip_message_keys (D := Dp) x.1 (T.2 : Int)).getD x.1) (encG T.1),
    T :: x.2)
  send x m := (ratchet_encrypt (D := Dp) x.1 (encPt m.1) ptLen (encAD (adOf m.2))).map fun y =>
    ((y.1, x.2), decC y.2.2.1)
  expose x := (drExpose x.1, «.ns» x.1, «.nr» x.1, «RatchetState.pn» x.1, ↑(storeOf x.1), x.2)
  idealCt := PMF.uniformFintype Ct
  hdr x := ((decG («.dhs_pk» x.1), («RatchetState.pn» x.1).toNat), («.ns» x.1).toNat)
  hdrPub h := h.1
  hdrPos h := h.2
  rkey x h := bif drIDKnown encG x.1 h then
      (ratchet_receive_key (D := Dp) x.1 (drEncH encG h) default default).map fun r =>
        ((r.1, x.2), r.2)
    else none
  decrypt k h a c := (DoubleRatchetDeps.aead_decrypt (Self := Dp) k (encC c) (ct_len ptLen)
    (concat_ad (encAD (adOf a)) (drEncH encG h))).map fun r => decPt r.1

variable {ptLen : Int} {encR : RK → Array Int} {encG : G → Array Int} {decG : Array Int → G}
  {encSk : Sk → Array Int} {decE : Sk → CG.Exp} {encPt : W → Array Int} {decPt : Array Int → W}
  {encC : Ct → Array Int} {decC : Array Int → Ct} {encAD : A → Array Int} {adOf : W → A}

omit [DecidableEq G] in
/-- **The extracted scheme records the received public values**: receiving `(T, PN)` adds `T`
to the record, and opening an epoch, sending and the key lookup keep it. -/
theorem drExtractedIDSM_recordsRecv :
    (drExtractedIDSM Dp RK ptLen encR encG decG encSk decE encPt decPt encC decC encAD
      adOf).RecordsRecv Prod.fst fun x => x.2.map Prod.fst where
  ratchet _ _ := rfl
  recv _ _ := rfl
  send x m y hy := by
    simp only [drExtractedIDSM, Option.map_eq_some_iff] at hy
    obtain ⟨z, -, rfl⟩ := hy
    rfl
  rkey x h y hy := by
    simp only [drExtractedIDSM] at hy
    cases hc : drIDKnown encG x.1 h with
    | false => simp [hc] at hy
    | true =>
      simp only [hc, Bool.cond_true, Option.map_eq_some_iff] at hy
      obtain ⟨z, -, rfl⟩ := hy
      rfl

end Scheme

/-! ## The record of the header-aware ACD construction -/

section ACDRecord

variable {Sc Msg Key Rand RK Sa W Ct : Type}

/-- The key lookup of the ACD construction with headers keeps the received epochs. -/
theorem acdIDRKey_rpubs [DecidableEq Msg] (F : PRGDef Sa (W × Sa)) (maxSkip maxStored : ℕ)
    (x : ACDIDSt Sc RK Sa Msg W) (h : ACDHdr Msg) (y : ACDIDSt Sc RK Sa Msg W × W)
    (hy : acdIDRKey F maxSkip maxStored x h = some y) : y.1.rpubs = x.rpubs := by
  unfold acdIDRKey at hy
  split at hy
  · simp at hy
  · split_ifs at hy
    · obtain ⟨sa, -, rfl⟩ := Option.map_eq_some_iff.1 hy
      rfl
    · obtain ⟨el, -, rfl⟩ := Option.map_eq_some_iff.1 hy
      rfl

/-- The key lookup of the ACD construction with headers keeps the epoch counter. -/
theorem acdIDRKey_ep [DecidableEq Msg] (F : PRGDef Sa (W × Sa)) (maxSkip maxStored : ℕ)
    (x : ACDIDSt Sc RK Sa Msg W) (h : ACDHdr Msg) (y : ACDIDSt Sc RK Sa Msg W × W)
    (hy : acdIDRKey F maxSkip maxStored x h = some y) : y.1.ep = x.ep := by
  unfold acdIDRKey at hy
  split at hy
  · simp at hy
  · split_ifs at hy
    · obtain ⟨sa, -, rfl⟩ := Option.map_eq_some_iff.1 hy
      rfl
    · obtain ⟨el, -, rfl⟩ := Option.map_eq_some_iff.1 hy
      rfl

variable [SampleableType W] [SampleableType Ct] [Fintype RK] [Nonempty RK] [Inhabited Msg]
  [DecidableEq Msg] {AD : Type}

/-- **The header-aware ACD construction records the received public values**: receiving
`(T, PN)` adds `T` to the public values of the received epochs, and opening an epoch, sending
and the key lookup keep them. -/
theorem acdIDHdrSM_recordsRecv (C : CKADef Sc Msg Key) [CKACoins C Rand]
    (R : PRGDef (RK × Key) (RK × Sa)) (F : PRGDef Sa (W × Sa)) (D : AEADDef W Ct AD)
    (hdrAD : W → ACDHdr Msg → AD) (pub₀ : Msg → Msg) (pnOk : ACDIDSt Sc RK Sa Msg W → ℕ → Bool)
    (maxSkip maxStored : ℕ) :
    (acdIDHdrSM C R F D hdrAD pub₀ pnOk maxSkip maxStored).RecordsRecv (fun T => T.1)
      fun x => x.rpubs.map fun q => q.2.1 where
  ratchet _ _ := rfl
  recv _ _ := rfl
  send x m y hy := by
    simp only [acdIDHdrSM, Option.map_eq_some_iff] at hy
    obtain ⟨z, -, rfl⟩ := hy
    rfl
  rkey x h y hy := by
    simp only [acdIDHdrSM] at hy
    rw [acdIDRKey_rpubs F maxSkip maxStored x h y hy]

end ACDRecord

/-! ## The relation of the states -/

section Rel

variable {RK Sa W Sk : Type} {G : Type} [CG : CyclicGroup G]

/-- The public value of the received epoch `e` among the received epochs `rp` (the generator
when `e` is not received). -/
def drPubOf (rp : List (ℕ × (G × ℕ))) (e : ℕ) : G :=
  ((rp.find? fun q => q.1 == e).map fun q => q.2.1).getD CyclicGroup.gen

/-- The encoding of a stored key `(e, n, k)` of the model as a slot triple of the crate: the
encoded public value of the epoch `e`, the position `n` and the encoded key. -/
def drEncEl (encG : G → Array Int) (encW : W → Array Int) (rp : List (ℕ × (G × ℕ)))
    (el : ℕ × ℕ × W) : Array Int × Int × Array Int :=
  (encG (drPubOf rp el.1), (el.2.1 : Int), encW el.2.2)

/-- The public value of a received epoch, at received epochs with distinct epochs. -/
theorem drPubOf_of_mem {rp : List (ℕ × (G × ℕ))} (hnd : (rp.map Prod.fst).Nodup)
    {q : ℕ × (G × ℕ)} (hq : q ∈ rp) : drPubOf rp q.1 = q.2.1 := by
  obtain ⟨q', hq', hq'e⟩ : ∃ q', rp.find? (fun q' => q'.1 == q.1) = some q' ∧ q'.1 = q.1 := by
    cases hf : rp.find? (fun q' => q'.1 == q.1) with
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (hf q hq) (by simp)
    | some q' => exact ⟨q', rfl, by simpa using List.find?_some hf⟩
  have hmem := List.mem_of_find?_eq_some hq'
  have := List.inj_on_of_nodup_map hnd hmem hq hq'e
  simp only [drPubOf, hq', Option.map_some, Option.getD_some, this]

/-- The public value of an epoch other than the latest received one. -/
theorem drPubOf_cons_ne (a : ℕ × (G × ℕ)) (rp : List (ℕ × (G × ℕ))) (e : ℕ) (h : a.1 ≠ e) :
    drPubOf (a :: rp) e = drPubOf rp e := by
  simp [drPubOf, h]

/-- Stored keys of received epochs with the same public value belong to the same epoch, at
received epochs with distinct epochs and distinct public values. -/
theorem drPubOf_inj {rp : List (ℕ × (G × ℕ))} (hnd : (rp.map Prod.fst).Nodup)
    (htnd : (rp.map fun q => q.2.1).Nodup) {e₁ e₂ : ℕ} (h₁ : e₁ ∈ rp.map Prod.fst)
    (h₂ : e₂ ∈ rp.map Prod.fst) (h : drPubOf rp e₁ = drPubOf rp e₂) : e₁ = e₂ := by
  obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.1 h₁
  obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.1 h₂
  rw [drPubOf_of_mem hnd hq₁, drPubOf_of_mem hnd hq₂] at h
  rw [List.inj_on_of_nodup_map htnd hq₁ hq₂ h]

/-- **The relation of the states of the extracted scheme and of the header-aware ACD
construction.** The key material and the counters of the ratchet state are the encodings of
the components of the model state, the receiving chain key standing `nr` steps into the
receiving chain; the store of 32 slots with distinct triples holds the encoded stored keys,
under the encoded public values of their epochs; the record is the received public values.
The model state has received epochs with distinct epochs and distinct public values, with
distinct stored positions of received epochs, the stored positions of the receiving epoch
below `nr`, and the receiving epoch, when there is one, as the latest received epoch, with the
public value of the CKA state and a receiving chain. -/
structure DrIDRel (F : PRGDef Sa (W × Sa)) (encR : RK → Array Int) (encG : G → Array Int)
    (encSk : Sk → Array Int) (encS : Sa → Array Int) (encW : W → Array Int)
    (x' : RatchetState_T × List (G × ℕ)) (x : ACDIDSt (G × Sk) RK Sa G W) : Prop where
  rk : «.rk» x'.1 = encR x.base.rk
  cks : «.cks» x'.1 = x.base.snd.map encS
  ckr : «.ckr» x'.1 = x.base.rcv.map fun sa => encS ((fun s => (F.stretch s).2)^[x.nr] sa)
  sk : «.dhs_sk» x'.1 = encSk x.base.ck.2
  pk : «.dhs_pk» x'.1 = encG x.pubS.1
  dhr : «.dhr» x'.1 = some (encG x.base.ck.1)
  pn : «RatchetState.pn» x'.1 = (x.pubS.2 : Int)
  ns : «.ns» x'.1 = (x.ns : Int)
  nr : «.nr» x'.1 = (x.nr : Int)
  hu : («.sk_used» x'.1).size = 32
  hd : («.sk_dh» x'.1).size = 32
  hn : («.sk_n» x'.1).size = 32
  hm : («.sk_mk» x'.1).size = 32
  store : storeOf x'.1 = (x.store.map (drEncEl encG encW x.rpubs)).toFinset
  slots : SlotsInj x'.1
  record : x'.2 = x.rpubs.map Prod.snd
  tnd : (x.rpubs.map fun q => q.2.1).Nodup
  end_ : (x.rpubs.map Prod.fst).Nodup
  tagnd : (x.store.map ACDIDSt.tag).Nodup
  sep : ∀ el ∈ x.store, el.1 ∈ x.rpubs.map Prod.fst
  ser : ∀ el ∈ x.store, el.1 = x.er → el.2.1 < x.nr
  eple : ∀ q ∈ x.rpubs, q.1 ≤ x.ep
  er0 : x.er = 0 → x.base.rcv = none ∧ x.rpubs = []
  er1 : x.er ≠ 0 → x.base.rcv.isSome ∧ ∃ PN rest, x.rpubs = (x.er, (x.base.ck.1, PN)) :: rest

variable {F : PRGDef Sa (W × Sa)} {encR : RK → Array Int} {encG : G → Array Int}
  {encSk : Sk → Array Int} {encS : Sa → Array Int} {encW : W → Array Int}

/-- The encoding of the stored keys is injective on the store. -/
theorem DrIDRel.encEl_inj {x' : RatchetState_T × List (G × ℕ)} {x : ACDIDSt (G × Sk) RK Sa G W}
    (hx : DrIDRel F encR encG encSk encS encW x' x) (hG : Function.Injective encG) :
    ∀ a ∈ x.store, ∀ b ∈ x.store, drEncEl encG encW x.rpubs a = drEncEl encG encW x.rpubs b →
      a = b := by
  intro a ha b hb hab
  simp only [drEncEl, Prod.mk.injEq, Nat.cast_inj] at hab
  have he := drPubOf_inj hx.end_ hx.tnd (hx.sep a ha) (hx.sep b hb) (hG hab.1)
  exact List.inj_on_of_nodup_map hx.tagnd ha hb (by simp [ACDIDSt.tag, he, hab.2.1])

/-- **The number of stored keys.** The store of the crate holds as many triples as the model
stores keys. -/
theorem DrIDRel.card_storeOf {x' : RatchetState_T × List (G × ℕ)}
    {x : ACDIDSt (G × Sk) RK Sa G W} (hx : DrIDRel F encR encG encSk encS encW x' x)
    (hG : Function.Injective encG) : (storeOf x'.1).card = x.store.length := by
  rw [hx.store, List.toFinset_card_of_nodup ((List.Nodup.of_map _ hx.tagnd).map_on
    (hx.encEl_inj hG)), List.length_map]

end Rel

/-! ## The steps of the simulation -/

section Steps

variable (Dp : Type) [Inhabited Dp] [DoubleRatchetDeps Dp]
variable {RK Sa W Ct Sk A : Type} [SampleableType W] {G : Type} [CG : CyclicGroup G]
  [DecidableEq G] [Inhabited G] [Fintype RK] [Nonempty RK] [Fintype Sk] [Nonempty Sk]
  [SampleableType Ct]

/-- The header-aware ACD construction that the extracted ratchet simulates: the Diffie–Hellman
CKA `dhCKAOf G decE`, the root KDF `R`, the chain generator `F`, the AEAD `D` with the crate's
associated-data layout `drHdrAD adOf`, the public values of the initialisation as the first
public values of the sending epochs, and the crate's bounds `MAX_SKIP = 16` and
`MAX_STORED = 32` with the skip check `ACDIDSt.recvSkipOk 16 32` at receiving. -/
noncomputable abbrev drIDModel (decE : Sk → CG.Exp) (R : PRGDef (RK × G) (RK × Sa))
    (F : PRGDef Sa (W × Sa)) (D : AEADDef W Ct (A × ACDHdr G)) (adOf : W → A) :
    SMIDScheme (ACDIDSt (G × Sk) RK Sa G W) (G × ℕ) Sk W Ct (ACDIDLeak (G × Sk) RK Sa G W)
      (ACDHdr G) W :=
  acdIDHdrSM (dhCKAOf G decE) R F D (drHdrAD adOf) id (ACDIDSt.recvSkipOk 16 32) 16 32

variable {R : PRGDef (RK × G) (RK × Sa)} {F : PRGDef Sa (W × Sa)}
  {D : AEADDef W Ct (A × ACDHdr G)} {ptLen : Int} {encR : RK → Array Int}
  {encG : G → Array Int} {decG : Array Int → G} {encSk : Sk → Array Int} {decE : Sk → CG.Exp}
  {encS : Sa → Array Int} {encW : W → Array Int} {encPt : W → Array Int}
  {decPt : Array Int → W} {encC : Ct → Array Int} {decC : Array Int → Ct}
  {encAD : A → Array Int} {adOf : W → A}

/-- **Opening an epoch** keeps the relation and gives the same public value. -/
theorem drID_ratchet
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD (drEncH encG))
    (x' : RatchetState_T × List (G × ℕ)) (x : ACDIDSt (G × Sk) RK Sa G W) (r : Sk)
    (hx : DrIDRel F encR encG encSk encS encW x' x) :
    DrIDRel F encR encG encSk encS encW
        ((drExtractedIDSM Dp RK ptLen encR encG decG encSk decE encPt decPt encC decC encAD
          adOf).ratchet x' r).1 ((drIDModel decE R F D adOf).ratchet x r).1 ∧
      ((drExtractedIDSM Dp RK ptLen encR encG decG encSk decE encPt decPt encC decC encAD
          adOf).ratchet x' r).2 = ((drIDModel decE R F D adOf).ratchet x r).2 := by
  obtain ⟨⟨sk, pk, dhr, rk, cks, ckr, ns, nr, pn, u, sd, sn, sm⟩, rec⟩ := x'
  obtain ⟨⟨⟨T, s⟩, rk0, snd, rcv⟩, ⟨P, pn0⟩, ns0, ep, er, nr0, rpubs, store⟩ := x
  obtain ⟨hrk, hcks, hckr, hsk, hpk, hdhr, hpn, hns, hnr, hu, hd, hn, hm, hst, hsl, hrec, htnd,
    hend, htag, hsep, hser, hep, her0, her1⟩ := hx
  simp only [«.rk», «.cks», «.ckr», «.dhs_sk», «.dhs_pk», «.dhr», «RatchetState.pn», «.ns»,
    «.nr»] at hrk hcks hckr hsk hpk hdhr hpn hns hnr
  simp only [«.sk_used», «.sk_dh», «.sk_n», «.sk_mk»] at hu hd hn hm
  subst hrk hcks hckr hsk hpk hdhr hpn hns hnr
  simp only [drExtractedIDSM, drIDModel, acdIDHdrSM, acdIDHdrBase, acdSMAD, CKACoins.sendR,
    drOpen, dh_ratchet_send_half_enc h, RatchetState, «.rk», «.cks», «.ckr», «.dhs_sk»,
    «.dhs_pk», «.dhr», «RatchetState.pn», «.ns», «.nr», «.sk_used», «.sk_dh», «.sk_n», «.sk_mk»,
    Int.toNat_natCast, and_true]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hu, hd, hn, hm,
    hst ▸ storeOf_eq_of_store rfl rfl rfl rfl, slotsInj_of_store rfl rfl rfl rfl hsl, hrec, htnd,
    hend, htag, hsep, hser, fun q hq => Nat.le_succ_of_le (hep q hq), her0, her1⟩

/-- **Sending** keeps the relation and gives the same ciphertext. -/
theorem drID_send (hC : Function.LeftInverse decC encC)
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD (drEncH encG))
    (x' : RatchetState_T × List (G × ℕ)) (x : ACDIDSt (G × Sk) RK Sa G W) (m : W × W)
    (hx : DrIDRel F encR encG encSk encS encW x' x) :
    Option.Rel (fun y' y => DrIDRel F encR encG encSk encS encW y'.1 y.1 ∧
        y'.2 = (Equiv.refl Ct) y.2)
      ((drExtractedIDSM Dp RK ptLen encR encG decG encSk decE encPt decPt encC decC encAD
        adOf).send x' m) ((drIDModel decE R F D adOf).send x m) := by
  obtain ⟨⟨sk, pk, dhr, rk, cks, ckr, ns, nr, pn, u, sd, sn, sm⟩, rec⟩ := x'
  obtain ⟨⟨⟨T, s⟩, rk0, snd, rcv⟩, ⟨P, pn0⟩, ns0, ep, er, nr0, rpubs, store⟩ := x
  obtain ⟨hrk, hcks, hckr, hsk, hpk, hdhr, hpn, hns, hnr, hu, hd, hn, hm, hst, hsl, hrec, htnd,
    hend, htag, hsep, hser, hep, her0, her1⟩ := hx
  simp only [«.rk», «.cks», «.ckr», «.dhs_sk», «.dhs_pk», «.dhr», «RatchetState.pn», «.ns»,
    «.nr»] at hrk hcks hckr hsk hpk hdhr hpn hns hnr
  simp only [«.sk_used», «.sk_dh», «.sk_n», «.sk_mk»] at hu hd hn hm
  subst hcks hpk hpn hns
  cases snd with
  | none =>
    simp only [drExtractedIDSM, drIDModel, acdIDHdrSM, acdIDHdrBase, acdSMAD, Option.map_none,
      ratchet_encrypt_none]
    exact Option.Rel.none
  | some sa =>
    have he := ratchet_encrypt_enc h sa m.1 (adOf m.2) ((P, pn0), ns0) sk (encG P) rk dhr ckr
      ns0 nr pn0 u sd sn sm rfl
    simp only [drExtractedIDSM, he, Option.map_some, drIDModel, acdIDHdrSM, acdIDHdrBase,
      acdSMAD, drHdrAD, hC _, Equiv.refl_apply]
    refine Option.Rel.some ⟨⟨hrk, rfl, hckr, hsk, rfl, hdhr, rfl, by push_cast; rfl, hnr, hu, hd,
      hn, hm, hst ▸ storeOf_eq_of_store rfl rfl rfl rfl, slotsInj_of_store rfl rfl rfl rfl hsl,
      hrec, htnd, hend, htag, hsep, hser, hep, her0, her1⟩, rfl⟩

/-- The encoding of a corruption answer of the header-aware ACD construction as one of the
extracted scheme: the encoded key material, the receiving chain key `nr` steps into the
receiving chain, the counters, the stored keys as encoded triples under the encoded public
values of their epochs, and the received public values. -/
def drEncIDLeak (F : PRGDef Sa (W × Sa)) (encR : RK → Array Int) (encG : G → Array Int)
    (encSk : Sk → Array Int) (encS : Sa → Array Int) (encW : W → Array Int)
    (L : ACDIDLeak (G × Sk) RK Sa G W) :
    DrLeak × Int × Int × Int × Set (Array Int × Int × Array Int) × List (G × ℕ) :=
  ((encR L.base.rk, L.base.snd.map encS,
      L.base.rcv.map (fun sa => encS ((fun s => (F.stretch s).2)^[L.nr] sa)),
      encSk L.base.ck.2, encG L.pubS.1, some (encG L.base.ck.1)),
    (L.ns : Int), (L.nr : Int), (L.pubS.2 : Int),
    {t | ∃ e n k, L.keys (e, n) = some k ∧ t = (encG (drPubOf L.rpubs e), (n : Int), encW k)},
    L.rpubs.map Prod.snd)

omit [SampleableType W] CG [DecidableEq G] [Inhabited G] [Fintype RK] [Nonempty RK]
  [Fintype Sk] [Nonempty Sk] [SampleableType Ct] in
/-- The stored key of an epoch and a position, at a store with distinct epochs and
positions. -/
theorem acdIDSt_lookup_eq_some_iff (x : ACDIDSt (G × Sk) RK Sa G W)
    (hnd : (x.store.map ACDIDSt.tag).Nodup) (t : ℕ × ℕ) (k : W) :
    x.lookup t = some k ↔ ∃ el ∈ x.store, ACDIDSt.tag el = t ∧ el.2.2 = k := by
  unfold ACDIDSt.lookup
  constructor
  · intro hl
    obtain ⟨el, hel, rfl⟩ := Option.map_eq_some_iff.1 hl
    exact ⟨el, List.mem_of_find?_eq_some hel, by simpa using List.find?_some hel, rfl⟩
  · rintro ⟨el, hel, rfl, rfl⟩
    cases hf : x.store.find? (fun el' => ACDIDSt.tag el' == ACDIDSt.tag el) with
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (hf el hel) (by simp)
    | some el' =>
      have h1 := List.mem_of_find?_eq_some hf
      have h2 : ACDIDSt.tag el' = ACDIDSt.tag el := by simpa using List.find?_some hf
      rw [List.inj_on_of_nodup_map hnd h1 hel h2]
      rfl

/-- **Corruption** gives the encoded corruption answer. -/
theorem drID_expose (x' : RatchetState_T × List (G × ℕ)) (x : ACDIDSt (G × Sk) RK Sa G W)
    (hx : DrIDRel F encR encG encSk encS encW x' x) :
    (drExtractedIDSM Dp RK ptLen encR encG decG encSk decE encPt decPt encC decC encAD
        adOf).expose x' =
      drEncIDLeak F encR encG encSk encS encW ((drIDModel decE R F D adOf).expose x) := by
  simp only [drExtractedIDSM, drIDModel, acdIDHdrSM, drExpose, drEncIDLeak, hx.rk, hx.cks,
    hx.ckr, hx.sk, hx.pk, hx.dhr, hx.ns, hx.nr, hx.pn, hx.record, hx.store, Prod.mk.injEq,
    and_true, true_and]
  ext t
  simp only [List.coe_toFinset, List.mem_map, Set.mem_ofPred_eq,
    acdIDSt_lookup_eq_some_iff x hx.tagnd]
  constructor
  · rintro ⟨el, hel, rfl⟩
    exact ⟨el.1, el.2.1, el.2.2, ⟨el, hel, rfl, rfl⟩, rfl⟩
  · rintro ⟨e, n, k, ⟨el, hel, htag, rfl⟩, rfl⟩
    simp only [ACDIDSt.tag, Prod.mk.injEq] at htag
    obtain ⟨rfl, rfl⟩ := htag
    exact ⟨el, hel, rfl⟩

/-- **Headers.** Related states give the same header. -/
theorem drID_hdr (hG : Function.LeftInverse decG encG) (x' : RatchetState_T × List (G × ℕ))
    (x : ACDIDSt (G × Sk) RK Sa G W) (hx : DrIDRel F encR encG encSk encS encW x' x) :
    (drExtractedIDSM Dp RK ptLen encR encG decG encSk decE encPt decPt encC decC encAD
        adOf).hdr x' = (drIDModel decE R F D adOf).hdr x := by
  simp only [drExtractedIDSM, drIDModel, acdIDHdrSM, hx.pk, hx.pn, hx.ns, hG _,
    Int.toNat_natCast]

/-- **Decryption.** Under `DrHom`, the decryption of the crate at an encoded message key is the
decryption of the model. -/
theorem drID_decrypt (hP : Function.LeftInverse decPt encPt)
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD (drEncH encG))
    (k : W) (hd : ACDHdr G) (ad : W) (c : Ct) :
    (drExtractedIDSM Dp RK ptLen encR encG decG encSk decE encPt decPt encC decC encAD
        adOf).decrypt (encW k) hd ad c = (drIDModel decE R F D adOf).decrypt k hd ad c := by
  simp only [drExtractedIDSM, drIDModel, acdIDHdrSM, h.aead_dec_eq, Option.map_map,
    Function.comp_def, hP _, Option.map_id', drHdrAD]

omit [SampleableType W] [Inhabited Dp] [DoubleRatchetDeps Dp] [DecidableEq G] [Inhabited G]
  [Fintype RK] [Nonempty RK] [Fintype Sk] [Nonempty Sk] [SampleableType Ct] in
/-- A stored key of the receiving epoch encodes under the public value of the CKA state. -/
theorem DrIDRel.lt_nr_of_pub {x' : RatchetState_T × List (G × ℕ)}
    {x : ACDIDSt (G × Sk) RK Sa G W} (hx : DrIDRel F encR encG encSk encS encW x' x)
    (hG : Function.Injective encG) (her : x.er ≠ 0) :
    ∀ e ∈ storeOf x'.1, e.1 = encG x.base.ck.1 → e.2.1 < (x.nr : Int) := by
  obtain ⟨-, PN0, rest, hrp⟩ := hx.er1 her
  intro e he hpub
  rw [hx.store, List.mem_toFinset, List.mem_map] at he
  obtain ⟨el, hel, rfl⟩ := he
  simp only [drEncEl] at hpub ⊢
  have hhead : (x.er, (x.base.ck.1, PN0)) ∈ x.rpubs := by rw [hrp]; exact List.mem_cons_self
  have h1 := drPubOf_of_mem hx.end_ hhead
  have heq := drPubOf_inj hx.end_ hx.tnd (hx.sep el hel)
    (List.mem_map_of_mem (f := Prod.fst) hhead) ((hG hpub).trans h1.symm)
  exact_mod_cast hx.ser el hel heq

/-- The keys that receiving the public value `(T, PN)` stores in the header-aware ACD
construction with the skip check `ACDIDSt.recvSkipOk 16 32`. -/
def drIDRecvKeys (F : PRGDef Sa (W × Sa)) (x : ACDIDSt (G × Sk) RK Sa G W) (PN : ℕ) :
    List (ℕ × ℕ × W) :=
  if x.er = 0 then [] else bif ACDIDSt.recvSkipOk 16 32 x PN then
    (x.base.rcv.map fun sa => ACDIDSt.skipKeys F x.er sa x.nr (PN - x.nr)).getD [] else []

omit [SampleableType W] CG [Inhabited Dp] [DoubleRatchetDeps Dp] [DecidableEq G] [Inhabited G]
  [Fintype RK] [Nonempty RK] [Fintype Sk] [Nonempty Sk] [SampleableType Ct] in
/-- The keys stored at receiving belong to the receiving epoch, at positions from `nr`. -/
theorem mem_drIDRecvKeys (x : ACDIDSt (G × Sk) RK Sa G W) (PN : ℕ) (el : ℕ × ℕ × W)
    (hel : el ∈ drIDRecvKeys F x PN) : x.er ≠ 0 ∧ el.1 = x.er ∧ x.nr ≤ el.2.1 := by
  unfold drIDRecvKeys at hel
  split_ifs at hel with her
  · simp at hel
  · cases hok : ACDIDSt.recvSkipOk 16 32 x PN
    · simp [hok] at hel
    · cases hr : x.base.rcv
      · simp [hok, hr] at hel
      · simp only [hok, hr, Bool.cond_true, Option.map_some, Option.getD_some] at hel
        obtain ⟨i, h1, -, rfl⟩ := (ACDIDSt.mem_skipKeys F _ _ _ _ el).1 hel
        exact ⟨her, rfl, h1⟩

omit [DecidableEq G] [Inhabited G] [Fintype RK] [Nonempty RK] [Fintype Sk] [Nonempty Sk]
  [SampleableType Ct] in
/-- **The skip at receiving.** Under the relation, the crate's skip of the receiving chain to
`PN` (or the state itself when the skip is refused) keeps the key pair, the root key, the
sending chain and the counters `ns`, `pn`, and holds the store of 32 slots with distinct triples
with the encoded keys that the model stores at receiving `PN`. -/
theorem drID_skip
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD (drEncH encG))
    (hG : Function.Injective encG) (x' : RatchetState_T × List (G × ℕ))
    (x : ACDIDSt (G × Sk) RK Sa G W) (hx : DrIDRel F encR encG encSk encS encW x' x) (PN : ℕ) :
    ∃ c : RatchetState_T, (skip_message_keys (D := Dp) x'.1 (PN : Int)).getD x'.1 = c ∧
      «.dhs_sk» c = «.dhs_sk» x'.1 ∧ «.dhs_pk» c = «.dhs_pk» x'.1 ∧ «.rk» c = «.rk» x'.1 ∧
      «.cks» c = «.cks» x'.1 ∧ «.ns» c = «.ns» x'.1 ∧
      «RatchetState.pn» c = «RatchetState.pn» x'.1 ∧
      («.sk_used» c).size = 32 ∧ («.sk_dh» c).size = 32 ∧ («.sk_n» c).size = 32 ∧
      («.sk_mk» c).size = 32 ∧ SlotsInj c ∧
      storeOf c = ((drIDRecvKeys F x PN ++ x.store).map (drEncEl encG encW x.rpubs)).toFinset ∧
      «.dhr» c = «.dhr» x'.1 ∧
      (x.er ≠ 0 → ACDIDSt.recvSkipOk 16 32 x PN = true →
        skip_message_keys (D := Dp) x'.1 (PN : Int) = some c ∧
        (x.nr ≤ PN → «.ckr» c = x.base.rcv.map (fun sa => encS ((fun s => (F.stretch s).2)^[PN] sa))
          ∧ «.nr» c = (PN : Int))) ∧
      (x.er ≠ 0 → ACDIDSt.recvSkipOk 16 32 x PN = false →
        skip_message_keys (D := Dp) x'.1 (PN : Int) = none) := by
  have hcard := hx.card_storeOf hG
  by_cases her : x.er = 0
  · have hnil : drIDRecvKeys F x PN = [] := by simp [drIDRecvKeys, her]
    have hckr : «.ckr» x'.1 = none := by rw [hx.ckr, (hx.er0 her).1]; rfl
    have hgd : (skip_message_keys (D := Dp) x'.1 (PN : Int)).getD x'.1 = x'.1 := by
      obtain ⟨⟨sk, pk, dhr, rk, cks, ckr, ns, nr, pn, u, sd, sn, sm⟩, rec⟩ := x'
      simp only [«.ckr»] at hckr
      subst hckr
      by_cases hb : (PN : Int) - nr ≤ 16
      · rw [skip_message_keys_ckr_none (Dp := Dp) _ _ _ _ _ _ _ _ _ _ _ _ _ hb]; rfl
      · rw [skip_message_keys_far _ _ (by simp only [«.nr»]; omega)]; rfl
    exact ⟨x'.1, hgd, rfl, rfl, rfl, rfl, rfl, rfl, hx.hu, hx.hd, hx.hn, hx.hm, hx.slots,
      by rw [hnil, List.nil_append, hx.store], rfl, fun h0 => absurd her h0,
      fun h0 => absurd her h0⟩
  · have hlt := hx.lt_nr_of_pub hG her
    obtain ⟨hrcv, -⟩ := hx.er1 her
    obtain ⟨sa, hsa⟩ := Option.isSome_iff_exists.1 hrcv
    have hckr := hx.ckr
    have hdhr := hx.dhr
    have hnr := hx.nr
    have hst := hx.store
    have hsl := hx.slots
    have hu := hx.hu
    have hd := hx.hd
    have hn := hx.hn
    have hm := hx.hm
    rw [hsa] at hckr
    obtain ⟨⟨sk, pk, dhr, rk, cks, ckr, ns, nr, pn, u, sd, sn, sm⟩, rec⟩ := x'
    simp only [«.ckr», «.dhr», «.nr», «.sk_used», «.sk_dh», «.sk_n», «.sk_mk»,
      Option.map_some] at hckr hdhr hnr hu hd hn hm hcard hlt hst hsl ⊢
    subst hckr hdhr hnr
    have hiff := skip_message_keys_isSome_iff (Dp := Dp) h _ sk pk rk _ cks ns _ pn u sd sn sm hu
      hd hn hm hsl hlt (PN : Int)
    have htn : ((PN : Int) - (x.nr : Int)).toNat = PN - x.nr := by omega
    rw [hcard, htn] at hiff
    by_cases hok : ACDIDSt.recvSkipOk 16 32 x PN = true
    · have hok' := hok
      simp only [ACDIDSt.recvSkipOk, decide_eq_true_eq] at hok'
      obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 (hiff.2 ⟨by omega, hok'.2⟩)
      obtain ⟨-, u', sd', sn', sm', rfl, hu', hd', hn', hm', hst'⟩ :=
        skip_message_keys_enc h _ sk pk rk _ cks ns _ pn u sd sn sm hu hd hn hm _ s' hs'
      obtain ⟨s'', hs'', hsl'⟩ := skip_message_keys_some_key (Dp := Dp) sk pk rk _ cks _ ns _ pn
        u sd sn sm hu hd hn hm hsl hlt (PN : Int) (by omega) (by rw [hcard, htn]; exact hok'.2)
      rw [hs'] at hs''
      cases hs''
      rw [hs', Option.getD_some]
      refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hu', hd', hn', hm', hsl', ?_, rfl,
        fun _ _ => ⟨rfl, fun hle => ?_⟩, fun _ hf => absurd hok (by simp [hf])⟩
      swap
      · simp only [hsa, Option.map_some, htn]
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
        exact ⟨rfl, by omega⟩
      have hk : drIDRecvKeys F x PN = ACDIDSt.skipKeys F x.er sa x.nr (PN - x.nr) := by
        simp [drIDRecvKeys, her, hok, hsa]
      obtain ⟨-, PN0, rest, hrp⟩ := hx.er1 her
      have hpub : drPubOf x.rpubs x.er = x.base.ck.1 :=
        drPubOf_of_mem hx.end_ (q := (x.er, (x.base.ck.1, PN0))) (by rw [hrp]; exact
          List.mem_cons_self)
      rw [hst', hst, hk, htn, List.map_append, List.toFinset_append, Finset.union_comm]
      congr 1
      ext t
      simp only [Finset.mem_image, Finset.mem_range, List.mem_toFinset, List.mem_map,
        ACDIDSt.mem_skipKeys]
      constructor
      · rintro ⟨k, hk, rfl⟩
        refine ⟨_, ⟨x.nr + k, by omega, by omega, rfl⟩, ?_⟩
        simp only [drEncEl, hpub, Option.getD_some, chainKey_iterate, Prod.mk.injEq]
        grind
      · rintro ⟨el, ⟨i, h1, h2, rfl⟩, rfl⟩
        refine ⟨i - x.nr, by omega, ?_⟩
        simp only [drEncEl, hpub, Option.getD_some, chainKey_iterate, Prod.mk.injEq]
        grind
    · have hnone : skip_message_keys (D := Dp) (sk, pk, some (encG x.base.ck.1), rk, cks,
          some (encS ((fun s => (F.stretch s).2)^[x.nr] sa)), ns, (x.nr : Int), pn, u, sd, sn,
          sm) (PN : Int) = none := by
        cases hs : skip_message_keys (D := Dp) (sk, pk, some (encG x.base.ck.1), rk, cks,
          some (encS ((fun s => (F.stretch s).2)^[x.nr] sa)), ns, (x.nr : Int), pn, u, sd, sn,
          sm) (PN : Int) with
        | none => rfl
        | some s' =>
          obtain ⟨h1, h2⟩ := hiff.1 (by rw [hs]; rfl)
          exact absurd (by simp only [ACDIDSt.recvSkipOk, decide_eq_true_eq]; omega) hok
      have hnil : drIDRecvKeys F x PN = [] := by simp [drIDRecvKeys, her, hok]
      exact ⟨_, by rw [hnone]; rfl, rfl, rfl, rfl, rfl, rfl, rfl, hu, hd, hn, hm, hsl,
        by rw [hnil, List.nil_append, hst], rfl, fun _ ht => absurd ht hok, fun _ _ => hnone⟩

omit [SampleableType W] [Inhabited Dp] [DoubleRatchetDeps Dp] [DecidableEq G] [Inhabited G]
  [Fintype RK] [Nonempty RK] [Fintype Sk] [Nonempty Sk] [SampleableType Ct] in
/-- The keys stored at receiving and the stored keys belong to opened epochs. -/
theorem DrIDRel.recvKeys_le_ep {x' : RatchetState_T × List (G × ℕ)}
    {x : ACDIDSt (G × Sk) RK Sa G W} (hx : DrIDRel F encR encG encSk encS encW x' x) (PN : ℕ) :
    ∀ el ∈ drIDRecvKeys F x PN ++ x.store, el.1 ≤ x.ep ∧ el.1 ∈ x.rpubs.map Prod.fst := by
  intro el hel
  have hmem : el.1 ∈ x.rpubs.map Prod.fst := by
    rcases List.mem_append.1 hel with hk | hs
    · obtain ⟨her, he, -⟩ := mem_drIDRecvKeys x PN el hk
      obtain ⟨-, PN0, rest, hrp⟩ := hx.er1 her
      rw [he, hrp]
      exact List.mem_cons_self
    · exact hx.sep el hs
  obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hmem
  exact ⟨hqe ▸ hx.eple q hq, hmem⟩

omit [SampleableType W] CG [Inhabited Dp] [DoubleRatchetDeps Dp] [DecidableEq G] [Inhabited G]
  [Fintype RK] [Nonempty RK] [Fintype Sk] [Nonempty Sk] [SampleableType Ct] in
/-- The keys stored at receiving and the stored keys have distinct epochs and positions. -/
theorem drIDRecvKeys_append_nodup (x : ACDIDSt (G × Sk) RK Sa G W) (PN : ℕ)
    (hnd : (x.store.map ACDIDSt.tag).Nodup)
    (hdisj : ∀ el ∈ x.store, el.1 = x.er → el.2.1 < x.nr) :
    ((drIDRecvKeys F x PN ++ x.store).map ACDIDSt.tag).Nodup := by
  unfold drIDRecvKeys
  split_ifs
  · simpa using hnd
  · cases ACDIDSt.recvSkipOk 16 32 x PN
    · simpa using hnd
    · cases x.base.rcv
      · simpa using hnd
      · exact ACDIDSt.skipKeys_append_nodup F _ _ _ _ _ hnd hdisj

/-- **Receiving a fresh public value** keeps the relation. -/
theorem drID_recv
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD (drEncH encG))
    (hG : Function.Injective encG) (x' : RatchetState_T × List (G × ℕ))
    (x : ACDIDSt (G × Sk) RK Sa G W) (T : G × ℕ)
    (hx : DrIDRel F encR encG encSk encS encW x' x)
    (hf : T.1 ∉ x.rpubs.map fun q => q.2.1) :
    DrIDRel F encR encG encSk encS encW
      ((drExtractedIDSM Dp RK ptLen encR encG decG encSk decE encPt decPt encC decC encAD
        adOf).recv x' T) ((drIDModel decE R F D adOf).recv x T) := by
  obtain ⟨c, hc, hsk, hpk, hrk, hcks, hns, hpn, hu, hd, hn, hm, hsl, hst, -, -, -⟩ :=
    drID_skip Dp h hG x' x hx T.2
  have hle := hx.recvKeys_le_ep T.2
  have htag := drIDRecvKeys_append_nodup (F := F) x T.2 hx.tagnd hx.ser
  rw [hx.sk] at hsk
  rw [hx.pk] at hpk
  rw [hx.rk] at hrk
  rw [hx.cks] at hcks
  rw [hx.ns] at hns
  rw [hx.pn] at hpn
  have hrec := hx.record
  have htnd := hx.tnd
  have hend := hx.end_
  have hep := hx.eple
  obtain ⟨sk1, pk1, dhr1, rk1, cks1, ckr1, ns1, nr1, pn1, u1, sd1, sn1, sm1⟩ := c
  simp only [«.rk», «.cks», «.dhs_sk», «.dhs_pk»] at hsk hpk hrk hcks
  simp only [«RatchetState.pn», «.ns»] at hns hpn
  simp only [«.sk_used», «.sk_dh», «.sk_n», «.sk_mk»] at hu hd hn hm
  subst hsk hrk
  obtain ⟨U, PN⟩ := T
  simp only [drExtractedIDSM, hc, drIDModel, acdIDHdrSM, acdIDHdrBase, acdSMAD, dhCKAOf, drRecv,
    dh_ratchet_recv_half_enc h, RatchetState, «.rk», «.cks», «.ckr», «.dhs_sk», «.dhs_pk», «.dhr»,
    «RatchetState.pn», «.ns», «.nr», «.sk_used», «.sk_dh», «.sk_n», «.sk_mk»]
  refine ⟨rfl, hcks, rfl, rfl, hpk, rfl, hpn, hns, rfl, hu, hd, hn, hm, ?_,
    slotsInj_of_store rfl rfl rfl rfl hsl, by rw [hrec]; rfl, ?_, ?_, htag, ?_, ?_, ?_, ?_, ?_⟩
  · refine (storeOf_eq_of_store rfl rfl rfl rfl).trans (hst.trans ?_)
    congr 1
    refine List.map_congr_left fun el hel => ?_
    have := (hle el hel).1
    simp only [drEncEl]
    rw [drPubOf_cons_ne (x.ep + 1, U, PN) x.rpubs el.1 (by dsimp only; omega)]
  · exact List.nodup_cons.2 ⟨hf, htnd⟩
  · refine List.nodup_cons.2 ⟨fun hmem => ?_, hend⟩
    obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hmem
    have := hep q hq
    omega
  · intro el hel
    exact List.mem_cons_of_mem _ (hle el hel).2
  · intro el hel he
    have := (hle el hel).1
    grind
  · intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact le_rfl
    · exact Nat.le_succ_of_le (hep q hq)
  · intro h0
    grind
  · intro _
    exact ⟨rfl, PN, x.rpubs, rfl⟩

omit [SampleableType W] [Inhabited Dp] [DoubleRatchetDeps Dp] [DecidableEq G] [Inhabited G]
  [Fintype RK] [Nonempty RK] [Fintype Sk] [Nonempty Sk] [SampleableType Ct] in
/-- The store of the crate without the stored key of `el` is the encoding of the model's store
without the stored keys of the epoch and position of `el`. -/
theorem DrIDRel.storeOf_erase {x' : RatchetState_T × List (G × ℕ)}
    {x : ACDIDSt (G × Sk) RK Sa G W} (hx : DrIDRel F encR encG encSk encS encW x' x)
    (hG : Function.Injective encG) (el : ℕ × ℕ × W) (hel : el ∈ x.store) (τ : ℕ × ℕ)
    (hτ : ACDIDSt.tag el = τ) :
    ((x.store.filter fun el' => ACDIDSt.tag el' != τ).map (drEncEl encG encW x.rpubs)).toFinset =
      (storeOf x'.1).erase (drEncEl encG encW x.rpubs el) := by
  rw [hx.store]
  ext t
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, Finset.mem_erase, bne_iff_ne]
  constructor
  · rintro ⟨el', ⟨hel', hne⟩, rfl⟩
    refine ⟨fun heq => hne ?_, el', hel', rfl⟩
    rw [hx.encEl_inj hG el' hel' el hel heq, hτ]
  · rintro ⟨hne, el', hel', rfl⟩
    refine ⟨el', ⟨hel', fun htag => hne ?_⟩, rfl⟩
    rw [List.inj_on_of_nodup_map hx.tagnd hel' hel (htag.trans hτ.symm)]

omit [SampleableType W] [Inhabited Dp] [DoubleRatchetDeps Dp] [DecidableEq G] [Inhabited G]
  [Fintype RK] [Nonempty RK] [Fintype Sk] [Nonempty Sk] [SampleableType Ct] in
/-- **A stored key of the crate at an encoded header.** Under the relation, the crate's store
holds a key for the ratchet key `encG U` and the position `n` exactly when the model stores a
key at a position `n` of an epoch with the public value `U`. -/
theorem DrIDRel.trySkipped_isSome_iff (hB : ∀ T, Bytes32 (encG T))
    (hG : Function.Injective encG) {x' : RatchetState_T × List (G × ℕ)}
    {x : ACDIDSt (G × Sk) RK Sa G W} (hx : DrIDRel F encR encG encSk encS encW x' x)
    (U : G) (PN n : ℕ) :
    (try_skipped_message_keys x'.1 (encG U, (PN : Int), (n : Int))).isSome ↔
      ∃ el ∈ x.store, drPubOf x.rpubs el.1 = U ∧ el.2.1 = n := by
  have hnone := try_skipped_none_iff x'.1 (encG U, (PN : Int), (n : Int))
  have hst := hx.store
  constructor
  · intro hs
    have hne : ¬ ∀ j : ℕ, j < 32 → ¬ StoreHit x'.1 (encG U) (n : Int) j := fun hall =>
      by rw [hnone.2 hall] at hs; exact absurd hs (by simp)
    push Not at hne
    obtain ⟨j, hj, hused, heq, hn⟩ := hne
    have hmem : slotAt x'.1 j ∈ storeOf x'.1 := (mem_storeOf _ _).2 ⟨j, hj, hused, rfl⟩
    rw [hst, List.mem_toFinset, List.mem_map] at hmem
    obtain ⟨el, hel, hel'⟩ := hmem
    simp only [slotAt, drEncEl, Prod.mk.injEq] at hel'
    rw [← hel'.1, eq32_iff (hB _) (hB _)] at heq
    refine ⟨el, hel, hG heq, ?_⟩
    have := hel'.2.1
    grind
  · rintro ⟨el, hel, hpub, hn⟩
    have hmem : drEncEl encG encW x.rpubs el ∈ storeOf x'.1 := by
      rw [hst, List.mem_toFinset]; exact List.mem_map_of_mem hel
    obtain ⟨j, hj, hused, hslot⟩ := (mem_storeOf _ _).1 hmem
    cases hts : try_skipped_message_keys x'.1 (encG U, (PN : Int), (n : Int)) with
    | some _ => rfl
    | none =>
      exfalso
      refine hnone.1 hts j hj ⟨hused, ?_, ?_⟩
      · simp only [slotAt, drEncEl, Prod.mk.injEq] at hslot
        simp only [«.dh»]
        rw [hslot.1, hpub]
        exact eq32_self _
      · simp only [slotAt, drEncEl, Prod.mk.injEq] at hslot
        simp only [«.n»]
        rw [hslot.2.1, hn]

/-- The receipt of the crate at a stored key returns the stored key. -/
theorem ratchet_receive_key_of_trySkipped (s : RatchetState_T) (hd : MessageHeader_T)
    (sk pk : Array Int) (r : RatchetState_T × Array Int)
    (hr : try_skipped_message_keys s hd = some r) :
    ratchet_receive_key (D := Dp) s hd sk pk = some r := by
  unfold ratchet_receive_key
  rw [hr]

/-- The receipt of the crate at a header without a stored key whose ratchet key is the remote
ratchet key: refused below `nr`; otherwise the skip to the header's position and one step of
the receiving chain. -/
theorem ratchet_receive_key_cur (s : RatchetState_T) (hd : MessageHeader_T) (sk pk : Array Int)
    (hnone : try_skipped_message_keys s hd = none) (r : Array Int) (hr : «.dhr» s = some r)
    (he : eq32 r («.dh» hd) = true) :
    ratchet_receive_key (D := Dp) s hd sk pk =
      if «.n» hd < «.nr» s then none else
        match skip_message_keys (D := Dp) s («.n» hd) with
        | none => none
        | some t2 =>
          match «.ckr» t2 with
          | none => none
          | some ck => some (RatchetState («.dhs_sk» t2) («.dhs_pk» t2) («.dhr» t2) («.rk» t2)
              («.cks» t2) (some (kdf_ck (D := Dp) ck).1) («.ns» t2) (Hax.add («.nr» t2) 1)
              («RatchetState.pn» t2) («.sk_used» t2) («.sk_dh» t2) («.sk_n» t2) («.sk_mk» t2),
              (kdf_ck (D := Dp) ck).2) := by
  unfold ratchet_receive_key
  rw [hnone]
  simp only [hr, he, Hax.Not, Hax.HaxNot.not, Bool.not_true, Bool.false_eq_true, ite_false,
    Hax.lt]
  by_cases hlt : «.n» hd < «.nr» s
  · simp [hlt]
  · simp only [hlt, decide_false, Bool.false_eq_true, ite_false]
    cases skip_message_keys (D := Dp) s («.n» hd) with
    | none => rfl
    | some t2 =>
      cases «.ckr» t2 <;> rfl

/-- **The key lookup.** Under the relation, at a header whose public value is that of a received
epoch or whose ratchet key is that of no received epoch, the crate's key lookup gives a related
state and the encoded message key of the model's lookup, or fails as the model's lookup does. -/
theorem drID_rkey (hB : ∀ T, Bytes32 (encG T)) (hG : Function.Injective encG)
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD (drEncH encG))
    (x' : RatchetState_T × List (G × ℕ)) (x : ACDIDSt (G × Sk) RK Sa G W) (hd : ACDHdr G)
    (hx : DrIDRel F encR encG encSk encS encW x' x)
    (hres : hd.1 ∈ x.rpubs.map Prod.snd ∨ hd.1.1 ∉ x.rpubs.map fun q => q.2.1) :
    Option.Rel (fun y' y => DrIDRel F encR encG encSk encS encW y'.1 y.1 ∧ y'.2 = encW y.2)
      ((drExtractedIDSM Dp RK ptLen encR encG decG encSk decE encPt decPt encC decC encAD
        adOf).rkey x' ((Equiv.refl (ACDHdr G)) hd)) ((drIDModel decE R F D adOf).rkey x hd) := by
  obtain ⟨⟨U, PN⟩, n⟩ := hd
  have hts := hx.trySkipped_isSome_iff hB hG U PN n
  simp only [Equiv.refl_apply, drExtractedIDSM, drIDModel, acdIDHdrSM, acdIDRKey, drIDKnown,
    drEncH]
  cases hq : x.rpubs.find? (fun q => decide (q.2 = (U, PN))) with
  | none =>
    have hnin : (U, PN) ∉ x.rpubs.map Prod.snd := by
      intro hm
      obtain ⟨q, hqm, hq2⟩ := List.mem_map.1 hm
      rw [List.find?_eq_none] at hq
      exact hq q hqm (by simpa using hq2)
    have hU : U ∉ x.rpubs.map fun q => q.2.1 := hres.resolve_left hnin
    have hnone : try_skipped_message_keys x'.1 (encG U, (PN : Int), (n : Int)) = none := by
      cases hts' : try_skipped_message_keys x'.1 (encG U, (PN : Int), (n : Int)) with
      | none => rfl
      | some r =>
        exfalso
        obtain ⟨el, hel, hp, -⟩ := hts.1 (by rw [hts']; rfl)
        obtain ⟨q, hqm, hq1⟩ := List.mem_map.1 (hx.sep el hel)
        apply hU
        rw [← hp, ← hq1, drPubOf_of_mem hx.end_ hqm]
        exact List.mem_map_of_mem (f := fun q => q.2.1) hqm
    have hdhr := hx.dhr
    rw [hnone, hdhr]
    simp only [Option.isSome_none, Bool.false_or]
    by_cases her : x.er = 0
    · have hckr : «.ckr» x'.1 = none := by rw [hx.ckr, (hx.er0 her).1]; rfl
      cases he : eq32 (encG x.base.ck.1) (encG U)
      · simp only [Bool.cond_false]
        exact Option.Rel.none
      · simp only [Bool.cond_true]
        rw [ratchet_receive_key_cur Dp _ _ _ _ hnone _ hdhr he]
        split_ifs
        · exact Option.Rel.none
        · obtain ⟨⟨sk, pk, dhr, rk, cks, ckr, ns, nr, pn, u, sd, sn, sm⟩, rec⟩ := x'
          simp only [«.ckr»] at hckr
          subst hckr
          dsimp only
          by_cases hb : (n : Int) - nr ≤ 16
          · rw [skip_message_keys_ckr_none (Dp := Dp) _ _ _ _ _ _ _ _ _ _ _ _
              («.n» (encG U, (PN : Int), (n : Int))) (by simpa only [«.n»] using hb)]
            exact Option.Rel.none
          · rw [skip_message_keys_far _ _ (by simp only [«.nr», «.n»]; omega)]
            exact Option.Rel.none
    · obtain ⟨-, PN0, rest, hrp⟩ := hx.er1 her
      have hne : x.base.ck.1 ≠ U := fun he => hU (by rw [hrp, ← he]; simp)
      have hfalse : eq32 (encG x.base.ck.1) (encG U) = false := by
        cases he : eq32 (encG x.base.ck.1) (encG U)
        · rfl
        · exact absurd (hG ((eq32_iff (hB _) (hB _)).1 he)) hne
      simp only [hfalse, Bool.cond_false]
      exact Option.Rel.none
  | some q =>
    have hqm := List.mem_of_find?_eq_some hq
    have hq2 : q.2 = (U, PN) := by simpa using List.find?_some hq
    have her : x.er ≠ 0 := fun h0 => by rw [(hx.er0 h0).2] at hqm; simp at hqm
    obtain ⟨hrcv, PN0, rest, hrp⟩ := hx.er1 her
    obtain ⟨sa, hsa⟩ := Option.isSome_iff_exists.1 hrcv
    have hhead : (x.er, (x.base.ck.1, PN0)) ∈ x.rpubs := by rw [hrp]; exact List.mem_cons_self
    have hqer : q.1 = x.er → q = (x.er, (x.base.ck.1, PN0)) := fun he =>
      List.inj_on_of_nodup_map hx.end_ hqm hhead he
    have hq1 : drPubOf x.rpubs q.1 = U := by rw [drPubOf_of_mem hx.end_ hqm, hq2]
    have hpubq : ∀ el ∈ x.store, drPubOf x.rpubs el.1 = U ↔ el.1 = q.1 := fun el hel =>
      ⟨fun hp => drPubOf_inj hx.end_ hx.tnd (hx.sep el hel) (List.mem_map_of_mem hqm)
        (hp.trans hq1.symm), fun he => by rw [he, hq1]⟩
    have hdhr := hx.dhr
    have hnr := hx.nr
    by_cases hc : q.1 = x.er ∧ x.nr ≤ n
    · obtain rfl := hqer hc.1
      simp only [Prod.mk.injEq] at hq2
      obtain ⟨rfl, rfl⟩ := hq2
      have hnone : try_skipped_message_keys x'.1 (encG x.base.ck.1, (PN0 : Int), (n : Int)) =
          none := by
        cases hts' : try_skipped_message_keys x'.1 (encG x.base.ck.1, (PN0 : Int), (n : Int)) with
        | none => rfl
        | some r =>
          exfalso
          obtain ⟨el, hel, hp, hn⟩ := hts.1 (by rw [hts']; rfl)
          have := hx.ser el hel ((hpubq el hel).1 hp)
          omega
      rw [hnone, hdhr]
      simp only [Option.isSome_none, Bool.false_or, eq32_self, Bool.cond_true]
      rw [ratchet_receive_key_cur Dp _ _ _ _ hnone _ hdhr (eq32_self _)]
      have hlt : ¬ ((n : Int) < «.nr» x'.1) := by rw [hnr]; omega
      simp only [«.n», hlt, ite_false, hc, and_self, ite_true]
      obtain ⟨c, -, hsk, hpk, hrk, hcks, hns, hpn, hu, hd, hn, hm, hsl, hst, hdhrc, hok, hfail⟩ :=
        drID_skip Dp h hG x' x hx n
      by_cases hk : ACDIDSt.recvSkipOk 16 32 x n = true
      · obtain ⟨hs, hckn⟩ := hok her hk
        obtain ⟨hckr, hnrc⟩ := hckn hc.2
        have hk' := hk
        simp only [ACDIDSt.recvSkipOk, decide_eq_true_eq] at hk'
        have hkeys : drIDRecvKeys F x n = ACDIDSt.skipKeys F x.er sa x.nr (n - x.nr) := by
          simp [drIDRecvKeys, her, hk, hsa]
        rw [hs]
        simp only [hckr, hsa, Option.map_some, hk', and_self, ite_true, kdf_ck_enc h]
        refine Option.Rel.some ⟨⟨hrk.trans hx.rk, hcks.trans hx.cks, ?_, hsk.trans hx.sk,
          hpk.trans hx.pk, hdhrc.trans hdhr, hpn.trans hx.pn, hns.trans hx.ns, ?_, hu, hd, hn,
          hm, ?_, slotsInj_of_store rfl rfl rfl rfl hsl, hx.record, hx.tnd, hx.end_, ?_, ?_, ?_,
          hx.eple, hx.er0, hx.er1⟩, rfl⟩
        · simp only [«.ckr», RatchetState, hsa, Option.map_some, Function.iterate_succ_apply']
        · simp only [«.nr», RatchetState, Hax.add]
          push_cast
          exact congrArg (· + 1) hnrc
        · rw [← hkeys]
          exact (storeOf_eq_of_store rfl rfl rfl rfl).trans hst
        · rw [← hkeys]
          exact drIDRecvKeys_append_nodup x n hx.tagnd hx.ser
        · intro el hel
          rw [← hkeys] at hel
          exact (hx.recvKeys_le_ep n el hel).2
        · intro el hel he
          rcases List.mem_append.1 hel with hk2 | hs2
          · obtain ⟨i, -, h2, rfl⟩ := (ACDIDSt.mem_skipKeys F _ _ _ _ el).1 hk2
            dsimp only
            omega
          · have := hx.ser el hs2 he
            dsimp only
            omega
      · have hk0 : ACDIDSt.recvSkipOk 16 32 x n = false := by simpa using hk
        have hk' : ¬ (n - x.nr ≤ 16 ∧ x.store.length + (n - x.nr) ≤ 32) := by
          simpa [ACDIDSt.recvSkipOk] using hk0
        rw [hfail her hk0]
        simp only [hk', ite_false]
        exact Option.Rel.none
    · simp only [hc, ite_false]
      cases hf : x.store.find? (fun el => ACDIDSt.tag el == (q.1, n)) with
      | none =>
        have hnone : try_skipped_message_keys x'.1 (encG U, (PN : Int), (n : Int)) = none := by
          cases hts' : try_skipped_message_keys x'.1 (encG U, (PN : Int), (n : Int)) with
          | none => rfl
          | some r =>
            exfalso
            obtain ⟨el, hel, hp, hn⟩ := hts.1 (by rw [hts']; rfl)
            rw [List.find?_eq_none] at hf
            exact hf el hel (by simp [ACDIDSt.tag, (hpubq el hel).1 hp, hn])
        rw [hnone, hdhr]
        simp only [Option.isSome_none, Bool.false_or, Option.map_none]
        by_cases hqe : q.1 = x.er
        · obtain rfl := hqer hqe
          simp only [Prod.mk.injEq] at hq2
          obtain ⟨rfl, rfl⟩ := hq2
          simp only [eq32_self, Bool.cond_true]
          rw [ratchet_receive_key_cur Dp _ _ _ _ hnone _ hdhr (eq32_self _)]
          have hlt' : n < x.nr := by
            by_contra hh
            exact hc ⟨rfl, by omega⟩
          have hlt : (n : Int) < «.nr» x'.1 := by rw [hnr]; exact_mod_cast hlt'
          simp only [«.n», hlt, ite_true]
          exact Option.Rel.none
        · have hne : x.base.ck.1 ≠ U := fun he => hqe (by
            rw [List.inj_on_of_nodup_map hx.tnd hqm hhead (by simp [hq2, he])])
          have hfalse : eq32 (encG x.base.ck.1) (encG U) = false := by
            cases he : eq32 (encG x.base.ck.1) (encG U)
            · rfl
            · exact absurd (hG ((eq32_iff (hB _) (hB _)).1 he)) hne
          simp only [hfalse, Bool.cond_false]
          exact Option.Rel.none
      | some el =>
        have hel := List.mem_of_find?_eq_some hf
        have htag : ACDIDSt.tag el = (q.1, n) := by simpa using List.find?_some hf
        have hsome := hts.2 ⟨el, hel, (hpubq el hel).2 (congrArg Prod.fst htag),
          congrArg Prod.snd htag⟩
        obtain ⟨⟨t, mk⟩, hr⟩ := Option.isSome_iff_exists.1 hsome
        rw [hr]
        simp only [Option.isSome_some, Bool.true_or, Bool.cond_true, Option.map_some]
        rw [ratchet_receive_key_of_trySkipped Dp _ _ _ _ _ hr]
        simp only [Option.map_some]
        have hrk := hx.rk
        have hcks := hx.cks
        have hckr := hx.ckr
        have hsk := hx.sk
        have hpk := hx.pk
        have hpn := hx.pn
        have hns := hx.ns
        have hu := hx.hu
        have hd := hx.hd
        have hn := hx.hn
        have hm := hx.hm
        have hsl := hx.slots
        have herase := hx.storeOf_erase hG el hel (q.1, n) htag
        have hst := hx.store
        obtain ⟨⟨sk, pk, dhr, rk, cks, ckr, ns, nr, pn, u, sd, sn, sm⟩, rec⟩ := x'
        simp only [«.sk_used», «.sk_dh», «.sk_n», «.sk_mk»] at hu hd hn hm
        obtain ⟨e, he, heq, hen, hemk, ⟨u', sd', sn', sm', rfl⟩, hst'⟩ :=
          try_skipped_enc sk pk rk dhr cks ckr ns nr pn u sd sn sm hu hd hn hm hsl _ t mk hr
        obtain ⟨i, -, -, -, htake⟩ := try_skipped_some _ _ _ _ hr
        obtain ⟨u'', sd'', sn'', sm'', ht'', hu', hd', hn', hm', hsl'⟩ :=
          store_take_props sk pk rk dhr cks ckr ns nr pn u sd sn sm hu hd hn hm hsl i
        rw [htake] at ht'' hsl'
        simp only [Prod.mk.injEq] at ht''
        obtain ⟨-, -, -, -, -, -, -, -, -, rfl, rfl, rfl, rfl⟩ := ht''
        have he' := he
        rw [hst, List.mem_toFinset, List.mem_map] at he'
        obtain ⟨el2, hel2, rfl⟩ := he'
        simp only [drEncEl, «.dh», «.n»] at heq hen hemk
        rw [eq32_iff (hB _) (hB _)] at heq
        have h21 : el2.1 = q.1 := (hpubq el2 hel2).1 (hG heq)
        have hel2e : el2 = el := List.inj_on_of_nodup_map hx.tagnd hel2 hel (by
          rw [htag]; simp only [ACDIDSt.tag, h21, Prod.mk.injEq, true_and]; omega)
        subst hel2e
        refine Option.Rel.some ⟨⟨hrk, hcks, hckr, hsk, hpk, hx.dhr, hpn, hns, hx.nr, hu', hd',
          hn', hm', ?_, hsl', hx.record, hx.tnd, hx.end_, ?_, fun el' hel' => hx.sep el'
            (List.mem_of_mem_filter hel'), fun el' hel' => hx.ser el' (List.mem_of_mem_filter hel'),
          hx.eple, hx.er0, hx.er1⟩, hemk.symm⟩
        · rw [hst', herase]
        · exact (List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) hx.tagnd)

/-- The encoding of an initial party state of the header-aware ACD construction as a ratchet
state with the empty record: `drInitState` at the encoded root key, secret key, public value of
the sending epoch and remote public value. -/
def drEncIDInit (encR : RK → Array Int) (encG : G → Array Int) (encSk : Sk → Array Int)
    (x : ACDIDSt (G × Sk) RK Sa G W) : RatchetState_T × List (G × ℕ) :=
  (drInitState (encR x.base.rk) (encSk x.base.ck.2) (encG x.pubS.1) (encG x.base.ck.1), [])

omit [SampleableType W] [Inhabited Dp] [DoubleRatchetDeps Dp] [DecidableEq G] [Inhabited G]
  [Fintype RK] [Nonempty RK] [Fintype Sk] [Nonempty Sk] [SampleableType Ct] in
/-- The encoded initial states are related. -/
theorem drIDRel_init (rk : RK) (x₀ : Sk) (T : G) :
    DrIDRel F encR encG encSk encS encW
      (drEncIDInit encR encG encSk (⟨⟨(T, x₀), rk, none, none⟩, (T, 0), 0, 0, 0, 0, [], []⟩ :
        ACDIDSt (G × Sk) RK Sa G W))
      ⟨⟨(T, x₀), rk, none, none⟩, (T, 0), 0, 0, 0, 0, [], []⟩ where
  rk := rfl
  cks := rfl
  ckr := rfl
  sk := rfl
  pk := rfl
  dhr := rfl
  pn := rfl
  ns := rfl
  nr := rfl
  hu := by simp [drEncIDInit, drInitState, RatchetState, «.sk_used», Hax.repeat_]
  hd := by simp [drEncIDInit, drInitState, RatchetState, «.sk_dh», Hax.repeat_]
  hn := by simp [drEncIDInit, drInitState, RatchetState, «.sk_n», Hax.repeat_]
  hm := by simp [drEncIDInit, drInitState, RatchetState, «.sk_mk», Hax.repeat_]
  store := storeOf_emptyStore _ _ _ _ _ _ _ _ _
  slots j k _ _ hj := by
    simp only [drEncIDInit, drInitState, RatchetState, «.sk_used», index_repeat_false] at hj
    exact absurd hj (by simp)
  record := rfl
  tnd := List.nodup_nil
  end_ := List.nodup_nil
  tagnd := List.nodup_nil
  sep _ h := absurd h (List.not_mem_nil)
  ser _ h := absurd h (List.not_mem_nil)
  eple _ h := absurd h (List.not_mem_nil)
  er0 _ := ⟨rfl, rfl⟩
  er1 h := absurd rfl h

end Steps

/-! ## The simulation and the bound -/

section Bound

variable (Dp : Type) [Inhabited Dp] [DoubleRatchetDeps Dp]
variable {RK Sa W Ct Sk A : Type} [SampleableType W] {G : Type} [CG : CyclicGroup G]
  [DecidableEq G] [Inhabited G] [Fintype RK] [Nonempty RK] [Fintype Sk] [Nonempty Sk]
  [SampleableType Ct] [DecidableEq W] [DecidableEq Ct]
  {R : PRGDef (RK × G) (RK × Sa)} {F : PRGDef Sa (W × Sa)}
  {D : AEADDef W Ct (A × ACDHdr G)} {ptLen : Int} {encR : RK → Array Int}
  {encG : G → Array Int} {decG : Array Int → G} {encSk : Sk → Array Int} {decE : Sk → CG.Exp}
  {encS : Sa → Array Int} {encW : W → Array Int} {encPt : W → Array Int}
  {decPt : Array Int → W} {encC : Ct → Array Int} {decC : Array Int → Ct}
  {encAD : A → Array Int} {adOf : W → A}

/-- **The invariant of the simulation.** In the game over `drIDModel` the epoch counters differ
by at most one, a party one epoch ahead sends its epoch, the opened epochs list the latest with
the public value in transit first and end with the epoch `0` at the public value `T₀` of the
initialisation, whose ratchet key no party has received, and each party counts its epochs and
holds its received epochs as the bookkeeping lists them. -/
structure DrIDInv (s : SMSchemeSt (ACDIDSt (G × Sk) RK Sa G W) (G × ℕ) ×
    SMIDAux W (G × ℕ) (ACDHdr G) Ct) : Prop where
  /-- The epoch counters differ by at most one. -/
  t_le : s.1.ck.t .A ≤ s.1.ck.t .B + 1 ∧ s.1.ck.t .B ≤ s.1.ck.t .A + 1
  /-- A party one epoch ahead sends its epoch. -/
  ahead : ∀ p, s.1.ck.t p.other = s.1.ck.t p + 1 → ckaSender (s.1.ck.t p.other) = p.other
  /-- The latest opened epoch carries the public value in transit. -/
  pubs : ∃ rest, s.2.pubs = (max (s.1.ck.t .A) (s.1.ck.t .B), s.1.ck.msg) :: rest ∧
    ∀ q ∈ rest, q.1 < max (s.1.ck.t .A) (s.1.ck.t .B)
  /-- The opened epochs end with the epoch `0` at a public value no party has received. -/
  init : ∃ l T₀, s.2.pubs = l ++ [(0, T₀)] ∧ (∀ q ∈ l, 1 ≤ q.1) ∧
    ∀ p, T₀.1 ∉ (s.1.ck.st p).rpubs.map fun q => q.2.1
  /-- The epoch counter of each party. -/
  ep : ∀ p, (s.1.ck.st p).ep = s.1.ck.t p
  /-- The received epochs of each party. -/
  rpubs : ∀ p, (s.1.ck.st p).rpubs = acdRPubs s.2.pubs (s.1.ck.t p) p

omit CG [SampleableType W] [DecidableEq G] [Inhabited G] [Fintype RK] [Nonempty RK] [Fintype Sk]
  [Nonempty Sk] [SampleableType Ct] [DecidableEq W] [DecidableEq Ct] in
/-- The invariant depends on the bookkeeping through the opened epochs only. -/
theorem drIDInv_congr {s s' : SMSchemeSt (ACDIDSt (G × Sk) RK Sa G W) (G × ℕ) ×
    SMIDAux W (G × ℕ) (ACDHdr G) Ct} (hs : DrIDInv s) (h1 : s'.1 = s.1)
    (h2 : s'.2.pubs = s.2.pubs) : DrIDInv s' := by
  obtain ⟨s1', σ'⟩ := s'
  dsimp only at h1 h2
  subst h1
  obtain ⟨a, b, c, d, e, f⟩ := hs
  refine ⟨a, b, ?_, ?_, e, fun p => ?_⟩ <;> dsimp only <;> rw [h2]
  · exact c
  · exact d
  · exact f p

omit CG [SampleableType W] [DecidableEq G] [Inhabited G] [Fintype RK] [Nonempty RK] [Fintype Sk]
  [Nonempty Sk] [SampleableType Ct] [DecidableEq W] [DecidableEq Ct] in
/-- A move of a party within its epoch to a state with the same epoch counter and received
epochs keeps the invariant. -/
theorem drIDInv_upd {s : SMSchemeSt (ACDIDSt (G × Sk) RK Sa G W) (G × ℕ) ×
    SMIDAux W (G × ℕ) (ACDHdr G) Ct} (hs : DrIDInv s) (p : CKAParty)
    (y : ACDIDSt (G × Sk) RK Sa G W) (b : Bool) (σ : SMIDAux W (G × ℕ) (ACDHdr G) Ct)
    (hep : y.ep = (s.1.ck.st p).ep) (hrp : y.rpubs = (s.1.ck.st p).rpubs)
    (hσ : σ.pubs = s.2.pubs) : DrIDInv (s.1.upd p y b, σ) := by
  have hq : ∀ q, ((s.1.upd p y b).ck.st q).ep = (s.1.ck.st q).ep ∧
      ((s.1.upd p y b).ck.st q).rpubs = (s.1.ck.st q).rpubs := by
    intro q
    by_cases hqp : q = p
    · subst hqp; simp [SMSchemeSt.upd, hep, hrp]
    · simp [SMSchemeSt.upd, Function.update_of_ne hqp]
  obtain ⟨l, T₀, hl, hl1, hT⟩ := hs.init
  refine ⟨hs.t_le, hs.ahead, ?_, ⟨l, T₀, hσ.trans hl, hl1, fun q => ?_⟩,
    fun q => (hq q).1.trans (hs.ep q), fun q => ?_⟩
  · dsimp only; rw [hσ]; exact hs.pubs
  · rw [(hq q).2]; exact hT q
  · dsimp only; rw [(hq q).2, hσ]; exact hs.rpubs q

omit [DecidableEq W] [DecidableEq Ct] in
/-- Opening an epoch keeps the invariant. -/
theorem drIDInv_ratchet (s : SMSchemeSt (ACDIDSt (G × Sk) RK Sa G W) (G × ℕ) ×
    SMIDAux W (G × ℕ) (ACDHdr G) Ct) (hs : DrIDInv s) (p : CKAParty)
    (hc : s.1.ck.canSend p = true) (r : Sk) :
    DrIDInv (⟨s.1.ck.sent p ((drIDModel decE R F D adOf).ratchet (s.1.ck.st p) r).1
          ((drIDModel decE R F D adOf).ratchet (s.1.ck.st p) r).2, s.1.done⟩,
      { s.2 with pubs := (s.1.ck.t p + 1,
        ((drIDModel decE R F D adOf).ratchet (s.1.ck.st p) r).2) :: s.2.pubs }) := by
  obtain ⟨s1, x⟩ := s
  obtain ⟨hle, hah, ⟨rest, hrest, hlt⟩, ⟨l, T₀, hl, hl1, hT⟩, hep, hrp⟩ := hs
  dsimp only at *
  set y := (drIDModel decE R F D adOf).ratchet (s1.ck.st p) r with hy
  have hcs : s1.ck.t .A = s1.ck.t .B ∧ ckaSender (s1.ck.t .A + 1) = p := by
    simpa [CKAGameSt.canSend] using hc
  obtain ⟨heq, hsend⟩ := hcs
  have htp : s1.ck.t p = s1.ck.t .A := by cases p <;> simp [heq]
  have htop : max (s1.ck.t .A) (s1.ck.t .B) = s1.ck.t .A := by simp [heq]
  have ht' : ∀ p', (s1.ck.sent p y.1 y.2).t p' =
      if p' = p then s1.ck.t .A + 1 else s1.ck.t .A := by
    intro p'
    by_cases hp : p' = p
    · subst hp; simp [CKAGameSt.sent, htp]
    · rw [ite_eq_right hp]
      simp only [CKAGameSt.sent, Function.update_of_ne hp]
      cases p' <;> simp [heq]
  have htop' : max ((s1.ck.sent p y.1 y.2).t .A) ((s1.ck.sent p y.1 y.2).t .B) =
      s1.ck.t .A + 1 := by
    rw [ht', ht']; cases p <;> simp
  have hst : ∀ q, (s1.ck.sent p y.1 y.2).st q = if q = p then y.1 else s1.ck.st q := by
    intro q
    by_cases hq : q = p
    · subst hq; simp [CKAGameSt.sent]
    · simp [CKAGameSt.sent, hq]
  have hpubs_le : ∀ q ∈ x.pubs, q.1 ≤ s1.ck.t .A := by
    intro q hq
    rw [hrest] at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · simp [htop]
    · have := hlt q hq; omega
  have hy1 : y.1.ep = (s1.ck.st p).ep + 1 ∧ y.1.rpubs = (s1.ck.st p).rpubs := ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ⟨x.pubs, ?_, ?_⟩, ⟨(s1.ck.t p + 1, y.2) :: l, T₀, ?_, ?_, fun q => ?_⟩,
    fun q => ?_, fun q => ?_⟩ <;> try dsimp only
  · rw [ht', ht']; cases p <;> simp <;> omega
  · intro q hq
    rw [ht', ht'] at hq
    grind
  · rw [htop', htp]; rfl
  · intro q hq; rw [htop']; have := hpubs_le q hq; omega
  · rw [hl]; rfl
  · intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · simp
    · exact hl1 q hq
  · rw [hst]
    split_ifs
    · rw [hy1.2]; exact hT p
    · exact hT q
  · rw [hst, ht']
    split_ifs with hqp
    · rw [hy1.1, hep, htp]
    · rw [hep q]; cases q <;> simp [heq]
  · rw [hst, ht']
    split_ifs with hqp
    · subst hqp
      rw [acdRPubs_cons, ite_eq_right (by simp [htp, hsend]),
        acdRPubs_congr x.pubs (s1.ck.t .A) _ _ hpubs_le (by omega), hy1.2, hrp, htp]
    · have htq : s1.ck.t q = s1.ck.t .A := by cases q <;> simp [heq]
      rw [hrp q, acdRPubs_cons, ite_eq_right (by simp [htp]), htq]

omit [DecidableEq W] [DecidableEq Ct] in
/-- Receiving a public value whose ratchet key is not the public value of the initialisation
keeps the invariant. -/
theorem drIDInv_recv (s : SMSchemeSt (ACDIDSt (G × Sk) RK Sa G W) (G × ℕ) ×
    SMIDAux W (G × ℕ) (ACDHdr G) Ct) (hs : DrIDInv s) (p : CKAParty)
    (hc : s.1.ck.canRecv p = true)
    (hf : s.1.ck.msg.1 ∉ (s.1.ck.st p).rpubs.map (fun q => q.2.1) ++
      smIDInitRec (fun T : G × ℕ => [T.1]) s.2) :
    DrIDInv (⟨s.1.ck.recvd p ((drIDModel decE R F D adOf).recv (s.1.ck.st p) s.1.ck.msg),
      s.1.done⟩, s.2) := by
  obtain ⟨s1, x⟩ := s
  obtain ⟨hle, hah, ⟨rest, hrest, hlt⟩, ⟨l, T₀, hl, hl1, hT⟩, hep, hrp⟩ := hs
  dsimp only at *
  set x' := (drIDModel decE R F D adOf).recv (s1.ck.st p) s1.ck.msg with hx'
  have hcr : s1.ck.t p + 1 = s1.ck.t p.other := by simpa [CKAGameSt.canRecv] using hc
  have hsq : ckaSender (s1.ck.t p + 1) = p.other := by rw [hcr]; exact hah p hcr.symm
  have hsq' : ckaSender (s1.ck.t p + 1) ≠ p := by rw [hsq]; cases p <;> simp
  have htop : max (s1.ck.t .A) (s1.ck.t .B) = s1.ck.t p + 1 := by
    cases p <;> simp at hcr <;> omega
  have ht' : ∀ q, (s1.ck.recvd p x').t q = s1.ck.t p + 1 := by
    intro q
    by_cases hq : q = p
    · subst hq; simp [CKAGameSt.recvd]
    · have : q = p.other := by cases p <;> cases q <;> simp_all
      subst this
      simp [CKAGameSt.recvd, hcr]
  have htop' : max ((s1.ck.recvd p x').t .A) ((s1.ck.recvd p x').t .B) = s1.ck.t p + 1 := by
    rw [ht', ht']; simp
  have hst : ∀ q, (s1.ck.recvd p x').st q = if q = p then x' else s1.ck.st q := by
    intro q
    by_cases hq : q = p
    · subst hq; simp [CKAGameSt.recvd]
    · simp [CKAGameSt.recvd, hq]
  have hx1 : x'.ep = (s1.ck.st p).ep + 1 ∧
      x'.rpubs = ((s1.ck.st p).ep + 1, s1.ck.msg) :: (s1.ck.st p).rpubs := ⟨rfl, rfl⟩
  have hfT : s1.ck.msg.1 ≠ T₀.1 := fun h => hf (List.mem_append_right _ (by
    rw [smIDInitRec_of_pubs _ x T₀ l hl, h]; simp))
  have hoth : ∀ q, q ≠ p → s1.ck.t q = s1.ck.t p + 1 := by
    intro q hq
    have : q = p.other := by cases p <;> cases q <;> simp_all
    subst this
    exact hcr.symm
  refine ⟨?_, ?_, ⟨rest, ?_, ?_⟩, ⟨l, T₀, hl, hl1, fun q => ?_⟩, fun q => ?_, fun q => ?_⟩ <;>
    try dsimp only
  · rw [ht', ht']; omega
  · intro q hq; rw [ht', ht'] at hq; omega
  · rw [htop', hrest, htop]; rfl
  · intro q hq; rw [htop', ← htop]; exact hlt q hq
  · rw [hst]
    split_ifs
    · rw [hx1.2]
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨fun h => hfT h.symm, hT p⟩
    · exact hT q
  · rw [hst, ht']
    split_ifs with hqp
    · rw [hx1.1, hep]
    · rw [hep q, hoth q hqp]
  · rw [hst, ht']
    split_ifs with hqp
    · subst hqp
      rw [hx1.2, hrp, hep, hrest, htop]
      simp only [acdRPubs_cons]
      rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, le_rfl, hsq'⟩,
        acdRPubs_congr rest (s1.ck.t q) (s1.ck.t q + 1) q
          (fun r hr => by have := hlt r hr; omega) (by omega)]
    · rw [hrp q, hoth q hqp]

omit [DecidableEq W] [DecidableEq Ct] in
/-- Sending keeps the epoch counter and the received epochs. -/
theorem drIDModel_send_ep (x : ACDIDSt (G × Sk) RK Sa G W) (m : W × W)
    (y : ACDIDSt (G × Sk) RK Sa G W × Ct)
    (hy : (drIDModel decE R F D adOf).send x m = some y) : y.1.ep = x.ep ∧ y.1.rpubs = x.rpubs := by
  simp only [drIDModel, acdIDHdrSM, Option.map_eq_some_iff] at hy
  obtain ⟨z, -, rfl⟩ := hy
  exact ⟨rfl, rfl⟩

/-- **Every call of the game that is not a receipt at a stale public value keeps the
invariant.** -/
theorem drIDInv_step (ΔFS ΔPCS t : ℕ) (idealC : Bool) (idealD : ℕ → Bool)
    (s : SMSchemeSt (ACDIDSt (G × Sk) RK Sa G W) (G × ℕ) × SMIDAux W (G × ℕ) (ACDHdr G) Ct)
    (d : SMIDQuery W (ACDHdr G) Ct) (hs : DrIDInv s)
    (hb : smIDBadRecv (fun σ x T => T.1 ∉ x.rpubs.map (fun q => q.2.1) ++
      smIDInitRec (fun T : G × ℕ => [T.1]) σ) s d = false)
    (z) (hz : z ∈ (smIDOracleAt (drIDModel decE R F D adOf) ΔFS ΔPCS t idealC idealD s d).support) :
    DrIDInv z.2 := by
  rcases d with q | ⟨p, h, ad, c⟩
  · simp only [smIDOracleAt] at hz
    split_ifs at hz with hg
    · rw [PMF.mem_support_map_iff] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      cases q with
      | ratchet p =>
        simp only [smSchemeOracle] at hy
        split_ifs at hy with hc
        · simp only [PMF.support_bind, PMF.support_pure, Set.mem_iUnion,
            Set.mem_singleton_iff] at hy
          obtain ⟨r, -, rfl⟩ := hy
          exact drIDInv_ratchet s hs p hc r
        · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
          subst hy
          exact drIDInv_congr hs rfl rfl
      | recv p =>
        simp only [smSchemeOracle] at hy
        split_ifs at hy with hc
        · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
          subst hy
          have hf : s.1.ck.msg.1 ∉ (s.1.ck.st p).rpubs.map (fun q => q.2.1) ++
              smIDInitRec (fun T : G × ℕ => [T.1]) s.2 := by
            simpa [smIDBadRecv, hc] using hb
          exact drIDInv_congr (drIDInv_recv s hs p hc hf) rfl rfl
        · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
          subst hy
          exact drIDInv_congr hs rfl rfl
      | send p m =>
        simp only [smSchemeOracle] at hy
        split_ifs at hy with hc
        · cases hM : (drIDModel decE R F D adOf).toSMScheme.send (s.1.ck.st p) m with
          | none =>
            simp only [hM, PMF.support_pure, Set.mem_singleton_iff] at hy
            subst hy
            exact drIDInv_congr hs rfl rfl
          | some y' =>
            simp only [hM, PMF.support_pure, Set.mem_singleton_iff] at hy
            subst hy
            obtain ⟨h1, h2⟩ := drIDModel_send_ep _ m y' hM
            exact drIDInv_upd hs p y'.1 _ _ h1 h2 rfl
        · simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
          subst hy
          exact drIDInv_congr hs rfl rfl
      | chall p m =>
        simp only [smSchemeOracle] at hy
        by_cases hc : (!s.1.done && ckaSender (s.1.ck.t p) == p && s.1.ck.t p == t) = true
        · rw [ite_eq_left hc] at hy
          cases hM : (drIDModel decE R F D adOf).toSMScheme.send (s.1.ck.st p) m with
          | none =>
            simp only [hM, PMF.support_pure, Set.mem_singleton_iff] at hy
            subst hy
            exact drIDInv_congr hs rfl rfl
          | some y' =>
            simp only [hM] at hy
            rw [PMF.mem_support_bind_iff] at hy
            obtain ⟨c', -, hy⟩ := hy
            simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
            subst hy
            obtain ⟨h1, h2⟩ := drIDModel_send_ep _ m y' hM
            exact drIDInv_upd hs p y'.1 _ _ h1 h2 rfl
        · rw [ite_eq_right hc] at hy
          simp only [PMF.support_pure, Set.mem_singleton_iff] at hy
          subst hy
          exact drIDInv_congr hs rfl rfl
      | corrupt p =>
        simp only [smSchemeOracle, PMF.support_pure, Set.mem_singleton_iff] at hy
        subst hy
        exact drIDInv_congr hs rfl (by split <;> rfl)
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact hs
  · simp only [smIDOracleAt, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    have hp : (smIDDeliver (drIDModel decE R F D adOf) ΔFS ΔPCS idealD s p h ad c).2.2.pubs =
        s.2.pubs := by
      unfold smIDDeliver
      repeat' split
      all_goals rfl
    rcases smIDDeliver_fst_cases (drIDModel decE R F D adOf) ΔFS ΔPCS idealD s p h ad c with
      he | ⟨y, hy, he⟩
    · exact drIDInv_congr hs he hp
    · exact drIDInv_congr (drIDInv_upd hs p y.1 s.1.done s.2
        (acdIDRKey_ep F 16 32 _ _ y hy) (acdIDRKey_rpubs F 16 32 _ _ y hy) rfl) he hp

omit CG [SampleableType W] [Inhabited G] [Fintype RK] [Nonempty RK] [Fintype Sk]
  [Nonempty Sk] [SampleableType Ct] [DecidableEq W] [DecidableEq Ct] in
/-- A header that the game resolves to an epoch of `p` has the public value of a received epoch
of `p`, or the ratchet key of the public value of the initialisation, which `p` has not
received. -/
theorem drIDInv_res {s : SMSchemeSt (ACDIDSt (G × Sk) RK Sa G W) (G × ℕ) ×
    SMIDAux W (G × ℕ) (ACDHdr G) Ct} (hs : DrIDInv s) (p : CKAParty) (hd : ACDHdr G) (e : ℕ)
    (he : s.2.epochOf (ckaShadow s.1.ck) p hd.1 = some e) :
    hd.1 ∈ (s.1.ck.st p).rpubs.map Prod.snd ∨
      hd.1.1 ∉ (s.1.ck.st p).rpubs.map fun q => q.2.1 := by
  simp only [SMIDAux.epochOf, Option.map_eq_some_iff] at he
  obtain ⟨q, hq, -⟩ := he
  have hqm := List.mem_of_find?_eq_some hq
  have hqp := List.find?_some hq
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, ckaShadow_t] at hqp
  by_cases h1 : 1 ≤ q.1
  · left
    rw [hs.rpubs p]
    refine List.mem_map.2 ⟨q, ?_, hqp.1.1⟩
    simp only [acdRPubs, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
      ne_eq]
    grind
  · right
    obtain ⟨l, T₀, hl, hl1, hT⟩ := hs.init
    rw [hl] at hqm
    rcases List.mem_append.1 hqm with h | h
    · exact absurd (hl1 q h) h1
    · rw [List.mem_singleton] at h
      rw [← hqp.1.1, h]
      exact hT p

/-- **The extracted double ratchet simulates the header-aware ACD construction up to a receipt
at a stale public value.** Under `DrHom` with the header encoding `drEncH encG`, decoders of the
group elements, ciphertexts and plaintexts, and 32-byte encodings of the group elements, the
scheme `drExtractedIDSM` simulates `drIDModel` along `DrIDRel`, with message keys related by
their encoding, public values, ciphertexts and headers unchanged, corruption answers encoded by
`drEncIDLeak` and initial states by `drEncIDInit`, at every receipt of a public value `(T, PN)`
whose `T` the receiver has not received before and which is not the ratchet key of the public
value of the initialisation, with the invariant `DrIDInv`. -/
theorem drExtracted_simUpTo (hG : Function.LeftInverse decG encG) (hB : ∀ T, Bytes32 (encG T))
    (hC : Function.LeftInverse decC encC) (hP : Function.LeftInverse decPt encPt)
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD (drEncH encG)) :
    (drExtractedIDSM Dp RK ptLen encR encG decG encSk decE encPt decPt encC decC encAD
      adOf).SimUpTo (drIDModel decE R F D adOf) (DrIDRel F encR encG encSk encS encW)
      (fun k' k => k' = encW k) id (Equiv.refl Ct) (drEncIDLeak F encR encG encSk encS encW)
      (drEncIDInit encR encG encSk) (Equiv.refl (ACDHdr G))
      (fun σ x T => T.1 ∉ x.rpubs.map (fun q => q.2.1) ++
        smIDInitRec (fun T : G × ℕ => [T.1]) σ) DrIDInv where
  init := by
    simp only [drExtractedIDSM, drIDModel, acdIDHdrSM, acdIDHdrBase, acdSMAD, dhCKAOf,
      SPComp.bind_assoc, SPComp.pure_bind]
    rfl
  init_rel i hi := by
    simp only [drIDModel, acdIDHdrSM, acdIDHdrBase, acdSMAD, dhCKAOf, SPComp.bind_assoc,
      SPComp.pure_bind] at hi
    obtain ⟨x₀, hi⟩ := UCTransparent.isOutcome_bind_sample_iff.1 hi
    obtain ⟨rk, hi⟩ := UCTransparent.isOutcome_bind_sample_iff.1 hi
    obtain rfl := UCTransparent.isOutcome_pure hi
    exact ⟨drIDRel_init rk x₀ _, drIDRel_init rk x₀ _⟩
  ratchet _ _ x' r _ hx := drID_ratchet Dp h x' _ r hx
  recv _ _ x' T _ hx hf := drID_recv Dp h hG.injective x' _ T hx
    fun hm => hf (List.mem_append_left _ hm)
  send _ _ x' m _ hx := drID_send Dp hC h x' _ m hx
  expose _ _ x' _ hx := drID_expose Dp x' _ hx
  idealCt := by
    simp only [drExtractedIDSM, drIDModel, acdIDHdrSM, acdIDHdrBase, acdSMAD, Equiv.coe_refl,
      PMF.map_id]
  hdr _ _ x' _ hx := drID_hdr Dp (R := R) (D := D) hG x' _ hx
  hdrPub _ _ := Iff.rfl
  hdrPos _ := rfl
  rkey s p x' hd e hI hx he := drID_rkey Dp hB hG.injective h x' _ hd hx
    (drIDInv_res hI p hd e he)
  decrypt k' k hd ad c hk := by
    subst hk
    exact drID_decrypt Dp hP h k hd ad c
  inv_init i hi := by
    simp only [drIDModel, acdIDHdrSM, acdIDHdrBase, acdSMAD, dhCKAOf, SPComp.bind_assoc,
      SPComp.pure_bind] at hi
    obtain ⟨x₀, hi⟩ := UCTransparent.isOutcome_bind_sample_iff.1 hi
    obtain ⟨rk, hi⟩ := UCTransparent.isOutcome_bind_sample_iff.1 hi
    obtain rfl := UCTransparent.isOutcome_pure hi
    refine ⟨by simp [SMSchemeSt.init, CKAGameSt.init], fun p hp => ?_, ⟨[], ?_, by simp⟩,
      ⟨[], (CG.pow (decE x₀), 0), ?_, by simp, fun p => ?_⟩, fun p => ?_, fun p => ?_⟩
    · cases p <;> simp [SMSchemeSt.init, CKAGameSt.init] at hp
    · simp [SMSchemeSt.init, CKAGameSt.init, SMIDAux.init]
    · simp [SMIDAux.init]
    · cases p <;> simp [SMSchemeSt.init, CKAGameSt.init]
    · cases p <;> simp [SMSchemeSt.init, CKAGameSt.init]
    · cases p <;> simp [SMSchemeSt.init, CKAGameSt.init, SMIDAux.init, acdRPubs]
  inv_step ΔFS ΔPCS t idealC idealD s d hI hb z hz :=
    drIDInv_step ΔFS ΔPCS t idealC idealD s d hI hb z hz

open scoped ENNReal in
/-- **Immediate decryption of the extracted double ratchet.** Under the hypotheses of
`drExtracted_simUpTo`, for a Diffie–Hellman CKA whose public values are unpredictable with `δ`
and an adversary `A` with at most `N` queries, the advantage of `A` in the game with immediate
decryption over the extracted ratchet is at most the integrity advantage of the transported
adversary `A'` over the header-aware ACD construction, the corruption advantage of the
reduction `smIDRedG` at `A'` over the ACD construction with headers, and `2 N (N + 1) δ` for a
receipt at a public value whose ratchet key the receiver has received before or is that of the
public value of the initialisation. -/
theorem drExtracted_idAdvantage_le (hG : Function.LeftInverse decG encG)
    (hB : ∀ T, Bytes32 (encG T)) (hC : Function.LeftInverse decC encC)
    (hP : Function.LeftInverse decPt encPt)
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD (drEncH encG))
    {δ : ℝ≥0∞} (hδ : CKAMsgUnpredictable (dhCKAOf G decE) δ) (ΔFS ΔPCS : ℕ)
    (A : SMIDAdv (G × ℕ) W (ACDHdr G) Ct
      (DrLeak × Int × Int × Int × Set (Array Int × Int × Array Int) × List (G × ℕ)))
    {N : ℕ} (hA : ∀ t pub, (A.play t pub).IsQueryBound N) :
    (drExtractedIDSM Dp RK ptLen encR encG decG encSk decE encPt decPt encC decC encAD
        adOf).idAdvantage ΔFS ΔPCS A ≤
      (drIDModel decE R F D adOf).intAdvantage ΔFS ΔPCS
          (A.comap id (Equiv.refl Ct) (drEncIDLeak F encR encG encSk encS encW)
            (Equiv.refl (ACDHdr G))) +
        (acdHdrSM (dhCKAOf G decE) R F D (drHdrAD adOf)).corruptAdvantage ΔFS ΔPCS
          (smIDRedG (drIDModel decE R F D adOf)
            (acdIDViewG (Sc := G × Sk) (RK := RK) (Ct := Ct) F 16 32 id SMHdrSt.base) ΔFS ΔPCS
            (A.comap id (Equiv.refl Ct) (drEncIDLeak F encR encG encSk encS encW)
              (Equiv.refl (ACDHdr G)))) +
        2 * N * (N + 1) * δ := by
  have h1 := (drExtracted_simUpTo Dp (adOf := adOf) hG hB hC hP h).idAdvantage_le ΔFS ΔPCS A
  have h2 := acdIDHdrSM_idAdvantage_le (dhCKAOf G decE) R F D (drHdrAD adOf) 16 32 ΔFS ΔPCS
    (A.comap id (Equiv.refl Ct) (drEncIDLeak F encR encG encSk encS encW)
      (Equiv.refl (ACDHdr G)))
  have hA' : ∀ t pub, ((A.comap id (Equiv.refl Ct) (drEncIDLeak F encR encG encSk encS encW)
      (Equiv.refl (ACDHdr G))).play t pub).IsQueryBound N := fun t pub =>
    OracleAdv.isQueryBound_mapQueryAnswer _ _ (hA t _)
  let st : Sk → RK → ACDIDSt (G × Sk) RK Sa G W := fun x₀ rk =>
    ⟨⟨(CG.pow (decE x₀), x₀), rk, none, none⟩, (CG.pow (decE x₀), 0), 0, 0, 0, 0, [], []⟩
  let μ : PMF ((G × ℕ) × ACDIDSt (G × Sk) RK Sa G W × ACDIDSt (G × Sk) RK Sa G W) :=
    (PMF.uniformFintype Sk).bind fun x₀ => (PMF.uniformFintype RK).map fun rk =>
      ((CG.pow (decE x₀), 0), st x₀ rk, st x₀ rk)
  have hinit : (drIDModel decE R F D adOf).init = liftPMF μ := by
    simp only [drIDModel, acdIDHdrSM, acdIDHdrBase, acdSMAD, dhCKAOf, sample_eq_liftPMF,
      liftPMF_bind_pure, liftPMF_bind_liftPMF]
    simp only [μ, st, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    rfl
  have hμ : ∀ i ∈ μ.support, (i.2.1.rpubs.map fun q => q.2.1) = [] ∧
      (i.2.2.rpubs.map fun q => q.2.1) = [] := by
    intro i hi
    simp only [μ, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hi
    obtain ⟨x₀, -, rk, -, rfl⟩ := hi
    exact ⟨rfl, rfl⟩
  have hb := fun b => smIDBadRecvGame_le_init_once
    (acdIDHdrSM_recordsRecv (dhCKAOf G decE) R F D (drHdrAD adOf) id
      (ACDIDSt.recvSkipOk 16 32) 16 32) (dhCKAOf G decE) (fun x => x.base.ck) hδ
    (fun _ _ => rfl) (fun T : G × ℕ => [T.1]) (k := 1) (fun _ => le_rfl) μ hinit hμ ΔFS ΔPCS b
    (A.comap id (Equiv.refl Ct) (drEncIDLeak F encR encG encSk encS encW)
      (Equiv.refl (ACDHdr G))) hA'
  calc _ ≤ _ := h1
    _ ≤ _ := add_le_add (add_le_add h2 (hb true)) (hb false)
    _ = _ := by push_cast; ring

open scoped ENNReal in
/-- **Immediate decryption of the extracted double ratchet from the primitives.** Under the
hypotheses of `drExtracted_idAdvantage_le`, an injective encoding `adOf` of the plaintexts'
associated data, a sampler certificate `c` of the image of the uniform key under `decE` against
the uniform exponent, `2 ≤ ΔFS` and `2 ≤ ΔPCS`, the advantage of an adversary `A` with at most
`N` queries in the game with immediate decryption over the extracted ratchet is at most: the
sum over the epochs `k < N` of the DDH advantage of `ckaCorruptDDHRedOf decE ΔFS ΔPCS` at
`acdIDHdrCKARed` plus `4 c.δ`, the PRF-PRNG advantage of `acdIDHdrRootRed` and the
forward-secure AEAD integrity advantage of `acdIDHdrFSRed`, at the transported adversary `A'`;
the DDH advantages of `ckaCorruptDDHRedOf decE ΔFS ΔPCS` plus `4 c.δ` in place of the CKA terms,
and the PRF-PRNG, PRG and AEAD advantages, of the reductions of
`acdHdrSM_corruptAdvantage_le_prim` at the reduction `smIDRedG` of `A'`; and
`2 N (N + 1) δ`. -/
theorem drExtracted_idAdvantage_le_prim [Fintype Sa] [Nonempty Sa] [DecidableEq RK]
    [DecidableEq A]
    (hG : Function.LeftInverse decG encG)
    (hB : ∀ T, Bytes32 (encG T)) (hC : Function.LeftInverse decC encC)
    (hP : Function.LeftInverse decPt encPt)
    (h : DrHom Dp G R F D ptLen encR encG encSk decE encS encW encPt encC encAD (drEncH encG))
    (hAD : Function.Injective adOf)
    {δ : ℝ≥0∞} (hδ : CKAMsgUnpredictable (dhCKAOf G decE) δ) (c : SamplerCert CG.Exp)
    (hμ : c.μ = (SDistr.uniform Sk).bind fun x => SDistr.pure (decE x))
    (hν : c.ν = SDistr.uniform CG.Exp) (ΔFS ΔPCS : ℕ)
    (hFS : 2 ≤ ΔFS) (hPCS : 2 ≤ ΔPCS)
    (A : SMIDAdv (G × ℕ) W (ACDHdr G) Ct
      (DrLeak × Int × Int × Int × Set (Array Int × Int × Array Int) × List (G × ℕ)))
    {N : ℕ} (hA : ∀ t pub, (A.play t pub).IsQueryBound N) :
    (drExtractedIDSM Dp RK ptLen encR encG decG encSk decE encPt decPt encC decC encAD
        adOf).idAdvantage ΔFS ΔPCS A ≤
      (∑ k ∈ Finset.range N,
        (DDH_Advantage G (ckaCorruptDDHRedOf (G := G) decE ΔFS ΔPCS
            (acdIDHdrCKARed R F D (drHdrAD adOf) id (ACDIDSt.recvSkipOk 16 32) 16 32 ΔFS ΔPCS k
              (A.comap id (Equiv.refl Ct) (drEncIDLeak F encR encG encSk encS encW)
                (Equiv.refl (ACDHdr G))))) + 4 * c.δ +
          PRFPRNG_Advantage R
            (acdIDHdrRootRed (dhCKAOf G decE) R F D (drHdrAD adOf) id
              (ACDIDSt.recvSkipOk 16 32) 16 32 ΔFS ΔPCS k (dhInitPOf G decE)
              (A.comap id (Equiv.refl Ct) (drEncIDLeak F encR encG encSk encS encW)
                (Equiv.refl (ACDHdr G)))) +
          FSAEAD_Int_Advantage F D
            (acdIDHdrFSRed (dhCKAOf G decE) R F D (drHdrAD adOf) id
              (ACDIDSt.recvSkipOk 16 32) 16 32 ΔFS ΔPCS k (dhInitPOf G decE)
              (A.comap id (Equiv.refl Ct) (drEncIDLeak F encR encG encSk encS encW)
                (Equiv.refl (ACDHdr G)))))) +
        (∑ b : Bool, (DDH_Advantage G (ckaCorruptDDHRedOf (G := G) decE ΔFS ΔPCS
            (smcCKARed R F D b ((smIDRedG (drIDModel decE R F D adOf)
              (acdIDViewG (Sc := G × Sk) (RK := RK) (Ct := Ct) F 16 32 id SMHdrSt.base) ΔFS ΔPCS
              (A.comap id (Equiv.refl Ct) (drEncIDLeak F encR encG encSk encS encW)
                (Equiv.refl (ACDHdr G)))).toHdr (drHdrAD adOf)))) + 4 * c.δ) +
          ∑ b : Bool, PRFPRNG_Advantage R (smcRootRed (dhCKAOf G decE) R F D ΔFS ΔPCS b
            (dhInitPOf G decE) ((smIDRedG (drIDModel decE R F D adOf)
              (acdIDViewG (Sc := G × Sk) (RK := RK) (Ct := Ct) F 16 32 id SMHdrSt.base) ΔFS ΔPCS
              (A.comap id (Equiv.refl Ct) (drEncIDLeak F encR encG encSk encS encW)
                (Equiv.refl (ACDHdr G)))).toHdr (drHdrAD adOf))) +
          (∑ i ∈ Finset.range N, PRG_Advantage F (fsCorrPRGRed F D false i
              (smcFSRed (dhCKAOf G decE) R F D ΔFS ΔPCS (dhInitPOf G decE)
                ((smIDRedG (drIDModel decE R F D adOf)
                  (acdIDViewG (Sc := G × Sk) (RK := RK) (Ct := Ct) F 16 32 id SMHdrSt.base)
                  ΔFS ΔPCS (A.comap id (Equiv.refl Ct)
                    (drEncIDLeak F encR encG encSk encS encW)
                    (Equiv.refl (ACDHdr G)))).toHdr (drHdrAD adOf)))) +
            ∑ i ∈ Finset.range N, PRG_Advantage F (fsCorrPRGRed F D true i
              (smcFSRed (dhCKAOf G decE) R F D ΔFS ΔPCS (dhInitPOf G decE)
                ((smIDRedG (drIDModel decE R F D adOf)
                  (acdIDViewG (Sc := G × Sk) (RK := RK) (Ct := Ct) F 16 32 id SMHdrSt.base)
                  ΔFS ΔPCS (A.comap id (Equiv.refl Ct)
                    (drEncIDLeak F encR encG encSk encS encW)
                    (Equiv.refl (ACDHdr G)))).toHdr (drHdrAD adOf)))) +
            AEAD_CCA_Advantage D (fsCorrAEADRed F D
              (smcFSRed (dhCKAOf G decE) R F D ΔFS ΔPCS (dhInitPOf G decE)
                ((smIDRedG (drIDModel decE R F D adOf)
                  (acdIDViewG (Sc := G × Sk) (RK := RK) (Ct := Ct) F 16 32 id SMHdrSt.base)
                  ΔFS ΔPCS (A.comap id (Equiv.refl Ct)
                    (drEncIDLeak F encR encG encSk encS encW)
                    (Equiv.refl (ACDHdr G)))).toHdr (drHdrAD adOf)))))) +
        2 * N * (N + 1) * δ := by
  have hA' : ∀ t pub, ((A.comap id (Equiv.refl Ct) (drEncIDLeak F encR encG encSk encS encW)
      (Equiv.refl (ACDHdr G))).play t pub).IsQueryBound N := fun t pub =>
    OracleAdv.isQueryBound_mapQueryAnswer _ _ (hA t _)
  have hinj : ∀ (a : W) (hd : ACDHdr G) (a' : W) (hd' : ACDHdr G),
      drHdrAD adOf a hd = drHdrAD adOf a' hd' → a = a' ∧ hd = hd' := by
    intro a hd a' hd' e
    simp only [drHdrAD, Prod.mk.injEq] at e
    exact ⟨hAD e.1, e.2⟩
  have hF : ∀ (k : ℕ) (sa : Sa) (x : ACDIDSt Unit Unit Sa G W) (n : ℕ),
      ACDIDSt.recvSkipOk 16 32 (acdIDFixSt F k sa x) n = ACDIDSt.recvSkipOk 16 32 x n := by
    intro k sa x n
    simp only [ACDIDSt.recvSkipOk, acdIDFixSt, List.length_map]
  have hint := acdIDHdrSM_intAdvantage_le (dhCKAOf G decE) (dhCKAOfCoins_sound G decE)
    (dhCKAOf_correct G decE) (dhInitPOf G decE) (dhCKAOf_init_eq G decE) (dhInitPOf_rel G decE)
    R F D (drHdrAD adOf) hinj id (ACDIDSt.recvSkipOk 16 32) (ACDIDSt.recvSkipOk 16 32)
    (fun _ _ => rfl) hF 16 32 hFS (one_le_two.trans hPCS) N _ hA'
  have himpl : ∀ s d, (smIDImplG (drIDModel decE R F D adOf)
      (acdIDViewG (Sc := G × Sk) (RK := RK) (Ct := Ct) F 16 32 id (SMHdrSt.base (Msg := G)))
      ΔFS ΔPCS s d).IsQueryBound 1 := by
    intro s d
    cases d <;> query_bound [smIDImplG]
  have hred : ∀ t T, ((smIDRedG (drIDModel decE R F D adOf)
      (acdIDViewG (Sc := G × Sk) (RK := RK) (Ct := Ct) F 16 32 id (SMHdrSt.base (Msg := G)))
      ΔFS ΔPCS
      (A.comap id (Equiv.refl Ct) (drEncIDLeak F encR encG encSk encS encW)
        (Equiv.refl (ACDHdr G)))).play t T).IsQueryBound N := by
    intro t T
    simp only [smIDRedG]
    simpa using OracleAdv.isQueryBound_bind (n := 0) (f := fun x => OracleAdv.ret x.1)
      (OracleAdv.isQueryBound_simulate _ (fun _ => 1) himpl (hA' t _).isQueryBoundBy_one _)
      (fun _ => trivial)
  have hcor := acdHdrSM_corruptAdvantage_le_prim (dhCKAOf G decE) (dhCKAOfCoins_sound G decE)
    (dhCKAOf_correct G decE) (dhInitPOf G decE) (dhCKAOf_init_eq G decE) (dhInitPOf_rel G decE)
    R F D (drHdrAD adOf) hFS (one_le_two.trans hPCS) _ N hred
  have hk := fun A' => dhCKAOf_corrupt_advantage_le decE c hμ hν hFS hPCS A'
  refine (drExtracted_idAdvantage_le Dp hG hB hC hP h hδ ΔFS ΔPCS A hA).trans
    (add_le_add (add_le_add (hint.trans ?_) (hcor.trans ?_)) le_rfl)
  · exact Finset.sum_le_sum fun k _ => add_le_add (add_le_add (hk _) le_rfl) le_rfl
  · exact add_le_add (add_le_add (Finset.sum_le_sum fun b _ => hk _) le_rfl) le_rfl

end Bound

end CatCrypt.Crypto.Signal.DoubleRatchet.ExtractedID
