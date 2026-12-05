/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.HandleProbe
public import CatCryptCore.Crypto.HandleContract

/-!
# Bertie's key-schedule functions under the extraction contract

The key interface of Bertie's key schedule (`BQ`, answers `BA`) has queries for the public
constants written into the store, for the extract and expand steps `XTR` and `XPD` at level `0`,
for the derivation of a finished key and of a record key and IV from a handle, and for the
encryption and decryption of a record payload under the record key of a handle. Its provider step
`step` on the store `TLSkeyscheduler_T` is the extracted code of each query.

The extracted functions that keep their results in the store are runs of programs over this
interface (`Threaded`): `derive_rms`, `derive_app_handles`, `derive_hk_handles`. The functions
that take key bytes out of the store meet the contract with a local state (`ThreadedVia`): the
operation keeps the key value, its program keeps the handles it was derived from, and the relation
`KeyAt f` says that the key value is the derivation `f` at those handles in the current store.
These are `derive_finished_key`, `derive_aead_key_iv`, `derive_hk_ms`, `derive_app_keys`, and
`encrypt_record_payload`, `decrypt_record_payload` at the record key of the local state (the
nonce `derive_iv_ctr` is computed inside the record queries).

## Main definitions

* `BQ`, `BAns`, `BA`, `step` — the key interface and the provider step of the extraction
* `KeyAt`, `readOp`, `readProg` — the local-state form of a function that reads a key value
* `encOp`, `decOp` — the record layer with the record key in the local state

## Main results

* `derive_rms_threaded`, `derive_app_handles_threaded`, `derive_hk_handles_threaded`
* `threadedVia_read` — a read function whose program has its success pattern meets `ThreadedVia`
* `derive_finished_key_threadedVia`, `derive_aead_key_iv_threadedVia`,
  `derive_hk_ms_threadedVia`, `derive_app_keys_threadedVia`
* `encrypt_record_threadedVia`, `decrypt_record_threadedVia`
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option linter.concreteInstances false

open Bertie

namespace CatCrypt.Crypto.TLS.Bertie.HandleThread

open CatCrypt.Crypto.HandleContract

/-! ## The key interface -/

/-- The public constants that Bertie writes into the store. -/
inductive PubC where
  /-- The zero salt (`zero_salt`). -/
  | zeroSalt
  /-- The all-zero PSK (`no_psk`). -/
  | noPsk
  /-- The zero input key material (`zero_ikm`). -/
  | zeroIkm

/-- The record key and IV of a handle: hash algorithm, AEAD algorithm, handle. -/
abbrev KivIdx : Type := HashAlgorithm × AeadAlgorithm × Handle_T

/-- Queries of Bertie's key interface. -/
inductive BQ where
  /-- Write a public constant and answer its handle. -/
  | pub (c : PubC) (ha : HashAlgorithm)
  /-- The extract step `XTR` at level `0`. -/
  | xtr (n : TLSnames) (h₁ h₂ : Handle_T)
  /-- The expand step `XPD` at level `0` with a transcript argument. -/
  | xpd (n : TLSnames) (p : Handle_T) (args : Bytes_T)
  /-- Derive the finished key of a handle; the key stays in the provider. -/
  | fk (ha : HashAlgorithm) (h : Handle_T)
  /-- Derive the record key and IV of a handle; they stay in the provider. -/
  | kiv (j : KivIdx)
  /-- Encrypt a record payload under the record key of a handle. -/
  | enc (j : KivIdx) (n : Int) (ct : ContentType) (payload : Bytes_T) (pad : Int)
  /-- Decrypt a record under the record key of a handle. -/
  | dec (j : KivIdx) (n : Int) (c : Bytes_T)

/-- Successful answers of Bertie's key interface; none of them holds a key value. -/
inductive BAns where
  /-- A handle. -/
  | handle (h : Handle_T)
  /-- A derivation succeeded. -/
  | done
  /-- A protected record. -/
  | record (b : Bytes_T)
  /-- A decrypted record: content type and payload. -/
  | plain (ct : ContentType) (b : Bytes_T)

/-- Answers of Bertie's key interface. -/
abbrev BA : Type := Except Int BAns

variable [BertieDeps]

/-- The write of a public constant into the store. -/
def pubStep : PubC → HashAlgorithm → TLSkeyscheduler_T → Handle_T × TLSkeyscheduler_T
  | .zeroSalt, ha, m => zero_salt m ha
  | .noPsk, ha, m => no_psk m ha
  | .zeroIkm, ha, m => zero_ikm m ha

/-- The record key and IV of a handle, read from the store. -/
def kivOf (j : KivIdx) (m : TLSkeyscheduler_T) : Except Int ((Bytes_T × AeadAlgorithm) × Bytes_T) :=
  derive_aead_key_iv j.1 j.2.1 j.2.2 m

/-- **The provider step of the extraction**: each query is answered by the extracted code. -/
def step (m : TLSkeyscheduler_T) : BQ → BA × TLSkeyscheduler_T
  | .pub c ha => (.ok (.handle (pubStep c ha m).1), (pubStep c ha m).2)
  | .xtr n h₁ h₂ => ((XTR m 0 n h₁ h₂).1.map .handle, (XTR m 0 n h₁ h₂).2)
  | .xpd n p args => ((XPD m n 0 p true args).1.map .handle, (XPD m n 0 p true args).2)
  | .fk ha h => ((derive_finished_key ha h m).map fun _ => .done, m)
  | .kiv j => ((kivOf j m).map fun _ => .done, m)
  | .enc j n ct payload pad =>
    (match kivOf j m with
      | .ok kiv => (encrypt_record_payload kiv n ct payload pad).map .record
      | .error c => .error c, m)
  | .dec j n c =>
    (match kivOf j m with
      | .ok kiv => (decrypt_record_payload kiv n c).map fun r => .plain r.1 r.2
      | .error c => .error c, m)

/-- The queries of the key-schedule steps: public constants, extract, expand. -/
def KSQuery : BQ → Prop
  | .pub .. | .xtr .. | .xpd .. => True
  | _ => False

/-- The queries that read a key value inside the provider. -/
def ReadQuery : BQ → Prop
  | .fk .. | .kiv .. => True
  | _ => False

/-! ## Decoding answers -/

/-- The handle of an answer. -/
def asHandle : BA → Except Int Handle_T
  | .ok (.handle h) => .ok h
  | .ok _ => .error INCORRECT_STATE
  | .error r => .error r

/-- The success of an answer. -/
def asUnit (a : BA) : Except Int Unit := a.map fun _ => ()

/-- The protected record of an answer. -/
def asBytes : BA → Except Int Bytes_T
  | .ok (.record b) => .ok b
  | .ok _ => .error INCORRECT_STATE
  | .error r => .error r

/-- The decrypted record of an answer. -/
def asPlain : BA → Except Int (ContentType × Bytes_T)
  | .ok (.plain ct b) => .ok (ct, b)
  | .ok _ => .error INCORRECT_STATE
  | .error r => .error r

omit [BertieDeps] in
/-- The handle of a handle answer is the handle. -/
theorem asHandle_map (x : Except Int Handle_T) : asHandle (x.map .handle) = x := by
  cases x <;> rfl

omit [BertieDeps] in
/-- Unfolding lemma of `asHandle` at a successful handle answer. -/
theorem asHandle_handle (h : Handle_T) : asHandle (.ok (.handle h)) = .ok h := rfl

omit [BertieDeps] in
/-- The success of a derivation answer is the success of the derivation. -/
theorem asUnit_map {V : Type} (x : Except Int V) :
    asUnit (x.map fun _ => .done) = x.map fun _ => () := by
  cases x <;> rfl

omit [BertieDeps] in
/-- The protected record of a record answer is the record. -/
theorem asBytes_map (x : Except Int Bytes_T) : asBytes (x.map .record) = x := by
  cases x <;> rfl

omit [BertieDeps] in
/-- The decrypted record of a decryption answer is the decryption. -/
theorem asPlain_map (x : Except Int (ContentType × Bytes_T)) :
    asPlain (x.map fun r => .plain r.1 r.2) = x := by
  cases x <;> rfl

/-- Continue with the handle of an answer, or stop with its error. -/
def withH {β : Type} (a : BA) (k : Handle_T → KProg BQ BA (Except Int β)) :
    KProg BQ BA (Except Int β) :=
  match asHandle a with
  | .ok h => k h
  | .error r => .ret (.error r)

/-- Continue after a successful answer, or stop with its error. -/
def withU {β : Type} (a : BA) (k : KProg BQ BA (Except Int β)) : KProg BQ BA (Except Int β) :=
  match a with
  | .ok _ => k
  | .error r => .ret (.error r)

omit [BertieDeps] in
/-- `withH a k` asks the queries of `k` only. -/
theorem all_withH {β : Type} {G : BQ → Prop} (a : BA) (k : Handle_T → KProg BQ BA (Except Int β))
    (h : ∀ x, (k x).All G) : (withH a k).All G := by
  unfold withH
  split <;> grind [KProg.All]

omit [BertieDeps] in
/-- `withU a k` asks the queries of `k` only. -/
theorem all_withU {β : Type} {G : BQ → Prop} (a : BA) (k : KProg BQ BA (Except Int β))
    (h : k.All G) : (withU a k).All G := by
  unfold withU
  split <;> grind [KProg.All]

/-! ## Functions that keep their results in the store -/

/-- The program of `derive_rms`. -/
def rmsK (i : HashAlgorithm × Handle_T × Bytes_T) : KProg BQ BA (Except Int Handle_T) :=
  .query (.xpd .RM i.2.1 i.2.2) fun a => .ret (asHandle a)

/-- **`derive_rms` under the contract.** -/
def derive_rms_threaded (G : BQ → Prop) (hG : ∀ q, KSQuery q → G q) :
    Threaded step G
      (fun (i : HashAlgorithm × Handle_T × Bytes_T) m => derive_rms i.1 i.2.1 i.2.2 m) where
  prog := rmsK
  eq i m := by simp only [derive_rms, rmsK, KProg.run, step, asHandle_map]
  guard i := ⟨hG _ trivial, fun _ => trivial⟩

/-- The program of `derive_app_handles`. -/
def appK (i : HashAlgorithm × Handle_T × Bytes_T) :
    KProg BQ BA (Except Int (Handle_T × Handle_T × Handle_T)) :=
  .query (.xpd .CAT i.2.1 i.2.2) fun a1 => withH a1 fun c =>
  .query (.xpd .SAT i.2.1 i.2.2) fun a2 => withH a2 fun s =>
  .query (.xpd .EAM i.2.1 i.2.2) fun a3 => withH a3 fun x =>
  .ret (.ok (c, s, x))

/-- **`derive_app_handles` under the contract.** -/
def derive_app_handles_threaded (G : BQ → Prop) (hG : ∀ q, KSQuery q → G q) :
    Threaded step G
      (fun (i : HashAlgorithm × Handle_T × Bytes_T) m => derive_app_handles i.1 i.2.1 i.2.2 m) where
  prog := appK
  eq i m := by
    simp only [derive_app_handles, appK, KProg.run, step, withH, asHandle_map]
    repeat' (split <;> rename_i h <;> simp only [h, KProg.run, step, asHandle_map])
  guard i := ⟨hG _ trivial, fun _ => all_withH _ _ fun _ => ⟨hG _ trivial, fun _ =>
    all_withH _ _ fun _ => ⟨hG _ trivial, fun _ => all_withH _ _ fun _ => trivial⟩⟩⟩

/-- The PSK handle of `derive_hk_handles`: the given one, or the all-zero PSK written into the
store. -/
def withPsk {β : Type} (ha : HashAlgorithm) (psko : Option Handle_T)
    (k : Handle_T → KProg BQ BA (Except Int β)) : KProg BQ BA (Except Int β) :=
  match psko with
  | some h => k (Hax.clone h)
  | none => .query (.pub .noPsk ha) fun a => withH a k

/-- The program of `derive_hk_handles`. -/
def hkK (i : HashAlgorithm × Handle_T × Option Handle_T × Bytes_T) :
    KProg BQ BA (Except Int (Handle_T × Handle_T × Handle_T)) :=
  withPsk i.1 i.2.2.1 fun psk =>
  .query (.pub .zeroSalt i.1) fun a0 => withH a0 fun zs =>
  .query (.xtr .ES psk zs) fun a1 => withH a1 fun es =>
  match hash_empty i.1 with
  | .ok de =>
    .query (.xpd .ESalt es de) fun a2 => withH a2 fun ds =>
    .query (.xtr .HS i.2.1 ds) fun a3 => withH a3 fun hs =>
    .query (.xpd .CHT hs i.2.2.2) fun a4 => withH a4 fun ch =>
    .query (.xpd .SHT hs i.2.2.2) fun a5 => withH a5 fun sh =>
    .query (.xpd .HSalt hs de) fun a6 => withH a6 fun ms' =>
    .query (.pub .zeroIkm i.1) fun a7 => withH a7 fun zi =>
    .query (.xtr .AS zi ms') fun a8 => withH a8 fun ms =>
    .ret (.ok (ch, sh, ms))
  | .error r => .ret (.error r)

/-- **`derive_hk_handles` under the contract.** -/
def derive_hk_handles_threaded (G : BQ → Prop) (hG : ∀ q, KSQuery q → G q) :
    Threaded step G
      (fun (i : HashAlgorithm × Handle_T × Option Handle_T × Bytes_T) m =>
        derive_hk_handles i.1 i.2.1 i.2.2.1 i.2.2.2 m) where
  prog := hkK
  eq i m := by
    obtain ⟨ha, ss, psko, tx⟩ := i
    cases psko <;>
      simp only [derive_hk_handles, hkK, withPsk, KProg.run, step, withH, asHandle_handle,
        pubStep]
    all_goals repeat' (split <;> rename_i h <;>
      simp only [h, KProg.run, step, asHandle_map, asHandle_handle, pubStep])
  guard i := by
    obtain ⟨ha, ss, psko, tx⟩ := i
    unfold hkK withPsk
    cases psko <;>
      (repeat' (first | refine ⟨hG _ trivial, fun _ => ?_⟩ | (apply all_withH; intro _) | split))
      <;> trivial

/-! ## Functions that take key values out of the store -/

section Read

variable {J V : Type}

/-- The local states of an operation and of its program agree with the store `m`: either both
are empty, or the key value of the operation is the derivation `f` at the index of the program. -/
def KeyAt (f : J → TLSkeyscheduler_T → Except Int V) (m : TLSkeyscheduler_T) :
    Option V → Option J → Prop
  | none, none => True
  | some v, some j => f j m = .ok v
  | _, _ => False

/-- A function that reads a key value from the store, with the value kept in the local state and
its success as the output. -/
def readOp (f : J → TLSkeyscheduler_T → Except Int V) (j : J) (l : Option V)
    (m : TLSkeyscheduler_T) : (Except Int Unit × Option V) × TLSkeyscheduler_T :=
  match f j m with
  | .ok v => ((.ok (), some v), m)
  | .error c => ((.error c, l), m)

/-- The result of a program, mapped. -/
def kmap {Q A β γ : Type} (g : β → γ) : KProg Q A β → KProg Q A γ
  | .ret b => .ret (g b)
  | .query q k => .query q fun a => kmap g (k a)

omit [BertieDeps] in
/-- The run of a mapped program is the mapped run. -/
theorem run_kmap {Q A S β γ : Type} (st : S → Q → A × S) (g : β → γ) (p : KProg Q A β)
    (s : S) : (kmap g p).run st s = (g (p.run st s).1, (p.run st s).2) := by
  induction p generalizing s with
  | ret b => rfl
  | query q k ih => exact ih _ _

omit [BertieDeps] in
/-- A mapped program asks the queries of the program. -/
theorem all_kmap {Q A β γ : Type} {G : Q → Prop} (g : β → γ) (p : KProg Q A β) (h : p.All G) :
    (kmap g p).All G := by
  induction p with
  | ret b => trivial
  | query q k ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩

/-- The program of a read function: the program of its success, with the index kept as the
local state on success. -/
def readProg (p : J → KProg BQ BA (Except Int Unit)) (j : J) (l : Option J) :
    KProg BQ BA (Except Int Unit × Option J) :=
  kmap (fun r => match r with
    | .ok _ => (.ok (), some j)
    | .error c => (.error c, l)) (p j)

/-- **A read function under the contract with local state.** If the program `p j` has the success
of `f j` as output and leaves the store, then `readOp f` meets `ThreadedVia` along `KeyAt f`. -/
def threadedVia_read (G : BQ → Prop) (f : J → TLSkeyscheduler_T → Except Int V)
    (p : J → KProg BQ BA (Except Int Unit))
    (hp : ∀ j m, (p j).run step m = ((f j m).map fun _ => (), m))
    (hg : ∀ j, (p j).All G) :
    ThreadedVia step G (KeyAt f) (readOp f) where
  prog := readProg p
  guard j _ := all_kmap _ _ (hg j)
  sim j l₁ l₂ m hT := by
    simp only [readOp, readProg, run_kmap, hp]
    cases h : f j m <;> simp_all [KeyAt, Except.map]

/-- The finished key of a handle. -/
def fkOf (j : HashAlgorithm × Handle_T) (m : TLSkeyscheduler_T) : Except Int Bytes_T :=
  derive_finished_key j.1 j.2 m

/-- **`derive_finished_key` under the contract with local state.** -/
def derive_finished_key_threadedVia (G : BQ → Prop) (hG : ∀ q, ReadQuery q → G q) :
    ThreadedVia step G (KeyAt fkOf) (readOp fkOf) :=
  threadedVia_read G fkOf (fun j => .query (.fk j.1 j.2) fun a => .ret (asUnit a))
    (fun j m => by simp only [KProg.run, step, asUnit_map, fkOf])
    (fun _ => ⟨hG _ trivial, fun _ => trivial⟩)

/-- **`derive_aead_key_iv` under the contract with local state.** -/
def derive_aead_key_iv_threadedVia (G : BQ → Prop) (hG : ∀ q, ReadQuery q → G q) :
    ThreadedVia step G (KeyAt kivOf) (readOp kivOf) :=
  threadedVia_read G kivOf (fun j => .query (.kiv j) fun a => .ret (asUnit a))
    (fun j m => by simp only [KProg.run, step, asUnit_map])
    (fun _ => ⟨hG _ trivial, fun _ => trivial⟩)

/-- The handshake keys and finished keys of two handles. -/
def hkMsOf (j : HashAlgorithm × AeadAlgorithm × Handle_T × Handle_T) (m : TLSkeyscheduler_T) :
    Except Int (((Bytes_T × AeadAlgorithm) × Bytes_T) × ((Bytes_T × AeadAlgorithm) × Bytes_T) ×
      Bytes_T × Bytes_T) :=
  derive_hk_ms j.1 j.2.1 j.2.2.1 j.2.2.2 m

/-- The program of the success of `derive_hk_ms`: two finished keys, two record keys. -/
def hkMsK (j : HashAlgorithm × AeadAlgorithm × Handle_T × Handle_T) :
    KProg BQ BA (Except Int Unit) :=
  .query (.fk j.1 j.2.2.1) fun a1 => withU a1 <|
  .query (.fk j.1 j.2.2.2) fun a2 => withU a2 <|
  .query (.kiv (j.1, j.2.1, j.2.2.1)) fun a3 => withU a3 <|
  .query (.kiv (j.1, j.2.1, j.2.2.2)) fun a4 => .ret (asUnit a4)

/-- The program `hkMsK j` outputs the success of `derive_hk_ms` and leaves the store. -/
theorem hkMsK_run (j : HashAlgorithm × AeadAlgorithm × Handle_T × Handle_T)
    (m : TLSkeyscheduler_T) : (hkMsK j).run step m = ((hkMsOf j m).map fun _ => (), m) := by
  cases h1 : derive_finished_key j.1 j.2.2.1 m <;> cases h2 : derive_finished_key j.1 j.2.2.2 m <;>
    cases h3 : derive_aead_key_iv j.1 j.2.1 j.2.2.1 m <;>
    cases h4 : derive_aead_key_iv j.1 j.2.1 j.2.2.2 m <;>
    simp [hkMsK, hkMsOf, derive_hk_ms, KProg.run, step, withU, kivOf, asUnit, Except.map, h1, h2,
      h3, h4]

/-- **`derive_hk_ms` under the contract with local state.** -/
def derive_hk_ms_threadedVia (G : BQ → Prop) (hG : ∀ q, ReadQuery q → G q) :
    ThreadedVia step G (KeyAt hkMsOf) (readOp hkMsOf) :=
  threadedVia_read G hkMsOf hkMsK hkMsK_run
    (fun _ => ⟨hG _ trivial, fun _ => all_withU _ _ ⟨hG _ trivial, fun _ => all_withU _ _
      ⟨hG _ trivial, fun _ => all_withU _ _ ⟨hG _ trivial, fun _ => trivial⟩⟩⟩⟩)

/-- The application record keys of two handles. -/
def appKeysOf (j : HashAlgorithm × AeadAlgorithm × Handle_T × Handle_T) (m : TLSkeyscheduler_T) :
    Except Int (((Bytes_T × AeadAlgorithm) × Bytes_T) × ((Bytes_T × AeadAlgorithm) × Bytes_T)) :=
  derive_app_keys j.1 j.2.1 j.2.2.1 j.2.2.2 m

/-- The program of the success of `derive_app_keys`: two record keys. -/
def appKeysK (j : HashAlgorithm × AeadAlgorithm × Handle_T × Handle_T) :
    KProg BQ BA (Except Int Unit) :=
  .query (.kiv (j.1, j.2.1, j.2.2.1)) fun a1 => withU a1 <|
  .query (.kiv (j.1, j.2.1, j.2.2.2)) fun a2 => .ret (asUnit a2)

/-- The program `appKeysK j` outputs the success of `derive_app_keys` and leaves the store. -/
theorem appKeysK_run (j : HashAlgorithm × AeadAlgorithm × Handle_T × Handle_T)
    (m : TLSkeyscheduler_T) : (appKeysK j).run step m = ((appKeysOf j m).map fun _ => (), m) := by
  cases h1 : derive_aead_key_iv j.1 j.2.1 j.2.2.1 m <;>
    cases h2 : derive_aead_key_iv j.1 j.2.1 j.2.2.2 m <;>
    simp [appKeysK, appKeysOf, derive_app_keys, KProg.run, step, withU, kivOf, asUnit, Except.map,
      h1, h2]

/-- **`derive_app_keys` under the contract with local state.** -/
def derive_app_keys_threadedVia (G : BQ → Prop) (hG : ∀ q, ReadQuery q → G q) :
    ThreadedVia step G (KeyAt appKeysOf) (readOp appKeysOf) :=
  threadedVia_read G appKeysOf appKeysK appKeysK_run
    (fun _ => ⟨hG _ trivial, fun _ => all_withU _ _ ⟨hG _ trivial, fun _ => trivial⟩⟩)

end Read

/-! ## The record layer at the record key of the local state -/

/-- A record key and IV. -/
abbrev Kiv : Type := (Bytes_T × AeadAlgorithm) × Bytes_T

/-- `encrypt_record_payload` at the record key of the local state (sequence number, content
type, payload, padding length). -/
def encOp (i : Int × ContentType × Bytes_T × Int) (l : Option Kiv) (m : TLSkeyscheduler_T) :
    (Except Int Bytes_T × Option Kiv) × TLSkeyscheduler_T :=
  ((match l with
    | some kiv => encrypt_record_payload kiv i.1 i.2.1 i.2.2.1 i.2.2.2
    | none => .error INCORRECT_STATE, l), m)

/-- The program of `encOp`: one encryption query at the handle of the local state. -/
def encK (i : Int × ContentType × Bytes_T × Int) (l : Option KivIdx) :
    KProg BQ BA (Except Int Bytes_T × Option KivIdx) :=
  match l with
  | some j => .query (.enc j i.1 i.2.1 i.2.2.1 i.2.2.2) fun a => .ret (asBytes a, l)
  | none => .ret (.error INCORRECT_STATE, none)

/-- **`encrypt_record_payload` under the contract with local state.** -/
def encrypt_record_threadedVia (G : BQ → Prop) (hG : ∀ j n ct p pad, G (.enc j n ct p pad)) :
    ThreadedVia step G (KeyAt kivOf) encOp where
  prog := encK
  guard i l := by
    cases l with
    | none => trivial
    | some j => exact ⟨hG _ _ _ _ _, fun _ => trivial⟩
  sim i l₁ l₂ m hT := by
    cases l₁ <;> cases l₂ <;> simp_all [KeyAt, encOp, encK, KProg.run, step, asBytes_map]

/-- `decrypt_record_payload` at the record key of the local state (sequence number, record). -/
def decOp (i : Int × Bytes_T) (l : Option Kiv) (m : TLSkeyscheduler_T) :
    (Except Int (ContentType × Bytes_T) × Option Kiv) × TLSkeyscheduler_T :=
  ((match l with
    | some kiv => decrypt_record_payload kiv i.1 i.2
    | none => .error INCORRECT_STATE, l), m)

/-- The program of `decOp`: one decryption query at the handle of the local state. -/
def decK (i : Int × Bytes_T) (l : Option KivIdx) :
    KProg BQ BA (Except Int (ContentType × Bytes_T) × Option KivIdx) :=
  match l with
  | some j => .query (.dec j i.1 i.2) fun a => .ret (asPlain a, l)
  | none => .ret (.error INCORRECT_STATE, none)

/-- **`decrypt_record_payload` under the contract with local state.** -/
def decrypt_record_threadedVia (G : BQ → Prop) (hG : ∀ j n c, G (.dec j n c)) :
    ThreadedVia step G (KeyAt kivOf) decOp where
  prog := decK
  guard i l := by
    cases l with
    | none => trivial
    | some j => exact ⟨hG _ _ _, fun _ => trivial⟩
  sim i l₁ l₂ m hT := by
    cases l₁ <;> cases l₂ <;> simp_all [KeyAt, decOp, decK, KProg.run, step, asPlain_map]

end CatCrypt.Crypto.TLS.Bertie.HandleThread
