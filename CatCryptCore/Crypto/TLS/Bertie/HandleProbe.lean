/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.Hom

/-!
# The expand step of Bertie's key schedule in handle form

A key package for the expand step (XPD) of the TLS 1.3 key schedule: its state maps the
key-schedule names (the handles at SHA-256 and level `0`) to secrets, the query
`derive n p h` stores under `n` the Derive-Secret of the secret at `p` under the label of `n`
at the transcript hash `h`, and `reveal n` answers the secret at `n`. Bertie's store relates to
a package state by `StoreInv`: the secrets of the package are stored at their handles under the
encoding of secrets, the public constants of a table `pub` are stored at theirs, and every
other handle is empty.

## Main definitions

* `XQ`, `XA`, `xpdLabel`, `xpdStep`, `xpdReal` — the package
* `StoreInv` — the relation between Bertie's store and a package state
* `rmsProg`, `appProg` — the programs of `derive_rms` and `derive_app_handles` over the package

## Main results

* `xpd_link` — one expand step of Bertie and one `derive` query preserve `StoreInv`
* `xpd_link_empty` — at an empty parent both fail and leave their states
* `derive_rms_link`, `derive_app_handles_link` — the linking equations of two key-schedule
  functions
* `derive_finished_key_link` — the finished key, which leaves the store, at a package secret
-/

@[expose] public section

set_option autoImplicit false

open Bertie

namespace CatCrypt.Crypto.TLS.Bertie.HandleProbe

open CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open Spec

/-! ## The package -/

/-- Queries of the expand package: derive under a name from a parent at a transcript hash,
and reveal the secret of a name. -/
inductive XQ (Hs : Type) where
  /-- Store under `n` the expansion of the secret at `p` at the transcript hash `h`. -/
  | derive (n p : TLSnames) (h : Hs)
  /-- Answer the secret at `n`. -/
  | reveal (n : TLSnames)

/-- Answers of the expand package: success of a derive, or the secret of a reveal. -/
abbrev XA (Sec : Type) : Type := Bool ⊕ Option Sec

/-- The Derive-Secret label of the names that Bertie expands at a transcript hash. -/
def xpdLabel : TLSnames → Option String
  | .CHT => some "c hs traffic"
  | .SHT => some "s hs traffic"
  | .CAT => some "c ap traffic"
  | .SAT => some "s ap traffic"
  | .EAM => some "e exp master"
  | .RM => some "res master"
  | _ => none

variable {W Tr Hs Sec : Type}

/-- One query of the real expand package at the key schedule `ks`. -/
def xpdStep (ks : TlsKS W Tr Hs Sec) (σ : TLSnames → Option Sec) :
    XQ Hs → XA Sec × (TLSnames → Option Sec)
  | .derive n p h =>
    match xpdLabel n, σ p with
    | some l, some s => (.inl true, Function.update σ n (some (ks.ds s l h)))
    | _, _ => (.inl false, σ)
  | .reveal n => (.inr (σ n), σ)

/-- **The real expand package**: no key, the state of secrets `σ₀` at the start, and the
deterministic oracle `xpdStep ks`. -/
noncomputable def xpdReal (ks : TlsKS W Tr Hs Sec) (σ₀ : TLSnames → Option Sec) :
    KeyedGame (XQ Hs) (XA Sec) where
  Key := Unit
  State := TLSnames → Option Sec
  keyDist := PMF.pure ()
  oracle _ σ q := PMF.pure (xpdStep ks σ q)
  init := σ₀

/-! ## The store invariant -/

variable [BertieDeps]
variable {S Sc VK SK Sig Rng C : Type} [Field Sc] [Inhabited Rng] [Fintype C]
  [Nonempty C] {G : DHGroup Sc W} {f : S → Sc} {Sg : PSigScheme Tr VK SK Sig}
  {ks : TlsKS W Tr Hs Sec} {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}

/-- **The store invariant.** Bertie's store `m` holds, at the handle of each name, the
encoding of the secret of the package state `σ`, the public constant of the table `pub`, or
nothing; no name has both a secret and a public constant. -/
structure StoreInv (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C)
    (pub : TLSnames → Option Bytes_T) (σ : TLSnames → Option Sec) (m : TLSkeyscheduler_T) :
    Prop where
  /-- Secrets at their handles. -/
  secAt : ∀ n s, σ n = some s → BertieDeps.get m (hdl n) = some (e.sec s)
  /-- Public constants at their handles, at names without a secret. -/
  pubAt : ∀ n b, pub n = some b → σ n = Option.none ∧ BertieDeps.get m (hdl n) = some b
  /-- Every other handle is empty. -/
  emptyAt : ∀ n, σ n = Option.none → pub n = Option.none →
    BertieDeps.get m (hdl n) = Option.none

/-- The facts about a name `n` with Derive-Secret label `l` that `BertieHom.XPD_sha256` uses. -/
def XpdName (n : TLSnames) (l : String) : Prop :=
  ∃ n1 L, (KeySchedule_prnt_n n).1 = some n1 ∧
    KeySchedule_labels n true = .ok (label_to_bytes L) ∧ Hax.beq n .PSK = false ∧ LabelOf L l

omit [BertieDeps] in
/-- Bertie's label table agrees with `xpdLabel`. -/
theorem xpdName_of_label (n : TLSnames) (l : String) (h : xpdLabel n = some l) :
    XpdName n l := by
  cases n <;> simp only [xpdLabel, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · exact ⟨_, _, rfl, rfl, rfl, labelOf_shs⟩
  · exact ⟨_, _, rfl, rfl, rfl, labelOf_chs⟩
  · exact ⟨_, _, rfl, rfl, rfl, labelOf_rm⟩
  · exact ⟨_, _, rfl, rfl, rfl, labelOf_cap⟩
  · exact ⟨_, _, rfl, rfl, rfl, labelOf_sap⟩
  · exact ⟨_, _, rfl, rfl, rfl, labelOf_eem⟩

/-- **The expand square.** At a state related by `StoreInv` to Bertie's store, with a secret
`s` at the parent `p` and no public constant at `n`, Bertie's `XPD` and the query
`derive n p h` succeed, and the stores after them are related by `StoreInv`. -/
theorem xpd_link (hH : BertieHom G f Sg ks e) (pub : TLSnames → Option Bytes_T)
    (σ : TLSnames → Option Sec) (m : TLSkeyscheduler_T) (hI : StoreInv e pub σ m)
    (n p : TLSnames) (l : String) (s : Sec) (h : Hs) (hl : xpdLabel n = some l)
    (hp : σ p = some s) (hn : pub n = none) :
    XPD m n 0 (hdl p) true (e.hs h) =
        (.ok (hdl n), (HashMap_insert m (hdl n) (e.sec (ks.ds s l h))).2) ∧
      xpdStep ks σ (.derive n p h) = (.inl true, Function.update σ n (some (ks.ds s l h))) ∧
      StoreInv e pub (Function.update σ n (some (ks.ds s l h)))
        (HashMap_insert m (hdl n) (e.sec (ks.ds s l h))).2 := by
  obtain ⟨n1, L, hn1, hL, hpsk, hLO⟩ := xpdName_of_label n l hl
  refine ⟨?_, ?_, ?_⟩
  · exact hH.XPD_sha256 m n n1 p L l (e.hs h) (e.sec s) _ hn1 hL hpsk hLO (hH.ctx_size h)
      (hI.secAt p s hp) (hH.expand _ _ _)
  · simp only [xpdStep, hl, hp]
  · have hg : ∀ k, BertieDeps.get (HashMap_insert m (hdl n) (e.sec (ks.ds s l h))).2 (hdl k) =
        if k = n then some (e.sec (ks.ds s l h)) else BertieDeps.get m (hdl k) := by
      intro k
      simp only [hH.get_insert, hdl, Prod.mk.injEq, and_true]
    refine ⟨fun k t hk => ?_, fun k b hk => ?_, fun k h1 h2 => ?_⟩
    · rw [hg]
      rw [Function.update_apply] at hk
      split_ifs at hk ⊢
      · cases hk
        rfl
      · exact hI.secAt k t hk
    · obtain ⟨h1, h2⟩ := hI.pubAt k b hk
      rw [hg, Function.update_apply]
      split_ifs with hkn
      · subst hkn
        simp only [hn, reduceCtorEq] at hk
      · exact ⟨h1, h2⟩
    · rw [hg]
      rw [Function.update_apply] at h1
      split_ifs at h1 ⊢
      exact hI.emptyAt k h1 h2

omit [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- **The expand square at an empty parent.** At a state related by `StoreInv` to Bertie's
store, with neither a secret nor a public constant at the parent `p`, Bertie's `XPD` fails
and leaves the store, and the query `derive n p h` answers `false` and leaves the state. -/
theorem xpd_link_empty (pub : TLSnames → Option Bytes_T) (σ : TLSnames → Option Sec)
    (m : TLSkeyscheduler_T) (hI : StoreInv e pub σ m) (n p : TLSnames) (h : Hs)
    (hcl : ∀ o, BertieDeps.cloned o = o) (hp : σ p = Option.none)
    (hpp : pub p = Option.none) :
    (∃ c, XPD m n 0 (hdl p) true (e.hs h) = (.error c, m)) ∧
      xpdStep ks σ (.derive n p h) = (.inl false, σ) := by
  have hk := hI.emptyAt p hp hpp
  refine ⟨?_, ?_⟩
  · simp only [hdl] at hk
    simp only [XPD, xpd_angle, Handle, KeySchedule_get, «.keys», «.name», «Handle.alg»,
      «.level», hcl, hk]
    split <;> simp_all
    split <;> simp_all
  · simp only [xpdStep, hp]
    split <;> simp_all

/-! ## Two key-schedule functions -/

/-- The success bit of an answer: the bit of a derive, `false` for a reveal. -/
def okOf : XA Sec → Bool
  | .inl b => b
  | .inr _ => false

/-- The program of `derive_rms` over the package: one derive of `RM` from `AS`. -/
def rmsProg (h : Hs) : OracleAdv (XQ Hs) (XA Sec) Bool :=
  .query (.derive .RM .AS h) fun a => .ret (okOf a)

/-- The program of `derive_app_handles` over the package: derives of `CAT`, `SAT` and `EAM`
from `AS`, in Bertie's order. -/
def appProg (h : Hs) : OracleAdv (XQ Hs) (XA Sec) Bool :=
  .query (.derive .CAT .AS h) fun a1 => .query (.derive .SAT .AS h) fun a2 =>
    .query (.derive .EAM .AS h) fun a3 =>
      .ret (okOf a1 && okOf a2 && okOf a3)

/-- **The linking equation of `derive_rms`.** At a state related by `StoreInv` to Bertie's
store, with the master secret `ms` at `AS` and no public constant at `RM`, `derive_rms`
succeeds at the handle of `RM`, the program `rmsProg h` against the real package outputs `true`,
and the states after them are related by `StoreInv`. -/
theorem derive_rms_link (hH : BertieHom G f Sg ks e) (pub : TLSnames → Option Bytes_T)
    (σ : TLSnames → Option Sec) (m : TLSkeyscheduler_T) (hI : StoreInv e pub σ m) (ms : Sec)
    (h : Hs) (hAS : σ .AS = some ms) (hRM : pub .RM = none) :
    ∃ m' σ', derive_rms .SHA256 (hdl .AS) (e.hs h) m = (.ok (hdl .RM), m') ∧
      OracleAdv.run ((xpdReal ks σ).oracle ()) (rmsProg h) σ = PMF.pure (true, σ') ∧
      StoreInv e pub σ' m' := by
  obtain ⟨hx, hs, hI'⟩ := xpd_link hH pub σ m hI .RM .AS "res master" ms h rfl hAS hRM
  refine ⟨_, _, by simpa only [derive_rms] using hx, ?_, hI'⟩
  simp only [rmsProg, xpdReal, OracleAdv.run_query, hs, PMF.pure_bind, OracleAdv.run_ret,
    okOf]

/-- **The linking equation of `derive_app_handles`.** At a state related by `StoreInv` to
Bertie's store, with the master secret `ms` at `AS` and no public constants at `CAT`, `SAT`
and `EAM`, `derive_app_handles` succeeds at their handles, the program `appProg h` against the
real package outputs `true`, and the states after them are related by `StoreInv`. -/
theorem derive_app_handles_link (hH : BertieHom G f Sg ks e) (pub : TLSnames → Option Bytes_T)
    (σ : TLSnames → Option Sec) (m : TLSkeyscheduler_T) (hI : StoreInv e pub σ m) (ms : Sec)
    (h : Hs) (hAS : σ .AS = some ms) (hCAT : pub .CAT = none) (hSAT : pub .SAT = none)
    (hEAM : pub .EAM = none) :
    ∃ m' σ', derive_app_handles .SHA256 (hdl .AS) (e.hs h) m =
        (.ok (hdl .CAT, hdl .SAT, hdl .EAM), m') ∧
      OracleAdv.run ((xpdReal ks σ).oracle ()) (appProg h) σ = PMF.pure (true, σ') ∧
      StoreInv e pub σ' m' := by
  obtain ⟨hx1, hs1, hI1⟩ := xpd_link hH pub σ m hI .CAT .AS "c ap traffic" ms h rfl hAS hCAT
  obtain ⟨hx2, hs2, hI2⟩ := xpd_link hH pub _ _ hI1 .SAT .AS "s ap traffic" ms h rfl
    (by simp [hAS]) hSAT
  obtain ⟨hx3, hs3, hI3⟩ := xpd_link hH pub _ _ hI2 .EAM .AS "e exp master" ms h rfl
    (by simp [hAS]) hEAM
  refine ⟨_, _, ?_, ?_, hI3⟩
  · simp only [derive_app_handles, hx1, hx2, hx3]
  · simp only [appProg, xpdReal, OracleAdv.run_query, hs1, hs2, hs3, PMF.pure_bind,
      OracleAdv.run_ret, okOf, Bool.and_self]

/-! ## A key that leaves the store -/

/-- **The finished key at a package secret.** At a state related by `StoreInv` to Bertie's
store, with the secret `s` at `n`, `derive_finished_key` is the encoding of the finished key of
`s`. The value is returned to Bertie's state, not stored. -/
theorem derive_finished_key_link (hH : BertieHom G f Sg ks e) (pub : TLSnames → Option Bytes_T)
    (σ : TLSnames → Option Sec) (m : TLSkeyscheduler_T) (hI : StoreInv e pub σ m)
    (n : TLSnames) (s : Sec) (hs : σ n = some s) :
    derive_finished_key .SHA256 (hdl n) m = .ok (e.sec (ks.fk s)) :=
  derive_finished_key_enc hH m n s (hI.secAt n s hs)

end CatCrypt.Crypto.TLS.Bertie.HandleProbe
