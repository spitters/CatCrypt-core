/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.HandleProbe
public import CatCryptCore.Crypto.HandleContract

/-!
# The key interface of Bertie and its step simulation

The key interface of Bertie's key schedule has two queries: `xtr n h₁ h₂` (the extracted `XTR`
at level `0`) and `xpd n p args` (the extracted `XPD` at level `0`). Every query is answered by
a value of Bertie's own answer type `Except Int Handle_T`: a handle on success, the error code
on failure. The KEM value enters the store through the KEM queries of `HandleKem`.

`bStep` is the provider step of the extraction on Bertie's store. `ksStep` is the step of the real
key packages on the interface: a state of secrets at the key-schedule names and the KEM value,
the extract step from the early secret, `ks.ext` and `ks.ext0`, and the expand step from `ks.ds`
and `ks.der`. Both answer the handle of the name on success and `INCORRECT_STATE` when a parent
is empty.

The relation `KRel` is `StoreInv` of `HandleProbe` at the table `pubK` of the public constants
`bPub` (the zero PSK, the zero salt, the zero IKM) and the KEM value, with no secret at `KEM`.
The guard `KGuard` admits the three extract queries of Bertie's handshake and expand queries at
a name with a Derive-Secret label at a transcript-hash encoding or at a `"derived"` name at the
hash of the empty string, from a parent without public constant.

## Main definitions

* `KQ`, `bStep` — the key interface and the provider step of the extraction
* `KSt`, `ksStep`, `ksReal` — the state, the step and the package of the real key packages
* `bPub`, `pubK`, `KRel`, `KGuard` — the public constants, the relation and the guard

## Main results

* `bertie_xtr_square` — the extract square, from `XTR_ok`
* `bertie_xpd_square` — the expand square, from `xpd_link`, total at an empty parent
* `kRel_kem` — the store of a KEM value preserves the relation
* `bertie_stepSim` — `StepSimOn KGuard KRel bStep ksStep`
-/

@[expose] public section

set_option autoImplicit false
set_option linter.concreteInstances false

open Bertie

namespace CatCrypt.Crypto.TLS.Bertie.HandleStep

open CatCrypt.Crypto CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.HandleContract
open CatCrypt.Crypto.TLS.Bertie.HandleProbe
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open Spec

/-! ## The key interface -/

/-- Queries of Bertie's key interface. -/
inductive KQ where
  /-- Extract into the name `n` from the values at the handles `h₁` (key) and `h₂` (salt). -/
  | xtr (n : TLSnames) (h₁ h₂ : Handle_T)
  /-- Expand into the name `n` from the value at the handle `p` at the context `args`. -/
  | xpd (n : TLSnames) (p : Handle_T) (args : Bytes_T)

variable [BertieDeps]

/-- **The provider step of the extraction**: `XTR` and `XPD` at level `0`. -/
noncomputable def bStep (m : TLSkeyscheduler_T) : KQ → Except Int Handle_T × TLSkeyscheduler_T
  | .xtr n h₁ h₂ => XTR m 0 n h₁ h₂
  | .xpd n p args => XPD m n 0 p true args

/-! ## The real key packages -/

/-- The state of the real key packages: the secrets at the key-schedule names and the KEM
value. -/
structure KSt (W Sec : Type) where
  /-- The secret at each name. -/
  σ : TLSnames → Option Sec
  /-- The KEM value. -/
  z : Option W

variable {S Sc W Tr Hs VK SK Sig Sec Rng C : Type}

/-- A transcript hash with encoding `b`, if there is one. -/
noncomputable def hsDec (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (b : Bytes_T) :
    Option Hs := by
  classical
  exact if h : ∃ x, e.hs x = b then some h.choose else none

/-- A KEM value with encoding `b`, if there is one. -/
noncomputable def wDec (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (b : Bytes_T) :
    Option W := by
  classical
  exact if h : ∃ x, e.w x = b then some h.choose else none

/-- The value of an extract from the names `a` (key) and `b` (salt): the early secret, the
handshake secret from the KEM value under a salt, the master secret from the zero key under a
salt. -/
def xtrVal (ks : TlsKS W Tr Hs Sec) (st : KSt W Sec) : TLSnames → TLSnames → Option Sec
  | .PSK, .ZeroSalt => some ks.es
  | .KEM, .ESalt => st.z.bind fun Z => (st.σ .ESalt).map fun s => ks.ext s Z
  | .ZeroIKM, .HSalt => (st.σ .HSalt).map ks.ext0
  | _, _ => Option.none

/-- The value of an expand into `n` of the secret `s` at the context with encoding `args`:
Derive-Secret at the label of `n` and the transcript hash of `args`, or `ks.der s` at a name
without such a label. -/
noncomputable def xpdVal (ks : TlsKS W Tr Hs Sec) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C)
    (n : TLSnames) (s : Sec) (args : Bytes_T) : Option Sec :=
  match xpdLabel n with
  | some l => (hsDec e args).map (ks.ds s l)
  | Option.none => some (ks.der s)

/-- Store a value at a name, answer the handle of the name; fail with `INCORRECT_STATE` and
leave the state without a value. -/
def putAt (st : KSt W Sec) (n : TLSnames) : Option Sec → Except Int Handle_T × KSt W Sec
  | some v => (.ok (hdl n), { st with σ := Function.update st.σ n (some v) })
  | Option.none => (.error INCORRECT_STATE, st)

/-- **The step of the real key packages** on Bertie's key interface. -/
noncomputable def ksStep (ks : TlsKS W Tr Hs Sec) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C)
    (st : KSt W Sec) : KQ → Except Int Handle_T × KSt W Sec
  | .xtr n h₁ h₂ => putAt st n (xtrVal ks st h₁.1 h₂.1)
  | .xpd n p args => putAt st n ((st.σ p.1).bind fun s => xpdVal ks e n s args)

/-- **The real key packages** on Bertie's key interface: no key, the state `st₀` at the start,
and the deterministic oracle `ksStep ks e`. -/
noncomputable def ksReal (ks : TlsKS W Tr Hs Sec) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C)
    (st₀ : KSt W Sec) : KeyedGame KQ (Except Int Handle_T) where
  Key := Unit
  State := KSt W Sec
  keyDist := PMF.pure ()
  oracle _ st q := PMF.pure (ksStep ks e st q)
  init := st₀

/-! ## Relation and guard -/

/-- The public constants of Bertie's store without PSK: the zero PSK, the one-byte zero salt and
the zero IKM. -/
def bPub : TLSnames → Option Bytes_T
  | .PSK => some zeros
  | .ZeroSalt => some #[0]
  | .ZeroIKM => some zeros
  | _ => Option.none

/-- The public values of the store at a KEM value `z`: `bPub` and the encoding of `z` at
`KEM`. -/
def pubK (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (z : Option W) :
    TLSnames → Option Bytes_T :=
  Function.update bPub .KEM (z.map e.w)

/-- **The relation** between Bertie's store and a state of the real key packages: `StoreInv` at
the public values `pubK`, and no secret at `KEM`. -/
def KRel (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (m : TLSkeyscheduler_T) (st : KSt W Sec) :
    Prop :=
  StoreInv e (pubK e st.z) st.σ m ∧ st.σ .KEM = Option.none

/-- **The guard**: the three extract queries of the handshake without PSK; an expand into a name
with a label at a transcript-hash encoding, or into `ESalt` or `HSalt` at the hash `dE` of the
empty string, from a parent that is neither a public constant nor `KEM`. -/
def KGuard (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (dE : Bytes_T) : KQ → Prop
  | .xtr n h₁ h₂ => (n = .ES ∧ h₁ = hdl .PSK ∧ h₂ = hdl .ZeroSalt) ∨
      (n = .HS ∧ h₁ = hdl .KEM ∧ h₂ = hdl .ESalt) ∨
      (n = .AS ∧ h₁ = hdl .ZeroIKM ∧ h₂ = hdl .HSalt)
  | .xpd n p args => ∃ a, p = hdl a ∧ bPub a = Option.none ∧ a ≠ .KEM ∧
      ((∃ l h, xpdLabel n = some l ∧ args = e.hs h) ∨
        ((n = .ESalt ∨ n = .HSalt) ∧ args = dE))

/-! ## Store lemmas -/

variable [Field Sc] [Inhabited Rng] [Fintype C]
  [Nonempty C] {G : DHGroup Sc W} {f : S → Sc} {Sg : PSigScheme Tr VK SK Sig}
  {ks : TlsKS W Tr Hs Sec} {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}

/-- A secret stored at a name without public value preserves `StoreInv`. -/
theorem storeInv_insert (hH : BertieHom G f Sg ks e) (P : TLSnames → Option Bytes_T)
    (σ : TLSnames → Option Sec) (m : TLSkeyscheduler_T) (hI : StoreInv e P σ m) (n : TLSnames)
    (v : Sec) (hn : P n = Option.none) :
    StoreInv e P (Function.update σ n (some v)) (HashMap_insert m (hdl n) (e.sec v)).2 := by
  have hg : ∀ k, BertieDeps.get (HashMap_insert m (hdl n) (e.sec v)).2 (hdl k) =
      if k = n then some (e.sec v) else BertieDeps.get m (hdl k) := by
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

/-- The store of a KEM value preserves the relation at the new KEM value. -/
theorem kRel_kem (hH : BertieHom G f Sg ks e) (m : TLSkeyscheduler_T) (st : KSt W Sec)
    (hR : KRel e m st) (Z : W) :
    KRel e (HashMap_insert m (hdl .KEM) (e.w Z)).2 { st with z := some Z } := by
  obtain ⟨hI, hK⟩ := hR
  have hg : ∀ k, BertieDeps.get (HashMap_insert m (hdl .KEM) (e.w Z)).2 (hdl k) =
      if k = .KEM then some (e.w Z) else BertieDeps.get m (hdl k) := by
    intro k
    simp only [hH.get_insert, hdl, Prod.mk.injEq, and_true]
  refine ⟨⟨fun k t hk => ?_, fun k b hk => ?_, fun k h1 h2 => ?_⟩, hK⟩
  · rw [hg]
    split_ifs with hkn
    · subst hkn
      simp_all
    · exact hI.secAt k t hk
  · rw [hg]
    split_ifs with hkn
    · subst hkn
      simp_all [pubK]
    · have hp : pubK e st.z k = some b := by
        simpa [pubK, Function.update_apply, hkn] using hk
      exact hI.pubAt k b hp
  · rw [hg]
    split_ifs with hkn
    · subst hkn
      simp [pubK] at h2
    · exact hI.emptyAt k h1 (by simpa [pubK, Function.update_apply, hkn] using h2)

/-- `XTR` at an empty handle fails with `INCORRECT_STATE` and leaves the store. -/
theorem XTR_err (hcl : ∀ o, BertieDeps.cloned o = o) (m : TLSkeyscheduler_T)
    (n n1 n2 : TLSnames) (h₁ h₂ : Handle_T) (hn : KeySchedule_prnt_n n = (some n1, some n2))
    (hk : BertieDeps.get m h₁ = Option.none ∨ BertieDeps.get m h₂ = Option.none) :
    XTR m 0 n h₁ h₂ = (.error INCORRECT_STATE, m) := by
  rcases hk with hk | hk
  · simp only [XTR, hn, xtr_angle, Handle, Hax.clone, Option.elim, KeySchedule_get, «.keys»,
      «.name», «Handle.alg», «.level», hcl, Prod.mk.eta, hk]
  · cases h1 : BertieDeps.get m h₁ <;>
      simp only [XTR, hn, xtr_angle, Handle, Hax.clone, Option.elim, KeySchedule_get, «.keys»,
        «.name», «Handle.alg», «.level», hcl, Prod.mk.eta, hk, h1]

/-- `XPD` at a name with a parent name and a label, from an empty handle, fails with
`INCORRECT_STATE` and leaves the store. -/
theorem XPD_err (hcl : ∀ o, BertieDeps.cloned o = o) (m : TLSkeyscheduler_T) (n n1 : TLSnames)
    (h₁ : Handle_T) (args lbl : Bytes_T) (hn1 : (KeySchedule_prnt_n n).1 = some n1)
    (hl : KeySchedule_labels n true = .ok lbl) (hk : BertieDeps.get m h₁ = Option.none) :
    XPD m n 0 h₁ true args = (.error INCORRECT_STATE, m) := by
  simp only [XPD, hn1, hl, xpd_angle, Handle, Option.elim, KeySchedule_get, «.keys»,
    «.name», «Handle.alg», «.level», hcl, Prod.mk.eta, hk]

/-! ## The squares -/

omit [BertieDeps] [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- A decoded transcript hash has the encoding it was decoded from. -/
theorem hsDec_hs (h : Hs) : ∃ h', hsDec e (e.hs h) = some h' ∧ e.hs h' = e.hs h := by
  have hx : ∃ x, e.hs x = e.hs h := ⟨h, rfl⟩
  exact ⟨hx.choose, by simp only [hsDec, dite_eq_left_of_eq_true (eq_true hx)],
    hx.choose_spec⟩

omit [BertieDeps] [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- A decoded KEM value has the encoding it was decoded from. -/
theorem wDec_w (Z : W) : ∃ Z', wDec e (e.w Z) = some Z' ∧ e.w Z' = e.w Z := by
  have hx : ∃ x, e.w x = e.w Z := ⟨Z, rfl⟩
  exact ⟨hx.choose, by simp only [wDec, dite_eq_left_of_eq_true (eq_true hx)],
    hx.choose_spec⟩

omit [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- `KRel` reads the store at a name: the secret, the public value, or nothing. -/
theorem kRel_get (m : TLSkeyscheduler_T) (st : KSt W Sec) (hR : KRel e m st) (a : TLSnames) :
    BertieDeps.get m (hdl a) =
      match st.σ a with
      | some s => some (e.sec s)
      | Option.none => pubK e st.z a := by
  obtain ⟨hI, -⟩ := hR
  rcases hs : st.σ a with _ | s
  · rcases hp : pubK e st.z a with _ | b
    · exact hI.emptyAt a hs hp
    · exact (hI.pubAt a b hp).2
  · exact hI.secAt a s hs

/-- **The extract square.** At related states and a guarded extract query, the extracted `XTR`
and the step of the real key packages give equal answers and related states. -/
theorem bertie_xtr_square (hH : BertieHom G f Sg ks e) (dE : Bytes_T) (m : TLSkeyscheduler_T)
    (st : KSt W Sec) (hR : KRel e m st) (n : TLSnames) (h₁ h₂ : Handle_T)
    (hq : KGuard e dE (.xtr n h₁ h₂)) :
    (bStep m (.xtr n h₁ h₂)).1 = (ksStep ks e st (.xtr n h₁ h₂)).1 ∧
      KRel e (bStep m (.xtr n h₁ h₂)).2 (ksStep ks e st (.xtr n h₁ h₂)).2 := by
  have hg := kRel_get m st hR
  obtain ⟨hI, hK⟩ := hR
  have hcl := hH.cloned
  have hput : ∀ (a : TLSnames) (v : Sec), bPub a = Option.none → a ≠ .KEM →
      KRel e (HashMap_insert m (hdl a) (e.sec v)).2
        { st with σ := Function.update st.σ a (some v) } := fun a v hb ha =>
    ⟨storeInv_insert hH _ _ _ hI a v (by simp [pubK, ha, hb]),
      by simp [Ne.symm ha, hK]⟩
  rcases hq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have h1 := hg .PSK
    have h2 := hg .ZeroSalt
    have hs1 : st.σ .PSK = Option.none := (hI.pubAt .PSK zeros (by simp [pubK, bPub])).1
    have hs2 : st.σ .ZeroSalt = Option.none := (hI.pubAt .ZeroSalt #[0] (by simp [pubK, bPub])).1
    simp only [hs1, hs2, pubK, bPub, ne_eq, reduceCtorEq, not_false_eq_true,
      Function.update_of_ne] at h1 h2
    rw [show bStep m (.xtr .ES (hdl .PSK) (hdl .ZeroSalt)) = _ from
      XTR_ok hcl m 0 .ES .ZeroSalt .PSK _ _ _ _ _ rfl h1 h2 hH.es]
    exact ⟨rfl, hput .ES _ rfl (by decide)⟩
  · have h1 := hg .KEM
    have h2 := hg .ESalt
    simp only [hK, pubK, Function.update_self] at h1
    rcases hz : st.z with _ | Z
    · rw [hz] at h1
      rw [show bStep m (.xtr .HS (hdl .KEM) (hdl .ESalt)) = _ from
        XTR_err hcl m .HS .ESalt .KEM _ _ rfl (.inl h1)]
      have hv : xtrVal ks st (hdl .KEM).1 (hdl .ESalt).1 = Option.none := by
        simp only [xtrVal, hz, Option.bind_none]
      simp only [ksStep, hv, putAt]
      exact ⟨trivial, hI, hK⟩
    rcases hs : st.σ .ESalt with _ | s
    · rw [hs] at h2
      simp only [pubK, bPub, ne_eq, reduceCtorEq, not_false_eq_true,
        Function.update_of_ne] at h2
      rw [show bStep m (.xtr .HS (hdl .KEM) (hdl .ESalt)) = _ from
        XTR_err hcl m .HS .ESalt .KEM _ _ rfl (.inr h2)]
      have hv : xtrVal ks st (hdl .KEM).1 (hdl .ESalt).1 = Option.none := by
        simp only [xtrVal, hz, hs, Option.map_none, Option.bind_some]
      simp only [ksStep, hv, putAt]
      exact ⟨trivial, hI, hK⟩
    · rw [hz] at h1
      rw [hs] at h2
      rw [show bStep m (.xtr .HS (hdl .KEM) (hdl .ESalt)) = _ from
        XTR_ok hcl m 0 .HS .ESalt .KEM _ _ _ _ _ rfl h1 h2 (hH.ext s Z)]
      have hv : xtrVal ks st (hdl .KEM).1 (hdl .ESalt).1 = some (ks.ext s Z) := by
        simp only [xtrVal, hz, hs, Option.bind_some, Option.map_some]
      simp only [ksStep, hv, putAt]
      exact ⟨trivial, hput .HS _ rfl (by decide)⟩
  · have h1 := hg .ZeroIKM
    have h2 := hg .HSalt
    have hs1 : st.σ .ZeroIKM = Option.none := (hI.pubAt .ZeroIKM zeros (by simp [pubK, bPub])).1
    simp only [hs1, pubK, bPub, ne_eq, reduceCtorEq, not_false_eq_true,
      Function.update_of_ne] at h1 h2
    rcases hs : st.σ .HSalt with _ | s
    · rw [hs] at h2
      rw [show bStep m (.xtr .AS (hdl .ZeroIKM) (hdl .HSalt)) = _ from
        XTR_err hcl m .AS .HSalt .ZeroIKM _ _ rfl (.inr h2)]
      simp [ksStep, xtrVal, putAt, hs, KRel, hI, hK]
    · rw [hs] at h2
      rw [show bStep m (.xtr .AS (hdl .ZeroIKM) (hdl .HSalt)) = _ from
        XTR_ok hcl m 0 .AS .HSalt .ZeroIKM _ _ _ _ _ rfl h1 h2 (hH.ext0 s)]
      simp only [ksStep, xtrVal, hs, Option.map_some, putAt]
      exact ⟨trivial, hput .AS _ rfl (by decide)⟩

/-- **The expand square.** At related states and a guarded expand query, the extracted `XPD`
and the step of the real key packages give equal answers and related states: at a secret parent
by `xpd_link` (a label at the name) or by `BertieHom.XPD_sha256` (a `"derived"` name), at an
empty parent both fail with `INCORRECT_STATE`. -/
theorem bertie_xpd_square (hH : BertieHom G f Sg ks e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (m : TLSkeyscheduler_T) (st : KSt W Sec)
    (hR : KRel e m st) (n : TLSnames) (p : Handle_T) (args : Bytes_T)
    (hq : KGuard e dE (.xpd n p args)) :
    (bStep m (.xpd n p args)).1 = (ksStep ks e st (.xpd n p args)).1 ∧
      KRel e (bStep m (.xpd n p args)).2 (ksStep ks e st (.xpd n p args)).2 := by
  have hg := kRel_get m st hR
  obtain ⟨hI, hK⟩ := hR
  have hcl := hH.cloned
  obtain ⟨a, rfl, hb, ha, hc⟩ := hq
  have hpa : pubK e st.z a = Option.none := by simp [pubK, ha, hb]
  have hn : ∃ n1 lbl, (KeySchedule_prnt_n n).1 = some n1 ∧
      KeySchedule_labels n true = .ok lbl ∧ bPub n = Option.none ∧ n ≠ .KEM := by
    rcases hc with ⟨l, h, hl, -⟩ | ⟨hn | hn, -⟩
    · cases n <;> simp only [xpdLabel, reduceCtorEq] at hl <;>
        exact ⟨_, _, rfl, rfl, rfl, by decide⟩
    · subst hn
      exact ⟨_, _, rfl, rfl, rfl, by decide⟩
    · subst hn
      exact ⟨_, _, rfl, rfl, rfl, by decide⟩
  obtain ⟨n1, lbl, hn1, hl1, hbn, hnK⟩ := hn
  have hput : ∀ v : Sec, KRel e (HashMap_insert m (hdl n) (e.sec v)).2
      { st with σ := Function.update st.σ n (some v) } := fun v =>
    ⟨storeInv_insert hH _ _ _ hI n v (by simp [pubK, hnK, hbn]),
      by simp [Ne.symm hnK, hK]⟩
  rcases hσ : st.σ a with _ | s
  · have hgn : BertieDeps.get m (hdl a) = Option.none := by
      rw [hg a, hσ]
      exact hpa
    rw [show bStep m (.xpd n (hdl a) args) = _ from XPD_err hcl m n n1 _ args lbl hn1 hl1 hgn]
    simp only [ksStep, hσ, Option.bind_none, putAt]
    exact ⟨trivial, hI, hK⟩
  rcases hc with ⟨l, h, hl, rfl⟩ | ⟨hn, hargs⟩
  · obtain ⟨h', hd, hh'⟩ := hsDec_hs (e := e) h
    have hpn : pubK e st.z n = Option.none := by simp [pubK, hnK, hbn]
    obtain ⟨hx, -, -⟩ := xpd_link hH (pubK e st.z) st.σ m hI n a l s h' hl hσ hpn
    simp only [ksStep, hσ, Option.bind_some, xpdVal, hl, hd, Option.map_some, putAt]
    rw [bStep, ← hh', hx]
    exact ⟨rfl, hput _⟩
  · obtain ⟨d, hd, hdsz, hder⟩ := hH.der
    have hdd : d = dE := Except.ok.inj (hd.symm.trans hdE)
    rw [hargs, ← hdd]
    have hx := hH.XPD_sha256 m n n1 a .DERIVED_____ "derived" d (e.sec s) _ hn1
      (by rcases hn with rfl | rfl <;> rfl) (by rcases hn with rfl | rfl <;> rfl)
      labelOf_derived hdsz (hI.secAt a s hσ) (hder s)
    have hv : xpdVal ks e n s d = some (ks.der s) := by
      rcases hn with rfl | rfl <;> rfl
    simp only [ksStep, hσ, Option.bind_some, hv, putAt]
    rw [bStep, hx]
    exact ⟨rfl, hput _⟩

/-- **The step simulation of Bertie's key interface.** At the guard `KGuard e dE` and the
relation `KRel e`, the provider step of the extraction and the step of the real key packages
have per-query squares. -/
theorem bertie_stepSim (hH : BertieHom G f Sg ks e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) :
    StepSimOn (KGuard e dE) (KRel e) bStep (ksStep ks e) := by
  intro m st q hq hR
  cases q with
  | xtr n h₁ h₂ => exact bertie_xtr_square hH dE m st hR n h₁ h₂ hq
  | xpd n p args => exact bertie_xpd_square hH dE hdE m st hR n p args hq

end CatCrypt.Crypto.TLS.Bertie.HandleStep
