/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.HandleKem
public import CatCryptCore.Crypto.TLS.Bertie.HandleThread
public import CatCryptCore.Crypto.HandleContractCoupled
public import CatCryptCore.Hax.ReprBridge

/-!
# The game link of Bertie's handshake key operations

The deterministic key interface `LQ` of the link joins the queries of `HandleStep` (`KQ`: extract
and expand) with the writes of the public constants of `HandleThread` (`PubC`) at SHA-256. Its
answers are those of `HandleStep`, `Except Int Handle_T`. The step of the extraction `lStep` runs
the extracted code of each query; the model step `lModel` answers a public constant by its handle
and every other query by `ksStep` of the real key packages. The guard `LGuard` is `KGuard` with
one more clause: an expand query is at the parent of its name in Bertie's table of parents
`KeySchedule_prnt_n`.

The key interface of the link is `LQG = (LQ ⊕ KemQ) ⊕ TLSnames`: the provider of the
extraction `bStepL` and the model provider `mStepL` are the providers with KEM queries and the
read of a key by name of `HandleKem` over the base steps `lStep` and `lModel`, related by
per-query couplings (`lpStepSim`). The guard `LPGuard e dE R` admits reads at the names of
`GetGuard` in `R`.

The operations under the contract `ThreadedViaP` at the provider `bStepL` are

* the handshake key operations `hsOp` (`derive_hk_handles` without PSK at the KEM handle,
  `derive_rms` and `derive_app_handles` at the master-secret handle, each at the encoding of a
  transcript hash), lifted from the deterministic contract `Threaded` (`hsThreadedP`);
* the KEM lines of `client_init`, `get_server_hello` and `put_server_hello` at uniform coins and
  a guarded KEM query (`kemThreaded`);
* `client_init`, and the decapsulation line of `put_server_hello` at the secret key of the client
  state (`clientThreaded`). The client state is the local state of the operation; its program
  keeps the index of the secret key in the table of the provider, and the read `rdC` fills in the
  secret key from the table.

`bertie_game_link` gives every adversary of operations under the contract the output distribution
of its handle form at the model provider.

## Main definitions

* `LQ`, `lStep`, `lModel`, `LGuard` — the deterministic interface, its two steps and the guard
* `LQG`, `LAG`, `bStepL`, `mStepL`, `LPGuard` — the interface with KEM queries and reads, the
  two providers and their guard
* `liftK`, `threadedViaP_of_threaded` — a deterministic contract as a contract with sampling
* `HsOp`, `hsOp`, `hsProg`, `hsThreaded`, `hsThreadedP` — the handshake key operations
* `kemThreaded`, `clientOp`, `clientProg`, `rdC`, `clientThreaded` — the KEM operations

## Main results

* `lStepSim` — `StepSimOn (LGuard e dE) (KRel e) lStep (lModel ks e)`
* `lpStepSim` — per-query couplings of `bStepL` and `mStepL`
* `hk_run`, `app_run` — `derive_hk_handles` and `derive_app_handles` as runs of programs
* `get_server_hello_run`, `put_server_hello_run` — the stores of the two functions are the stores
  of one KEM step followed by the run of the program of `derive_hk_handles`
* `bertie_game_link` — every adversary of operations under the contract at `bStepL` has the
  output distribution of its handle form at `mStepL`
-/

@[expose] public section

set_option autoImplicit false
set_option linter.concreteInstances false

open Bertie

namespace CatCrypt.Crypto.TLS.Bertie.HandleLink

open CatCrypt.Crypto.OracleAdv (AllQ)

open CatCrypt.Crypto CatCrypt.Crypto.HandleContract
open CatCrypt.Crypto.TLS.Bertie.HandleProbe CatCrypt.Crypto.TLS.Bertie.HandleStep
open CatCrypt.Crypto.TLS.Bertie.HandleKem
open CatCrypt.Crypto.TLS.Bertie.HandleThread (PubC pubStep kmap run_kmap all_kmap)
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open CatCrypt.XDijkstra (Couples)
open CatCrypt.Hax.ReprBridge (vecToArrayInt)
open Spec

/-! ## The deterministic interface of the link -/

/-- Queries of the link: the write of a public constant at SHA-256, or a query of `KQ`. -/
inductive LQ where
  /-- Write the public constant `c` at SHA-256. -/
  | pub (c : PubC)
  /-- A query of the key interface of `HandleStep`. -/
  | key (q : KQ)

/-- The name of a public constant. -/
def pubName : PubC → TLSnames
  | .zeroSalt => .ZeroSalt
  | .noPsk => .PSK
  | .zeroIkm => .ZeroIKM

variable [BertieDeps]

/-- **The step of the extraction** on the link interface: `zero_salt`, `no_psk` and `zero_ikm`
at SHA-256, and `bStep`. -/
noncomputable def lStep (m : TLSkeyscheduler_T) : LQ → Except Int Handle_T × TLSkeyscheduler_T
  | .pub c => (.ok (pubStep c .SHA256 m).1, (pubStep c .SHA256 m).2)
  | .key q => bStep m q

variable {S Sc W Tr Hs VK SK Sig Sec Rng C : Type}

/-- **The model step** on the link interface: the handle of a public constant, and `ksStep`. -/
noncomputable def lModel (ks : TlsKS W Tr Hs Sec) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C)
    (st : KSt W Sec) : LQ → Except Int Handle_T × KSt W Sec
  | .pub c => (.ok (hdl (pubName c)), st)
  | .key q => ksStep ks e st q

/-- **The guard** of the link: every write of a public constant; `KGuard` on `KQ`; an expand
query is at the parent of its name in `KeySchedule_prnt_n`. -/
def LGuard (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (dE : Bytes_T) : LQ → Prop
  | .pub _ => True
  | .key (.xtr n h₁ h₂) => KGuard e dE (.xtr n h₁ h₂)
  | .key (.xpd n p args) => KGuard e dE (.xpd n p args) ∧ (KeySchedule_prnt_n n).1 = some p.1

omit [BertieDeps] in
/-- A key query of `LGuard` satisfies `KGuard`. -/
theorem kGuard_of_lGuard (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (dE : Bytes_T) (q : KQ)
    (hq : LGuard e dE (.key q)) : KGuard e dE q := by
  cases q with
  | xtr n h₁ h₂ => exact hq
  | xpd n p args => exact hq.1

omit [BertieDeps] in
/-- An expand query into a name with a label, at a transcript-hash encoding and the parent of
the name, satisfies `LGuard`. -/
theorem lGuard_xpd_label (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (dE : Bytes_T)
    (n a : TLSnames) (l : String) (h : Hs) (hl : xpdLabel n = some l)
    (hb : bPub a = Option.none) (ha : a ≠ .KEM) (hp : (KeySchedule_prnt_n n).1 = some a) :
    LGuard e dE (.key (.xpd n (hdl a) (e.hs h))) :=
  ⟨⟨a, rfl, hb, ha, .inl ⟨l, h, hl, rfl⟩⟩, hp⟩

omit [BertieDeps] in
/-- An expand query into `ESalt` or `HSalt`, at the hash of the empty string and the parent of
the name, satisfies `LGuard`. -/
theorem lGuard_xpd_derived (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (dE : Bytes_T)
    (n a : TLSnames) (hn : n = .ESalt ∨ n = .HSalt) (hb : bPub a = Option.none) (ha : a ≠ .KEM)
    (hp : (KeySchedule_prnt_n n).1 = some a) : LGuard e dE (.key (.xpd n (hdl a) dE)) :=
  ⟨⟨a, rfl, hb, ha, .inr ⟨hn, rfl⟩⟩, hp⟩

/-! ## The square of a public constant -/

variable [Field Sc] [Inhabited Rng] [Fintype C]
  [Nonempty C] {G : DHGroup Sc W} {f : S → Sc} {Sg : PSigScheme Tr VK SK Sig}
  {ks : TlsKS W Tr Hs Sec} {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}

/-- The value of a public constant. -/
def pubVal : PubC → Bytes_T
  | .zeroSalt => #[0]
  | .noPsk => zeros
  | .zeroIkm => zeros

omit [BertieDeps] in
/-- The value of a public constant is its entry in `bPub`. -/
theorem bPub_pubName (c : PubC) : bPub (pubName c) = some (pubVal c) := by
  cases c <;> rfl

/-- The write of a public constant at SHA-256 answers its handle and inserts its value. -/
theorem pubStep_eq (hH : BertieHom G f Sg ks e) (c : PubC) (m : TLSkeyscheduler_T) :
    pubStep c .SHA256 m = (hdl (pubName c), (HashMap_insert m (hdl (pubName c)) (pubVal c)).2) := by
  have hz1 : Bytes_zeroes 1 = #[0] := by
    simp only [Bytes_zeroes, «Bytes.mk», Hax.from_elem, U8]
    rfl
  cases c <;>
    simp only [pubStep, zero_salt, no_psk, zero_ikm, set_by_handle, KeySchedule_set, Handle,
      «.name», «Handle.alg», «.level», «.keys», hH.zeroKey, hz1, pubName, pubVal]

/-- The insertion of the public value of a name keeps `StoreInv`, which reads that value at
the name already. -/
theorem kRel_insert_pub (hH : BertieHom G f Sg ks e) (m : TLSkeyscheduler_T) (st : KSt W Sec)
    (hR : KRel e m st) (c : PubC) :
    KRel e (HashMap_insert m (hdl (pubName c)) (pubVal c)).2 st := by
  obtain ⟨hI, hK⟩ := hR
  have hp : pubK e st.z (pubName c) = some (pubVal c) := by
    cases c <;> rfl
  have hm := (hI.pubAt _ _ hp).2
  have hg : ∀ k, BertieDeps.get (HashMap_insert m (hdl (pubName c)) (pubVal c)).2 (hdl k) =
      BertieDeps.get m (hdl k) := by
    intro k
    rw [hH.get_insert]
    grind
  exact ⟨⟨fun k s hs => (hg k).trans (hI.secAt k s hs),
    fun k b hb => ⟨(hI.pubAt k b hb).1, (hg k).trans (hI.pubAt k b hb).2⟩,
    fun k h1 h2 => (hg k).trans (hI.emptyAt k h1 h2)⟩, hK⟩

/-- **The square of a public constant.** -/
theorem bertie_pub_square (hH : BertieHom G f Sg ks e) (m : TLSkeyscheduler_T) (st : KSt W Sec)
    (hR : KRel e m st) (c : PubC) :
    (lStep m (.pub c)).1 = (lModel ks e st (.pub c)).1 ∧
      KRel e (lStep m (.pub c)).2 (lModel ks e st (.pub c)).2 := by
  simp only [lStep, lModel, pubStep_eq hH]
  exact ⟨trivial, kRel_insert_pub hH m st hR c⟩

/-- **The step simulation of the link interface.** -/
theorem lStepSim (hH : BertieHom G f Sg ks e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) :
    StepSimOn (LGuard e dE) (KRel e) lStep (lModel ks e) := by
  intro m st q hq hR
  cases q with
  | pub c => exact bertie_pub_square hH m st hR c
  | key q => exact bertie_stepSim hH dE hdE m st q (kGuard_of_lGuard e dE q hq) hR

/-! ## The providers with KEM queries -/

/-- Queries of the link with KEM queries and the read of a key by name. -/
abbrev LQG : Type := (LQ ⊕ KemQ) ⊕ TLSnames

/-- Answers of the link with KEM queries and the read of a key by name. -/
abbrev LAG : Type := (Except Int Handle_T ⊕ KemA) ⊕ Option Bytes_T

/-- **The provider of the extraction** on `LQG`: `lStep` on the store, the KEM step at uniform
coins, and the read of a key by name. -/
noncomputable abbrev bStepL [Fintype S] [Nonempty S] (rngK : S → Rng) :
    BSt → LQG → PMF (LAG × BSt) :=
  bStepOn lStep rngK

/-- **The model provider** on `LQG`: `lModel`, the KEM step of the real packages at a scalar
drawn from `ν`, and the read of a key by name. -/
noncomputable abbrev mStepL (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (ν : PMF Sc) :
    PSt Sc W Sec → LQG → PMF (LAG × PSt Sc W Sec) :=
  mStepOn G e (lModel ks e) ν

/-- **The guard** on `LQG`: `LGuard`, `KemGuard`, and a read at a name of `GetGuard` in `R`. -/
abbrev LPGuard (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (dE : Bytes_T)
    (R : TLSnames → Prop) : LQG → Prop :=
  guardOn (LGuard e dE) e R

/-- **The step simulation on `LQG`.** At the guard and the relation, each query has a coupling
of the provider of the extraction with the model provider at the scalars of uniform coins, at
equal answers and related states. -/
theorem lpStepSim [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e)
    (hwE : WExpResp G e) (dE : Bytes_T) (hdE : BertieDeps.hash .SHA256 #[] = .ok dE)
    (rngK : S → Rng) (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    {R : TLSnames → Prop} (s : BSt) (st : PSt Sc W Sec) (q : LQG) (hq : LPGuard e dE R q)
    (hR : PRel f e s st) :
    Couples (bStepL rngK s q) (mStepL G ks e ((PMF.uniformFintype S).map f) st q)
      (fun x y => x.1 = y.1 ∧ PRel f e x.2 y.2) :=
  pStepSimOn hH hwE (lStepSim hH dE hdE) rngK hkg hen s st q hq hR

/-- **The game link of Bertie.** Every adversary of operations under the contract
`ThreadedViaP` at the provider of the extraction `bStepL` and the guard `LPGuard e dE` has, at
provider states related by `PRel f e`, the output distribution of its handle form at the model
provider `mStepL` with the scalars of uniform coins. -/
theorem bertie_game_link {In Out L₁ L₂ β : Type} [Fintype S] [Nonempty S]
    (hH : BertieHom G f Sg ks e) (hwE : WExpResp G e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (rngK : S → Rng)
    (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    {R : TLSnames → Prop} {rd : BSt → L₂ → L₁} {op : In → L₁ → BSt → PMF ((Out × L₁) × BSt)}
    (T : ThreadedViaP (bStepL rngK) (LPGuard e dE R) rd op) (Adv : OracleAdv In Out β) (l : L₂)
    (s : BSt) (st : PSt Sc W Sec) (hR : PRel f e s st) :
    (OracleAdv.run (fun (t : L₁ × BSt) i => (op i t.1 t.2).map fun x => (x.1.1, (x.1.2, x.2)))
        Adv (rd s l, s)).map Prod.fst =
      (OracleAdv.run (mStepL G ks e ((PMF.uniformFintype S).map f))
        ((Adv.simulate (fun l i => T.prog i l) l).bind fun x => .ret x.1) st).map Prod.fst :=
  T.game_link (fun s₁ s₂ q hq hR' => lpStepSim hH hwE dE hdE rngK hkg hen s₁ s₂ q hq hR') Adv l s
    st hR

/-! ## A deterministic contract as a contract with sampling -/

section Lift

variable {Q₀ A₀ In Out β γ : Type}

/-- A sampling-free program over a base interface as a program of the interface with KEM
queries and reads, with its result mapped by `g`; a KEM or read answer to a base query is read
as `d`. -/
def liftK (d : A₀) (g : β → γ) :
    KProg Q₀ A₀ β → OracleAdv ((Q₀ ⊕ KemQ) ⊕ TLSnames) ((A₀ ⊕ KemA) ⊕ Option Bytes_T) γ
  | .ret b => .ret (g b)
  | .query q k => .query (.inl (.inl q)) fun a =>
      liftK d g (k (a.elim (fun b => b.elim id fun _ => d) fun _ => d))

/-- The run of a lifted program at the provider over a base step is the run of the program at
the base step on the store. -/
theorem run_liftK [Fintype S] [Nonempty S]
    (b₀ : TLSkeyscheduler_T → Q₀ → A₀ × TLSkeyscheduler_T) (rngK : S → Rng) (d : A₀) (g : β → γ)
    (p : KProg Q₀ A₀ β) (s : BSt) :
    OracleAdv.run (bStepOn b₀ rngK) (liftK d g p) s =
      PMF.pure (g (p.run b₀ s.1).1, ((p.run b₀ s.1).2, s.2)) := by
  induction p generalizing s with
  | ret b => rfl
  | query q k ih =>
    simp only [liftK, OracleAdv.run_query, bStepOn, PMF.pure_bind, ih, KProg.run, Sum.elim_inl,
      id]

omit [BertieDeps] [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- A lifted program asks the queries of the program. -/
theorem allQ_liftK {G₀ : Q₀ → Prop} (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C)
    (R : TLSnames → Prop) (d : A₀) (g : β → γ) (p : KProg Q₀ A₀ β) (hp : p.All G₀) :
    AllQ (guardOn G₀ e R) (liftK d g p) := by
  induction p with
  | ret b => trivial
  | query q k ih => exact ⟨hp.1, fun a => ih _ (hp.2 _)⟩

/-- **A deterministic contract as a contract with sampling.** An operation under `Threaded` at
a base step on the store meets `ThreadedViaP` at the provider with KEM queries over that step,
without local state and with the table of secret keys unchanged. -/
def threadedViaP_of_threaded [Fintype S] [Nonempty S] {G₀ : Q₀ → Prop}
    {b₀ : TLSkeyscheduler_T → Q₀ → A₀ × TLSkeyscheduler_T}
    {op : In → TLSkeyscheduler_T → Out × TLSkeyscheduler_T} (T : Threaded b₀ G₀ op)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (R : TLSnames → Prop) (rngK : S → Rng)
    (d : A₀) :
    ThreadedViaP (bStepOn b₀ rngK) (guardOn G₀ e R) (fun (_ : BSt) (l : Unit) => l)
      (fun i l s => PMF.pure (((op i s.1).1, l), ((op i s.1).2, s.2))) where
  prog i l := liftK d (fun o => (o, l)) (T.prog i)
  guard i l := allQ_liftK e R d _ _ (T.guard i)
  sim i l s := by simp only [run_liftK, PMF.pure_map, T.eq]

end Lift

/-! ## The handles answered by the extracted steps -/

/-- An answer of `XTR` from handles of names, with its handle replaced by the handle of the
derived name, is the answer. -/
theorem XTR_fst_map (m : TLSkeyscheduler_T) (n a b : TLSnames) :
    (XTR m 0 n (hdl a) (hdl b)).1.map (fun _ => hdl n) = (XTR m 0 n (hdl a) (hdl b)).1 := by
  simp only [XTR, xtr_angle, Handle, Hax.clone, «.name», «Handle.alg», «.level»]
  repeat' split
  all_goals rfl

/-- An answer of `XPD` from the handle of a name, with its handle replaced by the handle of
the derived name, is the answer. -/
theorem XPD_fst_map (m : TLSkeyscheduler_T) (n a : TLSnames) (args : Bytes_T) :
    (XPD m n 0 (hdl a) true args).1.map (fun _ => hdl n) = (XPD m n 0 (hdl a) true args).1 := by
  simp only [XPD, xpd_angle, Handle, «.name», «Handle.alg», «.level»]
  repeat' split
  all_goals rfl

/-- A handle answered by `XTR` from handles of names is the handle of the derived name. -/
theorem XTR_ok_hdl (m : TLSkeyscheduler_T) (n a b : TLSnames) (v : Handle_T)
    (h : (XTR m 0 n (hdl a) (hdl b)).1 = .ok v) : v = hdl n := by
  have h1 := XTR_fst_map m n a b
  rw [h] at h1
  exact (Except.ok.inj h1).symm

/-- A handle answered by `XPD` from the handle of a name is the handle of the derived name. -/
theorem XPD_ok_hdl (m : TLSkeyscheduler_T) (n a : TLSnames) (args : Bytes_T) (v : Handle_T)
    (h : (XPD m n 0 (hdl a) true args).1 = .ok v) : v = hdl n := by
  have h1 := XPD_fst_map m n a args
  rw [h] at h1
  exact (Except.ok.inj h1).symm

/-! ## The handshake key operations under the contract -/

/-- The handshake key operations at the encoding of a transcript hash. -/
inductive HsOp (Hs : Type) where
  /-- `derive_hk_handles` without PSK at the KEM handle. -/
  | hk (h : Hs)
  /-- `derive_rms` at the master-secret handle. -/
  | rms (h : Hs)
  /-- `derive_app_handles` at the master-secret handle. -/
  | app (h : Hs)

/-- The outputs of the handshake key operations: one handle or three. -/
abbrev HsOut : Type := Except Int Handle_T ⊕ Except Int (Handle_T × Handle_T × Handle_T)

/-- **The handshake key operations** of the extraction. -/
noncomputable def hsOp (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) :
    HsOp Hs → TLSkeyscheduler_T → HsOut × TLSkeyscheduler_T
  | .hk h, m =>
    (.inr (derive_hk_handles .SHA256 (hdl .KEM) none (e.hs h) m).1,
      (derive_hk_handles .SHA256 (hdl .KEM) none (e.hs h) m).2)
  | .rms h, m =>
    (.inl (derive_rms .SHA256 (hdl .AS) (e.hs h) m).1, (derive_rms .SHA256 (hdl .AS) (e.hs h) m).2)
  | .app h, m =>
    (.inr (derive_app_handles .SHA256 (hdl .AS) (e.hs h) m).1,
      (derive_app_handles .SHA256 (hdl .AS) (e.hs h) m).2)

/-- Continue after a successful answer, or stop with its error. -/
def onOk {β : Type} (a : Except Int Handle_T) (k : KProg LQ (Except Int Handle_T) (Except Int β)) :
    KProg LQ (Except Int Handle_T) (Except Int β) :=
  match a with
  | .ok _ => k
  | .error r => .ret (.error r)

omit [BertieDeps] in
/-- `onOk a k` asks the queries of `k` only. -/
theorem all_onOk {β : Type} {G : LQ → Prop} (a : Except Int Handle_T)
    (k : KProg LQ (Except Int Handle_T) (Except Int β)) (h : k.All G) : (onOk a k).All G := by
  unfold onOk
  split <;> grind [KProg.All]

/-- The program of `derive_hk_handles` without PSK at the KEM handle. -/
def hkProg (dE : Bytes_T) (t : Bytes_T) :
    KProg LQ (Except Int Handle_T) (Except Int (Handle_T × Handle_T × Handle_T)) :=
  .query (.pub .noPsk) fun _ =>
  .query (.pub .zeroSalt) fun _ =>
  .query (.key (.xtr .ES (hdl .PSK) (hdl .ZeroSalt))) fun a1 => onOk a1 <|
  .query (.key (.xpd .ESalt (hdl .ES) dE)) fun a2 => onOk a2 <|
  .query (.key (.xtr .HS (hdl .KEM) (hdl .ESalt))) fun a3 => onOk a3 <|
  .query (.key (.xpd .CHT (hdl .HS) t)) fun a4 => onOk a4 <|
  .query (.key (.xpd .SHT (hdl .HS) t)) fun a5 => onOk a5 <|
  .query (.key (.xpd .HSalt (hdl .HS) dE)) fun a6 => onOk a6 <|
  .query (.pub .zeroIkm) fun _ =>
  .query (.key (.xtr .AS (hdl .ZeroIKM) (hdl .HSalt))) fun a8 => onOk a8 <|
  .ret (.ok (hdl .CHT, hdl .SHT, hdl .AS))

/-- The program of `derive_app_handles` at the master-secret handle. -/
def appProg (t : Bytes_T) :
    KProg LQ (Except Int Handle_T) (Except Int (Handle_T × Handle_T × Handle_T)) :=
  .query (.key (.xpd .CAT (hdl .AS) t)) fun a1 => onOk a1 <|
  .query (.key (.xpd .SAT (hdl .AS) t)) fun a2 => onOk a2 <|
  .query (.key (.xpd .EAM (hdl .AS) t)) fun a3 => onOk a3 <|
  .ret (.ok (hdl .CAT, hdl .SAT, hdl .EAM))

/-- **The programs of the handshake key operations.** -/
def hsProg (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (dE : Bytes_T) :
    HsOp Hs → KProg LQ (Except Int Handle_T) HsOut
  | .hk h => kmap .inr (hkProg dE (e.hs h))
  | .rms h => .query (.key (.xpd .RM (hdl .AS) (e.hs h))) fun a => .ret (.inl a)
  | .app h => kmap .inr (appProg (e.hs h))

/-- `derive_hk_handles` without PSK at the KEM handle is the run of its program. -/
theorem hk_run (dE : Bytes_T) (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (t : Bytes_T)
    (m : TLSkeyscheduler_T) :
    derive_hk_handles .SHA256 (hdl .KEM) none t m = (hkProg dE t).run lStep m := by
  have hX := XTR_ok_hdl
  have hP := XPD_ok_hdl
  have h1 : ∀ m : TLSkeyscheduler_T, (no_psk m .SHA256).1 = hdl .PSK := fun _ => rfl
  have h2 : ∀ m : TLSkeyscheduler_T, (zero_salt m .SHA256).1 = hdl .ZeroSalt := fun _ => rfl
  have h3 : ∀ m : TLSkeyscheduler_T, (zero_ikm m .SHA256).1 = hdl .ZeroIKM := fun _ => rfl
  simp only [derive_hk_handles, hkProg, KProg.run, lStep, bStep, pubStep, onOk, hash_empty,
    Bytes_new, «Bytes.mk», hdE, h1, h2, h3]
  repeat' (split <;> rename_i h <;> (try (obtain rfl := hP _ _ _ _ _ h)) <;>
    (try (obtain rfl := hX _ _ _ _ _ h)) <;> simp only [h, KProg.run, lStep, bStep, pubStep])

/-- `derive_app_handles` at the master-secret handle is the run of its program. -/
theorem app_run (t : Bytes_T) (m : TLSkeyscheduler_T) :
    derive_app_handles .SHA256 (hdl .AS) t m = (appProg t).run lStep m := by
  have hP := XPD_ok_hdl
  simp only [derive_app_handles, appProg, KProg.run, lStep, bStep, onOk]
  repeat' (split <;> rename_i h <;> (try (obtain rfl := hP _ _ _ _ _ h)) <;>
    simp only [h, KProg.run, lStep, bStep])

omit [BertieDeps] [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- The program of `derive_hk_handles` at the encoding of a transcript hash asks queries of
`LGuard` only. -/
theorem all_hkProg (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (dE : Bytes_T) (h : Hs) :
    (hkProg dE (e.hs h)).All (LGuard e dE) := by
  refine ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨.inl ⟨rfl, rfl, rfl⟩, fun _ => all_onOk _ _
    ⟨lGuard_xpd_derived e dE _ _ (.inl rfl) rfl (by decide) rfl, fun _ => all_onOk _ _
    ⟨.inr (.inl ⟨rfl, rfl, rfl⟩), fun _ => all_onOk _ _
    ⟨lGuard_xpd_label e dE _ _ _ h rfl rfl (by decide) rfl, fun _ => all_onOk _ _
    ⟨lGuard_xpd_label e dE _ _ _ h rfl rfl (by decide) rfl, fun _ => all_onOk _ _
    ⟨lGuard_xpd_derived e dE _ _ (.inr rfl) rfl (by decide) rfl, fun _ => all_onOk _ _
    ⟨trivial, fun _ => ⟨.inr (.inr ⟨rfl, rfl, rfl⟩), fun _ => all_onOk _ _ trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

omit [BertieDeps] [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- The program of `derive_app_handles` at the encoding of a transcript hash asks queries of
`LGuard` only. -/
theorem all_appProg (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (dE : Bytes_T) (h : Hs) :
    (appProg (e.hs h)).All (LGuard e dE) := by
  refine ⟨lGuard_xpd_label e dE _ _ _ h rfl rfl (by decide) rfl, fun _ => all_onOk _ _
    ⟨lGuard_xpd_label e dE _ _ _ h rfl rfl (by decide) rfl, fun _ => all_onOk _ _
    ⟨lGuard_xpd_label e dE _ _ _ h rfl rfl (by decide) rfl, fun _ => all_onOk _ _ trivial⟩⟩⟩

/-- **The handshake key operations under the contract** at the guard `LGuard e dE`. -/
noncomputable def hsThreaded (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) :
    Threaded lStep (LGuard e dE) (hsOp e) where
  prog := hsProg e dE
  eq i m := by
    cases i with
    | hk h => simp only [hsOp, hsProg, run_kmap, hk_run dE hdE]
    | rms h => simp only [hsOp, hsProg, KProg.run, lStep, bStep, derive_rms]
    | app h => simp only [hsOp, hsProg, run_kmap, app_run]
  guard i := by
    cases i with
    | hk h => exact all_kmap _ _ (all_hkProg e dE h)
    | rms h =>
      exact ⟨lGuard_xpd_label e dE _ _ _ h rfl rfl (by decide) rfl, fun _ => trivial⟩
    | app h => exact all_kmap _ _ (all_appProg e dE h)

/-- **The handshake key operations under the contract with sampling** at the provider `bStepL`
and the guard `LPGuard e dE R`. -/
noncomputable def hsThreadedP [Fintype S] [Nonempty S]
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (R : TLSnames → Prop) (rngK : S → Rng) :
    ThreadedViaP (bStepL rngK) (LPGuard e dE R) (fun (_ : BSt) (l : Unit) => l)
      (fun i l s => PMF.pure (((hsOp e i s.1).1, l), ((hsOp e i s.1).2, s.2))) :=
  threadedViaP_of_threaded (hsThreaded e dE hdE) e R rngK (.error INCORRECT_STATE)

/-! ## The KEM lines of the three functions -/

/-- The KEM answer of an answer of the interface. -/
def kemAns : LAG → KemA
  | .inl (.inr a) => a
  | _ => .dec (.error INCORRECT_STATE)

/-- **The KEM lines under the contract.** The KEM step of the extraction at uniform coins and a
query of `KemGuard` is the run of the program that asks that query. -/
noncomputable def kemThreaded [Fintype S] [Nonempty S]
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (dE : Bytes_T) (R : TLSnames → Prop)
    (rngK : S → Rng) :
    ThreadedViaP (bStepL rngK) (LPGuard e dE R) (fun (_ : BSt) (l : Unit) => l)
      (fun (q : {q : KemQ // KemGuard e q}) l s => (PMF.uniformFintype S).map fun x =>
        (((bKemStep rngK s x q.1).1, l), (bKemStep rngK s x q.1).2)) where
  prog q l := .query (.inl (.inr q.1)) fun a => .ret (kemAns a, l)
  guard q l := ⟨q.2, fun _ => trivial⟩
  sim q l s := by
    simp only [OracleAdv.run_query, OracleAdv.run_ret, bStepOn, PMF.bind_map, PMF.map_bind,
      PMF.pure_map, Function.comp_def]
    rfl

/-- **`get_server_hello` as one KEM step and a run.** At the hypotheses of
`get_server_hello_kem`, the store of `get_server_hello` is the store of the run of the program
of `derive_hk_handles` from the store of the encapsulation step. -/
theorem get_server_hello_run (hH : BertieHom G f Sg ks e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (rngK : S → Rng)
    (hen : ∀ x, e.encCoins (rngK x) = x) (crand sid : Bytes_T) (ae : AeadAlgorithm)
    (sa : SignatureScheme) (pm zr : Bool) (cert skey : Bytes_T) (X : W)
    (tx : HashAlgorithm × HandshakeData_T) (r r1 : Rng) (srand : Array Int)
    (sh : HandshakeData_T) (t : Tr) (m : TLSkeyscheduler_T) (tbl : List Bytes_T) (y : S)
    (hfill : fill_bytes r (Hax.repeat_ (0 : Int) (32 : Int)) = (r1, srand))
    (hy : e.encCoins r1 = y)
    (hsh : server_hello (.SHA256, ae, sa, .X25519, pm, zr) (bytes srand) sid
      (e.w (G.pub (f y))) = .ok sh)
    (htx : Transcript_add tx sh = (.SHA256, e.tr t)) :
    ∃ ct m₁, bKemStep rngK (m, tbl) y (.encap (e.w X)) =
        (.enc (.ok (hdl .KEM, ct)), (m₁, tbl)) ∧
      server_hello (.SHA256, ae, sa, .X25519, pm, zr) (bytes srand) sid ct = .ok sh ∧
      (get_server_hello (crand, (.SHA256, ae, sa, .X25519, pm, zr), sid, e.w X,
        (cert, skey, none), tx) r m).2.2 =
        ((hkProg dE (e.hs (ks.th t))).run lStep m₁).2 := by
  obtain ⟨ct, m₁, h1, h2, h3⟩ := get_server_hello_kem hH rngK hen crand sid ae sa pm zr cert
    skey X tx r r1 srand sh t m tbl y hfill hy hsh htx
  exact ⟨ct, m₁, h1, h2, by rw [h3, hk_run dE hdE]⟩

/-- **`put_server_hello` as one KEM step and a run.** At the hypotheses of
`put_server_hello_kem`, the store of `put_server_hello` is the store of the run of the program
of `derive_hk_handles` from the store of the decapsulation step. -/
theorem put_server_hello_run (hH : BertieHom G f Sg ks e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (rngK : S → Rng)
    (sh : HandshakeData_T) (cr sr sid : Bytes_T) (ae : AeadAlgorithm) (sa : SignatureScheme)
    (pm zr : Bool)
    (si : Bytes_T × Option Bytes_T × Option PublicVerificationKey × Option Bytes_T) (x x₀ : S)
    (Y : W) (tx : HashAlgorithm × HandshakeData_T) (t : Tr) (m : TLSkeyscheduler_T)
    (tbl : List Bytes_T) (i : ℕ) (hi : tbl[i]? = some (e.ksk x))
    (hsh : server_hello (.SHA256, ae, sa, .X25519, pm, zr) sr sid (e.w Y) = .ok sh)
    (htx : Transcript_add tx sh = (.SHA256, e.tr t)) :
    ∃ m₁, bKemStep rngK (m, tbl) x₀ (.decap i (e.w Y)) = (.dec (.ok (hdl .KEM)), (m₁, tbl)) ∧
      (put_server_hello sh (cr, (.SHA256, ae, sa, .X25519, pm, zr), si, e.ksk x, none, tx)
        m).2 = ((hkProg dE (e.hs (ks.th t))).run lStep m₁).2 := by
  obtain ⟨m₁, h1, h2⟩ := put_server_hello_kem hH rngK sh cr sr sid ae sa pm zr si x x₀ Y tx t m
    tbl i hi hsh htx
  exact ⟨m₁, h1, by rw [h2, hk_run dE hdE]⟩

/-! ## The client operations with the secret key in the local state -/

/-- The handle form of the client state after ClientHello: the index of the KEM secret key in
the table of the provider, the client random, the ciphersuite, the server entry, the PSK and
the transcript. -/
abbrev CSt₂ : Type :=
  ℕ × Bytes_T × (HashAlgorithm × AeadAlgorithm × SignatureScheme × KemScheme × Bool × Bool) ×
    (Bytes_T × Option Bytes_T × Option PublicVerificationKey × Option Bytes_T) ×
    Option Bytes_T × (HashAlgorithm × HandshakeData_T)

/-- **The read of the client state**: the secret key is the entry of the table at the index of
the handle form; there is no client state at an index outside the table. -/
def rdC (s : BSt) (l : Option CSt₂) : Option ClientPostClientHello_T :=
  l.bind fun l => s.2[l.1]?.map fun sk =>
    ClientPostClientHello l.2.1 l.2.2.1 l.2.2.2.1 sk l.2.2.2.2.1 l.2.2.2.2.2

/-- Inputs of the client operations. -/
inductive ClIn (W : Type) where
  /-- `client_init` at the ciphersuite `(SHA256, ae, sa, X25519, false, zr)`, the server name
  `sn` and the client random `cr` of 32 bytes, entering the extraction as `vecToArrayInt cr`,
  without session ticket and PSK. -/
  | init (ae : AeadAlgorithm) (sa : SignatureScheme) (zr : Bool) (sn : Bytes_T)
    (cr : Vector UInt8 32)
  /-- The decapsulation line of `put_server_hello` at the encoding of the share `Y`. -/
  | decap (Y : W)

/-- Outputs of the client operations: the ClientHello, or the KEM handle. -/
abbrev ClOut : Type := Except Int HandshakeData_T ⊕ Except Int Handle_T

/-- **The client operations of the extraction.** `init` runs `client_init` at the RNG state
`rngF (vecToArrayInt cr) x` of uniform coins `x`, outputs the ClientHello, keeps the client
state as local state and appends the secret key of the coins to the table. `decap` runs
`kem_decap` at the secret key of the client state and stores the shared value under the KEM
handle (two lines of `put_server_hello`). -/
noncomputable def clientOp [Fintype S] [Nonempty S] (rngF : Array Int → S → Rng)
    (rngK : S → Rng) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) :
    ClIn W → Option ClientPostClientHello_T → BSt →
      PMF ((ClOut × Option ClientPostClientHello_T) × BSt)
  | .init ae sa zr sn cr, _, s => (PMF.uniformFintype S).map fun x =>
    ((.inl ((client_init (.SHA256, ae, sa, .X25519, false, zr) sn none none
        (rngF (vecToArrayInt cr) x) s.1).1.map fun o => o.1),
      (client_init (.SHA256, ae, sa, .X25519, false, zr) sn none none
        (rngF (vecToArrayInt cr) x) s.1).1.toOption.map fun o => o.2.2),
      ((client_init (.SHA256, ae, sa, .X25519, false, zr) sn none none
        (rngF (vecToArrayInt cr) x) s.1).2.2,
        (bKemStep rngK s x .gen).2.2))
  | .decap Y, some c, s =>
    PMF.pure (match kem_decap .X25519 (e.w Y) («ClientPostClientHello.3» c) with
      | .ok ss => ((.inr (.ok (hdl .KEM)), some c), (set_by_handle s.1 (hdl .KEM) ss, s.2))
      | .error r => ((.inr (.error r), some c), s))
  | .decap _, none, s => PMF.pure ((.inr (.error INCORRECT_STATE), none), s)

/-- **The programs of the client operations.** `init` asks for a key pair and formats the
ClientHello from the public key; `decap` asks for the decapsulation at the index of the handle
form. -/
noncomputable def clientProg (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) :
    ClIn W → Option CSt₂ → OracleAdv LQG LAG (ClOut × Option CSt₂)
  | .init ae sa zr sn cr, _ => .query (.inl (.inr .gen)) fun a => .ret <|
    match a with
    | .inl (.inr (.gen (.ok (j, pk)))) =>
      match client_hello (.SHA256, ae, sa, .X25519, false, zr) (bytes (vecToArrayInt cr)) pk sn
        none with
      | .ok (ch, _) => (.inl (.ok ch), some (j, Hax.into (vecToArrayInt cr),
          (.SHA256, ae, sa, .X25519, false, zr), ServerPubInfo sn none none none, none,
          Transcript_add (Transcript_new .SHA256) ch))
      | .error c => (.inl (.error c), none)
    | _ => (.inl (.error INCORRECT_STATE), none)
  | .decap Y, some l => .query (.inl (.inr (.decap l.1 (e.w Y)))) fun a => .ret <|
    match a with
    | .inl (.inr (.dec r)) => (.inr r, some l)
    | _ => (.inr (.error INCORRECT_STATE), some l)
  | .decap _, none => .ret (.inr (.error INCORRECT_STATE), none)

/-- `client_init` fails with the error of `client_hello`. -/
theorem client_init_err (hH : BertieHom G f Sg ks e) (ae : AeadAlgorithm) (sa : SignatureScheme)
    (zr : Bool) (sn : Bytes_T) (r r1 : Rng) (cr : Array Int) (m : TLSkeyscheduler_T) (c : Int)
    (hfill : fill_bytes r (Hax.repeat_ (0 : Int) (32 : Int)) = (r1, cr))
    (hch : client_hello (.SHA256, ae, sa, .X25519, false, zr) (bytes cr)
      (e.w (G.pub (f (e.kgCoins r1)))) sn none = .error c) :
    client_init (.SHA256, ae, sa, .X25519, false, zr) sn none none r m =
      (.error c, e.kgNext r1, m) := by
  simp only [client_init, build_client_hello, hfill, Algorithms_kem, «.kem», hH.keygen, hch]

/-- **The client operations under the contract with sampling.** At an RNG state
`rngF (vecToArrayInt v) x` whose random fill gives the client random `vecToArrayInt v` of a
32-byte vector `v` and the state `rngK x`, `client_init` and the decapsulation line of
`put_server_hello` are runs of their programs, with the secret key of the client state read from
the table of the provider. -/
noncomputable def clientThreaded [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e)
    (dE : Bytes_T) (R : TLSnames → Prop) (rngF : Array Int → S → Rng) (rngK : S → Rng)
    (hfill : ∀ (v : Vector UInt8 32) x, fill_bytes (rngF (vecToArrayInt v) x)
      (Hax.repeat_ (0 : Int) (32 : Int)) = (rngK x, vecToArrayInt v)) :
    ThreadedViaP (bStepL rngK) (LPGuard e dE R) rdC (clientOp rngF rngK e) where
  prog := clientProg e
  guard i l := by
    cases i with
    | init ae sa zr sn cr => exact ⟨trivial, fun _ => trivial⟩
    | decap Y =>
      cases l with
      | none => trivial
      | some l => exact ⟨⟨Y, rfl⟩, fun _ => trivial⟩
  sim i l s := by
    cases i with
    | init ae sa zr sn cr =>
      simp only [clientOp, clientProg, OracleAdv.run_query, OracleAdv.run_ret, bStepOn,
        PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def]
      rw [← PMF.bind_pure_comp]
      refine congrArg (PMF.bind _) (funext fun x => congrArg PMF.pure ?_)
      have hg : bKemStep rngK s x .gen =
          (.gen (.ok (s.2.length, e.w (G.pub (f (e.kgCoins (rngK x)))))),
            (s.1, s.2 ++ [e.ksk (e.kgCoins (rngK x))])) := by
        simp only [bKemStep, hH.keygen]
      rcases hc : client_hello (.SHA256, ae, sa, .X25519, false, zr) (bytes (vecToArrayInt cr))
        (e.w (G.pub (f (e.kgCoins (rngK x))))) sn none with c | ⟨ch, tl⟩
      · simp [hg, hc, client_init_err hH ae sa zr sn _ _ (vecToArrayInt cr) s.1 c (hfill cr x)
          hc, rdC, Except.map, Except.toOption]
      · simp [hg, hc, client_init_enc hH ae sa zr sn _ _ (vecToArrayInt cr) s.1 ch tl
          (hfill cr x) hc, rdC, Except.map, Except.toOption]
    | decap Y =>
      cases l with
      | none => simp [clientOp, clientProg, rdC, PMF.pure_map]
      | some l =>
        simp only [clientProg, OracleAdv.run_query, OracleAdv.run_ret, bStepOn, PMF.bind_map,
          PMF.map_bind, PMF.pure_map, Function.comp_def]
        rcases hi : s.2[l.1]? with _ | sk
        · simp [clientOp, rdC, bKemStep, hi]
        · rcases hd : kem_decap .X25519 (e.w Y) sk with r | ss
          · simp [clientOp, rdC, bKemStep, hi, hd, «ClientPostClientHello.3»,
              ClientPostClientHello]
          · simp [clientOp, rdC, bKemStep, hi, hd, «ClientPostClientHello.3»,
              ClientPostClientHello]

end CatCrypt.Crypto.TLS.Bertie.HandleLink
