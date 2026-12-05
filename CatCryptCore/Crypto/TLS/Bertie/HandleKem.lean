/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.HandleStep
public import CatCryptCore.Crypto.TLS.Bertie.HomSteps
public import CatCryptCore.Crypto.HandleContractCoupled
public import CatCryptCore.XDijkstra.XRelatorPMF

/-!
# The KEM of Bertie as provider queries

The key interface `PQ` joins the queries of `HandleStep` (`KQ`, extract and expand) with three
KEM queries (`KemQ`): key generation, which keeps the secret key in the provider and answers its
index and the public key; encapsulation to a public key, which answers the ciphertext and stores
the shared value under the KEM handle; and decapsulation at the index of a secret key, which
stores the shared value under the KEM handle. The coins of key generation and encapsulation are
drawn by the provider, so the provider steps are distributions. The interface `PQG` adds the
read of a key by name, `GET` of BDEFKK (Fig. 11): the extraction answers the value of the store
at the handle of the name (`bGet`), the real packages the encoding of the secret of the name
(`mGet`). The guard admits a read at a name of `GetGuard` (no public constant, not `KEM`) in a
set `R` of readable names; at such a name the two reads agree (`get_square`), also before the
name has a key.

The steps, the guard and the step simulation are stated over a deterministic base step with
query type `Q₀` and answer type `A₀` (`bStepOn`, `mStepOn`, `guardOn`, `pStepSimOn`), with the
step simulation of the base as a hypothesis; `bStepP`, `mStepP`, `PGuard` and `pStepSim` are
their instances at `bStep`, `ksStep`, `KGuard` and `bertie_stepSim`.

The KEM queries follow `DHGEN` and `DHEXP` of Brzuska, Delignat-Lavaud, Egger, Fournet,
Kohbrok, Kohlweiss, *Key-schedule security for the TLS 1.3 standard* (Fig. 12): the model keeps
the scalars, answers shares, and the shared value is the exponentiation of the peer share.

## Main definitions

* `KemQ`, `KemA`, `PQ`, `PA` — the KEM queries and the key interface with KEM queries
* `PQG`, `PAB` — the key interface with the read of a key by name
* `BSt`, `bKemStep`, `bGet`, `bStepOn`, `bStepP` — the provider of the extraction
* `PSt`, `mKemStep`, `mGet`, `mStepOn`, `mStepP` — the real packages at the hom record
* `PRel`, `KemGuard`, `GetGuard`, `guardOn`, `PGuard` — the relation and the guard

## Main results

* `kem_square` — the KEM square at fixed coins
* `get_square` — the read square
* `pStepSimOn`, `pStepSim` — per-query couplings at equal answers and related states
* `client_init_kem`, `get_server_hello_kem`, `put_server_hello_kem` — the extracted functions
  and one KEM step of the provider
-/

@[expose] public section

set_option autoImplicit false
set_option linter.concreteInstances false

open Bertie

namespace CatCrypt.Crypto.TLS.Bertie.HandleKem

open CatCrypt.Crypto CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.HandleContract
open CatCrypt.Crypto.TLS.Bertie.HandleProbe CatCrypt.Crypto.TLS.Bertie.HandleStep
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open CatCrypt.XDijkstra (Couples Couples_pure)
open Spec

/-! ## The key interface with KEM queries -/

/-- The KEM queries of the provider. -/
inductive KemQ where
  /-- Generate a key pair, keep the secret key, answer its index and the public key. -/
  | gen
  /-- Encapsulate to the public key `pk`: answer the ciphertext, store the shared value under
  the KEM handle. -/
  | encap (pk : Bytes_T)
  /-- Decapsulate `ct` under the secret key `i`: store the shared value under the KEM handle. -/
  | decap (i : ℕ) (ct : Bytes_T)

/-- The answers to the KEM queries. -/
inductive KemA where
  /-- The index of the secret key and the public key. -/
  | gen (r : Except Int (ℕ × Bytes_T))
  /-- The KEM handle and the ciphertext. -/
  | enc (r : Except Int (Handle_T × Bytes_T))
  /-- The KEM handle. -/
  | dec (r : Except Int Handle_T)

/-- Queries of the key interface: a query of `HandleStep` or a KEM query. -/
abbrev PQ : Type := KQ ⊕ KemQ

/-- Answers of the key interface. -/
abbrev PA : Type := Except Int Handle_T ⊕ KemA

/-- Queries of the key interface with the read of a key by name (`GET` of BDEFKK, Fig. 11). -/
abbrev PQG : Type := PQ ⊕ TLSnames

/-- Answers of the key interface with the read: the encoding of the key read, or `none` at a
name without a key. -/
abbrev PAB : Type := PA ⊕ Option Bytes_T

/-- The provider state of the extraction: Bertie's store and the generated KEM secret keys. -/
abbrev BSt : Type := TLSkeyscheduler_T × List Bytes_T

variable [BertieDeps]

/-- **The read of a key by name** on Bertie's store: the value at the handle of the name. -/
noncomputable def bGet (s : BSt) (n : TLSnames) : Option Bytes_T :=
  BertieDeps.get s.1 (hdl n)

variable {S Sc W Tr Hs VK SK Sig Sec Rng C Q₀ A₀ : Type}

/-- **The KEM step of the extraction** at the coins `x`, drawn into the RNG state `rngK x`:
`kem_keygen` with the secret key appended to the table; `kem_encap` and the store of the shared
value by `set_by_handle` (two lines of `get_server_hello`); `kem_decap` at the secret key of the
index and the store of the shared value (two lines of `put_server_hello`). -/
noncomputable def bKemStep [Inhabited Rng] (rngK : S → Rng) (s : BSt) (x : S) :
    KemQ → KemA × BSt
  | .gen =>
    match (kem_keygen .X25519 (rngK x)).1 with
    | .ok (sk, pk) => (.gen (.ok (s.2.length, pk)), (s.1, s.2 ++ [sk]))
    | .error r => (.gen (.error r), s)
  | .encap pk =>
    match (kem_encap .X25519 pk (rngK x)).1 with
    | .ok (ss, ct) => (.enc (.ok (hdl .KEM, ct)), (set_by_handle s.1 (hdl .KEM) ss, s.2))
    | .error r => (.enc (.error r), s)
  | .decap i ct =>
    match s.2[i]? with
    | some sk =>
      match kem_decap .X25519 ct sk with
      | .ok ss => (.dec (.ok (hdl .KEM)), (set_by_handle s.1 (hdl .KEM) ss, s.2))
      | .error r => (.dec (.error r), s)
    | none => (.dec (.error INCORRECT_STATE), s)

/-- **The provider step of the extraction over a base step** `b₀` on the store: the base step,
the KEM step at uniform coins, and the read `bGet` of a key by name. -/
noncomputable def bStepOn [Inhabited Rng] [Fintype S] [Nonempty S]
    (b₀ : TLSkeyscheduler_T → Q₀ → A₀ × TLSkeyscheduler_T) (rngK : S → Rng) (s : BSt) :
    (Q₀ ⊕ KemQ) ⊕ TLSnames → PMF (((A₀ ⊕ KemA) ⊕ Option Bytes_T) × BSt)
  | .inl (.inl q) => PMF.pure (.inl (.inl (b₀ s.1 q).1), ((b₀ s.1 q).2, s.2))
  | .inl (.inr q) => (PMF.uniformFintype S).map fun x =>
      (.inl (.inr (bKemStep rngK s x q).1), (bKemStep rngK s x q).2)
  | .inr n => PMF.pure (.inr (bGet s n), s)

/-- **The provider step of the extraction** on `PQG`: `bStep` on the store, the KEM step at
uniform coins, and the read of a key by name. -/
noncomputable abbrev bStepP [Inhabited Rng] [Fintype S] [Nonempty S] (rngK : S → Rng) :
    BSt → PQG → PMF (PAB × BSt) :=
  bStepOn bStep rngK

/-- The state of the real packages on `PQ`: the state of `HandleStep` and the generated
scalars. -/
abbrev PSt (Sc W Sec : Type) : Type := KSt W Sec × List Sc

/-- **The KEM step of the real packages** at the scalar `a`: the share of `a`; the share of `a`
and the value of the peer share at `a`; the value of the peer share at the scalar of the
index. -/
noncomputable def mKemStep [Field Sc] (G : DHGroup Sc W)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (st : PSt Sc W Sec) (a : Sc) :
    KemQ → KemA × PSt Sc W Sec
  | .gen => (.gen (.ok (st.2.length, e.w (G.pub a))), (st.1, st.2 ++ [a]))
  | .encap pk =>
    match wDec e pk with
    | some X => (.enc (.ok (hdl .KEM, e.w (G.pub a))),
        ({ st.1 with z := some (G.exp X a) }, st.2))
    | none => (.enc (.error INCORRECT_STATE), st)
  | .decap i ct =>
    match st.2[i]?, wDec e ct with
    | some b, some Y => (.dec (.ok (hdl .KEM)), ({ st.1 with z := some (G.exp Y b) }, st.2))
    | _, _ => (.dec (.error INCORRECT_STATE), st)

/-- **The read of a key by name** in the real packages: the encoding of the secret at the
name. -/
def mGet (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (st : PSt Sc W Sec) (n : TLSnames) :
    Option Bytes_T :=
  (st.1.σ n).map e.sec

/-- **The step of the real packages over a base step** `k₀`: the base step, the KEM step at a
scalar drawn from `ν`, and the read `mGet` of a key by name. -/
noncomputable def mStepOn [Field Sc] (G : DHGroup Sc W)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (k₀ : KSt W Sec → Q₀ → A₀ × KSt W Sec)
    (ν : PMF Sc) (st : PSt Sc W Sec) :
    (Q₀ ⊕ KemQ) ⊕ TLSnames → PMF (((A₀ ⊕ KemA) ⊕ Option Bytes_T) × PSt Sc W Sec)
  | .inl (.inl q) => PMF.pure (.inl (.inl (k₀ st.1 q).1), ((k₀ st.1 q).2, st.2))
  | .inl (.inr q) => ν.map fun a =>
      (.inl (.inr (mKemStep G e st a q).1), (mKemStep G e st a q).2)
  | .inr n => PMF.pure (.inr (mGet e st n), st)

/-- **The step of the real packages** on `PQG`: `ksStep`, the KEM step at a scalar drawn from
`ν`, and the read of a key by name. -/
noncomputable abbrev mStepP [Field Sc] (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (ν : PMF Sc) :
    PSt Sc W Sec → PQG → PMF (PAB × PSt Sc W Sec) :=
  mStepOn G e (ksStep ks e) ν

/-- **Exponentiation respects the kernel of the encoding of shares**: two shares with one
encoding have exponentiations with one encoding at every scalar. At X25519 two shares have one
encoding exactly when they are equal or negatives of each other. -/
def WExpResp [Field Sc] (G : DHGroup Sc W) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) :
    Prop :=
  ∀ (X X' : W) (a : Sc), e.w X = e.w X' → e.w (G.exp X a) = e.w (G.exp X' a)

omit [BertieDeps] in
/-- A guarded share encoding decodes to a share with that encoding. -/
theorem exists_wDec {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C} {pk : Bytes_T}
    (h : ∃ X, pk = e.w X) : ∃ X, pk = e.w X ∧ wDec e pk = some X := by
  obtain ⟨X, rfl⟩ := h
  obtain ⟨X', h1, h2⟩ := wDec_w (e := e) X
  exact ⟨X', h2.symm, h1⟩

/-- **The relation** of the provider states: `KRel` on the stores, and the table of secret keys
is the encoding of the coins whose scalars the real packages hold. -/
def PRel (f : S → Sc) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (s : BSt)
    (st : PSt Sc W Sec) : Prop :=
  KRel e s.1 st.1 ∧ ∃ xs : List S, s.2 = xs.map e.ksk ∧ st.2 = xs.map f

/-- **The guard of the KEM queries**: every key generation, and an encapsulation or
decapsulation at the encoding of a share. -/
def KemGuard (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) : KemQ → Prop
  | .gen => True
  | .encap pk => ∃ X, pk = e.w X
  | .decap _ ct => ∃ Y, ct = e.w Y

/-- **The guard of the read**: a name without public constant other than `KEM`. At such a name
the store holds the encoding of the secret of the name, or nothing when the name has no secret. -/
def GetGuard (n : TLSnames) : Prop :=
  bPub n = Option.none ∧ n ≠ .KEM

/-- **The guard over a base guard** `G₀` and a set `R` of readable names: the base guard,
`KemGuard`, and a read at a name of `GetGuard` in `R`. -/
def guardOn (G₀ : Q₀ → Prop) (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C)
    (R : TLSnames → Prop) : (Q₀ ⊕ KemQ) ⊕ TLSnames → Prop
  | .inl (.inl q) => G₀ q
  | .inl (.inr q) => KemGuard e q
  | .inr n => GetGuard n ∧ R n

/-- **The guard** on `PQG`: `KGuard`, `KemGuard`, and a read at a name of `GetGuard` in `R`. -/
abbrev PGuard (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (dE : Bytes_T)
    (R : TLSnames → Prop) : PQG → Prop :=
  guardOn (KGuard e dE) e R

variable [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] {G : DHGroup Sc W} {f : S → Sc}
  {Sg : PSigScheme Tr VK SK Sig} {ks : TlsKS W Tr Hs Sec}
  {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}

/-- **The KEM square at fixed coins.** At related states, a guarded KEM query and coins `x`, the
KEM step of the extraction and the KEM step of the real packages at the scalar `f x` give equal
answers and related states. -/
theorem kem_square (hH : BertieHom G f Sg ks e) (hwE : WExpResp G e)
    (rngK : S → Rng) (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    (s : BSt) (st : PSt Sc W Sec) (hR : PRel f e s st) (q : KemQ) (hq : KemGuard e q) (x : S) :
    (bKemStep rngK s x q).1 = (mKemStep G e st (f x) q).1 ∧
      PRel f e (bKemStep rngK s x q).2 (mKemStep G e st (f x) q).2 := by
  obtain ⟨hK, xs, hs, hst⟩ := hR
  have hset : ∀ v, set_by_handle s.1 (hdl .KEM) v = (HashMap_insert s.1 (hdl .KEM) v).2 := by
    intro v
    simp only [set_by_handle, KeySchedule_set, «.keys», «.name», «Handle.alg», «.level»]
  cases q with
  | gen =>
    simp only [bKemStep, mKemStep, hH.keygen, hkg]
    refine ⟨by rw [hs, hst, List.length_map, List.length_map], hK, xs ++ [x], ?_, ?_⟩
    · simp only [hs, List.map_append, List.map_cons, List.map_nil]
    · simp only [hst, List.map_append, List.map_cons, List.map_nil]
  | encap pk =>
    obtain ⟨X, rfl⟩ := hq
    obtain ⟨X', h1, h2⟩ := wDec_w (e := e) X
    simp only [bKemStep, mKemStep, hH.encap, hen, h1, hset]
    rw [hwE X X' (f x) h2.symm]
    exact ⟨trivial, kRel_kem hH s.1 st.1 hK _, xs, hs, hst⟩
  | decap i ct =>
    obtain ⟨Y, rfl⟩ := hq
    obtain ⟨Y', hY1, hY2⟩ := wDec_w (e := e) Y
    have h1 : s.2[i]? = xs[i]?.map e.ksk := by rw [hs, List.getElem?_map]
    have h2 : st.2[i]? = xs[i]?.map f := by rw [hst, List.getElem?_map]
    rcases hx : xs[i]? with _ | x'
    · simp only [bKemStep, mKemStep, h1, h2, hx, Option.map_none]
      exact ⟨trivial, hK, xs, hs, hst⟩
    · simp only [bKemStep, mKemStep, h1, h2, hx, Option.map_some, hH.decap, hY1, hset]
      rw [hwE Y Y' (f x') hY2.symm]
      exact ⟨trivial, kRel_kem hH s.1 st.1 hK _, xs, hs, hst⟩

omit [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- **The read square.** At related states and a name of `GetGuard`, the read of the extraction
and the read of the real packages give equal answers: the encoding of the secret of the name, or
`none` when the name has no secret. -/
theorem get_square (s : BSt) (st : PSt Sc W Sec) (hR : PRel f e s st) (n : TLSnames)
    (hn : GetGuard n) : bGet s n = mGet e st n := by
  have hg := kRel_get s.1 st.1 hR.1 n
  have hp : pubK e st.1.z n = Option.none := by
    rw [pubK, Function.update_of_ne hn.2]
    exact hn.1
  unfold bGet mGet
  rw [hg]
  cases st.1.σ n <;> simp [hp]

/-- **The step simulation over a base step.** At a step simulation of the base steps along
`KRel`, each query of the guard has a coupling of the provider step of the extraction with the
step of the real packages at the scalars of uniform coins, at equal answers and related
states. -/
theorem pStepSimOn [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e)
    (hwE : WExpResp G e) {G₀ : Q₀ → Prop} {R : TLSnames → Prop}
    {b₀ : TLSkeyscheduler_T → Q₀ → A₀ × TLSkeyscheduler_T}
    {k₀ : KSt W Sec → Q₀ → A₀ × KSt W Sec} (h₀ : StepSimOn G₀ (KRel e) b₀ k₀)
    (rngK : S → Rng) (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    (s : BSt) (st : PSt Sc W Sec) (q : (Q₀ ⊕ KemQ) ⊕ TLSnames) (hq : guardOn G₀ e R q)
    (hR : PRel f e s st) :
    Couples (bStepOn b₀ rngK s q) (mStepOn G e k₀ ((PMF.uniformFintype S).map f) st q)
      (fun x y => x.1 = y.1 ∧ PRel f e x.2 y.2) := by
  rcases q with (q | q) | n
  · obtain ⟨h1, h2⟩ := h₀ s.1 st.1 q hq hR.1
    exact Couples_pure ⟨congrArg (Sum.inl ∘ Sum.inl) h1, h2, hR.2⟩
  · simp only [bStepOn, mStepOn, PMF.map_comp]
    refine couples_map_same _ _ _ _ fun x => ?_
    obtain ⟨h1, h2⟩ := kem_square hH hwE rngK hkg hen s st hR q hq x
    exact ⟨congrArg (Sum.inl ∘ Sum.inr) h1, h2⟩
  · exact Couples_pure ⟨congrArg Sum.inr (get_square s st hR n hq.1), hR⟩

/-- **The step simulation on `PQG`.** At the guard and the relation, each query has a coupling
of the provider step of the extraction with the step of the real packages at the scalars of
uniform coins, at equal answers and related states. -/
theorem pStepSim [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e)
    (hwE : WExpResp G e) (dE : Bytes_T) (hdE : BertieDeps.hash .SHA256 #[] = .ok dE)
    (rngK : S → Rng) (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    {R : TLSnames → Prop} (s : BSt) (st : PSt Sc W Sec) (q : PQG) (hq : PGuard e dE R q)
    (hR : PRel f e s st) :
    Couples (bStepP rngK s q) (mStepP G ks e ((PMF.uniformFintype S).map f) st q)
      (fun x y => x.1 = y.1 ∧ PRel f e x.2 y.2) :=
  pStepSimOn hH hwE (bertie_stepSim hH dE hdE) rngK hkg hen s st q hq hR

/-! ## The extracted functions and one KEM step -/

/-- **`client_init` and the key-generation query.** At coins `x` of the RNG state after the
random fill, `client_init` sends the public key that the key-generation step answers and keeps
the secret key that the step appends to the table; the store is unchanged. -/
theorem client_init_kem (hH : BertieHom G f Sg ks e) (rngK : S → Rng)
    (hkg : ∀ x, e.kgCoins (rngK x) = x) (ae : AeadAlgorithm) (sa : SignatureScheme) (zr : Bool)
    (sn : Bytes_T) (r r1 : Rng) (cr : Array Int) (m : TLSkeyscheduler_T) (tbl : List Bytes_T)
    (ch : HandshakeData_T) (tl : Int) (x : S)
    (hfill : fill_bytes r (Hax.repeat_ (0 : Int) (32 : Int)) = (r1, cr))
    (hx : e.kgCoins r1 = x)
    (hch : client_hello (.SHA256, ae, sa, .X25519, false, zr) (bytes cr)
      (e.w (G.pub (f x))) sn none = .ok (ch, tl)) :
    ∃ pk sk, bKemStep rngK (m, tbl) x .gen = (.gen (.ok (tbl.length, pk)), (m, tbl ++ [sk])) ∧
      client_hello (.SHA256, ae, sa, .X25519, false, zr) (bytes cr) pk sn none = .ok (ch, tl) ∧
      client_init (.SHA256, ae, sa, .X25519, false, zr) sn none none r m =
        (.ok (ch, none, ClientPostClientHello (Hax.into cr)
          (.SHA256, ae, sa, .X25519, false, zr) (ServerPubInfo sn none none none) sk none
          (Transcript_add (Transcript_new .SHA256) ch)), e.kgNext r1, m) := by
  subst hx
  refine ⟨_, _, ?_, hch, client_init_enc hH ae sa zr sn r r1 cr m ch tl hfill hch⟩
  simp only [bKemStep, hH.keygen, hkg]

/-- **`get_server_hello` and the encapsulation query.** At coins `y` of the RNG state after the
random fill, `get_server_hello` sends the ciphertext that the encapsulation step answers, and
its store is that of `derive_hk_handles` at the KEM handle from the store of the step. -/
theorem get_server_hello_kem (hH : BertieHom G f Sg ks e) (rngK : S → Rng)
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
        (derive_hk_handles .SHA256 (hdl .KEM) none (e.hs (ks.th t)) m₁).2 := by
  subst hy
  obtain ⟨m', h1, hc, hs, -⟩ := derive_hk_handles_enc hH
    (HashMap_insert m (hdl .KEM) (e.w (G.exp X (f (e.encCoins r1))))).2
    (G.exp X (f (e.encCoins r1))) (ks.th t) (hH.get_insert_self _ _ _)
  refine ⟨e.w (G.pub (f (e.encCoins r1))),
    (HashMap_insert m (hdl .KEM) (e.w (G.exp X (f (e.encCoins r1))))).2, ?_, hsh, ?_⟩
  · simp only [bKemStep, hH.encap, hen, set_by_handle, KeySchedule_set, «.keys», «.name»,
      «Handle.alg», «.level»]
  · have hms := derive_hk_ms_enc hH m' ae _ _ hc hs
    rw [h1]
    simp only [hdl] at h1 hms ⊢
    simp only [get_server_hello, hfill, «.kem», «ServerPostClientHello.ciphersuite», «.gx»,
      hH.encap, «.hash», «.aead», «.session_id», hsh, «ServerPostClientHello.transcript», htx,
      Transcript_transcript_hash, «.hash_algorithm», «Transcript.transcript», «HandshakeData.0»,
      hH.hash, set_by_handle, KeySchedule_set, Handle, «.name», «Handle.alg», «.level», «.keys»,
      «ServerInfo.psk_opt», «ServerPostClientHello.server», Hax.clone, «.client_randomness», h1,
      hms]
    cases derive_aead_key_iv .SHA256 ae (TLSnames.CHT, .SHA256, 0) m' <;>
      cases derive_aead_key_iv .SHA256 ae (TLSnames.SHT, .SHA256, 0) m' <;> rfl

/-- **`put_server_hello` and the decapsulation query.** At a ServerHello formatted from the
share `Y` and the secret key at the index `i` of the table, the store of `put_server_hello` is
that of `derive_hk_handles` at the KEM handle from the store of the decapsulation step. -/
theorem put_server_hello_kem (hH : BertieHom G f Sg ks e) (rngK : S → Rng)
    (sh : HandshakeData_T) (cr sr sid : Bytes_T) (ae : AeadAlgorithm) (sa : SignatureScheme)
    (pm zr : Bool)
    (si : Bytes_T × Option Bytes_T × Option PublicVerificationKey × Option Bytes_T) (x x₀ : S)
    (Y : W) (tx : HashAlgorithm × HandshakeData_T) (t : Tr) (m : TLSkeyscheduler_T)
    (tbl : List Bytes_T) (i : ℕ) (hi : tbl[i]? = some (e.ksk x))
    (hsh : server_hello (.SHA256, ae, sa, .X25519, pm, zr) sr sid (e.w Y) = .ok sh)
    (htx : Transcript_add tx sh = (.SHA256, e.tr t)) :
    ∃ m₁, bKemStep rngK (m, tbl) x₀ (.decap i (e.w Y)) = (.dec (.ok (hdl .KEM)), (m₁, tbl)) ∧
      (put_server_hello sh (cr, (.SHA256, ae, sa, .X25519, pm, zr), si, e.ksk x, none, tx)
        m).2 = (derive_hk_handles .SHA256 (hdl .KEM) none (e.hs (ks.th t)) m₁).2 := by
  have hp := parse_server_hello_of_server_hello _ _ _ _ _ hsh
  obtain ⟨m', h1, hc, hs, -⟩ := derive_hk_handles_enc hH
    (HashMap_insert m (hdl .KEM) (e.w (G.exp Y (f x)))).2 (G.exp Y (f x)) (ks.th t)
    (hH.get_insert_self _ _ _)
  refine ⟨(HashMap_insert m (hdl .KEM) (e.w (G.exp Y (f x)))).2, ?_, ?_⟩
  · simp only [bKemStep, hi, hH.decap, set_by_handle, KeySchedule_set, «.keys», «.name»,
      «Handle.alg», «.level»]
  · have hms := derive_hk_ms_enc hH m' ae _ _ hc hs
    rw [h1]
    simp only [hdl] at h1 hms ⊢
    simp only [put_server_hello, «ClientPostClientHello.0», «ClientPostClientHello.1»,
      «ClientPostClientHello.2», «ClientPostClientHello.3», «ClientPostClientHello.4»,
      «ClientPostClientHello.5», hp, htx, «.kem», «.hash», «.aead», hH.decap,
      Transcript_transcript_hash, «.hash_algorithm», «Transcript.transcript»,
      «HandshakeData.0», hH.hash, set_by_handle, KeySchedule_set, Handle, «.name»,
      «Handle.alg», «.level», «.keys», h1, hms]
    cases derive_aead_key_iv .SHA256 ae (TLSnames.CHT, .SHA256, 0) m' <;>
      cases derive_aead_key_iv .SHA256 ae (TLSnames.SHT, .SHA256, 0) m' <;> rfl

end CatCrypt.Crypto.TLS.Bertie.HandleKem
