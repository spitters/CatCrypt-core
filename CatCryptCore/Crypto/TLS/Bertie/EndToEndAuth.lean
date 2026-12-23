/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.EndToEnd
public import CatCryptCore.Crypto.TLS.Bertie.HandleMac

/-!
# The end-to-end bound of Bertie at contracts with signing and MAC queries

A contract at the provider of the extraction with a signing-key table and MAC queries
(`bStepS (bStepLM rngK) e`) is turned into a contract at the provider `bStepL rngK` with reads at
the handshake traffic secrets `CHT` and `SHT`; `tls_bertie_e2e` then applies with the same bound.

Two program transformations over oracle programs with extra queries on the right summand do the
work: `inlRand` answers them by a sample at a fixed side state, `inlRead` by a query of the base
provider followed by a function of its answer. The runs agree with the runs at the extended
provider (`run_inlRand`, `run_inlRead`). At Bertie a signing query is sampled from `bSign` at the
key table, and a MAC query is the read of its name followed by `bMac` on the bytes read.

## Main definitions

* `OracleAdv.inlRand`, `OracleAdv.inlRead`: right queries answered by sampling, or by a base
  query and a function of its answer.
* `AuthModel.authProg`: a program with signing and MAC queries as a program at `bStepL`.
* `AuthModel.RA`: a read set with `CHT` and `SHT` added.
* `AuthModel.authP`: a contract with signing and MAC queries as a contract at `bStepL` with reads
  at `RA R`.

## Main results

* `OracleAdv.run_inlRand`, `OracleAdv.run_inlRead`: the runs of the transformed programs.
* `AuthModel.run_authProg`, `AuthModel.authP_handleOp`: the operations of `authP` are the runs of
  the programs of the contract.
* `tls_bertie_e2e_auth`: the end-to-end bound at a contract with signing and MAC queries.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.concreteInstances false

open Bertie

namespace CatCrypt.Crypto.OracleAdv

section Inline

variable {Q A Q' A' S₁ Λ β : Type}

/-- A program of `(Q ⊕ Q', A ⊕ A')` as a program of `(Q, A)`: a right query `q` is answered by a
sample of `h q`. -/
def inlRand (h : Q' → PMF A') : OracleAdv (Q ⊕ Q') (A ⊕ A') β → OracleAdv Q A β
  | .ret b => .ret b
  | .rand p k => .rand p fun x => inlRand h (k x)
  | .query (.inl q) k => .query q fun a => inlRand h (k (.inl a))
  | .query (.inr q) k => .rand (h q) fun a => inlRand h (k (.inr a))

/-- **The run at a provider with a side state that answers right queries by sampling** is the run
of the program with the samples inlined, at the base provider. -/
theorem run_inlRand (b₀ : S₁ → Q → PMF (A × S₁))
    (st : S₁ × Λ → Q ⊕ Q' → PMF ((A ⊕ A') × (S₁ × Λ)))
    (hl : ∀ s t q, st (s, t) (.inl q) = (b₀ s q).map fun x => (.inl x.1, (x.2, t)))
    (h : Λ → Q' → PMF A')
    (hr : ∀ s t q, st (s, t) (.inr q) = (h t q).map fun a => (.inr a, (s, t)))
    (p : OracleAdv (Q ⊕ Q') (A ⊕ A') β) (s : S₁) (t : Λ) :
    OracleAdv.run st p (s, t) =
      (OracleAdv.run b₀ (inlRand (h t) p) s).map fun x => (x.1, (x.2, t)) := by
  induction p generalizing s with
  | ret b => simp [inlRand, OracleAdv.run_ret, PMF.pure_map]
  | rand p k ih => simp only [inlRand, OracleAdv.run_rand, ih, PMF.map_bind]
  | query q k ih =>
    rcases q with q | q
    · simp only [inlRand, OracleAdv.run_query, hl, PMF.bind_map, Function.comp_def, ih,
        PMF.map_bind]
    · simp only [inlRand, OracleAdv.run_query, OracleAdv.run_rand, hr, PMF.bind_map,
        Function.comp_def, ih, PMF.map_bind]

/-- The program with the samples inlined asks the left queries of the program. -/
theorem allQ_inlRand {G : Q ⊕ Q' → Prop} {G₀ : Q → Prop} (hG : ∀ q, G (.inl q) → G₀ q)
    (h : Q' → PMF A') (p : OracleAdv (Q ⊕ Q') (A ⊕ A') β) (hp : AllQ G p) :
    AllQ G₀ (inlRand h p) := by
  induction p with
  | ret b => simp [inlRand, AllQ]
  | rand p k ih => exact fun x => ih x (hp x)
  | query q k ih =>
    rcases q with q | q
    · exact ⟨hG _ hp.1, fun a => ih _ (hp.2 _)⟩
    · exact fun a => ih _ (hp.2 _)

/-- A program of `(Q ⊕ Q', A ⊕ A')` as a program of `(Q, A)`: a right query `q` is the base query
`rq q`, and its answer is `an q` of the base answer. -/
def inlRead (rq : Q' → Q) (an : Q' → A → A') : OracleAdv (Q ⊕ Q') (A ⊕ A') β → OracleAdv Q A β
  | .ret b => .ret b
  | .rand p k => .rand p fun x => inlRead rq an (k x)
  | .query (.inl q) k => .query q fun a => inlRead rq an (k (.inl a))
  | .query (.inr q) k => .query (rq q) fun a => inlRead rq an (k (.inr (an q a)))

/-- **The run at a provider that answers a right query by a function of a base step** is the run
of the program with the base queries inlined, at the base provider. -/
theorem run_inlRead (b₀ : S₁ → Q → PMF (A × S₁)) (st : S₁ → Q ⊕ Q' → PMF ((A ⊕ A') × S₁))
    (hl : ∀ s q, st s (.inl q) = (b₀ s q).map fun x => (.inl x.1, x.2))
    (rq : Q' → Q) (an : Q' → A → A')
    (hr : ∀ s q, st s (.inr q) = (b₀ s (rq q)).map fun x => (.inr (an q x.1), x.2))
    (p : OracleAdv (Q ⊕ Q') (A ⊕ A') β) (s : S₁) :
    OracleAdv.run st p s = OracleAdv.run b₀ (inlRead rq an p) s := by
  induction p generalizing s with
  | ret b => rfl
  | rand p k ih => simp only [inlRead, OracleAdv.run_rand, ih]
  | query q k ih =>
    rcases q with q | q
    · simp only [inlRead, OracleAdv.run_query, hl, PMF.bind_map, Function.comp_def, ih]
    · simp only [inlRead, OracleAdv.run_query, hr, PMF.bind_map, Function.comp_def, ih]

/-- The program with the base queries inlined asks queries of `G₀`, when the left queries of `G`
are in `G₀` and the base query of a right query of `G` is in `G₀`. -/
theorem allQ_inlRead {G : Q ⊕ Q' → Prop} {G₀ : Q → Prop} (rq : Q' → Q) (an : Q' → A → A')
    (hG : ∀ q, G (.inl q) → G₀ q) (hG' : ∀ q, G (.inr q) → G₀ (rq q))
    (p : OracleAdv (Q ⊕ Q') (A ⊕ A') β) (hp : AllQ G p) : AllQ G₀ (inlRead rq an p) := by
  induction p with
  | ret b => simp [inlRead, AllQ]
  | rand p k ih => exact fun x => ih x (hp x)
  | query q k ih =>
    rcases q with q | q
    · exact ⟨hG _ hp.1, fun a => ih _ (hp.2 _)⟩
    · exact ⟨hG' _ hp.1, fun a => ih _ (hp.2 _)⟩

end Inline

end CatCrypt.Crypto.OracleAdv

namespace CatCrypt.Crypto.TLS.Bertie.AuthModel

open CatCrypt.Crypto.OracleAdv (AllQ inlRand inlRead run_inlRand run_inlRead allQ_inlRand
  allQ_inlRead)
open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.HandleContract
open CatCrypt.Crypto.TLS.Bertie
open CatCrypt.Crypto.TLS.Bertie.HandleProbe CatCrypt.Crypto.TLS.Bertie.HandleStep
open CatCrypt.Crypto.TLS.Bertie.HandleKem CatCrypt.Crypto.TLS.Bertie.HandleLink
open CatCrypt.Crypto.TLS.Bertie.HandleHub CatCrypt.Crypto.TLS.Bertie.HandleBytes
open CatCrypt.Crypto.TLS.Bertie.E2E
open CatCrypt.Crypto.TLS.Bertie.HandleMac CatCrypt.Crypto.TLS.Bertie.HandleSig
open CatCrypt.Crypto.TLS.KeySchedule (KSName)
open CatCrypt.Crypto.KeySchedule
open Spec

variable {S Sc W Tr Hs VK SK Sig Sec Rng C : Type}

variable [BertieDeps] [Inhabited Rng] [Fintype C] [Nonempty C] [Fintype S] [Nonempty S]
  {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C} {ks : TlsKS W Tr Hs Sec} {dE : Bytes_T}
  {rngK : S → Rng} {In Out L₁ L₂ β : Type}

/-- The read of a MAC query: the name of its traffic secret. -/
def macRq : MacQ → LQG
  | .tag n _ => .inr n
  | .vrf n _ _ => .inr n

/-- The answer of a MAC query from the answer of its read: `bMac` at the bytes read. -/
noncomputable def macAn (q : MacQ) (a : LAG) : MacA :=
  bMac (fun _ => match a with
    | .inr v => v
    | .inl _ => none) q

/-- **A MAC query of the provider of the extraction is its read followed by `bMac`.** -/
theorem bStepLM_inr (rngK : S → Rng) (s : BSt) (q : MacQ) :
    bStepLM rngK s (.inr q) =
      (bStepL rngK s (macRq q)).map fun x => (.inr (macAn q x.1), x.2) := by
  cases q <;> simp [bStepM, bStepOn, macRq, macAn, bMac, PMF.pure_map]

/-- **The program without signing and MAC queries** at the key table `tbl`: a signing query is a
sample of `bSign e tbl`, a MAC query is the read of its name followed by `bMac`. -/
noncomputable def authProg (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (tbl : List Bytes_T)
    (p : OracleAdv ((LQG ⊕ MacQ) ⊕ SigQ) ((LAG ⊕ MacA) ⊕ SigA) β) : OracleAdv LQG LAG β :=
  inlRead macRq macAn (inlRand (bSign e tbl) p)

/-- **The run at the provider with signing and MAC queries is the run of `authProg` at
`bStepL`**, with the key table kept. -/
theorem run_authProg (tbl : List Bytes_T)
    (p : OracleAdv ((LQG ⊕ MacQ) ⊕ SigQ) ((LAG ⊕ MacA) ⊕ SigA) β) (s : BSt) :
    OracleAdv.run (bStepS (bStepLM rngK) e) p (s, tbl) =
      (OracleAdv.run (bStepL rngK) (authProg e tbl p) s).map fun x => (x.1, (x.2, tbl)) := by
  rw [run_inlRand (bStepLM rngK) (bStepS (bStepLM rngK) e) (fun _ _ _ => rfl)
    (fun t q => bSign e t q) (fun _ _ _ => rfl) p s tbl,
    run_inlRead (bStepL rngK) (bStepLM rngK) (fun _ _ => rfl) macRq macAn (bStepLM_inr rngK)]
  rfl

/-- The read set with the handshake traffic secrets added. -/
def RA (R : TLSnames → Prop) (n : TLSnames) : Prop := R n ∨ n = .CHT ∨ n = .SHT

omit [BertieDeps] [Inhabited Rng] [Fintype C] [Nonempty C] [Fintype S] [Nonempty S] in
/-- A read of `RA R` avoids the record names when the reads of `R` do. -/
theorem ra_ne {R : TLSnames → Prop} (hR : ∀ n, R n → nm n ≠ .CAT ∧ nm n ≠ .SAT) (n : TLSnames)
    (hn : RA R n) : nm n ≠ .CAT ∧ nm n ≠ .SAT := by
  rcases hn with h | rfl | rfl
  · exact hR n h
  · simp [nm]
  · simp [nm]

omit [Fintype S] [Nonempty S] in
/-- `authProg` asks queries of the link guard with reads at `RA R`, for a program whose
non-signing queries satisfy the guard with MAC queries. -/
theorem allQ_authProg (R : TLSnames → Prop) (tbl : List Bytes_T)
    {G : (LQG ⊕ MacQ) ⊕ SigQ → Prop} (hG : ∀ q, G (.inl q) → LMGuard e dE R q)
    (p : OracleAdv ((LQG ⊕ MacQ) ⊕ SigQ) ((LAG ⊕ MacA) ⊕ SigA) β) (hp : AllQ G p) :
    AllQ (LPGuard e dE (RA R)) (authProg e tbl p) := by
  refine allQ_inlRead (G := LMGuard e dE R) macRq macAn ?_ ?_ _ (allQ_inlRand hG _ p hp)
  · rintro ((q | q) | n) hq <;> first | exact hq | exact ⟨hq.1, Or.inl hq.2⟩
  · rintro (⟨n, th⟩ | ⟨n, th, vd⟩) hq <;> exact ⟨getGuard_of_mac hq.1, Or.inr hq.1⟩

/-- **A contract at the provider with signing and MAC queries as a contract at `bStepL` with
reads at `RA R`**, at the key table `tbl`, for a contract whose guard `G` implies the guard with
signing and MAC queries: the programs are `authProg` of the programs, and the operations are
their runs. -/
noncomputable def authP {R : TLSnames → Prop} {G : (LQG ⊕ MacQ) ⊕ SigQ → Prop}
    (hG : ∀ q, G q → sGuardOn (LMGuard e dE R) ks e q)
    {Inv : BSt × List Bytes_T → L₂ → Prop} {rd : BSt × List Bytes_T → L₂ → L₁}
    {op : In → L₁ → BSt × List Bytes_T → PMF ((Out × L₁) × (BSt × List Bytes_T))}
    (T : ThreadedViaI (bStepS (bStepLM rngK) e) G Inv rd op) (tbl : List Bytes_T) :
    ThreadedViaP (bStepL rngK) (LPGuard e dE (RA R)) (fun _ (l : L₂) => l)
      (fun i l s => OracleAdv.run (bStepL rngK) (authProg e tbl (T.prog i l)) s) where
  prog i l := authProg e tbl (T.prog i l)
  guard i l := allQ_authProg R tbl (fun q h => hG (.inl q) h) _ (T.guard i l)
  sim _ _ _ := (PMF.map_id _).symm

/-- **The operations of `authP` are the runs of the programs of the contract** at the provider
with signing and MAC queries, at the key table `tbl`. -/
theorem authP_handleOp {R : TLSnames → Prop} {G : (LQG ⊕ MacQ) ⊕ SigQ → Prop}
    (hG : ∀ q, G q → sGuardOn (LMGuard e dE R) ks e q)
    {Inv : BSt × List Bytes_T → L₂ → Prop} {rd : BSt × List Bytes_T → L₂ → L₁}
    {op : In → L₁ → BSt × List Bytes_T → PMF ((Out × L₁) × (BSt × List Bytes_T))}
    (T : ThreadedViaI (bStepS (bStepLM rngK) e) G Inv rd op)
    (tbl : List Bytes_T) (i : In) (l : L₂) (s : BSt) :
    OracleAdv.run (bStepS (bStepLM rngK) e) (T.prog i l) (s, tbl) =
      (OracleAdv.run (bStepL rngK) ((authP hG T tbl).prog i l) s).map
        fun x => (x.1, (x.2, tbl)) :=
  run_authProg tbl (T.prog i l) s

end CatCrypt.Crypto.TLS.Bertie.AuthModel

namespace CatCrypt.Crypto.TLS.Bertie

open CatCrypt.Core CatCrypt.Prob CatCrypt.NonUniform CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.HandleContract
open CatCrypt.Crypto.AKE.RecordView
open CatCrypt.Crypto.TLS.Bertie.HandleProbe CatCrypt.Crypto.TLS.Bertie.HandleStep
open CatCrypt.Crypto.TLS.Bertie.HandleKem CatCrypt.Crypto.TLS.Bertie.HandleLink
open CatCrypt.Crypto.TLS.Bertie.HandleHub CatCrypt.Crypto.TLS.Bertie.HandleBytes
open CatCrypt.Crypto.TLS.Bertie.RecordBound CatCrypt.Crypto.TLS.Bertie.RecordLink
open CatCrypt.Crypto.TLS.Bertie.RecordMulti CatCrypt.Crypto.TLS.Bertie.RecordMultiLink
open CatCrypt.Crypto.TLS.Bertie.E2E
open CatCrypt.Crypto.TLS.Bertie.HandleMac CatCrypt.Crypto.TLS.Bertie.HandleSig
open CatCrypt.Crypto.TLS.Bertie.AuthModel
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open CatCrypt.Crypto.TLS.KeySchedule (KSName sodhReps)
open CatCrypt.Crypto.KeySchedule
open Spec
open scoped ENNReal

variable {S Sc W Tr Hs VK SK Sig Sec Rng C : Type}
variable {Pt Ct N Hd Kt V β : Type} [SampleableType Pt] [SampleableType Ct] [SampleableType N]
  [SampleableType Kt] [Fintype Sec] [Nonempty Sec] [DecidableEq Hd]
  [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec]
  [BertieDeps] [Inhabited Rng] [Fintype C] [Nonempty C] {G : DHGroup Sc W} {f : S → Sc}
  {Sg : PSigScheme Tr VK SK Sig} {ks : TlsKS W Tr Hs Sec}
  {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C} {In Out L₁ L₂ : Type} {R : TLSnames → Prop}

/-- **TLS 1.3 over Bertie, end to end, at a contract with signing and MAC queries.** For
operations under a contract `ThreadedViaI` at the provider of the extraction with a signing-key
table and MAC queries (`bStepS (bStepLM rngK) e`), whose guard `GA` implies the guard of signing,
MAC and link queries at the read set `R`, and every key table `tbl`: the bound of
`tls_bertie_e2e` at the contract `authP hGA T tbl`, whose reads are at `RA R`.

The statement claims no authentication. Its deviations from an authenticated key exchange: the
signatures are real ones, sampled from `bSign e tbl` under the keys of the table `tbl` in both
games; the MACs are real HMACs under the finished keys of the secrets at `CHT` and `SHT`, which
the read set `RA R` reveals to the adversary, so `CHT` and `SHT` are output names of `O` (`hOh`);
and the order in which the operations of a summed contract may be called is a constraint of its
guard `GA`, which this statement does not inspect. -/
theorem tls_bertie_e2e_auth [Fintype S] [Nonempty S] [Fintype Hs] [Nonempty Hs]
    (hH : BertieHom G f Sg ks e) (hwE : WExpResp G e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (rngK : S → Rng)
    (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    (zero : Sec) (a0 : Hs)
    (O : KSName → Bool) (hO : O .CAT = true ∧ O .SAT = true)
    (hOh : O .CHT = true ∧ O .SHT = true)
    (hRO : ∀ n, R n → O (nm n) = true) (hRn : ∀ n, R n → nm n ≠ .CAT ∧ nm n ≠ .SAT)
    {D : AEADDef Pt Ct (N × Hd) Kt} {hd : Hd} {tk : Sec → Kt × N}
    {er : BertieRecEnc Pt Ct N Hd Kt} (hR : BertieRecordHom D hd tk e er) (nce : N → ℕ → N)
    (L : ℕ) (hn : ∀ iv, Set.InjOn (nce iv) (Set.Iio L))
    (hhd : er.hd hd = recHdr (er.plen + 17)) (hnE : NonceEnc er nce L)
    (hL : L < 2 ^ 64) (q : ℕ) (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V)
    (dist : β → V → Bool)
    {GA : (LQG ⊕ MacQ) ⊕ SigQ → Prop} (hGA : ∀ q, GA q → sGuardOn (LMGuard e dE R) ks e q)
    {Inv : BSt × List Bytes_T → L₂ → Prop} {rd : BSt × List Bytes_T → L₂ → L₁}
    {op : In → L₁ → BSt × List Bytes_T → PMF ((Out × L₁) × (BSt × List Bytes_T))}
    (T : ThreadedViaI (bStepS (bStepLM rngK) e) GA Inv rd op) (tbl : List Bytes_T)
    (Adv : OracleAdv (In ⊕ Unit) (Out ⊕ Bool) β) (l : L₂)
    {n : ℕ} (hq : (bytesRedQ a0 (authP hGA T tbl) Adv l).IsQueryBound n)
    {nd : ℕ} (hnd : (handleFormQ (authP hGA T tbl) Adv l).IsQueryBoundBy drawsQ nd)
    (m₀ : TLSkeyscheduler_T)
    (hm₀ : KRel e m₀ (⟨fun _ => Option.none, Option.none⟩ : KSt W Sec)) :
    absDiff ((recRealBytesQ q er hd L Sch dist a0 (authP hGA T tbl) Adv l m₀) true)
        ((hubIdealQ G ks e zero a0 (PMF.uniformFintype Sec) O).accept
          (recRedQ q D tk nce hd L Sch dist (some q) (bytesRedQ a0 (authP hGA T tbl) Adv l))) ≤
      nd * tvDist (ofPMF ((PMF.uniformFintype S).map f)) (ofPMF (PMF.uniformFintype Sc)) +
        (tlsT45Bound (bertiePar G ks zero a0 (PMF.uniformFintype Sec) O)
          (sodhReps G ks.ext (PMF.uniformFintype Sec))
          ((nameLQ e a0).simRed
            (recRedQ q D tk nce hd L Sch dist Option.none
              (bytesRedQ a0 (authP hGA T tbl) Adv l))) +
        freshTermQ Sec (n + 2 * q) +
        ∑ i ∈ Finset.range q, recBound D tk nce hd L
          (recSchQ q D tk nce hd L Sch
            (outDist (hubIdealQ G ks e zero a0 (PMF.uniformFintype Sec) O)
              (readRedQ q (bytesRedQ a0 (authP hGA T tbl) Adv l))) i)
          (recDistQ q D tk nce hd L Sch dist i)) :=
  tls_bertie_e2e hH hwE dE hdE rngK hkg hen zero a0 O hO
    (fun n hn => by
      rcases hn with h | rfl | rfl
      · exact hRO n h
      · exact hOh.1
      · exact hOh.2)
    (ra_ne hRn) hR nce L hn hhd hnE hL q Sch dist (authP hGA T tbl) Adv l hq hnd m₀ hm₀

end CatCrypt.Crypto.TLS.Bertie
