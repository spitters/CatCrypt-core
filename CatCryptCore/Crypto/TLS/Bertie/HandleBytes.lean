/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.HandleHub
public import CatCryptCore.Crypto.TLS.Bertie.HandleLink
public import CatCryptCore.Crypto.HandleContractInv

/-!
# The key-schedule bound at the extracted Bertie key operations

`bertie_ks_bytes` states the bound of Theorem 4.5 of Brzuska, Delignat-Lavaud, Egger, Fournet,
Kohbrok, Kohlweiss, *Key-schedule security for the TLS 1.3 standard* (ePrint 2021/467), for every
adversary of operations of the extracted Bertie code under the contract `ThreadedViaP`: the
probability that the adversary outputs `true` against the extracted operations differs from the
acceptance of its reduction `bytesRed` in the ideal key-schedule game `hubIdealB` by at most
`tlsT45Bound` at the reduction `(nameLG e a0).simRed ((secL e).simRed (bytesRed T Adv l))`.

The composition has three hops that are equalities of output distributions. The game link
`bertie_game_link` replaces the operations by their handle form at the model provider of the
link. The layer `pubL` of the public constants carries the handle form from the interface
`LQG` to the key interface `PQG` (`run_pub`). The model half of the link `hub_link_model`
identifies the real packages at uniform scalars with `hubNB`, and `hub_t45` bounds `hubNB`
against `hubIdealB`.

## Main definitions

* `pubL` — the layer that answers the writes of public constants and forwards the other queries
* `handleForm` — an adversary of operations with each call replaced by its program
* `bytesRed` — the handle form under `pubL`, an adversary of the key interface

## Main results

* `mStepL_pub`, `run_pub` — the model provider of the link is the step of the real packages
  under `pubL`
* `hGuard_of_lGuard` — a key query of the guard of the link is a query of the guard of the
  identification
* `allQ_handleForm`, `allQ_bytesRed` — the handle form and the reduction ask guarded queries
* `bertie_ks_bytes` — the bound at the extracted operations
-/

@[expose] public section

set_option autoImplicit false
set_option linter.concreteInstances false

open Bertie

namespace CatCrypt.Crypto.TLS.Bertie.HandleBytes

open CatCrypt.Crypto.OracleAdv (AllQ)

open CatCrypt.Crypto CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.HandleContract
open CatCrypt.Crypto.TLS.Bertie.HandleProbe CatCrypt.Crypto.TLS.Bertie.HandleStep
open CatCrypt.Crypto.TLS.Bertie.HandleKem CatCrypt.Crypto.TLS.Bertie.HandleLink
open CatCrypt.Crypto.TLS.Bertie.HandleHub
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open CatCrypt.XDijkstra (Couples Couples_pure Couples_same)
open CatCrypt.Crypto.TLS.KeySchedule (KSName KSF Par bertieLab sodhSource sodhReps xpdPrnt)
open CatCrypt.Crypto.KeySchedule
open Spec

variable {S Sc W Tr Hs VK SK Sig Sec Rng C : Type}

/-! ## The public constants of the link interface -/

/-- **The layer of the public constants**: a write of a public constant is answered by its
handle without a query; a key query and a KEM query are forwarded. -/
def pubL : OProt Unit LQG LAG PQG PAB where
  init := ()
  step _ q :=
    match q with
    | .inl (.inl (.pub c)) => .ret ((), .inl (.inl (.ok (hdl (pubName c)))))
    | .inl (.inl (.key q)) => .query (.inl (.inl q)) fun a => .ret ((), a)
    | .inl (.inr q) => .query (.inl (.inr q)) fun a => .ret ((), a)
    | .inr n => .query (.inr n) fun a => .ret ((), a)

variable [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs]
  [DecidableEq Sec] [BertieDeps]

omit [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec]
  [BertieDeps] in
/-- The model provider of the link is the step of the real packages under `pubL`. -/
theorem mStepL_pub (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (ν : PMF Sc) (st : PSt Sc W Sec)
    (q : LQG) :
    OracleAdv.simOracle pubL.impl (mStepP G ks e ν) ((), st) q =
      (mStepL G ks e ν st q).map fun x => (x.1, ((), x.2)) := by
  rcases q with ((c | q) | q) | n
  · simp [OracleAdv.simOracle, OProt.impl, pubL, OracleAdv.run_ret, mStepOn, lModel,
      PMF.pure_map]
  · simp [OracleAdv.simOracle, OProt.impl, pubL, OracleAdv.bind, OracleAdv.run_query,
      OracleAdv.run_ret, mStepOn, lModel, PMF.pure_map]
  · simp only [OracleAdv.simOracle, OProt.impl, pubL, OracleAdv.bind, OracleAdv.run_query,
      OracleAdv.run_ret, mStepOn, PMF.map_bind, PMF.bind_map, PMF.pure_map, PMF.map_comp,
      Function.comp_def]
    rfl
  · simp [OracleAdv.simOracle, OProt.impl, pubL, OracleAdv.bind, OracleAdv.run_query,
      OracleAdv.run_ret, mStepOn, PMF.pure_map]

omit [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec]
  [BertieDeps] in
/-- **The hop of the public constants.** An adversary of the link interface has, at the model
provider of the link, the output distribution of its form under `pubL` at the step of the real
packages. -/
theorem run_pub {β : Type} (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (ν : PMF Sc)
    (A : OracleAdv LQG LAG β) (st : PSt Sc W Sec) :
    (OracleAdv.run (mStepL G ks e ν) A st).map Prod.fst =
      (OracleAdv.run (mStepP G ks e ν)
        ((A.simulate pubL.impl ()).bind fun x => .ret x.1) st).map Prod.fst := by
  rw [OracleAdv.run_simulate_fst]
  refine run_fst_eq_of_coupled (fun s (t : Unit × PSt Sc W Sec) => t.2 = s) _ _ ?_ A st
    ((), st) rfl
  rintro s ⟨⟨⟩, t⟩ q rfl
  rw [mStepL_pub]
  have hc := couples_map (Couples_same (mStepL G ks e ν t q)) id (fun x => (x.1, ((), x.2)))
    (fun x (y : LAG × Unit × PSt Sc W Sec) => x.1 = y.1 ∧ y.2.2 = x.2)
    (by rintro a _ rfl; exact ⟨rfl, rfl⟩)
  rwa [PMF.map_id] at hc

omit [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec]
  [BertieDeps] in
/-- A key query of the guard of the link satisfies the guard of the identification: the parent
of a name in Bertie's table is its parent in the graph. -/
theorem hGuard_of_lGuard (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (dE : Bytes_T) (q : KQ)
    (hq : LGuard e dE (.key q)) : HGuard e dE (.inl q) := by
  cases q with
  | xtr n h₁ h₂ => exact hq
  | xpd n p args =>
    refine ⟨hq.1, ?_⟩
    obtain ⟨⟨a, rfl, -, -, hl⟩, hp⟩ := hq
    cases n <;> cases a <;> simp_all [KeySchedule_prnt_n, xpdPrnt, nm, xpdLabel]

/-! ## The handle form of an adversary -/

section Reduction

variable {In Out L₁ L₂ : Type} [Inhabited Rng] [Fintype S] [Nonempty S]
  {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C} {dE : Bytes_T} {rngK : S → Rng}
  {R : TLSnames → Prop}
  {rd : BSt → L₂ → L₁} {op : In → L₁ → BSt → PMF ((Out × L₁) × BSt)}

/-- **The handle form** of an adversary of operations under the contract: each call of an
operation is replaced by its program. -/
def handleForm (T : ThreadedViaP (bStepL rngK) (LPGuard e dE R) rd op)
    (Adv : OracleAdv In Out Bool) (l : L₂) : OracleAdv LQG LAG Bool :=
  (Adv.simulate (fun l i => T.prog i l) l).bind fun x => .ret x.1

/-- **The reduction** of an adversary of operations under the contract to the key interface
`PQG`: its handle form under the layer of the public constants. -/
def bytesRed (T : ThreadedViaP (bStepL rngK) (LPGuard e dE R) rd op)
    (Adv : OracleAdv In Out Bool) (l : L₂) : OracleAdv PQG PAB Bool :=
  pubL.simRed (handleForm T Adv l)

omit [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- The handle form asks queries of the guard of the link. -/
theorem allQ_handleForm (T : ThreadedViaP (bStepL rngK) (LPGuard e dE R) rd op)
    (Adv : OracleAdv In Out Bool) (l : L₂) : AllQ (LPGuard e dE R) (handleForm T Adv l) :=
  AllQ.bind
    (AllQ.simulate (P := fun _ => True) (fun s q _ => T.guard q s) (AllQ.true_pred Adv) l)
    fun _ => trivial

omit [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- The reduction asks queries of the guard of the identification, when the names read by the
contract are those of the output names `O`. -/
theorem allQ_bytesRed (O : KSName → Bool)
    (T : ThreadedViaP (bStepL rngK) (LPGuard e dE fun n => O (nm n) = true) rd op)
    (Adv : OracleAdv In Out Bool) (l : L₂) : AllQ (HGuardG e dE O) (bytesRed T Adv l) := by
  refine AllQ.bind (AllQ.simulate (P := LPGuard e dE fun n => O (nm n) = true) ?_
    (allQ_handleForm T Adv l) ()) fun _ => trivial
  rintro ⟨⟩ (((c | q) | q) | n) hq
  · trivial
  · exact ⟨hGuard_of_lGuard e dE q hq, fun _ => trivial⟩
  · exact ⟨hq, fun _ => trivial⟩
  · exact ⟨hq, fun _ => trivial⟩

end Reduction

/-! ## The bound at the extracted operations -/

variable [Inhabited Rng] [Fintype C] [Nonempty C] {G : DHGroup Sc W} {f : S → Sc}
  {Sg : PSigScheme Tr VK SK Sig} {ks : TlsKS W Tr Hs Sec}
  {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}
  [Fintype Sec] [Nonempty Sec] [Fintype Hs] [Nonempty Hs]

/-- **The key-schedule bound at the extracted Bertie key operations.** Let `op` be operations
of the extracted code under the contract `ThreadedViaP` at the provider of the extraction
`bStepL rngK` and the guard `LPGuard e dE`, with reads at the output names `O`, let the coins
map to uniform scalars, and let the store `m₀` be related to the empty state of the real
packages. For every adversary `Adv` of the operations, the probability that `Adv` outputs `true`
differs from the acceptance of the reduction `bytesRed T Adv l` in the ideal key-schedule game
`hubIdealB` by at most the bound of Theorem 4.5 of BDEFKK at the reduction
`(nameLG e a0).simRed ((secL e).simRed (bytesRed T Adv l))`. -/
theorem bertie_ks_bytes {In Out L₁ L₂ : Type} [Fintype S] [Nonempty S]
    (hH : BertieHom G f Sg ks e) (hwE : WExpResp G e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (rngK : S → Rng)
    (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    (hν : (PMF.uniformFintype S).map f = PMF.uniformFintype Sc) (zero : Sec) (a0 : Hs)
    (u : PMF Sec) (O : KSName → Bool)
    {rd : BSt → L₂ → L₁} {op : In → L₁ → BSt → PMF ((Out × L₁) × BSt)}
    (T : ThreadedViaP (bStepL rngK) (LPGuard e dE fun n => O (nm n) = true) rd op)
    (Adv : OracleAdv In Out Bool) (l : L₂) (m₀ : TLSkeyscheduler_T)
    (hm₀ : KRel e m₀ (⟨fun _ => Option.none, Option.none⟩ : KSt W Sec)) :
    absDiff
        (((OracleAdv.run
          (fun (t : L₁ × BSt) i => (op i t.1 t.2).map fun x => (x.1.1, (x.1.2, x.2)))
          Adv (rd (m₀, []) l, (m₀, []))).map Prod.fst) true)
        ((hubIdealB G ks e zero a0 u O).accept (bytesRed T Adv l)) ≤
      tlsT45Bound (bertiePar G ks zero a0 u O) (sodhReps G ks.ext u)
        ((nameLG e a0).simRed ((secL e).simRed (bytesRed T Adv l))) := by
  have h1 := bertie_game_link hH hwE dE hdE rngK hkg hen T Adv l (m₀, [])
    ((⟨fun _ => Option.none, Option.none⟩ : KSt W Sec), []) ⟨hm₀, [], rfl, rfl⟩
  rw [hν] at h1
  have h2 := run_pub G ks e (PMF.uniformFintype Sc) (handleForm T Adv l)
    ((⟨fun _ => Option.none, Option.none⟩ : KSt W Sec), [])
  have h3 := hub_link_model (G := G) (ks := ks) dE zero a0 u O (bytesRed T Adv l)
    (allQ_bytesRed O T Adv l)
  have h4 := hub_t45 G ks e zero a0 u O (bytesRed T Adv l)
  rw [h1]
  change absDiff (((OracleAdv.run (mStepL G ks e (PMF.uniformFintype Sc)) (handleForm T Adv l)
    _).map Prod.fst) true) _ ≤ _
  rw [h2]
  change absDiff (((OracleAdv.run (mStepP G ks e (PMF.uniformFintype Sc)) (bytesRed T Adv l)
    _).map Prod.fst) true) _ ≤ _
  rw [h3]
  exact h4

end CatCrypt.Crypto.TLS.Bertie.HandleBytes
