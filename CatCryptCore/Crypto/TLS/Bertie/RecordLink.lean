/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.RecordBound

/-!
# The link of the record game at the extracted Bertie code to the key-schedule game

The game `recRealBytes` runs an adversary of key operations at the extracted code, then
`derive_app_keys` at the handles of `CAT` and `SAT` on the final store, then the view of a record
schedule against Bertie's record layer. `rec_link` identifies it with the acceptance, in the real
key-schedule game with the read query `hubNG`, of the reduction `recRedG` at the reduction of the
adversary to the key interface.

The proof composes four couplings of runs, each at the relation of the final states, so that a
tail that reads the final state passes through them (`bind_eq_of_couples`).

## Main definitions

* `readsG`, `readRedG`, `recRedG` — the read of `CAT` and `SAT` and the record view after an
  adversary of the key interface with the read query
* `bytesTail` — the output bit of the game at the extracted code from the final store

## Main results

* `threaded_run_coupled`, `ops_mStepL_coupled` — the operations under the contract and the
  handle form at a related provider, with related final provider states
* `run_pub_coupled` — the model provider of the link and the step of the real packages under
  `pubL`, with equal final states
* `mStepP_hubNB_coupled` — the real packages and `hubNB`, with final states in `HubRelB`
* `run_secL` — the run in `hubNG` under `secL` as the run in `hubNB`
* `hubNG_get`, `hubNG_reads` — the read of `hubNG` at a state related to the real packages
* `derive_app_keys_enc`, `bertieRec_viewAt`, `bytesTail_eq` — `derive_app_keys` and the record
  view at a store related to the real packages
* `rec_link` — the game at the extracted code is the acceptance of `recRedG` in `hubNG`
-/

@[expose] public section

set_option autoImplicit false
set_option linter.concreteInstances false

open Bertie

namespace CatCrypt.Crypto.TLS.Bertie.RecordLink

open CatCrypt.Crypto.OracleAdv (AllQ)

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.HandleContract
open CatCrypt.Crypto.AKE.RecordView
open CatCrypt.Crypto.AKE.TLSSquare (TKey)
open CatCrypt.Crypto.TLS.Bertie
open CatCrypt.Crypto.TLS.Bertie.HandleProbe CatCrypt.Crypto.TLS.Bertie.HandleStep
open CatCrypt.Crypto.TLS.Bertie.HandleKem CatCrypt.Crypto.TLS.Bertie.HandleLink
open CatCrypt.Crypto.TLS.Bertie.HandleHub CatCrypt.Crypto.TLS.Bertie.HandleBytes
open CatCrypt.Crypto.TLS.Bertie.RecordBound
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open CatCrypt.XDijkstra (Couples Couples_pure Couples_same Couples_bind)
open CatCrypt.Crypto.TLS.KeySchedule (KSName KSF Par bertieLab sodhSource sodhReps xpdPrnt)
open CatCrypt.Crypto.KeySchedule
open Spec
open scoped ENNReal

/-! ## Runs, couplings and tails -/

section Runs

/-- Coupled distributions followed by tails that agree at related points are equal. -/
theorem bind_eq_of_couples {X Y γ : Type} {μ : PMF X} {ν : PMF Y} {R : X → Y → Prop}
    (h : Couples μ ν R) (F : X → PMF γ) (F' : Y → PMF γ) (hF : ∀ x y, R x y → F x = F' y) :
    μ.bind F = ν.bind F' := by
  have hc := couples_map
    (Couples_bind (f := F) (g := F') (S := (· = ·)) h fun a b hab => by
      rw [hF a b hab]; exact Couples_same _)
    (fun c : γ => (c, ())) (fun c : γ => (c, ())) (fun x y => x.1 = y.1 ∧ True)
    (fun x y hxy => ⟨hxy, trivial⟩)
  have := map_fst_eq_of_couples (T := fun (_ _ : Unit) => True) hc
  rw [PMF.map_comp, PMF.map_comp] at this
  exact (PMF.map_id _).symm.trans (this.trans (PMF.map_id _))

/-- The run of a simulated adversary with its simulation state dropped, with the final state of
the oracle. -/
theorem run_simFst {Q A Q' A' α σ U : Type} (impl : σ → Q → OracleAdv Q' A' (A × σ))
    (O : U → Q' → PMF (A' × U)) (B : OracleAdv Q A α) (s : σ) (u : U) :
    OracleAdv.run O ((B.simulate impl s).bind fun x => .ret x.1) u =
      (OracleAdv.run (OracleAdv.simOracle impl O) B (s, u)).map fun x => (x.1, x.2.2) := by
  rw [OracleAdv.run_bind, OracleAdv.run_simulate]
  simp only [PMF.bind_map, Function.comp_def]
  exact PMF.bind_pure_comp (fun x : α × σ × U => (x.1, x.2.2)) _

/-- **The free theorem at the game with the final provider states.** An adversary of the
operations under the contract `ThreadedViaP` and its handle form at a provider related by
per-query couplings have coupled runs, at equal outputs and related provider states. -/
theorem threaded_run_coupled {Q A In Out L₁ L₂ S₁ S₂ β : Type} {Gd : Q → Prop}
    {R : S₁ → S₂ → Prop} {st₁ : S₁ → Q → PMF (A × S₁)} {st₂ : S₂ → Q → PMF (A × S₂)}
    {rd : S₁ → L₂ → L₁} {op : In → L₁ → S₁ → PMF ((Out × L₁) × S₁)}
    (C : ThreadedViaP st₁ Gd rd op)
    (h : ∀ s₁ s₂ q, Gd q → R s₁ s₂ →
      Couples (st₁ s₁ q) (st₂ s₂ q) (fun x y => x.1 = y.1 ∧ R x.2 y.2))
    (Adv : OracleAdv In Out β) (l : L₂) (s₁ : S₁) (s₂ : S₂) (hR : R s₁ s₂) :
    Couples
      (OracleAdv.run (fun (t : L₁ × S₁) i => (op i t.1 t.2).map fun x => (x.1.1, (x.1.2, x.2)))
        Adv (rd s₁ l, s₁))
      (OracleAdv.run st₂ ((Adv.simulate (fun l i => C.prog i l) l).bind fun x => .ret x.1) s₂)
      (fun x y => x.1 = y.1 ∧ R x.2.2 y.2) := by
  rw [run_simFst]
  have hc := couples_map (run_coupled
    (fun (t₁ : L₁ × S₁) (t₂ : L₂ × S₂) => t₁.1 = rd t₁.2 t₂.1 ∧ R t₁.2 t₂.2)
    (fun (t : L₁ × S₁) i => (op i t.1 t.2).map fun x => (x.1.1, (x.1.2, x.2)))
    (OracleAdv.simOracle (fun l i => C.prog i l) st₂) ?_ Adv
    (rd s₁ l, s₁) (l, s₂) ⟨rfl, hR⟩) id (fun x => (x.1, x.2.2))
    (fun x (y : β × S₂) => x.1 = y.1 ∧ R x.2.2 y.2) (fun x y hxy => ⟨hxy.1, hxy.2.2⟩)
  · rwa [PMF.map_id] at hc
  rintro ⟨l₁, t₁⟩ ⟨l₂, t₂⟩ i ⟨hl, hT⟩
  obtain rfl : l₁ = rd t₁ l₂ := hl
  simp only [OracleAdv.simOracle, C.sim, PMF.map_comp]
  refine couples_map (run_coupledOn R st₁ st₂ h (C.prog i l₂) (C.guard i l₂) t₁ t₂ hT) _ _ _ ?_
  rintro x y ⟨hxy, hS⟩
  exact ⟨congrArg Prod.fst hxy, congrArg (fun z : Out × L₂ => rd x.2 z.2) hxy, hS⟩

end Runs

variable {S Sc W Tr Hs VK SK Sig Sec Rng C : Type}

variable [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs]
  [DecidableEq Sec] [BertieDeps]

/-! ## The four couplings from the extracted code to the key-schedule game -/

section Steps

variable [Inhabited Rng] [Fintype C] [Nonempty C] {G : DHGroup Sc W} {f : S → Sc}
  {Sg : PSigScheme Tr VK SK Sig} {ks : TlsKS W Tr Hs Sec}
  {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}

omit [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- **Step 1, the extracted operations to the model provider of the link.** The run of an
adversary of operations under the contract at the provider of the extraction and the run of its
handle form at the model provider `mStepL` are coupled, at equal outputs and provider states
related by `PRel`. -/
theorem ops_mStepL_coupled {In Out L₁ L₂ β : Type} [Fintype S] [Nonempty S]
    (hH : BertieHom G f Sg ks e) (hwE : WExpResp G e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (rngK : S → Rng)
    (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    {R : TLSnames → Prop} {rd : BSt → L₂ → L₁} {op : In → L₁ → BSt → PMF ((Out × L₁) × BSt)}
    (T : ThreadedViaP (bStepL rngK) (LPGuard e dE R) rd op) (Adv : OracleAdv In Out β) (l : L₂)
    (s : BSt) (st : PSt Sc W Sec) (hR : PRel f e s st) :
    Couples
      (OracleAdv.run (fun (t : L₁ × BSt) i => (op i t.1 t.2).map fun x => (x.1.1, (x.1.2, x.2)))
        Adv (rd s l, s))
      (OracleAdv.run (mStepL G ks e ((PMF.uniformFintype S).map f))
        ((Adv.simulate (fun l i => T.prog i l) l).bind fun x => .ret x.1) st)
      (fun x y => x.1 = y.1 ∧ PRel f e x.2.2 y.2) :=
  threaded_run_coupled T
    (fun s₁ s₂ q hq hR' => lpStepSim hH hwE dE hdE rngK hkg hen s₁ s₂ q hq hR') Adv l s st hR

omit [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec]
  [BertieDeps] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- **Step 2, the public constants.** The run of an adversary of the link interface at the model
provider `mStepL` and the run of its form under `pubL` at the step of the real packages are
coupled, at equal outputs and equal states. -/
theorem run_pub_coupled {β : Type} (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (ν : PMF Sc)
    (A : OracleAdv LQG LAG β) (st : PSt Sc W Sec) :
    Couples (OracleAdv.run (mStepL G ks e ν) A st)
      (OracleAdv.run (mStepP G ks e ν) ((A.simulate pubL.impl ()).bind fun x => .ret x.1) st)
      (fun x y => x.1 = y.1 ∧ x.2 = y.2) := by
  rw [run_simFst]
  have hc := couples_map (run_coupled (fun s (t : Unit × PSt Sc W Sec) => t.2 = s)
    (mStepL G ks e ν) (OracleAdv.simOracle pubL.impl (mStepP G ks e ν)) ?_ A st ((), st) rfl)
    id (fun x => (x.1, x.2.2)) (fun x (y : β × PSt Sc W Sec) => x.1 = y.1 ∧ x.2 = y.2)
    (fun x y hxy => ⟨hxy.1, hxy.2.symm⟩)
  · rwa [PMF.map_id] at hc
  rintro s ⟨⟨⟩, t⟩ q rfl
  rw [mStepL_pub]
  have hc := couples_map (Couples_same (mStepL G ks e ν t q)) id (fun x => (x.1, ((), x.2)))
    (fun x (y : LAG × Unit × PSt Sc W Sec) => x.1 = y.1 ∧ y.2.2 = x.2)
    (by rintro a _ rfl; exact ⟨rfl, rfl⟩)
  rwa [PMF.map_id] at hc

omit [BertieDeps] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- **Step 3, the real packages to the key-schedule game.** The run of an adversary of the key
interface with queries in `HGuardG` at the step of the real packages at uniform scalars and its
run at the oracle of `hubNB` are coupled from states related by `HubRelB`, at equal outputs and
states related by `HubRelB`. -/
theorem mStepP_hubNB_coupled {β : Type} (dE : Bytes_T) (zero : Sec) (a0 : Hs) (u : PMF Sec)
    (O : KSName → Bool) (B : OracleAdv PQG PAB β) (hB : OracleAdv.AllQ (HGuardG e dE O) B)
    (st : PSt Sc W Sec) (t : (hubNB G ks e zero a0 u O).State)
    (hR : HubRelB (G := G) (ks := ks) (e := e) (zero := zero) (a0 := a0) (u := u) (O := O) st t) :
    Couples (OracleAdv.run (mStepP G ks e (PMF.uniformFintype Sc)) B st)
      (OracleAdv.run ((hubNB G ks e zero a0 u O).oracle ()) B t)
      (fun x y => x.1 = y.1 ∧
        HubRelB (G := G) (ks := ks) (e := e) (zero := zero) (a0 := a0) (u := u) (O := O)
          x.2 y.2) :=
  run_coupledOn (G := HGuardG e dE O)
    (HubRelB (G := G) (ks := ks) (e := e) (zero := zero) (a0 := a0) (u := u) (O := O))
    (mStepP G ks e (PMF.uniformFintype Sc)) ((hubNB G ks e zero a0 u O).oracle ())
    (fun s₁ s₂ q hq hR => hub_square dE zero a0 u O s₁ s₂ q hq hR) B hB st t hR

omit [BertieDeps] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- **Step 4, the encoding of the read.** The run of an adversary under the encoding `secL` at
the oracle of `hubNG` is its run at the oracle of `hubNB`, with the final state of `hubNG`. -/
theorem run_secL {β : Type} (zero : Sec) (a0 : Hs) (u : PMF Sec) (O : KSName → Bool)
    (B : OracleAdv PQG PAB β) (t : (hubNG G ks e zero a0 u O).State) :
    OracleAdv.run ((hubNG G ks e zero a0 u O).oracle ())
        ((B.simulate (secL e).impl ()).bind fun x => .ret x.1) t =
      (OracleAdv.run ((hubNB G ks e zero a0 u O).oracle ()) B ((), t)).map
        fun x => (x.1, x.2.2) :=
  run_simFst _ _ _ _ _

omit [BertieDeps] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- **The read of the key-schedule game at a related state.** At a name of `GetGuard` with an
output key, the read of `hubNG` at a state related to a state of the real packages answers the
secret of the name with an honesty bit, or `none` when the name has no secret, and the next
state is related. -/
theorem hubNG_get {zero : Sec} {a0 : Hs} {u : PMF Sec} {O : KSName → Bool} {st : PSt Sc W Sec}
    {t : (hubNG G ks e zero a0 u O).State}
    (hR : HubRel (G := G) (ks := ks) (e := e) (zero := zero) (a0 := a0) (u := u) (O := O) st t)
    (n : TLSnames) (hn : GetGuard n) (hO : O (nm n) = true) :
    ∃ hon t', (hubNG G ks e zero a0 u O).oracle () t (.inr n) =
        PMF.pure (.inr ((st.1.σ n).map fun v => (v, hon)), t') ∧
      HubRel (G := G) (ks := ks) (e := e) (zero := zero) (a0 := a0) (u := u) (O := O) st t' := by
  obtain ⟨nst, ⟨⟩, ⟨⟩, d, s⟩ := t
  obtain ⟨hd, hI⟩ := hR
  obtain rfl : d = Option.none := hd
  cases hσ : st.1.σ n with
  | none =>
    have hc : nst.cur (nm n) = Option.none := hI.emp n hσ hn.1 hn.2
    refine ⟨false, (nst, (), (), none, s), ?_, rfl, hI⟩
    simp only [hubNG, KeyedGame.over, OracleAdv.simOracle, OProt.impl, nameLG, hc,
      OracleAdv.bind, Option.map_none]
    erw [OracleAdv.run_ret, PMF.pure_map]
  | some v =>
    obtain ⟨g, hon, hc, hname, htab⟩ := hI.sec n v hσ
    replace hc : nst.cur (nm n) = some g := hc
    have hg := gks_get_tab s (nm n) g hname hO v hon htab
    refine ⟨hon, (nst, (), (), none, putK s (nm n) (kp s (nm n))), ?_, rfl,
      hubInv_putK_self hI (nm n)⟩
    simp only [hubNG, KeyedGame.over, OracleAdv.simOracle, OProt.impl, nameLG, hc,
      OracleAdv.bind]
    erw [OracleAdv.run_query, hg, PMF.pure_bind, OracleAdv.run_ret, PMF.pure_map]
    rfl

end Steps

/-! ## The reduction with the read query -/

section Games

variable {Pt Ct N Hd Kt V : Type} [SampleableType Pt] [SampleableType Ct] [SampleableType N]
  [SampleableType Kt] [Fintype Sec] [Nonempty Sec] [DecidableEq Hd]

/-- The read of the names `CAT` and `SAT` after the output `b` of the first phase. -/
def readsG (b : Bool) : OracleAdv PQG (PAG Sec) (Bool × GA Sec × GA Sec) :=
  .query (.inr .CAT) fun ac => .query (.inr .SAT) fun as =>
    .ret (b, (match ac with | .inr g => g | .inl _ => Option.none),
      (match as with | .inr g => g | .inl _ => Option.none))

/-- An adversary `Y` of the key interface with the read query, followed by the read of the names
`CAT` and `SAT`. At an adversary `liftG X` without reads this is `readRed X`. -/
def readRedG (Y : OracleAdv PQG (PAG Sec) Bool) :
    OracleAdv PQG (PAG Sec) (Bool × GA Sec × GA Sec) :=
  Y.bind readsG

/-- **The reduction to the key-schedule game with the read query**, at an adversary `Y` of the
key interface with the read query: the adversary `Y`, the read of `CAT` and `SAT`, the record
view in the given mode, and the output bit. -/
noncomputable def recRedG (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N)
    (nce : N → ℕ → N) (hd : Hd) (L : ℕ) (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V)
    (dist : Bool → V → Bool) (dist₀ : Bool → Bool) (mode : Mode)
    (Y : OracleAdv PQG (PAG Sec) Bool) : OracleAdv PQG (PAG Sec) Bool :=
  (readRedG Y).bind fun y => .rand (tailBit D tk nce hd L Sch dist dist₀ mode y) .ret

omit [DecidableEq Sec] [BertieDeps] [SampleableType N] [SampleableType Kt] [DecidableEq Hd] in
/-- The acceptance of `recRedG` in a keyed game is the output distribution of the first phase
followed by the coin `tailBit`. -/
theorem accept_recRedG (K : KeyedGame PQG (PAG Sec)) (D : AEADDef Pt Ct (N × Hd) Kt)
    (tk : Sec → Kt × N) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) (dist : Bool → V → Bool)
    (dist₀ : Bool → Bool) (mode : Mode) (Y : OracleAdv PQG (PAG Sec) Bool) :
    K.accept (recRedG D tk nce hd L Sch dist dist₀ mode Y) =
      ((outDist K (readRedG Y)).bind (tailBit D tk nce hd L Sch dist dist₀ mode)) true := by
  unfold KeyedGame.accept recRedG outDist
  simp only [run_bind_rand_fst]
  rw [PMF.bind_bind]

omit [DecidableEq Sec] [BertieDeps] [SampleableType N] [SampleableType Kt] [DecidableEq Hd] in
/-- In the real mode the output bit after the read does not depend on the honesty bits. -/
theorem tailBit_real_hon (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N)
    (nce : N → ℕ → N) (hd : Hd) (L : ℕ) (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V)
    (dist : Bool → V → Bool) (dist₀ : Bool → Bool) (b : Bool) (c s : Option Sec)
    (h₁ h₂ h₁' h₂' : Bool) :
    tailBit D tk nce hd L Sch dist dist₀ .real
        (b, c.map (fun v => (v, h₁)), s.map fun v => (v, h₂)) =
      tailBit D tk nce hd L Sch dist dist₀ .real
        (b, c.map (fun v => (v, h₁')), s.map fun v => (v, h₂')) := by
  cases c <;> cases s <;> simp [tailBit, tailView]

variable {G : DHGroup Sc W} {ks : TlsKS W Tr Hs Sec}
  {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}

omit [BertieDeps] [Fintype Sec] [Nonempty Sec] in
/-- **The reads of `CAT` and `SAT` in the key-schedule game at a related state**: the secrets of
the two names in the state of the real packages, each with an honesty bit, or `none` at a name
without secret. -/
theorem hubNG_reads {zero : Sec} {a0 : Hs} {u : PMF Sec} {O : KSName → Bool}
    {st : PSt Sc W Sec} {t : (hubNG G ks e zero a0 u O).State}
    (hR : HubRel (G := G) (ks := ks) (e := e) (zero := zero) (a0 := a0) (u := u) (O := O) st t)
    (hO : O .CAT = true ∧ O .SAT = true) (b : Bool) :
    ∃ h₁ h₂, (OracleAdv.run ((hubNG G ks e zero a0 u O).oracle ()) (readsG b) t).map Prod.fst =
      PMF.pure (b, (st.1.σ .CAT).map (fun v => (v, h₁)), (st.1.σ .SAT).map fun v => (v, h₂)) := by
  obtain ⟨h₁, t₁, e₁, hR₁⟩ := hubNG_get hR .CAT ⟨rfl, by simp⟩ (by exact hO.1)
  obtain ⟨h₂, t₂, e₂, -⟩ := hubNG_get hR₁ .SAT ⟨rfl, by simp⟩ (by exact hO.2)
  refine ⟨h₁, h₂, ?_⟩
  simp only [readsG, OracleAdv.run_query, e₁, e₂, PMF.pure_bind, OracleAdv.run_ret, PMF.pure_map]

omit [BertieDeps] [Fintype Sec] [Nonempty Sec] in
/-- **The first phase in `hubNG` under the encoding of the read**: the output distribution of an
adversary under `secL` followed by the reads of `CAT` and `SAT` is its run at the oracle of
`hubNB` followed by the reads at the final state of `hubNG`. -/
theorem outDist_hubNG_secL (zero : Sec) (a0 : Hs) (u : PMF Sec) (O : KSName → Bool)
    (B : OracleAdv PQG PAB Bool) :
    outDist (hubNG G ks e zero a0 u O) (readRedG ((secL e).simRed B)) =
      (OracleAdv.run ((hubNB G ks e zero a0 u O).oracle ()) B
        (hubNB G ks e zero a0 u O).init).bind fun y =>
        (OracleAdv.run ((hubNG G ks e zero a0 u O).oracle ()) (readsG y.1) y.2.2).map
          Prod.fst := by
  unfold outDist readRedG OProt.simRed
  erw [PMF.pure_bind, OracleAdv.run_bind, run_secL]
  simp only [PMF.map_bind, PMF.bind_map, Function.comp_def]
  rfl

end Games

/-! ## The tail at the extracted code -/

section Tail

variable {Pt Ct N Hd Kt V : Type} [SampleableType Pt] [SampleableType Ct] [SampleableType N]
  [SampleableType Kt] [Fintype Sec] [Nonempty Sec] [DecidableEq Hd]
  [Inhabited Rng] [Fintype C] [Nonempty C] {G : DHGroup Sc W} {f : S → Sc}
  {Sg : PSigScheme Tr VK SK Sig} {ks : TlsKS W Tr Hs Sec}
  {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}

omit [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [Fintype Sec] [Nonempty Sec]
  [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- At a store related to a state of the real packages, a name of `GetGuard` holds the encoding
of its secret, or nothing when the name has no secret. -/
theorem kRel_get_guard {m : TLSkeyscheduler_T} {st : KSt W Sec} (hK : KRel e m st)
    (n : TLSnames) (hn : GetGuard n) : BertieDeps.get m (hdl n) = (st.σ n).map e.sec := by
  have hg := kRel_get m st hK n
  have hp : pubK e st.z n = Option.none := by
    rw [pubK, Function.update_of_ne hn.2]
    exact hn.1
  rw [hg]
  cases st.σ n <;> simp [hp]

omit [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec]
  [Fintype Sec] [Nonempty Sec] in
/-- `derive_aead_key_iv` fails at a store that holds nothing under the handle. -/
theorem derive_aead_key_iv_none (hH : BertieHom G f Sg ks e) (m : TLSkeyscheduler_T)
    (n : TLSnames) (hm : BertieDeps.get m (hdl n) = Option.none) :
    derive_aead_key_iv .SHA256 .Aes128Gcm (hdl n) m = .error INCORRECT_STATE := by
  simp only [hdl] at hm
  simp only [derive_aead_key_iv, tagkey_from_handle, get_by_handle, KeySchedule_get, «.name»,
    «Handle.alg», «.level», «.keys», hH.cloned, hm, Option.elim]

omit [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec]
  [SampleableType Ct] [SampleableType N] [SampleableType Kt] [Fintype Sec] [Nonempty Sec]
  [DecidableEq Hd] in
/-- **The record keys of a related store.** At a store related to a state of the real packages,
`derive_app_keys` at the handles of `CAT` and `SAT` derives the encoded write keys and IVs of the
secrets of the two names, and fails when a name has no secret. -/
theorem derive_app_keys_enc {D : AEADDef Pt Ct (N × Hd) Kt} {hd : Hd} {tk : Sec → Kt × N}
    {er : BertieRecEnc Pt Ct N Hd Kt} (hH : BertieHom G f Sg ks e)
    (hR : BertieRecordHom D hd tk e er) {m : TLSkeyscheduler_T} {st : KSt W Sec}
    (hK : KRel e m st) :
    derive_app_keys .SHA256 .Aes128Gcm (hdl .CAT) (hdl .SAT) m =
      match st.σ .CAT, st.σ .SAT with
      | some c, some s => .ok (encKiv er (tk c), encKiv er (tk s))
      | _, _ => .error INCORRECT_STATE := by
  have hc := kRel_get_guard hK .CAT ⟨rfl, by simp⟩
  have hs := kRel_get_guard hK .SAT ⟨rfl, by simp⟩
  cases hσc : st.σ .CAT with
  | none =>
    rw [hσc] at hc
    simp only [derive_app_keys, derive_aead_key_iv_none hH m .CAT hc]
  | some c =>
    rw [hσc] at hc
    cases hσs : st.σ .SAT with
    | none =>
      rw [hσs] at hs
      simp only [derive_app_keys, derive_aead_key_iv_enc hH hR m .CAT c hc,
        derive_aead_key_iv_none hH m .SAT hs]
    | some s =>
      rw [hσs] at hs
      simp only [derive_app_keys, derive_aead_key_iv_enc hH hR m .CAT c hc,
        derive_aead_key_iv_enc hH hR m .SAT s hs]

omit [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] [SampleableType Ct] [SampleableType N]
  [SampleableType Kt] [Fintype Sec] [Nonempty Sec] [DecidableEq Hd] [Inhabited Rng] [Fintype C]
  [Nonempty C] in
/-- **The view of Bertie's record layer at encoded keys** is the view `recViewAt` of core
`RecordView` at the keys. -/
theorem bertieRec_viewAt {D : AEADDef Pt Ct (N × Hd) Kt} {hd : Hd} {tk : Sec → Kt × N}
    {er : BertieRecEnc Pt Ct N Hd Kt} (hR : BertieRecordHom D hd tk e er) (nce : N → ℕ → N)
    (L : ℕ) (hhd : er.hd hd = recHdr (er.plen + 17)) (hnE : NonceEnc er nce L)
    (hL : L < 2 ^ 64) (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) (k₁ k₂ : Kt × N) :
    (bertieRec er hd L).viewAt Sch (encKiv er k₁, encKiv er k₂) =
      recViewAt D nce hd L Sch (k₁, k₂) := by
  have hS := bertieRec_sim hR nce L hhd hnE hL
  have h1 : (bertieRec er hd L).viewAt Sch (encKiv er k₁, encKiv er k₂) =
      (recModel D nce hd L).viewAt Sch (k₁, k₂) :=
    hS.run_fst Sch _ _ ⟨⟨hS.init _, hS.init _⟩, ⟨hS.init _, hS.init _⟩⟩
  have h2 := view_recModel D (fun x : Kt × N => x) nce hd L Sch (k₁, k₂, k₁, k₁)
  rw [h1]
  exact liftPMF_injective h2

/-- The output bit of the game at the extracted code after the first phase with output `b` and
final store `m`: `derive_app_keys` on the store, then the view of Bertie's record layer. -/
noncomputable def bytesTail (er : BertieRecEnc Pt Ct N Hd Kt) (hd : Hd) (L : ℕ)
    (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) (dist : Bool → V → Bool)
    (dist₀ : Bool → Bool) (b : Bool) (m : TLSkeyscheduler_T) : PMF Bool :=
  match derive_app_keys .SHA256 .Aes128Gcm (hdl .CAT) (hdl .SAT) m with
  | .ok kk => ((bertieRec er hd L).viewAt Sch kk).map (dist b)
  | .error _ => PMF.pure (dist₀ b)

omit [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec]
  [SampleableType N] [SampleableType Kt] [DecidableEq Hd] in
/-- **The tail at a related store.** At a store related to a state of the real packages, the
output bit of the game at the extracted code is the output bit `tailBit` of the real mode at the
secrets of `CAT` and `SAT` in the state, at any honesty bits. -/
theorem bytesTail_eq {D : AEADDef Pt Ct (N × Hd) Kt} {hd : Hd} {tk : Sec → Kt × N}
    {er : BertieRecEnc Pt Ct N Hd Kt} (hH : BertieHom G f Sg ks e)
    (hR : BertieRecordHom D hd tk e er) (nce : N → ℕ → N)
    (L : ℕ) (hhd : er.hd hd = recHdr (er.plen + 17)) (hnE : NonceEnc er nce L)
    (hL : L < 2 ^ 64) (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) (dist : Bool → V → Bool)
    (dist₀ : Bool → Bool) (b : Bool) {m : TLSkeyscheduler_T} {st : KSt W Sec}
    (hK : KRel e m st) (h₁ h₂ : Bool) :
    bytesTail er hd L Sch dist dist₀ b m =
      tailBit D tk nce hd L Sch dist dist₀ .real
        (b, (st.σ .CAT).map (fun v => (v, h₁)), (st.σ .SAT).map fun v => (v, h₂)) := by
  unfold bytesTail
  rw [derive_app_keys_enc hH hR hK]
  cases st.σ .CAT <;> cases st.σ .SAT <;>
    simp [tailBit, tailView, bertieRec_viewAt hR nce L hhd hnE hL]

end Tail

/-! ## The link -/

section Link

variable {Pt Ct N Hd Kt V : Type} [SampleableType Pt] [SampleableType Ct] [SampleableType N]
  [SampleableType Kt] [Fintype Sec] [Nonempty Sec] [DecidableEq Hd]
  [Inhabited Rng] [Fintype C] [Nonempty C] {G : DHGroup Sc W} {f : S → Sc}
  {Sg : PSigScheme Tr VK SK Sig} {ks : TlsKS W Tr Hs Sec}
  {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C} {In Out L₁ L₂ : Type}

omit [SampleableType N] [SampleableType Kt] [DecidableEq Hd] in
/-- **Hop 1, the link.** Let `op` be key operations of the extracted code under the contract
`ThreadedViaP` at the provider of the extraction, with reads at the output names `O`, among
them `CAT` and `SAT`. The game at the extracted code, in which `derive_app_keys` on the final
store is followed by the view of Bertie's record layer, outputs `true` with the probability of
the acceptance, in the real key-schedule game with the read query `hubNG`, of the reduction
`recRedG` in the real mode at the reduction `(secL e).simRed (bytesRed T Adv l)` of the
adversary. -/
theorem rec_link [Fintype S] [Nonempty S]
    (hH : BertieHom G f Sg ks e) (hwE : WExpResp G e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (rngK : S → Rng)
    (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    (hν : (PMF.uniformFintype S).map f = PMF.uniformFintype Sc) (zero : Sec) (a0 : Hs)
    (u : PMF Sec) (O : KSName → Bool) (hO : O .CAT = true ∧ O .SAT = true)
    {D : AEADDef Pt Ct (N × Hd) Kt} {hd : Hd} {tk : Sec → Kt × N}
    {er : BertieRecEnc Pt Ct N Hd Kt} (hR : BertieRecordHom D hd tk e er) (nce : N → ℕ → N)
    (L : ℕ) (hhd : er.hd hd = recHdr (er.plen + 17)) (hnE : NonceEnc er nce L)
    (hL : L < 2 ^ 64) (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) (dist : Bool → V → Bool)
    (dist₀ : Bool → Bool)
    {rd : BSt → L₂ → L₁} {op : In → L₁ → BSt → PMF ((Out × L₁) × BSt)}
    (T : ThreadedViaP (bStepL rngK) (LPGuard e dE fun n => O (nm n) = true) rd op)
    (Adv : OracleAdv In Out Bool) (l : L₂) (m₀ : TLSkeyscheduler_T)
    (hm₀ : KRel e m₀ (⟨fun _ => Option.none, Option.none⟩ : KSt W Sec)) :
    (recRealBytes er hd L Sch dist dist₀ rd op Adv l m₀) true =
      (hubNG G ks e zero a0 u O).accept
        (recRedG D tk nce hd L Sch dist dist₀ .real ((secL e).simRed (bytesRed T Adv l))) := by
  rw [accept_recRedG, outDist_hubNG_secL, PMF.bind_bind]
  refine congrArg (fun p : PMF Bool => p true) ?_
  have c1 := ops_mStepL_coupled hH hwE dE hdE rngK hkg hen T Adv l (m₀, [])
    ((⟨fun _ => Option.none, Option.none⟩ : KSt W Sec), []) ⟨hm₀, [], rfl, rfl⟩
  rw [hν] at c1
  have c2 := run_pub_coupled G ks e (PMF.uniformFintype Sc) (handleForm T Adv l)
    ((⟨fun _ => Option.none, Option.none⟩ : KSt W Sec), [])
  have c3 := mStepP_hubNB_coupled (G := G) (ks := ks) dE zero a0 u O (bytesRed T Adv l)
    (allQ_bytesRed O T Adv l) ((⟨fun _ => Option.none, Option.none⟩ : KSt W Sec), [])
    (hubNB G ks e zero a0 u O).init (by exact hubRel_init G ks e zero a0 u O)
  have e1 := bind_eq_of_couples c1
    (fun x => bytesTail er hd L Sch dist dist₀ x.1 x.2.2.1)
    (fun y => tailBit D tk nce hd L Sch dist dist₀ .real
      (y.1, (y.2.1.σ .CAT).map (fun v => (v, true)), (y.2.1.σ .SAT).map fun v => (v, true)))
    (fun x y h => by
      rw [h.1]
      exact bytesTail_eq hH hR nce L hhd hnE hL Sch dist dist₀ y.1 h.2.1 true true)
  have e2 := bind_eq_of_couples c2
    (fun y => tailBit D tk nce hd L Sch dist dist₀ .real
      (y.1, (y.2.1.σ .CAT).map (fun v => (v, true)), (y.2.1.σ .SAT).map fun v => (v, true)))
    (fun y => tailBit D tk nce hd L Sch dist dist₀ .real
      (y.1, (y.2.1.σ .CAT).map (fun v => (v, true)), (y.2.1.σ .SAT).map fun v => (v, true)))
    (fun x y h => by rw [h.1, h.2])
  have e3 := bind_eq_of_couples c3
    (fun y => tailBit D tk nce hd L Sch dist dist₀ .real
      (y.1, (y.2.1.σ .CAT).map (fun v => (v, true)), (y.2.1.σ .SAT).map fun v => (v, true)))
    (fun y => ((OracleAdv.run ((hubNG G ks e zero a0 u O).oracle ()) (readsG y.1) y.2.2).map
      Prod.fst).bind (tailBit D tk nce hd L Sch dist dist₀ .real))
    (fun x y h => by
      obtain ⟨h₁, h₂, hr⟩ := hubNG_reads h.2 hO y.1
      rw [hr, PMF.pure_bind, h.1]
      exact tailBit_real_hon D tk nce hd L Sch dist dist₀ y.1 _ _ _ _ _ _)
  exact e1.trans (e2.trans e3)

end Link

end CatCrypt.Crypto.TLS.Bertie.RecordLink
