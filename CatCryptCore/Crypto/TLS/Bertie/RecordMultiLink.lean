/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.RecordMulti
public import CatCryptCore.Crypto.TLS.Bertie.RecordLink

/-!
# The link of the record game with `q` connections at the extracted Bertie code

The game `recRealBytesQ` runs an adversary of key operations and opens of connections in handle
form against the provider of the extraction with a monitor. The monitor records the transcript
digest of the last successful expand at `CAT` and at `SAT`; an open is accepted when both names
have a digest, neither digest is that of an accepted open, and `derive_app_keys` succeeds on the
store; the derived keys are recorded. The second phase is the view of a record schedule against
Bertie's record layer at the recorded keys of the connections `0, …, q - 1`.

`rec_link_q` identifies the game with the acceptance, in the real key-schedule game with
connections `hubNQ`, of the reduction `recRedQ` at the reduction `bytesRedQ` of the adversary,
which forwards the opens that the monitor passes.

## Main definitions

* `Mon`, `monKey`, `monPass`, `monStep` — the monitor of transcript digests and a provider with
  the monitor and the open of a connection
* `handleFormQ`, `redImpl`, `bytesRedQ` — the handle form with opens and the reduction to the
  key interface with opens
* `recRealBytesQ` — the game at the extracted code
* `oM`, `RH` — the oracle of `hubNQ` under the reduction and the relation of the real packages
  with the monitor to it

## Main results

* `bytes_model_coupled`, `model_hub_coupled` — the couplings of the extracted provider with the
  model provider and of the model provider with `oM`
* `rec_link_q` — the game at the extracted code is the acceptance of `recRedQ` in `hubNQ`

The lemmas about key tables, handles, record schemes and the reads of connections that the
link uses are in `HandleHub` (`TabGe`, `gks_tab_mono`, `doXpd_hdl`, `gks_get_tab`),
`RecScheme` (`schemeView`, `schemeView_sim`), `RecordMulti` (`Mon`, `ConnInv`, `oQ`,
`oQ_readConns`, `schemeView_recModel`), core `HandleContractInv`
(`couples_and_of_support_right`) and core `ForMathlib/ListForall2GetElem`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.concreteInstances false

open Bertie

namespace CatCrypt.Crypto.TLS.Bertie.RecordMultiLink

open CatCrypt.Crypto.OracleAdv (AllQ)

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.HandleContract
open CatCrypt.Crypto.AKE.RecordView
open CatCrypt.Crypto.AKE.TLSSquare (TKey)
open CatCrypt.Crypto.TLS.Bertie
open CatCrypt.Crypto.TLS.Bertie.HandleProbe CatCrypt.Crypto.TLS.Bertie.HandleStep
open CatCrypt.Crypto.TLS.Bertie.HandleKem CatCrypt.Crypto.TLS.Bertie.HandleLink
open CatCrypt.Crypto.TLS.Bertie.HandleHub CatCrypt.Crypto.TLS.Bertie.HandleBytes
open CatCrypt.Crypto.TLS.Bertie.RecordBound CatCrypt.Crypto.TLS.Bertie.RecordLink
open CatCrypt.Crypto.TLS.Bertie.RecordMulti
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open CatCrypt.XDijkstra (Couples Couples_pure Couples_same Couples_bind)
open CatCrypt.Crypto.TLS.KeySchedule (KSName KSF Par bertieLab sodhSource sodhReps xpdPrnt)
open CatCrypt.Crypto.KeySchedule
open Spec
open scoped ENNReal

variable {S Sc W Tr Hs VK SK Sig Sec Rng C : Type}

/-! ## The monitor of transcript digests -/

section Monitor

variable [BertieDeps]

/-- The monitor after a key query with its answer: a successful expand at `CAT` or `SAT` records
the decoded transcript digest of its arguments. -/
noncomputable def monKey (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (a0 : Hs) (m : Mon Hs)
    (q : KQ) (a : Except Int Handle_T) : Mon Hs :=
  match q, a with
  | .xpd .CAT _ args, .ok _ => ((xpdArg e a0 .CAT args, m.1.2), m.2)
  | .xpd .SAT _ args, .ok _ => ((m.1.1, xpdArg e a0 .SAT args), m.2)
  | _, _ => m

/-- The monitor after a query of the link interface with its answer. -/
noncomputable def monL (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (a0 : Hs) (m : Mon Hs)
    (q : LQG) (a : LAG) : Mon Hs :=
  match q, a with
  | .inl (.inl (.key q)), .inl (.inl r) => monKey e a0 m q r
  | _, _ => m

/-- The digests of an open that the monitor passes: both names have a digest and neither is the
digest of an accepted open. -/
def monPass [DecidableEq Hs] (m : Mon Hs) : Option (Hs × Hs) :=
  match m.1.1, m.1.2 with
  | some c, some s =>
    if m.2.any (fun p => decide (p.1 = c) || decide (p.2 = s)) then Option.none else some (c, s)
  | _, _ => Option.none

/-- **A provider with the monitor and the open of a connection.** A query of the link interface
is the step of the provider `prov`, with the monitor updated. An open is accepted when the
monitor passes it and the provider state has the keys `kk`; the digests and the keys are
recorded. -/
noncomputable def monStep [DecidableEq Hs] {St K : Type}
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (a0 : Hs)
    (prov : St → LQG → PMF (LAG × St)) (kk : St → Option K) (x : St × Mon Hs × List K) :
    LQG ⊕ Unit → PMF ((LAG ⊕ Bool) × (St × Mon Hs × List K))
  | .inl q => (prov x.1 q).map fun y => (.inl y.1, (y.2, monL e a0 x.2.1 q y.1, x.2.2))
  | .inr _ => PMF.pure (match monPass x.2.1, kk x.1 with
      | some d, some k => (.inr true, (x.1, (x.2.1.1, x.2.1.2 ++ [d]), x.2.2 ++ [k]))
      | _, _ => (.inr false, x))

/-- **The reduction of the link interface with opens to the key interface with reads and
opens**: a write of a public constant is answered by its handle, a key query and a KEM query are
forwarded with the monitor updated, a read of a name is forwarded as `GET` with the encoding of
the key read as answer, and an open is forwarded when the monitor passes it. -/
noncomputable def redImpl [DecidableEq Hs] (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C)
    (a0 : Hs) (m : Mon Hs) :
    LQG ⊕ Unit → OracleAdv (PQG ⊕ Unit) (PAG Sec ⊕ Bool) ((LAG ⊕ Bool) × Mon Hs)
  | .inl (.inl (.inl (.pub c))) => .ret (.inl (.inl (.inl (.ok (hdl (pubName c))))), m)
  | .inl (.inl (.inl (.key q))) => .query (.inl (.inl (.inl q))) fun a =>
      match a with
      | .inl (.inl (.inl r)) => .ret (.inl (.inl (.inl r)), monKey e a0 m q r)
      | _ => .ret (.inl (.inl (.inl (.error INCORRECT_STATE))), m)
  | .inl (.inl (.inr q)) => .query (.inl (.inl (.inr q))) fun a =>
      match a with
      | .inl (.inl (.inr r)) => .ret (.inl (.inl (.inr r)), m)
      | _ => .ret (.inl (.inl (.inl (.error INCORRECT_STATE))), m)
  | .inl (.inr n) => .query (.inl (.inr n)) fun a =>
      match a with
      | .inl (.inr r) => .ret (.inl (.inr (r.map fun p => e.sec p.1)), m)
      | _ => .ret (.inl (.inr Option.none), m)
  | .inr _ =>
      match monPass m with
      | some d => .query (.inr ()) fun a =>
          match a with
          | .inr true => .ret (.inr true, (m.1, m.2 ++ [d]))
          | _ => .ret (.inr false, m)
      | Option.none => .ret (.inr false, m)

/-- The guard of the link interface with opens at a read set `R`: the guard of the link with
reads of the names of `R`, and every open. -/
def GQ (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (dE : Bytes_T) (R : TLSnames → Prop) :
    LQG ⊕ Unit → Prop :=
  Sum.elim (LPGuard e dE R) fun _ => True

section Forms

variable {In Out L₁ L₂ β : Type} [Inhabited Rng] [Fintype S] [Nonempty S]
  {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C} {dE : Bytes_T} {rngK : S → Rng}
  {R : TLSnames → Prop}
  {rd : BSt → L₂ → L₁} {op : In → L₁ → BSt → PMF ((Out × L₁) × BSt)}

/-- **The handle form with opens** of an adversary of operations under the contract at the read
set `R` and opens of connections: each call of an operation is replaced by its program, and an
open is a query. -/
def handleFormQ (T : ThreadedViaP (bStepL rngK) (LPGuard e dE R) rd op)
    (Adv : OracleAdv (In ⊕ Unit) (Out ⊕ Bool) β) (l : L₂) :
    OracleAdv (LQG ⊕ Unit) (LAG ⊕ Bool) β :=
  (Adv.simulate (fun l q =>
    match q with
    | .inl i => ((T.prog i l).simulate (fun (_ : Unit) q' => .query (.inl q') fun a =>
        .ret (match a with
          | .inl a => a
          | .inr _ => .inr Option.none, ())) ()).bind fun y => .ret (.inl y.1.1, y.1.2)
    | .inr _ => .query (.inr ()) fun a =>
        .ret (match a with
          | .inr b => .inr b
          | .inl _ => .inr false, l)) l).bind fun x => .ret x.1

/-- The handle form with opens asks queries of the guard `GQ`. -/
theorem allQ_handleFormQ (T : ThreadedViaP (bStepL rngK) (LPGuard e dE R) rd op)
    (Adv : OracleAdv (In ⊕ Unit) (Out ⊕ Bool) β) (l : L₂) :
    AllQ (GQ e dE R) (handleFormQ T Adv l) := by
  refine AllQ.bind (AllQ.simulate (P := fun _ => True) ?_ (AllQ.true_pred Adv) l) fun _ => trivial
  rintro s (i | ⟨⟩) -
  · refine AllQ.bind (AllQ.simulate (P := LPGuard e dE R) ?_ (T.guard i s) ())
      fun _ => trivial
    exact fun _ q hq => ⟨hq, fun _ => trivial⟩
  · exact ⟨trivial, fun _ => trivial⟩

/-- **The reduction** of an adversary of operations under the contract and opens to the key
interface with reads and opens. -/
noncomputable def bytesRedQ [DecidableEq Hs] (a0 : Hs)
    (T : ThreadedViaP (bStepL rngK) (LPGuard e dE R) rd op)
    (Adv : OracleAdv (In ⊕ Unit) (Out ⊕ Bool) β) (l : L₂) :
    OracleAdv (PQG ⊕ Unit) (PAG Sec ⊕ Bool) β :=
  ((handleFormQ T Adv l).simulate (redImpl e a0) ((Option.none, Option.none), [])).bind
    fun x => .ret x.1

/-- **The reduction reads neither `CAT` nor `SAT`** when the read set avoids them. -/
theorem allQ_bytesRedQ [DecidableEq Hs] (a0 : Hs) (hRn : ∀ n, R n → nm n ≠ .CAT ∧ nm n ≠ .SAT)
    (T : ThreadedViaP (bStepL rngK) (LPGuard e dE R) rd op)
    (Adv : OracleAdv (In ⊕ Unit) (Out ⊕ Bool) β) (l : L₂) :
    AllQ rdOK (bytesRedQ a0 T Adv l) := by
  refine AllQ.bind (AllQ.simulate (P := GQ e dE R) ?_ (allQ_handleFormQ T Adv l) _)
    fun _ => trivial
  rintro m ((((c | q) | q) | n) | ⟨⟩) hq
  · trivial
  · exact ⟨trivial, fun a => by dsimp only; split <;> trivial⟩
  · exact ⟨trivial, fun a => by dsimp only; split <;> trivial⟩
  · exact ⟨hRn n hq.2, fun a => by dsimp only; split <;> trivial⟩
  · dsimp only [redImpl]
    split
    · exact ⟨trivial, fun a => by dsimp only; split <;> trivial⟩
    · trivial

end Forms

end Monitor

/-! ## Invariants of the key-schedule game -/

section Inv

variable [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs]
  [DecidableEq Sec] {G : DHGroup Sc W} {ks : TlsKS W Tr Hs Sec} {zero : Sec} {a0 : Hs}
  {u : PMF Sec} {O : KSName → Bool}

variable [BertieDeps] {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}

/-- **The invariant of the monitor and the name layer**: the current handles of `CAT` and `SAT`
are expand handles at the digests of the monitor. -/
def CurInv (m : Mon Hs) (nst : NameSt W Hs) : Prop :=
  (∀ g, nst.cur .CAT = some g → ∃ h d, g = .xpd .CAT h d ∧ m.1.1 = some d) ∧
    ∀ g, nst.cur .SAT = some g → ∃ h d, g = .xpd .SAT h d ∧ m.1.2 = some d

omit [BertieDeps] in
/-- **A key query keeps the invariant of the monitor and the name layer**, with the monitor
updated at the answer. -/
theorem hubN_curInv_key (dE : Bytes_T) (m : Mon Hs) (nst : NameSt W Hs)
    (gs : (gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State) (q : KQ)
    (hq : KGuard e dE q) (hI : CurInv m nst) :
    ∀ y ∈ ((hubN G ks e zero a0 u O).oracle () (nst, gs) (.inl q)).support,
      ∀ r, y.1 = .inl r → CurInv (monKey e a0 m q r) y.2.1 := by
  intro y hy r hr
  rw [hubN_oracle] at hy
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  change x.1.1 = .inl r at hr
  change CurInv (monKey e a0 m q r) x.1.2
  have herr : ∀ c, monKey e a0 m q (.error c) = m := by
    intro c
    cases q with
    | xtr n h₁ h₂ => rfl
    | xpd n p args => cases n <;> rfl
  have hput : ∀ (n : TLSnames) (a : HAb W Hs Sec),
      (∃ g', a.2 = .hdl g' ∧ putCur nst n a =
        ({ nst with cur := Function.update nst.cur (nm n) (some g') }, .ok (hdl n))) ∨
      putCur nst n a = (nst, .error INCORRECT_STATE) := by
    intro n a
    unfold putCur
    split
    · exact Or.inl ⟨_, ‹_›, rfl⟩
    · exact Or.inr rfl
  cases q with
  | xtr n h₁ h₂ =>
    have hm : monKey e a0 m (.xtr n h₁ h₂) r = m := by cases r <;> rfl
    rw [hm]
    have hn : nm n ≠ .CAT ∧ nm n ≠ .SAT := by
      rcases hq with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [nm]
    simp only [nameL] at hx
    split at hx
    · simp only [OracleAdv.bind, OracleAdv.run_query, OracleAdv.run_ret,
        PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hx
      obtain ⟨a, -, rfl⟩ := hx
      rcases hput n a.1 with ⟨g', -, hp⟩ | hp
      · change CurInv m (putCur nst n a.1).1
        rw [hp]
        refine ⟨fun g hg => hI.1 g ?_, fun g hg => hI.2 g ?_⟩
        · simpa [Function.update_of_ne (Ne.symm hn.1)] using hg
        · simpa [Function.update_of_ne (Ne.symm hn.2)] using hg
      · change CurInv m (putCur nst n a.1).1
        rw [hp]
        exact hI
    · simp only [OracleAdv.bind, OracleAdv.run_ret, PMF.support_pure,
        Set.mem_singleton_iff] at hx
      subst hx
      exact hI
  | xpd n p args =>
    simp only [nameL] at hx
    split at hx
    · rename_i g d hc hd
      simp only [OracleAdv.bind, OracleAdv.run_query, OracleAdv.run_ret,
        PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      change (Sum.inl (putCur nst n a.1).2 : PA) = .inl r at hr
      change CurInv (monKey e a0 m (.xpd n p args) r) (putCur nst n a.1).1
      rcases hput n a.1 with ⟨g', hg', hp⟩ | hp
      · rw [hp] at hr ⊢
        obtain rfl : Except.ok (hdl n) = r := Sum.inl.inj hr
        obtain rfl := gks_xpd_hdl gs (nm n) g d a ha g' hg'
        by_cases hC : n = .CAT
        · subst hC
          refine ⟨fun g₁ hg => ⟨g, d, ?_, hd⟩, fun g₁ hg => hI.2 g₁ ?_⟩
          · simpa [nm] using hg.symm
          · simpa [nm] using hg
        · by_cases hS : n = .SAT
          · subst hS
            refine ⟨fun g₁ hg => hI.1 g₁ ?_, fun g₁ hg => ⟨g, d, ?_, hd⟩⟩
            · simpa [nm] using hg
            · simpa [nm] using hg.symm
          · have hm : monKey e a0 m (.xpd n p args) (.ok (hdl n)) = m := by
              cases n <;> first | rfl | exact absurd rfl hC | exact absurd rfl hS
            rw [hm]
            have h1 : nm n ≠ .CAT := fun h => hC (nm_injective (a₂ := .CAT) h)
            have h2 : nm n ≠ .SAT := fun h => hS (nm_injective (a₂ := .SAT) h)
            refine ⟨fun g₁ hg => hI.1 g₁ ?_, fun g₁ hg => hI.2 g₁ ?_⟩
            · simpa [Function.update_of_ne (Ne.symm h1)] using hg
            · simpa [Function.update_of_ne (Ne.symm h2)] using hg
      · rw [hp] at hr ⊢
        obtain rfl : Except.error INCORRECT_STATE = r := Sum.inl.inj hr
        rw [herr]
        exact hI
    · simp only [OracleAdv.bind, OracleAdv.run_ret, PMF.support_pure,
        Set.mem_singleton_iff] at hx
      subst hx
      obtain rfl : Except.error INCORRECT_STATE = r := Sum.inl.inj hr
      rw [herr]
      exact hI

omit [BertieDeps] in
/-- A KEM query keeps the invariant of the monitor and the name layer. -/
theorem hubN_curInv_kem (m : Mon Hs) (nst : NameSt W Hs)
    (gs : (gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State) (q : KemQ)
    (hI : CurInv m nst) :
    ∀ y ∈ ((hubN G ks e zero a0 u O).oracle () (nst, gs) (.inr q)).support,
      CurInv m y.2.1 := by
  intro y hy
  rw [hubN_oracle] at hy
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  change CurInv m x.1.2
  rcases q with _ | pk | ⟨i, ct⟩
  all_goals simp only [nameL] at hx
  all_goals
    ((try split at hx) <;>
      simp only [OracleAdv.bind, OracleAdv.run_query, OracleAdv.run_ret,
        PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hx <;>
      (obtain ⟨a, -, hx⟩ := hx) <;> (try split at hx) <;>
      (try simp only [OracleAdv.bind, OracleAdv.run_ret, PMF.support_pure,
        Set.mem_singleton_iff] at hx) <;>
      (try subst hx) <;>
      exact ⟨fun g hg => hI.1 g hg, fun g hg => hI.2 g hg⟩)

end Inv

/-! ## The game at the extracted code and the couplings with opens -/

section Link

variable {Pt Ct N Hd Kt V β : Type} [SampleableType Pt] [SampleableType Ct] [SampleableType N]
  [SampleableType Kt] [Fintype Sec] [Nonempty Sec] [DecidableEq Hd]
  [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec]
  [BertieDeps] [Inhabited Rng] [Fintype C] [Nonempty C] {G : DHGroup Sc W} {f : S → Sc}
  {Sg : PSigScheme Tr VK SK Sig} {ks : TlsKS W Tr Hs Sec}
  {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C} {In Out L₁ L₂ : Type} {R : TLSnames → Prop}

/-- The record keys of both directions at the store: the result of `derive_app_keys` at the
handles of `CAT` and `SAT`. -/
noncomputable def kkB (s : BSt) :
    Option (((Bytes_T × AeadAlgorithm) × Bytes_T) × ((Bytes_T × AeadAlgorithm) × Bytes_T)) :=
  match derive_app_keys .SHA256 .Aes128Gcm (hdl .CAT) (hdl .SAT) s.1 with
  | .ok kk => some kk
  | .error _ => Option.none

/-- The secrets of `CAT` and `SAT` in a state of the real packages. -/
def kkM (st : PSt Sc W Sec) : Option (Sec × Sec) :=
  match st.1.σ .CAT, st.1.σ .SAT with
  | some c, some s => some (c, s)
  | _, _ => Option.none

/-- The encoded write keys and IVs of the secrets of both directions. -/
def encKK (er : BertieRecEnc Pt Ct N Hd Kt) (tk : Sec → Kt × N) (cs : Sec × Sec) :
    ((Bytes_T × AeadAlgorithm) × Bytes_T) × ((Bytes_T × AeadAlgorithm) × Bytes_T) :=
  (encKiv er (tk cs.1), encKiv er (tk cs.2))

/-- **The game at the extracted code with `q` connections.** The handle form of the adversary
of key operations and opens runs against the provider of the extraction with the monitor; an
accepted open records the keys that `derive_app_keys` derives on the store. Then the record
schedule runs against Bertie's record layer at the keys of the connections `0, …, q - 1`. -/
noncomputable def recRealBytesQ [Fintype S] [Nonempty S] (q : ℕ)
    (er : BertieRecEnc Pt Ct N Hd Kt) (hd : Hd) (L : ℕ)
    (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V) (dist : β → V → Bool) (a0 : Hs)
    {dE : Bytes_T} {rngK : S → Rng} {rd : BSt → L₂ → L₁}
    {op : In → L₁ → BSt → PMF ((Out × L₁) × BSt)}
    (T : ThreadedViaP (bStepL rngK) (LPGuard e dE R) rd op)
    (Adv : OracleAdv (In ⊕ Unit) (Out ⊕ Bool) β) (l : L₂) (m₀ : TLSkeyscheduler_T) :
    PMF Bool :=
  (OracleAdv.run (monStep e a0 (bStepL rngK) kkB) (handleFormQ T Adv l)
      ((m₀, []), ((Option.none, Option.none), []), [])).bind fun x =>
    (schemeView (bertieRec er hd L) (x.2.2.2.take q) (Sch x.1)).map (dist x.1)

omit [SampleableType Ct] [SampleableType N] [SampleableType Kt] [Fintype Sec] [Nonempty Sec]
  [DecidableEq Hd] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Sec] in
/-- **Step 1 with opens, the extracted provider to the model provider of the link**, both with
the monitor: the runs are coupled at equal outputs, provider states related by `PRel`, equal
monitors, and recorded keys that are the encoded write keys and IVs of the recorded secrets. -/
theorem bytes_model_coupled [Fintype S] [Nonempty S]
    (hH : BertieHom G f Sg ks e) (hwE : WExpResp G e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (rngK : S → Rng)
    (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x) (a0 : Hs)
    {D : AEADDef Pt Ct (N × Hd) Kt} {hd : Hd} {tk : Sec → Kt × N}
    {er : BertieRecEnc Pt Ct N Hd Kt} (hR : BertieRecordHom D hd tk e er)
    (X : OracleAdv (LQG ⊕ Unit) (LAG ⊕ Bool) β) (hX : AllQ (GQ e dE R) X)
    (s : BSt) (st : PSt Sc W Sec) (hP : PRel f e s st) (m : Mon Hs) (kl : List (Sec × Sec)) :
    Couples
      (OracleAdv.run (monStep e a0 (bStepL rngK) kkB) X (s, m, kl.map (encKK er tk)))
      (OracleAdv.run (monStep e a0 (mStepL G ks e ((PMF.uniformFintype S).map f)) kkM) X
        (st, m, kl))
      (fun x y => x.1 = y.1 ∧ PRel f e x.2.1 y.2.1 ∧ x.2.2.1 = y.2.2.1 ∧
        x.2.2.2 = y.2.2.2.map (encKK er tk)) := by
  refine run_coupledOn (G := GQ e dE R)
    (fun (x : BSt × Mon Hs × List _) (y : PSt Sc W Sec × Mon Hs × List (Sec × Sec)) =>
      PRel f e x.1 y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 = y.2.2.map (encKK er tk)) _ _ ?_ X hX _ _
    ⟨hP, rfl, rfl⟩
  rintro ⟨s, m, kb⟩ ⟨st, m', kl⟩ q hq ⟨hP, hm, hk⟩
  obtain rfl : m = m' := hm
  obtain rfl : kb = kl.map (encKK er tk) := hk
  replace hP : PRel f e s st := hP
  rcases q with q | ⟨⟩
  · exact couples_map (lpStepSim hH hwE dE hdE rngK hkg hen s st q hq hP) _ _ _
      fun x y h => ⟨by rw [h.1], h.2, by rw [h.1], rfl⟩
  · have hk : kkB s = (kkM st).map (encKK er tk) := by
      simp only [kkB, kkM, derive_app_keys_enc hH hR hP.1]
      cases st.1.σ .CAT <;> cases st.1.σ .SAT <;> rfl
    simp only [monStep, hk]
    refine Couples_pure ?_
    cases monPass m <;> cases kkM st <;> simp [hP]

/-- **The oracle of the key-schedule game with connections under the reduction**: the oracle of
`hubNQ` under the lift of key queries and opens and under `redImpl`. -/
noncomputable def oM (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (zero : Sec) (a0 : Hs) (u : PMF Sec)
    (O : KSName → Bool) :
    Mon Hs × Unit × QSt W Hs ×
        (gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State → LQG ⊕ Unit →
      PMF ((LAG ⊕ Bool) × (Mon Hs × Unit × QSt W Hs ×
        (gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State)) :=
  OracleAdv.simOracle (redImpl e a0)
    (OracleAdv.simOracle (liftI (Sec := Sec)) (oQ G ks e zero a0 u O))

omit [Fintype Sec] [Nonempty Sec] [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W]
  [DecidableEq Hs] [DecidableEq Sec] [BertieDeps] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- A key query or a read of a name under the lift. -/
theorem simOracle_liftI_inl {T : Type} (O : T → PQQ → PMF (PAQ Sec × T)) (t : T) (q : PQG) :
    OracleAdv.simOracle (liftI (Sec := Sec)) O ((), t) (.inl q) =
      (O t (.inl q)).map fun y =>
        ((match y.1 with
          | .inl a => .inl a
          | .inr _ => .inl (.inl (.inl (.error INCORRECT_STATE))) : PAG Sec ⊕ Bool),
          ((), y.2)) := by
  simp only [OracleAdv.simOracle, liftI, OracleAdv.run_query, OracleAdv.run_ret, PMF.map_bind,
    PMF.pure_map]
  exact PMF.bind_pure_comp _ _

omit [Fintype Sec] [Nonempty Sec] [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W]
  [DecidableEq Hs] [DecidableEq Sec] [BertieDeps] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- An open under the lift. -/
theorem simOracle_liftI_open {T : Type} (O : T → PQQ → PMF (PAQ Sec × T)) (t : T) (x : Unit) :
    OracleAdv.simOracle (liftI (Sec := Sec)) O ((), t) (.inr x) =
      (O t (.inr (.inl ()))).map fun y =>
        ((match y.1 with
          | .inr (.inl b) => .inr b
          | _ => .inr false : PAG Sec ⊕ Bool), ((), y.2)) := by
  simp only [OracleAdv.simOracle, liftI, OracleAdv.run_query, OracleAdv.run_ret, PMF.map_bind,
    PMF.pure_map]
  exact PMF.bind_pure_comp _ _

omit [Fintype Sec] [Nonempty Sec] [DecidableEq W] [DecidableEq Sec] [BertieDeps]
  [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- A key query under the reduction. -/
theorem simOracle_red_key {U : Type} (a0 : Hs)
    (O' : U → PQG ⊕ Unit → PMF ((PAG Sec ⊕ Bool) × U)) (m : Mon Hs) (t : U) (q : KQ) :
    OracleAdv.simOracle (redImpl e a0) O' (m, t) (.inl (.inl (.inl (.key q)))) =
      (O' t (.inl (.inl (.inl q)))).map fun y =>
        match y.1 with
        | .inl (.inl (.inl r)) => (.inl (.inl (.inl r)), (monKey e a0 m q r, y.2))
        | _ => (.inl (.inl (.inl (.error INCORRECT_STATE))), (m, y.2)) := by
  simp only [OracleAdv.simOracle, redImpl, OracleAdv.run_query, PMF.map_bind]
  rw [← PMF.bind_pure_comp]
  refine congrArg _ (funext fun y => ?_)
  rcases y with ⟨(((r | r) | r) | b), t'⟩ <;> simp [OracleAdv.run_ret, PMF.pure_map]

omit [Fintype Sec] [Nonempty Sec] [DecidableEq W] [DecidableEq Sec] [BertieDeps]
  [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- A KEM query under the reduction. -/
theorem simOracle_red_kem {U : Type} (a0 : Hs)
    (O' : U → PQG ⊕ Unit → PMF ((PAG Sec ⊕ Bool) × U)) (m : Mon Hs) (t : U) (q : KemQ) :
    OracleAdv.simOracle (redImpl e a0) O' (m, t) (.inl (.inl (.inr q))) =
      (O' t (.inl (.inl (.inr q)))).map fun y =>
        match y.1 with
        | .inl (.inl (.inr r)) => (.inl (.inl (.inr r)), (m, y.2))
        | _ => (.inl (.inl (.inl (.error INCORRECT_STATE))), (m, y.2)) := by
  simp only [OracleAdv.simOracle, redImpl, OracleAdv.run_query, PMF.map_bind]
  rw [← PMF.bind_pure_comp]
  refine congrArg _ (funext fun y => ?_)
  rcases y with ⟨(((r | r) | r) | b), t'⟩ <;> simp [OracleAdv.run_ret, PMF.pure_map]

omit [Fintype Sec] [Nonempty Sec] [DecidableEq W] [DecidableEq Sec] [BertieDeps]
  [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- **A read under the reduction** is the `GET` of the name, with the encoding of the key as
answer and the monitor kept. -/
theorem simOracle_red_get {U : Type} (a0 : Hs)
    (O' : U → PQG ⊕ Unit → PMF ((PAG Sec ⊕ Bool) × U)) (m : Mon Hs) (t : U) (n : TLSnames) :
    OracleAdv.simOracle (redImpl e a0) O' (m, t) (.inl (.inr n)) =
      (O' t (.inl (.inr n))).map fun y =>
        match y.1 with
        | .inl (.inr r) => (.inl (.inr (r.map fun p => e.sec p.1)), (m, y.2))
        | _ => (.inl (.inr Option.none), (m, y.2)) := by
  simp only [OracleAdv.simOracle, redImpl, OracleAdv.run_query, PMF.map_bind]
  rw [← PMF.bind_pure_comp]
  refine congrArg _ (funext fun y => ?_)
  rcases y with ⟨(((r | r) | r) | b), t'⟩ <;> simp [OracleAdv.run_ret, PMF.pure_map]

omit [Fintype Sec] [Nonempty Sec] [DecidableEq W] [DecidableEq Sec] [BertieDeps]
  [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- An open under the reduction. -/
theorem simOracle_red_open {U : Type} (a0 : Hs)
    (O' : U → PQG ⊕ Unit → PMF ((PAG Sec ⊕ Bool) × U)) (m : Mon Hs) (t : U) (x : Unit) :
    OracleAdv.simOracle (redImpl e a0) O' (m, t) (.inr x) =
      match monPass m with
      | some d => (O' t (.inr ())).map fun y =>
          match y.1 with
          | .inr true => (.inr true, ((m.1, m.2 ++ [d]), y.2))
          | _ => (.inr false, (m, y.2))
      | Option.none => PMF.pure (.inr false, (m, t)) := by
  simp only [OracleAdv.simOracle, redImpl]
  cases monPass m with
  | none => simp [OracleAdv.run_ret, PMF.pure_map]
  | some d =>
    simp only [OracleAdv.run_query, PMF.map_bind]
    rw [← PMF.bind_pure_comp]
    refine congrArg _ (funext fun y => ?_)
    rcases y with ⟨(r | (_ | _)), t'⟩ <;> simp [OracleAdv.run_ret, PMF.pure_map]

/-- **The relation** of a state of the real packages with the monitor and the recorded secrets
and a state of `oM`: equal monitors, `HubRel` at the state of `hubN` it contains, `CurInv` and
`ConnInv`. -/
def RH {zero : Sec} {a0 : Hs} {u : PMF Sec} {O : KSName → Bool}
    (x : PSt Sc W Sec × Mon Hs × List (Sec × Sec))
    (y : Mon Hs × Unit × QSt W Hs ×
      (gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State) : Prop :=
  x.2.1 = y.1 ∧
    HubRel (G := G) (ks := ks) (e := e) (zero := zero) (a0 := a0) (u := u) (O := O) x.1
      (y.2.2.1.nst, y.2.2.2) ∧
    CurInv x.2.1 y.2.2.1.nst ∧ ConnInv x.2.1 x.2.2 y.2.2.1 y.2.2.2.2.2.2

omit [Fintype Sec] [Nonempty Sec] [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W]
  [DecidableEq Hs] [DecidableEq Sec] [Inhabited Rng] [Fintype C] [Nonempty C] in
omit [BertieDeps] in
/-- A key query keeps the digests of the accepted opens. -/
theorem monKey_snd (a0 : Hs) (m : Mon Hs) (q : KQ) (r : Except Int Handle_T) :
    (monKey e a0 m q r).2 = m.2 := by
  cases q with
  | xtr n h₁ h₂ => cases r <;> rfl
  | xpd n p args => cases r <;> cases n <;> rfl

omit [Fintype Sec] [Nonempty Sec] [BertieDeps] in
/-- The invariant of the connections at a state whose key tables contain the entries of the
tables of another state, with the monitor after a key query. -/
theorem connInv_mono {zero : Sec} {a0 : Hs} {u : PMF Sec} {O : KSName → Bool} {m m' : Mon Hs}
    {kl : List (Sec × Sec)} {qs : QSt W Hs} {nst' : NameSt W Hs} {s s' : HSt G ks zero a0 u O}
    (hm : m'.2 = m.2) (hT : TabGe (fun n => (kp s n).tab) s') (h : ConnInv m kl qs s) :
    ConnInv m' kl ⟨nst', qs.conns⟩ s' := by
  refine ⟨by rw [hm]; exact h.1, h.2.imp fun p cs hp => ?_⟩
  obtain ⟨⟨h1, e1⟩, ⟨h2, e2⟩⟩ := hp
  exact ⟨⟨h1, hT _ _ _ e1⟩, ⟨h2, hT _ _ _ e2⟩⟩

omit [Fintype Sec] [Nonempty Sec] [BertieDeps] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- A query of `PQ` of `hubNG` is the query of `hubN`, with its answer in the left summand. -/
theorem hubNG_inl (zero : Sec) (a0 : Hs) (u : PMF Sec) (O : KSName → Bool)
    (t : (hubN G ks e zero a0 u O).State) (q : PQ) :
    (hubNG G ks e zero a0 u O).oracle () t (.inl q) =
      ((hubN G ks e zero a0 u O).oracle () t q).map fun y => (.inl y.1, y.2) := by
  simp only [hubNG, hubN, KeyedGame.over, OracleAdv.simOracle, OProt.impl, nameLG,
    OracleAdv.run_bind, OracleAdv.run_ret, PMF.map_bind, PMF.bind_bind, PMF.pure_bind,
    PMF.pure_map]

omit [Fintype Sec] [Nonempty Sec] [BertieDeps] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- A query of `PQ` to `oM` before the step of the reduction: the query of `hubN` under the
lift, with the connections kept. -/
theorem oQ_lift_inl (zero : Sec) (a0 : Hs) (u : PMF Sec) (O : KSName → Bool)
    (qs : QSt W Hs) (gs : (gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State)
    (q : PQ) :
    OracleAdv.simOracle (liftI (Sec := Sec)) (oQ G ks e zero a0 u O) ((), (qs, gs))
        (.inl (.inl q)) =
      ((hubN G ks e zero a0 u O).oracle () (qs.nst, gs) q).map fun w =>
        ((.inl (.inl w.1) : PAG Sec ⊕ Bool), ((), ((⟨w.2.1, qs.conns⟩ : QSt W Hs), w.2.2))) := by
  rw [simOracle_liftI_inl, show oQ G ks e zero a0 u O (qs, gs) (.inl (.inl q)) = _ from
    hubNQ_inl zero a0 u O qs gs (.inl q)]
  erw [hubNG_inl, PMF.map_comp, PMF.map_comp]
  rfl

omit [Fintype Sec] [Nonempty Sec] [BertieDeps] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- **Step 2 with opens, a key query**: the step of the real packages with the monitor and the
oracle `oM` are coupled at equal answers and states related by `RH`. -/
theorem key_square (dE : Bytes_T) (zero : Sec) (a0 : Hs) (u : PMF Sec) (O : KSName → Bool)
    (x : PSt Sc W Sec × Mon Hs × List (Sec × Sec))
    (y : Mon Hs × Unit × QSt W Hs ×
      (gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State)
    (q : KQ) (hq : LGuard e dE (.key q)) (hR : RH (G := G) (ks := ks) (e := e) x y) :
    Couples (monStep e a0 (mStepL G ks e (PMF.uniformFintype Sc)) kkM x
        (.inl (.inl (.inl (.key q)))))
      (oM G ks e zero a0 u O y (.inl (.inl (.inl (.key q)))))
      (fun a b => a.1 = b.1 ∧ RH (G := G) (ks := ks) (e := e) a.2 b.2) := by
  obtain ⟨st, m, kl⟩ := x
  obtain ⟨m', ⟨⟩, qs, gs⟩ := y
  obtain ⟨hm, hH, hC, hN⟩ := hR
  obtain rfl : m = m' := hm
  have hg := hGuard_of_lGuard e dE q hq
  have c0 := hub_square_key dE zero a0 u O st (qs.nst, gs) (.inl q) hg hH
  have hs1 := hubN_curInv_key (G := G) (ks := ks) (zero := zero) (u := u) (O := O) dE m
    qs.nst gs q (by cases q <;> first | exact hq | exact hq.1) hC
  have hs2 := hubN_tab_mono (G := G) (ks := ks) (e := e) zero a0 u O
    (fun n => (kp gs.2.2.2 n).tab) qs.nst gs (.inl q) (fun _ _ _ h => h)
  have hL : mStepL G ks e (PMF.uniformFintype Sc) st (.inl (.inl (.key q))) =
      (mStepK G ks e (PMF.uniformFintype Sc) st (.inl q)).map fun x => (.inl x.1, x.2) := by
    simp only [mStepOn, mStepK, lModel, PMF.pure_map]
  have hl : ∀ a ∈ (mStepK G ks e (PMF.uniformFintype Sc) st (.inl q)).support,
      ∃ r, a.1 = .inl r := by
    intro a ha
    simp only [mStepK, PMF.support_pure, Set.mem_singleton_iff] at ha
    subst ha
    exact ⟨_, rfl⟩
  simp only [oM, monStep]
  rw [simOracle_red_key, oQ_lift_inl, PMF.map_comp, hL, PMF.map_comp]
  refine couples_map (couples_and_of_support
    (couples_and_of_support_right (couples_and_of_support_right c0 hs1) hs2) hl) _ _ _ ?_
  rintro a b ⟨⟨⟨⟨hab, hHR⟩, h1⟩, h2⟩, r, hr⟩
  have hb : b.1 = .inl r := hab ▸ hr
  simp only [Function.comp_def, hr, hb]
  exact ⟨trivial, rfl, hHR, h1 r hb, connInv_mono (monKey_snd a0 m q r) h2 hN⟩

omit [Fintype Sec] [Nonempty Sec] [BertieDeps] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- **Step 2 with opens, a KEM query.** -/
theorem kem_square (dE : Bytes_T) (zero : Sec) (a0 : Hs) (u : PMF Sec) (O : KSName → Bool)
    (x : PSt Sc W Sec × Mon Hs × List (Sec × Sec))
    (y : Mon Hs × Unit × QSt W Hs ×
      (gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State)
    (q : KemQ) (hq : KemGuard e q) (hR : RH (G := G) (ks := ks) (e := e) x y) :
    Couples (monStep e a0 (mStepL G ks e (PMF.uniformFintype Sc)) kkM x (.inl (.inl (.inr q))))
      (oM G ks e zero a0 u O y (.inl (.inl (.inr q))))
      (fun a b => a.1 = b.1 ∧ RH (G := G) (ks := ks) (e := e) a.2 b.2) := by
  obtain ⟨st, m, kl⟩ := x
  obtain ⟨m', ⟨⟩, qs, gs⟩ := y
  obtain ⟨hm, hH, hC, hN⟩ := hR
  obtain rfl : m = m' := hm
  have c0 := hub_square_key dE zero a0 u O st (qs.nst, gs) (.inr q) hq hH
  have hs1 := hubN_curInv_kem (G := G) (ks := ks) (e := e) (zero := zero) (a0 := a0) (u := u)
    (O := O) m qs.nst gs q hC
  have hs2 := hubN_tab_mono (G := G) (ks := ks) (e := e) zero a0 u O
    (fun n => (kp gs.2.2.2 n).tab) qs.nst gs (.inr q) (fun _ _ _ h => h)
  have hL : mStepL G ks e (PMF.uniformFintype Sc) st (.inl (.inr q)) =
      (mStepK G ks e (PMF.uniformFintype Sc) st (.inr q)).map fun x => (.inl x.1, x.2) := by
    simp only [mStepOn, mStepK, PMF.map_comp, Function.comp_def]
  have hl : ∀ a ∈ (mStepK G ks e (PMF.uniformFintype Sc) st (.inr q)).support,
      ∃ r, a.1 = .inr r := by
    intro a ha
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ha
    exact ⟨_, rfl⟩
  simp only [oM, monStep]
  rw [simOracle_red_kem, oQ_lift_inl, PMF.map_comp, hL, PMF.map_comp]
  refine couples_map (couples_and_of_support
    (couples_and_of_support_right (couples_and_of_support_right c0 hs1) hs2) hl) _ _ _ ?_
  rintro a b ⟨⟨⟨⟨hab, hHR⟩, h1⟩, h2⟩, r, hr⟩
  have hb : b.1 = .inr r := hab ▸ hr
  simp only [Function.comp_def, hr, hb]
  exact ⟨trivial, rfl, hHR, h1, connInv_mono rfl h2 hN⟩

omit [Fintype Sec] [Nonempty Sec] [Field Sc] [Fintype Sc] [Nonempty Sc]
  [DecidableEq Sec] [BertieDeps] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- Handles of opened connections at recorded digests differ from expand handles at digests
that are not recorded. -/
theorem conns_fresh (c s : Hs) (hc hs : GH KSName (ℕ × W) Hs)
    {cs : List (GH KSName (ℕ × W) Hs × GH KSName (ℕ × W) Hs)} {ds : List (Hs × Hs)}
    (hF : List.Forall₂ (fun p d => (∃ h, p.1 = .xpd .CAT h d.1) ∧ ∃ h, p.2 = .xpd .SAT h d.2)
      cs ds)
    (hd : ds.any (fun p => decide (p.1 = c) || decide (p.2 = s)) = false) :
    cs.any (fun p => decide (p.1 = .xpd .CAT hc c) || decide (p.2 = .xpd .SAT hs s)) =
      false := by
  induction hF with
  | nil => rfl
  | cons hab _ ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hd ⊢
    obtain ⟨⟨h1, e1⟩, ⟨h2, e2⟩⟩ := hab
    refine ⟨⟨?_, ?_⟩, ih hd.2⟩
    · rw [e1]
      intro h
      cases h
      exact hd.1.1 rfl
    · rw [e2]
      intro h
      cases h
      exact hd.1.2 rfl

omit [Fintype Sec] [Nonempty Sec] [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W]
  [DecidableEq Sec] [BertieDeps] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- The digests that the monitor passes are the current digests, and neither is recorded. -/
theorem monPass_some {m : Mon Hs} {d : Hs × Hs} (h : monPass m = some d) :
    m.1.1 = some d.1 ∧ m.1.2 = some d.2 ∧
      m.2.any (fun p => decide (p.1 = d.1) || decide (p.2 = d.2)) = false := by
  unfold monPass at h
  split at h
  · split_ifs at h with hany
    cases h
    exact ⟨‹_›, ‹_›, by simpa using hany⟩
  · cases h

omit [Fintype Sec] [Nonempty Sec] [BertieDeps] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- **Step 2 with opens, an open**: the monitor with the secrets of the real packages and the
oracle `oM` accept the same opens. -/
theorem open_square (zero : Sec) (a0 : Hs) (u : PMF Sec) (O : KSName → Bool)
    (x : PSt Sc W Sec × Mon Hs × List (Sec × Sec))
    (y : Mon Hs × Unit × QSt W Hs ×
      (gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State)
    (hR : RH (G := G) (ks := ks) (e := e) x y) :
    Couples (monStep e a0 (mStepL G ks e (PMF.uniformFintype Sc)) kkM x (.inr ()))
      (oM G ks e zero a0 u O y (.inr ()))
      (fun a b => a.1 = b.1 ∧ RH (G := G) (ks := ks) (e := e) a.2 b.2) := by
  obtain ⟨st, m, kl⟩ := x
  obtain ⟨m', ⟨⟩, qs, gs⟩ := y
  obtain ⟨hm, hH, hC, hN⟩ := hR
  obtain rfl : m = m' := hm
  have hI := hH.2
  simp only [oM, monStep]
  rw [simOracle_red_open]
  rcases hp : monPass m with _ | d
  · exact Couples_pure ⟨rfl, rfl, hH, hC, hN⟩
  · obtain ⟨hd1, hd2, hany⟩ := monPass_some hp
    simp only []
    rw [simOracle_liftI_open, oQ_open, PMF.pure_map, PMF.pure_map]
    refine Couples_pure ?_
    rcases hσc : st.1.σ .CAT with _ | c
    · have hc : qs.nst.cur .CAT = Option.none := hI.emp .CAT hσc rfl (by simp)
      simp only [kkM, hσc, hc]
      exact ⟨trivial, rfl, hH, hC, hN⟩
    · obtain ⟨gc, honc, hcc, -, htc⟩ := hI.sec .CAT c hσc
      replace hcc : qs.nst.cur .CAT = some gc := hcc
      rcases hσs : st.1.σ .SAT with _ | sv
      · have hs : qs.nst.cur .SAT = Option.none := hI.emp .SAT hσs rfl (by simp)
        simp only [kkM, hσc, hσs, hs, hcc]
        exact ⟨trivial, rfl, hH, hC, hN⟩
      · obtain ⟨gs', hons, hcs, -, hts⟩ := hI.sec .SAT sv hσs
        replace hcs : qs.nst.cur .SAT = some gs' := hcs
        obtain ⟨h1, d1, rfl, e1⟩ := hC.1 gc hcc
        obtain ⟨h2, d2, rfl, e2⟩ := hC.2 gs' hcs
        obtain rfl : d1 = d.1 := Option.some.inj (e1.symm.trans hd1)
        obtain rfl : d2 = d.2 := Option.some.inj (e2.symm.trans hd2)
        have hfr := conns_fresh d.1 d.2 h1 h2 hN.1 hany
        simp only [kkM, hσc, hσs, hcc, hcs, hfr]
        refine ⟨rfl, rfl, hH, hC, ?_, ?_⟩
        · exact List.rel_append hN.1 (List.Forall₂.cons ⟨⟨h1, rfl⟩, ⟨h2, rfl⟩⟩ List.Forall₂.nil)
        · exact List.rel_append hN.2
            (List.Forall₂.cons ⟨⟨honc, htc⟩, ⟨hons, hts⟩⟩ List.Forall₂.nil)

omit [Fintype Sec] [Nonempty Sec] [BertieDeps] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- **The square of a read in the game with reads and connections.** At a name of `GetGuard`
with an output key, the read answers the key of the real packages at the name, and keeps the
name layer, the invariant of the hub and the key tables. -/
theorem get_square_q (zero : Sec) (a0 : Hs) (u : PMF Sec) (O : KSName → Bool)
    {st : PSt Sc W Sec} (qs : QSt W Hs) {s : HSt G ks zero a0 u O}
    (hI : HubInv st qs.nst s) (n : TLSnames) (hq : GetGuard n ∧ O (nm n) = true) :
    ∃ (a : GA Sec) (s' : HSt G ks zero a0 u O),
      (hubNQ G ks e zero a0 u O).oracle () (qs, (), (), Option.none, s) (.inl (.inr n)) =
          PMF.pure (.inl (.inr a), (qs, (), (), Option.none, s')) ∧
        a.map Prod.fst = st.1.σ n ∧ HubInv st qs.nst s' ∧
        ∀ m, (kp s' m).tab = (kp s m).tab := by
  cases hσ : st.1.σ n with
  | none =>
    have hc : qs.nst.cur (nm n) = Option.none := hI.emp n hσ hq.1.1 hq.1.2
    refine ⟨Option.none, s, ?_, rfl, hI, fun _ => rfl⟩
    simp only [hubNQ, KeyedGame.over, OracleAdv.simOracle, OProt.impl, nameLQ, nameLG, hc,
      OracleAdv.bind]
    erw [OracleAdv.run_ret, PMF.pure_map]
    rfl
  | some v =>
    obtain ⟨g, hon, hc, hname, htab⟩ := hI.sec n v hσ
    have hg : (gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).oracle ()
        ((), (), Option.none, s) ⟨.key (nm n), .get g⟩ =
        PMF.pure (⟨.key (nm n), .key v hon⟩,
          ((), (), Option.none, putK s (nm n) (kp s (nm n)))) := by
      erw [gks_get (I := bI G ks zero a0 u O) (g := cfgReal (bI G ks zero a0 u O)) () _ _ g
        hname (by exact hq.2),
        hub_key () s _ _ _ (keyStep_get _ _ _ _ _ _ _ g (v, hon) htab), PMF.pure_map]
      rfl
    refine ⟨some (v, hon), putK s (nm n) (kp s (nm n)), ?_, rfl, hubInv_putK_self hI (nm n),
      fun m => by simp⟩
    simp only [hubNQ, KeyedGame.over, OracleAdv.simOracle, OProt.impl, nameLQ, nameLG, hc,
      OracleAdv.bind]
    erw [OracleAdv.run_query, hg, PMF.pure_bind, OracleAdv.run_ret, PMF.pure_map]
    rfl

omit [Fintype Sec] [Nonempty Sec] [BertieDeps] [Inhabited Rng] [Fintype C] [Nonempty C] in
/-- **Step 2 with opens.** The run of an adversary of the link interface with opens at the read
set `R` at the model provider with the monitor and its run at `oM` are coupled, at equal outputs
and states related by `RH`, when the names of `R` have output keys. -/
theorem model_hub_coupled (dE : Bytes_T) (zero : Sec) (a0 : Hs) (u : PMF Sec)
    (O : KSName → Bool) (hRO : ∀ n, R n → O (nm n) = true)
    (X : OracleAdv (LQG ⊕ Unit) (LAG ⊕ Bool) β) (hX : AllQ (GQ e dE R) X)
    (x : PSt Sc W Sec × Mon Hs × List (Sec × Sec))
    (y : Mon Hs × Unit × QSt W Hs ×
      (gks (bI G ks zero a0 u O) (cfgReal (bI G ks zero a0 u O))).State)
    (hR : RH (G := G) (ks := ks) (e := e) x y) :
    Couples (OracleAdv.run (monStep e a0 (mStepL G ks e (PMF.uniformFintype Sc)) kkM) X x)
      (OracleAdv.run (oM G ks e zero a0 u O) X y)
      (fun a b => a.1 = b.1 ∧ RH (G := G) (ks := ks) (e := e) a.2 b.2) := by
  refine run_coupledOn (G := GQ e dE R) (RH (G := G) (ks := ks) (e := e)) _ _ ?_ X hX x y hR
  intro x y q hq hR
  rcases q with ((lq | kq) | n) | ⟨⟩
  · cases lq with
    | key q => exact key_square dE zero a0 u O x y q hq hR
    | pub c =>
      obtain ⟨st, m, kl⟩ := x
      obtain ⟨m', t⟩ := y
      have h1 : mStepL G ks e (PMF.uniformFintype Sc) st (.inl (.inl (.pub c))) =
          PMF.pure (.inl (.inl (.ok (hdl (pubName c)))), st) := by
        simp [mStepOn, lModel]
      have h2 : oM G ks e zero a0 u O (m', t) (.inl (.inl (.inl (.pub c)))) =
          PMF.pure (.inl (.inl (.inl (.ok (hdl (pubName c))))), (m', t)) := by
        simp [oM, OracleAdv.simOracle, redImpl, OracleAdv.run_ret, PMF.pure_map]
      simp only [monStep]
      rw [h1, h2, PMF.pure_map]
      exact Couples_pure ⟨rfl, hR⟩
  · exact kem_square dE zero a0 u O x y kq hq hR
  · obtain ⟨st, m, kl⟩ := x
    obtain ⟨m', ⟨⟩, qs, ⟨⟩, ⟨⟩, d, s⟩ := y
    obtain ⟨hm, ⟨hd, hI⟩, hC, hN⟩ := hR
    obtain rfl : m = m' := hm
    obtain rfl : d = Option.none := hd
    obtain ⟨a, s', ha, haσ, hI', htab⟩ :=
      get_square_q (e := e) zero a0 u O qs hI n ⟨hq.1, hRO n hq.2⟩
    have h1 : mStepL G ks e (PMF.uniformFintype Sc) st (.inr n) =
        PMF.pure (.inr (mGet e st n), st) := rfl
    have h2 : oM G ks e zero a0 u O (m, (), qs, (), (), Option.none, s) (.inl (.inr n)) =
        PMF.pure (.inl (.inr (a.map fun p => e.sec p.1)),
          (m, (), qs, (), (), Option.none, s')) := by
      simp only [oM]
      rw [simOracle_red_get, simOracle_liftI_inl,
        show oQ G ks e zero a0 u O (qs, (), (), Option.none, s) (.inl (.inr n)) = _ from ha]
      erw [PMF.pure_map, PMF.pure_map]
      rfl
    simp only [monStep]
    rw [h1, h2, PMF.pure_map]
    refine Couples_pure ⟨?_, rfl, ⟨rfl, hI'⟩, hC,
      connInv_mono rfl (fun n g w h => by rw [htab]; exact h) hN⟩
    replace haσ : a.map Prod.fst = st.1.σ n := haσ
    simp only [mGet, ← haσ, Option.map_map]
    rfl
  · exact open_square zero a0 u O x y hR

/-- **The read of the connection `j`** as a function of the connections and the key tables of
`CAT` and `SAT`. -/
noncomputable def rdQ {zero : Sec} {a0 : Hs} {u : PMF Sec} {O : KSName → Bool} (qs : QSt W Hs)
    (s : HSt G ks zero a0 u O) (j : ℕ) : CR Sec :=
  (qs.conns[j]?).bind fun p => ((kp s .CAT).tab p.1).bind fun a =>
    ((kp s .SAT).tab p.2).map fun b => (a, b)

omit [Fintype Sec] [Nonempty Sec] [Fintype C] [Nonempty C] in
/-- **The first phase in `hubNQ` under the reduction**: the output distribution of the reduction
`bytesRedQ` followed by the reads of the connections is the run of the handle form at `oM`
followed by the reads at the final state. -/
theorem outDist_hubNQ [Fintype S] [Nonempty S] (zero : Sec) (a0 : Hs) (u : PMF Sec)
    (O : KSName → Bool) (q : ℕ)
    {dE : Bytes_T} {rngK : S → Rng} {rd : BSt → L₂ → L₁}
    {op : In → L₁ → BSt → PMF ((Out × L₁) × BSt)}
    (T : ThreadedViaP (bStepL rngK) (LPGuard e dE R) rd op)
    (Adv : OracleAdv (In ⊕ Unit) (Out ⊕ Bool) β) (l : L₂) :
    outDist (hubNQ G ks e zero a0 u O) (readRedQ q (bytesRedQ a0 T Adv l)) =
      (OracleAdv.run (oM G ks e zero a0 u O) (handleFormQ T Adv l)
        (((Option.none, Option.none), []), (), (hubNQ G ks e zero a0 u O).init)).bind fun y =>
        (OracleAdv.run (oQ G ks e zero a0 u O) (readConns q) y.2.2.2).map fun z =>
          (y.1, z.1) := by
  have h1 := run_simFst (liftI (Sec := Sec)) (oQ G ks e zero a0 u O) (bytesRedQ a0 T Adv l) ()
    (hubNQ G ks e zero a0 u O).init
  have h2 := run_simFst (redImpl e a0)
    (OracleAdv.simOracle (liftI (Sec := Sec)) (oQ G ks e zero a0 u O)) (handleFormQ T Adv l)
    ((Option.none, Option.none), []) ((), (hubNQ G ks e zero a0 u O).init)
  unfold outDist readRedQ
  erw [PMF.pure_bind, OracleAdv.run_bind, h1, h2]
  simp only [OracleAdv.run_bind, OracleAdv.run_ret]
  erw [PMF.bind_map, PMF.map_bind, PMF.bind_map]
  refine congrArg _ (funext fun y => ?_)
  change PMF.map Prod.fst ((OracleAdv.run (oQ G ks e zero a0 u O) (readConns q) y.2.2.2).bind
    fun z => PMF.pure ((y.1, z.1), z.2)) = _
  rw [PMF.map_bind]
  simp only [PMF.pure_map]
  exact PMF.bind_pure_comp _ _

omit [SampleableType N] [SampleableType Kt] [DecidableEq Hd] in
/-- **Hop 1 with `q` connections, the link.** Let `op` be key operations of the extracted code
under the contract `ThreadedViaP` at the provider of the extraction, with reads of the names of
a read set `R` whose names have output keys. The game at
the extracted code with `q` connections, in which every accepted open records the keys that
`derive_app_keys` derives on the store and the record schedule runs against Bertie's record
layer at the recorded keys, outputs `true` with the probability of the acceptance, in the real
key-schedule game with connections `hubNQ`, of the reduction `recRedQ` of the real game at the
reduction `bytesRedQ` of the adversary. -/
theorem rec_link_q [Fintype S] [Nonempty S]
    (hH : BertieHom G f Sg ks e) (hwE : WExpResp G e) (dE : Bytes_T)
    (hdE : BertieDeps.hash .SHA256 #[] = .ok dE) (rngK : S → Rng)
    (hkg : ∀ x, e.kgCoins (rngK x) = x) (hen : ∀ x, e.encCoins (rngK x) = x)
    (hν : (PMF.uniformFintype S).map f = PMF.uniformFintype Sc) (zero : Sec) (a0 : Hs)
    (u : PMF Sec) (O : KSName → Bool) (hO : O .CAT = true ∧ O .SAT = true)
    (hRO : ∀ n, R n → O (nm n) = true)
    {D : AEADDef Pt Ct (N × Hd) Kt} {hd : Hd} {tk : Sec → Kt × N}
    {er : BertieRecEnc Pt Ct N Hd Kt} (hR : BertieRecordHom D hd tk e er) (nce : N → ℕ → N)
    (L : ℕ) (hhd : er.hd hd = recHdr (er.plen + 17)) (hnE : NonceEnc er nce L)
    (hL : L < 2 ^ 64) (q : ℕ) (Sch : β → OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V)
    (dist : β → V → Bool)
    {rd : BSt → L₂ → L₁} {op : In → L₁ → BSt → PMF ((Out × L₁) × BSt)}
    (T : ThreadedViaP (bStepL rngK) (LPGuard e dE R) rd op)
    (Adv : OracleAdv (In ⊕ Unit) (Out ⊕ Bool) β) (l : L₂) (m₀ : TLSkeyscheduler_T)
    (hm₀ : KRel e m₀ (⟨fun _ => Option.none, Option.none⟩ : KSt W Sec)) :
    (recRealBytesQ q er hd L Sch dist a0 T Adv l m₀) true =
      (hubNQ G ks e zero a0 u O).accept
        (recRedQ q D tk nce hd L Sch dist Option.none (bytesRedQ a0 T Adv l)) := by
  rw [accept_recRedQ, outDist_hubNQ, PMF.bind_bind]
  refine congrArg (fun p : PMF Bool => p true) ?_
  have c1 := bytes_model_coupled hH hwE dE hdE rngK hkg hen a0 hR (handleFormQ T Adv l)
    (allQ_handleFormQ T Adv l) (m₀, [])
    ((⟨fun _ => Option.none, Option.none⟩ : KSt W Sec), []) ⟨hm₀, [], rfl, rfl⟩
    ((Option.none, Option.none), []) []
  rw [hν] at c1
  have c2 := model_hub_coupled (G := G) (ks := ks) (e := e) dE zero a0 u O hRO
    (handleFormQ T Adv l) (allQ_handleFormQ T Adv l)
    (((⟨fun _ => Option.none, Option.none⟩ : KSt W Sec), []),
      ((Option.none, Option.none), []), [])
    (((Option.none, Option.none), []), (), (hubNQ G ks e zero a0 u O).init)
    (by
      refine ⟨rfl, hubRel_init G ks e zero a0 u O, ?_, List.Forall₂.nil, List.Forall₂.nil⟩
      exact And.intro (fun g h => by cases h) (fun g h => by cases h))
  have e1 := bind_eq_of_couples c1
    (fun x => (schemeView (bertieRec er hd L) (x.2.2.2.take q) (Sch x.1)).map (dist x.1))
    (fun y => (multiView D nce hd L
      (modesOf ((y.2.2.2.take q).map fun cs => (tk cs.1, tk cs.2))) (Sch y.1)).map (dist y.1))
    (fun x y h => by
      have hs := schemeView_sim (bertieRec_sim hR nce L hhd hnE hL)
        ((y.2.2.2.take q).map fun cs => (tk cs.1, tk cs.2)) (Sch y.1)
      rw [List.map_map] at hs
      rw [h.1, h.2.2.2, ← List.map_take]
      exact congrArg (PMF.map (dist y.1)) (hs.trans (schemeView_recModel D nce hd L _ _)))
  have e2 := bind_eq_of_couples c2
    (fun y => (multiView D nce hd L
      (modesOf ((y.2.2.2.take q).map fun cs => (tk cs.1, tk cs.2))) (Sch y.1)).map (dist y.1))
    (fun y => ((OracleAdv.run (oQ G ks e zero a0 u O) (readConns q) y.2.2.2).map fun z =>
      (y.1, z.1)).bind (tailQ q D tk nce hd L Sch dist Option.none))
    (by
      rintro ⟨o, st, m, kl⟩ ⟨o', m', ⟨⟩, qs, ⟨⟩, ⟨⟩, d, s⟩ ⟨ho, hm, ⟨hd', hI⟩, hC, hN⟩
      obtain rfl : d = Option.none := hd'
      obtain rfl : o = o' := ho
      obtain ⟨l', s', hrun, -, hl, hj⟩ := oQ_readConns (e := e) zero a0 u O hO qs q s hN
      simp only []
      rw [hrun]
      erw [PMF.pure_map, PMF.pure_bind]
      simp only [tailQ, viewQ, modeOf_reads tk l' kl q _ hl hj]
      rw [PMF.bind_const])
  unfold recRealBytesQ
  exact e1.trans e2

end Link

end CatCrypt.Crypto.TLS.Bertie.RecordMultiLink
