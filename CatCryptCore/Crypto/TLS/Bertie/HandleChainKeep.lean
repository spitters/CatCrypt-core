/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.HandleChain

/-!
# The Finished functions on the local state of the chain

The programs of the four Finished functions of `HandleMac` ask MAC queries and expand queries
into names other than `CHT` and `SHT`, at the handle of a name. Such queries keep the values at
`CHT` and `SHT`, the KEM secret keys and the signing table, so the runs of the programs keep the
read and the invariant of the hello slots and of the server slot after ServerHello. The contract
of the Finished functions therefore lifts to the provider of the chain and its local state
`ChH`.

## Main definitions

* `KeepQ` — the queries that keep the values at `CHT` and `SHT`
* `finOpCh` — the Finished functions on the state of the chain
* `finChThreaded` — the Finished functions under the contract of the chain

## Main results

* `allQ_keep_liftKM` — a lifted program of expand queries of `KeepL` asks queries of `KeepQ`
* `allQ_keep_gsfProg`, `allQ_keep_pcfProg`, `allQ_keep_psfProg`, `allQ_keep_gcfProg`
* `htEq_run_liftInl` — a run of a program of `KeepQ` at the provider of the chain ends in a
  state of `HTEq`
* `finCh_keep` — the runs of the Finished programs keep the hello and server slots
-/

@[expose] public section

set_option autoImplicit false
set_option linter.concreteInstances false

open Bertie

namespace CatCrypt.Crypto.TLS.Bertie.HandleChain

open CatCrypt.Crypto.OracleAdv (AllQ)
open CatCrypt.Crypto CatCrypt.Crypto.HandleContract
open CatCrypt.Crypto.TLS.Bertie.HandleProbe CatCrypt.Crypto.TLS.Bertie.HandleStep
open CatCrypt.Crypto.TLS.Bertie.HandleKem CatCrypt.Crypto.TLS.Bertie.HandleLink
open CatCrypt.Crypto.TLS.Bertie.HandleWhole CatCrypt.Crypto.TLS.Bertie.HandleMac
open CatCrypt.Crypto.TLS.Bertie.HandleSig
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open Spec

/-! ## The queries that keep the hello slots -/

/-- The link queries that keep the values at `CHT` and `SHT`: an expand query into another name
at the handle of a name. -/
def KeepL : LQ → Prop
  | .key (.xpd n p _) => n ≠ .CHT ∧ n ≠ .SHT ∧ ∃ a, p = hdl a
  | _ => False

/-- The queries on `LQG ⊕ MacQ` that keep the values at `CHT` and `SHT`: the MAC queries, and the
link queries of `KeepL`. -/
def KeepQ : LQG ⊕ MacQ → Prop
  | .inl (.inl (.inl q)) => KeepL q
  | .inl _ => False
  | .inr _ => True

/-- A lifted program of the key interface whose queries are in `KeepL` asks queries of
`KeepQ`. -/
theorem allQ_keep_liftKM {β γ : Type} (g : β → γ) (p : KProg LQ (Except Int Handle_T) β)
    (hp : p.All KeepL) : AllQ KeepQ (liftKM g p) := by
  unfold liftKM
  induction p with
  | ret b => trivial
  | query q k ih => exact ⟨hp.1, fun a => ih _ (hp.2 _)⟩

/-- The program of `derive_app_handles` asks queries of `KeepL`. -/
theorem keepL_appProg (t : Bytes_T) : (HandleLink.appProg t).All KeepL :=
  ⟨⟨by decide, by decide, _, rfl⟩, fun _ => all_onOk _ _
    ⟨⟨by decide, by decide, _, rfl⟩, fun _ => all_onOk _ _
    ⟨⟨by decide, by decide, _, rfl⟩, fun _ => all_onOk _ _ trivial⟩⟩⟩

variable [BertieDeps]

variable {S Sc W Tr Hs VK SK Sig Sec Rng C Out : Type}

/-- The program of `get_server_finished` asks queries of `KeepQ`. -/
theorem allQ_keep_gsfProg (o : Except Int HandshakeData_T → Out) (l : Option FinPh) :
    AllQ KeepQ (gsfProg o () l) := by
  unfold gsfProg
  split
  · split
    · simp [AllQ]
    · refine ⟨trivial, fun a => ?_⟩
      dsimp only
      repeat' split
      all_goals simp [AllQ, allQ_keep_liftKM _ _ (keepL_appProg _)]
  · simp [AllQ]

/-- The program of `put_client_finished` asks queries of `KeepQ`. -/
theorem allQ_keep_pcfProg (o : Except Int ServerPostClientFinished_T → Out) (cf : HandshakeData_T)
    (l : Option FinPh) : AllQ KeepQ (pcfProg o cf l) := by
  unfold pcfProg
  split
  · split
    · simp [AllQ]
    · split
      · simp [AllQ]
      · refine ⟨trivial, fun a => ?_⟩
        dsimp only
        repeat' split
        all_goals first
          | refine ⟨by simp [KeepQ, KeepL], fun a' => ?_⟩
            dsimp only
            split <;> simp [AllQ]
          | simp [AllQ]
  · simp [AllQ]

/-- The program of `put_server_finished` asks queries of `KeepQ`. -/
theorem allQ_keep_psfProg (o : Except Int Unit → Out) (sf : HandshakeData_T)
    (l : Option FinPh) : AllQ KeepQ (psfProg o sf l) := by
  unfold psfProg
  split
  · split
    · simp [AllQ]
    · split
      · simp [AllQ]
      · refine ⟨trivial, fun a => ?_⟩
        dsimp only
        repeat' split
        all_goals simp [AllQ, allQ_keep_liftKM _ _ (keepL_appProg _)]
  · simp [AllQ]

/-- The program of `get_client_finished` asks queries of `KeepQ`. -/
theorem allQ_keep_gcfProg (o : Except Int (HandshakeData_T × ClientPostClientFinished_T) → Out)
    (l : Option FinPh) : AllQ KeepQ (gcfProg o () l) := by
  unfold gcfProg
  split
  · split
    · simp [AllQ]
    · refine ⟨trivial, fun a => ?_⟩
      dsimp only
      repeat' split
      all_goals first
        | refine ⟨by simp [KeepQ, KeepL], fun a' => ?_⟩
          dsimp only
          split <;> simp [AllQ]
        | simp [AllQ]
  · simp [AllQ]

/-! ## The keep step -/

section Keep

variable [Field Sc] [Inhabited Rng] [Fintype C] [Nonempty C] {G : DHGroup Sc W} {f : S → Sc}
  {Sg : PSigScheme Tr VK SK Sig} {ks : TlsKS W Tr Hs Sec}
  {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}

/-- A query of `KeepQ` at the provider with MAC queries keeps the values at `CHT` and `SHT` and
the KEM secret keys. -/
theorem keepQ_step [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e) (rngK : S → Rng)
    (s : BSt) (q : LQG ⊕ MacQ) (hq : KeepQ q) :
    ∀ x ∈ (bStepLM rngK s q).support,
      bGet x.2 .CHT = bGet s .CHT ∧ bGet x.2 .SHT = bGet s .SHT ∧ x.2.2 = s.2 := by
  rcases q with (((q | q) | q) | q)
  · rcases q with c | (⟨n, h₁, h₂⟩ | ⟨n, p, args⟩)
    · exact hq.elim
    · exact hq.elim
    · obtain ⟨hn₁, hn₂, a, rfl⟩ := hq
      intro x hx
      simp only [bStepM, bStepOn, lStep, bStep, PMF.pure_map, PMF.support_pure,
        Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨XPD_get_ne hH s.1 n a .CHT args (Ne.symm hn₁),
        XPD_get_ne hH s.1 n a .SHT args (Ne.symm hn₂), rfl⟩
  · exact hq.elim
  · exact hq.elim
  · intro x hx
    simp only [bStepM, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨rfl, rfl, rfl⟩

/-- **The keep step.** A run of a lifted program of `KeepQ` at the provider of the chain ends in
a state of `HTEq` with the start state. -/
theorem htEq_run_liftInl [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e) (rngK : S → Rng)
    {β : Type} (d : LAG ⊕ MacA) (p : OracleAdv (LQG ⊕ MacQ) (LAG ⊕ MacA) β) (hp : AllQ KeepQ p)
    (s : BSt × List Bytes_T) :
    ∀ x ∈ (OracleAdv.run (bStepC rngK e) (liftInl (Q' := SigQ) (A' := SigA) d p) s).support,
      HTEq x.2 s := by
  intro x hx
  obtain ⟨s, t⟩ := s
  rw [run_liftInl (bStepLM rngK) (bStepC rngK e) (fun _ _ _ => rfl), PMF.mem_support_map_iff]
    at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨h1, h2, h3⟩ := OracleAdv.AllQ.run_inv (bStepLM rngK)
    (fun u => bGet u .CHT = bGet s .CHT ∧ bGet u .SHT = bGet s .SHT ∧ u.2 = s.2) KeepQ
    (fun u q hu hq z hz => by
      obtain ⟨g1, g2, g3⟩ := keepQ_step hH rngK u q hq z hz
      exact ⟨g1.trans hu.1, g2.trans hu.2.1, g3.trans hu.2.2⟩)
    p hp s ⟨rfl, rfl, rfl⟩ y hy
  exact ⟨h1, h2, h3, rfl⟩

/-- The Finished functions on the state of the chain: `finOp` on the slot of the Finished
functions and the store, with its output in the right summand; the hello and server slots and
the signing table are kept. -/
noncomputable def finOpCh (i : FinIn) (l : ChSt) (s : BSt × List Bytes_T) :
    PMF (((Out ⊕ FinOut) × ChSt) × (BSt × List Bytes_T)) :=
  (((finOp i l.2 s.1).map fun x => ((Sum.inr x.1.1, x.1.2), x.2)).map
    fun x => (x.1, (x.2, s.2))).map fun x => ((x.1.1, (l.1, x.1.2)), x.2)

/-- `finOpCh` as one image of `finOp`. -/
theorem finOpCh_eq (i : FinIn) (l : ChSt) (s : BSt × List Bytes_T) :
    finOpCh (Out := Out) i l s =
      (finOp i l.2 s.1).map fun x => ((Sum.inr x.1.1, (l.1, x.1.2)), (x.2, s.2)) := by
  simp only [finOpCh, PMF.map_comp, Function.comp_def]

/-- The programs of the four Finished functions ask queries of `KeepQ`. -/
theorem allQ_keep_finThreaded [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e)
    (hHR : HashRange e) (hX : ExpandTotal) (dE : Bytes_T) (R : TLSnames → Prop)
    (rngK : S → Rng) (i : FinIn) (l : Option FinPh) :
    AllQ KeepQ ((finThreaded hH hHR hX dE R rngK).prog i l) := by
  rcases i with ((u | cf) | sf) | u
  · exact allQ_keep_gsfProg (Out := FinOut) (fun o => .inl (.inl (.inl o))) l
  · exact allQ_keep_pcfProg (Out := FinOut) (fun o => .inl (.inl (.inr o))) cf l
  · exact allQ_keep_psfProg (Out := FinOut) (fun o => .inl (.inr o)) sf l
  · exact allQ_keep_gcfProg _ l

/-- The contract of the Finished functions at the provider of the chain, on the slot of the
Finished functions. -/
noncomputable abbrev finThreadedC [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e)
    (hHR : HashRange e) (hX : ExpandTotal) (dE : Bytes_T) (R : TLSnames → Prop)
    (rngK : S → Rng) :=
  ((finThreaded hH hHR hX dE R rngK).mapOut (Sum.inr (α := Out))).liftFst (bStepC rngK e)
    (fun _ _ _ => rfl) (CGuard ks e dE R) (fun _ h => h) (.inr (.ok none))

/-- **The runs of the Finished programs keep the hello and server slots**: the `hkeep` of
`focusSnd` at `id id`. -/
theorem finCh_keep [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e)
    (hHR : HashRange e) (hX : ExpandTotal) (dE : Bytes_T) (R : TLSnames → Prop)
    (rngK : S → Rng) (n : ℕ) (i : FinIn) (l : Option FinPh) (m : WStH × Option SrvPH)
    (s : BSt × List Bytes_T) (hm : WInvP s.1 m.1 ∧ SPInv n s m.2) :
    ∀ x ∈ (OracleAdv.run (bStepC rngK e)
        ((finThreadedC (Out := Out) hH hHR hX dE R rngK).prog i l) s).support,
      (WInvP x.2.1 (id m).1 ∧ SPInv n x.2 (id m).2) ∧
        (rdW x.2.1 (id m).1, rdPS x.2 (id m).2) = id (rdW s.1 m.1, rdPS s m.2) := by
  intro x hx
  have hE : HTEq x.2 s := htEq_run_liftInl hH rngK _ _
    (OracleAdv.AllQ.bind (allQ_keep_finThreaded hH hHR hX dE R rngK i l) fun _ => by trivial) s x hx
  exact htEq_slots hE m hm

/-- **The Finished functions under the contract of the chain**: `finThreaded` with its output in
the right summand, lifted to the provider of the chain by `liftFst`, on the slot of the Finished
functions of `ChH` by `focusSnd`, with the hello and server slots kept. -/
noncomputable def finChThreaded [Fintype S] [Nonempty S] (hH : BertieHom G f Sg ks e)
    (hHR : HashRange e) (hX : ExpandTotal) (dE : Bytes_T) (R : TLSnames → Prop)
    (rngK : S → Rng) (n : ℕ) :
    ThreadedViaI (bStepC rngK e) (CGuard ks e dE R) (ChInv n) rdCh (finOpCh (Out := Out)) :=
  (finThreadedC hH hHR hX dE R rngK).focusSnd
    (fun s (m : WStH × Option SrvPH) => WInvP s.1 m.1 ∧ SPInv n s m.2)
    (fun s (m : WStH × Option SrvPH) => (rdW s.1 m.1, rdPS s m.2)) id id
    (fun i l m s _ hm => finCh_keep hH hHR hX dE R rngK n i l m s hm)

end Keep

end CatCrypt.Crypto.TLS.Bertie.HandleChain
