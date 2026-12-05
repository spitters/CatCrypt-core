/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.AKE.RecordView

/-!
# The TLS 1.3 record layer as a scheme

A record scheme `RecScheme K St Pt Ct` is the record layer of one direction of a TLS 1.3
connection as a record of algorithms: `init` derives the state of a writer or a reader (the
write key, the IV and the sequence number) from the key material of the direction, `sealRec`
protects a plaintext and advances the state, `openRec` opens a ciphertext and advances the state
on a record it accepts. A `none` answer of `sealRec` or `openRec` is a refused or rejected record
and
leaves the state unchanged.

The view `RecScheme.view R tk Sch k` of a scheme runs the record schedule `Sch` of core
`RecordView` against the two directions of `R`, whose key material `tk` derives from the client
and the server application traffic secrets of the session key `k`. The model scheme
`recModel D nce hd L` seals and opens the record of sequence number `i < L` by the AEAD scheme
`D` at the nonce `nce iv i` and the header `hd`; its view is the real view `recRealView` of core
`RecordView` (`view_recModel`).

A simulation `RecScheme.Sim R' R ρ encK` relates the states of `R'` and `R` by `ρ`: the states
initialised from encoded key material are related, and from related states sealing and opening
give the same answers and related states. A simulation of the model scheme gives the real view
of core `RecordView` (`recView_sim`).

## Main definitions

* `RecScheme`: the record layer of one direction.
* `RecScheme.view`: the view of a record schedule against a scheme.
* `recModel`: the model scheme at an AEAD scheme, a nonce function, a header and a bound.
* `RecScheme.Sim`: simulations of record schemes along an encoding of key material.
* `schemeStep`, `schemeInit`, `schemeView`: the view of a schedule over the connections of a
  record scheme, each connection with its own key material.

## Main results

* `RecScheme.Sim.view_eq`: a simulation gives equal views.
* `schemeView_sim`: a simulation gives equal views over the connections, at encoded key
  material.
* `view_recModel`: the view of the model scheme is `recRealView`.
* `recView_sim`: a simulation of the model scheme gives the view `recRealView`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.TLS.Bertie

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.AKE.RecordView
open CatCrypt.Crypto.AKE.TLSSquare (TKey)

/-- **A record scheme**: the record layer of one direction, with key material `K`, writer and
reader states `St`, plaintexts `Pt` and ciphertexts `Ct`. -/
structure RecScheme (K St Pt Ct : Type) where
  /-- The state of a writer or a reader at the first record, from the key material. -/
  init : K → St
  /-- Protecting a plaintext: the ciphertext and the next state, or `none` for a refusal. -/
  sealRec : St → Pt → Option (Ct × St)
  /-- Opening a ciphertext: the plaintext and the next state, or `none` for a rejection. -/
  openRec : St → Ct → Option (Pt × St)

namespace RecScheme

variable {K St Pt Ct V : Type}

/-- One step of a direction at the writer and reader states `s`: a protection query is answered
by the writer, a delivery by the reader; a `none` answer leaves the states unchanged. -/
def step (R : RecScheme K St Pt Ct) (s : St × St) : Pt ⊕ Ct → RecA Pt Ct × (St × St)
  | .inl pt =>
    match R.sealRec s.1 pt with
    | some y => (.ct y.1, (y.2, s.2))
    | none => (.pt none, s)
  | .inr ct =>
    match R.openRec s.2 ct with
    | some y => (.pt (some y.1), (s.1, y.2))
    | none => (.pt none, s)

/-- The oracle of a direction of `R`. -/
noncomputable def dirOracle (R : RecScheme K St Pt Ct) (s : St × St) (b : Pt ⊕ Ct) :
    PMF (RecA Pt Ct × (St × St)) :=
  PMF.pure (R.step s b)

/-- The view of the schedule `Sch` against both directions of `R` at the key material `kk`. -/
noncomputable def viewAt (R : RecScheme K St Pt Ct)
    (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) (kk : K × K) : PMF V :=
  (OracleAdv.run (recOracle R.dirOracle R.dirOracle) Sch
    ((R.init kk.1, R.init kk.1), (R.init kk.2, R.init kk.2))).map Prod.fst

/-- **The view of a record scheme** at the session key `(cats, sats, ems, rms)`: the key material
`tk cats` of the client-to-server direction and `tk sats` of the server-to-client direction. -/
noncomputable def view {Sec : Type} (R : RecScheme K St Pt Ct) (tk : Sec → K)
    (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) (k : TKey Sec) : SPComp V :=
  liftPMF (R.viewAt Sch (tk k.1, tk k.2.1))

/-- **A simulation of record schemes.** The scheme `R'` simulates `R` along the relation `ρ` of
states, with key material encoded by `encK`: the states initialised from encoded key material
are related, and from related states sealing and opening give the same answers and related
next states. -/
structure Sim {K' St' : Type} (R' : RecScheme K' St' Pt Ct) (R : RecScheme K St Pt Ct)
    (ρ : St' → St → Prop) (encK : K → K') : Prop where
  /-- The initial states are related. -/
  init : ∀ k, ρ (R'.init (encK k)) (R.init k)
  /-- Sealing. -/
  sealRec : ∀ x' x pt, ρ x' x →
    Option.Rel (fun y' y => y'.1 = y.1 ∧ ρ y'.2 y.2) (R'.sealRec x' pt) (R.sealRec x pt)
  /-- Opening. -/
  openRec : ∀ x' x ct, ρ x' x →
    Option.Rel (fun y' y => y'.1 = y.1 ∧ ρ y'.2 y.2) (R'.openRec x' ct) (R.openRec x ct)

variable {K' St' : Type} {R' : RecScheme K' St' Pt Ct} {R : RecScheme K St Pt Ct}
  {ρ : St' → St → Prop} {encK : K → K'}

/-- A simulation gives the same answer and related states at each step of a direction. -/
theorem Sim.step (h : R'.Sim R ρ encK) (s' : St' × St') (s : St × St)
    (hs : ρ s'.1 s.1 ∧ ρ s'.2 s.2) (b : Pt ⊕ Ct) :
    (R'.step s' b).1 = (R.step s b).1 ∧
      ρ (R'.step s' b).2.1 (R.step s b).2.1 ∧ ρ (R'.step s' b).2.2 (R.step s b).2.2 := by
  cases b with
  | inl pt =>
    have hr := h.sealRec s'.1 s.1 pt hs.1
    simp only [RecScheme.step]
    revert hr
    cases R'.sealRec s'.1 pt <;> cases R.sealRec s.1 pt <;> intro hr <;> cases hr <;> simp_all
  | inr ct =>
    have hr := h.openRec s'.2 s.2 ct hs.2
    simp only [RecScheme.step]
    revert hr
    cases R'.openRec s'.2 ct <;> cases R.openRec s.2 ct <;> intro hr <;> cases hr <;> simp_all

/-- The relation of the states of both directions. -/
def BothRel (ρ : St' → St → Prop) (s' : (St' × St') × (St' × St'))
    (s : (St × St) × (St × St)) : Prop :=
  (ρ s'.1.1 s.1.1 ∧ ρ s'.1.2 s.1.2) ∧ (ρ s'.2.1 s.2.1 ∧ ρ s'.2.2 s.2.2)

/-- Runs of a schedule from related states have equal outputs. -/
theorem Sim.run_fst (h : R'.Sim R ρ encK) {α : Type} (A : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) α)
    (s' : (St' × St') × (St' × St')) (s : (St × St) × (St × St)) (hs : BothRel ρ s' s) :
    (OracleAdv.run (recOracle R'.dirOracle R'.dirOracle) A s').map Prod.fst =
      (OracleAdv.run (recOracle R.dirOracle R.dirOracle) A s).map Prod.fst := by
  induction A generalizing s' s with
  | ret a => simp only [OracleAdv.run_ret, PMF.pure_map]
  | rand p k ih => simp only [OracleAdv.run_rand, PMF.map_bind, ih _ s' s hs]
  | query d k ih =>
    simp only [OracleAdv.run_query]
    cases hd : d.dir with
    | c2s =>
      obtain ⟨h1, h2, h3⟩ := h.step s'.1 s.1 hs.1 d.body
      simp only [recOracle, hd, dirOracle, PMF.pure_map, PMF.pure_bind, h1]
      exact ih _ _ _ ⟨⟨h2, h3⟩, hs.2⟩
    | s2c =>
      obtain ⟨h1, h2, h3⟩ := h.step s'.2 s.2 hs.2 d.body
      simp only [recOracle, hd, dirOracle, PMF.pure_map, PMF.pure_bind, h1]
      exact ih _ _ _ ⟨hs.1, ⟨h2, h3⟩⟩

/-- **A simulation gives equal views**, at key material that `tk'` derives as the encoding of
what `tk` derives. -/
theorem Sim.view_eq {Sec : Type} (h : R'.Sim R ρ encK) {tk' : Sec → K'} {tk : Sec → K}
    (htk : ∀ s, tk' s = encK (tk s)) (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V)
    (k : TKey Sec) : R'.view tk' Sch k = R.view tk Sch k := by
  simp only [view, viewAt, htk]
  exact congrArg liftPMF (h.run_fst Sch _ _
    ⟨⟨h.init _, h.init _⟩, ⟨h.init _, h.init _⟩⟩)

end RecScheme

section Connections

variable {K K' St St' Pt Ct V : Type}

/-- The record oracle of the connections of a record scheme: the query `(j, q)` is the query `q`
of the connection `j`; a connection without state refuses. -/
noncomputable def schemeStep (R : RecScheme K St Pt Ct)
    (s : ℕ → Option ((St × St) × (St × St))) (q : ℕ × RecQ Pt Ct) :
    PMF (RecA Pt Ct × (ℕ → Option ((St × St) × (St × St)))) :=
  match s q.1 with
  | some x => (recOracle R.dirOracle R.dirOracle x q.2).map fun y =>
      (y.1, Function.update s q.1 (some y.2))
  | Option.none => PMF.pure (.pt Option.none, s)

/-- The initial states of the connections with the key material `keys`. -/
def schemeInit (R : RecScheme K St Pt Ct) (keys : List (K × K)) :
    ℕ → Option ((St × St) × (St × St)) :=
  fun j => keys[j]?.map fun kk => ((R.init kk.1, R.init kk.1), (R.init kk.2, R.init kk.2))

/-- The view of a schedule over the connections of the record scheme `R` with the key material
`keys`. -/
noncomputable def schemeView (R : RecScheme K St Pt Ct) (keys : List (K × K))
    (Sch : OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V) : PMF V :=
  (OracleAdv.run (schemeStep R) Sch (schemeInit R keys)).map Prod.fst

/-- **A simulation of record schemes gives equal views over the connections**, at encoded key
material. -/
theorem schemeView_sim {R' : RecScheme K' St' Pt Ct} {R : RecScheme K St Pt Ct}
    {ρ : St' → St → Prop} {encK : K → K'} (h : R'.Sim R ρ encK) (keys : List (K × K))
    (Sch : OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V) :
    schemeView R' (keys.map fun kk => (encK kk.1, encK kk.2)) Sch = schemeView R keys Sch := by
  suffices H : ∀ (A : OracleAdv (ℕ × RecQ Pt Ct) (RecA Pt Ct) V)
      (s' : ℕ → Option ((St' × St') × (St' × St'))) (s : ℕ → Option ((St × St) × (St × St))),
      (∀ j, Option.Rel (RecScheme.BothRel ρ) (s' j) (s j)) →
      (OracleAdv.run (schemeStep R') A s').map Prod.fst =
        (OracleAdv.run (schemeStep R) A s).map Prod.fst by
    refine H Sch _ _ fun j => ?_
    simp only [schemeInit, List.getElem?_map]
    cases keys[j]? with
    | none => exact Option.Rel.none
    | some kk => exact Option.Rel.some ⟨⟨h.init _, h.init _⟩, ⟨h.init _, h.init _⟩⟩
  intro A
  induction A with
  | ret a => intro s' s _; simp only [OracleAdv.run_ret, PMF.pure_map]
  | rand p k ih => intro s' s hs; simp only [OracleAdv.run_rand, PMF.map_bind, ih _ s' s hs]
  | query d k ih =>
    intro s' s hs
    simp only [OracleAdv.run_query]
    have hj := hs d.1
    rcases hx' : s' d.1 with _ | x' <;> rcases hx : s d.1 with _ | x <;>
      rw [hx', hx] at hj <;> cases hj
    · simp only [schemeStep, hx', hx, PMF.pure_bind]
      exact ih _ _ _ hs
    · rename_i hr
      have hupd : ∀ (y' : (St' × St') × (St' × St')) (y : (St × St) × (St × St)),
          RecScheme.BothRel ρ y' y → ∀ j, Option.Rel (RecScheme.BothRel ρ)
            (Function.update s' d.1 (some y') j) (Function.update s d.1 (some y) j) := by
        intro y' y hy j
        by_cases hjd : j = d.1
        · subst hjd
          simp only [Function.update_self]
          exact Option.Rel.some hy
        · simp only [Function.update_of_ne hjd]
          exact hs j
      cases hd : d.2.dir with
      | c2s =>
        obtain ⟨h1, h2, h3⟩ := h.step x'.1 x.1 hr.1 d.2.body
        simp only [schemeStep, hx', hx, recOracle, hd, RecScheme.dirOracle, PMF.pure_map,
          PMF.pure_bind, h1]
        exact ih _ _ _ (hupd _ _ ⟨⟨h2, h3⟩, hr.2⟩)
      | s2c =>
        obtain ⟨h1, h2, h3⟩ := h.step x'.2 x.2 hr.2 d.2.body
        simp only [schemeStep, hx', hx, recOracle, hd, RecScheme.dirOracle, PMF.pure_map,
          PMF.pure_bind, h1]
        exact ih _ _ _ (hupd _ _ ⟨hr.1, ⟨h2, h3⟩⟩)

end Connections

section Model

variable {Pt Ct N Hd Kt Sec V : Type} [SampleableType Pt]

/-- **The model scheme** at the AEAD scheme `D`, the nonce function `nce`, the header `hd` and
the bound `L`: the state is the write key and IV and the sequence number; the record of
sequence number `i < L` is sealed and opened at the associated data `(nce iv i, hd)`; sequence
numbers from `L` on are refused. -/
def recModel (D : AEADDef Pt Ct (N × Hd) Kt) (nce : N → ℕ → N) (hd : Hd) (L : ℕ) :
    RecScheme (Kt × N) ((Kt × N) × ℕ) Pt Ct where
  init kiv := (kiv, 0)
  sealRec s pt :=
    if s.2 < L then some (D.encrypt s.1.1 pt (nce s.1.2 s.2, hd), (s.1, s.2 + 1)) else none
  openRec s ct :=
    if s.2 < L then (D.decrypt s.1.1 ct (nce s.1.2 s.2, hd)).map fun p => (p, (s.1, s.2 + 1))
    else none

/-- The states of the model scheme at the write keys and IVs `kk` from the sequence numbers of
the real view. -/
def modelSt (kk : (Kt × N) × (Kt × N)) (s : ((ℕ × ℕ) × Unit) × ((ℕ × ℕ) × Unit)) :
    (((Kt × N) × ℕ) × ((Kt × N) × ℕ)) × (((Kt × N) × ℕ) × ((Kt × N) × ℕ)) :=
  (((kk.1, s.1.1.1), (kk.1, s.1.1.2)), ((kk.2, s.2.1.1), (kk.2, s.2.1.2)))

/-- A direction of the real view is the direction of the model scheme along `modelSt`. -/
theorem dirReal_map (D : AEADDef Pt Ct (N × Hd) Kt) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (kiv : Kt × N) (s : (ℕ × ℕ) × Unit) (b : Pt ⊕ Ct) :
    (dirReal D nce hd L kiv s b).map
        (Prod.map id fun s => ((kiv, s.1.1), (kiv, s.1.2))) =
      (recModel D nce hd L).dirOracle ((kiv, s.1.1), (kiv, s.1.2)) b := by
  cases b with
  | inl pt =>
    simp only [dirReal, OracleAdv.simOracle, dirProg, sealAns, recModel,
      RecScheme.dirOracle, RecScheme.step]
    split_ifs <;> simp [aeadRealOracle, PMF.pure_map]
  | inr ct =>
    simp only [dirReal, OracleAdv.simOracle, dirProg, openAns, recModel,
      RecScheme.dirOracle, RecScheme.step]
    split_ifs
    · cases hdec : D.decrypt kiv.1 ct (nce kiv.2 s.1.2, hd) <;>
        simp [aeadRealOracle, PMF.pure_map, hdec]
    · simp [PMF.pure_map]

/-- **The view of the model scheme** is the real view of core `RecordView`. -/
theorem view_recModel (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N) (nce : N → ℕ → N)
    (hd : Hd) (L : ℕ) (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) (k : TKey Sec) :
    (recModel D nce hd L).view tk Sch k = recRealView D tk nce hd L Sch k := by
  set kk := (tkPRG tk).stretch (k.1, k.2.1)
  have hO : ∀ s q,
      (recOracle (dirReal D nce hd L kk.1) (dirReal D nce hd L kk.2) s q).map
          (Prod.map id (modelSt kk)) =
        recOracle (recModel D nce hd L).dirOracle (recModel D nce hd L).dirOracle
          (modelSt kk s) q := by
    intro s q
    cases hq : q.dir with
    | c2s =>
      simp only [recOracle, hq, PMF.map_comp]
      rw [show (modelSt kk s).1 = ((kk.1, s.1.1.1), (kk.1, s.1.1.2)) from rfl, ← dirReal_map,
        PMF.map_comp]
      rfl
    | s2c =>
      simp only [recOracle, hq, PMF.map_comp]
      rw [show (modelSt kk s).2 = ((kk.2, s.2.1.1), (kk.2, s.2.1.2)) from rfl, ← dirReal_map,
        PMF.map_comp]
      rfl
  have hrun := OracleAdv.run_map_state _ _ (modelSt kk) hO Sch (((0, 0), ()), ((0, 0), ()))
  simp only [RecScheme.view, RecScheme.viewAt, recRealView, recViewAt]
  congr 1
  rw [show (((recModel D nce hd L).init (tk k.1), (recModel D nce hd L).init (tk k.1)),
      ((recModel D nce hd L).init (tk k.2.1), (recModel D nce hd L).init (tk k.2.1))) =
      modelSt kk (((0, 0), ()), ((0, 0), ())) from rfl, ← hrun, PMF.map_comp]
  rfl

/-- **A simulation of the model scheme gives the real view** of core `RecordView`: a scheme `R`
that simulates `recModel D nce hd L` along an encoding `encK` of write keys and IVs, at key
material `tk'` that derives the encoded write keys and IVs `tk`, has the view
`recRealView D tk nce hd L`. -/
theorem recView_sim {K St : Type} {R : RecScheme K St Pt Ct}
    {ρ : St → (Kt × N) × ℕ → Prop} {encK : Kt × N → K}
    (D : AEADDef Pt Ct (N × Hd) Kt) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (h : R.Sim (recModel D nce hd L) ρ encK) {tk' : Sec → K} {tk : Sec → Kt × N}
    (htk : ∀ s, tk' s = encK (tk s)) (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V)
    (k : TKey Sec) : R.view tk' Sch k = recRealView D tk nce hd L Sch k := by
  rw [h.view_eq htk, view_recModel]

end Model

end CatCrypt.Crypto.TLS.Bertie
