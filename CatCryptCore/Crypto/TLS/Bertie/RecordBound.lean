/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.TLS.Bertie.HandleBytes
public import CatCryptCore.Crypto.TLS.Bertie.RecordCorrespondence

/-!
# The record-layer bound above the key schedule at the extracted Bertie code

The record view of a schedule against Bertie's record layer `bertieRec`, at the application
traffic secrets read from the key-schedule game at the names `CAT` and `SAT`, is within the
record bound `recBound` of core `RecordView` of the ideal record view.

The key interface with the read query `GET` (BDEFKK, ePrint 2021/467, Fig. 11) is the name
layer `nameLG` of `HandleHub`, where `hubG_t45` states the bound of Theorem 4.5 at it.
`bertie_record_uniform` is the record bound at a uniform session key. The reductions `recRed`, `recSch` and `recDist` to the
key-schedule game with the read query and to the record game of core carry the record hop
`rec_hop`: with fresh uniform secrets at two honest keys, the real and the ideal record view
differ by `recBound` at `recSch` and `recDist`.

## Main definitions

* `recRed` — the reduction to the key-schedule game with the read query
* `recSch`, `recDist` — the record schedule and the distinguisher of the record hop
* `recRealBytes` — the game at the extracted code followed by the record view

## Main results

* `bertie_record_uniform` — the record bound at a uniform session key
* `rec_hop` — the record hop at fresh uniform secrets
-/

@[expose] public section

set_option autoImplicit false
set_option linter.concreteInstances false

open Bertie

namespace CatCrypt.Crypto.TLS.Bertie.RecordBound

open CatCrypt.Crypto.OracleAdv (AllQ)

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.Assumptions
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.HandleContract
open CatCrypt.Crypto.AKE.RecordView
open CatCrypt.Crypto.AKE.TLSSquare (TKey)
open CatCrypt.Crypto.TLS.Bertie
open CatCrypt.Crypto.TLS.Bertie.HandleProbe CatCrypt.Crypto.TLS.Bertie.HandleStep
open CatCrypt.Crypto.TLS.Bertie.HandleKem CatCrypt.Crypto.TLS.Bertie.HandleLink
open CatCrypt.Crypto.TLS.Bertie.HandleHub CatCrypt.Crypto.TLS.Bertie.HandleBytes
open CatCrypt.Crypto.PAKE.DHExtract (DHGroup)
open CatCrypt.Crypto.Signatures (PSigScheme)
open CatCrypt.Crypto.TLS.KeySchedule (KSName KSF Par bertieLab sodhSource sodhReps xpdPrnt)
open CatCrypt.Crypto.KeySchedule
open Spec
open scoped ENNReal

variable {S Sc W Tr Hs VK SK Sig Sec Rng C : Type}

variable [Field Sc] [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs]
  [DecidableEq Sec] [BertieDeps]

/-! ## The record bound at a uniform session key -/

section Uniform

variable {Pt Ct N Hd Kt V : Type} [SampleableType Pt] [SampleableType Ct] [SampleableType N]
  [SampleableType Kt] [Fintype Sec] [Nonempty Sec] [DecidableEq Hd]

omit [Fintype Sc] [Nonempty Sc] [DecidableEq W] [DecidableEq Hs] [DecidableEq Sec] in
/-- **The record bound at Bertie's record layer under a uniform session key.** The view of a
record schedule against Bertie's record layer, at the write keys and IVs that Bertie derives
from uniform traffic secrets, is within `recBound` of the ideal view. -/
theorem bertie_record_uniform [Inhabited Rng] [Fintype C] [Nonempty C]
    {G : DHGroup Sc W} {f : S → Sc} {Sg : PSigScheme Tr VK SK Sig}
    {ks : TlsKS W Tr Hs Sec} {e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C}
    {D : AEADDef Pt Ct (N × Hd) Kt} {hd : Hd}
    {tk : Sec → Kt × N} {er : BertieRecEnc Pt Ct N Hd Kt}
    (hT : BertieHom G f Sg ks e) (hR : BertieRecordHom D hd tk e er) (nce : N → ℕ → N) (L : ℕ)
    (hhd : er.hd hd = recHdr (er.plen + 17)) (hnE : NonceEnc er nce L)
    (hL : L < 2 ^ 64) (hn : ∀ iv, Set.InjOn (nce iv) (Set.Iio L))
    (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) (Adist : V → SPComp Bool) :
    AdvantageA (SPComp.bind (SPComp.sample (TKey Sec)) (bertieRecordView e er hd L Sch))
        (recIdealView L Sch) Adist ≤ recBound D tk nce hd L Sch Adist := by
  have h : bertieRecordView e er hd L Sch = recRealView D tk nce hd L Sch :=
    funext fun k => bertie_record_view hT hR nce L hhd hnE hL Sch k
  rw [h]
  exact advantageA_rec_le D tk nce hd L Sch hn Adist

end Uniform

/-! ## The games and the reductions -/

section Games

variable {Pt Ct N Hd Kt V : Type} [SampleableType Pt] [SampleableType Ct] [SampleableType N]
  [SampleableType Kt] [Fintype Sec] [Nonempty Sec] [DecidableEq Hd]

/-- The three forms of the record view after the read of the traffic secrets. -/
inductive Mode where
  /-- The real view at the keys read. -/
  | real
  /-- The real view at fresh uniform secrets when both keys read are honest. -/
  | fresh
  /-- The ideal view when both keys read are honest. -/
  | ideal
  deriving DecidableEq

/-- The ideal view of core `RecordView` as a distribution. -/
noncomputable def idealPMF (L : ℕ) (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) : PMF V :=
  (OracleAdv.run (recOracle (dirIdeal L) (dirIdeal L)) Sch
    (((0, 0), []), ((0, 0), []))).map Prod.fst

/-- **The record view after the read** of the client and the server application traffic
secrets `c` and `s` with their honesty: in every mode the real view at the keys read when a key
is dishonest; when both are honest the real view at the keys read, the real view at fresh
uniform secrets, or the ideal view. -/
noncomputable def tailView (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N)
    (nce : N → ℕ → N) (hd : Hd) (L : ℕ) (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V)
    (mode : Mode) (c s : Sec × Bool) : PMF V :=
  if c.2 && s.2 then
    match mode with
    | .real => recViewAt D nce hd L Sch (tk c.1, tk s.1)
    | .fresh => (PMF.uniformFintype (Sec × Sec)).bind fun kk =>
        recViewAt D nce hd L Sch (tk kk.1, tk kk.2)
    | .ideal => idealPMF L Sch
  else recViewAt D nce hd L Sch (tk c.1, tk s.1)

omit [Fintype Sec] [Nonempty Sec] in
/-- The adversary `X` of the key interface as an adversary of the key interface with the read
query; it asks no read. -/
def liftG {β : Type} (X : OracleAdv PQ PA β) : OracleAdv PQG (PAG Sec) β :=
  (X.simulate (fun (_ : Unit) q => .query (.inl q) fun a =>
    .ret (match a with
      | .inl a => a
      | .inr _ => .inl (.error INCORRECT_STATE), ())) ()).bind fun x => .ret x.1

omit [Fintype Sec] [Nonempty Sec] in
/-- The adversary `X` followed by the read of the names `CAT` and `SAT`. -/
def readRed (X : OracleAdv PQ PA Bool) : OracleAdv PQG (PAG Sec) (Bool × GA Sec × GA Sec) :=
  (liftG X).bind fun b => .query (.inr .CAT) fun ac => .query (.inr .SAT) fun as =>
    .ret (b, (match ac with | .inr g => g | .inl _ => Option.none),
      (match as with | .inr g => g | .inl _ => Option.none))

/-- The output bit after the read: the distinguisher `dist` on the record view when both names
hold a key, `dist₀` otherwise. -/
noncomputable def tailBit (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N)
    (nce : N → ℕ → N) (hd : Hd) (L : ℕ) (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V)
    (dist : Bool → V → Bool) (dist₀ : Bool → Bool) (mode : Mode)
    (y : Bool × GA Sec × GA Sec) : PMF Bool :=
  match y.2.1, y.2.2 with
  | some c, some s => (tailView D tk nce hd L Sch mode c s).map (dist y.1)
  | _, _ => PMF.pure (dist₀ y.1)

/-- **The reduction to the key-schedule game with the read query**: the adversary `X`, the read
of `CAT` and `SAT`, the record view in the given mode, and the output bit. -/
noncomputable def recRed (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N)
    (nce : N → ℕ → N) (hd : Hd) (L : ℕ) (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V)
    (dist : Bool → V → Bool) (dist₀ : Bool → Bool) (mode : Mode) (X : OracleAdv PQ PA Bool) :
    OracleAdv PQG (PAG Sec) Bool :=
  (readRed X).bind fun y => .rand (tailBit D tk nce hd L Sch dist dist₀ mode y) .ret

/-- The output distribution of an adversary in a keyed game. -/
noncomputable def outDist {Q A β : Type} (K : KeyedGame Q A) (Y : OracleAdv Q A β) : PMF β :=
  K.keyDist.bind fun k => (OracleAdv.run (K.oracle k) Y K.init).map Prod.fst

omit [Fintype Sec] [Nonempty Sec] in
/-- Both names hold an honest key. -/
def bothHon (y : Bool × GA Sec × GA Sec) : Bool :=
  match y.2.1, y.2.2 with
  | some c, some s => c.2 && s.2
  | _, _ => false

/-- **The record schedule of the reduction**: the result `y` of the first phase is drawn from
`p`; at two honest keys the schedule `Sch` runs, otherwise no record query is asked. -/
def recSch {β : Type} (p : PMF β) (hon : β → Bool)
    (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) :
    OracleAdv (RecQ Pt Ct) (RecA Pt Ct) (β × Option V) :=
  .rand p fun y => if hon y then Sch.bind fun v => .ret (y, some v) else .ret (y, Option.none)

/-- **The distinguisher of the reduction**: the output bit on the view at two honest keys, and
the output bit of the first phase at keys the adversary knows otherwise. -/
noncomputable def recDist (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N)
    (nce : N → ℕ → N) (hd : Hd) (L : ℕ) (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V)
    (dist : Bool → V → Bool) (dist₀ : Bool → Bool)
    (z : (Bool × GA Sec × GA Sec) × Option V) : SPComp Bool :=
  match z.2 with
  | some v => liftPMF (PMF.pure (dist z.1.1 v))
  | Option.none => liftPMF (tailBit D tk nce hd L Sch dist dist₀ .real z.1)

/-- **The freshness term**: the distance between the keys read at `CAT` and `SAT` and fresh
uniform keys, after `q` queries of the key interface. The output key packages refuse a key
that collides with a logged key (pattern `F`), so the keys read are uniform among the values
without a collision. -/
noncomputable def freshBound (Sec : Type) [Fintype Sec] (q : ℕ) : ℝ≥0∞ :=
  4 * (q + 1) / Fintype.card Sec

variable {In Out L₁ L₂ : Type}

/-- **The game at the extracted code**: the adversary of operations at the extracted code, then
`derive_app_keys` at the handles of `CAT` and `SAT` on the final store, then the view of the
record schedule against Bertie's record layer at the derived write keys and IVs. -/
noncomputable def recRealBytes (er : BertieRecEnc Pt Ct N Hd Kt) (hd : Hd) (L : ℕ)
    (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) (dist : Bool → V → Bool)
    (dist₀ : Bool → Bool) (rd : BSt → L₂ → L₁)
    (op : In → L₁ → BSt → PMF ((Out × L₁) × BSt)) (Adv : OracleAdv In Out Bool) (l : L₂)
    (m₀ : TLSkeyscheduler_T) : PMF Bool :=
  (OracleAdv.run (fun (t : L₁ × BSt) i => (op i t.1 t.2).map fun x => (x.1.1, (x.1.2, x.2)))
      Adv (rd (m₀, []) l, (m₀, []))).bind fun x =>
    match derive_app_keys .SHA256 .Aes128Gcm (hdl .CAT) (hdl .SAT) x.2.2.1 with
    | .ok kk => ((bertieRec er hd L).viewAt Sch kk).map (dist x.1)
    | .error _ => PMF.pure (dist₀ x.1)

end Games

/-! ## The record hop -/

section Hop

variable {Pt Ct N Hd Kt V : Type} [SampleableType Pt] [SampleableType Ct] [SampleableType N]
  [SampleableType Kt] [Fintype Sec] [Nonempty Sec] [DecidableEq Hd]
  {Rng C : Type} {S : Type}

omit [BertieDeps] in
/-- A run of an adversary followed by a coin of its output, as a distribution of the output. -/
theorem run_bind_rand_fst {Q A α β S : Type} (O : S → Q → PMF (A × S)) (Y : OracleAdv Q A α)
    (p : α → PMF β) (s : S) :
    (OracleAdv.run O (Y.bind fun y => .rand (p y) .ret) s).map Prod.fst =
      ((OracleAdv.run O Y s).map Prod.fst).bind p := by
  rw [OracleAdv.run_bind]
  simp [OracleAdv.run_rand, OracleAdv.run_ret, PMF.map_bind, PMF.bind_map, PMF.pure_map,
    Function.comp_def]

omit [DecidableEq Sec] [SampleableType N] [SampleableType Kt] [DecidableEq Hd] [BertieDeps] in
/-- The acceptance of `recRed` in a keyed game is the output distribution of the first phase
followed by the coin `tailBit`. -/
theorem accept_recRed (K : KeyedGame PQG (PAG Sec)) (D : AEADDef Pt Ct (N × Hd) Kt)
    (tk : Sec → Kt × N) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) (dist : Bool → V → Bool)
    (dist₀ : Bool → Bool) (mode : Mode) (X : OracleAdv PQ PA Bool) :
    K.accept (recRed D tk nce hd L Sch dist dist₀ mode X) =
      ((outDist K (readRed X)).bind (tailBit D tk nce hd L Sch dist dist₀ mode)) true := by
  unfold KeyedGame.accept recRed outDist
  simp only [run_bind_rand_fst]
  rw [PMF.bind_bind]

omit [BertieDeps] [SampleableType Pt] [SampleableType Ct] in
/-- The run of `recSch` is the draw of the first phase followed by the run of the schedule at
two honest keys. -/
theorem run_recSch_fst {β : Type} {Ss : Type} (O : Ss → RecQ Pt Ct → PMF (RecA Pt Ct × Ss))
    (s : Ss) (p : PMF β) (hon : β → Bool) (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) :
    (OracleAdv.run O (recSch p hon Sch) s).map Prod.fst =
      p.bind fun y => if hon y = true then ((OracleAdv.run O Sch s).map Prod.fst).map
        (fun v => (y, some v)) else PMF.pure (y, Option.none) := by
  unfold recSch
  rw [OracleAdv.run_rand, PMF.map_bind]
  refine congrArg _ (funext fun y => ?_)
  split_ifs
  · simp only [OracleAdv.run_bind, OracleAdv.run_ret, PMF.map_bind, PMF.pure_map, PMF.map_comp,
      Function.comp_def]
    exact PMF.bind_pure_comp (fun x : V × Ss => (y, some x.1)) _
  · simp [OracleAdv.run_ret, PMF.pure_map]

omit [BertieDeps] in
/-- The coin of a lifted distribution. -/
theorem outBool_lift {α : Type} (r : α → PMF Bool) : outBool (fun a => liftPMF (r a)) = r := by
  funext a
  simp only [outBool, liftPMF, PMF.map_comp, Function.comp_def]
  exact PMF.map_id _

omit [DecidableEq Sec] [BertieDeps] [SampleableType N] [SampleableType Kt] [DecidableEq Hd] in
/-- At keys that are not both honest every mode is the real view. -/
theorem tailBit_nonhon (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N)
    (nce : N → ℕ → N) (hd : Hd) (L : ℕ) (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V)
    (dist : Bool → V → Bool) (dist₀ : Bool → Bool) (mode : Mode) (y : Bool × GA Sec × GA Sec)
    (h : bothHon y = false) :
    tailBit D tk nce hd L Sch dist dist₀ mode y = tailBit D tk nce hd L Sch dist dist₀ .real y := by
  obtain ⟨b, a1, a2⟩ := y
  cases a1 with
  | none => simp [tailBit]
  | some c =>
    cases a2 with
    | none => simp [tailBit]
    | some s =>
      have hcs : (c.2 && s.2) = false := by simpa [bothHon] using h
      simp only [tailBit, tailView, hcs, Bool.false_eq_true, ↓reduceIte]

omit [DecidableEq Sec] [BertieDeps] [SampleableType N] [SampleableType Kt] [DecidableEq Hd] in
/-- At two honest keys the fresh mode samples the secrets. -/
theorem tailBit_fresh (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N)
    (nce : N → ℕ → N) (hd : Hd) (L : ℕ) (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V)
    (dist : Bool → V → Bool) (dist₀ : Bool → Bool) (y : Bool × GA Sec × GA Sec)
    (h : bothHon y = true) :
    tailBit D tk nce hd L Sch dist dist₀ .fresh y =
      (PMF.uniformFintype (Sec × Sec)).bind fun kk =>
        (recViewAt D nce hd L Sch (tk kk.1, tk kk.2)).map (dist y.1) := by
  obtain ⟨b, a1, a2⟩ := y
  cases a1 <;> cases a2 <;> simp_all [tailBit, bothHon, tailView, PMF.map_bind]

omit [DecidableEq Sec] [BertieDeps] [SampleableType N] [SampleableType Kt] [DecidableEq Hd] in
/-- At two honest keys the ideal mode is the ideal view. -/
theorem tailBit_ideal (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N)
    (nce : N → ℕ → N) (hd : Hd) (L : ℕ) (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V)
    (dist : Bool → V → Bool) (dist₀ : Bool → Bool) (y : Bool × GA Sec × GA Sec)
    (h : bothHon y = true) :
    tailBit D tk nce hd L Sch dist dist₀ .ideal y = (idealPMF L Sch).map (dist y.1) := by
  obtain ⟨b, a1, a2⟩ := y
  cases a1 <;> cases a2 <;> simp_all [tailBit, bothHon, tailView]

omit [DecidableEq Sec] [SampleableType N] [SampleableType Kt] [DecidableEq Hd] [BertieDeps] in
/-- The distinguisher `recDist` on the result of `recSch` at one first-phase result. -/
theorem recDist_bind (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N)
    (nce : N → ℕ → N) (hd : Hd) (L : ℕ) (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V)
    (dist : Bool → V → Bool) (dist₀ : Bool → Bool) (R : PMF V) (y : Bool × GA Sec × GA Sec) :
    (if bothHon y = true then R.map (fun v => (y, some v)) else PMF.pure (y, Option.none)).bind
        (outBool (recDist D tk nce hd L Sch dist dist₀)) =
      if bothHon y = true then R.map (dist y.1)
      else tailBit D tk nce hd L Sch dist dist₀ .real y := by
  have e : outBool (recDist D tk nce hd L Sch dist dist₀) =
      fun z => match z.2 with
        | some v => PMF.pure (dist z.1.1 v)
        | Option.none => tailBit D tk nce hd L Sch dist dist₀ .real z.1 := by
    funext z
    rcases z with ⟨y', _ | v⟩ <;> simp only <;> exact congrFun (outBool_lift _) _
  split_ifs
  · rw [PMF.bind_map, e]
    simp only [Function.comp_def]
    exact PMF.bind_pure_comp (dist y.1) R
  · rw [PMF.pure_bind, e]

omit [BertieDeps] in
/-- **The record hop.** With fresh uniform secrets at two honest keys, the real and the
ideal record view differ by the record bound of core `RecordView` at the schedule `recSch` and
the distinguisher `recDist`, which run the first phase in the ideal key-schedule game
(`advantageA_rec_le`). -/
theorem rec_hop (G : DHGroup Sc W) (ks : TlsKS W Tr Hs Sec)
    (e : BertieEnc S W Tr Hs VK SK Sig Sec Rng C) (zero : Sec) (a0 : Hs) (u : PMF Sec)
    (O : KSName → Bool)
    (D : AEADDef Pt Ct (N × Hd) Kt) (tk : Sec → Kt × N) (nce : N → ℕ → N) (hd : Hd) (L : ℕ)
    (hn : ∀ iv, Set.InjOn (nce iv) (Set.Iio L))
    (Sch : OracleAdv (RecQ Pt Ct) (RecA Pt Ct) V) (dist : Bool → V → Bool)
    (dist₀ : Bool → Bool) (X : OracleAdv PQ PA Bool) :
    absDiff
        ((hubIdealG G ks e zero a0 u O).accept (recRed D tk nce hd L Sch dist dist₀ .fresh X))
        ((hubIdealG G ks e zero a0 u O).accept (recRed D tk nce hd L Sch dist dist₀ .ideal X)) ≤
      recBound D tk nce hd L
        (recSch (outDist (hubIdealG G ks e zero a0 u O) (readRed X)) bothHon Sch)
        (recDist D tk nce hd L Sch dist dist₀) := by
  rw [accept_recRed, accept_recRed]
  generalize outDist (hubIdealG G ks e zero a0 u O) (readRed X) = p
  have hv : ∀ kk, recViewAt D nce hd L (recSch p bothHon Sch) kk =
      p.bind fun y => if bothHon y = true then
        (recViewAt D nce hd L Sch kk).map (fun v => (y, some v)) else PMF.pure (y, Option.none) :=
    fun kk => run_recSch_fst _ _ _ _ _
  have hv2 : idealPMF L (recSch p bothHon Sch) =
      p.bind fun y => if bothHon y = true then
        (idealPMF L Sch).map (fun v => (y, some v)) else PMF.pure (y, Option.none) :=
    run_recSch_fst _ _ _ _ _
  have e1 : ((PMF.uniformFintype (Sec × Sec)).bind fun q =>
      (recViewAt D nce hd L (recSch p bothHon Sch) ((tkPRG tk).stretch q)).bind
        (outBool (recDist D tk nce hd L Sch dist dist₀))) =
      p.bind (tailBit D tk nce hd L Sch dist dist₀ .fresh) := by
    simp only [hv, PMF.bind_bind, recDist_bind]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun y => ?_)
    by_cases hy : bothHon y = true
    · rw [tailBit_fresh _ _ _ _ _ _ _ _ _ hy]
      simp only [hy, ↓reduceIte]
      rfl
    · simp only [hy, Bool.false_eq_true, ↓reduceIte, PMF.bind_const]
      exact (tailBit_nonhon D tk nce hd L Sch dist dist₀ .fresh y (by simpa using hy)).symm
  have h0 : prTrue (SPComp.bind (SPComp.bind (SPComp.sample (TKey Sec))
      (recRealView D tk nce hd L (recSch p bothHon Sch)))
        (recDist D tk nce hd L Sch dist dist₀)) Heap.empty =
      (p.bind (tailBit D tk nce hd L Sch dist dist₀ .fresh)) true := by
    unfold recRealView
    rw [sample_eq_liftPMF, liftPMF_bind_liftPMF, prTrue_liftPMF_bind, PMF.bind_bind, ← e1]
    simp only [TKey, uniform_prod_bind, PMF.bind_const]
  have h1 : prTrue (SPComp.bind (recIdealView L (recSch p bothHon Sch))
        (recDist D tk nce hd L Sch dist dist₀)) Heap.empty =
      (p.bind (tailBit D tk nce hd L Sch dist dist₀ .ideal)) true := by
    unfold recIdealView
    rw [prTrue_liftPMF_bind]
    change ((idealPMF L (recSch p bothHon Sch)).bind _) true = _
    rw [hv2]
    simp only [PMF.bind_bind, recDist_bind]
    congr 1
    refine congrArg _ (funext fun y => ?_)
    by_cases hy : bothHon y = true
    · rw [tailBit_ideal _ _ _ _ _ _ _ _ _ hy]
      simp only [hy, ↓reduceIte]
    · simp only [hy]
      exact (tailBit_nonhon D tk nce hd L Sch dist dist₀ .ideal y (by simpa using hy)).symm
  have hA := advantageA_rec_le D tk nce hd L (recSch p bothHon Sch) hn
    (recDist D tk nce hd L Sch dist dist₀)
  refine le_of_eq_of_le ?_ hA
  simp only [AdvantageA, Advantage, absDiff, h0, h1]

end Hop

end CatCrypt.Crypto.TLS.Bertie.RecordBound
