/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.EUF
public import CatCryptCore.Squirrel.State.CryptoS

/-!
# The `euf` rule for protocols with cells

The rule `euf` of `CatCrypt.Crypto.SquirrelLogic.EUF` for the protocols with mutable cells of
`CatCrypt.Crypto.SquirrelLogic.State.Semantics`. The key `k` occurs in conditions, outputs and
update terms only as the key of the hash `h₀` (`SqProtoS.KeyPos`) and does not occur in the
initial terms, so the simulation of a step reads every cell from its store. An executed instance
evaluates its condition, its output and its update terms in that order, against the keyed function
with checks. The formula `SqProtoS.eufFmlS` states that every successful check at an executed
instance is at a point revealed before it.

## Main results

* `SqProtoS.KeyPos`, `SqProtoS.updChk` — the side condition on the occurrences of the key and the
  number of check sites of the update terms of an action instance.
* `SqProtoS.stepCS`, `SqProtoS.eufAdvS` — a step against the hash with checks and the check
  adversary.
* `SqProtoS.run_stepCS_real` — a step against the keyed function with checks is the step at the
  valuation with the key set.
* `SqProtoS.prBad_eufFmlS_le` — the bad event of `eufFmlS` is bounded by the flag of `eufAdvS`
  over a uniform key.
* `euf_ruleS` — `eufFmlS` holds with error `t * c * EUF_CMA_Adv (hashMAC G) (eufRedS …)`.
* `euf_ruleS_prf` — `eufFmlS` holds with error
  `PRF_q_Advantage G (prfAdv enc (eufAdvS …)) + t * c / |R|`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.PRPPRF CatCrypt.NonUniform
open CatCrypt.Crypto.SecurityDefs EUFCheck
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig}

namespace SqProtoS

/-- The name symbol `k` does not occur in the initial terms of `P` and occurs in its conditions,
outputs and update terms only as the key of the hash `h₀`. -/
structure KeyPos [DecidableEq F.Hs] (P : SqProtoS N F A C) (k : N.Sym) (h₀ : F.Hs) : Prop where
  /-- The key does not occur in an initial term. -/
  init : ∀ r i, (P.init r).occurs k i = false
  /-- Key positions in a condition. -/
  cond : ∀ a i, (P.cond a i).KeyPos k h₀ = true
  /-- Key positions in an output. -/
  out : ∀ a i, (P.out a i).KeyPos k h₀ = true
  /-- Key positions in an update term. -/
  upd : ∀ a i r t, P.upd a i r = some t → t.KeyPos k h₀ = true

/-- The number of check sites of the update terms of the instance `(a, i)`. -/
def updChk (P : SqProtoS N F A C) (k : N.Sym) (a : A.Act) (i : A.Ix a) : ℕ :=
  ∑ r : CRef C, match P.upd a i r with
    | some t => t.chkCount k
    | none => 0

variable {R : Type} [Nonempty R]

open Classical in
/-- The events of the update terms of `(a, i)` for the cells of `L`, at the values `ρ` of the
cells. -/
noncomputable def updLog (P : SqProtoS N F A C) (k : N.Sym) (ν : NameVal N)
    (ρ : CRef C → SqMsg F) (a : A.Act) (i : A.Ix a) (inp : SqMsg F) (L : List (CRef C)) :
    List (CEv F k) :=
  L.flatMap fun r => match P.upd a i r with
    | some t => t.chkLog k ν inp ρ
    | none => []

open Classical in
/-- The evaluation over the hash with checks of the update terms of `(a, i)` for the cells of
`L`, at the values `ρ` of the cells, assigning the results in the store `w`. -/
noncomputable def updC (P : SqProtoS N F A C) (k : N.Sym) (enc : R → SqMsg F) (ν : NameVal N)
    (ρ : CRef C → SqMsg F) (a : A.Act) (i : A.Ix a) (inp : SqMsg F) :
    List (CRef C) → SqStore F C → OracleAdv (CQuery F k) (Option R) (SqStore F C)
  | [], w => .ret w
  | r :: L, w => match P.upd a i r with
    | none => updC P k enc ν ρ a i inp L w
    | some t => (t.evalC k enc ν inp ρ).bind fun m =>
        updC P k enc ν ρ a i inp L (Function.update w r (some m))

open Classical in
/-- One activation over the hash with checks: from a history and a store, the condition, and at
an executed instance the output and the update terms, each evaluated by `STm.evalC`. -/
noncomputable def stepCS (P : SqProtoS N F A C) (k : N.Sym) (enc : R → SqMsg F) (ν : NameVal N)
    (t : SqHist F A × SqStore F C) (e : SqEv F A) :
    OracleAdv (CQuery F k) (Option R) ((SqHist F A × SqStore F C) × SqOut F) :=
  if P.Enabled t.1 e.act e.ix then
    ((P.cond e.act e.ix).evalC k enc ν e.inp (P.cellVal ν t.2)).bind fun c =>
      if histExec t.1 && c.isTrue then
        ((P.out e.act e.ix).evalC k enc ν e.inp (P.cellVal ν t.2)).bind fun o =>
          (P.updC k enc ν (P.cellVal ν t.2) e.act e.ix e.inp C.refs t.2).bind fun w' =>
            .ret ((⟨e.act, e.ix, e.inp, true, o⟩ :: t.1, w'), (true, o))
      else .ret ((⟨e.act, e.ix, e.inp, false, .empty⟩ :: t.1, t.2), (false, .empty))
  else .ret (t, (false, .empty))

/-- The store in which no cell is assigned. -/
def emptyStore : SqStore F C := fun _ => none

/-- The protocol with cells over the hash with checks: its state is the valuation of the names,
the history and the store; each activation runs `stepCS`. -/
noncomputable def toOProtCS (P : SqProtoS N F A C) (k : N.Sym) (enc : R → SqMsg F) :
    OProt (NameVal N × (SqHist F A × SqStore F C)) (SqEv F A) (SqOut F) (CQuery F k)
      (Option R) where
  init := (Classical.arbitrary _, ([], emptyStore))
  step t e := (P.stepCS k enc t.1 t.2 e).bind fun p => .ret ((t.1, p.1), p.2)

/-- The protocol with cells over the hash with checks, started at the valuation `ν`. -/
noncomputable def toOProtAtS (P : SqProtoS N F A C) (k : N.Sym) (enc : R → SqMsg F)
    (ν : NameVal N) :
    OProt (NameVal N × (SqHist F A × SqStore F C)) (SqEv F A) (SqOut F) (CQuery F k)
      (Option R) :=
  { P.toOProtCS k enc with init := (ν, ([], emptyStore)) }

/-- The events of the executed instance `x` at the store `w`: those of its condition, then, when
`exec` holds, those of its output and of its update terms. -/
noncomputable def entLogS (P : SqProtoS N F A C) (k : N.Sym) (ν : NameVal N) (w : SqStore F C)
    (x : Entry A (SqMsg F)) : List (CEv F k) :=
  (P.cond x.act x.ix).chkLog k ν x.inp (P.cellVal ν w) ++
    if x.exec then
      (P.out x.act x.ix).chkLog k ν x.inp (P.cellVal ν w) ++
        P.updLog k ν (P.cellVal ν w) x.act x.ix x.inp C.refs
    else []

open Classical in
/-- The record after a history, the oldest entry first, each entry at the store of the history
before it. -/
noncomputable def histStS (P : SqProtoS N F A C) (k : N.Sym) (ν : NameVal N) :
    SqHist F A → Rec (HQuery F k)
  | [] => ([], false)
  | x :: h => Rec.foldLog (P.entLogS k ν (P.storeOf ν h) x) (P.histStS k ν h)

open Classical in
/-- **The local formula of `euf` for protocols with cells.** At the executed instance `x` with
the history `pre` before it, every check `g = h(m, k[i])` that succeeds at `x` is at a point
`(i, m)` revealed before it. -/
noncomputable def eufFmlS (P : SqProtoS N F A C) (k : N.Sym) (ν : NameVal N) (pre : SqHist F A)
    (x : Entry A (SqMsg F)) : Bool :=
  !(Rec.foldLog (P.entLogS k ν (P.storeOf ν pre) x) ((P.histStS k ν pre).1, false)).2

open Classical in
/-- A history falsifying the formula of `euf` at some entry has a set flag. -/
theorem histStS_of_locBadH (P : SqProtoS N F A C) (k : N.Sym) (ν : NameVal N) :
    ∀ h : SqHist F A, locBadH (P.eufFmlS k) (some ν, h) = true → (P.histStS k ν h).2 = true := by
  intro h
  induction h with
  | nil => simp [locBadH]
  | cons x h ih =>
    intro H
    have hsplit := Rec.foldLog_split (P.entLogS k ν (P.storeOf ν h) x) (P.histStS k ν h).1
      (P.histStS k ν h).2
    rw [Prod.mk.eta] at hsplit
    simp only [histStS, hsplit, Bool.or_eq_true]
    simp only [locBadH, List.any_cons, Bool.or_eq_true, List.any_eq_true] at H
    rcases H with H | ⟨y, hy, H⟩
    · rw [histBefore_cons_self] at H
      simp only [eufFmlS, Bool.not_eq_eq_eq_not, Bool.not_true] at H
      exact Or.inr (by simpa [eufFmlS] using H)
    · by_cases hyx : y = x
      · subst hyx
        rw [histBefore_cons_self] at H
        exact Or.inr (by simpa [eufFmlS] using H)
      · rw [histBefore_cons_of_ne h hyx] at H
        refine Or.inl (ih ?_)
        simp only [locBadH, List.any_eq_true]
        exact ⟨y, hy, H⟩

open Classical in
/-- **The update terms against the keyed function with checks.** At values `ρ` of the cells, the
run of `updC` for the cells `L` against `G κ` with checks assigns the value of each update term at
the valuation with the names of symbol `k` set to `κ`. -/
theorem run_updC_real [DecidableEq F.Hs] (P : SqProtoS N F A C) (k : N.Sym) (h₀ : F.Hs)
    (hP : P.KeyPos k h₀) (enc : R → SqMsg F) (G : (N.Idx k → N.Val k) → HQuery F k → R)
    (hG : ∀ κ i m, F.hash h₀ m (.name k (κ i)) = enc (G κ (i, m))) (κ : N.Idx k → N.Val k)
    (ν : NameVal N) (ρ : CRef C → SqMsg F) (a : A.Act) (i : A.Ix a) (inp : SqMsg F) :
    ∀ (L : List (CRef C)) (w : SqStore F C) (s : Rec (HQuery F k)),
      OracleAdv.run (realOracle (G κ) enc) (P.updC k enc ν ρ a i inp L w) s =
        PMF.pure (fun r => if r ∈ L then
            (match P.upd a i r with
              | some t => some (t.eval (Function.update ν k κ) inp ρ)
              | none => w r)
          else w r,
          Rec.foldLog (P.updLog k (Function.update ν k κ) ρ a i inp L) s) := by
  intro L
  induction L with
  | nil => intro w s; simp [updC, updLog, Rec.foldLog]
  | cons r₀ L ih =>
    intro w s
    rcases hr : P.upd a i r₀ with _ | t
    · have hl : P.updLog k (Function.update ν k κ) ρ a i inp (r₀ :: L) =
          P.updLog k (Function.update ν k κ) ρ a i inp L := by
        simp [updLog, hr]
      simp only [updC, hr, hl, ih]
      congr 2
      funext r
      by_cases hrr : r = r₀
      · subst hrr
        simp [hr]
      · simp [hrr]
    · have ht := (STm.run_evalC_real k h₀ enc G hG κ ν inp ρ t).1 (hP.upd a i r₀ t hr)
      have hl : P.updLog k (Function.update ν k κ) ρ a i inp (r₀ :: L) =
          t.chkLog k (Function.update ν k κ) inp ρ ++
            P.updLog k (Function.update ν k κ) ρ a i inp L := by
        simp [updLog, hr]
      simp only [updC, hr, hl, Rec.foldLog_append, OracleAdv.run_bind, ht, PMF.pure_bind, ih]
      congr 2
      funext r
      by_cases hrr : r = r₀
      · subst hrr
        simp [hr]
      · by_cases hm : r ∈ L <;> simp [hrr, hm]

open Classical in
/-- **A step against the keyed function with checks.** From a history with its store and the
record of the history, the run of `stepCS` against `G κ` with checks is the step at the valuation
with the names of symbol `k` set to `κ`, with the record of the new history. -/
theorem run_stepCS_real [DecidableEq F.Hs] (P : SqProtoS N F A C) (k : N.Sym) (h₀ : F.Hs)
    (hP : P.KeyPos k h₀) (enc : R → SqMsg F) (G : (N.Idx k → N.Val k) → HQuery F k → R)
    (hG : ∀ κ i m, F.hash h₀ m (.name k (κ i)) = enc (G κ (i, m))) (κ : N.Idx k → N.Val k)
    (ν : NameVal N) (h : SqHist F A) (e : SqEv F A) :
    OracleAdv.run (realOracle (G κ) enc)
        (P.stepCS k enc ν (h, P.storeOf (Function.update ν k κ) h) e)
        (P.histStS k (Function.update ν k κ) h) =
      PMF.pure (P.stepKS (Function.update ν k κ) (h, P.storeOf (Function.update ν k κ) h) e,
        P.histStS k (Function.update ν k κ)
          (P.stepKS (Function.update ν k κ) (h, P.storeOf (Function.update ν k κ) h) e).1.1) := by
  set ν' := Function.update ν k κ
  set w := P.storeOf ν' h
  have hcell : P.cellVal ν w = P.cellVal ν' w := by
    funext r
    unfold cellVal
    congr 1
    refine STm.eval_congr _ _ _ fun s y hy => ?_
    by_cases hs : s = k
    · subst hs
      simp [hP.init r y] at hy
    · simp [ν', Function.update_of_ne hs]
  have hc := (STm.run_evalC_real k h₀ enc G hG κ ν e.inp (P.cellVal ν' w) _).1 (hP.cond e.act e.ix)
  have ho := (STm.run_evalC_real k h₀ enc G hG κ ν e.inp (P.cellVal ν' w) _).1 (hP.out e.act e.ix)
  have hu : ∀ s, OracleAdv.run (realOracle (G κ) enc)
      (P.updC k enc ν (P.cellVal ν' w) e.act e.ix e.inp C.refs w) s =
        PMF.pure (P.updStore ν' w e.act e.ix e.inp,
          Rec.foldLog (P.updLog k ν' (P.cellVal ν' w) e.act e.ix e.inp C.refs) s) := by
    intro s
    rw [run_updC_real P k h₀ hP enc G hG κ ν]
    congr 2
    funext r
    simp only [updStore, CellSig.mem_refs, ite_true]
    rfl
  unfold stepCS stepKS
  simp only [hcell]
  by_cases he : P.Enabled h e.act e.ix
  · simp only [he, ite_true, OracleAdv.run_bind, hc, PMF.pure_bind]
    cases hx : histExec h <;>
      cases hcv : (STm.eval ν' e.inp (P.cellVal ν' w) (P.cond e.act e.ix)).isTrue <;>
      simp [hcv, condVal, outVal, histStS, entLogS, Rec.foldLog_append, OracleAdv.run_bind, ho,
        hu] <;> rfl
  · simp [he]

/-- The checks of `updC` are at most the check sites of the update terms of the cells of `L`. -/
theorem isQueryBoundBy_updC (P : SqProtoS N F A C) (k : N.Sym) (enc : R → SqMsg F)
    (ν : NameVal N) (ρ : CRef C → SqMsg F) (a : A.Act) (i : A.Ix a) (inp : SqMsg F) :
    ∀ (L : List (CRef C)) (w : SqStore F C),
      (P.updC k enc ν ρ a i inp L w).IsQueryBoundBy RFCheck.cost
        (L.map fun r => match P.upd a i r with
          | some t => t.chkCount k
          | none => 0).sum := by
  intro L
  induction L with
  | nil => intro w; trivial
  | cons r L ih =>
    intro w
    simp only [updC, List.map_cons, List.sum_cons]
    rcases hr : P.upd a i r with _ | t
    · simpa using ih w
    · simp only
      exact OracleAdv.isQueryBoundBy_bind (STm.isQueryBoundBy_evalC k enc ν inp ρ t).1
        fun _ => ih _

/-- An activation with checks asks at most the check sites of its condition, output and update
terms. -/
theorem isQueryBoundBy_stepCS (P : SqProtoS N F A C) (k : N.Sym) (enc : R → SqMsg F) (c : ℕ)
    (hc : ∀ a i, (P.cond a i).chkCount k + (P.out a i).chkCount k + P.updChk k a i ≤ c)
    (ν : NameVal N) (t : SqHist F A × SqStore F C) (e : SqEv F A) :
    (P.stepCS k enc ν t e).IsQueryBoundBy RFCheck.cost c := by
  have hu : (P.updC k enc ν (P.cellVal ν t.2) e.act e.ix e.inp C.refs t.2).IsQueryBoundBy
      RFCheck.cost (P.updChk k e.act e.ix) := by
    have := P.isQueryBoundBy_updC k enc ν (P.cellVal ν t.2) e.act e.ix e.inp C.refs t.2
    rwa [show (C.refs.map fun r => match P.upd e.act e.ix r with
      | some t => t.chkCount k
      | none => 0).sum = P.updChk k e.act e.ix from Finset.sum_map_toList _ _] at this
  unfold stepCS
  split_ifs
  · refine isQueryBoundBy_bind_le (STm.isQueryBoundBy_evalC k enc ν e.inp _ _).1
      (b := (P.out e.act e.ix).chkCount k + P.updChk k e.act e.ix) (fun x => ?_)
      (by have := hc e.act e.ix; omega)
    split_ifs
    · refine isQueryBoundBy_bind_le (STm.isQueryBoundBy_evalC k enc ν e.inp _ _).1
        (b := P.updChk k e.act e.ix) (fun _ => ?_) le_rfl
      exact isQueryBoundBy_bind_le hu (b := 0) (fun _ => trivial) le_rfl
    · trivial
  · trivial

/-- **The check adversary of `euf` for protocols with cells**: it draws the names, with a fixed
value for those of symbol `k`, and runs the environment `Z` against the protocol over the hash
with checks; its output is `true` unless `Z` fails. -/
noncomputable def eufAdvS (P : SqProtoS N F A C) (k : N.Sym) (enc : R → SqMsg F) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) : OracleAdv (CQuery F k) (Option R) Bool :=
  .rand (PMF.uniformFintype (NameVal N)) fun ν =>
    (P.toOProtCS k enc).reduce Z.input (fun _ => SPComp.pure true) Z.input.rounds Z.input.init
      (Function.update ν k (Classical.arbitrary _), ([], emptyStore)) Z.heap

/-- The checks of `eufAdvS` are at most the check sites of the activations of the environment. -/
theorem isQueryBoundBy_eufAdvS (P : SqProtoS N F A C) (k : N.Sym) (enc : R → SqMsg F) (c : ℕ)
    (hc : ∀ a i, (P.cond a i).chkCount k + (P.out a i).chkCount k + P.updChk k a i ≤ c) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    (P.eufAdvS k enc Z).IsQueryBoundBy RFCheck.cost (Z.input.rounds * c) := fun _ =>
  OProt.isQueryBoundBy_reduce _ _ _ _
    (fun t e => isQueryBoundBy_bind_le (P.isQueryBoundBy_stepCS k enc c hc t.1 t.2 e) (b := 0)
      (fun _ => show OracleAdv.IsQueryBoundBy _ (.ret _) 0 from trivial) le_rfl) _ _ _ _

/-- `reduce` reads the protocol only through its steps. -/
theorem reduce_toOProtAtS (P : SqProtoS N F A C) (k : N.Sym) (enc : R → SqMsg F) (ν : NameVal N)
    {ζ : Type} (Z : Strat ζ (SqEv F A) (SqOut F)) (dist : ζ → SPComp Bool) :
    ∀ n z t h, (P.toOProtAtS k enc ν).reduce Z dist n z t h =
      (P.toOProtCS k enc).reduce Z dist n z t h
  | 0, _, _, _ => rfl
  | n + 1, z, t, h => by
    simp only [OProt.reduce]
    congr 1
    funext o
    rcases o with _ | ⟨⟨z₁, e⟩, h₁⟩
    · rfl
    · simp only [toOProtAtS]
      congr 1
      funext p
      congr 1
      funext o'
      rcases o' with _ | ⟨z₂, h₂⟩
      · rfl
      · exact reduce_toOProtAtS P k enc ν Z dist n z₂ p.1 h₂

open Classical in
/-- At the valuation `ν`, the run of the steps `stepKS` of the protocol with the flag of its record
has the views of the protocol over the keyed function with checks at the key `ν k`, with the
record as the oracle state. -/
theorem prBad_withKeyS_eq [DecidableEq F.Hs] (P : SqProtoS N F A C) (k : N.Sym) (h₀ : F.Hs)
    (hP : P.KeyPos k h₀) (enc : R → SqMsg F) (G : (N.Idx k → N.Val k) → HQuery F k → R)
    (hG : ∀ κ i m, F.hash h₀ m (.name k (κ i)) = enc (G κ (i, m))) (ν : NameVal N)
    {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    prBad (P.stepSys ν) (fun t => (P.histStS k ν t.1).2) Z =
      prBad ((P.toOProtAtS k enc (Function.update ν k (Classical.arbitrary _))).plug
        (realOracle (G (ν k)) enc) ([], false)) (fun st => st.2.2) Z := by
  have hνν : Function.update (Function.update ν k (Classical.arbitrary _)) k (ν k) = ν := by
    simp
  rw [prBad_eq_flagEnv _ _ rfl, prBad_eq_flagEnv _ _ rfl]
  congr 2
  refine view_eq_of_stepMap_on _ _ (fun t => t.2 = P.storeOf ν t.1)
    (fun t => ((Function.update ν k (Classical.arbitrary _), t), P.histStS k ν t.1)) rfl rfl
    ?_ ?_ _
  · rintro ⟨h, w⟩ e hw
    dsimp only at hw
    subst hw
    refine ⟨Unit, SPComp.pure (), fun _ => ((P.stepKS ν (h, P.storeOf ν h) e).1,
      ((P.stepKS ν (h, P.storeOf ν h) e).2,
        (P.histStS k ν (P.stepKS ν (h, P.storeOf ν h) e).1.1).2)), ?_, fun _ => ?_⟩
    · simp [withBad, stepSys, SPComp.map, SPComp.pure_bind]
    · exact P.stepKS_storeOf ν h e
  · rintro ⟨h, w⟩ e hw
    dsimp only at hw
    subst hw
    have hs := P.run_stepCS_real k h₀ hP enc G hG (ν k)
      (Function.update ν k (Classical.arbitrary _)) h e
    rw [hνν] at hs
    simp [withBad, stepSys, OProt.plugStep, toOProtAtS, toOProtCS,
      OracleAdv.run_bind, hs, sampleFrom_ofPMF_pure, SPComp.map, SPComp.pure_bind]

open Classical in
/-- **The real world of `euf` for protocols with cells.** Under `SqProtoS.KeyPos`, the
probability that some executed instance falsifies the formula of `euf` is at most the probability
that the check adversary `eufAdvS` sets the flag against `G κ` with checks, for a uniform key
`κ`. -/
theorem prBad_eufFmlS_le [DecidableEq F.Hs] (P : SqProtoS N F A C) (k : N.Sym) (h₀ : F.Hs)
    (hP : P.KeyPos k h₀) (enc : R → SqMsg F) (G : (N.Idx k → N.Val k) → HQuery F k → R)
    (hG : ∀ κ i m, F.hash h₀ m (.name k (κ i)) = enc (G κ (i, m))) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    prBad P.sysS (fun c => locBadH (P.eufFmlS k) ((P.absS c).1, (P.absS c).2.1)) Z ≤
      ((PMF.uniformFintype (N.Idx k → N.Val k)).bind fun κ =>
        (OracleAdv.run (realOracle (G κ) enc) (P.eufAdvS k enc Z) ([], false)).map
          fun x => x.2.2) true := by
  have hstick : ∀ (κ : N.Idx k → N.Val k) (s : Rec (HQuery F k)) (q : CQuery F k) x,
      x ∈ (realOracle (G κ) enc s q).support → s.2 = true → x.2.2 = true := by
    intro κ s q x hx hs
    rcases q with d | q <;>
      simp_all [realOracle, Rec.reveal, Rec.check]
  rw [P.prBad_sysS_eq (fun s => locBadH (P.eufFmlS k) (s.1, s.2.1))
    (fun o => by cases o <;> rfl) Z]
  refine (Finset.sum_le_sum fun ν _ => mul_le_mul_right
    (prBad_mono _ (fun t ht => P.histStS_of_locBadH k ν t.1 ht) Z) _).trans ?_
  simp_rw [P.prBad_withKeyS_eq k h₀ hP enc G hG _ Z]
  refine (Finset.sum_le_sum fun ν _ => mul_le_mul_right
    (prBad_plug_le _ _ _ (fun s : Rec (HQuery F k) => s.2) rfl (hstick (ν k)) Z) _).trans
      (le_of_eq ?_)
  simp only [reduce_toOProtAtS]
  simp only [toOProtAtS]
  rw [SqProto.sum_update_eq k (Classical.arbitrary _) fun κ ν₀ =>
    ((OracleAdv.run (realOracle (G κ) enc) ((P.toOProtCS k enc).reduce Z.input
      (fun _ => SPComp.pure true) Z.input.rounds Z.input.init (ν₀, ([], emptyStore)) Z.heap)
        ([], false)).map fun x => x.2.2) true]
  simp only [eufAdvS, OracleAdv.run_rand, PMF.map_bind, PMF.bind_apply, PMF.uniformFintype_apply,
    tsum_fintype]

end SqProtoS

/-! ## The `euf` rule for protocols with cells -/

variable {R : Type} [Fintype R] [Nonempty R]

open Classical in
/-- **The EUF-CMA reduction of `euf` for protocols with cells**: the guessing simulation of the
check adversary `eufAdvS`, with a uniform target among `n` checks. -/
noncomputable def eufRedS (P : SqProtoS N F A C) (k : N.Sym) [Nonempty (N.Idx k)]
    (enc : R → SqMsg F) {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) (n : ℕ) :
    OracleAdv (HQuery F k) R (HQuery F k × R) :=
  EUFCheck.guessRed enc ((Classical.arbitrary _, .empty), Classical.arbitrary R)
    (P.eufAdvS k enc Z) n

open Classical in
/-- **The `euf` rule for protocols with cells, guessing form.** If the name symbol `k` occurs in
`P` only as the key of the hash `h₀` (and not in the initial terms), with
`h₀(m, k[κ i]) = enc (G κ (i, m))` for an injective `enc`, and each action has at most `c` check
sites in its condition, output and update terms, then at every executed instance every successful
check is at a point revealed before it (`eufFmlS`), except with probability at most `t * c` times
the EUF-CMA advantage of `eufRedS` against the MAC `G`, `t` the number of activations of the
environment. -/
theorem euf_ruleS [DecidableEq F.Hs] [DecidableEq R] (P : SqProtoS N F A C)
    (k : N.Sym) [Nonempty (N.Idx k)] (h₀ : F.Hs) (hP : P.KeyPos k h₀) (enc : R → SqMsg F)
    (henc : Function.Injective enc) (G : (N.Idx k → N.Val k) → HQuery F k → R)
    (hG : ∀ κ i m, F.hash h₀ m (.name k (κ i)) = enc (G κ (i, m))) (c : ℕ)
    (hc : ∀ a i, (P.cond a i).chkCount k + (P.out a i).chkCount k + P.updChk k a i ≤ c) :
    SqHoldsHS P (P.eufFmlS k) fun _ Z =>
      ((Z.input.rounds * c : ℕ) : ℝ≥0∞) *
        EUF_CMA_Adv (hashMAC G) (eufRedS P k enc Z (Z.input.rounds * c)) := by
  intro ζ Z
  refine (P.prBad_eufFmlS_le k h₀ hP enc G hG Z).trans ?_
  refine (EUFCheck.flag_le_guessRed G enc henc
    ((Classical.arbitrary _, .empty), Classical.arbitrary R) _ _
    (P.isQueryBoundBy_eufAdvS k enc c hc Z)).trans (le_of_eq ?_)
  simp only [EUF_CMA_Adv, EUF_CMA_Real, hashMAC, eufRedS, Bool.beq_eq_decide_eq]
  congr
  funext κ
  congr 1
  funext r
  congr 1
  exact decide_eq_decide.mpr Iff.rfl

open Classical in
/-- **The `euf` rule for protocols with cells, PRF form.** Under the hypotheses of `euf_ruleS`,
the formula `eufFmlS` holds except with probability at most the PRF advantage of
`EUFCheck.prfAdv` of the check adversary against `G`, plus `t * c / |R|`. -/
theorem euf_ruleS_prf [DecidableEq F.Hs] (P : SqProtoS N F A C) (k : N.Sym) (h₀ : F.Hs)
    (hP : P.KeyPos k h₀) (enc : R → SqMsg F) (henc : Function.Injective enc)
    (G : (N.Idx k → N.Val k) → HQuery F k → R)
    (hG : ∀ κ i m, F.hash h₀ m (.name k (κ i)) = enc (G κ (i, m))) (c : ℕ)
    (hc : ∀ a i, (P.cond a i).chkCount k + (P.out a i).chkCount k + P.updChk k a i ≤ c) :
    SqHoldsHS P (P.eufFmlS k) fun _ Z =>
      PRF_q_Advantage G (EUFCheck.prfAdv enc (P.eufAdvS k enc Z)) +
        ((Z.input.rounds * c : ℕ) : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞)⁻¹ := by
  intro ζ Z
  exact (P.prBad_eufFmlS_le k h₀ hP enc G hG Z).trans
    (EUFCheck.flag_le_prf G enc henc _ _ (P.isQueryBoundBy_eufAdvS k enc c hc Z))

end CatCrypt.Crypto.SquirrelLogic
