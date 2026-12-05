/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.OverImports
public import CatCryptCore.GameLang.Pass.Event
public import CatCryptCore.GameLang.CryptoPkgRealize

/-!
# `insertEvent` over imports

CryptoVerif's `insert_event`: the subbody `k` at a position of a declaration becomes
`if c then event_abort e else k` (`insertEvent`, core `GameLang/Pass/Event.lean`). Over every
keyed game `K` of the imports, a package and the package `insertEvent` returns realize each other
with bound the probability that the run of the returned package over `K` logs the event `e`
(`insertEvent_sound_over`). No condition on `K` is needed: the oracle of `K` answers the calls of
both packages alike, and the event is logged by the package, not by `K`.

The proof is the proof of the game pass against an oracle. The package `P₂` with
`if c then (z <- c; k) else k` at the position, for the variable `z` that the pass checks fresh,
records that the test held.

* `P₂` and the package realize each other at distance `0` over `K`: the runs of their call programs
  against every oracle agree on the memory with `z` erased (`AgreeErOver`), and
  `Pkg.realizes_sysOver_mapBody` applies.
* The returned package and `P₂` are identical until bad over `K`: the runs of their call programs
  against every oracle agree on the outcomes that neither log the event nor define `z`
  (`AgreeBadOver`), so the protocols of their contexts, on the configurations of the returned
  package, agree up to the bad configurations at every step program (`Pkg.prot_step_gate`), and
  two protocols that agree up to bad states realize each other over every keyed game with bound
  the probability of a bad state (`OProt.realizes_sys_upToBad`).
* `z` stays undefined in the returned package (`OProt.sys_step_inv`, `Pkg.den_body_arr_over`),
  so the bad probability is that of the event alone (`prBad_congr_inv`).

A call of an imported operation is an effect like the others in the relations between runs: it
reads no array of `z` beyond its argument terms, and its continuations are related at every
answer and every state of the oracle (`Body.lower_replace_rel_over`).

## Main definitions

* `gateBad` — the outcome of a step program, `none` at a bad protocol state.
* `gateOver`, `AgreeBadOver`, `AgreeErOver` — the relations of runs against an oracle.

## Main results

* `OProt.sys_step_some`, `OProt.sys_step_none`, `OProt.sys_noFail`, `OProt.sys_step_inv`,
  `OProt.realizes_sys_upToBad` — identical until bad for protocols over a keyed game.
* `Body.lower_replace_rel_over` — a relation along a path, for packages with imports.
* `agreeBadOver_insEv`, `agreeErOver_insFlag`, `simOver_id_of_agreeErOver` — the inserted test.
* `Pkg.den_body_arr_over`, `Pkg.prot_step_gate` — the calls of the packages.
* `insertEvent_sound_over` — soundness of `insertEvent` over every keyed game of the imports.

## References

* Blanchet, *A computationally sound mechanized prover for security protocols*, IEEE TDSC 2008
  (`insert_event`).
* Shoup, *Sequences of games*, 2004 (identical until bad).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

/-! ## Identical until bad for protocols over a keyed game -/

section UpToBad

variable {τ E O Q A : Type}

/-- The outcome of a step program, `none` when its protocol state is bad. -/
noncomputable def gateBad (bad : τ → Bool) {β σ : Type} (x : (τ × β) × σ) :
    Option ((τ × β) × σ) :=
  if bad x.1.1 then none else some x

/-- A step of the system of a protocol over a keyed game at a state with a key: the run of the
step program against the oracle of the key. -/
theorem OProt.sys_step_some (P : OProt τ E O Q A) (K : KeyedGame Q A) (k : K.Key)
    (t : τ × K.State) (e : E) :
    (P.sys K).step (some k, t) e = SPComp.map (fun p => ((some k, p.1), p.2))
      (SPComp.map (fun x => ((x.1.1, x.2), x.1.2))
        (liftPMF (OracleAdv.run (K.oracle k) (P.step t.1 e) t.2))) := by
  simp only [OProt.sys, OProt.keyed, KeyedSys.lazy, KeyedSys.lazyStep, OProt.plugStep,
    sampleFrom_ofPMF_eq_liftPMF, SPComp.map]

/-- A step of the system of a protocol over a keyed game at a state without key: the key drawn,
then the step at the key. -/
theorem OProt.sys_step_none (P : OProt τ E O Q A) (K : KeyedGame Q A) (t : τ × K.State) (e : E) :
    (P.sys K).step (none, t) e =
      SPComp.bind (liftPMF K.keyDist) fun k => (P.sys K).step (some k, t) e := by
  simp only [OProt.sys, OProt.keyed, KeyedSys.lazy, KeyedSys.lazyStep, ↓reduceIte,
    sampleFrom_ofPMF_eq_liftPMF]

/-- The steps of the system of a protocol over a keyed game do not fail. -/
theorem OProt.sys_noFail (P : OProt τ E O Q A) (K : KeyedGame Q A) (x : Option K.Key × (τ × K.State))
    (e : E) : SPComp.NoFail ((P.sys K).step x e) := by
  have hsome : ∀ k t, SPComp.NoFail ((P.sys K).step (some k, t) e) := fun k t => by
    rw [OProt.sys_step_some]
    simp only [SPComp.map]
    exact CatCrypt.Crypto.Assumptions.SPComp.bind_noFail
      (CatCrypt.Crypto.Assumptions.SPComp.bind_noFail (liftPMF_noFail _)
        fun _ => SPComp.pure_noFail _) fun _ => SPComp.pure_noFail _
  obtain ⟨_ | k, t⟩ := x
  · rw [OProt.sys_step_none]
    exact CatCrypt.Crypto.Assumptions.SPComp.bind_noFail (liftPMF_noFail _) fun k => hsome k t
  · exact hsome k t

/-- **An invariant of the steps of a protocol over a keyed game.** An invariant of protocol
states that every outcome of every step program keeps, against the oracle of every key from every
state of the keyed game, is kept by every outcome of a step of the system. -/
theorem OProt.sys_step_inv (P : OProt τ E O Q A) (K : KeyedGame Q A) (Inv : τ → Prop)
    (h : ∀ k t σ e, Inv t → ∀ x ∈ (OracleAdv.run (K.oracle k) (P.step t e) σ).support, Inv x.1.1)
    (x : Option K.Key × (τ × K.State)) (e : E) (hx : Inv x.2.1) (r : _ × O)
    (hr : IsOutcome ((P.sys K).step x e) r) : Inv r.1.2.1 := by
  have hsome : ∀ k (t : τ × K.State), Inv t.1 → ∀ r,
      IsOutcome ((P.sys K).step (some k, t) e) r → Inv r.1.2.1 := by
    intro k t ht r hr
    rw [OProt.sys_step_some] at hr
    obtain ⟨p, hp, rfl⟩ := isOutcome_map_iff.1 hr
    obtain ⟨y, hy, rfl⟩ := isOutcome_map_iff.1 hp
    exact h k t.1 t.2 e ht y (mem_support_of_isOutcome_liftPMF hy)
  obtain ⟨_ | k, t⟩ := x
  · rw [OProt.sys_step_none] at hr
    obtain ⟨k, -, hk⟩ := isOutcome_bind hr
    exact hsome k t hx r hk
  · exact hsome k t hx r hr

/-- **Identical until bad for protocols over a keyed game.** Two protocols on the same states
with the same initial state, whose step programs from a state that is not bad have, against the
oracle of every key from every state of the keyed game `K`, the same distribution of outcomes
whose protocol state is not bad, realize each other over `K` with bound the probability that the
run of the first reaches a bad state. -/
theorem OProt.realizes_sys_upToBad (P₁ P₂ : OProt τ E O Q A) (hinit : P₁.init = P₂.init)
    (K : KeyedGame Q A) (bad : τ → Bool)
    (hagree : ∀ k t σ e, bad t = false →
      (OracleAdv.run (K.oracle k) (P₁.step t e) σ).map (gateBad bad) =
        (OracleAdv.run (K.oracle k) (P₂.step t e) σ).map (gateBad bad)) :
    Realizes (P₁.sys K) (P₂.sys K) fun _ Z => prBad (P₁.sys K) (fun x => bad x.2.1) Z := by
  have hsome : ∀ k (t : τ × K.State) e, bad t.1 = false →
      SPComp.bind ((P₁.sys K).step (some k, t) e) (goodK fun x => bad x.2.1) =
        SPComp.bind ((P₂.sys K).step (some k, t) e) (goodK fun x => bad x.2.1) := by
    intro k t e ht
    rw [OProt.sys_step_some, OProt.sys_step_some]
    refine bind_goodK_liftPMF _ _ _ _ (fun x : Option K.Key × (τ × K.State) => bad x.2.1)
      (fun x : (τ × O) × K.State => bad x.1.1) (fun _ => rfl) ?_
    exact hagree k t.1 t.2 e ht
  refine fun ζ Z => adv_le_prBad (P₁.sys K) (P₂.sys K) (fun x => bad x.2.1)
    (by simp only [OProt.sys, KeyedSys.lazy, OProt.keyed, hinit])
    (OProt.sys_noFail P₁ K) (OProt.sys_noFail P₂ K) ?_ Z
  rintro ⟨_ | k, t⟩ e ht
  · rw [OProt.sys_step_none, OProt.sys_step_none, SPComp.bind_assoc, SPComp.bind_assoc]
    exact congrArg _ (funext fun k => hsome k t e ht)
  · exact hsome k t e ht

end UpToBad

/-! ## Relations along a path, with imports -/

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

section PathRelOver

variable (ρ : ParamVal) (ι : IdxEnv) (z : Var)
  (R : Prog S Imp (Out S) → Prog S Imp (Out S) → Prop)
  (hop : ∀ (op : CvOp S Imp) (kL kR : op.Res → Prog S Imp (Out S)),
    op.ReadsIn (· ≠ z) → (∀ r, R (kL r) (kR r)) → R (.liftBind op kL) (.liftBind op kR))
  (hrefl : ∀ k : Body S Imp, k.occurs z = false → R (k.lower ρ ι) (k.lower ρ ι))

include hrefl in
/-- The branch bodies of branches without `z` are related to themselves. -/
theorem Branches.lowerAt_refl_over : ∀ (bs : Branches S Imp) (j : ℕ),
    Branches.occurs z bs = false → R (Branches.lowerAt ρ ι bs j) (Branches.lowerAt ρ ι bs j)
  | .nil, _, _ => hrefl .yield rfl
  | .cons _ _ _ k _, 0, hb => by
    simp only [Branches.lowerAt]
    exact hrefl k (by simp_all [Branches.occurs])
  | .cons _ _ _ _ rest, j + 1, hb => by
    simp only [Branches.lowerAt]
    exact Branches.lowerAt_refl_over rest j (by simp_all [Branches.occurs])

include hrefl in
/-- Branches without `z` with related `n`-th branch bodies have related branch bodies. -/
theorem Branches.lowerAt_setChild_rel_over : ∀ (bs : Branches S Imp) (n : ℕ)
    (c₁ c₂ : Body S Imp), Branches.occurs z bs = false →
    R (c₁.lower ρ ι) (c₂.lower ρ ι) → ∀ j,
      R (Branches.lowerAt ρ ι (bs.setChild n c₁) j) (Branches.lowerAt ρ ι (bs.setChild n c₂) j)
  | .nil, _, _, _, _, _, _ => hrefl .yield rfl
  | .cons .., 0, _, _, _, h, 0 => by
    simp only [Branches.setChild, Branches.lowerAt]
    exact h
  | .cons _ _ _ _ rest, 0, _, _, hb, _, j + 1 => by
    simp only [Branches.setChild, Branches.lowerAt]
    exact Branches.lowerAt_refl_over ρ ι z R hrefl rest j (by simp_all [Branches.occurs])
  | .cons _ _ _ k _, n + 1, _, _, hb, _, 0 => by
    simp only [Branches.setChild, Branches.lowerAt]
    exact hrefl k (by simp_all [Branches.occurs])
  | .cons _ _ _ _ rest, n + 1, c₁, c₂, hb, h, j + 1 => by
    simp only [Branches.setChild, Branches.lowerAt]
    exact Branches.lowerAt_setChild_rel_over rest n c₁ c₂ (by simp_all [Branches.occurs]) h j

include hop hrefl in
/-- A body without `z` with related `n`-th continuations has related lowerings. -/
theorem Body.lower_setChild_rel_over (b : Body S Imp) (n : ℕ)
    (c₁ c₂ : Body S Imp) (hb : b.occurs z = false)
    (h : R (c₁.lower ρ ι) (c₂.lower ρ ι)) :
    R ((b.setChild n c₁).lower ρ ι) ((b.setChild n c₂).lower ρ ι) := by
  have rd : ∀ ms : List (Exp S), Exp.occursList z ms = false →
      (CvOp.read ms ι : CvOp S Imp).ReadsIn (· ≠ z) := by
    intro ms hms y hy hyz
    subst hyz
    simp_all
  cases b with
  | ret ms s => exact hrefl _ hb
  | yield => exact hrefl _ hb
  | abort e => exact hrefl _ hb
  | sample x t k =>
    rcases n with _ | n
    · simp only [Body.setChild, Body.lower]
      exact hop _ _ _ trivial fun v => hop _ _ _ trivial fun _ => h
    · exact hrefl _ hb
  | assign x m k =>
    simp only [Body.occurs, Bool.or_eq_false_iff] at hb
    rcases n with _ | n
    · simp only [Body.setChild, Body.lower]
      exact hop _ _ _ (rd [m] (by simp [Exp.occursList, hb.1.2])) fun v =>
        hop _ _ _ trivial fun _ => h
    · exact hrefl _ (by simp [Body.setChild, Body.occurs, hb])
  | letPat p m k₁ k₂ =>
    simp only [Body.occurs, Bool.or_eq_false_iff] at hb
    rcases n with _ | _ | n
    · simp only [Body.setChild, Body.lower]
      refine hop _ _ _ (rd [m] (by simp [Exp.occursList, hb.1.1.2])) fun v =>
        hop _ _ _ (fun y hy hyz => by subst hyz; simp_all) fun r => ?_
      cases r with
      | some bs => exact hop _ _ _ trivial fun _ => h
      | none => exact hrefl _ hb.2
    · simp only [Body.setChild, Body.lower]
      refine hop _ _ _ (rd [m] (by simp [Exp.occursList, hb.1.1.2])) fun v =>
        hop _ _ _ (fun y hy hyz => by subst hyz; simp_all) fun r => ?_
      cases r with
      | some bs => exact hop _ _ _ trivial fun _ => hrefl _ hb.1.2
      | none => exact h
    · exact hrefl _ (by simp [Body.setChild, Body.occurs, hb])
  | setCell c m k =>
    simp only [Body.occurs, Bool.or_eq_false_iff] at hb
    rcases n with _ | n
    · simp only [Body.setChild, Body.lower]
      exact hop _ _ _ (rd [m] (by simp [Exp.occursList, hb.1])) fun v =>
        hop _ _ _ trivial fun _ => h
    · exact hrefl _ (by simp [Body.setChild, Body.occurs, hb])
  | ite c k₁ k₂ =>
    simp only [Body.occurs, Bool.or_eq_false_iff] at hb
    rcases n with _ | _ | n
    · simp only [Body.setChild, Body.lower]
      refine hop _ _ _ (rd [c] (by simp [Exp.occursList, hb.1.1])) fun v => ?_
      split_ifs
      · exact h
      · exact hrefl _ hb.2
    · simp only [Body.setChild, Body.lower]
      refine hop _ _ _ (rd [c] (by simp [Exp.occursList, hb.1.1])) fun v => ?_
      split_ifs
      · exact hrefl _ hb.1.2
      · exact h
    · exact hrefl _ (by simp [Body.setChild, Body.occurs, hb])
  | find bs k =>
    simp only [Body.occurs, Bool.or_eq_false_iff] at hb
    have hq : (CvOp.find bs.query ι : CvOp S Imp).ReadsIn (· ≠ z) :=
      fun br hbr y hy hyz => by
        subst hyz
        rw [Branches.occurs_of_mem_query bs br hbr y hy] at hb
        simp at hb
    simp only [Body.setChild]
    split_ifs
    · simp only [Body.lower]
      refine hop _ _ _ hq fun r => ?_
      cases r with
      | some jv =>
        exact hop _ _ _ trivial fun _ => Branches.lowerAt_refl_over ρ ι z R hrefl bs _ hb.1
      | none => exact h
    · have e₁ := Branches.query_setChild bs n c₁
      have e₂ := Branches.query_setChild bs n c₂
      simp only [Body.lower]
      generalize (bs.setChild n c₁).query = q₁ at e₁ ⊢
      generalize (bs.setChild n c₂).query = q₂ at e₂ ⊢
      subst e₁ e₂
      refine hop _ _ _ hq fun r => ?_
      cases r with
      | some jv =>
        rw [Branches.vars_setChild, Branches.vars_setChild]
        exact hop _ _ _ trivial fun _ =>
          Branches.lowerAt_setChild_rel_over ρ ι z R hrefl bs n c₁ c₂ hb.1 h _
      | none => exact hrefl _ hb.2
  | event e ms k =>
    simp only [Body.occurs, Bool.or_eq_false_iff] at hb
    rcases n with _ | n
    · simp only [Body.setChild, Body.lower]
      exact hop _ _ _ (rd ms hb.1) fun v => hop _ _ _ trivial fun _ => h
    · exact hrefl _ (by simp [Body.setChild, Body.occurs, hb])
  | insert t ms k =>
    simp only [Body.occurs, Bool.or_eq_false_iff] at hb
    rcases n with _ | n
    · simp only [Body.setChild, Body.lower]
      exact hop _ _ _ (rd ms hb.1) fun v => hop _ _ _ trivial fun _ => h
    · exact hrefl _ (by simp [Body.setChild, Body.occurs, hb])
  | get t ps c k₁ k₂ =>
    simp only [Body.occurs, Bool.or_eq_false_iff] at hb
    have hg : (CvOp.get t ps c ι : CvOp S Imp).ReadsIn (· ≠ z) :=
      fun y hy hyz => by subst hyz; simp_all
    rcases n with _ | _ | n
    · simp only [Body.setChild, Body.lower]
      refine hop _ _ _ hg fun r => ?_
      cases r with
      | some bs => exact hop _ _ _ trivial fun _ => h
      | none => exact hrefl _ hb.2
    · simp only [Body.setChild, Body.lower]
      refine hop _ _ _ hg fun r => ?_
      cases r with
      | some bs => exact hop _ _ _ trivial fun _ => hrefl _ hb.1.2
      | none => exact h
    · exact hrefl _ (by simp [Body.setChild, Body.occurs, hb])
  | call xs q ms k =>
    simp only [Body.occurs, Bool.or_eq_false_iff] at hb
    rcases n with _ | n
    · simp only [Body.setChild, Body.lower]
      exact hop _ _ _ (rd ms hb.1.2) fun vs => hop _ _ _ trivial fun rs =>
        hop _ _ _ trivial fun _ => h
    · exact hrefl _ (by simpa [Body.setChild, Body.occurs] using hb)
  | hybrid i n' b₁ b₀ =>
    simp only [Body.occurs, Bool.or_eq_false_iff] at hb
    rcases n with _ | _ | n
    · simp only [Body.setChild, Body.lower]
      split_ifs
      · exact h
      · exact hrefl _ hb.2
    · simp only [Body.setChild, Body.lower]
      split_ifs
      · exact hrefl _ hb.1
      · exact h
    · exact hrefl _ (by simp [Body.setChild, Body.occurs, hb])

include hop hrefl in
/-- **Relation along a path, with imports.** A body without `z` with related replacing bodies at
a path has related lowerings; a call of an imported operation is an effect like the others. -/
theorem Body.lower_replace_rel_over : ∀ (q : Path) (b c₁ c₂ : Body S Imp),
    b.occurs z = false → R (c₁.lower ρ ι) (c₂.lower ρ ι) →
      R ((b.replace q c₁).lower ρ ι) ((b.replace q c₂).lower ρ ι)
  | [], _, _, _, _, h => h
  | n :: q, b, c₁, c₂, hb, h => by
    cases hc : b.child? n with
    | none =>
      simp only [Body.replace, hc]
      exact hrefl b hb
    | some c =>
      simp only [Body.replace, hc]
      exact Body.lower_setChild_rel_over ρ ι z R hop hrefl b n _ _ hb
        (Body.lower_replace_rel_over q c c₁ c₂ (Body.occurs_child? z b n c hc hb) h)

end PathRelOver

/-! ## Runs agreeing up to the bad outcomes, against an oracle -/

section GateOver

variable (ρ : ParamVal) {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) (z : Var) (ev₀ : I.Ev)
  (enc : ExportEnc S I)

/-- An outcome of a run against an oracle, `none` when it is bad: its events contain `ev₀` under
`enc`, or an array cell of `z` is defined. -/
noncomputable def gateOver {α σ : Type} (r : (α × HSt S) × σ) : Option ((α × HSt S) × σ) :=
  if badO z ev₀ enc r.1 then none else some r

/-- **Agreement up to bad outcomes against an oracle.** From every handler state and every state
of the oracle, the runs of `pL` and `pR` against `O` have the same distribution of outcomes that
are not bad. -/
def AgreeBadOver {α : Type} (pL pR : Prog S Imp α) : Prop :=
  ∀ s u, (OracleAdv.run O (Prog.run (memH ρ) pL s) u).map (gateOver z ev₀ enc) =
    (OracleAdv.run O (Prog.run (memH ρ) pR s) u).map (gateOver z ev₀ enc)

/-- Agreement up to bad outcomes at an effect followed by agreeing continuations. -/
theorem agreeBadOver_liftBind {α : Type} (op : CvOp S Imp) {kL kR : op.Res → Prog S Imp α}
    (h : ∀ r, AgreeBadOver ρ O z ev₀ enc (kL r) (kR r)) :
    AgreeBadOver ρ O z ev₀ enc (.liftBind op kL) (.liftBind op kR) := by
  intro s u
  rw [run_prog_liftBind, run_prog_liftBind, PMF.map_bind, PMF.map_bind]
  congr 1
  funext x
  exact h x.1.1 x.1.2 x.2

/-- Agreement up to bad outcomes of a common prefix followed by agreeing continuations. -/
theorem agreeBadOver_bind {α β : Type} (p : Prog S Imp α) {f g : α → Prog S Imp β}
    (h : ∀ a, AgreeBadOver ρ O z ev₀ enc (f a) (g a)) :
    AgreeBadOver ρ O z ev₀ enc (PFunctor.FreeM.bind p f) (PFunctor.FreeM.bind p g) := by
  induction p with
  | pure a => exact h a
  | liftBind op k ih => exact agreeBadOver_liftBind ρ O z ev₀ enc op ih

/-- A distribution of bad outcomes only has no outcome that is not bad. -/
theorem map_gateOver_of_bad {α σ : Type} (p : PMF ((α × HSt S) × σ))
    (h : ∀ x ∈ p.support, badO z ev₀ enc x.1 = true) :
    p.map (gateOver z ev₀ enc) = PMF.pure none := by
  calc p.map (gateOver z ev₀ enc) = p.bind fun _ => PMF.pure none :=
        pmf_bind_congr_on_support p fun x hx => by simp [gateOver, h x hx]
    _ = PMF.pure none := PMF.bind_const _ _

/-- **The inserted test, up to bad outcomes, against an oracle.** `if c then event_abort e else k`
and `if c then (z <- c; k) else k` agree up to the outcomes bad for the event `e`. -/
theorem agreeBadOver_insEv (ι : IdxEnv) (e : S.EvName) (c : Exp S) (k : Body S Imp) :
    AgreeBadOver ρ O z (enc.ev e []) enc ((insEv e c k).lower ρ ι) ((insFlag z c k).lower ρ ι) := by
  simp only [insEv, insFlag, Body.lower]
  refine agreeBadOver_liftBind ρ O z _ enc _ fun vs => ?_
  split_ifs
  · intro s u
    rw [map_gateOver_of_bad, map_gateOver_of_bad]
    · intro x hx
      have hr := OracleAdv.returns_of_mem_support_run _ _ _ _ hx
      obtain ⟨r, hr1, hr2⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
      obtain ⟨r', hr3, hr4⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr2
      have e1 := memH_read_eq ρ hr1
      have e2 := memH_write_eq ρ hr3
      have hz := Body.run_isSome ρ k ι r'.2 hr4 z ι.vals (by
        rw [e2, e1]
        exact Mem.write_isSome_of_mem _ _ _ _ (by simp))
      simp only [badO, Mem.flag, Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inr ⟨_, hz⟩
    · intro x hx
      have hr := OracleAdv.returns_of_mem_support_run _ _ _ _ hx
      obtain ⟨r, hr1, hr2⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
      obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr1
      rw [(OracleAdv.returns_ret_iff _ _).1 hr2]
      simp [badO]
  · intro s u
    rfl

end GateOver

/-! ## Runs agreeing on the memory with `z` erased, against an oracle -/

section EraseOver

variable (ρ : ParamVal) {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) (z : Var)

/-- **Agreement on the memory with `z` erased against an oracle.** From states agreeing outside
`z` with the same events, the runs of `pL` and `pR` against `O` agree on the outcome, the events,
the memory with `z` erased and the state of the oracle. -/
def AgreeErOver {α : Type} (pL pR : Prog S Imp α) : Prop :=
  ∀ sL sR : HSt S, Mem.AgreeOn (· ≠ z) sL.1 sR.1 → sL.2 = sR.2 →
    SimOver ρ O (Mem.erase [z]) (Mem.erase [z]) pL pR sL sR

/-- Agreement on the memory with `z` erased at an effect that reads no array of `z`, followed by
agreeing continuations. -/
theorem agreeErOver_liftBind {α : Type} (op : CvOp S Imp) (hop : op.ReadsIn (· ≠ z))
    {kL kR : op.Res → Prog S Imp α} (h : ∀ r, AgreeErOver ρ O z (kL r) (kR r)) :
    AgreeErOver ρ O z (.liftBind op kL) (.liftBind op kR) := by
  intro sL sR ha he u
  change PMF.map _ (OracleAdv.run O ((memH ρ op sL).bind fun r =>
      Prog.run (memH ρ) (kL r.1) r.2) u) =
    PMF.map _ (OracleAdv.run O ((memH ρ op sR).bind fun r =>
      Prog.run (memH ρ) (kR r.1) r.2) u)
  refine rel_run_bind_map_eq O (memH_rel ρ _ op sL sR hop ⟨ha, he⟩) (fun a b hab s => ?_) u
  obtain ⟨h1, h2, h3⟩ := hab
  rw [← h1]
  exact h a.1 a.2 b.2 h2 h3 s

/-- A body without `z` agrees with itself on the memory with `z` erased, against an oracle. -/
theorem agreeErOver_refl (ι : IdxEnv) (k : Body S Imp) (hk : k.occurs z = false) :
    AgreeErOver ρ O z (k.lower ρ ι) (k.lower ρ ι) := by
  intro sL sR ha he u
  have hr := Body.run_congr ρ k ι (· ≠ z) (fun x hx hxz => by subst hxz; simp [hk] at hx) sL sR
    ⟨ha, he⟩
  have hE : ∀ a b : Out S × HSt S,
      (a.1 = b.1 ∧ (Mem.AgreeOn (· ≠ z) a.2.1 b.2.1 ∧ a.2.2 = b.2.2)) →
      (a.1, a.2.1.erase [z], a.2.2) = (b.1, b.2.1.erase [z], b.2.2) := by
    rintro a b ⟨h1, h2, h3⟩
    rw [h1, h3, Mem.erase_eq_of_agree (X := [z])
      ⟨fun y hy => h2.1 y (by simpa using hy), h2.2.1, h2.2.2⟩]
  exact OracleAdv.Rel.run_map_eq O hE hr u

/-- Agreement on the memory with `z` erased of the draws of the first activation of variables
other than `z`, followed by agreeing continuations. -/
theorem agreeErOver_initFold {β : Type} {f g : Unit → Prog S Imp β}
    (h : AgreeErOver ρ O z (f ()) (g ())) : ∀ l : List (Var × S.Ty),
      AgreeErOver ρ O z (PFunctor.FreeM.bind (initFold l (.pure ())) f)
        (PFunctor.FreeM.bind (initFold l (.pure ())) g)
  | [] => h
  | xt :: l => agreeErOver_liftBind ρ O z (.sample xt.2) trivial fun v =>
      agreeErOver_liftBind ρ O z (.write [] [(xt.1, ⟨xt.2, v⟩)]) trivial fun _ =>
        agreeErOver_initFold h l

/-- **The recorded test, on the memory with `z` erased, against an oracle.**
`if c then (z <- c; k) else k` agrees with `k` when `k` has no `z`. -/
theorem agreeErOver_insFlag (ι : IdxEnv) (c : Exp S) (k : Body S Imp)
    (hk : k.occurs z = false) : AgreeErOver ρ O z ((insFlag z c k).lower ρ ι) (k.lower ρ ι) := by
  intro sL sR ha he
  simp only [insFlag, Body.lower]
  refine simOver_readL ?_
  split_ifs
  · refine simOver_readL (simOver_writeL ?_)
    refine agreeErOver_refl ρ O z ι k hk _ sR ⟨fun y hy => ?_, ha.2.1, ha.2.2⟩ he
    funext w
    change (sL.1.write ι.vals [(z, _)]).arr y w = _
    rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl (by simpa using hy))]
    exact congrFun (ha.1 y hy) w
  · exact agreeErOver_refl ρ O z ι k hk sL sR ha he

/-- Agreement on the memory with `z` erased gives the simulation with the right memory unmapped,
when the outcomes of the right run have no defined array cell of `z`. -/
theorem simOver_id_of_agreeErOver {α : Type} {pL pR : Prog S Imp α} {sL sR : HSt S}
    (h : SimOver ρ O (Mem.erase [z]) (Mem.erase [z]) pL pR sL sR)
    (hR : ∀ u, ∀ x ∈ (OracleAdv.run O (Prog.run (memH ρ) pR sR) u).support, ∀ w,
      x.1.2.1.arr z w = none) :
    SimOver ρ O (Mem.erase [z]) id pL pR sL sR := by
  intro u
  rw [h u]
  refine pmf_bind_congr_on_support _ fun x hx => ?_
  have hm : x.1.2.1.erase [z] = x.1.2.1 := by
    unfold Mem.erase
    congr 1
    funext y
    by_cases hy : y = z
    · subst hy
      funext w
      simp [hR u x hx w]
    · simp [hy]
  simp only [Function.comp_apply, hm, id]

end EraseOver

/-! ## The calls of the packages -/

section Calls

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- The insertion and the recorded test at a declaration body agree up to bad outcomes, against
an oracle. -/
theorem agreeBadOver_modAt {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) (z : Var) (e : S.EvName)
    (c : Exp S) (b₀ k : Body S Imp) (q : Path) (hk : b₀.at? q = some k) (ι : IdxEnv)
    (b : Body S Imp) (hb : b.occurs z = false) :
    AgreeBadOver ρ O z (enc.ev e []) enc ((b₀.modAt q (insEv e c) b).lower ρ ι)
      ((b₀.modAt q (insFlag z c) b).lower ρ ι) := by
  simp only [Body.modAt, hk]
  split_ifs with hbb
  · subst hbb
    exact Body.lower_replace_rel_over ρ ι z (AgreeBadOver ρ O z (enc.ev e []) enc)
      (fun op _ _ _ h => agreeBadOver_liftBind ρ O z _ enc op h) (fun _ _ _ _ => rfl) q b _ _ hb
      (agreeBadOver_insEv ρ O z enc ι e c k)
  · intro s u
    rfl

/-- The recorded test at a declaration body agrees with the body on the memory with `z` erased,
against an oracle. -/
theorem agreeErOver_modAt {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) (z : Var) (c : Exp S)
    (b₀ k : Body S Imp) (q : Path) (hk : b₀.at? q = some k) (ι : IdxEnv) (b : Body S Imp)
    (hb : b.occurs z = false) :
    AgreeErOver ρ O z ((b₀.modAt q (insFlag z c) b).lower ρ ι) (b.lower ρ ι) := by
  simp only [Body.modAt, hk]
  split_ifs with hbb
  · subst hbb
    have h := Body.lower_replace_rel_over ρ ι z (AgreeErOver ρ O z)
      (fun op _ _ hop h => agreeErOver_liftBind ρ O z op hop h) (agreeErOver_refl ρ O z ι) q b _ _
      hb (agreeErOver_insFlag ρ O z ι c k (Body.occurs_at? z q b k hk hb))
    rwa [Body.replace_self q b k hk] at h
  · exact agreeErOver_refl ρ O z ι b hb

/-- A call of the denotation of a package for which `z` is fresh keeps the array of `z`. -/
theorem Pkg.den_body_arr_over (P : Pkg S Imp I) {z : Var} (hP : P.freshB z = true)
    (st : DenSt S) (o : I.Orc) (i : I.Idx o) (a : I.Arg o)
    {r : DenSt S × CvRet (I.Res o) × List I.Ev} (hr : ((P.den ρ enc).body st o i a).Returns r) :
    r.1.mem.arr z = st.mem.arr z := by
  simp only [Pkg.den] at hr
  split at hr
  · rw [(OracleAdv.returns_ret_iff _ _).1 hr]
  · rename_i ι xs b hi
    obtain ⟨x, hx1, hx2⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
    rw [(OracleAdv.returns_ret_iff _ _).1 hx2]
    obtain ⟨h1, h2, -, h4⟩ := Pkg.freshB_inst ρ hP hi
    exact Pkg.callProg_arr ρ z P _ ι xs _ b h1 h2 h4 _ hx1

/-- Distributions agreeing up to bad outcomes have equal images under a map that is constant on
the bad outcomes and injective on the others. -/
theorem map_eq_of_gateOver (z : Var) (ev₀ : I.Ev) {α σ β : Type} [Inhabited β]
    {p₁ p₂ : PMF ((α × HSt S) × σ)} (F : (α × HSt S) × σ → β)
    (hF : ∀ x y, gateOver z ev₀ enc x = gateOver z ev₀ enc y → F x = F y)
    (h : p₁.map (gateOver z ev₀ enc) = p₂.map (gateOver z ev₀ enc)) : p₁.map F = p₂.map F := by
  classical
  let F' : Option ((α × HSt S) × σ) → β := fun o =>
    if hx : ∃ x, gateOver z ev₀ enc x = o then F hx.choose else default
  have e : F = F' ∘ gateOver z ev₀ enc := by
    funext x
    have hx : ∃ y, gateOver z ev₀ enc y = gateOver z ev₀ enc x := ⟨x, rfl⟩
    simp only [Function.comp, F', hx, ↓reduceDIte]
    exact (hF _ _ hx.choose_spec).symm
  rw [e, ← PMF.map_comp, ← PMF.map_comp, h]

/-- The context of the package `P.mapBody T₁` with the bodies of `P.mapBody T₂`: the
configurations of the first, the calls of the second. -/
noncomputable abbrev Pkg.denWithBody (P : Pkg S Imp I) (T₁ T₂ : Body S Imp → Body S Imp) :
    CvCtx I Imp.Q Imp.A :=
  { (P.mapBody T₁).den ρ enc with body := ((P.mapBody T₂).den ρ enc).body }

/-- The context of `P.mapBody T₁` with the bodies of `P.mapBody T₂` is the context of
`P.mapBody T₂`. -/
theorem Pkg.denWithBody_eq (P : Pkg S Imp I) (T₁ T₂ : Body S Imp → Body S Imp) :
    P.denWithBody ρ enc T₁ T₂ = (P.mapBody T₂).den ρ enc := by
  have hinit : ∀ T : Body S Imp → Body S Imp, (P.mapBody T).initSt = P.initSt := fun _ => rfl
  unfold Pkg.denWithBody Pkg.den
  simp only [Pkg.inst?_mapBody, Pkg.guardOk_mapBody, Option.isSome_map, hinit]

/-- A refused step of the protocol of a context returns the configuration. -/
theorem CvCtx.prot_step_blocked {Q A : Type} (C : CvCtx I Q A) (c : CvConf C.skel) (a : CvCall I)
    (hb : C.skel.blocked c a = true) : C.prot.step c a = .ret (c, (none, [])) := by
  simp only [CvCtx.prot, hb, ↓reduceIte]

/-- The run of an accepted step of the protocol of a context against an oracle: the run of the
body, answered through the game of the context. -/
theorem CvCtx.run_prot_step_unblocked {Q A τ : Type} (O : τ → Q → PMF (A × τ)) (C : CvCtx I Q A)
    (c : CvConf C.skel) (a : CvCall I) (hb : C.skel.blocked c a = false) (u : τ) :
    OracleAdv.run O (C.prot.step c a) u =
      (OracleAdv.run O (C.body c.st a.1 a.2.1 a.2.2) u).map fun x => (C.skel.ans c a x.1, x.2) := by
  simp only [CvCtx.prot, hb, Bool.false_eq_true, ↓reduceIte]
  exact run_bind_ret O _ _ u

/-- **The step programs up to bad configurations.** When the call programs of `P.mapBody T₁` and
`P.mapBody T₂` agree up to bad outcomes against the oracle `O`, the step programs of the protocol
of the context of `P.mapBody T₁` and of its context with the bodies of `P.mapBody T₂` have, from a
configuration that neither logs `ev₀` nor defines `z`, the same distribution of outcomes whose
configuration is not bad. -/
theorem Pkg.prot_step_gate {τ : Type} (O : τ → Imp.Q → PMF (Imp.A × τ)) (P : Pkg S Imp I)
    (T₁ T₂ : Body S Imp → Body S Imp) (z : Var) (ev₀ : I.Ev)
    (hagree : ∀ (st : DenSt S) (o : I.Orc) (i : I.Idx o) (a : I.Arg o) ι xs b,
      P.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      AgreeBadOver ρ O z ev₀ enc ((P.mapBody T₁).callProg ρ st.started ι xs (enc.arg o a) (T₁ b))
        ((P.mapBody T₂).callProg ρ st.started ι xs (enc.arg o a) (T₂ b)))
    (c : CvConf ((P.mapBody T₁).den ρ enc).skel) (a : CvCall I)
    (hc : (((P.mapBody T₁).den ρ enc).skel.evBad ev₀ c || c.st.mem.flag z) = false) (u : τ) :
    (OracleAdv.run O (((P.mapBody T₁).den ρ enc).prot.step c a) u).map
        (gateBad fun c : CvConf ((P.mapBody T₁).den ρ enc).skel =>
          ((P.mapBody T₁).den ρ enc).skel.evBad ev₀ c || c.st.mem.flag z) =
      (OracleAdv.run O ((P.denWithBody ρ enc T₁ T₂).prot.step c a) u).map
        (gateBad fun c : CvConf ((P.mapBody T₁).den ρ enc).skel =>
          ((P.mapBody T₁).den ρ enc).skel.evBad ev₀ c || c.st.mem.flag z) := by
  simp only [Bool.or_eq_false_iff] at hc
  by_cases hb : ((P.mapBody T₁).den ρ enc).skel.blocked c a = true
  · rw [CvCtx.prot_step_blocked _ c a hb, CvCtx.prot_step_blocked (P.denWithBody ρ enc T₁ T₂) c a hb]
  have hb' : ((P.mapBody T₁).den ρ enc).skel.blocked c a = false := by simpa using hb
  rw [CvCtx.run_prot_step_unblocked O _ c a hb' u,
    CvCtx.run_prot_step_unblocked O (P.denWithBody ρ enc T₁ T₂) c a hb' u, PMF.map_comp,
    PMF.map_comp]
  cases hi : P.inst? ρ c.st.avail a.1 (enc.idx a.1 a.2.1) with
  | none =>
    have hB : ∀ T : Body S Imp → Body S Imp, ((P.mapBody T).den ρ enc).body c.st a.1 a.2.1 a.2.2 =
        .ret (c.st, .yield, []) := fun T => by
      simp only [Pkg.den, Pkg.inst?_mapBody, hi, Option.map_none]
    change PMF.map _ (OracleAdv.run O (((P.mapBody T₁).den ρ enc).body c.st a.1 a.2.1 a.2.2) u) =
      PMF.map _ (OracleAdv.run O (((P.mapBody T₂).den ρ enc).body c.st a.1 a.2.1 a.2.2) u)
    rw [hB, hB]
    rfl
  | some r =>
    obtain ⟨ι, xs, b⟩ := r
    have hB : ∀ T : Body S Imp → Body S Imp, ((P.mapBody T).den ρ enc).body c.st a.1 a.2.1 a.2.2 =
        (Prog.run (memH ρ) ((P.mapBody T).callProg ρ c.st.started ι xs (enc.arg a.1 a.2.2) (T b))
          (c.st.mem, [])).bind fun r => .ret (c.st.after ι r.1.2 r.2.1, r.1.1.map (enc.res a.1),
            r.2.2.map fun ev => enc.ev ev.1 ev.2) := fun T => by
      simp only [Pkg.den, Pkg.inst?_mapBody, hi, Option.map_some]
    change PMF.map _ (OracleAdv.run O (((P.mapBody T₁).den ρ enc).body c.st a.1 a.2.1 a.2.2) u) =
      PMF.map _ (OracleAdv.run O (((P.mapBody T₂).den ρ enc).body c.st a.1 a.2.1 a.2.2) u)
    rw [hB, hB]
    erw [run_bind_ret, run_bind_ret, PMF.map_comp, PMF.map_comp]
    refine map_eq_of_gateOver enc z ev₀ _ (fun x y hxy => ?_) (hagree c.st a.1 a.2.1 a.2.2 ι xs b hi
      (c.st.mem, []) u)
    have key : ∀ w : (Out S × HSt S) × τ,
        ((((P.mapBody T₁).den ρ enc).skel.evBad ev₀
          (((P.mapBody T₁).den ρ enc).skel.ans c a (c.st.after ι w.1.1.2 w.1.2.1,
            w.1.1.1.map (enc.res a.1), w.1.2.2.map fun ev => enc.ev ev.1 ev.2)).1 ||
          (((P.mapBody T₁).den ρ enc).skel.ans c a (c.st.after ι w.1.1.2 w.1.2.1,
            w.1.1.1.map (enc.res a.1), w.1.2.2.map fun ev => enc.ev ev.1 ev.2)).1.st.mem.flag z)) =
          badO z ev₀ enc w.1 := by
      intro w
      have h1 : ev₀ ∉ c.log := by simpa [CvGame.evBad] using hc.1
      by_cases hm : ev₀ ∈ w.1.2.2.map fun ev => enc.ev ev.1 ev.2 <;>
        simp [CvGame.ans, CvGame.next, CvGame.evBad, badO, DenSt.after, h1, hm]
    simp only [Function.comp_apply, gateBad]
    erw [key x, key y]
    unfold gateOver at hxy
    by_cases hx : badO z ev₀ enc x.1 = true <;> by_cases hy : badO z ev₀ enc y.1 = true <;>
      simp_all

end Calls

/-! ## Soundness -/

section Sound

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Soundness of `insertEvent` over imports, at a fresh variable.** -/
theorem insertEvent_core_over (P : Pkg S Imp I) (b₀ k : Body S Imp) (q : Path) (e : S.EvName)
    (c : Exp S) (z : Var) (hk : b₀.at? q = some k) (hP : P.freshB z = true)
    (hP' : (P.mapBody (b₀.modAt q (insEv e c))).freshB z = true) (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P.sysOver ρ enc K) ((P.mapBody (b₀.modAt q (insEv e c))).sysOver ρ enc K)
      fun _ Z => prBad ((P.mapBody (b₀.modAt q (insEv e c))).sysOver ρ enc K)
        (fun x => ((P.mapBody (b₀.modAt q (insEv e c))).den ρ enc).skel.evBad (enc.ev e []) x.2.1)
        Z := by
  set T₁ := b₀.modAt q (insEv e c) with hT₁
  set T₂ := b₀.modAt q (insFlag z c) with hT₂
  set ev₀ := enc.ev e [] with hev₀
  set P' := P.mapBody T₁ with hP'def
  set P₂ := P.mapBody T₂ with hP₂def
  let bad : CvConf (P'.den ρ enc).skel → Bool := fun cf =>
    (P'.den ρ enc).skel.evBad ev₀ cf || cf.st.mem.flag z
  have h1 : Realizes (P'.sysOver ρ enc K) ((P.denWithBody ρ enc T₁ T₂).prot.sys K)
      fun _ Z => prBad (P'.sysOver ρ enc K) (fun x => bad x.2.1) Z :=
    OProt.realizes_sys_upToBad (P'.den ρ enc).prot (P.denWithBody ρ enc T₁ T₂).prot rfl K bad
      fun kk t σ a ht => P.prot_step_gate ρ enc (K.oracle kk) T₁ T₂ z ev₀
        (fun st o i a ι xs b hi => by
          obtain ⟨-, -, h3, -⟩ := Pkg.freshB_inst ρ hP hi
          exact agreeBadOver_bind ρ (K.oracle kk) z ev₀ enc _ fun _ =>
            agreeBadOver_liftBind ρ (K.oracle kk) z ev₀ enc _ fun _ =>
              agreeBadOver_modAt ρ enc (K.oracle kk) z e c b₀ k q hk ι b h3) t a ht σ
  rw [Pkg.denWithBody_eq] at h1
  have hGd := hP
  simp only [Pkg.freshB, Bool.and_eq_true] at hGd
  have hTb : ∀ b : Body S Imp, b.occurs z = false →
      (fun b' => if b' = b₀.replace q (insFlag z c k) then b₀ else b')
        (b₀.modAt q (insFlag z c) b) = b := by
    intro b hbo
    by_cases hbb : b = b₀
    · subst hbb
      simp [Body.modAt, hk]
    · simp only [Body.modAt, hbb, ↓reduceIte]
      split_ifs with hb2
      · have := Body.occurs_replace z q b₀ (insFlag z c k) (by simp [hk])
          (by simp [insFlag, Body.occurs])
        rw [← hb2, hbo] at this
        exact absurd this Bool.false_ne_true
      · rfl
  have hT : P₂.mapBody (fun b' => if b' = b₀.replace q (insFlag z c k) then b₀ else b') = P := by
    rw [hP₂def, Pkg.mapBody_comp]
    refine Pkg.mapBody_of_allDecl _ _ (fun xs b g hp => ?_) P hGd.2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    exact hTb b hp.1.1.2
  have h2 : Realizes (P₂.sysOver ρ enc K) (P.sysOver ρ enc K) fun _ _ => 0 := by
    refine hT ▸ P₂.realizes_sysOver_mapBody ρ enc _ (Mem.erase [z]) (fun _ => True) trivial ?_ ?_
      (fun _ _ _ _ _ _ _ => trivial) K ?_
    · unfold Mem.erase Pkg.initMem
      congr 1
      funext y
      split <;> rfl
    · intro st _ o ĩ
      refine P₂.guardOk_erase ρ [z] (fun av o ĩ ι g hgd c' hc y hy => ?_) _ _ o ĩ
      rw [hP₂def, Pkg.guard?_mapBody] at hgd
      simp only [List.mem_singleton] at hy
      subst hy
      exact Pkg.freshB_guard ρ hP hgd c' hc
    · intro kk st o i a ι xs b₂ _ hi
      rw [hP₂def, Pkg.inst?_mapBody, Option.map_eq_some_iff] at hi
      obtain ⟨⟨ι', xs', b⟩, hib, he⟩ := hi
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨h1', h2', h3', h4⟩ := Pkg.freshB_inst ρ hP hib
      have hTb' := hTb b h3'
      dsimp only at hTb'
      rw [hTb']
      have hbody := agreeErOver_modAt ρ (K.oracle kk) z c b₀ k q hk ι' b h3'
      have hcall : AgreeErOver ρ (K.oracle kk) z
          (P₂.callProg ρ st.started ι' xs' (enc.arg o a) (b₀.modAt q (insFlag z c) b))
          (P₂.callProg ρ st.started ι' xs' (enc.arg o a) b) := by
        unfold Pkg.callProg
        cases st.started
        · exact agreeErOver_initFold ρ (K.oracle kk) z
            (agreeErOver_liftBind ρ (K.oracle kk) z (.write _ _) trivial fun _ => hbody) _
        · exact agreeErOver_liftBind ρ (K.oracle kk) z (.write _ _) trivial fun _ => hbody
      refine simOver_id_of_agreeErOver ρ (K.oracle kk) z (hcall _ _ ⟨fun y hy => ?_, rfl, rfl⟩ rfl)
        fun u x hx w => ?_
      · exact (Mem.erase_arr_of_not_mem [z] st.mem y (by simpa using hy)).symm
      · rw [Pkg.callProg_arr ρ z P₂ st.started ι' xs' (enc.arg o a) b h1' h2' h4 _
          (OracleAdv.returns_of_mem_support_run _ _ _ _ hx)]
        simp [Mem.erase]
  have h3 : ∀ (ζ : Type) (Z : Env (Strat ζ (CvCall I) (CvOut I)) ζ),
      prBad (P'.sysOver ρ enc K) (fun x => bad x.2.1) Z =
        prBad (P'.sysOver ρ enc K) (fun x => (P'.den ρ enc).skel.evBad ev₀ x.2.1) Z := by
    intro ζ Z
    refine prBad_congr_inv _ (fun x => ∀ w, x.2.1.st.mem.arr z w = none) (fun _ => rfl) ?_ ?_ Z
    · intro x a hx r hr
      refine OProt.sys_step_inv (P'.den ρ enc).prot K (fun cf => ∀ w, cf.st.mem.arr z w = none)
        (fun kk cf σ a hcf y hy => ?_) x a hx r hr
      by_cases hb : (P'.den ρ enc).skel.blocked cf a = true
      · rw [CvCtx.prot_step_blocked _ cf a hb, OracleAdv.run_ret, PMF.support_pure,
          Set.mem_singleton_iff] at hy
        subst hy
        exact hcf
      · rw [CvCtx.run_prot_step_unblocked _ _ cf a (by simpa using hb), PMF.support_map] at hy
        obtain ⟨x', hx', rfl⟩ := hy
        intro w
        change x'.1.1.mem.arr z w = none
        rw [Pkg.den_body_arr_over ρ enc P' hP' _ _ _ _
          (OracleAdv.returns_of_mem_support_run _ _ _ _ hx')]
        exact hcf w
    · intro x hx
      simp [bad, Mem.flag_eq_false.2 hx]
  intro ζ
  refine (((h1 ζ).triangle (h2 ζ)).symm).mono fun Z => ?_
  simp [h3]

/-- **Soundness of `insertEvent` over imports.** A package and the package `insertEvent e c s p q`
returns realize each other over every keyed game `K` of the imports with bound the probability
that the run of the returned package over `K` logs the event `e`. -/
theorem insertEvent_sound_over {P P' : Pkg S Imp I} (e : S.EvName) (c : Exp S) (s : Option Site)
    (p q : Path) (h : insertEvent e c s p q P = some P') (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P.sysOver ρ enc K) (P'.sysOver ρ enc K)
      fun _ Z => prBad (P'.sysOver ρ enc K)
        (fun x => (P'.den ρ enc).skel.evBad (enc.ev e []) x.2.1) Z := by
  unfold insertEvent at h
  split at h
  · cases h
  · rename_i b₀ _
    split_ifs at h with hc
    cases h
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hq, hG⟩, hG'⟩ := hc
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hq
    exact insertEvent_core_over ρ enc P b₀ k q e c _ hk hG hG' K

end Sound

end CatCrypt.GameLang
