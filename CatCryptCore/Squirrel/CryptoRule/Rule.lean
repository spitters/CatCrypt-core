/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.Layer1
public import CatCryptCore.Squirrel.CryptoRule.DTm

/-!
# The `crypto` rule: bi-deduction with concrete bounds

A simulator for a protocol is a simulator term per action instance for its condition and one
for its output (`SimProto`). It deduces the protocol `P` against one side of a game
equivalence when, run against the side's game, every activation returns the step of `P`
(`SimProto.Deduces`). One simulator that deduces `P` against the left side and `Q` against the
right side gives `Indist P.sys Q.sys` with bound at the environment `Z` the advantage of the
reduction `D.oprot.reduction Z` between the two sides: the bi-deduction theorem of Baelde,
Koutsos and Sauvage (CCS 2024, Thm. 1) with a concrete, exact bound.

## Main results

* `SimProto`, `SimProto.prog`, `SimProto.oprot` — a simulator, its program for one activation
  (the oracle form of `SqProto.stepK`) and its oracle protocol.
* `SimProto.replay` — the game state after the calls of a history.
* `SimProto.Deduces S D P Inv` — `D` computes `P` against the side `S` under the invariant `Inv`.
* `SimProto.deduces_of_proj` — the syntactic criterion for simulators without `prev`: the
  protocol terms of the simulator on the side are the terms of `P`, and every call meets the
  side's precondition.
* `SimProto.deduces_sound` — `P` realizes the system of the simulator over the side's game.
* `crypto_rule`, `crypto_rule_left` — the rule on both sides, and its left half.
* `SimProto.isQueryBound_reduction` — the reduction asks at most `rounds * q` queries when every
  instance makes at most `q` calls.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform
open scoped ENNReal

variable {N : NameSig} {F : FunSig N}

/-- A simulator for the protocols over the actions `A`: a simulator term for the condition and
for the output of every action instance, and the dependency relation. -/
structure SimProto (I : GameIface N F) (A : ActSig) where
  /-- Simulator term of the condition of an instance. -/
  cond : (a : A.Act) → A.Ix a → DTm I A
  /-- Simulator term of the output of an instance. -/
  out : (a : A.Act) → A.Ix a → DTm I A
  /-- Dependencies: `(b, j)` precedes `(a, i)`. -/
  dep : (a : A.Act) → A.Ix a → (b : A.Act) → A.Ix b → Bool

namespace SimProto

variable {I : GameIface N F} {A : ActSig}

/-- The instance `(a, i)` is enabled after the history `h`: it has not been executed, and every
instance it depends on has. -/
def Enabled (D : SimProto I A) (h : SqHist F A) (a : A.Act) (i : A.Ix a) : Prop :=
  (⟨a, i⟩ : (a : A.Act) × A.Ix a) ∉ h.map Entry.key ∧
    ∀ b j, D.dep a i b j = true → (⟨b, j⟩ : (a : A.Act) × A.Ix a) ∈ h.map Entry.key

/-- A simulator with the dependencies of a protocol enables the instances the protocol
enables. -/
theorem enabled_iff {D : SimProto I A} {P : SqProto N F A} (hdep : D.dep = P.dep)
    (h : SqHist F A) (a : A.Act) (i : A.Ix a) : D.Enabled h a i ↔ P.Enabled h a i := by
  simp [Enabled, SqProto.Enabled, hdep]

open Classical in
/-- One activation of the simulator at its valuation `ν`: the oracle form of `SqProto.stepK`.
It runs the program of the condition and, when `exec` holds, the program of the output. -/
noncomputable def prog (D : SimProto I A) (ν : NameVal N) (h : SqHist F A) (e : SqEv F A) :
    OracleAdv I.Q I.A (SqHist F A × SqOut F) :=
  if D.Enabled h e.act e.ix then
    ((D.cond e.act e.ix).sim ν h e.inp []).bind fun c =>
      if histExec h && c.isTrue then
        ((D.out e.act e.ix).sim ν h e.inp []).bind fun o =>
          .ret (⟨e.act, e.ix, e.inp, true, o⟩ :: h, (true, o))
      else .ret (⟨e.act, e.ix, e.inp, false, .empty⟩ :: h, (false, .empty))
  else .ret (h, (false, .empty))

/-- The oracle protocol of the simulator: it draws its valuation at the first activation and
runs `prog` at every activation. -/
noncomputable def oprot (D : SimProto I A) :
    OProt (Option (NameVal N) × SqHist F A) (SqEv F A) (SqOut F) I.Q I.A :=
  simOProt [] D.prog

variable (S : EquivSide I)

/-- The game state after one activation of the simulator against the side `S`. -/
noncomputable def stepPost (D : SimProto I A) (ν : NameVal N) (h : SqHist F A) (e : SqEv F A)
    (s : S.game.State) : S.game.State :=
  if (histExec h && ((D.cond e.act e.ix).val S ν h e.inp []).isTrue) = true then
    (D.out e.act e.ix).post S ν h e.inp [] ((D.cond e.act e.ix).post S ν h e.inp [] s)
  else (D.cond e.act e.ix).post S ν h e.inp [] s

/-- The game state after the calls of a history, replayed through `stepPost`. -/
noncomputable def replay (D : SimProto I A) (ν : NameVal N) : SqHist F A → S.game.State
  | [] => S.game.init
  | x :: h => D.stepPost S ν h ⟨x.act, x.ix, x.inp⟩ (D.replay ν h)

/-- The precondition of one activation against the side `S`, from the replayed state. -/
def StepPre (D : SimProto I A) (ν : NameVal N) (h : SqHist F A) (e : SqEv F A) : Prop :=
  (D.cond e.act e.ix).Pre S ν h e.inp [] (D.replay S ν h) ∧
    ((histExec h && ((D.cond e.act e.ix).val S ν h e.inp []).isTrue) = true →
      (D.out e.act e.ix).Pre S ν h e.inp []
        ((D.cond e.act e.ix).post S ν h e.inp [] (D.replay S ν h)))

/-- **Bi-deduction, one side.** `D` computes the protocol `P` against the side `S` under the
invariant `Inv` of valuations and histories: the semantic judgment of CCS 2024, Def. 7. -/
structure Deduces (D : SimProto I A) (P : SqProto N F A)
    (Inv : NameVal N → SqHist F A → Prop) : Prop where
  /-- The simulator has the dependencies of the protocol. -/
  dep : D.dep = P.dep
  /-- The simulator samples no name the side owns. -/
  names : ∀ a i, (D.cond a i).SimNames S ∧ (D.out a i).SimNames S
  /-- The invariant holds initially. -/
  init : ∀ ν, Inv ν []
  /-- The invariant is preserved by the steps of the protocol. -/
  pres : ∀ ν h e, Inv ν h → Inv ν (P.stepK ν h e).1
  /-- Every enabled activation, run against the side's game from the replayed state, returns
  the step of the protocol and moves the game to the replayed state of the new history. -/
  run : ∀ ν h e, Inv ν h → P.Enabled h e.act e.ix →
    OracleAdv.run (S.game.oracle (S.lens.get ν)) (D.prog ν h e) (D.replay S ν h) =
      PMF.pure (P.stepK ν h e, D.replay S ν (P.stepK ν h e).1)

/-- **The syntactic criterion.** A simulator without `prev` nodes deduces `P` against the side
`S` when its protocol terms on `S` are the terms of `P`, the templates of `S` do not read the
input, it samples no name `S` owns, and under the invariant every enabled activation meets the
precondition of `S`. -/
theorem deduces_of_proj (D : SimProto I A) (P : SqProto N F A)
    (Inv : NameVal N → SqHist F A → Prop) (hS : DTm.TmplInputFree S)
    (hfree : ∀ a i, (D.cond a i).PrevFree ∧ (D.out a i).PrevFree)
    (hc : ∀ a i, (D.cond a i).proj S [] = P.cond a i)
    (ho : ∀ a i, (D.out a i).proj S [] = P.out a i)
    (hdep : D.dep = P.dep) (hnames : ∀ a i, (D.cond a i).SimNames S ∧ (D.out a i).SimNames S)
    (hinit : ∀ ν, Inv ν []) (hpres : ∀ ν h e, Inv ν h → Inv ν (P.stepK ν h e).1)
    (hpre : ∀ ν h e, Inv ν h → P.Enabled h e.act e.ix → D.StepPre S ν h e) :
    D.Deduces S P Inv := by
  refine ⟨hdep, hnames, hinit, hpres, ?_⟩
  intro ν h e hI hen
  have hen' : D.Enabled h e.act e.ix := (enabled_iff hdep h _ _).2 hen
  obtain ⟨hpc, hpo⟩ := hpre ν h e hI hen
  have hcv : P.condVal ν e.act e.ix e.inp =
      ((D.cond e.act e.ix).val S ν h e.inp []).isTrue := by
    rw [SqProto.condVal, ← hc, DTm.eval_proj S hS ν h e.inp Empty.elim _ (hfree _ _).1 []]
    rfl
  have hov : P.outVal ν e.act e.ix e.inp = (D.out e.act e.ix).val S ν h e.inp [] := by
    rw [SqProto.outVal, ← ho, DTm.eval_proj S hS ν h e.inp Empty.elim _ (hfree _ _).2 []]
    rfl
  simp only [prog, SqProto.stepK, hen, hen', ite_true, OracleAdv.run_bind,
    DTm.run_sim S ν h e.inp _ [] _ hpc, PMF.pure_bind, hcv, hov]
  cases hx : (histExec h && ((D.cond e.act e.ix).val S ν h e.inp []).isTrue)
  · simp [replay, stepPost, hx]
  · simp [OracleAdv.run_bind, DTm.run_sim S ν h e.inp _ [] _ (hpo hx), replay, stepPost, hx]

/-- The program of a simulator that samples no name the side owns does not read the side's
key. -/
theorem prog_set (D : SimProto I A)
    (hnames : ∀ a i, (D.cond a i).SimNames S ∧ (D.out a i).SimNames S) (ν : NameVal N)
    (κ : S.game.Key) (h : SqHist F A) (e : SqEv F A) :
    D.prog (S.lens.set ν κ) h e = D.prog ν h e := by
  simp only [prog, DTm.sim_set S ν κ h e.inp _ (hnames _ _).1,
    DTm.sim_set S ν κ h e.inp _ (hnames _ _).2]

/-- **Soundness of bi-deduction, one side.** If `D` deduces `P` against the side `S`, the
system of `P` and the system of the oracle protocol of `D` over the side's game have equal
views. -/
theorem deduces_sound (D : SimProto I A) (P : SqProto N F A)
    {Inv : NameVal N → SqHist F A → Prop} (hD : D.Deduces S P Inv) :
    Indist P.sys (D.oprot.sys S.game) fun _ _ => 0 := by
  intro ζ
  rw [show (view P.sys : Strat ζ (SqEv F A) (SqOut F) → SPComp ζ) =
      view (P.keyed.lazy (nameDist N)) from funext fun Z => by
    rw [P.view_sys, KeyedSys.view_lazy _ _ (fun _ _ _ hu => by simp [SqProto.keyed] at hu),
      nameDist, CatCrypt.NonUniform.ofPMF_uniformFintype, CatCrypt.NonUniform.sampleFrom_uniform]]
  refine indist_simOProt S P.keyed P.stepK (fun _ _ _ => rfl) (fun _ _ => rfl) D.prog
    (fun ν κ h e => D.prog_set S hD.names ν κ h e) (D.replay S) Inv
    (fun ν => ⟨hD.init ν, rfl⟩) hD.pres ?_ ζ
  intro ν h e hI
  by_cases hen : P.Enabled h e.act e.ix
  · exact hD.run ν h e hI hen
  · have hen' : ¬ D.Enabled h e.act e.ix := fun h' => hen ((enabled_iff hD.dep h _ _).1 h')
    simp [prog, SqProto.stepK, hen, hen']

/-- The program of one activation asks at most `q` queries when every condition and output
term makes at most `q` calls together. -/
theorem isQueryBound_prog (D : SimProto I A) (q : ℕ)
    (hq : ∀ a i, (D.cond a i).calls + (D.out a i).calls ≤ q) (ν : NameVal N) (h : SqHist F A)
    (e : SqEv F A) : (D.prog ν h e).IsQueryBound q := by
  unfold prog
  split
  · refine (OracleAdv.isQueryBound_bind (DTm.isQueryBound_sim ν h e.inp _ []) fun c => ?_).mono
      (hq e.act e.ix)
    split
    · exact DTm.isQueryBound_bind_ret _ (DTm.isQueryBound_sim ν h e.inp _ [])
    · trivial
  · trivial

/-- **Queries of the reduction.** If every action instance makes at most `q` calls, the
reduction of an environment against the simulator asks at most `rounds * q` queries. -/
theorem isQueryBound_reduction (D : SimProto I A) (q : ℕ)
    (hq : ∀ a i, (D.cond a i).calls + (D.out a i).calls ≤ q) {ζ : Type}
    (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    (D.oprot.reduction Z).IsQueryBound (Z.input.rounds * q) := by
  refine OProt.isQueryBound_reduce _ Z.input Z.dist ?_ _ _ _ _
  rintro ⟨_ | ν, h⟩ e
  · exact fun ν => DTm.isQueryBound_bind_ret _ (D.isQueryBound_prog q hq ν h e)
  · exact DTm.isQueryBound_bind_ret _ (D.isQueryBound_prog q hq ν h e)

end SimProto

open SimProto in
/-- **The `crypto` rule (bi-deduction, concrete).** If one simulator `D` deduces `P` against
the left side of the equivalence `E` and `Q` against its right side, then `P` and `Q` are
equivalent with bound at the environment `Z` the advantage of the reduction
`D.oprot.reduction Z` between the two sides. -/
theorem crypto_rule {A : ActSig} (E : GameEquiv N F) (P Q : SqProto N F A) (D : SimProto E.I A)
    {InvL InvR : NameVal N → SqHist F A → Prop}
    (hL : D.Deduces E.L P InvL) (hR : D.Deduces E.R Q InvR) :
    Indist P.sys Q.sys fun _ Z => E.adv (D.oprot.reduction Z) :=
  Indist.ofEquiv E D.oprot (D.deduces_sound E.L P hL) fun ζ =>
    (D.deduces_sound E.R Q hR ζ).symm

open SimProto in
/-- **The left half of the `crypto` rule.** If `D` deduces `P` against the left side of `E`,
then `P` realizes the system of `D` over the right game, with bound at `Z` the advantage of
`D.oprot.reduction Z`. -/
theorem crypto_rule_left {A : ActSig} (E : GameEquiv N F) (P : SqProto N F A)
    (D : SimProto E.I A) {Inv : NameVal N → SqHist F A → Prop} (hL : D.Deduces E.L P Inv) :
    Indist P.sys (D.oprot.sys E.R.game) fun _ Z => E.adv (D.oprot.reduction Z) :=
  Indist.ofEquiv E D.oprot (D.deduces_sound E.L P hL) fun _ => DistC.refl _

end CatCrypt.Crypto.SquirrelLogic
