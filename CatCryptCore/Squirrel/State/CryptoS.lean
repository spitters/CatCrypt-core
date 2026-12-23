/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.Semantics
public import CatCryptCore.Squirrel.CryptoRule.Games.PRF
public import CatCryptCore.Squirrel.CryptoRule.SideRaw

/-!
# The `crypto` rule for protocols with cells

Bi-deduction (Baelde, Koutsos, Sauvage, CCS 2024) for the protocols with mutable cells of
`CatCrypt.Crypto.SquirrelLogic.State.Semantics`. A simulator has a simulator term for the
condition, the output and every update of an action instance. Its state is the history and the
store of the protocol: the values of the cells before an action are the slots of its simulator
terms, in the order of the enumeration `CellSig.refs`, so a cell read is a `slot` node and the
terms are those of `CatCrypt.Crypto.SquirrelLogic.CryptoRule.DTm`.

## Main results

* `CellSig.refs` — the cell references in a fixed order; `SimProtoS.cell` — the slot of a cell.
* `SimProtoS` — a simulator with update terms; `SimProtoS.prog`, `SimProtoS.oprot` — one
  activation and the oracle protocol.
* `SimProtoS.DeducesS` — the simulator computes the protocol against one side, under an
  invariant and a map to game states; `SimProtoS.deduces_soundS` — its soundness, by
  `indist_simOProt` at the states of the protocol.
* `crypto_ruleS`, `crypto_rule_leftS` — the `crypto` rule for protocols with cells.
* `SimProtoS.deduces_of_projS` — the syntactic criterion against a side with one game state
  whose oracle computes its template at every call: the protocol terms of the simulator terms,
  with the cells as slots, are the terms of the protocol.
* `SimProtoS.updPost`, `SimProtoS.UpdPre`, `SimProtoS.stepPostS`, `SimProtoS.replayS`,
  `SimProtoS.StepPreS` — the game state after the calls of a step, the replayed state of a
  history, and the precondition of a step against a side with state.
* `SimProtoS.deduces_of_projS_replay_inv`, `SimProtoS.deduces_of_projS_replay` — the syntactic
  criterion against a side with state: every enabled step from a history of an invariant meets
  the precondition of the side from the replayed game state.
* `SimProtoS.toRaw`, `SimProtoS.prog_toRaw`, `SimProtoS.oprot_toRaw`,
  `SimProtoS.reduction_toRaw` — a simulator with cells over the raw form of its interface; with
  the raw queries decoded, its runs are the runs of the simulator.
* `Examples.twoCell` — a protocol with two cells, the first assigned a hash under the key
  `k[i₀]` and the second the old value of the first.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.PRPPRF CatCrypt.NonUniform
open scoped ENNReal

variable {N : NameSig} {F : FunSig N}

/-- The cell references of `C` in a fixed order: the order of the slots of a simulator. -/
noncomputable def CellSig.refs (C : CellSig) : List (CRef C) :=
  (Finset.univ : Finset (CRef C)).toList

/-- Every cell reference occurs in `C.refs`. -/
theorem CellSig.mem_refs (C : CellSig) (r : CRef C) : r ∈ C.refs := by
  simp [CellSig.refs]

/-- The cell references of `C.refs` are distinct. -/
theorem CellSig.nodup_refs (C : CellSig) : C.refs.Nodup :=
  Finset.nodup_toList _

/-- A simulator for the protocols with cells `C` over the actions `A`: the initial terms of the
cells, a simulator term for the condition, the output and each update of every action instance,
and the dependency relation. -/
structure SimProtoS (I : GameIface N F) (A : ActSig) (C : CellSig) where
  /-- Initial term of a cell. -/
  init : CRef C → STm N F Empty
  /-- Simulator term of the condition of an instance. -/
  cond : (a : A.Act) → A.Ix a → DTm I A
  /-- Simulator term of the output of an instance. -/
  out : (a : A.Act) → A.Ix a → DTm I A
  /-- Simulator term of the update of a cell at an instance. -/
  upd : (a : A.Act) → A.Ix a → CRef C → Option (DTm I A)
  /-- Dependencies: `(b, j)` precedes `(a, i)`. -/
  dep : (a : A.Act) → A.Ix a → (b : A.Act) → A.Ix b → Bool

namespace SimProtoS

variable {I : GameIface N F} {A : ActSig} {C : CellSig}

open Classical in
/-- The slot of the cell `r`: its position in `C.refs`. -/
noncomputable def cell (C : CellSig) (r : CRef C) : DTm I A := .slot (C.refs.idxOf r)

/-- The instance `(a, i)` is enabled after the history `h`. -/
def Enabled (D : SimProtoS I A C) (h : SqHist F A) (a : A.Act) (i : A.Ix a) : Prop :=
  (⟨a, i⟩ : (a : A.Act) × A.Ix a) ∉ h.map Entry.key ∧
    ∀ b j, D.dep a i b j = true → (⟨b, j⟩ : (a : A.Act) × A.Ix a) ∈ h.map Entry.key

/-- A simulator with the dependencies of a protocol enables the instances the protocol
enables. -/
theorem enabled_iff {D : SimProtoS I A C} {P : SqProtoS N F A C} (hdep : D.dep = P.dep)
    (h : SqHist F A) (a : A.Act) (i : A.Ix a) : D.Enabled h a i ↔ P.Enabled h a i := by
  simp [Enabled, SqProtoS.Enabled, hdep]

/-- The value of the cell `r` in the store `w` at the valuation `ν`. -/
noncomputable def cellVal (D : SimProtoS I A C) (ν : NameVal N) (w : SqStore F C)
    (r : CRef C) : SqMsg F :=
  (w r).getD ((D.init r).eval ν .empty Empty.elim)

/-- The slots of the simulator terms at the store `w`: the cell values in the order of
`C.refs`. -/
noncomputable def env (D : SimProtoS I A C) (ν : NameVal N) (w : SqStore F C) :
    List (SqMsg F) :=
  C.refs.map (D.cellVal ν w)

open Classical in
/-- The programs of the updates of the instance of `e` at the cells `rs`, from the store `w'`;
every update term reads the slots `env` of the store before the action. -/
noncomputable def updProg (D : SimProtoS I A C) (ν : NameVal N) (h : SqHist F A) (e : SqEv F A)
    (env : List (SqMsg F)) : List (CRef C) → SqStore F C → OracleAdv I.Q I.A (SqStore F C)
  | [], w' => .ret w'
  | r :: rs, w' => match D.upd e.act e.ix r with
    | some d => (d.sim ν h e.inp env).bind fun v =>
        updProg D ν h e env rs (Function.update w' r (some v))
    | none => updProg D ν h e env rs w'

open Classical in
/-- One activation of the simulator at its valuation `ν`: the oracle form of
`SqProtoS.stepKS`. It runs the program of the condition and, when `exec` holds, the programs of
the output and of the updates. -/
noncomputable def prog (D : SimProtoS I A C) (ν : NameVal N) (t : SqHist F A × SqStore F C)
    (e : SqEv F A) : OracleAdv I.Q I.A ((SqHist F A × SqStore F C) × SqOut F) :=
  if D.Enabled t.1 e.act e.ix then
    ((D.cond e.act e.ix).sim ν t.1 e.inp (D.env ν t.2)).bind fun c =>
      if histExec t.1 && c.isTrue then
        ((D.out e.act e.ix).sim ν t.1 e.inp (D.env ν t.2)).bind fun o =>
          (D.updProg ν t.1 e (D.env ν t.2) C.refs t.2).bind fun w' =>
            .ret ((⟨e.act, e.ix, e.inp, true, o⟩ :: t.1, w'), (true, o))
      else .ret ((⟨e.act, e.ix, e.inp, false, .empty⟩ :: t.1, t.2), (false, .empty))
  else .ret (t, (false, .empty))

/-- The oracle protocol of the simulator: it draws its valuation at the first activation and
runs `prog` at every activation, from the empty history and store. -/
noncomputable def oprot (D : SimProtoS I A C) :
    OProt (Option (NameVal N) × (SqHist F A × SqStore F C)) (SqEv F A) (SqOut F) I.Q I.A :=
  simOProt ([], fun _ => none) D.prog

variable (S : EquivSide I)

/-- **Bi-deduction for protocols with cells, one side.** `D` computes the protocol `P` against
the side `S` under the invariant `Inv` and the map `σ` to game states: its program does not
read the names the side owns, the invariant holds initially with `σ` at the initial game state,
it is preserved by the steps of `P`, and every activation run against the side's game from `σ`
returns the step of `P` and moves the game to `σ` of the new state. -/
structure DeducesS (D : SimProtoS I A C) (P : SqProtoS N F A C)
    (Inv : NameVal N → SqHist F A × SqStore F C → Prop)
    (σ : NameVal N → SqHist F A × SqStore F C → S.game.State) : Prop where
  /-- The program does not read the side's key. -/
  loc : ∀ ν κ t e, D.prog (S.lens.set ν κ) t e = D.prog ν t e
  /-- The invariant and the game state at the start. -/
  init : ∀ ν, Inv ν ([], fun _ => none) ∧ σ ν ([], fun _ => none) = S.game.init
  /-- The invariant is preserved by the steps of the protocol. -/
  pres : ∀ ν t e, Inv ν t → Inv ν (P.stepKS ν t e).1
  /-- Every activation computes the step of the protocol. -/
  run : ∀ ν t e, Inv ν t →
    OracleAdv.run (S.game.oracle (S.lens.get ν)) (D.prog ν t e) (σ ν t) =
      PMF.pure (P.stepKS ν t e, σ ν (P.stepKS ν t e).1)

/-- **Soundness of bi-deduction for protocols with cells, one side.** If `D` deduces `P`
against the side `S`, the system of `P` and the system of the oracle protocol of `D` over the
side's game have equal views. -/
theorem deduces_soundS (D : SimProtoS I A C) (P : SqProtoS N F A C)
    {Inv : NameVal N → SqHist F A × SqStore F C → Prop}
    {σ : NameVal N → SqHist F A × SqStore F C → S.game.State} (hD : D.DeducesS S P Inv σ) :
    Indist P.sysS (D.oprot.sys S.game) fun _ _ => 0 := by
  let K : KeyedSys (NameVal N) (SqHist F A × SqStore F C) (SqEv F A) (SqOut F) :=
    { init := ([], fun _ => none)
      step := fun ν t e => SPComp.pure (P.stepKS ν t e)
      step₀ := fun t _ => SPComp.pure (t, (false, .empty))
      uses := fun _ _ => true }
  intro ζ
  rw [show (view P.sysS : Strat ζ (SqEv F A) (SqOut F) → SPComp ζ) =
      view (K.lazy (nameDist N)) from funext fun Z => by
    rw [P.view_sysS, KeyedSys.view_lazy _ _ (fun _ _ _ hu => by simp [K] at hu), nameDist,
      ofPMF_uniformFintype, sampleFrom_uniform]
    exact congrArg (SPComp.bind _) (funext fun ν => P.view_keyedS_stepSys ν Z)]
  exact indist_simOProt S K P.stepKS (fun _ _ _ => rfl) (fun _ _ => rfl) D.prog hD.loc σ Inv
    hD.init hD.pres hD.run ζ

/-! ## The syntactic criterion -/

open Classical in
/-- The store after the updates of the instance of `e` at the cells `rs` against the side `S`:
every assigned cell takes the value of its update term. -/
noncomputable def updVal (D : SimProtoS I A C) (ν : NameVal N) (h : SqHist F A) (e : SqEv F A)
    (env : List (SqMsg F)) : List (CRef C) → SqStore F C → SqStore F C
  | [], w' => w'
  | r :: rs, w' => match D.upd e.act e.ix r with
    | some d => updVal D ν h e env rs (Function.update w' r (some (d.val S ν h e.inp env)))
    | none => updVal D ν h e env rs w'

/-- Against a side with one game state whose oracle computes its template at every call, the
programs of the updates return `updVal`. -/
theorem run_updProg [Subsingleton S.game.State] (hS : ∀ k s o ix args, S.pre k s o ix args)
    (D : SimProtoS I A C) (ν : NameVal N) (h : SqHist F A) (e : SqEv F A)
    (env : List (SqMsg F)) :
    ∀ (rs : List (CRef C)) (w' : SqStore F C) (s : S.game.State),
      OracleAdv.run (S.game.oracle (S.lens.get ν)) (D.updProg ν h e env rs w') s =
        PMF.pure (D.updVal S ν h e env rs w', s)
  | [], w', s => by simp [updProg, updVal]
  | r :: rs, w', s => by
    unfold updProg updVal
    cases D.upd e.act e.ix r with
    | none => exact run_updProg hS D ν h e env rs w' s
    | some d =>
      simp only [OracleAdv.run_bind, DTm.run_sim S ν h e.inp d env s
        (DTm.pre_of_forall S hS ν h e.inp d env s), PMF.pure_bind]
      rw [Subsingleton.elim (d.post S ν h e.inp env s) s]
      exact run_updProg hS D ν h e env rs _ s

open Classical in
/-- The value of a cell after `updVal` at distinct cells `rs`: its update value when it is
among `rs` and assigned, its value before otherwise. -/
theorem updVal_apply (D : SimProtoS I A C) (ν : NameVal N) (h : SqHist F A) (e : SqEv F A)
    (env : List (SqMsg F)) :
    ∀ (rs : List (CRef C)) (w' : SqStore F C) (r : CRef C), rs.Nodup →
      D.updVal S ν h e env rs w' r =
        if r ∈ rs then (match D.upd e.act e.ix r with
          | some d => some (d.val S ν h e.inp env)
          | none => w' r)
        else w' r
  | [], w', r, _ => by simp [updVal]
  | r' :: rs, w', r, hnd => by
    obtain ⟨hr', hnd'⟩ := List.nodup_cons.mp hnd
    unfold updVal
    cases hu : D.upd e.act e.ix r' with
    | none =>
      dsimp only
      rw [updVal_apply D ν h e env rs w' r hnd']
      by_cases hrr : r = r'
      · subst hrr
        simp [hr', hu]
      · simp [hrr]
    | some d =>
      dsimp only
      rw [updVal_apply D ν h e env rs _ r hnd']
      by_cases hrr : r = r'
      · subst hrr
        simp [hr', hu]
      · simp [hrr]

/-- The program of the updates does not read the side's key when no update term samples a name
the side owns. -/
theorem updProg_set (D : SimProtoS I A C) (ν : NameVal N) (κ : S.game.Key) (h : SqHist F A)
    (e : SqEv F A) (env : List (SqMsg F))
    (hn : ∀ r d, D.upd e.act e.ix r = some d → d.SimNames S) :
    ∀ (rs : List (CRef C)) (w' : SqStore F C),
      D.updProg (S.lens.set ν κ) h e env rs w' = D.updProg ν h e env rs w'
  | [], _ => rfl
  | r :: rs, w' => by
    unfold updProg
    cases hu : D.upd e.act e.ix r with
    | none => exact updProg_set D ν κ h e env hn rs w'
    | some d =>
      simp only [DTm.sim_set S ν κ h e.inp d (hn r d hu)]
      congr 1
      funext v
      exact updProg_set D ν κ h e env hn rs _

/-- **The syntactic criterion for protocols with cells.** Against a side with one game state
whose oracle computes its template at every call and whose templates do not read the input, a
simulator without `prev` nodes deduces `P` when it has the initial terms and the dependencies of
`P`, the protocol terms of its condition, output and update terms with the cells as slots are
those of `P`, it samples no name the side owns, and the initial terms read no such name. -/
theorem deduces_of_projS [Subsingleton S.game.State] (D : SimProtoS I A C)
    (P : SqProtoS N F A C) (hS : ∀ k s o ix args, S.pre k s o ix args)
    (hT : DTm.TmplInputFree S)
    (hfree : ∀ a i, (D.cond a i).PrevFree ∧ (D.out a i).PrevFree ∧
      ∀ r d, D.upd a i r = some d → d.PrevFree)
    (hinit : D.init = P.init)
    (hc : ∀ a i, (D.cond a i).proj S (C.refs.map STm.var) = P.cond a i)
    (ho : ∀ a i, (D.out a i).proj S (C.refs.map STm.var) = P.out a i)
    (hu : ∀ a i r, (D.upd a i r).map (fun d => d.proj S (C.refs.map STm.var)) = P.upd a i r)
    (hdep : D.dep = P.dep)
    (hnames : ∀ a i, (D.cond a i).SimNames S ∧ (D.out a i).SimNames S ∧
      ∀ r d, D.upd a i r = some d → d.SimNames S)
    (hinitN : ∀ r s j, (P.init r).occurs s j = true → S.lens.owns s j = false) :
    D.DeducesS S P (fun _ _ => True) fun _ _ => S.game.init := by
  have hcell : ∀ ν w, D.cellVal ν w = P.cellVal ν w := by
    intro ν w
    funext r
    simp [cellVal, SqProtoS.cellVal, hinit]
  have henv : ∀ ν (w : SqStore F C) inp,
      (C.refs.map STm.var).map (fun t => t.eval ν inp (P.cellVal ν w)) = D.env ν w := by
    intro ν w inp
    simp [env, hcell, Function.comp_def, STm.eval]
  have hval : ∀ ν h (w : SqStore F C) inp (d : DTm I A), d.PrevFree →
      (d.proj S (C.refs.map STm.var)).eval ν inp (P.cellVal ν w) =
        d.val S ν h inp (D.env ν w) := by
    intro ν h w inp d hd
    rw [DTm.eval_proj S hT ν h inp _ d hd, henv]
  have hupd : ∀ ν h (w : SqStore F C) (e : SqEv F A),
      D.updVal S ν h e (D.env ν w) C.refs w = P.updStore ν w e.act e.ix e.inp := by
    intro ν h w e
    funext r
    rw [updVal_apply S D ν h e _ C.refs w r C.nodup_refs]
    simp only [C.mem_refs r, ite_true]
    have := hu e.act e.ix r
    unfold SqProtoS.updStore
    cases hd : D.upd e.act e.ix r with
    | none =>
      rw [hd] at this
      simp only [Option.map_none] at this
      rw [← this]
    | some d =>
      rw [hd] at this
      simp only [Option.map_some] at this
      rw [← this]
      simp only
      rw [hval ν h w e.inp d ((hfree _ _).2.2 r d hd)]
  refine ⟨?_, fun _ => ⟨trivial, rfl⟩, fun _ _ _ _ => trivial, ?_⟩
  · intro ν κ t e
    have hc' : D.cellVal (S.lens.set ν κ) = D.cellVal ν := by
      funext w r
      simp only [cellVal, hinit]
      congr 1
      exact STm.eval_congr _ _ _ fun s j hj => S.lens.set_other ν κ s j (hinitN r s j hj)
    have he : D.env (S.lens.set ν κ) = D.env ν := by
      funext w
      simp [env, hc']
    unfold prog
    simp only [he, DTm.sim_set S ν κ t.1 e.inp _ (hnames _ _).1,
      DTm.sim_set S ν κ t.1 e.inp _ (hnames _ _).2.1,
      updProg_set S D ν κ t.1 e _ (hnames _ _).2.2]
  · intro ν t e _
    obtain ⟨h, w⟩ := t
    have hen : D.Enabled h e.act e.ix ↔ P.Enabled h e.act e.ix := enabled_iff hdep h _ _
    have hcv : P.condVal ν w e.act e.ix e.inp =
        ((D.cond e.act e.ix).val S ν h e.inp (D.env ν w)).isTrue := by
      rw [SqProtoS.condVal, ← hc, hval ν h w e.inp _ (hfree _ _).1]
    have hov : P.outVal ν w e.act e.ix e.inp = (D.out e.act e.ix).val S ν h e.inp (D.env ν w) := by
      rw [SqProtoS.outVal, ← ho, hval ν h w e.inp _ (hfree _ _).2.1]
    have hrun : ∀ (d : DTm I A) s, OracleAdv.run (S.game.oracle (S.lens.get ν))
        (d.sim ν h e.inp (D.env ν w)) s = PMF.pure (d.val S ν h e.inp (D.env ν w), s) := by
      intro d s
      rw [DTm.run_sim S ν h e.inp d _ s (DTm.pre_of_forall S hS ν h e.inp d _ s),
        Subsingleton.elim (d.post S ν h e.inp _ s) s]
    unfold prog SqProtoS.stepKS
    by_cases he : P.Enabled h e.act e.ix
    · simp only [hen.2 he, he, ite_true, OracleAdv.run_bind, hrun, PMF.pure_bind, hcv, hov]
      cases hx : (histExec h && ((D.cond e.act e.ix).val S ν h e.inp (D.env ν w)).isTrue)
      · simp
      · simp [OracleAdv.run_bind, hrun, run_updProg S hS, hupd]
    · simp [he, mt hen.1 he]

/-! ## The syntactic criterion against a side with state -/

open Classical in
/-- The game state after the calls of the update terms of the instance of `e` at the cells
`rs`, in order. -/
noncomputable def updPost (D : SimProtoS I A C) (ν : NameVal N) (h : SqHist F A) (e : SqEv F A)
    (env : List (SqMsg F)) : List (CRef C) → S.game.State → S.game.State
  | [], s => s
  | r :: rs, s => match D.upd e.act e.ix r with
    | some d => updPost D ν h e env rs (d.post S ν h e.inp env s)
    | none => updPost D ν h e env rs s

open Classical in
/-- The precondition of the update terms of the instance of `e` at the cells `rs`: every term
meets its precondition at the state the earlier terms reach. -/
def UpdPre (D : SimProtoS I A C) (ν : NameVal N) (h : SqHist F A) (e : SqEv F A)
    (env : List (SqMsg F)) : List (CRef C) → S.game.State → Prop
  | [], _ => True
  | r :: rs, s => match D.upd e.act e.ix r with
    | some d => d.Pre S ν h e.inp env s ∧ UpdPre D ν h e env rs (d.post S ν h e.inp env s)
    | none => UpdPre D ν h e env rs s

/-- Under `UpdPre`, the programs of the updates return `updVal` and move the game to
`updPost`. -/
theorem run_updProg_pre (D : SimProtoS I A C) (ν : NameVal N) (h : SqHist F A) (e : SqEv F A)
    (env : List (SqMsg F)) :
    ∀ (rs : List (CRef C)) (w' : SqStore F C) (s : S.game.State), D.UpdPre S ν h e env rs s →
      OracleAdv.run (S.game.oracle (S.lens.get ν)) (D.updProg ν h e env rs w') s =
        PMF.pure (D.updVal S ν h e env rs w', D.updPost S ν h e env rs s)
  | [], w', s, _ => by simp [updProg, updVal, updPost]
  | r :: rs, w', s, hp => by
    unfold updProg updVal updPost
    unfold UpdPre at hp
    cases hd : D.upd e.act e.ix r with
    | none =>
      rw [hd] at hp
      exact run_updProg_pre D ν h e env rs w' s hp
    | some d =>
      rw [hd] at hp
      simp only [OracleAdv.run_bind, DTm.run_sim S ν h e.inp d env s hp.1, PMF.pure_bind]
      exact run_updProg_pre D ν h e env rs _ _ hp.2

/-- The game state after one activation of the simulator against the side `S`, at the store
`w`: the calls of the condition and, when `exec` holds, of the output and the updates. -/
noncomputable def stepPostS (D : SimProtoS I A C) (ν : NameVal N) (h : SqHist F A)
    (w : SqStore F C) (e : SqEv F A) (s : S.game.State) : S.game.State :=
  if (histExec h && ((D.cond e.act e.ix).val S ν h e.inp (D.env ν w)).isTrue) = true then
    D.updPost S ν h e (D.env ν w) C.refs
      ((D.out e.act e.ix).post S ν h e.inp (D.env ν w)
        ((D.cond e.act e.ix).post S ν h e.inp (D.env ν w) s))
  else (D.cond e.act e.ix).post S ν h e.inp (D.env ν w) s

/-- The game state after the calls of a history, replayed through `stepPostS` at the stores
`store` of its prefixes. -/
noncomputable def replayS (D : SimProtoS I A C) (ν : NameVal N)
    (store : SqHist F A → SqStore F C) : SqHist F A → S.game.State
  | [] => S.game.init
  | x :: h => D.stepPostS S ν h (store h) ⟨x.act, x.ix, x.inp⟩ (D.replayS ν store h)

/-- The precondition of one activation at the store `w` from the game state `s`: the condition
meets its precondition and, when `exec` holds, the output and the updates meet theirs. -/
def StepPreS (D : SimProtoS I A C) (ν : NameVal N) (h : SqHist F A) (w : SqStore F C)
    (e : SqEv F A) (s : S.game.State) : Prop :=
  (D.cond e.act e.ix).Pre S ν h e.inp (D.env ν w) s ∧
    ((histExec h && ((D.cond e.act e.ix).val S ν h e.inp (D.env ν w)).isTrue) = true →
      (D.out e.act e.ix).Pre S ν h e.inp (D.env ν w)
          ((D.cond e.act e.ix).post S ν h e.inp (D.env ν w) s) ∧
        D.UpdPre S ν h e (D.env ν w) C.refs
          ((D.out e.act e.ix).post S ν h e.inp (D.env ν w)
            ((D.cond e.act e.ix).post S ν h e.inp (D.env ν w) s)))

/-- **The syntactic criterion against a side with state, under an invariant.** A simulator
without `prev` nodes deduces `P` against a side whose templates do not read the input when it has
the initial terms and the dependencies of `P`, the protocol terms of its condition, output and
update terms with the cells as slots are those of `P`, it samples no name the side owns, the
initial terms read no such name, and every enabled step from a history of the invariant `Inv` of
histories meets the precondition of the side from the replayed game state. The invariant of the
deduction is that the store is the store of the history and the history satisfies `Inv`; the
game state is the replayed state. -/
theorem deduces_of_projS_replay_inv (D : SimProtoS I A C) (P : SqProtoS N F A C)
    (hT : DTm.TmplInputFree S)
    (hfree : ∀ a i, (D.cond a i).PrevFree ∧ (D.out a i).PrevFree ∧
      ∀ r d, D.upd a i r = some d → d.PrevFree)
    (hinit : D.init = P.init)
    (hc : ∀ a i, (D.cond a i).proj S (C.refs.map STm.var) = P.cond a i)
    (ho : ∀ a i, (D.out a i).proj S (C.refs.map STm.var) = P.out a i)
    (hu : ∀ a i r, (D.upd a i r).map (fun d => d.proj S (C.refs.map STm.var)) = P.upd a i r)
    (hdep : D.dep = P.dep)
    (hnames : ∀ a i, (D.cond a i).SimNames S ∧ (D.out a i).SimNames S ∧
      ∀ r d, D.upd a i r = some d → d.SimNames S)
    (hinitN : ∀ r s j, (P.init r).occurs s j = true → S.lens.owns s j = false)
    (Inv : NameVal N → SqHist F A → Prop) (hInv : ∀ ν, Inv ν [])
    (hpres : ∀ ν h e, Inv ν h → Inv ν (P.stepKS ν (h, P.storeOf ν h) e).1.1)
    (hpre : ∀ ν h e, Inv ν h → P.Enabled h e.act e.ix →
      D.StepPreS S ν h (P.storeOf ν h) e (D.replayS S ν (P.storeOf ν) h)) :
    D.DeducesS S P (fun ν t => t.2 = P.storeOf ν t.1 ∧ Inv ν t.1)
      fun ν t => D.replayS S ν (P.storeOf ν) t.1 := by
  have hcell : ∀ ν w, D.cellVal ν w = P.cellVal ν w := by
    intro ν w
    funext r
    simp [cellVal, SqProtoS.cellVal, hinit]
  have henv : ∀ ν (w : SqStore F C) inp,
      (C.refs.map STm.var).map (fun t => t.eval ν inp (P.cellVal ν w)) = D.env ν w := by
    intro ν w inp
    simp [env, hcell, Function.comp_def, STm.eval]
  have hval : ∀ ν h (w : SqStore F C) inp (d : DTm I A), d.PrevFree →
      (d.proj S (C.refs.map STm.var)).eval ν inp (P.cellVal ν w) =
        d.val S ν h inp (D.env ν w) := by
    intro ν h w inp d hd
    rw [DTm.eval_proj S hT ν h inp _ d hd, henv]
  have hupd : ∀ ν h (w : SqStore F C) (e : SqEv F A),
      D.updVal S ν h e (D.env ν w) C.refs w = P.updStore ν w e.act e.ix e.inp := by
    intro ν h w e
    funext r
    rw [updVal_apply S D ν h e _ C.refs w r C.nodup_refs]
    simp only [C.mem_refs r, ite_true]
    have := hu e.act e.ix r
    unfold SqProtoS.updStore
    cases hd : D.upd e.act e.ix r with
    | none =>
      rw [hd] at this
      simp only [Option.map_none] at this
      rw [← this]
    | some d =>
      rw [hd] at this
      simp only [Option.map_some] at this
      rw [← this]
      simp only
      rw [hval ν h w e.inp d ((hfree _ _).2.2 r d hd)]
  refine ⟨?_, fun ν => ⟨⟨rfl, hInv ν⟩, rfl⟩, ?_, ?_⟩
  · intro ν κ t e
    have hc' : D.cellVal (S.lens.set ν κ) = D.cellVal ν := by
      funext w r
      simp only [cellVal, hinit]
      congr 1
      exact STm.eval_congr _ _ _ fun s j hj => S.lens.set_other ν κ s j (hinitN r s j hj)
    have he : D.env (S.lens.set ν κ) = D.env ν := by
      funext w
      simp [env, hc']
    unfold prog
    simp only [he, DTm.sim_set S ν κ t.1 e.inp _ (hnames _ _).1,
      DTm.sim_set S ν κ t.1 e.inp _ (hnames _ _).2.1,
      updProg_set S D ν κ t.1 e _ (hnames _ _).2.2]
  · rintro ν ⟨h, w⟩ e ⟨hw, hI⟩
    dsimp only at hw hI ⊢
    subst hw
    exact ⟨P.stepKS_storeOf ν h e, hpres ν h e hI⟩
  · rintro ν ⟨h, w⟩ e ⟨hw, hI⟩
    dsimp only at hw hI ⊢
    subst hw
    have hen : D.Enabled h e.act e.ix ↔ P.Enabled h e.act e.ix := enabled_iff hdep h _ _
    by_cases he : P.Enabled h e.act e.ix
    · obtain ⟨hpc, hpo⟩ := hpre ν h e hI he
      have hcv : P.condVal ν (P.storeOf ν h) e.act e.ix e.inp =
          ((D.cond e.act e.ix).val S ν h e.inp (D.env ν (P.storeOf ν h))).isTrue := by
        rw [SqProtoS.condVal, ← hc, hval ν h _ e.inp _ (hfree _ _).1]
      have hov : P.outVal ν (P.storeOf ν h) e.act e.ix e.inp =
          (D.out e.act e.ix).val S ν h e.inp (D.env ν (P.storeOf ν h)) := by
        rw [SqProtoS.outVal, ← ho, hval ν h _ e.inp _ (hfree _ _).2.1]
      unfold prog SqProtoS.stepKS
      simp only [hen.2 he, he, ite_true, OracleAdv.run_bind,
        DTm.run_sim S ν h e.inp _ _ _ hpc, PMF.pure_bind, hcv, hov]
      cases hx : (histExec h &&
          ((D.cond e.act e.ix).val S ν h e.inp (D.env ν (P.storeOf ν h))).isTrue)
      · simp [replayS, stepPostS, hx]
      · obtain ⟨hpo1, hpo2⟩ := hpo hx
        simp [OracleAdv.run_bind, DTm.run_sim S ν h e.inp _ _ _ hpo1,
          run_updProg_pre S D ν h e _ C.refs _ _ hpo2, hupd, replayS, stepPostS, hx]
    · simp [prog, SqProtoS.stepKS, he, mt hen.1 he]

/-- **The syntactic criterion against a side with state.** `deduces_of_projS_replay_inv` at the
invariant `True` of histories: every enabled step meets the precondition of the side from the
replayed game state. The invariant is that the store is the store of the history, and the game
state is the replayed state. -/
theorem deduces_of_projS_replay (D : SimProtoS I A C) (P : SqProtoS N F A C)
    (hT : DTm.TmplInputFree S)
    (hfree : ∀ a i, (D.cond a i).PrevFree ∧ (D.out a i).PrevFree ∧
      ∀ r d, D.upd a i r = some d → d.PrevFree)
    (hinit : D.init = P.init)
    (hc : ∀ a i, (D.cond a i).proj S (C.refs.map STm.var) = P.cond a i)
    (ho : ∀ a i, (D.out a i).proj S (C.refs.map STm.var) = P.out a i)
    (hu : ∀ a i r, (D.upd a i r).map (fun d => d.proj S (C.refs.map STm.var)) = P.upd a i r)
    (hdep : D.dep = P.dep)
    (hnames : ∀ a i, (D.cond a i).SimNames S ∧ (D.out a i).SimNames S ∧
      ∀ r d, D.upd a i r = some d → d.SimNames S)
    (hinitN : ∀ r s j, (P.init r).occurs s j = true → S.lens.owns s j = false)
    (hpre : ∀ ν h e, P.Enabled h e.act e.ix →
      D.StepPreS S ν h (P.storeOf ν h) e (D.replayS S ν (P.storeOf ν) h)) :
    D.DeducesS S P (fun ν t => t.2 = P.storeOf ν t.1)
      fun ν t => D.replayS S ν (P.storeOf ν) t.1 := by
  have h := D.deduces_of_projS_replay_inv S P hT hfree hinit hc ho hu hdep hnames hinitN
    (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ => trivial) fun ν h e _ => hpre ν h e
  exact ⟨h.loc, fun ν => ⟨(h.init ν).1.1, (h.init ν).2⟩,
    fun ν t e hI => (h.pres ν t e ⟨hI, trivial⟩).1, fun ν t e hI => h.run ν t e ⟨hI, trivial⟩⟩

end SimProtoS

open SimProtoS in
/-- **The `crypto` rule for protocols with cells.** If one simulator `D` deduces `P` against
the left side of the equivalence `E` and `Q` against its right side, then `P` and `Q` are
equivalent with bound at the environment `Z` the advantage of the reduction
`D.oprot.reduction Z` between the two sides. -/
theorem crypto_ruleS {A : ActSig} {C : CellSig} (E : GameEquiv N F) (P Q : SqProtoS N F A C)
    (D : SimProtoS E.I A C) {InvL InvR : NameVal N → SqHist F A × SqStore F C → Prop}
    {σL : NameVal N → SqHist F A × SqStore F C → E.L.game.State}
    {σR : NameVal N → SqHist F A × SqStore F C → E.R.game.State}
    (hL : D.DeducesS E.L P InvL σL) (hR : D.DeducesS E.R Q InvR σR) :
    Indist P.sysS Q.sysS fun _ Z => E.adv (D.oprot.reduction Z) :=
  Indist.ofEquiv E D.oprot (D.deduces_soundS E.L P hL) fun ζ =>
    (D.deduces_soundS E.R Q hR ζ).symm

open SimProtoS in
/-- **The left half of the `crypto` rule for protocols with cells.** If `D` deduces `P` against
the left side of `E`, then `P` realizes the system of `D` over the right game, with bound at `Z`
the advantage of `D.oprot.reduction Z`. -/
theorem crypto_rule_leftS {A : ActSig} {C : CellSig} (E : GameEquiv N F) (P : SqProtoS N F A C)
    (D : SimProtoS E.I A C) {Inv : NameVal N → SqHist F A × SqStore F C → Prop}
    {σ : NameVal N → SqHist F A × SqStore F C → E.L.game.State}
    (hL : D.DeducesS E.L P Inv σ) :
    Indist P.sysS (D.oprot.sys E.R.game) fun _ Z => E.adv (D.oprot.reduction Z) :=
  Indist.ofEquiv E D.oprot (D.deduces_soundS E.L P hL) fun _ => DistC.refl _

/-- The protocol term of the slot of the cell `r`, with the cells as slots, reads `r`. -/
theorem SimProtoS.proj_cell {I : GameIface N F} {A : ActSig} {C : CellSig} (S : EquivSide I)
    (r : CRef C) :
    (SimProtoS.cell (I := I) (A := A) C r).proj S (C.refs.map STm.var) = STm.var r := by
  simp [SimProtoS.cell, DTm.proj, List.getD_eq_getElem?_getD, List.getElem?_idxOf,
    CellSig.mem_refs]

/-! ## Simulators with cells over the raw interface -/

section Raw

variable (X : SqExt N F) {I : GameIface N F} {A : ActSig} {C : CellSig}

/-- **A simulator with cells over the raw form** of its interface: its initial terms and its
condition, output and update terms over the raw form. -/
def SimProtoS.toRaw (D : SimProtoS I A C) : SimProtoS (I.toRaw X) A C where
  init := D.init
  cond a i := (D.cond a i).toRaw X
  out a i := (D.out a i).toRaw X
  upd a i r := (D.upd a i r).map (DTm.toRaw X)
  dep := D.dep

namespace SimProtoS

variable (D : SimProtoS I A C)

/-- The update programs of the raw form, with the raw queries decoded, are the update programs
of `D`. -/
theorem updProg_toRaw (ν : NameVal N) (h : SqHist F A) (e : SqEv F A) (env : List (SqMsg F)) :
    ∀ (rs : List (CRef C)) (w' : SqStore F C),
      ((D.toRaw X).updProg ν h e env rs w').subst (I.rawImpl X) = D.updProg ν h e env rs w'
  | [], _ => rfl
  | r :: rs, w' => by
    unfold updProg
    cases hd : D.upd e.act e.ix r with
    | none =>
      have : (D.toRaw X).upd e.act e.ix r = none := by simp [toRaw, hd]
      rw [this]
      exact updProg_toRaw ν h e env rs w'
    | some d =>
      have : (D.toRaw X).upd e.act e.ix r = some (d.toRaw X) := by simp [toRaw, hd]
      rw [this]
      simp only [OracleAdv.subst_bind, DTm.sim_toRaw X ν h e.inp d env,
        updProg_toRaw ν h e env rs]

/-- The activation of the raw form, with the raw queries decoded, is the activation of `D`. -/
theorem prog_toRaw (ν : NameVal N) (t : SqHist F A × SqStore F C) (e : SqEv F A) :
    ((D.toRaw X).prog ν t e).subst (I.rawImpl X) = D.prog ν t e := by
  have hen : (D.toRaw X).Enabled t.1 e.act e.ix ↔ D.Enabled t.1 e.act e.ix := Iff.rfl
  unfold prog
  by_cases he : D.Enabled t.1 e.act e.ix
  · rw [ite_eq_left (hen.2 he), ite_eq_left he, OracleAdv.subst_bind,
      show (D.toRaw X).cond e.act e.ix = (D.cond e.act e.ix).toRaw X from rfl, DTm.sim_toRaw]
    congr 1
    funext c
    split
    · rw [OracleAdv.subst_bind,
        show (D.toRaw X).out e.act e.ix = (D.out e.act e.ix).toRaw X from rfl, DTm.sim_toRaw]
      congr 1
      funext o
      rw [OracleAdv.subst_bind, updProg_toRaw]
      rfl
    · rfl
  · rw [ite_eq_right fun h' => he (hen.1 h'), ite_eq_right he]
    rfl

/-- **The protocol of the raw form, with the raw queries decoded, is the protocol of `D`.** -/
theorem oprot_toRaw : (D.toRaw X).oprot.mapQA (I.rawDec X) (I.rawEnc X) = D.oprot := by
  have hstep : ∀ t e, ((D.toRaw X).oprot.mapQA (I.rawDec X) (I.rawEnc X)).step t e =
      D.oprot.step t e := by
    rintro ⟨_ | ν, t⟩ e
    · change OracleAdv.subst (I.rawImpl X) (.rand (nameDist N) fun ν =>
          ((D.toRaw X).prog ν t e).bind fun p => .ret ((some ν, p.1), p.2)) = _
      simp only [OracleAdv.subst_rand, OracleAdv.subst_bind, OracleAdv.subst_ret]
      refine (congrArg (OracleAdv.rand (nameDist N)) (funext fun ν => ?_)).trans rfl
      rw [prog_toRaw X D ν t e]
    · change OracleAdv.subst (I.rawImpl X) (((D.toRaw X).prog ν t e).bind
          fun p => .ret ((some ν, p.1), p.2)) = _
      simp only [OracleAdv.subst_bind, OracleAdv.subst_ret]
      rw [prog_toRaw X D ν t e]
      rfl
  change OProt.mk _ _ = OProt.mk D.oprot.init D.oprot.step
  exact congrArg _ (funext fun t => funext fun e => hstep t e)

/-- **The reduction against `D`** is the reduction against its raw form with the raw queries
decoded. -/
theorem reduction_toRaw {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) :
    D.oprot.reduction Z = ((D.toRaw X).oprot.reduction Z).subst (I.rawImpl X) := by
  rw [← oprot_toRaw X D, OProt.reduction_mapQA]
  rfl

end SimProtoS

end Raw

/-! ## Example: a protocol with two cells -/

namespace Examples

/-- Two cells without index. -/
abbrev twoCells : CellSig where
  Cell := Fin 2
  Idx _ := Unit

variable {A : ActSig}

/-- A protocol with two cells, both initially `false`: every action instance assigns to the
first cell the hash `h₀(input, k[i₀])` and to the second the old value of the first, and
outputs the old value of the second. -/
def twoCell (k : N.Sym) (h₀ : F.Hs) (i₀ : N.Idx k) : SqProtoS N F A twoCells where
  init _ := .bool false
  cond _ _ := .bool true
  out _ _ := .var ⟨1, ()⟩
  upd _ _ r := if r.1 = 0 then some (.hash h₀ .input (.name k i₀)) else some (.var ⟨0, ()⟩)
  dep _ _ _ _ := false

end Examples

end CatCrypt.Crypto.SquirrelLogic
