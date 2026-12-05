/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.ITreeSemPasses
public import CatCryptCore.GameLang.Pass.Inline

/-!
# Packages with imports and the `inline` pass through the interaction-tree semantics

The trees of packages (`GameLang/ITreeSem.lean`) emit the calls of imported operations as
effects. Over a keyed game `K` of the imports with the key `k`, the handler of an effect
(`opRunK`) runs the memory handler `memH` against the oracle of `K` with the key `k`, and the
handler state is a handler state of the memory and a state of `K`. `SegRunK` is the big-step run
of an activation segment against this handler; it is functional (`SegRunK.unique`), and at the
empty import signature it is `SegRun` with the state of `K` unchanged (`opRunK_empty`,
`SegRun.toK`, `SegRunK.eq_map_of_segRun`). The activations of a tree over `K` with the key `k`
(`TreeActK`) form a keyed system (`treeKSys`) whose key is drawn from the key distribution of
`K` at the first activation (`treeSysOver`).

The activation of the tree of a package at a waiting seed is the image of `Pkg.actDistK`, the
run of the call program of the instance against the oracle of `K` (`Pkg.treeActK_idle`). The
protocol of the context of a package over `K` steps as `Pkg.actDistK` (`Pkg.run_protStep`), so
the package over `K` and the system of its tree over `K` realize each other at distance `0`
(`Pkg.realizes_treeSysOver`, adequacy).

The inlined package over `K` and the package over `K` seen through the stateless import of `f`
have coupled activations (`Pkg.actDistK_inline`): the call program of the inlined package is the
call program of the package with the program of the import substituted for the queries
(`Pkg.run_callProg_inline`), and substitution is a run against the oracle seen through the
import (`OracleAdv.run_subst`). With adequacy of both packages this gives the statements of
`inline_sound_over` and `inline_sound` through the trees (`inline_sound_over_of_tree`,
`inline_sound_of_tree`).

## Main definitions

* `opRunK`, `SegRunK`, `TreeActK`, `treeKSys`, `treeSysOver` — the handler of one effect over a
  keyed game, the run of an activation segment, the activation of a tree, and the system of a
  tree over a keyed game.
* `Pkg.actDistK`, `Pkg.seedOver`, `Pkg.treeSysOver` — the activation of a package over a keyed
  game, the seed of a configuration of its protocol, and the system of its tree.

## Main results

* `SegRunK.unique`, `TreeActK.unique` — functionality.
* `opRunK_empty`, `SegRun.toK`, `SegRunK.eq_map_of_segRun` — agreement with `opRun` and `SegRun`
  at the empty import signature.
* `Pkg.segRunK_run`, `Pkg.treeActK_idle` — segments of pending programs, and activations at
  waiting seeds.
* `KeyedSys.realizes_lazy_of_stepMap` — state maps of keyed systems commuting with keyed steps.
* `Pkg.run_protStep`, `Pkg.realizes_treeSysOver` — adequacy over a keyed game.
* `Pkg.actDistK_inline`, `Pkg.realizes_treeSysOver_inline`, `inline_sound_over_of_tree`,
  `inline_sound_of_tree` — the `inline` pass through the trees.

## References

* Xia, Zakowski, He, Hur, Malecha, Pierce, Zdancewic, *Interaction Trees*, POPL 2020.
* Plotkin, Pretnar, *Handlers of algebraic effects*, ESOP 2009.
* Blanchet, *A computationally sound mechanized prover for security protocols* (CryptoVerif).

Search words: interaction tree, imports, keyed game, oracle, effect handler, activation segment,
adequacy, inlining, substitution of programs for queries, game pass.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Activation segments over a keyed game -/

section Seg

variable (ρ : ParamVal) (K : KeyedGame Imp.Q Imp.A)

/-- The run of one effect against the memory handler and the oracle of the keyed game `K` with
the key `k`, from the handler state `h` and the state `σ` of `K`. -/
noncomputable def opRunK (k : K.Key) (op : CvOp S Imp) (h : HSt S) (σ : K.State) :
    PMF ((op.Res × HSt S) × K.State) :=
  OracleAdv.run (K.oracle k) (memH ρ op h) σ

/-- **The run of an activation segment over a keyed game.** `SegRunK ρ K k t h σ D`: the segment
of `t` up to its next `send` node, run from the handler state `h` and the state `σ` of `K`, gives
the distribution `D` over the output of the `send` node, the tree after it, the final handler
state and the final state of `K`. An effect is run by `opRunK`, a guard is tested against the
memory, and a silent step is skipped. -/
inductive SegRunK (k : K.Key) :
    PkgTree S Imp I → HSt S → K.State →
      PMF (((CvOut I × PkgTree S Imp I) × HSt S) × K.State) → Prop
  /-- A `send` node ends the segment. -/
  | send {t : PkgTree S Imp I} {o : CvOut I} {c : Unit → PkgTree S Imp I} (h : HSt S)
      (σ : K.State) (ht : ITree.shape' t = ⟨.query (.inr (.send o)), c⟩) :
      SegRunK k t h σ (PMF.pure (((o, c ()), h), σ))
  /-- An effect is run, and the segment continues at each of its outcomes. -/
  | op {t : PkgTree S Imp I} {op : CvOp S Imp} {c : op.Res → PkgTree S Imp I} (h : HSt S)
      (σ : K.State)
      {D : op.Res → HSt S → K.State → PMF (((CvOut I × PkgTree S Imp I) × HSt S) × K.State)}
      (ht : ITree.shape' t = ⟨.query (.inl op), c⟩)
      (hk : ∀ x ∈ (opRunK ρ K k op h σ).support,
        SegRunK k (c x.1.1) x.1.2 x.2 (D x.1.1 x.1.2 x.2)) :
      SegRunK k t h σ ((opRunK ρ K k op h σ).bind fun x => D x.1.1 x.1.2 x.2)
  /-- A guard is tested against the memory with the arguments written. -/
  | guard {t : PkgTree S Imp I} {xs : List Var} {ι : IdxEnv} {bs : List (Var × Val S)}
      {g : List (Exp S)} {c : Bool → PkgTree S Imp I} (h : HSt S) (σ : K.State)
      {D : PMF (((CvOut I × PkgTree S Imp I) × HSt S) × K.State)}
      (ht : ITree.shape' t = ⟨.query (.inr (.guard xs ι bs g)), c⟩)
      (hk : SegRunK k (c (((h.1.erase xs).write ι.vals bs).guardHolds ι g)) h σ D) :
      SegRunK k t h σ D
  /-- A silent step is skipped. -/
  | tau {t : PkgTree S Imp I} {c : PUnit → PkgTree S Imp I} (h : HSt S) (σ : K.State)
      {D : PMF (((CvOut I × PkgTree S Imp I) × HSt S) × K.State)}
      (ht : ITree.shape' t = ⟨.step, c⟩) (hk : SegRunK k (c PUnit.unit) h σ D) :
      SegRunK k t h σ D

variable {ρ K}

/-- **Segment runs over a keyed game are functional.** -/
theorem SegRunK.unique {k : K.Key} {t : PkgTree S Imp I} {h : HSt S} {σ : K.State}
    {D D' : PMF (((CvOut I × PkgTree S Imp I) × HSt S) × K.State)}
    (h₁ : SegRunK ρ K k t h σ D) (h₂ : SegRunK ρ K k t h σ D') : D = D' := by
  induction h₁ generalizing D' with
  | send h σ ht =>
    cases h₂ <;> obtain ⟨⟨⟩, ⟨⟩⟩ := Sigma.mk.inj_iff.mp (ht.symm.trans ‹ITree.shape' _ = _›)
    rfl
  | op h σ ht hk ih =>
    cases h₂ <;> obtain ⟨⟨⟩, ⟨⟩⟩ := Sigma.mk.inj_iff.mp (ht.symm.trans ‹ITree.shape' _ = _›)
    rename_i hk'
    exact PMF.bind_congr_support _ _ _ fun x hx => ih x hx (hk' x hx)
  | guard h σ ht hk ih | tau h σ ht hk ih =>
    cases h₂ <;> obtain ⟨⟨⟩, ⟨⟩⟩ := Sigma.mk.inj_iff.mp (ht.symm.trans ‹ITree.shape' _ = _›)
    exact ih ‹_›

/-- An effect appends its events to the events of the handler state, over a keyed game. -/
theorem opRunK_evs {k : K.Key} {op : CvOp S Imp} {h : HSt S} {σ : K.State}
    {x : (op.Res × HSt S) × K.State} (hx : x ∈ (opRunK ρ K k op h σ).support) :
    x.1.2.2 = h.2 ++ op.evs := by
  cases op <;>
    simp_all only [opRunK, memH, OracleAdv.run, PMF.support_bind, PMF.support_pure,
      PMF.mem_support_iff, ne_eq, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
      CvOp.evs, List.append_nil] <;>
    grind

end Seg

/-! ## Agreement with `SegRun` at the empty import signature -/

section Empty

variable {ρ : ParamVal}

/-- A run against an oracle without queries is the run against `noOracle`, with the oracle state
unchanged. -/
theorem OracleAdv.run_of_empty {σ α : Type} (O : σ → Empty → PMF (Empty × σ))
    (A : OracleAdv Empty Empty α) (s : σ) :
    OracleAdv.run O A s = (OracleAdv.run (noOracle Unit) A ()).map fun x => (x.1, s) := by
  induction A with
  | ret a => simp [PMF.pure_map]
  | rand p k ih => simp only [OracleAdv.run_rand, PMF.map_bind, ih]
  | query d k _ => exact d.elim

/-- **Agreement of the handlers.** At the empty import signature the handler over a keyed game
is `opRun` with the state of the keyed game unchanged. -/
theorem opRunK_empty (K : KeyedGame (ImpSig.empty S).Q (ImpSig.empty S).A) (k : K.Key)
    (op : CvOp S (ImpSig.empty S)) (h : HSt S) (σ : K.State) :
    opRunK ρ K k op h σ = (opRun ρ op h).map fun x => (x, σ) := by
  rw [opRunK, opRun, PMF.map_comp]
  exact OracleAdv.run_of_empty _ _ σ

/-- **Agreement of segment runs.** At the empty import signature a segment run is a segment run
over any keyed game with any key, with the state of the keyed game unchanged. -/
theorem SegRun.toK (K : KeyedGame (ImpSig.empty S).Q (ImpSig.empty S).A) (k : K.Key)
    (σ : K.State) {t : GTree S I} {h : HSt S} {D : PMF ((CvOut I × GTree S I) × HSt S)}
    (hs : SegRun ρ t h D) : SegRunK ρ K k t h σ (D.map fun x => (x, σ)) := by
  induction hs with
  | send h ht =>
    rw [PMF.pure_map]
    exact SegRunK.send h σ ht
  | @op t op c h D ht hk ih =>
    have e : (((opRun ρ op h).bind fun x => D x.1 x.2).map fun x => (x, σ)) =
        (opRunK ρ K k op h σ).bind fun x => (D x.1.1 x.1.2).map fun y => (y, x.2) := by
      rw [opRunK_empty, PMF.bind_map, PMF.map_bind]
      rfl
    rw [e]
    refine SegRunK.op (D := fun r h' σ' => (D r h').map fun y => (y, σ')) h σ ht ?_
    intro x hx
    rw [opRunK_empty, PMF.support_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ih y hy
  | guard h ht _ ih => exact SegRunK.guard h σ ht ih
  | tau h ht _ ih => exact SegRunK.tau h σ ht ih

/-- At the empty import signature a segment run over a keyed game is the image of the segment
run of `SegRun`, with the state of the keyed game unchanged. -/
theorem SegRunK.eq_map_of_segRun (K : KeyedGame (ImpSig.empty S).Q (ImpSig.empty S).A)
    (k : K.Key) (σ : K.State) {t : GTree S I} {h : HSt S}
    {D : PMF ((CvOut I × GTree S I) × HSt S)}
    {D' : PMF (((CvOut I × GTree S I) × HSt S) × K.State)} (hs : SegRun ρ t h D)
    (hs' : SegRunK ρ K k t h σ D') : D' = D.map fun x => (x, σ) :=
  hs'.unique (hs.toK K k σ)

end Empty

/-! ## Activations and the system of a tree over a keyed game -/

section Sys

variable (ρ : ParamVal) (K : KeyedGame Imp.Q Imp.A)

/-- The activation of a tree with memory `m` and state `σ` of `K`, with the key `k`, at the call
`a`: the tree waits for a call, and the segment after the `recv` node runs from `m` with no events
to `μ`, over the tree after the segment, the final memory and state of `K`, and the output. -/
def TreeActK (k : K.Key) (t : PkgTree S Imp I) (m : Mem S) (σ : K.State) (a : CvCall I)
    (μ : PMF ((PkgTree S Imp I × Mem S × K.State) × CvOut I)) : Prop :=
  ∃ (c : CvCall I → PkgTree S Imp I)
    (D : PMF (((CvOut I × PkgTree S Imp I) × HSt S) × K.State)),
    ITree.shape' t = ⟨.query (.inr .recv), c⟩ ∧ SegRunK ρ K k (c a) (m, []) σ D ∧
      μ = D.map fun x => ((x.1.1.2, x.1.2.1, x.2), x.1.1.1)

variable {ρ K} in
/-- Activations over a keyed game are functional. -/
theorem TreeActK.unique {k : K.Key} {t : PkgTree S Imp I} {m : Mem S} {σ : K.State}
    {a : CvCall I} {μ μ' : PMF ((PkgTree S Imp I × Mem S × K.State) × CvOut I)}
    (h₁ : TreeActK ρ K k t m σ a μ) (h₂ : TreeActK ρ K k t m σ a μ') : μ = μ' := by
  obtain ⟨c, D, hc, hD, rfl⟩ := h₁
  obtain ⟨c', D', hc', hD', rfl⟩ := h₂
  rw [hc] at hc'
  obtain ⟨-, h2⟩ := ITree.obj_query_inj hc'
  cases h2
  rw [hD.unique hD']

open Classical in
/-- **The keyed system of a tree** with the initial memory `m₀`: its states are a tree, a memory
and a state of `K`; a step with the key `k` at a call is the activation of the tree with `k`, and
it fails at a tree without an activation. Every activation reads the key. -/
noncomputable def treeKSys (t₀ : PkgTree S Imp I) (m₀ : Mem S) :
    KeyedSys K.Key (PkgTree S Imp I × Mem S × K.State) (CvCall I) (CvOut I) where
  init := (t₀, m₀, K.init)
  step k x a :=
    if h : ∃ μ, TreeActK ρ K k x.1 x.2.1 x.2.2 a μ then liftPMF (Classical.choose h)
    else SPComp.fail
  step₀ _ _ := SPComp.fail
  uses _ _ := true

/-- **The system of a tree over a keyed game**: the keyed system of the tree with its key drawn
from the key distribution of `K` at the first activation. -/
noncomputable def treeSysOver (t₀ : PkgTree S Imp I) (m₀ : Mem S) :
    Sys (Option K.Key × (PkgTree S Imp I × Mem S × K.State)) (CvCall I) (CvOut I) :=
  (treeKSys ρ K t₀ m₀).lazy K.keyDist

variable {ρ K} in
/-- A step of the keyed system of a tree at an activation. -/
theorem treeKSys_step_of_act {t₀ t : PkgTree S Imp I} {m₀ m : Mem S} {k : K.Key} {σ : K.State}
    {a : CvCall I} {μ : PMF ((PkgTree S Imp I × Mem S × K.State) × CvOut I)}
    (h : TreeActK ρ K k t m σ a μ) : (treeKSys ρ K t₀ m₀).step k (t, m, σ) a = liftPMF μ := by
  have hex : ∃ μ, TreeActK ρ K k t m σ a μ := ⟨μ, h⟩
  simp only [treeKSys, hex, ↓reduceDIte]
  rw [(Classical.choose_spec hex).unique h]

end Sys

/-! ## Activations of packages over a keyed game -/

section Act

variable (ρ : ParamVal) (enc : ExportEnc S I) (K : KeyedGame Imp.Q Imp.A) (P : Pkg S Imp I)

/-- The end of the segment of the pending program of the call `a` at the indices `ι` from the
seed `s`, over a keyed game, at an outcome of the run of the program: the output of the call and
the tree waiting for the next call, with the final handler state and state of the keyed game. -/
noncomputable def Pkg.segFinK (s : TreeSt I) (a : CvCall I) (ι : IdxEnv)
    (x : (Out S × HSt S) × K.State) : ((CvOut I × PkgTree S Imp I) × HSt S) × K.State :=
  (((enc.outMsg a x.1.1 x.1.2.2,
    P.tree ρ enc (s.after a ι (x.1.1.1.map (enc.res a.1)) x.1.1.2, .idle)), x.1.2), x.2)

/-- **The segment of a pending program over a keyed game** runs as the program against the
oracle of the keyed game. -/
theorem Pkg.segRunK_run (k : K.Key) (s : TreeSt I) (a : CvCall I) (ι : IdxEnv) :
    ∀ (p : Prog S Imp (Out S)) (h : HSt S) (σ : K.State)
      (evs : List (S.EvName × List (Val S))), h.2 = evs →
        SegRunK ρ K k (P.tree ρ enc (s, .run a ι p evs)) h σ
          ((OracleAdv.run (K.oracle k) (Prog.run (memH ρ) p h) σ).map
            (P.segFinK ρ enc K s a ι))
  | .pure out, h, σ, evs, he => by
    subst he
    have hr : (OracleAdv.run (K.oracle k)
        (Prog.run (memH ρ) (.pure out : Prog S Imp (Out S)) h) σ).map (P.segFinK ρ enc K s a ι) =
        PMF.pure (((enc.outMsg a out h.2,
          P.tree ρ enc (s.after a ι (out.1.map (enc.res a.1)) out.2, .idle)), h), σ) := by
      simp only [Prog.run, OracleAdv.run, PMF.pure_map]
      rfl
    rw [hr]
    exact SegRunK.send (c := fun _ => P.tree ρ enc (s.after a ι (out.1.map (enc.res a.1)) out.2,
      .idle)) h σ (P.shape'_tree ρ enc _)
  | .liftBind op c, h, σ, evs, he => by
    have e : (OracleAdv.run (K.oracle k) (Prog.run (memH ρ) (.liftBind op c) h) σ).map
        (P.segFinK ρ enc K s a ι) = (opRunK ρ K k op h σ).bind fun x =>
          (OracleAdv.run (K.oracle k) (Prog.run (memH ρ) (c x.1.1) x.1.2) x.2).map
            (P.segFinK ρ enc K s a ι) := by
      rw [Prog.run, OracleAdv.run_bind, PMF.map_bind]
      rfl
    rw [e]
    exact SegRunK.op (c := fun r => P.tree ρ enc (s, .run a ι (c r) (evs ++ op.evs)))
      (D := fun r h' σ' => (OracleAdv.run (K.oracle k) (Prog.run (memH ρ) (c r) h') σ').map
        (P.segFinK ρ enc K s a ι)) h σ
      (P.shape'_tree ρ enc _) fun x hx =>
        Pkg.segRunK_run k s a ι (c x.1.1) x.1.2 x.2 _ (by rw [opRunK_evs hx, he])

/-- **The activation of a package over a keyed game** with the key `k` at the seed `s`, the
memory `m`, the state `σ` of the keyed game and the call `a`: a refused call keeps the seed, the
memory and the state and outputs nothing; an accepted call runs the call program of the instance
from `m` against the oracle of the keyed game from `σ`, and gives the seed after the call, the
final memory and state, and the output. -/
noncomputable def Pkg.actDistK (k : K.Key) (s : TreeSt I) (m : Mem S) (σ : K.State)
    (a : CvCall I) : PMF ((TreeSt I × Mem S × K.State) × CvOut I) :=
  if s.stopped || s.used a.1 a.2.1 then PMF.pure ((s, m, σ), (none, []))
  else
    match P.inst? ρ s.avail a.1 (enc.idx a.1 a.2.1), P.guard? ρ s.avail a.1 (enc.idx a.1 a.2.1)
    with
    | some (ι, xs, b), some (ιg, g) =>
      if ((m.erase (P.init.map Prod.fst)).write ιg.vals
          ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2))).guardHolds ιg g then
        (OracleAdv.run (K.oracle k)
          (Prog.run (memH ρ) (P.callProg ρ s.started ι xs (enc.arg a.1 a.2.2) b) (m, [])) σ).map
            fun x => ((s.after a ι (x.1.1.1.map (enc.res a.1)) x.1.1.2, x.1.2.1, x.2),
              enc.outMsg a x.1.1 x.1.2.2)
      else PMF.pure ((s, m, σ), (none, []))
    | _, _ => PMF.pure ((s, m, σ), (none, []))

/-- A call whose dispatch sends the empty output is refused by the tree over a keyed game. -/
theorem Pkg.treeActK_of_refuse (k : K.Key) (s : TreeSt I) (m : Mem S) (σ : K.State)
    (a : CvCall I)
    (hd : P.treeNext ρ enc (s, .dispatch a) =
      ⟨.query (.inr (.send (none, []))), fun _ => (s, .idle)⟩) :
    TreeActK ρ K k (P.tree ρ enc (s, .idle)) m σ a
      (PMF.pure ((P.tree ρ enc (s, .idle), m, σ), ((none, []) : CvOut I))) := by
  refine ⟨fun a => P.tree ρ enc (s, .dispatch a), _, P.shape'_tree ρ enc _,
    SegRunK.send (o := ((none, []) : CvOut I)) (c := fun _ => P.tree ρ enc (s, .idle)) _ _
      (P.shape'_tree_dispatch_refuse ρ enc s a hd), ?_⟩
  rw [PMF.pure_map]

/-- **The activation of a tree over a keyed game at a waiting seed** is the image of the
activation of the package under the trees at the seeds after the call. -/
theorem Pkg.treeActK_idle (k : K.Key) (s : TreeSt I) (m : Mem S) (σ : K.State) (a : CvCall I) :
    TreeActK ρ K k (P.tree ρ enc (s, .idle)) m σ a
      ((P.actDistK ρ enc K k s m σ a).map fun y =>
        ((P.tree ρ enc (y.1.1, .idle), y.1.2.1, y.1.2.2), y.2)) := by
  have hpure : (PMF.pure ((s, m, σ), ((none, []) : CvOut I))).map
      (fun y => ((P.tree ρ enc (y.1.1, .idle), y.1.2.1, y.1.2.2), y.2)) =
      PMF.pure ((P.tree ρ enc (s, .idle), m, σ), ((none, []) : CvOut I)) := PMF.pure_map _ _
  by_cases hsu : (s.stopped || s.used a.1 a.2.1) = true
  · have he : P.actDistK ρ enc K k s m σ a = PMF.pure ((s, m, σ), (none, [])) := by
      simp [Pkg.actDistK, hsu]
    rw [he, hpure]
    exact P.treeActK_of_refuse ρ enc K k s m σ a (by simp [Pkg.treeNext, hsu])
  have hsu' : (s.stopped || s.used a.1 a.2.1) = false := by simpa using hsu
  rcases hi : P.inst? ρ s.avail a.1 (enc.idx a.1 a.2.1) with _ | ⟨ι, xs, b⟩
  · have he : P.actDistK ρ enc K k s m σ a = PMF.pure ((s, m, σ), (none, [])) := by
      simp [Pkg.actDistK, hsu', hi]
    rw [he, hpure]
    exact P.treeActK_of_refuse ρ enc K k s m σ a (by simp [Pkg.treeNext, hsu', hi])
  rcases hg : P.guard? ρ s.avail a.1 (enc.idx a.1 a.2.1) with _ | ⟨ιg, g⟩
  · have he : P.actDistK ρ enc K k s m σ a = PMF.pure ((s, m, σ), (none, [])) := by
      simp [Pkg.actDistK, hsu', hi, hg]
    rw [he, hpure]
    exact P.treeActK_of_refuse ρ enc K k s m σ a (by simp [Pkg.treeNext, hsu', hi, hg])
  have hdisp := P.shape'_tree_dispatch_guard ρ enc hsu' hi hg
  by_cases hok : ((m.erase (P.init.map Prod.fst)).write ιg.vals
      ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2))).guardHolds ιg g = true
  · have he : P.actDistK ρ enc K k s m σ a =
        (OracleAdv.run (K.oracle k) (Prog.run (memH ρ)
          (P.callProg ρ s.started ι xs (enc.arg a.1 a.2.2) b) (m, [])) σ).map fun x =>
            ((s.after a ι (x.1.1.1.map (enc.res a.1)) x.1.1.2, x.1.2.1, x.2),
              enc.outMsg a x.1.1 x.1.2.2) := by
      simp [Pkg.actDistK, hsu', hi, hg, hok]
    have hseg := P.segRunK_run ρ enc K k s a ι
      (P.callProg ρ s.started ι xs (enc.arg a.1 a.2.2) b) (m, []) σ [] rfl
    refine ⟨fun a => P.tree ρ enc (s, .dispatch a), _, P.shape'_tree ρ enc _,
      SegRunK.guard _ _ hdisp (by simpa [hok] using hseg), ?_⟩
    rw [he, PMF.map_comp, PMF.map_comp]
    rfl
  · have he : P.actDistK ρ enc K k s m σ a = PMF.pure ((s, m, σ), (none, [])) := by
      simp [Pkg.actDistK, hsu', hi, hg, hok]
    rw [he, hpure]
    refine ⟨fun a => P.tree ρ enc (s, .dispatch a),
      PMF.pure (((((none, []) : CvOut I), P.tree ρ enc (s, .idle)), (m, [])), σ),
      P.shape'_tree ρ enc _, SegRunK.guard _ _ hdisp ?_, ?_⟩
    · simp only [hok]
      exact SegRunK.send (o := ((none, []) : CvOut I)) (c := fun _ => P.tree ρ enc (s, .idle))
        _ _ (P.shape'_tree ρ enc _)
    · rw [PMF.pure_map]

end Act

/-! ## Adequacy over a keyed game -/

/-- **State maps of lazily keyed systems.** Two keyed systems whose activations all read the key,
related by a state map that sends the initial state to the initial state and commutes with the
steps at every key, give lazily keyed systems over one key distribution that realize each other at
distance `0`. -/
theorem KeyedSys.realizes_lazy_of_stepMap {Key τ υ E O : Type} (S₁ : KeyedSys Key τ E O)
    (S₂ : KeyedSys Key υ E O) (μ : PMF Key) (g : τ → υ) (hinit : g S₁.init = S₂.init)
    (hu₁ : ∀ t e, S₁.uses t e = true) (hu₂ : ∀ t e, S₂.uses t e = true)
    (hstep : ∀ k t e, SPComp.map (fun p => (g p.1, p.2)) (S₁.step k t e) = S₂.step k (g t) e) :
    Realizes (S₁.lazy μ) (S₂.lazy μ) fun _ _ => 0 := by
  refine realizes_zero_of_stepMap _ _ (fun x => (x.1, g x.2))
    (by simp only [KeyedSys.lazy, hinit]) ?_
  rintro ⟨_ | k, t⟩ e
  · have h := fun k => hstep k t e
    simp only [SPComp.map] at h
    simp only [KeyedSys.lazy, KeyedSys.lazyStep, hu₁, hu₂, ↓reduceIte, SPComp.map,
      SPComp.bind_assoc, SPComp.pure_bind]
    simp only [← h, SPComp.bind_assoc, SPComp.pure_bind]
  · have h := hstep k t e
    simp only [SPComp.map] at h
    simp only [KeyedSys.lazy, KeyedSys.lazyStep, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]
    simp only [← h, SPComp.bind_assoc, SPComp.pure_bind]

section Adequacy

variable (ρ : ParamVal) (enc : ExportEnc S I) (K : KeyedGame Imp.Q Imp.A) (P : Pkg S Imp I)

/-- The seed of a configuration of the protocol of the context of a package. -/
def Pkg.seedOver (c : CvConf (P.den ρ enc).skel) : TreeSt I :=
  ⟨c.st.avail, c.st.started, c.used, c.stopped⟩

/-- **A step of the protocol of a package over a keyed game** is the activation of the package:
its run against the oracle of the keyed game with the key `k`, mapped to seeds, memories and
states of the keyed game, is `Pkg.actDistK`. -/
theorem Pkg.run_protStep (k : K.Key) (c : CvConf (P.den ρ enc).skel) (σ : K.State)
    (a : CvCall I) :
    (OracleAdv.run (K.oracle k) ((P.den ρ enc).prot.step c a) σ).map
        (fun x => ((P.seedOver ρ enc x.1.1, x.1.1.st.mem, x.2), x.1.2)) =
      P.actDistK ρ enc K k (P.seedOver ρ enc c) c.st.mem σ a := by
  by_cases hsu : (c.stopped || c.used a.1 a.2.1) = true
  · have hb : (P.den ρ enc).skel.blocked c a = true := by simp [CvGame.blocked, hsu]
    simp [CvCtx.prot, hb, Pkg.actDistK, Pkg.seedOver, hsu, PMF.pure_map]
  have hsu' : (c.stopped || c.used a.1 a.2.1) = false := by simpa using hsu
  rcases hi : P.inst? ρ c.st.avail a.1 (enc.idx a.1 a.2.1) with _ | ⟨ι, xs, b⟩
  · have hb : (P.den ρ enc).skel.blocked c a = true := by
      simp [CvGame.blocked, hsu', Pkg.den, hi]
    simp [CvCtx.prot, hb, Pkg.actDistK, Pkg.seedOver, hsu', hi, PMF.pure_map]
  rcases hg : P.guard? ρ c.st.avail a.1 (enc.idx a.1 a.2.1) with _ | ⟨ιg, g⟩
  · have hb : (P.den ρ enc).skel.blocked c a = true := by
      simp [CvGame.blocked, hsu', Pkg.den, hi, Pkg.guardOk, hg]
    simp [CvCtx.prot, hb, Pkg.actDistK, Pkg.seedOver, hsu', hi, hg, PMF.pure_map]
  have hab : P.argBinds ρ c.st.avail a.1 (enc.idx a.1 a.2.1) (enc.arg a.1 a.2.2) =
      (xs.map Prod.fst).zip (enc.arg a.1 a.2.2) := by
    simp [Pkg.argBinds, hi]
  by_cases hok : ((c.st.mem.erase (P.init.map Prod.fst)).write ιg.vals
      ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2))).guardHolds ιg g = true
  · have hb : (P.den ρ enc).skel.blocked c a = false := by
      simp [CvGame.blocked, hsu', Pkg.den, hi, Pkg.guardOk, hg, hab, hok]
    simp only [CvCtx.prot, hb, Bool.false_eq_true, ↓reduceIte, Pkg.actDistK, Pkg.seedOver, hsu',
      hi, hg, hok]
    simp only [Pkg.den, hi, OracleAdv.bind_assoc, OracleAdv.bind_ret, run_bind_ret, PMF.map_comp]
    rfl
  · have hb : (P.den ρ enc).skel.blocked c a = true := by
      simp [CvGame.blocked, hsu', Pkg.den, hi, Pkg.guardOk, hg, hab, hok]
    simp [CvCtx.prot, hb, Pkg.actDistK, Pkg.seedOver, hsu', hi, hg, hok, PMF.pure_map]

/-- The system of the tree of a package over a keyed game, from the initial seed and the initial
memory. -/
noncomputable def Pkg.treeSysOver :
    Sys (Option K.Key × (PkgTree S Imp I × Mem S × K.State)) (CvCall I) (CvOut I) :=
  GameLang.treeSysOver ρ K (P.tree ρ enc (P.treeInit, .idle)) P.initMem

/-- **Adequacy over a keyed game.** The package over the keyed game `K` and the system of its
tree over `K` realize each other at distance `0`. -/
theorem Pkg.realizes_treeSysOver :
    Realizes (P.sysOver ρ enc K) (P.treeSysOver ρ enc K) fun _ _ => 0 :=
  KeyedSys.realizes_lazy_of_stepMap _ _ K.keyDist
    (fun x => (P.tree ρ enc (P.seedOver ρ enc x.1, .idle), x.1.st.mem, x.2)) rfl
    (fun _ _ => rfl) (fun _ _ => rfl) fun k t a => by
      rw [treeKSys_step_of_act (P.treeActK_idle ρ enc K k _ _ _ a)]
      obtain ⟨c, σ⟩ := t
      simp only [OProt.keyed, OProt.plugStep, sampleFrom_ofPMF_eq_liftPMF, liftPMF_bind_pure,
        spcomp_map_liftPMF]
      rw [← P.run_protStep ρ enc K k c σ a, PMF.map_comp, PMF.map_comp]
      rfl

end Adequacy

/-! ## The `inline` pass through the trees -/

/-- **Substitution against a keyed game.** Running the adversary `B` with the program `impl`
substituted for its queries against the keyed game `K` with the key `k` is running `B` against
`K` seen through the stateless import of `impl` (the oracle of `K.over (OProt.ofImpl impl)`),
with the trivial state dropped. -/
theorem OracleAdv.run_subst_over {Q A Q' A' α : Type} (K : KeyedGame Q' A')
    (impl : Q → OracleAdv Q' A' A) (k : K.Key) (B : OracleAdv Q A α) (σ : K.State) :
    OracleAdv.run (K.oracle k) (OracleAdv.subst impl B) σ =
      (OracleAdv.run (OracleAdv.simOracle (OProt.ofImpl impl).impl (K.oracle k)) B ((), σ)).map
        fun x => (x.1, x.2.2) := by
  have hO : ∀ s d, (OracleAdv.run (K.oracle k) (impl d) s).map (Prod.map id fun s => ((), s)) =
      OracleAdv.simOracle (OProt.ofImpl impl).impl (K.oracle k) ((), s) d := by
    intro s d
    simp only [OracleAdv.simOracle, OProt.impl_ofImpl, run_bind_ret, PMF.map_comp]
    rfl
  rw [OracleAdv.run_subst, ← OracleAdv.run_map_state _ _ _ hO B σ, PMF.map_comp]
  exact (PMF.map_id _).symm

section Inline

variable (ρ : ParamVal) (enc : ExportEnc S I) {q : Imp.Op} (D : CallDec Imp q)
  (f : Side S Imp.Op)

/-- Inlining keeps the guards of the instances of a package. -/
theorem Pkg.guard?_inline (P : Pkg S Imp I) (av : AvailMap) (o : I.Orc) (ĩ : List ℕ) :
    (P.inline q f).guard? ρ av o ĩ = P.guard? ρ av o ĩ := by
  unfold Pkg.guard?
  rw [Pkg.siteList_inline]
  congr 1
  funext sp
  rw [Pkg.oset?_inline]
  cases av sp.1 sp.2 with
  | none => rfl
  | some ι =>
    cases P.oset? sp.1 with
    | none => rfl
    | some Q => exact OSet.guard?_inline ρ q f Q ι o _

/-- **Coupled activations of `inline`.** The activation of the inlined package over the keyed
game `K` is the activation of the package over `K` seen through the stateless import of `f`,
with the trivial state of the import dropped. -/
theorem Pkg.actDistK_inline (hf : f.keys = []) (P : Pkg S Imp I) (hP : P.inlineOk q f = true)
    (K : KeyedGame Imp.Q Imp.A) (k : K.Key) (s : TreeSt I) (m : Mem S) (σ : K.State)
    (a : CvCall I) :
    Pkg.actDistK (Imp := Imp.erase q) ρ enc K (P.inline q f) k s m σ a =
      (P.actDistK ρ enc (K.over (OProt.ofImpl (D.impl f))) k s m ((), σ) a).map
        fun y => ((y.1.1, y.1.2.1, y.1.2.2.2), y.2) := by
  have hinit : (P.inline q f).init = P.init := rfl
  unfold Pkg.actDistK
  rw [Pkg.inst?_inline, Pkg.guard?_inline, hinit]
  by_cases hsu : (s.stopped || s.used a.1 a.2.1) = true
  · simp [hsu, PMF.pure_map]
  simp only [hsu, Bool.false_eq_true, ↓reduceIte]
  rcases hi : P.inst? ρ s.avail a.1 (enc.idx a.1 a.2.1) with _ | ⟨ι, xs, b⟩
  · simp [PMF.pure_map]
  rcases hg : P.guard? ρ s.avail a.1 (enc.idx a.1 a.2.1) with _ | ⟨ιg, g⟩
  · simp [PMF.pure_map]
  have hb := Pkg.inlineOk_inst? ρ q f P hP _ _ _ _ hi
  simp only [Option.map_some]
  split_ifs with hok
  · rw [Pkg.run_callProg_inline ρ D f hf P _ ι xs _ b hb, OracleAdv.run_subst_over,
      PMF.map_comp, PMF.map_comp]
    rfl
  · simp [PMF.pure_map]

/-- **The trees of `inline` over a keyed game.** The system of the tree of the inlined package
over `K` and the system of the tree of the package over `K` seen through the stateless import of
`f` realize each other at distance `0`: their activations are images of one distribution. -/
theorem Pkg.realizes_treeSysOver_inline (hf : f.keys = []) (P : Pkg S Imp I)
    (hP : P.inlineOk q f = true) (K : KeyedGame Imp.Q Imp.A) :
    Realizes (Pkg.treeSysOver (Imp := Imp.erase q) ρ enc K (P.inline q f))
      (P.treeSysOver ρ enc (K.over (OProt.ofImpl (D.impl f)))) fun _ _ => 0 := by
  let Q : KeyedSys K.Key (TreeSt I × Mem S × K.State) (CvCall I) (CvOut I) :=
    { init := ((P.inline q f).treeInit, (P.inline q f).initMem, K.init)
      step := fun k y a =>
        liftPMF (Pkg.actDistK (Imp := Imp.erase q) ρ enc K (P.inline q f) k y.1 y.2.1 y.2.2 a)
      step₀ := fun _ _ => SPComp.fail
      uses := fun _ _ => true }
  have h₁ : Realizes (Q.lazy K.keyDist)
      (Pkg.treeSysOver (Imp := Imp.erase q) ρ enc K (P.inline q f)) fun _ _ => 0 :=
    KeyedSys.realizes_lazy_of_stepMap Q _ K.keyDist
      (fun y => ((P.inline q f).tree ρ enc (y.1, .idle), y.2.1, y.2.2)) rfl (fun _ _ => rfl)
      (fun _ _ => rfl) fun k y a => (spcomp_map_liftPMF _ _).trans
        (treeKSys_step_of_act (Pkg.treeActK_idle (Imp := Imp.erase q) ρ enc K (P.inline q f) k
          y.1 y.2.1 y.2.2 a)).symm
  have h₂ : Realizes (Q.lazy K.keyDist)
      (P.treeSysOver ρ enc (K.over (OProt.ofImpl (D.impl f)))) fun _ _ => 0 :=
    KeyedSys.realizes_lazy_of_stepMap Q _ K.keyDist
      (fun y => (P.tree ρ enc (y.1, .idle), y.2.1, ((), y.2.2))) rfl (fun _ _ => rfl)
      (fun _ _ => rfl) fun k y a => by
        rw [treeKSys_step_of_act (P.treeActK_idle ρ enc (K.over (OProt.ofImpl (D.impl f))) k
          y.1 y.2.1 ((), y.2.2) a)]
        change SPComp.map _ (liftPMF _) = _
        rw [spcomp_map_liftPMF, Pkg.actDistK_inline ρ enc D f hf P hP K k, PMF.map_comp]
        rfl
  intro ζ
  simpa using (h₁ ζ).symm.triangle (h₂ ζ)

/-- **Soundness of `inline` over the imports seen through `f`, through the trees.** The statement
of `inline_sound_over`: adequacy of the inlined package over `K` and of the package over `K` seen
through the stateless import of `f`, and the coupled activations of their trees. -/
theorem inline_sound_over_of_tree {P : Pkg S Imp I} {P' : Pkg S (Imp.erase q) I}
    (h : inline q f P = some P') (K : KeyedGame Imp.Q Imp.A) :
    Realizes (P'.sysOver ρ enc K) (P.sysOver ρ enc (K.over (OProt.ofImpl (D.impl f))))
      fun _ _ => 0 := by
  unfold inline at h
  split at h
  · rename_i hP
    cases h
    have hf : f.keys = [] := by
      simp only [Pkg.inlineOk, Bool.and_eq_true, List.isEmpty_iff] at hP
      exact hP.1.1
    have h₁ := Pkg.realizes_treeSysOver (Imp := Imp.erase q) ρ enc K (P.inline q f)
    have h₂ := Pkg.realizes_treeSysOver_inline ρ enc D f hf P hP K
    have h₃ := P.realizes_treeSysOver ρ enc (K.over (OProt.ofImpl (D.impl f)))
    intro ζ
    simpa using ((h₁ ζ).triangle (h₂ ζ)).triangle (h₃ ζ).symm
  · cases h

/-- **Soundness of `inline` through the trees.** The statement of `inline_sound`: the package
linked with the stateless import of `f` over `K` realizes the inlined package over `K` at
distance `0`, by the link of protocols (`OProt.link_realizes`) and `inline_sound_over_of_tree`. -/
theorem inline_sound_of_tree {P : Pkg S Imp I} {P' : Pkg S (Imp.erase q) I}
    (h : inline q f P = some P') (K : KeyedGame Imp.Q Imp.A) :
    Realizes (((P.den ρ enc).prot.link (OProt.ofImpl (D.impl f))).sys K) (P'.sysOver ρ enc K)
      fun _ _ => 0 := by
  have h₁ := OProt.link_realizes (P.den ρ enc).prot (OProt.ofImpl (D.impl f)) K
  have h₂ := inline_sound_over_of_tree ρ enc D f h K
  intro ζ
  simpa using (h₁ ζ).triangle (h₂ ζ).symm

end Inline

end CatCrypt.GameLang
