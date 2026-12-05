/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Bridge
public import CatCryptCore.GameLang.Pass.Hybrid
public import PolyFun.ITree.Basic

/-!
# Interaction-tree semantics of game-language packages

A package of the game language denotes an interaction tree over the effects of its bodies and the
events of its interface. The interface container `ifaceSig` has three events: `recv`, answered
by a call of the environment (`CvCall`); `send o`, the output `o : CvOut` of an activation,
answered by `Unit`; and `guard xs ι bs g`, the test of the guard `g` of an instance against the
memory with the variables `xs` undefined and the argument bindings `bs` written at the indices
`ι`, answered by a Boolean. The tree of a package
(`Pkg.tree`) is the corecursion (`ITree.corec`) of a coalgebra (`Pkg.treeNext`) on seeds made of
the part of the denotational state that does not live in the memory (availability, whether the
first draws have run, the used instances, the abort flag; `TreeSt`) and a stage (`TreeStage`):
waiting for a call, dispatching a call, refusing it, or running the pending program
`Prog S Imp (Out S)` of the called instance, whose effects are emitted one per layer. The memory is
the state of the handler of the effects.

Each activation of a tree is a finite segment from a `recv` node to the next `send` node.
`SegRun` is the big-step run of such a segment against the memory handler `memH` (and the guard
test against the memory); silent steps of a segment are skipped. `SegRun` is functional
(`SegRun.unique`), so the trees with a memory form a system `treeSys`, whose step at a call is
the run of the segment after the `recv` node. The configurations of the game of a package map
to the states of the system of its tree, commuting with steps (`Pkg.treeOf_step`), so the game
and the system of its tree realize each other at distance `0` (`Pkg.realizes_treeSys`), and two
games with equal trees and equal initial memories realize each other at distance `0`
(`Pkg.realizes_of_tree_eq`).

Equality of trees is bisimilarity of the M-type. A bisimulation of the coalgebras of two
packages (`Pkg.TreeBisim`) gives equal trees (`Pkg.tree_eq_of_bisim`). Mapping the bodies of a
package by a map that keeps their lowerings is a bisimulation at the identity relation
(`Pkg.treeBisim_mapBody`); the resolution of the hybrids over a parameter of value `0`
(`Body.resolve`, `GameLang/Pass/Hybrid.lean`) is such a map, so its soundness at bound `0` follows
from the tree semantics (`Pkg.realizes_resolve_false_of_tree`).

## Main definitions

* `IfaceEv`, `ifaceSig`, `TreeSig`, `PkgTree` — the interface events, their container, the
  container of a package's tree, and the trees.
* `TreeSt`, `TreeStage`, `Pkg.treeNext`, `Pkg.tree`, `Pkg.treeInit` — the seeds, the coalgebra,
  the tree of a package from a seed, and the initial seed.
* `opRun`, `SegRun`, `TreeAct`, `treeSys` — the handler of one effect of a game, the run of an
  activation segment, the activation of a tree at a call, and the system of a tree.
* `Pkg.TreeBisim` — bisimulations of the coalgebras of two packages.

## Main results

* `Pkg.shape'_tree`, `Pkg.tree_unique` — the tree is a coalgebra morphism into `ITree`, and the
  unique one (finality, `ITree.corec_unique`).
* `SegRun.unique`, `Pkg.segRun_run` — functionality of segment runs, and the run of the segment
  of a pending program as the run of the program (`runL`).
* `Pkg.treeOf_step`, `Pkg.realizes_treeSys` — adequacy: the game of a package and the system of
  its tree.
* `Pkg.realizes_of_tree_eq` — equal trees and initial memories give realization at distance `0`.
* `Pkg.tree_eq_of_bisim`, `Pkg.treeBisim_mapBody`, `Pkg.realizes_mapBody_of_tree`,
  `Pkg.realizes_resolve_false_of_tree` — bisimulations, body maps keeping lowerings, and the
  hybrid resolution pass.

## References

* Xia, Zakowski, He, Hur, Malecha, Pierce, Zdancewic, *Interaction Trees*, POPL 2020.
* Blanchet, *A computationally sound mechanized prover for security protocols* (CryptoVerif).

Search words: interaction tree, M-type, final coalgebra, corecursion, operational semantics,
game language, adequacy, bisimulation, activation, silent step.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## The interface container -/

variable (S I) in
/-- The interface events of a package: waiting for a call of the environment, sending the output
of an activation, and testing the guard `g` of an instance at the indices `ι` against the memory
with the arrays of `xs` undefined and the argument bindings `bs` written. -/
inductive IfaceEv : Type
  /-- Wait for a call of the environment. -/
  | recv
  /-- Send the output of an activation. -/
  | send (o : CvOut I)
  /-- Test a guard against the memory with the arrays of `xs` undefined and the arguments `bs`
  written at the indices of `ι`. -/
  | guard (xs : List Var) (ι : IdxEnv) (bs : List (Var × Val S)) (g : List (Exp S))

/-- The answer types of the interface events. -/
def IfaceEv.Res : IfaceEv S I → Type
  | .recv => CvCall I
  | .send _ => Unit
  | .guard .. => Bool

variable (S I) in
/-- The interface container of a package. -/
def ifaceSig : PFunctor.{0, 0} := ⟨IfaceEv S I, IfaceEv.Res⟩

variable (S Imp I) in
/-- The container of the tree of a package: the effects of its bodies and its interface. -/
abbrev TreeSig : PFunctor.{0, 0} := cvEff S Imp + ifaceSig S I

variable (S Imp I) in
/-- The interaction trees of packages; they have no leaves. -/
abbrev PkgTree := ITree (TreeSig S Imp I) Empty

/-! ## Seeds and the coalgebra -/

variable (I) in
/-- The part of the denotational state of a package outside the memory, with the used instances
and the abort flag of the configuration of its game. -/
structure TreeSt where
  /-- The oracle sets made available. -/
  avail : AvailMap
  /-- Whether the draws of the first activation have run. -/
  started : Bool
  /-- The instances already called. -/
  used : (o : I.Orc) → I.Idx o → Bool
  /-- Whether an `event_abort` has run. -/
  stopped : Bool

variable (S Imp I) in
/-- The stage of a tree: waiting for a call, dispatching the call `a`, refusing a call, or running
the pending program `p` of the call `a` at the indices `ι`, with the events `evs` executed so
far. -/
inductive TreeStage : Type
  /-- Waiting for a call. -/
  | idle
  /-- Dispatching a call. -/
  | dispatch (a : CvCall I)
  /-- Refusing a call. -/
  | reject
  /-- Running the pending program of a call. -/
  | run (a : CvCall I) (ι : IdxEnv) (p : Prog S Imp (Out S))
      (evs : List (S.EvName × List (Val S)))

/-- The events an effect executes. -/
def CvOp.evs : CvOp S Imp → List (S.EvName × List (Val S))
  | .event e vs => [(e, vs)]
  | _ => []

/-- The output of an answered call `a` with outcome `out` and executed events `evs`. -/
def ExportEnc.outMsg (enc : ExportEnc S I) (a : CvCall I) (out : Out S)
    (evs : List (S.EvName × List (Val S))) : CvOut I :=
  (some ⟨a.1, out.1.map (enc.res a.1)⟩, evs.map fun ev => enc.ev ev.1 ev.2)

/-- The seed after an answered call `a` at the indices `ι` that ended with `r` at the site `s?`:
a `return` makes the oracle set of its site available, the instance is used, and an abort stops
the game. -/
def TreeSt.after (s : TreeSt I) (a : CvCall I) (ι : IdxEnv) (r : CvRet (I.Res a.1))
    (s? : Option Site) : TreeSt I where
  avail := match s? with
    | some st => Function.update s.avail (some st)
        (Function.update (s.avail (some st)) ι.vals (some ι))
    | none => s.avail
  started := true
  used := Function.update s.used a.1 (Function.update (s.used a.1) a.2.1 true)
  stopped := s.stopped || r.isAbort

/-- **The coalgebra of a package.** Waiting, it receives a call; dispatching, it refuses a call
after an abort, at a used instance or without an instance, and otherwise tests the guard of the
instance; running, it emits the next effect of the pending program, or sends the output of the
call when the program has ended. -/
noncomputable def Pkg.treeNext (ρ : ParamVal) (enc : ExportEnc S I) (P : Pkg S Imp I) :
    TreeSt I × TreeStage S Imp I →
      (ITree.ViewPoly (TreeSig S Imp I) Empty).Obj (TreeSt I × TreeStage S Imp I)
  | (s, .idle) => ⟨.query (.inr .recv), fun a => (s, .dispatch a)⟩
  | (s, .dispatch a) =>
    if s.stopped || s.used a.1 a.2.1 then ⟨.query (.inr (.send (none, []))), fun _ => (s, .idle)⟩
    else
      match P.inst? ρ s.avail a.1 (enc.idx a.1 a.2.1), P.guard? ρ s.avail a.1 (enc.idx a.1 a.2.1)
      with
      | some (ι, xs, b), some (ιg, g) =>
        ⟨.query (.inr (.guard (P.init.map Prod.fst) ιg ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2))
          g)), fun (ok : Bool) =>
          if ok then (s, .run a ι (P.callProg ρ s.started ι xs (enc.arg a.1 a.2.2) b) [])
          else (s, .reject)⟩
      | _, _ => ⟨.query (.inr (.send (none, []))), fun _ => (s, .idle)⟩
  | (s, .reject) => ⟨.query (.inr (.send (none, []))), fun _ => (s, .idle)⟩
  | (s, .run a ι (.pure out) evs) =>
    ⟨.query (.inr (.send (enc.outMsg a out evs))),
      fun _ => (s.after a ι (out.1.map (enc.res a.1)) out.2, .idle)⟩
  | (s, .run a ι (.liftBind op k) evs) =>
    ⟨.query (.inl op), fun r => (s, .run a ι (k r) (evs ++ op.evs))⟩

/-- **The interaction tree of a package** from a seed: the corecursion of its coalgebra. -/
noncomputable def Pkg.tree (ρ : ParamVal) (enc : ExportEnc S I) (P : Pkg S Imp I) :
    TreeSt I × TreeStage S Imp I → PkgTree S Imp I :=
  ITree.corec (P.treeNext ρ enc)

/-- The initial seed of a package: the initial availability, no draw run, no instance used. -/
def Pkg.treeInit (P : Pkg S Imp I) : TreeSt I :=
  ⟨P.initSt.avail, false, fun _ _ => false, false⟩

section Tree

variable (ρ : ParamVal) (enc : ExportEnc S I) (P : Pkg S Imp I)

/-- The tree of a package is a morphism of coalgebras into the interaction trees. -/
theorem Pkg.shape'_tree (x : TreeSt I × TreeStage S Imp I) :
    ITree.shape' (P.tree ρ enc x) =
      (ITree.ViewPoly (TreeSig S Imp I) Empty).map (P.tree ρ enc) (P.treeNext ρ enc x) :=
  ITree.shape'_corec_apply _ x

/-- **Finality.** The tree of a package is the unique morphism of coalgebras from its coalgebra
into the interaction trees. -/
theorem Pkg.tree_unique (f : TreeSt I × TreeStage S Imp I → PkgTree S Imp I)
    (hf : ∀ x, ITree.shape' (f x) =
      (ITree.ViewPoly (TreeSig S Imp I) Empty).map f (P.treeNext ρ enc x)) :
    f = P.tree ρ enc :=
  ITree.corec_unique _ f hf

/-- At a dispatch whose step sends the empty output, the tree sends the empty output and waits
at the same seed. -/
theorem Pkg.shape'_tree_dispatch_refuse (s : TreeSt I) (a : CvCall I)
    (hd : P.treeNext ρ enc (s, .dispatch a) =
      ⟨.query (.inr (.send (none, []))), fun _ => (s, .idle)⟩) :
    ITree.shape' (P.tree ρ enc (s, .dispatch a)) =
      ⟨.query (.inr (.send (none, []))), fun _ => P.tree ρ enc (s, .idle)⟩ := by
  rw [Pkg.shape'_tree, hd]
  rfl

/-- At a dispatch with an instance and a guard, the tree tests the guard, and runs the call
program of the instance when it holds and rejects the call otherwise. -/
theorem Pkg.shape'_tree_dispatch_guard {s : TreeSt I} {a : CvCall I} {ι xs b ιg g}
    (hsu : (s.stopped || s.used a.1 a.2.1) = false)
    (hi : P.inst? ρ s.avail a.1 (enc.idx a.1 a.2.1) = some (ι, xs, b))
    (hg : P.guard? ρ s.avail a.1 (enc.idx a.1 a.2.1) = some (ιg, g)) :
    ITree.shape' (P.tree ρ enc (s, .dispatch a)) =
      ⟨.query (.inr (.guard (P.init.map Prod.fst) ιg ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2))
        g)), fun (ok : Bool) => P.tree ρ enc
        (if ok then (s, .run a ι (P.callProg ρ s.started ι xs (enc.arg a.1 a.2.2) b) [])
        else (s, .reject))⟩ := by
  rw [Pkg.shape'_tree]
  simp [Pkg.treeNext, hsu, hi, hg]
  rfl

end Tree

/-! ## Activation segments and the system of a tree -/

variable (S I) in
/-- The trees of games. -/
abbrev GTree := PkgTree S (ImpSig.empty S) I

/-- The run of one effect of a game against the memory handler. -/
noncomputable def opRun (ρ : ParamVal) (op : CvOp S (ImpSig.empty S)) (h : HSt S) :
    PMF (op.Res × HSt S) :=
  (OracleAdv.run (noOracle Unit) (memH ρ op h) ()).map Prod.fst

/-- **The run of an activation segment.** `SegRun ρ t h D`: the segment of `t` up to its next
`send` node, run from the handler state `h`, gives the distribution `D` over the output of the
`send` node, the tree after it and the final handler state. An effect is run by `opRun`, a guard
is tested against the memory, and a silent step is skipped. -/
inductive SegRun (ρ : ParamVal) :
    GTree S I → HSt S → PMF ((CvOut I × GTree S I) × HSt S) → Prop
  /-- A `send` node ends the segment. -/
  | send {t : GTree S I} {o : CvOut I} {k : Unit → GTree S I} (h : HSt S)
      (ht : ITree.shape' t = ⟨.query (.inr (.send o)), k⟩) :
      SegRun ρ t h (PMF.pure ((o, k ()), h))
  /-- An effect is run, and the segment continues at each of its outcomes. -/
  | op {t : GTree S I} {op : CvOp S (ImpSig.empty S)} {k : op.Res → GTree S I} (h : HSt S)
      {D : op.Res → HSt S → PMF ((CvOut I × GTree S I) × HSt S)}
      (ht : ITree.shape' t = ⟨.query (.inl op), k⟩)
      (hk : ∀ x ∈ (opRun ρ op h).support, SegRun ρ (k x.1) x.2 (D x.1 x.2)) :
      SegRun ρ t h ((opRun ρ op h).bind fun x => D x.1 x.2)
  /-- A guard is tested against the memory with the arguments written. -/
  | guard {t : GTree S I} {xs : List Var} {ι : IdxEnv} {bs : List (Var × Val S)}
      {g : List (Exp S)} {k : Bool → GTree S I} (h : HSt S)
      {D : PMF ((CvOut I × GTree S I) × HSt S)}
      (ht : ITree.shape' t = ⟨.query (.inr (.guard xs ι bs g)), k⟩)
      (hk : SegRun ρ (k (((h.1.erase xs).write ι.vals bs).guardHolds ι g)) h D) :
      SegRun ρ t h D
  /-- A silent step is skipped. -/
  | tau {t : GTree S I} {k : PUnit → GTree S I} (h : HSt S)
      {D : PMF ((CvOut I × GTree S I) × HSt S)}
      (ht : ITree.shape' t = ⟨.step, k⟩) (hk : SegRun ρ (k PUnit.unit) h D) : SegRun ρ t h D

/-- Two query layers are equal only at equal events and equal continuations. -/
theorem ITree.obj_query_inj {F : PFunctor.{0, 0}} {X : Type} {a b : F.A}
    {k : F.B a → X} {k' : F.B b → X}
    (h : (⟨.query a, k⟩ : (ITree.ViewPoly F Empty).Obj X) = ⟨.query b, k'⟩) :
    a = b ∧ HEq k k' := by
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.mp h
  cases h₁
  exact ⟨rfl, h₂⟩

/-- **Segment runs are functional.** -/
theorem SegRun.unique {ρ : ParamVal} {t : GTree S I} {h : HSt S}
    {D D' : PMF ((CvOut I × GTree S I) × HSt S)} (h₁ : SegRun ρ t h D) (h₂ : SegRun ρ t h D') :
    D = D' := by
  induction h₁ generalizing D' with
  | send h ht =>
    cases h₂ <;> obtain ⟨⟨⟩, ⟨⟩⟩ := Sigma.mk.inj_iff.mp (ht.symm.trans ‹ITree.shape' _ = _›)
    rfl
  | op h ht hk ih =>
    cases h₂ <;> obtain ⟨⟨⟩, ⟨⟩⟩ := Sigma.mk.inj_iff.mp (ht.symm.trans ‹ITree.shape' _ = _›)
    rename_i hk'
    exact PMF.bind_congr_support _ _ _ fun x hx => ih x hx (hk' x hx)
  | guard h ht hk ih | tau h ht hk ih =>
    cases h₂ <;> obtain ⟨⟨⟩, ⟨⟩⟩ := Sigma.mk.inj_iff.mp (ht.symm.trans ‹ITree.shape' _ = _›)
    exact ih ‹_›

/-- The activation of a tree with memory `m` at the call `a`: the tree waits for a call, and the
segment after the `recv` node runs from `m` with no events to `μ`, over the tree after the
segment, the final memory and the output. -/
def TreeAct (ρ : ParamVal) (t : GTree S I) (m : Mem S) (a : CvCall I)
    (μ : PMF ((GTree S I × Mem S) × CvOut I)) : Prop :=
  ∃ (k : CvCall I → GTree S I) (D : PMF ((CvOut I × GTree S I) × HSt S)),
    ITree.shape' t = ⟨.query (.inr .recv), k⟩ ∧ SegRun ρ (k a) (m, []) D ∧
      μ = D.map fun x => ((x.1.2, x.2.1), x.1.1)

/-- Activations are functional. -/
theorem TreeAct.unique {ρ : ParamVal} {t : GTree S I} {m : Mem S} {a : CvCall I}
    {μ μ' : PMF ((GTree S I × Mem S) × CvOut I)} (h₁ : TreeAct ρ t m a μ)
    (h₂ : TreeAct ρ t m a μ') : μ = μ' := by
  obtain ⟨k, D, hk, hD, rfl⟩ := h₁
  obtain ⟨k', D', hk', hD', rfl⟩ := h₂
  rw [hk] at hk'
  obtain ⟨-, h2⟩ := ITree.obj_query_inj hk'
  cases h2
  rw [hD.unique hD']

open Classical in
/-- **The system of a tree** with the initial memory `m₀`: its states are a tree and a memory,
and a step at a call is the activation of the tree at the call; it fails at a tree without an
activation. -/
noncomputable def treeSys (ρ : ParamVal) (t₀ : GTree S I) (m₀ : Mem S) :
    Sys (GTree S I × Mem S) (CvCall I) (CvOut I) where
  init := (t₀, m₀)
  step x a := if h : ∃ μ, TreeAct ρ x.1 x.2 a μ then liftPMF (Classical.choose h) else SPComp.fail

/-- A step of the system of a tree at an activation. -/
theorem treeSys_step_of_act {ρ : ParamVal} {t₀ t : GTree S I} {m₀ m : Mem S} {a : CvCall I}
    {μ : PMF ((GTree S I × Mem S) × CvOut I)} (h : TreeAct ρ t m a μ) :
    (treeSys ρ t₀ m₀).step (t, m) a = liftPMF μ := by
  have hex : ∃ μ, TreeAct ρ t m a μ := ⟨μ, h⟩
  simp only [treeSys, hex, ↓reduceDIte]
  rw [(Classical.choose_spec hex).unique h]

/-! ## Adequacy -/

/-- `SPComp.map` of a lifted distribution is the lift of its image. -/
theorem spcomp_map_liftPMF {α β : Type} (f : α → β) (p : PMF α) :
    SPComp.map f (liftPMF p) = liftPMF (p.map f) :=
  liftPMF_bind_pure p f

/-- The run of an effect followed by a continuation, through `opRun`. -/
theorem runL_liftBind (ρ : ParamVal) {α : Type} (op : CvOp S (ImpSig.empty S))
    (k : op.Res → Prog S (ImpSig.empty S) α) (h : HSt S) :
    runL ρ (.liftBind op k) h = (opRun ρ op h).bind fun x => runL ρ (k x.1) x.2 := by
  unfold runL opRun
  erw [Prog.run_liftBind, OracleAdv.run_bind, PMF.bind_map]
  rfl

/-- An effect appends its events to the events of the handler state. -/
theorem opRun_evs {ρ : ParamVal} {op : CvOp S (ImpSig.empty S)} {h : HSt S}
    {x : op.Res × HSt S} (hx : x ∈ (opRun ρ op h).support) : x.2.2 = h.2 ++ op.evs := by
  cases op <;>
    simp_all only [opRun, memH, OracleAdv.run, PMF.support_map, PMF.support_bind,
      PMF.mem_support_iff, ne_eq, PMF.support_pure, Set.mem_image, Set.mem_iUnion,
      Set.mem_singleton_iff, exists_prop, Prod.exists, Prod.mk.injEq, and_true, exists_const,
      exists_eq_right, CvOp.evs, List.append_nil, Set.image_singleton, Set.iUnion_of_empty,
      Set.image_empty, Set.mem_empty_iff_false] <;>
    (obtain ⟨_, _, rfl⟩ := hx; rfl)

section Adequacy

variable (ρ : ParamVal) (enc : ExportEnc S I) (G : Game S I)

/-- The end of the segment of the pending program of the call `a` at the indices `ι` from the
seed `s`, at an outcome of the run of the program: the output of the call and the tree waiting
for the next call, with the final handler state. -/
noncomputable def Pkg.segFin (s : TreeSt I) (a : CvCall I) (ι : IdxEnv)
    (x : (Out S × HSt S) × Unit) : (CvOut I × GTree S I) × HSt S :=
  ((enc.outMsg a x.1.1 x.1.2.2,
    G.tree ρ enc (s.after a ι (x.1.1.1.map (enc.res a.1)) x.1.1.2, .idle)), x.1.2)

/-- **The segment of a pending program** runs as the program: from a handler state whose events
are those of the seed, the segment of the tree running `p` gives the image of the run of `p`
under `Pkg.segFin`. -/
theorem Pkg.segRun_run (s : TreeSt I) (a : CvCall I) (ι : IdxEnv) :
    ∀ (p : Prog S (ImpSig.empty S) (Out S)) (h : HSt S) (evs : List (S.EvName × List (Val S))),
      h.2 = evs →
        SegRun ρ (G.tree ρ enc (s, .run a ι p evs)) h ((runL ρ p h).map (G.segFin ρ enc s a ι))
  | .pure out, h, evs, he => by
    subst he
    have hr : (runL ρ (.pure out : Prog S (ImpSig.empty S) (Out S)) h).map
        (G.segFin ρ enc s a ι) = PMF.pure ((enc.outMsg a out h.2,
          G.tree ρ enc (s.after a ι (out.1.map (enc.res a.1)) out.2, .idle)), h) := by
      simp only [runL, Prog.run, OracleAdv.run, PMF.pure_map]
      rfl
    rw [hr]
    exact SegRun.send (k := fun _ => G.tree ρ enc (s.after a ι (out.1.map (enc.res a.1)) out.2,
      .idle)) h (G.shape'_tree ρ enc _)
  | .liftBind op k, h, evs, he => by
    erw [runL_liftBind, PMF.map_bind]
    exact SegRun.op (k := fun r => G.tree ρ enc (s, .run a ι (k r) (evs ++ op.evs)))
      (D := fun r h' => (runL ρ (k r) h').map (G.segFin ρ enc s a ι)) h
      (G.shape'_tree ρ enc _) fun x hx =>
        Pkg.segRun_run s a ι (k x.1) x.2 _ (by rw [opRun_evs hx, he])

/-- The seed of a configuration of the game of a package. -/
def Pkg.seedOf (c : CvConf (G.game ρ enc)) : TreeSt I :=
  ⟨c.st.1.avail, c.st.1.started, c.used, c.stopped⟩

/-- The state of the system of the tree of a package at a configuration of its game: the tree
waiting at the seed of the configuration, and its memory. -/
noncomputable def Pkg.treeOf (c : CvConf (G.game ρ enc)) : GTree S I × Mem S :=
  (G.tree ρ enc (G.seedOf ρ enc c, .idle), c.st.1.mem)

/-- A refused call of the game, as the system of the tree. -/
theorem Pkg.treeOf_step_refused (c : CvConf (G.game ρ enc)) (a : CvCall I)
    (hb : (G.game ρ enc).blocked c a = true)
    (hs : SegRun ρ (G.tree ρ enc (G.seedOf ρ enc c, .dispatch a)) (c.st.1.mem, [])
      (PMF.pure (((none, []), G.tree ρ enc (G.seedOf ρ enc c, .idle)), (c.st.1.mem, [])))) :
    SPComp.map (fun p => (G.treeOf ρ enc p.1, p.2)) ((G.game ρ enc).sys.step c a) =
      (treeSys ρ (G.tree ρ enc (G.treeInit, .idle)) G.initMem).step (G.treeOf ρ enc c) a := by
  have hact : TreeAct ρ (G.treeOf ρ enc c).1 (G.treeOf ρ enc c).2 a
      (PMF.pure (G.treeOf ρ enc c, ((none, []) : CvOut I))) :=
    ⟨_, _, G.shape'_tree ρ enc _, hs, by rw [PMF.pure_map]; rfl⟩
  rw [treeSys_step_of_act hact, ← liftPMF_pure]
  simp [CvGame.sys, CvGame.kernel_blocked _ _ _ hb, SPComp.map, CvGame.next, CvGame.out]

/-- **Adequacy, one step.** The state map `Pkg.treeOf` commutes with the steps of the game of a
package and of the system of its tree. -/
theorem Pkg.treeOf_step (c : CvConf (G.game ρ enc)) (a : CvCall I) :
    SPComp.map (fun p => (G.treeOf ρ enc p.1, p.2)) ((G.game ρ enc).sys.step c a) =
      (treeSys ρ (G.tree ρ enc (G.treeInit, .idle)) G.initMem).step (G.treeOf ρ enc c) a := by
  by_cases hsu : (c.stopped || c.used a.1 a.2.1) = true
  · exact G.treeOf_step_refused ρ enc c a (by simp [CvGame.blocked, hsu]) <| SegRun.send _ <|
      G.shape'_tree_dispatch_refuse ρ enc _ a (by simp [Pkg.treeNext, Pkg.seedOf, hsu])
  have hsu' : (c.stopped || c.used a.1 a.2.1) = false := by simpa using hsu
  rcases hi : G.inst? ρ c.st.1.avail a.1 (enc.idx a.1 a.2.1) with _ | ⟨ι, xs, b⟩
  · exact G.treeOf_step_refused ρ enc c a (by simp [CvGame.blocked, hsu', Pkg.den, hi]) <|
      SegRun.send _ <| G.shape'_tree_dispatch_refuse ρ enc _ a
        (by simp [Pkg.treeNext, Pkg.seedOf, hsu', hi])
  rcases hg : G.guard? ρ c.st.1.avail a.1 (enc.idx a.1 a.2.1) with _ | ⟨ιg, g⟩
  · exact G.treeOf_step_refused ρ enc c a
      (by simp [CvGame.blocked, hsu', Pkg.den, hi, Pkg.guardOk, hg]) <| SegRun.send _ <|
        G.shape'_tree_dispatch_refuse ρ enc _ a (by simp [Pkg.treeNext, Pkg.seedOf, hsu', hi, hg])
  have hdisp : ITree.shape' (G.tree ρ enc (G.seedOf ρ enc c, .dispatch a)) =
      ⟨.query (.inr (.guard (G.init.map Prod.fst) ιg ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2))
        g)), fun (ok : Bool) => G.tree ρ enc
        (if ok then (G.seedOf ρ enc c,
          .run a ι (G.callProg ρ c.st.1.started ι xs (enc.arg a.1 a.2.2) b) [])
        else (G.seedOf ρ enc c, .reject))⟩ :=
    G.shape'_tree_dispatch_guard ρ enc hsu' hi hg
  have hab : G.argBinds ρ c.st.1.avail a.1 (enc.idx a.1 a.2.1) (enc.arg a.1 a.2.2) =
      (xs.map Prod.fst).zip (enc.arg a.1 a.2.2) := by
    simp [Pkg.argBinds, hi]
  by_cases hok : ((c.st.1.mem.erase (G.init.map Prod.fst)).write ιg.vals
      ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2))).guardHolds ιg g = true
  · have hb : (G.game ρ enc).blocked c a = false := by
      simp [CvGame.blocked, hsu', Pkg.den, hi, Pkg.guardOk, hg, hab, hok]
    have hseg := G.segRun_run ρ enc (G.seedOf ρ enc c) a ι
      (G.callProg ρ c.st.1.started ι xs (enc.arg a.1 a.2.2) b) (c.st.1.mem, []) [] rfl
    have hact : TreeAct ρ (G.treeOf ρ enc c).1 (G.treeOf ρ enc c).2 a
        (((runL ρ (G.callProg ρ c.st.1.started ι xs (enc.arg a.1 a.2.2) b)
          (c.st.1.mem, [])).map (G.segFin ρ enc (G.seedOf ρ enc c) a ι)).map
            fun x => ((x.1.2, x.2.1), x.1.1)) :=
      ⟨_, _, G.shape'_tree ρ enc _, SegRun.guard _ hdisp (by simpa [hok, Pkg.treeOf] using hseg),
        rfl⟩
    rw [G.sys_step_unblocked ρ enc c a hb hi, spcomp_map_liftPMF, treeSys_step_of_act hact,
      PMF.map_comp, PMF.map_comp]
    congr 2
  · refine G.treeOf_step_refused ρ enc c a
      (by simp [CvGame.blocked, hsu', Pkg.den, hi, Pkg.guardOk, hg, hab, hok]) ?_
    refine SegRun.guard _ hdisp ?_
    simp only [hok]
    exact SegRun.send (k := fun _ => G.tree ρ enc (G.seedOf ρ enc c, .idle)) _
      (G.shape'_tree ρ enc _)

/-- **Adequacy.** The game of a package and the system of its tree from the initial seed and
the initial memory realize each other at distance `0`. -/
theorem Pkg.realizes_treeSys :
    Realizes (G.game ρ enc).sys (treeSys ρ (G.tree ρ enc (G.treeInit, .idle)) G.initMem)
      fun _ _ => 0 :=
  realizes_zero_of_stepMap _ _ (G.treeOf ρ enc) rfl (G.treeOf_step ρ enc)

/-- **Equal trees give realization at distance `0`.** Two games whose trees from their initial
seeds are equal and whose initial memories are equal realize each other at distance `0`. -/
theorem Pkg.realizes_of_tree_eq (G' : Game S I)
    (ht : G.tree ρ enc (G.treeInit, .idle) = G'.tree ρ enc (G'.treeInit, .idle))
    (hm : G.initMem = G'.initMem) :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  have h₁ := G.realizes_treeSys ρ enc
  have h₂ := G'.realizes_treeSys ρ enc
  rw [ht, hm] at h₁
  simpa using h₁.trans fun ζ => (h₂ ζ).symm

end Adequacy

/-! ## Bisimulations and a pass -/

section Bisim

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **A bisimulation of the coalgebras of two packages**: a relation on seeds whose related seeds
have layers of the same shape with related children. -/
def Pkg.TreeBisim (P P' : Pkg S Imp I)
    (R : TreeSt I × TreeStage S Imp I → TreeSt I × TreeStage S Imp I → Prop) : Prop :=
  ∀ x y, R x y → ∃ (sh : (ITree.ViewPoly (TreeSig S Imp I) Empty).A)
    (cx cy : (ITree.ViewPoly (TreeSig S Imp I) Empty).B sh → TreeSt I × TreeStage S Imp I),
      P.treeNext ρ enc x = ⟨sh, cx⟩ ∧ P'.treeNext ρ enc y = ⟨sh, cy⟩ ∧ ∀ d, R (cx d) (cy d)

/-- **Bisimilar seeds have equal trees.** -/
theorem Pkg.tree_eq_of_bisim {P P' : Pkg S Imp I}
    {R : TreeSt I × TreeStage S Imp I → TreeSt I × TreeStage S Imp I → Prop}
    (hR : P.TreeBisim ρ enc P' R) (x y : TreeSt I × TreeStage S Imp I) (hxy : R x y) :
    P.tree ρ enc x = P'.tree ρ enc y := by
  refine ITree.bisim (fun t t' => ∃ x y, R x y ∧ t = P.tree ρ enc x ∧ t' = P'.tree ρ enc y)
    ?_ _ _ ⟨x, y, hxy, rfl, rfl⟩
  rintro _ _ ⟨x, y, hxy, rfl, rfl⟩
  obtain ⟨sh, cx, cy, hx, hy, hc⟩ := hR x y hxy
  refine ⟨sh, fun d => P.tree ρ enc (cx d), fun d => P'.tree ρ enc (cy d), ?_, ?_,
    fun d => ⟨_, _, hc d, rfl, rfl⟩⟩
  · rw [Pkg.shape'_tree, hx]
    rfl
  · rw [Pkg.shape'_tree, hy]
    rfl

/-- Mapping the bodies by a map that keeps their lowerings keeps the coalgebra of a package. -/
theorem Pkg.treeNext_mapBody (P : Pkg S Imp I) (T : Body S Imp → Body S Imp)
    (hT : ∀ b ι, (T b).lower ρ ι = b.lower ρ ι) :
    (P.mapBody T).treeNext ρ enc = P.treeNext ρ enc := by
  funext x
  rcases x with ⟨s, _ | a | _ | ⟨a, ι, _ | ⟨op, k⟩, evs⟩⟩
  · rfl
  · simp only [Pkg.treeNext, Pkg.inst?_mapBody, Pkg.guard?_mapBody]
    rcases P.inst? ρ s.avail a.1 (enc.idx a.1 a.2.1) with _ | ⟨ι, xs, b⟩ <;>
      rcases P.guard? ρ s.avail a.1 (enc.idx a.1 a.2.1) with _ | ⟨ιg, g⟩ <;>
      simp [Pkg.callProg, hT]
    rfl
  all_goals rfl

/-- **Body maps keeping lowerings are bisimulations** at the identity relation. -/
theorem Pkg.treeBisim_mapBody (P : Pkg S Imp I) (T : Body S Imp → Body S Imp)
    (hT : ∀ b ι, (T b).lower ρ ι = b.lower ρ ι) : P.TreeBisim ρ enc (P.mapBody T) Eq := by
  rintro x _ rfl
  refine ⟨(P.treeNext ρ enc x).1, (P.treeNext ρ enc x).2, (P.treeNext ρ enc x).2,
    (Sigma.eta _).symm, ?_, fun _ => rfl⟩
  rw [P.treeNext_mapBody ρ enc T hT]
  exact (Sigma.eta _).symm

/-- **A game and its bodies mapped by a map keeping lowerings** realize each other at distance
`0`, through the equality of their trees. -/
theorem Pkg.realizes_mapBody_of_tree (G : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S))
    (hT : ∀ b ι, (T b).lower ρ ι = b.lower ρ ι) :
    Realizes (G.game ρ enc).sys ((G.mapBody T).game ρ enc).sys fun _ _ => 0 :=
  G.realizes_of_tree_eq ρ enc (G.mapBody T)
    (G.tree_eq_of_bisim ρ enc (G.treeBisim_mapBody ρ enc T hT) _ _ rfl) rfl

/-- **The hybrid resolution pass through trees.** At a valuation with `ρ k = 0`, a game and the
game with its hybrids over `k` resolved to their second branches have equal trees, so they
realize each other at distance `0`. -/
theorem Pkg.realizes_resolve_false_of_tree (G : Game S I) (k : ParamId) (hk : ρ k = 0) :
    Realizes (G.game ρ enc).sys ((G.mapBody (Body.resolve k false)).game ρ enc).sys
      fun _ _ => 0 :=
  G.realizes_mapBody_of_tree ρ enc _ fun b ι =>
    Body.lower_resolve ρ ι k false b fun i _ => by simp [hk]

end Bisim

end CatCrypt.GameLang
