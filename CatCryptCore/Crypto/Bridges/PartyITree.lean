/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCTransparent
public import CatCryptCore.Crypto.Party.Prog
public import CatCryptCore.Crypto.UCMonad.StateTITreeNCompose
public import CatCryptCore.Crypto.UCMonad.StrategyToConcurrent

/-!
# Reactive systems and party programs as bounded interaction trees

A reactive system `UCTransparent.Sys τ E O` (a Mealy machine over `SPComp`) run against an
environment `UCTransparent.Strat ζ E O` for `k` activations is a bounded interaction tree
`ITreeN (2 * k) (partySig ζ E O) α` whose visible events are the queries of the system to
the environment: per activation, the event `next z` asks for the next input (response: the
new environment state and the input `e : E`), and after the system step the event `out z o`
hands over the output `o : O` (response: the new environment state). The handler
`envHandler Z` answers these events by `Z.next` and `Z.obs`. The handler of an `ITreeN` is
stateless, so the environment state `ζ` travels in the events and responses.

Hancock–Setzer reading. An `EventSig` is a container (a type of events and, for each event,
a type of responses); `ITreeN n E` is the free monad on that container, cut at depth `n`
with `SPComp` steps, and a party program `ProgE Op E O` is the free monad on its local
operations plus `recv`/`send`. The environment interface `partySig ζ E O` is the container
whose events are the two halves of an activation; a handler of it is exactly the pair
`(Strat.next, Strat.obs)` of an environment. `Sys.toITreeN` unrolls the Mealy machine along
this container, two events per activation (the activation discipline), and
`Party.Prog.toITreeN` composes it with the denotation `Party.Prog.toSys`.

## Main definitions

* `partySig ζ E O`, `envHandler Z`: the activation interface and the handler of an
  environment.
* `Sys.runTree S ret k z t`: `k` activations of `S` from system state `t` and environment
  state `z`, returning `ret` of the final environment and system states.
* `Sys.toITreeN S k`, `Sys.toStateful S k`, `Party.Prog.toITreeN p k`: the run from the
  initial system state, returning the environment state, as a plain and as a stateful tree.
* `Party.ProgE.toITreeN run k z p`: the direct translation of a party program by recursion on
  the program (the phases `awaitT`, `emitT`), with each local operation `q` the step `run q`.

## Main results

* `flattenAll_runTree`: the run of the tree under `envHandler Z` is the joint run
  `UCTransparent.loop`.
* `view_eq_flattenAll`, `Party.Prog.view_eq_flattenAll`: the view of `Z` is the run of the
  translated tree under `envHandler Z`.
* `adv_le_sdistITreeN`: the advantage of an environment between two systems is at most the
  `sdistITreeN` of their translations at its handler.
* `sdistITreeN_le_of_realizes`, `realizes_const_iff_sdistITreeN`: a realization with constant
  bound `ε` holds iff, for every environment, the translations are at `sdistITreeN` at most `ε`
  at its handler.
* `UCEmulatesConcurrentStateful_of_realizes`, `Party.Prog.realizes_of_sdistITreeN`: the two
  directions as concurrent-UC statements.
* `Party.Prog.toITreeN_direct_eq`, `Party.Prog.view_eq_flattenAll_direct`: the direct
  translation of a party program is its translation through `Prog.toSys`, so its run under
  `envHandler Z` is the view of `Z`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Bridges.PartyITree

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open UCMonad.ITreeNUC UCMonad.StateTITreeN UCMonad.StateTITreeNCompose
open scoped ENNReal

variable {τ υ ζ E O α β : Type}

/-! ## The activation interface -/

/-- The events of the activation interface: ask the environment in state `z` for the next
input, or hand it the output `o`. -/
inductive PartyEv (ζ O : Type) : Type where
  /-- Ask for the next input. -/
  | next (z : ζ)
  /-- Hand over an output. -/
  | out (z : ζ) (o : O)

/-- The responses of the activation interface: the new environment state with the input,
or the new environment state. -/
abbrev PartyEv.Resp (ζ E O : Type) : PartyEv ζ O → Type
  | .next _ => ζ × E
  | .out _ _ => ζ

/-- The activation interface as an interaction signature (a container). -/
abbrev partySig (ζ E O : Type) : EventSig where
  Event := PartyEv ζ O
  Resp := PartyEv.Resp ζ E O

/-- The handler of an environment: `next` answers by `Z.next`, `out` by `Z.obs`. -/
noncomputable def envHandler (Z : Strat ζ E O) :
    ∀ e : (partySig ζ E O).Event, SPComp ((partySig ζ E O).Resp e)
  | .next z => Z.next z
  | .out z o => Z.obs z o

/-! ## The translation -/

/-- `k` activations of `S` from environment state `z` and system state `t`, as an
interaction tree of depth `2 * k`, returning `ret` of the final states. -/
noncomputable def _root_.CatCrypt.Crypto.UCTransparent.Sys.runTree (S : Sys τ E O)
    (ret : ζ → τ → α) : (k : ℕ) → ζ → τ → ITreeN (2 * k) (partySig ζ E O) α
  | 0, z, t => ITreeN.done 0 (ret z t)
  | k + 1, z, t =>
    ITreeN.vis (2 * k + 1) (PartyEv.next z) fun (r : ζ × E) =>
      (SPComp.bind (S.step t r.2) fun p =>
        ITreeN.vis (2 * k) (PartyEv.out r.1 p.2) fun (z' : ζ) => S.runTree ret k z' p.1 :
        SPComp (ITreeNStep (2 * k) (partySig ζ E O) α))

/-- The run of `S` for `k` activations from its initial state, returning the final
environment state. -/
noncomputable def _root_.CatCrypt.Crypto.UCTransparent.Sys.toITreeN (S : Sys τ E O) (k : ℕ)
    (z : ζ) : ITreeN (2 * k) (partySig ζ E O) ζ :=
  S.runTree (fun z' _ => z') k z S.init

/-- The run of `S` as a stateful tree over the environment state, with output `()`. -/
noncomputable def _root_.CatCrypt.Crypto.UCTransparent.Sys.toStateful (S : Sys τ E O)
    (k : ℕ) : Unit → StatefulITreeN ζ (2 * k) (partySig ζ E O) (Unit ⊕ Empty) :=
  fun _ z => S.runTree (fun z' _ => ((Sum.inl () : Unit ⊕ Empty), z')) k z S.init

/-! ## The run of the translation -/

/-- **The run of the tree is the joint run.** Under the handler of `Z`, the tree of `k`
activations runs as `UCTransparent.loop` followed by `ret`. -/
theorem flattenAll_runTree (S : Sys τ E O) (bad : τ → Bool) (Z : Strat ζ E O)
    (ret : ζ → τ → α) : ∀ k z t b,
      ITreeN.flattenAll (envHandler Z) (2 * k) (S.runTree ret k z t) =
        SPComp.map (fun c => ret c.1 c.2.1) (loop S bad Z k (z, t, b)) := by
  intro k
  induction k with
  | zero =>
    intro z t b
    change SPComp.pure (ret z t) = SPComp.map _ (SPComp.pure _)
    rw [SPComp.map_pure]
  | succ k ih =>
    intro z t b
    change ITreeN.flattenAll (envHandler Z) (2 * k + 1 + 1) (ITreeN.vis (2 * k + 1) _ _) = _
    refine (flattenAll_vis (envHandler Z) (2 * k + 1) (PartyEv.next z) _).trans ?_
    simp only [loop, SPComp.map, SPComp.bind_assoc]
    congr 1; funext r
    refine (UCMonad.StrategyToConcurrent.flattenAll_SPCompBind (envHandler Z) (2 * k)
      (S.step t r.2) _).trans ?_
    congr 1; funext p
    refine (flattenAll_vis (envHandler Z) (2 * k) (PartyEv.out r.1 p.2) _).trans ?_
    congr 1; funext z'
    exact ih z' p.1 _

/-- The run of the tree from the initial states of `S` and `Z` is the run of `Z` against `S`
followed by `ret`. -/
theorem flattenAll_runTree_init (S : Sys τ E O) (Z : Strat ζ E O) (ret : ζ → τ → α) :
    ITreeN.flattenAll (envHandler Z) (2 * Z.rounds) (S.runTree ret Z.rounds Z.init S.init) =
      SPComp.map (fun c => ret c.1 c.2.1) (run S (fun _ => false) Z) :=
  flattenAll_runTree S _ Z ret _ _ _ _

/-- **The view is the run of the translation.** -/
theorem view_eq_flattenAll (S : Sys τ E O) (Z : Strat ζ E O) :
    view S Z = ITreeN.flattenAll (envHandler Z) (2 * Z.rounds) (S.toITreeN Z.rounds Z.init) :=
  (flattenAll_runTree_init S Z (fun z _ => z)).symm

/-! ## Distances -/

/-- The advantage of an environment between two systems is at most the `sdistITreeN` of
their translations at its handler. -/
theorem adv_le_sdistITreeN (R : Sys τ E O) (I : Sys υ E O) (Z : Env (Strat ζ E O) ζ) :
    adv R I Z ≤ sdistITreeN (2 * Z.input.rounds) (partySig ζ E O) (envHandler Z.input)
      (R.toITreeN Z.input.rounds) (I.toITreeN Z.input.rounds) := by
  unfold adv Env.gap
  rw [view_eq_flattenAll R, view_eq_flattenAll I]
  exact sdist_le_of_forall
    (f := fun z => ITreeN.flattenAll (envHandler Z.input) _ (R.toITreeN Z.input.rounds z))
    (g := fun z => ITreeN.flattenAll (envHandler Z.input) _ (I.toITreeN Z.input.rounds z))
    le_rfl Z.dist Z.input.init Z.heap

/-- A realization with constant bound `ε` bounds the `sdistITreeN` at the handler of any
environment of the translations, for any start map and any post-processing of the final
environment state. -/
theorem sdistITreeN_le_of_realizes (R : Sys τ E O) (I : Sys υ E O) {ε : ℝ≥0∞}
    (h : Realizes R I (fun _ _ => ε)) (Z : Strat ζ E O) (ret : ζ → α) (start : β → ζ) :
    sdistITreeN (2 * Z.rounds) (partySig ζ E O) (envHandler Z)
      (fun b => R.runTree (fun z _ => ret z) Z.rounds (start b) R.init)
      (fun b => I.runTree (fun z _ => ret z) Z.rounds (start b) I.init) ≤ ε := by
  refine iSup_le fun D => iSup_le fun b => iSup_le fun h₀ => ?_
  have hZ := h ζ ⟨{ Z with init := start b }, h₀, fun z => D (ret z)⟩
  have hR := flattenAll_runTree_init R { Z with init := start b } (fun z _ => ret z)
  have hI := flattenAll_runTree_init I { Z with init := start b } (fun z _ => ret z)
  change ITreeN.flattenAll (envHandler Z) _ _ = _ at hR hI
  grind [Env.gap, view, SPComp.map]

/-- **Realization is the `ITreeN` distance.** Realization with constant bound `ε` holds iff,
for every environment, the translations are at `sdistITreeN` at most `ε` at its handler. -/
theorem realizes_const_iff_sdistITreeN (R : Sys τ E O) (I : Sys υ E O) (ε : ℝ≥0∞) :
    Realizes R I (fun _ _ => ε) ↔ ∀ (ζ : Type) (Z : Strat ζ E O),
      sdistITreeN (2 * Z.rounds) (partySig ζ E O) (envHandler Z)
        (R.toITreeN Z.rounds) (I.toITreeN Z.rounds) ≤ ε := by
  constructor
  · intro h ζ Z
    exact sdistITreeN_le_of_realizes R I h Z id id
  · intro h ζ Z
    exact le_trans (adv_le_sdistITreeN R I Z) (h ζ Z.input)

/-- **Concurrent UC from realization.** A realization with constant bound `ε` gives, at the
handler of every environment, the concurrent UC emulation of the stateful translations. -/
theorem UCEmulatesConcurrentStateful_of_realizes (R : Sys τ E O) (I : Sys υ E O)
    {ε : ℝ≥0∞} (h : Realizes R I (fun _ _ => ε)) (Z : Strat ζ E O) :
    UCEmulatesConcurrentStateful (envHandler Z) (2 * Z.rounds) ε
      (R.toStateful Z.rounds) (I.toStateful Z.rounds) :=
  UCEmulatesConcurrentStateful_of_sdistITreeN _ _
    (sdistITreeN_le_of_realizes R I h Z (fun z => ((Sum.inl () : Unit ⊕ Empty), z)) Prod.snd)

/-! ## Party programs -/

/-- The run of a party program for `k` activations, through its denotation `Prog.toSys`. -/
noncomputable def _root_.CatCrypt.Crypto.Party.Prog.toITreeN {γ : Type}
    (p : Party.Prog E O γ) (k : ℕ) (z : ζ) : ITreeN (2 * k) (partySig ζ E O) ζ :=
  (Party.Prog.toSys p).toITreeN k z

/-- The view of an environment against a party program is the run of its translation. -/
theorem _root_.CatCrypt.Crypto.Party.Prog.view_eq_flattenAll {γ : Type}
    (p : Party.Prog E O γ) (Z : Strat ζ E O) :
    view (Party.Prog.toSys p) Z =
      ITreeN.flattenAll (envHandler Z) (2 * Z.rounds) (p.toITreeN Z.rounds Z.init) :=
  PartyITree.view_eq_flattenAll _ Z

/-- **`ITreeN` bounds apply to party programs.** Bounds `ε` on the `sdistITreeN` of the
translations of two party programs at the handler of every environment give the
realization of their denotations with bound `ε`. -/
theorem _root_.CatCrypt.Crypto.Party.Prog.realizes_of_sdistITreeN {γ δ : Type}
    (p : Party.Prog E O γ) (q : Party.Prog E O δ) {ε : ℝ≥0∞}
    (h : ∀ (ζ : Type) (Z : Strat ζ E O),
      sdistITreeN (2 * Z.rounds) (partySig ζ E O) (envHandler Z)
        (p.toITreeN Z.rounds) (q.toITreeN Z.rounds) ≤ ε) :
    Realizes (Party.Prog.toSys p) (Party.Prog.toSys q) (fun _ _ => ε) :=
  (realizes_const_iff_sdistITreeN _ _ ε).2 h

/-! ## The direct translation of party programs -/

section Direct

variable {Op γ : Type}

/-- The emit phase of the direct translation: the local operations of the program, each run
by `run` as a step in `SPComp`, up to its next `send o`, which continues with `out o` at the
rest; a return, a `recv` or a failure fails. -/
noncomputable def emitT (run : Op → SPComp ℕ) (out : O → Party.ProgE Op E O α → SPComp γ) :
    Party.ProgE Op E O α → SPComp γ
  | .ret _ => SPComp.fail
  | .recv _ => SPComp.fail
  | .send o q => out o q
  | .opN q f => SPComp.bind (run q) fun m => emitT run out (f m)
  | .fail => SPComp.fail

/-- The await phase of the direct translation on the input `e`: the local operations up to the
next `recv`, which is fed `e` and continues in the emit phase; a return, a `send` or a failure
fails. -/
noncomputable def awaitT (run : Op → SPComp ℕ) (e : E)
    (out : O → Party.ProgE Op E O α → SPComp γ) : Party.ProgE Op E O α → SPComp γ
  | .ret _ => SPComp.fail
  | .recv f => emitT run out (f e)
  | .send _ _ => SPComp.fail
  | .opN q f => SPComp.bind (run q) fun m => awaitT run e out (f m)
  | .fail => SPComp.fail

/-- **The direct translation of a party program.** `k` activations of `p` from environment
state `z`, by recursion on the program within each activation: an activation is the visible
event `next z`, whose response `(z₁, e)` is fed to the first `recv` of `p` after its local
operations, and the visible event `out z₁ o` at the following `send o`; each local operation
`q` is the step `run q` of `SPComp`. The tree returns the final environment state. The handler
of an `ITreeN` is stateless, so the environment state travels in the events. -/
noncomputable def _root_.CatCrypt.Crypto.Party.ProgE.toITreeN (run : Op → SPComp ℕ) :
    (k : ℕ) → ζ → Party.ProgE Op E O α → ITreeN (2 * k) (partySig ζ E O) ζ
  | 0, z, _ => ITreeN.done 0 z
  | k + 1, z, p =>
    ITreeN.vis (2 * k + 1) (PartyEv.next z) fun (r : ζ × E) =>
      (awaitT run r.2 (fun o q =>
        (ITreeN.vis (2 * k) (PartyEv.out r.1 o) fun (z' : ζ) =>
          Party.ProgE.toITreeN run k z' q :
          SPComp (ITreeNStep (2 * k) (partySig ζ E O) ζ))) p :
        SPComp (ITreeNStep (2 * k) (partySig ζ E O) ζ))

/-- The emit phase of the direct translation of a party program is its emit phase through
the classical handler, failing on return. -/
theorem emitT_eq_emitK (out : O → Party.Prog E O α → SPComp γ) (p : Party.Prog E O α) :
    emitT id out p = Party.Prog.emitK out (fun _ => SPComp.fail) p := by
  induction p with
  | opN q f ih => simp only [emitT, ih]; rfl
  | _ => rfl

/-- The await phase of the direct translation of a party program is its await phase through
the classical handler, failing on return. -/
theorem awaitT_eq_awaitK (e : E) (out : O → Party.Prog E O α → SPComp γ)
    (p : Party.Prog E O α) :
    awaitT id e out p =
      Party.Prog.awaitK e out (fun _ => SPComp.fail) (fun _ => SPComp.fail) p := by
  induction p with
  | recv f => exact emitT_eq_emitK out (f e)
  | opN q f ih => simp only [awaitT, ih]; rfl
  | _ => rfl

/-- **The direct translation agrees with the translation through `Prog.toSys`.** For a party
program, the direct translation with the sampling operations run as themselves is the tree of
the run of its denotation. -/
theorem _root_.CatCrypt.Crypto.Party.Prog.toITreeN_direct_eq (p : Party.Prog E O α) (k : ℕ)
    (z : ζ) : Party.ProgE.toITreeN id k z p = p.toITreeN k z := by
  change _ = Sys.runTree (Party.Prog.toSys p) _ k z p
  generalize hS : Party.Prog.toSys p = S
  have hstep : S.step = Party.Prog.act := by subst hS; rfl
  clear hS
  induction k generalizing z p with
  | zero => rfl
  | succ k ih =>
    change ITreeN.vis (2 * k + 1) _ _ = ITreeN.vis (2 * k + 1) _ _
    congr 1
    funext r
    rw [hstep, Party.Prog.act_def, Party.Prog.stepWith_def]
    erw [awaitT_eq_awaitK]
    let g := fun c : Party.Prog E O α × O =>
      (ITreeN.vis (2 * k) (PartyEv.out r.1 c.2) fun z' =>
        S.runTree (fun z' _ => z') k z' c.1 : SPComp (ITreeNStep (2 * k) (partySig ζ E O) ζ))
    refine Eq.trans ?_ (Party.ProgE.bind_awaitK Party.Prog.handler Party.Prog.handler_lawful r.2
      (fun o q => SPComp.pure (q, o)) (fun _ => SPComp.fail) (fun _ => SPComp.fail) g p).symm
    change Party.ProgE.awaitK Party.Prog.handler r.2 _ _ _ p =
      Party.ProgE.awaitK Party.Prog.handler r.2 _ _ _ p
    congr 1
    · funext o q
      simp only [Party.Prog.handler, ih]
      exact (SPComp.pure_bind (q, o) g).symm
    · funext a
      exact (SPComp.fail_bind g).symm
    · funext a
      exact (SPComp.fail_bind g).symm

/-- The run of the direct translation under the handler of `Z` is the view of `Z` against the
denotation of the program. -/
theorem _root_.CatCrypt.Crypto.Party.Prog.view_eq_flattenAll_direct (p : Party.Prog E O α)
    (Z : Strat ζ E O) :
    view (Party.Prog.toSys p) Z =
      ITreeN.flattenAll (envHandler Z) (2 * Z.rounds)
        (Party.ProgE.toITreeN id Z.rounds Z.init p) := by
  grind [Party.Prog.toITreeN_direct_eq, Party.Prog.view_eq_flattenAll]

end Direct

end CatCrypt.Crypto.Bridges.PartyITree
