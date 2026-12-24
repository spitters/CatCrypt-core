/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Bridges.PartyITree
public import CatCryptCore.Crypto.Choreography.InstrChoreoConcIndep
public import CatCryptCore.Crypto.Choreography.SUCtoUC
public import CatCryptCore.Crypto.Choreography.SUCNetwork
public import CatCryptCore.Crypto.UCMonad.ConcurrentUCGeneric

/-!
# Networks over a monad as bounded interaction trees

A reactive system `SysH T τ E O` over a monad `T` run for `k` activations is a bounded
interaction tree `ITreeGN T (2 * k) (partySig ζ E O) α` over `T`, whose visible events are the
two halves of an activation: `next z` asks the environment for the next input, `out z o` hands
it the output. An environment `Z : EnvH T ζ E O` is the handler `envHandlerH Z` of these
events, with its state `ζ` carried in the events and responses. Flattening the tree under that
handler is the view of `Z` (`flattenAll_runTreeH`). This is the generic-monad form of
`Bridges.PartyITree`, which treats systems over `SPComp`.

An adaptive scheduler is one such handler: the concurrent emulation
`UCEmulatesConcurrentStatefulG` at the handler of an environment is emulation against that
environment, and adversarial scheduling is the quantification over the environments.

## Main definitions

* `envHandlerH Z`: the handler of the activation interface given by an environment over `T`.
* `SysH.runTreeH X ret k z t`: `k` activations of `X` as a tree of depth `2 * k` over `T`.
* `SysH.toStatefulH X k`: the run of `X` from its initial state as a stateful tree.

## Main results

* `flattenAll_runTreeH`, `flattenAll_toStatefulH`: the run of the tree under the handler of
  `Z` is the view of `Z`.
* `emulatesG_of_obsEqH`: observational equality gives concurrent emulation at distance `0` at
  the handler of every environment.
* `distSys_emulatesG_concSys`, `distSysC_emulatesG_concSysC`, `distFrag_emulatesG_projNet`:
  the projection theorems as concurrent emulations.
* `SUC.SUCEmulates.toConcurrent`: SUC emulation with a constant bound gives concurrent
  emulation at the handler of every environment, with the simulator inside the ideal tree.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.NetITree

open CatCrypt.Core CatCrypt.Crypto
open CatCrypt.Crypto.Bridges.PartyITree (PartyEv partySig envHandler)
open CatCrypt.Crypto.Choreography.Instr CatCrypt.Crypto.Choreography.Instr.Conc
open UCMonad.ITreeNUC (EventSig)
open _root_.UCMonad (UCMonadMetric)
open UCMonad.ITreeGNUC
open scoped ENNReal

/-! ## Flattening through steps of the base monad -/

section Flatten

variable {T : Type → Type} [Monad T] [LawfulMonad T] {Ev : EventSig} {α β : Type}

/-- Flattening a tree that starts with a step `m` of the base monad runs `m` first. -/
theorem flattenAll_bindBase (handler : ∀ e : Ev.Event, T (Ev.Resp e)) :
    ∀ (n : ℕ) (m : T β) (k : β → T (ITreeGNStep T n Ev α)),
      ITreeGN.flattenAll handler (n + 1) (m >>= k : T (ITreeGNStep T n Ev α)) =
        m >>= fun b => ITreeGN.flattenAll handler (n + 1) (k b) := by
  intro n
  induction n with
  | zero => intro m k; exact bind_assoc m k _
  | succ n ih =>
    intro m k
    change ITreeGN.flattenAll handler (n + 1) (ITreeGN.flatten handler (n + 1) _) = _
    rw [show ITreeGN.flatten handler (n + 1) (m >>= k : T (ITreeGNStep T (n + 1) Ev α)) =
      (m >>= fun b => ITreeGN.flatten handler (n + 1) (k b) : T (ITreeGNStep T n Ev α)) from
        bind_assoc _ _ _]
    exact ih m _

/-- Flattening a visible event runs its handler. -/
theorem flattenAll_visG (handler : ∀ e : Ev.Event, T (Ev.Resp e)) (n : ℕ) (e : Ev.Event)
    (k : Ev.Resp e → ITreeGN T n Ev α) :
    ITreeGN.flattenAll handler (n + 1) (ITreeGN.vis n e k) =
      handler e >>= fun r => ITreeGN.flattenAll handler n (k r) := by
  cases n with
  | zero => exact pure_bind _ _
  | succ n =>
    change ITreeGN.flattenAll handler (n + 1) (ITreeGN.flatten handler (n + 1) _) = _
    rw [show ITreeGN.flatten handler (n + 1) (ITreeGN.vis (n + 1) e k) =
      (handler e >>= k : T (ITreeGNStep T n Ev α)) from pure_bind _ _]
    exact flattenAll_bindBase handler n (handler e) k

end Flatten

/-! ## The network over `T` as a tree -/

section Tree

variable {T : Type → Type} [Monad T] {τ υ ζ E O α : Type}

/-- The handler of the activation interface given by an environment over `T`: `next` is
answered by `Z.next`, `out` by `Z.obs`. -/
def envHandlerH (Z : EnvH T ζ E O) :
    ∀ e : (partySig ζ E O).Event, T ((partySig ζ E O).Resp e)
  | .next z => Z.next z
  | .out z o => Z.obs z o

/-- `k` activations of `X` from environment state `z` and system state `t`, as an
interaction tree over `T` of depth `2 * k`, returning `ret` of the final states. -/
noncomputable def _root_.CatCrypt.Crypto.Choreography.Instr.Conc.SysH.runTreeH
    (X : SysH T τ E O) (ret : ζ → τ → α) :
    (k : ℕ) → ζ → τ → ITreeGN T (2 * k) (partySig ζ E O) α
  | 0, z, t => ITreeGN.done 0 (ret z t)
  | k + 1, z, t =>
    ITreeGN.vis (2 * k + 1) (PartyEv.next z) fun (r : ζ × E) =>
      ((X.step r.2).run t >>= fun p =>
        ITreeGN.vis (2 * k) (PartyEv.out r.1 p.1) fun (z' : ζ) =>
          X.runTreeH ret k z' p.2 :
        T (ITreeGNStep T (2 * k) (partySig ζ E O) α))

/-- The run of `X` from its initial state as a stateful tree over the environment state, with
output `()`. -/
noncomputable def _root_.CatCrypt.Crypto.Choreography.Instr.Conc.SysH.toStatefulH
    (X : SysH T τ E O) (k : ℕ) :
    Unit → ζ → ITreeGN T (2 * k) (partySig ζ E O) ((Unit ⊕ Empty) × ζ) :=
  fun _ z => X.runTreeH (fun z _ => ((Sum.inl () : Unit ⊕ Empty), z)) k z X.init

variable [LawfulMonad T]

/-- **The run of the tree is the view.** Under the handler of `Z`, the tree of `k`
activations of `X` runs as the view of `Z` after `k` activations, followed by `ret`. -/
theorem flattenAll_runTreeH (X : SysH T τ E O) (Z : EnvH T ζ E O) (ret : ζ → α) :
    ∀ k z t,
      ITreeGN.flattenAll (envHandlerH Z) (2 * k) (X.runTreeH (fun z _ => ret z) k z t) =
        ret <$> viewH X Z k z t := by
  intro k
  induction k with
  | zero => intro z t; exact (map_pure ret z).symm
  | succ k ih =>
    intro z t
    change ITreeGN.flattenAll (envHandlerH Z) (2 * k + 1 + 1) (ITreeGN.vis (2 * k + 1) _ _) = _
    refine (flattenAll_visG _ _ _ _).trans ?_
    simp only [viewH, map_bind]
    congr 1
    funext r
    refine (flattenAll_bindBase _ _ _ _).trans ?_
    congr 1
    funext p
    refine (flattenAll_visG _ _ _ _).trans ?_
    congr 1
    funext z'
    exact ih z' p.2

/-- The view of `Z` from the initial state of `X` is the run of the stateful tree under the
handler of `Z`. -/
theorem flattenAll_toStatefulH (X : SysH T τ E O) (Z : EnvH T ζ E O) (k : ℕ) (z : ζ) :
    ITreeGN.flattenAll (envHandlerH Z) (2 * k) (X.toStatefulH k () z) =
      (fun z' => ((Sum.inl () : Unit ⊕ Empty), z')) <$> viewH X Z k z X.init :=
  flattenAll_runTreeH X Z _ k z X.init

end Tree

/-! ## Observational equality gives emulation -/

section Emulation

variable {T : Type → Type} [UCMonadMetric T] {τ υ ζ E O : Type}

/-- **Observational equality gives concurrent emulation.** Two observationally equal systems
over `T` emulate each other at distance `0` at the handler of every environment over `T`
(concurrent UC via ITreeN). -/
theorem emulatesG_of_obsEqH {X : SysH T τ E O} {Y : SysH T υ E O} (h : ObsEqH X Y)
    (Z : EnvH T ζ E O) (k : ℕ) :
    UCEmulatesConcurrentStatefulG (envHandlerH Z) (2 * k) 0 (X.toStatefulH k)
      (Y.toStatefulH k) := by
  refine UCEmulatesConcurrentStatefulG_of_sdistITreeGN _ _ ?_
  have hf : (fun ps : Unit × ζ =>
      ITreeGN.flattenAll (envHandlerH Z) (2 * k) (X.toStatefulH k ps.1 ps.2)) =
      fun ps => ITreeGN.flattenAll (envHandlerH Z) (2 * k) (Y.toStatefulH k ps.1 ps.2) := by
    funext ps
    rw [flattenAll_toStatefulH, flattenAll_toStatefulH, h _ Z k ps.2]
  unfold sdistITreeGN
  rw [hf]
  exact le_of_eq (UCMonadMetric.ucSdist_self _)

end Emulation

/-! ## The projection theorems as concurrent emulations -/

section Projection

variable {T : Type → Type} [UCMonadMetric T] {S : InstrSig T} {P V ζ : Type}
variable [DecidableEq P] [DecidableEq V]

/-- **The projection theorem as a concurrent emulation.** The distributed system of the
projections emulates the concurrent choreography at distance `0` at the handler of every
environment (concurrent UC via ITreeN). -/
theorem distSys_emulatesG_concSys (cap : Caps P) (c : List (CAct S P V)) (hc : NoSelf c)
    (σ : P → V → ℕ) (Z : EnvH T ζ (CEv S P) (List (Obs S P))) (k : ℕ) :
    UCEmulatesConcurrentStatefulG (envHandlerH Z) (2 * k) 0
      ((distSys cap c σ).toStatefulH k) ((concSys cap c σ).toStatefulH k) :=
  emulatesG_of_obsEqH (distSys_obsEq_concSys cap c hc σ) Z k

/-- **The projection theorem with conditionals as a concurrent emulation**, under knowledge of
choice (concurrent UC via ITreeN). -/
theorem distSysC_emulatesG_concSysC (cap : Caps P) (c : List (CStm S P V)) (hc : CStm.WFs c)
    (σ : P → V → ℕ) (Z : EnvH T ζ (CEv S P) (List (Obs S P))) (k : ℕ) :
    UCEmulatesConcurrentStatefulG (envHandlerH Z) (2 * k) 0
      ((distSysC cap c σ).toStatefulH k) ((concSysC cap c σ).toStatefulH k) :=
  emulatesG_of_obsEqH (distSys_obsEq_concSysC cap c hc σ) Z k

/-- **The projection into the SUC network as a concurrent emulation.** The distributed system of
the projections emulates the SUC network of the projected parties at distance `0` at the
handler of every environment, when no program sends a handover to a malicious party
(concurrent UC via ITreeN). -/
theorem distFrag_emulatesG_projNet {Hdr : Type} (cap : Caps P) (t : List (RItem S P V))
    (σ : P → V → ℕ) (hdr : IPay S → Hdr) (ht : ∀ p, SUC.NoResTo cap (rproj p t))
    (Z : EnvH T ζ (SUC.SEv S P) (List (Obs S P))) (k : ℕ) :
    UCEmulatesConcurrentStatefulG (envHandlerH Z) (2 * k) 0
      ((SUC.distFrag cap t σ).toStatefulH k) ((SUC.projNet cap t σ hdr).toStatefulH k) :=
  emulatesG_of_obsEqH (SUC.distFrag_obsEq_projNet cap t σ hdr ht) Z k

end Projection

/-! ## Example: the echo system against an alternating environment -/

section Example

/-- The echo system over `Id`: each activation outputs its input. -/
def echoSys : SysH Id Unit Bool Bool := ⟨(), fun e => pure e⟩

/-- The environment over `Id` that sends the negation of its state and keeps the output. -/
def flipEnv : EnvH Id Bool Bool Bool := ⟨fun z => pure (z, !z), fun _ o => pure o⟩

example : ITreeGN.flattenAll (envHandlerH flipEnv) (2 * 1)
    (echoSys.runTreeH (fun z _ => z) 1 false ()) = (true : Id Bool) := by
  rfl

example : viewH echoSys flipEnv 1 false () = (true : Id Bool) := by
  rfl

example : ITreeGN.flattenAll (envHandlerH flipEnv) (2 * 3)
    (echoSys.runTreeH (fun z _ => z) 3 false ()) = viewH echoSys flipEnv 3 false () :=
  flattenAll_runTreeH echoSys flipEnv id 3 false ()

end Example

end CatCrypt.Crypto.Choreography.NetITree

/-! ## SUC emulation gives concurrent emulation -/

namespace CatCrypt.Crypto.Choreography.SUC

open CatCrypt.Core CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.Bridges.PartyITree
open _root_.UCMonad.StateTITreeNCompose (UCEmulatesConcurrentStateful)
open scoped ENNReal

variable {P Msg Hdr In Out P' Msg' Hdr' ζ : Type} [DecidableEq P] [DecidableEq P']

/-- **SUC emulation gives concurrent emulation at every environment.** SUC emulation of the
network of `π` by the network of `φ` behind the simulator `Sim` with a constant bound `ε`
gives, at the handler of every environment, the concurrent emulation of the run of the real
network by the run of the simulator over the ideal network, at distance `ε`
(concurrent UC via ITreeN). -/
theorem SUCEmulates.toConcurrent {π : P → Party SPComp P Msg In Out}
    {buf : Buffer (P × P × Msg)} {hdr : Msg → Hdr} {cor : P → Bool}
    {φ : P' → Party SPComp P' Msg' In Out} {buf' : Buffer (P' × P' × Msg')}
    {hdr' : Msg' → Hdr'} {cor' : P' → Bool}
    {Sim : UCTransparent.Simulator (NEv P Msg In buf.K) (List (NObs P Msg Hdr Out))
      (NEv P' Msg' In buf'.K) (List (NObs P' Msg' Hdr' Out)) (sucView cor) (sucView cor')}
    {ε : ℝ≥0∞} (h : SUCEmulates π buf hdr cor φ buf' hdr' cor' Sim (fun _ _ => ε))
    (Z : UCTransparent.Strat ζ (NEv P Msg In buf.K) (List (NObs P Msg Hdr Out))) :
    UCEmulatesConcurrentStateful (envHandler Z) (2 * Z.rounds) ε
      ((sucSys π buf hdr cor).toSys.toStateful Z.rounds)
      ((Sim.withSub (sucSys φ buf' hdr' cor').toSys).toStateful Z.rounds) :=
  UCEmulatesConcurrentStateful_of_realizes _ _ h Z

end CatCrypt.Crypto.Choreography.SUC
