/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.SymbolicBridge
public import CatCryptCore.Crypto.UCFromGameConcurrentDistC
public import CatCryptCore.Crypto.Choreography.Session.OutputMatches

/-!
# `ITreeN`-typed endpoint projection for the atomic choreographic container

The `ITreeN`-typed per-party projection of the atomic choreographic container
and its flattening-correctness lemma: resolving the visible events of the
projection gives the centralised output.

## Main results

* `ChoreoProg.projectITreeN` — the `ITreeN`-typed per-party projection of an
  atomic choreography `c : ChoreoProg cfg Out`, the atomic analogue of
  `BroadcastChor.projectITreeN` (`Crypto/Choreography/EPP.lean`).  Like the
  broadcast projection, the per-party parameter is unused: a broadcast/atomic
  centralised run is party-independent, so every party sees the same round
  structure.  Each operation node emits the embedded `SPComp` op-action of the
  centralised channel bundle followed by a `.round` visible-event barrier, with
  the channel state threaded through the continuation exactly as
  `centralisedHandler (channelBundle …)` threads it.

* `flattenAll_atomic_projectITreeN` — the crux correctness lemma: resolving all
  visible events recovers the centralised EPP output,

  ```
  ITreeN.flattenAll choreoHandler n (ChoreoProg.projectITreeN D globalH p n c)
      = chorEPP_runOutput D globalH c
  ```

  the atomic analogue of `BroadcastChor.flattenAll_projectITreeN_eq_denote`.
  Proved by induction on the `ITreeN` budget with the channel state generalised,
  through `flattenAll_bind`, `flattenAll_embedSPComp`, `flattenAll_vis`,
  `flattenAll_done`, and the state-threaded unfolding of `centralisedHandler`.

* `atomicEppDistCBound` — from `OutputMatches D globalH c real`, the atomic
  `ITreeN` projection against the embedded computation `real` as a
  `ConcurrentDistCBound` fact at `0`. The atomic analogue of `epp_sdist_zero`.

## References

* Acay, Gancher, Recto, Myers. *Secure Synthesis of Distributed Cryptographic
  Applications.* CSF 2024.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Atomic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Choreography
open CatCrypt.Crypto.Choreography.Session
open CatCrypt.Crypto.Symbolic
open CatCrypt.Crypto.UCGame (ConcurrentDistCBound ucEmulatesConcurrentC_of_UCFromConcurrentDistC)
open CatCrypt.Crypto.UCConcrete
open UCMonad.ITreeNUC UCMonad.StateTITreeN UCMonad.StateTITreeNCompose
open scoped ENNReal

variable {cfg : ChoreoConfig'} [DecidableEq (Party' cfg)] {Out : Type}
  (D : Defaults cfg)
  (globalH : ∀ q : Party' cfg, ∀ o : (cfg.LocalSig q).Shape,
               SPComp ((cfg.LocalSig q).Pos o))

/-! ## Section 1: state-threaded `ITreeN` projection -/

/-- State-threaded `ITreeN` fold for the atomic centralised channel bundle.

    Mirrors `centralisedHandler (channelBundle D globalH)` run in
    `ChM cfg = StateT (Channels cfg) SPComp`, but recording a `.round`
    visible-event barrier after every operation node.  The channel state `st`
    is threaded through the continuation exactly as the state monad threads it,
    so that resolving the barriers recovers the centralised channel-aware
    execution (see `flattenAll_projectAuxChan`). -/
noncomputable def projectAuxChan (n : Nat) (st : Channels cfg) :
    ChoreoProg cfg Out → ITreeN n choreoEventSig (Out × Channels cfg)
  | .ret a => ITreeN.done n (a, st)
  | .op s k =>
    match n with
    | 0 => centralisedHandler (channelBundle D globalH) (.op s k) st
    | n' + 1 =>
      ITreeN.bind' choreoHandler (n' + 1)
        (embedSPComp (n' + 1) (opHandler (channelBundle D globalH) s st))
        (fun rst => ITreeN.vis n' .round
          (fun () => projectAuxChan n' rst.2 (k rst.1)))

/-- The state-threaded `centralisedHandler` unfolds one operation node into an
    `SPComp` bind over the channel state.  Definitional (StateT bind). -/
theorem centralisedHandler_op_apply
    (s : (chorContainer cfg).Shape)
    (k : (chorContainer cfg).Pos s → ChoreoProg cfg Out) (st : Channels cfg) :
    centralisedHandler (channelBundle D globalH) (.op s k) st =
      SPComp.bind (opHandler (channelBundle D globalH) s st)
        (fun rst => centralisedHandler (channelBundle D globalH) (k rst.1) rst.2) :=
  rfl

/-- `flattenAll` of the state-threaded projection recovers the centralised
    channel-aware execution from state `st`. -/
theorem flattenAll_projectAuxChan (n : Nat) (st : Channels cfg)
    (c : ChoreoProg cfg Out) :
    ITreeN.flattenAll choreoHandler n (projectAuxChan D globalH n st c) =
      centralisedHandler (channelBundle D globalH) c st := by
  induction n generalizing st c with
  | zero =>
    cases c with
    | ret a => rfl
    | op s k => rfl
  | succ n' ih =>
    cases c with
    | ret a =>
      simp only [projectAuxChan]
      exact flattenAll_done choreoHandler (n' + 1) (a, st)
    | op s k =>
      simp only [projectAuxChan]
      rw [flattenAll_bind choreoHandler (n' + 1)
        (embedSPComp (n' + 1) (opHandler (channelBundle D globalH) s st))
        (fun rst => ITreeN.vis n' .round
          (fun () => projectAuxChan D globalH n' rst.2 (k rst.1)))]
      rw [flattenAll_embedSPComp choreoHandler (n' + 1)
        (opHandler (channelBundle D globalH) s st)]
      rw [centralisedHandler_op_apply D globalH s k st]
      congr 1; funext rst
      rw [flattenAll_vis choreoHandler n' .round
        (fun () => projectAuxChan D globalH n' rst.2 (k rst.1))]
      simp only [choreoHandler, SPComp.pure_bind]
      exact ih rst.2 (k rst.1)

/-! ## Section 2: the party-facing `ITreeN` projection -/

/-- **`ITreeN`-typed per-party endpoint projection of an atomic choreography.**

    The atomic analogue of `BroadcastChor.projectITreeN`.  The party parameter
    `_p` is unused: the centralised channel-aware run is party-independent, so
    the projected round structure is the same for every party (as in the
    broadcast case).  Runs the state-threaded projection from the empty channel
    state and forgets the final channel state. -/
noncomputable def ChoreoProg.projectITreeN (_p : Party' cfg) (n : Nat)
    (c : ChoreoProg cfg Out) : ITreeN n choreoEventSig Out :=
  ITreeN.bind' choreoHandler n
    (projectAuxChan D globalH n (Channels.empty cfg) c)
    (fun rst => ITreeN.done n rst.1)

/-- **Flattening correctness (crux).**  Resolving every visible event in the
    atomic `ITreeN` projection recovers the centralised EPP output
    `chorEPP_runOutput D globalH c`.  Atomic analogue of
    `BroadcastChor.flattenAll_projectITreeN_eq_denote`. -/
theorem flattenAll_atomic_projectITreeN (p : Party' cfg) (n : Nat)
    (c : ChoreoProg cfg Out) :
    ITreeN.flattenAll choreoHandler n (ChoreoProg.projectITreeN D globalH p n c) =
      chorEPP_runOutput D globalH c := by
  unfold ChoreoProg.projectITreeN
  rw [flattenAll_bind choreoHandler n
    (projectAuxChan D globalH n (Channels.empty cfg) c)
    (fun rst => ITreeN.done n rst.1)]
  rw [flattenAll_projectAuxChan D globalH n (Channels.empty cfg) c]
  simp only [flattenAll_done]
  rfl

/-! ## Section 3: the atomic projection at distance zero -/

/-- The atomic analogue of the distance-`0` EPP step: from `OutputMatches`, the atomic
    `ITreeN` projection against the embedded computation `real`, as a `ConcurrentDistCBound`
    fact at the constant bound `0`. It takes `hMatch`, which instance search does not find, so
    it is a theorem. -/
theorem atomicEppDistCBound {out leak : Type}
    (c : ChoreoProg cfg (out ⊕ leak)) (real : SPComp (out ⊕ leak))
    (n : Nat) (p : Party' cfg)
    (hMatch : OutputMatches D globalH c real) :
    ConcurrentDistCBound choreoHandler n
      (fun () => ChoreoProg.projectITreeN D globalH p n c)
      (fun () => embedSPComp n real) (fun _ => 0) := by
  refine ⟨DistCITreeN_const_iff.mpr (le_of_eq ?_)⟩
  have hf : (fun () => ITreeN.flattenAll choreoHandler n
        (ChoreoProg.projectITreeN D globalH p n c))
      = (fun () => ITreeN.flattenAll choreoHandler n (embedSPComp n real)) := by
    funext ()
    rw [flattenAll_atomic_projectITreeN D globalH p n c,
        flattenAll_embedSPComp choreoHandler n real]
    exact hMatch
  simp only [sdistITreeN, hf, sdist_self]

/-- The emulation statement of the atomic projection at distance `0`, by instance search from
    `atomicEppDistCBound`. -/
example {out leak : Type}
    (c : ChoreoProg cfg (out ⊕ leak)) (real : SPComp (out ⊕ leak))
    (n : Nat) (p : Party' cfg)
    (hMatch : OutputMatches D globalH c real) :
    UCEmulatesConcurrent choreoHandler n 0
      (fun () => ChoreoProg.projectITreeN D globalH p n c)
      (fun () => embedSPComp n real) :=
  have := atomicEppDistCBound D globalH c real n p hMatch
  UCEmulatesConcurrentC_const_iff.mp
    (ucEmulatesConcurrentC_of_UCFromConcurrentDistC choreoHandler n _ _ (fun _ => 0))

end CatCrypt.Crypto.Choreography.Atomic
