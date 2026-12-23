/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.ElectionGuard.BoardUC
public import CatCryptCore.Crypto.Party.StoreHybrid
public import CatCryptCore.Crypto.Party.UnwindingTransfer
public import CatCryptCore.Tactics.PartyDerive
import CatCryptCore.Tactics.AutoDispatchExt

/-!
# The ElectionGuard board as a reactive UC statement in the party language

**Ideal functionality.** `idealSys lk`, the reactive F_VOTE written as a program of the party
language (`Party.Prog`): it receives the votes one at a time and answers each with `notice`; at
the first close it outputs the leak `lk` of the votes received, for ElectionGuard with 0-or-1
votes the vote total and the number of voters (`egLeak`); later closes output `result none`.

**Real world.** The voters, the board and the trustees as programs over the secure channel
`FChan ChannelCap.secure` of core `UCChannel`, itself the party program
`loopSys (chanBody ChannelCap.secure chanLeak) FChan.initSt`. On `cast b` the voter sends `b` on
the honest port of the channel (`voterP`), the adversary's observation of the message is polled
and the message delivered (`netP`), and the board receives it and appends it to its list
(`boardP`); the activation outputs the observation, which on the secure channel is the
presence of a message and nothing of the vote. At the first close the trustees publish the
board `pub` of the votes received (`trusteesP`); for ElectionGuard this is the full public board
`egFullBoardDKG` of `BoardUC`: the guardians' commitments with Schnorr proofs, the ballots
encrypted under the joint key with CDS proofs, the partial decryptions with Chaum–Pedersen
proofs and the decrypted tally. The ballots are encrypted when the board is published. The
parties are one program with calls to the channel (`realBody`), whose multi-call hybrid
`realProt` runs with the channel program (`realSys`).

**Simulator.** `boardSim simB`, a program with calls to the ideal functionality (`simBody`): it
forwards each event to the functionality, answers a `notice` with the observation of the secure
channel, and turns the leak of the first close into a board sampled from `simB`; for
ElectionGuard `simB` is `egSimFullBoard`, the simulated full board of `BoardUC` built from the
HVZK simulators of the three proofs and a fresh key. It is opaque for the views that hide the
votes (`simProt_opaque`), by information flow of its program (`Prog.loopSys_unwinding`).

**Results.** Both worlds are step-equivalent to store systems (`Party.storeSys`) with the same
activations on `cast` and with the real and the simulated board at the first close
(`realF_step`, `simIdeal_step`), so the realization is the hybrid argument over the activations
of the store systems, with a game distance at each close (`board_realizesSim`).
`electionguard_board_reactive` (genuine UC): the ElectionGuard board realizes `idealSys egLeak`
behind `boardSim egSimFullBoard`; the bound sums over the activations of the environment the
supremum, over the states reached and the heap, of `egFullBoardBound` at the distinguisher that
completes the run: the DDH advantages of the reductions `egBallotDDH` of `electionguard_uc_board`;
the HVZK distances are zero. The simulator program costs `6` units per activation, one for its
sample of `egSimFullBoard`, whose own time grows with the number of voters in the leak (its
costed tree is `egSimFullBoard.tree.timed` of `BoardUCTimed`) (`simBody_bound`).

Search words: party language, ElectionGuard, bulletin board, F_VOTE, UC, reactive, secure
channel, simulator, voters, trustees.

## Main definitions

* `voterP`, `netP`, `boardP`, `trusteesP`, `realBody`, `realProt`, `realSys`: the real world.
* `idealBody`, `idealSys`: the reactive F_VOTE.
* `simBody`, `simProt`, `boardSim`: the simulator.
* `boardStep`, `boardIface`: the store system of the board.

## Main results

* `realF_step`, `simIdeal_step`: the activations of both worlds.
* `simProt_opaque`: opacity of the simulator.
* `board_realizesSim`: realization from a game distance at the close.
* `electionguard_board_reactive`: the ElectionGuard board realizes the reactive F_VOTE.
* `simBody_bound`: the time of the simulator program.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.ElectionGuard.BoardReactive

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.Party
open CatCrypt.Crypto.Choreography (ChannelCap)
open CatCrypt.Crypto.UCTransparent.MultiHybrid (guardNF_pure guardNF_bind_pure)
open scoped ENNReal

/-! ## The interface -/

/-- Events of the board: a voter casts the vote `b`, or the election is closed. -/
inductive BoardEv where
  /-- A voter casts the vote `b`. -/
  | cast (b : Bool)
  /-- The election is closed. -/
  | close

/-- Outputs of the board with boards `B`: the observation of a cast ballot on the channel, or
the board published at a close (`none` after the first close). -/
inductive BoardOut (B : Type) where
  /-- The observation of a ballot on the channel. -/
  | notice (l : Option (Bool ⊕ Unit))
  /-- The published board. -/
  | board (o : Option B)

instance {B : Type} : Inhabited (BoardOut B) := ⟨.board none⟩

/-- Outputs of the ideal functionality with leaks `L`: a vote was cast, or the leak of the
votes at a close (`none` after the first close). -/
inductive FOut (L : Type) where
  /-- A vote was cast. -/
  | notice
  /-- The leak of the votes. -/
  | result (o : Option L)

/-- The state of the board: the votes received and whether the election is closed. -/
structure BoardSt where
  /-- The votes received, in order. -/
  votes : List Bool
  /-- Whether the election is closed. -/
  closed : Bool

instance : Inhabited BoardSt := ⟨⟨[], false⟩⟩

/-- The empty open board. -/
def BoardSt.init : BoardSt := ⟨[], false⟩

/-- The board with the vote `b` appended. -/
def BoardSt.cast (s : BoardSt) (b : Bool) : BoardSt := ⟨s.votes ++ [b], s.closed⟩

/-- The closed board. -/
def BoardSt.close (s : BoardSt) : BoardSt := ⟨s.votes, true⟩

/-- The public part of an event: whether it closes the election. -/
def BoardEv.isClose : BoardEv → Bool
  | .cast _ => false
  | .close => true

/-- The view of the board interface: events with the same public part, equal outputs. -/
def boardView (B : Type) : PubView BoardEv (BoardOut B) := PubView.ofProj BoardEv.isClose id

/-- The view of the interface of the ideal functionality: events with the same public part,
equal outputs. -/
def idealView (L : Type) : PubView BoardEv (FOut L) := PubView.ofProj BoardEv.isClose id

/-! ## The secure channel -/

/-- Events of the channel: its honest port and its adversary port. -/
abbrev ChanEv : Type := ChanHEv Bool ⊕ ChanAEv Bool

/-- Outputs of the channel. -/
abbrev ChanOut : Type := ChanHOut Bool ⊕ ChanAOut Bool Unit

/-- The leakage of a vote on the channel: nothing. -/
def chanLeak : Bool → Unit := fun _ => ()

/-! ## The real world -/

section Real

variable {B : Type} [Countable B]

/-- Programs of the parties: board events and channel answers in, channel calls and board
outputs out. -/
abbrev RP (B α : Type) : Type := Prog (BoardEv ⊕ ChanOut) (ChanEv ⊕ BoardOut B) α

/-- **The voter**: send the vote `b` on the honest port of the channel. -/
def voterP (b : Bool) : RP B Unit := do
  let _ ← Prog.callE (.inl (.send b))
  pure ()

/-- **The network**: the adversary's observation of the next message on the channel, then its
delivery. -/
def netP : RP B (Option (Bool ⊕ Unit)) := do
  let a ← Prog.callE (.inr .poll)
  let _ ← Prog.callE (.inr .deliver)
  pure (match a with
    | .inr (.leak l) => l
    | _ => none)

/-- **The board**: receive the delivered ballot and append it to the votes. -/
def boardP (s : BoardSt) : RP B BoardSt := do
  let a ← Prog.callE (.inl .recv)
  pure (match a with
    | .inl (.got (some v)) => s.cast v
    | _ => s)

/-- **The trustees**: at the first close, publish the board `pub` of the votes received and close
the election; at a later close, publish nothing. -/
noncomputable def trusteesP (pub : List Bool → SPComp B) (s : BoardSt) : RP B BoardSt :=
  if s.closed then do
    Prog.outE (.board none)
    pure s
  else do
    let x ← Prog.sampleE (pub s.votes)
    Prog.outE (.board (some x))
    pure s.close

/-- **One activation of the real world**: a cast runs the voter, the network and the board and
outputs the observation of the ballot; a close runs the trustees. -/
noncomputable def realBody (pub : List Bool → SPComp B) (s : BoardSt) : RP B BoardSt := do
  match ← Prog.recvO with
  | .cast b =>
    voterP b
    let l ← netP
    let s' ← boardP s
    Prog.outE (.notice l)
    pure s'
  | .close => trusteesP pub s

/-- The parties as a multi-call hybrid over the channel: the loop of `realBody`, four calls per
activation. -/
noncomputable def realProt (pub : List Bool → SPComp B) :
    MultiHybrid (RP B BoardSt) BoardEv (BoardOut B) ChanEv ChanOut :=
  Prog.loopMulti (realBody pub) BoardSt.init 3

/-- **The real world**: the parties running with the secure channel as a program. -/
noncomputable def realSys (pub : List Bool → SPComp B) :=
  (realProt pub).withSub (Prog.loopSys (Prog.chanBody ChannelCap.secure chanLeak) FChan.initSt)

end Real

/-! ## The ideal functionality and the simulator -/

section Ideal

variable {B L : Type} [Countable B]

/-- **One activation of the reactive F_VOTE** with leak `lk`: a cast is recorded and answered
by `notice`; the first close outputs the leak of the votes and closes. -/
def idealBody (lk : List Bool → L) (s : BoardSt) : Prog BoardEv (FOut L) BoardSt := do
  match ← ProgE.recvE with
  | .cast b =>
    ProgE.sendE .notice
    pure (s.cast b)
  | .close =>
    if s.closed then do
      ProgE.sendE (.result none)
      pure s
    else do
      ProgE.sendE (.result (some (lk s.votes)))
      pure s.close

/-- **The reactive F_VOTE**: the loop of `idealBody` from the empty board. -/
noncomputable def idealSys (lk : List Bool → L) :=
  Prog.loopSys (idealBody lk) BoardSt.init

/-- Programs of the simulator: board events and answers of the functionality in, events of the
functionality and board outputs out. -/
abbrev SP (B L α : Type) : Type := Prog (BoardEv ⊕ FOut L) (BoardEv ⊕ BoardOut B) α

/-- **One activation of the simulator**: forward the event to the functionality; answer a
notice by the observation of a ballot on the secure channel, and the leak of a close by a board
sampled from `simB`. -/
noncomputable def simBody (simB : L → SPComp B) (_ : Unit) : SP B L Unit :=
  ProgE.bind Prog.recvO fun e =>
    ProgE.bind (Prog.callE e) fun
      | .notice => Prog.outE (.notice (some (.inr ())))
      | .result none => Prog.outE (.board none)
      | .result (some l) =>
        ProgE.bind (Prog.sampleE (simB l)) fun x => Prog.outE (.board (some x))

/-- The simulator as a multi-call hybrid: the loop of `simBody`, one call per activation. -/
noncomputable def simProt (simB : L → SPComp B) :
    MultiHybrid (SP B L Unit) BoardEv (BoardOut B) BoardEv (FOut L) :=
  Prog.loopMulti (simBody simB) () 0

/-- **Information flow of the simulator**: from events with the same public part it makes
calls with the same public part and equal outputs. -/
theorem simBody_viewRel (simB : L → SPComp B) (u u' : Unit) :
    ProgE.ViewRel (PubView.callView (boardView B) (idealView L)) Eq (simBody simB u)
      (simBody simB u') := by
  refine ProgE.ViewRel.bind (RA := (boardView B).ev) ?_ fun e e' he => ?_
  · refine ProgE.ViewRel.recv fun x x' hx => ?_
    cases hx with
    | inl h => exact ProgE.ViewRel.ret h
    | inr _ => exact ProgE.ViewRel.fail
  refine ProgE.ViewRel.bind (RA := Eq) (ProgE.ViewRel.send he
    (ProgE.ViewRel.recv fun x x' hx => ?_)) ?_
  · cases hx with
    | inl _ => exact ProgE.ViewRel.fail
    | inr h => exact ProgE.ViewRel.ret h
  rintro a _ rfl
  rcases a with _ | _ | l
  · exact ProgE.ViewRel.send rfl (ProgE.ViewRel.ret rfl)
  · exact ProgE.ViewRel.send rfl (ProgE.ViewRel.ret rfl)
  · refine ProgE.ViewRel.bind (RA := Eq) (ProgE.ViewRel.opN _ fun m => ?_) ?_
    · split
      · exact ProgE.ViewRel.ret rfl
      · exact ProgE.ViewRel.fail
    · rintro x _ rfl
      exact ProgE.ViewRel.send rfl (ProgE.ViewRel.ret rfl)

/-- **Opacity of the simulator** for the views that hide the votes. -/
theorem simProt_opaque (simB : L → SPComp B) :
    (simProt simB).Opaque (boardView B) (idealView L) :=
  ⟨_, MultiHybrid.unwinding_ofSys
    (Prog.loopSys_unwinding (simBody simB) () rfl fun s s' _ => simBody_viewRel simB s s')
    rfl 0⟩

/-- **The simulator** as a bundled simulator. -/
noncomputable def boardSim (simB : L → SPComp B) :
    Simulator BoardEv (BoardOut B) BoardEv (FOut L) (boardView B) (idealView L) :=
  Simulator.ofMultiHybrid (simProt simB) (simProt_opaque simB)

end Ideal

/-! ## The store system of the board -/

section Store

variable {B L : Type} [Countable B]

/-- The activation of the board with the publication `pub`: a cast appends the vote and outputs
the observation of the secure channel; the first close publishes a board of `pub`. -/
noncomputable def boardStep (pub : List Bool → SPComp B) :
    BoardEv → BoardSt → SPComp (BoardSt × BoardOut B)
  | .cast b, s => SPComp.pure (s.cast b, .notice (some (.inr ())))
  | .close, s =>
    if s.closed then SPComp.pure (s, .board none)
    else SPComp.bind (pub s.votes) fun x => SPComp.pure (s.close, .board (some x))

/-- The board as a store system with one cell. -/
def boardIface (B : Type) :
    StoreIface BoardEv Unit BoardSt BoardSt (BoardSt × BoardOut B) (BoardOut B) where
  init _ := BoardSt.init
  read _ st := st ()
  write _ r _ _ := r.1
  out _ r := r.2

omit [Countable B] in
/-- A system whose step at the image of `j` is `π` mapped by `j` is related to the store
system of `π` by a step map on the image of `j`. -/
theorem stepMapOn_store {τ : Type} (R : Sys τ BoardEv (BoardOut B)) (j : BoardSt → τ)
    (proj : τ → BoardSt) (hj : ∀ s, proj (j s) = s) (hinit : R.init = j BoardSt.init)
    (π : BoardEv → BoardSt → SPComp (BoardSt × BoardOut B))
    (hstep : ∀ s e, R.step (j s) e = SPComp.map (fun q => (j q.1, q.2)) (π e s)) :
    Sys.StepMapOn R (storeSys (boardIface B) π) (fun t => ∃ s, t = j s)
      (fun t _ => proj t) where
  init_inv := ⟨_, hinit⟩
  init_map := by
    funext u
    simp [hinit, hj, boardIface]
  pres := by
    rintro t e ⟨s, rfl⟩ q hq
    rw [hstep] at hq
    obtain ⟨a, -, rfl⟩ := isOutcome_map_iff.mp hq
    exact ⟨a.1, rfl⟩
  step := by
    rintro t e ⟨s, rfl⟩
    rw [hstep, SPComp.map_comp]
    simp [boardIface, hj, SPComp.map]

/-- The secure channel as a program: the return of the state is a step map from `FChan`. -/
theorem chan_stepMap (t : ChanSt Bool) (g : ChanEv) :
    SPComp.map (fun p => (Prog.ret p.1, p.2)) ((FChan ChannelCap.secure chanLeak).step t g) =
      (Prog.loopSys (Prog.chanBody ChannelCap.secure chanLeak) FChan.initSt).step
        (Prog.ret t) g := by
  rcases g with h | a
  · simp [Prog.chanBody, Prog.act_def, Prog.stepWith_def, ProgE.recvE, ProgE.sendE, ProgE.bind,
      Prog.loopSys_step_ret, FChan, Sys.ofPorts, FChan.honSys, SPComp.map]
  · simp [Prog.chanBody, Prog.act_def, Prog.stepWith_def, ProgE.recvE, ProgE.sendE, ProgE.bind,
      Prog.loopSys_step_ret, FChan, Sys.ofPorts, FChan.advSys, SPComp.map]

/-- **The activation of the real world over `FChan`**: from a return of the parties and the
empty channel it is the activation of the board, with the parties at a return and the channel
empty again. -/
theorem realF_step (pub : List Bool → SPComp B) (hpub : ∀ vs, SPComp.NoFail (pub vs))
    (s : BoardSt) (e : BoardEv) :
    ((realProt pub).withSub (FChan ChannelCap.secure chanLeak)).step (Prog.ret s, FChan.initSt) e =
      SPComp.map (fun q => ((Prog.ret q.1, FChan.initSt), q.2)) (boardStep pub e s) := by
  cases e with
  | cast b =>
    simp [realProt, Prog.loopMulti, MultiHybrid.ofSys, MultiHybrid.withSub, MultiHybrid.drive,
      Prog.loopSys, Prog.act_def, Prog.stepWith_def, realBody, voterP, netP, boardP, Prog.recvO,
      Prog.callE, Prog.call, Prog.callK, Prog.outE, ProgE.bind, guardNF_pure, FChan, Sys.ofPorts,
      FChan.honSys, FChan.advSys, FChan.honStep, FChan.advStep, FChan.pollLeak, FChan.popTo,
      FChan.initSt, ChannelCap.secure, ChannelCap.wireLeak, chanLeak, boardStep, BoardSt.cast,
      SPComp.map, MultiHybrid.toOut]
  | close =>
    rcases s with ⟨vs, _ | _⟩
    · simp [realProt, Prog.loopMulti, MultiHybrid.ofSys, MultiHybrid.withSub, Prog.loopSys,
        Prog.act_def, Prog.stepWith_def, realBody, trusteesP, Prog.recvO, Prog.outE, Prog.sampleE,
        ProgE.bind, Prog.emitK_sample, Prog.emitK_bind, guardNF_bind_pure (hpub vs), boardStep,
        BoardSt.close, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind, MultiHybrid.drive]
    · simp [realProt, Prog.loopMulti, MultiHybrid.ofSys, MultiHybrid.withSub, MultiHybrid.drive,
        Prog.loopSys, Prog.act_def, Prog.stepWith_def, realBody, trusteesP, Prog.recvO, Prog.outE,
        ProgE.bind, guardNF_pure, boardStep, SPComp.map]

/-- **The activation of the simulator with the reactive F_VOTE**: from returns of both programs
it is the activation of the board with the publication `simB ∘ lk`. -/
theorem simIdeal_step (lk : List Bool → L) (simB : L → SPComp B)
    (hsim : ∀ l, SPComp.NoFail (simB l)) (s : BoardSt) (e : BoardEv) :
    ((simProt simB).withSub (idealSys lk)).step (Prog.ret (), Prog.ret s) e =
      SPComp.map (fun q => ((Prog.ret (), Prog.ret q.1), q.2))
        (boardStep (fun vs => simB (lk vs)) e s) := by
  cases e with
  | cast b =>
    simp [simProt, idealSys, Prog.loopMulti, MultiHybrid.ofSys, MultiHybrid.withSub,
      MultiHybrid.drive, Prog.loopSys, Prog.act_def, Prog.stepWith_def, simBody, idealBody,
      Prog.recvO, Prog.callE, Prog.call, Prog.callK, Prog.outE, ProgE.recvE, ProgE.sendE,
      ProgE.bind, guardNF_pure, boardStep, BoardSt.cast, SPComp.map, MultiHybrid.toOut]
  | close =>
    rcases s with ⟨vs, _ | _⟩
    · simp [simProt, idealSys, Prog.loopMulti, MultiHybrid.ofSys, MultiHybrid.withSub,
        MultiHybrid.drive, Prog.loopSys, Prog.act_def, Prog.stepWith_def, simBody, idealBody,
        Prog.recvO, Prog.callE, Prog.call, Prog.callK, Prog.outE, ProgE.recvE, ProgE.sendE,
        ProgE.bind, guardNF_pure, Prog.sampleE, Prog.emitK_sample, Prog.emitK_bind,
        guardNF_bind_pure (hsim (lk vs)), boardStep, BoardSt.close, SPComp.map,
        SPComp.bind_assoc, SPComp.pure_bind, MultiHybrid.toOut]
    · simp [simProt, idealSys, Prog.loopMulti, MultiHybrid.ofSys, MultiHybrid.withSub,
        MultiHybrid.drive, Prog.loopSys, Prog.act_def, Prog.stepWith_def, simBody, idealBody,
        Prog.recvO, Prog.callE, Prog.call, Prog.callK, Prog.outE, ProgE.recvE, ProgE.sendE,
        ProgE.bind, guardNF_pure, boardStep, SPComp.map, MultiHybrid.toOut]

/-- The per-activation bound: `0` at a cast and `bc` at a close. -/
noncomputable def boardBound (bc : Env BoardSt (BoardSt × BoardOut B) → ℝ≥0∞) :
    BoardEv → Env BoardSt (BoardSt × BoardOut B) → ℝ≥0∞
  | .cast _ => fun _ => 0
  | .close => bc

/-- **Realization from a game distance at the close.** When the publications `pub` and
`simB ∘ lk` never fail and the closes of the two boards are at concrete distance `bc`, the real
world realizes the reactive F_VOTE with leak `lk` behind the simulator `boardSim simB`, with the
hybrid bound of the store system over the activations. -/
theorem board_realizesSim (pub : List Bool → SPComp B) (lk : List Bool → L)
    (simB : L → SPComp B) (hpub : ∀ vs, SPComp.NoFail (pub vs))
    (hsim : ∀ l, SPComp.NoFail (simB l)) {bc : Env BoardSt (BoardSt × BoardOut B) → ℝ≥0∞}
    (hc : DistC (boardStep pub .close) (boardStep (fun vs => simB (lk vs)) .close) bc) :
    RealizesSim (realSys pub) (idealSys lk) (boardSim simB)
      (storeBound (boardIface B) (boardBound bc) (boardStep pub)) := by
  have h1 : Realizes ((realProt pub).withSub (FChan ChannelCap.secure chanLeak)) (realSys pub)
      (fun _ _ => 0) :=
    realizes_zero_of_stepMap _ _ (fun p => (p.1, Prog.ret p.2)) rfl fun p e =>
      MultiHybrid.withSub_stepMap (realProt pub) Prog.ret chan_stepMap p e
  have h2 := (stepMapOn_store _ (fun s => (Prog.ret s, FChan.initSt)) (fun t => t.1.retOr default)
    (fun _ => rfl) rfl (boardStep pub) (realF_step pub hpub)).realizes
  have h3 := realizes_storeSys_of_distC (boardIface B) (π₁ := boardStep pub)
    (π₂ := boardStep fun vs => simB (lk vs)) (b := boardBound bc) fun c => by
      cases c with
      | cast b => exact fun W => by simp [Env.gap, boardStep, boardBound]
      | close => exact hc
  have h4 := (stepMapOn_store _ (fun s => (Prog.ret (), Prog.ret s))
    (fun t => t.2.retOr default) (fun _ => rfl) rfl _ (simIdeal_step lk simB hsim)).realizes
  intro ζ Z
  have h := ((((h1 ζ).symm.triangle (h2 ζ)).triangle (h3 ζ)).triangle (h4 ζ).symm) Z
  simpa [boardSim, Simulator.ofMultiHybrid] using h

end Store

/-! ## Time of the simulator -/

/-- **Time of the simulator program**: an activation costs at most `6` units, the receive, the
call and its answer, the sample of `simB` and the output; the time of the sampled board is that
of `simB` (for ElectionGuard the costed tree `egSimFullBoard.tree.timed` of `BoardUCTimed`). -/
theorem simBody_bound {B L : Type} [Countable B] (simB : L → SPComp B) (u : Unit) :
    ProgE.Bound (fun _ => 1) (simBody simB u) 6 fun _ => True := by
  party_derive

/-! ## ElectionGuard -/

section NoFail

variable {G : Type} (eg : EGParams G)

open CatCrypt.Crypto.ElectionGuard.Encryption CatCrypt.Crypto.ElectionGuard.NVoterHybrid
open CatCrypt.Crypto.ElectionGuard.NIZK.CDS CatCrypt.Crypto.ElectionGuard.BoardUC
open CatCrypt.Crypto.ElectionGuard.SecurityTheorem

/-- The encryptions of a list of votes never fail. -/
theorem egEncList_noFail (K : G) : ∀ votes, SPComp.NoFail (egEncList eg K votes)
  | [] => SPComp.pure_noFail _
  | σ :: σs => by
    simp only [egEncList, egEncrypt, SPComp.monad_bind_eq]
    exact Assumptions.SPComp.bind_noFail (Assumptions.SPComp.bind_noFail
      Assumptions.SPComp.sample_noFail fun _ => SPComp.pure_noFail _) fun _ =>
      Assumptions.SPComp.bind_noFail (egEncList_noFail K σs) fun _ => SPComp.pure_noFail _

/-- The dummy encryptions never fail. -/
theorem egDummyList_noFail (K : G) : ∀ m, SPComp.NoFail (egDummyList eg K m)
  | 0 => SPComp.pure_noFail _
  | m + 1 => by
    simp only [egDummyList, egEncrypt, SPComp.monad_bind_eq]
    exact Assumptions.SPComp.bind_noFail (Assumptions.SPComp.bind_noFail
      Assumptions.SPComp.sample_noFail fun _ => SPComp.pure_noFail _) fun _ =>
      Assumptions.SPComp.bind_noFail (egDummyList_noFail K m) fun _ => SPComp.pure_noFail _

/-- A simulated CDS proof never fails. -/
theorem cdsSimS_noFail (K : G) (ct : @Ciphertext G) : SPComp.NoFail (cdsSimS eg K ct) := by
  unfold cdsSimS
  exact Assumptions.SPComp.bind_noFail Assumptions.SPComp.sample_noFail fun _ =>
    Assumptions.SPComp.bind_noFail Assumptions.SPComp.sample_noFail fun _ =>
      Assumptions.SPComp.bind_noFail Assumptions.SPComp.sample_noFail fun _ =>
        Assumptions.SPComp.bind_noFail Assumptions.SPComp.sample_noFail fun _ =>
          SPComp.pure_noFail _

/-- The simulated CDS proofs never fail. -/
theorem cdsSimList_noFail (K : G) : ∀ cts, SPComp.NoFail (cdsSimList eg K cts)
  | [] => SPComp.pure_noFail _
  | ct :: cts => by
    rw [cdsSimList]
    exact Assumptions.SPComp.bind_noFail (cdsSimS_noFail eg K ct) fun _ =>
      Assumptions.SPComp.bind_noFail (cdsSimList_noFail K cts) fun _ => SPComp.pure_noFail _

/-- The post-processing of the board simulator never fails. -/
theorem egBoardPost_noFail (S : List (Fin eg.n)) (b : EgBoard G) :
    SPComp.NoFail (egBoardPost eg S b) := by
  have hS : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : ι → G),
      SPComp.NoFail (schnorrVecSim eg X) := fun _ =>
    Assumptions.SPComp.bind_noFail Assumptions.SPComp.sample_noFail fun _ =>
      Assumptions.SPComp.bind_noFail Assumptions.SPComp.sample_noFail fun _ =>
        SPComp.pure_noFail _
  have hC : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (h x₁ x₂ : ι → G),
      SPComp.NoFail (cpVecSim eg h x₁ x₂) := fun _ _ _ =>
    Assumptions.SPComp.bind_noFail Assumptions.SPComp.sample_noFail fun _ =>
      Assumptions.SPComp.bind_noFail Assumptions.SPComp.sample_noFail fun _ =>
        SPComp.pure_noFail _
  unfold egBoardPost egPostCore
  exact Assumptions.SPComp.bind_noFail Assumptions.SPComp.sample_noFail fun _ =>
    Assumptions.SPComp.bind_noFail Assumptions.SPComp.sample_noFail fun _ =>
      Assumptions.SPComp.bind_noFail (cdsSimList_noFail _ _ _) fun _ =>
        Assumptions.SPComp.bind_noFail (hS _) fun _ =>
          Assumptions.SPComp.bind_noFail (hS _) fun _ =>
            Assumptions.SPComp.bind_noFail (hC _ _ _) fun _ => SPComp.pure_noFail _

end NoFail

section OfModule

open CatCrypt.Crypto.ElectionGuard CatCrypt.Crypto.ElectionGuard.BoardUC
open CatCrypt.Crypto.ElectionGuard.NVoterHybrid CatCrypt.Crypto.ElectionGuard.DDHReduction
open CatCrypt.Crypto.ElectionGuard.SecurityTheorem CatCrypt.Crypto.ElectionGuard.NIZK.CDS
open CatCrypt.Crypto.ElectionGuard.NIZK.ChaumPedersen CatCrypt.Crypto.ElectionGuard.NIZK.EGSchnorr
open CatCrypt.Crypto.Voting.FVote

variable {q : ℕ} [Fact q.Prime] {M : Type} [AddCommGroup M] [Module (ZMod q) M] [Fintype M]
  (g : M) (hg : Function.Bijective fun a : ZMod q => a • g)
  (n k V : ℕ) (hn : 0 < n) (hk : 0 < k) (hkn : k ≤ n)

set_option hygiene false in
/-- The election parameters `EGParams.ofModule` of this section. -/
local notation "𝒫" => EGParams.ofModule q M g hg n k V hn hk hkn

variable (S : List (Fin n))

/-- Boards over `EGParams.ofModule` are countable. -/
instance egFullBoard_countable (n' k' L : ℕ) : Countable (EgFullBoard (𝒫) n' k' L) := by
  have hS : Countable (SchnorrProof (𝒫)) :=
    Function.Injective.countable (f := fun p : SchnorrProof (𝒫) => (p.R, p.v))
      fun ⟨_, _⟩ ⟨_, _⟩ h => by simp_all
  have hC : Countable (CPTranscript (𝒫)) :=
    Function.Injective.countable (f := fun p : CPTranscript (𝒫) => (p.a, p.b, p.c, p.v))
      fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by simp_all
  exact Function.Injective.countable
    (f := fun x : EgFullBoard (𝒫) n' k' L => (x.key, x.commit0, x.commitHi, x.ballots,
      x.ballotProofs, x.partials, x.tally))
    fun ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ h => by simp_all

/-- The leak of F_VOTE for 0-or-1 votes: the vote total and the number of voters. -/
noncomputable def egLeak (vs : List Bool) : VoteLeak (egBitVoteParams 𝒫) :=
  ⟨(egBitVoteParams 𝒫).tally vs, vs.length⟩

/-- The real full board never fails. -/
theorem egFullBoardDKG_noFail (bs : List Bool) :
    SPComp.NoFail (egFullBoardDKG g hg n k V hn hk hkn S bs) := by
  rw [egFullBoardDKG_eq_post]
  exact Assumptions.SPComp.bind_noFail (Assumptions.SPComp.bind_noFail
    Assumptions.SPComp.sample_noFail fun _ => Assumptions.SPComp.bind_noFail
      (egEncList_noFail _ _ _) fun _ => SPComp.pure_noFail _) fun _ => egBoardPost_noFail _ _ _

/-- The simulated full board never fails. -/
theorem egSimFullBoard_noFail (l : VoteLeak (egBitVoteParams 𝒫)) :
    SPComp.NoFail (egSimFullBoard 𝒫 S l) :=
  Assumptions.SPComp.bind_noFail (Assumptions.SPComp.bind_noFail
    Assumptions.SPComp.sample_noFail fun _ => Assumptions.SPComp.bind_noFail
      (egDummyList_noFail _ _ _) fun _ => SPComp.pure_noFail _) fun _ => egBoardPost_noFail _ _ _

/-- The bound at a close: `0` once closed; at the first close, `egFullBoardBound` of the votes
received at the distinguisher that closes the board, publishes the board and runs `W.dist`. -/
noncomputable def egCloseBound
    (W : Env BoardSt (BoardSt × BoardOut (EgFullBoard (𝒫) n k S.length))) : ℝ≥0∞ :=
  if W.input.closed then 0
  else egFullBoardBound 𝒫 S W.input.votes
    (fixHeap W.heap fun x => W.dist (W.input.close, .board (some x)))

/-- **The game distance at the close**, from `electionguard_uc_board` at the dummy adversary. -/
theorem egClose_distC :
    DistC (boardStep (egFullBoardDKG g hg n k V hn hk hkn S) .close)
      (boardStep (fun vs => egSimFullBoard 𝒫 S (egLeak g hg n k V hn hk hkn vs)) .close)
      (egCloseBound g hg n k V hn hk hkn S) := by
  rintro ⟨⟨vs, c⟩, h, d⟩
  cases c with
  | true => simp [Env.gap, boardStep, egCloseBound]
  | false =>
    have hu := electionguard_uc_board g hg n k V hn hk hkn S (EgFullBoard (𝒫) n k S.length)
      SPComp.pure ⟨vs, h, Sum.elim (fun _ => SPComp.pure false)
        fun x => d (BoardSt.close ⟨vs, false⟩, .board (some x))⟩
    simp only [Env.gap, ofGame_run_eq, gameUCBound, envReduction, SPComp.pure_bind,
      Sum.elim_inr] at hu
    simp only [UCDSL.UCProtocol.ofGame, mapSum, SPComp.map, vote_ideal, SPComp.pure_bind,
      SPComp.bind_assoc, egBoardSim, Sum.elim_inr, SPComp.bind_pure] at hu
    simp only [Env.gap, boardStep, egCloseBound, Bool.false_eq_true, ite_false,
      SPComp.bind_assoc, SPComp.pure_bind, egLeak]
    exact hu

/-- **The ElectionGuard board realizes the reactive F_VOTE** (genuine UC). Ideal functionality:
`idealSys egLeak`, the reactive F_VOTE that records the 0-or-1 votes cast and leaks at the first
close the vote total and the number of voters. Real world: `realSys egFullBoardDKG`, the voters,
the network and the board over the secure channel program, and the trustees, who publish the full
public board of `BoardUC` at the first close. Simulator: `boardSim egSimFullBoard`, which forwards
the events to F_VOTE, answers each cast by the observation of the secure channel and builds the
board from the leak with a fresh key, dummy ballots and the HVZK simulators of the Schnorr, CDS and
Chaum–Pedersen proofs; it is opaque for the views that hide the votes. The bound sums over the
activations of the environment the supremum, over the states reached and the heap, of
`egCloseBound`: `egFullBoardBound` of the votes received at the distinguisher that completes the
run, the DDH advantages of the reductions `egBallotDDH` of `electionguard_uc_board`. -/
theorem electionguard_board_reactive :
    RealizesSim (realSys (egFullBoardDKG g hg n k V hn hk hkn S))
      (idealSys (egLeak g hg n k V hn hk hkn)) (boardSim (egSimFullBoard 𝒫 S))
      (storeBound (boardIface _) (boardBound (egCloseBound g hg n k V hn hk hkn S))
        (boardStep (egFullBoardDKG g hg n k V hn hk hkn S))) :=
  board_realizesSim _ _ _ (egFullBoardDKG_noFail g hg n k V hn hk hkn S)
    (egSimFullBoard_noFail g hg n k V hn hk hkn S) (egClose_distC g hg n k V hn hk hkn S)

end OfModule

end CatCrypt.Crypto.ElectionGuard.BoardReactive
