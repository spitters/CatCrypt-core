/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

import all Init.Data.Repr
public import CatCryptCore.Crypto.Choreography.Session.Examples.TypestateProjectionIdentity
meta import CatCryptCore.Crypto.Choreography.Session.Examples.TypestateProjectionIdentity
public import CatCryptCore.Crypto.Choreography.Session.Examples.ProtocolValidationExtended

/-!
# Rust AST for the typestate FSM, with a denotation into `MProto`

* `RustModule` is a Rust-item AST for the typestate FSM: the ordered
  transitions, each carrying its communication action.
* `emit : List FsmStep → RustModule` builds the AST from a step list.
* `pp : RustModule → String` prints the AST to Rust.
* `denote : RustModule → MProto` reads the AST as the session it realizes.

`denote_emit` states `denote (emit steps) = fsmSession steps`. With the
`fsmSession = projProto` identities,

  `denote (emit steps) = fsmSession steps = projProto D p session`

holds for NoiseIK, the MLS commit round, and the MLS epoch loop.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Session.Examples

open CatCrypt.Crypto.Choreography.Atomic
open CatCrypt.Crypto.Choreography.Session

universe u

/-! ## The Rust-item AST -/

/-- One emitted transition: the state machine method's communication action.
(`pp` derives the state and method names positionally; `denote` uses the action.) -/
structure RustFn (P : Type u) where
  action : FsmStep P

/-- A typestate FSM module as a Rust-item AST: the ordered transitions. -/
structure RustModule (P : Type u) where
  fns : List (RustFn P)

/-! ## Printer (AST level) + pretty-printer (AST → concrete Rust) -/

/-- The AST-level printer: one `RustFn` per communication step, in order. -/
def emit {P : Type u} (steps : List (FsmStep P)) : RustModule P :=
  { fns := steps.map (fun s => ⟨s⟩) }

/-- Render one action as the Rust the transition body performs. -/
def ppAction {P : Type u} (render : P → String) : FsmStep P → String
  | .send d => "g.send_to(" ++ render d ++ ");"
  | .recv s => "g.recv_from(" ++ render s ++ ");"

/-- Pretty-print the AST to concrete Rust: one consuming-`self` transition per
step, `S i -> S (i+1)`, so the borrow checker enforces the ordering. -/
def pp {P : Type u} (render : P → String) (m : RustModule P) : String :=
  String.intercalate "\n" (m.fns.zipIdx.map (fun p =>
    "impl S" ++ toString p.2 ++ " { pub fn step" ++ toString p.2 ++
      "<G: Ghost>(self, g: &mut G) -> S" ++ toString (p.2 + 1) ++
      " { " ++ ppAction render p.1.action ++ " S" ++ toString (p.2 + 1) ++ " } }"))

/-! ## Semantics of the AST -/

/-- The session the emitted module realizes: fold its transition actions into an
`MProto` (exactly `fsmSession` over the action list). -/
def denote {P : Type u} (m : RustModule P) : MProto P Unit :=
  fsmSession (m.fns.map (·.action))

/-! ## Correctness: the AST's denotation is the session fold -/

/-- **Printer correctness.** The denotation of the emitted AST equals the session
the step-list folds to — the AST-level printer is semantics-preserving. -/
@[simp] theorem denote_emit {P : Type u} (steps : List (FsmStep P)) :
    denote (emit steps) = fsmSession steps := by
  simp only [denote, emit, List.map_map]
  congr 1
  induction steps with
  | nil => rfl
  | cons s rest ih => simpa using ih

/-! ## The verified-printer chain, instantiated

Composing `denote_emit` with the `fsmSession = projProto` identities gives, for a
concrete protocol, `denote (emit steps) = projProto D p session`: the Rust the
printer emits is provably the endpoint projection of the choreography. -/

/-- **Verified printer — NoiseIK initiator.** The AST the printer emits for the
NoiseIK initiator denotes to exactly `projProto` of the choreography. -/
theorem noiseIK_verified_printer (D : Defaults handshakeCfg2) :
    denote (emit noiseIKInitiatorSteps) = projProto D p2_0 noiseIKSession := by
  rw [denote_emit]; exact noiseIK_initiator_identity D

/-- The MLS committer's broadcast round (to the two other members of a 3-party
group) folds to `projProto` at the coordinator: `send r1 → send r2 → done`. -/
theorem fsmSession_eq_projProto_bcast2 (D : Defaults (bcastCfg 3)) :
    fsmSession [FsmStep.send bcast3R1, FsmStep.send bcast3R2]
      = projProto D bcast3Coord (bcastSession 3 bcast3Coord) := by
  rw [bcast3_expand]
  rw [projProto_sendRecv_sender D bcast3Coord bcast3R1 (by decide)]
  rw [projProto_sendRecv_sender D bcast3Coord bcast3R2 (by decide)]
  simp only [projProto_ret]
  rfl

/-- **Verified printer — MLS commit broadcast.** The AST the printer emits for
the MLS committer's broadcast round denotes to exactly `projProto` of the
broadcast choreography — the MLS instance of the verified-printer chain. -/
theorem mls_commit_verified_printer (D : Defaults (bcastCfg 3)) :
    denote (emit [FsmStep.send bcast3R1, FsmStep.send bcast3R2])
      = projProto D bcast3Coord (bcastSession 3 bcast3Coord) := by
  rw [denote_emit]; exact fsmSession_eq_projProto_bcast2 D

/-! ## Fragment theorems for the protocol collection

`denote_emit` is generic in the step list. Composing it with the generic
`fsmSession = projProto` fragment lemmas gives `denote (emit steps) = projProto`
for a class of protocols at once. Each message-passing protocol instantiates one
of these fragments:

* two-flight handshakes (Noise, WireGuard, SSH, CPace, OEKE, KEMTLS, X3DH/PQXDH
  receive-first, IKNP, SoftSpoken, PSI, Chaum, …) — `twoFlight_verified_printer_*`
* three-flight handshakes (TLS 1.3, SPAKE2, SRP, EDHOC, Σ-protocols, OPAQUE
  accepting path) — `threeFlight_verified_printer_sender`
* broadcast rounds (FROST, MuSig2, SPDZ, threshold family, FeldmanVSS, Helios, …)
  — `mls_commit_verified_printer` generalises (any coordinator broadcast round)
* epoch/ratchet loops (MLS, Double Ratchet, Signal SPQR, PQ3) —
  `mls_loop_verified_printer` (parametric in depth) -/

/-- **Verified printer — any two-flight sender.** For any matched `s → r → s`
handshake, the initiator's emitted AST denotes to `projProto` at `s`. -/
theorem twoFlight_verified_printer_sender (D : Defaults handshakeCfg2)
    (s r : Party' handshakeCfg2) (hsr : s ≠ r) :
    denote (emit [FsmStep.send r, FsmStep.recv r])
      = projProto D s (sendRecv s r () (sendRecv r s () (.ret ()))) := by
  rw [denote_emit]; exact fsmSession_eq_projProto_twoFlight_sender D s r hsr

/-- **Verified printer — any two-flight receiver.** -/
theorem twoFlight_verified_printer_receiver (D : Defaults handshakeCfg2)
    (s r : Party' handshakeCfg2) (hsr : s ≠ r) :
    denote (emit [FsmStep.recv s, FsmStep.send s])
      = projProto D r (sendRecv s r () (sendRecv r s () (.ret ()))) := by
  rw [denote_emit]; exact fsmSession_eq_projProto_twoFlight_receiver D s r hsr

/-- **Verified printer — any three-flight sender.** -/
theorem threeFlight_verified_printer_sender (D : Defaults handshakeCfg2)
    (s r : Party' handshakeCfg2) (hsr : s ≠ r) :
    denote (emit [FsmStep.send r, FsmStep.recv r, FsmStep.send r])
      = projProto D s (sendRecv s r () (sendRecv r s () (sendRecv s r () (.ret ())))) := by
  rw [denote_emit]; exact fsmSession_eq_projProto_threeFlight_sender D s r hsr

/-- **Verified printer — TLS 1.3 client** (a three-flight instance). -/
theorem tls13_verified_printer (D : Defaults handshakeCfg2) :
    denote (emit [FsmStep.send p2_1, FsmStep.recv p2_1, FsmStep.send p2_1])
      = projProto D p2_0 tls13Session := by
  unfold tls13Session; exact threeFlight_verified_printer_sender D p2_0 p2_1 (by decide)

/-- **Verified printer — WireGuard initiator** (a two-flight instance). -/
theorem wireGuard_verified_printer (D : Defaults handshakeCfg2) :
    denote (emit [FsmStep.send p2_1, FsmStep.recv p2_1])
      = projProto D p2_0 wireGuardSession := by
  unfold wireGuardSession; exact twoFlight_verified_printer_sender D p2_0 p2_1 (by decide)

/-! ## Extension: the MLS epoch LOOP (recurring form, parametric in depth `n`)

An MLS member commits repeatedly, the epoch advancing each round. `MProto` is
inductive, so the loop is stated parametrically: for every depth `n`, the
`n`-fold unrolling of the commit loop satisfies the chain. -/

/-- One broadcast commit round (coordinator broadcasts to the two other members),
continuing with `rest`. -/
def bcastRound (rest : ChoreoProg (bcastCfg 3) Unit) : ChoreoProg (bcastCfg 3) Unit :=
  sendRecv bcast3Coord bcast3R1 () (sendRecv bcast3Coord bcast3R2 () rest)

/-- The committer's choreography over `n` epochs: `n` broadcast rounds, then done. -/
def mlsLoopSession : ℕ → ChoreoProg (bcastCfg 3) Unit
  | 0 => .ret ()
  | n + 1 => bcastRound (mlsLoopSession n)

/-- The committer's FSM step-list over `n` epochs: `n` copies of `send r1 · send r2`. -/
def mlsLoopSteps : ℕ → List (FsmStep (Party' (bcastCfg 3)))
  | 0 => []
  | n + 1 => FsmStep.send bcast3R1 :: FsmStep.send bcast3R2 :: mlsLoopSteps n

/-- **MLS loop identity.** For every depth `n`, the `n`-epoch committer FSM folds
to `projProto` of the `n`-round broadcast choreography. -/
theorem mls_loop_identity (D : Defaults (bcastCfg 3)) (n : ℕ) :
    fsmSession (mlsLoopSteps n) = projProto D bcast3Coord (mlsLoopSession n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold mlsLoopSteps mlsLoopSession bcastRound
    rw [projProto_sendRecv_sender D bcast3Coord bcast3R1 (by decide),
        projProto_sendRecv_sender D bcast3Coord bcast3R2 (by decide)]
    simp only [fsmSession, ih]

/-- **Verified printer — the MLS epoch loop.** For every depth `n`, the AST the
printer emits for the `n`-epoch committer denotes to exactly `projProto` of the
`n`-round choreography. The verified-printer chain holds for the whole loop. -/
theorem mls_loop_verified_printer (D : Defaults (bcastCfg 3)) (n : ℕ) :
    denote (emit (mlsLoopSteps n)) = projProto D bcast3Coord (mlsLoopSession n) := by
  rw [denote_emit]; exact mls_loop_identity D n

/-! The concrete syntax the printer emits for the NoiseIK initiator: a
two-transition typestate skeleton. A static pin of `pp` against silent change;
it evaluates two string concatenations, so it is a `#guard` rather than a
kernel proof (`Nat.repr` does not reduce in a module). -/
#guard pp (fun p => toString p.val) (emit noiseIKInitiatorSteps) ==
    "impl S0 { pub fn step0<G: Ghost>(self, g: &mut G) -> S1 { g.send_to(1); S1 } }\n" ++
    "impl S1 { pub fn step1<G: Ghost>(self, g: &mut G) -> S2 { g.recv_from(1); S2 } }"

end CatCrypt.Crypto.Choreography.Session.Examples
