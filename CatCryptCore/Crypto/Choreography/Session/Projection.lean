/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Session.Multiparty
public import CatCryptCore.Crypto.Choreography.Atomic.Project

/-!
# Session-type projection of atomic choreographies

`Atomic/Project.lean` projects a choreography to a per-party *handler* on
`SPComp` (`projectAt`), and proves EPP correctness at the handler level
(`scheduledHandler = centralisedHandler`). This file projects the same
choreography to a per-party *session type* — an `MProto` — so that the family
`fun p => projProto D c p` is an `Assign`, and the multiparty consistency of
`Multiparty.lean` becomes a statement about the choreography's communication
structure.

`projProto D p c` reads the global program and keeps only the actions party `p`
participates in:

* `send s r m` at `p = s` emits `MProto.send r (· = m)`; at `p ≠ s` it is
  skipped (the receiver's action is the separate `receive s r` node).
* `receive s r` at `p = r` emits `MProto.recv s`; elsewhere the placeholder
  message `D.msg` is fed to the (well-projected, hence constant) continuation.
* `localOp q o` is internal to the session view — the placeholder response
  `D.local_resp q o` is fed to the continuation and no protocol node is emitted.

## Scope

The current projection covers the point-to-point fragment (`send`/`receive`/
`localOp`). `broadcast s m` is a one-to-many action that a single-target
`MProto.send` does not directly express; it is skipped here and left for the
multi-target extension (a broadcast folds into one `send` per receiver). The
framework's `PointToPoint` choreographies are exactly this fragment.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Session

open CatCrypt.Crypto.Choreography.Atomic

/-- A vacuous one-shape local signature: `Unit → Unit`. Local computation is
transparent to the session view, so a session model whose messages and local
operations are abstracted uses this signature for every party. -/
def trivialLocalSig : CatCrypt.Crypto.Choreography.ContainerChor.Container where
  Shape := Unit
  Pos := fun _ => Unit

variable {cfg : ChoreoConfig'} [DecidableEq (Party' cfg)]

/-- The session node party `p` emits at one operation, given the projected
continuation `cont` indexed by the operation's response. Non-recursive: keeps
the recursion in `projProto` at the plain `.op s k` shape the container free
monad accepts. -/
def projStep (D : Defaults cfg) (p : Party' cfg) (s : ChoreoOp cfg)
    (cont : ChoreoOp.Pos s → MProto (Party' cfg) cfg.Msg) :
    MProto (Party' cfg) cfg.Msg :=
  match s with
  | .send a b m => if p = a then .send b (fun v => v = m) (fun _ => cont ()) else cont ()
  | .receive a b => if p = b then .recv a (fun _ => True) (fun m => cont m) else cont D.msg
  | .broadcast _ _ => cont ()
  | .localOp q o => cont (D.local_resp q o)

/-- Session-type projection: party `p`'s local session protocol for the
choreography `c`, against placeholder defaults `D`. -/
noncomputable def projProto (D : Defaults cfg) (p : Party' cfg) {Out : Type} :
    ChoreoProg cfg Out → MProto (Party' cfg) cfg.Msg
  | .ret _ => .done
  | .op s k => projStep D p s (fun r => projProto D p (k r))

/-- The projection of a returning choreography is the finished protocol `done`. -/
@[simp] theorem projProto_ret (D : Defaults cfg) (p : Party' cfg)
    {Out : Type} (a : Out) :
    projProto D p (.ret a : ChoreoProg cfg Out) = .done := rfl

/-- The projection of an operation is `projStep` applied to the projections of its continuations. -/
theorem projProto_op (D : Defaults cfg) (p : Party' cfg)
    {Out : Type} (s : ChoreoOp cfg) (k : ChoreoOp.Pos s → ChoreoProg cfg Out) :
    projProto D p (.op s k) = projStep D p s (fun r => projProto D p (k r)) := rfl

/-- At the sender `p`, a send of `m` to `r` projects to a send to `r` of exactly `m`. -/
@[simp] theorem projProto_send_self (D : Defaults cfg) (p r : Party' cfg)
    (m : cfg.Msg) {Out : Type} (k : Unit → ChoreoProg cfg Out) :
    projProto D p (.op (.send p r m) k) =
      .send r (fun v => v = m) (fun _ => projProto D p (k ())) := by
  simp [projProto, projStep]

/-- At the receiver `p`, a receive from `s` projects to a receive from `s` that accepts every
message. -/
@[simp] theorem projProto_recv_self (D : Defaults cfg) (p s : Party' cfg)
    {Out : Type} (k : cfg.Msg → ChoreoProg cfg Out) :
    projProto D p (.op (.receive s p) k) =
      .recv s (fun _ => True) (fun m => projProto D p (k m)) := by
  simp [projProto, projStep]

end CatCrypt.Crypto.Choreography.Session
