/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Session.ProjectionConsistency
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Basic

/-!
# Synchronous broadcast for the session layer

`ProjectionConsistency.lean` develops the *matched* fragment: choreographies
built from `sendRecv s r m rest` blocks, in which every `send s r m` is
immediately followed by the matching `receive s r`. It proves that `Linear`
choreographies (finite sequences of matched blocks) are realisable —
`projFamily_linear_reaches` shows the projected family reaches an `AllDone`
assignment, hence never deadlocks.

This file adds a **synchronous broadcast** extension. A broadcast of `m` from a
sender `s` to a list of receivers `recvs` is modelled as an iterated matched
send+receive: `s` sends `m` to each receiver in turn, and each receiver
immediately receives it. This is the standard synchronous-broadcast semantics
(sequential unicast under a synchrony assumption), which is why the broadcast
block is itself a `Linear` choreography and directly inherits realisability and
deadlock-freedom from the matched-fragment machinery.

* `bcast s recvs m rest` folds `sendRecv` over `recvs`, so it is a matched
  block per receiver ending in `rest`.
* `linear_bcast` shows a broadcast block is `Linear` whenever the sender differs
  from every receiver and the tail is `Linear`.
* `projFamily_bcast_reaches` is the realisability corollary: the projected
  family of a `Linear`-tailed broadcast reaches `AllDone`.
* `bcast_3party_reaches` is a concrete instance: with three parties, party `0`
  broadcasts to `[1, 2]` and returns.

An asynchronous / simultaneous broadcast primitive — where `s` emits a
single message consumed by all receivers concurrently — would layer on the async
model (`Session/Async.lean`) rather than reuse `sendRecv`, and is not required
for the synchronous semantics captured here.

## References

* Honda, Yoshida, Carbone. *Multiparty Asynchronous Session Types.* POPL 2008.
* Cruz-Filipe, Montesi. *A Core Model for Choreographic Programming.* TCS 2020.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Session

open CatCrypt.Crypto.Choreography.Atomic

variable {cfg : ChoreoConfig'} [DecidableEq (Party' cfg)]

/-! ## Broadcast as iterated matched send+receive -/

/-- Synchronous broadcast of `m` from sender `s` to a list of receivers `recvs`,
continuing with `rest`. Modelled as a matched `sendRecv` block per receiver:
`s` sends `m` to each receiver in turn, each of whom immediately receives it. -/
def bcast (s : Party' cfg) (recvs : List (Party' cfg)) (m : cfg.Msg)
    {Out : Type} (rest : ChoreoProg cfg Out) : ChoreoProg cfg Out :=
  recvs.foldr (fun r acc => sendRecv s r m acc) rest

omit [DecidableEq (Party' cfg)] in
/-- A broadcast to the empty list of receivers is the continuation. -/
@[simp] theorem bcast_nil (s : Party' cfg) (m : cfg.Msg)
    {Out : Type} (rest : ChoreoProg cfg Out) :
    bcast s [] m rest = rest := rfl

omit [DecidableEq (Party' cfg)] in
/-- A broadcast to `r :: rs` sends to `r` and then broadcasts to `rs`. -/
@[simp] theorem bcast_cons (s : Party' cfg) (r : Party' cfg) (rs : List (Party' cfg))
    (m : cfg.Msg) {Out : Type} (rest : ChoreoProg cfg Out) :
    bcast s (r :: rs) m rest = sendRecv s r m (bcast s rs m rest) := rfl

/-! ## A broadcast block is `Linear` -/

omit [DecidableEq (Party' cfg)] in
/-- A synchronous broadcast block is `Linear` whenever the sender differs from
every receiver and the tail is `Linear`: each receiver contributes one matched
`sendRecv` step, and the fold ends in the `Linear` tail. -/
theorem linear_bcast (s : Party' cfg) (recvs : List (Party' cfg)) (m : cfg.Msg)
    {Out : Type} (rest : ChoreoProg cfg Out)
    (hrest : Linear rest) (hne : ∀ r ∈ recvs, s ≠ r) :
    Linear (bcast s recvs m rest) := by
  induction recvs with
  | nil => simpa using hrest
  | cons r rs ih =>
      rw [bcast_cons]
      exact Linear.step s r (hne r (List.mem_cons_self ..)) m _
        (ih (fun r' hr' => hne r' (List.mem_cons_of_mem r hr')))

/-! ## Realisability of a broadcast block -/

/-- **Realisability.** The projected family of a `Linear`-tailed synchronous
broadcast reaches an `AllDone` assignment via a sequence of synchronous
`GStep`s, so a broadcast never deadlocks. This composes `linear_bcast` with
`projFamily_linear_reaches`. -/
theorem projFamily_bcast_reaches (D : Defaults cfg) (s : Party' cfg)
    (recvs : List (Party' cfg)) (m : cfg.Msg) {Out : Type} (rest : ChoreoProg cfg Out)
    (hrest : Linear rest) (hne : ∀ r ∈ recvs, s ≠ r) :
    ∃ Γf, GStepStar (fun p => projProto D p (bcast s recvs m rest)) Γf ∧ AllDone Γf :=
  projFamily_linear_reaches D _ (linear_bcast s recvs m rest hrest hne)

/-! ## A concrete three-party broadcast -/

/-- A minimal three-party configuration with `Unit` messages and trivial local
signatures, used to exhibit a concrete broadcast. -/
abbrev cfg3 : ChoreoConfig' where
  numParties := 3
  Msg := Unit
  LocalSig := fun _ => { Shape := Empty, Pos := fun e => e.elim }

/-- **Concrete broadcast.** With three parties, party `0` broadcasts to `[1, 2]`
and then returns. The projected family reaches `AllDone`, so this broadcast is
realisable and deadlock-free. -/
theorem bcast_3party_reaches (D : Defaults cfg3) :
    ∃ Γf,
      GStepStar (fun p => projProto D p
        (bcast (cfg := cfg3) 0 [1, 2] () (.ret ()))) Γf ∧ AllDone Γf :=
  projFamily_bcast_reaches D 0 [1, 2] () (.ret ()) (.ret ())
    (by intro r hr; fin_cases hr <;> decide)

end CatCrypt.Crypto.Choreography.Session
