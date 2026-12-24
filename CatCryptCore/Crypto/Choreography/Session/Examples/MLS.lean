/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Session.Broadcast

/-!
# MLS group-key update as a multiparty session

Messaging Layer Security (MLS, RFC 9420) advances a group's shared key in
discrete *epochs*. In each epoch a designated **committer** assembles a Commit
message (bundling the epoch's key package / path updates) and disseminates it to
every other group member; on receipt each member derives the new epoch secret.
This file internalises **one MLS epoch's group-key-update message flow** as a
**synchronous broadcast session** on the multiparty session layer of
`Session/Multiparty.lean`, so the committer→members fan-out inherits
realisability and deadlock-freedom from the matched-fragment machinery of
`Session/ProjectionConsistency.lean` (via `Session/Broadcast.lean`).

Unlike the other examples in this directory, there is **no existing MLS
`*ChorAtomic` choreography**: this file authors the group-key choreography
directly in the session fragment, over an `n`-member configuration `mlsCfg n`.

* `committer n hn` is group member `0`; `otherMembers n hn` is every other
  member.
* `mlsEpochUpdate n hn keyMsg` models the epoch commit as the committer
  `bcast`-ing the epoch key message `keyMsg` to those members, then returning.
* `mls_epoch_linear` shows the epoch block is `Linear`.
* `mls_epoch_reaches` is the realisability corollary: the projected family
  reaches an `AllDone` assignment, so the update is a deadlock-free session.
* `mlsProposeCommit` enriches the flow with an MLS *proposal* round — a member
  first `sendRecv`s a proposal to the committer, who then broadcasts the commit
  — and `mlsTwoEpochs` sequences two epochs, each proved realisable, showing the
  epoch block composes.

## Scope and the remaining bridge

This models a **single MLS epoch's group-key-update message flow** (committer
broadcasts the commit to members) as a synchronous broadcast session, and proves
that flow realisable / deadlock-free for one epoch. Like `Examples/FeldmanVSS.lean`
and `Examples/SPDZ.lean`, the broadcast is modelled via `bcast` (iterated matched
`sendRecv`) under a synchrony assumption; the per-member epoch-secret derivation
is a transparent local computation and carries no communication, so it is omitted
from the session model.

MLS's continuous, unbounded, post-compromise-secure group-key evolution — an
epoch whose Commit refers to its own successor epoch — lies outside this
per-epoch, finite-depth session model: it needs guarded recursion over the
interaction-tree model. The per-epoch session model carries no recursive
concurrent-UC statement, and nothing here assumes one.

## References

* Barnes, Beurdouche, Robert, Millican, Omara, Cohn-Gordon. *The Messaging Layer
  Security (MLS) Protocol.* RFC 9420, 2023.
* Honda, Yoshida, Carbone. *Multiparty Asynchronous Session Types.* POPL 2008.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Session.Examples

open CatCrypt.Crypto.Choreography.Atomic
open CatCrypt.Crypto.Choreography.Session

/-! ## The MLS group configuration -/

/-- A minimal `n`-member MLS group configuration: `n` parties, with the Commit /
key-package payload modelled abstractly by `Unit` messages and trivial local
signatures (the epoch-secret derivation is a transparent local computation). -/
abbrev mlsCfg (n : Nat) : ChoreoConfig' where
  numParties := n
  Msg := Unit
  LocalSig := fun _ => { Shape := Empty, Pos := fun e => e.elim }

variable (n : Nat) (hn : 0 < n)

/-- The epoch committer: group member `0`. -/
def committer : Party' (mlsCfg n) := ⟨0, hn⟩

/-! ## Receivers: all members except the committer -/

/-- The commit receivers: every member of the MLS group except the committer. -/
def otherMembers : List (Party' (mlsCfg n)) :=
  (List.finRange n).filter (fun p => p ≠ committer n hn)

/-- The committer is distinct from every other member: the receivers are exactly
the members filtered to exclude the committer. -/
theorem committer_notin_otherMembers :
    ∀ r ∈ otherMembers n hn, committer n hn ≠ r := by
  intro r hr
  rw [otherMembers, List.mem_filter] at hr
  exact Ne.symm (by simpa using hr.2)

/-! ## The epoch group-key-update session -/

/-- One MLS epoch's group-key update as a synchronous broadcast session: the
committer broadcasts the epoch Commit / key message `keyMsg` to every other group
member, then returns. Modelled as an iterated matched `sendRecv` block; the
per-member epoch-secret derivation is transparent and omitted. -/
def mlsEpochUpdate (keyMsg : (mlsCfg n).Msg) : ChoreoProg (mlsCfg n) Unit :=
  bcast (committer n hn) (otherMembers n hn) keyMsg (.ret ())

/-- The epoch update session is `Linear`: each member contributes one matched
`sendRecv` step and the fold ends in the return. -/
theorem mls_epoch_linear (keyMsg : (mlsCfg n).Msg) :
    Linear (mlsEpochUpdate n hn keyMsg) :=
  linear_bcast _ _ _ _ (Linear.ret ()) (committer_notin_otherMembers n hn)

/-- **Deadlock-free epoch update.** The projected family of one MLS epoch's
group-key-update session reaches an `AllDone` assignment via synchronous
`GStep`s, so the committer→members commit fan-out is a realisable, deadlock-free
multiparty session. -/
theorem mls_epoch_reaches (D : Defaults (mlsCfg n)) (keyMsg : (mlsCfg n).Msg) :
    ∃ Γf, GStepStar (fun p => projProto D p (mlsEpochUpdate n hn keyMsg)) Γf ∧
      AllDone Γf :=
  projFamily_bcast_reaches D _ _ _ (.ret ()) (Linear.ret ())
    (committer_notin_otherMembers n hn)

/-! ## A proposal + commit round -/

/-- An MLS *propose-then-commit* round as a synchronous session: a member
`proposer` first sends a Proposal to the committer (a matched `sendRecv`), who
then broadcasts the resulting Commit `keyMsg` to every other member, then
returns. -/
def mlsProposeCommit (proposer : Party' (mlsCfg n))
    (proposalMsg keyMsg : (mlsCfg n).Msg) : ChoreoProg (mlsCfg n) Unit :=
  sendRecv proposer (committer n hn) proposalMsg
    (bcast (committer n hn) (otherMembers n hn) keyMsg (.ret ()))

/-- The propose-then-commit session is `Linear`: the proposal is one matched
`sendRecv` step, followed by the commit broadcast block. Requires the proposer to
differ from the committer. -/
theorem mls_propose_commit_linear (proposer : Party' (mlsCfg n))
    (hpc : proposer ≠ committer n hn) (proposalMsg keyMsg : (mlsCfg n).Msg) :
    Linear (mlsProposeCommit n hn proposer proposalMsg keyMsg) :=
  Linear.step proposer (committer n hn) hpc proposalMsg _
    (linear_bcast _ _ _ _ (Linear.ret ()) (committer_notin_otherMembers n hn))

/-- **Deadlock-free propose-then-commit round.** The projected family of the
propose+commit session reaches an `AllDone` assignment via synchronous
`GStep`s. -/
theorem mls_propose_commit_reaches (D : Defaults (mlsCfg n))
    (proposer : Party' (mlsCfg n)) (hpc : proposer ≠ committer n hn)
    (proposalMsg keyMsg : (mlsCfg n).Msg) :
    ∃ Γf, GStepStar
        (fun p => projProto D p (mlsProposeCommit n hn proposer proposalMsg keyMsg))
        Γf ∧ AllDone Γf :=
  projFamily_linear_reaches D _ (mls_propose_commit_linear n hn proposer hpc proposalMsg keyMsg)

/-! ## A two-epoch sequence -/

/-- Two consecutive MLS epochs as one session: the committer broadcasts the first
epoch's Commit `m₁`, then the second epoch's Commit `m₂`, each to every other
member, then returns. Shows that the per-epoch broadcast block composes into a
multi-epoch schedule. -/
def mlsTwoEpochs (m₁ m₂ : (mlsCfg n).Msg) : ChoreoProg (mlsCfg n) Unit :=
  bcast (committer n hn) (otherMembers n hn) m₁
    (bcast (committer n hn) (otherMembers n hn) m₂ (.ret ()))

/-- The two-epoch session is `Linear`: each epoch contributes one matched
`sendRecv` step per member, and the fold ends in the return. -/
theorem mls_two_epochs_linear (m₁ m₂ : (mlsCfg n).Msg) :
    Linear (mlsTwoEpochs n hn m₁ m₂) :=
  linear_bcast _ _ _ _
    (linear_bcast _ _ _ _ (Linear.ret ()) (committer_notin_otherMembers n hn))
    (committer_notin_otherMembers n hn)

/-- **Deadlock-free two-epoch sequence.** The projected family of the two-epoch
session reaches an `AllDone` assignment via synchronous `GStep`s, so the
back-to-back epoch schedule is a realisable, deadlock-free multiparty session. -/
theorem mls_two_epochs_reaches (D : Defaults (mlsCfg n)) (m₁ m₂ : (mlsCfg n).Msg) :
    ∃ Γf, GStepStar (fun p => projProto D p (mlsTwoEpochs n hn m₁ m₂)) Γf ∧ AllDone Γf :=
  projFamily_bcast_reaches D _ _ _ _
    (linear_bcast _ _ _ _ (Linear.ret ()) (committer_notin_otherMembers n hn))
    (committer_notin_otherMembers n hn)

end CatCrypt.Crypto.Choreography.Session.Examples
