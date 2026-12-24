/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Session.LinearLocal

/-!
# Consistency of the matched session fragment

`ProjectionConsistency.lean` and `LinearLocal.lean` prove *realisability* for the
matched fragment (`Linear` / `LinearL`): the projected family reaches an
`AllDone` assignment. Realisability shows one live schedule exists; it does not
yet rule out a *different* reachable schedule that deadlocks. This file closes
that gap: it proves full **consistency** (`Consistent`, the Multris
deadlock-freedom condition — *every* reachable assignment is finished or can
step) for the matched fragment.

The engine is a syntactic model of a matched session:

* `Block` is one synchronous communication `s → r` carrying payload `m` with
  `s ≠ r`.
* `blockProto blocks p` folds a list of blocks into party `p`'s local
  `MProto`: `p` sends at each block it is the source of, receives at each block
  it is the target of, and is transparent elsewhere. `familyOf blocks` is the
  whole assignment.
* `familyOf_head_step` — the head block of a non-empty list is *always*
  fireable: its source is at a send-head and its target at the matching
  recv-head. Hence `familyOf_progress`: no non-empty `familyOf` state is stuck.
* `familyOf_preservation` — every `GStep` from a `familyOf` state lands in
  another `familyOf` state (it fires exactly one block, either the head or one
  that commutes past it). Progress + preservation give the invariant
  `∃ bs, Γ = familyOf bs`, and `consistent_of_invariant` yields
  `familyOf_consistent`.
* `linearL_consistent` transports this to projected choreographies: the
  projected family of any `LinearL` choreography is `familyOf` of the extracted
  block list, hence consistent.

## Scope

This proves *consistency* — deadlock-freedom, that every reachable state
progresses — for the matched fragment, i.e. `LinearL ⟹ Consistent`. This is
strictly stronger than the earlier realisability result (one terminating
schedule), which does not by itself preclude a reachable deadlock on a different
interleaving.

`WellProjectedAt` alone does **not** imply consistency: a party sitting at a
`recv` with no matching `send` is well-projected yet deadlocks. Membership in
the matched fragment (`LinearL`) is exactly the communication-safety hypothesis
that raw well-projection lacks — every `recv` is paired with its `send` by
construction of `sendRecv`.

The asynchronous refinement (`familyOf ⟹ AConsistent` over `Session/Async.lean`
buffers, accounting for in-flight sends) is not treated here; the synchronous
`GStep` model above is the target.

## References

* Hinrichsen, Jacobs, Krebbers. *Multris: Functional Verification of Multiparty
  Message Passing in Separation Logic.* OOPSLA 2024.
* Honda, Yoshida, Carbone. *Multiparty Asynchronous Session Types.* POPL 2008.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Session

universe u v

/-! ## Communication blocks -/

/-- One synchronous communication block: source `s` sends payload `m` to target
`r`, with `s ≠ r`. A matched session is a finite list of these. -/
structure Block (P : Type u) (V : Type v) where
  /-- The sending party. -/
  s : P
  /-- The receiving party. -/
  r : P
  /-- The payload sent. -/
  m : V
  /-- Source and target are distinct. -/
  hsr : s ≠ r

variable {P : Type u} {V : Type v} [DecidableEq P]

/-- Party `p`'s local session protocol for a block list: it sends at each block
it sources, receives at each block it targets, and is transparent at blocks it
does not participate in. -/
def blockProto (blocks : List (Block P V)) (p : P) : MProto P V :=
  blocks.foldr (fun b acc =>
    if p = b.s then .send b.r (fun v => v = b.m) (fun _ => acc)
    else if p = b.r then .recv b.s (fun _ => True) (fun _ => acc)
    else acc) .done

/-- The protocol assignment of a block list: one `blockProto` per party. -/
def familyOf (blocks : List (Block P V)) : Assign P V := fun p => blockProto blocks p

/-- Unfolding `blockProto` at a cons: the head block contributes a `send` at its
source, a `recv` at its target, and nothing elsewhere. -/
theorem blockProto_cons (b : Block P V) (rest : List (Block P V)) (p : P) :
    blockProto (b :: rest) p =
      (if p = b.s then MProto.send b.r (fun v => v = b.m) (fun _ => blockProto rest p)
       else if p = b.r then MProto.recv b.s (fun _ => True) (fun _ => blockProto rest p)
       else blockProto rest p) := rfl

/-- The one-block prefix operation on an assignment, matching `blockProto`'s
head contribution. Prepending a block to a list applies this to the tail's
family (`familyOf_cons`). -/
def consBlock (b : Block P V) (Γ : Assign P V) : Assign P V :=
  fun p => if p = b.s then MProto.send b.r (fun v => v = b.m) (fun _ => Γ p)
           else if p = b.r then MProto.recv b.s (fun _ => True) (fun _ => Γ p)
           else Γ p

/-- Prepending a block to a list prepends `consBlock` to its family. -/
theorem familyOf_cons (b : Block P V) (bs : List (Block P V)) :
    familyOf (b :: bs) = consBlock b (familyOf bs) := by
  funext p; rfl

/-- `consBlock` commutes with a point-update at any party outside the block's
two endpoints. -/
theorem update_consBlock (b : Block P V) (Γ : Assign P V) (q : P) (Z : MProto P V)
    (hqs : q ≠ b.s) (hqr : q ≠ b.r) :
    update (consBlock b Γ) q Z = consBlock b (update Γ q Z) := by
  funext p
  simp only [update, consBlock]
  by_cases hpq : p = q
  · subst hpq
    simp only [ite_eq_right hqs, ite_eq_right hqr]
  · simp only [ite_eq_right hpq]

/-- **Firing the head block.** The double update produced by a `GStep` at the
head block's endpoints erases exactly that block, returning the tail's family. -/
theorem familyOf_fire (b : Block P V) (rest : List (Block P V)) :
    update (update (familyOf (b :: rest)) b.s (blockProto rest b.s)) b.r (blockProto rest b.r)
      = familyOf rest := by
  funext p
  simp only [update, familyOf]
  by_cases hpr : p = b.r
  · subst hpr; rw [ite_eq_left rfl]
  · rw [ite_eq_right hpr]
    by_cases hps : p = b.s
    · subst hps; rw [ite_eq_left rfl]
    · rw [ite_eq_right hps, blockProto_cons, ite_eq_right hps, ite_eq_right hpr]

/-! ## Progress: the head block is always fireable -/

/-- **Head-block progress.** For a non-empty block list, the head block is a
live synchronous step: its source is at a matching send-head and its target at
the matching recv-head, so the family `GStep`s to the tail's family. -/
theorem familyOf_head_step (b : Block P V) (rest : List (Block P V)) :
    GStep (familyOf (b :: rest)) (familyOf rest) := by
  have hsend : familyOf (b :: rest) b.s
      = MProto.send b.r (fun v => v = b.m) (fun _ => blockProto rest b.s) := by
    show blockProto (b :: rest) b.s = _
    rw [blockProto_cons, ite_eq_left rfl]
  have hrecv : familyOf (b :: rest) b.r
      = MProto.recv b.s (fun _ => True) (fun _ => blockProto rest b.r) := by
    show blockProto (b :: rest) b.r = _
    rw [blockProto_cons, ite_eq_right (Ne.symm b.hsr), ite_eq_left rfl]
  rw [← familyOf_fire b rest]
  exact GStep.comm (Γ := familyOf (b :: rest)) (s := b.s) (r := b.r) (v := b.m)
    (Φ := fun v => v = b.m) (Ψ := fun _ => True)
    (ks := fun _ => blockProto rest b.s) (kr := fun _ => blockProto rest b.r)
    hsend hrecv b.hsr rfl trivial

/-- **Progress for every family state.** A `familyOf` assignment is finished (if
the list is empty) or can take a step (fire its head block). -/
theorem familyOf_progress (blocks : List (Block P V)) : Progress (familyOf blocks) := by
  cases blocks with
  | nil => exact Or.inl (fun _ => rfl)
  | cons b rest => exact Or.inr ⟨_, familyOf_head_step b rest⟩

/-! ## Preservation: every step erases one block -/

/-- **Preservation.** Every `GStep` out of a `familyOf` state lands in another
`familyOf` state: the step fires some block, and the remaining assignment is the
family of the list with that block removed. -/
theorem familyOf_preservation (blocks : List (Block P V)) {Γ' : Assign P V}
    (h : GStep (familyOf blocks) Γ') : ∃ blocks', Γ' = familyOf blocks' := by
  induction blocks generalizing Γ' with
  | nil =>
      cases h with
      | comm hs hr hne hΦ hΨ => simp [familyOf, blockProto] at hs
  | cons b rest ih =>
      cases h with
      | comm hs hr hne hΦ hΨ =>
          rename_i s r v Φ Ψ ks kr
          rw [familyOf_cons] at hs hr
          simp only [consBlock] at hs hr
          by_cases hsbs : s = b.s
          · -- fires the head block `b`
            subst hsbs
            rw [ite_eq_left rfl] at hs
            injection hs with e1 e2 e3
            subst e1
            rw [ite_eq_right (Ne.symm b.hsr), ite_eq_left rfl] at hr
            injection hr with f1 f2 f3
            subst e3; subst f3
            exact ⟨rest, familyOf_fire b rest⟩
          · rw [ite_eq_right hsbs] at hs
            by_cases hsbr : s = b.r
            · subst hsbr; rw [ite_eq_left rfl] at hs; simp at hs
            · rw [ite_eq_right hsbr] at hs
              by_cases hrbs : r = b.s
              · subst hrbs; rw [ite_eq_left rfl] at hr; simp at hr
              · rw [ite_eq_right hrbs] at hr
                by_cases hrbr : r = b.r
                · subst hrbr; rw [ite_eq_left rfl] at hr
                  injection hr with g1 g2 g3
                  exact absurd g1.symm hsbs
                · rw [ite_eq_right hrbr] at hr
                  obtain ⟨rest', hrest'⟩ := ih (GStep.comm hs hr hne hΦ hΨ)
                  refine ⟨b :: rest', ?_⟩
                  rw [familyOf_cons b rest,
                      update_consBlock b (familyOf rest) s (ks v) hsbs hsbr,
                      update_consBlock b (update (familyOf rest) s (ks v)) r (kr v) hrbs hrbr,
                      familyOf_cons b rest', ← hrest']

/-! ## Consistency -/

/-- **Consistency of the matched fragment.** The projected family of any block
list is `Consistent`: every reachable assignment is finished or can step, so no
reachable state deadlocks. The invariant is "is the family of some block list",
preserved by every step (`familyOf_preservation`) and entailing progress
(`familyOf_progress`). -/
theorem familyOf_consistent (blocks : List (Block P V)) : Consistent (familyOf blocks) :=
  consistent_of_invariant (I := fun Γ => ∃ bs, Γ = familyOf bs)
    (fun hI hstep => by
      obtain ⟨bs, rfl⟩ := hI
      exact familyOf_preservation bs hstep)
    (fun hI => by
      obtain ⟨bs, rfl⟩ := hI
      exact familyOf_progress bs)
    ⟨blocks, rfl⟩

/-! ## Bridge to projected choreographies -/

section Bridge

open CatCrypt.Crypto.Choreography.Atomic

variable {cfg : ChoreoConfig'} [DecidableEq (Party' cfg)] (D : Defaults cfg)

/-- The projected family of a `LinearL` choreography is the family of a block
list. The blocks are exactly the matched `sendRecv` communications; local
operations are transparent and contribute none. -/
theorem exists_blocks {Out : Type} {c : ChoreoProg cfg Out} (h : LinearL D c) :
    ∃ bs, (fun p => projProto D p c) = familyOf bs := by
  induction h with
  | ret a => exact ⟨[], by funext p; rw [projProto_ret]; rfl⟩
  | sendRecv s r hsr m rest _ ih =>
      obtain ⟨bs, hbs⟩ := ih
      refine ⟨⟨s, r, m, hsr⟩ :: bs, ?_⟩
      rw [familyOf_cons, ← hbs]
      funext p
      by_cases hps : p = s
      · subst hps
        rw [projProto_sendRecv_sender D p r hsr m rest]
        simp [consBlock]
      · by_cases hpr : p = r
        · subst hpr
          rw [projProto_sendRecv_receiver D s p hsr m rest]
          simp [consBlock, hps]
        · rw [projProto_sendRecv_bystander D s r p hps hpr m rest]
          simp only [consBlock]
          rw [ite_eq_right hps, ite_eq_right hpr]
  | localStep q o k _ ih =>
      obtain ⟨bs, hbs⟩ := ih
      refine ⟨bs, ?_⟩
      funext p
      rw [projProto_localOp]
      exact congrFun hbs p

/-- **Consistency of a matched choreography's projection.** The projected family
of any `LinearL` choreography is `Consistent`: no reachable protocol state
deadlocks. This is the deadlock-freedom guarantee for the matched (synchronous)
fragment — communication safety by fragment membership, upgraded from
realisability to full consistency. -/
theorem linearL_consistent {Out : Type} (c : ChoreoProg cfg Out) (h : LinearL D c) :
    Consistent (fun p => projProto D p c) := by
  obtain ⟨bs, hbs⟩ := exists_blocks D h
  rw [hbs]
  exact familyOf_consistent bs

end Bridge

end CatCrypt.Crypto.Choreography.Session
