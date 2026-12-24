/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Session.ProjectionConsistency

/-!
# Projection consistency for the matched fragment with interspersed local operations

`ProjectionConsistency.lean` proves realisability for the *matched* fragment
(`Linear`): choreographies that are finite sequences of matched `sendRecv`
blocks. Real protocol choreographies also interleave *local computation*
between communications — sampling a nonce, hashing, deriving a key — which the
`localOp` operation models.

A local operation is invisible to the session view: `projStep` feeds the
placeholder response `D.local_resp q o` to the continuation and emits no
protocol node (`Projection.lean`). So a local step is transparent at the family
level — the projected family of `.op (.localOp q o) k` is definitionally equal
to the projected family of `k (D.local_resp q o)`, with no `GStep` taken.

This file extends the realisable fragment from `Linear` to `LinearL`, which
additionally allows a local operation in front of any realisable continuation,
and proves realisability (`projFamily_linearL_reaches`) still holds. `LinearL`
strictly contains `Linear` (`linear_to_linearL`).

## References

* Honda, Yoshida, Carbone. *Multiparty Asynchronous Session Types.* POPL 2008.
* Cruz-Filipe, Montesi. *A Core Model for Choreographic Programming.* TCS 2020.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Session

open CatCrypt.Crypto.Choreography.Atomic

variable {cfg : ChoreoConfig'} [DecidableEq (Party' cfg)]

/-! ## Transparency of a local operation -/

/-- A local operation is transparent to the session view: the projection of
`.op (.localOp q o) k` at any party `p` equals the projection of the
continuation `k` fed the placeholder response `D.local_resp q o`, with no
protocol node emitted. -/
theorem projProto_localOp (D : Defaults cfg) (p : Party' cfg) (q : Party' cfg)
    (o : (cfg.LocalSig q).Shape) {Out : Type}
    (k : (cfg.LocalSig q).Pos o → ChoreoProg cfg Out) :
    projProto D p (.op (.localOp q o) k) = projProto D p (k (D.local_resp q o)) := by
  exact (projProto_op D p _ _).trans rfl

/-! ## The matched fragment with interspersed local operations -/

/-- The matched fragment extended with interspersed local operations: a
choreography that is a finite sequence of matched `sendRecv` blocks and local
operations, ending in a return. Because a local operation fixes its response to
the placeholder `D.local_resp`, this fragment is parameterised by `D`. -/
inductive LinearL (D : Defaults cfg) : {Out : Type} → ChoreoProg cfg Out → Prop where
  | ret {Out : Type} (a : Out) : LinearL D (.ret a)
  | sendRecv {Out : Type} (s r : Party' cfg) (hsr : s ≠ r) (m : cfg.Msg)
      (rest : ChoreoProg cfg Out) :
      LinearL D rest → LinearL D (sendRecv s r m rest)
  | localStep {Out : Type} (q : Party' cfg) (o : (cfg.LocalSig q).Shape)
      (k : (cfg.LocalSig q).Pos o → ChoreoProg cfg Out) :
      LinearL D (k (D.local_resp q o)) → LinearL D (.op (.localOp q o) k)

/-! ## Realisability -/

/-- **Realisability.** The projected family of a `LinearL` choreography reaches
an `AllDone` assignment via a sequence of synchronous `GStep`s. Each matched
`sendRecv` block is a live synchronous step; each interspersed local operation
is transparent (no step) because it emits no protocol node. -/
theorem projFamily_linearL_reaches (D : Defaults cfg) {Out : Type} (c : ChoreoProg cfg Out)
    (h : LinearL D c) :
    ∃ Γf, GStepStar (fun p => projProto D p c) Γf ∧ AllDone Γf := by
  induction h with
  | ret a => exact ⟨_, .refl _, by intro p; simp [projProto_ret]⟩
  | sendRecv s r hsr m rest _ ih =>
      obtain ⟨Γf, hstar, hdone⟩ := ih
      exact ⟨Γf, .step (projFamily_sendRecv_step D s r hsr m rest) hstar, hdone⟩
  | localStep q o k _ ih =>
      obtain ⟨Γf, hstar, hdone⟩ := ih
      refine ⟨Γf, ?_, hdone⟩
      have hfam : (fun p => projProto D p (.op (.localOp q o) k))
                = (fun p => projProto D p (k (D.local_resp q o))) := by
        funext p; exact projProto_localOp D p q o k
      rw [hfam]; exact hstar

/-! ## `LinearL` extends `Linear` -/

omit [DecidableEq (Party' cfg)] in
/-- Every `Linear` choreography is `LinearL`: the local-free matched fragment
embeds into the fragment with interspersed local operations. -/
theorem linear_to_linearL (D : Defaults cfg) {Out : Type} (c : ChoreoProg cfg Out)
    (h : Linear c) : LinearL D c := by
  induction h with
  | ret a => exact .ret a
  | step s r hsr m rest _ ih => exact .sendRecv s r hsr m rest ih

end CatCrypt.Crypto.Choreography.Session
