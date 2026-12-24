/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Session.Projection

/-!
# Projection consistency for the matched (synchronous) fragment

`Projection.lean` reads a choreography as a family of local session protocols
`fun p => projProto D p c : Assign (Party' cfg) cfg.Msg`, and `Multiparty.lean`
supplies the multiparty step relation `GStep` on such families together with the
`Consistent` / `AllDone` / `Progress` vocabulary. This file connects the two for
the *matched* fragment: a choreography built from `sendRecv` blocks, in which
every `send s r m` is immediately followed by the matching `receive s r`.

* `sendRecv s r m rest` is the matched send+receive smart constructor.
* `projProto_sendRecv_*` compute the projected family at the sender, the
  receiver, and any bystander.
* `projFamily_sendRecv_step` is the key one-step reduction: the projected
  family of `sendRecv s r m rest` `GStep`s to the projected family of `rest`.
* `Linear` is the fragment of choreographies that are finite sequences of
  matched `sendRecv` blocks; `projFamily_linear_reaches` proves realisability —
  the projected family of a `Linear` choreography reaches an `AllDone`
  assignment, hence never deadlocks.

## References

* Honda, Yoshida, Carbone. *Multiparty Asynchronous Session Types.* POPL 2008.
* Cruz-Filipe, Montesi. *A Core Model for Choreographic Programming.* TCS 2020.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Session

open CatCrypt.Crypto.Choreography.Atomic

variable {cfg : ChoreoConfig'} [DecidableEq (Party' cfg)]

/-! ## The matched send+receive block -/

/-- The matched send+receive smart constructor: `s` sends `m` to `r` and `r`
immediately receives it, then the choreography continues with `rest`. This is
the synchronous communication block whose projection is a single `GStep`. -/
def sendRecv (s r : Party' cfg) (m : cfg.Msg) {Out : Type} (rest : ChoreoProg cfg Out) :
    ChoreoProg cfg Out :=
  .op (.send s r m) (fun _ => .op (.receive s r) (fun _ => rest))

/-! ## Projection of a matched block -/

/-- At the sender, the projected block is a `send` to `r` demanding payload `m`,
continuing into the projection of `rest`. -/
theorem projProto_sendRecv_sender (D : Defaults cfg) (s r : Party' cfg) (hsr : s ≠ r)
    (m : cfg.Msg) {Out : Type} (rest : ChoreoProg cfg Out) :
    projProto D s (sendRecv s r m rest) =
      .send r (fun v => v = m) (fun _ => projProto D s rest) := by
  simp only [sendRecv, projProto, projStep, ite_eq_right hsr, ite_true]

/-- At the receiver, the projected block is a `recv` from `s` (accepting any
payload), continuing into the projection of `rest`. -/
theorem projProto_sendRecv_receiver (D : Defaults cfg) (s r : Party' cfg) (hsr : s ≠ r)
    (m : cfg.Msg) {Out : Type} (rest : ChoreoProg cfg Out) :
    projProto D r (sendRecv s r m rest) =
      .recv s (fun _ => True) (fun _ => projProto D r rest) := by
  simp only [sendRecv, projProto, projStep, ite_eq_right (Ne.symm hsr), ite_true]

/-- At any bystander `p` (neither sender nor receiver), the matched block is
invisible: the projection agrees with the projection of `rest`. -/
theorem projProto_sendRecv_bystander (D : Defaults cfg) (s r p : Party' cfg)
    (hps : p ≠ s) (hpr : p ≠ r)
    (m : cfg.Msg) {Out : Type} (rest : ChoreoProg cfg Out) :
    projProto D p (sendRecv s r m rest) = projProto D p rest := by
  simp only [sendRecv, projProto, projStep, ite_eq_right hps, ite_eq_right hpr]

/-! ## The key one-step reduction -/

/-- **Key lemma.** The projected family of a matched `sendRecv s r m rest` takes
exactly one synchronous `GStep` to the projected family of `rest`: the sender's
`send` meets the receiver's `recv` on payload `m`, and every bystander is
unchanged. -/
theorem projFamily_sendRecv_step (D : Defaults cfg) (s r : Party' cfg) (hsr : s ≠ r)
    (m : cfg.Msg) {Out : Type} (rest : ChoreoProg cfg Out) :
    GStep (fun p => projProto D p (sendRecv s r m rest))
          (fun p => projProto D p rest) := by
  set F : Assign (Party' cfg) cfg.Msg := fun p => projProto D p (sendRecv s r m rest) with hF
  set Frest : Assign (Party' cfg) cfg.Msg := fun p => projProto D p rest with hFrest
  have hEq : update (update F s (Frest s)) r (Frest r) = Frest := by
    funext p
    simp only [update]
    by_cases hpr : p = r
    · subst hpr; rw [ite_eq_left rfl]
    · rw [ite_eq_right hpr]
      by_cases hps : p = s
      · subst hps; rw [ite_eq_left rfl]
      · rw [ite_eq_right hps]
        exact projProto_sendRecv_bystander D s r p hps hpr m rest
  rw [← hEq]
  exact GStep.comm (Γ := F) (s := s) (r := r) (v := m)
    (Φ := fun v => v = m) (Ψ := fun _ => True)
    (ks := fun _ => Frest s) (kr := fun _ => Frest r)
    (projProto_sendRecv_sender D s r hsr m rest)
    (projProto_sendRecv_receiver D s r hsr m rest)
    hsr rfl trivial

/-! ## The linear fragment and realisability -/

/-- The matched (synchronous) fragment: a choreography that is a finite sequence
of matched `sendRecv` blocks ending in a return. -/
inductive Linear : {Out : Type} → ChoreoProg cfg Out → Prop where
  | ret {Out : Type} (a : Out) : Linear (.ret a)
  | step {Out : Type} (s r : Party' cfg) (hsr : s ≠ r) (m : cfg.Msg)
      (rest : ChoreoProg cfg Out) :
      Linear rest → Linear (sendRecv s r m rest)

/-- **Realisability.** The projected family of a `Linear` choreography reaches an
`AllDone` assignment via a sequence of synchronous `GStep`s. Combined with
`Consistent.deadlock_free`, this witnesses that the matched fragment never
deadlocks: every matched block is a live step and the sequence terminates. -/
theorem projFamily_linear_reaches (D : Defaults cfg) {Out : Type} (c : ChoreoProg cfg Out)
    (h : Linear c) :
    ∃ Γf, GStepStar (fun p => projProto D p c) Γf ∧ AllDone Γf := by
  induction h with
  | ret a => exact ⟨_, .refl _, by intro p; simp [projProto_ret]⟩
  | step s r hsr m rest _ ih =>
      obtain ⟨Γf, hstar, hdone⟩ := ih
      exact ⟨Γf, .step (projFamily_sendRecv_step D s r hsr m rest) hstar, hdone⟩

end CatCrypt.Crypto.Choreography.Session
