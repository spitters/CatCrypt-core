/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Party.ProgE
public import CatCryptCore.Crypto.UCMonad.ElgotLoopback

/-!
# Choreographies parametric in an instrument monad

A choreography language and its endpoint projection over a monad `T` enriched over pointed
ω-cpos (`Elgot.OmegaMonad`), with a signature of local actions placed on footprints
(`InstrSig T`): `place s a : T ℕ` is the action `a` on the footprint `s`, and actions on
disjoint footprints commute (`InstrSig.place_comm`).

A choreography `IChor S P α` is a tree: a party applies a placed action and continues with
the outcome (`op`), a party tells a value to another party (`tell`), a party hands a footprint
over (`xfer`), a party emits an output to the environment and continues with the reply of the
environment (`io`), or the run ends (`ret`). The centralised system of a choreography has one
activation for each output: `IChor.act` runs to the next output and leaves the continuation
that waits for the reply (`IChor.Wait`). Continuations are functions of the outcome, and
knowledge of choice is the invariance of the projection at the parties that do not learn the
outcome (`IChor.Known`). Projection (`proj`) targets the party language `Party.ProgE (T ℕ)`
through the handler `instrHandler`; the projected parties are wired by the unbounded loopback
`Elgot.loopbackH` of stateful handlers (`projNetH`). Control passes between parties as a
token, so the network runs the actions in the order of the choreography.

## Main definitions

* `InstrSig T`: footprints, local actions, their placement in `T` and the commutation law.
* `IChor S P α`, `IChor.run`: choreographies and the centralised run.
* `OwnDisc`, `Owned`: ownership disciplines on footprints and well-owned choreographies.
* `IPay`, `IProg`, `passTok`, `proj`, `IChor.Known`: endpoint projection and knowledge of
  choice.
* `instrHandler`, `netR`, `netH`, `projNetH`, `initProg`: the network of the projected parties.
* `IChor.act`, `IChor.Wait`, `waitCfg`, `projNetIO`: the activations of the centralised system,
  the configuration of the parties at a waiting continuation, and the network whose external
  events are the start and the replies of the environment.

## Main results

* `InstrSig.place_comm_bind`, `IChor.run_op_swap`: placed actions on disjoint footprints
  commute under a continuation, in `T` and in the centralised run.
* `fbRunH_netH_run`: delivery of an event in the network.
* `emitRun_proj`: the projection lemma. The emit phase of the controller's projection
  followed by the network is the centralised run.
* `projNetH_run`: the projection theorem. The first activation of the network of the
  projected parties is the centralised run, for a choreography without external output.
* `emitRun_proj_act`, `projNetIO_start`, `projNetIO_reply`, `projNetIO_reply_of_sub`: every
  activation of the network of the projected parties is the activation of the centralised
  system, and it leaves the parties in the configuration of the waiting continuation.
* `ioEcho_start`, `ioEcho_reply`: the two activations of a choreography with one input and one
  output.

## References

* L. Cruz-Filipe, F. Montesi, M. Peressotti, *A Formal Theory of Choreographic Programming*,
  J. Autom. Reasoning 67 (2023): correctness of endpoint projection (`emitRun_proj`,
  `projNetH_run`, `emitRun_proj_act`).
* F. Montesi, *Introduction to Choreographies*, Cambridge University Press 2023, ch. 4 and 6:
  merge and knowledge of choice (`IChor.Known`); choreographies with external input and
  output (`io`).
* J. Paykin, Baldasty, J. Near, C. Skalka, Qoreo: linear ownership and communication as
  ownership transfer (`xfer`, `Owned`).
* A. Kock, *Monads on symmetric monoidal closed categories*, Arch. Math. 21 (1970);
  T. Carette, L. Lemonnier, V. Zamdzhiev, *Central submonads and notions of computation*,
  LICS 2023: commutation of placed actions (`InstrSig.place_comm`).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Instr

open CatCrypt.Crypto CatCrypt.Crypto.Elgot
open CatCrypt.Crypto.Party (ProgE)

/-! ## Instrument signatures -/

/-- A signature of local actions of the monad `T`: actions `Act s` on a footprint `s`, placed
in `T` with an outcome code, such that actions placed on disjoint footprints commute. -/
structure InstrSig (T : Type → Type) [Monad T] where
  /-- Footprints: the resources an action touches. -/
  Foot : Type
  /-- Disjointness of footprints. -/
  Disj : Foot → Foot → Prop
  /-- The local actions on a footprint. -/
  Act : Foot → Type
  /-- The action `a` on the footprint `s` as a computation of `T`. -/
  place : (s : Foot) → Act s → T ℕ
  /-- Actions on disjoint footprints commute. -/
  place_comm : ∀ (s t : Foot) (a : Act s) (b : Act t), Disj s t →
    (do let x ← place s a; let y ← place t b; pure (x, y)) =
      (do let y ← place t b; let x ← place s a; pure (x, y))

variable {T : Type → Type} [Monad T]

/-- Placed actions on disjoint footprints commute under a continuation. -/
theorem InstrSig.place_comm_bind [LawfulMonad T] (S : InstrSig T) {γ : Type} (s t : S.Foot)
    (a : S.Act s) (b : S.Act t) (h : S.Disj s t) (k : ℕ → ℕ → T γ) :
    (S.place s a >>= fun x => S.place t b >>= fun y => k x y) =
      (S.place t b >>= fun y => S.place s a >>= fun x => k x y) := by
  have h' := congrArg (· >>= fun p : ℕ × ℕ => k p.1 p.2) (S.place_comm s t a b h)
  simpa only [bind_assoc, pure_bind] using h'

/-! ## Choreographies -/

/-- Choreographies over the instrument signature `S` with parties `P` and result `α`. -/
inductive IChor (S : InstrSig T) (P α : Type) : Type where
  /-- The run ends with the result `a`, emitted by the party in control. -/
  | ret (a : α)
  /-- Party `p` applies the action `a` on the footprint `s` and continues with its outcome. -/
  | op (p : P) (s : S.Foot) (a : S.Act s) (k : ℕ → IChor S P α)
  /-- Party `p` tells the value `v` to party `r`, which continues with the value received. -/
  | tell (p r : P) (v : ℕ) (k : ℕ → IChor S P α)
  /-- Party `p` hands the footprint `s` over to party `r`. -/
  | xfer (p r : P) (s : S.Foot) (k : IChor S P α)
  /-- Party `p` emits the output `o` to the environment and continues with the reply of the
  environment. -/
  | io (p : P) (o : α) (k : ℕ → IChor S P α)

variable {S : InstrSig T} {P α : Type}

/-- The centralised run of a choreography in one activation. An external output is skipped
with the reply `0`; the activations of a choreography with external outputs are
`IChor.act`. -/
def IChor.run : IChor S P α → T α
  | .ret a => pure a
  | .op _ s a k => S.place s a >>= fun n => (k n).run
  | .tell _ _ v k => (k v).run
  | .xfer _ _ _ k => k.run
  | .io _ _ k => (k 0).run

variable (S P α) in
/-- The state of the centralised system after an activation: the run has ended, or party `p`
waits for the reply of the environment with the continuation `k`. -/
abbrev IChor.Wait : Type := Option (P × (ℕ → IChor S P α))

/-- **An activation of the centralised system**: the run up to the next output, with the
output and the waiting continuation. The activation on the reply `n` at the waiting
continuation `some (p, k)` is `(k n).act`. -/
def IChor.act : IChor S P α → T (α × IChor.Wait S P α)
  | .ret a => pure (a, none)
  | .op _ s a k => S.place s a >>= fun n => (k n).act
  | .tell _ _ v k => (k v).act
  | .xfer _ _ _ k => k.act
  | .io p o k => pure (o, some (p, k))

/-- The choreography has no external output on its run. -/
inductive IChor.IOFree : IChor S P α → Prop
  /-- The end of the run. -/
  | ret (a : α) : IChor.IOFree (.ret a)
  /-- An action. -/
  | op (p : P) (s : S.Foot) (a : S.Act s) (k : ℕ → IChor S P α) :
      (∀ n, IChor.IOFree (k n)) → IChor.IOFree (.op p s a k)
  /-- A classical communication. -/
  | tell (p r : P) (v : ℕ) (k : ℕ → IChor S P α) :
      IChor.IOFree (k v) → IChor.IOFree (.tell p r v k)
  /-- A handover. -/
  | xfer (p r : P) (s : S.Foot) (k : IChor S P α) : IChor.IOFree k → IChor.IOFree (.xfer p r s k)

/-- The activation of a choreography without external output is its centralised run, after
which the run has ended. -/
theorem IChor.act_of_ioFree [LawfulMonad T] {c : IChor S P α} (hc : c.IOFree) :
    c.act = c.run >>= fun a => pure (a, none) := by
  induction hc with
  | ret a => simp [IChor.act, IChor.run]
  | op p s a k _ ih => simp [IChor.act, IChor.run, ih]
  | tell p r v k _ ih => simpa [IChor.act, IChor.run] using ih
  | xfer p r s k _ ih => simpa [IChor.act, IChor.run] using ih

/-- `c.Sub d`: the choreography `d` is a continuation of `c` on some run, at any outcomes of
the actions and any replies of the environment. -/
inductive IChor.Sub : IChor S P α → IChor S P α → Prop
  /-- A choreography is a continuation of itself. -/
  | refl (c : IChor S P α) : IChor.Sub c c
  /-- A continuation after an action. -/
  | op (p : P) (s : S.Foot) (a : S.Act s) (k : ℕ → IChor S P α) (n : ℕ) (d : IChor S P α) :
      IChor.Sub (k n) d → IChor.Sub (.op p s a k) d
  /-- A continuation after a classical communication. -/
  | tell (p r : P) (v : ℕ) (k : ℕ → IChor S P α) (d : IChor S P α) :
      IChor.Sub (k v) d → IChor.Sub (.tell p r v k) d
  /-- A continuation after a handover. -/
  | xfer (p r : P) (s : S.Foot) (k d : IChor S P α) :
      IChor.Sub k d → IChor.Sub (.xfer p r s k) d
  /-- A continuation after a reply of the environment. -/
  | io (p : P) (o : α) (k : ℕ → IChor S P α) (n : ℕ) (d : IChor S P α) :
      IChor.Sub (k n) d → IChor.Sub (.io p o k) d

/-- Adjacent actions on disjoint footprints commute in the centralised run. -/
theorem IChor.run_op_swap [LawfulMonad T] (p q : P) (s t : S.Foot) (a : S.Act s) (b : S.Act t)
    (h : S.Disj s t) (k : ℕ → ℕ → IChor S P α) :
    (IChor.op p s a fun n => .op q t b fun m => k n m).run =
      (IChor.op q t b fun m => .op p s a fun n => k n m).run := by
  simpa only [IChor.run] using S.place_comm_bind s t a b h fun n m => (k n m).run

/-! ## Ownership -/

/-- An ownership discipline on the footprints of `S`: states of ownership, the footprints a
party owns, the handover of a footprint, and disjointness of what distinct parties own. -/
structure OwnDisc (S : InstrSig T) (P : Type) where
  /-- States of ownership. -/
  St : Type
  /-- Party `p` owns the footprint `s` in the state `st`. -/
  owns : St → P → S.Foot → Prop
  /-- The state after the footprint `s` is handed to `r`. -/
  move : St → P → S.Foot → St
  /-- Footprints owned by distinct parties are disjoint. -/
  disj : ∀ (st : St) (p q : P) (s t : S.Foot), p ≠ q → owns st p s → owns st q t → S.Disj s t

/-- The choreography is well owned from the state `st`: each action is on a footprint its
party owns, and a handover is of a footprint the sender owns. -/
inductive Owned (D : OwnDisc S P) : D.St → IChor S P α → Prop
  /-- The end of the run. -/
  | ret (st : D.St) (a : α) : Owned D st (.ret a)
  /-- An action on an owned footprint. -/
  | op (st : D.St) (p : P) (s : S.Foot) (a : S.Act s) (k : ℕ → IChor S P α) :
      D.owns st p s → (∀ n, Owned D st (k n)) → Owned D st (.op p s a k)
  /-- A classical communication. -/
  | tell (st : D.St) (p r : P) (v : ℕ) (k : ℕ → IChor S P α) :
      (∀ n, Owned D st (k n)) → Owned D st (.tell p r v k)
  /-- A handover of an owned footprint. -/
  | xfer (st : D.St) (p r : P) (s : S.Foot) (k : IChor S P α) :
      D.owns st p s → Owned D (D.move st r s) k → Owned D st (.xfer p r s k)
  /-- An external output. -/
  | io (st : D.St) (p : P) (o : α) (k : ℕ → IChor S P α) :
      (∀ n, Owned D st (k n)) → Owned D st (.io p o k)

/-! ## Endpoint projection -/

variable (S) in
/-- The payload of a message between parties: the control token, a value, or the handover of
a footprint. -/
inductive IPay : Type where
  /-- The control token. -/
  | tok
  /-- A classical value. -/
  | val (n : ℕ)
  /-- The handover of the footprint `s`. -/
  | res (s : S.Foot)

/-- The value carried by a payload, `0` for a token or a handover. -/
def IPay.valOf : IPay S → ℕ
  | .val n => n
  | _ => 0

variable (S P α) in
/-- The party programs of a projection. -/
abbrev IProg : Type := ProgE (T ℕ) (IPay S) (α ⊕ (P × IPay S)) Unit

variable [DecidableEq P]

/-- The passing of control from `c` to `d`, at party `p`, before the continuation `k`. -/
def passTok (p c d : P) (k : IProg S P α) : IProg S P α :=
  if c = d then k
  else if p = c then .send (.inr (d, .tok)) k
  else if p = d then .recv fun _ => k
  else k

/-- **Endpoint projection** at party `p` with controller `c`. A party that does not learn an
outcome continues with the projection at the outcome `0`. -/
def proj (p : P) : IChor S P α → P → IProg S P α
  | .ret a, c => if p = c then .send (.inl a) (.ret ()) else .ret ()
  | .op q s a k, c => passTok p c q
      (if p = q then .opN (S.place s a) fun n => proj p (k n) q else proj p (k 0) q)
  | .tell q r v k, c => passTok p c q
      (if p = q then
        .send (.inr (r, .val v))
          (if p = r then .recv fun pay => proj p (k pay.valOf) r else proj p (k v) r)
      else if p = r then .recv fun pay => proj p (k pay.valOf) r
      else proj p (k 0) r)
  | .xfer q r s k, c => passTok p c q
      (if p = q then
        .send (.inr (r, .res s)) (if p = r then .recv fun _ => proj p k r else proj p k r)
      else if p = r then .recv fun _ => proj p k r
      else proj p k r)
  | .io q o k, c => passTok p c q
      (if p = q then .send (.inl o) (.recv fun pay => proj p (k pay.valOf) q)
      else proj p (k 0) q)

/-- **Knowledge of choice.** The projection at a party that does not learn an outcome or a
told value does not depend on it. The projections are compared with the party in control
after the step: the actor of an action, the receiver of a communication. -/
inductive IChor.Known : IChor S P α → Prop
  /-- The end of the run. -/
  | ret (a : α) : IChor.Known (.ret a)
  /-- The outcome of an action is known to its party only. -/
  | op (p : P) (s : S.Foot) (a : S.Act s) (k : ℕ → IChor S P α) :
      (∀ n, IChor.Known (k n)) →
      (∀ q, q ≠ p → ∀ n, proj q (k n) p = proj q (k 0) p) → IChor.Known (.op p s a k)
  /-- A told value is known to its sender and its receiver only. -/
  | tell (p r : P) (v : ℕ) (k : ℕ → IChor S P α) :
      IChor.Known (k v) →
      (∀ q, q ≠ p → q ≠ r → proj q (k v) r = proj q (k 0) r) → IChor.Known (.tell p r v k)
  /-- A handover. -/
  | xfer (p r : P) (s : S.Foot) (k : IChor S P α) : IChor.Known k → IChor.Known (.xfer p r s k)
  /-- The reply of the environment is known to the party that emitted the output only. -/
  | io (p : P) (o : α) (k : ℕ → IChor S P α) :
      (∀ n, IChor.Known (k n)) →
      (∀ q, q ≠ p → ∀ n, proj q (k n) p = proj q (k 0) p) → IChor.Known (.io p o k)

/-- Knowledge of choice passes to the continuations. -/
theorem IChor.Known.sub {c d : IChor S P α} (hc : c.Known) (h : c.Sub d) : d.Known := by
  induction h with
  | refl c => exact hc
  | op p s a k n d _ ih => cases hc with | op _ _ _ _ hk _ => exact ih (hk n)
  | tell p r v k d _ ih => cases hc with | tell _ _ _ _ hk _ => exact ih hk
  | xfer p r s k d _ ih => cases hc with | xfer _ _ _ _ hk => exact ih hk
  | io p o k n d _ ih => cases hc with | io _ _ _ hk _ => exact ih (hk n)

/-- An action whose outcome determines the result satisfies knowledge of choice: the parties
other than the actor return without emitting, whatever the outcome. -/
theorem IChor.known_op_ret (p : P) (s : S.Foot) (a : S.Act s) (f : ℕ → α) :
    (IChor.op p s a fun n => .ret (f n) : IChor S P α).Known :=
  .op p s a _ (fun n => .ret (f n)) fun q hq n => by simp [proj, hq]

/-! ## The network of the projected parties -/

variable [LawfulMonad T] [OmegaMonad T]

variable (T) in
/-- The handler of the party language at the instrument monad: an operation is run as it is. -/
def instrHandler : CatCrypt.Crypto.Party.Handler (T ℕ) T where
  pure a := pure a
  bind c f := c >>= f
  fail := OmegaMonad.fail
  run q := q

/-- The routing of the network: the start event goes to `p₀` as the token. -/
def route (p₀ : P) : Unit ⊕ (P × IPay S) → P × IPay S :=
  Sum.elim (fun _ => (p₀, .tok)) id

/-- The open network of the parties as a stateful handler, with the external events `X`
routed by `rt`: an event activates the party it is routed to. -/
def netR {X : Type} (rt : X → P × IPay S) :
    X ⊕ (P × IPay S) → StateT (P → IProg S P α) T (α ⊕ (P × IPay S)) :=
  fun g t => ProgE.act (instrHandler T) (t (Sum.elim rt id g).1) (Sum.elim rt id g).2 >>= fun x =>
    pure (x.2, Function.update t (Sum.elim rt id g).1 x.1)

/-- The open network of the parties whose only external event is the start, routed to `p₀`
as the token. -/
def netH (p₀ : P) :
    Unit ⊕ (P × IPay S) → StateT (P → IProg S P α) T (α ⊕ (P × IPay S)) :=
  netR fun _ => (p₀, .tok)

/-- **The network of the projected parties**: the open network wired by the unbounded
loopback of stateful handlers along the messages between parties. -/
def projNetH (p₀ : P) : Unit → StateT (P → IProg S P α) T α :=
  loopbackH (netH p₀)

/-- The initial program of party `p`: `p₀` first waits for the start event. -/
def initProg (c : IChor S P α) (p₀ p : P) : IProg S P α :=
  if p = p₀ then .recv fun _ => proj p c p₀ else proj p c p₀

/-- The emit phase of an active program, with the residual program and the output. -/
def emitRun (k : IProg S P α) : T (IProg S P α × (α ⊕ (P × IPay S))) :=
  ProgE.emitK (instrHandler T) (fun o q => pure (q, o)) (fun _ => OmegaMonad.fail) k

/-- The continuation of the network `netR rt` after an activation of party `c` in the
configuration `t`: an output ends the activation, a message is delivered. -/
def resumeR {X : Type} (rt : X → P × IPay S) (t : P → IProg S P α) (c : P)
    (ko : IProg S P α × (α ⊕ (P × IPay S))) : T (α × (P → IProg S P α)) :=
  Sum.elim (fun a => pure (a, Function.update t c ko.1))
    (fun x => (fbRunH (netR rt) (.inr x)).run (Function.update t c ko.1)) ko.2

/-- The continuation of the network after an activation of party `c` in the configuration
`t`: a result ends the activation, a message is delivered. -/
def resume (p₀ : P) (t : P → IProg S P α) (c : P)
    (ko : IProg S P α × (α ⊕ (P × IPay S))) : T (α × (P → IProg S P α)) :=
  resumeR (fun _ : Unit => (p₀, .tok)) t c ko

omit [DecidableEq P] [LawfulMonad T] in
/-- Unfolding lemma of `emitRun` at a send. -/
theorem emitRun_send (o : α ⊕ (P × IPay S)) (k : IProg S P α) :
    emitRun (.send o k) = pure (k, o) := rfl

omit [DecidableEq P] [LawfulMonad T] in
/-- Unfolding lemma of `emitRun` at an operation. -/
theorem emitRun_opN (q : T ℕ) (k : ℕ → IProg S P α) :
    emitRun (.opN q k) = q >>= fun n => emitRun (k n) := rfl

omit [DecidableEq P] [LawfulMonad T] in
/-- Unfolding lemma of `ProgE.act` at a receive: an activation of a waiting program is the
emit phase of its continuation. -/
theorem act_recv (k : IPay S → IProg S P α) (pay : IPay S) :
    ProgE.act (instrHandler T) (.recv k) pay = emitRun (k pay) := rfl

/-- **Delivery of an event in the network** `netR rt`: the party the event is routed to is
activated, and the network continues from its output. -/
theorem fbRunH_netR_run {X : Type} (rt : X → P × IPay S) (g : X ⊕ (P × IPay S))
    (t : P → IProg S P α) :
    (fbRunH (netR rt) g).run t =
      ProgE.act (instrHandler T) (t (Sum.elim rt id g).1) (Sum.elim rt id g).2 >>=
        resumeR rt t (Sum.elim rt id g).1 := by
  rw [fbRunH_unfold, StateT.run_bind]
  change (ProgE.act (instrHandler T) (t (Sum.elim rt id g).1) (Sum.elim rt id g).2 >>= fun x =>
    pure (x.2, Function.update t (Sum.elim rt id g).1 x.1)) >>= _ = _
  rw [bind_assoc]
  congr 1
  funext x
  rcases x with ⟨q, a | m⟩ <;> simp [resumeR]

/-- **Delivery of an event in the network**: the party the event is routed to is activated,
and the network continues from its output. -/
theorem fbRunH_netH_run (p₀ : P) (g : Unit ⊕ (P × IPay S)) (t : P → IProg S P α) :
    (fbRunH (netH p₀) g).run t =
      ProgE.act (instrHandler T) (t (route p₀ g).1) (route p₀ g).2 >>=
        resume p₀ t (route p₀ g).1 :=
  fbRunH_netR_run (fun _ : Unit => (p₀, .tok)) g t

omit [LawfulMonad T] [OmegaMonad T] in
/-- Passing control to the party that holds it is no step. -/
theorem passTok_self (p c : P) (k : IProg S P α) : passTok p c c k = k := by
  simp [passTok]

omit [LawfulMonad T] [OmegaMonad T] in
/-- The projection of an action with any controller is the passing of control to its party
before the projection with that party in control. -/
theorem proj_op_ctl (p c q : P) (s : S.Foot) (a : S.Act s) (k : ℕ → IChor S P α) :
    proj p (.op q s a k) c = passTok p c q (proj p (.op q s a k) q) := by
  simp [proj, passTok_self]

omit [LawfulMonad T] [OmegaMonad T] in
/-- The projection of a communication with any controller is the passing of control to its
sender before the projection with the sender in control. -/
theorem proj_tell_ctl (p c q r : P) (v : ℕ) (k : ℕ → IChor S P α) :
    proj p (.tell q r v k) c = passTok p c q (proj p (.tell q r v k) q) := by
  simp [proj, passTok_self]

omit [LawfulMonad T] [OmegaMonad T] in
/-- The projection of a handover with any controller is the passing of control to its sender
before the projection with the sender in control. -/
theorem proj_xfer_ctl (p c q r : P) (s : S.Foot) (k : IChor S P α) :
    proj p (.xfer q r s k) c = passTok p c q (proj p (.xfer q r s k) q) := by
  simp [proj, passTok_self]

omit [LawfulMonad T] [OmegaMonad T] in
/-- The projection of an external output with any controller is the passing of control to its
party before the projection with that party in control. -/
theorem proj_io_ctl (p c q : P) (o : α) (k : ℕ → IChor S P α) :
    proj p (.io q o k) c = passTok p c q (proj p (.io q o k) q) := by
  simp [proj, passTok_self]

/-- **Passing of control** in the network `netR rt`. If the projections of `c` pass control
to the party `q`, and the network started at `q` in control has the result `R`, then so has
the network started at any controller. -/
theorem emitRun_of_actorR {X : Type} (rt : X → P × IPay S) (c : IChor S P α) (q : P)
    (hproj : ∀ p ctl, proj p c ctl = passTok p ctl q (proj p c q))
    (R : T (α × (P → IProg S P α)))
    (hact : ∀ t : P → IProg S P α, (∀ p, p ≠ q → t p = proj p c q) →
      emitRun (proj q c q) >>= resumeR rt t q = R)
    (ctl : P) (t : P → IProg S P α) (ht : ∀ p, p ≠ ctl → t p = proj p c ctl) :
    emitRun (proj ctl c ctl) >>= resumeR rt t ctl = R := by
  by_cases hq : ctl = q
  · subst hq
    exact hact t ht
  · have h1 : proj ctl c ctl = .send (.inr (q, .tok)) (proj ctl c q) := by
      rw [hproj ctl ctl]; simp [passTok, hq]
    have h2 : Function.update t ctl (proj ctl c q) q = .recv fun _ => proj q c q := by
      rw [Function.update_of_ne (Ne.symm hq), ht q (Ne.symm hq), hproj q ctl]
      simp [passTok, hq, Ne.symm hq]
    rw [h1, emitRun_send, pure_bind]
    change (fbRunH (netR rt) (.inr (q, .tok))).run (Function.update t ctl (proj ctl c q)) = R
    rw [fbRunH_netR_run]
    change ProgE.act (instrHandler T) (Function.update t ctl (proj ctl c q) q) .tok >>=
      resumeR rt (Function.update t ctl (proj ctl c q)) q = R
    rw [h2, act_recv]
    refine hact _ fun p hp => ?_
    by_cases hpc : p = ctl
    · subst hpc; simp
    · rw [Function.update_of_ne hpc, ht p hpc, hproj p ctl]
      simp [passTok, hpc, hp, hq]

/-- **Passing of control.** If the projections of `c` pass control to the party `q`, and the
network started at `q` in control has the result `R`, then so has the network started at any
controller. -/
theorem emitRun_of_actor (p₀ : P) (c : IChor S P α) (q : P)
    (hproj : ∀ p ctl, proj p c ctl = passTok p ctl q (proj p c q))
    (R : T (α × (P → IProg S P α)))
    (hact : ∀ t : P → IProg S P α, (∀ p, p ≠ q → t p = proj p c q) →
      emitRun (proj q c q) >>= resume p₀ t q = R)
    (ctl : P) (t : P → IProg S P α) (ht : ∀ p, p ≠ ctl → t p = proj p c ctl) :
    emitRun (proj ctl c ctl) >>= resume p₀ t ctl = R :=
  emitRun_of_actorR (fun _ : Unit => (p₀, .tok)) c q hproj R hact ctl t ht

omit [LawfulMonad T] [OmegaMonad T] in
/-- The configuration of the parties at a waiting continuation: every party has returned
when the run has ended; otherwise the waiting party waits for the reply and the other
parties run their projections of the continuation. -/
def waitCfg : IChor.Wait S P α → P → IProg S P α
  | none, _ => .ret ()
  | some (p, k), q =>
    if q = p then .recv fun pay => proj q (k pay.valOf) p else proj q (k 0) p

omit [LawfulMonad T] [OmegaMonad T] in
/-- Unfolding lemma of `waitCfg` at the end of the run. -/
theorem waitCfg_none : waitCfg (none : IChor.Wait S P α) = fun _ => ProgE.ret () := rfl

/-- **The projection lemma for an activation.** In a configuration whose parties other than
the controller `ctl` run the projections of `c`, the emit phase of the projection at `ctl`
followed by the network is the activation of the centralised system, and the parties are left
in the configuration of its waiting continuation. -/
theorem emitRun_proj_act {X : Type} (rt : X → P × IPay S) (c : IChor S P α) (hc : c.Known)
    (ctl : P) (t : P → IProg S P α) (ht : ∀ p, p ≠ ctl → t p = proj p c ctl) :
    emitRun (proj ctl c ctl) >>= resumeR rt t ctl =
      c.act >>= fun x => pure (x.1, waitCfg x.2) := by
  induction hc generalizing ctl t with
  | ret a =>
    have hfin : Function.update t ctl (.ret ()) = waitCfg none := by
      funext p
      by_cases hp : p = ctl
      · subst hp; simp [waitCfg]
      · rw [Function.update_of_ne hp, ht p hp]; simp [proj, hp, waitCfg]
    simp [proj, IChor.act, emitRun_send, resumeR, hfin]
  | op q s a k _ hinv ih =>
    refine emitRun_of_actorR rt _ q (fun p c => proj_op_ctl p c q s a k) _ (fun t ht => ?_)
      ctl t ht
    have h1 : proj q (.op q s a k) q = .opN (S.place s a) fun n => proj q (k n) q := by
      simp [proj, passTok_self]
    rw [h1, emitRun_opN, bind_assoc]
    simp only [IChor.act, bind_assoc]
    congr 1
    funext n
    refine ih n q t fun p hp => ?_
    rw [ht p hp, hinv p hp n]
    simp [proj, passTok_self, hp]
  | tell q r v k _ hinv ih =>
    refine emitRun_of_actorR rt _ q (fun p c => proj_tell_ctl p c q r v k) _ (fun t ht => ?_)
      ctl t ht
    set k' : IProg S P α := if q = r then .recv fun pay => proj q (k pay.valOf) r
      else proj q (k v) r with hk'
    have h1 : proj q (.tell q r v k) q = .send (.inr (r, .val v)) k' := by
      simp [proj, passTok_self, hk']
    have h2 : Function.update t q k' r = .recv fun pay => proj r (k pay.valOf) r := by
      by_cases hqr : q = r
      · subst hqr; simp [hk']
      · rw [Function.update_of_ne (Ne.symm hqr), ht r (Ne.symm hqr)]
        simp [proj, passTok_self, Ne.symm hqr]
    rw [h1, emitRun_send, pure_bind]
    change (fbRunH (netR rt) (.inr (r, .val v))).run (Function.update t q k') = _
    rw [fbRunH_netR_run]
    change ProgE.act (instrHandler T) (Function.update t q k' r) (.val v) >>=
      resumeR rt (Function.update t q k') r = _
    rw [h2, act_recv]
    refine ih r (Function.update t q k') fun p hp => ?_
    by_cases hpq : p = q
    · subst hpq; simp [hk', hp]
    · rw [Function.update_of_ne hpq, ht p hpq, hinv p hpq hp]
      simp [proj, passTok_self, hpq, hp]
  | xfer q r s k _ ih =>
    refine emitRun_of_actorR rt _ q (fun p c => proj_xfer_ctl p c q r s k) _ (fun t ht => ?_)
      ctl t ht
    set k' : IProg S P α := if q = r then .recv fun _ => proj q k r else proj q k r with hk'
    have h1 : proj q (.xfer q r s k) q = .send (.inr (r, .res s)) k' := by
      simp [proj, passTok_self, hk']
    have h2 : Function.update t q k' r = .recv fun _ => proj r k r := by
      by_cases hqr : q = r
      · subst hqr; simp [hk']
      · rw [Function.update_of_ne (Ne.symm hqr), ht r (Ne.symm hqr)]
        simp [proj, passTok_self, Ne.symm hqr]
    rw [h1, emitRun_send, pure_bind]
    change (fbRunH (netR rt) (.inr (r, .res s))).run (Function.update t q k') = _
    rw [fbRunH_netR_run]
    change ProgE.act (instrHandler T) (Function.update t q k' r) (.res s) >>=
      resumeR rt (Function.update t q k') r = _
    rw [h2, act_recv]
    refine ih r (Function.update t q k') fun p hp => ?_
    by_cases hpq : p = q
    · subst hpq; simp [hk', hp]
    · rw [Function.update_of_ne hpq, ht p hpq]
      simp [proj, passTok_self, hpq, hp]
  | io q o k _ _ _ =>
    refine emitRun_of_actorR rt _ q (fun p c => proj_io_ctl p c q o k) _ (fun t ht => ?_)
      ctl t ht
    have h1 : proj q (.io q o k) q =
        .send (.inl o) (.recv fun pay => proj q (k pay.valOf) q) := by
      simp [proj, passTok_self]
    have hfin : Function.update t q (.recv fun pay => proj q (k pay.valOf) q) =
        waitCfg (some (q, k)) := by
      funext p
      by_cases hp : p = q
      · subst hp; simp [waitCfg]
      · rw [Function.update_of_ne hp, ht p hp]; simp [waitCfg, proj, passTok_self, hp]
    simp [h1, IChor.act, emitRun_send, resumeR, hfin]

/-- **The projection lemma, parametric.** For a choreography without external output, in a
configuration whose parties other than the controller `ctl` run the projections of `c`, the
emit phase of the projection at `ctl` followed by the network is the centralised run. -/
theorem emitRun_proj (p₀ : P) (c : IChor S P α) (hc : c.Known) (hio : c.IOFree) (ctl : P)
    (t : P → IProg S P α) (ht : ∀ p, p ≠ ctl → t p = proj p c ctl) :
    emitRun (proj ctl c ctl) >>= resume p₀ t ctl =
      c.run >>= fun a => pure (a, fun _ => ProgE.ret ()) := by
  have h := emitRun_proj_act (fun _ : Unit => (p₀, .tok)) c hc ctl t ht
  rw [IChor.act_of_ioFree hio] at h
  change emitRun (proj ctl c ctl) >>= resumeR (fun _ : Unit => (p₀, .tok)) t ctl = _
  simpa [waitCfg_none] using h

/-- **The projection theorem, parametric.** For a choreography without external output, the
first activation of the network of the projected parties is the centralised run, after which
every party has returned. -/
theorem projNetH_run (c : IChor S P α) (hc : c.Known) (hio : c.IOFree) (p₀ : P) :
    (projNetH p₀ ()).run (initProg c p₀) =
      c.run >>= fun a => pure (a, fun _ => ProgE.ret ()) := by
  have h0 : initProg c p₀ p₀ = .recv fun _ => proj p₀ c p₀ := by
    simp [initProg]
  change (fbRunH (netH p₀) (.inl ())).run (initProg c p₀) = _
  rw [fbRunH_netH_run]
  change ProgE.act (instrHandler T) (initProg c p₀ p₀) .tok >>=
    resume p₀ (initProg c p₀) p₀ = _
  rw [h0, act_recv]
  exact emitRun_proj p₀ c hc hio p₀ _ fun p hp => by simp [initProg, hp]

/-! ## External input and output -/

/-- The routing of the external events of the network with input and output: the start goes
to `p₀` as the token, and a reply `(p, n)` of the environment goes to `p` as the value `n`. -/
def ioRoute (p₀ : P) : Unit ⊕ (P × ℕ) → P × IPay S :=
  Sum.elim (fun _ => (p₀, .tok)) fun x => (x.1, .val x.2)

/-- **The network of the projected parties with input and output**: the open network wired
by the unbounded loopback along the messages between parties. Its external events are the
start and the replies of the environment, and each activation ends with an output. -/
def projNetIO (p₀ : P) : Unit ⊕ (P × ℕ) → StateT (P → IProg S P α) T α :=
  loopbackH (netR (ioRoute p₀))

/-- **The projection theorem, first activation.** The activation of the network of the
projected parties on the start event is the first activation of the centralised system, and
it leaves the parties in the configuration of the waiting continuation. -/
theorem projNetIO_start (c : IChor S P α) (hc : c.Known) (p₀ : P) :
    (projNetIO p₀ (.inl ())).run (initProg c p₀) =
      c.act >>= fun x => pure (x.1, waitCfg x.2) := by
  have h0 : initProg c p₀ p₀ = .recv fun _ => proj p₀ c p₀ := by
    simp [initProg]
  change (fbRunH (netR (ioRoute p₀)) (.inl (.inl ()))).run (initProg c p₀) = _
  rw [fbRunH_netR_run]
  change ProgE.act (instrHandler T) (initProg c p₀ p₀) .tok >>=
    resumeR (ioRoute p₀) (initProg c p₀) p₀ = _
  rw [h0, act_recv]
  exact emitRun_proj_act _ c hc p₀ _ fun p hp => by simp [initProg, hp]

/-- **The projection theorem, activation on a reply.** In the configuration of the
continuation `k` waiting at party `p`, the activation of the network on the reply `n` to `p`
is the activation `(k n).act` of the centralised system, and it leaves the parties in the
configuration of the next waiting continuation. -/
theorem projNetIO_reply (p₀ p : P) (k : ℕ → IChor S P α) (hk : ∀ n, (k n).Known)
    (hinv : ∀ q, q ≠ p → ∀ n, proj q (k n) p = proj q (k 0) p) (n : ℕ) :
    (projNetIO p₀ (.inr (p, n))).run (waitCfg (some (p, k))) =
      (k n).act >>= fun x => pure (x.1, waitCfg x.2) := by
  have h0 : waitCfg (some (p, k)) p = .recv fun pay => proj p (k pay.valOf) p := by
    simp [waitCfg]
  change (fbRunH (netR (ioRoute p₀)) (.inl (.inr (p, n)))).run (waitCfg (some (p, k))) = _
  rw [fbRunH_netR_run]
  change ProgE.act (instrHandler T) (waitCfg (some (p, k)) p) (.val n) >>=
    resumeR (ioRoute p₀) (waitCfg (some (p, k))) p = _
  rw [h0, act_recv]
  exact emitRun_proj_act _ (k n) (hk n) p _ fun q hq => by simp [waitCfg, hq, hinv q hq n]

/-- **The projection theorem, every activation.** At every external output `io p o k` on a
run of a choreography with knowledge of choice, the activation of the network on the reply
`n` to `p` is the activation `(k n).act` of the centralised system. -/
theorem projNetIO_reply_of_sub (c : IChor S P α) (hc : c.Known) (p₀ p : P) (o : α)
    (k : ℕ → IChor S P α) (h : c.Sub (.io p o k)) (n : ℕ) :
    (projNetIO p₀ (.inr (p, n))).run (waitCfg (some (p, k))) =
      (k n).act >>= fun x => pure (x.1, waitCfg x.2) := by
  cases hc.sub h with
  | io _ _ _ hk hinv => exact projNetIO_reply p₀ p k hk hinv n

/-! ## A choreography with one input and one output -/

variable (S) in
/-- The continuation of `ioEcho` at the input `n`: party `true` tells `n` to party `false`,
which outputs it. -/
def ioEchoK (n : ℕ) : IChor S Bool ℕ :=
  .tell true false n fun m => .ret m

variable (S) in
/-- Party `true` requests an input from the environment with the output `0`, and party
`false` outputs the input. -/
def ioEcho : IChor S Bool ℕ :=
  .io true 0 (ioEchoK S)

omit [LawfulMonad T] [OmegaMonad T] in
/-- `ioEcho` satisfies knowledge of choice. -/
theorem known_ioEcho : (ioEcho S).Known := by
  refine .io true 0 _ (fun n => .tell true false n _ (.ret n) fun q h1 h2 => ?_)
    fun q hq n => ?_
  · cases q <;> simp at h1 h2
  · cases q
    · simp [ioEchoK, proj, passTok]
    · exact absurd rfl hq

/-- The first activation of the network of `ioEcho` outputs the request `0` and leaves party
`true` waiting for the input. -/
theorem ioEcho_start :
    (projNetIO true (.inl ())).run (initProg (ioEcho S) true) =
      (pure (0, waitCfg (some (true, ioEchoK S))) : T (ℕ × (Bool → IProg S Bool ℕ))) := by
  rw [projNetIO_start _ known_ioEcho]
  simp [ioEcho, IChor.act]

/-- The activation of the network of `ioEcho` on the input `n` outputs `n`, after which
every party has returned. -/
theorem ioEcho_reply (n : ℕ) :
    (projNetIO true (.inr (true, n))).run (waitCfg (some (true, ioEchoK S))) =
      (pure (n, fun _ => ProgE.ret ()) : T (ℕ × (Bool → IProg S Bool ℕ))) := by
  rw [projNetIO_reply_of_sub _ known_ioEcho true true 0 (ioEchoK S) (.refl _) n]
  simp [ioEchoK, IChor.act, waitCfg_none]

end CatCrypt.Crypto.Choreography.Instr
