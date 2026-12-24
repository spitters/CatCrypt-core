/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.ChannelCapITree
public import CatCryptCore.Crypto.Choreography.Session.AsyncBlockConsistency

/-!
# Interactive Drop (Delivery) Edge and the Non-Closable Residual

The `drop` power of `ChannelCap` over the interactive `ITreeN` model. The network
adversary has a delivery edge: an `ITreeN` visible event carrying the message in
transit, whose response is a delivery decision — deliver the message or withhold
it. Unlike the `read` edge (closed by IND-CPA) and the `tamper` edge (closed by
EUF-CMA), the delivery edge has no cryptographic realization: availability is not
a cryptographic property, so no construction removes `drop`.

## Event signature and handler

* `DropDeliveryEventSig` — one visible event carrying the message in transit; its
  response is a `Bool` delivery flag (`true` deliver, `false` withhold).
* `dropHandler A` — the handler resolving the delivery event by running the
  delivery-schedule adversary `A` on the message to obtain its delivery flag.

## Channel

* `deliveryChannelITree` — emits the delivery event carrying the message; the
  receiver output is `some m` when the adversary delivers and `none` when it
  withholds. A plain definition with no security claim.
* `flattenAll_deliveryChannelITree` — resolving the event through `dropHandler`
  yields the schedule adversary post-composed with the delivery outcome.
* `deliveryOutcome_matches_netop` — the delivery outcome equals `NetOp.deliver` /
  `NetOp.drop` applied through `NetOp.deliverOutcome`.

## The non-closable residual

* `drop_not_closable_itree` — a `ChannelRealizationITree` whose named stronger
  channel is `insecure` / `auth` / `secure` keeps `drop = true`: no such
  realization lowers the delivery bit.
* `no_named_realization_lowers_drop` — between named levels there is no
  realization with `cap_strong.drop < cap_weak.drop`.

## Tie to the delivery-schedule adversary

* `asyncBuf_sent_head` — an in-flight (sent) block sits at the head of its
  `AsyncBlockConsistency` channel; the delivery decision governs exactly this
  message.
* `delivery_step_exists` — the in-flight message admits an `arecv` delivery step
  in the async schedule semantics; delivering is firing that step, dropping is
  the schedule leaving it unfired.

## References

* Canetti. *Universally Composable Security*. FOCS 2001.
* Honda, Yoshida, Carbone. *Multiparty Asynchronous Session Types*. POPL 2008.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.ChannelCapDropResidual

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open CatCrypt.Crypto.Choreography
open UCMonad.ITreeNUC UCMonad.StateTITreeN
open scoped ENNReal

attribute [local implicit_reducible] UCMonad.ITreeGNUC.ITreeGN

/-! ## Section 1: The delivery event signature and handler -/

/-- The event signature for message delivery: a single visible event carrying the
    message in transit, whose response is a `Bool` delivery flag (`true` = deliver,
    `false` = withhold). -/
@[implicit_reducible]
def DropDeliveryEventSig (Msg : Type) : EventSig where
  Event := Msg
  Resp := fun _ => Bool

/-- The handler resolving the delivery event by running the delivery-schedule
    adversary `A` on the message in transit to obtain its delivery flag. -/
noncomputable def dropHandler {Msg : Type} (A : Msg → SPComp Bool) :
    ∀ e : (DropDeliveryEventSig Msg).Event,
      SPComp ((DropDeliveryEventSig Msg).Resp e) :=
  fun m => A m

/-! ## Section 2: The interactive delivery channel -/

/-- The delivery channel over the interactive model: emit the delivery event
    carrying the message `m`, and output `some m` when the adversary delivers and
    `none` when it withholds. The receiver output reflects the adversary's
    delivery decision. -/
noncomputable def deliveryChannelITree (Msg : Type) :
    Msg → ITreeN 1 (DropDeliveryEventSig Msg) (Option Msg ⊕ Unit) :=
  fun m =>
    ITreeN.vis 0 m (fun deliver : Bool =>
      SPComp.pure (Sum.inl (if deliver then some m else none)))

/-- Resolving the delivery event through `dropHandler` yields the schedule
    adversary post-composed with the delivery outcome `some m` / `none`. -/
theorem flattenAll_deliveryChannelITree {Msg : Type} (A : Msg → SPComp Bool)
    (m : Msg) :
    ITreeN.flattenAll (dropHandler A) 1 (deliveryChannelITree Msg m)
      = SPComp.bind (A m) (fun deliver : Bool =>
          SPComp.pure (Sum.inl (if deliver then some m else none)
            : Option Msg ⊕ Unit)) := by
  simp only [deliveryChannelITree, ITreeN.flattenAll_succ, ITreeN.flattenAll_zero,
    ITreeN.flatten_zero, ITreeN.vis_def, dropHandler, SPComp.pure_bind]

/-- The receiver output of the delivery channel equals the outcome of the
    matching `NetOp` wire operation: `NetOp.deliver` when the flag is `true`,
    `NetOp.drop` when it is `false`. -/
theorem deliveryOutcome_matches_netop {Msg : Type} (m : Msg) (deliver : Bool) :
    (if deliver then some m else none)
      = NetOp.deliverOutcome m (if deliver then NetOp.deliver else NetOp.drop) := by
  cases deliver <;> rfl

/-! ## Section 3: The `drop` axis is not closable in the interactive model

The `read` axis is closed by the `auth → secure` realization and the `tamper`
axis by `insecure → auth`; the delivery axis is closed by neither. Every named
channel keeps `drop = true`, so no `ChannelRealizationITree` between named levels
lowers the delivery bit. -/

/-- A `ChannelRealizationITree` whose named stronger channel is `insecure` /
    `auth` / `secure` keeps `drop = true`: no such realization lowers the delivery
    bit. The delivery edge has no cryptographic realization. -/
theorem drop_not_closable_itree {E : EventSig} {cap_weak cap_strong : ChannelCap}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)}
    {n : Nat} {ε : ℝ≥0∞} {hon out leak view : Type}
    {real : hon → ITreeN n E (out ⊕ leak)}
    {strong : hon → ITreeN n E (out ⊕ view)}
    (hnamed : cap_strong = ChannelCap.insecure ∨ cap_strong = ChannelCap.auth
       ∨ cap_strong = ChannelCap.secure)
    (_h : ChannelRealizationITree cap_weak cap_strong handler n ε real strong) :
    cap_strong.drop = true :=
  named_realization_keeps_drop hnamed

/-- Between named levels there is no `ChannelRealizationITree` with
    `cap_strong.drop < cap_weak.drop`: both keep `drop = true`, so the delivery
    bit is never lowered. -/
theorem no_named_realization_lowers_drop {E : EventSig}
    {cap_weak cap_strong : ChannelCap}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)}
    {n : Nat} {ε : ℝ≥0∞} {hon out leak view : Type}
    {real : hon → ITreeN n E (out ⊕ leak)}
    {strong : hon → ITreeN n E (out ⊕ view)}
    (hweak : cap_weak = ChannelCap.insecure ∨ cap_weak = ChannelCap.auth
       ∨ cap_weak = ChannelCap.secure)
    (hstrong : cap_strong = ChannelCap.insecure ∨ cap_strong = ChannelCap.auth
       ∨ cap_strong = ChannelCap.secure)
    (_h : ChannelRealizationITree cap_weak cap_strong handler n ε real strong) :
    ¬ (cap_strong.drop < cap_weak.drop) := by
  rw [named_realization_keeps_drop hweak, named_realization_keeps_drop hstrong]
  exact lt_irrefl _

/-! ## Section 4: The delivery-schedule adversary of `AsyncBlockConsistency`

The delivery decision of `deliveryChannelITree` is the operational form of the
adversarial delivery schedule of `Choreography.Session.AsyncBlockConsistency`: an
in-flight (already-sent) message sits at the head of its per-pair FIFO channel
(`asyncBuf`), and the schedule may consume it with an `arecv` step (delivery) or
leave that step unfired (drop / delay). `AConsistent` guarantees progress is
*possible* but does not oblige the schedule to fire the `arecv`; declining it is
the delivery edge's withholding. -/

section Async

open CatCrypt.Crypto.Choreography.Session

universe u v
variable {P : Type u} {V : Type v} [DecidableEq P]

/-- An in-flight (already-sent) block sits at the head of its `asyncBuf` channel:
    the message the delivery decision governs is exactly the buffered head that an
    `arecv` step would consume. -/
theorem asyncBuf_sent_head (b : Block P V) (rest : List (Block P V × Bool)) :
    asyncBuf ((b, true) :: rest) b.s b.r
      = b.m :: asyncBuf rest b.s b.r := by
  simp [asyncBuf]

/-- The in-flight message admits an `arecv` delivery step in the async schedule
    semantics. Delivering (`deliver = true`) is firing that step; dropping
    (`deliver = false`) is the schedule leaving it unfired. -/
theorem delivery_step_exists (b : Block P V) (rest : List (Block P V × Bool)) :
    ∃ c', AStep (asyncConfigOf ((b, true) :: rest)) c' :=
  asyncConfigOf_cons_step b true rest

end Async

/-! ## Section 5: The three operational events and the three capability bits

The interactive model exposes one operational `ITreeN` event per capability bit:
`ReadCaptureEventSig` (`read`, closed by IND-CPA via `read_confidentiality_realization`),
`DropDeliveryEventSig` (`drop`, the non-closable residual above), and
`AuthInjEventSig` (`tamper`, closed by EUF-CMA via `signature_injection_realization`).
The `read` and `tamper` bits are lowered by a realization; the `drop` bit is kept
by every named realization. -/

end CatCrypt.Crypto.Choreography.ChannelCapDropResidual
