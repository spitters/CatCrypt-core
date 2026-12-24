/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Concurrent.Label
public import CatCryptCore.Crypto.Choreography.ChannelCap
public import CatCryptCore.Crypto.UCTransparentMulti

/-!
# Viaduct channel requirements

The channel layer of a mechanization of Acay, Gancher, Recto and Myers, "Secure Synthesis
of Distributed Cryptographic Applications" (CSF 2024). A value of label `l` sent between
hosts needs a channel whose adversary powers are covered by what the ideal functionality
already grants the attack: reading the value when `l` is public under the attack, and
choosing or dropping it when `l` is untrusted. The adversary may withhold every message by
not delivering it, since it schedules delivery; a drop removes the message from a channel
that carries later messages, so the receiver takes the next one in its place, and it needs
the tamper power. On the one-message channel a drop is a withholding, which the ideal
channel grants for every label (`chanSys_realizes_labChan_of`).

The channel is the one-message reactive system `chanSys c` over core
`UCTransparent.Sys`, indexed by a capability `c` of dev `Choreography.ChannelCap`. The
label-aware ideal channel `labChan A l` is the secure channel together with the two label
interfaces of the ideal functionality: a leak of the value when `l` is public under `A`,
and an adversarial replacement when `l` is untrusted under `A`. The simulator is a
`UCTransparent.Hybrid` wrapped around `labChan A l`; it translates wire operations into
`labChan` instructions and hides the leak when the capability grants no read.

## Main definitions

* `capReq A l` — the largest capability admissible for data of label `l` under the
  attack `A`: `⟨isPublicB A l, isUntrustedB A l, isUntrustedB A l⟩`.
* `ChanOut V` — outputs of a channel: nothing, an adversary observation, a delivery.
* `chanSys c` — the one-message channel with capability `c`; wire operations that `c`
  does not permit are rejected.
* `LabOp V`, `labChan A l` — the instructions of the label-aware ideal channel and the
  channel itself.
* `chanSim c` — the simulator, a hybrid protocol around `labChan A l`.

## Main results

* `capReq_mono` — `capReq` is antitone in the order that strengthens both secrecy and
  trust: data of a label `l₁` below `l₂` in both components may use any channel that is
  admissible for `l₂`. `capReq_read_of_flowsTo` and `capReq_tamper_of_flowsTo` give the
  two components along the information-flow order, where they move in opposite directions.
* `chanSys_realizes_labChan_of` — for every capability `c` whose read and tamper powers
  `capReq A l` grants, `chanSys c` realizes `labChan A l` with the simulator `chanSim c` at
  distance 0; `chanSys_realizes_labChan` is the case `c ≤ capReq A l`.
* `capReq_eq_insecure`, `capReq_eq_auth`, `capReq_eq_secure` — the insecure level, and the
  authenticated and secure levels without the drop power.
* `insecure_suffices_public_untrusted`, `auth_suffices_public_trusted`,
  `secure_realizes_labChan` — the insecure channel realizes the ideal channel of public
  untrusted data, the authenticated channel that of public trusted data, and the secure
  channel that of every label, all at distance 0.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.SecureSynthesis

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.Choreography CatCrypt.Crypto.UCTransparent
open scoped ENNReal

/-! ## Channel requirements of labels -/

section Req

variable {H : Type} [DecidableEq H]

/-- The largest channel capability admissible for data of label `l` under the attack `A`:
the adversary reads when `l` is public, and drops and tampers when `l` is untrusted. It may
withhold every message by not delivering it; it drops only when it may tamper. -/
def capReq (A : Attack H) (l : Label H) : ChannelCap :=
  ⟨Label.isPublicB A l, Label.isUntrustedB A l, Label.isUntrustedB A l⟩

/-- Along the flow order the read power of `capReq` decreases: if `l₁` flows to `l₂` and
`l₂` admits reading, so does `l₁`. -/
theorem capReq_read_of_flowsTo (A : Attack H) {l₁ l₂ : Label H} (h : l₁.flowsTo l₂)
    (hr : (capReq A l₂).read = true) : (capReq A l₁).read = true := by
  simp only [capReq, Label.isPublicB_iff] at hr ⊢
  exact Label.isPublic_of_flowsTo h hr

/-- Along the flow order the tamper power of `capReq` increases: if `l₁` flows to `l₂` and
`l₁` admits tampering, so does `l₂`. -/
theorem capReq_tamper_of_flowsTo (A : Attack H) {l₁ l₂ : Label H} (h : l₁.flowsTo l₂)
    (ht : (capReq A l₁).tamper = true) : (capReq A l₂).tamper = true := by
  simp only [capReq, Label.isUntrustedB_iff] at ht ⊢
  exact Label.isUntrusted_of_flowsTo h ht

/-- `capReq` is antitone in the order that strengthens secrecy and trust together: when `l₂`
is at least as secret (`l₁.conf.le l₂.conf`) and at least as trusted (`l₁.integ.le
l₂.integ`) as `l₁`, every capability admissible for `l₂` is admissible for `l₁`. -/
theorem capReq_mono (A : Attack H) {l₁ l₂ : Label H} (hc : l₁.conf.le l₂.conf)
    (hi : l₁.integ.le l₂.integ) : capReq A l₂ ≤ capReq A l₁ := by
  refine ⟨fun hr => ?_, fun hd => ?_, fun ht => ?_⟩
  · simp only [capReq, Label.isPublicB_iff] at hr ⊢
    exact hc _ hr
  · simp only [capReq, Label.isUntrustedB_iff] at hd ⊢
    exact hi _ hd
  · simp only [capReq, Label.isUntrustedB_iff] at ht ⊢
    exact hi _ ht

/-- Public untrusted data admits the insecure channel. -/
theorem capReq_eq_insecure (A : Attack H) (l : Label H) (hp : l.isPublic A)
    (hu : l.isUntrusted A) : capReq A l = ChannelCap.insecure := by
  simp [capReq, ChannelCap.insecure, (Label.isPublicB_iff A l).2 hp,
    (Label.isUntrustedB_iff A l).2 hu]

/-- Public trusted data admits the authenticated channel without the drop power. -/
theorem capReq_eq_auth (A : Attack H) (l : Label H) (hp : l.isPublic A)
    (hu : ¬ l.isUntrusted A) : capReq A l = { ChannelCap.auth with drop := false } := by
  simp [capReq, ChannelCap.auth, (Label.isPublicB_iff A l).2 hp,
    ← Label.isUntrustedB_iff A l] at hu ⊢
  exact hu

/-- Secret trusted data admits the secure channel without the drop power only. -/
theorem capReq_eq_secure (A : Attack H) (l : Label H) (hp : ¬ l.isPublic A)
    (hu : ¬ l.isUntrusted A) : capReq A l = { ChannelCap.secure with drop := false } := by
  simp [capReq, ChannelCap.secure, ← Label.isPublicB_iff A l,
    ← Label.isUntrustedB_iff A l] at hp hu ⊢
  exact ⟨hp, hu⟩

end Req

/-! ## The one-message channel -/

variable {V : Type}

/-- Outputs of a one-message channel: nothing, an observation of the adversary (`none` is
the leakage of a hidden value), or the receiver's delivery (`none` is a withheld
message). -/
inductive ChanOut (V : Type) where
  /-- No output. -/
  | idle
  /-- The adversary's observation of a sent value. -/
  | leak (o : Option V)
  /-- The receiver's delivery. -/
  | recv (o : Option V)

/-- Boolean form of `ChannelCap.permits`. -/
def permitsB (c : ChannelCap) : NetOp V → Bool
  | .deliver => true
  | .read => c.read
  | .drop => c.drop
  | .tamper _ => c.tamper

/-- The Boolean check `permitsB c op` returns `true` exactly when the channel capability `c`
permits the network operation `op`. -/
theorem permitsB_iff (c : ChannelCap) (op : NetOp V) : permitsB c op = true ↔ c.permits op := by
  cases op <;> simp [permitsB, ChannelCap.permits]

/-- One step of the channel with capability `c`, from the message in flight: the sender's
value is stored and observed by the adversary as `ChannelCap.wireLeak` does; a permitted wire
operation consumes the message and delivers `NetOp.deliverOutcome`; every other event is
rejected. -/
def chanStep (c : ChannelCap) : Option V → Event V (NetOp V) → Option V × ChanOut V
  | none, .inl v => (some v, .leak (bif c.read then some v else none))
  | some m, .inl _ => (some m, .idle)
  | none, .inr _ => (none, .idle)
  | some m, .inr op =>
    bif permitsB c op then (none, .recv (op.deliverOutcome m)) else (some m, .idle)

/-- The one-message channel with capability `c`. Honest events are sends, adversarial
events are wire operations. -/
noncomputable def chanSys (c : ChannelCap) : Sys (Option V) (Event V (NetOp V)) (ChanOut V) where
  init := none
  step s e := SPComp.pure (chanStep c s e)

/-! ## The label-aware ideal channel -/

/-- Adversary instructions to the ideal channel: none, deliver the value, withhold it, or
replace it. -/
inductive LabOp (V : Type) where
  /-- No instruction. -/
  | idle
  /-- Deliver the stored value. -/
  | deliver
  /-- Withhold the stored value. -/
  | withhold
  /-- Deliver `v` in place of the stored value. -/
  | replace (v : V)

section Ideal

variable {H : Type} [DecidableEq H]

/-- One step of the ideal channel for data of label `l` under the attack `A`: the sent value
is leaked when `l` is public; the adversary schedules delivery or withholding, and a
replacement is accepted only when `l` is untrusted. -/
def labStep (A : Attack H) (l : Label H) : Option V → Event V (LabOp V) → Option V × ChanOut V
  | none, .inl v => (some v, .leak (bif l.isPublicB A then some v else none))
  | some m, .inl _ => (some m, .idle)
  | none, .inr _ => (none, .idle)
  | some m, .inr .idle => (some m, .idle)
  | some m, .inr .deliver => (none, .recv (some m))
  | some _, .inr .withhold => (none, .recv none)
  | some m, .inr (.replace v) =>
    bif l.isUntrustedB A then (none, .recv (some v)) else (some m, .idle)

/-- The label-aware ideal channel for data of label `l` under the attack `A`. -/
noncomputable def labChan (A : Attack H) (l : Label H) :
    Sys (Option V) (Event V (LabOp V)) (ChanOut V) where
  init := none
  step s e := SPComp.pure (labStep A l s e)

end Ideal

/-! ## The simulator -/

/-- The simulator's translation of a wire operation: a permitted operation becomes the
`labChan` instruction with the same effect, any other operation the empty instruction. -/
def simOp (c : ChannelCap) (op : NetOp V) : LabOp V :=
  bif permitsB c op then
    match op with
    | .deliver => .deliver
    | .read => .deliver
    | .drop => .withhold
    | .tamper v => .replace v
  else .idle

/-- The simulator's translation of an output of `labChan`: a leak is hidden unless the
capability grants reading; other outputs pass unchanged. -/
def simOut (c : ChannelCap) : ChanOut V → ChanOut V
  | .leak o => .leak (bif c.read then o else none)
  | o => o

/-- The simulator for the channel with capability `c`, a stateless hybrid protocol around
the ideal channel. -/
noncomputable def chanSim (c : ChannelCap) :
    Hybrid Unit (Event V (NetOp V)) (ChanOut V) (Event V (LabOp V)) (ChanOut V) where
  init := ()
  pre _ e := SPComp.pure ((), Sum.map id (simOp c) e)
  post _ o := SPComp.pure ((), simOut c o)
  pre_noFail _ _ := SPComp.pure_noFail _
  post_noFail _ _ := SPComp.pure_noFail _

/-! ## Realization -/

section Real

variable {H : Type} [DecidableEq H]

/-- When `capReq A l` grants the read and tamper powers of `c`, one step of the channel is the
simulator's translation of one step of the ideal channel. -/
theorem chanStep_eq_sim (A : Attack H) (l : Label H) (c : ChannelCap)
    (hr : c.read = true → (capReq A l).read = true)
    (ht : c.tamper = true → (capReq A l).tamper = true)
    (t : Option V) (e : Event V (NetOp V)) :
    chanStep c t e =
      ((labStep A l t (Sum.map id (simOp c) e)).1,
        simOut c (labStep A l t (Sum.map id (simOp c) e)).2) := by
  obtain ⟨r, d, tm⟩ := c
  simp only [capReq] at hr ht
  cases hp : Label.isPublicB A l <;> cases hu : Label.isUntrustedB A l <;>
    cases r <;> cases tm <;> cases d <;> rcases t with _ | m <;> rcases e with v | op <;>
    (try cases op) <;>
    simp_all [chanStep, labStep, simOp, simOut, permitsB, NetOp.deliverOutcome]

/-- For every capability `c` whose read and tamper powers `capReq A l` grants, the channel
`chanSys c` realizes the ideal channel `labChan A l` with the simulator `chanSim c` at
distance 0. The drop power of `c` is unconstrained: on the one-message channel a drop is a
withholding, which `labChan A l` grants for every label. -/
theorem chanSys_realizes_labChan_of (A : Attack H) (l : Label H) (c : ChannelCap)
    (hr : c.read = true → (capReq A l).read = true)
    (ht : c.tamper = true → (capReq A l).tamper = true) :
    Realizes (chanSys (V := V) c) ((chanSim c).withSub (labChan A l)) (fun _ _ => 0) := by
  refine realizes_zero_of_stepMap _ _ (fun t => ((), t)) rfl fun t e => ?_
  simp only [chanSys, labChan, chanSim, Hybrid.withSub, SPComp.map_pure, SPComp.pure_bind]
  rw [chanStep_eq_sim A l c hr ht]

/-- For every capability `c ≤ capReq A l`, the channel `chanSys c` realizes the ideal channel
`labChan A l` with the simulator `chanSim c` at distance 0. -/
theorem chanSys_realizes_labChan (A : Attack H) (l : Label H) (c : ChannelCap)
    (hc : c ≤ capReq A l) :
    Realizes (chanSys (V := V) c) ((chanSim c).withSub (labChan A l)) (fun _ _ => 0) :=
  chanSys_realizes_labChan_of A l c hc.1 hc.2.2

/-- The secure channel realizes the ideal channel of every label at distance 0. -/
theorem secure_realizes_labChan (A : Attack H) (l : Label H) :
    Realizes (chanSys (V := V) ChannelCap.secure)
      ((chanSim ChannelCap.secure).withSub (labChan A l)) (fun _ _ => 0) :=
  chanSys_realizes_labChan_of A l _ (by simp [ChannelCap.secure]) (by simp [ChannelCap.secure])

/-- The insecure channel realizes the ideal channel of public untrusted data at distance 0. -/
theorem insecure_suffices_public_untrusted (A : Attack H) (l : Label H) (hp : l.isPublic A)
    (hu : l.isUntrusted A) :
    Realizes (chanSys (V := V) ChannelCap.insecure)
      ((chanSim ChannelCap.insecure).withSub (labChan A l)) (fun _ _ => 0) :=
  chanSys_realizes_labChan A l _ (le_of_eq (capReq_eq_insecure A l hp hu).symm)

/-- The authenticated channel realizes the ideal channel of public trusted data at
distance 0. -/
theorem auth_suffices_public_trusted (A : Attack H) (l : Label H) (hp : l.isPublic A)
    (hu : ¬ l.isUntrusted A) :
    Realizes (chanSys (V := V) ChannelCap.auth)
      ((chanSim ChannelCap.auth).withSub (labChan A l)) (fun _ _ => 0) :=
  chanSys_realizes_labChan_of A l _ (fun _ => by rw [capReq_eq_auth A l hp hu]; rfl)
    (by simp [ChannelCap.auth])

end Real

end CatCrypt.SecureSynthesis
