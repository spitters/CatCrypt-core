/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Quantum.QSig
public import CatCryptCore.Quantum.QSysCatOpenTheory

/-!
# Projection of quantum choreographies and its quantum UC form

Endpoint projection of a quantum choreography (`QChoreo`) to quantum party programs
(`Party.QPartyProg` on the qubit register, with the quantum effect handler on subinstruments), the
projection theorem, and its quantum UC form.

Party programs communicate by messages `(r, pay)`: the control token, a classical value, or the
handover of qubits (the endpoints `sendQ` and `recvQ` of a qubit communication). An activation of
a party program is a receive, operations, and a send (`Party.QPartyProg.act`), so control passes as
a message: before each action the party in control hands the token to the actor of the action
(`transfer`), and the receiver of a communication takes control. A party's operations are the
choreography's subinstruments placed by framing on the qubits it owns (`placeOn`).

The projected parties are composed by the parallel composition `parFam` of their systems
(`Party.QPartyProg.toQRSys`) and wired by the unbounded loopback `QRSys.loopbackω` of `QSysCat`, the
trace of the traced monoidal category of quantum reactive systems: `projNet`.

## Main definitions

* `Pay`, `Out`, `PProg`: messages, outputs and the party programs of a projection.
* `sendQ`, `recvQ`: the endpoints of a qubit communication.
* `transfer`, `projAct`, `proj`: endpoint projection.
* `parFam`, `netOpen`, `projNet`: the network of the projected parties.
* `qOpenOfSys`: a quantum reactive system as a quantum open system of `qOpenTheory`.

## Main results

* `emitRun_proj`: the emit phase of the controller's projection followed by the network is the
  centralised run.
* `projNet_stepEq`: **the projection theorem**, the network of the projected parties is
  step-equivalent to the centralised choreography `centralSys`.
* `projNet_emulatesΩ`: **the quantum UC form**, the projected network emulates the centralised
  choreography at distance `0` (`EmulatesΩ`) on every boundary.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Quantum

open _root_.Quantum CatCrypt.Quantum.ReactiveUC

variable {P Q V : Type} [Fintype Q] [DecidableEq Q] [DecidableEq P] [DecidableEq V]

variable (Q) in
/-- The payload of a message between parties: the control token, a classical value, or the
names of the qubits whose ownership is handed over. It is the payload `Instr.IPay` of the
parametric projection at the signature `Instr.qSig Q` of the qubit register. -/
abbrev Pay : Type := Instr.IPay (Instr.qSig Q)

/-- The handover of the qubits `qs`. -/
@[match_pattern] abbrev Pay.qubits (qs : Finset Q) : Pay Q := Instr.IPay.res qs

variable (P Q V) in
/-- The outputs of a party: the final store, or a message to a party. -/
abbrev Out : Type := (V → ℕ) ⊕ (P × Pay Q)

variable (P Q V) in
/-- The quantum party programs of a projection: `Party.QPartyProg` on the qubit register, with
payloads as events and `Out` as outputs. -/
abbrev PProg : Type := Party.QPartyProg (QReg Q) (Pay Q) (Out P Q V) Unit

/-- **Send qubits.** The endpoint of a qubit communication at the sender: emit the handover
of `qs` to `r` and continue as `k`. -/
def sendQ (r : P) (qs : Finset Q) (k : PProg P Q V) : PProg P Q V :=
  .send (.inr (r, .qubits qs)) k

/-- **Receive qubits.** The endpoint of a qubit communication at the receiver: wait for the
handover and continue as `k`. -/
def recvQ (k : PProg P Q V) : PProg P Q V :=
  .recv fun _ => k

/-- The passing of control from `c` to `d`, at party `p`, before the continuation `k`: when
`c ≠ d`, `c` sends the token to `d` and `d` waits for it (`Instr.passTok`). -/
noncomputable def transfer (p c d : P) (k : PProg P Q V) : PProg P Q V :=
  Instr.passTok (S := Instr.qSig Q) p c d k

/-- The projection of the action `a` at party `p` with store `σ`, its actor in control, before
the projection `K` of the rest (a function of the store and the controller). -/
noncomputable def projAct (p : P) (a : QAct P Q V) (K : (V → ℕ) → P → PProg P Q V)
    (σ : V → ℕ) : PProg P Q V :=
  match a with
  | .op q s f x =>
    if p = q then .opN (placeOn s (f σ)) fun n => K (Function.update σ x n) q else K σ q
  | .comm q r x y =>
    if p = q then
      .send (.inr (r, .val (σ x)))
        (if p = r then .recv fun pay => K (Function.update σ y pay.valOf) r else K σ r)
    else if p = r then .recv fun pay => K (Function.update σ y pay.valOf) r
    else K σ r
  | .qcomm q r qs =>
    if p = q then sendQ r qs (if p = r then recvQ (K σ r) else K σ r)
    else if p = r then recvQ (K σ r)
    else K σ r

/-- **Endpoint projection.** The projection of a choreography at party `p` with store `σ` and
controller `c`: the parametric projection `Instr.proj` of the choreography from the stores that
all equal `σ`. The controller emits the final store at the end (`proj_nil`); before each action
control passes to its actor (`proj_cons`). -/
noncomputable def proj (p : P) (l : QChoreo P Q V) (σ : V → ℕ) (c : P) : PProg P Q V :=
  Instr.proj p (Instr.ofQ l (fun _ => σ) c) c

/-- The projection of the empty choreography: the controller emits the final store. -/
theorem proj_nil (p : P) (σ : V → ℕ) (c : P) :
    proj p ([] : QChoreo P Q V) σ c = if p = c then .send (.inl σ) (.ret ()) else .ret () := by
  simp [proj, Instr.ofQ, Instr.proj]

/-- The projection of a non-empty choreography: control passes to the actor of the first
action, then the action is projected before the projection of the rest. -/
theorem proj_cons (p : P) (a : QAct P Q V) (l : QChoreo P Q V) (σ : V → ℕ) (c : P) :
    proj p (a :: l) σ c = transfer p c a.actor (projAct p a (proj p l) σ) := by
  have hk : ∀ (σs : P → V → ℕ) (d : P),
      Instr.proj p (Instr.ofQ l σs d) d = proj p l (σs p) d := fun σs d =>
    Instr.proj_ofQ_const p l σs d
  cases a with
  | op q s f x =>
    rw [proj]
    simp only [Instr.ofQ, Instr.proj, hk]
    rcases eq_or_ne p q with rfl | h
    · simp [transfer, projAct, QAct.actor]
    · simp [transfer, projAct, QAct.actor, h]
  | comm q r x y =>
    rw [proj]
    simp only [Instr.ofQ, Instr.proj, hk]
    rcases eq_or_ne p q with rfl | h <;> rcases eq_or_ne p r with rfl | h'
    · simp [transfer, projAct, QAct.actor]
    · simp [transfer, projAct, QAct.actor, h']
    · simp [transfer, projAct, QAct.actor, h]
    · simp [transfer, projAct, QAct.actor, h, h']
  | qcomm q r qs =>
    rw [proj]
    simp only [Instr.ofQ, Instr.proj, hk]
    simp [transfer, projAct, QAct.actor, sendQ, recvQ]

/-- The initial program of party `p`: the projection with controller `p₀`, where `p₀` first
waits for the start event. -/
noncomputable def initProg (c : QChoreo P Q V) (σs₀ : P → V → ℕ) (p₀ p : P) : PProg P Q V :=
  if p = p₀ then .recv fun _ => proj p c (σs₀ p) p₀ else proj p c (σs₀ p) p₀

/-- The parallel composition of the family of systems `S`, indexed by the parties: an event
`(p, e)` activates `S p` on `e`, and the output carries the party. -/
noncomputable def parFam {R τ E O : Type} [Fintype R] (S : P → QRSys R τ E O) :
    QRSys R (P → τ) (P × E) (P × O) where
  init p := (S p).init
  step t e := ((S e.1).step (t e.1) e.2).bind fun q =>
    SubInstrument.pure (Function.update t e.1 q.1, (e.1, q.2))

/-- The routing of the network: the start event goes to `p₀` as the token, a message to its
destination. -/
noncomputable def route (p₀ : P) : Unit ⊕ (P × Pay Q) → P × Pay Q :=
  Instr.route (S := Instr.qSig Q) p₀

/-- The open network of the parties with initial programs `ι`: their parallel composition,
with the start event and the messages routed to the parties. -/
noncomputable def netOpen (ι : P → PProg P Q V) (p₀ : P) :
    QRSys (QReg Q) (P → PProg P Q V) (Unit ⊕ (P × Pay Q)) ((V → ℕ) ⊕ (P × Pay Q)) :=
  (parFam fun p => Party.QPartyProg.toQRSys (ι p)).mapPorts (route p₀) Prod.snd

/-- **The network of the projected parties**: the parallel composition of the projections,
wired by the unbounded loopback (`QRSys.loopbackω`, the trace of `QSysCat`) along the messages
between parties. -/
noncomputable def projNet (c : QChoreo P Q V) (σs₀ : P → V → ℕ) (p₀ : P) :
    QRSys (QReg Q) (P → PProg P Q V) Unit (V → ℕ) :=
  (netOpen (initProg c σs₀ p₀) p₀).loopbackω

/-- The emit phase of an active program, with the residual program and the output. -/
noncomputable abbrev emitRun (k : PProg P Q V) :
    SubInstrument (QReg Q) (QReg Q) (PProg P Q V × Out P Q V) :=
  Party.QPartyProg.emitK (fun o q => SubInstrument.pure (q, o)) (fun _ => SubInstrument.fail) k

/-- The continuation of the network after an activation of party `c` in the configuration
`t`: an output to the environment ends the activation, a message is delivered. -/
noncomputable def resume (ι : P → PProg P Q V) (p₀ : P) (t : P → PProg P Q V) (c : P)
    (ko : PProg P Q V × Out P Q V) :
    SubInstrument (QReg Q) (QReg Q) ((P → PProg P Q V) × (V → ℕ)) :=
  Sum.elim (fun o => SubInstrument.pure (Function.update t c ko.1, o))
    (fun x => (netOpen ι p₀).fbRunω (.inr x) (Function.update t c ko.1)) ko.2

omit [DecidableEq V] in
/-- Delivery of a message in the network. -/
theorem fbRunω_inr (ι : P → PProg P Q V) (p₀ : P) (t : P → PProg P Q V) (r : P)
    (pay : Pay Q) :
    (netOpen ι p₀).fbRunω (.inr (r, pay)) t =
      (Party.QPartyProg.act (t r) pay).bind (resume ι p₀ t r) := by
  rw [QRSys.fbRunω_eq]
  simp [netOpen, QRSys.mapPorts_step, parFam, route, Instr.route, Party.QPartyProg.toQRSys,
    SubInstrument.bind_assoc]
  rfl

omit [DecidableEq P] [DecidableEq V] in
/-- Unfolding lemma of `Party.QPartyProg.act` at a receive: an activation of a waiting program is
the emit phase of its continuation. -/
theorem act_recv (k : Pay Q → PProg P Q V) (pay : Pay Q) :
    Party.QPartyProg.act (.recv k) pay = emitRun (k pay) := rfl

/-- **The projection lemma.** In a configuration `t` whose parties other than the controller `c`
run the projections of `l`, the emit phase of the projection at `c` followed by the network
is the centralised run of `l`, ending with every party returned. -/
theorem emitRun_proj (ι : P → PProg P Q V) (p₀ : P) (l : QChoreo P Q V) :
    ∀ (σs : P → V → ℕ) (c : P) (t : P → PProg P Q V),
      (∀ p, p ≠ c → t p = proj p l (σs p) c) →
      (emitRun (proj c l (σs c) c)).bind (resume ι p₀ t c) =
        (run l σs c).bind fun r => SubInstrument.pure (fun _ => .ret (), r.1 r.2) := by
  induction l with
  | nil =>
    intro σs c t ht
    have hfin : Function.update t c (.ret ()) = fun _ => .ret () := by
      funext p
      by_cases hp : p = c
      · subst hp; simp
      · rw [Function.update_of_ne hp, ht p hp]; simp [proj_nil, hp]
    simp [proj_nil, run, resume, hfin]
  | cons a l ih =>
    have hact : ∀ (σs : P → V → ℕ) (t : P → PProg P Q V),
        (∀ p, p ≠ a.actor → t p = proj p (a :: l) (σs p) a.actor) →
        (emitRun (proj a.actor (a :: l) (σs a.actor) a.actor)).bind (resume ι p₀ t a.actor) =
          (run (a :: l) σs a.actor).bind fun r =>
            SubInstrument.pure (fun _ => .ret (), r.1 r.2) := by
      intro σs t ht
      cases a with
      | op q s f x =>
        simp only [QAct.actor] at ht ⊢
        simp only [proj_cons, transfer, Instr.passTok, projAct, QAct.actor, ite_true, run,
          Party.QPartyProg.emitK_opN,
          SubInstrument.bind_assoc]
        congr 1
        funext n
        have h := ih (Function.update σs q (Function.update (σs q) x n)) q t (fun p hp => by
          rw [ht p hp]
          simp [proj_cons, transfer, Instr.passTok, projAct, QAct.actor, hp])
        simpa using h
      | comm q r x y =>
        simp only [QAct.actor] at ht ⊢
        set k' : PProg P Q V := if q = r then
          .recv (fun pay => proj q l (Function.update (σs q) y pay.valOf) r)
          else proj q l (σs q) r with hk'
        have hproj : proj q (.comm q r x y :: l) (σs q) q =
            .send (.inr (r, .val (σs q x))) k' := by
          simp [proj_cons, transfer, Instr.passTok, projAct, QAct.actor, hk']
        have hr : Function.update t q k' r =
            .recv fun pay => proj r l (Function.update (σs r) y pay.valOf) r := by
          by_cases hqr : q = r
          · subst hqr; simp [hk']
          · rw [Function.update_of_ne (Ne.symm hqr), ht r (Ne.symm hqr)]
            simp [proj_cons, transfer, Instr.passTok, projAct, QAct.actor, Ne.symm hqr]
        rw [hproj]
        simp only [Party.QPartyProg.emitK_send, SubInstrument.pure_bind, resume, Sum.elim_inr]
        rw [fbRunω_inr, hr, act_recv]
        have h := ih (Function.update σs r (Function.update (σs r) y (σs q x))) r
          (Function.update t q k') (fun p hp => by
            by_cases hpq : p = q
            · subst hpq; simp [hk', hp]
            · rw [Function.update_of_ne hpq, ht p hpq]
              simp [proj_cons, transfer, Instr.passTok, projAct, QAct.actor, hpq, hp])
        simpa [run, Instr.IPay.valOf] using h
      | qcomm q r qs =>
        simp only [QAct.actor] at ht ⊢
        set k' : PProg P Q V := if q = r then recvQ (proj q l (σs q) r)
          else proj q l (σs q) r with hk'
        have hproj : proj q (.qcomm q r qs :: l) (σs q) q = sendQ r qs k' := by
          simp [proj_cons, transfer, Instr.passTok, projAct, QAct.actor, hk']
        have hr : Function.update t q k' r = recvQ (proj r l (σs r) r) := by
          by_cases hqr : q = r
          · subst hqr; simp [hk']
          · rw [Function.update_of_ne (Ne.symm hqr), ht r (Ne.symm hqr)]
            simp [proj_cons, transfer, Instr.passTok, projAct, QAct.actor, Ne.symm hqr]
        rw [hproj]
        simp only [sendQ, Party.QPartyProg.emitK_send, SubInstrument.pure_bind, resume,
          Sum.elim_inr]
        rw [fbRunω_inr, hr, recvQ, act_recv]
        have h := ih σs r (Function.update t q k') (fun p hp => by
            by_cases hpq : p = q
            · subst hpq; simp [hk', hp]
            · rw [Function.update_of_ne hpq, ht p hpq]
              simp [proj_cons, transfer, Instr.passTok, projAct, QAct.actor, hpq, hp])
        simpa [run] using h
    intro σs c t ht
    by_cases hc : c = a.actor
    · subst hc
      exact hact σs t ht
    · set k : PProg P Q V := projAct c a (proj c l) (σs c) with hk
      have hproj : proj c (a :: l) (σs c) c = .send (.inr (a.actor, .tok)) k := by
        simp [proj_cons, transfer, Instr.passTok, hc, hk]
      have hd : Function.update t c k a.actor =
          .recv fun _ => proj a.actor (a :: l) (σs a.actor) a.actor := by
        rw [Function.update_of_ne (Ne.symm hc), ht a.actor (Ne.symm hc)]
        simp [proj_cons, transfer, Instr.passTok, hc, Ne.symm hc]
      rw [hproj]
      simp only [Party.QPartyProg.emitK_send, SubInstrument.pure_bind, resume, Sum.elim_inr]
      rw [fbRunω_inr, hd, act_recv, run_cons_ctl a l σs c a.actor]
      exact hact σs (Function.update t c k) fun p hp => by
        by_cases hpc : p = c
        · subst hpc; simp [proj_cons, transfer, Instr.passTok, hk]
        · rw [Function.update_of_ne hpc, ht p hpc]
          simp [proj_cons, transfer, Instr.passTok, hpc, hp]

omit [DecidableEq V] in
/-- The start event in the network is delivered to `p₀` as the token. -/
theorem fbRunω_inl (ι : P → PProg P Q V) (p₀ : P) (t : P → PProg P Q V) :
    (netOpen ι p₀).fbRunω (.inl ()) t =
      (Party.QPartyProg.act (t p₀) .tok).bind (resume ι p₀ t p₀) := by
  rw [QRSys.fbRunω_eq]
  simp [netOpen, QRSys.mapPorts_step, parFam, route, Instr.route, Party.QPartyProg.toQRSys,
    SubInstrument.bind_assoc]
  rfl

/-- The first activation of the projected network is the centralised run, after which every
party has returned. -/
theorem projNet_step_init (c : QChoreo P Q V) (σs₀ : P → V → ℕ) (p₀ : P) :
    (projNet c σs₀ p₀).step (initProg c σs₀ p₀) () =
      (run c σs₀ p₀).bind fun r => SubInstrument.pure (fun _ => .ret (), r.1 r.2) := by
  have h0 : initProg c σs₀ p₀ p₀ = .recv fun _ => proj p₀ c (σs₀ p₀) p₀ := by
    simp [initProg]
  rw [projNet, QRSys.loopbackω_step, fbRunω_inl, h0, act_recv]
  exact emitRun_proj _ p₀ c σs₀ p₀ _ fun p hp => by simp [initProg, hp]

/-- An activation of the network after every party has returned fails. -/
theorem projNet_step_done (c : QChoreo P Q V) (σs₀ : P → V → ℕ) (p₀ : P) :
    (projNet c σs₀ p₀).step (fun _ => .ret ()) () = SubInstrument.fail := by
  rw [projNet, QRSys.loopbackω_step, fbRunω_inl]
  simp [Party.QPartyProg.act_def, Party.QPartyProg.stepWith_def]

/-- **The projection theorem.** The network of the projected parties (their parallel
composition, wired by the loopback of `QSysCat`) is step-equivalent to the centralised
choreography. -/
theorem projNet_stepEq (c : QChoreo P Q V) (σs₀ : P → V → ℕ) (p₀ : P) :
    QRSys.StepEq (⟨_, centralSys c σs₀ p₀⟩ : QRSys.Obj (QReg Q) Unit (V → ℕ))
      ⟨_, projNet c σs₀ p₀⟩ :=
  QRSys.StepMap.stepEq (f := fun b : Bool => if b then fun _ => .ret () else initProg c σs₀ p₀)
    ⟨rfl, fun b e => by
      cases b <;> cases e
      · simp [centralSys, SubInstrument.bind_assoc, projNet_step_init]
      · simp [centralSys, projNet_step_done]⟩

/-! ## Quantum UC form -/

section UC

open QOpenTheory Interaction Interaction.Open

/-- The quantum open system on the boundary `Δ` of a quantum reactive system with the packets
of `Δ` as ports: its step-equivalence class, a morphism `𝟙 ⟶ bObj R Δ` of the Int construction
on `QSysCat R`. -/
noncomputable def qOpenOfSys {R : Type} [Fintype R] {Δ : PortBoundary}
    (A : QRSys.Obj R (Interface.Packet Δ.In) (Interface.Packet Δ.Out)) :
    (qOpenTheory R).Obj Δ :=
  ⟨⟦A.mapPorts (Sum.elim Empty.elim id) Sum.inl⟧⟩

/-- Step-equivalent systems give the same quantum open system. -/
theorem qOpenOfSys_eq_of_stepEq {R : Type} [Fintype R] {Δ : PortBoundary}
    {A B : QRSys.Obj R (Interface.Packet Δ.In) (Interface.Packet Δ.Out)}
    (h : QRSys.StepEq A B) : qOpenOfSys A = qOpenOfSys B := by
  unfold qOpenOfSys
  rw [Quotient.sound (h.mapPorts (Sum.elim Empty.elim id) Sum.inl)]

/-- **The projection realizes the centralised choreography (quantum UC form).** On any boundary
`Δ` whose input packets start the run and whose output packets carry the final store through
`eout`, the quantum open system of the projected network emulates that of the centralised
choreography at distance `0` (`EmulatesΩ`): every quantum test observes the same
subinstrument, so a security statement proved for the global program holds for the projected
parties. -/
theorem projNet_emulatesΩ (c : QChoreo P Q V) (σs₀ : P → V → ℕ) (p₀ : P) {Δ : PortBoundary}
    (eout : (V → ℕ) → Interface.Packet Δ.Out) :
    EmulatesΩ
      (qOpenOfSys ((⟨_, projNet c σs₀ p₀⟩ : QRSys.Obj (QReg Q) Unit (V → ℕ)).mapPorts
        (fun _ => ()) eout))
      (qOpenOfSys ((⟨_, centralSys c σs₀ p₀⟩ : QRSys.Obj (QReg Q) Unit (V → ℕ)).mapPorts
        (fun _ => ()) eout)) := by
  rw [qOpenOfSys_eq_of_stepEq (QRSys.StepEq.mapPorts
    (Relation.EqvGen.symm _ _ (projNet_stepEq c σs₀ p₀)) (fun _ => ()) eout)]
  exact EmulatesΩ.refl _

end UC

end CatCrypt.Crypto.Choreography.Quantum
