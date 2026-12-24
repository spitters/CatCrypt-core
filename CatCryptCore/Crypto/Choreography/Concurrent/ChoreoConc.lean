/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Concurrent.ChoreoSys
public import CatCryptCore.Crypto.Choreography.Concurrent.Parties
public import CatCryptCore.Crypto.UCTransparent

/-!
# The concurrent semantics of a Viaduct choreography

The concurrent lifting of choreography stepping of Acay, Gancher, Recto and Myers (CSF 2024,
§V-C3, Fig. 13), in its asynchronous form with run-time terms for messages in flight (§VII-D,
Fig. 19), over the router of the distributed model (`SecureSynthesis.UC`): a statement of a party steps
out of program order when no statement before it names that party as an endpoint (rule
S-Delay; a communication blocks its sender and its receiver, a message in flight its receiver,
an undecided conditional its decider and the targets of its selection).

A communication steps in two steps, the send at the sender to a run-time term `RStmt.sent`
holding the value in flight and the reception at the receiver. A conditional steps at its
decider to a run-time block `RStmt.blk` that holds the selection targets that have not received
the branch and the environments to restore after the branch. Every message in flight carries a
delivered flag, as the router holds a message in the queue of its channel until the adversary
delivers it to the inbox: the adversary events `deliver s r` and `read s r` deliver the first
undelivered message on the channel `(s, r)` (`RStmt.deliverTo`), and a message is received only
once delivered. The semantics of the published proof, in which a message is received as soon
as it is sent, is the case of a schedule that delivers each message at once.

The malicious parties (`mal`) do not step, and their statements stay in the residual. As the
router does for an injection on behalf of a malicious host (`AdvEv.inject`), the adversary
appends labelled messages to the adversary queue of a channel from a malicious sender
(`CConf.adq`, event `inject`); a communication from a malicious sender to an honest receiver
steps at the receiver, which binds the value at the head of that queue and is blocked only by
its own earlier statements. A selection at the head of that queue makes the receiver stuck
(`ConcSt.stuck`, `CConf.injSel`), as the projected process of the receiver is after a failed
evaluation. A communication from an honest sender to a malicious receiver, and a selection to a
malicious target, is a send to the adversary. A communication or a selection from an honest
sender to a corrupt receiver that is not malicious is read by the adversary at the send, as the
router releases a message to a corrupt receiver (`runHost`). With no malicious party
(`mal = fun _ => false`) the semantics is the one above.

Each party keeps its own environment, as the projected process of the party does; the variables
bound in a branch are local to it, and a party leaving a branch resumes in the environment it
held on entering it. A step of party `r` reads and writes only the environment and the input
queue of `r`. Each conditional records the labels of the variables at that point (`lam`), as
the projected processes do, so that a selection carries the label of its guard.

The outputs (`ConcOut`) are those of the choreography (`COut`: outputs to hosts and the leaks of
declassifications) and the observations the router gives the adversary: a message read on a
channel, a message received by a corrupt party and an input read by a corrupt host. As in the
ideal semantics of the published proof, bindings, communications, endorsements and selections
between honest parties output nothing.

## Main definitions

* `CMsg`, `ConcOut`: messages in flight and outputs.
* `RStmt`: residual choreographies with run-time terms; `RStmt.ofC` embeds `CStmt`.
* `RStmt.stepWith mal cc r a`: one step of party `r` with adversarial answer `a`, the malicious
  parties being `mal`: concurrent (`cc = true`, the rule S-Delay) or sequential (`cc = false`,
  the head statement only).
* `RStmt.deliverTo s r`: delivery of the first undelivered message on the channel `(s, r)`.
* `CConf`, `CConf.step`, `CConf.seqStep`: configurations (residual, environment of each party,
  input queue of each host, adversary queue of each channel) and their concurrent and
  sequential steps.
* `ConcEv`, `ConcSt`, `concStep`: the events (an input event `IEvent`, `step p`, `deliver s r`,
  `read s r`, `inject s r m`), the state (configuration, override set, the last scheduled
  party, the stuck parties) and one activation.
* `RStmt.injFrom`, `CConf.injSel`: the malicious sender of the next step of a party, and the
  injected selection that step takes.
* `choreoConcSysWith`, `choreoConcSys`: the concurrent choreography as a transparent transition
  system, inputs queued per host as in `envSys`.

## Main results

* `RStmt.stepWith_parties`: a step does not add parties to the residual.
* `RStmt.cstep_diamond`, `CConf.conc_step_diamond`: steps of distinct parties commute, on
  residuals and on configurations, as `Config.step_diamond` does for projected processes.
* `CConf.seq_step_conc`: a step of the sequential semantics is a concurrent step (rule
  S-Sequential).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.SecureSynthesis

open CatCrypt.Core

variable {LL : LocalLang} {H K C : Type}

/-! ### Messages and outputs -/

/-- A message in flight: the label of the value and the value, or the bit of a selection. -/
abbrev CMsg (LL : LocalLang) (H : Type) : Type := Label H × (LL.Val ⊕ Bool)

/-- Outputs of the concurrent choreography. -/
inductive ConcOut (LL : LocalLang) (H K C : Type) where
  /-- An output of the choreography: to a host, or the leak of a binding or a selection. -/
  | c (o : COut LL H K C)
  /-- The adversary read the message `m` on the channel `(s, r)`. -/
  | read (s r : Party H K) (m : CMsg LL H)
  /-- The corrupt party `r` received the message `m` on the channel `(s, r)`. -/
  | recv (s r : Party H K) (m : CMsg LL H)
  /-- The corrupt party `r` received the message `m` the adversary injected on the channel
  `(s, r)` on behalf of the malicious sender `s`. -/
  | recvInj (s r : Party H K) (m : DMsg LL H K)
  /-- The corrupt host `h` read the input `v`. -/
  | input (h : H) (v : LL.Val)

/-! ### Residual choreographies -/

/-- Residual choreographies: the statements of `CStmt` with residual continuations, and two
run-time terms. -/
inductive RStmt (LL : LocalLang) (H K C : Type) where
  /-- The empty choreography. -/
  | skip
  /-- Party `p` computes `e` and binds `x : l`. -/
  | letAt (p : Party H K) (x : Var) (l : Label H) (e : Expr LL) (s : RStmt LL H K C)
  /-- Party `p` sends `x` to `q`, which binds it as `x : l`. -/
  | comm (x : Var) (l : Label H) (p q : Party H K) (c : C) (s : RStmt LL H K C)
  /-- Run-time term: the value `v` of `x` sent by `p` is in flight to `q`, delivered to the
  inbox of `q` when `dl` holds. -/
  | sent (x : Var) (l : Label H) (p q : Party H K) (c : C) (v : LL.Val) (dl : Bool)
      (s : RStmt LL H K C)
  /-- Host `h` inputs `x : l`. -/
  | input (x : Var) (l : Label H) (h : H) (s : RStmt LL H K C)
  /-- Host `h` outputs the value of `x`. -/
  | output (x : Var) (h : H) (s : RStmt LL H K C)
  /-- Party `p` binds `x : l` to the value of `y`. -/
  | relabel (p : Party H K) (x : Var) (l : Label H) (k : RelabelKind) (y : Var)
      (s : RStmt LL H K C)
  /-- Party `p` branches on `x`, the variables having the labels `lam`; the branches have not
  started. -/
  | ite (p : Party H K) (x : Var) (lam : Var → Label H) (s₁ s₂ : CStmt LL H K C)
      (s : RStmt LL H K C)
  /-- Run-time term: party `p` chose the branch `b` on `x` (labels `lam`, other branch `alt`);
  the targets `un` have not been delivered the selection, the targets `dv` have been delivered
  it and have not received it; `body` is the residual branch and `s` the continuation; `sv r`
  is the environment to which `r` returns after the branch, when `r` entered it. -/
  | blk (p : Party H K) (x : Var) (b : Bool) (lam : Var → Label H) (alt : CStmt LL H K C)
      (un dv : List (Party H K)) (sv : Party H K → Option (Env LL)) (body s : RStmt LL H K C)

/-- The residual of a choreography that has not started, the variables having the labels
`lam`; each binding updates the label of its variable, and a conditional records the labels at
its position. -/
def RStmt.ofC : CStmt LL H K C → (Var → Label H) → RStmt LL H K C
  | .skip, _ => .skip
  | .letAt p x l e s, lam => .letAt p x l e (RStmt.ofC s (Function.update lam x l))
  | .comm x l p q c s, lam => .comm x l p q c (RStmt.ofC s (Function.update lam x l))
  | .input x l h s, lam => .input x l h (RStmt.ofC s (Function.update lam x l))
  | .output x h s, lam => .output x h (RStmt.ofC s lam)
  | .relabel p x l k y s, lam => .relabel p x l k y (RStmt.ofC s (Function.update lam x l))
  | .ite p x s₁ s₂ s, lam => .ite p x lam s₁ s₂ (RStmt.ofC s lam)

/-- The parties a residual names; a message in flight names its receiver, a block the
targets that have not received its selection. -/
def RStmt.parties : RStmt LL H K C → List (Party H K)
  | .skip => []
  | .letAt p _ _ _ s => p :: s.parties
  | .comm _ _ p q _ s => p :: q :: s.parties
  | .sent _ _ _ q _ _ _ s => q :: s.parties
  | .input _ _ h s => .host h :: s.parties
  | .output _ h s => .host h :: s.parties
  | .relabel p _ _ _ _ s => p :: s.parties
  | .ite p _ _ s₁ s₂ s => p :: s₁.parties ++ s₂.parties ++ s.parties
  | .blk _ _ _ _ _ un dv _ body s => un ++ dv ++ body.parties ++ s.parties

/-- The parties of the run-time statement built from a choreography statement are the parties of
the statement. -/
theorem RStmt.parties_ofC (s : CStmt LL H K C) (lam : Var → Label H) :
    (RStmt.ofC s lam).parties = s.parties := by
  induction s generalizing lam <;> simp_all [RStmt.ofC, RStmt.parties, CStmt.parties]

/-! ### Steps -/

/-- The value bound by a binding step: the adversary's answer when it supplies the value
(`ad`), otherwise the computed value `v`, which takes no answer. -/
def bindAns (ad : Bool) (a : Option LL.Val) (v : LL.Val) : Option LL.Val :=
  match ad, a with
  | true, a => a
  | false, none => some v
  | false, some _ => none

/-- A step that takes no adversarial answer. -/
def noAns {α : Type} (a : Option LL.Val) (x : α) : Option α :=
  match a with
  | none => some x
  | some _ => none

/-- The result of a step of one party: the new residual, and the new environment, input
queue, adversary queues (by sender) and outputs of the party. -/
abbrev RRes (LL : LocalLang) (H K C : Type) : Type :=
  RStmt LL H K C × Env LL × List LL.Val × (Party H K → List (DMsg LL H K)) × List (ConcOut LL H K C)

/-- A step under a statement: concurrent stepping only (rule S-Delay). -/
def delayR (cc : Bool) (f : RStmt LL H K C → RStmt LL H K C) (o : Option (RRes LL H K C)) :
    Option (RRes LL H K C) :=
  if cc then o.map fun y => (f y.1, y.2) else none

/-- The leak of a choreography event, as outputs of the concurrent choreography. -/
def concLeak (w : PartyCorruption H K) (e : CEvent LL H K C) : List (ConcOut LL H K C) :=
  (choreoLeakOf w e).map ConcOut.c

/-- The outputs of the relabelling of `x : l` to the value `v` at the party `p`: the leak of
the binding for a declassification, none for an endorsement. -/
def relabelLeak (w : PartyCorruption H K) (k : RelabelKind) (p : Party H K) (x : Var)
    (l : Label H) (v : LL.Val) : List (ConcOut LL H K C) :=
  match k with
  | .declassify => concLeak w (CEvent.assignAt p x l v)
  | .endorse => []

/-- The observation of the reception of `m` on the channel `(s, r)`: one output when `r` is
corrupt (`pc r`). -/
def recvObs (pc : Party H K → Bool) (s r : Party H K) (m : CMsg LL H) :
    List (ConcOut LL H K C) :=
  if pc r then [.recv s r m] else []

/-- The observation of the reception of the injected message `m` on the channel `(s, r)`: one
output when `r` is corrupt (`pc r`). -/
def recvInjObs (pc : Party H K → Bool) (s r : Party H K) (m : DMsg LL H K) :
    List (ConcOut LL H K C) :=
  if pc r then [.recvInj s r m] else []

/-- The selection targets of `p` in the branches `s₁`, `s₂` that are not malicious (`mal`):
those that receive the selection through the router. -/
def selHon [DecidableEq H] [DecidableEq K] (mal : Party H K → Bool) (p : Party H K)
    (s₁ s₂ : CStmt LL H K C) : List (Party H K) :=
  (selTargets p s₁ s₂).filter fun t => !mal t

/-- The outputs of the selection `m` of `p` sent to the corrupt targets among `ts`, in the
order of `ts`: a malicious target (`mal`) receives it at once, and the adversary reads it at
the send when the target is corrupt (`pc`) and not malicious. -/
def selMalObs (mal pc : Party H K → Bool) (p : Party H K) (m : CMsg LL H)
    (ts : List (Party H K)) : List (ConcOut LL H K C) :=
  ts.flatMap fun t => if mal t then [.recv p t m] else if pc t then [.read p t m] else []

/-- A party is in `selHon mal p s₁ s₂` exactly when it is a selection target of `p` in the two
branches and is not malicious. -/
theorem mem_selHon [DecidableEq H] [DecidableEq K] {mal : Party H K → Bool} {p r : Party H K}
    {s₁ s₂ : CStmt LL H K C} :
    r ∈ selHon mal p s₁ s₂ ↔ r ∈ selTargets p s₁ s₂ ∧ mal r = false := by
  simp [selHon, List.mem_filter]

/-- With no malicious party, the selection targets that receive through the router are all the
selection targets. -/
@[simp]
theorem selHon_noMal [DecidableEq H] [DecidableEq K] {p : Party H K} {s₁ s₂ : CStmt LL H K C} :
    selHon (fun _ => false) p s₁ s₂ = selTargets p s₁ s₂ := by
  simp [selHon]

/-- With no malicious and no corrupt party, a selection produces no output to the adversary. -/
@[simp]
theorem selMalObs_noMal {p : Party H K} {m : CMsg LL H} {ts : List (Party H K)} :
    selMalObs (C := C) (fun _ => false) (fun _ => false) p m ts = [] := by
  simp [selMalObs]

section Step

variable (w : PartyCorruption H K) (corrupt : H → Bool) (pc : Party H K → Bool)
  (untr : Label H → Bool) (ov : Var → Bool) (mal : Party H K → Bool) [DecidableEq H]
  [DecidableEq K]

/-- One step of the party `r` from the residual, `r` holding the environment `ρ`, the input
queue `q` and the adversary queues `aq` (the values the adversary injected on the channel from
each sender to `r`), with the adversarial answer `a` (the value of a binding the adversary
supplies, `PartyCorruption.setsAt`), the malicious parties being those of `mal`. Concurrent
stepping (`cc = true`) passes over the statements that do not name `r` as an endpoint;
sequential stepping (`cc = false`) steps the head statement only, and enters the continuation
of a block when its branch has ended. A message or a selection is received only once
delivered. A communication from a malicious sender to an honest receiver steps at the receiver
when the head of the adversary queue of the channel is a value, which it binds, observing the
message with the label the adversary gave it; a communication from an honest sender to a
malicious receiver is a send to the adversary, observed at once, and so is a selection to a
malicious target, which the block of the conditional does not await; a communication or a
selection from an honest sender to a corrupt receiver that is not malicious is read by the
adversary at the send; a malicious sender does not step. -/
def RStmt.stepWith (cc : Bool) (r : Party H K) (a : Option LL.Val) :
    RStmt LL H K C → Env LL → List LL.Val → (Party H K → List (DMsg LL H K)) →
      Option (RRes LL H K C)
  | .skip, _, _, _ => none
  | .letAt p x l e s, ρ, q, aq =>
      if r = p then
        match e.eval ρ with
        | none => none
        | some v => (bindAns (w.setsAt untr ov .bind p x l) a v).map fun v' =>
            (s, ρ.set x v', q, aq, [])
      else delayR cc (.letAt p x l e) (RStmt.stepWith cc r a s ρ q aq)
  | .comm x l p p' c s, ρ, q, aq =>
      if r = p then
        if mal p then none
        else
          match ρ x with
          | none => none
          | some v =>
            if mal p' then noAns a (s, ρ, q, aq, [.recv p p' (l, .inl v)])
            else noAns a (.sent x l p p' c v false s, ρ, q, aq,
              if pc p' then [.read p p' (l, .inl v)] else [])
      else if r = p' then
        if mal p && !mal p' then
          match aq p with
          | (l', .inl v) :: vs =>
              noAns a (s, ρ.set x v, q, Function.update aq p vs, recvInjObs pc p p' (l', .inl v))
          | _ => none
        else none
      else delayR cc (.comm x l p p' c) (RStmt.stepWith cc r a s ρ q aq)
  | .sent x l p p' c v dl s, ρ, q, aq =>
      if r = p' then
        if dl then
          (bindAns (w.setsAt untr ov .recv p x l) a v).map fun v' =>
            (s, ρ.set x v', q, aq, recvObs pc p p' (l, .inl v))
        else none
      else delayR cc (.sent x l p p' c v dl) (RStmt.stepWith cc r a s ρ q aq)
  | .input x l h s, ρ, q, aq =>
      if r = .host h then
        match q with
        | [] => none
        | v :: vs => (bindAns (w.setsAt untr ov .bind (.host h) x l) a v).map fun v' =>
            (s, ρ.set x v', vs, aq, if corrupt h then [.input h v] else [])
      else delayR cc (.input x l h) (RStmt.stepWith cc r a s ρ q aq)
  | .output x h s, ρ, q, aq =>
      if r = .host h then
        match ρ x with
        | none => none
        | some v => noAns a (s, ρ, q, aq, [.c (choreoOutOf corrupt h v)])
      else delayR cc (.output x h) (RStmt.stepWith cc r a s ρ q aq)
  | .relabel p x l k y s, ρ, q, aq =>
      if r = p then
        match ρ y with
        | none => none
        | some v => (bindAns (w.setsAt untr ov .bind p x l) a v).map fun v' =>
            (s, ρ.set x v', q, aq, relabelLeak w k p x l v)
      else delayR cc (.relabel p x l k y) (RStmt.stepWith cc r a s ρ q aq)
  | .ite p x lam s₁ s₂ s, ρ, q, aq =>
      if r = p then
        match (ρ x).bind LL.toBool with
        | none => none
        | some b => noAns a
            (.blk p x b lam (if b then s₂ else s₁) (selHon mal p s₁ s₂) []
              (Function.update (fun _ => none) p (some ρ))
              (RStmt.ofC (if b then s₁ else s₂) lam) s, ρ, q, aq,
              selMalObs mal pc p (lam x, .inr b) (selTargets p s₁ s₂))
      else if r ∈ selTargets p s₁ s₂ then none
      else delayR cc (.ite p x lam s₁ s₂) (RStmt.stepWith cc r a s ρ q aq)
  | .blk p x b lam alt un dv sv body s, ρ, q, aq =>
      if r ∈ dv then
        noAns a (.blk p x b lam alt un (dv.erase r) (Function.update sv r (some ρ)) body s, ρ,
          q, aq, recvObs pc p r (lam x, .inr b))
      else if r ∈ un then none
      else if r ∈ body.parties then
        (RStmt.stepWith cc r a body ρ q aq).map fun y =>
          (.blk p x b lam alt un dv sv y.1 s, y.2)
      else if cc || (un.isEmpty && dv.isEmpty && body.parties.isEmpty) then
        (RStmt.stepWith cc r a s ((sv r).getD ρ) q aq).map fun y =>
          (.blk p x b lam alt un dv (Function.update sv r none) body y.1, y.2)
      else none

/-- Concurrent stepping of the party `r` (Acay et al., `⇒!`). -/
abbrev RStmt.cstep (r : Party H K) (a : Option LL.Val) (t : RStmt LL H K C) (ρ : Env LL)
    (q : List LL.Val) (aq : Party H K → List (DMsg LL H K)) : Option (RRes LL H K C) :=
  RStmt.stepWith w corrupt pc untr ov mal true r a t ρ q aq

/-- Sequential stepping of the party `r`: the head statement only. -/
abbrev RStmt.sstep (r : Party H K) (a : Option LL.Val) (t : RStmt LL H K C) (ρ : Env LL)
    (q : List LL.Val) (aq : Party H K → List (DMsg LL H K)) : Option (RRes LL H K C) :=
  RStmt.stepWith w corrupt pc untr ov mal false r a t ρ q aq

end Step

section Deliver

variable [DecidableEq H] [DecidableEq K]

/-- Delivery of the first undelivered message on the channel `(a, b)`, in the order of the
residual: the new residual and the message, or none when no message on the channel is
undelivered. -/
def RStmt.deliverTo (a b : Party H K) : RStmt LL H K C → Option (RStmt LL H K C × CMsg LL H)
  | .skip => none
  | .letAt p x l e s => (RStmt.deliverTo a b s).map fun y => (.letAt p x l e y.1, y.2)
  | .comm x l p q c s => (RStmt.deliverTo a b s).map fun y => (.comm x l p q c y.1, y.2)
  | .sent x l p q c v dl s =>
      if p = a ∧ q = b ∧ dl = false then some (.sent x l p q c v true s, (l, .inl v))
      else (RStmt.deliverTo a b s).map fun y => (.sent x l p q c v dl y.1, y.2)
  | .input x l h s => (RStmt.deliverTo a b s).map fun y => (.input x l h y.1, y.2)
  | .output x h s => (RStmt.deliverTo a b s).map fun y => (.output x h y.1, y.2)
  | .relabel p x l k y s =>
      (RStmt.deliverTo a b s).map fun z => (.relabel p x l k y z.1, z.2)
  | .ite p x lam s₁ s₂ s =>
      (RStmt.deliverTo a b s).map fun y => (.ite p x lam s₁ s₂ y.1, y.2)
  | .blk p x bb lam alt un dv sv body s =>
      if p = a ∧ b ∈ un then
        some (.blk p x bb lam alt (un.erase b) (b :: dv) sv body s, (lam x, .inr bb))
      else
        match RStmt.deliverTo a b body with
        | some y => some (.blk p x bb lam alt un dv sv y.1 s, y.2)
        | none => (RStmt.deliverTo a b s).map fun y => (.blk p x bb lam alt un dv sv body y.1, y.2)

/-- The malicious sender of the communication that is the next step of the party `r`, in the
order of concurrent stepping, when `r` is an honest receiver of a malicious sender (`mal`):
`r` then takes the head of the adversary queue of that sender. -/
def RStmt.injFrom (mal : Party H K → Bool) (r : Party H K) :
    RStmt LL H K C → Option (Party H K)
  | .skip => none
  | .letAt p _ _ _ s => if r = p then none else s.injFrom mal r
  | .comm _ _ p q _ s =>
      if r = p then none else if r = q then (if mal p && !mal q then some p else none)
      else s.injFrom mal r
  | .sent _ _ _ q _ _ _ s => if r = q then none else s.injFrom mal r
  | .input _ _ h s => if r = .host h then none else s.injFrom mal r
  | .output _ h s => if r = .host h then none else s.injFrom mal r
  | .relabel p _ _ _ _ s => if r = p then none else s.injFrom mal r
  | .ite p _ _ s₁ s₂ s => if r = p ∨ r ∈ selTargets p s₁ s₂ then none else s.injFrom mal r
  | .blk _ _ _ _ _ un dv _ body s =>
      if r ∈ dv then none else if r ∈ un then none
      else if r ∈ body.parties then body.injFrom mal r else s.injFrom mal r

end Deliver

/-! ### Configurations -/

/-- A configuration of the concurrent choreography: the residual, the environment of each
party, the input queue of each host and the adversary queue of each channel. -/
structure CConf (LL : LocalLang) (H K C : Type) where
  /-- The residual choreography. -/
  term : RStmt LL H K C
  /-- The environment of each party. -/
  envs : Party H K → Env LL
  /-- The pending inputs of each host, oldest first. -/
  inq : H → List LL.Val
  /-- The values the adversary injected on each channel `(s, r)` on behalf of a malicious
  sender `s` and `r` has not received, oldest first. -/
  adq : Party H K × Party H K → List (DMsg LL H K)

/-- The input queue of a party: that of its host, empty for an idealized host. -/
def partyQ (inq : H → List LL.Val) : Party H K → List LL.Val
  | .host h => inq h
  | .ideal _ => []

/-- The input queues after the party `r` leaves the queue `q`. -/
def setPartyQ [DecidableEq H] (inq : H → List LL.Val) :
    Party H K → List LL.Val → H → List LL.Val
  | .host h, q => Function.update inq h q
  | .ideal _, _ => inq

/-- Updating the input queue of a party `r` does not change the queue of a different party `r'`. -/
theorem partyQ_setPartyQ_ne [DecidableEq H] (inq : H → List LL.Val) {r r' : Party H K}
    (hne : r ≠ r') (q : List LL.Val) : partyQ (setPartyQ inq r q) r' = partyQ inq r' := by
  cases r <;> cases r' <;> simp_all [partyQ, setPartyQ, Function.update_of_ne, eq_comm]

/-- Updates of the input queues of two different parties commute. -/
theorem setPartyQ_comm [DecidableEq H] (inq : H → List LL.Val) {r r' : Party H K}
    (hne : r ≠ r') (q q' : List LL.Val) :
    setPartyQ (setPartyQ inq r q) r' q' = setPartyQ (setPartyQ inq r' q') r q := by
  cases r <;> cases r' <;> simp only [setPartyQ]
  all_goals first | rfl | exact Function.update_comm (by simpa using hne) _ _ _

/-- The adversary queues of the channels to the party `r`, by sender. -/
def rcvQ (adq : Party H K × Party H K → List (DMsg LL H K)) (r : Party H K) :
    Party H K → List (DMsg LL H K) :=
  fun s => adq (s, r)

/-- The adversary queues after the party `r` leaves the queues `aq` on its channels. -/
def setRcvQ [DecidableEq H] [DecidableEq K] (adq : Party H K × Party H K → List (DMsg LL H K))
    (r : Party H K) (aq : Party H K → List (DMsg LL H K)) :
    Party H K × Party H K → List (DMsg LL H K) :=
  fun ch => if ch.2 = r then aq ch.1 else adq ch

/-- Replacing the adversary queues of the channels to `r` does not change those of a different
party `r'`. -/
theorem rcvQ_setRcvQ_ne [DecidableEq H] [DecidableEq K]
    (adq : Party H K × Party H K → List (DMsg LL H K)) {r r' : Party H K} (hne : r ≠ r')
    (aq : Party H K → List (DMsg LL H K)) : rcvQ (setRcvQ adq r aq) r' = rcvQ adq r' := by
  funext s
  simp [rcvQ, setRcvQ, Ne.symm hne]

/-- Replacements of the adversary queues of the channels to two different parties commute. -/
theorem setRcvQ_comm [DecidableEq H] [DecidableEq K]
    (adq : Party H K × Party H K → List (DMsg LL H K)) {r r' : Party H K} (hne : r ≠ r')
    (aq aq' : Party H K → List (DMsg LL H K)) :
    setRcvQ (setRcvQ adq r aq) r' aq' = setRcvQ (setRcvQ adq r' aq') r aq := by
  funext ch
  by_cases h : ch.2 = r <;> by_cases h' : ch.2 = r' <;> simp [setRcvQ, h, h']
  all_goals first | exact fun e => absurd e hne | exact fun e => absurd e.symm hne

/-- Replacing the adversary queues of the channels to `r` by the current ones leaves the queues
unchanged. -/
theorem setRcvQ_rcvQ [DecidableEq H] [DecidableEq K]
    (adq : Party H K × Party H K → List (DMsg LL H K)) (r : Party H K) :
    setRcvQ adq r (rcvQ adq r) = adq := by
  funext ch
  obtain ⟨s, r'⟩ := ch
  by_cases h : r' = r
  · subst h; simp [setRcvQ, rcvQ]
  · simp [setRcvQ, h]

section Conf

variable (w : PartyCorruption H K) (corrupt : H → Bool) (pc : Party H K → Bool)
  (untr : Label H → Bool) (ov : Var → Bool) (mal : Party H K → Bool) [DecidableEq H]
  [DecidableEq K]

/-- A step of the party `r` on a configuration, concurrent (`cc = true`) or sequential; a
malicious party does not step. -/
def CConf.stepWith (cc : Bool) (r : Party H K) (a : Option LL.Val) (c : CConf LL H K C) :
    Option (CConf LL H K C × List (ConcOut LL H K C)) :=
  if mal r then none
  else
    (RStmt.stepWith w corrupt pc untr ov mal cc r a c.term (c.envs r) (partyQ c.inq r)
      (rcvQ c.adq r)).map fun y =>
      (⟨y.1, Function.update c.envs r y.2.1, setPartyQ c.inq r y.2.2.1,
        setRcvQ c.adq r y.2.2.2.1⟩, y.2.2.2.2)

/-- Concurrent step of the party `r` on a configuration. -/
abbrev CConf.step (r : Party H K) (a : Option LL.Val) (c : CConf LL H K C) :
    Option (CConf LL H K C × List (ConcOut LL H K C)) :=
  CConf.stepWith w corrupt pc untr ov mal true r a c

/-- Sequential step of the party `r` on a configuration. -/
abbrev CConf.seqStep (r : Party H K) (a : Option LL.Val) (c : CConf LL H K C) :
    Option (CConf LL H K C × List (ConcOut LL H K C)) :=
  CConf.stepWith w corrupt pc untr ov mal false r a c

end Conf

/-! ### The transition system -/

/-- The events of the concurrent choreography: an input event of the choreography system, the
scheduling of a party, or the delivery of a message by the adversary, with (`read`) or without
(`deliver`) reading it. -/
inductive ConcEv (LL : LocalLang) (H K : Type) where
  /-- An honest or adversarial input event. -/
  | ev (e : IEvent LL H)
  /-- Run the first statement of party `p` that no earlier statement blocks. -/
  | step (p : Party H K)
  /-- Deliver the first undelivered message on the channel `(s, r)`. -/
  | deliver (s r : Party H K)
  /-- Read and deliver the first undelivered message on the channel `(s, r)`. -/
  | read (s r : Party H K)
  /-- Inject the labelled message `m` on the channel `(s, r)` on behalf of the malicious
  sender `s`. -/
  | inject (s r : Party H K) (m : DMsg LL H K)

/-- The state of the concurrent choreography: the configuration, the override set and the
last scheduled party, whose pending binding an `advValue` answers. -/
structure ConcSt (LL : LocalLang) (H K C : Type) where
  /-- The configuration. -/
  conf : CConf LL H K C
  /-- The override set, declared by the last `activate`. -/
  ov : Var → Bool
  /-- The last scheduled party. -/
  focus : Option (Party H K)
  /-- The parties that received an injected selection: their process waits for ever, as the
  projected process does after a failed evaluation (`stuckLProc`). -/
  stuck : Party H K → Bool

/-- The injected selection the honest party `r` receives at its next step, the malicious
parties being `mal`: when that step is a communication from the malicious sender `q`
(`RStmt.injFrom`) and the head of the adversary queue of `(q, r)` is a selection, the sender,
that message and the rest of the queue. -/
def CConf.injSel [DecidableEq H] [DecidableEq K] (mal : Party H K → Bool) (r : Party H K)
    (c : CConf LL H K C) : Option (Party H K × DMsg LL H K × List (DMsg LL H K)) :=
  match c.term.injFrom mal r with
  | some q =>
    match c.adq (q, r) with
    | (l, .inr b) :: ms => some (q, (l, .inr b), ms)
    | _ => none
  | none => none

section Sys

variable (w : PartyCorruption H K) (corrupt malicious : H → Bool) (pc : Party H K → Bool)
  (untr : Label H → Bool) (mal : Party H K → Bool) [DecidableEq H] [DecidableEq K]

/-- The queues after an input event: an honest input of a host that is not malicious, or an
adversarial input of a malicious host, is appended to the queue of the host. -/
def concEnqueue (q : H → List LL.Val) : IEvent LL H → H → List LL.Val
  | .inl (h, v) => if malicious h then q else Function.update q h (q h ++ [v])
  | .inr (.advInput h v) => if malicious h then Function.update q h (q h ++ [v]) else q
  | .inr _ => q

/-- The adversary may read a message of label `l` on the channel `(s, r)`: the label is public
(`w.pub`) or an endpoint is corrupt (`pc`), as the router allows. -/
def readOK (s r : Party H K) (l : Label H) : Bool := w.pub l || pc s || pc r

/-- One activation of the concurrent choreography: an input is queued, `activate` declares the
override set, `advValue v` answers the pending binding of the last scheduled party, `step p`
runs one step of `p`, `deliver s r` delivers the first undelivered message on `(s, r)`,
`read s r` does so and outputs the message when the adversary may read it, and `inject s r m`
appends `m` to the adversary queue of `(s, r)` when `s` is malicious. A stuck party does not
step; a party whose next step takes an injected selection (`CConf.injSel`) takes it off the
queue and is stuck from then on. -/
def concStep (st : ConcSt LL H K C) :
    ConcEv LL H K → ConcSt LL H K C × List (ConcOut LL H K C)
  | .ev (.inr (.advValue v)) =>
      match st.focus with
      | none => (st, [])
      | some r =>
        match CConf.step w corrupt pc untr st.ov mal r (some v) st.conf with
        | some (c', o) => ({ st with conf := c' }, o)
        | none => (st, [])
  | .ev e =>
      (⟨⟨st.conf.term, st.conf.envs, concEnqueue malicious st.conf.inq e, st.conf.adq⟩,
        overrideOf e st.ov, st.focus, st.stuck⟩, [])
  | .inject s r m =>
      if mal s then
        ({ st with conf := { st.conf with
          adq := Function.update st.conf.adq (s, r) (st.conf.adq (s, r) ++ [m]) } }, [])
      else (st, [])
  | .step p =>
      if st.stuck p then ({ st with focus := some p }, [])
      else
        match CConf.injSel mal p st.conf with
        | some (q, m, ms) =>
            (⟨{ st.conf with adq := Function.update st.conf.adq (q, p) ms }, st.ov, some p,
              Function.update st.stuck p true⟩, recvInjObs pc q p m)
        | none =>
          match CConf.step w corrupt pc untr st.ov mal p none st.conf with
          | some (c', o) => ({ st with conf := c', focus := some p }, o)
          | none => ({ st with focus := some p }, [])
  | .deliver s r =>
      match st.conf.term.deliverTo s r with
      | some (t', _) => ({ st with conf := { st.conf with term := t' } }, [])
      | none => (st, [])
  | .read s r =>
      match st.conf.term.deliverTo s r with
      | some (t', m) =>
          if readOK w pc s r m.1 then
            ({ st with conf := { st.conf with term := t' } }, [.read s r m])
          else (st, [])
      | none => (st, [])

/-- The initial state of the concurrent run of `s` in the environment `ρ`, the free variables
of `s` having the label `Label.bot`. -/
def concInit (s : CStmt LL H K C) (ρ : Env LL) : ConcSt LL H K C :=
  ⟨⟨RStmt.ofC s (fun _ => Label.bot), fun _ => ρ, fun _ => [], fun _ => []⟩, fun _ => false,
    none, fun _ => false⟩

/-- The concurrent choreography `s` in the environment `ρ` under the party corruption `w`, the
host corruption `corrupt`, `malicious`, the party corruption `pc` of the router, the
overridable labels `untr` and the malicious parties `mal`. -/
noncomputable def choreoConcSysWith (s : CStmt LL H K C) (ρ : Env LL) :
    CatCrypt.Crypto.UCTransparent.Sys (ConcSt LL H K C) (ConcEv LL H K)
      (List (ConcOut LL H K C)) :=
  ⟨concInit s ρ, fun st e => SPComp.pure (concStep w corrupt malicious pc untr mal st e)⟩

end Sys

/-- The concurrent choreography `s` in the environment `ρ` under the attack `A`, parties
labelled by `P`, with the corruption of `choreoSys`; the corrupt parties of the router are
those of the attack on the parties induced by `A` for the idealized hosts of `s`
(`Attack.toParties`), as in `projSys`. No party is malicious in the communications: a malicious
host takes its inputs from the adversary and otherwise follows the choreography. -/
noncomputable def choreoConcSys [DecidableEq H] [DecidableEq K] (P : PartyLabeling H K)
    (A : Attack H) (s : CStmt LL H K C) (ρ : Env LL) :
    CatCrypt.Crypto.UCTransparent.Sys (ConcSt LL H K C) (ConcEv LL H K)
      (List (ConcOut LL H K C)) :=
  choreoConcSysWith (PartyCorruption.ofAttack P A) (fun h => decide (h ∈ A.corrupt))
    (fun h => decide (h ∈ A.malicious))
    (fun p => decide (p ∈ (A.toParties P s.idealKs).corrupt)) (Label.isUntrustedB A)
    (fun _ => false) s ρ

/-! ### Properties of steps -/

section Props

variable (w : PartyCorruption H K) (corrupt : H → Bool) (pc : Party H K → Bool)
  (untr : Label H → Bool) (ov : Var → Bool) (mal : Party H K → Bool) [DecidableEq H]
  [DecidableEq K]

/-- A step does not add parties to the residual. -/
theorem RStmt.stepWith_parties {cc : Bool} {r : Party H K} {a : Option LL.Val}
    {t : RStmt LL H K C} {ρ : Env LL} {q : List LL.Val} {aq : Party H K → List (DMsg LL H K)}
    {y : RRes LL H K C}
    (h : RStmt.stepWith w corrupt pc untr ov mal cc r a t ρ q aq = some y) :
    ∀ x ∈ y.1.parties, x ∈ t.parties := by
  induction t generalizing ρ q aq y with
  | skip => simp [RStmt.stepWith] at h
  | blk p x b lam alt un dv sv body s ihb ihs =>
    simp only [RStmt.stepWith, noAns] at h
    split_ifs at h <;> (repeat' split at h) <;>
      simp only [Option.map_eq_some_iff, reduceCtorEq, Option.some.injEq] at h
    all_goals first
      | (subst h; intro u hu; simp only [RStmt.parties, List.mem_append] at hu ⊢
         rcases hu with ((hu | hu) | hu) | hu
         · tauto
         · exact Or.inl (Or.inl (Or.inr (List.mem_of_mem_erase hu)))
         all_goals tauto)
      | (obtain ⟨z, hz, rfl⟩ := h; intro u hu; have := ihb hz u
         simp only [RStmt.parties, List.mem_append] at hu this ⊢; tauto)
      | (obtain ⟨z, hz, rfl⟩ := h; intro u hu; have := ihs hz u
         simp only [RStmt.parties, List.mem_append] at hu this ⊢; tauto)
  | letAt _ _ _ _ s ih => ?_
  | comm _ _ _ _ _ s ih => ?_
  | sent _ _ _ _ _ _ _ s ih => ?_
  | input _ _ _ s ih => ?_
  | output _ _ s ih => ?_
  | relabel _ _ _ _ _ s ih => ?_
  | ite _ _ _ _ _ s ih => ?_
  all_goals
    simp only [RStmt.stepWith, delayR, noAns, bindAns] at h
    split_ifs at h <;> (repeat' split at h) <;>
      simp only [Option.map_eq_some_iff, reduceCtorEq, Option.some.injEq, false_and,
        exists_false] at h
  all_goals first
    | (obtain ⟨z, hz, rfl⟩ := h; intro u hu; have := ih hz u
       simp only [RStmt.parties, List.mem_cons, List.mem_append] at hu this ⊢; tauto)
    | (obtain ⟨z, -, rfl⟩ := h; intro u hu
       simp only [RStmt.parties, List.mem_cons, List.mem_append] at hu ⊢; tauto)
    | (subst h; intro u hu
       simp only [RStmt.parties, List.mem_cons, List.mem_append, RStmt.parties_ofC,
         mem_selHon, mem_selTargets, List.not_mem_nil] at hu ⊢
       tauto)

/-- A communication step when no party is malicious: the send at the sender, read by the
adversary when the receiver is corrupt, no step at the receiver. -/
theorem RStmt.stepWith_comm_noMal {cc : Bool} {r : Party H K} {a : Option LL.Val} {x : Var}
    {l : Label H} {p p' : Party H K} {c : C} {s : RStmt LL H K C} {ρ : Env LL}
    {q : List LL.Val} {aq : Party H K → List (DMsg LL H K)} :
    RStmt.stepWith w corrupt pc untr ov (fun _ => false) cc r a (.comm x l p p' c s) ρ q aq =
      if r = p then
        match ρ x with
        | none => none
        | some v => noAns a (.sent x l p p' c v false s, ρ, q, aq,
            if pc p' then [.read p p' (l, .inl v)] else [])
      else if r = p' then none
      else delayR cc (.comm x l p p' c)
        (RStmt.stepWith w corrupt pc untr ov (fun _ => false) cc r a s ρ q aq) := by
  rfl

/-- A step on a configuration when no party is malicious. -/
theorem CConf.stepWith_noMal {cc : Bool} {r : Party H K} {a : Option LL.Val}
    {c : CConf LL H K C} :
    CConf.stepWith w corrupt pc untr ov (fun _ => false) cc r a c =
      (RStmt.stepWith w corrupt pc untr ov (fun _ => false) cc r a c.term (c.envs r)
        (partyQ c.inq r) (rcvQ c.adq r)).map fun y =>
        (⟨y.1, Function.update c.envs r y.2.1, setPartyQ c.inq r y.2.2.1,
          setRcvQ c.adq r y.2.2.2.1⟩, y.2.2.2.2) := by
  rfl

/-- A malicious party does not step on a configuration. -/
theorem CConf.stepWith_of_mal {cc : Bool} {r : Party H K} {a : Option LL.Val}
    {c : CConf LL H K C} (hr : mal r = true) :
    CConf.stepWith w corrupt pc untr ov mal cc r a c = none := by
  simp [CConf.stepWith, hr]

/-- With no malicious party, no step takes a message from a malicious sender. -/
@[simp]
theorem RStmt.injFrom_noMal {r : Party H K} {t : RStmt LL H K C} :
    t.injFrom (fun _ => false) r = none := by
  induction t <;> simp_all [RStmt.injFrom]

/-- With no malicious party, no step takes an injected selection. -/
@[simp]
theorem CConf.injSel_noMal {r : Party H K} {c : CConf LL H K C} :
    c.injSel (fun _ => false) r = none := by
  simp [CConf.injSel]

/-- A party that steps is named by the residual. -/
theorem RStmt.mem_parties_of_stepWith {cc : Bool} {r : Party H K} {a : Option LL.Val}
    {t : RStmt LL H K C} {ρ : Env LL} {q : List LL.Val} {aq : Party H K → List (DMsg LL H K)}
    {y : RRes LL H K C}
    (h : RStmt.stepWith w corrupt pc untr ov mal cc r a t ρ q aq = some y) :
    r ∈ t.parties := by
  induction t generalizing ρ q aq y with
  | skip => simp [RStmt.stepWith] at h
  | blk p x b lam alt un dv sv body s ihb ihs =>
    simp only [RStmt.stepWith, noAns] at h
    split_ifs at h <;> (repeat' split at h) <;>
      simp only [Option.map_eq_some_iff, reduceCtorEq, Option.some.injEq] at h
    all_goals (simp only [RStmt.parties, List.mem_append]; tauto)
  | letAt _ _ _ _ s ih => ?_
  | comm _ _ _ _ _ s ih => ?_
  | sent _ _ _ _ _ _ _ s ih => ?_
  | input _ _ _ s ih => ?_
  | output _ _ s ih => ?_
  | relabel _ _ _ _ _ s ih => ?_
  | ite _ _ _ _ _ s ih => ?_
  all_goals
    simp only [RStmt.stepWith, delayR, noAns, bindAns] at h
    split_ifs at h <;> (repeat' split at h) <;>
      simp only [Option.map_eq_some_iff, reduceCtorEq, Option.some.injEq, false_and,
        exists_false] at h
  all_goals first
    | (obtain ⟨z, hz, rfl⟩ := h; have := ih hz
       simp only [RStmt.parties, List.mem_cons, List.mem_append]; tauto)
    | (simp only [RStmt.parties, List.mem_cons, List.mem_append]; tauto)

/-- Clearing the saved environment of a party that saved none leaves the block unchanged. -/
theorem update_update_none_of_ne {α β : Type} [DecidableEq α] {p r : α} (h : r ≠ p) (v : β) :
    Function.update (Function.update (fun _ => (none : Option β)) p (some v)) r none =
      Function.update (fun _ => none) p (some v) := by
  funext u
  by_cases hu : u = r
  · subst hu; simp [Function.update_of_ne h]
  · simp [Function.update_of_ne hu]

/-- The diamond property of concurrent steps on residuals: steps of distinct parties, each
from its own environment and queue, commute and keep their results. -/
theorem RStmt.cstep_diamond {r r' : Party H K} (hne : r ≠ r') {a a' : Option LL.Val}
    {t : RStmt LL H K C} {ρ ρ' : Env LL} {q q' : List LL.Val}
    {aq aq' : Party H K → List (DMsg LL H K)} {y y' : RRes LL H K C}
    (h₁ : RStmt.cstep w corrupt pc untr ov mal r a t ρ q aq = some y)
    (h₂ : RStmt.cstep w corrupt pc untr ov mal r' a' t ρ' q' aq' = some y') :
    ∃ t'', RStmt.cstep w corrupt pc untr ov mal r' a' y.1 ρ' q' aq' = some (t'', y'.2) ∧
      RStmt.cstep w corrupt pc untr ov mal r a y'.1 ρ q aq = some (t'', y.2) := by
  induction t generalizing ρ ρ' q q' aq aq' y y' with
  | skip => simp [RStmt.stepWith] at h₁
  | blk p x b lam alt un dv sv body s ihb ihs =>
    have hne' : r' ≠ r := Ne.symm hne
    simp only [RStmt.cstep, RStmt.stepWith, Bool.true_or, ite_true, noAns] at h₁ h₂ ihb ihs ⊢
    split_ifs at h₁ with hA hU hB <;> split_ifs at h₂ with hA' hU' hB'
    all_goals
      (repeat' split at h₁) <;> (repeat' split at h₂) <;>
        simp only [Option.map_eq_some_iff, reduceCtorEq, Option.some.injEq] at h₁ h₂
    all_goals
      (try obtain ⟨z, hz, rfl⟩ := h₁)
      (try obtain ⟨z', hz', rfl⟩ := h₂)
    -- both receive the selection
    · refine ⟨.blk p x b lam alt un ((dv.erase r).erase r')
        (Function.update (Function.update sv r (some ρ)) r' (some ρ')) body s, ?_, ?_⟩ <;>
        simp [RStmt.stepWith, noAns, List.mem_erase_of_ne hne, List.mem_erase_of_ne hne',
          hA, hA', Function.update_comm hne, List.erase_comm r r']
    -- `r` receives, `r'` steps in the branch
    · refine ⟨.blk p x b lam alt un (dv.erase r) (Function.update sv r (some ρ)) z'.1 s,
        ?_, ?_⟩ <;>
        simp [RStmt.stepWith, noAns, List.mem_erase_of_ne hne', hA, hA', hU', hB', hz']
    -- `r` receives, `r'` steps in the continuation
    · refine ⟨.blk p x b lam alt un (dv.erase r)
        (Function.update (Function.update sv r (some ρ)) r' none) body z'.1, ?_, ?_⟩ <;>
        simp [RStmt.stepWith, noAns, List.mem_erase_of_ne hne', hA, hA', hU', hB', hz',
          Function.update_of_ne hne', Function.update_comm hne]
    -- `r` steps in the branch, `r'` receives
    · refine ⟨.blk p x b lam alt un (dv.erase r') (Function.update sv r' (some ρ')) z.1 s,
        ?_, ?_⟩ <;>
        simp [RStmt.stepWith, noAns, List.mem_erase_of_ne hne, hA, hA', hU, hB, hz]
    -- both step in the branch
    · obtain ⟨t, e₁, e₂⟩ := ihb hz hz'
      have m₁ := RStmt.mem_parties_of_stepWith w corrupt pc untr ov mal e₁
      have m₂ := RStmt.mem_parties_of_stepWith w corrupt pc untr ov mal e₂
      refine ⟨.blk p x b lam alt un dv sv t s, ?_, ?_⟩ <;>
        simp [RStmt.stepWith, hA, hA', hU, hU', m₁, m₂, e₁, e₂]
    -- `r` steps in the branch, `r'` in the continuation
    · have m : r' ∉ z.1.parties := fun hm =>
        hB' (RStmt.stepWith_parties w corrupt pc untr ov mal hz _ hm)
      refine ⟨.blk p x b lam alt un dv (Function.update sv r' none) z.1 z'.1, ?_, ?_⟩ <;>
        simp [RStmt.stepWith, hA, hA', hU, hU', hB, m, hz, hz']
    -- `r` steps in the continuation, `r'` receives
    · refine ⟨.blk p x b lam alt un (dv.erase r')
        (Function.update (Function.update sv r none) r' (some ρ')) body z.1, ?_, ?_⟩ <;>
        simp [RStmt.stepWith, noAns, List.mem_erase_of_ne hne, hA, hA', hU, hB, hz,
          Function.update_of_ne hne, Function.update_comm hne]
    -- `r` steps in the continuation, `r'` in the branch
    · have m : r ∉ z'.1.parties := fun hm =>
        hB (RStmt.stepWith_parties w corrupt pc untr ov mal hz' _ hm)
      refine ⟨.blk p x b lam alt un dv (Function.update sv r none) z'.1 z.1, ?_, ?_⟩ <;>
        simp [RStmt.stepWith, hA, hA', hU, hU', hB', m, hz, hz']
    -- both step in the continuation
    · obtain ⟨t, e₁, e₂⟩ := ihs hz hz'
      refine ⟨.blk p x b lam alt un dv (Function.update (Function.update sv r none) r' none)
        body t, ?_, ?_⟩ <;>
        simp [RStmt.stepWith, hA, hA', hU, hU', hB, hB', e₁, e₂, Function.update_of_ne hne,
          Function.update_of_ne hne', Function.update_comm hne]
  | letAt _ _ _ _ s ih => ?_
  | comm _ _ _ _ _ s ih => ?_
  | sent _ _ _ _ _ _ _ s ih => ?_
  | input _ _ _ s ih => ?_
  | output _ _ s ih => ?_
  | relabel _ _ _ _ _ s ih => ?_
  | ite _ _ _ _ _ s ih => ?_
  all_goals
    simp only [RStmt.cstep, RStmt.stepWith, delayR, ite_true] at h₁ h₂ ⊢
    split_ifs at h₁ with hr₁ <;> split_ifs at h₂ with hr₂
  all_goals first
    | exact absurd (hr₁.trans hr₂.symm) hne
    | skip
  all_goals
    try simp only [noAns, bindAns] at h₁ h₂
    (repeat' split at h₁) <;> (repeat' split at h₂) <;>
      try simp only [Option.map_eq_some_iff, reduceCtorEq, Option.some.injEq, false_and,
        exists_false] at h₁ h₂
  all_goals
    (try obtain ⟨z₁, hz₁, rfl⟩ := h₁)
    (try obtain ⟨z₂, hz₂, rfl⟩ := h₂)
  all_goals first
    | (obtain ⟨t'', e₁, e₂⟩ := ih hz₁ hz₂
       clear ih
       simp only [RStmt.cstep] at e₁ e₂
       refine ⟨?_, ?_, ?_⟩
       rotate_left
       all_goals (simp only [RStmt.stepWith, delayR, ite_true, Option.map_some, *]; try rfl))
    | (clear ih
       refine ⟨?_, ?_, ?_⟩
       rotate_left
       all_goals
         (simp only [RStmt.stepWith, delayR, ite_true, Option.map_some, noAns, bindAns,
           ite_false, *]
          try rfl
          try (split <;> simp_all [mem_selHon, mem_selTargets, RStmt.parties_ofC,
            update_update_none_of_ne] <;> rfl)))
    | (clear ih; exfalso; subst_vars; simp_all)

/-- A sequential step is a concurrent step (rule S-Sequential). -/
theorem RStmt.sstep_cstep {r : Party H K} {a : Option LL.Val} {t : RStmt LL H K C}
    {ρ : Env LL} {q : List LL.Val} {aq : Party H K → List (DMsg LL H K)} {y : RRes LL H K C}
    (h : RStmt.sstep w corrupt pc untr ov mal r a t ρ q aq = some y) :
    RStmt.cstep w corrupt pc untr ov mal r a t ρ q aq = some y := by
  induction t generalizing ρ q aq y with
  | blk p x b lam alt un dv sv body s ihb ihs =>
    simp only [RStmt.sstep, RStmt.cstep, RStmt.stepWith, Bool.true_or, ite_true] at h ⊢
    split_ifs at h ⊢
    · exact h
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      have := ihb hz
      simp only [RStmt.cstep] at this
      rw [this]; rfl
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      have := ihs hz
      simp only [RStmt.cstep] at this
      rw [this]; rfl
  | skip => simp [RStmt.stepWith] at h
  | _ =>
    simp only [RStmt.sstep, RStmt.cstep, RStmt.stepWith, delayR] at h ⊢
    split_ifs at h ⊢
    all_goals first | exact h | contradiction

/-- **Diamond.** Concurrent steps of distinct parties on a configuration commute: the two
orders end in the same configuration, each step keeping its outputs. -/
theorem CConf.conc_step_diamond {r r' : Party H K} (hne : r ≠ r') {a a' : Option LL.Val}
    {c c₁ c₂ : CConf LL H K C} {o₁ o₂ : List (ConcOut LL H K C)}
    (h₁ : CConf.step w corrupt pc untr ov mal r a c = some (c₁, o₁))
    (h₂ : CConf.step w corrupt pc untr ov mal r' a' c = some (c₂, o₂)) :
    ∃ d, CConf.step w corrupt pc untr ov mal r' a' c₁ = some (d, o₂) ∧
      CConf.step w corrupt pc untr ov mal r a c₂ = some (d, o₁) := by
  simp only [CConf.step, CConf.stepWith] at h₁ h₂ ⊢
  split_ifs at h₁ with hm₁
  split_ifs at h₂ with hm₂
  obtain ⟨y, hy, hy'⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨y', hy₂, hy₂'⟩ := Option.map_eq_some_iff.mp h₂
  simp only [Prod.mk.injEq] at hy' hy₂'
  obtain ⟨rfl, rfl⟩ := hy'
  obtain ⟨rfl, rfl⟩ := hy₂'
  obtain ⟨t'', e₁, e₂⟩ := RStmt.cstep_diamond w corrupt pc untr ov mal hne hy hy₂
  refine ⟨⟨t'', Function.update (Function.update c.envs r y.2.1) r' y'.2.1,
    setPartyQ (setPartyQ c.inq r y.2.2.1) r' y'.2.2.1,
    setRcvQ (setRcvQ c.adq r y.2.2.2.1) r' y'.2.2.2.1⟩, ?_, ?_⟩
  · simp only [RStmt.cstep] at e₁
    simp only [hm₂, Bool.false_eq_true, ite_false]
    rw [Function.update_of_ne (Ne.symm hne), partyQ_setPartyQ_ne _ hne,
      rcvQ_setRcvQ_ne _ hne, e₁]
    rfl
  · simp only [RStmt.cstep] at e₂
    simp only [hm₁, Bool.false_eq_true, ite_false]
    rw [Function.update_of_ne hne, partyQ_setPartyQ_ne _ (Ne.symm hne),
      rcvQ_setRcvQ_ne _ (Ne.symm hne), e₂]
    simp only [Option.map_some, Function.update_comm hne, setPartyQ_comm _ hne,
      setRcvQ_comm _ hne]

/-- **Sequential steps are concurrent.** A step of the sequential semantics is a step of the
concurrent semantics, with the same result. -/
theorem CConf.seq_step_conc {r : Party H K} {a : Option LL.Val} {c c' : CConf LL H K C}
    {o : List (ConcOut LL H K C)}
    (h : CConf.seqStep w corrupt pc untr ov mal r a c = some (c', o)) :
    CConf.step w corrupt pc untr ov mal r a c = some (c', o) := by
  simp only [CConf.seqStep, CConf.step, CConf.stepWith] at h ⊢
  split_ifs at h ⊢ with hm
  obtain ⟨z, hz, hz'⟩ := Option.map_eq_some_iff.mp h
  have hc := RStmt.sstep_cstep w corrupt pc untr ov mal hz
  simp only [RStmt.cstep] at hc
  rw [hc]
  exact congrArg some hz'

end Props

end CatCrypt.SecureSynthesis
