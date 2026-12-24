/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.InstrChoreo

/-!
# Concurrent, adversarial projection over an instrument monad

The concurrent choreography over an instrument signature `S : InstrSig T`, the distributed
system of its projections behind a router, and the projection theorem between them.

A concurrent choreography is a list of statements over party-local stores (`CAct`): a placed
action whose outcome is bound, a told value, a handover of a footprint. Its residual
(`RItem`) records the stage of each message: in flight, delivered, lost, received.

A choreography with conditionals (`CStm`) adds the conditional `ite p b sel c₁ c₂`: the decider
`p` evaluates the guard `b` on its store and sends the branch as a selection to the parties of
`sel`. Knowledge of choice (`knows`, a conjunct of `CStm.WF`) states that every party of the
branches is the decider or a party of `sel`. The projection of a conditional is flat code: a
branch action (`LAct.lif` at the decider, `LAct.lsel` at a party of `sel`), the code of the first
branch, a skip of the code of the second, and the code of the second. The residual stays a list:
at its decision the conditional is replaced by the selections in flight, the statements of the
branch taken and, after the first branch, the skips of the second (`decided`); a selection of
the second branch holds the code of the first, which its receiver skips at the receipt. An
undecided conditional blocks its decider and the parties of its selection. A malicious decider
does not decide, and a selection injected on its behalf is not accepted: its receivers stay
blocked. A conditional without knowledge of choice is not decided. A party
runs the first residual item that involves it, so statements of distinct parties are run in
the order the scheduler chooses. The adversary schedules the parties, delivers, reads and
drops messages in flight, injects messages on behalf of malicious parties and applies placed
actions. A read of a handover is an interception: the message leaves the channel and the
channel is cut.

## Main definitions

* `SysH`, `EnvH`, `viewH`, `ObsEqH`, `StepRelH`: reactive systems over `T`, observational
  equality against environments in `T`, and step relations.
* `CAct`, `RItem`, `CSt`, `CSt.step`, `concSys`: the concurrent choreography.
* `LAct`, `rproj`, `DSt`, `DSt.step`, `distSys`: the projections and the router.
* `CStm`, `CStm.lproj`, `knows`, `CStm.WF`, `decided`, `concSysC`, `distSysC`: choreographies
  with conditionals, their projection, knowledge of choice and the two systems; `concSysR`,
  `distSysR`: the two systems from a residual.
* `ConcRel`: the relation between the two states.
* `IRw`, `TStep`: the structure of the step of a residual.
* `CSt.PCase`: the cases of a step of a party.
* `OwnedR`, `CSt.nextFoot`: ownership of the residual and the footprint of a party's next
  action.

## Main results

* `obsEqH_of_stepRelH`: a step relation gives observational equality.
* `stepRelH_dist_conc`, `distSys_obsEq_concSys`: the projection theorem (Acay, Gancher,
  Recto, Myers, CSF 2024, Thm VII.1, over an instrument monad).
* `stepRelH_dist_concR`, `stepRelH_dist_concC`, `distSys_obsEq_concSysC`: the projection
  theorem from every residual and for choreographies with conditionals under knowledge of
  choice.
* `CSt.step_tstep`, `pstep_rel_tstep`: every event is a structural step of the residual,
  also along the relation between the two systems.
* `CSt.pstep_diamond`, `CSt.adv_pstep_diamond`, `CSt.nextFoot_disj`: steps of distinct parties
  commute, from `InstrSig.place_comm` and ownership (out-of-order execution in Montesi,
  *Introduction to Choreographies*, ch. 4; linear ownership in Qoreo).
* `ownedR_step`: every event preserves ownership of the residual.
* `concSys_sched_run`: the schedule in the order of the choreography is the centralised
  run.

## References

* C. Acay, J. Gancher, R. Recto, A. Myers, *Secure synthesis of distributed cryptographic
  applications*, CSF 2024, Thm VII.1 and the lemma on projection to the asynchronous
  choreography: `stepRelH_dist_conc`.
* L. Cruz-Filipe, F. Montesi, M. Peressotti, *A Formal Theory of Choreographic Programming*,
  J. Autom. Reasoning 67 (2023); F. Montesi, *Introduction to Choreographies*, CUP 2023, ch. 4:
  out-of-order execution of choreographies (`CSt.pstep_diamond`, `concSys_sched_run`);
  knowledge of choice and selections (`knows`, `CStm.lproj`).
* J. Paykin, Baldasty, J. Near, C. Skalka, Qoreo: ownership of qubits (`OwnedR`).
* D. Unruh, *Universally composable quantum multi-party computation*, EUROCRYPT 2010: the
  quantum network adversary.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Instr.Conc

/-! ## Reactive systems over a monad -/

/-- A reactive system over the monad `T`: an initial state and one activation per event. -/
structure SysH (T : Type → Type) (τ E O : Type) where
  /-- The initial state. -/
  init : τ
  /-- One activation. -/
  step : E → StateT τ T O

/-- An environment over the monad `T`: the choice of the next event and the observation of an
output, both computations of `T`. -/
structure EnvH (T : Type → Type) (ζ E O : Type) where
  /-- The choice of the next event. -/
  next : ζ → T (ζ × E)
  /-- The observation of an output. -/
  obs : ζ → O → T ζ

variable {T : Type → Type} [Monad T] {τ υ ζ E O : Type}

/-- The state of the environment `Z` after `n` activations of `X` from the state `t`. -/
def viewH (X : SysH T τ E O) (Z : EnvH T ζ E O) : ℕ → ζ → τ → T ζ
  | 0, z, _ => pure z
  | n + 1, z, t => Z.next z >>= fun a => (X.step a.2).run t >>= fun b =>
      Z.obs a.1 b.1 >>= fun z' => viewH X Z n z' b.2

/-- Observational equality: every environment over `T` has the same view of the two systems
after every number of activations. -/
def ObsEqH (X : SysH T τ E O) (Y : SysH T υ E O) : Prop :=
  ∀ (ζ : Type) (Z : EnvH T ζ E O) (n : ℕ) (z : ζ), viewH X Z n z X.init = viewH Y Z n z Y.init

/-- A step relation: from related states the two systems run the same computation of `T` and
then return equal outputs and related states. -/
def StepRelH (X : SysH T τ E O) (Y : SysH T υ E O) (rel : τ → υ → Prop) : Prop :=
  ∀ t u e, rel t u → ∃ (ι : Type) (m : T ι) (o : ι → O) (t' : ι → τ) (u' : ι → υ),
    (X.step e).run t = m >>= (fun i => pure (o i, t' i)) ∧
    (Y.step e).run u = m >>= (fun i => pure (o i, u' i)) ∧ ∀ i, rel (t' i) (u' i)

/-- Views from related states are equal. -/
theorem viewH_eq_of_stepRelH [LawfulMonad T] {X : SysH T τ E O} {Y : SysH T υ E O}
    {rel : τ → υ → Prop} (h : StepRelH X Y rel) (Z : EnvH T ζ E O) :
    ∀ n z t u, rel t u → viewH X Z n z t = viewH Y Z n z u := by
  intro n
  induction n with
  | zero => intro z t u _; rfl
  | succ n ih =>
    intro z t u hr
    simp only [viewH]
    congr 1
    funext a
    obtain ⟨ι, m, o, t', u', h1, h2, h3⟩ := h t u a.2 hr
    rw [h1, h2]
    simp only [bind_assoc, pure_bind]
    congr 1
    funext i
    congr 1
    funext z'
    exact ih _ _ _ (h3 i)

/-- **A step relation gives observational equality.** -/
theorem obsEqH_of_stepRelH [LawfulMonad T] {X : SysH T τ E O} {Y : SysH T υ E O}
    {rel : τ → υ → Prop} (h0 : rel X.init Y.init) (h : StepRelH X Y rel) : ObsEqH X Y :=
  fun _ Z n z => viewH_eq_of_stepRelH h Z n z _ _ h0

/-- A pure step from related states is a step relation instance. -/
theorem stepRelH_pure [LawfulMonad T] {rel : τ → υ → Prop} (o : O) {t : τ} {u : υ}
    (h : rel t u) :
    ∃ (ι : Type) (m : T ι) (o' : ι → O) (t' : ι → τ) (u' : ι → υ),
      (pure (o, t) : T (O × τ)) = m >>= (fun i => pure (o' i, t' i)) ∧
      (pure (o, u) : T (O × υ)) = m >>= (fun i => pure (o' i, u' i)) ∧
        ∀ i, rel (t' i) (u' i) :=
  ⟨PUnit, pure (), fun _ => o, fun _ => t, fun _ => u, by simp, by simp, fun _ => h⟩

/-! ## The concurrent choreography -/

/-- The statements of a concurrent choreography over party-local stores `V → ℕ`. -/
inductive CAct (S : InstrSig T) (P V : Type) : Type where
  /-- Party `p` applies an action on the footprint `s`, chosen from its store, and binds the
  outcome to `x`. -/
  | op (p : P) (s : S.Foot) (a : (V → ℕ) → S.Act s) (x : V)
  /-- Party `p` tells a value of its store to party `r`, which binds it to `x`. -/
  | tell (p r : P) (e : (V → ℕ) → ℕ) (x : V)
  /-- Party `p` hands the footprint `s` over to party `r`. -/
  | xfer (p r : P) (s : S.Foot)

/-- The stage of a message: in flight, delivered to the inbox of its receiver, lost (dropped
or intercepted), or received. -/
inductive Stage : Type where
  /-- Sent and not delivered. -/
  | fly
  /-- Delivered and not received. -/
  | inb
  /-- Dropped or intercepted: the receiver waits for ever. -/
  | lost
  /-- Received. -/
  | done
  deriving DecidableEq

/-- The local actions of a projected party. -/
inductive LAct (S : InstrSig T) (P V : Type) : Type where
  /-- A placed action. -/
  | lop (s : S.Foot) (a : (V → ℕ) → S.Act s) (x : V)
  /-- The sending of a payload to `r`. -/
  | lsend (r : P) (m : (V → ℕ) → IPay S)
  /-- The receipt of a message from `q`. -/
  | lrecv (q : P) (x : Option V)
  /-- A branch on the guard `b` of the store: the branch taken is sent as a selection to every
  party of `sel`, and the next `n` actions are skipped when the guard is false. -/
  | lif (b : (V → ℕ) → Bool) (sel : List P) (n : ℕ)
  /-- The receipt of a selection from `q`: the next `n` actions are skipped at the selection of
  the second branch. -/
  | lsel (q : P) (n : ℕ)

/-- The statements of a concurrent choreography with conditionals: a statement of `CAct`, or a
conditional that party `p` decides by the guard `b` of its store and announces by a selection
to the parties of `sel`. -/
inductive CStm (S : InstrSig T) (P V : Type) : Type where
  /-- A communication or a placed action. -/
  | act (a : CAct S P V)
  /-- The conditional of the decider `p` with the branches `c₁` (guard true) and `c₂`. -/
  | ite (p : P) (b : (V → ℕ) → Bool) (sel : List P) (c₁ c₂ : List (CStm S P V))

/-- The items of a residual choreography: a statement not yet run, a message at a stage, a
conditional not yet decided, a selection at a stage, or the end of the first branch of a decided
conditional at a party. -/
inductive RItem (S : InstrSig T) (P V : Type) : Type where
  /-- A statement not yet run. -/
  | act (c : CAct S P V)
  /-- The message `m` from `q` to `r` at the stage `g`, bound to `x` at its receipt. -/
  | msg (g : Stage) (q r : P) (m : IPay S) (x : Option V)
  /-- A conditional not yet decided. -/
  | ite (p : P) (b : (V → ℕ) → Bool) (sel : List P) (c₁ c₂ : List (CStm S P V))
  /-- The selection of the branch `b` from the decider `q` to `r` at the stage `g`. The program
  of `r` skips `n` actions at the second branch; `dead` is the code of `r` that a selection of
  the second branch skips. -/
  | smsg (g : Stage) (q r : P) (b : Bool) (n : ℕ) (dead : List (LAct S P V))
  /-- Party `r` has the code `k` of the second branch of a conditional decided for the first
  branch still in its program, and skips it. -/
  | jmp (r : P) (k : List (LAct S P V))

variable {S : InstrSig T} {P V : Type}

/-- The payload is a handover. -/
def IPay.isRes : IPay S → Bool
  | .res _ => true
  | _ => false

/-- The endpoints and the binder of a communication. -/
def CAct.ends : CAct S P V → Option (P × P × Option V)
  | .op .. => none
  | .tell q r _ x => some (q, r, some x)
  | .xfer q r _ => some (q, r, none)

/-- The payload a communication sends from the store `σ` of its sender. -/
def CAct.pay (σ : V → ℕ) : CAct S P V → IPay S
  | .op .. => .tok
  | .tell _ _ e _ => .val (e σ)
  | .xfer _ _ s => .res s

/-- No communication of the choreography has equal endpoints. -/
def NoSelf (c : List (CAct S P V)) : Prop :=
  ∀ a ∈ c, ∀ q r x, a.ends = some (q, r, x) → q ≠ r

variable [DecidableEq P] [DecidableEq V]

/-- The stores after party `p` binds `n` to `x`. -/
def bindAt (σ : P → V → ℕ) (p : P) (x : Option V) (n : ℕ) : P → V → ℕ :=
  match x with
  | some x => Function.update σ p (Function.update (σ p) x n)
  | none => σ

/-- **Projection** of a statement at party `p`. -/
def CAct.lproj (p : P) : CAct S P V → List (LAct S P V)
  | .op q s a x => if p = q then [.lop s a x] else []
  | .tell q r e x => (if p = q then [.lsend r fun σ => .val (e σ)] else []) ++
      (if p = r then [.lrecv q (some x)] else [])
  | .xfer q r s => (if p = q then [.lsend r fun _ => .res s] else []) ++
      (if p = r then [.lrecv q none] else [])

/-- The unconditional skip of the next `n` actions. -/
def LAct.ljmp (n : ℕ) : LAct S P V := .lif (fun _ => false) [] n

/-- The payload of the selection of a branch. -/
def selPay (b : Bool) : IPay S := .val (if b then 1 else 0)

mutual
/-- **Projection** of a statement with conditionals at party `q`. The decider of a conditional
branches on its guard and a party of the selection on the selection it receives; the code of the
first branch ends with a skip of the code of the second. A party that is neither has the code of
both branches, which is empty for a conditional with knowledge of choice (`CStm.WF`). -/
def CStm.lproj (q : P) : CStm S P V → List (LAct S P V)
  | .act a => a.lproj q
  | .ite p b sel c₁ c₂ =>
      if q = p then
        .lif b sel ((CStm.lprojs q c₁).length + 1) ::
          (CStm.lprojs q c₁ ++ .ljmp (CStm.lprojs q c₂).length :: CStm.lprojs q c₂)
      else if q ∈ sel then
        .lsel p ((CStm.lprojs q c₁).length + 1) ::
          (CStm.lprojs q c₁ ++ .ljmp (CStm.lprojs q c₂).length :: CStm.lprojs q c₂)
      else CStm.lprojs q c₁ ++ CStm.lprojs q c₂
/-- Projection of a list of statements with conditionals at party `q`. -/
def CStm.lprojs (q : P) : List (CStm S P V) → List (LAct S P V)
  | [] => []
  | s :: c => CStm.lproj q s ++ CStm.lprojs q c
end

/-- The parties of a statement. -/
def CAct.parts : CAct S P V → List P
  | .op p _ _ _ => [p]
  | .tell p r _ _ => [p, r]
  | .xfer p r _ => [p, r]

mutual
/-- The parties of a statement with conditionals. -/
def CStm.parts : CStm S P V → List P
  | .act a => a.parts
  | .ite p _ sel c₁ c₂ => p :: sel ++ (CStm.partsL c₁ ++ CStm.partsL c₂)
/-- The parties of a list of statements with conditionals. -/
def CStm.partsL : List (CStm S P V) → List P
  | [] => []
  | s :: c => CStm.parts s ++ CStm.partsL c
end

/-- **Knowledge of choice**: every party of the branches of a conditional is its decider or a
party of its selection, so every party involved in a branch is told the choice. -/
def knows (p : P) (sel : List P) (c₁ c₂ : List (CStm S P V)) : Bool :=
  (CStm.partsL c₁ ++ CStm.partsL c₂).all fun q => decide (q = p ∨ q ∈ sel)

mutual
/-- The statement is well formed: the endpoints of a communication are distinct; the parties
of the selection of a conditional are distinct and are not its decider, and the conditional
has knowledge of choice (`knows`). -/
def CStm.WF : CStm S P V → Prop
  | .act a => ∀ q r x, a.ends = some (q, r, x) → q ≠ r
  | .ite p _ sel c₁ c₂ => sel.Nodup ∧ p ∉ sel ∧ knows p sel c₁ c₂ = true ∧
      CStm.WFs c₁ ∧ CStm.WFs c₂
/-- Every statement of the list is well formed. -/
def CStm.WFs : List (CStm S P V) → Prop
  | [] => True
  | s :: c => CStm.WF s ∧ CStm.WFs c
end

/-- The residual item of a statement not yet run. -/
def CStm.item : CStm S P V → RItem S P V
  | .act a => .act a
  | .ite p b sel c₁ c₂ => .ite p b sel c₁ c₂

/-- Projection of a residual item at party `p`: a message or a selection not yet received is
a receipt at its receiver. -/
def RItem.lproj (p : P) : RItem S P V → List (LAct S P V)
  | .act c => c.lproj p
  | .msg g q r _ x => if g ≠ .done ∧ p = r then [.lrecv q x] else []
  | .ite q b sel c₁ c₂ => CStm.lproj p (.ite q b sel c₁ c₂)
  | .smsg g q r _ n dead => if g ≠ .done ∧ p = r then .lsel q n :: dead else []
  | .jmp r k => if p = r then .ljmp k.length :: k else []

/-- Projection of a residual choreography at party `p`. -/
def rproj (p : P) (t : List (RItem S P V)) : List (LAct S P V) :=
  t.flatMap (RItem.lproj p)

/-- The first element that satisfies `f`, with the elements before and after it. -/
def splitP {α : Type} (f : α → Bool) : List α → Option (List α × α × List α)
  | [] => none
  | a :: l => if f a then some ([], a, l) else (splitP f l).map fun x => (a :: x.1, x.2.1, x.2.2)

/-- The item involves party `p`: its projection at `p` is not empty. -/
def RItem.blocks (p : P) (it : RItem S P V) : Bool := !(it.lproj p).isEmpty

/-- The item is a message from `s` to `r` that is not delivered. -/
def RItem.openOn (s r : P) : RItem S P V → Bool
  | .msg g q r' _ _ => (g = .fly ∨ g = .lost) ∧ q = s ∧ r' = r
  | .smsg g q r' _ _ _ => (g = .fly ∨ g = .lost) ∧ q = s ∧ r' = r
  | _ => false

/-- The state of the concurrent choreography: the residual, the stores and the queues of the
messages injected on behalf of malicious senders. -/
structure CSt (S : InstrSig T) (P V : Type) where
  /-- The residual choreography. -/
  term : List (RItem S P V)
  /-- The stores of the parties. -/
  store : P → V → ℕ
  /-- The injected messages of each channel. -/
  adq : P × P → List (IPay S)

/-- The capabilities of the adversary: the malicious parties, the channels it reads and the
channels it drops on. -/
structure Caps (P : Type) where
  /-- The malicious parties. -/
  mal : P → Bool
  /-- The channels the adversary reads. -/
  canRead : P → P → Bool
  /-- The channels the adversary drops on. -/
  canDrop : P → P → Bool

/-- The events of both systems: the scheduling of a party, the delivery, the reading and the
dropping of the first message in flight on a channel, the injection of a message on behalf of
a malicious sender, and a placed action of the adversary. -/
inductive CEv (S : InstrSig T) (P : Type) : Type where
  /-- Run one step of party `p`. -/
  | step (p : P)
  /-- Deliver the first message in flight from `s` to `r`. -/
  | deliver (s r : P)
  /-- Read the first message in flight from `s` to `r`: a value is copied and delivered, a
  handover is intercepted. -/
  | read (s r : P)
  /-- Drop the first message in flight from `s` to `r` and cut the channel. -/
  | drop (s r : P)
  /-- Inject `m` on the channel from the malicious party `s` to `r`. -/
  | inject (s r : P) (m : IPay S)
  /-- The adversary applies the action `a` on the footprint `s`. -/
  | adv (s : S.Foot) (a : S.Act s)

/-- The observations of the adversary: a message read on a channel, the outcome of one of its
actions. -/
inductive Obs (S : InstrSig T) (P : Type) : Type where
  /-- The message `m` read on the channel from `s` to `r`. -/
  | saw (s r : P) (m : IPay S)
  /-- The outcome of an action of the adversary. -/
  | outc (n : ℕ)

/-- The items that replace a conditional of the decider `p` at its decision for the branch
`bit`: the selections in flight to the parties of `sel`, the statements of the branch and, after
the first branch, the skips of the code of the second at the decider and the parties of `sel`.
A selection of the second branch holds the code of the first, which its receiver skips. -/
def decided (p : P) (bit : Bool) (sel : List P) (c₁ c₂ : List (CStm S P V)) :
    List (RItem S P V) :=
  if bit then
    sel.map (fun r => .smsg .fly p r true ((CStm.lprojs r c₁).length + 1) []) ++
      c₁.map CStm.item ++ (p :: sel).map (fun r => .jmp r (CStm.lprojs r c₂))
  else
    sel.map (fun r => .smsg .fly p r false ((CStm.lprojs r c₁).length + 1)
      (CStm.lprojs r c₁ ++ [.ljmp (CStm.lprojs r c₂).length])) ++ c₂.map CStm.item

/-- One step of party `p` in the concurrent choreography: the first item that involves `p` is
run. An action is placed and its outcome bound; a communication of the sender `p` goes in
flight; a delivered message is received; a communication from a malicious sender takes the
first injected message of its channel; the decider of a conditional with knowledge of choice
decides it by its guard (`decided`), and the other parties of the conditional wait; a delivered
selection is received; the skip of a second branch is taken. A malicious party does not
step. -/
def CSt.pstep (cap : Caps P) (p : P) (c : CSt S P V) : T (List (Obs S P) × CSt S P V) :=
  if cap.mal p then pure ([], c)
  else
    match splitP (RItem.blocks p) c.term with
    | some (pre, .act (.op _ s a x), post) =>
        S.place s (a (c.store p)) >>= fun n =>
          pure ([], { c with term := pre ++ post, store := bindAt c.store p (some x) n })
    | some (pre, .act a, post) =>
        match a.ends with
        | some (q, r, x) =>
            if p = q then
              pure ([], { c with term := pre ++ .msg .fly q r (a.pay (c.store p)) x :: post })
            else if cap.mal q then
              match c.adq (q, p) with
              | m :: ms => pure ([], ⟨pre ++ .msg .done q r m x :: post,
                  bindAt c.store p x m.valOf, Function.update c.adq (q, p) ms⟩)
              | [] => pure ([], c)
            else pure ([], c)
        | none => pure ([], c)
    | some (pre, .msg .inb q r m x, post) =>
        pure ([], { c with term := pre ++ .msg .done q r m x :: post,
                           store := bindAt c.store p x m.valOf })
    | some (pre, .ite q b sel c₁ c₂, post) =>
        if p = q then
          if knows p sel c₁ c₂ then
            pure ([], { c with term := pre ++ decided p (b (c.store p)) sel c₁ c₂ ++ post })
          else pure ([], c)
        else pure ([], c)
    | some (pre, .smsg .inb q r b n dead, post) =>
        pure ([], { c with term := pre ++ .smsg .done q r b n dead :: post })
    | some (pre, .jmp _ _, post) => pure ([], { c with term := pre ++ post })
    | _ => pure ([], c)

/-- The residual after the first undelivered message from `s` to `r`, when it is in flight,
moves to the stage `g`, with its payload. -/
def moveOpen (s r : P) (g : IPay S → Stage) (t : List (RItem S P V)) :
    Option (List (RItem S P V) × IPay S) :=
  match splitP (RItem.openOn s r) t with
  | some (pre, .msg .fly q r' m x, post) => some (pre ++ .msg (g m) q r' m x :: post, m)
  | some (pre, .smsg .fly q r' b n dead, post) =>
      some (pre ++ .smsg (g (selPay b)) q r' b n dead :: post, selPay b)
  | _ => none

/-- **One activation of the concurrent choreography.** -/
def CSt.step (cap : Caps P) : CEv S P → StateT (CSt S P V) T (List (Obs S P))
  | .step p => fun c => c.pstep cap p
  | .deliver s r => fun c => pure (match moveOpen s r (fun _ => .inb) c.term with
      | some (t, _) => ([], { c with term := t })
      | none => ([], c))
  | .read s r => fun c => pure (
      if cap.canRead s r || cap.mal s || cap.mal r then
        match moveOpen s r (fun m => if IPay.isRes m then .lost else .inb) c.term with
        | some (t, m) => ([.saw s r m], { c with term := t })
        | none => ([], c)
      else ([], c))
  | .drop s r => fun c => pure (
      if cap.canDrop s r then
        match moveOpen s r (fun _ => .lost) c.term with
        | some (t, _) => ([], { c with term := t })
        | none => ([], c)
      else ([], c))
  | .inject s r m => fun c => pure (
      if cap.mal s then
        ([], { c with adq := Function.update c.adq (s, r) (c.adq (s, r) ++ [m]) })
      else ([], c))
  | .adv s a => fun c => S.place s a >>= fun n => pure ([.outc n], c)

/-- The concurrent choreography from the residual `t` and the stores `σ`. -/
def concSysR (cap : Caps P) (t : List (RItem S P V)) (σ : P → V → ℕ) :
    SysH T (CSt S P V) (CEv S P) (List (Obs S P)) :=
  ⟨⟨t, σ, fun _ => []⟩, CSt.step cap⟩

/-- The concurrent choreography `c` from the stores `σ`. -/
def concSys (cap : Caps P) (c : List (CAct S P V)) (σ : P → V → ℕ) :
    SysH T (CSt S P V) (CEv S P) (List (Obs S P)) :=
  concSysR cap (c.map .act) σ

/-- The concurrent choreography with conditionals `c` from the stores `σ`. -/
def concSysC (cap : Caps P) (c : List (CStm S P V)) (σ : P → V → ℕ) :
    SysH T (CSt S P V) (CEv S P) (List (Obs S P)) :=
  concSysR cap (c.map CStm.item) σ

/-- Unfolding lemma of the initial state of `concSysR`. -/
@[simp] theorem concSysR_init (cap : Caps P) (t : List (RItem S P V)) (σ : P → V → ℕ) :
    (concSysR cap t σ).init = ⟨t, σ, fun _ => []⟩ := rfl

/-- Unfolding lemma of the step of `concSysR`. -/
@[simp] theorem concSysR_step (cap : Caps P) (t : List (RItem S P V)) (σ : P → V → ℕ) :
    (concSysR cap t σ).step = CSt.step cap := rfl

/-! ## The distributed system of the projections -/

/-- The state of the distributed system: the programs and the stores of the parties, and the
router with the queue of the messages in flight, the inbox and the cut flag of each
channel. -/
structure DSt (S : InstrSig T) (P V : Type) where
  /-- The programs of the parties. -/
  prog : P → List (LAct S P V)
  /-- The stores of the parties. -/
  store : P → V → ℕ
  /-- The messages in flight. -/
  queue : P × P → List (IPay S)
  /-- The delivered messages. -/
  inbox : P × P → List (IPay S)
  /-- The channel delivers no further message. -/
  cut : P × P → Bool

/-- One step of party `p` in the distributed system: the first action of its program. A branch
sends its selections in the same step. A selection from a malicious decider is not accepted:
its receiver is blocked. -/
def DSt.pstep (cap : Caps P) (p : P) (d : DSt S P V) : T (List (Obs S P) × DSt S P V) :=
  if cap.mal p then pure ([], d)
  else
    match d.prog p with
    | [] => pure ([], d)
    | .lop s a x :: k =>
        S.place s (a (d.store p)) >>= fun n =>
          pure ([], { d with prog := Function.update d.prog p k,
                             store := bindAt d.store p (some x) n })
    | .lsend r m :: k =>
        pure ([], { d with prog := Function.update d.prog p k,
                           queue := Function.update d.queue (p, r)
                             (d.queue (p, r) ++ [m (d.store p)]) })
    | .lrecv q x :: k =>
        match d.inbox (q, p) with
        | m :: ms => pure ([], { d with prog := Function.update d.prog p k,
                                        store := bindAt d.store p x m.valOf,
                                        inbox := Function.update d.inbox (q, p) ms })
        | [] => pure ([], d)
    | .lif b sel n :: k =>
        pure ([], { d with
          prog := Function.update d.prog p (if b (d.store p) then k else k.drop n),
          queue := fun ch => if ch.1 = p ∧ ch.2 ∈ sel then
            d.queue ch ++ [selPay (b (d.store p))] else d.queue ch })
    | .lsel q n :: k =>
        if cap.mal q then pure ([], d)
        else
          match d.inbox (q, p) with
          | m :: ms => pure ([], { d with
              prog := Function.update d.prog p (if m.valOf = 0 then k.drop n else k),
              inbox := Function.update d.inbox (q, p) ms })
          | [] => pure ([], d)

/-- The router takes the first message in flight from `s` to `r`, when the channel is not cut:
the message is delivered when `keep` holds of it, and the channel is cut otherwise. -/
def DSt.take (s r : P) (keep : IPay S → Bool) (d : DSt S P V) : Option (DSt S P V × IPay S) :=
  if d.cut (s, r) then none
  else
    match d.queue (s, r) with
    | m :: ms =>
        some (if keep m then
          { d with queue := Function.update d.queue (s, r) ms,
                   inbox := Function.update d.inbox (s, r) (d.inbox (s, r) ++ [m]) }
        else
          { d with queue := Function.update d.queue (s, r) ms,
                   cut := Function.update d.cut (s, r) true }, m)
    | [] => none

/-- **One activation of the distributed system.** -/
def DSt.step (cap : Caps P) : CEv S P → StateT (DSt S P V) T (List (Obs S P))
  | .step p => fun d => d.pstep cap p
  | .deliver s r => fun d => pure (match d.take s r (fun _ => true) with
      | some (d', _) => ([], d')
      | none => ([], d))
  | .read s r => fun d => pure (
      if cap.canRead s r || cap.mal s || cap.mal r then
        match d.take s r (fun m => !IPay.isRes m) with
        | some (d', m) => ([.saw s r m], d')
        | none => ([], d)
      else ([], d))
  | .drop s r => fun d => pure (
      if cap.canDrop s r then
        match d.take s r (fun _ => false) with
        | some (d', _) => ([], d')
        | none => ([], d)
      else ([], d))
  | .inject s r m => fun d => pure (
      if cap.mal s then
        ([], { d with inbox := Function.update d.inbox (s, r) (d.inbox (s, r) ++ [m]) })
      else ([], d))
  | .adv s a => fun d => S.place s a >>= fun n => pure ([.outc n], d)

/-- The distributed system of the projections of the residual `t` from the stores `σ`. -/
def distSysR (cap : Caps P) (t : List (RItem S P V)) (σ : P → V → ℕ) :
    SysH T (DSt S P V) (CEv S P) (List (Obs S P)) :=
  ⟨⟨fun p => rproj p t, σ, fun _ => [], fun _ => [], fun _ => false⟩, DSt.step cap⟩

/-- The distributed system of the projections of `c` from the stores `σ`. -/
def distSys (cap : Caps P) (c : List (CAct S P V)) (σ : P → V → ℕ) :
    SysH T (DSt S P V) (CEv S P) (List (Obs S P)) :=
  distSysR cap (c.map .act) σ

/-- The distributed system of the projections of the choreography with conditionals `c` from
the stores `σ`. -/
def distSysC (cap : Caps P) (c : List (CStm S P V)) (σ : P → V → ℕ) :
    SysH T (DSt S P V) (CEv S P) (List (Obs S P)) :=
  distSysR cap (c.map CStm.item) σ

/-- Unfolding lemma of the initial state of `distSysR`. -/
@[simp] theorem distSysR_init (cap : Caps P) (t : List (RItem S P V)) (σ : P → V → ℕ) :
    (distSysR cap t σ).init =
      ⟨fun p => rproj p t, σ, fun _ => [], fun _ => [], fun _ => false⟩ := rfl

/-- Unfolding lemma of the step of `distSysR`. -/
@[simp] theorem distSysR_step (cap : Caps P) (t : List (RItem S P V)) (σ : P → V → ℕ) :
    (distSysR cap t σ).step = DSt.step cap := rfl

/-! ## The relation between the two states -/

/-- The payloads of the messages from `s` to `r` at the stage `g`, in the order of the
residual. -/
def chanPays (g : Stage) (s r : P) (t : List (RItem S P V)) : List (IPay S) :=
  t.filterMap fun
    | .msg g' q r' m _ => if g' = g ∧ q = s ∧ r' = r then some m else none
    | .smsg g' q r' b _ _ => if g' = g ∧ q = s ∧ r' = r then some (selPay b) else none
    | _ => none

/-- The rank of an item on the channel from `s` to `r`: delivered, lost, in flight, not
sent. A conditional not yet decided has the rank of a communication not sent on every channel
from its decider and from the parties of its selection. -/
def RItem.rank (s r : P) : RItem S P V → Option ℕ
  | .msg g q r' _ _ =>
      if q = s ∧ r' = r then
        match g with
        | .done => none
        | .inb => some 0
        | .lost => some 1
        | .fly => some 2
      else none
  | .act a =>
      match a.ends with
      | some (q, r', _) => if q = s ∧ r' = r then some 3 else none
      | none => none
  | .smsg g q r' _ _ _ =>
      if q = s ∧ r' = r then
        match g with
        | .done => none
        | .inb => some 0
        | .lost => some 1
        | .fly => some 2
      else none
  | .ite p _ sel _ _ => if s = p ∨ s ∈ sel then some 3 else none
  | .jmp _ _ => none

/-- The item is well formed: the endpoints of a communication are distinct, and a message
that is not received has an honest sender; a conditional is well formed (`CStm.WF`); the
code a selection of the second branch skips has the length its receiver skips. -/
def RItem.WF (cap : Caps P) : RItem S P V → Prop
  | .act a => ∀ q r x, a.ends = some (q, r, x) → q ≠ r
  | .msg g q r _ _ => q ≠ r ∧ (g ≠ .done → cap.mal q = false)
  | .ite p b sel c₁ c₂ => (CStm.ite p b sel c₁ c₂).WF
  | .smsg g q r b n dead => q ≠ r ∧ (g ≠ .done → cap.mal q = false) ∧
      dead.length = if b then 0 else n
  | .jmp _ _ => True

/-- **The relation between the distributed system and the concurrent choreography**: the
program of an honest party is the projection of the residual, the stores of the honest
parties agree, the queue of a channel holds its messages in flight, the inbox those delivered
(the injected ones for a malicious sender), the channel is cut when it has a lost message,
the stages on each channel are ordered, and every item is well formed. -/
structure ConcRel (cap : Caps P) (d : DSt S P V) (c : CSt S P V) : Prop where
  /-- Programs. -/
  prog : ∀ p, cap.mal p = false → d.prog p = rproj p c.term
  /-- Stores. -/
  store : ∀ p, cap.mal p = false → d.store p = c.store p
  /-- Messages in flight. -/
  queue : ∀ s r, d.queue (s, r) = chanPays .fly s r c.term
  /-- Delivered and injected messages. -/
  inbox : ∀ s r, d.inbox (s, r) =
    if cap.mal s then c.adq (s, r) else chanPays .inb s r c.term
  /-- Cut channels. -/
  cut : ∀ s r, d.cut (s, r) = !(chanPays .lost s r c.term).isEmpty
  /-- Order of the stages on a channel. -/
  ord : ∀ s r, (c.term.filterMap (RItem.rank s r)).Pairwise (· ≤ ·)
  /-- Well-formedness of the items. -/
  wf : ∀ it ∈ c.term, it.WF cap

/-! ## The first element that satisfies a predicate -/

theorem splitP_eq_none_iff {α : Type} (f : α → Bool) (l : List α) :
    splitP f l = none ↔ ∀ a ∈ l, f a = false := by
  induction l with
  | nil => simp [splitP]
  | cons a l ih => by_cases h : f a <;> simp [splitP, h, ih]

/-- A successful `splitP` decomposes the list around the first element satisfying `f`: no element
before it satisfies `f`. -/
theorem splitP_eq_some {α : Type} {f : α → Bool} {l pre post : List α} {a : α}
    (h : splitP f l = some (pre, a, post)) :
    l = pre ++ a :: post ∧ f a = true ∧ ∀ b ∈ pre, f b = false := by
  induction l generalizing pre with
  | nil => simp [splitP] at h
  | cons b l ih =>
    by_cases hb : f b
    · simp only [splitP, hb, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [hb]
    · simp only [splitP, hb, Bool.false_eq_true, ite_false, Option.map_eq_some_iff,
        Prod.mk.injEq] at h
      obtain ⟨⟨pre', a', post'⟩, h', rfl, rfl, rfl⟩ := h
      obtain ⟨rfl, h2, h3⟩ := ih h'
      grind

/-- `splitP` finds the element `a` when `a` satisfies `f` and no element before it does. -/
theorem splitP_append {α : Type} (f : α → Bool) (pre : List α) (a : α) (post : List α)
    (h1 : ∀ b ∈ pre, f b = false) (h2 : f a = true) :
    splitP f (pre ++ a :: post) = some (pre, a, post) := by
  induction pre with
  | nil => simp [splitP, h2]
  | cons b pre ih =>
    have := ih (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
    simp [splitP, h1 b List.mem_cons_self, this]

/-- Dropping one more than the length of `k₁` from `k₁ ++ a :: k₂` leaves `k₂`. -/
theorem drop_length_succ {α : Type} (k₁ : List α) (a : α) (k₂ : List α) :
    (k₁ ++ a :: k₂).drop (k₁.length + 1) = k₂ := by
  induction k₁ <;> simp_all

/-! ## Projections, payloads and ranks of a residual -/

section Tools

omit [DecidableEq V]

/-- Unfolding lemma of `rproj` at the empty residual. -/
@[simp] theorem rproj_nil (p : P) : rproj p ([] : List (RItem S P V)) = [] := rfl

/-- Projection of a residual distributes over concatenation. -/
@[simp] theorem rproj_append (p : P) (t t' : List (RItem S P V)) :
    rproj p (t ++ t') = rproj p t ++ rproj p t' := by
  simp [rproj]

/-- The projection of a nonempty residual is the projection of its first item followed by that of
the rest. -/
@[simp] theorem rproj_cons (p : P) (it : RItem S P V) (t : List (RItem S P V)) :
    rproj p (it :: t) = it.lproj p ++ rproj p t := by
  simp [rproj]

/-- An item does not involve a party exactly when its projection at that party is empty. -/
theorem RItem.blocks_eq_false_iff (p : P) (it : RItem S P V) :
    it.blocks p = false ↔ it.lproj p = [] := by
  simp [RItem.blocks]

/-- A residual none of whose items involves `p` has an empty projection at `p`. -/
theorem rproj_eq_nil (p : P) (t : List (RItem S P V)) (h : ∀ b ∈ t, b.blocks p = false) :
    rproj p t = [] := by
  simp only [rproj, List.flatMap_eq_nil_iff]
  intro b hb
  exact (RItem.blocks_eq_false_iff p b).1 (h b hb)

/-- The projection of a communication at a party. -/
theorem CAct.lproj_of_ends (p : P) {a : CAct S P V} {q r : P} {x : Option V}
    (he : a.ends = some (q, r, x)) :
    a.lproj p = (if p = q then [.lsend r fun σ => a.pay σ] else []) ++
      (if p = r then [.lrecv q x] else []) := by
  cases a <;> simp_all [CAct.ends, CAct.lproj, CAct.pay]

omit [DecidableEq P] in
/-- An action without endpoints is a placed action. -/
theorem CAct.ends_eq_none {a : CAct S P V} (he : a.ends = none) :
    ∃ p s f x, a = .op p s f x := by
  cases a <;> simp_all [CAct.ends]

/-- Unfolding lemma of `chanPays` at the empty residual. -/
@[simp] theorem chanPays_nil (g : Stage) (s r : P) :
    chanPays g s r ([] : List (RItem S P V)) = [] := rfl

/-- The payloads on a channel distribute over concatenation of residuals. -/
@[simp] theorem chanPays_append (g : Stage) (s r : P) (t t' : List (RItem S P V)) :
    chanPays g s r (t ++ t') = chanPays g s r t ++ chanPays g s r t' := by
  simp [chanPays]

/-- A pending action contributes no payload to a channel. -/
@[simp] theorem chanPays_cons_act (g : Stage) (s r : P) (a : CAct S P V)
    (t : List (RItem S P V)) : chanPays g s r (.act a :: t) = chanPays g s r t := by
  simp [chanPays]

/-- A message contributes its payload to a channel when its stage, sender and receiver match. -/
theorem chanPays_cons_msg (g g' : Stage) (s r q r' : P) (m : IPay S) (x : Option V)
    (t : List (RItem S P V)) :
    chanPays g s r (.msg g' q r' m x :: t) =
      if g' = g ∧ q = s ∧ r' = r then m :: chanPays g s r t else chanPays g s r t := by
  by_cases h : g' = g ∧ q = s ∧ r' = r <;> simp [chanPays, h]

/-- A selection contributes its payload to a channel when its stage, sender and receiver match. -/
theorem chanPays_cons_smsg (g g' : Stage) (s r q r' : P) (b : Bool) (n : ℕ)
    (dd : List (LAct S P V)) (t : List (RItem S P V)) :
    chanPays g s r (.smsg g' q r' b n dd :: t) =
      if g' = g ∧ q = s ∧ r' = r then selPay b :: chanPays g s r t else chanPays g s r t := by
  by_cases h : g' = g ∧ q = s ∧ r' = r <;> simp [chanPays, h]

/-- An undecided conditional contributes no payload to a channel. -/
@[simp] theorem chanPays_cons_ite (g : Stage) (s r p : P) (b : (V → ℕ) → Bool) (sel : List P)
    (c₁ c₂ : List (CStm S P V)) (t : List (RItem S P V)) :
    chanPays g s r (.ite p b sel c₁ c₂ :: t) = chanPays g s r t := by
  simp [chanPays]

/-- A skip contributes no payload to a channel. -/
@[simp] theorem chanPays_cons_jmp (g : Stage) (s r p : P) (k : List (LAct S P V))
    (t : List (RItem S P V)) : chanPays g s r (.jmp p k :: t) = chanPays g s r t := by
  simp [chanPays]

/-- A residual with no message and no selection at stage `g` from `s` to `r` has no payload there.
-/
theorem chanPays_eq_nil (g : Stage) (s r : P) (t : List (RItem S P V))
    (h : ∀ m x, RItem.msg g s r m x ∉ t) (h' : ∀ b n dd, RItem.smsg g s r b n dd ∉ t) :
    chanPays g s r t = [] := by
  induction t with
  | nil => rfl
  | cons it t ih =>
    have ih' := ih (fun m x hm => h m x (List.mem_cons_of_mem _ hm))
      (fun b n dd hm => h' b n dd (List.mem_cons_of_mem _ hm))
    cases it with
    | act a => simpa using ih'
    | ite p b sel c₁ c₂ => simpa using ih'
    | jmp p k => simpa using ih'
    | msg g' q r' m x =>
      have hne : ¬(g' = g ∧ q = s ∧ r' = r) := by
        rintro ⟨rfl, rfl, rfl⟩
        exact h m x List.mem_cons_self
      simp [chanPays_cons_msg, hne, ih']
    | smsg g' q r' b n dd =>
      have hne : ¬(g' = g ∧ q = s ∧ r' = r) := by
        rintro ⟨rfl, rfl, rfl⟩
        exact h' b n dd List.mem_cons_self
      simp [chanPays_cons_smsg, hne, ih']

/-- An action with a rank on the channel from `s` to `r` has rank 3, that of a communication not
sent, and is a communication from `s` to `r`. -/
theorem RItem.rank_act (s r : P) (a : CAct S P V) (j : ℕ)
    (h : (RItem.act a).rank s r = some j) : j = 3 ∧ ∃ x, a.ends = some (s, r, x) := by
  cases a <;> grind [RItem.rank, CAct.ends]

/-- Items that do not involve `p` contribute no payload, at a stage other than delivered, to a
channel with receiver `p`. -/
theorem chanPays_pre_eq_nil (p : P) (pre : List (RItem S P V))
    (hpre : ∀ b ∈ pre, b.blocks p = false) (g : Stage) (hg : g ≠ .done) (q : P) :
    chanPays g q p pre = [] :=
  chanPays_eq_nil _ _ _ _ (fun m x hm => by
    have := hpre _ hm
    simp [RItem.blocks, RItem.lproj, hg] at this) (fun b n dd hm => by
    have := hpre _ hm
    simp [RItem.blocks, RItem.lproj, hg] at this)

/-- Removing an item preserves the order of the ranks on a channel. -/
theorem ord_remove {s r : P} {pre post : List (RItem S P V)} {it : RItem S P V}
    (h : ((pre ++ it :: post).filterMap (RItem.rank s r)).Pairwise (· ≤ ·)) :
    ((pre ++ post).filterMap (RItem.rank s r)).Pairwise (· ≤ ·) :=
  h.sublist (List.Sublist.filterMap _ (by simp))

/-- In a residual with ordered ranks, the items after an item have at least its rank. -/
theorem ord_post {s r : P} {pre post : List (RItem S P V)} {it : RItem S P V} {k : ℕ}
    (h : ((pre ++ it :: post).filterMap (RItem.rank s r)).Pairwise (· ≤ ·))
    (hk : it.rank s r = some k) : ∀ b ∈ post, ∀ j, b.rank s r = some j → k ≤ j := by
  intro b hb j hj
  simp only [List.filterMap_append, List.filterMap_cons, hk, List.pairwise_append,
    List.pairwise_cons, List.mem_filterMap] at h
  exact h.2.1.1 j ⟨b, hb, hj⟩

/-- In a residual with ordered ranks, no payload at a stage of rank below that of an item occurs
after the item. -/
theorem chanPays_post_eq_nil {s r : P} {pre post : List (RItem S P V)} {it : RItem S P V}
    {k : ℕ} (h : ((pre ++ it :: post).filterMap (RItem.rank s r)).Pairwise (· ≤ ·))
    (hk : it.rank s r = some k) (g : Stage) (j : ℕ)
    (hj : ∀ m x, (RItem.msg g s r m x : RItem S P V).rank s r = some j) (hjk : j < k) :
    chanPays g s r post = [] :=
  chanPays_eq_nil _ _ _ _ (fun m x hm => by
    have := ord_post h hk _ hm j (hj m x)
    omega) (fun b n dd hm => by
    have hr : (RItem.smsg g s r b n dd : RItem S P V).rank s r = some j := by
      have := hj (selPay b) none
      simpa [RItem.rank] using this
    have := ord_post h hk _ hm j hr
    omega)

/-- In a residual with ordered ranks, the items before an item have at most its rank. -/
theorem ord_pre {s r : P} {pre post : List (RItem S P V)} {it : RItem S P V} {k : ℕ}
    (h : ((pre ++ it :: post).filterMap (RItem.rank s r)).Pairwise (· ≤ ·))
    (hk : it.rank s r = some k) : ∀ b ∈ pre, ∀ j, b.rank s r = some j → j ≤ k := by
  intro b hb j hj
  simp only [List.filterMap_append, List.filterMap_cons, hk, List.pairwise_append,
    List.pairwise_cons, List.mem_filterMap, List.mem_cons] at h
  exact h.2.2 j ⟨b, hb, hj⟩ k (Or.inl rfl)

/-- Replacing an item preserves the order of the ranks when the rank of the new item lies between
those before and after it. -/
theorem ord_replace {s r : P} {pre post : List (RItem S P V)} {it it' : RItem S P V}
    (h : ((pre ++ it :: post).filterMap (RItem.rank s r)).Pairwise (· ≤ ·))
    (h' : ∀ k, it'.rank s r = some k → (∀ b ∈ pre, ∀ j, b.rank s r = some j → j ≤ k) ∧
      ∀ b ∈ post, ∀ j, b.rank s r = some j → k ≤ j) :
    ((pre ++ it' :: post).filterMap (RItem.rank s r)).Pairwise (· ≤ ·) := by
  have h0 := ord_remove h
  cases hk : it'.rank s r with
  | none => simpa [List.filterMap_append, List.filterMap_cons, hk] using h0
  | some k =>
    obtain ⟨h1, h2⟩ := h' k hk
    simp only [List.filterMap_append, List.filterMap_cons, hk, List.pairwise_append,
      List.pairwise_cons, List.mem_filterMap, List.mem_cons] at h0 ⊢
    grind

/-! ### Conditionals -/

@[simp] theorem CStm.lproj_item (q : P) (st : CStm S P V) : st.item.lproj q = st.lproj q := by
  cases st <;> simp [CStm.item, RItem.lproj, CStm.lproj]

/-- The projection of the items of a choreography is the projection of the choreography. -/
theorem rproj_map_item (q : P) (c : List (CStm S P V)) :
    rproj q (c.map CStm.item) = CStm.lprojs q c := by
  induction c with
  | nil => simp [CStm.lprojs]
  | cons st c ih => simp [CStm.lprojs, ih]

/-- A statement of a choreography with empty projection at `q` has empty projection at `q`. -/
theorem CStm.lproj_eq_nil_of_lprojs {q : P} {c : List (CStm S P V)} (h : CStm.lprojs q c = [])
    {st : CStm S P V} (hst : st ∈ c) : st.lproj q = [] := by
  induction c with
  | nil => simp at hst
  | cons a c ih =>
    simp only [CStm.lprojs, List.append_eq_nil_iff] at h
    rcases List.mem_cons.1 hst with rfl | h'
    · exact h.1
    · exact ih h.2 h'

/-- An action has an empty projection at a party that does not take part in it. -/
theorem CAct.lproj_eq_nil_of_not_mem (q : P) (a : CAct S P V) (h : q ∉ a.parts) :
    a.lproj q = [] := by
  cases a <;> simp_all [CAct.parts, CAct.lproj]

mutual
/-- A party that is not a party of a statement has no code in it. -/
theorem CStm.lproj_eq_nil_of_not_mem (q : P) :
    ∀ st : CStm S P V, q ∉ st.parts → st.lproj q = []
  | .act a, h => by
    simpa [CStm.lproj] using CAct.lproj_eq_nil_of_not_mem q a (by simpa [CStm.parts] using h)
  | .ite p b sel c₁ c₂, h => by
    simp only [CStm.parts, List.cons_append, List.mem_cons, List.mem_append, not_or] at h
    simp [CStm.lproj, h.1, h.2.1, CStm.lprojs_eq_nil_of_not_mem q c₁ h.2.2.1,
      CStm.lprojs_eq_nil_of_not_mem q c₂ h.2.2.2]
/-- A party that is not a party of a list of statements has no code in it. -/
theorem CStm.lprojs_eq_nil_of_not_mem (q : P) :
    ∀ c : List (CStm S P V), q ∉ CStm.partsL c → CStm.lprojs q c = []
  | [], _ => by simp [CStm.lprojs]
  | st :: c, h => by
    simp only [CStm.partsL, List.mem_append, not_or] at h
    simp [CStm.lprojs, CStm.lproj_eq_nil_of_not_mem q st h.1,
      CStm.lprojs_eq_nil_of_not_mem q c h.2]
end

/-- Under knowledge of choice, a party that is neither the decider nor a party of the
selection has no code in the branches. -/
theorem lprojs_eq_nil_of_knows {p : P} {sel : List P} {c₁ c₂ : List (CStm S P V)}
    (hk : knows p sel c₁ c₂ = true) (q : P) (hq : q ≠ p) (hqs : q ∉ sel) :
    CStm.lprojs q c₁ = [] ∧ CStm.lprojs q c₂ = [] := by
  simp only [knows, List.all_eq_true, List.mem_append, decide_eq_true_eq] at hk
  exact ⟨CStm.lprojs_eq_nil_of_not_mem q c₁ (fun h => by have := hk q (Or.inl h); tauto),
    CStm.lprojs_eq_nil_of_not_mem q c₂ (fun h => by have := hk q (Or.inr h); tauto)⟩

/-- Every statement of a well-formed list of statements is well formed. -/
theorem CStm.wf_of_wfs {c : List (CStm S P V)} (h : CStm.WFs c) {st : CStm S P V}
    (hst : st ∈ c) : st.WF := by
  induction c with
  | nil => simp at hst
  | cons a c ih => grind [CStm.WFs]

/-- The projection at `q` of the selections in flight to the parties of `sel` is the receipt of the
selection followed by its skipped code if `q` is in `sel`, and empty otherwise. -/
theorem rproj_map_smsg (q p : P) (bit : Bool) (sel : List P) (hn : sel.Nodup) (n : P → ℕ)
    (dd : P → List (LAct S P V)) :
    rproj q (sel.map fun r => RItem.smsg .fly p r bit (n r) (dd r)) =
      if q ∈ sel then .lsel p (n q) :: dd q else [] := by
  induction sel with
  | nil => simp
  | cons a sel ih => grind [rproj_cons, RItem.lproj, List.nodup_cons]

/-- The projection at `q` of the skips of the parties of `l` is the skip of `q` and its code if `q`
is in `l`, and empty otherwise. -/
theorem rproj_map_jmp (q : P) (l : List P) (hn : l.Nodup) (k : P → List (LAct S P V)) :
    rproj q (l.map fun r => RItem.jmp r (k r)) =
      if q ∈ l then .ljmp (k q).length :: k q else [] := by
  induction l with
  | nil => simp
  | cons a l ih => grind [rproj_cons, RItem.lproj, List.nodup_cons]

/-- The items of a choreography contribute no payload to a channel. -/
theorem chanPays_map_item (g : Stage) (s r : P) (c : List (CStm S P V)) :
    chanPays g s r (c.map CStm.item) = [] :=
  chanPays_eq_nil _ _ _ _
    (fun m x hm => by
      obtain ⟨st, -, hst⟩ := List.mem_map.1 hm
      cases st <;> simp [CStm.item] at hst)
    (fun b n dd hm => by
      obtain ⟨st, -, hst⟩ := List.mem_map.1 hm
      cases st <;> simp [CStm.item] at hst)

/-- Skips contribute no payload to a channel. -/
theorem chanPays_map_jmp (g : Stage) (s r : P) (l : List P) (k : P → List (LAct S P V)) :
    chanPays g s r (l.map fun r => RItem.jmp r (k r)) = [] :=
  chanPays_eq_nil _ _ _ _ (by simp) (by simp)

/-- The selections of a decider contribute exactly one payload, in flight, to each of its channels
to a party of `sel`, and no other payload. -/
theorem chanPays_map_smsg (g : Stage) (s r p : P) (bit : Bool) (sel : List P) (hn : sel.Nodup)
    (n : P → ℕ) (dd : P → List (LAct S P V)) :
    chanPays g s r (sel.map fun r' => RItem.smsg .fly p r' bit (n r') (dd r')) =
      if g = .fly ∧ s = p ∧ r ∈ sel then [selPay bit] else [] := by
  induction sel with
  | nil => simp
  | cons a sel ih => grind [chanPays_cons_smsg, List.nodup_cons]

/-- The projection of a decided conditional at its decider: the code of the branch taken. -/
theorem rproj_decided_self (p : P) (bit : Bool) (b : (V → ℕ) → Bool) (sel : List P)
    (c₁ c₂ : List (CStm S P V)) (hwf : (CStm.ite p b sel c₁ c₂).WF) :
    rproj p (decided p bit sel c₁ c₂) =
      if bit then CStm.lprojs p c₁ ++ .ljmp (CStm.lprojs p c₂).length :: CStm.lprojs p c₂
      else CStm.lprojs p c₂ := by
  obtain ⟨hn, hp, -, -, -⟩ := hwf
  have hn' : (p :: sel).Nodup := List.nodup_cons.2 ⟨hp, hn⟩
  cases bit <;>
    simp [decided, rproj_map_item, rproj_map_smsg _ _ _ _ hn, rproj_map_jmp _ _ hn', hp,
      -List.map_cons]

/-- The projection of a decided conditional at a party other than its decider is the
projection of the conditional. -/
theorem rproj_decided_other (q p : P) (hq : q ≠ p) (bit : Bool) (b : (V → ℕ) → Bool)
    (sel : List P) (c₁ c₂ : List (CStm S P V)) (hwf : (CStm.ite p b sel c₁ c₂).WF) :
    rproj q (decided p bit sel c₁ c₂) = (RItem.ite p b sel c₁ c₂ : RItem S P V).lproj q := by
  obtain ⟨hn, hp, hk, -, -⟩ := hwf
  have hn' : (p :: sel).Nodup := List.nodup_cons.2 ⟨hp, hn⟩
  by_cases hqs : q ∈ sel
  · cases bit <;>
      simp [decided, rproj_map_item, rproj_map_smsg _ _ _ _ hn, rproj_map_jmp _ _ hn', hq, hqs,
        RItem.lproj, CStm.lproj, -List.map_cons]
  · obtain ⟨h1, h2⟩ := lprojs_eq_nil_of_knows hk q hq hqs
    cases bit <;>
      simp [decided, rproj_map_item, rproj_map_smsg _ _ _ _ hn, rproj_map_jmp _ _ hn', hq, hqs,
        RItem.lproj, CStm.lproj, h1, h2, -List.map_cons]

/-- The payloads of a decided conditional: one selection in flight to each party of the
selection. -/
theorem chanPays_decided (g : Stage) (s r p : P) (bit : Bool) (sel : List P)
    (c₁ c₂ : List (CStm S P V)) (hn : sel.Nodup) :
    chanPays g s r (decided p bit sel c₁ c₂) =
      if g = .fly ∧ s = p ∧ r ∈ sel then [selPay bit] else [] := by
  cases bit <;>
    simp [decided, chanPays_map_item, chanPays_map_jmp, chanPays_map_smsg _ _ _ _ _ _ hn,
      -List.map_cons]

/-- The rank of a statement not yet run is that of a communication not sent, on a channel
from a party the statement involves. -/
theorem CStm.rank_item (s r : P) (st : CStm S P V) (j : ℕ) (h : st.item.rank s r = some j) :
    j = 3 ∧ st.lproj s ≠ [] := by
  cases st with
  | act a =>
    obtain ⟨rfl, x, he⟩ := RItem.rank_act s r a j h
    simp [CStm.lproj, CAct.lproj_of_ends s he]
  | ite p b sel c₁ c₂ =>
    simp only [CStm.item, RItem.rank] at h
    grind [CStm.lproj]

/-- An item of rank 3 on the channel from `s` to `r` involves the sender `s`. -/
theorem RItem.rank_three_blocks (s r : P) (it : RItem S P V) (h : it.rank s r = some 3) :
    it.blocks s = true := by
  cases it with
  | act a =>
    obtain ⟨-, x, he⟩ := RItem.rank_act s r a 3 h
    simp [RItem.blocks, RItem.lproj, CAct.lproj_of_ends s he]
  | msg g q r' m x => cases g <;> grind [RItem.rank]
  | smsg g q r' b n dd => cases g <;> grind [RItem.rank]
  | ite p b sel c₁ c₂ =>
    simp only [RItem.rank] at h
    grind [RItem.blocks, RItem.lproj, CStm.lproj]
  | jmp p k => simp [RItem.rank] at h

/-- The selections of a decider have rank 2, that of a message in flight, on each of its channels to
a party of `sel`, and no other rank. -/
theorem rank_map_smsg (s r p : P) (bit : Bool) (sel : List P) (hn : sel.Nodup) (n : P → ℕ)
    (dd : P → List (LAct S P V)) :
    (sel.map fun r' => RItem.smsg .fly p r' bit (n r') (dd r')).filterMap (RItem.rank s r) =
      if s = p ∧ r ∈ sel then [2] else [] := by
  induction sel with
  | nil => simp
  | cons a sel ih => grind [RItem.rank, List.nodup_cons]

/-- Skips have no rank on any channel. -/
theorem rank_map_jmp (s r : P) (l : List P) (k : P → List (LAct S P V)) :
    (l.map fun r' => RItem.jmp r' (k r')).filterMap (RItem.rank s r) = [] := by
  induction l <;> simp_all [RItem.rank]

/-- On a channel from `s` to `r`, the items of a choreography have rank 3, and a rank occurs only if
some statement has a nonempty projection at `s`. -/
theorem rank_map_item (s r : P) (c : List (CStm S P V)) :
    ∀ j ∈ (c.map CStm.item).filterMap (RItem.rank s r),
      j = 3 ∧ ∃ st ∈ c, st.lproj s ≠ [] := by
  intro j hj
  simp only [List.mem_filterMap, List.mem_map] at hj
  obtain ⟨_, ⟨st, hst, rfl⟩, hj⟩ := hj
  exact ⟨(CStm.rank_item s r st j hj).1, st, hst, (CStm.rank_item s r st j hj).2⟩

/-- The ranks of the items of a decided conditional on a channel: the selection in flight,
then statements not yet run, all from parties of the conditional. -/
theorem rank_decided (s r p : P) (bit : Bool) (b : (V → ℕ) → Bool) (sel : List P)
    (c₁ c₂ : List (CStm S P V)) (hwf : (CStm.ite p b sel c₁ c₂).WF) :
    ∃ L : List ℕ, (decided p bit sel c₁ c₂).filterMap (RItem.rank s r) =
        (if s = p ∧ r ∈ sel then [2] else []) ++ L ∧ (∀ j ∈ L, j = 3) ∧
        (L ≠ [] → s = p ∨ s ∈ sel) := by
  obtain ⟨hn, hp, hk, -, -⟩ := hwf
  have key : ∀ c : List (CStm S P V), (c = c₁ ∨ c = c₂) →
      (c.map CStm.item).filterMap (RItem.rank s r) ≠ [] → s = p ∨ s ∈ sel := by
    intro c hc hne
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨-, st, hst, hl⟩ := rank_map_item s r c j hj
    by_contra hcon
    have := lprojs_eq_nil_of_knows hk s (by grind) (by grind)
    rcases hc with rfl | rfl
    · exact hl (CStm.lproj_eq_nil_of_lprojs this.1 hst)
    · exact hl (CStm.lproj_eq_nil_of_lprojs this.2 hst)
  cases bit
  · refine ⟨(c₂.map CStm.item).filterMap (RItem.rank s r), ?_,
      fun j hj => (rank_map_item s r c₂ j hj).1, key c₂ (Or.inr rfl)⟩
    simp only [decided, Bool.false_eq_true, ite_false, List.filterMap_append,
      rank_map_smsg _ _ _ _ _ hn]
  · refine ⟨(c₁.map CStm.item).filterMap (RItem.rank s r), ?_,
      fun j hj => (rank_map_item s r c₁ j hj).1, key c₁ (Or.inl rfl)⟩
    simp only [decided, ite_true, List.filterMap_append, rank_map_smsg _ _ _ _ _ hn,
      rank_map_jmp, List.append_nil]

/-- The decision of a conditional keeps the order of the stages on every channel. -/
theorem ord_decided {s r p : P} {pre post : List (RItem S P V)} {b : (V → ℕ) → Bool}
    {sel : List P} {c₁ c₂ : List (CStm S P V)} (bit : Bool)
    (h : ((pre ++ .ite p b sel c₁ c₂ :: post).filterMap (RItem.rank s r)).Pairwise (· ≤ ·))
    (hwf : (CStm.ite p b sel c₁ c₂).WF) (hpre : ∀ it ∈ pre, it.blocks p = false) :
    ((pre ++ decided p bit sel c₁ c₂ ++ post).filterMap (RItem.rank s r)).Pairwise (· ≤ ·) := by
  obtain ⟨L, hL, hL3, hLs⟩ := rank_decided s r p bit b sel c₁ c₂ hwf
  have h0 := ord_remove h
  by_cases hs : s = p ∨ s ∈ sel
  · have hrk : (RItem.ite p b sel c₁ c₂ : RItem S P V).rank s r = some 3 := by
      simp [RItem.rank, hs]
    have hpost := ord_post h hrk
    have hprer := ord_pre h hrk
    have hpre2 : s = p → ∀ it ∈ pre, ∀ j, it.rank s r = some j → j ≤ 2 := by
      rintro rfl it hit j hj
      have hj3 := hprer it hit j hj
      have hne : j ≠ 3 := by
        rintro rfl
        have := RItem.rank_three_blocks _ _ it hj
        simp [hpre it hit] at this
      omega
    simp only [List.filterMap_append, hL, List.pairwise_append, List.mem_filterMap,
      List.mem_append] at h0 ⊢
    have hLp : L.Pairwise (· ≤ ·) :=
      List.pairwise_of_forall_mem_list (fun a ha b hb => by rw [hL3 a ha, hL3 b hb])
    refine ⟨⟨h0.1, ⟨?_, hLp, ?_⟩, ?_⟩, h0.2.1, ?_⟩
    · split <;> simp
    · intro a ha b' hb'
      have := hL3 b' hb'
      split at ha
      · simp at ha
        omega
      · simp at ha
    · rintro a ⟨it, hit, ha⟩ b' hb'
      rcases hb' with hb' | hb'
      · split at hb'
        · rename_i hc
          obtain rfl := List.mem_singleton.1 hb'
          exact hpre2 hc.1 it hit a ha
        · simp at hb'
      · rw [hL3 b' hb']
        exact hprer it hit a ha
    · rintro a ha b' ⟨it, hit, hb'⟩
      have h3 := hpost it hit b' hb'
      rcases ha with ⟨it', hit', ha⟩ | ha | ha
      · exact le_trans (hprer it' hit' a ha) h3
      · split at ha
        · simp at ha
          omega
        · simp at ha
      · rw [hL3 a ha]
        exact h3
  · have hrk : (RItem.ite p b sel c₁ c₂ : RItem S P V).rank s r = none := by
      simp [RItem.rank, hs]
    have hLn : L = [] := by
      by_contra hne
      exact hs (hLs hne)
    have hsp : ¬(s = p ∧ r ∈ sel) := fun hc => hs (Or.inl hc.1)
    simpa [List.filterMap_append, hL, hLn, hsp] using h0

/-- An item of a decided conditional involves only parties the conditional involves. -/
theorem blocks_decided (u p : P) (bit : Bool) (b : (V → ℕ) → Bool) (sel : List P)
    (c₁ c₂ : List (CStm S P V)) (it : RItem S P V) (hit : it ∈ decided p bit sel c₁ c₂)
    (hb : it.blocks u = true) : (RItem.ite p b sel c₁ c₂ : RItem S P V).blocks u = true := by
  have hitem : ∀ c : List (CStm S P V), ∀ st ∈ c, st.item.blocks u = true →
      CStm.lprojs u c ≠ [] := by
    intro c st hst hbl hnil
    have := CStm.lproj_eq_nil_of_lprojs hnil hst
    simp [RItem.blocks, this] at hbl
  cases bit <;> simp only [decided, List.mem_append, List.mem_map, Bool.false_eq_true,
    ite_true, ite_false] at hit
  · rcases hit with ⟨r, hr, rfl⟩ | ⟨st, hst, rfl⟩
    · have hur : u = r := by simpa [RItem.blocks, RItem.lproj] using hb
      subst hur
      by_cases h : u = p <;> simp [RItem.blocks, RItem.lproj, CStm.lproj, h, hr]
    · have := hitem c₂ st hst hb
      by_cases h : u = p <;> by_cases h' : u ∈ sel <;>
        simp [RItem.blocks, RItem.lproj, CStm.lproj, h, h', this]
  · rcases hit with (⟨r, hr, rfl⟩ | ⟨st, hst, rfl⟩) | ⟨r, hr, rfl⟩
    · have hur : u = r := by simpa [RItem.blocks, RItem.lproj] using hb
      subst hur
      by_cases h : u = p <;> simp [RItem.blocks, RItem.lproj, CStm.lproj, h, hr]
    · have := hitem c₁ st hst hb
      by_cases h : u = p <;> by_cases h' : u ∈ sel <;>
        simp [RItem.blocks, RItem.lproj, CStm.lproj, h, h', this]
    · have hur : u = r := by simpa [RItem.blocks, RItem.lproj] using hb
      subst hur
      by_cases h : u = p <;> simp_all [RItem.blocks, RItem.lproj, CStm.lproj]

/-- The items of a decided conditional start with the selections in flight. -/
theorem decided_eq (p : P) (bit : Bool) (sel : List P) (c₁ c₂ : List (CStm S P V)) :
    ∃ (n : P → ℕ) (dd : P → List (LAct S P V)) (tl : List (RItem S P V)),
      decided p bit sel c₁ c₂ =
        sel.map (fun r => RItem.smsg .fly p r bit (n r) (dd r)) ++ tl := by
  cases bit
  · exact ⟨fun r => (CStm.lprojs r c₁).length + 1,
      fun r => CStm.lprojs r c₁ ++ [.ljmp (CStm.lprojs r c₂).length], c₂.map CStm.item,
      by simp [decided]⟩
  · exact ⟨fun r => (CStm.lprojs r c₁).length + 1, fun _ => [],
      c₁.map CStm.item ++ (p :: sel).map (fun r => .jmp r (CStm.lprojs r c₂)),
      by simp [decided, -List.map_cons]⟩

/-- The items of a decided conditional are well formed. -/
theorem wf_decided (cap : Caps P) (p : P) (hp : cap.mal p = false) (bit : Bool)
    (b : (V → ℕ) → Bool) (sel : List P) (c₁ c₂ : List (CStm S P V))
    (hwf : (CStm.ite p b sel c₁ c₂).WF) : ∀ it ∈ decided p bit sel c₁ c₂, it.WF cap := by
  obtain ⟨hn, hps, hk, hw1, hw2⟩ := hwf
  have hitem : ∀ c : List (CStm S P V), CStm.WFs c → ∀ st ∈ c, st.item.WF cap := by
    intro c hc st hst
    have := CStm.wf_of_wfs hc hst
    cases st <;> simpa [CStm.item, RItem.WF, CStm.WF] using this
  intro it hit
  cases bit <;> simp only [decided, List.mem_append, List.mem_map, Bool.false_eq_true,
    ite_true, ite_false] at hit
  · grind [RItem.WF]
  · grind [RItem.WF]

end Tools

/-- Binding preserves agreement of two store assignments on the honest parties. -/
theorem bindAt_congr (cap : Caps P) {σ σ' : P → V → ℕ}
    (h : ∀ p, cap.mal p = false → σ p = σ' p) (p : P) (x : Option V) (n : ℕ) :
    ∀ p', cap.mal p' = false → bindAt σ p x n p' = bindAt σ' p x n p' := by
  intro p' hp'
  cases x with
  | none => exact h p' hp'
  | some x =>
    by_cases hpp : p' = p
    · subst hpp
      simp [bindAt, h p' hp']
    · simp [bindAt, Function.update_of_ne hpp, h p' hp']

/-! ## The cases of a step of a party -/

/-- The cases of the step `M` of party `p` from the state `c`. -/
inductive CSt.PCase (cap : Caps P) (p : P) (c : CSt S P V)
    (M : T (List (Obs S P) × CSt S P V)) : Prop
  /-- A malicious party does not step. -/
  | mal (hp : cap.mal p = true) (hM : M = pure ([], c))
  /-- No item involves the party. -/
  | idle (hp : cap.mal p = false) (hs : splitP (RItem.blocks p) c.term = none)
      (hM : M = pure ([], c))
  /-- A placed action. -/
  | op (hp : cap.mal p = false) (pre post : List (RItem S P V)) (s : S.Foot)
      (a : (V → ℕ) → S.Act s) (x : V)
      (hs : splitP (RItem.blocks p) c.term = some (pre, .act (.op p s a x), post))
      (hM : M = S.place s (a (c.store p)) >>= fun n =>
        pure ([], { c with term := pre ++ post, store := bindAt c.store p (some x) n }))
  /-- The sending of a communication. -/
  | send (hp : cap.mal p = false) (pre post : List (RItem S P V)) (a : CAct S P V) (r : P)
      (x : Option V) (hs : splitP (RItem.blocks p) c.term = some (pre, .act a, post))
      (he : a.ends = some (p, r, x))
      (hM : M = pure ([], { c with
        term := pre ++ .msg .fly p r (a.pay (c.store p)) x :: post }))
  /-- The receipt of an injected message from a malicious sender. -/
  | inj (hp : cap.mal p = false) (pre post : List (RItem S P V)) (a : CAct S P V) (q : P)
      (x : Option V) (m : IPay S) (ms : List (IPay S))
      (hs : splitP (RItem.blocks p) c.term = some (pre, .act a, post))
      (he : a.ends = some (q, p, x)) (hq : p ≠ q) (hmq : cap.mal q = true)
      (hadq : c.adq (q, p) = m :: ms)
      (hM : M = pure ([], ⟨pre ++ .msg .done q p m x :: post, bindAt c.store p x m.valOf,
        Function.update c.adq (q, p) ms⟩))
  /-- The party waits for an injection from a malicious sender. -/
  | injWait (hp : cap.mal p = false) (pre post : List (RItem S P V)) (a : CAct S P V) (q : P)
      (x : Option V) (hs : splitP (RItem.blocks p) c.term = some (pre, .act a, post))
      (he : a.ends = some (q, p, x)) (hq : p ≠ q) (hmq : cap.mal q = true)
      (hadq : c.adq (q, p) = []) (hM : M = pure ([], c))
  /-- The party waits for an honest sender. -/
  | wait (hp : cap.mal p = false) (pre post : List (RItem S P V)) (a : CAct S P V) (q : P)
      (x : Option V) (hs : splitP (RItem.blocks p) c.term = some (pre, .act a, post))
      (he : a.ends = some (q, p, x)) (hq : p ≠ q) (hmq : cap.mal q = false)
      (hM : M = pure ([], c))
  /-- The receipt of a delivered message. -/
  | recv (hp : cap.mal p = false) (pre post : List (RItem S P V)) (q : P) (m : IPay S)
      (x : Option V)
      (hs : splitP (RItem.blocks p) c.term = some (pre, .msg .inb q p m x, post))
      (hM : M = pure ([], { c with term := pre ++ .msg .done q p m x :: post,
                                   store := bindAt c.store p x m.valOf }))
  /-- The party waits for a message in flight or lost. -/
  | stuck (hp : cap.mal p = false) (pre post : List (RItem S P V)) (g : Stage) (q : P)
      (m : IPay S) (x : Option V)
      (hs : splitP (RItem.blocks p) c.term = some (pre, .msg g q p m x, post))
      (hg : g = .fly ∨ g = .lost) (hM : M = pure ([], c))
  /-- The decision of a conditional by its decider. -/
  | dec (hp : cap.mal p = false) (pre post : List (RItem S P V)) (b : (V → ℕ) → Bool)
      (sel : List P) (c₁ c₂ : List (CStm S P V))
      (hs : splitP (RItem.blocks p) c.term = some (pre, .ite p b sel c₁ c₂, post))
      (hk : knows p sel c₁ c₂ = true)
      (hM : M = pure ([], { c with
        term := pre ++ decided p (b (c.store p)) sel c₁ c₂ ++ post }))
  /-- A conditional without knowledge of choice is not decided. -/
  | decBad (hp : cap.mal p = false) (pre post : List (RItem S P V)) (b : (V → ℕ) → Bool)
      (sel : List P) (c₁ c₂ : List (CStm S P V))
      (hs : splitP (RItem.blocks p) c.term = some (pre, .ite p b sel c₁ c₂, post))
      (hk : knows p sel c₁ c₂ = false) (hM : M = pure ([], c))
  /-- The party waits for the decision of a conditional. -/
  | decWait (hp : cap.mal p = false) (pre post : List (RItem S P V)) (q : P)
      (b : (V → ℕ) → Bool) (sel : List P) (c₁ c₂ : List (CStm S P V))
      (hs : splitP (RItem.blocks p) c.term = some (pre, .ite q b sel c₁ c₂, post))
      (hq : p ≠ q) (hM : M = pure ([], c))
  /-- The receipt of a delivered selection. -/
  | srecv (hp : cap.mal p = false) (pre post : List (RItem S P V)) (q : P) (b : Bool) (n : ℕ)
      (dd : List (LAct S P V))
      (hs : splitP (RItem.blocks p) c.term = some (pre, .smsg .inb q p b n dd, post))
      (hM : M = pure ([], { c with term := pre ++ .smsg .done q p b n dd :: post }))
  /-- The party waits for a selection in flight or lost. -/
  | sstuck (hp : cap.mal p = false) (pre post : List (RItem S P V)) (g : Stage) (q : P)
      (b : Bool) (n : ℕ) (dd : List (LAct S P V))
      (hs : splitP (RItem.blocks p) c.term = some (pre, .smsg g q p b n dd, post))
      (hg : g = .fly ∨ g = .lost) (hM : M = pure ([], c))
  /-- The skip of the code of a second branch. -/
  | jmp (hp : cap.mal p = false) (pre post : List (RItem S P V)) (k : List (LAct S P V))
      (hs : splitP (RItem.blocks p) c.term = some (pre, .jmp p k, post))
      (hM : M = pure ([], { c with term := pre ++ post }))

/-- The step of an honest party at a communication. -/
theorem CSt.pstep_act_eq {cap : Caps P} {p : P} {c : CSt S P V} (hp : cap.mal p = false)
    {pre post : List (RItem S P V)} {a : CAct S P V} {q r : P} {x : Option V}
    (hs : splitP (RItem.blocks p) c.term = some (pre, .act a, post))
    (he : a.ends = some (q, r, x)) :
    c.pstep cap p =
      if p = q then
        pure ([], { c with term := pre ++ .msg .fly q r (a.pay (c.store p)) x :: post })
      else if cap.mal q then
        match c.adq (q, p) with
        | m :: ms => pure ([], ⟨pre ++ .msg .done q r m x :: post,
            bindAt c.store p x m.valOf, Function.update c.adq (q, p) ms⟩)
        | [] => pure ([], c)
      else pure ([], c) := by
  cases a <;> simp_all [CSt.pstep, CAct.ends]

/-- Every step of a party is one of the cases of `CSt.PCase`. -/
theorem CSt.pstep_spec (cap : Caps P) (p : P) (c : CSt S P V) :
    CSt.PCase cap p c (c.pstep cap p) := by
  by_cases hp : cap.mal p = true
  · exact .mal hp (by simp [CSt.pstep, hp])
  · have hp' : cap.mal p = false := by simpa using hp
    cases hs : splitP (RItem.blocks p) c.term with
    | none => exact .idle hp' hs (by simp [CSt.pstep, hp', hs])
    | some v =>
      obtain ⟨pre, it, post⟩ := v
      obtain ⟨-, hb, -⟩ := splitP_eq_some hs
      cases it with
      | msg g q r m x =>
        have hgr : g ≠ .done ∧ p = r := by simpa [RItem.blocks, RItem.lproj] using hb
        obtain ⟨hg, rfl⟩ := hgr
        cases g with
        | done => exact absurd rfl hg
        | inb => exact .recv hp' pre post q m x hs (by simp [CSt.pstep, hp', hs])
        | fly => exact .stuck hp' pre post _ q m x hs (Or.inl rfl) (by simp [CSt.pstep, hp', hs])
        | lost =>
          exact .stuck hp' pre post _ q m x hs (Or.inr rfl) (by simp [CSt.pstep, hp', hs])
      | ite q b sel c₁ c₂ =>
        by_cases hpq : p = q
        · subst hpq
          cases hk : knows p sel c₁ c₂ with
          | true => exact .dec hp' pre post b sel c₁ c₂ hs hk (by simp [CSt.pstep, hp', hs, hk])
          | false =>
            exact .decBad hp' pre post b sel c₁ c₂ hs hk (by simp [CSt.pstep, hp', hs, hk])
        · exact .decWait hp' pre post q b sel c₁ c₂ hs hpq (by simp [CSt.pstep, hp', hs, hpq])
      | smsg g q r b n dd =>
        have hgr : g ≠ .done ∧ p = r := by simpa [RItem.blocks, RItem.lproj] using hb
        obtain ⟨hg, rfl⟩ := hgr
        cases g with
        | done => exact absurd rfl hg
        | inb => exact .srecv hp' pre post q b n dd hs (by simp [CSt.pstep, hp', hs])
        | fly =>
          exact .sstuck hp' pre post _ q b n dd hs (Or.inl rfl) (by simp [CSt.pstep, hp', hs])
        | lost =>
          exact .sstuck hp' pre post _ q b n dd hs (Or.inr rfl) (by simp [CSt.pstep, hp', hs])
      | jmp r k =>
        have hpr : p = r := by simpa [RItem.blocks, RItem.lproj] using hb
        subst hpr
        exact .jmp hp' pre post k hs (by simp [CSt.pstep, hp', hs])
      | act a =>
        cases he : a.ends with
        | none =>
          obtain ⟨q, s, f, x, rfl⟩ := CAct.ends_eq_none he
          have hpq : p = q := by simpa [RItem.blocks, RItem.lproj, CAct.lproj] using hb
          subst hpq
          exact .op hp' pre post s f x hs (by simp [CSt.pstep, hp', hs])
        | some v =>
          obtain ⟨q, r, x⟩ := v
          have hM := CSt.pstep_act_eq hp' hs he
          have hqr : p = q ∨ p = r := by
            have := hb
            simp only [RItem.blocks, RItem.lproj, CAct.lproj_of_ends p he] at this
            grind
          by_cases hpq : p = q
          · subst hpq
            exact .send hp' pre post a r x hs he (by simpa using hM)
          · have hr : p = r := hqr.resolve_left hpq
            subst hr
            by_cases hmq : cap.mal q = true
            · cases hadq : c.adq (q, p) with
              | nil =>
                exact .injWait hp' pre post a q x hs he hpq hmq hadq
                  (by simp [hM, hpq, hmq, hadq])
              | cons m ms =>
                exact .inj hp' pre post a q x m ms hs he hpq hmq hadq
                  (by simp [hM, hpq, hmq, hadq])
            · exact .wait hp' pre post a q x hs he hpq (by simpa using hmq)
                (by simp [hM, hpq, hmq])

/-! ## The projection theorem -/

omit [DecidableEq V] in
/-- The items of a list of actions contribute no payload to a channel. -/
theorem chanPays_map_act (g : Stage) (s r : P) (c : List (CAct S P V)) :
    chanPays g s r (c.map .act) = [] :=
  chanPays_eq_nil _ _ _ _ (by simp) (by simp)

/-- The initial states are related. Analogue: the first goal of
`Viaduct.realizes_conc_gen`. -/
theorem concRel_init (cap : Caps P) (c : List (CAct S P V)) (hc : NoSelf c)
    (σ : P → V → ℕ) : ConcRel cap (distSys cap c σ).init (concSys cap c σ).init := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro s r
    simp [distSys, distSysR, concSys, concSysR, chanPays_map_act]
  · intro s r
    simp [distSys, distSysR, concSys, concSysR, chanPays_map_act]
  · intro s r
    simp [distSys, distSysR, concSys, concSysR, chanPays_map_act]
  · intro s r
    have h3 : ∀ k ∈ (c.map RItem.act).filterMap (RItem.rank s r), k = 3 := by
      intro k hk
      simp only [List.mem_filterMap, List.mem_map] at hk
      obtain ⟨_, ⟨a, -, rfl⟩, hk⟩ := hk
      simp only [RItem.rank] at hk
      grind
    exact List.pairwise_of_forall_mem_list (fun a ha b hb => by rw [h3 a ha, h3 b hb])
  · intro it hit
    simp only [concSys, concSysR, List.mem_map] at hit
    obtain ⟨a, ha, rfl⟩ := hit
    exact hc a ha

/-- The initial states of a well-formed choreography with conditionals are related. -/
theorem concRel_initC (cap : Caps P) (c : List (CStm S P V)) (hc : CStm.WFs c)
    (σ : P → V → ℕ) : ConcRel cap (distSysC cap c σ).init (concSysC cap c σ).init := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro s r
    simp [distSysC, distSysR, concSysC, concSysR, chanPays_map_item]
  · intro s r
    simp [distSysC, distSysR, concSysC, concSysR, chanPays_map_item]
  · intro s r
    simp [distSysC, distSysR, concSysC, concSysR, chanPays_map_item]
  · intro s r
    exact List.pairwise_of_forall_mem_list (fun a ha b hb => by
      rw [(rank_map_item s r c a ha).1, (rank_map_item s r c b hb).1])
  · intro it hit
    simp only [concSysC, concSysR, List.mem_map] at hit
    obtain ⟨st, hst, rfl⟩ := hit
    have := CStm.wf_of_wfs hc hst
    cases st <;> simpa [CStm.item, RItem.WF, CStm.WF] using this

omit [DecidableEq V] in
/-- The first action of the projection at `p` is the projection of the first item that
involves `p`. Analogue: `Viaduct.RStmt.step_self`. -/
theorem rproj_eq_of_splitP (p : P) (t : List (RItem S P V)) :
    (splitP (RItem.blocks p) t = none ∧ rproj p t = []) ∨
      ∃ pre it post, splitP (RItem.blocks p) t = some (pre, it, post) ∧
        t = pre ++ it :: post ∧ rproj p pre = [] ∧
        rproj p t = it.lproj p ++ rproj p post := by
  cases h : splitP (RItem.blocks p) t with
  | none => exact Or.inl ⟨rfl, rproj_eq_nil p t ((splitP_eq_none_iff _ _).1 h)⟩
  | some v =>
    obtain ⟨pre, it, post⟩ := v
    obtain ⟨rfl, -, h3⟩ := splitP_eq_some h
    have hpre := rproj_eq_nil p pre h3
    exact Or.inr ⟨pre, it, post, rfl, rfl, hpre, by simp [hpre]⟩

omit [DecidableEq V] in
/-- A step of a party other than `p` that replaces an item by items of the same projection at
`p` keeps the projection at `p`. Analogue: `Viaduct.RStmt.project_step_other`. -/
theorem rproj_replace (p : P) (pre post : List (RItem S P V)) (it : RItem S P V)
    (its : List (RItem S P V)) (h : rproj p its = it.lproj p) :
    rproj p (pre ++ its ++ post) = rproj p (pre ++ it :: post) := by
  simp [h]

omit [DecidableEq V] in
/-- `take_rel` at a message or a selection `mk g` from `q` to `r'` with the payload `m`, given
at every stage. -/
theorem take_rel_aux (cap : Caps P) {d : DSt S P V} {c : CSt S P V} (h : ConcRel cap d c)
    (q r' : P) (keep : IPay S → Bool) (mk : Stage → RItem S P V) (m : IPay S) (g : Stage)
    (pre post : List (RItem S P V))
    (hs : splitP (RItem.openOn q r') c.term = some (pre, mk g, post))
    (hg : g = .fly ∨ g = .lost)
    (hrank : ∀ g' s₁ r₁,
      (mk g').rank s₁ r₁ = (RItem.msg g' q r' m none : RItem S P V).rank s₁ r₁)
    (hpay : ∀ g₁ g' s₁ r₁ t, chanPays g₁ s₁ r₁ (mk g' :: t) =
      if g' = g₁ ∧ q = s₁ ∧ r' = r₁ then m :: chanPays g₁ s₁ r₁ t else chanPays g₁ s₁ r₁ t)
    (hproj : ∀ p g', g' ≠ .done → (mk g').lproj p = (mk .fly).lproj p)
    (hwfm : (mk .fly).WF cap → cap.mal q = false ∧ ∀ g', (mk g').WF cap)
    (hmv : ∀ f : IPay S → Stage, g = .fly →
      moveOpen q r' f c.term = some (pre ++ mk (f m) :: post, m))
    (hml : ∀ f : IPay S → Stage, g = .lost → moveOpen q r' f c.term = none) :
    (d.take q r' keep = none ∧
        moveOpen q r' (fun m => if keep m then .inb else .lost) c.term = none) ∨
      ∃ d' t m, d.take q r' keep = some (d', m) ∧
        moveOpen q r' (fun m => if keep m then .inb else .lost) c.term = some (t, m) ∧
        ConcRel cap d' { c with term := t } := by
  obtain ⟨ht, hb, hpre⟩ := splitP_eq_some hs
  have hpl : ∀ g', (g' = Stage.fly ∨ g' = Stage.lost) → chanPays g' q r' pre = [] := by
    intro g' hg'
    grind [RItem.openOn, chanPays_eq_nil]
  rcases hg with rfl | rfl
  · right
    have hord := h.ord q r'
    rw [ht] at hord
    have hrk : (mk .fly).rank q r' = some 2 := by rw [hrank]; simp [RItem.rank]
    have hpost := ord_post hord hrk
    have hprer := ord_pre hord hrk
    have hpost0 : ∀ g', (g' = Stage.inb ∨ g' = Stage.lost) →
        chanPays g' q r' post = [] := by
      intro g' hg'
      refine chanPays_eq_nil _ _ _ _ (fun m' x' hm => ?_) (fun b' n' dd' hm => ?_)
      · have := hpost _ hm
        rcases hg' with rfl | rfl <;> simp [RItem.rank] at this
      · have := hpost _ hm
        rcases hg' with rfl | rfl <;> simp [RItem.rank] at this
    have hw := h.wf
    rw [ht] at hw
    obtain ⟨hmq, hwfg⟩ := hwfm (hw (mk .fly) (by simp))
    have hcut : d.cut (q, r') = false := by
      rw [h.cut, ht]
      simp [hpay, hpl, hpost0]
    have hq : d.queue (q, r') = m :: chanPays .fly q r' post := by
      rw [h.queue, ht]
      simp [hpay, hpl]
    have hin : d.inbox (q, r') = chanPays .inb q r' pre := by
      rw [h.inbox, ht]
      simp [hmq, hpay, hpost0]
    have hprog : ∀ p g', g' ≠ Stage.done →
        rproj p c.term = rproj p (pre ++ mk g' :: post) := by
      intro p g' hg'
      rw [ht]
      simp [hproj p g' hg']
    have hwf : ∀ g', ∀ it ∈ pre ++ mk g' :: post, it.WF cap := by
      intro g' it hit
      simp only [List.mem_append, List.mem_cons] at hit
      rcases hit with hit | rfl | hit
      · exact hw _ (by simp [hit])
      · exact hwfg g'
      · exact hw _ (by simp [hit])
    have hordn : ∀ g', (g' = Stage.inb ∨ g' = Stage.lost) → ∀ s₁ r₁,
        ((pre ++ mk g' :: post).filterMap
          (RItem.rank s₁ r₁)).Pairwise (· ≤ ·) := by
      intro g' hg' s₁ r₁
      have ho := h.ord s₁ r₁
      rw [ht] at ho
      refine ord_replace ho (fun k hk => ?_)
      rw [hrank] at hk
      have hsr : q = s₁ ∧ r' = r₁ := by
        by_contra hne
        rcases hg' with rfl | rfl <;> simp [RItem.rank, hne] at hk
      obtain ⟨rfl, rfl⟩ := hsr
      have hk2 : k ≤ 2 := by
        rcases hg' with rfl | rfl <;> simp [RItem.rank] at hk <;> omega
      refine ⟨fun b hb j hj => ?_, fun b hb j hj => le_trans hk2 (hpost b hb j hj)⟩
      have hno := hpre b hb
      have hj2 := hprer b hb j hj
      have hj0 : j = 0 := by
        cases b with
        | act a =>
          have := (RItem.rank_act _ _ a j hj).1
          omega
        | msg g₂ q₂ r₂ m₂ x₂ => cases g₂ <;> grind [RItem.rank, RItem.openOn]
        | smsg g₂ q₂ r₂ b₂ n₂ d₂ => cases g₂ <;> grind [RItem.rank, RItem.openOn]
        | ite p₂ b₂ sel₂ c₁ c₂ => grind [RItem.rank]
        | jmp p₂ k₂ => simp [RItem.rank] at hj
      omega
    have hne : ∀ s₁ r₁, (s₁, r₁) ≠ (q, r') → ¬(q = s₁ ∧ r' = r₁) := by
      rintro s₁ r₁ he ⟨rfl, rfl⟩
      exact he rfl
    have hqueue : ∀ g', (g' = Stage.inb ∨ g' = Stage.lost) → ∀ s₁ r₁,
        Function.update d.queue (q, r') (chanPays .fly q r' post) (s₁, r₁) =
          chanPays .fly s₁ r₁ (pre ++ mk g' :: post) := by
      intro g' hg' s₁ r₁
      by_cases he : (s₁, r₁) = (q, r')
      · cases he
        rcases hg' with rfl | rfl <;> simp [hpay, hpl]
      · rw [Function.update_of_ne he, h.queue, ht]
        simp [hpay, hne s₁ r₁ he]
    cases hk : keep m with
    | true =>
      refine ⟨{ d with queue := Function.update d.queue (q, r') (chanPays .fly q r' post),
                       inbox := Function.update d.inbox (q, r') (d.inbox (q, r') ++ [m]) },
        pre ++ mk .inb :: post, m, by simp [DSt.take, hcut, hq, hk],
        by rw [hmv _ rfl]; simp [hk], ?_⟩
      refine ⟨fun p hp => (h.prog p hp).trans (hprog p .inb (by simp)), h.store,
        hqueue _ (Or.inl rfl), ?_, ?_, hordn _ (Or.inl rfl), hwf _⟩
      · intro s₁ r₁
        change Function.update d.inbox (q, r') (d.inbox (q, r') ++ [m]) (s₁, r₁) =
          if cap.mal s₁ then c.adq (s₁, r₁)
          else chanPays .inb s₁ r₁ (pre ++ mk .inb :: post)
        by_cases he : (s₁, r₁) = (q, r')
        · cases he
          simp [hmq, hin, hpay, hpost0]
        · rw [Function.update_of_ne he, h.inbox, ht]
          simp [hpay, hne s₁ r₁ he]
      · intro s₁ r₁
        change d.cut (s₁, r₁) =
          !(chanPays .lost s₁ r₁ (pre ++ mk .inb :: post)).isEmpty
        rw [h.cut, ht]
        simp [hpay]
    | false =>
      refine ⟨{ d with queue := Function.update d.queue (q, r') (chanPays .fly q r' post),
                       cut := Function.update d.cut (q, r') true },
        pre ++ mk .lost :: post, m, by simp [DSt.take, hcut, hq, hk],
        by rw [hmv _ rfl]; simp [hk], ?_⟩
      refine ⟨fun p hp => (h.prog p hp).trans (hprog p .lost (by simp)), h.store,
        hqueue _ (Or.inr rfl), ?_, ?_, hordn _ (Or.inr rfl), hwf _⟩
      · intro s₁ r₁
        change d.inbox (s₁, r₁) =
          if cap.mal s₁ then c.adq (s₁, r₁)
          else chanPays .inb s₁ r₁ (pre ++ mk .lost :: post)
        rw [h.inbox, ht]
        simp [hpay]
      · intro s₁ r₁
        change Function.update d.cut (q, r') true (s₁, r₁) =
          !(chanPays .lost s₁ r₁ (pre ++ mk .lost :: post)).isEmpty
        by_cases he : (s₁, r₁) = (q, r')
        · cases he
          simp [hpay]
        · rw [Function.update_of_ne he, h.cut, ht]
          simp [hpay, hne s₁ r₁ he]
  · left
    have hcut : d.cut (q, r') = true := by
      rw [h.cut, ht]
      simp [hpay]
    exact ⟨by simp [DSt.take, hcut], hml _ rfl⟩

omit [DecidableEq V] in
/-- The first undelivered message of a channel in the residual is the head of its queue.
Analogue: `Viaduct.ChanRel.queue_head`, `ChanRel.deliver`, `RStmt.deliverTo_project`. -/
theorem take_rel (cap : Caps P) {d : DSt S P V} {c : CSt S P V} (h : ConcRel cap d c)
    (s r : P) (keep : IPay S → Bool) :
    (d.take s r keep = none ∧
        moveOpen s r (fun m => if keep m then .inb else .lost) c.term = none) ∨
      ∃ d' t m, d.take s r keep = some (d', m) ∧
        moveOpen s r (fun m => if keep m then .inb else .lost) c.term = some (t, m) ∧
        ConcRel cap d' { c with term := t } := by
  cases hs : splitP (RItem.openOn s r) c.term with
  | none =>
    left
    have hno := (splitP_eq_none_iff _ _).1 hs
    have hq : d.queue (s, r) = [] := by
      rw [h.queue]
      grind [RItem.openOn, chanPays_eq_nil]
    exact ⟨by simp [DSt.take, hq], by simp [moveOpen, hs]⟩
  | some v =>
    obtain ⟨pre, it, post⟩ := v
    obtain ⟨ht, hb, hpre⟩ := splitP_eq_some hs
    cases it with
    | act a => simp [RItem.openOn] at hb
    | ite p b sel c₁ c₂ => simp [RItem.openOn] at hb
    | jmp p k => simp [RItem.openOn] at hb
    | msg g q r' m x =>
      have hb' : (g = .fly ∨ g = .lost) ∧ q = s ∧ r' = r := by simpa [RItem.openOn] using hb
      obtain ⟨hg, rfl, rfl⟩ := hb'
      exact take_rel_aux cap h q r' keep (fun g' => .msg g' q r' m x) m g pre post hs hg
        (fun g' s₁ r₁ => by simp [RItem.rank])
        (fun g₁ g' s₁ r₁ t => chanPays_cons_msg g₁ g' s₁ r₁ q r' m x t)
        (fun p g' hg' => by simp [RItem.lproj, hg'])
        (fun hw => ⟨hw.2 (by simp), fun g' => ⟨hw.1, fun _ => hw.2 (by simp)⟩⟩)
        (fun f hgf => by subst hgf; simp [moveOpen, hs])
        (fun f hgf => by subst hgf; simp [moveOpen, hs])
    | smsg g q r' b n dd =>
      have hb' : (g = .fly ∨ g = .lost) ∧ q = s ∧ r' = r := by simpa [RItem.openOn] using hb
      obtain ⟨hg, rfl, rfl⟩ := hb'
      exact take_rel_aux cap h q r' keep (fun g' => .smsg g' q r' b n dd) (selPay b) g pre post
        hs hg (fun g' s₁ r₁ => by simp [RItem.rank])
        (fun g₁ g' s₁ r₁ t => chanPays_cons_smsg g₁ g' s₁ r₁ q r' b n dd t)
        (fun p g' hg' => by simp [RItem.lproj, hg'])
        (fun hw => ⟨hw.2.1 (by simp), fun g' => ⟨hw.1, fun _ => hw.2.1 (by simp), hw.2.2⟩⟩)
        (fun f hgf => by subst hgf; simp [moveOpen, hs])
        (fun f hgf => by subst hgf; simp [moveOpen, hs])

/-! ## The structure of a step -/

/-- The items that replace the first item of party `p` at a step of `p`. -/
inductive IRw (cap : Caps P) (p : P) : RItem S P V → List (RItem S P V) → Prop
  | op (s : S.Foot) (a : (V → ℕ) → S.Act s) (x : V) : IRw cap p (.act (.op p s a x)) []
  | send (a : CAct S P V) (r : P) (x : Option V) (σ : V → ℕ) : a.ends = some (p, r, x) →
      IRw cap p (.act a) [.msg .fly p r (a.pay σ) x]
  | inj (a : CAct S P V) (q : P) (x : Option V) (m : IPay S) : a.ends = some (q, p, x) →
      cap.mal q = true → IRw cap p (.act a) [.msg .done q p m x]
  | recv (q : P) (m : IPay S) (x : Option V) :
      IRw cap p (.msg .inb q p m x) [.msg .done q p m x]
  | dec (b : (V → ℕ) → Bool) (sel : List P) (c₁ c₂ : List (CStm S P V)) (bit : Bool) :
      IRw cap p (.ite p b sel c₁ c₂) (decided p bit sel c₁ c₂)
  | srecv (q : P) (b : Bool) (n : ℕ) (dd : List (LAct S P V)) :
      IRw cap p (.smsg .inb q p b n dd) [.smsg .done q p b n dd]
  | jmp (k : List (LAct S P V)) : IRw cap p (.jmp p k) []

/-- The residual after an event: the residual before it, the residual with the first item of an
honest party replaced (`IRw`), or the residual with the first undelivered message of a channel
at another stage. -/
inductive TStep (cap : Caps P) : List (RItem S P V) → List (RItem S P V) → Prop
  | refl (t : List (RItem S P V)) : TStep cap t t
  | rw (p : P) (t pre : List (RItem S P V)) (x : RItem S P V) (xs post : List (RItem S P V)) :
      cap.mal p = false → splitP (RItem.blocks p) t = some (pre, x, post) → IRw cap p x xs →
      TStep cap t (pre ++ xs ++ post)
  | mv (s r : P) (t pre : List (RItem S P V)) (q r' : P) (m : IPay S) (x : Option V)
      (post : List (RItem S P V)) (g : Stage) :
      splitP (RItem.openOn s r) t = some (pre, .msg .fly q r' m x, post) →
      TStep cap t (pre ++ .msg g q r' m x :: post)
  | smv (s r : P) (t pre : List (RItem S P V)) (q r' : P) (b : Bool) (n : ℕ)
      (dd : List (LAct S P V)) (post : List (RItem S P V)) (g : Stage) :
      splitP (RItem.openOn s r) t = some (pre, .smsg .fly q r' b n dd, post) →
      TStep cap t (pre ++ .smsg g q r' b n dd :: post)

omit [DecidableEq V] in
/-- An item that replaces the first item of a party involves only the parties that item
involves. -/
theorem IRw.blocks {cap : Caps P} {p : P} {x : RItem S P V} {xs : List (RItem S P V)}
    (h : IRw cap p x xs) (u : P) :
    ∀ it ∈ xs, it.blocks u = true → x.blocks u = true := by
  cases h with
  | op s a x => simp
  | send a r x σ he =>
    intro it hit hb
    simp only [List.mem_singleton] at hit
    subst hit
    have hu : u = r := by simpa [RItem.blocks, RItem.lproj] using hb
    subst hu
    simp [RItem.blocks, RItem.lproj, CAct.lproj_of_ends u he]
  | inj a q x m he hmq => simp [RItem.blocks, RItem.lproj]
  | recv q m x => simp [RItem.blocks, RItem.lproj]
  | dec b sel c₁ c₂ bit => exact fun it hit hb => blocks_decided u p bit b sel c₁ c₂ it hit hb
  | srecv q b n dd => simp [RItem.blocks, RItem.lproj]
  | jmp k => simp

omit [DecidableEq V] in
/-- Moving the first undelivered message of a channel to another stage is a structural step of the
residual. -/
theorem moveOpen_tstep (cap : Caps P) {s r : P} {g : IPay S → Stage}
    {t t' : List (RItem S P V)} {m : IPay S} (hm : moveOpen s r g t = some (t', m)) :
    TStep cap t t' := by
  unfold moveOpen at hm
  split at hm
  · rename_i pre q r' m' x post heq
    simp only [Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact .mv s r t pre q r' m' x post _ heq
  · rename_i pre q r' b n dead post heq
    simp only [Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact .smv s r t pre q r' b n dead post _ heq
  · cases hm

omit [DecidableEq V] in
/-- A pure step whose result is reached by a structural step is a computation all of whose outcomes
are reached by structural steps. -/
theorem tstep_pure_aux [LawfulMonad T] (cap : Caps P) (t : List (RItem S P V))
    (v : List (Obs S P) × CSt S P V) (hv : TStep cap t v.2.term) :
    ∃ (ι : Type) (m : T ι) (o : ι → List (Obs S P)) (c' : ι → CSt S P V),
      (pure v : T _) = m >>= (fun i => pure (o i, c' i)) ∧
        ∀ i, TStep cap t (c' i).term :=
  ⟨PUnit, pure (), fun _ => v.1, fun _ => v.2, by simp, fun _ => hv⟩

/-- **The structure of a step**: every event is a computation of `T` followed by a pure choice
of the observations and of a state whose residual is a structural step (`TStep`) of the
residual before the event. -/
theorem CSt.step_tstep [LawfulMonad T] (cap : Caps P) (c : CSt S P V) (e : CEv S P) :
    ∃ (ι : Type) (m : T ι) (o : ι → List (Obs S P)) (c' : ι → CSt S P V),
      (CSt.step cap e).run c = m >>= (fun i => pure (o i, c' i)) ∧
        ∀ i, TStep cap c.term (c' i).term := by
  cases e with
  | step p =>
    change ∃ (ι : Type) (m : T ι) (o : ι → List (Obs S P)) (c' : ι → CSt S P V),
      c.pstep cap p = m >>= (fun i => pure (o i, c' i)) ∧ ∀ i, TStep cap c.term (c' i).term
    have hc := CSt.pstep_spec cap p c
    cases hc with
    | mal hp hM => rw [hM]; exact tstep_pure_aux cap _ _ (.refl _)
    | idle hp hs hM => rw [hM]; exact tstep_pure_aux cap _ _ (.refl _)
    | injWait hp pre post a q x hs he hq hmq hadq hM =>
      rw [hM]; exact tstep_pure_aux cap _ _ (.refl _)
    | wait hp pre post a q x hs he hq hmq hM => rw [hM]; exact tstep_pure_aux cap _ _ (.refl _)
    | stuck hp pre post g q m x hs hg hM => rw [hM]; exact tstep_pure_aux cap _ _ (.refl _)
    | decBad hp pre post b sel c₁ c₂ hs hk hM =>
      rw [hM]; exact tstep_pure_aux cap _ _ (.refl _)
    | decWait hp pre post q b sel c₁ c₂ hs hq hM =>
      rw [hM]; exact tstep_pure_aux cap _ _ (.refl _)
    | sstuck hp pre post g q b n dd hs hg hM => rw [hM]; exact tstep_pure_aux cap _ _ (.refl _)
    | op hp pre post s a x hs hM =>
      exact ⟨ℕ, _, fun _ => [], _, hM, fun n => by
        simpa using TStep.rw p c.term pre _ [] post hp hs (.op s a x)⟩
    | send hp pre post a r x hs he hM =>
      rw [hM]
      exact tstep_pure_aux cap _ _ (by
        simpa using TStep.rw p c.term pre _ _ post hp hs (.send a r x (c.store p) he))
    | inj hp pre post a q x m ms hs he hq hmq hadq hM =>
      rw [hM]
      exact tstep_pure_aux cap _ _ (by
        simpa using TStep.rw p c.term pre _ _ post hp hs (.inj a q x m he hmq))
    | recv hp pre post q m x hs hM =>
      rw [hM]
      exact tstep_pure_aux cap _ _ (by
        simpa using TStep.rw p c.term pre _ _ post hp hs (.recv q m x))
    | dec hp pre post b sel c₁ c₂ hs hk hM =>
      rw [hM]
      exact tstep_pure_aux cap _ _
        (TStep.rw p c.term pre _ _ post hp hs (.dec b sel c₁ c₂ (b (c.store p))))
    | srecv hp pre post q b n dd hs hM =>
      rw [hM]
      exact tstep_pure_aux cap _ _ (by
        simpa using TStep.rw p c.term pre _ _ post hp hs (.srecv q b n dd))
    | jmp hp pre post k hs hM =>
      rw [hM]
      exact tstep_pure_aux cap _ _ (by
        simpa using TStep.rw p c.term pre _ [] post hp hs (.jmp k))
  | deliver s r =>
    simp only [CSt.step, StateT.run]
    apply tstep_pure_aux
    split
    · rename_i heq
      exact moveOpen_tstep cap heq
    · exact .refl _
  | read s r =>
    simp only [CSt.step, StateT.run]
    apply tstep_pure_aux
    split
    · split
      · rename_i heq
        exact moveOpen_tstep cap heq
      · exact .refl _
    · exact .refl _
  | drop s r =>
    simp only [CSt.step, StateT.run]
    apply tstep_pure_aux
    split
    · split
      · rename_i heq
        exact moveOpen_tstep cap heq
      · exact .refl _
    · exact .refl _
  | inject s r m =>
    simp only [CSt.step, StateT.run]
    apply tstep_pure_aux
    split <;> exact .refl _
  | adv s a =>
    exact ⟨ℕ, S.place s a, fun n => [.outc n], fun _ => c, rfl, fun _ => .refl _⟩

/-- **A step of a party preserves the relation**: both systems place the same action, or
none, and the residual of the choreography makes a structural step (`TStep`). Analogue:
`Viaduct.run_rel`, `RStmt.step_self`, `RStmt.project_step_other`, `ChanRel.act`. -/
theorem pstep_rel_tstep [LawfulMonad T] (cap : Caps P) {d : DSt S P V} {c : CSt S P V}
    (h : ConcRel cap d c) (p : P) :
    ∃ (ι : Type) (m : T ι) (d' : ι → DSt S P V) (c' : ι → CSt S P V),
      d.pstep cap p = m >>= (fun i => pure ([], d' i)) ∧
      c.pstep cap p = m >>= (fun i => pure ([], c' i)) ∧
        ∀ i, ConcRel cap (d' i) (c' i) ∧ TStep cap c.term (c' i).term := by
  have pure_case : ∀ (D : DSt S P V) (C : CSt S P V), d.pstep cap p = pure ([], D) →
      c.pstep cap p = pure ([], C) → TStep cap c.term C.term → ConcRel cap D C →
      ∃ (ι : Type) (m : T ι) (d' : ι → DSt S P V) (c' : ι → CSt S P V),
        d.pstep cap p = m >>= (fun i => pure ([], d' i)) ∧
        c.pstep cap p = m >>= (fun i => pure ([], c' i)) ∧
          ∀ i, ConcRel cap (d' i) (c' i) ∧ TStep cap c.term (c' i).term :=
    fun D C h1 h2 hT h3 =>
      ⟨PUnit, pure (), fun _ => D, fun _ => C, by simp [h1], by simp [h2], fun _ => ⟨h3, hT⟩⟩
  have hc := CSt.pstep_spec cap p c
  cases hc with
  | mal hp hM => exact pure_case d c (by simp [DSt.pstep, hp]) hM (.refl _) h
  | idle hp hs hM =>
    have hpr : d.prog p = [] := by
      rw [h.prog p hp]
      exact rproj_eq_nil p _ ((splitP_eq_none_iff _ _).1 hs)
    exact pure_case d c (by simp [DSt.pstep, hp, hpr]) hM (.refl _) h
  | op hp pre post s a x hs hM =>
    obtain ⟨ht, -, hpre⟩ := splitP_eq_some hs
    have hpre0 := rproj_eq_nil p pre hpre
    have hprog : d.prog p = .lop s a x :: rproj p post := by
      rw [h.prog p hp, ht]
      simp [hpre0, RItem.lproj, CAct.lproj]
    refine ⟨ℕ, S.place s (a (c.store p)),
      fun n => { d with prog := Function.update d.prog p (rproj p post),
                        store := bindAt d.store p (some x) n },
      fun n => { c with term := pre ++ post, store := bindAt c.store p (some x) n },
      by simp [DSt.pstep, hp, hprog, h.store p hp], hM, fun n => ⟨?_, by
        simpa using TStep.rw p c.term pre _ [] post hp hs (.op s a x)⟩⟩
    refine ⟨?_, fun p' hp' => bindAt_congr cap h.store p (some x) n p' hp', ?_, ?_, ?_, ?_, ?_⟩
    · intro p' hp'
      by_cases hpp : p' = p
      · subst hpp
        simp [hpre0]
      · simp [h.prog p' hp', ht, RItem.lproj, CAct.lproj, hpp]
    · intro s₁ r₁
      simp [h.queue, ht]
    · intro s₁ r₁
      simp [h.inbox, ht]
    · intro s₁ r₁
      simp [h.cut, ht]
    · intro s₁ r₁
      have ho := h.ord s₁ r₁
      rw [ht] at ho
      exact ord_remove ho
    · intro it hit
      refine h.wf it ?_
      rw [ht]
      simp only [List.mem_append, List.mem_cons] at hit ⊢
      tauto
  | send hp pre post a r x hs he hM =>
    obtain ⟨ht, -, hpre⟩ := splitP_eq_some hs
    have hpre0 := rproj_eq_nil p pre hpre
    have hw := h.wf
    rw [ht] at hw
    have hpr : p ≠ r := hw (.act a) (by simp) p r x he
    have hprog : d.prog p = .lsend r (fun σ => a.pay σ) :: rproj p post := by
      rw [h.prog p hp, ht]
      simp [hpre0, RItem.lproj, CAct.lproj_of_ends p he, hpr]
    have hrk : (RItem.act a).rank p r = some 3 := by simp [RItem.rank, he]
    have hord := h.ord p r
    rw [ht] at hord
    have hpf : chanPays .fly p r post = [] :=
      chanPays_post_eq_nil hord hrk .fly 2 (by simp [RItem.rank]) (by omega)
    refine pure_case { d with prog := Function.update d.prog p (rproj p post),
                              queue := Function.update d.queue (p, r)
                                (d.queue (p, r) ++ [a.pay (c.store p)]) } _
      (by simp [DSt.pstep, hp, hprog, h.store p hp]) hM
      (by simpa using TStep.rw p c.term pre _ _ post hp hs (.send a r x (c.store p) he)) ?_
    refine ⟨?_, h.store, ?_, ?_, ?_, ?_, ?_⟩
    · intro p' hp'
      by_cases hpp : p' = p
      · subst hpp
        simp [hpre0, RItem.lproj, hpr]
      · simp [h.prog p' hp', ht, RItem.lproj,
          CAct.lproj_of_ends p' he, hpp]
    · intro s₁ r₁
      by_cases hsr : (s₁, r₁) = (p, r)
      · cases hsr
        simp [h.queue, ht, chanPays_cons_msg, hpf]
      · have hne : ¬(p = s₁ ∧ r = r₁) := by
          rintro ⟨rfl, rfl⟩
          exact hsr rfl
        simp [Function.update_of_ne hsr, h.queue, ht, chanPays_cons_msg, hne]
    · intro s₁ r₁
      simp [h.inbox, ht, chanPays_cons_msg]
    · intro s₁ r₁
      simp [h.cut, ht, chanPays_cons_msg]
    · intro s₁ r₁
      have ho := h.ord s₁ r₁
      rw [ht] at ho
      refine ord_replace ho (fun k hk => ?_)
      have hsr : p = s₁ ∧ r = r₁ := by
        by_contra hne
        simp [RItem.rank, hne] at hk
      obtain ⟨rfl, rfl⟩ := hsr
      have hk2 : k = 2 := by
        simp [RItem.rank] at hk
        omega
      subst hk2
      refine ⟨fun b hb j hj => ?_, fun b hb j hj => by
        have := ord_post hord hrk b hb j hj
        omega⟩
      have hj3 := ord_pre hord hrk b hb j hj
      have hne3 : j ≠ 3 := by
        rintro rfl
        have := RItem.rank_three_blocks _ _ b hj
        simp [hpre _ hb] at this
      omega
    · intro it hit
      simp only [List.mem_append, List.mem_cons] at hit
      rcases hit with hit | rfl | hit
      · exact hw _ (by simp [hit])
      · exact ⟨hpr, fun _ => hp⟩
      · exact hw _ (by simp [hit])
  | inj hp pre post a q x m ms hs he hq hmq hadq hM =>
    obtain ⟨ht, -, hpre⟩ := splitP_eq_some hs
    have hpre0 := rproj_eq_nil p pre hpre
    have hw := h.wf
    rw [ht] at hw
    have hprog : d.prog p = .lrecv q x :: rproj p post := by
      rw [h.prog p hp, ht]
      simp [hpre0, RItem.lproj, CAct.lproj_of_ends p he, hq]
    have hin : d.inbox (q, p) = m :: ms := by simp [h.inbox, hmq, hadq]
    refine pure_case { d with prog := Function.update d.prog p (rproj p post),
                              store := bindAt d.store p x m.valOf,
                              inbox := Function.update d.inbox (q, p) ms } _
      (by simp [DSt.pstep, hp, hprog, hin]) hM
      (by simpa using TStep.rw p c.term pre _ _ post hp hs (.inj a q x m he hmq)) ?_
    refine ⟨?_, bindAt_congr cap h.store p _ _, ?_, ?_, ?_, ?_, ?_⟩
    · intro p' hp'
      have hp'q : p' ≠ q := by
        rintro rfl
        simp [hp'] at hmq
      by_cases hpp : p' = p
      · subst hpp
        simp [hpre0, RItem.lproj]
      · simp [h.prog p' hp', ht, RItem.lproj,
          CAct.lproj_of_ends p' he, hpp, hp'q]
    · intro s₁ r₁
      simp [h.queue, ht, chanPays_cons_msg]
    · intro s₁ r₁
      by_cases hsr : (s₁, r₁) = (q, p)
      · cases hsr
        simp [hmq]
      · simp [Function.update_of_ne hsr, h.inbox, ht, chanPays_cons_msg]
    · intro s₁ r₁
      simp [h.cut, ht, chanPays_cons_msg]
    · intro s₁ r₁
      have ho := h.ord s₁ r₁
      rw [ht] at ho
      exact ord_replace ho (fun k hk => by simp [RItem.rank] at hk)
    · intro it hit
      simp only [List.mem_append, List.mem_cons] at hit
      rcases hit with hit | rfl | hit
      · exact hw _ (by simp [hit])
      · exact ⟨hq.symm, fun hne => absurd rfl hne⟩
      · exact hw _ (by simp [hit])
  | injWait hp pre post a q x hs he hq hmq hadq hM =>
    obtain ⟨ht, -, hpre⟩ := splitP_eq_some hs
    have hpre0 := rproj_eq_nil p pre hpre
    have hprog : d.prog p = .lrecv q x :: rproj p post := by
      rw [h.prog p hp, ht]
      simp [hpre0, RItem.lproj, CAct.lproj_of_ends p he, hq]
    have hin : d.inbox (q, p) = [] := by simp [h.inbox, hmq, hadq]
    exact pure_case d c (by simp [DSt.pstep, hp, hprog, hin]) hM (.refl _) h
  | wait hp pre post a q x hs he hq hmq hM =>
    obtain ⟨ht, -, hpre⟩ := splitP_eq_some hs
    have hpre0 := rproj_eq_nil p pre hpre
    have hprog : d.prog p = .lrecv q x :: rproj p post := by
      rw [h.prog p hp, ht]
      simp [hpre0, RItem.lproj, CAct.lproj_of_ends p he, hq]
    have hrk : (RItem.act a).rank q p = some 3 := by simp [RItem.rank, he]
    have hord := h.ord q p
    rw [ht] at hord
    have hin : d.inbox (q, p) = [] := by
      rw [h.inbox, ht]
      simp [hmq, chanPays_pre_eq_nil p pre hpre .inb (by simp) q,
        chanPays_post_eq_nil hord hrk .inb 0 (by simp [RItem.rank]) (by omega)]
    exact pure_case d c (by simp [DSt.pstep, hp, hprog, hin]) hM (.refl _) h
  | recv hp pre post q m x hs hM =>
    obtain ⟨ht, -, hpre⟩ := splitP_eq_some hs
    have hpre0 := rproj_eq_nil p pre hpre
    have hw := h.wf
    rw [ht] at hw
    have hwm := hw (.msg .inb q p m x) (by simp)
    have hmq : cap.mal q = false := hwm.2 (by simp)
    have hprog : d.prog p = .lrecv q x :: rproj p post := by
      rw [h.prog p hp, ht]
      simp [hpre0, RItem.lproj]
    have hpi := chanPays_pre_eq_nil p pre hpre .inb (by simp) q
    have hin : d.inbox (q, p) = m :: chanPays .inb q p post := by
      rw [h.inbox, ht]
      simp [hmq, chanPays_cons_msg, hpi]
    refine pure_case { d with prog := Function.update d.prog p (rproj p post),
                              store := bindAt d.store p x m.valOf,
                              inbox := Function.update d.inbox (q, p)
                                (chanPays .inb q p post) } _
      (by simp [DSt.pstep, hp, hprog, hin]) hM
      (by simpa using TStep.rw p c.term pre _ _ post hp hs (.recv q m x)) ?_
    refine ⟨?_, bindAt_congr cap h.store p _ _, ?_, ?_, ?_, ?_, ?_⟩
    · intro p' hp'
      by_cases hpp : p' = p
      · subst hpp
        simp [hpre0, RItem.lproj]
      · simp [h.prog p' hp', ht, RItem.lproj, hpp]
    · intro s₁ r₁
      simp [h.queue, ht, chanPays_cons_msg]
    · intro s₁ r₁
      by_cases hsr : (s₁, r₁) = (q, p)
      · cases hsr
        simp [hmq, chanPays_cons_msg, hpi]
      · have hne : ¬(q = s₁ ∧ p = r₁) := by
          rintro ⟨rfl, rfl⟩
          exact hsr rfl
        simp [Function.update_of_ne hsr, h.inbox, ht, chanPays_cons_msg, hne]
    · intro s₁ r₁
      simp [h.cut, ht, chanPays_cons_msg]
    · intro s₁ r₁
      have ho := h.ord s₁ r₁
      rw [ht] at ho
      exact ord_replace ho (fun k hk => by simp [RItem.rank] at hk)
    · intro it hit
      simp only [List.mem_append, List.mem_cons] at hit
      rcases hit with hit | rfl | hit
      · exact hw _ (by simp [hit])
      · exact ⟨hwm.1, fun hne => absurd rfl hne⟩
      · exact hw _ (by simp [hit])
  | stuck hp pre post g q m x hs hg hM =>
    obtain ⟨ht, -, hpre⟩ := splitP_eq_some hs
    have hpre0 := rproj_eq_nil p pre hpre
    have hw := h.wf
    rw [ht] at hw
    have hgd : g ≠ .done := by rcases hg with rfl | rfl <;> simp
    have hmq : cap.mal q = false := (hw (.msg g q p m x) (by simp)).2 hgd
    have hprog : d.prog p = .lrecv q x :: rproj p post := by
      rw [h.prog p hp, ht]
      simp [hpre0, RItem.lproj, hgd]
    have hord := h.ord q p
    rw [ht] at hord
    have hpi := chanPays_pre_eq_nil p pre hpre .inb (by simp) q
    have hin : d.inbox (q, p) = [] := by
      rw [h.inbox, ht]
      rcases hg with rfl | rfl
      · have hrk : (RItem.msg .fly q p m x : RItem S P V).rank q p = some 2 := by
          simp [RItem.rank]
        simp [hmq, chanPays_cons_msg, hpi,
          chanPays_post_eq_nil hord hrk .inb 0 (by simp [RItem.rank]) (by omega)]
      · have hrk : (RItem.msg .lost q p m x : RItem S P V).rank q p = some 1 := by
          simp [RItem.rank]
        simp [hmq, chanPays_cons_msg, hpi,
          chanPays_post_eq_nil hord hrk .inb 0 (by simp [RItem.rank]) (by omega)]
    exact pure_case d c (by simp [DSt.pstep, hp, hprog, hin]) hM (.refl _) h
  | decBad hp pre post b sel c₁ c₂ hs hk hM =>
    obtain ⟨ht, -, -⟩ := splitP_eq_some hs
    have hwi : (CStm.ite p b sel c₁ c₂).WF := h.wf (.ite p b sel c₁ c₂) (by simp [ht])
    exact absurd hwi.2.2.1 (by simp [hk])
  | dec hp pre post b sel c₁ c₂ hs _ hM =>
    obtain ⟨ht, -, hpre⟩ := splitP_eq_some hs
    have hpre0 := rproj_eq_nil p pre hpre
    have hw := h.wf
    rw [ht] at hw
    have hwi : (CStm.ite p b sel c₁ c₂).WF := hw (.ite p b sel c₁ c₂) (by simp)
    have hn : sel.Nodup := hwi.1
    have hprog : d.prog p = .lif b sel ((CStm.lprojs p c₁).length + 1) ::
        (CStm.lprojs p c₁ ++ .ljmp (CStm.lprojs p c₂).length ::
          (CStm.lprojs p c₂ ++ rproj p post)) := by
      rw [h.prog p hp, ht]
      simp [hpre0, RItem.lproj, CStm.lproj]
    refine pure_case { d with
        prog := Function.update d.prog p
          (rproj p (decided p (b (c.store p)) sel c₁ c₂ ++ post)),
        queue := fun ch => if ch.1 = p ∧ ch.2 ∈ sel then
          d.queue ch ++ [selPay (b (c.store p))] else d.queue ch } _
      (by
        cases hb : b (c.store p) <;>
          simp [DSt.pstep, hp, hprog, h.store p hp, hb, rproj_decided_self p _ b sel c₁ c₂ hwi,
            drop_length_succ]) hM
      (TStep.rw p c.term pre _ _ post hp hs (.dec b sel c₁ c₂ (b (c.store p)))) ?_
    refine ⟨?_, h.store, ?_, ?_, ?_, ?_, ?_⟩
    · intro p' hp'
      by_cases hpp : p' = p
      · subst hpp
        simp [hpre0]
      · simp [Function.update_of_ne hpp, h.prog p' hp', ht,
          rproj_decided_other p' p hpp _ b sel c₁ c₂ hwi]
    · intro s₁ r₁
      change (if s₁ = p ∧ r₁ ∈ sel then d.queue (s₁, r₁) ++ [selPay (b (c.store p))]
        else d.queue (s₁, r₁)) =
          chanPays .fly s₁ r₁ (pre ++ decided p (b (c.store p)) sel c₁ c₂ ++ post)
      by_cases hc : s₁ = p ∧ r₁ ∈ sel
      · obtain ⟨rfl, hr⟩ := hc
        have hrk : (RItem.ite s₁ b sel c₁ c₂ : RItem S P V).rank s₁ r₁ = some 3 := by
          simp [RItem.rank]
        have hord := h.ord s₁ r₁
        rw [ht] at hord
        have hpf : chanPays .fly s₁ r₁ post = [] :=
          chanPays_post_eq_nil hord hrk .fly 2 (by simp [RItem.rank]) (by omega)
        simp [h.queue, ht, chanPays_decided _ _ _ _ _ _ _ _ hn, hr, hpf]
      · simp [hc, h.queue, ht, chanPays_decided _ _ _ _ _ _ _ _ hn]
    · intro s₁ r₁
      simp [h.inbox, ht, chanPays_decided _ _ _ _ _ _ _ _ hn]
    · intro s₁ r₁
      simp [h.cut, ht, chanPays_decided _ _ _ _ _ _ _ _ hn]
    · intro s₁ r₁
      have ho := h.ord s₁ r₁
      rw [ht] at ho
      exact ord_decided _ ho hwi hpre
    · intro it hit
      simp only [List.mem_append] at hit
      rcases hit with (hit | hit) | hit
      · exact hw _ (by simp [hit])
      · exact wf_decided cap p hp _ b sel c₁ c₂ hwi it hit
      · exact hw _ (by simp [hit])
  | decWait hp pre post q b sel c₁ c₂ hs hq hM =>
    obtain ⟨ht, hbl, hpre⟩ := splitP_eq_some hs
    have hpre0 := rproj_eq_nil p pre hpre
    have hw := h.wf
    rw [ht] at hw
    have hwi : (CStm.ite q b sel c₁ c₂).WF := hw (.ite q b sel c₁ c₂) (by simp)
    have hps : p ∈ sel := by
      by_contra hns
      obtain ⟨h1, h2⟩ := lprojs_eq_nil_of_knows hwi.2.2.1 p hq hns
      simp [RItem.blocks, RItem.lproj, CStm.lproj, hq, hns, h1, h2] at hbl
    have hprog : d.prog p = .lsel q ((CStm.lprojs p c₁).length + 1) ::
        (CStm.lprojs p c₁ ++ .ljmp (CStm.lprojs p c₂).length ::
          (CStm.lprojs p c₂ ++ rproj p post)) := by
      rw [h.prog p hp, ht]
      simp [hpre0, RItem.lproj, CStm.lproj, hq, hps]
    by_cases hmq : cap.mal q = true
    · exact pure_case d c (by simp [DSt.pstep, hp, hprog, hmq]) hM (.refl _) h
    · have hrk : (RItem.ite q b sel c₁ c₂ : RItem S P V).rank q p = some 3 := by
        simp [RItem.rank]
      have hord := h.ord q p
      rw [ht] at hord
      have hin : d.inbox (q, p) = [] := by
        rw [h.inbox, ht]
        simp [hmq, chanPays_pre_eq_nil p pre hpre .inb (by simp) q,
          chanPays_post_eq_nil hord hrk .inb 0 (by simp [RItem.rank]) (by omega)]
      exact pure_case d c (by simp [DSt.pstep, hp, hprog, hmq, hin]) hM (.refl _) h
  | srecv hp pre post q b n dd hs hM =>
    obtain ⟨ht, -, hpre⟩ := splitP_eq_some hs
    have hpre0 := rproj_eq_nil p pre hpre
    have hw := h.wf
    rw [ht] at hw
    have hwm := hw (.smsg .inb q p b n dd) (by simp)
    have hmq : cap.mal q = false := hwm.2.1 (by simp)
    have hprog : d.prog p = .lsel q n :: (dd ++ rproj p post) := by
      rw [h.prog p hp, ht]
      simp [hpre0, RItem.lproj]
    have hpi := chanPays_pre_eq_nil p pre hpre .inb (by simp) q
    have hin : d.inbox (q, p) = selPay b :: chanPays .inb q p post := by
      rw [h.inbox, ht]
      simp [hmq, chanPays_cons_smsg, hpi]
    have hdrop : (if (selPay b : IPay S).valOf = 0 then (dd ++ rproj p post).drop n
        else dd ++ rproj p post) = rproj p post := by
      have := hwm.2.2
      cases b <;> simp_all [selPay, IPay.valOf]
    refine pure_case { d with prog := Function.update d.prog p (rproj p post),
                              inbox := Function.update d.inbox (q, p)
                                (chanPays .inb q p post) } _
      (by simp [DSt.pstep, hp, hprog, hin, hmq, hdrop]) hM
      (by simpa using TStep.rw p c.term pre _ _ post hp hs (.srecv q b n dd)) ?_
    refine ⟨?_, h.store, ?_, ?_, ?_, ?_, ?_⟩
    · intro p' hp'
      by_cases hpp : p' = p
      · subst hpp
        simp [hpre0, RItem.lproj]
      · simp [h.prog p' hp', ht, RItem.lproj, hpp]
    · intro s₁ r₁
      simp [h.queue, ht, chanPays_cons_smsg]
    · intro s₁ r₁
      by_cases hsr : (s₁, r₁) = (q, p)
      · cases hsr
        simp [hmq, chanPays_cons_smsg, hpi]
      · have hne : ¬(q = s₁ ∧ p = r₁) := by
          rintro ⟨rfl, rfl⟩
          exact hsr rfl
        simp [Function.update_of_ne hsr, h.inbox, ht, chanPays_cons_smsg, hne]
    · intro s₁ r₁
      simp [h.cut, ht, chanPays_cons_smsg]
    · intro s₁ r₁
      have ho := h.ord s₁ r₁
      rw [ht] at ho
      exact ord_replace ho (fun k hk => by simp [RItem.rank] at hk)
    · intro it hit
      simp only [List.mem_append, List.mem_cons] at hit
      rcases hit with hit | rfl | hit
      · exact hw _ (by simp [hit])
      · exact ⟨hwm.1, fun hne => absurd rfl hne, hwm.2.2⟩
      · exact hw _ (by simp [hit])
  | sstuck hp pre post g q b n dd hs hg hM =>
    obtain ⟨ht, -, hpre⟩ := splitP_eq_some hs
    have hpre0 := rproj_eq_nil p pre hpre
    have hw := h.wf
    rw [ht] at hw
    have hgd : g ≠ .done := by rcases hg with rfl | rfl <;> simp
    have hmq : cap.mal q = false := (hw (.smsg g q p b n dd) (by simp)).2.1 hgd
    have hprog : d.prog p = .lsel q n :: (dd ++ rproj p post) := by
      rw [h.prog p hp, ht]
      simp [hpre0, RItem.lproj, hgd]
    have hord := h.ord q p
    rw [ht] at hord
    have hpi := chanPays_pre_eq_nil p pre hpre .inb (by simp) q
    have hin : d.inbox (q, p) = [] := by
      rw [h.inbox, ht]
      rcases hg with rfl | rfl
      · have hrk : (RItem.smsg .fly q p b n dd : RItem S P V).rank q p = some 2 := by
          simp [RItem.rank]
        simp [hmq, chanPays_cons_smsg, hpi,
          chanPays_post_eq_nil hord hrk .inb 0 (by simp [RItem.rank]) (by omega)]
      · have hrk : (RItem.smsg .lost q p b n dd : RItem S P V).rank q p = some 1 := by
          simp [RItem.rank]
        simp [hmq, chanPays_cons_smsg, hpi,
          chanPays_post_eq_nil hord hrk .inb 0 (by simp [RItem.rank]) (by omega)]
    exact pure_case d c (by simp [DSt.pstep, hp, hprog, hmq, hin]) hM (.refl _) h
  | jmp hp pre post k hs hM =>
    obtain ⟨ht, -, hpre⟩ := splitP_eq_some hs
    have hpre0 := rproj_eq_nil p pre hpre
    have hprog : d.prog p = .ljmp k.length :: (k ++ rproj p post) := by
      rw [h.prog p hp, ht]
      simp [hpre0, RItem.lproj]
    refine pure_case { d with prog := Function.update d.prog p (rproj p post) } _
      (by simp [DSt.pstep, hp, hprog, LAct.ljmp]) hM
      (by simpa using TStep.rw p c.term pre _ [] post hp hs (.jmp k)) ?_
    refine ⟨?_, h.store, ?_, ?_, ?_, ?_, ?_⟩
    · intro p' hp'
      by_cases hpp : p' = p
      · subst hpp
        simp [hpre0]
      · simp [h.prog p' hp', ht, RItem.lproj, hpp]
    · intro s₁ r₁
      simp [h.queue, ht]
    · intro s₁ r₁
      simp [h.inbox, ht]
    · intro s₁ r₁
      simp [h.cut, ht]
    · intro s₁ r₁
      have ho := h.ord s₁ r₁
      rw [ht] at ho
      exact ord_remove ho
    · intro it hit
      refine h.wf it ?_
      rw [ht]
      simp only [List.mem_append, List.mem_cons] at hit ⊢
      tauto

/-- **A step of a party preserves the relation**: both systems place the same action, or
none. Analogue: `Viaduct.run_rel`, `RStmt.step_self`, `RStmt.project_step_other`, `ChanRel.act`. -/
theorem pstep_rel [LawfulMonad T] (cap : Caps P) {d : DSt S P V} {c : CSt S P V}
    (h : ConcRel cap d c) (p : P) :
    ∃ (ι : Type) (m : T ι) (d' : ι → DSt S P V) (c' : ι → CSt S P V),
      d.pstep cap p = m >>= (fun i => pure ([], d' i)) ∧
      c.pstep cap p = m >>= (fun i => pure ([], c' i)) ∧ ∀ i, ConcRel cap (d' i) (c' i) := by
  obtain ⟨ι, m, d', c', h1, h2, h3⟩ := pstep_rel_tstep cap h p
  exact ⟨ι, m, d', c', h1, h2, fun i => (h3 i).1⟩

omit [DecidableEq V] in
/-- An injection preserves the relation. Analogue: `Viaduct.ProjAct.adq_net`. -/
theorem inject_rel (cap : Caps P) {d : DSt S P V} {c : CSt S P V} (h : ConcRel cap d c)
    (s r : P) (m : IPay S) (hs : cap.mal s = true) :
    ConcRel cap { d with inbox := Function.update d.inbox (s, r) (d.inbox (s, r) ++ [m]) }
      { c with adq := Function.update c.adq (s, r) (c.adq (s, r) ++ [m]) } := by
  refine ⟨h.prog, h.store, h.queue, ?_, h.cut, h.ord, h.wf⟩
  intro s' r'
  have hi := h.inbox s' r'
  by_cases he : (s', r') = (s, r)
  · cases he
    simp [hs, hi]
  · simp [Function.update_of_ne he, hi]

/-- **The projection theorem, step form** (Acay et al., Thm VII.1, over an instrument monad):
the distributed system of the projections and the concurrent choreography are related by
`ConcRel` at every event. Analogue: `Viaduct.step_rel`. -/
theorem stepRelH_dist_concR [LawfulMonad T] (cap : Caps P) (t : List (RItem S P V))
    (σ : P → V → ℕ) : StepRelH (distSysR cap t σ) (concSysR cap t σ) (ConcRel cap) := by
  intro d c0 e h
  cases e with
  | step p =>
    obtain ⟨ι, m, d', c', h1, h2, h3⟩ := pstep_rel cap h p
    exact ⟨ι, m, fun _ => [], d', c', h1, h2, h3⟩
  | deliver s r =>
    simp only [distSysR, concSysR, DSt.step, CSt.step, StateT.run]
    rcases take_rel cap h s r (fun _ => true) with ⟨h1, h2⟩ | ⟨d', t, m, h1, h2, h3⟩
    · simp only [ite_true] at h2
      rw [h1, h2]
      exact stepRelH_pure _ h
    · simp only [ite_true] at h2
      rw [h1, h2]
      exact stepRelH_pure _ h3
  | read s r =>
    simp only [distSysR, concSysR, DSt.step, CSt.step, StateT.run]
    have hg : (fun m : IPay S => if (!IPay.isRes m) = true then Stage.inb else Stage.lost) =
        fun m => if IPay.isRes m = true then Stage.lost else Stage.inb := by
      funext m
      cases IPay.isRes m <;> rfl
    split
    · rcases take_rel cap h s r (fun m => !IPay.isRes m) with ⟨h1, h2⟩ | ⟨d', t, m, h1, h2, h3⟩
      · rw [hg] at h2
        rw [h1, h2]
        exact stepRelH_pure _ h
      · rw [hg] at h2
        rw [h1, h2]
        exact stepRelH_pure _ h3
    · exact stepRelH_pure _ h
  | drop s r =>
    simp only [distSysR, concSysR, DSt.step, CSt.step, StateT.run]
    split
    · rcases take_rel cap h s r (fun _ => false) with ⟨h1, h2⟩ | ⟨d', t, m, h1, h2, h3⟩
      · simp only [Bool.false_eq_true, ite_false] at h2
        rw [h1, h2]
        exact stepRelH_pure _ h
      · simp only [Bool.false_eq_true, ite_false] at h2
        rw [h1, h2]
        exact stepRelH_pure _ h3
    · exact stepRelH_pure _ h
  | inject s r m =>
    simp only [distSysR, concSysR, DSt.step, CSt.step, StateT.run]
    split
    · exact stepRelH_pure _ (inject_rel cap h s r m (by assumption))
    · exact stepRelH_pure _ h
  | adv s a =>
    exact ⟨ℕ, S.place s a, fun n => [.outc n], fun _ => d, fun _ => c0, rfl, rfl, fun _ => h⟩

/-- The projection theorem, step form, for a choreography without conditionals. -/
theorem stepRelH_dist_conc [LawfulMonad T] (cap : Caps P) (c : List (CAct S P V))
    (σ : P → V → ℕ) : StepRelH (distSys cap c σ) (concSys cap c σ) (ConcRel cap) :=
  stepRelH_dist_concR cap _ σ

/-- **The projection theorem with conditionals, step form**: the distributed system of the
projections of a choreography with conditionals and the concurrent choreography are related by
`ConcRel` at every event. -/
theorem stepRelH_dist_concC [LawfulMonad T] (cap : Caps P) (c : List (CStm S P V))
    (σ : P → V → ℕ) : StepRelH (distSysC cap c σ) (concSysC cap c σ) (ConcRel cap) :=
  stepRelH_dist_concR cap _ σ

/-- **The projection theorem**: no environment over `T` distinguishes the distributed system
of the projections from the concurrent choreography. -/
theorem distSys_obsEq_concSys [LawfulMonad T] (cap : Caps P) (c : List (CAct S P V))
    (hc : NoSelf c) (σ : P → V → ℕ) : ObsEqH (distSys cap c σ) (concSys cap c σ) :=
  obsEqH_of_stepRelH (concRel_init cap c hc σ) (stepRelH_dist_conc cap c σ)

/-- **The projection theorem with conditionals**: for a well-formed choreography with
conditionals (distinct endpoints, knowledge of choice), no environment over `T` distinguishes
the distributed system of the projections from the concurrent choreography, whatever parties
are malicious. -/
theorem distSys_obsEq_concSysC [LawfulMonad T] (cap : Caps P) (c : List (CStm S P V))
    (hc : CStm.WFs c) (σ : P → V → ℕ) : ObsEqH (distSysC cap c σ) (concSysC cap c σ) :=
  obsEqH_of_stepRelH (concRel_initC cap c hc σ) (stepRelH_dist_concC cap c σ)

/-! ## Step diamonds and ownership -/

/-- The footprint of the next action of party `p`. -/
def CSt.nextFoot (p : P) (c : CSt S P V) : Option S.Foot :=
  match splitP (RItem.blocks p) c.term with
  | some (_, .act (.op _ s _ _), _) => some s
  | _ => none

/-- The store of a party after `n` is bound to `x`. -/
def bindv (σ : V → ℕ) (x : Option V) (n : ℕ) : V → ℕ :=
  match x with
  | some x => Function.update σ x n
  | none => σ

/-- Binding updates the store of one party by `bindv`. -/
theorem bindAt_eq (σ : P → V → ℕ) (p : P) (x : Option V) (n : ℕ) :
    bindAt σ p x n = Function.update σ p (bindv (σ p) x n) := by
  cases x <;> simp [bindAt, bindv]

omit [DecidableEq V] in
/-- Overwriting the injected queues of the channels to `p` with their current contents is the
identity. -/
theorem adq_row_eq (adq : P × P → List (IPay S)) (p : P) (row : P → List (IPay S))
    (hrow : ∀ q', adq (q', p) = row q') :
    (fun k : P × P => if k.2 = p then row k.1 else adq k) = adq := by
  funext ⟨a, b⟩
  by_cases h : b = p
  · subst h
    simp [hrow]
  · simp [h]

omit [DecidableEq V] in
/-- Updating one entry of the row of injected queues to `p` is an update of the queue of that
channel. -/
theorem adq_row_update (adq : P × P → List (IPay S)) (p q : P) (row : P → List (IPay S))
    (hrow : ∀ q', adq (q', p) = row q') (ms : List (IPay S)) :
    (fun k : P × P => if k.2 = p then Function.update row q ms k.1 else adq k) =
      Function.update adq (q, p) ms := by
  funext ⟨a, b⟩
  by_cases h : b = p
  · subst h
    by_cases ha : a = q
    · subst ha
      simp
    · simp [ha, hrow]
  · simp [h]

/-- A local description of the step of the honest party `p` at its first item `x`, from its
store `σp` and the injected messages `row` of the channels to `p`: a placed action or none,
then the items that replace `x`, the store of `p` and the injected messages. The items that
replace `x` involve no other party than `x` does. -/
def CSt.LocStep (cap : Caps P) (p : P) (x : RItem S P V) (σp : V → ℕ)
    (row : P → List (IPay S)) : Prop :=
  ∃ (m : T ℕ) (xs : ℕ → List (RItem S P V)) (σ' : ℕ → V → ℕ)
    (row' : ℕ → P → List (IPay S)),
    (m = pure 0 ∨ ∃ s a y, x = .act (.op p s a y) ∧ m = S.place s (a σp)) ∧
    (∀ n u, u ≠ p → ∀ it ∈ xs n, it.blocks u = true → x.blocks u = true) ∧
    ∀ (c : CSt S P V) (pre post : List (RItem S P V)),
      splitP (RItem.blocks p) c.term = some (pre, x, post) → c.store p = σp →
      (∀ q', c.adq (q', p) = row q') →
      c.pstep cap p = m >>= fun n => pure ([], ⟨pre ++ xs n ++ post,
        Function.update c.store p (σ' n), fun k => if k.2 = p then row' n k.1 else c.adq k⟩)

/-- A step given by a fixed replacement of items, store and injected queues satisfies the local
description of steps, provided the replacing items involve no new party. -/
theorem CSt.LocStep.of_pure [LawfulMonad T] (cap : Caps P) {p : P} {x : RItem S P V}
    {σp : V → ℕ} {row : P → List (IPay S)} (xs0 : List (RItem S P V)) (σ0 : V → ℕ)
    (row0 : P → List (IPay S))
    (hmono : ∀ u, u ≠ p → ∀ it ∈ xs0, it.blocks u = true → x.blocks u = true)
    (heq : ∀ (c : CSt S P V) (pre post : List (RItem S P V)),
      splitP (RItem.blocks p) c.term = some (pre, x, post) → c.store p = σp →
      (∀ q', c.adq (q', p) = row q') →
      c.pstep cap p = pure ([], ⟨pre ++ xs0 ++ post, Function.update c.store p σ0,
        fun k => if k.2 = p then row0 k.1 else c.adq k⟩)) :
    CSt.LocStep cap p x σp row :=
  ⟨pure 0, fun _ => xs0, fun _ => σ0, fun _ => row0, Or.inl rfl, fun _ => hmono,
    fun c pre post hs hσ hrow => by rw [heq c pre post hs hσ hrow, pure_bind]⟩

/-- A step with no effect satisfies the local description of steps. -/
theorem CSt.LocStep.noop [LawfulMonad T] (cap : Caps P) {p : P} {x : RItem S P V}
    {σp : V → ℕ} {row : P → List (IPay S)}
    (heq : ∀ (c : CSt S P V) (pre post : List (RItem S P V)),
      splitP (RItem.blocks p) c.term = some (pre, x, post) → c.store p = σp →
      (∀ q', c.adq (q', p) = row q') → c.pstep cap p = pure ([], c)) :
    CSt.LocStep cap p x σp row := by
  refine CSt.LocStep.of_pure cap [x] σp row (fun u _ it hit hb => ?_)
    (fun c pre post hs hσ hrow => ?_)
  · simp only [List.mem_singleton] at hit
    subst hit
    exact hb
  · obtain ⟨ht, -, -⟩ := splitP_eq_some hs
    rw [heq c pre post hs hσ hrow, adq_row_eq c.adq p row hrow, ← hσ, Function.update_eq_self]
    cases c
    simp_all

/-- Every step of an honest party at its first item has a local description. -/
theorem CSt.locStep [LawfulMonad T] (cap : Caps P) {p : P} (hp : cap.mal p = false)
    (x : RItem S P V) (hx : x.blocks p = true) (σp : V → ℕ) (row : P → List (IPay S)) :
    CSt.LocStep cap p x σp row := by
  have hdone : ∀ (q : P) (m : IPay S) (y : Option V) (u : P),
      ∀ it ∈ [RItem.msg (S := S) (V := V) .done q p m y], it.blocks u = true →
        x.blocks u = true := by
    intro q m y u it hit hb
    simp only [List.mem_singleton] at hit
    subst hit
    simp [RItem.blocks, RItem.lproj] at hb
  cases x with
  | msg g q r m y =>
    have hgr : g ≠ .done ∧ p = r := by simpa [RItem.blocks, RItem.lproj] using hx
    obtain ⟨hg, rfl⟩ := hgr
    cases g with
    | done => exact absurd rfl hg
    | inb =>
      refine CSt.LocStep.of_pure cap [.msg .done q p m y] (bindv σp y m.valOf) row
        (fun u _ => hdone q m y u) (fun c pre post hs hσ hrow => ?_)
      subst hσ
      simp [CSt.pstep, hp, hs, bindAt_eq, adq_row_eq c.adq p row hrow]
    | fly =>
      exact CSt.LocStep.noop cap (fun c pre post hs hσ hrow => by simp [CSt.pstep, hp, hs])
    | lost =>
      exact CSt.LocStep.noop cap (fun c pre post hs hσ hrow => by simp [CSt.pstep, hp, hs])
  | act a =>
    cases he : a.ends with
    | none =>
      obtain ⟨q, s, f, y, rfl⟩ := CAct.ends_eq_none he
      have hpq : p = q := by simpa [RItem.blocks, RItem.lproj, CAct.lproj] using hx
      subst hpq
      refine ⟨S.place s (f σp), fun _ => [], fun n => Function.update σp y n, fun _ => row,
        Or.inr ⟨s, f, y, rfl, rfl⟩, fun n u _ it hit => by simp at hit,
        fun c pre post hs hσ hrow => ?_⟩
      subst hσ
      simp [CSt.pstep, hp, hs, bindAt, adq_row_eq c.adq p row hrow]
    | some v =>
      obtain ⟨q, r, y⟩ := v
      have hqr : p = q ∨ p = r := by
        have := hx
        simp only [RItem.blocks, RItem.lproj, CAct.lproj_of_ends p he] at this
        grind
      by_cases hpq : p = q
      · subst hpq
        refine CSt.LocStep.of_pure cap [.msg .fly p r (a.pay σp) y] σp row
          (fun u hu it hit hb => ?_) (fun c pre post hs hσ hrow => ?_)
        · simp only [List.mem_singleton] at hit
          subst hit
          have hur : u = r := by simpa [RItem.blocks, RItem.lproj] using hb
          subst hur
          simp [RItem.blocks, RItem.lproj, CAct.lproj_of_ends u he]
        · subst hσ
          rw [CSt.pstep_act_eq hp hs he]
          simp [adq_row_eq c.adq p row hrow]
      · have hr : p = r := hqr.resolve_left hpq
        subst hr
        by_cases hmq : cap.mal q = true
        · cases hrq : row q with
          | nil =>
            exact CSt.LocStep.noop cap (fun c pre post hs hσ hrow => by
              rw [CSt.pstep_act_eq hp hs he]
              simp [hpq, hmq, hrow, hrq])
          | cons m ms =>
            refine CSt.LocStep.of_pure cap [.msg .done q p m y] (bindv σp y m.valOf)
              (Function.update row q ms) (fun u _ => hdone q m y u)
              (fun c pre post hs hσ hrow => ?_)
            subst hσ
            rw [CSt.pstep_act_eq hp hs he]
            simp [hpq, hmq, hrow, hrq, bindAt_eq, adq_row_update c.adq p q row hrow ms]
        · exact CSt.LocStep.noop cap (fun c pre post hs hσ hrow => by
            rw [CSt.pstep_act_eq hp hs he]
            simp [hpq, hmq])
  | ite q b sel c₁ c₂ =>
    by_cases hpq : p = q
    · subst hpq
      cases hk : knows p sel c₁ c₂ with
      | false =>
        exact CSt.LocStep.noop cap (fun c pre post hs hσ hrow => by
          simp [CSt.pstep, hp, hs, hk])
      | true =>
        refine CSt.LocStep.of_pure cap (decided p (b σp) sel c₁ c₂) σp row
          (fun u _ it hit hb => blocks_decided u p _ b sel c₁ c₂ it hit hb)
          (fun c pre post hs hσ hrow => ?_)
        subst hσ
        simp [CSt.pstep, hp, hs, hk, adq_row_eq c.adq p row hrow]
    · exact CSt.LocStep.noop cap (fun c pre post hs hσ hrow => by
        simp [CSt.pstep, hp, hs, hpq])
  | smsg g q r b n dd =>
    have hgr : g ≠ .done ∧ p = r := by simpa [RItem.blocks, RItem.lproj] using hx
    obtain ⟨hg, rfl⟩ := hgr
    cases g with
    | done => exact absurd rfl hg
    | inb =>
      refine CSt.LocStep.of_pure cap [.smsg .done q p b n dd] σp row
        (fun u _ it hit hb => ?_) (fun c pre post hs hσ hrow => ?_)
      · simp only [List.mem_singleton] at hit
        subst hit
        simp [RItem.blocks, RItem.lproj] at hb
      · subst hσ
        simp [CSt.pstep, hp, hs, adq_row_eq c.adq p row hrow]
    | fly =>
      exact CSt.LocStep.noop cap (fun c pre post hs hσ hrow => by simp [CSt.pstep, hp, hs])
    | lost =>
      exact CSt.LocStep.noop cap (fun c pre post hs hσ hrow => by simp [CSt.pstep, hp, hs])
  | jmp r k =>
    have hpr : p = r := by simpa [RItem.blocks, RItem.lproj] using hx
    subst hpr
    refine CSt.LocStep.of_pure cap [] σp row (fun u _ it hit => by simp at hit)
      (fun c pre post hs hσ hrow => ?_)
    subst hσ
    simp [CSt.pstep, hp, hs, adq_row_eq c.adq p row hrow]

/-- A step of a malicious party has no effect. -/
theorem CSt.pstep_mal {cap : Caps P} {p : P} (hp : cap.mal p = true) (c : CSt S P V) :
    c.pstep cap p = pure ([], c) := by
  simp [CSt.pstep, hp]

/-- A step of a party that no item involves has no effect. -/
theorem CSt.pstep_idle {cap : Caps P} {p : P} {c : CSt S P V}
    (hs : splitP (RItem.blocks p) c.term = none) : c.pstep cap p = pure ([], c) := by
  by_cases hp : cap.mal p = true <;> simp [CSt.pstep, hp, hs]

/-- The steps of two honest parties whose first items lie at distinct positions, the item of
`p` first: both orders run the two local steps. -/
theorem CSt.pstep_two [LawfulMonad T] (cap : Caps P) {p q : P} (hpq : p ≠ q)
    (hp : cap.mal p = false) (hq : cap.mal q = false) (c : CSt S P V)
    (preP mid postQ : List (RItem S P V)) (xP xQ : RItem S P V)
    (ht : c.term = preP ++ xP :: (mid ++ xQ :: postQ))
    (hPp : ∀ b ∈ preP, b.blocks p = false) (hPq : ∀ b ∈ preP, b.blocks q = false)
    (hxP : xP.blocks p = true) (hxPq : xP.blocks q = false)
    (hMq : ∀ b ∈ mid, b.blocks q = false) (hxQ : xQ.blocks q = true) :
    ∃ (mP mQ : T ℕ) (R : ℕ → ℕ → CSt S P V),
      (mP = pure 0 ∨ ∃ s a y, xP = .act (.op p s a y) ∧ mP = S.place s (a (c.store p))) ∧
      (mQ = pure 0 ∨ ∃ s a y, xQ = .act (.op q s a y) ∧ mQ = S.place s (a (c.store q))) ∧
      (∀ f : List (Obs S P) → List (Obs S P) → List (Obs S P),
        (c.pstep cap p >>= fun x => x.2.pstep cap q >>= fun y => pure (f x.1 y.1, y.2)) =
          mP >>= fun n => mQ >>= fun n' => pure (f [] [], R n n')) ∧
      (∀ f : List (Obs S P) → List (Obs S P) → List (Obs S P),
        (c.pstep cap q >>= fun y => y.2.pstep cap p >>= fun x => pure (f x.1 y.1, x.2)) =
          mQ >>= fun n' => mP >>= fun n => pure (f [] [], R n n')) := by
  obtain ⟨mP, xsP, σP, rowP, hmP, monoP, eqP⟩ :=
    CSt.locStep cap hp xP hxP (c.store p) (fun q' => c.adq (q', p))
  obtain ⟨mQ, xsQ, σQ, rowQ, hmQ, monoQ, eqQ⟩ :=
    CSt.locStep cap hq xQ hxQ (c.store q) (fun q' => c.adq (q', q))
  have hsP : splitP (RItem.blocks p) c.term = some (preP, xP, mid ++ xQ :: postQ) := by
    rw [ht]
    exact splitP_append _ _ _ _ hPp hxP
  have hsQ : splitP (RItem.blocks q) c.term = some (preP ++ xP :: mid, xQ, postQ) := by
    rw [ht]
    have := splitP_append (RItem.blocks q) (preP ++ xP :: mid) xQ postQ (by
      intro b hb
      simp only [List.mem_append, List.mem_cons] at hb
      rcases hb with hb | rfl | hb
      · exact hPq b hb
      · exact hxPq
      · exact hMq b hb) hxQ
    simpa using this
  refine ⟨mP, mQ, fun n n' => ⟨preP ++ xsP n ++ mid ++ xsQ n' ++ postQ,
    Function.update (Function.update c.store p (σP n)) q (σQ n'),
    fun k => if k.2 = q then rowQ n' k.1 else if k.2 = p then rowP n k.1 else c.adq k⟩,
    hmP, hmQ, ?_, ?_⟩
  · intro f
    rw [eqP c _ _ hsP rfl (fun _ => rfl)]
    simp only [bind_assoc, pure_bind]
    congr 1
    funext n
    have e := eqQ ⟨preP ++ xsP n ++ (mid ++ xQ :: postQ), Function.update c.store p (σP n),
      fun k => if k.2 = p then rowP n k.1 else c.adq k⟩ (preP ++ xsP n ++ mid) postQ (by
        have := splitP_append (RItem.blocks q) (preP ++ xsP n ++ mid) xQ postQ (by
          intro b hb
          simp only [List.mem_append] at hb
          rcases hb with (hb | hb) | hb
          · exact hPq b hb
          · by_contra hne
            have := monoP n q hpq.symm b hb (by simpa using hne)
            simp [hxPq] at this
          · exact hMq b hb) hxQ
        simpa using this)
      (by simp [Function.update_of_ne hpq.symm]) (by intro q'; simp [hpq.symm])
    rw [e]
    simp only [bind_assoc, pure_bind]
  · intro f
    rw [eqQ c _ _ hsQ rfl (fun _ => rfl)]
    simp only [bind_assoc, pure_bind]
    congr 1
    funext n'
    have e := eqP ⟨preP ++ xP :: mid ++ xsQ n' ++ postQ, Function.update c.store q (σQ n'),
      fun k => if k.2 = q then rowQ n' k.1 else c.adq k⟩ preP (mid ++ xsQ n' ++ postQ) (by
        have := splitP_append (RItem.blocks p) preP xP (mid ++ xsQ n' ++ postQ) hPp hxP
        simpa using this)
      (by simp [Function.update_of_ne hpq]) (by intro q'; simp [hpq])
    rw [e]
    simp only [bind_assoc, pure_bind]
    congr 1
    funext n
    have hR : (⟨preP ++ xsP n ++ (mid ++ xsQ n' ++ postQ),
        Function.update (Function.update c.store q (σQ n')) p (σP n),
        fun k => if k.2 = p then rowP n k.1
          else (fun k => if k.2 = q then rowQ n' k.1 else c.adq k) k⟩ : CSt S P V) =
        ⟨preP ++ xsP n ++ mid ++ xsQ n' ++ postQ,
          Function.update (Function.update c.store p (σP n)) q (σQ n'),
          fun k => if k.2 = q then rowQ n' k.1 else if k.2 = p then rowP n k.1
            else c.adq k⟩ := by
      simp only [CSt.mk.injEq]
      refine ⟨by simp, Function.update_comm hpq.symm _ _ _, ?_⟩
      funext k
      grind
    rw [hR]

/-- A party without item commutes with every other party. -/
theorem CSt.pstep_comm_idle [LawfulMonad T] (cap : Caps P) {p q : P} (hpq : p ≠ q)
    (c : CSt S P V) (hsP : splitP (RItem.blocks p) c.term = none)
    (f g : List (Obs S P) → List (Obs S P) → List (Obs S P)) (hfg : f [] [] = g [] []) :
    (c.pstep cap p >>= fun x => x.2.pstep cap q >>= fun y => pure (f x.1 y.1, y.2)) =
      (c.pstep cap q >>= fun y => y.2.pstep cap p >>= fun x => pure (g y.1 x.1, x.2)) := by
  by_cases hq : cap.mal q = true
  · simp [CSt.pstep_mal hq, CSt.pstep_idle hsP, hfg]
  have hq' : cap.mal q = false := by simpa using hq
  cases hsQ : splitP (RItem.blocks q) c.term with
  | none => simp [CSt.pstep_idle hsQ, CSt.pstep_idle hsP, hfg]
  | some v =>
    obtain ⟨preQ, xQ, postQ⟩ := v
    obtain ⟨htQ, hxQ, hpreQ⟩ := splitP_eq_some hsQ
    obtain ⟨mQ, xsQ, σQ, rowQ, hmQ, monoQ, eqQ⟩ :=
      CSt.locStep cap hq' xQ hxQ (c.store q) (fun q' => c.adq (q', q))
    have hno := (splitP_eq_none_iff _ _).1 hsP
    rw [htQ] at hno
    have hidle : ∀ n' σ adq,
        CSt.pstep cap p (⟨preQ ++ (xsQ n' ++ postQ), σ, adq⟩ : CSt S P V) =
          pure ([], ⟨preQ ++ (xsQ n' ++ postQ), σ, adq⟩) := by
      intro n' σ adq
      refine CSt.pstep_idle ((splitP_eq_none_iff _ _).2 (fun b hb => ?_))
      simp only [List.mem_append] at hb
      rcases hb with hb | hb | hb
      · exact hno b (by simp [hb])
      · by_contra hne
        have := monoQ n' p hpq b hb (by simpa using hne)
        simp [hno xQ (by simp)] at this
      · exact hno b (by simp [hb])
    rw [CSt.pstep_idle hsP]
    simp only [pure_bind]
    rw [eqQ c _ _ hsQ rfl (fun _ => rfl)]
    simp [hidle, hfg]

/-- The steps of a sender and a receiver at the same communication: the receiver waits before
and after the sending. -/
theorem CSt.send_wait (cap : Caps P) {s r : P} (hsr : s ≠ r) (hs : cap.mal s = false)
    (hr : cap.mal r = false) (c : CSt S P V) (pre post : List (RItem S P V)) (a : CAct S P V)
    (y : Option V) (he : a.ends = some (s, r, y))
    (h1 : splitP (RItem.blocks s) c.term = some (pre, .act a, post))
    (h2 : splitP (RItem.blocks r) c.term = some (pre, .act a, post)) :
    ∃ cs : CSt S P V, c.pstep cap s = pure ([], cs) ∧ c.pstep cap r = pure ([], c) ∧
      cs.pstep cap r = pure ([], cs) := by
  obtain ⟨-, -, hpre⟩ := splitP_eq_some h2
  refine ⟨{ c with term := pre ++ .msg .fly s r (a.pay (c.store s)) y :: post }, ?_, ?_, ?_⟩
  · rw [CSt.pstep_act_eq hs h1 he]
    simp
  · rw [CSt.pstep_act_eq hr h2 he]
    simp [hsr.symm, hs]
  · have h3 := splitP_append (RItem.blocks r) pre (.msg .fly s r (a.pay (c.store s)) y) post
      hpre (by simp [RItem.blocks, RItem.lproj])
    simp [CSt.pstep, hr, h3]

/-- After the decision of a conditional with knowledge of choice, another party of the
conditional waits for its selection. -/
theorem CSt.dec_wait (cap : Caps P) {p q : P} (hqp : q ≠ p) (hq : cap.mal q = false)
    (pre post : List (RItem S P V)) (b : (V → ℕ) → Bool) (sel : List P)
    (c₁ c₂ : List (CStm S P V)) (bit : Bool) (σ : P → V → ℕ) (adq : P × P → List (IPay S))
    (hk : knows p sel c₁ c₂ = true) (hpre : ∀ it ∈ pre, it.blocks q = false)
    (hx : (RItem.ite p b sel c₁ c₂ : RItem S P V).blocks q = true) :
    CSt.pstep cap q ⟨pre ++ decided p bit sel c₁ c₂ ++ post, σ, adq⟩ =
      pure ([], ⟨pre ++ decided p bit sel c₁ c₂ ++ post, σ, adq⟩) := by
  have hqs : q ∈ sel := by
    by_contra hns
    obtain ⟨h1, h2⟩ := lprojs_eq_nil_of_knows hk q hqp hns
    simp [RItem.blocks, RItem.lproj, CStm.lproj, hqp, hns, h1, h2] at hx
  obtain ⟨n, dd, tl, hd⟩ := decided_eq p bit sel c₁ c₂
  obtain ⟨l₁, l₂, rfl, hl₁⟩ := List.eq_append_cons_of_mem hqs
  have hsp : splitP (RItem.blocks q) (pre ++ decided p bit (l₁ ++ q :: l₂) c₁ c₂ ++ post) =
      some (pre ++ l₁.map (fun r => RItem.smsg .fly p r bit (n r) (dd r)),
        .smsg .fly p q bit (n q) (dd q),
        l₂.map (fun r => RItem.smsg .fly p r bit (n r) (dd r)) ++ tl ++ post) := by
    have := splitP_append (RItem.blocks q)
      (pre ++ l₁.map (fun r => RItem.smsg .fly p r bit (n r) (dd r)))
      (.smsg .fly p q bit (n q) (dd q))
      (l₂.map (fun r => RItem.smsg .fly p r bit (n r) (dd r)) ++ tl ++ post) (by
        intro it hit
        simp only [List.mem_append, List.mem_map] at hit
        rcases hit with hit | ⟨r, hr, rfl⟩
        · exact hpre it hit
        · have : q ≠ r := fun h => hl₁ (h ▸ hr)
          simp [RItem.blocks, RItem.lproj, this]) (by simp [RItem.blocks, RItem.lproj])
    simpa [hd] using this
  simp only [CSt.pstep, hq, hsp, Bool.false_eq_true, ite_false]

/-- The step diamond at an item that involves both parties: a communication between them. -/
theorem CSt.pstep_diamond_same [LawfulMonad T] (cap : Caps P) {p q : P} (hpq : p ≠ q)
    (hp : cap.mal p = false) (hq : cap.mal q = false) (c : CSt S P V)
    (pre post : List (RItem S P V)) (x : RItem S P V)
    (hsP : splitP (RItem.blocks p) c.term = some (pre, x, post))
    (hsQ : splitP (RItem.blocks q) c.term = some (pre, x, post)) :
    (c.pstep cap p >>= fun x => x.2.pstep cap q >>= fun y => pure (x.1 ++ y.1, y.2)) =
      (c.pstep cap q >>= fun y => y.2.pstep cap p >>= fun x => pure (x.1 ++ y.1, x.2)) := by
  obtain ⟨-, hxp, -⟩ := splitP_eq_some hsP
  obtain ⟨-, hxq, -⟩ := splitP_eq_some hsQ
  cases x with
  | msg g s r m y =>
    have h1 : g ≠ .done ∧ p = r := by simpa [RItem.blocks, RItem.lproj] using hxp
    have h2 : g ≠ .done ∧ q = r := by simpa [RItem.blocks, RItem.lproj] using hxq
    exact absurd (h1.2.trans h2.2.symm) hpq
  | smsg g s r b n dd =>
    have h1 : g ≠ .done ∧ p = r := by simpa [RItem.blocks, RItem.lproj] using hxp
    have h2 : g ≠ .done ∧ q = r := by simpa [RItem.blocks, RItem.lproj] using hxq
    exact absurd (h1.2.trans h2.2.symm) hpq
  | jmp r k =>
    have h1 : p = r := by simpa [RItem.blocks, RItem.lproj] using hxp
    have h2 : q = r := by simpa [RItem.blocks, RItem.lproj] using hxq
    exact absurd (h1.trans h2.symm) hpq
  | ite d b sel c₁ c₂ =>
    obtain ⟨ht, -, hpreP⟩ := splitP_eq_some hsP
    have hwait : ∀ u : P, u ≠ d → cap.mal u = false →
        splitP (RItem.blocks u) c.term = some (pre, .ite d b sel c₁ c₂, post) →
        c.pstep cap u = pure ([], c) := by
      intro u hu hmu hs'
      simp [CSt.pstep, hmu, hs', hu]
    have hdec : ∀ u v : P, u ≠ v → u = d → cap.mal u = false → cap.mal v = false →
        splitP (RItem.blocks u) c.term = some (pre, .ite d b sel c₁ c₂, post) →
        splitP (RItem.blocks v) c.term = some (pre, .ite d b sel c₁ c₂, post) →
        ∃ cs : CSt S P V, c.pstep cap u = pure ([], cs) ∧ c.pstep cap v = pure ([], c) ∧
          cs.pstep cap v = pure ([], cs) := by
      rintro u v huv rfl hmu hmv hsu hsv
      obtain ⟨-, hxv, hprev⟩ := splitP_eq_some hsv
      cases hk : knows u sel c₁ c₂ with
      | false =>
        exact ⟨c, by simp [CSt.pstep, hmu, hsu, hk], hwait v (Ne.symm huv) hmv hsv,
          hwait v (Ne.symm huv) hmv hsv⟩
      | true =>
        exact ⟨{ c with term := pre ++ decided u (b (c.store u)) sel c₁ c₂ ++ post },
          by simp [CSt.pstep, hmu, hsu, hk], hwait v (Ne.symm huv) hmv hsv,
          CSt.dec_wait cap (Ne.symm huv) hmv pre post b sel c₁ c₂ _ _ _ hk hprev hxv⟩
    by_cases hpd : p = d
    · obtain ⟨cs, e1, e2, e3⟩ := hdec p q hpq hpd hp hq hsP hsQ
      simp [e1, e2, e3]
    · by_cases hqd : q = d
      · obtain ⟨cs, e1, e2, e3⟩ := hdec q p hpq.symm hqd hq hp hsQ hsP
        simp [e1, e2, e3]
      · simp [hwait p hpd hp hsP, hwait q hqd hq hsQ]
  | act a =>
    cases he : a.ends with
    | none =>
      obtain ⟨u, s, f, y, rfl⟩ := CAct.ends_eq_none he
      have h1 : p = u := by simpa [RItem.blocks, RItem.lproj, CAct.lproj] using hxp
      have h2 : q = u := by simpa [RItem.blocks, RItem.lproj, CAct.lproj] using hxq
      exact absurd (h1.trans h2.symm) hpq
    | some v =>
      obtain ⟨s, r, y⟩ := v
      have h1 : p = s ∨ p = r := by
        have := hxp
        simp only [RItem.blocks, RItem.lproj, CAct.lproj_of_ends p he] at this
        grind
      have h2 : q = s ∨ q = r := by
        have := hxq
        simp only [RItem.blocks, RItem.lproj, CAct.lproj_of_ends q he] at this
        grind
      rcases h1 with rfl | rfl
      · have hqr : q = r := h2.resolve_left (Ne.symm hpq)
        subst hqr
        obtain ⟨cs, e1, e2, e3⟩ := CSt.send_wait cap hpq hp hq c pre post a y he hsP hsQ
        simp [e1, e2, e3]
      · have hqs : q = s := h2.resolve_right (Ne.symm hpq)
        subst hqs
        obtain ⟨cs, e1, e2, e3⟩ := CSt.send_wait cap hpq.symm hq hp c pre post a y he hsQ hsP
        simp [e1, e2, e3]

/-- **Step diamond**: steps of distinct parties commute when their next actions are on
disjoint footprints. Analogue: `CConf.conc_step_diamond`, `RStmt.cstep_diamond`. -/
theorem CSt.pstep_diamond [LawfulMonad T] (cap : Caps P) {p q : P} (hpq : p ≠ q)
    (c : CSt S P V)
    (hd : ∀ s t, c.nextFoot p = some s → c.nextFoot q = some t → S.Disj s t) :
    (c.pstep cap p >>= fun x => x.2.pstep cap q >>= fun y => pure (x.1 ++ y.1, y.2)) =
      (c.pstep cap q >>= fun y => y.2.pstep cap p >>= fun x => pure (x.1 ++ y.1, x.2)) := by
  by_cases hp : cap.mal p = true
  · simp [CSt.pstep_mal hp]
  by_cases hq : cap.mal q = true
  · simp [CSt.pstep_mal hq]
  have hp' : cap.mal p = false := by simpa using hp
  have hq' : cap.mal q = false := by simpa using hq
  cases hsP : splitP (RItem.blocks p) c.term with
  | none => exact CSt.pstep_comm_idle cap hpq c hsP (· ++ ·) (fun a b => b ++ a) rfl
  | some vP =>
    cases hsQ : splitP (RItem.blocks q) c.term with
    | none =>
      exact (CSt.pstep_comm_idle cap hpq.symm c hsQ (fun a b => b ++ a) (· ++ ·) rfl).symm
    | some vQ =>
      obtain ⟨preP, xP, postP⟩ := vP
      obtain ⟨preQ, xQ, postQ⟩ := vQ
      obtain ⟨htP, hxP, hpreP⟩ := splitP_eq_some hsP
      obtain ⟨htQ, hxQ, hpreQ⟩ := splitP_eq_some hsQ
      have comm : ∀ (mP mQ : T ℕ) (k : ℕ → ℕ → T (List (Obs S P) × CSt S P V)),
          (mP = pure 0 ∨ ∃ s a y, xP = .act (.op p s a y) ∧ mP = S.place s (a (c.store p))) →
          (mQ = pure 0 ∨ ∃ s a y, xQ = .act (.op q s a y) ∧ mQ = S.place s (a (c.store q))) →
          (mP >>= fun n => mQ >>= fun n' => k n n') =
            (mQ >>= fun n' => mP >>= fun n => k n n') := by
        intro mP mQ k hmP hmQ
        rcases hmP with rfl | ⟨s, a, y, rfl, rfl⟩
        · simp
        · rcases hmQ with rfl | ⟨t, b, z, rfl, rfl⟩
          · simp
          · exact S.place_comm_bind s t _ _
              (hd s t (by simp [CSt.nextFoot, hsP]) (by simp [CSt.nextFoot, hsQ])) _
      have heq : preP ++ xP :: postP = preQ ++ xQ :: postQ := htP.symm.trans htQ
      rcases List.append_eq_append_iff.1 heq with ⟨l, h1, h2⟩ | ⟨l, h1, h2⟩
      · cases l with
        | nil =>
          simp only [List.append_nil, List.nil_append, List.cons.injEq] at h1 h2
          obtain ⟨rfl, rfl⟩ := h2
          subst h1
          exact CSt.pstep_diamond_same cap hpq hp' hq' c _ _ _ hsP hsQ
        | cons z mid =>
          simp only [List.cons_append, List.cons.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          subst h1
          obtain ⟨mP, mQ, R, hmP, hmQ, hA, hB⟩ := CSt.pstep_two cap hpq hp' hq' c preP mid
            postQ xP xQ htP hpreP (fun b hb => hpreQ b (by simp [hb]))
            hxP (hpreQ xP (by simp)) (fun b hb => hpreQ b (by simp [hb])) hxQ
          exact (hA (· ++ ·)).trans ((comm mP mQ _ hmP hmQ).trans (hB (· ++ ·)).symm)
      · cases l with
        | nil =>
          simp only [List.append_nil, List.nil_append, List.cons.injEq] at h1 h2
          obtain ⟨rfl, rfl⟩ := h2
          subst h1
          exact CSt.pstep_diamond_same cap hpq hp' hq' c _ _ _ hsP hsQ
        | cons z mid =>
          simp only [List.cons_append, List.cons.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          subst h1
          obtain ⟨mQ, mP, R, hmQ, hmP, hA, hB⟩ := CSt.pstep_two cap hpq.symm hq' hp' c preQ mid
            postP xQ xP htQ hpreQ (fun b hb => hpreP b (by simp [hb]))
            hxQ (hpreP xQ (by simp)) (fun b hb => hpreP b (by simp [hb])) hxP
          exact (hB (fun a b => b ++ a)).trans
            ((comm mP mQ _ hmP hmQ).trans (hA (fun a b => b ++ a)).symm)

/-- **Diamond for the adversary**: an action of the adversary commutes with a step of a party
whose next action is on a disjoint footprint. -/
theorem CSt.adv_pstep_diamond [LawfulMonad T] (cap : Caps P) (p : P) (c : CSt S P V)
    (s : S.Foot) (a : S.Act s) (hd : ∀ t, c.nextFoot p = some t → S.Disj s t) :
    (S.place s a >>= fun n => c.pstep cap p >>= fun x => pure (n, x)) =
      (c.pstep cap p >>= fun x => S.place s a >>= fun n => pure (n, x)) := by
  have h := CSt.pstep_spec cap p c
  cases h with
  | op hp pre post s' a' x hs hM =>
    rw [hM]
    simp only [bind_assoc, pure_bind]
    exact S.place_comm_bind s s' a _ (hd s' (by simp [CSt.nextFoot, hs])) _
  | _ => simp [*]

/-- The state of ownership after an item: a handover, sent or not, moves its footprint. -/
def RItem.own (D : OwnDisc S P) (st : D.St) : RItem S P V → D.St
  | .act (.xfer _ r s) => D.move st r s
  | .msg _ _ r (.res s) _ => D.move st r s
  | _ => st

mutual
/-- The statement acts on a footprint its party owns; the branches of a conditional are well
owned and leave the state of ownership as it is. -/
def CStm.Owned (D : OwnDisc S P) : D.St → CStm S P V → Prop
  | st, .act (.op p s _ _) => D.owns st p s
  | st, .act (.xfer p _ s) => D.owns st p s
  | _, .act (.tell ..) => True
  | st, .ite _ _ _ c₁ c₂ => CStm.OwnedL D st st c₁ ∧ CStm.OwnedL D st st c₂
/-- The statements are well owned from the state `st` and end in the state `en`. -/
def CStm.OwnedL (D : OwnDisc S P) : D.St → D.St → List (CStm S P V) → Prop
  | st, en, [] => st = en
  | st, en, s :: c => CStm.Owned D st s ∧ CStm.OwnedL D (s.item.own D st) en c
end

/-- The item acts on a footprint its party owns; a conditional not yet decided is well owned
(`CStm.Owned`). -/
def RItem.Owned (D : OwnDisc S P) (st : D.St) : RItem S P V → Prop
  | .act (.op p s _ _) => D.owns st p s
  | .act (.xfer p _ s) => D.owns st p s
  | .ite p b sel c₁ c₂ => CStm.Owned D st (.ite p b sel c₁ c₂)
  | _ => True

/-- The residual is well owned from the state `st`. -/
def OwnedR (D : OwnDisc S P) : D.St → List (RItem S P V) → Prop
  | _, [] => True
  | st, it :: t => it.Owned D st ∧ OwnedR D (it.own D st) t

omit [DecidableEq P] [DecidableEq V] in
/-- Replacing an item by one with the same effect on ownership, owned wherever the old one is,
preserves well-ownedness of the residual. -/
theorem ownedR_replace (D : OwnDisc S P) (it it' : RItem S P V)
    (hown : ∀ st, it'.own D st = it.own D st) (hO : ∀ st, it.Owned D st → it'.Owned D st)
    (pre post : List (RItem S P V)) :
    ∀ st, OwnedR D st (pre ++ it :: post) → OwnedR D st (pre ++ it' :: post) := by
  induction pre with
  | nil =>
    intro st h
    exact ⟨hO st h.1, by rw [hown]; exact h.2⟩
  | cons b pre ih =>
    intro st h
    exact ⟨h.1, ih _ h.2⟩

omit [DecidableEq P] [DecidableEq V] in
/-- Removing an item with no effect on ownership preserves well-ownedness of the residual. -/
theorem ownedR_remove (D : OwnDisc S P) (it : RItem S P V) (hown : ∀ st, it.own D st = st)
    (pre post : List (RItem S P V)) :
    ∀ st, OwnedR D st (pre ++ it :: post) → OwnedR D st (pre ++ post) := by
  induction pre with
  | nil =>
    intro st h
    have := h.2
    rwa [hown] at this
  | cons b pre ih =>
    intro st h
    exact ⟨h.1, ih _ h.2⟩

omit [DecidableEq P] [DecidableEq V] in
/-- The item of a statement is owned exactly when the statement is. -/
theorem CStm.owned_item (D : OwnDisc S P) (st : D.St) (s : CStm S P V) :
    s.item.Owned D st ↔ CStm.Owned D st s := by
  cases s with
  | act a => cases a <;> simp [CStm.item, RItem.Owned, CStm.Owned]
  | ite p b sel c₁ c₂ => simp [CStm.item, RItem.Owned]

omit [DecidableEq P] [DecidableEq V] in
/-- Well-owned statements, as items, before a residual that is well owned from their end. -/
theorem ownedR_map_item (D : OwnDisc S P) (c : List (CStm S P V)) :
    ∀ (st en : D.St) (rest : List (RItem S P V)), CStm.OwnedL D st en c →
      OwnedR D en rest → OwnedR D st (c.map CStm.item ++ rest) := by
  induction c with
  | nil =>
    intro st en rest h hr
    simp only [CStm.OwnedL] at h
    subst h
    simpa using hr
  | cons s c ih =>
    intro st en rest h hr
    simp only [CStm.OwnedL] at h
    exact ⟨(CStm.owned_item D st s).2 h.1, ih _ en rest h.2 hr⟩

omit [DecidableEq P] [DecidableEq V] in
/-- Prefixing items that are owned in every state and do not change ownership preserves
well-ownedness. -/
theorem ownedR_prepend (D : OwnDisc S P) (a : List (RItem S P V))
    (ha : ∀ it ∈ a, ∀ st, it.Owned D st ∧ it.own D st = st) (rest : List (RItem S P V)) :
    ∀ st, OwnedR D st rest → OwnedR D st (a ++ rest) := by
  induction a with
  | nil =>
    intro st h
    simpa using h
  | cons it a ih =>
    intro st h
    refine ⟨(ha it (by simp) st).1, ?_⟩
    rw [(ha it (by simp) st).2]
    exact ih (fun it' h' => ha it' (by simp [h'])) st h

omit [DecidableEq P] [DecidableEq V] in
/-- Replacing an item by a list of items preserves well-ownedness when the replacement is well owned
wherever the item was. -/
theorem ownedR_replace_list (D : OwnDisc S P) (it : RItem S P V) (its : List (RItem S P V))
    (h : ∀ st rest, it.Owned D st → OwnedR D (it.own D st) rest → OwnedR D st (its ++ rest))
    (pre post : List (RItem S P V)) :
    ∀ st, OwnedR D st (pre ++ it :: post) → OwnedR D st (pre ++ its ++ post) := by
  induction pre with
  | nil =>
    intro st ho
    simpa using h st post ho.1 ho.2
  | cons b pre ih =>
    intro st ho
    exact ⟨ho.1, by simpa using ih _ ho.2⟩

omit [DecidableEq V] in
/-- The items of a decided conditional that is well owned are well owned and leave the state of
ownership as it is. -/
theorem ownedR_decided (D : OwnDisc S P) (st : D.St) (p : P) (bit : Bool)
    (b : (V → ℕ) → Bool) (sel : List P) (c₁ c₂ : List (CStm S P V))
    (rest : List (RItem S P V))
    (ho : (RItem.ite p b sel c₁ c₂ : RItem S P V).Owned D st) (hr : OwnedR D st rest) :
    OwnedR D st (decided p bit sel c₁ c₂ ++ rest) := by
  have ho' : CStm.OwnedL D st st c₁ ∧ CStm.OwnedL D st st c₂ := by
    simpa [RItem.Owned, CStm.Owned] using ho
  have hs : ∀ (n : P → ℕ) (dd : P → List (LAct S P V)),
      ∀ it ∈ sel.map (fun r => RItem.smsg .fly p r bit (n r) (dd r)),
        ∀ st, it.Owned D st ∧ it.own D st = st := by
    intro n dd it hit st
    simp only [List.mem_map] at hit
    obtain ⟨r, -, rfl⟩ := hit
    exact ⟨trivial, rfl⟩
  have hj : ∀ it ∈ (p :: sel).map (fun r => RItem.jmp (S := S) r (CStm.lprojs r c₂)),
      ∀ st, it.Owned D st ∧ it.own D st = st := by
    intro it hit st
    simp only [List.mem_map] at hit
    obtain ⟨r, -, rfl⟩ := hit
    exact ⟨trivial, rfl⟩
  cases bit
  · simp only [decided, Bool.false_eq_true, ite_false, List.append_assoc]
    exact ownedR_prepend D _ (hs _ _) _ st (ownedR_map_item D c₂ st st rest ho'.2 hr)
  · simp only [decided, ite_true, List.append_assoc]
    exact ownedR_prepend D _ (hs _ _) _ st
      (ownedR_map_item D c₁ st st _ ho'.1 (ownedR_prepend D _ hj _ st hr))

omit [DecidableEq V] in
/-- When party `p` has a next footprint, its first item is a placed action on that footprint. -/
theorem CSt.nextFoot_eq_some {p : P} {c : CSt S P V} {s : S.Foot}
    (h : c.nextFoot p = some s) :
    ∃ pre a x post, splitP (RItem.blocks p) c.term = some (pre, .act (.op p s a x), post) := by
  unfold CSt.nextFoot at h
  split at h
  · rename_i pre q s' a x post heq
    obtain ⟨-, hb, -⟩ := splitP_eq_some heq
    have hpq : p = q := by simpa [RItem.blocks, RItem.lproj, CAct.lproj] using hb
    cases h
    subst hpq
    exact ⟨pre, a, x, post, heq⟩
  · cases h

omit [DecidableEq V] in
/-- In a well-owned residual without received handovers, a party owns the footprint of its
next action in the initial state of ownership. -/
theorem owns_of_splitP (D : OwnDisc S P)
    (hgain : ∀ st r s q t, q ≠ r → D.owns (D.move st r s) q t → D.owns st q t) (q : P)
    (s : S.Foot) (a : (V → ℕ) → S.Act s) (x : V) (post : List (RItem S P V)) :
    ∀ (t : List (RItem S P V)) (st : D.St) (pre : List (RItem S P V)), OwnedR D st t →
      (∀ g q' r s' y, RItem.msg g q' r (.res s') y ∈ t → g ≠ .done) →
      splitP (RItem.blocks q) t = some (pre, .act (.op q s a x), post) → D.owns st q s := by
  intro t
  induction t with
  | nil => intro st pre _ _ h; simp [splitP] at h
  | cons it t ih =>
    intro st pre ho hr h
    by_cases hb : it.blocks q = true
    · simp only [splitP, hb, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact ho.1
    · simp only [splitP, hb, Bool.false_eq_true, ite_false, Option.map_eq_some_iff,
        Prod.mk.injEq] at h
      obtain ⟨⟨pre', a', post'⟩, h', -, rfl, rfl⟩ := h
      have hq := ih (it.own D st) pre' ho.2
        (fun g q' r s' y hm => hr g q' r s' y (List.mem_cons_of_mem _ hm)) h'
      have hb' : it.lproj q = [] := (RItem.blocks_eq_false_iff q it).1 (by simpa using hb)
      cases it with
      | act c =>
        cases c with
        | op => exact hq
        | tell => exact hq
        | xfer p' r s' =>
          refine hgain st r s' q s ?_ hq
          rintro rfl
          simp [RItem.lproj, CAct.lproj] at hb'
      | msg g q' r m y =>
        cases m with
        | tok => exact hq
        | val => exact hq
        | res s' =>
          refine hgain st r s' q s ?_ hq
          rintro rfl
          have := hr g q' q s' y List.mem_cons_self
          simp [RItem.lproj, this] at hb'
      | ite p' b sel c₁ c₂ => exact hq
      | smsg g q' r b n dd => exact hq
      | jmp r k => exact hq

omit [DecidableEq V] in
/-- **Ownership gives disjointness**: in a well-owned residual the next actions of distinct
parties are on disjoint footprints, when a handover gives ownership to its receiver only and
no handover in the residual is received. Anchor: linearity of qubit ownership in Qoreo. -/
theorem CSt.nextFoot_disj (D : OwnDisc S P)
    (hgain : ∀ st r s q t, q ≠ r → D.owns (D.move st r s) q t → D.owns st q t)
    (st : D.St) (c : CSt S P V) (h : OwnedR D st c.term)
    (hrecv : ∀ g q' r s' y, RItem.msg g q' r (.res s') y ∈ c.term → g ≠ .done)
    {p q : P} (hpq : p ≠ q)
    (s t : S.Foot) (hs : c.nextFoot p = some s) (ht : c.nextFoot q = some t) :
    S.Disj s t := by
  obtain ⟨pre, a, x, post, h1⟩ := CSt.nextFoot_eq_some hs
  obtain ⟨pre', a', x', post', h2⟩ := CSt.nextFoot_eq_some ht
  exact D.disj st p q s t hpq (owns_of_splitP D hgain p s a x post c.term st pre h hrecv h1)
    (owns_of_splitP D hgain q t a' x' post' c.term st pre' h hrecv h2)

omit [DecidableEq P] [DecidableEq V] in
/-- A pure step with a well-owned result is a computation all of whose outcomes are well owned. -/
theorem ownedR_pure_aux [LawfulMonad T] (D : OwnDisc S P) (st : D.St)
    (v : List (Obs S P) × CSt S P V) (hv : OwnedR D st v.2.term) :
    ∃ (ι : Type) (m : T ι) (o : ι → List (Obs S P)) (c' : ι → CSt S P V),
      (pure v : T _) = m >>= (fun i => pure (o i, c' i)) ∧
        ∀ i, OwnedR D st (c' i).term :=
  ⟨PUnit, pure (), fun _ => v.1, fun _ => v.2, by simp, fun _ => hv⟩

omit [DecidableEq V] in
/-- Moving a message to another stage preserves well-ownedness. -/
theorem moveOpen_owned (D : OwnDisc S P) (st : D.St) {s r : P} {g : IPay S → Stage}
    {t t' : List (RItem S P V)} {m : IPay S} (hm : moveOpen s r g t = some (t', m))
    (h : OwnedR D st t) : OwnedR D st t' := by
  unfold moveOpen at hm
  split at hm
  · rename_i pre q r' m' x post heq
    obtain ⟨rfl, -, -⟩ := splitP_eq_some heq
    simp only [Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ownedR_replace D _ _ (fun st => by cases m' <;> rfl) (fun _ _ => by exact trivial)
      pre post st h
  · rename_i pre q r' b n dead post heq
    obtain ⟨rfl, -, -⟩ := splitP_eq_some heq
    simp only [Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ownedR_replace D (.smsg .fly q r' b n dead) (.smsg (g (selPay b)) q r' b n dead)
      (fun st => rfl)
      (fun _ _ => by exact trivial) pre post st h
  · cases hm

/-- Ownership is preserved by every event and every outcome, when no communication of the
residual has a malicious sender: a step removes an action or changes the stage of a message,
and `RItem.own` does not depend on the stage. -/
theorem ownedR_step [LawfulMonad T] (cap : Caps P) (D : OwnDisc S P) (st : D.St)
    (c : CSt S P V) (h : OwnedR D st c.term)
    (hsend : ∀ a q r x, RItem.act a ∈ c.term → a.ends = some (q, r, x) → cap.mal q = false)
    (e : CEv S P) :
    ∃ (ι : Type) (m : T ι) (o : ι → List (Obs S P)) (c' : ι → CSt S P V),
      (CSt.step cap e).run c = m >>= (fun i => pure (o i, c' i)) ∧
        ∀ i, OwnedR D st (c' i).term := by
  cases e with
  | step p =>
    change ∃ (ι : Type) (m : T ι) (o : ι → List (Obs S P)) (c' : ι → CSt S P V),
      c.pstep cap p = m >>= (fun i => pure (o i, c' i)) ∧ ∀ i, OwnedR D st (c' i).term
    have hc := CSt.pstep_spec cap p c
    cases hc with
    | mal hp hM => rw [hM]; exact ownedR_pure_aux D st _ h
    | idle hp hs hM => rw [hM]; exact ownedR_pure_aux D st _ h
    | injWait hp pre post a q x hs he hq hmq hadq hM => rw [hM]; exact ownedR_pure_aux D st _ h
    | wait hp pre post a q x hs he hq hmq hM => rw [hM]; exact ownedR_pure_aux D st _ h
    | stuck hp pre post g q m x hs hg hM => rw [hM]; exact ownedR_pure_aux D st _ h
    | op hp pre post s a x hs hM =>
      obtain ⟨ht, -, -⟩ := splitP_eq_some hs
      rw [ht] at h
      exact ⟨ℕ, _, fun _ => [], _, hM, fun n => ownedR_remove D _ (fun _ => rfl) pre post st h⟩
    | send hp pre post a r x hs he hM =>
      obtain ⟨ht, -, -⟩ := splitP_eq_some hs
      rw [ht] at h
      rw [hM]
      refine ownedR_pure_aux D st _ (ownedR_replace D _ _ (fun st' => ?_)
        (fun _ _ => by exact trivial) pre post st h)
      cases a <;> simp_all [CAct.ends, CAct.pay, RItem.own]
    | inj hp pre post a q x m ms hs he hq hmq hadq hM =>
      obtain ⟨ht, -, -⟩ := splitP_eq_some hs
      have := hsend a q p x (by simp [ht]) he
      simp [this] at hmq
    | recv hp pre post q m x hs hM =>
      obtain ⟨ht, -, -⟩ := splitP_eq_some hs
      rw [ht] at h
      rw [hM]
      exact ownedR_pure_aux D st _ (ownedR_replace D _ _ (fun st' => by cases m <;> rfl)
        (fun _ _ => by exact trivial) pre post st h)
    | decBad hp pre post b sel c₁ c₂ hs hk hM => rw [hM]; exact ownedR_pure_aux D st _ h
    | decWait hp pre post q b sel c₁ c₂ hs hq hM => rw [hM]; exact ownedR_pure_aux D st _ h
    | sstuck hp pre post g q b n dd hs hg hM => rw [hM]; exact ownedR_pure_aux D st _ h
    | dec hp pre post b sel c₁ c₂ hs hk hM =>
      obtain ⟨ht, -, -⟩ := splitP_eq_some hs
      rw [ht] at h
      rw [hM]
      exact ownedR_pure_aux D st _ (ownedR_replace_list D _ _
        (fun st' rest ho hr => ownedR_decided D st' p _ b sel c₁ c₂ rest ho hr) pre post st h)
    | srecv hp pre post q b n dd hs hM =>
      obtain ⟨ht, -, -⟩ := splitP_eq_some hs
      rw [ht] at h
      rw [hM]
      exact ownedR_pure_aux D st _ (ownedR_replace D (.smsg .inb q p b n dd)
        (.smsg .done q p b n dd) (fun _ => rfl) (fun _ _ => by exact trivial) pre post st h)
    | jmp hp pre post k hs hM =>
      obtain ⟨ht, -, -⟩ := splitP_eq_some hs
      rw [ht] at h
      rw [hM]
      exact ownedR_pure_aux D st _ (ownedR_remove D _ (fun _ => rfl) pre post st h)
  | deliver s r =>
    simp only [CSt.step, StateT.run]
    apply ownedR_pure_aux
    split
    · rename_i heq
      exact moveOpen_owned D st heq h
    · exact h
  | read s r =>
    simp only [CSt.step, StateT.run]
    apply ownedR_pure_aux
    split
    · split
      · rename_i heq
        exact moveOpen_owned D st heq h
      · exact h
    · exact h
  | drop s r =>
    simp only [CSt.step, StateT.run]
    apply ownedR_pure_aux
    split
    · split
      · rename_i heq
        exact moveOpen_owned D st heq h
      · exact h
    · exact h
  | inject s r m =>
    simp only [CSt.step, StateT.run]
    apply ownedR_pure_aux
    split <;> exact h
  | adv s a =>
    exact ⟨ℕ, S.place s a, fun n => [.outc n], fun _ => c, rfl, fun _ => h⟩

/-! ## The schedule of the choreography -/

/-- The centralised choreography of a list of statements from the stores `σ`. -/
def toI : List (CAct S P V) → (P → V → ℕ) → IChor S P (P → V → ℕ)
  | [], σ => .ret σ
  | .op p s a x :: c, σ => .op p s (a (σ p)) fun n => toI c (bindAt σ p (some x) n)
  | .tell p r e x :: c, σ => .tell p r (e (σ p)) fun n => toI c (bindAt σ r (some x) n)
  | .xfer p r s :: c, σ => .xfer p r s (toI c σ)

/-- The events that run a statement: its party steps, and a communication is delivered and
received. -/
def CAct.sched : CAct S P V → List (CEv S P)
  | .op p .. => [.step p]
  | .tell p r .. => [.step p, .deliver p r, .step r]
  | .xfer p r _ => [.step p, .deliver p r, .step r]

/-- The run of a system on a list of events. -/
def runEvs (X : SysH T τ E O) : List E → StateT τ T (List O)
  | [] => pure []
  | e :: es => X.step e >>= fun o => runEvs X es >>= fun os => pure (o :: os)

/-- A run over `e :: es` is the step at `e` followed by the run over `es`, for any function of the
final state. -/
theorem runEvs_cons_store [LawfulMonad T] {β : Type} (X : SysH T τ E O) (e : E)
    (es : List E) (t : τ) (f : τ → β) :
    (fun x => f x.2) <$> (runEvs X (e :: es)).run t =
      (X.step e).run t >>= fun r => (fun x => f x.2) <$> (runEvs X es).run r.2 := by
  simp [runEvs]

/-- When the first item of an honest party `p` is a placed action, its step applies the action,
binds the outcome and removes the item. -/
theorem CSt.pstep_op_head (cap : Caps P) {p : P} (hm : cap.mal p = false)
    (dn rest : List (RItem S P V)) (hdn : ∀ it ∈ dn, it.blocks p = false) (s : S.Foot)
    (f : (V → ℕ) → S.Act s) (x : V) (σ : P → V → ℕ) (adq : P × P → List (IPay S)) :
    CSt.pstep cap p ⟨dn ++ .act (.op p s f x) :: rest, σ, adq⟩ =
      S.place s (f (σ p)) >>= fun n => pure ([], ⟨dn ++ rest, bindAt σ p (some x) n, adq⟩) := by
  have hs := splitP_append (RItem.blocks p) dn (.act (.op p s f x)) rest hdn
    (by simp [RItem.blocks, RItem.lproj, CAct.lproj])
  simp [CSt.pstep, hm, hs]

/-- When the first item of an honest party `p` is a communication from `p`, its step puts the
message in flight. -/
theorem CSt.pstep_send_head (cap : Caps P) {p r : P} (hm : cap.mal p = false)
    (dn rest : List (RItem S P V)) (hdn : ∀ it ∈ dn, it.blocks p = false) {a : CAct S P V}
    {x : Option V} (he : a.ends = some (p, r, x)) (σ : P → V → ℕ)
    (adq : P × P → List (IPay S)) :
    CSt.pstep cap p ⟨dn ++ .act a :: rest, σ, adq⟩ =
      pure ([], ⟨dn ++ .msg .fly p r (a.pay (σ p)) x :: rest, σ, adq⟩) := by
  have hs := splitP_append (RItem.blocks p) dn (.act a) rest hdn
    (by simp [RItem.blocks, RItem.lproj, CAct.lproj_of_ends p he])
  rw [CSt.pstep_act_eq hm hs he]
  simp

/-- Delivering on a channel moves its first message in flight to the inbox stage. -/
theorem CSt.deliver_head (cap : Caps P) (p r : P) (dn rest : List (RItem S P V))
    (hdn : ∀ it ∈ dn, it.openOn p r = false) (m : IPay S) (x : Option V) (σ : P → V → ℕ)
    (adq : P × P → List (IPay S)) :
    (CSt.step cap (.deliver p r)).run ⟨dn ++ .msg .fly p r m x :: rest, σ, adq⟩ =
      (pure ([], ⟨dn ++ .msg .inb p r m x :: rest, σ, adq⟩) : T _) := by
  have hs := splitP_append (RItem.openOn p r) dn (.msg .fly p r m x) rest hdn
    (by simp [RItem.openOn])
  simp [CSt.step, StateT.run, moveOpen, hs]

/-- When the first item of the receiver `r` is a message in its inbox from an honest party, its step
marks the message delivered and binds its value. -/
theorem CSt.pstep_recv_head (cap : Caps P) (p : P) {r : P} (hm : cap.mal r = false)
    (dn rest : List (RItem S P V)) (hdn : ∀ it ∈ dn, it.blocks r = false) (m : IPay S)
    (x : Option V) (σ : P → V → ℕ) (adq : P × P → List (IPay S)) :
    CSt.pstep cap r ⟨dn ++ .msg .inb p r m x :: rest, σ, adq⟩ =
      pure ([], ⟨dn ++ .msg .done p r m x :: rest, bindAt σ r x m.valOf, adq⟩) := by
  have hs := splitP_append (RItem.blocks r) dn (.msg .inb p r m x) rest hdn
    (by simp [RItem.blocks, RItem.lproj])
  simp [CSt.pstep, hm, hs]

/-- The schedule of a choreography after a prefix of received messages is its centralised
run. -/
theorem sched_run_aux [LawfulMonad T] (cap : Caps P) (hm : ∀ p, cap.mal p = false)
    (X : SysH T (CSt S P V) (CEv S P) (List (Obs S P))) (hX : X.step = CSt.step cap) :
    ∀ (c : List (CAct S P V)) (dn : List (RItem S P V)) (σ : P → V → ℕ)
      (adq : P × P → List (IPay S)), (∀ it ∈ dn, ∀ p, it.blocks p = false) →
      (∀ it ∈ dn, ∀ s r, it.openOn s r = false) →
      (fun x => x.2.store) <$>
          (runEvs X (c.flatMap CAct.sched)).run ⟨dn ++ c.map .act, σ, adq⟩ =
        (toI c σ).run := by
  intro c
  induction c with
  | nil =>
    intro dn σ adq _ _
    simp [runEvs, toI, IChor.run]
  | cons a c ih =>
    intro dn σ adq h1 h2
    cases he : a.ends with
    | none =>
      obtain ⟨p, s, f, x, rfl⟩ := CAct.ends_eq_none he
      have e1 : (CSt.step cap (.step p)).run ⟨dn ++ .act (.op p s f x) :: c.map .act, σ, adq⟩ =
          S.place s (f (σ p)) >>= fun n =>
            pure ([], ⟨dn ++ c.map .act, bindAt σ p (some x) n, adq⟩) :=
        CSt.pstep_op_head cap (hm p) dn _ (fun it hit => h1 it hit p) s f x σ adq
      simp only [List.flatMap_cons, CAct.sched, List.map_cons, List.cons_append,
        List.nil_append, runEvs_cons_store, hX, e1, bind_assoc, pure_bind, toI, IChor.run]
      congr 1
      funext n
      exact ih dn _ adq h1 h2
    | some v =>
      obtain ⟨p, r, x⟩ := v
      have hsched : a.sched = [.step p, .deliver p r, .step r] := by
        cases a <;> simp_all [CAct.ends, CAct.sched]
      have htoI : (toI (a :: c) σ).run = (toI c (bindAt σ r x (a.pay (σ p)).valOf)).run := by
        cases a with
        | op => simp [CAct.ends] at he
        | tell p' r' e x' =>
          simp only [CAct.ends, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          simp [toI, IChor.run, CAct.pay, IPay.valOf]
        | xfer p' r' s =>
          simp only [CAct.ends, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          simp [toI, IChor.run, bindAt]
      have e1 : (CSt.step cap (.step p)).run ⟨dn ++ .act a :: c.map .act, σ, adq⟩ =
          pure ([], ⟨dn ++ .msg .fly p r (a.pay (σ p)) x :: c.map .act, σ, adq⟩) :=
        CSt.pstep_send_head cap (hm p) dn _ (fun it hit => h1 it hit p) he σ adq
      have e2 := CSt.deliver_head cap p r dn (c.map .act) (fun it hit => h2 it hit p r)
        (a.pay (σ p)) x σ adq
      have e3 : (CSt.step cap (.step r)).run
          ⟨dn ++ .msg .inb p r (a.pay (σ p)) x :: c.map .act, σ, adq⟩ =
          pure ([], ⟨dn ++ .msg .done p r (a.pay (σ p)) x :: c.map .act,
            bindAt σ r x (a.pay (σ p)).valOf, adq⟩) :=
        CSt.pstep_recv_head cap p (hm r) dn _ (fun it hit => h1 it hit r) _ x σ adq
      have hih := ih (dn ++ [.msg .done p r (a.pay (σ p)) x])
        (bindAt σ r x (a.pay (σ p)).valOf) adq
        (by
          intro it hit p'
          rcases List.mem_append.1 hit with hit | hit
          · exact h1 it hit p'
          · simp only [List.mem_singleton] at hit
            subst hit
            simp [RItem.blocks, RItem.lproj])
        (by
          intro it hit s' r'
          rcases List.mem_append.1 hit with hit | hit
          · exact h2 it hit s' r'
          · simp only [List.mem_singleton] at hit
            subst hit
            simp [RItem.openOn])
      rw [htoI]
      simp only [List.flatMap_cons, hsched, List.map_cons, List.cons_append,
        List.nil_append, runEvs_cons_store, hX, e1, e2, e3, pure_bind]
      simpa using hih

/-- **The schedule in the order of the choreography is the centralised run**, when no party
is malicious. Analogue: `CConf.seq_step_conc`, `RStmt.sstep_cstep`. -/
theorem concSys_sched_run [LawfulMonad T] (cap : Caps P) (hm : ∀ p, cap.mal p = false)
    (c : List (CAct S P V)) (σ : P → V → ℕ) :
    (fun x => x.2.store) <$>
        (runEvs (concSys cap c σ) (c.flatMap CAct.sched)).run (concSys cap c σ).init =
      (toI c σ).run :=
  sched_run_aux cap hm (concSys cap c σ) rfl c [] σ _ (by simp) (by simp)

end CatCrypt.Crypto.Choreography.Instr.Conc
