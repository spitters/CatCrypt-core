/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Concurrent.Label
public import CatCryptCore.Crypto.Choreography.Concurrent.Source
public import CatCryptCore.Crypto.Choreography.Atomic.Centralised

/-!
# Viaduct choreographies over idealized hosts

The target language of protocol synthesis in Acay, Gancher, Recto and Myers, "Secure
Synthesis of Distributed Cryptographic Applications" (CSF 2024, §VI): a choreography whose
parties are real hosts and idealized hosts (`Local(A)`, `Replication(A,B)`, `MPC(A,B)`, …),
each with a label, in which every binding is located at a party and values move between
parties through explicit communications.

## Main definitions

* `Party H K`: a real host `host h` or an idealized host `ideal k`; `PartyLabeling` gives
  each a label, `PartyLabeling.label`.
* `CStmt LL H K C`: located `let`, communication `comm` with an annotation in `C` (a channel
  cap for later stages), `input`, `output`, `relabel` (declassify or endorse at a party),
  and `ite` decided at a party, with a continuation, and `skip`.
* `CStmt.erase`: the source program obtained by dropping locations; a communication becomes
  a `let` of the variable.
* `CStmt.append`: sequencing of choreographies.
* `CEvent`, `cEventContainer`, `CStmt.denote`: the centralised event-tree semantics, whose
  binding events `assignAt` and `commAt` carry the parties, and whose `select` event records
  the branch a conditional takes.
* `CTree.forget`: the translation of choreography event trees into source event trees
  (parties forgotten, selections dropped), and `CStmt.runHonest`, the honest run (the source
  honest handler after forgetting parties).
* `CStmt.bindings`, `Authorized`, `authorizedB`: the authority condition (every party holds
  only data whose label it is trusted with, in both components) and its Boolean check.
* `PartyCorruption`, `PartyCorruption.ofAttack`, `CEvent.leaksB`, `CEvent.advChoosesB`: the
  parameters of a corruption handler at party granularity (which events reach the adversary:
  a binding held by a leaking party or of a public label, and every selection; and which
  values it chooses).
* `viaductCfg`, `CStmt.toChoreoProg`: the embedding into Atomic `ChoreoProg`, with parties
  enumerated by an equivalence with `Fin n`, local steps as `localOp` over the source event
  container and communications as `send` followed by `receive`; `honestBundle`, the
  centralised honest handler bundle.

## Main results

* `CStmt.denote_forget`: forgetting parties maps the denotation of a choreography to the
  denotation of its erasure.
* `CStmt.runHonest_erase`: the honest run of a choreography equals `Stmt.runHonest` of its
  erasure, for every choreography, environment and input state.
* `authorizedB_iff`: the Boolean check decides `Authorized`.
* `authorized_leak_public`, `authorized_choose_untrusted`: under `Authorized`, a label held
  by a corrupt party is public and a label computed at a malicious party is untrusted.
* `CTree.forget_bind`: forgetting parties commutes with `bind`.
* `CStmt.holders_of_occurs`, `authorized_leaksB_public`, `authorized_event_leak_public`,
  `authorized_event_choose_untrusted`: the same for every binding event of the denotation.
* `CStmt.centralised_toChoreoProg`: the centralised run of the embedded program under the
  honest bundle equals the honest handler run of the forgotten denotation, with the message
  buffer restored.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.SecureSynthesis

open CatCrypt.Crypto.Choreography.ContainerChor (Container)
open CatCrypt.Crypto.Choreography.Atomic

/-! ### Parties -/

/-- A party of a choreography: a real host or an idealized host. -/
inductive Party (H K : Type) where
  | host (h : H)
  | ideal (k : K)
  deriving DecidableEq

/-- The labels of the parties: each host and each idealized host has a label, for instance
`Label.ofHost h` for a host `h` and `Label.mpc a b` for `MPC(a, b)`. -/
structure PartyLabeling (H K : Type) where
  /-- The label of a real host. -/
  hostLabel : H → Label H
  /-- The label of an idealized host. -/
  idealLabel : K → Label H

/-- The label of a party. -/
def PartyLabeling.label {H K : Type} (P : PartyLabeling H K) : Party H K → Label H
  | .host h => P.hostLabel h
  | .ideal k => P.idealLabel k

/-- The holders of each variable: the parties whose local environment carries its current
value. Synthesis tracks them and projection's well-formedness is stated over them. -/
abbrev Holders (H K : Type) : Type := Var → List (Party H K)

/-! ### Choreographies -/

/-- The two relabelling operations. -/
inductive RelabelKind where
  | declassify
  | endorse
  deriving DecidableEq

/-- Choreographies over hosts `H`, idealized hosts `K` and communication annotations `C`. -/
inductive CStmt (LL : LocalLang) (H K C : Type) where
  /-- The empty choreography. -/
  | skip
  /-- Party `p` computes `e` and binds `x : l`. -/
  | letAt (p : Party H K) (x : Var) (l : Label H) (e : Expr LL) (s : CStmt LL H K C)
  /-- The value of `x` held at `p` is sent to `q` over a channel annotated `c` and bound at
  `q` as `x : l`. -/
  | comm (x : Var) (l : Label H) (p q : Party H K) (c : C) (s : CStmt LL H K C)
  /-- Host `h` inputs `x : l`. -/
  | input (x : Var) (l : Label H) (h : H) (s : CStmt LL H K C)
  /-- Host `h` outputs the value of `x`, which it holds. -/
  | output (x : Var) (h : H) (s : CStmt LL H K C)
  /-- Party `p` binds `x : l` to the value of `y` by a declassification or an
  endorsement. -/
  | relabel (p : Party H K) (x : Var) (l : Label H) (k : RelabelKind) (y : Var)
      (s : CStmt LL H K C)
  /-- Party `p` branches on `x`; the parties of the branches learn the choice by selection
  messages from `p` at projection. Variables bound in the branches are local to them. -/
  | ite (p : Party H K) (x : Var) (s₁ s₂ s : CStmt LL H K C)

variable {LL : LocalLang} {H K C : Type}

/-- The source program of a choreography: locations dropped, a communication as a `let` of
the variable, a relabelling as the corresponding declassify or endorse. -/
def CStmt.erase : CStmt LL H K C → Stmt LL H (Label H)
  | .skip => .skip
  | .letAt _ x l e s => .letE x l e s.erase
  | .comm x l _ _ _ s => .letE x l (.var x) s.erase
  | .input x l h s => .input x l h s.erase
  | .output x h s => .output (.var x) h s.erase
  | .relabel _ x l .declassify y s => .declassify x l y s.erase
  | .relabel _ x l .endorse y s => .endorse x l y s.erase
  | .ite _ x s₁ s₂ s => .ite x s₁.erase s₂.erase s.erase

/-- The parties a choreography names. -/
def CStmt.parties : CStmt LL H K C → List (Party H K)
  | .skip => []
  | .letAt p _ _ _ s => p :: s.parties
  | .comm _ _ p q _ s => p :: q :: s.parties
  | .input _ _ h s => .host h :: s.parties
  | .output _ h s => .host h :: s.parties
  | .relabel p _ _ _ _ s => p :: s.parties
  | .ite p _ s₁ s₂ s => p :: s₁.parties ++ s₂.parties ++ s.parties

/-- The located bindings of a choreography: each party paired with the label of a value it
holds. A communication contributes its sender and its receiver. -/
def CStmt.bindings : CStmt LL H K C → List (Party H K × Label H)
  | .skip => []
  | .letAt p _ l _ s => (p, l) :: s.bindings
  | .comm _ l p q _ s => (p, l) :: (q, l) :: s.bindings
  | .input _ l h s => (.host h, l) :: s.bindings
  | .output _ _ s => s.bindings
  | .relabel p _ l _ _ s => (p, l) :: s.bindings
  | .ite _ _ s₁ s₂ s => s₁.bindings ++ s₂.bindings ++ s.bindings

/-- `s.append t` runs `s` and then `t`: the final `skip` of `s` (outside the branches of
`ite`) is replaced by `t`. -/
def CStmt.append : CStmt LL H K C → CStmt LL H K C → CStmt LL H K C
  | .skip, t => t
  | .letAt p x l e s, t => .letAt p x l e (s.append t)
  | .comm x l p q c s, t => .comm x l p q c (s.append t)
  | .input x l h s, t => .input x l h (s.append t)
  | .output x h s, t => .output x h (s.append t)
  | .relabel p x l k y s, t => .relabel p x l k y (s.append t)
  | .ite p x s₁ s₂ s, t => .ite p x s₁ s₂ (s.append t)

/-! ### Events and the centralised denotation -/

/-- Events of a choreography run. -/
inductive CEvent (LL : LocalLang) (H K C : Type) where
  /-- Host `h` supplies an input. -/
  | input (h : H)
  /-- Host `h` receives the output `v`. -/
  | output (h : H) (v : LL.Val)
  /-- Party `p` binds `x : l` to the computed value `v`. -/
  | assignAt (p : Party H K) (x : Var) (l : Label H) (v : LL.Val)
  /-- Party `p` sends the value `v` of `x` to `q` over a channel annotated `c`; `q` binds
  `x : l`. -/
  | commAt (p q : Party H K) (x : Var) (l : Label H) (c : C) (v : LL.Val)
  /-- Party `p` decides the conditional on `x` with the branch `b` (`true` for the first). -/
  | select (p : Party H K) (x : Var) (b : Bool)
  /-- Evaluation failed. -/
  | stuck

/-- The response type of a choreography event. -/
def CEvent.Resp : CEvent LL H K C → Type
  | .input _ => LL.Val
  | .output _ _ => Unit
  | .assignAt _ _ _ _ => LL.Val
  | .commAt _ _ _ _ _ _ => LL.Val
  | .select _ _ _ => Unit
  | .stuck => Empty

/-- The container of choreography events. -/
def cEventContainer (LL : LocalLang) (H K C : Type) : Container where
  Shape := CEvent LL H K C
  Pos := CEvent.Resp

/-- Event trees of choreographies. -/
abbrev CTree (LL : LocalLang) (H K C : Type) (α : Type) : Type :=
  (cEventContainer LL H K C).FreeM α

/-- The stuck choreography event tree. -/
def cStuck {α : Type} : CTree LL H K C α :=
  .op CEvent.stuck (fun e => Empty.elim e)

/-- Bind `x : l` at party `p` to `ov` through an `assignAt` event; stuck on `none`. -/
def cAssignThen (p : Party H K) (x : Var) (l : Label H) (ov : Option LL.Val)
    (k : LL.Val → CTree LL H K C Unit) : CTree LL H K C Unit :=
  match ov with
  | none => cStuck
  | some v => .op (CEvent.assignAt p x l v) k

/-- The centralised denotation of a choreography in an environment. -/
def CStmt.denote : CStmt LL H K C → Env LL → CTree LL H K C Unit
  | .skip, _ => .ret ()
  | .letAt p x l e s, ρ => cAssignThen p x l (e.eval ρ) (fun v => s.denote (Env.set ρ x v))
  | .comm x l p q c s, ρ =>
      match ρ x with
      | none => cStuck
      | some v => .op (CEvent.commAt p q x l c v) (fun v' => s.denote (Env.set ρ x v'))
  | .input x l h s, ρ =>
      .op (CEvent.input h) (fun v =>
        .op (CEvent.assignAt (.host h) x l v) (fun v' => s.denote (Env.set ρ x v')))
  | .output x h s, ρ =>
      match ρ x with
      | none => cStuck
      | some v => .op (CEvent.output h v) (fun _ => s.denote ρ)
  | .relabel p x l _ y s, ρ => cAssignThen p x l (ρ y) (fun v => s.denote (Env.set ρ x v))
  | .ite p x s₁ s₂ s, ρ =>
      match (ρ x).bind LL.toBool with
      | none => cStuck
      | some b => .op (CEvent.select p x b) (fun _ =>
          (if b then s₁.denote ρ else s₂.denote ρ).bind (fun _ => s.denote ρ))

/-! ### Forgetting parties -/

/-- The source event tree of a choreography event tree: binding events forget their parties,
a communication becomes the binding at its receiver, and a selection is dropped. -/
def CTree.forget {α : Type} : CTree LL H K C α → EvTree LL H (Label H) α
  | .ret a => .ret a
  | .op (CEvent.input h) k => .op (Event.input h) fun v => CTree.forget (k v)
  | .op (CEvent.output h v) k => .op (Event.output h v) fun u => CTree.forget (k u)
  | .op (CEvent.assignAt _ x l v) k => .op (Event.assign x l v) fun v' => CTree.forget (k v')
  | .op (CEvent.commAt _ _ x l _ v) k => .op (Event.assign x l v) fun v' => CTree.forget (k v')
  | .op (CEvent.select _ _ _) k => CTree.forget (k ())
  | .op CEvent.stuck k => .op Event.stuck fun r => CTree.forget (k r)

/-- Unfolding lemma of `CTree.forget` at a selection: the selection is dropped. -/
@[simp] theorem CTree.forget_select {α : Type} (p : Party H K) (x : Var) (b : Bool)
    (k : (cEventContainer LL H K C).Pos (CEvent.select p x b) → CTree LL H K C α) :
    CTree.forget (.op (CEvent.select p x b) k : CTree LL H K C α) = CTree.forget (k ()) :=
  rfl

/-- Forgetting parties commutes with `bind`. -/
theorem CTree.forget_bind {α β : Type} (t : CTree LL H K C α) (f : α → CTree LL H K C β) :
    CTree.forget (t.bind f) = (CTree.forget t).bind fun a => CTree.forget (f a) := by
  induction t with
  | ret a => rfl
  | op e k ih =>
    cases e <;> simp only [Container.FreeM.bind, CTree.forget] <;>
      first | exact ih _ | (congr 1; funext r; exact ih r)

/-- Forgetting the parties of the stuck choreography event tree gives the stuck source event
tree. -/
theorem forget_cStuck {α : Type} : (cStuck : CTree LL H K C α).forget = stuckM := by
  simp only [cStuck, stuckM, CTree.forget]
  congr 1
  funext r
  exact Empty.elim r

/-- Forgetting the parties of `cAssignThen p x l ov k` gives `assignThen x l ov` followed by the
forgotten continuation. -/
theorem forget_cAssignThen (p : Party H K) (x : Var) (l : Label H) (ov : Option LL.Val)
    (k : LL.Val → CTree LL H K C Unit) :
    (cAssignThen p x l ov k).forget = assignThen x l ov (fun v => CTree.forget (k v)) := by
  cases ov with
  | none => exact forget_cStuck
  | some v => rfl

/-- Forgetting parties maps the denotation of a choreography to the denotation of its
erasure. -/
theorem CStmt.denote_forget (s : CStmt LL H K C) (ρ : Env LL) :
    (s.denote ρ).forget = s.erase.denote ρ := by
  induction s generalizing ρ with
  | skip => rfl
  | letAt p x l e s ih =>
    simp only [CStmt.denote, CStmt.erase, Stmt.denote, forget_cAssignThen, ih]
  | comm x l p q c s ih =>
    cases h : ρ x with
    | none =>
      simp only [CStmt.denote, CStmt.erase, Stmt.denote, Expr.eval, assignThen, h,
        forget_cStuck]
    | some v =>
      simp only [CStmt.denote, CStmt.erase, Stmt.denote, Expr.eval, assignThen, h,
        CTree.forget, ih]
      rfl
  | input x l h s ih =>
    simp only [CStmt.denote, CStmt.erase, Stmt.denote, CTree.forget, ih]
  | output x h s ih =>
    cases hv : ρ x with
    | none =>
      simp only [CStmt.denote, CStmt.erase, Stmt.denote, Expr.eval, hv, forget_cStuck]
    | some v =>
      simp only [CStmt.denote, CStmt.erase, Stmt.denote, Expr.eval, hv, CTree.forget, ih]
  | relabel p x l k y s ih =>
    cases k <;> simp only [CStmt.denote, CStmt.erase, Stmt.denote, forget_cAssignThen, ih]
  | ite p x s₁ s₂ s ih₁ ih₂ ih =>
    cases hb : (ρ x).bind LL.toBool with
    | none => simp only [CStmt.denote, CStmt.erase, Stmt.denote, hb, forget_cStuck]
    | some b =>
      cases b <;>
        simp only [CStmt.denote, CStmt.erase, Stmt.denote, hb, CTree.forget_select,
          CTree.forget_bind, ih₁, ih₂, ih, Bool.false_eq_true, ite_true, ite_false]

/-- The honest run of a choreography: the source honest handler on the denotation with
parties forgotten. -/
def CStmt.runHonest [DecidableEq H] (s : CStmt LL H K C) (ρ : Env LL) (σ : HState LL H) :
    Option (HState LL H) :=
  (runHonestM (s.denote ρ).forget σ).map Prod.snd

/-- The honest run of a choreography equals the honest run of its erasure. -/
theorem CStmt.runHonest_erase [DecidableEq H] (s : CStmt LL H K C) (ρ : Env LL)
    (σ : HState LL H) : s.runHonest ρ σ = s.erase.runHonest ρ σ := by
  simp only [CStmt.runHonest, Stmt.runHonest, CStmt.denote_forget]

/-! ### Authority -/

/-- Authority (Acay et al., §VI): every party holds only data whose label it is trusted
with, in both components: `l.conf ≤ (label p).conf` and `l.integ ≤ (label p).integ` in the
trust order. -/
def Authorized (P : PartyLabeling H K) (s : CStmt LL H K C) : Prop :=
  ∀ b ∈ s.bindings, b.2.conf.le (P.label b.1).conf ∧ b.2.integ.le (P.label b.1).integ

/-- Boolean check of `Authorized`. -/
def authorizedB [DecidableEq H] (P : PartyLabeling H K) (s : CStmt LL H K C) : Bool :=
  s.bindings.all fun b => b.2.conf.leB (P.label b.1).conf && b.2.integ.leB (P.label b.1).integ

/-- The Boolean check `authorizedB` returns `true` exactly when the choreography is `Authorized`
under the party labeling. -/
theorem authorizedB_iff [DecidableEq H] (P : PartyLabeling H K) (s : CStmt LL H K C) :
    authorizedB P s = true ↔ Authorized P s := by
  simp [authorizedB, Authorized, PForm.leB_iff]

/-! ### Corruption at party granularity -/

/-- The parameters of a corruption handler at party granularity: the parties whose values
reach the adversary, the labels whose values reach the adversary wherever they are held, and
the parties whose values the adversary chooses. -/
structure PartyCorruption (H K : Type) where
  /-- The adversary sees the values party `p` holds. -/
  leaks : Party H K → Bool
  /-- The adversary sees the values of label `l`. -/
  pub : Label H → Bool
  /-- The adversary chooses the values party `p` computes. -/
  chooses : Party H K → Bool

/-- The corruption of parties under a static attack: a party leaks when its label is public,
a value leaks when its label is public, and a party is adversarial when its label is
untrusted. For a host labelled `Label.ofHost h` the party conditions are `h ∈ A.corrupt` and
`h ∈ A.malicious`. -/
def PartyCorruption.ofAttack [DecidableEq H] (P : PartyLabeling H K) (A : Attack H) :
    PartyCorruption H K where
  leaks p := Label.isPublicB A (P.label p)
  pub := Label.isPublicB A
  chooses p := Label.isUntrustedB A (P.label p)

/-- Under `Authorized`, a label held by a party that leaks under the attack is public. -/
theorem authorized_leak_public [DecidableEq H] {P : PartyLabeling H K} {s : CStmt LL H K C}
    (hA : Authorized P s) (A : Attack H) {p : Party H K} {l : Label H}
    (hb : (p, l) ∈ s.bindings) (hp : (PartyCorruption.ofAttack P A).leaks p = true) :
    Label.isPublic A l :=
  (hA _ hb).1 _ ((Label.isPublicB_iff A _).1 hp)

/-- Under `Authorized`, a label held by a party that leaks under the attack, or that is public
under the attack, is public. -/
theorem authorized_bind_leak_public [DecidableEq H] {P : PartyLabeling H K}
    {s : CStmt LL H K C} (hA : Authorized P s) (A : Attack H) {p : Party H K} {l : Label H}
    (hb : (p, l) ∈ s.bindings)
    (hp : ((PartyCorruption.ofAttack P A).leaks p || (PartyCorruption.ofAttack P A).pub l) =
      true) :
    Label.isPublic A l := by
  rcases Bool.or_eq_true_iff.1 hp with h | h
  · exact authorized_leak_public hA A hb h
  · exact (Label.isPublicB_iff A l).1 h

/-- Under `Authorized`, a label computed at a party the adversary controls is untrusted. -/
theorem authorized_choose_untrusted [DecidableEq H] {P : PartyLabeling H K}
    {s : CStmt LL H K C} (hA : Authorized P s) (A : Attack H) {p : Party H K} {l : Label H}
    (hb : (p, l) ∈ s.bindings) (hp : (PartyCorruption.ofAttack P A).chooses p = true) :
    Label.isUntrusted A l :=
  (hA _ hb).2 _ ((Label.isUntrustedB_iff A _).1 hp)

/-- The parties holding the value of a binding event, with its label. -/
def CEvent.holders : CEvent LL H K C → List (Party H K × Label H)
  | .assignAt p _ l _ => [(p, l)]
  | .commAt p q _ l _ _ => [(p, l), (q, l)]
  | _ => []

/-- An event reaches the adversary: a binding event when a party holding its value leaks or
its label is public, a selection always: the branch it carries is visible on the network, which
is why `SimHyp.guard` requires the guard to be public and trusted under the attack. -/
def CEvent.leaksB (w : PartyCorruption H K) : CEvent LL H K C → Bool
  | .assignAt p _ l _ => w.leaks p || w.pub l
  | .commAt p q _ l _ _ => w.leaks p || w.leaks q || w.pub l
  | .select _ _ _ => true
  | _ => false

/-- The adversary chooses the value of a binding event computed at, or sent by, a party it
controls. -/
def CEvent.advChoosesB (w : PartyCorruption H K) : CEvent LL H K C → Bool
  | .assignAt p _ _ _ => w.chooses p
  | .commAt p _ _ _ _ _ => w.chooses p
  | _ => false

/-- An operation occurs in a free-monad tree. -/
inductive Occurs {Cn : Container} {α : Type} (e : Cn.Shape) : Cn.FreeM α → Prop
  | here (k : Cn.Pos e → Cn.FreeM α) : Occurs e (.op e k)
  | there (s : Cn.Shape) (k : Cn.Pos s → Cn.FreeM α) (r : Cn.Pos s) :
      Occurs e (k r) → Occurs e (.op s k)

/-- An operation occurring in `m.bind f` occurs in `m`, or in `f a` for some value `a`. -/
theorem Occurs.of_bind {Cn : Container} {α β : Type} {e : Cn.Shape} (m : Cn.FreeM α)
    (f : α → Cn.FreeM β) (h : Occurs e (m.bind f)) : Occurs e m ∨ ∃ a, Occurs e (f a) := by
  induction m with
  | ret a => exact Or.inr ⟨a, h⟩
  | op s k ih =>
    change Occurs e (.op s fun p => (k p).bind f) at h
    cases h with
    | here => exact Or.inl (.here k)
    | there _ _ r hr => exact (ih r hr).elim (fun h => Or.inl (.there _ _ r h)) Or.inr

/-- An operation occurring in the tree `.op s k` is `s` itself or occurs in `k r` for some answer
`r`. -/
theorem Occurs.of_op {Cn : Container} {α : Type} {e s : Cn.Shape} {k : Cn.Pos s → Cn.FreeM α}
    (h : Occurs e (.op s k)) : e = s ∨ ∃ r, Occurs e (k r) := by
  cases h with
  | here => exact Or.inl rfl
  | there _ _ r hr => exact Or.inr ⟨r, hr⟩

/-- The only event that occurs in the stuck choreography tree is `stuck`. -/
theorem occurs_cStuck {α : Type} {e : CEvent LL H K C} (h : Occurs e (cStuck : CTree LL H K C α)) :
    e = .stuck :=
  (Occurs.of_op h).elim id fun ⟨r, _⟩ => Empty.elim r

/-- An event occurring in `cAssignThen p x l ov k` is an `assignAt` of `x` at `p`, the event
`stuck`, or an event of a continuation `k v`. -/
theorem occurs_cAssignThen {p : Party H K} {x : Var} {l : Label H} {ov : Option LL.Val}
    {k : LL.Val → CTree LL H K C Unit} {e : CEvent LL H K C}
    (h : Occurs e (cAssignThen p x l ov k)) :
    (∃ v, e = .assignAt p x l v) ∨ e = .stuck ∨ ∃ v, Occurs e (k v) := by
  cases ov with
  | none => exact Or.inr (Or.inl (occurs_cStuck h))
  | some v =>
    rcases Occurs.of_op h with h | ⟨r, hr⟩
    · exact Or.inl ⟨v, h⟩
    · exact Or.inr (Or.inr ⟨r, hr⟩)

/-- The holders of every binding event of the denotation are bindings of the
choreography. -/
theorem CStmt.holders_of_occurs (s : CStmt LL H K C) (ρ : Env LL) (e : CEvent LL H K C)
    (he : Occurs e (s.denote ρ)) : ∀ b ∈ e.holders, b ∈ s.bindings := by
  induction s generalizing ρ with
  | skip => nomatch he
  | letAt p x l e' s ih =>
    intro b hb
    rcases occurs_cAssignThen he with ⟨v, rfl⟩ | rfl | ⟨v, hv⟩
    · grind only [CEvent.holders, CStmt.bindings, = List.mem_cons, ← List.not_mem_nil]
    · simp [CEvent.holders] at hb
    · exact List.mem_cons_of_mem _ (ih _ hv b hb)
  | comm x l p q c s ih =>
    intro b hb
    cases h : ρ x with
    | none =>
      simp only [CStmt.denote, h] at he
      simp [occurs_cStuck he, CEvent.holders] at hb
    | some v =>
      simp only [CStmt.denote, h] at he
      rcases Occurs.of_op he with rfl | ⟨r, hr⟩
      · grind only [CEvent.holders, CStmt.bindings, = List.mem_cons, ← List.not_mem_nil]
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih _ hr b hb))
  | input x l h s ih =>
    intro b hb
    rcases Occurs.of_op he with rfl | ⟨r, hr⟩
    · simp [CEvent.holders] at hb
    rcases Occurs.of_op hr with rfl | ⟨r', hr'⟩
    · grind only [CEvent.holders, CStmt.bindings, = List.mem_cons, ← List.not_mem_nil]
    · exact List.mem_cons_of_mem _ (ih _ hr' b hb)
  | output x h s ih =>
    intro b hb
    cases hv : ρ x with
    | none =>
      simp only [CStmt.denote, hv] at he
      simp [occurs_cStuck he, CEvent.holders] at hb
    | some v =>
      simp only [CStmt.denote, hv] at he
      rcases Occurs.of_op he with rfl | ⟨r, hr⟩
      · simp [CEvent.holders] at hb
      · exact ih _ hr b hb
  | relabel p x l k y s ih =>
    intro b hb
    rcases occurs_cAssignThen he with ⟨v, rfl⟩ | rfl | ⟨v, hv⟩
    · grind only [CEvent.holders, CStmt.bindings, = List.mem_cons, ← List.not_mem_nil]
    · simp [CEvent.holders] at hb
    · exact List.mem_cons_of_mem _ (ih _ hv b hb)
  | ite p x s₁ s₂ s ih₁ ih₂ ih =>
    intro b hb
    simp only [CStmt.bindings, List.mem_append]
    cases hg : (ρ x).bind LL.toBool with
    | none =>
      simp only [CStmt.denote, hg] at he
      simp [occurs_cStuck he, CEvent.holders] at hb
    | some g =>
      simp only [CStmt.denote, hg] at he
      rcases Occurs.of_op he with rfl | ⟨_, he⟩
      · simp [CEvent.holders] at hb
      rcases Occurs.of_bind _ _ he with h' | ⟨_, h'⟩
      · cases g
        · exact Or.inl (Or.inr (ih₂ _ h' b hb))
        · exact Or.inl (Or.inl (ih₁ _ h' b hb))
      · exact Or.inr (ih _ h' b hb)

/-- All holders of a binding event carry the same label. -/
theorem CEvent.holders_label (e : CEvent LL H K C) {b b' : Party H K × Label H}
    (hb : b ∈ e.holders) (hb' : b' ∈ e.holders) : b.2 = b'.2 := by
  grind only [= CEvent.holders.eq_def, = List.mem_cons, ← List.not_mem_nil]

/-- Under `Authorized`, a binding event whose holders are bindings of the choreography and
that reaches the adversary has a public label. -/
theorem authorized_leaksB_public [DecidableEq H] {P : PartyLabeling H K}
    {s : CStmt LL H K C} (hA : Authorized P s) (A : Attack H) {e : CEvent LL H K C}
    (hs : ∀ b ∈ e.holders, b ∈ s.bindings)
    (hl : e.leaksB (PartyCorruption.ofAttack P A) = true) :
    ∀ b ∈ e.holders, Label.isPublic A b.2 := by
  intro b hb
  have hpub : ∀ l, (PartyCorruption.ofAttack P A).pub l = true → Label.isPublic A l :=
    fun l h => (Label.isPublicB_iff A l).1 h
  cases e with
  | assignAt p x l v =>
    simp only [CEvent.holders, List.mem_singleton] at hb
    subst hb
    simp only [CEvent.leaksB, Bool.or_eq_true] at hl
    rcases hl with hl | hl
    · exact authorized_leak_public hA A (hs _ (by simp [CEvent.holders])) hl
    · exact hpub _ hl
  | commAt p q x l c v =>
    have hbl : b.2 = l := by
      simp only [CEvent.holders, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> rfl
    rw [hbl]
    simp only [CEvent.leaksB, Bool.or_eq_true] at hl
    rcases hl with (hl | hl) | hl
    · exact authorized_leak_public hA A (hs (p, l) (by simp [CEvent.holders])) hl
    · exact authorized_leak_public hA A (hs (q, l) (by simp [CEvent.holders])) hl
    · exact hpub _ hl
  | _ => simp [CEvent.holders] at hb

/-- Under `Authorized`, a binding event of the denotation that reaches the adversary has a
public label. -/
theorem authorized_event_leak_public [DecidableEq H] {P : PartyLabeling H K}
    {s : CStmt LL H K C} (hA : Authorized P s) (A : Attack H) (ρ : Env LL)
    {e : CEvent LL H K C} (he : Occurs e (s.denote ρ))
    (hl : e.leaksB (PartyCorruption.ofAttack P A) = true) :
    ∀ b ∈ e.holders, Label.isPublic A b.2 :=
  authorized_leaksB_public hA A (s.holders_of_occurs ρ e he) hl

/-- Under `Authorized`, a binding event of the denotation whose value the adversary chooses
has an untrusted label. -/
theorem authorized_event_choose_untrusted [DecidableEq H] {P : PartyLabeling H K}
    {s : CStmt LL H K C} (hA : Authorized P s) (A : Attack H) (ρ : Env LL)
    {e : CEvent LL H K C} (he : Occurs e (s.denote ρ))
    (hc : e.advChoosesB (PartyCorruption.ofAttack P A) = true) :
    ∀ b ∈ e.holders.take 1, Label.isUntrusted A b.2 := by
  intro b hb
  have hbs := s.holders_of_occurs ρ e he b (List.mem_of_mem_take hb)
  cases e <;> simp [CEvent.holders, CEvent.advChoosesB] at hb hc <;> subst hb <;>
    exact authorized_choose_untrusted hA A hbs hc

/-! ### Embedding into Atomic choreographies -/

/-- The Atomic configuration of a choreography with `n` parties: messages are values and
every party's local signature is the source event container. -/
abbrev viaductCfg (LL : LocalLang) (H : Type) (n : ℕ) : ChoreoConfig' where
  numParties := n
  Msg := LL.Val
  LocalSig := fun _ => eventContainer LL H (Label H)

/-- The stuck Atomic program at party `q`. -/
def chStuck {n : ℕ} {α : Type} (q : Fin n) : ChoreoProg (viaductCfg LL H n) α :=
  .op (.localOp q Event.stuck) (fun r => Empty.elim r)

/-- The embedding of a choreography into Atomic `ChoreoProg`, parties enumerated by `E`:
local steps are `localOp` events of the source event container at the party that performs
them, and a communication is a `send` and a `receive` followed by the binding at the
receiver. -/
def CStmt.toChoreoProg {n : ℕ} (E : Party H K ≃ Fin n) :
    CStmt LL H K C → Env LL → ChoreoProg (viaductCfg LL H n) Unit
  | .skip, _ => .ret ()
  | .letAt p x l e s, ρ =>
      match e.eval ρ with
      | none => chStuck (E p)
      | some v => .op (.localOp (E p) (Event.assign x l v))
          (fun v' => s.toChoreoProg E (Env.set ρ x v'))
  | .comm x l p q _ s, ρ =>
      match ρ x with
      | none => chStuck (E p)
      | some v => .op (.send (E p) (E q) v) (fun _ =>
          .op (.receive (E p) (E q)) (fun m =>
            .op (.localOp (E q) (Event.assign x l m))
              (fun v' => s.toChoreoProg E (Env.set ρ x v'))))
  | .input x l h s, ρ =>
      .op (.localOp (E (.host h)) (Event.input h)) (fun v =>
        .op (.localOp (E (.host h)) (Event.assign x l v))
          (fun v' => s.toChoreoProg E (Env.set ρ x v')))
  | .output x h s, ρ =>
      match ρ x with
      | none => chStuck (E (.host h))
      | some v => .op (.localOp (E (.host h)) (Event.output h v)) (fun _ => s.toChoreoProg E ρ)
  | .relabel p x l _ y s, ρ =>
      match ρ y with
      | none => chStuck (E p)
      | some v => .op (.localOp (E p) (Event.assign x l v))
          (fun v' => s.toChoreoProg E (Env.set ρ x v'))
  | .ite p x s₁ s₂ s, ρ =>
      match (ρ x).bind LL.toBool with
      | none => chStuck (E p)
      | some b =>
          (if b then s₁.toChoreoProg E ρ else s₂.toChoreoProg E ρ).bind
            (fun _ => s.toChoreoProg E ρ)

/-- The monad of the centralised honest run: a stack of messages in transit over the honest
handler state. -/
abbrev HonestM (LL : LocalLang) (H : Type) : Type → Type :=
  StateT (List LL.Val) (StateT (HState LL H) Option)

/-- The honest handler of one source event. -/
def honestLocal [DecidableEq H] {L : Type} :
    (o : Event LL H L) → HState LL H → Option (o.Resp × HState LL H)
  | .input h => fun σ => σ.pop h
  | .output h v => fun σ => some ((), σ.emit h v)
  | .assign _ _ v => fun σ => some (v, σ)
  | .stuck => fun _ => none

/-- The honest handler run of an operation node, through `honestLocal`. -/
theorem runHonestM_op [DecidableEq H] {L α : Type} (o : Event LL H L)
    (k : o.Resp → EvTree LL H L α) (σ : HState LL H) :
    runHonestM (.op o k) σ = (honestLocal o σ).bind fun p => runHonestM (k p.1) p.2 := by
  cases o <;> rfl

/-- The centralised honest handler bundle: `send` pushes the message, `receive` pops it, and
local steps run the honest handler of source events. -/
def honestBundle [DecidableEq H] (n : ℕ) :
    CentralisedHandlerBundle (viaductCfg LL H n) (HonestM LL H) where
  chSend _ _ m := fun buf σ => some (((), m :: buf), σ)
  chRecv _ _ := fun buf σ =>
    match buf with
    | [] => none
    | m :: ms => some ((m, ms), σ)
  chBroadcast _ _ := fun buf σ => some (((), buf), σ)
  localH _ o := fun buf σ => (honestLocal o σ).map fun p => ((p.1, buf), p.2)

section HonestBundle

variable [DecidableEq H] {n : ℕ}

/-- The centralised handler of the honest bundle runs a local operation of party `q` by the
honest source handler and continues with the answer. -/
theorem honestBundle_localOp {α : Type} (q : Fin n) (o : Event LL H (Label H))
    (k : (chorContainer (viaductCfg LL H n)).Pos (.localOp q o) →
      ChoreoProg (viaductCfg LL H n) α)
    (buf : List LL.Val) (σ : HState LL H) :
    centralisedHandler (honestBundle n) (.op (.localOp q o) k) buf σ =
      (honestLocal o σ).bind fun p => centralisedHandler (honestBundle n) (k p.1) buf p.2 := by
  simp only [centralisedHandler, opHandler, honestBundle, bind, StateT.bind]
  cases honestLocal o σ <;> rfl

/-- Under the honest bundle, a send immediately followed by the matching receive leaves the
buffer and state unchanged and resumes with the sent value. -/
theorem honestBundle_sendRecv {α : Type} (a b : Fin n) (v : LL.Val)
    (k : LL.Val → ChoreoProg (viaductCfg LL H n) α) (buf : List LL.Val) (σ : HState LL H) :
    centralisedHandler (honestBundle n)
        (.op (.send a b v) fun _ => .op (.receive a b) k) buf σ =
      centralisedHandler (honestBundle n) (k v) buf σ := by
  rfl

/-- The centralised handler of the honest bundle returns `none` on a stuck choreography program. -/
theorem honestBundle_chStuck {α : Type} (q : Fin n) (buf : List LL.Val) (σ : HState LL H) :
    centralisedHandler (honestBundle n) (chStuck q : ChoreoProg (viaductCfg LL H n) α) buf σ =
      none := by
  rfl

/-- The centralised handler of the honest bundle commutes with `bind`: it runs the first program
and then the second from the resulting buffer and state. -/
theorem honestBundle_bind {α β : Type} (c : ChoreoProg (viaductCfg LL H n) α)
    (f : α → ChoreoProg (viaductCfg LL H n) β) (buf : List LL.Val) (σ : HState LL H) :
    centralisedHandler (honestBundle n) (c.bind f) buf σ =
      (centralisedHandler (honestBundle n) c buf σ).bind
        fun p => centralisedHandler (honestBundle n) (f p.1.1) p.1.2 p.2 := by
  induction c generalizing buf σ with
  | ret a => rfl
  | op s k ih =>
    cases s with
    | send a b m => exact ih () _ _
    | receive a b =>
      cases buf with
      | nil => rfl
      | cons m ms => exact ih m ms σ
    | broadcast a m => exact ih () _ _
    | localOp q o =>
      refine (honestBundle_localOp q o (fun p => (k p).bind f) buf σ).trans ?_
      refine Eq.trans ?_ (congrArg (fun t => Option.bind t fun p =>
        centralisedHandler (honestBundle n) (f p.1.1) p.1.2 p.2)
        (honestBundle_localOp q o k buf σ)).symm
      rw [Option.bind_assoc]
      congr 1
      funext p
      exact ih p.1 buf p.2

end HonestBundle

/-- The centralised honest run of the embedded program equals the honest handler run of the
denotation with parties forgotten, and leaves the message stack as it found it. -/
theorem CStmt.centralised_toChoreoProg [DecidableEq H] {n : ℕ} (E : Party H K ≃ Fin n)
    (s : CStmt LL H K C) (ρ : Env LL) (buf : List LL.Val) (σ : HState LL H) :
    centralisedHandler (honestBundle n) (s.toChoreoProg E ρ) buf σ =
      (runHonestM (s.denote ρ).forget σ).map fun p => ((p.1, buf), p.2) := by
  induction s generalizing ρ buf σ with
  | skip => rfl
  | letAt p x l e s ih =>
    cases h : e.eval ρ with
    | none =>
      simp only [CStmt.toChoreoProg, CStmt.denote, cAssignThen, h]
      rfl
    | some v =>
      simp only [CStmt.toChoreoProg, CStmt.denote, cAssignThen, h]
      exact ih _ buf σ
  | comm x l p q c s ih =>
    cases h : ρ x with
    | none =>
      simp only [CStmt.toChoreoProg, CStmt.denote, h]
      rfl
    | some v =>
      simp only [CStmt.toChoreoProg, CStmt.denote, h]
      exact ih _ buf σ
  | input x l h s ih =>
    refine (honestBundle_localOp _ _ _ buf σ).trans ?_
    change ((σ.pop h).bind fun p => centralisedHandler (honestBundle n)
        (s.toChoreoProg E (Env.set ρ x p.1)) buf p.2) =
      Option.map (fun p => ((p.1, buf), p.2)) ((σ.pop h).bind fun p =>
        runHonestM (s.denote (Env.set ρ x p.1)).forget p.2)
    cases σ.pop h with
    | none => rfl
    | some p => exact ih _ buf p.2
  | output x h s ih =>
    cases hv : ρ x with
    | none =>
      simp only [CStmt.toChoreoProg, CStmt.denote, hv]
      rfl
    | some v =>
      simp only [CStmt.toChoreoProg, CStmt.denote, hv]
      exact ih _ buf _
  | relabel p x l k y s ih =>
    cases h : ρ y with
    | none =>
      simp only [CStmt.toChoreoProg, CStmt.denote, cAssignThen, h]
      rfl
    | some v =>
      simp only [CStmt.toChoreoProg, CStmt.denote, cAssignThen, h]
      exact ih _ buf σ
  | ite p x s₁ s₂ s ih₁ ih₂ ih =>
    cases hb : (ρ x).bind LL.toBool with
    | none =>
      simp only [CStmt.toChoreoProg, CStmt.denote, hb]
      rfl
    | some b =>
      simp only [CStmt.toChoreoProg, CStmt.denote, hb, CTree.forget_select]
      rw [honestBundle_bind, CTree.forget_bind, runHonestM_bind]
      cases b <;> simp [ih₁, ih₂, ih, Option.bind_map, Option.map_bind]

end CatCrypt.SecureSynthesis
