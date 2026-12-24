/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Concurrent.Choreo
public import CatCryptCore.Crypto.Choreography.Concurrent.Ideal

/-!
# The corruption semantics of a Viaduct choreography

A choreography `CStmt` (Acay, Gancher, Recto and Myers, CSF 2024, §VI) run centrally as a
transparent transition system under an attack, with corruption at party granularity: the value
of a binding event reaches the adversary when a party holding it leaks (a binding at a corrupt
party, a communication whose sender or receiver is corrupt) or its label is public, as in the
ideal functionality `F_P`, which leaks every public binding; the branch of every conditional
reaches the adversary (a `select` event; guards are public under the paper's guard rule); the
adversary chooses the value of a binding computed at, or sent by, a party it controls, and
overrides the value of a received communication whose variable is in the current override set
and whose label is one it may override (under an attack, an untrusted label); the override set
is keyed by event kind (`BindKind`) and reaches receptions only, so that overriding a message
leaves the sender's binding of the variable to its computed value; it declares the override set
with each `activate` event; it chooses the inputs of malicious hosts and receives the outputs of corrupt hosts. The
decisions are taken by the party of each event as well as its label; the input events are
`IEvent` of `SecureSynthesis.Ideal`.

## Main definitions

* `COut`: outputs of a choreography run (`out h v`, `toAdv h v`, `leak e` for a binding event
  `e` whose value reaches the adversary or a selection `e`), and `COut.host?`, the output
  record of an output to an honest host.
* `BindKind`, `PartyCorruption.setsAt`, `CEvent.advSetsB`: the adversary supplies the value of
  a binding event, at a party it controls or at the reception of an overridden variable of an
  overridable label.
* `choreoAdvance`, `choreoAnswer`: run a choreography tree to its next blocking event, and
  answer that event with an input event.
* `CState`, `choreoStep`, `choreoRun`: the state (with the override set of the last
  `activate`), one activation and the pure fold of activations. The party program
  `choreoBody` of the activation and its loop `choreoSys` (under an attack, parties corrupted
  through `PartyCorruption.ofAttack`, untrusted labels overridable) are in `SecureSynthesis.Systems`,
  so that this module does not import the UC layer.
* `Residual`: a subtree reached from the root of a free-monad tree by answering events.

## Main results

* `choreoRun_noCorruption_eq_runHonest`: with no corrupt host, one activation declaring an
  override set under which the adversary supplies no value, followed by the input schedule of
  the erased program, reproduces, as outputs to hosts, the outputs of `CStmt.runHonest`;
  `choreoSys_noCorruption_eq_runHonest` is its form under an attack with no corrupt host and
  no untrusted party label, with the empty override set.
* `authorized_setsAt_untrusted`, `authorized_event_sets_untrusted`: under `Authorized`, a
  value the adversary supplies has an untrusted label.
* `choreoStep_residual`, `choreoRun_residual`: the state of every run is a residual of the
  denotation.
* `choreoSys_leak_public`, `choreoRun_leak_public`: under `Authorized`, every leak of an
  activation is a selection or a binding event of the denotation all of whose holders carry a
  public label, every adversary output goes to a corrupt host and every host output to an
  honest host.
* `choreoSys_choose_untrusted`: under `Authorized` and any override set, an adversarial input
  is accepted only at a binding event of the denotation whose value the adversary supplies and
  whose label is untrusted, or at an input of a malicious host.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.SecureSynthesis

open CatCrypt.Core
open CatCrypt.Crypto.Choreography.ContainerChor (Container)

/-! ### Residual subtrees -/

/-- `Residual t T`: the tree `t` is reached from `T` by answering a finite sequence of
events. -/
inductive Residual {Cn : Container} {α : Type} : Cn.FreeM α → Cn.FreeM α → Prop
  | refl (t : Cn.FreeM α) : Residual t t
  | step {t : Cn.FreeM α} (s : Cn.Shape) (k : Cn.Pos s → Cn.FreeM α) (r : Cn.Pos s) :
      Residual t (k r) → Residual t (.op s k)

/-- The residual relation on trees is transitive. -/
theorem Residual.trans {Cn : Container} {α : Type} {t u T : Cn.FreeM α}
    (h₁ : Residual t u) (h₂ : Residual u T) : Residual t T := by
  induction h₂ with
  | refl => exact h₁
  | step s k r _ ih => exact .step s k r ih

/-- A tree reached from the continuation `k r` is reached from the operation tree `.op s k`. -/
theorem Residual.of_op {Cn : Container} {α : Type} {t : Cn.FreeM α} {s : Cn.Shape}
    {k : Cn.Pos s → Cn.FreeM α} (r : Cn.Pos s) (h : Residual t (k r)) :
    Residual t (.op s k) :=
  .step s k r h

/-- An operation occurring in a residual occurs in the tree. -/
theorem Occurs.of_residual {Cn : Container} {α : Type} {e : Cn.Shape} {t T : Cn.FreeM α}
    (h : Residual t T) (he : Occurs e t) : Occurs e T := by
  induction h with
  | refl => exact he
  | step s k r _ ih => exact .there s k r ih

/-! ### Outputs -/

/-- Outputs of a choreography run under corruption. -/
inductive COut (LL : LocalLang) (H K C : Type) where
  /-- Output `v` to the honest host `h`. -/
  | out (h : H) (v : LL.Val)
  /-- Output `v` to the corrupt host `h`, delivered to the adversary. -/
  | toAdv (h : H) (v : LL.Val)
  /-- The event `e` (a binding or a selection), which reaches the adversary. -/
  | leak (e : CEvent LL H K C)

variable {LL : LocalLang} {H K C : Type}

/-- The output record `(h, v)` of an output to the honest host `h`, if the output is one. -/
def COut.host? : COut LL H K C → Option (H × LL.Val)
  | .out h v => some (h, v)
  | _ => none

/-- The kind of a binding event: a binding at the party that computes it (`assignAt`), or the
reception of a message (`commAt`). -/
inductive BindKind where
  /-- A binding at the party that computes it. -/
  | bind
  /-- The reception of a message at the receiving party. -/
  | recv

/-- The binding events of a kind that the override set reaches: receptions of messages. -/
def BindKind.overridable : BindKind → Bool
  | .bind => false
  | .recv => true

/-- The adversary supplies the value of a binding event of kind `k` binding `x : l`, computed
at or sent by party `p`, under the party corruption `w`, the labels `untr` whose values it may
override and the override set `ov`: `p` is a party it controls, or the event is the reception
of a message, `x` is in `ov` and `untr l` holds. The override set reaches receptions only, so
an override of a message leaves the sender's binding of `x` to its computed value. -/
def PartyCorruption.setsAt (w : PartyCorruption H K) (untr : Label H → Bool)
    (ov : Var → Bool) (k : BindKind) (p : Party H K) (x : Var) (l : Label H) : Bool :=
  w.chooses p || (k.overridable && ov x && untr l)

/-- The adversary supplies the value of a binding event (`PartyCorruption.setsAt` of its
kind, its computing or sending party, its variable and its label). -/
def CEvent.advSetsB (w : PartyCorruption H K) (untr : Label H → Bool) (ov : Var → Bool) :
    CEvent LL H K C → Bool
  | .assignAt p x l _ => w.setsAt untr ov .bind p x l
  | .commAt p _ x l _ _ => w.setsAt untr ov .recv p x l
  | _ => false

/-- Under `Authorized`, a label whose value the adversary supplies, the overridable labels
being the untrusted ones, is untrusted. -/
theorem authorized_setsAt_untrusted [DecidableEq H] {P : PartyLabeling H K}
    {s : CStmt LL H K C} (hA : Authorized P s) (A : Attack H) {p : Party H K} {l : Label H}
    (hb : (p, l) ∈ s.bindings) {ov : Var → Bool} {k : BindKind} {x : Var}
    (hp : (PartyCorruption.ofAttack P A).setsAt (Label.isUntrustedB A) ov k p x l = true) :
    Label.isUntrusted A l := by
  rcases Bool.or_eq_true_iff.1 hp with h | h
  · exact authorized_choose_untrusted hA A hb h
  · exact (Label.isUntrustedB_iff A l).1 (Bool.and_eq_true_iff.1 h).2

/-- Under `Authorized`, a binding event of the denotation whose value the adversary supplies,
the overridable labels being the untrusted ones, has an untrusted label. -/
theorem authorized_event_sets_untrusted [DecidableEq H] {P : PartyLabeling H K}
    {s : CStmt LL H K C} (hA : Authorized P s) (A : Attack H) (ρ : Env LL)
    {e : CEvent LL H K C} (he : Occurs e (s.denote ρ)) {ov : Var → Bool}
    (hc : e.advSetsB (PartyCorruption.ofAttack P A) (Label.isUntrustedB A) ov = true) :
    ∀ b ∈ e.holders.take 1, Label.isUntrusted A b.2 := by
  intro b hb
  have hbs := s.holders_of_occurs ρ e he b (List.mem_of_mem_take hb)
  cases e <;> simp only [CEvent.holders, CEvent.advSetsB, List.take, List.mem_cons,
    List.not_mem_nil, or_false] at hb hc <;> subst hb <;>
    exact authorized_setsAt_untrusted hA A hbs hc

section Corrupt

variable (w : PartyCorruption H K) (corrupt malicious : H → Bool) (untr : Label H → Bool)
  (ov : Var → Bool)

/-- The leak of an event: one `leak` output when the event reaches the adversary
(`CEvent.leaksB`). -/
def choreoLeakOf (e : CEvent LL H K C) : List (COut LL H K C) :=
  if e.leaksB w then [.leak e] else []

/-- The output of `v` to host `h`: to the adversary when `h` is corrupt. -/
def choreoOutOf (h : H) (v : LL.Val) : COut LL H K C :=
  if corrupt h then .toAdv h v else .out h v

/-- Run a choreography tree to its next blocking event (an input, a binding event whose value
the adversary supplies under the override set `ov`, the end, or `stuck`), answering every
other binding event with its computed value, passing every selection, and collecting the
outputs and the leaks, in order. -/
def choreoAdvance : CTree LL H K C Unit → CTree LL H K C Unit × List (COut LL H K C)
  | .ret u => (.ret u, [])
  | .op (CEvent.input h) k => (.op (CEvent.input h) k, [])
  | .op (CEvent.output h v) k =>
      let r := choreoAdvance (k ())
      (r.1, choreoOutOf corrupt h v :: r.2)
  | .op (CEvent.assignAt p x l v) k =>
      if w.setsAt untr ov .bind p x l then
        (.op (CEvent.assignAt p x l v) k, choreoLeakOf w (CEvent.assignAt p x l v))
      else
        let r := choreoAdvance (k v)
        (r.1, choreoLeakOf w (CEvent.assignAt p x l v) ++ r.2)
  | .op (CEvent.commAt p q x l c v) k =>
      if w.setsAt untr ov .recv p x l then
        (.op (CEvent.commAt p q x l c v) k, choreoLeakOf w (CEvent.commAt p q x l c v))
      else
        let r := choreoAdvance (k v)
        (r.1, choreoLeakOf w (CEvent.commAt p q x l c v) ++ r.2)
  | .op (CEvent.select p x b) k =>
      let r := choreoAdvance (k ())
      (r.1, choreoLeakOf w (CEvent.select p x b) ++ r.2)
  | .op CEvent.stuck k => (.op CEvent.stuck k, [])

/-- Answer the blocking event of a choreography tree with an input event: an honest input of a
host that is not malicious, an adversarial input of a malicious host, or an adversarial value
for a pending binding event whose value the adversary supplies under the override set `ov`
(computed at, or sent by, a party it controls, or the reception of an overridden variable of
untrusted label). -/
def choreoAnswer [DecidableEq H] :
    CTree LL H K C Unit → IEvent LL H → Option (CTree LL H K C Unit)
  | .op (CEvent.input h) k, .inl (h', v) =>
      if h = h' ∧ malicious h = false then some (k v) else none
  | .op (CEvent.input h) k, .inr (.advInput h' v) =>
      if h = h' ∧ malicious h = true then some (k v) else none
  | .op (CEvent.assignAt p x l _) k, .inr (.advValue v) =>
      if w.setsAt untr ov .bind p x l then some (k v) else none
  | .op (CEvent.commAt p _ x l _ _) k, .inr (.advValue v) =>
      if w.setsAt untr ov .recv p x l then some (k v) else none
  | _, _ => none

end Corrupt

/-- The state of a choreography run: the event tree of the remaining choreography, whether it
has been advanced to a blocking event, and the current override set (the variables whose
received values the adversary supplies where their label is untrusted). -/
structure CState (LL : LocalLang) (H K C : Type) where
  /-- The remaining choreography. -/
  tree : CTree LL H K C Unit
  /-- Whether `tree` has been advanced to a blocking event. -/
  started : Bool
  /-- The override set, declared by the last `activate`. -/
  ov : Var → Bool

section Sys

variable (w : PartyCorruption H K) (corrupt malicious : H → Bool) (untr : Label H → Bool)
  [DecidableEq H]

/-- One activation of a choreography run: take the override set of the event
(`overrideOf`), advance the tree to a blocking event (once, at the first activation); if the
event answers it, answer it and advance again; otherwise keep the advanced tree. The outputs
are concatenated. -/
def choreoStep (st : CState LL H K C) (e : IEvent LL H) :
    CState LL H K C × List (COut LL H K C) :=
  let ov := overrideOf e st.ov
  let r₁ := if st.started then (st.tree, []) else choreoAdvance w corrupt untr ov st.tree
  match choreoAnswer w malicious untr ov r₁.1 e with
  | some t => let r₂ := choreoAdvance w corrupt untr ov t; (⟨r₂.1, true, ov⟩, r₁.2 ++ r₂.2)
  | none => (⟨r₁.1, true, ov⟩, r₁.2)

/-- The pure fold of `choreoStep` over a list of events: the final state and all outputs. -/
def choreoRun (st : CState LL H K C) : List (IEvent LL H) → CState LL H K C × List (COut LL H K C)
  | [] => (st, [])
  | e :: es =>
      let r₁ := choreoStep w corrupt malicious untr st e
      let r₂ := choreoRun r₁.1 es
      (r₂.1, r₁.2 ++ r₂.2)

end Sys

/-! ### Residuals of a run -/

section Residuals

variable (w : PartyCorruption H K) (corrupt malicious : H → Bool) (untr : Label H → Bool)
  (ov : Var → Bool)

/-- The tree obtained by advancing a choreography tree is a residual of it. -/
theorem choreoAdvance_residual (t : CTree LL H K C Unit) :
    Residual (choreoAdvance w corrupt untr ov t).1 t := by
  induction t with
  | ret u => exact .refl _
  | op e k ih =>
    cases e with
    | input h => exact .refl _
    | output h v =>
      simp only [choreoAdvance]
      exact .of_op () (ih ())
    | assignAt p x l v =>
      cases hp : w.setsAt untr ov .bind p x l
      · simp only [choreoAdvance, hp, Bool.false_eq_true, ite_false]
        exact .of_op v (ih v)
      · simp only [choreoAdvance, hp, ite_true]
        exact .refl _
    | commAt p q x l c v =>
      cases hp : w.setsAt untr ov .recv p x l
      · simp only [choreoAdvance, hp, Bool.false_eq_true, ite_false]
        exact .of_op v (ih v)
      · simp only [choreoAdvance, hp, ite_true]
        exact .refl _
    | select p x b =>
      simp only [choreoAdvance]
      exact .of_op () (ih ())
    | stuck => exact .refl _

/-- The tree obtained by answering the blocking event of a choreography tree is a residual of it. -/
theorem choreoAnswer_residual [DecidableEq H] {t t' : CTree LL H K C Unit} {e : IEvent LL H}
    (h : choreoAnswer w malicious untr ov t e = some t') : Residual t' t := by
  rcases t with _ | ⟨s, k⟩
  · simp [choreoAnswer] at h
  · cases s <;> rcases e with ⟨h', v⟩ | (⟨h', v⟩ | v | _) <;>
      simp only [choreoAnswer, reduceCtorEq] at h <;> split at h <;>
      first
        | (cases h; exact .of_op _ (.refl _))
        | simp at h

/-- The tree of the state after one activation is a residual of the tree before it. -/
theorem choreoStep_residual [DecidableEq H] (st : CState LL H K C) (e : IEvent LL H) :
    Residual (choreoStep w corrupt malicious untr st e).1.tree st.tree := by
  have h₁ : Residual (if st.started then (st.tree, ([] : List (COut LL H K C)))
      else choreoAdvance w corrupt untr (overrideOf e st.ov) st.tree).1 st.tree := by
    split
    · exact .refl _
    · exact choreoAdvance_residual w corrupt untr _ _
  simp only [choreoStep]
  split
  · next t ht =>
    exact (choreoAdvance_residual w corrupt untr _ t).trans
      ((choreoAnswer_residual w malicious untr _ ht).trans h₁)
  · exact h₁

/-- The state after a run is a residual of the state the run starts from. -/
theorem choreoRun_residual [DecidableEq H] (es : List (IEvent LL H)) :
    ∀ (st : CState LL H K C),
      Residual (choreoRun w corrupt malicious untr st es).1.tree st.tree := by
  induction es with
  | nil => intro st; exact .refl _
  | cons e es ih =>
    intro st
    exact (ih _).trans (choreoStep_residual w corrupt malicious untr st e)

end Residuals

/-! ### Containment -/

section Containment

variable (w : PartyCorruption H K) (corrupt malicious : H → Bool) (untr : Label H → Bool)
  (ov : Var → Bool)

/-- The outputs an activation on the tree `t` may emit: a host output only to an honest host,
an adversary output only to a corrupt host, and a leak only of a binding event of `t` that a
party holding it leaks. -/
def COut.Emitted (t : CTree LL H K C Unit) : COut LL H K C → Prop
  | .out h _ => corrupt h = false
  | .toAdv h _ => corrupt h = true
  | .leak e => Occurs e t ∧ e.leaksB w = true

/-- An output that may be emitted on a residual tree may also be emitted on the tree it is
reached from. -/
theorem COut.Emitted.mono {t T : CTree LL H K C Unit} (hr : Residual t T) {o : COut LL H K C}
    (h : o.Emitted w corrupt t) : o.Emitted w corrupt T := by
  cases o with
  | out h' v => exact h
  | toAdv h' v => exact h
  | leak e => exact ⟨Occurs.of_residual hr h.1, h.2⟩

/-- Every leak of an event may be emitted on the operation tree of that event. -/
theorem choreoLeakOf_emitted (e : CEvent LL H K C)
    (k : (cEventContainer LL H K C).Pos e → CTree LL H K C Unit) :
    ∀ o ∈ (choreoLeakOf w e : List (COut LL H K C)), o.Emitted w corrupt (.op e k) := by
  intro o ho
  unfold choreoLeakOf at ho
  split at ho
  · next hl =>
    rw [List.mem_singleton] at ho
    subst ho
    exact ⟨.here k, hl⟩
  · simp at ho

/-- The output of a value to a host may be emitted on every tree. -/
theorem choreoOutOf_emitted (t : CTree LL H K C Unit) (h : H) (v : LL.Val) :
    (choreoOutOf corrupt h v : COut LL H K C).Emitted w corrupt t := by
  grind only [choreoOutOf, COut.Emitted]

/-- Every output of advancing a tree may be emitted on that tree. -/
theorem choreoAdvance_emitted (t : CTree LL H K C Unit) :
    ∀ o ∈ (choreoAdvance w corrupt untr ov t).2, o.Emitted w corrupt t := by
  induction t with
  | ret u => simp [choreoAdvance]
  | op e k ih =>
    cases e with
    | input h => simp [choreoAdvance]
    | output h v =>
      intro o ho
      simp only [choreoAdvance, List.mem_cons] at ho
      rcases ho with rfl | ho
      · exact choreoOutOf_emitted w corrupt _ h v
      · exact (ih () o ho).mono w corrupt (.of_op (k := k) () (.refl _))
    | assignAt p x l v =>
      intro o ho
      cases hp : w.setsAt untr ov .bind p x l
      · simp only [choreoAdvance, hp, Bool.false_eq_true, ite_false, List.mem_append] at ho
        rcases ho with ho | ho
        · exact choreoLeakOf_emitted w corrupt _ k o ho
        · exact (ih v o ho).mono w corrupt (.of_op (k := k) v (.refl _))
      · simp only [choreoAdvance, hp, ite_true] at ho
        exact choreoLeakOf_emitted w corrupt _ k o ho
    | commAt p q x l c v =>
      intro o ho
      cases hp : w.setsAt untr ov .recv p x l
      · simp only [choreoAdvance, hp, Bool.false_eq_true, ite_false, List.mem_append] at ho
        rcases ho with ho | ho
        · exact choreoLeakOf_emitted w corrupt _ k o ho
        · exact (ih v o ho).mono w corrupt (.of_op (k := k) v (.refl _))
      · simp only [choreoAdvance, hp, ite_true] at ho
        exact choreoLeakOf_emitted w corrupt _ k o ho
    | select p x b =>
      intro o ho
      simp only [choreoAdvance, List.mem_append] at ho
      rcases ho with ho | ho
      · exact choreoLeakOf_emitted w corrupt _ k o ho
      · exact (ih () o ho).mono w corrupt (.of_op (k := k) () (.refl _))
    | stuck => simp [choreoAdvance]

/-- Every output of one activation may be emitted on the tree of the state before it. -/
theorem choreoStep_emitted [DecidableEq H] (st : CState LL H K C) (e : IEvent LL H) :
    ∀ o ∈ (choreoStep w corrupt malicious untr st e).2, o.Emitted w corrupt st.tree := by
  have h₀ : Residual (if st.started then (st.tree, ([] : List (COut LL H K C)))
      else choreoAdvance w corrupt untr (overrideOf e st.ov) st.tree).1 st.tree := by
    split
    · exact .refl _
    · exact choreoAdvance_residual w corrupt untr _ _
  have h₁ : ∀ o ∈ (if st.started then (st.tree, ([] : List (COut LL H K C)))
      else choreoAdvance w corrupt untr (overrideOf e st.ov) st.tree).2,
        o.Emitted w corrupt st.tree := by
    split
    · simp
    · exact choreoAdvance_emitted w corrupt untr _ _
  intro o ho
  simp only [choreoStep] at ho
  split at ho
  · next t ht =>
    rcases List.mem_append.mp ho with ho | ho
    · exact h₁ o ho
    · exact (choreoAdvance_emitted w corrupt untr _ t o ho).mono w corrupt
        ((choreoAnswer_residual w malicious untr _ ht).trans h₀)
  · exact h₁ o ho

/-- The outputs allowed under the attack `A`: a host output only to a host that is not corrupt,
an adversary output only to a corrupt host, a leak only of a binding event all of whose
holders carry a public label, or of a selection (whose guard is public under the paper's guard
rule). -/
def COut.AllowedA (A : Attack H) : COut LL H K C → Prop
  | .out h _ => h ∉ A.corrupt
  | .toAdv h _ => h ∈ A.corrupt
  | .leak e => (e.holders ≠ [] ∧ ∀ b ∈ e.holders, Label.isPublic A b.2) ∨
      ∃ p x b, e = CEvent.select p x b

/-- Under `Authorized`, every output of an activation of `choreoSys` on a residual of the
denotation is allowed under the attack: a leak only of a binding event whose holders all carry
a public label, or of a selection. -/
theorem choreoSys_leak_public [DecidableEq H] {P : PartyLabeling H K} {s : CStmt LL H K C}
    (hA : Authorized P s) (A : Attack H) (ρ : Env LL) (st : CState LL H K C)
    (hst : Residual st.tree (s.denote ρ)) (e : IEvent LL H) :
    ∀ o ∈ (choreoStep (PartyCorruption.ofAttack P A) (fun h => decide (h ∈ A.corrupt))
      (fun h => decide (h ∈ A.malicious)) (Label.isUntrustedB A) st e).2, o.AllowedA A := by
  intro o ho
  have hem := (choreoStep_emitted _ _ _ _ st e o ho).mono _ _ hst
  cases o with
  | out h v => simpa [COut.AllowedA, COut.Emitted] using hem
  | toAdv h v => simpa [COut.AllowedA, COut.Emitted] using hem
  | leak e' =>
    obtain ⟨hocc, hl⟩ := hem
    cases e' with
    | select p x b => exact Or.inr ⟨p, x, b, rfl⟩
    | assignAt p x l v =>
      exact Or.inl ⟨by simp [CEvent.holders], authorized_event_leak_public hA A ρ hocc hl⟩
    | commAt p q x l c v =>
      exact Or.inl ⟨by simp [CEvent.holders], authorized_event_leak_public hA A ρ hocc hl⟩
    | _ => simp [CEvent.leaksB] at hl

/-- Under `Authorized`, every output of a run of `choreoSys` from its initial state is allowed
under the attack. -/
theorem choreoRun_leak_public [DecidableEq H] {P : PartyLabeling H K} {s : CStmt LL H K C}
    (hA : Authorized P s) (A : Attack H) (ρ : Env LL) (es : List (IEvent LL H)) :
    ∀ o ∈ (choreoRun (PartyCorruption.ofAttack P A) (fun h => decide (h ∈ A.corrupt))
      (fun h => decide (h ∈ A.malicious)) (Label.isUntrustedB A)
        ⟨s.denote ρ, false, fun _ => false⟩ es).2, o.AllowedA A := by
  suffices H : ∀ st : CState LL H K C, Residual st.tree (s.denote ρ) →
      ∀ o ∈ (choreoRun (PartyCorruption.ofAttack P A) (fun h => decide (h ∈ A.corrupt))
        (fun h => decide (h ∈ A.malicious)) (Label.isUntrustedB A) st es).2,
          o.AllowedA A from H _ (.refl _)
  induction es with
  | nil => simp [choreoRun]
  | cons e es ih =>
    intro st hst o ho
    simp only [choreoRun, List.mem_append] at ho
    rcases ho with ho | ho
    · exact choreoSys_leak_public hA A ρ st hst e o ho
    · exact ih _ ((choreoStep_residual _ _ _ _ st e).trans hst) o ho

/-- Under `Authorized`, an adversarial input is accepted at a residual of the denotation, under
any override set `ov`, only as the value of a binding event of the denotation whose value the
adversary supplies under `ov` (computed at, or sent by, a party it controls, or receiving a
variable of `ov`) and whose label is untrusted under the attack, or as the input of a
malicious host. -/
theorem choreoSys_choose_untrusted [DecidableEq H] {P : PartyLabeling H K}
    {s : CStmt LL H K C} (hA : Authorized P s) (A : Attack H) (ρ : Env LL) (ov : Var → Bool)
    {t t' : CTree LL H K C Unit} (ht : Residual t (s.denote ρ)) {a : InA LL H}
    (h : choreoAnswer (PartyCorruption.ofAttack P A) (fun h => decide (h ∈ A.malicious))
      (Label.isUntrustedB A) ov t (.inr a) = some t') :
    (∃ (e : CEvent LL H K C) (k : (cEventContainer LL H K C).Pos e → CTree LL H K C Unit)
        (v : LL.Val), t = .op e k ∧ a = .advValue v ∧ Occurs e (s.denote ρ) ∧
        e.advSetsB (PartyCorruption.ofAttack P A) (Label.isUntrustedB A) ov = true ∧
        ∀ b ∈ e.holders.take 1, Label.isUntrusted A b.2) ∨
      (∃ (h' : H) (k : LL.Val → CTree LL H K C Unit) (v : LL.Val),
        t = .op (CEvent.input h') k ∧ a = .advInput h' v ∧ h' ∈ A.malicious) := by
  rcases t with _ | ⟨ev, k⟩
  · simp [choreoAnswer] at h
  · have hocc : Occurs ev (s.denote ρ) := Occurs.of_residual ht (.here k)
    cases ev <;> cases a <;> simp only [choreoAnswer, reduceCtorEq] at h <;> split at h <;>
      simp at h
    · rename_i h₁ v hm
      obtain ⟨rfl, hm⟩ := hm
      exact Or.inr ⟨_, k, v, rfl, rfl, by simpa using hm⟩
    · rename_i p x l v₀ v hc
      have hc' : CEvent.advSetsB (PartyCorruption.ofAttack P A) (Label.isUntrustedB A) ov
          (CEvent.assignAt (LL := LL) (C := C) p x l v₀) = true := hc
      exact Or.inl ⟨_, k, v, rfl, rfl, hocc, hc',
        authorized_event_sets_untrusted hA A ρ hocc hc'⟩
    · rename_i p q x l c v₀ v hc
      have hc' : CEvent.advSetsB (PartyCorruption.ofAttack P A) (Label.isUntrustedB A) ov
          (CEvent.commAt (LL := LL) p q x l c v₀) = true := hc
      exact Or.inl ⟨_, k, v, rfl, rfl, hocc, hc',
        authorized_event_sets_untrusted hA A ρ hocc hc'⟩

end Containment

/-! ### Honest runs -/

section Blocked

variable (w : PartyCorruption H K) (corrupt : H → Bool) (untr : Label H → Bool)
  (ov : Var → Bool)

/-- A choreography tree is blocked under the override set `ov` when its head is not an
output, not a selection and not a binding event answered with its computed value. -/
def CIsBlocked : CTree LL H K C Unit → Prop
  | .op (CEvent.output _ _) _ => False
  | .op (CEvent.assignAt p x l _) _ => w.setsAt untr ov .bind p x l = true
  | .op (CEvent.commAt p _ x l _ _) _ => w.setsAt untr ov .recv p x l = true
  | .op (CEvent.select _ _ _) _ => False
  | _ => True

/-- The tree obtained by advancing a choreography tree is blocked. -/
theorem choreoAdvance_isBlocked (t : CTree LL H K C Unit) :
    CIsBlocked w untr ov (choreoAdvance w corrupt untr ov t).1 := by
  fun_induction choreoAdvance <;> grind [= CIsBlocked, = choreoAdvance]

end Blocked

section Honest

variable (w : PartyCorruption H K) (corrupt malicious : H → Bool) (untr : Label H → Bool)
  (ov : Var → Bool)
  [DecidableEq H]

/-- With no corrupt host and no overridden binding, advancing a tree emits host outputs that
account for the difference between the honest runs, and input schedules, before and after. -/
theorem choreoAdvance_honest (hc : ∀ h, corrupt h = false)
    (hch : ∀ k p x l, w.setsAt untr ov k p x l = false)
    (t : CTree LL H K C Unit) :
    ∃ os : List (H × LL.Val), (choreoAdvance w corrupt untr ov t).2.filterMap COut.host? = os ∧
      (∀ q outs₀, runHonestM (CTree.forget t) (q, outs₀) =
        runHonestM (CTree.forget (choreoAdvance w corrupt untr ov t).1) (q, outs₀ ++ os)) ∧
      ∀ q, inputSchedule (CTree.forget t) q =
        inputSchedule (CTree.forget (choreoAdvance w corrupt untr ov t).1) q := by
  have hlk : ∀ e : CEvent LL H K C,
      (choreoLeakOf w e : List (COut LL H K C)).filterMap COut.host? = [] := by
    intro e
    unfold choreoLeakOf
    split <;> simp [COut.host?]
  induction t with
  | ret u => exact ⟨[], by simp [choreoAdvance], fun q o => by simp [choreoAdvance],
      fun q => by simp [choreoAdvance]⟩
  | op e k ih =>
    cases e with
    | input h => exact ⟨[], by simp [choreoAdvance], fun q o => by simp [choreoAdvance],
        fun q => by simp [choreoAdvance]⟩
    | output h v =>
      obtain ⟨os, h₁, h₂, h₃⟩ := ih ()
      refine ⟨(h, v) :: os, ?_, ?_, ?_⟩
      · simp [choreoAdvance, choreoOutOf, hc, h₁, COut.host?]
      · intro q outs₀
        simp only [choreoAdvance]
        rw [show runHonestM (CTree.forget (.op (CEvent.output h v) k))
            (q, outs₀) = runHonestM (CTree.forget (k ()))
              (q, outs₀ ++ [(h, v)]) from rfl, h₂]
        simp
      · intro q
        simp only [choreoAdvance]
        rw [← h₃]
        rfl
    | assignAt p x l v =>
      obtain ⟨os, h₁, h₂, h₃⟩ := ih v
      refine ⟨os, ?_, ?_, ?_⟩
      · simp [choreoAdvance, hch, List.filterMap_append, hlk, h₁]
      · intro q outs₀
        simp only [choreoAdvance, hch, Bool.false_eq_true, ite_false]
        rw [← h₂]
        rfl
      · intro q
        simp only [choreoAdvance, hch, Bool.false_eq_true, ite_false]
        rw [← h₃]
        rfl
    | commAt p p' x l c v =>
      obtain ⟨os, h₁, h₂, h₃⟩ := ih v
      refine ⟨os, ?_, ?_, ?_⟩
      · simp [choreoAdvance, hch, List.filterMap_append, hlk, h₁]
      · intro q outs₀
        simp only [choreoAdvance, hch, Bool.false_eq_true, ite_false]
        rw [← h₂]
        rfl
      · intro q
        simp only [choreoAdvance, hch, Bool.false_eq_true, ite_false]
        rw [← h₃]
        rfl
    | select p x b =>
      obtain ⟨os, h₁, h₂, h₃⟩ := ih ()
      refine ⟨os, ?_, ?_, ?_⟩
      · simp [choreoAdvance, List.filterMap_append, hlk, h₁]
      · intro q outs₀
        simp only [choreoAdvance]
        rw [← h₂]
        rfl
      · intro q
        simp only [choreoAdvance]
        rw [← h₃]
        rfl
    | stuck => exact ⟨[], by simp [choreoAdvance], fun q o => by simp [choreoAdvance],
        fun q => by simp [choreoAdvance]⟩

/-- An activation event does not answer the blocking event of a choreography tree. -/
theorem choreoAnswer_activate (t : CTree LL H K C Unit) (o : CostedOv) :
    choreoAnswer w malicious untr ov t (.inr (.activate o)) = none := by
  grind only [choreoAnswer]

/-- With no corrupt host and no overridden binding, a run on the input schedule of a blocked tree
emits the outputs of its honest run. -/
theorem choreoRun_blocked_honest (hc : ∀ h, corrupt h = false)
    (hmc : ∀ h, malicious h = true → corrupt h = true)
    (hch : ∀ k p x l, w.setsAt untr ov k p x l = false) (es : List (H × LL.Val)) :
    ∀ (t : CTree LL H K C Unit) (q : H → List LL.Val) (outs₀ : List (H × LL.Val))
      (σ' : HState LL H), CIsBlocked w untr ov t →
      es = inputSchedule (CTree.forget t) q →
      runHonestM (CTree.forget t) (q, outs₀) = some ((), σ') →
      outs₀ ++ (choreoRun w corrupt malicious untr ⟨t, true, ov⟩
        (es.map Sum.inl)).2.filterMap COut.host? = σ'.2 := by
  induction es with
  | nil =>
    intro t q outs₀ σ' hb hes hrun
    rcases t with _ | ⟨e, k⟩
    · simp only [CTree.forget, runHonestM, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨-, rfl⟩ := hrun
      simp [choreoRun]
    · cases e with
      | input h =>
        cases hq : q h with
        | nil =>
          simp [CTree.forget, runHonestM, HState.pop, hq] at hrun
        | cons v vs =>
          simp [CTree.forget, inputSchedule, hq] at hes
      | output h v => exact hb.elim
      | assignAt p x l v => simp [CIsBlocked, hch] at hb
      | commAt p p' x l c v => simp [CIsBlocked, hch] at hb
      | select p x b => exact hb.elim
      | stuck =>
        simp [CTree.forget, runHonestM] at hrun
  | cons e es ih =>
    intro t q outs₀ σ' hb hes hrun
    rcases t with _ | ⟨ev, k⟩
    · simp [CTree.forget, inputSchedule] at hes
    · cases ev with
      | input h =>
        cases hq : q h with
        | nil =>
          simp [CTree.forget, inputSchedule, hq] at hes
        | cons v vs =>
          simp only [CTree.forget, inputSchedule, hq, List.cons.injEq] at hes
          obtain ⟨rfl, hes⟩ := hes
          have hm : malicious h = false := by
            cases hmh : malicious h
            · rfl
            · simpa [hc] using hmc h hmh
          obtain ⟨os, h₁, h₂, h₃⟩ := choreoAdvance_honest w corrupt untr ov hc hch (k v)
          have hrun' : runHonestM (CTree.forget (choreoAdvance w corrupt untr ov (k v)).1)
              (Function.update q h vs, outs₀ ++ os) = some ((), σ') := by
            rw [← h₂]
            simpa [CTree.forget, runHonestM, HState.pop, hq] using hrun
          have := ih (choreoAdvance w corrupt untr ov (k v)).1 (Function.update q h vs)
            (outs₀ ++ os) σ' (choreoAdvance_isBlocked w corrupt untr ov _) (hes.trans (h₃ _))
            hrun'
          simp only [choreoRun, choreoStep, overrideOf, choreoAnswer, hm, and_self, ite_true,
            List.nil_append, List.map_cons, List.filterMap_append, h₁]
          grind
      | output h v => exact hb.elim
      | assignAt p x l v => simp [CIsBlocked, hch] at hb
      | commAt p p' x l c v => simp [CIsBlocked, hch] at hb
      | select p x b => exact hb.elim
      | stuck =>
        simp [CTree.forget, inputSchedule] at hes

/-- With no corrupt host, a choreography run fed one activation declaring an override set `ov`,
read at the costs `ovCost`, under which the adversary supplies no value, and then the honest
inputs of the erased program in program order, emits, as outputs to hosts, exactly the outputs of
the honest run. -/
theorem choreoRun_noCorruption_eq_runHonest (hc : ∀ h, corrupt h = false)
    (hmc : ∀ h, malicious h = true → corrupt h = true)
    (hch : ∀ k p x l, w.setsAt untr ov k p x l = false) (s : CStmt LL H K C) (ρ : Env LL)
    (q : H → List LL.Val) (σ' : HState LL H) (hrun : s.runHonest ρ (q, []) = some σ')
    (ov₀ : Var → Bool) (ovCost : Var → Nat)
    (ovPrice : Nat) (hovPrice : ∀ x, ovCost x ≤ ovPrice) :
    (choreoRun w corrupt malicious untr ⟨s.denote ρ, false, ov₀⟩
      (.inr (.activate ⟨ov, ovCost, ovPrice, hovPrice⟩) ::
        (inputSchedule (s.erase.denote ρ) q).map Sum.inl)).2.filterMap COut.host? = σ'.2 := by
  rw [← CStmt.denote_forget]
  have hrun' : runHonestM (CTree.forget (s.denote ρ)) (q, []) = some ((), σ') := by
    unfold CStmt.runHonest at hrun
    cases hr : runHonestM (CTree.forget (s.denote ρ)) (q, []) with
    | none => simp [hr] at hrun
    | some p =>
      simp only [hr, Option.map_some, Option.some.injEq] at hrun
      subst hrun
      rfl
  obtain ⟨os, h₁, h₂, h₃⟩ := choreoAdvance_honest w corrupt untr ov hc hch (s.denote ρ)
  have := choreoRun_blocked_honest w corrupt malicious untr ov hc hmc hch
    (inputSchedule (CTree.forget (s.denote ρ)) q)
    (choreoAdvance w corrupt untr ov (s.denote ρ)).1 q os σ'
    (choreoAdvance_isBlocked w corrupt untr ov _) (h₃ q) (by simpa [h₂] using hrun')
  simp only [choreoRun, choreoStep, overrideOf, CostedOv.read_eq, Bool.false_eq_true, ite_false,
    choreoAnswer_activate, List.filterMap_append, h₁]
  grind

end Honest

/-- Under an attack with no corrupt host and no party whose label is untrusted, `choreoSys`
fed one activation with the empty override set and then the honest inputs of the erased
program emits, as outputs to hosts, exactly the outputs of `CStmt.runHonest`. -/
theorem choreoSys_noCorruption_eq_runHonest [DecidableEq H] (P : PartyLabeling H K)
    (A : Attack H) (hA : A.corrupt = ∅)
    (hun : ∀ p, ¬ Label.isUntrusted A (P.label p)) (s : CStmt LL H K C) (ρ : Env LL)
    (q : H → List LL.Val) (σ' : HState LL H) (hrun : s.runHonest ρ (q, []) = some σ') :
    (choreoRun (PartyCorruption.ofAttack P A) (fun h => decide (h ∈ A.corrupt))
      (fun h => decide (h ∈ A.malicious)) (Label.isUntrustedB A)
      ⟨s.denote ρ, false, fun _ => false⟩
        (.inr (.activate ⟨fun _ => false, fun _ => 0, 0, fun _ => le_rfl⟩) ::
        (inputSchedule (s.erase.denote ρ) q).map Sum.inl)).2.filterMap COut.host? = σ'.2 := by
  refine choreoRun_noCorruption_eq_runHonest _ _ _ _ (fun _ => false) (fun h => by simp [hA])
    (fun h hm => by simpa using A.malicious_sub (by simpa using hm)) (fun k p x l => ?_)
    s ρ q σ' hrun _ (fun _ => 0) 0 (fun _ => le_rfl)
  have : (PartyCorruption.ofAttack P A).chooses p = false :=
    Bool.eq_false_iff.2 fun h => hun p ((Label.isUntrustedB_iff A _).1 h)
  simp [PartyCorruption.setsAt, this]

end CatCrypt.SecureSynthesis
