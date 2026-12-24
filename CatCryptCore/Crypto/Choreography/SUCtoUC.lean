/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.SUCNetwork
public import CatCryptCore.Crypto.UCSimulator

/-!
# SUC emulation implies UC emulation

The theorem of Canetti, Cohen and Lindell that security in the simple model (SUC) implies
security in the UC model, over the transparent systems of `UCTransparent` and the network of
`SUCNetwork`.

In the UC execution there is no router. A party sends a message by an instance of the
authenticated-channel functionality, which shows the adversary the public part of the message
and delivers the message when the adversary asks for it. The instances are named by session
identifiers. The UC network is therefore the network `sucSys` at the buffer of sessions
(`Buffer.sess`): a list of instances in the order of their creation, the session identifier of
an instance is its position, and a delivered instance stays in the list, empty.

A route between two buffers (`Buffer.Route`) is a stateful translation of addresses: a public
table computed from the public parts of the messages handed to the first buffer, and the
address of the second buffer at which the message of an address of the first is held. The
route from the buffer of sessions to the multiset buffer of the SUC router
(`Buffer.sessRoute`) keeps the class of every live session and sends a session identifier to
its class and the number of earlier live sessions of the class.

The UC adversary becomes an SUC adversary by absorbing the route (`absorb`): a one-call hybrid
that translates each delivery and updates its table from the headers it observes. The network
at the first buffer is the hybrid running with the network at the second buffer
(`absorb_stepMap`), the hybrid is opaque for the public view of the network
(`absorb_opaque`), and SUC emulation of the networks at the second buffer gives emulation of
the network at the first buffer behind the composite of the hybrid and the SUC simulator, with
the SUC bound at the environment that runs the hybrid (`SUCEmulates.toUC`).

## Main definitions

* `Buffer.sess`: the buffer of the sessions of the channel functionality.
* `Buffer.Route`, `Buffer.sessRoute`: stateful translations of addresses.
* `absorb`, `absorbSim`: the hybrid that absorbs a route, and its simulator.

## Main results

* `step_route`: a step of the network at the source of a route is the translated step of the
  network at its target, over every monad.
* `absorb_stepMap`, `absorb_opaque`: the step map and the opacity of the absorbing hybrid.
* `SUCEmulates.toUC`, `suc_implies_uc`: SUC emulation implies UC emulation.

## References

* R. Canetti, A. Cohen, Y. Lindell, *A Simpler Variant of Universally Composable Security for
  Standard Multiparty Computation*, CRYPTO 2015 (IACR ePrint 2014/553), the section "SUC
  security implies UC security".
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.SUC

open CatCrypt.Core CatCrypt.Crypto CatCrypt.Crypto.Elgot
open CatCrypt.Crypto.Choreography.Instr CatCrypt.Crypto.Choreography.Instr.Conc

/-! ## Routes between buffers -/

namespace Buffer

/-- **The buffer of sessions** of the channel functionality of the UC execution: the instances
in the order of their creation. The address of a message is its session identifier, the
position of its instance, and a delivered instance stays in the list without a message. -/
def sess (M : Type) : Buffer M where
  B := List (Option M)
  K := ℕ
  empty := []
  insert m l := l ++ [some m]
  held l k := l[k]?.join
  remove k l := l.set k none

/-- A route from the buffer `b₁` to the buffer `b₂` of messages with the public headers `hdr`:
a map of states, a table computed from the public parts of the inserted messages, and a
translation of addresses by the table that commutes with the operations. -/
structure Route {P Msg Hdr : Type} (b₁ b₂ : Buffer (P × P × Msg)) (hdr : Msg → Hdr) :
    Type 1 where
  /-- The tables. -/
  κ : Type
  /-- The table of a state of the first buffer. -/
  key : b₁.B → κ
  /-- The map of states. -/
  st : b₁.B → b₂.B
  /-- The translation of addresses. -/
  adr : κ → b₁.K → b₂.K
  /-- The table after the insertion of a message with the given public part. -/
  ins : P × P × Hdr → κ → κ
  /-- The table after the removal of the message at an address. -/
  rem : b₁.K → κ → κ
  /-- The empty buffer is preserved. -/
  empty : st b₁.empty = b₂.empty
  /-- Insertion is preserved. -/
  insert_st : ∀ s r m b, st (b₁.insert (s, r, m) b) = b₂.insert (s, r, m) (st b)
  /-- The table after an insertion depends on the public part of the message. -/
  insert_key : ∀ s r m b, key (b₁.insert (s, r, m) b) = ins (s, r, hdr m) (key b)
  /-- The message held at an address is the message held at its translation. -/
  held : ∀ b k, b₂.held (st b) (adr (key b) k) = b₁.held b k
  /-- The removal of a held message is preserved. -/
  remove_st : ∀ b k x, b₁.held b k = some x →
    st (b₁.remove k b) = b₂.remove (adr (key b) k) (st b)
  /-- The table after the removal of a held message. -/
  remove_key : ∀ b k x, b₁.held b k = some x → key (b₁.remove k b) = rem k (key b)
  /-- The removal at an address that holds no message leaves the table unchanged. -/
  rem_none : ∀ b k, b₁.held b k = none → rem k (key b) = key b

end Buffer

/-! ## The route from the sessions of the channel functionality to the router -/

namespace Buffer

variable {M C : Type} [DecidableEq C]

/-- The message held by a session when it has the class `k`. -/
def sessSel (c : M → C) (k : C) (o : Option M) : Option M :=
  o.filter fun x => decide (c x = k)

/-- The held messages of the class `k` among the sessions `l`, in the order of creation. -/
def sessLive (c : M → C) (l : List (Option M)) (k : C) : List M :=
  l.filterMap (sessSel c k)

/-- The address in the multiset buffer of the session `a`, computed from the classes of the
held messages of the sessions: its class and the number of earlier sessions of the class that
hold a message. A session that holds no message goes to an address of the default class past
every held message. -/
def sessAdr [Inhabited C] (κ : List (Option C)) (a : ℕ) : C × ℕ :=
  match κ[a]?.join with
  | some k => (k, (κ.take a).count (some k))
  | none => (default, κ.length)

/-- The number of sessions of the class `k` that hold a message is the number of held messages
of the class. -/
theorem count_map_sessLive (c : M → C) (k : C) (l : List (Option M)) :
    (l.map (Option.map c)).count (some k) = (sessLive c l k).length := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    cases o <;> grind [sessLive, sessSel, Option.filter]

/-- A list splits at a position that holds an element. -/
theorem eq_take_cons_drop_of_getElem? {α : Type} {l : List α} {a : ℕ} {o : α}
    (h : l[a]? = some o) : l = l.take a ++ o :: l.drop (a + 1) := by
  obtain ⟨ha, rfl⟩ := List.getElem?_eq_some_iff.1 h
  conv_lhs => rw [← List.take_append_drop a l, List.drop_eq_getElem_cons ha]

/-- The held messages of a class split at a session that holds a message. -/
theorem sessLive_eq_of_getElem? (c : M → C) {l : List (Option M)} {a : ℕ} {x : M}
    (h : l[a]? = some (some x)) (k : C) :
    sessLive c l k = sessLive c (l.take a) k ++ (if c x = k then [x] else []) ++
      sessLive c (l.drop (a + 1)) k := by
  conv_lhs => rw [eq_take_cons_drop_of_getElem? h]
  by_cases hk : c x = k <;> simp [sessLive, sessSel, Option.filter, hk]

/-- The held messages of a class after the delivery of a session that holds a message. -/
theorem sessLive_set_of_getElem? (c : M → C) {l : List (Option M)} {a : ℕ} {x : M}
    (h : l[a]? = some (some x)) (k : C) :
    sessLive c (l.set a none) k = sessLive c (l.take a) k ++ sessLive c (l.drop (a + 1)) k := by
  obtain ⟨ha, -⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.set_eq_take_append_cons_drop]
  simp [ha, sessLive, List.filterMap_cons, sessSel]

/-- The held message at the address of a session is the message held by the session. -/
theorem sessLive_getElem?_sessAdr [Inhabited C] (c : M → C) (l : List (Option M)) (a : ℕ) :
    (sessLive c l (sessAdr (l.map (Option.map c)) a).1)[(sessAdr (l.map (Option.map c)) a).2]? =
      l[a]?.join := by
  have hl : ∀ k, (sessLive c l k).length ≤ l.length := fun k => List.length_filterMap_le _ _
  rcases h : l[a]? with _ | _ | x
  · have hk : (l.map (Option.map c))[a]? = none := by simp [h]
    simp [sessAdr, hk, hl]
  · have hk : (l.map (Option.map c))[a]? = some none := by simp [h]
    simp [sessAdr, hk, hl]
  · have hk : (l.map (Option.map c))[a]? = some (some (c x)) := by simp [h]
    simp only [sessAdr, hk, Option.join_some]
    rw [← List.map_take, count_map_sessLive, sessLive_eq_of_getElem? c h]
    simp

/-- The delivery of a session that holds a message removes the message at its address. -/
theorem sessLive_set_sessAdr [Inhabited C] (c : M → C) {l : List (Option M)} {a : ℕ} {x : M}
    (h : l[a]? = some (some x)) :
    sessLive c (l.set a none) =
      (bag c).remove (sessAdr (l.map (Option.map c)) a) (sessLive c l) := by
  have hk : (l.map (Option.map c))[a]? = some (some (c x)) := by simp [h]
  funext k
  simp only [bag, sessAdr, hk, Option.join_some, Function.update_apply]
  rw [← List.map_take, count_map_sessLive, sessLive_set_of_getElem? c h]
  split_ifs with hkx
  · subst hkx
    rw [sessLive_eq_of_getElem? c h]
    simp [List.eraseIdx_append_of_length_le]
  · rw [sessLive_eq_of_getElem? c h]
    simp [Ne.symm hkx]

omit [DecidableEq C] in
/-- The delivery of a session that holds no message leaves the classes unchanged. -/
theorem map_set_none_of_join_eq_none (c : M → C) {l : List (Option M)} {a : ℕ}
    (h : l[a]?.join = none) :
    (l.map (Option.map c)).set a none = l.map (Option.map c) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_set]
  grind

/-- **The route from the sessions to the router**: the class of a message is `cl` of its public
part, the table is the list of the classes of the held messages of the sessions, and a session
identifier goes to its class and the number of earlier sessions of the class that hold a
message. -/
def sessRoute [Inhabited C] {P Msg Hdr : Type} (hdr : Msg → Hdr) (cl : P × P × Hdr → C) :
    (sess (P × P × Msg)).Route (bag fun x => cl (x.1, x.2.1, hdr x.2.2)) hdr where
  κ := List (Option C)
  key l := l.map (Option.map fun x => cl (x.1, x.2.1, hdr x.2.2))
  st := sessLive fun x => cl (x.1, x.2.1, hdr x.2.2)
  adr := sessAdr
  ins x κ := κ ++ [some (cl x)]
  rem a κ := κ.set a none
  empty := rfl
  insert_st s r m (l : List (Option (P × P × Msg))) := by
    funext k
    simp only [sess, bag, sessLive, List.filterMap_append, Function.update_apply]
    by_cases hk : k = cl (s, r, hdr m)
    · subst hk
      simp only [↓reduceIte, List.append_cancel_left_eq]
      (unfold sessSel; grind)
    · simp [sessSel, Option.filter, hk, Ne.symm hk]
  insert_key s r m (l : List (Option (P × P × Msg))) := by
    simp [sess]
  held (l : List (Option (P × P × Msg))) a := sessLive_getElem?_sessAdr _ l a
  remove_st (l : List (Option (P × P × Msg))) a x h :=
    sessLive_set_sessAdr _ (Option.join_eq_some_iff.1 h)
  remove_key (l : List (Option (P × P × Msg))) a x _ := by
    simp [sess]
    grind [List.map_set]
  rem_none (l : List (Option (P × P × Msg))) a h := map_set_none_of_join_eq_none _ h

end Buffer

/-- The public part of an observation that a message reached the router. -/
def NObs.pubOf {P Msg Hdr Out : Type} : NObs P Msg Hdr Out → Option (P × P × Hdr)
  | .sent s r h => some (s, r, h)
  | _ => none

section Absorb

variable {T : Type → Type} [Monad T] {P Msg Hdr In Out : Type} [DecidableEq P]
  {b₁ b₂ : Buffer (P × P × Msg)} {hdr : Msg → Hdr}

namespace Buffer.Route

/-- The table after the observations `o`: the public parts of the messages that reached the
router are inserted in order. -/
def note (ρ : b₁.Route b₂ hdr) (o : List (NObs P Msg Hdr Out)) (k : ρ.κ) : ρ.κ :=
  (o.filterMap NObs.pubOf).foldl (fun k x => ρ.ins x k) k

/-- The translation of an event of the network at the first buffer, with the table after it: a
delivery is translated by the table and removes its address from the table. -/
def tr (ρ : b₁.Route b₂ hdr) (k : ρ.κ) : NEv P Msg In b₁.K → ρ.κ × NEv P Msg In b₂.K
  | .input p i => (k, .input p i)
  | .deliver a => (ρ.rem a k, .deliver (ρ.adr k a))
  | .inject s r m => (k, .inject s r m)

/-- The map of the states of the network along a route. -/
def mapSt {pty : P → Party T P Msg In Out} (ρ : b₁.Route b₂ hdr) (n : NSt pty b₁) :
    NSt pty b₂ :=
  ⟨n.st, ρ.st n.held⟩

omit [DecidableEq P] in
/-- The table depends on the observations directed to the adversary only. -/
theorem note_filter (ρ : b₁.Route b₂ hdr) (cor : P → Bool) (o : List (NObs P Msg Hdr Out))
    (k : ρ.κ) : ρ.note (o.filter (NObs.isAdv cor)) k = ρ.note o k := by
  have h : (o.filter (NObs.isAdv cor)).filterMap NObs.pubOf = o.filterMap NObs.pubOf := by
    induction o with
    | nil => rfl
    | cons x o ih => cases x <;> grind [NObs.pubOf, NObs.isAdv]
  simp only [note, h]

omit [DecidableEq P] in
/-- The public parts of the observations of an activation are those of its messages. -/
theorem filterMap_pubOf_activation (p : P) (l : List (P × Msg)) (outs : List Out) :
    (l.map (fun q : P × Msg => NObs.sent (Msg := Msg) (Out := Out) p q.1 (hdr q.2)) ++
        outs.map (NObs.out p)).filterMap NObs.pubOf =
      l.map (fun q => (p, q.1, hdr q.2)) := by
  induction l with
  | nil => induction outs <;> grind [NObs.pubOf]
  | cons q l ih => grind [NObs.pubOf]

omit [DecidableEq P] in
/-- A route commutes with the sending of a list of messages. -/
theorem st_sendAll (ρ : b₁.Route b₂ hdr) (p : P) (l : List (P × Msg)) (b : b₁.B) :
    ρ.st (sendAll b₁ p l b) = sendAll b₂ p l (ρ.st b) := by
  induction l generalizing b with
  | nil => rfl
  | cons q l ih =>
    simp only [sendAll, List.foldl_cons] at ih ⊢
    rw [ih, ρ.insert_st]

omit [DecidableEq P] in
/-- The table after the sending of a list of messages is the table after the observations of
the activation that sent them. -/
theorem key_sendAll (ρ : b₁.Route b₂ hdr) (p : P) (l : List (P × Msg)) (outs : List Out)
    (b : b₁.B) :
    ρ.key (sendAll b₁ p l b) =
      ρ.note (l.map (fun q => NObs.sent p q.1 (hdr q.2)) ++ outs.map (NObs.out p))
        (ρ.key b) := by
  rw [note, filterMap_pubOf_activation]
  induction l generalizing b with
  | nil => rfl
  | cons q l ih =>
    simp only [sendAll, List.foldl_cons, List.map_cons] at ih ⊢
    rw [ih, ρ.insert_key]

end Buffer.Route

variable [LawfulMonad T]

/-- An activation of a party at the source of a route is its activation at the target, with
the table updated from the observations. -/
theorem activate_route (pty : P → Party T P Msg In Out) (ρ : b₁.Route b₂ hdr) (p : P)
    (x : In ⊕ (P × Msg)) (n : NSt pty b₁) :
    (fun r : List (NObs P Msg Hdr Out) × NSt pty b₁ => (r.1, (ρ.key r.2.held, ρ.mapSt r.2))) <$>
        activate pty b₁ hdr p x n =
      (fun r : List (NObs P Msg Hdr Out) × NSt pty b₂ =>
          (r.1, (ρ.note r.1 (ρ.key n.held), r.2))) <$>
        activate pty b₂ hdr p x (ρ.mapSt n) := by
  simp only [activate, map_bind, map_pure, Buffer.Route.mapSt, Buffer.Route.st_sendAll]
  congr 1
  funext a
  rw [Buffer.Route.key_sendAll ρ p a.1.1 a.1.2 n.held]

/-- **A route translates the steps of the network**: a step of the network at the source of a
route is the step of the network at the target on the translated event, and the table of the
state after the step is the table of the translation updated from the observations. -/
theorem step_route (pty : P → Party T P Msg In Out) (ρ : b₁.Route b₂ hdr) (cor : P → Bool)
    (e : NEv P Msg In b₁.K) (n : NSt pty b₁) :
    (fun r : List (NObs P Msg Hdr Out) × NSt pty b₁ => (r.1, (ρ.key r.2.held, ρ.mapSt r.2))) <$>
        (step pty b₁ hdr cor e).run n =
      (fun r : List (NObs P Msg Hdr Out) × NSt pty b₂ =>
          (r.1, (ρ.note r.1 (ρ.tr (ρ.key n.held) e).1, r.2))) <$>
        (step pty b₂ hdr cor (ρ.tr (ρ.key n.held) e).2).run (ρ.mapSt n) := by
  rcases e with ⟨p, i⟩ | k | ⟨s, r, m⟩
  · simp only [step_input, Buffer.Route.tr]
    split
    · simp [Buffer.Route.note]
    · exact activate_route pty ρ p (.inl i) n
  · have hm : (ρ.mapSt n).held = ρ.st n.held := rfl
    simp only [step, StateT.run, Buffer.Route.tr, hm, ρ.held]
    rcases h : b₁.held n.held k with _ | ⟨s, r, m⟩
    · simp [Buffer.Route.note, ρ.rem_none _ _ h]
    · by_cases hc : cor r
      · simp [hc, Buffer.Route.note, NObs.pubOf, Buffer.Route.mapSt, ρ.remove_st _ _ _ h,
          ρ.remove_key _ _ _ h]
        grind [Buffer.Route.note, NObs.pubOf, Buffer.Route.mapSt, ρ.remove_st _ _ _ h,
          ρ.remove_key _ _ _ h]
      · have ha := activate_route pty ρ r (.inr (s, m)) ⟨n.st, b₁.remove k n.held⟩
        rw [ρ.remove_key _ _ _ h] at ha
        simpa [hc, Buffer.Route.mapSt, ρ.remove_st _ _ _ h] using ha
  · simp only [step_inject, Buffer.Route.tr]
    split
    · simp [Buffer.Route.note, NObs.pubOf, Buffer.Route.mapSt, ρ.insert_st, ρ.insert_key]
    · simp [Buffer.Route.note]

end Absorb

/-! ## The classical instance: SUC emulation implies UC emulation -/

section Classical

open CatCrypt.Crypto.UCConcrete
open scoped ENNReal

variable {P Msg Hdr In Out : Type} [DecidableEq P] {b₁ b₂ : Buffer (P × P × Msg)}
  {hdr : Msg → Hdr}

/-- **The absorption of a route**: the one-call hybrid over the network at the target of the
route `ρ` that translates each event by its table and updates the table from the observations.
Run by the environment, it turns an adversary against the network at the source of `ρ`, the UC
adversary, into an adversary against the network at the target, the SUC adversary. -/
noncomputable def absorb (ρ : b₁.Route b₂ hdr) (In Out : Type) :
    UCTransparent.Hybrid ρ.κ (NEv P Msg In b₁.K) (List (NObs P Msg Hdr Out))
      (NEv P Msg In b₂.K) (List (NObs P Msg Hdr Out)) where
  init := ρ.key b₁.empty
  pre k e := SPComp.pure (ρ.tr k e)
  post k o := SPComp.pure (ρ.note o k, o)
  pre_noFail _ _ := SPComp.pure_noFail _
  post_noFail _ _ := SPComp.pure_noFail _

/-- **The network at the source of a route is the absorbing hybrid over the network at the
target**: the table and the map of states commute with the steps. -/
theorem absorb_stepMap (π : P → Party SPComp P Msg In Out) (ρ : b₁.Route b₂ hdr)
    (cor : P → Bool) (n : NSt π b₁) (e : NEv P Msg In b₁.K) :
    SPComp.map (fun p => ((ρ.key p.1.held, ρ.mapSt p.1), p.2))
        ((sucSys π b₁ hdr cor).toSys.step n e) =
      ((absorb ρ In Out).withSub (sucSys π b₂ hdr cor).toSys).step
        (ρ.key n.held, ρ.mapSt n) e := by
  have h := congrArg (Functor.map Prod.swap) (step_route π ρ cor e n)
  simp only [Functor.map_map] at h
  simp only [SysH.toSys, sucSys, UCTransparent.Hybrid.withSub, absorb, SPComp.map,
    SPComp.pure_bind]
  have hb : ∀ {α β : Type} (f : α → β) (x : SPComp α),
      SPComp.bind x (fun a => SPComp.pure (f a)) = f <$> x := fun f x => bind_pure_comp f x
  simp only [hb, Functor.map_map]
  simpa using h

omit [DecidableEq P] in
/-- The absorbing hybrid is opaque for the public view of the network: its translation and its
table depend on the public parts of the events and of the observations only. -/
theorem absorb_opaque (ρ : b₁.Route b₂ hdr) (cor : P → Bool) :
    (UCTransparent.MultiHybrid.ofHybrid (absorb ρ In Out)).Opaque (sucView cor)
      (sucView cor) := by
  refine ⟨Eq, rfl, ?_, ?_, ?_⟩
  · rintro s _ e e' rfl he
    simp only [UCTransparent.MultiHybrid.ofHybrid, absorb, SPComp.map, SPComp.pure_bind]
    refine CatCrypt.Relational.rHoare_ret fun _ _ h => ⟨h, ?_, ?_⟩
    · cases e <;> cases e' <;> simp_all [sucView, UCTransparent.PubView.ofProj, NEv.pub,
        Buffer.Route.tr]
    · cases e <;> cases e' <;> simp_all [sucView, UCTransparent.PubView.ofProj, NEv.pub,
        Buffer.Route.tr, UCTransparent.PubView.StepRel]
      grind
  · rintro s _ o o' rfl ho
    simp only [UCTransparent.MultiHybrid.ofHybrid, absorb, SPComp.map, SPComp.pure_bind]
    refine CatCrypt.Relational.rHoare_ret fun _ _ h => ⟨h, ?_, ho⟩
    simp only [sucView, UCTransparent.PubView.ofProj] at ho
    rw [← ρ.note_filter cor o, ho, ρ.note_filter]
  · rintro s _ o o' rfl ho
    simp only [UCTransparent.MultiHybrid.ofHybrid, absorb]
    refine CatCrypt.Relational.rHoare_ret fun _ _ h => ⟨h, ?_, ho⟩
    simp only [sucView, UCTransparent.PubView.ofProj] at ho
    rw [← ρ.note_filter cor o, ho, ρ.note_filter]

/-- The simulator of the absorbing hybrid. -/
noncomputable def absorbSim (ρ : b₁.Route b₂ hdr) (In Out : Type) (cor : P → Bool) :
    UCTransparent.Simulator (NEv P Msg In b₁.K) (List (NObs P Msg Hdr Out))
      (NEv P Msg In b₂.K) (List (NObs P Msg Hdr Out)) (sucView cor) (sucView cor) :=
  UCTransparent.Simulator.ofMultiHybrid (UCTransparent.MultiHybrid.ofHybrid (absorb ρ In Out))
    (absorb_opaque ρ cor)

variable {P' Msg' Hdr' : Type} [DecidableEq P']

/-- **SUC emulation implies UC emulation** (composition lemma), along a route `ρ` from the
buffer `b₁` of the UC execution to the buffer `b₂` of the SUC router. If the network of `π` at
`b₂` SUC-emulates the ideal network of `φ` behind the simulator `Sim` with the bound `bound`,
then the network of `π` at `b₁` realizes the ideal network behind the absorbing hybrid composed
with `Sim`, with `bound` at the environment that runs the absorbing hybrid. -/
theorem SUCEmulates.toUC {π : P → Party SPComp P Msg In Out} {cor : P → Bool}
    {φ : P' → Party SPComp P' Msg' In Out} {buf' : Buffer (P' × P' × Msg')}
    {hdr' : Msg' → Hdr'} {cor' : P' → Bool}
    {Sim : UCTransparent.Simulator (NEv P Msg In b₂.K) (List (NObs P Msg Hdr Out))
      (NEv P' Msg' In buf'.K) (List (NObs P' Msg' Hdr' Out)) (sucView cor) (sucView cor')}
    {bound : (ζ : Type) → Env (UCTransparent.Strat ζ (NEv P Msg In b₂.K)
      (List (NObs P Msg Hdr Out))) ζ → ℝ≥0∞}
    (ρ : b₁.Route b₂ hdr) (h : SUCEmulates π b₂ hdr cor φ buf' hdr' cor' Sim bound) :
    UCTransparent.RealizesSim (sucSys π b₁ hdr cor).toSys (sucSys φ buf' hdr' cor').toSys
      ((absorbSim ρ In Out cor).comp Sim)
      (fun ζ Z => bound (ζ × ρ.κ) ((absorb ρ In Out).reduceEnv Z)) := by
  have h0 : UCTransparent.Realizes (sucSys π b₁ hdr cor).toSys
      ((absorb ρ In Out).withSub (sucSys π b₂ hdr cor).toSys) (fun _ _ => 0) :=
    UCTransparent.realizes_zero_of_stepMap _ _ (fun n => (ρ.key n.held, ρ.mapSt n))
      (by simp [sucSys, SysH.toSys, absorb, UCTransparent.Hybrid.withSub,
        Buffer.Route.mapSt, ρ.empty])
      (fun n e => absorb_stepMap π ρ cor n e)
  have h1 := (UCTransparent.Open.ofHybrid (absorb ρ In Out)).realizes_withSub trivial trivial h
  have h2 := UCTransparent.Realizes.trans h0 h1
  unfold UCTransparent.RealizesSim
  rw [show ((absorbSim ρ In Out cor).comp Sim).withSub (sucSys φ buf' hdr' cor').toSys =
      (absorb ρ In Out).withSub (Sim.withSub (sucSys φ buf' hdr' cor').toSys) from
    UCTransparent.MultiHybrid.ofHybrid_withSub _ _]
  intro ζ Z
  refine le_of_le_of_eq (h2 ζ Z) ?_
  simp [UCTransparent.Open.reduceEnv_ofHybrid]
  rfl

/-- **SUC security implies UC security** (Canetti, Cohen, Lindell, CRYPTO 2015, Theorem 4.13;
composition lemma), at the buffer of sessions of the UC execution and the multiset router buffer
whose classes are `cl` of the public parts of the messages. If the network of `π` at the router
SUC-emulates the ideal network of `φ` behind `Sim` with the bound `bound`, then the network of
`π` over the sessions of the channel functionality realizes the ideal network behind the
absorbing hybrid of `Buffer.sessRoute` composed with `Sim`, with `bound` at the environment
that runs the absorbing hybrid.

The clauses of the theorem of the paper:
* "`π` an SUC protocol with up to `m` parties": the parties `π : P → Party`; `P` need not be
  finite.
* "`π` SUC-securely computes `F` in the `G`-hybrid model": `SUCEmulates` at the router
  `Buffer.bag`, with `F` and `G` parties of the ideal and the real network whose messages pass
  through the router. The router of the paper delivers a stored message named by the adversary;
  the multiset buffer delivers the message of a given rank among the held messages of a class,
  and with `cl` the identity a class is the public part of a message.
* The quantifiers: the paper has an ideal adversary `S` for every adversary `A`, then every
  balanced PPT environment, with a negligible distinguishing advantage. Here the environment
  strategy contains the adversary, `Sim` is one simulator for all of them (the dummy-adversary
  form), and the bound is concrete. Polynomial time, balanced environments, the runtime
  transformation `T_R` with its input tokens and asymptotic negligibility are not modelled.
* "`T_P(π)`" in the "`(φ(G), F_auth)`-hybrid model": the parties are unchanged, and every
  message they send (`T_C`: to `F_auth` for a party, to `φ(G)` for a functionality) opens a
  session of `Buffer.sess`; the adversary observes its sender, receiver and header and
  delivers it by its session identifier, as `F_auth` and the delayed queues of `φ(G)`
  (Definition 4.5, items 1-4) do. The leakage is `hdr` for every message, so the `F_auth` of the
  paper, which reveals the content, is the case where `hdr` is injective on messages between
  parties. Adaptive corruption through `φ(G)` (items 5, 6) and direct messages from the adversary
  to a functionality (item 7) are not modelled: corruption is static (`cor`).
* "UC-realizes `φ(F)`": the ideal network of `φ` at the buffer `buf'` of the hypothesis; the
  paper schedules `φ(F)` by session identifiers, which is the case `buf' = Buffer.sess _`.
* The simulator `T_S(S)` and the adversary shell `B_A`: the composite of the absorbing hybrid,
  which turns a delivery by session identifier into a delivery by router address
  (Definition 4.10, "`A` sends the message to the router instead"), with `Sim`.
* The environment shell `B_Z` (Definition 4.11): the reduced environment
  `(absorb _ In Out).reduceEnv Z`, at which the SUC bound is evaluated.
* Lemma 4.14 (the two hybrid executions are identically distributed) is `absorb_stepMap`, at
  distance `0`; Lemma 4.15 holds by the construction of the composite simulator. -/
theorem suc_implies_uc {C : Type} [DecidableEq C] [Inhabited C]
    {π : P → Party SPComp P Msg In Out} {cor : P → Bool}
    {φ : P' → Party SPComp P' Msg' In Out} {buf' : Buffer (P' × P' × Msg')}
    {hdr' : Msg' → Hdr'} {cor' : P' → Bool} (cl : P × P × Hdr → C)
    {Sim : UCTransparent.Simulator
      (NEv P Msg In (Buffer.bag fun x : P × P × Msg => cl (x.1, x.2.1, hdr x.2.2)).K)
      (List (NObs P Msg Hdr Out)) (NEv P' Msg' In buf'.K) (List (NObs P' Msg' Hdr' Out))
      (sucView cor) (sucView cor')}
    {bound : (ζ : Type) → Env (UCTransparent.Strat ζ
      (NEv P Msg In (Buffer.bag fun x : P × P × Msg => cl (x.1, x.2.1, hdr x.2.2)).K)
      (List (NObs P Msg Hdr Out))) ζ → ℝ≥0∞}
    (h : SUCEmulates π (Buffer.bag fun x => cl (x.1, x.2.1, hdr x.2.2)) hdr cor φ buf' hdr'
      cor' Sim bound) :
    UCTransparent.RealizesSim (sucSys π (Buffer.sess (P × P × Msg)) hdr cor).toSys
      (sucSys φ buf' hdr' cor').toSys
      ((absorbSim (Buffer.sessRoute hdr cl) In Out cor).comp Sim)
      (fun ζ Z => bound (ζ × List (Option C))
        ((absorb (Buffer.sessRoute hdr cl) In Out).reduceEnv Z)) :=
  SUCEmulates.toUC (Buffer.sessRoute hdr cl) h

end Classical

end CatCrypt.Crypto.Choreography.SUC
