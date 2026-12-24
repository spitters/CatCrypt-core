/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.InstrChoreoConcInst
public import CatCryptCore.Crypto.UCSimulator

/-!
# The network of the simple UC model as a stateful handler over a monad

The execution model of Canetti, Cohen and Lindell (SUC): a fixed set of parties, a router that
holds every message sent, and an adversary that sees the public header of each message, chooses
the message the router delivers next, and sends messages on behalf of corrupted parties. A
message delivered to a corrupted party is shown to the adversary with its content; honest
traffic shows the header only, a leakage map on messages.

The network is a stateful handler over a monad `T` whose events are the choices of the
environment and the adversary. The buffer of the router is a parameter (`Buffer`): a type of
states and a type of addresses with the insertion of a message, the message held at an address
and the removal of the message at an address. In the multiset buffer (`Buffer.bag`) every held
message has an address, its class and its rank among the held messages of its class, so the
adversary delivers any held message, as in SUC. In the first-in-first-out buffer
(`Buffer.fifo`) the address is a class and the message held at it is the oldest of the class.
A morphism of buffers translates addresses; the network at its source is the network at its
target driven by the translation, so the adversary of the first-in-first-out network is a
restricted adversary of the SUC network.

The distributed system of the projections of a concurrent choreography
(`Instr.Conc.distSysR`) is related to the network of its parties at the first-in-first-out
buffer of the channels. The party of a projection runs one local action of its program at each
activation by an input and stores a delivered message in its inbox. The relation covers the
events of the distributed system that have a counterpart in SUC: the scheduling of a party,
the delivery of the first message of a channel (to a corrupted receiver with its content), and
the injection of a message on behalf of a corrupted sender.

## Main definitions

* `Buffer`, `Buffer.bag`, `Buffer.fifo`, `Buffer.Hom`, `Buffer.fifoToBag`: router buffers.
* `Party`, `NEv`, `NObs`, `NSt`, `step`, `sucSys`: the network.
* `runList`, `driven`, `trList`: runs of schedules and handlers driven by a translation of
  events.
* `LSt`, `lstep`, `lparty`, `projStep`, `projNet`, `ProjRel`: the network of the projections.
* `sucView`, `SUCEmulates`: SUC emulation behind a simulator.

## Main results

* `runList_driven`: a step map into a driven handler turns every schedule into a schedule of
  the handler with the same observations.
* `step_stepMapH_of_hom`, `step_fifo_stepMapH`, `runList_fifo_bag`: the network at the source
  of a morphism of buffers has a step map into the driven network at its target, and every
  schedule of the first-in-first-out network is a schedule of the SUC network.
* `stepRelH_distFrag_projNet`, `distFrag_obsEq_projNet`, `cDistFrag_realizes_projNet`: the
  distributed system of the projections and the network of the projected parties are
  observationally equal when no program sends a handover to a malicious party; at the classical
  instance the first realizes the second at distance `0`.

## References

* R. Canetti, A. Cohen, Y. Lindell, *A Simpler Variant of Universally Composable Security for
  Standard Multiparty Computation*, CRYPTO 2015: the SUC model, and the theorem that SUC
  security implies UC security, in `SUCtoUC`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.SUC

open CatCrypt.Core CatCrypt.Crypto CatCrypt.Crypto.Elgot
open CatCrypt.Crypto.Choreography.Instr CatCrypt.Crypto.Choreography.Instr.Conc

/-! ## Router buffers -/

/-- A buffer of the router for messages of type `M`: states, addresses, the insertion of a
message, the message held at an address, and the removal of the message at an address. -/
structure Buffer (M : Type) : Type 1 where
  /-- The states of the buffer. -/
  B : Type
  /-- The addresses of held messages. -/
  K : Type
  /-- The buffer that holds no message. -/
  empty : B
  /-- Insertion of a message. -/
  insert : M → B → B
  /-- The message held at an address. -/
  held : B → K → Option M
  /-- Removal of the message at an address. -/
  remove : K → B → B

namespace Buffer

variable {M C : Type} [DecidableEq C]

/-- **The multiset buffer** of the SUC router over the classes `c` of messages: a held message
has the address of its class and its rank among the held messages of its class, so every held
message can be removed. -/
def bag (c : M → C) : Buffer M where
  B := C → List M
  K := C × ℕ
  empty := fun _ => []
  insert m b := Function.update b (c m) (b (c m) ++ [m])
  held b k := (b k.1)[k.2]?
  remove k b := Function.update b k.1 ((b k.1).eraseIdx k.2)

/-- **The first-in-first-out buffer** over the classes `c` of messages: the address is a class
and the message held at it is the oldest held message of the class. -/
def fifo (c : M → C) : Buffer M where
  B := C → List M
  K := C
  empty := fun _ => []
  insert m b := Function.update b (c m) (b (c m) ++ [m])
  held b k := (b k).head?
  remove k b := Function.update b k (b k).tail

omit [DecidableEq C] in
/-- A morphism of buffers: a map of states and a translation of addresses that commute with
the operations. -/
structure Hom (b₁ b₂ : Buffer M) where
  /-- The map of states. -/
  st : b₁.B → b₂.B
  /-- The translation of addresses. -/
  adr : b₁.K → b₂.K
  /-- The empty buffer is preserved. -/
  empty : st b₁.empty = b₂.empty
  /-- Insertion is preserved. -/
  insert : ∀ m b, st (b₁.insert m b) = b₂.insert m (st b)
  /-- The message held at an address is the message held at its translation. -/
  held : ∀ b k, b₂.held (st b) (adr k) = b₁.held b k
  /-- Removal is preserved. -/
  remove : ∀ k b, st (b₁.remove k b) = b₂.remove (adr k) (st b)

/-- **The first-in-first-out buffer in the multiset buffer**: the oldest message of a class is
the message of rank `0`. -/
def fifoToBag (c : M → C) : Hom (fifo c) (bag c) where
  st b := b
  adr k := (k, 0)
  empty := rfl
  insert _ _ := rfl
  held b k := by
    simp [bag, fifo, List.head?_eq_getElem?]
  remove k b := by
    simp [bag, fifo]

end Buffer

/-! ## The network -/

/-- A party of the network: it is activated by an input or by a delivered message and
returns the messages it sends and its outputs. -/
structure Party (T : Type → Type) (P Msg In Out : Type) : Type 1 where
  /-- The state type. -/
  St : Type
  /-- The initial state. -/
  init : St
  /-- One activation. -/
  act : In ⊕ (P × Msg) → StateT St T (List (P × Msg) × List Out)

/-- The events of the network: an input of the environment to a party, the delivery of the
message held at an address of the router, and a message sent on behalf of a corrupted party. -/
inductive NEv (P Msg In K : Type) : Type where
  /-- An input to party `p`. -/
  | input (p : P) (i : In)
  /-- The delivery of the message held at the address `k`. -/
  | deliver (k : K)
  /-- A message from the corrupted party `s` to `r`. -/
  | inject (s r : P) (m : Msg)

/-- The observations: the header of a message handed to the router, an output of a party, and
the content of a message delivered to a corrupted party. -/
inductive NObs (P Msg Hdr Out : Type) : Type where
  /-- A message from `s` to `r` with header `h` reached the router. -/
  | sent (s r : P) (h : Hdr)
  /-- Party `p` gave the output `o`. -/
  | out (p : P) (o : Out)
  /-- The corrupted party `r` received `m` from `s`. -/
  | got (s r : P) (m : Msg)

section Network

variable {T : Type → Type} [Monad T] {P Msg Hdr In Out : Type} [DecidableEq P]

/-- The state of the network: the states of the parties and the buffer of the router, which
holds messages with their sender and receiver. -/
structure NSt (pty : P → Party T P Msg In Out) (buf : Buffer (P × P × Msg)) where
  /-- The states of the parties. -/
  st : ∀ p, (pty p).St
  /-- The buffer of the router. -/
  held : buf.B

/-- The buffer after the messages `l` of the sender `p` reach the router. -/
def sendAll (buf : Buffer (P × P × Msg)) (p : P) (l : List (P × Msg)) (b : buf.B) : buf.B :=
  l.foldl (fun b q => buf.insert (p, q.1, q.2) b) b

omit [DecidableEq P] in
/-- Unfolding lemma of the sending of no message. -/
theorem sendAll_nil (buf : Buffer (P × P × Msg)) (p : P) (b : buf.B) :
    sendAll buf p [] b = b := rfl

omit [DecidableEq P] in
/-- Unfolding lemma of the sending of no message to the first-in-first-out buffer. -/
theorem sendAll_fifo_nil {C : Type} [DecidableEq C] (c : P × P × Msg → C) (p : P)
    (b : C → List (P × P × Msg)) : sendAll (Buffer.fifo c) p [] b = b := rfl

omit [DecidableEq P] in
/-- Unfolding lemma of the sending of a list of messages to the first-in-first-out buffer. -/
theorem sendAll_fifo_cons {C : Type} [DecidableEq C] (c : P × P × Msg → C) (p : P)
    (q : P × Msg) (l : List (P × Msg)) (b : C → List (P × P × Msg)) :
    sendAll (Buffer.fifo c) p (q :: l) b =
      sendAll (Buffer.fifo c) p l
        (Function.update b (c (p, q.1, q.2)) (b (c (p, q.1, q.2)) ++ [(p, q.1, q.2)])) := rfl

/-- One activation of the honest party `p`: its messages reach the router, and their headers
and its outputs are observed. -/
def activate (pty : P → Party T P Msg In Out) (buf : Buffer (P × P × Msg)) (hdr : Msg → Hdr)
    (p : P) (x : In ⊕ (P × Msg)) (n : NSt pty buf) :
    T (List (NObs P Msg Hdr Out) × NSt pty buf) :=
  ((pty p).act x).run (n.st p) >>= fun r =>
    pure (r.1.1.map (fun q => NObs.sent p q.1 (hdr q.2)) ++ r.1.2.map (NObs.out p),
      ⟨Function.update n.st p r.2, sendAll buf p r.1.1 n.held⟩)

/-- **The step of the SUC network** (Canetti, Cohen, Lindell, CRYPTO 2015) with the router
buffer `buf`, the public headers `hdr` and the corrupted parties `cor`. An input activates
an honest party. A delivery removes the message at the address from the router: a corrupted
receiver shows its content, an honest receiver is activated. A message on behalf of a corrupted
sender reaches the router. -/
def step (pty : P → Party T P Msg In Out) (buf : Buffer (P × P × Msg)) (hdr : Msg → Hdr)
    (cor : P → Bool) : NEv P Msg In buf.K → StateT (NSt pty buf) T (List (NObs P Msg Hdr Out))
  | .input p i => fun n => if cor p then pure ([], n) else activate pty buf hdr p (.inl i) n
  | .deliver k => fun n =>
      match buf.held n.held k with
      | none => pure ([], n)
      | some (s, r, m) =>
        if cor r then pure ([.got s r m], ⟨n.st, buf.remove k n.held⟩)
        else activate pty buf hdr r (.inr (s, m)) ⟨n.st, buf.remove k n.held⟩
  | .inject s r m => fun n =>
      if cor s then pure ([.sent s r (hdr m)], ⟨n.st, buf.insert (s, r, m) n.held⟩)
      else pure ([], n)

/-- Unfolding lemma of the step of the network at an input. -/
theorem step_input (pty : P → Party T P Msg In Out) (buf : Buffer (P × P × Msg))
    (hdr : Msg → Hdr) (cor : P → Bool) (p : P) (i : In) (n : NSt pty buf) :
    (step pty buf hdr cor (.input p i)).run n =
      if cor p then pure ([], n) else activate pty buf hdr p (.inl i) n := rfl

/-- Unfolding lemma of the step of the network at an injection. -/
theorem step_inject (pty : P → Party T P Msg In Out) (buf : Buffer (P × P × Msg))
    (hdr : Msg → Hdr) (cor : P → Bool) (s r : P) (m : Msg) (n : NSt pty buf) :
    (step pty buf hdr cor (.inject s r m)).run n =
      if cor s then pure ([.sent s r (hdr m)], ⟨n.st, buf.insert (s, r, m) n.held⟩)
      else pure ([], n) := rfl

/-- Unfolding lemma of the step of the network at a delivery from the first-in-first-out
buffer. -/
theorem step_deliver_fifo {C : Type} [DecidableEq C] (pty : P → Party T P Msg In Out)
    (c : P × P × Msg → C) (hdr : Msg → Hdr) (cor : P → Bool) (k : C)
    (n : NSt pty (Buffer.fifo c)) :
    (step pty (Buffer.fifo c) hdr cor (.deliver k)).run n =
      match (n.held k).head? with
      | none => pure ([], n)
      | some (s, r, m) =>
        if cor r then pure ([.got s r m], ⟨n.st, Function.update n.held k (n.held k).tail⟩)
        else activate pty (Buffer.fifo c) hdr r (.inr (s, m))
          ⟨n.st, Function.update n.held k (n.held k).tail⟩ := rfl

/-- **The SUC network** as a reactive system over `T`. -/
def sucSys (pty : P → Party T P Msg In Out) (buf : Buffer (P × P × Msg)) (hdr : Msg → Hdr)
    (cor : P → Bool) : SysH T (NSt pty buf) (NEv P Msg In buf.K) (List (NObs P Msg Hdr Out)) :=
  ⟨⟨fun p => (pty p).init, buf.empty⟩, step pty buf hdr cor⟩

end Network

/-! ## Schedules and driven handlers -/

section Driven

variable {T : Type → Type} [Monad T] {τ κ υ E E' O : Type}

/-- The run of a list of events with the concatenated observations. -/
def runList (h : E → StateT τ T (List O)) : List E → StateT τ T (List O)
  | [] => pure []
  | e :: es => h e >>= fun o => runList h es >>= fun os => pure (o ++ os)

/-- The handler `h` driven by a translation of events `tr` with its own state. -/
def driven (h : E' → StateT τ T (List O)) (tr : E → κ → List E' × κ) :
    E → StateT (τ × κ) T (List O) :=
  fun e s => (runList h (tr e s.2).1).run s.1 >>= fun r => pure (r.1, (r.2, (tr e s.2).2))

/-- The translation of a schedule, with the state of the translation after it. -/
def trList (tr : E → κ → List E' × κ) : List E → κ → List E' × κ
  | [], k => ([], k)
  | e :: es, k => ((tr e k).1 ++ (trList tr es (tr e k).2).1, (trList tr es (tr e k).2).2)

variable [LawfulMonad T]

/-- The run of a concatenation of schedules. -/
theorem runList_append (h : E → StateT τ T (List O)) (es₁ es₂ : List E) :
    runList h (es₁ ++ es₂) =
      runList h es₁ >>= fun o₁ => runList h es₂ >>= fun o₂ => pure (o₁ ++ o₂) := by
  induction es₁ with
  | nil => simp [runList]
  | cons e es ih =>
    simp only [runList, ih, bind_assoc, pure_bind, List.append_assoc, List.cons_append]

omit [LawfulMonad T] in
/-- Unfolding lemma of a step of a driven handler. -/
theorem driven_run (h : E' → StateT τ T (List O)) (tr : E → κ → List E' × κ) (e : E)
    (s : τ × κ) :
    (driven h tr e).run s =
      (runList h (tr e s.2).1).run s.1 >>= fun r => pure (r.1, (r.2, (tr e s.2).2)) := rfl

/-- The run of a schedule of a driven handler is the run of the translated schedule. -/
theorem runList_driven_run (h : E' → StateT τ T (List O)) (tr : E → κ → List E' × κ)
    (es : List E) (t : τ) (k : κ) :
    (runList (driven h tr) es).run (t, k) =
      (fun r : List O × τ => (r.1, (r.2, (trList tr es k).2))) <$>
        (runList h (trList tr es k).1).run t := by
  induction es generalizing t k with
  | nil => simp [runList, trList]
  | cons e es ih =>
    simp [runList, trList, driven_run, runList_append, ih]

/-- A step map commutes with the runs of schedules. -/
theorem runList_stepMapH {g : E → StateT υ T (List O)} {g' : E → StateT τ T (List O)}
    {f : υ → τ} (hf : StepMapH g g' f) (es : List E) (u : υ) :
    (fun p : List O × υ => (p.1, f p.2)) <$> (runList g es).run u = (runList g' es).run (f u) := by
  induction es generalizing u with
  | nil => simp [runList]
  | cons e es ih =>
    simp [runList, ← hf e u, ← ih]

/-- **An adversary against a system simulated by a driven handler is an adversary against the
handler**: a step map from the system `g` to the handler `h` driven by `tr` gives, for every
schedule of `g`, the translated schedule of `h` with the same observations. -/
theorem runList_driven_trList (h : E' → StateT τ T (List O)) (tr : E → κ → List E' × κ)
    (g : E → StateT υ T (List O)) (f : υ → τ × κ) (hf : StepMapH g (driven h tr) f)
    (es : List E) (u : υ) :
    Prod.fst <$> (runList g es).run u =
      Prod.fst <$> (runList h (trList tr es (f u).2).1).run (f u).1 := by
  have h1 := congrArg (Prod.fst <$> ·) (runList_stepMapH hf es u)
  have h2 := runList_driven_run h tr es (f u).1 (f u).2
  simp_all

/-- The existential form of `runList_driven_trList`. -/
theorem runList_driven (h : E' → StateT τ T (List O)) (tr : E → κ → List E' × κ)
    (g : E → StateT υ T (List O)) (f : υ → τ × κ) (hf : StepMapH g (driven h tr) f)
    (es : List E) (u : υ) :
    ∃ es' : List E', Prod.fst <$> (runList g es).run u =
      Prod.fst <$> (runList h es').run (f u).1 :=
  ⟨_, runList_driven_trList h tr g f hf es u⟩

/-- A step of a handler driven by a translation to one event. -/
theorem driven_run_single (h : E' → StateT τ T (List O)) (tr : E → κ → List E' × κ) (e : E)
    (e' : E') (t : τ) (k k' : κ) (he : tr e k = ([e'], k')) :
    (driven h tr e).run (t, k) = (fun r : List O × τ => (r.1, (r.2, k'))) <$> (h e').run t := by
  simp [driven_run, runList, he]

end Driven

/-! ## Morphisms of buffers as restrictions of the adversary -/

section BufferHom

variable {T : Type → Type} [Monad T] [LawfulMonad T] {P Msg Hdr In Out : Type} [DecidableEq P]

/-- The translation of the events of the network along a translation of addresses. -/
def NEv.mapAdr {K K' : Type} (f : K → K') : NEv P Msg In K → NEv P Msg In K'
  | .input p i => .input p i
  | .deliver k => .deliver (f k)
  | .inject s r m => .inject s r m

/-- The map of the states of the network along a morphism of buffers. -/
def NSt.map {pty : P → Party T P Msg In Out} {b₁ b₂ : Buffer (P × P × Msg)} (φ : b₁.Hom b₂)
    (n : NSt pty b₁) : NSt pty b₂ :=
  ⟨n.st, φ.st n.held⟩

omit [DecidableEq P] in
/-- A morphism of buffers commutes with the sending of a list of messages. -/
theorem sendAll_hom {b₁ b₂ : Buffer (P × P × Msg)} (φ : b₁.Hom b₂) (p : P) (l : List (P × Msg))
    (b : b₁.B) : φ.st (sendAll b₁ p l b) = sendAll b₂ p l (φ.st b) := by
  induction l generalizing b with
  | nil => rfl
  | cons q l ih =>
    simp only [sendAll, List.foldl_cons] at ih ⊢
    rw [ih, φ.insert]

/-- A morphism of buffers commutes with the steps of the network. -/
theorem step_hom (pty : P → Party T P Msg In Out) {b₁ b₂ : Buffer (P × P × Msg)}
    (φ : b₁.Hom b₂) (hdr : Msg → Hdr) (cor : P → Bool) (e : NEv P Msg In b₁.K)
    (n : NSt pty b₁) :
    (fun p : List (NObs P Msg Hdr Out) × NSt pty b₁ => (p.1, p.2.map φ)) <$>
        (step pty b₁ hdr cor e).run n =
      (step pty b₂ hdr cor (e.mapAdr φ.adr)).run (n.map φ) := by
  rcases e with ⟨p, i⟩ | k | ⟨s, r, m⟩
  · simp only [step, NEv.mapAdr, NSt.map, StateT.run]
    split <;> simp [activate, sendAll_hom, StateT.run]
  · simp only [step, NEv.mapAdr, NSt.map, StateT.run, φ.held]
    rcases b₁.held n.held k with _ | ⟨s, r, m⟩
    · simp
    · dsimp only
      split <;> simp [activate, sendAll_hom, StateT.run, φ.remove]
  · simp only [step, NEv.mapAdr, NSt.map, StateT.run]
    split <;> simp [φ.insert]

/-- **A morphism of buffers restricts the adversary**: the network at the source buffer has a
step map into the network at the target buffer driven by the translation of addresses. -/
theorem step_stepMapH_of_hom (pty : P → Party T P Msg In Out) {b₁ b₂ : Buffer (P × P × Msg)}
    (φ : b₁.Hom b₂) (hdr : Msg → Hdr) (cor : P → Bool) :
    StepMapH (step pty b₁ hdr cor)
      (driven (step pty b₂ hdr cor) fun e (_ : Unit) => ([e.mapAdr φ.adr], ()))
      (fun n => (n.map φ, ())) := by
  intro e n
  rw [driven_run_single _ _ e (e.mapAdr φ.adr) _ () () rfl, ← step_hom]
  simp

/-- **The first-in-first-out network is a restriction of the adversary of the SUC network**: a
step map into the network at the multiset buffer driven by the translation of the delivery of
the oldest message of a class to the delivery of the message of rank `0`. -/
theorem step_fifo_stepMapH {C : Type} [DecidableEq C] (pty : P → Party T P Msg In Out)
    (c : P × P × Msg → C) (hdr : Msg → Hdr) (cor : P → Bool) :
    StepMapH (step pty (Buffer.fifo c) hdr cor)
      (driven (step pty (Buffer.bag c) hdr cor)
        fun e (_ : Unit) => ([e.mapAdr (Buffer.fifoToBag c).adr], ()))
      (fun n => (n.map (Buffer.fifoToBag c), ())) :=
  step_stepMapH_of_hom pty (Buffer.fifoToBag c) hdr cor

/-- **Every schedule of the first-in-first-out network is a schedule of the SUC network** with
the same observations. -/
theorem runList_fifo_bag {C : Type} [DecidableEq C] (pty : P → Party T P Msg In Out)
    (c : P × P × Msg → C) (hdr : Msg → Hdr) (cor : P → Bool)
    (es : List (NEv P Msg In C)) (n : NSt pty (Buffer.fifo c)) :
    ∃ es' : List (NEv P Msg In (C × ℕ)),
      Prod.fst <$> (runList (step pty (Buffer.fifo c) hdr cor) es).run n =
        Prod.fst <$> (runList (step pty (Buffer.bag c) hdr cor) es').run
          (n.map (Buffer.fifoToBag c)) :=
  runList_driven _ _ _ _ (step_fifo_stepMapH pty c hdr cor) es n

end BufferHom

/-! ## The network of the projections of a concurrent choreography -/

section Projection

variable {T : Type → Type} [Monad T] {S : InstrSig T} {P V Hdr : Type} [DecidableEq P]
  [DecidableEq V]

/-- The state of a projected party: its program, its store and its inbox of delivered messages
by sender. -/
structure LSt (S : InstrSig T) (P V : Type) where
  /-- The program. -/
  prog : List (LAct S P V)
  /-- The store. -/
  store : V → ℕ
  /-- The delivered messages by sender. -/
  inbox : P → List (IPay S)

/-- The store after the binding of `n` to `x`. -/
def bindLoc (σ : V → ℕ) (x : Option V) (n : ℕ) : V → ℕ :=
  match x with
  | some x => Function.update σ x n
  | none => σ

/-- The binding of the stores of all parties at party `p` is the binding of the store of `p`. -/
theorem bindAt_eq_update (σ : P → V → ℕ) (p : P) (x : Option V) (n : ℕ) :
    bindAt σ p x n = Function.update σ p (bindLoc (σ p) x n) := by
  cases x <;> simp [bindAt, bindLoc]

/-- One local action of a projected party: the first action of its program. A send and the
selections of a branch are the messages of the activation. A selection from a party of `mal`
is not accepted. -/
def lstep (mal : P → Bool) : StateT (LSt S P V) T (List (P × IPay S) × List Empty) := fun l =>
  match l.prog with
  | [] => pure (([], []), l)
  | .lop s a x :: k =>
      S.place s (a l.store) >>= fun n =>
        pure (([], []), ⟨k, Function.update l.store x n, l.inbox⟩)
  | .lsend r m :: k => pure (([(r, m l.store)], []), ⟨k, l.store, l.inbox⟩)
  | .lrecv q x :: k =>
      match l.inbox q with
      | m :: ms => pure (([], []), ⟨k, bindLoc l.store x m.valOf, Function.update l.inbox q ms⟩)
      | [] => pure (([], []), l)
  | .lif b sel n :: k =>
      pure ((sel.dedup.map fun r => (r, selPay (b l.store)), []),
        ⟨if b l.store then k else k.drop n, l.store, l.inbox⟩)
  | .lsel q n :: k =>
      if mal q then pure (([], []), l)
      else
        match l.inbox q with
        | m :: ms => pure (([], []),
            ⟨if m.valOf = 0 then k.drop n else k, l.store, Function.update l.inbox q ms⟩)
        | [] => pure (([], []), l)

/-- **The party of a projection**: an input runs one local action of its program, and a
delivered message is stored in the inbox of its sender. -/
def lparty (mal : P → Bool) (prog : List (LAct S P V)) (σ : V → ℕ) :
    Party T P (IPay S) Unit Empty where
  St := LSt S P V
  init := ⟨prog, σ, fun _ => []⟩
  act
    | .inl _ => lstep mal
    | .inr (s, m) => fun l =>
        pure (([], []), ⟨l.prog, l.store, Function.update l.inbox s (l.inbox s ++ [m])⟩)

/-- The channel of a message of the router: its sender and its receiver. -/
def chan {Msg : Type} (m : P × P × Msg) : P × P := (m.1, m.2.1)

/-- The events of the distributed system with a counterpart in SUC: the scheduling of a party,
the delivery of the first message of a channel, and the injection of a message on behalf of a
corrupted sender. -/
inductive SEv (S : InstrSig T) (P : Type) : Type where
  /-- Run one step of party `p`. -/
  | step (p : P)
  /-- Deliver the first message in flight from `s` to `r`. -/
  | deliver (s r : P)
  /-- Inject `m` on the channel from the malicious party `s` to `r`. -/
  | inject (s r : P) (m : IPay S)

/-- The event of the distributed system: a delivery to a malicious receiver is a read, which
shows the content. -/
def SEv.toCEv (cap : Caps P) : SEv S P → CEv S P
  | .step p => .step p
  | .deliver s r => if cap.mal r then .read s r else .deliver s r
  | .inject s r m => .inject s r m

/-- The translation to the events of the network: a step of a party is an input, a delivery is
the delivery at the address of the channel, and an injection to an honest receiver is an
injection followed by its delivery. -/
def trProj (cap : Caps P) : SEv S P → Unit →
    List (NEv P (IPay S) Unit (Buffer.fifo (chan (P := P) (Msg := IPay S))).K) × Unit
  | .step p, _ => ([.input p ()], ())
  | .deliver s r, _ => ([.deliver (s, r)], ())
  | .inject s r m, _ =>
      (if cap.mal s && !cap.mal r then [.inject s r m, .deliver (s, r)] else [], ())

/-- The observation of the distributed system in an observation of the network: the content
received by a corrupted party is a message read; headers are not observed. -/
def obsDown : NObs P (IPay S) Hdr Empty → List (Obs S P)
  | .got s r m => [.saw s r m]
  | _ => []

/-- The parties of the projections of the residual `t` from the stores `σ`. -/
def projPty (cap : Caps P) (t : List (RItem S P V)) (σ : P → V → ℕ) (p : P) :
    Party T P (IPay S) Unit Empty :=
  lparty cap.mal (rproj p t) (σ p)

/-- The step of the network of the projected parties at the first-in-first-out buffer of the
channels, driven by the translation of the events of the distributed system. -/
def projStep (cap : Caps P) (t : List (RItem S P V)) (σ : P → V → ℕ) (hdr : IPay S → Hdr) :
    SEv S P → StateT (NSt (projPty cap t σ) (Buffer.fifo chan) × Unit) T (List (Obs S P)) :=
  driven (fun e => List.flatMap obsDown <$>
    step (projPty cap t σ) (Buffer.fifo chan) hdr cap.mal e) (trProj cap)

/-- **The network of the projected parties**, driven by the events of the distributed
system. -/
def projNet (cap : Caps P) (t : List (RItem S P V)) (σ : P → V → ℕ) (hdr : IPay S → Hdr) :
    SysH T (NSt (projPty cap t σ) (Buffer.fifo chan) × Unit) (SEv S P) (List (Obs S P)) :=
  ⟨((sucSys (projPty cap t σ) (Buffer.fifo chan) hdr cap.mal).init, ()), projStep cap t σ hdr⟩

/-- The distributed system of the projections of the residual `t` at the events with a
counterpart in SUC. -/
def distFrag (cap : Caps P) (t : List (RItem S P V)) (σ : P → V → ℕ) :
    SysH T (DSt S P V) (SEv S P) (List (Obs S P)) :=
  ⟨(distSysR cap t σ).init, fun e => DSt.step cap (e.toCEv cap)⟩

/-- The program sends no handover to a malicious party. -/
def NoResTo (cap : Caps P) (l : List (LAct S P V)) : Prop :=
  ∀ r m, LAct.lsend r m ∈ l → cap.mal r = true → ∀ σ, IPay.isRes (m σ) = false

/-- The relation between a state of the distributed system and a state of the network of the
projected parties: the honest parties and the queues agree, no channel is cut, a malicious
party has no message in flight, and no handover is in flight or will be sent to a malicious
party. -/
structure ProjRel (cap : Caps P) {t : List (RItem S P V)} {σ : P → V → ℕ} (d : DSt S P V)
    (n : NSt (T := T) (projPty cap t σ) (Buffer.fifo chan) × Unit) : Prop where
  /-- The honest parties agree. -/
  st : ∀ p, cap.mal p = false →
    n.1.st p = (⟨d.prog p, d.store p, fun q => d.inbox (q, p)⟩ : LSt S P V)
  /-- The queues agree. -/
  held : ∀ ch : P × P, n.1.held ch = (d.queue ch).map fun m => (ch.1, ch.2, m)
  /-- No channel is cut. -/
  cut : ∀ ch, d.cut ch = false
  /-- A malicious party has no message in flight. -/
  malq : ∀ s r, cap.mal s = true → d.queue (s, r) = []
  /-- No handover to a malicious party is in flight. -/
  resq : ∀ s r, cap.mal r = true → ∀ m ∈ d.queue (s, r), IPay.isRes m = false
  /-- No program sends a handover to a malicious party. -/
  prog : ∀ p, NoResTo cap (d.prog p)

omit [DecidableEq P] in
/-- The observations of an activation of a projected party are not observations of the
distributed system. -/
theorem flatMap_obsDown_sent (p : P) (l : List (P × IPay S)) (hdr : IPay S → Hdr) :
    (l.map (fun q : P × IPay S => (NObs.sent p q.1 (hdr q.2) : NObs P (IPay S) Hdr Empty))).flatMap
      (obsDown (S := S)) = [] := by
  simp [List.flatMap_map, obsDown]

omit [DecidableEq P] in
/-- The outputs of a projected party are not observations of the distributed system. -/
theorem flatMap_obsDown_out (p : P) (l : List Empty) :
    (l.map (NObs.out p : Empty → NObs P (IPay S) Hdr Empty)).flatMap (obsDown (S := S)) = [] := by
  simp [List.flatMap_map, obsDown]

variable [LawfulMonad T]

/-- A step of a party in the driven network of the projected parties. -/
theorem projStep_step (cap : Caps P) (t : List (RItem S P V)) (σ : P → V → ℕ)
    (hdr : IPay S → Hdr) (p : P) (n : NSt (projPty cap t σ) (Buffer.fifo chan)) :
    (projStep cap t σ hdr (.step p)).run (n, ()) =
      if cap.mal p then pure ([], (n, ()))
      else (lstep cap.mal).run (n.st p) >>= fun r =>
        pure ([], ((⟨Function.update n.st p r.2,
          sendAll (Buffer.fifo chan) p r.1.1 n.held⟩ : NSt (projPty cap t σ) _), ())) := by
  rw [projStep, driven_run]
  simp only [trProj, runList, StateT.run_bind, StateT.run_map, StateT.run_pure, step_input]
  split <;> simp [activate, projPty, lparty, flatMap_obsDown_sent, flatMap_obsDown_out]

omit [DecidableEq V] [LawfulMonad T] in
/-- The first-in-first-out buffer of the channels after the messages `l` of the sender `p`. -/
theorem sendAll_fifo_chan {Msg : Type} (p : P) (l : List (P × Msg))
    (b : P × P → List (P × P × Msg)) (ch : P × P) :
    sendAll (Buffer.fifo chan) p l b ch =
      b ch ++ if ch.1 = p then (l.filter fun q => q.1 = ch.2).map (fun q => (p, q.1, q.2))
        else [] := by
  induction l generalizing b with
  | nil => simp [sendAll_fifo_nil]
  | cons q l ih =>
    rw [sendAll_fifo_cons, ih]
    grind [chan, Function.update_apply]

omit [LawfulMonad T] in
/-- The projection relation after an activation of the honest party `p` with the state `L'` and
the messages `msgs`. -/
theorem projRel_step_mk {cap : Caps P} {t : List (RItem S P V)} {σ : P → V → ℕ}
    {d d' : DSt S P V} {n : NSt (projPty cap t σ) (Buffer.fifo chan)}
    (hr : ProjRel cap d (n, ())) {p : P} (hp : cap.mal p = false) {L' : LSt S P V}
    {msgs : List (P × IPay S)}
    (hprog : d'.prog = Function.update d.prog p L'.prog)
    (hstore : d'.store = Function.update d.store p L'.store)
    (hinbox : ∀ q q', d'.inbox (q', q) = if q = p then L'.inbox q' else d.inbox (q', q))
    (hqueue : ∀ ch : P × P, d'.queue ch =
      d.queue ch ++ if ch.1 = p then (msgs.filter fun q => q.1 = ch.2).map (·.2) else [])
    (hcut : d'.cut = d.cut) (hk : ∀ a ∈ L'.prog, a ∈ d.prog p)
    (hmsgs : ∀ q ∈ msgs, cap.mal q.1 = true → IPay.isRes q.2 = false) :
    ProjRel cap d' ((⟨Function.update n.st p L', sendAll (Buffer.fifo chan) p msgs n.held⟩ :
      NSt (projPty cap t σ) (Buffer.fifo chan)), ()) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    by_cases hqp : q = p
    · subst hqp
      refine (Function.update_self q _ n.st).trans ?_
      simp only [hprog, hstore, hinbox, Function.update_self, ↓reduceIte]
      rfl
    · refine (Function.update_of_ne hqp _ n.st).trans ((hr.st q hq).trans ?_)
      simp only [hprog, hstore, hinbox, Function.update_of_ne hqp, hqp, ↓reduceIte]
      rfl
  · intro ch
    have h1 : n.held ch = (d.queue ch).map fun m => (ch.1, ch.2, m) := hr.held ch
    refine (sendAll_fifo_chan p msgs n.held ch).trans ?_
    rw [hqueue, h1, List.map_append]
    congr 1
    split_ifs with h
    · rw [List.map_map]
      refine List.map_congr_left fun q hq => ?_
      simp only [List.mem_filter, decide_eq_true_eq] at hq
      simp [h, hq.2]
    · rfl
  · intro ch
    rw [hcut]
    exact hr.cut ch
  · intro s r hs
    have hsp : s ≠ p := by grind
    rw [hqueue]
    simp [hr.malq s r hs, hsp]
  · intro s r hr' m hm
    rw [hqueue, List.mem_append] at hm
    rcases hm with hm | hm
    · exact hr.resq s r hr' m hm
    · split_ifs at hm with hsp
      · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hm
        obtain ⟨q, ⟨hq, hq1⟩, rfl⟩ := hm
        exact hmsgs q hq (hq1 ▸ hr')
      · simp at hm
  · intro q r m hm hr' σ'
    rw [hprog] at hm
    by_cases hqp : q = p
    · subst hqp
      rw [Function.update_self] at hm
      exact hr.prog q r m (hk _ hm) hr' σ'
    · rw [Function.update_of_ne hqp] at hm
      exact hr.prog q r m hm hr' σ'

omit [LawfulMonad T] in
/-- The projection relation after an activation of the honest party `p` that changes no
state. -/
theorem projRel_step_same {cap : Caps P} {t : List (RItem S P V)} {σ : P → V → ℕ}
    {d : DSt S P V} {n : NSt (projPty cap t σ) (Buffer.fifo chan)}
    (hr : ProjRel cap d (n, ())) {p : P} (hp : cap.mal p = false) :
    ProjRel cap d ((⟨Function.update n.st p
        (⟨d.prog p, d.store p, fun q => d.inbox (q, p)⟩ : LSt S P V),
      sendAll (Buffer.fifo chan) p [] n.held⟩ : NSt (projPty cap t σ) (Buffer.fifo chan)), ()) := by
  refine projRel_step_mk hr hp ?_ ?_ ?_ ?_ rfl ?_ ?_
  · exact (Function.update_eq_self p d.prog).symm
  · exact (Function.update_eq_self p d.store).symm
  · intro q q'
    split_ifs with h <;> simp [h]
  · intro ch
    simp
  · exact fun a ha => ha
  · simp

omit [DecidableEq V] [LawfulMonad T] in
/-- The selections of a branch that reach a receiver. -/
theorem filter_map_dedup_sel {Msg : Type} (sel : List P) (pay : Msg) (b : P) :
    ((sel.dedup.map fun r => (r, pay)).filter fun q => q.1 = b).map (·.2) =
      if b ∈ sel then [pay] else [] := by
  have key : ∀ l : List P, l.Nodup →
      ((l.map fun r => (r, pay)).filter fun q => q.1 = b).map (·.2) =
        if b ∈ l then [pay] else [] := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      have := ih hl.of_cons
      grind [List.nodup_cons]
  simpa using key sel.dedup sel.nodup_dedup

/-- The projection relation at a step of a party. -/
theorem projRel_step (cap : Caps P) {t : List (RItem S P V)} {σ : P → V → ℕ}
    (hdr : IPay S → Hdr) {d : DSt S P V} {n : NSt (projPty cap t σ) (Buffer.fifo chan) × Unit}
    (hr : ProjRel cap d n) (p : P) :
    ∃ (ι : Type) (m : T ι) (o : ι → List (Obs S P)) (t' : ι → DSt S P V)
      (u' : ι → NSt (projPty cap t σ) (Buffer.fifo chan) × Unit),
      d.pstep cap p = m >>= (fun i => pure (o i, t' i)) ∧
      (projStep cap t σ hdr (.step p)).run n = m >>= (fun i => pure (o i, u' i)) ∧
      ∀ i, ProjRel cap (t' i) (u' i) := by
  obtain ⟨n, ⟨⟩⟩ := n
  rw [projStep_step]
  by_cases hp : cap.mal p = true
  · have hX : d.pstep cap p = pure ([], d) := by simp [DSt.pstep, hp]
    rw [hX]
    simp only [hp, ↓reduceIte]
    exact stepRelH_pure _ hr
  · have hp' : cap.mal p = false := by simpa using hp
    have hst : n.st p = (⟨d.prog p, d.store p, fun q => d.inbox (q, p)⟩ : LSt S P V) :=
      hr.st p hp'
    simp only [hp]
    rw [hst]
    rcases hprog : d.prog p with _ | ⟨a, k⟩
    · have hX : d.pstep cap p = pure ([], d) := by simp [DSt.pstep, hp, hprog]
      rw [hX]
      simp only [lstep, StateT.run, pure_bind]
      rw [← hprog]
      exact stepRelH_pure _ (projRel_step_same hr hp')
    · have hk : ∀ b ∈ k, b ∈ d.prog p := fun b hb => hprog ▸ List.mem_cons_of_mem _ hb
      rcases a with ⟨s, a, x⟩ | ⟨r, m⟩ | ⟨q, x⟩ | ⟨b, sel, j⟩ | ⟨q, j⟩
      · refine ⟨ℕ, S.place s (a (d.store p)), fun _ => [],
          fun v => { d with prog := Function.update d.prog p k,
                            store := bindAt d.store p (some x) v },
          fun v => ((⟨Function.update n.st p
              (⟨k, Function.update (d.store p) x v, fun q => d.inbox (q, p)⟩ : LSt S P V),
            sendAll (Buffer.fifo chan) p [] n.held⟩ :
            NSt (projPty cap t σ) (Buffer.fifo chan)), ()), ?_, ?_,
          fun v => projRel_step_mk hr hp' rfl rfl ?_ ?_ rfl hk ?_⟩
        · simp [DSt.pstep, hp, hprog]
        · simp [lstep, StateT.run]
        · intro q q'
          by_cases h : q = p
          · subst h
            simp
          · simp [h]
        · intro ch
          simp
        · simp
      · have hX : d.pstep cap p = pure ([], { d with
            prog := Function.update d.prog p k,
            queue := Function.update d.queue (p, r) (d.queue (p, r) ++ [m (d.store p)]) }) := by
          simp [DSt.pstep, hp, hprog]
        rw [hX]
        simp only [lstep, StateT.run, pure_bind]
        refine stepRelH_pure _ (projRel_step_mk hr hp' rfl ?_ ?_ ?_ rfl hk ?_)
        · exact (Function.update_eq_self p d.store).symm
        · intro q q'
          by_cases h : q = p
          · subst h
            simp
          · simp [h]
        · intro ch
          grind [Function.update_apply]
        · intro q hq hq'
          simp only [List.mem_singleton] at hq
          subst hq
          exact hr.prog p r m (hprog ▸ List.mem_cons_self) hq' _
      · rcases hib : d.inbox (q, p) with _ | ⟨m, ms⟩
        · have hX : d.pstep cap p = pure ([], d) := by simp [DSt.pstep, hp, hprog, hib]
          rw [hX]
          simp only [lstep, hib, StateT.run, pure_bind]
          rw [← hprog]
          exact stepRelH_pure _ (projRel_step_same hr hp')
        · have hX : d.pstep cap p = pure ([], { d with
              prog := Function.update d.prog p k,
              store := bindAt d.store p x m.valOf,
              inbox := Function.update d.inbox (q, p) ms }) := by
            simp [DSt.pstep, hp, hprog, hib]
          rw [hX]
          simp only [lstep, hib, StateT.run, pure_bind]
          refine stepRelH_pure _ (projRel_step_mk hr hp' rfl ?_ ?_ ?_ rfl hk ?_)
          · exact bindAt_eq_update _ _ _ _
          · intro q1 q'
            grind [Function.update_apply]
          · intro ch
            simp
          · simp
      · have hX : d.pstep cap p = pure ([], { d with
            prog := Function.update d.prog p (if b (d.store p) then k else k.drop j),
            queue := fun ch => if ch.1 = p ∧ ch.2 ∈ sel then
              d.queue ch ++ [selPay (b (d.store p))] else d.queue ch }) := by
          simp [DSt.pstep, hp, hprog]
        rw [hX]
        simp only [lstep, StateT.run, pure_bind]
        refine stepRelH_pure _ (projRel_step_mk hr hp' rfl ?_ ?_ ?_ rfl ?_ ?_)
        · exact (Function.update_eq_self p d.store).symm
        · intro q q'
          by_cases h : q = p
          · subst h
            simp
          · simp [h]
        · intro ch
          rw [filter_map_dedup_sel]
          grind
        · intro a ha
          split_ifs at ha
          · exact hk a ha
          · exact hk a (List.mem_of_mem_drop ha)
        · intro q hq _
          simp only [List.mem_map] at hq
          obtain ⟨_, _, rfl⟩ := hq
          rfl
      · by_cases hq : cap.mal q = true
        · have hX : d.pstep cap p = pure ([], d) := by simp [DSt.pstep, hp, hprog, hq]
          rw [hX]
          simp only [lstep, hq, ↓reduceIte, StateT.run, pure_bind]
          rw [← hprog]
          exact stepRelH_pure _ (projRel_step_same hr hp')
        · rcases hib : d.inbox (q, p) with _ | ⟨m, ms⟩
          · have hX : d.pstep cap p = pure ([], d) := by simp [DSt.pstep, hp, hprog, hq, hib]
            rw [hX]
            simp only [lstep, hq, hib, ↓reduceIte, Bool.false_eq_true, StateT.run, pure_bind]
            rw [← hprog]
            exact stepRelH_pure _ (projRel_step_same hr hp')
          · have hX : d.pstep cap p = pure ([], { d with
                prog := Function.update d.prog p (if m.valOf = 0 then k.drop j else k),
                inbox := Function.update d.inbox (q, p) ms }) := by
              simp [DSt.pstep, hp, hprog, hq, hib]
            rw [hX]
            simp only [lstep, hq, hib, ↓reduceIte, Bool.false_eq_true, StateT.run, pure_bind]
            refine stepRelH_pure _ (projRel_step_mk hr hp' rfl ?_ ?_ ?_ rfl ?_ ?_)
            · exact (Function.update_eq_self p d.store).symm
            · intro q1 q'
              grind [Function.update_apply]
            · intro ch
              simp
            · intro a ha
              split_ifs at ha
              · exact hk a (List.mem_of_mem_drop ha)
              · exact hk a ha
            · simp

/-- The projection relation at a delivery. -/
theorem projRel_deliver (cap : Caps P) {t : List (RItem S P V)} {σ : P → V → ℕ}
    (hdr : IPay S → Hdr) {d : DSt S P V} {n : NSt (projPty cap t σ) (Buffer.fifo chan) × Unit}
    (hr : ProjRel cap d n) (s r : P) :
    ∃ (ι : Type) (m : T ι) (o : ι → List (Obs S P)) (t' : ι → DSt S P V)
      (u' : ι → NSt (projPty cap t σ) (Buffer.fifo chan) × Unit),
      (DSt.step cap ((SEv.deliver s r : SEv S P).toCEv cap)).run d =
        m >>= (fun i => pure (o i, t' i)) ∧
      (projStep cap t σ hdr (.deliver s r)).run n = m >>= (fun i => pure (o i, u' i)) ∧
      ∀ i, ProjRel cap (t' i) (u' i) := by
  obtain ⟨n, ⟨⟩⟩ := n
  have hh : n.held (s, r) = (d.queue (s, r)).map fun m => (s, r, m) := hr.held (s, r)
  have hc := hr.cut (s, r)
  rcases hq : d.queue (s, r) with _ | ⟨m, ms⟩
  · have hX : (DSt.step cap ((SEv.deliver s r : SEv S P).toCEv cap)).run d = pure ([], d) := by
      simp only [SEv.toCEv]
      split <;> simp [DSt.step, DSt.take, StateT.run, *]
    have hY : (projStep cap t σ hdr (.deliver s r)).run (n, ()) = pure ([], (n, ())) := by
      rw [projStep, driven_run]
      simp only [trProj, runList, StateT.run_bind, StateT.run_map, StateT.run_pure,
        step_deliver_fifo]
      simp [hh, hq]
    rw [hX, hY]
    exact stepRelH_pure _ hr
  · by_cases hm : cap.mal r = true
    · have hres := hr.resq s r hm m (by simp [hq])
      have hX : (DSt.step cap ((SEv.deliver s r : SEv S P).toCEv cap)).run d =
          pure ([.saw s r m], { d with
            queue := Function.update d.queue (s, r) ms,
            inbox := Function.update d.inbox (s, r) (d.inbox (s, r) ++ [m]) }) := by
        simp [SEv.toCEv, DSt.step, DSt.take, hc, hq, StateT.run, hm, hres]
      have hY : (projStep cap t σ hdr (.deliver s r)).run (n, ()) =
          pure ([.saw s r m], ((⟨n.st, Function.update n.held (s, r) (n.held (s, r)).tail⟩ :
            NSt (projPty cap t σ) (Buffer.fifo chan)), ())) := by
        rw [projStep, driven_run]
        simp only [trProj, runList, StateT.run_bind, StateT.run_map, StateT.run_pure,
          step_deliver_fifo]
        simp [hh, hq, hm, obsDown]
      rw [hX, hY]
      refine stepRelH_pure _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · grind [ProjRel]
      · grind [ProjRel, Function.update_apply]
      · grind [ProjRel]
      · grind [ProjRel, Function.update_apply]
      · grind [ProjRel, Function.update_apply]
      · grind [ProjRel]
    · have hst : n.st r = (⟨d.prog r, d.store r, fun q => d.inbox (q, r)⟩ : LSt S P V) :=
        hr.st r (by simpa using hm)
      have hX : (DSt.step cap ((SEv.deliver s r : SEv S P).toCEv cap)).run d =
          pure ([], { d with
            queue := Function.update d.queue (s, r) ms,
            inbox := Function.update d.inbox (s, r) (d.inbox (s, r) ++ [m]) }) := by
        simp [SEv.toCEv, DSt.step, DSt.take, hc, hq, StateT.run, hm]
      have hY : (projStep cap t σ hdr (.deliver s r)).run (n, ()) =
          pure ([], ((⟨Function.update n.st r (⟨d.prog r, d.store r,
              Function.update (fun q => d.inbox (q, r)) s (d.inbox (s, r) ++ [m])⟩ : LSt S P V),
            Function.update n.held (s, r) (n.held (s, r)).tail⟩ :
            NSt (projPty cap t σ) (Buffer.fifo chan)), ())) := by
        rw [projStep, driven_run]
        simp only [trProj, runList, StateT.run_bind, StateT.run_map, StateT.run_pure,
          step_deliver_fifo]
        simp [hh, hq, hm, activate, projPty, lparty, hst, StateT.run, sendAll_fifo_nil]
      rw [hX, hY]
      refine stepRelH_pure _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp
        have hp' : n.st p = (⟨d.prog p, d.store p, fun q => d.inbox (q, p)⟩ : LSt S P V) :=
          hr.st p hp
        by_cases hpr : p = r
        · subst hpr
          refine (Function.update_self p _ n.st).trans ?_
          congr 1
          funext q
          by_cases hqs : q = s <;> simp [hqs]
        · refine (Function.update_of_ne hpr _ n.st).trans (hp'.trans ?_)
          congr 1
          funext q
          simp [hpr]
      · grind [ProjRel, Function.update_apply]
      · grind [ProjRel]
      · grind [ProjRel, Function.update_apply]
      · grind [ProjRel, Function.update_apply]
      · grind [ProjRel]

/-- The projection relation at an injection. -/
theorem projRel_inject (cap : Caps P) {t : List (RItem S P V)} {σ : P → V → ℕ}
    (hdr : IPay S → Hdr) {d : DSt S P V} {n : NSt (projPty cap t σ) (Buffer.fifo chan) × Unit}
    (hr : ProjRel cap d n) (s r : P) (m : IPay S) :
    ∃ (ι : Type) (m' : T ι) (o : ι → List (Obs S P)) (t' : ι → DSt S P V)
      (u' : ι → NSt (projPty cap t σ) (Buffer.fifo chan) × Unit),
      (DSt.step cap (.inject s r m)).run d = m' >>= (fun i => pure (o i, t' i)) ∧
      (projStep cap t σ hdr (.inject s r m)).run n = m' >>= (fun i => pure (o i, u' i)) ∧
      ∀ i, ProjRel cap (t' i) (u' i) := by
  obtain ⟨n, ⟨⟩⟩ := n
  have hX : (DSt.step cap (.inject s r m)).run d = pure (if cap.mal s then
      ([], { d with inbox := Function.update d.inbox (s, r) (d.inbox (s, r) ++ [m]) })
      else ([], d)) := rfl
  have hh : n.held (s, r) = (d.queue (s, r)).map fun m => (s, r, m) := hr.held (s, r)
  by_cases hs : cap.mal s = true
  · by_cases hm : cap.mal r = true
    · have hY : (projStep cap t σ hdr (.inject s r m)).run (n, ()) = pure ([], (n, ())) := by
        rw [projStep, driven_run]
        simp [trProj, runList, hs, hm]
      rw [hX, hY]
      simp only [hs, ↓reduceIte]
      refine stepRelH_pure _ ⟨?_, hr.held, hr.cut, hr.malq, hr.resq, hr.prog⟩
      intro p hp
      have hpr : p ≠ r := by grind
      refine (hr.st p hp).trans ?_
      congr 1
      funext q
      simp [hpr]
    · have hq := hr.malq s r hs
      have hst : n.st r = (⟨d.prog r, d.store r, fun q => d.inbox (q, r)⟩ : LSt S P V) :=
        hr.st r (by simpa using hm)
      have hY : (projStep cap t σ hdr (.inject s r m)).run (n, ()) =
          pure ([], ((⟨Function.update n.st r (⟨d.prog r, d.store r,
              Function.update (fun q => d.inbox (q, r)) s (d.inbox (s, r) ++ [m])⟩ : LSt S P V),
            Function.update n.held (s, r) []⟩ :
            NSt (projPty cap t σ) (Buffer.fifo chan)), ())) := by
        rw [projStep, driven_run]
        simp only [trProj, runList, hs, hm, StateT.run_bind, StateT.run_map, StateT.run_pure,
          step_inject, step_deliver_fifo, Bool.not_false, Bool.and_self, ↓reduceIte]
        simp [hh, hq, hm, obsDown, activate, projPty, lparty, hst, StateT.run,
          sendAll_nil, Buffer.fifo, chan]
      rw [hX, hY]
      simp only [hs, ↓reduceIte]
      refine stepRelH_pure _ ⟨?_, ?_, hr.cut, hr.malq, hr.resq, hr.prog⟩
      · intro p hp
        have hp' : n.st p = (⟨d.prog p, d.store p, fun q => d.inbox (q, p)⟩ : LSt S P V) :=
          hr.st p hp
        by_cases hpr : p = r
        · subst hpr
          refine (Function.update_self p _ n.st).trans ?_
          congr 1
          funext q
          by_cases hqs : q = s <;> simp [hqs]
        · refine (Function.update_of_ne hpr _ n.st).trans (hp'.trans ?_)
          congr 1
          funext q
          simp [hpr]
      · intro ch
        have := hr.held ch
        grind [Function.update_apply]
  · have hY : (projStep cap t σ hdr (.inject s r m)).run (n, ()) = pure ([], (n, ())) := by
      rw [projStep, driven_run]
      simp [trProj, runList, hs]
    rw [hX, hY]
    simp only [hs]
    exact stepRelH_pure _ hr

/-- **The step relation between the distributed system of the projections and the network of
the projected parties** (the SUC network of Canetti, Cohen, Lindell, CRYPTO 2015, at the
first-in-first-out buffer of the channels), at the events with a counterpart in SUC. -/
theorem stepRelH_distFrag_projNet (cap : Caps P) (t : List (RItem S P V)) (σ : P → V → ℕ)
    (hdr : IPay S → Hdr) :
    StepRelH (distFrag cap t σ) (projNet cap t σ hdr) (ProjRel cap) := by
  rintro d n e hr
  rcases e with p | ⟨s, r⟩ | ⟨s, r, m⟩
  · exact projRel_step cap hdr hr p
  · exact projRel_deliver cap hdr hr s r
  · exact projRel_inject cap hdr hr s r m

omit [LawfulMonad T] in
/-- The initial states are related when no program sends a handover to a malicious party. -/
theorem projRel_init (cap : Caps P) (t : List (RItem S P V)) (σ : P → V → ℕ)
    (hdr : IPay S → Hdr) (ht : ∀ p, NoResTo cap (rproj p t)) :
    ProjRel cap (distFrag cap t σ).init (projNet cap t σ hdr).init := by
  constructor <;> simp [distFrag, projNet, sucSys, projPty, lparty, Buffer.fifo, ht]

/-- **The distributed system of the projections is observationally equal to the SUC network of
the projected parties** at the first-in-first-out buffer of the channels, driven by the
translation of events, when no program sends a handover to a malicious party. -/
theorem distFrag_obsEq_projNet (cap : Caps P) (t : List (RItem S P V)) (σ : P → V → ℕ)
    (hdr : IPay S → Hdr) (ht : ∀ p, NoResTo cap (rproj p t)) :
    ObsEqH (distFrag cap t σ) (projNet cap t σ hdr) :=
  obsEqH_of_stepRelH (projRel_init cap t σ hdr ht) (stepRelH_distFrag_projNet cap t σ hdr)

omit [LawfulMonad T] [DecidableEq V] in
/-- The projections of a choreography without a handover to a malicious party send no handover
to a malicious party. -/
theorem noResTo_rproj_act (cap : Caps P) (c : List (CAct S P V))
    (hc : ∀ q r s, CAct.xfer q r s ∈ c → cap.mal r = false) (p : P) :
    NoResTo cap (rproj p (c.map .act)) := by
  intro r m hm hr σ
  simp only [rproj, List.mem_flatMap, List.mem_map] at hm
  obtain ⟨_, ⟨a, ha, rfl⟩, hm⟩ := hm
  cases a <;> grind [RItem.lproj, CAct.lproj, IPay.isRes]

/-- **The distributed system of the projections of a choreography is observationally equal to
the SUC network of its parties** at the first-in-first-out buffer of the channels, when the
choreography hands no footprint over to a malicious party. -/
theorem distFrag_obsEq_projNet_act (cap : Caps P) (c : List (CAct S P V)) (σ : P → V → ℕ)
    (hdr : IPay S → Hdr) (hc : ∀ q r s, CAct.xfer q r s ∈ c → cap.mal r = false) :
    ObsEqH (distFrag cap (c.map .act) σ) (projNet cap (c.map .act) σ hdr) :=
  distFrag_obsEq_projNet cap _ σ hdr (noResTo_rproj_act cap c hc)

end Projection

/-! ## The classical instance and SUC emulation -/

section Classical

open CatCrypt.Crypto.UCConcrete
open scoped ENNReal

variable {P V Hdr : Type} [DecidableEq P] [DecidableEq V]

/-- The projection into the SUC network at the classical instance: the distributed system of
the projections realizes the network of the projected parties at distance `0`. -/
theorem cDistFrag_realizes_projNet (cap : Caps P) (t : List (RItem cSig P V)) (σ : P → V → ℕ)
    (hdr : IPay cSig → Hdr) (ht : ∀ p, NoResTo cap (rproj p t)) :
    UCTransparent.Realizes (distFrag cap t σ).toSys (projNet cap t σ hdr).toSys
      (fun _ _ => 0) :=
  realizes_of_stepRelH (projRel_init cap t σ hdr ht) (stepRelH_distFrag_projNet cap t σ hdr)

variable {P' Msg Msg' Hdr' In Out K : Type} [DecidableEq P']

/-- The public part of an event of the network: the input of an honest party is hidden. -/
def NEv.pub (cor : P → Bool) : NEv P Msg In K → NEv P Msg (Option In) K
  | .input p i => .input p (if cor p then some i else none)
  | .deliver k => .deliver k
  | .inject s r m => .inject s r m

/-- The observation is directed to the adversary: a header, the content received by a
corrupted party, or the output of a corrupted party. -/
def NObs.isAdv (cor : P → Bool) : NObs P Msg Hdr Out → Bool
  | .out p _ => cor p
  | _ => true

/-- The public view of the network with the corrupted parties `cor`: events with equal public
parts, and observations with equal parts directed to the adversary. -/
def sucView (cor : P → Bool) : UCTransparent.PubView (NEv P Msg In K) (List (NObs P Msg Hdr Out)) :=
  UCTransparent.PubView.ofProj (NEv.pub cor) (List.filter (NObs.isAdv cor))

/-- **SUC emulation** (Canetti, Cohen, Lindell, CRYPTO 2015): the network of the parties `π`
realizes the network of the parties `φ`, the ideal protocol with its functionality as a party,
behind a simulator `Sim` over the ideal network, with the concrete bound `bound`. The buffers,
the headers and the corrupted parties of the two networks are parameters; SUC takes the multiset
buffer `Buffer.bag`. `SUCEmulates.toUC` (module `SUCtoUC`) gives realization by the network over the
session router from SUC emulation. -/
def SUCEmulates (π : P → Party SPComp P Msg In Out) (buf : Buffer (P × P × Msg))
    (hdr : Msg → Hdr) (cor : P → Bool) (φ : P' → Party SPComp P' Msg' In Out)
    (buf' : Buffer (P' × P' × Msg')) (hdr' : Msg' → Hdr') (cor' : P' → Bool)
    (Sim : UCTransparent.Simulator (NEv P Msg In buf.K) (List (NObs P Msg Hdr Out))
      (NEv P' Msg' In buf'.K) (List (NObs P' Msg' Hdr' Out)) (sucView cor) (sucView cor'))
    (bound : (ζ : Type) → Env (UCTransparent.Strat ζ (NEv P Msg In buf.K)
      (List (NObs P Msg Hdr Out))) ζ → ℝ≥0∞) : Prop :=
  UCTransparent.RealizesSim (sucSys π buf hdr cor).toSys (sucSys φ buf' hdr' cor').toSys Sim
    bound

/-- A network emulates itself behind the identity simulator at distance `0`. -/
theorem SUCEmulates.refl (π : P → Party SPComp P Msg In Out) (buf : Buffer (P × P × Msg))
    (hdr : Msg → Hdr) (cor : P → Bool) :
    SUCEmulates π buf hdr cor π buf hdr cor (UCTransparent.Simulator.id _ _ _) (fun _ _ => 0) :=
  fun _ => DistC.refl _

end Classical

end CatCrypt.Crypto.Choreography.SUC
