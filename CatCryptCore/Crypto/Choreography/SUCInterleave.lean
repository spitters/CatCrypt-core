/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.SUCtoUC
public import CatCryptCore.Crypto.UCMonad.ITreeInterleave

/-!
# SUC and UC emulation for networks of bounded party trees

A network of parties given as bounded interaction trees runs under a schedule as one bounded tree
(`UCMonad.ITreeInterleave.interleave`), and that run is the run of the schedule in the SUC
network of the tree parties at the first-in-first-out buffer of the channels. This module
composes that translation with SUC emulation (`SUCEmulates`) and with the passage from SUC to
UC emulation (`SUCEmulates.toUC`, `suc_implies_uc`).

SUC emulation bounds the view of an environment, which consists of the observations of the
network. The party `treeParty` of a tree gives no output, so the result of a tree is not an
observation; the party `treePartyO` gives the result of its tree as its output when the tree
ends, and the composite is stated for it.

## Main definitions

* `Buffer.Route.ofHom`: the route of a morphism of buffers, with a trivial table.
* `treePartyO`: the SUC party of a tree that outputs the result of the tree.
* `resultsOf`: the results of the parties read from the observations of the network.
* `schedStrat`: the environment that plays a fixed schedule and collects the observations.

## Main results

* `treePartyO_suc_implies_uc`: SUC emulation by a network of tree parties gives UC emulation
  at the buffer of sessions.
* `SUCEmulates.toFifo`: SUC emulation at the multiset buffer gives realization by the network
  at the first-in-first-out buffer of the same classes.
* `view_schedStrat`: the view of the schedule environment is the run of the schedule.
* `flattenAll_interleave_eq_resultsOf`: the run of the interleaved tree is the results read
  from the observations of the network of the parties `treePartyO`.
* `interleave_gap_le`: SUC emulation by the network of the parties `treePartyO` bounds the
  distance between the run of the interleaved tree and the run of the simulator over the ideal
  network under the same schedule.

## References

* R. Canetti, A. Cohen, Y. Lindell, *A Simpler Variant of Universally Composable Security for
  Standard Multiparty Computation*, CRYPTO 2015 (IACR ePrint 2014/553).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.SUC

open CatCrypt.Core CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.Choreography.Instr CatCrypt.Crypto.Choreography.Instr.Conc
open UCMonad.ITreeNUC (EventSig emptyEvSig)
open UCMonad.ITreeGNUC UCMonad.ITreeInterleave
open scoped ENNReal

/-! ## The route of a morphism of buffers -/

/-- The route of a morphism of buffers: the table is trivial and the translation of addresses
is that of the morphism. -/
def Buffer.Route.ofHom {P Msg Hdr : Type} {b₁ b₂ : Buffer (P × P × Msg)} (φ : b₁.Hom b₂)
    (hdr : Msg → Hdr) : b₁.Route b₂ hdr where
  κ := Unit
  key _ := ()
  st := φ.st
  adr _ := φ.adr
  ins _ _ := ()
  rem _ _ := ()
  empty := φ.empty
  insert_st s r m b := φ.insert (s, r, m) b
  insert_key _ _ _ _ := rfl
  held := φ.held
  remove_st b k _ _ := φ.remove k b
  remove_key _ _ _ _ := rfl
  rem_none _ _ _ := rfl

/-! ## Direct instances at tree parties -/

section Direct

variable {P Msg Hdr α P' Msg' Hdr' Out : Type} [DecidableEq P] [DecidableEq P']

/-- **SUC emulation gives realization by the first-in-first-out network** (composition lemma):
SUC emulation at the multiset buffer of the classes `c` gives realization by the network at the
first-in-first-out buffer of the same classes, behind the absorbing hybrid of the inclusion
composed with the simulator. -/
theorem SUCEmulates.toFifo {C In : Type} [DecidableEq C] {π : P → Party SPComp P Msg In Out}
    {hdr : Msg → Hdr} {cor : P → Bool} (c : P × P × Msg → C)
    {φ : P' → Party SPComp P' Msg' In Out} {buf' : Buffer (P' × P' × Msg')}
    {hdr' : Msg' → Hdr'} {cor' : P' → Bool}
    {Sim : UCTransparent.Simulator (NEv P Msg In (Buffer.bag c).K) (List (NObs P Msg Hdr Out))
      (NEv P' Msg' In buf'.K) (List (NObs P' Msg' Hdr' Out)) (sucView cor) (sucView cor')}
    {bound : (ζ : Type) → Env (UCTransparent.Strat ζ (NEv P Msg In (Buffer.bag c).K)
      (List (NObs P Msg Hdr Out))) ζ → ℝ≥0∞}
    (h : SUCEmulates π (Buffer.bag c) hdr cor φ buf' hdr' cor' Sim bound) :
    UCTransparent.RealizesSim (sucSys π (Buffer.fifo c) hdr cor).toSys
      (sucSys φ buf' hdr' cor').toSys
      ((absorbSim (Buffer.Route.ofHom (Buffer.fifoToBag c) hdr) In Out cor).comp Sim)
      (fun ζ Z => bound (ζ × Unit)
        ((absorb (Buffer.Route.ofHom (Buffer.fifoToBag c) hdr) In Out).reduceEnv Z)) :=
  SUCEmulates.toUC (Buffer.Route.ofHom (Buffer.fifoToBag c) hdr) h

end Direct

/-! ## The schedule environment -/

section Sched

variable {E Ob : Type}

/-- **The schedule environment**: it plays the events of the schedule `σ` in order, one at each
activation, and collects the observations. Its state is the remaining schedule and the
observations so far; `e₀` is played when the schedule is exhausted, which does not happen
within its `σ.length` activations. -/
noncomputable def schedStrat (e₀ : E) (σ : List E) :
    UCTransparent.Strat (List E × List Ob) E (List Ob) where
  rounds := σ.length
  init := (σ, [])
  next z := SPComp.pure ((z.1.tail, z.2), z.1.headD e₀)
  obs z o := SPComp.pure (z.1, z.2 ++ o)
  next_noFail _ := SPComp.pure_noFail _
  obs_noFail _ _ := SPComp.pure_noFail _

/-- The loop of the schedule environment of `σ` from a remaining schedule `σ'` and collected
observations `acc` is the run of `σ'`. -/
private theorem map_fst_loop_schedStrat {τ : Type} (X : SysH SPComp τ E (List Ob)) (e₀ : E)
    (σ : List E) (bad : τ → Bool) (σ' : List E) :
    ∀ (acc : List Ob) (s : τ) (b : Bool),
      SPComp.map Prod.fst (UCTransparent.loop X.toSys bad (schedStrat e₀ σ) σ'.length
          ((σ', acc), s, b)) =
        (fun r => (([] : List E), acc ++ r.1)) <$> (runList X.step σ').run s := by
  induction σ' with
  | nil =>
    intro acc s b
    simp [UCTransparent.loop, SPComp.map, runList, Functor.map]
  | cons e σ' ih =>
    intro acc s b
    simp only [List.length_cons, UCTransparent.loop, SPComp.map, SPComp.bind_assoc] at ih ⊢
    change SPComp.bind (SPComp.pure ((σ', acc), e)) _ = _
    simp only [SPComp.pure_bind]
    change SPComp.bind (SPComp.bind ((X.step e).run s) fun q => SPComp.pure q.swap) _ = _
    simp only [SPComp.bind_assoc, SPComp.pure_bind, runList, StateT.run_bind, map_bind]
    change _ = SPComp.bind ((X.step e).run s) _
    congr 1
    funext q
    change SPComp.bind (SPComp.pure (σ', acc ++ q.1)) _ = _
    simp only [SPComp.pure_bind, Prod.fst_swap, ih]
    simp [Functor.map, SPComp.pure_bind, List.append_assoc, Function.comp_def]

/-- **The view of the schedule environment is the run of the schedule**: the collected
observations of the run of `σ` from the initial state. -/
theorem view_schedStrat {τ : Type} (X : SysH SPComp τ E (List Ob)) (e₀ : E) (σ : List E) :
    UCTransparent.view X.toSys (schedStrat e₀ σ) =
      (fun r => (([] : List E), r.1)) <$> (runList X.step σ).run X.init := by
  have h := map_fst_loop_schedStrat X e₀ σ (fun _ => false) σ [] X.init false
  simpa [UCTransparent.view, UCTransparent.run, schedStrat, SysH.toSys] using h

end Sched

/-! ## Tree parties that output their result -/

section Out

variable {T : Type → Type} [Monad T] {P Msg Hdr α : Type}

/-- **The SUC party of a party tree with its result as output.** It acts as `treeParty`, and
the activation in which the tree ends outputs the result of the tree. -/
@[reducible] noncomputable def treePartyO {n : ℕ} (t : ITreeGN T n (chanSig P Msg emptyEvSig) α) :
    Party T P Msg Unit α where
  St := Proc T P Msg emptyEvSig α
  init := .fresh n t
  act x := fun s =>
    match x, s with
    | .inl (), .fresh d t =>
      runToBlock d t none >>= fun r => pure ((r.1, r.2.result.toList), r.2)
    | .inr sm, .fresh d t =>
      runToBlock d t (some sm) >>= fun r => pure ((r.1, r.2.result.toList), r.2)
    | .inr sm, .blocked d k =>
      runToBlock d (k sm) none >>= fun r => pure ((r.1, r.2.result.toList), r.2)
    | _, s => pure (([], []), s)

variable [DecidableEq P]

/-- The results of the parties read from the observations of the network: the first output of
each party. -/
def resultsOf (os : List (NObs P Msg Hdr α)) : P → Option α := fun p =>
  os.findSome? fun
    | .out q a => if q = p then some a else none
    | _ => none

variable [LawfulMonad T]

omit [DecidableEq P] [LawfulMonad T] in
/-- An activation of `treePartyO` is a computation followed by a pure result, in which the
result of the new state is the result of the old state or else the first output. -/
private theorem treePartyO_act_result {n : ℕ} (t : ITreeGN T n (chanSig P Msg emptyEvSig) α)
    (x : Unit ⊕ (P × Msg)) (s : Proc T P Msg emptyEvSig α) [LawfulMonad T] :
    ∃ (β : Type) (m : T β) (f : β → (List (P × Msg) × List α) × Proc T P Msg emptyEvSig α),
      ((treePartyO t).act x).run s = (m >>= fun a => pure (f a)) ∧
        ∀ a, Proc.result (f a).2 = (Proc.result s).or (f a).1.2.head? := by
  have idle : ∀ y : Proc T P Msg emptyEvSig α,
      ∃ (β : Type) (m : T β) (f : β → (List (P × Msg) × List α) × Proc T P Msg emptyEvSig α),
        (pure (([], []), y) : T _) = (m >>= fun a => pure (f a)) ∧
          ∀ a, Proc.result (f a).2 = (Proc.result y).or (f a).1.2.head? := by
    intro y
    refine ⟨Unit, pure (), fun _ => (([], []), y), ?_, ?_⟩
    · simp
    · simp
  have out : ∀ (m : T (List (P × Msg) × Proc T P Msg emptyEvSig α))
      (y : Proc T P Msg emptyEvSig α), Proc.result y = none →
      ∃ (β : Type) (m' : T β) (f : β → (List (P × Msg) × List α) × Proc T P Msg emptyEvSig α),
        (m >>= fun r => pure ((r.1, r.2.result.toList), r.2)) = (m' >>= fun a => pure (f a)) ∧
          ∀ a, Proc.result (f a).2 = (Proc.result y).or (f a).1.2.head? := by
    intro m y hy
    refine ⟨_, m, fun r => ((r.1, r.2.result.toList), r.2), rfl, fun r => ?_⟩
    cases h : r.2.result <;> simp [hy, h]
  rcases x with ⟨⟩ | sm <;> cases s
  case inl.fresh d t => exact out _ _ rfl
  case inr.fresh d t => exact out _ _ rfl
  case inr.blocked d k => exact out _ _ rfl
  all_goals exact idle _

omit [LawfulMonad T] in
/-- The results read from a concatenation of observations. -/
private theorem resultsOf_append (os os' : List (NObs P Msg Hdr α)) (p : P) :
    resultsOf (os ++ os') p = (resultsOf os p).or (resultsOf os' p) := by
  simp [resultsOf, List.findSome?_append]

omit [LawfulMonad T] in
/-- The results read from the observations of one activation of `p`. -/
private theorem resultsOf_activation (hdr : Msg → Hdr) (p q : P) (l : List (P × Msg))
    (as : List α) :
    resultsOf (Msg := Msg) (l.map (fun x => NObs.sent p x.1 (hdr x.2)) ++ as.map (NObs.out p))
        q = if p = q then as.head? else none := by
  have h1 : resultsOf (Msg := Msg)
      (l.map (fun x => (NObs.sent p x.1 (hdr x.2) : NObs P Msg Hdr α))) q = none := by
    unfold resultsOf
    rw [List.findSome?_eq_none_iff]
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
    rfl
  have h2 : resultsOf (as.map (NObs.out p) : List (NObs P Msg Hdr α)) q =
      if p = q then as.head? else none := by
    unfold resultsOf
    split
    · cases as <;> simp [*]
    · simp [List.findSome?_eq_none_iff, *]
  rw [resultsOf_append, h1, h2, Option.none_or]

/-- A step of the network of the parties `treePartyO` with no corrupted party preserves the
agreement of the observed results with the states. -/
private theorem step_treePartyO_results (hdr : Msg → Hdr) {n : ℕ}
    (ts : P → ITreeGN T n (chanSig P Msg emptyEvSig) α)
    (e : NEv P Msg Unit (Buffer.fifo (chan (P := P) (Msg := Msg))).K)
    (s : NSt (fun p => treePartyO (ts p)) (Buffer.fifo chan))
    (os : List (NObs P Msg Hdr α)) (hs : ∀ p, resultsOf os p = Proc.result (s.st p)) :
    ∃ (β : Type) (m : T β)
      (f : β → List (NObs P Msg Hdr α) × NSt (fun p => treePartyO (ts p)) (Buffer.fifo chan)),
      (step (fun p => treePartyO (ts p)) (Buffer.fifo chan) hdr (fun _ => false) e).run s =
          (m >>= fun a => pure (f a)) ∧
        ∀ a p, resultsOf (os ++ (f a).1) p = Proc.result ((f a).2.st p) := by
  have idle : ∃ (β : Type) (m : T β)
      (f : β → List (NObs P Msg Hdr α) × NSt (fun p => treePartyO (ts p)) (Buffer.fifo chan)),
      (pure ([], s) : T _) = (m >>= fun a => pure (f a)) ∧
        ∀ a p, resultsOf (os ++ (f a).1) p = Proc.result ((f a).2.st p) := by
    refine ⟨Unit, pure (), fun _ => ([], s), ?_, ?_⟩
    · simp
    · simp [hs]
  have act : ∀ (p : P) (x : Unit ⊕ (P × Msg))
      (s' : NSt (fun p => treePartyO (ts p)) (Buffer.fifo chan)), s'.st = s.st →
      ∃ (β : Type) (m : T β)
        (f : β → List (NObs P Msg Hdr α) × NSt (fun p => treePartyO (ts p)) (Buffer.fifo chan)),
        activate (fun p => treePartyO (ts p)) (Buffer.fifo chan) hdr p x s' =
            (m >>= fun a => pure (f a)) ∧
          ∀ a p, resultsOf (os ++ (f a).1) p = Proc.result ((f a).2.st p) := by
    intro p x s' hst
    obtain ⟨β, m, f, hf, hres⟩ := treePartyO_act_result (ts p) x (s'.st p)
    refine ⟨β, m, fun a => ((f a).1.1.map (fun q => NObs.sent p q.1 (hdr q.2)) ++
        (f a).1.2.map (NObs.out p),
      ⟨Function.update s'.st p (f a).2, sendAll (Buffer.fifo chan) p (f a).1.1 s'.held⟩), ?_, ?_⟩
    · unfold activate
      rw [hf]
      simp only [bind_assoc, pure_bind]
    · intro a q
      rw [resultsOf_append, resultsOf_activation, hs]
      by_cases h : p = q
      · subst h
        simp [hres a, hst]
      · simp [h, Function.update_of_ne (Ne.symm h), hst]
  cases e with
  | input p i =>
    rw [step_input]
    exact act p (.inl i) s rfl
  | deliver k =>
    unfold step
    dsimp only [StateT.run]
    split
    · exact idle
    · simp only [Bool.false_eq_true, ite_false]
      exact act _ _ _ rfl
  | inject a r m =>
    rw [step_inject]
    exact idle

/-- After a schedule from a state whose results agree with observations `os`, the results read
after `os` are the results in the states. -/
private theorem runList_treePartyO_resultsOf_aux (hdr : Msg → Hdr) {n : ℕ}
    (ts : P → ITreeGN T n (chanSig P Msg emptyEvSig) α)
    (es : List (NEv P Msg Unit (Buffer.fifo (chan (P := P) (Msg := Msg))).K)) :
    ∀ (s : NSt (fun p => treePartyO (ts p)) (Buffer.fifo chan))
      (os : List (NObs P Msg Hdr α)), (∀ p, resultsOf os p = Proc.result (s.st p)) →
      (fun r => resultsOf (os ++ r.1)) <$>
          (runList (step (fun p => treePartyO (ts p)) (Buffer.fifo chan) hdr
            (fun _ => false)) es).run s =
        (fun r => fun p => Proc.result (r.2.st p)) <$>
          (runList (step (fun p => treePartyO (ts p)) (Buffer.fifo chan) hdr
            (fun _ => false)) es).run s := by
  induction es with
  | nil =>
    intro s os hs
    simp [runList, funext hs]
  | cons e es ih =>
    intro s os hs
    obtain ⟨β, m, f, hf, hinv⟩ := step_treePartyO_results hdr ts e s os hs
    simp only [runList, StateT.run_bind, StateT.run_pure, hf, bind_assoc, pure_bind, map_bind,
      map_pure]
    congr 1
    funext a
    have h := ih (f a).2 (os ++ (f a).1) (hinv a)
    simp only [map_eq_pure_bind, List.append_assoc] at h
    exact h

/-- A step of the network of the parties `treePartyO` and of the network of the parties
`treeParty` give the same states and router buffer. -/
private theorem step_treePartyO_st (hdr : Msg → Hdr) {n : ℕ}
    (ts : P → ITreeGN T n (chanSig P Msg emptyEvSig) α)
    (e : NEv P Msg Unit (Buffer.fifo (chan (P := P) (Msg := Msg))).K)
    (s : NSt (fun p => treePartyO (ts p)) (Buffer.fifo chan)) :
    (fun r => (⟨r.2.st, r.2.held⟩ : NSt (fun p => treeParty (ts p)) (Buffer.fifo chan))) <$>
        (step (fun p => treePartyO (ts p)) (Buffer.fifo chan) hdr (fun _ => false) e).run s =
      Prod.snd <$>
        (step (fun p => treeParty (ts p)) (Buffer.fifo chan) hdr (fun _ => false) e).run
          ⟨s.st, s.held⟩ := by
  have act : ∀ (p : P) (x : Unit ⊕ (P × Msg))
      (s' : NSt (fun p => treePartyO (ts p)) (Buffer.fifo chan)),
      (fun r => (⟨r.2.st, r.2.held⟩ : NSt (fun p => treeParty (ts p)) (Buffer.fifo chan))) <$>
          activate (fun p => treePartyO (ts p)) (Buffer.fifo chan) hdr p x s' =
        Prod.snd <$>
          activate (fun p => treeParty (ts p)) (Buffer.fifo chan) hdr p x ⟨s'.st, s'.held⟩ := by
    intro p x s'
    have hact : (fun r => (r.1.1, r.2)) <$> ((treePartyO (ts p)).act x).run (s'.st p) =
        (fun r => (r.1.1, r.2)) <$> ((treeParty (ts p)).act x).run (s'.st p) := by
      rcases x with ⟨⟩ | sm <;> cases s'.st p <;> simp [StateT.run]
    have key := congrArg (fun c => (fun y : List (P × Msg) × Proc T P Msg emptyEvSig α =>
      (⟨Function.update s'.st p y.2, sendAll (Buffer.fifo chan) p y.1 s'.held⟩ :
        NSt (fun p => treeParty (ts p)) (Buffer.fifo chan))) <$> c) hact
    grind [activate, Functor.map_map, map_eq_pure_bind, bind_assoc]
  cases e with
  | input p i =>
    rw [step_input, step_input]
    exact act p (.inl i) s
  | deliver k =>
    unfold step
    dsimp only [StateT.run]
    split
    · simp
    · simp only [Bool.false_eq_true, ite_false]
      exact act _ _ _
  | inject a r m =>
    rw [step_inject, step_inject]
    simp

/-- **Outputs are the results in the states**: after a schedule from the initial state of the
network of the parties `treePartyO`, the first output of each party is the result of its
state. -/
theorem runList_treePartyO_resultsOf (hdr : Msg → Hdr) {n : ℕ}
    (ts : P → ITreeGN T n (chanSig P Msg emptyEvSig) α)
    (es : List (NEv P Msg Unit (Buffer.fifo (chan (P := P) (Msg := Msg))).K)) :
    (fun r => resultsOf r.1) <$>
        (runList (sucSys (fun p => treePartyO (ts p)) (Buffer.fifo chan) hdr
          (fun _ => false)).step es).run
          (sucSys (fun p => treePartyO (ts p)) (Buffer.fifo chan) hdr (fun _ => false)).init =
      (fun r => fun p => Proc.result (r.2.st p)) <$>
        (runList (sucSys (fun p => treePartyO (ts p)) (Buffer.fifo chan) hdr
          (fun _ => false)).step es).run
          (sucSys (fun p => treePartyO (ts p)) (Buffer.fifo chan) hdr (fun _ => false)).init := by
  have h := runList_treePartyO_resultsOf_aux hdr ts es
    (sucSys (fun p => treePartyO (ts p)) (Buffer.fifo chan) hdr (fun _ => false)).init []
    (fun _ => rfl)
  simpa [sucSys] using h

/-- **Outputs do not change the states**: the states of the parties after a schedule are the
same in the networks of the parties `treePartyO` and `treeParty`. -/
theorem runList_treePartyO_st (hdr : Msg → Hdr) {n : ℕ}
    (ts : P → ITreeGN T n (chanSig P Msg emptyEvSig) α)
    (es : List (NEv P Msg Unit (Buffer.fifo (chan (P := P) (Msg := Msg))).K)) :
    (fun r => fun p => Proc.result (r.2.st p)) <$>
        (runList (sucSys (fun p => treePartyO (ts p)) (Buffer.fifo chan) hdr
          (fun _ => false)).step es).run
          (sucSys (fun p => treePartyO (ts p)) (Buffer.fifo chan) hdr (fun _ => false)).init =
      (fun r => fun p => Proc.result (r.2.st p)) <$>
        (runList (sucSys (fun p => treeParty (ts p)) (Buffer.fifo chan) hdr
          (fun _ => false)).step es).run
          (sucSys (fun p => treeParty (ts p)) (Buffer.fifo chan) hdr (fun _ => false)).init := by
  have h : ∀ (es : List (NEv P Msg Unit (Buffer.fifo (chan (P := P) (Msg := Msg))).K))
      (s : NSt (fun p => treePartyO (ts p)) (Buffer.fifo chan)),
      (fun r => fun p => Proc.result (r.2.st p)) <$>
          (runList (step (fun p => treePartyO (ts p)) (Buffer.fifo chan) hdr
            (fun _ => false)) es).run s =
        (fun r => fun p => Proc.result (r.2.st p)) <$>
          (runList (step (fun p => treeParty (ts p)) (Buffer.fifo chan) hdr
            (fun _ => false)) es).run ⟨s.st, s.held⟩ := by
    intro es
    induction es with
    | nil =>
      intro s
      simp [runList]
    | cons e es ih =>
      intro s
      have hs := congrArg (fun c => c >>= fun t => (fun r => fun p => Proc.result (r.2.st p)) <$>
        (runList (step (fun p => treeParty (ts p)) (Buffer.fifo chan) hdr
          (fun _ => false)) es).run t) (step_treePartyO_st hdr ts e s)
      simp only [map_eq_pure_bind, bind_assoc, pure_bind] at hs ih
      simp only [runList, StateT.run_bind, StateT.run_pure, map_eq_pure_bind, bind_assoc,
        pure_bind, ih]
      exact hs
  exact h es _

variable [Fintype P]

/-- **The interleaved tree is the results observed in the SUC network**: with enough fuel, the
run of the interleaved tree under the schedule `σ` is the results read from the observations of
the run of `σ` in the network of the parties `treePartyO`. -/
theorem flattenAll_interleave_eq_resultsOf (hdr : Msg → Hdr) {n : ℕ}
    (ts : P → ITreeGN T n (chanSig P Msg emptyEvSig) α) (σ : List (Pick P)) (N : ℕ)
    (hN : Fintype.card P * (n + 1) + σ.length ≤ N) :
    ITreeGN.flattenAll noEv N (interleave N (initCfg ts σ)) =
      (fun r => resultsOf r.1) <$>
        (runList (sucSys (fun p => treePartyO (ts p)) (Buffer.fifo chan) hdr
          (fun _ => false)).step (σ.map Pick.toNEv)).run
          (sucSys (fun p => treePartyO (ts p)) (Buffer.fifo chan) hdr (fun _ => false)).init := by
  rw [runList_treePartyO_resultsOf hdr ts, runList_treePartyO_st hdr ts]
  exact flattenAll_interleave_init_eq_sucSys hdr ts σ N hN

end Out

/-! ## SUC emulation at the interleaved tree -/

section Composite

variable {P Msg Hdr α P' Msg' Hdr' : Type} [DecidableEq P] [Fintype P] [DecidableEq P']

omit [Fintype P] in
/-- **SUC emulation by a network of tree parties gives UC emulation** (composition lemma): the
instance of `suc_implies_uc` at the parties `treePartyO` of bounded party trees over `SPComp`,
with the network of the trees over the sessions of the channel functionality. -/
theorem treePartyO_suc_implies_uc {C : Type} [DecidableEq C] [Inhabited C] {n : ℕ}
    (ts : P → ITreeGN SPComp n (chanSig P Msg emptyEvSig) α) {hdr : Msg → Hdr} {cor : P → Bool}
    {φ : P' → Party SPComp P' Msg' Unit α} {buf' : Buffer (P' × P' × Msg')}
    {hdr' : Msg' → Hdr'} {cor' : P' → Bool} (cl : P × P × Hdr → C)
    {Sim : UCTransparent.Simulator
      (NEv P Msg Unit (Buffer.bag fun x : P × P × Msg => cl (x.1, x.2.1, hdr x.2.2)).K)
      (List (NObs P Msg Hdr α)) (NEv P' Msg' Unit buf'.K) (List (NObs P' Msg' Hdr' α))
      (sucView cor) (sucView cor')}
    {bound : (ζ : Type) → Env (UCTransparent.Strat ζ
      (NEv P Msg Unit (Buffer.bag fun x : P × P × Msg => cl (x.1, x.2.1, hdr x.2.2)).K)
      (List (NObs P Msg Hdr α))) ζ → ℝ≥0∞}
    (h : SUCEmulates (fun p => treePartyO (ts p))
      (Buffer.bag fun x => cl (x.1, x.2.1, hdr x.2.2)) hdr cor φ buf' hdr' cor' Sim bound) :
    UCTransparent.RealizesSim
      (sucSys (fun p => treePartyO (ts p)) (Buffer.sess (P × P × Msg)) hdr cor).toSys
      (sucSys φ buf' hdr' cor').toSys
      ((absorbSim (Buffer.sessRoute hdr cl) Unit α cor).comp Sim)
      (fun ζ Z => bound (ζ × List (Option C))
        ((absorb (Buffer.sessRoute hdr cl) Unit α).reduceEnv Z)) :=
  suc_implies_uc cl h

/-- **SUC emulation bounds the run of the interleaved tree** (composition lemma). Let the
network of the parties `treePartyO` of the trees `ts` over `SPComp`, at the multiset buffer of
the channels and with no corrupted party, SUC-emulate the ideal network of `φ` behind `Sim` with
the bound `bound`. Then an environment that chooses a schedule `σ`, a heap and a distinguisher
of the results separates the run of the interleaved tree under `σ` from the results observed in
the run of the simulator over the ideal network under `σ` by at most `bound` at the schedule
environment of `σ` behind the absorbing hybrid of the first-in-first-out buffer. -/
theorem interleave_gap_le {n : ℕ} (ts : P → ITreeGN SPComp n (chanSig P Msg emptyEvSig) α)
    {hdr : Msg → Hdr} {φ : P' → Party SPComp P' Msg' Unit α} {buf' : Buffer (P' × P' × Msg')}
    {hdr' : Msg' → Hdr'} {cor' : P' → Bool}
    {Sim : UCTransparent.Simulator
      (NEv P Msg Unit (Buffer.bag (chan (P := P) (Msg := Msg))).K) (List (NObs P Msg Hdr α))
      (NEv P' Msg' Unit buf'.K) (List (NObs P' Msg' Hdr' α))
      (sucView fun _ => false) (sucView cor')}
    {bound : (ζ : Type) → Env (UCTransparent.Strat ζ
      (NEv P Msg Unit (Buffer.bag (chan (P := P) (Msg := Msg))).K)
      (List (NObs P Msg Hdr α))) ζ → ℝ≥0∞}
    (h : SUCEmulates (fun p => treePartyO (ts p)) (Buffer.bag chan) hdr (fun _ => false) φ buf'
      hdr' cor' Sim bound)
    (e₀ : NEv P Msg Unit (P × P)) (N : ℕ) (Z : Env (List (Pick P)) (P → Option α))
    (hN : Fintype.card P * (n + 1) + Z.input.length ≤ N) :
    Env.gap (fun σ => ITreeGN.flattenAll noEv N (interleave N (initCfg ts σ)))
        (fun σ => SPComp.map (fun z => resultsOf z.2)
          (UCTransparent.view
            (((absorbSim (Buffer.Route.ofHom (Buffer.fifoToBag chan) hdr) Unit α
              fun _ => false).comp Sim).withSub (sucSys φ buf' hdr' cor').toSys)
            (schedStrat e₀ (σ.map Pick.toNEv)))) Z ≤
      bound _ ((absorb (Buffer.Route.ofHom (Buffer.fifoToBag chan) hdr) Unit α).reduceEnv
        ⟨schedStrat e₀ (Z.input.map Pick.toNEv), Z.heap, fun z => Z.dist (resultsOf z.2)⟩) := by
  have hR := SUCEmulates.toFifo chan h _
    ⟨schedStrat e₀ (Z.input.map Pick.toNEv), Z.heap, fun z => Z.dist (resultsOf z.2)⟩
  refine le_of_eq_of_le ?_ hR
  have hv := view_schedStrat
    (sucSys (fun p => treePartyO (ts p)) (Buffer.fifo chan) hdr (fun _ => false)) e₀
    (Z.input.map Pick.toNEv)
  have ht := flattenAll_interleave_eq_resultsOf hdr ts Z.input N hN
  have e1 : SPComp.bind (ITreeGN.flattenAll noEv N (interleave N (initCfg ts Z.input))) Z.dist =
      SPComp.bind (UCTransparent.view
        (sucSys (fun p => treePartyO (ts p)) (Buffer.fifo chan) hdr (fun _ => false)).toSys
        (schedStrat e₀ (Z.input.map Pick.toNEv))) (fun z => Z.dist (resultsOf z.2)) := by
    rw [hv, ht]
    simp [Functor.map]
  unfold Env.gap
  dsimp only
  rw [e1]
  simp only [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]

end Composite

end CatCrypt.Crypto.Choreography.SUC
