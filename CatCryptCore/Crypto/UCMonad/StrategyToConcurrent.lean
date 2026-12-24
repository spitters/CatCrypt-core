/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

import all Init.Data.Repr
public import CatCryptCore.Crypto.UCMonad
public import CatCryptCore.Crypto.UCMonad.ITreeN
public import CatCryptCore.Crypto.UCMonad.ITreeNCompose
public import CatCryptCore.Crypto.UCMonad.ITreeNKCompose
public import CatCryptCore.Crypto.UCMonad.ITreeNMetric
public import CatCryptCore.Crypto.UCMonad.StateTITreeN

/-!
# Specialisation: from `UCEmulatesConcurrentK` to `UCEmulates`

**Status:** Q2 framework skeleton (planned 2026-05-20). The
specialisation direction is the goal; the lifting direction is a
separate harder theorem.

## Motivation

The active-security proofs for Maurer's MPC in this codebase are
currently stated in the "internalised adversary" form:

  ∀ adv : ActiveAdversaryStrategy. UCEmulates ε (π_real adv) F

where `adv` is a meta-level parameter baked into the protocol.  The
framework's natural active form is `UCEmulatesConcurrentK`, which has
the adversary as an interactive ITreeN-navigator inside the UC
quantifier.

These two formulations are equivalent on protocols of the appropriate
shape.  This file states and proves the equivalence (specialisation
direction first; lifting direction sketched).

## Construction

Let `E : EventSig` be an event signature whose events represent the
adversary's deviation choices.  A `Strategy E` is a meta-level resolver
that picks a response for every event:

  Strategy E := ∀ e : E.Event, E.Resp e

Any `ITreeN n E α` "specialised" by a strategy collapses to an
`SPComp α` by following the strategy at every event node.

## Main results

* `specialise` — collapse an `ITreeN n E α` to `SPComp α` along a
  strategy.
* `StrategyConsistent` — the `handler` is deterministically given by the
  meta-`strategy` (i.e. `handler e = SPComp.pure (strategy e)`).  Under
  this hypothesis, `specialise` and `flattenAll` coincide.
* `specialise_eq_flattenAll` — proves the above coincidence (fully proved for
  all depths `n` by induction, via the `flattenAll_SPCompBind` helper).
* `specialise_embedSPComp` — `specialise` of `embedSPComp` is the
  identity (no handler-consistency required).
* `UCEmulates_of_UCEmulatesConcurrentK` — specialisation direction:
  given `StrategyConsistent`, a K-UC bound at ε transfers to an SPComp
  `sdist` bound at the same ε on the strategy-specialised protocols.
  This is the direction needed to recover internalised-adversary claims
  from concurrent-UC proofs.
* `UCEmulatesConcurrentK_of_strategy_UCEmulates` — lifting direction
  (skeleton): under structural hypotheses on the protocol's shape, the
  meta-universal-strategy form lifts to the ITreeN form.  The
  hypotheses are non-trivial and this is left as a separate proof.

## References

* Haagh et al. CSF 2018 (active UC structure).
* `UCMonad/ITreeNKCompose.lean` (UCEmulatesConcurrentK definition).
-/

@[expose] public section

set_option autoImplicit false

namespace UCMonad.StrategyToConcurrent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open UCMonad.ITreeNUC
open scoped ENNReal

attribute [local implicit_reducible] UCMonad.ITreeGNUC.ITreeGN

/-! ## Section 1: Strategies -/

/-- A strategy for an event signature: a response for every event. -/
def Strategy (E : EventSig) : Type := ∀ e : E.Event, E.Resp e

/-! ## Section 2: Specialisation of `ITreeN` to a Strategy -/

/-- Collapse an `ITreeN n E α` to `SPComp α` by following the strategy
    at every event node.

    The `handler` parameter is accepted for API uniformity with the rest of
    the ITreeN infrastructure (which is parameterized by a probabilistic
    handler) but is **not used**: a `Strategy` resolves every event
    deterministically, so visible-event branches recurse into
    `k (strategy e)` directly. -/
noncomputable def specialise {E : EventSig} {α : Type}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (strategy : Strategy E) :
    (n : Nat) → ITreeN n E α → SPComp α
  | 0, c => c
  | n + 1, c =>
    SPComp.bind c (fun
      | .inl a => SPComp.pure a
      | .inr (.inl k) => specialise handler strategy n k
      | .inr (.inr ⟨e, k⟩) => specialise handler strategy n (k (strategy e)))

/-! ## Section 3: Helper lemmas relating `specialise`, `flattenAll`, and `embedSPComp` -/

open UCMonad.StateTITreeN in
/-- A strategy `strategy` is *consistent* with `handler` when `handler` is the
    deterministic handler that always returns the strategy's choice.  Under
    this hypothesis, `specialise handler strategy n` and
    `ITreeN.flattenAll handler n` agree: they resolve visible events the same
    way. -/
def StrategyConsistent {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (strategy : Strategy E) : Prop :=
  ∀ e : E.Event, handler e = SPComp.pure (strategy e)

/-- Under `StrategyConsistent`, every visible-event handler call reduces
    to picking out the strategy's response — `handler` becomes the trivial
    pure resolver.  This is the operational content used in
    `specialise_eq_flattenAll`. -/
theorem bind_handler_of_consistent {E : EventSig}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)}
    {strategy : Strategy E}
    (hc : StrategyConsistent handler strategy)
    {β : Type} (e : E.Event) (k : E.Resp e → SPComp β) :
    SPComp.bind (handler e) k = k (strategy e) := by
  rw [hc e]; exact SPComp.pure_bind _ _

/-- `flattenAll handler n` annihilates a `pure (Sum.inl a)` wrapper.  Used on
    the RHS of `specialise_eq_flattenAll`: at depth `n + 1`, the `inl a`
    branch of `flatten` produces `pure (Sum.inl a)`, which then collapses
    through the remaining `flattenAll handler n` to `pure a`. -/
theorem flattenAll_pure_inl {E : EventSig} {α : Type}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) :
    ∀ (n : Nat) (a : α),
      ITreeN.flattenAll (E := E) handler (n + 1) (SPComp.pure (Sum.inl a)) =
        SPComp.pure a := by
  intro n
  induction n with
  | zero =>
    intro a
    -- flattenAll 1 (pure (Sum.inl a)) = flatten 0 (pure (Sum.inl a))
    --   = SPComp.bind (pure (Sum.inl a)) match = pure a.
    show ITreeN.flatten handler 0 (SPComp.pure (Sum.inl a)) = SPComp.pure a
    simp only [ITreeN.flatten_zero, SPComp.pure_bind, SPComp.bind_assoc]
  | succ q ih =>
    intro a
    -- flattenAll (q+2) (pure (Sum.inl a)) = flattenAll (q+1) (flatten (q+1) (pure (Sum.inl a))).
    -- flatten (q+1) reduces the outer SPComp.bind on a pure value to the inl-branch,
    -- which at depth q+1 is `pure (Sum.inl a)`.  Then apply ih.
    show ITreeN.flattenAll handler (q + 1)
        (ITreeN.flatten handler (q + 1) (SPComp.pure (Sum.inl a))) =
      SPComp.pure a
    have hflatten :
        ITreeN.flatten handler (q + 1) (SPComp.pure (Sum.inl a)) =
        (SPComp.pure (Sum.inl a) : SPComp (ITreeNStep q E α)) := by
      simp only [ITreeN.flatten_succ, SPComp.pure_bind]
    rw [hflatten]
    exact ih a

/-- `flattenAll` commutes with `SPComp.bind` in its first argument.

    Bridging lemma used by `specialise_eq_flattenAll` to push
    `flattenAll handler (m + 1)` through the outer `SPComp.bind` produced by
    `flatten handler (m + 1)`.

    Stated at the `SPComp (ITreeNStep m E β)` level (rather than at the
    morally identical `ITreeN (m + 1) E β`) because Lean's elaborator does
    not unfold `ITreeN` eagerly through `SPComp.bind`'s second-argument
    unification.  At this level both `flatten` and `flattenAll` produce
    plain `SPComp`-valued data, sidestepping the unfolding issue. -/
theorem flattenAll_SPCompBind {E : EventSig} {α β : Type}
    (handler : ∀ e : E.Event, SPComp (E.Resp e)) :
    ∀ (m : Nat) (c : SPComp α) (f : α → SPComp (ITreeNStep m E β)),
      ITreeN.flattenAll handler (m + 1) (SPComp.bind c f) =
        SPComp.bind c (fun a => ITreeN.flattenAll handler (m + 1) (f a)) := by
  intro m
  induction m with
  | zero =>
    intro c f
    -- flattenAll handler 1 x = flatten handler 0 x.  Both sides of `flatten`
    -- unfold to an `SPComp.bind`, so this reduces to `bind_assoc`.
    show ITreeN.flatten handler 0 (SPComp.bind c f) =
      SPComp.bind c (fun a => ITreeN.flatten handler 0 (f a))
    simp only [ITreeN.flatten_zero, SPComp.pure_bind, SPComp.bind_assoc]
  | succ p ih =>
    intro c f
    -- LHS = flattenAll handler (p+1) (flatten handler (p+1) (SPComp.bind c f)).
    -- (1) push flatten through the outer SPComp.bind via bind_assoc;
    -- (2) apply IH to push flattenAll (p+1) through the resulting outer bind.
    show ITreeN.flattenAll handler (p + 1)
        (ITreeN.flatten handler (p + 1) (SPComp.bind c f)) =
      SPComp.bind c (fun a => ITreeN.flattenAll handler (p + 1)
        (ITreeN.flatten handler (p + 1) (f a)))
    have hflatten : ITreeN.flatten handler (p + 1) (SPComp.bind c f) =
        SPComp.bind c (fun a => ITreeN.flatten handler (p + 1) (f a)) := by
      simp only [ITreeN.flatten_succ, SPComp.bind_assoc]
    rw [hflatten]
    -- Inner continuation now has codomain `SPComp (ITreeNStep p E β)`, so IH applies.
    exact ih c (fun a => ITreeN.flatten handler (p + 1) (f a))


/-- Under `StrategyConsistent`, `specialise = flattenAll`.  Both deterministic
    collapses agree at every node: at `done`/`tick`-leaf branches they are
    syntactically equal; at `vis e k` they both reduce to recursing on
    `k (strategy e)`. -/
theorem specialise_eq_flattenAll {E : EventSig}
    {handler : ∀ e : E.Event, SPComp (E.Resp e)}
    {strategy : Strategy E}
    (hc : StrategyConsistent handler strategy) :
    ∀ (n : Nat) {α : Type} (c : ITreeN n E α),
      specialise handler strategy n c = ITreeN.flattenAll handler n c := by
  intro n
  induction n with
  | zero => intro α c; rfl
  | succ m ih =>
    intro α c
    -- Unfold specialise on the LHS (definitional reduction).
    unfold specialise
    -- Unfold flattenAll on the RHS: flattenAll (m+1) c = flattenAll m (flatten m c).
    rw [ITreeN.flattenAll_succ]
    cases m with
    | zero =>
      -- flatten 0 c = SPComp.bind c stepMatch.  flattenAll 0 = id.  So RHS = bind c stepMatch.
      simp only [ITreeN.flatten_zero, ITreeN.flattenAll_zero]
      congr 1; funext step
      cases step with
      | inl a => rfl
      | inr s => cases s with
        | inl k =>
          show specialise handler strategy 0 k = k
          rfl
        | inr ek =>
          obtain ⟨e, k⟩ := ek
          show specialise handler strategy 0 (k (strategy e)) = SPComp.bind (handler e) k
          rw [bind_handler_of_consistent hc e k]
          rfl
    | succ p =>
      -- m = p + 1 ≥ 1.  Strategy:
      -- (1) rewrite `flatten (p+1) c` to `SPComp.bind c flatten_match` via `flatten_succ`;
      -- (2) push `flattenAll (p+1)` through that outer bind via `flattenAll_SPCompBind`;
      -- (3) align per-branch continuations by `congr; funext step`;
      -- (4) discharge each branch with `ih` (for the `inl`/`tick`/`vis` recursions) and
      --     `bind_handler_of_consistent hc` (for the `vis` handler call).
      rw [ITreeN.flatten_succ]
      rw [flattenAll_SPCompBind handler p c _]
      congr 1; funext step
      cases step with
      | inl a =>
        -- LHS branch: SPComp.pure a.  RHS branch: flattenAll (p+1) (pure (Sum.inl a)) = pure a.
        show SPComp.pure a =
          ITreeN.flattenAll handler (p + 1) (SPComp.pure (Sum.inl a))
        exact (flattenAll_pure_inl handler p a).symm
      | inr s => cases s with
        | inl k =>
          -- LHS: specialise (p+1) k.  RHS: flattenAll (p+1) k.  Both by `ih`.
          show specialise handler strategy (p + 1) k =
            ITreeN.flattenAll handler (p + 1) k
          exact ih k
        | inr ek =>
          obtain ⟨e, k⟩ := ek
          -- LHS: specialise (p+1) (k (strategy e)).
          -- RHS: flattenAll (p+1) (SPComp.bind (handler e) k).
          -- Under hc, `bind (handler e) k = k (strategy e)`, then apply `ih`.
          show specialise handler strategy (p + 1) (k (strategy e)) =
            ITreeN.flattenAll handler (p + 1) (SPComp.bind (handler e) k)
          rw [bind_handler_of_consistent hc e k]
          exact ih (k (strategy e))

open UCMonad.StateTITreeN in
/-- Specialisation of an `embedSPComp` is the identity: embedding into ITreeN
    then collapsing back recovers the original SPComp.  No handler-consistency
    hypothesis needed — `embedSPComp` introduces no visible events. -/
theorem specialise_embedSPComp {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (strategy : Strategy E) :
    ∀ (n : Nat) {α : Type} (c : SPComp α),
      specialise handler strategy n (embedSPComp (E := E) n c) = c := by
  intro n
  induction n with
  | zero => intro α c; rfl
  | succ m _ih =>
    intro α c
    -- embedSPComp (m+1) c = SPComp.bind c (fun a => SPComp.pure (.inl a))
    -- specialise (m+1) of that = SPComp.bind (embedSPComp (m+1) c) match
    -- After unfolding both:
    unfold specialise embedSPComp
    -- Goal: SPComp.bind (SPComp.bind c (fun a => SPComp.pure (Sum.inl a))) match = c
    rw [SPComp.bind_assoc]
    -- Goal: SPComp.bind c (fun a => SPComp.bind (SPComp.pure (Sum.inl a)) match) = c
    -- Reduce inner bind via pure_bind branch-wise, then collapse via bind_pure.
    conv_lhs => rhs; ext a; rw [SPComp.pure_bind]
    -- Goal: SPComp.bind c (fun a => SPComp.pure a) = c
    exact SPComp.bind_pure c

/-! ## Section 4: Specialisation Direction (the easy direction) -/

open UCMonad.StateTITreeN in
/-- **Specialisation theorem.**

    If a concurrent-UC bound holds in the ITreeN form for a protocol π and
    ideal F whose adversary's choices are events in `E`, and the meta-level
    `strategy` is consistent with the framework `handler` (i.e. `handler e`
    is deterministically `SPComp.pure (strategy e)`), then the corresponding
    SPComp-form UC bound holds at the same `ε`: any SPComp adversary `A` is
    matched by the strategy-specialised K-form simulator.

    This is the direction that lets us write our active security proof in
    `UCEmulatesConcurrentK` (the framework's natural active form) and
    *derive* the internalised-adversary form used in the per-protocol
    files.

    The `StrategyConsistent` hypothesis is the natural fit: `handler` is the
    framework's resolution oracle for adversary events; a meta-strategy
    "pre-decides" all those choices.  In that regime, `specialise` and
    `flattenAll` coincide and the K-UC bound transfers to an SPComp `sdist`
    bound via `sdistITreeN_le_kdistITreeN`. -/
theorem UCEmulates_of_UCEmulatesConcurrentK
    {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (n : Nat) (ε : ℝ≥0∞)
    {hon out leak view : Type}
    (π : hon → ITreeN n E (out ⊕ leak))
    (F : hon → ITreeN n E (out ⊕ view))
    (h : UCEmulatesConcurrentK handler n ε π F)
    (strategy : Strategy E)
    (hc : StrategyConsistent handler strategy) :
    ∀ (A : (out ⊕ leak) → SPComp Bool),
      ∃ (S : (out ⊕ view) → SPComp Bool),
        sdist
          (fun a => SPComp.bind
            (specialise handler strategy n (π a)) A)
          (fun a => SPComp.bind
            (specialise handler strategy n (F a)) S) ≤ ε := by
  intro A
  -- Lift A to a K-form adversary by embedding into ITreeN.
  let A_K : (out ⊕ leak) → ITreeN n E Bool := fun x => embedSPComp n (A x)
  obtain ⟨S_K, hS_K⟩ := h A_K
  -- The SPComp simulator is the specialisation of S_K.
  refine ⟨fun x => specialise handler strategy n (S_K x), ?_⟩
  -- Step 1: rewrite both sides to flattenAll form using StrategyConsistent.
  -- specialise handler strategy n c = flattenAll handler n c for any c.
  simp only [specialise_eq_flattenAll hc]
  -- Step 2: pull A and S_K-specialised back into ITreeN form.
  -- We want: sdist (fun a => bind (flattenAll (π a)) A) (...) ≤ ε
  --   = sdist (fun a => flattenAll (bind' (π a) A_K)) (fun a => flattenAll (bind' (F a) S_K)) ≤ ε
  -- after using flattenAll_bind and flattenAll_embedSPComp.
  have lhs_eq : ∀ a,
      SPComp.bind (ITreeN.flattenAll handler n (π a)) A
      = ITreeN.flattenAll handler n (ITreeN.bind' handler n (π a) A_K) := by
    intro a
    rw [flattenAll_bind handler n (π a) A_K]
    congr 1; funext x
    show A x = ITreeN.flattenAll handler n (embedSPComp n (A x))
    exact (flattenAll_embedSPComp handler n (A x)).symm
  have rhs_eq : ∀ a,
      SPComp.bind (ITreeN.flattenAll handler n (F a))
        (fun x => ITreeN.flattenAll handler n (S_K x))
      = ITreeN.flattenAll handler n (ITreeN.bind' handler n (F a) S_K) := by
    intro a
    rw [flattenAll_bind handler n (F a) S_K]
  simp only [lhs_eq, rhs_eq]
  -- Step 3: sdist of flattenAll-composed functions = sdistITreeN.
  -- sdistITreeN n E handler f g = sdist (fun a => flattenAll handler n (f a))
  --                                     (fun a => flattenAll handler n (g a))
  show sdistITreeN n E handler
    (fun a => ITreeN.bind' handler n (π a) A_K)
    (fun a => ITreeN.bind' handler n (F a) S_K) ≤ ε
  -- Step 4: sdistITreeN ≤ kdistITreeN ≤ ε.
  exact le_trans (sdistITreeN_le_kdistITreeN n E handler _ _) hS_K

/-! ## Section 5: Lifting Direction

This section lifts a per-strategy SPComp `sdist` bound to a bound on the underlying ITreeN
forms. The lift to `UCEmulatesConcurrentK` meets two obstructions:

1. **Adversary factoring.**  `UCEmulatesConcurrentK` quantifies over K-form adversaries
   `A : (out ⊕ leak) → ITreeN n E Bool` that may emit visible events; a universal-strategy
   hypothesis in SPComp form bounds such an `A` only if its choices factor through the
   strategy space `Strategy E`, which does not hold in general.

2. **Stronger metric.**  `UCEmulatesConcurrentK` uses `kdistITreeN`, the Kantorovich
   bisimulation metric, which is strictly stronger than the `sdistITreeN` (flattening)
   metric, and an SPComp `sdist` bound does not in general imply a `kdistITreeN` bound.

`DeviationShape` is the structural compatibility predicate between the two forms. At depth
`n = 0` both obstructions disappear and the lift is proved
(`UCEmulatesConcurrentK_of_strategy_UCEmulates_zero`); at every depth the lift holds at the
statistical-distance metric (`UCEmulatesConcurrent_of_strategy_UCEmulates`). -/

open UCMonad.StateTITreeN in
/-- **Deviation-shape predicate.**

    The strategy-parameterised SPComp form `π_special` is the
    specialisation of the ITreeN-form `π_lifted` along the meta-strategy:
    for any consistent `handler/strategy` pair, collapsing `π_lifted` via
    `specialise` reproduces `π_special strategy`.

    This is the natural structural compatibility predicate: it says that
    `π_special` is the "post-resolution" view of `π_lifted` once every
    visible event has been pre-decided by `strategy`.

    Note: we require the consistency hypothesis at use sites rather than
    as an existential; this keeps `DeviationShape` a pure structural
    statement about the protocol's shape. -/
def DeviationShape {E : EventSig} {hon out leak : Type} (n : Nat)
    (π_lifted : hon → ITreeN n E (out ⊕ leak))
    (π_special : Strategy E → hon → SPComp (out ⊕ leak)) : Prop :=
  ∀ (handler : ∀ e : E.Event, SPComp (E.Resp e)) (strategy : Strategy E),
    StrategyConsistent handler strategy →
    ∀ input : hon,
      specialise handler strategy n (π_lifted input) = π_special strategy input

/-- Any `embedSPComp`-wrapped family satisfies `DeviationShape` with its
    underlying SPComp as the specialised form: events disappear under
    `specialise`. -/
theorem deviationShape_embedSPComp {E : EventSig} {hon out leak : Type} (n : Nat)
    (π_pure : hon → SPComp (out ⊕ leak)) :
    DeviationShape (E := E) n
      (fun input => UCMonad.StateTITreeN.embedSPComp n (π_pure input))
      (fun _strategy input => π_pure input) := by
  intro handler strategy _hc input
  exact specialise_embedSPComp handler strategy n (π_pure input)

/-- **Lifting theorem — `n = 0` case (proved).**

    At depth zero, the ITreeN form coincides with `SPComp` (i.e.
    `ITreeN 0 E α = SPComp α`), the Kantorovich metric reduces to the
    statistical distance, and `specialise handler strategy 0 = id`.  In
    this regime, both obstructions to lifting disappear: any K-form
    adversary IS an SPComp-form adversary, and a per-strategy `sdist`
    bound (instantiated at any fixed strategy — they all give the same
    bound because the protocol carries no events) yields the kdist
    bound.

    This is included as a concrete witness that the framework's lifting
    direction is sound in the event-free regime. -/
theorem UCEmulatesConcurrentK_of_strategy_UCEmulates_zero
    {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (ε : ℝ≥0∞)
    {hon out leak view : Type}
    (π_lifted : hon → ITreeN 0 E (out ⊕ leak))
    (F_lifted : hon → ITreeN 0 E (out ⊕ view))
    (h : ∀ A : (out ⊕ leak) → SPComp Bool,
      ∃ S : (out ⊕ view) → SPComp Bool,
        sdist (fun a => SPComp.bind (π_lifted a) A)
              (fun a => SPComp.bind (F_lifted a) S) ≤ ε) :
    UCEmulatesConcurrentK handler 0 ε π_lifted F_lifted := by
  -- At n = 0, ITreeN 0 E Bool = SPComp Bool definitionally.
  intro A
  -- A : (out ⊕ leak) → ITreeN 0 E Bool = (out ⊕ leak) → SPComp Bool
  obtain ⟨S, hS⟩ := h A
  refine ⟨S, ?_⟩
  -- Goal: kdistITreeN 0 E handler (fun a => bind' 0 (π a) A) (fun a => bind' 0 (F a) S) ≤ ε
  -- bind' at n = 0 is just SPComp.bind, and kdistITreeN 0 = sdist (essentially).
  show kdistITreeN 0 E handler
    (fun a => ITreeN.bind' handler 0 (π_lifted a) A)
    (fun a => ITreeN.bind' handler 0 (F_lifted a) S) ≤ ε
  simp only [ITreeN.bind'_zero]
  -- Goal: kdistITreeN 0 E handler (fun a => bind (π_lifted a) A) (fun a => bind (F_lifted a) S) ≤ ε
  -- Unfold kdistITreeN at depth 0: it's ⨆ a, kantLift (discreteMetric Bool) (...)
  -- and kantLift discrete = sdist (after unconstrained-D simplification).
  refine le_trans ?_ hS
  unfold kdistITreeN
  apply iSup_le; intro a
  -- Goal: (kdistITreeN_pt 0 E Bool).dist (bind (π_lifted a) A) (bind (F_lifted a) S)
  --     ≤ sdist (fun a => bind (π_lifted a) A) (fun a => bind (F_lifted a) S)
  show UCMonad.RoundMUC.kantLift (UCMonad.RoundMUC.discreteMetric Bool)
    (SPComp.bind (π_lifted a) A) (SPComp.bind (F_lifted a) S) ≤ _
  -- Both sides are SPComp Bool; the distinguisher D is the identity-style probe.
  unfold UCMonad.RoundMUC.kantLift sdist
  apply iSup_le; intro D; apply iSup_le; intro _hD; apply iSup_le; intro h₀
  exact le_iSup₂_of_le D a (le_iSup_of_le h₀ le_rfl)

open UCMonad.StateTITreeN in
/-- **Lifting theorem (statistical-distance variant).**

    Under `DeviationShape` (a structural compatibility between an
    ITreeN-form protocol and its strategy-parameterised specialisation)
    and a `StrategyConsistent` witness picking out the deterministic
    strategy underlying `handler`, a meta-universal-strategy SPComp
    `sdist` bound lifts to the concurrent-UC claim on the ITreeN forms
    against the statistical-distance metric `sdistITreeN` (i.e.
    `UCEmulatesConcurrent`).

    **What this does NOT give**: the corresponding `UCEmulatesConcurrentK`
    bound (which uses `kdistITreeN`, the Kantorovich refinement).
    `kdistITreeN` is strictly stronger than `sdistITreeN`, and the
    framework's only established comparison is
    `sdistITreeN ≤ kdistITreeN` — the wrong direction for this
    reduction.  Closing the K-form variant requires a structural
    bisimulation argument at `vis` nodes that the present framework
    does not yet supply.  See `UCEmulatesConcurrentK_of_strategy_UCEmulates_zero`
    for the depth-0 K-form case (where `kdistITreeN = sdistITreeN`
    trivially).

    Proof structure: given a K-form navigator `A`, the SPComp adversary
    `A_SPComp := specialise handler strategy n ∘ A` captures `A`'s
    behaviour against the fixed strategy.  Apply the hypothesis to
    obtain an SPComp simulator `S_SPComp`; the K-form simulator is
    `S_K := embedSPComp n ∘ S_SPComp`.  The `sdistITreeN` bound then
    transfers via `specialise_eq_flattenAll hc`, `flattenAll_bind`,
    and `flattenAll_embedSPComp`. -/
theorem UCEmulatesConcurrent_of_strategy_UCEmulates
    {E : EventSig}
    (handler : ∀ e : E.Event, SPComp (E.Resp e))
    (strategy : Strategy E)
    (hc : StrategyConsistent handler strategy)
    (n : Nat) (ε : ℝ≥0∞)
    {hon out leak view : Type}
    (π_lifted : hon → ITreeN n E (out ⊕ leak))
    (F_lifted : hon → ITreeN n E (out ⊕ view))
    (π_special : Strategy E → hon → SPComp (out ⊕ leak))
    (F_special : Strategy E → hon → SPComp (out ⊕ view))
    (shape_π : DeviationShape n π_lifted π_special)
    (shape_F : DeviationShape n F_lifted F_special)
    (h : ∀ strategy : Strategy E, ∀ A : (out ⊕ leak) → SPComp Bool,
      ∃ S : (out ⊕ view) → SPComp Bool,
        sdist (fun x => SPComp.bind (π_special strategy x) A)
              (fun x => SPComp.bind (F_special strategy x) S) ≤ ε) :
    UCEmulatesConcurrent handler n ε π_lifted F_lifted := by
  intro A
  -- Specialise A via the consistent strategy to get an SPComp adversary.
  set A_SPComp : (out ⊕ leak) → SPComp Bool := fun x =>
    specialise handler strategy n (A x) with hA_def
  -- Apply the hypothesis at our strategy + the specialised adversary.
  obtain ⟨S_SPComp, hS⟩ := h strategy A_SPComp
  -- The K-form simulator embeds S_SPComp back into ITreeN.
  refine ⟨fun x => embedSPComp n (S_SPComp x), ?_⟩
  -- Goal: sdistITreeN n E handler (π_lifted >>= A) (F_lifted >>= embed ∘ S_SPComp) ≤ ε.
  show sdist
    (fun a => ITreeN.flattenAll handler n (ITreeN.bind' handler n (π_lifted a) A))
    (fun a => ITreeN.flattenAll handler n
      (ITreeN.bind' handler n (F_lifted a)
        (fun x => embedSPComp n (S_SPComp x)))) ≤ ε
  -- Rewrite via flattenAll_bind to pull the flatten inside.
  have hπ : ∀ a,
      ITreeN.flattenAll handler n (ITreeN.bind' handler n (π_lifted a) A) =
      SPComp.bind (π_special strategy a) A_SPComp := by
    intro a
    rw [flattenAll_bind handler n (π_lifted a) A]
    rw [← specialise_eq_flattenAll hc n (π_lifted a)]
    rw [shape_π handler strategy hc a]
    congr 1; funext x
    show ITreeN.flattenAll handler n (A x) = A_SPComp x
    rw [hA_def, ← specialise_eq_flattenAll hc n (A x)]
  have hF : ∀ a,
      ITreeN.flattenAll handler n
        (ITreeN.bind' handler n (F_lifted a)
          (fun x => embedSPComp n (S_SPComp x))) =
      SPComp.bind (F_special strategy a) S_SPComp := by
    intro a
    rw [flattenAll_bind handler n (F_lifted a) _]
    rw [← specialise_eq_flattenAll hc n (F_lifted a)]
    rw [shape_F handler strategy hc a]
    congr 1; funext x
    exact flattenAll_embedSPComp handler n (S_SPComp x)
  -- Now both sides are SPComp.bind of (π_special / F_special) with the
  -- respective adversary/simulator; hS gives the bound directly.
  have hsdist_eq :
      sdist
        (fun a => ITreeN.flattenAll handler n
          (ITreeN.bind' handler n (π_lifted a) A))
        (fun a => ITreeN.flattenAll handler n
          (ITreeN.bind' handler n (F_lifted a)
            (fun x => embedSPComp n (S_SPComp x)))) =
      sdist (fun a => SPComp.bind (π_special strategy a) A_SPComp)
            (fun a => SPComp.bind (F_special strategy a) S_SPComp) := by
    congr 1
    · funext a; exact hπ a
    · funext a; exact hF a
  rw [hsdist_eq]
  exact hS

/-! ## K-form lifting direction — summary

The K-form lifting direction is supplied by two separate theorems:

* `UCEmulatesConcurrentK_of_strategy_UCEmulates_zero` — the depth-0
  case, where `kdistITreeN = sdistITreeN` trivially so the K-form
  bound coincides with the S-form.  Fully proved.

* `UCEmulatesConcurrent_of_strategy_UCEmulates` (above) — general
  `n`, but at the **statistical-distance** metric `sdistITreeN`
  rather than `kdistITreeN`.  The kdist refinement at general `n`
  is not provable at this level of generality: see that theorem's
  docstring for the architectural reason and the suggested
  workaround (matching event structures so that
  `kdistITreeN = sdistITreeN` definitionally — see
  `MPC/MaurerActiveITreeN.lean`). -/

end UCMonad.StrategyToConcurrent
