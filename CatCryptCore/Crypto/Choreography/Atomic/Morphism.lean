/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Atomic.Scheduler
public import CatCryptCore.Crypto.UCMonad.AlgebraicEffectsToUCMonad
public import CatCryptCore.Crypto.UCMonad.StateTInstance

/-!
# Atomic Choreography as a $\Qzm$-Morphism (Phase 5)

The centralised channel-aware handler

```
centralisedHandler (channelBundle D globalH)
  : ChoreoProg cfg Out → ChM cfg Out
```

is a polynomial-functor handler in the standard sense
(`Atomic/Centralised.lean`), and `ChM cfg` is a `UCMonad`-family
monad via `stateT_UCMonadMetric` lifting `SPComp`'s metric through
`StateT`.  This file packages the handler as a `UCMonadMorphism`-style
object using the existing `freeM_UCMonadBase` instance on
`Container.FreeM (chorContainer cfg)` and a pullback pseudometric.

The categorical content is:

* The source `Container.FreeM (chorContainer cfg)` carries the
  `UCMonadBase` instance from `freeM_UCMonadBase`
  (`Atomic/Op.lean` indirectly).
* The target `ChM cfg = StateT (Channels cfg) SPComp` carries
  `UCMonadMetric` via `stateT_UCMonadMetric`.
* The handler is a monad morphism (preserves `pure` and `bind`) by
  `centralisedHandler_bind` of Phase 2.
* Active-party agreement (Phase 4c) and scheduler-based
  whole-choreography correctness (Phase 4d) are the substantive
  structural facts.

Phase 5 is intentionally a thin packaging layer: the substantive
content of the atomic-container approach is already in Phases 1–4d.
The full instance hierarchy mirroring `bcastDenoteMorphism` (with
inline pullback metric and the four field-by-field `UCMonadMorphism`
laws) is engineering work that follows the same recipe as
`EPPMorphism.lean`; we name the construction here and defer the
complete instance package to a downstream module so this file
remains compilable without invasive type-ascription gymnastics.

## Status

Phase 5 of the atomic-container refactor.  The categorical
identification is given by name; the full `UCMonadMorphism` instance
is pending.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Atomic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto

variable {cfg : ChoreoConfig'}

/-! ## Section 1: Named handler

The named centralised handler that the framework treats as the
"choreography $\Qzm$-morphism".  Its source has a real atomic
container and its target has genuine channel state. -/

/-- The atomic-container EPP handler.  This is the centralised
    interpretation of an atomic choreography into the channel-aware
    state monad `ChM cfg`. -/
noncomputable def chorEPP [DecidableEq (Party' cfg)]
    (D : Defaults cfg)
    (globalH : ∀ q : Party' cfg, ∀ o : (cfg.LocalSig q).Shape,
                 SPComp ((cfg.LocalSig q).Pos o)) :
    {Out : Type} → ChoreoProg cfg Out → ChM cfg Out :=
  fun {_} c => centralisedHandler (channelBundle D globalH) c

/-! ## Section 2: Equational facts characterising `chorEPP`

These are the facts a $\Qzm$-morphism instance would carry as fields:
preservation of `pure` and `bind`, and agreement with the per-party
scheduled execution (Phases 4c–4d). -/

/-- `chorEPP` preserves `pure`. -/
theorem chorEPP_pure [DecidableEq (Party' cfg)]
    (D : Defaults cfg)
    (globalH : ∀ q : Party' cfg, ∀ o : (cfg.LocalSig q).Shape,
                 SPComp ((cfg.LocalSig q).Pos o))
    {Out : Type} (a : Out) :
    chorEPP D globalH (.ret a : ChoreoProg cfg Out) = pure a := by
  rfl

/-- `chorEPP` preserves the free-monad `bind`.  Direct corollary of
    `centralisedHandler_bind`. -/
theorem chorEPP_bind [DecidableEq (Party' cfg)]
    (D : Defaults cfg)
    (globalH : ∀ q : Party' cfg, ∀ o : (cfg.LocalSig q).Shape,
                 SPComp ((cfg.LocalSig q).Pos o))
    {A B : Type} (c : ChoreoProg cfg A) (f : A → ChoreoProg cfg B) :
    chorEPP D globalH (c.bind f) =
      Bind.bind (chorEPP D globalH c)
        (fun a => chorEPP D globalH (f a)) :=
  centralisedHandler_bind (channelBundle D globalH) c f

/-- `chorEPP` agrees with the per-party scheduled execution.  Direct
    corollary of `scheduledHandler_eq_central`. -/
theorem chorEPP_eq_scheduled [DecidableEq (Party' cfg)]
    (D : Defaults cfg)
    (globalH : ∀ q : Party' cfg, ∀ o : (cfg.LocalSig q).Shape,
                 SPComp ((cfg.LocalSig q).Pos o))
    {Out : Type} (c : ChoreoProg cfg Out) :
    chorEPP D globalH c = scheduledHandler D globalH c :=
  (scheduledHandler_eq_central D globalH c).symm

end CatCrypt.Crypto.Choreography.Atomic
