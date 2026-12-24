/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

import all Init.Data.Repr
public import CatCryptCore.Crypto.Choreography.ContainerChor
public import CatCryptCore.Crypto.Choreography.ContainerPFunctor
public import CatCryptCore.Core.Location
public import CatCryptCore.Crypto.UCMonad.EventSig


@[expose] public section
set_option autoImplicit false

/-!
# Unified Container Catalogue

The CatCrypt eprint claims (§4 polynomial-functor packages,
§10 concurrent UC, companion paper §3.5) that cryptographic
computation lives in `FreeM(Σ)` for a polynomial-functor / container
`Σ`, and that the framework is **parametric in Σ** rather than
fixed to a particular monad.  This file ships the explicit
`Container` instances backing those claims.

## Containers shipped here

* `sigStateProb` — state + probability + failure + oracleCall (matches
  `RawCode`'s constructor list; the state effect and oracleCall are
  uniformly typed for catalogue clarity).
* `sigInteractive E` — `sigStateProb` extended with `yield` (silent τ)
  and `vis e` (visible event for `e : E.Event`); the container backing
  `ITreeN n E` once unified.
* `sigResource` — query-counting / cost-tracking effects; the
  CatCrypt-side analogue of VCVio's `queryCount` + `poly_time`
  predicates, expressed as a container.
* `Container.coproduct` — combinator: `Σ₁ + Σ₂` is the union of effect
  signatures (= the monoidal product on packages; cf. eprint
  `prop:tensor-as-coproduct`).
* `Container.Morphism` examples: extension morphisms
  `sigStateProb ↪ sigInteractive E` and
  `sigStateProb ↪ sigStateProb + sigResource` showing extension is
  additive with no proof obligations beyond defining the morphism.

## Trust set

**0 axioms, 0 sorries.** All container instances and morphisms are
purely structural; the laws (e.g.\ `mapFreeM_id`, `mapFreeM_bind`)
hold by induction on the `Container.FreeM` constructors using the
infrastructure of the choreography container module.
-/

namespace CatCrypt.Crypto.UnifiedContainer

open CatCrypt.Crypto.Choreography.ContainerChor

/-! ## §1  `sigStateProb` — state + probability + failure + oracleCall

A schematic state+prob+oracle effect signature, as a container
catalogue entry.  Shapes are tagged variants; positions are simple
universally-typed responses (`Bool`/`ℕ` here).  The full
`Type`-polymorphic shapes used by `CatCrypt.Deep.RawCode` (with
per-shape `T : Type`, `dom codom : Type`) live one universe higher;
they are realised via the universe-polymorphic embedding sketched in
the companion paper.  The schematic version below stays at `Type 0`
for catalogue clarity and is sufficient to demonstrate the
parametric-container pattern. -/

/-- Schematic shapes of the state+prob+oracle effect signature.

    The actual `RawCode` constructors carry `Type`-valued parameters
    (`sample T`, `oracleCall op dom codom x`); the catalogue version
    here uses ℕ tags so the container fits `Type 0`. -/
inductive StateProbShape where
  /-- Probabilistic choice tagged by a sampler index `i : ℕ`. -/
  | sample (i : ℕ)
  /-- State read at location index. -/
  | get (locIdx : ℕ)
  /-- State write at location index. -/
  | put (locIdx : ℕ) (val : Bool)
  /-- Failure (no continuation). -/
  | fail
  /-- Oracle call tagged by `op : ℕ` with input encoded as `Bool`. -/
  | oracleCall (op : ℕ) (input : Bool)

/-- Position types (= response types) per shape.  All non-trivial
    responses go through `Bool` for catalogue uniformity; the full
    type-rich version is recovered by the embedding. -/
def StateProbPos : StateProbShape → Type
  | .sample _     => Bool
  | .get _        => Bool
  | .put _ _      => Unit
  | .fail         => Empty
  | .oracleCall _ _ => Bool

/-- The state+prob+oracle container.  Concretely
    `Container.FreeM sigStateProb α` is a syntactic tree of
    sample/get/put/fail/oracleCall operations. -/
def sigStateProb : Container where
  Shape := StateProbShape
  Pos   := StateProbPos

/-! ## §2  `sigInteractive E` — adds yield and visible events

Extends `sigStateProb` with two interaction-tree shapes per
Hancock--Setzer / Xia ITree (eprint §10): `yield` (silent τ step)
and `vis e` (visible event with response type `E.Resp e`).
This container backs `ITreeN n E α` in the unified picture: an
$\ITreeN$-tree is a `FreeM sigInteractive`-tree with a depth-bound
side condition, modulo the SPComp-evaluation handler. -/

-- The event signatures of the bounded interaction trees.
export UCMonad.ITreeNUC (EventSig)

/-- Shapes for the interactive extension of `sigStateProb`. -/
inductive InteractiveShape (E : EventSig) where
  /-- All shapes from the state+prob signature. -/
  | base (s : StateProbShape)
  /-- Silent τ step (continuation has unit response). -/
  | yield
  /-- Visible event with adversary-supplied response. -/
  | vis (e : E.Event)

/-- Position types for the interactive extension. -/
def InteractivePos (E : EventSig) : InteractiveShape E → Type
  | .base s => StateProbPos s
  | .yield  => Unit
  | .vis e  => E.Resp e

/-- The interactive container, parametric in an event signature `E`. -/
def sigInteractive (E : EventSig) : Container where
  Shape := InteractiveShape E
  Pos   := InteractivePos E

/-! ## §3  `sigResource` — query counting and cost tracking

The CatCrypt-side analogue of VCVio's `queryCount` / `poly_time` /
asymptotic-security infrastructure, expressed as a polynomial-functor
container.  Two shapes:

* `tickQuery op` — record one query to oracle `op`; response is `Unit`.
* `consumeStep n` — consume `n` units of (abstract) cost; response is
  `Unit`.

The cost-tracking metric is realised by a handler that lands in a
counter monad; the container is the syntactic side. -/

/-- Shapes for the resource-tracking signature. -/
inductive ResourceShape where
  /-- Record one query against oracle named `op`. -/
  | tickQuery (op : ℕ)
  /-- Consume `n` cost units (e.g.\ a step of computation). -/
  | consumeStep (n : ℕ)

/-- All resource shapes have unit continuation: the handler tracks cost
    in its own state, then proceeds. -/
def ResourcePos : ResourceShape → Type
  | .tickQuery _   => Unit
  | .consumeStep _ => Unit

/-- The resource container. -/
def sigResource : Container where
  Shape := ResourceShape
  Pos   := ResourcePos

/-! ## §3.5  `sigQuantum` — quantum instrument shapes

The container backing CatCrypt's $\mathsf{QComp}\,d$ quantum
instrument monad (eprint §11).  Quantum computation in CatCrypt is
modelled as classical control + a quantum register subject to
unitary application and projective measurement.  Two shapes are
sufficient for the polynomial-functor view; the metric structure
($d$-dimensional Hilbert space, no-cloning, etc.) lives at the
handler-evaluation side, not in the container.

Schematic shapes (analogous to $\mathsf{sigStateProb}$): unitary
operators are tagged by a `unitaryIdx : ℕ` (the underlying
`Matrix (Fin d × Fin d) ℂ` is reconstructed by the handler), and
measurements yield a `Bool` outcome (computational-basis projector;
the full $d$-outcome measurement is recovered via a coproduct of
`Bool`-shaped measurements). -/

inductive QuantumShape where
  /-- Apply a unitary tagged by index `unitaryIdx`. -/
  | applyUnitary (unitaryIdx : ℕ)
  /-- Projective measurement on register `regIdx`. -/
  | measure (regIdx : ℕ)

/-- Response type of each quantum operation: `Unit` for a unitary and `Bool` for a measurement. -/
def QuantumPos : QuantumShape → Type
  | .applyUnitary _ => Unit       -- unitary returns no classical info
  | .measure _      => Bool       -- measurement outcome

/-- The quantum container.  Adds the unitary/measurement effects.
    Combined with `sigStateProb` via `Container.coproduct`, gives
    the full quantum-classical signature realised by `QComp d`. -/
def sigQuantum : Container where
  Shape := QuantumShape
  Pos   := QuantumPos

/-! ## §3.6  `sigSideChannel` — constant-time leakage observations

The container backing CatCrypt's side-channel verification work
(`LowCTLeakTrace`, `JasminCT`).  A constant-time program is one
whose `sigSideChannel`-observable trace is independent of secret
inputs; the container makes this observation explicit at the
syntactic level.

One shape: `leakObserve evt` records a side-channel event `evt`
(branch taken, memory address accessed, table-lookup index, etc.);
the position is `Unit` because side-channel events are observation-only,
not value-yielding. -/

inductive SideChannelShape where
  /-- Record one side-channel observation event tagged by `evtId : ℕ`. -/
  | leakObserve (evtId : ℕ)

/-- Response type of a side-channel observation, which is `Unit`. -/
def SideChannelPos : SideChannelShape → Type
  | .leakObserve _ => Unit

/-- The side-channel container.  Constant-time security at the
    polynomial-functor level: a program is constant-time iff its
    `Container.coproduct sigStateProb sigSideChannel`-trace is
    independent of secret-input values. -/
def sigSideChannel : Container where
  Shape := SideChannelShape
  Pos   := SideChannelPos

/-! ## §3.7  `sigSymbolic` — symbolic-trace events

The container of the symbolic trace model ($\mathsf{Crypto/Symbolic/}$).

Shapes mirror \lean{Crypto/Symbolic/Trace.lean::TraceEntry} (the
five DY*-style trace-event constructors), with simplified position
types matching the catalogue style (`Bool`/`Unit`/ℕ tags rather
than the full `Bytes`/`Label`/`Usage` types — the embedding from
the rich types into the schematic container is the standard
catalogue refinement, parallel to `sigStateProb`'s schematic
encoding).

Cryptographic role: a symbolic-protocol program is a
$\mathrm{FreeM}(\mathsf{sigSymbolic})$-tree (modulo the rich-type
embedding). The computational reading of the terms it sends is
\lean{Crypto/Symbolic/Soundness/Interpretation.lean}, and the passive
soundness of symmetric encryption over a sent message list is
\lean{Crypto/Symbolic/Soundness/EncHidingSchedule.lean}. The container
declaration pins down enough of the categorical structure to place the
symbolic theory in the parametric polynomial-functor framework. -/

/-- Schematic shapes of the symbolic-trace effect signature.

    Mirrors `Crypto/Symbolic/Trace.lean::TraceEntry` constructors:
    msgSent, randGen, corrupt, setState, event.  Simplified to ℕ
    tags + `Bool` payload values for catalogue clarity.  An attacker
    interaction shape (`attackerInject`) is added — this is implicit
    in the traceful semantics (the attacker schedules `msgSent` and
    `setState` events) but explicit at the polynomial-functor level
    when the attacker is treated as a separate handler. -/
inductive SymbolicShape where
  /-- A protocol-emitted message (network observable). -/
  | msgSent (msgIdx : ℕ)
  /-- Fresh randomness with a label index. -/
  | randGen (labelIdx : ℕ) (lenIdx : ℕ)
  /-- Principal corruption event. -/
  | corrupt (prinIdx : ℕ)
  /-- Principal session-state update. -/
  | setState (prinIdx : ℕ) (sessIdx : ℕ) (contentIdx : ℕ)
  /-- Protocol correspondence event. -/
  | event (prinIdx : ℕ) (tagIdx : ℕ) (contentIdx : ℕ)
  /-- Attacker injection: continuation receives an attacker-supplied
      `Bool`-encoded value, read computationally as
      an oracle query. -/
  | attackerInject (channelIdx : ℕ)

/-- Position types per shape.  All "output / observable" shapes
    have `Unit` continuation (the attacker observes; the protocol
    proceeds); the attacker-input shape has `Bool` continuation. -/
def SymbolicPos : SymbolicShape → Type
  | .msgSent _          => Unit
  | .randGen _ _        => Unit
  | .corrupt _          => Unit
  | .setState _ _ _     => Unit
  | .event _ _ _        => Unit
  | .attackerInject _   => Bool

/-- The symbolic-trace container.  Combined with `sigStateProb` via
    `Container.coproduct`, gives the signature of a symbolic protocol
    with a computational reading: such a program is a
    $\mathrm{FreeM}(\mathsf{sigStateProb} \oplus^c \mathsf{sigSymbolic})$
    tree. -/
def sigSymbolic : Container where
  Shape := SymbolicShape
  Pos   := SymbolicPos

/-! ## §4  Container coproduct

The disjoint-union combinator: `C₁ + C₂` has shape set
`C₁.Shape ⊔ C₂.Shape` and positions split by which side a shape
came from.  Categorically this is the coproduct in the category
of containers; cryptographically this is the *monoidal product*
on packages (eprint `prop:tensor-as-coproduct`).  A package over
`C₁ + C₂` decomposes uniquely as a pair of packages over `C₁` and
over `C₂` with disjoint state. -/

/-- The coproduct of two containers. -/
def Container.coproduct (C₁ C₂ : Container) : Container where
  Shape := C₁.Shape ⊕ C₂.Shape
  Pos s := match s with
    | .inl s₁ => C₁.Pos s₁
    | .inr s₂ => C₂.Pos s₂

@[inherit_doc] notation:65 C₁ " ⊕ᶜ " C₂ => Container.coproduct C₁ C₂

/-! ## §5  Extension morphisms

Adding effects to a container is *structurally additive*: the
inclusion `C ↪ C ⊕ᶜ C'` is a container morphism in the obvious way,
and the induced free-monad morphism preserves `ret`/`bind`
(\lean{Container.Morphism.mapFreeM_ret},
\lean{Container.Morphism.mapFreeM_bind}) without any proof
obligation beyond *defining* the morphism. -/

/-- The left inclusion `C₁ ↪ C₁ ⊕ᶜ C₂`. -/
def Container.inl (C₁ C₂ : Container) : C₁.Morphism (C₁ ⊕ᶜ C₂) where
  shapeMap := Sum.inl
  posMap _ := _root_.id

/-- The right inclusion `C₂ ↪ C₁ ⊕ᶜ C₂`. -/
def Container.inr (C₁ C₂ : Container) : C₂.Morphism (C₁ ⊕ᶜ C₂) where
  shapeMap := Sum.inr
  posMap _ := _root_.id

/-! ### Worked instances of extension morphisms -/

/-- Embedding `sigStateProb` into `sigInteractive E`: every
    state-prob shape lifts to its `.base` interactive shape. -/
def stateProbToInteractive (E : EventSig) :
    sigStateProb.Morphism (sigInteractive E) where
  shapeMap := InteractiveShape.base
  posMap _ := _root_.id

/-- Adding resource tracking to a state-prob program: the right
    inclusion of the coproduct.  This realises the parametricity
    claim for $\Sigma_\mathsf{resource}$ — extension is purely
    additive with no proof obligation on existing programs. -/
def stateProbWithResource :
    sigStateProb.Morphism (sigStateProb ⊕ᶜ sigResource) :=
  Container.inl sigStateProb sigResource

/-- Adding resource tracking to an interactive program. -/
def interactiveWithResource (E : EventSig) :
    (sigInteractive E).Morphism (sigInteractive E ⊕ᶜ sigResource) :=
  Container.inl (sigInteractive E) sigResource

/-- Adding quantum effects to a state-prob program. -/
def stateProbWithQuantum :
    sigStateProb.Morphism (sigStateProb ⊕ᶜ sigQuantum) :=
  Container.inl sigStateProb sigQuantum

/-- Adding side-channel observation to a state-prob program. -/
def stateProbWithSideChannel :
    sigStateProb.Morphism (sigStateProb ⊕ᶜ sigSideChannel) :=
  Container.inl sigStateProb sigSideChannel

/-- The combined "side-channel + resource" extension of state+prob —
    a constant-time-verified protocol with explicit cost accounting.
    Demonstrates that the framework composes effects associatively
    via repeated coproduct: each new dimension is one more
    `Container.inl`. -/
def stateProbWithSideChannelAndResource :
    sigStateProb.Morphism
      (sigStateProb ⊕ᶜ (sigSideChannel ⊕ᶜ sigResource)) :=
  Container.inl sigStateProb (sigSideChannel ⊕ᶜ sigResource)

/-- Adding symbolic-trace events to a state-prob program.  This is
    the structural setup for a computational reading of a symbolic protocol: a
    symbolic protocol lives in
    $\mathrm{FreeM}(\mathsf{sigStateProb} \oplus^c \mathsf{sigSymbolic})$. -/
def stateProbWithSymbolic :
    sigStateProb.Morphism (sigStateProb ⊕ᶜ sigSymbolic) :=
  Container.inl sigStateProb sigSymbolic

/-- The "drop symbolic" container morphism: any program in
    $\mathsf{sigStateProb} \oplus^c \mathsf{sigSymbolic}$ that the
    handler interprets as a $\mathsf{sigStateProb}$-program (modulo
    the interpretation of the primitives) lifts back via
    this inclusion: the
    extension is purely additive, and the handler's job is to
    interpret each symbolic shape into the underlying state+prob
    program. -/
def stateProbDropSymbolic :
    sigStateProb.Morphism (sigStateProb ⊕ᶜ sigSymbolic) :=
  Container.inl sigStateProb sigSymbolic

/-! ## §6  Smoke tests

A handful of `rfl` examples confirming the constructions compose. -/

example (E : EventSig) :
    (stateProbToInteractive E).shapeMap (.fail) = .base .fail := rfl

example :
    (stateProbWithResource).shapeMap (.fail) = .inl .fail := rfl

/-- The empty event signature (no adversary-visible events). -/
abbrev emptyEventSig : EventSig := UCMonad.ITreeNUC.emptyEvSig

/-- The induced free-monad morphism on a single-shape program. -/
example {α : Type} (a : α) :
    (stateProbToInteractive emptyEventSig).mapFreeM
      (Container.FreeM.ret a : sigStateProb.FreeM α) =
    Container.FreeM.ret a := rfl

/-- The symbolic-extension morphism `Container.inl` shape map sends
    `sigStateProb` shapes to `Sum.inl`-tagged shapes in the
    coproduct. -/
example :
    stateProbWithSymbolic.shapeMap (.fail) = .inl .fail := rfl

/-- A `sigSymbolic` program with one `msgSent` step + return is
    representable as a `Container.FreeM` tree.  Sanity check that
    the catalogue's symbolic container has the expected shape. -/
example :
    (Container.FreeM.op (C := sigSymbolic)
       (.msgSent 0)
       (fun _ => Container.FreeM.ret true) : sigSymbolic.FreeM Bool)
    = .op (.msgSent 0) (fun _ => .ret true) := rfl

/-- The symbolic `attackerInject` shape produces a `Bool`-valued
    continuation: the polynomial-functor type of an attacker-injected
    value is exactly what the handler-side advantage games expect. -/
example :
    sigSymbolic.Pos (.attackerInject 0) = Bool := rfl

/-- Composing symbolic and resource extensions: a symbolic trace
    annotated with cost. -/
example :
    sigStateProb.Morphism
      (sigStateProb ⊕ᶜ (sigSymbolic ⊕ᶜ sigResource)) :=
  Container.inl sigStateProb (sigSymbolic ⊕ᶜ sigResource)

/-! ## §7  Catalogue summary

The eprint and companion paper claim that the framework is
**parametric in any container** $\Sigma$, with the cryptographic
theorems applying uniformly.  This file ships three concrete
instances ($\Sigma_\mathsf{StateProb}$, $\Sigma_\mathsf{Interactive}$,
$\Sigma_\mathsf{Resource}$) plus the `Container.coproduct`
combinator and the extension morphisms that show extension is
additive.  Further extensions catalogued in the companion paper
($\Sigma_\mathsf{quantum}$, $\Sigma_\mathsf{choreographic}$,
$\Sigma_\mathsf{side-channel}$, $\Sigma_\mathsf{symbolic}$) follow
the same shape: define an `inductive` shape type, define a
position function, declare the `Container`, and use
`Container.coproduct` to combine with existing signatures.

The categorical content of the framework is realised by:
* `CatCrypt.Crypto.Choreography.ContainerChor.Container` — the
  notion of a container.
* `Container.FreeM` — the free monad on a container.
* `Container.Morphism` + `mapFreeM` — container morphisms induce
  free-monad morphisms preserving `ret` and `bind` automatically.
* `Container.coproduct` (this file) — the monoidal product on
  packages = container coproduct.
* `Container.inl` / `Container.inr` (this file) — extension
  morphisms are the canonical inclusions.

Adding a new effect to the framework therefore costs: one
`inductive` shape declaration, one `def` for the position function,
one `Container` declaration.  No proof obligations.
-/

/-! ## Smoke tests: catalogue containers via Mathlib `PFunctor`

The `Container.toPFunctor` bridge of `ContainerPFunctor.lean` lets
each catalogue container be viewed as a Mathlib polynomial functor.
The following examples exercise the bridge on each entry. -/

section CataloguePFunctorSmokeTests

open CatCrypt.Crypto.Choreography.ContainerChor

/-- The state-prob signature, as a Mathlib `PFunctor`. -/
example : PFunctor.{0, 0} := sigStateProb.toPFunctor

/-- The resource signature, as a Mathlib `PFunctor`. -/
example : PFunctor.{0, 0} := sigResource.toPFunctor

/-- The quantum signature, as a Mathlib `PFunctor`. -/
example : PFunctor.{0, 0} := sigQuantum.toPFunctor

/-- The side-channel signature, as a Mathlib `PFunctor`. -/
example : PFunctor.{0, 0} := sigSideChannel.toPFunctor

/-- The symbolic signature, as a Mathlib `PFunctor`. -/
example : PFunctor.{0, 0} := sigSymbolic.toPFunctor

/-- The interactive signature, as a Mathlib `PFunctor`, parametric in
the event signature. -/
example (E : EventSig) : PFunctor.{0, 0} := (sigInteractive E).toPFunctor

/-- Round-trip: any catalogue container reconstructs from its `PFunctor`. -/
example : Container.ofPFunctor sigStateProb.toPFunctor = sigStateProb :=
  Container.ofPFunctor_toPFunctor sigStateProb

/-- The container coproduct's underlying `PFunctor` is the polynomial-functor
sum.  This makes the sum-of-theories framing of
`Hyland--Plotkin--Power 2006` directly available through Mathlib. -/
example (C₁ C₂ : Container) : PFunctor.{0, 0} :=
  (C₁ ⊕ᶜ C₂).toPFunctor

end CataloguePFunctorSmokeTests

end CatCrypt.Crypto.UnifiedContainer
