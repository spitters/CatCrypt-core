/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.DummyAdversary
public import CatCryptCore.Crypto.ProtBicatCoalgebra

/-!
# Constructive / Abstract Cryptography ⟺ dummy-adversary UC

A machine-checked statement, for single-shot systems, of the correspondence between
Maurer's Constructive Cryptography (CC) and CatCrypt's UC emulation. For interactive
systems the corresponding equivalence is that of strong simulatability with UC
(Küsters, Datta, Mitchell, Ramanathan, J. Cryptology 21(4), 2008, Def. 6, Thm. 16; the
direction from UC to strong simulatability holds for network-predictable protocols).

CC's construction notion is *adversary-free*: a resource `π` **constructs** an
ideal resource `F` when there is a single **converter / simulator** `σ` such
that the real system and the ideal system (with `σ` attached to `F`'s interface)
are indistinguishable to the **distinguisher pseudo-metric**. There is no `∀A`
quantifier — the environment is the distinguisher, and the adversary is the
*dummy* (a relay). Canetti's dummy-adversary theorem is exactly the statement
that this adversary-free form is equivalent to the `∀A ∃S` UC definition.

## Credit

* **R. Canetti** — the dummy-adversary theorem (UC's `∀A ∃S` collapses to the
  dummy adversary), the content of `CatCrypt.Crypto.ucEmulates_iff_dummy`.
* **U. Maurer** — Constructive Cryptography (TOSCA 2011, Def. 3: the converter-based,
  distinguisher-metric construction notion mechanized here, security condition only);
  **U. Maurer, R. Renner** — Abstract Cryptography (ICS 2011, App. C.1, a remark on the
  relation to UC).
* **R. Küsters, A. Datta, J. C. Mitchell, A. Ramanathan** — strong simulatability
  (`∃ S ∀ E`) is equivalent to UC for network-predictable protocols (J. Cryptology 2008,
  Def. 6, Thm. 16).
* **A. Lochbihler, S. R. Sefidgar, D. Basin, U. Maurer** — the prior
  formalization of CC in CryptHOL/Isabelle (CSF 2019). The present file is a
  *statement of the correspondence*, not a first equivalence.

## What is proved

### Single-shot (primary)

* `CCConstructs ε π F` — the CC construction predicate: `∃ σ, sdist π (F ∘ₖ σ) ≤ ε`,
  the converter `σ` plus the `sdist` distinguisher pseudo-metric, no adversary
  quantifier. This is definitionally `EmulatesDummy` (`CatCryptCore.Crypto.DummyAdversary`).
* `ccConstructs_iff_ucEmulates` — `CCConstructs ε π F ↔ ∀ view, UCEmulates ε … π F`.
  The bridge is `ucEmulates_iff_dummy` (Canetti's dummy-adversary theorem):
  the CC converter `σ` *is* the dummy simulator, and UC's `∀A ∃S` follows by the
  absorption argument (`sdist_dummy_absorb`) that reads `A` into the distinguisher.
* Non-vacuity: `ccConstructs_perfect_witness` reuses `Example.emulatesDummy_perfect`,
  a perfect (`ε = 0`) construction whose converter is **not** the identity relay;
  `Example.identity_sim_fails` (`1 ≤ sdist π F`) shows the identity converter cannot
  achieve it, so the correspondence has content beyond `UCEmulates_of_sdist`.

### Reactive (secondary)

Reactive resources are `TCoalg SPComp` (probabilistic I/O automata as coalgebras,
`ProtBicatCoalgebra.lean`). A CC construction between reactive resources is a
**bisimulation / simulation** (`CCReactiveConstructs`). It yields the coPara /
UC converter through `bisim_to_protMor`, and — via the standard-layer plumbing
`factPre_of_protMor` + `ExactUCEmulates_of_factPre` — the reactive UC emulation
`ExactUCEmulates` over `SPComp` (`reactive_cc_exactUCEmulates`). Nothing beyond
`bisim_to_protMor` (and the existing `UCMonad SPComp` instance) is needed: the
bijective left leg of the bisimulation gives the coalgebra map, the coalgebra map
gives the `ProtMor` (whose `sim` field is the converter), and the standard layer
turns the `ProtMor` into exact UC emulation.

## Resolved / reported unclarities

1. **Distinguisher class.** `sdist` is the supremum over **all** distinguishers. The
   version over an admissibility class, with `ucCdist` in place of `sdist`, is
   `ccConstructsCdist_iff_ucEmulatesCdist` (`CatCryptCore.Crypto.CompUCEquivalence`).
2. **Reactive vs single-shot.** Handled by the reactive fragment above: the
   single-shot form is one-shot input→output; the reactive form is the coalgebraic
   (streaming) resource, and CC's simulation there is a coalgebra bisimulation.
3. **Interface / converter structure.** CC's converter acts on the adversary interface
   only: it is the simulator `σ` on the leakage interface of the ideal resource, the
   reparametrisation of a 2-cell of the protocol bicategory.
4. **Composition.** CC's defining virtue is composability (converters compose,
   constructions chain). Its UC image is `UCEmulates_trans` / `UCEmulates_trans_hetero`
   (single-shot) and `ExactUCEmulates_trans` / `factPre_trans` (reactive). The
   Task-PIOA compositional-security result (Canetti–Lynch) is the same statement in
   the PIOA model.

## RSIM / Task-PIOA note

RSIM (Backes–Pfitzmann–Waidner reactive simulatability) and Task-PIOA
(Canetti–Lynch) simulatability are both **bisimulation of reactive systems** — the
same substrate as `TCoalg SPComp`. Under the coalgebra bridge a reactive-simulation
witness is a `Bisimulation`, so `UC ⟺ RSIM` (at the information-theoretic level)
reduces to the reactive fragment here: `reactive_cc_exactUCEmulates` is the shared
`bisim → ProtMor → ExactUCEmulates` core. We do **not** formalize a full RSIM /
Task-PIOA model (scheduler, task structure); this is the reduction, not the model.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Bridges.ConstructiveCryptoUC

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto

open scoped ENNReal

/-! ## Part 1: the single-shot CC construction and its UC equivalence -/

/-- **Maurer–Renner construction (single-shot).** The resource `π` *constructs*
    the ideal resource `F` within `ε` when there is a **converter / simulator** `σ`
    turning `F`'s interface into `π`'s such that `π` and `F ∘ₖ σ` are within `ε` in
    the **distinguisher pseudo-metric** `sdist`.

    There is **no adversary quantifier**: the environment is the distinguisher
    (`sdist` is the sup over all of them) and the adversary is the implicit *dummy*
    (a relay). This is definitionally `EmulatesDummy` — the whole point of the
    correspondence is that the CC construction notion is UC against the dummy. -/
def CCConstructs {hon out leak sim_if : Type} (ε : ℝ≥0∞)
    (π : hon → SPComp (out ⊕ leak)) (F : hon → SPComp (out ⊕ sim_if)) : Prop :=
  ∃ σ : sim_if → SPComp leak,
    sdist π (fun a => SPComp.bind (F a) (mapSum SPComp.pure σ)) ≤ ε

/-- The CC construction predicate is, on the nose, emulation against the dummy
    adversary. -/
theorem ccConstructs_iff_emulatesDummy {hon out leak sim_if : Type} {ε : ℝ≥0∞}
    (π : hon → SPComp (out ⊕ leak)) (F : hon → SPComp (out ⊕ sim_if)) :
    CCConstructs ε π F ↔ EmulatesDummy ε π F := Iff.rfl

/-- **CC ⟺ dummy-adversary UC (single-shot).** A Maurer–Renner construction within
    `ε` is exactly UC emulation within `ε` against **every** adversary and **every**
    environment view. The bridge is Canetti's dummy-adversary theorem
    `ucEmulates_iff_dummy`: the CC converter `σ` is the dummy simulator, and the UC
    `∀A ∃S` form is recovered by absorbing `A` into the distinguisher
    (`sdist_dummy_absorb`), the simulator against `A` being `σ` post-composed with `A`.

    (genuine UC) -/
theorem ccConstructs_iff_ucEmulates {hon out leak sim_if : Type} {ε : ℝ≥0∞}
    (π : hon → SPComp (out ⊕ leak)) (F : hon → SPComp (out ⊕ sim_if)) :
    CCConstructs ε π F ↔
      ∀ view : Type, UCEmulates ε ⟨hon, out, leak, sim_if, view⟩ π F :=
  (ccConstructs_iff_emulatesDummy π F).trans (ucEmulates_iff_dummy π F).symm

/-! ### Non-vacuity (single-shot)

Reuse the concrete perfect example of `CatCryptCore.Crypto.DummyAdversary`: the converter
transforms the ideal leak `false` into the real leak `true`, a
non-identity converter. -/

/-- A concrete perfect (`ε = 0`) CC construction whose converter is **not** the
    identity relay. -/
theorem ccConstructs_perfect_witness :
    CCConstructs 0 Example.π Example.F :=
  Example.emulatesDummy_perfect

/-- The identity converter cannot witness the construction: the distinguisher that
    reads the leaked bit separates the real leak `true` from the ideal leak `false`,
    so `1 ≤ sdist π F`. Hence the correspondence carries content beyond the trivial
    `UCEmulates_of_sdist` (which would need converter = identity). -/
theorem ccConstructs_identity_converter_fails :
    (1 : ℝ≥0∞) ≤ sdist Example.π Example.F :=
  Example.identity_sim_fails

/-- The perfect construction, pushed through the correspondence, is UC-secure against
    every adversary and view (genuine UC): the simulator is the converter, which maps
    the ideal leak `false` to the real leak `true`. -/
theorem ccConstructs_perfect_ucEmulates :
    ∀ view : Type, UCEmulates 0 ⟨Unit, Unit, Bool, Bool, view⟩ Example.π Example.F :=
  (ccConstructs_iff_ucEmulates Example.π Example.F).mp ccConstructs_perfect_witness

/-! ## Part 2: the reactive fragment

CC's resources are reactive systems. We model them as `TCoalg SPComp` — probabilistic
I/O automata as coalgebras (`ProtBicatCoalgebra.lean`). A CC construction between
reactive resources is a **simulation**: a bisimulation whose left projection is a
bijection. This yields the coPara converter (`bisim_to_protMor`) and then, via the
standard (metric-free) layer, exact reactive UC emulation. -/

/-- **CC construction between reactive resources.** A bisimulation `R` between the
    reactive resources `C₁` and `C₂` whose left projection is a bijection — a
    two-sided simulation relating their transition behaviors. This is CC's reactive
    construction: the converter is read off the (bijective) simulation relation. -/
def CCReactiveConstructs {A : Type} (C₁ C₂ : UCMonad.TCoalg SPComp A) : Prop :=
  ∃ R : UCMonad.Bisimulation C₁ C₂,
    Function.Surjective R.left ∧ Function.Injective R.left

/-- **The reactive converter.** A bisimulation with bijective left leg gives the
    coPara / UC converter as a `ProtMor` whose `sim` field is the induced interface
    map (`R.toFun`). This is `bisim_to_protMor` at `T = SPComp`; nothing else is
    needed. -/
noncomputable def reactiveConverter {A : Type} {C₁ C₂ : UCMonad.TCoalg SPComp A}
    (R : UCMonad.Bisimulation C₁ C₂)
    (hs : Function.Surjective R.left) (hi : Function.Injective R.left) :
    UCMonad.ProtMor (C₁.toProtObjWith C₁.State id)
      (C₂.toProtObjWith C₁.State (R.toFun hs)) :=
  UCMonad.bisim_to_protMor R hs hi

/-- **Reactive CC ⟹ reactive UC emulation.** A CC construction between reactive
    resources (a bisimulation with bijective left leg) yields **exact** UC emulation
    of the reactive resources over `SPComp`: the ideal resource `C₂` (equipped with
    the induced interface map as its protocol) exactly UC-emulates the real resource
    `C₁`. The proof is the standard-layer chain
    `bisim_to_protMor → factPre_of_protMor → ExactUCEmulates_of_factPre`; the
    `ProtMor`'s `sim` field is the converter, and no metric axiom is used (exact,
    `ε = 0` emulation).

    (genuine UC) -/
theorem reactive_cc_exactUCEmulates {A view : Type}
    {C₁ C₂ : UCMonad.TCoalg SPComp A}
    (R : UCMonad.Bisimulation C₁ C₂)
    (hs : Function.Surjective R.left) (hi : Function.Injective R.left) :
    UCMonad.ExactUCEmulates (T := SPComp) (view := view)
      (C₂.toProtObjWith C₁.State (R.toFun hs)).prot
      (C₁.toProtObjWith C₁.State id).prot :=
  UCMonad.ExactUCEmulates_of_factPre
    (UCMonad.factPre_of_protMor (UCMonad.bisim_to_protMor R hs hi))

/-! ### Non-vacuity (reactive)

The reflexive witness: every reactive resource CC-constructs itself via the identity
bisimulation (`strongBisim_of_coalgMap (isCoalgMap_id _)`), so `CCReactiveConstructs`
is inhabited and `reactive_cc_exactUCEmulates` produces an `ExactUCEmulates`.
A non-identity converter is exhibited in the single-shot Part 1. -/

/-- A concrete reactive resource: one state, emitting the constant honest output
    `true` at every tick. -/
noncomputable def reactiveResource : UCMonad.TCoalg SPComp Bool where
  State := Unit
  step := fun _ => SPComp.pure (.inl true)

/-- Every reactive resource CC-constructs itself (the reflexive/identity simulation),
    witnessing non-vacuity of `CCReactiveConstructs`. -/
theorem reactiveConstructs_refl_witness :
    CCReactiveConstructs reactiveResource reactiveResource := by
  refine ⟨(UCMonad.strongBisim_of_coalgMap
      (UCMonad.isCoalgMap_id reactiveResource)).toBisimulation, ?_, ?_⟩
  · exact (UCMonad.strongBisim_of_coalgMap
      (UCMonad.isCoalgMap_id reactiveResource)).left_surj
  · exact (UCMonad.strongBisim_of_coalgMap
      (UCMonad.isCoalgMap_id reactiveResource)).left_inj

end CatCrypt.Crypto.Bridges.ConstructiveCryptoUC
