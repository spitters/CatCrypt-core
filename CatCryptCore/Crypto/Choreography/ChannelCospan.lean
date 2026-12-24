/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.ChannelCapUC

/-!
# Capability-annotated channels as decorated cospans

Two parties sharing a wire form a cospan `A → N ← B` glued at a common apex `N`,
with the `⟨read, drop, tamper⟩` capability plus a leakage map as the apex's
**decoration**. This is the variable-sharing paradigm of open systems (Baez,
*Double Categories of Open Systems: the Cospan Approach*), the sibling of the
information-flow `coPara`/lens paradigm the rest of the UC layer uses.

The file gives the decorated-cospan **presentation**: the data of the double
structure together with the channel-specific laws. The apex coherence reduces to
the standard coproduct coherence; the content proved here is the decoration
algebra and its interaction with the capability climb.

## Contents

* `ChannelCap.join` / `ChannelCap.reliable` — the decoration join-semilattice
  with a bottom (a reliable secure channel, below `secure`). Series composition
  combines capabilities by componentwise disjunction.
* `ChannelCospan A B` — a decorated channel cospan: apex `Wire`, legs `send` and
  `recv`, capability `cap`, and leakage `leak`.
* `hcomp` — horizontal (series/relay) composition, gluing apexes and joining
  capabilities; `weakest_link_left` / `weakest_link_right` state that a chain is
  as weak as its weakest link.
* `BusChannel` / `broadcastBus` — the multiparty hypergraph node: many legs glued
  at one apex, which the binary cospan form cannot express.
* `outerShell` / `exoskeleton` — the two erasure maps; `outerShell_hcomp` states
  that the capability is a monoid homomorphism from series composition into
  `(⊔, reliable)`.
* `CapRefines` — the vertical cell (capability climb); `capRefines_hcomp` is the
  interchange law and `capRefines_of_realization` bridges to the UC-layer
  `ChannelRealization`.

## References

* John C. Baez. *Double Categories of Open Systems: the Cospan Approach*.
  arXiv:2509.22584 (2025).
* Brendan Fong. *Decorated Cospans*. Theory and Applications of Categories, 2015.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto
open scoped ENNReal

universe u v

/-! ## Section 1: The decoration join-semilattice

Series composition of two channels grants the adversary every power granted by
either segment, so capabilities combine by componentwise disjunction. This makes
the capability triple a bounded join-semilattice whose bottom is a reliable
secure channel — one that grants the adversary no power at all, not even to drop.
-/

/-- Series composition of two capabilities: the adversary keeps every power
    granted by either segment. -/
def ChannelCap.join (c d : ChannelCap) : ChannelCap :=
  ⟨c.read || d.read, c.drop || d.drop, c.tamper || d.tamper⟩

/-- The reliable secure channel: the adversary is granted no power, not even to
    drop. This is the bottom of the capability lattice, strictly below `secure`
    (which still permits drops). -/
def ChannelCap.reliable : ChannelCap := ⟨false, false, false⟩

/-- A capability is below its join with another capability on the right. -/
theorem ChannelCap.le_join_left (c d : ChannelCap) : c ≤ c.join d := by
  obtain ⟨cr, cd, ct⟩ := c; obtain ⟨dr, dd, dt⟩ := d
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp_all [ChannelCap.join]

/-- A capability is below its join with another capability on the left. -/
theorem ChannelCap.le_join_right (c d : ChannelCap) : d ≤ c.join d := by
  obtain ⟨cr, cd, ct⟩ := c; obtain ⟨dr, dd, dt⟩ := d
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp_all [ChannelCap.join]

/-- The join of two capabilities is below every common upper bound of them. -/
theorem ChannelCap.join_le {c d e : ChannelCap} (hc : c ≤ e) (hd : d ≤ e) :
    c.join d ≤ e := by
  obtain ⟨cr, cd, ct⟩ := c; obtain ⟨dr, dd, dt⟩ := d; obtain ⟨er, ed, et⟩ := e
  obtain ⟨hcr, hcd, hct⟩ := hc; obtain ⟨hdr, hdd, hdt⟩ := hd
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
    simp_all [ChannelCap.join, Bool.or_eq_true] <;> tauto

/-- The capability triple is a join-semilattice under `join`. -/
instance : SemilatticeSup ChannelCap where
  sup := ChannelCap.join
  le_sup_left := ChannelCap.le_join_left
  le_sup_right := ChannelCap.le_join_right
  sup_le _ _ _ := ChannelCap.join_le

/-- `reliable` is the bottom of the capability order. -/
instance : OrderBot ChannelCap where
  bot := ChannelCap.reliable
  bot_le c := by
    obtain ⟨cr, cd, ct⟩ := c
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp_all [ChannelCap.reliable]

/-- The lattice supremum of capabilities is `ChannelCap.join`. -/
@[simp] theorem ChannelCap.sup_eq_join (c d : ChannelCap) : c ⊔ d = c.join d := rfl

/-- The bottom capability is `ChannelCap.reliable`. -/
@[simp] theorem ChannelCap.bot_eq_reliable : (⊥ : ChannelCap) = ChannelCap.reliable := rfl

/-- The reliable channel is strictly stronger than `secure`: it grants no drop
    power, whereas `secure` does. -/
theorem ChannelCap.reliable_lt_secure : ChannelCap.reliable < ChannelCap.secure := by
  refine lt_of_le_of_ne ?_ (by decide)
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp_all [ChannelCap.reliable]

/-! ## Section 2: The decorated channel cospan

A channel from boundary `A` to boundary `B` is a cospan `A → Wire ← B` — both
parties map their ports into a shared wire — decorated by a capability and a
leakage map on the wire. The leakage records what the adversary observes; the
capability records which wire operations the adversary may perform.
-/

/-- A decorated channel cospan from boundary `A` to boundary `B`: a shared wire
    apex with legs from each boundary, decorated by a capability and a leakage
    map. -/
structure ChannelCospan (A B : Type u) where
  /-- The shared wire apex. -/
  Wire : Type u
  /-- The sender's boundary embeds into the wire. -/
  send : A → Wire
  /-- The receiver's boundary embeds into the wire. -/
  recv : B → Wire
  /-- The adversary's capability on this wire. -/
  cap : ChannelCap
  /-- The type the adversary observes. -/
  Leak : Type u
  /-- The wire observation exposed to the adversary. -/
  leak : Wire → Leak

/-- The identity channel on `A`: a perfect reliable wire, the wire being `A`
    itself with both legs the identity and no adversary power. -/
def ChannelCospan.idChannel (A : Type u) : ChannelCospan A A where
  Wire := A
  send := id
  recv := id
  cap := ChannelCap.reliable
  Leak := A
  leak := id

/-! ## Section 3: Horizontal composition (series / relay)

Two channels compose in series by gluing at the shared boundary `B` (the relay):
the composite wire is the coproduct of the two wires, and the composite
capability is the join — the adversary acts on each segment with that segment's
power, so a chain is as weak as its weakest link.
-/

/-- Series composition of channels `f : A ↝ B` and `g : B ↝ C`: glue the wires at
    the relay boundary `B` and join the capabilities. -/
def ChannelCospan.hcomp {A B C : Type u} (f : ChannelCospan A B)
    (g : ChannelCospan B C) : ChannelCospan A C where
  Wire := f.Wire ⊕ g.Wire
  send := Sum.inl ∘ f.send
  recv := Sum.inr ∘ g.recv
  cap := f.cap ⊔ g.cap
  Leak := f.Leak ⊕ g.Leak
  leak := Sum.map f.leak g.leak

/-- The capability of a series composition is the join of the capabilities of the two segments. -/
@[simp] theorem ChannelCospan.hcomp_cap {A B C : Type u} (f : ChannelCospan A B)
    (g : ChannelCospan B C) : (f.hcomp g).cap = f.cap ⊔ g.cap := rfl

/-- A chain is at least as weak as its first segment. -/
theorem ChannelCospan.weakest_link_left {A B C : Type u} (f : ChannelCospan A B)
    (g : ChannelCospan B C) : f.cap ≤ (f.hcomp g).cap :=
  le_sup_left

/-- A chain is at least as weak as its second segment. -/
theorem ChannelCospan.weakest_link_right {A B C : Type u} (f : ChannelCospan A B)
    (g : ChannelCospan B C) : g.cap ≤ (f.hcomp g).cap :=
  le_sup_right

/-- The decoration of a series composition is associative: chaining three
    channels yields the same capability regardless of grouping. -/
theorem ChannelCospan.hcomp_cap_assoc {A B C D : Type u} (f : ChannelCospan A B)
    (g : ChannelCospan B C) (h : ChannelCospan C D) :
    ((f.hcomp g).hcomp h).cap = (f.hcomp (g.hcomp h)).cap := by
  simp only [ChannelCospan.hcomp_cap, ChannelCap.sup_eq_join, ChannelCap.join,
    Bool.or_assoc]

/-- Composing on the left with an identity channel leaves the capability
    unchanged. -/
@[simp] theorem ChannelCospan.idChannel_hcomp_cap {A B : Type u}
    (f : ChannelCospan A B) : ((ChannelCospan.idChannel A).hcomp f).cap = f.cap := by
  obtain ⟨_, _, _, ⟨cr, cd, ct⟩, _, _⟩ := f; rfl

/-- Composing on the right with an identity channel leaves the capability
    unchanged. -/
@[simp] theorem ChannelCospan.hcomp_idChannel_cap {A B : Type u}
    (f : ChannelCospan A B) : (f.hcomp (ChannelCospan.idChannel B)).cap = f.cap := by
  obtain ⟨_, _, _, ⟨cr, cd, ct⟩, _, _⟩ := f
  simp only [ChannelCospan.hcomp_cap, ChannelCospan.idChannel, ChannelCap.sup_eq_join,
    ChannelCap.join, ChannelCap.reliable, Bool.or_false]

/-! ## Section 4: The multiparty hypergraph node

A binary cospan glues two boundaries at one wire. Gluing many boundaries at one
wire — a broadcast bus — is the hypergraph node the binary form cannot express.
This is where the variable-sharing paradigm pays off over the plug-based
information-flow view.
-/

/-- A multiparty channel: a single shared wire with a leg from each party's
    ports, decorated by one capability and a leakage map. -/
structure BusChannel (ι : Type v) (Port : ι → Type u) where
  /-- The shared broadcast wire. -/
  Wire : Type u
  /-- Each party embeds its ports into the shared wire. -/
  leg : (i : ι) → Port i → Wire
  /-- The adversary's capability on the bus. -/
  cap : ChannelCap
  /-- The type the adversary observes. -/
  Leak : Type u
  /-- The wire observation exposed to the adversary. -/
  leak : Wire → Leak

/-- The broadcast bus over a common message type: every party reads and writes
    the same wire, which carries a `Msg`. The adversary observes the wire
    according to `cap` via `leak`. -/
def broadcastBus (ι : Type v) (Msg Leak : Type u) (cap : ChannelCap)
    (leak : Msg → Leak) : BusChannel ι (fun _ => Msg) where
  Wire := Msg
  leg := fun _ => id
  cap := cap
  Leak := Leak
  leak := leak

/-- A binary channel cospan is the two-party bus: sender and receiver as the two
    legs into a shared wire. -/
def ChannelCospan.toBus {A B : Type u} (f : ChannelCospan A B) :
    BusChannel Bool (fun b => match b with | true => A | false => B) where
  Wire := f.Wire
  leg := fun b => match b with
    | true => f.send
    | false => f.recv
  cap := f.cap
  Leak := f.Leak
  leak := f.leak

/-! ## Section 5: The erasure maps (outer shell and exoskeleton)

Every decorated cospan double category maps onto two simpler ones (Baez): the
**outer shell** keeps only the boundary decoration, and the **exoskeleton** keeps
the wire but forgets the decoration. Here the outer shell is the capability
itself, and forgetting it down to the join-monoid is a homomorphism from series
composition.
-/

/-- The outer shell of a channel: its capability, forgetting the wire internals.
    This is the boundary summary that composes by the join monoid. -/
def ChannelCospan.outerShell {A B : Type u} (f : ChannelCospan A B) : ChannelCap :=
  f.cap

/-- The outer shell is a monoid homomorphism from series composition into the
    capability join monoid: the capability of a chain is the join of the
    segments' capabilities. -/
@[simp] theorem ChannelCospan.outerShell_hcomp {A B C : Type u}
    (f : ChannelCospan A B) (g : ChannelCospan B C) :
    (f.hcomp g).outerShell = f.outerShell ⊔ g.outerShell := rfl

/-- The outer shell of the identity channel is the monoid unit. -/
@[simp] theorem ChannelCospan.outerShell_idChannel (A : Type u) :
    (ChannelCospan.idChannel A).outerShell = ⊥ := rfl

/-- The exoskeleton of a channel: the wire and its legs with the decoration
    stripped to a trivial reliable observation. -/
def ChannelCospan.exoskeleton {A B : Type u} (f : ChannelCospan A B) :
    ChannelCospan A B where
  Wire := f.Wire
  send := f.send
  recv := f.recv
  cap := ChannelCap.reliable
  Leak := PUnit
  leak := fun _ => PUnit.unit

/-- The exoskeleton of a channel has the reliable capability. -/
@[simp] theorem ChannelCospan.exoskeleton_cap {A B : Type u}
    (f : ChannelCospan A B) : f.exoskeleton.cap = ChannelCap.reliable := rfl

/-! ## Section 6: Vertical cells — the capability climb

The vertical direction of the double structure is the capability climb: refining
a channel to a stronger one (fewer adversary powers). At the structural level
this is the order `g.cap ≤ f.cap`; at the game level it is witnessed by a
`ChannelRealization`. The two directions satisfy interchange: refining both
segments of a series refines the whole.
-/

/-- A vertical cell: `g` refines `f` when `g` grants the adversary no more power
    than `f`. This is the structural shadow of a `ChannelRealization` from the
    weaker channel `f` to the stronger channel `g`. -/
def ChannelCospan.CapRefines {A B : Type u} (f g : ChannelCospan A B) : Prop :=
  g.cap ≤ f.cap

/-- Capability refinement of channels is reflexive. -/
theorem ChannelCospan.CapRefines.refl {A B : Type u} (f : ChannelCospan A B) :
    f.CapRefines f := le_refl _

/-- Capability refinement of channels is transitive. -/
theorem ChannelCospan.CapRefines.trans {A B : Type u} {f g h : ChannelCospan A B}
    (hfg : f.CapRefines g) (hgh : g.CapRefines h) : f.CapRefines h :=
  le_trans hgh hfg

/-- **Interchange.** Refining both segments of a series composition refines the
    whole: horizontal composition of channels respects the vertical capability
    climb. -/
theorem ChannelCospan.capRefines_hcomp {A B C : Type u}
    {f f' : ChannelCospan A B} {g g' : ChannelCospan B C}
    (hf : f.CapRefines f') (hg : g.CapRefines g') :
    (f.hcomp g).CapRefines (f'.hcomp g') := by
  simp only [ChannelCospan.CapRefines, ChannelCospan.hcomp_cap]
  exact sup_le_sup hf hg

/-- A UC-layer `ChannelRealization` supplies the capability climb of a vertical
    cell: realizing a stronger channel from a weaker one is, at the structural
    level, a refinement of capabilities. -/
theorem ChannelCospan.capRefines_of_realization {cap_weak cap_strong : ChannelCap}
    {ε : ℝ≥0∞} {spec : UCSpec}
    {real : spec.hon → SPComp (spec.out ⊕ spec.leak)}
    {strong : spec.hon → SPComp (spec.out ⊕ spec.sim_if)}
    (hR : ChannelRealization cap_weak cap_strong ε spec real strong) :
    cap_strong ≤ cap_weak :=
  hR.1

end CatCrypt.Crypto.Choreography
