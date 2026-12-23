/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCLoopbackOmega
public import CatCryptCore.Crypto.UCLoopbackMonoidal
public import CatCryptCore.ForMathlib.CategoryTheory.Monoidal.Traced
public import CatCryptCore.Crypto.UCMonad.ElgotDinatural
public import CatCryptCore.Crypto.UCMonad.ElgotClassical

/-!
# The trace of the category of port types

The unbounded loopback `Sys.loopbackω` is a trace on the symmetric monoidal category `SysCat`:
the class of `f : X ⊗ U ⟶ Y ⊗ U` is sent to the class of the unbounded loopback of `f` along
`U`. Each axiom of Joyal, Street and Verity is a step equivalence. The handler of the unbounded
loopback of a system is the iteration of the loop body of its handler in the Elgot structure of
`StateT τ SPComp` (`Elgot.loopbackω_toHandler`), and the handlers of the cascade, the parallel
composition, the stateless systems and the relabelling of ports are the corresponding operations
on handlers. Each law is the law of `Elgot.loopbackH` for an Elgot monad at the handlers of the
systems, read as a step map on the trivial invariant (`Elgot.stepMapOn_of_stepMapH`).

## Main definitions

* `SysObj.loopbackω`: the unbounded loopback of a bundled system.
* `SysCat.trace`: the class of the unbounded loopback.
* `SysCat.tracedCategory`: `SysCat` is a traced symmetric monoidal category.

## Main results

* `Sys.loopbackω_seq_left`, `Sys.loopbackω_seq_right`: naturality in the outer ports, for
  stateful systems.
* `Sys.loopbackω_slide`: dinaturality in the wire, for a stateful system on the wire.
* `Sys.loopbackω_empty`: vanishing for the empty wire.
* `Sys.loopbackω_loopbackω`: vanishing for a sum of wires.
* `Sys.loopbackω_par_left`: superposing on the left.
* `Sys.loopbackω_swap`: yanking.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open OmegaCompletePartialOrder CatCrypt.Crypto.Elgot

namespace Sys

variable {τ γ ρ E O E' O' X Y U V W : Type}

/-- Unfolding lemma of `ofFun`: a step. -/
theorem ofFun_step (f : E → O) (t : Unit) (e : E) : (ofFun f).step t e = SPComp.pure (t, f e) :=
  rfl
/-- The answers of the handler of a cascade are the cascade of the answers. -/
private theorem coe_toHandler_seq {τ υ E O P : Type} (S : Sys τ E O) (T : Sys υ O P) :
    ⇑(S.seq T).toHandler = cascadeF (T := SPComp) ⇑S.toHandler ⇑T.toHandler := by
  rw [toHandler_seq_link]
  rfl

/-- The answers of the handler of a parallel composition are the parallel composition of the
answers. -/
private theorem coe_toHandler_par {τ υ E O E' O' : Type} (S : Sys τ E O) (T : Sys υ E' O') :
    ⇑(S.par T).toHandler = parF (T := SPComp) ⇑S.toHandler ⇑T.toHandler := by
  rw [toHandler_par]
  rfl

/-! ## Naturality in the outer ports -/

/-- **Tightening on the event side.** A stateful system `g` on the outer events, beside the
forwarding of the wire and cascaded into `S`, commutes with the unbounded loopback. -/
theorem loopbackω_seq_left (g : Sys γ E' E) (S : Sys τ (E ⊕ X) (O ⊕ X)) :
    StepMapOn ((g.par (ofFun (id : X → X))).seq S).loopbackω (g.seq S.loopbackω)
      (fun _ => True) (fun u => (u.1.1, u.2)) :=
  stepMapOn_of_stepMapH rfl <| by
    simp only [loopbackω_toHandler, coe_toHandler_seq, coe_toHandler_par, toHandler_ofFun]
    exact loopbackH_seq_left g.toHandler S.toHandler

/-- **Tightening on the output side.** The unbounded loopback of `S` cascaded into a stateful
system `h` beside the forwarding of the wire is the unbounded loopback of `S` cascaded
into `h`. -/
theorem loopbackω_seq_right (S : Sys τ (E ⊕ X) (O ⊕ X)) (h : Sys ρ O O') :
    StepMapOn (S.seq (h.par (ofFun (id : X → X)))).loopbackω (S.loopbackω.seq h)
      (fun _ => True) (fun u => (u.1, u.2.1)) :=
  stepMapOn_of_stepMapH rfl <| by
    simp only [loopbackω_toHandler, coe_toHandler_seq, coe_toHandler_par, toHandler_ofFun]
    exact loopbackH_seq_right S.toHandler h.toHandler

/-! ## Dinaturality in the wire -/

section Slide

variable (S : Sys τ (E ⊕ X) (O ⊕ Y)) (g : Sys γ Y X)

/-- **Sliding a stateful system along the wire.** For `S` on `(E ⊕ X, O ⊕ Y)` and a system `g`
from `Y` to `X`, exchanging the states is a step map from the unbounded loopback along `X` of
`g` placed after `S` to the unbounded loopback along `Y` of `g` placed before `S`. -/
theorem loopbackω_slide :
    StepMapOn (S.seq ((ofFun (id : O → O)).par g)).loopbackω
      (((ofFun (id : E → E)).par g).seq S).loopbackω (fun _ => True) Prod.swap :=
  stepMapOn_of_stepMapH rfl <| by
    simp only [loopbackω_toHandler, coe_toHandler_seq, coe_toHandler_par, toHandler_ofFun]
    exact loopbackH_slide S.toHandler g.toHandler

end Slide

/-! ## Vanishing for the empty wire and yanking -/

/-- **Vanishing for the empty wire.** The unbounded loopback along `Empty` is the system
between the unitors. -/
theorem loopbackω_empty (S : Sys τ (E ⊕ Empty) (O ⊕ Empty)) :
    StepMapOn S.loopbackω
      ((ofFun (Equiv.sumEmpty E Empty).symm).seq (S.seq (ofFun (Equiv.sumEmpty O Empty))))
      (fun _ => True) (fun t => ((), (t, ()))) :=
  stepMapOn_of_stepMapH rfl <| by
    simp only [loopbackω_toHandler, coe_toHandler_seq, toHandler_ofFun]
    exact loopbackH_empty S.toHandler

/-- **Yanking.** The unbounded loopback of the swap of the two copies of `X` is the forwarding
system. -/
theorem loopbackω_swap :
    StepMapOn (ofFun (Equiv.sumComm X X)).loopbackω (ofFun id) (fun _ => True) id :=
  stepMapOn_of_stepMapH rfl <| by
    simp only [loopbackω_toHandler, toHandler_ofFun]
    exact loopbackH_swap

/-! ## Structure maps around a system -/

/-- A system between two stateless systems is the system on relabelled ports; the state map
keeps the state of the middle system. -/
theorem StepMapOn.ofFun_seq_seq_ofFun {EG OG : Type} (a : E → EG) (S : Sys τ EG OG)
    (b : OG → O) :
    StepMapOn ((ofFun a).seq (S.seq (ofFun b))) (S.mapPorts a b) (fun _ => True)
      (fun s => s.2.1) :=
  StepMapOn.of_step _ rfl fun s e => by
    simp [seq_step, ofFun_step, mapPorts_step, SPComp.map, SPComp.bind_assoc]

/-! ## Vanishing for a sum of wires -/

section Vanishing

variable (S : Sys τ (E ⊕ (X ⊕ Y)) (O ⊕ (X ⊕ Y)))

/-- **Vanishing for a sum of wires**, as a step map: the identity of the states is a step map
from the loopback along `X` of the loopback along `Y` of `S` (on reassociated ports) to the
loopback of `S` along `X ⊕ Y`. -/
theorem loopbackω_loopbackω :
    StepMapOn (S.mapPorts (Equiv.sumAssoc E X Y) (Equiv.sumAssoc O X Y).symm).loopbackω.loopbackω
      S.loopbackω (fun _ => True) id :=
  stepMapOn_of_stepMapH rfl <| by
    simp only [loopbackω_toHandler, toHandler_mapPorts]
    exact loopbackH_loopbackH S.toHandler

end Vanishing

/-! ## Superposing -/

section Superposing

variable (S : Sys τ (E ⊕ X) (O ⊕ X))

/-- The system `S` beside the forwarding of `W` on the left, with its wire reassociated to the
outside. -/
noncomputable abbrev parLeftWire (W : Type) : Sys (Unit × τ) ((W ⊕ E) ⊕ X) ((W ⊕ O) ⊕ X) :=
  ((ofFun (id : W → W)).par S).mapPorts (Equiv.sumAssoc W E X) (Equiv.sumAssoc W O X).symm

/-- **Superposing on the left.** The forwarding of `W` beside the unbounded loopback of `S` is
the unbounded loopback of `S` beside the forwarding of `W`. -/
theorem loopbackω_par_left :
    StepMapOn ((ofFun (id : W → W)).par S.loopbackω) (S.parLeftWire W).loopbackω
      (fun _ => True) id :=
  stepMapOn_of_stepMapH rfl <| by
    simp only [loopbackω_toHandler, coe_toHandler_par, toHandler_ofFun, toHandler_mapPorts]
    exact loopbackH_par_left S.toHandler

end Superposing

end Sys

namespace SysObj

/-- The unbounded loopback of a bundled system. -/
noncomputable def loopbackω {E O X : Type} (A : SysObj (E ⊕ X) (O ⊕ X)) : SysObj E O :=
  ⟨A.St, A.sys.loopbackω⟩

end SysObj

/-- Step equivalence is a congruence for the unbounded loopback. -/
theorem Sys.StepEq.loopbackω {E O X : Type} {A A' : SysObj (E ⊕ X) (O ⊕ X)}
    (h : Sys.StepEq A A') : Sys.StepEq A.loopbackω A'.loopbackω :=
  Sys.StepEq.map (fun A => A.loopbackω)
    (fun _ _ ⟨_, _, h⟩ => ⟨_, _, Sys.loopbackω_stepMap_on h⟩) h

namespace SysCat

open CategoryTheory MonoidalCategory

/-- The trace of `f : X ⊗ U ⟶ Y ⊗ U`: the class of the unbounded loopback along `U`. -/
noncomputable def trace (U : SysCat) {X Y : SysCat} (f : X ⊗ U ⟶ Y ⊗ U) : X ⟶ Y :=
  Quotient.map (SysObj.loopbackω (E := X.P) (O := Y.P) (X := U.P))
    (fun _ _ h => Sys.StepEq.loopbackω h) f

/-- `SysCat` is a traced symmetric monoidal category; the trace is the unbounded loopback. -/
noncomputable instance tracedCategory : TracedCategory SysCat where
  trace := trace
  trace_whiskerRight_comp U _ _ _ g f := by
    induction g using Quotient.inductionOn
    induction f using Quotient.inductionOn
    exact Quotient.sound (Sys.loopbackω_seq_left _ _).stepEq
  trace_comp_whiskerRight U _ _ _ f h := by
    induction f using Quotient.inductionOn
    induction h using Quotient.inductionOn
    exact Quotient.sound (Sys.loopbackω_seq_right _ _).stepEq
  trace_whiskerLeft_comp g f := by
    induction g using Quotient.inductionOn
    induction f using Quotient.inductionOn
    exact Quotient.sound (Relation.EqvGen.symm _ _ (Sys.loopbackω_slide _ _).stepEq)
  trace_tensorUnit f := by
    induction f using Quotient.inductionOn
    exact Quotient.sound (Sys.loopbackω_empty _).stepEq
  trace_tensor U V _ _ f := by
    induction f using Quotient.inductionOn with
    | h A =>
      refine Quotient.sound (Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ (Sys.loopbackω_loopbackω A.sys).stepEq)
        (Relation.EqvGen.symm _ _ (Sys.StepEq.loopbackω (Sys.StepEq.loopbackω
          (Sys.StepMapOn.ofFun_seq_seq_ofFun _ A.sys _).stepEq))))
  whiskerLeft_trace W U _ _ f := by
    induction f using Quotient.inductionOn with
    | h A =>
      refine Quotient.sound (Relation.EqvGen.trans _ _ _
        (Sys.loopbackω_par_left (W := W.P) A.sys).stepEq
        (Relation.EqvGen.symm _ _ (Sys.StepEq.loopbackω
          (Sys.StepMapOn.ofFun_seq_seq_ofFun _ ((Sys.ofFun id).par A.sys) _).stepEq)))
  trace_braiding U := Quotient.sound (Sys.loopbackω_swap (X := U.P)).stepEq

end SysCat

end CatCrypt.Crypto.UCTransparent
