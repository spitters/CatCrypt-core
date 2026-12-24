/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.InstrChoreo
public import CatCryptCore.Crypto.Choreography.Quantum.QProject
public import CatCryptCore.Crypto.Choreography.Quantum.PlaceOnComm

/-!
# The quantum instance of choreographies over an instrument monad

The subinstruments on a qubit register, with the operations placed by framing, are an
instrument signature (`qSig`): footprints are sets of qubits and operations placed on disjoint
sets commute. A quantum choreography (`Quantum.QChoreo`) is a parametric choreography over
this signature (`ofQ`, module `Quantum.QSig`), its centralised run is the parametric run, and
its endpoint projection is the parametric projection by definition (`Quantum.proj`,
`Instr.proj_ofQ_const`).
The network of the projected quantum parties, wired by the loopback of `QSysCat`, is the
parametric network of stateful handlers (`projNetH_ofQ_run`), so the quantum projection
theorem is an instance of the parametric one.

## Main definitions

* `relabelP`: a party program on relabelled events and outputs.

## Main results

* `act_relabelP`: an activation of a relabelled program.
* `loopbackH_stepMap_wire`: a map of states and of wire values that commutes with the steps of
  two handlers commutes with their loopbacks.
* `netH_tr`: the handler of the open quantum network is the parametric open network.
* `projNetH_ofQ_run`, `projNetH_ofQ`: the first activation of the parametric network is
  that of `Quantum.projNet`.
* `projNet_step_init_of_instr`, `projNet_stepEq_of_instr`: the quantum projection theorem
  from the parametric one.

## References

* L. Cruz-Filipe, F. Montesi, M. Peressotti, *A Formal Theory of Choreographic Programming*,
  J. Autom. Reasoning 67 (2023): correctness of endpoint projection.
* F. Montesi, *Introduction to Choreographies*, Cambridge University Press 2023, ch. 4 and 6:
  knowledge of choice.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Choreography.Instr

open CatCrypt.Crypto CatCrypt.Crypto.Elgot CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.Party (ProgE)

/-! ## Party programs on relabelled ports -/

section Relabel

variable {Op E O E' O' E'' O'' α γ : Type} {M : Type → Type}

/-- The program on relabelled events and outputs: an event is read through `fe` and an output
is emitted through `fo`. -/
def relabelP (fe : E' → E) (fo : O → O') : ProgE Op E O α → ProgE Op E' O' α
  | .ret a => .ret a
  | .recv k => .recv fun e => relabelP fe fo (k (fe e))
  | .send o k => .send (fo o) (relabelP fe fo k)
  | .opN q k => .opN q fun n => relabelP fe fo (k n)
  | .fail => .fail

/-- Relabelling twice is relabelling along the composites. -/
theorem relabelP_relabelP (fe : E' → E) (fo : O → O') (fe' : E'' → E') (fo' : O' → O'')
    (p : ProgE Op E O α) :
    relabelP fe' fo' (relabelP fe fo p) = relabelP (fe ∘ fe') (fo' ∘ fo) p := by
  induction p <;> simp_all [relabelP]

/-- Relabelling along the identities is the identity. -/
theorem relabelP_id (p : ProgE Op E O α) : relabelP id id p = p := by
  induction p <;> simp_all [relabelP]

/-- The emit phase of a relabelled program. -/
theorem emitK_relabelP (H : Party.Handler Op M) (fe : E' → E) (fo : O → O')
    (s : O' → ProgE Op E' O' α → M γ) (r : α → M γ) (p : ProgE Op E O α) :
    ProgE.emitK H s r (relabelP fe fo p) =
      ProgE.emitK H (fun o q => s (fo o) (relabelP fe fo q)) r p := by
  induction p with
  | opN q k ih => simp only [relabelP, ProgE.emitK, ih]
  | _ => rfl

/-- The await phase of a relabelled program. -/
theorem awaitK_relabelP (H : Party.Handler Op M) (fe : E' → E) (fo : O → O') (e : E')
    (s : O' → ProgE Op E' O' α → M γ) (rA rE : α → M γ) (p : ProgE Op E O α) :
    ProgE.awaitK H e s rA rE (relabelP fe fo p) =
      ProgE.awaitK H (fe e) (fun o q => s (fo o) (relabelP fe fo q)) rA rE p := by
  induction p with
  | recv k => exact emitK_relabelP H fe fo s rE (k (fe e))
  | opN q k ih => simp only [relabelP, ProgE.awaitK, ih]
  | _ => rfl

/-- **An activation of a relabelled program** is the activation of the program on the
relabelled event, with the residual program and the output relabelled. -/
theorem act_relabelP (H : Party.Handler Op M) (hH : H.Lawful) (fe : E' → E) (fo : O → O')
    (p : ProgE Op E O α) (e : E') :
    ProgE.act H (relabelP fe fo p) e =
      H.bind (ProgE.act H p (fe e)) fun x => H.pure (relabelP fe fo x.1, fo x.2) := by
  simp only [ProgE.act, ProgE.stepWith, awaitK_relabelP, ProgE.bind_awaitK H hH, hH.pure_bind,
    hH.fail_bind]

end Relabel

/-! ## Step maps with a relabelled wire under the loopback -/

/-- **Step maps under the loopback, with a map of the wire.** A map `f` of states and a map
`w` of wire values that commute with the steps of `h` and `h'` give a step map of their
loopbacks. -/
theorem loopbackH_stepMap_wire {T : Type → Type} [Monad T] [LawfulMonad T] [ElgotMonad T]
    {τ υ E O X Y : Type} {h : E ⊕ X → StateT τ T (O ⊕ X)} {h' : E ⊕ Y → StateT υ T (O ⊕ Y)}
    {f : τ → υ} (w : X → Y)
    (hf : ∀ g t, (fun p : (O ⊕ X) × τ => (Sum.map id w p.1, f p.2)) <$> (h g).run t =
      (h' (Sum.map id w g)).run (f t)) :
    StepMapH (loopbackH h) (loopbackH h') f := by
  intro e t
  have h0 : _ = (h' (.inl e)).run (f t) := hf (.inl e) t
  rw [loopbackH_run, loopbackH_run, ← h0, map_bind, bind_map_left]
  congr 1
  funext r
  rcases r with ⟨o | x, t'⟩
  · simp [stateTDist]
  · simp only [stateTDist, Sum.elim_inr, Sum.map_inr]
    rw [map_eq_pure_bind]
    refine iter_bind_uniform (T := T) _ _ _ (fun p => (w p.1, f p.2)) (fun p => ?_) (x, t')
    simp only [wireBody]
    have h1 : _ = (h' (.inr (w p.1))).run (f p.2) := hf (.inr p.1) p.2
    rw [← h1]
    simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    congr 1
    funext r
    rcases r with ⟨o | x', t''⟩ <;> simp [stateTDist]

/-! ## The quantum instance -/

section QuantumInstance

open _root_.Quantum CatCrypt.Quantum.ReactiveUC
open CatCrypt.Crypto.Choreography.Quantum (QReg FReg placeOn QAct QChoreo WellOwned centralSys
  projNet Pay PProg netOpen placeOn_comm)

variable {P Q V : Type} [Fintype Q] [DecidableEq Q] [DecidableEq P] [DecidableEq V]

omit [DecidableEq V] in
/-- **The step of the quantum network is the step of the parametric network**: the handler
of the open quantum network is the open network of stateful handlers. -/
theorem netH_tr (ι : P → PProg P Q V) (p₀ : P) (g : Unit ⊕ (P × Pay Q))
    (t : P → PProg P Q V) :
    (qtoHandler (netOpen ι p₀) g).run t = (netH p₀ g).run t := by
  change Prod.swap <$> (netOpen ι p₀).step t g =
    (ProgE.act (instrHandler (SubInstrument (QReg Q) (QReg Q))) (t (route p₀ g).1)
      (route p₀ g).2 >>= fun x => pure (x.2, Function.update t (route p₀ g).1 x.1))
  simp [netOpen, QRSys.mapPorts_step, Quantum.parFam, Party.QPartyProg.toQRSys,
    SubInstrument.map_eq_bind_pure, SubInstrument.bind_assoc]
  rfl

/-- **The parametric network of a quantum choreography is the quantum network.** The first
activation of the network of stateful handlers of the projections of `ofQ c` is that of
`Quantum.projNet`. -/
theorem projNetH_ofQ_run (c : QChoreo P Q V) (σs₀ : P → V → ℕ) (p₀ : P) :
    (projNetH p₀ ()).run (initProg (ofQ c σs₀ p₀) p₀) =
      ((projNet c σs₀ p₀).step (Quantum.initProg c σs₀ p₀) ()).bind fun r =>
        SubInstrument.pure (r.2, r.1) := by
  have hinit : Quantum.initProg c σs₀ p₀ = initProg (ofQ c σs₀ p₀) p₀ := by
    funext p
    simp only [Quantum.initProg, initProg, Quantum.proj, ← proj_ofQ_const p c σs₀ p₀]
  have hh : qtoHandler (netOpen (Quantum.initProg c σs₀ p₀) p₀) = netH p₀ := by
    funext g
    exact StateT.ext fun t => netH_tr _ p₀ g t
  rw [← hinit]
  change (loopbackH (netH p₀) ()).run _ = _
  rw [← hh, ← qloopbackω_toHandler]
  change Prod.swap <$> (projNet c σs₀ p₀).step (Quantum.initProg c σs₀ p₀) () = _
  rfl

/-- The first activation of the parametric network of a quantum choreography is that of
`Quantum.projNet`, on the results. -/
theorem projNetH_ofQ (c : QChoreo P Q V) (σs₀ : P → V → ℕ) (p₀ : P) :
    Prod.fst <$> (projNetH p₀ ()).run (initProg (ofQ c σs₀ p₀) p₀) =
      ((projNet c σs₀ p₀).step (Quantum.initProg c σs₀ p₀) ()).bind fun r =>
        SubInstrument.pure r.2 := by
  rw [projNetH_ofQ_run]
  simp [SubInstrument.map_eq_bind_pure, SubInstrument.bind_assoc]

/-- `Quantum.projNet_step_init` from the parametric projection theorem: the first activation
of the projected network is the centralised run, after which every party has returned. -/
theorem projNet_step_init_of_instr (c : QChoreo P Q V) (σs₀ : P → V → ℕ) (p₀ : P) :
    (projNet c σs₀ p₀).step (Quantum.initProg c σs₀ p₀) () =
      (Quantum.run c σs₀ p₀).bind fun r => SubInstrument.pure (fun _ => .ret (), r.1 r.2) := by
  have h := projNetH_ofQ_run c σs₀ p₀
  rw [projNetH_run _ (known_ofQ c σs₀ p₀) (ioFree_ofQ c σs₀ p₀), run_ofQ] at h
  have h2 := congrArg (fun m : SubInstrument (QReg Q) (QReg Q)
      ((V → ℕ) × (P → IProg (qSig Q) P (V → ℕ))) =>
    m.bind fun x => SubInstrument.pure (x.2, x.1)) h
  simpa [SubInstrument.bind_assoc] using h2.symm

/-- `Quantum.projNet_stepEq` from the parametric projection theorem: the network of the
projected parties of a choreography is step-equivalent to
the centralised choreography. -/
theorem projNet_stepEq_of_instr (c : QChoreo P Q V) (σs₀ : P → V → ℕ) (p₀ : P) :
    QRSys.StepEq (⟨_, centralSys c σs₀ p₀⟩ : QRSys.Obj (QReg Q) Unit (V → ℕ))
      ⟨_, projNet c σs₀ p₀⟩ :=
  QRSys.StepMap.stepEq
    (f := fun b : Bool => if b then fun _ => .ret () else Quantum.initProg c σs₀ p₀)
    ⟨rfl, fun b e => by
      cases b <;> cases e
      · simp [centralSys, SubInstrument.bind_assoc, projNet_step_init_of_instr c σs₀ p₀]
      · simp [centralSys, Quantum.projNet_step_done]⟩

end QuantumInstance

end CatCrypt.Crypto.Choreography.Instr
