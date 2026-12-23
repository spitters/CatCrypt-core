/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Party.ProgE
public import CatCryptCore.Crypto.UCMonad.ElgotLoopback

/-!
# The party language at an Elgot monad

The handler `Party.instrHandler T` of the party language `Party.ProgE` at a monad `T` enriched
over pointed ω-cpos (`Elgot.OmegaMonad`): an effect operation is a computation of `T ℕ` and is
run as it is. The classical handler (`T = SPComp`) and the quantum handler (`T = SubInstrument R R`)
are its instances.

Programs relabel along maps of events and outputs (`relabelP`), and the activation of a relabelled
program is the activation of the program on the relabelled event (`act_relabelP`). A map of
states and of wire values that commutes with the steps of two stateful handlers commutes with
their loopbacks (`loopbackH_stepMap_wire`).

## Main definitions

* `Party.instrHandler`: the handler of the party language that runs each operation as it is.
* `Party.relabelP`: a party program on relabelled events and outputs.

## Main results

* `Party.act_relabelP`: an activation of a relabelled program.
* `Party.loopbackH_stepMap_wire`: a map of states and of wire values that commutes with the
  steps of two handlers commutes with their loopbacks.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Party

open CatCrypt.Crypto CatCrypt.Crypto.Elgot CatCrypt.Crypto.UCTransparent

variable (T : Type → Type) [Monad T] [OmegaMonad T] in
/-- The handler of the party language at the instrument monad: an operation is run as it is. -/
def instrHandler : Handler (T ℕ) T where
  pure a := pure a
  bind c f := c >>= f
  fail := OmegaMonad.fail
  run q := q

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
theorem emitK_relabelP (H : Handler Op M) (fe : E' → E) (fo : O → O')
    (s : O' → ProgE Op E' O' α → M γ) (r : α → M γ) (p : ProgE Op E O α) :
    ProgE.emitK H s r (relabelP fe fo p) =
      ProgE.emitK H (fun o q => s (fo o) (relabelP fe fo q)) r p := by
  induction p with
  | opN q k ih => simp only [relabelP, ProgE.emitK, ih]
  | _ => rfl

/-- The await phase of a relabelled program. -/
theorem awaitK_relabelP (H : Handler Op M) (fe : E' → E) (fo : O → O') (e : E')
    (s : O' → ProgE Op E' O' α → M γ) (rA rE : α → M γ) (p : ProgE Op E O α) :
    ProgE.awaitK H e s rA rE (relabelP fe fo p) =
      ProgE.awaitK H (fe e) (fun o q => s (fo o) (relabelP fe fo q)) rA rE p := by
  induction p with
  | recv k => exact emitK_relabelP H fe fo s rE (k (fe e))
  | opN q k ih => simp only [relabelP, ProgE.awaitK, ih]
  | _ => rfl

/-- **An activation of a relabelled program** is the activation of the program on the
relabelled event, with the residual program and the output relabelled. -/
theorem act_relabelP (H : Handler Op M) (hH : H.Lawful) (fe : E' → E) (fo : O → O')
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
    simp only [← bind_pure_comp, bind_assoc]
    congr 1
    funext a
    rcases a with ⟨o | x, t''⟩ <;> simp [stateTDist]

end CatCrypt.Crypto.Party
