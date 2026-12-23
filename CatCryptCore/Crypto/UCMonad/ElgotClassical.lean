/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCMonad.ElgotLoopback
public import CatCryptCore.Crypto.UCLoopbackOmega
public import CatCryptCore.Crypto.SysHandler

/-!
# The classical instance of least-fixed-point iteration

`SPComp` with the pointwise order on subdistributions is a monad enriched over pointed ω-cpos.
The unbounded loopback `Sys.loopbackω` of a classical system is the iteration, in
`StateT τ SPComp`, of the loop body that feeds a wire value back as the next event.

## Main definitions

* `instOmegaMonadSPComp`: the `OmegaMonad` structure of `SPComp`.

## Main results

* `fbRunFail_eq_iterApprox`: the activation of the loopback with fuel `n` is the Kleene
  approximant of rank `n + 1` of the loop body, up to the order of state and output.
* `fbRunω_eq_iterω`: the unbounded activation is the least-fixed-point iteration.
* `loopbackω_toHandler`: the handler of `S.loopbackω` is the iteration of the loop body of
  `S.toHandler` in the Elgot structure `ElgotMonad.stateT τ`, started at an outer event.
* `toHandler_ofFun`, `toHandler_mapPorts`: the handlers of a stateless system and of a system
  on relabelled ports.
* `stepMapOn_of_stepMapH`: a step map of handlers that preserves the initial state is a step
  map of systems on the trivial invariant.

## References

* A. Simpson, G. Plotkin, *Complete axioms for categorical fixed-point operators*, LICS 2000.
* S. Goncharov, L. Schröder, C. Rauch, M. Piróg, *Unifying guarded and unguarded iteration*,
  FoSSaCS 2017.

## Search words

Elgot monad, iteration, loopback, feedback, trace, least fixed point, Kleene chain, SPComp,
reactive system, stateful handler
-/

@[expose] public section

set_option autoImplicit false

open OmegaCompletePartialOrder

namespace CatCrypt.Crypto.Elgot

section Classical

open CatCrypt.Core CatCrypt.Crypto.UCTransparent

variable {τ E O X : Type}

/-- `SPComp` with the pointwise order on subdistributions is enriched over pointed ω-cpos. -/
noncomputable instance instOmegaMonadSPComp : OmegaMonad SPComp where
  fail := SPComp.fail
  fail_le := SPComp.fail_le
  fail_bind := SPComp.fail_bind
  bind_continuous_left := SPComp.ωScottContinuous_bind_left
  bind_continuous_right := SPComp.ωScottContinuous_bind_right

/-- One unfolding of the generic loop body of the handler of `S`, continuing with `h`, is a
step of `S` followed by `h` on a wire value. -/
theorem map_swap_iterStep (S : Sys τ (E ⊕ X) (O ⊕ X)) (h : (E ⊕ X) × τ → SPComp (O × τ))
    (g : E ⊕ X) (t : τ) :
    SPComp.map Prod.swap (iterStep (stateTBody fun g : E ⊕ X =>
        (Sum.map id Sum.inr <$> S.toHandler g : StateT τ SPComp (O ⊕ (E ⊕ X)))) h (g, t)) =
      SPComp.bind (S.step t g) fun q =>
        Sum.elim (fun o => SPComp.pure (q.1, o))
          (fun x => SPComp.map Prod.swap (h (.inr x, q.1))) q.2 := by
  have hr : (S.toHandler g).run t = SPComp.map Prod.swap (S.step t g) := rfl
  simp only [iterStep, stateTBody, StateT.run_map, hr]
  simp only [SPComp.map, map_eq_pure_bind, SPComp.monad_bind_eq, SPComp.monad_pure_eq,
    SPComp.bind_assoc, SPComp.pure_bind]
  congr 1
  funext q
  rcases q with ⟨t', o | x⟩ <;> simp [SPComp.monad_pure_eq]

/-- The activation of the classical loopback with fuel `n` is the Kleene approximant of rank
`n + 1` of the generic loop body. -/
theorem fbRunFail_eq_iterApprox (S : Sys τ (E ⊕ X) (O ⊕ X)) (n : ℕ) (g : E ⊕ X) (t : τ) :
    S.fbRunFail n g t =
      SPComp.map Prod.swap (iterApprox (stateTBody fun g : E ⊕ X =>
        (Sum.map id Sum.inr <$> S.toHandler g : StateT τ SPComp (O ⊕ (E ⊕ X)))) (n + 1)
          (g, t)) := by
  induction n generalizing g t with
  | zero =>
    change _ = SPComp.map Prod.swap (iterStep _ (fun _ => SPComp.fail) (g, t))
    rw [map_swap_iterStep, Sys.fbRunFail]
    congr 1
    funext q
    rcases q with ⟨t', o | x⟩
    · rfl
    · exact (SPComp.fail_bind fun p : O × τ => SPComp.pure p.swap).symm
  | succ n ih =>
    change _ = SPComp.map Prod.swap (iterStep _ (iterApprox _ (n + 1)) (g, t))
    rw [map_swap_iterStep, Sys.fbRunFail]
    congr 1
    funext q
    rcases q with ⟨t', o | x⟩
    · rfl
    · exact ih _ _

/-- The unbounded activation of the classical loopback is the least-fixed-point iteration of
the generic loop body. -/
theorem fbRunω_eq_iterω (S : Sys τ (E ⊕ X) (O ⊕ X)) (g : E ⊕ X) (t : τ) :
    SPComp.map Prod.swap (S.fbRunω g t) =
      iterω (stateTBody fun g : E ⊕ X =>
        (Sum.map id Sum.inr <$> S.toHandler g : StateT τ SPComp (O ⊕ (E ⊕ X)))) (g, t) := by
  have hmap : ωScottContinuous fun c : SPComp (τ × O) => SPComp.map Prod.swap c :=
    SPComp.ωScottContinuous_bind_left _
  have happ (n : ℕ) : SPComp.map Prod.swap (S.fbRunFail n g t) =
      iterApprox (stateTBody fun g : E ⊕ X =>
        (Sum.map id Sum.inr <$> S.toHandler g : StateT τ SPComp (O ⊕ (E ⊕ X)))) (n + 1)
          (g, t) := by
    rw [fbRunFail_eq_iterApprox, SPComp.map_comp]
    simp
  refine le_antisymm ?_ (ωSup_le _ _ fun n => ?_)
  · change (fun c : SPComp (τ × O) => SPComp.map Prod.swap c) (ωSup (S.fbChain g t)) ≤ _
    refine (hmap.map_ωSup _).le.trans (ωSup_le _ _ fun n => ?_)
    exact (happ n).le.trans (iterApprox_le_iterω _ (n + 1) (g, t))
  · refine (iterApprox_le_succ _ n (g, t)).trans ?_
    change iterApprox _ (n + 1) (g, t) ≤ _
    rw [← happ n]
    exact hmap.monotone (le_ωSup (S.fbChain g t) n)

/-- **Comparison, classical.** The handler of the unbounded loopback of a system is the
iteration, in the Elgot structure of `StateT τ SPComp`, of the loop body of its handler,
started at an outer event. -/
theorem loopbackω_toHandler (S : Sys τ (E ⊕ X) (O ⊕ X)) :
    S.loopbackω.toHandler = loopbackH S.toHandler := by
  funext e
  refine StateT.ext fun t => ?_
  exact fbRunω_eq_iterω S (.inl e) t

/-! ### Handlers of the operations on systems -/

/-- The handler of the stateless system of a function is the stateless handler. -/
theorem toHandler_ofFun (f : E → O) : (Sys.ofFun f).toHandler = pureH (T := SPComp) f := by
  funext e
  refine StateT.ext fun t => ?_
  change SPComp.map Prod.swap ((Sys.ofFun f).step t e) = _
  exact SPComp.pure_bind _ _

/-- The handler of a system on relabelled ports is the handler on relabelled ports. -/
theorem toHandler_mapPorts {EG OG : Type} (S : Sys τ EG OG) (fe : E → EG) (fo : OG → O) :
    (S.mapPorts fe fo).toHandler = mapPortsH S.toHandler fe fo := by
  funext e
  refine StateT.ext fun t => ?_
  refine Eq.trans ?_ (mapPortsH_run (T := SPComp) S.toHandler fe fo e t).symm
  change SPComp.map Prod.swap ((S.mapPorts fe fo).step t e) =
    (fun p : OG × τ => (fo p.1, p.2)) <$> SPComp.map Prod.swap (S.step t (fe e))
  simp [Sys.mapPorts_step, SPComp.map, SPComp.bind_assoc, map_eq_pure_bind,
    SPComp.monad_bind_eq, SPComp.monad_pure_eq]

/-- A step map of the handlers of two systems that preserves the initial state is a step map of
the systems on the trivial invariant. -/
theorem stepMapOn_of_stepMapH {υ : Type} {R : Sys τ E O} {I : Sys υ E O} {f : τ → υ}
    (hi : f R.init = I.init) (h : StepMapH R.toHandler I.toHandler f) :
    Sys.StepMapOn R I (fun _ => True) f := by
  refine Sys.StepMapOn.of_step f hi fun t e => ?_
  have h' : (fun p : O × τ => (p.1, f p.2)) <$> SPComp.map Prod.swap (R.step t e) =
      SPComp.map Prod.swap (I.step (f t) e) := h e t
  have h2 := congrArg (SPComp.map Prod.swap) h'
  simpa [SPComp.map, SPComp.bind_assoc, map_eq_pure_bind, SPComp.monad_bind_eq,
    SPComp.monad_pure_eq] using h2

end Classical

end CatCrypt.Crypto.Elgot
