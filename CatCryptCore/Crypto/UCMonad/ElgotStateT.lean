/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCMonad.Elgot

/-!
# Elgot iteration in the state transformer

Iteration in `StateT σ T` is iteration in `T` on loop states that carry the state. Both the
Elgot structure and the enrichment over pointed ω-cpos pass from `T` to `StateT σ T`, and the
least-fixed-point iteration of `StateT σ T` in the pointwise order is the transported one.

## Main definitions

* `stateTBody f`: the loop body of an iteration in `StateT σ T` as a loop body in `T` on
  pairs of a loop state and a state.
* `stateTDist`: the distribution of the state over the two exits of an inner loop.
* `ElgotMonad.stateT σ`: the Elgot structure of `StateT σ T`, with
  `iter f a s = iter (stateTBody f) (a, s)`.
* `OmegaMonad.stateT σ`: the pointwise order makes `StateT σ T` a monad enriched over pointed
  ω-cpos.

## Main results

* `stateTBody_iter`: the body of the transported iteration is the iteration in `T` of the
  body with the state distributed over the exits.
* `stateT_iterApprox_run`: the fuel-bounded iterations of `StateT σ T` and of `T` agree.
* `stateT_iterω_run`: the least-fixed-point iteration in `StateT σ T` is the
  least-fixed-point iteration in `T` on loop states that carry the state.

## References

* S. Goncharov, L. Schröder, C. Rauch, M. Piróg, *Unifying guarded and unguarded iteration*,
  FoSSaCS 2017 (Elgot monads are stable under the state transformer).
* A. Simpson, G. Plotkin, *Complete axioms for categorical fixed-point operators*, LICS 2000.

## Search words

Elgot monad, state transformer, StateT, iteration, least fixed point, Kleene chain, pointwise
order, ω-cpo enriched monad
-/

@[expose] public section

set_option autoImplicit false

open OmegaCompletePartialOrder

namespace CatCrypt.Crypto.Elgot

section StateT

variable {T : Type → Type} [Monad T] {σ α β : Type}

/-- The loop body of an iteration in `StateT σ T` as a loop body in `T` whose loop state
carries the state. -/
def stateTBody (f : α → StateT σ T (β ⊕ α)) : α × σ → T ((β × σ) ⊕ (α × σ)) :=
  fun p => (f p.1).run p.2 >>= fun r =>
    pure (Sum.elim (fun b => Sum.inl (b, r.2)) (fun a' => Sum.inr (a', r.2)) r.1)

/-- The distribution of the state over the two exits of an inner loop. -/
def stateTDist (r : (β ⊕ α) × σ) : (β × σ) ⊕ (α × σ) :=
  Sum.elim (fun b => Sum.inl (b, r.2)) (fun a' => Sum.inr (a', r.2)) r.1

/-- The body of the iteration transported to `StateT σ T` is the iteration in `T` of the
body with the state distributed over the exits. -/
theorem stateTBody_iter [LawfulMonad T] [ElgotMonad T] (g : α → StateT σ T ((β ⊕ α) ⊕ α)) :
    stateTBody (fun a => (fun s => ElgotMonad.iter (stateTBody g) (a, s) : StateT σ T (β ⊕ α))) =
      ElgotMonad.iter fun p => Sum.map stateTDist id <$> stateTBody g p := by
  funext p
  change ElgotMonad.iter (stateTBody g) (p.1, p.2) >>= (fun r => pure (stateTDist r)) = _
  rw [ElgotMonad.iter_naturality]
  congr 1
  funext q
  simp only [stateTBody, bind_assoc, pure_bind, map_eq_pure_bind]
  congr 1
  funext r
  rcases r with ⟨(b | a') | a', s'⟩ <;> simp [stateTDist]

/-- Iteration in `StateT σ T` from iteration in `T`. A definition and not an instance:
for an `OmegaMonad` the two routes to `ElgotMonad (StateT σ T)` agree only propositionally
(`stateT_iterω_run`). -/
@[implicit_reducible] def ElgotMonad.stateT (σ : Type) [LawfulMonad T] [ElgotMonad T] :
    ElgotMonad (StateT σ T) where
  iter f a := fun s => ElgotMonad.iter (stateTBody f) (a, s)
  iter_fixpoint f a := by
    refine StateT.ext fun s => ?_
    simp only [StateT.run_bind]
    change ElgotMonad.iter (stateTBody f) (a, s) = _
    rw [ElgotMonad.iter_fixpoint]
    simp only [stateTBody, bind_assoc, pure_bind]
    congr 1
    funext r
    rcases r with ⟨b | a', s'⟩ <;> rfl
  iter_naturality f g a := by
    refine StateT.ext fun s => ?_
    simp only [StateT.run_bind]
    change ElgotMonad.iter (stateTBody f) (a, s) >>= (fun p => (g p.1).run p.2) =
      ElgotMonad.iter (stateTBody _) (a, s)
    rw [ElgotMonad.iter_naturality]
    congr 1
    funext p
    simp only [stateTBody, bind_assoc, pure_bind, StateT.run_bind]
    congr 1
    funext r
    rcases r with ⟨b | a', s'⟩ <;> simp
  iter_codiagonal g a := by
    refine StateT.ext fun s => ?_
    change ElgotMonad.iter (stateTBody _) (a, s) = ElgotMonad.iter (stateTBody _) (a, s)
    rw [stateTBody_iter, ← ElgotMonad.iter_codiagonal]
    congr 1
    funext p
    simp only [stateTBody, StateT.run_map]
    simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    congr 1
    funext r
    rcases r with ⟨(b | a') | a', s'⟩ <;> simp [stateTDist]
  iter_uniformity f g h hfg a := by
    refine StateT.ext fun s => ?_
    change ElgotMonad.iter (stateTBody f) (a, s) = ElgotMonad.iter (stateTBody g) (h a, s)
    refine ElgotMonad.iter_uniformity _ _ (Prod.map h id) (fun p => ?_) (a, s)
    simp only [stateTBody, Prod.map_fst, Prod.map_snd, id, ← hfg, StateT.run_map]
    simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    congr 1
    funext r
    rcases r with ⟨b | a', s'⟩ <;> simp

/-- In the pointwise order, the bind of `StateT σ T` is ω-Scott-continuous in the
computation. -/
theorem stateT_bind_continuous_left [OmegaMonad T] {γ : Type} (k : α → σ → T (γ × σ)) :
    ωScottContinuous fun (c : σ → T (α × σ)) (s : σ) => c s >>= fun p => k p.1 p.2 := by
  refine ωScottContinuous.of_apply₂ fun s => ?_
  exact (OmegaMonad.bind_continuous_left fun p : α × σ => k p.1 p.2).comp
    (ωScottContinuous.apply s)

/-- In the pointwise order, the bind of `StateT σ T` is ω-Scott-continuous in the
continuation. -/
theorem stateT_bind_continuous_right [OmegaMonad T] {γ : Type} (c : σ → T (α × σ)) :
    ωScottContinuous fun (k : α → σ → T (γ × σ)) (s : σ) => c s >>= fun p => k p.1 p.2 := by
  refine ωScottContinuous.of_apply₂ fun s => ?_
  refine (OmegaMonad.bind_continuous_right (c s)).comp ?_
  refine ωScottContinuous.of_apply₂ fun p => ?_
  exact (ωScottContinuous.apply p.2).comp (ωScottContinuous.apply p.1)

/-- The pointwise order makes `StateT σ T` a monad enriched over pointed ω-cpos. -/
instance OmegaMonad.stateT (σ : Type) [OmegaMonad T] : OmegaMonad (StateT σ T) where
  cpo α := inferInstanceAs (OmegaCompletePartialOrder (σ → T (α × σ)))
  fail := fun _ => OmegaMonad.fail
  fail_le c := fun s => OmegaMonad.fail_le (c s)
  fail_bind k := by
    funext s
    exact OmegaMonad.fail_bind _
  bind_continuous_left k := stateT_bind_continuous_left k
  bind_continuous_right c := stateT_bind_continuous_right c

/-- Two iterations, in two monads, whose fuel-bounded runs agree at two starting points after
continuous maps into a common ω-cpo agree at these points after these maps. -/
theorem iterω_eq_of_iterApprox_eq₂ {T' : Type → Type} [Monad T'] [OmegaMonad T] [OmegaMonad T']
    {α' β' δ : Type} [OmegaCompletePartialOrder δ]
    (f : α → T (β ⊕ α)) (f' : α' → T' (β' ⊕ α')) (a : α) (a' : α') (F : T β → δ)
    (G : T' β' → δ) (hF : ωScottContinuous F) (hG : ωScottContinuous G)
    (h : ∀ n, F (iterApprox f n a) = G (iterApprox f' n a')) :
    F (iterω f a) = G (iterω f' a') := by
  have hF' : ωScottContinuous fun k : α → T β => F (k a) := hF.comp (ωScottContinuous.apply a)
  have hG' : ωScottContinuous fun k : α' → T' β' => G (k a') :=
    hG.comp (ωScottContinuous.apply a')
  change (fun k : α → T β => F (k a)) (ωSup (iterChain f)) =
    (fun k : α' → T' β' => G (k a')) (ωSup (iterChain f'))
  refine (hF'.map_ωSup _).trans (Eq.trans ?_ (hG'.map_ωSup _).symm)
  exact le_antisymm (ωSup_le _ _ fun n => le_ωSup_of_le n (h n).le)
    (ωSup_le _ _ fun n => le_ωSup_of_le n (h n).ge)

/-- The fuel-bounded iterations in `StateT σ T` are the fuel-bounded iterations in `T` on
loop states that carry the state. -/
theorem stateT_iterApprox_run [OmegaMonad T] [LawfulMonad T] (f : α → StateT σ T (β ⊕ α))
    (n : ℕ) (a : α) (s : σ) :
    (iterApprox f n a).run s = iterApprox (stateTBody f) n (a, s) := by
  induction n generalizing a s with
  | zero => rfl
  | succ n ih =>
    simp only [iterApprox, iterStep, stateTBody, StateT.run_bind, bind_assoc, pure_bind]
    congr 1
    funext r
    rcases r with ⟨b | a', s'⟩
    · simp
    · simpa using ih a' s'

/-- The least-fixed-point iteration in `StateT σ T` is the least-fixed-point iteration in `T`
on loop states that carry the state. -/
theorem stateT_iterω_run [OmegaMonad T] [LawfulMonad T] (f : α → StateT σ T (β ⊕ α)) (a : α)
    (s : σ) : (iterω f a).run s = iterω (stateTBody f) (a, s) := by
  refine iterω_eq_of_iterApprox_eq₂ (T := StateT σ T) (T' := T) f (stateTBody f) a (a, s)
    (fun c : StateT σ T β => c.run s) id ?_ ωScottContinuous.id fun n => ?_
  · exact ωScottContinuous.apply (β := fun _ : σ => T (β × σ)) s
  · exact stateT_iterApprox_run f n a s

end StateT

end CatCrypt.Crypto.Elgot
