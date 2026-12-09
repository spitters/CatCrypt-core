/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCMonad.ElgotLoopback

/-!
# Dinaturality of Elgot iteration, sliding and nested loopback

Dinaturality of the iteration of an Elgot monad is derived from the fixpoint, codiagonal and
uniformity axioms: the two composite bodies are both restrictions of one body on the sum of
the two loop state types. With it, the loopback of stateful handlers satisfies the sliding law
of a trace, and the codiagonal axiom gives vanishing for a sum of wires.

## Main definitions

* `dinBody g h`: the body on `α ⊕ γ` that alternates between `g` and `h`.

## Main results

* `iter_dinBody_inl`, `iter_dinBody_inr`: the iteration of each composite body is the
  iteration of `dinBody g h` from the corresponding summand.
* `iter_dinatural`: dinaturality of the iteration.
* `loopbackH_slide`: sliding a handler along the wire of a loopback.
* `loopbackH_loopbackH`: a loopback along `X` and then along `Y` is the loopback along
  `X ⊕ Y`.

## References

* S. Goncharov, L. Schröder, C. Rauch, M. Piróg, *Unifying guarded and unguarded iteration*,
  FoSSaCS 2017 (dinaturality is derivable from the other axioms).
* Z. Ésik, S. Goncharov, *Some remarks on Conway and iteration theories*, 2016.
* J. Adámek, S. Milius, J. Velebil, *Elgot theories: a new perspective on the equational
  properties of iteration*, MSCS 21 (2011).
* A. Joyal, R. Street, D. Verity, *Traced monoidal categories*, Math. Proc. Cambridge Philos.
  Soc. 119 (1996) (sliding, vanishing).
* M. Hasegawa, *Recursion from cyclic sharing: traced monoidal categories and models of cyclic
  lambda calculi*, TLCA 1997.

## Search words

Elgot monad, dinaturality, sliding, vanishing, Bekić, codiagonal, trace, feedback, loopback,
nested loop, stateful handler
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Elgot

/-! ## Dinaturality -/

section Dinatural

variable {T : Type → Type} [Monad T] [LawfulMonad T] [ElgotMonad T] {α β γ : Type}

/-- The body on the sum of two loop state types that runs `g` on the left summand and `h` on
the right one; each passes its loop state to the other. -/
def dinBody (g : α → T (β ⊕ γ)) (h : γ → T (β ⊕ α)) : α ⊕ γ → T (β ⊕ (α ⊕ γ)) :=
  Sum.elim (fun a => Sum.map id Sum.inr <$> g a) (fun c => Sum.map id Sum.inl <$> h c)

/-- The iteration of `g` followed by `h` is the iteration of `dinBody g h` from the left summand
(codiagonal, fixpoint, uniformity). -/
theorem iter_dinBody_inl (g : α → T (β ⊕ γ)) (h : γ → T (β ⊕ α)) (a : α) :
    ElgotMonad.iter (fun a => g a >>= Sum.elim (fun b => pure (Sum.inl b)) h) a =
      ElgotMonad.iter (dinBody g h) (.inl a) := by
  let G : α ⊕ γ → T ((β ⊕ (α ⊕ γ)) ⊕ (α ⊕ γ)) :=
    Sum.elim
      (fun a => g a >>= fun r =>
        pure (Sum.elim (fun b => Sum.inl (Sum.inl b)) (fun c => Sum.inr (Sum.inr c)) r))
      (fun c => h c >>= fun r => pure (Sum.inl (Sum.map id Sum.inl r)))
  have hk : (fun z => Sum.elim id Sum.inr <$> G z) = dinBody g h := by
    funext z
    rcases z with a | c
    · simp only [G, dinBody, Sum.elim_inl, map_eq_pure_bind, bind_assoc, pure_bind]
      congr 1
      funext r
      rcases r with b | c <;> rfl
    · simp only [G, dinBody, Sum.elim_inr, map_eq_pure_bind, bind_assoc, pure_bind, Sum.elim_inl,
        id]
  have hinr : ∀ c, ElgotMonad.iter G (.inr c) = Sum.map id Sum.inl <$> h c := by
    intro c
    rw [ElgotMonad.iter_fixpoint]
    simp only [G, Sum.elim_inr, map_eq_pure_bind, bind_assoc, pure_bind, Sum.elim_inl]
  have hinl : ∀ a, Sum.map id Sum.inl <$> (g a >>= Sum.elim (fun b => pure (Sum.inl b)) h) =
      ElgotMonad.iter G (.inl a) := by
    intro a
    rw [ElgotMonad.iter_fixpoint]
    simp only [G, Sum.elim_inl, map_eq_pure_bind, bind_assoc, pure_bind]
    congr 1
    funext r
    rcases r with b | c
    · simp
    · grind [map_eq_pure_bind]
  rw [← hk, ElgotMonad.iter_codiagonal]
  exact ElgotMonad.iter_uniformity _ _ Sum.inl hinl a

/-- The iteration of `h` followed by `g` is the iteration of `dinBody g h` from the right
summand. -/
theorem iter_dinBody_inr (g : α → T (β ⊕ γ)) (h : γ → T (β ⊕ α)) (c : γ) :
    ElgotMonad.iter (fun c => h c >>= Sum.elim (fun b => pure (Sum.inl b)) g) c =
      ElgotMonad.iter (dinBody g h) (.inr c) := by
  rw [iter_dinBody_inl]
  refine ElgotMonad.iter_uniformity _ _ Sum.swap (fun z => ?_) (.inl c)
  rcases z with c | a <;>
    · simp only [dinBody, Sum.elim_inl, Sum.elim_inr, Sum.swap_inl, Sum.swap_inr,
        map_eq_pure_bind, bind_assoc, pure_bind]
      congr 1
      funext r
      rcases r with b | x <;> rfl

/-- **Dinaturality**, a consequence of the fixpoint, codiagonal and uniformity axioms. -/
theorem iter_dinatural (g : α → T (β ⊕ γ)) (h : γ → T (β ⊕ α)) (a : α) :
    ElgotMonad.iter (fun a => g a >>= Sum.elim (fun b => pure (Sum.inl b)) h) a =
      g a >>= Sum.elim pure
        (ElgotMonad.iter fun c => h c >>= Sum.elim (fun b => pure (Sum.inl b)) g) := by
  rw [iter_dinBody_inl, ElgotMonad.iter_fixpoint]
  simp only [dinBody, Sum.elim_inl, bind_map_left]
  congr 1
  funext r
  rcases r with b | c
  · rfl
  · exact (iter_dinBody_inr g h c).symm

end Dinatural

/-! ## Sliding and nested loopback -/

section Handlers

open PFunctor PFunctor.Handler CatCrypt.Crypto.UCTransparent

variable {T : Type → Type} [Monad T] [LawfulMonad T] [ElgotMonad T]
variable {τ γ E O X Y : Type}

/-- **Sliding** (dinaturality, uniformity). -/
theorem loopbackH_slide (h : E ⊕ X → StateT τ T (O ⊕ Y)) (g : Y → StateT γ T X) :
    StepMapH (loopbackH (Sys.cascadeH h (Sys.parH (pureH (T := T) (id : O → O)) g)))
      (loopbackH (Sys.cascadeH (Sys.parH (pureH (T := T) (id : E → E)) g) h)) Prod.swap := by
  -- the step of `h` and the step of `g` on wire values, on the state of the right-hand side
  let GS : X × ((Unit × γ) × τ) → T ((O × ((Unit × γ) × τ)) ⊕ (Y × ((Unit × γ) × τ))) :=
    fun q => (h (.inr q.1)).run q.2.2 >>= fun r =>
      pure (Sum.elim (fun o => Sum.inl (o, (q.2.1, r.2))) (fun y => Sum.inr (y, (q.2.1, r.2))) r.1)
  let HS : Y × ((Unit × γ) × τ) → T ((O × ((Unit × γ) × τ)) ⊕ (X × ((Unit × γ) × τ))) :=
    fun q => (g q.1).run q.2.1.2 >>= fun r => pure (Sum.inr (r.1, (((), r.2), q.2.2)))
  have hB : wireBody (Sys.cascadeH (Sys.parH (pureH (T := T) (id : E → E)) g) h) =
      fun q => HS q >>= Sum.elim (fun b => pure (Sum.inl b)) GS := by
    funext ⟨y, ⟨⟨⟩, c⟩, t⟩
    simp only [wireBody, cascadeH_run (T := T), parH_run_inr (T := T), map_eq_pure_bind,
      bind_assoc, pure_bind, HS, GS, Sum.elim_inr]
    congr 1
  have hA : ∀ (x : X) (t : τ) (c : γ),
      (ElgotMonad.iter (wireBody (Sys.cascadeH h (Sys.parH (pureH (T := T) (id : O → O)) g)))
        (x, (t, ((), c))) >>= fun p => pure (p.1, Prod.swap p.2)) =
      ElgotMonad.iter (fun q => GS q >>= Sum.elim (fun b => pure (Sum.inl b)) HS)
        (x, (((), c), t)) := by
    intro x t c
    refine iter_bind_uniform (T := T) _ _ _ (fun p => (p.1, Prod.swap p.2)) (fun p => ?_)
      (x, (t, ((), c)))
    obtain ⟨x, t, ⟨⟩, c⟩ := p
    simp only [wireBody, cascadeH_run (T := T), map_eq_pure_bind, bind_assoc, pure_bind, HS, GS,
      Prod.swap_prod_mk]
    congr 1
    funext r
    rcases r with ⟨o | y, t'⟩ <;>
      simp [stateTDist, parH_run_inl (T := T), parH_run_inr (T := T), pureH_run (T := T)]
  rintro e ⟨t, ⟨⟩, c⟩
  simp only [loopbackH_run, cascadeH_run (T := T), parH_run_inl (T := T), pureH_run (T := T),
    map_eq_pure_bind, bind_assoc, pure_bind, Prod.swap_prod_mk, id_eq]
  congr 1
  funext r
  rcases r with ⟨o | y, t'⟩
  · simp [stateTDist, parH_run_inl (T := T), pureH_run (T := T)]
  · simp only [stateTDist, Sum.elim_inr, parH_run_inr (T := T), bind_assoc, pure_bind]
    rw [hB, iter_dinatural (T := T) HS GS]
    simp only [HS, bind_assoc, pure_bind, Sum.elim_inr]
    congr 1
    funext p
    exact hA p.1 t' p.2

/-- **Vanishing for a sum of wires** (codiagonal, naturality, uniformity, fixpoint). -/
theorem loopbackH_loopbackH (h : E ⊕ (X ⊕ Y) → StateT τ T (O ⊕ (X ⊕ Y))) :
    StepMapH
      (loopbackH (loopbackH (mapPortsH h (Equiv.sumAssoc E X Y) (Equiv.sumAssoc O X Y).symm)))
      (loopbackH h) id := by
  -- the nested body: a value on `Y` continues the inner loop, a value on `X` the outer one
  let Gn : (X ⊕ Y) × τ → T (((O × τ) ⊕ ((X ⊕ Y) × τ)) ⊕ ((X ⊕ Y) × τ)) :=
    fun z => (h (.inr z.1)).run z.2 >>= fun r =>
      pure (Sum.elim (fun o => Sum.inl (Sum.inl (o, r.2)))
        (Sum.elim (fun x => Sum.inl (Sum.inr (Sum.inl x, r.2)))
          (fun y => Sum.inr (Sum.inr y, r.2))) r.1)
  have hR : ∀ z, ElgotMonad.iter (wireBody h) z = ElgotMonad.iter (ElgotMonad.iter Gn) z := by
    intro z
    rw [← ElgotMonad.iter_codiagonal]
    congr 1
    funext z
    simp only [Gn, wireBody, map_eq_pure_bind, bind_assoc, pure_bind]
    congr 1
    funext r
    rcases r with ⟨o | x | y, t⟩ <;> simp [stateTDist]
  have hM : ∀ (y : Y) (t : τ),
      (ElgotMonad.iter
        (wireBody (mapPortsH h (Equiv.sumAssoc E X Y) (Equiv.sumAssoc O X Y).symm)) (y, t) >>=
          fun p => pure (Sum.map id (fun q : X × τ => ((Sum.inl q.1 : X ⊕ Y), q.2))
            (stateTDist p))) = ElgotMonad.iter Gn (.inr y, t) := by
    intro y t
    refine iter_bind_uniform (T := T) _ _ _ (fun q => (Sum.inr q.1, q.2)) (fun q => ?_) (y, t)
    simp only [wireBody, mapPortsH_run (T := T), Equiv.sumAssoc_apply_inr, map_eq_pure_bind,
      bind_assoc, pure_bind, Gn]
    congr 1
    funext r
    rcases r with ⟨o | x | y', t'⟩ <;> simp [stateTDist]
  have hN : ∀ (x : X) (t : τ),
      ElgotMonad.iter
        (wireBody (loopbackH (mapPortsH h (Equiv.sumAssoc E X Y) (Equiv.sumAssoc O X Y).symm)))
        (x, t) = ElgotMonad.iter (ElgotMonad.iter Gn) (.inl x, t) := by
    intro x t
    refine ElgotMonad.iter_uniformity (T := T) _ _ (fun q => (Sum.inl q.1, q.2)) (fun q => ?_)
      (x, t)
    rw [ElgotMonad.iter_fixpoint (T := T) Gn]
    simp only [wireBody, loopbackH_run, mapPortsH_run (T := T), Equiv.sumAssoc_apply_inl_inr,
      map_eq_pure_bind, bind_assoc, pure_bind, Gn]
    congr 1
    funext r
    rcases r with ⟨o | x' | y, t'⟩
    · simp [stateTDist]
    · simp [stateTDist]
    · exact hM y t'
  intro e t
  simp only [loopbackH_run, mapPortsH_run (T := T), Equiv.sumAssoc_apply_inl_inl,
    map_eq_pure_bind, bind_assoc, pure_bind, id_eq]
  congr 1
  funext r
  rcases r with ⟨o | x | y, t'⟩
  · simp [stateTDist]
  · simp [stateTDist, hR, hN]
  · simp only [stateTDist, Sum.elim_inr, Equiv.sumAssoc_symm_apply_inr_inr, hR]
    rw [ElgotMonad.iter_fixpoint (ElgotMonad.iter Gn), ← hM]
    simp only [bind_assoc, pure_bind]
    congr 1
    funext r
    rcases r with ⟨o | x, t''⟩ <;> simp [stateTDist, hN]

end Handlers

end CatCrypt.Crypto.Elgot