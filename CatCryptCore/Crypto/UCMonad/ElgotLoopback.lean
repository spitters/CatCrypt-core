/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCMonad.ElgotStateT
public import CatCryptCore.Crypto.UCCascadeParInterchange

/-!
# Loopback of stateful handlers over an Elgot monad

The unbounded loopback of a stateful handler `h : E ⊕ X → StateT τ T (O ⊕ X)` along its wire
`X` is iteration in `StateT τ T`, for an Elgot monad `T`. The laws of a trace that do not need
dinaturality or the codiagonal axiom are derived from the fixpoint, naturality and uniformity
axioms, as step maps between handlers.

## Main definitions

* `fbBody h`: the loop body of the loopback of `h`; a wire value is the next event.
* `fbRunH h g`: the unbounded activation of the loopback of `h` from the event `g`.
* `loopbackH h`: the unbounded loopback of `h` along its wire.
* `wireBody h`: the loop body in `T` of the activations of `h` on wire values.
* `StepMapH h h' f`: a map of states that commutes with the steps of two handlers.
* `pureH f`, `mapPortsH h fe fo`: the stateless handler of a function, and a handler on
  relabelled ports.

## Main results

* `iter_bind_uniform`: naturality and uniformity in one statement.
* `fbRunH_unfold`: the unfolding equation of the activation (fixpoint).
* `loopbackH_run`: the loopback is one step of the handler followed by the iteration of
  `wireBody`.
* `loopbackH_stepMap`: step maps pass under the loopback (uniformity).
* `loopbackH_seq_left`, `loopbackH_seq_right`: tightening on the event and on the output
  side.
* `loopbackH_empty`: vanishing for the empty wire.
* `loopbackH_swap`: yanking.
* `loopbackH_par_left`: superposing on the left.

## References

* S. Goncharov, L. Schröder, C. Rauch, M. Piróg, *Unifying guarded and unguarded iteration*,
  FoSSaCS 2017.
* A. Simpson, G. Plotkin, *Complete axioms for categorical fixed-point operators*, LICS 2000.
* M. Hasegawa, *Recursion from cyclic sharing: traced monoidal categories and models of cyclic
  lambda calculi*, TLCA 1997.
* A. Joyal, R. Street, D. Verity, *Traced monoidal categories*, Math. Proc. Cambridge Philos.
  Soc. 119 (1996).

## Search words

Elgot monad, iteration, trace, feedback, loopback, stateful handler, step map, tightening,
vanishing, yanking, superposing, uniformity, naturality
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Elgot

/-! ## Naturality and uniformity in one statement -/

section Iter

variable {T : Type → Type} [Monad T] [LawfulMonad T] [ElgotMonad T] {α β γ δ : Type}

/-- **Naturality with uniformity.** A map `h` of loop states that carries the body `f`,
followed by `k` on its exits, to the body `g` carries the iteration of `f` followed by `k` to
the iteration of `g`. -/
theorem iter_bind_uniform (f : α → T (β ⊕ α)) (g : γ → T (δ ⊕ γ)) (k : β → T δ) (h : α → γ)
    (hfg : ∀ a, f a >>= Sum.elim (fun b => Sum.inl <$> k b) (fun a' => pure (Sum.inr (h a'))) =
      g (h a)) (a : α) :
    ElgotMonad.iter f a >>= k = ElgotMonad.iter g (h a) := by
  rw [ElgotMonad.iter_naturality]
  refine ElgotMonad.iter_uniformity _ _ h (fun a => ?_) a
  rw [← hfg, map_bind]
  congr 1
  funext r
  rcases r with b | a' <;> simp

end Iter

/-! ## Loopback of stateful handlers -/

section Handlers

open PFunctor PFunctor.Handler CatCrypt.Crypto.UCTransparent

variable {T : Type → Type} [Monad T] [LawfulMonad T] [ElgotMonad T]
variable {τ υ γ ρ E O E' O' EG OG X Y W P : Type}

/-- The loop body of the loopback of `h`: a wire value is the next event. -/
def fbBody (h : E ⊕ X → StateT τ T (O ⊕ X)) : E ⊕ X → StateT τ T (O ⊕ (E ⊕ X)) :=
  fun g => Sum.map id Sum.inr <$> h g

/-- The unbounded activation of the loopback of `h` from the event `g`: iteration in
`StateT τ T`. -/
def fbRunH (h : E ⊕ X → StateT τ T (O ⊕ X)) (g : E ⊕ X) : StateT τ T O :=
  letI := ElgotMonad.stateT (T := T) τ
  ElgotMonad.iter (fbBody h) g

/-- The unbounded loopback of the stateful handler `h` along its wire `X`. -/
def loopbackH (h : E ⊕ X → StateT τ T (O ⊕ X)) : E → StateT τ T O :=
  fun e => fbRunH h (.inl e)

/-- A step map of stateful handlers: a map of states that commutes with the steps. -/
def StepMapH (h : E → StateT τ T O) (h' : E → StateT υ T O) (f : τ → υ) : Prop :=
  ∀ e t, (fun p : O × τ => (p.1, f p.2)) <$> (h e).run t = (h' e).run (f t)

/-- The stateless handler of a function. -/
def pureH (f : E → O) : E → StateT Unit T O :=
  fun e => pure (f e)

/-- A handler on relabelled ports. -/
def mapPortsH (h : EG → StateT τ T OG) (fe : E → EG) (fo : OG → O) : E → StateT τ T O :=
  fun e => fo <$> h (fe e)

/-- The loop body in `T` of the activations of `h` on wire values: the loop state is a wire
value with a state. -/
def wireBody (h : E ⊕ X → StateT τ T (O ⊕ X)) : X × τ → T ((O × τ) ⊕ (X × τ)) :=
  fun p => stateTDist <$> (h (.inr p.1)).run p.2

/-- The cascade `Sys.cascadeH` of two handlers given by their answer functions. -/
abbrev cascadeF (h : E → StateT τ T O) (k : O → StateT υ T P) : E → StateT (τ × υ) T P :=
  ⇑(Sys.cascadeH (Handler.mk h : Handler.Stateful T τ (E y^ O))
    (Handler.mk k : Handler.Stateful T υ (O y^ P)))

/-- The parallel composition `Sys.parH` of two handlers given by their answer functions. -/
abbrev parF (h : E → StateT τ T O) (h' : E' → StateT υ T O') :
    E ⊕ E' → StateT (τ × υ) T (O ⊕ O') :=
  ⇑(Sys.parH (Handler.mk h : Handler.Stateful T τ (E y^ O))
    (Handler.mk h' : Handler.Stateful T υ (E' y^ O')))

/-! ### Steps of the cascade and of the parallel composition -/

omit [ElgotMonad T]

/-- A step of the cascade of two handlers. -/
theorem cascadeH_run (h : E → StateT τ T O) (k : O → StateT υ T P) (e : E) (s : τ × υ) :
    (cascadeF h k e).run s =
      (h e).run s.1 >>= fun p => (k p.1).run s.2 >>= fun q => pure (q.1, (p.2, q.2)) := by
  unfold cascadeF Sys.cascadeH
  rw [← Stateful.reindex_eq_link]
  change (Prod.map _root_.id (·, s.2) <$> (h e).run s.1) >>= (fun r =>
    (Prod.map _root_.id (r.2.1, ·) <$> (k r.1).run r.2.2) >>= fun r' => pure (r'.1, r'.2)) = _
  simp only [map_eq_pure_bind, bind_assoc, pure_bind, Prod.map, _root_.id]

/-- A step of the parallel composition of two handlers on a left event. -/
theorem parH_run_inl (h : E → StateT τ T O) (h' : E' → StateT υ T O') (e : E) (s : τ × υ) :
    (parF h h' (.inl e)).run s =
      (h e).run s.1 >>= fun p => pure (Sum.inl p.1, (p.2, s.2)) := by
  change (Prod.map _root_.id (·, s.2) <$> (h e).run s.1) >>= (fun r => pure (Sum.inl r.1, r.2)) = _
  simp only [map_eq_pure_bind, bind_assoc, pure_bind, Prod.map, _root_.id]

/-- A step of the parallel composition of two handlers on a right event. -/
theorem parH_run_inr (h : E → StateT τ T O) (h' : E' → StateT υ T O') (e : E') (s : τ × υ) :
    (parF h h' (.inr e)).run s =
      (h' e).run s.2 >>= fun p => pure (Sum.inr p.1, (s.1, p.2)) := by
  change (Prod.map _root_.id (s.1, ·) <$> (h' e).run s.2) >>= (fun r => pure (Sum.inr r.1, r.2)) = _
  simp only [map_eq_pure_bind, bind_assoc, pure_bind, Prod.map, _root_.id]

omit [LawfulMonad T] in
/-- A step of the stateless handler of a function: the unfolding lemma of `pureH`. -/
theorem pureH_run (f : E → O) (e : E) (s : Unit) : (pureH (T := T) f e).run s = pure (f e, s) :=
  rfl

/-- A step of a handler on relabelled ports. -/
theorem mapPortsH_run (h : EG → StateT τ T OG) (fe : E → EG) (fo : OG → O) (e : E) (s : τ) :
    (mapPortsH h fe fo e).run s = (fun p => (fo p.1, p.2)) <$> (h (fe e)).run s := by
  simp only [mapPortsH, StateT.run_map]

variable [ElgotMonad T]

/-! ### The activation and the wire iteration -/

/-- **Unfolding equation** (fixpoint). -/
theorem fbRunH_unfold (h : E ⊕ X → StateT τ T (O ⊕ X)) (g : E ⊕ X) :
    fbRunH h g = h g >>= Sum.elim pure fun x => fbRunH h (.inr x) := by
  let := ElgotMonad.stateT (T := T) τ
  change ElgotMonad.iter (fbBody h) g = _
  rw [ElgotMonad.iter_fixpoint]
  simp only [fbBody, bind_map_left]
  congr 1
  funext r
  rcases r with o | x <;> rfl

/-- The activation from a wire value is the iteration of `wireBody` (uniformity). -/
theorem fbRunH_inr_run (h : E ⊕ X → StateT τ T (O ⊕ X)) (x : X) (t : τ) :
    (fbRunH h (.inr x)).run t = ElgotMonad.iter (wireBody h) (x, t) := by
  symm
  refine ElgotMonad.iter_uniformity (wireBody h) (stateTBody (fbBody h))
    (fun p => (Sum.inr p.1, p.2)) (fun p => ?_) (x, t)
  simp only [wireBody, stateTBody, fbBody, StateT.run_map]
  simp only [map_eq_pure_bind, bind_assoc, pure_bind]
  congr 1
  funext r
  rcases r with ⟨o | x', t'⟩ <;> simp [stateTDist]

/-- The loopback is one step of the handler followed by the iteration of `wireBody`. -/
theorem loopbackH_run (h : E ⊕ X → StateT τ T (O ⊕ X)) (e : E) (t : τ) :
    (loopbackH h e).run t =
      (h (.inl e)).run t >>= fun r => Sum.elim pure (ElgotMonad.iter (wireBody h))
        (stateTDist r) := by
  rw [loopbackH, fbRunH_unfold, StateT.run_bind]
  congr 1
  funext r
  rcases r with ⟨o | x, t'⟩
  · simp [stateTDist]
  · simpa [stateTDist] using fbRunH_inr_run h x t'

/-! ### The laws -/

/-- **Step maps under the loopback** (uniformity). -/
theorem loopbackH_stepMap {h : E ⊕ X → StateT τ T (O ⊕ X)} {h' : E ⊕ X → StateT υ T (O ⊕ X)}
    {f : τ → υ} (hf : StepMapH h h' f) : StepMapH (loopbackH h) (loopbackH h') f := by
  intro e t
  rw [loopbackH_run, loopbackH_run, ← hf, map_bind, bind_map_left]
  congr 1
  funext r
  rcases r with ⟨o | x, t'⟩
  · simp [stateTDist]
  · simp only [stateTDist, Sum.elim_inr]
    rw [map_eq_pure_bind]
    refine iter_bind_uniform (T := T) _ _ _ (fun p => (p.1, f p.2)) (fun p => ?_) (x, t')
    simp only [wireBody]
    rw [← hf]
    simp only [map_eq_pure_bind, bind_assoc, pure_bind]
    congr 1
    funext r
    rcases r with ⟨o | x', t''⟩ <;> simp [stateTDist]

/-- **Tightening on the event side** (fixpoint, uniformity). -/
theorem loopbackH_seq_left (g : E' → StateT γ T E) (h : E ⊕ X → StateT τ T (O ⊕ X)) :
    StepMapH (loopbackH (cascadeF (parF g (pureH (T := T) (id : X → X))) h))
      (cascadeF g (loopbackH h)) (fun u => (u.1.1, u.2)) := by
  rintro e ⟨⟨c, u⟩, t⟩
  simp only [loopbackH_run, cascadeH_run (T := T), parH_run_inl (T := T), map_eq_pure_bind,
    bind_assoc, pure_bind]
  congr 1
  funext p
  congr 1
  funext r
  rcases r with ⟨o | x, t'⟩
  · simp [stateTDist]
  · simp only [stateTDist, Sum.elim_inr]
    rw [← iter_bind_uniform (T := T) (wireBody h) (wireBody _)
      (fun q => pure (q.1, ((p.2, ()), q.2))) (fun q => (q.1, ((p.2, ()), q.2))) (fun q => ?_)
      (x, t')]
    · simp
    · simp only [wireBody, cascadeH_run (T := T), parH_run_inr (T := T), pureH_run (T := T),
        map_eq_pure_bind, bind_assoc, pure_bind]
      congr 1
      funext r
      rcases r with ⟨o | x', t''⟩ <;> simp [stateTDist]

/-- **Tightening on the output side** (naturality, uniformity). -/
theorem loopbackH_seq_right (h : E ⊕ X → StateT τ T (O ⊕ X)) (k : O → StateT ρ T O') :
    StepMapH (loopbackH (cascadeF h (parF k (pureH (T := T) (id : X → X)))))
      (cascadeF (loopbackH h) k) (fun u => (u.1, u.2.1)) := by
  rintro e ⟨t, r, ⟨⟩⟩
  simp only [loopbackH_run, cascadeH_run (T := T), map_eq_pure_bind, bind_assoc, pure_bind]
  congr 1
  funext p
  rcases p with ⟨o | x, t'⟩
  · simp [stateTDist, parH_run_inl (T := T)]
  · simp only [stateTDist, Sum.elim_inr, parH_run_inr (T := T), pureH_run (T := T), pure_bind,
      id_eq]
    rw [← iter_bind_uniform (T := T) (wireBody h) (wireBody _)
      (fun q => (k q.1).run r >>= fun q' => pure (q'.1, (q.2, (q'.2, ()))))
      (fun q => (q.1, (q.2, (r, ())))) (fun q => ?_) (x, t')]
    · simp
    · simp only [wireBody, cascadeH_run (T := T), map_eq_pure_bind, bind_assoc, pure_bind]
      congr 1
      funext r'
      rcases r' with ⟨o | x', t''⟩ <;>
        simp [stateTDist, parH_run_inl (T := T), parH_run_inr (T := T), pureH_run (T := T)]

/-- **Vanishing for the empty wire** (fixpoint). -/
theorem loopbackH_empty (h : E ⊕ Empty → StateT τ T (O ⊕ Empty)) :
    StepMapH (loopbackH h)
      (cascadeF (pureH (T := T) (Equiv.sumEmpty E Empty).symm)
        (cascadeF h (pureH (T := T) (Equiv.sumEmpty O Empty))))
      (fun t => ((), (t, ()))) := by
  intro e t
  simp only [loopbackH_run, cascadeH_run (T := T), pureH, StateT.run_pure, map_eq_pure_bind,
    bind_assoc, pure_bind]
  congr 1
  funext r
  rcases r with ⟨o | x, t'⟩
  · simp [stateTDist]
  · exact x.elim

/-- **Yanking** (fixpoint, twice). -/
theorem loopbackH_swap :
    StepMapH (loopbackH (pureH (T := T) (Equiv.sumComm X X))) (pureH (T := T) (id : X → X))
      id := by
  intro x u
  rw [loopbackH_run]
  simp only [pureH_run (T := T), pure_bind, stateTDist, Equiv.sumComm_apply, Sum.swap_inl,
    Sum.elim_inr]
  rw [ElgotMonad.iter_fixpoint]
  simp [wireBody, stateTDist, pureH_run (T := T)]

/-- **Superposing on the left** (fixpoint, naturality, uniformity). -/
theorem loopbackH_par_left (h : E ⊕ X → StateT τ T (O ⊕ X)) :
    StepMapH (parF (pureH (T := T) (id : W → W)) (loopbackH h))
      (loopbackH (mapPortsH (parF (pureH (T := T) (id : W → W)) h)
        (Equiv.sumAssoc W E X) (Equiv.sumAssoc W O X).symm)) id := by
  rintro (w | e) ⟨u, t⟩
  · simp [loopbackH_run, mapPortsH_run (T := T), parH_run_inl (T := T), pureH_run (T := T),
      stateTDist]
  · simp only [loopbackH_run, mapPortsH_run (T := T), Equiv.sumAssoc_apply_inl_inr,
      parH_run_inr (T := T), map_eq_pure_bind, bind_assoc, pure_bind, id_eq]
    congr 1
    funext r
    rcases r with ⟨o | x, t'⟩
    · simp [stateTDist]
    · simp only [stateTDist, Sum.elim_inr, Equiv.sumAssoc_symm_apply_inr_inr]
      refine iter_bind_uniform (T := T) (wireBody h) (wireBody _) _ (fun q => (q.1, (u, q.2)))
        (fun q => ?_) (x, t')
      simp only [wireBody, mapPortsH_run (T := T), Equiv.sumAssoc_apply_inr,
        parH_run_inr (T := T), map_eq_pure_bind, bind_assoc, pure_bind]
      congr 1
      funext r
      rcases r with ⟨o | x', t''⟩ <;> simp [stateTDist]

end Handlers

end CatCrypt.Crypto.Elgot
