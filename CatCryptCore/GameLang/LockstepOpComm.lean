/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import PolyFun.PFunctor.Free.Parallel
public import CatCryptCore.GameLang.ITreeSemPasses

/-!
# Lockstep composition of commuting handlers

Lockstep parallel composition of free programs (`FreeM.parallel`) is not bifunctorial for
Kleisli handlers: interpreting a component can erase an operation and change which later
operations synchronise. After interpretation into a monad by two handlers whose effects commute,
the interchange law holds.

Two actions of a monad commute (`ActComm`) when running them in either order gives the same pair
of results. Two handlers commute at a pair of operations (`CommuteAt`) when their actions there
commute, and commute (`Commute`) when they commute at every pair. A joint request interpreted by
`parallelSeq` is independent of the order of its components exactly when the handlers commute at
it. Commuting handlers give commuting interpretations of programs (`Commute.liftM`), so a lockstep
run is the sequential run (`liftM_parallel_parallelSeq`), lockstep composition of one layer of
free handlers is interpreted componentwise (`parallelSeq_comp_parallel`), and the interchange law
of two layers follows (`parallel_comp_interchange`).

The handler `opRun` of the effects of a game (`GameLang/ITreeSem.lean`) is a stateful handler
`opStateful` into `PMF`, and `OpComm` of `GameLang/ITreeSemPasses.lean` is `CommuteAt` for it
(`opComm_iff_commuteAt`). Each commuting pair of effects gives an order-independent joint request
(`parallelSeq_both_eq_swap_of_opComm`). The lockstep law needs `Commute`, i.e. commutation of all
pairs of operations of the two signatures; `opRun` on the whole signature `cvEff` does not have
it, since a write does not commute with a read of the variable it writes. It holds between the
draws (`sampleOp`) and the reads and writes (`memOp`) of a game
(`commute_sample_mem`), and there a lockstep run of a sampler and a memory program is the run of
the sampler followed by that of the memory program (`liftM_parallel_sample_mem`,
`parallel_comp_interchange_sample_mem`).

## Main definitions

* `PFunctor.Handler.ActComm` — two monadic actions commuting.
* `PFunctor.Handler.CommuteAt`, `PFunctor.Handler.Commute` — commuting handlers.
* `CatCrypt.GameLang.opStateful` — the handler of the effects of a game as a stateful handler.
* `CatCrypt.GameLang.effSig`, `CatCrypt.GameLang.opStatefulOn` — a family of effects as a
  signature and its handler; `sampleOp`, `memOp` — draws, and reads and writes.

## Main results

* `PFunctor.Handler.parallelSeq_both_eq_swap_iff` — order independence of a joint request.
* `PFunctor.Handler.parallelSeq_comp_parallelSumComm` — `parallelSeq` against the braiding.
* `PFunctor.Handler.Commute.liftM`, `PFunctor.Handler.Commute.comp` — commuting programs.
* `PFunctor.Handler.liftM_parallel_parallelSeq` — a lockstep run is the sequential run.
* `PFunctor.Handler.parallelSeq_comp_parallel` — one layer of lockstep composition.
* `PFunctor.Handler.parallel_comp_interchange` — lockstep interchange for commuting handlers.
* `CatCrypt.GameLang.opComm_iff_commuteAt` — `OpComm` is `CommuteAt` for `opStateful`.
* `CatCrypt.GameLang.parallelSeq_both_eq_swap_of_opComm`,
  `CatCrypt.GameLang.commute_opStatefulOn_iff`, `CatCrypt.GameLang.commute_sample_sample`,
  `CatCrypt.GameLang.commute_sample_mem` — the commuting pairs of `opRun`.
* `CatCrypt.GameLang.liftM_parallel_sample_mem`,
  `CatCrypt.GameLang.parallel_comp_interchange_sample_mem` — the lockstep law for draws against
  reads and writes.

## References

* Niu, Spivak, *Polynomial Functors: A Mathematical Theory of Interaction*, 2024, §6.3.4
  (duoidality of the parallel product and composition).
* Kock, *Monads on symmetric monoidal closed categories*, 1970 (commutative monads).

Search words: lockstep, parallel composition, interchange law, duoidal, commuting effects,
commutative monad, effect handler, free monad, order independence.
-/

@[expose] public section

set_option autoImplicit false

universe uA₁ uA₂ uA₃ uA₄ uA₅ uA₆ uB uE

namespace PFunctor

namespace Handler

/-! ## Commuting actions -/

section Actions

variable {m : Type uB → Type uE} [Monad m] [LawfulMonad m]

/-- Two actions commute: running `x` then `y` gives the same pair of results as running `y`
then `x`. -/
def ActComm {α β : Type uB} (x : m α) (y : m β) : Prop :=
  (do let a ← x; let b ← y; pure (a, b)) = (do let b ← y; let a ← x; pure (a, b))

variable {α β γ : Type uB}

/-- Commuting actions commute under any continuation of their results. -/
theorem ActComm.bind_bind {x : m α} {y : m β} (h : ActComm x y) (k : α → β → m γ) :
    (x >>= fun a => y >>= fun b => k a b) = (y >>= fun b => x >>= fun a => k a b) := by
  calc (x >>= fun a => y >>= fun b => k a b)
      = (do let a ← x; let b ← y; pure (a, b)) >>= fun p => k p.1 p.2 := by
        simp only [bind_assoc, pure_bind]
    _ = (do let b ← y; let a ← x; pure (a, b)) >>= fun p => k p.1 p.2 := by rw [h]
    _ = (y >>= fun b => x >>= fun a => k a b) := by simp only [bind_assoc, pure_bind]

/-- Commutation of actions is symmetric. -/
theorem ActComm.symm {x : m α} {y : m β} (h : ActComm x y) : ActComm y x :=
  (h.bind_bind fun a b => pure (b, a)).symm

/-- A pure action commutes with every action. -/
theorem ActComm.pure_left (a : α) (y : m β) : ActComm (pure a : m α) y := by
  simp only [ActComm, pure_bind]

/-- A bind commutes with `y` when its first action and each continuation do. -/
theorem ActComm.bind_left {x : m α} {f : α → m γ} {y : m β} (hx : ActComm x y)
    (hf : ∀ a, ActComm (f a) y) : ActComm (x >>= f) y := by
  calc (do let c ← x >>= f; let b ← y; pure (c, b))
      = x >>= fun a => y >>= fun b => f a >>= fun c => pure (c, b) := by
        simp only [bind_assoc]
        congr 1
        funext a
        exact hf a
    _ = y >>= fun b => x >>= fun a => f a >>= fun c => pure (c, b) := hx.bind_bind _
    _ = (do let b ← y; let c ← x >>= f; pure (c, b)) := by simp only [bind_assoc]

/-- `x` commutes with a bind when it commutes with its first action and each continuation. -/
theorem ActComm.bind_right {x : m α} {y : m β} {g : β → m γ} (hy : ActComm x y)
    (hg : ∀ b, ActComm x (g b)) : ActComm x (y >>= g) :=
  (ActComm.bind_left hy.symm fun b => (hg b).symm).symm

end Actions

/-! ## Commuting handlers -/

section Handlers

variable {m : Type uB → Type uE} [Monad m] [LawfulMonad m]
  {P : PFunctor.{uA₁, uB}} {Q : PFunctor.{uA₂, uB}}

/-- The effects of `h₁` at `a` and of `h₂` at `b` commute:
`(do let x ← h₁ a; let y ← h₂ b; pure (x, y)) = (do let y ← h₂ b; let x ← h₁ a; pure (x, y))`. -/
def CommuteAt (h₁ : Handler m P) (h₂ : Handler m Q) (a : P.A) (b : Q.A) : Prop :=
  ActComm (h₁ a) (h₂ b)

/-- The effects of `h₁` and `h₂` commute pairwise. -/
def Commute (h₁ : Handler m P) (h₂ : Handler m Q) : Prop := ∀ a b, CommuteAt h₁ h₂ a b

/-- **Order independence of a joint request.** Interpreting `.both a b` left first equals
interpreting the swapped request `.both b a` with swapped handlers, exactly when the handlers
commute at `a` and `b`. -/
theorem parallelSeq_both_eq_swap_iff (h₁ : Handler m P) (h₂ : Handler m Q) (a : P.A)
    (b : Q.A) :
    parallelSeq h₁ h₂ (.both a b) =
        (Prod.swap <$> parallelSeq h₂ h₁ (.both b a) : m (P.B a × Q.B b)) ↔
      CommuteAt h₁ h₂ a b := by
  have e : (Prod.swap <$> parallelSeq h₂ h₁ (.both b a) : m (P.B a × Q.B b)) =
      (do let y ← h₂ b; let x ← h₁ a; pure (x, y)) := by
    change (Prod.swap <$> (h₂ b >>= fun y => h₁ a >>= fun x => pure (y, x)) :
      m (P.B a × Q.B b)) = _
    simp only [map_bind, map_pure, Prod.swap_prod_mk]
  rw [e]
  exact Iff.rfl

/-- For commuting handlers, `parallelSeq` with the handlers swapped, precomposed with the
braiding of `∥`, is `parallelSeq`. -/
theorem parallelSeq_comp_parallelSumComm {h₁ : Handler m P} {h₂ : Handler m Q}
    (hc : Commute h₁ h₂) :
    (parallelSeq h₂ h₁).comp (ofLens (Lens.parallelSumComm P Q)) = parallelSeq h₁ h₂ := by
  refine Handler.ext fun op => ?_
  cases op with
  | left a => exact bind_pure (h₁ a)
  | right b => exact bind_pure (h₂ b)
  | both a b =>
    change (h₂ b >>= fun y => h₁ a >>= fun x => pure (y, x)) >>= (fun p => pure (p.2, p.1)) =
      parallelSeq h₁ h₂ (.both a b)
    simp only [bind_assoc, pure_bind]
    exact Eq.symm (hc a b)

variable {h₁ : Handler m P} {h₂ : Handler m Q}

/-- Interpretations of programs commute with an action that commutes with every operation. -/
theorem actComm_liftM_left {β : Type uB} {y : m β} (hc : ∀ a, ActComm (h₁ a) y)
    {α : Type uB} (x : FreeM P α) : ActComm (x.liftM h₁) y := by
  induction x with
  | pure a => exact ActComm.pure_left a y
  | lift_bind a k ih => exact ActComm.bind_left (hc a) ih

/-- An action commutes with interpretations of programs when it commutes with every
operation. -/
theorem actComm_liftM_right {α : Type uB} {x : m α} (hc : ∀ b, ActComm x (h₂ b))
    {β : Type uB} (y : FreeM Q β) : ActComm x (y.liftM h₂) :=
  (actComm_liftM_left (fun b => (hc b).symm) y).symm

/-- **Commutation of operations lifts to programs.** -/
theorem Commute.liftM (hc : Commute h₁ h₂) {α β : Type uB} (x : FreeM P α) (y : FreeM Q β) :
    (do let a ← x.liftM h₁; let b ← y.liftM h₂; pure (a, b)) =
      (do let b ← y.liftM h₂; let a ← x.liftM h₁; pure (a, b)) :=
  actComm_liftM_left (fun a => actComm_liftM_right (fun b => hc a b) y) x

/-- Commuting handlers stay commuting after precomposition with free handlers. -/
theorem Commute.comp {P' : PFunctor.{uA₃, uB}} {Q' : PFunctor.{uA₄, uB}}
    (hc : Commute h₁ h₂) (g₁ : Handler (FreeM P) P') (g₂ : Handler (FreeM Q) Q') :
    Commute (h₁.comp g₁) (h₂.comp g₂) :=
  fun a b => Commute.liftM hc (g₁ a) (g₂ b)

omit [LawfulMonad m] in
/-- A left program interpreted by `parallelSeq` is its interpretation by the left handler. -/
theorem liftM_left_parallelSeq (h₁ : Handler m P) (h₂ : Handler m Q) {α : Type uB}
    (x : FreeM P α) : (FreeM.left (Q := Q) x).liftM (parallelSeq h₁ h₂) = x.liftM h₁ := by
  induction x with
  | pure a => rfl
  | lift_bind a k ih => exact congrArg (fun f => h₁ a >>= f) (funext ih)

omit [LawfulMonad m] in
/-- A right program interpreted by `parallelSeq` is its interpretation by the right handler. -/
theorem liftM_right_parallelSeq (h₁ : Handler m P) (h₂ : Handler m Q) {β : Type uB}
    (y : FreeM Q β) : (FreeM.right (P := P) y).liftM (parallelSeq h₁ h₂) = y.liftM h₂ := by
  induction y with
  | pure b => rfl
  | lift_bind b k ih => exact congrArg (fun f => h₂ b >>= f) (funext ih)

/-- The phase after the left program has returned interprets the right program. -/
theorem liftM_parallelAfterLeftReturn (h₁ : Handler m P) (h₂ : Handler m Q) {α β : Type uB}
    (a : α) (y : FreeM Q β) :
    (FreeM.parallelAfterLeftReturn (P := P) a y).liftM (parallelSeq h₁ h₂) =
      (do let b ← y.liftM h₂; pure (a, b)) := by
  induction y with
  | pure b => exact (pure_bind (m := m) b fun b => pure (a, b)).symm
  | lift_bind b k ih =>
    change (h₂ b >>= fun u =>
        (FreeM.parallelAfterLeftReturn (P := P) a (k u)).liftM (parallelSeq h₁ h₂)) =
      (h₂ b >>= fun u => (k u).liftM h₂) >>= fun b' => pure (a, b')
    rw [bind_assoc]
    exact congrArg (h₂ b >>= ·) (funext ih)

/-- **A lockstep run of commuting handlers is the sequential run.** -/
theorem liftM_parallel_parallelSeq (hc : Commute h₁ h₂) {α β : Type uB}
    (x : FreeM P α) (y : FreeM Q β) :
    (FreeM.parallel x y).liftM (parallelSeq h₁ h₂) =
      (do let a ← x.liftM h₁; let b ← y.liftM h₂; pure (a, b)) := by
  induction x generalizing y with
  | pure a =>
    change (FreeM.parallelAfterLeftReturn a y).liftM (parallelSeq h₁ h₂) =
      (pure a : m α) >>= fun a => y.liftM h₂ >>= fun b => pure (a, b)
    rw [pure_bind]
    exact liftM_parallelAfterLeftReturn h₁ h₂ a y
  | lift_bind a k ih =>
    cases y with
    | pure b =>
      change (h₁ a >>= fun u => (FreeM.parallel (k u) (pure b)).liftM (parallelSeq h₁ h₂)) =
        (h₁ a >>= fun u => (k u).liftM h₁) >>= fun a' =>
          (pure b : FreeM Q β).liftM h₂ >>= fun b' => pure (a', b')
      rw [bind_assoc]
      exact congrArg (h₁ a >>= ·) (funext fun u => ih u (pure b))
    | liftBind b k' =>
      change ((h₁ a >>= fun x => h₂ b >>= fun y => pure (x, y)) >>= fun p =>
          (FreeM.parallel (k p.1) (k' p.2)).liftM (parallelSeq h₁ h₂)) =
        (h₁ a >>= fun u => (k u).liftM h₁) >>= fun a' =>
          (h₂ b >>= fun v => (k' v).liftM h₂) >>= fun b' => pure (a', b')
      simp only [bind_assoc, pure_bind, ih]
      congr 1
      funext u
      exact ((actComm_liftM_left (fun a => hc a b) (k u)).bind_bind fun a' v =>
        (k' v).liftM h₂ >>= fun b' => pure (a', b')).symm

/-- **One layer of lockstep composition** under commuting handlers is interpreted
componentwise. -/
theorem parallelSeq_comp_parallel {R : PFunctor.{uA₃, uB}} {V : PFunctor.{uA₄, uB}}
    (f₁ : Handler (FreeM R) P) (f₂ : Handler (FreeM V) Q)
    (h₁ : Handler m R) (h₂ : Handler m V) (hc : Commute h₁ h₂) :
    (parallelSeq h₁ h₂).comp (Handler.parallel f₁ f₂) =
      parallelSeq (h₁.comp f₁) (h₂.comp f₂) := by
  refine Handler.ext fun op => ?_
  cases op with
  | left a => exact liftM_left_parallelSeq h₁ h₂ (f₁ a)
  | right b => exact liftM_right_parallelSeq h₁ h₂ (f₂ b)
  | both a b => exact liftM_parallel_parallelSeq hc (f₁ a) (f₂ b)

/-- **Lockstep interchange for commuting handlers.** Interpreted by `parallelSeq` of commuting
handlers, two layers of lockstep composition equal the lockstep composition of the composites. -/
theorem parallel_comp_interchange {R₁ : PFunctor.{uA₃, uB}} {R₂ : PFunctor.{uA₄, uB}}
    {V₁ : PFunctor.{uA₅, uB}} {V₂ : PFunctor.{uA₆, uB}}
    (f₁ : Handler (FreeM R₁) P) (f₂ : Handler (FreeM R₂) Q)
    (g₁ : Handler (FreeM V₁) R₁) (g₂ : Handler (FreeM V₂) R₂)
    (h₁ : Handler m V₁) (h₂ : Handler m V₂) (hc : Commute h₁ h₂) :
    (parallelSeq h₁ h₂).comp ((Handler.parallel g₁ g₂).comp (Handler.parallel f₁ f₂)) =
      (parallelSeq h₁ h₂).comp (Handler.parallel (g₁.comp f₁) (g₂.comp f₂)) := by
  rw [← comp_assoc, parallelSeq_comp_parallel g₁ g₂ h₁ h₂ hc,
    parallelSeq_comp_parallel f₁ f₂ _ _ (Commute.comp hc g₁ g₂),
    parallelSeq_comp_parallel _ _ h₁ h₂ hc, comp_assoc, comp_assoc]

end Handlers

end Handler

end PFunctor

/-! ## The effects of a game -/

namespace CatCrypt.GameLang

open PFunctor PFunctor.Handler

variable {S : CvSig}

/-- The handler `opRun` of the effects of a game as a stateful handler into `PMF` over the
handler state. -/
noncomputable def opStateful (ρ : ParamVal) :
    Handler.Stateful PMF (HSt S) (cvEff S (ImpSig.empty S)) :=
  ⟨fun op => StateT.mk (opRun ρ op)⟩

/-- **`OpComm` is `CommuteAt`.** Two effects commute under `opRun` for every continuation exactly
when the stateful handler `opStateful` commutes at them. -/
theorem opComm_iff_commuteAt (ρ : ParamVal) (op₁ op₂ : CvOp S (ImpSig.empty S)) :
    OpComm ρ op₁ op₂ ↔ CommuteAt (opStateful ρ) (opStateful ρ) op₁ op₂ := by
  constructor
  · intro hc
    apply StateT.ext
    intro s
    simp only [StateT.run_bind, StateT.run_pure, opStateful]
    exact hc _ s fun x y s' => PMF.pure ((x, y), s')
  · intro hc β h f
    have hb : ∀ {γ δ : Type} (p : PMF γ) (g : γ → PMF δ), p >>= g = p.bind g :=
      fun _ _ => rfl
    have hp : ∀ {γ : Type} (x : γ), (pure x : PMF γ) = PMF.pure x := fun _ => rfl
    have := congrArg (fun g => (g.run h).bind fun r => f r.1.1 r.1.2 r.2) hc
    simp only [StateT.run_bind, StateT.run_pure, opStateful, hb, hp, PMF.bind_bind,
      PMF.pure_bind] at this
    exact this

/-- **Order independence of a joint request of commuting effects.** -/
theorem parallelSeq_both_eq_swap_of_opComm (ρ : ParamVal) {op₁ op₂ : CvOp S (ImpSig.empty S)}
    (hc : OpComm ρ op₁ op₂) :
    parallelSeq (opStateful ρ) (opStateful ρ) (.both op₁ op₂) =
      (Prod.swap <$> parallelSeq (opStateful ρ) (opStateful ρ) (.both op₂ op₁) :
        StateT (HSt S) PMF (op₁.Res × op₂.Res)) :=
  (parallelSeq_both_eq_swap_iff _ _ _ _).2 ((opComm_iff_commuteAt ρ op₁ op₂).1 hc)

/-- The signature of the effects `e a` of a game, indexed by `a : A`. -/
def effSig {A : Type} (e : A → CvOp S (ImpSig.empty S)) : PFunctor.{0, 0} :=
  ⟨A, fun a => (e a).Res⟩

/-- The handler `opStateful` on the effects `e a`. -/
noncomputable def opStatefulOn (ρ : ParamVal) {A : Type} (e : A → CvOp S (ImpSig.empty S)) :
    Handler.Stateful PMF (HSt S) (effSig e) :=
  ⟨fun a => opStateful ρ (e a)⟩

/-- The handlers on two families of effects commute exactly when each pair of effects commutes
under `opRun`. -/
theorem commute_opStatefulOn_iff (ρ : ParamVal) {A B : Type} (e₁ : A → CvOp S (ImpSig.empty S))
    (e₂ : B → CvOp S (ImpSig.empty S)) :
    Commute (opStatefulOn ρ e₁) (opStatefulOn ρ e₂) ↔ ∀ a b, OpComm ρ (e₁ a) (e₂ b) :=
  forall_congr' fun a => forall_congr' fun b => (opComm_iff_commuteAt ρ (e₁ a) (e₂ b)).symm

variable (S) in
/-- The draws of a game, indexed by their types. -/
def sampleOp (t : S.Ty) : CvOp S (ImpSig.empty S) := .sample t

variable (S) in
/-- The reads (`.inl`) and writes (`.inr`) of a game. -/
def memOp : (List (Exp S) × IdxEnv) ⊕ (List ℕ × List (Var × Val S)) → CvOp S (ImpSig.empty S)
  | .inl (ms, ι) => .read ms ι
  | .inr (ĩ, bs) => .write ĩ bs

/-- Draws commute with draws. -/
theorem commute_sample_sample (ρ : ParamVal) :
    Commute (opStatefulOn ρ (sampleOp S)) (opStatefulOn ρ (sampleOp S)) :=
  (commute_opStatefulOn_iff ρ _ _).2 fun t u => opComm_sample_sample ρ t u

/-- Draws commute with reads and writes. -/
theorem commute_sample_mem (ρ : ParamVal) :
    Commute (opStatefulOn ρ (sampleOp S)) (opStatefulOn ρ (memOp S)) := by
  refine (commute_opStatefulOn_iff ρ _ _).2 fun t c => ?_
  rcases c with ⟨ms, ι⟩ | ⟨ĩ, bs⟩
  · exact opComm_sample_read ρ t ms ι
  · exact opComm_sample_write ρ t ĩ bs

/-- **A lockstep run of a sampler and a memory program** under `opRun` is the run of the sampler
followed by the run of the memory program. -/
theorem liftM_parallel_sample_mem (ρ : ParamVal) {α β : Type}
    (x : FreeM (effSig (sampleOp S)) α) (y : FreeM (effSig (memOp S)) β) :
    (FreeM.parallel x y).liftM
        (parallelSeq (opStatefulOn ρ (sampleOp S)) (opStatefulOn ρ (memOp S))) =
      (do let a ← x.liftM (opStatefulOn ρ (sampleOp S))
          let b ← y.liftM (opStatefulOn ρ (memOp S))
          pure (a, b)) :=
  liftM_parallel_parallelSeq (commute_sample_mem ρ) x y

/-- **Lockstep interchange for a sampler and a memory program** under `opRun`. -/
theorem parallel_comp_interchange_sample_mem (ρ : ParamVal)
    {P Q R₁ R₂ : PFunctor.{0, 0}}
    (f₁ : Handler (FreeM R₁) P) (f₂ : Handler (FreeM R₂) Q)
    (g₁ : Handler (FreeM (effSig (sampleOp S))) R₁) (g₂ : Handler (FreeM (effSig (memOp S))) R₂) :
    (parallelSeq (opStatefulOn ρ (sampleOp S)) (opStatefulOn ρ (memOp S))).comp
        ((Handler.parallel g₁ g₂).comp (Handler.parallel f₁ f₂)) =
      (parallelSeq (opStatefulOn ρ (sampleOp S)) (opStatefulOn ρ (memOp S))).comp
        (Handler.parallel (g₁.comp f₁) (g₂.comp f₂)) :=
  parallel_comp_interchange f₁ f₂ g₁ g₂ _ _ (commute_sample_mem ρ)

end CatCrypt.GameLang
