/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.UCSimD

/-!
# Multi-call simulators bounded in D

A multi-call simulator (`MultiHybrid`) is in the class `MultiHybridSized` when its steps
`start`, `resume` and `finish` are realized by closed D-terms at a time `a` and a size `sa`,
its initial state is the value of a closed term within these bounds, and it makes at most
`a + 1` calls per activation. The environment reduction `MultiHybrid.reduceEnv` runs `π.calls`
inner rounds per outer round and keeps its counter and its pending decision in an `Option` and
a natural number. Its D form `MultiHybrid.reduceEnvD` keeps them in a sum with `Unit` and
a counter in `Fin (π.fuel + 1)`, a state of a first-order D type, and has the same advantage.

## Main definitions

* `MultiHybridSized`: the class of multi-call simulators realized in D.
* `MultiHybrid.reduceD`, `MultiHybrid.reduceEnvD`: the reduced strategy on a D state.
* `MultiHybridSized.sizedEnvReduction`: the multi-call context as a sized environment
  reduction.
* `RealizesSimMultiD`: concrete realization behind a multi-call simulator of the class.

## Main results

* `view_stratMap`, `adv_stratMap`: strategies related by a state map have related views and
  the same advantage.
* `MultiHybrid.adv_withSub_reduceEnvD`: the D-state reduction has the advantage of the
  composed systems on idle subroutines.
* `sizedTimeAdm_const`, `sizedTimeAdm_branch`, `sizedTimeAdm_ofCEq`: the constant map of a
  closed term, the case analysis along a realized classifier, and a pure map whose body
  evaluates within a step bound.
* `sizedTimeAdm_finZeroTest`: the test and decrement of a counter in `Fin (n + 1)`, at time
  `2 |n + 1| + 4`.
* `sizedTimeAdm_rnextD`, `sizedTimeAdm_robsD`: the reduced steps are realized at an additive
  constant over the steps of the environment and the simulator.
* `MultiHybridSized.reduceEnvD_sized`: the reduced environment is realized at
  `(t + 2a + 800(|fuel + 1| + 1), s + 2sa + 800(|fuel| + 1), q (a + 1))`, where `|n|` is
  `Nat.size n`.
* `multiHybridSized_exists_sizedEnvReduction`: the class of environments is kept.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.UCTransparent

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Complexity.D
open scoped ENNReal

/-! ## Strategies related by a state map -/

section StratMap

variable {α β τ υ E O : Type}

/-- Runs of two strategies related by a state map `f` that commutes with their steps are
related by `f`. -/
theorem loop_stratMap (S : Sys τ E O) (W : Strat α E O) (W' : Strat β E O) (f : β → α)
    (hnext : ∀ x, SPComp.map (fun p => (f p.1, p.2)) (W'.next x) = W.next (f x))
    (hobs : ∀ x o, SPComp.map f (W'.obs x o) = W.obs (f x) o) :
    ∀ n (b : β) (c : τ × Bool),
      SPComp.map (fun c => (f c.1, c.2)) (loop S (fun _ => false) W' n (b, c)) =
        loop S (fun _ => false) W n (f b, c) := by
  intro n
  induction n with
  | zero => intro b c; simp [loop, SPComp.map]
  | succ n ih =>
    intro b c
    simp only [SPComp.map] at ih ⊢
    simp only [loop, ← hnext, ← hobs, ← ih, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]

/-- The view of a strategy is the image under `f` of the view of a strategy related to it by
`f`. -/
theorem view_stratMap (S : Sys τ E O) (W : Strat α E O) (W' : Strat β E O) (f : β → α)
    (hinit : f W'.init = W.init) (hr : W'.rounds = W.rounds)
    (hnext : ∀ x, SPComp.map (fun p => (f p.1, p.2)) (W'.next x) = W.next (f x))
    (hobs : ∀ x o, SPComp.map f (W'.obs x o) = W.obs (f x) o) :
    view S W = SPComp.map f (view S W') := by
  unfold view run
  have h := loop_stratMap S W W' f hnext hobs W'.rounds W'.init (S.init, false)
  beta_reduce
  rw [← hr, ← hinit, ← h]
  simp [SPComp.map, SPComp.bind_assoc]

/-- Environments whose strategies are related by `f`, on the same heap, whose distinguishers
agree along `f`, have the same advantage. -/
theorem adv_stratMap (X : Sys τ E O) (Y : Sys υ E O) (Z : Env (Strat α E O) α)
    (Z' : Env (Strat β E O) β) (f : β → α) (hinit : f Z'.input.init = Z.input.init)
    (hr : Z'.input.rounds = Z.input.rounds)
    (hnext : ∀ x, SPComp.map (fun p => (f p.1, p.2)) (Z'.input.next x) = Z.input.next (f x))
    (hobs : ∀ x o, SPComp.map f (Z'.input.obs x o) = Z.input.obs (f x) o)
    (hheap : Z'.heap = Z.heap) (hdist : ∀ x, Z'.dist x = Z.dist (f x)) :
    adv X Y Z' = adv X Y Z := by
  rw [adv_eq, adv_eq, view_stratMap X _ _ f hinit hr hnext hobs,
    view_stratMap Y _ _ f hinit hr hnext hobs, hheap, show Z'.dist = fun x => Z.dist (f x) from
      funext hdist]
  simp [SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]

end StratMap

/-! ## The reduced strategy on a D state -/

namespace MultiHybrid

variable {σ τ υ ζ E O EG OG : Type}

/-- The state of the reduced environment with the start of an outer round as a left summand and
the number of inner rounds left as an element of `Fin (π.fuel + 1)`. -/
abbrev DState (π : MultiHybrid σ E O EG OG) (ζ : Type) : Type :=
  ζ × σ × (Unit ⊕ ((EG ⊕ O) × Fin (π.fuel + 1)))

/-- The state of `MultiHybrid.reduce` that a state of `DState` stands for. -/
def decode (π : MultiHybrid σ E O EG OG) : π.DState ζ → RState σ ζ EG O
  | (z, s, .inl _) => (z, s, none)
  | (z, s, .inr (d, i)) => (z, s, some (d, i.val))

/-- The choice of the next subroutine event, on `DState`. -/
noncomputable def rnextD (π : MultiHybrid σ E O EG OG) (idle : EG) (Z : Strat ζ E O) :
    π.DState ζ → SPComp (π.DState ζ × EG)
  | (z, s, .inl _) =>
    SPComp.bind (Z.next z) fun a =>
      SPComp.bind (π.start s a.2) fun r =>
        SPComp.pure ((a.1, r.1, .inr (r.2, Fin.last π.fuel)), evOf idle r.2)
  | (z, s, .inr (d, i)) => SPComp.pure ((z, s, .inr (d, i)), evOf idle d)

/-- The processing of a subroutine answer, on `DState`. -/
noncomputable def robsD (π : MultiHybrid σ E O EG OG) (Z : Strat ζ E O) :
    π.DState ζ → OG → SPComp (π.DState ζ)
  | (z, s, .inl _), _ => SPComp.pure (z, s, .inl ())
  | (z, s, .inr (.inl _, i)), o =>
    if i = 0 then
      SPComp.bind (π.finish s o) fun r =>
        SPComp.bind (Z.obs z r.2) fun z' => SPComp.pure (z', r.1, .inl ())
    else SPComp.bind (π.resume s o) fun r => SPComp.pure (z, r.1, .inr (r.2, i - 1))
  | (z, s, .inr (.inr o, i)), _ =>
    if i = 0 then SPComp.bind (Z.obs z o) fun z' => SPComp.pure (z', s, .inl ())
    else SPComp.pure (z, s, .inr (.inr o, i - 1))

/-- The reduced `next` step on the D state never fails. -/
theorem rnextD_noFail (π : MultiHybrid σ E O EG OG) (idle : EG) (Z : Strat ζ E O)
    (x : π.DState ζ) : SPComp.NoFail (π.rnextD idle Z x) := by
  rcases x with ⟨z, s, _ | ⟨d, i⟩⟩ <;> simp only [rnextD]
  · exact Assumptions.SPComp.bind_noFail (Z.next_noFail _) fun _ =>
      Assumptions.SPComp.bind_noFail (π.start_noFail _ _) fun _ => SPComp.pure_noFail _
  · exact SPComp.pure_noFail _

/-- The reduced `obs` step on the D state never fails. -/
theorem robsD_noFail (π : MultiHybrid σ E O EG OG) (Z : Strat ζ E O) (x : π.DState ζ)
    (o : OG) : SPComp.NoFail (π.robsD Z x o) := by
  rcases x with ⟨z, s, _ | ⟨_ | _, i⟩⟩ <;> simp only [robsD]
  · exact SPComp.pure_noFail _
  · split_ifs
    · exact Assumptions.SPComp.bind_noFail (π.finish_noFail _ _) fun _ =>
        Assumptions.SPComp.bind_noFail (Z.obs_noFail _ _) fun _ => SPComp.pure_noFail _
    · exact Assumptions.SPComp.bind_noFail (π.resume_noFail _ _) fun _ => SPComp.pure_noFail _
  · split_ifs
    · exact Assumptions.SPComp.bind_noFail (Z.obs_noFail _ _) fun _ => SPComp.pure_noFail _
    · exact SPComp.pure_noFail _

/-- The reduced strategy of `MultiHybrid.reduce` on `DState`. -/
noncomputable def reduceD (π : MultiHybrid σ E O EG OG) (idle : EG) (Z : Strat ζ E O) :
    Strat (π.DState ζ) EG OG where
  rounds := Z.rounds * π.calls
  init := (Z.init, π.init, .inl ())
  next := π.rnextD idle Z
  obs := π.robsD Z
  next_noFail := π.rnextD_noFail idle Z
  obs_noFail := π.robsD_noFail Z

/-- The reduced environment on `DState`. -/
noncomputable def reduceEnvD (π : MultiHybrid σ E O EG OG) (idle : EG)
    (Z : Env (Strat ζ E O) ζ) : Env (Strat (π.DState ζ) EG OG) (π.DState ζ) :=
  ⟨π.reduceD idle Z.input, Z.heap, fun x => Z.dist x.1⟩

/-- The value of the predecessor in `Fin (n + 1)` of a successor, in the form `simp` leaves. -/
private theorem fin_pred_val {n k : ℕ} (hk : k + 1 < n + 1) :
    (n + 1 - 1 % (n + 1) + (k + 1)) % (n + 1) = k := by
  rcases n with _ | n
  · omega
  · rw [Nat.mod_eq_of_lt (by omega : 1 < n + 1 + 1),
      show n + 1 + 1 - 1 + (k + 1) = k + (n + 1 + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

/-- The decoding of the D state commutes with the reduced `next` steps. -/
theorem rnextD_decode (π : MultiHybrid σ E O EG OG) (idle : EG) (Z : Strat ζ E O)
    (x : π.DState ζ) :
    SPComp.map (fun p => (π.decode p.1, p.2)) (π.rnextD idle Z x) =
      π.rnext idle Z (π.decode x) := by
  rcases x with ⟨z, s, _ | ⟨d, i⟩⟩ <;>
    simp [rnextD, rnext, decode, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]

/-- The decoding of the D state commutes with the reduced `obs` steps. -/
theorem robsD_decode (π : MultiHybrid σ E O EG OG) (Z : Strat ζ E O) (x : π.DState ζ)
    (o : OG) : SPComp.map π.decode (π.robsD Z x o) = π.robs Z (π.decode x) o := by
  rcases x with ⟨z, s, _ | ⟨_ | _, ⟨_ | k, hk⟩⟩⟩
  all_goals simp only [SPComp.map, robsD, Fin.zero_eta, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
    Nat.zero_mod, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Fin.sub_def, decode,
    SPComp.bind_assoc, SPComp.pure_bind, robs]
  all_goals rw [fin_pred_val hk]

/-- **The D-state reduction keeps the advantage.** The advantage of `Z` between `π.withSub X`
and `π.withSub Y` is the advantage of `π.reduceEnvD idle Z` between `X` and `Y`, for
subroutines idle at `idle`. -/
theorem adv_withSub_reduceEnvD (π : MultiHybrid σ E O EG OG) (idle : EG) (oX oY : OG)
    (X : Sys τ EG OG) (Y : Sys υ EG OG) (hX : IdleAt X idle oX) (hY : IdleAt Y idle oY)
    (Z : Env (Strat ζ E O) ζ) :
    adv (π.withSub X) (π.withSub Y) Z = adv X Y (π.reduceEnvD idle Z) := by
  rw [π.adv_withSub idle oX oY X Y hX hY Z]
  exact (adv_stratMap X Y (π.reduceEnv idle Z) (π.reduceEnvD idle Z) π.decode rfl rfl
    (π.rnextD_decode idle Z.input) (π.robsD_decode Z.input) rfl fun x => by
      rcases x with ⟨z, s, _ | ⟨d, i⟩⟩ <;> rfl).symm

end MultiHybrid

/-! ## Combinators of sized admissibility -/

section Combinators

variable {O : CTree.Oracle} {a b c d : Ty}

/-- **The constant map of a closed term.** The value `v` of a closed term `m` that evaluates in
`k` steps is the image of every input, at time `k + 1` and size `1 + m.size`. -/
theorem sizedTimeAdm_const (ha : a.FO) (hb : b.FO) {m : Tm [] b} {k : ℕ} {v : Val b}
    (hm : m.EvalsTo k v) :
    SizedTimeAdm (a := a) O (k + 1) (1 + m.size) (fun _ => SPComp.pure v) := by
  refine ⟨ha, hb, ⟨⟨.lam m.weaken, 0, k, fun x => (m.weaken : Tm [a] b).eval (Env.nil.cons x),
    rfl, fun x => ?_, by omega, fun x => ?_⟩, ?_⟩⟩
  · rw [Tm.eval_weaken, hm, cost_stepN_tick]
    simp
  · rw [Tm.eval_weaken, hm, run_stepN_tick]
    rfl
  · simp [Tm.size, Tm.size_weaken]

/-- **Case analysis along a classifier.** A pure classifier `κ` realized at `(tk, sk)`
followed by `f` on the left summand and `g` on the right one is realized at the time of the
classifier plus the larger of the two times, and the sum of the sizes, plus constants. -/
theorem sizedTimeAdm_branch {tk sk n s m s' : ℕ} {κ : Val a → Val (.sum b c)}
    (hκ : SizedTimeAdm O tk sk fun x => SPComp.pure (κ x))
    {f : Val b → SPComp (Val d)} {g : Val c → SPComp (Val d)}
    (hf : SizedTimeAdm O n s f) (hg : SizedTimeAdm O m s' g) :
    SizedTimeAdm O (tk + max n m + 10) (sk + s + s' + 40) fun x => Sum.elim f g (κ x) := by
  have hd : d.FO := hf.2.1
  have k2 := sizedTimeAdm_ofBody (O := O) (a := .sum d d) (b := d) ⟨hd, hd⟩ hd
    (.case (.var .here) (.var .here) (.var .here)) 1
    (fun v => by rcases v with _ | _ <;> exact le_of_eq rfl)
    (fun x => SPComp.pure (Sum.elim id id x)) (fun x => by rcases x with _ | _ <;> rfl)
  have k := (sizedTimeAdm_bind hκ (sizedTimeAdm_bind (sizedTimeAdm_mapSum hf hg) k2)).mono
    (m := tk + max n m + 10) (s' := sk + s + s' + 40) (by omega) (by simp only [Tm.size]; omega)
  refine cast (congrArg _ (funext fun x => ?_)) k
  simp only [bind, Val]
  rcases κ x with y | y <;> simp [mapSum, SPComp.map, SPComp.bind_assoc, SPComp.pure_bind]

/-- The pure map `g` is realized by `λx. body` when `body` evaluates at every input `v` to
`g v` in at most `B` steps without effects. -/
theorem sizedTimeAdm_ofCEq (ha : a.FO) (hb : b.FO) (body : Tm [a] b) (B : ℕ)
    (g : Val a → Val b)
    (h : ∀ v, ∃ c, c ≤ B ∧ Reflect.CEq body (Env.nil.cons v) c (g v)) :
    SizedTimeAdm O (B + 1) (1 + body.size) (fun v => SPComp.pure (g v)) := by
  refine ⟨ha, hb, ⟨⟨.lam body, 0, B, fun v => body.eval (Env.nil.cons v), rfl, fun v => ?_,
    by omega, fun v => ?_⟩, by simp [Tm.size]⟩⟩
  · obtain ⟨c, hc, hv⟩ := h v
    rw [hv, cost_stepN_tick]
    simpa using hc
  · obtain ⟨c, -, hv⟩ := h v
    rw [hv, run_stepN_tick]
    rfl

/-- `CEq` at a left injection. -/
theorem ceq_inl {Γ : List Ty} {ρ : Env Γ} {x : Tm Γ a} {k : ℕ} {v : Val a}
    (h : Reflect.CEq x ρ k v) :
    Reflect.CEq (Tm.inl (b := b) x) ρ k (Sum.inl v : Val a ⊕ Val b) := by
  change ((x.eval ρ).bind fun v => .ret (Sum.inl v : Val a ⊕ Val b)) = _
  rw [h]
  exact Reflect.stepN_ret_bind k v _

/-- `CEq` at a right injection. -/
theorem ceq_inr {Γ : List Ty} {ρ : Env Γ} {x : Tm Γ b} {k : ℕ} {v : Val b}
    (h : Reflect.CEq x ρ k v) :
    Reflect.CEq (Tm.inr (a := a) x) ρ k (Sum.inr v : Val a ⊕ Val b) := by
  change ((x.eval ρ).bind fun v => .ret (Sum.inr v : Val a ⊕ Val b)) = _
  rw [h]
  exact Reflect.stepN_ret_bind k v _

/-- The test of a counter in `Fin (n + 1)`: zero, or the predecessor. -/
def finZeroTest {α : Type} {n : ℕ} (p : α × Fin (n + 1)) : α ⊕ (α × Fin (n + 1)) :=
  if p.2 = 0 then .inl p.1 else .inr (p.1, p.2 - 1)

/-- The counter test is realized by a comparison and a subtraction in `Fin (n + 1)`. -/
theorem sizedTimeAdm_finZeroTest {x : Ty} (hx : x.FO) (n : ℕ) :
    SizedTimeAdm (a := .prod x (.fin n)) (b := .sum x (.prod x (.fin n))) O
      (2 * Nat.size (n + 1) + 4) (4 * Nat.size n + 30)
      fun p => SPComp.pure (finZeroTest (n := n) p) := by
  refine (sizedTimeAdm_ofCEq (a := .prod x (.fin n)) (b := .sum x (.prod x (.fin n)))
    ⟨hx, trivial⟩ ⟨hx, hx, trivial⟩
    (.ite (.prim (.finEq n) (.pair (.snd (.var .here)) (.lit (.fin n) (0 : Fin (n + 1)))))
      (.inl (.fst (.var .here)))
      (.inr (.pair (.fst (.var .here))
        (.prim (.finSub n) (.pair (.snd (.var .here)) (.lit (.fin n) (1 : Fin (n + 1))))))))
    (2 * Nat.size (n + 1) + 3) _ fun v => ?_).mono le_rfl
    (by simp only [Tm.size, Prim.size, FTy.bits]; omega)
  have hb := Reflect.CEq.prim (Prim.finEq n)
    (Reflect.CEq.pair (Reflect.CEq.snd (Reflect.CEq.var (Var.here) (Env.nil.cons v)))
      (Reflect.CEq.lit (.fin n) (0 : Fin (n + 1)) (Env.nil.cons v)))
  have hl := ceq_inl (b := .prod x (.fin n))
    (Reflect.CEq.fst (Reflect.CEq.var (Var.here) (Env.nil.cons v)))
  have hr := ceq_inr (a := x) (Reflect.CEq.pair (Reflect.CEq.fst (Reflect.CEq.var (Var.here)
    (Env.nil.cons v))) (Reflect.CEq.prim (Prim.finSub n)
      (Reflect.CEq.pair (Reflect.CEq.snd (Reflect.CEq.var (Var.here) (Env.nil.cons v)))
        (Reflect.CEq.lit (.fin n) (1 : Fin (n + 1)) (Env.nil.cons v)))))
  have h := Reflect.CEq.ite (E := id) hb hl hr
  refine ⟨_, ?_, h⟩
  simp only [Prim.cost]
  split_ifs <;> omega

end Combinators

/-! ## The class of multi-call simulators -/

section Class

variable (Or : CTree.Oracle)

/-- The multi-call simulator `π` over first-order D types is realized at time `a` and size
`sa`: its `start`, `resume` and `finish` steps are realized by closed D-terms within these
bounds, its initial state is the value of a closed term within them, and it makes at most
`a + 1` calls per activation. -/
structure MultiHybridSized (σ e o eG oG : Ty) (a sa : ℕ)
    (π : MultiHybrid (Val σ) (Val e) (Val o) (Val eG) (Val oG)) : Prop where
  /-- The state type is first-order. -/
  fo : σ.FO
  /-- The initial state is the value of a closed term of size at most `sa` within `a` steps. -/
  init : ∃ (m : Tm [] σ) (c : ℕ), m.EvalsTo c π.init ∧ c ≤ a ∧ m.size ≤ sa
  /-- The step from an outer event. -/
  start : SizedTimeAdm (a := .prod σ e) (b := .prod σ (.sum eG o)) Or a sa
    fun p => π.start p.1 p.2
  /-- The step from a subroutine answer. -/
  resume : SizedTimeAdm (a := .prod σ oG) (b := .prod σ (.sum eG o)) Or a sa
    fun p => π.resume p.1 p.2
  /-- The step from the last subroutine answer. -/
  finish : SizedTimeAdm (a := .prod σ oG) (b := .prod σ o) Or a sa fun p => π.finish p.1 p.2
  /-- The number of calls per activation. -/
  fuel_le : π.fuel ≤ a

/-- The D type of `MultiHybrid.DState` at the state type `z` of the environment and the bound
`n` of the counter. -/
abbrev dstateTy (z σ eG o : Ty) (n : ℕ) : Ty :=
  .prod z (.prod σ (.sum .unit (.prod (.sum eG o) (.fin n))))

end Class

/-! ## Classifiers of the reduced state -/

namespace MultiHybrid

variable {σ ζ E O EG OG : Type}

/-- The classification of a reduced state for the choice of the next event: the start of an
outer round, with the states of the environment and of `π`, or a pending decision. -/
def nextClass (π : MultiHybrid σ E O EG OG) :
    π.DState ζ → (ζ × σ) ⊕ (ζ × σ × ((EG ⊕ O) × Fin (π.fuel + 1)))
  | (z, s, .inl _) => .inl (z, s)
  | (z, s, .inr p) => .inr (z, s, p)

/-- The classification of a state with a decision: a subroutine event, or an outer output. -/
def idleClass {D : Type} : D × (EG ⊕ O) → (D × EG) ⊕ D
  | (x, .inl g) => .inl (x, g)
  | (x, .inr _) => .inr x

/-- The classification of a reduced state and a subroutine answer: the start of an outer
round, a pending subroutine event with the answer and the counter, or a pending outer output
with the counter. -/
def obsSplit (π : MultiHybrid σ E O EG OG) : π.DState ζ × OG →
    π.DState ζ ⊕ (((ζ × σ × OG) × Fin (π.fuel + 1)) ⊕ ((ζ × σ × O) × Fin (π.fuel + 1)))
  | ((z, s, .inl u), _) => .inl (z, s, .inl u)
  | ((z, s, .inr (.inl _, i)), o) => .inr (.inl ((z, s, o), i))
  | ((z, s, .inr (.inr o', i)), _) => .inr (.inr ((z, s, o'), i))

end MultiHybrid

/-! ## The reduced steps are realized -/

section Sized

variable {Or : CTree.Oracle} {z σ e o eG oG : Ty}

/-- The D type of the reduced state is first-order. -/
theorem dstateTy_fo (hz : z.FO) (hσ : σ.FO) (hg : eG.FO) (ho : o.FO) (n : ℕ) :
    (dstateTy z σ eG o n).FO :=
  ⟨hz, hσ, trivial, ⟨hg, ho⟩, trivial⟩

/-- The choice of the next event of the reduced environment is realized at an additive
constant over the step of the environment, `start` and the idle event. -/
theorem sizedTimeAdm_rnextD {t s a sa k : ℕ}
    (π : MultiHybrid (Val σ) (Val e) (Val o) (Val eG) (Val oG)) (idle : Val eG)
    {m : Tm [] eG} (hm : m.EvalsTo k idle) {Z : Strat (Val z) (Val e) (Val o)}
    (hn : SizedTimeAdm (a := z) (b := .prod z e) Or t s Z.next)
    (hst : SizedTimeAdm (a := .prod σ e) (b := .prod σ (.sum eG o)) Or a sa
      fun p => π.start p.1 p.2) :
    SizedTimeAdm (a := dstateTy z σ eG o π.fuel) (b := .prod (dstateTy z σ eG o π.fuel) eG) Or
      (t + a + k + 60) (s + sa + m.size + 300 + Nat.size π.fuel)
      (π.rnextD (ζ := Val z) idle Z) := by
  have hz : z.FO := hn.1
  have hσ : σ.FO := hst.1.1
  have he : e.FO := hst.1.2
  have hg : eG.FO := hst.2.1.2.1
  have ho : o.FO := hst.2.1.2.2
  have hD := dstateTy_fo hz hσ hg ho π.fuel
  have c1 := sizedTimeAdm_ofBody (O := Or) (a := dstateTy z σ eG o π.fuel)
    (b := .sum (.prod z σ) (.prod z (.prod σ (.prod (.sum eG o) (.fin π.fuel))))) hD
    ⟨⟨hz, hσ⟩, hz, hσ, ⟨hg, ho⟩, trivial⟩
    (.case (.snd (.snd (.var .here)))
      (.inl (.pair (.fst (.var (.there .here))) (.fst (.snd (.var (.there .here))))))
      (.inr (.pair (.fst (.var (.there .here)))
        (.pair (.fst (.snd (.var (.there .here)))) (.var .here))))) 1
    (fun v => by rcases v with ⟨_, _, _ | _⟩ <;> exact le_of_eq rfl)
    (fun x => SPComp.pure (π.nextClass (ζ := Val z) x))
    (fun x => by rcases x with ⟨_, _, _ | _⟩ <;> rfl)
  have k1 := sizedTimeAdm_first (c := σ) hn hσ
  have k2 := sizedTimeAdm_ofBody (O := Or) (a := .prod (.prod z e) σ) (b := .prod (.prod σ e) z)
    ⟨⟨hz, he⟩, hσ⟩ ⟨⟨hσ, he⟩, hz⟩
    (.pair (.pair (.snd (.var .here)) (.snd (.fst (.var .here)))) (.fst (.fst (.var .here)))) 0
    (fun _ => le_of_eq rfl) (fun x => SPComp.pure ((x.2, x.1.2), x.1.1)) (fun _ => rfl)
  have k3 := sizedTimeAdm_first (c := z) hst hz
  have k4 := sizedTimeAdm_ofBody (O := Or) (a := .prod (.prod σ (.sum eG o)) z)
    (b := .prod (dstateTy z σ eG o π.fuel) (.sum eG o)) ⟨⟨hσ, hg, ho⟩, hz⟩ ⟨hD, hg, ho⟩
    (.pair (.pair (.snd (.var .here)) (.pair (.fst (.fst (.var .here)))
      (.inr (.pair (.snd (.fst (.var .here))) (.lit (.fin π.fuel) (Fin.last π.fuel))))))
      (.snd (.fst (.var .here)))) 0
    (fun _ => le_of_eq rfl)
    (fun x => SPComp.pure ((x.2, x.1.1, Sum.inr (x.1.2, Fin.last π.fuel)), x.1.2))
    (fun _ => rfl)
  have g1 := sizedTimeAdm_ofBody (O := Or)
    (a := .prod z (.prod σ (.prod (.sum eG o) (.fin π.fuel))))
    (b := .prod (dstateTy z σ eG o π.fuel) (.sum eG o)) ⟨hz, hσ, ⟨hg, ho⟩, trivial⟩ ⟨hD, hg, ho⟩
    (.pair (.pair (.fst (.var .here))
      (.pair (.fst (.snd (.var .here))) (.inr (.snd (.snd (.var .here))))))
      (.fst (.snd (.snd (.var .here))))) 0
    (fun _ => le_of_eq rfl) (fun x => SPComp.pure ((x.1, x.2.1, Sum.inr x.2.2), x.2.2.1))
    (fun _ => rfl)
  have b1 := sizedTimeAdm_branch c1
    (sizedTimeAdm_bind (sizedTimeAdm_bind (sizedTimeAdm_bind k1 k2) k3) k4) g1
  have c2 := sizedTimeAdm_ofBody (O := Or) (a := .prod (dstateTy z σ eG o π.fuel) (.sum eG o))
    (b := .sum (.prod (dstateTy z σ eG o π.fuel) eG) (dstateTy z σ eG o π.fuel)) ⟨hD, hg, ho⟩
    ⟨⟨hD, hg⟩, hD⟩
    (.case (.snd (.var .here)) (.inl (.pair (.fst (.var (.there .here))) (.var .here)))
      (.inr (.fst (.var (.there .here))))) 1
    (fun v => by rcases v with ⟨_, _ | _⟩ <;> exact le_of_eq rfl)
    (fun x => SPComp.pure (MultiHybrid.idleClass (D := Val (dstateTy z σ eG o π.fuel)) x))
    (fun x => by rcases x with ⟨_, _ | _⟩ <;> rfl)
  have f2 := sizedTimeAdm_pure Or (a := .prod (dstateTy z σ eG o π.fuel) eG) ⟨hD, hg⟩
  have d0 := sizedTimeAdm_ofBody (O := Or) (a := dstateTy z σ eG o π.fuel)
    (b := .prod .unit (dstateTy z σ eG o π.fuel)) hD ⟨trivial, hD⟩
    (.pair (.lit .unit ()) (.var .here)) 0 (fun _ => le_of_eq rfl)
    (fun x => SPComp.pure ((), x)) (fun _ => rfl)
  have d1 := sizedTimeAdm_first (c := dstateTy z σ eG o π.fuel)
    (sizedTimeAdm_const (O := Or) (a := .unit) trivial hg hm) hD
  have d2 := sizedTimeAdm_ofBody (O := Or) (a := .prod eG (dstateTy z σ eG o π.fuel))
    (b := .prod (dstateTy z σ eG o π.fuel) eG) ⟨hg, hD⟩ ⟨hD, hg⟩
    (.pair (.snd (.var .here)) (.fst (.var .here))) 0 (fun _ => le_of_eq rfl)
    (fun x => SPComp.pure (x.2, x.1)) (fun _ => rfl)
  have b2 := sizedTimeAdm_branch c2 f2 (sizedTimeAdm_bind (sizedTimeAdm_bind d0 d1) d2)
  have h := (sizedTimeAdm_bind b1 b2).mono (m := t + a + k + 60)
    (s' := s + sa + m.size + 300 + Nat.size π.fuel) (by omega)
    (by simp only [Tm.size, FTy.bits]; omega)
  refine cast (congrArg _ (funext fun x => ?_)) h
  clear h b1 b2 c1 c2 k1 k2 k3 k4 g1 f2 d0 d1 d2
  rcases x with ⟨zz, ss, _ | ⟨d, i⟩⟩
  · simp only [bind, Val, MultiHybrid.nextClass, SPComp.bind_assoc, SPComp.pure_bind,
      MultiHybrid.rnextD]
    dsimp only [Sum.elim]
    simp only [SPComp.bind_assoc, SPComp.pure_bind]
    congr 1; funext y; congr 1; funext r
    rcases r with ⟨s', g | o'⟩ <;> rfl
  · simp only [bind, Val, MultiHybrid.nextClass, MultiHybrid.rnextD, SPComp.pure_bind]
    dsimp only [Sum.elim]
    simp only [SPComp.pure_bind]
    rcases d with g | o' <;> (simp only [MultiHybrid.idleClass, MultiHybrid.evOf]; rfl)

/-- The `resume` stage of the reduced observation: `resume` on the hybrid state and the answer,
with the state of the environment and the decremented counter carried along. -/
theorem sizedTimeAdm_resumeStage {a sa n : ℕ}
    {res : Val (.prod σ oG) → SPComp (Val (.prod σ (.sum eG o)))}
    (hres : SizedTimeAdm Or a sa res) (hz : z.FO) :
    SizedTimeAdm (a := .prod (.prod z (.prod σ oG)) (.fin n)) (b := dstateTy z σ eG o n) Or
      (a + 10) (sa + 80)
      fun x => SPComp.bind (res x.1.2) fun r =>
        SPComp.pure ((x.1.1, r.1, Sum.inr (r.2, x.2)) : Val (dstateTy z σ eG o n)) := by
  have hσ : σ.FO := hres.1.1
  have hgo : oG.FO := hres.1.2
  have hg : eG.FO := hres.2.1.2.1
  have ho : o.FO := hres.2.1.2.2
  have r0 := sizedTimeAdm_ofBody (O := Or) (a := .prod (.prod z (.prod σ oG)) (.fin n))
    (b := .prod (.prod σ oG) (.prod z (.fin n))) ⟨⟨hz, hσ, hgo⟩, trivial⟩
    ⟨⟨hσ, hgo⟩, hz, trivial⟩
    (.pair (.pair (.fst (.snd (.fst (.var .here)))) (.snd (.snd (.fst (.var .here)))))
      (.pair (.fst (.fst (.var .here))) (.snd (.var .here)))) 0
    (fun _ => le_of_eq rfl) (fun x => SPComp.pure ((x.1.2.1, x.1.2.2), (x.1.1, x.2)))
    (fun _ => rfl)
  have r1 := sizedTimeAdm_first (c := .prod z (.fin n)) hres ⟨hz, trivial⟩
  have r2 := sizedTimeAdm_ofBody (O := Or)
    (a := .prod (.prod σ (.sum eG o)) (.prod z (.fin n))) (b := dstateTy z σ eG o n)
    ⟨⟨hσ, hg, ho⟩, hz, trivial⟩ (dstateTy_fo hz hσ hg ho n)
    (.pair (.fst (.snd (.var .here))) (.pair (.fst (.fst (.var .here)))
      (.inr (.pair (.snd (.fst (.var .here))) (.snd (.snd (.var .here))))))) 0
    (fun _ => le_of_eq rfl)
    (fun x => SPComp.pure ((x.2.1, x.1.1, Sum.inr (x.1.2, x.2.2)) : Val (dstateTy z σ eG o n)))
    (fun _ => rfl)
  have h := (sizedTimeAdm_bind (sizedTimeAdm_bind r0 r1) r2).mono (m := a + 10) (s' := sa + 80)
    (by omega) (by simp only [Tm.size]; omega)
  refine cast (congrArg _ (funext fun x => ?_)) h
  rcases x with ⟨⟨zz, ss, oo⟩, i⟩
  simp only [bind, Val, SPComp.pure_bind]
  exact (SPComp.bind_assoc _ _ _).trans (congrArg _ (funext fun _ => SPComp.pure_bind _ _))

/-- The `finish` stage of the reduced observation: `finish` on the hybrid state and the answer,
with the state of the environment carried along. -/
theorem sizedTimeAdm_finishStage {a sa : ℕ} {fin : Val (.prod σ oG) → SPComp (Val (.prod σ o))}
    (hfin : SizedTimeAdm Or a sa fin) (hz : z.FO) :
    SizedTimeAdm (a := .prod z (.prod σ oG)) (b := .prod z (.prod σ o)) Or (a + 10) (sa + 40)
      fun x => SPComp.bind (fin x.2) fun r =>
        SPComp.pure ((x.1, r) : Val (.prod z (.prod σ o))) := by
  have hσ : σ.FO := hfin.1.1
  have hgo : oG.FO := hfin.1.2
  have ho : o.FO := hfin.2.1.2
  have f0 := sizedTimeAdm_ofBody (O := Or) (a := .prod z (.prod σ oG))
    (b := .prod (.prod σ oG) z) ⟨hz, hσ, hgo⟩ ⟨⟨hσ, hgo⟩, hz⟩
    (.pair (.snd (.var .here)) (.fst (.var .here))) 0
    (fun _ => le_of_eq rfl) (fun x => SPComp.pure (x.2, x.1)) (fun _ => rfl)
  have f1 := sizedTimeAdm_first (c := z) hfin hz
  have f2 := sizedTimeAdm_ofBody (O := Or) (a := .prod (.prod σ o) z)
    (b := .prod z (.prod σ o)) ⟨⟨hσ, ho⟩, hz⟩ ⟨hz, hσ, ho⟩
    (.pair (.snd (.var .here)) (.fst (.var .here))) 0
    (fun _ => le_of_eq rfl) (fun x => SPComp.pure (x.2, x.1)) (fun _ => rfl)
  have h := (sizedTimeAdm_bind (sizedTimeAdm_bind f0 f1) f2).mono (m := a + 10) (s' := sa + 40)
    (by omega) (by simp only [Tm.size]; omega)
  refine cast (congrArg _ (funext fun x => ?_)) h
  rcases x with ⟨zz, ss, oo⟩
  simp only [bind, Val, SPComp.pure_bind]
  exact (SPComp.bind_assoc _ _ _).trans (congrArg _ (funext fun _ => SPComp.pure_bind _ _))

/-- The observation stage of the reduced observation: the observation of the outer output by
the environment, which starts a new outer round. -/
theorem sizedTimeAdm_obsStage {t s n : ℕ} {ob : Val (.prod z o) → SPComp (Val z)}
    (hob : SizedTimeAdm Or t s ob) (hσ : σ.FO) (hg : eG.FO) :
    SizedTimeAdm (a := .prod z (.prod σ o)) (b := dstateTy z σ eG o n) Or (t + 10) (s + 80)
      fun x => SPComp.bind (ob (x.1, x.2.2)) fun z' =>
        SPComp.pure ((z', x.2.1, Sum.inl ()) : Val (dstateTy z σ eG o n)) := by
  have hz : z.FO := hob.2.1
  have ho : o.FO := hob.1.2
  have o0 := sizedTimeAdm_ofBody (O := Or) (a := .prod z (.prod σ o))
    (b := .prod (.prod z o) σ) ⟨hz, hσ, ho⟩ ⟨⟨hz, ho⟩, hσ⟩
    (.pair (.pair (.fst (.var .here)) (.snd (.snd (.var .here)))) (.fst (.snd (.var .here)))) 0
    (fun _ => le_of_eq rfl) (fun x => SPComp.pure ((x.1, x.2.2), x.2.1)) (fun _ => rfl)
  have o1 := sizedTimeAdm_first (c := σ) hob hσ
  have o2 := sizedTimeAdm_ofBody (O := Or) (a := .prod z σ) (b := dstateTy z σ eG o n)
    ⟨hz, hσ⟩ (dstateTy_fo hz hσ hg ho n)
    (.pair (.fst (.var .here)) (.pair (.snd (.var .here)) (.inl (.lit .unit ())))) 0
    (fun _ => le_of_eq rfl)
    (fun x => SPComp.pure ((x.1, x.2, Sum.inl ()) : Val (dstateTy z σ eG o n))) (fun _ => rfl)
  have h := (sizedTimeAdm_bind (sizedTimeAdm_bind o0 o1) o2).mono (m := t + 10) (s' := s + 80)
    (by omega) (by simp only [Tm.size, FTy.bits]; omega)
  refine cast (congrArg _ (funext fun x => ?_)) h
  simp only [bind, Val, SPComp.bind_assoc, SPComp.pure_bind]

/-- The pending outer output with the decremented counter, as a reduced state. -/
theorem sizedTimeAdm_outStage (hz : z.FO) (hσ : σ.FO) (hg : eG.FO) (ho : o.FO) (n : ℕ) :
    SizedTimeAdm (a := .prod (.prod z (.prod σ o)) (.fin n)) (b := dstateTy z σ eG o n) Or 1 20
      fun x => SPComp.pure ((x.1.1, x.1.2.1, Sum.inr (Sum.inr x.1.2.2, x.2)) :
        Val (dstateTy z σ eG o n)) :=
  (sizedTimeAdm_ofBody (O := Or) (a := .prod (.prod z (.prod σ o)) (.fin n))
    (b := dstateTy z σ eG o n) ⟨⟨hz, hσ, ho⟩, trivial⟩ (dstateTy_fo hz hσ hg ho n)
    (.pair (.fst (.fst (.var .here))) (.pair (.fst (.snd (.fst (.var .here))))
      (.inr (.pair (.inr (.snd (.snd (.fst (.var .here))))) (.snd (.var .here)))))) 0
    (fun _ => le_of_eq rfl) _ (fun _ => rfl)).mono le_rfl (by simp only [Tm.size]; omega)

/-- The classification `MultiHybrid.obsSplit` is realized by a case analysis. -/
theorem sizedTimeAdm_obsSplit (π : MultiHybrid (Val σ) (Val e) (Val o) (Val eG) (Val oG))
    (hz : z.FO) (hσ : σ.FO) (hg : eG.FO) (ho : o.FO) (hgo : oG.FO) :
    SizedTimeAdm (a := .prod (dstateTy z σ eG o π.fuel) oG)
      (b := .sum (dstateTy z σ eG o π.fuel) (.sum (.prod (.prod z (.prod σ oG)) (.fin π.fuel))
        (.prod (.prod z (.prod σ o)) (.fin π.fuel)))) Or 3 60
      fun x => SPComp.pure (π.obsSplit (ζ := Val z) x) :=
  (sizedTimeAdm_ofBody (O := Or) (a := .prod (dstateTy z σ eG o π.fuel) oG)
    (b := .sum (dstateTy z σ eG o π.fuel) (.sum (.prod (.prod z (.prod σ oG)) (.fin π.fuel))
      (.prod (.prod z (.prod σ o)) (.fin π.fuel)))) ⟨dstateTy_fo hz hσ hg ho π.fuel, hgo⟩
    ⟨dstateTy_fo hz hσ hg ho π.fuel, ⟨⟨hz, hσ, hgo⟩, trivial⟩, ⟨hz, hσ, ho⟩, trivial⟩
    (.case (.snd (.snd (.fst (.var .here))))
      (.inl (.fst (.var (.there .here))))
      (.inr (.case (.fst (.var .here))
        (.inl (.pair (.pair (.fst (.fst (.var (.there (.there .here)))))
            (.pair (.fst (.snd (.fst (.var (.there (.there .here))))))
              (.snd (.var (.there (.there .here))))))
          (.snd (.var (.there .here)))))
        (.inr (.pair (.pair (.fst (.fst (.var (.there (.there .here)))))
            (.pair (.fst (.snd (.fst (.var (.there (.there .here)))))) (.var .here)))
          (.snd (.var (.there .here)))))))) 2
    (fun v => by
      rcases v with ⟨⟨_, _, _ | ⟨_ | _, _⟩⟩, _⟩
      exacts [Nat.le_succ_of_le (le_of_eq rfl), le_of_eq rfl, le_of_eq rfl])
    _ (fun x => by rcases x with ⟨⟨_, _, _ | ⟨_ | _, _⟩⟩, _⟩ <;> rfl)).mono le_rfl
    (by simp only [Tm.size]; omega)

/-- The processing of a subroutine answer by the reduced environment is realized at an additive
constant over the observation of the environment, `resume` and `finish`, with the test and the
decrement of the counter at the length of the number of calls. -/
theorem sizedTimeAdm_robsD {t s a sa : ℕ}
    (π : MultiHybrid (Val σ) (Val e) (Val o) (Val eG) (Val oG)) {Z : Strat (Val z) (Val e) (Val o)}
    (hob : SizedTimeAdm (a := .prod z o) (b := z) Or t s fun p => Z.obs p.1 p.2)
    (hres : SizedTimeAdm (a := .prod σ oG) (b := .prod σ (.sum eG o)) Or a sa
      fun p => π.resume p.1 p.2)
    (hfin : SizedTimeAdm (a := .prod σ oG) (b := .prod σ o) Or a sa
      fun p => π.finish p.1 p.2) :
    SizedTimeAdm (a := .prod (dstateTy z σ eG o π.fuel) oG) (b := dstateTy z σ eG o π.fuel) Or
      (t + a + 2 * Nat.size (π.fuel + 1) + 100) (s + 2 * sa + 8 * Nat.size π.fuel + 700)
      fun p => π.robsD (ζ := Val z) Z p.1 p.2 := by
  have hz : z.FO := hob.2.1
  have ho : o.FO := hob.1.2
  have hσ : σ.FO := hres.1.1
  have hgo : oG.FO := hres.1.2
  have hg : eG.FO := hres.2.1.2.1
  have hD := dstateTy_fo hz hσ hg ho π.fuel
  have hFn : (Ty.prod z (.prod σ oG)).FO := ⟨hz, hσ, hgo⟩
  have hOb : (Ty.prod z (.prod σ o)).FO := ⟨hz, hσ, ho⟩
  have iO := sizedTimeAdm_inl Or hOb hD
  have iD := sizedTimeAdm_inr Or hOb hD
  have gP := sizedTimeAdm_branch (sizedTimeAdm_finZeroTest (O := Or) hFn π.fuel)
    (sizedTimeAdm_bind (sizedTimeAdm_finishStage hfin hz) iO)
    (sizedTimeAdm_bind (sizedTimeAdm_resumeStage hres hz) iD)
  have oP := sizedTimeAdm_branch (sizedTimeAdm_finZeroTest (O := Or) hOb π.fuel) iO
    (sizedTimeAdm_bind (sizedTimeAdm_outStage hz hσ hg ho π.fuel) iD)
  have top1 := sizedTimeAdm_branch (sizedTimeAdm_obsSplit π hz hσ hg ho hgo) iD
    (sizedTimeAdm_branch (κ := id) (sizedTimeAdm_pure Or
      (a := .sum (.prod (.prod z (.prod σ oG)) (.fin π.fuel)) (.prod (.prod z (.prod σ o))
        (.fin π.fuel))) ⟨⟨hFn, trivial⟩, hOb, trivial⟩) gP oP)
  have last := sizedTimeAdm_branch (κ := id) (sizedTimeAdm_pure Or
    (a := .sum (.prod z (.prod σ o)) (dstateTy z σ eG o π.fuel)) ⟨hOb, hD⟩)
    (sizedTimeAdm_obsStage (n := π.fuel) hob hσ hg) (sizedTimeAdm_pure Or hD)
  have top := (sizedTimeAdm_bind top1 last).mono
    (m := t + a + 2 * Nat.size (π.fuel + 1) + 100) (s' := s + 2 * sa + 8 * Nat.size π.fuel + 700)
    (by omega) (by omega)
  refine cast (congrArg _ (funext fun p => ?_)) top
  clear top last top1 oP gP iO iD
  rcases p with ⟨⟨zz, ss, _ | ⟨_ | _, i⟩⟩, oo⟩
  all_goals simp only [bind, Val, MultiHybrid.obsSplit, MultiHybrid.robsD, finZeroTest,
    SPComp.bind_assoc, SPComp.pure_bind, Sum.elim, id]
  · rfl
  all_goals split_ifs <;> simp only [SPComp.bind_assoc, SPComp.pure_bind] <;> rfl

end Sized

/-! ## The reduction of a multi-call simulator of the class -/

section Reduction

variable {Or : CTree.Oracle} {z σ e o eG oG : Ty}

/-- **The class of environments is closed under multi-call simulators of the class**: the
reduced environment `MultiHybrid.reduceEnvD` of an environment realized at `(t, s, q)` is
realized at time `t + 2a + 800 (|fuel + 1| + 1)`, size `s + 2sa + 800 (|fuel| + 1)` and
`q (a + 1)` activations, where `|n|` is the length of `n` (`Nat.size`). -/
theorem MultiHybridSized.reduceEnvD_sized {a sa t s q : ℕ}
    {π : MultiHybrid (Val σ) (Val e) (Val o) (Val eG) (Val oG)}
    (h : MultiHybridSized Or σ e o eG oG a sa π) {idle : Val eG}
    (hidle : ∃ (m : Tm [] eG) (c : ℕ), m.EvalsTo c idle ∧ c ≤ a ∧ m.size ≤ sa)
    {Z : Env (Strat (Val z) (Val e) (Val o)) (Val z)} (hZ : EnvSized Or z e o t s q Z) :
    EnvSized Or (dstateTy z σ eG o π.fuel) eG oG (t + 2 * a + 800 * (Nat.size (π.fuel + 1) + 1))
      (s + 2 * sa + 800 * (Nat.size π.fuel + 1)) (q * (a + 1)) (π.reduceEnvD idle Z) where
  next := by
    obtain ⟨m, k, hm, hk, hms⟩ := hidle
    exact (sizedTimeAdm_rnextD π idle hm hZ.next h.start).mono (by omega) (by omega)
  obs := by
    exact (sizedTimeAdm_robsD π hZ.obs h.resume h.finish).mono (by omega) (by omega)
  dist := by
    have hz : z.FO := hZ.dist.1
    have h1 := sizedTimeAdm_ofBody (O := Or) (a := dstateTy z σ eG o π.fuel) (b := z)
      (dstateTy_fo hz h.fo h.start.2.1.2.1 h.start.2.1.2.2 π.fuel) hz
      (.fst (.var .here)) 0 (fun _ => le_of_eq rfl) (fun x => SPComp.pure x.1) (fun _ => rfl)
    exact (sizedTimeAdm_precomp h1 hZ.dist).mono (by omega) (by simp only [Tm.size]; omega)
  rounds_le := Nat.mul_le_mul hZ.rounds_le
    (by have := h.fuel_le; simp only [MultiHybrid.calls]; omega)
  heap_eq := hZ.heap_eq
  init := by
    obtain ⟨m₁, c₁, h₁, hc₁, hs₁⟩ := hZ.init
    obtain ⟨m₂, c₂, h₂, hc₂, hs₂⟩ := h.init
    refine ⟨.pair m₁ (.pair m₂ (.inl (.lit .unit ()))), c₁ + (c₂ + 0), ?_, by omega,
      by simp only [Tm.size, FTy.bits]; omega⟩
    exact Reflect.CEq.pair h₁ (Reflect.CEq.pair h₂ (ceq_inl (Reflect.CEq.lit .unit () Env.nil)))

/-- A multi-call simulator of the class, with a D-realized idle event, as a sized environment
reduction. The admissible systems answer the idle event with a fixed output and keep their
state (`MultiHybrid.IdleAt`). -/
noncomputable def MultiHybridSized.sizedEnvReduction {a sa : ℕ}
    {π : MultiHybrid (Val σ) (Val e) (Val o) (Val eG) (Val oG)}
    (h : MultiHybridSized Or σ e o eG oG a sa π) (idle : Val eG)
    (hidle : ∃ (m : Tm [] eG) (c : ℕ), m.EvalsTo c idle ∧ c ≤ a ∧ m.size ≤ sa) :
    SizedEnvReduction Or eG oG e o where
  St τ := Val σ × τ
  map X := π.withSub X
  ctx z := dstateTy z σ eG o π.fuel
  pull Z := π.reduceEnvD idle Z
  Adm X := ∃ oX, MultiHybrid.IdleAt X idle oX
  adv_map hX hY Z := by
    obtain ⟨oX, hX⟩ := hX
    obtain ⟨oY, hY⟩ := hY
    exact π.adv_withSub_reduceEnvD idle oX oY _ _ hX hY Z
  time t := t + 2 * a + 800 * (Nat.size (π.fuel + 1) + 1)
  size s := s + 2 * sa + 800 * (Nat.size π.fuel + 1)
  rounds q := q * (a + 1)
  sized hZ := h.reduceEnvD_sized hidle hZ

variable (Or) in
/-- **E1: the environment reduction of a multi-call simulator of the class keeps the class of
environments**, with at most `a + 1` inner activations per outer one, time and size twice those
of the simulator plus a constant multiple of the length of the number of calls, and the
advantage preserved on systems that answer the idle event without a change of state (Canetti
2020, the UC theorem with a simulator that calls the functionality several times per
activation; Hofheinz, Unruh and Müller-Quade 2013 for the run-time accounting). -/
theorem multiHybridSized_exists_sizedEnvReduction (σ e o eG oG : Ty) :
    ∃ c : ℕ, ∀ (a sa : ℕ) (π : MultiHybrid (Val σ) (Val e) (Val o) (Val eG) (Val oG)),
      MultiHybridSized Or σ e o eG oG a sa π → ∀ idle : Val eG,
        (∃ (m : Tm [] eG) (c : ℕ), m.EvalsTo c idle ∧ c ≤ a ∧ m.size ≤ sa) →
        ∃ F : SizedEnvReduction Or eG oG e o,
          (∀ {τ υ : Type} (X : Sys τ (Val eG) (Val oG)) (Y : Sys υ (Val eG) (Val oG))
            (oX oY : Val oG), MultiHybrid.IdleAt X idle oX → MultiHybrid.IdleAt Y idle oY →
            ∀ {z : Ty} (Z : Env (Strat (Val z) (Val e) (Val o)) (Val z)),
              adv (π.withSub X) (π.withSub Y) Z = adv X Y (F.pull Z)) ∧
          ∀ t, F.time t ≤ t + 2 * a + c * (Nat.size (π.fuel + 1) + 1) ∧
            F.size t ≤ t + 2 * sa + c * (Nat.size π.fuel + 1) ∧ F.rounds t ≤ t * (a + 1) :=
  ⟨800, fun _ _ π h idle hidle => ⟨h.sizedEnvReduction idle hidle,
    fun X Y oX oY hX hY _ Z => π.adv_withSub_reduceEnvD idle oX oY X Y hX hY Z,
    fun _ => ⟨le_rfl, le_rfl, le_rfl⟩⟩⟩

variable (Or) in
/-- **Concrete realization behind a multi-call simulator bounded in D**: `R` realizes `S`
running with `I` with bound `bound`, and `S` is realized at time `a` and size `sa`. -/
def RealizesSimMultiD {τ υ : Type} (R : Sys τ (Val e) (Val o))
    (I : Sys υ (Val eG) (Val oG)) (S : MultiHybrid (Val σ) (Val e) (Val o) (Val eG) (Val oG))
    (bound : (ζ : Type) → Env (Strat ζ (Val e) (Val o)) ζ → ℝ≥0∞) (a sa : ℕ) : Prop :=
  Realizes R (S.withSub I) bound ∧ MultiHybridSized Or σ e o eG oG a sa S

end Reduction

end CatCrypt.Crypto.UCTransparent
