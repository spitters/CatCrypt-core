/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Choreography.Concurrent.ChoreoReal

/-!
# The concurrent choreography against the real choreography

The concurrent choreography `choreoConcSysWith` with messages in flight and adversarial
delivery, related to the real choreography `choreoRealSysOf` of one-step communication on the
erasure of its residuals (Acay et al., Lemma "async-to-original", §VII).

The erasure `trS t E θ` maps a residual `t`, the parties holding the environments `E`, to an
ideal statement. The overlay `θ` records the variables bound by the statements passed so far,
each entry with its member set: a binding leaves its variable free in its scope for its members
(its binder, or the sender and the receiver of a communication), as the real choreography binds
it by substitution, and a message `v` of `x` in flight gives `x` the value `v` in its scope for
its receiver, as the real choreography has substituted it. A read by a party that is not a
member of the entry is closed under its own environment, so that different parties may hold
different values of a variable. The overlay applies also to the environments saved by blocks;
at the top level it is empty.

Malicious parties (`mal`) do not step in the concurrent choreography, so the values they hold
differ from those the real choreography substitutes into their expressions; erasures are
compared up to the expressions of malicious parties (`IStmt.malErase`), with which a real step
commutes. A step of an honest party in the concurrent choreography is internal (the reception
of a message or of a selection, `RStmt.recvNext`), which leaves the erasure unchanged; the
reception of a value a malicious sender injected (`RStmt.injFrom`), a real step of the erasure
that takes the value from the queue of adversarial values; or a real step of the erasure,
whose outputs are those of the concurrent step together with the observations of the messages
it sends (`dropObs`).

## Main definitions

* `Ovl`, `Env.ovl`, `ovSet`, `memOne`, `memPair`: overlays of environments with member sets.
* `trS`, `trCS`: the erasure.
* `malExpr`, `IStmt.malErase`: the expressions of malicious parties replaced by a literal.
* `RStmt.recvNext`: the next step of a party is a reception of a message or a selection.
* `AsyncStepOK`: the conditions of the step lemma along the path of the step of a party.
* `CStmt.NoFreeOut`: the reads of a choreography are by the members of the innermost binding.
* `dropObs`: the outputs without the observations of messages, except those that the concurrent
  choreography outputs at the send (values to malicious parties, reads by corrupt receivers).
* `selOuts`: the observations of selections among the outputs.
* `AsyncSt`, `asyncSim`: the simulator, with a pending step after a forwarded adversarial value
  and the selections of its copy to corrupt targets after a forwarded step. Its copy takes
  each input (`concStep` on `.ev (.inl (h, v))`), so it reads the honest inputs; the opaque
  variant is `asyncSimP` (`SecureSynthesis/ChoreoRealOpaque.lean`).

## Main results

* `trS_deliverTo`: a delivery leaves the erasure unchanged.
* `IStmt.rstepWith_malErase`: a real step commutes with `IStmt.malErase`.
* `trC_eq_trCS`: the erasure of the real choreography is that of `trCS`.
* `conc_step_tr`: the step lemma for an honest party, through S-Delay and blocks, when the
  adversary supplies no value.
* `conc_realizes_real_of_inv`: the concurrent choreography with malicious parties realizes the
  simulator `asyncSim` over the real choreography with the same malicious parties at
  distance `0`, under an invariant that gives `AsyncStepOK` for every honest party. This is a
  realization behind a simulator that reads the honest inputs; the realization behind the
  opaque `asyncSimP`, as a core `RealizesSim`, is `conc_realizesSim_realP`
  (`SecureSynthesis/CoreSimulator.lean`).

## Target

An invariant of the concurrent choreography from a static condition on the source
choreography, which discharges `conc_realizes_real_of_inv`, and the opacity of a simulator
whose copy holds only what the adversary sees.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.SecureSynthesis

open CatCrypt.Core
open CatCrypt.Crypto.UCTransparent (Sys MultiHybrid)

variable {LL : LocalLang} {H K C : Type}

/-! ### Overlays -/

/-- An overlay of environments with member sets: a variable mapped to `some (o, M)` has the value
`o` in the environment of each party of `M` (`o = none`: no value) and keeps its value in the
environments of the other parties; a variable mapped to `none` keeps its value. -/
abbrev Ovl (LL : LocalLang) (H K : Type) : Type :=
  Var → Option (Option LL.Val × (Party H K → Bool))

/-- The environment `ρ` of the party `r` under the overlay `θ`. -/
def Env.ovl (ρ : Env LL) (θ : Ovl LL H K) (r : Party H K) : Env LL := fun y =>
  match θ y with
  | some (o, M) => if M r = true then o else ρ y
  | none => ρ y

/-- The overlay `θ` with `x` mapped to the value `o` for the members `M`. -/
def ovSet (θ : Ovl LL H K) (x : Var) (o : Option LL.Val) (M : Party H K → Bool) : Ovl LL H K :=
  Function.update θ x (some (o, M))

/-- The member set of the party `p` alone. -/
def memOne [DecidableEq H] [DecidableEq K] (p : Party H K) : Party H K → Bool :=
  fun z => decide (z = p)

/-- The member set of the parties `p` and `q`. -/
def memPair [DecidableEq H] [DecidableEq K] (p q : Party H K) : Party H K → Bool :=
  fun z => decide (z = p) || decide (z = q)

/-- The overlay `ovSet θ x o M` maps `x` to the value `o` for the members `M`. -/
theorem ovSet_self (θ : Ovl LL H K) (x : Var) (o : Option LL.Val) (M : Party H K → Bool) :
    ovSet θ x o M x = some (o, M) := by
  simp [ovSet]

/-- The overlay `ovSet θ x o M` agrees with `θ` at every variable other than `x`. -/
theorem ovSet_of_ne {θ : Ovl LL H K} {x z : Var} (h : z ≠ x) (o : Option LL.Val)
    (M : Party H K → Bool) : ovSet θ x o M z = θ z := by
  simp [ovSet, Function.update_of_ne h]

/-- An environment under the empty overlay is the environment itself. -/
theorem Env.ovl_empty (ρ : Env LL) (r : Party H K) : ρ.ovl (fun _ => none) r = ρ := by
  funext z
  simp [Env.ovl]

/-- A party that is a member of no entry of the overlay sees its own environment. -/
theorem Env.ovl_eq_self {ρ : Env LL} {θ : Ovl LL H K} {r : Party H K}
    (h : ∀ y o M, θ y = some (o, M) → M r = false) : ρ.ovl θ r = ρ := by
  funext y
  cases hy : θ y with
  | none => simp [Env.ovl, hy]
  | some e => simp [Env.ovl, hy, h y e.1 e.2 hy]

/-- Setting `x` in an overlay does not change the value of another variable under the overlay. -/
theorem Env.ovl_ovSet_of_ne {ρ : Env LL} {θ : Ovl LL H K} {x y : Var} (h : y ≠ x)
    (o : Option LL.Val) (M : Party H K → Bool) (r : Party H K) :
    ρ.ovl (ovSet θ x o M) r y = ρ.ovl θ r y := by
  simp [Env.ovl, ovSet_of_ne h]

/-- A party that is a member of the entry set for `x` reads the value of that entry. -/
theorem Env.ovl_ovSet_mem {ρ : Env LL} {θ : Ovl LL H K} {x : Var} {M : Party H K → Bool}
    {r : Party H K} (h : M r = true) (o : Option LL.Val) : ρ.ovl (ovSet θ x o M) r x = o := by
  simp [Env.ovl, ovSet_self, h]

/-- A party that is not a member of the entry set for `x` reads `x` from its own environment. -/
theorem Env.ovl_ovSet_not_mem {ρ : Env LL} {θ : Ovl LL H K} {x : Var} {M : Party H K → Bool}
    {r : Party H K} (h : M r = false) (o : Option LL.Val) :
    ρ.ovl (ovSet θ x o M) r x = ρ x := by
  simp [Env.ovl, ovSet_self, h]

mutual
/-- Closing an expression under an environment depends only on the variables it reads. -/
theorem Expr.substEnv_congr {ρ ρ' : Env LL} :
    (e : Expr LL) → (∀ y ∈ e.vars, ρ y = ρ' y) → e.substEnv ρ = e.substEnv ρ'
  | .var y, h => by simp [Expr.substEnv, h y (by simp [Expr.vars])]
  | .lit _, _ => rfl
  | .op _ args, h => by
    simp only [Expr.substEnv]
    rw [Expr.substEnvList_congr args (by simpa [Expr.vars] using h)]

/-- `Expr.substEnv_congr` for lists of expressions. -/
theorem Expr.substEnvList_congr {ρ ρ' : Env LL} :
    (es : List (Expr LL)) → (∀ y ∈ Expr.varsList es, ρ y = ρ' y) →
      Expr.substEnvList ρ es = Expr.substEnvList ρ' es
  | [], _ => rfl
  | e :: es, h => by
    simp only [Expr.substEnvList]
    rw [Expr.substEnv_congr e (fun y hy => h y (by simp [Expr.varsList, hy])),
      Expr.substEnvList_congr es (fun y hy => h y (by simp [Expr.varsList, hy]))]
end

/-! ### The erasure -/

section Erasure

variable [DecidableEq H] [DecidableEq K]

/-- The erasure of a choreography that has not started, the parties holding the environments
`E`, under the overlay `θ`. -/
def trCS : CStmt LL H K C → (Party H K → Env LL) → Ovl LL H K → IStmt LL H K
  | .skip, _, _ => .skip
  | .letAt p x _ e s, E, θ =>
      .letAt p x (e.substEnv ((E p).ovl θ p)) (trCS s E (ovSet θ x none (memOne p)))
  | .comm x _ p q _ s, E, θ =>
      .comm p q x ((Expr.var x).substEnv ((E p).ovl θ p))
        (trCS s E (ovSet θ x none (memPair p q)))
  | .input x _ h s, E, θ => .input h x (trCS s E (ovSet θ x none (memOne (.host h))))
  | .output x h s, E, θ =>
      .output h ((Expr.var x).substEnv ((E (.host h)).ovl θ (.host h))) (trCS s E θ)
  | .relabel p x _ k y s, E, θ =>
      .relabel p x k false ((Expr.var y).substEnv ((E p).ovl θ p))
        (trCS s E (ovSet θ x none (memOne p)))
  | .ite p x s₁ s₂ s, E, θ =>
      .ite p ((Expr.var x).substEnv ((E p).ovl θ p)) (trCS s₁ E θ) (trCS s₂ E θ) (trCS s E θ)

/-- The erasure of a residual of the concurrent choreography, the parties holding the
environments `E`, under the overlay `θ`: each expression is closed under the environment of
its party with the overlay; a binding leaves its variable free for its members (its binder, or
the sender and the receiver of a communication) in its scope; a message `v` of `x` in flight
gives `x` the value `v` for its receiver in its scope; and a block of branch `body` is its
branch followed by its continuation, each party resuming after the branch in the environment
it saved on entering it. -/
def trS : RStmt LL H K C → (Party H K → Env LL) → Ovl LL H K → IStmt LL H K
  | .skip, _, _ => .skip
  | .letAt p x _ e s, E, θ =>
      .letAt p x (e.substEnv ((E p).ovl θ p)) (trS s E (ovSet θ x none (memOne p)))
  | .comm x _ p q _ s, E, θ =>
      .comm p q x ((Expr.var x).substEnv ((E p).ovl θ p))
        (trS s E (ovSet θ x none (memPair p q)))
  | .sent x _ _ q _ v _ s, E, θ => trS s E (ovSet θ x (some v) (memOne q))
  | .input x _ h s, E, θ => .input h x (trS s E (ovSet θ x none (memOne (.host h))))
  | .output x h s, E, θ =>
      .output h ((Expr.var x).substEnv ((E (.host h)).ovl θ (.host h))) (trS s E θ)
  | .relabel p x _ k y s, E, θ =>
      .relabel p x k false ((Expr.var y).substEnv ((E p).ovl θ p))
        (trS s E (ovSet θ x none (memOne p)))
  | .ite p x _ s₁ s₂ s, E, θ =>
      .ite p ((Expr.var x).substEnv ((E p).ovl θ p)) (trCS s₁ E θ) (trCS s₂ E θ) (trS s E θ)
  | .blk _ _ _ _ _ _ _ sv body s, E, θ =>
      .blk (trS body E θ) (trS s (fun r => (sv r).getD (E r)) θ)

/-- The erasure of the run-time statement of a choreography that has not started is the erasure
of the choreography. -/
theorem trS_ofC (s : CStmt LL H K C) (lam : Var → Label H) (E : Party H K → Env LL)
    (θ : Ovl LL H K) : trS (RStmt.ofC s lam) E θ = trCS s E θ := by
  induction s generalizing lam θ <;> simp_all [RStmt.ofC, trS, trCS]

end Erasure

section ErasureLemmas

variable [DecidableEq H] [DecidableEq K]

/-- **Delivery.** Delivering a message leaves the erasure unchanged. -/
theorem trS_deliverTo {a b : Party H K}
    {t t' : RStmt LL H K C} {m : CMsg LL H} (h : t.deliverTo a b = some (t', m))
    (E : Party H K → Env LL) (θ : Ovl LL H K) : trS t' E θ = trS t E θ := by
  induction t generalizing t' m E θ with
  | skip => simp [RStmt.deliverTo] at h
  | sent x l p q c v dl s ih =>
    simp only [RStmt.deliverTo] at h
    split_ifs at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      rfl
    · obtain ⟨z, hz, h'⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, -⟩ := h'
      simp [trS, ih hz]
  | blk p x bb lam alt un dv sv body s ihb ih =>
    simp only [RStmt.deliverTo] at h
    split_ifs at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      rfl
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simp [trS, ihb ‹_›]
      · obtain ⟨z, hz, h'⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h'
        obtain ⟨rfl, -⟩ := h'
        simp [trS, ih hz]
  | letAt _ _ _ _ s ih | comm _ _ _ _ _ s ih | input _ _ _ s ih | output _ _ s ih
  | relabel _ _ _ _ _ s ih | ite _ _ _ _ _ s ih =>
    simp only [RStmt.deliverTo] at h
    obtain ⟨z, hz, h'⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, -⟩ := h'
    simp [trS, ih hz]

/-! ### Parties of the erasure -/

theorem trCS_parties (s : CStmt LL H K C) (E : Party H K → Env LL) (θ : Ovl LL H K) :
    (trCS s E θ).parties = s.parties := by
  induction s generalizing θ <;> simp_all [trCS, IStmt.parties, CStmt.parties]

/-- The parties of the erasure of a residual are among the parties of the residual. -/
theorem trS_parties (t : RStmt LL H K C) (E : Party H K → Env LL) (θ : Ovl LL H K) :
    ∀ x ∈ (trS t E θ).parties, x ∈ t.parties := by
  induction t generalizing E θ with
  | skip => simp [trS, IStmt.parties]
  | sent _ _ _ _ _ _ _ s ih =>
    intro x hx
    simp only [trS] at hx
    simp [RStmt.parties, ih _ _ x hx]
  | ite _ _ _ s₁ s₂ s ih =>
    intro x hx
    simp only [trS, IStmt.parties, trCS_parties, List.mem_cons, List.mem_append] at hx
    simp only [RStmt.parties, List.mem_cons, List.mem_append]
    have := ih E θ x
    tauto
  | blk _ _ _ _ _ _ _ _ body s ihb ih =>
    intro x hx
    simp only [trS, IStmt.parties, List.mem_append] at hx
    simp only [RStmt.parties, List.mem_append]
    rcases hx with h | h
    · exact Or.inl (Or.inr (ihb _ _ x h))
    · exact Or.inr (ih _ _ x h)
  | letAt _ _ _ _ s ih | input _ _ _ s ih | output _ _ s ih | relabel _ _ _ _ _ s ih =>
    intro x hx
    simp only [trS, IStmt.parties, List.mem_cons] at hx
    simp only [RStmt.parties, List.mem_cons]
    exact hx.imp_right (ih _ _ x)
  | comm _ _ _ _ _ s ih =>
    intro x hx
    simp only [trS, IStmt.parties, List.mem_cons] at hx
    simp only [RStmt.parties, List.mem_cons]
    rcases hx with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (ih _ _ x h))

end ErasureLemmas

/-! ### Expressions of malicious parties -/

section MalErase

variable (mal : Party H K → Bool) (u : LL.Val)

/-- The expression `e` of the party `p`, the literal `u` when `p` is malicious. -/
def malExpr (p : Party H K) (e : Expr LL) : Expr LL := if mal p then .lit u else e

/-- The statement with the expression of every malicious party replaced by the literal `u`. A
real step reads no expression of a malicious party (`rval`), so it commutes with this
replacement (`IStmt.rstepWith_malErase`). -/
def IStmt.malErase : IStmt LL H K → IStmt LL H K
  | .skip => .skip
  | .letAt p x e s => .letAt p x (malExpr mal u p e) s.malErase
  | .comm p q x e s => .comm p q x (malExpr mal u p e) s.malErase
  | .input h x s => .input h x s.malErase
  | .output h e s => .output h (malExpr mal u (.host h) e) s.malErase
  | .relabel p x k b e s => .relabel p x k b (malExpr mal u p e) s.malErase
  | .ite p e s₁ s₂ s => .ite p (malExpr mal u p e) s₁.malErase s₂.malErase s.malErase
  | .blk b s => .blk b.malErase s.malErase

/-- `malExpr` leaves the expression of a party that is not malicious unchanged. -/
theorem malExpr_of_not_mal {p : Party H K} (hp : mal p = false) (e : Expr LL) :
    malExpr mal u p e = e := by
  simp [malExpr, hp]

/-- `malExpr` commutes with substitution of a value for a variable. -/
theorem malExpr_subst (p : Party H K) (e : Expr LL) (x : Var) (v : LL.Val) :
    malExpr mal u p (e.subst x v) = (malExpr mal u p e).subst x v := by
  unfold malExpr
  split <;> simp [Expr.subst]

/-- Without malicious parties the replacement is the identity. -/
theorem IStmt.malErase_noMal (s : IStmt LL H K) : s.malErase (fun _ => false) u = s := by
  induction s <;> simp_all [IStmt.malErase, malExpr]

/-- Erasing the expressions of malicious parties commutes with substitution of a value for a
variable. -/
theorem IStmt.malErase_subst (x : Var) (v : LL.Val) (s : IStmt LL H K) :
    (s.subst x v).malErase mal u = (s.malErase mal u).subst x v := by
  induction s with
  | skip => rfl
  | letAt _ y _ _ ih | comm _ _ y _ _ ih | relabel _ y _ _ _ _ ih =>
    simp only [IStmt.subst, IStmt.malErase, malExpr_subst]
    split_ifs <;> simp [ih]
  | input _ y _ ih =>
    simp only [IStmt.subst, IStmt.malErase]
    split_ifs <;> simp [ih]
  | output _ _ _ ih =>
    simp only [IStmt.subst, IStmt.malErase, malExpr_subst, ih]
  | ite _ _ _ _ _ ih₁ ih₂ ih =>
    simp only [IStmt.subst, IStmt.malErase, malExpr_subst, ih₁, ih₂, ih]
  | blk _ _ ihb ih =>
    simp only [IStmt.subst, IStmt.malErase, ihb, ih]

/-- Erasing the expressions of malicious parties does not change the parties of a statement. -/
theorem IStmt.parties_malErase (s : IStmt LL H K) : (s.malErase mal u).parties = s.parties := by
  induction s <;> simp_all [IStmt.malErase, IStmt.parties]

/-- The real value of an expression at a party is not changed by first applying `malExpr` to it. -/
theorem rval_malExpr (p : Party H K) (e : Expr LL) :
    rval mal u p (malExpr mal u p e) = rval mal u p e := by
  unfold rval malExpr
  split <;> simp_all [valAt]

/-- At a party that is not malicious, the real value of an expression is its value in the empty
environment. -/
theorem rval_of_not_mal {p : Party H K} (hp : mal p = false) (e : Expr LL) :
    rval mal u p e = e.eval fun _ => none := by
  simp [rval, hp]

variable [DecidableEq H] [DecidableEq K] (w : PartyCorruption H K) (corrupt : H → Bool)
  (pc : Party H K → Bool) (lab : Var → Label H) (sl : Party H K → Label H)

/-- A real step commutes with the replacement of the expressions of malicious parties. -/
theorem IStmt.rstepWith_malErase (cc : Bool) (r : Party H K) (s : IStmt LL H K) :
    ∀ iq aq : List LL.Val,
      IStmt.rstepWith mal u w corrupt pc lab sl cc r iq aq (s.malErase mal u) =
        (IStmt.rstepWith (C := C) mal u w corrupt pc lab sl cc r iq aq s).map
          fun y => (y.1.malErase mal u, y.2) := by
  induction s with
  | skip => intros; rfl
  | letAt p x e s ih =>
    intro iq aq
    by_cases hr : r = p <;> cases cc <;> simp [IStmt.malErase, IStmt.rstepWith, hr, rdelay, ih,
      rval_malExpr, Option.map_map, Function.comp_def, IStmt.malErase_subst]
  | comm p q x e s ih =>
    intro iq aq
    by_cases hr : r = commActor mal p q <;> by_cases hq : r = p ∨ r = q <;>
      by_cases hm : (mal p && !mal q) = true <;> cases cc <;> cases aq <;>
      simp [IStmt.malErase, IStmt.rstepWith, hr, hq, hm, rdelay, ih, rval_malExpr,
        Option.map_map, Function.comp_def, IStmt.malErase_subst]
  | input h x s ih =>
    intro iq aq
    by_cases hr : r = .host h <;> cases cc <;> cases iq <;>
      simp [IStmt.malErase, IStmt.rstepWith, hr, rdelay, ih, Option.map_map, Function.comp_def,
        IStmt.malErase_subst, apply_ite (Option.map _)]
  | output h e s ih =>
    intro iq aq
    by_cases hr : r = .host h <;> cases cc <;> simp [IStmt.malErase, IStmt.rstepWith, hr, rdelay,
      ih, rval_malExpr, Option.map_map, Function.comp_def]
  | relabel p x k b e s ih =>
    intro iq aq
    by_cases hr : r = p <;> cases cc <;> simp [IStmt.malErase, IStmt.rstepWith, hr, rdelay, ih,
      rval_malExpr, Option.map_map, Function.comp_def, IStmt.malErase_subst]
  | ite p e s₁ s₂ s ih₁ ih₂ ih =>
    intro iq aq
    by_cases hr : r = p <;> by_cases hp : r ∈ s₁.parties ∨ r ∈ s₂.parties <;> cases cc <;>
      simp [IStmt.malErase, IStmt.rstepWith, hr, hp, rdelay, ih, rval_malExpr, Option.map_map,
        Function.comp_def, IStmt.parties_malErase, itargets, Option.map_bind,
        apply_ite (IStmt.malErase mal u)]
  | blk b s ihb ih =>
    intro iq aq
    by_cases hb : r ∈ b.parties <;> by_cases hn : b.parties = [] <;> cases cc <;>
      simp [IStmt.malErase, IStmt.rstepWith, hb, hn, ihb, ih, IStmt.parties_malErase,
        Option.map_map, Function.comp_def]

/-- Two statements equal up to the expressions of malicious parties step alike. -/
theorem IStmt.rstepWith_of_malErase {cc : Bool} {r : Party H K} {iq aq : List LL.Val}
    {s s' : IStmt LL H K} (hs : s.malErase mal u = s'.malErase mal u) {y : RlRes LL H K C}
    (h : IStmt.rstepWith mal u w corrupt pc lab sl cc r iq aq (s'.malErase mal u) = some y) :
    ∃ T, IStmt.rstepWith mal u w corrupt pc lab sl cc r iq aq s = some (T, y.2) ∧
      T.malErase mal u = y.1 := by
  have h1 := IStmt.rstepWith_malErase mal u w corrupt pc lab sl (C := C) cc r s iq aq
  rw [hs, h] at h1
  cases hr : IStmt.rstepWith mal u w corrupt pc lab sl cc r iq aq s with
  | none => simp [hr] at h1
  | some z =>
    simp only [hr, Option.map_some, Option.some.injEq] at h1
    exact ⟨z.1, by rw [h1], by rw [h1]⟩

end MalErase

/-! ### Observations -/

/-- The outputs without the observations of messages (`read`, `recv`), except those of values
the concurrent choreography outputs at the send: the receptions by malicious parties (`mal`),
and the reads of messages to corrupt parties (`pc`) that are not malicious. -/
def dropObs (mal pc : Party H K → Bool) (os : List (ConcOut LL H K C)) :
    List (ConcOut LL H K C) :=
  os.filter fun o => match o with
    | .read _ r m => pc r && !mal r && m.2.isLeft
    | .recv _ r m => mal r && m.2.isLeft
    | _ => true

/-- The observations of a value sent to an honest party keep its read when the receiver is
corrupt. -/
theorem dropObs_commObs {mal : Party H K → Bool} (w : PartyCorruption H K)
    (pc : Party H K → Bool) (s : Party H K) {r : Party H K} (hr : mal r = false)
    (l : Label H) (v : LL.Val) :
    dropObs mal pc (commObs (C := C) w pc s r (l, .inl v)) =
      if pc r then [.read s r (l, .inl v)] else [] := by
  unfold commObs recvObs readOK
  by_cases hp : pc r <;> split_ifs <;> simp_all [dropObs]

/-- Removing observations from those of a message to a malicious corrupt party leaves exactly its
reception. -/
theorem dropObs_commObs_mal {mal : Party H K → Bool} (w : PartyCorruption H K)
    {pc : Party H K → Bool} (s : Party H K) {r : Party H K} (hr : mal r = true)
    (hpc : pc r = true) (l : Label H) (v : LL.Val) :
    dropObs mal pc (commObs (C := C) w pc s r (l, .inl v)) = [.recv s r (l, .inl v)] := by
  unfold commObs recvObs
  split_ifs <;> simp [dropObs, hr]

/-- The observations of a selection contain only reads and receptions, so removing observations
leaves none. -/
theorem dropObs_selObs (mal : Party H K → Bool) (w : PartyCorruption H K)
    (pc : Party H K → Bool) (p : Party H K) (l : Label H) (b : Bool) (ts : List (Party H K)) :
    dropObs mal pc (selObs (LL := LL) (C := C) w pc p l b ts) = [] := by
  rw [dropObs, List.filter_eq_nil_iff]
  intro o ho
  simp only [selObs, List.mem_flatMap] at ho
  obtain ⟨t, -, ho⟩ := ho
  unfold commObs recvObs at ho
  split_ifs at ho <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, false_or] at ho <;> rcases ho with rfl | rfl <;> simp

/-- Removing observations does not change the outputs of a relabelling. -/
theorem dropObs_relabelLeak [DecidableEq H] (mal pc : Party H K → Bool)
    (w : PartyCorruption H K)
    (k : RelabelKind) (p : Party H K) (x : Var) (l : Label H) (v : LL.Val) :
    dropObs mal pc (relabelLeak (C := C) w k p x l v) = relabelLeak w k p x l v := by
  cases k <;> simp [relabelLeak, concLeak, dropObs, List.filter_map, Function.comp_def]

/-- The observations of selections among the outputs: the selections the concurrent
choreography sends to malicious targets and to corrupt targets that read them at the send
(`selMalObs`). -/
def selOuts (os : List (ConcOut LL H K C)) : List (ConcOut LL H K C) :=
  os.filter fun o => match o with
    | .recv _ _ (_, .inr _) => true
    | .read _ _ (_, .inr _) => true
    | _ => false

/-- The selection outputs among those sent to malicious and corrupt targets of a selection are
all of them. -/
theorem selOuts_selMalObs (mal pc : Party H K → Bool)
    (p : Party H K) (l : Label H) (b : Bool) (ts : List (Party H K)) :
    selOuts (selMalObs (LL := LL) (C := C) mal pc p (l, .inr b) ts) =
      selMalObs mal pc p (l, .inr b) ts := by
  rw [selOuts, List.filter_eq_self]
  intro o ho
  simp only [selMalObs, List.mem_flatMap] at ho
  obtain ⟨t, -, ho⟩ := ho
  split_ifs at ho <;> simp_all

/-- The outputs of a relabelling contain no selection observation. -/
theorem selOuts_relabelLeak (w : PartyCorruption H K) (k : RelabelKind)
    (p : Party H K) (x : Var) (l : Label H) (v : LL.Val) :
    selOuts (relabelLeak (C := C) w k p x l v) = [] := by
  cases k <;> simp [relabelLeak, concLeak, selOuts, List.filter_map, Function.comp_def]

/-! ### The step lemma -/

/-- The next step of the party `r` is the reception of a message or a selection, in the order
of concurrent stepping. -/
def RStmt.recvNext [DecidableEq H] [DecidableEq K] (r : Party H K) : RStmt LL H K C → Bool
  | .skip => false
  | .letAt p _ _ _ s => if r = p then false else s.recvNext r
  | .comm _ _ p q _ s => if r = p ∨ r = q then false else s.recvNext r
  | .sent _ _ _ q _ _ _ s => if r = q then true else s.recvNext r
  | .input _ _ h s => if r = .host h then false else s.recvNext r
  | .output _ h s => if r = .host h then false else s.recvNext r
  | .relabel p _ _ _ _ s => if r = p then false else s.recvNext r
  | .ite p _ _ s₁ s₂ s => if r = p ∨ r ∈ selTargets p s₁ s₂ then false else s.recvNext r
  | .blk _ _ _ _ _ un dv _ body s =>
      if r ∈ dv then true else if r ∈ un then false
      else if r ∈ body.parties then body.recvNext r else s.recvNext r

/-- The conditions of the step lemma along the path of the step of the party `r`, the
malicious parties being `mal` and erasures compared up to the expressions of malicious parties
(`IStmt.malErase mal u`): the variables its step reads have under the overlay the values `r`
holds; a binding of `x` to `v` it performs, also of a value from a malicious sender, turns the
erasure of its scope, with `v` substituted for `x`, into the erasure under the environments
with the binding; a sending of `v` turns it into the erasure with the message in flight, or,
to a malicious receiver, into the erasure of its scope, the message carrying the label `lab`
of its variable; a reception of `v` turns the erasure with the message in flight into the
erasure under the environments with the binding; a relabelling binds a variable of label
`lab`; a party receiving a selection saved no environment, and a party in a branch saved one.
A party that waits for a selection it has not been delivered, or for a selection at a
conditional not yet decided, does not step and has no condition. -/
def AsyncStepOK [DecidableEq H] [DecidableEq K] (mal : Party H K → Bool) (u : LL.Val)
    (lab : Var → Label H) (r : Party H K) :
    RStmt LL H K C → (Party H K → Env LL) → Ovl LL H K → Prop
  | .skip, _, _ => True
  | .letAt p x _ e s, E, θ =>
      if r = p then (∀ y ∈ e.vars, (E p).ovl θ p y = E p y) ∧
        ∀ v, ((trS s E (ovSet θ x none (memOne p))).subst x v).malErase mal u =
          (trS s (envsSet E p x v) θ).malErase mal u
      else AsyncStepOK mal u lab r s E (ovSet θ x none (memOne p))
  | .comm x l p q _ s, E, θ =>
      if r = p then (E p).ovl θ p x = E p x ∧ l = lab x ∧
        ∀ v, E p x = some v →
          ((trS s E (ovSet θ x none (memPair p q))).subst x v).malErase mal u =
            (if mal q then trS s E θ else trS s E (ovSet θ x (some v) (memOne q))).malErase mal u
      else if r = q then
        (mal p = true → ∀ v, ((trS s E (ovSet θ x none (memPair p q))).subst x v).malErase mal u =
          (trS s (envsSet E q x v) θ).malErase mal u)
      else AsyncStepOK mal u lab r s E (ovSet θ x none (memPair p q))
  | .sent x _ _ q _ v _ s, E, θ =>
      if r = q then (trS s E (ovSet θ x (some v) (memOne q))).malErase mal u =
        (trS s (envsSet E q x v) θ).malErase mal u
      else AsyncStepOK mal u lab r s E (ovSet θ x (some v) (memOne q))
  | .input x _ h s, E, θ =>
      if r = .host h then ∀ v, ((trS s E (ovSet θ x none (memOne (.host h)))).subst x v).malErase
        mal u = (trS s (envsSet E (.host h) x v) θ).malErase mal u
      else AsyncStepOK mal u lab r s E (ovSet θ x none (memOne (.host h)))
  | .output x h s, E, θ =>
      if r = .host h then (E r).ovl θ r x = E r x else AsyncStepOK mal u lab r s E θ
  | .relabel p x l _ y s, E, θ =>
      if r = p then (E p).ovl θ p y = E p y ∧ l = lab x ∧
        ∀ v, ((trS s E (ovSet θ x none (memOne p))).subst x v).malErase mal u =
          (trS s (envsSet E p x v) θ).malErase mal u
      else AsyncStepOK mal u lab r s E (ovSet θ x none (memOne p))
  | .ite p x _ s₁ s₂ s, E, θ =>
      if r = p then (E r).ovl θ r x = E r x else if r ∈ selTargets p s₁ s₂ then True
      else AsyncStepOK mal u lab r s E θ
  | .blk _ _ _ _ _ un dv sv body s, E, θ =>
      if r ∈ dv then sv r = none
      else if r ∈ un then True
      else if r ∈ body.parties then (sv r).isSome ∧ AsyncStepOK mal u lab r body E θ
      else AsyncStepOK mal u lab r s (fun q => (sv q).getD (E q)) θ

/-- An expression whose variables keep their values under the overlay evaluates as in the
environment without the overlay. -/
theorem eval_ovl {e : Expr LL} {ρ : Env LL} {θ : Ovl LL H K} {r : Party H K}
    (h : ∀ y ∈ e.vars, ρ.ovl θ r y = ρ y) : e.eval (ρ.ovl θ r) = e.eval ρ :=
  Expr.eval_congr e h

/-- Replacing the environment of a party not named by the choreography does not change its
erasure. -/
theorem trCS_update_not_mem [DecidableEq H] [DecidableEq K] {r : Party H K}
    (s : CStmt LL H K C) : ∀ (E : Party H K → Env LL) (θ : Ovl LL H K) (ρ : Env LL),
      r ∉ s.parties → trCS s (Function.update E r ρ) θ = trCS s E θ := by
  induction s with
  | skip => intros; rfl
  | _ =>
    intro E θ ρ hr
    simp only [CStmt.parties, List.mem_cons, List.mem_append, not_or] at hr
    simp_all [trCS, Function.update_of_ne, Ne.symm]

/-- The erasure does not read the environment of a party the residual does not name. -/
theorem trS_update_not_mem [DecidableEq H] [DecidableEq K] {r : Party H K}
    (t : RStmt LL H K C) : ∀ (E : Party H K → Env LL) (θ : Ovl LL H K) (ρ : Env LL),
      r ∉ t.parties → trS t (Function.update E r ρ) θ = trS t E θ := by
  induction t with
  | skip => intros; rfl
  | blk _ _ _ _ _ _ _ sv body s ihb ih =>
    intro E θ ρ hr
    simp only [RStmt.parties, List.mem_append, not_or] at hr
    have hE : (fun q => (sv q).getD (Function.update E r ρ q)) =
        Function.update (fun q => (sv q).getD (E q)) r ((sv r).getD ρ) := by
      funext q
      by_cases hq : q = r
      · subst hq; simp
      · simp [Function.update_of_ne hq]
    simp only [trS, hE, ihb E θ ρ hr.1.2, ih _ θ _ hr.2]
  | ite _ _ _ s₁ s₂ s ih =>
    intro E θ ρ hr
    simp only [RStmt.parties, List.mem_cons, List.mem_append, not_or] at hr
    simp only [trS, Function.update_of_ne (Ne.symm hr.1.1.1),
      trCS_update_not_mem s₁ E θ ρ hr.1.1.2, trCS_update_not_mem s₂ E θ ρ hr.1.2, ih E θ ρ hr.2]
  | _ =>
    intro E θ ρ hr
    simp only [RStmt.parties, List.mem_cons, not_or] at hr
    simp_all [trS, Function.update_of_ne, Ne.symm]

/-- With no malicious party, the actor of a communication is its sender. -/
theorem commActor_honest (p q : Party H K) : commActor (fun _ => false) p q = p := by
  simp [commActor]

/-- With no malicious party, the real value of an expression is its value in the empty
environment. -/
theorem rval_honest (u : LL.Val) (p : Party H K) (e : Expr LL) :
    rval (fun _ => false) u p e = e.eval fun _ => none := by
  simp [rval]

/-- If the sender is not malicious, it is the actor of the communication. -/
theorem commActor_of_not_mal {mal : Party H K → Bool} {p : Party H K} (hp : mal p = false)
    (q : Party H K) : commActor mal p q = p := by
  simp [commActor, hp]

/-- A party different from both endpoints of a communication is different from its actor. -/
theorem ne_commActor {mal : Party H K → Bool} {r p q : Party H K} (hp : r ≠ p) (hq : r ≠ q) :
    r ≠ commActor mal p q := by
  rcases commActor_mem mal p q with h | h <;> rw [h] <;> assumption

section StepLemma

variable (w : PartyCorruption H K) (corrupt : H → Bool) (pc : Party H K → Bool)
  (untr : Label H → Bool) (ov : Var → Bool) (mal : Party H K → Bool) (u : LL.Val)
  (lab : Var → Label H) (sl : Party H K → Label H) [DecidableEq H] [DecidableEq K]

/-- **Step lemma.** When the adversary supplies no value and sets no binding event of an honest
party (`PartyCorruption.setsAt`), a step of the honest party `r` in
the concurrent choreography with the malicious parties `mal`, under the conditions
`AsyncStepOK`, is a reception (`RStmt.recvNext`), which leaves the erasure and the input queue
unchanged; or the reception of the value `v` at the head of the adversary queue of a malicious
sender (`RStmt.injFrom`), a real step of the erasure that takes `v` from the queue of
adversarial values of `r` and outputs nothing; or a real step of the erasure with the same
results, whose outputs without the observations of messages (`dropObs`), followed by the
selections the concurrent step sends to corrupt targets (`selOuts`), are the outputs of the
concurrent step. The erasures are compared up to
the expressions of malicious parties (`IStmt.malErase`). -/
theorem conc_step_tr (hset : ∀ k p x l, mal p = false → w.setsAt untr ov k p x l = false)
    (hmc : ∀ z, mal z = true → pc z = true) {r : Party H K} (hrm : mal r = false)
    (t : RStmt LL H K C) :
    ∀ (E : Party H K → Env LL) (θ : Ovl LL H K) (iq aq : List LL.Val)
      (raq : Party H K → List (DMsg LL H K)) (y : RRes LL H K C),
      AsyncStepOK mal u lab r t E θ →
      RStmt.stepWith w corrupt pc untr ov mal true r none t (E r) iq raq = some y →
      (t.recvNext r = true →
        (trS y.1 (Function.update E r y.2.1) θ).malErase mal u = (trS t E θ).malErase mal u ∧
          y.2.2.1 = iq) ∧
      (t.recvNext r = false → t.injFrom mal r = none → ∃ o',
        IStmt.rstepWith (C := C) mal u w corrupt pc lab sl true r iq aq
            ((trS t E θ).malErase mal u) =
          some ((trS y.1 (Function.update E r y.2.1) θ).malErase mal u, y.2.2.1, aq, o') ∧
        dropObs mal pc o' ++ selOuts y.2.2.2.2 = y.2.2.2.2) ∧
      (∀ p, t.injFrom mal r = some p → ∃ l v, (raq p).head? = some (l, .inl v) ∧
        IStmt.rstepWith (C := C) mal u w corrupt pc lab sl true r iq (v :: aq)
            ((trS t E θ).malErase mal u) =
          some ((trS y.1 (Function.update E r y.2.1) θ).malErase mal u, y.2.2.1, aq, [])) := by
  have hb : ∀ k x l (v : LL.Val), bindAns (w.setsAt untr ov k r x l) none v = some v := by
    simp [bindAns, hset _ _ _ _ hrm]
  induction t with
  | skip => intro E θ iq aq raq y _ h; simp [RStmt.stepWith] at h
  | letAt p x l e s ih =>
    intro E θ iq aq raq y hok h
    by_cases hr : r = p
    · subst hr
      rw [AsyncStepOK, ite_eq_left rfl] at hok
      rw [RStmt.stepWith, ite_eq_left rfl] at h
      cases hv : e.eval (E r) with
      | none => simp [hv] at h
      | some v =>
        simp only [hv, hb, Option.map_some, Option.some.injEq] at h
        subst h
        refine ⟨fun hc => by simp [RStmt.recvNext] at hc, fun _ _ => ⟨[], ?_, rfl⟩,
          fun p' hi => by simp [RStmt.injFrom] at hi⟩
        simp only [trS, IStmt.malErase, malExpr_of_not_mal mal u hrm, IStmt.rstepWith,
          rval_of_not_mal mal u hrm, Expr.eval_substEnv, eval_ovl hok.1, hv, Option.map_some,
          ite_true]
        rw [← IStmt.malErase_subst, hok.2 v]
        rfl
    · rw [AsyncStepOK, ite_eq_right hr] at hok
      rw [RStmt.stepWith, ite_eq_right hr] at h
      simp only [delayR, ite_true] at h
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ih1, ih2, ih3⟩ := ih E _ iq aq raq z hok hz
      have hp : Function.update E r z.2.1 p = E p := Function.update_of_ne (Ne.symm hr) _ _
      refine ⟨fun hc => ?_, fun hc hi => ?_, fun p' hi => ?_⟩
      · simp only [RStmt.recvNext, ite_eq_right hr] at hc
        obtain ⟨e1, e2⟩ := ih1 hc
        exact ⟨by simp only [trS, IStmt.malErase, hp, e1], e2⟩
      · simp only [RStmt.recvNext, ite_eq_right hr] at hc
        simp only [RStmt.injFrom, ite_eq_right hr] at hi
        obtain ⟨o', e1, e2⟩ := ih2 hc hi
        exact ⟨o', by simp only [trS, IStmt.malErase, IStmt.rstepWith, ite_eq_right hr, rdelay,
          ite_true, e1, Option.map_some, hp], e2⟩
      · simp only [RStmt.injFrom, ite_eq_right hr] at hi
        obtain ⟨l', v, hv, e1⟩ := ih3 p' hi
        exact ⟨l', v, hv, by simp only [trS, IStmt.malErase, IStmt.rstepWith, ite_eq_right hr,
          rdelay, ite_true, e1, Option.map_some, hp]⟩
  | comm x l p q c s ih =>
    intro E θ iq aq raq y hok h
    by_cases hr : r = p
    · subst hr
      rw [AsyncStepOK, ite_eq_left rfl] at hok
      obtain ⟨hx0, hl, hR⟩ := hok
      rw [RStmt.stepWith, ite_eq_left rfl, hrm] at h
      simp only [Bool.false_eq_true, ite_false] at h
      cases hv : E r x with
      | none => simp [hv] at h
      | some v =>
        have hx : (Expr.var x).eval ((E r).ovl θ r) = some v := by
          simp [Expr.eval, hx0, hv]
        have hstep : IStmt.rstepWith (C := C) mal u w corrupt pc lab sl true r iq aq
            ((trS (.comm x l r q c s) E θ).malErase mal u) =
            some (((trS s E (ovSet θ x none (memPair r q))).subst x v).malErase mal u, iq, aq,
              commObs w pc r q (lab x, .inl v)) := by
          simp [trS, IStmt.malErase, malExpr_of_not_mal mal u hrm, IStmt.rstepWith,
            commActor_of_not_mal hrm, hrm, rval_of_not_mal mal u hrm, Expr.eval_substEnv, hx,
            IStmt.malErase_subst]
        cases hq : mal q
        · simp only [hv, hq, Bool.false_eq_true, ite_false, noAns, Option.some.injEq] at h
          subst h
          refine ⟨fun hc => by simp [RStmt.recvNext] at hc,
            fun _ _ => ⟨commObs w pc r q (lab x, .inl v), ?_,
              by rw [dropObs_commObs w pc r hq, hl]; split <;> simp [selOuts]⟩,
            fun p' hi => by simp [RStmt.injFrom] at hi⟩
          rw [hstep, hR v hv]
          simp [trS, hq, Function.update_eq_self]
        · simp only [hv, hq, ite_true, noAns, Option.some.injEq] at h
          subst h
          refine ⟨fun hc => by simp [RStmt.recvNext] at hc,
            fun _ _ => ⟨commObs w pc r q (lab x, .inl v), ?_,
              by rw [dropObs_commObs_mal w r hq (hmc q hq), hl]; rfl⟩,
            fun p' hi => by simp [RStmt.injFrom] at hi⟩
          rw [hstep, hR v hv]
          simp [hq, Function.update_eq_self]
    by_cases hq : r = q
    · subst hq
      rw [AsyncStepOK, ite_eq_right hr, ite_eq_left rfl] at hok
      rw [RStmt.stepWith, ite_eq_right hr, ite_eq_left rfl, hrm] at h
      cases hp : mal p
      · simp [hp] at h
      · simp only [hp, Bool.not_false, Bool.and_self, ite_true] at h
        cases ha : raq p with
        | nil => simp [ha] at h
        | cons m vs =>
          obtain ⟨l', v | b⟩ := m
          swap
          · simp [ha] at h
          simp only [ha, noAns, Option.some.injEq] at h
          subst h
          refine ⟨fun hc => by simp [RStmt.recvNext] at hc,
            fun _ hi => by simp [RStmt.injFrom, hr, hp, hrm] at hi, fun p' hi => ?_⟩
          simp only [RStmt.injFrom, ite_eq_right hr, ite_true, hp, hrm, Bool.not_false,
            Bool.and_self, Option.some.injEq] at hi
          subst hi
          refine ⟨l', v, by simp [ha], ?_⟩
          simp only [trS, IStmt.malErase, IStmt.rstepWith, commActor, hp, hrm, Bool.not_false,
            Bool.and_self, ite_true]
          rw [← IStmt.malErase_subst, hok hp v]
          rfl
    have hpq : ¬(r = p ∨ r = q) := by tauto
    rw [AsyncStepOK, ite_eq_right hr, ite_eq_right hq] at hok
    rw [RStmt.stepWith, ite_eq_right hr, ite_eq_right hq] at h
    simp only [delayR, ite_true] at h
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ih1, ih2, ih3⟩ := ih E _ iq aq raq z hok hz
    have hp : Function.update E r z.2.1 p = E p := Function.update_of_ne (Ne.symm hr) _ _
    have hca : ¬r = commActor mal p q := ne_commActor hr hq
    refine ⟨fun hc => ?_, fun hc hi => ?_, fun p' hi => ?_⟩
    · simp only [RStmt.recvNext, ite_eq_right hpq] at hc
      obtain ⟨e1, e2⟩ := ih1 hc
      exact ⟨by simp only [trS, IStmt.malErase, hp, e1], e2⟩
    · simp only [RStmt.recvNext, ite_eq_right hpq] at hc
      simp only [RStmt.injFrom, ite_eq_right hr, ite_eq_right hq] at hi
      obtain ⟨o', e1, e2⟩ := ih2 hc hi
      exact ⟨o', by simp only [trS, IStmt.malErase, IStmt.rstepWith, ite_eq_right hca,
        ite_eq_right hpq, rdelay, ite_true, e1, Option.map_some, hp], e2⟩
    · simp only [RStmt.injFrom, ite_eq_right hr, ite_eq_right hq] at hi
      obtain ⟨l', v, hv, e1⟩ := ih3 p' hi
      exact ⟨l', v, hv, by simp only [trS, IStmt.malErase, IStmt.rstepWith, ite_eq_right hca,
        ite_eq_right hpq, rdelay, ite_true, e1, Option.map_some, hp]⟩
  | sent x l p q c v dl s ih =>
    intro E θ iq aq raq y hok h
    by_cases hr : r = q
    · subst hr
      rw [AsyncStepOK, ite_eq_left rfl] at hok
      rw [RStmt.stepWith, ite_eq_left rfl] at h
      cases dl with
      | false => simp at h
      | true =>
        cases hX : w.setsAt untr ov .recv p x l with
        | true => simp [hX, bindAns] at h
        | false => ?_
        simp only [ite_true, hX, bindAns, Option.map_some, Option.some.injEq] at h
        subst h
        refine ⟨fun _ => ⟨?_, rfl⟩, fun hc => by simp [RStmt.recvNext] at hc,
          fun p' hi => by simp [RStmt.injFrom] at hi⟩
        simp only [trS]
        exact hok.symm
    · rw [AsyncStepOK, ite_eq_right hr] at hok
      rw [RStmt.stepWith, ite_eq_right hr] at h
      simp only [delayR, ite_true] at h
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ih1, ih2, ih3⟩ := ih E _ iq aq raq z hok hz
      refine ⟨fun hc => ?_, fun hc hi => ?_, fun p' hi => ?_⟩
      · simp only [RStmt.recvNext, ite_eq_right hr] at hc
        obtain ⟨e1, e2⟩ := ih1 hc
        exact ⟨by simp only [trS, e1], e2⟩
      · simp only [RStmt.recvNext, ite_eq_right hr] at hc
        simp only [RStmt.injFrom, ite_eq_right hr] at hi
        obtain ⟨o', e1, e2⟩ := ih2 hc hi
        exact ⟨o', by simp only [trS]; exact e1, e2⟩
      · simp only [RStmt.injFrom, ite_eq_right hr] at hi
        obtain ⟨l', v', hv, e1⟩ := ih3 p' hi
        exact ⟨l', v', hv, by simp only [trS]; exact e1⟩
  | input x l h₀ s ih =>
    intro E θ iq aq raq y hok h
    by_cases hr : r = .host h₀
    · subst hr
      rw [AsyncStepOK, ite_eq_left rfl] at hok
      cases iq with
      | nil => simp [RStmt.stepWith] at h
      | cons v vs =>
        rw [RStmt.stepWith, ite_eq_left rfl] at h
        simp only [hb, Option.map_some, Option.some.injEq] at h
        subst h
        refine ⟨fun hc => by simp [RStmt.recvNext] at hc,
          fun _ _ => ⟨if corrupt h₀ then [.input h₀ v] else [], ?_, by split_ifs <;> rfl⟩,
          fun p' hi => by simp [RStmt.injFrom] at hi⟩
        simp only [trS, IStmt.malErase, IStmt.rstepWith, hrm, Bool.false_eq_true, ite_false,
          ite_true]
        rw [← IStmt.malErase_subst, hok v]
        rfl
    · rw [AsyncStepOK, ite_eq_right hr] at hok
      unfold RStmt.stepWith at h
      simp only [ite_eq_right hr, delayR, ite_true] at h
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ih1, ih2, ih3⟩ := ih E _ iq aq raq z hok hz
      refine ⟨fun hc => ?_, fun hc hi => ?_, fun p' hi => ?_⟩
      · simp only [RStmt.recvNext, ite_eq_right hr] at hc
        obtain ⟨e1, e2⟩ := ih1 hc
        exact ⟨by simp only [trS, IStmt.malErase, e1], e2⟩
      · simp only [RStmt.recvNext, ite_eq_right hr] at hc
        simp only [RStmt.injFrom, ite_eq_right hr] at hi
        obtain ⟨o', e1, e2⟩ := ih2 hc hi
        exact ⟨o', by simp only [trS, IStmt.malErase, IStmt.rstepWith, ite_eq_right hr, rdelay,
          ite_true, e1, Option.map_some], e2⟩
      · simp only [RStmt.injFrom, ite_eq_right hr] at hi
        obtain ⟨l', v', hv, e1⟩ := ih3 p' hi
        exact ⟨l', v', hv, by simp only [trS, IStmt.malErase, IStmt.rstepWith, ite_eq_right hr,
          rdelay, ite_true, e1, Option.map_some]⟩
  | output x h₀ s ih =>
    intro E θ iq aq raq y hok h
    by_cases hr : r = .host h₀
    · subst hr
      rw [AsyncStepOK, ite_eq_left rfl] at hok
      rw [RStmt.stepWith, ite_eq_left rfl] at h
      cases hv : E (.host h₀) x with
      | none => simp [hv] at h
      | some v =>
        simp only [hv, noAns, Option.some.injEq] at h
        subst h
        refine ⟨fun hc => by simp [RStmt.recvNext] at hc,
          fun _ _ => ⟨[.c (choreoOutOf corrupt h₀ v)], ?_, rfl⟩,
          fun p' hi => by simp [RStmt.injFrom] at hi⟩
        have hx : (Expr.var x).eval ((E (.host h₀)).ovl θ (.host h₀)) = some v := by
          simp [Expr.eval, hok, hv]
        simp [trS, IStmt.malErase, malExpr_of_not_mal mal u hrm, IStmt.rstepWith,
          rval_of_not_mal mal u hrm, hrm, Expr.eval_substEnv, hx, Function.update_eq_self]
    · rw [AsyncStepOK, ite_eq_right hr] at hok
      rw [RStmt.stepWith, ite_eq_right hr] at h
      simp only [delayR, ite_true] at h
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ih1, ih2, ih3⟩ := ih E θ iq aq raq z hok hz
      have hp : Function.update E r z.2.1 (.host h₀) = E (.host h₀) :=
        Function.update_of_ne (Ne.symm hr) _ _
      refine ⟨fun hc => ?_, fun hc hi => ?_, fun p' hi => ?_⟩
      · simp only [RStmt.recvNext, ite_eq_right hr] at hc
        obtain ⟨e1, e2⟩ := ih1 hc
        exact ⟨by simp only [trS, IStmt.malErase, hp, e1], e2⟩
      · simp only [RStmt.recvNext, ite_eq_right hr] at hc
        simp only [RStmt.injFrom, ite_eq_right hr] at hi
        obtain ⟨o', e1, e2⟩ := ih2 hc hi
        exact ⟨o', by simp only [trS, IStmt.malErase, IStmt.rstepWith, ite_eq_right hr, rdelay,
          ite_true, e1, Option.map_some, hp], e2⟩
      · simp only [RStmt.injFrom, ite_eq_right hr] at hi
        obtain ⟨l', v', hv, e1⟩ := ih3 p' hi
        exact ⟨l', v', hv, by simp only [trS, IStmt.malErase, IStmt.rstepWith, ite_eq_right hr,
          rdelay, ite_true, e1, Option.map_some, hp]⟩
  | relabel p x l k y₀ s ih =>
    intro E θ iq aq raq y hok h
    by_cases hr : r = p
    · subst hr
      rw [AsyncStepOK, ite_eq_left rfl] at hok
      obtain ⟨hy, hl, hR⟩ := hok
      rw [RStmt.stepWith, ite_eq_left rfl] at h
      cases hv : E r y₀ with
      | none => simp [hv] at h
      | some v =>
        simp only [hv, hb, Option.map_some, Option.some.injEq] at h
        subst h
        refine ⟨fun hc => by simp [RStmt.recvNext] at hc,
          fun _ _ => ⟨relabelLeak w k r x (lab x) v, ?_,
            by rw [dropObs_relabelLeak, hl, selOuts_relabelLeak, List.append_nil]⟩,
          fun p' hi => by simp [RStmt.injFrom] at hi⟩
        have hx : (Expr.var y₀).eval ((E r).ovl θ r) = some v := by
          simp [Expr.eval, hy, hv]
        simp only [trS, IStmt.malErase, malExpr_of_not_mal mal u hrm, IStmt.rstepWith,
          rval_of_not_mal mal u hrm, hrm, Expr.eval_substEnv, hx, Option.map_some,
          Bool.false_eq_true, ite_false, ite_true]
        rw [← IStmt.malErase_subst, hR v]
        rfl
    · rw [AsyncStepOK, ite_eq_right hr] at hok
      rw [RStmt.stepWith, ite_eq_right hr] at h
      simp only [delayR, ite_true] at h
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ih1, ih2, ih3⟩ := ih E _ iq aq raq z hok hz
      have hp : Function.update E r z.2.1 p = E p := Function.update_of_ne (Ne.symm hr) _ _
      refine ⟨fun hc => ?_, fun hc hi => ?_, fun p' hi => ?_⟩
      · simp only [RStmt.recvNext, ite_eq_right hr] at hc
        obtain ⟨e1, e2⟩ := ih1 hc
        exact ⟨by simp only [trS, IStmt.malErase, hp, e1], e2⟩
      · simp only [RStmt.recvNext, ite_eq_right hr] at hc
        simp only [RStmt.injFrom, ite_eq_right hr] at hi
        obtain ⟨o', e1, e2⟩ := ih2 hc hi
        exact ⟨o', by simp only [trS, IStmt.malErase, IStmt.rstepWith, ite_eq_right hr, rdelay,
          ite_true, e1, Option.map_some, hp], e2⟩
      · simp only [RStmt.injFrom, ite_eq_right hr] at hi
        obtain ⟨l', v', hv, e1⟩ := ih3 p' hi
        exact ⟨l', v', hv, by simp only [trS, IStmt.malErase, IStmt.rstepWith, ite_eq_right hr,
          rdelay, ite_true, e1, Option.map_some, hp]⟩
  | ite p x lam s₁ s₂ s ih =>
    intro E θ iq aq raq y hok h
    by_cases hr : r = p
    · subst hr
      rw [AsyncStepOK, ite_eq_left rfl] at hok
      rw [RStmt.stepWith, ite_eq_left rfl] at h
      cases hbb : (E r x).bind LL.toBool with
      | none => simp [hbb] at h
      | some b =>
        simp only [hbb, noAns, Option.some.injEq] at h
        subst h
        refine ⟨fun hc => by simp [RStmt.recvNext] at hc, fun _ _ =>
          ⟨selObs w pc r (sl r) b (itargets r (trCS s₁ E θ) (trCS s₂ E θ)), ?_,
            by simp only [dropObs_selObs, List.nil_append, selOuts_selMalObs]⟩,
          fun p' hi => by simp [RStmt.injFrom] at hi⟩
        obtain ⟨v, hv, hvb⟩ := Option.bind_eq_some_iff.mp hbb
        have hx : (Expr.var x).eval ((E r).ovl θ r) = some v := by
          simp [Expr.eval, hok, hv]
        have hE : (fun q => (Function.update (fun _ => (none : Option (Env LL))) r
            (some (E r)) q).getD (E q)) = E := by
          funext q
          by_cases hq : q = r
          · subst hq; simp
          · simp [Function.update_of_ne hq]
        simp only [trS, IStmt.malErase, malExpr_of_not_mal mal u hrm, IStmt.rstepWith,
          rval_of_not_mal mal u hrm, hrm, Expr.eval_substEnv, hx, Option.bind_some,
          Bool.false_eq_true, ite_false, ite_true, hvb, Option.map_some, Function.update_eq_self,
          hE, trS_ofC, itargets, IStmt.parties_malErase]
        cases b <;> rfl
    by_cases hm : r ∈ selTargets p s₁ s₂
    · rw [RStmt.stepWith, ite_eq_right hr, ite_eq_left hm] at h
      simp at h
    have hpm : ¬(r = p ∨ r ∈ selTargets p s₁ s₂) := by tauto
    have hm' : r ∉ (trCS s₁ E θ).parties ++ (trCS s₂ E θ).parties := by
      simp only [trCS_parties, List.mem_append]
      intro hc
      exact hm ((mem_selTargets p r s₁ s₂).2 ⟨hc, hr⟩)
    rw [AsyncStepOK, ite_eq_right hr, ite_eq_right hm] at hok
    rw [RStmt.stepWith, ite_eq_right hr, ite_eq_right hm] at h
    simp only [delayR, ite_true] at h
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ih1, ih2, ih3⟩ := ih E θ iq aq raq z hok hz
    have hp : Function.update E r z.2.1 p = E p := Function.update_of_ne (Ne.symm hr) _ _
    have hc₁ := trCS_update_not_mem (r := r) s₁ E θ z.2.1
      (fun hc => hm ((mem_selTargets p r s₁ s₂).2 ⟨Or.inl hc, hr⟩))
    have hc₂ := trCS_update_not_mem (r := r) s₂ E θ z.2.1
      (fun hc => hm ((mem_selTargets p r s₁ s₂).2 ⟨Or.inr hc, hr⟩))
    have hm'' : r ∉ ((trCS s₁ E θ).malErase mal u).parties ++
        ((trCS s₂ E θ).malErase mal u).parties := by
      rw [IStmt.parties_malErase, IStmt.parties_malErase]
      exact hm'
    refine ⟨fun hc => ?_, fun hc hi => ?_, fun p' hi => ?_⟩
    · simp only [RStmt.recvNext, ite_eq_right hpm] at hc
      obtain ⟨e1, e2⟩ := ih1 hc
      exact ⟨by simp only [trS, IStmt.malErase, hp, e1, hc₁, hc₂], e2⟩
    · simp only [RStmt.recvNext, ite_eq_right hpm] at hc
      simp only [RStmt.injFrom, ite_eq_right hpm] at hi
      obtain ⟨o', e1, e2⟩ := ih2 hc hi
      exact ⟨o', by simp only [trS, IStmt.malErase, IStmt.rstepWith, ite_eq_right hr, hm'',
        ite_false, rdelay, ite_true, e1, Option.map_some, hp, hc₁, hc₂], e2⟩
    · simp only [RStmt.injFrom, ite_eq_right hpm] at hi
      obtain ⟨l', v', hv, e1⟩ := ih3 p' hi
      exact ⟨l', v', hv, by simp only [trS, IStmt.malErase, IStmt.rstepWith, ite_eq_right hr, hm'',
        ite_false, rdelay, ite_true, e1, Option.map_some, hp, hc₁, hc₂]⟩
  | blk p x b lam alt un dv sv body s ihb ih =>
    intro E θ iq aq raq y hok h
    by_cases hd : r ∈ dv
    · rw [AsyncStepOK, ite_eq_left hd] at hok
      rw [RStmt.stepWith, ite_eq_left hd] at h
      simp only [noAns, Option.some.injEq] at h
      subst h
      refine ⟨fun _ => ⟨?_, rfl⟩, fun hc => by simp [RStmt.recvNext, hd] at hc,
        fun p' hi => by simp [RStmt.injFrom, hd] at hi⟩
      have hE : (fun q => (Function.update sv r (some (E r)) q).getD (E q)) =
          fun q => (sv q).getD (E q) := by
        funext q
        by_cases hq : q = r
        · subst hq; simp [hok]
        · simp [Function.update_of_ne hq]
      simp only [trS, Function.update_eq_self, hE]
    by_cases hu : r ∈ un
    · rw [RStmt.stepWith, ite_eq_right hd, ite_eq_left hu] at h
      simp at h
    by_cases hbd : r ∈ body.parties
    · rw [AsyncStepOK, ite_eq_right hd, ite_eq_right hu, ite_eq_left hbd] at hok
      obtain ⟨hsv, hok⟩ := hok
      rw [RStmt.stepWith, ite_eq_right hd, ite_eq_right hu, ite_eq_left hbd] at h
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ih1, ih2, ih3⟩ := ihb E θ iq aq raq z hok hz
      have hE : (fun q => (sv q).getD (Function.update E r z.2.1 q)) =
          fun q => (sv q).getD (E q) := by
        funext q
        by_cases hq : q = r
        · subst hq
          obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp hsv
          simp [hσ]
        · simp [Function.update_of_ne hq]
      refine ⟨fun hc => ?_, fun hc hi => ?_, fun p' hi => ?_⟩
      · simp only [RStmt.recvNext, hd, hu, hbd, ite_false, ite_true] at hc
        obtain ⟨e1, e2⟩ := ih1 hc
        exact ⟨by simp only [trS, IStmt.malErase, e1, hE], e2⟩
      · simp only [RStmt.recvNext, hd, hu, hbd, ite_false, ite_true] at hc
        simp only [RStmt.injFrom, hd, hu, hbd, ite_false, ite_true] at hi
        obtain ⟨o', e1, e2⟩ := ih2 hc hi
        have hmem := IStmt.mem_parties_of_rstepWith _ u w corrupt pc lab sl e1
        exact ⟨o', by simp only [trS, IStmt.malErase, IStmt.rstepWith, hmem, ite_true, e1,
          Option.map_some, hE], e2⟩
      · simp only [RStmt.injFrom, hd, hu, hbd, ite_false, ite_true] at hi
        obtain ⟨l', v', hv, e1⟩ := ih3 p' hi
        have hmem := IStmt.mem_parties_of_rstepWith _ u w corrupt pc lab sl e1
        exact ⟨l', v', hv, by simp only [trS, IStmt.malErase, IStmt.rstepWith, hmem, ite_true, e1,
          Option.map_some, hE]⟩
    rw [AsyncStepOK, ite_eq_right hd, ite_eq_right hu, ite_eq_right hbd] at hok
    rw [RStmt.stepWith, ite_eq_right hd, ite_eq_right hu, ite_eq_right hbd] at h
    simp only [Bool.true_or, ite_true] at h
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ih1, ih2, ih3⟩ := ih (fun q => (sv q).getD (E q)) θ iq aq raq z hok hz
    have hE : (fun q => (Function.update sv r none q).getD (Function.update E r z.2.1 q)) =
        Function.update (fun q => (sv q).getD (E q)) r z.2.1 := by
      funext q
      by_cases hq : q = r
      · subst hq; simp
      · simp [Function.update_of_ne hq]
    have hB := trS_update_not_mem (r := r) body E θ z.2.1 hbd
    have hBm : r ∉ ((trS body E θ).malErase mal u).parties := by
      rw [IStmt.parties_malErase]
      exact fun hc => hbd (trS_parties body E θ r hc)
    refine ⟨fun hc => ?_, fun hc hi => ?_, fun p' hi => ?_⟩
    · simp only [RStmt.recvNext, hd, hu, hbd, ite_false] at hc
      obtain ⟨e1, e2⟩ := ih1 hc
      exact ⟨by simp only [trS, IStmt.malErase, hE, hB, e1], e2⟩
    · simp only [RStmt.recvNext, hd, hu, hbd, ite_false] at hc
      simp only [RStmt.injFrom, hd, hu, hbd, ite_false] at hi
      obtain ⟨o', e1, e2⟩ := ih2 hc hi
      exact ⟨o', by simp only [trS, IStmt.malErase, IStmt.rstepWith, hBm, ite_false,
        Bool.true_or, ite_true, e1, Option.map_some, hE, hB], e2⟩
    · simp only [RStmt.injFrom, hd, hu, hbd, ite_false] at hi
      obtain ⟨l', v', hv, e1⟩ := ih3 p' hi
      exact ⟨l', v', hv, by simp only [trS, IStmt.malErase, IStmt.rstepWith, hBm, ite_false,
        Bool.true_or, ite_true, e1, Option.map_some, hE, hB]⟩

end StepLemma

/-! ### Auxiliary facts on the systems -/

/-- The input queue `hostQ` of a party equals `partyQ`. -/
theorem hostQ_eq_partyQ (inq : H → List LL.Val) (p : Party H K) :
    hostQ inq p = partyQ inq p := by
  cases p <;> rfl

/-- The queue update `setHostQ` equals `setPartyQ`. -/
theorem setHostQ_eq_setPartyQ [DecidableEq H] (inq : H → List LL.Val) (p : Party H K)
    (q : List LL.Val) : setHostQ inq p q = setPartyQ inq p q := by
  cases p <;> rfl

/-- Writing back the current input queue of a party leaves the queues unchanged. -/
theorem setPartyQ_partyQ_self [DecidableEq H] (inq : H → List LL.Val) (p : Party H K) :
    setPartyQ inq p (partyQ inq p) = inq := by
  cases p <;> simp [setPartyQ, partyQ]

/-- A step with an adversarial answer fails when the adversary supplies no value. -/
theorem stepWith_some_none [DecidableEq H] [DecidableEq K] (w : PartyCorruption H K)
    (corrupt : H → Bool) (pc : Party H K → Bool) (untr : Label H → Bool) (ov : Var → Bool)
    (hset : ∀ k p x l, w.setsAt untr ov k p x l = false) (cc : Bool) (r : Party H K)
    (v : LL.Val) (t : RStmt LL H K C) {mal : Party H K → Bool} :
    ∀ (ρ : Env LL) (q : List LL.Val) (aq : Party H K → List (DMsg LL H K)),
      RStmt.stepWith w corrupt pc untr ov mal cc r (some v) t ρ q aq = none := by
  induction t with
  | skip => intros; rfl
  | blk p x b lam alt un dv sv body s ihb ih =>
    intro ρ q aq
    simp only [RStmt.stepWith, noAns]
    split_ifs <;> simp [ihb, ih]
  | comm x l p p' c s ih =>
    intro ρ q aq
    simp only [RStmt.stepWith, delayR, noAns]
    split_ifs <;> (try split) <;> simp_all
  | _ =>
    intro ρ q aq
    simp only [RStmt.stepWith, delayR, noAns, bindAns, hset]
    split_ifs <;> (try split) <;> simp_all

/-- The reads of a choreography are allowed by `Rd`: a read of `y` by `z` needs `Rd y z`, and a
binding of `x` allows its members only (its binder, or the sender and the receiver of a
communication) in its scope. -/
def CStmt.NoFreeOut : CStmt LL H K C → (Var → Party H K → Prop) → Prop
  | .skip, _ => True
  | .letAt p x _ e s, Rd => (∀ y ∈ e.vars, Rd y p) ∧ s.NoFreeOut (Function.update Rd x (· = p))
  | .comm x _ p q _ s, Rd =>
      Rd x p ∧ s.NoFreeOut (Function.update Rd x fun z => z = p ∨ z = q)
  | .input x _ h s, Rd => s.NoFreeOut (Function.update Rd x (· = .host h))
  | .output x h s, Rd => Rd x (.host h) ∧ s.NoFreeOut Rd
  | .relabel p x _ _ y s, Rd => Rd y p ∧ s.NoFreeOut (Function.update Rd x (· = p))
  | .ite p x s₁ s₂ s, Rd => Rd x p ∧ s₁.NoFreeOut Rd ∧ s₂.NoFreeOut Rd ∧ s.NoFreeOut Rd

/-- The relation of `trC_eq_trCS` after a binding of `x` with members `M`, which contain the
parties `S` allowed to read `x` in its scope. -/
theorem rd_envsErase [DecidableEq H] [DecidableEq K] {E E' : Party H K → Env LL}
    {θ : Ovl LL H K} {Rd : Var → Party H K → Prop}
    (hE : ∀ p y, Rd y p → E' p y = (E p).ovl θ p y) (x : Var) (S : Party H K → Prop)
    (M : Party H K → Bool) (hS : ∀ z, S z → M z = true) :
    ∀ p y, Function.update Rd x S y p → envsErase E' x p y = (E p).ovl (ovSet θ x none M) p y := by
  intro p y hy
  by_cases hyx : y = x
  · subst hyx
    simp only [Function.update_self] at hy
    simp [envsErase, Env.erase, Env.ovl_ovSet_mem (hS p hy)]
  · simp only [Function.update_of_ne hyx] at hy
    simp [envsErase, Env.erase, hyx, Env.ovl_ovSet_of_ne hyx, hE p y hy]

/-- The erasure of `ChoreoReal` is that of `trCS` with the overlay applied to the
environments, when every read allowed by `Rd` sees the same value. -/
theorem trC_eq_trCS [DecidableEq H] [DecidableEq K] (s : CStmt LL H K C) :
    ∀ (E E' : Party H K → Env LL) (θ : Ovl LL H K) (Rd : Var → Party H K → Prop),
      (∀ p y, Rd y p → E' p y = (E p).ovl θ p y) → s.NoFreeOut Rd →
      trC s E' = trCS s E θ := by
  have hv : ∀ (E E' : Party H K → Env LL) (θ : Ovl LL H K) (Rd : Var → Party H K → Prop),
      (∀ p y, Rd y p → E' p y = (E p).ovl θ p y) → ∀ (p : Party H K) (e : Expr LL),
      (∀ y ∈ e.vars, Rd y p) → e.substEnv (E' p) = e.substEnv ((E p).ovl θ p) :=
    fun E E' θ Rd hE p e he => Expr.substEnv_congr e fun y hy => hE p y (he y hy)
  induction s with
  | skip => intros; rfl
  | ite p x s₁ s₂ s ih₁ ih₂ ih =>
    intro E E' θ Rd hE hN
    simp only [trC, trCS, hv E E' θ Rd hE p (.var x) (by simpa [Expr.vars] using hN.1),
      ih₁ E E' θ Rd hE hN.2.1, ih₂ E E' θ Rd hE hN.2.2.1, ih E E' θ Rd hE hN.2.2.2]
  | output x h s ih =>
    intro E E' θ Rd hE hN
    simp only [trC, trCS, hv E E' θ Rd hE _ (.var x) (by simpa [Expr.vars] using hN.1),
      ih E E' θ Rd hE hN.2]
  | letAt p x l e s ih =>
    intro E E' θ Rd hE hN
    simp only [trC, trCS, hv E E' θ Rd hE p e hN.1,
      ih E _ _ _ (rd_envsErase hE x _ (memOne p) (by simp [memOne])) hN.2]
  | comm x l p q c s ih =>
    intro E E' θ Rd hE hN
    simp only [trC, trCS, hv E E' θ Rd hE p (.var x) (by simpa [Expr.vars] using hN.1),
      ih E _ _ _ (rd_envsErase hE x _ (memPair p q) (by simp [memPair])) hN.2]
  | input x l h s ih =>
    intro E E' θ Rd hE hN
    simp only [trC, trCS, ih E _ _ _ (rd_envsErase hE x _ (memOne (.host h)) (by simp [memOne])) hN]
  | relabel p x l k y s ih =>
    intro E E' θ Rd hE hN
    simp only [trC, trCS, hv E E' θ Rd hE p (.var y) (by simpa [Expr.vars] using hN.1),
      ih E _ _ _ (rd_envsErase hE x _ (memOne p) (by simp [memOne])) hN.2]

/-! ### The simulator -/

/-- The state of the simulator `asyncSim`: its copy of the concurrent state and the pending
part of a forwarded event: a party whose step follows a forwarded adversarial value, with the
outputs of the copy, or no party, with outputs that follow those of the real choreography. -/
abbrev AsyncSt (LL : LocalLang) (H K C : Type) : Type :=
  ConcSt LL H K C × Option (Option (Party H K) × List (ConcOut LL H K C))

section Sim

variable (w : PartyCorruption H K) (corrupt malicious : H → Bool) (pc : Party H K → Bool)
  (untr : Label H → Bool) (mal : Party H K → Bool) [DecidableEq H] [DecidableEq K]

/-- The decision of the simulator on an event of the concurrent choreography, from its copy
`st` of the concurrent state, the malicious parties being `mal`: a step of a party that is a
real step is forwarded to the real choreography, with the observations of selections of the
copy (`selOuts`) pending; the reception at an honest party of the value at the head of the
adversary queue of a malicious sender is forwarded as that adversarial value for that party,
the step being pending with the outputs of the copy; the step of a stuck party, the reception
of an injected selection, a reception of a message or a selection, a delivery, a failed step
and an adversarial event are taken on the copy, with its outputs; an input is forwarded. -/
def asyncDecide (st : ConcSt LL H K C) :
    ConcEv LL H K → AsyncSt LL H K C × (IEv LL H K ⊕ List (ConcOut LL H K C))
  | .step p =>
      if st.stuck p || (CConf.injSel mal p st.conf).isSome then
        (((concStep w corrupt malicious pc untr mal st (.step p)).1, none),
          .inr (concStep w corrupt malicious pc untr mal st (.step p)).2)
      else
      match CConf.step w corrupt pc untr st.ov mal p none st.conf with
      | some (c', o) =>
          if st.conf.term.recvNext p then (({ st with conf := c', focus := some p }, none), .inr o)
          else
            match st.conf.term.injFrom mal p with
            | some q =>
                match st.conf.adq (q, p) with
                | (_, .inl v) :: _ =>
                    (({ st with conf := c', focus := some p }, some (some p, o)), .inl (.adv p v))
                | _ => (({ st with conf := c', focus := some p }, none), .inl (.step p))
            | none => (({ st with conf := c', focus := some p }, some (none, selOuts o)),
                .inl (.step p))
      | none => (({ st with focus := some p }, none), .inr [])
  | .ev (.inl (h, v)) =>
      (((concStep w corrupt malicious pc untr mal st (.ev (.inl (h, v)))).1, none),
        .inl (.inp h v))
  | e => (((concStep w corrupt malicious pc untr mal st e).1, none),
      .inr (concStep w corrupt malicious pc untr mal st e).2)

/-- The simulator of Lemma "async-to-original", the malicious parties being `mal`: a copy of
the concurrent choreography of `s` in `ρ`, run against the adversary, with the pending step of
a reception from a malicious sender; each step that is a real step is forwarded to the real
choreography, whose outputs it passes on without the observations of messages (`dropObs`),
followed by the selections the copy sends to corrupt targets (`selOuts`); a
reception from a malicious sender forwards the received value and then the step, and outputs
the outputs of the copy; receptions of messages and selections and deliveries are internal
steps with the outputs of the copy. The copy takes each input with its value (`asyncDecide` on
`.ev (.inl (h, v))` runs `concStep` on it), so the simulator reads honest inputs;
`asyncSimP` (`SecureSynthesis/ChoreoRealOpaque.lean`) is the opaque variant. -/
noncomputable def asyncSim (s : CStmt LL H K C) (ρ : Env LL) :
    MultiHybrid (AsyncSt LL H K C) (ConcEv LL H K)
      (List (ConcOut LL H K C)) (IEv LL H K) (List (ConcOut LL H K C)) where
  init := (concInit s ρ, none)
  fuel := 1
  start sp e := SPComp.pure (asyncDecide w corrupt malicious pc untr mal sp.1 e)
  resume sp o := SPComp.pure (match sp.2 with
    | some (some p, _) => (sp, .inl (.step p))
    | some (none, ex) => ((sp.1, none), .inr (dropObs mal pc o ++ ex))
    | none => (sp, .inr (dropObs mal pc o)))
  finish sp o := SPComp.pure (match sp.2 with
    | some (some _, oc) => ((sp.1, none), oc)
    | some (none, ex) => ((sp.1, none), dropObs mal pc o ++ ex)
    | none => (sp, dropObs mal pc o))
  start_noFail _ _ := CatCrypt.Crypto.SPComp.pure_noFail _
  resume_noFail _ _ := CatCrypt.Crypto.SPComp.pure_noFail _
  finish_noFail _ _ := CatCrypt.Crypto.SPComp.pure_noFail _

end Sim

/-! ### The realization -/

section Realize

variable (w : PartyCorruption H K) (corrupt malicious : H → Bool) (pc : Party H K → Bool)
  (untr : Label H → Bool) (mal : Party H K → Bool) (u : LL.Val) (lab : Var → Label H)
  (sl : Party H K → Label H) [DecidableEq H] [DecidableEq K] (s : CStmt LL H K C) (ρ : Env LL)

/-- The simulator over the real choreography after a decision that outputs. -/
theorem asyncSim_step_inr {sp : AsyncSt LL H K C}
    {sp' : AsyncSt LL H K C} {rc : IConf LL H K}
    {e : ConcEv LL H K} {o : List (ConcOut LL H K C)}
    (h : asyncDecide w corrupt malicious pc untr mal sp.1 e = (sp', .inr o)) :
    ((asyncSim w corrupt malicious pc untr mal s ρ).withSub
        (choreoRealSysWith mal u w corrupt pc lab sl s ρ)).step (sp, rc) e =
      SPComp.pure ((sp', rc), o) := by
  simp [MultiHybrid.withSub, asyncSim, h, MultiHybrid.drive, SPComp.pure_bind]

/-- The simulator over the real choreography after a decision that forwards an event, no step
being pending. -/
theorem asyncSim_step_inl {sp : AsyncSt LL H K C}
    {st' : ConcSt LL H K C} {rc : IConf LL H K} {e : ConcEv LL H K} {g : IEv LL H K}
    (h : asyncDecide w corrupt malicious pc untr mal sp.1 e = ((st', none), .inl g)) :
    ((asyncSim w corrupt malicious pc untr mal s ρ).withSub
        (choreoRealSysWith mal u w corrupt pc lab sl s ρ)).step (sp, rc) e =
      SPComp.pure (((st', none), (realEvStep (C := C) mal u w corrupt pc lab sl rc g).1),
        dropObs mal pc (realEvStep (C := C) mal u w corrupt pc lab sl rc g).2) := by
  simp [MultiHybrid.withSub, asyncSim, h, MultiHybrid.drive, SPComp.pure_bind,
    choreoRealSysWith, choreoRealSysOf]

/-- The simulator over the real choreography after a decision that forwards an event with the
outputs `ex` pending: the outputs of the real choreography without the observations of
messages, followed by `ex`. -/
theorem asyncSim_step_fwd {sp : AsyncSt LL H K C}
    {st' : ConcSt LL H K C} {rc : IConf LL H K} {e : ConcEv LL H K} {g : IEv LL H K}
    {ex : List (ConcOut LL H K C)}
    (h : asyncDecide w corrupt malicious pc untr mal sp.1 e = ((st', some (none, ex)), .inl g)) :
    ((asyncSim w corrupt malicious pc untr mal s ρ).withSub
        (choreoRealSysWith mal u w corrupt pc lab sl s ρ)).step (sp, rc) e =
      SPComp.pure (((st', none), (realEvStep (C := C) mal u w corrupt pc lab sl rc g).1),
        dropObs mal pc (realEvStep (C := C) mal u w corrupt pc lab sl rc g).2 ++ ex) := by
  simp [MultiHybrid.withSub, asyncSim, h, MultiHybrid.drive, SPComp.pure_bind,
    choreoRealSysWith, choreoRealSysOf]

/-- The simulator over the real choreography after a decision that forwards an event with the
step of the party `p` pending: the step follows, and the outputs are those of the copy. -/
theorem asyncSim_step_pend {sp : AsyncSt LL H K C}
    {st' : ConcSt LL H K C} {rc : IConf LL H K} {e : ConcEv LL H K} {g : IEv LL H K}
    {p : Party H K} {oc : List (ConcOut LL H K C)}
    (h : asyncDecide w corrupt malicious pc untr mal sp.1 e = ((st', some (some p, oc)), .inl g)) :
    ((asyncSim w corrupt malicious pc untr mal s ρ).withSub
        (choreoRealSysWith mal u w corrupt pc lab sl s ρ)).step (sp, rc) e =
      SPComp.pure (((st', none), (realEvStep (C := C) mal u w corrupt pc lab sl
        (realEvStep (C := C) mal u w corrupt pc lab sl rc g).1 (.step p)).1), oc) := by
  simp [MultiHybrid.withSub, asyncSim, h, MultiHybrid.drive, SPComp.pure_bind,
    choreoRealSysWith, choreoRealSysOf]

/-- The relation of the realization: the simulator holds the concurrent state and no pending
step, the real configuration holds its erasure under the empty overlay up to the expressions
of malicious parties, the input queues of the hosts that are not malicious and no adversarial
value, and the concurrent state satisfies the invariant `Inv`. -/
def AsyncRel (Inv : ConcSt LL H K C → Prop) (c : ConcSt LL H K C)
    (v : (AsyncSt LL H K C) × IConf LL H K) :
    Prop :=
  v.1 = (c, none) ∧
    v.2.term.malErase mal u = (trS c.conf.term c.conf.envs (fun _ => none)).malErase mal u ∧
    (∀ h, malicious h = false → v.2.inq h = c.conf.inq h) ∧ (∀ r, v.2.advq r = []) ∧ Inv c

omit [DecidableEq H] [DecidableEq K] in
/-- The input queue of an honest party in related configurations. -/
theorem hostQ_rel (hmalH : ∀ h, malicious h = true → mal (.host h) = true)
    {A B : H → List LL.Val} (hin : ∀ h, malicious h = false → A h = B h) {p : Party H K}
    (hp : mal p = false) : hostQ A p = partyQ B p := by
  cases p with
  | host h =>
    cases hm : malicious h
    · exact hin h hm
    · simp [hmalH h hm] at hp
  | ideal _ => rfl

omit [DecidableEq K] in
/-- The input queues after a step of an honest party in related configurations. -/
theorem setHostQ_rel {A B : H → List LL.Val} (hin : ∀ h, malicious h = false → A h = B h)
    (p : Party H K) (q : List LL.Val) :
    ∀ h, malicious h = false → setHostQ A p q h = setPartyQ B p q h := by
  intro h hh
  cases p with
  | host h' =>
    by_cases e : h = h'
    · subst e; simp [setHostQ, setPartyQ]
    · simp [setHostQ, setPartyQ, Function.update_of_ne e, hin h hh]
  | ideal _ => exact hin h hh

/-- The step of a stuck party, or the reception of an injected selection, leaves the residual,
the environments and the input queues unchanged. -/
theorem concStep_stuck_conf {c : ConcSt LL H K C} {p : Party H K}
    (h : (c.stuck p || (CConf.injSel mal p c.conf).isSome) = true) :
    (concStep w corrupt malicious pc untr mal c (.step p)).1.conf.term = c.conf.term ∧
      (concStep w corrupt malicious pc untr mal c (.step p)).1.conf.envs = c.conf.envs ∧
      (concStep w corrupt malicious pc untr mal c (.step p)).1.conf.inq = c.conf.inq := by
  simp only [concStep]
  cases hs : c.stuck p
  · simp only [Bool.false_eq_true, ite_false]
    cases hj : CConf.injSel mal p c.conf with
    | none => simp [hs, hj] at h
    | some y => exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- One event from related states: the concurrent choreography and the simulator over the real
choreography give equal outputs and related states. -/
theorem async_step_rel (hset : ∀ ov k p x l, w.setsAt untr ov k p x l = false)
    (hmalH : ∀ h, malicious h = true → mal (.host h) = true)
    (hmc : ∀ z, mal z = true → pc z = true) (Inv : ConcSt LL H K C → Prop)
    (hpres : ∀ c e, Inv c → Inv (concStep w corrupt malicious pc untr mal c e).1)
    (hok : ∀ c r, Inv c → mal r = false →
      AsyncStepOK mal u lab r c.conf.term c.conf.envs (fun _ => none))
    (c : ConcSt LL H K C) (rc : IConf LL H K) (e : ConcEv LL H K)
    (hR : AsyncRel malicious mal u Inv c ((c, none), rc)) :
    ∃ v, ((asyncSim w corrupt malicious pc untr mal s ρ).withSub
        (choreoRealSysWith mal u w corrupt pc lab sl s ρ)).step ((c, none), rc) e =
      SPComp.pure (v, (concStep w corrupt malicious pc untr mal c e).2) ∧
      AsyncRel malicious mal u Inv (concStep w corrupt malicious pc untr mal c e).1 v := by
  obtain ⟨-, hterm, hinq, hadv, hI⟩ := hR
  dsimp only at hterm hinq hadv
  have hI' := hpres c e hI
  cases e with
  | step p =>
    by_cases hsk : (c.stuck p || (CConf.injSel mal p c.conf).isSome) = true
    · have hd : asyncDecide w corrupt malicious pc untr mal c (.step p) =
          (((concStep w corrupt malicious pc untr mal c (.step p)).1, none),
            .inr (concStep w corrupt malicious pc untr mal c (.step p)).2) := by
        simp only [asyncDecide, hsk, ite_true]
      rw [asyncSim_step_inr w corrupt malicious pc untr mal u lab sl s ρ hd]
      obtain ⟨h1, h2, h3⟩ := concStep_stuck_conf w corrupt malicious pc untr mal hsk
      exact ⟨_, rfl, rfl, by rw [h1, h2]; exact hterm,
        fun h hh => by rw [h3]; exact hinq h hh, hadv, hI'⟩
    have hst : c.stuck p = false := by
      cases h : c.stuck p
      · rfl
      · simp [h] at hsk
    have hjs : CConf.injSel mal p c.conf = none := by
      cases h : CConf.injSel mal p c.conf
      · rfl
      · simp [h] at hsk
    cases hcs : CConf.step w corrupt pc untr c.ov mal p none c.conf with
    | none =>
      have hd : asyncDecide w corrupt malicious pc untr mal c (.step p) =
          (({ c with focus := some p }, none), .inr []) := by
        simp [asyncDecide, hcs, hst, hjs]
      have hc : concStep w corrupt malicious pc untr mal c (.step p) =
          ({ c with focus := some p }, []) := by simp [concStep, hcs, hst, hjs]
      rw [asyncSim_step_inr w corrupt malicious pc untr mal u lab sl s ρ hd, hc]
      rw [hc] at hI'
      exact ⟨_, rfl, rfl, hterm, hinq, hadv, hI'⟩
    | some co =>
      have hpm : mal p = false := by
        cases hm : mal p
        · rfl
        · simp [CConf.stepWith_of_mal w corrupt pc untr c.ov mal hm] at hcs
      obtain ⟨y, hy, hco⟩ := Option.map_eq_some_iff.mp
        (by simpa only [CConf.step, CConf.stepWith, hpm, Bool.false_eq_true, ite_false] using hcs)
      subst hco
      have hc : concStep w corrupt malicious pc untr mal c (.step p) =
          ({ c with focus := some p, conf := ⟨y.1, Function.update c.conf.envs p y.2.1,
              setPartyQ c.conf.inq p y.2.2.1, setRcvQ c.conf.adq p y.2.2.2.1⟩ },
            y.2.2.2.2) := by
        simp [concStep, hcs, hst, hjs]
      rw [hc] at hI'
      rw [hc]
      have hq : hostQ rc.inq p = partyQ c.conf.inq p := hostQ_rel malicious mal hmalH hinq hpm
      obtain ⟨ih1, ih2, ih3⟩ := conc_step_tr w corrupt pc untr c.ov mal u lab sl
        (fun k q x l _ => hset c.ov k q x l) hmc hpm c.conf.term c.conf.envs (fun _ => none)
        (partyQ c.conf.inq p) [] (rcvQ c.conf.adq p) y (hok c p hI hpm) hy
      cases hrn : c.conf.term.recvNext p
      · cases hif : c.conf.term.injFrom mal p with
        | none =>
          obtain ⟨o', e1, e2⟩ := ih2 hrn hif
          have hd : asyncDecide w corrupt malicious pc untr mal c (.step p) =
              (({ c with focus := some p, conf := ⟨y.1, Function.update c.conf.envs p y.2.1,
                setPartyQ c.conf.inq p y.2.2.1, setRcvQ c.conf.adq p y.2.2.2.1⟩ },
                some (none, selOuts y.2.2.2.2)), .inl (.step p)) := by
            simp [asyncDecide, hcs, hrn, hif, hst, hjs]
          rw [asyncSim_step_fwd w corrupt malicious pc untr mal u lab sl s ρ hd]
          obtain ⟨T, hT, hTe⟩ := IStmt.rstepWith_of_malErase mal u w corrupt pc lab sl hterm e1
          have hre : realEvStep (C := C) mal u w corrupt pc lab sl rc (.step p) =
              (⟨T, setHostQ rc.inq p y.2.2.1, Function.update rc.advq p []⟩, o') := by
            simp only [realEvStep, IConf.rstepWith, hq, hadv p, hT, Option.map_some,
              Option.getD_some]
          rw [hre, e2]
          refine ⟨_, rfl, rfl, hTe, setHostQ_rel malicious hinq p _, fun r' => ?_, hI'⟩
          by_cases hr' : r' = p
          · subst hr'; simp
          · simp [Function.update_of_ne hr', hadv r']
        | some q =>
          obtain ⟨l', v, hv, e1⟩ := ih3 q hif
          obtain ⟨vs, hvs⟩ : ∃ vs, c.conf.adq (q, p) = (l', .inl v) :: vs := by
            simp only [rcvQ] at hv
            cases ha : c.conf.adq (q, p) with
            | nil => simp [ha] at hv
            | cons a vs =>
              simp only [ha, List.head?_cons, Option.some.injEq] at hv
              exact ⟨vs, by rw [hv]⟩
          have hd : asyncDecide w corrupt malicious pc untr mal c (.step p) =
              (({ c with focus := some p, conf := ⟨y.1, Function.update c.conf.envs p y.2.1,
                setPartyQ c.conf.inq p y.2.2.1, setRcvQ c.conf.adq p y.2.2.2.1⟩ },
                some (some p, y.2.2.2.2)), .inl (.adv p v)) := by
            simp [asyncDecide, hcs, hrn, hif, hvs, hst, hjs]
          rw [asyncSim_step_pend w corrupt malicious pc untr mal u lab sl s ρ hd]
          obtain ⟨T, hT, hTe⟩ := IStmt.rstepWith_of_malErase mal u w corrupt pc lab sl hterm e1
          have hre : realEvStep (C := C) mal u w corrupt pc lab sl
              (realEvStep (C := C) mal u w corrupt pc lab sl rc (.adv p v)).1 (.step p) =
              (⟨T, setHostQ rc.inq p y.2.2.1,
                Function.update (Function.update rc.advq p [v]) p []⟩, []) := by
            simp only [realEvStep, IConf.addAdv, IConf.rstepWith, hq, hadv p, List.nil_append,
              Function.update_self, hT, Option.map_some, Option.getD_some]
          rw [hre]
          refine ⟨_, rfl, rfl, hTe, setHostQ_rel malicious hinq p _, fun r' => ?_, hI'⟩
          by_cases hr' : r' = p
          · subst hr'; simp
          · simp [Function.update_of_ne hr', hadv r']
      · obtain ⟨e1, e2⟩ := ih1 hrn
        have hd : asyncDecide w corrupt malicious pc untr mal c (.step p) =
            (({ c with focus := some p, conf := ⟨y.1, Function.update c.conf.envs p y.2.1,
              setPartyQ c.conf.inq p y.2.2.1, setRcvQ c.conf.adq p y.2.2.2.1⟩ }, none),
              .inr y.2.2.2.2) := by
          simp [asyncDecide, hcs, hrn, hst, hjs]
        rw [asyncSim_step_inr w corrupt malicious pc untr mal u lab sl s ρ hd]
        refine ⟨_, rfl, rfl, by rw [hterm, e1], ?_, hadv, hI'⟩
        intro h hh
        simp only [hinq h hh, e2, setPartyQ_partyQ_self]
  | ev a =>
    rcases a with ⟨h, v⟩ | a
    · have hd : asyncDecide w corrupt malicious pc untr mal c (.ev (.inl (h, v))) =
          (((concStep w corrupt malicious pc untr mal c (.ev (.inl (h, v)))).1, none),
            .inl (.inp h v)) := rfl
      rw [asyncSim_step_inl w corrupt malicious pc untr mal u lab sl s ρ hd]
      refine ⟨(((concStep w corrupt malicious pc untr mal c (.ev (.inl (h, v)))).1, none),
        (realEvStep (C := C) mal u w corrupt pc lab sl rc (.inp h v)).1), ?_, rfl,
        ?_, ?_, ?_, hI'⟩
      · simp [realEvStep, concStep, dropObs]
      · simpa [realEvStep, concStep, IConf.addInp] using hterm
      · intro h' hh'
        by_cases e : h' = h
        · subst e
          simp [realEvStep, concStep, IConf.addInp, concEnqueue, hh', hinq h' hh']
        · simp only [realEvStep, concStep, IConf.addInp, concEnqueue, Function.update_of_ne e,
            hinq h' hh']
          split_ifs <;> simp [Function.update_of_ne e]
      · simpa [realEvStep, IConf.addInp] using hadv
    · have hd : asyncDecide w corrupt malicious pc untr mal c (.ev (.inr a)) =
          (((concStep w corrupt malicious pc untr mal c (.ev (.inr a))).1, none),
            .inr (concStep w corrupt malicious pc untr mal c (.ev (.inr a))).2) := by
        cases a <;> rfl
      rw [asyncSim_step_inr w corrupt malicious pc untr mal u lab sl s ρ hd]
      have hconf :
          (concStep w corrupt malicious pc untr mal c (.ev (.inr a))).1.conf.term =
            c.conf.term ∧
          (concStep w corrupt malicious pc untr mal c (.ev (.inr a))).1.conf.envs =
            c.conf.envs ∧
          ∀ h, malicious h = false →
            (concStep w corrupt malicious pc untr mal c (.ev (.inr a))).1.conf.inq h =
              c.conf.inq h := by
        cases a with
        | advValue v =>
          have hst : concStep w corrupt malicious pc untr mal c (.ev (.inr (.advValue v))) =
              (c, []) := by
            simp only [concStep]
            split
            · rfl
            · rw [show CConf.step w corrupt pc untr c.ov mal _ (some v) c.conf = none by
                simp only [CConf.step, CConf.stepWith]
                split_ifs
                · rfl
                · simp [stepWith_some_none w corrupt pc untr c.ov (hset c.ov)]]
          simp [hst]
        | advInput h v =>
          refine ⟨rfl, rfl, fun h' hh' => ?_⟩
          simp only [concStep, concEnqueue]
          split_ifs with hm
          · rw [Function.update_of_ne]
            rintro rfl
            simp [hm] at hh'
          · rfl
        | activate ov => simp [concStep, concEnqueue]
      refine ⟨_, rfl, rfl, by rw [hconf.1, hconf.2.1]; exact hterm,
        fun h hh => by rw [hconf.2.2 h hh]; exact hinq h hh, hadv, hI'⟩
  | deliver a b =>
    have hd : asyncDecide w corrupt malicious pc untr mal c (.deliver a b) =
        (((concStep w corrupt malicious pc untr mal c (.deliver a b)).1, none),
          .inr (concStep w corrupt malicious pc untr mal c (.deliver a b)).2) := rfl
    rw [asyncSim_step_inr w corrupt malicious pc untr mal u lab sl s ρ hd]
    refine ⟨_, rfl, rfl, ?_, ?_, hadv, hI'⟩
    · cases hdt : c.conf.term.deliverTo a b with
      | none => simp [concStep, hdt, hterm]
      | some z => simp [concStep, hdt, hterm, trS_deliverTo hdt]
    · intro h hh
      cases hdt : c.conf.term.deliverTo a b with
      | none => simp [concStep, hdt, hinq h hh]
      | some z => simp [concStep, hdt, hinq h hh]
  | read a b =>
    have hd : asyncDecide w corrupt malicious pc untr mal c (.read a b) =
        (((concStep w corrupt malicious pc untr mal c (.read a b)).1, none),
          .inr (concStep w corrupt malicious pc untr mal c (.read a b)).2) := rfl
    rw [asyncSim_step_inr w corrupt malicious pc untr mal u lab sl s ρ hd]
    refine ⟨_, rfl, rfl, ?_, ?_, hadv, hI'⟩
    · cases hdt : c.conf.term.deliverTo a b with
      | none => simp [concStep, hdt, hterm]
      | some z =>
        simp only [concStep, hdt]
        split_ifs
        · simp [hterm, trS_deliverTo hdt]
        · simp [hterm]
    · intro h hh
      cases hdt : c.conf.term.deliverTo a b with
      | none => simp [concStep, hdt, hinq h hh]
      | some z =>
        simp only [concStep, hdt]
        split_ifs <;> simp [hinq h hh]
  | inject a b v =>
    have hd : asyncDecide w corrupt malicious pc untr mal c (.inject a b v) =
        (((concStep w corrupt malicious pc untr mal c (.inject a b v)).1, none),
          .inr (concStep w corrupt malicious pc untr mal c (.inject a b v)).2) :=
      rfl
    rw [asyncSim_step_inr w corrupt malicious pc untr mal u lab sl s ρ hd]
    refine ⟨_, rfl, rfl, ?_, ?_, hadv, hI'⟩
    · simp only [concStep]
      split_ifs <;> exact hterm
    · intro h hh
      simp only [concStep]
      split_ifs <;> exact hinq h hh

/-- **Async to original** (Acay et al., Lemma "async-to-original", §VII), under an invariant:
when the adversary supplies no value, every malicious host is a malicious party, every
malicious party is corrupt, and an invariant `Inv` of the concurrent choreography with the
malicious parties `mal` that holds initially and is preserved by every event gives the
conditions `AsyncStepOK` of every honest party, the concurrent choreography realizes the
simulator `asyncSim` over the real choreography of `s` with the same malicious parties at
distance `0`. The simulator `asyncSim` reads the honest inputs, so the statement is a
realization and not a UC simulation; `conc_realizesSim_realP`
(`SecureSynthesis/CoreSimulator.lean`) states the link, under further hypotheses, behind
the opaque `asyncSimP`. -/
theorem conc_realizes_real_of_inv (hset : ∀ ov k p x l, w.setsAt untr ov k p x l = false)
    (hmalH : ∀ h, malicious h = true → mal (.host h) = true)
    (hmc : ∀ z, mal z = true → pc z = true) (Inv : ConcSt LL H K C → Prop)
    (hN : s.NoFreeOut fun _ _ => True) (hinit : Inv (concInit s ρ))
    (hpres : ∀ c e, Inv c → Inv (concStep w corrupt malicious pc untr mal c e).1)
    (hok : ∀ c r, Inv c → mal r = false →
      AsyncStepOK mal u lab r c.conf.term c.conf.envs (fun _ => none)) :
    CatCrypt.Crypto.UCTransparent.Realizes
      (choreoConcSysWith w corrupt malicious pc untr mal s ρ)
      ((asyncSim w corrupt malicious pc untr mal s ρ).withSub
        (choreoRealSysWith mal u w corrupt pc lab sl s ρ)) (fun _ _ => 0) := by
  refine CatCrypt.Crypto.UCTransparent.realizes_zero_of_stepRel _ _
    (fun c v => AsyncRel malicious mal u Inv c v) ?_ ?_
  · refine ⟨rfl, ?_, fun _ _ => rfl, fun _ => rfl, hinit⟩
    simp only [MultiHybrid.withSub, choreoRealSysWith, choreoRealSysOf, IConf.init, concInit,
      choreoConcSysWith, trS_ofC]
    exact congrArg (IStmt.malErase mal u) (trC_eq_trCS s (fun _ => ρ) (fun _ => ρ)
      (fun _ => none) (fun _ _ => True) (fun p y _ => by rw [Env.ovl_empty]) hN)
  · rintro c ⟨c', rc⟩ e hR
    obtain ⟨hc, hR'⟩ := hR
    dsimp only at hc
    subst hc
    obtain ⟨v, h1, h2⟩ := async_step_rel w corrupt malicious pc untr mal u lab sl s ρ hset
      hmalH hmc Inv hpres hok _ rc e ⟨rfl, hR'⟩
    exact ⟨_, v, _, rfl, h1, h2⟩

end Realize

end CatCrypt.SecureSynthesis
