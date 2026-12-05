/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.TypeSound
public import CatCryptCore.GameLang.Pass.Simplify
public import CatCryptCore.GameLang.Pass.Exact

/-!
# `simplify` at rules sound at well-typed instances

A rewrite rule of `simplify` sound at every environment (`Rule S`, `GameLang/Pass/Simplify.lean`)
cannot state a rule whose right side is a bare metavariable, such as `encOk(mkChal(b, k, c)) → b`:
at an environment where `b` reads a key, the left side is a Boolean and the right side a key. A
typed rule (`Rule S Rule.SoundTyped`) is sound at the instances that matching produces at a
well-typed term: at every binding `θ` of its metavariables under which the instance of the left
side has a type and defined reads at a well-typed environment, and the premises hold at the
environment of the instance, the instance of the right side has the same type and defined reads,
and the two instances have equal values. The bindings are then bindings to typed terms with
defined reads, the subterms of the typed left side.

Rewriting by typed rules keeps the type, the definedness and the value of a typed term with
defined reads at a well-typed environment where the facts hold (`Exp.typed_rw`, an instance of
`Exp.rw_inv`). A run of a well-typed body reads only defined terms at well-typed memories, so
`simplify` at typed rules is simulated on the runs of a well-formed game, whose memories stay well
typed (`Body.typed_sim_simp`), and a game and the game `simplify` returns at typed rules are
indistinguishable at bound `0` when the encoded arguments are sized and typed, the initial values
of the cells read no cell, and the rewriting keeps the guards (`simplify_sound_typed`).

The guards are a hypothesis: a guard is read against the memory with the draws of the first
activation undefined, so its reads need not be defined, and a typed rule need not keep its value.

## Main results

* `Rule.SoundTyped`, `Rule.soundTyped`, `Rule.SoundTyped.eval_inst` — soundness of rules at
  well-typed instances, implied by soundness at every environment for rules that keep the type and
  the definedness of their instances; the values of the instances of the two sides.
* `Rule.typed_apply?`, `RuleSet.typed_step`, `Exp.typed_mapArgs`, `Exp.typed_rw`,
  `Exp.typed_evalList_rw` — rewriting by typed rules keeps types, definedness and values.
* `Body.typed_sim_simp`, `Branches.typed_sim_simp` — the simulation of `simplify` at typed rules on
  the runs of well-typed bodies.
* `sim_bind_same_of_safe` — simulation of two programs with a common safe prefix.
* `Pkg.mapGuard_mapBody`, `simplify_sound_typed` — soundness of `simplify` at typed rules.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent

variable {S : CvSig} {I : CvIface}

/-! ## Rules sound at well-typed instances -/

/-- **Soundness of a rule at well-typed instances.** At every binding `θ` of the metavariables
under which the instance of the left side has a type under `T` and defined reads at an environment
well typed under `T`, where the premises hold at the environment of the instance, the instance of
the right side has that type and defined reads, and the two instances have equal values. -/
def Rule.SoundTyped (lhs rhs : Exp S) (prem : PathFacts S) : Prop :=
  ∀ (T : TyEnv S) (e : ExpEnv S) (θ : List (Var × Exp S)) (t : S.Ty), e.WellTyped T →
    Exp.HasTy T (lhs.inst θ) t → (lhs.inst θ).Defd e → prem.Holds (e.inst θ) →
    Exp.HasTy T (rhs.inst θ) t ∧ (rhs.inst θ).Defd e ∧ (lhs.inst θ).eval e = (rhs.inst θ).eval e

/-- A rule sound at every environment whose instances keep their type and their definedness is
sound at well-typed instances. -/
theorem Rule.soundTyped (r : Rule S)
    (hty : ∀ (T : TyEnv S) (θ : List (Var × Exp S)) (t : S.Ty), Exp.HasTy T (r.lhs.inst θ) t →
      Exp.HasTy T (r.rhs.inst θ) t)
    (hdef : ∀ (e : ExpEnv S) (θ : List (Var × Exp S)), (r.lhs.inst θ).Defd e →
      (r.rhs.inst θ).Defd e) :
    Rule.SoundTyped r.lhs r.rhs r.prem := fun T e θ t _ ht hd hp =>
  ⟨hty T θ t ht, hdef e θ hd, by rw [Exp.eval_inst, Exp.eval_inst]; exact r.sound _ hp⟩

/-- **A rule sound at well-typed instances at the bindings of a match.** At a binding under which
the instance of the left side has a type and defined reads at a well-typed environment, and the
premises hold at the environment of the instance, the two instances have equal values. -/
theorem Rule.SoundTyped.eval_inst {lhs rhs : Exp S} {prem : PathFacts S}
    (hr : Rule.SoundTyped lhs rhs prem) {T : TyEnv S} {e : ExpEnv S} (he : e.WellTyped T)
    (θ : List (Var × Exp S)) {t : S.Ty} (ht : Exp.HasTy T (lhs.inst θ) t)
    (hd : (lhs.inst θ).Defd e) (hp : prem.Holds (e.inst θ)) :
    (lhs.inst θ).eval e = (rhs.inst θ).eval e :=
  (hr T e θ t he ht hd hp).2.2

/-! ## Rewriting by typed rules -/

section Rewrite

variable {T : TyEnv S} {e : ExpEnv S} {F : PathFacts S} {R : RuleSet S Rule.SoundTyped}

/-- **A rewrite at the root by a typed rule** keeps the type, the definedness and the value of a
typed term with defined reads, at a well-typed environment where the facts hold. -/
theorem Rule.typed_apply? (he : e.WellTyped T) (hF : F.Holds e) (r : Rule S Rule.SoundTyped)
    {t t' : Exp S} (h : r.apply? R F t = some t') {τ : S.Ty} (ht : Exp.HasTy T t τ)
    (hd : t.Defd e) : Exp.HasTy T t' τ ∧ t'.Defd e ∧ t'.eval e = t.eval e := by
  unfold Rule.apply? at h
  split at h
  · rename_i θ _
    split_ifs at h with hc
    cases h
    obtain ⟨rfl, hc⟩ := hc
    obtain ⟨h₁, h₂, h₃⟩ := r.sound T e θ τ he ht hd fun pb hpb => by
      rw [← Exp.eval_inst]
      exact R.knows_sound hF (List.all_eq_true.1 hc pb hpb)
    exact ⟨h₁, h₂, h₃.symm⟩
  · cases h

/-- A rewrite at the root by a typed rule set keeps the type, the definedness and the value of a
typed term with defined reads. -/
theorem RuleSet.typed_step (he : e.WellTyped T) (hF : F.Holds e) {t t' : Exp S}
    (h : R.step F t = some t') {τ : S.Ty} (ht : Exp.HasTy T t τ) (hd : t.Defd e) :
    Exp.HasTy T t' τ ∧ t'.Defd e ∧ t'.eval e = t.eval e := by
  obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some h
  exact r.typed_apply? he hF hr ht hd

section MapArgs

variable {g : Exp S → Exp S}
  (hg : ∀ (u : Exp S) (τ : S.Ty), Exp.HasTy T u τ → u.Defd e →
    Exp.HasTy T (g u) τ ∧ (g u).Defd e ∧ (g u).eval e = u.eval e)
include hg

/-- Mapping a list of typed terms with defined reads by a map that keeps the type, the
definedness and the value of such terms keeps their types, definedness and values. -/
theorem Exp.typed_mapList : ∀ (ms : List (Exp S)) (ts : List S.Ty), Exp.HasTyList T ms ts →
    Exp.DefdList e ms →
      Exp.HasTyList T (ms.map g) ts ∧ Exp.DefdList e (ms.map g) ∧
        Exp.evalList e (ms.map g) = Exp.evalList e ms
  | [], _, h, _ => by
    cases h
    exact ⟨.nil, trivial, rfl⟩
  | m :: ms, _, h, hd => by
    cases h with
    | cons hm hms =>
      obtain ⟨h₁, h₂, h₃⟩ := hg m _ hm hd.1
      obtain ⟨h₄, h₅, h₆⟩ := Exp.typed_mapList ms _ hms hd.2
      exact ⟨.cons h₁ h₄, ⟨h₂, h₅⟩, by simp only [List.map_cons, Exp.evalList, h₃, h₆]⟩

/-- Mapping the arguments of a typed term with defined reads by a map that keeps the type, the
definedness and the value of such terms keeps its type, definedness and value. -/
theorem Exp.typed_mapArgs : ∀ (t : Exp S) (τ : S.Ty), Exp.HasTy T t τ → t.Defd e →
    Exp.HasTy T (t.mapArgs g) τ ∧ (t.mapArgs g).Defd e ∧ (t.mapArgs g).eval e = t.eval e
  | .var x ix, τ, ht, hd => by
    cases ht with
    | var hix hx =>
      obtain ⟨h₁, h₂, h₃⟩ := Exp.typed_mapList hg ix _ hix hd.1
      refine ⟨.var (by rw [List.length_map]; exact h₁) hx, ⟨h₂, ?_⟩, ?_⟩
      · rw [h₃]
        exact hd.2
      · simp only [Exp.mapArgs, Exp.eval, h₃]
  | .idx _, _, ht, hd => ⟨ht, hd, rfl⟩
  | .cell _, _, ht, hd => ⟨ht, hd, rfl⟩
  | .isDef x ix, τ, ht, hd => by
    cases ht with
    | isDef hix =>
      obtain ⟨h₁, h₂, h₃⟩ := Exp.typed_mapList hg ix _ hix hd
      refine ⟨.isDef (by rw [List.length_map]; exact h₁), h₂, ?_⟩
      simp only [Exp.mapArgs, Exp.eval, h₃]
  | .app f args, τ, ht, hd => by
    cases ht with
    | app hargs =>
      obtain ⟨h₁, h₂, h₃⟩ := Exp.typed_mapList hg args _ hargs hd
      refine ⟨.app h₁, h₂, ?_⟩
      simp only [Exp.mapArgs, Exp.eval, h₃]

end MapArgs

/-- **Rewriting by typed rules keeps the type, the definedness and the value of a term** with
defined reads, at a well-typed environment where the facts hold: the instance of `Exp.rw_inv` at
the invariant of typed terms with defined reads. -/
theorem Exp.typed_rw (he : e.WellTyped T) (hF : F.Holds e) (n : ℕ) (t : Exp S) (τ : S.Ty)
    (ht : Exp.HasTy T t τ) (hd : t.Defd e) :
    Exp.HasTy T (Exp.rw R F n t) τ ∧ (Exp.rw R F n t).Defd e ∧
      (Exp.rw R F n t).eval e = t.eval e := by
  obtain ⟨-, hQ⟩ := Exp.rw_inv (R := R) (F := F)
    (fun t => (∃ τ, Exp.HasTy T t τ) ∧ t.Defd e)
    (fun t u => (∀ τ, Exp.HasTy T t τ → Exp.HasTy T u τ) ∧ (t.Defd e → u.Defd e) ∧
      u.eval e = t.eval e)
    (fun _ => ⟨fun _ h => h, fun h => h, rfl⟩)
    (fun h₁ h₂ => ⟨fun τ h => h₂.1 τ (h₁.1 τ h), fun h => h₂.2.1 (h₁.2.1 h), h₂.2.2.trans h₁.2.2⟩)
    (fun hV hs => by
      obtain ⟨⟨τ, ht⟩, hd⟩ := hV
      obtain ⟨h₁, h₂, h₃⟩ := R.typed_step he hF hs ht hd
      exact ⟨⟨⟨τ, h₁⟩, h₂⟩, fun τ' ht' => (R.typed_step he hF hs ht' hd).1, fun _ => h₂, h₃⟩)
    (fun g t hV hg => by
      obtain ⟨⟨τ, ht⟩, hd⟩ := hV
      have hg' : ∀ (u : Exp S) (τ : S.Ty), Exp.HasTy T u τ → u.Defd e →
          Exp.HasTy T (g u) τ ∧ (g u).Defd e ∧ (g u).eval e = u.eval e := fun u τ hu hdu =>
        ⟨(hg ⟨⟨τ, hu⟩, hdu⟩).2.1 τ hu, (hg ⟨⟨τ, hu⟩, hdu⟩).2.2.1 hdu, (hg ⟨⟨τ, hu⟩, hdu⟩).2.2.2⟩
      obtain ⟨h₁, h₂, h₃⟩ := Exp.typed_mapArgs hg' t τ ht hd
      exact ⟨⟨⟨τ, h₁⟩, h₂⟩, fun τ' ht' => (Exp.typed_mapArgs hg' t τ' ht' hd).1, fun _ => h₂, h₃⟩)
    n ⟨⟨τ, ht⟩, hd⟩
  exact ⟨hQ.1 τ ht, hQ.2.1 hd, hQ.2.2⟩

/-- Rewriting by typed rules keeps the values of a list of typed terms with defined reads. -/
theorem Exp.typed_evalList_rw (he : e.WellTyped T) (hF : F.Holds e) (n : ℕ) :
    ∀ (ms : List (Exp S)), (∀ m ∈ ms, ∃ τ, Exp.HasTy T m τ) → Exp.DefdList e ms →
      Exp.evalList e (ms.map (Exp.rw R F n)) = Exp.evalList e ms
  | [], _, _ => rfl
  | m :: ms, hty, hd => by
    obtain ⟨τ, hm⟩ := hty m List.mem_cons_self
    simp only [List.map_cons, Exp.evalList, (Exp.typed_rw he hF n m τ hm hd.1).2.2,
      Exp.typed_evalList_rw he hF n ms (fun m' hm' => hty m' (List.mem_cons_of_mem _ hm')) hd.2]

end Rewrite

/-- The terms of a typed list have types. -/
theorem Exp.HasTyList.exists_hasTy {T : TyEnv S} :
    ∀ {ms : List (Exp S)} {ts : List S.Ty}, Exp.HasTyList T ms ts → ∀ m ∈ ms, ∃ t, Exp.HasTy T m t
  | [], _, _, _, hm => by cases hm
  | _ :: _, _, .cons h hs, m, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨_, h⟩
    · exact hs.exists_hasTy m hm

/-! ## Simulation of `simplify` at typed rules -/

section SimTyped

variable (ρ : ParamVal) (R : RuleSet S Rule.SoundTyped) (n : ℕ) {T : TyEnv S}

mutual

/-- **Simulation of `simplify` at typed rules in a well-typed body**, from equal states with a
well-typed memory where the facts hold, on a run that reads only defined terms. -/
theorem Body.typed_sim_simp (TS : S.Typed) (ι : IdxEnv) :
    ∀ (b : Body S (ImpSig.empty S)) (F : PathFacts S) (s : HSt S) {post : Out S → HSt S → Prop},
      b.WellTyped T → s.1.WellTyped T → F.Holds (s.1.env ι) →
      Prog.Safe (memH ρ) CvOp.ReadsDefd post (b.lower ρ ι) s →
      Sim ρ id id (b.lower ρ ι) ((b.simp R n F).lower ρ ι) s s
  | .ret ms _, F, s, _, hw, hs, hF, hS =>
    sim_read (Exp.typed_evalList_rw (Mem.env_wellTyped hs ι) hF n ms hw hS.1) (sim_pure _ rfl rfl)
  | .yield, _, _, _, _, _, _, _ => sim_pure _ rfl rfl
  | .abort _, _, _, _, _, _, _, _ => sim_event (sim_pure _ rfl rfl)
  | .sample x t k, F, s, _, hw, hs, hF, hS => sim_sample fun v hv => by
    refine sim_write (Body.typed_sim_simp TS ι k _ _ hw.2 ?_
      (PathFacts.holds_kill_write hF _ _ _ (by simp))
      ((hS.2 (v, s) (.rand _ _ v _ hv (.ret _))).2 _ (.ret _)))
    refine Mem.write_wellTyped _ _ hs fun b hb t' ht' => ?_
    simp only [List.mem_singleton] at hb
    subst hb
    rw [hw.1, Option.some.injEq] at ht'
    exact ht'
  | .assign x m k, F, s, _, hw, hs, hF, hS => by
    obtain ⟨t, hm, hx⟩ := hw.1
    refine sim_read (Exp.typed_evalList_rw (Mem.env_wellTyped hs ι) hF n [m]
      (by simpa using ⟨t, hm⟩) hS.1) (sim_write ?_)
    refine Body.typed_sim_simp TS ι k _ _ hw.2 ?_ (PathFacts.holds_kill_write hF _ _ _ (by simp))
      ((hS.2 _ (.ret _)).2 _ (.ret _))
    refine Mem.write_wellTyped _ _ hs fun b hb t' ht' => ?_
    simp only [List.mem_singleton] at hb
    subst hb
    rw [hx, Option.some.injEq] at ht'
    subst ht'
    exact Exp.eval_hasTy TS (Mem.env_wellTyped hs ι) m t hm hS.1.1
  | .letPat p m k₁ k₂, F, s, _, hw, hs, hF, hS => by
    obtain ⟨t, hp, hm⟩ := hw.1
    have hS' := (hS.2 _ (.ret _)).2 _ (.ret _)
    refine sim_read (Exp.typed_evalList_rw (Mem.env_wellTyped hs ι) hF n [m]
      (by simpa using ⟨t, hm⟩) hS.1) (sim_matchPat rfl ?_)
    dsimp only at hS' ⊢
    split
    · rename_i bs hbs
      simp only [hbs] at hS'
      refine sim_write (Body.typed_sim_simp TS ι k₁ _ _ hw.2.1 ?_
        (PathFacts.holds_kill_write hF _ _ _
          (by rw [Pat.matchIn_vars _ p _ bs hbs]; exact fun _ h => h)) (hS'.2 _ (.ret _)))
      exact Mem.write_wellTyped _ _ hs (Pat.matchIn_typed _ p t hp _ bs hbs)
    · rename_i hbs
      simp only [hbs] at hS'
      exact Body.typed_sim_simp TS ι k₂ F s hw.2.2 hs hF hS'
  | .setCell c m k, F, s, _, hw, hs, hF, hS => by
    obtain ⟨t, hm, hc⟩ := hw.1
    refine sim_read (Exp.typed_evalList_rw (Mem.env_wellTyped hs ι) hF n [m]
      (by simpa using ⟨t, hm⟩) hS.1) (sim_setCell (Body.typed_sim_simp TS ι k _ _ hw.2 ?_
        (PathFacts.holds_killCell hF c _) ((hS.2 _ (.ret _)).2 _ (.ret _))))
    refine Mem.setCell_wellTyped hs c _ fun t' ht' => ?_
    rw [hc, Option.some.injEq] at ht'
    subst ht'
    exact Exp.eval_hasTy TS (Mem.env_wellTyped hs ι) m t hm hS.1.1
  | .ite c k₁ k₂, F, s, _, hw, hs, hF, hS => by
    have hc : (Exp.rw R F n c).eval (s.1.env ι) = c.eval (s.1.env ι) :=
      (Exp.typed_rw (Mem.env_wellTyped hs ι) hF n c _ hw.1 hS.1.1).2.2
    have hS' := hS.2 _ (.ret _)
    change Prog.Safe _ _ _ (if c.eval (s.1.env ι) = S.boolVal true then _ else _) _ at hS'
    rw [Body.simp]
    split_ifs with h₁ h₂
    · refine sim_readL ?_
      change Sim ρ id id (if c.eval (s.1.env ι) = S.boolVal true then _ else _) _ _ _
      have hct := eq_true (hc ▸ R.eval_of_knows_true hF h₁)
      rw [ite_eq_left_of_eq_true _ _ hct] at hS' ⊢
      exact Body.typed_sim_simp TS ι k₁ F s hw.2.1 hs hF hS'
    · refine sim_readL ?_
      change Sim ρ id id (if c.eval (s.1.env ι) = S.boolVal true then _ else _) _ _ _
      have hcf := eq_false (hc ▸ R.eval_of_knows_false hF h₂)
      rw [ite_eq_right_of_eq_false _ _ hcf] at hS' ⊢
      exact Body.typed_sim_simp TS ι k₂ F s hw.2.2 hs hF hS'
    · refine sim_read (Exp.typed_evalList_rw (Mem.env_wellTyped hs ι) hF n [c]
        (by simpa using ⟨_, hw.1⟩) hS.1) ?_
      change Sim ρ id id (if c.eval (s.1.env ι) = S.boolVal true then _ else _)
        (if c.eval (s.1.env ι) = S.boolVal true then _ else _) _ _
      split_ifs at hS' ⊢ with h
      · refine Body.typed_sim_simp TS ι k₁ _ s hw.2.1 hs (fun cb hcb => ?_) hS'
        rcases List.mem_cons.1 hcb with rfl | hcb
        · simpa [hc] using h
        · exact hF cb hcb
      · refine Body.typed_sim_simp TS ι k₂ _ s hw.2.2 hs (fun cb hcb => ?_) hS'
        rcases List.mem_cons.1 hcb with rfl | hcb
        · simpa [hc] using h
        · exact hF cb hcb
  | .find bs k, F, s, _, hw, hs, hF, hS => by
    refine sim_find (by rw [Branches.query_simp]) fun r hr => ?_
    have hS' := hS.2 (r, s) (.rand _ _ r _ hr (.ret _))
    cases r with
    | none => exact Body.typed_sim_simp TS ι k F s hw.2 hs hF hS'
    | some jv =>
      obtain ⟨br, hbr, hh⟩ := FindQ.holds_of_mem_support ρ _ _ _ _ hr
      have hv : bs.vars jv.1 = br.1 := by
        unfold Branches.vars
        rw [hbr]
        rfl
      have hv' : (Branches.simp R n F bs).vars jv.1 = bs.vars jv.1 := by
        unfold Branches.vars
        rw [Branches.query_simp]
      dsimp only at hS' ⊢
      rw [hv']
      refine sim_write (Branches.typed_sim_simp TS ι bs F jv.1 _ hw.1 ?_ (fun br' hbr' => ?_)
        (hS'.2 _ (.ret _)))
      · exact Mem.write_wellTyped _ _ hs
          (bindsTyped_findBind _ (Branches.vars_typed bs hw.1 jv.1) _)
      · rw [hbr, Option.some.injEq] at hbr'
        subst hbr'
        rw [hv]
        exact holds_brFacts hF br jv.2 hh
  | .event _ ms k, F, s, _, hw, hs, hF, hS =>
    sim_read (Exp.typed_evalList_rw (Mem.env_wellTyped hs ι) hF n ms hw.1 hS.1)
      (sim_event (Body.typed_sim_simp TS ι k F _ hw.2 hs hF ((hS.2 _ (.ret _)).2 _ (.ret _))))
  | .insert _ ms k, F, s, _, hw, hs, hF, hS =>
    sim_read (Exp.typed_evalList_rw (Mem.env_wellTyped hs ι) hF n ms hw.1.exists_hasTy hS.1)
      (sim_insert (Body.typed_sim_simp TS ι k F _ hw.2 ⟨hs.arr, hs.cell⟩ hF
        ((hS.2 _ (.ret _)).2 _ (.ret _))))
  | .get t ps c k₁ k₂, F, s, _, hw, hs, hF, hS => by
    refine sim_get rfl fun r hr => ?_
    have hS' := hS.2 (r, s) (.rand _ _ r _ hr (.ret _))
    cases r with
    | none => exact Body.typed_sim_simp TS ι k₂ F s hw.2.2.2 hs hF hS'
    | some bs =>
      obtain ⟨ent, -, hm, hc⟩ := getDist_mem_support s.1 ι t ps c bs hr
      refine sim_write (Body.typed_sim_simp TS ι k₁ _ _ hw.2.2.1
        (Mem.write_wellTyped _ _ hs (Pat.matchList_typed _ ps _ hw.1 ent bs hm))
        (fun cb hcb => ?_) (hS'.2 _ (.ret _)))
      rcases List.mem_cons.1 hcb with rfl | hcb
      · simpa using hc
      · exact PathFacts.holds_kill_write hF _ _ _
          (by rw [Pat.matchList_vars _ ps ent bs hm]; exact fun _ h => h) cb hcb
  | .call _ q _ _, _, _, _, _, _, _, _ => by cases q
  | .hybrid i p b₁ b₀, F, s, _, hw, hs, hF, hS => by
    change Prog.Safe _ _ _ (if ι.get i < ρ p then _ else _) _ at hS
    change Sim ρ _ _ (if ι.get i < ρ p then _ else _) (if ι.get i < ρ p then _ else _) _ _
    split_ifs at hS ⊢
    · exact Body.typed_sim_simp TS ι b₁ F s hw.1 hs hF hS
    · exact Body.typed_sim_simp TS ι b₀ F s hw.2 hs hF hS

/-- **Simulation of `simplify` at typed rules in the branches of a `find`**, from equal states
with a well-typed memory where the facts of the chosen branch hold. -/
theorem Branches.typed_sim_simp (TS : S.Typed) (ι : IdxEnv) :
    ∀ (bs : Branches S (ImpSig.empty S)) (F : PathFacts S) (j : ℕ) (s : HSt S)
      {post : Out S → HSt S → Prop}, bs.WellTyped T → s.1.WellTyped T →
      (∀ br, bs.query[j]? = some br → (brFacts F br.1 br.2.1 br.2.2).Holds (s.1.env ι)) →
      Prog.Safe (memH ρ) CvOp.ReadsDefd post (Branches.lowerAt ρ ι bs j) s →
      Sim ρ id id (Branches.lowerAt ρ ι bs j) (Branches.lowerAt ρ ι (Branches.simp R n F bs) j)
        s s
  | .nil, _, _, _, _, _, _, _, _ => sim_pure _ rfl rfl
  | .cons us defd c k _, F, 0, s, _, hw, hs, h, hS =>
    Body.typed_sim_simp TS ι k _ s hw.2.2.2.1 hs (h (us, defd, c) rfl) hS
  | .cons _ _ _ _ rest, F, j + 1, s, _, hw, hs, h, hS =>
    Branches.typed_sim_simp TS ι rest F j s hw.2.2.2.2 hs
      (fun br hbr => h br (by simpa [Branches.query] using hbr)) hS

end

end SimTyped

/-! ## Soundness of `simplify` at typed rules -/

/-- **Simulation of two programs with a common safe prefix**, from equal states: the prefix is
safe with the postcondition `mid`, the whole first program is safe against `P` and `post`, and
the continuations are simulated from equal states of `mid` from which the first is safe. -/
theorem sim_bind_same_of_safe (ρ : ParamVal) {α β : Type}
    {P : CvOp S (ImpSig.empty S) → HSt S → Prop} {mid : α → HSt S → Prop}
    {post : β → HSt S → Prop} (p : Prog S (ImpSig.empty S) α)
    {f g : α → Prog S (ImpSig.empty S) β}
    (hfg : ∀ a s, mid a s → Prog.Safe (memH ρ) P post (f a) s → Sim ρ id id (f a) (g a) s s) :
    ∀ s, Prog.Safe (memH ρ) (fun _ _ => True) mid p s →
      Prog.Safe (memH ρ) P post (PFunctor.FreeM.bind p f) s →
      Sim ρ id id (PFunctor.FreeM.bind p f) (PFunctor.FreeM.bind p g) s s := by
  induction p with
  | pure a => exact fun s hm hs => hfg a s hm hs
  | liftBind op k ih =>
    intro s hm hs
    unfold Sim runL
    change (OracleAdv.run (noOracle Unit) ((memH ρ op s).bind fun r =>
        Prog.run (memH ρ) (PFunctor.FreeM.bind (k r.1) f) r.2) ()).map _ =
      (OracleAdv.run (noOracle Unit) ((memH ρ op s).bind fun r =>
        Prog.run (memH ρ) (PFunctor.FreeM.bind (k r.1) g) r.2) ()).map _
    refine (congrArg (PMF.map _) (OracleAdv.run_bind (noOracle Unit) (memH ρ op s) _ ())).trans ?_
    refine Eq.trans ?_
      (congrArg (PMF.map _) (OracleAdv.run_bind (noOracle Unit) (memH ρ op s) _ ())).symm
    simp only [PMF.map_bind]
    refine pmf_bind_congr_on_support _ fun y hy => ?_
    have hr := OracleAdv.returns_of_mem_support_run _ _ _ _ hy
    exact ih y.1.1 y.1.2 (hm.2 _ hr) (hs.2 _ hr)

/-- Mapping the guards and mapping the bodies of a package commute. -/
theorem Pkg.mapGuard_mapBody {Imp : ImpSig S} (Tg : List (Exp S) → List (Exp S))
    (Tb : Body S Imp → Body S Imp) (P : Pkg S Imp I) :
    (P.mapBody Tb).mapGuard Tg = (P.mapGuard Tg).mapBody Tb := by
  have h : ∀ Q : OSet S Imp I, (Q.mapBody Tb).mapGuard Tg = (Q.mapGuard Tg).mapBody Tb := by
    intro Q
    induction Q with
    | nil => rfl
    | par Q₁ Q₂ ih₁ ih₂ => simp only [OSet.mapBody, OSet.mapGuard, ih₁, ih₂]
    | repl i n Q ih => simp only [OSet.mapBody, OSet.mapGuard, ih]
    | decl o xs b g => rfl
  simp only [Pkg.mapGuard, Pkg.mapBody, List.map_map, Function.comp_def, h]

/-- **Soundness of `simplify` at typed rules.** A well-formed game and the game `simplify R h`
returns at a typed rule set are indistinguishable with bound `0`, when the encoded arguments are
sized and typed, the initial values of the cells are typed without cells, the rewriting keeps
the guards, and the facts over array reads are kept along the system (`Pkg.DenArrKept`). -/
theorem simplify_sound_typed (ρ : ParamVal) (TS : S.Typed) (enc : ExportEnc S I)
    {R : RuleSet S Rule.SoundTyped} (h : SimpHints) {G G' : Game S I} (hG : G.WF)
    (hcells : ∀ c ∈ G.cells, Exp.HasTy ⟨G.tyEnv.var, []⟩ c.2.2 c.2.1)
    (hS : enc.ArgsSized G) (hT : enc.ArgsTyped G)
    (hguard : G.mapGuard (simpGuard R h.fuel) = G) (hA : G.DenArrKept ρ enc)
    (hs : simplify R h G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  unfold simplify at hs
  split_ifs at hs
  cases hs
  have hG' : G.simplified R h = G.mapBody (Body.simp R h.fuel []) := by
    unfold Pkg.simplified
    rw [Pkg.mapGuard_mapBody, hguard]
  rw [hG']
  have hwt := Pkg.wellTyped_of_wf hG
  have hImp : (ImpSig.empty S).WellSized := fun q => q.elim
  refine Pkg.realizes_mapBody_arrKept ρ enc G hA (Body.simp R h.fuel []) id
    (fun st => G.DenInv st ∧ st.mem.WellTyped G.tyEnv)
    ⟨Pkg.denInv_initSt G, Pkg.initMem_wellTyped TS hG hwt hcells⟩ rfl (fun _ _ _ _ _ => rfl)
    (fun st o i a r hst hA' hr => ⟨Pkg.den_body_inv ρ hG hImp hS hst.1 o i a r hr,
      Pkg.den_wellTyped ρ TS hG hwt hImp ImpSig.empty_typed hS hT hst.1 hA' hst.2 o i a r hr⟩) ?_
  intro st o i a ι xs b hst hA' hi
  obtain ⟨-, -, hdec, -⟩ := Pkg.inst?_entry ρ hG hst.1 hi
  obtain ⟨hxs, hb⟩ := hwt.decl _ hdec
  unfold Pkg.callProg
  refine sim_bind_same_of_safe ρ _ (mid := fun _ s'' => s''.1.WellTyped G.tyEnv) ?_ _ ?_
    (Pkg.den_readsDefd ρ hG hImp hS hst.1 hA' a hi)
  · intro _ s'' hs'' hR
    refine sim_write (Body.typed_sim_simp ρ R h.fuel TS ι b [] _ hb ?_
      (fun _ hcb => by cases hcb) (hR.2 _ (.ret _)))
    refine Mem.write_wellTyped _ _ hs'' fun bnd hbnd t ht => ?_
    rw [List.zip_map_left, List.mem_map] at hbnd
    obtain ⟨p, hp, rfl⟩ := hbnd
    simp only [Prod.map_fst] at ht
    rw [hxs p.1 (List.of_mem_zip hp).1, Option.some.injEq] at ht
    exact (hT o xs b hdec a p hp).trans ht
  · cases st.started
    · exact Pkg.initProg_wellTyped ρ hwt.init _ hst.2
    · exact hst.2

end CatCrypt.GameLang
