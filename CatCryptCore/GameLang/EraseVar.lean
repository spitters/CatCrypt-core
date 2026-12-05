/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.EagerArray
public import CatCryptCore.GameLang.SimAvg
public import CatCryptCore.GameLang.SiteRepl

/-!
# Configurations with a variable erased

An eager game draws a table in its first activation, which its typed keyed game writes into the
memory at every call; `Pkg.realizes_of_stateSlots` (`GameLang/EagerArray.lean`) compares its
states after erasing what the calls do not read. This module gives that erasure for a variable
`T` holding the table, at every signature: the state with `T` erased and the first activation
marked as not run (`DenSt.eraseVar`), so that the next call writes the table of its key again,
and the configuration with that state (`confEraseVar`).

Two answered calls of games whose bodies simulate one another up to `T`, from configurations with
the same availability, marks, log and abort flag, have the same successors with `T` erased
(`Pkg.keyedOracle_map_confEraseVar`). The outcomes of a call of a keyed game
(`Pkg.keyedOracle_support`, `Pkg.keyedOracle_blocked`) keep the availability discipline
(`Pkg.keyedOracle_wf`).

## Main results

* `DenSt.eraseVar`, `confEraseVar`, `confEraseVar_idem` — states and configurations with a
  variable erased.
* `Mem.agreeOn_erase_write`, `Mem.agreeOn_write_write`, `Mem.arr_write_write` — memories with a
  table written agree outside it and read it.
* `Pkg.keyedOracle_blocked`, `Pkg.keyedOracle_support`, `Pkg.keyedOracle_wf` — the outcomes of a
  call of a typed keyed game.
* `Pkg.keyedOracle_map_confEraseVar` — calls that agree up to a variable.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig} {I : CvIface}

/-- The state of the denotation with the variable `T` erased and the draws of the first
activation marked as not run. -/
def DenSt.eraseVar (T : Var) (st : DenSt S) : DenSt S :=
  { st with mem := st.mem.erase [T], started := false }

/-- A configuration of a game read as one of another game, with the variable `T` erased
(`DenSt.eraseVar`). -/
noncomputable def confEraseVar (T : Var) {ρ : ParamVal} {enc : ExportEnc S I}
    {G G' : Game S I} (c : CvConf (G.game ρ enc)) : CvConf (G'.game ρ enc) :=
  ⟨(c.st.1.eraseVar T, ()), c.used, c.log, c.stopped⟩

/-- Erasing a variable twice is erasing it once. -/
theorem confEraseVar_idem (T : Var) {ρ : ParamVal} {enc : ExportEnc S I}
    {G G' G'' : Game S I} (c : CvConf (G.game ρ enc)) :
    confEraseVar T (G' := G'') (confEraseVar T (G' := G') c) =
      confEraseVar T (G' := G'') c := by
  simp only [confEraseVar, DenSt.eraseVar, Mem.erase_erase]
  congr 3
  simp [Mem.erase]

/-- A memory and the memory with `T` erased and written agree outside `T`. -/
theorem Mem.agreeOn_erase_write (T : Var) (m : Mem S) (x : Val S) :
    Mem.AgreeOn (fun y => y ∉ [T]) m ((m.erase [T]).write [] [(T, x)]) := by
  refine ⟨fun y hy => ?_, rfl, rfl⟩
  have hy' : y ≠ T := by simpa using hy
  rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using hy')]
  simp [Mem.erase, hy']

/-- Two memories with `T` written over one memory agree outside `T`. -/
theorem Mem.agreeOn_write_write (T : Var) (m : Mem S) (x x' : Val S) :
    Mem.AgreeOn (fun y => y ∉ [T]) (m.write [] [(T, x)]) (m.write [] [(T, x')]) := by
  refine ⟨fun y hy => ?_, rfl, rfl⟩
  have hy' : y ≠ T := by simpa using hy
  rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using hy'),
    Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using hy')]

/-- `T` written at the empty index list, then writes of other variables, is read at the empty
index list. -/
theorem Mem.arr_write_write (T : Var) (m : Mem S) (x : Val S) (ĩ : List ℕ)
    (bs : List (Var × Val S)) (hbs : T ∉ bs.map Prod.fst) :
    ((m.write [] [(T, x)]).write ĩ bs).arr T [] = some x := by
  rw [Mem.write_arr_eq_of_not_mem _ _ _ _ hbs]
  simp [Mem.write]

/-- A refused call of a typed keyed game is a point mass at its configuration. -/
theorem Pkg.keyedOracle_blocked {ρ : ParamVal} {enc : ExportEnc S I} (G : Game S I)
    (k : TKey S G.init) (c : CvConf (G.game ρ enc)) (a : CvCall I)
    (hb : (G.game ρ enc).blocked c a = true) :
    (G.keyedGame ρ enc).oracle k c a = PMF.pure ((none, []), c) := by
  change G.keyedOracle ρ enc k.toList c a = _
  simp [Pkg.keyedOracle, hb]

/-- **The outcomes of a call of a typed keyed game**: a refused call keeps the configuration; an
answered call moves to the configuration of an outcome of the run of the body of its
instance. -/
theorem Pkg.keyedOracle_support {ρ : ParamVal} {enc : ExportEnc S I} (G : Game S I)
    (k : TKey S G.init) (c : CvConf (G.game ρ enc)) (a : CvCall I)
    (z : CvOut I × CvConf (G.game ρ enc))
    (hz : z ∈ ((G.keyedGame ρ enc).oracle k c a).support) :
    ((G.game ρ enc).blocked c a = true ∧ z = ((none, []), c)) ∨
      ((G.game ρ enc).blocked c a = false ∧ ∃ ι xs b r,
        G.inst? ρ c.st.1.avail a.1 (enc.idx a.1 a.2.1) = some (ι, xs, b) ∧
        r ∈ (runL ρ (b.lower ρ ι) ((c.st.1.fixKey G.init k.toList).mem.write ι.vals
          ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2)), [])).support ∧
        z = (G.ansOf ρ enc c a (c.st.1.fixKey G.init k.toList) ι r).swap) := by
  cases hb : (G.game ρ enc).blocked c a with
  | true =>
    rw [Pkg.keyedOracle_blocked G k c a hb] at hz
    exact Or.inl ⟨rfl, (PMF.mem_support_pure_iff _ _).1 hz⟩
  | false =>
    refine Or.inr ⟨rfl, ?_⟩
    have hav : (G.inst? ρ c.st.1.avail a.1 (enc.idx a.1 a.2.1)).isSome = true :=
      Pkg.avail_of_unblocked ρ enc G hb
    obtain ⟨⟨ι, xs, b⟩, hi⟩ := Option.isSome_iff_exists.1 hav
    rw [Pkg.keyedOracle_unblocked ρ _ _ k c a hb hi] at hz
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    exact ⟨ι, xs, b, r, hi, hr, rfl⟩

/-- **The availability discipline is kept by the calls of a typed keyed game.** -/
theorem Pkg.keyedOracle_wf {ρ : ParamVal} {enc : ExportEnc S I} (G : Game S I)
    (k : TKey S G.init) (c : CvConf (G.game ρ enc)) (a : CvCall I)
    (hc : AvailMap.Wf c.st.1.avail) (z : CvOut I × CvConf (G.game ρ enc))
    (hz : z ∈ ((G.keyedGame ρ enc).oracle k c a).support) : AvailMap.Wf z.2.st.1.avail := by
  rcases Pkg.keyedOracle_support G k c a z hz with ⟨-, rfl⟩ | ⟨-, ι, xs, b, r, -, -, rfl⟩
  · exact hc
  · have hw : AvailMap.Wf (c.st.1.fixKey G.init k.toList).avail := by
      unfold DenSt.fixKey
      cases c.st.1.started <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hc
    exact AvailMap.Wf.after hw ι _ _

/-- **Calls that agree up to a variable.** Two answered calls of games, from configurations with
the same availability, used instances, log and abort flag, at instances with the same index
environment and argument variables whose bodies simulate one another up to `T` from the memories
of the calls, have the same successors with `T` erased. -/
theorem Pkg.keyedOracle_map_confEraseVar (T : Var) {ρ : ParamVal} {enc : ExportEnc S I}
    (G₁ G₂ G' : Game S I) (k₁ : TKey S G₁.init) (k₂ : TKey S G₂.init)
    (c₁ : CvConf (G₁.game ρ enc)) (c₂ : CvConf (G₂.game ρ enc)) (a : CvCall I)
    (hb₁ : (G₁.game ρ enc).blocked c₁ a = false) (hb₂ : (G₂.game ρ enc).blocked c₂ a = false)
    {ι : IdxEnv} {xs : List (Var × S.Ty)} {b₁ b₂ : Body S (ImpSig.empty S)}
    (hi₁ : G₁.inst? ρ c₁.st.1.avail a.1 (enc.idx a.1 a.2.1) = some (ι, xs, b₁))
    (hi₂ : G₂.inst? ρ c₂.st.1.avail a.1 (enc.idx a.1 a.2.1) = some (ι, xs, b₂))
    (hav : c₁.st.1.avail = c₂.st.1.avail) (hu : c₁.used = c₂.used) (hl : c₁.log = c₂.log)
    (hs : c₁.stopped = c₂.stopped)
    (hsim : Sim ρ (Mem.erase [T]) (Mem.erase [T]) (b₁.lower ρ ι) (b₂.lower ρ ι)
      ((c₁.st.1.fixKey G₁.init k₁.toList).mem.write ι.vals
        ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2)), [])
      ((c₂.st.1.fixKey G₂.init k₂.toList).mem.write ι.vals
        ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2)), [])) :
    ((G₁.keyedGame ρ enc).oracle k₁ c₁ a).map (Prod.map id (confEraseVar T (G' := G'))) =
      ((G₂.keyedGame ρ enc).oracle k₂ c₂ a).map (Prod.map id (confEraseVar T (G' := G'))) := by
  rw [Pkg.keyedOracle_unblocked ρ _ _ k₁ c₁ a hb₁ hi₁,
    Pkg.keyedOracle_unblocked ρ _ _ k₂ c₂ a hb₂ hi₂, PMF.map_comp, PMF.map_comp]
  unfold Sim at hsim
  have hF : ∀ (G : Game S I) (k : TKey S G.init) (c : CvConf (G.game ρ enc)),
      (Prod.map id (confEraseVar T (G' := G'))) ∘
        (fun r => (Pkg.ansOf ρ enc G c a (c.st.1.fixKey G.init k.toList) ι r).swap) =
      (fun x : Out S × HSt S =>
        (((some ⟨a.1, x.1.1.map (enc.res a.1)⟩, x.2.2.map fun ev => enc.ev ev.1 ev.2),
          (⟨({ mem := x.2.1, avail := (c.st.1.after ι x.1.2 x.2.1).avail, started := false }, ()),
            Function.update c.used a.1 (Function.update (c.used a.1) a.2.1 true),
            c.log ++ x.2.2.map fun ev => enc.ev ev.1 ev.2,
            c.stopped || (x.1.1.map (enc.res a.1)).isAbort⟩ :
              CvConf (G'.game ρ enc))))) ∘
        (fun r => (r.1.1, Mem.erase [T] r.1.2.1, r.1.2.2)) := by
    intro G k c
    funext r
    simp only [Function.comp_apply, Pkg.ansOf, CvGame.ans, CvGame.next, CvGame.out, Prod.swap,
      Prod.map, id, confEraseVar, DenSt.eraseVar]
    unfold DenSt.fixKey
    cases c.st.1.started <;> rfl
  rw [hF G₁ k₁ c₁, hF G₂ k₂ c₂, ← PMF.map_comp, ← PMF.map_comp]
  refine Eq.trans (congrArg _ hsim) ?_
  congr 1
  funext x
  simp only [DenSt.after, hav, hu, hl, hs]

/-- **A `find` whose else branch assigns a term, from memories that agree up to `T`.** When the
branches and the continuation do not mention `T`, the memories agree outside `T`, and the term
assigned has the same value at both, the body runs alike up to `T`. -/
theorem Body.sim_find_assign_eraseVar (ρ : ParamVal) (T x : Var) (bs : Branches S (ImpSig.empty S))
    (k : Body S (ImpSig.empty S)) (atT : Exp S) (ι : IdxEnv) (hbs : bs.occurs T = false)
    (hk : k.occurs T = false) (mL mR : Mem S) (ev : List (S.EvName × List (Val S)))
    (hag : Mem.AgreeOn (fun y => y ∉ [T]) mL mR)
    (hat : Exp.evalList (mR.env ι) [atT] = Exp.evalList (mL.env ι) [atT]) :
    Sim ρ (Mem.erase [T]) (Mem.erase [T]) ((Body.find bs (.assign x atT k)).lower ρ ι)
      ((Body.find bs (.assign x atT k)).lower ρ ι) (mL, ev) (mR, ev) := by
  simp only [Body.lower]
  refine sim_find (FindQ.dist_congr hag ρ bs.query ι
    (Branches.query_not_occurs T bs hbs)).symm fun r _ => ?_
  rcases r with _ | jv
  · refine sim_read (ρ := ρ) hat ?_
    exact sim_write (ρ := ρ) (sim_erase_of_agree (ρ := ρ) [T] ι k (by simpa using hk)
      (Mem.AgreeOn.write hag _ _) rfl)
  · exact sim_write (ρ := ρ)
      (Branches.sim_lowerAt_erase ρ T ι bs hbs jv.1 (Mem.AgreeOn.write hag _ _) rfl)

end CatCrypt.GameLang
