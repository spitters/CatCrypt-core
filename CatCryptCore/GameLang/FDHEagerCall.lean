/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.FDHEager
public import CatCryptCore.GameLang.SiteRepl
public import CatCryptCore.GameLang.EraseVar

/-!
# FDH: the calls of game 8 against its eager form

Game 8 of the trace of `fdh.ocv`, in the extended signature `fdhTabSig P qS`, draws the preimage
`x_1` (variable `12`) of a signature lazily, in the else branch of the `find` of `OS`; its eager
form `fdhCvG₈E` (`GameLang/FDHEager.lean`) reads it off a table drawn in the first activation
(variable `30`). This module states the per-call facts of `Pkg.indist_of_stateSlots`
(`GameLang/EagerArray.lean`) for the pair: the states of the eager game are compared with the
table erased and the first activation marked as not run (`fdhEraseTab`), so that each call of
the eager game writes the table of its key again; the slot of a call of `OS` at the index `i` is
the slot of `i` in the table (`fdhOsSlot`), used once the instance `i` of `OS` has been called
(`fdhOsUsed`).

The facts are `fdhCvG₈_lazy` (`hlazy`: an answered call of `OS` in game 8 is the average, over
the value at the slot of the call, of the calls of the eager form with the table updated at that
slot), `fdhCvG₈_same` (`hsame`), `fdhCvG₈E_frame` (`hframe`), `fdhCvG₈E_erase` (`herase`) and the
invariants kept by the calls (`fdhCvG₈E_presR`, `fdhTab_keyedOracle_wf`, `fdhOsUsed_next`). The
average of `hlazy` runs both bodies through `simAvg_find_sample` (`GameLang/SimAvg.lean`), the
other comparisons through `fdhTab_oracle_erase`, which reads the successors of two calls through
the memories with the table erased. With them, game 8 and its eager form realize one another with
bound `0` (`fdhCvG₈T_indist_G₈E` in the extended signature, `fdhCvG₈_indist_G₈E` from the game
of the import).

## Main results

* `fdhEraseTabSt`, `fdhEraseTab` — states and configurations with the table erased.
* `fdhOsSlot`, `fdhOsUsed` — the slot of a call of `OS` and whether a slot is used.
* `fdhCvG₈E_inst?`, `fdhCvG₈E_guardOk`, `fdhCvG₈E_avail`, `fdhCvG₈E_blocked` — the
  instances, guards, availability and refusals of the eager form are those of game 8.
* `fdhCvG₈T_inst_OS` — the instance of `OS` in game 8 under the availability discipline.
* `fdhCvG₈T_fixKey_mem`, `fdhTab_agree_write`, `fdhTab_arr_write`, `fdhTabAt_evalList`,
  `fdhTabAt_eval` — the memories of the two calls and the read of the table at a slot.
* `fdhCvG₈_lazy` — a call of `OS` in game 8 as the average of calls of its eager form.
* `Body.sim_find_assign_erase`, `fdhTab_oracle_erase` — calls that agree up to the table.
* `fdhCvG₈T_decls`, `fdhCvG₈T_decls_args` — no declaration of game 8 mentions the table.
* `fdhCvG₈_same`, `fdhCvG₈E_frame`, `fdhCvG₈E_erase`, `fdhCvG₈E_presR` — the other per-call
  facts of `Pkg.indist_of_stateSlots`.
* `fdhTab_keyedOracle_support`, `fdhTab_keyedOracle_wf`, `fdhTab_keyedOracle_blocked`,
  `fdhOsUsed_slot`, `fdhOsUsed_next`, `fdhEraseTab_idem` — calls of keyed games and the marks of
  the slots.
* `fdhCvG₈T_indist_G₈E`, `fdhCvG₈_indist_G₈E` — game 8 and its eager form realize one another
  with bound `0`.
-/
@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig}

/-- **A `find` whose else branch assigns a term, from memories that agree up to `T`.** When the
branches and the continuation do not mention `T`, the memories agree outside `T`, and the term
assigned has the same value at both, the body runs alike up to `T`. -/
theorem Body.sim_find_assign_erase (ρ : ParamVal) (T x : Var) (bs : Branches S (ImpSig.empty S))
    (k : Body S (ImpSig.empty S)) (atT : Exp S) (ι : IdxEnv) (hbs : bs.occurs T = false)
    (hk : k.occurs T = false) (mL mR : Mem S) (ev : List (S.EvName × List (Val S)))
    (hag : Mem.AgreeOn (fun y => y ∉ [T]) mL mR)
    (hat : Exp.evalList (mR.env ι) [atT] = Exp.evalList (mL.env ι) [atT]) :
    Sim ρ (Mem.erase [T]) (Mem.erase [T]) ((Body.find bs (.assign x atT k)).lower ρ ι)
      ((Body.find bs (.assign x atT k)).lower ρ ι) (mL, ev) (mR, ev) := by
  exact Body.sim_find_assign_eraseVar ρ T x bs k atT ι hbs hk mL mR ev hag hat

end CatCrypt.GameLang

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCTransparent

variable (P : FdhCvPrims)

/-- The state of the denotation with the table erased and the draws of the first activation
marked as not run, so that a call of the eager game writes the table of its key again. -/
noncomputable def fdhEraseTabSt (n : ℕ) (st : DenSt (fdhTabSig P n)) : DenSt (fdhTabSig P n) :=
  { st with mem := st.mem.erase [fdhTabVar], started := false }

/-- A configuration of a game in the extended signature read as one of another game, with the
table erased (`fdhEraseTabSt`). -/
noncomputable def fdhEraseTab {n : ℕ} {I : CvIface} {ρ : ParamVal}
    {enc : ExportEnc (fdhTabSig P n) I}
    {G G' : Game (fdhTabSig P n) I} (c : CvConf (G.game ρ enc)) : CvConf (G'.game ρ enc) :=
  ⟨(fdhEraseTabSt P n c.st.1, ()), c.used, c.log, c.stopped⟩

/-- The slot of a call of the signing oracle: the slot of its index in the table. -/
def fdhOsSlot (qH qS : ℕ) : CvCall (fdhCvIface P qH qS) → Option (Fin (qS + 1))
  | ⟨.OS, i, _⟩ => some (fdhTabSlot qS (i : Fin qS).val)
  | _ => none

/-- Whether the slot `j` of the table is used: the instance of the signing oracle at `j` has been
called. -/
def fdhOsUsed {qH qS : ℕ} {G : CvGame (fdhCvIface P qH qS)} (c : CvConf G) (j : Fin (qS + 1)) :
    Bool :=
  if h : j.val < qS then c.used FdhCvOrc.OS (show Fin qS from ⟨j.val, h⟩) else false

/-- The guards of the image of game 8 in the extended signature are empty. -/
theorem fdhCvG₈T_guards (qH qS : ℕ) :
    (fdhTabGame P qS (fdhCvG₈ P qH qS)).allDecl (fun _ _ g => g.isEmpty) = true := by
  rfl

/-- The instances of the eager form of game 8 are those of the image of game 8, with their bodies
in the eager form. -/
theorem fdhCvG₈E_inst? (qH qS : ℕ) (ρ : ParamVal) (av : AvailMap)
    (o : (fdhCvIface P qH qS).Orc) (ĩ : List ℕ) :
    (fdhCvG₈E P qH qS).inst? ρ av o ĩ =
      ((fdhTabGame P qS (fdhCvG₈ P qH qS)).inst? ρ av o ĩ).map
        fun r => (r.1, r.2.1, Body.drawToRead 12 (fdhTabAt P qS 1) r.2.2) :=
  Pkg.inst?_mapBody (T := Body.drawToRead 12 (fdhTabAt P qS 1)) ρ
    (fdhTabGame P qS (fdhCvG₈ P qH qS)) av o ĩ

/-- The guards of the eager form of game 8 hold as those of the image of game 8, at every
memory. -/
theorem fdhCvG₈E_guardOk (qH qS : ℕ) (ρ : ParamVal) (m m' : Mem (fdhTabSig P qS))
    (av : AvailMap) (o : (fdhCvIface P qH qS).Orc) (ĩ : List ℕ) :
    (fdhCvG₈E P qH qS).guardOk ρ m av o ĩ =
      (fdhTabGame P qS (fdhCvG₈ P qH qS)).guardOk ρ m' av o ĩ := by
  unfold Pkg.guardOk
  have he : (fdhCvG₈E P qH qS).guard? ρ av o ĩ =
      (fdhTabGame P qS (fdhCvG₈ P qH qS)).guard? ρ av o ĩ :=
    Pkg.guard?_mapBody (T := Body.drawToRead 12 (fdhTabAt P qS 1)) ρ
      (fdhTabGame P qS (fdhCvG₈ P qH qS)) av o ĩ
  rw [he]
  cases h : (fdhTabGame P qS (fdhCvG₈ P qH qS)).guard? ρ av o ĩ with
  | none => rfl
  | some r =>
    obtain ⟨ι, g⟩ := r
    obtain ⟨_, _, hgd⟩ := Pkg.allDecl_guard? ρ _ _ (fdhCvG₈T_guards P qH qS) h
    simp only [List.isEmpty_iff] at hgd
    subst hgd
    rfl

/-- **Availability in the eager form of game 8**: the instances available at a state with the
table erased are those of the image of game 8 at the state. -/
theorem fdhCvG₈E_avail (qH qS : ℕ) (ρ : ParamVal) (st : DenSt (fdhTabSig P qS))
    (o : (fdhCvIface P qH qS).Orc) (i : (fdhCvIface P qH qS).Idx o) :
    ((fdhCvG₈E P qH qS).den ρ (fdhTabEnc P qS qH qS)).avail (fdhEraseTabSt P qS st) o i =
      ((fdhTabGame P qS (fdhCvG₈ P qH qS)).den ρ (fdhTabEnc P qS qH qS)).avail st o i := by
  simp only [Pkg.den, fdhEraseTabSt, fdhCvG₈E_inst?, Option.isSome_map]

/-- **Argument checks in the eager form of game 8**: a call at a state with the table erased
passes its argument check exactly when it passes it in the image of game 8 at the state. -/
theorem fdhCvG₈E_acc (qH qS : ℕ) (ρ : ParamVal) (st : DenSt (fdhTabSig P qS))
    (o : (fdhCvIface P qH qS).Orc) (i : (fdhCvIface P qH qS).Idx o)
    (x : (fdhCvIface P qH qS).Arg o) :
    ((fdhCvG₈E P qH qS).den ρ (fdhTabEnc P qS qH qS)).acc (fdhEraseTabSt P qS st) o i x =
      ((fdhTabGame P qS (fdhCvG₈ P qH qS)).den ρ (fdhTabEnc P qS qH qS)).acc st o i x := by
  simp only [Pkg.den, fdhEraseTabSt, fdhCvG₈E_guardOk P qH qS ρ _ st.mem]

/-- **Refusals of the eager form of game 8**: a call is refused at a configuration with the table
erased exactly when the image of game 8 refuses it. -/
theorem fdhCvG₈E_blocked (qH qS : ℕ) (ρ : ParamVal)
    (s : CvConf ((fdhTabGame P qS (fdhCvG₈ P qH qS)).game ρ (fdhTabEnc P qS qH qS)))
    (a : CvCall (fdhCvIface P qH qS)) :
    ((fdhCvG₈E P qH qS).game ρ (fdhTabEnc P qS qH qS)).blocked (fdhEraseTab P s) a =
      ((fdhTabGame P qS (fdhCvG₈ P qH qS)).game ρ (fdhTabEnc P qS qH qS)).blocked s a := by
  simp only [CvGame.blocked, fdhEraseTab]
  rw [fdhCvG₈E_avail P qH qS ρ s.st.1 a.1 a.2.1, fdhCvG₈E_acc P qH qS ρ s.st.1 a.1 a.2.1 a.2.2]

/-- **The instance of the signing oracle in the image of game 8**, under the availability
discipline: it runs at the index environment binding the replication index `1` to the index of
the call, with the argument variable `3`, and its body searches by `find` and draws the preimage
`x_1` (variable `12`) in its else branch, neither mentioning the table. -/
theorem fdhCvG₈T_inst_OS (qH qS : ℕ) (ρ : ParamVal) {av : AvailMap} (hav : AvailMap.Wf av)
    (i : ℕ) {r : IdxEnv × List (Var × (fdhTabSig P qS).Ty) ×
      Body (fdhTabSig P qS) (ImpSig.empty (fdhTabSig P qS))}
    (h : (fdhTabGame P qS (fdhCvG₈ P qH qS)).inst? ρ av FdhCvOrc.OS [i] = some r) :
    r.1 = [(1, i)] ∧ r.2.1 = [(3, .inl .bitstring)] ∧ ∃ bs k,
      r.2.2 = .find bs (.sample 12 (.inl .D) k) ∧ bs.occurs fdhTabVar = false ∧
        k.occurs fdhTabVar = false := by
  obtain ⟨sp, pre, ι, Q, ι₂, hι, hQ, hQi, h1, h2⟩ := Pkg.inst?_ext ρ _ _ _ h
  rcases sp with _ | n
  · simp [Pkg.oset?, Pkg.mapSig, fdhCvG₈, OSet.mapSig] at hQ
    subst hQ
    simp [OSet.inst?, id] at hQi
  · have hn : n = 1 := by
      by_contra hn
      simp [Pkg.oset?, Pkg.mapSig, fdhCvG₈, OSet.mapSig] at hQ
      exact hn hQ.1.symm
    subst hn
    simp [Pkg.oset?, Pkg.mapSig, fdhCvG₈, OSet.mapSig] at hQ
    subst hQ
    rcases pre with _ | ⟨i', _ | ⟨_, _⟩⟩
    · have hι0 : ι = [] := by
        have := hav _ _ _ hι
        simpa [IdxEnv.vals] using this
      subst hι0
      simp only [List.length_nil, List.drop_zero] at hQi
      simp [OSet.inst?, id] at hQi
      obtain ⟨_, _, rfl⟩ := hQi
      exact ⟨rfl, rfl, _, _, rfl, rfl, rfl⟩
    · simp [OSet.inst?] at hQi
      exact absurd hQi.1 (fun h => by cases h)
    · simp at h2

/-- Fixing the (empty) initial draws of the image of game 8 keeps the memory. -/
theorem fdhCvG₈T_fixKey_mem (qH qS : ℕ) (l : List (Val (fdhTabSig P qS)))
    (st : DenSt (fdhTabSig P qS)) :
    (st.fixKey (fdhTabGame P qS (fdhCvG₈ P qH qS)).init l).mem = st.mem := by
  unfold DenSt.fixKey
  cases st.started <;> rfl

/-- A memory and the memory with the table erased and written agree outside the table. -/
theorem fdhTab_agree_write (n : ℕ) (m : Mem (fdhTabSig P n)) (x : Val (fdhTabSig P n)) :
    Mem.AgreeOn (fun y => y ∉ [fdhTabVar]) m
      ((m.erase [fdhTabVar]).write [] [(fdhTabVar, x)]) :=
  Mem.agreeOn_erase_write fdhTabVar m x

/-- The table written at the empty index list, then writes of other variables, is read at the
empty index list. -/
theorem fdhTab_arr_write (n : ℕ) (m : Mem (fdhTabSig P n)) (x : Val (fdhTabSig P n)) (ĩ : List ℕ)
    (bs : List (Var × Val (fdhTabSig P n))) (hbs : fdhTabVar ∉ bs.map Prod.fst) :
    ((m.write [] [(fdhTabVar, x)]).write ĩ bs).arr fdhTabVar [] = some x :=
  Mem.arr_write_write fdhTabVar m x ĩ bs hbs

/-- **The read of the table at the slot of an instance.** At a memory holding the table `t` at
the empty index list, `at(tab, i)` at the index environment binding `1` to `i` reads the entry of
`t` at the slot of `i`. -/
theorem fdhTabAt_evalList (n : ℕ) (m : Mem (fdhTabSig P n)) (t : Fin (n + 1) → P.D)
    (h30 : m.arr fdhTabVar [] = some ⟨Sum.inr FdhTabTy.tab, t⟩) (i : ℕ) :
    Exp.evalList (m.env [(1, i)]) [fdhTabAt P n 1] = [⟨.inl .D, t (fdhTabSlot n i)⟩] := by
  simp [Exp.evalList, Exp.eval, fdhTabAt, Mem.env, h30]
  rfl

/-- **The read of the table at the slot of an instance, after the writes of a call.** At a
memory with the table `t` written at the empty index list, and arguments written that do not
write it, `at(tab, i)` at the index environment binding `1` to `i` reads the entry of `t` at the
slot of `i`. -/
theorem fdhTabAt_eval (n : ℕ) (m : Mem (fdhTabSig P n)) (ĩ : List ℕ)
    (bs : List (Var × Val (fdhTabSig P n))) (hbs : fdhTabVar ∉ bs.map Prod.fst)
    (t : Fin (n + 1) → P.D) (i : ℕ) :
    (Exp.evalList ((((m.erase [fdhTabVar]).write []
        [(fdhTabVar, ⟨Sum.inr FdhTabTy.tab, t⟩)]).write ĩ
      bs).env [(1, i)]) [fdhTabAt P n 1]).headD (fdhTabSig P n).dfltVal =
      ⟨.inl .D, t (fdhTabSlot n i)⟩ := by
  rw [fdhTabAt_evalList P n _ t (fdhTab_arr_write P n _ _ ĩ bs hbs) i]
  rfl

/-- **A call of the signing oracle of game 8 as an average of calls of its eager form.** -/
theorem fdhCvG₈_lazy (qH qS : ℕ) (ρ : ParamVal)
    (k : TKey (fdhTabSig P qS) (fdhTabGame P qS (fdhCvG₈ P qH qS)).init)
    (s : CvConf ((fdhTabGame P qS (fdhCvG₈ P qH qS)).game ρ (fdhTabEnc P qS qH qS)))
    (a : CvCall (fdhCvIface P qH qS)) (j : Fin (qS + 1)) (t : Fin (qS + 1) → P.D)
    (hs : AvailMap.Wf s.st.1.avail)
    (hb : ((fdhCvG₈E P qH qS).game ρ (fdhTabEnc P qS qH qS)).blocked (fdhEraseTab P s) a = false)
    (hsl : fdhOsSlot P qH qS a = some j) :
    (((fdhTabGame P qS (fdhCvG₈ P qH qS)).keyedGame ρ (fdhTabEnc P qS qH qS)).oracle k s a).map
        (Prod.map id (fdhEraseTab P)) =
      (PMF.uniformFintype P.D).bind fun v =>
        (((fdhCvG₈E P qH qS).keyedGame ρ (fdhTabEnc P qS qH qS)).eraseStates
          (fdhEraseTab P)).oracle
          (show TKey (fdhTabSig P qS) (fdhCvG₈E P qH qS).init from (Function.update t j v, ()))
          (fdhEraseTab P s) a := by
  obtain ⟨o, i, m⟩ := a
  cases o <;> simp only [fdhOsSlot, reduceCtorEq] at hsl
  obtain rfl := Option.some.inj hsl
  have hbL := (fdhCvG₈E_blocked P qH qS ρ s _).symm.trans hb
  have hav : (((fdhTabGame P qS (fdhCvG₈ P qH qS)).inst? ρ s.st.1.avail FdhCvOrc.OS
      [(i : Fin qS).val])).isSome = true := by
    simp only [CvGame.blocked, Pkg.den, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not,
      Bool.not_false] at hbL
    exact hbL.1.2
  obtain ⟨⟨ι, xs, b⟩, hi⟩ := Option.isSome_iff_exists.1 hav
  obtain ⟨rfl, rfl, bs, kb, rfl, hbs, hkb⟩ := fdhCvG₈T_inst_OS P qH qS ρ hs _ hi
  have hiE : (fdhCvG₈E P qH qS).inst? ρ (fdhEraseTab P s :
      CvConf ((fdhCvG₈E P qH qS).game ρ (fdhTabEnc P qS qH qS))).st.1.avail FdhCvOrc.OS
      [(i : Fin qS).val] = some ([(1, (i : Fin qS).val)], [(3, .inl .bitstring)],
        .find bs (.assign 12 (fdhTabAt P qS 1) kb)) := by
    refine (fdhCvG₈E_inst? P qH qS ρ _ FdhCvOrc.OS _).trans ?_
    exact (congrArg (Option.map _) hi).trans (by rw [Option.map_some]; rfl)
  have hR : ∀ v : P.D, ((fdhCvG₈E P qH qS).keyedGame ρ (fdhTabEnc P qS qH qS)).oracle
      (show TKey (fdhTabSig P qS) (fdhCvG₈E P qH qS).init from
        (Function.update t (fdhTabSlot qS (i : Fin qS).val) v, ()))
      (fdhEraseTab P s) ⟨FdhCvOrc.OS, i, m⟩ = _ := fun v =>
    Pkg.keyedOracle_unblocked ρ _ _ _ _ _ hb hiE
  rw [Pkg.keyedOracle_unblocked ρ _ _ k s _ hbL hi]
  simp only [UCTransparent.KeyedGame.eraseStates, hR]
  have hsim := simAvg_find_sample ρ fdhTabVar 12 (Sum.inl FdhCvTy.D : (fdhTabSig P qS).Ty) bs kb
    (fdhTabAt P qS 1)
    [(1, (i : Fin qS).val)] (PMF.uniformFintype P.D)
    (fun v => show (fdhTabSig P qS).Car (.inl .D) from v) (PMF.map_id _).symm hbs hkb
    (((DenSt.fixKey (fdhTabGame P qS (fdhCvG₈ P qH qS)).init k.toList s.st.1).mem.write
      (IdxEnv.vals [(1, (i : Fin qS).val)])
      ((List.map Prod.fst [(3, (Sum.inl FdhCvTy.bitstring : (fdhTabSig P qS).Ty))]).zip
        ((fdhTabEnc P qS qH qS).arg FdhCvOrc.OS m))))
    (fun v => ((DenSt.fixKey (fdhCvG₈E P qH qS).init
      (TKey.toList (show TKey (fdhTabSig P qS) (fdhCvG₈E P qH qS).init from
        (Function.update t (fdhTabSlot qS (i : Fin qS).val) v, ())))
      (fdhEraseTab P s :
        CvConf ((fdhCvG₈E P qH qS).game ρ (fdhTabEnc P qS qH qS))).st.1).mem.write
      (IdxEnv.vals [(1, (i : Fin qS).val)])
      ((List.map Prod.fst [(3, (Sum.inl FdhCvTy.bitstring : (fdhTabSig P qS).Ty))]).zip
        ((fdhTabEnc P qS qH qS).arg FdhCvOrc.OS m))))
    [] (fun v => by
      refine Mem.AgreeOn.write ?_ _ _
      have h := fdhTab_agree_write P qS s.st.1.mem
        ⟨Sum.inr FdhTabTy.tab, Function.update t (fdhTabSlot qS (i : Fin qS).val) v⟩
      rw (occs := .pos [1]) [← fdhCvG₈T_fixKey_mem P qH qS k.toList s.st.1] at h
      exact h) (fun v => by
      erw [fdhTabAt_evalList P qS _ _ (fdhTab_arr_write P qS _ _ _ _
        (by simp [fdhTabEnc, PrimSig.extEnc, PrimSig.extV, fdhCvEnc, fdhTabVar])) _]
      simp)
  unfold SimAvg at hsim
  rw [PMF.map_comp]
  have hF : ∀ v : P.D, (Prod.map id (fdhEraseTab P (G' := fdhCvG₈E P qH qS))) ∘ (fun r =>
      (Pkg.ansOf ρ (fdhTabEnc P qS qH qS) (fdhCvG₈E P qH qS) (fdhEraseTab P s)
        ⟨FdhCvOrc.OS, (i, m)⟩
        (DenSt.fixKey (fdhCvG₈E P qH qS).init
          (TKey.toList (show TKey (fdhTabSig P qS) (fdhCvG₈E P qH qS).init from
            (Function.update t (fdhTabSlot qS (i : Fin qS).val) v, ())))
          (fdhEraseTab P s :
            CvConf ((fdhCvG₈E P qH qS).game ρ (fdhTabEnc P qS qH qS))).st.1)
          [(1, (i : Fin qS).val)]
          r).swap) =
      ((Prod.map id (fdhEraseTab P (G' := fdhCvG₈E P qH qS))) ∘ (fun r =>
      (Pkg.ansOf ρ (fdhTabEnc P qS qH qS) (fdhTabGame P qS (fdhCvG₈ P qH qS)) s
        ⟨FdhCvOrc.OS, (i, m)⟩
        (DenSt.fixKey (fdhTabGame P qS (fdhCvG₈ P qH qS)).init k.toList s.st.1)
        [(1, (i : Fin qS).val)]
          r).swap)) := by
    intro v
    funext r
    simp only [Function.comp_apply, Pkg.ansOf, CvGame.ans, CvGame.next, CvGame.out, Prod.swap,
      Prod.map, id, fdhEraseTab, fdhEraseTabSt, DenSt.after]
    unfold DenSt.fixKey
    cases s.st.1.started <;> simp only [Bool.false_eq_true, ↓reduceIte]
  conv_rhs => arg 2; ext v; erw [PMF.map_comp, hF v]
  have hπ : ((Prod.map id (fdhEraseTab P (G' := fdhCvG₈E P qH qS))) ∘ (fun r =>
      (Pkg.ansOf ρ (fdhTabEnc P qS qH qS) (fdhTabGame P qS (fdhCvG₈ P qH qS)) s
        ⟨FdhCvOrc.OS, (i, m)⟩
        (DenSt.fixKey (fdhTabGame P qS (fdhCvG₈ P qH qS)).init k.toList s.st.1)
        [(1, (i : Fin qS).val)]
          r).swap)) =
      (fun x => ((Prod.map id (fdhEraseTab P (G' := fdhCvG₈E P qH qS))) ∘ (fun r =>
      (Pkg.ansOf ρ (fdhTabEnc P qS qH qS) (fdhTabGame P qS (fdhCvG₈ P qH qS)) s
        ⟨FdhCvOrc.OS, (i, m)⟩
        (DenSt.fixKey (fdhTabGame P qS (fdhCvG₈ P qH qS)).init k.toList s.st.1)
        [(1, (i : Fin qS).val)]
          r).swap)) ((x.1, x.2), ())) ∘
        (fun r : (Out (fdhTabSig P qS) × HSt (fdhTabSig P qS)) × Unit =>
          (r.1.1, Mem.erase [fdhTabVar] r.1.2.1, r.1.2.2)) := by
    funext r
    simp only [Function.comp_apply, Pkg.ansOf, CvGame.ans, CvGame.next, CvGame.out, Prod.swap,
      Prod.map, id, fdhEraseTab, fdhEraseTabSt, DenSt.after, Mem.erase_erase]
    have he : Mem.erase ([fdhTabVar] ++ [fdhTabVar]) r.1.2.1 = Mem.erase [fdhTabVar] r.1.2.1 := by
      simp [Mem.erase]
    rw [he]
  generalize hG : ((Prod.map id (fdhEraseTab P (G' := fdhCvG₈E P qH qS))) ∘ (fun r =>
      (Pkg.ansOf ρ (fdhTabEnc P qS qH qS) (fdhTabGame P qS (fdhCvG₈ P qH qS)) s
        ⟨FdhCvOrc.OS, (i, m)⟩
        (DenSt.fixKey (fdhTabGame P qS (fdhCvG₈ P qH qS)).init k.toList s.st.1)
        [(1, (i : Fin qS).val)]
          r).swap)) = G at hπ ⊢
  generalize hF₀ : (fun x : Out (fdhTabSig P qS) × HSt (fdhTabSig P qS) =>
    G ((x.1, x.2), ())) = F at hπ
  subst hπ
  rw [← PMF.map_comp]
  refine (congrArg (PMF.map F) hsim).trans ?_
  rw [PMF.map_bind]
  congr 1
  funext v
  rw [PMF.map_comp]
  rfl


/-- **The declarations of game 8 and the table.** No body of the image of game 8 mentions the
table, the eager form changes only the body of `OS`, and no body of the eager form defines the
table. -/
theorem fdhCvG₈T_decls (qH qS : ℕ) :
    ∀ d ∈ (fdhTabGame P qS (fdhCvG₈ P qH qS)).decls, d.2.2.occurs fdhTabVar = false ∧
      (d.1 ≠ FdhCvOrc.OS → Body.drawToRead 12 (fdhTabAt P qS 1) d.2.2 = d.2.2) ∧
      fdhTabVar ∉ (Body.drawToRead 12 (fdhTabAt P qS 1) d.2.2).defs := by
  simp only [Pkg.decls, Pkg.mapSig, fdhCvG₈, OSet.mapSig, OSet.decls, List.map, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨⟨rfl, fun _ => rfl, by simp [Body.drawToRead, Body.mapSig, Body.defs, fdhTabVar]⟩,
    ⟨rfl, fun _ => rfl, ?_⟩, ⟨rfl, fun h => absurd rfl h, ?_⟩, ⟨rfl, fun _ => rfl, ?_⟩⟩ <;>
  simp [Body.drawToRead, Body.mapSig, Body.defs, Branches.defs, Branches.mapSig, fdhTabVar]

/-- **Calls that agree up to the table.** Two answered calls of games in the extended signature,
from configurations with the same availability, used instances, log and abort flag, at instances
with the same index environment and argument variables whose bodies simulate one another up to
the table from the memories of the calls, have the same successors with the table erased. -/
theorem fdhTab_oracle_erase {n : ℕ} {I : CvIface} {ρ : ParamVal}
    {enc : ExportEnc (fdhTabSig P n) I} (G₁ G₂ G' : Game (fdhTabSig P n) I)
    (k₁ : TKey (fdhTabSig P n) G₁.init) (k₂ : TKey (fdhTabSig P n) G₂.init)
    (c₁ : CvConf (G₁.game ρ enc)) (c₂ : CvConf (G₂.game ρ enc)) (a : CvCall I)
    (hb₁ : (G₁.game ρ enc).blocked c₁ a = false) (hb₂ : (G₂.game ρ enc).blocked c₂ a = false)
    {ι : IdxEnv} {xs : List (Var × (fdhTabSig P n).Ty)}
    {b₁ b₂ : Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n))}
    (hi₁ : G₁.inst? ρ c₁.st.1.avail a.1 (enc.idx a.1 a.2.1) = some (ι, xs, b₁))
    (hi₂ : G₂.inst? ρ c₂.st.1.avail a.1 (enc.idx a.1 a.2.1) = some (ι, xs, b₂))
    (hav : c₁.st.1.avail = c₂.st.1.avail) (hu : c₁.used = c₂.used) (hl : c₁.log = c₂.log)
    (hs : c₁.stopped = c₂.stopped)
    (hsim : Sim ρ (Mem.erase [fdhTabVar]) (Mem.erase [fdhTabVar]) (b₁.lower ρ ι) (b₂.lower ρ ι)
      ((c₁.st.1.fixKey G₁.init k₁.toList).mem.write ι.vals
        ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2)), [])
      ((c₂.st.1.fixKey G₂.init k₂.toList).mem.write ι.vals
        ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2)), [])) :
    ((G₁.keyedGame ρ enc).oracle k₁ c₁ a).map (Prod.map id (fdhEraseTab P (G' := G'))) =
      ((G₂.keyedGame ρ enc).oracle k₂ c₂ a).map (Prod.map id (fdhEraseTab P (G' := G'))) :=
  Pkg.keyedOracle_map_confEraseVar fdhTabVar G₁ G₂ G' k₁ k₂ c₁ c₂ a hb₁ hb₂ hi₁ hi₂ hav hu hl hs
    hsim

/-- Erasing the table twice is erasing it once. -/
theorem fdhEraseTab_idem {n : ℕ} {I : CvIface} {ρ : ParamVal} {enc : ExportEnc (fdhTabSig P n) I}
    {G G' G'' : Game (fdhTabSig P n) I} (c : CvConf (G.game ρ enc)) :
    fdhEraseTab P (G' := G'') (fdhEraseTab P (G' := G') c) = fdhEraseTab P (G' := G'') c :=
  confEraseVar_idem fdhTabVar c

/-- The slot of the instance `i` of `OS` is used exactly when the instance has been called. -/
theorem fdhOsUsed_slot {qH qS : ℕ} {G : CvGame (fdhCvIface P qH qS)} (c : CvConf G)
    (i : Fin qS) : fdhOsUsed P c (fdhTabSlot qS i.val) = c.used FdhCvOrc.OS i := by
  have hi : (fdhTabSlot qS i.val).val = i.val := Nat.mod_eq_of_lt (by omega)
  simp only [fdhOsUsed, hi, i.isLt, dite_true]

/-- A refused call of a keyed game of a game is a point mass at its configuration. -/
theorem fdhTab_keyedOracle_blocked {n : ℕ} {I : CvIface} {ρ : ParamVal}
    {enc : ExportEnc (fdhTabSig P n) I} (G : Game (fdhTabSig P n) I)
    (k : TKey (fdhTabSig P n) G.init)
    (c : CvConf (G.game ρ enc)) (a : CvCall I) (hb : (G.game ρ enc).blocked c a = true) :
    (G.keyedGame ρ enc).oracle k c a = PMF.pure ((none, []), c) :=
  Pkg.keyedOracle_blocked G k c a hb

/-- **The calls of game 8 other than a first call of a slot** run as the calls of the eager form at
every table (the fact `hsame` of `Pkg.indist_of_stateSlots`): a refused call is refused in both,
and an answered call of an oracle other than `OS` runs the same body, which does not read the
table. -/
theorem fdhCvG₈_same (qH qS : ℕ) (ρ : ParamVal)
    (k : TKey (fdhTabSig P qS) (fdhTabGame P qS (fdhCvG₈ P qH qS)).init)
    (s : CvConf ((fdhTabGame P qS (fdhCvG₈ P qH qS)).game ρ (fdhTabEnc P qS qH qS)))
    (a : CvCall (fdhCvIface P qH qS)) (t : Fin (qS + 1) → P.D)
    (hsl : ∀ j, (if ((fdhCvG₈E P qH qS).game ρ (fdhTabEnc P qS qH qS)).blocked
        (fdhEraseTab P s) a then none else fdhOsSlot P qH qS a) = some j →
      fdhOsUsed P (fdhEraseTab P s :
        CvConf ((fdhCvG₈E P qH qS).game ρ (fdhTabEnc P qS qH qS))) j = true) :
    (((fdhTabGame P qS (fdhCvG₈ P qH qS)).keyedGame ρ (fdhTabEnc P qS qH qS)).oracle k s a).map
        (Prod.map id (fdhEraseTab P)) =
      (((fdhCvG₈E P qH qS).keyedGame ρ (fdhTabEnc P qS qH qS)).eraseStates
          (fdhEraseTab P)).oracle
          (show TKey (fdhTabSig P qS) (fdhCvG₈E P qH qS).init from (t, ()))
          (fdhEraseTab P s) a := by
  have hbE := fdhCvG₈E_blocked P qH qS ρ s a
  simp only [UCTransparent.KeyedGame.eraseStates]
  cases hb : ((fdhTabGame P qS (fdhCvG₈ P qH qS)).game ρ (fdhTabEnc P qS qH qS)).blocked s a with
  | true =>
    rw [hb] at hbE
    rw [fdhTab_keyedOracle_blocked P _ k s a hb]
    erw [fdhTab_keyedOracle_blocked P (fdhCvG₈E P qH qS) (t, ()) (fdhEraseTab P s) a hbE]
    simp only [PMF.pure_map]
    erw [PMF.pure_map]
    congr 1
    simp only [Prod.map, id]
    exact Prod.ext rfl (fdhEraseTab_idem P s).symm
  | false =>
    rw [hb] at hbE
    obtain ⟨o, i, m⟩ := a
    have hav : (((fdhTabGame P qS (fdhCvG₈ P qH qS)).inst? ρ s.st.1.avail o
        ((fdhTabEnc P qS qH qS).idx o i))).isSome = true := by
      simp only [CvGame.blocked, Pkg.den, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not,
        Bool.not_false] at hb
      exact hb.1.2
    obtain ⟨⟨ι, xs, b⟩, hi⟩ := Option.isSome_iff_exists.1 hav
    have ho : o ≠ FdhCvOrc.OS := by
      rintro rfl
      have hu := hsl (fdhTabSlot qS (i : Fin qS).val)
        (by simp only [hbE, Bool.false_eq_true, ↓reduceIte, fdhOsSlot])
      have h2 : fdhOsUsed P (fdhEraseTab P s :
          CvConf ((fdhCvG₈E P qH qS).game ρ (fdhTabEnc P qS qH qS)))
          (fdhTabSlot qS (i : Fin qS).val) =
          (fdhEraseTab P s : CvConf ((fdhCvG₈E P qH qS).game ρ (fdhTabEnc P qS qH qS))).used
            FdhCvOrc.OS i := fdhOsUsed_slot P _ i
      rw [h2] at hu
      simp only [CvGame.blocked, Bool.or_eq_false_iff] at hb
      exact absurd hu (by simpa [fdhEraseTab] using hb.1.1.2)
    obtain ⟨hocc, hdr, -⟩ := fdhCvG₈T_decls P qH qS _ (Pkg.inst?_mem_decls ρ _ hi)
    have hiE : (fdhCvG₈E P qH qS).inst? ρ (fdhEraseTab P s :
        CvConf ((fdhCvG₈E P qH qS).game ρ (fdhTabEnc P qS qH qS))).st.1.avail o
        ((fdhTabEnc P qS qH qS).idx o i) = some (ι, xs, b) := by
      refine (fdhCvG₈E_inst? P qH qS ρ _ o _).trans ?_
      exact (congrArg (Option.map _) hi).trans (by rw [Option.map_some, hdr ho])
    refine fdhTab_oracle_erase P _ _ _ k _ s _ _ hb hbE hi hiE rfl rfl rfl rfl ?_
    refine sim_erase_of_agree (ρ := ρ) [fdhTabVar] ι b (by simpa using hocc)
      (Mem.AgreeOn.write ?_ _ _) rfl
    have h := fdhTab_agree_write P qS s.st.1.mem ⟨Sum.inr FdhTabTy.tab, t⟩
    rw (occs := .pos [1]) [← fdhCvG₈T_fixKey_mem P qH qS k.toList s.st.1] at h
    exact h

/-- At a state whose draws of the first activation have not run, fixing the table of the eager
form of game 8 writes it. -/
theorem fdhCvG₈E_fixKey_mem (qH qS : ℕ) (t : Fin (qS + 1) → P.D) (st : DenSt (fdhTabSig P qS))
    (h : st.started = false) :
    (st.fixKey (fdhCvG₈E P qH qS).init
      (TKey.toList (show TKey (fdhTabSig P qS) (fdhCvG₈E P qH qS).init from (t, ())))).mem =
      st.mem.write [] [(fdhTabVar, ⟨Sum.inr FdhTabTy.tab, t⟩)] := by
  simp only [DenSt.fixKey, h, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Two memories with tables written over one memory agree outside the table. -/
theorem fdhTab_agree_write₂ (n : ℕ) (m : Mem (fdhTabSig P n)) (x x' : Val (fdhTabSig P n)) :
    Mem.AgreeOn (fun y => y ∉ [fdhTabVar]) (m.write [] [(fdhTabVar, x)])
      (m.write [] [(fdhTabVar, x')]) :=
  Mem.agreeOn_write_write fdhTabVar m x x'

/-- **The calls of the eager form of game 8 read the table only at the slot of the call** (the
fact `hframe` of `Pkg.indist_of_stateSlots`): from a configuration with the table erased, two
tables that agree at the slot of the call, when it is unused, give the same call. -/
theorem fdhCvG₈E_frame (qH qS : ℕ) (ρ : ParamVal)
    (s : CvConf ((fdhCvG₈E P qH qS).game ρ (fdhTabEnc P qS qH qS)))
    (a : CvCall (fdhCvIface P qH qS)) (t t' : Fin (qS + 1) → P.D)
    (hs : fdhEraseTab P (G' := fdhCvG₈E P qH qS) s = s) (hw : AvailMap.Wf s.st.1.avail)
    (ht : ∀ j, (if ((fdhCvG₈E P qH qS).game ρ (fdhTabEnc P qS qH qS)).blocked s a then none
        else fdhOsSlot P qH qS a) = some j → fdhOsUsed P s j = false → t j = t' j) :
    (((fdhCvG₈E P qH qS).keyedGame ρ (fdhTabEnc P qS qH qS)).eraseStates
        (fdhEraseTab P)).oracle
        (show TKey (fdhTabSig P qS) (fdhCvG₈E P qH qS).init from (t, ())) s a =
      (((fdhCvG₈E P qH qS).keyedGame ρ (fdhTabEnc P qS qH qS)).eraseStates
        (fdhEraseTab P)).oracle
        (show TKey (fdhTabSig P qS) (fdhCvG₈E P qH qS).init from (t', ())) s a := by
  have hst : s.st.1.started = false := (congrArg (fun c => c.st.1.started) hs).symm
  simp only [UCTransparent.KeyedGame.eraseStates]
  cases hb : ((fdhCvG₈E P qH qS).game ρ (fdhTabEnc P qS qH qS)).blocked s a with
  | true =>
    erw [fdhTab_keyedOracle_blocked P _ _ s a hb, fdhTab_keyedOracle_blocked P _ _ s a hb]
  | false =>
    obtain ⟨o, i, m⟩ := a
    have hbL : ((fdhTabGame P qS (fdhCvG₈ P qH qS)).game ρ (fdhTabEnc P qS qH qS)).blocked
        (fdhEraseTab P s) ⟨o, i, m⟩ = false := by
      rw [← fdhCvG₈E_blocked P qH qS ρ, fdhEraseTab_idem, hs, hb]
    have hav : (((fdhTabGame P qS (fdhCvG₈ P qH qS)).inst? ρ s.st.1.avail o
        ((fdhTabEnc P qS qH qS).idx o i))).isSome = true := by
      simp only [CvGame.blocked, Pkg.den, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not,
        Bool.not_false] at hbL
      exact hbL.1.2
    obtain ⟨⟨ι, xs, b⟩, hi⟩ := Option.isSome_iff_exists.1 hav
    obtain ⟨hocc, hdr, -⟩ := fdhCvG₈T_decls P qH qS _ (Pkg.inst?_mem_decls ρ _ hi)
    have hiE : (fdhCvG₈E P qH qS).inst? ρ s.st.1.avail o ((fdhTabEnc P qS qH qS).idx o i) =
        some (ι, xs, Body.drawToRead 12 (fdhTabAt P qS 1) b) := by
      refine (fdhCvG₈E_inst? P qH qS ρ _ o _).trans ?_
      exact (congrArg (Option.map _) hi).trans (by rw [Option.map_some])
    refine fdhTab_oracle_erase P _ _ _ _ _ s s _ hb hb hiE hiE rfl rfl rfl rfl ?_
    rw [fdhCvG₈E_fixKey_mem P qH qS t _ hst, fdhCvG₈E_fixKey_mem P qH qS t' _ hst]
    by_cases ho : o = FdhCvOrc.OS
    · subst ho
      obtain ⟨rfl, rfl, bs, kb, rfl, hbs, hkb⟩ := fdhCvG₈T_inst_OS P qH qS ρ hw _ hi
      have hu : fdhOsUsed P s (fdhTabSlot qS (i : Fin qS).val) = false := by
        refine (fdhOsUsed_slot P s i).trans ?_
        simp only [CvGame.blocked, Bool.or_eq_false_iff] at hb
        exact hb.1.1.2
      have htj := ht _ (by simp only [hb, Bool.false_eq_true, ↓reduceIte, fdhOsSlot]) hu
      rw [show Body.drawToRead 12 (fdhTabAt P qS 1)
          (Body.find bs (.sample 12 (.inl .D) kb)) =
          Body.find bs (.assign 12 (fdhTabAt P qS 1) kb) from rfl]
      refine Body.sim_find_assign_erase ρ fdhTabVar 12 bs kb _ _ hbs hkb _ _ []
        (Mem.AgreeOn.write (fdhTab_agree_write₂ P qS _ _ _) _ _) ?_
      have hx : fdhTabVar ∉
          ((List.map Prod.fst [(3, (Sum.inl FdhCvTy.bitstring : (fdhTabSig P qS).Ty))]).zip
          ((fdhTabEnc P qS qH qS).arg FdhCvOrc.OS m)).map Prod.fst := by
        simp [fdhTabEnc, PrimSig.extEnc, PrimSig.extV, fdhCvEnc, fdhTabVar]
      erw [fdhTabAt_evalList P qS _ _ (fdhTab_arr_write P qS _ _ _ _ hx),
        fdhTabAt_evalList P qS _ _ (fdhTab_arr_write P qS _ _ _ _ hx), htj]
    · rw [hdr ho]
      exact sim_erase_of_agree (ρ := ρ) [fdhTabVar] ι b (by simpa using hocc)
        (Mem.AgreeOn.write (fdhTab_agree_write₂ P qS _ _ _) _ _) rfl

/-- **The outcomes of a call of a keyed game of a game**: a refused call keeps the
configuration; an answered call moves to the configuration of an outcome of the run of the body
of its instance. -/
theorem fdhTab_keyedOracle_support {n : ℕ} {I : CvIface} {ρ : ParamVal}
    {enc : ExportEnc (fdhTabSig P n) I} (G : Game (fdhTabSig P n) I)
    (k : TKey (fdhTabSig P n) G.init) (c : CvConf (G.game ρ enc)) (a : CvCall I)
    (z : CvOut I × CvConf (G.game ρ enc)) (hz : z ∈ ((G.keyedGame ρ enc).oracle k c a).support) :
    ((G.game ρ enc).blocked c a = true ∧ z = ((none, []), c)) ∨
      ((G.game ρ enc).blocked c a = false ∧ ∃ ι xs b r,
        G.inst? ρ c.st.1.avail a.1 (enc.idx a.1 a.2.1) = some (ι, xs, b) ∧
        r ∈ (runL ρ (b.lower ρ ι) ((c.st.1.fixKey G.init k.toList).mem.write ι.vals
          ((xs.map Prod.fst).zip (enc.arg a.1 a.2.2)), [])).support ∧
        z = (G.ansOf ρ enc c a (c.st.1.fixKey G.init k.toList) ι r).swap) :=
  Pkg.keyedOracle_support G k c a z hz

/-- **The availability discipline is kept by the calls of a keyed game.** -/
theorem fdhTab_keyedOracle_wf {n : ℕ} {I : CvIface} {ρ : ParamVal}
    {enc : ExportEnc (fdhTabSig P n) I} (G : Game (fdhTabSig P n) I)
    (k : TKey (fdhTabSig P n) G.init) (c : CvConf (G.game ρ enc)) (a : CvCall I)
    (hc : AvailMap.Wf c.st.1.avail) (z : CvOut I × CvConf (G.game ρ enc))
    (hz : z ∈ ((G.keyedGame ρ enc).oracle k c a).support) : AvailMap.Wf z.2.st.1.avail :=
  Pkg.keyedOracle_wf G k c a hc z hz

/-- The used slots after an answered call: the slot of the call is marked. -/
theorem fdhOsUsed_next {qH qS : ℕ} {G : CvGame (fdhCvIface P qH qS)} (c : CvConf G)
    (a : CvCall (fdhCvIface P qH qS)) (r : G.State × CvRet ((fdhCvIface P qH qS).Res a.1) ×
      List (fdhCvIface P qH qS).Ev) (j : Fin (qS + 1)) :
    fdhOsUsed P (G.ans c a r).1 j = (fdhOsUsed P c j || decide (fdhOsSlot P qH qS a = some j)) := by
  obtain ⟨o, i, m⟩ := a
  obtain ⟨jv, hj⟩ := j
  simp only [CvGame.ans, CvGame.next, fdhOsUsed]
  cases o with
  | OS =>
    have hs : ∀ i' : Fin qS, (fdhTabSlot qS i'.val = ⟨jv, hj⟩) ↔ i'.val = jv := fun i' => by
      simp only [fdhTabSlot, Fin.mk.injEq]
      rw [Nat.mod_eq_of_lt (by omega)]
    by_cases hjq : jv < qS
    · simp only [hjq, dite_true, fdhOsSlot, Option.some.injEq]
      by_cases hij : (i : Fin qS).val = jv
      · have hi : (⟨jv, hjq⟩ : Fin qS) = i := Fin.ext hij.symm
        erw [hi, Function.update_self]
        rw [@Function.update_self _ _ ((fdhCvIface P qH qS).decIdx FdhCvOrc.OS)]
        simp [(hs _).2 hij]
      · have hne : (⟨jv, hjq⟩ : Fin qS) ≠ i := fun h => hij (by rw [← h])
        erw [Function.update_self, Function.update_of_ne hne]
        have hns : ¬ fdhTabSlot qS (i : Fin qS).val = ⟨jv, hj⟩ := fun h => hij ((hs _).1 h)
        simp [hns]
    · simp only [hjq, dite_false, fdhOsSlot, Option.some.injEq, Bool.false_or]
      symm
      simp only [decide_eq_false_iff_not]
      intro h
      exact hjq (((hs _).1 h) ▸ (i : Fin qS).isLt)
  | Ogen | OH | OT =>
    simp [fdhOsSlot, Function.update]

/-- No argument variable of a declaration of game 8 is the table. -/
theorem fdhCvG₈T_decls_args (qH qS : ℕ) :
    ∀ d ∈ (fdhTabGame P qS (fdhCvG₈ P qH qS)).decls, fdhTabVar ∉ d.2.1.map Prod.fst := by
  simp only [Pkg.decls, Pkg.mapSig, fdhCvG₈, OSet.mapSig, OSet.decls, List.map, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mapTyPair, fdhTabVar]

/-- **The memory of a call of the eager form of game 8 holds the table of the key**, and agrees
outside the table with the memory of the call from the configuration with the table erased, when
the table of the key is in the memory once the first activation has run. -/
theorem fdhCvG₈E_fixKey_tab (qH qS : ℕ) (t : Fin (qS + 1) → P.D) (st : DenSt (fdhTabSig P qS))
    (hk : st.started = true → st.mem.arr fdhTabVar [] = some ⟨Sum.inr FdhTabTy.tab, t⟩) :
    (st.fixKey (fdhCvG₈E P qH qS).init
      (TKey.toList (show TKey (fdhTabSig P qS) (fdhCvG₈E P qH qS).init from (t, ())))).mem.arr
        fdhTabVar [] = some ⟨Sum.inr FdhTabTy.tab, t⟩ ∧
    Mem.AgreeOn (fun y => y ∉ [fdhTabVar])
      ((st.mem.erase [fdhTabVar]).write [] [(fdhTabVar, ⟨Sum.inr FdhTabTy.tab, t⟩)])
      (st.fixKey (fdhCvG₈E P qH qS).init
        (TKey.toList (show TKey (fdhTabSig P qS) (fdhCvG₈E P qH qS).init from (t, ())))).mem := by
  cases h : st.started with
  | true =>
    have hf : st.fixKey (fdhCvG₈E P qH qS).init
        (TKey.toList (show TKey (fdhTabSig P qS) (fdhCvG₈E P qH qS).init from (t, ()))) = st := by
      simp [DenSt.fixKey, h]
    rw [hf]
    have ha := fdhTab_agree_write P qS st.mem ⟨Sum.inr FdhTabTy.tab, t⟩
    exact ⟨hk h, fun y hy => (ha.1 y hy).symm, ha.2.1.symm, ha.2.2.symm⟩
  | false =>
    rw [fdhCvG₈E_fixKey_mem P qH qS t st h]
    refine ⟨fdhTab_arr_write P qS _ _ [] [] (by simp), fun y hy => ?_, rfl, rfl⟩
    have hy' : y ≠ fdhTabVar := by simpa using hy
    rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using hy'),
      Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using hy')]
    simp [Mem.erase, hy']

/-- Erasing the table keeps the refusals of the eager form of game 8. -/
theorem fdhCvG₈E_blocked_erase (qH qS : ℕ) (ρ : ParamVal)
    (c : CvConf ((fdhCvG₈E P qH qS).game ρ (fdhTabEnc P qS qH qS)))
    (a : CvCall (fdhCvIface P qH qS)) :
    ((fdhCvG₈E P qH qS).game ρ (fdhTabEnc P qS qH qS)).blocked
        (fdhEraseTab P (G' := fdhCvG₈E P qH qS) c) a =
      ((fdhCvG₈E P qH qS).game ρ (fdhTabEnc P qS qH qS)).blocked c a := by
  simp only [CvGame.blocked, fdhEraseTab]
  congr 2
  simp only [Pkg.den, fdhEraseTabSt]
  rw [fdhCvG₈E_guardOk P qH qS ρ _ c.st.1.mem, fdhCvG₈E_guardOk P qH qS ρ c.st.1.mem c.st.1.mem]

/-- **The calls of the eager form of game 8 do not read the erased part of a configuration**
(the fact `herase` of `Pkg.indist_of_stateSlots`): when the table of the key is in the memory
once the first activation has run, a call from a configuration and from the configuration with
the table erased have the same successors with the table erased. -/
theorem fdhCvG₈E_erase (qH qS : ℕ) (ρ : ParamVal) (t : Fin (qS + 1) → P.D)
    (s : CvConf ((fdhCvG₈E P qH qS).game ρ (fdhTabEnc P qS qH qS)))
    (a : CvCall (fdhCvIface P qH qS)) (hw : AvailMap.Wf s.st.1.avail)
    (hk : s.st.1.started = true → s.st.1.mem.arr fdhTabVar [] =
      some ⟨Sum.inr FdhTabTy.tab, t⟩) :
    (((fdhCvG₈E P qH qS).keyedGame ρ (fdhTabEnc P qS qH qS)).oracle
        (show TKey (fdhTabSig P qS) (fdhCvG₈E P qH qS).init from (t, ()))
        (fdhEraseTab P (G' := fdhCvG₈E P qH qS) s) a).map
        (Prod.map id (fdhEraseTab P (G' := fdhCvG₈E P qH qS))) =
      (((fdhCvG₈E P qH qS).keyedGame ρ (fdhTabEnc P qS qH qS)).oracle
        (show TKey (fdhTabSig P qS) (fdhCvG₈E P qH qS).init from (t, ())) s a).map
        (Prod.map id (fdhEraseTab P (G' := fdhCvG₈E P qH qS))) := by
  have hbE := fdhCvG₈E_blocked_erase P qH qS ρ s a
  cases hb : ((fdhCvG₈E P qH qS).game ρ (fdhTabEnc P qS qH qS)).blocked s a with
  | true =>
    rw [hb] at hbE
    erw [fdhTab_keyedOracle_blocked P _ _ _ a hbE, fdhTab_keyedOracle_blocked P _ _ s a hb]
    simp only [PMF.pure_map, Prod.map, id]
    rw [fdhEraseTab_idem]
  | false =>
    rw [hb] at hbE
    obtain ⟨o, i, m⟩ := a
    have hbL : ((fdhTabGame P qS (fdhCvG₈ P qH qS)).game ρ (fdhTabEnc P qS qH qS)).blocked
        (fdhEraseTab P s) ⟨o, i, m⟩ = false := by
      rw [← fdhCvG₈E_blocked P qH qS ρ, fdhEraseTab_idem, hbE]
    have hav : (((fdhTabGame P qS (fdhCvG₈ P qH qS)).inst? ρ s.st.1.avail o
        ((fdhTabEnc P qS qH qS).idx o i))).isSome = true := by
      simp only [CvGame.blocked, Pkg.den, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not,
        Bool.not_false] at hbL
      exact hbL.1.2
    obtain ⟨⟨ι, xs, b⟩, hi⟩ := Option.isSome_iff_exists.1 hav
    obtain ⟨hocc, hdr, -⟩ := fdhCvG₈T_decls P qH qS _ (Pkg.inst?_mem_decls ρ _ hi)
    have hiE : (fdhCvG₈E P qH qS).inst? ρ s.st.1.avail o ((fdhTabEnc P qS qH qS).idx o i) =
        some (ι, xs, Body.drawToRead 12 (fdhTabAt P qS 1) b) := by
      refine (fdhCvG₈E_inst? P qH qS ρ _ o _).trans ?_
      exact (congrArg (Option.map _) hi).trans (by rw [Option.map_some])
    refine fdhTab_oracle_erase P _ _ _ _ _ _ s _ hbE hb hiE hiE rfl rfl rfl rfl ?_
    obtain ⟨h30, hag⟩ := fdhCvG₈E_fixKey_tab P qH qS t s.st.1 hk
    rw [show (fdhEraseTab P (G' := fdhCvG₈E P qH qS) s).st.1 = fdhEraseTabSt P qS s.st.1 from rfl,
      fdhCvG₈E_fixKey_mem P qH qS t _ rfl]
    simp only [fdhEraseTabSt]
    by_cases ho : o = FdhCvOrc.OS
    · subst ho
      obtain ⟨rfl, rfl, bs, kb, rfl, hbs, hkb⟩ := fdhCvG₈T_inst_OS P qH qS ρ hw _ hi
      rw [show Body.drawToRead 12 (fdhTabAt P qS 1)
          (Body.find bs (.sample 12 (.inl .D) kb)) =
          Body.find bs (.assign 12 (fdhTabAt P qS 1) kb) from rfl]
      refine Body.sim_find_assign_erase ρ fdhTabVar 12 bs kb _ _ hbs hkb _ _ []
        (Mem.AgreeOn.write hag _ _) ?_
      have hx : fdhTabVar ∉
          ((List.map Prod.fst [(3, (Sum.inl FdhCvTy.bitstring : (fdhTabSig P qS).Ty))]).zip
          ((fdhTabEnc P qS qH qS).arg FdhCvOrc.OS m)).map Prod.fst := by
        simp [fdhTabEnc, PrimSig.extEnc, PrimSig.extV, fdhCvEnc, fdhTabVar]
      exact (fdhTabAt_evalList P qS _ t
        ((congrFun (Mem.write_arr_eq_of_not_mem _ _ _ _ hx) []).trans h30) _).trans
          (fdhTabAt_evalList P qS _ t (fdhTab_arr_write P qS _ _ _ _ hx) _).symm
    · rw [hdr ho]
      exact sim_erase_of_agree (ρ := ρ) [fdhTabVar] ι b (by simpa using hocc)
        (Mem.AgreeOn.write hag _ _) rfl

/-- **The calls of the eager form of game 8 keep the table of the key** and the availability
discipline: the invariant of `fdhCvG₈E_erase`. -/
theorem fdhCvG₈E_presR (qH qS : ℕ) (ρ : ParamVal) (t : Fin (qS + 1) → P.D)
    (s : CvConf ((fdhCvG₈E P qH qS).game ρ (fdhTabEnc P qS qH qS)))
    (a : CvCall (fdhCvIface P qH qS)) (hw : AvailMap.Wf s.st.1.avail)
    (hk : s.st.1.started = true → s.st.1.mem.arr fdhTabVar [] =
      some ⟨Sum.inr FdhTabTy.tab, t⟩)
    (z : CvOut (fdhCvIface P qH qS) × CvConf ((fdhCvG₈E P qH qS).game ρ (fdhTabEnc P qS qH qS)))
    (hz : z ∈ (((fdhCvG₈E P qH qS).keyedGame ρ (fdhTabEnc P qS qH qS)).oracle
      (show TKey (fdhTabSig P qS) (fdhCvG₈E P qH qS).init from (t, ())) s a).support) :
    AvailMap.Wf z.2.st.1.avail ∧
      (z.2.st.1.started = true → z.2.st.1.mem.arr fdhTabVar [] =
        some ⟨Sum.inr FdhTabTy.tab, t⟩) := by
  refine ⟨fdhTab_keyedOracle_wf P _ _ s a hw z hz, ?_⟩
  rcases fdhTab_keyedOracle_support P _ _ s a z hz with ⟨-, rfl⟩ | ⟨-, ι, xs, b, r, hi, hr, rfl⟩
  · exact hk
  · intro _
    rw [fdhCvG₈E_inst?, Option.map_eq_some_iff] at hi
    obtain ⟨⟨ι₀, xs₀, b₀⟩, hi₀, he⟩ := hi
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have hd := Pkg.inst?_mem_decls ρ _ hi₀
    obtain ⟨-, -, hdefs⟩ := fdhCvG₈T_decls P qH qS _ hd
    have hargs := fdhCvG₈T_decls_args P qH qS _ hd
    have hret := OracleAdv.returns_of_mem_support_run (noOracle Unit) _ () r hr
    have h := Body.run_arr_eq ρ _ _ _ hret fdhTabVar [] (Or.inl hdefs)
    simp only [Pkg.ansOf, CvGame.ans, CvGame.next, Prod.swap, DenSt.after]
    rw [h]
    simp only
    rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (fun hx => hargs (by
      obtain ⟨p, hp, hpx⟩ := List.mem_map.1 hx
      exact hpx ▸ (List.of_mem_zip hp).1))]
    exact (fdhCvG₈E_fixKey_tab P qH qS t s.st.1 hk).1

/-- **Game 8 and its eager form realize one another with bound `0`**, in the extended signature:
`Pkg.indist_of_stateSlots` at the image of game 8 and `fdhCvG₈E`, with the table of
`Fin (qS + 1) → D` drawn in the first activation, the states of the eager form compared with the
table erased (`fdhEraseTab`), the slot of an answered call of `OS` at the index `i` the slot of
`i`, used once the instance `i` has been called. -/
theorem fdhCvG₈T_indist_G₈E (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhTabGame P qS (fdhCvG₈ P qH qS)).game ρ (fdhTabEnc P qS qH qS)).sys
        ((fdhCvG₈E P qH qS).game ρ (fdhTabEnc P qS qH qS)).sys (fun _ _ => 0) ∧
      Indist ((fdhCvG₈E P qH qS).game ρ (fdhTabEnc P qS qH qS)).sys
        ((fdhTabGame P qS (fdhCvG₈ P qH qS)).game ρ (fdhTabEnc P qS qH qS)).sys (fun _ _ => 0) := by
  refine Pkg.indist_of_stateSlots ρ (fdhTabEnc P qS qH qS) (fdhTabGame P qS (fdhCvG₈ P qH qS))
    (fdhCvG₈E P qH qS) (ι := Fin (qS + 1)) (X := P.D)
    (fun _ t => (show TKey (fdhTabSig P qS) (fdhCvG₈E P qH qS).init from (t, ())))
    (fdhCvG₈E_keyDist P qH qS) (fdhEraseTab P)
    (fun k c => AvailMap.Wf c.st.1.avail ∧
      (c.st.1.started = true → c.st.1.mem.arr fdhTabVar [] =
        some ⟨Sum.inr FdhTabTy.tab, k.1⟩))
    ?_ ?_ ?_
    (fun c a => if ((fdhCvG₈E P qH qS).game ρ (fdhTabEnc P qS qH qS)).blocked c a then none
      else fdhOsSlot P qH qS a)
    (fun c j => fdhOsUsed P c j)
    (fun _ c => fdhEraseTab P (G' := fdhCvG₈E P qH qS) c = c ∧ AvailMap.Wf c.st.1.avail)
    (none, []) ?_ ?_ ?_ ?_ ?_
    (fun _ c => fdhEraseTab P c) (fun _ c => AvailMap.Wf c.st.1.avail) ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun _ => ⟨AvailMap.wf_initSt _, fun h => absurd h Bool.false_ne_true⟩
  · rintro ⟨t, ⟨⟩⟩ s a hs z hz
    exact fdhCvG₈E_presR P qH qS ρ t s a hs.1 hs.2 z hz
  · rintro ⟨t, ⟨⟩⟩ s a hs
    exact fdhCvG₈E_erase P qH qS ρ t s a hs.1 hs.2
  · exact fun _ => ⟨fdhEraseTab_idem P _, AvailMap.wf_initSt (fdhCvG₈E P qH qS)⟩
  · intro _ t s a hs z hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    exact ⟨fdhEraseTab_idem P _, fdhTab_keyedOracle_wf P _ _ s a hs.2 y hy⟩
  · exact fun _ s a t t' hs ht => fdhCvG₈E_frame P qH qS ρ s a t t' hs.1 hs.2 ht
  · intro _ t s a hs z hz j
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    change fdhOsUsed P y.2 j = _
    rcases fdhTab_keyedOracle_support P _ _ s a y hy with ⟨hb, rfl⟩ |
      ⟨hb, ι, xs, b, r, -, -, rfl⟩
    · simp [hb]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Pkg.ansOf, Prod.swap]
      exact fdhOsUsed_next P s a _ j
  · intro j
    simp only [fdhOsUsed, fdhEraseTab]
    split <;> rfl
  · exact fun _ => AvailMap.wf_initSt _
  · exact fun k s a hs z hz => fdhTab_keyedOracle_wf P _ k s a hs z hz
  · exact fun _ s hs => ⟨fdhEraseTab_idem P s, hs⟩
  · exact fun _ => rfl
  · intro k s a j t hs hsl _
    cases hb : ((fdhCvG₈E P qH qS).game ρ (fdhTabEnc P qS qH qS)).blocked (fdhEraseTab P s) a with
    | true => simp [hb] at hsl
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hsl
      exact fdhCvG₈_lazy P qH qS ρ k s a j t hs hb hsl
  · exact fun k s a t _ hsl => fdhCvG₈_same P qH qS ρ k s a t hsl

/-- **Game 8 of the trace and its eager form realize one another with bound `0`**: game 8 in the
signature of `fdh.ocv` and its image in the extended signature realize one another
(`fdhTabGame_indist`), and so do the image and the eager form (`fdhCvG₈T_indist_G₈E`). -/
theorem fdhCvG₈_indist_G₈E (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₈ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
        ((fdhCvG₈E P qH qS).game ρ (fdhTabEnc P qS qH qS)).sys (fun _ _ => 0) ∧
      Indist ((fdhCvG₈E P qH qS).game ρ (fdhTabEnc P qS qH qS)).sys
        ((fdhCvG₈ P qH qS).game ρ (fdhCvEnc P qH qS)).sys (fun _ _ => 0) := by
  obtain ⟨h₁, h₂⟩ := fdhTabGame_indist P qS qH qS ρ (fdhCvG₈ P qH qS) (fdhCvG₈_noAppPat P qH qS)
  obtain ⟨h₃, h₄⟩ := fdhCvG₈T_indist_G₈E P qH qS ρ
  exact ⟨by simpa using h₂.trans h₃, by simpa using h₄.trans h₁⟩

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH
