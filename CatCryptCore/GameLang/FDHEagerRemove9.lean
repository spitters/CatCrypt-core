/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.FDHEagerRemove

/-!
# FDH: game 9 against its eager form with both groups on one table

Game 9 of the trace of `fdh.ocv` draws the preimage `x` (variable `22`) of `OH` and the preimage
`x_1` (variable `21`) of `OS` lazily, where game 8 drew their images. Its eager form `fdhCvG₉ER`
reads them off one table, `OH` at the even and `OS` at the odd slot, as the eager form of game 8
(`GameLang/FDHEagerRemove.lean`), whose slots, marks and their facts it shares; the facts that read
the bodies of the game are those of game 8 at game 9.

## Main results

* `fdhRem9X`, `fdhRem9T`, `fdhCvG₉ER` — the drawn variables, the body map and the eager form.
* `fdhCvG₉ER_lazy`, `fdhCvG₉ER_same`, `fdhCvG₉ER_frame`, `fdhCvG₉ER_erase`, `fdhCvG₉ER_presR` — the
  per-call facts of `Pkg.indist_of_stateSlots`.
* `fdhCvG₉T_indist_G₉ER`, `fdhCvG₉_indist_G₉ER` — game 9 and its eager form realize one
  another with bound `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCTransparent

variable (P : FdhCvPrims)

section Defs

variable (n : ℕ)

/-- The variable a drawing oracle of game 9 draws: `x` (`22`) for `OH`, `x_1` (`21`) for `OS`. -/
def fdhRem9X : FdhCvOrc → Var
  | .OH => 22
  | .OS => 21
  | _ => 0

/-- The body map of the eager form: the draws of `22` and `21` replaced by the reads of the
table. -/
noncomputable def fdhRem9T (b : Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n))) :
    Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n)) :=
  Body.drawToRead 22 (fdhRemAt P n .OH) (Body.drawToRead 21 (fdhRemAt P n .OS) b)

/-- **The eager form of game 9 with both groups on one table**, in the extended signature with
`n + 1` slots. -/
noncomputable def fdhCvG₉ER (qH qS : ℕ) : Game (fdhTabSig P n) (fdhCvIface P qH qS) :=
  { (fdhTabGame P n (fdhCvG₉ P qH qS)).mapBody (fdhRem9T P n) with
    init := [(fdhTabVar, Sum.inr FdhTabTy.tab)] }

end Defs

/-- **The initial draws of the eager form** are those of the image of game 9 followed by a
uniform table. -/
theorem fdhCvG₉ER_keyDist (n qH qS : ℕ) :
    tkeyDist (fdhCvG₉ER P n qH qS).init =
      (tkeyDist (fdhTabGame P n (fdhCvG₉ P qH qS)).init).bind fun _ =>
        (PMF.uniformFintype (Fin (n + 1) → P.D)).map fun t =>
          (show TKey (fdhTabSig P n) (fdhCvG₉ER P n qH qS).init from (t, ())) := by
  change (PMF.uniformFintype (Fin (n + 1) → P.D)).bind (fun v => (PMF.pure ()).map fun k => (v, k))
    = (PMF.pure ()).bind fun _ => (PMF.uniformFintype (Fin (n + 1) → P.D)).map fun t => (t, ())
  rw [PMF.pure_bind]
  simp only [PMF.pure_map]
  exact PMF.bind_pure_comp _ _

/-- The instances of the eager form are those of the image of game 9, with their bodies
mapped. -/
theorem fdhCvG₉ER_inst? (n qH qS : ℕ) (ρ : ParamVal) (av : AvailMap)
    (o : (fdhCvIface P qH qS).Orc) (ĩ : List ℕ) :
    (fdhCvG₉ER P n qH qS).inst? ρ av o ĩ =
      ((fdhTabGame P n (fdhCvG₉ P qH qS)).inst? ρ av o ĩ).map
        fun r => (r.1, r.2.1, fdhRem9T P n r.2.2) :=
  Pkg.inst?_mapBody (T := fdhRem9T P n) ρ (fdhTabGame P n (fdhCvG₉ P qH qS)) av o ĩ

/-- The guards of the image of game 9 are empty. -/
theorem fdhCvG₉T_guards_n (n qH qS : ℕ) :
    (fdhTabGame P n (fdhCvG₉ P qH qS)).allDecl (fun _ _ g => g.isEmpty) = true := by
  rfl

/-- The guards of the eager form hold as those of the image of game 9, at every memory. -/
theorem fdhCvG₉ER_guardOk (n qH qS : ℕ) (ρ : ParamVal) (m m' : Mem (fdhTabSig P n))
    (av : AvailMap) (o : (fdhCvIface P qH qS).Orc) (ĩ : List ℕ) :
    (fdhCvG₉ER P n qH qS).guardOk ρ m av o ĩ =
      (fdhTabGame P n (fdhCvG₉ P qH qS)).guardOk ρ m' av o ĩ := by
  unfold Pkg.guardOk
  have he : (fdhCvG₉ER P n qH qS).guard? ρ av o ĩ =
      (fdhTabGame P n (fdhCvG₉ P qH qS)).guard? ρ av o ĩ :=
    Pkg.guard?_mapBody (T := fdhRem9T P n) ρ (fdhTabGame P n (fdhCvG₉ P qH qS)) av o ĩ
  rw [he]
  cases h : (fdhTabGame P n (fdhCvG₉ P qH qS)).guard? ρ av o ĩ with
  | none => rfl
  | some r =>
    obtain ⟨ι, g⟩ := r
    obtain ⟨_, _, hgd⟩ := Pkg.allDecl_guard? ρ _ _ (fdhCvG₉T_guards_n P n qH qS) h
    simp only [List.isEmpty_iff] at hgd
    subst hgd
    rfl

/-- **Availability in the eager form**: the instances available at a state with the table erased
are those of the image of game 9 at the state. -/
theorem fdhCvG₉ER_avail (n qH qS : ℕ) (ρ : ParamVal) (st : DenSt (fdhTabSig P n))
    (o : (fdhCvIface P qH qS).Orc) (i : (fdhCvIface P qH qS).Idx o) :
    ((fdhCvG₉ER P n qH qS).den ρ (fdhTabEnc P n qH qS)).avail (fdhEraseTabSt P n st) o i =
      ((fdhTabGame P n (fdhCvG₉ P qH qS)).den ρ (fdhTabEnc P n qH qS)).avail st o i := by
  simp only [Pkg.den, fdhEraseTabSt, fdhCvG₉ER_inst?, Option.isSome_map]

/-- **Argument checks in the eager form**: a call at a state with the table erased passes its
argument check exactly when it passes it in the image of game 9 at the state. -/
theorem fdhCvG₉ER_acc (n qH qS : ℕ) (ρ : ParamVal) (st : DenSt (fdhTabSig P n))
    (o : (fdhCvIface P qH qS).Orc) (i : (fdhCvIface P qH qS).Idx o)
    (x : (fdhCvIface P qH qS).Arg o) :
    ((fdhCvG₉ER P n qH qS).den ρ (fdhTabEnc P n qH qS)).acc (fdhEraseTabSt P n st) o i x =
      ((fdhTabGame P n (fdhCvG₉ P qH qS)).den ρ (fdhTabEnc P n qH qS)).acc st o i x := by
  simp only [Pkg.den, fdhEraseTabSt, fdhCvG₉ER_guardOk P n qH qS ρ _ st.mem]

/-- **Refusals of the eager form**: a call is refused at a configuration with the table erased
exactly when the image of game 9 refuses it. -/
theorem fdhCvG₉ER_blocked (n qH qS : ℕ) (ρ : ParamVal)
    (s : CvConf ((fdhTabGame P n (fdhCvG₉ P qH qS)).game ρ (fdhTabEnc P n qH qS)))
    (a : CvCall (fdhCvIface P qH qS)) :
    ((fdhCvG₉ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).blocked (fdhEraseTab P s) a =
      ((fdhTabGame P n (fdhCvG₉ P qH qS)).game ρ (fdhTabEnc P n qH qS)).blocked s a := by
  simp only [CvGame.blocked, fdhEraseTab]
  rw [fdhCvG₉ER_avail P n qH qS ρ s.st.1 a.1 a.2.1,
    fdhCvG₉ER_acc P n qH qS ρ s.st.1 a.1 a.2.1 a.2.2]

/-- **The instances of the drawing oracles in the image of game 9**, under the availability
discipline: the instance `i` of `OH` or `OS` runs at the index environment binding its
replication index to `i`, with its argument variable, and its body searches by `find` and draws
its preimage in its else branch, neither mentioning the table. -/
theorem fdhCvG₉T_inst_draw (n qH qS : ℕ) (ρ : ParamVal) {av : AvailMap} (hav : AvailMap.Wf av)
    (o : FdhCvOrc) (ho : o = .OH ∨ o = .OS) (i : ℕ)
    {r : IdxEnv × List (Var × (fdhTabSig P n).Ty) ×
      Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n))}
    (h : (fdhTabGame P n (fdhCvG₉ P qH qS)).inst? ρ av o [i] = some r) :
    r.1 = [(fdhRemRep o, i)] ∧ r.2.1 = [(fdhRemArg o, .inl .bitstring)] ∧ ∃ bs k,
      r.2.2 = .find bs (.sample (fdhRem9X o) (.inl .D) k) ∧
        bs.occurs fdhTabVar = false ∧ k.occurs fdhTabVar = false := by
  obtain ⟨sp, pre, ι, Q, ι₂, hι, hQ, hQi, h1, h2⟩ := Pkg.inst?_ext ρ _ _ _ h
  rcases sp with _ | n'
  · simp [Pkg.oset?, Pkg.mapSig, fdhCvG₉, OSet.mapSig] at hQ
    subst hQ
    rcases ho with rfl | rfl <;> simp [OSet.inst?, id] at hQi
  · have hn : n' = 1 := by
      by_contra hn
      simp [Pkg.oset?, Pkg.mapSig, fdhCvG₉, OSet.mapSig] at hQ
      exact hn hQ.1.symm
    subst hn
    simp [Pkg.oset?, Pkg.mapSig, fdhCvG₉, OSet.mapSig] at hQ
    subst hQ
    rcases pre with _ | ⟨i', _ | ⟨_, _⟩⟩
    · have hι0 : ι = [] := by
        have := hav _ _ _ hι
        simpa [IdxEnv.vals] using this
      subst hι0
      simp only [List.length_nil, List.drop_zero] at hQi
      rcases ho with rfl | rfl <;> simp [OSet.inst?, id] at hQi <;>
        obtain ⟨_, _, rfl⟩ := hQi <;> exact ⟨rfl, rfl, _, _, rfl, rfl, rfl⟩
    · rcases ho with rfl | rfl <;> simp [OSet.inst?] at hQi <;>
        exact absurd hQi.1 (fun h => by cases h)
    · simp at h2

/-- The body map at a drawing body: the draw becomes the read of the table at the slot. -/
theorem fdhRem9T_draw (n : ℕ) (o : FdhCvOrc) (ho : o = .OH ∨ o = .OS)
    (bs : Branches (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n)))
    (k : Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n))) :
    fdhRem9T P n (.find bs (.sample (fdhRem9X o) (.inl .D) k)) =
      .find bs (.assign (fdhRem9X o) (fdhRemAt P n o) k) := by
  rcases ho with rfl | rfl <;> simp [fdhRem9T, Body.drawToRead, fdhRem9X]

/-- **The declarations of game 9 and the table.** No body of the image of game 9 mentions the
table, the body map changes only the bodies of `OH` and `OS`, and no mapped body defines the
table. -/
theorem fdhCvG₉T_decls_n (n qH qS : ℕ) :
    ∀ d ∈ (fdhTabGame P n (fdhCvG₉ P qH qS)).decls, d.2.2.occurs fdhTabVar = false ∧
      (d.1 ≠ FdhCvOrc.OH → d.1 ≠ FdhCvOrc.OS → fdhRem9T P n d.2.2 = d.2.2) ∧
      fdhTabVar ∉ (fdhRem9T P n d.2.2).defs := by
  simp only [Pkg.decls, Pkg.mapSig, fdhCvG₉, OSet.mapSig, OSet.decls, List.map, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨⟨rfl, fun _ _ => rfl, by simp [fdhRem9T, Body.drawToRead, Body.mapSig, Body.defs,
      fdhTabVar]⟩, ⟨rfl, fun h => absurd rfl h, ?_⟩, ⟨rfl, fun _ h => absurd rfl h, ?_⟩,
    ⟨rfl, fun _ _ => rfl, ?_⟩⟩ <;>
  simp [fdhRem9T, Body.drawToRead, Body.mapSig, Body.defs, Branches.defs, Branches.mapSig,
    fdhTabVar]

/-- No argument variable of a declaration of game 9 is the table. -/
theorem fdhCvG₉T_decls_args_n (n qH qS : ℕ) :
    ∀ d ∈ (fdhTabGame P n (fdhCvG₉ P qH qS)).decls, fdhTabVar ∉ d.2.1.map Prod.fst := by
  simp only [Pkg.decls, Pkg.mapSig, fdhCvG₉, OSet.mapSig, OSet.decls, List.map, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mapTyPair, fdhTabVar]

/-- Fixing the (empty) initial draws of the image of game 9 keeps the memory. -/
theorem fdhCvG₉T_fixKey_mem_n (n qH qS : ℕ) (l : List (Val (fdhTabSig P n)))
    (st : DenSt (fdhTabSig P n)) :
    (st.fixKey (fdhTabGame P n (fdhCvG₉ P qH qS)).init l).mem = st.mem := by
  unfold DenSt.fixKey
  cases st.started <;> rfl

/-- At a state whose draws of the first activation have not run, fixing the table of the eager
form writes it. -/
theorem fdhCvG₉ER_fixKey_mem (n qH qS : ℕ) (t : Fin (n + 1) → P.D) (st : DenSt (fdhTabSig P n))
    (h : st.started = false) :
    (st.fixKey (fdhCvG₉ER P n qH qS).init
      (TKey.toList (show TKey (fdhTabSig P n) (fdhCvG₉ER P n qH qS).init from (t, ())))).mem =
      st.mem.write [] [(fdhTabVar, ⟨Sum.inr FdhTabTy.tab, t⟩)] := by
  simp only [DenSt.fixKey, h, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- **A drawing call of game 9 as an average of calls of its eager form** (the fact `hlazy` of
`Pkg.indist_of_stateSlots`). -/
theorem fdhCvG₉ER_lazy (n qH qS : ℕ) (ρ : ParamVal)
    (k : TKey (fdhTabSig P n) (fdhTabGame P n (fdhCvG₉ P qH qS)).init)
    (s : CvConf ((fdhTabGame P n (fdhCvG₉ P qH qS)).game ρ (fdhTabEnc P n qH qS)))
    (a : CvCall (fdhCvIface P qH qS)) (j : Fin (n + 1)) (t : Fin (n + 1) → P.D)
    (hs : AvailMap.Wf s.st.1.avail)
    (hb : ((fdhCvG₉ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).blocked (fdhEraseTab P s) a =
      false)
    (hsl : fdhRemSlot P n qH qS a = some j) :
    (((fdhTabGame P n (fdhCvG₉ P qH qS)).keyedGame ρ (fdhTabEnc P n qH qS)).oracle k s a).map
        (Prod.map id (fdhEraseTab P)) =
      (PMF.uniformFintype P.D).bind fun v =>
        (((fdhCvG₉ER P n qH qS).keyedGame ρ (fdhTabEnc P n qH qS)).eraseStates
          (fdhEraseTab P)).oracle
          (show TKey (fdhTabSig P n) (fdhCvG₉ER P n qH qS).init from (Function.update t j v, ()))
          (fdhEraseTab P s) a := by
  obtain ⟨ho, ix, hix, rfl⟩ := fdhRemSlot_some P n qH qS a j hsl
  obtain ⟨o, i, m⟩ := a
  simp only at ho hix
  have hbL := (fdhCvG₉ER_blocked P n qH qS ρ s _).symm.trans hb
  have hav : (((fdhTabGame P n (fdhCvG₉ P qH qS)).inst? ρ s.st.1.avail o [ix])).isSome =
      true := by
    simp only [CvGame.blocked, Pkg.den, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not,
      Bool.not_false, hix] at hbL
    exact hbL.1.2
  obtain ⟨⟨ι, xs, b⟩, hi⟩ := Option.isSome_iff_exists.1 hav
  obtain ⟨rfl, rfl, bs, kb, rfl, hbs, hkb⟩ := fdhCvG₉T_inst_draw P n qH qS ρ hs o ho _ hi
  have hiE : (fdhCvG₉ER P n qH qS).inst? ρ (fdhEraseTab P s :
      CvConf ((fdhCvG₉ER P n qH qS).game ρ (fdhTabEnc P n qH qS))).st.1.avail o [ix] =
      some ([(fdhRemRep o, ix)], [(fdhRemArg o, .inl .bitstring)],
        .find bs (.assign (fdhRem9X o) (fdhRemAt P n o) kb)) := by
    refine (fdhCvG₉ER_inst? P n qH qS ρ _ o _).trans ?_
    exact (congrArg (Option.map _) hi).trans (by rw [Option.map_some, fdhRem9T_draw P n o ho])
  rw [← hix] at hi hiE
  have hR : ∀ v : P.D, ((fdhCvG₉ER P n qH qS).keyedGame ρ (fdhTabEnc P n qH qS)).oracle
      (show TKey (fdhTabSig P n) (fdhCvG₉ER P n qH qS).init from
        (Function.update t (fdhTabSlot n (fdhRemPos o ix)) v, ()))
      (fdhEraseTab P s) ⟨o, i, m⟩ = _ := fun v =>
    Pkg.keyedOracle_unblocked ρ _ _ _ _ _ hb hiE
  rw [Pkg.keyedOracle_unblocked ρ _ _ k s _ hbL hi]
  simp only [UCTransparent.KeyedGame.eraseStates, hR]
  have hsim := simAvg_find_sample ρ fdhTabVar (fdhRem9X o)
    (Sum.inl FdhCvTy.D : (fdhTabSig P n).Ty) bs kb
    (fdhRemAt P n o) [(fdhRemRep o, ix)] (PMF.uniformFintype P.D)
    (fun v => show (fdhTabSig P n).Car (.inl .D) from v) (PMF.map_id _).symm hbs hkb
    (((DenSt.fixKey (fdhTabGame P n (fdhCvG₉ P qH qS)).init k.toList s.st.1).mem.write
      (IdxEnv.vals [(fdhRemRep o, ix)])
      ((List.map Prod.fst [(fdhRemArg o, (Sum.inl FdhCvTy.bitstring : (fdhTabSig P n).Ty))]).zip
        ((fdhTabEnc P n qH qS).arg o m))))
    (fun v => ((DenSt.fixKey (fdhCvG₉ER P n qH qS).init
      (TKey.toList (show TKey (fdhTabSig P n) (fdhCvG₉ER P n qH qS).init from
        (Function.update t (fdhTabSlot n (fdhRemPos o ix)) v, ())))
      (fdhEraseTab P s :
        CvConf ((fdhCvG₉ER P n qH qS).game ρ (fdhTabEnc P n qH qS))).st.1).mem.write
      (IdxEnv.vals [(fdhRemRep o, ix)])
      ((List.map Prod.fst [(fdhRemArg o, (Sum.inl FdhCvTy.bitstring : (fdhTabSig P n).Ty))]).zip
        ((fdhTabEnc P n qH qS).arg o m))))
    [] (fun v => by
      refine Mem.AgreeOn.write ?_ _ _
      have h := fdhTab_agree_write P n s.st.1.mem
        ⟨Sum.inr FdhTabTy.tab, Function.update t (fdhTabSlot n (fdhRemPos o ix)) v⟩
      rw (occs := .pos [1]) [← fdhCvG₉T_fixKey_mem_n P n qH qS k.toList s.st.1] at h
      exact h) (fun v => by
      erw [fdhRemAt_evalList P n _ _ (fdhTab_arr_write P n _ _ _ _
        (by rcases ho with rfl | rfl <;> simp [fdhTabEnc, PrimSig.extEnc, PrimSig.extV, fdhCvEnc,
          fdhTabVar, fdhRemArg])) o ho]
      simp)
  unfold SimAvg at hsim
  rw [PMF.map_comp]
  have hF : ∀ v : P.D, (Prod.map id (fdhEraseTab P (G' := fdhCvG₉ER P n qH qS))) ∘ (fun r =>
      (Pkg.ansOf ρ (fdhTabEnc P n qH qS) (fdhCvG₉ER P n qH qS) (fdhEraseTab P s)
        ⟨o, (i, m)⟩
        (DenSt.fixKey (fdhCvG₉ER P n qH qS).init
          (TKey.toList (show TKey (fdhTabSig P n) (fdhCvG₉ER P n qH qS).init from
            (Function.update t (fdhTabSlot n (fdhRemPos o ix)) v, ())))
          (fdhEraseTab P s :
            CvConf ((fdhCvG₉ER P n qH qS).game ρ (fdhTabEnc P n qH qS))).st.1)
          [(fdhRemRep o, ix)]
          r).swap) =
      ((Prod.map id (fdhEraseTab P (G' := fdhCvG₉ER P n qH qS))) ∘ (fun r =>
      (Pkg.ansOf ρ (fdhTabEnc P n qH qS) (fdhTabGame P n (fdhCvG₉ P qH qS)) s
        ⟨o, (i, m)⟩
        (DenSt.fixKey (fdhTabGame P n (fdhCvG₉ P qH qS)).init k.toList s.st.1)
        [(fdhRemRep o, ix)]
          r).swap)) := by
    intro v
    funext r
    simp only [Function.comp_apply, Pkg.ansOf, CvGame.ans, CvGame.next, CvGame.out, Prod.swap,
      Prod.map, id, fdhEraseTab, fdhEraseTabSt, DenSt.after]
    unfold DenSt.fixKey
    cases s.st.1.started <;> simp only [Bool.false_eq_true, ↓reduceIte]
  conv_rhs => arg 2; ext v; erw [PMF.map_comp, hF v]
  have hπ : ((Prod.map id (fdhEraseTab P (G' := fdhCvG₉ER P n qH qS))) ∘ (fun r =>
      (Pkg.ansOf ρ (fdhTabEnc P n qH qS) (fdhTabGame P n (fdhCvG₉ P qH qS)) s
        ⟨o, (i, m)⟩
        (DenSt.fixKey (fdhTabGame P n (fdhCvG₉ P qH qS)).init k.toList s.st.1)
        [(fdhRemRep o, ix)]
          r).swap)) =
      (fun x => ((Prod.map id (fdhEraseTab P (G' := fdhCvG₉ER P n qH qS))) ∘ (fun r =>
      (Pkg.ansOf ρ (fdhTabEnc P n qH qS) (fdhTabGame P n (fdhCvG₉ P qH qS)) s
        ⟨o, (i, m)⟩
        (DenSt.fixKey (fdhTabGame P n (fdhCvG₉ P qH qS)).init k.toList s.st.1)
        [(fdhRemRep o, ix)]
          r).swap)) ((x.1, x.2), ())) ∘
        (fun r : (Out (fdhTabSig P n) × HSt (fdhTabSig P n)) × Unit =>
          (r.1.1, Mem.erase [fdhTabVar] r.1.2.1, r.1.2.2)) := by
    funext r
    simp only [Function.comp_apply, Pkg.ansOf, CvGame.ans, CvGame.next, CvGame.out, Prod.swap,
      Prod.map, id, fdhEraseTab, fdhEraseTabSt, DenSt.after, Mem.erase_erase]
    have he : Mem.erase ([fdhTabVar] ++ [fdhTabVar]) r.1.2.1 = Mem.erase [fdhTabVar] r.1.2.1 := by
      simp [Mem.erase]
    rw [he]
  generalize hG : ((Prod.map id (fdhEraseTab P (G' := fdhCvG₉ER P n qH qS))) ∘ (fun r =>
      (Pkg.ansOf ρ (fdhTabEnc P n qH qS) (fdhTabGame P n (fdhCvG₉ P qH qS)) s
        ⟨o, (i, m)⟩
        (DenSt.fixKey (fdhTabGame P n (fdhCvG₉ P qH qS)).init k.toList s.st.1)
        [(fdhRemRep o, ix)]
          r).swap)) = G at hπ ⊢
  generalize hF₀ : (fun x : Out (fdhTabSig P n) × HSt (fdhTabSig P n) =>
    G ((x.1, x.2), ())) = F at hπ
  subst hπ
  rw [← PMF.map_comp]
  refine (congrArg (PMF.map F) hsim).trans ?_
  rw [PMF.map_bind]
  congr 1
  funext v
  rw [PMF.map_comp]
  rfl

/-- **The calls of game 9 other than a first call of a slot** run as the calls of the eager form at
every table (the fact `hsame` of `Pkg.indist_of_stateSlots`). -/
theorem fdhCvG₉ER_same (n qH qS : ℕ) (hn : 2 * (qH + qS) ≤ n) (ρ : ParamVal)
    (k : TKey (fdhTabSig P n) (fdhTabGame P n (fdhCvG₉ P qH qS)).init)
    (s : CvConf ((fdhTabGame P n (fdhCvG₉ P qH qS)).game ρ (fdhTabEnc P n qH qS)))
    (a : CvCall (fdhCvIface P qH qS)) (t : Fin (n + 1) → P.D)
    (hsl : ∀ j, (if ((fdhCvG₉ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).blocked
        (fdhEraseTab P s) a then none else fdhRemSlot P n qH qS a) = some j →
      fdhRemUsed P n (fdhEraseTab P s :
        CvConf ((fdhCvG₉ER P n qH qS).game ρ (fdhTabEnc P n qH qS))) j = true) :
    (((fdhTabGame P n (fdhCvG₉ P qH qS)).keyedGame ρ (fdhTabEnc P n qH qS)).oracle k s a).map
        (Prod.map id (fdhEraseTab P)) =
      (((fdhCvG₉ER P n qH qS).keyedGame ρ (fdhTabEnc P n qH qS)).eraseStates
          (fdhEraseTab P)).oracle
          (show TKey (fdhTabSig P n) (fdhCvG₉ER P n qH qS).init from (t, ()))
          (fdhEraseTab P s) a := by
  have hbE := fdhCvG₉ER_blocked P n qH qS ρ s a
  simp only [UCTransparent.KeyedGame.eraseStates]
  cases hb : ((fdhTabGame P n (fdhCvG₉ P qH qS)).game ρ (fdhTabEnc P n qH qS)).blocked s a with
  | true =>
    rw [hb] at hbE
    rw [fdhTab_keyedOracle_blocked P _ k s a hb]
    erw [fdhTab_keyedOracle_blocked P (fdhCvG₉ER P n qH qS) (t, ()) (fdhEraseTab P s) a hbE]
    simp only [PMF.pure_map]
    erw [PMF.pure_map]
    congr 1
    simp only [Prod.map, id]
    exact Prod.ext rfl (fdhEraseTab_idem P s).symm
  | false =>
    rw [hb] at hbE
    have hnd : ¬ (a.1 = .OH ∨ a.1 = .OS) := fun ho => by
      obtain ⟨j, hj⟩ := fdhRemSlot_draw P n qH qS a ho
      have hu := hsl j (by simp only [hbE, Bool.false_eq_true, ↓reduceIte, hj])
      rw [fdhRemUsed_slot P n qH qS hn _ a j hj] at hu
      simp only [CvGame.blocked, Bool.or_eq_false_iff] at hb
      exact absurd hu (by simpa [fdhEraseTab] using hb.1.1.2)
    obtain ⟨o, i, m⟩ := a
    have hav : (((fdhTabGame P n (fdhCvG₉ P qH qS)).inst? ρ s.st.1.avail o
        ((fdhTabEnc P n qH qS).idx o i))).isSome = true := by
      simp only [CvGame.blocked, Pkg.den, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not,
        Bool.not_false] at hb
      exact hb.1.2
    obtain ⟨⟨ι, xs, b⟩, hi⟩ := Option.isSome_iff_exists.1 hav
    obtain ⟨hocc, hdr, -⟩ := fdhCvG₉T_decls_n P n qH qS _ (Pkg.inst?_mem_decls ρ _ hi)
    simp only [not_or] at hnd
    have hiE : (fdhCvG₉ER P n qH qS).inst? ρ (fdhEraseTab P s :
        CvConf ((fdhCvG₉ER P n qH qS).game ρ (fdhTabEnc P n qH qS))).st.1.avail o
        ((fdhTabEnc P n qH qS).idx o i) = some (ι, xs, b) := by
      refine (fdhCvG₉ER_inst? P n qH qS ρ _ o _).trans ?_
      exact (congrArg (Option.map _) hi).trans (by rw [Option.map_some, hdr hnd.1 hnd.2])
    refine fdhTab_oracle_erase P _ _ _ k _ s _ _ hb hbE hi hiE rfl rfl rfl rfl ?_
    refine sim_erase_of_agree (ρ := ρ) [fdhTabVar] ι b (by simpa using hocc)
      (Mem.AgreeOn.write ?_ _ _) rfl
    have h := fdhTab_agree_write P n s.st.1.mem ⟨Sum.inr FdhTabTy.tab, t⟩
    rw (occs := .pos [1]) [← fdhCvG₉T_fixKey_mem_n P n qH qS k.toList s.st.1] at h
    exact h

/-- **The calls of the eager form read the table only at the slot of the call** (the fact
`hframe` of `Pkg.indist_of_stateSlots`). -/
theorem fdhCvG₉ER_frame (n qH qS : ℕ) (hn : 2 * (qH + qS) ≤ n) (ρ : ParamVal)
    (s : CvConf ((fdhCvG₉ER P n qH qS).game ρ (fdhTabEnc P n qH qS)))
    (a : CvCall (fdhCvIface P qH qS)) (t t' : Fin (n + 1) → P.D)
    (hs : fdhEraseTab P (G' := fdhCvG₉ER P n qH qS) s = s) (hw : AvailMap.Wf s.st.1.avail)
    (ht : ∀ j, (if ((fdhCvG₉ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).blocked s a then none
        else fdhRemSlot P n qH qS a) = some j → fdhRemUsed P n s j = false → t j = t' j) :
    (((fdhCvG₉ER P n qH qS).keyedGame ρ (fdhTabEnc P n qH qS)).eraseStates
        (fdhEraseTab P)).oracle
        (show TKey (fdhTabSig P n) (fdhCvG₉ER P n qH qS).init from (t, ())) s a =
      (((fdhCvG₉ER P n qH qS).keyedGame ρ (fdhTabEnc P n qH qS)).eraseStates
        (fdhEraseTab P)).oracle
        (show TKey (fdhTabSig P n) (fdhCvG₉ER P n qH qS).init from (t', ())) s a := by
  have hst : s.st.1.started = false := (congrArg (fun c => c.st.1.started) hs).symm
  simp only [UCTransparent.KeyedGame.eraseStates]
  cases hb : ((fdhCvG₉ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).blocked s a with
  | true =>
    erw [fdhTab_keyedOracle_blocked P _ _ s a hb, fdhTab_keyedOracle_blocked P _ _ s a hb]
  | false =>
    by_cases ho : a.1 = .OH ∨ a.1 = .OS
    · obtain ⟨j, hj⟩ := fdhRemSlot_draw P n qH qS a ho
      have hu : fdhRemUsed P n s j = false := by
        rw [fdhRemUsed_slot P n qH qS hn _ a j hj]
        simp only [CvGame.blocked, Bool.or_eq_false_iff] at hb
        exact hb.1.1.2
      have htj := ht j (by simp only [hb, Bool.false_eq_true, ↓reduceIte, hj]) hu
      obtain ⟨-, ix, hix, rfl⟩ := fdhRemSlot_some P n qH qS a j hj
      obtain ⟨o, i, m⟩ := a
      simp only at ho hix
      have hbL : ((fdhTabGame P n (fdhCvG₉ P qH qS)).game ρ (fdhTabEnc P n qH qS)).blocked
          (fdhEraseTab P s) ⟨o, i, m⟩ = false := by
        rw [← fdhCvG₉ER_blocked P n qH qS ρ, fdhEraseTab_idem, hs, hb]
      have hav : (((fdhTabGame P n (fdhCvG₉ P qH qS)).inst? ρ s.st.1.avail o [ix])).isSome =
          true := by
        simp only [CvGame.blocked, Pkg.den, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not,
          Bool.not_false, hix] at hbL
        exact hbL.1.2
      obtain ⟨⟨ι, xs, b⟩, hi⟩ := Option.isSome_iff_exists.1 hav
      obtain ⟨rfl, rfl, bs, kb, rfl, hbs, hkb⟩ := fdhCvG₉T_inst_draw P n qH qS ρ hw o ho _ hi
      have hiE : (fdhCvG₉ER P n qH qS).inst? ρ s.st.1.avail o ((fdhTabEnc P n qH qS).idx o i) =
          some ([(fdhRemRep o, ix)], [(fdhRemArg o, .inl .bitstring)],
            .find bs (.assign (fdhRem9X o) (fdhRemAt P n o) kb)) := by
        rw [hix]
        refine (fdhCvG₉ER_inst? P n qH qS ρ _ o _).trans ?_
        exact (congrArg (Option.map _) hi).trans (by rw [Option.map_some, fdhRem9T_draw P n o ho])
      refine fdhTab_oracle_erase P _ _ _ _ _ s s _ hb hb hiE hiE rfl rfl rfl rfl ?_
      rw [fdhCvG₉ER_fixKey_mem P n qH qS t _ hst, fdhCvG₉ER_fixKey_mem P n qH qS t' _ hst]
      refine Body.sim_find_assign_erase ρ fdhTabVar (fdhRem9X o) bs kb _ _ hbs hkb _ _ []
        (Mem.AgreeOn.write (fdhTab_agree_write₂ P n _ _ _) _ _) ?_
      have hx : fdhTabVar ∉
          ((List.map Prod.fst [(fdhRemArg o, (Sum.inl FdhCvTy.bitstring : (fdhTabSig P n).Ty))]).zip
          ((fdhTabEnc P n qH qS).arg o m)).map Prod.fst := by
        rcases ho with rfl | rfl <;> simp [fdhTabEnc, PrimSig.extEnc, PrimSig.extV, fdhCvEnc,
          fdhTabVar, fdhRemArg]
      erw [fdhRemAt_evalList P n _ _ (fdhTab_arr_write P n _ _ _ _ hx) o ho,
        fdhRemAt_evalList P n _ _ (fdhTab_arr_write P n _ _ _ _ hx) o ho, htj]
    · obtain ⟨o, i, m⟩ := a
      simp only [not_or] at ho
      have hbL : ((fdhTabGame P n (fdhCvG₉ P qH qS)).game ρ (fdhTabEnc P n qH qS)).blocked
          (fdhEraseTab P s) ⟨o, i, m⟩ = false := by
        rw [← fdhCvG₉ER_blocked P n qH qS ρ, fdhEraseTab_idem, hs, hb]
      have hav : (((fdhTabGame P n (fdhCvG₉ P qH qS)).inst? ρ s.st.1.avail o
          ((fdhTabEnc P n qH qS).idx o i))).isSome = true := by
        simp only [CvGame.blocked, Pkg.den, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not,
          Bool.not_false] at hbL
        exact hbL.1.2
      obtain ⟨⟨ι, xs, b⟩, hi⟩ := Option.isSome_iff_exists.1 hav
      obtain ⟨hocc, hdr, -⟩ := fdhCvG₉T_decls_n P n qH qS _ (Pkg.inst?_mem_decls ρ _ hi)
      have hiE : (fdhCvG₉ER P n qH qS).inst? ρ s.st.1.avail o ((fdhTabEnc P n qH qS).idx o i) =
          some (ι, xs, b) := by
        refine (fdhCvG₉ER_inst? P n qH qS ρ _ o _).trans ?_
        exact (congrArg (Option.map _) hi).trans (by rw [Option.map_some, hdr ho.1 ho.2])
      refine fdhTab_oracle_erase P _ _ _ _ _ s s _ hb hb hiE hiE rfl rfl rfl rfl ?_
      rw [fdhCvG₉ER_fixKey_mem P n qH qS t _ hst, fdhCvG₉ER_fixKey_mem P n qH qS t' _ hst]
      exact sim_erase_of_agree (ρ := ρ) [fdhTabVar] ι b (by simpa using hocc)
        (Mem.AgreeOn.write (fdhTab_agree_write₂ P n _ _ _) _ _) rfl

/-- **The memory of a call of the eager form holds the table of the key**, and agrees outside the
table with the memory of the call from the configuration with the table erased. -/
theorem fdhCvG₉ER_fixKey_tab (n qH qS : ℕ) (t : Fin (n + 1) → P.D) (st : DenSt (fdhTabSig P n))
    (hk : st.started = true → st.mem.arr fdhTabVar [] = some ⟨Sum.inr FdhTabTy.tab, t⟩) :
    (st.fixKey (fdhCvG₉ER P n qH qS).init
      (TKey.toList (show TKey (fdhTabSig P n) (fdhCvG₉ER P n qH qS).init from (t, ())))).mem.arr
        fdhTabVar [] = some ⟨Sum.inr FdhTabTy.tab, t⟩ ∧
    Mem.AgreeOn (fun y => y ∉ [fdhTabVar])
      ((st.mem.erase [fdhTabVar]).write [] [(fdhTabVar, ⟨Sum.inr FdhTabTy.tab, t⟩)])
      (st.fixKey (fdhCvG₉ER P n qH qS).init
        (TKey.toList (show TKey (fdhTabSig P n) (fdhCvG₉ER P n qH qS).init from (t, ())))).mem := by
  cases h : st.started with
  | true =>
    have hf : st.fixKey (fdhCvG₉ER P n qH qS).init
        (TKey.toList (show TKey (fdhTabSig P n) (fdhCvG₉ER P n qH qS).init from (t, ()))) = st := by
      simp [DenSt.fixKey, h]
    rw [hf]
    have ha := fdhTab_agree_write P n st.mem ⟨Sum.inr FdhTabTy.tab, t⟩
    exact ⟨hk h, fun y hy => (ha.1 y hy).symm, ha.2.1.symm, ha.2.2.symm⟩
  | false =>
    rw [fdhCvG₉ER_fixKey_mem P n qH qS t st h]
    refine ⟨fdhTab_arr_write P n _ _ [] [] (by simp), fun y hy => ?_, rfl, rfl⟩
    have hy' : y ≠ fdhTabVar := by simpa using hy
    rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using hy'),
      Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using hy')]
    simp [Mem.erase, hy']

/-- Erasing the table keeps the refusals of the eager form. -/
theorem fdhCvG₉ER_blocked_erase (n qH qS : ℕ) (ρ : ParamVal)
    (c : CvConf ((fdhCvG₉ER P n qH qS).game ρ (fdhTabEnc P n qH qS)))
    (a : CvCall (fdhCvIface P qH qS)) :
    ((fdhCvG₉ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).blocked
        (fdhEraseTab P (G' := fdhCvG₉ER P n qH qS) c) a =
      ((fdhCvG₉ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).blocked c a := by
  simp only [CvGame.blocked, fdhEraseTab]
  congr 2
  simp only [Pkg.den, fdhEraseTabSt]
  rw [fdhCvG₉ER_guardOk P n qH qS ρ _ c.st.1.mem,
    fdhCvG₉ER_guardOk P n qH qS ρ c.st.1.mem c.st.1.mem]

/-- **The calls of the eager form do not read the erased part of a configuration** (the fact
`herase` of `Pkg.indist_of_stateSlots`). -/
theorem fdhCvG₉ER_erase (n qH qS : ℕ) (ρ : ParamVal) (t : Fin (n + 1) → P.D)
    (s : CvConf ((fdhCvG₉ER P n qH qS).game ρ (fdhTabEnc P n qH qS)))
    (a : CvCall (fdhCvIface P qH qS)) (hw : AvailMap.Wf s.st.1.avail)
    (hk : s.st.1.started = true → s.st.1.mem.arr fdhTabVar [] =
      some ⟨Sum.inr FdhTabTy.tab, t⟩) :
    (((fdhCvG₉ER P n qH qS).keyedGame ρ (fdhTabEnc P n qH qS)).oracle
        (show TKey (fdhTabSig P n) (fdhCvG₉ER P n qH qS).init from (t, ()))
        (fdhEraseTab P (G' := fdhCvG₉ER P n qH qS) s) a).map
        (Prod.map id (fdhEraseTab P (G' := fdhCvG₉ER P n qH qS))) =
      (((fdhCvG₉ER P n qH qS).keyedGame ρ (fdhTabEnc P n qH qS)).oracle
        (show TKey (fdhTabSig P n) (fdhCvG₉ER P n qH qS).init from (t, ())) s a).map
        (Prod.map id (fdhEraseTab P (G' := fdhCvG₉ER P n qH qS))) := by
  have hbE := fdhCvG₉ER_blocked_erase P n qH qS ρ s a
  cases hb : ((fdhCvG₉ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).blocked s a with
  | true =>
    rw [hb] at hbE
    erw [fdhTab_keyedOracle_blocked P _ _ _ a hbE, fdhTab_keyedOracle_blocked P _ _ s a hb]
    simp only [PMF.pure_map, Prod.map, id]
    rw [fdhEraseTab_idem]
  | false =>
    rw [hb] at hbE
    obtain ⟨o, i, m⟩ := a
    have hbL : ((fdhTabGame P n (fdhCvG₉ P qH qS)).game ρ (fdhTabEnc P n qH qS)).blocked
        (fdhEraseTab P s) ⟨o, i, m⟩ = false := by
      rw [← fdhCvG₉ER_blocked P n qH qS ρ, fdhEraseTab_idem, hbE]
    have hav : (((fdhTabGame P n (fdhCvG₉ P qH qS)).inst? ρ s.st.1.avail o
        ((fdhTabEnc P n qH qS).idx o i))).isSome = true := by
      simp only [CvGame.blocked, Pkg.den, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not,
        Bool.not_false] at hbL
      exact hbL.1.2
    obtain ⟨⟨ι, xs, b⟩, hi⟩ := Option.isSome_iff_exists.1 hav
    obtain ⟨hocc, hdr, -⟩ := fdhCvG₉T_decls_n P n qH qS _ (Pkg.inst?_mem_decls ρ _ hi)
    have hiE : (fdhCvG₉ER P n qH qS).inst? ρ s.st.1.avail o ((fdhTabEnc P n qH qS).idx o i) =
        some (ι, xs, fdhRem9T P n b) := by
      refine (fdhCvG₉ER_inst? P n qH qS ρ _ o _).trans ?_
      exact (congrArg (Option.map _) hi).trans (by rw [Option.map_some])
    refine fdhTab_oracle_erase P _ _ _ _ _ _ s _ hbE hb hiE hiE rfl rfl rfl rfl ?_
    obtain ⟨h30, hag⟩ := fdhCvG₉ER_fixKey_tab P n qH qS t s.st.1 hk
    rw [show (fdhEraseTab P (G' := fdhCvG₉ER P n qH qS) s).st.1 = fdhEraseTabSt P n s.st.1 from
      rfl, fdhCvG₉ER_fixKey_mem P n qH qS t _ rfl]
    simp only [fdhEraseTabSt]
    by_cases ho : o = FdhCvOrc.OH ∨ o = FdhCvOrc.OS
    · have hix : ∃ ix, (fdhTabEnc P n qH qS).idx o i = [ix] := by
        rcases ho with rfl | rfl <;> exact ⟨_, rfl⟩
      obtain ⟨ix, hix⟩ := hix
      rw [hix] at hi
      obtain ⟨rfl, rfl, bs, kb, rfl, hbs, hkb⟩ := fdhCvG₉T_inst_draw P n qH qS ρ hw o ho _ hi
      rw [fdhRem9T_draw P n o ho]
      refine Body.sim_find_assign_erase ρ fdhTabVar (fdhRem9X o) bs kb _ _ hbs hkb _ _ []
        (Mem.AgreeOn.write hag _ _) ?_
      have hx : fdhTabVar ∉
          ((List.map Prod.fst [(fdhRemArg o, (Sum.inl FdhCvTy.bitstring : (fdhTabSig P n).Ty))]).zip
          ((fdhTabEnc P n qH qS).arg o m)).map Prod.fst := by
        rcases ho with rfl | rfl <;> simp [fdhTabEnc, PrimSig.extEnc, PrimSig.extV, fdhCvEnc,
          fdhTabVar, fdhRemArg]
      have h30' := h30
      rw [← Mem.write_arr_eq_of_not_mem _ _ _ _ hx] at h30'
      erw [fdhRemAt_evalList P n _ _ (fdhTab_arr_write P n _ _ _ _ hx) o ho,
        fdhRemAt_evalList P n _ _ h30' o ho]
    · simp only [not_or] at ho
      rw [hdr ho.1 ho.2]
      exact sim_erase_of_agree (ρ := ρ) [fdhTabVar] ι b (by simpa using hocc)
        (Mem.AgreeOn.write hag _ _) rfl

/-- **The calls of the eager form keep the table of the key** and the availability
discipline. -/
theorem fdhCvG₉ER_presR (n qH qS : ℕ) (ρ : ParamVal) (t : Fin (n + 1) → P.D)
    (s : CvConf ((fdhCvG₉ER P n qH qS).game ρ (fdhTabEnc P n qH qS)))
    (a : CvCall (fdhCvIface P qH qS)) (hw : AvailMap.Wf s.st.1.avail)
    (hk : s.st.1.started = true → s.st.1.mem.arr fdhTabVar [] =
      some ⟨Sum.inr FdhTabTy.tab, t⟩)
    (z : CvOut (fdhCvIface P qH qS) × CvConf ((fdhCvG₉ER P n qH qS).game ρ (fdhTabEnc P n qH qS)))
    (hz : z ∈ (((fdhCvG₉ER P n qH qS).keyedGame ρ (fdhTabEnc P n qH qS)).oracle
      (show TKey (fdhTabSig P n) (fdhCvG₉ER P n qH qS).init from (t, ())) s a).support) :
    AvailMap.Wf z.2.st.1.avail ∧
      (z.2.st.1.started = true → z.2.st.1.mem.arr fdhTabVar [] =
      some ⟨Sum.inr FdhTabTy.tab, t⟩) := by
  refine ⟨fdhTab_keyedOracle_wf P _ _ s a hw z hz, ?_⟩
  rcases fdhTab_keyedOracle_support P _ _ s a z hz with ⟨-, rfl⟩ | ⟨-, ι, xs, b, r, hi, hr, rfl⟩
  · exact hk
  · intro _
    rw [fdhCvG₉ER_inst?, Option.map_eq_some_iff] at hi
    obtain ⟨⟨ι₀, xs₀, b₀⟩, hi₀, he⟩ := hi
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have hd := Pkg.inst?_mem_decls ρ _ hi₀
    obtain ⟨-, -, hdefs⟩ := fdhCvG₉T_decls_n P n qH qS _ hd
    have hargs := fdhCvG₉T_decls_args_n P n qH qS _ hd
    have hret := OracleAdv.returns_of_mem_support_run (noOracle Unit) _ () r hr
    have h := Body.run_arr_eq ρ _ _ _ hret fdhTabVar [] (Or.inl hdefs)
    simp only [Pkg.ansOf, CvGame.ans, CvGame.next, Prod.swap, DenSt.after]
    rw [h]
    simp only
    rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (fun hx => hargs (by
      obtain ⟨p, hp, hpx⟩ := List.mem_map.1 hx
      exact hpx ▸ (List.of_mem_zip hp).1))]
    exact (fdhCvG₉ER_fixKey_tab P n qH qS t s.st.1 hk).1

/-- **Game 9 and its eager form with both groups on one table realize one another with bound
`0`**, in the extended signature with at least `2 (qH + qS)` slots: `Pkg.indist_of_stateSlots`
with the table drawn in the first activation, the states of the eager form compared with the table
erased, and the slot of an answered call of `OH` or `OS` its even or odd slot. -/
theorem fdhCvG₉T_indist_G₉ER (n qH qS : ℕ) (hn : 2 * (qH + qS) ≤ n) (ρ : ParamVal) :
    Indist ((fdhTabGame P n (fdhCvG₉ P qH qS)).game ρ (fdhTabEnc P n qH qS)).sys
        ((fdhCvG₉ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).sys (fun _ _ => 0) ∧
      Indist ((fdhCvG₉ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).sys
        ((fdhTabGame P n (fdhCvG₉ P qH qS)).game ρ (fdhTabEnc P n qH qS)).sys (fun _ _ => 0) := by
  refine Pkg.indist_of_stateSlots ρ (fdhTabEnc P n qH qS) (fdhTabGame P n (fdhCvG₉ P qH qS))
    (fdhCvG₉ER P n qH qS) (ι := Fin (n + 1)) (X := P.D)
    (fun _ t => (show TKey (fdhTabSig P n) (fdhCvG₉ER P n qH qS).init from (t, ())))
    (fdhCvG₉ER_keyDist P n qH qS) (fdhEraseTab P)
    (fun k c => AvailMap.Wf c.st.1.avail ∧
      (c.st.1.started = true → c.st.1.mem.arr fdhTabVar [] =
        some ⟨Sum.inr FdhTabTy.tab, k.1⟩))
    ?_ ?_ ?_
    (fun c a => if ((fdhCvG₉ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).blocked c a then none
      else fdhRemSlot P n qH qS a)
    (fun c j => fdhRemUsed P n c j)
    (fun _ c => fdhEraseTab P (G' := fdhCvG₉ER P n qH qS) c = c ∧ AvailMap.Wf c.st.1.avail)
    (none, []) ?_ ?_ ?_ ?_ ?_
    (fun _ c => fdhEraseTab P c) (fun _ c => AvailMap.Wf c.st.1.avail) ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun _ => ⟨AvailMap.wf_initSt _, fun h => absurd h Bool.false_ne_true⟩
  · rintro ⟨t, ⟨⟩⟩ s a hs z hz
    exact fdhCvG₉ER_presR P n qH qS ρ t s a hs.1 hs.2 z hz
  · rintro ⟨t, ⟨⟩⟩ s a hs
    exact fdhCvG₉ER_erase P n qH qS ρ t s a hs.1 hs.2
  · exact fun _ => ⟨fdhEraseTab_idem P _, AvailMap.wf_initSt (fdhCvG₉ER P n qH qS)⟩
  · intro _ t s a hs z hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    exact ⟨fdhEraseTab_idem P _, fdhTab_keyedOracle_wf P _ _ s a hs.2 y hy⟩
  · exact fun _ s a t t' hs ht => fdhCvG₉ER_frame P n qH qS hn ρ s a t t' hs.1 hs.2 ht
  · intro _ t s a hs z hz j
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    change fdhRemUsed P n y.2 j = _
    rcases fdhTab_keyedOracle_support P _ _ s a y hy with ⟨hb, rfl⟩ |
      ⟨hb, ι, xs, b, r, -, -, rfl⟩
    · simp [hb]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Pkg.ansOf, Prod.swap]
      exact fdhRemUsed_next P n qH qS hn s a _ j
  · intro j
    simp only [fdhRemUsed, fdhEraseTab]
    split <;> split <;> rfl
  · exact fun _ => AvailMap.wf_initSt _
  · exact fun k s a hs z hz => fdhTab_keyedOracle_wf P _ k s a hs z hz
  · exact fun _ s hs => ⟨fdhEraseTab_idem P s, hs⟩
  · exact fun _ => rfl
  · intro k s a j t hs hsl _
    cases hb : ((fdhCvG₉ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).blocked
      (fdhEraseTab P s) a with
    | true => simp [hb] at hsl
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hsl
      exact fdhCvG₉ER_lazy P n qH qS ρ k s a j t hs hb hsl
  · exact fun k s a t _ hsl => fdhCvG₉ER_same P n qH qS hn ρ k s a t hsl

/-- **Game 9 and its eager form with both groups on one table realize one another with bound
`0`**, from game 9 in the signature of the import (`fdhTabGame_indist`). -/
theorem fdhCvG₉_indist_G₉ER (n qH qS : ℕ) (hn : 2 * (qH + qS) ≤ n) (ρ : ParamVal) :
    Indist ((fdhCvG₉ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
        ((fdhCvG₉ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).sys (fun _ _ => 0) ∧
      Indist ((fdhCvG₉ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).sys
        ((fdhCvG₉ P qH qS).game ρ (fdhCvEnc P qH qS)).sys (fun _ _ => 0) := by
  obtain ⟨h₁, h₂⟩ := fdhTabGame_indist P n qH qS ρ (fdhCvG₉ P qH qS) (fdhCvG₉_noAppPat P qH qS)
  obtain ⟨h₃, h₄⟩ := fdhCvG₉T_indist_G₉ER P n qH qS hn ρ
  exact ⟨by simpa using h₂.trans h₃, by simpa using h₄.trans h₁⟩

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH
