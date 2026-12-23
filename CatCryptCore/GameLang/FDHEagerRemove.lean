/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.FDHEagerCall

/-!
# FDH: game 8 against its eager form with both groups on one table

The context of `remove_invf(f)` (`GameLang/FDHRemoveInvfStep.lean`) reads the preimages of both
replicated groups of game 8 off one table: the instance `i` of `OH` at the slot `even(i) = 2 i`
and the instance `j` of `OS` at the slot `odd(j) = 2 j + 1`. In the extended signature
`fdhTabSig P n`, the eager form `fdhCvG₈ER` draws a uniform table (variable `30`) in its first
activation and assigns `at(tab, even(i))` to `x` (variable `14`) of `OH` and `at(tab, odd(j))` to
`x_1` (variable `12`) of `OS` in place of their draws. It realizes the image of game 8, and is
realized by it, with bound `0` through `Pkg.indist_of_stateSlots` (`GameLang/EagerArray.lean`):
the slot of an answered call of `OH` or `OS` is its even or odd slot (`fdhRemSlot`), used once the
instance has been called (`fdhRemUsed`), and the per-call facts are those of the one-group form
(`GameLang/FDHEagerCall.lean`) at both groups.

## Main results

* `fdhRemAt`, `fdhRemT`, `fdhCvG₈ER` — the reads of the table, the body map and the eager form.
* `fdhRemSlot`, `fdhRemUsed` — the slots of the calls and their marks.
* `fdhCvG₈ER_lazy`, `fdhCvG₈ER_same`, `fdhCvG₈ER_frame`, `fdhCvG₈ER_erase`, `fdhCvG₈ER_presR`,
  `fdhRemUsed_next` — the per-call facts of `Pkg.indist_of_stateSlots`.
* `fdhCvG₈T_indist_G₈ER`, `fdhCvG₈_indist_G₈ER` — game 8 and its eager form realize one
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

/-- The variable a drawing oracle of game 8 draws: `x` (`14`) for `OH`, `x_1` (`12`) for `OS`. -/
def fdhRemX : FdhCvOrc → Var
  | .OH => 14
  | .OS => 12
  | _ => 0

/-- The replication index of a drawing oracle of game 8: `0` for `OH`, `1` for `OS`. -/
def fdhRemRep : FdhCvOrc → RepIdx
  | .OS => 1
  | _ => 0

/-- The argument variable of a drawing oracle of game 8: `2` for `OH`, `3` for `OS`. -/
def fdhRemArg : FdhCvOrc → Var
  | .OS => 3
  | _ => 2

/-- The slot of the instance `i` of a drawing oracle: `2 i` for `OH`, `2 i + 1` for `OS`. -/
def fdhRemPos : FdhCvOrc → ℕ → ℕ
  | .OS, i => 2 * i + 1
  | _, i => 2 * i

/-- The read of the table at the slot of a drawing oracle: `at(tab, even(i))` for `OH`,
`at(tab, odd(j))` for `OS`. -/
noncomputable def fdhRemAt : FdhCvOrc → Exp (fdhTabSig P n)
  | .OS => .app (Sum.inr FdhTabFn.at) [.var fdhTabVar [], .app (Sum.inr FdhTabFn.odd) [.idx 1]]
  | _ => .app (Sum.inr FdhTabFn.at) [.var fdhTabVar [], .app (Sum.inr FdhTabFn.even) [.idx 0]]

/-- The body map of the eager form: the draws of `14` and `12` replaced by the reads of the
table. -/
noncomputable def fdhRemT (b : Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n))) :
    Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n)) :=
  Body.drawToRead 14 (fdhRemAt P n .OH) (Body.drawToRead 12 (fdhRemAt P n .OS) b)

/-- **The eager form of game 8 with both groups on one table**, in the extended signature with
`n + 1` slots. -/
noncomputable def fdhCvG₈ER (qH qS : ℕ) : Game (fdhTabSig P n) (fdhCvIface P qH qS) :=
  { (fdhTabGame P n (fdhCvG₈ P qH qS)).mapBody (fdhRemT P n) with
    init := [(fdhTabVar, Sum.inr FdhTabTy.tab)] }

/-- The slot of a call: the even slot of an instance of `OH`, the odd slot of an instance of
`OS`. -/
def fdhRemSlot (qH qS : ℕ) : CvCall (fdhCvIface P qH qS) → Option (Fin (n + 1))
  | ⟨.OH, i, _⟩ => some (fdhTabSlot n (2 * (i : Fin qH).val))
  | ⟨.OS, i, _⟩ => some (fdhTabSlot n (2 * (i : Fin qS).val + 1))
  | _ => none

/-- Whether the slot `j` of the table is used: the instance of `OH` or `OS` at `j` has been
called. -/
def fdhRemUsed {qH qS : ℕ} {G : CvGame (fdhCvIface P qH qS)} (c : CvConf G) (j : Fin (n + 1)) :
    Bool :=
  (if h : j.val % 2 = 0 ∧ j.val / 2 < qH then
    c.used FdhCvOrc.OH (show Fin qH from ⟨j.val / 2, h.2⟩) else false) ||
  (if h : j.val % 2 = 1 ∧ j.val / 2 < qS then
    c.used FdhCvOrc.OS (show Fin qS from ⟨j.val / 2, h.2⟩) else false)

end Defs

/-- **The initial draws of the eager form** are those of the image of game 8 followed by a
uniform table. -/
theorem fdhCvG₈ER_keyDist (n qH qS : ℕ) :
    tkeyDist (fdhCvG₈ER P n qH qS).init =
      (tkeyDist (fdhTabGame P n (fdhCvG₈ P qH qS)).init).bind fun _ =>
        (PMF.uniformFintype (Fin (n + 1) → P.D)).map fun t =>
          (show TKey (fdhTabSig P n) (fdhCvG₈ER P n qH qS).init from (t, ())) := by
  change (PMF.uniformFintype (Fin (n + 1) → P.D)).bind (fun v => (PMF.pure ()).map fun k => (v, k))
    = (PMF.pure ()).bind fun _ => (PMF.uniformFintype (Fin (n + 1) → P.D)).map fun t => (t, ())
  rw [PMF.pure_bind]
  simp only [PMF.pure_map]
  exact PMF.bind_pure_comp _ _

/-- The instances of the eager form are those of the image of game 8, with their bodies
mapped. -/
theorem fdhCvG₈ER_inst? (n qH qS : ℕ) (ρ : ParamVal) (av : AvailMap)
    (o : (fdhCvIface P qH qS).Orc) (ĩ : List ℕ) :
    (fdhCvG₈ER P n qH qS).inst? ρ av o ĩ =
      ((fdhTabGame P n (fdhCvG₈ P qH qS)).inst? ρ av o ĩ).map
        fun r => (r.1, r.2.1, fdhRemT P n r.2.2) :=
  Pkg.inst?_mapBody (T := fdhRemT P n) ρ (fdhTabGame P n (fdhCvG₈ P qH qS)) av o ĩ

/-- The guards of the image of game 8 are empty. -/
theorem fdhCvG₈T_guards_n (n qH qS : ℕ) :
    (fdhTabGame P n (fdhCvG₈ P qH qS)).allDecl (fun _ _ g => g.isEmpty) = true := by
  rfl

/-- The guards of the eager form hold as those of the image of game 8, at every memory. -/
theorem fdhCvG₈ER_guardOk (n qH qS : ℕ) (ρ : ParamVal) (m m' : Mem (fdhTabSig P n))
    (av : AvailMap) (o : (fdhCvIface P qH qS).Orc) (ĩ : List ℕ) :
    (fdhCvG₈ER P n qH qS).guardOk ρ m av o ĩ =
      (fdhTabGame P n (fdhCvG₈ P qH qS)).guardOk ρ m' av o ĩ := by
  unfold Pkg.guardOk
  have he : (fdhCvG₈ER P n qH qS).guard? ρ av o ĩ =
      (fdhTabGame P n (fdhCvG₈ P qH qS)).guard? ρ av o ĩ :=
    Pkg.guard?_mapBody (T := fdhRemT P n) ρ (fdhTabGame P n (fdhCvG₈ P qH qS)) av o ĩ
  rw [he]
  cases h : (fdhTabGame P n (fdhCvG₈ P qH qS)).guard? ρ av o ĩ with
  | none => rfl
  | some r =>
    obtain ⟨ι, g⟩ := r
    obtain ⟨_, _, hgd⟩ := Pkg.allDecl_guard? ρ _ _ (fdhCvG₈T_guards_n P n qH qS) h
    simp only [List.isEmpty_iff] at hgd
    subst hgd
    rfl

/-- **Availability in the eager form**: the instances available at a state with the table erased
are those of the image of game 8 at the state. -/
theorem fdhCvG₈ER_avail (n qH qS : ℕ) (ρ : ParamVal) (st : DenSt (fdhTabSig P n))
    (o : (fdhCvIface P qH qS).Orc) (i : (fdhCvIface P qH qS).Idx o) :
    ((fdhCvG₈ER P n qH qS).den ρ (fdhTabEnc P n qH qS)).avail (fdhEraseTabSt P n st) o i =
      ((fdhTabGame P n (fdhCvG₈ P qH qS)).den ρ (fdhTabEnc P n qH qS)).avail st o i := by
  simp only [Pkg.den, fdhEraseTabSt, fdhCvG₈ER_inst?, Option.isSome_map]

/-- **Argument checks in the eager form**: a call at a state with the table erased passes its
argument check exactly when it passes it in the image of game 8 at the state. -/
theorem fdhCvG₈ER_acc (n qH qS : ℕ) (ρ : ParamVal) (st : DenSt (fdhTabSig P n))
    (o : (fdhCvIface P qH qS).Orc) (i : (fdhCvIface P qH qS).Idx o)
    (x : (fdhCvIface P qH qS).Arg o) :
    ((fdhCvG₈ER P n qH qS).den ρ (fdhTabEnc P n qH qS)).acc (fdhEraseTabSt P n st) o i x =
      ((fdhTabGame P n (fdhCvG₈ P qH qS)).den ρ (fdhTabEnc P n qH qS)).acc st o i x := by
  simp only [Pkg.den, fdhEraseTabSt, fdhCvG₈ER_guardOk P n qH qS ρ _ st.mem]

/-- **Refusals of the eager form**: a call is refused at a configuration with the table erased
exactly when the image of game 8 refuses it. -/
theorem fdhCvG₈ER_blocked (n qH qS : ℕ) (ρ : ParamVal)
    (s : CvConf ((fdhTabGame P n (fdhCvG₈ P qH qS)).game ρ (fdhTabEnc P n qH qS)))
    (a : CvCall (fdhCvIface P qH qS)) :
    ((fdhCvG₈ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).blocked (fdhEraseTab P s) a =
      ((fdhTabGame P n (fdhCvG₈ P qH qS)).game ρ (fdhTabEnc P n qH qS)).blocked s a := by
  simp only [CvGame.blocked, fdhEraseTab]
  rw [fdhCvG₈ER_avail P n qH qS ρ s.st.1 a.1 a.2.1,
    fdhCvG₈ER_acc P n qH qS ρ s.st.1 a.1 a.2.1 a.2.2]

/-- **The instances of the drawing oracles in the image of game 8**, under the availability
discipline: the instance `i` of `OH` or `OS` runs at the index environment binding its
replication index to `i`, with its argument variable, and its body searches by `find` and draws
its preimage in its else branch, neither mentioning the table. -/
theorem fdhCvG₈T_inst_draw (n qH qS : ℕ) (ρ : ParamVal) {av : AvailMap} (hav : AvailMap.Wf av)
    (o : FdhCvOrc) (ho : o = .OH ∨ o = .OS) (i : ℕ)
    {r : IdxEnv × List (Var × (fdhTabSig P n).Ty) ×
      Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n))}
    (h : (fdhTabGame P n (fdhCvG₈ P qH qS)).inst? ρ av o [i] = some r) :
    r.1 = [(fdhRemRep o, i)] ∧ r.2.1 = [(fdhRemArg o, .inl .bitstring)] ∧ ∃ bs k,
      r.2.2 = .find bs (.sample (fdhRemX o) (.inl .D) k) ∧
        bs.occurs fdhTabVar = false ∧ k.occurs fdhTabVar = false := by
  obtain ⟨sp, pre, ι, Q, ι₂, hι, hQ, hQi, h1, h2⟩ := Pkg.inst?_ext ρ _ _ _ h
  rcases sp with _ | n'
  · simp [Pkg.oset?, Pkg.mapSig, fdhCvG₈, OSet.mapSig] at hQ
    subst hQ
    rcases ho with rfl | rfl <;> simp [OSet.inst?, id] at hQi
  · have hn : n' = 1 := by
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
      rcases ho with rfl | rfl <;> simp [OSet.inst?, id] at hQi <;>
        obtain ⟨_, _, rfl⟩ := hQi <;> exact ⟨rfl, rfl, _, _, rfl, rfl, rfl⟩
    · rcases ho with rfl | rfl <;> simp [OSet.inst?] at hQi <;>
        exact absurd hQi.1 (fun h => by cases h)
    · simp at h2

/-- The body map at a drawing body: the draw becomes the read of the table at the slot. -/
theorem fdhRemT_draw (n : ℕ) (o : FdhCvOrc) (ho : o = .OH ∨ o = .OS)
    (bs : Branches (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n)))
    (k : Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n))) :
    fdhRemT P n (.find bs (.sample (fdhRemX o) (.inl .D) k)) =
      .find bs (.assign (fdhRemX o) (fdhRemAt P n o) k) := by
  rcases ho with rfl | rfl <;> simp [fdhRemT, Body.drawToRead, fdhRemX]

/-- **The read of the table at the slot of a drawing oracle.** At a memory holding the table `t`,
the read of `OH` or `OS` at the index environment binding its replication index to `i` is the
entry of `t` at its slot. -/
theorem fdhRemAt_evalList (n : ℕ) (m : Mem (fdhTabSig P n)) (t : Fin (n + 1) → P.D)
    (h30 : m.arr fdhTabVar [] = some ⟨Sum.inr FdhTabTy.tab, t⟩)
    (o : FdhCvOrc) (ho : o = .OH ∨ o = .OS)
    (i : ℕ) :
    Exp.evalList (m.env [(fdhRemRep o, i)]) [fdhRemAt P n o] =
      [⟨.inl .D, t (fdhTabSlot n (fdhRemPos o i))⟩] := by
  rcases ho with rfl | rfl <;> simp [Exp.evalList, Exp.eval, fdhRemAt, Mem.env, h30, fdhRemRep,
    fdhRemPos, IdxEnv.get] <;> rfl

/-- **The declarations of game 8 and the table.** No body of the image of game 8 mentions the
table, the body map changes only the bodies of `OH` and `OS`, and no mapped body defines the
table. -/
theorem fdhCvG₈T_decls_n (n qH qS : ℕ) :
    ∀ d ∈ (fdhTabGame P n (fdhCvG₈ P qH qS)).decls, d.2.2.occurs fdhTabVar = false ∧
      (d.1 ≠ FdhCvOrc.OH → d.1 ≠ FdhCvOrc.OS → fdhRemT P n d.2.2 = d.2.2) ∧
      fdhTabVar ∉ (fdhRemT P n d.2.2).defs := by
  simp only [Pkg.decls, Pkg.mapSig, fdhCvG₈, OSet.mapSig, OSet.decls, List.map, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨⟨rfl, fun _ _ => rfl, by simp [fdhRemT, Body.drawToRead, Body.mapSig, Body.defs,
      fdhTabVar]⟩, ⟨rfl, fun h => absurd rfl h, ?_⟩, ⟨rfl, fun _ h => absurd rfl h, ?_⟩,
    ⟨rfl, fun _ _ => rfl, ?_⟩⟩ <;>
  simp [fdhRemT, Body.drawToRead, Body.mapSig, Body.defs, Branches.defs, Branches.mapSig,
    fdhTabVar]

/-- No argument variable of a declaration of game 8 is the table. -/
theorem fdhCvG₈T_decls_args_n (n qH qS : ℕ) :
    ∀ d ∈ (fdhTabGame P n (fdhCvG₈ P qH qS)).decls, fdhTabVar ∉ d.2.1.map Prod.fst := by
  simp only [Pkg.decls, Pkg.mapSig, fdhCvG₈, OSet.mapSig, OSet.decls, List.map, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mapTyPair, fdhTabVar]

/-- Fixing the (empty) initial draws of the image of game 8 keeps the memory. -/
theorem fdhCvG₈T_fixKey_mem_n (n qH qS : ℕ) (l : List (Val (fdhTabSig P n)))
    (st : DenSt (fdhTabSig P n)) :
    (st.fixKey (fdhTabGame P n (fdhCvG₈ P qH qS)).init l).mem = st.mem := by
  unfold DenSt.fixKey
  cases st.started <;> rfl

/-- At a state whose draws of the first activation have not run, fixing the table of the eager
form writes it. -/
theorem fdhCvG₈ER_fixKey_mem (n qH qS : ℕ) (t : Fin (n + 1) → P.D) (st : DenSt (fdhTabSig P n))
    (h : st.started = false) :
    (st.fixKey (fdhCvG₈ER P n qH qS).init
      (TKey.toList (show TKey (fdhTabSig P n) (fdhCvG₈ER P n qH qS).init from (t, ())))).mem =
      st.mem.write [] [(fdhTabVar, ⟨Sum.inr FdhTabTy.tab, t⟩)] := by
  simp only [DenSt.fixKey, h, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- The drawing calls: a call with a slot is a call of `OH` or `OS` at an index whose slot it
is. -/
theorem fdhRemSlot_some (n qH qS : ℕ) (a : CvCall (fdhCvIface P qH qS)) (j : Fin (n + 1))
    (h : fdhRemSlot P n qH qS a = some j) :
    (a.1 = .OH ∨ a.1 = .OS) ∧ ∃ ix, (fdhTabEnc P n qH qS).idx a.1 a.2.1 = [ix] ∧
      j = fdhTabSlot n (fdhRemPos a.1 ix) := by
  obtain ⟨o, i, m⟩ := a
  cases o <;> simp only [fdhRemSlot, reduceCtorEq, Option.some.injEq] at h
  · exact ⟨Or.inl rfl, _, rfl, h.symm⟩
  · exact ⟨Or.inr rfl, _, rfl, h.symm⟩

/-- **A drawing call of game 8 as an average of calls of its eager form** (the fact `hlazy` of
`Pkg.indist_of_stateSlots`). -/
theorem fdhCvG₈ER_lazy (n qH qS : ℕ) (ρ : ParamVal)
    (k : TKey (fdhTabSig P n) (fdhTabGame P n (fdhCvG₈ P qH qS)).init)
    (s : CvConf ((fdhTabGame P n (fdhCvG₈ P qH qS)).game ρ (fdhTabEnc P n qH qS)))
    (a : CvCall (fdhCvIface P qH qS)) (j : Fin (n + 1)) (t : Fin (n + 1) → P.D)
    (hs : AvailMap.Wf s.st.1.avail)
    (hb : ((fdhCvG₈ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).blocked (fdhEraseTab P s) a =
      false)
    (hsl : fdhRemSlot P n qH qS a = some j) :
    (((fdhTabGame P n (fdhCvG₈ P qH qS)).keyedGame ρ (fdhTabEnc P n qH qS)).oracle k s a).map
        (Prod.map id (fdhEraseTab P)) =
      (PMF.uniformFintype P.D).bind fun v =>
        (((fdhCvG₈ER P n qH qS).keyedGame ρ (fdhTabEnc P n qH qS)).eraseStates
          (fdhEraseTab P)).oracle
          (show TKey (fdhTabSig P n) (fdhCvG₈ER P n qH qS).init from (Function.update t j v, ()))
          (fdhEraseTab P s) a := by
  obtain ⟨ho, ix, hix, rfl⟩ := fdhRemSlot_some P n qH qS a j hsl
  obtain ⟨o, i, m⟩ := a
  simp only at ho hix
  have hbL := (fdhCvG₈ER_blocked P n qH qS ρ s _).symm.trans hb
  have hav : (((fdhTabGame P n (fdhCvG₈ P qH qS)).inst? ρ s.st.1.avail o [ix])).isSome =
      true := by
    simp only [CvGame.blocked, Pkg.den, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not,
      Bool.not_false, hix] at hbL
    exact hbL.1.2
  obtain ⟨⟨ι, xs, b⟩, hi⟩ := Option.isSome_iff_exists.1 hav
  obtain ⟨rfl, rfl, bs, kb, rfl, hbs, hkb⟩ := fdhCvG₈T_inst_draw P n qH qS ρ hs o ho _ hi
  have hiE : (fdhCvG₈ER P n qH qS).inst? ρ (fdhEraseTab P s :
      CvConf ((fdhCvG₈ER P n qH qS).game ρ (fdhTabEnc P n qH qS))).st.1.avail o [ix] =
      some ([(fdhRemRep o, ix)], [(fdhRemArg o, .inl .bitstring)],
        .find bs (.assign (fdhRemX o) (fdhRemAt P n o) kb)) := by
    refine (fdhCvG₈ER_inst? P n qH qS ρ _ o _).trans ?_
    exact (congrArg (Option.map _) hi).trans (by rw [Option.map_some, fdhRemT_draw P n o ho])
  rw [← hix] at hi hiE
  have hR : ∀ v : P.D, ((fdhCvG₈ER P n qH qS).keyedGame ρ (fdhTabEnc P n qH qS)).oracle
      (show TKey (fdhTabSig P n) (fdhCvG₈ER P n qH qS).init from
        (Function.update t (fdhTabSlot n (fdhRemPos o ix)) v, ()))
      (fdhEraseTab P s) ⟨o, i, m⟩ = _ := fun v =>
    Pkg.keyedOracle_unblocked ρ _ _ _ _ _ hb hiE
  rw [Pkg.keyedOracle_unblocked ρ _ _ k s _ hbL hi]
  simp only [UCTransparent.KeyedGame.eraseStates, hR]
  have hsim := simAvg_find_sample ρ fdhTabVar (fdhRemX o) (Sum.inl FdhCvTy.D : (fdhTabSig P n).Ty)
    bs kb
    (fdhRemAt P n o) [(fdhRemRep o, ix)] (PMF.uniformFintype P.D)
    (fun v => show (fdhTabSig P n).Car (.inl .D) from v) (PMF.map_id _).symm hbs hkb
    (((DenSt.fixKey (fdhTabGame P n (fdhCvG₈ P qH qS)).init k.toList s.st.1).mem.write
      (IdxEnv.vals [(fdhRemRep o, ix)])
      ((List.map Prod.fst [(fdhRemArg o, (Sum.inl FdhCvTy.bitstring : (fdhTabSig P n).Ty))]).zip
        ((fdhTabEnc P n qH qS).arg o m))))
    (fun v => ((DenSt.fixKey (fdhCvG₈ER P n qH qS).init
      (TKey.toList (show TKey (fdhTabSig P n) (fdhCvG₈ER P n qH qS).init from
        (Function.update t (fdhTabSlot n (fdhRemPos o ix)) v, ())))
      (fdhEraseTab P s :
        CvConf ((fdhCvG₈ER P n qH qS).game ρ (fdhTabEnc P n qH qS))).st.1).mem.write
      (IdxEnv.vals [(fdhRemRep o, ix)])
      ((List.map Prod.fst [(fdhRemArg o, (Sum.inl FdhCvTy.bitstring : (fdhTabSig P n).Ty))]).zip
        ((fdhTabEnc P n qH qS).arg o m))))
    [] (fun v => by
      refine Mem.AgreeOn.write ?_ _ _
      have h := fdhTab_agree_write P n s.st.1.mem
        ⟨Sum.inr FdhTabTy.tab, Function.update t (fdhTabSlot n (fdhRemPos o ix)) v⟩
      rw (occs := .pos [1]) [← fdhCvG₈T_fixKey_mem_n P n qH qS k.toList s.st.1] at h
      exact h) (fun v => by
      erw [fdhRemAt_evalList P n _ _ (fdhTab_arr_write P n _ _ _ _
        (by rcases ho with rfl | rfl <;> simp [fdhTabEnc, PrimSig.extEnc, PrimSig.extV, fdhCvEnc,
          fdhTabVar, fdhRemArg])) o ho]
      simp)
  unfold SimAvg at hsim
  rw [PMF.map_comp]
  have hF : ∀ v : P.D, (Prod.map id (fdhEraseTab P (G' := fdhCvG₈ER P n qH qS))) ∘ (fun r =>
      (Pkg.ansOf ρ (fdhTabEnc P n qH qS) (fdhCvG₈ER P n qH qS) (fdhEraseTab P s)
        ⟨o, (i, m)⟩
        (DenSt.fixKey (fdhCvG₈ER P n qH qS).init
          (TKey.toList (show TKey (fdhTabSig P n) (fdhCvG₈ER P n qH qS).init from
            (Function.update t (fdhTabSlot n (fdhRemPos o ix)) v, ())))
          (fdhEraseTab P s :
            CvConf ((fdhCvG₈ER P n qH qS).game ρ (fdhTabEnc P n qH qS))).st.1)
          [(fdhRemRep o, ix)]
          r).swap) =
      ((Prod.map id (fdhEraseTab P (G' := fdhCvG₈ER P n qH qS))) ∘ (fun r =>
      (Pkg.ansOf ρ (fdhTabEnc P n qH qS) (fdhTabGame P n (fdhCvG₈ P qH qS)) s
        ⟨o, (i, m)⟩
        (DenSt.fixKey (fdhTabGame P n (fdhCvG₈ P qH qS)).init k.toList s.st.1)
        [(fdhRemRep o, ix)]
          r).swap)) := by
    intro v
    funext r
    simp only [Function.comp_apply, Pkg.ansOf, CvGame.ans, CvGame.next, CvGame.out, Prod.swap,
      Prod.map, id, fdhEraseTab, fdhEraseTabSt, DenSt.after]
    unfold DenSt.fixKey
    cases s.st.1.started <;> simp only [Bool.false_eq_true, ↓reduceIte]
  conv_rhs => arg 2; ext v; erw [PMF.map_comp, hF v]
  have hπ : ((Prod.map id (fdhEraseTab P (G' := fdhCvG₈ER P n qH qS))) ∘ (fun r =>
      (Pkg.ansOf ρ (fdhTabEnc P n qH qS) (fdhTabGame P n (fdhCvG₈ P qH qS)) s
        ⟨o, (i, m)⟩
        (DenSt.fixKey (fdhTabGame P n (fdhCvG₈ P qH qS)).init k.toList s.st.1)
        [(fdhRemRep o, ix)]
          r).swap)) =
      (fun x => ((Prod.map id (fdhEraseTab P (G' := fdhCvG₈ER P n qH qS))) ∘ (fun r =>
      (Pkg.ansOf ρ (fdhTabEnc P n qH qS) (fdhTabGame P n (fdhCvG₈ P qH qS)) s
        ⟨o, (i, m)⟩
        (DenSt.fixKey (fdhTabGame P n (fdhCvG₈ P qH qS)).init k.toList s.st.1)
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
  generalize hG : ((Prod.map id (fdhEraseTab P (G' := fdhCvG₈ER P n qH qS))) ∘ (fun r =>
      (Pkg.ansOf ρ (fdhTabEnc P n qH qS) (fdhTabGame P n (fdhCvG₈ P qH qS)) s
        ⟨o, (i, m)⟩
        (DenSt.fixKey (fdhTabGame P n (fdhCvG₈ P qH qS)).init k.toList s.st.1)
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

/-- The slot of an instance below its bound is the slot of its position, below the size of the
table. -/
theorem fdhRemPos_val (n qH qS : ℕ) (hn : 2 * (qH + qS) ≤ n) (o : FdhCvOrc)
    (ho : o = .OH ∨ o = .OS) (ix : ℕ) (hix : (o = .OH → ix < qH) ∧ (o = .OS → ix < qS)) :
    (fdhTabSlot n (fdhRemPos o ix)).val = fdhRemPos o ix := by
  simp only [fdhTabSlot]
  rcases ho with rfl | rfl
  · have := hix.1 rfl
    exact Nat.mod_eq_of_lt (by simp only [fdhRemPos]; omega)
  · have := hix.2 rfl
    exact Nat.mod_eq_of_lt (by simp only [fdhRemPos]; omega)

/-- The mark of an even slot `2 i` with `i` below `qH`: the mark of the instance `i` of `OH`. -/
theorem fdhRemUsed_even (n qH : ℕ) {qS : ℕ} {G : CvGame (fdhCvIface P qH qS)} (c : CvConf G)
    (j : Fin (n + 1)) (i : Fin qH) (hj : j.val = 2 * i.val) :
    fdhRemUsed P n c j = c.used FdhCvOrc.OH i := by
  have h1 : j.val % 2 = 0 ∧ j.val / 2 < qH := ⟨by omega, by have := i.isLt; omega⟩
  have h2 : ¬ (j.val % 2 = 1 ∧ j.val / 2 < qS) := fun h => by omega
  simp only [fdhRemUsed]
  rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2), Bool.or_false]
  congr 1
  exact Fin.ext (by simp only; omega)

/-- The mark of an odd slot `2 i + 1` with `i` below `qS`: the mark of the instance `i` of
`OS`. -/
theorem fdhRemUsed_odd (n qS : ℕ) {qH : ℕ} {G : CvGame (fdhCvIface P qH qS)} (c : CvConf G)
    (j : Fin (n + 1)) (i : Fin qS) (hj : j.val = 2 * i.val + 1) :
    fdhRemUsed P n c j = c.used FdhCvOrc.OS i := by
  have h1 : ¬ (j.val % 2 = 0 ∧ j.val / 2 < qH) := fun h => by omega
  have h2 : j.val % 2 = 1 ∧ j.val / 2 < qS := ⟨by omega, by have := i.isLt; omega⟩
  simp only [fdhRemUsed]
  rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2), Bool.false_or]
  congr 1
  exact Fin.ext (by simp only; omega)

/-- **The slot of a drawing call is used exactly when its instance has been called.** -/
theorem fdhRemUsed_slot (n qH qS : ℕ) (hn : 2 * (qH + qS) ≤ n) {G : CvGame (fdhCvIface P qH qS)}
    (c : CvConf G) (a : CvCall (fdhCvIface P qH qS)) (j : Fin (n + 1))
    (h : fdhRemSlot P n qH qS a = some j) : fdhRemUsed P n c j = c.used a.1 a.2.1 := by
  obtain ⟨o, i, m⟩ := a
  cases o <;> simp only [fdhRemSlot, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · exact fdhRemUsed_even P n qH c _ i
      (fdhRemPos_val n qH qS hn .OH (Or.inl rfl) _ ⟨(fun _ => (i : Fin qH).isLt),
        (fun h => absurd h (by decide))⟩)
  · exact fdhRemUsed_odd P n qS c _ i
      (fdhRemPos_val n qH qS hn .OS (Or.inr rfl) _ ⟨(fun h => absurd h (by decide)),
        (fun _ => (i : Fin qS).isLt)⟩)

/-- The used slots after an answered call: the slot of the call is marked. -/
theorem fdhRemUsed_next (n qH qS : ℕ) (hn : 2 * (qH + qS) ≤ n) {G : CvGame (fdhCvIface P qH qS)}
    (c : CvConf G) (a : CvCall (fdhCvIface P qH qS))
    (r : G.State × CvRet ((fdhCvIface P qH qS).Res a.1) × List (fdhCvIface P qH qS).Ev)
    (j : Fin (n + 1)) :
    fdhRemUsed P n (G.ans c a r).1 j =
      (fdhRemUsed P n c j || decide (fdhRemSlot P n qH qS a = some j)) := by
  have hu : (G.ans c a r).1.used =
      Function.update c.used a.1 (Function.update (c.used a.1) a.2.1 true) := rfl
  by_cases hs : fdhRemSlot P n qH qS a = some j
  · rw [fdhRemUsed_slot P n qH qS hn _ a j hs, fdhRemUsed_slot P n qH qS hn _ a j hs, hu]
    simp [hs]
  · simp only [hs, decide_false, Bool.or_false]
    obtain ⟨o, i, m⟩ := a
    simp only [fdhRemUsed, hu]
    congr 1
    · split
      · rename_i h
        by_cases ho : o = FdhCvOrc.OH
        · subst ho
          have hne : (⟨j.val / 2, h.2⟩ : Fin qH) ≠ i := fun e => hs (by
            simp only [fdhRemSlot, Option.some.injEq]
            refine Fin.ext ?_
            have hv := fdhRemPos_val n qH qS hn .OH (Or.inl rfl) (i : Fin qH).val
              ⟨(fun _ => (i : Fin qH).isLt), (fun h => absurd h (by decide))⟩
            have he := congrArg Fin.val e
            simp only [fdhRemPos] at hv he
            omega)
          erw [Function.update_self, Function.update_of_ne hne]
        · erw [Function.update_of_ne (Ne.symm ho)]
      · rfl
    · split
      · rename_i h
        by_cases ho : o = FdhCvOrc.OS
        · subst ho
          have hne : (⟨j.val / 2, h.2⟩ : Fin qS) ≠ i := fun e => hs (by
            simp only [fdhRemSlot, Option.some.injEq]
            refine Fin.ext ?_
            have hv := fdhRemPos_val n qH qS hn .OS (Or.inr rfl) (i : Fin qS).val
              ⟨(fun h => absurd h (by decide)), (fun _ => (i : Fin qS).isLt)⟩
            have he := congrArg Fin.val e
            simp only [fdhRemPos] at hv he
            omega)
          erw [Function.update_self, Function.update_of_ne hne]
        · erw [Function.update_of_ne (Ne.symm ho)]
      · rfl

/-- An answered call of `OH` or `OS` has its slot. -/
theorem fdhRemSlot_draw (n qH qS : ℕ) (a : CvCall (fdhCvIface P qH qS))
    (ho : a.1 = .OH ∨ a.1 = .OS) : ∃ j, fdhRemSlot P n qH qS a = some j := by
  obtain ⟨o, i, m⟩ := a
  rcases ho with h | h <;> simp only at h <;> subst h <;> exact ⟨_, rfl⟩

/-- **The calls of game 8 other than a first call of a slot** run as the calls of the eager form at
every table (the fact `hsame` of `Pkg.indist_of_stateSlots`). -/
theorem fdhCvG₈ER_same (n qH qS : ℕ) (hn : 2 * (qH + qS) ≤ n) (ρ : ParamVal)
    (k : TKey (fdhTabSig P n) (fdhTabGame P n (fdhCvG₈ P qH qS)).init)
    (s : CvConf ((fdhTabGame P n (fdhCvG₈ P qH qS)).game ρ (fdhTabEnc P n qH qS)))
    (a : CvCall (fdhCvIface P qH qS)) (t : Fin (n + 1) → P.D)
    (hsl : ∀ j, (if ((fdhCvG₈ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).blocked
        (fdhEraseTab P s) a then none else fdhRemSlot P n qH qS a) = some j →
      fdhRemUsed P n (fdhEraseTab P s :
        CvConf ((fdhCvG₈ER P n qH qS).game ρ (fdhTabEnc P n qH qS))) j = true) :
    (((fdhTabGame P n (fdhCvG₈ P qH qS)).keyedGame ρ (fdhTabEnc P n qH qS)).oracle k s a).map
        (Prod.map id (fdhEraseTab P)) =
      (((fdhCvG₈ER P n qH qS).keyedGame ρ (fdhTabEnc P n qH qS)).eraseStates
          (fdhEraseTab P)).oracle
          (show TKey (fdhTabSig P n) (fdhCvG₈ER P n qH qS).init from (t, ()))
          (fdhEraseTab P s) a := by
  have hbE := fdhCvG₈ER_blocked P n qH qS ρ s a
  simp only [UCTransparent.KeyedGame.eraseStates]
  cases hb : ((fdhTabGame P n (fdhCvG₈ P qH qS)).game ρ (fdhTabEnc P n qH qS)).blocked s a with
  | true =>
    rw [hb] at hbE
    rw [fdhTab_keyedOracle_blocked P _ k s a hb]
    erw [fdhTab_keyedOracle_blocked P (fdhCvG₈ER P n qH qS) (t, ()) (fdhEraseTab P s) a hbE]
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
    have hav : (((fdhTabGame P n (fdhCvG₈ P qH qS)).inst? ρ s.st.1.avail o
        ((fdhTabEnc P n qH qS).idx o i))).isSome = true := by
      simp only [CvGame.blocked, Pkg.den, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not,
        Bool.not_false] at hb
      exact hb.1.2
    obtain ⟨⟨ι, xs, b⟩, hi⟩ := Option.isSome_iff_exists.1 hav
    obtain ⟨hocc, hdr, -⟩ := fdhCvG₈T_decls_n P n qH qS _ (Pkg.inst?_mem_decls ρ _ hi)
    simp only [not_or] at hnd
    have hiE : (fdhCvG₈ER P n qH qS).inst? ρ (fdhEraseTab P s :
        CvConf ((fdhCvG₈ER P n qH qS).game ρ (fdhTabEnc P n qH qS))).st.1.avail o
        ((fdhTabEnc P n qH qS).idx o i) = some (ι, xs, b) := by
      refine (fdhCvG₈ER_inst? P n qH qS ρ _ o _).trans ?_
      exact (congrArg (Option.map _) hi).trans (by rw [Option.map_some, hdr hnd.1 hnd.2])
    refine fdhTab_oracle_erase P _ _ _ k _ s _ _ hb hbE hi hiE rfl rfl rfl rfl ?_
    refine sim_erase_of_agree (ρ := ρ) [fdhTabVar] ι b (by simpa using hocc)
      (Mem.AgreeOn.write ?_ _ _) rfl
    have h := fdhTab_agree_write P n s.st.1.mem ⟨Sum.inr FdhTabTy.tab, t⟩
    rw (occs := .pos [1]) [← fdhCvG₈T_fixKey_mem_n P n qH qS k.toList s.st.1] at h
    exact h

/-- **The calls of the eager form read the table only at the slot of the call** (the fact
`hframe` of `Pkg.indist_of_stateSlots`). -/
theorem fdhCvG₈ER_frame (n qH qS : ℕ) (hn : 2 * (qH + qS) ≤ n) (ρ : ParamVal)
    (s : CvConf ((fdhCvG₈ER P n qH qS).game ρ (fdhTabEnc P n qH qS)))
    (a : CvCall (fdhCvIface P qH qS)) (t t' : Fin (n + 1) → P.D)
    (hs : fdhEraseTab P (G' := fdhCvG₈ER P n qH qS) s = s) (hw : AvailMap.Wf s.st.1.avail)
    (ht : ∀ j, (if ((fdhCvG₈ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).blocked s a then none
        else fdhRemSlot P n qH qS a) = some j → fdhRemUsed P n s j = false → t j = t' j) :
    (((fdhCvG₈ER P n qH qS).keyedGame ρ (fdhTabEnc P n qH qS)).eraseStates
        (fdhEraseTab P)).oracle
        (show TKey (fdhTabSig P n) (fdhCvG₈ER P n qH qS).init from (t, ())) s a =
      (((fdhCvG₈ER P n qH qS).keyedGame ρ (fdhTabEnc P n qH qS)).eraseStates
        (fdhEraseTab P)).oracle
        (show TKey (fdhTabSig P n) (fdhCvG₈ER P n qH qS).init from (t', ())) s a := by
  have hst : s.st.1.started = false := (congrArg (fun c => c.st.1.started) hs).symm
  simp only [UCTransparent.KeyedGame.eraseStates]
  cases hb : ((fdhCvG₈ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).blocked s a with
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
      have hbL : ((fdhTabGame P n (fdhCvG₈ P qH qS)).game ρ (fdhTabEnc P n qH qS)).blocked
          (fdhEraseTab P s) ⟨o, i, m⟩ = false := by
        rw [← fdhCvG₈ER_blocked P n qH qS ρ, fdhEraseTab_idem, hs, hb]
      have hav : (((fdhTabGame P n (fdhCvG₈ P qH qS)).inst? ρ s.st.1.avail o [ix])).isSome =
          true := by
        simp only [CvGame.blocked, Pkg.den, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not,
          Bool.not_false, hix] at hbL
        exact hbL.1.2
      obtain ⟨⟨ι, xs, b⟩, hi⟩ := Option.isSome_iff_exists.1 hav
      obtain ⟨rfl, rfl, bs, kb, rfl, hbs, hkb⟩ := fdhCvG₈T_inst_draw P n qH qS ρ hw o ho _ hi
      have hiE : (fdhCvG₈ER P n qH qS).inst? ρ s.st.1.avail o ((fdhTabEnc P n qH qS).idx o i) =
          some ([(fdhRemRep o, ix)], [(fdhRemArg o, .inl .bitstring)],
            .find bs (.assign (fdhRemX o) (fdhRemAt P n o) kb)) := by
        rw [hix]
        refine (fdhCvG₈ER_inst? P n qH qS ρ _ o _).trans ?_
        exact (congrArg (Option.map _) hi).trans (by rw [Option.map_some, fdhRemT_draw P n o ho])
      refine fdhTab_oracle_erase P _ _ _ _ _ s s _ hb hb hiE hiE rfl rfl rfl rfl ?_
      rw [fdhCvG₈ER_fixKey_mem P n qH qS t _ hst, fdhCvG₈ER_fixKey_mem P n qH qS t' _ hst]
      refine Body.sim_find_assign_erase ρ fdhTabVar (fdhRemX o) bs kb _ _ hbs hkb _ _ []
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
      have hbL : ((fdhTabGame P n (fdhCvG₈ P qH qS)).game ρ (fdhTabEnc P n qH qS)).blocked
          (fdhEraseTab P s) ⟨o, i, m⟩ = false := by
        rw [← fdhCvG₈ER_blocked P n qH qS ρ, fdhEraseTab_idem, hs, hb]
      have hav : (((fdhTabGame P n (fdhCvG₈ P qH qS)).inst? ρ s.st.1.avail o
          ((fdhTabEnc P n qH qS).idx o i))).isSome = true := by
        simp only [CvGame.blocked, Pkg.den, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not,
          Bool.not_false] at hbL
        exact hbL.1.2
      obtain ⟨⟨ι, xs, b⟩, hi⟩ := Option.isSome_iff_exists.1 hav
      obtain ⟨hocc, hdr, -⟩ := fdhCvG₈T_decls_n P n qH qS _ (Pkg.inst?_mem_decls ρ _ hi)
      have hiE : (fdhCvG₈ER P n qH qS).inst? ρ s.st.1.avail o ((fdhTabEnc P n qH qS).idx o i) =
          some (ι, xs, b) := by
        refine (fdhCvG₈ER_inst? P n qH qS ρ _ o _).trans ?_
        exact (congrArg (Option.map _) hi).trans (by rw [Option.map_some, hdr ho.1 ho.2])
      refine fdhTab_oracle_erase P _ _ _ _ _ s s _ hb hb hiE hiE rfl rfl rfl rfl ?_
      rw [fdhCvG₈ER_fixKey_mem P n qH qS t _ hst, fdhCvG₈ER_fixKey_mem P n qH qS t' _ hst]
      exact sim_erase_of_agree (ρ := ρ) [fdhTabVar] ι b (by simpa using hocc)
        (Mem.AgreeOn.write (fdhTab_agree_write₂ P n _ _ _) _ _) rfl

/-- **The memory of a call of the eager form holds the table of the key**, and agrees outside the
table with the memory of the call from the configuration with the table erased. -/
theorem fdhCvG₈ER_fixKey_tab (n qH qS : ℕ) (t : Fin (n + 1) → P.D) (st : DenSt (fdhTabSig P n))
    (hk : st.started = true → st.mem.arr fdhTabVar [] = some ⟨Sum.inr FdhTabTy.tab, t⟩) :
    (st.fixKey (fdhCvG₈ER P n qH qS).init
      (TKey.toList (show TKey (fdhTabSig P n) (fdhCvG₈ER P n qH qS).init from (t, ())))).mem.arr
        fdhTabVar [] = some ⟨Sum.inr FdhTabTy.tab, t⟩ ∧
    Mem.AgreeOn (fun y => y ∉ [fdhTabVar])
      ((st.mem.erase [fdhTabVar]).write [] [(fdhTabVar, ⟨Sum.inr FdhTabTy.tab, t⟩)])
      (st.fixKey (fdhCvG₈ER P n qH qS).init
        (TKey.toList (show TKey (fdhTabSig P n) (fdhCvG₈ER P n qH qS).init from (t, ())))).mem := by
  cases h : st.started with
  | true =>
    have hf : st.fixKey (fdhCvG₈ER P n qH qS).init
        (TKey.toList (show TKey (fdhTabSig P n) (fdhCvG₈ER P n qH qS).init from (t, ()))) = st := by
      simp [DenSt.fixKey, h]
    rw [hf]
    have ha := fdhTab_agree_write P n st.mem ⟨Sum.inr FdhTabTy.tab, t⟩
    exact ⟨hk h, fun y hy => (ha.1 y hy).symm, ha.2.1.symm, ha.2.2.symm⟩
  | false =>
    rw [fdhCvG₈ER_fixKey_mem P n qH qS t st h]
    refine ⟨fdhTab_arr_write P n _ _ [] [] (by simp), fun y hy => ?_, rfl, rfl⟩
    have hy' : y ≠ fdhTabVar := by simpa using hy
    rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using hy'),
      Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using hy')]
    simp [Mem.erase, hy']

/-- Erasing the table keeps the refusals of the eager form. -/
theorem fdhCvG₈ER_blocked_erase (n qH qS : ℕ) (ρ : ParamVal)
    (c : CvConf ((fdhCvG₈ER P n qH qS).game ρ (fdhTabEnc P n qH qS)))
    (a : CvCall (fdhCvIface P qH qS)) :
    ((fdhCvG₈ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).blocked
        (fdhEraseTab P (G' := fdhCvG₈ER P n qH qS) c) a =
      ((fdhCvG₈ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).blocked c a := by
  simp only [CvGame.blocked, fdhEraseTab]
  congr 2
  simp only [Pkg.den, fdhEraseTabSt]
  rw [fdhCvG₈ER_guardOk P n qH qS ρ _ c.st.1.mem,
    fdhCvG₈ER_guardOk P n qH qS ρ c.st.1.mem c.st.1.mem]

/-- **The calls of the eager form do not read the erased part of a configuration** (the fact
`herase` of `Pkg.indist_of_stateSlots`). -/
theorem fdhCvG₈ER_erase (n qH qS : ℕ) (ρ : ParamVal) (t : Fin (n + 1) → P.D)
    (s : CvConf ((fdhCvG₈ER P n qH qS).game ρ (fdhTabEnc P n qH qS)))
    (a : CvCall (fdhCvIface P qH qS)) (hw : AvailMap.Wf s.st.1.avail)
    (hk : s.st.1.started = true → s.st.1.mem.arr fdhTabVar [] =
      some ⟨Sum.inr FdhTabTy.tab, t⟩) :
    (((fdhCvG₈ER P n qH qS).keyedGame ρ (fdhTabEnc P n qH qS)).oracle
        (show TKey (fdhTabSig P n) (fdhCvG₈ER P n qH qS).init from (t, ()))
        (fdhEraseTab P (G' := fdhCvG₈ER P n qH qS) s) a).map
        (Prod.map id (fdhEraseTab P (G' := fdhCvG₈ER P n qH qS))) =
      (((fdhCvG₈ER P n qH qS).keyedGame ρ (fdhTabEnc P n qH qS)).oracle
        (show TKey (fdhTabSig P n) (fdhCvG₈ER P n qH qS).init from (t, ())) s a).map
        (Prod.map id (fdhEraseTab P (G' := fdhCvG₈ER P n qH qS))) := by
  have hbE := fdhCvG₈ER_blocked_erase P n qH qS ρ s a
  cases hb : ((fdhCvG₈ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).blocked s a with
  | true =>
    rw [hb] at hbE
    erw [fdhTab_keyedOracle_blocked P _ _ _ a hbE, fdhTab_keyedOracle_blocked P _ _ s a hb]
    simp only [PMF.pure_map, Prod.map, id]
    rw [fdhEraseTab_idem]
  | false =>
    rw [hb] at hbE
    obtain ⟨o, i, m⟩ := a
    have hbL : ((fdhTabGame P n (fdhCvG₈ P qH qS)).game ρ (fdhTabEnc P n qH qS)).blocked
        (fdhEraseTab P s) ⟨o, i, m⟩ = false := by
      rw [← fdhCvG₈ER_blocked P n qH qS ρ, fdhEraseTab_idem, hbE]
    have hav : (((fdhTabGame P n (fdhCvG₈ P qH qS)).inst? ρ s.st.1.avail o
        ((fdhTabEnc P n qH qS).idx o i))).isSome = true := by
      simp only [CvGame.blocked, Pkg.den, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not,
        Bool.not_false] at hbL
      exact hbL.1.2
    obtain ⟨⟨ι, xs, b⟩, hi⟩ := Option.isSome_iff_exists.1 hav
    obtain ⟨hocc, hdr, -⟩ := fdhCvG₈T_decls_n P n qH qS _ (Pkg.inst?_mem_decls ρ _ hi)
    have hiE : (fdhCvG₈ER P n qH qS).inst? ρ s.st.1.avail o ((fdhTabEnc P n qH qS).idx o i) =
        some (ι, xs, fdhRemT P n b) := by
      refine (fdhCvG₈ER_inst? P n qH qS ρ _ o _).trans ?_
      exact (congrArg (Option.map _) hi).trans (by rw [Option.map_some])
    refine fdhTab_oracle_erase P _ _ _ _ _ _ s _ hbE hb hiE hiE rfl rfl rfl rfl ?_
    obtain ⟨h30, hag⟩ := fdhCvG₈ER_fixKey_tab P n qH qS t s.st.1 hk
    rw [show (fdhEraseTab P (G' := fdhCvG₈ER P n qH qS) s).st.1 = fdhEraseTabSt P n s.st.1 from
      rfl, fdhCvG₈ER_fixKey_mem P n qH qS t _ rfl]
    simp only [fdhEraseTabSt]
    by_cases ho : o = FdhCvOrc.OH ∨ o = FdhCvOrc.OS
    · have hix : ∃ ix, (fdhTabEnc P n qH qS).idx o i = [ix] := by
        rcases ho with rfl | rfl <;> exact ⟨_, rfl⟩
      obtain ⟨ix, hix⟩ := hix
      rw [hix] at hi
      obtain ⟨rfl, rfl, bs, kb, rfl, hbs, hkb⟩ := fdhCvG₈T_inst_draw P n qH qS ρ hw o ho _ hi
      rw [fdhRemT_draw P n o ho]
      refine Body.sim_find_assign_erase ρ fdhTabVar (fdhRemX o) bs kb _ _ hbs hkb _ _ []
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
theorem fdhCvG₈ER_presR (n qH qS : ℕ) (ρ : ParamVal) (t : Fin (n + 1) → P.D)
    (s : CvConf ((fdhCvG₈ER P n qH qS).game ρ (fdhTabEnc P n qH qS)))
    (a : CvCall (fdhCvIface P qH qS)) (hw : AvailMap.Wf s.st.1.avail)
    (hk : s.st.1.started = true → s.st.1.mem.arr fdhTabVar [] =
      some ⟨Sum.inr FdhTabTy.tab, t⟩)
    (z : CvOut (fdhCvIface P qH qS) × CvConf ((fdhCvG₈ER P n qH qS).game ρ (fdhTabEnc P n qH qS)))
    (hz : z ∈ (((fdhCvG₈ER P n qH qS).keyedGame ρ (fdhTabEnc P n qH qS)).oracle
      (show TKey (fdhTabSig P n) (fdhCvG₈ER P n qH qS).init from (t, ())) s a).support) :
    AvailMap.Wf z.2.st.1.avail ∧
      (z.2.st.1.started = true → z.2.st.1.mem.arr fdhTabVar [] =
        some ⟨Sum.inr FdhTabTy.tab, t⟩) := by
  refine ⟨fdhTab_keyedOracle_wf P _ _ s a hw z hz, ?_⟩
  rcases fdhTab_keyedOracle_support P _ _ s a z hz with ⟨-, rfl⟩ | ⟨-, ι, xs, b, r, hi, hr, rfl⟩
  · exact hk
  · intro _
    rw [fdhCvG₈ER_inst?, Option.map_eq_some_iff] at hi
    obtain ⟨⟨ι₀, xs₀, b₀⟩, hi₀, he⟩ := hi
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have hd := Pkg.inst?_mem_decls ρ _ hi₀
    obtain ⟨-, -, hdefs⟩ := fdhCvG₈T_decls_n P n qH qS _ hd
    have hargs := fdhCvG₈T_decls_args_n P n qH qS _ hd
    have hret := OracleAdv.returns_of_mem_support_run (noOracle Unit) _ () r hr
    have h := Body.run_arr_eq ρ _ _ _ hret fdhTabVar [] (Or.inl hdefs)
    simp only [Pkg.ansOf, CvGame.ans, CvGame.next, Prod.swap, DenSt.after]
    rw [h]
    simp only
    rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (fun hx => hargs (by
      obtain ⟨p, hp, hpx⟩ := List.mem_map.1 hx
      exact hpx ▸ (List.of_mem_zip hp).1))]
    exact (fdhCvG₈ER_fixKey_tab P n qH qS t s.st.1 hk).1

/-- **Game 8 and its eager form with both groups on one table realize one another with bound
`0`**, in the extended signature with at least `2 (qH + qS)` slots: `Pkg.indist_of_stateSlots`
with the table drawn in the first activation, the states of the eager form compared with the table
erased, and the slot of an answered call of `OH` or `OS` its even or odd slot. -/
theorem fdhCvG₈T_indist_G₈ER (n qH qS : ℕ) (hn : 2 * (qH + qS) ≤ n) (ρ : ParamVal) :
    Indist ((fdhTabGame P n (fdhCvG₈ P qH qS)).game ρ (fdhTabEnc P n qH qS)).sys
        ((fdhCvG₈ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).sys (fun _ _ => 0) ∧
      Indist ((fdhCvG₈ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).sys
        ((fdhTabGame P n (fdhCvG₈ P qH qS)).game ρ (fdhTabEnc P n qH qS)).sys (fun _ _ => 0) := by
  refine Pkg.indist_of_stateSlots ρ (fdhTabEnc P n qH qS) (fdhTabGame P n (fdhCvG₈ P qH qS))
    (fdhCvG₈ER P n qH qS) (ι := Fin (n + 1)) (X := P.D)
    (fun _ t => (show TKey (fdhTabSig P n) (fdhCvG₈ER P n qH qS).init from (t, ())))
    (fdhCvG₈ER_keyDist P n qH qS) (fdhEraseTab P)
    (fun k c => AvailMap.Wf c.st.1.avail ∧
      (c.st.1.started = true → c.st.1.mem.arr fdhTabVar [] =
        some ⟨Sum.inr FdhTabTy.tab, k.1⟩))
    ?_ ?_ ?_
    (fun c a => if ((fdhCvG₈ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).blocked c a then none
      else fdhRemSlot P n qH qS a)
    (fun c j => fdhRemUsed P n c j)
    (fun _ c => fdhEraseTab P (G' := fdhCvG₈ER P n qH qS) c = c ∧ AvailMap.Wf c.st.1.avail)
    (none, []) ?_ ?_ ?_ ?_ ?_
    (fun _ c => fdhEraseTab P c) (fun _ c => AvailMap.Wf c.st.1.avail) ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun _ => ⟨AvailMap.wf_initSt _, fun h => absurd h Bool.false_ne_true⟩
  · rintro ⟨t, ⟨⟩⟩ s a hs z hz
    exact fdhCvG₈ER_presR P n qH qS ρ t s a hs.1 hs.2 z hz
  · rintro ⟨t, ⟨⟩⟩ s a hs
    exact fdhCvG₈ER_erase P n qH qS ρ t s a hs.1 hs.2
  · exact fun _ => ⟨fdhEraseTab_idem P _, AvailMap.wf_initSt (fdhCvG₈ER P n qH qS)⟩
  · intro _ t s a hs z hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    exact ⟨fdhEraseTab_idem P _, fdhTab_keyedOracle_wf P _ _ s a hs.2 y hy⟩
  · exact fun _ s a t t' hs ht => fdhCvG₈ER_frame P n qH qS hn ρ s a t t' hs.1 hs.2 ht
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
    cases hb : ((fdhCvG₈ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).blocked
      (fdhEraseTab P s) a with
    | true => simp [hb] at hsl
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hsl
      exact fdhCvG₈ER_lazy P n qH qS ρ k s a j t hs hb hsl
  · exact fun k s a t _ hsl => fdhCvG₈ER_same P n qH qS hn ρ k s a t hsl

/-- **Game 8 and its eager form with both groups on one table realize one another with bound
`0`**, from game 8 in the signature of the import (`fdhTabGame_indist`). -/
theorem fdhCvG₈_indist_G₈ER (n qH qS : ℕ) (hn : 2 * (qH + qS) ≤ n) (ρ : ParamVal) :
    Indist ((fdhCvG₈ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
        ((fdhCvG₈ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).sys (fun _ _ => 0) ∧
      Indist ((fdhCvG₈ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).sys
        ((fdhCvG₈ P qH qS).game ρ (fdhCvEnc P qH qS)).sys (fun _ _ => 0) := by
  obtain ⟨h₁, h₂⟩ := fdhTabGame_indist P n qH qS ρ (fdhCvG₈ P qH qS) (fdhCvG₈_noAppPat P qH qS)
  obtain ⟨h₃, h₄⟩ := fdhCvG₈T_indist_G₈ER P n qH qS hn ρ
  exact ⟨by simpa using h₂.trans h₃, by simpa using h₄.trans h₁⟩

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH
