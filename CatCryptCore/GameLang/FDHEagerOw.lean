/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.FDHEagerCall
public import CatCryptCore.Crypto.CryptoVerifLogic.Import.FDH.OwSig

/-!
# FDH: the eager form of game 13

Game 13 of the trace of `fdh.ocv` draws the preimage `x` (variable `22`) of a hash value lazily,
in the else branch of the `find` of `OH`. In the signature extended for `ow` at one key and
`qH + 1` preimages (`fdhOwSig P 0 qH`), its eager form `fdhCvG₁₃E` draws a uniform table of
preimages (variable `30`) in its first activation and assigns `at(tab, i, i)` to `x[i]` in place
of the draw: the entry at the key `0` and the slot of `i` (`fdhOwSlot`). The per-call facts of
`Pkg.indist_of_stateSlots` follow those of game 13 (`GameLang/FDHEagerCall.lean`) with the
erasure of `GameLang/EraseVar.lean`, the slot of an answered call of `OH` at the index `i` being
the slot of `i`, used once the instance `i` has been called.

## Main results

* `fdhOwAt`, `fdhCvG₁₃E`, `fdhCvG₁₃E_keyDist` — the read of the table, the eager form of game 13
  and its initial draws.
* `fdhOwSlot`, `fdhOhSlot`, `fdhOhUsed` — the slots of the calls of `OH` and their marks.
* `fdhCvG₁₃T_inst_OH`, `fdhCvG₁₃T_decls`, `fdhOwAt_evalList` — the instance of `OH`, the
  declarations of game 13 and the read of the table.
* `fdhCvG₁₃_lazy`, `fdhCvG₁₃_same`, `fdhCvG₁₃E_frame`, `fdhCvG₁₃E_erase` — the per-call facts.
* `fdhCvG₁₃T_indist_G₁₃E`, `fdhCvG₁₃_indist_G₁₃E` — game 13 and its eager form realize one
  another with bound `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCTransparent CatCrypt.GameLang.Lib

variable (P : FdhCvPrims)

/-- The entry of the table of preimages at the key and the slot of the replication index `0`:
`at(tab, i, i)`, read at one key. -/
def fdhOwAt (mK mF : ℕ) : Exp (fdhOwSig P mK mF) :=
  .app (Sum.inr FdhOwFn.at) [.var fdhTabVar [], .idx 0, .idx 0]

/-- **The eager form of game 13** in the signature extended for `ow` at one key and `qH + 1`
preimages: the image of game 13 with the table drawn in the first activation and the preimage `x`
of `OH` read off it at the slot of the instance. -/
noncomputable def fdhCvG₁₃E (qH qS : ℕ) : Game (fdhOwSig P 0 qH) (fdhCvIface P qH qS) :=
  { (fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).mapBody (Body.drawToRead 22 (fdhOwAt P 0 qH)) with
    init := [(fdhTabVar, Sum.inr FdhOwTy.tab)] }

/-- **The initial draws of the eager form of game 13** are those of the image of game 13 followed
by a uniform table. -/
theorem fdhCvG₁₃E_keyDist (qH qS : ℕ) :
    tkeyDist (fdhCvG₁₃E P qH qS).init =
      (tkeyDist (fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).init).bind fun _ =>
        (PMF.uniformFintype (OwIdx 1 (qH + 1) → P.D)).map fun t =>
          (show TKey (fdhOwSig P 0 qH) (fdhCvG₁₃E P qH qS).init from (t, ())) := by
  change (PMF.uniformFintype (OwIdx 1 (qH + 1) → P.D)).bind
      (fun v => (PMF.pure ()).map fun k => (v, k)) =
    (PMF.pure ()).bind fun _ => (PMF.uniformFintype (OwIdx 1 (qH + 1) → P.D)).map fun t => (t, ())
  rw [PMF.pure_bind]
  simp only [PMF.pure_map]
  exact PMF.bind_pure_comp _ _

/-- The slot of the replication index `i` of `OH` in the table of preimages at the one key. -/
def fdhOwSlot (n i : ℕ) : OwIdx 1 (n + 1) := (fdhTabSlot 0 i, fdhTabSlot n i)

/-- The slot of a call of the hash oracle: the slot of its index in the table. -/
def fdhOhSlot (qH qS : ℕ) : CvCall (fdhCvIface P qH qS) → Option (OwIdx 1 (qH + 1))
  | ⟨.OH, i, _⟩ => some (fdhOwSlot qH (i : Fin qH).val)
  | _ => none

/-- Whether the slot `j` of the table is used: the instance of the hash oracle at `j` has been
called. -/
def fdhOhUsed {qH qS : ℕ} {G : CvGame (fdhCvIface P qH qS)} (c : CvConf G)
    (j : OwIdx 1 (qH + 1)) : Bool :=
  if h : j.2.val < qH then c.used FdhCvOrc.OH (show Fin qH from ⟨j.2.val, h⟩) else false

/-- The slot of an index below `qH` is the slot `j` exactly when the index is the second
component of `j`. -/
theorem fdhOwSlot_eq_iff {qH : ℕ} (i : ℕ) (hi : i < qH) (j : OwIdx 1 (qH + 1)) :
    fdhOwSlot qH i = j ↔ i = j.2.val := by
  have h2 : (fdhTabSlot qH i).val = i := Nat.mod_eq_of_lt (by omega)
  constructor
  · rintro rfl
    exact h2.symm
  · intro h
    exact Prod.ext (Subsingleton.elim _ _) (Fin.ext (h2.trans h))

/-- The guards of the image of game 13 in the extended signature are empty. -/
theorem fdhCvG₁₃T_guards (qH qS : ℕ) :
    (fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).allDecl (fun _ _ g => g.isEmpty) = true := by
  rfl

/-- The instances of the eager form of game 13 are those of the image of game 13, with their bodies
in the eager form. -/
theorem fdhCvG₁₃E_inst? (qH qS : ℕ) (ρ : ParamVal) (av : AvailMap)
    (o : (fdhCvIface P qH qS).Orc) (ĩ : List ℕ) :
    (fdhCvG₁₃E P qH qS).inst? ρ av o ĩ =
      ((fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).inst? ρ av o ĩ).map
        fun r => (r.1, r.2.1, Body.drawToRead 22 (fdhOwAt P 0 qH) r.2.2) :=
  Pkg.inst?_mapBody (T := Body.drawToRead 22 (fdhOwAt P 0 qH)) ρ
    (fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)) av o ĩ

/-- The guards of the eager form of game 13 hold as those of the image of game 13, at every
memory. -/
theorem fdhCvG₁₃E_guardOk (qH qS : ℕ) (ρ : ParamVal) (m m' : Mem (fdhOwSig P 0 qH))
    (av : AvailMap) (o : (fdhCvIface P qH qS).Orc) (ĩ : List ℕ) :
    (fdhCvG₁₃E P qH qS).guardOk ρ m av o ĩ =
      (fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).guardOk ρ m' av o ĩ := by
  unfold Pkg.guardOk
  have he : (fdhCvG₁₃E P qH qS).guard? ρ av o ĩ =
      (fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).guard? ρ av o ĩ :=
    Pkg.guard?_mapBody (T := Body.drawToRead 22 (fdhOwAt P 0 qH)) ρ
      (fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)) av o ĩ
  rw [he]
  cases h : (fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).guard? ρ av o ĩ with
  | none => rfl
  | some r =>
    obtain ⟨ι, g⟩ := r
    obtain ⟨_, _, hgd⟩ := Pkg.allDecl_guard? ρ _ _ (fdhCvG₁₃T_guards P qH qS) h
    simp only [List.isEmpty_iff] at hgd
    subst hgd
    rfl

/-- **Availability in the eager form of game 13**: the instances available at a state with the
table erased are those of the image of game 13 at the state. -/
theorem fdhCvG₁₃E_avail (qH qS : ℕ) (ρ : ParamVal) (st : DenSt (fdhOwSig P 0 qH))
    (o : (fdhCvIface P qH qS).Orc) (i : (fdhCvIface P qH qS).Idx o) :
    ((fdhCvG₁₃E P qH qS).den ρ (fdhOwEnc P 0 qH qH qS)).avail (DenSt.eraseVar fdhTabVar st) o i =
      ((fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).den ρ (fdhOwEnc P 0 qH qH qS)).avail st o i := by
  simp only [Pkg.den, DenSt.eraseVar, fdhCvG₁₃E_inst?, Option.isSome_map]

/-- **Argument checks in the eager form of game 13**: a call at a state with the table erased
passes its argument check exactly when it passes it in the image of game 13 at the state. -/
theorem fdhCvG₁₃E_acc (qH qS : ℕ) (ρ : ParamVal) (st : DenSt (fdhOwSig P 0 qH))
    (o : (fdhCvIface P qH qS).Orc) (i : (fdhCvIface P qH qS).Idx o)
    (x : (fdhCvIface P qH qS).Arg o) :
    ((fdhCvG₁₃E P qH qS).den ρ (fdhOwEnc P 0 qH qH qS)).acc (DenSt.eraseVar fdhTabVar st) o i x =
      ((fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).den ρ (fdhOwEnc P 0 qH qH qS)).acc st o i x := by
  simp only [Pkg.den, DenSt.eraseVar, fdhCvG₁₃E_guardOk P qH qS ρ _ st.mem]

/-- **Refusals of the eager form of game 13**: a call is refused at a configuration with the table
erased exactly when the image of game 13 refuses it. -/
theorem fdhCvG₁₃E_blocked (qH qS : ℕ) (ρ : ParamVal)
    (s : CvConf ((fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).game ρ (fdhOwEnc P 0 qH qH qS)))
    (a : CvCall (fdhCvIface P qH qS)) :
    ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).blocked (confEraseVar fdhTabVar s) a =
      ((fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).game ρ (fdhOwEnc P 0 qH qH qS)).blocked s a := by
  simp only [CvGame.blocked, confEraseVar]
  rw [fdhCvG₁₃E_avail P qH qS ρ s.st.1 a.1 a.2.1, fdhCvG₁₃E_acc P qH qS ρ s.st.1 a.1 a.2.1 a.2.2]

/-- **The instance of the hash oracle in the image of game 13**, under the availability
discipline: it runs at the index environment binding the replication index `0` to the index of
the call, with the argument variable `2`, and its body searches by `find` and draws the preimage
`x` (variable `22`) in its else branch, neither mentioning the table. -/
theorem fdhCvG₁₃T_inst_OH (qH qS : ℕ) (ρ : ParamVal) {av : AvailMap} (hav : AvailMap.Wf av)
    (i : ℕ) {r : IdxEnv × List (Var × (fdhOwSig P 0 qH).Ty) ×
      Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH))}
    (h : (fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).inst? ρ av FdhCvOrc.OH [i] = some r) :
    r.1 = [(0, i)] ∧ r.2.1 = [(2, .inl .bitstring)] ∧ ∃ bs k,
      r.2.2 = .find bs (.sample 22 (.inl .D) k) ∧ bs.occurs fdhTabVar = false ∧
        k.occurs fdhTabVar = false := by
  obtain ⟨sp, pre, ι, Q, ι₂, hι, hQ, hQi, h1, h2⟩ := Pkg.inst?_ext ρ _ _ _ h
  rcases sp with _ | n
  · simp [Pkg.oset?, Pkg.mapSig, fdhCvG₁₃, OSet.mapSig] at hQ
    subst hQ
    simp [OSet.inst?, id] at hQi
  · have hn : n = 1 := by
      by_contra hn
      simp [Pkg.oset?, Pkg.mapSig, fdhCvG₁₃, OSet.mapSig] at hQ
      exact hn hQ.1.symm
    subst hn
    simp [Pkg.oset?, Pkg.mapSig, fdhCvG₁₃, OSet.mapSig] at hQ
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

/-- Fixing the (empty) initial draws of the image of game 13 keeps the memory. -/
theorem fdhCvG₁₃T_fixKey_mem (qH qS : ℕ) (l : List (Val (fdhOwSig P 0 qH)))
    (st : DenSt (fdhOwSig P 0 qH)) :
    (st.fixKey (fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).init l).mem = st.mem := by
  unfold DenSt.fixKey
  cases st.started <;> rfl

/-- **The read of the table at the slot of an instance.** At a memory holding the table `t` at
the empty index list, `at(tab, i, i)` at the index environment binding `0` to `i` reads the entry
of `t` at the slot of `i`. -/
theorem fdhOwAt_evalList (n : ℕ) (m : Mem (fdhOwSig P 0 n)) (t : OwIdx 1 (n + 1) → P.D)
    (h30 : m.arr fdhTabVar [] = some ⟨Sum.inr FdhOwTy.tab, t⟩) (i : ℕ) :
    Exp.evalList (m.env [(0, i)]) [fdhOwAt P 0 n] = [⟨.inl .D, t (fdhOwSlot n i)⟩] := by
  simp [Exp.evalList, Exp.eval, fdhOwAt, Mem.env, h30]
  rfl

/-- **A call of the hash oracle of game 13 as an average of calls of its eager form.** -/
theorem fdhCvG₁₃_lazy (qH qS : ℕ) (ρ : ParamVal)
    (k : TKey (fdhOwSig P 0 qH) (fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).init)
    (s : CvConf ((fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).game ρ (fdhOwEnc P 0 qH qH qS)))
    (a : CvCall (fdhCvIface P qH qS)) (j : OwIdx 1 (qH + 1)) (t : OwIdx 1 (qH + 1) → P.D)
    (hs : AvailMap.Wf s.st.1.avail)
    (hb : ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).blocked (confEraseVar fdhTabVar s) a
        = false)
    (hsl : fdhOhSlot P qH qS a = some j) :
    (((fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).keyedGame ρ (fdhOwEnc P 0 qH qH qS)).oracle k s a).map
        (Prod.map id (confEraseVar fdhTabVar)) =
      (PMF.uniformFintype P.D).bind fun v =>
        (((fdhCvG₁₃E P qH qS).keyedGame ρ (fdhOwEnc P 0 qH qH qS)).eraseStates
          (confEraseVar fdhTabVar)).oracle
          (show TKey (fdhOwSig P 0 qH) (fdhCvG₁₃E P qH qS).init from (Function.update t j v, ()))
          (confEraseVar fdhTabVar s) a := by
  obtain ⟨o, i, m⟩ := a
  cases o <;> simp only [fdhOhSlot, reduceCtorEq] at hsl
  obtain rfl := Option.some.inj hsl
  have hbL := (fdhCvG₁₃E_blocked P qH qS ρ s _).symm.trans hb
  have hav : (((fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).inst? ρ s.st.1.avail FdhCvOrc.OH
      [(i : Fin qH).val])).isSome = true := by
    simp only [CvGame.blocked, Pkg.den, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not,
      Bool.not_false] at hbL
    exact hbL.1.2
  obtain ⟨⟨ι, xs, b⟩, hi⟩ := Option.isSome_iff_exists.1 hav
  obtain ⟨rfl, rfl, bs, kb, rfl, hbs, hkb⟩ := fdhCvG₁₃T_inst_OH P qH qS ρ hs _ hi
  have hiE : (fdhCvG₁₃E P qH qS).inst? ρ (confEraseVar fdhTabVar s :
      CvConf ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS))).st.1.avail FdhCvOrc.OH
      [(i : Fin qH).val] = some ([(0, (i : Fin qH).val)], [(2, .inl .bitstring)],
        .find bs (.assign 22 (fdhOwAt P 0 qH) kb)) := by
    refine (fdhCvG₁₃E_inst? P qH qS ρ _ FdhCvOrc.OH _).trans ?_
    exact (congrArg (Option.map _) hi).trans (by rw [Option.map_some]; rfl)
  have hR : ∀ v : P.D, ((fdhCvG₁₃E P qH qS).keyedGame ρ (fdhOwEnc P 0 qH qH qS)).oracle
      (show TKey (fdhOwSig P 0 qH) (fdhCvG₁₃E P qH qS).init from
        (Function.update t (fdhOwSlot qH (i : Fin qH).val) v, ()))
      (confEraseVar fdhTabVar s) ⟨FdhCvOrc.OH, i, m⟩ = _ := fun v =>
    Pkg.keyedOracle_unblocked ρ _ _ _ _ _ hb hiE
  rw [Pkg.keyedOracle_unblocked ρ _ _ k s _ hbL hi]
  simp only [UCTransparent.KeyedGame.eraseStates, hR]
  have hsim := simAvg_find_sample ρ fdhTabVar 22 (Sum.inl FdhCvTy.D : (fdhOwSig P 0 qH).Ty) bs kb
    (fdhOwAt P 0 qH)
    [(0, (i : Fin qH).val)] (PMF.uniformFintype P.D)
    (fun v => show (fdhOwSig P 0 qH).Car (.inl .D) from v) (PMF.map_id _).symm hbs hkb
    (((DenSt.fixKey (fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).init k.toList s.st.1).mem.write
      (IdxEnv.vals [(0, (i : Fin qH).val)])
      ((List.map Prod.fst [(2, (Sum.inl .bitstring : (fdhOwSig P 0 qH).Ty))]).zip
        ((fdhOwEnc P 0 qH qH qS).arg FdhCvOrc.OH m))))
    (fun v => ((DenSt.fixKey (fdhCvG₁₃E P qH qS).init
      (TKey.toList (show TKey (fdhOwSig P 0 qH) (fdhCvG₁₃E P qH qS).init from
        (Function.update t (fdhOwSlot qH (i : Fin qH).val) v, ())))
      (confEraseVar fdhTabVar s :
        CvConf ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS))).st.1).mem.write
      (IdxEnv.vals [(0, (i : Fin qH).val)])
      ((List.map Prod.fst [(2, (Sum.inl .bitstring : (fdhOwSig P 0 qH).Ty))]).zip
        ((fdhOwEnc P 0 qH qH qS).arg FdhCvOrc.OH m))))
    [] (fun v => by
      refine Mem.AgreeOn.write ?_ _ _
      have h := Mem.agreeOn_erase_write fdhTabVar s.st.1.mem
        ⟨Sum.inr FdhOwTy.tab, Function.update t (fdhOwSlot qH (i : Fin qH).val) v⟩
      rw (occs := .pos [1]) [← fdhCvG₁₃T_fixKey_mem P qH qS k.toList s.st.1] at h
      exact h) (fun v => by
      erw [fdhOwAt_evalList P qH _ _ (Mem.arr_write_write fdhTabVar _ _ _ _
        (by simp [fdhOwEnc, PrimSig.extEnc, PrimSig.extV, fdhCvEnc, fdhTabVar])) _]
      simp)
  unfold SimAvg at hsim
  rw [PMF.map_comp]
  have hF : ∀ v : P.D, (Prod.map id (confEraseVar fdhTabVar (G' := fdhCvG₁₃E P qH qS))) ∘ (fun r =>
      (Pkg.ansOf ρ (fdhOwEnc P 0 qH qH qS) (fdhCvG₁₃E P qH qS) (confEraseVar fdhTabVar s)
        ⟨FdhCvOrc.OH, (i, m)⟩
        (DenSt.fixKey (fdhCvG₁₃E P qH qS).init
          (TKey.toList (show TKey (fdhOwSig P 0 qH) (fdhCvG₁₃E P qH qS).init from
            (Function.update t (fdhOwSlot qH (i : Fin qH).val) v, ())))
          (confEraseVar fdhTabVar s :
            CvConf ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS))).st.1)
          [(0, (i : Fin qH).val)]
          r).swap) =
      ((Prod.map id (confEraseVar fdhTabVar (G' := fdhCvG₁₃E P qH qS))) ∘ (fun r =>
      (Pkg.ansOf ρ (fdhOwEnc P 0 qH qH qS) (fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)) s
        ⟨FdhCvOrc.OH, (i, m)⟩
        (DenSt.fixKey (fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).init k.toList s.st.1)
        [(0, (i : Fin qH).val)]
          r).swap)) := by
    intro v
    funext r
    simp only [Function.comp_apply, Pkg.ansOf, CvGame.ans, CvGame.next, CvGame.out, Prod.swap,
      Prod.map, id, confEraseVar, DenSt.eraseVar, DenSt.after]
    unfold DenSt.fixKey
    cases s.st.1.started <;> simp only [Bool.false_eq_true, ↓reduceIte]
  conv_rhs => arg 2; ext v; erw [PMF.map_comp, hF v]
  have hπ : ((Prod.map id (confEraseVar fdhTabVar (G' := fdhCvG₁₃E P qH qS))) ∘ (fun r =>
      (Pkg.ansOf ρ (fdhOwEnc P 0 qH qH qS) (fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)) s
        ⟨FdhCvOrc.OH, (i, m)⟩
        (DenSt.fixKey (fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).init k.toList s.st.1)
        [(0, (i : Fin qH).val)]
          r).swap)) =
      (fun x => ((Prod.map id (confEraseVar fdhTabVar (G' := fdhCvG₁₃E P qH qS))) ∘ (fun r =>
      (Pkg.ansOf ρ (fdhOwEnc P 0 qH qH qS) (fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)) s
        ⟨FdhCvOrc.OH, (i, m)⟩
        (DenSt.fixKey (fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).init k.toList s.st.1)
        [(0, (i : Fin qH).val)]
          r).swap)) ((x.1, x.2), ())) ∘
        (fun r : (Out (fdhOwSig P 0 qH) × HSt (fdhOwSig P 0 qH)) × Unit =>
          (r.1.1, Mem.erase [fdhTabVar] r.1.2.1, r.1.2.2)) := by
    funext r
    simp only [Function.comp_apply, Pkg.ansOf, CvGame.ans, CvGame.next, CvGame.out, Prod.swap,
      Prod.map, id, confEraseVar, DenSt.eraseVar, DenSt.after, Mem.erase_erase]
    have he : Mem.erase ([fdhTabVar] ++ [fdhTabVar]) r.1.2.1 = Mem.erase [fdhTabVar] r.1.2.1 := by
      simp [Mem.erase]
    rw [he]
  generalize hG : ((Prod.map id (confEraseVar fdhTabVar (G' := fdhCvG₁₃E P qH qS))) ∘ (fun r =>
      (Pkg.ansOf ρ (fdhOwEnc P 0 qH qH qS) (fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)) s
        ⟨FdhCvOrc.OH, (i, m)⟩
        (DenSt.fixKey (fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).init k.toList s.st.1)
        [(0, (i : Fin qH).val)]
          r).swap)) = G at hπ ⊢
  generalize hF₀ : (fun x : Out (fdhOwSig P 0 qH) × HSt (fdhOwSig P 0 qH) =>
    G ((x.1, x.2), ())) = F at hπ
  subst hπ
  rw [← PMF.map_comp]
  refine (congrArg (PMF.map F) hsim).trans ?_
  rw [PMF.map_bind]
  congr 1
  funext v
  rw [PMF.map_comp]
  rfl


/-- **The declarations of game 13 and the table.** No body of the image of game 13 mentions the
table, the eager form changes only the body of `OH`, and no body of the eager form defines the
table. -/
theorem fdhCvG₁₃T_decls (qH qS : ℕ) :
    ∀ d ∈ (fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).decls, d.2.2.occurs fdhTabVar = false ∧
      (d.1 ≠ FdhCvOrc.OH → Body.drawToRead 22 (fdhOwAt P 0 qH) d.2.2 = d.2.2) ∧
      fdhTabVar ∉ (Body.drawToRead 22 (fdhOwAt P 0 qH) d.2.2).defs := by
  simp only [Pkg.decls, Pkg.mapSig, fdhCvG₁₃, OSet.mapSig, OSet.decls, List.map, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨⟨rfl, fun _ => rfl, by simp [Body.drawToRead, Body.mapSig, Body.defs, fdhTabVar]⟩,
    ⟨rfl, fun h => absurd rfl h, ?_⟩, ⟨rfl, fun _ => rfl, ?_⟩, ⟨rfl, fun _ => rfl, ?_⟩⟩ <;>
  simp [Body.drawToRead, Body.mapSig, Body.defs, Branches.defs, Branches.mapSig, fdhTabVar]

/-- The slot of the instance `i` of `OH` is used exactly when the instance has been called. -/
theorem fdhOhUsed_slot {qH qS : ℕ} {G : CvGame (fdhCvIface P qH qS)} (c : CvConf G)
    (i : Fin qH) : fdhOhUsed P c (fdhOwSlot qH i.val) = c.used FdhCvOrc.OH i := by
  have hi : (fdhOwSlot qH i.val).2.val = i.val := Nat.mod_eq_of_lt (by omega)
  simp only [fdhOhUsed, hi, i.isLt, dite_true]

/-- **The calls of game 13 other than a first call of a slot** run as the calls of the eager form at
every table (the fact `hsame` of `Pkg.indist_of_stateSlots`): a refused call is refused in both,
and an answered call of an oracle other than `OH` runs the same body, which does not read the
table. -/
theorem fdhCvG₁₃_same (qH qS : ℕ) (ρ : ParamVal)
    (k : TKey (fdhOwSig P 0 qH) (fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).init)
    (s : CvConf ((fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).game ρ (fdhOwEnc P 0 qH qH qS)))
    (a : CvCall (fdhCvIface P qH qS)) (t : OwIdx 1 (qH + 1) → P.D)
    (hsl : ∀ j, (if ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).blocked
        (confEraseVar fdhTabVar s) a then none else fdhOhSlot P qH qS a) = some j →
      fdhOhUsed P (confEraseVar fdhTabVar s :
        CvConf ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS))) j = true) :
    (((fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).keyedGame ρ (fdhOwEnc P 0 qH qH qS)).oracle k s a).map
        (Prod.map id (confEraseVar fdhTabVar)) =
      (((fdhCvG₁₃E P qH qS).keyedGame ρ (fdhOwEnc P 0 qH qH qS)).eraseStates
          (confEraseVar fdhTabVar)).oracle
          (show TKey (fdhOwSig P 0 qH) (fdhCvG₁₃E P qH qS).init from (t, ()))
          (confEraseVar fdhTabVar s) a := by
  have hbE := fdhCvG₁₃E_blocked P qH qS ρ s a
  simp only [UCTransparent.KeyedGame.eraseStates]
  cases hb : ((fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).game ρ (fdhOwEnc P 0 qH qH qS)).blocked s a with
  | true =>
    rw [hb] at hbE
    rw [Pkg.keyedOracle_blocked _ k s a hb]
    erw [Pkg.keyedOracle_blocked (fdhCvG₁₃E P qH qS) (t, ()) (confEraseVar fdhTabVar s) a hbE]
    simp only [PMF.pure_map]
    erw [PMF.pure_map]
    congr 1
    simp only [Prod.map, id]
    exact Prod.ext rfl (confEraseVar_idem fdhTabVar s).symm
  | false =>
    rw [hb] at hbE
    obtain ⟨o, i, m⟩ := a
    have hav : (((fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).inst? ρ s.st.1.avail o
        ((fdhOwEnc P 0 qH qH qS).idx o i))).isSome = true := by
      simp only [CvGame.blocked, Pkg.den, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not,
        Bool.not_false] at hb
      exact hb.1.2
    obtain ⟨⟨ι, xs, b⟩, hi⟩ := Option.isSome_iff_exists.1 hav
    have ho : o ≠ FdhCvOrc.OH := by
      rintro rfl
      have hu := hsl (fdhOwSlot qH (i : Fin qH).val)
        (by simp only [hbE, Bool.false_eq_true, ↓reduceIte, fdhOhSlot])
      have h2 : fdhOhUsed P (confEraseVar fdhTabVar s :
          CvConf ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)))
          (fdhOwSlot qH (i : Fin qH).val) =
          (confEraseVar fdhTabVar s : CvConf ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH
              qS))).used
            FdhCvOrc.OH i := fdhOhUsed_slot P _ i
      rw [h2] at hu
      simp only [CvGame.blocked, Bool.or_eq_false_iff] at hb
      exact absurd hu (by simpa [confEraseVar] using hb.1.1.2)
    obtain ⟨hocc, hdr, -⟩ := fdhCvG₁₃T_decls P qH qS _ (Pkg.inst?_mem_decls ρ _ hi)
    have hiE : (fdhCvG₁₃E P qH qS).inst? ρ (confEraseVar fdhTabVar s :
        CvConf ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS))).st.1.avail o
        ((fdhOwEnc P 0 qH qH qS).idx o i) = some (ι, xs, b) := by
      refine (fdhCvG₁₃E_inst? P qH qS ρ _ o _).trans ?_
      exact (congrArg (Option.map _) hi).trans (by rw [Option.map_some, hdr ho])
    refine Pkg.keyedOracle_map_confEraseVar fdhTabVar _ _ _ k _ s _ _ hb hbE hi hiE rfl rfl rfl rfl
        ?_
    refine sim_erase_of_agree (ρ := ρ) [fdhTabVar] ι b (by simpa using hocc)
      (Mem.AgreeOn.write ?_ _ _) rfl
    have h := Mem.agreeOn_erase_write fdhTabVar s.st.1.mem ⟨Sum.inr FdhOwTy.tab, t⟩
    rw (occs := .pos [1]) [← fdhCvG₁₃T_fixKey_mem P qH qS k.toList s.st.1] at h
    exact h

/-- At a state whose draws of the first activation have not run, fixing the table of the eager
form of game 13 writes it. -/
theorem fdhCvG₁₃E_fixKey_mem (qH qS : ℕ) (t : OwIdx 1 (qH + 1) → P.D) (st : DenSt (fdhOwSig P 0 qH))
    (h : st.started = false) :
    (st.fixKey (fdhCvG₁₃E P qH qS).init
      (TKey.toList (show TKey (fdhOwSig P 0 qH) (fdhCvG₁₃E P qH qS).init from (t, ())))).mem =
      st.mem.write [] [(fdhTabVar, ⟨Sum.inr FdhOwTy.tab, t⟩)] := by
  simp only [DenSt.fixKey, h, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- **The calls of the eager form of game 13 read the table only at the slot of the call** (the
fact `hframe` of `Pkg.indist_of_stateSlots`): from a configuration with the table erased, two
tables that agree at the slot of the call, when it is unused, give the same call. -/
theorem fdhCvG₁₃E_frame (qH qS : ℕ) (ρ : ParamVal)
    (s : CvConf ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)))
    (a : CvCall (fdhCvIface P qH qS)) (t t' : OwIdx 1 (qH + 1) → P.D)
    (hs : confEraseVar fdhTabVar (G' := fdhCvG₁₃E P qH qS) s = s) (hw : AvailMap.Wf s.st.1.avail)
    (ht : ∀ j, (if ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).blocked s a then none
        else fdhOhSlot P qH qS a) = some j → fdhOhUsed P s j = false → t j = t' j) :
    (((fdhCvG₁₃E P qH qS).keyedGame ρ (fdhOwEnc P 0 qH qH qS)).eraseStates
        (confEraseVar fdhTabVar)).oracle
        (show TKey (fdhOwSig P 0 qH) (fdhCvG₁₃E P qH qS).init from (t, ())) s a =
      (((fdhCvG₁₃E P qH qS).keyedGame ρ (fdhOwEnc P 0 qH qH qS)).eraseStates
        (confEraseVar fdhTabVar)).oracle
        (show TKey (fdhOwSig P 0 qH) (fdhCvG₁₃E P qH qS).init from (t', ())) s a := by
  have hst : s.st.1.started = false := (congrArg (fun c => c.st.1.started) hs).symm
  simp only [UCTransparent.KeyedGame.eraseStates]
  cases hb : ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).blocked s a with
  | true =>
    erw [Pkg.keyedOracle_blocked _ _ s a hb, Pkg.keyedOracle_blocked _ _ s a hb]
  | false =>
    obtain ⟨o, i, m⟩ := a
    have hbL : ((fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).game ρ (fdhOwEnc P 0 qH qH qS)).blocked
        (confEraseVar fdhTabVar s) ⟨o, i, m⟩ = false := by
      rw [← fdhCvG₁₃E_blocked P qH qS ρ, confEraseVar_idem, hs, hb]
    have hav : (((fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).inst? ρ s.st.1.avail o
        ((fdhOwEnc P 0 qH qH qS).idx o i))).isSome = true := by
      simp only [CvGame.blocked, Pkg.den, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not,
        Bool.not_false] at hbL
      exact hbL.1.2
    obtain ⟨⟨ι, xs, b⟩, hi⟩ := Option.isSome_iff_exists.1 hav
    obtain ⟨hocc, hdr, -⟩ := fdhCvG₁₃T_decls P qH qS _ (Pkg.inst?_mem_decls ρ _ hi)
    have hiE : (fdhCvG₁₃E P qH qS).inst? ρ s.st.1.avail o ((fdhOwEnc P 0 qH qH qS).idx o i) =
        some (ι, xs, Body.drawToRead 22 (fdhOwAt P 0 qH) b) := by
      refine (fdhCvG₁₃E_inst? P qH qS ρ _ o _).trans ?_
      exact (congrArg (Option.map _) hi).trans (by rw [Option.map_some])
    refine Pkg.keyedOracle_map_confEraseVar fdhTabVar _ _ _ _ _ s s _ hb hb hiE hiE rfl rfl rfl rfl
        ?_
    rw [fdhCvG₁₃E_fixKey_mem P qH qS t _ hst, fdhCvG₁₃E_fixKey_mem P qH qS t' _ hst]
    by_cases ho : o = FdhCvOrc.OH
    · subst ho
      obtain ⟨rfl, rfl, bs, kb, rfl, hbs, hkb⟩ := fdhCvG₁₃T_inst_OH P qH qS ρ hw _ hi
      have hu : fdhOhUsed P s (fdhOwSlot qH (i : Fin qH).val) = false := by
        refine (fdhOhUsed_slot P s i).trans ?_
        simp only [CvGame.blocked, Bool.or_eq_false_iff] at hb
        exact hb.1.1.2
      have htj := ht _ (by simp only [hb, Bool.false_eq_true, ↓reduceIte, fdhOhSlot]) hu
      rw [show Body.drawToRead 22 (fdhOwAt P 0 qH)
          (Body.find bs (.sample 22 (.inl .D) kb)) =
          Body.find bs (.assign 22 (fdhOwAt P 0 qH) kb) from rfl]
      refine Body.sim_find_assign_erase ρ fdhTabVar 22 bs kb _ _ hbs hkb _ _ []
        (Mem.AgreeOn.write (Mem.agreeOn_write_write fdhTabVar _ _ _) _ _) ?_
      have hx : fdhTabVar ∉ ((List.map Prod.fst
          [(2, (Sum.inl .bitstring : (fdhOwSig P 0 qH).Ty))]).zip
          ((fdhOwEnc P 0 qH qH qS).arg FdhCvOrc.OH m)).map Prod.fst := by
        simp [fdhOwEnc, PrimSig.extEnc, PrimSig.extV, fdhCvEnc, fdhTabVar]
      erw [fdhOwAt_evalList P qH _ _ (Mem.arr_write_write fdhTabVar _ _ _ _ hx),
        fdhOwAt_evalList P qH _ _ (Mem.arr_write_write fdhTabVar _ _ _ _ hx), htj]
    · rw [hdr ho]
      exact sim_erase_of_agree (ρ := ρ) [fdhTabVar] ι b (by simpa using hocc)
        (Mem.AgreeOn.write (Mem.agreeOn_write_write fdhTabVar _ _ _) _ _) rfl

/-- The used slots after an answered call: the slot of the call is marked. -/
theorem fdhOhUsed_next {qH qS : ℕ} {G : CvGame (fdhCvIface P qH qS)} (c : CvConf G)
    (a : CvCall (fdhCvIface P qH qS)) (r : G.State × CvRet ((fdhCvIface P qH qS).Res a.1) ×
      List (fdhCvIface P qH qS).Ev) (j : OwIdx 1 (qH + 1)) :
    fdhOhUsed P (G.ans c a r).1 j = (fdhOhUsed P c j || decide (fdhOhSlot P qH qS a = some j)) := by
  obtain ⟨o, i, m⟩ := a
  obtain ⟨j₁, jv, hj⟩ := j
  simp only [CvGame.ans, CvGame.next, fdhOhUsed]
  cases o with
  | OH =>
    have hs : ∀ i' : Fin qH, (fdhOwSlot qH i'.val = (j₁, ⟨jv, hj⟩)) ↔ i'.val = jv := fun i' =>
      fdhOwSlot_eq_iff _ i'.isLt _
    by_cases hjq : jv < qH
    · simp only [hjq, dite_true, fdhOhSlot, Option.some.injEq]
      by_cases hij : (i : Fin qH).val = jv
      · have hi : (⟨jv, hjq⟩ : Fin qH) = i := Fin.ext hij.symm
        erw [hi, Function.update_self]
        rw [@Function.update_self _ _ ((fdhCvIface P qH qS).decIdx FdhCvOrc.OH)]
        simp [(hs _).2 hij]
      · have hne : (⟨jv, hjq⟩ : Fin qH) ≠ i := fun h => hij (by rw [← h])
        erw [Function.update_self, Function.update_of_ne hne]
        have hns : ¬ fdhOwSlot qH (i : Fin qH).val = (j₁, ⟨jv, hj⟩) := fun h => hij ((hs _).1 h)
        simp [hns]
    · simp only [hjq, dite_false, fdhOhSlot, Option.some.injEq, Bool.false_or]
      symm
      simp only [decide_eq_false_iff_not]
      intro h
      exact hjq (((hs _).1 h) ▸ (i : Fin qH).isLt)
  | Ogen | OS | OT =>
    simp [fdhOhSlot, Function.update]

/-- No argument variable of a declaration of game 13 is the table. -/
theorem fdhCvG₁₃T_decls_args (qH qS : ℕ) :
    ∀ d ∈ (fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).decls, fdhTabVar ∉ d.2.1.map Prod.fst := by
  simp only [Pkg.decls, Pkg.mapSig, fdhCvG₁₃, OSet.mapSig, OSet.decls, List.map, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [mapTyPair, fdhTabVar]

/-- **The memory of a call of the eager form of game 13 holds the table of the key**, and agrees
outside the table with the memory of the call from the configuration with the table erased, when
the table of the key is in the memory once the first activation has run. -/
theorem fdhCvG₁₃E_fixKey_tab (qH qS : ℕ) (t : OwIdx 1 (qH + 1) → P.D) (st : DenSt (fdhOwSig P 0 qH))
    (hk : st.started = true → st.mem.arr fdhTabVar [] = some ⟨Sum.inr FdhOwTy.tab, t⟩) :
    (st.fixKey (fdhCvG₁₃E P qH qS).init
      (TKey.toList (show TKey (fdhOwSig P 0 qH) (fdhCvG₁₃E P qH qS).init from (t, ())))).mem.arr
        fdhTabVar [] = some ⟨Sum.inr FdhOwTy.tab, t⟩ ∧
    Mem.AgreeOn (fun y => y ∉ [fdhTabVar])
      ((st.mem.erase [fdhTabVar]).write [] [(fdhTabVar, ⟨Sum.inr FdhOwTy.tab, t⟩)])
      (st.fixKey (fdhCvG₁₃E P qH qS).init
        (TKey.toList (show TKey (fdhOwSig P 0 qH) (fdhCvG₁₃E P qH qS).init from (t, ())))).mem := by
  cases h : st.started with
  | true =>
    have hf : st.fixKey (fdhCvG₁₃E P qH qS).init
        (TKey.toList (show TKey (fdhOwSig P 0 qH) (fdhCvG₁₃E P qH qS).init from (t, ()))) = st := by
      simp [DenSt.fixKey, h]
    rw [hf]
    have ha := Mem.agreeOn_erase_write fdhTabVar st.mem ⟨Sum.inr FdhOwTy.tab, t⟩
    exact ⟨hk h, fun y hy => (ha.1 y hy).symm, ha.2.1.symm, ha.2.2.symm⟩
  | false =>
    rw [fdhCvG₁₃E_fixKey_mem P qH qS t st h]
    refine ⟨Mem.arr_write_write fdhTabVar _ _ [] [] (by simp), fun y hy => ?_, rfl, rfl⟩
    have hy' : y ≠ fdhTabVar := by simpa using hy
    rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using hy'),
      Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using hy')]
    simp [Mem.erase, hy']

/-- Erasing the table keeps the refusals of the eager form of game 13. -/
theorem fdhCvG₁₃E_blocked_erase (qH qS : ℕ) (ρ : ParamVal)
    (c : CvConf ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)))
    (a : CvCall (fdhCvIface P qH qS)) :
    ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).blocked
        (confEraseVar fdhTabVar (G' := fdhCvG₁₃E P qH qS) c) a =
      ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).blocked c a := by
  simp only [CvGame.blocked, confEraseVar]
  congr 2
  simp only [Pkg.den, DenSt.eraseVar]
  rw [fdhCvG₁₃E_guardOk P qH qS ρ _ c.st.1.mem, fdhCvG₁₃E_guardOk P qH qS ρ c.st.1.mem c.st.1.mem]

/-- **The calls of the eager form of game 13 do not read the erased part of a configuration**
(the fact `herase` of `Pkg.indist_of_stateSlots`): when the table of the key is in the memory
once the first activation has run, a call from a configuration and from the configuration with
the table erased have the same successors with the table erased. -/
theorem fdhCvG₁₃E_erase (qH qS : ℕ) (ρ : ParamVal) (t : OwIdx 1 (qH + 1) → P.D)
    (s : CvConf ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)))
    (a : CvCall (fdhCvIface P qH qS)) (hw : AvailMap.Wf s.st.1.avail)
    (hk : s.st.1.started = true → s.st.1.mem.arr fdhTabVar [] = some ⟨Sum.inr FdhOwTy.tab, t⟩) :
    (((fdhCvG₁₃E P qH qS).keyedGame ρ (fdhOwEnc P 0 qH qH qS)).oracle
        (show TKey (fdhOwSig P 0 qH) (fdhCvG₁₃E P qH qS).init from (t, ()))
        (confEraseVar fdhTabVar (G' := fdhCvG₁₃E P qH qS) s) a).map
        (Prod.map id (confEraseVar fdhTabVar (G' := fdhCvG₁₃E P qH qS))) =
      (((fdhCvG₁₃E P qH qS).keyedGame ρ (fdhOwEnc P 0 qH qH qS)).oracle
        (show TKey (fdhOwSig P 0 qH) (fdhCvG₁₃E P qH qS).init from (t, ())) s a).map
        (Prod.map id (confEraseVar fdhTabVar (G' := fdhCvG₁₃E P qH qS))) := by
  have hbE := fdhCvG₁₃E_blocked_erase P qH qS ρ s a
  cases hb : ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).blocked s a with
  | true =>
    rw [hb] at hbE
    erw [Pkg.keyedOracle_blocked _ _ _ a hbE, Pkg.keyedOracle_blocked _ _ s a hb]
    simp only [PMF.pure_map, Prod.map, id]
    rw [confEraseVar_idem]
  | false =>
    rw [hb] at hbE
    obtain ⟨o, i, m⟩ := a
    have hbL : ((fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).game ρ (fdhOwEnc P 0 qH qH qS)).blocked
        (confEraseVar fdhTabVar s) ⟨o, i, m⟩ = false := by
      rw [← fdhCvG₁₃E_blocked P qH qS ρ, confEraseVar_idem, hbE]
    have hav : (((fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).inst? ρ s.st.1.avail o
        ((fdhOwEnc P 0 qH qH qS).idx o i))).isSome = true := by
      simp only [CvGame.blocked, Pkg.den, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not,
        Bool.not_false] at hbL
      exact hbL.1.2
    obtain ⟨⟨ι, xs, b⟩, hi⟩ := Option.isSome_iff_exists.1 hav
    obtain ⟨hocc, hdr, -⟩ := fdhCvG₁₃T_decls P qH qS _ (Pkg.inst?_mem_decls ρ _ hi)
    have hiE : (fdhCvG₁₃E P qH qS).inst? ρ s.st.1.avail o ((fdhOwEnc P 0 qH qH qS).idx o i) =
        some (ι, xs, Body.drawToRead 22 (fdhOwAt P 0 qH) b) := by
      refine (fdhCvG₁₃E_inst? P qH qS ρ _ o _).trans ?_
      exact (congrArg (Option.map _) hi).trans (by rw [Option.map_some])
    refine Pkg.keyedOracle_map_confEraseVar fdhTabVar _ _ _ _ _ _ s _ hbE hb hiE hiE rfl rfl rfl
        rfl ?_
    obtain ⟨h30, hag⟩ := fdhCvG₁₃E_fixKey_tab P qH qS t s.st.1 hk
    rw [show (confEraseVar fdhTabVar (G' := fdhCvG₁₃E P qH qS) s).st.1 = DenSt.eraseVar fdhTabVar
        s.st.1 from rfl,
      fdhCvG₁₃E_fixKey_mem P qH qS t _ rfl]
    simp only [DenSt.eraseVar]
    by_cases ho : o = FdhCvOrc.OH
    · subst ho
      obtain ⟨rfl, rfl, bs, kb, rfl, hbs, hkb⟩ := fdhCvG₁₃T_inst_OH P qH qS ρ hw _ hi
      rw [show Body.drawToRead 22 (fdhOwAt P 0 qH)
          (Body.find bs (.sample 22 (.inl .D) kb)) =
          Body.find bs (.assign 22 (fdhOwAt P 0 qH) kb) from rfl]
      refine Body.sim_find_assign_erase ρ fdhTabVar 22 bs kb _ _ hbs hkb _ _ []
        (Mem.AgreeOn.write hag _ _) ?_
      have hx : fdhTabVar ∉ ((List.map Prod.fst
          [(2, (Sum.inl .bitstring : (fdhOwSig P 0 qH).Ty))]).zip
          ((fdhOwEnc P 0 qH qH qS).arg FdhCvOrc.OH m)).map Prod.fst := by
        simp [fdhOwEnc, PrimSig.extEnc, PrimSig.extV, fdhCvEnc, fdhTabVar]
      exact (fdhOwAt_evalList P qH _ _
        ((congrFun (Mem.write_arr_eq_of_not_mem _ _ _ _ hx) []).trans h30) _).trans
          (fdhOwAt_evalList P qH _ _ (Mem.arr_write_write fdhTabVar _ _ _ _ hx) _).symm
    · rw [hdr ho]
      exact sim_erase_of_agree (ρ := ρ) [fdhTabVar] ι b (by simpa using hocc)
        (Mem.AgreeOn.write hag _ _) rfl

/-- **The calls of the eager form of game 13 keep the table of the key** and the availability
discipline: the invariant of `fdhCvG₁₃E_erase`. -/
theorem fdhCvG₁₃E_presR (qH qS : ℕ) (ρ : ParamVal) (t : OwIdx 1 (qH + 1) → P.D)
    (s : CvConf ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)))
    (a : CvCall (fdhCvIface P qH qS)) (hw : AvailMap.Wf s.st.1.avail)
    (hk : s.st.1.started = true → s.st.1.mem.arr fdhTabVar [] = some ⟨Sum.inr FdhOwTy.tab, t⟩)
    (z : CvOut (fdhCvIface P qH qS) × CvConf ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)))
    (hz : z ∈ (((fdhCvG₁₃E P qH qS).keyedGame ρ (fdhOwEnc P 0 qH qH qS)).oracle
      (show TKey (fdhOwSig P 0 qH) (fdhCvG₁₃E P qH qS).init from (t, ())) s a).support) :
    AvailMap.Wf z.2.st.1.avail ∧
      (z.2.st.1.started = true →
        z.2.st.1.mem.arr fdhTabVar [] = some ⟨Sum.inr FdhOwTy.tab, t⟩) := by
  refine ⟨Pkg.keyedOracle_wf _ _ s a hw z hz, ?_⟩
  rcases Pkg.keyedOracle_support _ _ s a z hz with ⟨-, rfl⟩ | ⟨-, ι, xs, b, r, hi, hr, rfl⟩
  · exact hk
  · intro _
    rw [fdhCvG₁₃E_inst?, Option.map_eq_some_iff] at hi
    obtain ⟨⟨ι₀, xs₀, b₀⟩, hi₀, he⟩ := hi
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have hd := Pkg.inst?_mem_decls ρ _ hi₀
    obtain ⟨-, -, hdefs⟩ := fdhCvG₁₃T_decls P qH qS _ hd
    have hargs := fdhCvG₁₃T_decls_args P qH qS _ hd
    have hret := OracleAdv.returns_of_mem_support_run (noOracle Unit) _ () r hr
    have h := Body.run_arr_eq ρ _ _ _ hret fdhTabVar [] (Or.inl hdefs)
    simp only [Pkg.ansOf, CvGame.ans, CvGame.next, Prod.swap, DenSt.after]
    rw [h]
    simp only
    rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (fun hx => hargs (by
      obtain ⟨p, hp, hpx⟩ := List.mem_map.1 hx
      exact hpx ▸ (List.of_mem_zip hp).1))]
    exact (fdhCvG₁₃E_fixKey_tab P qH qS t s.st.1 hk).1

/-- **Game 13 and its eager form realize one another with bound `0`**, in the extended signature:
`Pkg.indist_of_stateSlots` at the image of game 13 and `fdhCvG₁₃E`, with the table of
`OwIdx 1 (qH + 1) → D` drawn in the first activation, the states of the eager form compared
with the table erased (`confEraseVar`), the slot of an answered call of `OH` at the index `i`
the slot of `i`, used once the instance `i` has been called. -/
theorem fdhCvG₁₃T_indist_G₁₃E (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).game ρ (fdhOwEnc P 0 qH qH qS)).sys
        ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).sys (fun _ _ => 0) ∧
      Indist ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).sys
        ((fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS)).game ρ (fdhOwEnc P 0 qH qH qS)).sys (fun _ _ => 0)
            := by
  refine Pkg.indist_of_stateSlots ρ (fdhOwEnc P 0 qH qH qS) (fdhOwGame P 0 qH (fdhCvG₁₃ P qH qS))
    (fdhCvG₁₃E P qH qS) (ι := OwIdx 1 (qH + 1)) (X := P.D)
    (fun _ t => (show TKey (fdhOwSig P 0 qH) (fdhCvG₁₃E P qH qS).init from (t, ())))
    (fdhCvG₁₃E_keyDist P qH qS) (confEraseVar fdhTabVar)
    (fun k c => AvailMap.Wf c.st.1.avail ∧
      (c.st.1.started = true → c.st.1.mem.arr fdhTabVar [] = some ⟨Sum.inr FdhOwTy.tab, k.1⟩))
    ?_ ?_ ?_
    (fun c a => if ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).blocked c a then none
      else fdhOhSlot P qH qS a)
    (fun c j => fdhOhUsed P c j)
    (fun _ c => confEraseVar fdhTabVar (G' := fdhCvG₁₃E P qH qS) c = c ∧ AvailMap.Wf c.st.1.avail)
    (none, []) ?_ ?_ ?_ ?_ ?_
    (fun _ c => confEraseVar fdhTabVar c) (fun _ c => AvailMap.Wf c.st.1.avail) ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun _ => ⟨AvailMap.wf_initSt _, fun h => absurd h Bool.false_ne_true⟩
  · rintro ⟨t, ⟨⟩⟩ s a hs z hz
    exact fdhCvG₁₃E_presR P qH qS ρ t s a hs.1 hs.2 z hz
  · rintro ⟨t, ⟨⟩⟩ s a hs
    exact fdhCvG₁₃E_erase P qH qS ρ t s a hs.1 hs.2
  · exact fun _ => ⟨confEraseVar_idem fdhTabVar _, AvailMap.wf_initSt (fdhCvG₁₃E P qH qS)⟩
  · intro _ t s a hs z hz
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    exact ⟨confEraseVar_idem fdhTabVar _, Pkg.keyedOracle_wf _ _ s a hs.2 y hy⟩
  · exact fun _ s a t t' hs ht => fdhCvG₁₃E_frame P qH qS ρ s a t t' hs.1 hs.2 ht
  · intro _ t s a hs z hz j
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
    change fdhOhUsed P y.2 j = _
    rcases Pkg.keyedOracle_support _ _ s a y hy with ⟨hb, rfl⟩ |
      ⟨hb, ι, xs, b, r, -, -, rfl⟩
    · simp [hb]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Pkg.ansOf, Prod.swap]
      exact fdhOhUsed_next P s a _ j
  · intro j
    simp only [fdhOhUsed, confEraseVar]
    split <;> rfl
  · exact fun _ => AvailMap.wf_initSt _
  · exact fun k s a hs z hz => Pkg.keyedOracle_wf _ k s a hs z hz
  · exact fun _ s hs => ⟨confEraseVar_idem fdhTabVar s, hs⟩
  · exact fun _ => rfl
  · intro k s a j t hs hsl _
    cases hb : ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).blocked (confEraseVar fdhTabVar
        s) a with
    | true => simp [hb] at hsl
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hsl
      exact fdhCvG₁₃_lazy P qH qS ρ k s a j t hs hb hsl
  · exact fun k s a t _ hsl => fdhCvG₁₃_same P qH qS ρ k s a t hsl

/-- **Game 13 of the trace and its eager form realize one another with bound `0`**: game 13 in the
signature of `fdh.ocv` and its image in the extended signature realize one another
(`fdhOwGame_indist`), and so do the image and the eager form (`fdhCvG₁₃T_indist_G₁₃E`). -/
theorem fdhCvG₁₃_indist_G₁₃E (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₁₃ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
        ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).sys (fun _ _ => 0) ∧
      Indist ((fdhCvG₁₃E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).sys
        ((fdhCvG₁₃ P qH qS).game ρ (fdhCvEnc P qH qS)).sys (fun _ _ => 0) := by
  obtain ⟨h₁, h₂⟩ := fdhOwGame_indist P 0 qH qH qS ρ (fdhCvG₁₃ P qH qS) (fdhCvG₁₃_noAppPat P qH
      qS)
  obtain ⟨h₃, h₄⟩ := fdhCvG₁₃T_indist_G₁₃E P qH qS ρ
  exact ⟨by simpa using h₂.trans h₃, by simpa using h₄.trans h₁⟩


end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH
