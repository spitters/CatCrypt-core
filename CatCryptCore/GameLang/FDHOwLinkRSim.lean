/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.FDHOwLinkR
public import CatCryptCore.GameLang.FDHRomSim
public import CatCryptCore.GameLang.Pass.DropBranch
public import CatCryptCore.GameLang.Pass.SimplifyElse

/-!
# FDH: the eager form of game 14 against the right plug of `ow(f)`

The right plug of `ow(f)` is the eager form of game 14 with its bodies mapped by `fdhOwLinkRT`,
the draws of `ow` in its first activation and the cell `0` of the opened set (`fdhCvG₁₃R_eq`,
`GameLang/FDHOwLinkR.lean`). The two games realize one another with bound `0` through
`Pkg.indist_mapBody_withInitCells` (`GameLang/InitMap.lean`) with the memory map `fdhOwLinkRF`:
the memory map of the left link (`fdhOwLinkF`), the cell `0` set to the slots `16[j]` that the
signing oracle opened, the answer of the test oracle (`26`) set to the conjunction of the success
of the `find` over `27` and the comparison, and the arrays `23`, `25`, `27` of the eager form,
which the right plug does not have, erased.

The `find` of the eager form over the openings `24[27]` with `16[27] = 20` succeeds exactly when the
slot of `20` is in the opened set: the indices in `16` and `20` are below `qH`, where the slots of
the table are the indices themselves (`fdhOwLinkRInv`).

## Main results

* `fdhOwOpened`, `fdhOwLinkRF`, `fdhOwLinkRInv` — the opened set, the memory map and the invariant
  of the simulation.
* `fdhOwLinkR_sim_Ogen`, `fdhOwLinkR_sim_OH`, `fdhOwLinkR_sim_OS`, `fdhOwLinkR_sim_OT`,
  `fdhOwLinkR_step`, `fdhOwLinkR_keep` — the calls simulate one another and keep the invariant.
* `fdhCvG₁₄E_indist_G₁₃RE`, `fdhCvG₁₄E_indist_G₁₃R`, `fdhCvG₁₃R_indist_G₁₄E` — the eager
  form of game 14 and the right plug of `ow(f)` realize one another with bound `0`: the link
  `h₁₃R` of `fdhCv_forge_of_openLinks`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.CryptoVerifLogic.Deep CatCrypt.GameLang.Lib CatCrypt.Crypto.UCTransparent

variable (P : FdhCvPrims)

section Inst

variable (qH : ℕ)

/-- **The instance of the hash oracle in the eager form of game 14**, under the availability
discipline. -/
theorem fdhCvG₁₄E_inst_OH (qS : ℕ) (ρ : ParamVal) {av : AvailMap} (hav : AvailMap.Wf av)
    (i : ℕ) {r : IdxEnv × List (Var × (fdhOwSig P 0 qH).Ty) ×
      Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH))}
    (h : (fdhCvG₁₄E P qH qS).inst? ρ av FdhCvOrc.OH [i] = some r) :
    r = ([(0, i)], [(2, .inl .bitstring)], fdhOwOH14E P qH) := by
  rw [fdhCvG₁₄E_eq] at h
  obtain ⟨sp, pre, ι, Q, ι₂, hι, hQ, hQi, h1, h2⟩ := Pkg.inst?_ext ρ _ _ _ h
  rcases sp with _ | n
  · simp [Pkg.oset?] at hQ
    subst hQ
    simp [OSet.inst?] at hQi
  · have hn : n = 1 := by
      by_contra hn
      simp [Pkg.oset?] at hQ
      exact hn hQ.1.symm
    subst hn
    simp [Pkg.oset?] at hQ
    subst hQ
    rcases pre with _ | ⟨i', _ | ⟨_, _⟩⟩
    · have hι0 : ι = [] := by
        have := hav _ _ _ hι
        simpa [IdxEnv.vals] using this
      subst hι0
      simp only [List.length_nil, List.drop_zero] at hQi
      simp [OSet.inst?] at hQi
      obtain ⟨_, _, rfl⟩ := hQi
      rfl
    · simp [OSet.inst?] at hQi
    · simp at h2

/-- **The instance of the signing oracle in the eager form of game 14**, under the availability
discipline: its index is below the bound of its replication. -/
theorem fdhCvG₁₄E_inst_OS (qS : ℕ) (ρ : ParamVal) {av : AvailMap} (hav : AvailMap.Wf av)
    (i : ℕ) {r : IdxEnv × List (Var × (fdhOwSig P 0 qH).Ty) ×
      Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH))}
    (h : (fdhCvG₁₄E P qH qS).inst? ρ av FdhCvOrc.OS [i] = some r) :
    r = ([(1, i)], [(3, .inl .bitstring)], fdhOwOS14E P qH) ∧ i < ρ 1 := by
  rw [fdhCvG₁₄E_eq] at h
  obtain ⟨sp, pre, ι, Q, ι₂, hι, hQ, hQi, h1, h2⟩ := Pkg.inst?_ext ρ _ _ _ h
  rcases sp with _ | n
  · simp [Pkg.oset?] at hQ
    subst hQ
    simp [OSet.inst?] at hQi
  · have hn : n = 1 := by
      by_contra hn
      simp [Pkg.oset?] at hQ
      exact hn hQ.1.symm
    subst hn
    simp [Pkg.oset?] at hQ
    subst hQ
    rcases pre with _ | ⟨i', _ | ⟨_, _⟩⟩
    · have hι0 : ι = [] := by
        have := hav _ _ _ hι
        simpa [IdxEnv.vals] using this
      subst hι0
      simp only [List.length_nil, List.drop_zero] at hQi
      simp [OSet.inst?] at hQi
      obtain ⟨hlt, _, rfl⟩ := hQi
      exact ⟨rfl, hlt⟩
    · simp [OSet.inst?] at hQi
    · simp at h2

/-- **The instance of the test oracle in the eager form of game 14**, under the availability
discipline. -/
theorem fdhCvG₁₄E_inst_OT (qS : ℕ) (ρ : ParamVal) {av : AvailMap} (hav : AvailMap.Wf av)
    {r : IdxEnv × List (Var × (fdhOwSig P 0 qH).Ty) ×
      Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH))}
    (h : (fdhCvG₁₄E P qH qS).inst? ρ av FdhCvOrc.OT [] = some r) :
    r = ([], [(5, .inl .bitstring), (6, .inl .D)], fdhOwOT14E P qH) := by
  rw [fdhCvG₁₄E_eq] at h
  obtain ⟨sp, pre, ι, Q, ι₂, hι, hQ, hQi, h1, h2⟩ := Pkg.inst?_ext ρ _ _ _ h
  have hpre : pre = [] := by
    rcases pre with _ | ⟨_, _⟩
    · rfl
    · simp at h2
  subst hpre
  have hι0 : ι = [] := by
    have := hav _ _ _ hι
    simpa [IdxEnv.vals] using this
  subst hι0
  rcases sp with _ | n
  · simp [Pkg.oset?] at hQ
    subst hQ
    simp [OSet.inst?] at hQi
  · have hn : n = 1 := by
      by_contra hn
      simp [Pkg.oset?] at hQ
      exact hn hQ.1.symm
    subst hn
    simp [Pkg.oset?] at hQ
    subst hQ
    simp [OSet.inst?] at hQi
    obtain ⟨_, _, rfl⟩ := hQi
    rfl

/-- **The instance of the initial oracle in the eager form of game 14**, under the availability
discipline. -/
theorem fdhCvG₁₄E_inst_Ogen (qS : ℕ) (ρ : ParamVal) {av : AvailMap} (hav : AvailMap.Wf av)
    {r : IdxEnv × List (Var × (fdhOwSig P 0 qH).Ty) ×
      Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH))}
    (h : (fdhCvG₁₄E P qH qS).inst? ρ av FdhCvOrc.Ogen [] = some r) :
    r = ([], [], fdhOwOgen14E P qH) := by
  rw [fdhCvG₁₄E_eq] at h
  obtain ⟨sp, pre, ι, Q, ι₂, hι, hQ, hQi, h1, h2⟩ := Pkg.inst?_ext ρ _ _ _ h
  have hpre : pre = [] := by
    rcases pre with _ | ⟨_, _⟩
    · rfl
    · simp at h2
  subst hpre
  have hι0 : ι = [] := by
    have := hav _ _ _ hι
    simpa [IdxEnv.vals] using this
  subst hι0
  rcases sp with _ | n
  · simp [Pkg.oset?] at hQ
    subst hQ
    simp [OSet.inst?] at hQi
    obtain ⟨_, _, rfl⟩ := hQi
    rfl
  · have hn : n = 1 := by
      by_contra hn
      simp [Pkg.oset?] at hQ
      exact hn hQ.1.symm
    subst hn
    simp [Pkg.oset?] at hQ
    subst hQ
    simp [OSet.inst?] at hQi

/-- Before the first activation of the eager form of game 14 only the initial oracle has an
instance. -/
theorem fdhCvG₁₄E_inst_init (qS : ℕ) (ρ : ParamVal) (o : FdhCvOrc) (ĩ : List ℕ)
    (ho : o ≠ FdhCvOrc.Ogen) :
    (fdhCvG₁₄E P qH qS).inst? ρ (fdhCvG₁₄E P qH qS).initSt.avail o ĩ = none := by
  cases h : (fdhCvG₁₄E P qH qS).inst? ρ (fdhCvG₁₄E P qH qS).initSt.avail o ĩ with
  | none => rfl
  | some r =>
    exfalso
    rw [fdhCvG₁₄E_eq] at h
    obtain ⟨sp, pre, ι, Q, ι₂, hι, hQ, hQi, h1, h2⟩ := Pkg.inst?_ext ρ _ _ _ h
    simp only [Pkg.initSt] at hι
    split_ifs at hι with hc
    obtain ⟨rfl, rfl⟩ := hc
    cases hι
    simp [Pkg.oset?] at hQ
    subst hQ
    cases o <;> simp_all [OSet.inst?]

end Inst

section Map

variable (qH : ℕ)

open Classical in
/-- **The opened set of a memory of the eager form of game 14**: the slots of the indices `16[j]`
that the signing oracle opened. -/
noncomputable def fdhOwOpened (m : Mem (fdhOwSig P 0 qH)) : OwIdx 1 (qH + 1) → Bool :=
  fun s => decide (∃ j k, m.arr 16 [j] = some ((fdhOwSig P 0 qH).idxVal k) ∧ fdhOwSlot qH k = s)

/-- The opened set reads only the array `16`. -/
theorem fdhOwOpened_congr {m m' : Mem (fdhOwSig P 0 qH)} (h : m'.arr 16 = m.arr 16) :
    fdhOwOpened P qH m' = fdhOwOpened P qH m := by
  unfold fdhOwOpened
  rw [h]

/-- The answer of the test oracle of the right plug at a memory of the eager form of game 14: the
conjunction of the success of the `find` over `27` and the comparison `fdhOwOeqE`. -/
noncomputable def fdhOwAns (m : Mem (fdhOwSig P 0 qH)) : Val (fdhOwSig P 0 qH) :=
  (fdhOwSig P 0 qH).interp (Sum.inr FdhOwFn.and)
    [(fdhOwSig P 0 qH).boolVal (m.arr 27 []).isSome, (fdhOwOeqE P qH).eval (m.env [])]

/-- **The memory of the right plug at a memory of the eager form of game 14.** The memory of the
left link (`fdhOwLinkF`) with the cell `0` of the opened set, the answer `26` of the test oracle
where it compared (`fdhOwAns`), and the arrays `23`, `25`, `27` erased. -/
noncomputable def fdhOwLinkRF (m : Mem (fdhOwSig P 0 qH)) : Mem (fdhOwSig P 0 qH) where
  arr x ĩ :=
    if x = 23 ∨ x = 25 ∨ x = 27 then none
    else if x = 26 then
      if ĩ = [] ∧ (m.arr 20 []).isSome then some (fdhOwAns P qH m) else none
    else (fdhOwLinkF P qH m).arr x ĩ
  cell := Function.update m.cell 0 ⟨Sum.inr FdhOwTy.op, fdhOwOpened P qH m⟩
  tbl := m.tbl

/-- **The invariant of the eager form of game 14** along the right plug: the availability
discipline; before the first activation the initial memory and availability; after it, the
initial oracle used, the table `30` and the seed `1` drawn, every preimage `22[i]` the entry of the
table at the slot of an index `i` below `qH`, every index `16[j]` an index below `qH` at an
instance `j` below the bound of the signing oracle with its opening `24[j]`; no index `16[j]` at
an unused signing instance; no `20` nor `27` before the test oracle is used. -/
def fdhOwLinkRInv (qS : ℕ) (ρ : ParamVal) (st : DenSt (fdhOwSig P 0 qH))
    (used : (o : (fdhCvIface P qH qS).Orc) → (fdhCvIface P qH qS).Idx o → Bool) : Prop :=
  AvailMap.Wf st.avail ∧
  (st.started = false →
    st.mem = (fdhCvG₁₄E P qH qS).initMem ∧ st.avail = (fdhCvG₁₄E P qH qS).initSt.avail) ∧
  (st.started = true → (∀ i, used FdhCvOrc.Ogen i = true) ∧
    ∃ (t : OwIdx 1 (qH + 1) → P.D) (s : P.seed),
      st.mem.arr fdhTabVar [] = some ⟨Sum.inr FdhOwTy.tab, t⟩ ∧
      st.mem.arr 1 [] = some ⟨.inl .seed, s⟩ ∧
      (∀ ĩ v, st.mem.arr 22 ĩ = some v →
        ∃ i, ĩ = [i] ∧ i < qH ∧ v = ⟨.inl .D, t (fdhOwSlot qH i)⟩) ∧
      (∀ ĩ v, st.mem.arr 16 ĩ = some v → ∃ j k, ĩ = [j] ∧ j < ρ 1 ∧ k < qH ∧
        v = (fdhOwSig P 0 qH).idxVal k ∧ (st.mem.arr 24 [j]).isSome)) ∧
  (∀ (j : Fin qS), used FdhCvOrc.OS j = false → st.mem.arr 16 [j.val] = none) ∧
  (∀ i, used FdhCvOrc.OT i = false → st.mem.arr 20 [] = none ∧ st.mem.arr 27 [] = none)

/-- The arrays of the memory map other than `23`, `25`, `26`, `27` are those of `fdhOwLinkF`. -/
theorem fdhOwLinkRF_arr_of_ne (m : Mem (fdhOwSig P 0 qH)) (x : Var) (hx : x ∉ [23, 25, 26, 27]) :
    (fdhOwLinkRF P qH m).arr x = (fdhOwLinkF P qH m).arr x := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  obtain ⟨h23, h25, h26, h27⟩ := hx
  funext w
  simp [fdhOwLinkRF, h23, h25, h26, h27]

/-- **A change of memory that `fdhOwLinkF` sees as writes `bs` is seen so by the memory map**,
when it keeps the arrays `6`, `16`, `20`, `27`, `30`, the cells and the tables, and `bs` writes
none of `23`, `25`, `26`, `27`. -/
theorem fdhOwLinkRF_lift (m m' : Mem (fdhOwSig P 0 qH)) (ĩ : List ℕ)
    (bs : List (Var × Val (fdhOwSig P 0 qH)))
    (hF : fdhOwLinkF P qH m' = (fdhOwLinkF P qH m).write ĩ bs)
    (hbs : ∀ b ∈ bs, b.1 ∉ [23, 25, 26, 27])
    (hk : ∀ x ∈ [6, 16, 20, 27, fdhTabVar], m'.arr x = m.arr x) (hc : m'.cell = m.cell)
    (ht : m'.tbl = m.tbl) :
    fdhOwLinkRF P qH m' = (fdhOwLinkRF P qH m).write ĩ bs := by
  have hns : ∀ x ∈ [23, 25, 26, 27], x ∉ bs.map Prod.fst := fun x hx h => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
    exact hbs b hb hx
  have hO : (fdhOwOeqE P qH).eval (m'.env []) = (fdhOwOeqE P qH).eval (m.env []) :=
    Exp.eval_congr (e := m'.env []) (e' := m.env []) rfl (by simp only [Mem.env, hc]) _
      fun z hz => by
        simp [fdhOwOeqE, Exp.occurs, Exp.occursList] at hz
        refine Mem.env_congr [] (hk z ?_)
        rcases hz with rfl | rfl | rfl <;> simp [fdhTabVar]
  refine Mem.ext_fields (funext fun x => funext fun w => ?_) ?_ ?_
  · by_cases hx : x ∈ [23, 25, 26, 27]
    · rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (hns x hx)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp [fdhOwLinkRF]
      · simp [fdhOwLinkRF]
      · simp [fdhOwLinkRF, fdhOwAns, hk 20 (by simp), hk 27 (by simp), hO]
      · simp [fdhOwLinkRF]
    · rw [fdhOwLinkRF_arr_of_ne P qH _ x hx, hF,
        Mem.write_arr_congr_at _ _ _ _ x (fdhOwLinkRF_arr_of_ne P qH m x hx).symm]
  · simp only [fdhOwLinkRF, Mem.write_cell, hc, fdhOwOpened_congr P qH (hk 16 (by simp))]
  · simp [fdhOwLinkRF, ht]

/-- **A write that the memory map does not see**: the arrays `23`, `24`, `25`, `26` of the eager
form. -/
theorem fdhOwLinkRF_write_unseen (m : Mem (fdhOwSig P 0 qH)) (ĩ : List ℕ) (x : Var)
    (v : Val (fdhOwSig P 0 qH)) (hx : x ∈ [23, 24, 25, 26]) :
    fdhOwLinkRF P qH (m.write ĩ [(x, v)]) = fdhOwLinkRF P qH m := by
  have hc : ∀ y, y ≠ x → (m.write ĩ [(x, v)]).arr y = m.arr y := fun y hy => by
    simp [Mem.write, Function.update_of_ne hy]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  have hne : ∀ y ∈ [0, 1, 6, 8, 16, 20, 22, 27, fdhTabVar], y ≠ x := fun y hy e => by
    subst e
    simp [fdhTabVar] at hy
    rcases hx with rfl | rfl | rfl | rfl <;> simp at hy
  have hs : fdhOwSeed P qH (m.write ĩ [(x, v)]) = fdhOwSeed P qH m := by
    simp only [fdhOwSeed, hc 1 (hne 1 (by simp))]
  have hO : ∀ ι, (fdhOwOeqE P qH).eval ((m.write ĩ [(x, v)]).env ι) =
      (fdhOwOeqE P qH).eval (m.env ι) := fun ι =>
    Exp.eval_congr (e := (m.write ĩ [(x, v)]).env ι) (e' := m.env ι) rfl rfl _ fun z hz => by
      simp [fdhOwOeqE, Exp.occurs, Exp.occursList] at hz
      refine Mem.env_congr ι (hc z (hne z ?_))
      rcases hz with rfl | rfl | rfl <;> simp [fdhTabVar]
  have hX : ∀ ι, (fdhOwOxE P qH).eval ((m.write ĩ [(x, v)]).env ι) =
      (fdhOwOxE P qH).eval (m.env ι) := fun ι =>
    Exp.eval_congr (e := (m.write ĩ [(x, v)]).env ι) (e' := m.env ι) rfl rfl _ fun z hz => by
      simp [fdhOwOxE, Exp.occurs, Exp.occursList] at hz
      refine Mem.env_congr ι (hc z (hne z ?_))
      rcases hz with rfl | rfl <;> simp [fdhTabVar]
  refine Mem.ext_fields (funext fun y => funext fun w => ?_) ?_ rfl
  · simp only [fdhOwLinkRF, fdhOwLinkF, fdhOwAns, hs, hO, hX, hc 16 (hne 16 (by simp)),
      hc 20 (hne 20 (by simp)), hc 27 (hne 27 (by simp)), hc fdhTabVar (hne fdhTabVar (by simp)),
      hc 22 (hne 22 (by simp))]
    by_cases hy : y = x
    · subst hy
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    · simp only [hc y hy]
  · simp only [fdhOwLinkRF, Mem.write_cell,
      fdhOwOpened_congr P qH (hc 16 (hne 16 (by simp)))]

/-- `opn` in the extension for `ow`, on an opened set and two indices. -/
theorem fdhOw_interp_opn (o : OwIdx 1 (qH + 1) → Bool) (i j : ℕ) :
    (fdhOwSig P 0 qH).interp (Sum.inr FdhOwFn.opn)
        [⟨Sum.inr FdhOwTy.op, o⟩, ⟨.inl .idx, i⟩, ⟨.inl .idx, j⟩] =
      ⟨Sum.inr FdhOwTy.op, Function.update o (fdhTabSlot 0 i, fdhTabSlot qH j) true⟩ :=
  (fdhOwPrim P 0 qH).toCvSigTot_interp (.inr .opn) (o, i, j, ⟨⟩)

/-- `opened` in the extension for `ow`, on an opened set and two indices. -/
theorem fdhOw_interp_opened (o : OwIdx 1 (qH + 1) → Bool) (i j : ℕ) :
    (fdhOwSig P 0 qH).interp (Sum.inr FdhOwFn.opened)
        [⟨Sum.inr FdhOwTy.op, o⟩, ⟨.inl .idx, i⟩, ⟨.inl .idx, j⟩] =
      ⟨.inl .bool, o (fdhTabSlot 0 i, fdhTabSlot qH j)⟩ :=
  (fdhOwPrim P 0 qH).toCvSigTot_interp (.inr .opened) (o, i, j, ⟨⟩)

/-- `and` in the extension for `ow`, on two booleans. -/
theorem fdhOw_interp_and (a b : Bool) :
    (fdhOwSig P 0 qH).interp (Sum.inr FdhOwFn.and) [⟨.inl .bool, a⟩, ⟨.inl .bool, b⟩] =
      ⟨.inl .bool, a && b⟩ :=
  (fdhOwPrim P 0 qH).toCvSigTot_interp (.inr .and) (a, b, ⟨⟩)

/-- `empty` in the extension for `ow`. -/
theorem fdhOw_interp_empty :
    (fdhOwSig P 0 qH).interp (Sum.inr FdhOwFn.empty) [] = ⟨Sum.inr FdhOwTy.op, fun _ => false⟩ :=
  (fdhOwPrim P 0 qH).toCvSigTot_interp (.inr .empty) ⟨⟩

/-- `eq_idx` in the extension for `ow`, on two indices. -/
theorem fdhOw_interp_eq_idx (i j : ℕ) :
    (fdhOwSig P 0 qH).interp (fdhOwB .eq_idx) [⟨.inl .idx, i⟩, ⟨.inl .idx, j⟩] =
      ⟨.inl .bool, decide (i = j)⟩ :=
  (fdhOwPrim P 0 qH).toCvSigTot_interp (.inl .eq_idx) (i, j, ⟨⟩)

/-- **An opening at an unused instance marks its slot.** -/
theorem fdhOwOpened_write_16 (m : Mem (fdhOwSig P 0 qH)) (j k : ℕ) (h16 : m.arr 16 [j] = none) :
    fdhOwOpened P qH (m.write [j] [(16, (fdhOwSig P 0 qH).idxVal k)]) =
      Function.update (fdhOwOpened P qH m) (fdhOwSlot qH k) true := by
  funext s
  by_cases hs : s = fdhOwSlot qH k
  · subst hs
    simp only [Function.update_self, fdhOwOpened, decide_eq_true_eq]
    exact ⟨j, k, by simp [Mem.write], rfl⟩
  · rw [Function.update_of_ne hs]
    simp only [fdhOwOpened, decide_eq_decide]
    constructor
    · rintro ⟨j', k', h, hk⟩
      by_cases hj : j' = j
      · subst hj
        simp only [Mem.write, Function.update_self, Option.some.injEq] at h
        simp only [CvSig.idxVal, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
        have hkk : k = k' := h
        subst hkk
        exact absurd hk.symm hs
      · refine ⟨j', k', ?_, hk⟩
        simpa [Mem.write, Function.update_of_ne (show [j'] ≠ [j] by simpa using hj)] using h
    · rintro ⟨j', k', h, hk⟩
      refine ⟨j', k', ?_, hk⟩
      by_cases hj : j' = j
      · subst hj
        rw [h16] at h
        cases h
      · simpa [Mem.write, Function.update_of_ne (show [j'] ≠ [j] by simpa using hj)] using h

/-- The memory map keeps the initial memory of the eager form of game 14, as the initial memory of
the right plug with its opened set. -/
theorem fdhOwLinkRF_initMem (qS : ℕ) :
    fdhOwLinkRF P qH (fdhCvG₁₄E P qH qS).initMem =
      ((((fdhCvG₁₄E P qH qS).mapBody (fdhOwLinkRT P qH)).withInit
        (owInit (fdhOwSyms P 0 qH))).withCells
          [(0, Sum.inr FdhOwTy.op, .app (Sum.inr FdhOwFn.empty) [])]).initMem := by
  refine Mem.ext_fields (funext fun x => funext fun w => ?_) (funext fun c => ?_) rfl
  · simp only [fdhOwLinkRF, fdhOwLinkF, fdhOwSeed, fdhOwAns, Pkg.initMem]
    split_ifs <;> simp_all
    split <;> rfl
  · simp only [fdhOwLinkRF, Pkg.initMem, Pkg.withCells]
    by_cases hc : c = 0
    · subst hc
      simp only [Function.update_self, List.find?, beq_self_eq_true]
      simp only [Exp.eval, Exp.evalList]
      rw [fdhOw_interp_empty]
      congr 1
      funext s
      simp [fdhOwOpened]
    · rw [Function.update_of_ne hc]
      have hc' : ((0 : CellId) == c) = false := by simpa using Ne.symm hc
      simp [List.find?, hc']
      rw [fdhCvG₁₄E_eq]
      rfl

/-- Writes of variables that neither memory map looks at commute with `fdhOwLinkRF`. -/
theorem fdhOwLinkRF_write_list (ĩ : List ℕ) (bs : List (Var × Val (fdhOwSig P 0 qH)))
    (m : Mem (fdhOwSig P 0 qH)) (h : ∀ b ∈ bs, b.1 ∉ fdhOwLinkVars ∧ b.1 ∉ [23, 25, 26, 27]) :
    fdhOwLinkRF P qH (m.write ĩ bs) = (fdhOwLinkRF P qH m).write ĩ bs := by
  refine fdhOwLinkRF_lift P qH m _ ĩ bs
    (fdhOwLinkF_write_list P qH ĩ bs m fun b hb => (h b hb).1) (fun b hb => (h b hb).2)
    (fun x hx => Mem.write_arr_eq_of_not_mem _ _ _ _ fun hm => ?_) (by simp) (by simp)
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
  obtain ⟨h1, h2⟩ := h b hb
  simp only [fdhOwLinkVars, fdhTabVar, List.mem_cons, List.not_mem_nil, or_false] at hx h1 h2
  tauto

/-- **A write of a preimage to `22` is mapped to a write of its image** under the public key of
the seed. -/
theorem fdhOwLinkRF_write_22 (m : Mem (fdhOwSig P 0 qH)) (ĩ : List ℕ) (s : P.seed)
    (hs : fdhOwSeed P qH m = some s) (x : P.D) :
    fdhOwLinkRF P qH (m.write ĩ [(22, ⟨.inl .D, x⟩)]) =
      (fdhOwLinkRF P qH m).write ĩ [(22, ⟨.inl .D, P.f (P.pkgen s) x⟩)] :=
  fdhOwLinkRF_lift P qH m _ ĩ _ (fdhOwLinkF_write_22 P qH m ĩ s hs x) (by simp)
    (fun x hx => Mem.write_arr_eq_of_not_mem _ _ _ _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, fdhTabVar] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp)) (by simp) (by simp)

/-- The variables whose arrays `fdhOwLinkRF` changes. -/
def fdhOwLinkRChanged : List Var := [0, 1, 8, 22, 23, 24, 25, 26, 27, fdhTabVar]

/-- The memory map agrees with the memory, with its cells, outside the variables it changes. -/
theorem fdhOwLinkRF_agree (m : Mem (fdhOwSig P 0 qH)) :
    Mem.AgreeOn (fun x => x ∉ fdhOwLinkRChanged) (fdhOwLinkRF P qH m)
      { m with cell := (fdhOwLinkRF P qH m).cell } := by
  refine ⟨fun x hx => ?_, rfl, rfl⟩
  have hx' : x ∉ [23, 25, 26, 27] := fun h => hx (by
    simp only [fdhOwLinkRChanged, fdhTabVar, List.mem_cons, List.not_mem_nil] at h ⊢; tauto)
  rw [fdhOwLinkRF_arr_of_ne P qH m x hx']
  exact (fdhOwLinkF_agree P qH m).1 x fun h => hx (by
    simp only [fdhOwLinkChanged, fdhOwLinkRChanged, fdhTabVar, List.mem_cons,
      List.not_mem_nil] at h ⊢; tauto)

/-- The memory map defines the entries of `22` that the memory defines. -/
theorem fdhOwLinkRF_isSome_22 (m : Mem (fdhOwSig P 0 qH)) (w : List ℕ) :
    ((fdhOwLinkRF P qH m).arr 22 w).isSome = (m.arr 22 w).isSome := by
  rw [fdhOwLinkRF_arr_of_ne P qH m 22 (by simp)]
  exact fdhOwLinkF_isSome_22 P qH m w

/-- **A `find` that reads no cell draws equally at a memory and its image**, when its conditions
read no variable that the memory map changes and its required arrays are such or `22`. -/
theorem fdhOwLinkRF_find (ρ : ParamVal) (m : Mem (fdhOwSig P 0 qH)) (q : FindQ (fdhOwSig P 0 qH))
    (ι : IdxEnv) (hc : ∀ br ∈ q, br.cellIds = [])
    (hX : ∀ br ∈ q, ∀ x,
      (br.2.1.any (fun d => Exp.occursList x d.2) || br.2.2.occurs x) = true →
        x ∉ fdhOwLinkRChanged)
    (hd : ∀ br ∈ q, ∀ d ∈ br.2.1, d.1 ∉ fdhOwLinkRChanged ∨ d.1 = 22) :
    q.dist ρ (fdhOwLinkRF P qH m) ι = q.dist ρ m ι := by
  rw [FindQ.dist_congr_cells (m := m) (m' := { m with cell := (fdhOwLinkRF P qH m).cell }) rfl ρ q
    ι fun br hbr c hcb => by rw [hc br hbr] at hcb; cases hcb]
  exact (FindQ.dist_congr_defd (X := fun x => x ∉ fdhOwLinkRChanged) (Y := (· = 22))
    (fdhOwLinkRF_agree P qH m) (fun y hy w => by subst hy; exact fdhOwLinkRF_isSome_22 P qH m w)
    ρ q ι hX hd)

/-- **An opening at an unused signing instance** is mapped to the write of its index, the opened
set with its slot marked and the answer of `Ox` in `24`. -/
theorem fdhOwLinkRF_write_16 (m : Mem (fdhOwSig P 0 qH)) (j k : ℕ) (h16 : m.arr 16 [j] = none) :
    fdhOwLinkRF P qH (m.write [j] [(16, (fdhOwSig P 0 qH).idxVal k)]) =
      ({ ((fdhOwLinkRF P qH m).write [j] [(16, (fdhOwSig P 0 qH).idxVal k)]) with
          cell := Function.update (fdhOwLinkRF P qH m).cell 0
            ⟨Sum.inr FdhOwTy.op, Function.update (fdhOwOpened P qH m) (fdhOwSlot qH k) true⟩ } :
            Mem (fdhOwSig P 0 qH)).write [j]
        [(24, (fdhOwOxE P qH).eval ((m.write [j] [(16, (fdhOwSig P 0 qH).idxVal k)]).env
          [(1, j)]))] := by
  have hc : ∀ y, y ≠ 16 → (m.write [j] [(16, (fdhOwSig P 0 qH).idxVal k)]).arr y = m.arr y :=
    fun y hy => by simp [Mem.write, Function.update_of_ne hy]
  have hO : (fdhOwOeqE P qH).eval ((m.write [j] [(16, (fdhOwSig P 0 qH).idxVal k)]).env []) =
      (fdhOwOeqE P qH).eval (m.env []) :=
    Exp.eval_congr (e := (m.write [j] [(16, (fdhOwSig P 0 qH).idxVal k)]).env [])
      (e' := m.env []) rfl rfl _ fun z hz => by
        simp [fdhOwOeqE, Exp.occurs, Exp.occursList] at hz
        refine Mem.env_congr [] (hc z ?_)
        rcases hz with rfl | rfl | rfl <;> decide
  have hL := fdhOwLinkF_write_16 P qH m j ((fdhOwSig P 0 qH).idxVal k)
  refine Mem.ext_fields (funext fun x => funext fun w => ?_) ?_ (by simp [fdhOwLinkRF])
  · by_cases hx : x ∈ [23, 25, 26, 27]
    · have h1 : x ≠ 24 := by rintro rfl; simp at hx
      have h2 : x ≠ 16 := by rintro rfl; simp at hx
      rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using h1)]
      change _ = ((fdhOwLinkRF P qH m).write [j] [(16, (fdhOwSig P 0 qH).idxVal k)]).arr x w
      rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using h2)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp [fdhOwLinkRF]
      · simp [fdhOwLinkRF]
      · simp [fdhOwLinkRF, fdhOwAns, hc 20 (by decide), hc 27 (by decide), hO]
      · simp [fdhOwLinkRF]
    · rw [fdhOwLinkRF_arr_of_ne P qH _ x hx, hL]
      change _ = (({ ((fdhOwLinkRF P qH m).write [j] [(16, (fdhOwSig P 0 qH).idxVal k)]) with
          cell := Function.update (fdhOwLinkRF P qH m).cell 0
            ⟨Sum.inr FdhOwTy.op, Function.update (fdhOwOpened P qH m) (fdhOwSlot qH k) true⟩ } :
            Mem (fdhOwSig P 0 qH)).write [j] _).arr x w
      refine congrFun (Mem.write_arr_congr_at _ _ _ _ x ?_) w
      exact Mem.write_arr_congr_at _ _ _ _ x (fdhOwLinkRF_arr_of_ne P qH m x hx).symm
  · simp only [fdhOwLinkRF, Mem.write_cell, Function.update_idem,
      fdhOwOpened_write_16 P qH m j k h16]

/-- Two writes of one variable at the same indices: the second wins. -/
theorem fdhOw_write_write (m : Mem (fdhOwSig P 0 qH)) (ĩ : List ℕ) (x : Var)
    (a b : Val (fdhOwSig P 0 qH)) :
    (m.write ĩ [(x, a)]).write ĩ [(x, b)] = m.write ĩ [(x, b)] := by
  refine Mem.ext_fields (funext fun y => funext fun w => ?_) (by simp) (by simp)
  by_cases hy : y = x
  · subst hy
    by_cases hw : w = ĩ
    · subst hw
      simp [Mem.write]
    · simp [Mem.write, Function.update_of_ne hw]
  · simp [Mem.write, Function.update_of_ne hy]

/-- **A comparison of the test oracle** is mapped to the write of its index and of the answer
`fdhOwAns` in `26`. -/
theorem fdhOwLinkRF_write_20 (m : Mem (fdhOwSig P 0 qH)) (v : Val (fdhOwSig P 0 qH)) :
    fdhOwLinkRF P qH (m.write [] [(20, v)]) =
      ((fdhOwLinkRF P qH m).write [] [(20, v)]).write []
        [(26, fdhOwAns P qH (m.write [] [(20, v)]))] := by
  have hL := fdhOwLinkF_write_20 P qH m v
  refine Mem.ext_fields (funext fun x => funext fun w => ?_) ?_ (by simp [fdhOwLinkRF])
  · by_cases hx : x ∈ [23, 25, 26, 27]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp [fdhOwLinkRF, Mem.write]
      · simp [fdhOwLinkRF, Mem.write]
      · by_cases hw : w = []
        · subst hw
          simp [fdhOwLinkRF, Mem.write]
        · simp [fdhOwLinkRF, Mem.write, hw]
      · simp [fdhOwLinkRF, Mem.write]
    · have h26 : x ≠ 26 := fun h => hx (by simp [h])
      have e : ∀ (M : Mem (fdhOwSig P 0 qH)) (a : Val (fdhOwSig P 0 qH)),
          (M.write [] [(26, a)]).arr x = M.arr x := fun M a =>
        Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using h26)
      rw [fdhOwLinkRF_arr_of_ne P qH _ x hx, hL, e, e]
      exact congrFun (Mem.write_arr_congr_at _ _ _ _ x (fdhOwLinkRF_arr_of_ne P qH m x hx).symm) w
  · simp only [fdhOwLinkRF, Mem.write_cell,
      fdhOwOpened_congr P qH (show (m.write [] [(20, v)]).arr 16 = m.arr 16 by
        simp [Mem.write])]

/-- **A success of the `find` over `27`** is mapped to the answer `fdhOwAns` in `26`, once the
test oracle compared. -/
theorem fdhOwLinkRF_write_27 (m : Mem (fdhOwSig P 0 qH)) (v : Val (fdhOwSig P 0 qH))
    (h20 : (m.arr 20 []).isSome) :
    fdhOwLinkRF P qH (m.write [] [(27, v)]) =
      (fdhOwLinkRF P qH m).write [] [(26, fdhOwAns P qH (m.write [] [(27, v)]))] := by
  have hc : ∀ y, y ≠ 27 → (m.write [] [(27, v)]).arr y = m.arr y := fun y hy => by
    simp [Mem.write, Function.update_of_ne hy]
  have hL := fdhOwLinkF_write_other P qH m [] 27 v (by simp [fdhOwLinkVars, fdhTabVar])
  have hO : (fdhOwOeqE P qH).eval ((m.write [] [(27, v)]).env []) =
      (fdhOwOeqE P qH).eval (m.env []) :=
    Exp.eval_congr (e := (m.write [] [(27, v)]).env []) (e' := m.env []) rfl rfl _ fun z hz => by
      simp [fdhOwOeqE, Exp.occurs, Exp.occursList] at hz
      refine Mem.env_congr [] (hc z ?_)
      rcases hz with rfl | rfl | rfl <;> decide
  refine Mem.ext_fields (funext fun x => funext fun w => ?_) ?_ (by simp [fdhOwLinkRF])
  · by_cases hx : x ∈ [23, 25, 26, 27]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp [fdhOwLinkRF, Mem.write]
      · simp [fdhOwLinkRF, Mem.write]
      · by_cases hw : w = []
        · subst hw
          simp [fdhOwLinkRF, Mem.write, h20]
        · simp [fdhOwLinkRF, Mem.write, hw]
      · simp [fdhOwLinkRF, Mem.write]
    · have h26 : x ≠ 26 := fun h => hx (by simp [h])
      have h27 : x ≠ 27 := fun h => hx (by simp [h])
      rw [fdhOwLinkRF_arr_of_ne P qH _ x hx, hL,
        Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using h27),
        Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using h26),
        fdhOwLinkRF_arr_of_ne P qH m x hx]
  · simp only [fdhOwLinkRF, Mem.write_cell, fdhOwOpened_congr P qH (hc 16 (by decide))]

/-- **A write of the argument `6` of the test oracle** commutes with the memory map before the
comparison `20`. -/
theorem fdhOwLinkRF_write_6 (m : Mem (fdhOwSig P 0 qH)) (ĩ : List ℕ) (v : Val (fdhOwSig P 0 qH))
    (h20 : m.arr 20 [] = none) :
    fdhOwLinkRF P qH (m.write ĩ [(6, v)]) = (fdhOwLinkRF P qH m).write ĩ [(6, v)] := by
  have hL := fdhOwLinkF_write_6 P qH m ĩ v h20
  have hc : ∀ y, y ≠ 6 → (m.write ĩ [(6, v)]).arr y = m.arr y := fun y hy => by
    simp [Mem.write, Function.update_of_ne hy]
  refine Mem.ext_fields (funext fun x => funext fun w => ?_) ?_ (by simp [fdhOwLinkRF])
  · by_cases hx : x ∈ [23, 25, 26, 27]
    · rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> simp)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp [fdhOwLinkRF]
      · simp [fdhOwLinkRF]
      · simp [fdhOwLinkRF, hc 20 (by decide), h20]
      · simp [fdhOwLinkRF]
    · rw [fdhOwLinkRF_arr_of_ne P qH _ x hx, hL]
      refine congrFun (Mem.write_arr_congr_at _ _ _ _ x ?_) w
      exact (fdhOwLinkRF_arr_of_ne P qH m x hx).symm
  · simp only [fdhOwLinkRF, Mem.write_cell, fdhOwOpened_congr P qH (hc 16 (by decide))]

/-- **The slot of an index below `qH` is opened** exactly when an instance `j` of the signing
oracle holds the index in `16` with its opening `24[j]`, on the invariant of the indices `16`. -/
theorem fdhOwOpened_slot_iff (ρ : ParamVal) (m : Mem (fdhOwSig P 0 qH)) (k : ℕ) (hk : k < qH)
    (h16 : ∀ ĩ v, m.arr 16 ĩ = some v → ∃ j k, ĩ = [j] ∧ j < ρ 1 ∧ k < qH ∧
      v = (fdhOwSig P 0 qH).idxVal k ∧ (m.arr 24 [j]).isSome) :
    fdhOwOpened P qH m (fdhOwSlot qH k) = true ↔
      ∃ j, j < ρ 1 ∧ m.arr 16 [j] = some ((fdhOwSig P 0 qH).idxVal k) ∧ (m.arr 24 [j]).isSome := by
  simp only [fdhOwOpened, decide_eq_true_eq]
  constructor
  · rintro ⟨j, k', h, hs⟩
    obtain ⟨j', k'', hj, hjr, hk'', hv, h24⟩ := h16 _ _ h
    obtain rfl : j = j' := by simpa using hj
    have hkk : k' = k'' := by
      simp only [CvSig.idxVal, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hv
      exact hv
    subst hkk
    have hkk : k' = k := by
      have := (fdhOwSlot_eq_iff k' hk'' (fdhOwSlot qH k)).1 hs
      rw [this]
      exact ((fdhOwSlot_eq_iff k hk (fdhOwSlot qH k)).1 rfl).symm
    subst hkk
    exact ⟨j, hjr, h, h24⟩
  · rintro ⟨j, -, h, -⟩
    exact ⟨j, k, h, rfl⟩

/-- The table of key pairs of the memory map: the key pair of the seed. -/
theorem fdhOwLinkRF_arr_0 (m : Mem (fdhOwSig P 0 qH)) (s : P.seed)
    (hs : fdhOwSeed P qH m = some s) :
    (fdhOwLinkRF P qH m).arr 0 [] = some ⟨Sum.inr FdhOwTy.ks, fun _ => (P.pkgen s, P.skgen s)⟩ := by
  rw [fdhOwLinkRF_arr_of_ne P qH m 0 (by simp)]
  exact fdhOwLinkF_arr_0 P qH m s hs

/-- The table of preimages of the memory map: the table `30`. -/
theorem fdhOwLinkRF_arr_1 (m : Mem (fdhOwSig P 0 qH)) :
    (fdhOwLinkRF P qH m).arr 1 = m.arr fdhTabVar := by
  rw [fdhOwLinkRF_arr_of_ne P qH m 1 (by simp)]
  exact fdhOwLinkF_arr_1 P qH m

/-- The public key of the memory map: that of the seed. -/
theorem fdhOwLinkRF_arr_8 (m : Mem (fdhOwSig P 0 qH)) (s : P.seed)
    (hs : fdhOwSeed P qH m = some s) :
    (fdhOwLinkRF P qH m).arr 8 [] = some ⟨.inl .pkey, P.pkgen s⟩ := by
  rw [fdhOwLinkRF_arr_of_ne P qH m 8 (by simp)]
  exact fdhOwLinkF_arr_8 P qH m s hs

/-- The images of the memory map: the images of the preimages `22` under the public key. -/
theorem fdhOwLinkRF_arr_22 (m : Mem (fdhOwSig P 0 qH)) (s : P.seed)
    (hs : fdhOwSeed P qH m = some s) (w : List ℕ) :
    (fdhOwLinkRF P qH m).arr 22 w = (m.arr 22 w).map (fdhOwImg P qH s) := by
  rw [fdhOwLinkRF_arr_of_ne P qH m 22 (by simp)]
  exact fdhOwLinkF_arr_22 P qH m s hs w

/-- The arrays the memory map keeps. -/
theorem fdhOwLinkRF_arr_keep (m : Mem (fdhOwSig P 0 qH)) (x : Var) (hx : x ∉ fdhOwLinkRChanged) :
    (fdhOwLinkRF P qH m).arr x = m.arr x :=
  (fdhOwLinkRF_agree P qH m).1 x hx

end Map

section Sim

variable (qH : ℕ)

/-- `pkgen'` in the extension for `ow`, on a seed. -/
theorem fdhOwPrimed_interp_pkgen (sd : P.seed) :
    (fdhOwSig P 0 qH).interp (fdhOwB .pkgen') [⟨.inl .seed, sd⟩] =
      ⟨.inl .pkey, P.pkgen sd⟩ :=
  (fdhOwPrim P 0 qH).toCvSigTot_interp (.inl .pkgen') (sd, ⟨⟩)

/-- `f'` in the extension for `ow`, on a public key and a preimage. -/
theorem fdhOwPrimed_interp_f (pk : P.pkey) (x : P.D) :
    (fdhOwSig P 0 qH).interp (fdhOwB .f') [⟨.inl .pkey, pk⟩, ⟨.inl .D, x⟩] =
      ⟨.inl .D, P.f pk x⟩ :=
  (fdhOwPrim P 0 qH).toCvSigTot_interp (.inl .f') (pk, x, ⟨⟩)

/-- `f` and `f'` have one interpretation in the extension for `ow`. -/
theorem fdhOwPrimed_interp_f_eq :
    (fdhOwSig P 0 qH).interp (fdhOwB .f) = (fdhOwSig P 0 qH).interp (fdhOwB .f') := by
  funext vs
  delta fdhOwSig PrimSig.toCvSigTot
  rfl

/-- **The hash oracle**: after the write of its argument, the body of the hash oracle of the eager
form of game 14 and of the right plug simulate one another through `fdhOwLinkRF`, at a memory
holding the table, the seed and preimages of `22` read off the table. -/
theorem fdhOwLinkR_sim_OH (ρ : ParamVal) (m : Mem (fdhOwSig P 0 qH)) (i : ℕ)
    (t : OwIdx 1 (qH + 1) → P.D) (s : P.seed)
    (h30 : m.arr fdhTabVar [] = some ⟨Sum.inr FdhOwTy.tab, t⟩)
    (h1 : m.arr 1 [] = some ⟨.inl .seed, s⟩)
    (h22 : ∀ ĩ v, m.arr 22 ĩ = some v → ∃ k, ĩ = [k] ∧ v = ⟨.inl .D, t (fdhOwSlot qH k)⟩) :
    Sim ρ (fdhOwLinkRF P qH) id ((fdhOwOH14E P qH).lower ρ [(0, i)])
      ((fdhOwOHD P qH).lower ρ [(0, i)]) (m, []) (fdhOwLinkRF P qH m, []) := by
  have hs : fdhOwSeed P qH m = some s := by simp [fdhOwSeed, h1]
  refine sim_find ?_ fun r hr => ?_
  · refine fdhOwLinkRF_find P qH ρ m _ _ ?_ ?_ ?_
    · intro br hbr
      simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
      rcases hbr with rfl | rfl <;> rfl
    · intro br hbr x hx
      simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
      rcases hbr with rfl | rfl <;> simp [Exp.occursList, Exp.occurs] at hx <;>
        rcases hx with rfl | rfl | rfl | rfl <;> decide
    · intro br hbr d hd
      simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
      rcases hbr with rfl | rfl <;> simp at hd <;> rcases hd with rfl | rfl <;>
        simp [fdhOwLinkRChanged, fdhTabVar]
  rcases r with _ | ⟨j, vs⟩
  · refine sim_readL (sim_readR ρ (sim_write ?_))
    erw [fdhOwAt_evalList P qH m t h30 i]
    have hvD : Exp.evalList ((fdhOwLinkRF P qH m).env [(0, i)])
        [Exp.app (fdhOwB FdhCvFn.f) [Exp.app (Sum.inr FdhOwFn.pkAt) [Exp.var 0 [], Exp.idx 0],
          Exp.app (Sum.inr FdhOwFn.at) [Exp.var 1 [], Exp.idx 0, Exp.idx 0]]] =
        [⟨.inl .D, P.f (P.pkgen s) (t (fdhOwSlot qH i))⟩] := by
      simp only [Exp.evalList, Exp.eval, Mem.env, fdhOwLinkRF_arr_0 P qH m s hs,
        fdhOwLinkRF_arr_1, h30, List.map_nil, Option.getD_some]
      erw [fdhOw_interp_pkAt P qH _ i, fdhOw_interp_at P qH t i i, fdhOw_interp_f]
      rfl
    simp only [hvD, List.headD_cons]
    refine sim_read ?_ (sim_pure _ ?_ rfl)
    · simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.vals, IdxEnv.get, Mem.write, h1]
      erw [fdhOwPrimed_interp_pkgen, fdhOwPrimed_interp_f]
    · exact fdhOwLinkRF_write_22 P qH m _ s hs _
  · obtain ⟨br, hbr, hh⟩ := FindQ.holds_of_mem_support (ρ := ρ) _ _ _ _ hr
    obtain ⟨br', hbr', hlen⟩ := FindQ.length_of_mem_support (ρ := ρ) _ _ _ _ hr
    rw [hbr] at hbr'
    cases hbr'
    refine sim_write ?_
    rcases j with _ | _ | j
    · simp only [Branches.query, List.getElem?_cons_zero, Option.some.injEq] at hbr
      subst hbr
      obtain ⟨k, rfl⟩ : ∃ k, vs = [k] := by
        rcases vs with _ | ⟨k, _ | ⟨_, _⟩⟩ <;> simp at hlen
        exact ⟨k, rfl⟩
      simp [FindBr.holds, Mem.env, findBind, Exp.evalList, Exp.eval, Mem.write,
        Function.update_apply, IdxEnv.vals, IdxEnv.get] at hh
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hh.1.1
      obtain ⟨k', hk', rfl⟩ := h22 _ _ hv
      obtain rfl : k = k' := by simpa using hk'
      simp only [Branches.lowerAt, Body.lower]
      refine sim_read ?_ (sim_pure _ ?_ rfl)
      · simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.vals, IdxEnv.get, Mem.write, findBind,
          Branches.vars, Branches.query, Function.update_apply, h1, hv,
          fdhOwLinkRF_arr_22 P qH m s hs, fdhOwImg]
        erw [fdhOwPrimed_interp_pkgen, fdhOwPrimed_interp_f]
      · exact fdhOwLinkRF_write_list P qH _ _ _ (by
          simp [findBind, Branches.vars, Branches.query, fdhOwLinkVars, fdhTabVar])
    · simp only [Branches.query, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hbr
      subst hbr
      obtain ⟨k, rfl⟩ : ∃ k, vs = [k] := by
        rcases vs with _ | ⟨k, _ | ⟨_, _⟩⟩ <;> simp at hlen
        exact ⟨k, rfl⟩
      simp only [Branches.lowerAt, Body.lower]
      refine sim_read ?_ (sim_pure _ ?_ rfl)
      · have h21 := fdhOwLinkRF_arr_keep P qH m 21 (by simp [fdhOwLinkRChanged, fdhTabVar])
        have h10 := fdhOwLinkRF_arr_keep P qH m 10 (by simp [fdhOwLinkRChanged, fdhTabVar])
        simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.vals, IdxEnv.get, Mem.write, findBind,
          Branches.vars, Branches.query, Function.update_apply, h1, h21,
          fdhOwLinkRF_arr_8 P qH m s hs]
        erw [fdhOwPrimed_interp_pkgen]
        exact congrFun (fdhOwPrimed_interp_f_eq P qH) _
      · exact fdhOwLinkRF_write_list P qH _ _ _ (by
          simp [findBind, Branches.vars, Branches.query, fdhOwLinkVars, fdhTabVar])
    · simp [Branches.query] at hbr

/-- **The signing oracle**: after the write of its argument, the body of the signing oracle of
the eager form of game 14 and of the right plug simulate one another through `fdhOwLinkRF`, at a
memory holding the table and preimages of `22` read off the table, before the call opens. -/
theorem fdhOwLinkR_sim_OS (ρ : ParamVal) (m : Mem (fdhOwSig P 0 qH)) (j : ℕ)
    (t : OwIdx 1 (qH + 1) → P.D)
    (h30 : m.arr fdhTabVar [] = some ⟨Sum.inr FdhOwTy.tab, t⟩)
    (h22 : ∀ ĩ v, m.arr 22 ĩ = some v → ∃ k, ĩ = [k] ∧ v = ⟨.inl .D, t (fdhOwSlot qH k)⟩)
    (h16 : m.arr 16 [j] = none) :
    Sim ρ (fdhOwLinkRF P qH) id ((fdhOwOS14E P qH).lower ρ [(1, j)])
      ((fdhOwOSR P qH).lower ρ [(1, j)]) (m, []) (fdhOwLinkRF P qH m, []) := by
  refine sim_find ?_ fun r hr => ?_
  · refine fdhOwLinkRF_find P qH ρ m _ _ ?_ ?_ ?_
    · intro br hbr
      simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
      rcases hbr with rfl | rfl <;> rfl
    · intro br hbr x hx
      simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
      rcases hbr with rfl | rfl <;> simp [Exp.occursList, Exp.occurs] at hx <;>
        rcases hx with rfl | rfl | rfl | rfl <;> decide
    · intro br hbr d hd
      simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
      rcases hbr with rfl | rfl <;> simp at hd <;> rcases hd with rfl | rfl <;>
        simp [fdhOwLinkRChanged, fdhTabVar]
  rcases r with _ | ⟨i, vs⟩
  · refine sim_sample fun x _ => sim_write (sim_readL (sim_writeL ?_))
    refine sim_read ?_ (sim_pure _ ?_ rfl)
    · simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.vals, IdxEnv.get, Mem.write]
    · simp only [IdxEnv.vals, List.map_cons, List.map_nil]
      rw [fdhOwLinkRF_write_unseen P qH _ _ 25 _ (by simp)]
      exact fdhOwLinkRF_write_list P qH _ _ _ (by simp [fdhOwLinkVars, fdhTabVar])
  · obtain ⟨br, hbr, hh⟩ := FindQ.holds_of_mem_support (ρ := ρ) _ _ _ _ hr
    obtain ⟨br', hbr', hlen⟩ := FindQ.length_of_mem_support (ρ := ρ) _ _ _ _ hr
    rw [hbr] at hbr'
    cases hbr'
    refine sim_write ?_
    rcases i with _ | _ | i
    · simp only [Branches.query, List.getElem?_cons_zero, Option.some.injEq] at hbr
      subst hbr
      obtain ⟨k, rfl⟩ : ∃ k, vs = [k] := by
        rcases vs with _ | ⟨k, _ | ⟨_, _⟩⟩ <;> simp at hlen
        exact ⟨k, rfl⟩
      simp [FindBr.holds, Mem.env, findBind, Exp.evalList, Exp.eval, Mem.write,
        Function.update_apply, IdxEnv.vals, IdxEnv.get] at hh
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hh.1.1
      obtain ⟨k', hk', rfl⟩ := h22 _ _ hv
      obtain rfl : k = k' := by simpa using hk'
      simp only [Branches.lowerAt, Body.lower]
      have hE : (fdhOwOxE P qH).eval ((m.write [j] [(16, (fdhOwSig P 0 qH).idxVal k)]).env
          [(1, j)]) = ⟨.inl .D, t (fdhOwSlot qH k)⟩ := by
        have h30' : m.arr 30 [] = some ⟨Sum.inr FdhOwTy.tab, t⟩ := h30
        simp [fdhOwOxE, Exp.eval, Exp.evalList, Mem.env, Mem.write, Function.update_apply,
          IdxEnv.get, fdhTabVar, h30']
        erw [fdhOw_interp_at P qH t j k, fdhOwSlot_key]
      have hC : Exp.evalList ((((fdhOwLinkRF P qH m).write [j]
          [(16, (fdhOwSig P 0 qH).idxVal k)])).env [(1, j)])
          [Exp.app (Sum.inr FdhOwFn.opn) [Exp.cell 0, Exp.idx 1, Exp.var 16 [Exp.idx 1]]] =
          [⟨Sum.inr FdhOwTy.op, Function.update (fdhOwOpened P qH m) (fdhOwSlot qH k) true⟩] := by
        simp [Exp.eval, Exp.evalList, Mem.env, Mem.write, Function.update_apply,
          IdxEnv.get, fdhOwLinkRF]
        erw [fdhOw_interp_opn P qH _ j k, fdhOwSlot_key]
      have hD : ∀ c, Exp.evalList (({ ((fdhOwLinkRF P qH m).write [j]
          [(16, (fdhOwSig P 0 qH).idxVal k)]) with cell := c } : Mem (fdhOwSig P 0 qH)).env
            [(1, j)])
          [Exp.app (Sum.inr FdhOwFn.at) [Exp.var 1 [], Exp.idx 1, Exp.var 16 [Exp.idx 1]]] =
          [⟨.inl .D, t (fdhOwSlot qH k)⟩] := fun c => by
        simp [Exp.eval, Exp.evalList, Mem.env, Mem.write, Function.update_apply,
          IdxEnv.get, fdhOwLinkRF_arr_1, h30]
        erw [fdhOw_interp_at P qH t j k, fdhOwSlot_key]
      simp only [findBind, Branches.vars, Branches.query, List.getElem?_cons_zero,
        Option.map_some, Option.getD_some, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
        List.map_nil, IdxEnv.vals]
      refine sim_readL (sim_writeL (sim_readR ρ (sim_setCellR (sim_readR ρ
        (sim_writeR ρ (sim_read ?_ (sim_pure _ ?_ rfl)))))))
      · simp only [List.map_cons, List.map_nil, hC, hD, List.headD_cons]
        simp [Exp.evalList, Exp.eval, Mem.env, Mem.write, Function.update_apply, IdxEnv.get, hv]
      · simp only [List.map_cons, List.map_nil, hC, hD, List.headD_cons, id]
        rw [fdhOwLinkRF_write_unseen P qH _ _ 24 _ (by simp), fdhOwLinkRF_write_16 P qH m j k h16,
          hE]
        simp only [Mem.write_cell]
    · simp only [Branches.query, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hbr
      subst hbr
      obtain ⟨k, rfl⟩ : ∃ k, vs = [k] := by
        rcases vs with _ | ⟨k, _ | ⟨_, _⟩⟩ <;> simp at hlen
        exact ⟨k, rfl⟩
      simp only [Branches.lowerAt, Body.lower]
      refine sim_readL (sim_writeL (sim_read ?_ (sim_pure _ ?_ rfl)))
      · have h21 := fdhOwLinkRF_arr_keep P qH m 21 (by simp [fdhOwLinkRChanged, fdhTabVar])
        have h15 := fdhOwLinkRF_arr_keep P qH m 15 (by simp [fdhOwLinkRChanged, fdhTabVar])
        simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.vals, IdxEnv.get, Mem.write, findBind,
          Branches.vars, Branches.query, Function.update_apply, h21, h15]
      · rw [fdhOwLinkRF_write_unseen P qH _ _ 23 _ (by simp)]
        exact fdhOwLinkRF_write_list P qH _ _ _ (by
          simp [findBind, Branches.vars, Branches.query, fdhOwLinkVars, fdhTabVar])
    · simp [Branches.query] at hbr

/-- The tail of the test oracle simulates itself through `fdhOwLinkRF`. -/
theorem fdhOwLinkR_sim_OTTail (ρ : ParamVal) (m : Mem (fdhOwSig P 0 qH))
    (ev : List ((fdhOwSig P 0 qH).EvName × List (Val (fdhOwSig P 0 qH)))) :
    Sim ρ (fdhOwLinkRF P qH) id ((fdhOwOTTail P qH).lower ρ []) ((fdhOwOTTail P qH).lower ρ [])
      (m, ev) (fdhOwLinkRF P qH m, ev) := by
  refine sim_find ?_ fun r hr => ?_
  · refine fdhOwLinkRF_find P qH ρ m _ _ ?_ ?_ ?_
    · intro br hbr
      simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
      subst hbr
      rfl
    · intro br hbr x hx
      simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
      subst hbr
      simp [Exp.occursList, Exp.occurs] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> decide
    · intro br hbr d hd
      simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
      subst hbr
      simp at hd
      subst hd
      simp [fdhOwLinkRChanged, fdhTabVar]
  rcases r with _ | ⟨i, vs⟩
  · refine sim_read ?_ (sim_event (sim_pure _ rfl rfl))
    simp [Exp.evalList, Exp.eval]
  · obtain ⟨br, hbr, -⟩ := FindQ.holds_of_mem_support (ρ := ρ) _ _ _ _ hr
    refine sim_write ?_
    rcases i with _ | i
    · obtain ⟨br', hbr', hlen⟩ := FindQ.length_of_mem_support (ρ := ρ) _ _ _ _ hr
      rw [hbr] at hbr'
      cases hbr'
      simp only [Branches.query, List.getElem?_cons_zero, Option.some.injEq] at hbr
      subst hbr
      obtain ⟨k, rfl⟩ : ∃ k, vs = [k] := by
        rcases vs with _ | ⟨k, _ | ⟨_, _⟩⟩ <;> simp at hlen
        exact ⟨k, rfl⟩
      exact sim_pure _ (fdhOwLinkRF_write_list P qH _ _ _ (by
        simp [findBind, Branches.vars, Branches.query, fdhOwLinkVars, fdhTabVar])) rfl
    · simp [Branches.query] at hbr

/-- **The test oracle**: after the write of its arguments, the body of the test oracle of the
eager form of game 14 and of the right plug simulate one another through `fdhOwLinkRF`, at a
memory holding the table, preimages of `22` read off the table at indices below `qH`, and indices
`16[j]` below `qH` with their openings, before the comparison. -/
theorem fdhOwLinkR_sim_OT (ρ : ParamVal) (m : Mem (fdhOwSig P 0 qH))
    (t : OwIdx 1 (qH + 1) → P.D)
    (h30 : m.arr fdhTabVar [] = some ⟨Sum.inr FdhOwTy.tab, t⟩)
    (h22 : ∀ ĩ v, m.arr 22 ĩ = some v →
      ∃ i, ĩ = [i] ∧ i < qH ∧ v = ⟨.inl .D, t (fdhOwSlot qH i)⟩)
    (h16 : ∀ ĩ v, m.arr 16 ĩ = some v → ∃ j k, ĩ = [j] ∧ j < ρ 1 ∧ k < qH ∧
      v = (fdhOwSig P 0 qH).idxVal k ∧ (m.arr 24 [j]).isSome)
    (h27 : m.arr 27 [] = none) :
    Sim ρ (fdhOwLinkRF P qH) id ((fdhOwOT14E P qH).lower ρ [])
      ((fdhOwOTR P qH).lower ρ []) (m, []) (fdhOwLinkRF P qH m, []) := by
  refine sim_find ?_ fun r hr => ?_
  · refine fdhOwLinkRF_find P qH ρ m _ _ ?_ ?_ ?_
    · intro br hbr
      simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
      subst hbr
      rfl
    · intro br hbr x hx
      simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
      subst hbr
      simp [Exp.occursList, Exp.occurs] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
    · intro br hbr d hd
      simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
      subst hbr
      simp at hd
      rcases hd with rfl | rfl <;> simp [fdhOwLinkRChanged, fdhTabVar]
  rcases r with _ | ⟨i, vs⟩
  · exact sim_pure _ rfl rfl
  · obtain ⟨br, hbr, hh⟩ := FindQ.holds_of_mem_support (ρ := ρ) _ _ _ _ hr
    obtain ⟨br', hbr', hlen⟩ := FindQ.length_of_mem_support (ρ := ρ) _ _ _ _ hr
    rw [hbr] at hbr'
    cases hbr'
    refine sim_write ?_
    rcases i with _ | i
    · simp only [Branches.query, List.getElem?_cons_zero, Option.some.injEq] at hbr
      subst hbr
      obtain ⟨k, rfl⟩ : ∃ k, vs = [k] := by
        rcases vs with _ | ⟨k, _ | ⟨_, _⟩⟩ <;> simp at hlen
        exact ⟨k, rfl⟩
      simp [FindBr.holds, Mem.env, findBind, Exp.evalList, Exp.eval, Mem.write,
        Function.update_apply, IdxEnv.vals] at hh
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hh.1.1
      obtain ⟨k', hk', hkq, rfl⟩ := h22 _ _ hv
      obtain rfl : k = k' := by simpa using hk'
      simp only [findBind, Branches.vars, Branches.query, List.getElem?_cons_zero,
        Option.map_some, Option.getD_some, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
        List.map_nil, IdxEnv.vals, Branches.lowerAt, Body.lower]
      refine sim_readL (sim_writeL (sim_readR ρ (sim_writeR ρ (sim_findL fun r hr => ?_))))
      simp only [List.map_nil]
      set m1 := m.write [] [(20, (fdhOwSig P 0 qH).idxVal k)] with hm1
      set v6 := (Exp.evalList (m1.env []) [Exp.var 6 []]).headD (fdhOwSig P 0 qH).dfltVal
      set aR := (Exp.evalList (((fdhOwLinkRF P qH m).write []
          [(20, (fdhOwSig P 0 qH).idxVal k)]).env [])
        [Exp.app (Sum.inr FdhOwFn.and)
          [Exp.app (Sum.inr FdhOwFn.opened) [Exp.cell 0, Exp.var 20 [], Exp.var 20 []],
          Exp.app (fdhOwB FdhCvFn.eq_D) [Exp.var 6 [], Exp.app (Sum.inr FdhOwFn.at) [Exp.var 1 [],
            Exp.var 20 [], Exp.var 20 []]]]]).headD (fdhOwSig P 0 qH).dfltVal with haR
      obtain ⟨b, hb⟩ : ∃ b, (fdhOwOeqE P qH).eval (m1.env []) = ⟨.inl .bool, b⟩ :=
        ⟨_, rfl⟩
      have hb' : (fdhOwSig P 0 qH).interp (fdhOwB FdhCvFn.eq_D)
          [(m.arr 6 []).getD (fdhOwSig P 0 qH).dfltVal,
           (fdhOwSig P 0 qH).interp (Sum.inr FdhOwFn.at)
            [(m.arr fdhTabVar []).getD (fdhOwSig P 0 qH).dfltVal, (fdhOwSig P 0 qH).idxVal k,
              (fdhOwSig P 0 qH).idxVal k]] = ⟨.inl .bool, b⟩ := by
        rw [← hb]
        simp [fdhOwOeqE, Exp.eval, Exp.evalList, Mem.env, hm1, Mem.write, Function.update_apply,
          fdhTabVar]
      have hb'' : (fdhOwSig P 0 qH).interp (fdhOwB FdhCvFn.eq_D)
          [(m.arr 6 []).getD (fdhOwSig P 0 qH).dfltVal, ⟨.inl .D, t (fdhOwSlot qH k)⟩] =
          ⟨.inl .bool, b⟩ := by
        rw [← hb', h30, Option.getD_some]
        erw [fdhOw_interp_at P qH t k k, fdhOwSlot_key]
      have hA : aR = ⟨.inl .bool, fdhOwOpened P qH m (fdhOwSlot qH k) && b⟩ := by
        rw [haR]
        simp [Exp.evalList, Exp.eval, Mem.env, Mem.write, Function.update_apply,
          fdhOwLinkRF_arr_1,
          fdhOwLinkRF_arr_keep P qH m 6 (by simp [fdhOwLinkRChanged, fdhTabVar])]
        erw [hb']
        simp only [fdhOwLinkRF, Function.update_self]
        erw [fdhOw_interp_opened P qH _ k k, fdhOwSlot_key, fdhOw_interp_and]
      have h27m : m1.arr 27 [] = none := by simp [hm1, Mem.write, h27]
      have hans1 : fdhOwAns P qH m1 = ⟨.inl .bool, false⟩ := by
        simp only [fdhOwAns, hb, h27m, Option.isSome_none]
        erw [fdhOw_interp_and]
        rfl
      have hm20 : (m1.arr 20 []).isSome := by simp [hm1, Mem.write]
      have hFm2 : fdhOwLinkRF P qH (m1.write [] [(26, v6)]) =
          ((fdhOwLinkRF P qH m).write [] [(20, (fdhOwSig P 0 qH).idxVal k)]).write []
            [(26, ⟨.inl .bool, false⟩)] := by
        rw [fdhOwLinkRF_write_unseen P qH _ _ 26 _ (by simp), hm1, fdhOwLinkRF_write_20, ← hm1,
          hans1]
      have hR26 : Exp.evalList ((((fdhOwLinkRF P qH m).write []
          [(20, (fdhOwSig P 0 qH).idxVal k)]).write [] [(26, aR)]).env []) [Exp.var 26 []] =
          [aR] := by
        simp [Exp.evalList, Exp.eval, Mem.env, Mem.write]
      have hft : (fdhOwSig P 0 qH).boolVal false ≠ (fdhOwSig P 0 qH).boolVal true := by
        intro h
        simp only [CvSig.boolVal, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
        exact Bool.false_ne_true h
      rcases r with _ | ⟨jj, vs'⟩
      · have hop : fdhOwOpened P qH m (fdhOwSlot qH k) = false := by
          by_contra hc
          obtain ⟨j, hj, h16j, h24j⟩ :=
            (fdhOwOpened_slot_iff P qH ρ m k hkq h16).1 (by simpa using hc)
          have hf := FindQ.fails_of_none_mem_support (ρ := ρ) _ _ _ hr _ (List.mem_singleton_self _)
            [j]
            (by simp [tuples, hj])
          simp [FindBr.holds, Mem.env, findBind, Exp.evalList, Exp.eval, Mem.write,
            Function.update_apply, IdxEnv.vals, hm1, h16j, h24j] at hf
          refine hf ?_
          erw [fdhOw_interp_eq_idx P qH k k]
          simp only [decide_true]
          rfl
        have hRv : aR = ⟨.inl .bool, false⟩ := by rw [hA, hop]; rfl
        refine sim_read ?_ ?_
        · rw [hR26, hRv]
          rfl
        · have hL : (Exp.evalList ((m1.write [] [(26, v6)]).env [])
              [Exp.app (fdhOwB FdhCvFn.cfalse) []]).headD (fdhOwSig P 0 qH).dfltVal =
              (fdhOwSig P 0 qH).boolVal false := rfl
          simp only [hL, hft, ↓reduceIte]
          exact sim_pure _ (by rw [hFm2, ← hRv]; rfl) rfl
      · obtain ⟨br, hbr, hh⟩ := FindQ.holds_of_mem_support (ρ := ρ) _ _ _ _ hr
        obtain ⟨br', hbr', hlen⟩ := FindQ.length_of_mem_support (ρ := ρ) _ _ _ _ hr
        rw [hbr] at hbr'
        cases hbr'
        rcases jj with _ | jj
        · simp only [List.getElem?_cons_zero, Option.some.injEq] at hbr
          subst hbr
          obtain ⟨j, rfl⟩ : ∃ j, vs' = [j] := by
            rcases vs' with _ | ⟨j, _ | ⟨_, _⟩⟩ <;> simp at hlen
            exact ⟨j, rfl⟩
          simp [FindBr.holds, Mem.env, findBind, Exp.evalList, Exp.eval, Mem.write,
            Function.update_apply, IdxEnv.vals, hm1] at hh
          obtain ⟨v, hv16⟩ := Option.isSome_iff_exists.1 hh.1.2
          obtain ⟨j', k'', hj', hjr, -, rfl, h24j⟩ := h16 _ _ hv16
          obtain rfl : j = j' := by simpa using hj'
          have hkk : k = k'' := by
            have h2 := hh.2
            rw [hv16, Option.getD_some] at h2
            erw [fdhOw_interp_eq_idx P qH k k''] at h2
            exact of_decide_eq_true (eq_of_heq (Sigma.mk.inj h2).2)
          subst hkk
          have hop : fdhOwOpened P qH m (fdhOwSlot qH k) = true :=
            (fdhOwOpened_slot_iff P qH ρ m k hkq h16).2 ⟨j, hjr, hv16, h24j⟩
          have hRv : aR = ⟨.inl .bool, b⟩ := by rw [hA, hop]; rfl
          have hm26 : ((m1.write [] [(26, v6)]).arr 20 []).isSome := by
            simp [hm1, Mem.write]
          have hO3 : (fdhOwOeqE P qH).eval
              (((m1.write [] [(26, v6)]).write [] [(27, (fdhOwSig P 0 qH).idxVal j)]).env []) =
              (fdhOwOeqE P qH).eval (m1.env []) := by
            simp [fdhOwOeqE, Exp.eval, Exp.evalList, Mem.env, Mem.write, Function.update_apply,
              fdhTabVar]
          have hans3 : fdhOwAns P qH ((m1.write [] [(26, v6)]).write []
              [(27, (fdhOwSig P 0 qH).idxVal j)]) = ⟨.inl .bool, b⟩ := by
            simp only [fdhOwAns, hO3, hb]
            have h27' : (((m1.write [] [(26, v6)]).write [] [(27, (fdhOwSig P 0 qH).idxVal j)]).arr
                27 []).isSome = true := by simp [Mem.write]
            rw [h27']
            erw [fdhOw_interp_and]
            rfl
          have hF3 : fdhOwLinkRF P qH ((m1.write [] [(26, v6)]).write []
              [(27, (fdhOwSig P 0 qH).idxVal j)]) =
              ((fdhOwLinkRF P qH m).write [] [(20, (fdhOwSig P 0 qH).idxVal k)]).write []
                [(26, aR)] := by
            rw [fdhOwLinkRF_write_27 P qH _ _ hm26, hFm2, fdhOw_write_write, hans3, hRv]
          simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some,
            List.zip_cons_cons, Branches.lowerAt, Body.lower]
          refine sim_writeL (sim_read ?_ ?_)
          · rw [hR26, hRv]
            simp [Exp.evalList, Exp.eval, Mem.env, Mem.write, Function.update_apply, hm1]
            have hv6 : v6 = (m.arr 6 []).getD (fdhOwSig P 0 qH).dfltVal := by
              simp [v6, Exp.evalList, Exp.eval, Mem.env, hm1, Mem.write]
            rw [hv, Option.getD_some, hv6]
            exact hb''.symm
          · split
            · rw [← hF3]
              exact fdhOwLinkR_sim_OTTail P qH ρ _ []
            · exact sim_pure _ hF3 rfl
        · simp at hbr
    · simp [Branches.query] at hbr

/-- **The first activation**: the call of the initial oracle of the eager form of game 14, which
draws the table and the seed, and the call of the initial oracle of the right plug, which draws
the key pairs and the table, simulate one another through `fdhOwLinkRF`. -/
theorem fdhOwLinkR_sim_Ogen (qS : ℕ) (ρ : ParamVal) (vs : List (Val (fdhOwSig P 0 qH))) :
    Sim ρ (fdhOwLinkRF P qH) id
      ((fdhCvG₁₄E P qH qS).callProg ρ false [] [] vs (fdhOwOgen14E P qH))
      (((((fdhCvG₁₄E P qH qS).mapBody (fdhOwLinkRT P qH)).withInit
        (owInit (fdhOwSyms P 0 qH))).withCells
          [(0, Sum.inr FdhOwTy.op, .app (Sum.inr FdhOwFn.empty) [])]).callProg
          ρ false [] [] vs (fdhOwOgenD P qH))
      ((fdhCvG₁₄E P qH qS).initMem, []) (fdhOwLinkRF P qH (fdhCvG₁₄E P qH qS).initMem, []) := by
  set M := fdhOwLinkRF P qH (fdhCvG₁₄E P qH qS).initMem with hM
  have hL : runL ρ ((fdhCvG₁₄E P qH qS).callProg ρ false [] [] vs (fdhOwOgen14E P qH))
      ((fdhCvG₁₄E P qH qS).initMem, []) =
      ((fdhOwSig P 0 qH).dist (Sum.inr FdhOwTy.tab)).bind fun t =>
        ((fdhOwSig P 0 qH).dist (.inl .seed)).bind fun sd =>
          PMF.pure (((.ret (Exp.evalList ((((((fdhCvG₁₄E P qH qS).initMem.write []
            [(fdhTabVar, ⟨Sum.inr FdhOwTy.tab, t⟩)]).write [] []).write []
            [(1, ⟨.inl .seed, sd⟩)])).env []) [fdhOwPk14E P qH]), some 1),
            ((((fdhCvG₁₄E P qH qS).initMem.write []
              [(fdhTabVar, ⟨Sum.inr FdhOwTy.tab, t⟩)]).write []
              []).write [] [(1, ⟨.inl .seed, sd⟩)], [])), ()) := rfl
  have hR : runL ρ (((((fdhCvG₁₄E P qH qS).mapBody (fdhOwLinkRT P qH)).withInit
        (owInit (fdhOwSyms P 0 qH))).withCells
          [(0, Sum.inr FdhOwTy.op, .app (Sum.inr FdhOwFn.empty) [])]).callProg
          ρ false [] [] vs (fdhOwOgenD P qH)) (M, []) =
      ((fdhOwSig P 0 qH).dist (Sum.inr FdhOwTy.ks)).bind fun k =>
        ((fdhOwSig P 0 qH).dist (Sum.inr FdhOwTy.tab)).bind fun t =>
          PMF.pure (((.ret (Exp.evalList ((((((M.write []
            [(0, ⟨Sum.inr FdhOwTy.ks, k⟩)]).write []
            [(1, ⟨Sum.inr FdhOwTy.tab, t⟩)]).write [] []).write []
            [(8, (Exp.evalList ((((M.write []
            [(0, ⟨Sum.inr FdhOwTy.ks, k⟩)]).write []
            [(1, ⟨Sum.inr FdhOwTy.tab, t⟩)]).write [] []).env [])
            [.app (Sum.inr FdhOwFn.pkAt) [.var 0 [], .app (Sum.inr FdhOwFn.idx0) []]]).headD
              (fdhOwSig P 0 qH).dfltVal)])).env []) [.var 8 []]), some 1),
            (((((M.write []
            [(0, ⟨Sum.inr FdhOwTy.ks, k⟩)]).write []
            [(1, ⟨Sum.inr FdhOwTy.tab, t⟩)]).write [] []).write []
            [(8, (Exp.evalList ((((M.write []
            [(0, ⟨Sum.inr FdhOwTy.ks, k⟩)]).write []
            [(1, ⟨Sum.inr FdhOwTy.tab, t⟩)]).write [] []).env [])
            [.app (Sum.inr FdhOwFn.pkAt) [.var 0 [], .app (Sum.inr FdhOwFn.idx0) []]]).headD
              (fdhOwSig P 0 qH).dfltVal)]), [])), ()) := rfl
  have hks : (fdhOwSig P 0 qH).dist (Sum.inr FdhOwTy.ks) =
      ((fdhOwSig P 0 qH).dist (.inl .seed)).map fun sd =>
        (show (fdhOwSig P 0 qH).Car (Sum.inr FdhOwTy.ks) from
          fun _ => (P.pkgen sd, P.skgen sd)) := by
    change (PMF.piFin fun _ => (fdhTdp P).keygen) = (PMF.uniformFintype P.seed).map _
    simp only [PMF.piFin, fdhTdp, PMF.pure_bind]
    rw [PMF.bind_map, ← PMF.bind_pure_comp]
    refine congrArg _ (funext fun sd => congrArg _ (funext fun i => ?_))
    fin_cases i
    rfl
  unfold Sim
  erw [hL, hR]
  rw [hks]
  simp only [PMF.map_bind, PMF.pure_map]
  rw [PMF.bind_comm]
  erw [PMF.bind_map]
  refine congrArg _ (funext fun sd => congrArg _ (funext fun t => ?_))
  congr 1
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)
  · simp only [Exp.evalList, Exp.eval, Mem.env]
    simp [Mem.write, fdhOw_interp_idx0, fdhOw_interp_pkAt, hM, fdhOwLinkRF, fdhOwLinkF,
      fdhOwSeed, Pkg.initMem]
    exact fdhOwPrimed_interp_pkgen P qH sd
  · clear hL hR hks
    clear_value M
    subst hM
    dsimp only
    set Lf := (((fdhCvG₁₄E P qH qS).initMem.write [] [(fdhTabVar, ⟨Sum.inr FdhOwTy.tab, t⟩)]).write
      [] []).write [] [(1, ⟨.inl .seed, sd⟩)] with hLf
    have hs : fdhOwSeed P qH Lf = some sd := by
      simp [hLf, fdhOwSeed, Mem.write, fdhTabVar]
      rfl
    have hF : ∀ y, y ≠ 0 → y ≠ 1 → y ≠ 8 → y ≠ 22 → y ≠ 24 → y ≠ 26 → y ≠ fdhTabVar →
        (fdhOwLinkF P qH Lf).arr y = Lf.arr y := fun y h0 h1 h8 h22 h24 h26 h30 => by
      funext w
      simp [fdhOwLinkF, h0, h1, h8, h22, h24, h26, h30]
    refine Mem.ext_fields (funext fun x => funext fun w => ?_) ?_ (by simp [fdhOwLinkRF, hLf])
    · by_cases hx : x ∈ [23, 25, 26, 27]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;>
          simp [fdhOwLinkRF, hLf, Mem.write, Pkg.initMem, fdhTabVar]
      rw [fdhOwLinkRF_arr_of_ne P qH Lf x hx]
      by_cases h0 : x = 0
      · subst h0
        simp only [fdhOwLinkF, hs, ↓reduceIte]
        by_cases hw : w = []
        · subst hw
          simp [Mem.write]
          rfl
        · simp [Mem.write, hw, fdhOwLinkRF, fdhOwLinkF, Pkg.initMem]
      by_cases h1 : x = 1
      · subst h1
        simp only [fdhOwLinkF, show (1 : Var) ≠ 0 by decide, ↓reduceIte]
        by_cases hw : w = []
        · subst hw
          simp [Mem.write, hLf, fdhTabVar]
        · simp [Mem.write, hw, hLf, fdhOwLinkRF, fdhOwLinkF, Pkg.initMem, fdhTabVar]
      by_cases h8 : x = 8
      · subst h8
        simp only [fdhOwLinkF, hs, show (8 : Var) ≠ 0 by decide, show (8 : Var) ≠ 1 by decide,
          ↓reduceIte]
        by_cases hw : w = []
        · subst hw
          simp [Mem.write, Exp.evalList, Exp.eval, Mem.env]
          erw [fdhOw_interp_idx0, fdhOw_interp_pkAt]
          rfl
        · simp [Mem.write, hw, fdhOwLinkRF, fdhOwLinkF, Pkg.initMem]
      have hR : ∀ (M : Mem (fdhOwSig P 0 qH)) (bs : List (Var × Val (fdhOwSig P 0 qH))),
          (∀ b ∈ bs, b.1 ∈ [0, 1, 8]) → (M.write [] bs).arr x = M.arr x := fun M bs hb =>
        Mem.write_arr_eq_of_not_mem _ _ _ _ fun hm => by
          obtain ⟨b, hb', hbx⟩ := List.mem_map.1 hm
          have := hb b hb'
          rw [hbx] at this
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this
          tauto
      simp only [id]
      rw [hR _ _ (by simp), hR _ _ (by simp), hR _ _ (by simp), hR _ _ (by simp),
        fdhOwLinkRF_arr_of_ne P qH _ x hx]
      simp [fdhOwLinkF, hLf, Mem.write, Pkg.initMem, h0, h1, h8, fdhTabVar, fdhOwSeed]
      split_ifs <;> simp [*]
    · simp only [id, Mem.write_cell]
      simp only [fdhOwLinkRF]
      rw [fdhOwOpened_congr P qH (m := (fdhCvG₁₄E P qH qS).initMem) (m' := Lf) (by
        funext w
        simp [hLf, Mem.write, Pkg.initMem, fdhTabVar])]
      simp [hLf]

/-- **The calls of the eager form of game 14 and of the right plug simulate one another** at an
unused instance, on the invariant `fdhOwLinkRInv`. -/
theorem fdhOwLinkR_step (qS : ℕ) (ρ : ParamVal) (st : DenSt (fdhOwSig P 0 qH))
    (used : (o : (fdhCvIface P qH qS).Orc) → (fdhCvIface P qH qS).Idx o → Bool)
    (o : (fdhCvIface P qH qS).Orc) (i : (fdhCvIface P qH qS).Idx o)
    (a : (fdhCvIface P qH qS).Arg o) (ι : IdxEnv) (xs : List (Var × (fdhOwSig P 0 qH).Ty))
    (b : Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH)))
    (hinv : fdhOwLinkRInv P qH qS ρ st used) (hu : used o i = false)
    (hi : (fdhCvG₁₄E P qH qS).inst? ρ st.avail o ((fdhOwEnc P 0 qH qH qS).idx o i) =
      some (ι, xs, b)) :
    Sim ρ (fdhOwLinkRF P qH) id
      ((fdhCvG₁₄E P qH qS).callProg ρ st.started ι xs ((fdhOwEnc P 0 qH qH qS).arg o a) b)
      (((((fdhCvG₁₄E P qH qS).mapBody (fdhOwLinkRT P qH)).withInit
        (owInit (fdhOwSyms P 0 qH))).withCells
          [(0, Sum.inr FdhOwTy.op, .app (Sum.inr FdhOwFn.empty) [])]).callProg
          ρ st.started ι xs ((fdhOwEnc P 0 qH qH qS).arg o a) (fdhOwLinkRT P qH b))
      (st.mem, []) (fdhOwLinkRF P qH st.mem, []) := by
  obtain ⟨hwf, hpre, hpost, hOS, hOT⟩ := hinv
  have hstart : o ≠ FdhCvOrc.Ogen → st.started = true := fun ho => by
    cases h : st.started
    · obtain ⟨-, hav⟩ := hpre h
      rw [hav, fdhCvG₁₄E_inst_init P qH qS ρ o _ ho] at hi
      cases hi
    · rfl
  cases o with
  | Ogen =>
    have hs : st.started = false := by
      cases h : st.started
      · rfl
      · exact absurd ((hpost h).1 i) (by simp [hu])
    obtain ⟨hm, -⟩ := hpre hs
    have he := fdhCvG₁₄E_inst_Ogen P qH qS ρ hwf hi
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rw [hs, hm, fdhOwLinkRT_Ogen]
    exact fdhOwLinkR_sim_Ogen P qH qS ρ _
  | OH =>
    have hs := hstart (fun h => by cases h)
    obtain ⟨t, sd, h30, h1, h22, -⟩ := (hpost hs).2
    have he := fdhCvG₁₄E_inst_OH P qH qS ρ hwf _ hi
    cases he
    rw [hs, fdhOwLinkRT_OH]
    refine sim_write ?_
    have hx : ∀ x, x ≠ 2 → (st.mem.write (IdxEnv.vals [(0, (i : Fin qH).val)])
        ((List.map Prod.fst
            [(2, (Sum.inl FdhCvTy.bitstring : (fdhOwSig P 0 qH).Ty))]).zip
          ((fdhOwEnc P 0 qH qH qS).arg FdhCvOrc.OH a))).arr x = st.mem.arr x := fun x hx =>
      Mem.write_arr_eq_of_not_mem _ _ _ _ (by
        intro h
        simp only [List.map_cons, List.map_nil, List.mem_map] at h
        obtain ⟨p, hp, rfl⟩ := h
        exact hx (List.mem_singleton.1 (List.of_mem_zip hp).1))
    rw [← fdhOwLinkRF_write_list P qH _ _ st.mem (by
      intro b hb
      obtain ⟨p, hp, hpb⟩ := List.mem_map.1 (List.of_mem_zip hb).1
      rw [List.mem_singleton.1 hp] at hpb
      rw [← hpb]
      simp [fdhOwLinkVars, fdhTabVar])]
    exact fdhOwLinkR_sim_OH P qH ρ _ _ t sd ((congrFun (hx fdhTabVar (by decide)) []).trans h30)
      ((congrFun (hx 1 (by decide)) []).trans h1)
      fun ĩ v h => by
        obtain ⟨k, hk, -, hv⟩ := h22 ĩ v ((congrFun (hx 22 (by decide)) ĩ).symm.trans h)
        exact ⟨k, hk, hv⟩
  | OS =>
    have hs := hstart (fun h => by cases h)
    obtain ⟨t, sd, h30, h1, h22, -⟩ := (hpost hs).2
    have h16 := hOS i hu
    obtain ⟨he, -⟩ := fdhCvG₁₄E_inst_OS P qH qS ρ hwf _ hi
    cases he
    rw [hs, fdhOwLinkRT_OS]
    refine sim_write ?_
    have hx : ∀ x, x ≠ 3 → (st.mem.write (IdxEnv.vals [(1, (i : Fin qS).val)])
        ((List.map Prod.fst
            [(3, (Sum.inl FdhCvTy.bitstring : (fdhOwSig P 0 qH).Ty))]).zip
          ((fdhOwEnc P 0 qH qH qS).arg FdhCvOrc.OS a))).arr x = st.mem.arr x := fun x hx =>
      Mem.write_arr_eq_of_not_mem _ _ _ _ (by
        intro h
        simp only [List.map_cons, List.map_nil, List.mem_map] at h
        obtain ⟨p, hp, rfl⟩ := h
        exact hx (List.mem_singleton.1 (List.of_mem_zip hp).1))
    rw [← fdhOwLinkRF_write_list P qH _ _ st.mem (by
      intro b hb
      obtain ⟨p, hp, hpb⟩ := List.mem_map.1 (List.of_mem_zip hb).1
      rw [List.mem_singleton.1 hp] at hpb
      rw [← hpb]
      simp [fdhOwLinkVars, fdhTabVar])]
    exact fdhOwLinkR_sim_OS P qH ρ _ _ t ((congrFun (hx fdhTabVar (by decide)) []).trans h30)
      (fun ĩ v h => by
        obtain ⟨k, hk, -, hv⟩ := h22 ĩ v ((congrFun (hx 22 (by decide)) ĩ).symm.trans h)
        exact ⟨k, hk, hv⟩)
      ((congrFun (hx 16 (by decide)) _).trans h16)
  | OT =>
    have hs := hstart (fun h => by cases h)
    obtain ⟨t, sd, h30, h1, h22, h16⟩ := (hpost hs).2
    obtain ⟨h20, h27⟩ := hOT i hu
    have he := fdhCvG₁₄E_inst_OT P qH qS ρ hwf hi
    cases he
    rw [hs, fdhOwLinkRT_OT]
    refine sim_write ?_
    have hargs : ∀ m : Mem (fdhOwSig P 0 qH), m.arr 20 [] = none →
        fdhOwLinkRF P qH (m.write (IdxEnv.vals []) ((List.map Prod.fst
          ([(5, .inl FdhCvTy.bitstring), (6, .inl FdhCvTy.D)] :
            List (ℕ × (fdhOwSig P 0 qH).Ty))).zip
            ((fdhOwEnc P 0 qH qH qS).arg FdhCvOrc.OT a))) =
        (fdhOwLinkRF P qH m).write (IdxEnv.vals []) ((List.map Prod.fst
          ([(5, .inl FdhCvTy.bitstring), (6, .inl FdhCvTy.D)] :
            List (ℕ × (fdhOwSig P 0 qH).Ty))).zip
            ((fdhOwEnc P 0 qH qH qS).arg FdhCvOrc.OT a)) := fun m hm => by
      have e : ∀ m' : Mem (fdhOwSig P 0 qH), m'.write (IdxEnv.vals []) ((List.map Prod.fst
          ([(5, .inl FdhCvTy.bitstring), (6, .inl FdhCvTy.D)] :
            List (ℕ × (fdhOwSig P 0 qH).Ty))).zip
            ((fdhOwEnc P 0 qH qH qS).arg FdhCvOrc.OT a)) =
          (m'.write [] [(5,
              (fdhCvPrim P).extV (fdhOwExt P 0 qH) ⟨FdhCvTy.bitstring, a.1⟩)]).write []
            [(6, (fdhCvPrim P).extV (fdhOwExt P 0 qH) ⟨FdhCvTy.D, a.2⟩)] := fun _ => rfl
      rw [e, e, fdhOwLinkRF_write_6 P qH _ _ _ (by
          rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simp)]; exact hm),
        fdhOwLinkRF_write_list P qH _ _ _ (by simp [fdhOwLinkVars, fdhTabVar])]
    have hx : ∀ x, x ≠ 5 → x ≠ 6 → (st.mem.write (IdxEnv.vals []) ((List.map Prod.fst
          ([(5, .inl FdhCvTy.bitstring), (6, .inl FdhCvTy.D)] :
            List (ℕ × (fdhOwSig P 0 qH).Ty))).zip
            ((fdhOwEnc P 0 qH qH qS).arg FdhCvOrc.OT a))).arr x = st.mem.arr x :=
      fun x h5 h6 => by
        change ((st.mem.write [] [(5,
              (fdhCvPrim P).extV (fdhOwExt P 0 qH) ⟨FdhCvTy.bitstring, a.1⟩)]).write []
            [(6, (fdhCvPrim P).extV (fdhOwExt P 0 qH) ⟨FdhCvTy.D, a.2⟩)]).arr x = _
        rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using h6),
          Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using h5)]
    dsimp only
    erw [← hargs st.mem h20]
    exact fdhOwLinkR_sim_OT P qH ρ _ t
      ((congrFun (hx fdhTabVar (by decide) (by decide)) []).trans h30)
      (fun ĩ v h => h22 ĩ v ((congrFun (hx 22 (by decide) (by decide)) ĩ).symm.trans h))
      (fun ĩ v h => by
        obtain ⟨j, k, hj, hjr, hk, hv, h24⟩ :=
          h16 ĩ v ((congrFun (hx 16 (by decide) (by decide)) ĩ).symm.trans h)
        exact ⟨j, k, hj, hjr, hk, hv,
          (congrArg Option.isSome (congrFun (hx 24 (by decide) (by decide)) [j])).trans h24⟩)
      ((congrFun (hx 27 (by decide) (by decide)) []).trans h27)

/-- The variables the hash oracle of the eager form of game 14 defines. -/
theorem fdhOwOH14E_defs : (fdhOwOH14E P qH).defs = [13, 10, 22] := rfl

/-- The variables the signing oracle of the eager form of game 14 defines. -/
theorem fdhOwOS14E_defs : (fdhOwOS14E P qH).defs = [16, 24, 15, 23, 21, 25] := rfl

/-- The variables the test oracle of the eager form of game 14 defines. -/
theorem fdhOwOT14E_defs : (fdhOwOT14E P qH).defs = [20, 26, 27, 7, 7] := rfl

/-- **A call of the hash oracle of the eager form of game 14 writes a preimage read off the
table**: after the run of its body at the instance `i`, the entry `22[i]` is unchanged or the
entry of the table at the slot of `i`. -/
theorem fdhOwOH14E_run_22 (ρ : ParamVal) (m : Mem (fdhOwSig P 0 qH)) (i : ℕ)
    (ev : List ((fdhOwSig P 0 qH).EvName × List (Val (fdhOwSig P 0 qH))))
    (t : OwIdx 1 (qH + 1) → P.D) (h30 : m.arr fdhTabVar [] = some ⟨Sum.inr FdhOwTy.tab, t⟩)
    {o : Out (fdhOwSig P 0 qH)} {s' : HSt (fdhOwSig P 0 qH)}
    (hr : (Prog.run (memH ρ) ((fdhOwOH14E P qH).lower ρ [(0, i)]) (m, ev)).Returns (o, s')) :
    s'.1.arr 22 [i] = m.arr 22 [i] ∨
      s'.1.arr 22 [i] = some ⟨.inl .D, t (fdhOwSlot qH i)⟩ := by
  simp only [fdhOwOH14E, Body.lower, Prog.run, memH, OracleAdv.bind,
    OracleAdv.returns_rand_iff] at hr
  obtain ⟨b, -, hb⟩ := hr
  rcases b with _ | ⟨j, vs⟩
  · right
    simp only [Prog.run, memH, OracleAdv.bind, OracleAdv.returns_ret_iff] at hb
    erw [fdhOwAt_evalList P qH m t h30 i] at hb
    obtain ⟨-, rfl⟩ := Prod.mk.inj hb
    simp [Mem.write, IdxEnv.vals]
  · left
    rcases j with _ | _ | j <;>
      simp only [Branches.lowerAt, Body.lower, Prog.run, memH, OracleAdv.bind,
        OracleAdv.returns_ret_iff] at hb <;>
      obtain ⟨-, rfl⟩ := Prod.mk.inj hb <;>
      exact congrFun (Mem.write_arr_eq_of_not_mem _ _ _ _ (by
        first
        | (simp [findBind, Branches.vars, Branches.query]; done)
        | (simp [findBind, Branches.vars, Branches.query]
           intro x y h
           rcases vs with _ | ⟨_, _⟩ <;> simp_all))) [i]

/-- **A call of the signing oracle of the eager form of game 14 opens at most its own instance**:
after the run of its body at the instance `j`, the entries `16[j]` and `24[j]` are unchanged, or
`16[j]` is the index of a defined preimage `22[k]` and `24[j]` is defined. -/
theorem fdhOwOS14E_run (ρ : ParamVal) (m : Mem (fdhOwSig P 0 qH)) (j : ℕ)
    (ev : List ((fdhOwSig P 0 qH).EvName × List (Val (fdhOwSig P 0 qH))))
    {o : Out (fdhOwSig P 0 qH)} {s' : HSt (fdhOwSig P 0 qH)}
    (hr : (Prog.run (memH ρ) ((fdhOwOS14E P qH).lower ρ [(1, j)]) (m, ev)).Returns (o, s')) :
    (s'.1.arr 16 [j] = m.arr 16 [j] ∧ s'.1.arr 24 [j] = m.arr 24 [j]) ∨
      ∃ k, s'.1.arr 16 [j] = some ((fdhOwSig P 0 qH).idxVal k) ∧ (m.arr 22 [k]).isSome ∧
        (s'.1.arr 24 [j]).isSome := by
  simp only [fdhOwOS14E, Body.lower, Prog.run, memH, OracleAdv.bind,
    OracleAdv.returns_rand_iff] at hr
  obtain ⟨b, hb', hb⟩ := hr
  rcases b with _ | ⟨jj, vs⟩
  · left
    simp only [Prog.run, memH, OracleAdv.bind, OracleAdv.returns_rand_iff,
      OracleAdv.returns_ret_iff] at hb
    obtain ⟨x, -, hb⟩ := hb
    obtain ⟨-, rfl⟩ := Prod.mk.inj hb
    simp [Mem.write, IdxEnv.vals]
  · obtain ⟨br, hbr, hh⟩ := FindQ.holds_of_mem_support (ρ := ρ) _ _ _ _ hb'
    obtain ⟨br', hbr', hlen⟩ := FindQ.length_of_mem_support (ρ := ρ) _ _ _ _ hb'
    rw [hbr] at hbr'
    cases hbr'
    rcases jj with _ | _ | jj
    · right
      simp only [Branches.query, List.getElem?_cons_zero, Option.some.injEq] at hbr
      subst hbr
      obtain ⟨k, rfl⟩ : ∃ k, vs = [k] := by
        rcases vs with _ | ⟨k, _ | ⟨_, _⟩⟩ <;> simp at hlen
        exact ⟨k, rfl⟩
      simp [FindBr.holds, Mem.env, findBind, Exp.evalList, Exp.eval, Mem.write,
        Function.update_apply, IdxEnv.vals, IdxEnv.get] at hh
      simp only [Branches.lowerAt, Body.lower, Prog.run, memH, OracleAdv.bind,
        OracleAdv.returns_ret_iff] at hb
      obtain ⟨-, rfl⟩ := Prod.mk.inj hb
      refine ⟨k, ?_, hh.1.1, ?_⟩ <;>
        simp [Mem.write, IdxEnv.vals, findBind, Branches.vars, Branches.query]
    · left
      simp only [Branches.query, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hbr
      subst hbr
      simp only [Branches.lowerAt, Body.lower, Prog.run, memH, OracleAdv.bind,
        OracleAdv.returns_ret_iff] at hb
      obtain ⟨-, rfl⟩ := Prod.mk.inj hb
      rcases vs with _ | ⟨k, _ | ⟨_, _⟩⟩ <;>
        simp [Mem.write, IdxEnv.vals, findBind, Branches.vars, Branches.query]
    · simp [Branches.query] at hbr

/-- A call program at a started state is the write of the arguments followed by the body. -/
theorem fdhCvG₁₄E_callProg_started (qS : ℕ) (ρ : ParamVal) (m : Mem (fdhOwSig P 0 qH))
    (ι : IdxEnv) (xs : List (Var × (fdhOwSig P 0 qH).Ty)) (vs : List (Val (fdhOwSig P 0 qH)))
    (b : Body (fdhOwSig P 0 qH) (ImpSig.empty (fdhOwSig P 0 qH)))
    {y : Out (fdhOwSig P 0 qH) × HSt (fdhOwSig P 0 qH)}
    (hy : (Prog.run (memH ρ) ((fdhCvG₁₄E P qH qS).callProg ρ true ι xs vs b) (m, [])).Returns y) :
    (Prog.run (memH ρ) (b.lower ρ ι) (m.write ι.vals ((xs.map Prod.fst).zip vs), [])).Returns y :=
  hy

/-- **The first activation of the eager form of game 14** ends in the initial memory with a table
and a seed drawn. -/
theorem fdhCvG₁₄E_callProg_Ogen (qS : ℕ) (ρ : ParamVal) (vs : List (Val (fdhOwSig P 0 qH)))
    {y : Out (fdhOwSig P 0 qH) × HSt (fdhOwSig P 0 qH)}
    (hy : (Prog.run (memH ρ) ((fdhCvG₁₄E P qH qS).callProg ρ false [] [] vs (fdhOwOgen14E P qH))
      ((fdhCvG₁₄E P qH qS).initMem, [])).Returns y) :
    ∃ (t : OwIdx 1 (qH + 1) → P.D) (sd : P.seed), y.2.1 =
      (((fdhCvG₁₄E P qH qS).initMem.write []
        [(fdhTabVar, ⟨Sum.inr FdhOwTy.tab, t⟩)]).write [] []).write
        [] [(1, ⟨.inl .seed, sd⟩)] := by
  have e : (fdhCvG₁₄E P qH qS).callProg ρ false [] [] vs (fdhOwOgen14E P qH) =
      .liftBind (.sample (Sum.inr FdhOwTy.tab)) fun t =>
        .liftBind (.write [] [(fdhTabVar, ⟨Sum.inr FdhOwTy.tab, t⟩)]) fun _ =>
          .liftBind (.write [] []) fun _ =>
            .liftBind (.sample (.inl .seed)) fun sd =>
              .liftBind (.write [] [(1, ⟨.inl .seed, sd⟩)]) fun _ =>
                .liftBind (.read [fdhOwPk14E P qH] []) fun vs' => .pure (.ret vs', some 1) := rfl
  rw [e] at hy
  simp only [Prog.run, memH, OracleAdv.returns_bind_iff, OracleAdv.returns_rand_iff,
    OracleAdv.returns_ret_iff] at hy
  obtain ⟨_, ⟨t, -, rfl⟩, _, rfl, _, rfl, _, ⟨sd, -, rfl⟩, _, rfl, _, rfl, rfl⟩ := hy
  exact ⟨t, sd, rfl⟩

/-- **The calls of the eager form of game 14 keep the invariant `fdhOwLinkRInv`** once the called
instance is marked used. -/
theorem fdhOwLinkR_keep (qS : ℕ) (ρ : ParamVal) (st : DenSt (fdhOwSig P 0 qH))
    (used : (o : (fdhCvIface P qH qS).Orc) → (fdhCvIface P qH qS).Idx o → Bool)
    (o : (fdhCvIface P qH qS).Orc) (i : (fdhCvIface P qH qS).Idx o)
    (a : (fdhCvIface P qH qS).Arg o)
    (r : ((fdhCvG₁₄E P qH qS).den ρ (fdhOwEnc P 0 qH qH qS)).State ×
      CvRet ((fdhCvIface P qH qS).Res o) × List (fdhCvIface P qH qS).Ev)
    (hinv : fdhOwLinkRInv P qH qS ρ st used) (hu : used o i = false)
    (hr : (((fdhCvG₁₄E P qH qS).den ρ (fdhOwEnc P 0 qH qH qS)).body st o i a).Returns r) :
    fdhOwLinkRInv P qH qS ρ r.1 (Function.update used o (Function.update (used o) i true)) := by
  obtain ⟨hwf, hpre, hpost, hOS, hOT⟩ := hinv
  have hback : ∀ o' i', Function.update used o (Function.update (used o) i true) o' i' = false →
      used o' i' = false := fun o' i' h => by
    cases h' : used o' i'
    · rfl
    · rw [used_update_of h'] at h
      cases h
  cases hi : (fdhCvG₁₄E P qH qS).inst? ρ st.avail o ((fdhOwEnc P 0 qH qH qS).idx o i) with
  | none =>
    simp only [Pkg.den, hi] at hr
    have hr' := (OracleAdv.returns_ret_iff _ _).1 hr
    subst hr'
    exact ⟨hwf, hpre, fun hs => ⟨fun i' => used_update_of ((hpost hs).1 i'), (hpost hs).2⟩,
      fun j hj => hOS j (hback _ _ hj), fun i' hi' => hOT i' (hback _ _ hi')⟩
  | some x =>
    obtain ⟨ι, xs, b⟩ := x
    simp only [Pkg.den, hi] at hr
    obtain ⟨y, hy, hr'⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
    have hr'' := (OracleAdv.returns_ret_iff _ _).1 hr'
    subst hr''
    have hstart : o ≠ FdhCvOrc.Ogen → st.started = true := fun ho => by
      cases h : st.started
      · obtain ⟨-, hav⟩ := hpre h
        rw [hav, fdhCvG₁₄E_inst_init P qH qS ρ o _ ho] at hi
        cases hi
      · rfl
    have hself : Function.update used o (Function.update (used o) i true) o i = true := by simp
    have hOgen : o = FdhCvOrc.Ogen → ∃ (t : OwIdx 1 (qH + 1) → P.D) (sd : P.seed), y.2.1 =
        (((fdhCvG₁₄E P qH qS).initMem.write [] [(fdhTabVar, ⟨Sum.inr FdhOwTy.tab, t⟩)]).write
          [] []).write [] [(1, ⟨.inl .seed, sd⟩)] := fun ho => by
      subst ho
      have hs : st.started = false := by
        cases h : st.started
        · rfl
        · exact absurd ((hpost h).1 i) (by simp [hu])
      obtain ⟨hm, -⟩ := hpre hs
      have he := fdhCvG₁₄E_inst_Ogen P qH qS ρ hwf hi
      cases he
      rw [hs, hm] at hy
      exact fdhCvG₁₄E_callProg_Ogen P qH qS ρ _ hy
    refine ⟨hwf.after ι y.1.2 y.2.1, fun h => by simp [DenSt.after] at h, fun _ => ?_, ?_, ?_⟩
    · cases o with
      | Ogen =>
        obtain ⟨t, sd, hM⟩ := hOgen rfl
        refine ⟨fun i' => by cases i'; cases i; exact hself, t, sd, ?_, ?_, ?_, ?_⟩
        · simp [DenSt.after, hM, Mem.write, fdhTabVar]
        · simp [DenSt.after, hM, Mem.write, fdhTabVar]
        · intro ĩ v hv
          simp [DenSt.after, hM, Mem.write, fdhTabVar, Pkg.initMem] at hv
        · intro ĩ v hv
          simp [DenSt.after, hM, Mem.write, fdhTabVar, Pkg.initMem] at hv
      | OH =>
        have hs := hstart (fun h => by cases h)
        obtain ⟨hOg, t, sd, h30, h1, h22, h16⟩ := hpost hs
        have he := fdhCvG₁₄E_inst_OH P qH qS ρ hwf _ hi
        cases he
        rw [hs] at hy
        have hy' := fdhCvG₁₄E_callProg_started P qH qS ρ _ _ _ _ _ hy
        have hx : ∀ x w, x ≠ 2 → (st.mem.write (IdxEnv.vals [(0, (i : Fin qH).val)])
            ((List.map Prod.fst
            [(2, (Sum.inl FdhCvTy.bitstring : (fdhOwSig P 0 qH).Ty))]).zip
              ((fdhOwEnc P 0 qH qH qS).arg FdhCvOrc.OH a))).arr x w = st.mem.arr x w :=
          fun x w hx => Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl (by
            intro h
            obtain ⟨p, hp, hpx⟩ := List.mem_map.1 h
            obtain ⟨q, hq, hqp⟩ := List.mem_map.1 (List.of_mem_zip hp).1
            rw [List.mem_singleton.1 hq] at hqp
            exact hx (hpx ▸ hqp ▸ rfl)))
        have hf := fun x w h => Body.run_arr_eq ρ (fdhOwOH14E P qH) _ _ hy' x w h
        have hnd : ∀ x, x ∈ [1, 16, 24, fdhTabVar] → x ∉ (fdhOwOH14E P qH).defs := fun x hx => by
          rw [fdhOwOH14E_defs]
          simp only [List.mem_cons, List.not_mem_nil, or_false, fdhTabVar] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> decide
        refine ⟨fun i' => used_update_of (hOg i'), t, sd, ?_, ?_, ?_, ?_⟩
        · simp only [DenSt.after]
          rw [hf fdhTabVar [] (Or.inl (hnd _ (by simp)))]
          exact (hx fdhTabVar [] (by decide)).trans h30
        · simp only [DenSt.after]
          rw [hf 1 [] (Or.inl (hnd _ (by simp)))]
          exact (hx 1 [] (by decide)).trans h1
        · intro ĩ v hv
          simp only [DenSt.after] at hv
          by_cases hĩ : ĩ = [(i : Fin qH).val]
          · subst hĩ
            rcases fdhOwOH14E_run_22 P qH ρ _ _ [] t
              ((hx fdhTabVar [] (by decide)).trans h30) hy' with h | h
            · rw [h] at hv
              exact h22 _ _ ((hx 22 _ (by decide)).symm.trans hv)
            · rw [h] at hv
              cases hv
              exact ⟨_, rfl, i.isLt, rfl⟩
          · rw [hf 22 ĩ (Or.inr hĩ)] at hv
            exact h22 _ _ ((hx 22 _ (by decide)).symm.trans hv)
        · intro ĩ v hv
          simp only [DenSt.after] at hv
          rw [hf 16 ĩ (Or.inl (hnd _ (by simp)))] at hv
          obtain ⟨j, k, hj, hjr, hk, hv', h24⟩ := h16 _ _ ((hx 16 _ (by decide)).symm.trans hv)
          refine ⟨j, k, hj, hjr, hk, hv', ?_⟩
          exact (congrArg Option.isSome ((hf 24 [j] (Or.inl (hnd _ (by simp)))).trans
            (hx 24 _ (by decide)))).trans h24
      | OS =>
        have hs := hstart (fun h => by cases h)
        obtain ⟨hOg, t, sd, h30, h1, h22, h16⟩ := hpost hs
        obtain ⟨he, hlt⟩ := fdhCvG₁₄E_inst_OS P qH qS ρ hwf _ hi
        cases he
        rw [hs] at hy
        have hy' := fdhCvG₁₄E_callProg_started P qH qS ρ _ _ _ _ _ hy
        have hx : ∀ x w, x ≠ 3 → (st.mem.write (IdxEnv.vals [(1, (i : Fin qS).val)])
            ((List.map Prod.fst
            [(3, (Sum.inl FdhCvTy.bitstring : (fdhOwSig P 0 qH).Ty))]).zip
              ((fdhOwEnc P 0 qH qH qS).arg FdhCvOrc.OS a))).arr x w = st.mem.arr x w :=
          fun x w hx => Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl (by
            intro h
            obtain ⟨p, hp, hpx⟩ := List.mem_map.1 h
            obtain ⟨q, hq, hqp⟩ := List.mem_map.1 (List.of_mem_zip hp).1
            rw [List.mem_singleton.1 hq] at hqp
            exact hx (hpx ▸ hqp ▸ rfl)))
        have hf := fun x w h => Body.run_arr_eq ρ (fdhOwOS14E P qH) _ _ hy' x w h
        have hnd : ∀ x, x ∈ [1, 22, fdhTabVar] → x ∉ (fdhOwOS14E P qH).defs := fun x hx => by
          rw [fdhOwOS14E_defs]
          simp only [List.mem_cons, List.not_mem_nil, or_false, fdhTabVar] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        refine ⟨fun i' => used_update_of (hOg i'), t, sd, ?_, ?_, ?_, ?_⟩
        · simp only [DenSt.after]
          rw [hf fdhTabVar [] (Or.inl (hnd _ (by simp)))]
          exact (hx fdhTabVar [] (by decide)).trans h30
        · simp only [DenSt.after]
          rw [hf 1 [] (Or.inl (hnd _ (by simp)))]
          exact (hx 1 [] (by decide)).trans h1
        · intro ĩ v hv
          simp only [DenSt.after] at hv
          rw [hf 22 ĩ (Or.inl (hnd _ (by simp)))] at hv
          exact h22 _ _ ((hx 22 _ (by decide)).symm.trans hv)
        · intro ĩ v hv
          simp only [DenSt.after] at hv ⊢
          by_cases hĩ : ĩ = [(i : Fin qS).val]
          · subst hĩ
            rcases fdhOwOS14E_run P qH ρ _ _ [] hy' with ⟨h16e, -⟩ | ⟨k, hk16, hk22, hk24⟩
            · rw [h16e.trans ((hx 16 _ (by decide)).trans (hOS i hu))] at hv
              cases hv
            · rw [hk16] at hv
              cases hv
              obtain ⟨v22, hv22⟩ := Option.isSome_iff_exists.1 hk22
              obtain ⟨k', hk', hkq, -⟩ := h22 _ _ ((hx 22 _ (by decide)).symm.trans hv22)
              obtain rfl : k = k' := by simpa using hk'
              exact ⟨_, k, rfl, hlt, hkq, rfl, hk24⟩
          · rw [hf 16 ĩ (Or.inr hĩ)] at hv
            obtain ⟨j, k, rfl, hjr, hk, hv', h24⟩ :=
              h16 _ _ ((hx 16 _ (by decide)).symm.trans hv)
            exact ⟨j, k, rfl, hjr, hk, hv', (congrArg Option.isSome ((hf 24 [j] (Or.inr hĩ)).trans
              (hx 24 _ (by decide)))).trans h24⟩
      | OT =>
        have hs := hstart (fun h => by cases h)
        obtain ⟨hOg, t, sd, h30, h1, h22, h16⟩ := hpost hs
        have he := fdhCvG₁₄E_inst_OT P qH qS ρ hwf hi
        cases he
        rw [hs] at hy
        have hy' := fdhCvG₁₄E_callProg_started P qH qS ρ _ _ _ _ _ hy
        have hx : ∀ x w, x ≠ 5 → x ≠ 6 → (st.mem.write (IdxEnv.vals [])
            ((List.map Prod.fst ([(5, .inl FdhCvTy.bitstring),
              (6, .inl FdhCvTy.D)] : List (ℕ × (fdhOwSig P 0 qH).Ty))).zip
              ((fdhOwEnc P 0 qH qH qS).arg FdhCvOrc.OT a))).arr x w = st.mem.arr x w :=
          fun x w h5 h6 => by
            change ((st.mem.write [] [(5,
              (fdhCvPrim P).extV (fdhOwExt P 0 qH) ⟨FdhCvTy.bitstring, a.1⟩)]).write []
                [(6, (fdhCvPrim P).extV (fdhOwExt P 0 qH) ⟨FdhCvTy.D, a.2⟩)]).arr x w = _
            rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl (by simpa using h6)),
              Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl (by simpa using h5))]
        have hf := fun x w h => Body.run_arr_eq ρ (fdhOwOT14E P qH) _ _ hy' x w h
        have hnd : ∀ x, x ∈ [1, 16, 22, 24, fdhTabVar] → x ∉ (fdhOwOT14E P qH).defs :=
          fun x hx => by
            rw [fdhOwOT14E_defs]
            simp only [List.mem_cons, List.not_mem_nil, or_false, fdhTabVar] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
        refine ⟨fun i' => used_update_of (hOg i'), t, sd, ?_, ?_, ?_, ?_⟩
        · simp only [DenSt.after]
          rw [hf fdhTabVar [] (Or.inl (hnd _ (by simp)))]
          exact (hx fdhTabVar [] (by decide) (by decide)).trans h30
        · simp only [DenSt.after]
          rw [hf 1 [] (Or.inl (hnd _ (by simp)))]
          exact (hx 1 [] (by decide) (by decide)).trans h1
        · intro ĩ v hv
          simp only [DenSt.after] at hv
          rw [hf 22 ĩ (Or.inl (hnd _ (by simp)))] at hv
          exact h22 _ _ ((hx 22 _ (by decide) (by decide)).symm.trans hv)
        · intro ĩ v hv
          simp only [DenSt.after] at hv ⊢
          rw [hf 16 ĩ (Or.inl (hnd _ (by simp)))] at hv
          obtain ⟨j, k, hj, hjr, hk, hv', h24⟩ :=
            h16 _ _ ((hx 16 _ (by decide) (by decide)).symm.trans hv)
          exact ⟨j, k, hj, hjr, hk, hv', (congrArg Option.isSome ((hf 24 [j]
            (Or.inl (hnd _ (by simp)))).trans (hx 24 _ (by decide) (by decide)))).trans h24⟩
    · intro j hj
      have hj' := hback _ _ hj
      simp only [DenSt.after]
      cases o with
      | Ogen =>
        obtain ⟨t, sd, hM⟩ := hOgen rfl
        simp [hM, Mem.write, fdhTabVar, Pkg.initMem]
      | OH =>
        have hs := hstart (fun h => by cases h)
        have he := fdhCvG₁₄E_inst_OH P qH qS ρ hwf _ hi
        cases he
        rw [hs] at hy
        have hy' := fdhCvG₁₄E_callProg_started P qH qS ρ _ _ _ _ _ hy
        rw [Body.run_arr_eq ρ (fdhOwOH14E P qH) _ _ hy' 16 _
          (Or.inl (by rw [fdhOwOH14E_defs]; decide))]
        exact (Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl fun h => by
          obtain ⟨p, hp, hpx⟩ := List.mem_map.1 h
          have h2 := (List.of_mem_zip hp).1
          obtain ⟨q, hq, hq1⟩ := List.mem_map.1 h2
          rw [hpx] at hq1
          rcases hq with _ | ⟨_, hq⟩
          · simp at hq1
          · cases hq)).trans (hOS j hj')
      | OS =>
        have hs := hstart (fun h => by cases h)
        obtain ⟨he, -⟩ := fdhCvG₁₄E_inst_OS P qH qS ρ hwf _ hi
        cases he
        rw [hs] at hy
        have hy' := fdhCvG₁₄E_callProg_started P qH qS ρ _ _ _ _ _ hy
        have hij : j ≠ i := fun h => by
          subst h
          rw [hself] at hj
          cases hj
        have hw : [j.val] ≠ IdxEnv.vals [(1, (i : Fin qS).val)] := by
          simp only [IdxEnv.vals, List.map_cons, List.map_nil, ne_eq, List.cons.injEq, and_true]
          exact fun h => hij (Fin.ext h)
        rw [Body.run_arr_eq ρ (fdhOwOS14E P qH) _ _ hy' 16 _ (Or.inr hw)]
        exact (Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inr hw)).trans (hOS j hj')
      | OT =>
        have hs := hstart (fun h => by cases h)
        have he := fdhCvG₁₄E_inst_OT P qH qS ρ hwf hi
        cases he
        rw [hs] at hy
        have hy' := fdhCvG₁₄E_callProg_started P qH qS ρ _ _ _ _ _ hy
        rw [Body.run_arr_eq ρ (fdhOwOT14E P qH) _ _ hy' 16 _
          (Or.inl (by rw [fdhOwOT14E_defs]; decide))]
        exact (Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl fun h => by
          obtain ⟨p, hp, hpx⟩ := List.mem_map.1 h
          have h2 := (List.of_mem_zip hp).1
          obtain ⟨q, hq, hq1⟩ := List.mem_map.1 h2
          rw [hpx] at hq1
          rcases hq with _ | ⟨_, hq⟩
          · simp at hq1
          rcases hq with _ | ⟨_, hq⟩
          · simp at hq1
          · cases hq)).trans (hOS j hj')
    · intro i' hi'
      obtain ⟨h20, h27⟩ := hOT i' (hback _ _ hi')
      simp only [DenSt.after]
      cases o with
      | Ogen =>
        obtain ⟨t, sd, hM⟩ := hOgen rfl
        simp [hM, Mem.write, fdhTabVar, Pkg.initMem]
      | OH =>
        have hs := hstart (fun h => by cases h)
        have he := fdhCvG₁₄E_inst_OH P qH qS ρ hwf _ hi
        cases he
        rw [hs] at hy
        have hy' := fdhCvG₁₄E_callProg_started P qH qS ρ _ _ _ _ _ hy
        rw [Body.run_arr_eq ρ (fdhOwOH14E P qH) _ _ hy' 20 [] (Or.inr (by simp [IdxEnv.vals])),
          Body.run_arr_eq ρ (fdhOwOH14E P qH) _ _ hy' 27 [] (Or.inr (by simp [IdxEnv.vals]))]
        exact ⟨(Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inr (by simp [IdxEnv.vals]))).trans h20,
          (Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inr (by simp [IdxEnv.vals]))).trans h27⟩
      | OS =>
        have hs := hstart (fun h => by cases h)
        obtain ⟨he, -⟩ := fdhCvG₁₄E_inst_OS P qH qS ρ hwf _ hi
        cases he
        rw [hs] at hy
        have hy' := fdhCvG₁₄E_callProg_started P qH qS ρ _ _ _ _ _ hy
        rw [Body.run_arr_eq ρ (fdhOwOS14E P qH) _ _ hy' 20 [] (Or.inr (by simp [IdxEnv.vals])),
          Body.run_arr_eq ρ (fdhOwOS14E P qH) _ _ hy' 27 [] (Or.inr (by simp [IdxEnv.vals]))]
        exact ⟨(Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inr (by simp [IdxEnv.vals]))).trans h20,
          (Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inr (by simp [IdxEnv.vals]))).trans h27⟩
      | OT =>
        exfalso
        cases i'
        cases i
        rw [hself] at hi'
        cases hi'

/-- The guards of the eager form of game 14 are empty. -/
theorem fdhCvG₁₄E_guards (qS : ℕ) :
    (fdhCvG₁₄E P qH qS).allDecl (fun _ _ g => g.isEmpty) = true := by
  rfl

/-- The guards of the right plug at a mapped memory hold as those of the eager form of game 14:
both are empty. -/
theorem fdhOwLinkR_guardOk (qS : ℕ) (ρ : ParamVal) (m m' : Mem (fdhOwSig P 0 qH))
    (av : AvailMap) (o : (fdhCvIface P qH qS).Orc) (ĩ : List ℕ) :
    ((((fdhCvG₁₄E P qH qS).mapBody (fdhOwLinkRT P qH)).withInit
        (owInit (fdhOwSyms P 0 qH))).withCells
          [(0, Sum.inr FdhOwTy.op, .app (Sum.inr FdhOwFn.empty) [])]).guardOk
        ρ m av o ĩ =
      (fdhCvG₁₄E P qH qS).guardOk ρ m' av o ĩ := by
  unfold Pkg.guardOk
  rw [Pkg.guard?_withCells, Pkg.guard?_withInit, Pkg.guard?_mapBody]
  cases h : (fdhCvG₁₄E P qH qS).guard? ρ av o ĩ with
  | none => rfl
  | some r =>
    obtain ⟨ι, g⟩ := r
    obtain ⟨_, _, hgd⟩ := Pkg.allDecl_guard? ρ _ _ (fdhCvG₁₄E_guards P qH qS) h
    simp only [List.isEmpty_iff] at hgd
    subst hgd
    rfl

/-- **The eager form of game 14 realizes the right plug of `ow(f)`** in its form over the eager
game (`fdhCvG₁₃R_eq`) with bound `0`. -/
theorem fdhCvG₁₄E_indist_G₁₃RE (qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₁₄E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).sys
      (((((fdhCvG₁₄E P qH qS).mapBody (fdhOwLinkRT P qH)).withInit
        (owInit (fdhOwSyms P 0 qH))).withCells
          [(0, Sum.inr FdhOwTy.op,
           .app (Sum.inr FdhOwFn.empty) [])]).game ρ (fdhOwEnc P 0 qH qH qS)).sys
      fun _ _ => 0 :=
  Pkg.indist_mapBody_withInitCells ρ (fdhOwEnc P 0 qH qH qS) (fdhCvG₁₄E P qH qS)
    (fdhOwLinkRT P qH) (owInit (fdhOwSyms P 0 qH))
    [(0, Sum.inr FdhOwTy.op, .app (Sum.inr FdhOwFn.empty) [])]
    (fdhOwLinkRF P qH) (fdhOwLinkRInv P qH qS ρ)
    ⟨AvailMap.wf_initSt _, fun _ => ⟨rfl, rfl⟩, fun h => absurd h Bool.false_ne_true,
      fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩
    (fdhOwLinkRF_initMem P qH qS)
    (fun _ _ _ o ĩ vs => congrFun (fdhOwLinkR_guardOk P qH qS ρ _ _ _ o ĩ) vs)
    (fun st used o i a r h hu hr => fdhOwLinkR_keep P qH qS ρ st used o i a r h hu hr)
    (fun st used o i a ι xs b h hu hi => fdhOwLinkR_step P qH qS ρ st used o i a ι xs b h hu hi)

end Sim

/-- **The eager form of game 14 realizes the right plug of `ow(f)`** with bound `0`
(`fdhCvG₁₃R_eq`, `fdhCvG₁₄E_indist_G₁₃RE`). -/
theorem fdhCvG₁₄E_indist_G₁₃R (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₁₄E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).sys
      ((fdhCvG₁₃R P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).sys fun _ _ => 0 := by
  rw [fdhCvG₁₃R_eq]
  exact fdhCvG₁₄E_indist_G₁₃RE P qH qS ρ

/-- **The right plug of `ow(f)` realizes the eager form of game 14** with bound `0`: the link
`h₁₃R` of `fdhCv_forge_of_openLinks`. -/
theorem fdhCvG₁₃R_indist_G₁₄E (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₁₃R P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).sys
      ((fdhCvG₁₄E P qH qS).game ρ (fdhOwEnc P 0 qH qH qS)).sys fun _ _ => 0 :=
  UCCoupling.realizes_symm (fdhCvG₁₄E_indist_G₁₃R P qH qS ρ)

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH
