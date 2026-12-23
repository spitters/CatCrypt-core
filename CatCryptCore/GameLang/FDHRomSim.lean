/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.FDHRomLink
public import CatCryptCore.GameLang.FDHNoForge
public import CatCryptCore.GameLang.FDHDefShrink

/-!
# FDH: the plugged right side of `rom(hash)` against game 2, the calls

The link `fdhCvG₂_indist_G₁R_of_calls` (`GameLang/FDHRomLink.lean`) reduces the realization of
game 2 by the plugged right side of `rom(hash)` to an invariant kept by the calls under which the
call programs simulate each other through the map `fdhCvRomF`, which reads the table of the random
oracle off the arrays `9`/`14` (queries of `OH` that drew) and `11`/`12` (queries of `OS` that
drew). The invariant (`fdhCvRomInv`) is the invariant of the denotation; the arrays `9` and `11`
hold bitstrings and `14` and `12` elements of `D`; the recorded table is functional; and `14` and
`12` are defined only at the single index of an instance of `OH` or `OS` already called, below its
bound. On it a `find` of game 2 over the arrays succeeds exactly when the table has the message,
and every candidate it may draw returns the recorded hash value.

## Main results

* `Pkg.denInv_erase` — the invariant of the denotation survives erasing variables that no fact
  of a site names; `fdhCvG₂C_siteFacts` — no fact of a site of game 2 names an erased variable.
* `fdhCvG₂C_inst` — the instances of game 2 with the cell.
* `fdhCvRomMemOk`, `fdhCvRomInv` — the invariant of the memories and of the states.
* `fdhCvRomF_write_other`, `fdhCvRomF_write_list`, `fdhCvRomF_write₉`, `fdhCvRomF_write₁₁`,
  `fdhCvRomF_draw₁₄`, `fdhCvRomF_draw₁₂` — the map of memories through the writes of the calls.
* `fdhCvOH₂_sim`, `fdhCvOS₂_sim`, `fdhCvOT₂_sim`, `fdhCvRomOgen_sim` — the bodies of game 2 and
  of the plugged right side simulate each other; `fdhCvRom_step` — so do the calls.
* `fdhCvG₂C_callProg_OH`, `fdhCvG₂C_callProg_OS`, `fdhCvRomMemOk_OH`, `fdhCvRomMemOk_OS`,
  `fdhCvRom_keep` — the calls keep the invariant.
* `fdhCvG₂_indist_G₁R`, `fdhCvG₁R_indist_G₂` — game 2 and the plugged right side of `rom`
  realize each other with bound `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig} {I : CvIface}

/-- **The invariant of the denotation survives erasing variables that no fact of a site and no
draw of the first activation names.** The facts of a site have replication indices as indices,
so only the arrays they name are read. -/
theorem Pkg.denInv_erase {Imp : ImpSig S} {P : Pkg S Imp I} {st : DenSt S} (X : List Var)
    (hst : P.DenInv st) (hI : ∀ y ∈ P.init, y.1 ∉ X)
    (hX : ∀ n c, P.siteCtx n = some c → ∀ f ∈ c.facts, f.1 ∉ X) :
    P.DenInv { st with mem := st.mem.erase X } := by
  refine ⟨hst.initAvail, fun h y hy => ?_, hst.fresh, fun n pre ι hav => ?_⟩
  · change ((st.mem.erase X).arr y.1 []).isSome = true
    rw [Mem.erase_arr_of_not_mem X st.mem y.1 (hI y hy)]
    exact hst.init h y hy
  · obtain ⟨c, hc, hcur, hF⟩ := hst.site n pre ι hav
    refine ⟨c, hc, hcur, fun f hf => ?_⟩
    have hidx := Pkg.siteCtx_repIn P n c hc f hf
    have he : ∀ ts : List (Exp S), (∀ t ∈ ts, t.repIn c.cur = true) →
        Exp.evalList ((st.mem.erase X).env ι) ts = Exp.evalList (st.mem.env ι) ts := by
      intro ts hts
      induction ts with
      | nil => rfl
      | cons t ts ih =>
        have ht := hts t (by simp)
        rcases t with _ | i | _ | _ | _ <;> simp [Exp.repIn] at ht
        simp only [Exp.evalList, Exp.eval]
        rw [ih fun t' h' => hts t' (by simp [h'])]
        rfl
    have h := hF f hf
    change ((st.mem.erase X).arr f.1 (_)).isSome = true
    change (st.mem.arr f.1 (_)).isSome = true at h
    rw [Mem.erase_arr_of_not_mem X st.mem f.1 (hX n c hc f hf), he f.2 hidx]
    exact h

end CatCrypt.GameLang

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.UCTransparent
open CatCrypt.Crypto.CryptoVerifLogic.Deep CatCrypt.GameLang.Lib

variable (P : FdhCvPrims)

/-- Game 2 with the cell, written out. -/
theorem fdhCvG₂C_eq (qH qS : ℕ) :
    fdhCvG₂C P qH qS = ⟨[], [(0, FdhCvTy.tab_hash, .app FdhCvFn.hash_empty [])],
      .decl FdhCvOrc.Ogen [] (fdhCvRomOgen P),
      [(1, .par (.par
        (.repl 0 0 (.decl FdhCvOrc.OH [(2, FdhCvTy.bitstring)] (fdhCvOH₂ P)))
        (.repl 1 1 (.decl FdhCvOrc.OS [(3, FdhCvTy.bitstring)] (fdhCvOS₂ P))))
        (.decl FdhCvOrc.OT [(5, FdhCvTy.bitstring), (6, FdhCvTy.D)] (fdhCvOT₂ P)))]⟩ := rfl

/-- The return of `Ogen` makes the oracles of game 2 with the cell available at no index. -/
theorem fdhCvG₂C_siteCtx_cur (qH qS : ℕ) :
    ((fdhCvG₂C P qH qS).siteCtx 1).map Ctx.cur = some [] := rfl

variable {P} in
/-- **The instances of game 2 with the cell**: at a state of the invariant of the denotation, an
instance of `Ogen` or of `OT` has no replication index, and one of `OH` or `OS` the index `0` or
`1` at the value its index list ends with, below its bound. -/
theorem fdhCvG₂C_inst (ρ : ParamVal) (qH qS : ℕ) {st : DenSt (fdhCvSig P)}
    (hst : (fdhCvG₂C P qH qS).DenInv st) {o : FdhCvOrc} {ĩ : List ℕ} {ι : IdxEnv}
    {xs : List (Var × (fdhCvSig P).Ty)} {b : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P))}
    (h : (fdhCvG₂C P qH qS).inst? ρ st.avail o ĩ = some (ι, xs, b)) :
    (o = .Ogen ∧ ι = [] ∧ xs = [] ∧ b = fdhCvRomOgen P) ∨
    (o = .OT ∧ ι = [] ∧ xs = [(5, FdhCvTy.bitstring), (6, FdhCvTy.D)] ∧ b = fdhCvOT₂ P) ∨
    (o = .OH ∧ ∃ k v, ĩ.drop k = [v] ∧ v < ρ 0 ∧ ι = [(0, v)] ∧
      xs = [(2, FdhCvTy.bitstring)] ∧ b = fdhCvOH₂ P) ∨
    (o = .OS ∧ ∃ k v, ĩ.drop k = [v] ∧ v < ρ 1 ∧ ι = [(1, v)] ∧
      xs = [(3, FdhCvTy.bitstring)] ∧ b = fdhCvOS₂ P) := by
  unfold Pkg.inst? at h
  obtain ⟨sp, -, hf⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff] at hf
  obtain ⟨ι0, hav, Q, hQ, hinst⟩ := hf
  rcases sp with ⟨_ | n, pre⟩
  · obtain rfl := hst.initAvail _ _ hav
    simp only [Pkg.oset?, Option.some.injEq] at hQ
    subst hQ
    simp [fdhCvG₂C_eq, OSet.inst?] at hinst
    obtain ⟨⟨rfl, -⟩, rfl, rfl, rfl⟩ := hinst
    exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨c, hc, hcur, -⟩ := hst.site n pre ι0 hav
    simp only [Pkg.oset?, fdhCvG₂C_eq, List.find?_cons, List.find?_nil] at hQ
    by_cases hn : n = 1
    · subst hn
      simp only [BEq.rfl, Option.map_some, Option.some.injEq] at hQ
      subst hQ
      have hc1 := fdhCvG₂C_siteCtx_cur P qH qS
      rw [hc] at hc1
      simp only [Option.map_some, Option.some.injEq] at hc1
      rw [hc1, List.map_eq_nil_iff] at hcur
      subst hcur
      generalize hl : List.drop pre.length ĩ = l at hinst
      rcases l with _ | ⟨v, l⟩
      · simp [OSet.inst?] at hinst
        obtain ⟨⟨rfl, -⟩, rfl, rfl, rfl⟩ := hinst
        exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      · simp [OSet.inst?] at hinst
        rcases hinst with ⟨hv, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩ | ⟨-, hv, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, _, v, hl, hv, rfl, rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, _, v, hl, hv, rfl, rfl, rfl⟩))
    · simp [show (1 == n) = false from by simpa using Ne.symm hn] at hQ

/-! ## The invariant -/

variable {P} in
/-- **The invariant of the memories of game 2**: the arrays `9` and `11` hold bitstrings, `14` and
`12` elements of `D`; the table recorded in the arrays is functional; `14` is defined only at a
single index below the bound of `OH`, and `12` only at a single index below the bound of `OS`. -/
def fdhCvRomMemOk (ρ : ParamVal) (m : Mem (fdhCvSig P)) : Prop :=
  (∀ ĩ v, m.arr 9 ĩ = some v → v.1 = FdhCvTy.bitstring) ∧
  (∀ ĩ v, m.arr 11 ĩ = some v → v.1 = FdhCvTy.bitstring) ∧
  (∀ ĩ v, m.arr 14 ĩ = some v → v.1 = FdhCvTy.D) ∧
  (∀ ĩ v, m.arr 12 ĩ = some v → v.1 = FdhCvTy.D) ∧
  (∀ y d d', fdhCvRomRec P m y d → fdhCvRomRec P m y d' → d = d') ∧
  (∀ ĩ, (m.arr 14 ĩ).isSome → ∃ u, ĩ = [u] ∧ u < ρ 0) ∧
  (∀ ĩ, (m.arr 12 ĩ).isSome → ∃ u, ĩ = [u] ∧ u < ρ 1)

/-- **The invariant of the states of game 2 with the cell and the used instances**: the invariant
of the denotation, the invariant of the memory, and `14` and `12` defined only at instances of
`OH` and `OS` already called. -/
def fdhCvRomInv (ρ : ParamVal) (qH qS : ℕ) (st : DenSt (fdhCvSig P))
    (used : (o : (fdhCvIface P qH qS).Orc) → (fdhCvIface P qH qS).Idx o → Bool) : Prop :=
  (fdhCvG₂C P qH qS).DenInv st ∧ fdhCvRomMemOk ρ st.mem ∧
    (∀ u, (st.mem.arr 14 [u]).isSome → ∃ i : Fin qH, i.val = u ∧ used FdhCvOrc.OH i = true) ∧
    (∀ u, (st.mem.arr 12 [u]).isSome → ∃ i : Fin qS, i.val = u ∧ used FdhCvOrc.OS i = true)

/-- **No fact of a site of game 2 with the cell names an erased variable**: the facts of a site are
those of every return at it, and every site has a return whose facts name only `1`, `4`, `8` and
the arguments, queries and draws. -/
theorem fdhCvG₂C_siteFacts (qH qS : ℕ) :
    ∀ n c, (fdhCvG₂C P qH qS).siteCtx n = some c → ∀ f ∈ c.facts, f.1 ∉ fdhCvRomXL := by
  intro n c h f hf
  simp only [Pkg.siteCtx, siteCtxOf, Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  simp only [List.mem_filter, Bool.and_eq_true, List.all_eq_true] at hf
  obtain ⟨hf1, -, hall⟩ := hf
  have hn := List.find?_some he
  have hmem := List.mem_of_find?_eq_some he
  simp at hn
  subst hn
  revert hall hf1
  revert e
  simp [fdhCvG₂C, fdhCvG₂, Pkg.retCtxs, siteCtxOf, OSet.retCtxs, Body.retCtxs, Branches.retCtxs,
    defFact, varFacts, usFacts, Pkg.initFacts, fdhCvRomXL]
  obtain ⟨a, b⟩ := f
  simp only [Prod.mk.injEq]
  refine ⟨fun h => ?_, fun _ _ h => ?_, fun _ _ h => ?_⟩
  · rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  · rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      first | simp | (rename_i h; exact absurd (Facts.closedPart_subset _ _ _ _ _ h.2) (by simp))
  · rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      first | simp | (rename_i h; exact absurd (Facts.closedPart_subset _ _ _ _ _ h.2) (by simp))

variable {P} in
/-- **A memory invariant of game 2 depends only on the arrays of the table.** -/
theorem fdhCvRomMemOk_congr {ρ : ParamVal} {m m' : Mem (fdhCvSig P)} (hm : fdhCvRomMemOk ρ m)
    (h9 : m'.arr 9 = m.arr 9) (h11 : m'.arr 11 = m.arr 11) (h12 : m'.arr 12 = m.arr 12)
    (h14 : m'.arr 14 = m.arr 14) : fdhCvRomMemOk ρ m' := by
  have hr : fdhCvRomRec P m' = fdhCvRomRec P m := by
    funext y d
    simp [fdhCvRomRec, h9, h11, h12, h14]
  unfold fdhCvRomMemOk
  rw [hr, h9, h11, h12, h14]
  exact hm

/-! ## The map of memories through the writes of the calls -/

/-- The tag of the draw at `OH` is none of the variables of game 2. -/
theorem fdhCvTagH_ne {x : Var} (hx : x < 100) : x ≠ fdhCvTagH := by
  simp only [fdhCvTagH, plugTag, callKey, List.foldr]
  simp only [Nat.pair]
  norm_num
  rintro rfl
  norm_num at hx

/-- The tag of the draw at `OS` is none of the variables of game 2. -/
theorem fdhCvTagS_ne {x : Var} (hx : x < 100) : x ≠ fdhCvTagS := by
  simp only [fdhCvTagS, plugTag, callKey, List.foldr]
  simp only [Nat.pair]
  norm_num
  rintro rfl
  norm_num at hx

variable {P} in
/-- **A write of a variable of neither the table nor the erased lists commutes with the map.** -/
theorem fdhCvRomF_write_other (m : Mem (fdhCvSig P)) (ĩ : List ℕ) (x : Var) (v : Val (fdhCvSig P))
    (hx : x ∉ fdhCvRomDrop) (hH : x ≠ fdhCvTagH) (hS : x ≠ fdhCvTagS) :
    fdhCvRomF P (m.write ĩ [(x, v)]) = (fdhCvRomF P m).write ĩ [(x, v)] := by
  have h9 : x ≠ 9 := fun h => hx (by simp [h, fdhCvRomDrop])
  have h11 : x ≠ 11 := fun h => hx (by simp [h, fdhCvRomDrop])
  have h12 : x ≠ 12 := fun h => hx (by simp [h, fdhCvRomDrop])
  have h14 : x ≠ 14 := fun h => hx (by simp [h, fdhCvRomDrop])
  have hrec : fdhCvRomRec P (m.write ĩ [(x, v)]) = fdhCvRomRec P m := by
    funext y d
    simp [fdhCvRomRec, Mem.write, Function.update_of_ne h9.symm, Function.update_of_ne h11.symm,
      Function.update_of_ne h12.symm, Function.update_of_ne h14.symm]
  have htab : fdhCvRomTab P (m.write ĩ [(x, v)]) = fdhCvRomTab P m := by
    unfold fdhCvRomTab
    rw [hrec]
  unfold fdhCvRomF
  rw [htab]
  simp only [Mem.write, Mem.mk.injEq, and_true]
  funext y
  by_cases hy : y = x
  · subst hy
    simp [hH, hS, hx]
  · simp [Function.update_of_ne hy, Function.update_of_ne h14.symm, Function.update_of_ne h12.symm]

variable {P} in
/-- **The map reads only the table and the kept arrays**: memories that agree on every array but
`9` and `11`, on the recorded table, the cells and the tables have the same image. -/
theorem fdhCvRomF_eq_of {m m' : Mem (fdhCvSig P)} (ha : ∀ x, x ≠ 9 → x ≠ 11 → m'.arr x = m.arr x)
    (hr : fdhCvRomRec P m' = fdhCvRomRec P m) (hc : m'.cell = m.cell) (ht : m'.tbl = m.tbl) :
    fdhCvRomF P m' = fdhCvRomF P m := by
  have htab : fdhCvRomTab P m' = fdhCvRomTab P m := by
    unfold fdhCvRomTab
    rw [hr]
  unfold fdhCvRomF
  rw [htab, hc, ht, ha 14 (by decide) (by decide), ha 12 (by decide) (by decide)]
  simp only [Mem.mk.injEq, and_true]
  funext x
  by_cases h9 : x = 9
  · subst h9
    simp [fdhCvRomDrop, (fdhCvTagH_ne (by decide) : (9 : Var) ≠ _),
      (fdhCvTagS_ne (by decide) : (9 : Var) ≠ _)]
  by_cases h11 : x = 11
  · subst h11
    simp [fdhCvRomDrop, (fdhCvTagH_ne (by decide) : (11 : Var) ≠ _),
      (fdhCvTagS_ne (by decide) : (11 : Var) ≠ _)]
  rw [ha x h9 h11]

variable {P} in
/-- A write of `9` at an index where `14` is undefined keeps the recorded table. -/
theorem fdhCvRomRec_write₉ (m : Mem (fdhCvSig P)) (ĩ : List ℕ) (v : Val (fdhCvSig P))
    (h14 : m.arr 14 ĩ = none) : fdhCvRomRec P (m.write ĩ [(9, v)]) = fdhCvRomRec P m := by
  funext y d
  apply propext
  simp only [fdhCvRomRec, Mem.write]
  constructor
  · rintro (⟨j, h9, h14'⟩ | h)
    · have hj : j ≠ ĩ := by
        rintro rfl
        simp [h14] at h14'
      exact Or.inl ⟨j, by simpa [hj] using h9, by simpa using h14'⟩
    · exact Or.inr (by simpa using h)
  · rintro (⟨j, h9, h14'⟩ | h)
    · have hj : j ≠ ĩ := by
        rintro rfl
        simp [h14] at h14'
      exact Or.inl ⟨j, by simpa [hj] using h9, by simpa using h14'⟩
    · exact Or.inr (by simpa using h)

variable {P} in
/-- A write of `11` at an index where `12` is undefined keeps the recorded table. -/
theorem fdhCvRomRec_write₁₁ (m : Mem (fdhCvSig P)) (ĩ : List ℕ) (v : Val (fdhCvSig P))
    (h12 : m.arr 12 ĩ = none) : fdhCvRomRec P (m.write ĩ [(11, v)]) = fdhCvRomRec P m := by
  funext y d
  apply propext
  simp only [fdhCvRomRec, Mem.write]
  constructor
  · rintro (h | ⟨j, h11, h12'⟩)
    · exact Or.inl (by simpa using h)
    · have hj : j ≠ ĩ := by
        rintro rfl
        simp [h12] at h12'
      exact Or.inr ⟨j, by simpa [hj] using h11, by simpa using h12'⟩
  · rintro (h | ⟨j, h11, h12'⟩)
    · exact Or.inl (by simpa using h)
    · have hj : j ≠ ĩ := by
        rintro rfl
        simp [h12] at h12'
      exact Or.inr ⟨j, by simpa [hj] using h11, by simpa using h12'⟩

variable {P} in
/-- **A write of the argument of a query at an index without a draw keeps the image.** -/
theorem fdhCvRomF_write₉ (m : Mem (fdhCvSig P)) (ĩ : List ℕ) (v : Val (fdhCvSig P))
    (h14 : m.arr 14 ĩ = none) : fdhCvRomF P (m.write ĩ [(9, v)]) = fdhCvRomF P m :=
  fdhCvRomF_eq_of (fun x h9 _ => by simp [Mem.write, Function.update_of_ne h9])
    (fdhCvRomRec_write₉ m ĩ v h14) rfl rfl

variable {P} in
/-- A write of `11` at an index without a draw keeps the image. -/
theorem fdhCvRomF_write₁₁ (m : Mem (fdhCvSig P)) (ĩ : List ℕ) (v : Val (fdhCvSig P))
    (h12 : m.arr 12 ĩ = none) : fdhCvRomF P (m.write ĩ [(11, v)]) = fdhCvRomF P m :=
  fdhCvRomF_eq_of (fun x _ h11 => by simp [Mem.write, Function.update_of_ne h11])
    (fdhCvRomRec_write₁₁ m ĩ v h12) rfl rfl

variable {P} in
/-- Values of the same type code are equal exactly when their elements are. -/
theorem fdhCvVal_inj {t : FdhCvTy} {a b : fdhCvCar P t}
    (h : (⟨t, a⟩ : Val (fdhCvSig P)) = ⟨t, b⟩) : a = b :=
  eq_of_heq (Sigma.mk.inj_iff.1 h).2

variable {P} in
/-- **The recorded table after a draw of `OH`**: the message recorded at the drawn value, and the
earlier records. -/
theorem fdhCvRomRec_draw₁₄ (m : Mem (fdhCvSig P)) (ĩ : List ℕ) (y : P.bitstring) (d : P.D)
    (h14 : m.arr 14 ĩ = none) (y' : P.bitstring) (d' : P.D) :
    fdhCvRomRec P ((m.write ĩ [(9, ⟨FdhCvTy.bitstring, y⟩)]).write ĩ [(14, ⟨FdhCvTy.D, d⟩)]) y' d' ↔
      (y' = y ∧ d' = d) ∨ fdhCvRomRec P m y' d' := by
  simp only [fdhCvRomRec, Mem.write]
  constructor
  · rintro (⟨j, h9, h14'⟩ | h)
    · by_cases hj : j = ĩ
      · subst hj
        simp at h9 h14'
        exact Or.inl ⟨fdhCvVal_inj h9.symm, fdhCvVal_inj h14'.symm⟩
      · exact Or.inr (Or.inl ⟨j, by simpa [hj] using h9, by simpa [hj] using h14'⟩)
    · exact Or.inr (Or.inr (by simpa using h))
  · rintro (⟨rfl, rfl⟩ | ⟨j, h9, h14'⟩ | h)
    · exact Or.inl ⟨ĩ, by simp, by simp⟩
    · have hj : j ≠ ĩ := by
        rintro rfl
        simp [h14] at h14'
      exact Or.inl ⟨j, by simpa [hj] using h9, by simpa [hj] using h14'⟩
    · exact Or.inr (by simpa using h)

variable {P} in
/-- **The recorded table after a draw of `OS`**. -/
theorem fdhCvRomRec_draw₁₂ (m : Mem (fdhCvSig P)) (ĩ : List ℕ) (y : P.bitstring) (d : P.D)
    (h12 : m.arr 12 ĩ = none) (y' : P.bitstring) (d' : P.D) :
    fdhCvRomRec P ((m.write ĩ [(11, ⟨FdhCvTy.bitstring, y⟩)]).write ĩ
      [(12, ⟨FdhCvTy.D, d⟩)]) y' d' ↔
      (y' = y ∧ d' = d) ∨ fdhCvRomRec P m y' d' := by
  simp only [fdhCvRomRec, Mem.write]
  constructor
  · rintro (h | ⟨j, h11, h12'⟩)
    · exact Or.inr (Or.inl (by simpa using h))
    · by_cases hj : j = ĩ
      · subst hj
        simp at h11 h12'
        exact Or.inl ⟨fdhCvVal_inj h11.symm, fdhCvVal_inj h12'.symm⟩
      · exact Or.inr (Or.inr ⟨j, by simpa [hj] using h11, by simpa [hj] using h12'⟩)
  · rintro (⟨rfl, rfl⟩ | h | ⟨j, h11, h12'⟩)
    · exact Or.inr ⟨ĩ, by simp, by simp⟩
    · exact Or.inl (by simpa using h)
    · have hj : j ≠ ĩ := by
        rintro rfl
        simp [h12] at h12'
      exact Or.inr ⟨j, by simpa [hj] using h11, by simpa [hj] using h12'⟩

variable {P} in
/-- The table read off the arrays, from records equivalent to the earlier ones and a new message
recorded at a value. -/
theorem fdhCvRomTab_of_rec {m m' : Mem (fdhCvSig P)} {y : P.bitstring} {d : P.D}
    (hy : ∀ d', ¬ fdhCvRomRec P m y d')
    (h : ∀ y' d', fdhCvRomRec P m' y' d' ↔ (y' = y ∧ d' = d) ∨ fdhCvRomRec P m y' d') :
    fdhCvRomTab P m' = Function.update (fdhCvRomTab P m) y (some d) := by
  funext y'
  by_cases hy' : y' = y
  · subst hy'
    have hex : ∃ d', fdhCvRomRec P m' y' d' := ⟨d, (h _ _).2 (Or.inl ⟨rfl, rfl⟩)⟩
    rw [Function.update_self]
    unfold fdhCvRomTab
    split
    · next h' =>
      rw [Option.some.injEq]
      rcases (h _ _).1 h'.choose_spec with ⟨-, hd⟩ | hr
      · exact hd
      · exact absurd hr (hy _)
    · next h' => exact absurd hex h'
  · have hr : fdhCvRomRec P m' y' = fdhCvRomRec P m y' := by
      funext d'
      apply propext
      rw [h]
      simp [hy']
    rw [Function.update_of_ne hy']
    unfold fdhCvRomTab
    rw [hr]

variable {P} in
/-- **The image after a draw of `OH`**: the drawn value under the tag of the draw of the right side
and the message recorded in the table of the cell. -/
theorem fdhCvRomF_draw₁₄ (m : Mem (fdhCvSig P)) (ĩ : List ℕ) (y : P.bitstring) (d : P.D)
    (h14 : m.arr 14 ĩ = none) (hy : ∀ d', ¬ fdhCvRomRec P m y d') :
    fdhCvRomF P ((m.write ĩ [(9, ⟨FdhCvTy.bitstring, y⟩)]).write ĩ [(14, ⟨FdhCvTy.D, d⟩)]) =
      { ((fdhCvRomF P m).write ĩ [(fdhCvTagH, ⟨FdhCvTy.D, d⟩)]) with
        cell := Function.update (fdhCvRomF P m).cell 0
          ⟨FdhCvTy.tab_hash, Function.update (fdhCvRomTab P m) y (some d)⟩ } := by
  have htab := fdhCvRomTab_of_rec hy (fdhCvRomRec_draw₁₄ m ĩ y d h14)
  unfold fdhCvRomF
  rw [htab]
  simp only [Mem.write, Mem.mk.injEq, and_true, Function.update_idem]
  funext x
  have hHS : fdhCvTagH ≠ fdhCvTagS := by
    simp only [fdhCvTagS, fdhCvTagH, plugTag, callKey, List.foldr, Nat.pair]
    norm_num
  by_cases hH : x = fdhCvTagH
  · subst hH
    simp
  by_cases hS : x = fdhCvTagS
  · subst hS
    simp [hH]
  by_cases hd : x ∈ fdhCvRomDrop
  · simp [hH, hS, hd]
  · have h9 : x ≠ 9 := fun h => hd (by simp [h, fdhCvRomDrop])
    have h14' : x ≠ 14 := fun h => hd (by simp [h, fdhCvRomDrop])
    simp [hH, hS, hd, Function.update_of_ne h9, Function.update_of_ne h14']

variable {P} in
/-- **The image after a draw of `OS`**. -/
theorem fdhCvRomF_draw₁₂ (m : Mem (fdhCvSig P)) (ĩ : List ℕ) (y : P.bitstring) (d : P.D)
    (h12 : m.arr 12 ĩ = none) (hy : ∀ d', ¬ fdhCvRomRec P m y d') :
    fdhCvRomF P ((m.write ĩ [(11, ⟨FdhCvTy.bitstring, y⟩)]).write ĩ [(12, ⟨FdhCvTy.D, d⟩)]) =
      { ((fdhCvRomF P m).write ĩ [(fdhCvTagS, ⟨FdhCvTy.D, d⟩)]) with
        cell := Function.update (fdhCvRomF P m).cell 0
          ⟨FdhCvTy.tab_hash, Function.update (fdhCvRomTab P m) y (some d)⟩ } := by
  have htab := fdhCvRomTab_of_rec hy (fdhCvRomRec_draw₁₂ m ĩ y d h12)
  unfold fdhCvRomF
  rw [htab]
  simp only [Mem.write, Mem.mk.injEq, and_true, Function.update_idem]
  funext x
  have hHS : fdhCvTagH ≠ fdhCvTagS := by
    simp only [fdhCvTagS, fdhCvTagH, plugTag, callKey, List.foldr, Nat.pair]
    norm_num
  by_cases hH : x = fdhCvTagH
  · subst hH
    simp [Function.update_of_ne hHS]
  by_cases hS : x = fdhCvTagS
  · subst hS
    simp [Ne.symm hHS]
  by_cases hd : x ∈ fdhCvRomDrop
  · simp [hH, hS, hd]
  · have h11 : x ≠ 11 := fun h => hd (by simp [h, fdhCvRomDrop])
    have h12' : x ≠ 12 := fun h => hd (by simp [h, fdhCvRomDrop])
    simp [hH, hS, hd, Function.update_of_ne h11, Function.update_of_ne h12']

/-! ## Interpretations of the table operations -/

section Interp

variable {P}

/-- The membership test of a table. -/
theorem fdhCv_interp_hash_mem (t : P.bitstring → Option P.D) (y : P.bitstring) :
    (fdhCvSig P).interp FdhCvFn.hash_mem [⟨FdhCvTy.tab_hash, t⟩, ⟨FdhCvTy.bitstring, y⟩] =
      (fdhCvSig P).boolVal (t y).isSome := rfl

/-- The lookup in a table. -/
theorem fdhCv_interp_hash_lookup (t : P.bitstring → Option P.D) (y : P.bitstring) :
    (fdhCvSig P).interp FdhCvFn.hash_lookup [⟨FdhCvTy.tab_hash, t⟩, ⟨FdhCvTy.bitstring, y⟩] =
      ⟨FdhCvTy.D, (t y).getD default⟩ := rfl

/-- A table with a message recorded. -/
theorem fdhCv_interp_hash_cons (t : P.bitstring → Option P.D) (y : P.bitstring) (d : P.D) :
    (fdhCvSig P).interp FdhCvFn.hash_cons
      [⟨FdhCvTy.bitstring, y⟩, ⟨FdhCvTy.D, d⟩, ⟨FdhCvTy.tab_hash, t⟩] =
      ⟨FdhCvTy.tab_hash, Function.update t y (some d)⟩ := rfl

/-- The equality test of bitstrings. -/
theorem fdhCv_interp_eq_bitstring (a b : P.bitstring) :
    (fdhCvSig P).interp FdhCvFn.eq_bitstring [⟨FdhCvTy.bitstring, a⟩, ⟨FdhCvTy.bitstring, b⟩] =
      (fdhCvSig P).boolVal (decide (a = b)) := rfl

/-- The equality test of elements of `D`. -/
theorem fdhCv_interp_eq_D (a b : P.D) :
    (fdhCvSig P).interp FdhCvFn.eq_D [⟨FdhCvTy.D, a⟩, ⟨FdhCvTy.D, b⟩] =
      (fdhCvSig P).boolVal (decide (a = b)) := rfl

/-- The two Boolean values differ. -/
theorem fdhCv_boolVal_ne : (fdhCvSig P).boolVal false ≠ (fdhCvSig P).boolVal true := by
  intro h
  exact Bool.false_ne_true (fdhCvVal_inj h)

end Interp

variable {S : CvSig} {ρ : ParamVal} {FL FR : Mem S → Mem S} {α : Type} in
/-- Simulation at a write of a cell of the right program only. -/
theorem sim_setCellR {c : CellId} {v : Val S} {kR : Unit → Prog S (ImpSig.empty S) α}
    {pL : Prog S (ImpSig.empty S) α} {sL sR : HSt S}
    (h : Sim ρ FL FR pL (kR ()) sL ({ sR.1 with cell := Function.update sR.1.cell c v }, sR.2)) :
    Sim ρ FL FR pL (.liftBind (CvOp.setCell c v) kR) sL sR := h

variable {P} in
/-- A value whose type code is `t` is an element of the carrier of `t`. -/
theorem fdhCvVal_of_ty {v : Val (fdhCvSig P)} {t : FdhCvTy} (h : v.1 = t) :
    ∃ c : fdhCvCar P t, v = ⟨t, c⟩ := by
  obtain ⟨t', c⟩ := v
  change t' = t at h
  subst h
  exact ⟨c, rfl⟩

variable {P} in
/-- The cell of the image holds the table read off the arrays. -/
theorem fdhCvRomF_cell₀ (m : Mem (fdhCvSig P)) :
    (fdhCvRomF P m).cell 0 = ⟨FdhCvTy.tab_hash, fdhCvRomTab P m⟩ := by
  simp [fdhCvRomF]

variable {P} in
/-- The image keeps the arrays of the variables neither dropped nor tags. -/
theorem fdhCvRomF_arr (m : Mem (fdhCvSig P)) {x : Var} (hx : x ∉ fdhCvRomDrop) (hx' : x < 100) :
    (fdhCvRomF P m).arr x = m.arr x := by
  simp [fdhCvRomF, fdhCvTagH_ne hx', fdhCvTagS_ne hx', hx]

variable {P} in
/-- **A functional table holds its records.** -/
theorem fdhCvRomTab_of_rec_fun {m : Mem (fdhCvSig P)}
    (hf : ∀ y d d', fdhCvRomRec P m y d → fdhCvRomRec P m y d' → d = d') {y : P.bitstring}
    {d : P.D} (h : fdhCvRomRec P m y d) : fdhCvRomTab P m y = some d := by
  have hex : ∃ d', fdhCvRomRec P m y d' := ⟨d, h⟩
  unfold fdhCvRomTab
  split
  · next h' => exact congrArg some (hf _ _ _ h'.choose_spec h)
  · next h' => exact absurd hex h'

variable {P} in
/-- A table without a record of a message does not hold it. -/
theorem fdhCvRomTab_of_not_rec {m : Mem (fdhCvSig P)} {y : P.bitstring}
    (h : ∀ d, ¬ fdhCvRomRec P m y d) : fdhCvRomTab P m y = none := by
  unfold fdhCvRomTab
  split
  · next h' => exact absurd h'.choose_spec (h _)
  · rfl

/-! ## The bodies simulate each other -/

variable {P} in
/-- **The body of `OH` in game 2 and in the plugged right side simulate each other.** -/
theorem fdhCvOH₂_sim (ρ : ParamVal) (i : ℕ) (m : Mem (fdhCvSig P))
    (hm : fdhCvRomMemOk ρ m) (h14 : m.arr 14 [i] = none) (y : P.bitstring)
    (h2 : m.arr 2 [i] = some ⟨FdhCvTy.bitstring, y⟩)
    (e : List ((fdhCvSig P).EvName × List (Val (fdhCvSig P)))) :
    Sim ρ (fun m => fdhCvRomF P (m.erase fdhCvRomXL)) (Mem.erase fdhCvRomXR)
      ((fdhCvOH₂ P).lower ρ [(0, i)]) ((fdhCvOHR P).lower ρ [(0, i)]) (m, e)
      (fdhCvRomF P m, e) := by
  simp only [fdhCvOH₂, fdhCvOHR, Body.lower]
  refine sim_readL ?_
  refine sim_writeL ?_
  have e2 : (Exp.evalList (m.env [(0, i)]) [Exp.var 2 [Exp.idx 0]]).headD (fdhCvSig P).dfltVal =
      ⟨FdhCvTy.bitstring, y⟩ := by
    simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.get, h2]
  simp only [e2]
  refine sim_findL fun r hr => ?_
  refine sim_readR ρ ?_
  rcases r with _ | ⟨_ | _ | j, vs⟩
  · have hno : ∀ d, ¬ fdhCvRomRec P m y d := by
      rintro d (⟨ĩ, h9, h14'⟩ | ⟨ĩ, h11, h12'⟩)
      · obtain ⟨u, rfl, hu⟩ := hm.2.2.2.2.2.1 ĩ (by rw [h14']; rfl)
        have hui : [u] ≠ [i] := by
          intro h
          rw [h, h14] at h14'
          cases h14'
        refine FindQ.none_not_mem_support ρ _ _ _ (jv := (0, [u])) ?_ rfl ?_ hr
        · simp [FindQ.cands, Branches.query, tuples, hu]
        · simp [FindBr.holds, Mem.env, Exp.eval, Exp.evalList, findBind, Mem.write, IdxEnv.vals,
            IdxEnv.get, Function.update_of_ne hui, h9, h14', fdhCv_interp_eq_bitstring]
      · obtain ⟨u, rfl, hu⟩ := hm.2.2.2.2.2.2 ĩ (by rw [h12']; rfl)
        refine FindQ.none_not_mem_support ρ _ _ _ (jv := (1, [u])) ?_ rfl ?_ hr
        · simp [FindQ.cands, Branches.query, tuples, hu]
        · simp [FindBr.holds, Mem.env, Exp.eval, Exp.evalList, findBind, Mem.write, IdxEnv.vals,
            IdxEnv.get, h11, h12', fdhCv_interp_eq_bitstring]
    have htab := fdhCvRomTab_of_not_rec hno
    have hF2 : (fdhCvRomF P m).arr 2 = m.arr 2 :=
      fdhCvRomF_arr m (by simp [fdhCvRomDrop, fdhCvRomXL, fdhCvRomXR]) (by decide)
    have hmemv : Exp.evalList ((fdhCvRomF P m).env [(0, i)])
        [Exp.app FdhCvFn.hash_mem [Exp.cell 0, Exp.var 2 [Exp.idx 0]]] =
          [(fdhCvSig P).boolVal false] := by
      simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.get, fdhCvRomF_cell₀, hF2, h2,
        fdhCv_interp_hash_mem, htab]
    dsimp only
    rw [hmemv, List.headD_cons, ite_eq_right fdhCv_boolVal_ne]
    refine sim_sample fun d _ => sim_write ?_
    refine sim_readR ρ ?_
    dsimp only
    have h2H : (2 : Var) ≠ fdhCvTagH := fdhCvTagH_ne (by decide)
    have hcons : (Exp.evalList (((fdhCvRomF P m).write (IdxEnv.vals [(0, i)])
        [(fdhCvTagH, ⟨FdhCvTy.D, d⟩)]).env [(0, i)])
        [Exp.app FdhCvFn.hash_cons [Exp.var 2 [Exp.idx 0], Exp.var fdhCvTagH [Exp.idx 0],
          Exp.cell 0]]).headD (fdhCvSig P).dfltVal =
          ⟨FdhCvTy.tab_hash, Function.update (fdhCvRomTab P m) y (some d)⟩ := by
      simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.get, Mem.write, IdxEnv.vals,
        fdhCvRomF_cell₀, Function.update_of_ne h2H, hF2, h2]
      exact fdhCv_interp_hash_cons _ _ _
    rw [hcons]
    refine sim_setCellR ?_
    refine sim_readR ρ ?_
    refine sim_writeR ρ ?_
    refine sim_read ?_ (sim_pure _ ?_ rfl)
    · have h21H : (21 : Var) ≠ fdhCvTagH := fdhCvTagH_ne (by decide)
      simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.get, Mem.write, IdxEnv.vals,
        Function.update_of_ne h21H]
    · dsimp only
      rw [Mem.erase_write_of_mem fdhCvRomXR _ [(21, _)] _ (by simp [fdhCvRomXR]), fdhCvRomF_erase,
        show IdxEnv.vals [(0, i)] = [i] from rfl, fdhCvRomF_draw₁₄ m [i] y d h14 hno]
      rfl
  · obtain ⟨br, hbr, hh⟩ := FindQ.holds_of_mem_support ρ _ _ _ _ hr
    have hc := FindQ.mem_cands_of_mem_support ρ _ _ _ hr
    have ht := FindQ.mem_tuples_of_mem_cands ρ _ hc hbr
    simp only [Branches.query, List.getElem?_cons_zero, Option.some.injEq] at hbr
    subst hbr
    simp only [List.map_cons, List.map_nil, tuples, List.mem_flatMap, List.mem_range,
      List.mem_singleton] at ht
    obtain ⟨u, hu, -, rfl⟩ := ht
    simp [FindBr.holds, Mem.env, Exp.eval, Exp.evalList, findBind, Mem.write, IdxEnv.vals,
      IdxEnv.get] at hh
    have hui : [u] ≠ [i] := by
      intro h
      rw [h, h14] at hh
      simp at hh
    rw [Function.update_of_ne hui] at hh
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hh.1.1
    obtain ⟨v14, hv14⟩ := Option.isSome_iff_exists.1 hh.1.2
    obtain ⟨y', rfl⟩ := fdhCvVal_of_ty (hm.1 _ _ hw)
    obtain ⟨d, rfl⟩ := fdhCvVal_of_ty (hm.2.2.1 _ _ hv14)
    rw [hw, Option.getD_some, fdhCv_interp_eq_bitstring] at hh
    have hyy : y = y' := of_decide_eq_true (fdhCvVal_inj hh.2)
    subst hyy
    have hrec : fdhCvRomRec P m y d := Or.inl ⟨[u], hw, hv14⟩
    have htab := fdhCvRomTab_of_rec_fun hm.2.2.2.2.1 hrec
    dsimp only
    refine sim_writeL ?_
    simp only [Branches.lowerAt, Body.lower]
    have hF2 : (fdhCvRomF P m).arr 2 = m.arr 2 :=
      fdhCvRomF_arr m (by simp [fdhCvRomDrop, fdhCvRomXL, fdhCvRomXR]) (by decide)
    have hmemv : Exp.evalList ((fdhCvRomF P m).env [(0, i)])
        [Exp.app FdhCvFn.hash_mem [Exp.cell 0, Exp.var 2 [Exp.idx 0]]] =
          [(fdhCvSig P).boolVal true] := by
      simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.get, fdhCvRomF_cell₀, hF2, h2,
        fdhCv_interp_hash_mem, htab]
    rw [hmemv, List.headD_cons, ite_eq_left_of_eq_true _ _ (eq_self _)]
    refine sim_readR ρ ?_
    have hlk : Exp.evalList ((fdhCvRomF P m).env [(0, i)])
        [Exp.app FdhCvFn.hash_lookup [Exp.cell 0, Exp.var 2 [Exp.idx 0]]] =
          [⟨FdhCvTy.D, d⟩] := by
      simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.get, fdhCvRomF_cell₀, hF2, h2,
        fdhCv_interp_hash_lookup, htab]
    rw [hlk, List.headD_cons]
    refine sim_writeR ρ ?_
    refine sim_read ?_ (sim_pure _ ?_ rfl)
    · simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.get, Mem.write, IdxEnv.vals, findBind,
        Branches.vars, Branches.query, hv14]
    · dsimp only
      rw [show IdxEnv.vals [(0, i)] = [i] from rfl,
        Mem.erase_write_of_mem fdhCvRomXL _ (findBind _ _) _ (by simp [findBind, Branches.vars,
          Branches.query, fdhCvRomXL]),
        Mem.erase_write_of_mem fdhCvRomXR _ [(21, _)] _ (by simp [fdhCvRomXR]), fdhCvRomF_erase,
        fdhCvRomF_write₉ _ _ _ h14]
  · obtain ⟨br, hbr, hh⟩ := FindQ.holds_of_mem_support ρ _ _ _ _ hr
    have hc := FindQ.mem_cands_of_mem_support ρ _ _ _ hr
    have ht := FindQ.mem_tuples_of_mem_cands ρ _ hc hbr
    simp only [Branches.query, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hbr
    subst hbr
    simp only [List.map_cons, List.map_nil, tuples, List.mem_flatMap, List.mem_range,
      List.mem_singleton] at ht
    obtain ⟨u, hu, -, rfl⟩ := ht
    simp [FindBr.holds, Mem.env, Exp.eval, Exp.evalList, findBind, Mem.write, IdxEnv.vals,
      IdxEnv.get] at hh
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hh.1.1
    obtain ⟨v12, hv12⟩ := Option.isSome_iff_exists.1 hh.1.2
    obtain ⟨y', rfl⟩ := fdhCvVal_of_ty (hm.2.1 _ _ hw)
    obtain ⟨d, rfl⟩ := fdhCvVal_of_ty (hm.2.2.2.1 _ _ hv12)
    rw [hw, Option.getD_some, fdhCv_interp_eq_bitstring] at hh
    have hyy : y = y' := of_decide_eq_true (fdhCvVal_inj hh.2)
    subst hyy
    have hrec : fdhCvRomRec P m y d := Or.inr ⟨[u], hw, hv12⟩
    have htab := fdhCvRomTab_of_rec_fun hm.2.2.2.2.1 hrec
    dsimp only
    refine sim_writeL ?_
    simp only [Branches.lowerAt, Body.lower]
    have hF2 : (fdhCvRomF P m).arr 2 = m.arr 2 :=
      fdhCvRomF_arr m (by simp [fdhCvRomDrop, fdhCvRomXL, fdhCvRomXR]) (by decide)
    have hmemv : Exp.evalList ((fdhCvRomF P m).env [(0, i)])
        [Exp.app FdhCvFn.hash_mem [Exp.cell 0, Exp.var 2 [Exp.idx 0]]] =
          [(fdhCvSig P).boolVal true] := by
      simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.get, fdhCvRomF_cell₀, hF2, h2,
        fdhCv_interp_hash_mem, htab]
    rw [hmemv, List.headD_cons, ite_eq_left_of_eq_true _ _ (eq_self _)]
    refine sim_readR ρ ?_
    have hlk : Exp.evalList ((fdhCvRomF P m).env [(0, i)])
        [Exp.app FdhCvFn.hash_lookup [Exp.cell 0, Exp.var 2 [Exp.idx 0]]] =
          [⟨FdhCvTy.D, d⟩] := by
      simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.get, fdhCvRomF_cell₀, hF2, h2,
        fdhCv_interp_hash_lookup, htab]
    rw [hlk, List.headD_cons]
    refine sim_writeR ρ ?_
    refine sim_read ?_ (sim_pure _ ?_ rfl)
    · simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.get, Mem.write, IdxEnv.vals, findBind,
        Branches.vars, Branches.query, hv12]
    · dsimp only
      rw [show IdxEnv.vals [(0, i)] = [i] from rfl,
        Mem.erase_write_of_mem fdhCvRomXL _ (findBind _ _) _ (by simp [findBind, Branches.vars,
          Branches.query, fdhCvRomXL]),
        Mem.erase_write_of_mem fdhCvRomXR _ [(21, _)] _ (by simp [fdhCvRomXR]), fdhCvRomF_erase,
        fdhCvRomF_write₉ _ _ _ h14]
  · obtain ⟨br, hbr, -⟩ := FindQ.holds_of_mem_support ρ _ _ _ _ hr
    simp [Branches.query] at hbr

variable {P} in
/-- **The body of `OS` in game 2 and in the plugged right side simulate each other.** -/
theorem fdhCvOS₂_sim (ρ : ParamVal) (i : ℕ) (m : Mem (fdhCvSig P))
    (hm : fdhCvRomMemOk ρ m) (h12 : m.arr 12 [i] = none) (y : P.bitstring)
    (h3 : m.arr 3 [i] = some ⟨FdhCvTy.bitstring, y⟩)
    (e : List ((fdhCvSig P).EvName × List (Val (fdhCvSig P)))) :
    Sim ρ (fun m => fdhCvRomF P (m.erase fdhCvRomXL)) (Mem.erase fdhCvRomXR)
      ((fdhCvOS₂ P).lower ρ [(1, i)]) ((fdhCvOSR P).lower ρ [(1, i)]) (m, e)
      (fdhCvRomF P m, e) := by
  simp only [fdhCvOS₂, fdhCvOSR, Body.lower]
  refine sim_readL ?_
  refine sim_writeL ?_
  have e3 : (Exp.evalList (m.env [(1, i)]) [Exp.var 3 [Exp.idx 1]]).headD (fdhCvSig P).dfltVal =
      ⟨FdhCvTy.bitstring, y⟩ := by
    simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.get, h3]
  simp only [e3]
  have hF4 : (fdhCvRomF P m).arr 4 = m.arr 4 :=
    fdhCvRomF_arr m (by simp [fdhCvRomDrop, fdhCvRomXL, fdhCvRomXR]) (by decide)
  have h4S : (4 : Var) ≠ fdhCvTagS := fdhCvTagS_ne (by decide)
  refine sim_findL fun r hr => ?_
  refine sim_readR ρ ?_
  rcases r with _ | ⟨_ | _ | j, vs⟩
  · have hno : ∀ d, ¬ fdhCvRomRec P m y d := by
      rintro d (⟨ĩ, h9, h14'⟩ | ⟨ĩ, h11, h12'⟩)
      · obtain ⟨u, rfl, hu⟩ := hm.2.2.2.2.2.1 ĩ (by rw [h14']; rfl)
        refine FindQ.none_not_mem_support ρ _ _ _ (jv := (0, [u])) ?_ rfl ?_ hr
        · simp [FindQ.cands, Branches.query, tuples, hu]
        · simp [FindBr.holds, Mem.env, Exp.eval, Exp.evalList, findBind, Mem.write, IdxEnv.vals,
            IdxEnv.get, h9, h14', fdhCv_interp_eq_bitstring]
      · obtain ⟨u, rfl, hu⟩ := hm.2.2.2.2.2.2 ĩ (by rw [h12']; rfl)
        have hui : [u] ≠ [i] := by
          intro h
          rw [h, h12] at h12'
          cases h12'
        refine FindQ.none_not_mem_support ρ _ _ _ (jv := (1, [u])) ?_ rfl ?_ hr
        · simp [FindQ.cands, Branches.query, tuples, hu]
        · simp [FindBr.holds, Mem.env, Exp.eval, Exp.evalList, findBind, Mem.write, IdxEnv.vals,
            IdxEnv.get, Function.update_of_ne hui, h11, h12', fdhCv_interp_eq_bitstring]
    have htab := fdhCvRomTab_of_not_rec hno
    have hF3 : (fdhCvRomF P m).arr 3 = m.arr 3 :=
      fdhCvRomF_arr m (by simp [fdhCvRomDrop, fdhCvRomXL, fdhCvRomXR]) (by decide)
    have hmemv : Exp.evalList ((fdhCvRomF P m).env [(1, i)])
        [Exp.app FdhCvFn.hash_mem [Exp.cell 0, Exp.var 3 [Exp.idx 1]]] =
          [(fdhCvSig P).boolVal false] := by
      simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.get, fdhCvRomF_cell₀, hF3, h3,
        fdhCv_interp_hash_mem, htab]
    dsimp only
    rw [hmemv, List.headD_cons, ite_eq_right fdhCv_boolVal_ne]
    refine sim_sample fun d _ => sim_write ?_
    refine sim_readR ρ ?_
    dsimp only
    have h3S : (3 : Var) ≠ fdhCvTagS := fdhCvTagS_ne (by decide)
    have hcons : (Exp.evalList (((fdhCvRomF P m).write (IdxEnv.vals [(1, i)])
        [(fdhCvTagS, ⟨FdhCvTy.D, d⟩)]).env [(1, i)])
        [Exp.app FdhCvFn.hash_cons [Exp.var 3 [Exp.idx 1], Exp.var fdhCvTagS [Exp.idx 1],
          Exp.cell 0]]).headD (fdhCvSig P).dfltVal =
          ⟨FdhCvTy.tab_hash, Function.update (fdhCvRomTab P m) y (some d)⟩ := by
      simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.get, Mem.write, IdxEnv.vals,
        fdhCvRomF_cell₀, Function.update_of_ne h3S, hF3, h3]
      exact fdhCv_interp_hash_cons _ _ _
    rw [hcons]
    refine sim_setCellR ?_
    refine sim_readR ρ ?_
    refine sim_writeR ρ ?_
    refine sim_read ?_ (sim_pure _ ?_ rfl)
    · have h22S : (22 : Var) ≠ fdhCvTagS := fdhCvTagS_ne (by decide)
      simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.get, Mem.write, IdxEnv.vals,
        Function.update_of_ne h22S, Function.update_of_ne h4S, hF4]
    · dsimp only
      rw [Mem.erase_write_of_mem fdhCvRomXR _ [(22, _)] _ (by simp [fdhCvRomXR]), fdhCvRomF_erase,
        show IdxEnv.vals [(1, i)] = [i] from rfl, fdhCvRomF_draw₁₂ m [i] y d h12 hno]
      rfl
  · obtain ⟨br, hbr, hh⟩ := FindQ.holds_of_mem_support ρ _ _ _ _ hr
    have hc := FindQ.mem_cands_of_mem_support ρ _ _ _ hr
    have ht := FindQ.mem_tuples_of_mem_cands ρ _ hc hbr
    simp only [Branches.query, List.getElem?_cons_zero, Option.some.injEq] at hbr
    subst hbr
    simp only [List.map_cons, List.map_nil, tuples, List.mem_flatMap, List.mem_range,
      List.mem_singleton] at ht
    obtain ⟨u, hu, -, rfl⟩ := ht
    simp [FindBr.holds, Mem.env, Exp.eval, Exp.evalList, findBind, Mem.write, IdxEnv.vals,
      IdxEnv.get] at hh
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hh.1.1
    obtain ⟨v14, hv14⟩ := Option.isSome_iff_exists.1 hh.1.2
    obtain ⟨y', rfl⟩ := fdhCvVal_of_ty (hm.1 _ _ hw)
    obtain ⟨d, rfl⟩ := fdhCvVal_of_ty (hm.2.2.1 _ _ hv14)
    rw [hw, Option.getD_some, fdhCv_interp_eq_bitstring] at hh
    have hyy : y = y' := of_decide_eq_true (fdhCvVal_inj hh.2)
    subst hyy
    have hrec : fdhCvRomRec P m y d := Or.inl ⟨[u], hw, hv14⟩
    have htab := fdhCvRomTab_of_rec_fun hm.2.2.2.2.1 hrec
    dsimp only
    refine sim_writeL ?_
    simp only [Branches.lowerAt, Body.lower]
    have hF3 : (fdhCvRomF P m).arr 3 = m.arr 3 :=
      fdhCvRomF_arr m (by simp [fdhCvRomDrop, fdhCvRomXL, fdhCvRomXR]) (by decide)
    have hmemv : Exp.evalList ((fdhCvRomF P m).env [(1, i)])
        [Exp.app FdhCvFn.hash_mem [Exp.cell 0, Exp.var 3 [Exp.idx 1]]] =
          [(fdhCvSig P).boolVal true] := by
      simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.get, fdhCvRomF_cell₀, hF3, h3,
        fdhCv_interp_hash_mem, htab]
    rw [hmemv, List.headD_cons, ite_eq_left_of_eq_true _ _ (eq_self _)]
    refine sim_readR ρ ?_
    have hlk : Exp.evalList ((fdhCvRomF P m).env [(1, i)])
        [Exp.app FdhCvFn.hash_lookup [Exp.cell 0, Exp.var 3 [Exp.idx 1]]] =
          [⟨FdhCvTy.D, d⟩] := by
      simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.get, fdhCvRomF_cell₀, hF3, h3,
        fdhCv_interp_hash_lookup, htab]
    rw [hlk, List.headD_cons]
    refine sim_writeR ρ ?_
    refine sim_read ?_ (sim_pure _ ?_ rfl)
    · simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.get, Mem.write, IdxEnv.vals, findBind,
        Branches.vars, Branches.query, hv14, hF4]
    · dsimp only
      rw [show IdxEnv.vals [(1, i)] = [i] from rfl,
        Mem.erase_write_of_mem fdhCvRomXL _ (findBind _ _) _ (by simp [findBind, Branches.vars,
          Branches.query, fdhCvRomXL]),
        Mem.erase_write_of_mem fdhCvRomXR _ [(22, _)] _ (by simp [fdhCvRomXR]), fdhCvRomF_erase,
        fdhCvRomF_write₁₁ _ _ _ h12]
  · obtain ⟨br, hbr, hh⟩ := FindQ.holds_of_mem_support ρ _ _ _ _ hr
    have hc := FindQ.mem_cands_of_mem_support ρ _ _ _ hr
    have ht := FindQ.mem_tuples_of_mem_cands ρ _ hc hbr
    simp only [Branches.query, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hbr
    subst hbr
    simp only [List.map_cons, List.map_nil, tuples, List.mem_flatMap, List.mem_range,
      List.mem_singleton] at ht
    obtain ⟨u, hu, -, rfl⟩ := ht
    simp [FindBr.holds, Mem.env, Exp.eval, Exp.evalList, findBind, Mem.write, IdxEnv.vals,
      IdxEnv.get] at hh
    have hui : [u] ≠ [i] := by
      intro h
      rw [h, h12] at hh
      simp at hh
    rw [Function.update_of_ne hui] at hh
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hh.1.1
    obtain ⟨v12, hv12⟩ := Option.isSome_iff_exists.1 hh.1.2
    obtain ⟨y', rfl⟩ := fdhCvVal_of_ty (hm.2.1 _ _ hw)
    obtain ⟨d, rfl⟩ := fdhCvVal_of_ty (hm.2.2.2.1 _ _ hv12)
    rw [hw, Option.getD_some, fdhCv_interp_eq_bitstring] at hh
    have hyy : y = y' := of_decide_eq_true (fdhCvVal_inj hh.2)
    subst hyy
    have hrec : fdhCvRomRec P m y d := Or.inr ⟨[u], hw, hv12⟩
    have htab := fdhCvRomTab_of_rec_fun hm.2.2.2.2.1 hrec
    dsimp only
    refine sim_writeL ?_
    simp only [Branches.lowerAt, Body.lower]
    have hF3 : (fdhCvRomF P m).arr 3 = m.arr 3 :=
      fdhCvRomF_arr m (by simp [fdhCvRomDrop, fdhCvRomXL, fdhCvRomXR]) (by decide)
    have hmemv : Exp.evalList ((fdhCvRomF P m).env [(1, i)])
        [Exp.app FdhCvFn.hash_mem [Exp.cell 0, Exp.var 3 [Exp.idx 1]]] =
          [(fdhCvSig P).boolVal true] := by
      simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.get, fdhCvRomF_cell₀, hF3, h3,
        fdhCv_interp_hash_mem, htab]
    rw [hmemv, List.headD_cons, ite_eq_left_of_eq_true _ _ (eq_self _)]
    refine sim_readR ρ ?_
    have hlk : Exp.evalList ((fdhCvRomF P m).env [(1, i)])
        [Exp.app FdhCvFn.hash_lookup [Exp.cell 0, Exp.var 3 [Exp.idx 1]]] =
          [⟨FdhCvTy.D, d⟩] := by
      simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.get, fdhCvRomF_cell₀, hF3, h3,
        fdhCv_interp_hash_lookup, htab]
    rw [hlk, List.headD_cons]
    refine sim_writeR ρ ?_
    refine sim_read ?_ (sim_pure _ ?_ rfl)
    · simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.get, Mem.write, IdxEnv.vals, findBind,
        Branches.vars, Branches.query, hv12, hF4]
    · dsimp only
      rw [show IdxEnv.vals [(1, i)] = [i] from rfl,
        Mem.erase_write_of_mem fdhCvRomXL _ (findBind _ _) _ (by simp [findBind, Branches.vars,
          Branches.query, fdhCvRomXL]),
        Mem.erase_write_of_mem fdhCvRomXR _ [(22, _)] _ (by simp [fdhCvRomXR]), fdhCvRomF_erase,
        fdhCvRomF_write₁₁ _ _ _ h12]
  · obtain ⟨br, hbr, -⟩ := FindQ.holds_of_mem_support ρ _ _ _ _ hr
    simp [Branches.query] at hbr

variable {P} in
/-- **Writes of variables of neither the table nor the erased lists commute with the map.** -/
theorem fdhCvRomF_write_list (ĩ : List ℕ) :
    ∀ (bs : List (Var × Val (fdhCvSig P))) (m : Mem (fdhCvSig P)),
      (∀ b ∈ bs, b.1 ∉ fdhCvRomDrop ∧ b.1 ≠ fdhCvTagH ∧ b.1 ≠ fdhCvTagS) →
      fdhCvRomF P (m.write ĩ bs) = (fdhCvRomF P m).write ĩ bs
  | [], _, _ => rfl
  | b :: bs, m, h => by
    have hb := h b (by simp)
    change fdhCvRomF P ((m.write ĩ [b]).write ĩ bs) = ((fdhCvRomF P m).write ĩ [b]).write ĩ bs
    rw [fdhCvRomF_write_list ĩ bs _ fun b' hb' => h b' (by simp [hb']), fdhCvRomF_write_other m ĩ
      b.1 b.2 hb.1 hb.2.1 hb.2.2]

/-- The test of `OT` against the arguments of `OS`: a query of `OS` with the message of `OT`, or the
event `forge`. -/
def fdhCvOTForge : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .find
    (.cons [(7, 1)] [(3, [.var 7 []])]
      (.app FdhCvFn.eq_bitstring [.var 5 [], .var 3 [.var 7 []]]) .yield .nil)
    (.event FdhCvEv.forge [.app FdhCvFn.tuple_unit []] .yield)

variable {P} in
/-- **The test of `OT` against the arguments of `OS` runs alike** from memories that agree on the
arrays `3`, `5` and `7` and on the tables, when the maps relate the two memories with and without
the write of the index of the `find`. -/
theorem fdhCvOTForge_sim (ρ : ParamVal) {FL FR : Mem (fdhCvSig P) → Mem (fdhCvSig P)}
    (L R : Mem (fdhCvSig P)) (e : List ((fdhCvSig P).EvName × List (Val (fdhCvSig P))))
    (ha : ∀ x, x = 3 ∨ x = 5 ∨ x = 7 → R.arr x = L.arr x) (ht : R.tbl = L.tbl)
    (h0 : FL L = FR R)
    (h7 : ∀ bs, (∀ b ∈ bs, b.1 = 7) → FL (L.write [] bs) = FR (R.write [] bs)) :
    Sim ρ FL FR ((fdhCvOTForge P).lower ρ []) ((fdhCvOTForge P).lower ρ []) (L, e) (R, e) := by
  simp only [fdhCvOTForge, Body.lower]
  have hq : ∀ q : FindQ (fdhCvSig P), q = (Branches.cons (Imp := ImpSig.empty (fdhCvSig P))
      [(7, 1)] [(3, [.var 7 []])] (.app FdhCvFn.eq_bitstring [.var 5 [], .var 3 [.var 7 []]])
      .yield .nil).query → q.dist ρ R [] = q.dist ρ L [] := by
    rintro q rfl
    refine (FindQ.dist_congr (m := R) (m' := { L with cell := R.cell })
      (X := fun x => x = 3 ∨ x = 5 ∨ x = 7) ⟨fun x hx => ha x hx, rfl, ht⟩ ρ _ []
      fun br hbr x hx => ?_).trans ?_
    · simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
      subst hbr
      simp [Exp.occursList, Exp.occurs] at hx
      rcases hx with ((h | h) | h | h | h) <;> subst h <;> simp
    · refine FindQ.dist_congr_cells (m := { L with cell := R.cell }) (m' := L) rfl ρ _ []
        fun br hbr c hc => ?_
      simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
      subst hbr
      simp [FindBr.cellIds, Exp.cellIds, Exp.cellIdsList] at hc
  refine sim_find (hq _ rfl) fun r _ => ?_
  rcases r with _ | ⟨j, vs⟩
  · exact sim_read rfl (sim_event (sim_pure _ h0 rfl))
  · refine sim_write ?_
    rcases j with _ | j
    · exact sim_pure _ (h7 _ fun b hb => by
        obtain ⟨u, hu, e⟩ := mem_findBind hb
        simp [Branches.vars, Branches.query] at hu
        rw [e, hu]) rfl
    · exact sim_pure _ (h7 _ fun b hb => by
        obtain ⟨u, hu, -⟩ := mem_findBind hb
        simp [Branches.vars, Branches.query] at hu) rfl

/-- The body of `OT` in game 2 with its test against the arguments of `OS` named. -/
theorem fdhCvOT₂_eq : fdhCvOT₂ P =
    .assign 17 (.var 5 []) (.assign 18 (.app FdhCvFn.f [.var 8 [], .var 6 []])
      (.find
        (.cons [(20, 0)] [(9, [.var 20 []]), (14, [.var 20 []])]
          (.app FdhCvFn.eq_bitstring [.var 17 [], .var 9 [.var 20 []]])
          (.ite (.app FdhCvFn.eq_D [.var 18 [], .var 14 [.var 20 []]]) (fdhCvOTForge P) .yield)
          (.cons [(19, 1)] [(11, [.var 19 []]), (12, [.var 19 []])]
            (.app FdhCvFn.eq_bitstring [.var 17 [], .var 11 [.var 19 []]])
            (.ite (.app FdhCvFn.eq_D [.var 18 [], .var 12 [.var 19 []]]) (fdhCvOTForge P) .yield)
            .nil))
        (.ite (.app FdhCvFn.cfalse []) (fdhCvOTForge P) .yield))) := rfl

/-- The body of `OT` of the plugged right side with its test against the arguments of `OS`
named. -/
theorem fdhCvOTR_eq : fdhCvOTR P =
    .ite (.app FdhCvFn.hash_mem [.cell 0, .var 5 []])
      (.assign 23 (.app FdhCvFn.eq_D [.app FdhCvFn.f [.var 8 [], .var 6 []],
          .app FdhCvFn.hash_lookup [.cell 0, .var 5 []]])
        (.ite (.var 23 []) (fdhCvOTForge P) .yield))
      (.assign 23 (.app FdhCvFn.cfalse []) (.ite (.var 23 []) (fdhCvOTForge P) .yield)) := rfl

variable {P} in
/-- **The end of `OT` after its test value**: the test of game 2 on a value and the test of the
plugged right side on the same value, named `23`, run alike from a memory of game 2 that erases to
the memory `m` and agrees with it on `3`, `5` and `7`, and the image of `m`. -/
theorem fdhCvOT_tail_sim (ρ : ParamVal) (m L : Mem (fdhCvSig P))
    (e : List ((fdhCvSig P).EvName × List (Val (fdhCvSig P)))) (c : Val (fdhCvSig P))
    (hL : L.erase fdhCvRomXL = m.erase fdhCvRomXL)
    (ha : ∀ x, x = 3 ∨ x = 5 ∨ x = 7 → L.arr x = m.arr x) (ht : L.tbl = m.tbl) :
    Sim ρ (fun m => fdhCvRomF P (m.erase fdhCvRomXL)) (Mem.erase fdhCvRomXR)
      (if c = (fdhCvSig P).boolVal true then (fdhCvOTForge P).lower ρ []
        else .pure (CvRet.yield, none))
      (.liftBind (CvOp.write (IdxEnv.vals []) [(23, c)]) fun _ =>
        .liftBind (CvOp.read [Exp.var 23 []] []) fun vs =>
          if vs.headD (fdhCvSig P).dfltVal = (fdhCvSig P).boolVal true then
            (fdhCvOTForge P).lower ρ [] else .pure (CvRet.yield, none))
      (L, e) (fdhCvRomF P m, e) := by
  refine sim_writeR ρ (sim_readR ρ ?_)
  have h23 : Exp.evalList ((((fdhCvRomF P m).write (IdxEnv.vals []) [(23, c)])).env [])
      [Exp.var 23 []] = [c] := by
    simp [Exp.evalList, Exp.eval, Mem.env, Mem.write, IdxEnv.vals]
  dsimp only
  rw [h23, List.headD_cons]
  have hend : ∀ bs : List (Var × Val (fdhCvSig P)), (∀ b ∈ bs, b.1 = 7) →
      fdhCvRomF P ((L.write [] bs).erase fdhCvRomXL) =
        ((((fdhCvRomF P m).write (IdxEnv.vals []) [(23, c)])).write [] bs).erase fdhCvRomXR := by
    intro bs hbs
    have h7 : ∀ b ∈ bs, b.1 ∉ fdhCvRomXL := fun b hb => by rw [hbs b hb]; decide
    have h7' : ∀ b ∈ bs, b.1 ∉ fdhCvRomXR := fun b hb => by rw [hbs b hb]; decide
    rw [Mem.erase_write fdhCvRomXL [] bs L h7, Mem.erase_write fdhCvRomXR [] bs _ h7',
      Mem.erase_write_of_mem fdhCvRomXR _ [(23, _)] _ (by simp [fdhCvRomXR]), hL,
      fdhCvRomF_write_list [] bs _ fun b hb => by
        rw [hbs b hb]
        exact ⟨by decide, fdhCvTagH_ne (by decide), fdhCvTagS_ne (by decide)⟩,
      fdhCvRomF_erase]
  by_cases hc : c = (fdhCvSig P).boolVal true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    refine fdhCvOTForge_sim ρ _ _ e (fun x hx => ?_) (by simp [Mem.write, fdhCvRomF, ht])
      (hend [] (by simp)) hend
    have hx' : x ≠ 23 := by rcases hx with rfl | rfl | rfl <;> decide
    simp only [Mem.write, Function.update_of_ne hx', ha x hx]
    exact fdhCvRomF_arr m (by rcases hx with rfl | rfl | rfl <;> decide)
      (by rcases hx with rfl | rfl | rfl <;> decide)
  · rw [ite_eq_right hc]
    exact sim_pure _ (hend [] (by simp)) rfl

variable {P} in
/-- **The body of `OT` in game 2 and in the plugged right side simulate each other.** -/
theorem fdhCvOT₂_sim (ρ : ParamVal) (m : Mem (fdhCvSig P)) (hm : fdhCvRomMemOk ρ m)
    (x : P.bitstring) (h5 : m.arr 5 [] = some ⟨FdhCvTy.bitstring, x⟩)
    (e : List ((fdhCvSig P).EvName × List (Val (fdhCvSig P)))) :
    Sim ρ (fun m => fdhCvRomF P (m.erase fdhCvRomXL)) (Mem.erase fdhCvRomXR)
      ((fdhCvOT₂ P).lower ρ []) ((fdhCvOTR P).lower ρ []) (m, e) (fdhCvRomF P m, e) := by
  have hFa : ∀ y, y ∉ fdhCvRomDrop → y < 100 → (fdhCvRomF P m).arr y = m.arr y :=
    fun y hy hy' => fdhCvRomF_arr m hy hy'
  have hF5 := hFa 5 (by simp [fdhCvRomDrop, fdhCvRomXL, fdhCvRomXR]) (by decide)
  have hF6 := hFa 6 (by simp [fdhCvRomDrop, fdhCvRomXL, fdhCvRomXR]) (by decide)
  have hF8 := hFa 8 (by simp [fdhCvRomDrop, fdhCvRomXL, fdhCvRomXR]) (by decide)
  have hF3 := hFa 3 (by simp [fdhCvRomDrop, fdhCvRomXL, fdhCvRomXR]) (by decide)
  have hF7 := hFa 7 (by simp [fdhCvRomDrop, fdhCvRomXL, fdhCvRomXR]) (by decide)
  rw [fdhCvOT₂_eq, fdhCvOTR_eq]
  simp only [Body.lower]
  refine sim_readL ?_
  refine sim_writeL ?_
  refine sim_readL ?_
  refine sim_writeL ?_
  refine sim_findL fun r hr => ?_
  refine sim_readR ρ ?_
  have e5 : (Exp.evalList (m.env []) [Exp.var 5 []]).headD (fdhCvSig P).dfltVal =
      ⟨FdhCvTy.bitstring, x⟩ := by
    simp [Exp.evalList, Exp.eval, Mem.env, h5]
  have hf : Exp.evalList ((fdhCvRomF P m).env []) [Exp.app FdhCvFn.f [Exp.var 8 [], Exp.var 6 []]] =
      Exp.evalList ((m.write [] [(17, ⟨FdhCvTy.bitstring, x⟩)]).env [])
        [Exp.app FdhCvFn.f [Exp.var 8 [], Exp.var 6 []]] := by
    simp [Exp.evalList, Exp.eval, Mem.env, Mem.write, hF8, hF6]
  simp only [e5, IdxEnv.vals, List.map_nil] at hr ⊢
  generalize hv18 : (Exp.evalList ((m.write [] [(17, ⟨FdhCvTy.bitstring, x⟩)]).env [])
    [Exp.app FdhCvFn.f [Exp.var 8 [], Exp.var 6 []]]).headD (fdhCvSig P).dfltVal = v18 at hr ⊢
  have hend : ∀ (L : Mem (fdhCvSig P)) (b : Val (fdhCvSig P)),
      L.erase fdhCvRomXL = m.erase fdhCvRomXL →
      fdhCvRomF P (L.erase fdhCvRomXL) = ((fdhCvRomF P m).write [] [(23, b)]).erase fdhCvRomXR := by
    intro L b hL
    rw [hL, Mem.erase_write_of_mem fdhCvRomXR _ [(23, _)] _ (by simp [fdhCvRomXR]),
      fdhCvRomF_erase]
  have h1718 : (((m.write [] [(17, ⟨FdhCvTy.bitstring, x⟩)]).write [] [(18, v18)])).erase
      fdhCvRomXL = m.erase fdhCvRomXL := by
    rw [Mem.erase_write_of_mem fdhCvRomXL _ [(18, _)] _ (by simp [fdhCvRomXL]),
      Mem.erase_write_of_mem fdhCvRomXL _ [(17, _)] _ (by simp [fdhCvRomXL])]
  have hcf : ∀ M : Mem (fdhCvSig P), Exp.evalList (M.env []) [Exp.app FdhCvFn.cfalse []] =
      [(fdhCvSig P).boolVal false] := fun _ => rfl
  have h23 : ∀ (M : Mem (fdhCvSig P)) (b : Val (fdhCvSig P)),
      Exp.evalList ((M.write (List.map Prod.snd ([] : IdxEnv)) [(23, b)]).env [])
        [Exp.var 23 []] = [b] := by
    intro M b
    simp [Exp.evalList, Exp.eval, Mem.env, Mem.write]
  rcases r with _ | ⟨_ | _ | j, vs⟩
  · have hno : ∀ d, ¬ fdhCvRomRec P m x d := by
      rintro d (⟨ĩ, h9, h14'⟩ | ⟨ĩ, h11, h12'⟩)
      · obtain ⟨u, rfl, hu⟩ := hm.2.2.2.2.2.1 ĩ (by rw [h14']; rfl)
        refine FindQ.none_not_mem_support ρ _ _ _ (jv := (0, [u])) ?_ rfl ?_ hr
        · simp [FindQ.cands, Branches.query, tuples, hu]
        · simp [FindBr.holds, Mem.env, Exp.eval, Exp.evalList, findBind, Mem.write, IdxEnv.vals,
            h9, h14', fdhCv_interp_eq_bitstring]
      · obtain ⟨u, rfl, hu⟩ := hm.2.2.2.2.2.2 ĩ (by rw [h12']; rfl)
        refine FindQ.none_not_mem_support ρ _ _ _ (jv := (1, [u])) ?_ rfl ?_ hr
        · simp [FindQ.cands, Branches.query, tuples, hu]
        · simp [FindBr.holds, Mem.env, Exp.eval, Exp.evalList, findBind, Mem.write, IdxEnv.vals,
            h11, h12', fdhCv_interp_eq_bitstring]
    have htab := fdhCvRomTab_of_not_rec hno
    have hmemv : Exp.evalList ((fdhCvRomF P m).env [])
        [Exp.app FdhCvFn.hash_mem [Exp.cell 0, Exp.var 5 []]] =
          [(fdhCvSig P).boolVal false] := by
      simp [Exp.evalList, Exp.eval, Mem.env, fdhCvRomF_cell₀, hF5, h5, fdhCv_interp_hash_mem, htab]
    dsimp only
    rw [hmemv, List.headD_cons, ite_eq_right fdhCv_boolVal_ne]
    refine sim_readL ?_
    rw [hcf, List.headD_cons, ite_eq_right fdhCv_boolVal_ne]
    refine sim_readR ρ ?_
    rw [hcf, List.headD_cons]
    refine sim_writeR ρ ?_
    refine sim_readR ρ ?_
    dsimp only
    rw [h23, List.headD_cons, ite_eq_right fdhCv_boolVal_ne]
    exact sim_pure _ (hend _ _ h1718) rfl
  · obtain ⟨br, hbr, hh⟩ := FindQ.holds_of_mem_support ρ _ _ _ _ hr
    have hc := FindQ.mem_cands_of_mem_support ρ _ _ _ hr
    have ht := FindQ.mem_tuples_of_mem_cands ρ _ hc hbr
    simp only [Branches.query, List.getElem?_cons_zero, Option.some.injEq] at hbr
    subst hbr
    simp only [List.map_cons, List.map_nil, tuples, List.mem_flatMap, List.mem_range,
      List.mem_singleton] at ht
    obtain ⟨u, hu, -, rfl⟩ := ht
    simp [FindBr.holds, Mem.env, Exp.eval, Exp.evalList, findBind, Mem.write, IdxEnv.vals] at hh
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hh.1.1
    obtain ⟨vD, hvD⟩ := Option.isSome_iff_exists.1 hh.1.2
    obtain ⟨y', rfl⟩ := fdhCvVal_of_ty (hm.1 _ _ hw)
    obtain ⟨d, rfl⟩ := fdhCvVal_of_ty (hm.2.2.1 _ _ hvD)
    rw [hw, Option.getD_some, fdhCv_interp_eq_bitstring] at hh
    have hyy : x = y' := of_decide_eq_true (fdhCvVal_inj hh.2)
    subst hyy
    have hrec : fdhCvRomRec P m x d := Or.inl ⟨[u], hw, hvD⟩
    have htab := fdhCvRomTab_of_rec_fun hm.2.2.2.2.1 hrec
    have hmemv : Exp.evalList ((fdhCvRomF P m).env [])
        [Exp.app FdhCvFn.hash_mem [Exp.cell 0, Exp.var 5 []]] =
          [(fdhCvSig P).boolVal true] := by
      simp [Exp.evalList, Exp.eval, Mem.env, fdhCvRomF_cell₀, hF5, h5, fdhCv_interp_hash_mem, htab]
    dsimp only
    rw [hmemv, List.headD_cons, ite_eq_left_of_eq_true _ _ (eq_self _)]
    refine sim_writeL ?_
    simp only [Branches.lowerAt, Body.lower]
    have hfv : Exp.eval ((fdhCvRomF P m).env []) (Exp.app FdhCvFn.f [Exp.var 8 [], Exp.var 6 []]) =
        v18 := by
      have h1 := congrArg (fun l => List.headD l (fdhCvSig P).dfltVal) hf
      have h2 := hv18
      simp only [Exp.evalList, List.headD_cons] at h1 h2
      exact h1.trans h2
    have hcr : Exp.evalList ((fdhCvRomF P m).env []) [Exp.app FdhCvFn.eq_D
        [Exp.app FdhCvFn.f [Exp.var 8 [], Exp.var 6 []],
          Exp.app FdhCvFn.hash_lookup [Exp.cell 0, Exp.var 5 []]]] =
        [(fdhCvSig P).interp FdhCvFn.eq_D [v18, ⟨FdhCvTy.D, d⟩]] := by
      have hl : Exp.eval ((fdhCvRomF P m).env [])
          (Exp.app FdhCvFn.hash_lookup [Exp.cell 0, Exp.var 5 []]) = ⟨FdhCvTy.D, d⟩ := by
        simp [Exp.evalList, Exp.eval, Mem.env, fdhCvRomF_cell₀, hF5, h5, fdhCv_interp_hash_lookup,
          htab]
      change [(fdhCvSig P).interp FdhCvFn.eq_D [Exp.eval ((fdhCvRomF P m).env [])
          (Exp.app FdhCvFn.f [Exp.var 8 [], Exp.var 6 []]), Exp.eval ((fdhCvRomF P m).env [])
          (Exp.app FdhCvFn.hash_lookup [Exp.cell 0, Exp.var 5 []])]] = _
      rw [hfv, hl]
    refine sim_read ?_ (fdhCvOT_tail_sim ρ m _ e _ ?_ ?_ ?_)
    · rw [hcr]
      simp [Exp.evalList, Exp.eval, Mem.env, Mem.write, findBind, Branches.vars, Branches.query,
        hvD]
    · rw [Mem.erase_write_of_mem fdhCvRomXL _ (findBind _ _) _ (by simp [findBind, Branches.vars,
        Branches.query, fdhCvRomXL]), h1718]
    · intro y hy
      rcases hy with rfl | rfl | rfl <;> simp [Mem.write, findBind, Branches.vars, Branches.query]
    · rfl

  · obtain ⟨br, hbr, hh⟩ := FindQ.holds_of_mem_support ρ _ _ _ _ hr
    have hc := FindQ.mem_cands_of_mem_support ρ _ _ _ hr
    have ht := FindQ.mem_tuples_of_mem_cands ρ _ hc hbr
    simp only [Branches.query, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hbr
    subst hbr
    simp only [List.map_cons, List.map_nil, tuples, List.mem_flatMap, List.mem_range,
      List.mem_singleton] at ht
    obtain ⟨u, hu, -, rfl⟩ := ht
    simp [FindBr.holds, Mem.env, Exp.eval, Exp.evalList, findBind, Mem.write, IdxEnv.vals] at hh
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hh.1.1
    obtain ⟨vD, hvD⟩ := Option.isSome_iff_exists.1 hh.1.2
    obtain ⟨y', rfl⟩ := fdhCvVal_of_ty (hm.2.1 _ _ hw)
    obtain ⟨d, rfl⟩ := fdhCvVal_of_ty (hm.2.2.2.1 _ _ hvD)
    rw [hw, Option.getD_some, fdhCv_interp_eq_bitstring] at hh
    have hyy : x = y' := of_decide_eq_true (fdhCvVal_inj hh.2)
    subst hyy
    have hrec : fdhCvRomRec P m x d := Or.inr ⟨[u], hw, hvD⟩
    have htab := fdhCvRomTab_of_rec_fun hm.2.2.2.2.1 hrec
    have hmemv : Exp.evalList ((fdhCvRomF P m).env [])
        [Exp.app FdhCvFn.hash_mem [Exp.cell 0, Exp.var 5 []]] =
          [(fdhCvSig P).boolVal true] := by
      simp [Exp.evalList, Exp.eval, Mem.env, fdhCvRomF_cell₀, hF5, h5, fdhCv_interp_hash_mem, htab]
    dsimp only
    rw [hmemv, List.headD_cons, ite_eq_left_of_eq_true _ _ (eq_self _)]
    refine sim_writeL ?_
    simp only [Branches.lowerAt, Body.lower]
    have hfv : Exp.eval ((fdhCvRomF P m).env []) (Exp.app FdhCvFn.f [Exp.var 8 [], Exp.var 6 []]) =
        v18 := by
      have h1 := congrArg (fun l => List.headD l (fdhCvSig P).dfltVal) hf
      have h2 := hv18
      simp only [Exp.evalList, List.headD_cons] at h1 h2
      exact h1.trans h2
    have hcr : Exp.evalList ((fdhCvRomF P m).env []) [Exp.app FdhCvFn.eq_D
        [Exp.app FdhCvFn.f [Exp.var 8 [], Exp.var 6 []],
          Exp.app FdhCvFn.hash_lookup [Exp.cell 0, Exp.var 5 []]]] =
        [(fdhCvSig P).interp FdhCvFn.eq_D [v18, ⟨FdhCvTy.D, d⟩]] := by
      have hl : Exp.eval ((fdhCvRomF P m).env [])
          (Exp.app FdhCvFn.hash_lookup [Exp.cell 0, Exp.var 5 []]) = ⟨FdhCvTy.D, d⟩ := by
        simp [Exp.evalList, Exp.eval, Mem.env, fdhCvRomF_cell₀, hF5, h5, fdhCv_interp_hash_lookup,
          htab]
      change [(fdhCvSig P).interp FdhCvFn.eq_D [Exp.eval ((fdhCvRomF P m).env [])
          (Exp.app FdhCvFn.f [Exp.var 8 [], Exp.var 6 []]), Exp.eval ((fdhCvRomF P m).env [])
          (Exp.app FdhCvFn.hash_lookup [Exp.cell 0, Exp.var 5 []])]] = _
      rw [hfv, hl]
    refine sim_read ?_ (fdhCvOT_tail_sim ρ m _ e _ ?_ ?_ ?_)
    · rw [hcr]
      simp [Exp.evalList, Exp.eval, Mem.env, Mem.write, findBind, Branches.vars, Branches.query,
        hvD]
    · rw [Mem.erase_write_of_mem fdhCvRomXL _ (findBind _ _) _ (by simp [findBind, Branches.vars,
        Branches.query, fdhCvRomXL]), h1718]
    · intro y hy
      rcases hy with rfl | rfl | rfl <;> simp [Mem.write, findBind, Branches.vars, Branches.query]
    · rfl

  · obtain ⟨br, hbr, -⟩ := FindQ.holds_of_mem_support ρ _ _ _ _ hr
    simp [Branches.query] at hbr

variable {P} in
/-- **The body of `Ogen` simulates itself through the map**: it writes the seed and the keys,
which the map keeps. -/
theorem fdhCvRomOgen_sim (ρ : ParamVal) (m : Mem (fdhCvSig P))
    (e : List ((fdhCvSig P).EvName × List (Val (fdhCvSig P)))) :
    Sim ρ (fun m => fdhCvRomF P (m.erase fdhCvRomXL)) (Mem.erase fdhCvRomXR)
      ((fdhCvRomOgen P).lower ρ []) ((fdhCvRomOgen P).lower ρ []) (m, e) (fdhCvRomF P m, e) := by
  have hk : ∀ x : Var, x = 1 ∨ x = 4 ∨ x = 8 →
      x ∉ fdhCvRomDrop ∧ x ≠ fdhCvTagH ∧ x ≠ fdhCvTagS := by
    rintro x (rfl | rfl | rfl) <;>
      exact ⟨by decide, fdhCvTagH_ne (by decide), fdhCvTagS_ne (by decide)⟩
  have hw : ∀ (M : Mem (fdhCvSig P)) (x : Var) (v : Val (fdhCvSig P)), x = 1 ∨ x = 4 ∨ x = 8 →
      (fdhCvRomF P M).write (IdxEnv.vals []) [(x, v)] = fdhCvRomF P (M.write [] [(x, v)]) :=
    fun M x v hx => (fdhCvRomF_write_other M [] x v (hk x hx).1 (hk x hx).2.1 (hk x hx).2.2).symm
  have hr : ∀ (M : Mem (fdhCvSig P)) (x : Var), x = 1 ∨ x = 4 ∨ x = 8 →
      (fdhCvRomF P M).arr x = M.arr x := fun M x hx =>
    fdhCvRomF_arr M (hk x hx).1 (by rcases hx with rfl | rfl | rfl <;> decide)
  have h1 := fun M => hr M 1 (by simp)
  have h8 := fun M => hr M 8 (by simp)
  simp only [fdhCvRomOgen, Body.lower]
  refine sim_sample fun v _ => sim_write ?_
  rw [hw _ _ _ (by simp)]
  refine sim_read (by simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.vals, h1]) (sim_write ?_)
  rw [hw _ _ _ (by simp)]
  refine sim_read (by simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.vals, h1]) (sim_write ?_)
  rw [hw _ _ _ (by simp)]
  refine sim_read (by simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.vals, h8]) (sim_pure _ ?_ rfl)
  exact fdhCvRomF_erase P _

/-! ## The calls simulate each other -/

/-- The body map keeps `Ogen`. -/
theorem fdhCvRomT_Ogen : fdhCvRomT P (fdhCvRomOgen P) = fdhCvRomOgen P := by
  simp [fdhCvRomT, Body.replaceEq, fdhCvOH₂, fdhCvOS₂, fdhCvOT₂, fdhCvRomOgen]

/-- The body map plugs `OH`. -/
theorem fdhCvRomT_OH : fdhCvRomT P (fdhCvOH₂ P) = fdhCvOHR P := by
  simp [fdhCvRomT, Body.replaceEq, fdhCvOH₂, fdhCvOS₂, fdhCvOT₂, fdhCvOHR]

/-- The body map plugs `OS`. -/
theorem fdhCvRomT_OS : fdhCvRomT P (fdhCvOS₂ P) = fdhCvOSR P := by
  simp [fdhCvRomT, Body.replaceEq, fdhCvOH₂, fdhCvOS₂, fdhCvOT₂, fdhCvOSR]

/-- The body map plugs `OT`. -/
theorem fdhCvRomT_OT : fdhCvRomT P (fdhCvOT₂ P) = fdhCvOTR P := by
  simp [fdhCvRomT, Body.replaceEq, fdhCvOH₂, fdhCvOS₂, fdhCvOT₂]

variable {P} in
/-- Writes of variables other than those of the table keep the memory invariant. -/
theorem fdhCvRomMemOk_write {ρ : ParamVal} {m : Mem (fdhCvSig P)} (hm : fdhCvRomMemOk ρ m)
    (ĩ : List ℕ) (bs : List (Var × Val (fdhCvSig P)))
    (hbs : ∀ b ∈ bs, b.1 ≠ 9 ∧ b.1 ≠ 11 ∧ b.1 ≠ 12 ∧ b.1 ≠ 14) :
    fdhCvRomMemOk ρ (m.write ĩ bs) := by
  have e : ∀ y, y = 9 ∨ y = 11 ∨ y = 12 ∨ y = 14 → (m.write ĩ bs).arr y = m.arr y :=
    fun y hy => funext fun w => Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl fun hmem => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hmem
      have := hbs b hb
      rcases hy with hy | hy | hy | hy <;> simp_all)
  exact fdhCvRomMemOk_congr hm (e 9 (by simp)) (e 11 (by simp)) (e 12 (by simp)) (e 14 (by simp))

/-- **The calls of game 2 and of the plugged right side simulate each other** on the states of the
invariant, at instances not yet called. -/
theorem fdhCvRom_step (ρ : ParamVal) (qH qS : ℕ) (st : DenSt (fdhCvSig P))
    (used : (o : (fdhCvIface P qH qS).Orc) → (fdhCvIface P qH qS).Idx o → Bool)
    (o : FdhCvOrc) (i : (fdhCvIface P qH qS).Idx o) (a : (fdhCvIface P qH qS).Arg o) (ι : IdxEnv)
    (xs : List (Var × (fdhCvSig P).Ty)) (b : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)))
    (hst : fdhCvRomInv P ρ qH qS st used) (hu : used o i = false)
    (h : (fdhCvG₂C P qH qS).inst? ρ st.avail o ((fdhCvEnc P qH qS).idx o i) = some (ι, xs, b)) :
    Sim ρ (fun m => fdhCvRomF P (m.erase fdhCvRomXL)) (Mem.erase fdhCvRomXR)
      ((fdhCvG₂C P qH qS).callProg ρ st.started ι xs ((fdhCvEnc P qH qS).arg o a) b)
      ((fdhCvG₂C P qH qS).callProg ρ st.started ι xs ((fdhCvEnc P qH qS).arg o a)
        (fdhCvRomT P b)) (st.mem, []) (fdhCvRomF P st.mem, []) := by
  unfold Pkg.callProg
  have hpre : (if st.started then (PFunctor.FreeM.pure () : Prog (fdhCvSig P)
      (ImpSig.empty (fdhCvSig P)) Unit) else (fdhCvG₂C P qH qS).initProg) = .pure () := by
    cases st.started <;> rfl
  rw [hpre]
  refine sim_write ?_
  have hw : ∀ (ĩ : List ℕ) (bs : List (Var × Val (fdhCvSig P))),
      (∀ b ∈ bs, b.1 = 2 ∨ b.1 = 3 ∨ b.1 = 5 ∨ b.1 = 6) →
      (fdhCvRomF P st.mem).write ĩ bs = fdhCvRomF P (st.mem.write ĩ bs) := by
    intro ĩ bs hbs
    refine (fdhCvRomF_write_list ĩ bs st.mem fun b hb => ?_).symm
    rcases hbs b hb with h' | h' | h' | h' <;> rw [h'] <;>
      exact ⟨by decide, fdhCvTagH_ne (by decide), fdhCvTagS_ne (by decide)⟩
  have hok : ∀ (ĩ : List ℕ) (bs : List (Var × Val (fdhCvSig P))),
      (∀ b ∈ bs, b.1 = 2 ∨ b.1 = 3 ∨ b.1 = 5 ∨ b.1 = 6) →
      fdhCvRomMemOk ρ (st.mem.write ĩ bs) := fun ĩ bs hbs =>
    fdhCvRomMemOk_write hst.2.1 ĩ bs fun b hb => by
      rcases hbs b hb with h' | h' | h' | h' <;> rw [h'] <;> decide
  rcases fdhCvG₂C_inst ρ qH qS hst.1 h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, k, v, hk, -, rfl, rfl, rfl⟩ | ⟨rfl, k, v, hk, -, rfl, rfl, rfl⟩
  · rw [fdhCvRomT_Ogen]
    have hs := fdhCvRomOgen_sim ρ (st.mem.write [] []) []
    rw [← hw [] [] (by simp)] at hs
    exact hs
  · rw [fdhCvRomT_OT]
    have hs := fdhCvOT₂_sim ρ (st.mem.write []
      [(5, ⟨FdhCvTy.bitstring, (a : P.bitstring × P.D).1⟩),
        (6, ⟨FdhCvTy.D, (a : P.bitstring × P.D).2⟩)])
      (hok _ _ (by simp)) (a : P.bitstring × P.D).1 (by simp [Mem.write]) []
    rw [← hw _ _ (by simp)] at hs
    exact hs
  · change List.drop k [(i : Fin qH).val] = [v] at hk
    obtain rfl := fdhCv_drop_singleton hk
    rw [fdhCvRomT_OH]
    have hs := fdhCvOH₂_sim ρ (i : Fin qH).val (st.mem.write [(i : Fin qH).val]
      [(2, ⟨FdhCvTy.bitstring, (a : P.bitstring)⟩)]) (hok _ _ (by simp)) ?_ (a : P.bitstring)
      (by simp [Mem.write]) []
    · rw [← hw _ _ (by simp)] at hs
      exact hs
    · rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl (by simp))]
      cases h' : st.mem.arr 14 [(i : Fin qH).val] with
      | none => rfl
      | some _ =>
        obtain ⟨j, hj, hj'⟩ := hst.2.2.1 _ (by rw [h']; rfl)
        have hji : j = i := Fin.ext hj
        subst hji
        rw [hu] at hj'
        cases hj'
  · change List.drop k [(i : Fin qS).val] = [v] at hk
    obtain rfl := fdhCv_drop_singleton hk
    rw [fdhCvRomT_OS]
    have hs := fdhCvOS₂_sim ρ (i : Fin qS).val (st.mem.write [(i : Fin qS).val]
      [(3, ⟨FdhCvTy.bitstring, (a : P.bitstring)⟩)]) (hok _ _ (by simp)) ?_ (a : P.bitstring)
      (by simp [Mem.write]) []
    · rw [← hw _ _ (by simp)] at hs
      exact hs
    · rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl (by simp))]
      cases h' : st.mem.arr 12 [(i : Fin qS).val] with
      | none => rfl
      | some _ =>
        obtain ⟨j, hj, hj'⟩ := hst.2.2.2 _ (by rw [h']; rfl)
        have hji : j = i := Fin.ext hj
        subst hji
        rw [hu] at hj'
        cases hj'

/-! ## The calls keep the invariant -/

/-- The branches of the `find` of `OH` in game 2. -/
def fdhCvOH₂Brs : Branches (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .cons [(13, 0)] [(9, [.var 13 [.idx 0]]), (14, [.var 13 [.idx 0]])]
    (.app FdhCvFn.eq_bitstring [.var 9 [.idx 0], .var 9 [.var 13 [.idx 0]]])
    (.ret [.var 14 [.var 13 [.idx 0]]] 2)
    (.cons [(10, 1)] [(11, [.var 10 [.idx 0]]), (12, [.var 10 [.idx 0]])]
      (.app FdhCvFn.eq_bitstring [.var 9 [.idx 0], .var 11 [.var 10 [.idx 0]]])
      (.ret [.var 12 [.var 10 [.idx 0]]] 2) .nil)

/-- The body of `OH` in game 2 with its branches named. -/
theorem fdhCvOH₂_eq : fdhCvOH₂ P = .assign 9 (.var 2 [.idx 0])
    (.find (fdhCvOH₂Brs P) (.sample 14 FdhCvTy.D (.ret [.var 14 [.idx 0]] 2))) := rfl

/-- The branches of the `find` of `OS` in game 2. -/
def fdhCvOS₂Brs : Branches (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .cons [(16, 0)] [(9, [.var 16 [.idx 1]]), (14, [.var 16 [.idx 1]])]
    (.app FdhCvFn.eq_bitstring [.var 11 [.idx 1], .var 9 [.var 16 [.idx 1]]])
    (.ret [.app FdhCvFn.invf [.var 4 [], .var 14 [.var 16 [.idx 1]]]] 3)
    (.cons [(15, 1)] [(11, [.var 15 [.idx 1]]), (12, [.var 15 [.idx 1]])]
      (.app FdhCvFn.eq_bitstring [.var 11 [.idx 1], .var 11 [.var 15 [.idx 1]]])
      (.ret [.app FdhCvFn.invf [.var 4 [], .var 12 [.var 15 [.idx 1]]]] 3) .nil)

/-- The body of `OS` in game 2 with its branches named. -/
theorem fdhCvOS₂_eq : fdhCvOS₂ P = .assign 11 (.var 3 [.idx 1])
    (.find (fdhCvOS₂Brs P) (.sample 12 FdhCvTy.D
      (.ret [.app FdhCvFn.invf [.var 4 [], .var 12 [.idx 1]]] 3))) := rfl

variable {P} in
/-- **The `find` of `OH` fails only when the table has no record of the message.** -/
theorem fdhCvOH₂_find_none (ρ : ParamVal) (i : ℕ) (m : Mem (fdhCvSig P)) (hm : fdhCvRomMemOk ρ m)
    (h14 : m.arr 14 [i] = none) (y : P.bitstring)
    (hr : none ∈ ((fdhCvOH₂Brs P).query.dist ρ (m.write [i] [(9, ⟨FdhCvTy.bitstring, y⟩)])
      [(0, i)]).support) : ∀ d, ¬ fdhCvRomRec P m y d := by
  rintro d (⟨ĩ, h9, h14'⟩ | ⟨ĩ, h11, h12'⟩)
  · obtain ⟨u, rfl, hu⟩ := hm.2.2.2.2.2.1 ĩ (by rw [h14']; rfl)
    have hui : [u] ≠ [i] := by
      intro h
      rw [h, h14] at h14'
      cases h14'
    refine FindQ.none_not_mem_support ρ _ _ _ (jv := (0, [u])) ?_ rfl ?_ hr
    · simp [FindQ.cands, fdhCvOH₂Brs, Branches.query, tuples, hu]
    · simp [FindBr.holds, Mem.env, Exp.eval, Exp.evalList, findBind, Mem.write,
        IdxEnv.vals, IdxEnv.get, Function.update_of_ne hui, h9, h14', fdhCv_interp_eq_bitstring]
  · obtain ⟨u, rfl, hu⟩ := hm.2.2.2.2.2.2 ĩ (by rw [h12']; rfl)
    refine FindQ.none_not_mem_support ρ _ _ _ (jv := (1, [u])) ?_ rfl ?_ hr
    · simp [FindQ.cands, fdhCvOH₂Brs, Branches.query, tuples, hu]
    · simp [FindBr.holds, Mem.env, Exp.eval, Exp.evalList, findBind, Mem.write,
        IdxEnv.vals, IdxEnv.get, h11, h12', fdhCv_interp_eq_bitstring]

variable {P} in
/-- **The `find` of `OS` fails only when the table has no record of the message.** -/
theorem fdhCvOS₂_find_none (ρ : ParamVal) (i : ℕ) (m : Mem (fdhCvSig P)) (hm : fdhCvRomMemOk ρ m)
    (h12 : m.arr 12 [i] = none) (y : P.bitstring)
    (hr : none ∈ ((fdhCvOS₂Brs P).query.dist ρ (m.write [i] [(11, ⟨FdhCvTy.bitstring, y⟩)])
      [(1, i)]).support) : ∀ d, ¬ fdhCvRomRec P m y d := by
  rintro d (⟨ĩ, h9, h14'⟩ | ⟨ĩ, h11, h12'⟩)
  · obtain ⟨u, rfl, hu⟩ := hm.2.2.2.2.2.1 ĩ (by rw [h14']; rfl)
    refine FindQ.none_not_mem_support ρ _ _ _ (jv := (0, [u])) ?_ rfl ?_ hr
    · simp [FindQ.cands, fdhCvOS₂Brs, Branches.query, tuples, hu]
    · simp [FindBr.holds, Mem.env, Exp.eval, Exp.evalList, findBind, Mem.write,
        IdxEnv.vals, IdxEnv.get, h9, h14', fdhCv_interp_eq_bitstring]
  · obtain ⟨u, rfl, hu⟩ := hm.2.2.2.2.2.2 ĩ (by rw [h12']; rfl)
    have hui : [u] ≠ [i] := by
      intro h
      rw [h, h12] at h12'
      cases h12'
    refine FindQ.none_not_mem_support ρ _ _ _ (jv := (1, [u])) ?_ rfl ?_ hr
    · simp [FindQ.cands, fdhCvOS₂Brs, Branches.query, tuples, hu]
    · simp [FindBr.holds, Mem.env, Exp.eval, Exp.evalList, findBind, Mem.write,
        IdxEnv.vals, IdxEnv.get, Function.update_of_ne hui, h11, h12', fdhCv_interp_eq_bitstring]

variable {P} in
/-- A write of the arguments of a call at its index keeps the recorded table. -/
theorem fdhCvRomRec_write_arg (m : Mem (fdhCvSig P)) (ĩ : List ℕ) (x : Var) (v : Val (fdhCvSig P))
    (hx : x ≠ 9 ∧ x ≠ 11 ∧ x ≠ 12 ∧ x ≠ 14) :
    fdhCvRomRec P (m.write ĩ [(x, v)]) = fdhCvRomRec P m := by
  funext y d
  simp [fdhCvRomRec, Mem.write, Function.update_of_ne hx.1.symm,
    Function.update_of_ne hx.2.1.symm, Function.update_of_ne hx.2.2.1.symm,
    Function.update_of_ne hx.2.2.2.symm]

variable {P} in
/-- **A call of `OH` writes the message to `9` and draws `14` only when the table had no record of
it.** -/
theorem fdhCvG₂C_callProg_OH (ρ : ParamVal) (qH qS : ℕ) (started : Bool) (i : ℕ)
    (y : P.bitstring) (s : HSt (fdhCvSig P)) (hm : fdhCvRomMemOk ρ s.1)
    (h14 : s.1.arr 14 [i] = none) {out : Out (fdhCvSig P)} {s' : HSt (fdhCvSig P)}
    (hx : (Prog.run (memH ρ) ((fdhCvG₂C P qH qS).callProg ρ started [(0, i)]
      [(2, FdhCvTy.bitstring)] [⟨FdhCvTy.bitstring, y⟩] (fdhCvOH₂ P)) s).Returns (out, s')) :
    s'.1.arr 9 [i] = some ⟨FdhCvTy.bitstring, y⟩ ∧ (s'.1.arr 14 [i] = none ∨
      ∃ d, s'.1.arr 14 [i] = some ⟨FdhCvTy.D, d⟩ ∧ ∀ d', ¬ fdhCvRomRec P s.1 y d') := by
  set m := s.1.write [i] [(2, ⟨FdhCvTy.bitstring, y⟩)] with hmdef
  have hmok : fdhCvRomMemOk ρ m := fdhCvRomMemOk_write hm _ _ (by simp)
  have hm14 : m.arr 14 [i] = none := by
    rw [hmdef, Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl (by simp)), h14]
  have hrec : fdhCvRomRec P m = fdhCvRomRec P s.1 :=
    fdhCvRomRec_write_arg _ _ _ _ (by decide)
  have hsafe : Prog.Safe (memH ρ) (fun _ _ => True)
      (fun _ s' => s'.1.arr 9 [i] = some ⟨FdhCvTy.bitstring, y⟩ ∧ (s'.1.arr 14 [i] = none ∨
        ∃ d, s'.1.arr 14 [i] = some ⟨FdhCvTy.D, d⟩ ∧ ∀ d', ¬ fdhCvRomRec P s.1 y d'))
      ((fdhCvG₂C P qH qS).callProg ρ started [(0, i)] [(2, FdhCvTy.bitstring)]
        [⟨FdhCvTy.bitstring, y⟩] (fdhCvOH₂ P)) s := by
    unfold Pkg.callProg
    refine Prog.Safe.bind _ _ _ (mid := fun _ s₀ => s₀ = s) ?_ fun _ s₀ hs₀ => ?_
    · cases started
      · exact rfl
      · exact rfl
    subst hs₀
    refine ⟨trivial, fun r₀ hr₀ => ?_⟩
    have e₀ : r₀.2 = (m, s₀.2) := memH_write_eq ρ hr₀
    rw [fdhCvOH₂_eq]
    simp only [Body.lower]
    refine ⟨trivial, fun r₁ hr₁ => ?_⟩
    obtain rfl := memH_read_eq ρ hr₁
    refine ⟨trivial, fun r₂ hr₂ => ?_⟩
    have e₂ := memH_write_eq ρ hr₂
    have hv2 : (Exp.evalList (r₀.2.1.env [(0, i)]) [Exp.var 2 [Exp.idx 0]]).headD
        (fdhCvSig P).dfltVal = ⟨FdhCvTy.bitstring, y⟩ := by
      rw [e₀]
      simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.get, hmdef, Mem.write]
    rw [hv2, e₀] at e₂
    refine ⟨trivial, fun r₃ hr₃ => ?_⟩
    obtain ⟨o, ho, e₃⟩ := memH_find_eq ρ hr₃
    rw [e₃, e₂] at *
    cases o with
    | none =>
      have hno := fdhCvOH₂_find_none ρ i m hmok hm14 y ho
      rw [hrec] at hno
      refine ⟨trivial, fun r₄ hr₄ => ⟨trivial, fun r₅ hr₅ => ⟨trivial, fun r₆ hr₆ => ?_⟩⟩⟩
      obtain rfl := memH_read_eq ρ hr₆
      rw [memH_write_eq ρ hr₅, memH_sample_eq ρ hr₄]
      refine ⟨?_, Or.inr ⟨r₄.1, ?_, hno⟩⟩ <;> simp [Mem.write, IdxEnv.vals]
    | some jv =>
      refine ⟨trivial, fun r₄ hr₄ => ?_⟩
      have e₄ := memH_write_eq ρ hr₄
      have hfb : ∀ b ∈ findBind (S := fdhCvSig P) ((fdhCvOH₂Brs P).vars jv.1) jv.2,
          b.1 = 13 ∨ b.1 = 10 := by
        intro b hb
        obtain ⟨u, hu, e⟩ := mem_findBind hb
        rw [e]
        rcases jv with ⟨_ | _ | j, vs⟩ <;>
          simp [Branches.vars, Branches.query, fdhCvOH₂Brs] at hu <;> simp [hu]
      have h9 : r₄.2.1.arr 9 [i] = some ⟨FdhCvTy.bitstring, y⟩ := by
        rw [e₄, Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl fun hmem => by
          obtain ⟨b, hb, he⟩ := List.mem_map.1 hmem
          rcases hfb b hb with h | h <;> rw [h] at he <;> cases he)]
        simp [Mem.write, IdxEnv.vals]
      have h14' : r₄.2.1.arr 14 [i] = none := by
        rw [e₄, Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl fun hmem => by
          obtain ⟨b, hb, he⟩ := List.mem_map.1 hmem
          rcases hfb b hb with h | h <;> rw [h] at he <;> cases he)]
        simpa [Mem.write] using hm14
      rcases jv with ⟨_ | _ | j, vs⟩
      · simp only [Branches.lowerAt, fdhCvOH₂Brs, Body.lower]
        refine ⟨trivial, fun r₅ hr₅ => ?_⟩
        obtain rfl := memH_read_eq ρ hr₅
        exact ⟨h9, Or.inl h14'⟩
      · simp only [Branches.lowerAt, fdhCvOH₂Brs, Body.lower]
        refine ⟨trivial, fun r₅ hr₅ => ?_⟩
        obtain rfl := memH_read_eq ρ hr₅
        exact ⟨h9, Or.inl h14'⟩
      · exact ⟨h9, Or.inl h14'⟩
  exact Prog.returns_of_safe _ _ hsafe hx

variable {P} in
/-- **A call of `OS` writes the message to `11` and draws `12` only when the table had no record of
it.** -/
theorem fdhCvG₂C_callProg_OS (ρ : ParamVal) (qH qS : ℕ) (started : Bool) (i : ℕ)
    (y : P.bitstring) (s : HSt (fdhCvSig P)) (hm : fdhCvRomMemOk ρ s.1)
    (h12 : s.1.arr 12 [i] = none) {out : Out (fdhCvSig P)} {s' : HSt (fdhCvSig P)}
    (hx : (Prog.run (memH ρ) ((fdhCvG₂C P qH qS).callProg ρ started [(1, i)]
      [(3, FdhCvTy.bitstring)] [⟨FdhCvTy.bitstring, y⟩] (fdhCvOS₂ P)) s).Returns (out, s')) :
    s'.1.arr 11 [i] = some ⟨FdhCvTy.bitstring, y⟩ ∧ (s'.1.arr 12 [i] = none ∨
      ∃ d, s'.1.arr 12 [i] = some ⟨FdhCvTy.D, d⟩ ∧ ∀ d', ¬ fdhCvRomRec P s.1 y d') := by
  set m := s.1.write [i] [(3, ⟨FdhCvTy.bitstring, y⟩)] with hmdef
  have hmok : fdhCvRomMemOk ρ m := fdhCvRomMemOk_write hm _ _ (by simp)
  have hm12 : m.arr 12 [i] = none := by
    rw [hmdef, Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl (by simp)), h12]
  have hrec : fdhCvRomRec P m = fdhCvRomRec P s.1 :=
    fdhCvRomRec_write_arg _ _ _ _ (by decide)
  have hsafe : Prog.Safe (memH ρ) (fun _ _ => True)
      (fun _ s' => s'.1.arr 11 [i] = some ⟨FdhCvTy.bitstring, y⟩ ∧ (s'.1.arr 12 [i] = none ∨
        ∃ d, s'.1.arr 12 [i] = some ⟨FdhCvTy.D, d⟩ ∧ ∀ d', ¬ fdhCvRomRec P s.1 y d'))
      ((fdhCvG₂C P qH qS).callProg ρ started [(1, i)] [(3, FdhCvTy.bitstring)]
        [⟨FdhCvTy.bitstring, y⟩] (fdhCvOS₂ P)) s := by
    unfold Pkg.callProg
    refine Prog.Safe.bind _ _ _ (mid := fun _ s₀ => s₀ = s) ?_ fun _ s₀ hs₀ => ?_
    · cases started
      · exact rfl
      · exact rfl
    subst hs₀
    refine ⟨trivial, fun r₀ hr₀ => ?_⟩
    have e₀ : r₀.2 = (m, s₀.2) := memH_write_eq ρ hr₀
    rw [fdhCvOS₂_eq]
    simp only [Body.lower]
    refine ⟨trivial, fun r₁ hr₁ => ?_⟩
    obtain rfl := memH_read_eq ρ hr₁
    refine ⟨trivial, fun r₂ hr₂ => ?_⟩
    have e₂ := memH_write_eq ρ hr₂
    have hv2 : (Exp.evalList (r₀.2.1.env [(1, i)]) [Exp.var 3 [Exp.idx 1]]).headD
        (fdhCvSig P).dfltVal = ⟨FdhCvTy.bitstring, y⟩ := by
      rw [e₀]
      simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.get, hmdef, Mem.write]
    rw [hv2, e₀] at e₂
    refine ⟨trivial, fun r₃ hr₃ => ?_⟩
    obtain ⟨o, ho, e₃⟩ := memH_find_eq ρ hr₃
    rw [e₃, e₂] at *
    cases o with
    | none =>
      have hno := fdhCvOS₂_find_none ρ i m hmok hm12 y ho
      rw [hrec] at hno
      refine ⟨trivial, fun r₄ hr₄ => ⟨trivial, fun r₅ hr₅ => ⟨trivial, fun r₆ hr₆ => ?_⟩⟩⟩
      obtain rfl := memH_read_eq ρ hr₆
      rw [memH_write_eq ρ hr₅, memH_sample_eq ρ hr₄]
      refine ⟨?_, Or.inr ⟨r₄.1, ?_, hno⟩⟩ <;> simp [Mem.write, IdxEnv.vals]
    | some jv =>
      refine ⟨trivial, fun r₄ hr₄ => ?_⟩
      have e₄ := memH_write_eq ρ hr₄
      have hfb : ∀ b ∈ findBind (S := fdhCvSig P) ((fdhCvOS₂Brs P).vars jv.1) jv.2,
          b.1 = 16 ∨ b.1 = 15 := by
        intro b hb
        obtain ⟨u, hu, e⟩ := mem_findBind hb
        rw [e]
        rcases jv with ⟨_ | _ | j, vs⟩ <;>
          simp [Branches.vars, Branches.query, fdhCvOS₂Brs] at hu <;> simp [hu]
      have h9 : r₄.2.1.arr 11 [i] = some ⟨FdhCvTy.bitstring, y⟩ := by
        rw [e₄, Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl fun hmem => by
          obtain ⟨b, hb, he⟩ := List.mem_map.1 hmem
          rcases hfb b hb with h | h <;> rw [h] at he <;> cases he)]
        simp [Mem.write, IdxEnv.vals]
      have h12' : r₄.2.1.arr 12 [i] = none := by
        rw [e₄, Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl fun hmem => by
          obtain ⟨b, hb, he⟩ := List.mem_map.1 hmem
          rcases hfb b hb with h | h <;> rw [h] at he <;> cases he)]
        simpa [Mem.write] using hm12
      rcases jv with ⟨_ | _ | j, vs⟩
      · simp only [Branches.lowerAt, fdhCvOS₂Brs, Body.lower]
        refine ⟨trivial, fun r₅ hr₅ => ?_⟩
        obtain rfl := memH_read_eq ρ hr₅
        exact ⟨h9, Or.inl h12'⟩
      · simp only [Branches.lowerAt, fdhCvOS₂Brs, Body.lower]
        refine ⟨trivial, fun r₅ hr₅ => ?_⟩
        obtain rfl := memH_read_eq ρ hr₅
        exact ⟨h9, Or.inl h12'⟩
      · exact ⟨h9, Or.inl h12'⟩
  exact Prog.returns_of_safe _ _ hsafe hx

variable {P} in
/-- **The memory invariant after a call of `OH`**: the message written to `9` at the index of the
call, `14` drawn there only when the table had no record of the message, and every other entry of
the arrays of the table as before. -/
theorem fdhCvRomMemOk_OH {ρ : ParamVal} {m M : Mem (fdhCvSig P)} {i : ℕ} {y : P.bitstring}
    (hi : i < ρ 0) (hm : fdhCvRomMemOk ρ m) (h11 : M.arr 11 = m.arr 11) (h12 : M.arr 12 = m.arr 12)
    (hother : ∀ w, w ≠ [i] → M.arr 9 w = m.arr 9 w ∧ M.arr 14 w = m.arr 14 w)
    (h9i : M.arr 9 [i] = some ⟨FdhCvTy.bitstring, y⟩)
    (h14i : M.arr 14 [i] = none ∨
      ∃ d, M.arr 14 [i] = some ⟨FdhCvTy.D, d⟩ ∧ ∀ d', ¬ fdhCvRomRec P m y d') :
    fdhCvRomMemOk ρ M := by
  obtain ⟨t9, t11, t14, t12, hf, l14, l12⟩ := hm
  have hnew : ∀ y' d', fdhCvRomRec P M y' d' →
      fdhCvRomRec P m y' d' ∨ (y' = y ∧ M.arr 14 [i] = some ⟨FdhCvTy.D, d'⟩) := by
    rintro y' d' (⟨w, hw9, hw14⟩ | ⟨w, hw11, hw12⟩)
    · by_cases hw : w = [i]
      · subst hw
        rw [h9i] at hw9
        exact Or.inr ⟨(fdhCvVal_inj (Option.some.inj hw9)).symm, hw14⟩
      · obtain ⟨e9, e14⟩ := hother w hw
        exact Or.inl (Or.inl ⟨w, e9 ▸ hw9, e14 ▸ hw14⟩)
    · exact Or.inl (Or.inr ⟨w, h11 ▸ hw11, h12 ▸ hw12⟩)
  refine ⟨fun w v hv => ?_, fun w v hv => ?_, fun w v hv => ?_, fun w v hv => ?_, ?_,
    fun w hw => ?_,
    fun w hw => ?_⟩
  · by_cases hw : w = [i]
    · subst hw
      rw [h9i] at hv
      cases hv
      rfl
    · exact t9 w v ((hother w hw).1 ▸ hv)
  · exact t11 w v (h11 ▸ hv)
  · by_cases hw : w = [i]
    · subst hw
      rcases h14i with h | ⟨d, h, -⟩ <;> rw [h] at hv <;> cases hv
      rfl
    · exact t14 w v ((hother w hw).2 ▸ hv)
  · exact t12 w v (h12 ▸ hv)
  · intro y' d₁ d₂ r₁ r₂
    rcases hnew _ _ r₁ with r₁ | ⟨rfl, e₁⟩ <;> rcases hnew _ _ r₂ with r₂ | ⟨hy₂, e₂⟩
    · exact hf _ _ _ r₁ r₂
    · subst hy₂
      rcases h14i with h | ⟨d, h, hno⟩
      · rw [h] at e₂
        cases e₂
      · exact absurd r₁ (hno _)
    · rcases h14i with h | ⟨d, h, hno⟩
      · rw [h] at e₁
        cases e₁
      · exact absurd r₂ (hno _)
    · rw [e₁] at e₂
      exact fdhCvVal_inj (Option.some.inj e₂)
  · by_cases hw' : w = [i]
    · exact ⟨i, hw', hi⟩
    · exact l14 w ((hother w hw').2 ▸ hw)
  · exact l12 w (h12 ▸ hw)

variable {P} in
/-- **The memory invariant after a call of `OS`**. -/
theorem fdhCvRomMemOk_OS {ρ : ParamVal} {m M : Mem (fdhCvSig P)} {i : ℕ} {y : P.bitstring}
    (hi : i < ρ 1) (hm : fdhCvRomMemOk ρ m) (h9 : M.arr 9 = m.arr 9) (h14 : M.arr 14 = m.arr 14)
    (hother : ∀ w, w ≠ [i] → M.arr 11 w = m.arr 11 w ∧ M.arr 12 w = m.arr 12 w)
    (h11i : M.arr 11 [i] = some ⟨FdhCvTy.bitstring, y⟩)
    (h12i : M.arr 12 [i] = none ∨
      ∃ d, M.arr 12 [i] = some ⟨FdhCvTy.D, d⟩ ∧ ∀ d', ¬ fdhCvRomRec P m y d') :
    fdhCvRomMemOk ρ M := by
  obtain ⟨t9, t11, t14, t12, hf, l14, l12⟩ := hm
  have hnew : ∀ y' d', fdhCvRomRec P M y' d' →
      fdhCvRomRec P m y' d' ∨ (y' = y ∧ M.arr 12 [i] = some ⟨FdhCvTy.D, d'⟩) := by
    rintro y' d' (⟨w, hw9, hw14⟩ | ⟨w, hw11, hw12⟩)
    · exact Or.inl (Or.inl ⟨w, h9 ▸ hw9, h14 ▸ hw14⟩)
    · by_cases hw : w = [i]
      · subst hw
        rw [h11i] at hw11
        exact Or.inr ⟨(fdhCvVal_inj (Option.some.inj hw11)).symm, hw12⟩
      · obtain ⟨e11, e12⟩ := hother w hw
        exact Or.inl (Or.inr ⟨w, e11 ▸ hw11, e12 ▸ hw12⟩)
  refine ⟨fun w v hv => ?_, fun w v hv => ?_, fun w v hv => ?_, fun w v hv => ?_, ?_,
    fun w hw => ?_,
    fun w hw => ?_⟩
  · exact t9 w v (h9 ▸ hv)
  · by_cases hw : w = [i]
    · subst hw
      rw [h11i] at hv
      cases hv
      rfl
    · exact t11 w v ((hother w hw).1 ▸ hv)
  · exact t14 w v (h14 ▸ hv)
  · by_cases hw : w = [i]
    · subst hw
      rcases h12i with h | ⟨d, h, -⟩ <;> rw [h] at hv <;> cases hv
      rfl
    · exact t12 w v ((hother w hw).2 ▸ hv)
  · intro y' d₁ d₂ r₁ r₂
    rcases hnew _ _ r₁ with r₁ | ⟨rfl, e₁⟩ <;> rcases hnew _ _ r₂ with r₂ | ⟨hy₂, e₂⟩
    · exact hf _ _ _ r₁ r₂
    · subst hy₂
      rcases h12i with h | ⟨d, h, hno⟩
      · rw [h] at e₂
        cases e₂
      · exact absurd r₁ (hno _)
    · rcases h12i with h | ⟨d, h, hno⟩
      · rw [h] at e₁
        cases e₁
      · exact absurd r₂ (hno _)
    · rw [e₁] at e₂
      exact fdhCvVal_inj (Option.some.inj e₂)
  · exact l14 w (h14 ▸ hw)
  · by_cases hw' : w = [i]
    · exact ⟨i, hw', hi⟩
    · exact l12 w ((hother w hw').2 ▸ hw)

/-- Game 2 with the cell is well formed. -/
theorem fdhCvG₂C_wf (qH qS : ℕ) : (fdhCvG₂C P qH qS).WF := Pkg.wfB_sound _ (by
  wfB_closed (fdhCvG₂C fdhCvPrims₀ 0 0) via fdhCvSigMap P, (fun o : FdhCvOrc => o))

/-- The encodings of the interface give each declaration of game 2 with the cell its arguments. -/
theorem fdhCvG₂C_argsSized (qH qS : ℕ) : (fdhCvEnc P qH qS).ArgsSized (fdhCvG₂C P qH qS) := by
  intro o xs b h a
  simp only [Pkg.decls, OSet.decls, fdhCvG₂C, fdhCvG₂, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    simp [fdhCvEnc]

/-- **The calls of game 2 with the cell, erasing the variables of the finds, keep the invariant.**
`Ogen` and `OT` write none of the arrays of the table; `OH` at `i` writes the message to `9[i]`
and draws `14[i]` only when the table had no record of it (`fdhCvG₂C_callProg_OH`), and `14[i]`
was undefined since the instance was not used; `OS` likewise. -/
theorem fdhCvRom_keep (ρ : ParamVal) (qH qS : ℕ) (st : DenSt (fdhCvSig P))
    (used : (o : (fdhCvIface P qH qS).Orc) → (fdhCvIface P qH qS).Idx o → Bool)
    (o : (fdhCvIface P qH qS).Orc) (i : (fdhCvIface P qH qS).Idx o) (a : fdhCvArg P o)
    (r : DenSt (fdhCvSig P) × CvRet ((fdhCvIface P qH qS).Res o) × List (fdhCvIface P qH qS).Ev)
    (hst : fdhCvRomInv P ρ qH qS st used) (hu : used o i = false)
    (hr : (((fdhCvG₂C P qH qS).denE ρ (fdhCvEnc P qH qS) fdhCvRomXL).body st o i a).Returns r) :
    fdhCvRomInv P ρ qH qS r.1 (Function.update used o (Function.update (used o) i true)) := by
  obtain ⟨r', hr', hr2⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
  obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr2
  have hden' := Pkg.den_body_inv ρ (fdhCvG₂C_wf P qH qS) ImpSig.wellSized_empty
    (fdhCvG₂C_argsSized P qH qS) hst.1 o i a r' hr'
  have hmono : ∀ (o' : FdhCvOrc) (j : (fdhCvIface P qH qS).Idx o'), used o' j = true →
      Function.update used o (Function.update (used o) i true) o' j = true :=
    fun _ _ hj => used_update_of hj
  suffices key : fdhCvRomMemOk ρ r'.1.mem ∧
      (∀ u, (r'.1.mem.arr 14 [u]).isSome → ∃ j : Fin qH, j.val = u ∧
        Function.update used o (Function.update (used o) i true) FdhCvOrc.OH j = true) ∧
      (∀ u, (r'.1.mem.arr 12 [u]).isSome → ∃ j : Fin qS, j.val = u ∧
        Function.update used o (Function.update (used o) i true) FdhCvOrc.OS j = true) by
    have hE : ∀ x : Var, x = 9 ∨ x = 11 ∨ x = 12 ∨ x = 14 →
        (r'.1.mem.erase fdhCvRomXL).arr x = r'.1.mem.arr x := fun x hx =>
      Mem.erase_arr_of_not_mem _ _ _ (by rcases hx with rfl | rfl | rfl | rfl <;> decide)
    refine ⟨Pkg.denInv_erase _ hden' (by simp [fdhCvG₂C, fdhCvG₂]) (fdhCvG₂C_siteFacts P qH qS),
      fdhCvRomMemOk_congr key.1 (hE 9 (by simp)) (hE 11 (by simp)) (hE 12 (by simp))
        (hE 14 (by simp)), fun u hu' => key.2.1 u ?_, fun u hu' => key.2.2 u ?_⟩
    · change ((r'.1.mem.erase fdhCvRomXL).arr 14 [u]).isSome = true at hu'
      rwa [hE 14 (by simp)] at hu'
    · change ((r'.1.mem.erase fdhCvRomXL).arr 12 [u]).isSome = true at hu'
      rwa [hE 12 (by simp)] at hu'
  have hold : ∀ M : Mem (fdhCvSig P), M.arr 12 = st.mem.arr 12 → M.arr 14 = st.mem.arr 14 →
      (∀ u, (M.arr 14 [u]).isSome → ∃ j : Fin qH, j.val = u ∧
        Function.update used o (Function.update (used o) i true) FdhCvOrc.OH j = true) ∧
      (∀ u, (M.arr 12 [u]).isSome → ∃ j : Fin qS, j.val = u ∧
        Function.update used o (Function.update (used o) i true) FdhCvOrc.OS j = true) :=
    fun M e12 e14 => ⟨fun u hu' => by
        rw [e14] at hu'
        obtain ⟨j, hj, hj'⟩ := hst.2.2.1 u hu'
        exact ⟨j, hj, hmono _ _ hj'⟩,
      fun u hu' => by
        rw [e12] at hu'
        obtain ⟨j, hj, hj'⟩ := hst.2.2.2 u hu'
        exact ⟨j, hj, hmono _ _ hj'⟩⟩
  have hcong : ∀ M : Mem (fdhCvSig P), M.arr 9 = st.mem.arr 9 → M.arr 11 = st.mem.arr 11 →
      M.arr 12 = st.mem.arr 12 → M.arr 14 = st.mem.arr 14 → fdhCvRomMemOk ρ M :=
    fun M e9 e11 e12 e14 => fdhCvRomMemOk_congr hst.2.1 e9 e11 e12 e14
  simp only [Pkg.den] at hr'
  split at hr'
  · obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
    exact ⟨hst.2.1, hold _ rfl rfl⟩
  · rename_i ι xs b h
    obtain ⟨⟨out, s'⟩, hx, hr''⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr'
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr''
    change fdhCvRomMemOk ρ s'.1 ∧
      (∀ u, (s'.1.arr 14 [u]).isSome → ∃ j : Fin qH, j.val = u ∧
        Function.update used o (Function.update (used o) i true) FdhCvOrc.OH j = true) ∧
      (∀ u, (s'.1.arr 12 [u]).isSome → ∃ j : Fin qS, j.val = u ∧
        Function.update used o (Function.update (used o) i true) FdhCvOrc.OS j = true)
    have hcall : ∀ y, y ∉ xs.map Prod.fst → y ∉ b.defs → s'.1.arr y = st.mem.arr y :=
      fun y hy hb => Pkg.callProg_arr ρ y _ _ ι xs _ b (by simp [fdhCvG₂C, fdhCvG₂]) hy hb _ hx
    have hat := Pkg.callProg_writes_at ρ _ rfl _ ι xs _ b _ hx
    rcases fdhCvG₂C_inst ρ qH qS hst.1 h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, k, v, hk, hv, rfl, rfl, rfl⟩ | ⟨rfl, k, v, hk, hv, rfl, rfl, rfl⟩
    · have e : ∀ y : Var, y = 9 ∨ y = 11 ∨ y = 12 ∨ y = 14 → s'.1.arr y = st.mem.arr y :=
        fun y hy => hcall y (by simp) (by
          rcases hy with rfl | rfl | rfl | rfl <;> simp [fdhCvRomOgen, Body.defs])
      exact ⟨hcong _ (e 9 (by simp)) (e 11 (by simp)) (e 12 (by simp)) (e 14 (by simp)),
        hold _ (e 12 (by simp)) (e 14 (by simp))⟩
    · have e : ∀ y : Var, y = 9 ∨ y = 11 ∨ y = 12 ∨ y = 14 → s'.1.arr y = st.mem.arr y :=
        fun y hy => hcall y (by
          rcases hy with rfl | rfl | rfl | rfl <;> (change _ ∉ ([5, 6] : List Var); decide)) (by
          rcases hy with rfl | rfl | rfl | rfl <;> simp [fdhCvOT₂, Body.defs, Branches.defs])
      exact ⟨hcong _ (e 9 (by simp)) (e 11 (by simp)) (e 12 (by simp)) (e 14 (by simp)),
        hold _ (e 12 (by simp)) (e 14 (by simp))⟩
    · change List.drop k [(i : Fin qH).val] = [v] at hk
      obtain rfl := fdhCv_drop_singleton hk
      have hD : st.mem.arr 14 [(i : Fin qH).val] = none := by
        cases h' : st.mem.arr 14 [(i : Fin qH).val] with
        | none => rfl
        | some _ =>
          obtain ⟨j, hj, hj'⟩ := hst.2.2.1 _ (by rw [h']; rfl)
          have hji : j = i := Fin.ext hj
          subst hji
          rw [hu] at hj'
          cases hj'
      obtain ⟨hQi, hDi⟩ := fdhCvG₂C_callProg_OH ρ qH qS st.started _ (a : P.bitstring) (st.mem, [])
        hst.2.1 hD hx
      have e : ∀ y : Var, y = 11 ∨ y = 12 → s'.1.arr y = st.mem.arr y := fun y hy =>
        hcall y (by rcases hy with rfl | rfl <;> (change _ ∉ ([2] : List Var); decide))
          (by rcases hy with rfl | rfl <;> simp [fdhCvOH₂, Body.defs, Branches.defs])
      have hother : ∀ w, w ≠ [(i : Fin qH).val] →
          s'.1.arr 9 w = st.mem.arr 9 w ∧ s'.1.arr 14 w = st.mem.arr 14 w :=
        fun w hw => ⟨hat 9 w (by simpa [IdxEnv.vals] using hw),
          hat 14 w (by simpa [IdxEnv.vals] using hw)⟩
      refine ⟨fdhCvRomMemOk_OH hv hst.2.1 (e 11 (by simp)) (e 12 (by simp)) hother hQi hDi, ?_⟩
      refine ⟨fun u hu' => ?_, fun u hu' => ?_⟩
      · by_cases hui : u = (i : Fin qH).val
        · exact ⟨i, hui.symm, used_update_self (I := fdhCvIface P qH qS) used _ _⟩
        · rw [(hother [u] (by simpa using hui)).2] at hu'
          obtain ⟨j, hj, hj'⟩ := hst.2.2.1 u hu'
          exact ⟨j, hj, hmono _ _ hj'⟩
      · rw [e 12 (by simp)] at hu'
        obtain ⟨j, hj, hj'⟩ := hst.2.2.2 u hu'
        exact ⟨j, hj, hmono _ _ hj'⟩
    · change List.drop k [(i : Fin qS).val] = [v] at hk
      obtain rfl := fdhCv_drop_singleton hk
      have hD : st.mem.arr 12 [(i : Fin qS).val] = none := by
        cases h' : st.mem.arr 12 [(i : Fin qS).val] with
        | none => rfl
        | some _ =>
          obtain ⟨j, hj, hj'⟩ := hst.2.2.2 _ (by rw [h']; rfl)
          have hji : j = i := Fin.ext hj
          subst hji
          rw [hu] at hj'
          cases hj'
      obtain ⟨hQi, hDi⟩ := fdhCvG₂C_callProg_OS ρ qH qS st.started _ (a : P.bitstring) (st.mem, [])
        hst.2.1 hD hx
      have e : ∀ y : Var, y = 9 ∨ y = 14 → s'.1.arr y = st.mem.arr y := fun y hy =>
        hcall y (by rcases hy with rfl | rfl <;> (change _ ∉ ([3] : List Var); decide))
          (by rcases hy with rfl | rfl <;> simp [fdhCvOS₂, Body.defs, Branches.defs])
      have hother : ∀ w, w ≠ [(i : Fin qS).val] →
          s'.1.arr 11 w = st.mem.arr 11 w ∧ s'.1.arr 12 w = st.mem.arr 12 w :=
        fun w hw => ⟨hat 11 w (by simpa [IdxEnv.vals] using hw),
          hat 12 w (by simpa [IdxEnv.vals] using hw)⟩
      refine ⟨fdhCvRomMemOk_OS hv hst.2.1 (e 9 (by simp)) (e 14 (by simp)) hother hQi hDi, ?_⟩
      refine ⟨fun u hu' => ?_, fun u hu' => ?_⟩
      · rw [e 14 (by simp)] at hu'
        obtain ⟨j, hj, hj'⟩ := hst.2.2.1 u hu'
        exact ⟨j, hj, hmono _ _ hj'⟩
      · by_cases hui : u = (i : Fin qS).val
        · exact ⟨i, hui.symm, used_update_self (I := fdhCvIface P qH qS) used _ _⟩
        · rw [(hother [u] (by simpa using hui)).2] at hu'
          obtain ⟨j, hj, hj'⟩ := hst.2.2.2 u hu'
          exact ⟨j, hj, hmono _ _ hj'⟩

/-! ## The random oracle link -/

/-- The invariant holds at the initial state, before any call. -/
theorem fdhCvRomInv_initSt (ρ : ParamVal) (qH qS : ℕ) :
    fdhCvRomInv P ρ qH qS (fdhCvG₂C P qH qS).initSt fun _ _ => false := by
  refine ⟨Pkg.denInv_initSt _, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp [Pkg.initSt, Pkg.initMem, fdhCvRomRec]

/-- **Game 2 realizes the plugged right side of `rom(hash)` with bound `0`**, at every instance of
the primitives and every number of queries. -/
theorem fdhCvG₂_indist_G₁R (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₂ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₁R P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0 :=
  fdhCvG₂_indist_G₁R_of_calls P qH qS ρ (fdhCvRomInv P ρ qH qS) (fdhCvRomInv_initSt P ρ qH qS)
    (fun st used o i a r hst hu hr => fdhCvRom_keep P ρ qH qS st used o i a r hst hu hr)
    (fun st used o i a ι xs b hst hu h => fdhCvRom_step P ρ qH qS st used o i a ι xs b hst hu h)

/-- **The plugged right side of `rom(hash)` realizes game 2 with bound `0`**: the link `hR` of
the FDH end theorem, at every instance. -/
theorem fdhCvG₁R_indist_G₂ (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₁R P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₂ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0 :=
  UCCoupling.realizes_symm (fdhCvG₂_indist_G₁R P qH qS ρ)

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH
