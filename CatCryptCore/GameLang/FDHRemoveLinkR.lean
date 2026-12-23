/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.FDHRemoveLink
public import CatCryptCore.GameLang.FDHEagerRemove9
public import CatCryptCore.GameLang.FindReq

/-!
# FDH: the right plug of `remove_invf(f)` against the eager form of game 9

The right side of `remove_invf(f)` plugged into its context (`fdhCvG₈R`,
`GameLang/FDHRemoveInvfStep.lean`) draws a key pair (variable `40`) and a table (variable `41`) in
its first activation, keeps in `14` and `12` the images of the entries of the table under the
public key of the pair, and answers `OS` by the entries, kept in `31`, `32` or `33`. The eager form
of game 9 with both groups on one table (`fdhCvG₉ER`, `GameLang/FDHEagerRemove9.lean`) keeps the
entries themselves in `22` and `21`, a constant in `14` and `12`, draws a seed in its initial
oracle, and its `find`s require `22` and `21` where those of the right plug require `14` and `12`.

The right plug is the eager form of game 9 with its bodies mapped (`fdhRem9LT`) and the draws of
`remove_invf` in its first activation (`fdhCvG₈R_eq`); the two realize one another through
`Pkg.indist_mapBody_withInit` with the memory map `fdhRem9F` (the key pair of the seed, the
table `30` under the name `41`, the images in `14` and `12` where `22` and `21` are defined, the
answers `31`, `32`, `33`), the `find`s compared through `FindQ.dist_reqRen`
(`GameLang/FindReq.lean`).

## Main results

* `fdhRem9OHE`, `fdhRem9OSE`, `fdhRem9OTE` — the bodies of the eager form of game 9.
* `fdhRemOHR`, `fdhRemOSR` — the bodies of the right plug.
* `fdhRem9LT`, `fdhCvG₉ER_eq`, `fdhCvG₈R_eq` — the body map and the two games over these bodies.
* `fdhRem9F`, `fdhRem9Inv` — the memory map and the invariant of the eager form of game 9.
* `fdhRem9_sim_OH`, `fdhRem9_sim_OS`, `fdhRem9_sim_OT`, `fdhRem9_sim_Ogen` — the oracles of the
  eager form of game 9 simulate those of the right plug.
* `fdhRem9_step`, `fdhRem9_keep` — the per-call facts of `Pkg.indist_mapBody_withInit`.
* `fdhCvG₉ER_indist_G₈RE` — the eager form of game 9 realizes the right plug with bound `0`.
* `fdhCvG₈R_indist_G₉` — the right plug realizes game 9 with bound `0`: the link `h₈R`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.CryptoVerifLogic.Deep CatCrypt.GameLang.Lib CatCrypt.Crypto.UCTransparent

variable (P : FdhCvPrims)

section Bodies

variable (n : ℕ)

/-- The image under the public key of the seed `1`: `f(pkgen(1), e)`. -/
abbrev fdhRemImgE (e : Exp (fdhTabSig P n)) : Exp (fdhTabSig P n) :=
  .app (fdhTabB .f) [.app (fdhTabB .pkgen) [.var 1 []], e]

/-- The hash oracle of the eager form of game 9: the preimage of a new message at its even slot in
`22`, a constant in `14`. -/
noncomputable def fdhRem9OHE : Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n)) :=
  .find
    (.cons [(13, 0)] [(22, [.var 13 [.idx 0]]), (2, [.var 13 [.idx 0]])]
      (.app (fdhTabB .eq_bitstring) [.var 2 [.idx 0], .var 2 [.var 13 [.idx 0]]])
      (.ret [fdhRemImgE P n (.var 22 [.var 13 [.idx 0]])] 2)
      (.cons [(10, 1)] [(21, [.var 10 [.idx 0]]), (3, [.var 10 [.idx 0]])]
        (.app (fdhTabB .eq_bitstring) [.var 2 [.idx 0], .var 3 [.var 10 [.idx 0]]])
        (.ret [fdhRemImgE P n (.var 21 [.var 10 [.idx 0]])] 2)
        .nil))
    (.assign 22 (fdhRemAt P n .OH) (.assign 14 (.app (fdhTabB .cst_D) [])
      (.ret [fdhRemImgE P n (.var 22 [.idx 0])] 2)))

/-- The signing oracle of the eager form of game 9: the preimages. -/
noncomputable def fdhRem9OSE : Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n)) :=
  .find
    (.cons [(16, 0)] [(22, [.var 16 [.idx 1]]), (2, [.var 16 [.idx 1]])]
      (.app (fdhTabB .eq_bitstring) [.var 3 [.idx 1], .var 2 [.var 16 [.idx 1]]])
      (.ret [.var 22 [.var 16 [.idx 1]]] 3)
      (.cons [(15, 1)] [(21, [.var 15 [.idx 1]]), (3, [.var 15 [.idx 1]])]
        (.app (fdhTabB .eq_bitstring) [.var 3 [.idx 1], .var 3 [.var 15 [.idx 1]]])
        (.ret [.var 21 [.var 15 [.idx 1]]] 3)
        .nil))
    (.assign 21 (fdhRemAt P n .OS) (.assign 12 (.app (fdhTabB .cst_D) [])
      (.ret [.var 21 [.idx 1]] 3)))

/-- The test oracle of game 9: it compares with the image of the preimage `22`. -/
noncomputable def fdhRem9OTE : Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n)) :=
  .find
    (.cons [(20, 0)] [(22, [.var 20 []]), (2, [.var 20 []])]
      (.app (fdhTabB .eq_bitstring) [.var 5 [], .var 2 [.var 20 []]])
      (.assign 18 (.app (fdhTabB .f) [.var 8 [], .var 6 []])
        (.ite (.app (fdhTabB .eq_D) [.var 18 [], fdhRemImgE P n (.var 22 [.var 20 []])])
          (fdhRemOTTail P n)
          .yield))
      .nil)
    .yield

/-- The image under the public key of the pair `40`: `f(pk(40), e)`. -/
abbrev fdhRemImgR (e : Exp (fdhTabSig P n)) : Exp (fdhTabSig P n) :=
  .app (fdhTabB .f) [.app (Sum.inr FdhTabFn.pk) [.var 40 []], e]

/-- The hash oracle of the right plug: the image of the entry of `41` at the even slot. -/
noncomputable def fdhRemOHR : Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n)) :=
  .find
    (.cons [(13, 0)] [(14, [.var 13 [.idx 0]]), (2, [.var 13 [.idx 0]])]
      (.app (fdhTabB .eq_bitstring) [.var 2 [.idx 0], .var 2 [.var 13 [.idx 0]]])
      (.ret [.var 14 [.var 13 [.idx 0]]] 2)
      (.cons [(10, 1)] [(12, [.var 10 [.idx 0]]), (3, [.var 10 [.idx 0]])]
        (.app (fdhTabB .eq_bitstring) [.var 2 [.idx 0], .var 3 [.var 10 [.idx 0]]])
        (.ret [.var 12 [.var 10 [.idx 0]]] 2)
        .nil))
    (.assign 14 (fdhRemImgR P n (fdhRemAtL P n (fdhEven P (.idx 0)))) (.ret [.var 14 [.idx 0]] 2))

/-- The signing oracle of the right plug: the entries of `41`, kept in `31`, `32` or `33`. -/
noncomputable def fdhRemOSR : Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n)) :=
  .find
    (.cons [(16, 0)] [(14, [.var 16 [.idx 1]]), (2, [.var 16 [.idx 1]])]
      (.app (fdhTabB .eq_bitstring) [.var 3 [.idx 1], .var 2 [.var 16 [.idx 1]]])
      (.assign 31 (fdhRemAtL P n (fdhEven P (.var 16 [.idx 1]))) (.ret [.var 31 [.idx 1]] 3))
      (.cons [(15, 1)] [(12, [.var 15 [.idx 1]]), (3, [.var 15 [.idx 1]])]
        (.app (fdhTabB .eq_bitstring) [.var 3 [.idx 1], .var 3 [.var 15 [.idx 1]]])
        (.assign 32 (fdhRemAtL P n (fdhOdd P (.var 15 [.idx 1]))) (.ret [.var 32 [.idx 1]] 3))
        .nil))
    (.assign 12 (fdhRemImgR P n (fdhRemAtL P n (fdhOdd P (.idx 1))))
      (.assign 33 (fdhRemAtL P n (fdhOdd P (.idx 1))) (.ret [.var 33 [.idx 1]] 3)))

/-- The body map from the eager form of game 9 to the right plug of `remove_invf(f)`. -/
noncomputable def fdhRem9LT (b : Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n))) :
    Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n)) :=
  Body.replaceEq (fdhRem9OTE P n) (fdhRemOTE P n)
    (Body.replaceEq (fdhRem9OSE P n) (fdhRemOSR P n)
      (Body.replaceEq (fdhRem9OHE P n) (fdhRemOHR P n)
        (Body.replaceEq (fdhRemOgenE P n) (fdhRemOgenL P n) b)))

end Bodies

/-- **The eager form of game 9 with both groups on one table** over its bodies. -/
theorem fdhCvG₉ER_eq (n qH qS : ℕ) :
    fdhCvG₉ER P n qH qS = ⟨[(fdhTabVar, Sum.inr FdhTabTy.tab)], [],
      .decl FdhCvOrc.Ogen [] (fdhRemOgenE P n),
      [(1, .par (.par
        (.repl 0 0 (.decl FdhCvOrc.OH [(2, .inl .bitstring)] (fdhRem9OHE P n)))
        (.repl 1 1 (.decl FdhCvOrc.OS [(3, .inl .bitstring)] (fdhRem9OSE P n))))
        (.decl FdhCvOrc.OT [(5, .inl .bitstring), (6, .inl .D)]
          (fdhRem9OTE P n)))]⟩ := by
  rfl

/-- The body map at the initial oracle. -/
theorem fdhRem9LT_Ogen (n : ℕ) : fdhRem9LT P n (fdhRemOgenE P n) = fdhRemOgenL P n := by
  simp [fdhRem9LT, Body.replaceEq, fdhRemOgenE, fdhRem9OHE, fdhRem9OSE, fdhRem9OTE, fdhRemOgenL]

/-- The body map at the hash oracle. -/
theorem fdhRem9LT_OH (n : ℕ) : fdhRem9LT P n (fdhRem9OHE P n) = fdhRemOHR P n := by
  simp [fdhRem9LT, Body.replaceEq, fdhRemOgenE, fdhRem9OHE, fdhRem9OSE, fdhRem9OTE, fdhRemOHR]

/-- The body map at the signing oracle. -/
theorem fdhRem9LT_OS (n : ℕ) : fdhRem9LT P n (fdhRem9OSE P n) = fdhRemOSR P n := by
  simp [fdhRem9LT, Body.replaceEq, fdhRemOgenE, fdhRem9OHE, fdhRem9OSE, fdhRem9OTE, fdhRemOSR]

/-- The body map at the test oracle. -/
theorem fdhRem9LT_OT (n : ℕ) : fdhRem9LT P n (fdhRem9OTE P n) = fdhRemOTE P n := by
  simp [fdhRem9LT, Body.replaceEq, fdhRemOgenE, fdhRem9OHE, fdhRem9OSE, fdhRem9OTE, fdhRemOTE]

/-- **The right plug of `remove_invf(f)`** is the eager form of game 9 with both groups on one table
with its bodies mapped by `fdhRem9LT` and the draws of `remove_invf` in its first activation. -/
theorem fdhCvG₈R_eq (qH qS : ℕ) :
    fdhCvG₈R P qH qS =
      ((fdhCvG₉ER P (2 * (qH + qS)) qH qS).mapBody (fdhRem9LT P (2 * (qH + qS)))).withInit
        [(40, Sum.inr FdhTabTy.kp), (41, Sum.inr FdhTabTy.tab)] := by
  rw [fdhCvG₉ER_eq]
  simp only [Pkg.withInit, Pkg.mapBody, OSet.mapBody, List.map, fdhRem9LT_Ogen, fdhRem9LT_OH,
    fdhRem9LT_OS, fdhRem9LT_OT]
  rfl

section Map

variable (n : ℕ)

/-- The image `f(pkgen(1), at(30, even(j)))` of the entry of the table at the even slot. -/
noncomputable def fdhRem9E14 : Exp (fdhTabSig P n) :=
  fdhRemImgE P n (.app (Sum.inr FdhTabFn.at) [.var fdhTabVar [], fdhEven P (.idx 1)])

/-- The image `f(pkgen(1), at(30, odd(j)))` of the entry of the table at the odd slot. -/
noncomputable def fdhRem9E12 : Exp (fdhTabSig P n) :=
  fdhRemImgE P n (.app (Sum.inr FdhTabFn.at) [.var fdhTabVar [], fdhOdd P (.idx 1)])

/-- The entry `at(30, even(16[j]))` of the table at the slot of a hashed message. -/
noncomputable def fdhRem9E31 : Exp (fdhTabSig P n) :=
  .app (Sum.inr FdhTabFn.at) [.var fdhTabVar [], fdhEven P (.var 16 [.idx 1])]

/-- The entry `at(30, odd(15[j]))` of the table at the slot of a signed message. -/
noncomputable def fdhRem9E32 : Exp (fdhTabSig P n) :=
  .app (Sum.inr FdhTabFn.at) [.var fdhTabVar [], fdhOdd P (.var 15 [.idx 1])]

/-- The entry `at(30, odd(j))` of the table at the odd slot. -/
noncomputable def fdhRem9E33 : Exp (fdhTabSig P n) :=
  .app (Sum.inr FdhTabFn.at) [.var fdhTabVar [], fdhOdd P (.idx 1)]

/-- **The memory of the right plug at a memory of the eager form of game 9.** The key pair (`40`)
of the seed, the table `30` under the name `41`, the images in `14` and `12` where the preimages
`22` and `21` are defined, the answers `31`, `32`, `33` of `OS`; the seed, the table `30` and the
preimages `22`, `21` erased; the other arrays as they are. -/
noncomputable def fdhRem9F (m : Mem (fdhTabSig P n)) : Mem (fdhTabSig P n) :=
  { m with
    arr := fun x ĩ =>
      if x = 1 then none
      else if x = fdhTabVar then none
      else if x = 21 then none
      else if x = 22 then none
      else if x = 40 then
        if ĩ = [] then (fdhRemSeed P n m).map fun s => ⟨Sum.inr FdhTabTy.kp, (P.pkgen s, P.skgen s)⟩
        else none
      else if x = 41 then m.arr fdhTabVar ĩ
      else if x = 14 then fdhRemAns P n m 22 (fdhRem9E14 P n) ĩ
      else if x = 12 then fdhRemAns P n m 21 (fdhRem9E12 P n) ĩ
      else if x = 31 then fdhRemAns P n m 16 (fdhRem9E31 P n) ĩ
      else if x = 32 then fdhRemAns P n m 15 (fdhRem9E32 P n) ĩ
      else if x = 33 then fdhRemAns P n m 21 (fdhRem9E33 P n) ĩ
      else m.arr x ĩ }

/-- The variables whose arrays the memory map changes. -/
def fdhRem9Changed : List Var := [1, 12, 14, 21, 22, 31, 32, 33, 40, 41, fdhTabVar]

/-- The variables the memory map reads or changes. -/
def fdhRem9Vars : List Var := [1, 12, 14, 15, 16, 21, 22, 31, 32, 33, 40, 41, fdhTabVar]

/-- The memory map agrees with the memory outside the variables it changes. -/
theorem fdhRem9F_agree (m : Mem (fdhTabSig P n)) :
    Mem.AgreeOn (fun x => x ∉ fdhRem9Changed) (fdhRem9F P n m) m := by
  refine ⟨fun x hx => ?_, rfl, rfl⟩
  simp only [fdhRem9Changed, fdhTabVar, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hx
  obtain ⟨h1, h12, h14, h21, h22, h31, h32, h33, h40, h41, h30⟩ := hx
  funext w
  simp [fdhRem9F, h1, h12, h14, h21, h22, h31, h32, h33, h40, h41, fdhTabVar, h30]

/-- The variables the memory map reads at an array. -/
def fdhRem9Reads (x : Var) : List Var :=
  if x = 14 then [22, 1, fdhTabVar] else if x = 12 then [21, 1, fdhTabVar]
  else if x = 31 then [16, fdhTabVar] else if x = 32 then [15, fdhTabVar]
  else if x = 33 then [21, fdhTabVar] else if x = 40 then [1] else if x = 41 then [fdhTabVar]
  else [x]

/-- **The memory map at an array reads only `fdhRem9Reads`.** -/
theorem fdhRem9F_arr_congr_reads (m m' : Mem (fdhTabSig P n)) (x : Var) (hc : m.cell = m'.cell)
    (h : ∀ z ∈ fdhRem9Reads x, m.arr z = m'.arr z) :
    (fdhRem9F P n m).arr x = (fdhRem9F P n m').arr x := by
  funext w
  by_cases h1 : x = 1
  · subst h1; simp [fdhRem9F]
  by_cases h30 : x = fdhTabVar
  · subst h30; simp [fdhRem9F, fdhTabVar]
  by_cases h21 : x = 21
  · subst h21; simp [fdhRem9F, fdhTabVar]
  by_cases h22 : x = 22
  · subst h22; simp [fdhRem9F, fdhTabVar]
  by_cases h40 : x = 40
  · subst h40
    have h1' := h 1 (by simp [fdhRem9Reads])
    simp [fdhRem9F, fdhRemSeed, h1', fdhTabVar]
  by_cases h41 : x = 41
  · subst h41
    have h' := h fdhTabVar (by simp [fdhRem9Reads])
    simp only [fdhRem9F, fdhTabVar] at h' ⊢
    simp [h']
  by_cases h14 : x = 14
  · subst h14
    simp only [fdhRem9F, fdhTabVar]
    norm_num
    rw [fdhRemAns_congr P n m m' 22 _ hc (h 22 (by simp [fdhRem9Reads])) fun z hz => h z (by
      simp [fdhRem9E14, Exp.occurs, Exp.occursList] at hz
      rcases hz with rfl | rfl <;> simp [fdhRem9Reads])]
  by_cases h12 : x = 12
  · subst h12
    simp only [fdhRem9F, fdhTabVar]
    norm_num
    rw [fdhRemAns_congr P n m m' 21 _ hc (h 21 (by simp [fdhRem9Reads])) fun z hz => h z (by
      simp [fdhRem9E12, Exp.occurs, Exp.occursList] at hz
      rcases hz with rfl | rfl <;> simp [fdhRem9Reads])]
  by_cases h31 : x = 31
  · subst h31
    simp only [fdhRem9F, fdhTabVar]
    norm_num
    rw [fdhRemAns_congr P n m m' 16 _ hc (h 16 (by simp [fdhRem9Reads])) fun z hz => h z (by
      simp [fdhRem9E31, Exp.occurs, Exp.occursList] at hz
      rcases hz with rfl | rfl <;> simp [fdhRem9Reads])]
  by_cases h32 : x = 32
  · subst h32
    simp only [fdhRem9F, fdhTabVar]
    norm_num
    rw [fdhRemAns_congr P n m m' 15 _ hc (h 15 (by simp [fdhRem9Reads])) fun z hz => h z (by
      simp [fdhRem9E32, Exp.occurs, Exp.occursList] at hz
      rcases hz with rfl | rfl <;> simp [fdhRem9Reads])]
  by_cases h33 : x = 33
  · subst h33
    simp only [fdhRem9F, fdhTabVar]
    norm_num
    rw [fdhRemAns_congr P n m m' 21 _ hc (h 21 (by simp [fdhRem9Reads])) fun z hz => h z (by
      simp [fdhRem9E33, Exp.occurs, Exp.occursList] at hz
      simp [fdhRem9Reads, hz])]
  have hx := h x (by simp [fdhRem9Reads, h14, h12, h31, h32, h33, h40, h41])
  simp [fdhRem9F, h1, h30, h21, h22, h40, h41, h14, h12, h31, h32, h33, hx]

/-- A write of `y` keeps the image arrays that do not read `y`. -/
theorem fdhRem9F_write_arr (m : Mem (fdhTabSig P n)) (ĩ : List ℕ) (y : Var)
    (v : Val (fdhTabSig P n)) (x : Var) (hx : y ∉ fdhRem9Reads x) :
    (fdhRem9F P n (m.write ĩ [(y, v)])).arr x = (fdhRem9F P n m).arr x :=
  fdhRem9F_arr_congr_reads P n _ _ x (by simp) fun z hz => by
    have hzy : z ≠ y := fun h => hx (h ▸ hz)
    simp [Mem.write, Function.update_of_ne hzy]

/-- The arrays a variable outside `fdhRem9Vars` is read by: itself only. -/
theorem fdhRem9Reads_of_not_mem (y x : Var) (hy : y ∉ fdhRem9Vars) (hyx : y ≠ x) :
    y ∉ fdhRem9Reads x := by
  simp only [fdhRem9Vars, fdhTabVar, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
  unfold fdhRem9Reads
  split_ifs <;> simp_all [fdhTabVar]

/-- **A write of a variable the memory map does not look at commutes with it.** -/
theorem fdhRem9F_write_other (m : Mem (fdhTabSig P n)) (ĩ : List ℕ) (y : Var)
    (v : Val (fdhTabSig P n)) (hy : y ∉ fdhRem9Vars) :
    fdhRem9F P n (m.write ĩ [(y, v)]) = (fdhRem9F P n m).write ĩ [(y, v)] := by
  refine Mem.ext_fields (funext fun x => funext fun w => ?_) (by simp [fdhRem9F]) (by simp [fdhRem9F])
  by_cases hyx : x = y
  · subst hyx
    have hpass : ∀ m' : Mem (fdhTabSig P n), (fdhRem9F P n m').arr x = m'.arr x := fun m' => by
      simp only [fdhRem9Vars, fdhTabVar, List.mem_cons, List.not_mem_nil, or_false,
        not_or] at hy
      funext w'
      simp [fdhRem9F, hy, fdhTabVar]
    rw [hpass]
    exact congrFun (Mem.write_arr_congr_at _ _ _ _ _ (hpass m).symm) w
  · rw [fdhRem9F_write_arr P n m ĩ y v x (fdhRem9Reads_of_not_mem y x hy (Ne.symm hyx)),
      Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using hyx)]

/-- Writes of variables the memory map does not look at commute with it. -/
theorem fdhRem9F_write_list (ĩ : List ℕ) :
    ∀ (bs : List (Var × Val (fdhTabSig P n))) (m : Mem (fdhTabSig P n)),
      (∀ b ∈ bs, b.1 ∉ fdhRem9Vars) →
      fdhRem9F P n (m.write ĩ bs) = (fdhRem9F P n m).write ĩ bs
  | [], _, _ => rfl
  | b :: bs, m, h => by
    have e : ∀ m' : Mem (fdhTabSig P n), m'.write ĩ (b :: bs) = (m'.write ĩ [b]).write ĩ bs :=
      fun _ => rfl
    rw [e, e, fdhRem9F_write_list ĩ bs _ fun b' hb' => h b' (by simp [hb']),
      fdhRem9F_write_other P n m ĩ b.1 b.2 (h b (by simp))]

/-- **A write of the constant of `14` or `12` of the eager form** is not seen by the memory map. -/
theorem fdhRem9F_write_unseen (m : Mem (fdhTabSig P n)) (ĩ : List ℕ) (y : Var)
    (v : Val (fdhTabSig P n)) (hy : y = 14 ∨ y = 12) :
    fdhRem9F P n (m.write ĩ [(y, v)]) = fdhRem9F P n m := by
  refine Mem.ext_fields (funext fun x => funext fun w => ?_) (by simp [fdhRem9F]) (by simp [fdhRem9F])
  refine congrFun (fdhRem9F_write_arr P n m ĩ y v x ?_) w
  unfold fdhRem9Reads
  rcases hy with rfl | rfl <;> split_ifs <;> simp_all [fdhTabVar] <;> exact fun h => by simp_all

/-- The answer of an index variable `y` at the index of the write of `y`. -/
theorem fdhRemAns_write_self (m : Mem (fdhTabSig P n)) (j : ℕ) (y : Var)
    (e : Exp (fdhTabSig P n)) (v : Val (fdhTabSig P n)) :
    fdhRemAns P n (m.write [j] [(y, v)]) y e [j] =
      some (e.eval ((m.write [j] [(y, v)]).env [(1, j)])) := by
  simp [fdhRemAns, Mem.write]

/-- The answer of an index variable `y` away from the index of the write of `y`, when the
expression reads `y` only at the index of the answer. -/
theorem fdhRemAns_write_other (m : Mem (fdhTabSig P n)) (j : ℕ) (y : Var)
    (e : Exp (fdhTabSig P n)) (v : Val (fdhTabSig P n)) (w : List ℕ) (hw : w ≠ [j])
    (he : ∀ j', j' ≠ j → e.eval ((m.write [j] [(y, v)]).env [(1, j')]) =
      e.eval (m.env [(1, j')])) :
    fdhRemAns P n (m.write [j] [(y, v)]) y e w = fdhRemAns P n m y e w := by
  rcases w with _ | ⟨j', _ | ⟨_, _⟩⟩
  · rfl
  · have hj : j' ≠ j := fun h => hw (by rw [h])
    simp only [fdhRemAns, he j' hj]
    simp [Mem.write, hj]
  · rfl

/-- The images and entries read off the table do not depend on the index arrays away from the
index of a write. -/
theorem fdhRem9E_eval_write (m : Mem (fdhTabSig P n)) (j j' : ℕ) (hj : j' ≠ j) (y : Var)
    (v : Val (fdhTabSig P n)) (e : Exp (fdhTabSig P n))
    (he : e = fdhRem9E14 P n ∨ e = fdhRem9E12 P n ∨ e = fdhRem9E31 P n ∨ e = fdhRem9E32 P n ∨
      e = fdhRem9E33 P n) (hy : y ≠ 1 ∧ y ≠ fdhTabVar) :
    e.eval ((m.write [j] [(y, v)]).env [(1, j')]) = e.eval (m.env [(1, j')]) := by
  obtain ⟨hy1, hy30⟩ := hy
  have hne : ∀ z, z ≠ y → (m.write [j] [(y, v)]).arr z = m.arr z := fun z hz => by
    simp [Mem.write, Function.update_of_ne hz]
  have h1 := hne 1 (Ne.symm hy1)
  have h30 := hne fdhTabVar (Ne.symm hy30)
  have hjj : ∀ z, (m.write [j] [(y, v)]).arr z [j'] = m.arr z [j'] := fun z => by
    by_cases hz : z = y
    · subst hz
      simp [Mem.write, Function.update_of_ne (show [j'] ≠ [j] by simpa using hj)]
    · rw [hne z hz]
  rcases he with rfl | rfl | rfl | rfl | rfl <;>
    simp [fdhRem9E14, fdhRem9E12, fdhRem9E31, fdhRem9E32, fdhRem9E33, Exp.eval,
      Exp.evalList, Mem.env, h1, h30, IdxEnv.get, hjj]

/-- **A write of the index of an answer** (`16` for `31`, `15` for `32`) is mapped to that write
and the write of the answer. -/
theorem fdhRem9F_write_idx (m : Mem (fdhTabSig P n)) (j : ℕ) (y z : Var)
    (e : Exp (fdhTabSig P n)) (v : Val (fdhTabSig P n))
    (hyz : (y = 16 ∧ z = 31 ∧ e = fdhRem9E31 P n) ∨ (y = 15 ∧ z = 32 ∧ e = fdhRem9E32 P n)) :
    fdhRem9F P n (m.write [j] [(y, v)]) =
      ((fdhRem9F P n m).write [j] [(y, v)]).write [j]
        [(z, e.eval ((m.write [j] [(y, v)]).env [(1, j)]))] := by
  have hpass : ∀ (m' : Mem (fdhTabSig P n)), (fdhRem9F P n m').arr y = m'.arr y := fun m' => by
    funext w
    rcases hyz with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> simp [fdhRem9F, fdhTabVar]
  have hzy : z ≠ y := by
    rcases hyz with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> decide
  refine Mem.ext_fields (funext fun x => funext fun w => ?_) (by simp [fdhRem9F])
    (by simp [fdhRem9F])
  by_cases hxz : x = z
  · subst hxz
    have hF : ∀ m' : Mem (fdhTabSig P n), (fdhRem9F P n m').arr x = fdhRemAns P n m' y e := by
      intro m'
      funext w'
      rcases hyz with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [fdhRem9F, fdhTabVar]
    rw [hF]
    by_cases hw : w = [j]
    · subst hw
      rw [fdhRemAns_write_self]
      simp [Mem.write]
    · rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inr hw),
        Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using hzy), hF,
        fdhRemAns_write_other P n m j y e v w hw fun j' hj' => fdhRem9E_eval_write P n m j j' hj' y v e
          (by rcases hyz with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp)
          (by rcases hyz with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> decide)]
  · rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using hxz)]
    by_cases hxy : x = y
    · subst hxy
      rw [hpass]
      exact congrFun (Mem.write_arr_congr_at _ _ _ _ _ (hpass m).symm) w
    · rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using hxy)]
      refine congrFun (fdhRem9F_write_arr P n m [j] y v x ?_) w
      unfold fdhRem9Reads
      rcases hyz with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> split_ifs <;> simp_all [fdhTabVar] <;>
        exact fun h => by simp_all

/-- **A write of a preimage of the hash oracle** (`22`) is mapped to the write of its image in
`14`. -/
theorem fdhRem9F_write_22 (m : Mem (fdhTabSig P n)) (j : ℕ) (v : Val (fdhTabSig P n)) :
    fdhRem9F P n (m.write [j] [(22, v)]) =
      (fdhRem9F P n m).write [j]
        [(14, (fdhRem9E14 P n).eval ((m.write [j] [(22, v)]).env [(1, j)]))] := by
  refine Mem.ext_fields (funext fun x => funext fun w => ?_) (by simp [fdhRem9F])
    (by simp [fdhRem9F])
  by_cases hx : x = 14
  · subst hx
    have hF : ∀ m' : Mem (fdhTabSig P n), (fdhRem9F P n m').arr 14 =
        fdhRemAns P n m' 22 (fdhRem9E14 P n) := fun m' => by
      funext w'
      simp [fdhRem9F, fdhTabVar]
    rw [hF]
    by_cases hw : w = [j]
    · subst hw
      rw [fdhRemAns_write_self]
      simp [Mem.write]
    · rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inr hw), hF,
        fdhRemAns_write_other P n m j 22 _ v w hw fun j' hj' => fdhRem9E_eval_write P n m j j' hj'
          22 v _ (by simp) (by decide)]
  · rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using hx)]
    by_cases h22 : x = 22
    · subst h22
      simp [fdhRem9F, fdhTabVar]
    · refine congrFun (fdhRem9F_write_arr P n m [j] 22 v x ?_) w
      unfold fdhRem9Reads
      split_ifs <;> simp_all [fdhTabVar]
      exact fun h => by simp_all

/-- **A write of a preimage of the signing oracle** (`21`) is mapped to the write of its image in
`12` and of the entry in `33`. -/
theorem fdhRem9F_write_21 (m : Mem (fdhTabSig P n)) (j : ℕ) (v : Val (fdhTabSig P n)) :
    fdhRem9F P n (m.write [j] [(21, v)]) =
      ((fdhRem9F P n m).write [j]
        [(12, (fdhRem9E12 P n).eval ((m.write [j] [(21, v)]).env [(1, j)]))]).write [j]
        [(33, (fdhRem9E33 P n).eval ((m.write [j] [(21, v)]).env [(1, j)]))] := by
  refine Mem.ext_fields (funext fun x => funext fun w => ?_) (by simp [fdhRem9F])
    (by simp [fdhRem9F])
  have hF : ∀ (z : Var) (e : Exp (fdhTabSig P n)), (z = 12 ∧ e = fdhRem9E12 P n) ∨
      (z = 33 ∧ e = fdhRem9E33 P n) → ∀ m' : Mem (fdhTabSig P n),
      (fdhRem9F P n m').arr z = fdhRemAns P n m' 21 e := fun z e hz m' => by
    funext w'
    rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [fdhRem9F, fdhTabVar]
  by_cases hx33 : x = 33
  · subst hx33
    rw [hF 33 _ (Or.inr ⟨rfl, rfl⟩)]
    by_cases hw : w = [j]
    · subst hw
      rw [fdhRemAns_write_self]
      simp [Mem.write]
    · rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inr hw),
        Mem.write_arr_eq_of_not_mem _ _ _ _ (by simp), hF 33 _ (Or.inr ⟨rfl, rfl⟩),
        fdhRemAns_write_other P n m j 21 _ v w hw fun j' hj' => fdhRem9E_eval_write P n m j j' hj'
          21 v _ (by simp) (by decide)]
  rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using hx33)]
  by_cases hx12 : x = 12
  · subst hx12
    rw [hF 12 _ (Or.inl ⟨rfl, rfl⟩)]
    by_cases hw : w = [j]
    · subst hw
      rw [fdhRemAns_write_self]
      simp [Mem.write]
    · rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inr hw), hF 12 _ (Or.inl ⟨rfl, rfl⟩),
        fdhRemAns_write_other P n m j 21 _ v w hw fun j' hj' => fdhRem9E_eval_write P n m j j' hj'
          21 v _ (by simp) (by decide)]
  rw [Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using hx12)]
  by_cases h21 : x = 21
  · subst h21
    simp [fdhRem9F, fdhTabVar]
  · refine congrFun (fdhRem9F_write_arr P n m [j] 21 v x ?_) w
    unfold fdhRem9Reads
    split_ifs <;> simp_all [fdhTabVar]
    exact fun h => by simp_all

end Map

section Sim

variable (n : ℕ)

/-- The renaming of the required arrays from the eager form of game 9 to the right plug: `22` to
`14`, `21` to `12`. -/
def fdhRem9σ (x : Var) : Var := if x = 22 then 14 else if x = 21 then 12 else x

/-- **The `find`s of the eager form of game 9 and of the right plug draw alike** at a memory and
its image, when the conditions read no variable the map changes, no index variable is required,
and the preimages `22`, `21` are defined at single indices only. -/
theorem fdhRem9_find (ρ : ParamVal) (m : Mem (fdhTabSig P n)) (q : FindQ (fdhTabSig P n))
    (ι : IdxEnv)
    (hX : ∀ br ∈ q, ∀ x,
      (br.2.1.any (fun d => Exp.occursList x d.2) || br.2.2.occurs x) = true →
        x ∉ fdhRem9Changed)
    (hreq : ∀ br ∈ q, ∀ d ∈ br.2.1, d.1 = 22 ∨ d.1 = 21 ∨ d.1 ∉ fdhRem9Changed)
    (hb : ∀ br ∈ q, ∀ d ∈ br.2.1, ∀ u ∈ br.1, u.1 ≠ d.1 ∧ u.1 ≠ fdhRem9σ d.1)
    (h22 : ∀ w, (m.arr 22 w).isSome → ∃ k, w = [k])
    (h21 : ∀ w, (m.arr 21 w).isSome → ∃ k, w = [k]) :
    (q.reqRen fdhRem9σ).dist ρ (fdhRem9F P n m) ι = q.dist ρ m ι := by
  have ha := fdhRem9F_agree P n m
  refine (FindQ.dist_reqRen (X := fun x => x ∉ fdhRem9Changed)
    ⟨fun x hx => (ha.1 x hx).symm, ha.2.1.symm, ha.2.2.symm⟩ fdhRem9σ ρ q ι hX ?_ hb).symm
  intro br hbr d hd w
  rcases hreq br hbr d hd with h | h | h
  · rw [h]
    simp only [fdhRem9σ, ↓reduceIte]
    rcases w with _ | ⟨k, _ | ⟨k2, l⟩⟩
    · cases h0 : m.arr 22 [] with
      | none => simp [fdhRem9F, fdhRemAns, fdhTabVar]
      | some _ => exact absurd (h22 [] (by simp [h0])) (by simp)
    · simp only [fdhRem9F, fdhRemAns, fdhTabVar]
      norm_num
      split <;> simp_all
    · cases h0 : m.arr 22 (k :: k2 :: l) with
      | none => simp [fdhRem9F, fdhRemAns, fdhTabVar]
      | some _ =>
        obtain ⟨x, hx⟩ := h22 (k :: k2 :: l) (by rw [h0]; rfl)
        simp at hx
  · rw [h]
    simp only [fdhRem9σ, show (21 : Var) ≠ 22 by decide, ↓reduceIte]
    rcases w with _ | ⟨k, _ | ⟨k2, l⟩⟩
    · cases h0 : m.arr 21 [] with
      | none => simp [fdhRem9F, fdhRemAns, fdhTabVar]
      | some _ => exact absurd (h21 [] (by simp [h0])) (by simp)
    · simp only [fdhRem9F, fdhRemAns, fdhTabVar]
      norm_num
      split <;> simp_all
    · cases h0 : m.arr 21 (k :: k2 :: l) with
      | none => simp [fdhRem9F, fdhRemAns, fdhTabVar]
      | some _ =>
        obtain ⟨x, hx⟩ := h21 (k :: k2 :: l) (by rw [h0]; rfl)
        simp at hx
  · have hσ : fdhRem9σ d.1 = d.1 := by
      simp only [fdhRem9Changed, fdhTabVar, List.mem_cons, List.not_mem_nil, or_false,
        not_or] at h
      simp [fdhRem9σ, h.2.2.2.2.1, h.2.2.2.1]
    rw [hσ, ha.1 d.1 h]

/-- `f` in the extended signature, on a public key and a preimage. -/
theorem fdhTab_interp_f (pk : P.pkey) (x : P.D) :
    (fdhTabSig P n).interp (fdhTabB .f) [⟨.inl .pkey, pk⟩, ⟨.inl .D, x⟩] =
      ⟨.inl .D, P.f pk x⟩ :=
  (fdhTabPrim P n).toCvSigTot_interp (.inl .f) (pk, x, ⟨⟩)

/-- The image of the entry at a slot under the public key of the seed, at a memory of the eager
form. -/
theorem fdhRem9_imgE_eval (m : Mem (fdhTabSig P n)) (s : P.seed) (t : Fin (n + 1) → P.D)
    (h1 : m.arr 1 [] = some ⟨.inl .seed, s⟩)
    (h30 : m.arr fdhTabVar [] = some ⟨Sum.inr FdhTabTy.tab, t⟩)
    (ι : IdxEnv) (e : Exp (fdhTabSig P n))
    (k : ℕ) (he : e.eval (m.env ι) = ⟨.inl .idx, k⟩) :
    (fdhRemImgE P n (.app (Sum.inr FdhTabFn.at) [.var fdhTabVar [], e])).eval (m.env ι) =
      ⟨.inl .D, P.f (P.pkgen s) (t (fdhTabSlot n k))⟩ := by
  simp only [Exp.eval, Exp.evalList, Mem.env, List.map_nil, h1, h30, Option.getD_some]
  erw [he, fdhTab_interp_at, fdhTab_interp_pkgen, fdhTab_interp_f]

/-- The image of the entry at a slot under the public key of the pair, at a memory of the right
plug. -/
theorem fdhRem9_imgR_eval (m : Mem (fdhTabSig P n)) (s : P.seed) (t : Fin (n + 1) → P.D)
    (h40 : m.arr 40 [] = some ⟨Sum.inr FdhTabTy.kp, (P.pkgen s, P.skgen s)⟩)
    (h41 : m.arr 41 [] = some ⟨Sum.inr FdhTabTy.tab, t⟩) (ι : IdxEnv) (e : Exp (fdhTabSig P n))
    (k : ℕ) (he : e.eval (m.env ι) = ⟨.inl .idx, k⟩) :
    (fdhRemImgR P n (fdhRemAtL P n e)).eval (m.env ι) =
      ⟨.inl .D, P.f (P.pkgen s) (t (fdhTabSlot n k))⟩ := by
  simp only [Exp.eval, Exp.evalList, Mem.env, List.map_nil, h40, h41, Option.getD_some]
  erw [he, fdhTab_interp_at, fdhTab_interp_pk, fdhTab_interp_f]

/-- The entry at a slot of the table `41` of the right plug. -/
theorem fdhRem9_atL_eval (m : Mem (fdhTabSig P n)) (t : Fin (n + 1) → P.D)
    (h41 : m.arr 41 [] = some ⟨Sum.inr FdhTabTy.tab, t⟩) (ι : IdxEnv) (e : Exp (fdhTabSig P n))
    (k : ℕ) (he : e.eval (m.env ι) = ⟨.inl .idx, k⟩) :
    (fdhRemAtL P n e).eval (m.env ι) = ⟨.inl .D, t (fdhTabSlot n k)⟩ := by
  simp only [Exp.eval, Exp.evalList, Mem.env, List.map_nil, h41, Option.getD_some]
  erw [he, fdhTab_interp_at]

/-- The entry at a slot of the table `30` of the eager form. -/
theorem fdhRem9_at_eval (m : Mem (fdhTabSig P n)) (t : Fin (n + 1) → P.D)
    (h30 : m.arr fdhTabVar [] = some ⟨Sum.inr FdhTabTy.tab, t⟩)
    (ι : IdxEnv) (e : Exp (fdhTabSig P n))
    (k : ℕ) (he : e.eval (m.env ι) = ⟨.inl .idx, k⟩) :
    (Exp.app (Sum.inr FdhTabFn.at) [.var fdhTabVar [], e]).eval (m.env ι) =
      ⟨.inl .D, t (fdhTabSlot n k)⟩ := by
  simp only [Exp.eval, Exp.evalList, Mem.env, List.map_nil, h30, Option.getD_some]
  erw [he, fdhTab_interp_at]

/-- The even slot of the replication index `1`. -/
theorem fdhRem9_even_idx (m : Mem (fdhTabSig P n)) (j : ℕ) :
    (fdhEven P (.idx 1 : Exp (fdhTabSig P n))).eval (m.env [(1, j)]) =
      ⟨.inl .idx, 2 * j⟩ := by
  simp [Exp.eval, Exp.evalList, Mem.env, IdxEnv.get]
  erw [fdhTab_interp_even]
  rfl

/-- The even slot of the replication index `0`. -/
theorem fdhRem9_even_idx0 (m : Mem (fdhTabSig P n)) (j : ℕ) :
    (fdhEven P (.idx 0 : Exp (fdhTabSig P n))).eval (m.env [(0, j)]) =
      ⟨.inl .idx, 2 * j⟩ := by
  simp [Exp.eval, Exp.evalList, Mem.env, IdxEnv.get]
  erw [fdhTab_interp_even]
  rfl

/-- The odd slot of the replication index `1`. -/
theorem fdhRem9_odd_idx (m : Mem (fdhTabSig P n)) (j : ℕ) :
    (fdhOdd P (.idx 1 : Exp (fdhTabSig P n))).eval (m.env [(1, j)]) =
      ⟨.inl .idx, 2 * j + 1⟩ := by
  simp [Exp.eval, Exp.evalList, Mem.env, IdxEnv.get]
  erw [fdhTab_interp_odd]
  rfl

/-- The even slot of an index read from `y` at the replication index `1`. -/
theorem fdhRem9_even_var (m : Mem (fdhTabSig P n)) (y : Var) (j k : ℕ)
    (h : m.arr y [j] = some ((fdhTabSig P n).idxVal k)) :
    (fdhEven P (.var y [.idx 1] : Exp (fdhTabSig P n))).eval (m.env [(1, j)]) =
      ⟨.inl .idx, 2 * k⟩ := by
  simp [Exp.eval, Exp.evalList, Mem.env, IdxEnv.get, h]
  erw [fdhTab_interp_even]
  rfl

/-- The odd slot of an index read from `y` at the replication index `1`. -/
theorem fdhRem9_odd_var (m : Mem (fdhTabSig P n)) (y : Var) (j k : ℕ)
    (h : m.arr y [j] = some ((fdhTabSig P n).idxVal k)) :
    (fdhOdd P (.var y [.idx 1] : Exp (fdhTabSig P n))).eval (m.env [(1, j)]) =
      ⟨.inl .idx, 2 * k + 1⟩ := by
  simp [Exp.eval, Exp.evalList, Mem.env, IdxEnv.get, h]
  erw [fdhTab_interp_odd]
  rfl

/-- The key pair of the memory map: that of the seed. -/
theorem fdhRem9F_arr_40 (m : Mem (fdhTabSig P n)) (s : P.seed) (hs : fdhRemSeed P n m = some s) :
    (fdhRem9F P n m).arr 40 [] = some ⟨Sum.inr FdhTabTy.kp, (P.pkgen s, P.skgen s)⟩ := by
  simp [fdhRem9F, hs, fdhTabVar]

/-- The table `41` of the memory map: the table `30`. -/
theorem fdhRem9F_arr_41 (m : Mem (fdhTabSig P n)) :
    (fdhRem9F P n m).arr 41 = m.arr fdhTabVar := by
  funext w
  simp [fdhRem9F, fdhTabVar]

/-- The images of the memory map in `14`. -/
theorem fdhRem9F_arr_14 (m : Mem (fdhTabSig P n)) :
    (fdhRem9F P n m).arr 14 = fdhRemAns P n m 22 (fdhRem9E14 P n) := by
  funext w
  simp [fdhRem9F, fdhTabVar]

/-- The images of the memory map in `12`. -/
theorem fdhRem9F_arr_12 (m : Mem (fdhTabSig P n)) :
    (fdhRem9F P n m).arr 12 = fdhRemAns P n m 21 (fdhRem9E12 P n) := by
  funext w
  simp [fdhRem9F, fdhTabVar]

/-- The preimages of an invariant memory are defined at single indices. -/
theorem fdhRem9_single (m : Mem (fdhTabSig P n)) (x : Var) (t : Fin (n + 1) → P.D) (c : ℕ)
    (h : ∀ ĩ v, m.arr x ĩ = some v →
      ∃ k, ĩ = [k] ∧ v = ⟨.inl .D, t (fdhTabSlot n (2 * k + c))⟩) (w : List ℕ)
    (hw : (m.arr x w).isSome) : ∃ k, w = [k] := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨k, hk, -⟩ := h w v hv
  exact ⟨k, hk⟩

/-- **The hash oracle**: after the write of its argument, the body of the hash oracle of the eager
form of game 9 and of the right plug simulate one another through `fdhRem9F`, at a memory holding
the table, the seed and preimages of `22` and `21` read off the table at their slots. -/
theorem fdhRem9_sim_OH (ρ : ParamVal) (m : Mem (fdhTabSig P n)) (i : ℕ)
    (t : Fin (n + 1) → P.D) (s : P.seed)
    (h30 : m.arr fdhTabVar [] = some ⟨Sum.inr FdhTabTy.tab, t⟩)
    (h1 : m.arr 1 [] = some ⟨.inl .seed, s⟩)
    (h22 : ∀ ĩ v, m.arr 22 ĩ = some v →
      ∃ k, ĩ = [k] ∧ v = ⟨.inl .D, t (fdhTabSlot n (2 * k + 0))⟩)
    (h21 : ∀ ĩ v, m.arr 21 ĩ = some v →
      ∃ k, ĩ = [k] ∧ v = ⟨.inl .D, t (fdhTabSlot n (2 * k + 1))⟩) :
    Sim ρ (fdhRem9F P n) id ((fdhRem9OHE P n).lower ρ [(0, i)])
      ((fdhRemOHR P n).lower ρ [(0, i)]) (m, []) (fdhRem9F P n m, []) := by
  have hs : fdhRemSeed P n m = some s := by simp [fdhRemSeed, h1]
  refine sim_find (Eq.trans ?_ (fdhRem9_find P n ρ m _ _ ?_ ?_ ?_
    (fdhRem9_single P n m 22 t 0 h22) (fdhRem9_single P n m 21 t 1 h21))) fun r hr => ?_
  · rfl
  · intro br hbr x hx
    simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl <;> simp [Exp.occursList, Exp.occurs] at hx <;>
      simp only [fdhRem9Changed, fdhTabVar, List.mem_cons, List.not_mem_nil, or_false] <;>
      intro hc <;> rcases hc with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      simp at hx
  · intro br hbr d hd
    simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl <;> simp at hd <;> rcases hd with rfl | rfl <;>
      simp [fdhRem9Changed, fdhTabVar]
  · intro br hbr d hd u hu
    simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl <;> simp at hd hu <;> rcases hd with rfl | rfl <;> subst hu <;>
      simp [fdhRem9σ]
  rcases r with _ | ⟨j, vs⟩
  · have hv22 : (Exp.evalList (m.env [(0, i)]) [fdhRemAt P n .OH]).headD (fdhTabSig P n).dfltVal =
        ⟨.inl .D, t (fdhTabSlot n (2 * i))⟩ := by
      erw [fdhRemAt_evalList P n m t h30 .OH (Or.inl rfl) i]
      rfl
    have hvR : (Exp.evalList ((fdhRem9F P n m).env [(0, i)])
        [fdhRemImgR P n (fdhRemAtL P n (fdhEven P (.idx 0)))]).headD (fdhTabSig P n).dfltVal =
        ⟨.inl .D, P.f (P.pkgen s) (t (fdhTabSlot n (2 * i)))⟩ := by
      simp only [Exp.evalList, List.headD_cons]
      exact fdhRem9_imgR_eval P n _ s t (fdhRem9F_arr_40 P n m s hs)
        ((congrFun (fdhRem9F_arr_41 P n m) []).trans h30) _ _ _ (fdhRem9_even_idx0 P n _ i)
    refine sim_readL (sim_writeL (sim_readL (sim_writeL (sim_readR ρ (sim_writeR ρ
      (sim_read ?_ (sim_pure _ ?_ rfl)))))))
    · rw [hvR, hv22]
      simp only [IdxEnv.vals, List.map_cons, List.map_nil]
      simp [Exp.evalList, Exp.eval, Mem.env, Mem.write, IdxEnv.get, h1]
      erw [fdhTab_interp_pkgen, fdhTab_interp_f]
    · rw [hvR, hv22]
      simp only [IdxEnv.vals, List.map_cons, List.map_nil]
      rw [fdhRem9F_write_unseen P n _ _ 14 _ (Or.inl rfl), fdhRem9F_write_22]
      congr 3
      exact fdhRem9_imgE_eval P n _ s t (by simp [Mem.write, h1])
        (by simp only [fdhTabVar] at h30 ⊢; simp [Mem.write, h30]) _ _ _ (fdhRem9_even_idx P n _ i)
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
      · have h14 : (fdhRem9F P n m).arr 14 [k] = some ⟨.inl .D,
            P.f (P.pkgen s) (t (fdhTabSlot n (2 * k)))⟩ := by
          rw [fdhRem9F_arr_14]
          simp only [fdhRemAns, hv, Option.isSome_some, ↓reduceIte, Option.some.injEq]
          exact fdhRem9_imgE_eval P n m s t h1 h30 _ _ _ (fdhRem9_even_idx P n m k)
        simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.vals, IdxEnv.get, Mem.write, findBind,
          Branches.vars, Branches.query, Function.update_apply, h1, hv, h14]
        erw [fdhTab_interp_pkgen, fdhTab_interp_f]
      · exact fdhRem9F_write_list P n _ _ _ (by
          simp [findBind, Branches.vars, Branches.query, fdhRem9Vars, fdhTabVar])
    · simp only [Branches.query, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hbr
      subst hbr
      obtain ⟨k, rfl⟩ : ∃ k, vs = [k] := by
        rcases vs with _ | ⟨k, _ | ⟨_, _⟩⟩ <;> simp at hlen
        exact ⟨k, rfl⟩
      simp [FindBr.holds, Mem.env, findBind, Exp.evalList, Exp.eval, Mem.write,
        Function.update_apply, IdxEnv.vals, IdxEnv.get] at hh
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hh.1.1
      obtain ⟨k', hk', rfl⟩ := h21 _ _ hv
      obtain rfl : k = k' := by simpa using hk'
      simp only [Branches.lowerAt, Body.lower]
      refine sim_read ?_ (sim_pure _ ?_ rfl)
      · have h12 : (fdhRem9F P n m).arr 12 [k] = some ⟨.inl .D,
            P.f (P.pkgen s) (t (fdhTabSlot n (2 * k + 1)))⟩ := by
          rw [fdhRem9F_arr_12]
          simp only [fdhRemAns, hv, Option.isSome_some, ↓reduceIte, Option.some.injEq]
          exact fdhRem9_imgE_eval P n m s t h1 h30 _ _ _ (fdhRem9_odd_idx P n m k)
        simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.vals, IdxEnv.get, Mem.write, findBind,
          Branches.vars, Branches.query, Function.update_apply, h1, hv, h12]
        erw [fdhTab_interp_pkgen, fdhTab_interp_f]
      · exact fdhRem9F_write_list P n _ _ _ (by
          simp [findBind, Branches.vars, Branches.query, fdhRem9Vars, fdhTabVar])
    · simp [Branches.query] at hbr

/-- **The signing oracle**: after the write of its argument, the body of the signing oracle of
the eager form of game 9 and of the right plug simulate one another through `fdhRem9F`, at a
memory holding the table, the seed and preimages of `22` and `21` read off the table. -/
theorem fdhRem9_sim_OS (ρ : ParamVal) (m : Mem (fdhTabSig P n)) (j : ℕ)
    (t : Fin (n + 1) → P.D) (s : P.seed)
    (h30 : m.arr fdhTabVar [] = some ⟨Sum.inr FdhTabTy.tab, t⟩)
    (h1 : m.arr 1 [] = some ⟨.inl .seed, s⟩)
    (h22 : ∀ ĩ v, m.arr 22 ĩ = some v →
      ∃ k, ĩ = [k] ∧ v = ⟨.inl .D, t (fdhTabSlot n (2 * k + 0))⟩)
    (h21 : ∀ ĩ v, m.arr 21 ĩ = some v →
      ∃ k, ĩ = [k] ∧ v = ⟨.inl .D, t (fdhTabSlot n (2 * k + 1))⟩) :
    Sim ρ (fdhRem9F P n) id ((fdhRem9OSE P n).lower ρ [(1, j)])
      ((fdhRemOSR P n).lower ρ [(1, j)]) (m, []) (fdhRem9F P n m, []) := by
  have hs : fdhRemSeed P n m = some s := by simp [fdhRemSeed, h1]
  have h30' : m.arr 30 [] = some ⟨Sum.inr FdhTabTy.tab, t⟩ := h30
  have h40 := fdhRem9F_arr_40 P n m s hs
  have h41 : (fdhRem9F P n m).arr 41 [] = some ⟨Sum.inr FdhTabTy.tab, t⟩ :=
    (congrFun (fdhRem9F_arr_41 P n m) []).trans h30
  refine sim_find (Eq.trans ?_ (fdhRem9_find P n ρ m _ _ ?_ ?_ ?_
    (fdhRem9_single P n m 22 t 0 h22) (fdhRem9_single P n m 21 t 1 h21))) fun r hr => ?_
  · rfl
  · intro br hbr x hx
    simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl <;> simp [Exp.occursList, Exp.occurs] at hx <;>
      simp only [fdhRem9Changed, fdhTabVar, List.mem_cons, List.not_mem_nil, or_false] <;>
      intro hc <;> rcases hc with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      simp at hx
  · intro br hbr d hd
    simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl <;> simp at hd <;> rcases hd with rfl | rfl <;>
      simp [fdhRem9Changed, fdhTabVar]
  · intro br hbr d hd u hu
    simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl <;> simp at hd hu <;> rcases hd with rfl | rfl <;> subst hu <;>
      simp [fdhRem9σ]
  rcases r with _ | ⟨i, vs⟩
  · have hv21 : (Exp.evalList (m.env [(1, j)]) [fdhRemAt P n .OS]).headD (fdhTabSig P n).dfltVal =
        ⟨.inl .D, t (fdhTabSlot n (2 * j + 1))⟩ := by
      erw [fdhRemAt_evalList P n m t h30 .OS (Or.inr rfl) j]
      rfl
    have hv12 : (Exp.evalList ((fdhRem9F P n m).env [(1, j)])
        [fdhRemImgR P n (fdhRemAtL P n (fdhOdd P (.idx 1)))]).headD (fdhTabSig P n).dfltVal =
        ⟨.inl .D, P.f (P.pkgen s) (t (fdhTabSlot n (2 * j + 1)))⟩ := by
      simp only [Exp.evalList, List.headD_cons]
      exact fdhRem9_imgR_eval P n _ s t h40 h41 _ _ _ (fdhRem9_odd_idx P n _ j)
    have hv33 : ∀ v, (Exp.evalList (((fdhRem9F P n m).write [j] [(12, v)]).env [(1, j)])
        [fdhRemAtL P n (fdhOdd P (.idx 1))]).headD (fdhTabSig P n).dfltVal =
        ⟨.inl .D, t (fdhTabSlot n (2 * j + 1))⟩ := fun v => by
      simp only [Exp.evalList, List.headD_cons]
      exact fdhRem9_atL_eval P n _ t (by simp [Mem.write, h41]) _ _ _ (fdhRem9_odd_idx P n _ j)
    refine sim_readL (sim_writeL (sim_readL (sim_writeL (sim_readR ρ (sim_writeR ρ
      (sim_readR ρ (sim_writeR ρ (sim_read ?_ (sim_pure _ ?_ rfl)))))))))
    · dsimp only
      simp only [IdxEnv.vals, List.map_cons, List.map_nil]
      rw [hv12, hv33, hv21]
      simp [Exp.evalList, Exp.eval, Mem.env, Mem.write, IdxEnv.get]
    · dsimp only
      simp only [IdxEnv.vals, List.map_cons, List.map_nil]
      rw [hv12, hv33, hv21]
      rw [fdhRem9F_write_unseen P n _ _ 12 _ (Or.inr rfl), fdhRem9F_write_21]
      have hm1 : (m.write [j] [(21, ⟨.inl .D, t (fdhTabSlot n (2 * j + 1))⟩)]).arr 1 [] =
          some ⟨.inl .seed, s⟩ := by simp [Mem.write, h1]
      have hm30 : (m.write [j] [(21, ⟨.inl .D, t (fdhTabSlot n (2 * j + 1))⟩)]).arr
          fdhTabVar [] = some ⟨Sum.inr FdhTabTy.tab, t⟩ := by
          simp only [fdhTabVar]; simp [Mem.write, h30']
      rw [show (fdhRem9E12 P n).eval _ = _ from
          fdhRem9_imgE_eval P n _ s t hm1 hm30 _ _ _ (fdhRem9_odd_idx P n _ j),
        show (fdhRem9E33 P n).eval _ = _ from
          fdhRem9_at_eval P n _ t hm30 _ _ _ (fdhRem9_odd_idx P n _ j)]
      rfl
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
      simp only [findBind, Branches.vars, Branches.query, List.getElem?_cons_zero,
        Option.map_some, Option.getD_some, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
        List.map_nil, IdxEnv.vals, Branches.lowerAt, Body.lower]
      have h16 : ∀ m' : Mem (fdhTabSig P n), (m'.write [j] [(16, (fdhTabSig P n).idxVal k)]).arr
          16 [j] = some ((fdhTabSig P n).idxVal k) := fun m' => by simp [Mem.write]
      have hV : (Exp.evalList (((fdhRem9F P n m).write [j]
          [(16, (fdhTabSig P n).idxVal k)]).env [(1, j)])
          [fdhRemAtL P n (fdhEven P (.var 16 [.idx 1]))]).headD (fdhTabSig P n).dfltVal =
          ⟨.inl .D, t (fdhTabSlot n (2 * k))⟩ := by
        simp only [Exp.evalList, List.headD_cons]
        exact fdhRem9_atL_eval P n _ t (by simp [Mem.write, h41]) _ _ _
          (fdhRem9_even_var P n _ 16 j k (h16 _))
      have hE : (fdhRem9E31 P n).eval ((m.write [j] [(16, (fdhTabSig P n).idxVal k)]).env
          [(1, j)]) = ⟨.inl .D, t (fdhTabSlot n (2 * k))⟩ :=
        fdhRem9_at_eval P n _ t (by simp only [fdhTabVar]; simp [Mem.write, h30']) _ _ _
          (fdhRem9_even_var P n _ 16 j k (h16 _))
      refine sim_readR ρ (sim_writeR ρ (sim_read ?_ (sim_pure _ ?_ rfl)))
      · rw [hV]
        simp [Exp.evalList, Exp.eval, Mem.env, Mem.write, IdxEnv.get, hv, Function.update_apply]
      · rw [hV, fdhRem9F_write_idx P n m j 16 31 (fdhRem9E31 P n) _ (Or.inl ⟨rfl, rfl, rfl⟩), hE]
        rfl
    · simp only [Branches.query, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hbr
      subst hbr
      obtain ⟨k, rfl⟩ : ∃ k, vs = [k] := by
        rcases vs with _ | ⟨k, _ | ⟨_, _⟩⟩ <;> simp at hlen
        exact ⟨k, rfl⟩
      simp [FindBr.holds, Mem.env, findBind, Exp.evalList, Exp.eval, Mem.write,
        Function.update_apply, IdxEnv.vals, IdxEnv.get] at hh
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hh.1.1
      obtain ⟨k', hk', rfl⟩ := h21 _ _ hv
      obtain rfl : k = k' := by simpa using hk'
      simp only [findBind, Branches.vars, Branches.query, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.zip_cons_cons,
        List.zip_nil_right, List.map_cons, List.map_nil, IdxEnv.vals, Branches.lowerAt,
        Body.lower]
      have h15 : ∀ m' : Mem (fdhTabSig P n), (m'.write [j] [(15, (fdhTabSig P n).idxVal k)]).arr
          15 [j] = some ((fdhTabSig P n).idxVal k) := fun m' => by simp [Mem.write]
      have hV : (Exp.evalList (((fdhRem9F P n m).write [j]
          [(15, (fdhTabSig P n).idxVal k)]).env [(1, j)])
          [fdhRemAtL P n (fdhOdd P (.var 15 [.idx 1]))]).headD (fdhTabSig P n).dfltVal =
          ⟨.inl .D, t (fdhTabSlot n (2 * k + 1))⟩ := by
        simp only [Exp.evalList, List.headD_cons]
        exact fdhRem9_atL_eval P n _ t (by simp [Mem.write, h41]) _ _ _
          (fdhRem9_odd_var P n _ 15 j k (h15 _))
      have hE : (fdhRem9E32 P n).eval ((m.write [j] [(15, (fdhTabSig P n).idxVal k)]).env
          [(1, j)]) = ⟨.inl .D, t (fdhTabSlot n (2 * k + 1))⟩ :=
        fdhRem9_at_eval P n _ t (by simp only [fdhTabVar]; simp [Mem.write, h30']) _ _ _
          (fdhRem9_odd_var P n _ 15 j k (h15 _))
      refine sim_readR ρ (sim_writeR ρ (sim_read ?_ (sim_pure _ ?_ rfl)))
      · rw [hV]
        simp [Exp.evalList, Exp.eval, Mem.env, Mem.write, IdxEnv.get, hv, Function.update_apply]
      · rw [hV, fdhRem9F_write_idx P n m j 15 32 (fdhRem9E32 P n) _ (Or.inr ⟨rfl, rfl, rfl⟩), hE]
        rfl
    · simp [Branches.query] at hbr

/-- Reads of terms that mention no variable the memory map changes agree at a memory and its
image. -/
theorem fdhRem9F_evalList (m : Mem (fdhTabSig P n)) (ι : IdxEnv) (es : List (Exp (fdhTabSig P n)))
    (h : ∀ x, Exp.occursList x es = true → x ∉ fdhRem9Changed) :
    Exp.evalList ((fdhRem9F P n m).env ι) es = Exp.evalList (m.env ι) es :=
  Exp.evalList_congr (e := (fdhRem9F P n m).env ι) (e' := m.env ι) rfl rfl es
    fun x hx => Mem.env_congr ι ((fdhRem9F_agree P n m).1 x (h x hx))

/-- The tail of the test oracle simulates itself through `fdhRem9F`. -/
theorem fdhRem9_sim_OTTail (ρ : ParamVal) (m : Mem (fdhTabSig P n))
    (ev : List ((fdhTabSig P n).EvName × List (Val (fdhTabSig P n)))) :
    Sim ρ (fdhRem9F P n) id ((fdhRemOTTail P n).lower ρ []) ((fdhRemOTTail P n).lower ρ [])
      (m, ev) (fdhRem9F P n m, ev) := by
  refine sim_find ?_ fun r hr => ?_
  · refine FindQ.dist_congr (X := fun x => x ∉ fdhRem9Changed) (fdhRem9F_agree P n m) ρ _ _ ?_
    intro br hbr x hx
    simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
    subst hbr
    simp [Exp.occursList, Exp.occurs] at hx
    simp only [fdhRem9Changed, fdhTabVar, List.mem_cons, List.not_mem_nil, or_false]
    intro hc; rcases hc with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp at hx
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
      exact sim_pure _ (fdhRem9F_write_list P n _ _ _ (by
        simp [findBind, Branches.vars, Branches.query, fdhRem9Vars, fdhTabVar])) rfl
    · simp [Branches.query] at hbr

/-- **The test oracle**: after the write of its arguments, the body of the test oracle of the eager
form of game 9 and of the right plug simulate one another through `fdhRem9F`, at a memory holding
the table, the seed and preimages of `22` and `21` read off the table. -/
theorem fdhRem9_sim_OT (ρ : ParamVal) (m : Mem (fdhTabSig P n))
    (t : Fin (n + 1) → P.D) (s : P.seed)
    (h30 : m.arr fdhTabVar [] = some ⟨Sum.inr FdhTabTy.tab, t⟩)
    (h1 : m.arr 1 [] = some ⟨.inl .seed, s⟩)
    (h22 : ∀ ĩ v, m.arr 22 ĩ = some v →
      ∃ k, ĩ = [k] ∧ v = ⟨.inl .D, t (fdhTabSlot n (2 * k + 0))⟩)
    (h21 : ∀ ĩ v, m.arr 21 ĩ = some v →
      ∃ k, ĩ = [k] ∧ v = ⟨.inl .D, t (fdhTabSlot n (2 * k + 1))⟩) :
    Sim ρ (fdhRem9F P n) id ((fdhRem9OTE P n).lower ρ [])
      ((fdhRemOTE P n).lower ρ []) (m, []) (fdhRem9F P n m, []) := by
  refine sim_find (Eq.trans ?_ (fdhRem9_find P n ρ m _ _ ?_ ?_ ?_
    (fdhRem9_single P n m 22 t 0 h22) (fdhRem9_single P n m 21 t 1 h21))) fun r hr => ?_
  · rfl
  · intro br hbr x hx
    simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
    subst hbr
    simp [Exp.occursList, Exp.occurs] at hx
    simp only [fdhRem9Changed, fdhTabVar, List.mem_cons, List.not_mem_nil, or_false]
    intro hc; rcases hc with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp at hx
  · intro br hbr d hd
    simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
    subst hbr
    simp at hd
    rcases hd with rfl | rfl <;> simp [fdhRem9Changed, fdhTabVar]
  · intro br hbr d hd u hu
    simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
    subst hbr
    simp at hd hu
    rcases hd with rfl | rfl <;> subst hu <;> simp [fdhRem9σ]
  rcases r with _ | ⟨i, vs⟩
  · exact sim_pure _ rfl rfl
  · obtain ⟨br, hbr, hh⟩ := FindQ.holds_of_mem_support (ρ := ρ) _ _ _ _ hr
    obtain ⟨br', hbr', hlen⟩ := FindQ.length_of_mem_support (ρ := ρ) _ _ _ _ hr
    rw [hbr] at hbr'
    cases hbr'
    rcases i with _ | i
    · simp only [Branches.query, List.getElem?_cons_zero, Option.some.injEq] at hbr
      subst hbr
      obtain ⟨k, rfl⟩ : ∃ k, vs = [k] := by
        rcases vs with _ | ⟨k, _ | ⟨_, _⟩⟩ <;> simp at hlen
        exact ⟨k, rfl⟩
      simp [FindBr.holds, Mem.env, findBind, Exp.evalList, Exp.eval, Mem.write,
        Function.update_apply, IdxEnv.vals] at hh
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hh.1.1
      obtain ⟨k', hk', rfl⟩ := h22 _ _ hv
      obtain rfl : k = k' := by simpa using hk'
      refine sim_write ?_
      rw [← fdhRem9F_write_list P n _ _ _ (by
        simp [findBind, Branches.vars, Branches.query, fdhRem9Vars, fdhTabVar])]
      simp only [Branches.lowerAt, Body.lower]
      refine sim_read (fdhRem9F_evalList P n _ _ _ (by
        intro x hx; simp [Exp.occursList, Exp.occurs] at hx
        simp only [fdhRem9Changed, fdhTabVar, List.mem_cons, List.not_mem_nil, or_false]
        intro hc; rcases hc with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
          simp at hx)) ?_
      refine sim_write ?_
      rw [← fdhRem9F_write_list P n _ _ _ (by simp [fdhRem9Vars, fdhTabVar])]
      refine sim_read ?_ ?_
      · have key : ∀ M : Mem (fdhTabSig P n), M.arr 20 [] = some ((fdhTabSig P n).idxVal k) →
            M.arr 22 [k] = some ⟨.inl .D, t (fdhTabSlot n (2 * k + 0))⟩ →
            M.arr 1 [] = some ⟨.inl .seed, s⟩ →
            M.arr fdhTabVar [] = some ⟨Sum.inr FdhTabTy.tab, t⟩ →
            Exp.evalList ((fdhRem9F P n M).env [])
              [Exp.app (fdhTabB FdhCvFn.eq_D) [Exp.var 18 [], Exp.var 14 [Exp.var 20 []]]] =
            Exp.evalList (M.env [])
              [Exp.app (fdhTabB FdhCvFn.eq_D) [Exp.var 18 [], fdhRemImgE P n
                (Exp.var 22 [Exp.var 20 []])]] := fun M h20 h22k h1M h30M => by
          have h18 := (fdhRem9F_agree P n M).1 18 (by simp [fdhRem9Changed, fdhTabVar])
          have h20' := (fdhRem9F_agree P n M).1 20 (by simp [fdhRem9Changed, fdhTabVar])
          have h14k : (fdhRem9F P n M).arr 14 [k] = some ⟨.inl .D,
              P.f (P.pkgen s) (t (fdhTabSlot n (2 * k)))⟩ := by
            rw [fdhRem9F_arr_14]
            simp only [fdhRemAns, h22k, Option.isSome_some, ↓reduceIte, Option.some.injEq]
            exact fdhRem9_imgE_eval P n M s t h1M h30M _ _ _ (fdhRem9_even_idx P n M k)
          simp [Exp.evalList, Exp.eval, Mem.env, h18, h20', h20, h14k, h22k, h1M]
          erw [fdhTab_interp_pkgen, fdhTab_interp_f]
        refine key _ (by simp [Mem.write, findBind, Branches.vars, Branches.query, IdxEnv.vals])
          (by simp [Mem.write, findBind, Branches.vars, Branches.query]; exact hv)
          (by simp [Mem.write, findBind, Branches.vars, Branches.query, h1])
          (by simp only [fdhTabVar] at h30 ⊢
              simp [Mem.write, findBind, Branches.vars, Branches.query, h30])
      · split
        · exact fdhRem9_sim_OTTail P n ρ _ []
        · exact sim_pure _ rfl rfl
    · simp [Branches.query] at hbr

/-- The memory map is undefined off the empty index at a memory undefined there. -/
theorem fdhRem9F_arr_of_ne_nil (m : Mem (fdhTabSig P n))
    (hm : ∀ (y : Var) (v : List ℕ), v ≠ [] → m.arr y v = none) (x : Var) (w : List ℕ)
    (hw : w ≠ []) : (fdhRem9F P n m).arr x w = none := by
  have hA : ∀ y e, fdhRemAns P n m y e w = none := fun y e => by
    rcases w with _ | ⟨j, _ | _⟩
    · exact absurd rfl hw
    · simp [fdhRemAns, hm y [j] (List.cons_ne_nil _ _)]
    · rfl
  simp only [fdhRem9F, hA, hm x w hw, hm fdhTabVar w hw, hw, ↓reduceIte]
  split_ifs <;> rfl

/-- **The first activation**: the call of the initial oracle of the eager form of game 9 of game 9, which
draws the table and the seed, and the call of the initial oracle of the right plug, which draws the key pair
and the table, simulate one another through `fdhRem9F`. -/
theorem fdhRem9_sim_Ogen (qH qS : ℕ) (ρ : ParamVal) (vs : List (Val (fdhTabSig P n))) :
    Sim ρ (fdhRem9F P n) id
      ((fdhCvG₉ER P n qH qS).callProg ρ false [] [] vs (fdhRemOgenE P n))
      ((((fdhCvG₉ER P n qH qS).mapBody (fdhRem9LT P n)).withInit
        [(40, Sum.inr FdhTabTy.kp), (41, Sum.inr FdhTabTy.tab)]).callProg ρ false [] []
          vs (fdhRemOgenL P n))
      ((fdhCvG₉ER P n qH qS).initMem, []) ((fdhCvG₉ER P n qH qS).initMem, []) := by
  set M := (fdhCvG₉ER P n qH qS).initMem with hM
  have hL : runL ρ ((fdhCvG₉ER P n qH qS).callProg ρ false [] [] vs (fdhRemOgenE P n)) (M, []) =
      ((fdhTabSig P n).dist (Sum.inr FdhTabTy.tab)).bind fun t =>
        ((fdhTabSig P n).dist (.inl .seed)).bind fun sd =>
          PMF.pure (((.ret (Exp.evalList (((((M.write []
            [(fdhTabVar, ⟨Sum.inr FdhTabTy.tab, t⟩)]).write
            [] []).write [] [(1, ⟨.inl .seed, sd⟩)]).write []
            [(8, (Exp.evalList ((((M.write [] [(fdhTabVar, ⟨Sum.inr FdhTabTy.tab, t⟩)]).write
            [] []).write [] [(1, ⟨.inl .seed, sd⟩)]).env [])
            [.app (fdhTabB .pkgen) [.var 1 []]]).headD (fdhTabSig P n).dfltVal)]).env [])
            [.var 8 []]), some 1),
            ((((M.write [] [(fdhTabVar, ⟨Sum.inr FdhTabTy.tab, t⟩)]).write
            [] []).write [] [(1, ⟨.inl .seed, sd⟩)]).write []
            [(8, (Exp.evalList ((((M.write [] [(fdhTabVar, ⟨Sum.inr FdhTabTy.tab, t⟩)]).write
            [] []).write [] [(1, ⟨.inl .seed, sd⟩)]).env [])
            [.app (fdhTabB .pkgen) [.var 1 []]]).headD (fdhTabSig P n).dfltVal)], [])), ()) := rfl
  have hR : runL ρ ((((fdhCvG₉ER P n qH qS).mapBody (fdhRem9LT P n)).withInit
        [(40, Sum.inr FdhTabTy.kp), (41, Sum.inr FdhTabTy.tab)]).callProg ρ false [] []
          vs (fdhRemOgenL P n))
      (M, []) =
      ((fdhTabSig P n).dist (Sum.inr FdhTabTy.kp)).bind fun k =>
        ((fdhTabSig P n).dist (Sum.inr FdhTabTy.tab)).bind fun t =>
          PMF.pure (((.ret (Exp.evalList (((((M.write [] [(40, ⟨Sum.inr FdhTabTy.kp, k⟩)]).write []
            [(41, ⟨Sum.inr FdhTabTy.tab, t⟩)]).write [] []).write []
            [(8, (Exp.evalList ((((M.write [] [(40, ⟨Sum.inr FdhTabTy.kp, k⟩)]).write []
            [(41, ⟨Sum.inr FdhTabTy.tab, t⟩)]).write [] []).env [])
            [.app (Sum.inr FdhTabFn.pk) [.var 40 []]]).headD (fdhTabSig P n).dfltVal)]).env [])
            [.var 8 []]), some 1),
            ((((M.write [] [(40, ⟨Sum.inr FdhTabTy.kp, k⟩)]).write []
            [(41, ⟨Sum.inr FdhTabTy.tab, t⟩)]).write [] []).write []
            [(8, (Exp.evalList ((((M.write [] [(40, ⟨Sum.inr FdhTabTy.kp, k⟩)]).write []
            [(41, ⟨Sum.inr FdhTabTy.tab, t⟩)]).write [] []).env [])
            [.app (Sum.inr FdhTabFn.pk) [.var 40 []]]).headD
              (fdhTabSig P n).dfltVal)], [])), ()) := rfl
  have hkp : (fdhTabSig P n).dist (Sum.inr FdhTabTy.kp) =
      ((fdhTabSig P n).dist (.inl .seed)).map fun sd =>
        (show (fdhTabSig P n).Car (Sum.inr FdhTabTy.kp) from (P.pkgen sd, P.skgen sd)) := rfl
  unfold Sim
  erw [hL, hR]
  rw [hkp]
  simp only [PMF.map_bind, PMF.pure_map]
  rw [PMF.bind_comm]
  erw [PMF.bind_map]
  refine congrArg _ (funext fun sd => congrArg _ (funext fun t => ?_))
  congr 1
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)
  · simp [Exp.evalList, Exp.eval, Mem.env, Mem.write]
    erw [fdhTab_interp_pkgen]
  · clear hL hR hkp
    clear_value M
    subst hM
    dsimp only
    have hpk : (Exp.evalList (((((fdhCvG₉ER P n qH qS).initMem.write []
        [(fdhTabVar, ⟨Sum.inr FdhTabTy.tab, t⟩)]).write [] []).write []
        [(1, ⟨.inl .seed, sd⟩)]).env []) [.app (fdhTabB .pkgen) [.var 1 []]]).headD
          (fdhTabSig P n).dfltVal = ⟨.inl .pkey, P.pkgen sd⟩ := by
      simp [Exp.evalList, Exp.eval, Mem.env, Mem.write]
      erw [fdhTab_interp_pkgen]
    have hpk' : ∀ F0 : Mem (fdhTabSig P n), (Exp.evalList ((((F0.write []
        [(40, ⟨Sum.inr FdhTabTy.kp, (P.pkgen sd, P.skgen sd)⟩)]).write []
          [(41, ⟨Sum.inr FdhTabTy.tab, t⟩)]).write
        [] []).env []) [.app (Sum.inr FdhTabFn.pk) [.var 40 []]]).headD (fdhTabSig P n).dfltVal =
        ⟨.inl .pkey, P.pkgen sd⟩ := fun F0 => by
      simp [Exp.evalList, Exp.eval, Mem.env, Mem.write]
      erw [fdhTab_interp_pk]
    rw [hpk, hpk', id, fdhRem9F_write_list P n _ _ _ (by simp [fdhRem9Vars, fdhTabVar])]
    congr 1
    refine Mem.ext_fields (funext fun x => funext fun w => ?_) rfl rfl
    by_cases hw : w = []
    · subst hw
      by_cases h40 : x = 40
      · subst h40
        simp [fdhRem9F, fdhRemSeed, Mem.write, fdhTabVar]
        exact ⟨sd, rfl, rfl⟩
      by_cases h41 : x = 41
      · subst h41
        simp [fdhRem9F, Mem.write, fdhTabVar]
      simp only [fdhRem9F]
      split_ifs <;> simp_all [Mem.write, Pkg.initMem, fdhRemAns, fdhTabVar]
    · have hne : ∀ (y : Var) (v : List ℕ), v ≠ [] →
          ∀ (bs : List (Var × Val (fdhTabSig P n))) (m : Mem (fdhTabSig P n)),
            (m.write [] bs).arr y v = m.arr y v := fun y v hv => Mem.write_arr_of_ne y [] v hv
      rw [fdhRem9F_arr_of_ne_nil P n _ (fun y v hv => by simp only [hne y v hv]; rfl) x w hw]
      simp only [hne x w hw]
      rfl

/-- The memory map keeps the initial memory of the eager form of game 9. -/
theorem fdhRem9F_initMem (qH qS : ℕ) :
    fdhRem9F P n (fdhCvG₉ER P n qH qS).initMem = (fdhCvG₉ER P n qH qS).initMem := by
  have h0 : ∀ x w, (fdhCvG₉ER P n qH qS).initMem.arr x w = none := fun _ _ => rfl
  have hA : ∀ y e w, fdhRemAns P n (fdhCvG₉ER P n qH qS).initMem y e w = none := fun y e w => by
    rcases w with _ | ⟨j, _ | _⟩ <;> simp [fdhRemAns, h0]
  refine Mem.ext_fields (funext fun x => funext fun w => ?_) rfl rfl
  simp only [fdhRem9F, fdhRemSeed, hA, h0]
  split_ifs <;> rfl

/-- The guards of the eager form of game 9 are empty. -/
theorem fdhCvG₉ER_guards (qH qS : ℕ) :
    (fdhCvG₉ER P n qH qS).allDecl (fun _ _ g => g.isEmpty) = true := by
  rfl

/-- The guards of the right plug at a mapped memory hold as those of the eager form of game 9: both are
empty. -/
theorem fdhRem9_guardOk (qH qS : ℕ) (ρ : ParamVal) (m m' : Mem (fdhTabSig P n)) (av : AvailMap)
    (o : (fdhCvIface P qH qS).Orc) (ĩ : List ℕ) :
    (((fdhCvG₉ER P n qH qS).mapBody (fdhRem9LT P n)).withInit
        [(40, Sum.inr FdhTabTy.kp), (41, Sum.inr FdhTabTy.tab)]).guardOk ρ m av o ĩ =
      (fdhCvG₉ER P n qH qS).guardOk ρ m' av o ĩ := by
  unfold Pkg.guardOk
  rw [Pkg.guard?_withInit, Pkg.guard?_mapBody]
  cases h : (fdhCvG₉ER P n qH qS).guard? ρ av o ĩ with
  | none => rfl
  | some r =>
    obtain ⟨ι, g⟩ := r
    obtain ⟨_, _, hgd⟩ := Pkg.allDecl_guard? ρ _ _ (fdhCvG₉ER_guards P n qH qS) h
    simp only [List.isEmpty_iff] at hgd
    subst hgd
    rfl

/-- **The instances of the eager form of game 9**, under the availability discipline: `OH` at `[(0, i)]`
with the argument `2`, `OS` at `[(1, i)]` with the argument `3`, `OT` and `Ogen` at `[]`. -/
theorem fdhCvG₉ER_inst (qH qS : ℕ) (ρ : ParamVal) {av : AvailMap} (hav : AvailMap.Wf av)
    (o : FdhCvOrc) (ĩ : List ℕ) {r : IdxEnv × List (Var × (fdhTabSig P n).Ty) ×
      Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n))}
    (h : (fdhCvG₉ER P n qH qS).inst? ρ av o ĩ = some r) :
    (o = .OH → ∀ i, ĩ = [i] → r = ([(0, i)], [(2, .inl .bitstring)], fdhRem9OHE P n)) ∧
    (o = .OS → ∀ i, ĩ = [i] → r = ([(1, i)], [(3, .inl .bitstring)], fdhRem9OSE P n)) ∧
    (o = .OT → ĩ = [] →
      r = ([], [(5, .inl .bitstring), (6, .inl .D)], fdhRem9OTE P n)) ∧
    (o = .Ogen → ĩ = [] → r = ([], [], fdhRemOgenE P n)) := by
  rw [fdhCvG₉ER_eq] at h
  obtain ⟨sp, pre, ι, Q, ι₂, hι, hQ, hQi, h1, h2⟩ := Pkg.inst?_ext ρ _ _ _ h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl i rfl
    rcases sp with _ | n'
    · simp [Pkg.oset?] at hQ
      subst hQ
      simp [OSet.inst?] at hQi
    · have hn : n' = 1 := by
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
  · rintro rfl i rfl
    rcases sp with _ | n'
    · simp [Pkg.oset?] at hQ
      subst hQ
      simp [OSet.inst?] at hQi
    · have hn : n' = 1 := by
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
  · rintro rfl rfl
    have hpre : pre = [] := by
      rcases pre with _ | ⟨_, _⟩
      · rfl
      · simp at h2
    subst hpre
    have hι0 : ι = [] := by
      have := hav _ _ _ hι
      simpa [IdxEnv.vals] using this
    subst hι0
    rcases sp with _ | n'
    · simp [Pkg.oset?] at hQ
      subst hQ
      simp [OSet.inst?] at hQi
    · have hn : n' = 1 := by
        by_contra hn
        simp [Pkg.oset?] at hQ
        exact hn hQ.1.symm
      subst hn
      simp [Pkg.oset?] at hQ
      subst hQ
      simp [OSet.inst?] at hQi
      obtain ⟨_, _, rfl⟩ := hQi
      rfl
  · rintro rfl rfl
    have hpre : pre = [] := by
      rcases pre with _ | ⟨_, _⟩
      · rfl
      · simp at h2
    subst hpre
    have hι0 : ι = [] := by
      have := hav _ _ _ hι
      simpa [IdxEnv.vals] using this
    subst hι0
    rcases sp with _ | n'
    · simp [Pkg.oset?] at hQ
      subst hQ
      simp [OSet.inst?] at hQi
      obtain ⟨_, _, rfl⟩ := hQi
      rfl
    · have hn : n' = 1 := by
        by_contra hn
        simp [Pkg.oset?] at hQ
        exact hn hQ.1.symm
      subst hn
      simp [Pkg.oset?] at hQ
      subst hQ
      simp [OSet.inst?] at hQi

/-- Before the first activation of the eager form of game 9 only the initial oracle has an instance. -/
theorem fdhCvG₉ER_inst_init (qH qS : ℕ) (ρ : ParamVal) (o : FdhCvOrc) (ĩ : List ℕ)
    (ho : o ≠ FdhCvOrc.Ogen) :
    (fdhCvG₉ER P n qH qS).inst? ρ (fdhCvG₉ER P n qH qS).initSt.avail o ĩ = none := by
  cases h : (fdhCvG₉ER P n qH qS).inst? ρ (fdhCvG₉ER P n qH qS).initSt.avail o ĩ with
  | none => rfl
  | some r =>
    exfalso
    rw [fdhCvG₉ER_eq] at h
    obtain ⟨sp, pre, ι, Q, ι₂, hι, hQ, hQi, h1, h2⟩ := Pkg.inst?_ext ρ _ _ _ h
    simp only [Pkg.initSt] at hι
    split_ifs at hι with hc
    obtain ⟨rfl, rfl⟩ := hc
    cases hι
    simp [Pkg.oset?] at hQ
    subst hQ
    cases o <;> simp_all [OSet.inst?]

/-- **The invariant of the eager form of game 9** along the right plug: the availability
discipline; before the first activation the initial memory and availability; after it, the initial
oracle used, the table `30` and the seed `1` drawn, and every preimage of `22` and `21` the entry of
the table at its even or odd slot. -/
def fdhRem9Inv (qH qS : ℕ) (st : DenSt (fdhTabSig P n))
    (used : (o : (fdhCvIface P qH qS).Orc) → (fdhCvIface P qH qS).Idx o → Bool) : Prop :=
  AvailMap.Wf st.avail ∧
  (st.started = false →
    st.mem = (fdhCvG₉ER P n qH qS).initMem ∧ st.avail = (fdhCvG₉ER P n qH qS).initSt.avail) ∧
  (st.started = true → (∀ i, used FdhCvOrc.Ogen i = true) ∧
    ∃ (t : Fin (n + 1) → P.D) (s : P.seed),
      st.mem.arr fdhTabVar [] = some ⟨Sum.inr FdhTabTy.tab, t⟩ ∧
      st.mem.arr 1 [] = some ⟨.inl .seed, s⟩ ∧
      (∀ ĩ v, st.mem.arr 22 ĩ = some v →
        ∃ k, ĩ = [k] ∧ v = ⟨.inl .D, t (fdhTabSlot n (2 * k + 0))⟩) ∧
      (∀ ĩ v, st.mem.arr 21 ĩ = some v →
        ∃ k, ĩ = [k] ∧ v = ⟨.inl .D, t (fdhTabSlot n (2 * k + 1))⟩))

/-- The arguments of a call commute with the memory map. -/
theorem fdhRem9F_write_args (ĩ : List ℕ) (xs : List (Var × (fdhTabSig P n).Ty))
    (vs : List (Val (fdhTabSig P n))) (m : Mem (fdhTabSig P n)) (hxs : FdhRemArgs P n xs) :
    fdhRem9F P n (m.write ĩ ((xs.map Prod.fst).zip vs)) =
      (fdhRem9F P n m).write ĩ ((xs.map Prod.fst).zip vs) :=
  fdhRem9F_write_list P n ĩ _ m fun b hb => by
    have := fdhRemArgs_mem P n xs hxs b.1 (List.of_mem_zip hb).1
    simp only [fdhRem9Vars, fdhTabVar, List.mem_cons, List.not_mem_nil, or_false]
    rcases this with h | h | h | h <;> rw [h] <;> decide

/-- **The calls of the eager form of game 9 and of the right plug simulate one another** at an
unused instance, on the invariant `fdhRem9Inv`. -/
theorem fdhRem9_step (qH qS : ℕ) (ρ : ParamVal) (st : DenSt (fdhTabSig P n))
    (used : (o : (fdhCvIface P qH qS).Orc) → (fdhCvIface P qH qS).Idx o → Bool)
    (o : (fdhCvIface P qH qS).Orc) (i : (fdhCvIface P qH qS).Idx o)
    (a : (fdhCvIface P qH qS).Arg o) (ι : IdxEnv) (xs : List (Var × (fdhTabSig P n).Ty))
    (b : Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n)))
    (hinv : fdhRem9Inv P n qH qS st used) (hu : used o i = false)
    (hi : (fdhCvG₉ER P n qH qS).inst? ρ st.avail o ((fdhTabEnc P n qH qS).idx o i) =
      some (ι, xs, b)) :
    Sim ρ (fdhRem9F P n)
      id ((fdhCvG₉ER P n qH qS).callProg ρ st.started ι xs ((fdhTabEnc P n qH qS).arg o a) b)
      ((((fdhCvG₉ER P n qH qS).mapBody (fdhRem9LT P n)).withInit
        [(40, Sum.inr FdhTabTy.kp), (41, Sum.inr FdhTabTy.tab)]).callProg ρ st.started ι xs
          ((fdhTabEnc P n qH qS).arg o a) (fdhRem9LT P n b))
      (st.mem, []) (fdhRem9F P n st.mem, []) := by
  obtain ⟨hwf, hpre, hpost⟩ := hinv
  have hstart : o ≠ FdhCvOrc.Ogen → st.started = true := fun ho => by
    cases h : st.started
    · obtain ⟨-, hav⟩ := hpre h
      rw [hav, fdhCvG₉ER_inst_init P n qH qS ρ o _ ho] at hi
      cases hi
    · rfl
  have hI := fdhCvG₉ER_inst P n qH qS ρ hwf o _ hi
  cases o with
  | Ogen =>
    have hs : st.started = false := by
      cases h : st.started
      · rfl
      · exact absurd ((hpost h).1 i) (by simp [hu])
    obtain ⟨hm, -⟩ := hpre hs
    have he := hI.2.2.2 rfl rfl
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rw [hs, hm, fdhRem9LT_Ogen]
    rw [fdhRem9F_initMem]
    exact fdhRem9_sim_Ogen P n qH qS ρ ((fdhTabEnc P n qH qS).arg FdhCvOrc.Ogen a)
  | OH =>
    have hs := hstart (fun h => by cases h)
    obtain ⟨t, sd, h30, h1, h22, h21⟩ := (hpost hs).2
    have he := hI.1 rfl _ rfl
    cases he
    rw [hs, fdhRem9LT_OH]
    refine sim_write ?_
    dsimp only
    erw [← fdhRem9F_write_args P n _ _ _ st.mem (Or.inl rfl)]
    have hx := fun x (hx : x ≠ 2 ∧ x ≠ 3 ∧ x ≠ 5 ∧ x ≠ 6) => fdhRem_write_args_arr P n
      (IdxEnv.vals [(0, (i : Fin qH).val)]) [(2, .inl FdhCvTy.bitstring)]
      ((fdhTabEnc P n qH qS).arg FdhCvOrc.OH a) st.mem x (Or.inl rfl) hx
    exact fdhRem9_sim_OH P n ρ _ _ t sd
      ((congrFun (hx fdhTabVar (by simp [fdhTabVar])) []).trans h30)
      ((congrFun (hx 1 (by decide)) []).trans h1)
      (fun ĩ v h => h22 ĩ v ((congrFun (hx 22 (by decide)) ĩ).symm.trans h))
      (fun ĩ v h => h21 ĩ v ((congrFun (hx 21 (by decide)) ĩ).symm.trans h))
  | OS =>
    have hs := hstart (fun h => by cases h)
    obtain ⟨t, sd, h30, h1, h22, h21⟩ := (hpost hs).2
    have he := hI.2.1 rfl _ rfl
    cases he
    rw [hs, fdhRem9LT_OS]
    refine sim_write ?_
    dsimp only
    erw [← fdhRem9F_write_args P n _ _ _ st.mem (Or.inr (Or.inl rfl))]
    have hx := fun x (hx : x ≠ 2 ∧ x ≠ 3 ∧ x ≠ 5 ∧ x ≠ 6) => fdhRem_write_args_arr P n
      (IdxEnv.vals [(1, (i : Fin qS).val)]) [(3, .inl FdhCvTy.bitstring)]
      ((fdhTabEnc P n qH qS).arg FdhCvOrc.OS a) st.mem x (Or.inr (Or.inl rfl)) hx
    exact fdhRem9_sim_OS P n ρ _ _ t sd
      ((congrFun (hx fdhTabVar (by simp [fdhTabVar])) []).trans h30)
      ((congrFun (hx 1 (by decide)) []).trans h1)
      (fun ĩ v h => h22 ĩ v ((congrFun (hx 22 (by decide)) ĩ).symm.trans h))
      (fun ĩ v h => h21 ĩ v ((congrFun (hx 21 (by decide)) ĩ).symm.trans h))
  | OT =>
    have hs := hstart (fun h => by cases h)
    obtain ⟨t, sd, h30, h1, h22, h21⟩ := (hpost hs).2
    have he := hI.2.2.1 rfl rfl
    cases he
    rw [hs, fdhRem9LT_OT]
    refine sim_write ?_
    dsimp only
    erw [← fdhRem9F_write_args P n _ _ _ st.mem (Or.inr (Or.inr rfl))]
    have hx := fun x (hx : x ≠ 2 ∧ x ≠ 3 ∧ x ≠ 5 ∧ x ≠ 6) => fdhRem_write_args_arr P n
      (IdxEnv.vals []) [(5, .inl FdhCvTy.bitstring), (6, .inl FdhCvTy.D)]
      ((fdhTabEnc P n qH qS).arg FdhCvOrc.OT a) st.mem x (Or.inr (Or.inr rfl)) hx
    exact fdhRem9_sim_OT P n ρ _ t sd
      ((congrFun (hx fdhTabVar (by simp [fdhTabVar])) []).trans h30)
      ((congrFun (hx 1 (by decide)) []).trans h1)
      (fun ĩ v h => h22 ĩ v ((congrFun (hx 22 (by decide)) ĩ).symm.trans h))
      (fun ĩ v h => h21 ĩ v ((congrFun (hx 21 (by decide)) ĩ).symm.trans h))

/-- The variables the hash oracle of the eager form of game 9 defines. -/
theorem fdhRem9OHE_defs : (fdhRem9OHE P n).defs = [13, 10, 22, 14] := rfl

/-- The variables the signing oracle of the eager form of game 9 defines. -/
theorem fdhRem9OSE_defs : (fdhRem9OSE P n).defs = [16, 15, 21, 12] := rfl

/-- The variables the test oracle of game 9 defines. -/
theorem fdhRem9OTE_defs : (fdhRem9OTE P n).defs = [20, 18, 7] := rfl

/-- **A call of a drawing oracle of the eager form of game 9 writes a preimage read off the
table**: after the run of the body of `OH` (`OS`) at the instance `i`, the entry `22[i]` (`21[i]`)
is unchanged or the entry of the table at the even (odd) slot of `i`. -/
theorem fdhRem9E_run_draw (ρ : ParamVal) (m : Mem (fdhTabSig P n)) (o : FdhCvOrc)
    (ho : o = .OH ∨ o = .OS) (i : ℕ)
    (ev : List ((fdhTabSig P n).EvName × List (Val (fdhTabSig P n))))
    (t : Fin (n + 1) → P.D) (h30 : m.arr fdhTabVar [] = some ⟨Sum.inr FdhTabTy.tab, t⟩)
    {out : Out (fdhTabSig P n)} {s' : HSt (fdhTabSig P n)}
    (hr : (Prog.run (memH ρ) ((if o = .OH then fdhRem9OHE P n else fdhRem9OSE P n).lower ρ
      [(fdhRemRep o, i)]) (m, ev)).Returns (out, s')) :
    s'.1.arr (fdhRem9X o) [i] = m.arr (fdhRem9X o) [i] ∨
      s'.1.arr (fdhRem9X o) [i] = some ⟨.inl .D, t (fdhTabSlot n (fdhRemPos o i))⟩ := by
  have hat := fdhRemAt_evalList P n m t h30 o ho i
  rcases ho with rfl | rfl
  all_goals
    simp only [fdhRem9OHE, fdhRem9OSE, ↓reduceIte, reduceCtorEq, Body.lower, Prog.run, memH,
      OracleAdv.bind, OracleAdv.returns_rand_iff] at hr
    obtain ⟨b, -, hb⟩ := hr
    rcases b with _ | ⟨j, vs⟩
    · right
      simp only [Prog.run, memH, OracleAdv.bind, OracleAdv.returns_ret_iff] at hb
      erw [hat] at hb
      obtain ⟨-, rfl⟩ := Prod.mk.inj hb
      simp [Mem.write, IdxEnv.vals, fdhRem9X, fdhRemRep]
    · left
      rcases j with _ | _ | j <;>
        simp only [Branches.lowerAt, Body.lower, Prog.run, memH, OracleAdv.bind,
          OracleAdv.returns_ret_iff] at hb <;>
        obtain ⟨-, rfl⟩ := Prod.mk.inj hb <;>
        exact congrFun (Mem.write_arr_eq_of_not_mem _ _ _ _ (by
          first
          | (simp [findBind, Branches.vars, Branches.query, fdhRem9X]; done)
          | (simp [findBind, Branches.vars, Branches.query, fdhRem9X]
             intro x y h
             rcases vs with _ | ⟨_, _⟩ <;> simp_all))) [i]

/-- A call program of the eager form of game 9 at a started state is the write of the arguments
followed by the body. -/
theorem fdhCvG₉ER_callProg_started (qH qS : ℕ) (ρ : ParamVal) (m : Mem (fdhTabSig P n))
    (ι : IdxEnv) (xs : List (Var × (fdhTabSig P n).Ty)) (vs : List (Val (fdhTabSig P n)))
    (b : Body (fdhTabSig P n) (ImpSig.empty (fdhTabSig P n)))
    {y : Out (fdhTabSig P n) × HSt (fdhTabSig P n)}
    (hy : (Prog.run (memH ρ) ((fdhCvG₉ER P n qH qS).callProg ρ true ι xs vs b) (m, [])).Returns
      y) :
    (Prog.run (memH ρ) (b.lower ρ ι) (m.write ι.vals ((xs.map Prod.fst).zip vs), [])).Returns y :=
  hy

/-- **The first activation of the eager form of game 9** ends in the initial memory with a table,
a seed and its public key. -/
theorem fdhCvG₉ER_callProg_Ogen (qH qS : ℕ) (ρ : ParamVal) (vs : List (Val (fdhTabSig P n)))
    {y : Out (fdhTabSig P n) × HSt (fdhTabSig P n)}
    (hy : (Prog.run (memH ρ) ((fdhCvG₉ER P n qH qS).callProg ρ false [] [] vs (fdhRemOgenE P n))
      ((fdhCvG₉ER P n qH qS).initMem, [])).Returns y) :
    ∃ (t : Fin (n + 1) → P.D) (sd : P.seed) (v : Val (fdhTabSig P n)), y.2.1 =
      ((((fdhCvG₉ER P n qH qS).initMem.write [] [(fdhTabVar, ⟨Sum.inr FdhTabTy.tab, t⟩)]).write
        [] []).write [] [(1, ⟨.inl .seed, sd⟩)]).write [] [(8, v)] := by
  have e : (fdhCvG₉ER P n qH qS).callProg ρ false [] [] vs (fdhRemOgenE P n) =
      .liftBind (.sample (Sum.inr FdhTabTy.tab)) fun t =>
        .liftBind (.write [] [(fdhTabVar, ⟨Sum.inr FdhTabTy.tab, t⟩)]) fun _ =>
          .liftBind (.write [] []) fun _ =>
            .liftBind (.sample (.inl .seed)) fun sd =>
              .liftBind (.write [] [(1, ⟨.inl .seed, sd⟩)]) fun _ =>
                .liftBind (.read [.app (fdhTabB .pkgen) [.var 1 []]] []) fun ws =>
                  .liftBind (.write [] [(8, ws.headD (fdhTabSig P n).dfltVal)]) fun _ =>
                    .liftBind (.read [.var 8 []] []) fun vs' => .pure (.ret vs', some 1) := rfl
  rw [e] at hy
  simp only [Prog.run, memH, OracleAdv.returns_bind_iff, OracleAdv.returns_rand_iff,
    OracleAdv.returns_ret_iff] at hy
  obtain ⟨_, ⟨t, -, rfl⟩, _, rfl, _, rfl, _, ⟨sd, -, rfl⟩, _, rfl, _, rfl, _, rfl, _, rfl,
    rfl⟩ := hy
  exact ⟨t, sd, _, rfl⟩

/-- A drawing oracle of the eager form of game 9 keeps the invariant facts of the drawn arrays:
after the run of `OH` (`o = .OH`, drawing `22`) or `OS` (drawing `21`) at the instance `i`, every
entry of `22` and `21` is the entry of the table at its even or odd slot. -/
theorem fdhRem9_keep_draw (ρ : ParamVal) (m : Mem (fdhTabSig P n)) (o : FdhCvOrc)
    (ho : o = .OH ∨ o = .OS) (i : ℕ) (t : Fin (n + 1) → P.D)
    (h30 : m.arr fdhTabVar [] = some ⟨Sum.inr FdhTabTy.tab, t⟩)
    (h22 : ∀ ĩ v, m.arr 22 ĩ = some v →
      ∃ k, ĩ = [k] ∧ v = ⟨.inl .D, t (fdhTabSlot n (2 * k + 0))⟩)
    (h21 : ∀ ĩ v, m.arr 21 ĩ = some v →
      ∃ k, ĩ = [k] ∧ v = ⟨.inl .D, t (fdhTabSlot n (2 * k + 1))⟩)
    {out : Out (fdhTabSig P n)} {s' : HSt (fdhTabSig P n)}
    (hr : (Prog.run (memH ρ) ((if o = .OH then fdhRem9OHE P n else fdhRem9OSE P n).lower ρ
      [(fdhRemRep o, i)]) (m, [])).Returns (out, s')) :
    (∀ ĩ v, s'.1.arr 22 ĩ = some v →
      ∃ k, ĩ = [k] ∧ v = ⟨.inl .D, t (fdhTabSlot n (2 * k + 0))⟩) ∧
    (∀ ĩ v, s'.1.arr 21 ĩ = some v →
      ∃ k, ĩ = [k] ∧ v = ⟨.inl .D, t (fdhTabSlot n (2 * k + 1))⟩) := by
  have hf := fun x w h => Body.run_arr_eq ρ _ _ _ hr x w h
  have hd := fdhRem9E_run_draw P n ρ m o ho i [] t h30 hr
  rcases ho with rfl | rfl
  · refine ⟨fun ĩ v hv => ?_, fun ĩ v hv => ?_⟩
    · by_cases hĩ : ĩ = [i]
      · subst hĩ
        rcases hd with h | h
        · simp only [fdhRem9X] at h
          erw [h] at hv
          exact h22 _ _ hv
        · simp only [fdhRem9X, fdhRemPos] at h
          erw [h] at hv
          cases hv
          exact ⟨_, rfl, rfl⟩
      · rw [hf 22 ĩ (Or.inr hĩ)] at hv
        exact h22 _ _ hv
    · rw [hf 21 ĩ (Or.inl (by simp only [↓reduceIte]; rw [fdhRem9OHE_defs]; decide))] at hv
      exact h21 _ _ hv
  · refine ⟨fun ĩ v hv => ?_, fun ĩ v hv => ?_⟩
    · rw [hf 22 ĩ (Or.inl (by simp only [reduceCtorEq, ↓reduceIte]; rw [fdhRem9OSE_defs]; decide))]
        at hv
      exact h22 _ _ hv
    · by_cases hĩ : ĩ = [i]
      · subst hĩ
        rcases hd with h | h
        · simp only [fdhRem9X] at h
          erw [h] at hv
          exact h21 _ _ hv
        · simp only [fdhRem9X, fdhRemPos] at h
          erw [h] at hv
          cases hv
          exact ⟨_, rfl, rfl⟩
      · rw [hf 21 ĩ (Or.inr hĩ)] at hv
        exact h21 _ _ hv

/-- **The calls of the eager form of game 9 keep the invariant `fdhRem9Inv`** once the called
instance is marked used. -/
theorem fdhRem9_keep (qH qS : ℕ) (ρ : ParamVal) (st : DenSt (fdhTabSig P n))
    (used : (o : (fdhCvIface P qH qS).Orc) → (fdhCvIface P qH qS).Idx o → Bool)
    (o : (fdhCvIface P qH qS).Orc) (i : (fdhCvIface P qH qS).Idx o)
    (a : (fdhCvIface P qH qS).Arg o)
    (r : ((fdhCvG₉ER P n qH qS).den ρ (fdhTabEnc P n qH qS)).State ×
      CvRet ((fdhCvIface P qH qS).Res o) × List (fdhCvIface P qH qS).Ev)
    (hinv : fdhRem9Inv P n qH qS st used) (hu : used o i = false)
    (hr : (((fdhCvG₉ER P n qH qS).den ρ (fdhTabEnc P n qH qS)).body st o i a).Returns r) :
    fdhRem9Inv P n qH qS r.1 (Function.update used o (Function.update (used o) i true)) := by
  obtain ⟨hwf, hpre, hpost⟩ := hinv
  cases hi : (fdhCvG₉ER P n qH qS).inst? ρ st.avail o ((fdhTabEnc P n qH qS).idx o i) with
  | none =>
    simp only [Pkg.den, hi] at hr
    have hr' := (OracleAdv.returns_ret_iff _ _).1 hr
    subst hr'
    exact ⟨hwf, hpre, fun hs => ⟨fun i' => used_update_of ((hpost hs).1 i'), (hpost hs).2⟩⟩
  | some x =>
    obtain ⟨ι, xs, b⟩ := x
    simp only [Pkg.den, hi] at hr
    obtain ⟨y, hy, hr'⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
    have hr'' := (OracleAdv.returns_ret_iff _ _).1 hr'
    subst hr''
    have hstart : o ≠ FdhCvOrc.Ogen → st.started = true := fun ho => by
      cases h : st.started
      · obtain ⟨-, hav⟩ := hpre h
        rw [hav, fdhCvG₉ER_inst_init P n qH qS ρ o _ ho] at hi
        cases hi
      · rfl
    have hself : Function.update used o (Function.update (used o) i true) o i = true := by simp
    have hI := fdhCvG₉ER_inst P n qH qS ρ hwf o _ hi
    refine ⟨hwf.after ι y.1.2 y.2.1, fun h => by simp [DenSt.after] at h, fun _ => ?_⟩
    cases o with
    | Ogen =>
      have hs : st.started = false := by
        cases h : st.started
        · rfl
        · exact absurd ((hpost h).1 i) (by simp [hu])
      obtain ⟨hm, -⟩ := hpre hs
      have he := hI.2.2.2 rfl rfl
      cases he
      rw [hs, hm] at hy
      obtain ⟨t, sd, v, hM⟩ := fdhCvG₉ER_callProg_Ogen P n qH qS ρ _ hy
      refine ⟨fun i' => by cases i'; cases i; exact hself, t, sd, ?_, ?_, ?_, ?_⟩
      · simp [DenSt.after, hM, Mem.write, fdhTabVar]
      · simp [DenSt.after, hM, Mem.write, fdhTabVar]
      · intro ĩ v' hv
        simp [DenSt.after, hM, Mem.write, fdhTabVar, Pkg.initMem] at hv
      · intro ĩ v' hv
        simp [DenSt.after, hM, Mem.write, fdhTabVar, Pkg.initMem] at hv
    | OH =>
      have hs := hstart (fun h => by cases h)
      obtain ⟨hOg, t, sd, h30, h1, h22, h21⟩ := hpost hs
      have he := hI.1 rfl _ rfl
      cases he
      rw [hs] at hy
      have hy' := fdhCvG₉ER_callProg_started P n qH qS ρ _ _ _ _ _ hy
      have hx := fun x (hx : x ≠ 2 ∧ x ≠ 3 ∧ x ≠ 5 ∧ x ≠ 6) => fdhRem_write_args_arr P n
        (IdxEnv.vals [(0, (i : Fin qH).val)]) [(2, .inl FdhCvTy.bitstring)]
        ((fdhTabEnc P n qH qS).arg FdhCvOrc.OH a) st.mem x (Or.inl rfl) hx
      have hf := fun x w h => Body.run_arr_eq ρ (fdhRem9OHE P n) _ _ hy' x w h
      have h30' := (congrFun (hx fdhTabVar (by decide)) []).trans h30
      obtain ⟨k22, k21⟩ := fdhRem9_keep_draw P n ρ _ .OH (Or.inl rfl) _ t h30'
        (fun ĩ v h => h22 ĩ v ((congrFun (hx 22 (by decide)) ĩ).symm.trans h))
        (fun ĩ v h => h21 ĩ v ((congrFun (hx 21 (by decide)) ĩ).symm.trans h)) hy'
      refine ⟨fun i' => used_update_of (hOg i'), t, sd, ?_, ?_, k22, k21⟩
      · simp only [DenSt.after]
        rw [hf fdhTabVar [] (Or.inl (by rw [fdhRem9OHE_defs]; decide))]
        exact h30'
      · simp only [DenSt.after]
        rw [hf 1 [] (Or.inl (by rw [fdhRem9OHE_defs]; decide))]
        exact (congrFun (hx 1 (by decide)) []).trans h1
    | OS =>
      have hs := hstart (fun h => by cases h)
      obtain ⟨hOg, t, sd, h30, h1, h22, h21⟩ := hpost hs
      have he := hI.2.1 rfl _ rfl
      cases he
      rw [hs] at hy
      have hy' := fdhCvG₉ER_callProg_started P n qH qS ρ _ _ _ _ _ hy
      have hx := fun x (hx : x ≠ 2 ∧ x ≠ 3 ∧ x ≠ 5 ∧ x ≠ 6) => fdhRem_write_args_arr P n
        (IdxEnv.vals [(1, (i : Fin qS).val)]) [(3, .inl FdhCvTy.bitstring)]
        ((fdhTabEnc P n qH qS).arg FdhCvOrc.OS a) st.mem x (Or.inr (Or.inl rfl)) hx
      have hf := fun x w h => Body.run_arr_eq ρ (fdhRem9OSE P n) _ _ hy' x w h
      have h30' := (congrFun (hx fdhTabVar (by decide)) []).trans h30
      obtain ⟨k22, k21⟩ := fdhRem9_keep_draw P n ρ _ .OS (Or.inr rfl) _ t h30'
        (fun ĩ v h => h22 ĩ v ((congrFun (hx 22 (by decide)) ĩ).symm.trans h))
        (fun ĩ v h => h21 ĩ v ((congrFun (hx 21 (by decide)) ĩ).symm.trans h)) hy'
      refine ⟨fun i' => used_update_of (hOg i'), t, sd, ?_, ?_, k22, k21⟩
      · simp only [DenSt.after]
        rw [hf fdhTabVar [] (Or.inl (by rw [fdhRem9OSE_defs]; decide))]
        exact h30'
      · simp only [DenSt.after]
        rw [hf 1 [] (Or.inl (by rw [fdhRem9OSE_defs]; decide))]
        exact (congrFun (hx 1 (by decide)) []).trans h1
    | OT =>
      have hs := hstart (fun h => by cases h)
      obtain ⟨hOg, t, sd, h30, h1, h22, h21⟩ := hpost hs
      have he := hI.2.2.1 rfl rfl
      cases he
      rw [hs] at hy
      have hy' := fdhCvG₉ER_callProg_started P n qH qS ρ _ _ _ _ _ hy
      have hx := fun x (hx : x ≠ 2 ∧ x ≠ 3 ∧ x ≠ 5 ∧ x ≠ 6) => fdhRem_write_args_arr P n
        (IdxEnv.vals []) [(5, .inl FdhCvTy.bitstring), (6, .inl FdhCvTy.D)]
        ((fdhTabEnc P n qH qS).arg FdhCvOrc.OT a) st.mem x (Or.inr (Or.inr rfl)) hx
      have hf := fun x w h => Body.run_arr_eq ρ (fdhRem9OTE P n) _ _ hy' x w h
      refine ⟨fun i' => used_update_of (hOg i'), t, sd, ?_, ?_, ?_, ?_⟩
      · simp only [DenSt.after]
        rw [hf fdhTabVar [] (Or.inl (by rw [fdhRem9OTE_defs]; decide))]
        exact (congrFun (hx fdhTabVar (by decide)) []).trans h30
      · simp only [DenSt.after]
        rw [hf 1 [] (Or.inl (by rw [fdhRem9OTE_defs]; decide))]
        exact (congrFun (hx 1 (by decide)) []).trans h1
      · intro ĩ v hv
        simp only [DenSt.after] at hv
        rw [hf 22 ĩ (Or.inl (by rw [fdhRem9OTE_defs]; decide))] at hv
        exact h22 _ _ ((congrFun (hx 22 (by decide)) _).symm.trans hv)
      · intro ĩ v hv
        simp only [DenSt.after] at hv
        rw [hf 21 ĩ (Or.inl (by rw [fdhRem9OTE_defs]; decide))] at hv
        exact h21 _ _ ((congrFun (hx 21 (by decide)) _).symm.trans hv)

/-- **The eager form of game 9 with both groups on one table realizes the right plug of
`remove_invf(f)` in its form over the eager game** with bound `0`. -/
theorem fdhCvG₉ER_indist_G₈RE (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₉ER P n qH qS).game ρ (fdhTabEnc P n qH qS)).sys
      ((((fdhCvG₉ER P n qH qS).mapBody (fdhRem9LT P n)).withInit
        [(40, Sum.inr FdhTabTy.kp), (41, Sum.inr FdhTabTy.tab)]).game ρ (fdhTabEnc P n qH qS)).sys
      fun _ _ => 0 :=
  Pkg.indist_mapBody_withInit ρ (fdhTabEnc P n qH qS) (fdhCvG₉ER P n qH qS)
    (fdhRem9LT P n)
    [(40, Sum.inr FdhTabTy.kp), (41, Sum.inr FdhTabTy.tab)] (fdhRem9F P n) (fdhRem9Inv P n qH qS)
    ⟨AvailMap.wf_initSt _, fun _ => ⟨rfl, rfl⟩, fun h => absurd h Bool.false_ne_true⟩
    (fdhRem9F_initMem P n qH qS)
    (fun _ _ _ o ĩ vs => congrFun (fdhRem9_guardOk P n qH qS ρ _ _ _ o ĩ) vs)
    (fun st used o i a r h hu hr => fdhRem9_keep P n qH qS ρ st used o i a r h hu hr)
    (fun st used o i a ι xs b h hu hi => fdhRem9_step P n qH qS ρ st used o i a ι xs b h hu hi)

end Sim

/-- **The right plug of `remove_invf(f)` realizes game 9** with bound `0`: the link `h₈R` of
`fdhCv_forge_of_removeInvfLinks`. The eager form of game 9 with both groups on one table realizes
the right plug (`fdhCvG₉ER_indist_G₈RE`, `fdhCvG₈R_eq`), so the right plug realizes it, and it
realizes game 9 (`fdhCvG₉_indist_G₉ER`). -/
theorem fdhCvG₈R_indist_G₉ (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₈R P qH qS).game ρ (fdhTabEnc P (2 * (qH + qS)) qH qS)).sys
      ((fdhCvG₉ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0 := by
  rw [fdhCvG₈R_eq]
  simpa using (UCCoupling.realizes_symm
    (fdhCvG₉ER_indist_G₈RE P (2 * (qH + qS)) qH qS ρ)).trans
    ((fdhCvG₉_indist_G₉ER P (2 * (qH + qS)) qH qS le_rfl ρ).2)

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH
