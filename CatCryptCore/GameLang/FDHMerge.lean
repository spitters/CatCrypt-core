/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CryptoVerifLogic.Import.FDH.Games
public import CatCryptCore.GameLang.Pass.DropBranch

/-!
# FDH game 6 to game 7: `merge branches`

CryptoVerif's instruction `merge branches` from game 6 to game 7 of the trace of `fdh.ocv` drops
the second branch of the `find` of `OT`: the branch over the arguments of `OS`, whose body is
`yield`, as the else body. The `find` of the game language draws uniformly among the successful
candidates of both branches, so the two games differ in the variables the branches define, the
index variables `20` and `19`, the variable `18` of the first branch and the index variable `7`
of its inner `find`. They are call-local in both games (`Body.locB`, whose branch bodies are
checked with their index variables defined), so the games are compared through the games erasing
them (`indist_of_gameE`, core `Pass/Erase.lean`). After erasure the two finds agree:

* when the second branch holds at no candidate, the `find` of game 6 draws as that of game 7
  (`FindQ.dist_append_of_fail_at_cands`);
* when it holds at some candidate `u`, the inner `find` of the first branch, over the arguments
  of `OS` with the condition of the second branch, holds at `u`, so every run of either `find`
  yields without an event, and the memories agree after erasure (`fdhCvOT_sim`).

## Main results

* `fdhCvMergeX`, `fdhCvOTTest`, `fdhCvOTBr₁`, `fdhCvOT₆`, `fdhCvOT₇` — the erased variables, the
  forgery test, the body of the first branch, and the bodies of `OT` in games 6 and 7.
* `fdhCvG₆_mapBody` — game 7 is game 6 with the body of `OT` replaced.
* `fdhCvG₆_locB`, `fdhCvG₇_locB` — the erased variables are call-local in both games.
* the test of the check at the closed instance: `(fdhCvG₆ fdhCvPrims₀ 0 0).locB [20, 19, 18, 7]`.
* `fdhCvOTCond₇_holds`, `fdhCvOTBr₁_sim` — the second branch holding gives the inner `find` of the
  first branch a candidate, and the first branch then yields.
* `fdhCvOT_sim` — the bodies of `OT` simulate each other from a memory where the erased variables
  are undefined outside the current indices.
* `fdhCvG₆_indist_G₇` — games 6 and 7 realize each other with bound `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.UCTransparent

/-- The variables of `OT` that the comparison of games 6 and 7 erases. -/
def fdhCvMergeX : List Var := [20, 19, 18, 7]

variable (P : FdhCvPrims)

/-- The forgery test of `OT`: `f(pk, s)` compared with the hash value of the message, and the
inner `find` over the arguments of `OS`. -/
def fdhCvOTTest : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .ite
    (.app FdhCvFn.eq_D [.var 18 [], .var 14 [.var 20 []]])
    (.find
       (.cons
          [(7, 1)]
          [(3, [.var 7 []])]
          (.app FdhCvFn.eq_bitstring [.var 5 [], .var 3 [.var 7 []]])
          .yield
          .nil)
       (.event FdhCvEv.forge [.app FdhCvFn.tuple_unit []] .yield))
    .yield

/-- The body of the first branch of the `find` of `OT` in games 6 and 7: `18 <- f(pk, s)` and the
forgery test. -/
def fdhCvOTBr₁ : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .assign 18 (.app FdhCvFn.f [.var 8 [], .var 6 []]) (fdhCvOTTest P)

/-- The body of `OT` in game 6: a `find` over the arguments of `OH` and of `OS`. -/
def fdhCvOT₆ : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .find
    (.cons
       [(20, 0)]
       [(14, [.var 20 []]), (2, [.var 20 []])]
       (.app FdhCvFn.eq_bitstring [.var 5 [], .var 2 [.var 20 []]])
       (fdhCvOTBr₁ P)
       (.cons
          [(19, 1)]
          [(12, [.var 19 []]), (3, [.var 19 []])]
          (.app FdhCvFn.eq_bitstring [.var 5 [], .var 3 [.var 19 []]])
          .yield
          .nil))
    .yield

/-- The body of `OT` in game 7: the `find` over the arguments of `OH` only. -/
def fdhCvOT₇ : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .find
    (.cons
       [(20, 0)]
       [(14, [.var 20 []]), (2, [.var 20 []])]
       (.app FdhCvFn.eq_bitstring [.var 5 [], .var 2 [.var 20 []]])
       (fdhCvOTBr₁ P)
       .nil)
    .yield

/-- **Game 7 is game 6 with the body of `OT` replaced.** -/
theorem fdhCvG₆_mapBody (qH qS : ℕ) :
    (fdhCvG₆ P qH qS).mapBody (Body.replaceEq (fdhCvOT₆ P) (fdhCvOT₇ P)) = fdhCvG₇ P qH qS := by
  simp [fdhCvG₆, fdhCvG₇, Pkg.mapBody, OSet.mapBody, Body.replaceEq, fdhCvOT₆, fdhCvOT₇,
    fdhCvOTBr₁, fdhCvOTTest]

/-- **The erased variables are call-local in game 6**: with the index variables of each branch
defined in its condition and body. -/
theorem fdhCvG₆_locB (qH qS : ℕ) : (fdhCvG₆ P qH qS).locB fdhCvMergeX = true := rfl

/-- The erased variables are call-local in game 7. -/
theorem fdhCvG₇_locB (qH qS : ℕ) : (fdhCvG₇ P qH qS).locB fdhCvMergeX = true := rfl

/-- The test of the check at the closed instance, as the trace's games are checked. -/
example : (fdhCvG₆ fdhCvPrims₀ 0 0).locB [20, 19, 18, 7] = true := by
  decide +kernel

/-! ## The two finds after erasure -/

section Sim

variable {P}

/-- The condition of the second branch of the `find` of `OT` in game 6, over the arguments of
`OS`. -/
def fdhCvOTCond₂ : FindBr (fdhCvSig P) :=
  ([(19, 1)], [(12, [.var 19 []]), (3, [.var 19 []])],
    .app FdhCvFn.eq_bitstring [.var 5 [], .var 3 [.var 19 []]])

/-- The condition of the inner `find` of the first branch, over the arguments of `OS`. -/
def fdhCvOTCond₇ : FindBr (fdhCvSig P) :=
  ([(7, 1)], [(3, [.var 7 []])], .app FdhCvFn.eq_bitstring [.var 5 [], .var 3 [.var 7 []]])

/-- **The second branch holding gives the inner `find` a candidate**: at a memory where the erased
variables are undefined outside the current indices, the condition of the inner `find` holds at
the index values where the condition of the second branch holds. -/
theorem fdhCvOTCond₇_holds {m : Mem (fdhCvSig P)} {ι : IdxEnv}
    (hm : ∀ x ∈ fdhCvMergeX, ∀ w, w ≠ ι.vals → m.arr x w = none) {u : ℕ}
    (h : (fdhCvOTCond₂ (P := P)).holds m ι [u] = true) :
    (fdhCvOTCond₇ (P := P)).holds m ι [u] = true := by
  have key : ∀ x ∈ fdhCvMergeX, ((m.write ι.vals [(x, (fdhCvSig P).idxVal u)]).arr x []) =
      if ι.vals = [] then some ((fdhCvSig P).idxVal u) else none := by
    intro x hx
    split
    · rename_i h0
      rw [← h0]
      simp [Mem.write]
    · rename_i h0
      have h1 : ([] : List ℕ) ≠ ι.vals := Ne.symm h0
      simp only [Mem.write, Function.update_self, Function.update_of_ne h1]
      exact hm x hx [] h1
  simp only [FindBr.holds, fdhCvOTCond₂, fdhCvOTCond₇, findBind, List.zip_cons_cons,
    List.zip_nil_right, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq, Exp.eval, Exp.evalList, Mem.env] at h ⊢
  rw [key 19 (by simp [fdhCvMergeX])] at h
  rw [key 7 (by simp [fdhCvMergeX])]
  rw [Mem.write_arr_eq_of_not_mem ι.vals 3 [(19, (fdhCvSig P).idxVal u)] m (by simp),
    Mem.write_arr_eq_of_not_mem ι.vals 5 [(19, (fdhCvSig P).idxVal u)] m (by simp)] at h
  rw [Mem.write_arr_eq_of_not_mem ι.vals 3 [(7, (fdhCvSig P).idxVal u)] m (by simp),
    Mem.write_arr_eq_of_not_mem ι.vals 5 [(7, (fdhCvSig P).idxVal u)] m (by simp)]
  exact ⟨h.1.2, h.2⟩

/-- Memories that agree outside the variables `[20, 19, 18]` of the branches of `OT` and are
written at the erased variables have the same erasure. -/
theorem fdhCvMerge_erase_eq {m m' : Mem (fdhCvSig P)}
    (h : Mem.AgreeOn (fun y => y ∉ ([20, 19, 18] : List Var)) m m') :
    m.erase fdhCvMergeX = m'.erase fdhCvMergeX :=
  Mem.erase_eq_of_agree ⟨fun y hy => h.1 y (by simp_all [fdhCvMergeX]), h.2.1, h.2.2⟩

/-- A write of variables of `[20, 19, 18]` keeps an agreement outside them. -/
theorem fdhCvMerge_agree_write {m m' : Mem (fdhCvSig P)}
    (h : Mem.AgreeOn (fun y => y ∉ ([20, 19, 18] : List Var)) m m') (ĩ : List ℕ)
    (bs : List (Var × Val (fdhCvSig P))) (hbs : ∀ b ∈ bs, b.1 ∈ ([20, 19, 18] : List Var)) :
    Mem.AgreeOn (fun y => y ∉ ([20, 19, 18] : List Var)) (m.write ĩ bs) m' :=
  ⟨fun y hy => by
      rw [Mem.write_arr_eq_of_not_mem ĩ y bs m fun hm => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
        exact hy (hbs b hb)]
      exact h.1 y hy,
    by rw [Mem.write_cell]; exact h.2.1, by rw [Mem.write_tbl]; exact h.2.2⟩

variable (P) in
/-- The program of a call that yields. -/
noncomputable abbrev fdhCvYield :
    Prog (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) (Out (fdhCvSig P)) :=
  .pure (.yield, none)

/-- **The first branch yields when the second branch holds at a candidate**: from a memory that
agrees with `s` outside `[20, 19, 18]`, where the second branch holds at the candidate `u`, the
body of the first branch runs as `yield` from `s`, up to the erased variables: its inner `find`
over the arguments of `OS` holds at `u`. -/
theorem fdhCvOTBr₁_sim (ρ : ParamVal) {ι : IdxEnv} {s : HSt (fdhCvSig P)}
    (hs : ∀ x ∈ fdhCvMergeX, ∀ w, w ≠ ι.vals → s.1.arr x w = none) {u : ℕ} (hu : u < ρ 1)
    (h : (fdhCvOTCond₂ (P := P)).holds s.1 ι [u] = true) (m : Mem (fdhCvSig P))
    (hm : Mem.AgreeOn (fun y => y ∉ ([20, 19, 18] : List Var)) m s.1) :
    Sim ρ (Mem.erase fdhCvMergeX) (Mem.erase fdhCvMergeX) ((fdhCvOTBr₁ P).lower ρ ι)
      (fdhCvYield P) (m, s.2) s := by
  simp only [fdhCvOTBr₁, fdhCvOTTest, Body.lower]
  refine sim_readL (sim_writeL (sim_readL ?_))
  have hm' := fdhCvMerge_agree_write hm ι.vals
    [(18, (Exp.evalList (m.env ι) [Exp.app FdhCvFn.f [Exp.var 8 [], Exp.var 6 []]]).headD
      (fdhCvSig P).dfltVal)] (by simp)
  split
  · refine sim_findL fun r hr => ?_
    cases r with
    | none =>
      exfalso
      refine FindQ.none_not_mem_support ρ _ _ ι (jv := (0, [u])) ?_ (br := fdhCvOTCond₇) rfl ?_ hr
      · simp [FindQ.cands, Branches.query, tuples, hu]
      · rw [FindBr.holds_congr hm' ι _ _ fun x hx => ?_]
        · exact fdhCvOTCond₇_holds hs h
        · simp [fdhCvOTCond₇, Exp.occurs, Exp.occursList] at hx
          rcases hx with (rfl | rfl) | rfl | rfl | rfl <;> simp
    | some jv =>
      obtain ⟨_ | j, vs⟩ := jv
      · refine sim_writeL (sim_pure _ ?_ rfl)
        rw [Mem.erase_write_of_mem _ _ _ _ fun b hb => ?_]
        · exact fdhCvMerge_erase_eq hm'
        · obtain ⟨w, hw, hbw⟩ := mem_findBind hb
          simp [Branches.vars, Branches.query] at hw
          simp [hbw, hw, fdhCvMergeX]
      · refine sim_writeL (sim_pure _ ?_ rfl)
        rw [Mem.erase_write_of_mem _ _ _ _ fun b hb => ?_]
        · exact fdhCvMerge_erase_eq hm'
        · obtain ⟨w, hw, -⟩ := mem_findBind hb
          simp [Branches.vars, Branches.query] at hw
  · exact sim_pure _ (fdhCvMerge_erase_eq hm') rfl

/-- **The bodies of `OT` in games 6 and 7 simulate each other** up to the erased variables, from a
memory where they are undefined outside the current indices. When the second branch holds at a
candidate, both bodies run as `yield` (`fdhCvOTBr₁_sim`); otherwise the two finds draw alike
(`FindQ.dist_append_of_fail_at_cands`) and continue alike. -/
theorem fdhCvOT_sim (ρ : ParamVal) (ι : IdxEnv) (s : HSt (fdhCvSig P))
    (hs : ∀ x ∈ fdhCvMergeX, ∀ w, w ≠ ι.vals → s.1.arr x w = none) :
    Sim ρ (Mem.erase fdhCvMergeX) (Mem.erase fdhCvMergeX) ((fdhCvOT₆ P).lower ρ ι)
      ((fdhCvOT₇ P).lower ρ ι) s s := by
  have hagree : Mem.AgreeOn (fun y => y ∉ ([20, 19, 18] : List Var)) s.1 s.1 :=
    ⟨fun _ _ => rfl, rfl, rfl⟩
  by_cases hA : ∃ u, u < ρ 1 ∧ (fdhCvOTCond₂ (P := P)).holds s.1 ι [u] = true
  · obtain ⟨u, hu, h⟩ := hA
    have hbr₁ : ∀ vs : List ℕ, Sim ρ (Mem.erase fdhCvMergeX) (Mem.erase fdhCvMergeX)
        (.liftBind (CvOp.write ι.vals (findBind [(20, 0)] vs)) fun _ => (fdhCvOTBr₁ P).lower ρ ι)
        (fdhCvYield P) s s := fun vs => by
      refine sim_writeL (fdhCvOTBr₁_sim ρ hs hu h _
        (fdhCvMerge_agree_write hagree _ _ fun b hb => ?_))
      obtain ⟨w, hw, hbw⟩ := mem_findBind hb
      simp only [List.mem_singleton] at hw
      simp [hbw, hw]
    have h6 : Sim ρ (Mem.erase fdhCvMergeX) (Mem.erase fdhCvMergeX) ((fdhCvOT₆ P).lower ρ ι)
        (fdhCvYield P) s s := by
      simp only [fdhCvOT₆, Body.lower]
      refine sim_findL fun r _ => ?_
      cases r with
      | none => exact sim_pure _ rfl rfl
      | some jv =>
        obtain ⟨_ | _ | j, vs⟩ := jv
        · exact hbr₁ vs
        · refine sim_writeL (sim_pure _ ?_ rfl)
          rw [Mem.erase_write_of_mem _ _ _ _ fun b hb => ?_]
          obtain ⟨w, hw, hbw⟩ := mem_findBind hb
          simp [Branches.vars, Branches.query] at hw
          simp [hbw, hw, fdhCvMergeX]
        · refine sim_writeL (sim_pure _ ?_ rfl)
          rw [Mem.erase_write_of_mem _ _ _ _ fun b hb => ?_]
          obtain ⟨w, hw, -⟩ := mem_findBind hb
          simp [Branches.vars, Branches.query] at hw
    have h7 : Sim ρ (Mem.erase fdhCvMergeX) (Mem.erase fdhCvMergeX) ((fdhCvOT₇ P).lower ρ ι)
        (fdhCvYield P) s s := by
      simp only [fdhCvOT₇, Body.lower]
      refine sim_findL fun r _ => ?_
      cases r with
      | none => exact sim_pure _ rfl rfl
      | some jv =>
        obtain ⟨_ | j, vs⟩ := jv
        · exact hbr₁ vs
        · refine sim_writeL (sim_pure _ ?_ rfl)
          rw [Mem.erase_write_of_mem _ _ _ _ fun b hb => ?_]
          obtain ⟨w, hw, -⟩ := mem_findBind hb
          simp [Branches.vars, Branches.query] at hw
    exact h6.trans h7.symm
  · simp only [fdhCvOT₆, fdhCvOT₇, Body.lower]
    have hq := FindQ.dist_append_of_fail_at_cands ρ
      (Branches.cons [(20, 0)] [(14, [.var 20 []]), (2, [.var 20 []])]
        (.app FdhCvFn.eq_bitstring [.var 5 [], .var 2 [.var 20 []]]) (fdhCvOTBr₁ P) .nil).query
      [fdhCvOTCond₂] s.1 ι fun br hbr vs hvs => by
        simp only [List.mem_singleton] at hbr
        subst hbr
        simp only [fdhCvOTCond₂, List.map_cons, List.map_nil, tuples, List.mem_flatMap,
          List.mem_range, List.mem_singleton] at hvs
        obtain ⟨u, hu, -, rfl, rfl⟩ := hvs
        cases hh : (fdhCvOTCond₂ (P := P)).holds s.1 ι [u]
        · rfl
        · exact absurd ⟨u, hu, hh⟩ hA
    refine sim_find hq.symm fun r hr => ?_
    have hr' : r ∈ (FindQ.dist ρ (Branches.cons [(20, 0)] [(14, [.var 20 []]), (2, [.var 20 []])]
        (.app FdhCvFn.eq_bitstring [.var 5 [], .var 2 [.var 20 []]]) (fdhCvOTBr₁ P) .nil).query
        s.1 ι).support := by
      rw [← hq]
      exact hr
    cases r with
    | none => rfl
    | some jv =>
      have hlt := FindQ.lt_of_mem_cands ρ _ (FindQ.mem_cands_of_mem_support ρ _ _ _ hr')
      obtain ⟨_ | j, vs⟩ := jv
      · rfl
      · simp [Branches.query] at hlt

end Sim

/-! ## Games 6 and 7 -/

/-- The encodings of the interface give each declaration of game 6 its arguments. -/
theorem fdhCvG₆_argsSized (qH qS : ℕ) : (fdhCvEnc P qH qS).ArgsSized (fdhCvG₆ P qH qS) := by
  intro o xs b h a
  simp only [Pkg.decls, OSet.decls, fdhCvG₆, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> simp [fdhCvEnc]

/-- **Games 6 and 7 of the FDH trace realize each other with bound `0`**: CryptoVerif's
`merge branches`, through the games erasing the variables of the finds of `OT`
(`indist_of_gameE`), where the bodies of `OT` simulate each other (`fdhCvOT_sim`) and every other
body is unchanged. -/
theorem fdhCvG₆_indist_G₇ (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₆ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₇ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0 := by
  have hT := fdhCvG₆_mapBody P qH qS
  have hmid := Pkg.indist_gameE_same ρ (fdhCvEnc P qH qS) (fdhCvG₆ P qH qS)
    (Body.replaceEq (fdhCvOT₆ P) (fdhCvOT₇ P)) fdhCvMergeX (by simp [fdhCvG₆])
    fun st o ĩ ι xs b _ s hs => by
      by_cases hb : b = fdhCvOT₆ P
      · subst hb
        rw [Body.replaceEq_self]
        exact fdhCvOT_sim ρ ι s fun x hx w hw => hs x hx w (Or.inl hw)
      · rw [Body.replaceEq_of_ne hb]
        rfl
  have h := indist_of_gameE ρ (fdhCvEnc P qH qS) fdhCvMergeX
    (Body.replaceEq (fdhCvOT₆ P) (fdhCvOT₇ P)) (Pkg.wfB_sound _ (fdhCvG₆_wfB P qH qS))
    (by rw [hT]; exact Pkg.wfB_sound _ (fdhCvG₇_wfB P qH qS)) (fdhCvG₆_argsSized P qH qS)
    (fdhCvG₆_locB P qH qS) (by rw [hT]; exact fdhCvG₇_locB P qH qS) rfl hmid
  rwa [hT] at h

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH
