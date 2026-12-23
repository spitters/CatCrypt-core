/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.FDHMerge

/-!
# FDH game 4: a test whose branches both yield

Part of CryptoVerif's `simplify` from game 4 to game 5 of the trace of `fdh.ocv`: in the second
branch of the `find` of `OT`, over the arguments of `OS`, the forgery test
`if f(pk, s) = 12[u] then (find over the arguments of OS, else forge) else yield` is replaced by
`yield`. When the branch holds at `u`, the message of `OT` is the argument `3[u]` of `OS`, so the
inner `find` over the arguments of `OS` holds at `u`, never takes its else branch and yields; the
other side of the test yields. The two bodies differ in the index variables `19` and `7`, which are
call-local in both games (`Body.locB`), so the games are compared through the games erasing them
(`indist_of_gameE`, core `Pass/Erase.lean`), as for `merge branches` (`GameLang/FDHMerge.lean`).

The other part of the step, the defined conditions of the finds that shrink (`9[u]` and `11[u]`
dropped), needs an invariant over the arrays (`14[u]` defined only where `9[u]` is); it is
`GameLang/FDHDefShrink.lean`.

## Main results

* `fdhCvOT₄`, `fdhCvOT₄Y`, `fdhCvG₄Y` — the body of `OT` in game 4, the body with the test
  of its second branch replaced by `yield`, and game 4 with that body.
* `fdhCvOTCond₄_holds` — the second branch holding gives the inner `find` a candidate.
* `fdhCvOT₄Br₂_sim`, `fdhCvOT₄_sim` — the second branch yields, and the bodies of `OT`
  simulate each other up to the erased variables.
* `fdhCvG₄_indist_G₄Y` — game 4 and game 4 with the test replaced realize each other with
  bound `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.UCTransparent

variable (P : FdhCvPrims)

/-- The variables the comparison of game 4 with its simplified test erases: the index variables of
the second branch of the `find` of `OT` and of the inner `find`. -/
def fdhCvYieldX : List Var := [19, 7]

/-- The forgery test of the second branch of the `find` of `OT` in game 4: `f(pk, s)` compared with
the hash value `12[u]`, and the inner `find` over the arguments of `OS`. -/
def fdhCvOT₄Test₂ : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .ite
    (.app FdhCvFn.eq_D [.var 18 [], .var 12 [.var 19 []]])
    (.find
       (.cons [(7, 1)] [(3, [.var 7 []])]
          (.app FdhCvFn.eq_bitstring [.var 5 [], .var 3 [.var 7 []]]) .yield .nil)
       (.event FdhCvEv.forge [.app FdhCvFn.tuple_unit []] .yield))
    .yield

/-- The body of `OT` in game 4, with the body `b₂` of the second branch of its `find`. -/
def fdhCvOT₄With (b₂ : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P))) :
    Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .assign 18 (.app FdhCvFn.f [.var 8 [], .var 6 []])
    (.find
      (.cons [(20, 0)] [(2, [.var 20 []]), (9, [.var 20 []]), (14, [.var 20 []])]
        (.app FdhCvFn.eq_bitstring [.var 5 [], .var 2 [.var 20 []]])
        (.ite (.app FdhCvFn.eq_D [.var 18 [], .var 14 [.var 20 []]])
          (.find
            (.cons [(7, 1)] [(3, [.var 7 []])]
              (.app FdhCvFn.eq_bitstring [.var 5 [], .var 3 [.var 7 []]]) .yield .nil)
            (.event FdhCvEv.forge [.app FdhCvFn.tuple_unit []] .yield))
          .yield)
        (.cons [(19, 1)] [(3, [.var 19 []]), (11, [.var 19 []]), (12, [.var 19 []])]
          (.app FdhCvFn.eq_bitstring [.var 5 [], .var 3 [.var 19 []]])
          b₂ .nil))
      .yield)

/-- The body of `OT` in game 4. -/
def fdhCvOT₄ : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  fdhCvOT₄With P (fdhCvOT₄Test₂ P)

/-- The body of `OT` in game 4 with the test of the second branch replaced by `yield`. -/
def fdhCvOT₄Y : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) := fdhCvOT₄With P .yield

/-- The oracles `OH` and `OS` of game 4. -/
def fdhCvOHOS₄ (qH qS : ℕ) :
    OSet (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) (fdhCvIface P qH qS) :=
  (.par
     (.repl 0 0
        (.decl FdhCvOrc.OH
           [(2, FdhCvTy.bitstring)]
           (.assign 9
              (.app FdhCvFn.cst_bitstring [])
              (.find
                 (.cons
                    [(13, 0)]
                    [(2, [.var 13 [.idx 0]]),
                     (9, [.var 13 [.idx 0]]),
                     (14, [.var 13 [.idx 0]])]
                    (.app FdhCvFn.eq_bitstring [.var 2 [.idx 0], .var 2 [.var 13 [.idx 0]]])
                    (.ret [.var 14 [.var 13 [.idx 0]]] 2)
                    (.cons
                       [(10, 1)]
                       [(3, [.var 10 [.idx 0]]),
                        (11, [.var 10 [.idx 0]]),
                        (12, [.var 10 [.idx 0]])]
                       (.app FdhCvFn.eq_bitstring
                          [.var 2 [.idx 0], .var 3 [.var 10 [.idx 0]]])
                       (.ret [.var 12 [.var 10 [.idx 0]]] 2)
                       .nil))
                 (.sample 14 FdhCvTy.D (.ret [.var 14 [.idx 0]] 2))))))
     (.repl 1 1
        (.decl FdhCvOrc.OS
           [(3, FdhCvTy.bitstring)]
           (.assign 11
              (.app FdhCvFn.cst_bitstring [])
              (.find
                 (.cons
                    [(16, 0)]
                    [(2, [.var 16 [.idx 1]]),
                     (9, [.var 16 [.idx 1]]),
                     (14, [.var 16 [.idx 1]])]
                    (.app FdhCvFn.eq_bitstring [.var 3 [.idx 1], .var 2 [.var 16 [.idx 1]]])
                    (.ret [.app FdhCvFn.invf [.var 4 [], .var 14 [.var 16 [.idx 1]]]] 3)
                    (.cons
                       [(15, 1)]
                       [(3, [.var 15 [.idx 1]]),
                        (11, [.var 15 [.idx 1]]),
                        (12, [.var 15 [.idx 1]])]
                       (.app FdhCvFn.eq_bitstring
                          [.var 3 [.idx 1], .var 3 [.var 15 [.idx 1]]])
                       (.ret [.app FdhCvFn.invf [.var 4 [], .var 12 [.var 15 [.idx 1]]]] 3)
                       .nil))
                 (.sample 12 FdhCvTy.D
                    (.ret [.app FdhCvFn.invf [.var 4 [], .var 12 [.idx 1]]] 3)))))))

/-- Game 4 with the test of the second branch of the `find` of `OT` replaced by `yield`. -/
def fdhCvG₄Y (qH qS : ℕ) : Game (fdhCvSig P) (fdhCvIface P qH qS) where
  init := []
  cells := []
  oracles := (fdhCvG₄ P qH qS).oracles
  sites :=
    [(1, .par (fdhCvOHOS₄ P qH qS)
      (.decl FdhCvOrc.OT [(5, FdhCvTy.bitstring), (6, FdhCvTy.D)] (fdhCvOT₄Y P)))]

/-- **Game 4 with the test replaced is game 4 with the body of `OT` replaced.** -/
theorem fdhCvG₄_mapBody (qH qS : ℕ) :
    (fdhCvG₄ P qH qS).mapBody (Body.replaceEq (fdhCvOT₄ P) (fdhCvOT₄Y P)) =
      fdhCvG₄Y P qH qS := by
  simp [fdhCvG₄, fdhCvG₄Y, fdhCvOHOS₄, Pkg.mapBody, OSet.mapBody, Body.replaceEq, fdhCvOT₄,
    fdhCvOT₄Y, fdhCvOT₄With, fdhCvOT₄Test₂]

/-- Game 4 with the test replaced is well formed. -/
theorem fdhCvG₄Y_wfB (qH qS : ℕ) : (fdhCvG₄Y P qH qS).wfB = true := by
  wfB_closed (fdhCvG₄Y fdhCvPrims₀ 0 0) via fdhCvSigMap P, (fun o : FdhCvOrc => o)

/-- The erased variables are call-local in game 4 with the test replaced. -/
theorem fdhCvG₄Y_locB (qH qS : ℕ) : (fdhCvG₄Y P qH qS).locB fdhCvYieldX = true := rfl

/-- The erased variables are call-local in game 4. -/
theorem fdhCvG₄_yieldLocB (qH qS : ℕ) : (fdhCvG₄ P qH qS).locB fdhCvYieldX = true := rfl

/-! ## The second branch yields -/

section Sim

variable {P}

/-- The condition of the second branch of the `find` of `OT` in game 4, over the arguments of
`OS`. -/
def fdhCvOTCond₄ : FindBr (fdhCvSig P) :=
  ([(19, 1)], [(3, [.var 19 []]), (11, [.var 19 []]), (12, [.var 19 []])],
    .app FdhCvFn.eq_bitstring [.var 5 [], .var 3 [.var 19 []]])

/-- **The second branch holding gives the inner `find` a candidate**: at a memory where the erased
variables are undefined outside the current indices, the condition of the inner `find` over the
arguments of `OS` holds at `u` after the write of `u` to the index variable of the second branch,
when the condition of the second branch holds at `u`. -/
theorem fdhCvOTCond₄_holds {m : Mem (fdhCvSig P)} {ι : IdxEnv}
    (hm : ∀ x ∈ fdhCvYieldX, ∀ w, w ≠ ι.vals → m.arr x w = none) {u : ℕ}
    (h : (fdhCvOTCond₄ (P := P)).holds m ι [u] = true) :
    (fdhCvOTCond₇ (P := P)).holds (m.write ι.vals [(19, (fdhCvSig P).idxVal u)]) ι [u] =
      true := by
  have key : ∀ x ∈ fdhCvYieldX, ∀ m' : Mem (fdhCvSig P),
      (∀ w, w ≠ ι.vals → m'.arr x w = none) →
      (m'.write ι.vals [(x, (fdhCvSig P).idxVal u)]).arr x [] =
        if ι.vals = [] then some ((fdhCvSig P).idxVal u) else none := by
    intro x _ m' hm'
    split
    · rename_i h0
      rw [← h0]
      simp [Mem.write]
    · rename_i h0
      have h1 : ([] : List ℕ) ≠ ι.vals := Ne.symm h0
      simp only [Mem.write, Function.update_self, Function.update_of_ne h1]
      exact hm' [] h1
  have h7 : ∀ w, w ≠ ι.vals →
      (m.write ι.vals [(19, (fdhCvSig P).idxVal u)]).arr 7 w = none :=
    fun w hw => by
      rw [Mem.write_arr_eq_of_not_mem ι.vals 7 _ m (by simp)]
      exact hm 7 (by simp [fdhCvYieldX]) w hw
  simp only [FindBr.holds, fdhCvOTCond₄, fdhCvOTCond₇, findBind, List.zip_cons_cons,
    List.zip_nil_right, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq, Exp.eval, Exp.evalList, Mem.env] at h ⊢
  rw [key 19 (by simp [fdhCvYieldX]) m (hm 19 (by simp [fdhCvYieldX]))] at h
  rw [key 7 (by simp [fdhCvYieldX]) _ h7]
  rw [Mem.write_arr_eq_of_not_mem ι.vals 3 [(19, (fdhCvSig P).idxVal u)] m (by simp),
    Mem.write_arr_eq_of_not_mem ι.vals 5 [(19, (fdhCvSig P).idxVal u)] m (by simp)] at h
  rw [Mem.write_arr_eq_of_not_mem ι.vals 3 [(7, (fdhCvSig P).idxVal u)] _ (by simp),
    Mem.write_arr_eq_of_not_mem ι.vals 5 [(7, (fdhCvSig P).idxVal u)] _ (by simp),
    Mem.write_arr_eq_of_not_mem ι.vals 3 [(19, (fdhCvSig P).idxVal u)] m (by simp),
    Mem.write_arr_eq_of_not_mem ι.vals 5 [(19, (fdhCvSig P).idxVal u)] m (by simp)]
  exact ⟨h.1.1, h.2⟩

/-- **The second branch yields**: from a memory where the erased variables are undefined outside the
current indices and the second branch holds at the candidate `u`, the second branch of game 4
(the write of `u` to its index variable and the forgery test) runs as the second branch with the
test replaced by `yield`, up to the erased variables: the inner `find` over the arguments of `OS`
holds at `u`, so it does not take its else branch. -/
theorem fdhCvOT₄Br₂_sim (ρ : ParamVal) {ι : IdxEnv} {s : HSt (fdhCvSig P)}
    (hs : ∀ x ∈ fdhCvYieldX, ∀ w, w ≠ ι.vals → s.1.arr x w = none) {u : ℕ}
    (hu : u < ρ 1) (h : (fdhCvOTCond₄ (P := P)).holds s.1 ι [u] = true) :
    Sim ρ (Mem.erase fdhCvYieldX) (Mem.erase fdhCvYieldX)
      (.liftBind (CvOp.write ι.vals (findBind [(19, 1)] [u])) fun _ =>
        (fdhCvOT₄Test₂ P).lower ρ ι)
      (.liftBind (CvOp.write ι.vals (findBind [(19, 1)] [u])) fun _ =>
        (Body.yield : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P))).lower ρ ι) s s := by
  refine sim_write ?_
  simp only [fdhCvOT₄Test₂, Body.lower]
  refine sim_readL ?_
  split
  · refine sim_findL fun r hr => ?_
    cases r with
    | none =>
      exfalso
      refine FindQ.none_not_mem_support ρ _ _ ι (jv := (0, [u])) ?_ (br := fdhCvOTCond₇) rfl
        (fdhCvOTCond₄_holds hs h) hr
      simp [FindQ.cands, Branches.query, tuples, hu]
    | some jv =>
      obtain ⟨_ | j, vs⟩ := jv
      · refine sim_writeL (sim_pure _ ?_ rfl)
        rw [Mem.erase_write_of_mem _ _ _ _ fun b hb => ?_]
        obtain ⟨w, hw, hbw⟩ := mem_findBind hb
        simp [Branches.vars, Branches.query] at hw
        simp [hbw, hw, fdhCvYieldX]
      · refine sim_writeL (sim_pure _ ?_ rfl)
        rw [Mem.erase_write_of_mem _ _ _ _ fun b hb => ?_]
        obtain ⟨w, hw, -⟩ := mem_findBind hb
        simp [Branches.vars, Branches.query] at hw
  · exact sim_pure _ rfl rfl

/-- **The bodies of `OT` in game 4 and with the test replaced simulate each other** up to the
erased variables, from a memory where they are undefined outside the current indices: the finds
are the same, the first branches and the else bodies are the same, and the second branch yields in
both (`fdhCvOT₄Br₂_sim`). -/
theorem fdhCvOT₄_sim (ρ : ParamVal) (ι : IdxEnv) (s : HSt (fdhCvSig P))
    (hs : ∀ x ∈ fdhCvYieldX, ∀ w, w ≠ ι.vals → s.1.arr x w = none) :
    Sim ρ (Mem.erase fdhCvYieldX) (Mem.erase fdhCvYieldX) ((fdhCvOT₄ P).lower ρ ι)
      ((fdhCvOT₄Y P).lower ρ ι) s s := by
  simp only [fdhCvOT₄, fdhCvOT₄Y, fdhCvOT₄With, Body.lower]
  refine sim_read rfl (sim_write ?_)
  refine sim_find rfl fun r hr => ?_
  cases r with
  | none => rfl
  | some jv =>
    obtain ⟨_ | _ | j, vs⟩ := jv
    · rfl
    · obtain ⟨br, hbr, hh⟩ := FindQ.holds_of_mem_support ρ _ _ ι _ hr
      have hc := FindQ.mem_cands_of_mem_support ρ _ _ ι hr
      have ht := FindQ.mem_tuples_of_mem_cands ρ _ hc hbr
      simp only [Branches.query, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hbr
      subst hbr
      simp only [List.map_cons, List.map_nil, tuples, List.mem_flatMap, List.mem_range,
        List.mem_singleton] at ht
      obtain ⟨u, hu, -, rfl⟩ := ht
      have hs' : ∀ x ∈ fdhCvYieldX, ∀ w, w ≠ ι.vals →
          (s.1.write ι.vals [(18, (Exp.evalList (s.1.env ι)
            [Exp.app FdhCvFn.f [Exp.var 8 [], Exp.var 6 []]]).headD
              (fdhCvSig P).dfltVal)]).arr x w = none := fun x hx w hw => by
        rw [Mem.write_arr_eq_of_not_mem ι.vals x _ _ fun hm => by
          simp only [fdhCvYieldX, List.mem_cons, List.not_mem_nil, or_false] at hx
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm
          rcases hx with rfl | rfl <;> cases hm]
        exact hs x hx w hw
      exact fdhCvOT₄Br₂_sim ρ hs' hu hh
    · rfl

end Sim

/-! ## Game 4 and game 4 with the test replaced -/

/-- The encodings of the interface give each declaration of game 4 its arguments. -/
theorem fdhCvG₄_argsSized (qH qS : ℕ) : (fdhCvEnc P qH qS).ArgsSized (fdhCvG₄ P qH qS) := by
  intro o xs b h a
  simp only [Pkg.decls, OSet.decls, fdhCvG₄, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    simp [fdhCvEnc]

/-- **Game 4 and game 4 with the forgery test of the second branch of `OT` replaced by `yield`
realize each other with bound `0`**, through the games erasing the index variables `19` and `7`
(`indist_of_gameE`), where the bodies of `OT` simulate each other (`fdhCvOT₄_sim`) and every
other body is unchanged. -/
theorem fdhCvG₄_indist_G₄Y (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₄ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₄Y P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0 := by
  have hT := fdhCvG₄_mapBody P qH qS
  have hmid := Pkg.indist_gameE_same ρ (fdhCvEnc P qH qS) (fdhCvG₄ P qH qS)
    (Body.replaceEq (fdhCvOT₄ P) (fdhCvOT₄Y P)) fdhCvYieldX (by simp [fdhCvG₄])
    fun st o ĩ ι xs b _ s hs => by
      by_cases hb : b = fdhCvOT₄ P
      · subst hb
        rw [Body.replaceEq_self]
        exact fdhCvOT₄_sim ρ ι s fun x hx w hw => hs x hx w (Or.inl hw)
      · rw [Body.replaceEq_of_ne hb]
        rfl
  have h := indist_of_gameE ρ (fdhCvEnc P qH qS) fdhCvYieldX
    (Body.replaceEq (fdhCvOT₄ P) (fdhCvOT₄Y P)) (Pkg.wfB_sound _ (fdhCvG₄_wfB P qH qS))
    (by rw [hT]; exact Pkg.wfB_sound _ (fdhCvG₄Y_wfB P qH qS)) (fdhCvG₄_argsSized P qH qS)
    (fdhCvG₄_yieldLocB P qH qS) (by rw [hT]; exact fdhCvG₄Y_locB P qH qS) rfl hmid
  rwa [hT] at h

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH
