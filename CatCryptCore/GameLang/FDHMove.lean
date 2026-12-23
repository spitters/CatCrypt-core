/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.FDHMerge
public import CatCryptCore.GameLang.Eagerize

/-!
# FDH game 5 to game 6: `move all binders`

CryptoVerif's instruction `move all binders` from game 5 to game 6 of the trace of `fdh.ocv` removes
the assignments `9 <- cst_bitstring` of `OH` and `11 <- cst_bitstring` of `OS`, which nothing reads,
and moves the assignment `18 <- f(pk, s)` of `OT` into the first branch of the `find` that follows
it, the only branch that reads it. The checker's `moveDownE` moves a binder into the branches of an
`if` only; the three variables are call-local in both games (`Body.locB`), so the games are
compared through the games erasing them (`indist_of_gameE`, core `Pass/Erase.lean`):

* the bodies of `OH` and `OS` without their first assignment run alike from memories that agree
  outside the erased variables (`sim_erase_of_agree`);
* the `find` of `OT` reads no `18`, so it draws alike before and after the assignment; in the first
  branch the assignment and the write of the index variable commute (`fdhCvOT₅_sim`).

`dropDead [9, 11]` of the checker removes the two dead assignments at the closed instance
(`fdhCvG₅_dropDead`).

## Main results

* `fdhCvOH₆`, `fdhCvOS₆`, `fdhCvOH₅`, `fdhCvOS₅`, `fdhCvOT₅` — the bodies of `OH`, `OS` and `OT`.
* `fdhCvMoveX`, `fdhCvMoveT`, `fdhCvG₅_mapBody` — the erased variables, the map of bodies and game 6
  as game 5 with its bodies mapped.
* `fdhCvG₅_dropDead` — `dropDead` of the two dead assignments at the closed instance.
* `fdhCvOH₅_sim`, `fdhCvOS₅_sim`, `fdhCvOT₅_sim` — the bodies of `OH`, `OS` and `OT` in games 5 and
  6 simulate each other up to the erased variables.
* `fdhCvG₅_indist_G₆` — games 5 and 6 realize each other with bound `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.UCTransparent

variable (P : FdhCvPrims)

/-- The body of `OH` in game 6: the hash value of the message, looked up by `find` over the
arguments of `OH` and of `OS`, or drawn. -/
def fdhCvOH₆ : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  (.find
    (.cons
       [(13, 0)]
       [(14, [.var 13 [.idx 0]]), (2, [.var 13 [.idx 0]])]
       (.app FdhCvFn.eq_bitstring [.var 2 [.idx 0], .var 2 [.var 13 [.idx 0]]])
       (.ret [.var 14 [.var 13 [.idx 0]]] 2)
       (.cons
          [(10, 1)]
          [(12, [.var 10 [.idx 0]]), (3, [.var 10 [.idx 0]])]
          (.app FdhCvFn.eq_bitstring [.var 2 [.idx 0], .var 3 [.var 10 [.idx 0]]])
          (.ret [.var 12 [.var 10 [.idx 0]]] 2)
          .nil))
    (.sample 14 FdhCvTy.D (.ret [.var 14 [.idx 0]] 2)))

/-- The body of `OS` in game 6: the inverse of the hash value of the message, looked up by `find`
over the arguments of `OH` and of `OS`, or drawn. -/
def fdhCvOS₆ : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  (.find
    (.cons
       [(16, 0)]
       [(14, [.var 16 [.idx 1]]), (2, [.var 16 [.idx 1]])]
       (.app FdhCvFn.eq_bitstring [.var 3 [.idx 1], .var 2 [.var 16 [.idx 1]]])
       (.ret [.app FdhCvFn.invf [.var 4 [], .var 14 [.var 16 [.idx 1]]]] 3)
       (.cons
          [(15, 1)]
          [(12, [.var 15 [.idx 1]]), (3, [.var 15 [.idx 1]])]
          (.app FdhCvFn.eq_bitstring [.var 3 [.idx 1], .var 3 [.var 15 [.idx 1]]])
          (.ret [.app FdhCvFn.invf [.var 4 [], .var 12 [.var 15 [.idx 1]]]] 3)
          .nil))
    (.sample 12 FdhCvTy.D
       (.ret [.app FdhCvFn.invf [.var 4 [], .var 12 [.idx 1]]] 3)))

/-- The body of `OH` in game 5: the dead assignment `9 <- cst_bitstring` before the body of
game 6. -/
def fdhCvOH₅ : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .assign 9 (.app FdhCvFn.cst_bitstring []) (fdhCvOH₆ P)

/-- The body of `OS` in game 5: the dead assignment `11 <- cst_bitstring` before the body of
game 6. -/
def fdhCvOS₅ : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .assign 11 (.app FdhCvFn.cst_bitstring []) (fdhCvOS₆ P)

/-- The body of `OT` in game 5: `18 <- f(pk, s)` before the `find`. -/
def fdhCvOT₅ : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .assign 18 (.app FdhCvFn.f [.var 8 [], .var 6 []])
    (.find
      (.cons
         [(20, 0)]
         [(14, [.var 20 []]), (2, [.var 20 []])]
         (.app FdhCvFn.eq_bitstring [.var 5 [], .var 2 [.var 20 []]])
         (fdhCvOTTest P)
         (.cons
            [(19, 1)]
            [(12, [.var 19 []]), (3, [.var 19 []])]
            (.app FdhCvFn.eq_bitstring [.var 5 [], .var 3 [.var 19 []]])
            .yield
            .nil))
      .yield)

/-- The variables the comparison of games 5 and 6 erases. -/
def fdhCvMoveX : List Var := [9, 11, 18]

/-- The map of bodies from game 5 to game 6: the bodies of `OH`, `OS` and `OT` replaced. -/
noncomputable def fdhCvMoveT (b : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P))) :
    Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  Body.replaceEq (fdhCvOH₅ P) (fdhCvOH₆ P) (Body.replaceEq (fdhCvOS₅ P) (fdhCvOS₆ P)
    (Body.replaceEq (fdhCvOT₅ P) (fdhCvOT₆ P) b))

/-- **Game 6 is game 5 with its bodies mapped.** -/
theorem fdhCvG₅_mapBody (qH qS : ℕ) :
    (fdhCvG₅ P qH qS).mapBody (fdhCvMoveT P) = fdhCvG₆ P qH qS := by
  simp [fdhCvG₅, fdhCvG₆, Pkg.mapBody, OSet.mapBody, fdhCvMoveT, Body.replaceEq, fdhCvOH₅,
    fdhCvOH₆, fdhCvOS₅, fdhCvOS₆, fdhCvOT₅, fdhCvOT₆, fdhCvOTBr₁, fdhCvOTTest]

/-- **`dropDead` removes the dead assignments `9` and `11` of game 5**, at the closed instance:
the result is game 6 with the body of `OT` of game 5. -/
theorem fdhCvG₅_dropDead : dropDead [9, 11] (fdhCvG₅ fdhCvPrims₀ 0 0) =
    some ((fdhCvG₆ fdhCvPrims₀ 0 0).mapBody
      (Body.replaceEq (fdhCvOT₆ fdhCvPrims₀) (fdhCvOT₅ fdhCvPrims₀))) := by
  decide +kernel

/-- The erased variables are call-local in game 5. -/
theorem fdhCvG₅_locB (qH qS : ℕ) : (fdhCvG₅ P qH qS).locB fdhCvMoveX = true := rfl

/-- The erased variables are call-local in game 6. -/
theorem fdhCvG₆_moveLocB (qH qS : ℕ) : (fdhCvG₆ P qH qS).locB fdhCvMoveX = true := rfl

/-! ## The bodies after erasure -/

variable {P}

/-- A write of erased variables keeps an agreement outside them. -/
theorem fdhCvMove_agree_write (m : Mem (fdhCvSig P)) (ĩ : List ℕ)
    (bs : List (Var × Val (fdhCvSig P))) (hbs : ∀ b ∈ bs, b.1 ∈ fdhCvMoveX) :
    Mem.AgreeOn (fun y => y ∉ fdhCvMoveX) (m.write ĩ bs) m :=
  ⟨fun y hy => Mem.write_arr_eq_of_not_mem ĩ y bs m fun hm => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
      exact hy (hbs b hb),
    Mem.write_cell m ĩ bs, Mem.write_tbl m ĩ bs⟩

/-- Writes of variables a term does not read keep its values. -/
theorem fdhCvMove_evalList_write (m : Mem (fdhCvSig P)) (ι : IdxEnv) (ĩ : List ℕ)
    (ts : List (Exp (fdhCvSig P))) :
    ∀ bs : List (Var × Val (fdhCvSig P)), (∀ b ∈ bs, Exp.occursList b.1 ts = false) →
      Exp.evalList ((m.write ĩ bs).env ι) ts = Exp.evalList (m.env ι) ts := by
  intro bs
  induction bs generalizing m with
  | nil => intro _; rfl
  | cons b bs ih =>
    intro h
    rw [Mem.write_cons, ih _ fun b' hb' => h b' (by simp [hb'])]
    exact Exp.evalList_write_other m ι ĩ b.1 b.2 ts (h b (by simp))

/-- The body of `OH` in game 5 runs as that of game 6, up to the erased variables. -/
theorem fdhCvOH₅_sim (ρ : ParamVal) (ι : IdxEnv) (s : HSt (fdhCvSig P)) :
    Sim ρ (Mem.erase fdhCvMoveX) (Mem.erase fdhCvMoveX) ((fdhCvOH₅ P).lower ρ ι)
      ((fdhCvOH₆ P).lower ρ ι) s s := by
  simp only [fdhCvOH₅, Body.lower]
  refine sim_readL (sim_writeL (sim_erase_of_agree fdhCvMoveX ι _ (fun x hx => ?_)
    (fdhCvMove_agree_write _ _ _ (by simp [fdhCvMoveX])) rfl))
  simp only [fdhCvMoveX, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> rfl

/-- The body of `OS` in game 5 runs as that of game 6, up to the erased variables. -/
theorem fdhCvOS₅_sim (ρ : ParamVal) (ι : IdxEnv) (s : HSt (fdhCvSig P)) :
    Sim ρ (Mem.erase fdhCvMoveX) (Mem.erase fdhCvMoveX) ((fdhCvOS₅ P).lower ρ ι)
      ((fdhCvOS₆ P).lower ρ ι) s s := by
  simp only [fdhCvOS₅, Body.lower]
  refine sim_readL (sim_writeL (sim_erase_of_agree fdhCvMoveX ι _ (fun x hx => ?_)
    (fdhCvMove_agree_write _ _ _ (by simp [fdhCvMoveX])) rfl))
  simp only [fdhCvMoveX, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> rfl

/-- **Moving `18 <- f(pk, s)` into the first branch**: the bodies of `OT` in games 5 and 6
simulate each other up to the erased variables. The `find` reads no `18`, so it draws alike
before and after the assignment; in the first branch the assignment and the write of the index
variable commute, and the other branches do not read `18`. -/
theorem fdhCvOT₅_sim (ρ : ParamVal) (ι : IdxEnv) (s : HSt (fdhCvSig P)) :
    Sim ρ (Mem.erase fdhCvMoveX) (Mem.erase fdhCvMoveX) ((fdhCvOT₅ P).lower ρ ι)
      ((fdhCvOT₆ P).lower ρ ι) s s := by
  simp only [fdhCvOT₅, fdhCvOT₆, fdhCvOTBr₁, Body.lower]
  refine sim_readL (sim_writeL ?_)
  generalize hv : (Exp.evalList (s.1.env ι) [Exp.app FdhCvFn.f [Exp.var 8 [], Exp.var 6 []]]).headD
    (fdhCvSig P).dfltVal = v
  have hag : Mem.AgreeOn (fun y => y ∉ ([18] : List Var)) (s.1.write ι.vals [(18, v)]) s.1 :=
    ⟨fun y hy => Mem.write_arr_eq_of_not_mem ι.vals y _ s.1 (by simpa using hy),
      Mem.write_cell _ _ _, Mem.write_tbl _ _ _⟩
  refine sim_find ?_ fun r _ => ?_
  · refine (FindQ.dist_congr hag ρ _ ι fun br hbr x hx => ?_).symm
    simp only [Branches.query, List.mem_cons, List.not_mem_nil, or_false] at hbr
    rcases hbr with rfl | rfl <;>
      simp [Exp.occurs, Exp.occursList] at hx ⊢ <;> rintro rfl <;> revert hx <;> decide
  · have h18 : ∀ b ∈ [(18, v)], b.1 ∈ fdhCvMoveX := by simp [fdhCvMoveX]
    cases r with
    | none => exact sim_pure _ (Mem.erase_write_of_mem _ _ _ _ h18) rfl
    | some jv =>
      obtain ⟨_ | _ | j, vs⟩ := jv
      · simp only [Branches.vars, Branches.query, List.getElem?_cons_zero, Option.map_some,
          Option.getD_some, Branches.lowerAt, Body.lower]
        refine sim_write (sim_readR ρ (sim_writeR ρ ?_))
        have hfb : ∀ b ∈ findBind (S := fdhCvSig P) [(20, 0)] vs, b.1 = 20 := fun b hb => by
          obtain ⟨u, hu, hbu⟩ := mem_findBind hb
          simp only [List.mem_singleton] at hu
          rw [hbu, hu]
        dsimp only
        rw [fdhCvMove_evalList_write s.1 ι ι.vals _ _ fun b hb => by rw [hfb b hb]; rfl, hv,
          Mem.write_comm ι.vals [(18, v)] _ s.1 fun a ha b hb => by
            simp only [List.mem_singleton] at ha
            rw [ha, hfb b hb]
            change (18 : Var) ≠ 20
            decide]
        rfl
      · simp only [Branches.vars, Branches.query, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.map_some, Option.getD_some]
        refine sim_write (sim_pure _ ?_ rfl)
        have hfb : ∀ b ∈ findBind (S := fdhCvSig P) [(19, 1)] vs, b.1 = 19 := fun b hb => by
          obtain ⟨u, hu, hbu⟩ := mem_findBind hb
          simp only [List.mem_singleton] at hu
          rw [hbu, hu]
        dsimp only
        rw [Mem.write_comm ι.vals [(18, v)] _ s.1 fun a ha b hb => by
            simp only [List.mem_singleton] at ha
            rw [ha, hfb b hb]
            change (18 : Var) ≠ 19
            decide, Mem.erase_write_of_mem _ _ _ _ h18]
      · exact sim_write (sim_pure _ (Mem.erase_write_of_mem _ _ _ _ h18) rfl)

/-! ## Games 5 and 6 -/

variable (P)

/-- The map of bodies at the body of `OH` in game 5. -/
theorem fdhCvMoveT_OH : fdhCvMoveT P (fdhCvOH₅ P) = fdhCvOH₆ P := by
  simp [fdhCvMoveT, Body.replaceEq, fdhCvOH₅, fdhCvOS₅, fdhCvOT₅]

/-- The map of bodies at the body of `OS` in game 5. -/
theorem fdhCvMoveT_OS : fdhCvMoveT P (fdhCvOS₅ P) = fdhCvOS₆ P := by
  simp [fdhCvMoveT, Body.replaceEq, fdhCvOH₅, fdhCvOS₅, fdhCvOT₅, fdhCvOS₆]

/-- The map of bodies at the body of `OT` in game 5. -/
theorem fdhCvMoveT_OT : fdhCvMoveT P (fdhCvOT₅ P) = fdhCvOT₆ P := by
  simp [fdhCvMoveT, Body.replaceEq, fdhCvOH₅, fdhCvOS₅, fdhCvOT₅, fdhCvOT₆]

/-- The encodings of the interface give each declaration of game 5 its arguments. -/
theorem fdhCvG₅_argsSized (qH qS : ℕ) : (fdhCvEnc P qH qS).ArgsSized (fdhCvG₅ P qH qS) := by
  intro o xs b h a
  simp only [Pkg.decls, OSet.decls, fdhCvG₅, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> simp [fdhCvEnc]

/-- **Games 5 and 6 of the FDH trace realize each other with bound `0`**: CryptoVerif's
`move all binders`, through the games erasing `9`, `11` and `18` (`indist_of_gameE`), where the
bodies of `OH`, `OS` and `OT` simulate each other and every other body is unchanged. -/
theorem fdhCvG₅_indist_G₆ (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₅ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₆ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0 := by
  have hT := fdhCvG₅_mapBody P qH qS
  have hmid := Pkg.indist_gameE_same ρ (fdhCvEnc P qH qS) (fdhCvG₅ P qH qS) (fdhCvMoveT P)
    fdhCvMoveX (by simp [fdhCvG₅]) fun st o ĩ ι xs b _ s _ => by
      by_cases h1 : b = fdhCvOH₅ P
      · subst h1
        rw [fdhCvMoveT_OH]
        exact fdhCvOH₅_sim ρ ι s
      by_cases h2 : b = fdhCvOS₅ P
      · subst h2
        rw [fdhCvMoveT_OS]
        exact fdhCvOS₅_sim ρ ι s
      by_cases h3 : b = fdhCvOT₅ P
      · subst h3
        rw [fdhCvMoveT_OT]
        exact fdhCvOT₅_sim ρ ι s
      rw [show fdhCvMoveT P b = b by
        simp only [fdhCvMoveT, Body.replaceEq_of_ne h1, Body.replaceEq_of_ne h2,
          Body.replaceEq_of_ne h3]]
      rfl
  have h := indist_of_gameE ρ (fdhCvEnc P qH qS) fdhCvMoveX (fdhCvMoveT P)
    (Pkg.wfB_sound _ (fdhCvG₅_wfB P qH qS))
    (by rw [hT]; exact Pkg.wfB_sound _ (fdhCvG₆_wfB P qH qS))
    (fdhCvG₅_argsSized P qH qS) (fdhCvG₅_locB P qH qS)
    (by rw [hT]; exact fdhCvG₆_moveLocB P qH qS)
    rfl hmid
  rwa [hT] at h

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH
