/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.FDHDefShrink
public import CatCryptCore.GameLang.Pass.DrawBij

/-!
# FDH game 3 to game 4: `remove assignments of findcond`

CryptoVerif's instruction `remove assignments of findcond` from game 3 to game 4 of the trace of
`fdh.ocv` removes the assignment `17 <- 5` of `OT`, reading `5` in its place, and replaces the reads
`9[u]` and `11[u]` of the finds by `2[u]` and `3[u]`, the arguments of `OH` and `OS` that `9` and
`11` copy, keeping the definitions of `9` and `11` with a constant value. The checker refuses both:
`inlineLocal 17` does not inline into conditions of finds, and no pass replaces reads at other
indices by an invariant over the arrays.

The first part goes through the games erasing `17` and `5` (`indist_of_gameE`): the finds of
`OT` compare `17[]` and `5[]` alike (`fdhCvRm17_holds`), at a memory where the erased variables are
undefined outside the current indices.

The second part is a simulation under the memory map replacing the values of `9` and `11` by the
constant (`fdhCvCstMap`, by `mapArr`), on the states of an invariant over the arrays: a defined
`9[w]` is the argument `2[w]` it copies and a defined `11[w]` is `3[w]` (`fdhCvValInv`). Every call
keeps the invariant (`fdhCvG₃R_keep`, from the indices of the instances, `fdhCvG₃R_inst`, and the
copy of the argument, `fdhCvG₃R_callProg_copy`). On it the finds of the two games hold at the same
candidates (`fdhCvCst_holds`), and the code that neither reads nor writes `9` and `11` runs alike
under the map (`fdhCvCstMap_sim`).

## Main results

* `sim_erase_of_agree_sub`, `Prog.safe_arr_inv` — a body without `X` runs alike up to `Y ⊇ X`;
  the writes of a program keep an invariant of the arrays.
* `fdhCvOT₃`, `fdhCvOT₃R`, `fdhCvG₃R`, `fdhCvG₃_mapBody` — game 3 without `17 <- 5`.
* `fdhCvRm17_holds`, `fdhCvOT₃_sim`, `fdhCvG₃_indist_G₃R` — the removal of `17 <- 5`.
* `fdhCvG₃R_inst`, `fdhCvG₃R_callProg_copy`, `fdhCvValInv`, `fdhCvG₃R_keep` — the instances, the
  invariant and its preservation.
* `fdhCvCstMap`, `fdhCvCstMap_memH`, `fdhCvCstMap_sim`, `fdhCvCst_holds` — the memory map, its
  simulation and the finds.
* `fdhCvOH₃_sim`, `fdhCvOS₃_sim`, `fdhCvOT₃R_sim`, `fdhCvCstT`, `fdhCvG₃R_mapBody`,
  `fdhCvG₃R_indist_G₄` — the second part.
* `fdhCvG₃_indist_G₄` — games 3 and 4 realize each other with bound `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig}

/-- **A body without the variables `X` runs alike, up to `Y ⊇ X`, from memories that agree outside
`X`.** -/
theorem sim_erase_of_agree_sub (ρ : ParamVal) (X Y : List Var) (hXY : ∀ x ∈ X, x ∈ Y)
    (ι : IdxEnv) (k : Body S (ImpSig.empty S)) (hk : ∀ x ∈ X, k.occurs x = false)
    {sL sR : HSt S} (ha : Mem.AgreeOn (fun y => y ∉ X) sL.1 sR.1) (he : sL.2 = sR.2) :
    Sim ρ (Mem.erase Y) (Mem.erase Y) (k.lower ρ ι) (k.lower ρ ι) sL sR := by
  have hr := Body.run_congr ρ k ι (· ∉ X) (fun x hx hxX => by simp [hk x hxX] at hx) sL sR
    ⟨ha, he⟩
  have hE : ∀ a b : Out S × HSt S,
      (a.1 = b.1 ∧ (Mem.AgreeOn (· ∉ X) a.2.1 b.2.1 ∧ a.2.2 = b.2.2)) →
      (a.1, a.2.1.erase Y, a.2.2) = (b.1, b.2.1.erase Y, b.2.2) := by
    rintro a b ⟨h1, ⟨h2a, h2b, h2c⟩, h3⟩
    rw [h1, h3, Mem.erase_eq_of_agree ⟨fun y hy => h2a y fun hyX => hy (hXY y hyX), h2b, h2c⟩]
  have := OracleAdv.Rel.run_map_eq (noOracle Unit) hE hr ()
  have e : ∀ p : PMF ((Out S × HSt S) × Unit),
      p.map (fun r => (r.1.1, r.1.2.1.erase Y, r.1.2.2)) =
        (p.map fun x => ((x.1.1, x.1.2.1.erase Y, x.1.2.2), x.2)).map Prod.fst := fun p => by
    rw [PMF.map_comp]
    rfl
  unfold Sim runL
  rw [e, e, this]


/-- **An invariant of the arrays kept by the writes of a program.** A program writing only at `ĩ`
and only variables of `X` keeps a property of the arrays that every such write keeps. -/
theorem Prog.safe_arr_inv {Imp : ImpSig S} {α : Type} (ρ : ParamVal) (ĩ : List ℕ) (X : List Var)
    (Q : (Var → List ℕ → Option (Val S)) → Prop)
    (hQ : ∀ (m : Mem S) (bs : List (Var × Val S)), (∀ b ∈ bs, b.1 ∈ X) → Q m.arr →
      Q (m.write ĩ bs).arr) :
    ∀ (p : Prog S Imp α) (s : HSt S),
      Prog.Safe (memH ρ) (fun op _ => op.WritesIn ĩ X) (fun _ _ => True) p s → Q s.1.arr →
      Prog.Safe (memH ρ) (fun _ _ => True) (fun _ s' => Q s'.1.arr) p s
  | .pure _, _, _, hq => hq
  | .liftBind op k, s, hw, hq => ⟨trivial, fun r hr =>
      Prog.safe_arr_inv ρ ĩ X Q hQ (k r.1) r.2 (hw.2 r hr) (by
        obtain ⟨bs, hbs, e⟩ := memH_arr ρ hr hw.1
        rw [e]
        exact hQ _ _ hbs hq)⟩

end CatCrypt.GameLang

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.UCTransparent

variable (P : FdhCvPrims)

/-- The variables the removal of `17 <- 5` erases: `17` and the message argument `5` of `OT`. -/
def fdhCvRm17X : List Var := [17, 5]

/-- The body of `OT` in game 3 after its first assignment, with the message read as `m`. -/
def fdhCvOT₃With (m : Exp (fdhCvSig P)) : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .assign 18 (.app FdhCvFn.f [.var 8 [], .var 6 []])
    (.find
      (.cons [(20, 0)] [(9, [.var 20 []]), (14, [.var 20 []])]
        (.app FdhCvFn.eq_bitstring [m, .var 9 [.var 20 []]])
        (fdhCvOTTest P)
        (.cons [(19, 1)] [(11, [.var 19 []]), (12, [.var 19 []])]
          (.app FdhCvFn.eq_bitstring [m, .var 11 [.var 19 []]])
          (fdhCvOT₄Test₂ P) .nil))
      .yield)

/-- The body of `OT` in game 3: `17 <- 5`, then the finds compare `17` with the messages. -/
def fdhCvOT₃ : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  .assign 17 (.var 5 []) (fdhCvOT₃With P (.var 17 []))

/-- The body of `OT` in game 3 without `17 <- 5`: the finds compare `5` with the messages. -/
def fdhCvOT₃R : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) := fdhCvOT₃With P (.var 5 [])

/-- The body of `OH` in game 3: `9 <- 2[i]`, then a find comparing `9[i]` with the messages. -/
def fdhCvOH₃ : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  (.assign 9
    (.var 2 [.idx 0])
    (.find
       (.cons
          [(13, 0)]
          [(9, [.var 13 [.idx 0]]), (14, [.var 13 [.idx 0]])]
          (.app FdhCvFn.eq_bitstring [.var 9 [.idx 0], .var 9 [.var 13 [.idx 0]]])
          (.ret [.var 14 [.var 13 [.idx 0]]] 2)
          (.cons
             [(10, 1)]
             [(11, [.var 10 [.idx 0]]), (12, [.var 10 [.idx 0]])]
             (.app FdhCvFn.eq_bitstring
                [.var 9 [.idx 0], .var 11 [.var 10 [.idx 0]]])
             (.ret [.var 12 [.var 10 [.idx 0]]] 2)
             .nil))
       (.sample 14 FdhCvTy.D (.ret [.var 14 [.idx 0]] 2))))

/-- The body of `OS` in game 3: `11 <- 3[i]`, then a find comparing `11[i]` with the messages. -/
def fdhCvOS₃ : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  (.assign 11
    (.var 3 [.idx 1])
    (.find
       (.cons
          [(16, 0)]
          [(9, [.var 16 [.idx 1]]), (14, [.var 16 [.idx 1]])]
          (.app FdhCvFn.eq_bitstring [.var 11 [.idx 1], .var 9 [.var 16 [.idx 1]]])
          (.ret [.app FdhCvFn.invf [.var 4 [], .var 14 [.var 16 [.idx 1]]]] 3)
          (.cons
             [(15, 1)]
             [(11, [.var 15 [.idx 1]]), (12, [.var 15 [.idx 1]])]
             (.app FdhCvFn.eq_bitstring
                [.var 11 [.idx 1], .var 11 [.var 15 [.idx 1]]])
             (.ret [.app FdhCvFn.invf [.var 4 [], .var 12 [.var 15 [.idx 1]]]] 3)
             .nil))
       (.sample 12 FdhCvTy.D
          (.ret [.app FdhCvFn.invf [.var 4 [], .var 12 [.idx 1]]] 3))))

/-- The oracles `OH` and `OS` of game 3. -/
def fdhCvOHOS₃ (qH qS : ℕ) :
    OSet (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) (fdhCvIface P qH qS) :=
  .par (.repl 0 0 (.decl FdhCvOrc.OH [(2, FdhCvTy.bitstring)] (fdhCvOH₃ P)))
    (.repl 1 1 (.decl FdhCvOrc.OS [(3, FdhCvTy.bitstring)] (fdhCvOS₃ P)))

/-- Game 3 without the assignment `17 <- 5` of `OT`. -/
def fdhCvG₃R (qH qS : ℕ) : Game (fdhCvSig P) (fdhCvIface P qH qS) where
  init := []
  cells := []
  oracles := (fdhCvG₃ P qH qS).oracles
  sites :=
    [(1, .par (fdhCvOHOS₃ P qH qS)
      (.decl FdhCvOrc.OT [(5, FdhCvTy.bitstring), (6, FdhCvTy.D)] (fdhCvOT₃R P)))]

/-- **Game 3 without `17 <- 5` is game 3 with the body of `OT` replaced.** -/
theorem fdhCvG₃_mapBody (qH qS : ℕ) :
    (fdhCvG₃ P qH qS).mapBody (Body.replaceEq (fdhCvOT₃ P) (fdhCvOT₃R P)) =
      fdhCvG₃R P qH qS := by
  simp [fdhCvG₃, fdhCvG₃R, fdhCvOHOS₃, fdhCvOH₃, fdhCvOS₃, Pkg.mapBody, OSet.mapBody,
    Body.replaceEq, fdhCvOT₃, fdhCvOT₃R, fdhCvOT₃With, fdhCvOTTest, fdhCvOT₄Test₂]

/-- Game 3 without `17 <- 5` is well formed. -/
theorem fdhCvG₃R_wfB (qH qS : ℕ) : (fdhCvG₃R P qH qS).wfB = true := by
  wfB_closed (fdhCvG₃R fdhCvPrims₀ 0 0) via fdhCvSigMap P, (fun o : FdhCvOrc => o)

/-- The erased variables are call-local in game 3. -/
theorem fdhCvG₃_rm17LocB (qH qS : ℕ) : (fdhCvG₃ P qH qS).locB fdhCvRm17X = true := rfl

/-- The erased variables are call-local in game 3 without `17 <- 5`. -/
theorem fdhCvG₃R_locB (qH qS : ℕ) : (fdhCvG₃R P qH qS).locB fdhCvRm17X = true := rfl

/-! ## The removal of `17 <- 5` -/

section Rm17

variable {P}

/-- **The message read as `17` or as `5`**: after `17 <- 5[]`, at a memory where the erased
variables are undefined outside the current indices (`5` only at them, `17` nowhere), a branch
condition comparing `17[]` with `a[u[]]` holds where the one comparing `5[]` holds. -/
theorem fdhCvRm17_holds {m : Mem (fdhCvSig P)} {ι : IdxEnv}
    (hm : ∀ x ∈ fdhCvRm17X, ∀ w, (w ≠ ι.vals ∨ x ∉ ([5, 6] : List Var)) → m.arr x w = none)
    (w₁₈ : Val (fdhCvSig P)) (u a b : Var) (p : ParamId)
    (hu : u ≠ 17 ∧ u ≠ 18 ∧ u ≠ 5) (ha : a ≠ 17 ∧ a ≠ 18 ∧ a ≠ 5 ∧ a ≠ u)
    (hb : b ≠ 17 ∧ b ≠ 18 ∧ b ≠ 5 ∧ b ≠ u) (vs : List ℕ) :
    FindBr.holds ((m.write ι.vals [(17, (Exp.evalList (m.env ι) [.var 5 []]).headD
        (fdhCvSig P).dfltVal)]).write ι.vals [(18, w₁₈)]) ι
      ([(u, p)], [(a, [.var u []]), (b, [.var u []])],
        .app FdhCvFn.eq_bitstring [.var 17 [], .var a [.var u []]]) vs =
    FindBr.holds (m.write ι.vals [(18, w₁₈)]) ι
      ([(u, p)], [(a, [.var u []]), (b, [.var u []])],
        .app FdhCvFn.eq_bitstring [.var 5 [], .var a [.var u []]]) vs := by
  simp only [FindBr.holds, findBind, Exp.eval, Exp.evalList, Mem.env, List.map_nil,
    List.all_cons, List.all_nil, Bool.and_true, List.headD_cons]
  generalize hB : List.map (fun uv => (uv.1.1, (fdhCvSig P).idxVal uv.2)) ([(u, p)].zip vs) = bs
  have hbs : ∀ q ∈ bs, q.1 = u := fun q hq => by
    rw [← hB] at hq
    obtain ⟨uv, huv, rfl⟩ := List.mem_map.1 hq
    have := (List.of_mem_zip huv).1
    simp only [List.mem_singleton] at this
    simp [this]
  have hnw : ∀ y, y ≠ u → ∀ m' : Mem (fdhCvSig P), (m'.write ι.vals bs).arr y = m'.arr y :=
    fun y hy m' => Mem.write_arr_eq_of_not_mem _ _ _ _ fun h => by
      obtain ⟨q, hq, e⟩ := List.mem_map.1 h
      exact hy (e ▸ hbs q hq)
  have h1 : ∀ y, y ≠ 17 → (((m.write ι.vals [(17, (m.arr 5 []).getD (fdhCvSig P).dfltVal)]).write
      ι.vals [(18, w₁₈)]).write ι.vals bs).arr y = ((m.write ι.vals [(18, w₁₈)]).write ι.vals
        bs).arr y := fun y hy =>
    Mem.write_arr_congr_at _ _ _ _ _ (Mem.write_arr_congr_at _ _ _ _ _
      (Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using hy)))
  have h17 : ((((m.write ι.vals [(17, (m.arr 5 []).getD (fdhCvSig P).dfltVal)]).write
      ι.vals [(18, w₁₈)]).write ι.vals bs).arr 17 []).getD (fdhCvSig P).dfltVal =
      ((((m.write ι.vals [(18, w₁₈)]).write ι.vals bs).arr 5 []).getD (fdhCvSig P).dfltVal) := by
    rw [hnw 17 (Ne.symm hu.1), hnw 5 (Ne.symm hu.2.2),
      Mem.write_arr_eq_of_not_mem _ 17 _ _ (by simp),
      Mem.write_arr_eq_of_not_mem _ 5 _ _ (by simp)]
    by_cases h0 : ι.vals = []
    · rw [h0]
      simp [Mem.write]
    · have h0' : ([] : List ℕ) ≠ ι.vals := Ne.symm h0
      simp only [Mem.write, Function.update_self, Function.update_of_ne h0']
      rw [hm 17 (by simp [fdhCvRm17X]) [] (Or.inr (by simp)),
        hm 5 (by simp [fdhCvRm17X]) [] (Or.inl h0')]
  generalize (((m.write ι.vals [(17, (m.arr 5 []).getD (fdhCvSig P).dfltVal)]).write
      ι.vals [(18, w₁₈)]).write ι.vals bs) = L at h1 h17 ⊢
  generalize ((m.write ι.vals [(18, w₁₈)]).write ι.vals bs) = R at h1 h17 ⊢
  rw [h17, h1 a ha.1, h1 b hb.1, h1 u hu.1]

/-- Memories after the same write agree outside `17` when they did. -/
theorem fdhCvRm17_agree_write {m m' : Mem (fdhCvSig P)}
    (h : Mem.AgreeOn (fun y => y ∉ ([17] : List Var)) m m') (ĩ : List ℕ)
    (bs : List (Var × Val (fdhCvSig P))) :
    Mem.AgreeOn (fun y => y ∉ ([17] : List Var)) (m.write ĩ bs) (m'.write ĩ bs) :=
  ⟨fun y hy => Mem.write_arr_congr_at _ _ _ _ _ (h.1 y hy), by simp [h.2.1], by
    rw [Mem.write_tbl, Mem.write_tbl]
    exact h.2.2⟩

/-- **Removing `17 <- 5`**: the bodies of `OT` in game 3 and without the assignment simulate each
other up to the erased variables, from a memory where they are undefined outside the current
indices: the finds draw alike (`fdhCvRm17_holds`), and the rest runs alike from memories that agree
outside `17`. -/
theorem fdhCvOT₃_sim (ρ : ParamVal) (ι : IdxEnv) (s : HSt (fdhCvSig P))
    (hs : ∀ x ∈ fdhCvRm17X, ∀ w, (w ≠ ι.vals ∨ x ∉ ([5, 6] : List Var)) → s.1.arr x w = none) :
    Sim ρ (Mem.erase fdhCvRm17X) (Mem.erase fdhCvRm17X) ((fdhCvOT₃ P).lower ρ ι)
      ((fdhCvOT₃R P).lower ρ ι) s s := by
  simp only [fdhCvOT₃, fdhCvOT₃R, fdhCvOT₃With, Body.lower]
  refine sim_readL (sim_writeL (sim_read ?_ (sim_write ?_)))
  · exact (Exp.evalList_write_other _ _ _ _ _ _ rfl).symm
  generalize hv' : (Exp.evalList (s.1.env ι) [Exp.var 5 []]).headD (fdhCvSig P).dfltVal = v
  generalize (Exp.evalList ((s.1.write ι.vals [(17, v)]).env ι)
    [Exp.app FdhCvFn.f [Exp.var 8 [], Exp.var 6 []]]).headD (fdhCvSig P).dfltVal = w
  have hag : Mem.AgreeOn (fun y => y ∉ ([17] : List Var))
      ((s.1.write ι.vals [(17, v)]).write ι.vals [(18, w)]) (s.1.write ι.vals [(18, w)]) :=
    fdhCvRm17_agree_write ⟨fun y hy => Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using hy),
      by simp, Mem.write_tbl _ _ _⟩ _ _
  have hv : v = (Exp.evalList (s.1.env ι) [Exp.var 5 []]).headD (fdhCvSig P).dfltVal := hv'.symm
  refine sim_find ?_ fun r _ => ?_
  · refine FindQ.dist_eq_of_holds ρ _ _ _ _ ι ?_ fun j br br' h₁ h₂ vs => ?_
    · rfl
    rcases j with _ | _ | j
    · simp only [Branches.query, List.getElem?_cons_zero, Option.some.injEq] at h₁ h₂
      subst h₁ h₂
      rw [hv]
      exact (fdhCvRm17_holds hs w 20 9 14 0 (by decide) (by decide) (by decide) vs).symm
    · simp only [Branches.query, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h₁ h₂
      subst h₁ h₂
      rw [hv]
      exact (fdhCvRm17_holds hs w 19 11 12 1 (by decide) (by decide) (by decide) vs).symm
    · simp [Branches.query] at h₁
  · rcases r with _ | ⟨_ | _ | j, vs⟩
    · exact sim_pure _ (Mem.erase_eq_of_agree ⟨fun y hy => hag.1 y (by
        simp only [fdhCvRm17X, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
        simpa using hy.1), hag.2.1, hag.2.2⟩) rfl
    · exact sim_write (sim_erase_of_agree_sub ρ [17] fdhCvRm17X (by simp [fdhCvRm17X]) ι _
        (by simp [fdhCvOTTest, Body.occurs, Branches.occurs, Exp.occurs, Exp.occursList])
        (fdhCvRm17_agree_write hag _ _) rfl)
    · exact sim_write (sim_erase_of_agree_sub ρ [17] fdhCvRm17X (by simp [fdhCvRm17X]) ι _
        (by simp [fdhCvOT₄Test₂, Body.occurs, Branches.occurs, Exp.occurs, Exp.occursList])
        (fdhCvRm17_agree_write hag _ _) rfl)
    · exact sim_write (sim_pure _ (Mem.erase_eq_of_agree ⟨fun y hy =>
        (fdhCvRm17_agree_write hag _ _).1 y (by
          simp only [fdhCvRm17X, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
          simpa using hy.1), by simp, by rw [Mem.write_tbl, Mem.write_tbl]; exact hag.2.2⟩)
        rfl)

end Rm17

/-- The encodings of the interface give each declaration of game 3 its arguments. -/
theorem fdhCvG₃_argsSized (qH qS : ℕ) : (fdhCvEnc P qH qS).ArgsSized (fdhCvG₃ P qH qS) := by
  intro o xs b h a
  simp only [Pkg.decls, OSet.decls, fdhCvG₃, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    simp [fdhCvEnc]

/-- **Game 3 and game 3 without `17 <- 5` realize each other with bound `0`**, through the games
erasing `17` and `5` (`indist_of_gameE`), where the bodies of `OT` simulate each other
(`fdhCvOT₃_sim`) and every other body is unchanged. -/
theorem fdhCvG₃_indist_G₃R (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₃ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₃R P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0 := by
  have hT := fdhCvG₃_mapBody P qH qS
  have hmid := Pkg.indist_gameE_same ρ (fdhCvEnc P qH qS) (fdhCvG₃ P qH qS)
    (Body.replaceEq (fdhCvOT₃ P) (fdhCvOT₃R P)) fdhCvRm17X (by simp [fdhCvG₃])
    fun st o ĩ ι xs b h s hs => by
      by_cases hb : b = fdhCvOT₃ P
      · subst hb
        rw [Body.replaceEq_self]
        have hxs := Pkg.inst?_mem_decls ρ _ h
        simp only [Pkg.decls, OSet.decls, fdhCvG₃, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
          or_false] at hxs
        have hxs' : xs = [(5, FdhCvTy.bitstring), (6, FdhCvTy.D)] := by
          rcases hxs with h' | h' | h' | h' <;> cases h'
          rfl
        subst hxs'
        exact fdhCvOT₃_sim ρ ι s fun x hx w hw => hs x hx w hw
      · rw [Body.replaceEq_of_ne hb]
        rfl
  have h := indist_of_gameE ρ (fdhCvEnc P qH qS) fdhCvRm17X
    (Body.replaceEq (fdhCvOT₃ P) (fdhCvOT₃R P)) (Pkg.wfB_sound _ (fdhCvG₃_wfB P qH qS))
    (by rw [hT]; exact Pkg.wfB_sound _ (fdhCvG₃R_wfB P qH qS)) (fdhCvG₃_argsSized P qH qS)
    (fdhCvG₃_rm17LocB P qH qS) (by rw [hT]; exact fdhCvG₃R_locB P qH qS) rfl hmid
  rwa [hT] at h

/-! ## The instances of game 3 without `17 <- 5` -/

/-- The return of `Ogen` makes the oracles `OH`, `OS` and `OT` available at no replication
index. -/
theorem fdhCvG₃R_siteCtx_cur (qH qS : ℕ) :
    ((fdhCvG₃R P qH qS).siteCtx 1).map Ctx.cur = some [] := rfl

variable {P} in
/-- **The instances of game 3 without `17 <- 5`**: at a state of the invariant of the
denotation, an instance of `Ogen` or of `OT` has no replication index, one of `OH` the index `0`
and one of `OS` the index `1`. -/
theorem fdhCvG₃R_inst (ρ : ParamVal) (qH qS : ℕ) {st : DenSt (fdhCvSig P)}
    (hst : (fdhCvG₃R P qH qS).DenInv st) {o : FdhCvOrc} {ĩ : List ℕ} {ι : IdxEnv}
    {xs : List (Var × (fdhCvSig P).Ty)} {b : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P))}
    (h : (fdhCvG₃R P qH qS).inst? ρ st.avail o ĩ = some (ι, xs, b)) :
    (o = .Ogen ∧ ι = [] ∧ xs = [] ∧ b = .sample 1 FdhCvTy.seed (.assign 8
      (.app FdhCvFn.pkgen [.var 1 []]) (.assign 4 (.app FdhCvFn.skgen [.var 1 []])
        (.ret [.var 8 []] 1)))) ∨
    (o = .OT ∧ ι = [] ∧ xs = [(5, FdhCvTy.bitstring), (6, FdhCvTy.D)] ∧ b = fdhCvOT₃R P) ∨
    (o = .OH ∧ ∃ v, ι = [(0, v)] ∧ xs = [(2, FdhCvTy.bitstring)] ∧ b = fdhCvOH₃ P) ∨
    (o = .OS ∧ ∃ v, ι = [(1, v)] ∧ xs = [(3, FdhCvTy.bitstring)] ∧ b = fdhCvOS₃ P) := by
  unfold Pkg.inst? at h
  obtain ⟨sp, -, hf⟩ := List.exists_of_findSome?_eq_some h
  simp only [Option.bind_eq_some_iff] at hf
  obtain ⟨ι0, hav, Q, hQ, hinst⟩ := hf
  rcases sp with ⟨_ | n, pre⟩
  · obtain rfl := hst.initAvail _ _ hav
    simp only [Pkg.oset?, Option.some.injEq] at hQ
    subst hQ
    simp [fdhCvG₃R, fdhCvG₃, OSet.inst?] at hinst
    obtain ⟨⟨rfl, -⟩, rfl, rfl, rfl⟩ := hinst
    exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨c, hc, hcur, -⟩ := hst.site n pre ι0 hav
    simp only [Pkg.oset?, fdhCvG₃R, List.find?_cons, List.find?_nil] at hQ
    by_cases hn : n = 1
    · subst hn
      simp only [BEq.rfl, Option.map_some, Option.some.injEq] at hQ
      subst hQ
      have hc1 := fdhCvG₃R_siteCtx_cur P qH qS
      rw [hc] at hc1
      simp only [Option.map_some, Option.some.injEq] at hc1
      rw [hc1, List.map_eq_nil_iff] at hcur
      subst hcur
      generalize List.drop pre.length ĩ = l at hinst
      rcases l with _ | ⟨v, l⟩
      · simp [fdhCvOHOS₃, OSet.inst?] at hinst
        obtain ⟨⟨rfl, -⟩, rfl, rfl, rfl⟩ := hinst
        exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      · simp [fdhCvOHOS₃, OSet.inst?] at hinst
        rcases hinst with ⟨-, ⟨rfl, -⟩, rfl, rfl, rfl⟩ | ⟨-, -, ⟨rfl, -⟩, rfl, rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, v, rfl, rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, v, rfl, rfl, rfl⟩))
    · simp [show (1 == n) = false from by simpa using Ne.symm hn] at hQ

/-! ## The values of `9` and `11` replaced by a constant -/

section CstMap

variable {P}

variable (P) in
/-- The constant `cst_bitstring` of game 4. -/
noncomputable def fdhCvCstV : Val (fdhCvSig P) := (fdhCvSig P).interp FdhCvFn.cst_bitstring []

variable (P) in
/-- The memory of game 4 from the memory of game 3: the values of the arrays `9` and `11`
replaced by the constant, where they are defined. -/
noncomputable def fdhCvCstMap (m : Mem (fdhCvSig P)) : Mem (fdhCvSig P) :=
  mapArr 9 (fun _ => fdhCvCstV P) (mapArr 11 (fun _ => fdhCvCstV P) m)

/-- The map agrees with the memory outside `9` and `11`. -/
theorem fdhCvCstMap_arr (m : Mem (fdhCvSig P)) (x : Var) (hx : x ≠ 9 ∧ x ≠ 11) :
    (fdhCvCstMap P m).arr x = m.arr x := by
  simp [fdhCvCstMap, mapArr, hx.1, hx.2]

/-- The map agrees with the memory outside `9` and `11`. -/
theorem fdhCvCstMap_agree (m : Mem (fdhCvSig P)) :
    Mem.AgreeOn (fun y => y ∉ ([9, 11] : List Var)) m (fdhCvCstMap P m) :=
  ⟨fun y hy => (fdhCvCstMap_arr m y (by simpa [not_or] using hy)).symm, rfl, rfl⟩

/-- Writes of variables other than `9` and `11` commute with the map. -/
theorem fdhCvCstMap_write (m : Mem (fdhCvSig P)) (ĩ : List ℕ) (bs : List (Var × Val (fdhCvSig P)))
    (hbs : ∀ b ∈ bs, b.1 ≠ 9 ∧ b.1 ≠ 11) :
    fdhCvCstMap P (m.write ĩ bs) = (fdhCvCstMap P m).write ĩ bs := by
  rw [fdhCvCstMap, mapArr_write_of_not_mem 11 _ ĩ bs m fun b hb => (hbs b hb).2,
    mapArr_write_of_not_mem 9 _ ĩ bs _ fun b hb => (hbs b hb).1]
  rfl

/-- A write of `9` is the write of the constant after the map. -/
theorem fdhCvCstMap_write₉ (m : Mem (fdhCvSig P)) (ĩ : List ℕ) (v : Val (fdhCvSig P)) :
    fdhCvCstMap P (m.write ĩ [(9, v)]) = (fdhCvCstMap P m).write ĩ [(9, fdhCvCstV P)] := by
  rw [fdhCvCstMap, mapArr_write_ne 11 _ m ĩ 9 v (by decide), mapArr_write_self]
  rfl

/-- A write of `11` is the write of the constant after the map. -/
theorem fdhCvCstMap_write₁₁ (m : Mem (fdhCvSig P)) (ĩ : List ℕ) (v : Val (fdhCvSig P)) :
    fdhCvCstMap P (m.write ĩ [(11, v)]) = (fdhCvCstMap P m).write ĩ [(11, fdhCvCstV P)] := by
  rw [fdhCvCstMap, mapArr_write_self, mapArr_write_ne 9 _ _ ĩ 11 _ (by decide)]
  rfl

/-- **An effect reading and writing neither `9` nor `11` keeps the map**: from a state and its
image, the effect draws alike and reaches a state and its image. -/
theorem fdhCvCstMap_memH (ρ : ParamVal) (op : CvOp (fdhCvSig P) (ImpSig.empty (fdhCvSig P)))
    (hP : op.ReadsIn (fun y => y ∉ ([9, 11] : List Var)) ∧ op.NoWr 9 ∧ op.NoWr 11)
    (s₁ s₂ : HSt (fdhCvSig P)) (hs : s₂.1 = fdhCvCstMap P s₁.1 ∧ s₁.2 = s₂.2) :
    OracleAdv.Rel (fun r₁ r₂ => r₁.1 = r₂.1 ∧ (r₂.2.1 = fdhCvCstMap P r₁.2.1 ∧ r₁.2.2 = r₂.2.2))
      (memH ρ op s₁) (memH ρ op s₂) := by
  obtain ⟨hm, he⟩ := hs
  have ha := fdhCvCstMap_agree (P := P) s₁.1
  rw [← hm] at ha
  cases op with
  | sample t => exact .rand _ _ _ fun v => .ret _ _ ⟨rfl, hm, he⟩
  | read ms ι =>
    refine .ret _ _ ⟨?_, hm, he⟩
    exact Exp.evalList_congr (e := s₁.1.env ι) (e' := s₂.1.env ι) rfl (by simp [Mem.env, ha.2.1])
      ms fun x hx => Mem.env_congr ι (ha.1 x (hP.1 x hx))
  | write ĩ bs =>
    refine .ret _ _ ⟨rfl, ?_, he⟩
    change s₂.1.write ĩ bs = fdhCvCstMap P (s₁.1.write ĩ bs)
    rw [hm, fdhCvCstMap_write _ _ _ fun b hb => ⟨hP.2.1 b hb, hP.2.2 b hb⟩]
  | setCell c v =>
    refine .ret _ _ ⟨rfl, ?_, he⟩
    rw [hm]
    rfl
  | event e vs => exact .ret _ _ ⟨rfl, hm, by simp [he]⟩
  | matchPat p v ι =>
    exact .ret _ _ ⟨Pat.matchIn_congr (e := s₁.1.env ι) (e' := s₂.1.env ι) rfl
      (by simp [Mem.env, ha.2.1]) p v fun x hx => Mem.env_congr ι (ha.1 x (hP.1 x hx)), hm, he⟩
  | find q ι =>
    change OracleAdv.Rel _ (.rand (q.dist ρ s₁.1 ι) _) (.rand (q.dist ρ s₂.1 ι) _)
    rw [FindQ.dist_congr ha ρ q ι hP.1]
    exact .rand _ _ _ fun o => .ret _ _ ⟨rfl, hm, he⟩
  | insert t vs =>
    refine .ret _ _ ⟨rfl, ?_, he⟩
    rw [hm]
    rfl
  | get t ps c ι =>
    change OracleAdv.Rel _ (.rand (getDist s₁.1 ι t ps c) _) (.rand (getDist s₂.1 ι t ps c) _)
    rw [getDist_congr ha ι t ps c hP.1]
    exact .rand _ _ _ fun o => .ret _ _ ⟨rfl, hm, he⟩
  | call q vs => exact q.elim

/-- **A program reading and writing neither `9` nor `11` runs alike from a state and its image**,
up to the map. -/
theorem fdhCvCstMap_sim (ρ : ParamVal) {α : Type}
    (p : Prog (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) α)
    (hp : Prog.AllOps (fun op => op.ReadsIn (fun y => y ∉ ([9, 11] : List Var)) ∧ op.NoWr 9 ∧
      op.NoWr 11) p) (s : HSt (fdhCvSig P)) :
    Sim ρ (fdhCvCstMap P) id p p s (fdhCvCstMap P s.1, s.2) := by
  have hr := Prog.run_rel (memH ρ) (fun s₁ s₂ => s₂.1 = fdhCvCstMap P s₁.1 ∧ s₁.2 = s₂.2) _
    (fun op s₁ s₂ hP hs => fdhCvCstMap_memH ρ op hP s₁ s₂ hs) p hp s (fdhCvCstMap P s.1, s.2)
    ⟨rfl, rfl⟩
  have hE : ∀ a b : α × HSt (fdhCvSig P),
      (a.1 = b.1 ∧ (b.2.1 = fdhCvCstMap P a.2.1 ∧ a.2.2 = b.2.2)) →
      (a.1, fdhCvCstMap P a.2.1, a.2.2) = (b.1, id b.2.1, b.2.2) := by
    rintro a b ⟨h1, h2, h3⟩
    rw [h1, h2, h3]
    rfl
  have := OracleAdv.Rel.run_map_eq (noOracle Unit) hE hr ()
  have e : ∀ (F : Mem (fdhCvSig P) → Mem (fdhCvSig P)) (q : PMF ((α × HSt (fdhCvSig P)) × Unit)),
      q.map (fun r => (r.1.1, F r.1.2.1, r.1.2.2)) =
        (q.map fun x => ((x.1.1, F x.1.2.1, x.1.2.2), x.2)).map Prod.fst := fun F q => by
    rw [PMF.map_comp]
    rfl
  unfold Sim runL
  rw [e, e, this]

/-- The write of the index variable of a branch leaves the other arrays. -/
theorem fdhCv_findBind_arr (m : Mem (fdhCvSig P)) (ĩ : List ℕ) (u : Var) (p : ParamId)
    (vs : List ℕ) (y : Var) (hy : y ≠ u) : (m.write ĩ (findBind [(u, p)] vs)).arr y = m.arr y :=
  Mem.write_arr_eq_of_not_mem _ _ _ _ fun h => by
    obtain ⟨q, hq, e⟩ := List.mem_map.1 h
    obtain ⟨w, hw, e'⟩ := mem_findBind hq
    simp only [List.mem_singleton] at hw
    subst hw
    exact hy (e ▸ e')

/-- The write of the index variable of a branch other than `9` and `11` writes neither. -/
theorem fdhCv_findBind_ne {u : Var} (p : ParamId) (vs : List ℕ) (hu : u ≠ 9 ∧ u ≠ 11) :
    ∀ b ∈ (findBind [(u, p)] vs : List (Var × Val (fdhCvSig P))), b.1 ≠ 9 ∧ b.1 ≠ 11 :=
  fun b hb => by
    obtain ⟨w, hw, e⟩ := mem_findBind hb
    simp only [List.mem_singleton] at hw
    subst hw
    rw [e]
    exact hu

/-- **The reads of `9` and `11` replaced by the arguments they copy**: at a memory where a defined
`a[w]` (`a` one of `9` and `11`) equals `b[w]`, a branch condition requiring `a[u]` and `c[u]` and
comparing `X` with `a[u]` holds where, at the image of the memory under the map, the condition
requiring `b[u]`, `a[u]` and `c[u]` and comparing `Y` with `b[u]` holds, when `X` and `Y` have equal
values. -/
theorem fdhCvCst_holds {m : Mem (fdhCvSig P)} {ι : IdxEnv} (a b c u : Var) (p : ParamId)
    (ixe : List (Exp (fdhCvSig P))) (hixe : ∀ x, Exp.occursList x ixe = false)
    (hval : ∀ w, (m.arr a w).isSome → m.arr a w = m.arr b w) (ha : a = 9 ∨ a = 11)
    (hb : b ≠ 9 ∧ b ≠ 11) (hc : c ≠ 9 ∧ c ≠ 11) (hu : u ≠ 9 ∧ u ≠ 11 ∧ u ≠ b ∧ u ≠ c)
    (X Y : Exp (fdhCvSig P)) (vs : List ℕ)
    (hXY : X.eval ((m.write ι.vals (findBind [(u, p)] vs)).env ι) =
      Y.eval (((fdhCvCstMap P m).write ι.vals (findBind [(u, p)] vs)).env ι)) :
    FindBr.holds m ι ([(u, p)], [(a, [.var u ixe]), (c, [.var u ixe])],
        .app FdhCvFn.eq_bitstring [X, .var a [.var u ixe]]) vs =
      FindBr.holds (fdhCvCstMap P m) ι ([(u, p)], [(b, [.var u ixe]), (a, [.var u ixe]),
        (c, [.var u ixe])], .app FdhCvFn.eq_bitstring [Y, .var b [.var u ixe]]) vs := by
  simp only [FindBr.holds, List.all_cons, List.all_nil, Bool.and_true, Exp.eval, Exp.evalList,
    hXY]
  have hix : Exp.evalList (((fdhCvCstMap P m).write ι.vals (findBind [(u, p)] vs)).env ι) ixe =
      Exp.evalList ((m.write ι.vals (findBind [(u, p)] vs)).env ι) ixe :=
    Exp.evalList_congr (e := ((fdhCvCstMap P m).write ι.vals (findBind [(u, p)] vs)).env ι)
      (e' := (m.write ι.vals (findBind [(u, p)] vs)).env ι) rfl
      (by simp [Mem.env, fdhCvCstMap, mapArr]) ixe fun y hy => by simp [hixe y] at hy
  simp only [hix]
  generalize Exp.evalList ((m.write ι.vals (findBind [(u, p)] vs)).env ι) ixe = ixv
  have hua : u ≠ a := by rcases ha with rfl | rfl <;> simp [hu.1, hu.2.1]
  have hbs : ∀ y, y ≠ u → ∀ m' : Mem (fdhCvSig P),
      (m'.write ι.vals (findBind [(u, p)] vs)).arr y = m'.arr y := fun y hy m' =>
    Mem.write_arr_eq_of_not_mem _ _ _ _ fun h => by
      obtain ⟨q, hq, e⟩ := List.mem_map.1 h
      obtain ⟨w, hw, e'⟩ := mem_findBind hq
      simp only [List.mem_singleton] at hw
      subst hw
      exact hy (e ▸ e')
  have hRL : ∀ y, y ≠ 9 ∧ y ≠ 11 →
      ((fdhCvCstMap P m).write ι.vals (findBind [(u, p)] vs)).arr y =
        (m.write ι.vals (findBind [(u, p)] vs)).arr y := fun y hy =>
    Mem.write_arr_congr_at _ _ _ _ _ (fdhCvCstMap_arr m y hy)
  have hRa : ∀ w, ((fdhCvCstMap P m).arr a w).isSome = (m.arr a w).isSome := fun w => by
    rcases ha with rfl | rfl <;> simp [fdhCvCstMap, mapArr]
  simp only [Mem.env, hRL b hb, hRL c hc, hRL u ⟨hu.1, hu.2.1⟩, hbs a (Ne.symm hua),
    hbs b (Ne.symm hu.2.2.1),
    hbs c (Ne.symm hu.2.2.2), hRa]
  generalize ((m.write ι.vals (findBind [(u, p)] vs)).arr u
    (List.map (fdhCvSig P).valIdx ixv)).getD (fdhCvSig P).dfltVal = iv
  cases hA : m.arr a (List.map (fdhCvSig P).valIdx [iv]) with
  | none => simp
  | some va =>
    have hB := hval (List.map (fdhCvSig P).valIdx [iv]) (by rw [hA]; rfl)
    rw [hA] at hB
    rw [← hB]
    simp

/-- A write of a variable other than `9` and `11` on both sides keeps the map. -/
theorem fdhCvCstMap_sim_write (ρ : ParamVal) {α : Type} {ĩ : List ℕ}
    {bs : List (Var × Val (fdhCvSig P))} (hbs : ∀ b ∈ bs, b.1 ≠ 9 ∧ b.1 ≠ 11)
    {kL kR : Unit → Prog (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) α} {m : Mem (fdhCvSig P)}
    {e : List ((fdhCvSig P).EvName × List (Val (fdhCvSig P)))}
    (h : Sim ρ (fdhCvCstMap P) id (kL ()) (kR ()) (m.write ĩ bs, e)
      (fdhCvCstMap P (m.write ĩ bs), e)) :
    Sim ρ (fdhCvCstMap P) id (.liftBind (CvOp.write ĩ bs) kL) (.liftBind (CvOp.write ĩ bs) kR)
      (m, e) (fdhCvCstMap P m, e) := by
  refine sim_write ?_
  rw [← fdhCvCstMap_write m ĩ bs hbs]
  exact h

/-- A write of `9` on the left side and of the constant on the right side keeps the map. -/
theorem fdhCvCstMap_sim_write₉ (ρ : ParamVal) {α : Type} {ĩ : List ℕ} {v : Val (fdhCvSig P)}
    {kL kR : Unit → Prog (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) α} {m : Mem (fdhCvSig P)}
    {e : List ((fdhCvSig P).EvName × List (Val (fdhCvSig P)))}
    (h : Sim ρ (fdhCvCstMap P) id (kL ()) (kR ()) (m.write ĩ [(9, v)], e)
      (fdhCvCstMap P (m.write ĩ [(9, v)]), e)) :
    Sim ρ (fdhCvCstMap P) id (.liftBind (CvOp.write ĩ [(9, v)]) kL)
      (.liftBind (CvOp.write ĩ [(9, fdhCvCstV P)]) kR) (m, e) (fdhCvCstMap P m, e) := by
  refine sim_write ?_
  rw [← fdhCvCstMap_write₉ m ĩ v]
  exact h

/-- A write of `11` on the left side and of the constant on the right side keeps the map. -/
theorem fdhCvCstMap_sim_write₁₁ (ρ : ParamVal) {α : Type} {ĩ : List ℕ} {v : Val (fdhCvSig P)}
    {kL kR : Unit → Prog (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) α} {m : Mem (fdhCvSig P)}
    {e : List ((fdhCvSig P).EvName × List (Val (fdhCvSig P)))}
    (h : Sim ρ (fdhCvCstMap P) id (kL ()) (kR ()) (m.write ĩ [(11, v)], e)
      (fdhCvCstMap P (m.write ĩ [(11, v)]), e)) :
    Sim ρ (fdhCvCstMap P) id (.liftBind (CvOp.write ĩ [(11, v)]) kL)
      (.liftBind (CvOp.write ĩ [(11, fdhCvCstV P)]) kR) (m, e) (fdhCvCstMap P m, e) := by
  refine sim_write ?_
  rw [← fdhCvCstMap_write₁₁ m ĩ v]
  exact h

/-- **The bodies of `OH` in games 3 and 4 simulate each other** under the map, at an instance with
the replication index `0` at `v`, from a memory where `2[v]` is defined, a defined `9[w]` equals
`2[w]` at every other `w`, and a defined `11[w]` equals `3[w]`: after `9 <- 2[v]` (game 3) and
`9 <- cst` (game 4), the finds draw alike (`fdhCvCst_holds`) and the rest runs alike. -/
theorem fdhCvOH₃_sim (ρ : ParamVal) (v : ℕ) (s : HSt (fdhCvSig P))
    (h2 : (s.1.arr 2 [v]).isSome)
    (h9 : ∀ w, w ≠ [v] → (s.1.arr 9 w).isSome → s.1.arr 9 w = s.1.arr 2 w)
    (h11 : ∀ w, (s.1.arr 11 w).isSome → s.1.arr 11 w = s.1.arr 3 w) :
    Sim ρ (fdhCvCstMap P) id ((fdhCvOH₃ P).lower ρ [(0, v)]) ((fdhCvOH₄ P).lower ρ [(0, v)])
      s (fdhCvCstMap P s.1, s.2) := by
  simp only [fdhCvOH₃, fdhCvOH₄, Body.lower]
  refine sim_readL (Sim.symm (sim_readL (Sim.symm ?_)))
  refine fdhCvCstMap_sim_write₉ ρ ?_
  have hidx : (Exp.evalList (s.1.env [(0, v)]) [Exp.var 2 [Exp.idx 0]]).headD
      (fdhCvSig P).dfltVal = (s.1.arr 2 [v]).getD (fdhCvSig P).dfltVal := by
    simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.get]
  obtain ⟨a₂, ha₂⟩ := Option.isSome_iff_exists.1 h2
  rw [hidx, ha₂, Option.getD_some]
  have hvals : IdxEnv.vals [(0, v)] = [v] := rfl
  rw [hvals]
  have hm9 : ∀ w, (s.1.write [v] [(9, a₂)]).arr 9 w = if w = [v] then some a₂ else s.1.arr 9 w :=
    fun w => by
      split
      · subst w
        simp [Mem.write]
      · rename_i hw
        simp [Mem.write, Function.update_of_ne hw]
  have hmo : ∀ y, y ≠ 9 → (s.1.write [v] [(9, a₂)]).arr y = s.1.arr y := fun y hy =>
    Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using hy)
  have hval9 : ∀ w, ((s.1.write [v] [(9, a₂)]).arr 9 w).isSome →
      (s.1.write [v] [(9, a₂)]).arr 9 w = (s.1.write [v] [(9, a₂)]).arr 2 w := fun w hw => by
    rw [hmo 2 (by decide)]
    rw [hm9] at hw ⊢
    split
    · rename_i hw'
      subst hw'
      exact ha₂.symm
    · rename_i hw'
      simp only [hw', ↓reduceIte] at hw
      exact h9 w hw' hw
  have hval11 : ∀ w, ((s.1.write [v] [(9, a₂)]).arr 11 w).isSome →
      (s.1.write [v] [(9, a₂)]).arr 11 w = (s.1.write [v] [(9, a₂)]).arr 3 w := fun w hw => by
    rw [hmo 11 (by decide)] at hw ⊢
    rw [hmo 3 (by decide)]
    exact h11 w hw
  generalize s.1.write [v] [(9, a₂)] = m' at hm9 hmo hval9 hval11 ⊢
  have h9v : m'.arr 9 [v] = m'.arr 2 [v] := hval9 [v] (by rw [hm9]; simp)
  refine sim_find ?_ fun r _ => ?_
  · refine (FindQ.dist_eq_of_holds ρ _ _ _ _ _ ?_ fun j br br' h₁ h₂ vs => ?_).symm
    · rfl
    rcases j with _ | _ | j
    · simp only [Branches.query, List.getElem?_cons_zero, Option.some.injEq] at h₁ h₂
      subst h₁ h₂
      refine fdhCvCst_holds 9 2 14 13 0 [.idx 0] (fun _ => rfl) hval9 (Or.inl rfl) (by decide)
        (by decide) (by decide) _ _ vs ?_
      simp [Exp.eval, Exp.evalList, Mem.env, IdxEnv.get, fdhCv_findBind_arr _ _ 13 0 vs 9
        (by decide), fdhCv_findBind_arr _ _ 13 0 vs 2 (by decide),
        fdhCvCstMap_arr m' 2 (by decide), h9v]
    · simp only [Branches.query, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h₁ h₂
      subst h₁ h₂
      refine fdhCvCst_holds 11 3 12 10 1 [.idx 0] (fun _ => rfl) hval11 (Or.inr rfl) (by decide)
        (by decide) (by decide) _ _ vs ?_
      simp [Exp.eval, Exp.evalList, Mem.env, IdxEnv.get, fdhCv_findBind_arr _ _ 10 1 vs 9
        (by decide), fdhCv_findBind_arr _ _ 10 1 vs 2 (by decide),
        fdhCvCstMap_arr m' 2 (by decide), h9v]
    · simp [Branches.query] at h₁
  · rcases r with _ | ⟨_ | _ | j, vs⟩
    · refine fdhCvCstMap_sim ρ _ ?_ _
      simp [Prog.AllOps, CvOp.ReadsIn, CvOp.NoWr, Exp.occursList, Exp.occurs]
    · refine fdhCvCstMap_sim_write ρ (fdhCv_findBind_ne 0 vs (by decide))
        (fdhCvCstMap_sim ρ _ ?_ _)
      simp only [Body.lower, Branches.lowerAt]
      exact ⟨⟨fun x hx hmem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> simp [Exp.occursList, Exp.occurs] at hx, trivial, trivial⟩,
        fun _ => trivial⟩
    · refine fdhCvCstMap_sim_write ρ (fdhCv_findBind_ne 1 vs (by decide))
        (fdhCvCstMap_sim ρ _ ?_ _)
      simp only [Body.lower, Branches.lowerAt]
      exact ⟨⟨fun x hx hmem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> simp [Exp.occursList, Exp.occurs] at hx, trivial, trivial⟩,
        fun _ => trivial⟩
    · refine fdhCvCstMap_sim_write ρ (by simp [Branches.vars, Branches.query, findBind])
        (fdhCvCstMap_sim ρ _ ?_ _)
      simp only [Branches.lowerAt]
      trivial

/-- **The bodies of `OS` in games 3 and 4 simulate each other** under the map, at an instance with
the replication index `1` at `v`, from a memory where `3[v]` is defined, a defined `11[w]` equals
`3[w]` at every other `w`, and a defined `9[w]` equals `2[w]`: after `11 <- 3[v]` (game 3) and
`11 <- cst` (game 4), the finds draw alike (`fdhCvCst_holds`) and the rest runs alike. -/
theorem fdhCvOS₃_sim (ρ : ParamVal) (v : ℕ) (s : HSt (fdhCvSig P))
    (h3 : (s.1.arr 3 [v]).isSome)
    (h11 : ∀ w, w ≠ [v] → (s.1.arr 11 w).isSome → s.1.arr 11 w = s.1.arr 3 w)
    (h9 : ∀ w, (s.1.arr 9 w).isSome → s.1.arr 9 w = s.1.arr 2 w) :
    Sim ρ (fdhCvCstMap P) id ((fdhCvOS₃ P).lower ρ [(1, v)]) ((fdhCvOS₄ P).lower ρ [(1, v)])
      s (fdhCvCstMap P s.1, s.2) := by
  simp only [fdhCvOS₃, fdhCvOS₄, Body.lower]
  refine sim_readL (Sim.symm (sim_readL (Sim.symm ?_)))
  refine fdhCvCstMap_sim_write₁₁ ρ ?_
  have hidx : (Exp.evalList (s.1.env [(1, v)]) [Exp.var 3 [Exp.idx 1]]).headD
      (fdhCvSig P).dfltVal = (s.1.arr 3 [v]).getD (fdhCvSig P).dfltVal := by
    simp [Exp.evalList, Exp.eval, Mem.env, IdxEnv.get]
  obtain ⟨a₂, ha₂⟩ := Option.isSome_iff_exists.1 h3
  rw [hidx, ha₂, Option.getD_some]
  have hvals : IdxEnv.vals [(1, v)] = [v] := rfl
  rw [hvals]
  have hm11 : ∀ w, (s.1.write [v] [(11, a₂)]).arr 11 w =
      if w = [v] then some a₂ else s.1.arr 11 w := fun w => by
    split
    · subst w
      simp [Mem.write]
    · rename_i hw
      simp [Mem.write, Function.update_of_ne hw]
  have hmo : ∀ y, y ≠ 11 → (s.1.write [v] [(11, a₂)]).arr y = s.1.arr y := fun y hy =>
    Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using hy)
  have hval11 : ∀ w, ((s.1.write [v] [(11, a₂)]).arr 11 w).isSome →
      (s.1.write [v] [(11, a₂)]).arr 11 w = (s.1.write [v] [(11, a₂)]).arr 3 w := fun w hw => by
    rw [hmo 3 (by decide)]
    rw [hm11] at hw ⊢
    split
    · rename_i hw'
      subst hw'
      exact ha₂.symm
    · rename_i hw'
      simp only [hw', ↓reduceIte] at hw
      exact h11 w hw' hw
  have hval9 : ∀ w, ((s.1.write [v] [(11, a₂)]).arr 9 w).isSome →
      (s.1.write [v] [(11, a₂)]).arr 9 w = (s.1.write [v] [(11, a₂)]).arr 2 w := fun w hw => by
    rw [hmo 9 (by decide)] at hw ⊢
    rw [hmo 2 (by decide)]
    exact h9 w hw
  generalize s.1.write [v] [(11, a₂)] = m' at hm11 hmo hval9 hval11 ⊢
  have h11v : m'.arr 11 [v] = m'.arr 3 [v] := hval11 [v] (by rw [hm11]; simp)
  refine sim_find ?_ fun r _ => ?_
  · refine (FindQ.dist_eq_of_holds ρ _ _ _ _ _ ?_ fun j br br' h₁ h₂ vs => ?_).symm
    · rfl
    rcases j with _ | _ | j
    · simp only [Branches.query, List.getElem?_cons_zero, Option.some.injEq] at h₁ h₂
      subst h₁ h₂
      refine fdhCvCst_holds 9 2 14 16 0 [.idx 1] (fun _ => rfl) hval9 (Or.inl rfl) (by decide)
        (by decide) (by decide) _ _ vs ?_
      simp [Exp.eval, Exp.evalList, Mem.env, IdxEnv.get, fdhCv_findBind_arr _ _ 16 0 vs 11
        (by decide), fdhCv_findBind_arr _ _ 16 0 vs 3 (by decide),
        fdhCvCstMap_arr m' 3 (by decide), h11v]
    · simp only [Branches.query, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h₁ h₂
      subst h₁ h₂
      refine fdhCvCst_holds 11 3 12 15 1 [.idx 1] (fun _ => rfl) hval11 (Or.inr rfl) (by decide)
        (by decide) (by decide) _ _ vs ?_
      simp [Exp.eval, Exp.evalList, Mem.env, IdxEnv.get, fdhCv_findBind_arr _ _ 15 1 vs 11
        (by decide), fdhCv_findBind_arr _ _ 15 1 vs 3 (by decide),
        fdhCvCstMap_arr m' 3 (by decide), h11v]
    · simp [Branches.query] at h₁
  · rcases r with _ | ⟨_ | _ | j, vs⟩
    · refine fdhCvCstMap_sim ρ _ ?_ _
      simp only [Prog.AllOps, CvOp.ReadsIn, CvOp.NoWr]
      refine ⟨⟨trivial, trivial, trivial⟩, fun _ => ⟨⟨trivial, by simp, by simp⟩,
        fun _ => ⟨⟨fun x hx hmem => ?_, trivial, trivial⟩, fun _ => trivial⟩⟩⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> simp [Exp.occursList, Exp.occurs] at hx
    · refine fdhCvCstMap_sim_write ρ (fdhCv_findBind_ne 0 vs (by decide))
        (fdhCvCstMap_sim ρ _ ?_ _)
      simp only [Body.lower, Branches.lowerAt]
      exact ⟨⟨fun x hx hmem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> simp [Exp.occursList, Exp.occurs] at hx, trivial, trivial⟩,
        fun _ => trivial⟩
    · refine fdhCvCstMap_sim_write ρ (fdhCv_findBind_ne 1 vs (by decide))
        (fdhCvCstMap_sim ρ _ ?_ _)
      simp only [Body.lower, Branches.lowerAt]
      exact ⟨⟨fun x hx hmem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> simp [Exp.occursList, Exp.occurs] at hx, trivial, trivial⟩,
        fun _ => trivial⟩
    · refine fdhCvCstMap_sim_write ρ (by simp [Branches.vars, Branches.query, findBind])
        (fdhCvCstMap_sim ρ _ ?_ _)
      simp only [Branches.lowerAt]
      trivial

/-- The forgery test of `OT`, comparing `18` with `z[u[]]`, neither reads nor writes `9` and
`11`. -/
theorem fdhCvTest_allOps (ρ : ParamVal) (z u : Var) (hz : z ≠ 9 ∧ z ≠ 11) (hu : u ≠ 9 ∧ u ≠ 11) :
    Prog.AllOps (fun op => op.ReadsIn (fun y => y ∉ ([9, 11] : List Var)) ∧ op.NoWr 9 ∧
      op.NoWr 11)
      ((Body.ite (.app FdhCvFn.eq_D [.var 18 [], .var z [.var u []]])
        (.find (.cons [(7, 1)] [(3, [.var 7 []])]
            (.app FdhCvFn.eq_bitstring [.var 5 [], .var 3 [.var 7 []]]) .yield .nil)
          (.event FdhCvEv.forge [.app FdhCvFn.tuple_unit []] .yield))
        .yield : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P))).lower ρ []) := by
  simp only [Body.lower]
  refine ⟨⟨fun x hx hmem => ?_, trivial, trivial⟩, fun vs => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> simp_all [Exp.occursList, Exp.occurs]
  · dsimp only
    split
    · refine ⟨⟨fun br hbr x hx hmem => ?_, trivial, trivial⟩, fun r => ?_⟩
      · simp only [Branches.query, List.mem_singleton] at hbr
        subst hbr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> simp [Exp.occursList, Exp.occurs] at hx
      · rcases r with _ | ⟨_ | j, vs'⟩
        · refine ⟨⟨fun x hx hmem => ?_, trivial, trivial⟩, fun _ => ⟨⟨trivial, trivial, trivial⟩,
            fun _ => trivial⟩⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl <;> simp [Exp.occursList, Exp.occurs] at hx
        · exact ⟨⟨trivial, fun b hb => (fdhCv_findBind_ne (u := 7) 1 vs' (by decide) b hb).1,
            fun b hb => (fdhCv_findBind_ne (u := 7) 1 vs' (by decide) b hb).2⟩, fun _ => trivial⟩
        · exact ⟨⟨trivial, fun b hb => by simp [Branches.vars, Branches.query, findBind] at hb,
            fun b hb => by simp [Branches.vars, Branches.query, findBind] at hb⟩, fun _ => trivial⟩
    · trivial

/-- **The bodies of `OT` in game 3 without `17 <- 5` and in game 4 simulate each other** under the
map, at an instance with no replication index, from a memory where a defined `9[w]` equals `2[w]`
and a defined `11[w]` equals `3[w]`: the finds draw alike (`fdhCvCst_holds`) and the rest runs
alike. -/
theorem fdhCvOT₃R_sim (ρ : ParamVal) (s : HSt (fdhCvSig P))
    (h9 : ∀ w, (s.1.arr 9 w).isSome → s.1.arr 9 w = s.1.arr 2 w)
    (h11 : ∀ w, (s.1.arr 11 w).isSome → s.1.arr 11 w = s.1.arr 3 w) :
    Sim ρ (fdhCvCstMap P) id ((fdhCvOT₃R P).lower ρ []) ((fdhCvOT₄ P).lower ρ [])
      s (fdhCvCstMap P s.1, s.2) := by
  simp only [fdhCvOT₃R, fdhCvOT₃With, fdhCvOT₄, fdhCvOT₄With, Body.lower]
  refine sim_read ?_ (fdhCvCstMap_sim_write ρ (by simp) ?_)
  · exact (Exp.evalList_congr (e := s.1.env []) (e' := (fdhCvCstMap P s.1).env []) rfl
      (by simp [Mem.env, fdhCvCstMap, mapArr]) _ fun x hx => Mem.env_congr []
        ((fdhCvCstMap_agree s.1).1 x (by
          intro hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl <;> simp [Exp.occursList, Exp.occurs] at hx))).symm
  generalize (Exp.evalList (s.1.env []) [Exp.app FdhCvFn.f [Exp.var 8 [], Exp.var 6 []]]).headD
    (fdhCvSig P).dfltVal = w₁₈
  have hvals : IdxEnv.vals ([] : IdxEnv) = [] := rfl
  rw [hvals]
  have hm : ∀ y, y ≠ 18 → (s.1.write [] [(18, w₁₈)]).arr y = s.1.arr y := fun y hy =>
    Mem.write_arr_eq_of_not_mem _ _ _ _ (by simpa using hy)
  have hval9 : ∀ w, ((s.1.write [] [(18, w₁₈)]).arr 9 w).isSome →
      (s.1.write [] [(18, w₁₈)]).arr 9 w = (s.1.write [] [(18, w₁₈)]).arr 2 w := fun w hw => by
    rw [hm 9 (by decide)] at hw ⊢
    rw [hm 2 (by decide)]
    exact h9 w hw
  have hval11 : ∀ w, ((s.1.write [] [(18, w₁₈)]).arr 11 w).isSome →
      (s.1.write [] [(18, w₁₈)]).arr 11 w = (s.1.write [] [(18, w₁₈)]).arr 3 w := fun w hw => by
    rw [hm 11 (by decide)] at hw ⊢
    rw [hm 3 (by decide)]
    exact h11 w hw
  generalize s.1.write [] [(18, w₁₈)] = m' at hm hval9 hval11 ⊢
  refine sim_find ?_ fun r _ => ?_
  · refine (FindQ.dist_eq_of_holds ρ _ _ _ _ _ ?_ fun j br br' h₁ h₂ vs => ?_).symm
    · rfl
    rcases j with _ | _ | j
    · simp only [Branches.query, List.getElem?_cons_zero, Option.some.injEq] at h₁ h₂
      subst h₁ h₂
      refine fdhCvCst_holds 9 2 14 20 0 [] (fun _ => rfl) hval9 (Or.inl rfl) (by decide)
        (by decide) (by decide) _ _ vs ?_
      simp [Exp.eval, Exp.evalList, Mem.env, fdhCv_findBind_arr _ _ 20 0 vs 5 (by decide),
        fdhCvCstMap_arr m' 5 (by decide)]
    · simp only [Branches.query, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at h₁ h₂
      subst h₁ h₂
      refine fdhCvCst_holds 11 3 12 19 1 [] (fun _ => rfl) hval11 (Or.inr rfl) (by decide)
        (by decide) (by decide) _ _ vs ?_
      simp [Exp.eval, Exp.evalList, Mem.env, fdhCv_findBind_arr _ _ 19 1 vs 5 (by decide),
        fdhCvCstMap_arr m' 5 (by decide)]
    · simp [Branches.query] at h₁
  · rcases r with _ | ⟨_ | _ | j, vs⟩
    · exact fdhCvCstMap_sim ρ (.pure _) trivial _
    · refine fdhCvCstMap_sim_write ρ (fdhCv_findBind_ne 0 vs (by decide))
        (fdhCvCstMap_sim ρ _ ?_ _)
      exact fdhCvTest_allOps ρ 14 20 (by decide) (by decide)
    · refine fdhCvCstMap_sim_write ρ (fdhCv_findBind_ne 1 vs (by decide))
        (fdhCvCstMap_sim ρ _ ?_ _)
      exact fdhCvTest_allOps ρ 12 19 (by decide) (by decide)
    · refine fdhCvCstMap_sim_write ρ (by simp [Branches.vars, Branches.query, findBind])
        (fdhCvCstMap_sim ρ _ ?_ _)
      simp only [Branches.lowerAt]
      trivial

/-- **A call copying its argument**: a call of game 3 without `17 <- 5` at the replication index
`r` at `v`, with argument `y`, whose body starts with `x <- y[r]` and defines neither `x` nor `y`
after it, ends with `x[v]` equal to `y[v]`. -/
theorem fdhCvG₃R_callProg_copy (ρ : ParamVal) (qH qS : ℕ) (started : Bool) (r : RepIdx) (v : ℕ)
    (y x : Var) (t : (fdhCvSig P).Ty) (a : Val (fdhCvSig P))
    (k : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P))) (hxy : x ≠ y)
    (hk : x ∉ k.defs ∧ y ∉ k.defs) (s : HSt (fdhCvSig P)) {out : Out (fdhCvSig P)}
    {s' : HSt (fdhCvSig P)}
    (hx : (Prog.run (memH ρ) ((fdhCvG₃R P qH qS).callProg ρ started [(r, v)] [(y, t)] [a]
      (.assign x (.var y [.idx r]) k)) s).Returns (out, s')) :
    s'.1.arr x [v] = s'.1.arr y [v] := by
  have hsafe : Prog.Safe (memH ρ) (fun _ _ => True) (fun _ s' => s'.1.arr x [v] = s'.1.arr y [v])
      ((fdhCvG₃R P qH qS).callProg ρ started [(r, v)] [(y, t)] [a]
        (.assign x (.var y [.idx r]) k)) s := by
    unfold Pkg.callProg
    refine Prog.Safe.bind _ _ _ (mid := fun _ _ => True) ?_ fun _ _ _ =>
      ⟨trivial, fun r₀ hr₀ => ?_⟩
    · cases started
      · exact trivial
      · exact trivial
    · simp only [Body.lower]
      refine ⟨trivial, fun r₁ hr₁ => ⟨trivial, fun r₂ hr₂ => ?_⟩⟩
      refine Prog.safe_arr_inv ρ [v] k.defs (fun ar => ar x [v] = ar y [v]) (fun m bs hbs hq => ?_)
        _ _ (Prog.Safe.mono (fun _ _ h => h) (fun _ _ _ => trivial) _ _
          (Body.lower_writes ρ [(r, v)] k.defs k (fun _ h => h) r₂.2)) ?_
      · rw [Mem.write_arr_eq_of_not_mem _ x _ _ fun h => by
            obtain ⟨b, hb, e⟩ := List.mem_map.1 h
            exact hk.1 (e ▸ hbs b hb),
          Mem.write_arr_eq_of_not_mem _ y _ _ fun h => by
            obtain ⟨b, hb, e⟩ := List.mem_map.1 h
            exact hk.2 (e ▸ hbs b hb)]
        exact hq
      · rw [memH_write_eq ρ hr₂, (OracleAdv.returns_ret_iff _ _).1 hr₁, memH_write_eq ρ hr₀]
        simp [Mem.write, Exp.evalList, Exp.eval, Mem.env, IdxEnv.get, IdxEnv.vals, hxy,
          Ne.symm hxy]
  exact Prog.returns_of_safe _ _ hsafe hx

variable (P) in
/-- The map of bodies from game 3 without `17 <- 5` to game 4: the reads of `9` and `11` in the
finds replaced by `2` and `3`, and the values of `9` and `11` by the constant. -/
noncomputable def fdhCvCstT (b : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P))) :
    Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  Body.replaceEq (fdhCvOH₃ P) (fdhCvOH₄ P) (Body.replaceEq (fdhCvOS₃ P) (fdhCvOS₄ P)
    (Body.replaceEq (fdhCvOT₃R P) (fdhCvOT₄ P) b))

variable (P) in
/-- **Game 4 is game 3 without `17 <- 5` with its bodies mapped.** -/
theorem fdhCvG₃R_mapBody (qH qS : ℕ) :
    (fdhCvG₃R P qH qS).mapBody (fdhCvCstT P) = fdhCvG₄ P qH qS := by
  simp [fdhCvG₃R, fdhCvG₃, fdhCvG₄, fdhCvOHOS₃, Pkg.mapBody, OSet.mapBody, fdhCvCstT,
    Body.replaceEq, fdhCvOH₃, fdhCvOS₃, fdhCvOH₄, fdhCvOS₄, fdhCvOT₃R, fdhCvOT₃With, fdhCvOT₄,
    fdhCvOT₄With, fdhCvOTTest, fdhCvOT₄Test₂]

variable (P) in
/-- The map of bodies at `OH`. -/
theorem fdhCvCstT_OH : fdhCvCstT P (fdhCvOH₃ P) = fdhCvOH₄ P := by
  rw [fdhCvCstT, Body.replaceEq_of_ne (b₀ := fdhCvOT₃R P) (b₁ := fdhCvOT₄ P)
      (by simp [fdhCvOH₃, fdhCvOT₃R, fdhCvOT₃With]),
    Body.replaceEq_of_ne (b₀ := fdhCvOS₃ P) (b₁ := fdhCvOS₄ P) (by simp [fdhCvOH₃, fdhCvOS₃]),
    Body.replaceEq_self]

variable (P) in
/-- The map of bodies at `OS`. -/
theorem fdhCvCstT_OS : fdhCvCstT P (fdhCvOS₃ P) = fdhCvOS₄ P := by
  rw [fdhCvCstT, Body.replaceEq_of_ne (b₀ := fdhCvOT₃R P) (b₁ := fdhCvOT₄ P)
      (by simp [fdhCvOS₃, fdhCvOT₃R, fdhCvOT₃With]), Body.replaceEq_self,
    Body.replaceEq_of_ne (b₀ := fdhCvOH₃ P) (b₁ := fdhCvOH₄ P)
      (by simp [fdhCvOS₄, fdhCvOH₃])]

variable (P) in
/-- The map of bodies at `OT`. -/
theorem fdhCvCstT_OT : fdhCvCstT P (fdhCvOT₃R P) = fdhCvOT₄ P := by
  rw [fdhCvCstT, Body.replaceEq_self,
    Body.replaceEq_of_ne (b₀ := fdhCvOS₃ P) (b₁ := fdhCvOS₄ P)
      (by simp [fdhCvOT₄, fdhCvOT₄With, fdhCvOS₃]),
    Body.replaceEq_of_ne (b₀ := fdhCvOH₃ P) (b₁ := fdhCvOH₄ P)
      (by simp [fdhCvOT₄, fdhCvOT₄With, fdhCvOH₃])]

variable (P) in
/-- **The invariant of the values of game 3**: a defined `9[w]` is the argument `2[w]` of `OH`
it copies, and a defined `11[w]` the argument `3[w]` of `OS`. -/
def fdhCvValInv (m : Mem (fdhCvSig P)) : Prop :=
  ∀ w, ((m.arr 9 w).isSome → m.arr 9 w = m.arr 2 w) ∧
    ((m.arr 11 w).isSome → m.arr 11 w = m.arr 3 w)

variable (P) in
/-- The encodings of the interface give each declaration of game 3 without `17 <- 5` its
arguments. -/
theorem fdhCvG₃R_argsSized (qH qS : ℕ) : (fdhCvEnc P qH qS).ArgsSized (fdhCvG₃R P qH qS) := by
  intro o xs b h a
  simp only [Pkg.decls, OSet.decls, fdhCvG₃R, fdhCvG₃, fdhCvOHOS₃, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
    simp [fdhCvEnc]

variable (P) in
/-- **The calls of game 3 without `17 <- 5` keep the invariant of the values**, with the invariant
of the denotation: `OH` copies its argument `2[v]` into `9[v]` and writes neither elsewhere, `OS`
copies `3[v]` into `11[v]`, and `Ogen` and `OT` write none of `2`, `3`, `9` and `11`. -/
theorem fdhCvG₃R_keep (ρ : ParamVal) (qH qS : ℕ) (st : DenSt (fdhCvSig P))
    (o : FdhCvOrc) (i : fdhCvIdx qH qS o) (a : fdhCvArg P o)
    (r : DenSt (fdhCvSig P) × CvRet ((fdhCvIface P qH qS).Res o) × List (fdhCvIface P qH qS).Ev)
    (hst : (fdhCvG₃R P qH qS).DenInv st ∧ fdhCvValInv P st.mem)
    (hr : (((fdhCvG₃R P qH qS).den ρ (fdhCvEnc P qH qS)).body st o i a).Returns r) :
    (fdhCvG₃R P qH qS).DenInv r.1 ∧ fdhCvValInv P r.1.mem := by
  refine ⟨Pkg.den_body_inv ρ (Pkg.wfB_sound _ (fdhCvG₃R_wfB P qH qS)) ImpSig.wellSized_empty
    (fdhCvG₃R_argsSized P qH qS) hst.1 o i a r hr, ?_⟩
  simp only [Pkg.den] at hr
  split at hr
  · obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
    exact hst.2
  · rename_i ι xs b h
    obtain ⟨⟨out, s'⟩, hx, hr'⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
    change fdhCvValInv P s'.1
    have hat := Pkg.callProg_writes_at ρ _ rfl _ ι xs _ b _ hx
    have hcall : ∀ y, y ∉ xs.map Prod.fst → y ∉ b.defs → s'.1.arr y = st.mem.arr y :=
      fun y hy hb =>
        Pkg.callProg_arr ρ y _ _ ι xs _ b (by simp [fdhCvG₃R, fdhCvG₃]) hy hb _ hx
    have h9 := fun w => (hst.2 w).1
    have h11 := fun w => (hst.2 w).2
    rcases fdhCvG₃R_inst ρ qH qS hst.1 h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, v, rfl, rfl, rfl⟩ | ⟨rfl, v, rfl, rfl, rfl⟩
    · intro w
      have e9 := hcall 9 (by change (9 : Var) ∉ ([] : List Var); decide) (by simp [Body.defs])
      have e2 := hcall 2 (by change (2 : Var) ∉ ([] : List Var); decide) (by simp [Body.defs])
      have e11 := hcall 11 (by change (11 : Var) ∉ ([] : List Var); decide) (by simp [Body.defs])
      have e3 := hcall 3 (by change (3 : Var) ∉ ([] : List Var); decide) (by simp [Body.defs])
      rw [e9, e2, e11, e3]
      exact hst.2 w
    · intro w
      have hd : ∀ y, y ∉ ([7, 18, 19, 20] : List Var) → y ∉ (fdhCvOT₃R P).defs := fun y hy hm => by
        simp only [fdhCvOT₃R, fdhCvOT₃With, fdhCvOTTest, fdhCvOT₄Test₂, Body.defs, Branches.defs,
          List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
        aesop
      have e9 := hcall 9 (by change (9 : Var) ∉ ([5, 6] : List Var); decide) (hd 9 (by decide))
      have e2 := hcall 2 (by change (2 : Var) ∉ ([5, 6] : List Var); decide) (hd 2 (by decide))
      have e11 := hcall 11 (by change (11 : Var) ∉ ([5, 6] : List Var); decide) (hd 11 (by decide))
      have e3 := hcall 3 (by change (3 : Var) ∉ ([5, 6] : List Var); decide) (hd 3 (by decide))
      rw [e9, e2, e11, e3]
      exact hst.2 w
    · intro w
      refine ⟨fun hw => ?_, ?_⟩
      · by_cases hwv : w = [v]
        · subst hwv
          exact fdhCvG₃R_callProg_copy ρ qH qS _ 0 v 2 9 _ _
            (match fdhCvOH₃ P with
              | .assign _ _ k => k
              | b => b) (by decide)
            (by simp [fdhCvOH₃, Body.defs, Branches.defs]) _ hx
        · rw [hat 9 w hwv] at hw ⊢
          rw [hat 2 w hwv]
          exact h9 w hw
      · rw [hcall 11 (by change (11 : Var) ∉ ([2] : List Var); decide)
          (by simp [fdhCvOH₃, Body.defs, Branches.defs]),
          hcall 3 (by change (3 : Var) ∉ ([2] : List Var); decide)
          (by simp [fdhCvOH₃, Body.defs, Branches.defs])]
        exact h11 w
    · intro w
      refine ⟨?_, fun hw => ?_⟩
      · rw [hcall 9 (by change (9 : Var) ∉ ([3] : List Var); decide)
          (by simp [fdhCvOS₃, Body.defs, Branches.defs]),
          hcall 2 (by change (2 : Var) ∉ ([3] : List Var); decide)
          (by simp [fdhCvOS₃, Body.defs, Branches.defs])]
        exact h9 w
      · by_cases hwv : w = [v]
        · subst hwv
          exact fdhCvG₃R_callProg_copy ρ qH qS _ 1 v 3 11 _ _
            (match fdhCvOS₃ P with
              | .assign _ _ k => k
              | b => b) (by decide)
            (by simp [fdhCvOS₃, Body.defs, Branches.defs]) _ hx
        · rw [hat 11 w hwv] at hw ⊢
          rw [hat 3 w hwv]
          exact h11 w hw

/-- A write of one variable writes no other. -/
theorem fdhCv_noWr_single (ĩ : List ℕ) (y z : Var) (v : Val (fdhCvSig P)) (h : y ≠ z) :
    (CvOp.write ĩ [(y, v)] : CvOp (fdhCvSig P) (ImpSig.empty (fdhCvSig P))).NoWr z :=
  fun b hb => by
    rw [List.mem_singleton] at hb
    subst hb
    exact h

variable (P) in
/-- **Game 3 without `17 <- 5` and game 4 realize each other with bound `0`**: on the states of the
invariant of the values (kept by every call, `fdhCvG₃R_keep`), the call programs of the two games
simulate each other under the map replacing the values of `9` and `11` by the constant
(`fdhCvOH₃_sim`, `fdhCvOS₃_sim`, `fdhCvOT₃R_sim`; `Ogen` runs alike, `fdhCvCstMap_sim`). -/
theorem fdhCvG₃R_indist_G₄ (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₃R P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₄ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0 := by
  rw [← fdhCvG₃R_mapBody P qH qS]
  refine Pkg.indist_mapBody ρ (fdhCvEnc P qH qS) (fdhCvG₃R P qH qS) (fdhCvCstT P)
    (fdhCvCstMap P) (fun st => (fdhCvG₃R P qH qS).DenInv st ∧ fdhCvValInv P st.mem)
    ⟨Pkg.denInv_initSt _, fun w => by simp [Pkg.initSt, Pkg.initMem]⟩
    (by rw [fdhCvCstMap, mapArr_initMem, mapArr_initMem]) (fun st _ o ĩ _ => ?_)
    (fun st o i a r hst hr => fdhCvG₃R_keep P ρ qH qS st o i a r hst hr)
    fun st o i a ι xs b hst h => ?_
  · unfold Pkg.guardOk
    cases hgd : (fdhCvG₃R P qH qS).guard? ρ st.avail o ĩ with
    | none => rfl
    | some r =>
      obtain ⟨ι, gd⟩ := r
      obtain ⟨xs, b, hdc⟩ := Pkg.allDecl_guard? ρ (fdhCvG₃R P qH qS)
        (p := fun _ _ g => g.isEmpty) rfl hgd
      simp only [List.isEmpty_iff] at hdc
      subst hdc
      rfl
  · unfold Pkg.callProg
    have hpre : (if st.started then (PFunctor.FreeM.pure () : Prog (fdhCvSig P)
        (ImpSig.empty (fdhCvSig P)) Unit) else (fdhCvG₃R P qH qS).initProg) = .pure () := by
      cases st.started <;> rfl
    rw [hpre]
    have h9 := fun w => (hst.2 w).1
    have h11 := fun w => (hst.2 w).2
    rcases fdhCvG₃R_inst ρ qH qS hst.1 h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, v, rfl, rfl, rfl⟩ | ⟨rfl, v, rfl, rfl, rfl⟩
    · have hT : fdhCvCstT P (.sample 1 FdhCvTy.seed (.assign 8 (.app FdhCvFn.pkgen [.var 1 []])
          (.assign 4 (.app FdhCvFn.skgen [.var 1 []]) (.ret [.var 8 []] 1)))) =
          .sample 1 FdhCvTy.seed (.assign 8 (.app FdhCvFn.pkgen [.var 1 []])
            (.assign 4 (.app FdhCvFn.skgen [.var 1 []]) (.ret [.var 8 []] 1))) := by
        rw [fdhCvCstT, Body.replaceEq_of_ne (b₀ := fdhCvOT₃R P) (b₁ := fdhCvOT₄ P)
            (by simp [fdhCvOT₃R, fdhCvOT₃With]),
          Body.replaceEq_of_ne (b₀ := fdhCvOS₃ P) (b₁ := fdhCvOS₄ P) (by simp [fdhCvOS₃]),
          Body.replaceEq_of_ne (b₀ := fdhCvOH₃ P) (b₁ := fdhCvOH₄ P) (by simp [fdhCvOH₃])]
      rw [hT]
      refine fdhCvCstMap_sim_write ρ (by simp) (fdhCvCstMap_sim ρ _ ?_ _)
      simp only [Body.lower]
      refine ⟨⟨trivial, trivial, trivial⟩, fun _ => ⟨⟨trivial,
        fdhCv_noWr_single _ 1 9 _ (by decide), fdhCv_noWr_single _ 1 11 _ (by decide)⟩, fun _ =>
        ⟨⟨fun x hx hmem => ?_, trivial, trivial⟩, fun _ => ⟨⟨trivial,
          fdhCv_noWr_single _ 8 9 _ (by decide), fdhCv_noWr_single _ 8 11 _ (by decide)⟩, fun _ =>
          ⟨⟨fun x hx hmem => ?_, trivial, trivial⟩, fun _ => ⟨⟨trivial,
            fdhCv_noWr_single _ 4 9 _ (by decide), fdhCv_noWr_single _ 4 11 _ (by decide)⟩,
            fun _ => ⟨⟨fun x hx hmem => ?_, trivial, trivial⟩, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩
      all_goals
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> simp [Exp.occursList, Exp.occurs] at hx
    · rw [fdhCvCstT_OT]
      refine fdhCvCstMap_sim_write ρ (fun b hb => ?_) (fdhCvOT₃R_sim ρ _ (fun w hw => ?_)
        fun w hw => ?_)
      · have : b.1 ∈ ([5, 6] : List Var) := (List.of_mem_zip hb).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with h | h <;> rw [h] <;> decide
      · rw [Mem.write_arr_eq_of_not_mem _ 9 _ _ (by change (9 : Var) ∉ ([5, 6] : List Var); decide)]
          at hw ⊢
        rw [Mem.write_arr_eq_of_not_mem _ 2 _ _ (by change (2 : Var) ∉ ([5, 6] : List Var); decide)]
        exact h9 w hw
      · rw [Mem.write_arr_eq_of_not_mem _ 11 _ _
          (by change (11 : Var) ∉ ([5, 6] : List Var); decide)] at hw ⊢
        rw [Mem.write_arr_eq_of_not_mem _ 3 _ _ (by change (3 : Var) ∉ ([5, 6] : List Var); decide)]
        exact h11 w hw
    · rw [fdhCvCstT_OH]
      refine fdhCvCstMap_sim_write ρ (fun b hb => ?_) (fdhCvOH₃_sim ρ v _ ?_ (fun w hw h => ?_)
        fun w h => ?_)
      · have : b.1 ∈ ([2] : List Var) := (List.of_mem_zip hb).1
        rw [List.mem_singleton] at this
        rw [this]
        decide
      · exact Mem.write_isSome_of_mem _ _ _ _ (by change (2 : Var) ∈ ([2] : List Var); simp)
      · dsimp only at h ⊢
        rw [Mem.write_arr_of_not_mem st.mem (IdxEnv.vals [(0, v)]) _ 9 w (Or.inr hw)] at h ⊢
        rw [Mem.write_arr_of_not_mem st.mem (IdxEnv.vals [(0, v)]) _ 2 w (Or.inr hw)]
        exact h9 w h
      · rw [Mem.write_arr_eq_of_not_mem _ 11 _ _
          (by change (11 : Var) ∉ ([2] : List Var); decide)] at h ⊢
        rw [Mem.write_arr_eq_of_not_mem _ 3 _ _
          (by change (3 : Var) ∉ ([2] : List Var); decide)]
        exact h11 w h
    · rw [fdhCvCstT_OS]
      refine fdhCvCstMap_sim_write ρ (fun b hb => ?_) (fdhCvOS₃_sim ρ v _ ?_ (fun w hw h => ?_)
        fun w h => ?_)
      · have : b.1 ∈ ([3] : List Var) := (List.of_mem_zip hb).1
        rw [List.mem_singleton] at this
        rw [this]
        decide
      · exact Mem.write_isSome_of_mem _ _ _ _ (by change (3 : Var) ∈ ([3] : List Var); simp)
      · dsimp only at h ⊢
        rw [Mem.write_arr_of_not_mem st.mem (IdxEnv.vals [(1, v)]) _ 11 w (Or.inr hw)] at h ⊢
        rw [Mem.write_arr_of_not_mem st.mem (IdxEnv.vals [(1, v)]) _ 3 w (Or.inr hw)]
        exact h11 w h
      · rw [Mem.write_arr_eq_of_not_mem _ 9 _ _
          (by change (9 : Var) ∉ ([3] : List Var); decide)] at h ⊢
        rw [Mem.write_arr_eq_of_not_mem _ 2 _ _
          (by change (2 : Var) ∉ ([3] : List Var); decide)]
        exact h9 w h

variable (P) in
/-- **Games 3 and 4 of the FDH trace realize each other with bound `0`**: CryptoVerif's
`remove assignments of findcond` from game 3 to game 4, through game 3 without `17 <- 5`
(`fdhCvG₃_indist_G₃R`), then the reads of `9` and `11` in the finds replaced by the arguments
`2` and `3` they copy, with the values of `9` and `11` replaced by the constant
(`fdhCvG₃R_indist_G₄`). -/
theorem fdhCvG₃_indist_G₄ (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₃ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₄ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0 := by
  have h := (fdhCvG₃_indist_G₃R P qH qS ρ).trans (fdhCvG₃R_indist_G₄ P qH qS ρ)
  simpa using h

end CstMap

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH
