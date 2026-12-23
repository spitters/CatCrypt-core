/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.FDHYieldBranch
public import CatCryptCore.GameLang.FDHMove
public import CatCryptCore.GameLang.InstDecls
public import CatCryptCore.GameLang.Pass.Event

/-!
# FDH game 4 to game 5: `simplify` shrinks the defined conditions

CryptoVerif's `simplify` from game 4 to game 5 of the trace of `fdh.ocv` replaces the forgery test
of the second branch of the `find` of `OT` by `yield` (`GameLang/FDHYieldBranch.lean`) and shrinks
the defined conditions of the finds of `OH`, `OS` and `OT`: a branch over the arguments of `OH`
requires `14[u]` and `2[u]` in place of `9[u]`, and a branch over the arguments of `OS` requires
`12[u]` and `3[u]` in place of `11[u]`. The step needs an invariant over the arrays: `OH` assigns
`9` at its indices before it draws `14` there, and `OS` assigns `11` before it draws `12`, so
`14[w]` is defined only where `9[w]` is and `12[w]` only where `11[w]` is (`fdhCvDefInv`). Every
call keeps the invariant (`fdhCvG₄Y_keep`: a call writes its arrays at its indices only,
`fdhCvG₄Y_callProg_at`), and on its states the finds of the two games draw alike
(`fdhCvDefInv_holds`, `FindQ.dist_eq_of_holds`), so the games realize each other through
`Pkg.indist_mapBody`.

## Main results

* `FindQ.dist_eq_of_holds` — two finds with the same index variables draw alike where their branch
  conditions hold at the same candidates.
* `fdhCvOH₄`, `fdhCvOS₄`, `fdhCvShrinkT`, `fdhCvG₄Y_mapBody` — the bodies of game 4 and game 5
  as game 4 with the test replaced and its bodies mapped.
* `fdhCvDefInv`, `fdhCvDefInv_holds`, `fdhCvDefInv_write` — the invariant, the defined conditions
  it shrinks, and the writes that keep it.
* `fdhCvOH₄_sim`, `fdhCvOS₄_sim`, `fdhCvOT₄Y_sim` — the bodies simulate their images on the
  invariant.
* `Pkg.callProg_writes_at`, `Pkg.callProg_defines_assign` — a call of a game without draws of
  the first activation writes at its indices only, and defines the variable it assigns first.
* `fdhCvG₄Y_callProg_at`, `fdhCvG₄Y_callProg_assign`, `fdhCvG₄Y_keep` — the calls keep the
  invariant.
* `fdhCvG₄Y_indist_G₅`, `fdhCvG₄_indist_G₅` — games 4 and 5 realize each other with bound
  `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

/-- **Finds with the same candidates draw alike**: two branch-condition lists with the same index
variables and bounds draw alike at two memories where their conditions hold at the same
candidates. -/
theorem FindQ.dist_eq_of_holds {S : CvSig} (ρ : ParamVal) (q q' : FindQ S) (m m' : Mem S)
    (ι : IdxEnv) (hus : q.map Prod.fst = q'.map Prod.fst)
    (h : ∀ (j : ℕ) (br br' : FindBr S), q[j]? = some br → q'[j]? = some br' → ∀ vs,
      br.holds m ι vs = br'.holds m' ι vs) :
    q.dist ρ m ι = q'.dist ρ m' ι := by
  have hc : q.cands ρ = q'.cands ρ := by
    have key : ∀ q₀ : FindQ S, q₀.cands ρ = (q₀.map Prod.fst).zipIdx.flatMap fun bj =>
        (tuples (bj.1.map fun u => ρ u.2)).map fun vs => (bj.2, vs) := by
      intro q₀
      simp [FindQ.cands, List.zipIdx_map, List.flatMap_map]
    rw [key, key, hus]
  have hlen : q.length = q'.length := by simpa using congrArg List.length hus
  let F : (C : List (ℕ × List ℕ)) → (ℕ × List ℕ → Bool) →
      PMF (Option (ℕ × List ℕ)) :=
    fun C c => (cvFind fun k : Fin C.length => c C[k]).map (Option.map fun k => C[k])
  have e₁ : q.dist ρ m ι = F (q.cands ρ) fun jv =>
      match q[jv.1]? with
      | some br => br.holds m ι jv.2
      | none => false := rfl
  have e₂ : q'.dist ρ m' ι = F (q'.cands ρ) fun jv =>
      match q'[jv.1]? with
      | some br => br.holds m' ι jv.2
      | none => false := rfl
  have hfun : (fun jv : ℕ × List ℕ =>
      match q[jv.1]? with
      | some br => br.holds m ι jv.2
      | none => false) = (fun jv : ℕ × List ℕ =>
      match q'[jv.1]? with
      | some br => br.holds m' ι jv.2
      | none => false) := by
    funext jv
    cases h₁ : q[jv.1]? with
    | none =>
      cases h₂ : q'[jv.1]? with
      | none => rfl
      | some br' =>
        rw [List.getElem?_eq_none_iff] at h₁
        have := (List.getElem?_eq_some_iff.1 h₂).1
        omega
    | some br =>
      cases h₂ : q'[jv.1]? with
      | none =>
        rw [List.getElem?_eq_none_iff] at h₂
        have := (List.getElem?_eq_some_iff.1 h₁).1
        omega
      | some br' => exact h _ br br' h₁ h₂ _
  rw [e₁, e₂, hc, hfun]

end CatCrypt.GameLang

namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH

open CatCrypt.GameLang CatCrypt.Crypto CatCrypt.Crypto.UCTransparent

variable (P : FdhCvPrims)

/-- The body of `OH` in game 4. -/
def fdhCvOH₄ : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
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
       (.sample 14 FdhCvTy.D (.ret [.var 14 [.idx 0]] 2))))

/-- The body of `OS` in game 4. -/
def fdhCvOS₄ : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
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
          (.ret [.app FdhCvFn.invf [.var 4 [], .var 12 [.idx 1]]] 3))))

/-- The map of bodies from game 4 with the test of `OT` replaced to game 5: the defined conditions
of the finds of `OH`, `OS` and `OT` shrink. -/
noncomputable def fdhCvShrinkT (b : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P))) :
    Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)) :=
  Body.replaceEq (fdhCvOH₄ P) (fdhCvOH₅ P) (Body.replaceEq (fdhCvOS₄ P) (fdhCvOS₅ P)
    (Body.replaceEq (fdhCvOT₄Y P) (fdhCvOT₅ P) b))

/-- **Game 5 is game 4 with the test of `OT` replaced and its bodies mapped.** -/
theorem fdhCvG₄Y_mapBody (qH qS : ℕ) :
    (fdhCvG₄Y P qH qS).mapBody (fdhCvShrinkT P) = fdhCvG₅ P qH qS := by
  simp [fdhCvG₄Y, fdhCvG₅, fdhCvG₄, fdhCvOHOS₄, Pkg.mapBody, OSet.mapBody, fdhCvShrinkT,
    Body.replaceEq, fdhCvOH₄, fdhCvOS₄, fdhCvOH₅, fdhCvOS₅, fdhCvOH₆, fdhCvOS₆,
    fdhCvOT₄Y,
    fdhCvOT₄With, fdhCvOT₅, fdhCvOTTest]

/-! ## The invariant over the arrays -/

/-- **The invariant over the arrays of games 4 and 5**: the hash value `14[w]` of `OH` is defined
only where `9[w]` is, and the hash value `12[w]` of `OS` only where `11[w]` is. -/
def fdhCvDefInv (m : Mem (fdhCvSig P)) : Prop :=
  ∀ w, ((m.arr 14 w).isSome → (m.arr 9 w).isSome) ∧
    ((m.arr 12 w).isSome → (m.arr 11 w).isSome)

variable {P}

/-- **The defined conditions shrink**: at a memory of the invariant, a branch condition requiring
`a[Ĩ]`, `b[Ĩ]` and `c[Ĩ]`, where `c` defined implies `b` defined, holds where the condition
requiring `c[Ĩ]` and `a[Ĩ]` holds, for index variables other than `b` and `c`. -/
theorem fdhCvDefInv_holds {m : Mem (fdhCvSig P)} (hm : fdhCvDefInv P m) (ι : IdxEnv)
    (us : List (Var × ParamId)) (a b c : Var) (ix : List (Exp (fdhCvSig P)))
    (cond : Exp (fdhCvSig P)) (hbc : (b = 9 ∧ c = 14) ∨ (b = 11 ∧ c = 12))
    (hus : ∀ u ∈ us, u.1 ≠ b ∧ u.1 ≠ c) (vs : List ℕ) :
    FindBr.holds m ι (us, [(a, ix), (b, ix), (c, ix)], cond) vs =
      FindBr.holds m ι (us, [(c, ix), (a, ix)], cond) vs := by
  have hw : ∀ x, x = b ∨ x = c →
      (m.write ι.vals (findBind us vs)).arr x = m.arr x := fun x hx =>
    Mem.write_arr_eq_of_not_mem ι.vals x _ m fun h => by
      obtain ⟨⟨y, v⟩, hy, rfl⟩ := List.mem_map.1 h
      obtain ⟨u, hu, e⟩ := mem_findBind hy
      have := hus u hu
      rcases hx with rfl | rfl
      · exact this.1 e.symm
      · exact this.2 e.symm
  have himp : ∀ w, ((m.write ι.vals (findBind us vs)).arr c w).isSome →
      ((m.write ι.vals (findBind us vs)).arr b w).isSome := by
    intro w
    rw [hw b (Or.inl rfl), hw c (Or.inr rfl)]
    rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hm w).1
    · exact (hm w).2
  simp only [FindBr.holds, List.all_cons, List.all_nil, Bool.and_true, Mem.env]
  generalize (m.write ι.vals (findBind us vs)) = m' at himp ⊢
  generalize Exp.evalList _ ix = ev
  have := himp (ev.map (fdhCvSig P).valIdx)
  cases h₁ : (m'.arr a (ev.map (fdhCvSig P).valIdx)).isSome <;>
    cases h₂ : (m'.arr b (ev.map (fdhCvSig P).valIdx)).isSome <;>
    cases h₃ : (m'.arr c (ev.map (fdhCvSig P).valIdx)).isSome <;> simp_all

/-- Writes of variables other than `14` and `12` keep the invariant. -/
theorem fdhCvDefInv_write {m : Mem (fdhCvSig P)} (hm : fdhCvDefInv P m) (ĩ : List ℕ)
    (bs : List (Var × Val (fdhCvSig P))) (hbs : ∀ b ∈ bs, b.1 ≠ 14 ∧ b.1 ≠ 12) :
    fdhCvDefInv P (m.write ĩ bs) := by
  have h14 : (m.write ĩ bs).arr 14 = m.arr 14 := Mem.write_arr_eq_of_not_mem ĩ 14 bs m fun h => by
    obtain ⟨b, hb, e⟩ := List.mem_map.1 h
    exact (hbs b hb).1 e
  have h12 : (m.write ĩ bs).arr 12 = m.arr 12 := Mem.write_arr_eq_of_not_mem ĩ 12 bs m fun h => by
    obtain ⟨b, hb, e⟩ := List.mem_map.1 h
    exact (hbs b hb).2 e
  intro w
  rw [h14, h12]
  exact ⟨fun h => Mem.write_isSome _ _ _ _ _ ((hm w).1 h),
    fun h => Mem.write_isSome _ _ _ _ _ ((hm w).2 h)⟩

/-- **The bodies of `OH` in games 4 and 5 simulate each other** from a memory of the invariant:
after the assignment of `9`, their finds draw alike (`fdhCvDefInv_holds`). -/
theorem fdhCvOH₄_sim (ρ : ParamVal) (ι : IdxEnv) (s : HSt (fdhCvSig P))
    (hs : fdhCvDefInv P s.1) :
    Sim ρ id id ((fdhCvOH₄ P).lower ρ ι) ((fdhCvOH₅ P).lower ρ ι) s s := by
  simp only [fdhCvOH₄, fdhCvOH₅, fdhCvOH₆, Body.lower]
  refine sim_read rfl (sim_write (sim_find ?_ fun r _ => by
    rcases r with _ | ⟨_ | _ | j, vs⟩ <;> rfl))
  refine (FindQ.dist_eq_of_holds ρ _ _ _ _ ι ?_ fun j br br' h₁ h₂ vs => ?_).symm
  · rfl
  have hm : ∀ v, fdhCvDefInv P (s.1.write ι.vals [(9, v)]) := fun v =>
    fdhCvDefInv_write hs ι.vals _ (by simp)
  rcases j with _ | _ | j
  · simp only [Branches.query, List.getElem?_cons_zero, Option.some.injEq] at h₁ h₂
    subst h₁ h₂
    exact fdhCvDefInv_holds (hm _) ι _ 2 9 14 _ _ (Or.inl ⟨rfl, rfl⟩) (by simp) vs
  · simp only [Branches.query, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at h₁ h₂
    subst h₁ h₂
    exact fdhCvDefInv_holds (hm _) ι _ 3 11 12 _ _ (Or.inr ⟨rfl, rfl⟩) (by simp) vs
  · simp [Branches.query] at h₁

/-- **The bodies of `OS` in games 4 and 5 simulate each other** from a memory of the invariant:
after the assignment of `11`, their finds draw alike (`fdhCvDefInv_holds`). -/
theorem fdhCvOS₄_sim (ρ : ParamVal) (ι : IdxEnv) (s : HSt (fdhCvSig P))
    (hs : fdhCvDefInv P s.1) :
    Sim ρ id id ((fdhCvOS₄ P).lower ρ ι) ((fdhCvOS₅ P).lower ρ ι) s s := by
  simp only [fdhCvOS₄, fdhCvOS₅, fdhCvOS₆, Body.lower]
  refine sim_read rfl (sim_write (sim_find ?_ fun r _ => by
    rcases r with _ | ⟨_ | _ | j, vs⟩ <;> rfl))
  refine (FindQ.dist_eq_of_holds ρ _ _ _ _ ι ?_ fun j br br' h₁ h₂ vs => ?_).symm
  · rfl
  have hm : ∀ v, fdhCvDefInv P (s.1.write ι.vals [(11, v)]) := fun v =>
    fdhCvDefInv_write hs ι.vals _ (by simp)
  rcases j with _ | _ | j
  · simp only [Branches.query, List.getElem?_cons_zero, Option.some.injEq] at h₁ h₂
    subst h₁ h₂
    exact fdhCvDefInv_holds (hm _) ι _ 2 9 14 _ _ (Or.inl ⟨rfl, rfl⟩) (by simp) vs
  · simp only [Branches.query, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at h₁ h₂
    subst h₁ h₂
    exact fdhCvDefInv_holds (hm _) ι _ 3 11 12 _ _ (Or.inr ⟨rfl, rfl⟩) (by simp) vs
  · simp [Branches.query] at h₁

/-- **The bodies of `OT` in game 4 with the test replaced and in game 5 simulate each other** from
a memory of the invariant: after the assignment of `18`, their finds draw alike
(`fdhCvDefInv_holds`). -/
theorem fdhCvOT₄Y_sim (ρ : ParamVal) (ι : IdxEnv) (s : HSt (fdhCvSig P))
    (hs : fdhCvDefInv P s.1) :
    Sim ρ id id ((fdhCvOT₄Y P).lower ρ ι) ((fdhCvOT₅ P).lower ρ ι) s s := by
  simp only [fdhCvOT₄Y, fdhCvOT₄With, fdhCvOT₅, fdhCvOTTest, Body.lower]
  refine sim_read rfl (sim_write (sim_find ?_ fun r _ => by
    rcases r with _ | ⟨_ | _ | j, vs⟩ <;> rfl))
  refine (FindQ.dist_eq_of_holds ρ _ _ _ _ ι ?_ fun j br br' h₁ h₂ vs => ?_).symm
  · rfl
  have hm : ∀ v, fdhCvDefInv P (s.1.write ι.vals [(18, v)]) := fun v =>
    fdhCvDefInv_write hs ι.vals _ (by simp)
  rcases j with _ | _ | j
  · simp only [Branches.query, List.getElem?_cons_zero, Option.some.injEq] at h₁ h₂
    subst h₁ h₂
    exact fdhCvDefInv_holds (hm _) ι _ 2 9 14 _ _ (Or.inl ⟨rfl, rfl⟩) (by simp) vs
  · simp only [Branches.query, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at h₁ h₂
    subst h₁ h₂
    exact fdhCvDefInv_holds (hm _) ι _ 3 11 12 _ _ (Or.inr ⟨rfl, rfl⟩) (by simp) vs
  · simp [Branches.query] at h₁

/-! ## The calls keep the invariant -/

/-- **A call of a game without draws of the first activation writes its arrays at its indices
only.** -/
theorem _root_.CatCrypt.GameLang.Pkg.callProg_writes_at {S : CvSig} {I : CvIface} (ρ : ParamVal)
    (G : Game S I)
    (hG : G.init = []) (started : Bool) (ι : IdxEnv) (xs : List (Var × S.Ty)) (vs : List (Val S))
    (b : Body S (ImpSig.empty S)) (s : HSt S) {out : Out S} {s' : HSt S}
    (hx : (Prog.run (memH ρ) (G.callProg ρ started ι xs vs b) s).Returns (out, s')) (x : Var)
    (w : List ℕ) (hw : w ≠ ι.vals) : s'.1.arr x w = s.1.arr x w := by
  have hsafe : Prog.Safe (memH ρ) (fun op _ => op.WritesIn ι.vals (xs.map Prod.fst ++ b.defs))
      (fun _ _ => True) (G.callProg ρ started ι xs vs b) s := by
    unfold Pkg.callProg
    refine Prog.Safe.bind _ _ _ (mid := fun _ _ => True) ?_ fun _ _ _ =>
      ⟨⟨rfl, fun bv hbv => List.mem_append_left _ (List.of_mem_zip hbv).1⟩, fun r _ =>
        Prog.Safe.mono (fun op _ hop => ?_) (fun _ _ _ => trivial) _ _
          (Body.lower_writes ρ ι b.defs b (fun _ h => h) r.2)⟩
    · cases started
      · simp only [Pkg.initProg, hG, initFold, List.foldr_nil, Bool.false_eq_true, ↓reduceIte]
        trivial
      · exact trivial
    · cases op
      case write w' bs' => exact ⟨hop.1, fun bv hbv => List.mem_append_right _ (hop.2 bv hbv)⟩
      all_goals trivial
  obtain ⟨bs, -, e⟩ := Prog.run_arr ρ _ s hsafe hx
  rw [e]
  exact Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inr hw)

/-- **A call of a game without draws of the first activation whose body starts with an
assignment of `x` ends with `x` defined at its indices.** -/
theorem _root_.CatCrypt.GameLang.Pkg.callProg_defines_assign {S : CvSig} {I : CvIface}
    (ρ : ParamVal) (G : Game S I)
    (hG : G.init = []) (started : Bool) (ι : IdxEnv) (xs : List (Var × S.Ty)) (vs : List (Val S))
    (x : Var) (M : Exp S) (k : Body S (ImpSig.empty S)) (s : HSt S) {out : Out S} {s' : HSt S}
    (hx : (Prog.run (memH ρ) (G.callProg ρ started ι xs vs (.assign x M k)) s).Returns
      (out, s')) :
    (s'.1.arr x ι.vals).isSome := by
  have hsafe : Prog.Safe (memH ρ) (fun _ _ => True) (fun _ s' => (s'.1.arr x ι.vals).isSome)
      (G.callProg ρ started ι xs vs (.assign x M k)) s := by
    unfold Pkg.callProg
    refine Prog.Safe.bind _ _ _ (mid := fun _ _ => True) ?_ fun _ _ _ =>
      ⟨trivial, fun r _ => ?_⟩
    · cases started
      · simp only [Pkg.initProg, hG, initFold, List.foldr_nil, Bool.false_eq_true, ↓reduceIte]
        trivial
      · exact trivial
    · simp only [Body.lower]
      refine ⟨trivial, fun r₁ _ => ⟨trivial, fun r₂ hr₂ => ?_⟩⟩
      refine Prog.safe_grow ρ (fun s => (s.1.arr x ι.vals).isSome) (fun _ _ hg h => hg _ _ h) _ _
        ?_
      rw [memH_write_eq ρ hr₂]
      exact Mem.write_isSome_of_mem _ _ _ _ (by simp)
  exact Prog.returns_of_safe _ _ hsafe hx

variable (P) in
/-- A call of game 4 with the test replaced writes its arrays at its indices only. -/
theorem fdhCvG₄Y_callProg_at (ρ : ParamVal) (qH qS : ℕ) (started : Bool) (ι : IdxEnv)
    (xs : List (Var × (fdhCvSig P).Ty)) (vs : List (Val (fdhCvSig P)))
    (b : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P))) (s : HSt (fdhCvSig P))
    {out : Out (fdhCvSig P)} {s' : HSt (fdhCvSig P)}
    (hx : (Prog.run (memH ρ) ((fdhCvG₄Y P qH qS).callProg ρ started ι xs vs b) s).Returns
      (out, s')) (x : Var) (w : List ℕ) (hw : w ≠ ι.vals) : s'.1.arr x w = s.1.arr x w :=
  Pkg.callProg_writes_at ρ _ rfl started ι xs vs b s hx x w hw

variable (P) in
/-- A call of game 4 with the test replaced whose body starts with an assignment of `x` ends with
`x` defined at its indices. -/
theorem fdhCvG₄Y_callProg_assign (ρ : ParamVal) (qH qS : ℕ) (started : Bool) (ι : IdxEnv)
    (xs : List (Var × (fdhCvSig P).Ty)) (vs : List (Val (fdhCvSig P))) (x : Var)
    (M : Exp (fdhCvSig P)) (k : Body (fdhCvSig P) (ImpSig.empty (fdhCvSig P)))
    (s : HSt (fdhCvSig P)) {out : Out (fdhCvSig P)} {s' : HSt (fdhCvSig P)}
    (hx : (Prog.run (memH ρ)
      ((fdhCvG₄Y P qH qS).callProg ρ started ι xs vs (.assign x M k)) s).Returns (out, s')) :
    (s'.1.arr x ι.vals).isSome :=
  Pkg.callProg_defines_assign ρ _ rfl started ι xs vs x M k s hx

variable (P) in
/-- **The calls of game 4 with the test replaced keep the invariant**: `OH` writes `14` only at its
indices, after the assignment of `9` there; `OS` writes `12` only at its indices, after the
assignment of `11` there; `Ogen` and `OT` write neither. -/
theorem fdhCvG₄Y_keep (ρ : ParamVal) (qH qS : ℕ) (st : DenSt (fdhCvSig P))
    (o : FdhCvOrc) (i : fdhCvIdx qH qS o) (a : fdhCvArg P o)
    (r : DenSt (fdhCvSig P) × CvRet ((fdhCvIface P qH qS).Res o) × List (fdhCvIface P qH qS).Ev)
    (hst : fdhCvDefInv P st.mem)
    (hr : (((fdhCvG₄Y P qH qS).den ρ (fdhCvEnc P qH qS)).body st o i a).Returns r) :
    fdhCvDefInv P r.1.mem := by
  simp only [Pkg.den] at hr
  split at hr
  · obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr
    exact hst
  · rename_i ι xs b h
    obtain ⟨⟨out, s'⟩, hx, hr'⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr'
    change fdhCvDefInv P s'.1
    have hdec := Pkg.inst?_mem_decls ρ _ h
    have hat := fdhCvG₄Y_callProg_at P ρ qH qS _ ι xs _ b _ hx
    have hg : ∀ x w, (st.mem.arr x w).isSome → (s'.1.arr x w).isSome :=
      fun x w => Prog.run_isSome ρ _ _ hx x w
    have hun : ∀ y x, (s'.1.arr y = st.mem.arr y) →
        (∀ w, (st.mem.arr y w).isSome → (st.mem.arr x w).isSome) →
        ∀ w, (s'.1.arr y w).isSome → (s'.1.arr x w).isSome := fun y x e himp w hw =>
      hg x w (himp w (by rw [← e]; exact hw))
    have hloc : ∀ y x, (s'.1.arr x ι.vals).isSome →
        (∀ w, (st.mem.arr y w).isSome → (st.mem.arr x w).isSome) →
        ∀ w, (s'.1.arr y w).isSome → (s'.1.arr x w).isSome := fun y x hx' himp w hw => by
      by_cases hw' : w = ι.vals
      · subst hw'
        exact hx'
      · rw [hat x w hw']
        rw [hat y w hw'] at hw
        exact himp w hw
    have hcall : ∀ y, y ∉ xs.map Prod.fst → y ∉ b.defs → s'.1.arr y = st.mem.arr y :=
      fun y hy hb =>
        Pkg.callProg_arr ρ y _ _ ι xs _ b (by simp [fdhCvG₄Y, fdhCvG₄]) hy hb _ hx
    have h₉ : ∀ w, (st.mem.arr 14 w).isSome → (st.mem.arr 9 w).isSome := fun w => (hst w).1
    have h₁₁ : ∀ w, (st.mem.arr 12 w).isSome → (st.mem.arr 11 w).isSome :=
      fun w => (hst w).2
    simp only [Pkg.decls, OSet.decls, fdhCvG₄Y, fdhCvOHOS₄, fdhCvG₄, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append, List.mem_cons,
      List.not_mem_nil, or_false] at hdec
    rcases hdec with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · intro w
      exact ⟨hun 14 9 (hcall 14 (by simp) (by simp [Body.defs])) h₉ w,
        hun 12 11 (hcall 12 (by simp) (by simp [Body.defs])) h₁₁ w⟩
    · intro w
      exact ⟨hloc 14 9 (fdhCvG₄Y_callProg_assign P ρ qH qS _ ι _ _ 9 _ _ _ hx) h₉ w,
        hun 12 11 (hcall 12 (by simp) (by simp [Body.defs, Branches.defs])) h₁₁ w⟩
    · intro w
      exact ⟨hun 14 9 (hcall 14 (by simp) (by simp [Body.defs, Branches.defs])) h₉ w,
        hloc 12 11 (fdhCvG₄Y_callProg_assign P ρ qH qS _ ι _ _ 11 _ _ _ hx) h₁₁ w⟩
    · intro w
      exact ⟨hun 14 9 (hcall 14 (by simp) (by simp [fdhCvOT₄Y, fdhCvOT₄With, Body.defs,
          Branches.defs])) h₉ w,
        hun 12 11 (hcall 12 (by simp) (by simp [fdhCvOT₄Y, fdhCvOT₄With, Body.defs,
          Branches.defs])) h₁₁ w⟩

/-! ## The map of bodies at the declarations -/

variable (P) in
/-- The map of bodies sends the body of `OH` in game 4 to that of game 5. -/
theorem fdhCvShrinkT_OH : fdhCvShrinkT P (fdhCvOH₄ P) = fdhCvOH₅ P := by
  rw [fdhCvShrinkT, Body.replaceEq_of_ne (b₀ := fdhCvOT₄Y P) (b₁ := fdhCvOT₅ P)
      (by simp [fdhCvOH₄, fdhCvOT₄Y, fdhCvOT₄With]),
    Body.replaceEq_of_ne (b₀ := fdhCvOS₄ P) (b₁ := fdhCvOS₅ P)
      (by simp [fdhCvOH₄, fdhCvOS₄]),
    Body.replaceEq_self]

variable (P) in
/-- The map of bodies sends the body of `OS` in game 4 to that of game 5. -/
theorem fdhCvShrinkT_OS : fdhCvShrinkT P (fdhCvOS₄ P) = fdhCvOS₅ P := by
  rw [fdhCvShrinkT, Body.replaceEq_of_ne (b₀ := fdhCvOT₄Y P) (b₁ := fdhCvOT₅ P)
      (by simp [fdhCvOS₄, fdhCvOT₄Y, fdhCvOT₄With]), Body.replaceEq_self,
    Body.replaceEq_of_ne (b₀ := fdhCvOH₄ P) (b₁ := fdhCvOH₅ P)
      (by simp [fdhCvOS₅, fdhCvOS₆, fdhCvOH₄])]

variable (P) in
/-- The map of bodies sends the body of `OT` in game 4 with the test replaced to that of
game 5. -/
theorem fdhCvShrinkT_OT : fdhCvShrinkT P (fdhCvOT₄Y P) = fdhCvOT₅ P := by
  rw [fdhCvShrinkT, Body.replaceEq_self,
    Body.replaceEq_of_ne (b₀ := fdhCvOS₄ P) (b₁ := fdhCvOS₅ P)
      (by simp [fdhCvOT₅, fdhCvOS₄]),
    Body.replaceEq_of_ne (b₀ := fdhCvOH₄ P) (b₁ := fdhCvOH₅ P)
      (by simp [fdhCvOT₅, fdhCvOH₄])]

/-! ## Games 4 and 5 -/

variable (P) in
/-- **Game 4 with the test replaced and game 5 realize each other with bound `0`**: on the states
of the invariant, kept by every call (`fdhCvG₄Y_keep`), the bodies of `OH`, `OS` and `OT`
simulate their images (`fdhCvOH₄_sim`, `fdhCvOS₄_sim`, `fdhCvOT₄Y_sim`). -/
theorem fdhCvG₄Y_indist_G₅ (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₄Y P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₅ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0 := by
  rw [← fdhCvG₄Y_mapBody P qH qS]
  refine Pkg.indist_mapBody ρ (fdhCvEnc P qH qS) (fdhCvG₄Y P qH qS) (fdhCvShrinkT P) id
    (fun st => fdhCvDefInv P st.mem) (fun w => by simp [Pkg.initSt, Pkg.initMem]) rfl
    (fun _ _ _ _ _ => rfl) (fun st o i a r hst hr => fdhCvG₄Y_keep P ρ qH qS st o i a r hst hr)
    fun st o i a ι xs b hst h => ?_
  have hdec := Pkg.inst?_mem_decls ρ _ h
  unfold Pkg.callProg
  have hpre : (if st.started then (PFunctor.FreeM.pure () : Prog (fdhCvSig P)
      (ImpSig.empty (fdhCvSig P)) Unit) else (fdhCvG₄Y P qH qS).initProg) = .pure () := by
    cases st.started <;> rfl
  rw [hpre]
  refine sim_write ?_
  have hw : ∀ bs : List (Var × Val (fdhCvSig P)), (∀ b ∈ bs, b.1 ≠ 14 ∧ b.1 ≠ 12) →
      fdhCvDefInv P (st.mem.write ι.vals bs) := fun bs hbs => fdhCvDefInv_write hst _ bs hbs
  simp only [Pkg.decls, OSet.decls, fdhCvG₄Y, fdhCvOHOS₄, fdhCvG₄, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.nil_append, List.cons_append, List.mem_cons,
    List.not_mem_nil, or_false] at hdec
  rcases hdec with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rw [fdhCvShrinkT, Body.replaceEq_of_ne (b₀ := fdhCvOT₄Y P) (b₁ := fdhCvOT₅ P)
        (by simp [fdhCvOT₄Y, fdhCvOT₄With]),
      Body.replaceEq_of_ne (b₀ := fdhCvOS₄ P) (b₁ := fdhCvOS₅ P) (by simp [fdhCvOS₄]),
      Body.replaceEq_of_ne (b₀ := fdhCvOH₄ P) (b₁ := fdhCvOH₅ P) (by simp [fdhCvOH₄])]
    rfl
  · change Sim ρ id id ((fdhCvOH₄ P).lower ρ ι)
      ((fdhCvShrinkT P (fdhCvOH₄ P)).lower ρ ι) _ _
    rw [fdhCvShrinkT_OH]
    refine fdhCvOH₄_sim ρ ι _ (hw _ fun b hb => ?_)
    have := (List.of_mem_zip hb).1
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at this
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [h] at this <;> simp at this
  · change Sim ρ id id ((fdhCvOS₄ P).lower ρ ι)
      ((fdhCvShrinkT P (fdhCvOS₄ P)).lower ρ ι) _ _
    rw [fdhCvShrinkT_OS]
    refine fdhCvOS₄_sim ρ ι _ (hw _ fun b hb => ?_)
    have := (List.of_mem_zip hb).1
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at this
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [h] at this <;> simp at this
  · change Sim ρ id id ((fdhCvOT₄Y P).lower ρ ι)
      ((fdhCvShrinkT P (fdhCvOT₄Y P)).lower ρ ι) _ _
    rw [fdhCvShrinkT_OT]
    refine fdhCvOT₄Y_sim ρ ι _ (hw _ fun b hb => ?_)
    have := (List.of_mem_zip hb).1
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at this
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [h] at this <;> simp at this

variable (P) in
/-- **Games 4 and 5 of the FDH trace realize each other with bound `0`**: CryptoVerif's `simplify`
from game 4 to game 5, through game 4 with the forgery test of the second branch of `OT` replaced
by `yield` (`fdhCvG₄_indist_G₄Y`), then the defined conditions of the finds shrinking on the
states of the invariant over the arrays (`fdhCvG₄Y_indist_G₅`). -/
theorem fdhCvG₄_indist_G₅ (qH qS : ℕ) (ρ : ParamVal) :
    Indist ((fdhCvG₄ P qH qS).game ρ (fdhCvEnc P qH qS)).sys
      ((fdhCvG₅ P qH qS).game ρ (fdhCvEnc P qH qS)).sys fun _ _ => 0 := by
  have h := (fdhCvG₄_indist_G₄Y P qH qS ρ).trans (fdhCvG₄Y_indist_G₅ P qH qS ρ)
  simpa using h

end CatCrypt.Crypto.CryptoVerifLogic.Import.FDH
