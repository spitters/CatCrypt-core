/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Erase

/-!
# Simulation of `find`s with dropped branches

Lemmas for comparing a `find` with the `find` that drops some of its branches: a `find` of the
left program alone whose every result continues as a fixed program (`sim_findL`), the comparison
of two uniform choices whose satisfying candidates correspond (`cvFind_map_eq_of_equiv`), and the
`find` of branches followed by branches that never hold, which draws as the `find` of the first
branches (`FindQ.dist_append_of_not_holds`). With them, CryptoVerif's `merge branches`, which drops
a branch whose body is absorbed by another branch, is compared through the erased games of
`Pass/Erase.lean` (`realizes_of_gameE`).

## Main results

* `Sim.symm`, `Sim.trans` — simulation is symmetric and transitive.
* `sim_findL` — a `find` of the left program only, whose result the simulation does not use.
* `sim_erase_of_agree` — a body without the variables `X` runs alike, up to `X`, from memories
  that agree outside `X`.
* `cvFind_map_eq_of_equiv` — two uniform choices with corresponding satisfying candidates draw
  alike.
* `cvFind_map_append_of_false`, `FindQ.cands_append`, `FindQ.lt_of_mem_cands` — the candidates
  of a `find` of appended branches.
* `FindQ.dist_append_of_fail_at_cands`, `FindQ.dist_append_of_not_holds` — branches that hold at
  no candidate do not change a `find`.
* `FindQ.none_not_mem_support` — a `find` with a candidate whose branch holds does not fail.
* `FindQ.mem_tuples_of_mem_cands`, `FindQ.mem_cands_of_mem_support` — candidates and chosen
  candidates of a `find`.
* `Body.replaceEq` — the map of bodies replacing one body by another.
* `Branches.eraseAt`, `dropBranch` — the pass dropping the branch `j` of a `find` that is the
  body of a declaration, accepted when the erased variables are call-local in both games and
  read by no guard.
* `dropBranch_sound` — soundness at bound `0`, when the bodies simulate each other on the memory
  with the erased variables removed (the hypothesis of `Pkg.realizes_gameE_same` at the replaced
  body).
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig}

section Sim

variable {ρ : ParamVal} {FL FM FR : Mem S → Mem S} {α : Type}

/-- **Simulation is symmetric.** -/
theorem Sim.symm {pL pR : Prog S (ImpSig.empty S) α} {sL sR : HSt S}
    (h : Sim ρ FL FR pL pR sL sR) : Sim ρ FR FL pR pL sR sL :=
  Eq.symm h

/-- **Simulation is transitive**, through a middle program mapped alike on both sides. -/
theorem Sim.trans {pL pM pR : Prog S (ImpSig.empty S) α} {sL sM sR : HSt S}
    (h₁ : Sim ρ FL FM pL pM sL sM) (h₂ : Sim ρ FM FR pM pR sM sR) : Sim ρ FL FR pL pR sL sR :=
  Eq.trans h₁ h₂

/-- **Simulation at a `find` of the left program only**, whose result the simulation does not
use: every result in the support continues as a program simulating `pR`. -/
theorem sim_findL {q : FindQ S} {ι : IdxEnv} {kL : Option (ℕ × List ℕ) → Prog S (ImpSig.empty S) α}
    {pR : Prog S (ImpSig.empty S) α} {sL sR : HSt S}
    (h : ∀ r ∈ (q.dist ρ sL.1 ι).support, Sim ρ FL FR (kL r) pR sL sR) :
    Sim ρ FL FR (.liftBind (CvOp.find q ι) kL) pR sL sR := by
  have h1 : runL ρ (.liftBind (CvOp.find q ι) kL : Prog S (ImpSig.empty S) α) sL =
      (q.dist ρ sL.1 ι).bind fun r => runL ρ (kL r) sL := rfl
  unfold Sim
  rw [h1, PMF.map_bind, pmf_bind_congr_on_support _ h, PMF.bind_const]

/-- **A body without the variables `X` runs alike, up to `X`, from memories that agree outside
`X`.** -/
theorem sim_erase_of_agree (X : List Var) (ι : IdxEnv) (k : Body S (ImpSig.empty S))
    (hk : ∀ x ∈ X, k.occurs x = false) {sL sR : HSt S}
    (ha : Mem.AgreeOn (fun y => y ∉ X) sL.1 sR.1) (he : sL.2 = sR.2) :
    Sim ρ (Mem.erase X) (Mem.erase X) (k.lower ρ ι) (k.lower ρ ι) sL sR := by
  have hr := Body.run_congr ρ k ι (· ∉ X) (fun x hx hxX => by simp [hk x hxX] at hx) sL sR
    ⟨ha, he⟩
  have hE : ∀ a b : Out S × HSt S,
      (a.1 = b.1 ∧ (Mem.AgreeOn (· ∉ X) a.2.1 b.2.1 ∧ a.2.2 = b.2.2)) →
      (a.1, a.2.1.erase X, a.2.2) = (b.1, b.2.1.erase X, b.2.2) := by
    rintro a b ⟨h1, h2, h3⟩
    rw [h1, h3, Mem.erase_eq_of_agree h2]
  have := OracleAdv.Rel.run_map_eq (noOracle Unit) hE hr ()
  have e : ∀ p : PMF ((Out S × HSt S) × Unit),
      p.map (fun r => (r.1.1, r.1.2.1.erase X, r.1.2.2)) =
        (p.map fun x => ((x.1.1, x.1.2.1.erase X, x.1.2.2), x.2)).map Prod.fst := fun p => by
    rw [PMF.map_comp]
    rfl
  unfold Sim runL
  rw [e, e, this]

end Sim

/-! ## Uniform choices with corresponding candidates -/

/-- **Two uniform choices whose satisfying candidates correspond draw alike**: when an equivalence
of the satisfying candidates of `c₁` and of `c₂` keeps the labels `g₁` and `g₂`, the labelled
choices are equal. -/
theorem cvFind_map_eq_of_equiv {ι₁ ι₂ β : Type} [Fintype ι₁] [Fintype ι₂] (c₁ : ι₁ → Bool)
    (c₂ : ι₂ → Bool) (g₁ : ι₁ → β) (g₂ : ι₂ → β)
    (e : {i // c₁ i = true} ≃ {j // c₂ j = true}) (hg : ∀ i, g₂ (e i).1 = g₁ i.1) :
    (cvFind c₁).map (Option.map g₁) = (cvFind c₂).map (Option.map g₂) := by
  unfold cvFind
  by_cases h₁ : ∃ i, c₁ i = true
  · have h₂ : ∃ j, c₂ j = true := by
      obtain ⟨i, hi⟩ := h₁
      exact ⟨(e ⟨i, hi⟩).1, (e ⟨i, hi⟩).2⟩
    rw [dite_eq_left h₁, dite_eq_left h₂, PMF.map_comp, PMF.map_comp]
    have : Nonempty {i // c₁ i = true} := ⟨⟨h₁.choose, h₁.choose_spec⟩⟩
    have : Nonempty {j // c₂ j = true} := ⟨⟨h₂.choose, h₂.choose_spec⟩⟩
    rw [← PMF.uniformFintype_map_equiv e, PMF.map_comp]
    congr 1
    funext i
    simp [hg]
  · have h₂ : ¬ ∃ j, c₂ j = true := by
      rintro ⟨j, hj⟩
      exact h₁ ⟨(e.symm ⟨j, hj⟩).1, (e.symm ⟨j, hj⟩).2⟩
    rw [dite_eq_right h₁, dite_eq_right h₂, PMF.pure_map, PMF.pure_map]
    rfl

/-! ## `find`s of appended branches -/

/-- The candidates of the `find` of the branches `q ++ q'`: those of `q`, then those of `q'` with
their branch numbers shifted by the length of `q`. -/
theorem FindQ.cands_append (ρ : ParamVal) (q q' : FindQ S) :
    (q ++ q').cands ρ = q.cands ρ ++ (q'.cands ρ).map fun jv => (jv.1 + q.length, jv.2) := by
  unfold FindQ.cands
  rw [List.zipIdx_append, List.flatMap_append, List.zipIdx_eq_map_add (i := 0 + q.length)]
  congr 1
  rw [List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun bj _ => ?_
  rw [List.map_map]
  congr 1
  funext vs
  simp [Nat.add_comm]

/-- **A uniform choice of an entry of `A ++ B` satisfying `c`, where no entry of `B` satisfies
`c`,** is the uniform choice of an entry of `A` satisfying `c`. -/
theorem cvFind_map_append_of_false {β : Type} (A B : List β) (c : β → Bool)
    (hB : ∀ b ∈ B, c b = false) :
    (cvFind fun k : Fin (A ++ B).length => c (A ++ B)[k]).map
        (Option.map fun k => (A ++ B)[k]) =
      (cvFind fun k : Fin A.length => c A[k]).map (Option.map fun k => A[k]) := by
  have hlt : ∀ k : Fin (A ++ B).length, c (A ++ B)[k] = true → k.1 < A.length := by
    intro k hk
    by_contra hn
    have hm : (A ++ B)[k] ∈ B := by
      rw [Fin.getElem_fin, List.getElem_append_right (by omega)]
      exact List.getElem_mem _
    rw [hB _ hm] at hk
    cases hk
  refine cvFind_map_eq_of_equiv _ _ _ _
    { toFun := fun k => ⟨⟨k.1.1, hlt k.1 k.2⟩, by
        have h2 : c (A ++ B)[k.1] = true := k.2
        rw [Fin.getElem_fin, List.getElem_append_left (hlt k.1 k.2)] at h2
        exact h2⟩
      invFun := fun k => ⟨⟨k.1.1, by have := k.1.2; simp only [List.length_append]; omega⟩, by
        have h2 : c A[k.1] = true := k.2
        change c (A ++ B)[k.1.1] = true
        rw [List.getElem_append_left k.1.2]
        simpa only [Fin.getElem_fin] using h2⟩
      left_inv := fun k => rfl
      right_inv := fun k => rfl } fun k => ?_
  change A[k.1.1]'(hlt k.1 k.2) = (A ++ B)[k.1]
  rw [Fin.getElem_fin, List.getElem_append_left (hlt k.1 k.2)]

/-- The branch number of a candidate of a `find` is below the number of branches. -/
theorem FindQ.lt_of_mem_cands (ρ : ParamVal) (q : FindQ S) {jv : ℕ × List ℕ}
    (h : jv ∈ q.cands ρ) : jv.1 < q.length := by
  simp only [FindQ.cands, List.mem_flatMap, List.mem_map] at h
  obtain ⟨⟨br, j⟩, hbj, vs, -, rfl⟩ := h
  have hjq := List.mem_zipIdx_iff_getElem?.1 hbj
  by_contra hn
  rw [List.getElem?_eq_none (by omega)] at hjq
  cases hjq

/-- The index values of a candidate of a `find` are below the bounds of the index variables of its
branch. -/
theorem FindQ.mem_tuples_of_mem_cands (ρ : ParamVal) (q : FindQ S) {jv : ℕ × List ℕ}
    (h : jv ∈ q.cands ρ) {br : FindBr S} (hbr : q[jv.1]? = some br) :
    jv.2 ∈ tuples (br.1.map fun u => ρ u.2) := by
  simp only [FindQ.cands, List.mem_flatMap, List.mem_map] at h
  obtain ⟨⟨br', j⟩, hbj, vs, hvs, rfl⟩ := h
  have hb := List.mem_zipIdx_iff_getElem?.1 hbj
  rw [hb] at hbr
  cases hbr
  exact hvs

/-- A candidate chosen by a `find` is a candidate of its branch conditions. -/
theorem FindQ.mem_cands_of_mem_support (ρ : ParamVal) (q : FindQ S) (m : Mem S) (ι : IdxEnv)
    {jv : ℕ × List ℕ} (h : some jv ∈ (q.dist ρ m ι).support) : jv ∈ q.cands ρ := by
  unfold FindQ.dist at h
  rw [PMF.support_map] at h
  obtain ⟨o, -, he⟩ := h
  cases o with
  | none => cases he
  | some k =>
    simp only [Option.map_some, Option.some.injEq] at he
    exact he ▸ List.getElem_mem _

/-- **Branches that hold at no candidate do not change a `find`**: the `find` of `q ++ q'`, where
no branch of `q'` holds at a candidate, index values below the bounds of its index variables, draws
as the `find` of `q`. -/
theorem FindQ.dist_append_of_fail_at_cands (ρ : ParamVal) (q q' : FindQ S) (m : Mem S)
    (ι : IdxEnv) (h : ∀ br ∈ q', ∀ vs ∈ tuples (br.1.map fun u => ρ u.2), br.holds m ι vs = false) :
    (q ++ q').dist ρ m ι = q.dist ρ m ι := by
  let c : FindQ S → ℕ × List ℕ → Bool := fun q₀ jv =>
    match q₀[jv.1]? with
    | some br => br.holds m ι jv.2
    | none => false
  have key : ∀ l : List (ℕ × List ℕ), l = (q ++ q').cands ρ →
      (cvFind fun k : Fin l.length => c (q ++ q') l[k]).map (Option.map fun k => l[k]) =
        (cvFind fun k : Fin (q.cands ρ).length => c q (q.cands ρ)[k]).map
          (Option.map fun k => (q.cands ρ)[k]) := by
    intro l hl
    rw [FindQ.cands_append] at hl
    subst hl
    refine (cvFind_map_append_of_false (q.cands ρ) _ (c (q ++ q')) ?_).trans ?_
    · intro jv hjv
      simp only [List.mem_map] at hjv
      obtain ⟨jv', hjv', rfl⟩ := hjv
      change (match (q ++ q')[jv'.1 + q.length]? with
        | some br => br.holds m ι jv'.2
        | none => false) = false
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]
      rcases hq' : q'[jv'.1]? with _ | br
      · rfl
      · exact h br (List.mem_of_getElem? hq') jv'.2 (FindQ.mem_tuples_of_mem_cands ρ q' hjv' hq')
    · congr 2
      funext k
      change (match (q ++ q')[((q.cands ρ)[k]).1]? with
        | some br => br.holds m ι ((q.cands ρ)[k]).2
        | none => false) = c q (q.cands ρ)[k]
      rw [Fin.getElem_fin, List.getElem?_append_left
        (FindQ.lt_of_mem_cands ρ q (List.getElem_mem _))]
  exact key _ rfl

/-- **Branches that hold nowhere do not change a `find`**: the `find` of `q ++ q'`, where no
branch of `q'` holds at index values of the length of its index variables, draws as the `find` of
`q` (`FindQ.dist_append_of_fail_at_cands`). -/
theorem FindQ.dist_append_of_not_holds (ρ : ParamVal) (q q' : FindQ S) (m : Mem S) (ι : IdxEnv)
    (h : ∀ br ∈ q', ∀ vs : List ℕ, vs.length = br.1.length → br.holds m ι vs = false) :
    (q ++ q').dist ρ m ι = q.dist ρ m ι :=
  FindQ.dist_append_of_fail_at_cands ρ q q' m ι fun br hbr vs hvs =>
    h br hbr vs (by simpa using length_of_mem_tuples _ vs hvs)

/-- **A `find` with a candidate whose branch holds does not fail.** -/
theorem FindQ.none_not_mem_support (ρ : ParamVal) (q : FindQ S) (m : Mem S) (ι : IdxEnv)
    {jv : ℕ × List ℕ} (hjv : jv ∈ q.cands ρ) {br : FindBr S} (hbr : q[jv.1]? = some br)
    (hh : br.holds m ι jv.2 = true) : none ∉ (q.dist ρ m ι).support := by
  intro hn
  unfold FindQ.dist at hn
  rw [PMF.support_map] at hn
  obtain ⟨o, ho, he⟩ := hn
  cases o with
  | some k => cases he
  | none =>
    rw [PMF.mem_support_iff, cvFind_none_apply] at ho
    obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hjv
    refine ho (ite_eq_left ⟨⟨i, hi⟩, ?_⟩)
    simp only [Fin.getElem_fin, hie, hbr]
    exact hh

/-! ## Replacing one body -/

/-- The map of bodies replacing the body `b₀` by `b₁` and keeping every other body, by the
decidable equality of bodies. -/
def Body.replaceEq {Imp : ImpSig S} (b₀ b₁ : Body S Imp) (b : Body S Imp) :
    Body S Imp :=
  if b = b₀ then b₁ else b

/-- `Body.replaceEq` at the replaced body. -/
theorem Body.replaceEq_self {Imp : ImpSig S} (b₀ b₁ : Body S Imp) :
    Body.replaceEq b₀ b₁ b₀ = b₁ := by
  simp [Body.replaceEq]

/-- `Body.replaceEq` at another body. -/
theorem Body.replaceEq_of_ne {Imp : ImpSig S} {b₀ b₁ b : Body S Imp} (h : b ≠ b₀) :
    Body.replaceEq b₀ b₁ b = b := by
  simp [Body.replaceEq, h]

/-! ## The pass -/

section Pass

variable {Imp : ImpSig S} {I : CvIface}

/-- The branches of a `find` without the branch `j`. -/
def Branches.eraseAt : ℕ → Branches S Imp → Branches S Imp
  | _, .nil => .nil
  | 0, .cons _ _ _ _ rest => rest
  | j + 1, .cons us defd c k rest => .cons us defd c k (Branches.eraseAt j rest)

/-- The body `b₀` without the branch `j`, when it is a `find`. -/
def Body.dropBranch? (j : ℕ) : Body S Imp → Option (Body S Imp)
  | .find bs k => if j < bs.length then some (.find (Branches.eraseAt j bs) k) else none
  | _ => none

/-- **CryptoVerif's `merge branches`, as the drop of a branch.** The declarations whose body is
the `find` `b₀` get the body `b₀` without its branch `j`, accepted when both packages are
well-formed, the variables `X` are call-local in both, read by no guard and not drawn at the first
activation, and some body changes; `none` otherwise. -/
def dropBranch (X : List Var) (b₀ : Body S Imp) (j : ℕ) (P : Pkg S Imp I) :
    Option (Pkg S Imp I) :=
  match b₀.dropBranch? j with
  | none => none
  | some b₁ =>
    if decide (P.mapBody (Body.replaceEq b₀ b₁) ≠ P) && P.wfB &&
        (P.mapBody (Body.replaceEq b₀ b₁)).wfB && P.locB X &&
        (P.mapBody (Body.replaceEq b₀ b₁)).locB X && P.allDecl (guardOffX X) &&
        P.init.all (fun y => !X.contains y.1) then
      some (P.mapBody (Body.replaceEq b₀ b₁))
    else none

/-- The hypothesis of `dropBranch X b₀ j` at a game: sized encoded arguments, and the body `b₀`
and the body `b₁` without the branch simulate each other on the memory with `X` erased, from every
instance with body `b₀` and every memory where `X` is undefined outside the current indices. -/
def DropBranchHyp (ρ : ParamVal) (enc : ExportEnc S I) (X : List Var)
    (b₀ : Body S (ImpSig.empty S)) (j : ℕ) (G : Game S I) : Prop :=
  enc.ArgsSized G ∧ ∀ b₁, b₀.dropBranch? j = some b₁ →
    ∀ (st : DenSt S) o ĩ ι xs, G.inst? ρ st.avail o ĩ = some (ι, xs, b₀) →
      ∀ s : HSt S,
        (∀ x ∈ X, ∀ w, (w ≠ ι.vals ∨ x ∉ xs.map Prod.fst) → s.1.arr x w = none) →
      Sim ρ (Mem.erase X) (Mem.erase X) (b₀.lower ρ ι) (b₁.lower ρ ι) s s

/-- **Soundness of `dropBranch` for games.** A game and the game `dropBranch X b₀ j` returns are
indistinguishable with bound `0`, under `DropBranchHyp`. -/
theorem dropBranch_sound (ρ : ParamVal) (enc : ExportEnc S I) {X : List Var}
    {b₀ : Body S (ImpSig.empty S)} {j : ℕ} {G G' : Game S I}
    (hH : DropBranchHyp ρ enc X b₀ j G) (h : dropBranch X b₀ j G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  unfold dropBranch at h
  split at h
  · cases h
  · rename_i b₁ hb₁
    split_ifs at h with hc
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨⟨⟨-, hw⟩, hw'⟩, hl⟩, hl'⟩, hg⟩, hi⟩ := hc
    have hmid := Pkg.realizes_gameE_same ρ enc G (Body.replaceEq b₀ b₁) X
      (fun y hy hx => by simpa [hx] using hi y hy)
      fun st o ĩ ι xs b hinst s hs => by
        by_cases hb : b = b₀
        · subst hb
          rw [Body.replaceEq_self]
          exact hH.2 b₁ hb₁ st o ĩ ι xs hinst s hs
        · rw [Body.replaceEq_of_ne hb]
          rfl
    exact realizes_of_gameE ρ enc X (Body.replaceEq b₀ b₁) (G.wfB_sound hw)
      (Pkg.wfB_sound _ hw') hH.1 hl hl' hg hmid

end Pass

end CatCrypt.GameLang
