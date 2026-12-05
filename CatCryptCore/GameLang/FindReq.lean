/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.InitMap
public import CatCryptCore.GameLang.Pass.DropBranch

/-!
# A `find` with its required arrays renamed

Two games whose `find`s differ only in the names of the arrays they require (a game that keeps
an image where the other keeps the preimage, each defined at the same indices) draw equally when
the memories agree on the arrays the conditions read and define the renamed arrays at the same
entries.

## Main results

* `FindQ.reqRen` — a `find` query with its required arrays renamed.
* `FindQ.cands_reqRen` — the renaming keeps the candidates.
* `FindBr.holds_reqRen`, `FindQ.dist_reqRen` — the conditions hold and the `find` draws equally at
  memories that agree on what the conditions read and define the renamed arrays at the same
  entries.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig}

/-- A branch condition of a `find` with its required arrays renamed by `σ`. -/
def FindBr.reqRen (σ : Var → Var) (br : FindBr S) : FindBr S :=
  (br.1, br.2.1.map fun d => (σ d.1, d.2), br.2.2)

/-- A `find` query with its required arrays renamed by `σ`. -/
def FindQ.reqRen (σ : Var → Var) (q : FindQ S) : FindQ S := q.map (FindBr.reqRen σ)

/-- The candidates of a `find` depend only on the index variables of its branches. -/
theorem FindQ.cands_reqRen (ρ : ParamVal) (σ : Var → Var) (q : FindQ S) :
    (q.reqRen σ).cands ρ = q.cands ρ := by
  unfold FindQ.cands FindQ.reqRen
  suffices h : ∀ (n : ℕ), ((q.map (FindBr.reqRen σ)).zipIdx n).flatMap
      (fun bj => (tuples (bj.1.1.map fun u => ρ u.2)).map fun vs => (bj.2, vs)) =
      (q.zipIdx n).flatMap
      (fun bj => (tuples (bj.1.1.map fun u => ρ u.2)).map fun vs => (bj.2, vs)) from h 0
  induction q with
  | nil => intro n; rfl
  | cons br q ih =>
    intro n
    simp only [List.map_cons, List.zipIdx_cons, List.flatMap_cons, ih]
    rfl

/-- **A branch condition with its required arrays renamed** holds at a memory exactly when the
condition holds at a memory that agrees on what the condition reads and defines the arrays it
requires at the same entries as the renamed ones, when no index variable is required. -/
theorem FindBr.holds_reqRen {m m' : Mem S} {X : Var → Prop} (hm : Mem.AgreeOn X m m')
    (σ : Var → Var) (ι : IdxEnv) (br : FindBr S) (vs : List ℕ)
    (hX : ∀ x, (br.2.1.any (fun d => Exp.occursList x d.2) || br.2.2.occurs x) = true → X x)
    (hd : ∀ d ∈ br.2.1, ∀ w, (m.arr d.1 w).isSome = (m'.arr (σ d.1) w).isSome)
    (hb : ∀ d ∈ br.2.1, ∀ u ∈ br.1, u.1 ≠ d.1 ∧ u.1 ≠ σ d.1) :
    br.holds m ι vs = (br.reqRen σ).holds m' ι vs := by
  have hw : ∀ x, X x → (m.write ι.vals (findBind br.1 vs)).arr x =
      (m'.write ι.vals (findBind br.1 vs)).arr x :=
    fun x hx => Mem.write_arr_congr_at _ _ _ _ _ (hm.1 x hx)
  have hcell : ((m.write ι.vals (findBind br.1 vs)).env ι).cell =
      ((m'.write ι.vals (findBind br.1 vs)).env ι).cell := by simp [Mem.env, hm.2.1]
  have hnb : ∀ (z : Var) (m₀ : Mem S), (∀ u ∈ br.1, u.1 ≠ z) →
      (m₀.write ι.vals (findBind br.1 vs)).arr z = m₀.arr z := fun z m₀ hz =>
    Mem.write_arr_eq_of_not_mem _ _ _ _ fun h => by
      obtain ⟨b, hb', rfl⟩ := List.mem_map.1 h
      obtain ⟨uv, huv, rfl⟩ := List.mem_map.1 hb'
      exact hz uv.1 (List.of_mem_zip huv).1 rfl
  simp only [FindBr.holds, FindBr.reqRen]
  rw [Exp.eval_congr (e := (m.write ι.vals (findBind br.1 vs)).env ι)
      (e' := (m'.write ι.vals (findBind br.1 vs)).env ι) rfl hcell br.2.2
      fun x hx => Mem.env_congr ι (hw x (hX x (by simp [hx])))]
  congr 1
  rw [List.all_map]
  refine list_all_congr _ _ _ fun d hd' => ?_
  simp only [Function.comp_apply]
  rw [Exp.evalList_congr (e := (m.write ι.vals (findBind br.1 vs)).env ι)
      (e' := (m'.write ι.vals (findBind br.1 vs)).env ι) rfl hcell d.2
      fun x hx => Mem.env_congr ι (hw x (hX x (by
      simp only [Bool.or_eq_true, List.any_eq_true]; exact Or.inl ⟨d, hd', hx⟩)))]
  simp only [Mem.env]
  rw [hnb d.1 m fun u hu => (hb d hd' u hu).1, hnb (σ d.1) m' fun u hu => (hb d hd' u hu).2]
  exact hd d hd' _

/-- **A `find` with its required arrays renamed** draws at a memory as the `find` draws at a
memory that agrees on what the conditions read and defines the required arrays at the same
entries as the renamed ones (`FindBr.holds_reqRen`). -/
theorem FindQ.dist_reqRen {m m' : Mem S} {X : Var → Prop} (hm : Mem.AgreeOn X m m')
    (σ : Var → Var) (ρ : ParamVal) (q : FindQ S) (ι : IdxEnv)
    (hX : ∀ br ∈ q, ∀ x,
      (br.2.1.any (fun d => Exp.occursList x d.2) || br.2.2.occurs x) = true → X x)
    (hd : ∀ br ∈ q, ∀ d ∈ br.2.1, ∀ w, (m.arr d.1 w).isSome = (m'.arr (σ d.1) w).isSome)
    (hb : ∀ br ∈ q, ∀ d ∈ br.2.1, ∀ u ∈ br.1, u.1 ≠ d.1 ∧ u.1 ≠ σ d.1) :
    q.dist ρ m ι = (q.reqRen σ).dist ρ m' ι := by
  have hc := FindQ.cands_reqRen ρ σ q
  have hlen : (q.cands ρ).length = ((q.reqRen σ).cands ρ).length := by rw [hc]
  have hget : ∀ i : Fin (q.cands ρ).length,
      ((q.reqRen σ).cands ρ)[finCongr hlen i] = (q.cands ρ)[i] := fun i => by
    simp only [finCongr_apply]
    exact List.getElem_of_eq hc _
  have hholds : ∀ i : Fin (q.cands ρ).length,
      (match q[((q.cands ρ)[i]).1]? with
        | some br => br.holds m ι ((q.cands ρ)[i]).2
        | none => false) =
      (match (q.reqRen σ)[((q.cands ρ)[i]).1]? with
        | some br => br.holds m' ι ((q.cands ρ)[i]).2
        | none => false) := fun i => by
    have hmap : (q.reqRen σ)[((q.cands ρ)[i]).1]? =
        (q[((q.cands ρ)[i]).1]?).map (FindBr.reqRen σ) := List.getElem?_map ..
    rw [hmap]
    rcases hq : q[((q.cands ρ)[i]).1]? with _ | br
    · rfl
    · exact FindBr.holds_reqRen hm σ ι br _ (hX br (List.mem_of_getElem? hq))
        (hd br (List.mem_of_getElem? hq)) (hb br (List.mem_of_getElem? hq))
  unfold FindQ.dist
  refine cvFind_map_eq_of_equiv _ _ _ _
    (Equiv.subtypeEquiv (finCongr hlen) fun i => by
      simp only [hget i]
      exact iff_of_eq (congrArg (· = true) (hholds i))) fun i => ?_
  simp only [Equiv.subtypeEquiv_apply]
  rw [hget]

end CatCrypt.GameLang
