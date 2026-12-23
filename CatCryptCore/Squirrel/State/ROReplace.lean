/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.RONames
public import CatCryptCore.Squirrel.State.Phase
public import CatCryptCore.Squirrel.State.HoldsRel

/-!
# Rewriting outputs at the random oracle, and the cut at the random oracle

Two steps of a proof at the random oracle (`SqProtoS.withRO`) that move a term of a protocol and
not of its oracle. `SqProtoS.replaceOut` replaces, in the output and the updates of each
instance `(a, i)`, the subterm `old a i` by `new a i`, keeping the conditions; this is the form
in which a check of a block makes an input equal to a known term in what the block outputs and
stores. When `old` and `new` have no site of the oracle and the same value, the threads of the
instance at the oracle agree in value (`SqProtoS.roThread_replaceOut`), so that a rule of
agreement under a store relation (`SqProtoS.indist_of_holds_rel`) applies to the two
protocols at the oracle.

The cut of a protocol at its instances of phase 1 (`SqProtoS.cut`) and the oracle commute up to
the values of the cells: `(P.cut ph).withRO d` writes the table cell, unchanged in value, at a
cut instance, which never executes, and `(P.withRO d).cut` does not
(`SqProtoS.indist_withRO_cut`).

## Main results

* `STm.replace`, `STm.eval_replace` — the replacement of a subterm, and its value when the two
  subterms have the same value.
* `STm.siteFree`, `STm.roize_of_siteFree` — a term without sites of the oracle, which `roize`
  leaves unchanged.
* `SqProtoS.replaceOut` — the protocol with a subterm replaced in outputs and updates.
* `STm.eval_roize_replace`, `SqProtoS.roThread_replaceOut` — the threads at the oracle of a term
  and of the term with a site-free subterm replaced agree in value.
* `SqProtoS.roPh`, `SqProtoS.indist_withRO_cut` — the phases at the oracle, and the cut and the
  oracle commute with bound `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent

variable {N : NameSig} {F : FunSig N}

namespace STm

variable {V : Type}

open Classical in
/-- `t` with every occurrence of the subterm `old` replaced by `new`. -/
noncomputable def replace (old new : STm N F V) : STm N F V → STm N F V
  | .name s i => if STm.name s i = old then new else .name s i
  | .cst c => if STm.cst c = old then new else .cst c
  | .bool b => if STm.bool b = old then new else .bool b
  | .fn f t => if STm.fn f t = old then new else .fn f (replace old new t)
  | .hash h t k =>
    if STm.hash h t k = old then new else .hash h (replace old new t) (replace old new k)
  | .pair t u => if STm.pair t u = old then new else .pair (replace old new t) (replace old new u)
  | .fst t => if STm.fst t = old then new else .fst (replace old new t)
  | .snd t => if STm.snd t = old then new else .snd (replace old new t)
  | .ite c t e =>
    if STm.ite c t e = old then new
    else .ite (replace old new c) (replace old new t) (replace old new e)
  | .eq t u => if STm.eq t u = old then new else .eq (replace old new t) (replace old new u)
  | .input => if STm.input = old then new else .input
  | .var x => if STm.var x = old then new else .var x

/-- **The value of a replacement.** When `old` and `new` have the same value, `t` with `old`
replaced by `new` has the value of `t`. -/
theorem eval_replace (old new t : STm N F V) (ν : NameVal N) (inp : SqMsg F) (ρ : V → SqMsg F)
    (h : old.eval ν inp ρ = new.eval ν inp ρ) :
    (STm.replace old new t).eval ν inp ρ = t.eval ν inp ρ := by
  induction t <;> simp only [replace] <;> split_ifs with ht <;>
    first
    | (rw [ht]; exact h.symm)
    | simp_all [eval]

variable {A : ActSig} {q : ℕ}

/-- Whether a term has no site of the oracle `d`: no hash of an oracle symbol. -/
def siteFree (d : ROSpot N F A q) : STm N F V → Bool
  | .name _ _ => true
  | .cst _ => true
  | .bool _ => true
  | .fn _ t => t.siteFree d
  | .hash h t k => !d.isRO h && t.siteFree d && k.siteFree d
  | .pair t u => t.siteFree d && u.siteFree d
  | .fst t => t.siteFree d
  | .snd t => t.siteFree d
  | .ite c t e => c.siteFree d && t.siteFree d && e.siteFree d
  | .eq t u => t.siteFree d && u.siteFree d
  | .input => true
  | .var _ => true

/-- `roize` leaves a term without sites and the state unchanged. -/
theorem roize_of_siteFree (d : ROSpot N F A q) (site : ℕ → STm N F V) (t : STm N F V)
    (ht : t.siteFree d = true) : ∀ st : ℕ × STm N F V, t.roize d site st = (t, st) := by
  induction t with
  | hash h t k iht ihk =>
    intro st
    simp only [siteFree, Bool.and_eq_true, Bool.not_eq_true'] at ht
    simp [roize, ht.1.1, iht ht.1.2, ihk ht.2]
  | fn f t ih => intro st; simp [roize, ih ht]
  | pair t u iht ihu =>
    intro st
    simp only [siteFree, Bool.and_eq_true] at ht
    simp [roize, iht ht.1, ihu ht.2]
  | fst t ih => intro st; simp [roize, ih ht]
  | snd t ih => intro st; simp [roize, ih ht]
  | ite c t e ihc iht ihe =>
    intro st
    simp only [siteFree, Bool.and_eq_true] at ht
    simp [roize, ihc ht.1.1, iht ht.1.2, ihe ht.2]
  | eq t u iht ihu =>
    intro st
    simp only [siteFree, Bool.and_eq_true] at ht
    simp [roize, iht ht.1, ihu ht.2]
  | _ => intro st; rfl

/-- A term over other variables has no sites when the term has none. -/
theorem siteFree_bind_var {W : Type} (d : ROSpot N F A q) (σ : V → W) (t : STm N F V) :
    (t.bind fun x => .var (σ x)).siteFree d = t.siteFree d := by
  induction t <;> simp_all [bind, siteFree]

end STm

namespace SqProtoS

variable {A : ActSig} {C : CellSig} {q : ℕ}

/-- `P` with `old a i` replaced by `new a i` in the output and the updates of `(a, i)`;
conditions kept. -/
noncomputable def replaceOut (P : SqProtoS N F A C)
    (old new : (a : A.Act) → A.Ix a → STm N F (CRef C)) : SqProtoS N F A C where
  init := P.init
  cond := P.cond
  out a i := STm.replace (old a i) (new a i) (P.out a i)
  upd a i r := (P.upd a i r).map (STm.replace (old a i) (new a i))
  dep := P.dep

/-- A term lifted to the cells with the table has no sites when the term has none. -/
theorem siteFree_liftC (d : ROSpot N F A q) (t : STm N F (CRef C)) :
    (liftC t).siteFree d = t.siteFree d :=
  STm.siteFree_bind_var d CellSig.embRef t

end SqProtoS

namespace STm

variable {A : ActSig} {C : CellSig} {q : ℕ}

/-- The value of a lookup depends on the values of its table and key. -/
theorem eval_tblVal_congr {V : Type} (ν : NameVal N) (inp : SqMsg F) (ρ : V → SqMsg F) (n : ℕ)
    (c k c' k' : STm N F V) (hc : c.eval ν inp ρ = c'.eval ν inp ρ)
    (hk : k.eval ν inp ρ = k'.eval ν inp ρ) :
    (tblVal n c k).eval ν inp ρ = (tblVal n c' k').eval ν inp ρ := by
  have e : ∀ c k : STm N F V, tblVal n c k =
      (tblVal n (.var true) (.var false) : STm N F Bool).bind fun b => bif b then c else k := by
    intro c k
    rw [tblVal_bind]
    rfl
  rw [e c k, e c' k', eval_bind, eval_bind]
  congr 1
  funext b
  cases b <;> simp [hc, hk]

/-- **`roize` after a replacement.** Let `old` and `new` have no sites, and let their lifts have
the same value. From two states with the same site number and tables of the same value, `roize`
of the lift of `t` and of the lift of `t` with `old` replaced by `new` agree in the value of the
result, the site number and the value of the final table. -/
theorem eval_roize_replace (d : ROSpot N F A q) (site : ℕ → STm N F (CRef C.withTbl))
    (old new : STm N F (CRef C)) (hold : old.siteFree d = true) (hnew : new.siteFree d = true)
    (ν : NameVal N) (inp : SqMsg F) (ρ : CRef C.withTbl → SqMsg F)
    (h : (SqProtoS.liftC old).eval ν inp ρ = (SqProtoS.liftC new).eval ν inp ρ)
    (t : STm N F (CRef C)) :
    ∀ st st' : ℕ × STm N F (CRef C.withTbl), st.1 = st'.1 →
      st.2.eval ν inp ρ = st'.2.eval ν inp ρ →
      ((SqProtoS.liftC t).roize d site st).1.eval ν inp ρ =
          ((SqProtoS.liftC (STm.replace old new t)).roize d site st').1.eval ν inp ρ ∧
        ((SqProtoS.liftC t).roize d site st).2.1 =
          ((SqProtoS.liftC (STm.replace old new t)).roize d site st').2.1 ∧
        ((SqProtoS.liftC t).roize d site st).2.2.eval ν inp ρ =
          ((SqProtoS.liftC (STm.replace old new t)).roize d site st').2.2.eval ν inp ρ := by
  have hlo : (SqProtoS.liftC old).siteFree d = true := by
    rw [SqProtoS.siteFree_liftC]; exact hold
  have hln : (SqProtoS.liftC new).siteFree d = true := by
    rw [SqProtoS.siteFree_liftC]; exact hnew
  have hold_case : ∀ (u : STm N F (CRef C)), u = old →
      ∀ st st' : ℕ × STm N F (CRef C.withTbl), st.1 = st'.1 →
        st.2.eval ν inp ρ = st'.2.eval ν inp ρ →
        ((SqProtoS.liftC u).roize d site st).1.eval ν inp ρ =
            ((SqProtoS.liftC new).roize d site st').1.eval ν inp ρ ∧
          ((SqProtoS.liftC u).roize d site st).2.1 =
            ((SqProtoS.liftC new).roize d site st').2.1 ∧
          ((SqProtoS.liftC u).roize d site st).2.2.eval ν inp ρ =
            ((SqProtoS.liftC new).roize d site st').2.2.eval ν inp ρ := by
    rintro u rfl st st' h1 h2
    rw [roize_of_siteFree d site _ hlo, roize_of_siteFree d site _ hln]
    exact ⟨h, h1, h2⟩
  induction t with
  | hash hs t k iht ihk =>
    intro st st' h1 h2
    by_cases ht : STm.hash hs t k = old
    · simpa [replace, ht] using hold_case _ ht st st' h1 h2
    simp only [replace, ht, ite_false]
    obtain ⟨e1, c1, t1⟩ := iht st st' h1 h2
    obtain ⟨e2, c2, t2⟩ := ihk _ _ c1 t1
    change ((STm.hash hs (SqProtoS.liftC t) (SqProtoS.liftC k)).roize d site st).1.eval ν inp ρ =
        ((STm.hash hs (SqProtoS.liftC (STm.replace old new t))
          (SqProtoS.liftC (STm.replace old new k))).roize d site st').1.eval ν inp ρ ∧
      ((STm.hash hs (SqProtoS.liftC t) (SqProtoS.liftC k)).roize d site st).2.1 =
        ((STm.hash hs (SqProtoS.liftC (STm.replace old new t))
          (SqProtoS.liftC (STm.replace old new k))).roize d site st').2.1 ∧
      ((STm.hash hs (SqProtoS.liftC t) (SqProtoS.liftC k)).roize d site st).2.2.eval ν inp ρ =
        ((STm.hash hs (SqProtoS.liftC (STm.replace old new t))
          (SqProtoS.liftC (STm.replace old new k))).roize d site st').2.2.eval ν inp ρ
    by_cases hro : d.isRO hs = true
    · rw [roize_hash_ro d site hs _ _ st hro, roize_hash_ro d site hs _ _ st' hro]
      have hK : (roKey d hs ((SqProtoS.liftC t).roize d site st).1
          ((SqProtoS.liftC k).roize d site ((SqProtoS.liftC t).roize d site st).2).1).eval
            ν inp ρ =
          (roKey d hs ((SqProtoS.liftC (STm.replace old new t)).roize d site st').1
            ((SqProtoS.liftC (STm.replace old new k)).roize d site
              ((SqProtoS.liftC (STm.replace old new t)).roize d site st').2).1).eval ν inp ρ := by
        simp only [roKey, eval, e1, e2]
      have hT := eval_tblUpsert_congr ν inp ρ d.cap _ _
        (site ((SqProtoS.liftC k).roize d site ((SqProtoS.liftC t).roize d site st).2).2.1) _ _
        (site ((SqProtoS.liftC (STm.replace old new k)).roize d site
          ((SqProtoS.liftC (STm.replace old new t)).roize d site st').2).2.1) t2 hK (by rw [c2])
      refine ⟨?_, by simp only [c2], hT⟩
      exact eval_tblVal_congr ν inp ρ _ _ _ _ _ hT hK
    · simp only [roize, hro, Bool.false_eq_true, ite_false, eval]
      exact ⟨by rw [e1, e2], c2, t2⟩
  | fn f t ih =>
    intro st st' h1 h2
    by_cases ht : STm.fn f t = old
    · simpa [replace, ht] using hold_case _ ht st st' h1 h2
    simp only [replace, ht, ite_false]
    obtain ⟨e1, c1, t1⟩ := ih st st' h1 h2
    simp only [SqProtoS.liftC, bind, roize, eval] at e1 c1 t1 ⊢
    exact ⟨by rw [e1], c1, t1⟩
  | pair t u iht ihu =>
    intro st st' h1 h2
    by_cases ht : STm.pair t u = old
    · simpa [replace, ht] using hold_case _ ht st st' h1 h2
    simp only [replace, ht, ite_false]
    obtain ⟨e1, c1, t1⟩ := iht st st' h1 h2
    obtain ⟨e2, c2, t2⟩ := ihu _ _ c1 t1
    simp only [SqProtoS.liftC, bind, roize, eval] at e1 c1 t1 e2 c2 t2 ⊢
    exact ⟨by rw [e1, e2], c2, t2⟩
  | fst t ih =>
    intro st st' h1 h2
    by_cases ht : STm.fst t = old
    · simpa [replace, ht] using hold_case _ ht st st' h1 h2
    simp only [replace, ht, ite_false]
    obtain ⟨e1, c1, t1⟩ := ih st st' h1 h2
    simp only [SqProtoS.liftC, bind, roize, eval] at e1 c1 t1 ⊢
    exact ⟨by rw [e1], c1, t1⟩
  | snd t ih =>
    intro st st' h1 h2
    by_cases ht : STm.snd t = old
    · simpa [replace, ht] using hold_case _ ht st st' h1 h2
    simp only [replace, ht, ite_false]
    obtain ⟨e1, c1, t1⟩ := ih st st' h1 h2
    simp only [SqProtoS.liftC, bind, roize, eval] at e1 c1 t1 ⊢
    exact ⟨by rw [e1], c1, t1⟩
  | ite c t e ihc iht ihe =>
    intro st st' h1 h2
    by_cases ht : STm.ite c t e = old
    · simpa [replace, ht] using hold_case _ ht st st' h1 h2
    simp only [replace, ht, ite_false]
    obtain ⟨e1, c1, t1⟩ := ihc st st' h1 h2
    obtain ⟨e2, c2, t2⟩ := iht _ _ c1 t1
    obtain ⟨e3, c3, t3⟩ := ihe _ _ c2 t2
    simp only [SqProtoS.liftC, bind, roize, eval] at e1 c1 t1 e2 c2 t2 e3 c3 t3 ⊢
    exact ⟨by rw [e1, e2, e3], c3, t3⟩
  | eq t u iht ihu =>
    intro st st' h1 h2
    by_cases ht : STm.eq t u = old
    · simpa [replace, ht] using hold_case _ ht st st' h1 h2
    simp only [replace, ht, ite_false]
    obtain ⟨e1, c1, t1⟩ := iht st st' h1 h2
    obtain ⟨e2, c2, t2⟩ := ihu _ _ c1 t1
    simp only [SqProtoS.liftC, bind, roize, eval] at e1 c1 t1 e2 c2 t2 ⊢
    exact ⟨by rw [e1, e2], c2, t2⟩
  | name s i =>
    intro st st' h1 h2
    by_cases ht : STm.name s i = old
    · simpa [replace, ht] using hold_case _ ht st st' h1 h2
    simp only [replace, ht, ite_false]
    exact ⟨rfl, h1, h2⟩
  | cst c =>
    intro st st' h1 h2
    by_cases ht : STm.cst c = old
    · simpa [replace, ht] using hold_case _ ht st st' h1 h2
    simp only [replace, ht, ite_false]
    exact ⟨rfl, h1, h2⟩
  | bool b =>
    intro st st' h1 h2
    by_cases ht : STm.bool b = old
    · simpa [replace, ht] using hold_case _ ht st st' h1 h2
    simp only [replace, ht, ite_false]
    exact ⟨rfl, h1, h2⟩
  | input =>
    intro st st' h1 h2
    by_cases ht : STm.input = old
    · simpa [replace, ht] using hold_case _ ht st st' h1 h2
    simp only [replace, ht, ite_false]
    exact ⟨rfl, h1, h2⟩
  | var x =>
    intro st st' h1 h2
    by_cases ht : STm.var x = old
    · simpa [replace, ht] using hold_case _ ht st st' h1 h2
    simp only [replace, ht, ite_false]
    exact ⟨rfl, h1, h2⟩

end STm

namespace SqProtoS

variable {A : ActSig} {C : CellSig} {q : ℕ}

/-- The updates of `roUpds` of `P` and of `P.replaceOut old new` agree in value, site number and
table, when `old a i` and `new a i` have no sites and their lifts the same value. -/
theorem roUpds_replaceOut (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (old new : (a : A.Act) → A.Ix a → STm N F (CRef C)) (a : A.Act) (i : A.Ix a)
    (hold : (old a i).siteFree d = true) (hnew : (new a i).siteFree d = true)
    (ν : NameVal N) (inp : SqMsg F) (ρ : CRef C.withTbl → SqMsg F)
    (h : (liftC (old a i)).eval ν inp ρ = (liftC (new a i)).eval ν inp ρ) (L : List (CRef C)) :
    ∀ st st' : ℕ × STm N F (CRef C.withTbl), st.1 = st'.1 →
      st.2.eval ν inp ρ = st'.2.eval ν inp ρ →
      (∀ r, ((P.roUpds d a i L st).1 r).map (·.eval ν inp ρ) =
          (((P.replaceOut old new).roUpds d a i L st').1 r).map (·.eval ν inp ρ)) ∧
        (P.roUpds d a i L st).2.1 = ((P.replaceOut old new).roUpds d a i L st').2.1 ∧
        (P.roUpds d a i L st).2.2.eval ν inp ρ =
          ((P.replaceOut old new).roUpds d a i L st').2.2.eval ν inp ρ := by
  induction L with
  | nil => exact fun st st' h1 h2 => ⟨fun _ => rfl, h1, h2⟩
  | cons r rs ih =>
    intro st st' h1 h2
    have hu' : (P.replaceOut old new).upd a i r =
        (P.upd a i r).map (STm.replace (old a i) (new a i)) := rfl
    cases hu : P.upd a i r with
    | none =>
      have hn : (P.replaceOut old new).upd a i r = none := by rw [hu', hu]; rfl
      simpa [roUpds_cons, hu, hn] using ih st st' h1 h2
    | some u =>
      have hs : (P.replaceOut old new).upd a i r = some (STm.replace (old a i) (new a i) u) := by
        rw [hu', hu]; rfl
      obtain ⟨e1, c1, t1⟩ := STm.eval_roize_replace d _ (old a i) (new a i) hold hnew ν inp ρ h
        u st st' h1 h2
      obtain ⟨hf, c2, t2⟩ := ih _ _ c1 t1
      simp only [roUpds_cons, hu, hs]
      refine ⟨fun r' => ?_, c2, t2⟩
      by_cases hr : r' = r
      · simp [hr, e1]
      · simp [hr, hf r']

/-- **The threads after a replacement.** When `old a i` and `new a i` have no sites of the
oracle and their lifts have the same value, the threads of `(a, i)` in `P` and in
`P.replaceOut old new` agree in the values of the condition, the output, the updates and the
final table. -/
theorem roThread_replaceOut (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (old new : (a : A.Act) → A.Ix a → STm N F (CRef C)) (a : A.Act) (i : A.Ix a)
    (hold : (old a i).siteFree d = true) (hnew : (new a i).siteFree d = true)
    (ν : NameVal N) (inp : SqMsg F) (ρ : CRef C.withTbl → SqMsg F)
    (h : (liftC (old a i)).eval ν inp ρ = (liftC (new a i)).eval ν inp ρ) :
    (P.roThread d a i).1.1.eval ν inp ρ =
        ((P.replaceOut old new).roThread d a i).1.1.eval ν inp ρ ∧
      (P.roThread d a i).1.2.1.eval ν inp ρ =
        ((P.replaceOut old new).roThread d a i).1.2.1.eval ν inp ρ ∧
      (∀ r, ((P.roThread d a i).1.2.2 r).map (·.eval ν inp ρ) =
          (((P.replaceOut old new).roThread d a i).1.2.2 r).map (·.eval ν inp ρ)) ∧
      (P.roThread d a i).2.2.eval ν inp ρ =
        ((P.replaceOut old new).roThread d a i).2.2.eval ν inp ρ := by
  have hc : (P.replaceOut old new).cond a i = P.cond a i := rfl
  have ho : (P.replaceOut old new).out a i = STm.replace (old a i) (new a i) (P.out a i) := rfl
  obtain ⟨e2, c2, t2⟩ := STm.eval_roize_replace d (d.siteAns (.inl ⟨a, i⟩)) (old a i) (new a i)
    hold hnew ν inp ρ h (P.out a i)
    ((liftC (P.cond a i)).roize d (d.siteAns (.inl ⟨a, i⟩)) (0, .var C.roTbl)).2
    ((liftC (P.cond a i)).roize d (d.siteAns (.inl ⟨a, i⟩)) (0, .var C.roTbl)).2 rfl rfl
  obtain ⟨f3, -, t3⟩ := P.roUpds_replaceOut d old new a i hold hnew ν inp ρ h _ _ _ c2 t2
  refine ⟨?_, ?_, f3, t3⟩
  · simp only [roThread_eq, hc]
  · simp only [roThread_eq, hc, ho]
    exact e2

/-- Two protocols with the same initial terms and the same updates of `(a, i)`, at stores whose
cells have the same values, have stores of the same cell values after the updates. -/
theorem cellVal_updStore_congr {A' : ActSig} {C' : CellSig} {P Q : SqProtoS N F A' C'}
    (ν : NameVal N) (w w' : SqStore F C') (a : A'.Act) (i : A'.Ix a) (inp : SqMsg F)
    (hinit : P.init = Q.init) (hu : P.upd a i = Q.upd a i) (hw : P.cellVal ν w = Q.cellVal ν w') :
    P.cellVal ν (P.updStore ν w a i inp) = Q.cellVal ν (Q.updStore ν w' a i inp) := by
  funext r
  have hr := congrFun hw r
  simp only [cellVal] at hr ⊢
  simp only [updStore, hu, hw]
  rcases hq : Q.upd a i r with _ | t
  · simpa [hinit] using hr
  · simp [hinit]

/-- The phases of the instances at the random oracle: those of `ph` at the protocol instances,
phase 0 at the hash queries. -/
def roPh (ph : (a : A.Act) → A.Ix a → Bool) : (a : (A.withRO q).Act) → (A.withRO q).Ix a → Bool
  | .inl a, i => ph a i
  | .inr _, _ => false

/-- The updates of the threads of the cut at an instance of phase 0 are those of `P`. -/
theorem roUpds_cut_of_false (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (ph : (a : A.Act) → A.Ix a → Bool) (a : A.Act) (i : A.Ix a) (hph : ph a i = false)
    (L : List (CRef C)) (st : ℕ × STm N F (CRef C.withTbl)) :
    (P.cut ph).roUpds d a i L st = P.roUpds d a i L st := by
  induction L generalizing st with
  | nil => rfl
  | cons r rs ih =>
    have hu : (P.cut ph).upd a i r = P.upd a i r := by simp [cut, hph]
    simp only [roUpds_cons, hu, ih]

/-- The thread of the cut at an instance of phase 0 is that of `P`. -/
theorem roThread_cut_of_false (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (ph : (a : A.Act) → A.Ix a → Bool) (a : A.Act) (i : A.Ix a) (hph : ph a i = false) :
    (P.cut ph).roThread d a i = P.roThread d a i := by
  have hc : (P.cut ph).cond a i = P.cond a i := by simp [cut, hph]
  have ho : (P.cut ph).out a i = P.out a i := by simp [cut, hph]
  simp only [roThread_eq, hc, ho, roUpds_cut_of_false P d ph a i hph]

/-- The terms of the cut at the oracle and of the oracle at the cut agree at an instance of
phase 0. -/
theorem withRO_cut_terms (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (ph : (a : A.Act) → A.Ix a → Bool) (a : (A.withRO q).Act) (i : (A.withRO q).Ix a)
    (hph : roPh ph a i = false) :
    ((P.withRO d).cut (roPh ph)).cond a i = ((P.cut ph).withRO d).cond a i ∧
      ((P.withRO d).cut (roPh ph)).out a i = ((P.cut ph).withRO d).out a i ∧
      ((P.withRO d).cut (roPh ph)).upd a i = ((P.cut ph).withRO d).upd a i := by
  rcases a with a | u
  · have hph' : ph a i = false := hph
    have ht := roThread_cut_of_false P d ph a i hph'
    refine ⟨?_, ?_, ?_⟩
    · show _ = ((P.cut ph).roThread d a i).1.1
      rw [ht]
      simp [cut, hph, withRO]
    · show _ = ((P.cut ph).roThread d a i).1.2.1
      rw [ht]
      simp [cut, hph, withRO]
    · funext r
      rcases r with ⟨c | w, x⟩
      · show _ = ((P.cut ph).roThread d a i).1.2.2 ⟨c, x⟩
        rw [ht]
        simp [cut, hph, withRO]
      · show _ = some ((P.cut ph).roThread d a i).2.2
        rw [ht]
        simp [cut, hph, withRO]
  · exact ⟨rfl, rfl, rfl⟩

/-- The condition of an instance of phase 1 is `false` in both protocols. -/
theorem withRO_cut_cond_true (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (ph : (a : A.Act) → A.Ix a → Bool) (a : (A.withRO q).Act) (i : (A.withRO q).Ix a)
    (hph : roPh ph a i = true) :
    ((P.withRO d).cut (roPh ph)).cond a i = .bool false ∧
      ((P.cut ph).withRO d).cond a i = .bool false := by
  rcases a with a | u
  · have hph' : ph a i = true := hph
    refine ⟨by simp [cut, hph], ?_⟩
    simp [withRO, roThread, roThreadOf, cut, hph', liftC, STm.bind, STm.roize]
  · exact absurd hph (by simp [roPh])

/-- **The cut and the oracle commute.** The cut at the oracle of `P` at the phases `roPh ph` and
the oracle of the cut of `P` at `ph` are equivalent with bound `0`: they differ only in the
update of the table cell, unchanged in value, at the instances of phase 1, which do not
execute. -/
theorem indist_withRO_cut (P : SqProtoS N F A C) (d : ROSpot N F A q)
    (ph : (a : A.Act) → A.Ix a → Bool) :
    Indist ((P.withRO d).cut (roPh ph)).sysS ((P.cut ph).withRO d).sysS fun _ _ => 0 := by
  have hinit : ((P.withRO d).cut (roPh ph)).init = ((P.cut ph).withRO d).init := by
    funext r
    rcases r with ⟨c | w, x⟩ <;> rfl
  refine SqProtoS.indist_of_holds_rel
    (fun ν w w' => ((P.withRO d).cut (roPh ph)).cellVal ν w = ((P.cut ph).withRO d).cellVal ν w')
    (fun _ _ _ => true) rfl (fun ν => by funext r; simp only [cellVal, hinit, storeOf])
    (fun ν h e _ hR => ?_)
    (SqHoldsHS.of_inv _ _ (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ => trivial)
      fun ν t _ => by simp [locBadH])
  rcases hph : roPh ph e.act e.ix
  · obtain ⟨hc, ho, hu⟩ := withRO_cut_terms P d ph e.act e.ix hph
    refine ⟨?_, fun _ => ⟨?_, cellVal_updStore_congr ν _ _ e.act e.ix e.inp hinit hu hR⟩⟩
    · unfold condVal
      rw [hR, hc]
    · unfold outVal
      rw [hR, ho]
  · obtain ⟨hc, hc'⟩ := withRO_cut_cond_true P d ph e.act e.ix hph
    have hp : ((P.withRO d).cut (roPh ph)).condVal ν
        (((P.withRO d).cut (roPh ph)).storeOf ν h) e.act e.ix e.inp = false := by
      unfold condVal
      rw [hc]
      rfl
    have hq : ((P.cut ph).withRO d).condVal ν (((P.cut ph).withRO d).storeOf ν h) e.act e.ix
        e.inp = false := by
      unfold condVal
      rw [hc']
      rfl
    exact ⟨hp.trans hq.symm, fun ht => absurd (hp.symm.trans ht) Bool.false_ne_true⟩

end SqProtoS

end CatCrypt.Crypto.SquirrelLogic
