/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.WF

/-!
# Definedness of the equality tests of a `get`

The check `Pat.rdOkList` of the patterns of a `get` (`CatCryptCore.GameLang.WF`) transfers to the
runs of a well-formed body: at every `get` effect of a run, the terms of the equality tests have
their array reads defined. `CvOp.ReadsDefd` states this for the `read` effects; `CvOp.GetDefd` is
the same invariant for `get`, and `Prog.Safe.and` joins the two.

## Main definitions and results

* `Pat.Defd`, `Pat.DefdList` — every array read of the equality tests of a pattern is defined;
  `Pat.defd_of_rdOk`, `Pat.defdList_of_rdOk` — from the check, where the facts hold;
  `Pat.DefdList.eq_mem` — the term of an equality test of the list is defined.
* `CvOp.GetDefd` — the equality tests of the patterns of a `get` effect are defined.
* `Body.lower_getDefd`, `Branches.lowerAt_getDefd` — in a run of a well-formed body from a memory
  where its facts hold, every `get` has defined equality tests.
* `Pkg.den_getDefd`, `Pkg.den_readsGetDefd` — the same for a call of an instance of a well-formed
  package, alone and together with `Pkg.den_readsDefd`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Defined patterns -/

mutual

/-- Every array read of the terms of the equality tests of a pattern, outside the tests `isDef`,
is defined in the environment. -/
def Pat.Defd (e : ExpEnv S) : Pat S → Prop
  | .var .. => True
  | .app _ ps => Pat.DefdList e ps
  | .eq m => m.Defd e

/-- `Pat.Defd` on every pattern of a list. -/
def Pat.DefdList (e : ExpEnv S) : List (Pat S) → Prop
  | [] => True
  | p :: ps => p.Defd e ∧ Pat.DefdList e ps

end

/-- The term of an equality test of a list of defined patterns is defined. -/
theorem Pat.DefdList.eq_mem {e : ExpEnv S} :
    ∀ {ps : List (Pat S)}, Pat.DefdList e ps → ∀ m : Exp S, Pat.eq m ∈ ps → m.Defd e
  | [], _, _, hm => by simp at hm
  | p :: ps, h, m, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h.1
    · exact Pat.DefdList.eq_mem h.2 m hm

section Facts

variable {m : Mem S} {ι : IdxEnv} {F : Facts S}

mutual

/-- A pattern whose equality tests read facts has them defined where the facts hold. -/
theorem Pat.defd_of_rdOk (cur : List RepIdx) (hF : Facts.Hold m ι F) :
    ∀ p : Pat S, p.rdOk F cur = true → p.Defd (m.env ι)
  | .var .., _ => trivial
  | .app _ ps, h => Pat.defdList_of_rdOk cur hF ps h
  | .eq e, h => Exp.defd_of_rdOk cur hF e h

/-- `Pat.defd_of_rdOk` on lists of patterns. -/
theorem Pat.defdList_of_rdOk (cur : List RepIdx) (hF : Facts.Hold m ι F) :
    ∀ ps : List (Pat S), Pat.rdOkList F cur ps = true → Pat.DefdList (m.env ι) ps
  | [], _ => trivial
  | p :: ps, h => by
    simp only [Pat.rdOkList, Bool.and_eq_true] at h
    exact ⟨Pat.defd_of_rdOk cur hF p h.1, Pat.defdList_of_rdOk cur hF ps h.2⟩

end

end Facts

/-! ## The `get` effect -/

/-- The equality tests of the patterns of a `get` have their reads defined. -/
def CvOp.GetDefd : CvOp S Imp → HSt S → Prop
  | .get _ ps _ ι, s => Pat.DefdList (s.1.env ι) ps
  | _, _ => True

variable (ρ : ParamVal)

/-! ## Runs of well-formed bodies -/

mutual

/-- **Defined equality tests of every `get`.** In a run of a well-formed body at indices `ι`,
from a memory where its facts hold, the equality tests of the patterns of every `get` have their
reads defined. -/
theorem Body.lower_getDefd (hImp : Imp.WellSized) (T : TyEnv S)
    (sc : Site → Option (Ctx S)) (ι : IdxEnv) (hι : (ι.map Prod.fst).Nodup) :
    ∀ (b : Body S Imp) (F : Facts S) (s : HSt S), b.WF T sc (ι.map Prod.fst) F →
    Facts.IsIdx F → Facts.Hold s.1 ι F →
    Prog.Safe (memH ρ) CvOp.GetDefd (fun _ _ => True) (b.lower ρ ι) s
  | .ret _ _, _, _, _, _, _ => ⟨trivial, fun _ _ => trivial⟩
  | .yield, _, _, _, _, _ => trivial
  | .abort _, _, _, _, _, _ => ⟨trivial, fun _ _ => trivial⟩
  | .sample x t k, F, s, hw, hI, hF => by
    refine ⟨trivial, fun r hr => ⟨trivial, fun r' hr' => ?_⟩⟩
    rw [memH_write_eq ρ hr', memH_sample_eq ρ hr]
    exact Body.lower_getDefd hImp T sc ι hι k _ _ hw.2.2
      (Facts.isIdx_append (Facts.isIdx_varFacts _ [x]) hI)
      (Facts.hold_write_varFacts hι hF _ [x] (by simp) (by simpa using hw.2.1))
  | .assign x m k, F, s, hw, hI, hF => by
    refine ⟨trivial, fun r hr => ⟨trivial, fun r' hr' => ?_⟩⟩
    obtain rfl := memH_read_eq ρ hr
    rw [memH_write_eq ρ hr']
    exact Body.lower_getDefd hImp T sc ι hι k _ _ hw.2.2.2.2
      (Facts.isIdx_append (Facts.isIdx_varFacts _ [x]) hI)
      (Facts.hold_write_varFacts hι hF _ [x] (by simp) (by simpa using hw.2.2.2.1))
  | .letPat p m k₁ k₂, F, s, hw, hI, hF => by
    refine ⟨trivial, fun r hr => ⟨trivial, fun r' hr' => ?_⟩⟩
    obtain rfl := memH_read_eq ρ hr
    obtain rfl := memH_matchPat_eq ρ hr'
    dsimp only
    split
    · rename_i bs hbs
      refine ⟨trivial, fun r'' hr'' => ?_⟩
      rw [memH_write_eq ρ hr'']
      have hv := Pat.matchIn_vars _ p _ bs hbs
      exact Body.lower_getDefd hImp T sc ι hι k₁ _ _ hw.2.2.2.2.2.2.1
        (Facts.isIdx_append (Facts.isIdx_varFacts _ _) hI)
        (Facts.hold_write_varFacts hι hF bs p.vars (fun x hx => by rw [hv]; exact hx)
          (fun b hb => hw.2.2.2.2.2.1 b.1 (by rw [← hv]; exact List.mem_map_of_mem hb)))
    · exact Body.lower_getDefd hImp T sc ι hι k₂ F _ hw.2.2.2.2.2.2.2 hI hF
  | .setCell c m k, F, s, hw, hI, hF => by
    refine ⟨trivial, fun r hr => ⟨trivial, fun r' hr' => ?_⟩⟩
    obtain rfl := memH_read_eq ρ hr
    exact Body.lower_getDefd hImp T sc ι hι k F _ hw.2.2.2 hI
      (hF.of_arr_eq hI (memH_arr_eq_of_unit ρ (by intros; simp) hr'))
  | .ite c k₁ k₂, F, s, hw, hI, hF => by
    refine ⟨trivial, fun r hr => ?_⟩
    obtain rfl := memH_read_eq ρ hr
    dsimp only
    split
    · exact Body.lower_getDefd hImp T sc ι hι k₁ F s hw.2.2.1 hI hF
    · exact Body.lower_getDefd hImp T sc ι hι k₂ F s hw.2.2.2 hI hF
  | .find bs k, F, s, hw, hI, hF => by
    refine ⟨trivial, fun r hr => ?_⟩
    obtain ⟨o, ho, rfl⟩ := memH_find_eq ρ hr
    rcases o with _ | jv
    · exact Body.lower_getDefd hImp T sc ι hι k F s hw.2 hI hF
    · refine ⟨trivial, fun r' hr' => ?_⟩
      rw [memH_write_eq ρ hr']
      obtain ⟨br, hbr, hh⟩ := FindQ.holds_of_mem_support ρ _ _ _ _ ho
      obtain ⟨br', hbr', hlen⟩ := FindQ.length_of_mem_support ρ _ _ _ _ ho
      rw [hbr] at hbr'
      cases hbr'
      have hv : bs.vars jv.1 = br.1 := by simp [Branches.vars, hbr]
      rw [hv]
      exact Branches.lowerAt_getDefd hImp T sc ι hι bs F jv.1 br jv.2 s hw.1 hI hbr hlen hh hF
  | .event e ms k, F, s, hw, hI, hF => by
    refine ⟨trivial, fun r hr => ⟨trivial, fun r' hr' => ?_⟩⟩
    obtain rfl := memH_read_eq ρ hr
    exact Body.lower_getDefd hImp T sc ι hι k F _ hw.2.2 hI
      (hF.of_arr_eq hI (memH_arr_eq_of_unit ρ (by intros; simp) hr'))
  | .insert t ms k, F, s, hw, hI, hF => by
    refine ⟨trivial, fun r hr => ⟨trivial, fun r' hr' => ?_⟩⟩
    obtain rfl := memH_read_eq ρ hr
    exact Body.lower_getDefd hImp T sc ι hι k F _ hw.2.2 hI
      (hF.of_arr_eq hI (memH_arr_eq_of_unit ρ (by intros; simp) hr'))
  | .get t ps c k₁ k₂, F, s, hw, hI, hF => by
    refine ⟨Pat.defdList_of_rdOk _ hF ps hw.1, fun r hr => ?_⟩
    obtain ⟨o, ho, rfl⟩ := memH_get_eq ρ hr
    rcases o with _ | bs
    · exact Body.lower_getDefd hImp T sc ι hι k₂ F s hw.2.2.2.2.2.2.2 hI hF
    · refine ⟨trivial, fun r' hr' => ?_⟩
      rw [memH_write_eq ρ hr']
      obtain ⟨ent, -, hm, -⟩ := getDist_mem_support _ _ _ _ _ _ ho
      have hv := Pat.matchList_vars _ ps ent bs hm
      exact Body.lower_getDefd hImp T sc ι hι k₁ _ _ hw.2.2.2.2.2.2.1
        (Facts.isIdx_append (Facts.isIdx_varFacts _ _) hI)
        (Facts.hold_write_varFacts hι hF bs _ (fun x hx => by rw [hv]; exact hx)
          (fun b hb => hw.2.2.2.1 b.1 (by rw [← hv]; exact List.mem_map_of_mem hb)))
  | .call xs q ms k, F, s, hw, hI, hF => by
    refine ⟨trivial, fun r hr => ⟨trivial, fun r' hr' => ⟨trivial, fun r'' hr'' => ?_⟩⟩⟩
    obtain rfl := memH_read_eq ρ hr
    obtain ⟨a, rfl⟩ := memH_call_eq ρ hr'
    rw [memH_write_eq ρ hr'']
    have hlen : xs.length ≤ (Imp.answer q a).length := by
      have := congrArg List.length hw.2.2.1
      simp only [List.length_map] at this
      rw [hImp]
      omega
    have hfst : (xs.zip (Imp.answer q a)).map Prod.fst = xs := List.map_fst_zip hlen
    exact Body.lower_getDefd hImp T sc ι hι k _ _ hw.2.2.2.2.2
      (Facts.isIdx_append (Facts.isIdx_varFacts _ _) hI)
      (Facts.hold_write_varFacts hι hF _ xs (fun x hx => by rw [hfst]; exact hx)
        (fun b hb => hw.2.2.2.2.1 b.1 (by rw [← hfst]; exact List.mem_map_of_mem hb)))
  | .hybrid i n b₁ b₀, F, s, hw, hI, hF => by
    simp only [Body.lower]
    split
    · exact Body.lower_getDefd hImp T sc ι hι b₁ F s hw.2.1 hI hF
    · exact Body.lower_getDefd hImp T sc ι hι b₀ F s hw.2.2 hI hF

/-- Defined equality tests of every `get` in the branch of a `find` chosen with index values at
which its condition holds. -/
theorem Branches.lowerAt_getDefd (hImp : Imp.WellSized) (T : TyEnv S)
    (sc : Site → Option (Ctx S)) (ι : IdxEnv) (hι : (ι.map Prod.fst).Nodup) :
    ∀ (bs : Branches S Imp) (F : Facts S) (j : ℕ) (br : FindBr S) (vs : List ℕ) (s : HSt S),
    bs.WF T sc (ι.map Prod.fst) F → Facts.IsIdx F → bs.query[j]? = some br →
    vs.length = br.1.length → br.holds s.1 ι vs = true → Facts.Hold s.1 ι F →
    Prog.Safe (memH ρ) CvOp.GetDefd (fun _ _ => True) (Branches.lowerAt ρ ι bs j)
      (s.1.write ι.vals (findBind br.1 vs), s.2)
  | .nil, _, _, _, _, _, _, _, hq, _, _, _ => by simp [Branches.query] at hq
  | .cons us defd c k rest, F, 0, br, vs, s, hw, hI, hq, hlen, hh, hF => by
    simp only [Branches.query, List.getElem?_cons_zero, Option.some.injEq] at hq
    subst hq
    simp only [FindBr.holds, Bool.and_eq_true, List.all_eq_true] at hh
    have hus : Facts.Hold (s.1.write ι.vals (findBind us vs)) ι
        (usFacts (ι.map Prod.fst) us ++ F) := by
      rw [← varFacts_map_fst]
      refine Facts.hold_write_varFacts hι hF _ _ (by rw [findBind_fst us vs hlen]; exact
        fun x hx => hx) fun b hb => ?_
      obtain ⟨u, hu, e⟩ := mem_findBind hb
      rw [e]
      exact (hw.1 u hu).2
    have key : ∀ f, f ∈ defd ++ usFacts (ι.map Prod.fst) us ++ F ↔
        f ∈ defd ∨ f ∈ usFacts (ι.map Prod.fst) us ++ F := by
      intro f
      simp only [List.mem_append, or_assoc]
    refine Body.lower_getDefd hImp T sc ι hι k _ _ hw.2.2.2.2.2.1 (fun f hf => ?_)
      (fun f hf => ?_)
    · rcases (key f).1 hf with h | h
      · exact (hw.2.2.1 f h).1
      · rw [← varFacts_map_fst] at h
        exact Facts.isIdx_append (Facts.isIdx_varFacts _ _) hI f h
    · rcases (key f).1 hf with h | h
      · exact hh.1 f h
      · exact hus f h
  | .cons _ _ _ _ rest, F, j + 1, br, vs, s, hw, hI, hq, hlen, hh, hF => by
    simp only [Branches.query, List.getElem?_cons_succ] at hq
    exact Branches.lowerAt_getDefd hImp T sc ι hι rest F j br vs s hw.2.2.2.2.2.2 hI hq hlen
      hh hF

end

/-! ## Calls of a well-formed package -/

/-- The draws of the first activation run no `get`. -/
theorem Pkg.initProg_getDefd (P : Pkg S Imp I) (s : HSt S) :
    Prog.Safe (memH ρ) (CvOp.GetDefd (Imp := Imp)) (fun _ _ => True) P.initProg s := by
  unfold Pkg.initProg initFold
  generalize P.init = l
  induction l generalizing s with
  | nil => exact trivial
  | cons y l ih => exact ⟨trivial, fun r hr => ⟨trivial, fun r' hr' => ih r'.2⟩⟩

/-- **Defined equality tests of every `get` in the denotation.** A call of an instance available
at a state satisfying the invariants, in a well-formed package, runs every `get` with the
equality tests of its patterns defined. -/
theorem Pkg.den_getDefd {P : Pkg S Imp I} (hP : P.WF) (hImp : Imp.WellSized)
    {enc : ExportEnc S I} (henc : enc.ArgsSized P) {st : DenSt S} (hst : P.DenInv st)
    (hA : P.DenArrInv st) {o : I.Orc} (a : I.Arg o) {ĩ : List ℕ} {ι : IdxEnv}
    {xs : List (Var × S.Ty)} {b : Body S Imp}
    (h : P.inst? ρ st.avail o ĩ = some (ι, xs, b)) :
    Prog.Safe (memH ρ) CvOp.GetDefd (fun _ _ => True)
      (P.callProg ρ st.started ι xs (enc.arg o a) b) (st.mem, []) := by
  obtain ⟨F₀, hn, hdec, hI, hok, hw, hstart, hfresh⟩ := Pkg.inst?_entry_hold ρ hP hst hA h
  unfold Pkg.callProg
  refine Prog.Safe.bind _ _ _ (mid := fun _ s' => Facts.Hold s'.1 ι F₀) ?_ ?_
  · cases hs : st.started
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain rfl := hfresh hs
      refine Prog.Safe.mono (fun _ _ h => h.2) ?_ _ _
        (Prog.Safe.and _ _ (Pkg.initProg_safe ρ P _) (Pkg.initProg_getDefd ρ P _))
      rintro _ s' ⟨⟨-, hd⟩, -⟩
      exact (P.hold_initFacts_iff _ _).2 hd
    · simp only [↓reduceIte]
      exact hstart hs
  · rintro _ s' hF
    refine ⟨trivial, fun r hr => ?_⟩
    rw [memH_write_eq ρ hr]
    have hlen := henc o xs b hdec a
    have hfst : ((xs.map Prod.fst).zip (enc.arg o a)).map Prod.fst = xs.map Prod.fst :=
      List.map_fst_zip (by simpa using hlen)
    refine Body.lower_getDefd ρ hImp _ _ ι hn b _ _ hw
      (Facts.isIdx_append (Facts.isIdx_varFacts _ _) hI)
      (Facts.hold_write_varFacts hn hF _ _ (fun x hx => by rw [hfst]; exact hx)
        fun b' hb' => ?_)
    obtain ⟨x, hx, e⟩ := List.mem_map.1 (hfst ▸ List.mem_map_of_mem hb')
    rw [← e]
    exact hok x hx

/-- **Defined reads and defined equality tests in the denotation**: `Pkg.den_readsDefd` and
`Pkg.den_getDefd` of one call. -/
theorem Pkg.den_readsGetDefd {P : Pkg S Imp I} (hP : P.WF) (hImp : Imp.WellSized)
    {enc : ExportEnc S I} (henc : enc.ArgsSized P) {st : DenSt S} (hst : P.DenInv st)
    (hA : P.DenArrInv st) {o : I.Orc} (a : I.Arg o) {ĩ : List ℕ} {ι : IdxEnv}
    {xs : List (Var × S.Ty)} {b : Body S Imp}
    (h : P.inst? ρ st.avail o ĩ = some (ι, xs, b)) :
    Prog.Safe (memH ρ) (fun op s => op.ReadsDefd s ∧ op.GetDefd s)
      (fun out s' => SiteHolds P.siteCtx ι out s' ∧ P.InitDef s')
      (P.callProg ρ st.started ι xs (enc.arg o a) b) (st.mem, []) :=
  Prog.Safe.mono (fun _ _ h => h) (fun _ _ h => h.1) _ _
    (Prog.Safe.and _ _ (Pkg.den_readsDefd ρ hP hImp henc hst hA a h)
      (Pkg.den_getDefd ρ hP hImp henc hst hA a h))

end CatCrypt.GameLang
