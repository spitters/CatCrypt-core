/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Pass.Normalize
public import CatCryptCore.GameLang.Pass.Sim
public import CatCryptCore.GameLang.Pass.LocB
public import CatCryptCore.GameLang.SiteIdxWF

/-!
# Erasure of call-local variables

The comparison of a game with the game that erases the arrays of a list of variables `X` at the
end of each call (`Pkg.gameE`). When every variable of `X` is *call-local* — read, in the body
that defines it, only at the current replication indices after its definition on the same path,
and read by no other body and no guard — the two games are indistinguishable with bound `0`
(`erase_sound`). Passes whose games differ only in call-local variables are compared through the
erased games, where those variables are undefined at the start of every call.

## Main results

* `Pkg.denE`, `Pkg.gameE` — the denotation erasing `X` at the end of each call.
* `Pkg.realizes_gameE` — two erased games, the second with its bodies mapped, related by a map of
  memories under which the call programs simulate each other, realize each other with bound `0`.
* `Exp.locOk`, `Body.locB`, `Branches.locB`, `OSet.locB`, `Pkg.locB` — the check that the
  variables of `X` are call-local (in `Pass.LocB`; `Pkg.locB_inst?` in `SiteIdxWF`).
* `Body.sim_loc` — a run of a body from a memory and from the memory with `X` erased, under the
  check, ends in the same outcome and in memories equal after erasing `X`.
* `erase_sound` — a well-formed game whose variables `X` are call-local and its erased game
  realize each other with bound `0`.
* `Pkg.realizes_gameE_same`, `realizes_of_gameE` — a body transformation simulated from equal
  states in the erased games, and the comparison of two games through their erased games.
* `Body.dropD`, `dropDead`, `dropDead_sound` — removal of the binders of call-local variables
  that their continuation does not mention.
* `moveDownE`, `moveDownE_sound` — CryptoVerif's `move`: `moveDown` followed by `dropDead`, so
  that a binder is removed from a branch that does not read it.
* `Body.saR`, `saRename`, `saRename_sound` — CryptoVerif's `SArename`: the definitions of a
  call-local variable at given paths become definitions of new call-local variables, with the
  reads they dominate, by `Body.ren`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## The game erasing variables at the end of each call -/

/-- The denotation of a package whose memory has the arrays of the variables `X` erased at the
end of each call. -/
noncomputable def Pkg.denE (ρ : ParamVal) (enc : ExportEnc S I) (X : List Var)
    (P : Pkg S Imp I) : CvCtx I Imp.Q Imp.A where
  State := DenSt S
  init := P.initSt
  avail := (P.den ρ enc).avail
  acc := (P.den ρ enc).acc
  body st o i a := ((P.den ρ enc).body st o i a).bind fun r =>
    .ret (({ (r.1 : DenSt S) with mem := r.1.mem.erase X } : DenSt S), r.2)

/-- The game erasing the arrays of the variables `X` at the end of each call. -/
noncomputable abbrev Pkg.gameE (ρ : ParamVal) (enc : ExportEnc S I) (X : List Var)
    (G : Game S I) : CvGame I :=
  (G.denE ρ enc X).over (noOracle Unit) ()

/-- Erasing no variable keeps a memory. -/
theorem Mem.erase_nil (m : Mem S) : m.erase [] = m := by
  cases m
  simp [Mem.erase]

/-- Erasing the same variables twice is erasing them once. -/
theorem Mem.erase_idem (X : List Var) (m : Mem S) : (m.erase X).erase X = m.erase X := by
  rw [Mem.erase_erase]
  simp only [Mem.erase, List.mem_append, or_self]

/-- An oracle set with its bodies mapped by the identity is itself. -/
theorem OSet.mapBody_id : ∀ Q : OSet S Imp I, Q.mapBody id = Q
  | .nil => rfl
  | .par Q₁ Q₂ => by rw [OSet.mapBody, OSet.mapBody_id Q₁, OSet.mapBody_id Q₂]
  | .repl i n Q => by rw [OSet.mapBody, OSet.mapBody_id Q]
  | .decl .. => rfl

/-- A package with its bodies mapped by the identity is itself. -/
theorem Pkg.mapBody_id (P : Pkg S Imp I) : P.mapBody id = P := by
  cases P
  simp [Pkg.mapBody, OSet.mapBody_id]

section Realize

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- The run of a call of the erasing denotation is the run of the call of the denotation with the
memory of the final state erased. -/
theorem Pkg.run_denE_body (X : List Var) (G : Game S I) (st : DenSt S) (o : I.Orc)
    (i : I.Idx o) (a : I.Arg o) :
    OracleAdv.run (noOracle Unit) ((G.denE ρ enc X).body st o i a) () =
      (OracleAdv.run (noOracle Unit) ((G.den ρ enc).body st o i a) ()).map fun y =>
        ((({ (y.1.1 : DenSt S) with mem := y.1.1.mem.erase X } : DenSt S), y.1.2), y.2) :=
  run_bind_ret _ _ _ _

/-- A game and the game erasing no variable realize each other with bound `0`. -/
theorem Pkg.realizes_game_gameE_nil (G : Game S I) :
    Realizes (G.game ρ enc).sys (G.gameE ρ enc []).sys fun _ _ => 0 := by
  refine CvGame.realizes_of_map_conf (fun _ => True) id trivial rfl (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => trivial) ?_
  rintro ⟨⟨st, ⟨⟩⟩, used, log, stopped⟩ a _ _
  change PMF.map _ (PMF.map _ (OracleAdv.run _ ((G.den ρ enc).body st a.1 a.2.1 a.2.2) ())) =
    PMF.map _ (OracleAdv.run _ ((G.denE ρ enc []).body st a.1 a.2.1 a.2.2) ())
  refine Eq.trans ?_ (congrArg (PMF.map _) (Pkg.run_denE_body ρ enc [] G st _ _ _)).symm
  refine (PMF.map_comp _ _ _).trans (Eq.trans ?_ (PMF.map_comp _ _ _).symm)
  refine congrArg (fun f => PMF.map f _) (funext fun y => ?_)
  simp only [Function.comp_apply, Mem.erase_nil]
  rfl

/-- **Realization between erased games.** The game erasing `XL` and the game with its bodies
mapped by `T` erasing `XR` realize each other with bound `0` when, on the states of an invariant
kept by the calls of the first, the call programs of the two games are simulated from a memory
and its image under `F`, the first erasing `XL` before `F` and the second erasing `XR`; the
guards hold equally at a memory and its image; and `F` keeps the initial memory. -/
theorem Pkg.realizes_gameE (G : Game S I) (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S))
    (XL XR : List Var) (F : Mem S → Mem S) (Inv : DenSt S → Prop) (h0 : Inv G.initSt)
    (hF0 : F G.initMem = G.initMem)
    (hnone : ∀ st, Inv st → F (st.mem.erase XL) = (F st.mem).erase XR)
    (hguard : ∀ st, Inv st → ∀ o ĩ vs,
      G.guardOk ρ (F st.mem) st.avail o ĩ vs = G.guardOk ρ st.mem st.avail o ĩ vs)
    (hkeep : ∀ st o i a r, Inv st → ((G.denE ρ enc XL).body st o i a).Returns r → Inv r.1)
    (hstep : ∀ (st : DenSt S) (o : I.Orc) (i : I.Idx o) (a : I.Arg o) ι xs b, Inv st →
      G.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      Sim ρ (fun m => F (m.erase XL)) (Mem.erase XR)
        (G.callProg ρ st.started ι xs (enc.arg o a) b)
        (G.callProg ρ st.started ι xs (enc.arg o a) (T b)) (st.mem, []) (F st.mem, [])) :
    Realizes (G.gameE ρ enc XL).sys ((G.mapBody T).gameE ρ enc XR).sys fun _ _ => 0 := by
  refine CvGame.realizes_of_map_conf (fun c => Inv c.st.1)
    (fun s => (({ s.1 with mem := F s.1.mem } : DenSt S), s.2)) h0 ?_ ?_ ?_ ?_ ?_
  · change (({ G.initSt with mem := F G.initMem } : DenSt S), ()) = ((G.mapBody T).initSt, ())
    rw [hF0]
    rfl
  · intro c o i _
    change ((G.mapBody T).inst? ρ c.st.1.avail o (enc.idx o i)).isSome =
      (G.inst? ρ c.st.1.avail o (enc.idx o i)).isSome
    rw [Pkg.inst?_mapBody, Option.isSome_map]
  · intro c a hc _ r hr
    rw [PMF.support_map] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact hkeep _ _ _ _ _ hc (OracleAdv.returns_of_mem_support_run _ _ _ _ hy)
  · rintro ⟨⟨st, ⟨⟩⟩, used, log, stopped⟩ ⟨o, i, a⟩ hc _
    change PMF.map _ (PMF.map _ (OracleAdv.run _ ((G.denE ρ enc XL).body st o i a) ())) =
      PMF.map _ (OracleAdv.run _ (((G.mapBody T).denE ρ enc XR).body
        { st with mem := F st.mem } o i a) ())
    refine (congrArg (PMF.map _) (congrArg (PMF.map _)
      (Pkg.run_denE_body ρ enc XL G st o i a))).trans ?_
    refine Eq.trans ?_ (congrArg (PMF.map _)
      (Pkg.run_denE_body ρ enc XR (G.mapBody T) { st with mem := F st.mem } o i a)).symm
    refine ((congrArg (PMF.map _) (PMF.map_comp _ _ _)).trans (PMF.map_comp _ _ _)).trans
      (Eq.trans ?_ (PMF.map_comp _ _ _).symm)
    exact Pkg.den_body_mapBody ρ enc G T F (fun m => F (m.erase XL)) (Mem.erase XR) st o i a
      (hnone st hc) fun ι xs b hi => hstep st o i a ι xs b hc hi
  · intro c o i a hc
    change (G.mapBody T).guardOk ρ (F c.st.1.mem) c.st.1.avail o (enc.idx o i) (enc.arg o a) =
      G.guardOk ρ c.st.1.mem c.st.1.avail o (enc.idx o i) (enc.arg o a)
    rw [Pkg.guardOk_mapBody, hguard _ hc]

end Realize

/-! ## Runs from a memory and its erasure -/

/-- **Memories related for the call-local variables `X`** at the indices `ι`: they agree
outside `X`, on the variables `L` at `ι`, on the cells and on the tables. -/
def LocRel (X L : List Var) (ι : IdxEnv) (mL mR : Mem S) : Prop :=
  (∀ v, v ∉ X → mL.arr v = mR.arr v) ∧ (∀ v ∈ L, mL.arr v ι.vals = mR.arr v ι.vals) ∧
    mL.cell = mR.cell ∧ mL.tbl = mR.tbl

section LocRel

variable {X L : List Var} {cur : List RepIdx} {ι : IdxEnv} {mL mR : Mem S}

/-- Related memories agree outside `X`. -/
theorem LocRel.agree (h : LocRel X L ι mL mR) : Mem.AgreeOn (fun v => v ∉ X) mL mR :=
  ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- Writes of the same bindings keep memories related. -/
theorem LocRel.write (h : LocRel X L ι mL mR) (ĩ : List ℕ) (bs : List (Var × Val S)) :
    LocRel X L ι (mL.write ĩ bs) (mR.write ĩ bs) :=
  ⟨fun v hv => funext fun w =>
      Mem.write_arr_eq_of _ _ _ _ _ _ (Or.inl (congrFun (h.1 v hv) w)),
    fun v hv => Mem.write_arr_eq_of _ _ _ _ _ _ (Or.inl (h.2.1 v hv)),
    by simp [h.2.2.1], by simp [h.2.2.2]⟩

/-- Writes of the same bindings at the current indices relate the memories on the variables
written. -/
theorem LocRel.write_cur (h : LocRel X L ι mL mR) (bs : List (Var × Val S)) :
    LocRel X (bs.map Prod.fst ++ L) ι (mL.write ι.vals bs) (mR.write ι.vals bs) := by
  refine ⟨(h.write _ bs).1, fun v hv => ?_, (h.write _ bs).2.2⟩
  rcases List.mem_append.1 hv with hv | hv
  · exact Mem.write_arr_eq_of _ _ _ _ _ _ (Or.inr ⟨rfl, hv⟩)
  · exact (h.write _ bs).2.1 v hv

/-- Erasures of related memories are equal. -/
theorem LocRel.erase_eq (h : LocRel X L ι mL mR) : mL.erase X = mR.erase X :=
  Mem.erase_eq_of_agree h.agree

/-- A read allowed by `locRd` at the values of its indices in the first memory reads the same
array cell in related memories. -/
theorem locRd_arr (h : LocRel X L ι mL mR) (hcur : cur.map ι.get = ι.vals) {x : Var}
    {ix : List (Exp S)} (hx : locRd X cur L x ix = true) :
    mL.arr x ((Exp.evalList (mL.env ι) ix).map S.valIdx) =
      mR.arr x ((Exp.evalList (mL.env ι) ix).map S.valIdx) := by
  unfold locRd at hx
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at hx
  rcases hx with hx | ⟨hL, rfl⟩
  · exact congrFun (h.1 x (by simpa using hx)) _
  · rw [evalList_map_idx, hcur]
    exact h.2.1 x (by simpa using hL)

mutual

/-- A term passing `Exp.locOk` has the same value at related memories. -/
theorem Exp.eval_loc (h : LocRel X L ι mL mR) (hcur : cur.map ι.get = ι.vals) :
    ∀ e : Exp S, e.locOk X cur L = true → e.eval (mL.env ι) = e.eval (mR.env ι)
  | .var x ix, he => by
    simp only [Exp.locOk, Bool.and_eq_true] at he
    have hl := Exp.evalList_loc h hcur ix he.2
    change (mL.env ι).read x _ = (mR.env ι).read x _
    rw [← hl]
    change (mL.arr x ((Exp.evalList (mL.env ι) ix).map S.valIdx)).getD S.dfltVal =
      (mR.arr x ((Exp.evalList (mL.env ι) ix).map S.valIdx)).getD S.dfltVal
    rw [locRd_arr h hcur he.1]
  | .idx _, _ => rfl
  | .cell _, _ => by simp [Exp.eval, Mem.env, h.2.2.1]
  | .isDef x ix, he => by
    simp only [Exp.locOk, Bool.and_eq_true] at he
    have hl := Exp.evalList_loc h hcur ix he.2
    change S.boolVal ((mL.env ι).defd x _) = S.boolVal ((mR.env ι).defd x _)
    rw [← hl]
    change S.boolVal (mL.arr x ((Exp.evalList (mL.env ι) ix).map S.valIdx)).isSome =
      S.boolVal (mR.arr x ((Exp.evalList (mL.env ι) ix).map S.valIdx)).isSome
    rw [locRd_arr h hcur he.1]
  | .app f args, he => by
    simp only [Exp.locOk] at he
    simp only [Exp.eval]
    rw [Exp.evalList_loc h hcur args he]

/-- `Exp.eval_loc` on lists of terms. -/
theorem Exp.evalList_loc (h : LocRel X L ι mL mR) (hcur : cur.map ι.get = ι.vals) :
    ∀ ms : List (Exp S), Exp.locOkList X cur L ms = true →
      Exp.evalList (mL.env ι) ms = Exp.evalList (mR.env ι) ms
  | [], _ => rfl
  | m :: ms, he => by
    simp only [Exp.locOkList, Bool.and_eq_true] at he
    simp only [Exp.evalList]
    rw [Exp.eval_loc h hcur m he.1, Exp.evalList_loc h hcur ms he.2]

end

/-- A pattern reading no variable of `X` matches equally at memories agreeing outside `X`. -/
theorem Pat.matchIn_offX (h : LocRel X L ι mL mR) {p : Pat S} (hp : p.offX X = true)
    (v : Val S) : Pat.matchIn (mL.env ι) p v = Pat.matchIn (mR.env ι) p v :=
  Pat.matchIn_congr (e := mL.env ι) (e' := mR.env ι) rfl (by simp [Mem.env, h.2.2.1]) p v
    fun x hx => Mem.env_congr ι (h.1 x fun hX => by
      have := List.all_eq_true.1 hp x hX
      rw [hx] at this
      cases this)

/-- The condition of a `find` branch passing `FindBr.locOk` holds equally at related
memories, at index values `vs` of the length of its index variables. -/
theorem FindBr.holds_loc (h : LocRel X L ι mL mR) (hcur : cur.map ι.get = ι.vals)
    (br : FindBr S) (hbr : FindBr.locOk X cur L br = true) (vs : List ℕ)
    (hvs : vs.length = br.1.length) :
    br.holds mL ι vs = br.holds mR ι vs := by
  simp only [FindBr.locOk, Bool.and_eq_true] at hbr
  have hw := h.write_cur (findBind br.1 vs)
  rw [findBind_fst br.1 vs hvs] at hw
  simp only [FindBr.holds]
  rw [Exp.eval_loc hw hcur _ hbr.2, list_all_congr _ _ _ fun d hd => ?_]
  have hd' := List.all_eq_true.1 hbr.1 d hd
  simp only [Bool.and_eq_true] at hd'
  have hl := Exp.evalList_loc hw hcur _ hd'.2
  rw [← hl]
  change ((mL.write ι.vals (findBind br.1 vs)).arr d.1 ((Exp.evalList
      ((mL.write ι.vals (findBind br.1 vs)).env ι) d.2).map S.valIdx)).isSome =
    ((mR.write ι.vals (findBind br.1 vs)).arr d.1 ((Exp.evalList
      ((mL.write ι.vals (findBind br.1 vs)).env ι) d.2).map S.valIdx)).isSome
  rw [locRd_arr hw hcur hd'.1]

/-- A candidate of a `find` has an index value per index variable of its branch. -/
theorem FindQ.length_of_mem_cands (ρ : ParamVal) (q : FindQ S) {jv : ℕ × List ℕ}
    (h : jv ∈ q.cands ρ) {br : FindBr S} (hbr : q[jv.1]? = some br) :
    jv.2.length = br.1.length := by
  simp only [FindQ.cands, List.mem_flatMap, List.mem_map] at h
  obtain ⟨⟨br', j⟩, hbj, vs, hvs, rfl⟩ := h
  have hb := List.mem_zipIdx_iff_getElem?.1 hbj
  rw [hb] at hbr
  cases hbr
  simpa using length_of_mem_tuples _ _ hvs

/-- The `find` of branch conditions passing `FindBr.locOk` draws equally at related
memories. -/
theorem FindQ.dist_loc (h : LocRel X L ι mL mR) (hcur : cur.map ι.get = ι.vals)
    (ρ : ParamVal) (q : FindQ S) (hq : ∀ br ∈ q, FindBr.locOk X cur L br = true) :
    q.dist ρ mL ι = q.dist ρ mR ι := by
  unfold FindQ.dist
  congr 2
  funext k
  rcases hq' : q[((q.cands ρ)[k]).1]? with _ | br
  · rfl
  · exact FindBr.holds_loc h hcur br (hq br (List.mem_of_getElem? hq')) _
      (FindQ.length_of_mem_cands ρ q (List.getElem_mem _) hq')

/-- A `get` whose patterns read no variable of `X` and whose condition passes `Exp.locOk` draws
equally at related memories. -/
theorem getDist_loc (h : LocRel X L ι mL mR) (hcur : cur.map ι.get = ι.vals) (t : S.TblName)
    (ps : List (Pat S)) (c : Exp S) (hps : ps.all (Pat.offX X) = true)
    (hc : c.locOk X cur L = true) : getDist mL ι t ps c = getDist mR ι t ps c := by
  have hg : getMatches mL ι t ps c = getMatches mR ι t ps c := by
    unfold getMatches
    rw [h.2.2.2]
    congr 1
    funext ent
    rw [Pat.matchList_congr (e := mL.env ι) (e' := mR.env ι) rfl (by simp [Mem.env, h.2.2.1])
      ps ent fun x hx => Mem.env_congr ι (h.1 x fun hX => ?_)]
    · split
      · rename_i bs _
        rw [Exp.eval_loc (h.write ι.vals bs) hcur c hc]
      · rfl
    · simp only [List.any_eq_true] at hx
      obtain ⟨p, hp, hpx⟩ := hx
      have := List.all_eq_true.1 (List.all_eq_true.1 hps p hp) x hX
      rw [hpx] at this
      cases this
  have key : ∀ l l' : List (List (Var × Val S)), l = l' →
      (cvFind fun _ : Fin l.length => true).map (Option.map fun k => l[k]) =
        (cvFind fun _ : Fin l'.length => true).map (Option.map fun k => l'[k]) := by
    rintro l _ rfl
    rfl
  exact key _ _ hg

end LocRel

section SimLoc

variable (ρ : ParamVal) (X : List Var) (cur : List RepIdx) (ι : IdxEnv)

mutual

/-- **Simulation of a body from a memory and its erasure.** A body passing `Body.locB` runs from
memories related by `LocRel` to equal outcomes and events, and to memories equal after erasing
`X`. -/
theorem Body.sim_loc (hcur : cur.map ι.get = ι.vals) :
    ∀ (b : Body S (ImpSig.empty S)) (L : List Var) (sL sR : HSt S),
    b.locB X cur L = true → LocRel X L ι sL.1 sR.1 → sL.2 = sR.2 →
    Sim ρ (Mem.erase X) (Mem.erase X) (b.lower ρ ι) (b.lower ρ ι) sL sR
  | .ret ms _, L, sL, sR, hb, h, he =>
    sim_read (Exp.evalList_loc h hcur ms hb).symm (sim_pure _ h.erase_eq he)
  | .yield, _, _, _, _, h, he => sim_pure _ h.erase_eq he
  | .abort _, _, _, _, _, h, he => sim_event (sim_pure _ h.erase_eq (by rw [he]))
  | .sample x t k, L, sL, sR, hb, h, he => sim_sample fun v _ => sim_write
      (Body.sim_loc hcur k (x :: L) _ _ hb (h.write_cur [(x, ⟨t, v⟩)]) he)
  | .assign x m k, L, sL, sR, hb, h, he => by
    simp only [Body.locB, Bool.and_eq_true] at hb
    refine sim_read (Exp.evalList_loc h hcur [m] (by simp [Exp.locOkList, hb.1])).symm
      (sim_write ?_)
    exact Body.sim_loc hcur k (x :: L) _ _ hb.2 (h.write_cur _) he
  | .letPat p m k₁ k₂, L, sL, sR, hb, h, he => by
    simp only [Body.locB, Bool.and_eq_true] at hb
    refine sim_read (Exp.evalList_loc h hcur [m] (by simp [Exp.locOkList, hb.1.1.1])).symm
      (sim_matchPat (Pat.matchIn_offX h hb.1.1.2 _).symm ?_)
    split
    · exact sim_write (Body.sim_loc hcur k₁ L _ _ hb.1.2 (h.write _ _) he)
    · exact Body.sim_loc hcur k₂ L _ _ hb.2 h he
  | .setCell c m k, L, sL, sR, hb, h, he => by
    simp only [Body.locB, Bool.and_eq_true] at hb
    refine sim_read (Exp.evalList_loc h hcur [m] (by simp [Exp.locOkList, hb.1])).symm
      (sim_setCell (Body.sim_loc hcur k L _ _ hb.2 ?_ he))
    exact ⟨h.1, h.2.1, by simp [h.2.2.1], h.2.2.2⟩
  | .ite c k₁ k₂, L, sL, sR, hb, h, he => by
    simp only [Body.locB, Bool.and_eq_true] at hb
    refine sim_read (Exp.evalList_loc h hcur [c] (by simp [Exp.locOkList, hb.1.1])).symm ?_
    split
    · exact Body.sim_loc hcur k₁ L _ _ hb.1.2 h he
    · exact Body.sim_loc hcur k₂ L _ _ hb.2 h he
  | .find bs k, L, sL, sR, hb, h, he => by
    simp only [Body.locB, Bool.and_eq_true] at hb
    refine sim_find (FindQ.dist_loc h hcur ρ _ (Branches.locB_query X cur L bs hb.1)).symm
      fun r hr => ?_
    cases r with
    | none => exact Body.sim_loc hcur k L _ _ hb.2 h he
    | some jv =>
      obtain ⟨br, hbr, hlen⟩ := FindQ.length_of_mem_support ρ _ _ _ jv hr
      have hv : bs.vars jv.1 = br.1 := by simp [Branches.vars, hbr]
      have hw := h.write_cur (findBind (bs.vars jv.1) jv.2)
      rw [findBind_fst _ _ (by rw [hv]; exact hlen)] at hw
      exact sim_write (Branches.sim_loc hcur bs jv.1 L _ _ hb.1 hw he)
  | .event _ ms k, L, sL, sR, hb, h, he => by
    simp only [Body.locB, Bool.and_eq_true] at hb
    exact sim_read (Exp.evalList_loc h hcur ms hb.1).symm
      (sim_event (Body.sim_loc hcur k L _ _ hb.2 h (by rw [he])))
  | .insert _ ms k, L, sL, sR, hb, h, he => by
    simp only [Body.locB, Bool.and_eq_true] at hb
    exact sim_read (Exp.evalList_loc h hcur ms hb.1).symm
      (sim_insert (Body.sim_loc hcur k L _ _ hb.2 ⟨h.1, h.2.1, h.2.2.1, by simp [h.2.2.2]⟩ he))
  | .get t ps c k₁ k₂, L, sL, sR, hb, h, he => by
    simp only [Body.locB, Bool.and_eq_true] at hb
    refine sim_get (getDist_loc h hcur t ps c hb.1.1.1 hb.1.1.2).symm fun r _ => ?_
    cases r with
    | none => exact Body.sim_loc hcur k₂ L _ _ hb.2 h he
    | some bs => exact sim_write (Body.sim_loc hcur k₁ L _ _ hb.1.2 (h.write _ _) he)
  | .call _ q _ _, _, _, _, _, _, _ => by cases q
  | .hybrid i n b₁ b₀, L, sL, sR, hb, h, he => by
    simp only [Body.locB, Bool.and_eq_true] at hb
    change Sim ρ _ _ (if ι.get i < ρ n then _ else _) (if ι.get i < ρ n then _ else _) _ _
    split
    · exact Body.sim_loc hcur b₁ L _ _ hb.1 h he
    · exact Body.sim_loc hcur b₀ L _ _ hb.2 h he

/-- **Simulation of the branches of a `find` from a memory and its erasure**, from memories
related on the index variables of the branch taken. -/
theorem Branches.sim_loc (hcur : cur.map ι.get = ι.vals) :
    ∀ (bs : Branches S (ImpSig.empty S)) (j : ℕ) (L : List Var) (sL sR : HSt S),
    Branches.locB X cur L bs = true → LocRel X ((bs.vars j).map Prod.fst ++ L) ι sL.1 sR.1 →
    sL.2 = sR.2 →
    Sim ρ (Mem.erase X) (Mem.erase X) (Branches.lowerAt ρ ι bs j) (Branches.lowerAt ρ ι bs j)
      sL sR
  | .nil, _, _, _, _, _, h, he => sim_pure _ h.erase_eq he
  | .cons us _ _ k _, 0, L, sL, sR, hb, h, he => by
    simp only [Branches.locB, Bool.and_eq_true] at hb
    exact Body.sim_loc hcur k _ sL sR hb.1.2 h he
  | .cons _ _ _ _ rest, j + 1, L, sL, sR, hb, h, he => by
    simp only [Branches.locB, Bool.and_eq_true] at hb
    exact Branches.sim_loc hcur rest j L sL sR hb.2 h he

end

end SimLoc

/-! ## Soundness of erasure -/

section EraseSound

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- Erasing variables keeps the initial memory. -/
theorem Pkg.initMem_erase (P : Pkg S Imp I) (X : List Var) : P.initMem.erase X = P.initMem := by
  unfold Mem.erase Pkg.initMem
  congr 1
  funext y
  split <;> rfl

/-- Memories related at the start of a call: a memory and its erasure. -/
theorem LocRel.erase (X : List Var) (ι : IdxEnv) (m : Mem S) : LocRel X [] ι m (m.erase X) :=
  ⟨fun v hv => (Mem.erase_arr_of_not_mem X m v hv).symm, by simp, rfl, rfl⟩

/-- **Soundness of erasure.** A well-formed game whose variables `X` are call-local
(`Pkg.locB`) and read by no guard, and the game erasing `X` at the end of each call, realize each
other with bound `0`. -/
theorem erase_sound (X : List Var) {G : Game S I} (hG : G.WF) (henc : enc.ArgsSized G)
    (hloc : G.locB X = true) (hg : G.allDecl (guardOffX X) = true) :
    Realizes (G.game ρ enc).sys (G.gameE ρ enc X).sys fun _ _ => 0 := by
  have hImp := ImpSig.wellSized_empty (S := S)
  have h2 : Realizes (G.gameE ρ enc []).sys (G.gameE ρ enc X).sys fun _ _ => 0 := by
    have h := Pkg.realizes_gameE ρ enc G id [] X (Mem.erase X) G.DenInv G.denInv_initSt
      (G.initMem_erase X) (fun st _ => by rw [Mem.erase_nil, Mem.erase_idem])
      (fun st _ o ĩ vs => G.guardOk_erase ρ X (fun av o ĩ ι g hgd c hc y hy => by
        obtain ⟨xs, b, hd⟩ := Pkg.allDecl_guard? ρ _ G hg hgd
        simp only [guardOffX, List.all_eq_true, Bool.not_eq_true'] at hd
        exact hd c hc y hy) _ _ o ĩ vs) ?_ ?_
    · rwa [Pkg.mapBody_id] at h
    · intro st o i a r hst hr
      obtain ⟨r', hr', hr2⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
      obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr2
      have := Pkg.den_body_inv ρ hG hImp henc hst o i a r' hr'
      simp only [Mem.erase_nil]
      exact this
    · intro st o i a ι xs b hst hi
      obtain ⟨-, hn, hdec, -⟩ := Pkg.inst?_entry ρ hG hst hi
      have hloc' := Pkg.locB_inst? ρ hloc hst hi
      have hcur := IdxEnv.map_get ι hn
      have hF : (fun m : Mem S => (m.erase []).erase X) = Mem.erase X :=
        funext fun m => by rw [Mem.erase_nil]
      rw [hF]
      have hlen := henc o xs b hdec a
      have hfst : ((xs.map Prod.fst).zip (enc.arg o a)).map Prod.fst = xs.map Prod.fst :=
        List.map_fst_zip (by simpa using hlen)
      have hcall : ∀ ML MR : Mem S, ∀ e, LocRel X [] ι ML MR →
          Sim ρ (Mem.erase X) (Mem.erase X)
            (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg o a)))
              fun _ => b.lower ρ ι)
            (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg o a)))
              fun _ => (id b).lower ρ ι) (ML, e) (MR, e) := by
        intro ML MR e hr
        refine sim_write ?_
        have hw := hr.write_cur ((xs.map Prod.fst).zip (enc.arg o a))
        rw [hfst, List.append_nil] at hw
        exact Body.sim_loc ρ X _ ι hcur b _ _ _ hloc' hw rfl
      unfold Pkg.callProg
      cases hstarted : st.started
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold Pkg.initProg
        exact sim_initFold (G.init.map Prod.fst) (fun _ _ => True) (post := fun _ _ => True)
          (Rel := fun ML MR => LocRel X [] ι ML MR)
          (fun ML MR y v _ hr => hr.write _ _)
          (fun ML MR e hr _ => hcall ML MR e hr)
          G.init st.mem (st.mem.erase X) [] (fun xt hxt => List.mem_map_of_mem hxt)
          (LocRel.erase X ι st.mem) (Prog.safe_true _ _ _)
      · simp only [↓reduceIte]
        exact hcall st.mem (st.mem.erase X) [] (LocRel.erase X ι st.mem)
  simpa using (G.realizes_game_gameE_nil ρ enc).trans h2

/-- **Realization between erased games from equal states.** The game erasing `X` and the game
with its bodies mapped by `T` erasing `X` realize each other with bound `0` when the draws of the
first activation are not in `X` and the body of every instance and its image are simulated from
equal states where the arrays of `X` are undefined outside the indices of the instance. -/
theorem Pkg.realizes_gameE_same (G : Game S I)
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S)) (X : List Var)
    (hinit : ∀ y ∈ G.init, y.1 ∉ X)
    (hbody : ∀ (st : DenSt S) o ĩ ι xs b, G.inst? ρ st.avail o ĩ = some (ι, xs, b) →
      ∀ s : HSt S, (∀ x ∈ X, ∀ w, (w ≠ ι.vals ∨ x ∉ xs.map Prod.fst) → s.1.arr x w = none) →
      Sim ρ (Mem.erase X) (Mem.erase X) (b.lower ρ ι) ((T b).lower ρ ι) s s) :
    Realizes (G.gameE ρ enc X).sys ((G.mapBody T).gameE ρ enc X).sys fun _ _ => 0 := by
  refine Pkg.realizes_gameE ρ enc G T X X id (fun st => ∀ x ∈ X, ∀ w, st.mem.arr x w = none)
    (fun _ _ _ => rfl) rfl (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) ?_ ?_
  · intro st o i a r _ hr
    obtain ⟨r', -, hr2⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hr
    obtain rfl := (OracleAdv.returns_ret_iff _ _).1 hr2
    intro x hx w
    simp [Mem.erase, hx]
  · intro st o i a ι xs b hst hi
    change Sim ρ (Mem.erase X) (Mem.erase X) _ _ _ _
    have hcall : ∀ ML : Mem S, ∀ e, (∀ x ∈ X, ∀ w, ML.arr x w = none) →
        Sim ρ (Mem.erase X) (Mem.erase X)
          (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg o a)))
            fun _ => b.lower ρ ι)
          (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip (enc.arg o a)))
            fun _ => (T b).lower ρ ι) (ML, e) (ML, e) := by
      intro ML e hu
      refine sim_write (hbody st o _ ι xs b hi _ fun x hx w hw => ?_)
      rcases hw with hw | hw
      · rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inr hw)]
        exact hu x hx w
      · rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl fun hm => hw (by
          obtain ⟨bv, hbv, rfl⟩ := List.mem_map.1 hm
          exact (List.of_mem_zip hbv).1))]
        exact hu x hx w
    unfold Pkg.callProg
    cases hstarted : st.started
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold Pkg.initProg
      exact sim_initFold (G.init.map Prod.fst) (fun _ _ => True) (post := fun _ _ => True)
        (Rel := fun ML MR => MR = ML ∧ ∀ x ∈ X, ∀ w, ML.arr x w = none)
        (fun ML MR y v hy hr => ⟨by rw [hr.1], fun x hx w => by
          rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl (by
            obtain ⟨yt, hyt, rfl⟩ := List.mem_map.1 hy
            simp only [List.map_cons, List.map_nil, List.mem_singleton]
            rintro rfl
            exact hinit yt hyt hx))]
          exact hr.2 x hx w⟩)
        (fun ML MR e hr _ => by
          rw [hr.1]
          exact hcall ML e hr.2)
        G.init st.mem st.mem [] (fun xt hxt => List.mem_map_of_mem hxt) ⟨rfl, hst⟩
        (Prog.safe_true _ _ _)
    · simp only [↓reduceIte]
      exact hcall st.mem [] hst

/-- The guards of an oracle set with its bodies mapped read no variable of `X` when those of the
oracle set read none. -/
theorem OSet.allDecl_guardOffX_mapBody (X : List Var) (T : Body S Imp → Body S Imp) :
    ∀ Q : OSet S Imp I, (Q.mapBody T).allDecl (guardOffX X) = Q.allDecl (guardOffX X)
  | .nil => rfl
  | .par Q₁ Q₂ => by
    simp only [OSet.mapBody, OSet.allDecl, OSet.allDecl_guardOffX_mapBody X T Q₁,
      OSet.allDecl_guardOffX_mapBody X T Q₂]
  | .repl _ _ Q => by simp only [OSet.mapBody, OSet.allDecl, OSet.allDecl_guardOffX_mapBody X T Q]
  | .decl .. => rfl

/-- `OSet.allDecl_guardOffX_mapBody` for packages. -/
theorem Pkg.allDecl_guardOffX_mapBody (X : List Var) (T : Body S Imp → Body S Imp)
    (P : Pkg S Imp I) : (P.mapBody T).allDecl (guardOffX X) = P.allDecl (guardOffX X) := by
  simp [Pkg.allDecl, Pkg.mapBody, OSet.allDecl_guardOffX_mapBody, Function.comp_def]

/-- **Comparison through the erased games.** A well-formed game and the game with its bodies
mapped by `T`, well-formed, both with the variables `X` call-local and read by no guard, realize
each other with bound `0` when their games erasing `X` do. -/
theorem realizes_of_gameE (X : List Var) {G : Game S I}
    (T : Body S (ImpSig.empty S) → Body S (ImpSig.empty S)) (hG : G.WF) (hG' : (G.mapBody T).WF)
    (henc : enc.ArgsSized G) (hloc : G.locB X = true) (hloc' : (G.mapBody T).locB X = true)
    (hg : G.allDecl (guardOffX X) = true)
    (hmid : Realizes (G.gameE ρ enc X).sys ((G.mapBody T).gameE ρ enc X).sys fun _ _ => 0) :
    Realizes (G.game ρ enc).sys ((G.mapBody T).game ρ enc).sys fun _ _ => 0 := by
  have h1 := erase_sound ρ enc X hG henc hloc hg
  have h3 := erase_sound ρ enc X hG' (ExportEnc.argsSized_mapBody T henc) hloc'
    (by rw [Pkg.allDecl_guardOffX_mapBody]; exact hg)
  have h := (h1.trans hmid).trans fun ζ => (h3 ζ).symm
  simpa using h

end EraseSound

/-! ## Removal of unread binders -/

mutual

/-- A body with every binder `x <-R T` or `x <- M` of a variable of `xs` whose continuation does
not mention `x` removed. -/
def Body.dropD (xs : List Var) : Body S Imp → Body S Imp
  | .ret ms n => .ret ms n
  | .yield => .yield
  | .abort e => .abort e
  | .sample x t k => if xs.contains x && !k.occurs x then k.dropD xs else .sample x t (k.dropD xs)
  | .assign x m k =>
    if xs.contains x && !k.occurs x then k.dropD xs else .assign x m (k.dropD xs)
  | .letPat p m k₁ k₂ => .letPat p m (k₁.dropD xs) (k₂.dropD xs)
  | .setCell c m k => .setCell c m (k.dropD xs)
  | .ite c k₁ k₂ => .ite c (k₁.dropD xs) (k₂.dropD xs)
  | .find bs k => .find (Branches.dropD xs bs) (k.dropD xs)
  | .event e ms k => .event e ms (k.dropD xs)
  | .insert t ms k => .insert t ms (k.dropD xs)
  | .get t ps c k₁ k₂ => .get t ps c (k₁.dropD xs) (k₂.dropD xs)
  | .call ys q ms k => .call ys q ms (k.dropD xs)
  | .hybrid i n b₁ b₀ => .hybrid i n (b₁.dropD xs) (b₀.dropD xs)

/-- `Body.dropD` in the bodies of the branches of a `find`. -/
def Branches.dropD (xs : List Var) : Branches S Imp → Branches S Imp
  | .nil => .nil
  | .cons us defd c k rest => .cons us defd c (k.dropD xs) (Branches.dropD xs rest)

end

/-- `Branches.dropD` keeps the branch conditions. -/
theorem Branches.query_dropD (xs : List Var) :
    ∀ bs : Branches S Imp, (Branches.dropD xs bs).query = bs.query
  | .nil => rfl
  | .cons us defd c k rest => by
    rw [Branches.dropD, Branches.query, Branches.query, Branches.query_dropD xs rest]


section DropSound

variable (ρ : ParamVal) (X xs : List Var) (ι : IdxEnv)

/-- The relation of the runs of a body and its image by `Body.dropD`: agreement outside `X` and
on the variables occurring in the body. -/
abbrev DropRel (b : Body S Imp) (mL mR : Mem S) : Prop :=
  Mem.AgreeOn (fun y => y ∉ X ∨ b.occurs y = true) mL mR

mutual

/-- **Simulation of `Body.dropD`.** A body and its image run from memories agreeing outside `X`
and on the variables of the body to equal outcomes and events and to memories equal after erasing
`X`, when `xs` is contained in `X`. -/
theorem Body.sim_dropD (hxs : ∀ x ∈ xs, x ∈ X) :
    ∀ (b : Body S (ImpSig.empty S)) (sL sR : HSt S),
    DropRel X b sL.1 sR.1 → sL.2 = sR.2 →
    Sim ρ (Mem.erase X) (Mem.erase X) (b.lower ρ ι) ((b.dropD xs).lower ρ ι) sL sR
  | .ret ms n, sL, sR, h, he => sim_read (h.evalList ι ms fun x hx => Or.inr (by
      simp [Body.occurs, hx])) (sim_pure _ (Mem.erase_eq_of_agree (h.mono fun _ => Or.inl)) he)
  | .yield, sL, sR, h, he => sim_pure _ (Mem.erase_eq_of_agree (h.mono fun _ => Or.inl)) he
  | .abort _, sL, sR, h, he =>
    sim_event (sim_pure _ (Mem.erase_eq_of_agree (h.mono fun _ => Or.inl)) (by rw [he]))
  | .sample x t k, sL, sR, h, he => by
    simp only [Body.dropD]
    split_ifs with hc
    · simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at hc
      refine sim_sampleL fun v _ => sim_writeL (Body.sim_dropD hxs k _ _ ?_ he)
      refine ⟨fun y hy => ?_, by simp [h.2.1], by simp [h.2.2]⟩
      have hyx : y ≠ x := by
        rintro rfl
        rcases hy with hy | hy
        · exact hy (hxs y hc.1)
        · rw [hc.2] at hy
          cases hy
      funext w
      change (sL.1.write ι.vals _).arr y w = sR.1.arr y w
      rw [Mem.write_arr_of_not_mem _ _ _ y w (Or.inl ?_)]
      · exact congrFun (h.1 y (hy.imp id fun hy => by simp [Body.occurs, hy])) w
      · simpa using hyx
    · exact sim_sample fun v _ => sim_write (Body.sim_dropD hxs k _ _
        ((h.write _ _).mono fun y hy => hy.imp id fun hy => by simp [Body.occurs, hy]) he)
  | .assign x m k, sL, sR, h, he => by
    simp only [Body.dropD]
    split_ifs with hc
    · simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at hc
      refine sim_readL (sim_writeL (Body.sim_dropD hxs k _ _ ?_ he))
      refine ⟨fun y hy => ?_, by simp [h.2.1], by simp [h.2.2]⟩
      have hyx : y ≠ x := by
        rintro rfl
        rcases hy with hy | hy
        · exact hy (hxs y hc.1)
        · rw [hc.2] at hy
          cases hy
      funext w
      change (sL.1.write ι.vals _).arr y w = sR.1.arr y w
      rw [Mem.write_arr_of_not_mem _ _ _ y w (Or.inl ?_)]
      · exact congrFun (h.1 y (hy.imp id fun hy => by simp [Body.occurs, hy])) w
      · simpa using hyx
    · exact sim_read (h.evalList ι [m] fun y hy => Or.inr (by
          simp [Body.occurs, Exp.occursList] at hy ⊢; simp [hy]))
        (sim_write (Body.sim_dropD hxs k _ _
          ((h.write _ _).mono fun y hy => hy.imp id fun hy => by simp [Body.occurs, hy]) he))
  | .letPat p m k₁ k₂, sL, sR, h, he => by
    refine sim_read (h.evalList ι [m] fun y hy => Or.inr (by
        simp [Body.occurs, Exp.occursList] at hy ⊢; simp [hy]))
      (sim_matchPat (Pat.matchIn_congr (e := sL.1.env ι) (e' := sR.1.env ι) rfl
        (by simp [Mem.env, h.2.1]) p _ fun y hy => Mem.env_congr ι (h.1 y (Or.inr (by
          simp [Body.occurs, hy])))).symm ?_)
    split
    · exact sim_write (Body.sim_dropD hxs k₁ _ _
        ((h.write _ _).mono fun y hy => hy.imp id fun hy => by simp [Body.occurs, hy]) he)
    · exact Body.sim_dropD hxs k₂ _ _ (h.mono fun y hy => hy.imp id fun hy => by
        simp [Body.occurs, hy]) he
  | .setCell c m k, sL, sR, h, he => by
    refine sim_read (h.evalList ι [m] fun y hy => Or.inr (by
        simp [Body.occurs, Exp.occursList] at hy ⊢; simp [hy]))
      (sim_setCell (Body.sim_dropD hxs k _ _ ?_ he))
    exact ⟨fun y hy => h.1 y (hy.imp id fun hy => by simp [Body.occurs, hy]),
      by simp [h.2.1], h.2.2⟩
  | .ite c k₁ k₂, sL, sR, h, he => by
    refine sim_read (h.evalList ι [c] fun y hy => Or.inr (by
        simp [Body.occurs, Exp.occursList] at hy ⊢; simp [hy])) ?_
    split
    · exact Body.sim_dropD hxs k₁ _ _ (h.mono fun y hy => hy.imp id fun hy => by
        simp [Body.occurs, hy]) he
    · exact Body.sim_dropD hxs k₂ _ _ (h.mono fun y hy => hy.imp id fun hy => by
        simp [Body.occurs, hy]) he
  | .find bs k, sL, sR, h, he => by
    refine sim_find (by
        rw [Branches.query_dropD]
        exact (FindQ.dist_congr (h.mono fun y hy => Or.inr hy) ρ _ ι fun br hbr y hy => by
          simp [Body.occurs, Branches.occurs_of_mem_query bs br hbr y hy]).symm) fun r _ => ?_
    cases r with
    | none => exact Body.sim_dropD hxs k _ _ (h.mono fun y hy => hy.imp id fun hy => by
        simp [Body.occurs, hy]) he
    | some jv =>
      dsimp only
      have hv : (Branches.dropD xs bs).vars jv.1 = bs.vars jv.1 := by
        unfold Branches.vars
        rw [Branches.query_dropD]
      rw [hv]
      exact sim_write (Branches.sim_dropD hxs bs jv.1 _ _
        ((h.write _ _).mono fun y hy => hy.imp id fun hy => by simp [Body.occurs, hy]) he)
  | .event _ ms k, sL, sR, h, he =>
    sim_read (h.evalList ι ms fun y hy => Or.inr (by simp [Body.occurs, hy]))
      (sim_event (Body.sim_dropD hxs k _ _ (h.mono fun y hy => hy.imp id fun hy => by
        simp [Body.occurs, hy]) (by rw [he])))
  | .insert _ ms k, sL, sR, h, he =>
    sim_read (h.evalList ι ms fun y hy => Or.inr (by simp [Body.occurs, hy]))
      (sim_insert (Body.sim_dropD hxs k _ _ ⟨fun y hy => h.1 y (hy.imp id fun hy => by
        simp [Body.occurs, hy]), h.2.1, by simp [h.2.2]⟩ he))
  | .get t ps c k₁ k₂, sL, sR, h, he => by
    refine sim_get (getDist_congr (h.mono fun y hy => Or.inr hy) ι t ps c fun y hy => by
        simp only [Body.occurs, Bool.or_eq_true] at hy ⊢
        tauto).symm fun r _ => ?_
    cases r with
    | none => exact Body.sim_dropD hxs k₂ _ _ (h.mono fun y hy => hy.imp id fun hy => by
        simp [Body.occurs, hy]) he
    | some bs => exact sim_write (Body.sim_dropD hxs k₁ _ _
        ((h.write _ _).mono fun y hy => hy.imp id fun hy => by simp [Body.occurs, hy]) he)
  | .call _ q _ _, _, _, _, _ => by cases q
  | .hybrid i n b₁ b₀, sL, sR, h, he => by
    change Sim ρ _ _ (if ι.get i < ρ n then _ else _) (if ι.get i < ρ n then _ else _) _ _
    split
    · exact Body.sim_dropD hxs b₁ _ _ (h.mono fun y hy => hy.imp id fun hy => by
        simp [Body.occurs, hy]) he
    · exact Body.sim_dropD hxs b₀ _ _ (h.mono fun y hy => hy.imp id fun hy => by
        simp [Body.occurs, hy]) he

/-- **Simulation of `Branches.dropD`.** -/
theorem Branches.sim_dropD (hxs : ∀ x ∈ xs, x ∈ X) :
    ∀ (bs : Branches S (ImpSig.empty S)) (j : ℕ) (sL sR : HSt S),
    Mem.AgreeOn (fun y => y ∉ X ∨ Branches.occurs y bs = true) sL.1 sR.1 → sL.2 = sR.2 →
    Sim ρ (Mem.erase X) (Mem.erase X) (Branches.lowerAt ρ ι bs j)
      (Branches.lowerAt ρ ι (Branches.dropD xs bs) j) sL sR
  | .nil, _, sL, sR, h, he => sim_pure _ (Mem.erase_eq_of_agree (h.mono fun _ => Or.inl)) he
  | .cons _ _ _ k _, 0, sL, sR, h, he => Body.sim_dropD hxs k sL sR
      (h.mono fun y hy => hy.imp id fun hy => by simp [Branches.occurs, hy]) he
  | .cons _ _ _ _ rest, j + 1, sL, sR, h, he => Branches.sim_dropD hxs rest j sL sR
      (h.mono fun y hy => hy.imp id fun hy => by simp [Branches.occurs, hy]) he

end

end DropSound

/-- **Removal of unread binders of call-local variables.** Every binder `x <-R T` or `x <- M` of a
variable of `xs` whose continuation does not mention `x` is removed, when the package and the
result are well-formed, `xs` is call-local in both and read by no guard, and no draw of the first
activation is in `xs`; `none` otherwise or when no binder is removed. -/
def dropDead (xs : List Var) (P : Pkg S Imp I) : Option (Pkg S Imp I) :=
  if decide (P.mapBody (Body.dropD xs) ≠ P) && P.wfB && (P.mapBody (Body.dropD xs)).wfB &&
      P.locB xs && (P.mapBody (Body.dropD xs)).locB xs && P.allDecl (guardOffX xs) &&
      P.init.all (fun y => !xs.contains y.1) then
    some (P.mapBody (Body.dropD xs))
  else none

/-- **CryptoVerif's `move` with removal from branches that do not read the binder.** `moveDown`
followed by `dropDead`: a binder followed by an `if` whose condition does not read it is moved
into both branches, and removed from each branch that does not mention it. -/
def moveDownE (xs : List Var) (P : Pkg S Imp I) : Option (Pkg S Imp I) :=
  (moveDown xs P).bind (dropDead xs)

section DropDeadSound

variable (ρ : ParamVal) (enc : ExportEnc S I)

/-- **Soundness of `dropDead`.** A game and the game `dropDead xs` returns are indistinguishable
with bound `0`. -/
theorem dropDead_sound {G G' : Game S I} (xs : List Var) (henc : enc.ArgsSized G)
    (h : dropDead xs G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  unfold dropDead at h
  split_ifs at h with hc
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨-, hw⟩, hw'⟩, hl⟩, hl'⟩, hg⟩, hi⟩ := hc
  refine realizes_of_gameE ρ enc xs (Body.dropD xs) (G.wfB_sound hw) (Pkg.wfB_sound _ hw') henc
    hl hl' hg (Pkg.realizes_gameE_same ρ enc G (Body.dropD xs) xs (fun y hy hx => ?_)
      fun _ _ _ ι _ b _ s _ => Body.sim_dropD ρ xs xs ι (fun _ hx => hx) b s s
        ⟨fun _ _ => rfl, rfl, rfl⟩ rfl)
  have := List.all_eq_true.1 hi y hy
  simp [hx] at this

/-- **Soundness of `moveDownE`.** A game and the game `moveDownE xs` returns are
indistinguishable with bound `0`. -/
theorem moveDownE_sound {G G' : Game S I} (xs : List Var) (henc : enc.ArgsSized G)
    (h : moveDownE xs G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  unfold moveDownE at h
  obtain ⟨G₁, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
  have henc₁ : enc.ArgsSized G₁ := by
    unfold moveDown at h₁
    split_ifs at h₁
    cases h₁
    exact ExportEnc.argsSized_mapBody _ henc
  simpa using (moveDown_sound ρ enc xs h₁).trans (dropDead_sound ρ enc xs henc₁ h₂)

end DropDeadSound

/-! ## Splitting a variable defined at several program points -/

/-- The transposition of the variables `x` and `y`. -/
def swapV (x y : Var) (v : Var) : Var := if v = x then y else if v = y then x else v

/-- A transposition is an involution. -/
theorem swapV_swapV (x y v : Var) : swapV x y (swapV x y v) = v := by
  unfold swapV
  split_ifs <;> grind

mutual

/-- **CryptoVerif's `SArename` at the paths of `nm`.** The subbody at a path `p` (numbered as
`Body.child?`) that is a definition `x <-R T; k` or `x <- M; k` with a name `y` for `p` in `nm`
is renamed by the transposition of `x` and `y`: the definition becomes one of `y`, and the reads
of `x` it dominates become reads of `y`. -/
def Body.saR (x : Var) (nm : List (Path × Var)) (p : Path) : Body S Imp → Body S Imp
  | .ret ms n => .ret ms n
  | .yield => .yield
  | .abort e => .abort e
  | .sample z t k =>
    if z = x then
      match nm.lookup p with
      | some y => (Body.sample z t k).ren (swapV x y)
      | none => .sample z t k
    else .sample z t (k.saR x nm (p ++ [0]))
  | .assign z m k =>
    if z = x then
      match nm.lookup p with
      | some y => (Body.assign z m k).ren (swapV x y)
      | none => .assign z m k
    else .assign z m (k.saR x nm (p ++ [0]))
  | .letPat q m k₁ k₂ => .letPat q m (k₁.saR x nm (p ++ [0])) (k₂.saR x nm (p ++ [1]))
  | .setCell c m k => .setCell c m (k.saR x nm (p ++ [0]))
  | .ite c k₁ k₂ => .ite c (k₁.saR x nm (p ++ [0])) (k₂.saR x nm (p ++ [1]))
  | .find bs k => .find (Branches.saR x nm p 0 bs) (k.saR x nm (p ++ [bs.length]))
  | .event e ms k => .event e ms (k.saR x nm (p ++ [0]))
  | .insert t ms k => .insert t ms (k.saR x nm (p ++ [0]))
  | .get t ps c k₁ k₂ => .get t ps c (k₁.saR x nm (p ++ [0])) (k₂.saR x nm (p ++ [1]))
  | .call ys q ms k => .call ys q ms (k.saR x nm (p ++ [0]))
  | .hybrid i n b₁ b₀ => .hybrid i n (b₁.saR x nm (p ++ [0])) (b₀.saR x nm (p ++ [1]))

/-- `Body.saR` in the branches of a `find`, the branch `j` at the path `p ++ [j]`. -/
def Branches.saR (x : Var) (nm : List (Path × Var)) (p : Path) :
    ℕ → Branches S Imp → Branches S Imp
  | _, .nil => .nil
  | j, .cons us defd c k rest =>
    .cons us defd c (k.saR x nm (p ++ [j])) (Branches.saR x nm p (j + 1) rest)

end

/-- `Branches.saR` keeps the branch conditions. -/
theorem Branches.query_saR (x : Var) (nm : List (Path × Var)) (p : Path) :
    ∀ (j : ℕ) (bs : Branches S Imp), (Branches.saR x nm p j bs).query = bs.query
  | _, .nil => rfl
  | j, .cons us defd c k rest => by
    rw [Branches.saR, Branches.query, Branches.query, Branches.query_saR x nm p (j + 1) rest]

mutual

/-- The side condition of `Body.saR x nm p` with the variables `X`: every definition of `x` with
a name in `nm` is a draw or an assignment followed by a body without pattern match, `find` or
`get`; every binder before a definition of `x` is not in `X`; and there is no call. -/
def Body.saOk (x : Var) (X : List Var) (nm : List (Path × Var)) (p : Path) :
    Body S Imp → Bool
  | .ret .. | .yield | .abort _ => true
  | .sample z _ k =>
    if z = x then (nm.lookup p).isNone || k.renOk else !X.contains z && k.saOk x X nm (p ++ [0])
  | .assign z _ k =>
    if z = x then (nm.lookup p).isNone || k.renOk else !X.contains z && k.saOk x X nm (p ++ [0])
  | .letPat q _ k₁ k₂ => q.vars.all (fun v => !X.contains v) && k₁.saOk x X nm (p ++ [0]) &&
      k₂.saOk x X nm (p ++ [1])
  | .setCell _ _ k | .event _ _ k | .insert _ _ k => k.saOk x X nm (p ++ [0])
  | .ite _ k₁ k₂ | .hybrid _ _ k₁ k₂ => k₁.saOk x X nm (p ++ [0]) && k₂.saOk x X nm (p ++ [1])
  | .find bs k => (bs.query.flatMap (·.1)).all (fun u => !X.contains u.1) &&
      Branches.saOk x X nm p 0 bs && k.saOk x X nm (p ++ [bs.length])
  | .get _ ps _ k₁ k₂ => (Pat.varsList ps).all (fun v => !X.contains v) &&
      k₁.saOk x X nm (p ++ [0]) && k₂.saOk x X nm (p ++ [1])
  | .call .. => false

/-- `Body.saOk` on the bodies of the branches of a `find`, the branch `j` at `p ++ [j]`. -/
def Branches.saOk (x : Var) (X : List Var) (nm : List (Path × Var)) (p : Path) :
    ℕ → Branches S Imp → Bool
  | _, .nil => true
  | j, .cons _ _ _ k rest => k.saOk x X nm (p ++ [j]) && Branches.saOk x X nm p (j + 1) rest

end

/-- The renaming by a transposition of two variables with equal arrays keeps a memory. -/
theorem renMem_swapV_eq {x y : Var} {m : Mem S} (h : m.arr x = m.arr y) :
    renMem (swapV x y) m = m := by
  cases m
  simp only [renMem, Mem.mk.injEq, and_true]
  funext v
  unfold swapV
  split_ifs with h1 h2
  · subst h1
    exact h.symm
  · subst h2
    exact h
  · rfl

/-- Erasing variables containing `x` and `y` forgets the renaming by their transposition. -/
theorem renMem_swapV_erase {X : List Var} {x y : Var} (hx : x ∈ X) (hy : y ∈ X) (m : Mem S) :
    (renMem (swapV x y) m).erase X = m.erase X := by
  cases m
  simp only [renMem, Mem.erase, Mem.mk.injEq, and_true]
  funext v
  split_ifs with hv
  · rfl
  · unfold swapV
    split_ifs with h1 h2
    · exact absurd (h1 ▸ hx) hv
    · exact absurd (h2 ▸ hy) hv
    · rfl

/-- Writes of variables outside `X` keep the arrays of `X` undefined. -/
theorem Mem.undef_write {X : List Var} {m : Mem S} (h : ∀ v ∈ X, m.arr v = fun _ => none)
    (ĩ : List ℕ) (bs : List (Var × Val S)) (hbs : ∀ b ∈ bs, b.1 ∉ X) :
    ∀ v ∈ X, (m.write ĩ bs).arr v = fun _ => none := by
  intro v hv
  funext w
  rw [Mem.write_arr_of_not_mem _ _ _ _ _ (Or.inl fun hm => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hm
    exact hbs b hb hv)]
  exact congrFun (h v hv) w

section SaRSound

variable (ρ : ParamVal) (ι : IdxEnv)

/-- **Simulation of a renamed definition.** A body without pattern match, `find` or `get` and its
renaming by the transposition of two variables of `X` with equal arrays simulate each other from
a state to equal outcomes and events and to memories equal after erasing `X`. -/
theorem sim_ren_erase {X : List Var} {x y : Var} (hx : x ∈ X) (hy : y ∈ X)
    (b : Body S (ImpSig.empty S)) (hb : b.renOk = true) (s : HSt S) (hxy : s.1.arr x = s.1.arr y) :
    Sim ρ (Mem.erase X) (Mem.erase X) (b.lower ρ ι) ((b.ren (swapV x y)).lower ρ ι) s s := by
  have h := Body.sim_ren ρ (swapV_swapV x y) ι b hb s
  rw [renMem_swapV_eq hxy] at h
  unfold Sim at h ⊢
  have h' := congrArg (PMF.map fun r : Out S × Mem S × List (S.EvName × List (Val S)) =>
    (r.1, r.2.1.erase X, r.2.2)) h
  rw [PMF.map_comp, PMF.map_comp] at h'
  refine Eq.trans ?_ (h'.trans ?_)
  · refine congrArg (fun f => PMF.map f _) (funext fun r => ?_)
    simp [renMem_swapV_erase hx hy]
  · rfl

variable {X : List Var} {x : Var} {nm : List (Path × Var)}

mutual

/-- **Simulation of `Body.saR`.** A body passing `Body.saOk x X` and its renaming at the paths
of `nm`, whose names are in `X` with `x`, simulate each other from a state where the arrays of
`X` are undefined. -/
theorem Body.sim_saR (hx : x ∈ X) (hnm : ∀ q y, nm.lookup q = some y → y ∈ X) :
    ∀ (b : Body S (ImpSig.empty S)) (p : Path) (s : HSt S), b.saOk x X nm p = true →
    (∀ v ∈ X, s.1.arr v = fun _ => none) →
    Sim ρ (Mem.erase X) (Mem.erase X) (b.lower ρ ι) ((b.saR x nm p).lower ρ ι) s s
  | .ret ms n, _, s, _, _ => sim_read rfl (sim_pure _ rfl rfl)
  | .yield, _, s, _, _ => sim_pure _ rfl rfl
  | .abort _, _, s, _, _ => sim_event (sim_pure _ rfl rfl)
  | .sample z t k, p, s, hb, hu => by
    simp only [Body.saOk] at hb
    simp only [Body.saR]
    split_ifs at hb ⊢ with hz
    · subst hz
      cases hl : nm.lookup p with
      | none => exact rfl
      | some y =>
        simp only [hl, Option.isNone_some, Bool.false_or] at hb
        exact sim_ren_erase ρ ι hx (hnm p y hl) (.sample z t k) hb s
          (by rw [hu z hx, hu y (hnm p y hl)])
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
      have hz' : z ∉ X := by simpa using hb.1
      exact sim_sample fun v _ => sim_write (Body.sim_saR hx hnm k _ _ hb.2
        (Mem.undef_write hu _ _ fun b hb' => by
          rw [List.mem_singleton] at hb'
          subst hb'
          exact hz'))
  | .assign z m k, p, s, hb, hu => by
    simp only [Body.saOk] at hb
    simp only [Body.saR]
    split_ifs at hb ⊢ with hz
    · subst hz
      cases hl : nm.lookup p with
      | none => exact rfl
      | some y =>
        simp only [hl, Option.isNone_some, Bool.false_or] at hb
        exact sim_ren_erase ρ ι hx (hnm p y hl) (.assign z m k) hb s
          (by rw [hu z hx, hu y (hnm p y hl)])
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
      have hz' : z ∉ X := by simpa using hb.1
      exact sim_read rfl (sim_write (Body.sim_saR hx hnm k _ _ hb.2
        (Mem.undef_write hu _ _ fun b hb' => by
          rw [List.mem_singleton] at hb'
          subst hb'
          exact hz')))
  | .letPat q m k₁ k₂, p, s, hb, hu => by
    simp only [Body.saOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hb
    refine sim_read rfl (sim_matchPat rfl ?_)
    split
    next bs hbs =>
      refine sim_write (Body.sim_saR hx hnm k₁ _ _ hb.1.2
        (Mem.undef_write hu _ _ fun b hb' hbX => ?_))
      have hv := Pat.matchIn_vars _ _ _ _ hbs
      have := hb.1.1 b.1 (hv ▸ List.mem_map_of_mem hb')
      simp [hbX] at this
    next => exact Body.sim_saR hx hnm k₂ _ s hb.2 hu
  | .setCell c m k, p, s, hb, hu =>
    sim_read rfl (sim_setCell (Body.sim_saR hx hnm k _ _ hb hu))
  | .ite c k₁ k₂, p, s, hb, hu => by
    simp only [Body.saOk, Bool.and_eq_true] at hb
    refine sim_read rfl ?_
    split
    · exact Body.sim_saR hx hnm k₁ _ s hb.1 hu
    · exact Body.sim_saR hx hnm k₂ _ s hb.2 hu
  | .find bs k, p, s, hb, hu => by
    simp only [Body.saOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hb
    refine sim_find (by rw [Branches.query_saR]) fun r _ => ?_
    cases r with
    | none => exact Body.sim_saR hx hnm k _ s hb.2 hu
    | some jv =>
      dsimp only
      have hv : (Branches.saR x nm p 0 bs).vars jv.1 = bs.vars jv.1 := by
        unfold Branches.vars
        rw [Branches.query_saR]
      rw [hv]
      refine sim_write (Branches.sim_saR hx hnm bs p 0 jv.1 _ hb.1.2
        (Mem.undef_write hu _ _ fun b hb' hbX => ?_))
      obtain ⟨u, hu', hbu⟩ := mem_findBind hb'
      have hq : u ∈ bs.query.flatMap (·.1) := by
        unfold Branches.vars at hu'
        cases hj : bs.query[jv.1]? with
        | none => simp [hj] at hu'
        | some br =>
          simp only [hj, Option.map_some, Option.getD_some] at hu'
          exact List.mem_flatMap.2 ⟨br, List.mem_of_getElem? hj, hu'⟩
      have := hb.1.1 u hq
      rw [hbu] at hbX
      simp [hbX] at this
  | .event _ ms k, p, s, hb, hu =>
    sim_read rfl (sim_event (Body.sim_saR hx hnm k _ _ hb hu))
  | .insert _ ms k, p, s, hb, hu =>
    sim_read rfl (sim_insert (Body.sim_saR hx hnm k _ _ hb hu))
  | .get t ps c k₁ k₂, p, s, hb, hu => by
    simp only [Body.saOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hb
    refine sim_get rfl fun r hr => ?_
    cases r with
    | none => exact Body.sim_saR hx hnm k₂ _ s hb.2 hu
    | some bs =>
      refine sim_write (Body.sim_saR hx hnm k₁ _ _ hb.1.2
        (Mem.undef_write hu _ _ fun b hb' hbX => ?_))
      obtain ⟨ent, -, hm, -⟩ := getDist_mem_support _ _ _ _ _ _ hr
      have hv := Pat.matchList_vars _ _ _ _ hm
      have := hb.1.1 b.1 (hv ▸ List.mem_map_of_mem hb')
      simp [hbX] at this
  | .call _ q _ _, _, _, _, _ => by cases q
  | .hybrid i n b₁ b₀, p, s, hb, hu => by
    simp only [Body.saOk, Bool.and_eq_true] at hb
    change Sim ρ _ _ (if ι.get i < ρ n then _ else _) (if ι.get i < ρ n then _ else _) _ _
    split
    · exact Body.sim_saR hx hnm b₁ _ s hb.1 hu
    · exact Body.sim_saR hx hnm b₀ _ s hb.2 hu

/-- **Simulation of `Branches.saR`.** -/
theorem Branches.sim_saR (hx : x ∈ X) (hnm : ∀ q y, nm.lookup q = some y → y ∈ X) :
    ∀ (bs : Branches S (ImpSig.empty S)) (p : Path) (j₀ j : ℕ) (s : HSt S),
    Branches.saOk x X nm p j₀ bs = true → (∀ v ∈ X, s.1.arr v = fun _ => none) →
    Sim ρ (Mem.erase X) (Mem.erase X) (Branches.lowerAt ρ ι bs j)
      (Branches.lowerAt ρ ι (Branches.saR x nm p j₀ bs) j) s s
  | .nil, _, _, _, _, _, _ => sim_pure _ rfl rfl
  | .cons _ _ _ k _, p, j₀, 0, s, hb, hu => by
    simp only [Branches.saOk, Bool.and_eq_true] at hb
    exact Body.sim_saR hx hnm k _ s hb.1 hu
  | .cons _ _ _ _ rest, p, j₀, j + 1, s, hb, hu => by
    simp only [Branches.saOk, Bool.and_eq_true] at hb
    exact Branches.sim_saR hx hnm rest p (j₀ + 1) j s hb.2 hu

end

end SaRSound

/-- A value found by `List.lookup` is a second component of the list. -/
theorem lookup_mem_snd {α β : Type} [BEq α] :
    ∀ (l : List (α × β)) (a : α) (b : β), l.lookup a = some b → b ∈ l.map Prod.snd
  | [], _, _, h => by simp at h
  | (a', b') :: l, a, b, h => by
    simp only [List.lookup] at h
    split at h
    · cases h
      simp
    · exact List.mem_cons_of_mem _ (lookup_mem_snd l a b h)

/-- The side condition of `saRename x nm` on a declaration with the variables `X`: no argument
is in `X`, and the body passes `Body.saOk`. -/
def saDeclOk (x : Var) (X : List Var) (nm : List (Path × Var)) (xs : List (Var × S.Ty))
    (b : Body S Imp) (_ : List (Exp S)) : Bool :=
  X.all (fun v => !(xs.map Prod.fst).contains v) && b.saOk x X nm []

/-- **CryptoVerif's `SArename x`.** The definition of `x` at each path `p` of a body with a name
`y` in `nm` becomes a definition of `y`, and the reads of `x` it dominates become reads of `y`.
The pass requires that the package and the result are well-formed, that `x` and the names are
call-local in both and read by no guard, that no draw of the first activation and no argument is
one of them, and `Body.saOk`; `none` otherwise or when nothing is renamed. -/
def saRename (x : Var) (nm : List (Path × Var)) (P : Pkg S Imp I) : Option (Pkg S Imp I) :=
  if decide (P.mapBody (Body.saR x nm []) ≠ P) && P.wfB && (P.mapBody (Body.saR x nm [])).wfB &&
      P.locB (x :: nm.map Prod.snd) && (P.mapBody (Body.saR x nm [])).locB (x :: nm.map Prod.snd) &&
      P.allDecl (guardOffX (x :: nm.map Prod.snd)) &&
      P.init.all (fun y => !(x :: nm.map Prod.snd).contains y.1) &&
      P.allDecl (saDeclOk x (x :: nm.map Prod.snd) nm) then
    some (P.mapBody (Body.saR x nm []))
  else none

/-- **Soundness of `saRename`.** A game and the game `saRename x nm` returns are
indistinguishable with bound `0`. -/
theorem saRename_sound (ρ : ParamVal) (enc : ExportEnc S I) {G G' : Game S I} (x : Var)
    (nm : List (Path × Var)) (henc : enc.ArgsSized G) (h : saRename x nm G = some G') :
    Realizes (G.game ρ enc).sys (G'.game ρ enc).sys fun _ _ => 0 := by
  unfold saRename at h
  split_ifs at h with hc
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨-, hw⟩, hw'⟩, hl⟩, hl'⟩, hg⟩, hi⟩, hsa⟩ := hc
  have hnm : ∀ q y, nm.lookup q = some y → y ∈ x :: nm.map Prod.snd :=
    fun q y hq => List.mem_cons_of_mem _ (lookup_mem_snd nm q y hq)
  refine realizes_of_gameE ρ enc _ (Body.saR x nm []) (G.wfB_sound hw) (Pkg.wfB_sound _ hw')
    henc hl hl' hg (Pkg.realizes_gameE_same ρ enc G _ _ (fun y hy hx => ?_)
      fun _ _ _ ι xs b hi' s hpre => ?_)
  · have := List.all_eq_true.1 hi y hy
    simp [hx] at this
  · obtain ⟨g, hd⟩ := Pkg.allDecl_inst? ρ _ G hsa hi'
    simp only [saDeclOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hd
    exact Body.sim_saR ρ ι List.mem_cons_self hnm b [] s hd.2 fun v hv =>
      funext fun w => hpre v hv w (Or.inr (by simpa using hd.1 v hv))

end CatCrypt.GameLang
