/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.CryptoPkgSide

/-!
# Soundness of the plug of a side package

The plug `C.plugPkg L` of a side package `L` into a context `C` is compared with the context over
the replication `!_q L` of `L` through the side game `Pkg.sideKeyed`:

* within the grade, the replication accepts as the side game (`Pkg.accept_repl_sideKeyed`), and
  whiskering by the context gives `Pkg.realizes_sysOver_repl_sideKeyed`;
* a body of the context with `L` plugged, run from a plugged memory, runs as the body against the
  side game from the projection of the memory to the context (`PlugProj.mem`) and the state of
  the side in it (`PlugProj.side`): `Body.simAtS_plugPkg`. Its call case is `simAtS_callAt`, the
  relocation lemma `Body.sim_reloc` at the relocation `plugReloc` of a call site, composed with
  `Body.run_retAssign`.

## Main results

* `Pkg.realizes_sysOver_repl_sideKeyed` — whiskering of the replication by a context.
* `PlugProj`, `SimAtS` and the constructor lemmas `simAtS_read`, …, `simAtS_get`.
* `Body.runL_sideB_events`, `Body.runL_sideB_cells` — runs of side bodies.
* `Body.occurs_subst_renB` — variables of a side body at a call site.
* `plugReloc`, `plugReloc_ok`, `plugReloc_rel`, `simAtS_callAt` — the call of a side at a call
  site.
* `Body.simAtS_plugPkg`, `Branches.simAtS_plugPkg` — simulation of a plugged body.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent

variable {S : CvSig}

/-! ## Whiskering -/

section Whisker

variable {Op : Type} [DecidableEq Op] {q : Op → ℕ} {argTy resTy : Op → List S.Ty}
  {I : CvIface}

/-- **The context over the replication and over the side game.** Under the side conditions,
when the grade `q` bounds the calls of the context, the context over the replication `!_q L`
and the context over the side game of `L` realize one another at distance `0`. -/
theorem Pkg.realizes_sysOver_repl_sideKeyed (ρ ρL : ParamVal) (enc : ExportEnc S I)
    [Fintype I.Orc] (C : Pkg S (slotImp S Op argTy resTy) I) (L : Game S (slotIface S Op q))
    (nq : Op → ParamId) (dflt : List (Val S)) (hL : L.SideB = true) (hside : L.sideOk nq = true)
    (hρ : ∀ o, ρL (nq o) = q o) (hdecl : ∀ o, (L.oracles.sideDecl? o).isSome = true)
    (hq : ∀ o, C.callBound ρ enc o ≤ q o) :
    Realizes (C.sysOver ρ enc (L.repl ρL dflt)) (C.sysOver ρ enc (L.sideKeyed ρL dflt))
        (fun _ _ => 0) ∧
      Realizes (C.sysOver ρ enc (L.sideKeyed ρL dflt)) (C.sysOver ρ enc (L.repl ρL dflt))
        (fun _ _ => 0) := by
  have hB : ∀ {ζ : Type} (Z : Env (Strat ζ (CvCall I) (CvOut I)) ζ),
      ((C.den ρ enc).prot.reduction Z).IsSlotBound (Prod.fst : Op × List (Val S) → Op) q :=
    fun Z o => by
      have hs := C.isSlotBound_reduction (slot := (Prod.fst : Op × List (Val S) → Op)) ρ enc
        (fun _ _ => rfl) Z
      exact (hs o).mono (hq o)
  have hz : ∀ B : OracleAdv (Op × List (Val S)) (List (Val S)) Bool, B.IsSlotBound Prod.fst q →
      KeyedGame.advantage (L.repl ρL dflt) (L.sideKeyed ρL dflt) B = 0 ∧
        KeyedGame.advantage (L.sideKeyed ρL dflt) (L.repl ρL dflt) B = 0 := fun B hB' => by
    simp only [KeyedGame.advantage, L.accept_repl_sideKeyed ρL nq hside hL hρ hdecl dflt B hB',
      absDiff_self, and_self]
  refine ⟨fun _ Z => le_of_eq ?_, fun _ Z => le_of_eq ?_⟩
  · exact ((C.den ρ enc).prot.adv_sys (L.repl ρL dflt) (L.sideKeyed ρL dflt) Z).trans
      (hz _ (hB Z)).1
  · exact ((C.den ρ enc).prot.adv_sys (L.sideKeyed ρL dflt) (L.repl ρL dflt) Z).trans
      (hz _ (hB Z)).2

end Whisker

/-! ## Congruence on the cells read -/

section CellCongr

variable {e e' : ExpEnv S}

mutual

/-- A term evaluates equally at two environments with the same indices and arrays that agree on
the cells it reads. -/
theorem Exp.eval_congr_cells (hi : e.idx = e'.idx) (hr : e.read = e'.read)
    (hd : e.defd = e'.defd) : ∀ m : Exp S, (∀ c ∈ m.cellIds, e.cell c = e'.cell c) →
      m.eval e = m.eval e'
  | .var y ix, h => by
    rw [Exp.eval, Exp.eval, Exp.evalList_congr_cells hi hr hd ix (by simpa [Exp.cellIds] using h),
      hr]
  | .idx i, _ => by rw [Exp.eval, Exp.eval, hi]
  | .cell c, h => by
    rw [Exp.eval, Exp.eval]
    exact h c (by simp [Exp.cellIds])
  | .isDef y ix, h => by
    rw [Exp.eval, Exp.eval, Exp.evalList_congr_cells hi hr hd ix (by simpa [Exp.cellIds] using h),
      hd]
  | .app f args, h => by
    rw [Exp.eval, Exp.eval,
      Exp.evalList_congr_cells hi hr hd args (by simpa [Exp.cellIds] using h)]

/-- `Exp.eval_congr_cells` on lists of terms. -/
theorem Exp.evalList_congr_cells (hi : e.idx = e'.idx) (hr : e.read = e'.read)
    (hd : e.defd = e'.defd) : ∀ ms : List (Exp S),
      (∀ c ∈ Exp.cellIdsList ms, e.cell c = e'.cell c) →
      Exp.evalList e ms = Exp.evalList e' ms
  | [], _ => rfl
  | m :: ms, h => by
    rw [Exp.evalList, Exp.evalList,
      Exp.eval_congr_cells hi hr hd m fun c hc => h c (by simp [Exp.cellIdsList, hc]),
      Exp.evalList_congr_cells hi hr hd ms fun c hc => h c (by simp [Exp.cellIdsList, hc])]

end

mutual

/-- A pattern matches equally at two environments with the same indices and arrays that agree on
the cells it reads. -/
theorem Pat.matchIn_congr_cells (hi : e.idx = e'.idx) (hr : e.read = e'.read)
    (hd : e.defd = e'.defd) : ∀ (p : Pat S) (v : Val S),
      (∀ c ∈ p.cellIds, e.cell c = e'.cell c) → Pat.matchIn e p v = Pat.matchIn e' p v
  | .var _ _, _, _ => by simp only [Pat.matchIn]
  | .eq m, v, h => by
    simp only [Pat.matchIn]
    rw [Exp.eval_congr_cells hi hr hd m (by simpa [Pat.cellIds] using h)]
  | .app f ps, v, h => by
    simp only [Pat.matchIn]
    by_cases hv : ∃ args : List (Val S), args.map Sigma.fst = S.dom f ∧ S.interp f args = v
    · simp only [hv, ↓reduceDIte]
      exact Pat.matchList_congr_cells hi hr hd ps _ (by simpa [Pat.cellIds] using h)
    · simp only [hv, ↓reduceDIte]

/-- `Pat.matchIn_congr_cells` on lists of patterns. -/
theorem Pat.matchList_congr_cells (hi : e.idx = e'.idx) (hr : e.read = e'.read)
    (hd : e.defd = e'.defd) : ∀ (ps : List (Pat S)) (vs : List (Val S)),
      (∀ c ∈ Pat.cellIdsList ps, e.cell c = e'.cell c) →
      Pat.matchList e ps vs = Pat.matchList e' ps vs
  | [], [], _ => rfl
  | p :: ps, v :: vs, h => by
    simp only [Pat.matchList]
    rw [Pat.matchIn_congr_cells hi hr hd p v fun c hc => h c (by simp [Pat.cellIdsList, hc]),
      Pat.matchList_congr_cells hi hr hd ps vs fun c hc => h c (by simp [Pat.cellIdsList, hc])]
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl

end

/-- The cells the terms of a branch condition of a `find` read. -/
def FindBr.cellIds (br : FindBr S) : List CellId :=
  (br.2.1.flatMap fun d => Exp.cellIdsList d.2) ++ br.2.2.cellIds

/-- A branch condition of a `find` holds equally at memories with the same arrays that agree on
the cells it reads. -/
theorem FindBr.holds_congr_cells {m m' : Mem S} (ha : m.arr = m'.arr) (ι : IdxEnv)
    (br : FindBr S) (vs : List ℕ) (hc : ∀ c ∈ br.cellIds, m.cell c = m'.cell c) :
    br.holds m ι vs = br.holds m' ι vs := by
  have hw : (m.write ι.vals (findBind br.1 vs)).arr = (m'.write ι.vals (findBind br.1 vs)).arr :=
    funext fun x => Mem.write_arr_congr_at m m' _ _ x (congrFun ha x)
  have hr : ((m.write ι.vals (findBind br.1 vs)).env ι).read =
      ((m'.write ι.vals (findBind br.1 vs)).env ι).read := by simp [Mem.env, hw]
  have hd : ((m.write ι.vals (findBind br.1 vs)).env ι).defd =
      ((m'.write ι.vals (findBind br.1 vs)).env ι).defd := by simp [Mem.env, hw]
  simp only [FindBr.holds]
  rw [Exp.eval_congr_cells (e := (m.write ι.vals (findBind br.1 vs)).env ι)
      (e' := (m'.write ι.vals (findBind br.1 vs)).env ι) rfl hr hd br.2.2 fun c h => by
      simpa [Mem.env, Mem.write_cell] using hc c (by simp [FindBr.cellIds, h]),
    list_all_congr _ _ _ fun d hd' => ?_]
  rw [Exp.evalList_congr_cells (e := (m.write ι.vals (findBind br.1 vs)).env ι)
      (e' := (m'.write ι.vals (findBind br.1 vs)).env ι) rfl hr hd d.2 fun c h => by
      simpa [Mem.env, Mem.write_cell] using hc c (by
        simp only [FindBr.cellIds, List.mem_append, List.mem_flatMap]
        exact Or.inl ⟨d, hd', h⟩), hd]

/-- The `find` of branch conditions draws equally at memories with the same arrays that agree
on the cells the conditions read. -/
theorem FindQ.dist_congr_cells {m m' : Mem S} (ha : m.arr = m'.arr) (ρ : ParamVal) (q : FindQ S)
    (ι : IdxEnv) (hc : ∀ br ∈ q, ∀ c ∈ br.cellIds, m.cell c = m'.cell c) :
    q.dist ρ m ι = q.dist ρ m' ι := by
  unfold FindQ.dist
  congr 2
  funext k
  rcases hq : q[((q.cands ρ)[k]).1]? with _ | br
  · rfl
  · exact FindBr.holds_congr_cells ha ι br _ (hc br (List.mem_of_getElem? hq))

/-- A `get` draws equally at memories with the same arrays and the same table that agree on the
cells its patterns and condition read. -/
theorem getDist_congr_cells {m m' : Mem S} (ha : m.arr = m'.arr) (ι : IdxEnv) (t : S.TblName)
    (ps : List (Pat S)) (c : Exp S) (ht : m.tbl t = m'.tbl t)
    (hc : ∀ d ∈ Pat.cellIdsList ps ++ c.cellIds, m.cell d = m'.cell d) :
    getDist m ι t ps c = getDist m' ι t ps c := by
  have hr : (m.env ι).read = (m'.env ι).read := by simp [Mem.env, ha]
  have hd : (m.env ι).defd = (m'.env ι).defd := by simp [Mem.env, ha]
  have hg : getMatches m ι t ps c = getMatches m' ι t ps c := by
    unfold getMatches
    rw [ht]
    refine List.filterMap_congr fun ent _ => ?_
    rw [Pat.matchList_congr_cells (e := m.env ι) (e' := m'.env ι) rfl hr hd ps ent fun d h => by
      simpa [Mem.env] using hc d (List.mem_append_left _ h)]
    split
    · rename_i bs _
      have hw : (m.write ι.vals bs).arr = (m'.write ι.vals bs).arr :=
        funext fun x => Mem.write_arr_congr_at m m' _ _ x (congrFun ha x)
      rw [Exp.eval_congr_cells (e := (m.write ι.vals bs).env ι)
        (e' := (m'.write ι.vals bs).env ι) rfl (by simp [Mem.env, hw]) (by simp [Mem.env, hw]) c
        fun d h => by simpa [Mem.env, Mem.write_cell] using hc d (List.mem_append_right _ h)]
    · rfl
  exact congrArg (fun L : List (List (Var × Val S)) =>
    (cvFind fun _ : Fin L.length => true).map (Option.map fun k => L[k])) hg

/-- A term evaluates equally at memories that agree on the arrays of the variables occurring in
it and on the cells it reads. -/
theorem Exp.eval_congr_mem {M M' : Mem S} (ι : IdxEnv) (m : Exp S)
    (ha : ∀ x, m.occurs x = true → M.arr x = M'.arr x)
    (hc : ∀ c ∈ m.cellIds, M.cell c = M'.cell c) :
    m.eval (M.env ι) = m.eval (M'.env ι) := by
  have h1 : m.eval (M.env ι) = m.eval (({ M with cell := M'.cell } : Mem S).env ι) :=
    Exp.eval_congr_cells (e := M.env ι) (e' := ({ M with cell := M'.cell } : Mem S).env ι) rfl rfl
      rfl m fun c h => by simpa [Mem.env] using hc c h
  rw [h1]
  exact Exp.eval_congr (e := ({ M with cell := M'.cell } : Mem S).env ι) (e' := M'.env ι) rfl rfl
    m fun x hx =>
    Mem.env_congr (m := { M with cell := M'.cell }) (m' := M') ι (ha x hx)

end CellCongr

/-! ## The projections of a plugged memory -/

section Proj

/-- The cells and the tables of a side game. -/
abbrev SideSt (S : CvSig) := (CellId → Val S) × (S.TblName → List (List (Val S)))

/-- **The projections of a plugged memory**: the variables `E` the context does not see (the keys
and the tagged temporaries of the side), the cells `cs` and the tables `ts` of the side, the
initial values `c0` of the context at the cells of the side and `l0` of the side at the other
cells. -/
structure PlugProj (S : CvSig) where
  /-- The variables erased from the memory of the context. -/
  E : List Var
  /-- The cells of the side. -/
  cs : CellId → Bool
  /-- The tables of the side. -/
  ts : S.TblName → Bool
  /-- The initial values of the context at the cells of the side. -/
  c0 : CellId → Val S
  /-- The initial values of the side at the other cells. -/
  l0 : CellId → Val S

variable (J : PlugProj S)

/-- The memory of the context in a plugged memory: the variables `E` erased, the cells and the
tables of the side at the initial values of the context. -/
def PlugProj.mem (M : Mem S) : Mem S where
  arr := (M.erase J.E).arr
  cell c := if J.cs c then J.c0 c else M.cell c
  tbl t := if J.ts t then [] else M.tbl t

/-- The state of the side game in a plugged memory: its cells and tables at the cells and the
tables of the side, the initial values of the side elsewhere. -/
def PlugProj.side (M : Mem S) : SideSt S :=
  (fun c => if J.cs c then M.cell c else J.l0 c, fun t => if J.ts t then M.tbl t else [])

variable {J}

/-- Writes of variables other than `E` commute with the projection to the context. -/
theorem PlugProj.mem_write (M : Mem S) (ĩ : List ℕ) (bs : List (Var × Val S))
    (hb : ∀ b ∈ bs, b.1 ∉ J.E) : J.mem (M.write ĩ bs) = (J.mem M).write ĩ bs := by
  refine Mem.ext_fields ?_ ?_ ?_
  · change ((M.write ĩ bs).erase J.E).arr = _
    rw [Mem.erase_write _ _ _ _ hb]
    exact funext fun x => Mem.write_arr_congr_at _ _ _ _ x rfl
  · funext c
    simp [PlugProj.mem, Mem.write_cell]
  · funext t
    simp [PlugProj.mem, Mem.write_tbl]

/-- Writes of variables keep the state of the side. -/
@[simp] theorem PlugProj.side_write (M : Mem S) (ĩ : List ℕ) (bs : List (Var × Val S)) :
    J.side (M.write ĩ bs) = J.side M := by
  simp [PlugProj.side, Mem.write_cell, Mem.write_tbl]

/-- A write of a cell of the context commutes with the projection to the context. -/
theorem PlugProj.mem_setCell (M : Mem S) {c : CellId} (hc : J.cs c = false) (v : Val S) :
    J.mem { M with cell := Function.update M.cell c v } =
      { J.mem M with cell := Function.update (J.mem M).cell c v } := by
  refine Mem.ext_fields rfl (funext fun d => ?_) rfl
  by_cases hd : d = c
  · subst hd
    simp [PlugProj.mem, hc]
  · simp [PlugProj.mem, Function.update_of_ne hd]

/-- A write of a cell of the context keeps the state of the side. -/
theorem PlugProj.side_setCell (M : Mem S) {c : CellId} (hc : J.cs c = false) (v : Val S) :
    J.side { M with cell := Function.update M.cell c v } = J.side M := by
  refine Prod.ext (funext fun d => ?_) rfl
  by_cases hd : d = c
  · subst hd
    simp [PlugProj.side, hc]
  · simp [PlugProj.side, Function.update_of_ne hd]

/-- An insertion into a table of the context commutes with the projection to the context. -/
theorem PlugProj.mem_insert (M : Mem S) {t : S.TblName} (ht : J.ts t = false)
    (vs : List (Val S)) :
    J.mem { M with tbl := Function.update M.tbl t (M.tbl t ++ [vs]) } =
      { J.mem M with tbl := Function.update (J.mem M).tbl t ((J.mem M).tbl t ++ [vs]) } := by
  refine Mem.ext_fields rfl rfl (funext fun d => ?_)
  by_cases hd : d = t
  · subst hd
    simp [PlugProj.mem, ht]
  · simp [PlugProj.mem, Function.update_of_ne hd]

/-- An insertion into a table of the context keeps the state of the side. -/
theorem PlugProj.side_insert (M : Mem S) {t : S.TblName} (ht : J.ts t = false)
    (vs : List (Val S)) :
    J.side { M with tbl := Function.update M.tbl t (M.tbl t ++ [vs]) } = J.side M := by
  refine Prod.ext rfl (funext fun d => ?_)
  by_cases hd : d = t
  · subst hd
    simp [PlugProj.side, ht]
  · simp [PlugProj.side, Function.update_of_ne hd]

/-- Erasing variables of `E` keeps the projection to the context. -/
theorem PlugProj.mem_erase (M : Mem S) {Y : List Var} (hY : ∀ y ∈ Y, y ∈ J.E) :
    J.mem (M.erase Y) = J.mem M := by
  refine Mem.ext_fields (funext fun x => ?_) rfl rfl
  change ((M.erase Y).erase J.E).arr x = (M.erase J.E).arr x
  by_cases hx : x ∈ J.E
  · simp [Mem.erase, hx]
  · have hy : x ∉ Y := fun h => hx (hY x h)
    simp [Mem.erase, hx, hy]

/-- Terms without the variables `E` and the cells of the side evaluate equally in the projection
to the context. -/
theorem PlugProj.evalList_mem (M : Mem S) (ι : IdxEnv) (ms : List (Exp S))
    (h : ∀ x ∈ J.E, Exp.occursList x ms = false) (hc : ∀ c ∈ Exp.cellIdsList ms, J.cs c = false) :
    Exp.evalList ((J.mem M).env ι) ms = Exp.evalList (M.env ι) ms := by
  rw [← Exp.evalList_erase J.E M ι ms h]
  exact Exp.evalList_congr_cells (e := (J.mem M).env ι) (e' := (M.erase J.E).env ι) rfl rfl rfl
    ms fun c h' => by simp [Mem.env, PlugProj.mem, hc c h', Mem.erase]

/-- A pattern without the variables `E` and the cells of the side matches equally in the
projection to the context. -/
theorem PlugProj.matchIn_mem (M : Mem S) (ι : IdxEnv) (p : Pat S) (v : Val S)
    (h : ∀ x ∈ J.E, p.occurs x = false) (hc : ∀ c ∈ p.cellIds, J.cs c = false) :
    Pat.matchIn ((J.mem M).env ι) p v = Pat.matchIn (M.env ι) p v := by
  rw [← Pat.matchIn_erase J.E M ι p v h]
  exact Pat.matchIn_congr_cells (e := (J.mem M).env ι) (e' := (M.erase J.E).env ι) rfl rfl rfl
    p v fun c h' => by simp [Mem.env, PlugProj.mem, hc c h', Mem.erase]

/-- A `find` without the variables `E` and the cells of the side draws equally in the projection
to the context. -/
theorem PlugProj.dist_mem (M : Mem S) (ρ : ParamVal) (q : FindQ S) (ι : IdxEnv)
    (h : ∀ br ∈ q, (∀ u ∈ br.1, u.1 ∉ J.E) ∧
      (∀ x ∈ J.E, ∀ d ∈ br.2.1, d.1 ≠ x ∧ Exp.occursList x d.2 = false) ∧
      ∀ x ∈ J.E, br.2.2.occurs x = false)
    (hc : ∀ br ∈ q, ∀ c ∈ br.cellIds, J.cs c = false) :
    q.dist ρ (J.mem M) ι = q.dist ρ M ι := by
  rw [← FindQ.dist_erase ρ q J.E M ι h]
  exact FindQ.dist_congr_cells (m := J.mem M) (m' := M.erase J.E) rfl ρ q ι
    fun br hbr c h' => by simp [PlugProj.mem, hc br hbr c h', Mem.erase]

/-- A `get` of a table of the context without the variables `E` and the cells of the side draws
equally in the projection to the context. -/
theorem PlugProj.getDist_mem (M : Mem S) (ι : IdxEnv) (t : S.TblName) (ps : List (Pat S))
    (c : Exp S) (ht : J.ts t = false) (hp : ∀ x ∈ J.E, ∀ p ∈ ps, p.occurs x = false)
    (hcx : ∀ x ∈ J.E, c.occurs x = false)
    (hc : ∀ d ∈ Pat.cellIdsList ps ++ c.cellIds, J.cs d = false) :
    getDist (J.mem M) ι t ps c = getDist M ι t ps c := by
  rw [← getDist_erase J.E M ι t ps c hp hcx]
  exact getDist_congr_cells (m := J.mem M) (m' := M.erase J.E) rfl ι t ps c
    (by simp [PlugProj.mem, ht, Mem.erase]) fun d h' => by simp [PlugProj.mem, hc d h', Mem.erase]

end Proj

/-! ## Simulation against the side game -/

section SimS

variable {Imp : ImpSig S} (ρ : ParamVal) (J : PlugProj S)
  (O : SideSt S → Imp.Q → PMF (Imp.A × SideSt S))

/-- The run of a program importing `Imp` against an oracle with the state of a side game. -/
noncomputable def runS {α : Type} (p : Prog S Imp α) (st : HSt S) (σ : SideSt S) :
    PMF ((α × HSt S) × SideSt S) :=
  OracleAdv.run O (Prog.run (memH ρ) p st) σ

/-- **Simulation against the side game at a memory.** From the plugged memory `M`, the run of
the plugged program `pL` and the run of the context's program `pR` against the oracle `O` from
the projection of `M` to the context and the state of the side in `M` agree on the result, the
projection to the context, the events and the state of the side. -/
def SimAtS {α : Type} (M : Mem S) (pL : Prog S (ImpSig.empty S) α) (pR : Prog S Imp α) : Prop :=
  ∀ evs, (runL ρ pL (M, evs)).map (fun r => (r.1.1, (J.mem r.1.2.1, r.1.2.2), J.side r.1.2.1)) =
    (runS ρ O pR (J.mem M, evs) (J.side M)).map fun r => (r.1.1, r.1.2, r.2)

variable {ρ J O}

/-- Simulation against the side game at a returned value. -/
theorem simAtS_pure {α : Type} (M : Mem S) (a : α) : SimAtS ρ J O M (.pure a) (.pure a) := by
  intro evs
  change PMF.map _ (PMF.pure _) = PMF.map _ (PMF.pure _)
  rw [PMF.pure_map, PMF.pure_map]

/-- Simulation against the side game at a read of terms evaluating equally in the projection. -/
theorem simAtS_read {α : Type} {M : Mem S} {ms : List (Exp S)} {ι : IdxEnv}
    {kL : List (Val S) → Prog S (ImpSig.empty S) α} {kR : List (Val S) → Prog S Imp α}
    (hms : Exp.evalList ((J.mem M).env ι) ms = Exp.evalList (M.env ι) ms)
    (h : SimAtS ρ J O M (kL (Exp.evalList (M.env ι) ms)) (kR (Exp.evalList (M.env ι) ms))) :
    SimAtS ρ J O M (.liftBind (CvOp.read ms ι) kL) (.liftBind (CvOp.read ms ι) kR) := by
  intro evs
  have h1 : runL ρ (.liftBind (CvOp.read ms ι) kL : Prog S (ImpSig.empty S) α) (M, evs) =
      runL ρ (kL (Exp.evalList (M.env ι) ms)) (M, evs) := rfl
  have h2 : runS ρ O (.liftBind (CvOp.read ms ι) kR : Prog S Imp α) (J.mem M, evs) (J.side M) =
      runS ρ O (kR (Exp.evalList ((J.mem M).env ι) ms)) (J.mem M, evs) (J.side M) := rfl
  rw [h1, h2, hms]
  exact h evs

/-- Simulation against the side game at a write of variables other than `E`. -/
theorem simAtS_write {α : Type} {M : Mem S} {ĩ : List ℕ} {bs : List (Var × Val S)}
    {kL : Unit → Prog S (ImpSig.empty S) α} {kR : Unit → Prog S Imp α}
    (hb : ∀ b ∈ bs, b.1 ∉ J.E) (h : SimAtS ρ J O (M.write ĩ bs) (kL ()) (kR ())) :
    SimAtS ρ J O M (.liftBind (CvOp.write ĩ bs) kL) (.liftBind (CvOp.write ĩ bs) kR) := by
  intro evs
  have h1 : runL ρ (.liftBind (CvOp.write ĩ bs) kL : Prog S (ImpSig.empty S) α) (M, evs) =
      runL ρ (kL ()) (M.write ĩ bs, evs) := rfl
  have h2 : runS ρ O (.liftBind (CvOp.write ĩ bs) kR : Prog S Imp α) (J.mem M, evs)
      (J.side M) = runS ρ O (kR ()) ((J.mem M).write ĩ bs, evs) (J.side M) := rfl
  rw [h1, h2, ← J.mem_write M ĩ bs hb, ← J.side_write M ĩ bs]
  exact h evs

/-- Simulation against the side game at a write of a cell of the context. -/
theorem simAtS_setCell {α : Type} {M : Mem S} {c : CellId} {v : Val S}
    {kL : Unit → Prog S (ImpSig.empty S) α} {kR : Unit → Prog S Imp α} (hc : J.cs c = false)
    (h : SimAtS ρ J O { M with cell := Function.update M.cell c v } (kL ()) (kR ())) :
    SimAtS ρ J O M (.liftBind (CvOp.setCell c v) kL) (.liftBind (CvOp.setCell c v) kR) := by
  intro evs
  have h1 : runL ρ (.liftBind (CvOp.setCell c v) kL : Prog S (ImpSig.empty S) α) (M, evs) =
      runL ρ (kL ()) ({ M with cell := Function.update M.cell c v }, evs) := rfl
  have h2 : runS ρ O (.liftBind (CvOp.setCell c v) kR : Prog S Imp α) (J.mem M, evs)
      (J.side M) = runS ρ O (kR ())
        ({ J.mem M with cell := Function.update (J.mem M).cell c v }, evs) (J.side M) := rfl
  rw [h1, h2, ← J.mem_setCell M hc v, ← J.side_setCell M hc v]
  exact h evs

/-- Simulation against the side game at an event. -/
theorem simAtS_event {α : Type} {M : Mem S} {e : S.EvName} {vs : List (Val S)}
    {kL : Unit → Prog S (ImpSig.empty S) α} {kR : Unit → Prog S Imp α}
    (h : SimAtS ρ J O M (kL ()) (kR ())) :
    SimAtS ρ J O M (.liftBind (CvOp.event e vs) kL) (.liftBind (CvOp.event e vs) kR) :=
  fun evs => h (evs ++ [(e, vs)])

/-- Simulation against the side game at an insertion into a table of the context. -/
theorem simAtS_insert {α : Type} {M : Mem S} {t : S.TblName} {vs : List (Val S)}
    {kL : Unit → Prog S (ImpSig.empty S) α} {kR : Unit → Prog S Imp α} (ht : J.ts t = false)
    (h : SimAtS ρ J O { M with tbl := Function.update M.tbl t (M.tbl t ++ [vs]) } (kL ())
      (kR ())) :
    SimAtS ρ J O M (.liftBind (CvOp.insert t vs) kL) (.liftBind (CvOp.insert t vs) kR) := by
  intro evs
  have h1 : runL ρ (.liftBind (CvOp.insert t vs) kL : Prog S (ImpSig.empty S) α) (M, evs) =
      runL ρ (kL ()) ({ M with tbl := Function.update M.tbl t (M.tbl t ++ [vs]) }, evs) := rfl
  have h2 : runS ρ O (.liftBind (CvOp.insert t vs) kR : Prog S Imp α) (J.mem M, evs)
      (J.side M) = runS ρ O (kR ())
        ({ J.mem M with tbl := Function.update (J.mem M).tbl t ((J.mem M).tbl t ++ [vs]) },
          evs) (J.side M) := rfl
  rw [h1, h2, ← J.mem_insert M ht vs, ← J.side_insert M ht vs]
  exact h evs

/-- Simulation against the side game at a draw. -/
theorem simAtS_sample {α : Type} {M : Mem S} {t : S.Ty}
    {kL : S.Car t → Prog S (ImpSig.empty S) α} {kR : S.Car t → Prog S Imp α}
    (h : ∀ v, SimAtS ρ J O M (kL v) (kR v)) :
    SimAtS ρ J O M (.liftBind (CvOp.sample t) kL) (.liftBind (CvOp.sample t) kR) := by
  intro evs
  have h1 : runL ρ (.liftBind (CvOp.sample t) kL : Prog S (ImpSig.empty S) α) (M, evs) =
      (S.dist t).bind fun v => runL ρ (kL v) (M, evs) := rfl
  have h2 : runS ρ O (.liftBind (CvOp.sample t) kR : Prog S Imp α) (J.mem M, evs) (J.side M) =
      (S.dist t).bind fun v => runS ρ O (kR v) (J.mem M, evs) (J.side M) := rfl
  rw [h1, h2, PMF.map_bind, PMF.map_bind]
  exact congrArg _ (funext fun v => h v evs)

/-- Simulation against the side game at a match of a pattern matching equally in the
projection. -/
theorem simAtS_matchPat {α : Type} {M : Mem S} {p : Pat S} {v : Val S} {ι : IdxEnv}
    {kL : Option (List (Var × Val S)) → Prog S (ImpSig.empty S) α}
    {kR : Option (List (Var × Val S)) → Prog S Imp α}
    (hp : Pat.matchIn ((J.mem M).env ι) p v = Pat.matchIn (M.env ι) p v)
    (h : SimAtS ρ J O M (kL (Pat.matchIn (M.env ι) p v)) (kR (Pat.matchIn (M.env ι) p v))) :
    SimAtS ρ J O M (.liftBind (CvOp.matchPat p v ι) kL) (.liftBind (CvOp.matchPat p v ι) kR) := by
  intro evs
  have h1 : runL ρ (.liftBind (CvOp.matchPat p v ι) kL : Prog S (ImpSig.empty S) α) (M, evs) =
      runL ρ (kL (Pat.matchIn (M.env ι) p v)) (M, evs) := rfl
  have h2 : runS ρ O (.liftBind (CvOp.matchPat p v ι) kR : Prog S Imp α) (J.mem M, evs)
      (J.side M) = runS ρ O (kR (Pat.matchIn ((J.mem M).env ι) p v)) (J.mem M, evs)
        (J.side M) := rfl
  rw [h1, h2, hp]
  exact h evs

/-- Simulation against the side game at a `find` drawing equally in the projection. -/
theorem simAtS_find {α : Type} {M : Mem S} {qL qR : FindQ S} {ι : IdxEnv}
    {kL : Option (ℕ × List ℕ) → Prog S (ImpSig.empty S) α}
    {kR : Option (ℕ × List ℕ) → Prog S Imp α}
    (hq : qR.dist ρ (J.mem M) ι = qL.dist ρ M ι) (h : ∀ r, SimAtS ρ J O M (kL r) (kR r)) :
    SimAtS ρ J O M (.liftBind (CvOp.find qL ι) kL) (.liftBind (CvOp.find qR ι) kR) := by
  intro evs
  have h1 : runL ρ (.liftBind (CvOp.find qL ι) kL : Prog S (ImpSig.empty S) α) (M, evs) =
      (qL.dist ρ M ι).bind fun r => runL ρ (kL r) (M, evs) := rfl
  have h2 : runS ρ O (.liftBind (CvOp.find qR ι) kR : Prog S Imp α) (J.mem M, evs) (J.side M) =
      (qR.dist ρ (J.mem M) ι).bind fun r => runS ρ O (kR r) (J.mem M, evs) (J.side M) := rfl
  rw [h1, h2, hq, PMF.map_bind, PMF.map_bind]
  exact congrArg _ (funext fun r => h r evs)

/-- Simulation against the side game at a `get` drawing equally in the projection. -/
theorem simAtS_get {α : Type} {M : Mem S} {t : S.TblName} {ps : List (Pat S)} {c : Exp S}
    {ι : IdxEnv} {kL : Option (List (Var × Val S)) → Prog S (ImpSig.empty S) α}
    {kR : Option (List (Var × Val S)) → Prog S Imp α}
    (hg : getDist (J.mem M) ι t ps c = getDist M ι t ps c)
    (h : ∀ r ∈ (getDist M ι t ps c).support, SimAtS ρ J O M (kL r) (kR r)) :
    SimAtS ρ J O M (.liftBind (CvOp.get t ps c ι) kL) (.liftBind (CvOp.get t ps c ι) kR) := by
  intro evs
  have h1 : runL ρ (.liftBind (CvOp.get t ps c ι) kL : Prog S (ImpSig.empty S) α) (M, evs) =
      (getDist M ι t ps c).bind fun r => runL ρ (kL r) (M, evs) := rfl
  have h2 : runS ρ O (.liftBind (CvOp.get t ps c ι) kR : Prog S Imp α) (J.mem M, evs)
      (J.side M) = (getDist (J.mem M) ι t ps c).bind fun r =>
        runS ρ O (kR r) (J.mem M, evs) (J.side M) := rfl
  rw [h1, h2, hg, PMF.map_bind, PMF.map_bind]
  exact pmf_bind_congr_support _ fun r hr => h r hr evs

end SimS

/-! ## Runs of side bodies -/

section SideRun

/-- **A side body runs without parameters and events.** The run of a side body does not depend on
the parameter values and leaves the events. -/
theorem Body.runL_sideB_events (ρ ρ' : ParamVal) (ι : IdxEnv) :
    ∀ (b : Body S (ImpSig.empty S)) (m : Mem S) (evs evs' : List (S.EvName × List (Val S))),
      b.sideB = true →
      runL ρ (b.lower ρ ι) (m, evs) =
        (runL ρ' (b.lower ρ' ι) (m, evs')).map fun z => ((z.1.1, (z.1.2.1, evs)), z.2)
  | .ret ms n, m, evs, evs', _ => by
    rw [Body.runL_lower_ret, Body.runL_lower_ret, PMF.pure_map]
  | .sample x t k, m, evs, evs', hb => by
    simp only [Body.sideB] at hb
    rw [Body.runL_lower_sample, Body.runL_lower_sample, PMF.map_bind]
    exact congrArg _ (funext fun v => Body.runL_sideB_events ρ ρ' ι k _ evs evs' hb)
  | .assign x M k, m, evs, evs', hb => by
    simp only [Body.sideB] at hb
    rw [Body.runL_lower_assign, Body.runL_lower_assign]
    exact Body.runL_sideB_events ρ ρ' ι k _ evs evs' hb
  | .letPat p M k₁ k₂, m, evs, evs', hb => by
    simp only [Body.sideB, Bool.and_eq_true] at hb
    rw [Body.runL_lower_letPat, Body.runL_lower_letPat]
    dsimp only
    cases Pat.matchIn (m.env ι) p (M.eval (m.env ι)) with
    | none => exact Body.runL_sideB_events ρ ρ' ι k₂ _ evs evs' hb.2
    | some bs => exact Body.runL_sideB_events ρ ρ' ι k₁ _ evs evs' hb.1
  | .setCell c M k, m, evs, evs', hb => by
    simp only [Body.sideB] at hb
    rw [Body.runL_lower_setCell, Body.runL_lower_setCell]
    exact Body.runL_sideB_events ρ ρ' ι k _ evs evs' hb
  | .ite c k₁ k₂, m, evs, evs', hb => by
    simp only [Body.sideB, Bool.and_eq_true] at hb
    rw [Body.runL_lower_ite, Body.runL_lower_ite]
    dsimp only
    split_ifs
    · exact Body.runL_sideB_events ρ ρ' ι k₁ _ evs evs' hb.1
    · exact Body.runL_sideB_events ρ ρ' ι k₂ _ evs evs' hb.2
  | .insert t ms k, m, evs, evs', hb => by
    simp only [Body.sideB] at hb
    rw [Body.runL_lower_insert, Body.runL_lower_insert]
    exact Body.runL_sideB_events ρ ρ' ι k _ evs evs' hb
  | .get t ps c k₁ k₂, m, evs, evs', hb => by
    simp only [Body.sideB, Bool.and_eq_true] at hb
    rw [Body.runL_lower_get, Body.runL_lower_get, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    cases r with
    | none => exact Body.runL_sideB_events ρ ρ' ι k₂ _ evs evs' hb.2
    | some bs => exact Body.runL_sideB_events ρ ρ' ι k₁ _ evs evs' hb.1
  | .yield, _, _, _, hb | .abort _, _, _, _, hb | .find .., _, _, _, hb
  | .event .., _, _, _, hb | .call .., _, _, _, hb | .hybrid .., _, _, _, hb => by
    simp [Body.sideB] at hb

/-- **A side body writes its cells and tables only.** Every outcome of the run of a side body
has the cells it does not mention and the tables it does not mention as before. -/
theorem Body.runL_sideB_cells (ρ : ParamVal) (ι : IdxEnv) :
    ∀ (b : Body S (ImpSig.empty S)) (s : HSt S), b.sideB = true →
      ∀ z ∈ (runL ρ (b.lower ρ ι) s).support,
        (∀ c ∉ b.cellIds, z.1.2.1.cell c = s.1.cell c) ∧
          ∀ t ∉ b.tblNames, z.1.2.1.tbl t = s.1.tbl t
  | .ret ms n, s, _, z, hz => by
    rw [Body.runL_lower_ret, PMF.support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | .sample x t k, s, hb, z, hz => by
    simp only [Body.sideB] at hb
    rw [Body.runL_lower_sample, PMF.mem_support_bind_iff] at hz
    obtain ⟨v, -, hz⟩ := hz
    obtain ⟨h1, h2⟩ := Body.runL_sideB_cells ρ ι k _ hb z hz
    exact ⟨fun c hc => (h1 c (by simpa [Body.cellIds] using hc)).trans (by simp [Mem.write_cell]),
      fun t ht => (h2 t (by simpa [Body.tblNames] using ht)).trans (by simp [Mem.write_tbl])⟩
  | .assign x M k, s, hb, z, hz => by
    simp only [Body.sideB] at hb
    rw [Body.runL_lower_assign] at hz
    obtain ⟨h1, h2⟩ := Body.runL_sideB_cells ρ ι k _ hb z hz
    exact ⟨fun c hc => (h1 c (by simp_all [Body.cellIds])).trans (by simp [Mem.write_cell]),
      fun t ht => (h2 t (by simpa [Body.tblNames] using ht)).trans (by simp [Mem.write_tbl])⟩
  | .letPat p M k₁ k₂, s, hb, z, hz => by
    simp only [Body.sideB, Bool.and_eq_true] at hb
    rw [Body.runL_lower_letPat] at hz
    cases hm : Pat.matchIn (s.1.env ι) p (M.eval (s.1.env ι)) with
    | none =>
      rw [hm] at hz
      obtain ⟨h1, h2⟩ := Body.runL_sideB_cells ρ ι k₂ _ hb.2 z hz
      exact ⟨fun c hc => h1 c (by simp_all [Body.cellIds]),
        fun t ht => h2 t (by simp_all [Body.tblNames])⟩
    | some bs =>
      rw [hm] at hz
      obtain ⟨h1, h2⟩ := Body.runL_sideB_cells ρ ι k₁ _ hb.1 z hz
      exact ⟨fun c hc => (h1 c (by simp_all [Body.cellIds])).trans (by simp [Mem.write_cell]),
        fun t ht => (h2 t (by simp_all [Body.tblNames])).trans (by simp [Mem.write_tbl])⟩
  | .setCell d M k, s, hb, z, hz => by
    simp only [Body.sideB] at hb
    rw [Body.runL_lower_setCell] at hz
    obtain ⟨h1, h2⟩ := Body.runL_sideB_cells ρ ι k _ hb z hz
    refine ⟨fun c hc => ?_, fun t ht => h2 t (by simpa [Body.tblNames] using ht)⟩
    simp only [Body.cellIds, List.mem_cons, List.mem_append, not_or] at hc
    rw [h1 c hc.2]
    simp [Function.update_of_ne hc.1.1]
  | .ite c k₁ k₂, s, hb, z, hz => by
    simp only [Body.sideB, Bool.and_eq_true] at hb
    rw [Body.runL_lower_ite] at hz
    split_ifs at hz
    · obtain ⟨h1, h2⟩ := Body.runL_sideB_cells ρ ι k₁ _ hb.1 z hz
      exact ⟨fun d hd => h1 d (by simp_all [Body.cellIds]),
        fun t ht => h2 t (by simp_all [Body.tblNames])⟩
    · obtain ⟨h1, h2⟩ := Body.runL_sideB_cells ρ ι k₂ _ hb.2 z hz
      exact ⟨fun d hd => h1 d (by simp_all [Body.cellIds]),
        fun t ht => h2 t (by simp_all [Body.tblNames])⟩
  | .insert u ms k, s, hb, z, hz => by
    simp only [Body.sideB] at hb
    rw [Body.runL_lower_insert] at hz
    obtain ⟨h1, h2⟩ := Body.runL_sideB_cells ρ ι k _ hb z hz
    refine ⟨fun c hc => h1 c (by simp_all [Body.cellIds]), fun t ht => ?_⟩
    simp only [Body.tblNames, List.mem_cons, not_or] at ht
    rw [h2 t ht.2]
    simp [Function.update_of_ne ht.1]
  | .get u ps c k₁ k₂, s, hb, z, hz => by
    simp only [Body.sideB, Bool.and_eq_true] at hb
    rw [Body.runL_lower_get, PMF.mem_support_bind_iff] at hz
    obtain ⟨r, -, hz⟩ := hz
    cases r with
    | none =>
      obtain ⟨h1, h2⟩ := Body.runL_sideB_cells ρ ι k₂ _ hb.2 z hz
      exact ⟨fun d hd => h1 d (by simp_all [Body.cellIds]),
        fun t ht => h2 t (by simp_all [Body.tblNames])⟩
    | some bs =>
      obtain ⟨h1, h2⟩ := Body.runL_sideB_cells ρ ι k₁ _ hb.1 z hz
      exact ⟨fun d hd => (h1 d (by simp_all [Body.cellIds])).trans (by simp [Mem.write_cell]),
        fun t ht => (h2 t (by simp_all [Body.tblNames])).trans (by simp [Mem.write_tbl])⟩
  | .yield, _, hb, _, _ | .abort _, _, hb, _, _ | .find .., _, hb, _, _
  | .event .., _, hb, _, _ | .call .., _, hb, _, _ | .hybrid .., _, hb, _, _ => by
    simp [Body.sideB] at hb

end SideRun

/-! ## The body of a side at a call site -/

section HostSyntax

variable {Imp : ImpSig S}

/-- Substitution and renaming keep the side fragment. -/
theorem Body.sideB_subst_renB (σ : Var → List (Exp S) → Exp S) (τ : RepIdx → Exp S)
    (r : Var → Var) : ∀ b : Body S Imp, b.sideB = true → ((b.subst σ τ).renB r).sideB = true
  | .ret .., _ => rfl
  | .sample _ _ k, hb | .assign _ _ k, hb | .setCell _ _ k, hb | .insert _ _ k, hb => by
    simp only [Body.sideB] at hb
    simp only [Body.subst, Body.renB, Body.sideB]
    exact Body.sideB_subst_renB σ τ r k hb
  | .letPat _ _ k₁ k₂, hb | .ite _ k₁ k₂, hb | .get _ _ _ k₁ k₂, hb => by
    simp only [Body.sideB, Bool.and_eq_true] at hb
    simp only [Body.subst, Body.renB, Body.sideB, Bool.and_eq_true]
    exact ⟨Body.sideB_subst_renB σ τ r k₁ hb.1, Body.sideB_subst_renB σ τ r k₂ hb.2⟩
  | .yield, hb | .abort _, hb | .find .., hb | .event .., hb | .call .., hb | .hybrid .., hb => by
    simp [Body.sideB] at hb

variable (V ks : List Var) (σ : Var → List (Exp S) → Exp S) (τ : RepIdx → Exp S) (x : Var)

/-- The substitution `σ`, `τ` introduces the variable `x` at no read of a variable of `V`, at no
read of a key of `ks` at the empty index list, and at no replication index, and `x` is not a
key. -/
def SubstAvoids : Prop :=
  (∀ y ∈ V, ∀ ix, (σ y ix).occurs x = false) ∧ (∀ y ∈ ks, (σ y []).occurs x = false) ∧
    x ∉ ks ∧ ∀ i, (τ i).occurs x = false

mutual

/-- A variable occurs in a substituted term reading the variables `V` and the keys `ks` at the
empty index list only through the substitution. -/
theorem Exp.occurs_subst_readsIn (hσ : SubstAvoids V ks σ τ x) : ∀ e : Exp S,
    e.readsIn V ks = true → (e.subst σ τ).occurs x = false
  | .var y ix, h => by
    simp only [Exp.readsIn, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem,
      List.isEmpty_iff] at h
    rw [Exp.subst]
    rcases h.1 with hy | ⟨hy, rfl⟩
    · exact hσ.1 y hy _
    · exact hσ.2.1 y hy
  | .idx i, _ => hσ.2.2.2 i
  | .cell _, _ => rfl
  | .isDef y ix, h => by
    simp only [Exp.readsIn, Bool.and_eq_true, List.contains_iff_mem, List.isEmpty_iff] at h
    obtain ⟨hy, rfl⟩ := h
    have hyx : y ≠ x := fun e => hσ.2.2.1 (e ▸ hy)
    simp [Exp.subst, Exp.substList, Exp.occurs, Exp.occursList, hyx]
  | .app _ args, h => by
    rw [Exp.readsIn] at h
    rw [Exp.subst, Exp.occurs]
    exact Exp.occursList_subst_readsIn hσ args h

/-- `Exp.occurs_subst_readsIn` on lists of terms. -/
theorem Exp.occursList_subst_readsIn (hσ : SubstAvoids V ks σ τ x) : ∀ ms : List (Exp S),
    Exp.readsInList V ks ms = true → Exp.occursList x (Exp.substList σ τ ms) = false
  | [], _ => rfl
  | m :: ms, h => by
    simp only [Exp.readsInList, Bool.and_eq_true] at h
    rw [Exp.substList, Exp.occursList, Exp.occurs_subst_readsIn hσ m h.1,
      Exp.occursList_subst_readsIn hσ ms h.2, Bool.or_false]

end

mutual

/-- A variable occurs in a substituted and renamed pattern only through the substitution or the
renaming of its bound variables. -/
theorem Pat.occurs_subst_renB (hσ : SubstAvoids V ks σ τ x) (r : Var → Var) : ∀ p : Pat S,
    p.readsIn V ks = true → (∀ y ∈ p.vars, r y ≠ x) → ((p.subst σ τ).renB r).occurs x = false
  | .var y _, _, hr => by
    simpa [Pat.subst, Pat.renB, Pat.occurs, Pat.vars] using hr y (by simp [Pat.vars])
  | .eq m, h, _ => by
    simp only [Pat.readsIn] at h
    simp only [Pat.subst, Pat.renB, Pat.occurs]
    exact Exp.occurs_subst_readsIn V ks σ τ x hσ m h
  | .app f ps, h, hr => by
    simp only [Pat.readsIn] at h
    simp only [Pat.vars] at hr
    have hl := Pat.occursList_subst_renB hσ r ps h hr
    rw [Pat.subst_app, Pat.renB]
    simp only [Pat.occurs_app, List.any_eq_false, List.mem_attach, true_implies, Subtype.forall]
    intro p hp
    simp [hl p hp]

/-- `Pat.occurs_subst_renB` on lists of patterns. -/
theorem Pat.occursList_subst_renB (hσ : SubstAvoids V ks σ τ x) (r : Var → Var) :
    ∀ ps : List (Pat S), Pat.readsInList V ks ps = true → (∀ y ∈ Pat.varsList ps, r y ≠ x) →
      ∀ p ∈ Pat.renBList r (ps.map (Pat.subst σ τ)), p.occurs x = false
  | [], _, _, p, hp => by simp [Pat.renBList] at hp
  | q :: ps, h, hr, p, hp => by
    simp only [Pat.readsInList, Bool.and_eq_true] at h
    simp only [Pat.varsList, List.mem_append] at hr
    simp only [List.map_cons, Pat.renBList, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact Pat.occurs_subst_renB hσ r q h.1 fun y hy => hr y (Or.inl hy)
    · exact Pat.occursList_subst_renB hσ r ps h.2 (fun y hy => hr y (Or.inr hy)) p hp

end

/-- **A variable occurs in a substituted and renamed side body** only through the substitution or
the renaming of the variables the body defines. -/
theorem Body.occurs_subst_renB (hσ : SubstAvoids V ks σ τ x) (r : Var → Var) :
    ∀ b : Body S Imp, b.sideB = true →
    b.readsIn V ks = true → (∀ y ∈ b.defs, r y ≠ x) → ((b.subst σ τ).renB r).occurs x = false
  | .ret ms _, _, h, _ => by
    simp only [Body.readsIn] at h
    simp only [Body.subst, Body.renB, Body.occurs]
    exact Exp.occursList_subst_readsIn V ks σ τ x hσ ms h
  | .sample y _ k, hb, h, hd => by
    simp only [Body.sideB] at hb
    simp only [Body.readsIn] at h
    simp only [Body.defs, List.mem_cons, forall_eq_or_imp] at hd
    simp only [Body.subst, Body.renB, Body.occurs, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨hd.1, Body.occurs_subst_renB hσ r k hb h hd.2⟩
  | .assign y m k, hb, h, hd => by
    simp only [Body.sideB] at hb
    simp only [Body.readsIn, Bool.and_eq_true] at h
    simp only [Body.defs, List.mem_cons, forall_eq_or_imp] at hd
    simp only [Body.subst, Body.renB, Body.occurs, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨hd.1, Exp.occurs_subst_readsIn V ks σ τ x hσ m h.1⟩,
      Body.occurs_subst_renB hσ r k hb h.2 hd.2⟩
  | .letPat p m k₁ k₂, hb, h, hd => by
    simp only [Body.sideB, Bool.and_eq_true] at hb
    simp only [Body.readsIn, Bool.and_eq_true] at h
    simp only [Body.defs, List.mem_append, or_imp, forall_and] at hd
    simp only [Body.subst, Body.renB, Body.occurs, Bool.or_eq_false_iff]
    exact ⟨⟨⟨Pat.occurs_subst_renB V ks σ τ x hσ r p h.1.1.1 hd.1.1,
      Exp.occurs_subst_readsIn V ks σ τ x hσ m h.1.1.2⟩,
      Body.occurs_subst_renB hσ r k₁ hb.1 h.1.2 hd.1.2⟩,
      Body.occurs_subst_renB hσ r k₂ hb.2 h.2 hd.2⟩
  | .setCell _ m k, hb, h, hd => by
    simp only [Body.sideB] at hb
    simp only [Body.readsIn, Bool.and_eq_true] at h
    simp only [Body.defs] at hd
    simp only [Body.subst, Body.renB, Body.occurs, Bool.or_eq_false_iff]
    exact ⟨Exp.occurs_subst_readsIn V ks σ τ x hσ m h.1,
      Body.occurs_subst_renB hσ r k hb h.2 hd⟩
  | .ite c k₁ k₂, hb, h, hd => by
    simp only [Body.sideB, Bool.and_eq_true] at hb
    simp only [Body.readsIn, Bool.and_eq_true] at h
    simp only [Body.defs, List.mem_append, or_imp, forall_and] at hd
    simp only [Body.subst, Body.renB, Body.occurs, Bool.or_eq_false_iff]
    exact ⟨⟨Exp.occurs_subst_readsIn V ks σ τ x hσ c h.1.1,
      Body.occurs_subst_renB hσ r k₁ hb.1 h.1.2 hd.1⟩, Body.occurs_subst_renB hσ r k₂ hb.2 h.2 hd.2⟩
  | .insert _ ms k, hb, h, hd => by
    simp only [Body.sideB] at hb
    simp only [Body.readsIn, Bool.and_eq_true] at h
    simp only [Body.defs] at hd
    simp only [Body.subst, Body.renB, Body.occurs, Bool.or_eq_false_iff]
    exact ⟨Exp.occursList_subst_readsIn V ks σ τ x hσ ms h.1,
      Body.occurs_subst_renB hσ r k hb h.2 hd⟩
  | .get _ ps c k₁ k₂, hb, h, hd => by
    simp only [Body.sideB, Bool.and_eq_true] at hb
    simp only [Body.readsIn, Bool.and_eq_true] at h
    simp only [Body.defs, List.mem_append, or_imp, forall_and] at hd
    have hps := Pat.occursList_subst_renB V ks σ τ x hσ r ps h.1.1.1 hd.1.1
    simp only [Body.subst, Body.renB, Body.occurs, Bool.or_eq_false_iff, List.any_eq_false]
    exact ⟨⟨⟨fun p hp => by simp [hps p hp],
      Exp.occurs_subst_readsIn V ks σ τ x hσ c h.1.1.2⟩,
      Body.occurs_subst_renB hσ r k₁ hb.1 h.1.2 hd.1.2⟩,
      Body.occurs_subst_renB hσ r k₂ hb.2 h.2 hd.2⟩
  | .yield, hb, _, _ | .abort _, hb, _, _ | .find .., hb, _, _ | .event .., hb, _, _
  | .call .., hb, _, _ | .hybrid .., hb, _, _ => by simp [Body.sideB] at hb

end HostSyntax

/-! ## The call of a side at a call site -/

section CallSite

variable {Op : Type} [DecidableEq Op] {q : Op → ℕ}

/-- **The keys of a side package in a memory**: the memory holds the keys `k` of `L` at the empty
index list. -/
def KeysAtS {J : CvIface} (L : Game S J) (k : TKey S L.init) (M : Mem S) : Prop :=
  ∀ y ∈ L.init.map Prod.fst, M.arr y [] = (L.keyMem k).arr y []

/-- The declaration `OSet.declOf?` finds in an oracle set passing the side conditions is the one
`OSet.sideDecl?` finds. -/
theorem OSet.declOf?_sideOk {Imp : ImpSig S} {nq : Op → ParamId} {Cs ks : List ℕ} (o : Op) :
    ∀ Q : OSet S Imp (slotIface S Op q), Q.sideOk nq Cs ks = true →
      Q.declOf? o = (Q.sideDecl? o).map fun d => (d.2.2.1, d.2.2.2)
  | .nil, _ => rfl
  | .par Q₁ Q₂, h => by
    simp only [OSet.sideOk, Bool.and_eq_true] at h
    simp only [OSet.declOf?, OSet.sideDecl?, OSet.declOf?_sideOk o Q₁ h.1,
      OSet.declOf?_sideOk o Q₂ h.2]
    cases Q₁.sideDecl? o <;> rfl
  | .repl i n Q, h => by
    cases Q <;> simp only [OSet.sideOk, reduceCtorEq] at h
    rename_i o' xs b g
    simp only [OSet.declOf?, OSet.sideDecl?]
    split_ifs <;> rfl
  | .decl .., h => by simp [OSet.sideOk] at h

/-- The tables of the body of the declaration `OSet.sideDecl?` finds are tables of the oracle
set. -/
theorem OSet.tblNames_sideDecl {Imp : ImpSig S} {J : CvIface} {o : J.Orc} {i : RepIdx}
    {n : ParamId} {xs : List (Var × S.Ty)} {b : Body S Imp} :
    ∀ Q : OSet S Imp J, Q.sideDecl? o = some (i, n, xs, b) → ∀ t ∈ b.tblNames, t ∈ Q.tblNames
  | .nil, hd => by simp [OSet.sideDecl?] at hd
  | .par Q₁ Q₂, hd => by
    simp only [OSet.sideDecl?] at hd
    cases h₁ : Q₁.sideDecl? o with
    | some v =>
      rw [h₁, Option.some_or] at hd
      cases hd
      exact fun t ht => List.mem_append_left _ (OSet.tblNames_sideDecl Q₁ h₁ t ht)
    | none =>
      rw [h₁, Option.none_or] at hd
      exact fun t ht => List.mem_append_right _ (OSet.tblNames_sideDecl Q₂ hd t ht)
  | .repl i' n' Q, hd => by
    cases Q <;> simp only [OSet.sideDecl?, reduceCtorEq] at hd
    split_ifs at hd
    cases hd
    simp [OSet.tblNames]
  | .decl .., hd => by simp [OSet.sideDecl?] at hd

/-- A variable outside `as` has no entry in `as` zipped with a list. -/
theorem lookup_zip_eq_none {α : Type} {x : Var} {as : List Var} {ms : List α} (h : x ∉ as) :
    (as.zip ms).lookup x = none := by
  rw [List.lookup_eq_none_iff]
  intro p hp
  simp only [bne_iff_ne, ne_eq]
  rintro rfl
  exact h (List.of_mem_zip hp).1

/-- The substitution of a call site at a variable that is not an argument. -/
theorem plugSubst_of_not_mem {xs as : List Var} {ms : List (Exp S)} {ts : List Var}
    {cur : List RepIdx} {y : Var} (hy : y ∉ as) (ix : List (Exp S)) :
    plugSubst xs as ms ts cur y ix =
      if ts.contains y then .var (plugTag xs y) (cur.map .idx) else .var y ix := by
  simp [plugSubst, lookup_zip_eq_none (ms := ms) hy]

/-- The tag of a call site is injective in the temporary. -/
theorem plugTag_inj {xs : List Var} {x y : Var} (h : plugTag xs x = plugTag xs y) : x = y :=
  (Nat.pair_eq_pair.1 h).1

/-- No variable occurs in a list of index terms. -/
theorem Exp.occursList_idx (x : Var) (cur : List RepIdx) :
    Exp.occursList x (cur.map (Exp.idx : RepIdx → Exp S)) = false := by
  induction cur with
  | nil => rfl
  | cons i cur ih => simp [Exp.occursList, Exp.occurs, ih]

/-- The index terms of the replication indices `cur` read the index values `cur.map ι.get`. -/
theorem Exp.evalList_idx_valIdx (e : ExpEnv S) (cur : List RepIdx) :
    (Exp.evalList e (cur.map (Exp.idx : RepIdx → Exp S))).map S.valIdx = cur.map e.idx := by
  induction cur with
  | nil => rfl
  | cons i cur ih => simp [Exp.evalList, Exp.eval, ih]

/-- **The relocation of a call site.** The body of the declaration of the called operation, at
the call index `0` of the side game, relocated to the call site: the arguments substituted by the
argument terms, the temporaries tagged and read at the indices of the context. -/
def plugReloc {J : CvIface} (L : Game S J) (xs as : List Var) (ms : List (Exp S))
    (cur : List RepIdx) (b : Body S (ImpSig.empty S)) (i : RepIdx) (ι : IdxEnv) : Reloc S where
  σ := plugSubst xs as ms b.defs cur
  r := plugRen xs b.defs
  as := as
  T := b.defs
  V := as ++ b.defs
  ks := L.init.map Prod.fst
  X := L.oracles.temps
  Y := b.defs.map (plugTag xs)
  cs c := (L.cells.map Prod.fst).contains c
  ts t := L.tblNames.contains t
  i := i
  ι₁ := [(i, 0)]
  ι₂ := ι

/-- A cell read by a term of a list is read by the list. -/
theorem Exp.mem_cellIdsList {m : Exp S} {ms : List (Exp S)} (hm : m ∈ ms) {c : CellId}
    (hc : c ∈ m.cellIds) : c ∈ Exp.cellIdsList ms := by
  induction ms with
  | nil => simp at hm
  | cons m' ms ih =>
    rcases List.mem_cons.1 hm with rfl | hm
    · simp [Exp.cellIdsList, hc]
    · simp [Exp.cellIdsList, ih hm]

/-- A variable occurring in a term of a list occurs in the list. -/
theorem Exp.occursList_of_mem {m : Exp S} {ms : List (Exp S)} (hm : m ∈ ms) {x : Var}
    (hx : m.occurs x = true) : Exp.occursList x ms = true := by
  rw [Exp.occursList_eq_any, List.any_eq_true]
  exact ⟨m, hm, hx⟩

/-- The facts of a call site that can take a side package. -/
theorem Pkg.sideCallOk_decl {Imp : ImpSig S} {q' : Imp.Op → ℕ}
    {L : Game S (slotIface S Imp.Op q')} {xs : List Var} {o : Imp.Op} {ms : List (Exp S)}
    {occ : Var → Bool} {d : List (Var × S.Ty) × Body S (ImpSig.empty S)}
    (hdo : L.oracles.declOf? o = some d) (h : L.sideCallOk xs o ms occ = true) :
    (∀ x ∈ xs, Exp.occursList x ms = false) ∧ d.1.length ≤ ms.length ∧
      (d.1.map Prod.fst).Nodup ∧ (∀ a ∈ d.1.map Prod.fst, a ∉ d.2.defs) ∧
      ∀ t ∈ d.2.defs, occ (plugTag xs t) = false ∧ plugTag xs t ∉ L.init.map Prod.fst := by
  simp only [Pkg.sideCallOk, hdo, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, fun a ha => by simpa using h4 a ha, fun t ht => ?_⟩
  have := h5 t ht
  grind

/-- **The relocation of a call site satisfies the conditions** when the argument terms read no
tagged temporary and no cell of the side. -/
theorem plugReloc_ok {L : Game S (slotIface S Op q)} (hL : L.SideB = true) {o : Op}
    {i : RepIdx} {n : ParamId} {xsL : List (Var × S.Ty)} {b : Body S (ImpSig.empty S)}
    (hd : L.oracles.sideDecl? o = some (i, n, xsL, b)) {xs : List Var} {ms : List (Exp S)}
    {cur : List RepIdx} {ι : IdxEnv} (hcur : cur.map ι.get = ι.vals)
    (hlen : xsL.length ≤ ms.length) (hargs : ∀ a ∈ xsL.map Prod.fst, a ∉ b.defs)
    (hkey : ∀ t ∈ b.defs, plugTag xs t ∉ L.init.map Prod.fst)
    (hmsY : ∀ t ∈ b.defs, Exp.occursList (plugTag xs t) ms = false)
    (hmsc : ∀ c ∈ Exp.cellIdsList ms, (L.cells.map Prod.fst).contains c = false) :
    (plugReloc L xs (xsL.map Prod.fst) ms cur b i ι).Ok := by
  have hT := OSet.temps_sideDecl _ hd
  have hkT : ∀ k ∈ L.init.map Prod.fst, k ∉ L.oracles.temps := fun k hk ht => by
    simp only [Pkg.SideB, Bool.and_eq_true, List.all_eq_true] at hL
    have := hL.1.2 k ht
    simp [hk] at this
  have hka : ∀ k ∈ L.init.map Prod.fst, k ∉ xsL.map Prod.fst := fun k hk ha =>
    hkT k hk (hT k (List.mem_append_left _ ha))
  have hkd : ∀ k ∈ L.init.map Prod.fst, k ∉ b.defs := fun k hk ha =>
    hkT k hk (hT k (List.mem_append_right _ ha))
  have hlen' : (xsL.map Prod.fst).length ≤ ms.length := by simpa using hlen
  refine ⟨?_, fun k hk => ?_, fun t ht hta m => ?_, fun a ha m m' harr hcell => ?_,
    fun x hx y hy h => ?_, fun x hx => ?_, fun k hk hY => ?_, hkd, hargs, hT⟩
  · simp [plugReloc, IdxEnv.get, IdxEnv.vals]
  · simp only [plugReloc]
    rw [plugSubst_of_not_mem (hka k hk)]
    simp [hkd k hk]
  · simp only [plugReloc] at ht hta ⊢
    rw [plugSubst_of_not_mem hta]
    simp only [List.contains_iff_mem, ht, ↓reduceIte, plugRen]
    simp only [Exp.eval, Mem.env, Exp.evalList_idx_valIdx, hcur]
  · simp only [plugReloc] at ha harr hcell ⊢
    obtain ⟨m₀, hlk⟩ := Option.isSome_iff_exists.1 (lookup_zip_isSome (ms := ms) ha hlen')
    have hm₀ := mem_of_lookup_zip hlk
    simp only [plugSubst, hlk]
    refine Exp.eval_congr_mem ι m₀ (fun x hx => harr x fun hY => ?_) fun c hc =>
      hcell c (hmsc c (Exp.mem_cellIdsList hm₀ hc))
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hY
    have := hmsY t ht
    rw [Exp.occursList_of_mem hm₀ hx] at this
    cases this
  · simp only [plugReloc] at hx hy h ⊢
    simp only [plugRen, List.contains_iff_mem, hx, hy, ↓reduceIte] at h
    exact plugTag_inj h
  · simp only [plugReloc] at hx ⊢
    simp only [plugRen, List.contains_iff_mem, hx, ↓reduceIte]
    exact List.mem_map_of_mem hx
  · simp only [plugReloc] at hk hY
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hY
    exact hkey t ht hk

/-- **The memories of a call site are related by its relocation**: the plugged memory `M` at the
start of the call, and the memory of the side game at the call, with the argument values written
at the call index `0`. -/
theorem plugReloc_rel {L : Game S (slotIface S Op q)} {J : PlugProj S}
    (hJcs : ∀ c, J.cs c = (L.cells.map Prod.fst).contains c)
    (hJts : ∀ t, J.ts t = L.tblNames.contains t)
    {xs : List Var} {xsL : List (Var × S.Ty)} {ms : List (Exp S)} {cur : List RepIdx}
    {b : Body S (ImpSig.empty S)} {i : RepIdx} {ι : IdxEnv}
    (hlen : xsL.length ≤ ms.length) (hnd : (xsL.map Prod.fst).Nodup)
    (hmsE : ∀ x ∈ J.E, Exp.occursList x ms = false)
    (hmsc : ∀ c ∈ Exp.cellIdsList ms, J.cs c = false)
    {k : TKey S L.init} {M : Mem S} (hk : KeysAtS L k M) :
    RelocRel (plugReloc L xs (xsL.map Prod.fst) ms cur b i ι) M (xsL.map Prod.fst)
      ((L.sideMem k (J.side M)).write [0]
        ((xsL.map Prod.fst).zip (Exp.evalList ((J.mem M).env ι) ms))) M := by
  have hlen' : (xsL.map Prod.fst).length ≤ ms.length := by simpa using hlen
  refine ⟨?_, fun a ha => ?_, fun t ht hta => absurd ht hta, fun y hy => ?_,
    fun t ht hta => absurd ht hta⟩
  · refine Mem.ext_fields rfl (funext fun c => ?_) (funext fun t => ?_)
    · simp only [Mem.erase, relocMem, plugReloc, Mem.write_cell, Pkg.sideMem, PlugProj.side,
        hJcs]
      split_ifs <;> rfl
    · simp only [Mem.erase, relocMem, plugReloc, Mem.write_tbl, Pkg.sideMem, PlugProj.side,
        hJts]
      split_ifs <;> rfl
  · simp only [plugReloc] at ha ⊢
    obtain ⟨m₀, hlk⟩ := Option.isSome_iff_exists.1 (lookup_zip_isSome (ms := ms) ha hlen')
    have hm₀ := mem_of_lookup_zip hlk
    simp only [plugSubst, hlk, IdxEnv.vals, List.map_cons, List.map_nil]
    rw [Exp.evalList_eq_map, Mem.write_zip_arr _ _ a _ ms _ hnd, hlk, Option.getD_some]
    refine Exp.eval_congr_mem ι m₀ (fun x hx => ?_) fun c hc => ?_
    · have hxE : x ∉ J.E := fun hE => by
        have := hmsE x hE
        rw [Exp.occursList_of_mem hm₀ hx] at this
        cases this
      simp [PlugProj.mem, Mem.erase, hxE]
    · simp [PlugProj.mem, hmsc c (Exp.mem_cellIdsList hm₀ hc)]
  · simp only [plugReloc] at hy ⊢
    rw [Mem.write_arr_of_ne y [0] [] (by simp)]
    exact hk y hy

/-- The projection to the context of the memory a relocated run is compared at is the projection
of the memory at the start. -/
theorem PlugProj.mem_relocMem {J : PlugProj S} {Y : List Var} (hY : ∀ y ∈ Y, y ∈ J.E)
    {cs : CellId → Bool} {ts : S.TblName → Bool} (hcs : ∀ c, J.cs c = cs c)
    (hts : ∀ t, J.ts t = ts t) (M m : Mem S) : J.mem (relocMem M Y cs ts m) = J.mem M := by
  refine Mem.ext_fields (funext fun x => ?_) (funext fun c => ?_) (funext fun t => ?_)
  · change ((relocMem M Y cs ts m).erase J.E).arr x = (M.erase J.E).arr x
    by_cases hx : x ∈ J.E
    · simp [Mem.erase, hx]
    · have hy : x ∉ Y := fun h => hx (hY x h)
      simp [Mem.erase, relocMem, hx, hy]
  · simp only [PlugProj.mem, relocMem, hcs]
    split_ifs <;> rfl
  · simp only [PlugProj.mem, relocMem, hts]
    split_ifs <;> rfl

/-- The state of the side in the memory a relocated run is compared at: the cells and the tables of
the final side memory, when these are the initial values of the side outside the cells and tables
of the side. -/
theorem PlugProj.side_relocMem {J : PlugProj S} {Y : List Var} {cs : CellId → Bool}
    {ts : S.TblName → Bool} (hcs : ∀ c, J.cs c = cs c) (hts : ∀ t, J.ts t = ts t) (M m : Mem S)
    (hc : ∀ c, cs c = false → m.cell c = J.l0 c) (ht : ∀ t, ts t = false → m.tbl t = []) :
    J.side (relocMem M Y cs ts m) = (m.cell, m.tbl) := by
  refine Prod.ext (funext fun c => ?_) (funext fun t => ?_)
  · simp only [PlugProj.side, relocMem, hcs]
    cases h : cs c
    · simp [hc c h]
    · simp
  · simp only [PlugProj.side, relocMem, hts]
    cases h : ts t
    · simp [ht t h]
    · simp

/-- **Simulation at a call site.** The body of the declaration of the called operation at the
call site, with its returns assigned to the variables of the call and followed by `KL`, runs as
the call answered by the side game, followed by `KR`, from a memory holding the keys. -/
theorem simAtS_callAt (ρ ρL : ParamVal) (dflt : List (Val S)) {argTy resTy : Op → List S.Ty}
    {L : Game S (slotIface S Op q)} {nq : Op → ParamId} (hL : L.SideB = true)
    (hside : L.sideOk nq = true) {J : PlugProj S}
    (hJcs : ∀ c, J.cs c = (L.cells.map Prod.fst).contains c)
    (hJts : ∀ t, J.ts t = L.tblNames.contains t) (hJk : ∀ y ∈ L.init.map Prod.fst, y ∈ J.E)
    (k : TKey S L.init) {ι : IdxEnv} {cur : List RepIdx} (hcur : cur.map ι.get = ι.vals)
    {xs : List Var} {o : Op} {ms : List (Exp S)} {occ : Var → Bool}
    (hcall : L.sideCallOk (Imp := slotImp S Op argTy resTy) xs o ms occ = true)
    (hxs : ∀ x ∈ xs, x ∉ J.E) (hmsE : ∀ x ∈ J.E, Exp.occursList x ms = false)
    (hmsc : ∀ c ∈ Exp.cellIdsList ms, J.cs c = false)
    {i : RepIdx} {n : ParamId} {xsL : List (Var × S.Ty)} {b : Body S (ImpSig.empty S)}
    (hd : L.oracles.sideDecl? o = some (i, n, xsL, b))
    (htag : ∀ t ∈ b.defs, plugTag xs t ∈ J.E)
    {KL : Body S (ImpSig.empty S)} {KR : Body S (slotImp S Op argTy resTy)}
    (h : ∀ M', KeysAtS L k M' →
      SimAtS (Imp := slotImp S Op argTy resTy) ρ J ((L.sideKeyed ρL dflt).oracle k) M'
        (KL.lower ρ ι) (KR.lower ρ ι))
    {M : Mem S} (hk : KeysAtS L k M) :
    SimAtS (Imp := slotImp S Op argTy resTy) ρ J ((L.sideKeyed ρL dflt).oracle k) M
      ((b.callAt (xsL.map Prod.fst) xs ms cur KL).lower ρ ι)
      ((Body.call xs o ms KR).lower ρ ι) := by
  intro evs
  have hsideO : L.oracles.sideOk nq (L.cells.map Prod.fst) (L.init.map Prod.fst) = true := by
    have h' := hside
    simp only [Pkg.sideOk, Bool.and_eq_true] at h'
    exact h'.1
  have hdo : L.oracles.declOf? o = some (xsL, b) := by
    rw [OSet.declOf?_sideOk o L.oracles hsideO, hd]
    rfl
  obtain ⟨hxms, hlen, hnd, hargs, htg⟩ := Pkg.sideCallOk_decl hdo hcall
  have hL' := hL
  simp only [Pkg.SideB, Bool.and_eq_true] at hL'
  have hb : b.sideB = true := OSet.sideB_sideDecl _ hL'.1.1.1.2 hd
  have hlocO : L.oracles.locB L.oracles.temps [] = true := by
    have h' := hL'.1.1.2
    simp only [Pkg.locB, Bool.and_eq_true] at h'
    exact h'.1
  obtain ⟨-, hi, hr, hcl⟩ := Pkg.sideOk_decl hside hd
  simp only [Body.cellsIn, List.all_eq_true] at hcl
  have htb : ∀ t ∈ b.tblNames, L.tblNames.contains t = true := fun t ht => by
    simp [Pkg.tblNames, OSet.tblNames_sideDecl _ hd t ht]
  have hR := plugReloc_ok (cur := cur) (ι := ι) hL hd hcur hlen (by simpa using hargs)
    (fun t ht => (htg t ht).2) (fun t ht => hmsE _ (htag t ht))
    (fun c hc => (hJcs c).symm.trans (hmsc c hc))
  set R := plugReloc L xs (xsL.map Prod.fst) ms cur b i ι with hRdef
  set vs := Exp.evalList ((J.mem M).env ι) ms with hvs
  set m₁ := (L.sideMem k (J.side M)).write [0] ((xsL.map Prod.fst).zip vs) with hm₁
  have hrel : RelocRel R M (xsL.map Prod.fst) m₁ M :=
    plugReloc_rel hJcs hJts hlen hnd hmsE hmsc hk
  have hsim := Body.sim_reloc ρ hR b (xsL.map Prod.fst) (xsL.map Prod.fst) m₁ M evs hb
    (OSet.locB_sideDecl _ [] hlocO hd) hi hr (fun c hc => hcl c hc) (fun t ht => htb t ht)
    (fun x hx => hx) (fun _ h' => h') hrel
  unfold Sim at hsim
  have hYE : ∀ y ∈ R.Y, y ∈ J.E := fun y hy => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
    exact htag t ht
  -- the host body
  set H := (b.subst R.σ .idx).renB R.r with hH
  have hHB : H.sideB = true := Body.sideB_subst_renB _ _ _ b hb
  have hHocc : ∀ x ∈ xs, H.occurs x = false := fun x hx => by
    have hxE := hxs x hx
    refine Body.occurs_subst_renB R.V R.ks R.σ .idx x ⟨fun y hy ix => ?_, fun y hy => ?_,
      fun hx' => hxE (hJk x hx'), fun _ => rfl⟩ R.r b hb hr fun y hy => ?_
    · by_cases hya : y ∈ xsL.map Prod.fst
      · obtain ⟨m₀, hlk⟩ := Option.isSome_iff_exists.1
          (lookup_zip_isSome (ms := ms) hya (by simpa using hlen))
        have hm₀ := mem_of_lookup_zip hlk
        simp only [hRdef, plugReloc, plugSubst, hlk]
        cases hm : m₀.occurs x
        · rfl
        · have := hxms x hx
          rw [Exp.occursList_of_mem hm₀ hm] at this
          cases this
      · have hyd : y ∈ b.defs := by
          simp only [hRdef, plugReloc, List.mem_append] at hy
          exact hy.resolve_left hya
        have hne : plugTag xs y ≠ x := fun e => hxE (e ▸ htag y hyd)
        simp only [hRdef, plugReloc]
        rw [plugSubst_of_not_mem hya]
        simp [hyd, Exp.occurs, Exp.occursList_idx, hne]
    · rw [hR.σk y hy]
      have hne : y ≠ x := fun e => hxE (e ▸ hJk y hy)
      simp [Exp.occurs, Exp.occursList, hne]
    · have hne : plugTag xs y ≠ x := fun e => hxE (e ▸ htag y hy)
      simpa [hRdef, plugReloc, plugRen, hy] using hne
  have hsim' : PMF.map (fun r => (r.1.1, Mem.erase R.Y r.1.2.1, r.1.2.2))
      (runL ρ (H.lower ρ ι) (M, evs)) =
      PMF.map (fun r => (r.1.1, relocMem M R.Y R.cs R.ts r.1.2.1, evs))
        (runL ρL (b.lower ρL [(i, 0)]) (m₁, [])) := by
    refine hsim.trans ?_
    rw [Body.runL_sideB_events ρ ρL R.ι₁ b m₁ evs [] hb, PMF.map_comp]
    rfl
  -- the keys after the host body
  have hkW : ∀ z ∈ (runL ρ (H.lower ρ ι) (M, evs)).support,
      KeysAtS L k (z.1.2.1.write ι.vals (xs.zip (retOf [] z.1.1))) := by
    intro z hz y hy
    have hz' : (z.1.1, z.1.2.1.erase R.Y, z.1.2.2) ∈
        (PMF.map (fun r => (r.1.1, relocMem M R.Y R.cs R.ts r.1.2.1, evs))
          (runL ρL (b.lower ρL [(i, 0)]) (m₁, []))).support := by
      rw [← hsim']
      exact (PMF.mem_support_map_iff _ _ _).2 ⟨z, hz, rfl⟩
    obtain ⟨w, -, hw⟩ := (PMF.mem_support_map_iff _ _ _).1 hz'
    have harr := congrArg (fun p => p.2.1.arr y []) hw
    have hyY : y ∉ R.Y := hR.kY y hy
    simp only [relocMem, Mem.erase, hyY, ite_false] at harr
    have hyx : y ∉ (xs.zip (retOf [] z.1.1)).map Prod.fst := fun hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
      exact hxs _ (List.of_mem_zip hp).1 (hJk _ hy)
    rw [Mem.write_arr_eq_of_not_mem _ _ _ _ hyx, ← harr]
    exact hk y hy
  have hbW : ∀ z : Out S × HSt S, ∀ p ∈ xs.zip (retOf [] z.1), p.1 ∉ J.E :=
    fun z p hp => hxs _ (List.of_mem_zip hp).1
  have hcs : ∀ c, J.cs c = R.cs c := hJcs
  have hts : ∀ t, J.ts t = R.ts t := hJts
  have hR1 : runS (Imp := slotImp S Op argTy resTy) ρ ((L.sideKeyed ρL dflt).oracle k)
      ((Body.call xs o ms KR).lower ρ ι) (J.mem M, evs) (J.side M) =
      (runL ρL (b.lower ρL [(i, 0)]) (m₁, [])).bind fun z =>
        runS (Imp := slotImp S Op argTy resTy) ρ ((L.sideKeyed ρL dflt).oracle k)
          (KR.lower ρ ι) ((J.mem M).write ι.vals (xs.zip (retOf dflt z.1.1)), evs)
          (z.1.2.1.cell, z.1.2.1.tbl) := by
    refine (congrArg (fun p => PMF.bind p fun a =>
      runS (Imp := slotImp S Op argTy resTy) ρ ((L.sideKeyed ρL dflt).oracle k) (KR.lower ρ ι)
        ((J.mem M).write ι.vals (xs.zip a.1), evs) a.2)
      (Pkg.sideKeyed_oracle ρL dflt L k (J.side M) (o, vs) hd)).trans ?_
    exact PMF.bind_map _ _ _
  have hcallAt : b.callAt (xsL.map Prod.fst) xs ms cur KL = H.retAssign xs KL := rfl
  rw [hcallAt, Body.run_retAssign ρ ι xs KL H (M, evs) hHB hHocc, PMF.map_bind, hR1,
    PMF.map_bind]
  refine (pmf_bind_congr_support _ (g := fun z =>
    (runS (Imp := slotImp S Op argTy resTy) ρ ((L.sideKeyed ρL dflt).oracle k) (KR.lower ρ ι)
      ((J.mem (z.1.2.1.erase R.Y)).write ι.vals (xs.zip (retOf [] z.1.1)), z.1.2.2)
      (J.side (z.1.2.1.erase R.Y))).map fun r => (r.1.1, r.1.2, r.2)) fun z hz => ?_).trans ?_
  · rw [h _ (hkW z hz) z.1.2.2, PlugProj.mem_write _ _ _ (hbW z.1), PlugProj.side_write,
      PlugProj.mem_erase _ hYE]
    rfl
  · have e1 := (PMF.bind_map (runL ρ (H.lower ρ ι) (M, evs))
      (fun r => (r.1.1, Mem.erase R.Y r.1.2.1, r.1.2.2))
      (fun p : Out S × Mem S × List (S.EvName × List (Val S)) =>
        (runS (Imp := slotImp S Op argTy resTy) ρ ((L.sideKeyed ρL dflt).oracle k) (KR.lower ρ ι)
          ((J.mem p.2.1).write ι.vals (xs.zip (retOf [] p.1)), p.2.2)
          (J.side p.2.1)).map fun r => (r.1.1, r.1.2, r.2))).symm
    refine e1.trans ?_
    rw [hsim', PMF.bind_map]
    refine pmf_bind_congr_support _ fun z hz => ?_
    obtain ⟨⟨vs', n', hret⟩, -⟩ := Body.runL_sideB_support ρL [(i, 0)] b _ hb z hz
    obtain ⟨hfc, hft⟩ := Body.runL_sideB_cells ρL [(i, 0)] b _ hb z hz
    have hc0 : ∀ c, R.cs c = false → z.1.2.1.cell c = J.l0 c := fun c hc => by
      have hcb : c ∉ b.cellIds := fun hm => by
        have := hcl c hm
        simp only [hRdef, plugReloc] at hc
        rw [hc] at this
        cases this
      rw [hfc c hcb]
      simp only [hm₁, Mem.write_cell, Pkg.sideMem, PlugProj.side, hcs, hc]
      rfl
    have ht0 : ∀ t, R.ts t = false → z.1.2.1.tbl t = [] := fun t ht => by
      have htb' : t ∉ b.tblNames := fun hm => by
        have := htb t hm
        simp only [hRdef, plugReloc] at ht
        rw [ht] at this
        cases this
      rw [hft t htb']
      simp only [hm₁, Mem.write_tbl, Pkg.sideMem, PlugProj.side, hts, ht]
      rfl
    simp only [Function.comp_apply]
    rw [PlugProj.mem_relocMem hYE hcs hts, PlugProj.side_relocMem hcs hts _ _ hc0 ht0, hret]
    rfl

/-- Writes of variables other than the keys keep the keys. -/
theorem KeysAtS.write {J : CvIface} {L : Game S J} {k : TKey S L.init} {M : Mem S}
    (hk : KeysAtS L k M) (ĩ : List ℕ) (bs : List (Var × Val S))
    (hb : ∀ b ∈ bs, b.1 ∉ L.init.map Prod.fst) : KeysAtS L k (M.write ĩ bs) := by
  intro y hy
  rw [Mem.write_arr_eq_of_not_mem ĩ y bs M fun hm => by
    obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hm
    exact hb b hb' hy]
  exact hk y hy

/-- Plugging a side package keeps the branch conditions of a `find`. -/
theorem Branches.query_plugPkg {Imp : ImpSig S} {q' : Imp.Op → ℕ}
    (L : Game S (slotIface S Imp.Op q')) (cur : List RepIdx) :
    ∀ bs : Branches S Imp, (Branches.plugPkg L cur bs).query = bs.query
  | .nil => rfl
  | .cons us defd c k rest => by
    rw [Branches.plugPkg, Branches.query, Branches.query, Branches.query_plugPkg L cur rest]

/-- The cells the branch conditions of a `find` read are cells of its branches. -/
theorem Branches.cellIds_query {Imp : ImpSig S} :
    ∀ bs : Branches S Imp, ∀ br ∈ bs.query, ∀ c ∈ br.cellIds, c ∈ Branches.cellIds bs
  | .nil, br, hbr, _, _ => by simp [Branches.query] at hbr
  | .cons us defd c' k rest, br, hbr, c, hc => by
    rw [Branches.query, List.mem_cons] at hbr
    rcases hbr with rfl | hbr
    · simp only [FindBr.cellIds, List.mem_append, List.mem_flatMap] at hc
      simp only [Branches.cellIds, List.mem_append, List.mem_flatMap]
      grind
    · simp [Branches.cellIds, Branches.cellIds_query rest br hbr c hc]

/-- The declaration of an operation at a call site that can take a side package passing the side
conditions. -/
theorem sideDecl_of_sideCallOk {argTy resTy : Op → List S.Ty} {L : Game S (slotIface S Op q)}
    {nq : Op → ParamId} (hside : L.sideOk nq = true) {xs : List Var} {o : Op}
    {ms : List (Exp S)} {occ : Var → Bool}
    (h : L.sideCallOk (Imp := slotImp S Op argTy resTy) xs o ms occ = true) :
    ∃ i n xsL b, L.oracles.sideDecl? o = some (i, n, xsL, b) ∧
      L.oracles.declOf? o = some (xsL, b) := by
  have hsideO : L.oracles.sideOk nq (L.cells.map Prod.fst) (L.init.map Prod.fst) = true := by
    simp only [Pkg.sideOk, Bool.and_eq_true] at hside
    exact hside.1
  have hdo := OSet.declOf?_sideOk o L.oracles hsideO
  unfold Pkg.sideCallOk at h
  split at h
  · rename_i d hd
    cases hs : L.oracles.sideDecl? o with
    | none =>
      rw [hs] at hdo
      exact absurd (hdo.symm.trans hd) (by simp)
    | some e =>
      obtain ⟨i, n, xsL, b⟩ := e
      rw [hs] at hdo
      exact ⟨i, n, xsL, b, rfl, hdo⟩
  · cases h

end CallSite

/-! ## Simulation of a plugged body -/

section PlugSimS

variable {Op : Type} [DecidableEq Op] {q : Op → ℕ}

mutual

/-- **Simulation of a body with a side package plugged.** From a memory holding the keys of the
side, a body of the context with the side package plugged runs as the body against the side
game, when the body does not mention the erased variables, the cells and the tables of the side,
and the tagged temporaries of its call sites are erased. -/
theorem Body.simAtS_plugPkg (ρ ρL : ParamVal) (dflt : List (Val S))
    {argTy resTy : Op → List S.Ty} {L : Game S (slotIface S Op q)} {nq : Op → ParamId}
    (hL : L.SideB = true) (hside : L.sideOk nq = true) {J : PlugProj S}
    (hJcs : ∀ c, J.cs c = (L.cells.map Prod.fst).contains c)
    (hJts : ∀ t, J.ts t = L.tblNames.contains t) (hJk : ∀ y ∈ L.init.map Prod.fst, y ∈ J.E)
    (k : TKey S L.init) {ι : IdxEnv} {cur : List RepIdx} (hcur : cur.map ι.get = ι.vals)
    (occ : Var → Bool) :
    ∀ b : Body S (slotImp S Op argTy resTy), b.plugPkgOk L occ = true →
      (∀ x ∈ J.E, b.occurs x = false) → (∀ c ∈ b.cellIds, J.cs c = false) →
      (∀ t ∈ b.tblNames, J.ts t = false) →
      (∀ s ∈ b.callSites, ∀ d, L.oracles.declOf? s.2 = some d → ∀ t ∈ d.2.defs,
        plugTag s.1 t ∈ J.E) →
      ∀ M, KeysAtS L k M →
        SimAtS (Imp := slotImp S Op argTy resTy) ρ J ((L.sideKeyed ρL dflt).oracle k) M
          ((b.plugPkg L cur).lower ρ ι) (b.lower ρ ι)
  | .ret ms n, _, ho, hc, _, _, M, _ =>
    simAtS_read (J.evalList_mem M ι ms (fun x hx => by simpa [Body.occurs] using ho x hx)
      (fun c h => hc c (by simpa [Body.cellIds] using h))) (simAtS_pure _ _)
  | .yield, _, _, _, _, _, M, _ => simAtS_pure _ _
  | .abort e, _, _, _, _, _, M, _ => simAtS_event (simAtS_pure _ _)
  | .sample y t K, hok, ho, hc, ht, hs, M, hk => by
    have h' : ∀ x ∈ J.E, y ≠ x ∧ K.occurs x = false := fun x hx => by
      simpa [Body.occurs] using ho x hx
    have hb : ∀ v : S.Car t, ∀ b ∈ [(y, (⟨t, v⟩ : Val S))], b.1 ∉ J.E := fun v b hb hbk => by
      simp only [List.mem_singleton] at hb
      subst hb
      exact (h' _ hbk).1 rfl
    exact simAtS_sample fun v => simAtS_write (hb v)
      (Body.simAtS_plugPkg ρ ρL dflt hL hside hJcs hJts hJk k hcur occ K hok
        (fun x hx => (h' x hx).2) (fun c h => hc c (by simpa [Body.cellIds] using h))
        (fun t' h => ht t' (by simpa [Body.tblNames] using h))
        (fun s h => hs s (by simpa [Body.callSites] using h)) _
        (hk.write _ _ fun b' h'' h''' => hb v b' h'' (hJk _ h''')))
  | .assign y m K, hok, ho, hc, ht, hs, M, hk => by
    have h' : ∀ x ∈ J.E, y ≠ x ∧ m.occurs x = false ∧ K.occurs x = false := fun x hx => by
      simpa [Body.occurs, and_assoc] using ho x hx
    refine simAtS_read (J.evalList_mem M ι [m]
      (fun x hx => by simp [Exp.occursList, (h' x hx).2.1])
      (fun c h => hc c (by simp_all [Exp.cellIdsList, Body.cellIds]))) ?_
    have hb : ∀ b ∈ [(y, (Exp.evalList (M.env ι) [m]).headD S.dfltVal)], b.1 ∉ J.E :=
      fun b hb hbk => by
        simp only [List.mem_singleton] at hb
        subst hb
        exact (h' _ hbk).1 rfl
    exact simAtS_write hb
      (Body.simAtS_plugPkg ρ ρL dflt hL hside hJcs hJts hJk k hcur occ K hok
        (fun x hx => (h' x hx).2.2) (fun c h => hc c (by simp [Body.cellIds, h]))
        (fun t' h => ht t' (by simpa [Body.tblNames] using h))
        (fun s h => hs s (by simpa [Body.callSites] using h)) _
        (hk.write _ _ fun b' h'' h''' => hb b' h'' (hJk _ h''')))
  | .letPat p m K₁ K₂, hok, ho, hc, ht, hs, M, hk => by
    simp only [Body.plugPkgOk, Bool.and_eq_true] at hok
    have h' : ∀ x ∈ J.E, p.occurs x = false ∧ m.occurs x = false ∧
        K₁.occurs x = false ∧ K₂.occurs x = false := fun x hx => by
      simpa [Body.occurs, and_assoc] using ho x hx
    refine simAtS_read (J.evalList_mem M ι [m]
      (fun x hx => by simp [Exp.occursList, (h' x hx).2.1])
      (fun c h => hc c (by simp_all [Exp.cellIdsList, Body.cellIds]))) ?_
    refine simAtS_matchPat (J.matchIn_mem M ι p _ (fun x hx => (h' x hx).1)
      (fun c h => hc c (by simp [Body.cellIds, h]))) ?_
    split
    · rename_i bs hbs
      have hb : ∀ b ∈ bs, b.1 ∉ J.E := fun b hb hbk => by
        have := Pat.occurs_of_matchIn _ p _ bs hbs b hb
        rw [(h' _ hbk).1] at this
        exact Bool.false_ne_true this
      exact simAtS_write hb
        (Body.simAtS_plugPkg ρ ρL dflt hL hside hJcs hJts hJk k hcur occ K₁ hok.1
          (fun x hx => (h' x hx).2.2.1) (fun c h => hc c (by simp [Body.cellIds, h]))
          (fun t' h => ht t' (by simp [Body.tblNames, h]))
          (fun s h => hs s (by simp [Body.callSites, h])) _
          (hk.write _ _ fun b' h'' h''' => hb b' h'' (hJk _ h''')))
    · exact Body.simAtS_plugPkg ρ ρL dflt hL hside hJcs hJts hJk k hcur occ K₂ hok.2
        (fun x hx => (h' x hx).2.2.2) (fun c h => hc c (by simp [Body.cellIds, h]))
        (fun t' h => ht t' (by simp [Body.tblNames, h]))
        (fun s h => hs s (by simp [Body.callSites, h])) _ hk
  | .setCell c m K, hok, ho, hc, ht, hs, M, hk => by
    have h' : ∀ x ∈ J.E, m.occurs x = false ∧ K.occurs x = false := fun x hx => by
      simpa [Body.occurs] using ho x hx
    exact simAtS_read (J.evalList_mem M ι [m]
      (fun x hx => by simp [Exp.occursList, (h' x hx).1])
      (fun d h => hc d (by simp_all [Exp.cellIdsList, Body.cellIds])))
      (simAtS_setCell (hc c (by simp [Body.cellIds]))
        (Body.simAtS_plugPkg ρ ρL dflt hL hside hJcs hJts hJk k hcur occ K hok
          (fun x hx => (h' x hx).2) (fun d h => hc d (by simp [Body.cellIds, h]))
          (fun t' h => ht t' (by simpa [Body.tblNames] using h))
          (fun s h => hs s (by simpa [Body.callSites] using h)) _ hk))
  | .ite c K₁ K₂, hok, ho, hc, ht, hs, M, hk => by
    simp only [Body.plugPkgOk, Bool.and_eq_true] at hok
    have h' : ∀ x ∈ J.E, c.occurs x = false ∧ K₁.occurs x = false ∧
        K₂.occurs x = false := fun x hx => by
      simpa [Body.occurs, and_assoc] using ho x hx
    refine simAtS_read (J.evalList_mem M ι [c]
      (fun x hx => by simp [Exp.occursList, (h' x hx).1])
      (fun d h => hc d (by simp_all [Exp.cellIdsList, Body.cellIds]))) ?_
    split
    · exact Body.simAtS_plugPkg ρ ρL dflt hL hside hJcs hJts hJk k hcur occ K₁ hok.1
        (fun x hx => (h' x hx).2.1) (fun d h => hc d (by simp [Body.cellIds, h]))
        (fun t' h => ht t' (by simp [Body.tblNames, h]))
        (fun s h => hs s (by simp [Body.callSites, h])) _ hk
    · exact Body.simAtS_plugPkg ρ ρL dflt hL hside hJcs hJts hJk k hcur occ K₂ hok.2
        (fun x hx => (h' x hx).2.2) (fun d h => hc d (by simp [Body.cellIds, h]))
        (fun t' h => ht t' (by simp [Body.tblNames, h]))
        (fun s h => hs s (by simp [Body.callSites, h])) _ hk
  | .find bs K, hok, ho, hc, ht, hs, M, hk => by
    simp only [Body.plugPkgOk, Bool.and_eq_true] at hok
    have h' : ∀ x ∈ J.E, Branches.occurs x bs = false ∧ K.occurs x = false :=
      fun x hx => by simpa [Body.occurs] using ho x hx
    refine simAtS_find ?_ fun r => ?_
    · rw [Branches.query_plugPkg L cur bs]
      exact J.dist_mem M ρ bs.query ι
        (Branches.query_noOcc _ bs (fun x hx => (h' x hx).1))
        (fun br hbr d hd => hc d (by
          simp [Body.cellIds, Branches.cellIds_query bs br hbr d hd]))
    · cases r with
      | none =>
        exact Body.simAtS_plugPkg ρ ρL dflt hL hside hJcs hJts hJk k hcur occ K hok.2
          (fun x hx => (h' x hx).2) (fun d h => hc d (by simp [Body.cellIds, h]))
          (fun t' h => ht t' (by simp [Body.tblNames, h]))
          (fun s h => hs s (by simp [Body.callSites, h])) _ hk
      | some jv =>
        have hv : (Branches.plugPkg L cur bs).vars jv.1 = bs.vars jv.1 := by
          unfold Branches.vars
          rw [Branches.query_plugPkg L cur bs]
        dsimp only
        rw [hv]
        have hb : ∀ b ∈ findBind (S := S) (bs.vars jv.1) jv.2, b.1 ∉ J.E :=
          fun b hb hbk => by
            obtain ⟨u, hu, hub⟩ := mem_findBind_fst hb
            obtain ⟨br, hbr, hubr⟩ := Branches.mem_vars hu
            exact (Branches.query_noOcc _ bs (fun x hx => (h' x hx).1) br hbr).1 u hubr
              (hub ▸ hbk)
        exact simAtS_write hb
          (Branches.simAtS_plugPkg ρ ρL dflt hL hside hJcs hJts hJk k hcur occ bs jv.1 hok.1
            (fun x hx => (h' x hx).1) (fun d h => hc d (by simp [Body.cellIds, h]))
            (fun t' h => ht t' (by simp [Body.tblNames, h]))
            (fun s h => hs s (by simp [Body.callSites, h])) _
            (hk.write _ _ fun b' h'' h''' => hb b' h'' (hJk _ h''')))
  | .event e ms K, hok, ho, hc, ht, hs, M, hk => by
    have h' : ∀ x ∈ J.E, Exp.occursList x ms = false ∧ K.occurs x = false :=
      fun x hx => by simpa [Body.occurs] using ho x hx
    exact simAtS_read (J.evalList_mem M ι ms (fun x hx => (h' x hx).1)
      (fun d h => hc d (by simp [Body.cellIds, h])))
      (simAtS_event (Body.simAtS_plugPkg ρ ρL dflt hL hside hJcs hJts hJk k hcur occ K hok
        (fun x hx => (h' x hx).2) (fun d h => hc d (by simp [Body.cellIds, h]))
        (fun t' h => ht t' (by simpa [Body.tblNames] using h))
        (fun s h => hs s (by simpa [Body.callSites] using h)) _ hk))
  | .insert t ms K, hok, ho, hc, ht, hs, M, hk => by
    have h' : ∀ x ∈ J.E, Exp.occursList x ms = false ∧ K.occurs x = false :=
      fun x hx => by simpa [Body.occurs] using ho x hx
    exact simAtS_read (J.evalList_mem M ι ms (fun x hx => (h' x hx).1)
      (fun d h => hc d (by simp [Body.cellIds, h])))
      (simAtS_insert (ht t (by simp [Body.tblNames]))
        (Body.simAtS_plugPkg ρ ρL dflt hL hside hJcs hJts hJk k hcur occ K hok
          (fun x hx => (h' x hx).2) (fun d h => hc d (by simp [Body.cellIds, h]))
          (fun t' h => ht t' (by simp [Body.tblNames, h]))
          (fun s h => hs s (by simpa [Body.callSites] using h)) _ hk))
  | .get t ps c K₁ K₂, hok, ho, hc, ht, hs, M, hk => by
    simp only [Body.plugPkgOk, Bool.and_eq_true] at hok
    have h' : ∀ x ∈ J.E, ps.any (Pat.occurs x) = false ∧ c.occurs x = false ∧
        K₁.occurs x = false ∧ K₂.occurs x = false := fun x hx => by
      have := ho x hx
      simp only [Body.occurs, Bool.or_eq_false_iff] at this
      exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
    have hps : ∀ x ∈ J.E, ∀ p ∈ ps, p.occurs x = false := fun x hx p hp => by
      have := (h' x hx).1
      rw [List.any_eq_false] at this
      simpa using this p hp
    refine simAtS_get (J.getDist_mem M ι t ps c (ht t (by simp [Body.tblNames])) hps
      (fun x hx => (h' x hx).2.1) (fun d h => hc d (by
        simp only [Body.cellIds, List.mem_append] at h ⊢
        tauto))) fun r hr => ?_
    cases r with
    | none =>
      exact Body.simAtS_plugPkg ρ ρL dflt hL hside hJcs hJts hJk k hcur occ K₂ hok.2
        (fun x hx => (h' x hx).2.2.2) (fun d h => hc d (by simp [Body.cellIds, h]))
        (fun t' h => ht t' (by simp [Body.tblNames, h]))
        (fun s h => hs s (by simp [Body.callSites, h])) _ hk
    | some bs =>
      have hb : ∀ b ∈ bs, b.1 ∉ J.E := fun b hb hbk => by
        obtain ⟨p, hp, hpb⟩ := getMatches_vars (mem_getMatches_of_support hr) b hb
        rw [hps _ hbk p hp] at hpb
        exact Bool.false_ne_true hpb
      exact simAtS_write hb
        (Body.simAtS_plugPkg ρ ρL dflt hL hside hJcs hJts hJk k hcur occ K₁ hok.1
          (fun x hx => (h' x hx).2.2.1) (fun d h => hc d (by simp [Body.cellIds, h]))
          (fun t' h => ht t' (by simp [Body.tblNames, h]))
          (fun s h => hs s (by simp [Body.callSites, h])) _
          (hk.write _ _ fun b' h'' h''' => hb b' h'' (hJk _ h''')))
  | .call xs o ms K, hok, ho, hc, ht, hs, M, hk => by
    simp only [Body.plugPkgOk, Bool.and_eq_true] at hok
    have h' : ∀ x ∈ J.E, xs.contains x = false ∧ Exp.occursList x ms = false ∧
        K.occurs x = false := fun x hx => by
      have := ho x hx
      simp only [Body.occurs, Bool.or_eq_false_iff] at this
      exact ⟨this.1.1, this.1.2, this.2⟩
    have hxs : ∀ x ∈ xs, x ∉ J.E := fun x hx hxE => by
      have := (h' x hxE).1
      simp [hx] at this
    obtain ⟨i, n, xsL, b, hd, hdo⟩ :=
      sideDecl_of_sideCallOk (argTy := argTy) (resTy := resTy) hside hok.1
    have hplug : (Body.call xs o ms K).plugPkg L cur =
        b.callAt (xsL.map Prod.fst) xs ms cur (K.plugPkg L cur) := by
      simp only [Body.plugPkg]
      split
      · rename_i d hd'
        have := hdo.symm.trans hd'
        cases this
        rfl
      · rename_i hd'
        have := hdo.symm.trans hd'
        cases this
    rw [hplug]
    exact simAtS_callAt ρ ρL dflt hL hside hJcs hJts hJk k hcur hok.1 hxs
      (fun x hx => (h' x hx).2.1) (fun d h => hc d (by simp [Body.cellIds, h])) hd
      (fun t' h => hs (xs, o) (by simp [Body.callSites]) _ hdo t' h)
      (fun M' hM' => Body.simAtS_plugPkg ρ ρL dflt hL hside hJcs hJts hJk k hcur occ K hok.2
        (fun x hx => (h' x hx).2.2) (fun d h => hc d (by simp [Body.cellIds, h]))
        (fun t' h => ht t' (by simpa [Body.tblNames] using h))
        (fun s h => hs s (by simp [Body.callSites, h])) M' hM') hk
  | .hybrid i n K₁ K₂, hok, ho, hc, ht, hs, M, hk => by
    simp only [Body.plugPkgOk, Bool.and_eq_true] at hok
    have h' : ∀ x ∈ J.E, K₁.occurs x = false ∧ K₂.occurs x = false := fun x hx => by
      simpa [Body.occurs] using ho x hx
    change SimAtS (Imp := slotImp S Op argTy resTy) ρ J ((L.sideKeyed ρL dflt).oracle k) M
      (if ι.get i < ρ n then _ else _) (if ι.get i < ρ n then _ else _)
    split
    · exact Body.simAtS_plugPkg ρ ρL dflt hL hside hJcs hJts hJk k hcur occ K₁ hok.1
        (fun x hx => (h' x hx).1) (fun d h => hc d (by simp [Body.cellIds, h]))
        (fun t' h => ht t' (by simp [Body.tblNames, h]))
        (fun s h => hs s (by simp [Body.callSites, h])) _ hk
    · exact Body.simAtS_plugPkg ρ ρL dflt hL hside hJcs hJts hJk k hcur occ K₂ hok.2
        (fun x hx => (h' x hx).2) (fun d h => hc d (by simp [Body.cellIds, h]))
        (fun t' h => ht t' (by simp [Body.tblNames, h]))
        (fun s h => hs s (by simp [Body.callSites, h])) _ hk

/-- **Simulation of the branches of a `find` with a side package plugged.** -/
theorem Branches.simAtS_plugPkg (ρ ρL : ParamVal) (dflt : List (Val S))
    {argTy resTy : Op → List S.Ty} {L : Game S (slotIface S Op q)} {nq : Op → ParamId}
    (hL : L.SideB = true) (hside : L.sideOk nq = true) {J : PlugProj S}
    (hJcs : ∀ c, J.cs c = (L.cells.map Prod.fst).contains c)
    (hJts : ∀ t, J.ts t = L.tblNames.contains t) (hJk : ∀ y ∈ L.init.map Prod.fst, y ∈ J.E)
    (k : TKey S L.init) {ι : IdxEnv} {cur : List RepIdx} (hcur : cur.map ι.get = ι.vals)
    (occ : Var → Bool) :
    ∀ (bs : Branches S (slotImp S Op argTy resTy)) (j : ℕ), Branches.plugPkgOk L occ bs = true →
      (∀ x ∈ J.E, Branches.occurs x bs = false) → (∀ c ∈ Branches.cellIds bs, J.cs c = false) →
      (∀ t ∈ Branches.tblNames bs, J.ts t = false) →
      (∀ s ∈ Branches.callSites bs, ∀ d, L.oracles.declOf? s.2 = some d → ∀ t ∈ d.2.defs,
        plugTag s.1 t ∈ J.E) →
      ∀ M, KeysAtS L k M →
        SimAtS (Imp := slotImp S Op argTy resTy) ρ J ((L.sideKeyed ρL dflt).oracle k) M
          (Branches.lowerAt ρ ι (Branches.plugPkg L cur bs) j) (Branches.lowerAt ρ ι bs j)
  | .nil, _, _, _, _, _, _, M, _ => simAtS_pure _ _
  | .cons _ _ _ K _, 0, hok, ho, hc, ht, hs, M, hk => by
    simp only [Branches.plugPkgOk, Bool.and_eq_true] at hok
    exact Body.simAtS_plugPkg ρ ρL dflt hL hside hJcs hJts hJk k hcur occ K hok.1
      (fun x hx => by
        have := ho x hx
        simp only [Branches.occurs, Bool.or_eq_false_iff] at this
        exact this.1.2) (fun d h => hc d (by simp [Branches.cellIds, h]))
      (fun t' h => ht t' (by simp [Branches.tblNames, h]))
      (fun s h => hs s (by simp [Branches.callSites, h])) _ hk
  | .cons _ _ _ _ rest, j + 1, hok, ho, hc, ht, hs, M, hk => by
    simp only [Branches.plugPkgOk, Bool.and_eq_true] at hok
    exact Branches.simAtS_plugPkg ρ ρL dflt hL hside hJcs hJts hJk k hcur occ rest j hok.2
      (fun x hx => by
        have := ho x hx
        simp only [Branches.occurs, Bool.or_eq_false_iff] at this
        exact this.2) (fun d h => hc d (by simp [Branches.cellIds, h]))
      (fun t' h => ht t' (by simp [Branches.tblNames, h]))
      (fun s h => hs s (by simp [Branches.callSites, h])) _ hk

end

end PlugSimS

end CatCrypt.GameLang
