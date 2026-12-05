/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.CryptoPkgSound
public import CatCryptCore.GameLang.Pass.MapBody

/-!
# Write-only cells

A set of cells `ws` is write-only in a package when no term of the package reads a cell of `ws`,
in a body or a guard, except the terms written to cells of `ws` (a log updated from itself,
`log := upd(log, j, v)`): the values of the cells `ws` never reach an output. `Pkg.dropCells ws P` removes the cells `ws` from the cells of `P` and their
writes from its bodies (`Body.dropSet`). When the cells `ws` are write-only (`Pkg.dropOk`), the
game realizes the game without them at distance `0` (`Pkg.realizes_dropCells`), by the state map
that sets the cells `ws` to the default value (`Mem.dropCells`).

This is the admission of the cells of the left side of a CryptoVerif equivalence that the left
side writes and only the right side reads (the opened set of one-wayness, the decryption log of
`ind_cca2`), which a game before the `crypto` step does not have.

## Main results

* `Mem.dropCells`, `Body.dropSet`, `Body.readCells`, `Pkg.dropCells`, `Pkg.dropOk` — the state
  map, the removal of writes, the cells a body reads, the package without the cells and the check.
* `Body.sim_dropSet`, `Pkg.sim_callProg_dropSet` — a body and the body without the writes simulate
  each other.
* `Pkg.realizes_dropCells` — the soundness.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Memories with cells at the default value -/

/-- The memory with the cells `ws` at the default value. -/
def Mem.dropCells (ws : List CellId) (m : Mem S) : Mem S :=
  { m with cell := fun c => if c ∈ ws then S.dfltVal else m.cell c }

/-- Setting cells to the default value commutes with writes of arrays. -/
theorem Mem.dropCells_write (ws : List CellId) (ĩ : List ℕ) :
    ∀ (bs : List (Var × Val S)) (m : Mem S),
      (m.write ĩ bs).dropCells ws = (m.dropCells ws).write ĩ bs
  | [], _ => rfl
  | _ :: bs, _ => Mem.dropCells_write ws ĩ bs _

/-- A write of a cell of `ws` is forgotten by `Mem.dropCells ws`. -/
theorem Mem.dropCells_setCell_mem (ws : List CellId) (m : Mem S) (c : CellId) (v : Val S)
    (hc : c ∈ ws) :
    ({ m with cell := Function.update m.cell c v } : Mem S).dropCells ws = m.dropCells ws := by
  simp only [Mem.dropCells, Mem.mk.injEq, true_and, and_true]
  funext d
  by_cases hd : d = c
  · subst hd
    simp [hc]
  · simp [Function.update_of_ne hd]

/-- A write of a cell outside `ws` commutes with `Mem.dropCells ws`. -/
theorem Mem.dropCells_setCell_not_mem (ws : List CellId) (m : Mem S) (c : CellId) (v : Val S)
    (hc : c ∉ ws) :
    ({ m with cell := Function.update m.cell c v } : Mem S).dropCells ws =
      { m.dropCells ws with cell := Function.update (m.dropCells ws).cell c v } := by
  simp only [Mem.dropCells, Mem.mk.injEq, true_and, and_true]
  funext d
  by_cases hd : d = c
  · subst hd
    simp [hc]
  · simp [Function.update_of_ne hd]

/-- A term reading no cell of `ws` evaluates equally with the cells `ws` at the default value. -/
theorem Exp.eval_dropCells (ws : List CellId) (m : Mem S) (ι : IdxEnv) (t : Exp S)
    (h : ∀ c ∈ t.cellIds, c ∉ ws) : t.eval ((m.dropCells ws).env ι) = t.eval (m.env ι) :=
  Exp.eval_congr_cells (e := (m.dropCells ws).env ι) (e' := m.env ι) rfl rfl rfl t fun c hc => by
    simp [Mem.dropCells, Mem.env, h c hc]

/-- `Exp.eval_dropCells` on lists of terms. -/
theorem Exp.evalList_dropCells (ws : List CellId) (m : Mem S) (ι : IdxEnv) (ts : List (Exp S))
    (h : ∀ c ∈ Exp.cellIdsList ts, c ∉ ws) :
    Exp.evalList ((m.dropCells ws).env ι) ts = Exp.evalList (m.env ι) ts :=
  Exp.evalList_congr_cells (e := (m.dropCells ws).env ι) (e' := m.env ι) rfl rfl rfl ts
    fun c hc => by simp [Mem.dropCells, Mem.env, h c hc]

/-- A pattern reading no cell of `ws` matches equally with the cells `ws` at the default
value. -/
theorem Pat.matchIn_dropCells (ws : List CellId) (m : Mem S) (ι : IdxEnv) (p : Pat S) (v : Val S)
    (h : ∀ c ∈ p.cellIds, c ∉ ws) :
    Pat.matchIn ((m.dropCells ws).env ι) p v = Pat.matchIn (m.env ι) p v :=
  Pat.matchIn_congr_cells (e := (m.dropCells ws).env ι) (e' := m.env ι) rfl rfl rfl p v
    fun c hc => by simp [Mem.dropCells, Mem.env, h c hc]

/-- The cells of a term of a list are cells of the list. -/
theorem Exp.mem_cellIdsList_of_mem {t : Exp S} {c : CellId} :
    ∀ {ts : List (Exp S)}, t ∈ ts → c ∈ t.cellIds → c ∈ Exp.cellIdsList ts
  | [], h, _ => by simp at h
  | t' :: ts, h, hc => by
    rcases List.mem_cons.1 h with rfl | h
    · simp [Exp.cellIdsList, hc]
    · simp [Exp.cellIdsList, Exp.mem_cellIdsList_of_mem h hc]

/-! ## Bodies without writes of cells -/

mutual

/-- The body with every write of a cell of `ws` removed. -/
def Body.dropSet (ws : List CellId) : Body S Imp → Body S Imp
  | .ret ms n => .ret ms n
  | .yield => .yield
  | .abort e => .abort e
  | .sample x t k => .sample x t (k.dropSet ws)
  | .assign x m k => .assign x m (k.dropSet ws)
  | .letPat p m k₁ k₂ => .letPat p m (k₁.dropSet ws) (k₂.dropSet ws)
  | .setCell c m k => if c ∈ ws then k.dropSet ws else .setCell c m (k.dropSet ws)
  | .ite c k₁ k₂ => .ite c (k₁.dropSet ws) (k₂.dropSet ws)
  | .find bs k => .find (Branches.dropSet ws bs) (k.dropSet ws)
  | .event e ms k => .event e ms (k.dropSet ws)
  | .insert t ms k => .insert t ms (k.dropSet ws)
  | .get t ps c k₁ k₂ => .get t ps c (k₁.dropSet ws) (k₂.dropSet ws)
  | .call xs q ms k => .call xs q ms (k.dropSet ws)
  | .hybrid i n b₁ b₀ => .hybrid i n (b₁.dropSet ws) (b₀.dropSet ws)

/-- `Body.dropSet` in the branches of a `find`. -/
def Branches.dropSet (ws : List CellId) : Branches S Imp → Branches S Imp
  | .nil => .nil
  | .cons us defd c k rest => .cons us defd c (k.dropSet ws) (Branches.dropSet ws rest)

end

mutual

/-- The cells the terms and patterns of a body read, except the terms of writes of the cells
`ws`, whose values the removal of `ws` forgets. -/
def Body.readCells (ws : List CellId) : Body S Imp → List CellId
  | .ret ms _ => Exp.cellIdsList ms
  | .yield | .abort _ => []
  | .sample _ _ k => k.readCells ws
  | .assign _ m k => m.cellIds ++ k.readCells ws
  | .letPat p m k₁ k₂ => p.cellIds ++ m.cellIds ++ k₁.readCells ws ++ k₂.readCells ws
  | .setCell c m k => (if c ∈ ws then [] else m.cellIds) ++ k.readCells ws
  | .ite c k₁ k₂ => c.cellIds ++ k₁.readCells ws ++ k₂.readCells ws
  | .find bs k => Branches.readCells ws bs ++ k.readCells ws
  | .event _ ms k => Exp.cellIdsList ms ++ k.readCells ws
  | .insert _ ms k => Exp.cellIdsList ms ++ k.readCells ws
  | .get _ ps c k₁ k₂ =>
    Pat.cellIdsList ps ++ c.cellIds ++ k₁.readCells ws ++ k₂.readCells ws
  | .call _ _ ms k => Exp.cellIdsList ms ++ k.readCells ws
  | .hybrid _ _ b₁ b₀ => b₁.readCells ws ++ b₀.readCells ws

/-- `Body.readCells` in the branches of a `find`, with their conditions. -/
def Branches.readCells (ws : List CellId) : Branches S Imp → List CellId
  | .nil => []
  | .cons _ defd c k rest =>
    (defd.flatMap fun d => Exp.cellIdsList d.2) ++ c.cellIds ++ k.readCells ws ++
      Branches.readCells ws rest

end

/-- Removing writes keeps the branch conditions of a `find`. -/
theorem Branches.query_dropSet (ws : List CellId) :
    ∀ bs : Branches S Imp, (Branches.dropSet ws bs).query = bs.query
  | .nil => rfl
  | .cons us defd c k rest => by
    simp [Branches.dropSet, Branches.query, Branches.query_dropSet ws rest]

/-- Removing writes keeps the index variables of the branches of a `find`. -/
theorem Branches.vars_dropSet (ws : List CellId) (bs : Branches S Imp) (j : ℕ) :
    (Branches.dropSet ws bs).vars j = bs.vars j := by
  simp [Branches.vars, Branches.query_dropSet]

/-- The cells read by a branch condition of a `find` are read by its branches. -/
theorem Branches.readCells_of_query (ws : List CellId) :
    ∀ (bs : Branches S Imp), ∀ br ∈ bs.query, ∀ c ∈ br.cellIds, c ∈ Branches.readCells ws bs
  | .nil, br, hbr, _, _ => by simp [Branches.query] at hbr
  | .cons us defd c' k rest, br, hbr, c, hc => by
    simp only [Branches.query, List.mem_cons] at hbr
    rcases hbr with rfl | hbr
    · simp only [FindBr.cellIds, List.mem_append] at hc
      simp only [Branches.readCells, List.mem_append]
      grind
    · simp only [Branches.readCells, List.mem_append]
      exact Or.inr (Branches.readCells_of_query ws rest br hbr c hc)

/-! ## Simulation -/

section SimDrop

variable (ρ : ParamVal) (ws : List CellId)

/-- Simulation at a write of a cell of the left program only. -/
theorem sim_setCellL {FL FR : Mem S → Mem S} {α : Type} {c : CellId} {v : Val S}
    {kL : Unit → Prog S (ImpSig.empty S) α} {pR : Prog S (ImpSig.empty S) α} {sL sR : HSt S}
    (h : Sim ρ FL FR (kL ()) pR ({ sL.1 with cell := Function.update sL.1.cell c v }, sL.2) sR) :
    Sim ρ FL FR (.liftBind (CvOp.setCell c v) kL) pR sL sR := h

mutual

/-- **A body and the body without the writes of the cells `ws` simulate each other**, from a
memory and the memory with the cells `ws` at the default value, when the body reads no cell of
`ws`. -/
theorem Body.sim_dropSet (ι : IdxEnv) : ∀ (b : Body S (ImpSig.empty S)),
    (∀ c ∈ b.readCells ws, c ∉ ws) → ∀ s : HSt S,
      Sim ρ (Mem.dropCells ws) id (b.lower ρ ι) ((b.dropSet ws).lower ρ ι) s
        (s.1.dropCells ws, s.2)
  | .ret ms n, hb, s => sim_read (Exp.evalList_dropCells ws s.1 ι ms hb) (sim_pure _ rfl rfl)
  | .yield, _, s => sim_pure _ rfl rfl
  | .abort _, _, s => sim_event (sim_pure _ rfl rfl)
  | .sample x t k, hb, s => sim_sample fun v _ => sim_write (by
      have h := Body.sim_dropSet ι k hb (s.1.write ι.vals [(x, ⟨t, v⟩)], s.2)
      rwa [Mem.dropCells_write] at h)
  | .assign x m k, hb, s => by
    simp only [Body.readCells, List.mem_append] at hb
    refine sim_read (Exp.evalList_dropCells ws s.1 ι [m]
      fun c hc => hb c (Or.inl (by simpa [Exp.cellIdsList] using hc))) (sim_write ?_)
    have h := Body.sim_dropSet ι k (fun c hc => hb c (Or.inr hc))
      (s.1.write ι.vals [(x, (Exp.evalList (s.1.env ι) [m]).headD S.dfltVal)], s.2)
    rwa [Mem.dropCells_write] at h
  | .letPat p m k₁ k₂, hb, s => by
    simp only [Body.readCells, List.mem_append] at hb
    refine sim_read (Exp.evalList_dropCells ws s.1 ι [m]
      fun c hc => hb c (Or.inl (Or.inl (Or.inr (by simpa [Exp.cellIdsList] using hc))))) ?_
    refine sim_matchPat (Pat.matchIn_dropCells ws s.1 ι p _
      fun c hc => hb c (Or.inl (Or.inl (Or.inl hc)))) ?_
    split
    · refine sim_write ?_
      rename_i bs _
      have h := Body.sim_dropSet ι k₁ (fun c hc => hb c (Or.inl (Or.inr hc)))
        (s.1.write ι.vals bs, s.2)
      rwa [Mem.dropCells_write] at h
    · exact Body.sim_dropSet ι k₂ (fun c hc => hb c (Or.inr hc)) s
  | .setCell c m k, hb, s => by
    simp only [Body.readCells, List.mem_append] at hb
    by_cases hc : c ∈ ws
    · have e : (Body.setCell c m k : Body S (ImpSig.empty S)).dropSet ws = k.dropSet ws := by
        simp [Body.dropSet, hc]
      rw [e]
      refine sim_readL (sim_setCellL ρ ?_)
      generalize (Exp.evalList (s.1.env ι) [m]).headD S.dfltVal = v
      have h := Body.sim_dropSet ι k (fun c hc => hb c (Or.inr hc))
        ({ s.1 with cell := Function.update s.1.cell c v }, s.2)
      rwa [Mem.dropCells_setCell_mem ws _ _ _ hc] at h
    · have e : (Body.setCell c m k : Body S (ImpSig.empty S)).dropSet ws =
          .setCell c m (k.dropSet ws) := by
        simp [Body.dropSet, hc]
      rw [e]
      refine sim_read (Exp.evalList_dropCells ws s.1 ι [m]
        fun d hd => hb d (Or.inl (by simpa [Exp.cellIdsList, hc] using hd))) (sim_setCell ?_)
      generalize (Exp.evalList (s.1.env ι) [m]).headD S.dfltVal = v
      have h := Body.sim_dropSet ι k (fun c hc => hb c (Or.inr hc))
        ({ s.1 with cell := Function.update s.1.cell c v }, s.2)
      rwa [Mem.dropCells_setCell_not_mem ws _ _ _ hc] at h
  | .ite c k₁ k₂, hb, s => by
    simp only [Body.readCells, List.mem_append] at hb
    refine sim_read (Exp.evalList_dropCells ws s.1 ι [c]
      fun d hd => hb d (Or.inl (Or.inl (by simpa [Exp.cellIdsList] using hd)))) ?_
    split
    · exact Body.sim_dropSet ι k₁ (fun d hd => hb d (Or.inl (Or.inr hd))) s
    · exact Body.sim_dropSet ι k₂ (fun d hd => hb d (Or.inr hd)) s
  | .find bs k, hb, s => by
    simp only [Body.readCells, List.mem_append] at hb
    refine sim_find ?_ fun r _ => ?_
    · rw [Branches.query_dropSet]
      exact FindQ.dist_congr_cells (m := s.1.dropCells ws) (m' := s.1) rfl ρ _ ι
        fun br hbr c hc => by
        simp [Mem.dropCells, hb c (Or.inl (Branches.readCells_of_query ws bs br hbr c hc))]
    · rcases r with _ | jv
      · exact Body.sim_dropSet ι k (fun c hc => hb c (Or.inr hc)) s
      · change Sim ρ _ _
          (.liftBind (CvOp.write ι.vals (findBind (bs.vars jv.1) jv.2)) fun _ =>
            Branches.lowerAt ρ ι bs jv.1)
          (.liftBind (CvOp.write ι.vals (findBind ((Branches.dropSet ws bs).vars jv.1) jv.2))
            fun _ => Branches.lowerAt ρ ι (Branches.dropSet ws bs) jv.1) s
          (s.1.dropCells ws, s.2)
        rw [Branches.vars_dropSet]
        refine sim_write ?_
        have h := Branches.sim_dropSet ι bs (fun c hc => hb c (Or.inl hc)) jv.1
          (s.1.write ι.vals (findBind (bs.vars jv.1) jv.2), s.2)
        rwa [Mem.dropCells_write] at h
  | .event _ ms k, hb, s => by
    simp only [Body.readCells, List.mem_append] at hb
    exact sim_read (Exp.evalList_dropCells ws s.1 ι ms fun c hc => hb c (Or.inl hc))
      (sim_event (Body.sim_dropSet ι k (fun c hc => hb c (Or.inr hc)) _))
  | .insert _ ms k, hb, s => by
    simp only [Body.readCells, List.mem_append] at hb
    exact sim_read (Exp.evalList_dropCells ws s.1 ι ms fun c hc => hb c (Or.inl hc))
      (sim_insert (Body.sim_dropSet ι k (fun c hc => hb c (Or.inr hc)) _))
  | .get t ps c k₁ k₂, hb, s => by
    simp only [Body.readCells, List.mem_append] at hb
    refine sim_get (getDist_congr_cells (m := s.1.dropCells ws) (m' := s.1) rfl ι t ps c rfl
      fun d hd => ?_) fun r _ => ?_
    · simp only [List.mem_append] at hd
      simp [Mem.dropCells, hb d (Or.inl (Or.inl hd))]
    · rcases r with _ | bs
      · exact Body.sim_dropSet ι k₂ (fun d hd => hb d (Or.inr hd)) s
      · refine sim_write ?_
        have h := Body.sim_dropSet ι k₁ (fun d hd => hb d (Or.inl (Or.inr hd)))
          (s.1.write ι.vals bs, s.2)
        rwa [Mem.dropCells_write] at h
  | .call _ q _ _, _, _ => by cases q
  | .hybrid i n b₁ b₀, hb, s => by
    simp only [Body.readCells, List.mem_append] at hb
    change Sim ρ _ _ (if ι.get i < ρ n then _ else _) (if ι.get i < ρ n then _ else _) _ _
    split
    · exact Body.sim_dropSet ι b₁ (fun d hd => hb d (Or.inl hd)) s
    · exact Body.sim_dropSet ι b₀ (fun d hd => hb d (Or.inr hd)) s

/-- `Body.sim_dropSet` in the branches of a `find`. -/
theorem Branches.sim_dropSet (ι : IdxEnv) : ∀ (bs : Branches S (ImpSig.empty S)),
    (∀ c ∈ Branches.readCells ws bs, c ∉ ws) → ∀ (j : ℕ) (s : HSt S),
      Sim ρ (Mem.dropCells ws) id (Branches.lowerAt ρ ι bs j)
        (Branches.lowerAt ρ ι (Branches.dropSet ws bs) j) s (s.1.dropCells ws, s.2)
  | .nil, _, _, _ => sim_pure _ rfl rfl
  | .cons _ _ _ k _, hb, 0, s =>
    Body.sim_dropSet ι k (fun c hc => hb c (by simp [Branches.readCells, hc])) s
  | .cons _ _ _ _ rest, hb, n + 1, s =>
    Branches.sim_dropSet ι rest (fun c hc => hb c (by simp [Branches.readCells, hc])) n s

end

/-- Simulation of the draws of the first activation followed by simulating programs. -/
theorem sim_initFold_dropCells {β : Type} {PL PR : Prog S (ImpSig.empty S) β}
    (hF : ∀ M e, Sim ρ (Mem.dropCells ws) id PL PR (M, e) (M.dropCells ws, e)) :
    ∀ (l : List (Var × S.Ty)) (M : Mem S) (e : List (S.EvName × List (Val S))),
      Sim ρ (Mem.dropCells ws) id (PFunctor.FreeM.bind (initFold l (.pure ())) fun _ => PL)
        (PFunctor.FreeM.bind (initFold l (.pure ())) fun _ => PR) (M, e) (M.dropCells ws, e)
  | [], M, e => hF M e
  | xt :: l, M, e => sim_sample fun v _ => sim_write (by
      have h := sim_initFold_dropCells hF l (M.write [] [(xt.1, ⟨xt.2, v⟩)]) e
      rwa [Mem.dropCells_write] at h)

/-- The call programs of a body and of the body without the writes of the cells `ws` simulate
each other. -/
theorem Pkg.sim_callProg_dropSet (P : Game S I) (started : Bool) (ι : IdxEnv)
    (xs : List (Var × S.Ty)) (vs : List (Val S)) (b : Body S (ImpSig.empty S))
    (hb : ∀ c ∈ b.readCells ws, c ∉ ws) (m : Mem S) :
    Sim ρ (Mem.dropCells ws) id (P.callProg ρ started ι xs vs b)
      (P.callProg ρ started ι xs vs (b.dropSet ws)) (m, []) (m.dropCells ws, []) := by
  have hk : ∀ (M : Mem S) (e : List (S.EvName × List (Val S))), Sim ρ (Mem.dropCells ws) id
      (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip vs)) fun _ => b.lower ρ ι)
      (.liftBind (CvOp.write ι.vals ((xs.map Prod.fst).zip vs)) fun _ =>
        (b.dropSet ws).lower ρ ι) (M, e) (M.dropCells ws, e) := fun M e => sim_write (by
    have h := Body.sim_dropSet ρ ws ι b hb (M.write ι.vals ((xs.map Prod.fst).zip vs), e)
    rwa [Mem.dropCells_write] at h)
  cases started
  · exact sim_initFold_dropCells ρ ws hk P.init m []
  · exact hk m []

end SimDrop

/-! ## Packages without write-only cells -/

/-- The package without the cells `ws`: their declarations and every write of them removed. -/
def Pkg.dropCells (ws : List CellId) (P : Pkg S Imp I) : Pkg S Imp I :=
  { P.mapBody (Body.dropSet ws) with cells := P.cells.filter fun c => !ws.contains c.1 }

/-- **The cells `ws` are write-only in `P`**: no body and no guard of `P` reads them, outside the
terms written to cells of `ws`. -/
def Pkg.dropOk (ws : List CellId) (P : Pkg S Imp I) : Bool :=
  P.allDecl fun _ b g =>
    ws.all fun c => !(b.readCells ws).contains c && !(Exp.cellIdsList g).contains c

/-- The initial memory of the package without the cells `ws` is the initial memory with the
cells `ws` at the default value. -/
theorem Pkg.initMem_dropCells (ws : List CellId) (P : Pkg S Imp I) :
    (P.dropCells ws).initMem = P.initMem.dropCells ws := by
  simp only [Pkg.initMem, Pkg.dropCells, Pkg.mapBody, Mem.dropCells, Mem.mk.injEq, true_and,
    and_true]
  funext c
  have hf : ∀ l : List (CellId × S.Ty × Exp S),
      (l.filter fun x => !ws.contains x.1).find? (·.1 == c) =
        if c ∈ ws then none else l.find? (·.1 == c) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      by_cases ha : a.1 ∈ ws <;> by_cases hac : a.1 = c <;>
        simp_all
  rw [hf]
  by_cases hc : c ∈ ws <;> simp [hc]

variable (ρ : ParamVal)

/-- **The guards of the package without write-only cells** hold at a memory with the cells at
the default value exactly when the guards of the package hold at the memory. -/
theorem Pkg.guardOk_dropCells (ws : List CellId) (G : Game S I) (h : G.dropOk ws = true)
    (m : Mem S) (av : AvailMap) (o : I.Orc) (ĩ : List ℕ) (vs : List (Val S)) :
    (G.dropCells ws).guardOk ρ (m.dropCells ws) av o ĩ vs = G.guardOk ρ m av o ĩ vs := by
  have e : (G.dropCells ws).guardOk ρ (m.dropCells ws) av o ĩ vs =
      (G.mapBody (Body.dropSet ws)).guardOk ρ (m.dropCells ws) av o ĩ vs := rfl
  rw [e, Pkg.guardOk_mapBody]
  unfold Pkg.guardOk
  split
  · rename_i ι g hg
    obtain ⟨xs, b, hp⟩ := Pkg.allDecl_guard? ρ _ G h hg
    have hc : ∀ c ∈ Exp.cellIdsList g, c ∉ ws := by
      simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hp
      grind
    have he : (m.dropCells ws).erase (G.init.map Prod.fst) =
        (m.erase (G.init.map Prod.fst)).dropCells ws := rfl
    rw [he, ← Mem.dropCells_write]
    simp only [Mem.guardHolds, List.all_eq]
    exact decide_eq_decide.2 (forall₂_congr fun t ht => by
      rw [Exp.eval_dropCells ws _ ι t fun c hct => hc c (Exp.mem_cellIdsList_of_mem ht hct)])
  · rfl

variable (enc : ExportEnc S I)

/-- **Soundness of the removal of write-only cells.** When the cells `ws` are write-only in `G`,
the game `G` realizes the game without them at distance `0`. -/
theorem Pkg.realizes_dropCells (ws : List CellId) (G : Game S I) (h : G.dropOk ws = true) :
    Realizes (G.game ρ enc).sys ((G.dropCells ws).game ρ enc).sys fun _ _ => 0 := by
  refine CvGame.realizes_of_map_conf (fun _ => True)
    (fun s => (({ s.1 with mem := s.1.mem.dropCells ws } : DenSt S), s.2)) trivial ?_ ?_
    (fun _ _ _ _ _ _ => trivial) ?_ ?_
  · change (({ G.initSt with mem := G.initMem.dropCells ws } : DenSt S), ()) =
      ((G.dropCells ws).initSt, ())
    rw [← Pkg.initMem_dropCells]
    rfl
  · intro c o i _
    change ((G.mapBody (Body.dropSet ws)).inst? ρ c.st.1.avail o (enc.idx o i)).isSome =
      (G.inst? ρ c.st.1.avail o (enc.idx o i)).isSome
    rw [Pkg.inst?_mapBody, Option.isSome_map]
  · rintro ⟨⟨st, ⟨⟩⟩, used, log, stopped⟩ a _ _
    have hs := Pkg.den_body_mapBody ρ enc G (Body.dropSet ws) (Mem.dropCells ws)
      (Mem.dropCells ws) id st a.1 a.2.1 a.2.2 rfl fun ι xs b hi => by
        obtain ⟨g, hp⟩ := Pkg.allDecl_inst? ρ _ G h hi
        refine Pkg.sim_callProg_dropSet ρ ws G st.started ι xs (enc.arg a.1 a.2.2) b ?_ st.mem
        simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hp
        grind
    change PMF.map _ (PMF.map _ _) = PMF.map _ _
    rw [PMF.map_comp]
    exact hs
  · intro c o i a _
    exact Pkg.guardOk_dropCells ρ ws G h c.st.1.mem c.st.1.avail o (enc.idx o i) (enc.arg o a)

end CatCrypt.GameLang
