/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.EventView
public import CatCryptCore.GameLang.CellMono
public import CatCryptCore.GameLang.Pass.Success
public import CatCryptCore.GameLang.Pass.Event
public import CatCryptCore.GameLang.Corr

/-!
# Queries bounded by an invariant of the memory and the event log

A query `φ` on the event log of a game holds with probability `1` in the event view
(`CvQueryBound` at the bound `0`) when a predicate `Inv` of the memory and of the log of executed
events holds at the initial memory and the empty log, is kept by every run of the call program
of every instance (the draws of the first activation, the writes of the arguments and the body),
and excludes the violation of `φ` (`Pkg.queryBound_of_inv`). The proof is an invariant of the
configurations of the system of the game, carried through the steps by `prBad_congr_inv`.

A body that writes none of the cells `ws` (other than with their own value) and executes no event
keeps every invariant that reads the memory only through the cells `ws`: a run of its call
program leaves those cells and adds no event (`Pkg.callProg_quiet`). The check is
`Body.monoB` at the specification `frozenSpec ws`, whose preorder on each cell of `ws` is
equality.

## Main results

* `Pkg.queryBound_of_inv` — the bound `0` of a query from an invariant of the memory and the log.
* `frozenSpec`, `Pkg.callProg_quiet`, `Pkg.keepsInv_of_quiet` — bodies that write none of the
  cells `ws` and execute no event, and the invariants they keep.
* `Pkg.queryBound_of_noEvent` — a game none of whose bodies executes an event violates no query
  that the empty log satisfies.
* `Pkg.queryBound_of_invSt`, `Pkg.callProg_returns`, `Body.lower_find_returns` and its
  siblings, `keepsInv_of_quietOn` — the form of the bound over the state of the denotation, and
  the inversion of a run of a call program and of a lowered body, one instruction at a time.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.GameLang

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCTransparent
open scoped ENNReal

variable {S : CvSig} {I : CvIface} (ρ : ParamVal) (enc : ExportEnc S I)

/-! ## The bound from an invariant -/

/-- **A query bounded by an invariant of the memory and the event log.** If `Inv` holds at the
initial memory and the empty log, is kept by every run of the call program of every instance of
`G` (the memory of the end of the run, and the log extended by the events of the run), and
excludes the violation of `φ`, then `φ` is violated with probability `0` in the event view. -/
theorem Pkg.queryBound_of_inv (G : Game S I) (φ : CvCorr I) (Inv : Mem S → List I.Ev → Prop)
    (h0 : Inv G.initMem [])
    (hkeep : ∀ (st : DenSt S) (log : List I.Ev) (o : I.Orc) (i : I.Idx o) (a : I.Arg o)
      (ι : IdxEnv) (xs : List (Var × S.Ty)) (b : Body S (ImpSig.empty S)), Inv st.mem log →
      G.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      ∀ y, (Prog.run (memH ρ) (G.callProg ρ st.started ι xs (enc.arg o a) b) (st.mem, [])).Returns
        y → Inv y.2.1 (log ++ y.2.2.map fun ev => enc.ev ev.1 ev.2))
    (hviol : ∀ m log, Inv m log → φ.viol log = false) :
    CvQueryBound (G.game ρ enc) φ fun _ _ => 0 := by
  intro ζ Z
  rw [CvGame.prBad_hidden]
  rw [prBad_congr_inv _ (fun c => Inv c.st.1.mem c.log) h0 ?hpres
    (bad' := fun _ => false) (fun c hc => by simp [hviol _ _ hc]) (hideEnv Z)]
  · grind only [prBad_false]
  case hpres =>
    intro cf a hcf q hq
    by_cases hb : (G.game ρ enc).blocked cf a = true
    · rw [sys_step_blocked _ cf a hb] at hq
      rw [← isOutcome_pure hq]
      exact hcf
    · rw [pGame_step_attach cf a (by simpa using hb)] at hq
      obtain ⟨x, -, hx⟩ := isOutcome_bind hq
      rw [← isOutcome_pure hx]
      obtain ⟨y, hy, hxy⟩ := (PMF.mem_support_map_iff _ _ _).1 x.2
      have hret := OracleAdv.returns_of_mem_support_run _ _ _ _ hy
      rw [← hxy]
      rcases y with ⟨⟨st', ret, evs⟩, u⟩
      simp only [CvGame.ans, CvGame.next]
      simp only [Pkg.den] at hret
      split at hret
      · obtain ⟨h1, h2⟩ := Prod.mk.inj ((OracleAdv.returns_ret_iff _ _).1 hret)
        obtain ⟨-, h3⟩ := Prod.mk.inj h2
        subst h1 h3
        simpa using hcf
      · rename_i ι xs b hi
        obtain ⟨r, hr1, hr2⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hret
        obtain ⟨h1, h2⟩ := Prod.mk.inj ((OracleAdv.returns_ret_iff _ _).1 hr2)
        obtain ⟨-, h3⟩ := Prod.mk.inj h2
        subst h1 h3
        exact hkeep cf.st.1 cf.log a.1 a.2.1 a.2.2 ι xs b hcf hi r hr1

/-! ## Bodies that write none of a set of cells and execute no event -/

/-- **The frozen cells `ws`**: the monotone-cell specification whose preorder on each cell is
equality, with no insertion and no top symbol. A body passes `Body.monoB (frozenSpec ws)` when
it writes no cell of `ws` other than with the value of that cell. -/
def frozenSpec (ws : List CellId) : MonoSpec S where
  cells := ws
  le _ u v := u = v
  refl _ _ := rfl
  trans _ _ _ _ h₁ h₂ := h₁.trans h₂
  ins _ := []
  ins_le _ _ _ h := by simp at h
  top _ := []
  top_le _ _ h := by simp at h

section Quiet

variable {Imp : ImpSig S}

/-- The draws of the first activation have monotone effects for every specification. -/
theorem initFold_cellMono (M : MonoSpec S) : ∀ (l : List (Var × S.Ty)) (s : HSt S),
    Prog.Safe (memH ρ) (fun op s => op.CellMono M s) (fun _ _ => True)
      (initFold l (.pure ()) : Prog S Imp Unit) s
  | [], _ => trivial
  | _ :: l, _ => ⟨trivial, fun _ _ => ⟨trivial, fun r' _ => initFold_cellMono M l r'.2⟩⟩

/-- The call program of a body that passes `Body.monoB M` has monotone effects. -/
theorem Pkg.callProg_cellMono (P : Pkg S Imp I) (M : MonoSpec S) (started : Bool) (ι : IdxEnv)
    (xs : List (Var × S.Ty)) (vs : List (Val S)) (b : Body S Imp) (hb : b.monoB M = true)
    (s : HSt S) :
    Prog.Safe (memH ρ) (fun op s => op.CellMono M s) (fun _ _ => True)
      (P.callProg ρ started ι xs vs b) s := by
  unfold Pkg.callProg
  refine Prog.Safe.bind _ _ _ (mid := fun _ _ => True) ?_
    fun _ _ _ => ⟨trivial, fun r _ => Body.lower_cellMono ρ M ι b hb r.2⟩
  cases started
  · exact initFold_cellMono ρ M P.init s
  · trivial

/-- **A run of the call program of a body without writes to the cells `ws`** ends with the
cells `ws` at their values at the start. -/
theorem Pkg.callProg_cells (P : Pkg S Imp I) (ws : List CellId) (started : Bool) (ι : IdxEnv)
    (xs : List (Var × S.Ty)) (vs : List (Val S)) (b : Body S Imp)
    (hb : b.monoB (frozenSpec ws) = true) (s : HSt S) {y : Out S × HSt S}
    (hy : (Prog.run (memH ρ) (P.callProg ρ started ι xs vs b) s).Returns y) :
    ∀ c ∈ ws, y.2.1.cell c = s.1.cell c := fun c hc =>
  (Prog.run_memLe ρ _ s (P.callProg_cellMono ρ _ started ι xs vs b hb s) hy c hc).symm

/-- **A run of the call program of a body without events** adds no event. -/
theorem Pkg.callProg_noEvents (P : Pkg S Imp I) (started : Bool) (ι : IdxEnv)
    (xs : List (Var × S.Ty)) (vs : List (Val S)) (b : Body S Imp)
    (hev : ∀ e, b.hasEvent e = false) (m : Mem S) {y : Out S × HSt S}
    (hy : (Prog.run (memH ρ) (P.callProg ρ started ι xs vs b) (m, [])).Returns y) :
    y.2.2 = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun ev hmem => ?_
  exact Prog.run_noEv ρ ev.1 _ _ (P.callProg_noEv ρ ev.1 started ι xs vs b (hev ev.1) _)
    (by simp) hy ev hmem rfl

end Quiet

/-- **A body that writes none of the cells `ws` and executes no event keeps every invariant that
reads the memory only through the cells `ws`.** This is the obligation of `Pkg.queryBound_of_inv`
at such a body. -/
theorem Pkg.keepsInv_of_quiet (G : Game S I) (Inv : Mem S → List I.Ev → Prop)
    (ws : List CellId) (hInv : ∀ m m' log, (∀ c ∈ ws, m'.cell c = m.cell c) → Inv m log →
      Inv m' log)
    (st : DenSt S) (log : List I.Ev) (ι : IdxEnv) (xs : List (Var × S.Ty))
    (vs : List (Val S)) (b : Body S (ImpSig.empty S)) (hb : b.monoB (frozenSpec ws) = true)
    (hev : ∀ e, b.hasEvent e = false) (hI : Inv st.mem log) {y : Out S × HSt S}
    (hy : (Prog.run (memH ρ) (G.callProg ρ st.started ι xs vs b) (st.mem, [])).Returns y) :
    Inv y.2.1 (log ++ y.2.2.map fun ev => enc.ev ev.1 ev.2) := by
  rw [G.callProg_noEvents ρ st.started ι xs vs b hev st.mem hy, List.map_nil, List.append_nil]
  exact hInv _ _ _ (G.callProg_cells ρ ws st.started ι xs vs b hb _ hy) hI

/-- **A game none of whose bodies executes an event violates no query that the empty log
satisfies**, with probability `1`: the instance of `Pkg.queryBound_of_inv` at the invariant that
the log is empty. -/
theorem Pkg.queryBound_of_noEvent (G : Game S I) (φ : CvCorr I)
    (hG : ∀ e, G.hasEvent e = false) (hφ : φ.viol [] = false) :
    CvQueryBound (G.game ρ enc) φ fun _ _ => 0 := by
  refine G.queryBound_of_inv ρ enc φ (fun _ log => log = []) rfl ?_ fun _ _ h => h ▸ hφ
  intro st log o i a ι xs b hlog hi y hy
  rw [G.callProg_noEvents ρ st.started ι xs (enc.arg o a) b
    (fun e => Pkg.hasEvent_inst ρ (hG e) hi) st.mem hy, hlog]
  rfl

/-- A non-injective correspondence with arguments holds with probability `1` in a game without
events. -/
example (G : Game S I) (hG : ∀ e, G.hasEvent e = false) (dec : I.Ev → ArgEv S)
    (eEnd eBegin : S.EvName) {X : Type} (bindEnd : List (Val S) → Option X)
    (just : X → List (Val S) → Bool) :
    CvQueryBound (G.game ρ enc) (nonInjArgs dec eEnd eBegin bindEnd just) fun _ _ => 0 :=
  G.queryBound_of_noEvent ρ enc _ hG rfl

/-! ## The bound from an invariant of the state of the denotation -/

/-- **A query bounded by an invariant of the state of the denotation and the event log.** The
form of `Pkg.queryBound_of_inv` whose invariant also reads the availability of oracle sets and
whether the first activation has run: if `Inv` holds at the initial state and the empty log, is
kept by every run of the call program of every instance (the state after the call, and the log
extended by the events of the run), and excludes the violation of `φ`, then `φ` is violated with
probability `0` in the event view. -/
theorem Pkg.queryBound_of_invSt (G : Game S I) (φ : CvCorr I) (Inv : DenSt S → List I.Ev → Prop)
    (h0 : Inv G.initSt [])
    (hkeep : ∀ (st : DenSt S) (log : List I.Ev) (o : I.Orc) (i : I.Idx o) (a : I.Arg o)
      (ι : IdxEnv) (xs : List (Var × S.Ty)) (b : Body S (ImpSig.empty S)), Inv st log →
      G.inst? ρ st.avail o (enc.idx o i) = some (ι, xs, b) →
      ∀ y, (Prog.run (memH ρ) (G.callProg ρ st.started ι xs (enc.arg o a) b) (st.mem, [])).Returns
        y → Inv (st.after ι y.1.2 y.2.1) (log ++ y.2.2.map fun ev => enc.ev ev.1 ev.2))
    (hviol : ∀ st log, Inv st log → φ.viol log = false) :
    CvQueryBound (G.game ρ enc) φ fun _ _ => 0 := by
  intro ζ Z
  rw [CvGame.prBad_hidden]
  rw [prBad_congr_inv _ (fun c => Inv c.st.1 c.log) h0 ?hpres
    (bad' := fun _ => false) (fun c hc => by simp [hviol _ _ hc]) (hideEnv Z)]
  · grind only [prBad_false]
  case hpres =>
    intro cf a hcf q hq
    by_cases hb : (G.game ρ enc).blocked cf a = true
    · rw [sys_step_blocked _ cf a hb] at hq
      rw [← isOutcome_pure hq]
      exact hcf
    · rw [pGame_step_attach cf a (by simpa using hb)] at hq
      obtain ⟨x, -, hx⟩ := isOutcome_bind hq
      rw [← isOutcome_pure hx]
      obtain ⟨y, hy, hxy⟩ := (PMF.mem_support_map_iff _ _ _).1 x.2
      have hret := OracleAdv.returns_of_mem_support_run _ _ _ _ hy
      rw [← hxy]
      rcases y with ⟨⟨st', ret, evs⟩, u⟩
      simp only [CvGame.ans, CvGame.next]
      simp only [Pkg.den] at hret
      split at hret
      · obtain ⟨h1, h2⟩ := Prod.mk.inj ((OracleAdv.returns_ret_iff _ _).1 hret)
        obtain ⟨-, h3⟩ := Prod.mk.inj h2
        subst h1 h3
        simpa using hcf
      · rename_i ι xs b hi
        obtain ⟨r, hr1, hr2⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hret
        obtain ⟨h1, h2⟩ := Prod.mk.inj ((OracleAdv.returns_ret_iff _ _).1 hr2)
        obtain ⟨-, h3⟩ := Prod.mk.inj h2
        subst h1 h3
        exact hkeep cf.st.1 cf.log a.1 a.2.1 a.2.2 ι xs b hcf hi r hr1

/-! ## Runs of call programs and of lowered bodies -/

/-- A possible outcome of the run of a sequence is a possible outcome of the second program from
a possible outcome of the first. -/
theorem Prog.run_bind_returns {Imp : ImpSig S} {σ Q A α β : Type}
    (h : (op : CvOp S Imp) → σ → OracleAdv Q A (op.Res × σ)) (p : Prog S Imp α)
    (f : α → Prog S Imp β) (s : σ) {y : β × σ}
    (hy : (Prog.run h (PFunctor.FreeM.bind p f) s).Returns y) :
    ∃ x : α × σ, (Prog.run h p s).Returns x ∧ (Prog.run h (f x.1) x.2).Returns y := by
  induction p generalizing s with
  | pure a => exact ⟨(a, s), .ret _, hy⟩
  | liftBind op k ih =>
    obtain ⟨r, hr, hk⟩ := (OracleAdv.returns_bind_iff _ _ _).1 hy
    obtain ⟨x, hx, hfx⟩ := ih r.1 r.2 hk
    exact ⟨x, (OracleAdv.returns_bind_iff _ _ _).2 ⟨r, hr, hx⟩, hfx⟩

/-- The draws of the first activation change only arrays: they keep the cells, the tables and the
events. -/
theorem initFold_frame {Imp : ImpSig S} : ∀ (l : List (Var × S.Ty)) (s : HSt S),
    Prog.Safe (memH ρ) (fun _ _ => True)
      (fun _ s' => s'.1.cell = s.1.cell ∧ s'.1.tbl = s.1.tbl ∧ s'.2 = s.2)
      (initFold l (.pure ()) : Prog S Imp Unit) s
  | [], _ => ⟨rfl, rfl, rfl⟩
  | xt :: l, s => ⟨trivial, fun r hr => ⟨trivial, fun r' hr' => by
      have h1 := memH_sample_eq ρ hr
      have h2 := memH_write_eq ρ hr'
      refine Prog.Safe.mono (fun _ _ h => h) ?_ _ _ (initFold_frame l r'.2)
      intro _ s' hs
      rw [h2, h1] at hs
      simpa [Mem.write_tbl] using hs⟩⟩

/-- **A run of a call program from its starting memory**: the draws of the first activation
change only arrays, so a run of the call program is a run of the lowered body from a memory with
the cells and tables of the start, after the writes of the arguments, with the events of the
start. -/
theorem Pkg.callProg_returns {Imp : ImpSig S} (P : Pkg S Imp I) (started : Bool) (ι : IdxEnv)
    (xs : List (Var × S.Ty)) (vs : List (Val S)) (b : Body S Imp) (s : HSt S)
    {y : Out S × HSt S} (hy : (Prog.run (memH ρ) (P.callProg ρ started ι xs vs b) s).Returns y) :
    ∃ m : Mem S, m.cell = s.1.cell ∧ m.tbl = s.1.tbl ∧
      (Prog.run (memH ρ) (b.lower ρ ι)
        (m.write ι.vals ((xs.map Prod.fst).zip vs), s.2)).Returns y := by
  unfold Pkg.callProg at hy
  obtain ⟨⟨u, s₁⟩, h₁, h₂⟩ := Prog.run_bind_returns _ _ _ _ hy
  have hs₁ : s₁.1.cell = s.1.cell ∧ s₁.1.tbl = s.1.tbl ∧ s₁.2 = s.2 := by
    cases started
    · exact Prog.returns_of_safe _ s (initFold_frame ρ P.init s) h₁
    · obtain ⟨-, rfl⟩ := Prod.mk.inj ((OracleAdv.returns_ret_iff _ _).1 h₁)
      exact ⟨rfl, rfl, rfl⟩
  refine ⟨s₁.1, hs₁.1, hs₁.2.1, ?_⟩
  rw [← hs₁.2.2]
  exact h₂

/-! ### Runs of lowered bodies, one instruction at a time -/

section LowerRuns

variable {Imp : ImpSig S} (ι : IdxEnv) (mm : Mem S) (ev : List (S.EvName × List (Val S)))
  {y : Out S × HSt S}

/-- A run of a lowered `return` ends with its values at the state of the start. -/
theorem Body.lower_ret_returns (ms : List (Exp S)) (n : Site)
    (h : (Prog.run (memH ρ) ((Body.ret ms n : Body S Imp).lower ρ ι) (mm, ev)).Returns y) :
    y = ((.ret (Exp.evalList (mm.env ι) ms), some n), (mm, ev)) :=
  (OracleAdv.returns_ret_iff _ _).1 h

/-- A run of a lowered `yield` ends at the state of the start. -/
theorem Body.lower_yield_returns
    (h : (Prog.run (memH ρ) ((Body.yield : Body S Imp).lower ρ ι) (mm, ev)).Returns y) :
    y = ((.yield, none), (mm, ev)) :=
  (OracleAdv.returns_ret_iff _ _).1 h

/-- A run of a lowered draw is a run of its continuation after a write of a drawn value. -/
theorem Body.lower_sample_returns (x : Var) (t : S.Ty) (k : Body S Imp)
    (h : (Prog.run (memH ρ) ((Body.sample x t k).lower ρ ι) (mm, ev)).Returns y) :
    ∃ v : S.Car t, (Prog.run (memH ρ) (k.lower ρ ι)
      (mm.write ι.vals [(x, ⟨t, v⟩)], ev)).Returns y := by
  obtain ⟨v, -, hv⟩ := (OracleAdv.returns_rand_iff _ _ _).1 h
  exact ⟨v, hv⟩

/-- A run of a lowered assignment is a run of its continuation after the write. -/
theorem Body.lower_assign_returns (x : Var) (m : Exp S) (k : Body S Imp)
    (h : (Prog.run (memH ρ) ((Body.assign x m k).lower ρ ι) (mm, ev)).Returns y) :
    (Prog.run (memH ρ) (k.lower ρ ι)
      (mm.write ι.vals [(x, m.eval (mm.env ι))], ev)).Returns y :=
  h

/-- A run of a lowered write of a cell is a run of its continuation after the write. -/
theorem Body.lower_setCell_returns (c : CellId) (m : Exp S) (k : Body S Imp)
    (h : (Prog.run (memH ρ) ((Body.setCell c m k).lower ρ ι) (mm, ev)).Returns y) :
    (Prog.run (memH ρ) (k.lower ρ ι)
      ({ mm with cell := Function.update mm.cell c (m.eval (mm.env ι)) }, ev)).Returns y :=
  h

/-- A run of a lowered event is a run of its continuation with the event appended. -/
theorem Body.lower_event_returns (e : S.EvName) (ms : List (Exp S)) (k : Body S Imp)
    (h : (Prog.run (memH ρ) ((Body.event e ms k).lower ρ ι) (mm, ev)).Returns y) :
    (Prog.run (memH ρ) (k.lower ρ ι)
      (mm, ev ++ [(e, Exp.evalList (mm.env ι) ms)])).Returns y :=
  h

/-- A run of a lowered insertion is a run of its continuation with the entry appended. -/
theorem Body.lower_insert_returns (t : S.TblName) (ms : List (Exp S)) (k : Body S Imp)
    (h : (Prog.run (memH ρ) ((Body.insert t ms k).lower ρ ι) (mm, ev)).Returns y) :
    (Prog.run (memH ρ) (k.lower ρ ι)
      ({ mm with tbl := Function.update mm.tbl t (mm.tbl t ++
        [Exp.evalList (mm.env ι) ms]) }, ev)).Returns y :=
  h

/-- A run of a lowered test is a run of the branch its condition selects. -/
theorem Body.lower_ite_returns (c : Exp S) (k₁ k₂ : Body S Imp)
    (h : (Prog.run (memH ρ) ((Body.ite c k₁ k₂).lower ρ ι) (mm, ev)).Returns y) :
    (c.eval (mm.env ι) = S.boolVal true ∧
        (Prog.run (memH ρ) (k₁.lower ρ ι) (mm, ev)).Returns y) ∨
      (c.eval (mm.env ι) ≠ S.boolVal true ∧
        (Prog.run (memH ρ) (k₂.lower ρ ι) (mm, ev)).Returns y) := by
  have h' : (Prog.run (memH ρ) (if c.eval (mm.env ι) = S.boolVal true then k₁.lower ρ ι
      else k₂.lower ρ ι) (mm, ev)).Returns y := h
  split_ifs at h' with hc
  exacts [Or.inl ⟨hc, h'⟩, Or.inr ⟨hc, h'⟩]

/-- A run of a lowered `find` is a run of the branch of a chosen candidate after the writes of
its indices, or a run of the else branch. -/
theorem Body.lower_find_returns (bs : Branches S Imp) (k : Body S Imp)
    (h : (Prog.run (memH ρ) ((Body.find bs k).lower ρ ι) (mm, ev)).Returns y) :
    (∃ jv : ℕ × List ℕ, some jv ∈ (bs.query.dist ρ mm ι).support ∧
      (Prog.run (memH ρ) (Branches.lowerAt ρ ι bs jv.1)
        (mm.write ι.vals (findBind (bs.vars jv.1) jv.2), ev)).Returns y) ∨
      (Prog.run (memH ρ) (k.lower ρ ι) (mm, ev)).Returns y := by
  obtain ⟨o, ho, h⟩ := (OracleAdv.returns_rand_iff _ _ _).1 h
  cases o with
  | none => exact Or.inr h
  | some jv => exact Or.inl ⟨jv, ho, h⟩

/-- `Body.lower_assign_returns` with the assigned value named. -/
theorem Body.lower_assign_val (x : Var) (m : Exp S) (k : Body S Imp)
    (h : (Prog.run (memH ρ) ((Body.assign x m k).lower ρ ι) (mm, ev)).Returns y) :
    ∃ v, v = m.eval (mm.env ι) ∧
      (Prog.run (memH ρ) (k.lower ρ ι) (mm.write ι.vals [(x, v)], ev)).Returns y :=
  ⟨_, rfl, h⟩

/-- `Body.lower_setCell_returns` with the written value named. -/
theorem Body.lower_setCell_val (c : CellId) (m : Exp S) (k : Body S Imp)
    (h : (Prog.run (memH ρ) ((Body.setCell c m k).lower ρ ι) (mm, ev)).Returns y) :
    ∃ v, v = m.eval (mm.env ι) ∧ (Prog.run (memH ρ) (k.lower ρ ι)
      ({ mm with cell := Function.update mm.cell c v }, ev)).Returns y :=
  ⟨_, rfl, h⟩

/-- `Body.lower_event_returns` with the values of the event named. -/
theorem Body.lower_event_val (e : S.EvName) (ms : List (Exp S)) (k : Body S Imp)
    (h : (Prog.run (memH ρ) ((Body.event e ms k).lower ρ ι) (mm, ev)).Returns y) :
    ∃ vs, vs = Exp.evalList (mm.env ι) ms ∧
      (Prog.run (memH ρ) (k.lower ρ ι) (mm, ev ++ [(e, vs)])).Returns y :=
  ⟨_, rfl, h⟩

/-- A candidate chosen by a `find` with a single index variable bounded by the parameter `p` is
an index below `ρ p`. -/
theorem FindQ.lt_of_mem_support_single (q : FindQ S) (m : Mem S) (jv : ℕ × List ℕ)
    (h : some jv ∈ (q.dist ρ m ι).support) (u : Var) (p : ParamId)
    (hq : ∀ br, q[jv.1]? = some br → br.1 = [(u, p)]) :
    ∃ v < ρ p, jv.2 = [v] := by
  unfold FindQ.dist at h
  rw [PMF.support_map] at h
  obtain ⟨o, -, he⟩ := h
  cases o with
  | none => cases he
  | some k =>
    simp only [Option.map_some, Option.some.injEq] at he
    have hmem : jv ∈ q.cands ρ := he ▸ List.getElem_mem _
    simp only [FindQ.cands, List.mem_flatMap, List.mem_map] at hmem
    obtain ⟨⟨br, j⟩, hbj, vs, hvs, rfl⟩ := hmem
    have h' := List.mem_zipIdx_iff_getElem?.1 hbj
    rw [hq br h'] at hvs
    simpa [tuples] using hvs

end LowerRuns

/-- **A body that writes none of the cells `ws` and executes none of the events `es` keeps every
invariant that reads the memory only through the cells `ws` and is kept by the events of other
names.** -/
theorem keepsInv_of_quietOn (G : Game S I) (Inv : Mem S → List I.Ev → Prop) (ws : List CellId)
    (es : List S.EvName)
    (hInv : ∀ (m m' : Mem S) (log : List I.Ev) (evs : List (S.EvName × List (Val S))),
      (∀ c ∈ ws, m'.cell c = m.cell c) → (∀ ev ∈ evs, ev.1 ∉ es) → Inv m log →
        Inv m' (log ++ evs.map fun ev => enc.ev ev.1 ev.2))
    (st : DenSt S) (log : List I.Ev) (ι : IdxEnv) (xs : List (Var × S.Ty))
    (vs : List (Val S)) (b : Body S (ImpSig.empty S)) (hb : b.monoB (frozenSpec ws) = true)
    (hev : ∀ e ∈ es, b.hasEvent e = false) (hI : Inv st.mem log) {y : Out S × HSt S}
    (hy : (Prog.run (memH ρ) (G.callProg ρ st.started ι xs vs b) (st.mem, [])).Returns y) :
    Inv y.2.1 (log ++ y.2.2.map fun ev => enc.ev ev.1 ev.2) := by
  refine hInv _ _ _ _ (G.callProg_cells ρ ws st.started ι xs vs b hb _ hy) ?_ hI
  intro ev hmem hes
  exact Prog.run_noEv ρ ev.1 _ _ (G.callProg_noEv ρ ev.1 st.started ι xs vs b (hev _ hes) _)
    (by simp) hy ev hmem rfl

end CatCrypt.GameLang
