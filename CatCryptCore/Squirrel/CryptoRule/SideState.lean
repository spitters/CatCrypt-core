/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.CryptoRule.SideMap
public import CatCryptCore.GameLang.GuardFilter

/-!
# Slot specifications with game state

The replicated package of a slot specification answers every call within the call bound of its
oracle from a reachable state, whether or not the condition of the slot holds: the answer is the
list of values returned by the deterministic run of the slot's body (`SlotSpec.callAns`), which
is the one-element list of the template under the user precondition (`SlotSpec.callAns_of_preU`)
and the empty list when the condition fails (`SlotSpec.callAns_of_cond_ne`), and the state moves
to `SlotSpec.next` (`SlotSpec.repl_oracle_call`). A call changes the cells only by the writes of
the slot, evaluated in order (`SlotSpec.writeMem`), and only when the condition holds; it keeps
the reachability facts (`SlotSpec.reach_next_of_lt`).

A keyed game whose state is read off the cells by a map `σ` under an invariant, and which answers
every call within the bound as the package does, accepts every adversary whose queries are calls
within the call bounds as the replication does (`SlotSpec.accept_repl_stateMap`). When the
condition of a call is a guard on an abstraction of the cells, a keyed game that answers only the
calls whose condition holds is seen through the guard filter `OProt.guardFilter`, which answers
the other calls with no value (`SlotSpec.accept_repl_guard`).

## Main results

* `SlotSpec.writeMem`, `SlotSpec.detRun_body_eq` — the deterministic run of the body of a slot in
  either branch of its condition.
* `SlotSpec.callAns`, `SlotSpec.repl_oracle_call`, `SlotSpec.callAns_of_preU`,
  `SlotSpec.callAns_of_cond_ne` — one call of the replicated package.
* `SlotSpec.cellsOf`, `SlotSpec.cellsOf_init`, `SlotSpec.cellsOf_next_of_cond`,
  `SlotSpec.cellsOf_next_of_cond_ne`, `SlotSpec.reach_next_of_lt` — cells and reachability after a
  call.
* `SlotSpec.accept_repl_stateMap` — the replication as a stateful keyed game.
* `SlotSpec.accept_repl_guard` — the replication as a keyed game behind a guard filter.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.GameLang CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent

variable {N : NameSig} {F : FunSig N}

namespace SlotSpec

/-! ### The body of a slot in either branch -/

section Body

variable {X : SqExt N F} {Orc : Type} {arity : Orc → ℕ} {Ix : Orc → Type}
  (T : SlotSpec X Orc arity Ix)

/-- The memory after the cell writes `ws` from `M` at the indices `ι`: each write updates its cell
to the value of its expression at the memory after the earlier writes. -/
noncomputable def writeMem (ι : IdxEnv) :
    List (CellId × Exp (sqSigX N F X)) → Mem (sqSigX N F X) → Mem (sqSigX N F X)
  | [], M => M
  | w :: ws, M => writeMem ι ws { M with cell := Function.update M.cell w.1 (w.2.eval (M.env ι)) }

/-- Cell writes keep the arrays. -/
theorem writeMem_arr (ι : IdxEnv) :
    ∀ (ws : List (CellId × Exp (sqSigX N F X))) (M : Mem (sqSigX N F X)),
      (writeMem ι ws M).arr = M.arr
  | [], _ => rfl
  | _ :: ws, _ => writeMem_arr ι ws _

/-- The deterministic run of cell writes and a `return`: the return at the memory after the
writes. -/
theorem detRun_setCells_eq (ρ : ParamVal) (ι : IdxEnv) (ms : List (Exp (sqSigX N F X)))
    (n : Site) :
    ∀ (ws : List (CellId × Exp (sqSigX N F X))) (M : Mem (sqSigX N F X))
      (ev : List ((sqSigX N F X).EvName × List (Val (sqSigX N F X)))),
      (setCells ws (.ret ms n)).detRun ρ ι (M, ev) =
        some ((.ret (ms.map fun m => m.eval ((writeMem ι ws M).env ι)), some n),
          (writeMem ι ws M, ev))
  | [], M, ev => Body.detRun_ret ρ ι ms n (M, ev)
  | w :: ws, M, ev =>
    (Body.detRun_setCell ρ ι w.1 w.2 _ (M, ev)).trans (detRun_setCells_eq ρ ι ms n ws _ ev)

/-- The memory after the body of a slot: the memory after the cell writes when the condition
holds, the memory itself otherwise. -/
noncomputable def bodyMem (o : Orc) (ix : Ix o) (ι : IdxEnv) (M : Mem (sqSigX N F X)) :
    Mem (sqSigX N F X) :=
  if (T.cond o ix).eval (M.env ι) = (sqSigX N F X).boolVal true then
    writeMem ι (T.writes o ix) M else M

/-- The values returned by the body of a slot: the returned term at the memory after the cell
writes when the condition holds, no value otherwise. -/
noncomputable def bodyVals (o : Orc) (ix : Ix o) (ι : IdxEnv) (M : Mem (sqSigX N F X)) :
    List (Val (sqSigX N F X)) :=
  if (T.cond o ix).eval (M.env ι) = (sqSigX N F X).boolVal true then
    [(T.ret o ix).eval ((writeMem ι (T.writes o ix) M).env ι)] else []

/-- **The deterministic run of the body of a slot** in either branch of its condition. -/
theorem detRun_body_eq (ρ : ParamVal) (o : Orc) (ix : Ix o) (ι : IdxEnv) (M : Mem (sqSigX N F X))
    (ev : List ((sqSigX N F X).EvName × List (Val (sqSigX N F X)))) :
    (T.body o ix).detRun ρ ι (M, ev) =
      some ((.ret (T.bodyVals o ix ι M), some 0), (T.bodyMem o ix ι M, ev)) := by
  rw [body, Body.detRun_ite]
  by_cases hc : (T.cond o ix).eval (M.env ι) = (sqSigX N F X).boolVal true
  · simp only [hc, ↓reduceIte, detRun_setCells_eq, bodyVals, bodyMem, List.map_cons,
      List.map_nil]
  · simp only [hc, ↓reduceIte, Body.detRun_ret, bodyVals, bodyMem, List.map_nil]

/-- The body of a slot keeps the arrays. -/
theorem bodyMem_arr (o : Orc) (ix : Ix o) (ι : IdxEnv) (M : Mem (sqSigX N F X)) :
    (T.bodyMem o ix ι M).arr = M.arr := by
  unfold bodyMem
  split
  · exact writeMem_arr ι _ M
  · rfl

/-- The memory of a call has the cells of the state. -/
theorem callMem_cell (k : TKey (sqSigX N F X) (nameKeys X 0 T.names)) (st : DenSt (sqSigX N F X))
    (n : ℕ) {o : Orc} (args : Fin (arity o) → SqMsg F) :
    (T.callMem k st n args).cell = st.mem.cell := by
  unfold callMem DenSt.fixKey
  rw [Mem.write_cell]
  split
  · rfl
  · exact Mem.write_cell _ _ _

end Body

/-! ### One call in either branch -/

variable {X : SqExt N F} {Orc : Type} {arity : Orc → ℕ} {Ix : Orc → Type}
  [DecidableEq Orc] [∀ o, DecidableEq (Ix o)]
  (T : SlotSpec X Orc arity Ix) (ρ : ParamVal) (nq : ((o : Orc) × Ix o) → ParamId)

/-- The cells of a state of the replicated package. -/
def cellsOf (s : T.St ρ nq) : CellId → Val (sqSigX N F X) := s.2.st.1.mem.cell

/-- **The answer of a call**: the values returned by the deterministic run of the slot's body at
the memory of the call. -/
noncomputable def callAns (k : TKey (sqSigX N F X) (nameKeys X 0 T.names)) (s : T.St ρ nq)
    (o : Orc) (ix : Ix o) (args : Fin (arity o) → SqMsg F) : List (Val (sqSigX N F X)) :=
  T.bodyVals o ix [(0, s.1 ⟨o, ix⟩)] (T.callMem k s.2.st.1 (s.1 ⟨o, ix⟩) args)

/-- **One call within the bound from a reachable state**, in either branch of the condition: the
call answers `callAns` and moves to `next`. -/
theorem repl_oracle_call (hρ : ∀ op, T.q op.1 ≤ ρ (nq op))
    (k : TKey (sqSigX N F X) (nameKeys X 0 T.names)) (s : T.St ρ nq) (o : Orc) (ix : Ix o)
    (args : Fin (arity o) → SqMsg F) (hR : T.Reach ρ nq k s) (hlt : s.1 ⟨o, ix⟩ < T.q o) :
    ((T.pkg nq).repl ρ []).oracle k s (⟨o, ix⟩, argVals X args) =
      PMF.pure (T.callAns ρ nq k s o ix args, T.next ρ nq k s o ix args) := by
  obtain ⟨cnt, c⟩ := s
  obtain ⟨hst, hR1, hav, -⟩ := hR
  dsimp only at hlt hst hR1 hav
  let op : (o : Orc) × Ix o := ⟨o, ix⟩
  have hused : c.used op ⟨cnt op, hlt⟩ = false :=
    Bool.eq_false_iff.2 fun hu => absurd (hR1 _ _ hu) (lt_irrefl _)
  let a : CvCall (slotIface (sqSigX N F X) ((o : Orc) × Ix o) T.grade) :=
    ⟨op, ⟨cnt op, hlt⟩, argVals X args⟩
  have hv : cnt op < ρ (nq op) := lt_of_lt_of_le hlt (hρ op)
  have hi := T.pkg_inst? ρ nq c.st.1.avail hav op (cnt op) hv
  have hb : ((T.pkg nq).game ρ (slotEnc _ _ T.grade)).blocked c a = false := by
    have hg := T.pkg_guardOk ρ nq c.st.1.mem c.st.1.avail hav op (cnt op) hv
    simpa [CvGame.blocked, Pkg.den, hst, a, hi, hg, slotEnc] using hused
  have hgr : cnt op < T.grade op := hlt
  have hrepl : ((T.pkg nq).repl ρ []).oracle k (cnt, c) (op, argVals X args) =
      (((T.pkg nq).keyedGame ρ (slotEnc _ _ T.grade)).oracle k c a).map fun z =>
        (numDecode [] z.1, (Function.update cnt op (cnt op + 1), z.2)) := by
    simp only [Pkg.repl, KeyedGame.over, OracleAdv.simOracle, OProt.impl, OProt.number, hgr,
      ↓reduceDIte, OracleAdv.bind]
    exact (PMF.bind_bind _ _ _).trans
      ((congrArg _ (funext fun z => PMF.pure_bind _ _)).trans rfl)
  have hdet := T.detRun_body_eq ρ o ix [(0, cnt ⟨o, ix⟩)]
    (T.callMem k c.st.1 (cnt ⟨o, ix⟩) args) []
  have hrun := Body.run_lower_of_detRun ρ (noOracle Unit) [(0, cnt ⟨o, ix⟩)] (T.body o ix) _ _ ()
    hdet
  rw [hrepl, Pkg.keyedOracle_unblocked ρ _ _ k c a hb hi]
  unfold runL
  erw [hrun]
  erw [PMF.pure_map, PMF.pure_map]
  refine congrArg PMF.pure (Prod.ext ?_ ?_)
  · simp only [Pkg.ansOf, CvGame.ans, CvGame.out, Prod.swap, numDecode, CvRet.map, slotEnc,
      callAns]
  · simp only [next, hlt, ↓reduceDIte, hdet]
    rfl

/-- Under the reachability facts and the user precondition at the key of `ν`, a call answers the
one-element list of the template at `ν`. -/
theorem callAns_of_preU (ν : NameVal N) (s : T.St ρ nq) (o : Orc) (ix : Ix o)
    (args : Fin (arity o) → SqMsg F) (hR : T.Reach ρ nq (T.lens.get ν) s)
    (hU : T.preU ρ nq (T.lens.get ν) s o ix args) :
    T.callAns ρ nq (T.lens.get ν) s o ix args = [msgVal ((T.tmpl o ix).eval ν .empty args)] := by
  obtain ⟨hok, hc⟩ := hU
  have hkey := hR.2.2.2
  unfold callAns bodyVals
  simp only [hc, ↓reduceIte]
  refine congrArg (fun v => [v]) (T.ret_eval o ix ν args _ (s.1 ⟨o, ix⟩) hok (fun j => ?_)
    (fun j => ?_))
  · rw [writeMem_arr]
    exact (T.callMem_key _ _ _ args j).trans ((hkey j).trans (T.keyMem_arr ν j))
  · rw [writeMem_arr]
    exact T.callMem_arg _ _ _ args j

/-- A call whose condition fails answers no value. -/
theorem callAns_of_cond_ne (k : TKey (sqSigX N F X) (nameKeys X 0 T.names)) (s : T.St ρ nq)
    (o : Orc) (ix : Ix o) (args : Fin (arity o) → SqMsg F)
    (hc : (T.cond o ix).eval ((T.callMem k s.2.st.1 (s.1 ⟨o, ix⟩) args).env [(0, s.1 ⟨o, ix⟩)]) ≠
      (sqSigX N F X).boolVal true) :
    T.callAns ρ nq k s o ix args = [] := by
  unfold callAns bodyVals
  simp only [hc, ↓reduceIte]

/-! ### Cells and reachability after a call -/

/-- The cells of the initial state are the initial cells of the package. -/
theorem cellsOf_init : T.cellsOf ρ nq ((T.pkg nq).repl ρ []).init = (T.pkg nq).initMem.cell :=
  rfl

/-- The state after a call within the bound: the counter of the slot incremented and the memory
after the body. -/
theorem next_of_lt (k : TKey (sqSigX N F X) (nameKeys X 0 T.names)) (s : T.St ρ nq) (o : Orc)
    (ix : Ix o) (args : Fin (arity o) → SqMsg F) (hlt : s.1 ⟨o, ix⟩ < T.q o) :
    (T.next ρ nq k s o ix args).1 = Function.update s.1 ⟨o, ix⟩ (s.1 ⟨o, ix⟩ + 1) ∧
      T.cellsOf ρ nq (T.next ρ nq k s o ix args) =
        (T.bodyMem o ix [(0, s.1 ⟨o, ix⟩)] (T.callMem k s.2.st.1 (s.1 ⟨o, ix⟩) args)).cell := by
  have hdet := T.detRun_body_eq ρ o ix [(0, s.1 ⟨o, ix⟩)]
    (T.callMem k s.2.st.1 (s.1 ⟨o, ix⟩) args) []
  simp only [next, hlt, ↓reduceDIte, hdet]
  exact ⟨trivial, rfl⟩

/-- A call whose condition fails keeps the cells. -/
theorem cellsOf_next_of_cond_ne (k : TKey (sqSigX N F X) (nameKeys X 0 T.names)) (s : T.St ρ nq)
    (o : Orc) (ix : Ix o) (args : Fin (arity o) → SqMsg F)
    (hc : (T.cond o ix).eval ((T.callMem k s.2.st.1 (s.1 ⟨o, ix⟩) args).env [(0, s.1 ⟨o, ix⟩)]) ≠
      (sqSigX N F X).boolVal true) :
    T.cellsOf ρ nq (T.next ρ nq k s o ix args) = T.cellsOf ρ nq s := by
  by_cases hlt : s.1 ⟨o, ix⟩ < T.q o
  · rw [(T.next_of_lt ρ nq k s o ix args hlt).2]
    simp only [bodyMem, hc, ↓reduceIte]
    exact T.callMem_cell k s.2.st.1 _ args
  · simp only [next, hlt, ↓reduceDIte]

/-- A call within the bound whose condition holds sets the cells to those after the writes of the
slot at the memory of the call. -/
theorem cellsOf_next_of_cond (k : TKey (sqSigX N F X) (nameKeys X 0 T.names)) (s : T.St ρ nq)
    (o : Orc) (ix : Ix o) (args : Fin (arity o) → SqMsg F) (hlt : s.1 ⟨o, ix⟩ < T.q o)
    (hc : (T.cond o ix).eval ((T.callMem k s.2.st.1 (s.1 ⟨o, ix⟩) args).env [(0, s.1 ⟨o, ix⟩)]) =
      (sqSigX N F X).boolVal true) :
    T.cellsOf ρ nq (T.next ρ nq k s o ix args) =
      (writeMem [(0, s.1 ⟨o, ix⟩)] (T.writes o ix)
        (T.callMem k s.2.st.1 (s.1 ⟨o, ix⟩) args)).cell := by
  rw [(T.next_of_lt ρ nq k s o ix args hlt).2]
  simp only [bodyMem, hc, ↓reduceIte]

/-- **A call within the bound keeps the reachability facts**, in either branch of the
condition. -/
theorem reach_next_of_lt (k : TKey (sqSigX N F X) (nameKeys X 0 T.names)) (s : T.St ρ nq)
    (o : Orc) (ix : Ix o) (args : Fin (arity o) → SqMsg F) (hR : T.Reach ρ nq k s)
    (hlt : s.1 ⟨o, ix⟩ < T.q o) : T.Reach ρ nq k (T.next ρ nq k s o ix args) := by
  obtain ⟨cnt, c⟩ := s
  obtain ⟨hst, hR1, hav, hkey⟩ := hR
  dsimp only at hlt hst hR1 hav hkey
  have hdet := T.detRun_body_eq ρ o ix [(0, cnt ⟨o, ix⟩)]
    (T.callMem k c.st.1 (cnt ⟨o, ix⟩) args) []
  simp only [next, hlt, ↓reduceDIte, hdet]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Pkg.ansOf, CvGame.ans, CvGame.next, hst, CvRet.isAbort, CvRet.map]
  · intro op j hj
    simp only [Pkg.ansOf, CvGame.ans, CvGame.next] at hj ⊢
    by_cases hop : op = ⟨o, ix⟩
    · subst hop
      simp only [Function.update_self] at hj ⊢
      by_cases hjj : j = ⟨cnt ⟨o, ix⟩, hlt⟩
      · subst hjj
        simp
      · rw [Function.update_of_ne hjj] at hj
        have := hR1 _ j hj
        omega
    · rw [Function.update_of_ne hop] at hj ⊢
      exact hR1 op j hj
  · simp only [Pkg.ansOf, CvGame.ans, CvGame.next, DenSt.after]
    rw [Function.update_of_ne (by simp)]
    exact (congrFun (congrFun (DenSt.fixKey_avail _ _ _) none) []).trans hav
  · intro y
    simp only [Pkg.ansOf, CvGame.ans, CvGame.next, DenSt.after, DenSt.fixKey]
    simp only [↓reduceIte]
    rw [bodyMem_arr]
    exact (T.callMem_key k c.st.1 _ args y).trans (hkey y)

/-! ### Route A: the replication as a stateful keyed game -/

/-- **The replication as a stateful keyed game.** Let `σ` read the state of `K'` off the cells
under the invariant `J`, and let every call within the bound from a reachable state of the
invariant be answered by `K'` at the decoded query with the encoded answer `callAns` and the
state of the cells after the call. Then the replication accepts every adversary whose queries are
calls within the call bounds as `K'` accepts it with decoded queries and encoded answers. -/
theorem accept_repl_stateMap (hρ : ∀ op, T.q op.1 ≤ ρ (nq op))
    {Q' A' : Type} (K' : KeyedGame Q' A')
    (κ : TKey (sqSigX N F X) (nameKeys X 0 T.names) → K'.Key)
    (hκ : K'.keyDist = (tkeyDist (nameKeys X 0 T.names)).map κ)
    (dec : ((o : Orc) × Ix o) × List (Val (sqSigX N F X)) → Q')
    (enc : A' → List (Val (sqSigX N F X)))
    (σ : TKey (sqSigX N F X) (nameKeys X 0 T.names) → (CellId → Val (sqSigX N F X)) → K'.State)
    (J : TKey (sqSigX N F X) (nameKeys X 0 T.names) → (CellId → Val (sqSigX N F X)) → Prop)
    (hinit : ∀ k, J k (T.pkg nq).initMem.cell ∧ σ k (T.pkg nq).initMem.cell = K'.init)
    (hstep : ∀ k (s : T.St ρ nq) o ix args, T.Reach ρ nq k s → J k (T.cellsOf ρ nq s) →
      s.1 ⟨o, ix⟩ < T.q o →
      (K'.oracle (κ k) (σ k (T.cellsOf ρ nq s)) (dec (⟨o, ix⟩, argVals X args))).map
          (Prod.map enc id) =
        PMF.pure (T.callAns ρ nq k s o ix args,
          σ k (T.cellsOf ρ nq (T.next ρ nq k s o ix args))) ∧
      J k (T.cellsOf ρ nq (T.next ρ nq k s o ix args)))
    (B : OracleAdv (((o : Orc) × Ix o) × List (Val (sqSigX N F X)))
      (List (Val (sqSigX N F X))) Bool)
    (hB : B.IsSlotBound (wfSlot X arity) (wfBudget T.grade)) :
    ((T.pkg nq).repl ρ []).accept B = K'.accept (OracleAdv.mapQueryAnswer dec enc B) := by
  unfold KeyedGame.accept
  rw [hκ, PMF.bind_map]
  congr 2
  funext k
  change _ = PMF.map Prod.fst (OracleAdv.run (K'.oracle (κ k))
    (OracleAdv.mapQueryAnswer dec enc B) K'.init)
  rw [OracleAdv.run_mapQueryAnswer]
  let Inv : (Option ((o : Orc) × Ix o) → ℕ) → T.St ρ nq → Prop := fun r s =>
    r none = 0 ∧ (∀ op, s.1 op + r (some op) ≤ T.q op.1) ∧ T.Reach ρ nq k s ∧
      J k (T.cellsOf ρ nq s)
  have hcall : ∀ r s d, Inv r s → 0 < r (wfSlot X arity d) →
      ∃ (o : Orc) (ix : Ix o) (args : Fin (arity o) → SqMsg F),
        d = (⟨o, ix⟩, argVals X args) ∧ 0 < r (some ⟨o, ix⟩) ∧ s.1 ⟨o, ix⟩ < T.q o := by
    intro r s d hs hpos
    cases hw : wfSlot X arity d with
    | none => rw [hw, hs.1] at hpos; omega
    | some op =>
      obtain ⟨args, rfl⟩ := eq_of_wfSlot_eq_some X arity hw
      rw [hw] at hpos
      have h1 := hs.2.1 op
      exact ⟨op.1, op.2, args, rfl, hpos, by grind⟩
  have h := OracleAdv.run_map_state_budget (wfSlot X arity)
    (((T.pkg nq).repl ρ []).oracle k)
    (fun t d => (K'.oracle (κ k) t (dec d)).map fun x => (enc x.1, x.2))
    (fun s => σ k (T.cellsOf ρ nq s)) Inv ?hstep ?hpres B (wfBudget T.grade)
    ((T.pkg nq).repl ρ []).init hB
    ⟨rfl, fun op => by change 0 + T.q op.1 ≤ T.q op.1; omega, T.reach_init ρ nq _,
      (hinit k).1⟩
  · have h0 : σ k (T.cellsOf ρ nq ((T.pkg nq).repl ρ []).init) = K'.init := (hinit k).2
    rw [h0] at h
    rw [← h, PMF.map_comp]
    rfl
  case hstep =>
    intro r s d hs hpos
    obtain ⟨o, ix, args, rfl, -, hlt⟩ := hcall r s d hs hpos
    rw [T.repl_oracle_call ρ nq hρ k s o ix args hs.2.2.1 hlt, PMF.pure_map]
    exact ((hstep k s o ix args hs.2.2.1 hs.2.2.2 hlt).1).symm
  case hpres =>
    intro r s d hs hpos z hz
    obtain ⟨o, ix, args, rfl, hpos', hlt⟩ := hcall r s d hs hpos
    rw [T.repl_oracle_call ρ nq hρ k s o ix args hs.2.2.1 hlt, PMF.support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    rw [wfSlot_argVals]
    have hnext := (T.next_of_lt ρ nq k s o ix args hlt).1
    refine ⟨by simp [hs.1], fun op => ?_, T.reach_next_of_lt ρ nq k s o ix args hs.2.2.1 hlt,
      (hstep k s o ix args hs.2.2.1 hs.2.2.2 hlt).2⟩
    rw [hnext]
    have h1 := hs.2.1 op
    by_cases hop : op = ⟨o, ix⟩
    · subst hop
      simp only [Function.update_self] at h1 hpos' ⊢
      omega
    · simp only [Function.update_of_ne hop]
      grind

/-! ### Route B: the replication behind a guard filter -/

/-- The relabelling by the identities is the adversary itself. -/
private theorem mapQueryAnswer_id_self {D R α : Type} (B : OracleAdv D R α) :
    OracleAdv.mapQueryAnswer id id B = B := by
  induction B with
  | ret a => rfl
  | rand p k ih => simp only [OracleAdv.mapQueryAnswer, ih]
  | query d k ih => simp only [OracleAdv.mapQueryAnswer, id, ih]

/-- **The replication behind a guard filter.** With every argument admitted, let the condition
of a call hold exactly when the guard `g` holds at the abstraction `π` of the cells, let `u` give
the abstraction after an answered call, and let `K'` answer every answered call with the encoded
template. Then the replication accepts every adversary whose queries are calls within the call
bounds as `K'` accepts the guard filter's reduction of it. -/
theorem accept_repl_guard (hρ : ∀ op, T.q op.1 ≤ ρ (nq op))
    (hok : ∀ o ix args, T.argOk o ix args)
    {Φ Q' A' : Type} (K' : KeyedGame Q' A')
    (κ : TKey (sqSigX N F X) (nameKeys X 0 T.names) → K'.Key)
    (hκ : K'.keyDist = (tkeyDist (nameKeys X 0 T.names)).map κ)
    (dec : ((o : Orc) × Ix o) × List (Val (sqSigX N F X)) → Q') (enc : A' → SqMsg F)
    (π : (CellId → Val (sqSigX N F X)) → Φ)
    (g : Φ → ((o : Orc) × Ix o) × List (Val (sqSigX N F X)) → Bool)
    (u : Φ → ((o : Orc) × Ix o) × List (Val (sqSigX N F X)) → Φ)
    (σ : TKey (sqSigX N F X) (nameKeys X 0 T.names) → (CellId → Val (sqSigX N F X)) → K'.State)
    (J : TKey (sqSigX N F X) (nameKeys X 0 T.names) → (CellId → Val (sqSigX N F X)) → Prop)
    (hinit : ∀ k, J k (T.pkg nq).initMem.cell ∧ σ k (T.pkg nq).initMem.cell = K'.init)
    (hg : ∀ k (s : T.St ρ nq) (o : Orc) (ix : Ix o) (args : Fin (arity o) → SqMsg F),
      T.Reach ρ nq k s → J k (T.cellsOf ρ nq s) → s.1 ⟨o, ix⟩ < T.q o →
      ((T.cond o ix).eval ((T.callMem k s.2.st.1 (s.1 ⟨o, ix⟩) args).env [(0, s.1 ⟨o, ix⟩)]) =
          (sqSigX N F X).boolVal true ↔
        g (π (T.cellsOf ρ nq s)) (⟨o, ix⟩, argVals X args) = true))
    (hu : ∀ k (s : T.St ρ nq) o ix args, T.Reach ρ nq k s → J k (T.cellsOf ρ nq s) →
      T.pre ρ nq k s o ix args →
      π (T.cellsOf ρ nq (T.next ρ nq k s o ix args)) =
        u (π (T.cellsOf ρ nq s)) (⟨o, ix⟩, argVals X args))
    (hstep : ∀ ν (s : T.St ρ nq) o ix args, T.Reach ρ nq (T.lens.get ν) s →
      J (T.lens.get ν) (T.cellsOf ρ nq s) → T.pre ρ nq (T.lens.get ν) s o ix args →
      (K'.oracle (κ (T.lens.get ν)) (σ (T.lens.get ν) (T.cellsOf ρ nq s))
          (dec (⟨o, ix⟩, argVals X args))).map (Prod.map enc id) =
        PMF.pure ((T.tmpl o ix).eval ν .empty args,
          σ (T.lens.get ν) (T.cellsOf ρ nq (T.next ρ nq (T.lens.get ν) s o ix args))) ∧
      J (T.lens.get ν) (T.cellsOf ρ nq (T.next ρ nq (T.lens.get ν) s o ix args)))
    (B : OracleAdv (((o : Orc) × Ix o) × List (Val (sqSigX N F X)))
      (List (Val (sqSigX N F X))) Bool)
    (hB : B.IsSlotBound (wfSlot X arity) (wfBudget T.grade)) :
    ((T.pkg nq).repl ρ []).accept B =
      K'.accept ((OProt.guardFilter (π (T.pkg nq).initMem.cell) g u [] dec
        (fun a => [msgVal (enc a)])).simRed B) := by
  let R := OProt.guardFilter (π (T.pkg nq).initMem.cell) g u [] dec
    (fun a => [msgVal (X := X) (enc a)])
  have h := T.accept_repl_stateMap ρ nq hρ (K'.over R) κ hκ id id
    (fun k c => (π c, σ k c)) J (fun k => ⟨(hinit k).1, Prod.ext rfl (hinit k).2⟩) ?_ B hB
  · rw [h, mapQueryAnswer_id_self, KeyedGame.accept_over]
  intro k s o ix args hR hJ hlt
  obtain ⟨ν, rfl⟩ : ∃ ν, T.lens.get ν = k :=
    ⟨T.lens.set (fun _ _ => Classical.arbitrary _) k, T.lens.get_set _ _⟩
  cases hgx : g (π (T.cellsOf ρ nq s)) (⟨o, ix⟩, argVals X args) with
  | true =>
    have hc := (hg _ s o ix args hR hJ hlt).2 hgx
    have hpre := T.pre_of_preU ρ nq _ s o ix args hR hlt ⟨hok o ix args, hc⟩
    obtain ⟨hm, hJ'⟩ := hstep ν s o ix args hR hJ hpre
    refine ⟨?_, hJ'⟩
    have hpos := OProt.simOracle_guardFilter_pos (π (T.pkg nq).initMem.cell) g u [] dec
      (fun a => [msgVal (X := X) (enc a)]) (K'.oracle (κ (T.lens.get ν)))
      (π (T.cellsOf ρ nq s)) (σ (T.lens.get ν) (T.cellsOf ρ nq s)) (⟨o, ix⟩, argVals X args) hgx
    refine (congrArg (PMF.map (Prod.map id id)) hpos).trans ?_
    rw [PMF.map_comp, T.callAns_of_preU ρ nq ν s o ix args hR ⟨hok o ix args, hc⟩,
      hu _ s o ix args hR hJ hpre]
    have hm2 := congrArg (PMF.map fun p : SqMsg F × K'.State =>
      ([msgVal (X := X) p.1], (u (π (T.cellsOf ρ nq s)) (⟨o, ix⟩, argVals X args), p.2))) hm
    rw [PMF.map_comp, PMF.pure_map] at hm2
    exact hm2
  | false =>
    have hc : (T.cond o ix).eval ((T.callMem (T.lens.get ν) s.2.st.1 (s.1 ⟨o, ix⟩) args).env
        [(0, s.1 ⟨o, ix⟩)]) ≠ (sqSigX N F X).boolVal true := fun h' => by
      have := (hg _ s o ix args hR hJ hlt).1 h'
      rw [hgx] at this
      exact Bool.false_ne_true this
    refine ⟨?_, by rw [T.cellsOf_next_of_cond_ne ρ nq _ s o ix args hc]; exact hJ⟩
    have hneg := OProt.simOracle_guardFilter_neg (π (T.pkg nq).initMem.cell) g u [] dec
      (fun a => [msgVal (X := X) (enc a)]) (K'.oracle (κ (T.lens.get ν)))
      (π (T.cellsOf ρ nq s)) (σ (T.lens.get ν) (T.cellsOf ρ nq s)) (⟨o, ix⟩, argVals X args) hgx
    refine (congrArg (PMF.map (Prod.map id id)) hneg).trans ?_
    rw [PMF.pure_map, T.callAns_of_cond_ne ρ nq _ s o ix args hc,
      T.cellsOf_next_of_cond_ne ρ nq _ s o ix args hc]
    rfl

end SlotSpec

end CatCrypt.Crypto.SquirrelLogic
