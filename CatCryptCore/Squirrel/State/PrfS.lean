/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.State.CryptoSBudget
public import CatCryptCore.Squirrel.State.Reach
public import CatCryptCore.Squirrel.PRF

/-!
# The PRF equivalence over protocols with cells

The `prf` rule for protocols with cells: the left half of the `crypto` rule with cells
(`crypto_rule_leftS`) at the PRF equivalence `prfEquiv`. A protocol whose names of symbol `k`
occur only as keys of the hash `h₀`, in its conditions, outputs and updates, and not in the
initial terms of its cells, realizes the system of its simulator over the random-function side
of `prfEquiv`, in which `h₀(_, k[i])` is a random function of the index and the message. The
bound is the PRF advantage of the keyed function `G` against the reduction `SqProtoS.prfRedS`.

A key that the protocol reads from a cell is first replaced by the term the cell holds. If the
cell `r₀` is assigned only at the instance `(a₀, i₀)`, with a term `t₀` that reads no cell and no
input, and every instance that does not depend on `(a₀, i₀)` reads `r₀` nowhere, the protocol is
equivalent with bound `0` to the protocol `SqProtoS.cellToTm` in which every read of `r₀` is `t₀`
and `r₀` is not assigned (`indist_cellToTm`). With `t₀` the name `k[i₀]`, as a root or chain
key is after the PRF-ODH hop, the `prf` rule applies to that protocol (`prf_ruleS_cell`).

## Main results

* `prfTmS`, `prfSimS` — the simulator term of a term over cells and the simulator over the raw
  interface of the PRF equivalence.
* `SqProtoS.KeyPosS` — the names of `k` occur only as keys of `h₀`, and not in the initial terms.
* `prfSimS_deducesS` — the simulator deduces the protocol against the real side of the PRF
  equivalence at a call bound of at least its budget.
* `SqProtoS.hashToRFS`, `SqProtoS.prfRedS` — the random-function world and the reduction.
* `prf_ruleS` — the rule.
* `SqProtoS.cellToTm`, `indist_cellToTm` — the cell read as the term it holds, with bound `0`.
* `prf_ruleS_cell` — the rule with the key in a cell.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform CatCrypt.Crypto.PRPPRF
open scoped ENNReal

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig}

/-! ## The simulator -/

section Sim

variable {R : Type} [Fintype R] [Nonempty R]

/-- The simulator term over the raw interface of the PRF equivalence of a term over the cells
`C`: every hash under a name of `k`, `h(t, k[i])`, is the call of the oracle at the offset `i`
with argument `t`, and every cell is its slot. -/
noncomputable def prfTmS [DecidableEq (SqMsg F)] (k : N.Sym) (enc : R → SqMsg F) :
    STm N F (CRef C) → DTm (prfRawIface k enc) A
  | .name s i => .name s i
  | .cst d => .cst d
  | .bool b => .bool b
  | .fn f t => .fn f (prfTmS k enc t)
  | .hash h t u => match u.keyIdx k with
    | some i => .call () i fun _ => prfTmS k enc t
    | none => .hash h (prfTmS k enc t) (prfTmS k enc u)
  | .pair t u => .pair (prfTmS k enc t) (prfTmS k enc u)
  | .fst t => .fst (prfTmS k enc t)
  | .snd t => .snd (prfTmS k enc t)
  | .ite c t e => .ite (prfTmS k enc c) (prfTmS k enc t) (prfTmS k enc e)
  | .eq t u => .eq (prfTmS k enc t) (prfTmS k enc u)
  | .input => .input
  | .var r => SimProtoS.cell C r

/-- The simulator term has no `prev` node. -/
theorem prevFree_prfTmS [DecidableEq (SqMsg F)] (k : N.Sym) (enc : R → SqMsg F)
    (t : STm N F (CRef C)) : (prfTmS (A := A) k enc t).PrevFree := by
  induction t with
  | hash h t u iht ihu =>
    simp only [prfTmS]
    split
    · exact fun _ => iht
    · exact ⟨iht, ihu⟩
  | _ => simp_all [prfTmS, DTm.PrevFree, SimProtoS.cell]

open Classical in
/-- The simulator term of a term in which `k` occurs only as the key of `h₀` samples no name of
`k`. -/
theorem simNames_prfTmS [DecidableEq F.Hs] (k : N.Sym) (h₀ : F.Hs) (enc : R → SqMsg F)
    (q : ℕ) (t : STm N F (CRef C)) (ht : t.KeyPos k h₀ = true) :
    (prfTmS (A := A) k enc t).SimNames (prfEquiv k h₀ enc q).L := by
  induction t with
  | hash h t u iht ihu =>
    simp only [STm.KeyPos, Bool.and_eq_true] at ht
    simp only [prfTmS]
    split
    · exact fun _ => iht ht.1
    · rename_i hu
      rw [hu] at ht
      exact ⟨iht ht.1, ihu ht.2⟩
  | _ => simp_all [prfTmS, DTm.SimNames, STm.KeyPos, prfEquiv, EquivSide.ofTmpl,
      SlotSpec.lens, nameLens, prfSpec, SimProtoS.cell]

open Classical in
/-- On the real side of the PRF equivalence, the simulator term of a term in which `k` occurs
only as the key of `h₀` denotes the term, with the cells as slots. -/
theorem proj_prfTmS [DecidableEq F.Hs] (k : N.Sym) (h₀ : F.Hs) (enc : R → SqMsg F)
    (q : ℕ) (t : STm N F (CRef C)) (ht : t.KeyPos k h₀ = true) :
    (prfTmS (A := A) k enc t).proj (prfEquiv k h₀ enc q).L (C.refs.map STm.var) = t := by
  induction t with
  | var r => exact SimProtoS.proj_cell _ r
  | hash h t u iht ihu =>
    simp only [STm.KeyPos, Bool.and_eq_true] at ht
    simp only [prfTmS]
    split
    · rename_i i hu
      rw [hu] at ht
      have hh : h = h₀ := by simpa using ht.2
      subst hh
      obtain rfl := STm.eq_name_of_keyIdx hu
      simp only [DTm.proj, iht ht.1]
      rfl
    · rename_i hu
      rw [hu] at ht
      simp [DTm.proj, iht ht.1, ihu ht.2]
  | _ => simp_all [prfTmS, DTm.proj, STm.KeyPos]

/-- **The simulator of the PRF rule over cells**: the terms of `P` through `prfTmS`. -/
noncomputable def prfSimS [DecidableEq (SqMsg F)] (P : SqProtoS N F A C) (k : N.Sym)
    (enc : R → SqMsg F) : SimProtoS (prfRawIface k enc) A C where
  init := P.init
  cond a i := prfTmS k enc (P.cond a i)
  out a i := prfTmS k enc (P.out a i)
  upd a i r := (P.upd a i r).map (prfTmS k enc)
  dep := P.dep

end Sim

/-- The names of symbol `k` occur in the conditions, outputs and updates of `P` only as keys of
the hash `h₀`, and not in the initial terms of the cells. -/
def SqProtoS.KeyPosS [DecidableEq F.Hs] (P : SqProtoS N F A C) (k : N.Sym) (h₀ : F.Hs) : Prop :=
  (∀ r j, (P.init r).occurs k j = false) ∧
    ∀ a i, (P.cond a i).KeyPos k h₀ = true ∧ (P.out a i).KeyPos k h₀ = true ∧
      ∀ r t, P.upd a i r = some t → t.KeyPos k h₀ = true

/-! ## The rule -/

section Rule

variable {R : Type} [Fintype R] [Nonempty R]

open Classical in
/-- **Deduction at the PRF equivalence over cells.** At a call bound `q` of at least the budget
of `prfSimS`, the simulator deduces `P` against the real side of the PRF equivalence. -/
theorem prfSimS_deducesS [DecidableEq F.Hs] (P : SqProtoS N F A C) (k : N.Sym) (h₀ : F.Hs)
    (hP : P.KeyPosS k h₀) (enc : R → SqMsg F) (q : ℕ) (hq : (prfSimS P k enc).budget ≤ q) :
    ∃ Inv σ, (prfSimS P k enc).DeducesS (prfEquiv k h₀ enc q).L P Inv σ := by
  obtain ⟨hinit, hP⟩ := hP
  refine ⟨_, _, SimProtoS.deduces_of_projS_budget (prfSpec (prfExt k enc) k h₀ q) (fun _ => q)
    (fun _ => 0) (fun _ => le_rfl) (prfSimS P k enc) P (fun _ _ => True) (fun _ => hq)
    (fun _ _ _ _ _ => rfl) ?_ rfl ?_ ?_ ?_ rfl ?_ ?_ (fun _ => trivial) (fun _ _ _ _ => trivial)
    (fun ν h e _ _ => SimProtoS.stepPrePS_of_forall _ _ _ (fun _ _ _ _ _ => ⟨trivial, rfl⟩)
      ν h _ e _)⟩
  · intro a i
    refine ⟨prevFree_prfTmS k enc _, prevFree_prfTmS k enc _, fun r d hd => ?_⟩
    simp only [prfSimS, Option.map_eq_some_iff] at hd
    obtain ⟨u, -, rfl⟩ := hd
    exact prevFree_prfTmS k enc u
  · exact fun a i => proj_prfTmS k h₀ enc q _ (hP a i).1
  · exact fun a i => proj_prfTmS k h₀ enc q _ (hP a i).2.1
  · intro a i r
    cases hu : P.upd a i r with
    | none => simp [prfSimS, hu]
    | some t =>
      simp only [prfSimS, hu, Option.map_some]
      exact congrArg some (proj_prfTmS k h₀ enc q _ ((hP a i).2.2 r t hu))
  · intro a i
    refine ⟨simNames_prfTmS k h₀ enc q _ (hP a i).1, simNames_prfTmS k h₀ enc q _ (hP a i).2.1,
      fun r d hd => ?_⟩
    simp only [prfSimS, Option.map_eq_some_iff] at hd
    obtain ⟨u, hu, rfl⟩ := hd
    exact simNames_prfTmS k h₀ enc q u ((hP a i).2.2 r u hu)
  · intro r s j hs
    by_cases hsk : s = k
    · subst hsk
      simp [hinit r j] at hs
    · simp [EquivSide.ofTmpl, SlotSpec.lens, nameLens, prfSpec, hsk]

open Classical in
/-- The system of `P` with every hash `h₀(_, k[i])` replaced by a random function of `(i, m)`,
independent for distinct indices: the oracle protocol of `prfSimS` over the random-function side
of the PRF equivalence at the call bound of its budget. -/
noncomputable def SqProtoS.hashToRFS (P : SqProtoS N F A C) (k : N.Sym) (h₀ : F.Hs)
    (enc : R → SqMsg F) :=
  (prfSimS P k enc).oprot.sys (prfEquiv k h₀ enc (prfSimS P k enc).budget).R.game

open Classical in
/-- **The reduction of the PRF rule over cells**: the environment `Z` run against the oracle
protocol of `prfSimS`, with each raw query asked as its query of the PRF game. -/
noncomputable def SqProtoS.prfRedS (P : SqProtoS N F A C) (k : N.Sym) (enc : R → SqMsg F)
    {ζ : Type} (Z : Env (Strat ζ (SqEv F A) (SqOut F)) ζ) : OracleAdv (HQuery F k) R Bool :=
  prfRawAdv k enc ((prfSimS P k enc).oprot.reduction Z)

open Classical in
/-- **The PRF rule over cells.** If the names of `k` occur in `P` only as keys of `h₀` and not in
the initial terms of its cells, and `h₀(m, k[κ i]) = enc (G κ (i, m))`, then `P` realizes
`P.hashToRFS k h₀ enc`, with bound at the environment `Z` the PRF advantage of `G` against
`P.prfRedS k enc Z`. -/
theorem prf_ruleS [DecidableEq F.Hs] (P : SqProtoS N F A C) (k : N.Sym) (h₀ : F.Hs)
    (hP : P.KeyPosS k h₀) (enc : R → SqMsg F) (G : (N.Idx k → N.Val k) → HQuery F k → R)
    (hG : ∀ κ i m, F.hash h₀ m (.name k (κ i)) = enc (G κ (i, m))) :
    Indist P.sysS (P.hashToRFS k h₀ enc) fun _ Z => PRF_q_Advantage G (P.prfRedS k enc Z) := by
  obtain ⟨_, _, hD⟩ := prfSimS_deducesS P k h₀ hP enc _ le_rfl
  have h := crypto_rule_leftS (prfEquiv k h₀ enc (prfSimS P k enc).budget) P (prfSimS P k enc) hD
  have hc : ∀ (o : Unit) (ix : N.Idx k) (ms : Fin 1 → SqMsg F),
      (fun x => if wfSlot (prfExt k enc) (fun _ : Unit => 1) x = none then 1 else 0)
        ((prfRawIface k enc).query o ix ms) = 0 := by
    intro o ix ms
    have := wfSlot_argVals (prfExt k enc) (fun _ : Unit => 1)
      (⟨o, ix⟩ : (_ : Unit) × N.Idx k) ms
    change (if wfSlot (prfExt k enc) (fun _ : Unit => 1)
      ((⟨o, ix⟩ : (_ : Unit) × N.Idx k), SlotSpec.argVals (prfExt k enc) ms) = none
      then 1 else 0) = 0
    erw [this]
    rfl
  intro ζ
  exact DistC.mono (h ζ) fun Z => (prfEquiv_adv k h₀ enc G hG _ _
    ((prfSimS P k enc).isQueryBoundBy_reduction_zero _ hc Z)
    ((prfSimS P k enc).isQueryBound_reduction_budget Z)).le

end Rule

/-! ## A key in a cell -/

section Cell

/-- The substitution that reads the cell `r₀` as the term `t₀` and every other cell as itself. -/
def cellTmSub (r₀ : CRef C) (t₀ : STm N F Empty) (r : CRef C) : STm N F (CRef C) :=
  if r = r₀ then t₀.bind Empty.elim else .var r

/-- The protocol `P` with every read of the cell `r₀` replaced by the term `t₀`, and no
assignment of `r₀`. -/
def SqProtoS.cellToTm (P : SqProtoS N F A C) (r₀ : CRef C) (t₀ : STm N F Empty) :
    SqProtoS N F A C where
  init := P.init
  cond a i := (P.cond a i).bind (cellTmSub r₀ t₀)
  out a i := (P.out a i).bind (cellTmSub r₀ t₀)
  upd a i r := if r = r₀ then none else (P.upd a i r).map fun t => t.bind (cellTmSub r₀ t₀)
  dep := P.dep

/-- **The cell `r₀` holds the term `t₀` from the instance `(a₀, i₀)` on.** The instance
`(a₀, i₀)` assigns `t₀` to `r₀`, which reads no cell and evaluates alike at every input; no other
instance assigns `r₀`; and the terms of an instance that does not depend on `(a₀, i₀)` read
`r₀` nowhere. -/
structure SqProtoS.CellHolds (P : SqProtoS N F A C) (r₀ : CRef C) (t₀ : STm N F Empty)
    (a₀ : A.Act) (i₀ : A.Ix a₀) : Prop where
  /-- The instance `(a₀, i₀)` assigns `t₀` to `r₀`. -/
  upd_at : P.upd a₀ i₀ r₀ = some (t₀.bind Empty.elim)
  /-- No other instance assigns `r₀`. -/
  upd_ne : ∀ a i, (⟨a, i⟩ : (a : A.Act) × A.Ix a) ≠ ⟨a₀, i₀⟩ → P.upd a i r₀ = none
  /-- The term `t₀` evaluates alike at every input. -/
  eval_inp : ∀ ν inp, t₀.eval ν inp Empty.elim = t₀.eval ν .empty Empty.elim
  /-- An instance that does not depend on `(a₀, i₀)` reads `r₀` nowhere. -/
  read : ∀ a i, P.dep a i a₀ i₀ = false →
    (P.cond a i).bind (cellTmSub r₀ t₀) = P.cond a i ∧
      (P.out a i).bind (cellTmSub r₀ t₀) = P.out a i ∧
      ∀ r t, P.upd a i r = some t → t.bind (cellTmSub r₀ t₀) = t

variable {r₀ : CRef C} {t₀ : STm N F Empty}

/-- A term over no variable read through any valuation of the cells evaluates as at the empty
valuation. -/
theorem eval_bind_elim (t₀ : STm N F Empty) (ν : NameVal N) (inp : SqMsg F)
    (ρ : CRef C → SqMsg F) :
    (t₀.bind (Empty.elim : Empty → STm N F (CRef C))).eval ν inp ρ = t₀.eval ν inp Empty.elim := by
  rw [STm.eval_bind]
  congr 1
  funext x
  exact x.elim

/-- Reading through `cellTmSub r₀ t₀` is updating the valuation of the cells at `r₀` to the
value of `t₀`. -/
theorem eval_cellTmSub (ht : ∀ ν inp, t₀.eval ν inp Empty.elim = t₀.eval ν .empty Empty.elim)
    (ν : NameVal N) (inp : SqMsg F) (ρ : CRef C → SqMsg F) :
    (fun x => (cellTmSub r₀ t₀ x).eval ν inp ρ) =
      Function.update ρ r₀ (t₀.eval ν .empty Empty.elim) := by
  funext x
  by_cases hx : x = r₀
  · subst hx
    simp [cellTmSub, eval_bind_elim, ht]
  · simp [cellTmSub, hx, STm.eval]

/-- **Evaluation through the substitution.** At stores that agree off `r₀`, a term read through
`cellTmSub r₀ t₀` in `P.cellToTm r₀ t₀` evaluates as in `P` when the term reads `r₀` nowhere or
the cell holds the value of `t₀`. -/
theorem eval_cellToTm (P : SqProtoS N F A C)
    (ht : ∀ ν inp, t₀.eval ν inp Empty.elim = t₀.eval ν .empty Empty.elim)
    (ν : NameVal N) (inp : SqMsg F) (wP wQ : SqStore F C) (hw : ∀ r, r ≠ r₀ → wQ r = wP r)
    (t : STm N F (CRef C))
    (hor : t.bind (cellTmSub r₀ t₀) = t ∨ P.cellVal ν wP r₀ = t₀.eval ν .empty Empty.elim) :
    (t.bind (cellTmSub r₀ t₀)).eval ν inp ((P.cellToTm r₀ t₀).cellVal ν wQ) =
      t.eval ν inp (P.cellVal ν wP) := by
  have hc : Function.update ((P.cellToTm r₀ t₀).cellVal ν wQ) r₀ (t₀.eval ν .empty Empty.elim) =
      Function.update (P.cellVal ν wP) r₀ (t₀.eval ν .empty Empty.elim) := by
    funext x
    by_cases hx : x = r₀
    · subst hx
      simp
    · simp [hx, SqProtoS.cellVal, SqProtoS.cellToTm, hw x hx]
  rw [STm.eval_bind, eval_cellTmSub ht, hc]
  rcases hor with hb | hv
  · conv_rhs => rw [← hb, STm.eval_bind, eval_cellTmSub ht]
  · rw [← hv, Function.update_eq_self]

/-- In a reachable history whose `exec` value is true and which contains `(a₀, i₀)`, the cell
`r₀` holds the value of `t₀`. -/
theorem storeOf_cellHolds (P : SqProtoS N F A C) {a₀ : A.Act} {i₀ : A.Ix a₀}
    (hP : P.CellHolds r₀ t₀ a₀ i₀) (ν : NameVal N) {h : SqHist F A} (hR : P.Reach ν h) :
    histExec h = true → (⟨a₀, i₀⟩ : (a : A.Act) × A.Ix a) ∈ h.map Entry.key →
      P.storeOf ν h r₀ = some (t₀.eval ν .empty Empty.elim) := by
  induction hR with
  | nil => simp
  | @step h e hR ih =>
    intro hx hk
    by_cases hE : P.Enabled h e.act e.ix
    · rw [SqProtoS.stepKS_hist _ _ _ _ hE] at hx hk ⊢
      obtain ⟨a, i, inp⟩ := e
      rw [histExec_cons] at hx
      rw [SqProtoS.storeOf, ite_eq_left hx]
      change P.updStore ν (P.storeOf ν h) a i inp r₀ = _
      have hx' : histExec h = true := by
        simp only [SqProtoS.stepEntry, Bool.and_eq_true] at hx
        exact hx.1
      unfold SqProtoS.updStore
      by_cases hkey : (⟨a, i⟩ : (a : A.Act) × A.Ix a) = ⟨a₀, i₀⟩
      · cases hkey
        rw [hP.upd_at]
        simp only [eval_bind_elim, hP.eval_inp]
      · rw [hP.upd_ne a i hkey]
        refine ih hx' ?_
        simpa [SqProtoS.stepEntry, Entry.key, Ne.symm hkey] using hk
    · have hs : (P.stepKS ν (h, P.storeOf ν h) e).1.1 = h := by
        simp [SqProtoS.stepKS, hE]
      rw [hs] at hx hk ⊢
      exact ih hx hk

/-- At an enabled instance after a reachable history whose `exec` value is true, every term of
the instance reads `r₀` nowhere or reads the value of `t₀` there. -/
theorem or_cellHolds (P : SqProtoS N F A C) {a₀ : A.Act} {i₀ : A.Ix a₀}
    (hP : P.CellHolds r₀ t₀ a₀ i₀) (ν : NameVal N) {h : SqHist F A} (hR : P.Reach ν h)
    {a : A.Act} {i : A.Ix a} (hE : P.Enabled h a i) (hx : histExec h = true)
    (t : STm N F (CRef C)) (ht : P.dep a i a₀ i₀ = false → t.bind (cellTmSub r₀ t₀) = t) :
    t.bind (cellTmSub r₀ t₀) = t ∨
      P.cellVal ν (P.storeOf ν h) r₀ = t₀.eval ν .empty Empty.elim := by
  cases hd : P.dep a i a₀ i₀
  · exact Or.inl (ht hd)
  · refine Or.inr ?_
    simp only [SqProtoS.cellVal, storeOf_cellHolds P hP ν hR hx (hE.2 a₀ i₀ hd),
      Option.getD_some]

/-- At a reachable history, the stores of `P` and of `P.cellToTm r₀ t₀` agree off `r₀`. -/
theorem storeOf_cellToTm (P : SqProtoS N F A C) {a₀ : A.Act} {i₀ : A.Ix a₀}
    (hP : P.CellHolds r₀ t₀ a₀ i₀) (ν : NameVal N) {h : SqHist F A} (hR : P.Reach ν h) :
    ∀ r, r ≠ r₀ → (P.cellToTm r₀ t₀).storeOf ν h r = P.storeOf ν h r := by
  induction hR with
  | nil => exact fun _ _ => rfl
  | @step h e hR ih =>
    intro r hr
    by_cases hE : P.Enabled h e.act e.ix
    · rw [SqProtoS.stepKS_hist _ _ _ _ hE]
      obtain ⟨a, i, inp⟩ := e
      simp only [SqProtoS.storeOf]
      split_ifs with hx
      · change (P.cellToTm r₀ t₀).updStore ν _ a i inp r = P.updStore ν (P.storeOf ν h) a i inp r
        have hx' : histExec h = true := by
          simp only [SqProtoS.stepEntry, Bool.and_eq_true] at hx
          exact hx.1
        unfold SqProtoS.updStore
        simp only [SqProtoS.cellToTm, hr, ite_false]
        cases hu : P.upd a i r with
        | none => exact ih r hr
        | some t =>
          simp only [Option.map_some]
          exact congrArg some (eval_cellToTm P hP.eval_inp ν inp _ _ ih t
            (or_cellHolds P hP ν hR hE hx' t fun hd => (hP.read a i hd).2.2 r t hu))
      · exact ih r hr
    · have hs : (P.stepKS ν (h, P.storeOf ν h) e).1.1 = h := by
        simp [SqProtoS.stepKS, hE]
      rw [hs]
      exact ih r hr

/-- **The cell read as the term it holds.** If the cell `r₀` holds `t₀` from `(a₀, i₀)` on, `P`
is equivalent to `P.cellToTm r₀ t₀` with bound `0`. -/
theorem indist_cellToTm (P : SqProtoS N F A C) {a₀ : A.Act} {i₀ : A.Ix a₀}
    (hP : P.CellHolds r₀ t₀ a₀ i₀) : Indist P.sysS (P.cellToTm r₀ t₀).sysS fun _ _ => 0 := by
  refine SqProtoS.indist_of_agree_reach rfl fun ν h e hR hE hx => ?_
  have hc := eval_cellToTm P hP.eval_inp ν e.inp (P.storeOf ν h)
    ((P.cellToTm r₀ t₀).storeOf ν h) (storeOf_cellToTm P hP ν hR)
  refine ⟨?_, fun _ => ?_⟩
  · simp only [SqProtoS.condVal]
    change _ = (((P.cond e.act e.ix).bind (cellTmSub r₀ t₀)).eval _ _ _).isTrue
    rw [hc _ (or_cellHolds P hP ν hR hE hx _ fun hd => (hP.read _ _ hd).1)]
  · simp only [SqProtoS.outVal]
    change _ = ((P.out e.act e.ix).bind (cellTmSub r₀ t₀)).eval _ _ _
    rw [hc _ (or_cellHolds P hP ν hR hE hx _ fun hd => (hP.read _ _ hd).2.1)]

open Classical in
/-- **The PRF rule over cells with the key in a cell.** If the cell `r₀` holds `t₀` from
`(a₀, i₀)` on, and the names of `k` occur in `P.cellToTm r₀ t₀` only as keys of `h₀` and not in
the initial terms (with `t₀` the name `k[i₀]`, a key read from `r₀` is the key `k[i₀]` there),
then `P` realizes the random-function world of `P.cellToTm r₀ t₀`, with bound the PRF advantage
of `G` against its reduction. -/
theorem prf_ruleS_cell [DecidableEq F.Hs] {R : Type} [Fintype R] [Nonempty R]
    (P : SqProtoS N F A C) {a₀ : A.Act} {i₀ : A.Ix a₀} (hP : P.CellHolds r₀ t₀ a₀ i₀)
    (k : N.Sym) (h₀ : F.Hs) (hQ : (P.cellToTm r₀ t₀).KeyPosS k h₀) (enc : R → SqMsg F)
    (G : (N.Idx k → N.Val k) → HQuery F k → R)
    (hG : ∀ κ i m, F.hash h₀ m (.name k (κ i)) = enc (G κ (i, m))) :
    Indist P.sysS ((P.cellToTm r₀ t₀).hashToRFS k h₀ enc) fun _ Z =>
      PRF_q_Advantage G ((P.cellToTm r₀ t₀).prfRedS k enc Z) := by
  have h := (indist_cellToTm P hP).trans (prf_ruleS _ k h₀ hQ enc G hG)
  intro ζ
  exact DistC.mono (h ζ) fun Z => (zero_add _).le

end Cell

/-! ## Examples -/

namespace Examples

variable {R : Type} [Fintype R] [Nonempty R]

open Classical in
/-- **The PRF rule over cells at the two-cell protocol.** The two-cell protocol, which assigns
`h₀(input, k[i₀])` to its first cell, realizes its random-function world with bound the PRF
advantage of `G` against its reduction. -/
theorem twoCell_prfS (k : N.Sym) (h₀ : F.Hs) (i₀ : N.Idx k)
    (enc : R → SqMsg F) (G : (N.Idx k → N.Val k) → HQuery F k → R)
    (hG : ∀ κ i m, F.hash h₀ m (.name k (κ i)) = enc (G κ (i, m))) :
    Indist (twoCell (A := A) k h₀ i₀).sysS ((twoCell (A := A) k h₀ i₀).hashToRFS k h₀ enc)
      fun _ Z => PRF_q_Advantage G ((twoCell (A := A) k h₀ i₀).prfRedS k enc Z) := by
  refine prf_ruleS _ k h₀ ⟨fun _ _ => rfl, fun a i => ⟨rfl, rfl, fun r t ht => ?_⟩⟩ enc G hG
  simp only [twoCell] at ht
  split_ifs at ht <;> cases ht <;> simp [STm.KeyPos, STm.keyIdx]

/-- Two actions without index: the key computation `0` and the use `1`. -/
abbrev kcActs : ActSig where
  Act := Fin 2
  Ix _ := Unit

/-- One cell without index. -/
abbrev oneCell : CellSig where
  Cell := Unit
  Idx _ := Unit

/-- The cell of `oneCell`. -/
abbrev kcCell : CRef oneCell := ⟨(), ()⟩

/-- A protocol with the key in a cell: the key computation `0` assigns the key `k[j₀]` to the
cell, and the use `1`, which depends on it, outputs `h₀(input, cell)`. -/
def keyCell (k : N.Sym) (h₀ : F.Hs) (j₀ : N.Idx k) : SqProtoS N F kcActs oneCell where
  init _ := .bool false
  cond _ _ := .bool true
  out a _ := if a = 0 then .bool true else .hash h₀ .input (.var kcCell)
  upd a _ _ := if a = 0 then some (.name k j₀) else none
  dep a _ b _ := a = 1 && b = 0

/-- The cell of `keyCell` holds the key `k[j₀]` from the key computation on. -/
theorem keyCell_holds (k : N.Sym) (h₀ : F.Hs) (j₀ : N.Idx k) :
    (keyCell (F := F) k h₀ j₀).CellHolds kcCell (.name k j₀) 0 () where
  upd_at := rfl
  upd_ne a i h := by
    fin_cases a
    · exact absurd rfl h
    · rfl
  eval_inp _ _ := rfl
  read a i h := by
    fin_cases a
    · exact ⟨rfl, rfl, fun r t ht => by
      simp only [keyCell] at ht
      grind only [STm.bind.eq_def]⟩
    · simp [keyCell] at h

open Classical in
/-- **The PRF rule with the key in a cell at `keyCell`.** The protocol realizes the
random-function world of the protocol that reads the cell as the key `k[j₀]`, with bound the PRF
advantage of `G` against its reduction. -/
theorem keyCell_prfS (k : N.Sym) (h₀ : F.Hs) (j₀ : N.Idx k)
    (enc : R → SqMsg F) (G : (N.Idx k → N.Val k) → HQuery F k → R)
    (hG : ∀ κ i m, F.hash h₀ m (.name k (κ i)) = enc (G κ (i, m))) :
    Indist (keyCell (F := F) k h₀ j₀).sysS
      (((keyCell k h₀ j₀).cellToTm kcCell (.name k j₀)).hashToRFS k h₀ enc) fun _ Z =>
        PRF_q_Advantage G (((keyCell k h₀ j₀).cellToTm kcCell (.name k j₀)).prfRedS k enc Z) := by
  refine prf_ruleS_cell _ (keyCell_holds k h₀ j₀) k h₀
    ⟨fun _ _ => rfl, fun a i => ⟨?_, ?_, fun r t ht => ?_⟩⟩ enc G hG
  · rfl
  · fin_cases a <;> simp [SqProtoS.cellToTm, keyCell, STm.bind, cellTmSub, STm.KeyPos, STm.keyIdx]
  · simp [SqProtoS.cellToTm] at ht

end Examples

end CatCrypt.Crypto.SquirrelLogic
