/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.FlowState

/-!
# Tables over flow descriptions

A table is a finite map from keys to values, written by `insert` and read by `get`, as in
ProVerif (`insert t(k, v)`, `get t(=k, x) in P`) and SAPIC+ (`insert`, `lookup`). A flow
description with tables (`FlowDescT`) is a flow description with table symbols, at most one
`insert` per block (a table, a key term and a value term over the variables of the block) and at
most one `get` per block (a table and a key term). A `get` succeeds when some entry of the table
has the key, and its block records the value of the newest such entry, in place of its input,
for the later blocks of its session: the variable of a `get` block is its looked-up value. A
block without a `get` may instead record a term over its input and its variables (`keep`), so
that later blocks read values it computed, among them the session names it uses: a name drawn
in one block and recorded reaches the later blocks of its session through the session cell.

The generator `FlowDescT.toSqST` gives the protocol with cells of a description with tables. Its
cells are those of `FlowDesc.toSqS`, one per role, session and block, and one cell per table,
which holds the table as a list message, newest entry first (`tblMsg`). An `insert` prepends its
entry; a `get` searches the list up to the capacity `cap` of the description (`STm.tblFound`,
`STm.tblVal`).

## Main results

* `tblMsg`, `STm.tblIns`, `STm.tblFound`, `STm.tblVal` — a list of entries as a message, the
  term that prepends an entry, and the lookup terms of depth `n`.
* `STm.isTrue_eval_tblFound`, `STm.eval_tblVal` — on a table of at most `n` entries the lookup
  of depth `n` succeeds exactly when some entry has the key, and gives the value of the first
  such entry.
* `FlowDescT`, `FlowDescT.cellsT`, `FlowDescT.toSqST` — descriptions with tables, their cells
  and their protocol with cells.
* `FlowDescT.entries` — the entries of a table after a history: the key and value of every
  executed `insert` into it, newest first, at the earlier values of its session.
* `FlowDescT.cellVal_tbl` — the cell of a table after a history holds its entries.
* `FlowDescT.toSqST_get` — **adequacy of `get`**: at the store after a history, a `get` succeeds
  exactly when an executed `insert` wrote an entry with its key, and records the value of the
  newest such entry.
* `FlowDescT.toSqST_rec`, `FlowDescT.cellVal_cellB_cons` — **adequacy of the record**: a block
  without a `get` records its recorded term (or its input) at the earlier values of its session,
  and after an executed success entry the cell of its block holds that value.
* `FlowDescT.toSqST_condVal` — **adequacy of the condition**: the condition of an action
  instance is that of its block and of its `get`, at the earlier values of its session.
* `FlowDescT.NoTbl`, `FlowDescT.NoKeep`, `FlowDescT.blockStore`, `FlowDescT.stepKS_blockStore` —
  a description whose blocks have no `insert` and no `get`, one whose blocks have no recorded
  term, the block cells of a store of `toSqST`, and the step map from `toSqST` to the protocol
  `toSqS` of its flow.
* `FlowDescT.indist_toSqST_toSqS` — without table operations and recorded terms, `toSqST` and
  `toSqS` of the flow realize each other at distance `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

variable {N : NameSig} {F : FunSig N} {A : ActSig}

/-! ## Tables as messages -/

/-- A table as a message, newest entry first: `false` for the empty table and
`⟨true, ⟨⟨k, v⟩, rest⟩⟩` for the entry `(k, v)` before the table `rest`. -/
def tblMsg : List (SqMsg F × SqMsg F) → SqMsg F
  | [] => .bool false
  | e :: l => .pair (.bool true) (.pair (.pair e.1 e.2) (tblMsg l))

namespace STm

variable {W : Type}

/-- The table `c` with the entry `(k, v)` prepended. -/
def tblIns (k v c : STm N F W) : STm N F W := .pair (.bool true) (.pair (.pair k v) c)

/-- The lookup of depth `n` of the key `k` in the table `c`: whether one of its first `n`
entries has the key `k`. -/
def tblFound : ℕ → STm N F W → STm N F W → STm N F W
  | 0, _, _ => .bool false
  | n + 1, c, k => .ite (.fst c)
      (.ite (.eq (.fst (.fst (.snd c))) k) (.bool true) (tblFound n (.snd (.snd c)) k))
      (.bool false)

/-- The value of the lookup of depth `n` of the key `k` in the table `c`: the value of the first
of its first `n` entries with the key `k`, or `false`. -/
def tblVal : ℕ → STm N F W → STm N F W → STm N F W
  | 0, _, _ => .bool false
  | n + 1, c, k => .ite (.fst c)
      (.ite (.eq (.fst (.fst (.snd c))) k) (.snd (.fst (.snd c))) (tblVal n (.snd (.snd c)) k))
      (.bool false)

/-- Prepending an entry evaluates to the table with that entry first. -/
theorem eval_tblIns (k v c : STm N F W) (ν : NameVal N) (inp : SqMsg F) (ρ : W → SqMsg F)
    (l : List (SqMsg F × SqMsg F)) (hc : c.eval ν inp ρ = tblMsg l) :
    (tblIns k v c).eval ν inp ρ = tblMsg ((k.eval ν inp ρ, v.eval ν inp ρ) :: l) := by
  simp [tblIns, eval, hc, tblMsg]

open Classical in
/-- **Lookup.** On a table of at most `n` entries, the lookup of depth `n` succeeds exactly when
some entry has the key. -/
theorem isTrue_eval_tblFound (ν : NameVal N) (inp : SqMsg F) (ρ : W → SqMsg F) (k : STm N F W)
    (l : List (SqMsg F × SqMsg F)) :
    ∀ (n : ℕ) (c : STm N F W), c.eval ν inp ρ = tblMsg l → l.length ≤ n →
      (((tblFound n c k).eval ν inp ρ).isTrue = true ↔ ∃ e ∈ l, e.1 = k.eval ν inp ρ) := by
  induction l with
  | nil =>
    intro n c hc _
    cases n <;> simp [tblFound, eval, hc, tblMsg, Msg.fst, Msg.isTrue]
  | cons e l ih =>
    intro n c hc hl
    cases n with
    | zero => simp at hl
    | succ n =>
      have ih' := ih n (.snd (.snd c)) (by simp [eval, hc, tblMsg, Msg.snd])
        (by simpa using hl)
      have h1 : (STm.fst c).eval ν inp ρ = .bool true := by simp [eval, hc, tblMsg, Msg.fst]
      have h2 : (STm.eq (.fst (.fst (.snd c))) k).eval ν inp ρ =
          .bool (decide (e.1 = k.eval ν inp ρ)) := by
        have ha : (STm.fst (.fst (.snd c))).eval ν inp ρ = e.1 := by
          simp [eval, hc, tblMsg, Msg.fst, Msg.snd]
        simp only [eval.eq_10]
        rw [ha]
      simp only [tblFound, eval.eq_9, eval.eq_3, h1, h2, Msg.isTrue, ite_true] at ih' ⊢
      by_cases he : e.1 = k.eval ν inp ρ <;> simp_all

open Classical in
/-- **Value of the lookup.** On a table of at most `n` entries, the lookup of depth `n` gives the
value of the first entry with the key, or `false` when there is none. -/
theorem eval_tblVal (ν : NameVal N) (inp : SqMsg F) (ρ : W → SqMsg F) (k : STm N F W)
    (l : List (SqMsg F × SqMsg F)) :
    ∀ (n : ℕ) (c : STm N F W), c.eval ν inp ρ = tblMsg l → l.length ≤ n →
      (tblVal n c k).eval ν inp ρ =
        ((l.find? fun e => decide (e.1 = k.eval ν inp ρ)).map Prod.snd).getD (.bool false) := by
  induction l with
  | nil =>
    intro n c hc _
    cases n <;> simp [tblVal, eval, hc, tblMsg, Msg.fst, Msg.isTrue]
  | cons e l ih =>
    intro n c hc hl
    cases n with
    | zero => simp at hl
    | succ n =>
      have ih' := ih n (.snd (.snd c)) (by simp [eval, hc, tblMsg, Msg.snd])
        (by simpa using hl)
      have h1 : (STm.fst c).eval ν inp ρ = .bool true := by simp [eval, hc, tblMsg, Msg.fst]
      have h2 : (STm.eq (.fst (.fst (.snd c))) k).eval ν inp ρ =
          .bool (decide (e.1 = k.eval ν inp ρ)) := by
        have ha : (STm.fst (.fst (.snd c))).eval ν inp ρ = e.1 := by
          simp [eval, hc, tblMsg, Msg.fst, Msg.snd]
        simp only [eval.eq_10]
        rw [ha]
      have h3 : (STm.snd (.fst (.snd c))).eval ν inp ρ = e.2 := by
        simp [eval, hc, tblMsg, Msg.fst, Msg.snd]
      simp only [tblVal, eval.eq_9, eval.eq_3, h1, h2, h3, Msg.isTrue, ite_true]
      by_cases he : e.1 = k.eval ν inp ρ <;> simp [he, ih']

end STm

/-! ## Flow descriptions with tables -/

/-- **A flow description with tables.** A flow description `D`, table symbols, the capacity
`cap` of the lookups, and for every block at most one `insert` (a table, a key term and a value
term) and at most one `get` (a table and a key term), over the variables of the block. A `get`
block records, for the later blocks of its session, the value it looked up in place of its
input. -/
structure FlowDescT (N : NameSig) (F : FunSig N) (A : ActSig) : Type 1 where
  /-- The flow description. -/
  D : FlowDesc N F A
  /-- Table symbols. -/
  Tbl : Type
  /-- Finitely many tables. -/
  [tblFin : Fintype Tbl]
  /-- Decidable equality of tables. -/
  [tblDec : DecidableEq Tbl]
  /-- The capacity of the lookups: the number of entries a `get` searches. -/
  cap : ℕ
  /-- The `insert` of block `b` of session `s` of role `r`. -/
  ins : (r : D.Role) → (s : D.Sess r) → (b : Fin (D.len r)) →
    Option (Tbl × STm N F (Fin b.val) × STm N F (Fin b.val))
  /-- The `get` of block `b` of session `s` of role `r`. -/
  get : (r : D.Role) → (s : D.Sess r) → (b : Fin (D.len r)) → Option (Tbl × STm N F (Fin b.val))
  /-- The term that block `b` of session `s` of role `r`, when it has no `get`, records in its
  session cell for the later blocks of its session, over its input and its variables; `none`
  records the input. -/
  keep : (r : D.Role) → (s : D.Sess r) → (b : Fin (D.len r)) → Option (STm N F (Fin b.val)) :=
    fun _ _ _ => none

attribute [instance] FlowDescT.tblFin FlowDescT.tblDec

namespace FlowDescT

variable (T : FlowDescT N F A) [Fintype T.D.Role] [DecidableEq T.D.Role]
  [∀ r, Fintype (T.D.Sess r)] [∀ r, DecidableEq (T.D.Sess r)]

/-- The `insert` of the block of the action instance `(a, i)`. -/
def insAt (a : A.Act) (i : A.Ix a) :
    Option (T.Tbl × STm N F (Fin (T.D.pos a).val) × STm N F (Fin (T.D.pos a).val)) :=
  T.ins (T.D.role a) (T.D.sess a i) (T.D.pos a)

/-- The `get` of the block of the action instance `(a, i)`. -/
def getAt (a : A.Act) (i : A.Ix a) : Option (T.Tbl × STm N F (Fin (T.D.pos a).val)) :=
  T.get (T.D.role a) (T.D.sess a i) (T.D.pos a)

/-- The recorded term of the block of the action instance `(a, i)`. -/
def keepAt (a : A.Act) (i : A.Ix a) : Option (STm N F (Fin (T.D.pos a).val)) :=
  T.keep (T.D.role a) (T.D.sess a i) (T.D.pos a)

/-- The cells of a description with tables: one cell for every role, session and block, and one
for every table. -/
def cellsT : CellSig where
  Cell := T.D.Role ⊕ T.Tbl
  Idx := Sum.elim (fun r => T.D.Sess r × Fin (T.D.len r)) fun _ => Unit
  idxFin c := by cases c <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  idxDec c := by cases c <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

/-- The cell of block `b` of session `s` of role `r`. -/
def cellB (r : T.D.Role) (s : T.D.Sess r) (b : Fin (T.D.len r)) : CRef T.cellsT :=
  ⟨.inl r, (s, b)⟩

/-- The cell of the table `t`. -/
def cellT (t : T.Tbl) : CRef T.cellsT := ⟨.inr t, ()⟩

/-- The substitution of the variables of the block of `(a, i)`: the earlier value `k` is the
cell of block `k` of the same session. -/
def subT (a : A.Act) (i : A.Ix a) (k : Fin (T.D.pos a).val) : STm N F (CRef T.cellsT) :=
  .var (T.cellB (T.D.role a) (T.D.sess a i) ⟨k.val, k.isLt.trans (T.D.pos a).isLt⟩)

/-- The success term of the `get` of `(a, i)`: `true` without a `get`. -/
def getOK (a : A.Act) (i : A.Ix a) : STm N F (CRef T.cellsT) :=
  match T.getAt a i with
  | none => .bool true
  | some (t, k) => STm.tblFound T.cap (.var (T.cellT t)) (k.bind (T.subT a i))

/-- The value that the success action of `(a, i)` records in the cell of its block: the value of
its `get`, or else its recorded term, or else its input. -/
def recTm (a : A.Act) (i : A.Ix a) : STm N F (CRef T.cellsT) :=
  match T.getAt a i with
  | none => ((T.keepAt a i).map (STm.bind (T.subT a i))).getD .input
  | some (t, k) => STm.tblVal T.cap (.var (T.cellT t)) (k.bind (T.subT a i))

/-- The condition of the block of `(a, i)` and of its `get`, over the cells. -/
def condB (a : A.Act) (i : A.Ix a) : STm N F (CRef T.cellsT) :=
  .ite ((T.D.blkAt a i).guard.bind (T.subT a i)) (T.getOK a i) (.bool false)

/-- The update of the cell `c` by the `insert` of `(a, i)`. -/
def insUpd (a : A.Act) (i : A.Ix a) (c : CRef T.cellsT) : Option (STm N F (CRef T.cellsT)) :=
  match T.insAt a i with
  | none => none
  | some (t, k, v) =>
    if c = T.cellT t then
      some (STm.tblIns (k.bind (T.subT a i)) (v.bind (T.subT a i)) (.var (T.cellT t)))
    else none

/-- **The protocol with cells of a description with tables.** A success action has the guard of
its block conjoined with the success of its `get`, a failure action the negation; the outputs
are those of `FlowDesc.toSqS`. A success action records in the cell of its block its input, or
the value of its `get`, and prepends the entry of its `insert` to the cell of its table. Every
cell starts at `false`, the empty table. -/
@[simps]
noncomputable def toSqST : SqProtoS N F A T.cellsT where
  init _ := .bool false
  cond a i := bif T.D.ok a then T.condB a i else .ite (T.condB a i) (.bool false) (.bool true)
  out a i := bif T.D.ok a then (T.D.blkAt a i).out.bind (T.subT a i)
    else ((T.D.blkAt a i).onFail.map (STm.bind (T.subT a i))).getD (.bool false)
  upd a i c := if T.D.ok a = true then
      (if c = T.cellB (T.D.role a) (T.D.sess a i) (T.D.pos a) then some (T.recTm a i)
        else T.insUpd a i c)
    else none
  dep := T.D.toSq.dep

/-- The earlier values of the session of `(a, i)` at the store after the history `h`: the value
`k` is the one in the cell of block `k` of the session. -/
noncomputable def earlierT (ν : NameVal N) (h : SqHist F A) (a : A.Act) (i : A.Ix a) :
    Fin (T.D.pos a).val → SqMsg F :=
  fun k => T.toSqST.cellVal ν (T.toSqST.storeOf ν h)
    (T.cellB (T.D.role a) (T.D.sess a i) ⟨k.val, k.isLt.trans (T.D.pos a).isLt⟩)

/-- The entry that the history entry `x`, after the history `h`, inserts into the table `t`: the
key and value of the `insert` of its block at its input and the earlier values of its session,
when `x` is an executed success entry whose block inserts into `t`. -/
noncomputable def insEntry (ν : NameVal N) (h : SqHist F A) (x : Entry A (SqMsg F))
    (t : T.Tbl) : Option (SqMsg F × SqMsg F) :=
  if x.exec = true ∧ T.D.ok x.act = true then
    match T.insAt x.act x.ix with
    | none => none
    | some (t', k, v) =>
      if t' = t then
        some (k.eval ν x.inp (T.earlierT ν h x.act x.ix),
          v.eval ν x.inp (T.earlierT ν h x.act x.ix))
      else none
  else none

/-- **The entries of a table after a history**, newest first: the entries of the executed
`insert`s into it. -/
noncomputable def entries (ν : NameVal N) : SqHist F A → T.Tbl → List (SqMsg F × SqMsg F)
  | [], _ => []
  | x :: h, t => match T.insEntry ν h x t with
    | none => entries ν h t
    | some e => e :: entries ν h t

/-- A term of the block of `(a, i)` with its variables read from the cells evaluates, at the
store after `h`, as the term at the earlier values of the session. -/
theorem eval_bind_subT (ν : NameVal N) (inp : SqMsg F) (h : SqHist F A) (a : A.Act)
    (i : A.Ix a) (t : STm N F (Fin (T.D.pos a).val)) :
    (t.bind (T.subT a i)).eval ν inp (T.toSqST.cellVal ν (T.toSqST.storeOf ν h)) =
      t.eval ν inp (T.earlierT ν h a i) := by
  rw [STm.eval_bind]
  rfl

/-- **The cell of a table holds its entries.** At the store after a history, the cell of the
table `t` is the list message of the entries of `t`. -/
theorem cellVal_tbl (ν : NameVal N) (h : SqHist F A) (t : T.Tbl) :
    T.toSqST.cellVal ν (T.toSqST.storeOf ν h) (T.cellT t) = tblMsg (T.entries ν h t) := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    have hB : ∀ r s b, T.cellT t ≠ T.cellB r s b := by
      intro r s b hc
      cases hc
    by_cases hx : x.exec = true ∧ T.D.ok x.act = true
    · obtain ⟨he, hok⟩ := hx
      rcases hi : T.insAt x.act x.ix with _ | ⟨t', k, v⟩
      · have hn : T.insEntry ν h x t = none := by simp [insEntry, he, hok, hi]
        simp only [entries, hn, ← ih]
        simp [SqProtoS.storeOf, he, SqProtoS.cellVal, SqProtoS.updStore, hok, hB, insUpd, hi]
      · by_cases htt : t' = t
        · subst htt
          have hn : T.insEntry ν h x t' = some (k.eval ν x.inp (T.earlierT ν h x.act x.ix),
              v.eval ν x.inp (T.earlierT ν h x.act x.ix)) := by
            simp [insEntry, he, hok, hi]
          have hc : (STm.var (T.cellT t')).eval ν x.inp
              (T.toSqST.cellVal ν (T.toSqST.storeOf ν h)) = tblMsg (T.entries ν h t') := ih
          simp only [entries, hn]
          rw [← eval_bind_subT, ← eval_bind_subT, ← STm.eval_tblIns _ _ _ _ _ _ _ hc]
          simp [SqProtoS.storeOf, he, SqProtoS.cellVal, SqProtoS.updStore, hok, hB, insUpd, hi]
        · have hn : T.insEntry ν h x t = none := by simp [insEntry, he, hok, hi, htt]
          have hne : T.cellT t ≠ T.cellT t' := by
            intro hc
            cases hc
            exact htt rfl
          simp only [entries, hn, ← ih]
          simp [SqProtoS.storeOf, he, SqProtoS.cellVal, SqProtoS.updStore, hok, hB, insUpd, hi,
            hne]
    · have hn : T.insEntry ν h x t = none := by simp [insEntry, hx]
      simp only [entries, hn, ← ih]
      by_cases he : x.exec = true
      · have hok : T.D.ok x.act = false := by simpa [he] using hx
        simp [SqProtoS.storeOf, he, SqProtoS.cellVal, SqProtoS.updStore, hok]
      · simp [SqProtoS.storeOf, he]

/-- The lookups need not search past the capacity: every table after the history `h` has at most
`cap` entries. -/
def Fits (ν : NameVal N) (h : SqHist F A) : Prop := ∀ t, (T.entries ν h t).length ≤ T.cap

open Classical in
/-- **Adequacy of `get`.** At the store after a history that fits the capacity, the `get` of
`(a, i)` into the table `t` with key `k` succeeds exactly when an executed `insert` wrote an
entry of `t` whose key is the value of `k` at the earlier values of the session, and the value
it records is that of the newest such entry. -/
theorem toSqST_get (ν : NameVal N) (h : SqHist F A) (hT : T.Fits ν h) (a : A.Act) (i : A.Ix a)
    (t : T.Tbl) (k : STm N F (Fin (T.D.pos a).val)) (hg : T.getAt a i = some (t, k))
    (inp : SqMsg F) :
    (((T.getOK a i).eval ν inp (T.toSqST.cellVal ν (T.toSqST.storeOf ν h))).isTrue = true ↔
      ∃ e ∈ T.entries ν h t, e.1 = k.eval ν inp (T.earlierT ν h a i)) ∧
    (T.recTm a i).eval ν inp (T.toSqST.cellVal ν (T.toSqST.storeOf ν h)) =
      (((T.entries ν h t).find? fun e => decide (e.1 = k.eval ν inp (T.earlierT ν h a i))).map
        Prod.snd).getD (.bool false) := by
  have hc : (STm.var (T.cellT t)).eval ν inp (T.toSqST.cellVal ν (T.toSqST.storeOf ν h)) =
      tblMsg (T.entries ν h t) := T.cellVal_tbl ν h t
  constructor
  · simp only [getOK, hg]
    rw [STm.isTrue_eval_tblFound _ _ _ _ _ T.cap _ hc (hT t), eval_bind_subT]
  · simp only [recTm, hg]
    rw [STm.eval_tblVal _ _ _ _ _ T.cap _ hc (hT t), eval_bind_subT]

/-- **Adequacy of the record.** At the store after the history `h`, a block without a `get`
records its recorded term at its input and the earlier values of its session, or its input when
it has none. -/
theorem toSqST_rec (ν : NameVal N) (h : SqHist F A) (a : A.Act) (i : A.Ix a)
    (hg : T.getAt a i = none) (inp : SqMsg F) :
    (T.recTm a i).eval ν inp (T.toSqST.cellVal ν (T.toSqST.storeOf ν h)) =
      ((T.keepAt a i).map fun t => t.eval ν inp (T.earlierT ν h a i)).getD inp := by
  cases hk : T.keepAt a i <;> simp [recTm, hg, hk, eval_bind_subT, STm.eval]

/-- **The session cell of a block holds its record.** After an executed success entry `x`, the
cell of the block of `x` holds the value that `x` records, evaluated at its input and the store
before it. -/
theorem cellVal_cellB_cons (ν : NameVal N) (x : Entry A (SqMsg F)) (h : SqHist F A)
    (hx : x.exec = true) (hok : T.D.ok x.act = true) :
    T.toSqST.cellVal ν (T.toSqST.storeOf ν (x :: h))
        (T.cellB (T.D.role x.act) (T.D.sess x.act x.ix) (T.D.pos x.act)) =
      (T.recTm x.act x.ix).eval ν x.inp (T.toSqST.cellVal ν (T.toSqST.storeOf ν h)) := by
  simp [SqProtoS.storeOf, hx, SqProtoS.cellVal, SqProtoS.updStore, hok]

open Classical in
/-- Whether the `get` of `(a, i)` succeeds after the history `h` at the input `inp`: some entry
of its table has its key at the earlier values of the session; `true` without a `get`. -/
noncomputable def getB (ν : NameVal N) (h : SqHist F A) (a : A.Act) (i : A.Ix a)
    (inp : SqMsg F) : Bool :=
  match T.getAt a i with
  | none => true
  | some (t, k) => decide (∃ e ∈ T.entries ν h t, e.1 = k.eval ν inp (T.earlierT ν h a i))

/-- **Adequacy of the condition.** At the store after a history that fits the capacity, the
condition of `(a, i)` holds exactly when every check of its block holds and its `get` succeeds,
at the earlier values of its session (a success action), or when one of them fails (a failure
action). -/
theorem toSqST_condVal (ν : NameVal N) (h : SqHist F A) (hT : T.Fits ν h) (a : A.Act)
    (i : A.Ix a) (inp : SqMsg F) :
    T.toSqST.condVal ν (T.toSqST.storeOf ν h) a i inp =
      bif T.D.ok a then
        ((T.D.blkAt a i).checks.all fun c => (c.tm.eval ν inp (T.earlierT ν h a i)).isTrue) &&
          T.getB ν h a i inp
      else !(((T.D.blkAt a i).checks.all fun c =>
        (c.tm.eval ν inp (T.earlierT ν h a i)).isTrue) && T.getB ν h a i inp) := by
  have hg : ((T.getOK a i).eval ν inp (T.toSqST.cellVal ν (T.toSqST.storeOf ν h))).isTrue =
      T.getB ν h a i inp := by
    unfold getB
    rcases hga : T.getAt a i with _ | ⟨t, k⟩
    · simp [getOK, hga, STm.eval, Msg.isTrue]
    · classical
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact (T.toSqST_get ν h hT a i t k hga inp).1
  have hgd : (((T.D.blkAt a i).guard.bind (T.subT a i)).eval ν inp
      (T.toSqST.cellVal ν (T.toSqST.storeOf ν h))).isTrue =
        (T.D.blkAt a i).checks.all fun c => (c.tm.eval ν inp (T.earlierT ν h a i)).isTrue := by
    rw [eval_bind_subT, Block.isTrue_eval_guard]
  have hc : ((T.condB a i).eval ν inp (T.toSqST.cellVal ν (T.toSqST.storeOf ν h))).isTrue =
      (((T.D.blkAt a i).checks.all fun c => (c.tm.eval ν inp (T.earlierT ν h a i)).isTrue) &&
        T.getB ν h a i inp) := by
    simp only [condB, STm.eval.eq_9, STm.eval.eq_3]
    rw [← hgd, ← hg]
    split_ifs with hG <;> simp_all [Msg.isTrue]
  cases hok : T.D.ok a
  · simp only [SqProtoS.condVal, toSqST_cond, hok, Bool.cond_false, STm.eval.eq_9, STm.eval.eq_3]
    rw [← hc]
    split_ifs with hG <;> simp_all [Msg.isTrue]
    grind
  · simp only [SqProtoS.condVal, toSqST_cond, hok, Bool.cond_true, hc]

end FlowDescT

/-! ## Descriptions without table operations -/

section NoTable

open CatCrypt.Core CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.UCTransparent

namespace FlowDescT

variable (T : FlowDescT N F A) [Fintype T.D.Role] [DecidableEq T.D.Role]
  [∀ r, Fintype (T.D.Sess r)] [∀ r, DecidableEq (T.D.Sess r)]

/-- The store of the block cells of a store of `toSqST`. -/
def blockStore (w : SqStore F T.cellsT) : SqStore F T.D.cells :=
  fun c => w (T.cellB c.1 c.2.1 c.2.2)

/-- No block of the description has an `insert` or a `get`. -/
def NoTbl : Prop := ∀ r s b, T.ins r s b = none ∧ T.get r s b = none

/-- No block of the description has a recorded term: every block records its input or the value
of its `get`. -/
def NoKeep : Prop := ∀ r s b, T.keep r s b = none

variable {T}

/-- A term of the block of `(a, i)` with its variables read from the cells has the same value in
`toSqST` at a store and in `toSqS` at its block cells. -/
theorem eval_bind_subT_blockStore (ν : NameVal N) (inp : SqMsg F) (w : SqStore F T.cellsT)
    (a : A.Act) (i : A.Ix a) (t : STm N F (Fin (T.D.pos a).val)) :
    (t.bind (T.subT a i)).eval ν inp (T.toSqST.cellVal ν w) =
      (t.bind (T.D.cellSub a i)).eval ν inp (T.D.toSqS.cellVal ν (T.blockStore w)) := by
  simp only [STm.eval_bind]
  rfl

/-- Without a `get`, the condition of `toSqST` at a store is that of `toSqS` at its block
cells. -/
theorem condVal_blockStore (hT : T.NoTbl) (ν : NameVal N) (w : SqStore F T.cellsT) (a : A.Act)
    (i : A.Ix a) (inp : SqMsg F) :
    T.toSqST.condVal ν w a i inp = T.D.toSqS.condVal ν (T.blockStore w) a i inp := by
  have hg : T.getAt a i = none := (hT _ _ _).2
  have hb := eval_bind_subT_blockStore ν inp w a i (T.D.blkAt a i).guard
  cases hok : T.D.ok a
  · simp only [SqProtoS.condVal, toSqST_cond, FlowDesc.toSqS_cond, hok, Bool.cond_false,
      condB, getOK, hg, STm.eval, hb]
    unfold Msg.isTrue
    bool_cases <;> simp_all
  · simp only [SqProtoS.condVal, toSqST_cond, FlowDesc.toSqS_cond, hok, Bool.cond_true,
      condB, getOK, hg, STm.eval, hb]
    unfold Msg.isTrue
    bool_cases <;> simp_all

/-- The output of `toSqST` at a store is that of `toSqS` at its block cells. -/
theorem outVal_blockStore (ν : NameVal N) (w : SqStore F T.cellsT) (a : A.Act) (i : A.Ix a)
    (inp : SqMsg F) :
    T.toSqST.outVal ν w a i inp = T.D.toSqS.outVal ν (T.blockStore w) a i inp := by
  cases hok : T.D.ok a
  · cases hf : (T.D.blkAt a i).onFail <;>
      simp [SqProtoS.outVal, toSqST_out, FlowDesc.toSqS_out, hok, hf,
        eval_bind_subT_blockStore, STm.eval]
  · simp [SqProtoS.outVal, toSqST_out, FlowDesc.toSqS_out, hok, eval_bind_subT_blockStore]

/-- Without an `insert`, a `get` and a recorded term, the block cells of the store after the
updates of `toSqST` are the store after the updates of `toSqS` at the block cells. -/
theorem updStore_blockStore (hT : T.NoTbl) (hK : T.NoKeep) (ν : NameVal N)
    (w : SqStore F T.cellsT) (a : A.Act) (i : A.Ix a) (inp : SqMsg F) :
    T.blockStore (T.toSqST.updStore ν w a i inp) =
      T.D.toSqS.updStore ν (T.blockStore w) a i inp := by
  funext c
  have hi : T.insAt a i = none := (hT _ _ _).1
  have hg : T.getAt a i = none := (hT _ _ _).2
  have hk : T.keepAt a i = none := hK _ _ _
  have hc : T.cellB c.1 c.2.1 c.2.2 = T.cellB (T.D.role a) (T.D.sess a i) (T.D.pos a) ↔
      c = T.D.cellOf a i := by
    obtain ⟨r, s, b⟩ := c
    constructor
    · intro h
      simp only [cellB] at h
      obtain ⟨rfl, h⟩ := h
      simp_all [FlowDesc.cellOf, FlowDesc.cellAt]
    · intro h
      simp only [FlowDesc.cellOf, FlowDesc.cellAt] at h
      obtain ⟨rfl, h⟩ := h
      simp_all [cellB]
  simp only [blockStore, SqProtoS.updStore, toSqST_upd, FlowDesc.toSqS_upd, insUpd, hi, recTm,
    hg, hk, hc, Option.map_none, Option.getD_none]
  by_cases h1 : T.D.ok a = true <;> by_cases h2 : c = T.D.cellOf a i <;> simp [h1, h2, STm.eval]

/-- **`toSqST` without table operations is a step map of `toSqS`.** The history and the output
of a step agree, and the block cells of the store after it are the store after the step of
`toSqS` at the block cells. -/
theorem stepKS_blockStore (hT : T.NoTbl) (hK : T.NoKeep) (ν : NameVal N) (h : SqHist F A)
    (w : SqStore F T.cellsT) (e : SqEv F A) :
    (T.toSqST.stepKS ν (h, w) e).1.1 = (T.D.toSqS.stepKS ν (h, T.blockStore w) e).1.1 ∧
      T.blockStore (T.toSqST.stepKS ν (h, w) e).1.2 =
        (T.D.toSqS.stepKS ν (h, T.blockStore w) e).1.2 ∧
      (T.toSqST.stepKS ν (h, w) e).2 = (T.D.toSqS.stepKS ν (h, T.blockStore w) e).2 := by
  have hen : T.toSqST.Enabled h e.act e.ix ↔ T.D.toSqS.Enabled h e.act e.ix := Iff.rfl
  unfold SqProtoS.stepKS
  split_ifs <;>
    simp_all [condVal_blockStore hT, outVal_blockStore, updStore_blockStore hT hK]

/-- **`toSqST` and `toSqS`.** On a description with tables whose blocks have no `insert`, no
`get` and no recorded term, the protocol with cells and tables and the protocol with cells of its
flow realize each other at distance `0`. -/
theorem indist_toSqST_toSqS (hT : T.NoTbl) (hK : T.NoKeep) :
    Indist T.toSqST.sysS T.D.toSqS.sysS (fun _ _ => 0) ∧
      Indist T.D.toSqS.sysS T.toSqST.sysS (fun _ _ => 0) := by
  have hv : ∀ {ζ : Type} (Z : Strat ζ (SqEv F A) (SqOut F)),
      view T.toSqST.sysS Z = view T.D.toSqS.sysS Z := by
    intro ζ Z
    rw [T.toSqST.view_sysS, T.D.toSqS.view_sysS]
    refine congrArg (SPComp.bind _) (funext fun ν => ?_)
    rw [T.toSqST.view_keyedS_stepSys ν Z, T.D.toSqS.view_keyedS_stepSys ν Z]
    refine view_eq_of_stepMap _ _ (fun t => (t.1, T.blockStore t.2)) rfl (fun t e => ?_) Z
    rcases t with ⟨h, w⟩
    simp [SqProtoS.stepSys, SPComp.map_pure, (stepKS_blockStore hT hK _ _ _ _).1,
      (stepKS_blockStore hT hK _ _ _ _).2.1, (stepKS_blockStore hT hK _ _ _ _).2.2]
  have h : Indist T.toSqST.sysS T.D.toSqS.sysS (fun _ _ => 0) := fun ζ => by
    rw [show (view T.toSqST.sysS : Strat ζ (SqEv F A) (SqOut F) → SPComp ζ) =
      view T.D.toSqS.sysS from funext hv]
    exact DistC.refl _
  exact ⟨h, fun ζ => (h ζ).symm⟩

end FlowDescT

end NoTable

end CatCrypt.Crypto.SquirrelLogic
