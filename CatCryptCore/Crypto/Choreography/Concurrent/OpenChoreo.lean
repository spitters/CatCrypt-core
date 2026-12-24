/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.FlowPartySystem

/-!
# Open choreographies and their flow descriptions

An open choreography is a global description of a protocol whose network is scheduled by the
adversary: a communication `p → q : t` is an output of `p` to the adversary and an input of `q`
from the adversary. Its terms are symbolic (`STm`), its sessions are an index type, and the
names shared by sessions are the names whose index does not depend on the session.

## Main definitions

* `OAct`, `OStmt`: the local actions of a reception and the statements.
* `OStmt.blocksFrom`: the blocks of a role, its end-point projection in normal form.
* `OChor`, `OChor.toFlow`: an open choreography and its flow description with tables.
* `OChor.sys`: the system of the projected role sessions under the adversary's scheduling.
* `GSt`, `OStmt.denote`: the centralised run of one session on a network that forwards.
* `OStmt.order`, `OChor.fwd`: the schedule of the forwarding adversary and its outputs.

## Main statements

* `OChor.toFlow_succBij`, `OChor.sys_traceEq`: the system of the projected role sessions is
  trace equivalent to the Squirrel cell protocol of the flow description.
* `OChor.honest_run`: on a connected choreography the forwarding adversary executes a session
  exactly when its centralised run does not fail.
* `OChor.length_fwd`: the forwarding adversary has one output for each activation of a
  schedule within the blocks.
* `OChor.step_first`: one activation of the first block of a role session.
* `Replay.replay_reorder`: an adversary delivers the message of one session to two sessions of
  the receiver.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Crypto.UCTransparent

/-- The local actions of a role on an input: at most one lookup, checks, at most one event, at
most one insertion, and the term recorded for the later blocks (`none`: the input, or the value
of the lookup). The terms read the input (`STm.input`) and the values recorded by the earlier
blocks of the role session (variable `k`: block `k`). -/
structure OAct (T Evt Tbl : Type) where
  /-- The lookup: table and key. -/
  get : Option (Tbl × T) := none
  /-- The checks. -/
  checks : List T := []
  /-- The event with its arguments. -/
  event : Option (Evt × List T) := none
  /-- The insertion: table, key and value. -/
  ins : Option (Tbl × T × T) := none
  /-- The recorded term. -/
  keep : Option T := none

/-- Statements of an open choreography over terms `T`, roles `R`, events and tables. -/
inductive OStmt (T R Evt Tbl : Type) where
  /-- The empty choreography. -/
  | done
  /-- The adversary starts role `p`, which performs `a`. -/
  | start (p : R) (a : OAct T Evt Tbl) (s : OStmt T R Evt Tbl)
  /-- Role `p` sends `t` on the network; role `q` performs `a` on the message it receives. -/
  | comm (p q : R) (t : T) (a : OAct T Evt Tbl) (s : OStmt T R Evt Tbl)

/-- A block of a role: the actions on its input and its output. -/
structure OBlk (T Evt Tbl : Type) where
  /-- The actions on the input. -/
  act : OAct T Evt Tbl
  /-- The output. -/
  out : Option T

variable {T R Evt Tbl : Type}

/-- The blocks of role `r` in a statement, `cur` being its block in progress: a reception or a
start opens a block, a send closes the output of the block in progress. -/
def OStmt.blocksFrom [DecidableEq R] (r : R) :
    OStmt T R Evt Tbl → Option (OBlk T Evt Tbl) → List (OBlk T Evt Tbl)
  | .done, cur => cur.toList
  | .start p a s, cur =>
    if r = p then cur.toList ++ s.blocksFrom r (some ⟨a, none⟩) else s.blocksFrom r cur
  | .comm p q t a s, cur =>
    if r = q then cur.toList ++ s.blocksFrom r (some ⟨a, none⟩)
    else if r = p then
      match cur with
      | some ⟨b, none⟩ => s.blocksFrom r (some ⟨b, some t⟩)
      | _ => cur.toList ++ s.blocksFrom r (some ⟨{}, some t⟩)
    else s.blocksFrom r cur

/-- An open choreography over the names `N` and the functions `F`: roles, session indices,
events, tables with the capacity of their lookups, and the body. A term of the body is a
family over the sessions; a name whose index does not depend on the session is shared. -/
structure OChor (N : NameSig) (F : FunSig N) : Type 1 where
  /-- Roles. -/
  R : Type
  /-- Finitely many roles. -/
  [rFin : Fintype R]
  /-- Decidable equality of roles. -/
  [rDec : DecidableEq R]
  /-- Session indices. -/
  S : Type
  /-- Finitely many sessions. -/
  [sFin : Fintype S]
  /-- Decidable equality of sessions. -/
  [sDec : DecidableEq S]
  /-- Events. -/
  Evt : Type
  /-- Tables. -/
  Tbl : Type
  /-- Finitely many tables. -/
  [tblFin : Fintype Tbl]
  /-- Decidable equality of tables. -/
  [tblDec : DecidableEq Tbl]
  /-- The capacity of the lookups. -/
  cap : ℕ
  /-- The body. -/
  body : OStmt (S → STm N F ℕ) R Evt Tbl

attribute [instance] OChor.rFin OChor.rDec OChor.sFin OChor.sDec OChor.tblFin OChor.tblDec

/-- The variable `k` of a term of block `b`: the value recorded by block `k` when `k < b`, and
`false` otherwise. -/
def scope {N : NameSig} {F : FunSig N} (b k : ℕ) : STm N F (Fin b) :=
  if h : k < b then .var ⟨k, h⟩ else .bool false

namespace OChor

variable {N : NameSig} {F : FunSig N} (C : OChor N F)

/-- The blocks of a role. -/
def blocks (r : C.R) : List (OBlk (C.S → STm N F ℕ) C.Evt C.Tbl) := C.body.blocksFrom r none

/-- The number of blocks of a role. -/
abbrev len (r : C.R) : ℕ := (C.blocks r).length

/-- The actions: the success action and the failure action of every block of every role,
indexed by the sessions. -/
def actSig : ActSig where
  Act := (r : C.R) × Fin (C.len r) × Bool
  Ix _ := C.S

/-- A term of block `b` at the session `s`. -/
def tm (s : C.S) (b : ℕ) (t : C.S → STm N F ℕ) : STm N F (Fin b) := (t s).bind (scope b)

/-- **The flow of an open choreography.** Block `b` of session `s` of role `r` has the checks,
the event and the output of block `b` of `r`; a block without output sends `true`. -/
def toFlowD : FlowDesc N F C.actSig where
  Role := C.R
  Sess _ := C.S
  len := C.len
  Evt := C.Evt
  blk r s b :=
    { checks := ((C.blocks r)[b.val]).act.checks.map fun c => .test (C.tm s b c)
      event := ((C.blocks r)[b.val]).act.event.map fun e => (e.1, e.2.map (C.tm s b))
      out := (((C.blocks r)[b.val]).out.map (C.tm s b)).getD (.bool true)
      onFail := none }
  role a := a.1
  pos a := a.2.1
  ok a := a.2.2
  sess _ i := i

/-- **The flow description of an open choreography**, with the lookups, the insertions and the
recorded terms of its blocks, all in phase 0. -/
def toFlow : FlowDescP N F C.actSig where
  T :=
    { D := C.toFlowD
      Tbl := C.Tbl
      cap := C.cap
      ins := fun r s b => ((C.blocks r)[b.val]).act.ins.map fun g =>
        (g.1, C.tm s b g.2.1, C.tm s b g.2.2)
      get := fun r s b => ((C.blocks r)[b.val]).act.get.map fun g => (g.1, C.tm s b g.2)
      keep := fun r s b => ((C.blocks r)[b.val]).act.keep.map (C.tm s b) }
  phase _ _ _ := false
  switch _ _ _ := false

end OChor

namespace OChor

variable {N : NameSig} {F : FunSig N} (C : OChor N F)

instance : Fintype C.toFlow.T.D.Role := C.rFin
instance : DecidableEq C.toFlow.T.D.Role := C.rDec
instance (r : C.toFlow.T.D.Role) : Fintype (C.toFlow.T.D.Sess r) := C.sFin
instance (r : C.toFlow.T.D.Role) : DecidableEq (C.toFlow.T.D.Sess r) := C.sDec

/-- Every block of every role session of the flow has exactly one success action instance. -/
theorem toFlow_succBij : C.toFlow.T.D.SuccBij := by
  intro x b
  refine ⟨⟨⟨x.1, b, true⟩, x.2⟩, ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨⟨r, c, o⟩, i⟩ ⟨ho, hs, hp⟩
    obtain ⟨xr, xs⟩ := x
    obtain rfl : o = true := ho
    cases hs
    obtain rfl : c = b := Fin.ext hp
    rfl

/-- **The open system of a choreography**: the programs of the projected role sessions, each
activated by the adversary with an input of its choice. -/
noncomputable def sys [Countable F.D] :
    Sys (Option (NameVal N) × C.toFlow.PStateP) (SqEv F C.actSig) (SqOut F) :=
  C.toFlow.partySysP

/-- **Export.** The open system of a choreography is trace equivalent to the Squirrel cell
protocol of its flow description. -/
theorem sys_traceEq [Countable F.D] : Sys.TraceEq C.sys C.toFlow.toSqSP.sysS :=
  C.toFlow.partySysP_traceEq C.toFlow_succBij

end OChor

/-- The state of the centralised run of a session: for each role the values recorded by its
finished blocks, the value of its block in progress and its input, and the tables. -/
structure GSt {N : NameSig} (F : FunSig N) (R Tbl : Type) where
  /-- The values recorded by the finished blocks, oldest first. -/
  fin : R → List (SqMsg F)
  /-- The value recorded by the block in progress. -/
  pend : R → Option (SqMsg F)
  /-- The input of the block in progress. -/
  inp : R → SqMsg F
  /-- The tables. -/
  tbl : Tbl → SqMsg F

namespace GSt

variable {N : NameSig} {F : FunSig N} {R Tbl Evt S : Type} [DecidableEq R] [DecidableEq Tbl]

/-- The initial state: nothing recorded, every table empty. -/
def init : GSt F R Tbl := ⟨fun _ => [], fun _ => none, fun _ => .empty, fun _ => .bool false⟩

/-- The values of the variables of a role given its recorded values. -/
def val (l : List (SqMsg F)) (k : ℕ) : SqMsg F := (l[k]?).getD (.bool false)

/-- Role `q` of session `s` opens a block on the input `m` and performs `a`; `none` when the
lookup or a check fails. -/
noncomputable def activate (g : GSt F R Tbl) (ν : NameVal N) (cap : ℕ) (s : S) (q : R)
    (a : OAct (S → STm N F ℕ) Evt Tbl) (m : SqMsg F) : Option (GSt F R Tbl) :=
  let l := g.fin q ++ (g.pend q).toList
  let ev := fun t : S → STm N F ℕ => (t s).eval ν m (val l)
  let res := match a.get with
    | none => some ((a.keep.map ev).getD m)
    | some (t, k) => Msg.tblFind cap (g.tbl t) (ev k)
  if (a.checks.all fun c => (ev c).isTrue) && res.isSome then
    some ⟨Function.update g.fin q l, Function.update g.pend q res, Function.update g.inp q m,
      match a.ins with
      | none => g.tbl
      | some (t, k, v) =>
        Function.update g.tbl t (.pair (.bool true) (.pair (.pair (ev k) (ev v)) (g.tbl t)))⟩
  else none

end GSt

variable {N : NameSig} {F : FunSig N} {S : Type}

/-- **The centralised run of a session** on a network that forwards every message: the state
after the statement, `none` when a lookup or a check fails. The message of a communication is
the term of the sender at its input and the values of its finished blocks. -/
noncomputable def OStmt.denote [DecidableEq R] [DecidableEq Tbl] (ν : NameVal N) (cap : ℕ)
    (s : S) : OStmt (S → STm N F ℕ) R Evt Tbl → GSt F R Tbl → Option (GSt F R Tbl)
  | .done, g => some g
  | .start p a c, g => (g.activate ν cap s p a .empty).bind (c.denote ν cap s)
  | .comm p q t a c, g =>
    (g.activate ν cap s q a ((t s).eval ν (g.inp p) (GSt.val (g.fin p)))).bind (c.denote ν cap s)

/-- A connected statement: it starts one role, and the sender of every communication is the
role of the block in progress, distinct from the receiver. -/
def OStmt.Conn : OStmt T R Evt Tbl → Option R → Prop
  | .done, _ => True
  | .start p _ s, l => l = none ∧ s.Conn (some p)
  | .comm p q _ _ s, l => l = some p ∧ p ≠ q ∧ s.Conn (some q)

/-- The activations of the forwarding adversary: the block of the started role and of the
receiver of every communication, `n r` being the number of blocks of `r` already activated. -/
def OStmt.order [DecidableEq R] : OStmt T R Evt Tbl → (R → ℕ) → List (R × ℕ)
  | .done, _ => []
  | .start p _ s, n => (p, n p) :: s.order (Function.update n p (n p + 1))
  | .comm _ q _ _ s, n => (q, n q) :: s.order (Function.update n q (n q + 1))

/-! ## The blocks met by the forwarding adversary -/

/-- The term sent first by a statement, if it begins with a communication. -/
def OStmt.nextOut : OStmt T R Evt Tbl → Option T
  | .comm _ _ t _ _ => some t
  | _ => none

/-- **Alignment.** The blocks `B r` of every role are finished blocks followed by the blocks of
the residual statement `c` from a block in progress, `n r` counts the blocks already activated,
and the block in progress of the role `l` has no output yet. -/
def OStmt.Aligned [DecidableEq R] (B : R → List (OBlk T Evt Tbl)) (c : OStmt T R Evt Tbl)
    (l : Option R) (n : R → ℕ) : Prop :=
  ∀ r, ∃ (pre : List (OBlk T Evt Tbl)) (cur : Option (OBlk T Evt Tbl)),
    B r = pre ++ c.blocksFrom r cur ∧ n r = pre.length + cur.toList.length ∧
      (l = some r → ∃ a, cur = some ⟨a, none⟩)

/-- A block in progress that has its output is the first of the remaining blocks. -/
theorem OStmt.blocksFrom_some [DecidableEq R] (r : R) (a : OAct T Evt Tbl) (t : T)
    (c : OStmt T R Evt Tbl) :
    ∃ tl, c.blocksFrom r (some ⟨a, some t⟩) = ⟨a, some t⟩ :: tl := by
  induction c with
  | done => simp [blocksFrom]
  | start p b c ih => grind [blocksFrom]
  | comm p q u b c ih => grind [blocksFrom]

/-- The block in progress of the active role is the first of its remaining blocks, and its
output is the term sent next. -/
theorem OStmt.blocksFrom_active [DecidableEq R] (r : R) (a : OAct T Evt Tbl)
    (c : OStmt T R Evt Tbl) (hc : c.Conn (some r)) :
    ∃ tl, c.blocksFrom r (some ⟨a, none⟩) = ⟨a, c.nextOut⟩ :: tl := by
  cases c with
  | done => simp [blocksFrom, nextOut]
  | start p b c => simp [Conn] at hc
  | comm p q u b c =>
    have h := c.blocksFrom_some r a u
    grind [blocksFrom, nextOut, Conn]

/-- **The activation of a start meets its block.** -/
theorem OStmt.Aligned.start [DecidableEq R] {B : R → List (OBlk T Evt Tbl)} {p : R}
    {a : OAct T Evt Tbl} {c : OStmt T R Evt Tbl} {l : Option R} {n : R → ℕ}
    (h : (OStmt.start p a c).Aligned B l n) (hc : (OStmt.start p a c).Conn l) :
    (B p)[n p]? = some ⟨a, c.nextOut⟩ ∧
      c.Aligned B (some p) (Function.update n p (n p + 1)) := by
  constructor
  · obtain ⟨pre, cur, hB, hn, -⟩ := h p
    obtain ⟨tl, ht⟩ := c.blocksFrom_active p a hc.2
    simp [hB, hn, blocksFrom, ht]
  · intro r
    obtain ⟨pre, cur, hB, hn, -⟩ := h r
    rcases eq_or_ne r p with rfl | hr
    · refine ⟨pre ++ cur.toList, some ⟨a, none⟩, ?_, ?_, ?_⟩ <;> simp [hB, hn, blocksFrom]
    · refine ⟨pre, cur, ?_, ?_, ?_⟩ <;> grind [blocksFrom]

/-- **The activation of a reception meets its block.** -/
theorem OStmt.Aligned.comm [DecidableEq R] {B : R → List (OBlk T Evt Tbl)} {p q : R} {t : T}
    {a : OAct T Evt Tbl} {c : OStmt T R Evt Tbl} {l : Option R} {n : R → ℕ}
    (h : (OStmt.comm p q t a c).Aligned B l n) (hc : (OStmt.comm p q t a c).Conn l) :
    (B q)[n q]? = some ⟨a, c.nextOut⟩ ∧
      c.Aligned B (some q) (Function.update n q (n q + 1)) := by
  constructor
  · obtain ⟨pre, cur, hB, hn, -⟩ := h q
    obtain ⟨tl, ht⟩ := c.blocksFrom_active q a hc.2.2
    simp [hB, hn, blocksFrom, ht]
  · intro r
    obtain ⟨pre, cur, hB, hn, ho⟩ := h r
    rcases eq_or_ne r q with rfl | hr
    · refine ⟨pre ++ cur.toList, some ⟨a, none⟩, ?_, ?_, ?_⟩ <;> simp [hB, hn, blocksFrom]
    · rcases eq_or_ne r p with rfl | hp
      · obtain ⟨b, rfl⟩ := ho hc.1
        refine ⟨pre, some ⟨b, some t⟩, ?_, ?_, ?_⟩ <;> grind [blocksFrom]
      · refine ⟨pre, cur, ?_, ?_, by grind⟩ <;> simp_all [blocksFrom]

/-- **The schedule stays within the blocks.** On a statement connected at `l` whose blocks are
aligned, every index of the schedule of the forwarding adversary is that of a block. -/
theorem OStmt.order_lt [DecidableEq R] {B : R → List (OBlk T Evt Tbl)} (c : OStmt T R Evt Tbl)
    {l : Option R} {n : R → ℕ} (hc : c.Conn l) (h : c.Aligned B l n) :
    ∀ x ∈ c.order n, x.2 < (B x.1).length := by
  induction c generalizing l n with
  | done => simp [OStmt.order]
  | start p a s ih =>
    obtain ⟨hb, h'⟩ := h.start hc
    refine List.forall_mem_cons.2 ⟨?_, ih hc.2 h'⟩
    grind
  | comm p q t a s ih =>
    obtain ⟨hb, h'⟩ := h.comm hc
    refine List.forall_mem_cons.2 ⟨?_, ih hc.2.2 h'⟩
    grind

namespace OChor

variable (C : OChor N F)

/-- The blocks of the roles are aligned with the body, with no block activated. -/
theorem aligned_body : C.body.Aligned C.blocks none (fun _ => 0) :=
  fun _ => ⟨[], none, rfl, rfl, by simp⟩

/-- On a connected choreography, every index of the schedule of the forwarding adversary is that
of a block of the role. -/
theorem order_lt_len (hC : C.body.Conn none) :
    ∀ x ∈ C.body.order (fun _ => 0), x.2 < C.len x.1 :=
  C.body.order_lt hC C.aligned_body

/-- The outputs of the cell protocol of the flow under the forwarding adversary: the success
actions `l` of session `s` in order, each on the output of the previous one, from the state
`st` and the input `m`. -/
noncomputable def fwd (ν : NameVal N) (s : C.S) : List (C.R × ℕ) →
    SqHist F C.actSig × SqStore F C.toFlow.cellsP → SqMsg F → List (SqOut F)
  | [], _, _ => []
  | (r, k) :: l, st, m =>
    if h : k < C.len r then
      (C.toFlow.toSqSP.stepKS ν st ⟨⟨r, ⟨k, h⟩, true⟩, s, m⟩).2 ::
        fwd ν s l (C.toFlow.toSqSP.stepKS ν st ⟨⟨r, ⟨k, h⟩, true⟩, s, m⟩).1
          (C.toFlow.toSqSP.stepKS ν st ⟨⟨r, ⟨k, h⟩, true⟩, s, m⟩).2.2
    else []

/-- **The relation between the centralised run and the cell protocol** for the session `s`, with
`n r` blocks of `r` activated: `exec` holds, the executed success actions of the session are
those of the activated blocks, their cells hold the values recorded in `g`, the cells of the
tables hold the tables of `g`, and the phase cell is not set. -/
structure RelF (s : C.S) (g : GSt F C.R C.Tbl) (n : C.R → ℕ)
    (st : SqHist F C.actSig × SqStore F C.toFlow.cellsP) : Prop where
  /-- The value of `exec`. -/
  exec : histExec st.1 = true
  /-- The number of activated blocks. -/
  num : ∀ r, n r = (g.fin r ++ (g.pend r).toList).length
  /-- The executed success actions. -/
  keys : ∀ (r : C.R) (k : Fin (C.len r)),
    (⟨⟨r, k, true⟩, s⟩ : (a : C.actSig.Act) × C.actSig.Ix a) ∈ st.1.map Entry.key ↔ k.val < n r
  /-- The cells of the activated blocks. -/
  cells : ∀ (r : C.R) (k : Fin (C.len r)), k.val < n r →
    rdV st.2 (C.toFlow.blkC ⟨r, s⟩ k) = GSt.val (g.fin r ++ (g.pend r).toList) k
  /-- The cells of the tables. -/
  tbl : ∀ t : C.Tbl, rdV st.2 (C.toFlow.tblC t) = g.tbl t
  /-- The phase cell. -/
  phase : (rdV st.2 C.toFlow.phC).isTrue = false

/-- The initial states are related. -/
theorem relF_init (s : C.S) : C.RelF s GSt.init (fun _ => 0) ([], fun _ => none) := by
  constructor <;> simp [GSt.init, histExec, rdV, Msg.isTrue]

/-- A term of block `b` evaluates at the values of the earlier blocks as the term of the body. -/
theorem eval_tm (ν : NameVal N) (s : C.S) (b : ℕ) (m : SqMsg F) (ρ : Fin b → SqMsg F)
    (l : List (SqMsg F)) (hl : b = l.length) (hρ : ∀ j, ρ j = GSt.val l j)
    (t : C.S → STm N F ℕ) : (C.tm s b t).eval ν m ρ = (t s).eval ν m (GSt.val l) := by
  have h : (fun k => (scope (N := N) (F := F) b k).eval ν m ρ) = GSt.val l := by
    funext k
    unfold scope
    split
    · simp [STm.eval, hρ]
    · grind [STm.eval, GSt.val]
  simp [tm, STm.eval_bind, h]

/-- The value recorded by the actions `a` on the input `m` after the values `l`, or `none` when
the lookup or a check fails. -/
noncomputable def actV (ν : NameVal N) (s : C.S) (tbl : C.Tbl → SqMsg F) (l : List (SqMsg F))
    (a : OAct (C.S → STm N F ℕ) C.Evt C.Tbl) (m : SqMsg F) : Option (SqMsg F) :=
  if (a.checks.all fun c => ((c s).eval ν m (GSt.val l)).isTrue) = true then
    match a.get with
    | none => some ((a.keep.map fun t => (t s).eval ν m (GSt.val l)).getD m)
    | some (t, k) => Msg.tblFind C.cap (tbl t) ((k s).eval ν m (GSt.val l))
  else none

section Block

variable (ν : NameVal N) (s : C.S) (r : C.R) (b : Fin (C.len r))
  (a : OAct (C.S → STm N F ℕ) C.Evt C.Tbl) (o : Option (C.S → STm N F ℕ))
  (hb : (C.blocks r)[b.val] = ⟨a, o⟩) (m : SqMsg F) (ρ : Fin b.val → SqMsg F)
  (l : List (SqMsg F)) (hl : b.val = l.length) (hρ : ∀ j, ρ j = GSt.val l j)

include hb hl hρ

/-- The guard of a block of the flow is the conjunction of the checks of its actions. -/
theorem guardV_toFlow : C.toFlow.guardV ⟨r, s⟩ b ν m ρ =
    a.checks.all fun c => ((c s).eval ν m (GSt.val l)).isTrue := by
  have hE := C.eval_tm ν s b.val m ρ l hl hρ
  simp [FlowDescP.guardV, Block.isTrue_eval_guard, toFlow, toFlowD, hb, Check.tm, hE,
    List.all_map, Function.comp_def]

/-- The recorded term of a block of the flow is that of its actions. -/
theorem keepV_toFlow : C.toFlow.keepV ⟨r, s⟩ b ν m ρ =
    (a.keep.map fun t => (t s).eval ν m (GSt.val l)).getD m := by
  have hE := C.eval_tm ν s b.val m ρ l hl hρ
  simp [FlowDescP.keepV, toFlow, hb, hE, Function.comp_def]

/-- The lookup of a block of the flow is that of its actions. -/
theorem getArg_toFlow : C.toFlow.getArg ⟨r, s⟩ b ν m ρ =
    a.get.map fun g => (g.1, (g.2 s).eval ν m (GSt.val l)) := by
  have hE := C.eval_tm ν s b.val m ρ l hl hρ
  simp [FlowDescP.getArg, toFlow, hb, hE, Function.comp_def]

/-- The insertion of a block of the flow is that of its actions. -/
theorem insArg_toFlow : C.toFlow.insArg ⟨r, s⟩ b ν m ρ = a.ins.map fun g =>
    (g.1, (g.2.1 s).eval ν m (GSt.val l), (g.2.2 s).eval ν m (GSt.val l)) := by
  have hE := C.eval_tm ν s b.val m ρ l hl hρ
  simp [FlowDescP.insArg, toFlow, hb, hE, Function.comp_def]

/-- The output of a block of the flow is that of the block of the role. -/
theorem out_toFlow : (C.toFlow.T.D.blk r s b).out.eval ν m ρ =
    (o.map fun t => (t s).eval ν m (GSt.val l)).getD (.bool true) := by
  have hE := C.eval_tm ν s b.val m ρ l hl hρ
  cases o <;> simp [toFlow, toFlowD, hb, hE, STm.eval]

/-- The block of the flow records the value of its actions. -/
theorem blockV_toFlow (tbl : C.Tbl → SqMsg F) (w : SqStore F C.toFlow.cellsP)
    (ht : ∀ t : C.Tbl, rdV w (C.toFlow.tblC t) = tbl t)
    (hp : (rdV w C.toFlow.phC).isTrue = false) :
    C.toFlow.blockV ⟨r, s⟩ b ν m ρ w = C.actV ν s tbl l a m := by
  have hP : C.toFlow.phase r s b = false := rfl
  have hC : C.toFlow.T.cap = C.cap := rfl
  unfold FlowDescP.blockV actV
  rw [C.guardV_toFlow ν s r b a o hb m ρ l hl hρ, C.keepV_toFlow ν s r b a o hb m ρ l hl hρ,
    C.getArg_toFlow ν s r b a o hb m ρ l hl hρ]
  rcases hg : a.get with _ | ⟨t, k⟩ <;> simp [hp, hP, hC, FlowDescP.getV, ht]

end Block

/-- The state after role `q` has recorded the value `v` with the actions `a` on the input `m`. -/
noncomputable def recG (ν : NameVal N) (s : C.S) (g : GSt F C.R C.Tbl) (q : C.R)
    (a : OAct (C.S → STm N F ℕ) C.Evt C.Tbl) (m v : SqMsg F) : GSt F C.R C.Tbl :=
  let l := g.fin q ++ (g.pend q).toList
  { fin := Function.update g.fin q l
    pend := Function.update g.pend q (some v)
    inp := Function.update g.inp q m
    tbl := match a.ins with
      | none => g.tbl
      | some (t, k, u) => Function.update g.tbl t (.pair (.bool true)
          (.pair (.pair ((k s).eval ν m (GSt.val l)) ((u s).eval ν m (GSt.val l))) (g.tbl t))) }

/-- An activation of the centralised run records the value of its actions. -/
theorem activate_eq (ν : NameVal N) (s : C.S) (g : GSt F C.R C.Tbl) (q : C.R)
    (a : OAct (C.S → STm N F ℕ) C.Evt C.Tbl) (m : SqMsg F) :
    g.activate ν C.cap s q a m =
      (C.actV ν s g.tbl (g.fin q ++ (g.pend q).toList) a m).map (C.recG ν s g q a m) := by
  unfold GSt.activate actV recG
  rcases a.get with _ | ⟨t, k⟩
  · grind
  · cases hf : Msg.tblFind C.cap (g.tbl t)
      ((k s).eval ν m (GSt.val (g.fin q ++ (g.pend q).toList))) <;> grind

/-- The dependencies of the cell protocol of the flow: the success action of the block before. -/
theorem dep_toFlow (x y : C.actSig.Act) (i : C.actSig.Ix x) (j : C.actSig.Ix y) :
    C.toFlow.toSqSP.dep x i y j = true ↔
      ((C.toFlow.T.D.pos y).val + 1 = (C.toFlow.T.D.pos x).val ∧ C.toFlow.T.D.ok y = true) ∧
        C.toFlow.T.D.sessOf ⟨x, i⟩ = C.toFlow.T.D.sessOf ⟨y, j⟩ := by
  simp [FlowDesc.toSq, FlowDesc.sessOf]

section Step

variable {C} {ν : NameVal N} {s : C.S} {g : GSt F C.R C.Tbl} {n : C.R → ℕ}
  {st : SqHist F C.actSig × SqStore F C.toFlow.cellsP} (hR : C.RelF s g n st) {q : C.R}
  (h : n q < C.len q) {a : OAct (C.S → STm N F ℕ) C.Evt C.Tbl} {o : Option (C.S → STm N F ℕ)}
  (hb : (C.blocks q)[n q] = ⟨a, o⟩) (m : SqMsg F)

include hR

/-- The values in the cells of the earlier blocks are the recorded values. -/
theorem RelF.curV (j : Fin (n q)) :
    C.toFlow.curV st.2 ⟨(⟨q, ⟨n q, h⟩, true⟩ : C.actSig.Act), s⟩ j =
      GSt.val (g.fin q ++ (g.pend q).toList) j :=
  hR.cells q ⟨j, j.isLt.trans h⟩ j.isLt

/-- **The next block of a role is enabled.** -/
theorem RelF.enabled : C.toFlow.toSqSP.Enabled st.1 (⟨q, ⟨n q, h⟩, true⟩ : C.actSig.Act) s := by
  constructor
  · exact fun hm => lt_irrefl _ ((hR.keys q ⟨n q, h⟩).1 hm)
  · intro x j hd
    obtain ⟨⟨hk, hc⟩, hs⟩ := (C.dep_toFlow _ x s j).1 hd
    obtain ⟨r, k, c⟩ := x
    obtain rfl : c = true := hc
    cases hs
    exact (hR.keys q k).2 (Nat.lt_of_succ_le (le_of_eq hk))

/-- **The relation is preserved.** An executed success action of the next block of `q`, with the
writes of a block that records `v`, relates the state after recording `v`. -/
theorem RelF.next {v : SqMsg F} (y : Entry C.actSig (SqMsg F))
    (hk : y.key = ⟨⟨q, ⟨n q, h⟩, true⟩, s⟩) (he : y.exec = true) :
    C.RelF s (C.recG ν s g q a m v) (Function.update n q (n q + 1))
      (y :: st.1, C.toFlow.succW ⟨q, s⟩ ⟨n q, h⟩ v (a.ins.map fun g' =>
        (g'.1, (g'.2.1 s).eval ν m (GSt.val (g.fin q ++ (g.pend q).toList)),
          (g'.2.2 s).eval ν m (GSt.val (g.fin q ++ (g.pend q).toList)))) st.2) := by
  have hl : n q = (g.fin q ++ (g.pend q).toList).length := hR.num q
  constructor
  case exec => simp [histExec, he]
  case num =>
    intro r
    by_cases hr : r = q
    · subst hr
      simp [recG, hl, Nat.add_assoc]
    · simp [recG, hr, hR.num r]
  case keys =>
    intro r k
    have e : (⟨⟨r, k, true⟩, s⟩ : (a : C.actSig.Act) × C.actSig.Ix a) =
        ⟨⟨q, ⟨n q, h⟩, true⟩, s⟩ ↔ r = q ∧ k.val = n q := by
      constructor
      · intro he'
        have h1 := congrArg (fun x : (a : C.actSig.Act) × C.actSig.Ix a =>
          (⟨x.1.1, x.1.2.1.val⟩ : C.R × ℕ)) he'
        exact Prod.mk.inj h1
      · rintro ⟨rfl, hk'⟩
        obtain rfl : k = ⟨n r, h⟩ := Fin.ext hk'
        rfl
    simp only [List.map_cons, List.mem_cons, hk, e, hR.keys]
    by_cases hr : r = q
    · subst hr
      simp
      omega
    · simp [hr]
  case cells =>
    intro r k hlt
    by_cases hr : r = q
    · subst hr
      by_cases hk' : k.val = n r
      · obtain rfl : k = ⟨n r, h⟩ := Fin.ext hk'
        refine (C.toFlow.rdV_succW_self st.2 ⟨r, s⟩ ⟨n r, h⟩ v _).trans ?_
        simp [recG, GSt.val, hl]
      · have hlt' : k.val < n r := by
          simp at hlt
          omega
        refine (C.toFlow.rdV_succW_of_ne st.2 ⟨r, s⟩ ⟨n r, h⟩ v _ ⟨r, s⟩ k
          (fun e => hk' (congrArg (fun p => p.2.val) e))).trans ((hR.cells r k hlt').trans ?_)
        simp only [recG, Function.update_self, GSt.val, Option.toList_some]
        rw [List.getElem?_append_left (hlt'.trans_eq hl)]
    · refine (C.toFlow.rdV_succW_of_ne st.2 ⟨q, s⟩ ⟨n q, h⟩ v _ ⟨r, s⟩ k
        (fun e => hr (congrArg (fun p => p.1.1) e))).trans
          ((hR.cells r k (by simpa [hr] using hlt)).trans ?_)
      simp [recG, hr]
  case tbl =>
    intro t
    have hw : ∀ t' : C.Tbl, rdV (wrV st.2 (C.toFlow.blkC ⟨q, s⟩ ⟨n q, h⟩) v)
        (C.toFlow.tblC t') = g.tbl t' := by
      intro t'
      refine Eq.trans ?_ (hR.tbl t')
      exact congrArg (fun z => Option.getD z (Msg.bool false))
        (Function.update_of_ne (C.toFlow.blkC_ne_tblC _ _ _).symm _ _)
    change rdV (C.toFlow.insW (wrV st.2 (C.toFlow.blkC ⟨q, s⟩ ⟨n q, h⟩) v) _)
      (C.toFlow.tblC t) = (C.recG ν s g q a m v).tbl t
    unfold recG
    rcases a.ins with _ | ⟨t', k, u⟩
    · exact hw t
    · have hinj : C.toFlow.tblC t = C.toFlow.tblC t' → t = t' := by
        intro e
        cases e
        rfl
      by_cases ht : t = t'
      · subst ht
        simp only [Option.map_some, FlowDescP.insW, hw, Function.update_self]
        simp [wrV, rdV]
      · simp only [Option.map_some, FlowDescP.insW, Function.update_of_ne ht]
        refine Eq.trans ?_ (hw t)
        simp [wrV, rdV, mt hinj ht]
  case phase =>
    change (rdV (C.toFlow.insW (wrV st.2 (C.toFlow.blkC ⟨q, s⟩ ⟨n q, h⟩) v) _)
      C.toFlow.phC).isTrue = false
    have htp : ∀ t' : C.Tbl, C.toFlow.phC ≠ C.toFlow.tblC t' := by
      intro t' e
      cases e
    have hbp := (C.toFlow.blkC_ne_phC ⟨q, s⟩ ⟨n q, h⟩).symm
    refine Eq.trans (congrArg Msg.isTrue ?_) hR.phase
    rcases a.ins with _ | ⟨t', k, u⟩
    · simp [FlowDescP.insW, wrV, rdV, hbp]
    · simp [FlowDescP.insW, wrV, rdV, hbp, htp]

include hb

/-- The condition of the next block holds exactly when its actions record a value. -/
theorem RelF.blockV : C.toFlow.blockV ⟨q, s⟩ ⟨n q, h⟩ ν m
    (C.toFlow.curV st.2 ⟨(⟨q, ⟨n q, h⟩, true⟩ : C.actSig.Act), s⟩) st.2 =
      C.actV ν s g.tbl (g.fin q ++ (g.pend q).toList) a m :=
  C.blockV_toFlow ν s q ⟨n q, h⟩ a o hb m _ _ (hR.num q) (hR.curV h) g.tbl st.2 hR.tbl hR.phase

/-- **Failure.** When the actions record no value, the activation does not execute. -/
theorem RelF.step_none
    (hv : C.actV ν s g.tbl (g.fin q ++ (g.pend q).toList) a m = none) :
    (C.toFlow.toSqSP.stepKS ν st ⟨⟨q, ⟨n q, h⟩, true⟩, s, m⟩).2.1 = false := by
  have hE := hR.enabled h
  have hc : C.toFlow.toSqSP.condVal ν st.2 (⟨q, ⟨n q, h⟩, true⟩ : C.actSig.Act) s m = false :=
    (C.toFlow.condVal_ok ν st.2 (⟨q, ⟨n q, h⟩, true⟩ : C.actSig.Act) s m rfl).trans
      (congrArg Option.isSome ((hR.blockV h hb m).trans hv))
  unfold SqProtoS.stepKS
  rw [ite_eq_left hE]
  simp [hc]

/-- **Success.** When the actions record `v`, the activation executes, outputs the output of its
block, and enters its instance and the values of the block in the history and the store. -/
theorem RelF.step_some {v : SqMsg F}
    (hv : C.actV ν s g.tbl (g.fin q ++ (g.pend q).toList) a m = some v) :
    ∃ y : Entry C.actSig (SqMsg F), y.key = ⟨⟨q, ⟨n q, h⟩, true⟩, s⟩ ∧ y.exec = true ∧
      C.toFlow.toSqSP.stepKS ν st ⟨⟨q, ⟨n q, h⟩, true⟩, s, m⟩ =
        ((y :: st.1, C.toFlow.succW ⟨q, s⟩ ⟨n q, h⟩ v (a.ins.map fun g' =>
            (g'.1, (g'.2.1 s).eval ν m (GSt.val (g.fin q ++ (g.pend q).toList)),
              (g'.2.2 s).eval ν m (GSt.val (g.fin q ++ (g.pend q).toList)))) st.2),
          (true, (o.map fun t => (t s).eval ν m
            (GSt.val (g.fin q ++ (g.pend q).toList))).getD (.bool true))) := by
  have hE := hR.enabled h
  have hB := (hR.blockV h hb m).trans hv
  have hc : C.toFlow.toSqSP.condVal ν st.2 (⟨q, ⟨n q, h⟩, true⟩ : C.actSig.Act) s m = true :=
    (C.toFlow.condVal_ok ν st.2 (⟨q, ⟨n q, h⟩, true⟩ : C.actSig.Act) s m rfl).trans
      (congrArg Option.isSome hB)
  have ho := (C.toFlow.outVal_ok ν st.2 (⟨q, ⟨n q, h⟩, true⟩ : C.actSig.Act) s m rfl).trans
    (C.out_toFlow ν s q ⟨n q, h⟩ a o hb m _ _ (hR.num q) (hR.curV h))
  have hu := C.toFlow.updStore_ok ν st.2 (⟨q, ⟨n q, h⟩, true⟩ : C.actSig.Act) s m rfl v hB
  have hi := C.insArg_toFlow ν s q ⟨n q, h⟩ a o hb m _ _ (hR.num q) (hR.curV h)
  refine ⟨⟨⟨q, ⟨n q, h⟩, true⟩, s, m, true, (o.map fun t => (t s).eval ν m
    (GSt.val (g.fin q ++ (g.pend q).toList))).getD (.bool true)⟩, rfl, rfl, Eq.trans ?_
      (congrArg (fun i => ((_, C.toFlow.succW ⟨q, s⟩ ⟨n q, h⟩ v i st.2), (true, _))) hi)⟩
  unfold SqProtoS.stepKS
  rw [ite_eq_left hE]
  simp only [hR.exec, hc, Bool.and_true, ite_true, ho, hu]
  rfl

end Step

/-- **One activation.** The centralised run of an activation followed by `k` does not fail
exactly when the success action of the next block of `q` and the rest of the schedule execute,
given the equivalence for `k` on related states. -/
theorem activate_fwd (ν : NameVal N) (s : C.S) {g : GSt F C.R C.Tbl} {n : C.R → ℕ}
    {st : SqHist F C.actSig × SqStore F C.toFlow.cellsP} (hR : C.RelF s g n st) {q : C.R}
    (h : n q < C.len q) {a : OAct (C.S → STm N F ℕ) C.Evt C.Tbl}
    {o : Option (C.S → STm N F ℕ)} (hb : (C.blocks q)[n q] = ⟨a, o⟩) (m : SqMsg F)
    (rest : List (C.R × ℕ)) (k : GSt F C.R C.Tbl → Option (GSt F C.R C.Tbl))
    (hk : ∀ (v : SqMsg F) (st' : SqHist F C.actSig × SqStore F C.toFlow.cellsP),
      C.RelF s (C.recG ν s g q a m v) (Function.update n q (n q + 1)) st' →
      ((k (C.recG ν s g q a m v)).isSome ↔ ∀ x ∈ C.fwd ν s rest st'
        ((o.map fun t => (t s).eval ν m (GSt.val (g.fin q ++ (g.pend q).toList))).getD
          (.bool true)), x.1 = true)) :
    ((g.activate ν C.cap s q a m).bind k).isSome ↔
      ∀ x ∈ C.fwd ν s ((q, n q) :: rest) st m, x.1 = true := by
  rw [activate_eq]
  cases hv : C.actV ν s g.tbl (g.fin q ++ (g.pend q).toList) a m with
  | none =>
    have h1 := hR.step_none h hb m hv
    simp only [Option.map_none, Option.bind_none, Option.isSome_none, Bool.false_eq_true,
      false_iff]
    intro hx
    have e : C.fwd ν s ((q, n q) :: rest) st m =
        (C.toFlow.toSqSP.stepKS ν st ⟨⟨q, ⟨n q, h⟩, true⟩, s, m⟩).2 ::
          C.fwd ν s rest (C.toFlow.toSqSP.stepKS ν st ⟨⟨q, ⟨n q, h⟩, true⟩, s, m⟩).1
            (C.toFlow.toSqSP.stepKS ν st ⟨⟨q, ⟨n q, h⟩, true⟩, s, m⟩).2.2 := dite_eq_left h
    rw [e] at hx
    exact Bool.false_ne_true (h1.symm.trans (hx _ List.mem_cons_self))
  | some v =>
    obtain ⟨y, hk1, hk2, hs⟩ := hR.step_some h hb m hv
    have e : C.fwd ν s ((q, n q) :: rest) st m =
        (true, (o.map fun t => (t s).eval ν m
            (GSt.val (g.fin q ++ (g.pend q).toList))).getD (.bool true)) ::
          C.fwd ν s rest (y :: st.1, C.toFlow.succW ⟨q, s⟩ ⟨n q, h⟩ v (a.ins.map fun g' =>
            (g'.1, (g'.2.1 s).eval ν m (GSt.val (g.fin q ++ (g.pend q).toList)),
              (g'.2.2 s).eval ν m (GSt.val (g.fin q ++ (g.pend q).toList)))) st.2)
            ((o.map fun t => (t s).eval ν m
              (GSt.val (g.fin q ++ (g.pend q).toList))).getD (.bool true)) :=
      (dite_eq_left h).trans (congrArg (fun z => z.2 :: C.fwd ν s rest z.1 z.2.2) hs)
    rw [e]
    simp only [Option.map_some, Option.bind_some, List.forall_mem_cons, true_and]
    exact hk v _ (hR.next h m y hk1 hk2)

/-- The equivalence of `honest_run` from related states, for a residual statement connected at
`l` whose input `m` is the message sent next. -/
theorem honest_run_from (ν : NameVal N) (s : C.S) (c : OStmt (C.S → STm N F ℕ) C.R C.Evt C.Tbl)
    {l : Option C.R} {g : GSt F C.R C.Tbl} {n : C.R → ℕ}
    {st : SqHist F C.actSig × SqStore F C.toFlow.cellsP} {m : SqMsg F} (hc : c.Conn l)
    (hA : c.Aligned C.blocks l n) (hR : C.RelF s g n st) (h0 : l = none → m = .empty)
    (hm : ∀ t p, c.nextOut = some t → l = some p →
      m = (t s).eval ν (g.inp p) (GSt.val (g.fin p))) :
    (c.denote ν C.cap s g).isSome ↔ ∀ o ∈ C.fwd ν s (c.order n) st m, o.1 = true := by
  induction c generalizing l g n st m with
  | done => simp [OStmt.denote, OStmt.order, fwd]
  | start p a c ih =>
    obtain ⟨rfl, hc'⟩ := hc
    obtain ⟨hb, hA'⟩ := hA.start (c := c) (l := none) ⟨rfl, hc'⟩
    obtain rfl := h0 rfl
    have hlt : n p < C.len p := (List.getElem?_eq_some_iff.1 hb).1
    have hb' : (C.blocks p)[n p] = ⟨a, c.nextOut⟩ := (List.getElem?_eq_some_iff.1 hb).2
    refine C.activate_fwd ν s hR hlt hb' .empty _ _ (fun v st' hR' => ?_)
    refine ih (l := some p) hc' hA' hR' (by simp) (fun t p' ht hp' => ?_)
    obtain rfl := Option.some.inj hp'
    simp [recG, ht]
  | comm p q t a c ih =>
    obtain ⟨rfl, hpq, hc'⟩ := hc
    obtain ⟨hb, hA'⟩ := hA.comm (c := c) (l := some p) ⟨rfl, hpq, hc'⟩
    obtain rfl := hm t p rfl rfl
    have hlt : n q < C.len q := (List.getElem?_eq_some_iff.1 hb).1
    have hb' : (C.blocks q)[n q] = ⟨a, c.nextOut⟩ := (List.getElem?_eq_some_iff.1 hb).2
    refine C.activate_fwd ν s hR hlt hb' _ _ _ (fun v st' hR' => ?_)
    refine ih (l := some q) hc' hA' hR' (by simp) (fun t' q' ht hq' => ?_)
    obtain rfl := Option.some.inj hq'
    simp [recG, ht]

/-- When every index of the schedule is that of a block, the cell protocol has one output for
each activation of the schedule. -/
theorem length_fwd (ν : NameVal N) (s : C.S) (l : List (C.R × ℕ))
    (hl : ∀ x ∈ l, x.2 < C.len x.1) (st : SqHist F C.actSig × SqStore F C.toFlow.cellsP)
    (m : SqMsg F) : (C.fwd ν s l st m).length = l.length := by
  induction l generalizing st m with
  | nil => simp [fwd]
  | cons x l ih =>
    obtain ⟨r, k⟩ := x
    have hk : k < C.len r := hl (r, k) List.mem_cons_self
    have hl' : ∀ x ∈ l, x.2 < C.len x.1 := by simp_all
    simp [fwd, hk, ih hl']

/-- **The first block of a role session.** When its success action has not been executed, `exec`
holds, the phase cell is not set and the actions of the block, without insertion, record `v`,
the activation executes, outputs the output of the block and writes `v` to the cell of the
block. -/
theorem step_first (ν : NameVal N) (s : C.S) (q : C.R) (h : 0 < C.len q)
    {a : OAct (C.S → STm N F ℕ) C.Evt C.Tbl} {o : Option (C.S → STm N F ℕ)}
    (hb : (C.blocks q)[0] = ⟨a, o⟩) (hins : a.ins = none)
    (st : SqHist F C.actSig × SqStore F C.toFlow.cellsP) (m v : SqMsg F)
    (hx : histExec st.1 = true)
    (hfresh : (⟨⟨q, ⟨0, h⟩, true⟩, s⟩ : (a : C.actSig.Act) × C.actSig.Ix a) ∉ st.1.map Entry.key)
    (hp : (rdV st.2 C.toFlow.phC).isTrue = false)
    (hv : C.actV ν s (fun t => rdV st.2 (C.toFlow.tblC t)) [] a m = some v) :
    ∃ y : Entry C.actSig (SqMsg F), y.key = ⟨⟨q, ⟨0, h⟩, true⟩, s⟩ ∧ y.exec = true ∧
      C.toFlow.toSqSP.stepKS ν st ⟨⟨q, ⟨0, h⟩, true⟩, s, m⟩ =
        ((y :: st.1, wrV st.2 (C.toFlow.blkC ⟨q, s⟩ ⟨0, h⟩) v),
          (true, (o.map fun t => (t s).eval ν m (GSt.val [])).getD (.bool true))) := by
  have hE : C.toFlow.toSqSP.Enabled st.1 (⟨q, ⟨0, h⟩, true⟩ : C.actSig.Act) s := by
    refine ⟨hfresh, fun x j hd => ?_⟩
    obtain ⟨⟨hk, -⟩, -⟩ := (C.dep_toFlow _ x s j).1 hd
    exact absurd hk (Nat.succ_ne_zero _)
  have hρ : ∀ j, C.toFlow.curV st.2 ⟨(⟨q, ⟨0, h⟩, true⟩ : C.actSig.Act), s⟩ j =
      GSt.val ([] : List (SqMsg F)) j := fun j => absurd j.isLt (Nat.not_lt_zero _)
  have hB := (C.blockV_toFlow ν s q ⟨0, h⟩ a o hb m _ [] rfl hρ _ st.2 (fun _ => rfl) hp).trans hv
  have hc : C.toFlow.toSqSP.condVal ν st.2 (⟨q, ⟨0, h⟩, true⟩ : C.actSig.Act) s m = true :=
    (C.toFlow.condVal_ok ν st.2 (⟨q, ⟨0, h⟩, true⟩ : C.actSig.Act) s m rfl).trans
      (congrArg Option.isSome hB)
  have ho : C.toFlow.toSqSP.outVal ν st.2 (⟨q, ⟨0, h⟩, true⟩ : C.actSig.Act) s m =
      (o.map fun t => (t s).eval ν m (GSt.val [])).getD (.bool true) :=
    (C.toFlow.outVal_ok ν st.2 (⟨q, ⟨0, h⟩, true⟩ : C.actSig.Act) s m rfl).trans
      (C.out_toFlow ν s q ⟨0, h⟩ a o hb m _ [] rfl hρ)
  have hu : C.toFlow.toSqSP.updStore ν st.2 (⟨q, ⟨0, h⟩, true⟩ : C.actSig.Act) s m =
      wrV st.2 (C.toFlow.blkC ⟨q, s⟩ ⟨0, h⟩) v := by
    have hi := (C.insArg_toFlow ν s q ⟨0, h⟩ a o hb m _ [] rfl hρ).trans
      (congrArg (Option.map _) hins)
    exact (C.toFlow.updStore_ok ν st.2 (⟨q, ⟨0, h⟩, true⟩ : C.actSig.Act) s m rfl v hB).trans
      (congrArg (fun i => C.toFlow.succW ⟨q, s⟩ ⟨0, h⟩ v i st.2) hi)
  refine ⟨⟨⟨q, ⟨0, h⟩, true⟩, s, m, true,
    (o.map fun t => (t s).eval ν m (GSt.val [])).getD (.bool true)⟩, rfl, rfl, ?_⟩
  unfold SqProtoS.stepKS
  rw [ite_eq_left hE]
  simp only [hx, hc, Bool.and_true, ite_true, ho, hu]

/-- **Projection on the forwarding network.** On a connected choreography, the centralised run
of a session does not fail exactly when every activation of the forwarding adversary in that
session executes. The right side ranges over one output for each activation of the schedule
(`length_fwd_order`), so it does not hold vacuously. -/
theorem honest_run (hC : C.body.Conn none) (ν : NameVal N) (s : C.S) :
    (C.body.denote ν C.cap s GSt.init).isSome ↔
      ∀ o ∈ C.fwd ν s (C.body.order fun _ => 0) ([], fun _ => none) .empty, o.1 = true :=
  C.honest_run_from ν s C.body hC C.aligned_body (C.relF_init s) (fun _ => rfl) (by simp)

/-- On a connected choreography, the forwarding adversary has one output for each activation of
its schedule. -/
theorem length_fwd_order (hC : C.body.Conn none) (ν : NameVal N) (s : C.S)
    (st : SqHist F C.actSig × SqStore F C.toFlow.cellsP) (m : SqMsg F) :
    (C.fwd ν s (C.body.order fun _ => 0) st m).length = (C.body.order fun _ => 0).length :=
  C.length_fwd ν s _ (C.order_lt_len hC) st m

end OChor

/-! ## A replay check

One-message authentication with a shared key and no freshness: `A → B : ⟨n, k⟩`, and `B` accepts
`n` when the second component is `k`. Sessions are indexed by `Bool`. -/

namespace Replay

/-- The names: the nonce of a session (symbol `false`) and the key (symbol `true`). -/
def Nm : NameSig where
  Sym := Bool
  Idx _ := Bool
  Val _ := Bool

/-- No function symbol and no hash. -/
def Fs : FunSig Nm where
  D := Unit
  Fn := Empty
  Hs := Empty
  fn e := e.elim
  hash e := e.elim

/-- The message of `A` in session `s`: its nonce and the key, which every session shares. -/
def msg (s : Bool) : STm Nm Fs ℕ := .pair (.name false s) (.name true false)

/-- The choreography: `A` (role `false`) sends its message, `B` (role `true`) checks the key
and accepts the nonce. -/
def chor : OChor Nm Fs where
  R := Bool
  S := Bool
  Evt := Unit
  Tbl := Empty
  cap := 0
  body := .start false {} <| .comm false true msg
    { checks := [fun _ => .eq (.snd .input) (.name true false)]
      event := some ((), [fun _ => .fst .input]) } .done

/-- The action of `A`. -/
def aA : chor.actSig.Act := ⟨false, ⟨0, by decide⟩, true⟩

/-- The action of `B`. -/
def aB : chor.actSig.Act := ⟨true, ⟨0, by decide⟩, true⟩

/-- The outputs of the cell protocol of the flow on a schedule. -/
noncomputable def run (ν : NameVal Nm) : List (SqEv Fs chor.actSig) →
    SqHist Fs chor.actSig × SqStore Fs chor.toFlow.cellsP → List (SqOut Fs)
  | [], _ => []
  | e :: l, st =>
    (chor.toFlow.toSqSP.stepKS ν st e).2 :: run ν l (chor.toFlow.toSqSP.stepKS ν st e).1

/-- A run on a schedule whose first activation reaches `st'` with the output `o`. -/
theorem run_step (ν : NameVal Nm) {e : SqEv Fs chor.actSig} {l : List (SqEv Fs chor.actSig)}
    {st st' : SqHist Fs chor.actSig × SqStore Fs chor.toFlow.cellsP} {o : SqOut Fs}
    (h : chor.toFlow.toSqSP.stepKS ν st e = (st', o)) :
    run ν (e :: l) st = o :: run ν l st' := by
  simp [run, h]

/-- **Replay and reordering.** After both sessions of `A` have sent, the adversary delivers the
message of session `true` of `A` to session `false` of `B` and again to session `true` of `B`:
both sessions of `B` execute, and the message of session `false` of `A` is never delivered. -/
theorem replay_reorder (ν : NameVal Nm) :
    run ν [⟨aA, false, .empty⟩, ⟨aA, true, .empty⟩,
        ⟨aB, false, .pair (.name false (ν false true)) (.name true (ν true false))⟩,
        ⟨aB, true, .pair (.name false (ν false true)) (.name true (ν true false))⟩]
        ([], fun _ => none) =
      [(true, .pair (.name false (ν false false)) (.name true (ν true false))),
        (true, .pair (.name false (ν false true)) (.name true (ν true false))),
        (true, .bool true), (true, .bool true)] := by
  have lA : 0 < chor.len false := by decide
  have lB : 0 < chor.len true := by decide
  have hbA : (chor.blocks false)[0] = ⟨{}, some msg⟩ := by rfl
  have hbB : (chor.blocks true)[0] =
      ⟨{ checks := [fun _ => .eq (.snd .input) (.name true false)]
         event := some ((), [fun _ => .fst .input]) }, none⟩ := by rfl
  have hph : ∀ (w : SqStore Fs chor.toFlow.cellsP) (x : chor.toFlow.RSess)
      (b : Fin (chor.toFlow.T.D.len x.1)) (v : SqMsg Fs),
      rdV (wrV w (chor.toFlow.blkC x b) v) chor.toFlow.phC = rdV w chor.toFlow.phC := by
    intro w x b v
    exact congrArg (fun z => Option.getD z (Msg.bool false))
      (Function.update_of_ne (chor.toFlow.blkC_ne_phC x b).symm _ _)
  have hne : ∀ (q q' : Bool) (h : 0 < chor.len q) (h' : 0 < chor.len q') (s s' : Bool),
      (⟨⟨q, ⟨0, h⟩, true⟩, s⟩ : (a : chor.actSig.Act) × chor.actSig.Ix a) =
        ⟨⟨q', ⟨0, h'⟩, true⟩, s'⟩ → q = q' ∧ s = s' := by
    intro q q' h h' s s' e
    exact Prod.mk.inj (congrArg (fun x : (a : chor.actSig.Act) × chor.actSig.Ix a =>
      ((x.1.1, x.2) : Bool × Bool)) e)
  obtain ⟨y1, k1, e1, h1⟩ := chor.step_first ν (false : Bool) (false : Bool) lA hbA rfl
    ([], fun _ => none) .empty .empty (by rfl) (by simp) (by rfl) (by rfl)
  refine (run_step ν h1).trans (congrArg₂ List.cons (by rfl) ?_)
  obtain ⟨y2, k2, e2, h2⟩ := chor.step_first ν (true : Bool) (false : Bool) lA hbA rfl
    (y1 :: [], wrV (fun _ => none)
      (chor.toFlow.blkC ⟨(false : Bool), (false : Bool)⟩ ⟨0, lA⟩) .empty)
    .empty .empty e1 (by grind) (by rfl) (by rfl)
  refine (run_step ν h2).trans (congrArg₂ List.cons (by rfl) ?_)
  have hA : ∀ (w : SqStore Fs chor.toFlow.cellsP) (s : Bool),
      rdV (wrV w (chor.toFlow.blkC ⟨(false : Bool), s⟩ ⟨0, lA⟩) .empty) chor.toFlow.phC =
        rdV w chor.toFlow.phC := fun w s => hph _ _ _ _
  obtain ⟨y3, k3, e3, h3⟩ := chor.step_first ν (false : Bool) (true : Bool) lB hbB rfl
    (y2 :: y1 :: [], wrV (wrV (fun _ => none)
      (chor.toFlow.blkC ⟨(false : Bool), (false : Bool)⟩ ⟨0, lA⟩) .empty)
      (chor.toFlow.blkC ⟨(false : Bool), (true : Bool)⟩ ⟨0, lA⟩) .empty)
    (.pair (.name false (ν false true)) (.name true (ν true false)))
    (.pair (.name false (ν false true)) (.name true (ν true false))) e2
    (by
      simp only [List.map_cons, List.map_nil, k1, k2, List.mem_cons, List.not_mem_nil, or_false]
      rintro (e | e) <;> exact Bool.noConfusion (hne _ _ _ _ _ _ e).1)
    (congrArg Msg.isTrue ((hph _ _ _ _).trans (hph _ _ _ _)))
    (by
      simp only [OChor.actV, STm.eval, List.all_cons, List.all_nil, Bool.and_true]
      exact ite_eq_left (by classical exact decide_eq_true rfl))
  refine (run_step ν h3).trans (congrArg₂ List.cons (by rfl) ?_)
  obtain ⟨y4, k4, e4, h4⟩ := chor.step_first ν (true : Bool) (true : Bool) lB hbB rfl
    (y3 :: y2 :: y1 :: [], wrV (wrV (wrV (fun _ => none)
      (chor.toFlow.blkC ⟨(false : Bool), (false : Bool)⟩ ⟨0, lA⟩) .empty)
      (chor.toFlow.blkC ⟨(false : Bool), (true : Bool)⟩ ⟨0, lA⟩) .empty)
      (chor.toFlow.blkC ⟨(true : Bool), (false : Bool)⟩ ⟨0, lB⟩)
        (.pair (.name false (ν false true)) (.name true (ν true false))))
    (.pair (.name false (ν false true)) (.name true (ν true false)))
    (.pair (.name false (ν false true)) (.name true (ν true false))) e3
    (by
      simp only [List.map_cons, List.map_nil, k1, k2, k3, List.mem_cons, List.not_mem_nil,
        or_false]
      rintro (e | e | e)
      · exact Bool.noConfusion (hne _ _ _ _ _ _ e).2
      · exact Bool.noConfusion (hne _ _ _ _ _ _ e).1
      · exact Bool.noConfusion (hne _ _ _ _ _ _ e).1)
    (congrArg Msg.isTrue ((hph _ _ _ _).trans ((hph _ _ _ _).trans (hph _ _ _ _))))
    (by
      simp only [OChor.actV, STm.eval, List.all_cons, List.all_nil, Bool.and_true]
      exact ite_eq_left (by classical exact decide_eq_true rfl))
  exact (run_step ν h4).trans (congrArg₂ List.cons (by rfl) (by rfl))

end Replay

end CatCrypt.Crypto.SquirrelLogic
