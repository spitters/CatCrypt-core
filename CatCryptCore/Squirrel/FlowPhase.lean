/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.FlowTable
public import CatCryptCore.Squirrel.FlowPv

/-!
# Phases over flow descriptions with tables

Phases as in ProVerif: once phase 1 starts, the processes of phase 0 stop for good and the
processes of phase 1 run. A flow description with phases (`FlowDescP`) is a description with
tables in which every block carries its phase (`false` for phase 0, `true` for phase 1) and
some blocks are switch blocks. The attacker starts phase 1 by scheduling a switch block.

The generator `FlowDescP.toSqSP` adds to the cells of `FlowDescT.toSqST` one global phase cell,
initially `false`. The success action of a switch block sets it to `true`. The condition of an
action instance is the condition of `toSqST` conjoined with the phase test of its block: the
phase cell is `false` for a block of phase 0 and `true` for a block of phase 1. A failure
action also carries the phase test, so that no action of a block runs outside its phase.

The ProVerif printer `FlowDescP.toPvP` prints the roles in the layout of `FlowDesc.toPv` with
`phase 1;` before the first block of phase 1 of a role, and, given the outputs of a second
description, prints each output on which the two differ as `choice[l, r]`: the printed file is
the biprocess of the two descriptions. It prints the `insert`, the `get` and the recorded term of
every block (`SapicCtx.pvBlockP`), and the secrecy declarations of the description as queries
`attacker(new s)`, in the phase form when a declaration names a phase. The Squirrel reading of a
secrecy declaration is real-or-random secrecy at a challenge action (`FlowDescP.SecretsRoR`).

A reveal block (`revealBlk`) outputs the values that the earlier blocks of its session recorded;
a role ending with a reveal block of phase 1 hands its session state to the attacker after the
switch.

## Main results

* `FlowDescP`, `FlowDescP.cellsP`, `FlowDescP.toSqSP` — descriptions with phases, their cells
  and their protocol with cells.
* `FlowDescP.switched` — whether a history has executed a switch block.
* `FlowDescP.storeOf_emb`, `FlowDescP.cellVal_phC` — the cells of `toSqST` hold in `toSqSP`
  the values they hold in `toSqST`, and the phase cell holds `switched`.
* `FlowDescP.toSqSP_condVal`, `FlowDescP.toSqSP_outVal` — **adequacy**: the condition of an
  action instance is the phase test conjoined with its condition in `toSqST`, and its output is
  its output in `toSqST`.
* `FlowDescP.toSqSP_condVal_blocks` — the condition read off the block: its phase, its checks
  and its `get`, at the earlier values of its session.
* `FlowDescP.exec_phase` — **a block executes only in its phase**: a step that executes the
  instance `(a, i)` after `h` has `phaseAt a i = switched h`.
* `FlowDescP.no_phase0_after_switch` — after the switch, no block of phase 0 executes, at any
  later history.
* `FlowDescP.SecretRoR`, `FlowDescP.SecretsRoR` — real-or-random secrecy of a name at a
  challenge action, and the Squirrel reading of the secrecy declarations.
* `STm.tupleOf`, `revealBlk`, `eval_revealBlk_out` — tuples of terms, the reveal block and the
  value of its output.
* `FlowDescT.opsAt`, `FlowDescT.toSapicT` — the printed table operations of a block and the
  SAPIC+ printer of a description with tables.
* `SapicCtx.pvBlockP`, `FlowDescP.pvRoleP`, `FlowDescP.pvSecret`, `FlowDescP.toPvP` — the
  ProVerif printer with phases, `choice`, table operations and secrecy queries.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

variable {N : NameSig} {F : FunSig N} {A : ActSig}

/-- **A flow description with phases.** A description with tables `T`, the phase of every block
(`false` for phase 0, `true` for phase 1), and the switch blocks, whose success action starts
phase 1. -/
structure FlowDescP (N : NameSig) (F : FunSig N) (A : ActSig) : Type 1 where
  /-- The description with tables. -/
  T : FlowDescT N F A
  /-- The phase of block `b` of session `s` of role `r`: `true` for phase 1. -/
  phase : (r : T.D.Role) → T.D.Sess r → Fin (T.D.len r) → Bool
  /-- Whether block `b` of session `s` of role `r` is a switch block. -/
  switch : (r : T.D.Role) → T.D.Sess r → Fin (T.D.len r) → Bool
  /-- The secrecy declarations: the name symbols whose names are to stay secret, each with the
  phase of the attacker it is stated against (`none`: the attacker of every phase). -/
  secrets : List (N.Sym × Option ℕ) := []

namespace FlowDescP

variable (P : FlowDescP N F A) [Fintype P.T.D.Role] [DecidableEq P.T.D.Role]
  [∀ r, Fintype (P.T.D.Sess r)] [∀ r, DecidableEq (P.T.D.Sess r)]

/-- The phase of the block of the action instance `(a, i)`. -/
def phaseAt (a : A.Act) (i : A.Ix a) : Bool :=
  P.phase (P.T.D.role a) (P.T.D.sess a i) (P.T.D.pos a)

/-- Whether the block of the action instance `(a, i)` is a switch block. -/
def switchAt (a : A.Act) (i : A.Ix a) : Bool :=
  P.switch (P.T.D.role a) (P.T.D.sess a i) (P.T.D.pos a)

/-- The cells of a description with phases: the cells of `toSqST` and one phase cell. -/
def cellsP : CellSig where
  Cell := P.T.cellsT.Cell ⊕ Unit
  Idx := Sum.elim P.T.cellsT.Idx fun _ => Unit
  idxFin c := by cases c <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  idxDec c := by cases c <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

/-- A cell of `toSqST` as a cell of `toSqSP`. -/
def emb (r : CRef P.T.cellsT) : CRef P.cellsP := ⟨.inl r.1, r.2⟩

/-- The phase cell. -/
def phC : CRef P.cellsP := ⟨.inr (), ()⟩

/-- The phase test of the block of `(a, i)`: the phase cell for a block of phase 1, its
negation for a block of phase 0. -/
def phTest (a : A.Act) (i : A.Ix a) : STm N F (CRef P.cellsP) :=
  bif P.phaseAt a i then .var P.phC else .ite (.var P.phC) (.bool false) (.bool true)

/-- The update of the phase cell by `(a, i)`: `true` for the success action of a switch block. -/
def phUpd (a : A.Act) (i : A.Ix a) : Option (STm N F (CRef P.cellsP)) :=
  if P.T.D.ok a = true ∧ P.switchAt a i = true then some (.bool true) else none

/-- The update of the cell `c` of `toSqSP` by `(a, i)`: the update of `toSqST` on its cells, and
`phUpd` on the phase cell. -/
noncomputable def updP (a : A.Act) (i : A.Ix a) : CRef P.cellsP → Option (STm N F (CRef P.cellsP))
  | ⟨.inl c, x⟩ => (P.T.toSqST.upd a i ⟨c, x⟩).map (STm.bind fun r => .var (P.emb r))
  | ⟨.inr _, _⟩ => P.phUpd a i

/-- **The protocol with cells of a description with phases.** The condition of `(a, i)` is the
phase test of its block conjoined with its condition in `toSqST`; the outputs, the updates of
the cells of `toSqST` and the dependencies are those of `toSqST`; the success action of a switch
block sets the phase cell to `true`. Every cell starts at `false`. -/
@[simps]
noncomputable def toSqSP : SqProtoS N F A P.cellsP where
  init _ := .bool false
  cond a i := .ite (P.phTest a i) ((P.T.toSqST.cond a i).bind fun r => .var (P.emb r))
    (.bool false)
  out a i := (P.T.toSqST.out a i).bind fun r => .var (P.emb r)
  upd := P.updP
  dep := P.T.toSqST.dep

/-- Whether the history `h` has executed the success action of a switch block. -/
def switched (h : SqHist F A) : Bool :=
  h.any fun x => x.exec && P.T.D.ok x.act && P.switchAt x.act x.ix

/-- **The cells of `toSqST`.** At the store after a history, a cell of `toSqST` holds in
`toSqSP` the value it holds in `toSqST`. -/
theorem storeOf_emb (ν : NameVal N) (h : SqHist F A) (r : CRef P.T.cellsT) :
    P.toSqSP.storeOf ν h (P.emb r) = P.T.toSqST.storeOf ν h r := by
  induction h generalizing r with
  | nil => rfl
  | cons x h ih =>
    have hc : (fun r => P.toSqSP.cellVal ν (P.toSqSP.storeOf ν h) (P.emb r)) =
        P.T.toSqST.cellVal ν (P.T.toSqST.storeOf ν h) := by
      funext r
      simp only [SqProtoS.cellVal, ih, toSqSP_init, FlowDescT.toSqST_init]
    have hu : P.toSqSP.upd x.act x.ix (P.emb r) =
        (P.T.toSqST.upd x.act x.ix r).map (STm.bind fun r => .var (P.emb r)) := rfl
    by_cases hx : x.exec = true
    · simp only [SqProtoS.storeOf, hx, ite_true, SqProtoS.updStore, hu]
      cases P.T.toSqST.upd x.act x.ix r with
      | none => exact ih r
      | some t =>
        simp only [Option.map_some]
        rw [STm.eval_bind]
        exact congrArg (fun ρ => some (t.eval ν x.inp ρ)) hc
    · simp only [SqProtoS.storeOf, hx]
      exact ih r

/-- The values of the cells of `toSqST` at the store after a history are those of `toSqST`. -/
theorem cellVal_emb (ν : NameVal N) (h : SqHist F A) :
    (fun r => P.toSqSP.cellVal ν (P.toSqSP.storeOf ν h) (P.emb r)) =
      P.T.toSqST.cellVal ν (P.T.toSqST.storeOf ν h) := by
  funext r
  simp only [SqProtoS.cellVal, storeOf_emb, toSqSP_init, FlowDescT.toSqST_init]

/-- **The phase cell holds the switch.** At the store after a history, the phase cell holds
`switched`. -/
theorem cellVal_phC (ν : NameVal N) (h : SqHist F A) :
    P.toSqSP.cellVal ν (P.toSqSP.storeOf ν h) P.phC = .bool (P.switched h) := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    have hu : P.toSqSP.upd x.act x.ix P.phC = P.phUpd x.act x.ix := rfl
    have hsw : P.switched (x :: h) =
        ((x.exec && P.T.D.ok x.act && P.switchAt x.act x.ix) || P.switched h) := by
      simp [switched]
    rw [hsw]
    by_cases hx : x.exec = true
    · by_cases hs : P.T.D.ok x.act = true ∧ P.switchAt x.act x.ix = true
      · have hv : P.toSqSP.upd x.act x.ix P.phC = some (.bool true) := by
          rw [hu]
          simp [phUpd, hs]
        have hb : (x.exec && P.T.D.ok x.act && P.switchAt x.act x.ix) = true := by simp [hx, hs]
        rw [hb, Bool.true_or]
        simp only [SqProtoS.storeOf, hx, ite_true, SqProtoS.cellVal, SqProtoS.updStore, hv,
          STm.eval, Option.getD_some]
      · have hn : P.phUpd x.act x.ix = none := by simp [phUpd, hs]
        have hb : (x.exec && P.T.D.ok x.act && P.switchAt x.act x.ix) = false := by grind
        rw [hb, Bool.false_or, ← ih]
        simp only [SqProtoS.storeOf, hx, ite_true, SqProtoS.cellVal, SqProtoS.updStore, hu, hn]
    · have hb : (x.exec && P.T.D.ok x.act && P.switchAt x.act x.ix) = false := by simp [hx]
      rw [hb, Bool.false_or]
      simp only [SqProtoS.storeOf, hx]
      exact ih

/-- **Adequacy of the condition.** At the store after a history, the condition of `(a, i)` in
`toSqSP` holds exactly when its phase is the switch of the history and its condition in
`toSqST` holds. -/
theorem toSqSP_condVal (ν : NameVal N) (h : SqHist F A) (a : A.Act) (i : A.Ix a)
    (inp : SqMsg F) :
    P.toSqSP.condVal ν (P.toSqSP.storeOf ν h) a i inp =
      ((P.phaseAt a i == P.switched h) &&
        P.T.toSqST.condVal ν (P.T.toSqST.storeOf ν h) a i inp) := by
  have hb : ((P.T.toSqST.cond a i).bind fun r => .var (P.emb r)).eval ν inp
      (P.toSqSP.cellVal ν (P.toSqSP.storeOf ν h)) =
      (P.T.toSqST.cond a i).eval ν inp (P.T.toSqST.cellVal ν (P.T.toSqST.storeOf ν h)) := by
    rw [STm.eval_bind, ← P.cellVal_emb ν h]
    rfl
  have hp := P.cellVal_phC ν h
  cases hph : P.phaseAt a i <;> cases hs : P.switched h <;>
    simp only [SqProtoS.condVal, toSqSP_cond, phTest, hph, hs, hp, hb, STm.eval, Msg.isTrue,
      Bool.cond_true, Bool.cond_false, ite_true, ite_false, Bool.false_eq_true,
      beq_self_eq_true, Bool.true_and] <;> rfl

/-- **Adequacy of the output.** At the store after a history, the output of `(a, i)` in
`toSqSP` is its output in `toSqST`. -/
theorem toSqSP_outVal (ν : NameVal N) (h : SqHist F A) (a : A.Act) (i : A.Ix a)
    (inp : SqMsg F) :
    P.toSqSP.outVal ν (P.toSqSP.storeOf ν h) a i inp =
      P.T.toSqST.outVal ν (P.T.toSqST.storeOf ν h) a i inp := by
  rw [SqProtoS.outVal, SqProtoS.outVal, ← P.cellVal_emb ν h]
  simp only [toSqSP, STm.eval_bind]
  rfl

/-- **Adequacy of the condition, read off the block.** At the store after a history that fits
the capacity of the tables, the condition of `(a, i)` holds exactly when its phase is the switch
of the history and, for a success action, every check of its block holds and its `get`
succeeds, or, for a failure action, one of them fails, at the earlier values of its session. -/
theorem toSqSP_condVal_blocks (ν : NameVal N) (h : SqHist F A) (hT : P.T.Fits ν h)
    (a : A.Act) (i : A.Ix a) (inp : SqMsg F) :
    P.toSqSP.condVal ν (P.toSqSP.storeOf ν h) a i inp =
      ((P.phaseAt a i == P.switched h) &&
        bif P.T.D.ok a then
          ((P.T.D.blkAt a i).checks.all fun c =>
            (c.tm.eval ν inp (P.T.earlierT ν h a i)).isTrue) && P.T.getB ν h a i inp
        else !(((P.T.D.blkAt a i).checks.all fun c =>
          (c.tm.eval ν inp (P.T.earlierT ν h a i)).isTrue) && P.T.getB ν h a i inp)) := by
  rw [toSqSP_condVal, FlowDescT.toSqST_condVal _ ν h hT]

/-- **A block executes only in its phase.** If the step from a history with its store executes
the instance `(a, i)` of its event, the phase of the block of `(a, i)` is the switch of the
history. -/
theorem exec_phase (ν : NameVal N) (h : SqHist F A) (e : SqEv F A)
    (hx : (P.toSqSP.stepKS ν (h, P.toSqSP.storeOf ν h) e).2.1 = true) :
    P.phaseAt e.act e.ix = P.switched h := by
  have hc := P.toSqSP_condVal ν h e.act e.ix e.inp
  unfold SqProtoS.stepKS at hx
  split_ifs at hx with hen
  · have hv : P.toSqSP.condVal ν (P.toSqSP.storeOf ν h) e.act e.ix e.inp = true := by
      simp only [Bool.and_eq_true] at hx
      exact hx.2
    rw [hc] at hv
    simp only [Bool.and_eq_true, beq_iff_eq] at hv
    exact hv.1
  · simp only [Bool.and_eq_true] at hx
    grind

omit [Fintype P.T.D.Role] [DecidableEq P.T.D.Role] [∀ r, Fintype (P.T.D.Sess r)]
  [∀ r, DecidableEq (P.T.D.Sess r)] in
/-- The switch persists: a history that extends a switched history is switched. -/
theorem switched_append (h h' : SqHist F A) (hs : P.switched h = true) :
    P.switched (h' ++ h) = true := by
  grind [switched]

/-- **After the switch, no block of phase 0 executes.** If the history `h` is switched, then at
every history `h' ++ h` that extends it, the step does not execute an instance of a block of
phase 0. -/
theorem no_phase0_after_switch (ν : NameVal N) (h h' : SqHist F A) (hs : P.switched h = true)
    (e : SqEv F A) (h0 : P.phaseAt e.act e.ix = false) :
    (P.toSqSP.stepKS ν (h' ++ h, P.toSqSP.storeOf ν (h' ++ h)) e).2.1 = false := by
  by_contra hne
  have hp := P.exec_phase ν (h' ++ h) e (by simpa using hne)
  rw [h0, P.switched_append h h' hs] at hp
  exact absurd hp (by simp)

/-! ## Secrecy declarations in Squirrel -/

open Classical in
/-- **Real-or-random secrecy of a name** in the protocol with cells of the description, at the
challenge action `a`: the protocol in which `a` outputs the name `s[x]` and the protocol in which
it outputs the name `s'[y]` are indistinguishable with bound `ε`. The reading of a secrecy
declaration takes for `s'[y]` a name fresh in the protocol. -/
def SecretRoR (a : A.Act) (s : N.Sym) (x : N.Idx s) (s' : N.Sym) (y : N.Idx s')
    (ε : SqBound F A) : Prop :=
  UCTransparent.Realizes (P.toSqSP.withOut a fun _ => .name s x).sysS
    (P.toSqSP.withOut a fun _ => .name s' y).sysS ε

/-- **The Squirrel reading of the secrecy declarations**: for every declared symbol `s` and index
`x`, the name `fr s x` is fresh in the protocol with cells (`SqProtoS.Fresh`) and `s[x]` is
real-or-random secret against it at the challenge action `a`, with bound `ε`. The phase of a
declaration is not read: the challenge action fixes the point of the trace. -/
def SecretsRoR (a : A.Act) (fr : (s : N.Sym) → N.Idx s → (s' : N.Sym) × N.Idx s')
    (ε : SqBound F A) : Prop :=
  ∀ d ∈ P.secrets, ∀ x : N.Idx d.1,
    P.toSqSP.Fresh (fr d.1 x).1 (fr d.1 x).2 ∧ P.SecretRoR a d.1 x (fr d.1 x).1 (fr d.1 x).2 ε

end FlowDescP

/-! ## The reveal block -/

/-- The tuple `(t₁, (t₂, … (tₙ, true)))` of a list of terms. -/
def STm.tupleOf {V : Type} : List (STm N F V) → STm N F V
  | [] => .bool true
  | t :: ts => .pair t (tupleOf ts)

/-- The tuple `(m₁, (m₂, … (mₙ, true)))` of a list of messages. -/
def Msg.tupleOf : List (SqMsg F) → SqMsg F
  | [] => .bool true
  | m :: ms => .pair m (Msg.tupleOf ms)

/-- The value of a tuple of terms is the tuple of their values. -/
theorem STm.eval_tupleOf {V : Type} (ts : List (STm N F V)) (ν : NameVal N) (inp : SqMsg F)
    (ρ : V → SqMsg F) :
    (STm.tupleOf ts).eval ν inp ρ = Msg.tupleOf (ts.map fun t => t.eval ν inp ρ) := by
  induction ts <;> simp_all [STm.tupleOf, Msg.tupleOf, STm.eval]

/-- **The reveal block** at position `b`: no check and no event; it outputs the tuple of the
values that the earlier blocks of its session recorded. A role that ends with a reveal block of
phase 1 hands the state of each of its sessions to the attacker after the switch, the
compromise of post-compromise statements. -/
def revealBlk {Evt : Type} (b : ℕ) : Block N F Evt (Fin b) where
  checks := []
  event := none
  out := STm.tupleOf ((List.finRange b).map .var)
  onFail := none

/-- The output of the reveal block is the tuple of the recorded values of the session. -/
theorem eval_revealBlk_out {Evt : Type} (b : ℕ) (ν : NameVal N) (inp : SqMsg F)
    (ρ : Fin b → SqMsg F) :
    ((revealBlk (Evt := Evt) b : Block N F Evt (Fin b)).out.eval ν inp ρ) =
      Msg.tupleOf ((List.finRange b).map ρ) := by
  simp [revealBlk, STm.eval_tupleOf, STm.eval, Function.comp_def]

/-! ## The ProVerif printer with phases -/

namespace SapicCtx

variable {D : FlowDesc N F A} (C : SapicCtx D)

/-- The ProVerif process of block `b` with the prefix `ph` (`phase 1; ` or empty) and the table
operations `ops`, followed by the process `rest`. Its output prints as `choice[l, r]` when the
output `outR` of the second description prints differently from the output of the block, and as
the output of the block otherwise. The checks hold and the `get` succeeds, or the failure process
runs. A `get` prints as `get tbl_l(=k, x{b}) in P else Q`, an `insert` as `insert tbl_l(k, v)`
before the event, a recorded term `t` as `let x{b} = t in` before the output; a block with a
`get` or a recorded term reads its input into `i{b}`, and the later blocks read `x{b}`, the
value it records, as in `FlowDescT.toSqST`. A ProVerif `get` succeeds exactly when an entry has
the key, as the `get` of `toSqST`; it may bind the value of any such entry, where `toSqST`
records the value of the newest one, and the two agree on tables with one entry per key. -/
def pvBlockP (b : ℕ) (B : Block N F D.Evt (Fin b)) (outR : STm N F (Fin b)) (ph rest : String)
    (ops : TblOps N F (Fin b) := {}) : String :=
  let vn : Fin b → String := fun v => s!"x{v.val}"
  let inp := if ops.rebinds then s!"i{b}" else s!"x{b}"
  let fail := match B.onFail with
    | some t => s!"out(c, {C.syms.pvTerm vn inp t})"
    | none => "0"
  let ev := match B.event with
    | some (e, args) => s!"event {pvEvent (C.evt e) (args.map (C.syms.pvTerm vn inp))}; "
    | none => ""
  let insS := match ops.ins with
    | some (l, k, v) => s!"insert tbl_{l}({C.syms.pvTerm vn inp k}, {C.syms.pvTerm vn inp v}); "
    | none => ""
  let keepS := match ops.get, ops.keep with
    | none, some t => s!"let x{b}: bitstring = {C.syms.pvTerm vn inp t} in "
    | _, _ => ""
  let oL := C.syms.pvTerm vn inp B.out
  let oR := C.syms.pvTerm vn inp outR
  let o := if oL = oR then oL else s!"choice[{oL}, {oR}]"
  let core := s!"{insS}{ev}{keepS}out(c, {o}); {rest}"
  let core := match ops.get with
    | some (l, k) => s!"get tbl_{l}(={C.syms.pvTerm vn inp k}, x{b}) in ({core}) else ({fail})"
    | none => core
  let body := (B.checks.zipIdx).foldr (fun cj acc => C.pvCheck vn inp fail b cj.2 cj.1 acc) core
  s!"{ph}in(c, {inp}: bitstring); {body}"

end SapicCtx

namespace FlowDescT

variable (T : FlowDescT N F A)

/-- The table operations of block `b` of session `s` of role `r` as printed, with the tables
labelled by `tl`: its `insert`, its `get` and its recorded term. -/
def opsAt (tl : T.Tbl → String) (r : T.D.Role) (s : T.D.Sess r) (b : Fin (T.D.len r)) :
    TblOps N F (Fin b.val) where
  ins := (T.ins r s b).map fun e => (tl e.1, e.2.1, e.2.2)
  get := (T.get r s b).map fun e => (tl e.1, e.2)
  keep := T.keep r s b

/-- **The SAPIC+ theory of a description with tables** in the layout `C`, with the tables
labelled by `tl`: `FlowDesc.toSapic` with the `insert`, the `get` and the recorded term of every
block of the representative sessions. -/
def toSapicT (C : SapicCtx T.D) (tl : T.Tbl → String) : String :=
  T.D.toSapic C fun r b => T.opsAt tl r (C.rep r) b

/-- The labels of the tables that the blocks of the representative sessions of the printed roles
insert into or get from, each once. -/
def tblLabels (C : SapicCtx T.D) (tl : T.Tbl → String) : List String :=
  let all := C.roles.flatMap fun r => (List.finRange (T.D.len r)).flatMap fun b =>
    let o := T.opsAt tl r (C.rep r) b
    (o.ins.map (·.1)).toList ++ (o.get.map (·.1)).toList
  all.foldl (fun acc l => if acc.contains l then acc else acc ++ [l]) []

end FlowDescT

namespace FlowDescP

variable (P : FlowDescP N F A)

/-- Whether block `b` of session `s` of role `r` starts phase 1 in its role: it is of phase 1
and it is the first block or the block before it is of phase 0. -/
def phaseStart (r : P.T.D.Role) (s : P.T.D.Sess r) (b : Fin (P.T.D.len r)) : Bool :=
  P.phase r s b &&
    (b.val == 0 || !P.phase r s ⟨b.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩)

/-- The ProVerif declaration `let Role{p} = …` of the role `r` at position `p`, as in
`SapicCtx.pvRole`, with `phase 1;` before the block that starts phase 1, the outputs `outR`
of the second description in `choice`, and the table operations of the blocks, with the tables
labelled by `tl`. -/
def pvRoleP (C : SapicCtx P.T.D)
    (outR : (r : P.T.D.Role) → P.T.D.Sess r → (b : Fin (P.T.D.len r)) → STm N F (Fin b.val))
    (tl : P.T.Tbl → String) (p : ℕ) (r : P.T.D.Role) : String :=
  let blocks := (List.finRange (P.T.D.len r)).foldr
    (fun b acc => C.pvBlockP b.val (P.T.D.blk r (C.rep r) b) (outR r (C.rep r) b)
      (if P.phaseStart r (C.rep r) b then "phase 1; " else "") acc
      (P.T.opsAt tl r (C.rep r) b)) "0"
  let news := String.join ((C.fresh r).map fun n => s!"new {n}: bitstring; ")
  let param := match C.table with
    | some (_, key) => if C.inIdent r then s!"({key}: bitstring)" else ""
    | none => ""
  s!"let Role{p}{param} =\n  {news}{blocks}.\n"

/-- The ProVerif query of a secrecy declaration: `query attacker(new s).`, or
`query attacker(new s) phase p.` for the attacker of phase `p`. -/
def pvSecret (C : SapicCtx P.T.D) (d : N.Sym × Option ℕ) : String :=
  match d.2 with
  | none => s!"query attacker(new {C.syms.name d.1}).\n"
  | some p => s!"query attacker(new {C.syms.name d.1}) phase {p}.\n"

/-- **The ProVerif file of a description with phases** in the layout `C`, as `FlowDesc.toPv`,
with the roles printed by `pvRoleP`: `phase 1;` before the first block of phase 1 of each role,
`choice[l, r]` at every output on which `outR` differs, and the table operations of the blocks,
the table labelled `l` by `tl` declared as `tbl_l`. The secrecy declarations print as queries
`attacker(new s)` (`pvSecret`) after the correspondences. With `outR` the outputs of the
description itself the file is a process; otherwise it is the biprocess of the two. -/
def toPvP (C : SapicCtx P.T.D)
    (outR : (r : P.T.D.Role) → P.T.D.Sess r → (b : Fin (P.T.D.len r)) → STm N F (Fin b.val))
    (tl : P.T.Tbl → String := fun _ => "flow") : String :=
  let hdr := s!"(* {C.theory} *)\nfree c: channel.\n" ++
    "const btrue: bitstring.\nconst bfalse: bitstring.\n" ++
    "reduc forall x: bitstring, y: bitstring; fst((x, y)) = x.\n" ++
    "reduc forall x: bitstring, y: bitstring; snd((x, y)) = y.\n"
  let fns := String.join (C.functions.map SapicCtx.pvFun)
  let tbl := match C.table with
    | some (tag, _) => s!"table tbl_{tag}(bitstring, bitstring).\n"
    | none => ""
  let tbls := String.join ((P.T.tblLabels C tl).map fun l =>
    s!"table tbl_{l}(bitstring, bitstring).\n")
  let evs := String.join (C.pvEvents.map fun ev =>
    if ev.2 = 0 then s!"event {ev.1}.\n" else
      s!"event {ev.1}({", ".intercalate (List.replicate ev.2 "bitstring")}).\n")
  let qs := String.join (C.lemmas.map C.pvQuery)
  let sq := String.join (P.secrets.map (P.pvSecret C))
  let roles := String.join (C.roles.zipIdx.map fun rp => P.pvRoleP C outR tl rp.2 rp.1)
  s!"{hdr}{fns}{tbl}{tbls}{evs}{qs}{sq}{roles}process\n  {C.pvProcess}\n"

end FlowDescP

end CatCrypt.Crypto.SquirrelLogic
