/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.FlowParty
public import CatCryptCore.Squirrel.FlowPhase

/-!
# Flow descriptions with state as party programs

A role session of a flow description with tables, recorded terms and phases (`FlowDescP`) is a
program of the party language `CatCrypt.Crypto.Party.ProgE` whose effect reads the valuation of
the names and reads and writes shared cells. The cells are those of `FlowDescP.toSqSP`: one for
every block of every session, one for every table and the phase cell. A session program keeps the
values that its earlier blocks recorded in its continuation. The outcome of an effect operation is
a code in `ℕ`, so the data of the messages are countable.

## Main definitions

* `StoreOp`, `storeHandler` — the effect of names and shared cells, and its handler.
* `Msg.tblFind` — the bounded lookup in a table message.
* `FlowDescP.blockProg`, `FlowDescP.chainFrom`, `FlowDescP.toParty` — the program of a block, of a
  session from a block, and of a session.
* `FlowDescP.failProg` — the program of a failure action instance.

## Main results

* `FlowDescP.act_chainFrom`, `FlowDescP.act_failProg` — one activation of a session program runs
  one block, and one activation of a failure program sends the failure output.
* `FlowDescP.condVal_ok`, `FlowDescP.condVal_fail`, `FlowDescP.outVal_ok`,
  `FlowDescP.outVal_fail`, `FlowDescP.updStore_ok`, `FlowDescP.updStore_fail` — the conditions,
  outputs and updates of `toSqSP` at a store are those of the programs, without a bound on the
  number of entries of a table.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

open CatCrypt.Core CatCrypt.Prob CatCrypt.Crypto CatCrypt.Crypto.UCConcrete
open CatCrypt.Crypto.UCTransparent CatCrypt.NonUniform

variable {N : NameSig} {F : FunSig N} {A : ActSig} {C : CellSig}

/-! ## Codes of messages -/

/-- A code of a message in `ℕ`, from codes of the data. -/
noncomputable def Msg.toNat {D : Type} [Countable D] : Msg N D → ℕ
  | .name s v => Nat.pair 0 ((Encodable.ofCountable ((s : N.Sym) × N.Val s)).encode ⟨s, v⟩)
  | .dat d => Nat.pair 1 ((Encodable.ofCountable D).encode d)
  | .bool b => Nat.pair 2 b.toNat
  | .pair a b => Nat.pair 3 (Nat.pair a.toNat b.toNat)
  | .empty => Nat.pair 4 0

/-- Distinct messages have distinct codes. -/
theorem Msg.toNat_injective {D : Type} [Countable D] :
    Function.Injective (Msg.toNat (N := N) (D := D)) := by
  intro a
  induction a with
  | name s v => intro b h; cases b <;> simp_all [Msg.toNat, Nat.pair_eq_pair]
  | dat d => intro b h; cases b <;> simp_all [Msg.toNat, Nat.pair_eq_pair]
  | bool c => intro b h; cases b <;> simp_all [Msg.toNat, Nat.pair_eq_pair]; grind [Bool.toNat]
  | pair a b iha ihb => intro b h; cases b <;> simp_all [Msg.toNat, Nat.pair_eq_pair]; grind
  | empty => intro b h; cases b <;> simp_all [Msg.toNat, Nat.pair_eq_pair]

/-- Messages over countable data are countable. -/
instance Msg.instCountable {D : Type} [Countable D] : Countable (Msg N D) :=
  Msg.toNat_injective.countable

/-- An encoding of the messages over countable data in `ℕ`. -/
@[instance_reducible] noncomputable def msgEnc (F : FunSig N) [Countable F.D] :
    Encodable (SqMsg F) :=
  Encodable.ofCountable _

/-! ## The effect of names and shared cells -/

/-- The operations of a party with shared state: read the valuation of the names, read the
shared cell `r`, and write the message `m` to the shared cell `r`. -/
inductive StoreOp (F : FunSig N) (C : CellSig) : Type where
  /-- Read the valuation of the names. -/
  | names
  /-- Read the cell `r`. -/
  | read (r : CRef C)
  /-- Write `m` to the cell `r`. -/
  | write (r : CRef C) (m : SqMsg F)

/-- Computations over the shared store. -/
abbrev StoreM (F : FunSig N) (C : CellSig) (γ : Type) : Type :=
  SqStore F C → SPComp (γ × SqStore F C)

/-- The value of the cell `r` in the store `w`; an unassigned cell holds `false`. -/
def rdV (w : SqStore F C) (r : CRef C) : SqMsg F := (w r).getD (.bool false)

/-- The store `w` with the message `m` in the cell `r`. -/
def wrV (w : SqStore F C) (r : CRef C) (m : SqMsg F) : SqStore F C := Function.update w r (some m)

/-- The handler of the names and the shared cells at the valuation `ν`: reads return codes, a
write updates the store. -/
noncomputable def storeHandler [Countable F.D] (ν : NameVal N) :
    Party.Handler (StoreOp F C) (StoreM F C) where
  pure a w := SPComp.pure (a, w)
  bind c f w := SPComp.bind (c w) fun q => f q.1 q.2
  fail _ := SPComp.fail
  run
    | .names, w => SPComp.pure (nameCode ν, w)
    | .read r, w => SPComp.pure ((msgEnc F).encode (rdV w r), w)
    | .write r m, w => SPComp.pure (0, wrV w r m)

/-- Programs with the names and the shared cells of `C`: inputs and outputs are those of the
protocols over `F`. -/
abbrev StParty (F : FunSig N) (C : CellSig) : Type :=
  Party.ProgE (StoreOp F C) (SqMsg F) (SqOut F) Unit

namespace StParty

/-- Read the names and continue with their valuation. -/
noncomputable def namesK (k : NameVal N → StParty F C) : StParty F C :=
  .opN .names fun n => match nameOfCode N n with
    | some ν => k ν
    | none => .fail

/-- Read the cell `r` and continue with its value. -/
noncomputable def readK [Countable F.D] (r : CRef C) (k : SqMsg F → StParty F C) : StParty F C :=
  .opN (.read r) fun n => match (msgEnc F).decode n with
    | some m => k m
    | none => .fail

/-- Write `m` to the cell `r` and continue with `p`. -/
def writeK (r : CRef C) (m : SqMsg F) (p : StParty F C) : StParty F C :=
  .opN (.write r m) fun _ => p

/-- Read `n` cells and continue with their values. -/
noncomputable def readsK [Countable F.D] : (n : ℕ) → (Fin n → CRef C) →
    ((Fin n → SqMsg F) → StParty F C) → StParty F C
  | 0, _, k => k Fin.elim0
  | n + 1, c, k => readK (c 0) fun m => readsK n (fun j => c j.succ) fun ρ => k (Fin.cons m ρ)

/-- The emit phase of an activation at the valuation `ν`: the residual program, the output and
the store. -/
noncomputable def emit [Countable F.D] (ν : NameVal N) (p : StParty F C) :
    StoreM F C (StParty F C × SqOut F) :=
  Party.ProgE.emitK (storeHandler ν) (fun o q => (storeHandler ν).pure (q, o))
    (fun _ => (storeHandler (C := C) ν).fail) p

variable [Countable F.D] (ν : NameVal N) (w : SqStore F C)

/-- Unfolding lemma of `emit` at a send: the residual program, the output and the store. -/
@[simp] theorem emit_send (o : SqOut F) (p : StParty F C) :
    emit ν (.send o p) w = SPComp.pure ((p, o), w) := rfl

/-- The emit phase at a read continues at the value of the cell. -/
@[simp] theorem emit_readK (r : CRef C) (k : SqMsg F → StParty F C) :
    emit ν (readK r k) w = emit ν (k (rdV w r)) w := by
  simp [emit, readK, Party.ProgE.emitK, storeHandler, SPComp.pure_bind]

/-- The emit phase at a write continues at the updated store. -/
@[simp] theorem emit_writeK (r : CRef C) (m : SqMsg F) (p : StParty F C) :
    emit ν (writeK r m p) w = emit ν p (wrV w r m) := by
  simp [emit, writeK, Party.ProgE.emitK, storeHandler, SPComp.pure_bind]

/-- The emit phase at a sequence of reads continues at the values of the cells. -/
@[simp] theorem emit_readsK (n : ℕ) (c : Fin n → CRef C)
    (k : (Fin n → SqMsg F) → StParty F C) :
    emit ν (readsK n c k) w = emit ν (k fun j => rdV w (c j)) w := by
  induction n with
  | zero => simp only [readsK]; congr 2; funext j; exact j.elim0
  | succ n ih =>
    simp only [readsK, emit_readK, ih]
    congr 2
    funext j
    cases j using Fin.cases <;> simp

/-- One activation of a program that reads the names and receives is the emit phase of its
continuation at the input. -/
theorem act_namesK_recv (k : NameVal N → SqMsg F → StParty F C) (inp : SqMsg F) :
    Party.ProgE.act (storeHandler ν) (namesK fun ν => .recv (k ν)) inp w =
      emit ν (k ν inp) w := by
  simp [namesK, emit, Party.ProgE.act, Party.ProgE.stepWith, Party.ProgE.awaitK, storeHandler,
    SPComp.pure_bind]

end StParty

/-! ## Lookup on messages -/

open Classical in
/-- The value of the first of the first `n` entries of the table message `c` whose key is
`k`. -/
noncomputable def Msg.tblFind {D : Type} : ℕ → Msg N D → Msg N D → Option (Msg N D)
  | 0, _, _ => none
  | n + 1, c, k =>
    if c.fst.isTrue then
      if c.snd.fst.fst = k then some c.snd.fst.snd else Msg.tblFind n c.snd.snd k
    else none

/-- The success term of a lookup evaluates to the success of the lookup on messages. -/
theorem STm.eval_tblFound_msg {W : Type} (ν : NameVal N) (inp : SqMsg F) (ρ : W → SqMsg F)
    (k : STm N F W) (n : ℕ) (c : STm N F W) :
    (STm.tblFound n c k).eval ν inp ρ =
      .bool (Msg.tblFind n (c.eval ν inp ρ) (k.eval ν inp ρ)).isSome := by
  induction n generalizing c <;>
    simp_all only [STm.tblFound, STm.eval, Msg.tblFind, Msg.isTrue] <;> grind

/-- The value term of a lookup evaluates to the value of the lookup on messages. -/
theorem STm.eval_tblVal_msg {W : Type} (ν : NameVal N) (inp : SqMsg F) (ρ : W → SqMsg F)
    (k : STm N F W) (n : ℕ) (c : STm N F W) :
    (STm.tblVal n c k).eval ν inp ρ =
      (Msg.tblFind n (c.eval ν inp ρ) (k.eval ν inp ρ)).getD (.bool false) := by
  induction n generalizing c <;>
    simp_all only [STm.tblVal, STm.eval, Msg.tblFind, Msg.isTrue] <;> grind

namespace FlowDescP

variable (P : FlowDescP N F A) [Fintype P.T.D.Role] [DecidableEq P.T.D.Role]
  [∀ r, Fintype (P.T.D.Sess r)] [∀ r, DecidableEq (P.T.D.Sess r)]

/-! ## Values of a block -/

/-- The role sessions of the description. -/
abbrev RSess := (r : P.T.D.Role) × P.T.D.Sess r

/-- The shared cell of block `b` of the role session `x`. -/
def blkC (x : P.RSess) (b : Fin (P.T.D.len x.1)) : CRef P.cellsP := P.emb (P.T.cellB x.1 x.2 b)

/-- The shared cell of the table `t`. -/
def tblC (t : P.T.Tbl) : CRef P.cellsP := P.emb (P.T.cellT t)

section Values

variable (x : P.RSess) (b : Fin (P.T.D.len x.1)) (ν : NameVal N) (inp : SqMsg F)
  (ρ : Fin b.val → SqMsg F)

/-- The table and the key of the `get` of a block. -/
noncomputable def getArg : Option (P.T.Tbl × SqMsg F) :=
  (P.T.get x.1 x.2 b).map fun g => (g.1, g.2.eval ν inp ρ)

/-- The table, the key and the value of the `insert` of a block. -/
noncomputable def insArg : Option (P.T.Tbl × SqMsg F × SqMsg F) :=
  (P.T.ins x.1 x.2 b).map fun g => (g.1, g.2.1.eval ν inp ρ, g.2.2.eval ν inp ρ)

/-- The value that a block without a `get` records: its recorded term, or its input. -/
noncomputable def keepV : SqMsg F :=
  ((P.T.keep x.1 x.2 b).map fun t => t.eval ν inp ρ).getD inp

/-- Whether every check of a block holds. -/
noncomputable def guardV : Bool := ((P.T.D.blk x.1 x.2 b).guard.eval ν inp ρ).isTrue

/-- The failure output of a block, `false` when it has none. -/
noncomputable def failV : SqMsg F :=
  (((P.T.D.blk x.1 x.2 b).onFail).map fun t => t.eval ν inp ρ).getD (.bool false)

end Values

/-- The result of a `get` in the store `w`: the value to record, or `none` when the lookup fails;
without a `get` it is the value `d`. -/
noncomputable def getV (w : SqStore F P.cellsP) (d : SqMsg F) :
    Option (P.T.Tbl × SqMsg F) → Option (SqMsg F)
  | none => some d
  | some (t, k) => Msg.tblFind P.T.cap (rdV w (P.tblC t)) k

/-- The store after an `insert`. -/
def insW (w : SqStore F P.cellsP) : Option (P.T.Tbl × SqMsg F × SqMsg F) → SqStore F P.cellsP
  | none => w
  | some (t, k, v) =>
    wrV w (P.tblC t) (.pair (.bool true) (.pair (.pair k v) (rdV w (P.tblC t))))

/-- The store after a successful block that records `v`: the cell of the block, the table of its
`insert` and, for a switch block, the phase cell are written. -/
def succW (x : P.RSess) (b : Fin (P.T.D.len x.1)) (v : SqMsg F)
    (g : Option (P.T.Tbl × SqMsg F × SqMsg F)) (w : SqStore F P.cellsP) : SqStore F P.cellsP :=
  if P.switch x.1 x.2 b then wrV (P.insW (wrV w (P.blkC x b) v) g) P.phC (.bool true)
  else P.insW (wrV w (P.blkC x b) v) g

/-! ## Programs of a description with state -/

variable [Countable F.D]

/-- Perform a `get` and continue with its result, `some d` without a `get`. -/
noncomputable def getK (g : Option (P.T.Tbl × SqMsg F)) (d : SqMsg F)
    (k : Option (SqMsg F) → StParty F P.cellsP) : StParty F P.cellsP :=
  match g with
  | none => k (some d)
  | some (t, key) => StParty.readK (P.tblC t) fun c => k (Msg.tblFind P.T.cap c key)

/-- Perform an `insert` and continue with `p`. -/
noncomputable def insK (g : Option (P.T.Tbl × SqMsg F × SqMsg F)) (p : StParty F P.cellsP) :
    StParty F P.cellsP :=
  match g with
  | none => p
  | some (t, k, v) => StParty.readK (P.tblC t) fun c =>
      StParty.writeK (P.tblC t) (.pair (.bool true) (.pair (.pair k v) c)) p

/-- **The program of block `b` of the role session `x`** at the values `ρ` that the earlier blocks
recorded. It reads the names, receives its input, reads the phase cell and performs its `get`.
When the phase is that of the block, its checks hold and the `get` succeeds, it writes the
recorded value to its cell, performs its `insert`, sets the phase cell if it is a switch block,
sends `true` with its output, and continues with `k` at the recorded value. Otherwise it sends
`false` and continues with `k` at its input. -/
noncomputable def blockProg (x : P.RSess) (b : Fin (P.T.D.len x.1)) (ρ : Fin b.val → SqMsg F)
    (k : SqMsg F → StParty F P.cellsP) : StParty F P.cellsP :=
  StParty.namesK fun ν => .recv fun inp => StParty.readK P.phC fun p =>
    P.getK (P.getArg x b ν inp ρ) (P.keepV x b ν inp ρ) fun res =>
      if (p.isTrue == P.phase x.1 x.2 b && (P.guardV x b ν inp ρ && res.isSome)) = true then
        StParty.writeK (P.blkC x b) (res.getD (.bool false)) <| P.insK (P.insArg x b ν inp ρ) <|
          if P.switch x.1 x.2 b then StParty.writeK P.phC (.bool true) <|
            .send (true, (P.T.D.blk x.1 x.2 b).out.eval ν inp ρ) (k (res.getD (.bool false)))
          else .send (true, (P.T.D.blk x.1 x.2 b).out.eval ν inp ρ) (k (res.getD (.bool false)))
      else .send (false, .empty) (k inp)

/-- **The program of the role session `x` from block `b`**, with the values `ρ` that its earlier
blocks recorded. After the last block it returns. -/
noncomputable def chainFrom (x : P.RSess) (b : ℕ) (ρ : Fin b → SqMsg F) : StParty F P.cellsP :=
  if hb : b < P.T.D.len x.1 then
    P.blockProg x ⟨b, hb⟩ ρ fun v => chainFrom x (b + 1) (Fin.snoc (α := fun _ => SqMsg F) ρ v)
  else .ret ()
termination_by P.T.D.len x.1 - b

/-- The program of a role session, from its first block. -/
noncomputable def toParty (x : P.RSess) : StParty F P.cellsP := P.chainFrom x 0 Fin.elim0

/-- **The program of a failure action instance.** It reads the names, receives its input, and
reads the phase cell, the recorded values of the earlier blocks of its session and the table of
the `get` of its block. When the phase is that of the block and a check or the `get` fails, it
sends `true` with the failure output of the block, and otherwise `false`; then it returns. -/
noncomputable def failProg (q : (a : A.Act) × A.Ix a) : StParty F P.cellsP :=
  StParty.namesK fun ν => .recv fun inp => StParty.readK P.phC fun p =>
    StParty.readsK (P.T.D.pos q.1).val
      (fun j => P.blkC (P.T.D.sessOf q) ⟨j.val, j.isLt.trans (P.T.D.pos q.1).isLt⟩) fun ρ =>
      P.getK (P.getArg (P.T.D.sessOf q) (P.T.D.pos q.1) ν inp ρ)
        (P.keepV (P.T.D.sessOf q) (P.T.D.pos q.1) ν inp ρ) fun res =>
        if (p.isTrue == P.phase (P.T.D.sessOf q).1 (P.T.D.sessOf q).2 (P.T.D.pos q.1) &&
            !(P.guardV (P.T.D.sessOf q) (P.T.D.pos q.1) ν inp ρ && res.isSome)) = true then
          .send (true, P.failV (P.T.D.sessOf q) (P.T.D.pos q.1) ν inp ρ) (.ret ())
        else .send (false, .empty) (.ret ())

/-! ## Activations of the programs -/

/-- The result of block `b` of the role session `x` at the store `w`: the value it records, or
`none` when it is not run in its phase, a check fails or its `get` fails. -/
noncomputable def blockV (x : P.RSess) (b : Fin (P.T.D.len x.1)) (ν : NameVal N) (inp : SqMsg F)
    (ρ : Fin b.val → SqMsg F) (w : SqStore F P.cellsP) : Option (SqMsg F) :=
  if ((rdV w P.phC).isTrue == P.phase x.1 x.2 b && P.guardV x b ν inp ρ) = true then
    P.getV w (P.keepV x b ν inp ρ) (P.getArg x b ν inp ρ)
  else none

/-- Whether the failure action of block `b` of the role session `x` executes at the store
`w`. -/
noncomputable def failB (x : P.RSess) (b : Fin (P.T.D.len x.1)) (ν : NameVal N) (inp : SqMsg F)
    (ρ : Fin b.val → SqMsg F) (w : SqStore F P.cellsP) : Bool :=
  (rdV w P.phC).isTrue == P.phase x.1 x.2 b && !(P.guardV x b ν inp ρ &&
    (P.getV w (P.keepV x b ν inp ρ) (P.getArg x b ν inp ρ)).isSome)

/-- The emit phase of a `get` continues at its result. -/
@[simp] theorem emit_getK (ν : NameVal N) (w : SqStore F P.cellsP)
    (g : Option (P.T.Tbl × SqMsg F)) (d : SqMsg F) (k : Option (SqMsg F) → StParty F P.cellsP) :
    (P.getK g d k).emit ν w = (k (P.getV w d g)).emit ν w := by
  cases g <;> simp [getK, getV]

/-- The emit phase of an `insert` continues at the store after it. -/
@[simp] theorem emit_insK (ν : NameVal N) (w : SqStore F P.cellsP)
    (g : Option (P.T.Tbl × SqMsg F × SqMsg F)) (p : StParty F P.cellsP) :
    (P.insK g p).emit ν w = p.emit ν (P.insW w g) := by
  cases g <;> simp [insK, insW]

/-- **One activation of a role session runs one block.** -/
theorem act_chainFrom (ν : NameVal N) (x : P.RSess) (b : ℕ) (hb : b < P.T.D.len x.1)
    (ρ : Fin b → SqMsg F) (inp : SqMsg F) (w : SqStore F P.cellsP) :
    Party.ProgE.act (storeHandler ν) (P.chainFrom x b ρ) inp w =
      match P.blockV x ⟨b, hb⟩ ν inp ρ w with
      | some v => SPComp.pure
          ((P.chainFrom x (b + 1) (Fin.snoc (α := fun _ => SqMsg F) ρ v),
              (true, (P.T.D.blk x.1 x.2 ⟨b, hb⟩).out.eval ν inp ρ)),
            P.succW x ⟨b, hb⟩ v (P.insArg x ⟨b, hb⟩ ν inp ρ) w)
      | none => SPComp.pure
          ((P.chainFrom x (b + 1) (Fin.snoc (α := fun _ => SqMsg F) ρ inp), (false, .empty)),
            w) := by
  rw [chainFrom, dite_eq_left hb, blockProg, StParty.act_namesK_recv]
  simp only [StParty.emit_readK, emit_getK, blockV]
  cases hg : P.getV w (P.keepV x ⟨b, hb⟩ ν inp ρ) (P.getArg x ⟨b, hb⟩ ν inp ρ) <;>
    split_ifs <;> simp_all [succW]

/-- The values recorded in the store `w` by the blocks of the session of `q` before the block
of `q`. -/
def curV (w : SqStore F P.cellsP) (q : (a : A.Act) × A.Ix a) :
    Fin (P.T.D.pos q.1).val → SqMsg F :=
  fun j => rdV w (P.blkC (P.T.D.sessOf q) ⟨j.val, j.isLt.trans (P.T.D.pos q.1).isLt⟩)

/-- One activation of a failure program sends the failure output when the action executes, and
returns. -/
theorem act_failProg (ν : NameVal N) (q : (a : A.Act) × A.Ix a) (inp : SqMsg F)
    (w : SqStore F P.cellsP) :
    Party.ProgE.act (storeHandler ν) (P.failProg q) inp w =
      SPComp.pure ((.ret (), bif P.failB (P.T.D.sessOf q) (P.T.D.pos q.1) ν inp (P.curV w q) w then
        (true, P.failV (P.T.D.sessOf q) (P.T.D.pos q.1) ν inp (P.curV w q))
          else (false, .empty)), w) := by
  rw [failProg, StParty.act_namesK_recv]
  simp only [StParty.emit_readK, StParty.emit_readsK, emit_getK, failB]
  unfold curV
  rw [Bool.cond_eq_ite]
  split_ifs <;> rfl

/-! ## The values of a block and the protocol with cells -/

section Adequacy

variable (ν : NameVal N) (w : SqStore F P.cellsP) (a : A.Act) (i : A.Ix a) (inp : SqMsg F)

omit [Countable F.D] in
/-- The value of a cell in `toSqSP` is its value in the store. -/
theorem cellVal_eq_rdV : P.toSqSP.cellVal ν w = rdV w := by
  funext r
  simp [SqProtoS.cellVal, rdV, STm.eval]

omit [Countable F.D] in
/-- A term of the block of `(a, i)` with its variables read from the cells evaluates as the term
at the recorded values of the session. -/
theorem eval_bind_cur (t : STm N F (Fin (P.T.D.pos a).val)) :
    ((t.bind (P.T.subT a i)).bind fun r => .var (P.emb r)).eval ν inp (rdV w) =
      t.eval ν inp (P.curV w ⟨a, i⟩) := by
  simp only [STm.eval_bind]
  rfl

omit [Countable F.D] in
/-- The success term of the `get` of `(a, i)` evaluates to the success of its `get`. -/
theorem eval_getOK_cur (d : SqMsg F) :
    ((P.T.getOK a i).bind fun r => .var (P.emb r)).eval ν inp (rdV w) = .bool (P.getV w d
      (P.getArg (P.T.D.sessOf ⟨a, i⟩) (P.T.D.pos a) ν inp (P.curV w ⟨a, i⟩))).isSome := by
  have hg : P.getArg (P.T.D.sessOf ⟨a, i⟩) (P.T.D.pos a) ν inp (P.curV w ⟨a, i⟩) =
    (P.T.getAt a i).map fun g => (g.1, g.2.eval ν inp (P.curV w ⟨a, i⟩)) := rfl
  rw [hg, FlowDescT.getOK]
  rcases P.T.getAt a i with _ | ⟨t, k⟩
  · rfl
  · simp only [Option.map_some, getV, STm.eval_bind, STm.eval_tblFound_msg]
    rfl

omit [Countable F.D] in
/-- The recorded term of `(a, i)` evaluates to the result of its `get`. -/
theorem eval_recTm_cur :
    ((P.T.recTm a i).bind fun r => .var (P.emb r)).eval ν inp (rdV w) =
      (P.getV w (P.keepV (P.T.D.sessOf ⟨a, i⟩) (P.T.D.pos a) ν inp (P.curV w ⟨a, i⟩))
        (P.getArg (P.T.D.sessOf ⟨a, i⟩) (P.T.D.pos a) ν inp (P.curV w ⟨a, i⟩))).getD
          (.bool false) := by
  have hg : P.getArg (P.T.D.sessOf ⟨a, i⟩) (P.T.D.pos a) ν inp (P.curV w ⟨a, i⟩) =
    (P.T.getAt a i).map fun g => (g.1, g.2.eval ν inp (P.curV w ⟨a, i⟩)) := rfl
  have hk : P.keepV (P.T.D.sessOf ⟨a, i⟩) (P.T.D.pos a) ν inp (P.curV w ⟨a, i⟩) =
    ((P.T.keepAt a i).map fun t => t.eval ν inp (P.curV w ⟨a, i⟩)).getD inp := rfl
  rw [hg, hk, FlowDescT.recTm]
  rcases P.T.getAt a i with _ | ⟨t, k⟩
  · cases P.T.keepAt a i with
    | none => rfl
    | some t => simp [getV, eval_bind_cur]
  · simp only [Option.map_some, getV, STm.eval_bind, STm.eval_tblVal_msg]
    rfl

omit [Countable F.D] in
/-- The phase test of `(a, i)` evaluates to whether the phase cell holds its phase. -/
theorem eval_phTest_cur : ((P.phTest a i).eval ν inp (rdV w)).isTrue =
    ((rdV w P.phC).isTrue == P.phaseAt a i) := by
  unfold phTest
  cases P.phaseAt a i <;> cases h : (rdV w P.phC).isTrue <;> simp [STm.eval, h] <;> rfl

omit [Countable F.D] in
/-- The condition of a success action holds in `toSqSP` exactly when its block succeeds. -/
theorem condVal_ok (hok : P.T.D.ok a = true) : P.toSqSP.condVal ν w a i inp =
    (P.blockV (P.T.D.sessOf ⟨a, i⟩) (P.T.D.pos a) ν inp (P.curV w ⟨a, i⟩) w).isSome := by
  have hb : ∀ b : Bool, (Msg.bool b : SqMsg F).isTrue = b := fun _ => rfl
  have hG : P.guardV (P.T.D.sessOf ⟨a, i⟩) (P.T.D.pos a) ν inp (P.curV w ⟨a, i⟩) =
    ((P.T.D.blkAt a i).guard.eval ν inp (P.curV w ⟨a, i⟩)).isTrue := rfl
  have hP : P.phase (P.T.D.sessOf ⟨a, i⟩).1 (P.T.D.sessOf ⟨a, i⟩).2 (P.T.D.pos a) =
    P.phaseAt a i := rfl
  simp only [SqProtoS.condVal, cellVal_eq_rdV, toSqSP_cond, FlowDescT.toSqST_cond, hok,
    Bool.cond_true, FlowDescT.condB, STm.bind, STm.eval, eval_phTest_cur, eval_bind_cur,
    P.eval_getOK_cur ν w a i inp
      (P.keepV (P.T.D.sessOf ⟨a, i⟩) (P.T.D.pos a) ν inp (P.curV w ⟨a, i⟩)), blockV, hG, hP]
  split_ifs <;> grind

omit [Countable F.D] in
/-- The condition of a failure action holds in `toSqSP` exactly when `failB` holds. -/
theorem condVal_fail (hok : P.T.D.ok a = false) : P.toSqSP.condVal ν w a i inp =
    P.failB (P.T.D.sessOf ⟨a, i⟩) (P.T.D.pos a) ν inp (P.curV w ⟨a, i⟩) w := by
  have hb : ∀ b : Bool, (Msg.bool b : SqMsg F).isTrue = b := fun _ => rfl
  have hG : P.guardV (P.T.D.sessOf ⟨a, i⟩) (P.T.D.pos a) ν inp (P.curV w ⟨a, i⟩) =
    ((P.T.D.blkAt a i).guard.eval ν inp (P.curV w ⟨a, i⟩)).isTrue := rfl
  have hP : P.phase (P.T.D.sessOf ⟨a, i⟩).1 (P.T.D.sessOf ⟨a, i⟩).2 (P.T.D.pos a) =
    P.phaseAt a i := rfl
  simp only [SqProtoS.condVal, cellVal_eq_rdV, toSqSP_cond, FlowDescT.toSqST_cond, hok,
    Bool.cond_false, FlowDescT.condB, STm.bind, STm.eval, eval_phTest_cur, eval_bind_cur,
    P.eval_getOK_cur ν w a i inp
      (P.keepV (P.T.D.sessOf ⟨a, i⟩) (P.T.D.pos a) ν inp (P.curV w ⟨a, i⟩)), failB, hG, hP]
  split_ifs <;> grind

omit [Countable F.D] in
/-- The output of a success action in `toSqSP` is that of its block. -/
theorem outVal_ok (hok : P.T.D.ok a = true) : P.toSqSP.outVal ν w a i inp =
    (P.T.D.blkAt a i).out.eval ν inp (P.curV w ⟨a, i⟩) := by
  simp only [SqProtoS.outVal, cellVal_eq_rdV, toSqSP_out, FlowDescT.toSqST_out, hok,
    Bool.cond_true, eval_bind_cur]

omit [Countable F.D] in
/-- The output of a failure action in `toSqSP` is the failure output of its block. -/
theorem outVal_fail (hok : P.T.D.ok a = false) : P.toSqSP.outVal ν w a i inp =
    P.failV (P.T.D.sessOf ⟨a, i⟩) (P.T.D.pos a) ν inp (P.curV w ⟨a, i⟩) := by
  have hf : P.failV (P.T.D.sessOf ⟨a, i⟩) (P.T.D.pos a) ν inp (P.curV w ⟨a, i⟩) =
    ((P.T.D.blkAt a i).onFail.map fun t => t.eval ν inp (P.curV w ⟨a, i⟩)).getD (.bool false) := rfl
  simp only [SqProtoS.outVal, cellVal_eq_rdV, toSqSP_out, FlowDescT.toSqST_out, hok,
    Bool.cond_false, hf]
  cases (P.T.D.blkAt a i).onFail <;> simp [STm.bind, STm.eval, eval_bind_cur]

omit [Countable F.D] in
/-- A failure action leaves the store of `toSqSP` unchanged. -/
theorem updStore_fail (hok : P.T.D.ok a = false) : P.toSqSP.updStore ν w a i inp = w := by
  funext r
  rcases r with ⟨r | r, y⟩ <;> simp [SqProtoS.updStore, updP, phUpd, hok]

omit [Countable F.D] in
/-- A success action whose block records `v` updates the store of `toSqSP` as the block does. -/
theorem updStore_ok (hok : P.T.D.ok a = true) (v : SqMsg F)
    (hv : P.blockV (P.T.D.sessOf ⟨a, i⟩) (P.T.D.pos a) ν inp (P.curV w ⟨a, i⟩) w = some v) :
    P.toSqSP.updStore ν w a i inp = P.succW (P.T.D.sessOf ⟨a, i⟩) (P.T.D.pos a) v
      (P.insArg (P.T.D.sessOf ⟨a, i⟩) (P.T.D.pos a) ν inp (P.curV w ⟨a, i⟩)) w := by
  have hi : P.insArg (P.T.D.sessOf ⟨a, i⟩) (P.T.D.pos a) ν inp (P.curV w ⟨a, i⟩) =
    (P.T.insAt a i).map fun g => (g.1, g.2.1.eval ν inp (P.curV w ⟨a, i⟩),
      g.2.2.eval ν inp (P.curV w ⟨a, i⟩)) := rfl
  have hr : ((P.T.recTm a i).bind fun r => .var (P.emb r)).eval ν inp (rdV w) = v := by
    rw [eval_recTm_cur]
    unfold blockV at hv
    split_ifs at hv
    rw [hv, Option.getD_some]
  have hs : P.switch (P.T.D.sessOf ⟨a, i⟩).1 (P.T.D.sessOf ⟨a, i⟩).2 (P.T.D.pos a) =
    P.switchAt a i := rfl
  have hB : P.blkC (P.T.D.sessOf ⟨a, i⟩) (P.T.D.pos a) =
    P.emb (P.T.cellB (P.T.D.role a) (P.T.D.sess a i) (P.T.D.pos a)) := rfl
  have he : ∀ r r', P.emb r = P.emb r' ↔ r = r' := by
    rintro ⟨r, y⟩ ⟨r', y'⟩
    constructor
    · intro h
      cases h
      rfl
    · exact congrArg P.emb
  have hp : ∀ r, P.emb r ≠ P.phC := by
    intro r h
    cases h
  have ht : ∀ t r s b, P.T.cellT t ≠ P.T.cellB r s b := by
    intro t r s b h
    cases h
  funext r
  rcases r with ⟨r | r, y⟩
  · change P.toSqSP.updStore ν w a i inp (P.emb ⟨r, y⟩) = P.succW _ _ _ _ _ (P.emb ⟨r, y⟩)
    generalize (⟨r, y⟩ : CRef P.T.cellsT) = c
    have hu : P.toSqSP.upd a i (P.emb c) =
      (P.T.toSqST.upd a i c).map (STm.bind fun r => .var (P.emb r)) := rfl
    rw [hi]
    simp only [SqProtoS.updStore, hu, FlowDescT.toSqST_upd, hok, ite_true, cellVal_eq_rdV,
      FlowDescT.insUpd]
    rcases P.T.insAt a i with _ | ⟨t, k, v'⟩ <;>
      by_cases hc : c = P.T.cellB (P.T.D.role a) (P.T.D.sess a i) (P.T.D.pos a) <;>
      by_cases hsw : P.switchAt a i = true
    all_goals simp [succW, hs, hsw, insW, wrV, tblC, hB, he, hc, hp, hr, (ht _ _ _ _).symm]
    all_goals
      by_cases hct : c = P.T.cellT t
      · subst hct
        simp [STm.tblIns, STm.bind, STm.eval, eval_bind_cur, rdV, he, ht]
      · simp [he, hct, hc]
  · change P.toSqSP.updStore ν w a i inp P.phC = P.succW _ _ _ _ _ P.phC
    have hu : P.toSqSP.upd a i P.phC = P.phUpd a i := rfl
    rw [hi]
    simp only [SqProtoS.updStore, hu, phUpd, hok, true_and]
    rcases P.T.insAt a i with _ | ⟨t, k, v'⟩ <;>
      by_cases hsw : P.switchAt a i = true <;>
      simp [succW, hs, hsw, insW, wrV, tblC, hB, (hp _).symm, STm.eval]

end Adequacy

end FlowDescP

end CatCrypt.Crypto.SquirrelLogic
