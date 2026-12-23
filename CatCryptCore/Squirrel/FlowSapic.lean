/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.Examples.HashLock

/-!
# SAPIC+ text of flow descriptions

An untrusted printer from flow descriptions (`FlowDesc`) to SAPIC+ theories, the process
language of Tamarin with exports to ProVerif and DeepSec. The printed text is input for those
tools; no theorem relates it to the description.

A role prints as a replicated process that creates the fresh names of a session and runs the
blocks of a representative session in program order. Block `b` reads its input into `x{b}`,
evaluates its checks, executes its event, outputs its term and continues with the next block;
when a check fails it outputs its failure term, or stops when it has none. A test prints as
`if`. A finite search (`Check.find`, Squirrel's `try find`) prints as SAPIC+'s `lookup`: the
attacker supplies a handle `w`, the process looks up the long-term name stored under `w` and
tests it, so the search succeeds exactly when some handle makes the test pass. The long-term
names are created per identity, published through their handle and stored with `insert`; the
roles marked as running inside an identity read them directly. Names print by their symbol,
without index, so the terms of the representative session print as the terms of every session.
A correspondence `ea(ū) ⟹ eb(ū)` with equal arguments prints as a Tamarin lemma.

The table operations of the blocks (`TblOps`, from a description with tables) print as SAPIC+'s
`insert <'l', k>, v` and `lookup <'l', k> as x in P else Q`, and a recorded term as
`let x = t in P`. A SAPIC+ table maps a key to the value of its last `insert`, the value that a
`get` of `FlowDescT.toSqST` records: the newest entry with the key.

## Main results

* `SapicSyms`, `SapicSyms.term`, `SapicSyms.form` — the printed names of the symbols, and the
  text of a term and of a Boolean term as a formula.
* `TblOps` — the printed table operations and recorded term of a block.
* `SapicCtx`, `FlowDesc.toSapic` — the layout of a description as a SAPIC+ theory, and the
  printer.
* `Examples.basicHashCtx`, `Examples.HashLock.hashLockCtx` — the layouts of BasicHash and of
  Hash Lock, shared with the ProVerif printer.
* `Examples.basicHashSapic`, `Examples.HashLock.hashLockSapic` — the theories of BasicHash and
  of Hash Lock.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

variable {N : NameSig} {F : FunSig N}

/-- The printed names of the symbols of `N` and `F`. A name prints by its symbol alone. -/
structure SapicSyms (N : NameSig) (F : FunSig N) where
  /-- The printed name of a name symbol. -/
  name : N.Sym → String
  /-- The printed name of a function symbol. -/
  fn : F.Fn → String
  /-- The printed name of a hash symbol. -/
  hash : F.Hs → String
  /-- The printed form of a constant datum. -/
  cst : F.D → String

namespace SapicSyms

variable {V : Type}

/-- The SAPIC+ text of a term, with the variables printed by `vn` and the input by `inp`. A
conditional and an equality in term position print as the uninterpreted symbols `ite` and
`eq`. -/
def term (P : SapicSyms N F) (vn : V → String) (inp : String) : STm N F V → String
  | .name s _ => P.name s
  | .cst d => P.cst d
  | .bool b => if b then "'true'" else "'false'"
  | .fn f t => s!"{P.fn f}({term P vn inp t})"
  | .hash h t k => s!"{P.hash h}({term P vn inp t}, {term P vn inp k})"
  | .pair t u => s!"<{term P vn inp t}, {term P vn inp u}>"
  | .fst t => s!"fst({term P vn inp t})"
  | .snd t => s!"snd({term P vn inp t})"
  | .ite c t e => s!"ite({term P vn inp c}, {term P vn inp t}, {term P vn inp e})"
  | .eq t u => s!"eq({term P vn inp t}, {term P vn inp u})"
  | .input => inp
  | .var x => vn x

/-- The SAPIC+ formula of a Boolean term: an equality as `=`, a conditional `if c then t else e`
as `(c & t) | (not(c) & e)`, and any other term `t` as `t = 'true'`. -/
def form (P : SapicSyms N F) (vn : V → String) (inp : String) : STm N F V → String
  | .eq t u => s!"{P.term vn inp t} = {P.term vn inp u}"
  | .ite c t e =>
    s!"(({form P vn inp c}) & ({form P vn inp t})) | " ++
      s!"((not({form P vn inp c})) & ({form P vn inp e}))"
  | t => s!"{P.term vn inp t} = 'true'"

end SapicSyms

/-- The table operations of a block, as printed: at most one `insert` (the label of its table,
its key and its value), at most one `get` (the label of its table and its key), and the term the
block records when it has no `get` (`FlowDescT.keep`). The terms read the input and the
variables `V` of the block. -/
structure TblOps (N : NameSig) (F : FunSig N) (V : Type) where
  /-- The `insert`: table label, key, value. -/
  ins : Option (String × STm N F V × STm N F V) := none
  /-- The `get`: table label, key. -/
  get : Option (String × STm N F V) := none
  /-- The recorded term of a block without a `get`. -/
  keep : Option (STm N F V) := none

namespace TblOps

variable {V : Type}

/-- Whether the variable of the block denotes a value other than its input: the block has a
`get` or a recorded term. Such a block prints its input as `i{b}` and binds `x{b}` to the value
it records. -/
def rebinds (o : TblOps N F V) : Bool := o.get.isSome || o.keep.isSome

end TblOps

/-- The layout of a flow description as a SAPIC+ theory: the theory name and function
declarations, the printed symbols and events, the roles printed and the representative session
of each, the fresh names of a session of each role, the table of long-term names (`some (tag,
key)`: the name `key` is created per identity and stored under `<'tag', handle>`), the roles that
run inside an identity, and the correspondences printed as lemmas, each with its name, the events
`ea` and `eb` and their number of arguments. -/
structure SapicCtx {A : ActSig} (D : FlowDesc N F A) where
  /-- The theory name. -/
  theory : String
  /-- The function declarations, as `h/2`. -/
  functions : List String
  /-- The printed symbols. -/
  syms : SapicSyms N F
  /-- The printed name of an event. -/
  evt : D.Evt → String
  /-- The roles printed, in order. -/
  roles : List D.Role
  /-- The session printed for each role. -/
  rep : (r : D.Role) → D.Sess r
  /-- The fresh names of a session of each role. -/
  fresh : D.Role → List String
  /-- The table of long-term names: its tag and the long-term name. -/
  table : Option (String × String)
  /-- The roles that run inside an identity. -/
  inIdent : D.Role → Bool
  /-- The correspondences `ea(ū) ⟹ eb(ū)`: name, `ea`, `eb` and the number of arguments. -/
  lemmas : List (String × D.Evt × D.Evt × ℕ)

namespace SapicCtx

variable {A : ActSig} {D : FlowDesc N F A} (C : SapicCtx D)

/-- The process of the check `c`, number `j` of block `b`, around the process `body`, with the
failure process `fail`. A search prints as a `lookup` at an attacker-supplied handle `w{b}_{j}`
when the context has a table, and as the test of its first index otherwise. -/
def check {V : Type} (vn : V → String) (inp fail : String) (b j : ℕ) (c : Check N F V)
    (body : String) : String :=
  match c with
  | .test t => s!"if {C.syms.form vn inp t} then ({body}) else ({fail})"
  | .find L c =>
    let φ := match L with
      | [] => "'true' = 'false'"
      | a :: _ => C.syms.form vn inp (c a)
    match C.table with
    | some (tag, key) =>
      s!"in(w{b}_{j}); lookup <'{tag}', w{b}_{j}> as {key} in " ++
        s!"(if {φ} then ({body}) else ({fail})) else ({fail})"
    | none => s!"if {φ} then ({body}) else ({fail})"

/-- The process of block `b` with the table operations `ops`, followed by the process `rest`.
The checks hold and the `get` succeeds, or the failure process runs. A `get` prints as
`lookup <'l', k> as x{b}`, which binds the value stored under the key; an `insert` prints as
`insert <'l', k>, v`, before the event; a recorded term `t` prints as `let x{b} = t`, before the
output. A block with a `get` or a recorded term reads its input into `i{b}`, and the later
blocks read `x{b}`, the value it records, as in `FlowDescT.toSqST`. -/
def block (b : ℕ) (B : Block N F D.Evt (Fin b)) (rest : String)
    (ops : TblOps N F (Fin b) := {}) : String :=
  let vn : Fin b → String := fun v => s!"x{v.val}"
  let inp := if ops.rebinds then s!"i{b}" else s!"x{b}"
  let fail := match B.onFail with
    | some t => s!"out({C.syms.term vn inp t})"
    | none => "0"
  let ev := match B.event with
    | some (e, args) => s!"event {C.evt e}({", ".intercalate (args.map (C.syms.term vn inp))}); "
    | none => ""
  let insS := match ops.ins with
    | some (l, k, v) => s!"insert <'{l}', {C.syms.term vn inp k}>, {C.syms.term vn inp v}; "
    | none => ""
  let keepS := match ops.get, ops.keep with
    | none, some t => s!"let x{b} = {C.syms.term vn inp t} in "
    | _, _ => ""
  let core := s!"{insS}{ev}{keepS}out({C.syms.term vn inp B.out}); {rest}"
  let core := match ops.get with
    | some (l, k) =>
      s!"lookup <'{l}', {C.syms.term vn inp k}> as x{b} in ({core}) else ({fail})"
    | none => core
  let body := (B.checks.zipIdx).foldr (fun cj acc => C.check vn inp fail b cj.2 cj.1 acc) core
  s!"in({inp}); {body}"

/-- The process of a role with the table operations `ops` of its blocks: the replicated
sessions, each creating its fresh names and running the blocks of the representative session in
program order. -/
def role (r : D.Role) (ops : (b : Fin (D.len r)) → TblOps N F (Fin b.val) := fun _ => {}) :
    String :=
  let blocks := (List.finRange (D.len r)).foldr
    (fun b acc => C.block b.val (D.blk r (C.rep r) b) acc (ops b)) "0"
  let news := String.join ((C.fresh r).map fun n => s!"new {n}; ")
  s!"!({news}{blocks})"

/-- The main process, with the table operations `ops` of the blocks: the identities, each
creating its long-term name, publishing its handle, storing the name and running the roles
inside an identity, in parallel with the other roles. -/
def process (ops : (r : D.Role) → (b : Fin (D.len r)) → TblOps N F (Fin b.val) :=
    fun _ _ => {}) : String :=
  let inner := " | ".intercalate ((C.roles.filter C.inIdent).map fun r => C.role r (ops r))
  let outer := (C.roles.filter fun r => !C.inIdent r).map fun r => C.role r (ops r)
  let ident := match C.table with
    | some (tag, key) =>
      s!"!(new {key}; new hid; out(hid); insert <'{tag}', hid>, {key}; ({inner}))"
    | none => inner
  " | ".intercalate ((if inner.isEmpty then [] else [ident]) ++ outer)

/-- The Tamarin lemma of a correspondence `ea(ū) ⟹ eb(ū)` with `n` arguments. -/
def corrLemma (l : String × D.Evt × D.Evt × ℕ) : String :=
  let xs := (List.range l.2.2.2).map fun i => s!"x{i}"
  let args := ", ".intercalate xs
  let vars := String.join (xs.map (· ++ " "))
  s!"lemma {l.1}:\n  \"All {vars}#i. {C.evt l.2.1}({args}) @ #i ==> " ++
    s!"(Ex #j. {C.evt l.2.2.1}({args}) @ #j & #j < #i)\""

end SapicCtx

/-- **The SAPIC+ theory of a flow description** in the layout `C`, with the table operations
`ops` of its blocks: the theory header, the function declarations, the process and the
lemmas. -/
def FlowDesc.toSapic {A : ActSig} (D : FlowDesc N F A) (C : SapicCtx D)
    (ops : (r : D.Role) → (b : Fin (D.len r)) → TblOps N F (Fin b.val) := fun _ _ => {}) :
    String :=
  let fns := if C.functions.isEmpty then "" else s!"functions: {", ".intercalate C.functions}\n\n"
  s!"theory {C.theory}\nbegin\n\n{fns}process:\n{C.process ops}\n\n" ++
    String.join (C.lemmas.map fun l => C.corrLemma l ++ "\n\n") ++ "end\n"

namespace Examples

variable {k m : ℕ} {V : Type} [Fintype V] [Nonempty V]

/-- The layout of BasicHash (`basicHashFlow`) shared by its SAPIC+ and ProVerif printers: tags
inside an identity with the key `key` and the nonce `n`, a reader whose search looks the key up
by an attacker-supplied handle, and the correspondence `wa_R`: every `Accept(x)` is preceded by
`Tag(x)`. -/
noncomputable def basicHashCtx [NeZero k] [NeZero m] (F : FunSig (bhNames k m V)) (h : F.Hs) :
    SapicCtx (basicHashFlow F h) where
  theory := "BasicHash"
  functions := ["h/2"]
  syms :=
    { name := fun s => match s with
        | .key => "key"
        | .nonce => "n"
      fn := fun _ => "f"
      hash := fun _ => "h"
      cst := fun _ => "c" }
  evt := fun e => match e with
    | .tag => "Tag"
    | .accept => "Accept"
  roles := [.tag, .reader]
  rep := fun r => match r with
    | .tag => ((0, 0) : Fin k × Fin m)
    | .reader => (0 : Fin m)
  fresh := fun r => match r with
    | .tag => ["n"]
    | .reader => []
  table := some ("key", "key")
  inIdent := fun r => match r with
    | .tag => true
    | .reader => false
  lemmas := [("wa_R", .accept, .tag, 1)]

/-- The SAPIC+ theory of BasicHash (`basicHashFlow`) in the layout `basicHashCtx`. -/
noncomputable def basicHashSapic [NeZero k] [NeZero m] (F : FunSig (bhNames k m V)) (h : F.Hs) :
    String :=
  (basicHashFlow F h).toSapic (basicHashCtx F h)

namespace HashLock

variable {R : Type}

/-- The layout of Hash Lock (`hlFlow` with the keys of the real side and the reader's test
`check`) shared by its SAPIC+ and ProVerif printers: tags inside an identity with the key `key`
and the nonce `nT`, a reader that outputs its nonce `nR` and then looks the key up by an
attacker-supplied handle. Hash Lock has no events, so the layout has no lemma. -/
noncomputable def hashLockCtx [NeZero k] [NeZero m] (H : V → Msg (hNames k m V) R → R) :
    SapicCtx (hlFlow H realKey (check H realKey)) where
  theory := "HashLock"
  functions := ["h/2"]
  syms :=
    { name := fun s => match s with
        | .key => "key"
        | .tnonce => "nT"
        | .rnonce => "nR"
      fn := fun f => f.elim
      hash := fun _ => "h"
      cst := fun _ => "c" }
  evt := fun _ => "E"
  roles := [.tag, .reader]
  rep := fun r => match r with
    | .tag => ((0, 0) : Fin k × Fin m)
    | .reader => (0 : Fin m)
  fresh := fun r => match r with
    | .tag => ["nT"]
    | .reader => ["nR"]
  table := some ("key", "key")
  inIdent := fun r => match r with
    | .tag => true
    | .reader => false
  lemmas := []

/-- The SAPIC+ theory of Hash Lock in the layout `hashLockCtx`. -/
noncomputable def hashLockSapic [NeZero k] [NeZero m] (H : V → Msg (hNames k m V) R → R) : String :=
  (hlFlow H realKey (check H realKey)).toSapic (hashLockCtx H)

end HashLock

end Examples

end CatCrypt.Crypto.SquirrelLogic
