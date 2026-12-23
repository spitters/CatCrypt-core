/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.FlowSapic

/-!
# ProVerif text of flow descriptions

An untrusted printer from flow descriptions (`FlowDesc`) to ProVerif input files, in the layout
of the SAPIC+ printer (`SapicCtx`). The printed text is input for ProVerif; no theorem relates it
to the description.

Every message has the type `bitstring`. The file declares a public channel `c`, the constants
`btrue` and `bfalse` for the Boolean constants, the projections `fst` and `snd` as destructors
of pairs, a constructor for each function symbol `f/n` of the layout (a constant when `n = 0`),
the table of long-term names, and the events of the blocks with their number of arguments.
A correspondence `ea(ū) ⟹ eb(ū)` prints as the query `event(ea(ū)) ==> event(eb(ū))`.

The role at position `p` of `SapicCtx.roles` prints as the process `Role{p}`: it creates the
fresh names of a session and runs the blocks of a representative session in program order, as
in `SapicCtx.role`. Block `b` reads its input into `x{b}` on `c`, evaluates its checks, executes
its event, outputs its term and continues with the next block; when a check fails it outputs its
failure term, or stops when it has none. A finite search prints as `get` at a handle `w{b}_{j}`
that the attacker supplies. A role inside an identity takes the long-term name as parameter.
The main process replicates the identities, each creating its long-term name and a handle,
publishing the handle, inserting the name into the table and replicating the roles inside an
identity, in parallel with the replicated other roles.

## Main results

* `SapicSyms.pvTerm`, `SapicSyms.pvForm` — the ProVerif text of a term and of a Boolean term as
  a condition.
* `FlowDesc.toPv` — the printer.
* `Examples.basicHashPv`, `Examples.HashLock.hashLockPv` — the ProVerif files of BasicHash and of
  Hash Lock.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic

variable {N : NameSig} {F : FunSig N}

namespace SapicSyms

variable {V : Type}

/-- The ProVerif text of a term, with the variables printed by `vn` and the input by `inp`: a
pair as a tuple, the Boolean constants as `btrue` and `bfalse`. A conditional and an equality in
term position print as the uninterpreted symbols `ite` and `eq`. -/
def pvTerm (P : SapicSyms N F) (vn : V → String) (inp : String) : STm N F V → String
  | .name s _ => P.name s
  | .cst d => P.cst d
  | .bool b => if b then "btrue" else "bfalse"
  | .fn f t => s!"{P.fn f}({pvTerm P vn inp t})"
  | .hash h t k => s!"{P.hash h}({pvTerm P vn inp t}, {pvTerm P vn inp k})"
  | .pair t u => s!"({pvTerm P vn inp t}, {pvTerm P vn inp u})"
  | .fst t => s!"fst({pvTerm P vn inp t})"
  | .snd t => s!"snd({pvTerm P vn inp t})"
  | .ite c t e => s!"ite({pvTerm P vn inp c}, {pvTerm P vn inp t}, {pvTerm P vn inp e})"
  | .eq t u => s!"eq({pvTerm P vn inp t}, {pvTerm P vn inp u})"
  | .input => inp
  | .var x => vn x

/-- The ProVerif condition of a Boolean term: an equality as `=`, a conditional
`if c then t else e` as `(c && t) || (not(c) && e)`, and any other term `t` as `t = btrue`. -/
def pvForm (P : SapicSyms N F) (vn : V → String) (inp : String) : STm N F V → String
  | .eq t u => s!"{P.pvTerm vn inp t} = {P.pvTerm vn inp u}"
  | .ite c t e =>
    s!"(({pvForm P vn inp c}) && ({pvForm P vn inp t})) || " ++
      s!"((not({pvForm P vn inp c})) && ({pvForm P vn inp e}))"
  | t => s!"{P.pvTerm vn inp t} = btrue"

end SapicSyms

namespace SapicCtx

variable {A : ActSig} {D : FlowDesc N F A} (C : SapicCtx D)

/-- The ProVerif process of the check `c`, number `j` of block `b`, around the process `body`,
with the failure process `fail`. A search prints as a `get` at an attacker-supplied handle
`w{b}_{j}` when the context has a table, and as the test of its first index otherwise. -/
def pvCheck {V : Type} (vn : V → String) (inp fail : String) (b j : ℕ) (c : Check N F V)
    (body : String) : String :=
  match c with
  | .test t => s!"if {C.syms.pvForm vn inp t} then ({body}) else ({fail})"
  | .find L c =>
    let φ := match L with
      | [] => "btrue = bfalse"
      | a :: _ => C.syms.pvForm vn inp (c a)
    match C.table with
    | some (tag, key) =>
      s!"in(c, w{b}_{j}: bitstring); get tbl_{tag}(=w{b}_{j}, {key}) in " ++
        s!"(if {φ} then ({body}) else ({fail})) else ({fail})"
    | none => s!"if {φ} then ({body}) else ({fail})"

/-- The ProVerif text of an event applied to its printed arguments. -/
def pvEvent (e : String) (args : List String) : String :=
  if args.isEmpty then e else s!"{e}({", ".intercalate args})"

/-- The ProVerif process of block `b` followed by the process `rest`. -/
def pvBlock (b : ℕ) (B : Block N F D.Evt (Fin b)) (rest : String) : String :=
  let vn : Fin b → String := fun v => s!"x{v.val}"
  let inp := s!"x{b}"
  let fail := match B.onFail with
    | some t => s!"out(c, {C.syms.pvTerm vn inp t})"
    | none => "0"
  let ev := match B.event with
    | some (e, args) => s!"event {pvEvent (C.evt e) (args.map (C.syms.pvTerm vn inp))}; "
    | none => ""
  let core := s!"{ev}out(c, {C.syms.pvTerm vn inp B.out}); {rest}"
  let body := (B.checks.zipIdx).foldr (fun cj acc => C.pvCheck vn inp fail b cj.2 cj.1 acc) core
  s!"in(c, {inp}: bitstring); {body}"

/-- The ProVerif declaration `let Role{p} = …` of the role `r` at position `p`: a session
creates its fresh names and runs the blocks of the representative session in program order. A
role inside an identity takes the long-term name as parameter. -/
def pvRole (p : ℕ) (r : D.Role) : String :=
  let blocks := (List.finRange (D.len r)).foldr
    (fun b acc => C.pvBlock b.val (D.blk r (C.rep r) b) acc) "0"
  let news := String.join ((C.fresh r).map fun n => s!"new {n}: bitstring; ")
  let param := match C.table with
    | some (_, key) => if C.inIdent r then s!"({key}: bitstring)" else ""
    | none => ""
  s!"let Role{p}{param} =\n  {news}{blocks}.\n"

/-- The events of the blocks of the representative sessions, each once, with the number of its
arguments. -/
def pvEvents : List (String × ℕ) :=
  let all := C.roles.flatMap fun r => (List.finRange (D.len r)).filterMap fun b =>
    (D.blk r (C.rep r) b).event.map fun ea => (C.evt ea.1, ea.2.length)
  all.foldl (fun acc ev => if acc.any (·.1 == ev.1) then acc else acc ++ [ev]) []

/-- The main process: the replicated identities, each creating its long-term name and a handle,
publishing the handle, inserting the name into the table and replicating the roles inside an
identity, in parallel with the other roles, replicated. -/
def pvProcess : String :=
  let indexed := C.roles.zipIdx
  let call : D.Role × ℕ → String := fun rp => match C.table with
    | some (_, key) => if C.inIdent rp.1 then s!"!Role{rp.2}({key})" else s!"!Role{rp.2}"
    | none => s!"!Role{rp.2}"
  let inner := " | ".intercalate ((indexed.filter fun rp => C.inIdent rp.1).map call)
  let outer := (indexed.filter fun rp => !C.inIdent rp.1).map call
  let ident := match C.table with
    | some (tag, key) =>
      s!"!(new {key}: bitstring; new hid: bitstring; out(c, hid); insert tbl_{tag}(hid, {key}); " ++
        s!"({inner}))"
    | none => inner
  " | ".intercalate ((if inner.isEmpty then [] else [ident]) ++ outer)

/-- The ProVerif query of a correspondence `ea(ū) ⟹ eb(ū)` with `n` arguments. -/
def pvQuery (l : String × D.Evt × D.Evt × ℕ) : String :=
  let xs := (List.range l.2.2.2).map fun i => s!"x{i}"
  let vars := if xs.isEmpty then "" else
    ", ".intercalate (xs.map (· ++ ": bitstring")) ++ "; "
  s!"(* {l.1} *)\nquery {vars}event({pvEvent (C.evt l.2.1) xs}) ==> " ++
    s!"event({pvEvent (C.evt l.2.2.1) xs}).\n"

/-- The ProVerif declaration of a function symbol given as `f/n`: a constant when `n = 0`, a
constructor of `n` arguments otherwise. -/
def pvFun (s : String) : String :=
  match s.splitOn "/" with
  | [f, n] =>
    let k := n.toNat!
    if k = 0 then s!"const {f}: bitstring.\n" else
      s!"fun {f}({", ".intercalate (List.replicate k "bitstring")}): bitstring.\n"
  | _ => s!"(* {s} *)\n"

end SapicCtx

/-- **The ProVerif file of a flow description** in the layout `C`: the channel, the Boolean
constants, the projections, the function symbols, the table, the events, the queries, one
process per role and the main process. -/
def FlowDesc.toPv {A : ActSig} (D : FlowDesc N F A) (C : SapicCtx D) : String :=
  let hdr := s!"(* {C.theory} *)\nfree c: channel.\n" ++
    "const btrue: bitstring.\nconst bfalse: bitstring.\n" ++
    "reduc forall x: bitstring, y: bitstring; fst((x, y)) = x.\n" ++
    "reduc forall x: bitstring, y: bitstring; snd((x, y)) = y.\n"
  let fns := String.join (C.functions.map SapicCtx.pvFun)
  let tbl := match C.table with
    | some (tag, _) => s!"table tbl_{tag}(bitstring, bitstring).\n"
    | none => ""
  let evs := String.join (C.pvEvents.map fun ev =>
    if ev.2 = 0 then s!"event {ev.1}.\n" else
      s!"event {ev.1}({", ".intercalate (List.replicate ev.2 "bitstring")}).\n")
  let qs := String.join (C.lemmas.map C.pvQuery)
  let roles := String.join (C.roles.zipIdx.map fun rp => C.pvRole rp.2 rp.1)
  s!"{hdr}{fns}{tbl}{evs}{qs}{roles}process\n  {C.pvProcess}\n"

namespace Examples

variable {k m : ℕ} {V : Type} [Fintype V] [Nonempty V]

/-- The ProVerif file of BasicHash (`basicHashFlow`), in the layout `basicHashCtx`: tags inside
an identity, a reader whose search gets the key at an attacker-supplied handle, and the query
`wa_R`: every `Accept(x)` is preceded by `Tag(x)`. -/
noncomputable def basicHashPv [NeZero k] [NeZero m] (F : FunSig (bhNames k m V)) (h : F.Hs) :
    String :=
  (basicHashFlow F h).toPv (basicHashCtx F h)

namespace HashLock

variable {R : Type}

/-- The ProVerif file of Hash Lock (`hlFlow` with the keys of the real side and the reader's
test `check`), in the layout `hashLockCtx`: a reader that outputs its nonce and then gets the
key at an attacker-supplied handle. Hash Lock has no events, so the file has no query. -/
noncomputable def hashLockPv [NeZero k] [NeZero m] (H : V → Msg (hNames k m V) R → R) : String :=
  (hlFlow H realKey (check H realKey)).toPv (hashLockCtx H)

end HashLock

end Examples

end CatCrypt.Crypto.SquirrelLogic
