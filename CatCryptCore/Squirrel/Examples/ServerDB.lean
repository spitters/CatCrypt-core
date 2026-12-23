/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Squirrel.FlowTable

/-!
# A server database as a table

The table of server long-term secrets of the ProVerif model of Bertie (`insert server_dbs(...)`,
`get server_dbs(=server_name, db, algs) in`), as a flow description with one table. Server `j`
inserts its key `sk[j]` under its identity `idn[j]` and outputs the identity. Client session `j`
receives an identity `x` in its first block; its second block gets from the table the value
stored under `x`, which it records for its later blocks.

## Main results

* `dbDesc` — the description with tables, over any function signature.
* `dbDesc_entries` — every entry of the table after a history is `(idn[j], sk[j])` for some
  server `j`.
* `dbDesc_get` — at the store after a history that fits the capacity, the `get` of client
  session `j` succeeds exactly when the table has an entry under the identity `x` that the
  session received, and the session then records the key `sk[j']` of a server `j'` with
  `idn[j'] = x`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SquirrelLogic.Examples.ServerDB

/-! ## Names, actions and roles -/

/-- Name symbols: the identities and the long-term keys of the servers. -/
inductive DSym
  | idn
  | sk
  deriving DecidableEq

/-- The two name symbols. -/
instance DSym.fintype : Fintype DSym :=
  ⟨{.idn, .sk}, fun x => by cases x <;> simp⟩

variable (m : ℕ) (V : Type) [Fintype V] [Nonempty V]

/-- The names of `m` servers with values in `V`. -/
noncomputable abbrev dNames : NameSig where
  Sym := DSym
  Idx _ := Fin m
  Val _ := V

/-- Actions: the block of a server, the first block of a client, and the success and failure
actions of its second block. -/
inductive DAct
  | srv
  | c0
  | c1
  | c1f
  deriving DecidableEq

/-- The four actions. -/
instance DAct.fintype : Fintype DAct :=
  ⟨{.srv, .c0, .c1, .c1f}, fun x => by cases x <;> simp⟩

/-- The actions, each indexed by the session. -/
abbrev dActs : ActSig where
  Act := DAct
  Ix _ := Fin m

/-- Roles: servers and clients. -/
inductive DRole
  | srv
  | cli
  deriving DecidableEq

/-- The two roles. -/
instance DRole.fintype : Fintype DRole :=
  ⟨{.srv, .cli}, fun x => by cases x <;> simp⟩

/-- The number of blocks of a role: one for a server, two for a client. -/
def dLen : DRole → ℕ
  | .srv => 1
  | .cli => 2

/-- The role of an action. -/
def dRole : DAct → DRole
  | .srv => .srv
  | _ => .cli

/-- The block of an action. -/
def dPos : (a : DAct) → Fin (dLen (dRole a))
  | .srv => ⟨0, Nat.one_pos⟩
  | .c0 => ⟨0, Nat.two_pos⟩
  | .c1 => ⟨1, Nat.one_lt_two⟩
  | .c1f => ⟨1, Nat.one_lt_two⟩

/-! ## The description -/

variable {m V} {F : FunSig (dNames m V)}

/-- The blocks of session `j` of a role: the server outputs its identity; the client accepts its
input in its first block and outputs `true` in its second, or `false` when its `get` fails. -/
def blkOf : (r : DRole) → Fin m → (b : Fin (dLen r)) → Block (dNames m V) F Empty (Fin b.val)
  | .srv, j, _ => ⟨[], none, .name DSym.idn j, none⟩
  | .cli, _, ⟨0, _⟩ => ⟨[], none, .bool true, none⟩
  | .cli, _, ⟨1, _⟩ => ⟨[], none, .bool true, some (.bool false)⟩

/-- The flow of servers and clients, with `m` sessions of each role. -/
def dFlow : FlowDesc (dNames m V) F (dActs m) where
  Role := DRole
  Sess _ := Fin m
  len := dLen
  Evt := Empty
  blk := blkOf
  role := dRole
  pos := dPos
  ok
    | .c1f => false
    | _ => true
  sess _ j := j

/-- The `insert` of a block: server `j` inserts `(idn[j], sk[j])`. -/
def insOf : (r : DRole) → Fin m → (b : Fin (dLen r)) →
    Option (Unit × STm (dNames m V) F (Fin b.val) × STm (dNames m V) F (Fin b.val))
  | .srv, j, _ => some ((), .name DSym.idn j, .name DSym.sk j)
  | .cli, _, _ => none

/-- The `get` of a block: the second block of a client gets the entry under its first input. -/
def getOf : (r : DRole) → Fin m → (b : Fin (dLen r)) →
    Option (Unit × STm (dNames m V) F (Fin b.val))
  | .cli, _, ⟨1, _⟩ => some ((), .var ⟨0, Nat.one_pos⟩)
  | _, _, _ => none

/-- **The server database.** One table, of capacity `m`, written by the servers and read by the
clients. -/
def dbDesc : FlowDescT (dNames m V) F (dActs m) where
  D := dFlow
  Tbl := Unit
  cap := m
  ins := insOf
  get := getOf

/-- The role type of `dbDesc` is finite. -/
instance : Fintype (dbDesc (m := m) (V := V) (F := F)).D.Role := DRole.fintype

/-- The role type of `dbDesc` has decidable equality. -/
instance : DecidableEq (dbDesc (m := m) (V := V) (F := F)).D.Role :=
  inferInstanceAs (DecidableEq DRole)

/-- The session types of `dbDesc` are finite. -/
instance (r : (dbDesc (m := m) (V := V) (F := F)).D.Role) :
    Fintype ((dbDesc (m := m) (V := V) (F := F)).D.Sess r) :=
  inferInstanceAs (Fintype (Fin m))

/-- The session types of `dbDesc` have decidable equality. -/
instance (r : (dbDesc (m := m) (V := V) (F := F)).D.Role) :
    DecidableEq ((dbDesc (m := m) (V := V) (F := F)).D.Sess r) :=
  inferInstanceAs (DecidableEq (Fin m))

/-! ## The table and its lookup -/

/-- **The entries of the database.** Every entry of the table after a history is the identity and
the key of one server. -/
theorem dbDesc_entries (ν : NameVal (dNames m V)) (h : SqHist F (dActs m)) :
    ∀ e ∈ (dbDesc (F := F)).entries ν h (),
      ∃ j : Fin m, e = (.name DSym.idn (ν DSym.idn j), .name DSym.sk (ν DSym.sk j)) := by
  induction h with
  | nil => simp [FlowDescT.entries]
  | cons x h ih =>
    intro e he
    simp only [FlowDescT.entries] at he
    split at he
    · exact ih e he
    · rename_i e' hx
      rcases List.mem_cons.mp he with rfl | he
      · obtain ⟨a, i, inp, ex, out⟩ := x
        cases a <;>
          simp only [FlowDescT.insEntry, FlowDescT.insAt, dbDesc, insOf, dFlow, dRole,
            STm.eval] at hx
        · grind
        all_goals simp at hx
      · exact ih e he

open Classical in
/-- **The lookup of the client.** At the store after a history that fits the capacity, the `get`
of client session `j` succeeds exactly when the table has an entry under the identity `x` that
the session received in its first block, and the value it records is then the key `sk[j']` of a
server `j'` with identity `x`. -/
theorem dbDesc_get (ν : NameVal (dNames m V)) (h : SqHist F (dActs m))
    (hT : (dbDesc (F := F)).Fits ν h) (j : Fin m) (inp : SqMsg F) :
    let T := dbDesc (m := m) (V := V) (F := F)
    let x := T.earlierT ν h DAct.c1 j ⟨0, Nat.one_pos⟩
    let w := T.toSqST.cellVal ν (T.toSqST.storeOf ν h)
    ((((T.getOK DAct.c1 j).eval ν inp w).isTrue = true ↔ ∃ e ∈ T.entries ν h (), e.1 = x) ∧
      (((T.getOK DAct.c1 j).eval ν inp w).isTrue = true →
        ∃ j' : Fin m, .name DSym.idn (ν DSym.idn j') = x ∧
          (T.recTm DAct.c1 j).eval ν inp w = .name DSym.sk (ν DSym.sk j'))) := by
  intro T x w
  have hg := T.toSqST_get ν h hT DAct.c1 j () (.var ⟨0, Nat.one_pos⟩) rfl inp
  simp only [STm.eval] at hg
  refine ⟨hg.1, fun hok => ?_⟩
  obtain ⟨e, he, hex⟩ := hg.1.mp hok
  obtain ⟨e', hfind⟩ : ∃ e', (T.entries ν h ()).find?
      (fun e => decide (e.1 = T.earlierT ν h DAct.c1 j ⟨0, Nat.one_pos⟩)) = some e' :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨e, he, by simpa using hex⟩)
  have hp := List.find?_some hfind
  obtain ⟨j', rfl⟩ := dbDesc_entries ν h e' (List.mem_of_find?_eq_some hfind)
  exact ⟨j', of_decide_eq_true hp, by grind⟩

end CatCrypt.Crypto.SquirrelLogic.Examples.ServerDB
