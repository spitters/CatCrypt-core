"""Reader of CryptoVerif proof traces (schema "catcrypt-cv-trace", version 1.0.0).

A trace is the JSON file that the patched CryptoVerif 2.13 of the private
repository cv-export writes with `-json-trace FILE` (module
`cryptoverif/src/exportjson.ml`, whose header documents the schema). This
module loads a trace into dataclasses. It is data processing only and loads no
Lean.

The constructors of the game syntax (inputprocess: Nil Par Repl OracleDecl;
process: Yield EventAbort Restr Test Find Return Let EventP Insert Get
NewTable; term: Var ReplIndex FunApp TestE FindE LetE ResE EventAbortE EventE
InsertE GetE; pattern: PatVar PatTuple PatEqual; fungroup: ReplRestr Fun) and
the declarations, games, states and equivalences are typed dataclasses. The
other sorts (probabilities, queries, instructions, detailed instructions, ...)
are `Node(sort, k, fields)` with their fields decoded by the same table, so a
term inside an instruction is a typed `Term`.

The reader fails with `TraceError` on a schema name or version other than the
pinned one, on an unknown constructor, on a missing or unexpected field, on a
value of the wrong JSON type, and on a reference to an undeclared symbol,
game, state or equivalence.

Usage as a library:   trace = load("model.trace.json")
Usage as a script:    python3 -I scripts/cv2lean/cvast.py model.trace.json
                      (prints a summary of the trace)

A JSON key that is a Python keyword is the field name with a trailing
underscore (`else` -> `else_`); generic `Node`/`Record` fields keep the JSON
keys.
"""

from __future__ import annotations

import os
import sys

if __name__ == "__main__":
    # Run as a script, this file's directory would come first on sys.path and
    # this module would shadow the standard library module `ast`, which
    # `dataclasses` imports through `inspect`.
    _here = os.path.dirname(os.path.abspath(__file__))
    sys.path[:] = [p for p in sys.path if os.path.abspath(p or os.curdir) != _here]

import json
import keyword
from dataclasses import dataclass, field, fields
from typing import Any, ClassVar, Optional, Union

SCHEMA_NAME = "catcrypt-cv-trace"
SCHEMA_VERSION = "1.0.0"


class TraceError(Exception):
    """The file is not a trace of the pinned schema."""


# ---------------------------------------------------------------------------
# Section 1.1 constructors: terms, patterns, processes, fungroups


class Term:
    """Base class of the 11 term constructors (Types.term_desc)."""


class Pattern:
    """Base class of PatVar, PatTuple, PatEqual (Types.pattern)."""


class InputProcess:
    """Base class of Nil, Par, Repl, OracleDecl (Types.inputprocess_desc)."""


class Process:
    """Base class of the 11 oracle-body constructors (Types.process_desc)."""


class Fungroup:
    """Base class of ReplRestr, Fun (Types.fungroup)."""


@dataclass(frozen=True)
class BinderRef:
    b: str
    idx: list[Term]


@dataclass(frozen=True)
class BranchVar:
    b: str
    ri: str


@dataclass(frozen=True)
class Branch:
    """A branch of find: `vars` bound by searching, `defined` the defined
    condition, `cond` the condition, `then` a Term, a Process or (in a
    detailed instruction) a program point Node."""
    vars: list[BranchVar]
    defined: list[BinderRef]
    cond: Term
    then: Any


@dataclass(frozen=True)
class FindInfo:
    """`k` is Nothing, Unique or UniqueToProve (then `f` is the symbol)."""
    k: str
    f: Optional[str] = None


@dataclass(frozen=True)
class Var(Term):
    b: str
    idx: list[Term]
    ty: str
    occ: int


@dataclass(frozen=True)
class ReplIndex(Term):
    ri: str
    ty: str
    occ: int


@dataclass(frozen=True)
class FunApp(Term):
    f: str
    args: list[Term]
    ty: str
    occ: int


@dataclass(frozen=True)
class TestE(Term):
    cond: Term
    then: Term
    else_: Term
    ty: str
    occ: int


@dataclass(frozen=True)
class FindE(Term):
    branches: list[Branch]
    else_: Term
    info: FindInfo
    ty: str
    occ: int


@dataclass(frozen=True)
class LetE(Term):
    pat: Pattern
    val: Term
    then: Term
    else_: Optional[Term]
    ty: str
    occ: int


@dataclass(frozen=True)
class ResE(Term):
    b: str
    body: Term
    ty: str
    occ: int


@dataclass(frozen=True)
class EventAbortE(Term):
    event: str
    ty: str
    occ: int


@dataclass(frozen=True)
class EventE(Term):
    event: Term
    body: Term
    ty: str
    occ: int


@dataclass(frozen=True)
class InsertE(Term):
    table: str
    args: list[Term]
    body: Term
    ty: str
    occ: int


@dataclass(frozen=True)
class GetE(Term):
    table: str
    pats: list[Pattern]
    cond: Optional[Term]
    then: Term
    else_: Term
    info: FindInfo
    ty: str
    occ: int


@dataclass(frozen=True)
class PatVar(Pattern):
    b: str


@dataclass(frozen=True)
class PatTuple(Pattern):
    f: str
    pats: list[Pattern]


@dataclass(frozen=True)
class PatEqual(Pattern):
    t: Term


@dataclass(frozen=True)
class Nil(InputProcess):
    occ: int


@dataclass(frozen=True)
class Par(InputProcess):
    left: InputProcess
    right: InputProcess
    occ: int


@dataclass(frozen=True)
class Repl(InputProcess):
    ri: str
    body: InputProcess
    occ: int


@dataclass(frozen=True)
class OracleDecl(InputProcess):
    oracle: str
    indices: list[str]
    pats: list[Pattern]
    body: Process
    occ: int


@dataclass(frozen=True)
class Yield(Process):
    occ: int


@dataclass(frozen=True)
class EventAbort(Process):
    event: str
    occ: int


@dataclass(frozen=True)
class Restr(Process):
    b: str
    body: Process
    occ: int


@dataclass(frozen=True)
class Test(Process):
    cond: Term
    then: Process
    else_: Process
    occ: int


@dataclass(frozen=True)
class Find(Process):
    branches: list[Branch]
    else_: Process
    info: FindInfo
    occ: int


@dataclass(frozen=True)
class Return(Process):
    args: list[Term]
    cont: InputProcess
    occ: int


@dataclass(frozen=True)
class Let(Process):
    pat: Pattern
    val: Term
    then: Process
    else_: Process
    occ: int


@dataclass(frozen=True)
class EventP(Process):
    event: Term
    body: Process
    occ: int


@dataclass(frozen=True)
class Insert(Process):
    table: str
    args: list[Term]
    body: Process
    occ: int


@dataclass(frozen=True)
class Get(Process):
    table: str
    pats: list[Pattern]
    cond: Optional[Term]
    then: Process
    else_: Process
    info: FindInfo
    occ: int


@dataclass(frozen=True)
class NewTable(Process):
    table: str
    body: Process
    occ: int


@dataclass(frozen=True)
class RestrEntry:
    """A restriction of a fungroup; `opt` is NoOpt, Unchanged or DontKnow."""
    b: str
    opt: str


@dataclass(frozen=True)
class ReplRestr(Fungroup):
    repl: Optional[str]
    restr: list[RestrEntry]
    groups: list[Fungroup]


@dataclass(frozen=True)
class Fun(Fungroup):
    oracle: str
    inputs: list[str]
    term: Term
    priority: int
    opt: str


@dataclass(frozen=True)
class EqMemberEntry:
    """`mode` is ExistEquiv or AllEquiv."""
    group: Fungroup
    mode: str


# ---------------------------------------------------------------------------
# Generic nodes of the other sorts


@dataclass(frozen=True)
class Node:
    """A constructor `k` of sort `sort` (probaf, query, instruct, ...)."""
    sort: str
    k: str
    fields: dict[str, Any]

    def __getitem__(self, key: str) -> Any:
        return self.fields[key]


@dataclass(frozen=True)
class Record:
    """An auxiliary record of name `name` (see RECORDS)."""
    name: str
    fields: dict[str, Any]

    def __getitem__(self, key: str) -> Any:
        return self.fields[key]


# ---------------------------------------------------------------------------
# Declarations, games, states, equivalences, the trace


@dataclass(frozen=True)
class Param:
    id: str
    name: str
    size: int


@dataclass(frozen=True)
class Proba:
    id: str
    name: str
    args: Optional[list[Optional[list[int]]]]
    estimate: int


@dataclass(frozen=True)
class Type:
    id: str
    name: str
    cat: Node
    options: list[str]
    options_bits: int
    size: Optional[list[int]]
    pcoll: Optional[list[int]]


@dataclass(frozen=True)
class Function:
    id: str
    name: str
    args: list[str]
    result: str
    cat: Node
    options: list[str]
    options_bits: int
    eq_theory: Node


@dataclass(frozen=True)
class Table:
    id: str
    name: str
    types: list[str]
    local: Optional[int]


@dataclass(frozen=True)
class Oracle:
    id: str
    name: str
    index_types: list[str]
    arg_types: list[str]
    ret_types: Optional[list[str]]
    channel: Node


@dataclass(frozen=True)
class ReplIndexDecl:
    id: str
    name: str
    sname: str
    vname: int
    type: str


@dataclass(frozen=True)
class Binder:
    id: str
    name: str
    sname: str
    vname: int
    type: str
    indices: list[str]


@dataclass(frozen=True)
class Equivalence:
    id: int
    name: Node
    name_text: str
    text: str
    gen: Optional[int]
    lhs: list[EqMemberEntry]
    rhs: list[EqMemberEntry]
    proba: list[Node]
    proba_text: str
    priority: int
    auto: bool
    opt: str


@dataclass(frozen=True)
class Game:
    id: int
    number: int
    expanded: bool
    process: Optional[InputProcess]
    forgotten: Optional[str]
    queries: list[Record]
    restrictions: list[Record]


@dataclass(frozen=True)
class Step:
    """The instruction that produced a state from the state `state`."""
    instruct: Node
    text: str
    proba: list[Node]
    proba_text: str
    detailed: list[Node]
    detailed_text: list[str]
    state: int


@dataclass(frozen=True)
class State:
    id: int
    game: int
    tag: Optional[str]
    prev: Optional[Step]


@dataclass
class Trace:
    schema: str
    version: str
    cryptoverif: str
    input: Record
    params: list[Param]
    probas: list[Proba]
    types: list[Type]
    functions: list[Function]
    tables: list[Table]
    oracles: list[Oracle]
    repl_indices: list[ReplIndexDecl]
    binders: list[Binder]
    statements: list[Record]
    collisions: list[Record]
    equiv_decls: list[Record]
    equivalences: list[Equivalence]
    games: list[Game]
    states: list[State]
    roots: list[int]
    proved_queries: list[Record]
    unproved_queries: list[Record]
    by_id: dict[str, dict[str, Any]] = field(default_factory=dict, repr=False)

    def binder(self, i: str) -> Binder:
        return self.by_id["binder"][i]

    def function(self, i: str) -> Function:
        return self.by_id["fun"][i]

    def type(self, i: str) -> Type:
        return self.by_id["type"][i]

    def chain(self, state: int) -> list[State]:
        """The states from the initial one to `state`, in order."""
        out = []
        cur: Optional[int] = state
        while cur is not None:
            st = self.states[cur]
            out.append(st)
            cur = st.prev.state if st.prev is not None else None
        out.reverse()
        return out

    def final_chain(self) -> list[State]:
        """The main sequence of the proof: the chain of the first root."""
        return self.chain(self.roots[0])


# ---------------------------------------------------------------------------
# The schema table.
#
# A spec is "str", "int", "bool", "num", "pair" (two ints), a reference
# "@binder" "@ri" "@fun" "@type" "@table" "@oracle" "@param" "@proba"
# (string ids) or "#game" "#state" "#equiv" (integer ids), a sort or record
# name, L(spec) for a list, O(spec) for a value that may be null.


def L(spec: Any) -> tuple:
    return ("list", spec)


def O(spec: Any) -> tuple:
    return ("opt", spec)


TERM_TAIL = {"ty": "@type", "occ": "int"}
OCC = {"occ": "int"}

# sort -> constructor -> (class or None for Node, field specs)
SORTS: dict[str, dict[str, tuple[Optional[type], dict[str, Any]]]] = {
    "term": {
        "Var": (Var, {"b": "@binder", "idx": L("term"), **TERM_TAIL}),
        "ReplIndex": (ReplIndex, {"ri": "@ri", **TERM_TAIL}),
        "FunApp": (FunApp, {"f": "@fun", "args": L("term"), **TERM_TAIL}),
        "TestE": (TestE, {"cond": "term", "then": "term", "else": "term", **TERM_TAIL}),
        "FindE": (FindE, {"branches": L("branch_t"), "else": "term", "info": "info", **TERM_TAIL}),
        "LetE": (LetE, {"pat": "pattern", "val": "term", "then": "term", "else": O("term"),
                        **TERM_TAIL}),
        "ResE": (ResE, {"b": "@binder", "body": "term", **TERM_TAIL}),
        "EventAbortE": (EventAbortE, {"event": "@fun", **TERM_TAIL}),
        "EventE": (EventE, {"event": "term", "body": "term", **TERM_TAIL}),
        "InsertE": (InsertE, {"table": "@table", "args": L("term"), "body": "term", **TERM_TAIL}),
        "GetE": (GetE, {"table": "@table", "pats": L("pattern"), "cond": O("term"),
                        "then": "term", "else": "term", "info": "info", **TERM_TAIL}),
    },
    "pattern": {
        "PatVar": (PatVar, {"b": "@binder"}),
        "PatTuple": (PatTuple, {"f": "@fun", "pats": L("pattern")}),
        "PatEqual": (PatEqual, {"t": "term"}),
    },
    "info": {
        "Nothing": (FindInfo, {}),
        "Unique": (FindInfo, {}),
        "UniqueToProve": (FindInfo, {"f": "@fun"}),
    },
    "inputprocess": {
        "Nil": (Nil, dict(OCC)),
        "Par": (Par, {"left": "inputprocess", "right": "inputprocess", **OCC}),
        "Repl": (Repl, {"ri": "@ri", "body": "inputprocess", **OCC}),
        "OracleDecl": (OracleDecl, {"oracle": "@oracle", "indices": L("@ri"),
                                    "pats": L("pattern"), "body": "process", **OCC}),
    },
    "process": {
        "Yield": (Yield, dict(OCC)),
        "EventAbort": (EventAbort, {"event": "@fun", **OCC}),
        "Restr": (Restr, {"b": "@binder", "body": "process", **OCC}),
        "Test": (Test, {"cond": "term", "then": "process", "else": "process", **OCC}),
        "Find": (Find, {"branches": L("branch_p"), "else": "process", "info": "info", **OCC}),
        "Return": (Return, {"args": L("term"), "cont": "inputprocess", **OCC}),
        "Let": (Let, {"pat": "pattern", "val": "term", "then": "process", "else": "process",
                      **OCC}),
        "EventP": (EventP, {"event": "term", "body": "process", **OCC}),
        "Insert": (Insert, {"table": "@table", "args": L("term"), "body": "process", **OCC}),
        "Get": (Get, {"table": "@table", "pats": L("pattern"), "cond": O("term"),
                      "then": "process", "else": "process", "info": "info", **OCC}),
        "NewTable": (NewTable, {"table": "@table", "body": "process", **OCC}),
    },
    "fungroup": {
        "ReplRestr": (ReplRestr, {"repl": O("@ri"), "restr": L("restr_entry"),
                                  "groups": L("fungroup")}),
        "Fun": (Fun, {"oracle": "@oracle", "inputs": L("@binder"), "term": "term",
                      "priority": "int", "opt": "str"}),
    },
    # program points of detailed instructions
    "pp": {
        "DProcess": (None, {"occ": "int"}),
        "DInputProcess": (None, {"occ": "int"}),
        "DTerm": (None, {"occ": "int"}),
        "DFunRestr": (None, {}),
        "DFunArgs": (None, {"occ": "int"}),
        "DGenVar": (None, {}),
        "DNone": (None, {}),
    },
    "qterm": {
        "QEvent": (None, {"injective": "bool", "t": "term"}),
        "QTerm": (None, {"t": "term"}),
        "QNot": (None, {"q": "qterm"}),
        "QAnd": (None, {"left": "qterm", "right": "qterm"}),
        "QOr": (None, {"left": "qterm", "right": "qterm"}),
        "QExists": (None, {"vars": L("@binder"), "q": "qterm"}),
        "QForall": (None, {"vars": L("@binder"), "q": "qterm"}),
    },
    "secret_opt": {
        "Reachability": (None, {"onesession": "bool"}),
        "RealOrRandom": (None, {"onesession": "bool"}),
        "Bit": (None, {}),
    },
    "query": {
        "QSecret": (None, {"b": "@binder", "public": L("@binder"), "opt": "secret_opt"}),
        "QEventQ": (None, {"hyp": L("hyp"), "concl": "qterm", "public": L("@binder")}),
        "QEquivalence": (None, {"state": "#state", "public": L("@binder"), "from_lhs": "bool"}),
        "QEquivalenceFinal": (None, {"game": "#game", "public": L("@binder")}),
        "QDiffEquivalence": (None, {"public": L("@binder")}),
        "AbsentQuery": (None, {}),
    },
    "proof": {
        "Proved": (None, {"queries": L("query"), "proba": "probaf", "state": "#state"}),
        "ToProve": (None, {}),
        "Inactive": (None, {}),
    },
    "setf": {
        "SetProba": (None, {"p": "probaf"}),
        "SetEvent": (None, {"event": "@fun", "game": "#game", "public": L("@binder"),
                            "status": "proof"}),
    },
    "action": {
        "AFunApp": (None, {"f": "@fun"}),
        "APatFunApp": (None, {"f": "@fun"}),
        "AReplIndex": (None, {}),
        "AArrayAccess": (None, {"n": "int"}),
        "ANew": (None, {"ty": "@type"}),
        "ANewOracle": (None, {}),
        "AIf": (None, {}),
        "AFind": (None, {"n": "int"}),
    },
    "probaf": {
        "Proba": (None, {"p": "@proba", "args": L("probaf")}),
        "Count": (None, {"param": "@param"}),
        "OCount": (None, {"oracle": "@oracle", "n": "int"}),
        "Add": (None, {"left": "probaf", "right": "probaf"}),
        "Mul": (None, {"left": "probaf", "right": "probaf"}),
        "Sub": (None, {"left": "probaf", "right": "probaf"}),
        "Div": (None, {"left": "probaf", "right": "probaf"}),
        "Power": (None, {"base": "probaf", "exp": "int"}),
        "Cst": (None, {"value": "num"}),
        "Zero": (None, {}),
        "Max": (None, {"args": L("probaf")}),
        "Min": (None, {"args": L("probaf")}),
        "Card": (None, {"ty": "@type"}),
        "EpsFind": (None, {}),
        "EpsRand": (None, {"ty": "@type"}),
        "PColl2Rand": (None, {"ty": "@type"}),
        "PColl1Rand": (None, {"ty": "@type"}),
        "AttTime": (None, {}),
        "Time": (None, {"name": "str", "cat": "time_cat", "p": "probaf"}),
        "ActTime": (None, {"action": "action", "args": L("probaf")}),
        "Maxlength": (None, {"game": "#game", "t": "term"}),
        "TypeMaxlength": (None, {"ty": "@type"}),
        "Length": (None, {"f": "@fun", "args": L("probaf")}),
        "OptimIf": (None, {"cond": "optimcond", "then": "probaf", "else": "probaf"}),
        "Advt": (None, {"game": "#game", "add_current": "bool", "queries": L("advt_query")}),
        "ProbaAssume": (None, {}),
    },
    "time_cat": {
        "Game": (None, {"game": "#game"}),
        "Context": (None, {"game": "#game"}),
        "Complex": (None, {}),
    },
    "optimcond": {
        "OCProbaFun": (None, {"name": "str", "args": L("probaf")}),
        "OCBoolFun": (None, {"name": "str", "args": L("optimcond")}),
    },
    "proba_bound": {
        "BLeq": (None, {"left": "probaf", "right": "probaf"}),
        "BSameGame": (None, {"game1": "#game", "game2": "#game", "p": "probaf"}),
    },
    "eqname": {
        "CstName": (None, {"name": "str", "loc": "str"}),
        "ParName": (None, {"name": "str", "arg": "str", "loc": "str"}),
        "NoName": (None, {}),
    },
    "eqname_rev": {
        "Normal": (None, {"name": "eqname"}),
        "Revert": (None, {"name": "eqname"}),
    },
    "exec_point": {
        "EPVar": (None, {"b": "@binder"}),
        "EPOracle": (None, {"t": "term"}),
    },
    "user_info": {
        "VarList": (None, {"vars": L("@binder"), "stop": "bool"}),
        "Detailed": (None, {"var_map": O("var_map"), "term_map": O("term_map")}),
    },
    "coll_elim": {
        "CollVars": (None, {"names": L("str")}),
        "CollTypes": (None, {"names": L("str")}),
        "CollTerms": (None, {"occs": L("int")}),
    },
    "rem_set": {
        "Binders": (None, {"vars": L("@binder")}),
        "FindCond": (None, {}),
        "Minimal": (None, {}),
        "EqSide": (None, {}),
        "NoRemAssign": (None, {}),
    },
    "move_set": {
        "MAll": (None, {}),
        "MNoArrayRef": (None, {}),
        "MLet": (None, {}),
        "MNew": (None, {}),
        "MNewNoArrayRef": (None, {}),
        "MBinders": (None, {"vars": L("@binder")}),
        "MUp": (None, {"vars": L("@binder"), "occ": "int"}),
    },
    "merge_mode": {
        "MNoBranchVar": (None, {}),
        "MCreateBranchVar": (None, {}),
        "MCreateBranchVarAtProc": (None, {"occs": L("int"), "ris": L("@ri")}),
        "MCreateBranchVarAtTerm": (None, {"occs": L("int"), "ris": L("@ri")}),
    },
    "branch_spec": {
        "BSElse": (None, {}),
        "BSThen": (None, {"n": "int"}),
    },
    "merge_command": {
        "MC_None": (None, {}),
        "MC_Target": (None, {"target": "branch_spec"}),
        "MC_SourceTarget": (None, {"sources": L("int"), "target": "branch_spec"}),
    },
    "guess_arg": {
        "GuessVar": (None, {"var": "binderref", "no_test": "bool"}),
        "GuessRepl": (None, {"ri": "@ri", "and_above": "bool"}),
        "GuessOcc": (None, {"occ": "int", "and_above": "bool"}),
    },
    "move_pos": {
        "MoveOcc": (None, {"occ": "int"}),
        "MoveFun": (None, {"f": "@fun"}),
    },
    "move_if_arg": {
        "MovePos": (None, {"pos": L("move_pos")}),
        "MoveLevel": (None, {"level": "int"}),
        "MoveToTerm": (None, {"occs": O(L("int"))}),
    },
    "reorder_command": {
        "CBranches": (None, {"order": L("int")}),
        "CIndices": (None, {"branches": L("cindex")}),
    },
    "instruct": {
        "ExpandGetInsert_ProveUnique": (None, {}),
        "Expand": (None, {}),
        "Simplify": (None, {"collector": "bool", "coll_elim": L("coll_elim")}),
        "SimplifyNonexpanded": (None, {}),
        "GlobalDepAnal": (None, {"b": "@binder", "coll_elim": L("coll_elim")}),
        "RemoveAssign": (None, {"sarename_new": "bool", "set": "rem_set"}),
        "UseVariable": (None, {"vars": L("@binder")}),
        "SArenaming": (None, {"b": "@binder"}),
        "MoveNewLet": (None, {"set": "move_set"}),
        "CryptoTransf": (None, {"equiv": "equiv_nm", "user_info": "user_info"}),
        "InsertEvent": (None, {"event": "str", "occ": "int"}),
        "InsertInstruct": (None, {"instruction": "str", "occ": "int"}),
        "ReplaceTerm": (None, {"term": "str", "occ": "int", "check": "str"}),
        "MergeArrays": (None, {"vars": L(L("@binder")), "mode": "merge_mode"}),
        "MergeBranches": (None, {"branches": L("merge_branch")}),
        "Proof": (None, {"queries": L("proof_query")}),
        "IFocus": (None, {"queries": L("query")}),
        "Guess": (None, {"arg": "guess_arg"}),
        "GuessBranch": (None, {"occ": "int", "no_test": "bool"}),
        "MoveIf": (None, {"arg": "move_if_arg"}),
        "Reorder_find": (None, {"occ": "int", "command": "reorder_command"}),
    },
    "simplify": {
        "SReplaceTerm": (None, {"from": "term", "to": "term"}),
        "STestTrue": (None, {"pp": "pp"}),
        "STestFalse": (None, {"pp": "pp"}),
        "STestMerge": (None, {"pp": "pp"}),
        "STestOr": (None, {"pp": "pp"}),
        "STestEElim": (None, {"t": "term"}),
        "SFindBranchRemoved": (None, {"pp": "pp", "branch": "branch_pp"}),
        "SFindBranchNotTaken": (None, {"pp": "pp", "branch": "branch_pp"}),
        "SFindSingleBranch": (None, {"pp": "pp", "branch": "branch_pp"}),
        "SFindRemoved": (None, {"pp": "pp"}),
        "SFindElseRemoved": (None, {"pp": "pp"}),
        "SFindBranchMerge": (None, {"pp": "pp", "branches": L("branch_pp")}),
        "SFindDeflist": (None, {"pp": "pp", "old": L("binderref"), "new": L("binderref")}),
        "SFindinFindCondition": (None, {"pp": "pp", "t": "term"}),
        "SFindinFindBranch": (None, {"pp": "pp", "pp2": "pp"}),
        "SFindtoTest": (None, {"pp": "pp"}),
        "SFindIndexKnown": (None, {"pp": "pp", "branch": "branch_pp", "subst": L("subst")}),
        "SFindInferUnique": (None, {"pp": "pp"}),
        "SLetElseRemoved": (None, {"pp": "pp"}),
        "SLetRemoved": (None, {"pp": "pp"}),
        "SLetSimplifyPattern": (None, {"pp": "pp", "transfo": L("let_transfo")}),
        "SResRemoved": (None, {"pp": "pp"}),
        "SResToAssign": (None, {"pp": "pp"}),
        "SEventRemoved": (None, {"pp": "pp"}),
        "SAdvLoses": (None, {"pp": "pp"}),
    },
    "detailed": {
        "DExpandGetInsert": (None, {"table": "@table"}),
        "DProveUnique": (None, {"pp": "pp"}),
        "DExpandIfFind": (None, {"simplify": L("simplify")}),
        "DSimplify": (None, {"simplify": L("simplify")}),
        "DGlobalDepAnal": (None, {"b": "@binder", "coll_elim": L("coll_elim")}),
        "DLetSimplifyPattern": (None, {"pp": "pp", "transfo": L("let_transfo")}),
        "DRemoveAssign": (None, {"b": "@binder", "def_change": "str", "usage_change": "str"}),
        "DUseVariable": (None, {"b": "@binder", "replaced": L("from_to")}),
        "DSArenaming": (None, {"b": "@binder", "new_vars": L("@binder")}),
        "DMoveNew": (None, {"b": "@binder"}),
        "DMoveLet": (None, {"b": "@binder"}),
        "DMoveNewUp": (None, {"vars": L("@binder"), "occ": "int", "b": "@binder"}),
        "DMoveLetUp": (None, {"vars": L("@binder"), "occ": "int", "b": "@binder"}),
        "DCryptoTransf": (None, {"equiv": "equiv_nm", "user_info": "user_info"}),
        "DInsertEvent": (None, {"event": "@fun", "occ": "int"}),
        "DInsertInstruct": (None, {"instruction": "str", "occ": "int"}),
        "DReplaceTerm": (None, {"from": "term", "to": "term", "occ": "int"}),
        "DMergeArrays": (None, {"vars": L(L("@binder")), "mode": "merge_mode"}),
        "DMergeBranches": (None, {"occ": "int", "merged": L("int")}),
        "DMergeBranchesE": (None, {"occ": "int", "merged": L("int")}),
        "DGuess": (None, {"arg": "guess_arg"}),
        "DGuessBranch": (None, {"occ": "int"}),
        "DMoveIf": (None, {"moves": L("move_pair")}),
        "DMoveIfToTerm": (None, {"occs": L("int")}),
        "DReorder_find": (None, {"pp": "pp", "command": "reorder_command"}),
    },
    "type_cat": {
        "BitString": (None, {}),
        "Interv": (None, {"param": "@param"}),
    },
    "fun_cat": {
        **{k: (None, {}) for k in ("Std", "Tuple", "Equal", "LetEqual", "Diff", "ForAllDiff",
                                   "Or", "And", "If", "Event", "NonUniqueEvent", "SepLetFun",
                                   "GuessCst")},
        "Proj": (None, {"f": "@fun", "n": "int"}),
        "Alias": (None, {"f": "@fun"}),
    },
    "eq_theory": {
        "NoEq": (None, {}),
        "Commut": (None, {}),
        "Assoc": (None, {}),
        "AssocCommut": (None, {}),
        "AssocN": (None, {"f": "@fun", "neutral": "@fun"}),
        "AssocCommutN": (None, {"f": "@fun", "neutral": "@fun"}),
        "Group": (None, {"mult": "@fun", "inv": "@fun", "neutral": "@fun"}),
        "CommutGroup": (None, {"mult": "@fun", "inv": "@fun", "neutral": "@fun"}),
        "ACUN": (None, {"xor": "@fun", "neutral": "@fun"}),
    },
    "channel": {
        "ChUnset": (None, {}),
        "NoChan": (None, {}),
        "Channel": (None, {"name": "str"}),
    },
    "indep_cond": {
        "IC_And": (None, {"left": "indep_cond", "right": "indep_cond"}),
        "IC_Or": (None, {"left": "indep_cond", "right": "indep_cond"}),
        "IC_True": (None, {}),
        "IC_Indep": (None, {"b1": "@binder", "b2": "@binder"}),
    },
}

_BRANCH = {"vars": L("branch_var"), "defined": L("binderref"), "cond": "term"}

# record -> (class or None for Record, field specs)
RECORDS: dict[str, tuple[Optional[type], dict[str, Any]]] = {
    "binderref": (BinderRef, {"b": "@binder", "idx": L("term")}),
    "branch_var": (BranchVar, {"b": "@binder", "ri": "@ri"}),
    "branch_t": (Branch, {**_BRANCH, "then": "term"}),
    "branch_p": (Branch, {**_BRANCH, "then": "process"}),
    "branch_pp": (Branch, {**_BRANCH, "then": "pp"}),
    "restr_entry": (RestrEntry, {"b": "@binder", "opt": "str"}),
    "eqmember_entry": (EqMemberEntry, {"group": "fungroup", "mode": "str"}),
    "hyp": (None, {"injective": "bool", "t": "term"}),
    "advt_query": (None, {"query": "query", "status": "proof"}),
    "equiv_nm": (None, {"equiv": "#equiv", "name_mapping": L("name_map")}),
    "name_map": (None, {"rhs_var": "@binder", "lhs_var": "@binder",
                        "def_check": L("exec_point")}),
    "var_map": (None, {"pairs": L("var_pair"), "game_vars": L("@binder"), "stop": "bool"}),
    "var_pair": (None, {"game_var": "@binder", "equiv_var": "@binder"}),
    "term_map": (None, {"pairs": L("term_pair"), "stop": "bool"}),
    "term_pair": (None, {"occ": "int", "oracle": "term"}),
    "merge_branch": (None, {"occ": "int", "command": "merge_command"}),
    "proof_query": (None, {"query": "query", "game": "#game", "proba": "probaf"}),
    "cindex": (None, {"branch": "int", "order": L("str")}),
    "subst": (None, {"b": "@binder", "t": "term"}),
    "let_transfo": (None, {"pat": "pattern", "kind": "str"}),
    "from_to": (None, {"from": "term", "to": "term"}),
    "move_pair": (None, {"from": "int", "to": "int"}),
    "cur_query": (None, {"query": "query", "game": "#game", "init": O("query"),
                         "status": "proof"}),
    "restriction": (None, {"phi": "qterm", "not_phi": "qterm"}),
    "collision": (None, {"name": "eqname_rev", "restr": L("@binder"), "forall": L("@binder"),
                         "lhs": "term", "proba": "probaf", "rhs": "term",
                         "indep_cond": "indep_cond", "side_cond": "term",
                         "restr_may_be_equal": "bool", "active": "bool", "text": "str"}),
    "equiv_decl": (None, {"name": "eqname", "special": O("str"), "fixed": "bool",
                          "priority": "int", "auto": "bool"}),
    "proved_query": (None, {"query": "query", "game": "#game", "init": O("query"),
                            "bounds": L("proba_bound"), "assume": "bool", "proba": "probaf",
                            "proba_text": "str"}),
    "unproved_query": (None, {"query": "query", "game": "#game", "init": O("query")}),
    "input": (None, {"model": "str", "front_end": "str", "lib": L("str")}),
    "param": (Param, {"id": "str", "name": "str", "size": "int"}),
    "proba": (Proba, {"id": "str", "name": "str", "args": O(L(O("pair"))), "estimate": "int"}),
    "type": (Type, {"id": "str", "name": "str", "cat": "type_cat", "options": L("str"),
                    "options_bits": "int", "size": O("pair"), "pcoll": O("pair")}),
    "function": (Function, {"id": "str", "name": "str", "args": L("@type"),
                            "result": "@type", "cat": "fun_cat", "options": L("str"),
                            "options_bits": "int", "eq_theory": "eq_theory"}),
    "table": (Table, {"id": "str", "name": "str", "types": L("@type"), "local": O("int")}),
    "oracle": (Oracle, {"id": "str", "name": "str", "index_types": L("@type"),
                        "arg_types": L("@type"), "ret_types": O(L("@type")),
                        "channel": "channel"}),
    "repl_index": (ReplIndexDecl, {"id": "str", "name": "str", "sname": "str",
                                   "vname": "int", "type": "@type"}),
    "binder": (Binder, {"id": "str", "name": "str", "sname": "str", "vname": "int",
                        "type": "@type", "indices": L("@ri")}),
    "equivalence": (Equivalence, {"id": "int", "name": "eqname", "name_text": "str",
                                  "text": "str", "gen": O("int"),
                                  "lhs": L("eqmember_entry"), "rhs": L("eqmember_entry"),
                                  "proba": L("setf"), "proba_text": "str", "priority": "int",
                                  "auto": "bool", "opt": "str"}),
    "game": (Game, {"id": "int", "number": "int", "expanded": "bool",
                    "process": O("inputprocess"), "forgotten": O("str"),
                    "queries": L("cur_query"), "restrictions": L("restriction")}),
    "step": (Step, {"instruct": "instruct", "text": "str", "proba": L("setf"),
                    "proba_text": "str", "detailed": L("detailed"),
                    "detailed_text": L("str"), "state": "#state"}),
    "state": (State, {"id": "int", "game": "#game", "tag": O("str"), "prev": O("step")}),
    "trace": (Trace, {"schema": "str", "version": "str", "cryptoverif": "str",
                      "input": "input", "params": L("param"), "probas": L("proba"),
                      "types": L("type"), "functions": L("function"), "tables": L("table"),
                      "oracles": L("oracle"), "repl_indices": L("repl_index"),
                      "binders": L("binder"), "statements": L("collision"),
                      "collisions": L("collision"), "equiv_decls": L("equiv_decl"),
                      "equivalences": L("equivalence"), "games": L("game"),
                      "states": L("state"), "roots": L("#state"),
                      "proved_queries": L("proved_query"),
                      "unproved_queries": L("unproved_query")}),
}

# reference kind -> top-level list of the trace that declares it
REFS = {"@binder": "binders", "@ri": "repl_indices", "@fun": "functions", "@type": "types",
        "@table": "tables", "@oracle": "oracles", "@param": "params", "@proba": "probas",
        "#game": "games", "#state": "states", "#equiv": "equivalences"}

ENUMS = {
    ("restr_entry", "opt"): {"NoOpt", "Unchanged", "DontKnow"},
    ("eqmember_entry", "mode"): {"ExistEquiv", "AllEquiv"},
    ("Fun", "opt"): {"StdOpt", "UsefulChange"},
    ("equivalence", "opt"): {"Decisional", "Computational"},
    ("ReplaceTerm", "check"): {"Check", "Assume"},
    ("DRemoveAssign", "def_change"): {"DRemoveDef", "DKeepDefPoint", "DKeepDef"},
    ("DRemoveAssign", "usage_change"): {"DRemoveAll", "DRemoveNonArray"},
    ("let_transfo", "kind"): {"DEqTest", "DExpandTuple", "DExpandBijTuple", "DImpossibleTuple"},
    ("input", "front_end"): {"Oracles", "Channels"},
}


def _pyname(key: str) -> str:
    return key + "_" if keyword.iskeyword(key) else key


def _check_table() -> None:
    """The field specs of every typed constructor match its dataclass."""
    entries = [(k, cls, spec) for sort in SORTS.values() for k, (cls, spec) in sort.items()]
    entries += [(k, cls, spec) for k, (cls, spec) in RECORDS.items()]
    for k, cls, spec in entries:
        if cls is None or cls is FindInfo:
            continue
        names = {f.name for f in fields(cls) if f.name != "by_id"}
        if names != {_pyname(x) for x in spec}:
            raise AssertionError(f"schema table out of step with class {cls.__name__} ({k})")


_check_table()


def _jtype(v: Any) -> str:
    return type(v).__name__


class _Decoder:
    def __init__(self) -> None:
        self.refs: list[tuple[str, Any, str]] = []

    def fail(self, path: str, msg: str) -> None:
        raise TraceError(f"{path}: {msg}")

    def dec(self, spec: Any, v: Any, path: str) -> Any:
        if isinstance(spec, tuple):
            tag, inner = spec
            if tag == "opt":
                return None if v is None else self.dec(inner, v, path)
            if not isinstance(v, list):
                self.fail(path, f"expected a list, found {_jtype(v)}")
            return [self.dec(inner, x, f"{path}[{i}]") for i, x in enumerate(v)]
        if spec == "str":
            if not isinstance(v, str):
                self.fail(path, f"expected a string, found {_jtype(v)}")
            return v
        if spec == "int":
            if not isinstance(v, int) or isinstance(v, bool):
                self.fail(path, f"expected an integer, found {_jtype(v)}")
            return v
        if spec == "bool":
            if not isinstance(v, bool):
                self.fail(path, f"expected a boolean, found {_jtype(v)}")
            return v
        if spec == "num":
            if isinstance(v, str) and v in ("inf", "-inf", "nan"):
                return float(v)
            if not isinstance(v, (int, float)) or isinstance(v, bool):
                self.fail(path, f"expected a number, found {_jtype(v)}")
            return float(v)
        if spec == "pair":
            if (not isinstance(v, list) or len(v) != 2
                    or not all(isinstance(x, int) and not isinstance(x, bool) for x in v)):
                self.fail(path, "expected a pair of integers")
            return list(v)
        if spec in REFS:
            self.dec("int" if spec[0] == "#" else "str", v, path)
            self.refs.append((spec, v, path))
            return v
        if spec in SORTS:
            return self.dec_sort(spec, v, path)
        if spec in RECORDS:
            return self.dec_record(spec, v, path)
        raise AssertionError(f"unknown spec {spec!r}")

    def dec_fields(self, owner: str, spec: dict[str, Any], obj: dict, path: str,
                   skip: tuple[str, ...] = ()) -> dict[str, Any]:
        keys = set(obj) - set(skip)
        missing = set(spec) - keys
        extra = keys - set(spec)
        if missing:
            self.fail(path, f"{owner}: missing field(s) {sorted(missing)}")
        if extra:
            self.fail(path, f"{owner}: unexpected field(s) {sorted(extra)}")
        out = {}
        for key, s in spec.items():
            val = self.dec(s, obj[key], f"{path}.{key}")
            allowed = ENUMS.get((owner, key))
            if allowed is not None and val not in allowed:
                self.fail(f"{path}.{key}", f"unknown value {val!r} (expected one of {sorted(allowed)})")
            out[key] = val
        return out

    def dec_sort(self, sort: str, v: Any, path: str) -> Any:
        if not isinstance(v, dict):
            self.fail(path, f"expected a {sort} object, found {_jtype(v)}")
        k = v.get("k")
        table = SORTS[sort]
        if k not in table:
            self.fail(path, f"unknown {sort} constructor {k!r}")
        cls, spec = table[k]
        vals = self.dec_fields(k, spec, v, path, skip=("k",))
        if cls is None:
            return Node(sort, k, vals)
        if cls is FindInfo:
            return FindInfo(k, vals.get("f"))
        return cls(**{_pyname(key): val for key, val in vals.items()})

    def dec_record(self, name: str, v: Any, path: str) -> Any:
        if not isinstance(v, dict):
            self.fail(path, f"expected a {name} object, found {_jtype(v)}")
        cls, spec = RECORDS[name]
        vals = self.dec_fields(name, spec, v, path)
        if cls is None:
            return Record(name, vals)
        return cls(**{_pyname(key): val for key, val in vals.items()})


def loads(obj: Any) -> Trace:
    """Decode a parsed JSON value into a Trace."""
    if not isinstance(obj, dict):
        raise TraceError("the trace is not a JSON object")
    if obj.get("schema") != SCHEMA_NAME:
        raise TraceError(f"schema {obj.get('schema')!r}, expected {SCHEMA_NAME!r}")
    if obj.get("version") != SCHEMA_VERSION:
        raise TraceError(f"schema version {obj.get('version')!r}, expected {SCHEMA_VERSION!r}")
    d = _Decoder()
    trace: Trace = d.dec_record("trace", obj, "$")
    by_id: dict[str, dict[Any, Any]] = {}
    for kind, lst in (("binder", trace.binders), ("ri", trace.repl_indices),
                      ("fun", trace.functions), ("type", trace.types),
                      ("table", trace.tables), ("oracle", trace.oracles),
                      ("param", trace.params), ("proba", trace.probas),
                      ("game", trace.games), ("state", trace.states),
                      ("equiv", trace.equivalences)):
        table: dict[Any, Any] = {}
        for pos, item in enumerate(lst):
            if item.id in table:
                raise TraceError(f"duplicate {kind} id {item.id!r}")
            if kind in ("game", "state", "equiv") and item.id != pos:
                raise TraceError(f"{kind} {item.id} at position {pos}")
            table[item.id] = item
        by_id[kind] = table
    for spec, val, path in d.refs:
        if val not in by_id[spec[1:]]:
            raise TraceError(f"{path}: undeclared {spec[1:]} {val!r}")
    if not trace.roots:
        raise TraceError("$.roots: empty")
    trace.by_id = by_id
    return trace


def load(path: str) -> Trace:
    """Load and decode the trace file at `path`."""
    with open(path, encoding="utf-8") as f:
        return loads(json.load(f))


def _summary(trace: Trace) -> str:
    chain = trace.final_chain()
    kinds: dict[str, int] = {}
    for st in chain:
        if st.prev is not None:
            kinds[st.prev.instruct.k] = kinds.get(st.prev.instruct.k, 0) + 1
    lines = [
        f"{SCHEMA_NAME} {trace.version}, CryptoVerif {trace.cryptoverif}, model {trace.input['model']}",
        f"declarations: {len(trace.types)} types, {len(trace.functions)} functions, "
        f"{len(trace.tables)} tables, {len(trace.params)} params, {len(trace.probas)} probas, "
        f"{len(trace.binders)} binders",
        f"games {len(trace.games)}, states {len(trace.states)}, roots {len(trace.roots)}, "
        f"equivalences applied {len(trace.equivalences)}",
        f"main sequence: {len(chain)} states, instructions "
        + ", ".join(f"{k} {n}" for k, n in sorted(kinds.items())),
        f"queries: {len(trace.proved_queries)} proved, {len(trace.unproved_queries)} unproved",
    ]
    for pq in trace.proved_queries:
        lines.append(f"  bound: {pq['proba_text']}")
    return "\n".join(lines)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print("usage: python3 -I scripts/cv2lean/cvast.py TRACE.json", file=sys.stderr)
        sys.exit(2)
    try:
        print(_summary(load(sys.argv[1])))
    except TraceError as e:
        print(f"error: {e}", file=sys.stderr)
        sys.exit(1)
