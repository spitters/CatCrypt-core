"""Emitter of Lean modules of the game language from CryptoVerif proof traces.

Reads a trace of schema "catcrypt-cv-trace" through `cvast.py` (loaded by
path, beside this file) and writes three kinds of module into an output
directory, for a model named `M` with the Lean prefix `p` (`fdhCv` for FDH):

  Prims.lean    the primitives structure `PPrims` (a carrier, decidable
                equality, a default element and, for `fixed`/`bounded`
                types, a `Fintype` instance per CryptoVerif type; a typed
                function per function symbol; the equations of the model as
                Prop fields), type codes, function symbols and events, the
                signature `pSig P = (pPrim P).toCvSigTot` (`GameLang/PrimSigTot`; `toCvSig` of core `GameLang/SigOfPrims`
                with `--partial-sig`), which has compiled code through the
                distributions `cvPure` and `cvUniform` (`GameLang/CompDist`), the closed instance `pPrims0` and the
                map `pSigMap P` from its signature for `wfB_closed` (core
                `GameLang/SigMapClosed`), the exported interface `pIface`,
                the encodings `pEnc` and the parameter valuation `pRho`.
  Games.lean    one `def pG<n>` per game of the main sequence of the trace
                (CryptoVerif's game numbers), and a theorem `pG<n>_wfB` for
                each game not listed with `--wfb-open`, by the kernel
                (`wfB_closed`) or, with `--wfb-native`, by compiled evaluation
                (`wfB_native`, `GameLang/TyFix`). Above `--max-lines`
                lines the games are split into `Games_<a>_<b>.lean` by game
                ranges.
  Equivs.lean   the literal left and right sides of each equivalence of the
                trace, each a game over the interface of the equivalence.
  Steps.lean    the steps of the checker (core `GameLang/Seq.lean`) for each
                instruction of the main sequence, followed by `exactHop` of
                the next imported game, with one theorem per instruction that
                the checker accepts at the closed instance (`decide +kernel`),
                the step list of each run of consecutive accepted
                instructions, and the gap report: the instructions the
                emitter has no step for, and those listed with
                `--steps-open` (their steps are refused by the checker).
  Split.lean    when the trace applies an equivalence of split shape
                (CryptoVerif's `random_split_N` or a model's `split_N`): the
                split laws `PSplitLaws P` (a fresh tuple is the tuple of fresh
                components; the projection equations), the split `pSplit_f`
                (`Lib.SplitSyms`) of each tuple symbol `f`, the closed
                instance `pSplitLaws₀`, and the projections as typed rules
                (`PrimSig.proj_soundTyped`, `GameLang/ProjRule`).
  SplitSteps.lean  the steps of each accepted instruction of split shape at the
                typed rules (`splitDraw`, `removeAssignArg`, `dropImplied`,
                the projections simplified, `swap`s, `reorderReqs` to the
                orders of the required arrays of the next game,
                `exactHop`), each with a
                theorem evaluated by compiled code at the closed instance
                (`native_decide`).
  Coding.lean   with `--emit-coding`, the coding of the games (`pCoding`, `GameLang/Code.lean`): the table of the signature, the encodings and
                decodings of type codes, symbols, events, tables and oracle names; the
                Checks module then checks the steps at this coding.
  Checks.lean   with `--coding CONST:MODULE`, the check of the steps of each
                accepted instruction on the code of its game (`Seq.check`, `GameLang/Check.lean`) at that coding of the closed instance,
                evaluated by the kernel.

Conventions of the lowering:
  * Variables, replication indices and parameters are numbered over the whole
    trace, in the order of first occurrence (games in sequence, then the
    equivalences), so a binder has one `Var` in every game.
  * CryptoVerif lists array indices innermost first; the game language lists
    them outermost first (`defFact`), so every index list is reversed.
  * Every interval type `[1,N]` is the index type; the index variable `ri` of a
    find branch `u = ri <= N` is the read `u[ĩ]` of the branch variable at the
    current indices.
  * Sites are numbered over the whole trace: every `return` of an oracle with
    no oracle set after it returns to one site of that oracle, and the k-th
    `return` of an oracle with an oracle set after it has its own site, whose
    entry is that oracle set. A site of a game keeps its number in every game,
    so that the steps of the trace compare games with the same sites.
  * Term-level `if`, `let`, `find`, `new`, `event`, `event_abort`, `insert`,
    `get` are lowered into bodies by continuation passing; the continuation is
    copied into each branch. A term-level `let f(x₁, …, xₙ) = M` without `else`
    of a bijective `f` assigns `xᵢ <- i-proj-f(M)`, as CryptoVerif expands it.
  * An equivalence side drops the replication of its outermost group, whose
    restrictions become the draws `init`; a restriction of an inner group is
    drawn in each oracle of the group at its first call
    (`find suchthat defined(x[ĩ]) then k else x <-R T; k`).
A construct outside these rules is a gap: the game or side is not emitted and
the gap is printed with its location.

Usage:
  python3 -I scripts/cv2lean/emit.py TRACE --model FDH --prefix fdhCv \
      --namespace CatCrypt.Crypto.CryptoVerifLogic.Import.FDH \
      --module-root CatCrypt.Crypto.CryptoVerifLogic.Import.FDH \
      --out CatCrypt/Crypto/CryptoVerifLogic/Import/FDH [--wfb-open 2,14] \
      [--steps-open steps-open.tsv] [--probe-steps]

`--steps-open FILE` names a TSV file of the instructions whose steps the checker
refuses: the number of the game the instruction starts from and the diagnosis,
which the gap report quotes; `--probe-steps` writes a theorem for every planned
instruction, with the profiler on, to find them.

Data processing only; loads no Lean.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import os
import re
import sys
from typing import Any, Callable, Optional

_HERE = os.path.dirname(os.path.abspath(__file__))


def _load_cvast():
    spec = importlib.util.spec_from_file_location("cvast", os.path.join(_HERE, "cvast.py"))
    mod = importlib.util.module_from_spec(spec)
    sys.modules["cvast"] = mod
    spec.loader.exec_module(mod)
    return mod


cv = _load_cvast()

WIDTH = 100

KEYWORDS = {
    "fun", "let", "in", "if", "then", "else", "do", "by", "at", "have", "show", "from",
    "match", "with", "end", "where", "structure", "inductive", "def", "theorem", "lemma",
    "true", "false", "open", "namespace", "section", "variable", "instance", "class",
    "deriving", "import", "return", "for", "unless", "mut", "calc", "nomatch", "notation",
    "macro", "syntax", "local", "private", "protected", "public", "noncomputable",
    "partial", "unsafe", "universe", "example", "abbrev", "attribute", "Type", "Prop",
    "Sort", "fun", "λ", "forall", "exists", "this", "using", "suffices", "obtain",
    "module", "meta", "omit", "include", "mutual", "opaque", "axiom", "extends",
}


class Gap(Exception):
    """A construct the emitter does not lower."""


def ident(s: str) -> str:
    if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", s) and s not in KEYWORDS:
        return s
    t = re.sub(r"[^A-Za-z0-9_']", "_", s)
    if not re.match(r"[A-Za-z_]", t):
        t = "x" + t
    if t in KEYWORDS:
        t = t + "_"
    return t


def sub_digits(n: int) -> str:
    return str(n).translate(str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉"))


# ---------------------------------------------------------------------------
# Lean terms and their printing


class A:
    """An application `head arg₁ … argₙ`."""

    def __init__(self, head: str, *args: Any) -> None:
        self.head = head
        self.args = list(args)


class Lst:
    """A list literal."""

    def __init__(self, items: list) -> None:
        self.items = items


class Tup:
    """A tuple `(a, b)`."""

    def __init__(self, items: list) -> None:
        self.items = items


def needs_paren(n: Any) -> bool:
    if isinstance(n, A):
        return bool(n.args)
    if isinstance(n, str):
        return " " in n and not (n.startswith("(") or n.startswith("["))
    return False


def flat(n: Any) -> str:
    if isinstance(n, str):
        return n
    if isinstance(n, Lst):
        return "[" + ", ".join(flat(x) for x in n.items) + "]"
    if isinstance(n, Tup):
        return "(" + ", ".join(flat(x) for x in n.items) + ")"
    parts = [n.head]
    for a in n.args:
        s = flat(a)
        parts.append("(" + s + ")" if needs_paren(a) else s)
    return " ".join(parts)


def render(n: Any, col: int, ind: int, tail: int = 0) -> list[str]:
    """Lines of `n` starting at column `col`, followed on its last line by
    `tail` characters; continuation lines carry their indentation and are
    indented by at least `ind`."""
    s = flat(n)
    if col + len(s) + tail <= WIDTH or isinstance(n, str):
        return [s]
    if isinstance(n, (Lst, Tup)) and not n.items:
        return [s]
    if isinstance(n, (Lst, Tup)):
        op, cl = ("[", "]") if isinstance(n, Lst) else ("(", ")")
        lines: list[str] = []
        last = len(n.items) - 1
        for i, it in enumerate(n.items):
            c = col + 1 if i == 0 else ind + 1
            sub = render(it, c, ind + 1, tail + 1 if i == last else 1)
            first = (op if i == 0 else " " * (ind + 1)) + sub[0]
            sub = [first] + sub[1:]
            if i < last:
                sub[-1] += ","
            lines += sub
        lines[-1] += cl
        return lines
    lines = [n.head]
    # Pack leading arguments that are atoms onto the first line.
    rest = list(n.args)
    cur = col + len(n.head)
    while len(rest) > 1 and not isinstance(rest[0], (A, Lst, Tup)) and \
            cur + 1 + len(flat(rest[0])) <= WIDTH and not needs_paren(rest[0]):
        lines[0] += " " + flat(rest[0])
        cur += 1 + len(flat(rest[0]))
        rest.pop(0)
    for j, a in enumerate(rest):
        c = ind + 2
        t = tail if j == len(rest) - 1 else 0
        if needs_paren(a):
            sub = render(a, c + 1, c + 1, t + 1)
            sub[0] = "(" + sub[0]
            sub[-1] += ")"
        else:
            sub = render(a, c, c, t)
        lines.append(" " * c + sub[0])
        lines += sub[1:]
    return lines


def block(n: Any, ind: int) -> str:
    lines = render(n, ind, ind)
    return "\n".join([" " * ind + lines[0]] + lines[1:])


def fit(line: str) -> str:
    """A declaration line of at most `WIDTH` characters: a longer one is broken
    after its top-level ` :` (the type on the next line, indented by 4) and, if
    still too long, before its top-level `where`."""
    if len(line) <= WIDTH:
        return line
    depth = 0
    for i, ch in enumerate(line):
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif depth == 0 and line.startswith(" : ", i):
            head, rest = line[:i] + " :", "    " + line[i + 3:]
            if len(rest) > WIDTH and rest.endswith(" where"):
                rest = rest[:-6] + "\n    where"
            return head + "\n" + rest
    return line


# ---------------------------------------------------------------------------
# Families of games that differ in the body of one oracle


def abstract_body(n: Any, orc: str, hole: str, found: list) -> Any:
    """`n` with the body of each declaration of the oracle `orc` replaced by `hole`; the replaced
    bodies are appended to `found`."""
    if isinstance(n, A):
        if n.head == ".decl" and n.args and isinstance(n.args[0], str) \
                and n.args[0].endswith("." + orc):
            found.append(n.args[-1])
            return A(n.head, *n.args[:-1], hole)
        return A(n.head, *[abstract_body(x, orc, hole, found) for x in n.args])
    if isinstance(n, Lst):
        return Lst([abstract_body(x, orc, hole, found) for x in n.items])
    if isinstance(n, Tup):
        return Tup([abstract_body(x, orc, hole, found) for x in n.items])
    return n


def read_families(path: str) -> list[tuple[list[int], str]]:
    """The rows `games<TAB>oracle` of a TSV file: the numbers of the games, comma separated, that
    differ only in the body of the oracle."""
    fams: list[tuple[list[int], str]] = []
    if path and os.path.exists(path):
        with open(path) as fh:
            for line in fh:
                if line.startswith("#") or not line.strip():
                    continue
                nums, _, orc = line.rstrip("\n").partition("\t")
                fams.append(([int(x) for x in nums.split(",")], orc.strip()))
    return fams


def apply_families(games: list, fams: list[tuple[list[int], str]], em: Any) -> None:
    """Marks each game of a family (`info["family"]`): the games of a family are applications of
    the parametric game of the first, which abstracts the body of the oracle. A family whose games
    differ elsewhere is a gap and its games are emitted as they are."""
    by_num = {num: info for num, info in games}
    for nums, orc in fams:
        if any(n not in by_num for n in nums):
            em.gaps.append(f"family {nums}: a game is not emitted")
            continue
        shapes = []
        for n in nums:
            info = by_num[n]
            found: list = []
            o2 = abstract_body(info["oracles"], orc, "b", found)
            s2 = abstract_body(info["sites"], orc, "b", found)
            shapes.append((flat(o2), flat(s2), found, o2, s2))
        base = shapes[0]
        if any(sh[:2] != base[:2] or len(sh[2]) != 1 for sh in shapes):
            em.gaps.append(f"family {nums}: the games differ outside the body of {orc}")
            continue
        for n, sh in zip(nums, shapes):
            by_num[n]["family"] = dict(base=nums[0], games=nums, orc=orc, body=sh[2][0],
                                       shape=(base[3], base[4]))


# ---------------------------------------------------------------------------
# The emitter


BUILTIN_CONST = {"true": "ctrue", "false": "cfalse"}


class Emitter:
    def __init__(self, trace: Any, model: str, prefix: str) -> None:
        self.t = trace
        self.model = model
        self.p = prefix
        self.P = prefix[0].upper() + prefix[1:]
        self.vars: dict[str, int] = {}
        self.ris: dict[str, int] = {}
        self.params: dict[str, int] = {}
        self.tys: dict[str, str] = {}          # type code -> carrier kind ("bool"/"idx"/type id)
        self.ty_order: list[str] = []
        self.fns: dict[Any, dict] = {}         # key -> info
        self.fn_order: list[Any] = []
        self.fn_names: set[str] = set()
        self.evs: dict[str, str] = {}
        self.tbls: dict[str, str] = {}
        self.gaps: list[str] = []
        self.site_nums: dict[tuple, int] = {}
        # The roles of CryptoVerif's random oracle `rom(hash)` (ROM_hash_large), when the trace
        # uses it: the key type read as the functions from messages to hash values, a type of
        # tables (partial functions from messages to hash values) and the table symbols.
        self.rom: Optional[dict] = None

    # --- numbering -------------------------------------------------------

    def var(self, b: str) -> int:
        if b not in self.vars:
            self.vars[b] = len(self.vars)
        return self.vars[b]

    def site(self, key: tuple) -> int:
        """The site of a return of a game: `("end", o)` for the returns of the oracle
        `o` with no oracle set after them, `("cont", o, k)` for its k-th return with an
        oracle set after it. Numbered from 1 over the whole trace."""
        if key not in self.site_nums:
            self.site_nums[key] = len(self.site_nums) + 1
        return self.site_nums[key]

    def ri(self, r: str) -> int:
        if r not in self.ris:
            self.ris[r] = len(self.ris)
        return self.ris[r]

    def param_of_type(self, ty: str) -> int:
        tp = self.t.type(ty)
        if tp.cat.k != "Interv":
            raise Gap(f"index of non-interval type {ty}")
        m = re.fullmatch(r"\[1,(.*)\]", tp.name)
        if not m:
            raise Gap(f"interval type {tp.name}")
        name = m.group(1)
        if name not in self.params:
            self.params[name] = len(self.params)
        return self.params[name]

    def param_name(self, pid: int) -> str:
        for k, v in self.params.items():
            if v == pid:
                return ident(k)
        raise KeyError(pid)

    # --- types -----------------------------------------------------------

    def ty(self, ty: str) -> str:
        tp = self.t.type(ty)
        if tp.cat.k == "Interv":
            code = "idx"
        elif tp.name == "bool":
            code = "bool"
        elif tp.name == "any":
            raise Gap("a term of the polymorphic type any (if_fun)")
        else:
            code = ident(tp.name)
            if code in ("idx", "bool"):
                code = code + "_"
        if code not in self.tys:
            self.tys[code] = ty if code not in ("idx", "bool") else code
            self.ty_order.append(code)
        return code

    def tyc(self, ty: str) -> str:
        return f"{self.P}Ty.{self.ty(ty)}"

    # --- function symbols --------------------------------------------------

    def fn_key(self, fid: str, argtys: list[str], resty: str) -> Any:
        f = self.t.function(fid)
        k = f.cat.k
        if k == "Event":
            raise Gap(f"event symbol {f.name} in a term")
        if k == "If":
            return ("if", self.ty(resty))
        if k in ("Equal", "Diff"):
            return ("eq" if k == "Equal" else "neq", self.ty(f.args[0]))
        if k == "And":
            return ("and",)
        if k == "Or":
            return ("or",)
        if k == "Tuple":
            return ("tuple", tuple(self.ty(a) for a in argtys), self.ty(resty))
        if f.name in BUILTIN_CONST and not f.args:
            return ("const", f.name)
        if f.name == "not" and f.args == ["bool"]:
            return ("not",)
        if k in ("Std", "Alias", "Proj"):
            return ("std", fid)
        raise Gap(f"function category {k} ({f.name})")

    def fresh_fn_name(self, base: str) -> str:
        n = base
        i = 1
        while n in self.fn_names:
            n = f"{base}_{i}"
            i += 1
        self.fn_names.add(n)
        return n

    def fn(self, fid: str, argtys: list[str], resty: str) -> str:
        key = self.fn_key(fid, argtys, resty)
        if key not in self.fns:
            k = key[0]
            if k == "eq":
                info = dict(name=self.fresh_fn_name("eq_" + key[1]), dom=[key[1], key[1]],
                            cod=self.ty("bool"), doc=f"Equality on `{key[1]}`.")
            elif k == "neq":
                info = dict(name=self.fresh_fn_name("neq_" + key[1]), dom=[key[1], key[1]],
                            cod=self.ty("bool"), doc=f"Disequality on `{key[1]}`.")
            elif k == "if":
                info = dict(name=self.fresh_fn_name("if_" + key[1]),
                            dom=[self.ty("bool"), key[1], key[1]], cod=key[1],
                            doc=f"CryptoVerif's `if_fun` at `{key[1]}`.")
            elif k == "and":
                info = dict(name=self.fresh_fn_name("band"), dom=["bool", "bool"],
                            cod=self.ty("bool"), doc="Conjunction.")
            elif k == "or":
                info = dict(name=self.fresh_fn_name("bor"), dom=["bool", "bool"],
                            cod=self.ty("bool"), doc="Disjunction.")
            elif k == "not":
                info = dict(name=self.fresh_fn_name("bnot"), dom=["bool"], cod=self.ty("bool"),
                            doc="Negation.")
            elif k == "const":
                info = dict(name=self.fresh_fn_name(BUILTIN_CONST[key[1]]), dom=[],
                            cod=self.ty("bool"), doc=f"The Boolean `{key[1]}`.")
            elif k == "tuple":
                nm = "tuple_" + ("_".join(key[1]) if key[1] else "unit")
                what = (", ".join(f"`{c}`" for c in key[1]) if key[1] else "no arguments")
                fresh = self.fresh_fn_name(nm)
                # Two tuples of the same arguments and different results are two symbols.
                info = dict(name=fresh, dom=list(key[1]), cod=key[2],
                            doc=f"CryptoVerif's tuple of {what}.", field=fresh)
            else:
                f = self.t.function(key[1])
                dom = [self.ty(a) for a in f.args]
                cod = self.ty(f.result)
                base = f.cat["f"] if f.cat.k == "Alias" else key[1]
                info = dict(name=self.fresh_fn_name(ident(f.name)), dom=dom, cod=cod,
                            doc=f"CryptoVerif's `{f.name}`"
                            + (f", an alias of `{self.t.function(base).name}`." if base != key[1]
                               else "."),
                            field=ident(self.t.function(base).name), base=base)
                if base != key[1] and ("std", base) not in self.fns:
                    # Register the base so that its field exists.
                    self.fn(base, f.args, f.result)
            info["key"] = key
            self.fns[key] = info
            self.fn_order.append(key)
        return f"{self.P}Fn.{self.fns[key]['name']}"

    # --- the random oracle ----------------------------------------------------

    def rom_roles(self) -> None:
        """Read the roles of `rom(h)` (macro ROM_hash_large) when the trace uses it: the key
        type of `h(k, x)` becomes the functions from the message type to the hash type, drawn
        uniformly, with `h(k, x) = k x`; a type of tables and the symbols `mem`, `lookup`,
        `cons` and the empty table are added, with the equalities of messages and of hash values
        and the constant `false`, which `RomSyms` asks for."""
        for e in self.t.equivalences:
            m = re.fullmatch(r"rom\((.*)\)", e.name_text)
            if not m:
                continue
            hname = m.group(1)
            fids = [i for i, f in self.t.by_id["fun"].items() if f.name == hname]
            if len(fids) != 1:
                raise Gap(f"rom of an unknown function {hname}")
            f = self.t.function(fids[0])
            if len(f.args) != 2 or not self.t.type(f.args[0]).options or \
                    "fixed" not in self.t.type(f.args[0]).options:
                raise Gap(f"rom of {hname}: not a keyed function of a fixed key type")
            if any(i != fids[0] and f.args[0] in g.args
                   for i, g in self.t.by_id["fun"].items()):
                # The key type is shared with other functions (several random oracles under one
                # key, Noise NK): its carrier stays a type of the primitives, and `hname` an
                # ordinary symbol.
                continue
            key, msg = self.ty(f.args[0]), self.ty(f.args[1])
            res = self.ty(f.result)
            hsym = self.fn(fids[0], f.args, f.result).split(".")[-1]
            for ty in (f.args[1], f.result):
                if ("eq", self.ty(ty)) not in self.fns:
                    eqs = [i for i, g in self.t.by_id["fun"].items()
                           if g.cat.k == "Equal" and g.args == [ty, ty]]
                    if not eqs:
                        raise Gap(f"rom of {hname}: no equality on {ty}")
                    self.fn(eqs[0], [ty, ty], "bool")
            if ("const", "false") not in self.fns:
                fl = [i for i, g in self.t.by_id["fun"].items() if g.name == "false"]
                self.fn(fl[0], [], "bool")
            tab = "tab_" + ident(hname)
            self.tys[tab] = "rom-tab"
            self.ty_order.append(tab)
            names = {}
            for op, dom, cod, doc in [
                    ("mem", [tab, msg], "bool",
                     f"Whether a message is recorded in a table of `{hname}`."),
                    ("lookup", [tab, msg], res,
                     f"The hash value recorded in a table of `{hname}` for a message."),
                    ("cons", [msg, res, tab], tab,
                     f"A table of `{hname}` with a message recorded at a hash value."),
                    ("empty", [], tab, f"The empty table of `{hname}`.")]:
                k = ("rom", op, hname)
                info = dict(name=self.fresh_fn_name(ident(hname) + "_" + op), dom=dom, cod=cod,
                            doc=doc, key=k)
                self.fns[k] = info
                self.fn_order.append(k)
                names[op] = info["name"]
            self.rom = dict(fid=fids[0], name=hname, key=key, msg=msg, res=res, tab=tab,
                            hash=hsym, **names)
            return

    def ev(self, fid: str) -> str:
        f = self.t.function(fid)
        if f.cat.k != "Event":
            raise Gap(f"event of non-event symbol {f.name}")
        if fid not in self.evs:
            self.evs[fid] = ident(f.name)
        return f"{self.P}Ev.{self.evs[fid]}"

    def tbl(self, tid: str) -> str:
        if tid not in self.tbls:
            self.tbls[tid] = ident(self.t.by_id["table"][tid].name)
            for ty in self.t.by_id["table"][tid].types:
                self.ty(ty)
        return f"{self.P}Tbl.{self.tbls[tid]}"


class Lowering:
    """The lowering of one game or one equivalence side."""

    def __init__(self, em: Emitter, drop: Optional[str] = None,
                 allowed: Optional[Callable[[str, list], bool]] = None) -> None:
        self.em = em
        self.drop = drop          # the dropped outermost replication index
        self.sites: list[list] = []
        self.next_site = 1
        self.orcs: dict[str, dict] = {}
        self.allowed = allowed
        self.orc_ty = f"{em.P}Orc"
        self.orc: Optional[str] = None   # the oracle whose body is lowered
        self.conts = 0                   # returns with an oracle set after them, in it

    # --- terms -------------------------------------------------------------

    def cur_idx(self, cur: list) -> Lst:
        return Lst([A(".idx", str(r)) for r, _ in cur])

    def idxs(self, ix: list, cur: list, sub: dict) -> Lst:
        ix = list(reversed(ix))
        if self.drop is not None:
            if not ix or not (isinstance(ix[0], cv.ReplIndex) and ix[0].ri == self.drop):
                raise Gap("an array read without the index of the outermost replication")
            ix = ix[1:]
        return Lst([self.exp(i, cur, sub) for i in ix])

    def exp(self, t: Any, cur: list, sub: dict) -> Any:
        em = self.em
        if isinstance(t, cv.Var):
            if self.allowed is not None and not self.allowed(t.b, cur):
                raise Gap(f"a read of the restriction {t.b} of an enclosing group")
            return A(".var", str(em.var(t.b)), self.idxs(t.idx, cur, sub))
        if isinstance(t, cv.ReplIndex):
            if t.ri in sub:
                return sub[t.ri]
            if t.ri == self.drop:
                raise Gap("the index of the outermost replication as a value")
            return A(".idx", str(em.ri(t.ri)))
        if isinstance(t, cv.FunApp):
            return A(".app", em.fn(t.f, [a.ty for a in t.args], t.ty),
                     Lst([self.exp(a, cur, sub) for a in t.args]))
        raise Gap(f"term-level {type(t).__name__} where a simple term is required")

    def pure(self, t: Any) -> bool:
        if isinstance(t, cv.Var):
            return all(self.pure(i) for i in t.idx)
        if isinstance(t, cv.ReplIndex):
            return True
        if isinstance(t, cv.FunApp):
            return all(self.pure(a) for a in t.args)
        return False

    def terms(self, ts: list, cur: list, sub: dict, k: Callable[[list], Any]) -> Any:
        if not ts:
            return k([])
        return self.term(ts[0], cur, sub,
                         lambda e: self.terms(ts[1:], cur, sub, lambda es: k([e] + es)))

    def term(self, t: Any, cur: list, sub: dict, k: Callable[[Any], Any]) -> Any:
        em = self.em
        if self.pure(t):
            return k(self.exp(t, cur, sub))
        if isinstance(t, cv.FunApp):
            return self.terms(t.args, cur, sub, lambda es: k(
                A(".app", em.fn(t.f, [a.ty for a in t.args], t.ty), Lst(es))))
        if isinstance(t, cv.TestE):
            return self.term(t.cond, cur, sub, lambda c: A(
                ".ite", c, self.term(t.then, cur, sub, k), self.term(t.else_, cur, sub, k)))
        if isinstance(t, cv.LetE):
            if isinstance(t.pat, cv.PatVar):
                return self.term(t.val, cur, sub, lambda v: A(
                    ".assign", str(em.var(t.pat.b)), v, self.term(t.then, cur, sub, k)))
            if t.else_ is None:
                return self.let_bijective(t, cur, sub, k)
            return self.term(t.val, cur, sub, lambda v: A(
                ".letPat", self.pat(t.pat, cur, sub), v, self.term(t.then, cur, sub, k),
                self.term(t.else_, cur, sub, k)))
        if isinstance(t, cv.FindE):
            return A(".find", self.branches(t.branches, cur, sub,
                                            lambda th: self.term(th, cur, sub, k)),
                     self.term(t.else_, cur, sub, k))
        if isinstance(t, cv.ResE):
            return A(".sample", str(em.var(t.b)), em.tyc(em.t.binder(t.b).type),
                     self.term(t.body, cur, sub, k))
        if isinstance(t, cv.EventAbortE):
            return A(".abort", em.ev(t.event))
        if isinstance(t, cv.EventE):
            ev = t.event
            if not isinstance(ev, cv.FunApp):
                raise Gap("an event that is not an application")
            return self.terms(ev.args, cur, sub, lambda es: A(
                ".event", em.ev(ev.f), Lst(es), self.term(t.body, cur, sub, k)))
        if isinstance(t, cv.InsertE):
            return self.terms(t.args, cur, sub, lambda es: A(
                ".insert", em.tbl(t.table), Lst(es), self.term(t.body, cur, sub, k)))
        if isinstance(t, cv.GetE):
            return self.get(t, cur, sub, lambda b: self.term(b, cur, sub, k))
        raise Gap(f"term constructor {type(t).__name__}")

    def let_bijective(self, t: Any, cur: list, sub: dict, k: Callable[[Any], Any]) -> Any:
        """`let f(x₁, …, xₙ) = M in N` without `else`, for a bijective `f` (CryptoVerif's
        `[data, bijective]`, whose pattern always matches): `xᵢ <- i-proj-f(M)` for each `i`,
        then `N`, as CryptoVerif's own expansion writes it."""
        em = self.em
        pt = t.pat
        f = em.t.function(pt.f) if isinstance(pt, cv.PatTuple) else None
        if (f is None or "bijective" not in f.options
                or not all(isinstance(q, cv.PatVar) for q in pt.pats)):
            raise Gap("a let pattern without else")
        projs = []
        for i in range(len(pt.pats)):
            pr = next((g for g in em.t.functions
                       if g.name == f"{i + 1}-proj-{f.name}" and g.cat.k == "Proj"), None)
            if pr is None:
                raise Gap(f"a let pattern without else: no projection {i + 1} of {f.name}")
            projs.append(pr)

        def bind(v: Any) -> Any:
            body = self.term(t.then, cur, sub, k)
            for q, pr in reversed(list(zip(pt.pats, projs))):
                body = A(".assign", str(em.var(q.b)),
                         A(".app", em.fn(pr.id, [t.val.ty], pr.result), Lst([v])), body)
            return body

        return self.term(t.val, cur, sub, bind)

    def pat(self, p: Any, cur: list, sub: dict) -> Any:
        em = self.em
        if isinstance(p, cv.PatVar):
            return A(".var", str(em.var(p.b)), em.tyc(em.t.binder(p.b).type))
        if isinstance(p, cv.PatTuple):
            f = em.t.function(p.f)
            argtys = f.args
            if f.cat.k == "Tuple":
                argtys = [self.pat_ty(q) for q in p.pats]
            return A(".app", em.fn(p.f, argtys, f.result),
                     Lst([self.pat(q, cur, sub) for q in p.pats]))
        if isinstance(p, cv.PatEqual):
            if not self.pure(p.t):
                raise Gap("a pattern =M with term-level control flow")
            return A(".eq", self.exp(p.t, cur, sub))
        raise Gap(f"pattern {type(p).__name__}")

    def pat_ty(self, p: Any) -> str:
        if isinstance(p, cv.PatVar):
            return self.em.t.binder(p.b).type
        if isinstance(p, cv.PatTuple):
            return self.em.t.function(p.f).result
        return p.t.ty

    def branches(self, bs: list, cur: list, sub: dict, then: Callable[[Any], Any]) -> Any:
        em = self.em
        out: Any = ".nil"
        for br in reversed(bs):
            sub2 = dict(sub)
            us = []
            for bv in br.vars:
                u = em.var(bv.b)
                us.append(Tup([str(u), str(em.param_of_type(em.t.binder(bv.b).type))]))
                sub2[bv.ri] = A(".var", str(u), self.cur_idx(cur))
            defd = Lst(self.defined_facts(br.defined, cur, sub2))
            if not self.pure(br.cond):
                raise Gap("a find condition with term-level control flow")
            c = self.exp(br.cond, cur, sub2)
            out = A(".cons", Lst(us), defd, c, then(br.then), out)
        return out

    def defined_facts(self, ds: list, cur: list, sub: dict) -> list:
        """The facts of a `defined` condition. `defined(x[M̃])` also asserts that the array reads
        inside `M̃` are defined (CryptoVerif's semantics), so each of them comes before the
        access that reads it, innermost first, and a repeated fact is written once."""
        em = self.em
        acc: list = []

        def reads(t: Any) -> None:
            if isinstance(t, cv.Var):
                for i in t.idx:
                    reads(i)
                acc.append(t)
            elif isinstance(t, cv.FunApp):
                for a in t.args:
                    reads(a)

        for d in ds:
            for i in d.idx:
                reads(i)
            acc.append(d)
        out, seen = [], set()
        for d in acc:
            f = Tup([str(em.var(d.b)), self.idxs(d.idx, cur, sub)])
            if flat(f) not in seen:
                seen.add(flat(f))
                out.append(f)
        return out

    def get(self, g: Any, cur: list, sub: dict, then: Callable[[Any], Any]) -> Any:
        em = self.em
        ps = Lst([self.pat(q, cur, sub) for q in g.pats])
        if g.cond is None:
            c = A(".app", em.fn("true", [], "bool"), Lst([]))
        else:
            if not self.pure(g.cond):
                raise Gap("a get condition with term-level control flow")
            c = self.exp(g.cond, cur, sub)
        return A(".get", em.tbl(g.table), ps, c, then(g.then), then(g.else_))

    # --- processes ---------------------------------------------------------

    def body(self, p: Any, cur: list) -> Any:
        em = self.em
        sub: dict = {}
        if isinstance(p, cv.Yield):
            return ".yield"
        if isinstance(p, cv.EventAbort):
            return A(".abort", em.ev(p.event))
        if isinstance(p, cv.Restr):
            return A(".sample", str(em.var(p.b)), em.tyc(em.t.binder(p.b).type),
                     self.body(p.body, cur))
        if isinstance(p, cv.Test):
            th, el = self.body(p.then, cur), self.body(p.else_, cur)
            return self.term(p.cond, cur, sub, lambda c: A(".ite", c, th, el))
        if isinstance(p, cv.Find):
            return A(".find", self.branches(p.branches, cur, sub, lambda b: self.body(b, cur)),
                     self.body(p.else_, cur))
        if isinstance(p, cv.Return):
            if isinstance(p.cont, cv.Nil):
                site = em.site(("end", self.orc))
            else:
                site = em.site(("cont", self.orc, self.conts))
                self.conts += 1
                entry = [site, None]
                self.sites.append(entry)
                saved = (self.orc, self.conts)
                entry[1] = self.oset(p.cont, cur)
                self.orc, self.conts = saved
            return self.terms(p.args, cur, sub, lambda es: A(".ret", Lst(es), str(site)))
        if isinstance(p, cv.Let):
            if isinstance(p.pat, cv.PatVar):
                th = self.body(p.then, cur)
                return self.term(p.val, cur, sub,
                                 lambda v: A(".assign", str(em.var(p.pat.b)), v, th))
            th, el = self.body(p.then, cur), self.body(p.else_, cur)
            pt = self.pat(p.pat, cur, sub)
            return self.term(p.val, cur, sub, lambda v: A(".letPat", pt, v, th, el))
        if isinstance(p, cv.EventP):
            ev = p.event
            if not isinstance(ev, cv.FunApp):
                raise Gap("an event that is not an application")
            k = self.body(p.body, cur)
            return self.terms(ev.args, cur, sub, lambda es: A(".event", em.ev(ev.f), Lst(es), k))
        if isinstance(p, cv.Insert):
            k = self.body(p.body, cur)
            return self.terms(p.args, cur, sub,
                              lambda es: A(".insert", em.tbl(p.table), Lst(es), k))
        if isinstance(p, cv.Get):
            return self.get(p, cur, sub, lambda b: self.body(b, cur))
        raise Gap(f"process constructor {type(p).__name__}")

    def record_orc(self, name: str, cur: list, args: list[str], res: list[str]) -> None:
        info = dict(params=[n for _, n in cur], args=args, res=res)
        old = self.orcs.get(name)
        if old is not None and old != info:
            raise Gap(f"oracle {name} declared twice with different shapes")
        self.orcs[name] = info

    def oset(self, q: Any, cur: list) -> Any:
        em = self.em
        if isinstance(q, cv.Nil):
            return ".nil"
        if isinstance(q, cv.Par):
            return A(".par", self.oset(q.left, cur), self.oset(q.right, cur))
        if isinstance(q, cv.Repl):
            r = em.ri(q.ri)
            n = em.param_of_type(em.t.by_id["ri"][q.ri].type)
            return A(".repl", str(r), str(n), self.oset(q.body, cur + [(r, n)]))
        if isinstance(q, cv.OracleDecl):
            args = []
            for pt in q.pats:
                if not isinstance(pt, cv.PatVar):
                    raise Gap(f"oracle {q.oracle} with a pattern argument")
                args.append(pt.b)
            orc = em.t.by_id["oracle"][q.oracle]
            res = [em.ty(r) for r in (orc.ret_types or [])]
            argtys = [em.ty(em.t.binder(b).type) for b in args]
            self.record_orc(orc.name, cur, argtys, res)
            xs = Lst([Tup([str(em.var(b)), em.tyc(em.t.binder(b).type)]) for b in args])
            self.orc, self.conts = orc.name, 0
            return A(".decl", f"{self.orc_ty}.{ident(orc.name)}", xs, self.body(q.body, cur))
        raise Gap(f"input process {type(q).__name__}")

    def sites_node(self) -> Lst:
        return Lst([Tup([str(s), o]) for s, o in self.sites])

    # --- equivalence sides ---------------------------------------------------

    def side(self, members: list) -> tuple[list, Any]:
        """The draws and the oracle set of an equivalence side."""
        em = self.em
        if len(members) != 1 or not isinstance(members[0].group, cv.ReplRestr):
            raise Gap("an equivalence side that is not one group")
        top = members[0].group
        self.drop = top.repl
        init = [r.b for r in top.restr]
        inner: set[str] = set()

        def collect(g: Any) -> None:
            if isinstance(g, cv.ReplRestr):
                for r in g.restr:
                    inner.add(r.b)
                for h in g.groups:
                    collect(h)

        for h in top.groups:
            collect(h)
        initn = [Tup([str(em.var(b)), em.tyc(em.t.binder(b).type)]) for b in init]

        def group(gs: list, cur: list, here: list[str]) -> Any:
            nodes = [fungroup(g, cur, here) for g in gs]
            if not nodes:
                return ".nil"
            out = nodes[-1]
            for nd in reversed(nodes[:-1]):
                out = A(".par", nd, out)
            return out

        def fungroup(g: Any, cur: list, here: list[str]) -> Any:
            if isinstance(g, cv.ReplRestr):
                if g.repl is None:
                    raise Gap("an inner group without replication")
                r = em.ri(g.repl)
                n = em.param_of_type(em.t.by_id["ri"][g.repl].type)
                return A(".repl", str(r), str(n),
                         group(g.groups, cur + [(r, n)], [x.b for x in g.restr]))
            if isinstance(g, cv.Fun):
                self.allowed = lambda b, _c: b not in inner or b in here
                res = [em.ty(g.term.ty)]
                argtys = [em.ty(em.t.binder(b).type) for b in g.inputs]
                orc = em.t.by_id["oracle"][g.oracle]
                self.record_orc(orc.name, cur, argtys, res)
                site = self.next_site
                self.next_site += 1
                b = self.term(g.term, cur, {}, lambda e: A(".ret", Lst([e]), str(site)))
                for x in reversed(here):
                    b = A(".find", A(".cons", Lst([]), Lst([Tup([str(em.var(x)),
                                                                 self.cur_idx(cur)])]),
                                     A(".app", em.fn("true", [], "bool"), Lst([])), b, ".nil"),
                          A(".sample", str(em.var(x)), em.tyc(em.t.binder(x).type), b))
                self.allowed = None
                xs = Lst([Tup([str(em.var(x)), em.tyc(em.t.binder(x).type)]) for x in g.inputs])
                return A(".decl", f"{self.orc_ty}.{ident(orc.name)}", xs, b)
            raise Gap(f"fungroup {type(g).__name__}")

        return initn, group(top.groups, [], [])


# ---------------------------------------------------------------------------
# The steps of the checker for the instructions of the trace

# The rewriting depth at which the rule of a `replace` step is checked by equal normal forms.
REPLACE_FUEL = 4


def split_shape(t: Any, eq: Any) -> Optional[dict]:
    """The split shape of an equivalence, read off its sides: one restriction `r` of a type of
    tuples on the left and its components on the right, either returned through the projections
    of `f` against the components (CryptoVerif's `random_split_N`, kind `proj`) or returned as `r`
    against `f(part₁, …, partₙ)` (the `split_N` of the Noise models, kind `tuple`). The result
    names the tuple symbol `f`, the restriction `r` and the component index of each restriction
    of the right side: the index of the projection its oracle answers, or its argument position.
    `None` for an equivalence of another shape."""
    if len(eq.lhs) != 1 or len(eq.rhs) != 1:
        return None
    L, R = eq.lhs[0].group, eq.rhs[0].group
    if not (isinstance(L, cv.ReplRestr) and isinstance(R, cv.ReplRestr)) or len(L.restr) != 1 \
            or len(R.restr) < 2 or not L.groups or not R.groups:
        return None
    if not all(isinstance(g, cv.Fun) and not g.inputs for g in L.groups + R.groups):
        return None
    r = L.restr[0].b
    parts = [x.b for x in R.restr]

    def isv(m: Any, bs: list[str]) -> bool:
        return isinstance(m, cv.Var) and m.b in bs

    lt = [g.term for g in L.groups]
    if all(isinstance(m, cv.FunApp) and t.function(m.f).cat.k == "Proj" and len(m.args) == 1
           and isv(m.args[0], [r]) for m in lt):
        fs = {t.function(m.f).cat["f"] for m in lt}
        if len(fs) != 1:
            return None
        f = fs.pop()
        comp = {g.oracle: t.function(g.term.f).cat["n"] - 1 for g in L.groups}
        index = {g.term.b: comp.get(g.oracle) for g in R.groups if isv(g.term, parts)}
        kind = "proj"
    elif len(lt) == 1 and len(R.groups) == 1 and isv(lt[0], [r]) \
            and isinstance(R.groups[0].term, cv.FunApp) \
            and all(isv(m, parts) for m in R.groups[0].term.args):
        f = R.groups[0].term.f
        index = {m.b: i for i, m in enumerate(R.groups[0].term.args)}
        kind = "tuple"
    else:
        return None
    fn = t.function(f)
    if sorted(index) != sorted(parts) or sorted(index.values()) != list(range(len(fn.args))) \
            or fn.result != t.binder(r).type \
            or any(fn.args[index[b]] != t.binder(b).type for b in parts):
        return None
    return dict(f=f, r=r, index=index, kind=kind)


def body_children(n: Any) -> list:
    """The continuations of a lowered body in the order of `Body.child?` (core
    `GameLang/Syntax.lean`): the continuation of a binder, the two arms of `ite`, `letPat` and
    `get`, the branch bodies of a `find` and then its continuation."""
    if not isinstance(n, A):
        return []
    h = n.head
    if h in (".sample", ".assign", ".event", ".insert"):
        return [n.args[-1]]
    if h == ".ite":
        return [n.args[1], n.args[2]]
    if h == ".letPat":
        return [n.args[2], n.args[3]]
    if h == ".get":
        return [n.args[3], n.args[4]]
    if h == ".find":
        out, b = [], n.args[0]
        while isinstance(b, A) and b.head == ".cons":
            out.append(b.args[3])
            b = b.args[4]
        return out + [n.args[1]]
    return []


def game_nodes(info: dict) -> list[tuple]:
    """The body nodes of a lowered game in body order, each with its site (`None` for the initial
    oracle set), the path of its declaration in the oracle set (`OSet.at?`: `par` children 0 and
    1, `repl` child 0) and its path in the body of the declaration."""
    out: list[tuple] = []

    def body(s: Optional[int], q: list[int], b: Any, bp: list[int]) -> None:
        out.append((s, q, bp, b))
        for i, c in enumerate(body_children(b)):
            body(s, q, c, bp + [i])

    def oset(s: Optional[int], o: Any, q: list[int]) -> None:
        if isinstance(o, A) and o.head == ".par":
            oset(s, o.args[0], q + [0])
            oset(s, o.args[1], q + [1])
        elif isinstance(o, A) and o.head == ".repl":
            oset(s, o.args[2], q + [0])
        elif isinstance(o, A) and o.head == ".decl":
            body(s, q, o.args[2], [])

    oset(None, info["oracles"], [])
    for e in info["sites"].items:
        oset(int(e.items[0]), e.items[1], [])
    return out


def split_swaps(p: list[int], order: list[int]) -> list[list[int]]:
    """The adjacent exchanges, at the path `p` and below it, that take draws in component order
    (as `splitDraw` writes them) to the order `order` of the components: `[p]` for two reversed
    draws, `[p, p ++ [0], p]` for three."""
    cur = [order.index(i) for i in range(len(order))]
    out = []
    for i in range(len(cur)):
        for j in range(len(cur) - 1 - i):
            if cur[j] > cur[j + 1]:
                cur[j], cur[j + 1] = cur[j + 1], cur[j]
                out.append(p + [0] * j)
    return out


def plan_split(em: Emitter, sh: dict, st: Any, src: dict, tgt: dict) -> tuple[Optional[list], str]:
    """The steps of an instruction applying an equivalence of split shape `sh` from the lowered
    game `src` to `tgt`, or `None` and the reason. The split variable `x` is the game variable of
    the restriction of the left side; its components `xs` are the first draws of the target that
    the source does not bind, consecutive at one place, drawn in the order of the name mapping of
    the instruction; `keep` is the term the target assigns to `x`. When the target keeps a
    definition of `x` and `x` is required by a `find` of the source only in declarations that do
    not draw it, the definition is inserted after the exchanges (`insertAssign`); otherwise
    `removeAssignArg` keeps it, followed by `dropImplied x` when a `find` requires `x`."""
    p = em.p
    gv = [pr["game_var"] for d in st.prev.detailed if d.k == "DCryptoTransf"
          and d["user_info"].fields.get("var_map") is not None
          for pr in d["user_info"]["var_map"]["pairs"] if pr["equiv_var"] == sh["r"]]
    if len(gv) != 1 or gv[0] not in em.vars:
        return None, "the trace names no game variable of the split restriction"
    x = str(em.var(gv[0]))
    order = [sh["index"][m["rhs_var"]] for m in st.prev.instruct["equiv"]["name_mapping"]]
    n = len(order)
    if sorted(order) != list(range(n)):
        return None, "the name mapping of the instruction is not one name per component"
    srcn, tgtn = game_nodes(src), game_nodes(tgt)
    bound = {nd.args[0] for _, _, _, nd in srcn if isinstance(nd, A)
             and nd.head in (".sample", ".assign")}
    chain = None
    for _, _, _, nd in tgtn:
        c, k = [], nd
        while isinstance(k, A) and k.head == ".sample" and k.args[0] not in bound and len(c) < n:
            c.append(k.args[0])
            k = k.args[2]
        if len(c) == n:
            chain = c
            break
    if chain is None:
        return None, f"the target game has no {n} consecutive draws of the components"
    xs = [""] * n
    for j, i in enumerate(order):
        xs[i] = chain[j]
    keep = next(((s, q + bp, nd.args[1]) for s, q, bp, nd in tgtn
                 if isinstance(nd, A) and nd.head == ".assign" and nd.args[0] == x), None)

    def requires(nd: Any) -> bool:
        if not (isinstance(nd, A) and nd.head == ".find"):
            return False
        b = nd.args[0]
        while isinstance(b, A) and b.head == ".cons":
            if any(f.items[0] == x for f in b.args[1].items):
                return True
            b = b.args[4]
        return False

    draws = [(s, tuple(q), bp) for s, q, bp, nd in srcn
             if isinstance(nd, A) and nd.head == ".sample" and nd.args[0] == x]
    reqd = {(s, tuple(q)) for s, q, _, nd in srcn if requires(nd)}
    drawd = {(s, q) for s, q, _ in draws}
    paths: list[list[int]] = []
    for _, _, bp in draws:
        if bp not in paths:
            paths.append(bp)
    term = (lambda m: f"({flat(m)})" if needs_paren(m) else flat(m))
    lst = (lambda xs_: "[" + ", ".join(str(v) for v in xs_) + "]")
    fname = em.fns[("std", sh["f"])]["name"]
    steps = [f".splitDraw ({p}Split_{fname} P h) {x} {lst(xs)}"]
    insert = keep is not None and reqd and not (reqd & drawd)
    if keep is None or insert:
        steps.append(f".removeAssignArg {x} none")
    else:
        steps.append(f".removeAssignArg {x} (some {term(keep[2])})")
        if reqd:
            steps.append(f".dropImplied {x}")
    if sh["kind"] == "proj":
        steps.append(f".simplify ({p}ProjRules_{fname} P h) {{}}")
    steps += [f".swap {lst(q)}" for bp in paths for q in split_swaps(bp, order)]
    if insert:
        site = "none" if keep[0] is None else f"(some {keep[0]})"
        steps.append(f".insertAssign {site} {lst(keep[1])} {x} {term(keep[2])}")
    return steps, ""


def plan_steps(em: Emitter, chain: list, emitted: set[int], table: dict,
               games: Optional[dict] = None) -> list[dict]:
    """One entry per instruction of the main sequence: the source and target game numbers,
    the instruction, and either the steps (Lean terms over the games `G` of the entry, the
    rule set `R`) or the reason of a gap. Every step list ends with `exactHop` of the
    target game. An instruction applying an equivalence of split shape (`em.splits`) is
    planned from the lowered games `games` (`plan_split`), without the table; its entry is
    marked `split`, and its steps are at the typed rules."""
    t = em.t
    out: list[dict] = []
    for st in chain:
        if st.prev is None:
            continue
        a = t.games[t.states[st.prev.state].game].number
        b = t.games[st.game].number
        ins = st.prev.instruct
        ent: dict[str, Any] = dict(a=a, b=b, text=st.prev.text, kind=ins.k, steps=None, gap=None)
        out.append(ent)
        if ins.k == "Proof":
            ent["gap"] = None
            ent["end"] = True
            continue
        if a not in emitted or b not in emitted:
            ent["gap"] = "a game of the instruction is not emitted"
            continue
        dets = st.prev.detailed
        steps: list[str] = []
        k = ins.k
        coll = st.prev.proba_text.strip()
        if k in ("Expand", "SimplifyNonexpanded", "Simplify") and coll not in ("", "0"):
            ent["gap"] = (f"a simplification with the collision terms `{coll}`: `simplifyColl` "
                          f"takes one uniform draw of the first activation")
            continue
        if k in ("Expand", "SimplifyNonexpanded"):
            simps = [x for d in dets for x in (d.fields.get("simplify") or [])]
            if simps or k == "SimplifyNonexpanded":
                steps.append("simplify")
        elif k == "Simplify":
            if ins.fields.get("coll_elim") or any(
                    d.k == "DSimplify" and any(x.k.startswith("SColl") for x in
                                               d.fields.get("simplify") or []) for d in dets):
                ent["gap"] = "a simplification with collision terms (`simplifyColl` generalized)"
                continue
            steps.append("simplify")
        elif k == "RemoveAssign":
            for d in dets:
                if d.k != "DRemoveAssign":
                    continue
                bnd = d["b"]
                if bnd not in em.vars:
                    ent["gap"] = f"`remove_assign` of `{bnd}`, which no emitted game binds"
                    break
                if d["def_change"] != "DRemoveDef" or d["usage_change"] != "DRemoveAll":
                    ent["gap"] = (f"`remove_assign` of `{em.t.binder(bnd).name}` keeping its "
                                  f"definition: its reads at other indices are replaced, which "
                                  f"no pass does")
                    break
                steps.append(f".inlineLocal {em.var(bnd)}")
            if ent["gap"]:
                continue
        elif k == "MoveNewLet":
            xs = [str(em.var(d["b"])) for d in dets if d.k in ("DMoveLet", "DMoveNew")
                  and d["b"] in em.vars]
            if xs:
                steps.append(f".moveDownE [{', '.join(xs)}]")
        elif k == "MergeBranches":
            pass
        elif k == "MergeArrays":
            # `merge_arrays x y₁ … yₙ` per group: the step `mergeArrays x [y₁, …]` of
            # `Pass/MergeArrays.lean`, the first array of the group keeping its name.
            for grp in ins["vars"]:
                if any(b not in em.vars for b in grp):
                    ent["gap"] = "`merge_arrays` of an array that no emitted game binds"
                    break
                xs = [str(em.var(b)) for b in grp]
                if len(xs) >= 2:
                    steps.append(f".mergeArrays {xs[0]} [{', '.join(xs[1:])}]")
                    ent["cert"] = True
            if ent["gap"]:
                continue
        elif k == "ReplaceTerm":
            # `replace occ "M"`: the step `replace R n t M [] h` of `Pass/Replace.lean` for each
            # detailed replacement, its rule checked by equal normal forms under the rules of
            # the model.
            for d in dets:
                if d.k != "DReplaceTerm":
                    continue
                lw = Lowering(em)
                try:
                    tl = flat(lw.exp(d["from"], [], {}))
                    ml = flat(lw.exp(d["to"], [], {}))
                except Gap as err:
                    ent["gap"] = f"`replace`: a term outside the simple terms ({err})"
                    break
                steps.append(f".replace ({em.p}Rules P) {REPLACE_FUEL} ({tl}) ({ml}) [] {{}}")
                ent["cert"] = True
            if ent["gap"]:
                continue
            if not steps:
                ent["gap"] = "`replace` without a detailed replacement in the trace"
                continue
        elif k == "InsertInstruct":
            # The inserted `find` or `let` is the step `insertFind s p q` or `insertLet s p pat
            # m` of `Pass/InsertFind.lean`; its site and path are those of the occurrence in the
            # game the instruction returns.
            ent["gap"] = (f"`insert {ins['occ']}`: the emitter keeps no site and path of an "
                          f"occurrence, which the steps `insertFind` and `insertLet` take")
            continue
        elif k == "GuessBranch":
            ent["gap"] = (f"`guess_branch {ins['occ']}`: the guess bounds an event of the game "
                          f"(`CvGame.eventBound_guess`), not the distance of a step")
            continue
        elif k == "CryptoTransf":
            eid = ins["equiv"]["equiv"]
            eq = next((e for e in t.equivalences if e.id == eid), None)
            nm = eq.name_text if eq is not None else "?"
            const = table.get(nm)
            sp = getattr(em, "splits", {}).get(eid)
            if sp is not None and games is not None:
                if sp.get("gap"):
                    ent["gap"] = f"`crypto` with `{nm}`: {sp['gap']}"
                    continue
                steps, why = plan_split(em, sp["shape"], st, games[a], games[b])
                if steps is None:
                    ent["gap"] = f"`crypto` with `{nm}`: {why}"
                    continue
                ent["split"] = sp
                ent["steps"] = steps
                continue
            if const is None:
                ent["gap"] = (f"`crypto` with `{nm}`: no equivalence of the library "
                              f"(`CvEquiv`) for it")
            elif nm in getattr(em, "equiv_gaps", {}):
                ent["gap"] = (f"`crypto` with `{nm}`: the library equivalence "
                              f"`{const.rsplit('.', 1)[-1]}` is not instantiated at the "
                              f"signature of the import: {em.equiv_gaps[nm]}")
            else:
                ent["gap"] = (f"`crypto` with `{nm}`: the library equivalence "
                              f"`{const.rsplit('.', 1)[-1]}` is not instantiated at the "
                              f"signature of the import (its symbols structure and the "
                              f"bridge of its literal sides)")
            continue
        elif k == "ExpandGetInsert_ProveUnique":
            ent["gap"] = "`expand get, insert`: no pass of the game language for tables"
            continue
        else:
            ent["gap"] = f"the instruction `{k}`: no pass of the game language"
            continue
        ent["steps"] = steps
    return out


# ---------------------------------------------------------------------------
# Writing the modules


HEADER = """/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module
"""


def sha256(path: str) -> str:
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


class Writer:
    def __init__(self, em: Emitter, args: Any) -> None:
        self.em = em
        self.a = args
        self.ns = args.namespace
        self.root = args.module_root

    def prov(self) -> str:
        t = self.em.t
        return (f"Generated by `scripts/cv2lean/emit.py` from the CryptoVerif {t.cryptoverif} trace "
                f"of `{t.input['model']}` (schema `{t.schema}` {t.version}, trace sha256 "
                f"`{self.a.trace_sha}`). Regenerated and compared by `scripts/cv-import-check.sh`.")

    def wrap(self, text: str, ind: int = 0, cont: Optional[int] = None) -> str:
        words = text.split()
        cont = ind if cont is None else cont
        lines, cur = [], " " * ind
        for w in words:
            if len(cur) + len(w) + 1 > WIDTH and cur.strip():
                lines.append(cur.rstrip())
                cur = " " * cont
            cur += ("" if not cur.strip() else " ") + w
        if cur.strip():
            lines.append(cur.rstrip())
        return "\n".join(lines)

    def doc(self, text: str) -> str:
        body = self.wrap("/-- " + text + " -/")
        return body

    # --- Prims ---------------------------------------------------------------

    def carrier(self, code: str, P: str = "P") -> str:
        if code == "bool":
            return "Bool"
        if code == "idx":
            return "ℕ"
        rom = self.em.rom
        if rom and code == rom["key"]:
            return f"({P}.{rom['msg']} → {self.carrier(rom['res'], P)})"
        if rom and code == rom["tab"]:
            return f"({P}.{rom['msg']} → Option {self.carrier(rom['res'], P)})"
        return f"{P}.{code}"

    def defined_ty(self, code: str) -> bool:
        """Whether the carrier of a type code is defined from others (the key type and the
        tables of the random oracle), so that it is no field of the primitives."""
        rom = self.em.rom
        return bool(rom) and code in (rom["key"], rom["tab"])

    def laws(self) -> list[tuple[str, str, str]]:
        em = self.em
        known = {k[1] for k in em.fns if k[0] == "std"}
        out = []
        for st in em.t.statements:
            f = st.fields
            if st.name != "collision" or f.get("restr") or f["proba"].k != "Zero":
                continue
            sc = f["side_cond"]
            if not (isinstance(sc, cv.FunApp) and sc.f == "true"):
                continue
            used: set[str] = set()
            ok = [True]

            def walk(t: Any) -> None:
                if isinstance(t, cv.FunApp):
                    fn = em.t.function(t.f)
                    if fn.cat.k in ("Std", "Alias", "Proj", "Tuple") and \
                            fn.name not in ("true", "false", "not"):
                        used.add(t.f)
                    for a in t.args:
                        walk(a)
                elif isinstance(t, cv.Var):
                    pass
                else:
                    ok[0] = False

            walk(f["lhs"])
            walk(f["rhs"])
            if not ok[0] or not used or not used <= known:
                continue
            names = {b: f"a{i}" for i, b in enumerate(f["forall"])}
            try:
                binders = " ".join(
                    f"({names[b]} : {self.field_ty(em.t.binder(b).type)})" for b in f["forall"])
                stmt = f"{self.shallow(f['lhs'], names)} = {self.shallow(f['rhs'], names)}"
            except Gap:
                continue
            out.append((f"law_{len(out) + 1}", (f"∀ {binders}, " if binders else "") + stmt,
                        re.sub(r"^equation\s+", "", f["text"])))
        return out

    def two_valued(self) -> set[str]:
        """The type codes of the laws `(f(x̃) = c) = false` and `(f(x̃) <> c) = true` of the
        model, a function application against a constant: the closed instance gives them the
        carrier `Bool`, so that the laws hold there."""
        em = self.em
        out: set[str] = set()
        self.neq_fns: set[str] = set()
        for st in em.t.statements:
            f = st.fields
            if st.name != "collision" or f.get("restr") or f["proba"].k != "Zero":
                continue
            lhs = f["lhs"]
            if not (isinstance(lhs, cv.FunApp) and em.t.function(lhs.f).cat.k in ("Equal", "Diff")
                    and len(lhs.args) == 2):
                continue
            a, b = lhs.args
            if not (isinstance(a, cv.FunApp) and isinstance(b, cv.FunApp)):
                continue
            if (a.args and not b.args) or (b.args and not a.args):
                out.add(em.ty(em.t.function(lhs.f).args[0]))
                self.neq_fns.add((a if a.args else b).f)
        return out

    def field_ty(self, ty: str) -> str:
        code = self.em.ty(ty)
        if code == "bool":
            return "Bool"
        if code == "idx":
            return "ℕ"
        return getattr(self, "qual", "") + code

    def shallow(self, t: Any, names: dict) -> str:
        em = self.em
        if isinstance(t, cv.Var):
            if t.idx:
                raise Gap("indexed variable in an equation")
            return names[t.b]
        if not isinstance(t, cv.FunApp):
            raise Gap("non-application in an equation")
        fn = em.t.function(t.f)
        args = [self.shallow(a, names) for a in t.args]
        k = fn.cat.k
        if k == "Equal":
            return f"(decide ({args[0]} = {args[1]}))"
        if k == "Diff":
            return f"(!decide ({args[0]} = {args[1]}))"
        if k == "And":
            return f"({args[0]} && {args[1]})"
        if k == "Or":
            return f"({args[0]} || {args[1]})"
        if fn.name in ("true", "false") and not args:
            return fn.name
        if fn.name == "not":
            return f"(!{args[0]})"
        key = ("std", t.f)
        if key not in em.fns:
            raise Gap("unregistered function in an equation")
        field = getattr(self, "qual", "") + em.fns[key]["field"]
        return f"({field} {' '.join(args)})" if args else field

    def prims(self) -> str:
        em, p, P = self.em, self.em.p, self.em.P
        partial = self.a.partial_sig
        sig_of = "PrimSig.toCvSig" if partial else "PrimSig.toCvSigTot"
        out = [HEADER, "public import CatCrypt.GameLang.CompDist"] + (
            [] if partial else ["public import CatCrypt.GameLang.PrimSigTot"]) + [
               "public import CatCryptCore.GameLang.SigOfPrims",
               "public import CatCryptCore.GameLang.SigMap", ""]
        apart =getattr(self.a, "laws_apart", False)
        if apart:
            self.qual = "P."
            laws_apart = self.laws()
            self.qual = ""
            laws = []
        else:
            laws_apart = []
            laws = self.laws()
        user_tys = [c for c in em.ty_order if c not in ("bool", "idx") and not self.defined_ty(c)]
        rom = em.rom
        fields = [em.fns[k] for k in em.fn_order if em.fns[k]["key"][0] in ("std", "tuple")
                  and (em.fns[k]["key"][0] == "tuple" or em.fns[k].get("base") == em.fns[k]
                       ["key"][1]) and not (rom and em.fns[k]["key"] == ("std", rom["fid"]))]
        orcs = self.game_orcs
        gparams = self.game_params
        pnames = " ".join(em.param_name(n) for n in gparams)
        pbind = f"({pnames} : ℕ)" if gparams else ""
        out.append("/-!")
        out.append(f"# The primitives, signature and interface of the CryptoVerif model "
                   f"`{em.t.input['model']}`")
        out.append("")
        out.append(self.wrap(self.prov()))
        out.append("")
        out.append(self.wrap(
            f"The primitives structure `{P}Prims` has a carrier per type of the model, a typed "
            f"function per function symbol and the equations of the model as fields. The "
            f"signature `{p}Sig P` is `{sig_of}` of the signature of typed primitives "
            f"`{p}Prim P`; its type codes, function symbols and events do not depend on `P`, so "
            f"the check of a game at `P` is its check at the closed instance `{p}Prims₀` along "
            f"`{p}SigMap P` (`{'wfB_native' if self.a.wfb_native else 'wfB_closed'}`)."))
        out.append("")
        if rom:
            out.append(self.wrap(
                f"The trace uses CryptoVerif's random oracle `rom({rom['name']})` "
                f"(`ROM_hash_large`), which holds as an equivalence when the key is the function: "
                f"the carrier of `{rom['key']}` is the functions from `{rom['msg']}` (a finite "
                f"type) to `{rom['res']}`, drawn uniformly, and `{rom['name']}(k, x)` is `k x`, a "
                f"definition of the model. The signature has the type `{rom['tab']}` of tables, "
                f"the partial functions from `{rom['msg']}` to `{rom['res']}`, and the table "
                f"symbols `{rom['mem']}`, `{rom['lookup']}`, `{rom['cons']}` and "
                f"`{rom['empty']}`, the roles of `RomSyms` (`Lib/ROM.lean`)."))
            out.append("")
        out.append("## Main definitions")
        out.append("")
        for d, t in [(f"{P}Prims", "the primitives of the model"),
                     (f"{P}Ty`, `{P}Fn`, `{P}Ev", "type codes, function symbols and events"),
                     (f"{p}Prim`, `{p}Sig", "the signature of typed primitives and its signature"),
                     (f"{p}Prims₀`, `{p}SigMap", "the closed instance and the map from its "
                      "signature"),
                     (f"{P}Orc`, `{p}Iface`, `{p}Enc`, `{p}Rho", "oracle names, the exported "
                      "interface, its encodings and the parameter valuation")]:
            out.append(self.wrap(f"* `{d}` — {t}.", 0, 2))
        out.append("-/")
        out.append("")
        out.append("@[expose] public section")
        out.append("")
        out.append("set_option autoImplicit false")
        out.append("")
        out.append(f"namespace {self.ns}")
        out.append("")
        out.append("open CatCrypt.GameLang CatCrypt.Crypto.CryptoVerifLogic")
        out.append("")
        # structure
        out.append(self.doc(f"The primitives of the CryptoVerif model `{em.t.input['model']}`: a "
                            "carrier per type, a typed function per function symbol and the "
                            "equations of the model."))
        out.append(f"structure {P}Prims where")
        inst_names = []
        for c in user_tys:
            tp = em.t.type(em.tys[c])
            out.append(f"  /-- The carrier of the type `{tp.name}`. -/")
            out.append(f"  {c} : Type")
            out.append(f"  /-- Decidable equality on `{tp.name}`. -/")
            out.append(f"  [dec_{c} : DecidableEq {c}]")
            out.append(f"  /-- A default element of `{tp.name}`. -/")
            out.append(f"  [inh_{c} : Inhabited {c}]")
            inst_names += [f"dec_{c}", f"inh_{c}"]
            if self.finite(c):
                out.append(f"  /-- `{tp.name}` is finite. -/")
                out.append(f"  [fin_{c} : Fintype {c}]")
                inst_names.append(f"fin_{c}")
            if not self.fixed(c):
                out.append(f"  /-- The distribution of a draw from `{tp.name}`. -/")
                out.append(f"  dist_{c} : PMF {c}")
        for fi in fields:
            ty = " → ".join([self.ft(c) for c in fi["dom"]] + [self.ft(fi["cod"])])
            out.append(f"  /-- {fi['doc']} -/" if len(fi['doc']) < 85 else
                       "  " + self.wrap("/-- " + fi["doc"] + " -/", 2).lstrip())
            out.append(f"  {fi['field']} : {ty}")
        for nm, st, txt in laws:
            out.append(self.wrap(f"/-- The equation `{txt}`. -/", 2))
            line = f"  {nm} : {st}"
            if len(line) > WIDTH:
                line = self.break_law(nm, st)
            out.append(line)
        out.append("")
        if inst_names:
            out.append(self.wrap("attribute [instance] " + " ".join(
                f"{P}Prims.{n}" for n in inst_names), 0, 2))
            out.append("")
        if laws_apart:
            out.append(self.doc(f"The equations of the model `{em.t.input['model']}` at the "
                                f"primitives `P`, apart from the primitives: the closed instance "
                                f"`{p}Prims₀` of the checks need not satisfy them."))
            out.append(f"structure {P}Laws (P : {P}Prims) : Prop where")
            for nm, st, txt in laws_apart:
                out.append(self.wrap(f"/-- The equation `{txt}`. -/", 2))
                line = f"  {nm} : {st}"
                if len(line) > WIDTH:
                    line = self.break_law(nm, st)
                out.append(line)
            out.append("")
        # type codes
        out.append(self.doc(f"Type codes of `{em.t.input['model']}`."))
        out.append(f"inductive {P}Ty")
        for c in em.ty_order:
            if rom and c == rom["tab"]:
                d = f"Tables of `{rom['name']}`, partial functions from `{rom['msg']}` to " \
                    f"`{rom['res']}`"
            else:
                d = "Booleans" if c == "bool" else ("Replication indices" if c == "idx" else
                                                    f"The type `{em.t.type(em.tys[c]).name}`")
            out.append(f"  /-- {d}. -/")
            out.append(f"  | {c}")
        out.append("  deriving DecidableEq")
        out.append("")
        out.append(self.doc("The carriers of the type codes."))
        out.append(f"@[reducible] def {p}Car (P : {P}Prims) : {P}Ty → Type")
        for c in em.ty_order:
            out.append(f"  | .{c} => {self.carrier(c)}")
        out.append("")
        out.append(self.doc("Decidable equality of the carriers."))
        out.append(f"instance {p}Car.instDecidableEq (P : {P}Prims) (t : {P}Ty) : "
                   f"DecidableEq ({p}Car P t) := by")
        out.append(f"  cases t <;> unfold {p}Car <;> infer_instance")
        out.append("")
        out.append(self.doc("Default elements of the carriers."))
        out.append(f"instance {p}Car.instInhabited (P : {P}Prims) (t : {P}Ty) : "
                   f"Inhabited ({p}Car P t) := by")
        out.append(f"  cases t <;> unfold {p}Car <;> infer_instance")
        out.append("")
        out.append(self.doc("The distributions of draws: uniform on `fixed` types, the "
                            "distribution of the primitives otherwise."))
        out.append(f"def {p}Dist (P : {P}Prims) : (t : {P}Ty) → PMF ({p}Car P t)")
        for c in em.ty_order:
            if c == "bool":
                rhs = "cvUniform Bool"
            elif c == "idx":
                rhs = "cvPure 0"
            elif rom and c == rom["tab"]:
                rhs = "cvPure fun _ => none"
            elif self.fixed(c):
                rhs = f"cvUniform {self.carrier(c)}"
            else:
                rhs = f"P.dist_{c}"
            out.append(f"  | .{c} => {rhs}")
        out.append("")
        # function symbols
        out.append(self.doc(f"Function symbols of `{em.t.input['model']}`."))
        out.append(f"inductive {P}Fn")
        for k in em.fn_order:
            fi = em.fns[k]
            out.append(self.wrap(f"/-- {fi['doc']} -/", 2))
            out.append(f"  | {fi['name']}")
        out.append("  deriving DecidableEq")
        out.append("")
        out.append(self.doc("Argument types of the function symbols."))
        out.append(f"def {p}Dom : {P}Fn → List {P}Ty")
        for k in em.fn_order:
            fi = em.fns[k]
            out.append(f"  | .{fi['name']} => [{', '.join('.' + c for c in fi['dom'])}]")
        out.append("")
        out.append(self.doc("Result types of the function symbols."))
        out.append(f"def {p}Cod : {P}Fn → {P}Ty")
        for k in em.fn_order:
            fi = em.fns[k]
            out.append(f"  | .{fi['name']} => .{fi['cod']}")
        out.append("")
        out.append(self.doc("Typed interpretations of the function symbols."))
        out.append(f"def {p}FnI (P : {P}Prims) : (g : {P}Fn) → TFun ({p}Car P) ({p}Dom g) "
                   f"({p}Cod g)")
        for k in em.fn_order:
            fi = em.fns[k]
            kind = k[0]
            if rom and k == ("std", rom["fid"]):
                rhs = (f"fun (h : {self.carrier(rom['key'])}) (x : {self.carrier(rom['msg'])}) "
                       f"=> h x")
            elif kind == "rom":
                tb, ms, rs = (self.carrier(rom["tab"]), self.carrier(rom["msg"]),
                              self.carrier(rom["res"]))
                rhs = {"mem": f"fun (t : {tb}) (x : {ms}) => (t x).isSome",
                       "lookup": f"fun (t : {tb}) (x : {ms}) => (t x).getD default",
                       "cons": f"fun (x : {ms}) (r : {rs}) (t : {tb}) => "
                               f"Function.update t x (some r)",
                       "empty": "fun _ => none"}[k[1]]
            elif kind in ("std", "tuple"):
                rhs = f"P.{fi['field']}"
            elif kind == "eq":
                c = self.carrier(fi["dom"][0])
                rhs = f"fun (a b : {c}) => decide (a = b)"
            elif kind == "neq":
                c = self.carrier(fi["dom"][0])
                rhs = f"fun (a b : {c}) => !decide (a = b)"
            elif kind == "if":
                c = self.carrier(fi["cod"])
                rhs = f"fun (c : Bool) (a b : {c}) => if c then a else b"
            elif kind == "and":
                rhs = "fun (a b : Bool) => a && b"
            elif kind == "or":
                rhs = "fun (a b : Bool) => a || b"
            elif kind == "not":
                rhs = "fun (a : Bool) => !a"
            else:
                rhs = "true" if k[1] == "true" else "false"
            line = f"  | .{fi['name']} => {rhs}"
            if len(line) > WIDTH:
                head, _, tail = rhs.partition(" => ")
                line = f"  | .{fi['name']} =>\n    {head} =>\n      {tail}" if tail else \
                    f"  | .{fi['name']} =>\n    {rhs}"
            out.append(line)
        out.append("")
        out.append(self.doc(f"Events of `{em.t.input['model']}`."))
        out.append(f"inductive {P}Ev")
        for fid, nm in em.evs.items():
            out.append(f"  /-- The event `{em.t.function(fid).name}`. -/")
            out.append(f"  | {nm}")
        out.append("  deriving DecidableEq")
        out.append("")
        if em.tbls:
            out.append(self.doc(f"Tables of `{em.t.input['model']}`."))
            out.append(f"inductive {P}Tbl")
            for tid, nm in em.tbls.items():
                out.append(f"  /-- The table `{em.t.by_id['table'][tid].name}`. -/")
                out.append(f"  | {nm}")
            out.append("  deriving DecidableEq")
            out.append("")
            out.append(self.doc("Entry types of the tables."))
            out.append(f"def {p}TblTy : {P}Tbl → List {P}Ty")
            for tid, nm in em.tbls.items():
                tys = ", ".join("." + em.ty(x) for x in em.t.by_id["table"][tid].types)
                out.append(f"  | .{nm} => [{tys}]")
            out.append("")
        tbl_name = f"{P}Tbl" if em.tbls else "Empty"
        tbl_ty = f"{p}TblTy" if em.tbls else "Empty.elim"
        out.append(self.doc("The signature of typed primitives of the model."))
        out.append(f"def {p}Prim (P : {P}Prims) : PrimSig where")
        out += [f"  Ty := {P}Ty", f"  Car := {p}Car P", f"  dist := {p}Dist P", f"  Fn := {P}Fn",
                f"  dom := {p}Dom", f"  cod := {p}Cod", f"  fn := {p}FnI P",
                f"  boolTy := {P}Ty.bool", "  ofBool := fun b => (b : Bool)",
                f"  idxTy := {P}Ty.idx", "  ofIdx := fun n => (n : ℕ)",
                "  toIdx := fun n => (n : ℕ)", "  toIdx_ofIdx := fun _ => rfl",
                f"  EvName := {P}Ev", f"  TblName := {tbl_name}", f"  tblTy := {tbl_ty}", ""]
        out.append(self.doc("The signature of the game language of the model."))
        out.append(f"abbrev {p}Sig (P : {P}Prims) : CvSig := ({p}Prim P)."
                   f"{'toCvSig' if self.a.partial_sig else 'toCvSigTot'}")
        out.append("")
        # closed instance
        two = self.two_valued()
        if two:
            out.append(self.doc("The closed instance: the carrier of a type with a law `f(x̃) ≠ c` "
                                "is `Bool`, with its constants `false` and its other functions "
                                "`true`; every other carrier is `Unit`."))
        else:
            out.append(self.doc("The closed instance: every carrier is `Unit`."))
        out.append(f"def {p}Prims₀ : {P}Prims where")
        for c in user_tys:
            out.append(f"  {c} := {'Bool' if c in two else 'Unit'}")
            if not self.fixed(c):
                out.append(f"  dist_{c} := cvPure {'false' if c in two else '()'}")
        for fi in fields:
            n = len(fi["dom"])
            val = "()" if fi["cod"] not in ("bool", "idx") else (
                "false" if fi["cod"] == "bool" else "0")
            binders = ["_"] * n
            if fi["cod"] in two:
                val = "true" if n else "false"
                # A function into a two-valued type passes its first two-valued argument through
                # (the identity on the Booleans), unless a law `f(x̃) ≠ c` makes it `true`: the
                # equations between such functions (injectivity, `pow8(g) = g8`) then hold.
                pos = [i for i, c in enumerate(fi["dom"]) if c in two]
                if pos and fi.get("base") not in self.neq_fns and fi["key"][1] not in \
                        self.neq_fns:
                    binders[pos[0]] = "x"
                    val = "x"
            out.append(f"  {fi['field']} := " + ("fun " + " ".join(binders)
                                                   + " => " + val if n else val))
        for nm, _st, _t in laws:
            out.append(f"  {nm} := by intros; rfl")
        out.append("")
        out.append(self.doc("The identity on type codes, function symbols, events and tables, as "
                            f"a map from the signature of the closed instance."))
        out.append(f"def {p}SigMap (P : {P}Prims) : CvSig.Map ({p}Sig {p}Prims₀) ({p}Sig P) where")
        out += ["  ty := id", "  fn := id", "  ev := id", "  tbl := id",
                "  ty_inj := Function.injective_id", "  fn_inj := Function.injective_id",
                "  dom_fn _ := (List.map_id _).symm", "  cod_fn _ := rfl", "  boolTy_eq := rfl",
                "  idxTy_eq := rfl",
                "  tblTy_tbl " + ("_ := (List.map_id _).symm" if em.tbls else "t := t.elim"), ""]
        out += self.iface_block(f"{P}Orc", f"{p}", orcs, gparams,
                                f"the games of `{em.t.input['model']}`")
        out.append(self.doc("The valuation of the parameters of the games."))
        out.append(f"def {p}Rho {pbind} : ParamVal := fun n =>".replace("  ", " "))
        expr = "0"
        for n in reversed(gparams):
            expr = f"if n = {n} then {em.param_name(n)} else {expr}"
        out.append(self.wrap(expr, 2))
        out.append("")
        out.append(f"end {self.ns}")
        return "\n".join(out) + "\n"

    def break_law(self, nm: str, st: str) -> str:
        i = st.find(", ")
        if st.startswith("∀") and i > 0:
            head, body = st[:i + 1], st[i + 2:]
            return f"  {nm} : {head}\n      {body}"
        return f"  {nm} : {st}"

    def ft(self, code: str) -> str:
        return {"bool": "Bool", "idx": "ℕ"}.get(code, code)

    def finite(self, code: str) -> bool:
        rom = self.em.rom
        if rom and code == rom["tab"]:
            return False
        if rom and code == rom["msg"]:
            return True
        tp = self.em.t.type(self.em.tys[code])
        return "fixed" in tp.options or "bounded" in tp.options

    def fixed(self, code: str) -> bool:
        rom = self.em.rom
        if rom and code == rom["tab"]:
            return False
        return "fixed" in self.em.t.type(self.em.tys[code]).options

    def prod(self, items: list[str]) -> str:
        if not items:
            return "Unit"
        return " × ".join(items) if len(items) > 1 else items[0]

    def proj(self, v: str, n: int, i: int) -> str:
        if n == 1:
            return v
        return v + ".2" * i + (".1" if i < n - 1 else "")

    def iface_block(self, Orc: str, pre: str, orcs: dict, params: list[int], what: str) -> list:
        sep = " <;> " if len(orcs) > 1 else "; "  # one oracle: one goal after `cases`
        em, P = self.em, self.em.P
        pn = [em.param_name(n) for n in params]
        pb = f" ({' '.join(pn)} : ℕ)" if pn else ""
        pa = (" " + " ".join(pn)) if pn else ""
        out = [self.doc(f"Oracle names of {what}."), f"inductive {Orc}"]
        for o in orcs:
            out += [f"  /-- The oracle `{o}`. -/", f"  | {ident(o)}"]
        out += ["  deriving DecidableEq", ""]
        out.append(self.doc("Replication indices of an oracle instance, outermost first."))
        out.append(f"def {pre}Idx{pb} : {Orc} → Type")
        for o, info in orcs.items():
            out.append(f"  | .{ident(o)} => {self.prod([f'Fin {em.param_name(n)}' for n in info['params']])}")
        out.append("")
        for key, nm, doc in (("args", "Arg", "Arguments of an oracle call."),
                             ("res", "Res", "Results of an oracle call.")):
            rows = [f"  | .{ident(o)} => {self.prod([self.carrier(c) for c in info[key]])}"
                    for o, info in orcs.items()]
            pv = "P" if any("P." in r for r in rows) else "_P"
            out.append(self.doc(doc))
            out.append(f"def {pre}{nm} ({pv} : {P}Prims) : {Orc} → Type")
            out += rows
            out.append("")
        out.append(self.doc(f"The exported interface of {what}."))
        out.append(f"def {pre}Iface (P : {P}Prims){pb} : CvIface where")
        out += [f"  Orc := {Orc}", f"  Idx := {pre}Idx{pa}",
                f"  fin o := by cases o{sep}unfold {pre}Idx{sep}infer_instance",
                "  decOrc := inferInstance",
                f"  decIdx o := by cases o{sep}unfold {pre}Idx{sep}infer_instance",
                f"  Arg := {pre}Arg P", f"  Res := {pre}Res P", f"  Ev := {P}Ev",
                "  decEv := inferInstance", ""]
        out.append(self.doc(f"The encodings of the interface of {what} into values."))
        out.append(f"noncomputable def {pre}Enc (P : {P}Prims){pb} : "
                   f"ExportEnc ({em.p}Sig P) ({pre}Iface P{pa}) where")
        out.append("  idx")
        for o, info in orcs.items():
            n = len(info["params"])
            ty = self.prod([f"Fin {em.param_name(x)}" for x in info["params"]])
            if n == 0:
                out.append(f"    | .{ident(o)}, _ => []")
            else:
                els = ", ".join(f"({self.proj('i', n, j)} : Fin {em.param_name(x)}).val"
                                if n == 1 else f"(i : {ty}){self.proj('', n, j)}.val"
                                for j, x in enumerate(info["params"]))
                if n == 1:
                    els = f"(i : {ty}).val"
                out.append(f"    | .{ident(o)}, i => [{els}]")
        out.append("  arg")
        for o, info in orcs.items():
            n = len(info["args"])
            ty = self.prod([self.carrier(c) for c in info["args"]])
            if n == 0:
                out.append(f"    | .{ident(o)}, _ => []")
                continue
            els = ", ".join(
                f"⟨{P}Ty.{c}, (a : {ty}){self.proj('', n, j)}⟩" for j, c in enumerate(info["args"]))
            line = f"    | .{ident(o)}, a => [{els}]"
            if len(line) > WIDTH:
                line = f"    | .{ident(o)}, a =>\n      [" + (",\n       ".join(
                    f"⟨{P}Ty.{c}, (a : {ty}){self.proj('', n, j)}⟩"
                    for j, c in enumerate(info["args"]))) + "]"
            out.append(line)
        out.append("  res")
        for o, info in orcs.items():
            n = len(info["res"])
            if n == 0:
                out.append(f"    | .{ident(o)}, _ => ()")
                continue
            out.append(f"    | .{ident(o)}, vs =>")
            for j, c in enumerate(info["res"]):
                d = f"(default : {em.p}Car P {P}Ty.{c})"
                op = "(" if n > 1 and j == 0 else (" " if n > 1 else "")
                cl = ("," if j < n - 1 else ")") if n > 1 else ""
                out.append(f"      {op}(({em.p}Prim P).get? {P}Ty.{c}")
                out.append(f"        (vs.getD {j} ⟨{P}Ty.{c}, {d}⟩)).getD")
                out.append(f"        {d}{cl}")
        out += ["  ev e _ := e", ""]
        return out

    # --- Games -----------------------------------------------------------------

    def game_def(self, num: int, info: dict) -> str:
        em, p, P = self.em, self.em.p, self.em.P
        pn = [em.param_name(n) for n in self.game_params]
        pb = f" ({' '.join(pn)} : ℕ)" if pn else ""
        pa = (" " + " ".join(pn)) if pn else ""
        nm = f"{p}G{sub_digits(num)}"
        fam = info.get("family")
        out = []
        if fam and fam["base"] == num:
            names = ", ".join(f"`{p}G{sub_digits(n)}`" for n in fam["games"])
            out.append(self.doc(f"Game {num} of the trace with the body `b` of the oracle "
                                f"`{fam['orc']}`; {names} are its applications."))
            out.append(f"def {nm}With (P : {P}Prims){pb} (b : Body ({p}Sig P) "
                       f"(ImpSig.empty ({p}Sig P))) :")
            out.append(f"    Game ({p}Sig P) ({p}Iface P{pa}) where")
            out.append("  init := []")
            out.append("  cells := []")
            out.append("  oracles :=")
            out.append(block(fam["shape"][0], 4))
            out.append("  sites :=")
            out.append(block(fam["shape"][1], 4))
            out.append("")
        out.append(self.doc(info["doc"]))
        if fam:
            wnm = f"{p}G{sub_digits(fam['base'])}With"
            out.append(f"def {nm} (P : {P}Prims){pb} : Game ({p}Sig P) ({p}Iface P{pa}) :=")
            out.append(f"  {wnm} P{pa}")
            if needs_paren(fam["body"]):
                sub = render(fam["body"], 5, 5, 1)
                sub[0] = "    (" + sub[0]
                sub[-1] += ")"
                out.append("\n".join(sub))
            else:
                out.append(block(fam["body"], 4))
        else:
            out.append(f"def {nm} (P : {P}Prims){pb} : Game ({p}Sig P) ({p}Iface P{pa}) where")
            out.append("  init := []")
            out.append("  cells := []")
            out.append("  oracles :=")
            out.append(block(info["oracles"], 4))
            out.append("  sites :=")
            out.append(block(info["sites"], 4))
        out.append("")
        if num not in self.a.wfb_open:
            zeros = " 0" * len(pn)
            how = ("decided by compiled evaluation at the closed instance" if self.a.wfb_native
                   else "evaluated at the closed instance")
            tac = "wfB_native" if self.a.wfb_native else "wfB_closed"
            out.append(self.doc(f"Game {num} passes the check of well-formedness, {how}."))
            out.append(f"theorem {nm}_wfB (P : {P}Prims){pb} : ({nm} P{pa}).wfB = true := by")
            out.append(f"  {tac} ({nm} {p}Prims₀{zeros}) via {p}SigMap P,\n    (fun o : {P}Orc => o)")
            out.append("")
        return "\n".join(out)

    def games_module(self, mod: str, nums: list[int], defs: list[str], first: bool) -> str:
        em = self.em
        out = [HEADER, f"public import {self.root}.Prims"]
        # `wfB_closed` (the kernel check of the `_wfB` theorems) lives in SigMapClosed,
        # `wfB_native` (the compiled check) in TyFix.
        if any(n not in self.a.wfb_open for n in nums):
            out.append("public import CatCrypt.GameLang.TyFix" if self.a.wfb_native
                       else "public import CatCryptCore.GameLang.SigMapClosed")
            # The compiled check of `wfB_native` is a `meta` definition of the module, which
            # reaches the code of the signature and of the check only through `meta` imports.
            if self.a.wfb_native:
                out.append(f"public meta import {self.root}.Prims")
                out.append("public meta import CatCrypt.GameLang.TyFix")
        wfb_how = ("decides the check at the closed instance by compiled evaluation, with the "
                   "type inference stopped at its fixpoint (`wfB_native`)" if self.a.wfb_native
                   else "evaluates the check at the closed instance (`wfB_closed`)")
        wfb_doc = f"Each `_wfB` theorem {wfb_how}."
        if self.a.wfb_native and all(n in self.a.wfb_open for n in nums):
            wfb_doc = ("The check of well-formedness (`Pkg.wfB`) is false on the games of this "
                       "module at the closed instance, so they have no `_wfB` theorem.")
        out += ["", "/-!",
               f"# Games {nums[0]} to {nums[-1]} of the CryptoVerif model `{em.t.input['model']}`",
               "", self.wrap(self.prov()), "",
               self.wrap(f"One game per game of the main sequence of the trace, numbered as "
                         f"CryptoVerif numbers them. A game that CryptoVerif keeps with "
                         f"term-level control flow (not expanded) is lowered into bodies by "
                         f"continuation passing. {wfb_doc}"),
               "", "## Main definitions", ""]
        out.append(self.wrap("* " + ", ".join(f"`{em.p}G{sub_digits(n)}`" for n in nums)
                             + " — the games.", 0, 2))
        out += ["-/", "", "@[expose] public section", "", "set_option autoImplicit false", "",
                f"namespace {self.ns}", "", "open CatCrypt.GameLang", ""]
        out += defs
        out.append(f"end {self.ns}")
        return "\n".join(out) + "\n"

    # --- Steps -----------------------------------------------------------------

    def steps_module(self, plan: list[dict], game_mods: list[str]) -> str:
        em, p, P = self.em, self.em.p, self.em.P
        pn = [em.param_name(n) for n in self.game_params]
        pb = f" ({' '.join(pn)} : ℕ)" if pn else ""
        pa = (" " + " ".join(pn)) if pn else ""
        zeros = " 0" * len(pn)
        closed = f"{p}Prims₀{zeros}"
        G = lambda n, inst=False: (f"{p}G{sub_digits(n)} {closed}" if inst
                                   else f"{p}G{sub_digits(n)} P{pa}")
        stepTy = f"Step ({p}Sig P) ({p}Iface P{pa})"
        probe = self.a.probe_steps
        consts = [(em.fns[("const", c)]["name"], c == "true") for c in ("true", "false")
                  if ("const", c) in em.fns]
        lists: list[str] = []
        accepted: list[dict] = []
        for ent in plan:
            ent["ok"] = (ent["steps"] is not None and ent["gap"] is None
                         and (probe or ent["a"] not in self.a.steps_open))
            if not ent["ok"] and ent["steps"] is not None and ent["gap"] is None:
                ent["why"] = self.a.steps_open.get(ent["a"], "")
        for ent in plan:
            if not ent["ok"]:
                continue
            if ent.get("split"):
                # Steps at the typed rules, in SplitSteps.lean.
                ent["name"] = f"{p}SplitSteps{sub_digits(ent['a'])}"
                continue
            a, b = ent["a"], ent["b"]
            terms = [f".simplify ({p}Rules P) {{}}" if x == "simplify" else x
                     for x in ent["steps"]] + [f".exactHop ({G(b)})"]
            nm = f"{p}Steps{sub_digits(a)}"
            ent["name"] = nm
            lists.append(self.doc(f"The steps of `{ent['text']}`, from game {a} to game {b}: "
                                  + (", ".join(f"`{x.split()[0].lstrip('.')}`" for x in terms))
                                  + "."))
            lists.append(f"noncomputable def {nm} (P : {P}Prims){pb} : List ({stepTy}) :=")
            lists.append("  [" + ",\n   ".join(terms) + "]")
            lists.append("")
            if probe:
                lists.append("set_option profiler true in")
            lists.append(self.doc(f"**The checker accepts `{ent['text']}`** from game {a} to "
                                  f"game {b}, evaluated by the kernel at the closed instance."))
            lists.append(f"theorem {nm}_run :\n    Seq.run ({nm} {closed}) ({G(a, True)}) =\n"
                         f"      some ({G(b, True)}) := by\n  decide +kernel")
            lists.append("")
            accepted.append(ent)
        # Runs of consecutive accepted instructions.
        segs: list[list[dict]] = []
        prev_b = None
        for ent in plan:
            if ent.get("end"):
                continue
            if ent["ok"] and not ent.get("split"):
                if segs and prev_b == ent["a"] and segs[-1][-1]["ok"]:
                    segs[-1].append(ent)
                else:
                    segs.append([ent])
                prev_b = ent["b"]
            else:
                prev_b = None
        seqdefs: list[str] = []
        segnames: list[str] = []
        for sg in segs:
            if len(sg) < 2:
                continue
            a, b = sg[0]["a"], sg[-1]["b"]
            nm = f"{p}Seq{sub_digits(a)}_{sub_digits(b)}"
            segnames.append(nm)
            seqdefs.append(self.doc(f"The steps from game {a} to game {b}: those of "
                                    + ", ".join(f"`{e['name']}`" for e in sg) + "."))
            cat = f"{sg[-1]['name']} P{pa}"
            for e in reversed(sg[:-1]):
                cat = f"{e['name']} P{pa} ++ " + (f"({cat})" if " ++ " in cat else cat)
            seqdefs.append(f"noncomputable def {nm} (P : {P}Prims){pb} : List ({stepTy}) :=\n  "
                           + cat)
            seqdefs.append("")
            seqdefs.append(self.doc(f"**The checker accepts the steps from game {a} to game "
                                    f"{b}** at the closed instance, from the theorem of each "
                                    f"instruction."))
            seqdefs.append(f"theorem {nm}_run :\n    Seq.run ({nm} {closed}) ({G(a, True)}) =\n"
                           f"      some ({G(b, True)}) := by\n  rw [{nm}"
                           + "".join(f", Seq.run_append, {e['name']}_run, Option.bind_some"
                                     for e in sg[:-1])
                           + f", {sg[-1]['name']}_run]")
            seqdefs.append("")
        # The gap report.
        rep: list[str] = []
        for ent in plan:
            if ent.get("end"):
                rep.append(f"* game {ent['a']}: `{ent['text']}`, the end of the sequence.")
            elif ent["ok"]:
                typed = " at the typed rules, `SplitSteps.lean`" if ent.get("split") else ""
                rep.append(f"* game {ent['a']} to {ent['b']}: `{ent['text']}`, accepted "
                           f"(`{ent['name']}_run`{typed}).")
            elif ent["gap"]:
                rep.append(f"* game {ent['a']} to {ent['b']}: `{ent['text']}`, gap: {ent['gap']}.")
            else:
                sts = ", ".join(f"`{x.split()[0].lstrip('.')}`" for x in ent["steps"])
                sts = (sts + ", then `exactHop`") if sts else "`exactHop`"
                why = f": {ent['why']}" if ent.get("why") else ""
                rep.append(f"* game {ent['a']} to {ent['b']}: `{ent['text']}`, open: the checker "
                           f"refuses the steps ({sts}){why}.")
        self.step_report = rep
        first = next((e for e in plan if not e["ok"] and not e.get("end")), None)
        out = [HEADER] + [f"public import {m}" for m in game_mods] + [
            "public import CatCrypt.GameLang.ConfInv",
            "public import CatCrypt.GameLang.SeqTyped"] + (
            ["public import CatCrypt.GameLang.Pass.StepCert"]
            if any(e.get("cert") and e.get("ok") for e in plan) else []) + ["", "/-!",
            f"# The steps of the CryptoVerif trace of `{em.t.input['model']}`", "",
            self.wrap(self.prov()), "",
            self.wrap("For each instruction of the main sequence of the trace, the steps of the "
                      "checker (core `GameLang/Seq.lean`) that the emitter reads off the "
                      "instruction, followed by the exact hop to the next imported game. Each "
                      "accepted instruction has a theorem evaluated by the kernel at the closed "
                      "instance of the primitives (`decide +kernel`); consecutive accepted "
                      "instructions give a step list with its theorem (`Seq.run_append`). The "
                      "rule set of `simplify` holds the Boolean constants of known truth value."),
            "", "## Gap report", ""]
        for r in rep:
            out.append(self.wrap(r, 0, 2))
        if first is not None:
            out += ["", self.wrap(f"The first gap is at game {first['a']}.")]
        out += ["", "## Main results", ""]
        items = [f"`{p}Rules` — the rule set of the `simplify` steps.",
                 f"`{p}Enc_idxPrefixFree` — the encoding of the interface has prefix-free index "
                 f"lists, so a well-formed game keeps its facts over array reads along its system "
                 f"(`Pkg.denArrKept`), the hypothesis of `removeAssign`."]
        items += [f"`{e['name']}`, `{e['name']}_run` — the steps of game {e['a']} and their "
                  f"acceptance." for e in accepted]
        items += [f"`{n}`, `{n}_run` — a run of accepted instructions." for n in segnames]
        for it in items:
            out.append(self.wrap("* " + it, 0, 2))
        out += ["-/", "", "@[expose] public section", "", "set_option autoImplicit false", "",
                f"namespace {self.ns}", "", "open CatCrypt.GameLang", ""]
        out.append(self.doc("The rule set of the `simplify` steps: no rewrite rule, and the "
                            "Boolean constants of known truth value."))
        out.append(f"noncomputable def {p}Rules (P : {P}Prims) : RuleSet ({p}Sig P) where")
        out.append("  rules := []")
        out.append("  known := [" + ", ".join(f"(.app {P}Fn.{n} [], {'true' if v else 'false'})"
                                              for n, v in consts) + "]")
        out.append("  known_sound kb hkb _ := by")
        out.append("    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkb")
        if len(consts) > 1:
            out.append("    rcases hkb with " + " | ".join("rfl" for _ in consts) + " <;> rfl")
        elif consts:
            out.append("    subst hkb; rfl")
        else:
            out.append("    simp at hkb")
        out.append("")
        out.append(self.doc("**The encoding of the interface has prefix-free index lists**: an "
                            "instance is encoded by the values of its replication indices, one "
                            "list length per oracle. With `Pkg.denArrKept` it gives the "
                            "hypothesis `Pkg.DenArrKept` of the `removeAssign` steps."))
        out.append(f"theorem {p}Enc_idxPrefixFree (P : {P}Prims){pb} :\n"
                   f"    ({p}Enc P{pa}).IdxPrefixFree := by")
        out.append("  intro o i i' h")
        out.append("  have e := h.eq_of_length (by cases o <;> rfl)")
        out.append(f"  cases o <;> simp only [{p}Enc, List.cons.injEq, and_true] at e <;>")
        out.append("    first | rfl | exact Fin.ext e |")
        out.append("      exact Prod.ext (Fin.ext e.1) (Fin.ext e.2)")
        out.append("")
        out += lists + seqdefs
        out.append(f"end {self.ns}")
        return "\n".join(out) + "\n"

    # --- Checks on codes ---------------------------------------------------------

    def coding_module(self) -> str:
        """The coding of the signature and the interface of the games (`GameLang/Code.lean`):
        the table `pTab`, the encodings and decodings of type codes, function symbols, events,
        tables and oracle names, the decoding `pDecMap P` and the coding `pCoding P`, whose closed
        instance `Checks.lean` evaluates."""
        em, p, P = self.em, self.em.p, self.em.P
        pn = [em.param_name(n) for n in self.game_params]
        pb = f" ({' '.join(pn)} : ℕ)" if pn else ""
        pa = (" " + " ".join(pn)) if pn else ""
        tys = list(em.ty_order)
        fns = [em.fns[k] for k in em.fn_order]
        evs = list(em.evs.values())
        tbls = list(em.tbls.items())
        orcs = [ident(o) for o in self.game_orcs]
        tyi = {c: i for i, c in enumerate(tys)}
        model = em.t.input["model"]
        nTy, nFn, nEv, nTbl, nOrc = len(tys), len(fns), len(evs), len(tbls), len(orcs)
        out = [HEADER, f"public import {self.root}.Prims", "public import CatCrypt.GameLang.Code",
               "", "/-!", f"# The coding of the CryptoVerif model `{model}`", "",
               self.wrap(self.prov()), "",
               self.wrap(f"The table `{p}Tab` numbers the type codes, function symbols, events, "
                         f"tables and oracle names of the games of `{model}` in the order of the "
                         f"primitives module; `{p}Coding P` (`GameCoding`, "
                         f"`GameLang/Code.lean`) encodes a game into its code, whose decoding "
                         f"inverts the encoding. The code of a game does not depend on the "
                         f"primitives, so the checks of `Checks.lean` run at the closed instance."),
               "", "## Main definitions", "",
               self.wrap(f"* `{p}Tab`, `{p}DecMap`, `{p}Coding` — the table, the decoding and the "
                         f"coding of the games.", 0, 2),
               "-/", "", "@[expose] public section", "", "set_option autoImplicit false", "",
               f"namespace {self.ns}", "", "open CatCrypt.GameLang", ""]

        def fin_list(items: list[str], ind: int = 2) -> str:
            return self.wrap("![" + ", ".join(items) + "]", ind)

        def tyl(cs: list[str]) -> str:
            return "[" + ", ".join(str(tyi[c]) for c in cs) + "]"

        out.append(self.doc(f"The table of the signature of the games of `{model}`."))
        out.append(f"def {p}Tab : SigTab where")
        out += [f"  nTy := {nTy}", f"  nFn := {nFn}", f"  nEv := {nEv}", f"  nTbl := {nTbl}",
                f"  nOrc := {nOrc}"]
        out.append("  dom :=")
        out.append(fin_list([tyl(fi["dom"]) for fi in fns], 4))
        out.append("  cod :=")
        out.append(fin_list([str(tyi[fi["cod"]]) for fi in fns], 4))
        out += [f"  boolTy := {tyi['bool']}", f"  idxTy := {tyi['idx']}"]
        if tbls:
            out.append("  tblTy :=")
            out.append(fin_list([tyl([em.ty(x) for x in em.t.by_id["table"][tid].types])
                                 for tid, _ in tbls], 4))
        else:
            out.append("  tblTy t := t.elim0")
        out.append("")

        def enc(nm: str, T: str, n: int, cons: list[str], what: str) -> None:
            out.append(self.doc(f"The encoding of the {what} of `{model}`."))
            out.append(f"def {p}Enc{nm} : {T} → Fin {n}")
            for i, c in enumerate(cons):
                out.append(f"  | .{c} => {i}")
            out.append("")
            out.append(self.doc(f"The decoding of the {what} of `{model}`."))
            out.append(f"def {p}Dec{nm} (a : Fin {n}) : {T} :=")
            out.append(self.wrap("([" + ", ".join("." + c for c in cons) + f"] : List {T})"
                                 f".getD a.val .{cons[0]}", 2))
            out.append("")
            out.append(self.doc(f"Encoding inverts the decoding of the {what}."))
            out.append(f"theorem {p}Enc{nm}_dec : ∀ a, {p}Enc{nm} ({p}Dec{nm} a) = a := by")
            out.append("  decide +kernel")
            out.append("")
            out.append(self.doc(f"Decoding inverts the encoding of the {what}."))
            out.append(f"theorem {p}Dec{nm}_enc : ∀ x, {p}Dec{nm} ({p}Enc{nm} x) = x := by")
            out.append("  intro x; cases x <;> rfl")
            out.append("")

        enc("Ty", f"{P}Ty", nTy, tys, "type codes")
        enc("Fn", f"{P}Fn", nFn, [fi["name"] for fi in fns], "function symbols")
        if evs:
            enc("Ev", f"{P}Ev", nEv, evs, "event names")
        if tbls:
            enc("Tbl", f"{P}Tbl", nTbl, [nm for _, nm in tbls], "table names")
        enc("Orc", f"{P}Orc", nOrc, orcs, "oracle names")
        out.append(self.doc("The argument types of the decoded symbols are the decoded argument "
                            "types."))
        out.append(f"theorem {p}Dec_dom : ∀ f, {p}Dom ({p}DecFn f) = ({p}Tab.dom f).map {p}DecTy "
                   ":= by")
        out.append("  decide +kernel")
        out.append("")
        out.append(self.doc("The result types of the decoded symbols are the decoded result types."))
        out.append(f"theorem {p}Dec_cod : ∀ f, {p}Cod ({p}DecFn f) = {p}DecTy ({p}Tab.cod f) := by")
        out.append("  decide +kernel")
        out.append("")
        if tbls:
            out.append(self.doc("The entry types of the decoded tables are the decoded entry "
                                "types."))
            out.append(f"theorem {p}Dec_tbl : ∀ t, {p}TblTy ({p}DecTbl t) = ({p}Tab.tblTy t).map "
                       f"{p}DecTy := by")
            out.append("  decide +kernel")
            out.append("")
        out.append(self.doc(f"The decoding of the table of `{model}`, at the primitives `P`."))
        out.append(f"noncomputable def {p}DecMap (P : {P}Prims) : CvSig.Map {p}Tab.sig "
                   f"({p}Sig P) where")
        out += [f"  ty := {p}DecTy", f"  fn := {p}DecFn"]
        out.append(f"  ev := {p}DecEv" if evs else "  ev e := e.elim0")
        out.append(f"  tbl := {p}DecTbl" if tbls else "  tbl t := t.elim0")
        out += [f"  ty_inj := Function.LeftInverse.injective {p}EncTy_dec",
                f"  fn_inj := Function.LeftInverse.injective {p}EncFn_dec",
                f"  dom_fn := {p}Dec_dom", f"  cod_fn := {p}Dec_cod", "  boolTy_eq := rfl",
                "  idxTy_eq := rfl"]
        out.append(f"  tblTy_tbl := {p}Dec_tbl" if tbls else "  tblTy_tbl t := t.elim0")
        out.append("")
        out.append(self.doc(f"**The coding of the games of `{model}`** at the primitives `P`."))
        out.append(f"noncomputable def {p}Coding (P : {P}Prims){pb} :\n"
                   f"    GameCoding ({p}Sig P) ({p}Iface P{pa}) where")
        out += [f"  tab := {p}Tab", f"  map := {p}DecMap P", f"  orc := {p}DecOrc",
                f"  encTy := {p}EncTy", f"  encFn := {p}EncFn"]
        out.append(f"  encEv := {p}EncEv" if evs else "  encEv e := e.elim")
        out.append(f"  encTbl := {p}EncTbl" if tbls else "  encTbl t := t.elim")
        out += [f"  encOrc := {p}EncOrc", f"  ty_enc := {p}DecTy_enc", f"  fn_enc := {p}DecFn_enc"]
        out.append(f"  ev_enc := {p}DecEv_enc" if evs else "  ev_enc e := e.elim")
        out.append(f"  tbl_enc := {p}DecTbl_enc" if tbls else "  tbl_enc t := t.elim")
        out.append(f"  orc_enc := {p}DecOrc_enc")
        out.append("")
        out.append(f"end {self.ns}")
        return "\n".join(out) + "\n"

    def checks_module(self, plan: list[dict], coding: str, coding_mod: str) -> str:
        """The check of each accepted instruction on the code of its game (`Seq.check`, `GameLang/Check.lean`) at the coding `coding` of the closed instance, evaluated by
        the kernel."""
        em, p = self.em, self.em.p
        pn = [em.param_name(n) for n in self.game_params]
        closed = f"{p}Prims₀" + " 0" * len(pn)
        cns, _, cshort = coding.rpartition(".")
        K = f"({cshort} {closed})"
        G = lambda n: f"{p}G{sub_digits(n)} {closed}"
        acc = [e for e in plan if e.get("ok") and not e.get("split")]
        out = [HEADER, f"public import {self.root}.Steps", f"public import {coding_mod}",
               "public import CatCrypt.GameLang.Check", "", "/-!",
               f"# The steps of the CryptoVerif trace of `{em.t.input['model']}` on codes", "",
               self.wrap(self.prov()), "",
               self.wrap(f"The check of the steps of each accepted instruction (`{p}Steps*`) on "
                         f"the code of its game (`Seq.check`, `GameLang/Check.lean`) at the "
                         f"coding `{coding.rsplit('.', 1)[-1]}` of the closed instance, evaluated "
                         f"by the kernel (`decide +kernel`); `Seq.check_sound` gives the game the "
                         f"steps reach. Each theorem is a static check of the import."),
               "", "## Main results", ""]
        out.append(self.wrap("* " + ", ".join(f"`{e['name']}_check`" for e in acc)
                             + " — the checks on codes." if acc else
                             "* none: no instruction of the trace is accepted.", 0, 2))
        out += ["-/", "", "@[expose] public section", "", "set_option autoImplicit false", "",
                f"namespace {self.ns}", "", "open CatCrypt.GameLang"]
        if cns:
            out.append(f"open {cns} ({cshort})")
        out.append("")
        for e in acc:
            out.append(self.doc(f"**The check on codes accepts `{e['text']}`** from the code of "
                                f"game {e['a']}."))
            out.append(f"theorem {e['name']}_check :\n    Seq.check {K} ({e['name']} {closed})\n"
                       f"      ({K}.enc ({G(e['a'])})) = true := by\n  decide +kernel")
            out.append("")
        out.append(f"end {self.ns}")
        return "\n".join(out) + "\n"

    # --- Equivs ----------------------------------------------------------------

    def rom_syms(self) -> list[str]:
        """The instance of `RomSyms` at the signature, at the admission of the values of the
        types: the type codes, encodings and symbols of the roles of `rom`, and the laws, closed
        by reduction at values of the argument types."""
        em, p, P, rom = self.em, self.em.p, self.em.P, self.em.rom
        M, R, Tb = (self.carrier(rom["msg"]), self.carrier(rom["res"]),
                    self.carrier(rom["tab"]).strip("()"))
        eqd = em.fns[("eq", rom["res"])]["name"]
        eqm = em.fns[("eq", rom["msg"])]["name"]
        ff = em.fns[("const", "false")]["name"]
        T = f"{P}Ty"
        get = f"({p}Prim P).get? {T}"
        out = [self.doc(f"**The symbols of `rom({rom['name']})` in the signature**, at the "
                        f"admission of the values of the types: keys are the functions from "
                        f"`{rom['msg']}` to `{rom['res']}`, `{rom['name']}(k, x)` is `k x`, and "
                        f"the table symbols read the tables of `{rom['tab']}`."),
               f"noncomputable def {p}RomSyms (P : {P}Prims) :",
               f"    CatCrypt.GameLang.Lib.RomSyms ({p}Sig P) {M} {R}",
               "      (fun v t => v.1 = t) where",
               f"  hkTy := .{rom['key']}", f"  mTy := .{rom['msg']}", f"  dTy := .{rom['res']}",
               f"  tabTy := .{rom['tab']}",
               f"  hkVal h := ⟨{T}.{rom['key']}, h⟩",
               f"  mOf v := ({get}.{rom['msg']} v).getD (default : {M})",
               f"  dOf v := ({get}.{rom['res']} v).getD (default : {R})",
               f"  encD r := ⟨{T}.{rom['res']}, r⟩",
               f"  tabOf v := ({get}.{rom['tab']} v).getD",
               f"    (default : {Tb})",
               "  dist_hk := rfl", "  dist_d := PMF.map_id _", "  encD_dOf _ := rfl",
               "  dOf_encD _ := rfl",
               f"  hashFn := .{rom['hash']}", f"  eqDFn := .{eqd}", f"  eqMFn := .{eqm}",
               f"  falseFn := .{ff}", f"  memFn := .{rom['mem']}",
               f"  lookupFn := .{rom['lookup']}", f"  consFn := .{rom['cons']}",
               f"  emptyFn := .{rom['empty']}",
               "  interp_hash f v hv := by", "    obtain ⟨t, x⟩ := v", "    subst hv", "    rfl",
               "  interp_eqD v w hv hw := by", "    obtain ⟨t, x⟩ := v", "    obtain ⟨t', y⟩ := w",
               "    subst hv hw", "    rfl",
               "  interp_eqM v w hv hw := by", "    obtain ⟨t, x⟩ := v", "    obtain ⟨t', y⟩ := w",
               "    subst hv hw", "    rfl",
               "  interp_false := rfl",
               "  interp_mem t x ht hx := by", "    obtain ⟨a, tb⟩ := t", "    obtain ⟨b, y⟩ := x",
               "    subst ht hx",
               f"    change ({p}Sig P).boolVal ((tb y).isSome) = ({p}Sig P).boolVal true ↔",
               "      (tb y).isSome = true",
               "    cases (tb y).isSome",
               "    · exact ⟨fun h => absurd (eq_of_heq (Sigma.mk.inj h).2) Bool.false_ne_true,",
               "        fun h => by cases h⟩",
               "    · exact ⟨fun _ => rfl, fun _ => rfl⟩",
               "  interp_lookup t x r ht hx h := by", "    obtain ⟨a, tb⟩ := t",
               "    obtain ⟨b, y⟩ := x", "    subst ht hx", "    change tb y = some r at h",
               f"    change (⟨{T}.{rom['res']}, (tb y).getD (default : {R})⟩ : Val ({p}Sig P)) =",
               f"      ⟨{T}.{rom['res']}, r⟩",
               "    rw [h]", "    rfl",
               "  interp_cons x r t hx hr ht := by", "    obtain ⟨a, y⟩ := x", "    obtain ⟨b, s⟩ := r",
               "    obtain ⟨c, tb⟩ := t", "    subst hx hr ht", "    rfl",
               "  tabOf_empty := rfl", "  ok_encD _ := rfl", "  ok_bool _ := rfl",
               "  ok_cons _ _ _ _ _ _ := rfl", "  ok_empty := rfl", ""]
        return out

    def equivs_module(self, eqs: list[dict], table: dict) -> str:
        em, p, P = self.em, self.em.p, self.em.P
        rom = em.rom
        imps = [f"public import {self.root}.Prims"]
        if rom:
            imps.append("public import CatCrypt.GameLang.Lib.ROM")
        out = [HEADER] + imps + ["", "/-!",
               f"# The equivalences of the CryptoVerif model `{em.t.input['model']}`", "",
               self.wrap(self.prov()), "",
               self.wrap("The literal left and right sides of the equivalences that the trace "
                         "applies, each a game over the oracles of the equivalence. The "
                         "replication of the outermost group of a side is dropped and its "
                         "restrictions are the draws of the first activation; a restriction "
                         "of an inner group is drawn in each oracle of the group at its first "
                         "call.")]
        if rom:
            out += ["", self.wrap(
                f"The symbols of `rom({rom['name']})` in the signature, the structure `RomSyms` "
                f"of `Lib/ROM.lean` at the admission of the values of the types, the "
                f"symbols of a signature of typed primitives being read at the values of their "
                f"argument types: `{p}RomSyms`, the roles the emitter reads off the trace, with "
                f"their laws checked by Lean.")]
        out += ["", "## Main definitions", ""]
        if rom:
            out.append(self.wrap(f"* `{p}RomSyms` — the symbols of `rom({rom['name']})` in the "
                                 f"signature, at the values of the types.", 0, 2))
        for e in eqs:
            lib = table.get(e["cvname"])
            libtxt = f"; the library equivalence is `{lib}`" if lib else ""
            if e.get("sides"):
                out.append(self.wrap(f"* `{e['pre']}L`, `{e['pre']}R` — the sides of "
                                     f"`{e['cvname']}`{libtxt}.", 0, 2))
        out += ["-/", "", "@[expose] public section", "", "set_option autoImplicit false", "",
                f"namespace {self.ns}", "", "open CatCrypt.GameLang", ""]
        if rom:
            out += self.rom_syms()
        for e in eqs:
            if not e.get("sides"):
                continue
            pre = e["pre"]
            Orc = pre[0].upper() + pre[1:] + "Orc"
            out += self.iface_block(Orc, pre, e["orcs"], e["params"], f"`{e['cvname']}`")
            pn = [em.param_name(n) for n in e["params"]]
            pb = f" ({' '.join(pn)} : ℕ)" if pn else ""
            pa = (" " + " ".join(pn)) if pn else ""
            for side, (init, osn) in zip("LR", e["sides"]):
                what = "left" if side == "L" else "right"
                out.append(self.doc(f"The {what} side of `{e['cvname']}`."))
                out.append(f"def {pre}{side} (P : {P}Prims){pb} : "
                           f"Game ({p}Sig P) ({pre}Iface P{pa}) where")
                out.append("  init :=")
                out.append(block(Lst(init), 4))
                out.append("  cells := []")
                out.append("  oracles :=")
                out.append(block(osn, 4))
                out.append("  sites := []")
                out.append("")
        out.append(f"end {self.ns}")
        return "\n".join(out) + "\n"

    # --- Splits ----------------------------------------------------------------

    def split_syms(self) -> list[dict]:
        """The splits of the trace without a gap, one per tuple symbol."""
        out, seen = [], set()
        for sp in getattr(self.em, "splits", {}).values():
            if sp.get("gap") or sp["shape"]["f"] in seen:
                continue
            seen.add(sp["shape"]["f"])
            out.append(sp)
        return out

    def proj_law_arg(self, fname: str, i: int, n: int) -> list[str]:
        """The argument `law` of `PrimSig.proj_soundTyped` (`GameLang/ProjRule.lean`) for the
        `i`-th projection (from 1) of the tuple symbol `fname` of arity `n`, at the typed tuples
        of its arguments: the field of the split laws `h` stating the projection equation over
        the carriers, applied to the components of the tuple. Lines indented by 4."""
        Pr = f"({self.em.p}Prim P)"
        xs = [f"x{sub_digits(j)}" for j in range(n)]
        return ["    (by",
                f"      rintro ⟨{', '.join(xs)}, ⟨⟩⟩",
                f"      exact congrArg (fun z => some (⟨_, z⟩ : (t : {Pr}.Ty) × {Pr}.Car t))",
                f"        (h.proj_{fname}_{i} {' '.join(xs)}))"]

    def split_module(self) -> str:
        """The split laws, the splits of the tuple symbols, the closed instance and the typed
        projection rules (`Split.lean`)."""
        em, p, P = self.em, self.em.p, self.em.P
        t = em.t
        sps = self.split_syms()
        rules = any(sp["shape"]["kind"] == "proj" for sp in sps)
        imps = [f"public import {self.root}.Prims", "public import CatCrypt.GameLang.Lib.Split"]
        if rules:
            imps += ["public import CatCrypt.GameLang.Pass.SimplifySoundTyped",
                     "public import CatCrypt.GameLang.ProjRule"]
        S, S0 = f"{p}Sig P", f"{p}Sig {p}Prims₀"
        names = [em.fns[("std", sp["shape"]["f"])]["name"] for sp in sps]
        out = [HEADER] + imps + ["", "/-!",
               f"# The splits of the CryptoVerif model `{t.input['model']}`", "",
               self.wrap(self.prov()), "",
               self.wrap("The trace applies equivalences of split shape: a fresh value of a type "
                         "of tuples against the tuple of fresh components (CryptoVerif's "
                         "`random_split_N`, or the `split_N` of a model). The split law of each "
                         "tuple symbol, and the projection equations where the sides answer "
                         "through the projections, are the fields of the structure "
                         f"`{P}SplitLaws`, a hypothesis on the primitives: the law is "
                         "information-theoretic (a bijection between uniform types). It gives "
                         "the split `Lib.SplitSyms` of the step `splitDraw`; the closed instance "
                         f"satisfies it (`{p}SplitLaws₀`), its carriers of these types being "
                         "`Unit`." + (" The projections of each tuple are typed rules "
                                      "(`Rule.SoundTyped`), sound by `PrimSig.proj_soundTyped`: "
                                      "they hold where the arguments of the tuple have their "
                                      "types." if rules else "")),
               "", "## Main definitions", "",
               self.wrap(f"* `{P}SplitLaws` — the split laws of the primitives.", 0, 2)]
        for sp, nm in zip(sps, names):
            out.append(self.wrap(f"* `{p}Split_{nm}` — the split by `{t.function(sp['shape']['f']).name}`"
                                 + (f"; `{p}ProjRules_{nm}`, the typed rule set of its "
                                    f"projections." if sp["shape"]["kind"] == "proj" else "."),
                                 0, 2))
        out += ["", "## Main results", "",
                self.wrap(f"* `{p}SplitLaws₀` — the closed instance satisfies the split laws.",
                          0, 2)]
        if rules:
            out.append(self.wrap("* `" + "`, `".join(
                f"{p}Proj_{nm}_{i + 1}_soundTyped" for sp, nm in zip(sps, names)
                if sp["shape"]["kind"] == "proj" for i in range(len(sp["projs"])))
                + "` — the projections are sound at well-typed instances.", 0, 2))
        out += ["-/", "", "@[expose] public section", "", "set_option autoImplicit false", "",
                f"namespace {self.ns}", "", "open CatCrypt.GameLang", ""]
        out.append(self.doc("**The split laws of the primitives `P`**: for each tuple symbol of an "
                            "equivalence of split shape, a fresh value of the type of tuples is "
                            "distributed as the tuple of fresh components drawn in order, and, "
                            "where the sides answer through projections, each projection of a "
                            "tuple is its argument."))
        out.append(f"structure {P}SplitLaws (P : {P}Prims) : Prop where")
        closed: list[str] = []
        for sp, nm in zip(sps, names):
            fi = em.fns[("std", sp["shape"]["f"])]
            fcv = t.function(sp["shape"]["f"]).name
            T = f"{P}Ty.{fi['cod']}"
            comps = "[" + ", ".join(f"{P}Ty.{c}" for c in fi["dom"]) + "]"
            cvt = [t.type(x).name for x in t.function(sp["shape"]["f"]).args]
            out.append(self.wrap(f"/-- A fresh `{t.type(t.function(sp['shape']['f']).result).name}` "
                                 f"is distributed as `{fcv}` of fresh "
                                 + ", ".join(f"`{c}`" for c in cvt) + ", drawn in order. -/", 2))
            out.append(f"  split_{nm} :")
            out.append(f"    (({S}).dist {T}).map")
            out.append(f"        (fun v => (⟨{T}, v⟩ : Val ({S}))) =")
            line = f"      (keyListDist (Lib.splitKeys (S := {S}) {comps})).map"
            if len(line) > WIDTH:
                out.append(f"      (keyListDist (Lib.splitKeys (S := {S})")
                out.append(f"        {comps})).map")
            else:
                out.append(line)
            out.append(f"        (({S}).interp {P}Fn.{nm})")
            closed += [f"  split_{nm} := by",
                       f"    have h₁ : (fun v => (⟨{T}, v⟩ : Val ({S0}))) =",
                       f"        Function.const _ ⟨{T}, ()⟩ := funext fun _ => rfl",
                       f"    have h₂ : ({S0}).interp {P}Fn.{nm} =",
                       f"        Function.const _ ⟨{T}, ()⟩ := funext fun _ => rfl",
                       "    rw [h₁, h₂, PMF.map_const, PMF.map_const]"]
            if sp["shape"]["kind"] != "proj":
                continue
            n = len(fi["dom"])
            binders = " ".join(f"(a{j} : {self.carrier(c)})" for j, c in enumerate(fi["dom"]))
            args = " ".join(f"a{j}" for j in range(n))
            for i, pid in enumerate(sp["projs"]):
                pf = em.fns[("std", pid)]["field"]
                fld = f"proj_{nm}_{i + 1}"
                out.append(self.wrap(f"/-- The equation `{t.function(pid).name}({fcv}(…))` "
                                     f"`= a{i}`. -/", 2))
                st = f"∀ {binders}, P.{pf} (P.{fi['field']} {args}) = a{i}"
                line = f"  {fld} : {st}"
                out.append(line if len(line) <= WIDTH else self.break_law(fld, st))
                closed.append(f"  {fld} := by intros; rfl")
        out.append("")
        out.append(self.doc("**The closed instance satisfies the split laws**: its carriers of the "
                            "types of tuples and of their components are `Unit`."))
        out.append(f"theorem {p}SplitLaws₀ : {P}SplitLaws {p}Prims₀ where")
        out += closed
        out.append("")
        for sp, nm in zip(sps, names):
            fi = em.fns[("std", sp["shape"]["f"])]
            fcv = t.function(sp["shape"]["f"]).name
            cvt = [t.type(x).name for x in t.function(sp["shape"]["f"]).args]
            tcv = t.type(t.function(sp["shape"]["f"]).result).name
            out.append(self.doc(f"**The split of `{tcv}`** into " + ", ".join(f"`{c}`" for c in cvt)
                                + f" by `{fcv}`, at primitives satisfying the split laws."))
            out.append(f"def {p}Split_{nm} (P : {P}Prims) (h : {P}SplitLaws P) : "
                       f"Lib.SplitSyms ({S}) where")
            out.append(f"  tupTy := {P}Ty.{fi['cod']}")
            out.append("  ts := [" + ", ".join(f"{P}Ty.{c}" for c in fi["dom"]) + "]")
            out.append(f"  tupleFn := {P}Fn.{nm}")
            out.append(f"  dist_split := h.split_{nm}")
            out.append("")
            if sp["shape"]["kind"] != "proj":
                continue
            n = len(fi["dom"])
            rnames = []
            for i, pid in enumerate(sp["projs"]):
                pn = em.fns[("std", pid)]["name"]
                lhs = f".app {P}Fn.{pn} [.app {P}Fn.{nm} (Lib.splitVars {n})]"
                thm = f"{p}Proj_{nm}_{i + 1}_soundTyped"
                rnm = f"{p}ProjRule_{nm}_{i + 1}"
                rnames.append(rnm)
                out.append(self.doc(f"**The projection `{t.function(pid).name}` of `{fcv}` is "
                                    f"sound at well-typed instances**: where the arguments of "
                                    f"`{fcv}` have their types, `{t.function(pid).name}({fcv}(…))` "
                                    f"and its argument {i} have equal values."))
                out.append(f"theorem {thm} (P : {P}Prims) (h : {P}SplitLaws P) :")
                out.append(f"    Rule.SoundTyped (S := {S})")
                out.append(f"      ({lhs})")
                out.append(f"      (.var {i} []) [] :=")
                out.append(f"  PrimSig.proj_soundTyped ({p}Prim P) {P}Fn.{nm} {P}Fn.{pn} {i}")
                out.append("    rfl rfl")
                out += self.proj_law_arg(nm, i + 1, n)
                out.append("")
                out.append(self.doc(f"The projection `{t.function(pid).name}` of `{fcv}` as a typed "
                                    f"rule."))
                out.append(f"def {rnm} (P : {P}Prims) (h : {P}SplitLaws P) : "
                           f"Rule ({S}) Rule.SoundTyped :=")
                out.append(f"  ⟨{lhs},")
                out.append(f"    .var {i} [], [], {thm} P h⟩")
                out.append("")
            out.append(self.doc(f"**The typed rule set of the projections of `{fcv}`**, with no "
                                f"known term."))
            out.append(f"def {p}ProjRules_{nm} (P : {P}Prims) (h : {P}SplitLaws P) : "
                       f"RuleSet ({S}) Rule.SoundTyped :=")
            out.append("  ⟨[" + ",\n    ".join(f"{r} P h" for r in rnames)
                       + "],\n    [], fun _ hk => by cases hk⟩")
            out.append("")
        out.append(f"end {self.ns}")
        return "\n".join(out) + "\n"

    def split_steps_module(self, plan: list[dict], game_mod: dict[int, str]) -> str:
        """The steps of the accepted instructions of split shape at the typed rules, each with
        its run theorem by compiled evaluation at the closed instance (`SplitSteps.lean`)."""
        em, p, P = self.em, self.em.p, self.em.P
        pn = [em.param_name(n) for n in self.game_params]
        pb = f" ({' '.join(pn)} : ℕ)" if pn else ""
        pa = (" " + " ".join(pn)) if pn else ""
        zeros = " 0" * len(pn)
        closed = f"{p}Prims₀{zeros}"
        G = lambda n, inst=False: (f"{p}G{sub_digits(n)} {closed}" if inst
                                   else f"{p}G{sub_digits(n)} P{pa}")
        acc = [e for e in plan if e.get("ok") and e.get("split")]
        used = {game_mod[n] for e in acc for n in (e["a"], e["b"])}
        mods = (["CatCrypt.GameLang.Pass.SplitDrawStep", "CatCrypt.GameLang.Pass.RemoveAssignArg",
                 "CatCrypt.GameLang.Pass.DropImplied", "CatCrypt.GameLang.Pass.ReorderReqs",
                 f"{self.root}.Split"]
                + [m for m in dict.fromkeys(game_mod.values()) if m in used])
        out = [HEADER] + [f"public meta import {m}" for m in mods] + [
            f"public import {m}" for m in mods] + ["public import CatCrypt.GameLang.SeqTyped", "",
            "/-!", f"# The steps of the splits of the CryptoVerif trace of `{em.t.input['model']}`",
            "", self.wrap(self.prov()), "",
            self.wrap("For each instruction of the trace applying an equivalence of split shape, "
                      "the steps of the checker at the typed rules (`Rule.SoundTyped`): "
                      "`splitDraw` of the split variable into its components at the split of "
                      "`Split.lean`, `removeAssignArg` of the split variable (with the definition "
                      "the next game keeps, or none), `dropImplied` of its requirements in a "
                      "`find` where the components imply them, the projections of the tuples "
                      "simplified by the typed rules, the exchanges that put the draws in the "
                      "order of the next game, the definition of the split variable inserted "
                      "where the next game has it in another declaration than its requirements, "
                      "and the hop `Seq.hopTo` to the next game, which sorts the required arrays "
                      "of each `find` in the orders of the next game (`reorderReqs`) before the "
                      "exact hop. The rule sets of `Steps.lean` are at `Rule.Valid`, so "
                      "these lists are a module of their own, and they are not checked on codes. "
                      "Each theorem is compiled evaluation (`native_decide`) at the closed "
                      "instance of the primitives and of the split laws."),
            "", "## Main results", ""]
        for e in acc:
            out.append(self.wrap(f"* `{e['name']}`, `{e['name']}_run` — the steps of game "
                                 f"{e['a']} and their acceptance.", 0, 2))
        out += ["-/", "", "@[expose] public section", "", "set_option autoImplicit false", "",
                f"namespace {self.ns}", "", "open CatCrypt.GameLang", ""]
        for e in acc:
            a, b, nm = e["a"], e["b"], e["name"]
            terms = e["steps"]
            hop = f"Seq.hopTo ({G(b)})"
            out.append(self.doc(f"The steps of `{e['text']}`, from game {a} to game {b}, at the "
                                f"typed rules: "
                                + ", ".join(f"`{x.split()[0].lstrip('.')}`" for x in terms)
                                + (", " if terms else "") + "`Seq.hopTo`."))
            head = f"def {nm} (P : {P}Prims) (h : {P}SplitLaws P){pb} :"
            if len(head) > WIDTH:
                out.append(f"def {nm} (P : {P}Prims) (h : {P}SplitLaws P)")
                out.append(f"   {pb} :")
            else:
                out.append(head)
            out.append(f"    List (Step ({p}Sig P) ({p}Iface P{pa}) Rule.SoundTyped) :=")
            lines = []
            for x in terms:
                if len(x) + 4 > WIDTH and " (" in x:
                    i = x.rindex(" (")
                    x = x[:i] + "\n     " + x[i + 1:]
                lines.append(x)
            if lines:
                out.append("  [" + ",\n   ".join(lines) + "] ++")
                out.append(f"    {hop}")
            else:
                out.append(f"  {hop}")
            out.append("")
            out.append(self.doc(f"**The checker accepts `{e['text']}`** from game {a} to game {b}, "
                                f"evaluated by compiled code at the closed instance."))
            out.append(f"theorem {nm}_run :")
            out.append(f"    Seq.run ({nm} {p}Prims₀ {p}SplitLaws₀{zeros})")
            out.append(f"        ({G(a, True)}) =")
            out.append(f"      some ({G(b, True)}) := by")
            out.append("  native_decide")
            out.append("")
        out.append(f"end {self.ns}")
        return "\n".join(out) + "\n"


def camel(s: str) -> str:
    parts = re.split(r"[^A-Za-z0-9]+", s)
    return "".join(x[:1].upper() + x[1:] for x in parts if x)


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("trace")
    ap.add_argument("--model", required=True)
    ap.add_argument("--prefix", required=True)
    ap.add_argument("--namespace", required=True)
    ap.add_argument("--module-root", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--wfb-open", default="", help="game numbers without a wfB theorem")
    ap.add_argument("--wfb-native", action="store_true",
                    help="prove the wfB theorems by compiled evaluation at the closed instance "
                         "(`wfB_native`, GameLang/TyFix.lean) instead of the kernel")
    ap.add_argument("--partial-sig", action="store_true",
                    help="signature `PrimSig.toCvSig` (default element on ill-typed arguments) "
                         "instead of the coercing `PrimSig.toCvSigTot` (GameLang/PrimSigTot.lean), "
                         "for imports whose hand modules unfold `toCvSig`")
    ap.add_argument("--max-lines", type=int, default=1500)
    ap.add_argument("--combined", action="store_true",
                    help="write every declaration into Prims.lean")
    ap.add_argument("--equivs-tsv", default=os.path.join(_HERE, "equivs.tsv"))
    ap.add_argument("--steps-open", default="",
                    help="a TSV file of the instructions whose steps the checker refuses: the "
                         "number of the game the instruction starts from and the diagnosis")
    ap.add_argument("--coding", default="",
                    help="CONST:MODULE, a coding of the closed instance (GameLang/Code.lean) "
                         "and its module: writes Checks.lean, the steps checked on codes")
    ap.add_argument("--core-imports", action="store_true",
                    help="name the library modules of the import lines by their place in the CatCrypt-core "
                         "package (`CatCryptCore.*`) instead of the development names (`CatCrypt.*`)")
    ap.add_argument("--laws-apart", action="store_true",
                    help="state the equations of the model as the structure `PLaws P` over the "
                         "primitives instead of fields of `PPrims`, for a model whose equations "
                         "have no closed instance (an injective map avoiding a constant)")
    ap.add_argument("--all-roots", action="store_true",
                    help="import the sequences of every root of the trace (the branches of a "
                         "proof with `focus`), not only the first")
    ap.add_argument("--emit-coding", action="store_true",
                    help="write Coding.lean, the coding of the games (`pCoding`), and check the "
                         "steps on codes at it (Checks.lean)")
    ap.add_argument("--families", default="",
                    help="a TSV file with rows `games<TAB>oracle`: games that differ only in the "
                         "body of one oracle, emitted as applications of one parametric game")
    ap.add_argument("--probe-steps", action="store_true",
                    help="a theorem for every planned instruction, with the profiler on")
    a = ap.parse_args(argv)
    a.wfb_open = {int(x) for x in a.wfb_open.split(",") if x.strip()}
    opened: dict[int, str] = {}
    if a.steps_open:
        with open(a.steps_open) as fh:
            for line in fh:
                if line.startswith("#") or not line.strip():
                    continue
                num, _, why = line.rstrip("\n").partition("\t")
                opened[int(num)] = why.strip()
    a.steps_open = opened
    a.trace_sha = sha256(a.trace)
    trace = cv.load(a.trace)
    em = Emitter(trace, a.model, a.prefix)
    w = Writer(em, a)

    table: dict[str, str] = {}
    # The diagnosis of a crypto step with a library equivalence, when the table gives one.
    em.equiv_gaps = {}
    if os.path.exists(a.equivs_tsv):
        with open(a.equivs_tsv) as fh:
            for line in fh:
                if line.startswith("#") or not line.strip():
                    continue
                cols = line.rstrip("\n").split("\t")
                if len(cols) >= 3 and cols[2] not in ("", "-"):
                    table[cols[0]] = cols[2]
                if len(cols) >= 6 and cols[5] not in ("", "-"):
                    em.equiv_gaps[cols[0]] = cols[5]

    # Games of the main sequence, in order.
    seen: list[int] = []
    steps: dict[int, str] = {}
    chains = [trace.chain(r) for r in trace.roots] if a.all_roots else [trace.final_chain()]
    for st in (x for ch in chains for x in ch):
        if st.game not in seen:
            seen.append(st.game)
            steps[st.game] = st.prev.text if st.prev else ""
    games = []
    game_orcs: dict[str, dict] = {}
    for gid in seen:
        g = trace.games[gid]
        lw = Lowering(em)
        try:
            if g.process is None:
                raise Gap("game not kept in memory")
            osn = lw.oset(g.process, [])
            for o, info in lw.orcs.items():
                if o in game_orcs and game_orcs[o] != info:
                    raise Gap(f"oracle {o} changes shape")
                game_orcs.setdefault(o, info)
        except Gap as e:
            em.gaps.append(f"game {g.number}: {e}")
            continue
        how = steps[gid]
        doc = f"Game {g.number} of the trace" + (f", the result of `{how}`" if how else
                                                ", the initial game") + "."
        if not g.expanded:
            doc += " CryptoVerif keeps it with term-level control flow; it is lowered here."
        games.append((g.number, dict(doc=doc, oracles=osn, sites=lw.sites_node())))
    apply_families(games, read_families(a.families), em)
    w.game_orcs = game_orcs
    w.game_params = sorted({n for info in game_orcs.values() for n in info["params"]})

    eqs = []
    used_pre: dict[str, int] = {}
    for e in trace.equivalences:
        base = re.sub(r"\(.*", "", e.name_text)
        pre = a.prefix + camel(base)
        # Two equivalences of one macro (prf(HKDF1), prf(HKDF2)) are told apart by the name of
        # their function, and two of the same name by their order in the trace.
        arg = re.match(r"[^(]*\(([^)]*)\)", e.name_text)
        if pre in used_pre and arg:
            pre += camel(re.sub(r"[^A-Za-z0-9_]", "_", arg.group(1)))
        if pre in used_pre:
            pre += str(used_pre[pre] + 1)
        used_pre[pre] = used_pre.get(pre, 0) + 1
        rec: dict[str, Any] = dict(cvname=e.name_text, pre=pre)
        try:
            sides = []
            orcs: dict = {}
            for mem in (e.lhs, e.rhs):
                lw = Lowering(em)
                lw.orc_ty = pre[0].upper() + pre[1:] + "Orc"
                sides.append(lw.side(mem))
                for o, info in lw.orcs.items():
                    if o in orcs and orcs[o] != info:
                        raise Gap(f"oracle {o} has different shapes on the two sides")
                    orcs.setdefault(o, info)
            rec["sides"] = sides
            rec["orcs"] = orcs
            rec["params"] = sorted({n for info in orcs.values() for n in info["params"]})
        except Gap as err:
            em.gaps.append(f"equivalence {e.name_text}: {err}")
        eqs.append(rec)

    try:
        em.rom_roles()
    except Gap as err:
        em.gaps.append(f"rom: {err}")

    # The equivalences of split shape: their tuple symbol (and, where the sides answer through
    # projections, its projections) enters the signature, with the equations of the model at it,
    # so that the split law and the typed projection rules are stated at the signature.
    em.splits = {}
    for e in trace.equivalences:
        sh = split_shape(trace, e)
        if sh is None:
            continue
        sp: dict[str, Any] = dict(shape=sh, cvname=e.name_text, projs=[])
        em.splits[e.id] = sp
        f = trace.function(sh["f"])
        if a.partial_sig:
            sp["gap"] = ("the split laws are stated at the coercing signature `toCvSigTot`, and "
                         "the import has the signature `toCvSig` (`--partial-sig`)")
            continue
        if f.cat.k != "Std":
            sp["gap"] = f"the tuple symbol `{f.name}` is of category {f.cat.k}"
            continue
        try:
            em.fn(sh["f"], f.args, f.result)
            for i in range(len(f.args) if sh["kind"] == "proj" else 0):
                pr = next((g for g in trace.functions if g.cat.k == "Proj"
                           and g.cat["f"] == sh["f"] and g.cat["n"] == i + 1), None)
                if pr is None:
                    raise Gap(f"no projection {i + 1} of `{f.name}`")
                em.fn(pr.id, pr.args, pr.result)
                sp["projs"].append(pr.id)
        except Gap as err:
            sp["gap"] = str(err)

    # The Boolean constants enter the signature whenever the trace declares them, so that every
    # model has a nullary `true` and `false` symbol (the refutation of a branch condition and the
    # `falseF` of the collision records name the latter). Registration appends to the symbol
    # order, so no symbol the games use moves.
    for c in ("true", "false"):
        if ("const", c) not in em.fns:
            ids = [i for i, g in em.t.by_id["fun"].items() if g.name == c and not g.args]
            if ids:
                em.fn(ids[0], [], "bool")

    os.makedirs(a.out, exist_ok=True)
    files = {}
    files["Prims.lean"] = w.prims()
    # The split law is proved at the closed instance where the carriers of the split are `Unit`.
    two = w.two_valued()
    for sp in em.splits.values():
        f = trace.function(sp["shape"]["f"])
        if not sp.get("gap") and any(
                c in two or c in ("bool", "idx") or w.defined_ty(c)
                for c in [em.ty(f.result)] + [em.ty(x) for x in f.args]):
            sp["gap"] = (f"the closed instance has a carrier other than `Unit` at a type of the "
                         f"split by `{f.name}`, where the split law is proved")
    # Games, split by ranges.
    chunks: list[list] = [[]]
    size = 0
    for num, info in games:
        d = w.game_def(num, info)
        n = d.count("\n") + 1
        if chunks[-1] and size + n > a.max_lines:
            chunks.append([])
            size = 0
        chunks[-1].append((num, d))
        size += n
    if games:
        for i, ch in enumerate(chunks):
            nums = [x[0] for x in ch]
            name = "Games" if len(chunks) == 1 else f"Games_{nums[0]}_{nums[-1]}"
            files[name + ".lean"] = w.games_module(name, nums, [x[1] for x in ch], i == 0)
    if any(e.get("sides") for e in eqs):
        files["Equivs.lean"] = w.equivs_module(eqs, table)
    plan: list[dict] = []
    if games:
        game_mods = [f"{a.module_root}.{n[:-5]}" for n in files if n.startswith("Games")]
        plan = []
        for ch in chains:
            # A prefix shared by two branches of the proof (before a `focus`) is planned once.
            for ent in plan_steps(em, ch, {n for n, _ in games}, table, dict(games)):
                if not any(e["a"] == ent["a"] and e["b"] == ent["b"] for e in plan):
                    plan.append(ent)
        files["Steps.lean"] = w.steps_module(plan, game_mods)
        if any(e.get("split") for e in plan):
            files["Split.lean"] = w.split_module()
        if any(e.get("split") and e.get("ok") for e in plan):
            game_mod = {num: f"{a.module_root}.{name[:-5]}" for name, text in files.items()
                        if name.startswith("Games") for num, _ in games
                        if f"def {a.prefix}G{sub_digits(num)} " in text
                        or f"def {a.prefix}G{sub_digits(num)}With " in text}
            files["SplitSteps.lean"] = w.split_steps_module(plan, game_mod)
        if a.emit_coding:
            files["Coding.lean"] = w.coding_module()
            a.coding = f"{a.namespace}.{a.prefix}Coding:{a.module_root}.Coding"
        if a.coding:
            const, _, cmod = a.coding.partition(":")
            files["Checks.lean"] = w.checks_module(plan, const, cmod)
    if a.combined:
        # One module holding every declaration, for checking against unbuilt imports.
        parts = list(files.values())

        def body(t: str) -> str:
            return t.split("-/\n\n@[expose] public section", 1)[1]

        files = {"Prims.lean": parts[0].split("\n\n@[expose] public section", 1)[0]
                 + "\n\n@[expose] public section" + body(parts[0])
                 + "".join("\n" + body(t) for t in parts[1:])}
    for name in files:
        files[name] = "\n".join(
            fit(ln) if re.match(r"(noncomputable )?(def|theorem|instance|abbrev) ", ln) else ln
            for ln in files[name].split("\n"))
    if a.core_imports:
        files = {n: re.sub(r"^(public (?:meta )?import )CatCrypt\.", r"\1CatCryptCore.", x, flags=re.M)
                 for n, x in files.items()}
    for name, text in files.items():
        with open(os.path.join(a.out, name), "w") as fh:
            fh.write(text)
    # Report.
    print(f"model {a.model}: {len(games)} of {len(seen)} games emitted, "
          f"{sum(1 for e in eqs if e.get('sides'))} of {len(eqs)} equivalences", file=sys.stderr)
    for name, text in files.items():
        print(f"  {name}: {text.count(chr(10))} lines", file=sys.stderr)
    for gp in em.gaps:
        print(f"  gap: {gp}", file=sys.stderr)
    for r in getattr(w, "step_report", []):
        print(f"  step {r[2:]}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
